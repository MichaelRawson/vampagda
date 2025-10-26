:- consult(tptp).
:- dynamic(input/3).
:- dynamic(step/3).
:- dynamic(type/2).

% for writing Horn clauses: binds slightly tighter than !
:- op(399, xfx, ==>).

/********************************************************************************
 * utility predicates
 ********************************************************************************/

% if a literal is negative, remove the negation
negation(~P, Q) => Q = P.
negation(L != R, Q) => Q = (L = R).
negation(_, _) => fail.

% strip sort annotations from a variable
ignore_sort(X : _, Y) => X = Y.
ignore_sort(X, Y) => X = Y.

% try to read an arbitrary clause as a clause of the form Q1, ... Qn ==> P).
% P may be a variable if there is no head literal
horn($false, [] ==> _) :- !.
horn(NP | Q, [P|Qs] ==> H) :- negation(NP, P), !, horn(Q, Qs ==> H).
horn(P | Q, Qs ==> P) :- !, horn(Q, Qs ==> P).
horn(NP, [P] ==> _) :- negation(NP, P), !.
horn(P, [] ==> P).

contains_atom(P, !_: _ ==> P).
contains_atom(Q, !_: Qs ==> _) :- member(Q, Qs).

contains_predicate(Horn, P, N) :-
  contains_atom(Atom, Horn),
  Atom =.. [P|_],
  P \== (=),
  functor(Atom, P, N).

contains_function(Horn, F, N) :-
  contains_atom(Atom, Horn),
  sub_term(T, Atom),
  nonvar(T),
  T \== Atom,
  functor(T, F, N).

implicit_iota(X : S, R) => R = (X : S).
implicit_iota(X, R) => R = (X : $i).

% add a leading ![]: if there is none and ensure all types are annotated
ensure_universal(!X: F, !Y: F) :- !, maplist(implicit_iota, X, Y).
ensure_universal(F, ![]: F).

% consider both orientations of a literal on backtracking
symmetric(F, F, Premise, Premise).
symmetric(L = R, R = L, Premise, sym(Premise)).

/*
Is it possible to make S into T by rewriting From into To?
T is assumed to be ground (as a result of numbervars).
C is a 'context' i.e. S, with holes punched in it where a rewrite happens.
'❌' marks the spot in C.
*/
% S is the same as T here
replace(_, _, T, T, T).
% rewrite
replace(From, T, S, T, ❌) :-
  % we don't need to rewrite below variables
  nonvar(S),
  unify_with_occurs_check(From, S).
% congruent case on F - should only happen if S != T
replace(From, To, S, T, C) :-
  % optimisation, not actually required
  dif(S, T),
  replace_under(From, To, S, T, C).

% replace, but only below one level of congruence
replace_under(From, To, S, T, C) :-
  nonvar(S),
  nonvar(T),
  S =.. [F|Ss],
  T =.. [F|Ts],
  replace_all(From, To, Ss, Ts, Cs),
  C =.. [F|Cs].

replace_all(_, _, [], [], []).
replace_all(From, To, [S|Ss], [T|Ts], [C|Cs]) :-
  replace(From, To, S, T, C),
  replace_all(From, To, Ss, Ts, Cs).


/********************************************************************************
 * Agda printing routines
 ********************************************************************************/

% print agda terms
% Horn clauses
agda(![]: F) => agda(F).
agda(!Xs: F) => format("∀~@ → ~@", [maplist(space_then_agda_varsort, Xs), agda(F)]).
agda([] ==> P) => agda(P).
agda([Q|Qs] ==> P) => format("~@ → ~@", [agda(Q), agda(Qs ==> P)]).
% equations
agda(L = R) => format("~@ ≡ ~@", [agda(L), agda(R)]).
% type declarations
agda(Domain > Range) => format("~@ -> ~@", [agda(Domain), agda(Range)]).
agda(X * Y) => format("~@ -> ~@", [agda(X), agda(Y)]).
% sort annotations usually discarded
agda(X : _) => agda(X).
% variables should be bound with Prolog numbervars first
agda('$VAR'(N)) => format("x~d", [N]).
% named literals
agda('$LIT'(N)) => format("l~d", [N]).
agda('$LIT'(N)-_) => format("l~d", [N]).
% holes
agda('$HOLE') => format("?").
agda('$HOLE'(Step)) => format("? -- ~p", [Step]).
% known terms
agda('$CONTEXT'(C)) => format("(λ ❌ → ~@)", [agda(C)]).
agda($i) => format("ɩ").
agda($o) => format("Set").
% general terms
agda(T), nonvar(T) =>
  T =.. [F|Args],
  ( Args == [], !, format("~w", F)
  ; format("(~w~@)", [F, maplist(space_then_agda, Args)])).

space_then_agda(T) :- format(" ~@", [agda(T)]).
space_then_agda_varsort(X : S) :- format(" (~@ : ~@)", [agda(X), agda(S)]).

/********************************************************************************
 * Proof printing
 ********************************************************************************/

enumerate_literals([], _, []).
enumerate_literals([H|T], N, ['$LIT'(N)-H|E]) :-
  M is N + 1,
  enumerate_literals(T, M, E).
enumerate_literals(Xs, R) :- enumerate_literals(Xs, 0, R).

match_literals([], _, [], _).
match_literals([Q|Qs], Ls, [Term|R], Solve) :-
  member(N-Q2, Ls),
  symmetric(Q, Q2, N, Term),
  match_literals(Qs, Ls, R, Solve).
match_literals([Q|Qs], Ls, [Term|R], Solve) :-
  call(Solve, Q, Term),
  match_literals(Qs, Ls, R, Solve).

no_alternative(_, _) :- fail.

variant(Qs ==> P, Name, Proof) :-
  step(Name, !Xs: Qs2 ==> P2, _),
  match_literals(Qs2, Qs, Lits, no_alternative),
  append([Xs, Lits], Args),
  Term =.. [Name|Args],
  symmetric(P, P2, Term, Proof).

resolve(P, Term, P2, Proof) :- symmetric(P, P2, Term, Proof).
resolution(Qs ==> P, Main, Side, Proof) :-
  step(Main, !Xs: Rs ==> P2, _),
  symmetric(P, P2, MainTerm, Proof),
  step(Side, !Ys: Ss ==> R, _),
  match_literals(Ss, Qs, SideLits, no_alternative),
  append([Ys, SideLits], SideArgs),
  SideTerm =.. [Side|SideArgs],
  match_literals(Rs, Qs, MainLits, resolve(R, SideTerm)),
  !,
  append([Xs, MainLits], MainArgs),
  MainTerm =.. [Main|MainArgs].
resolution(C, [Parent1, Parent2], Proof) :- resolution(C, Parent1, Parent2, Proof).
resolution(C, [Parent1, Parent2], Proof) :- resolution(C, Parent2, Parent1, Proof).

rewrite(From, To, EqProof, LBefore, LAfter, LProof, subst('$CONTEXT'(Context), EqProof, LProof)) :-
  replace_under(From, To, LBefore, LAfter, Context).

rewrite_literal_back(From, To, EqTerm, Qs, After, Proof) :-
  member(N-L, Qs),
  symmetric(L, Before, N, BeforeTerm),
  rewrite(To, From, EqTerm, Before, After, BeforeTerm, Proof).

paramodulation(Qs ==> PAfter, Main, Side, Proof) :-
  step(Main, !Xs: Rs ==> P, _),
  step(Side, !Ys: Ss ==> (L = R), _),
  match_literals(Ss, Qs, SideLits, no_alternative),
  append([Ys, SideLits], SideArgs),
  SideTerm =.. [Side|SideArgs],
  symmetric(L = R, From = To, SideTerm, RwTerm),
  symmetric(P, PBefore, PTerm, MainTerm),
  rewrite(From, To, RwTerm, PBefore, PAfter, MainTerm, Proof),
  match_literals(Rs, Qs, MainLits, rewrite_literal_back(From, To, sym(RwTerm), Qs)),
  !,
  append([Xs, MainLits], MainArgs),
  PTerm =.. [Main|MainArgs].
paramodulation(C, [Parent1, Parent2], Proof) :- paramodulation(C, Parent1, Parent2, Proof).
paramodulation(C, [Parent1, Parent2], Proof) :- paramodulation(C, Parent2, Parent1, Proof).


refl(X = X, refl).
equality_resolution(Qs ==> P, Name, Proof) :-
  step(Name, !Xs: Rs ==> P2, _),
  symmetric(P, P2, Term, Proof),
  match_literals(Rs, Qs, Lits, refl),
  !,
  append([Xs, Lits], Args),
  Term =.. [Name|Args].

prove(!Xs: Qs ==> _, input(Name), Proof) =>
  append([Xs, Qs], Args),
  Proof =.. [Name|Args].
prove(![]: ['$LIT'(0)-P] ==> P, negated_conjecture(_), Proof) => Proof = '$LIT'(0).
prove(!_: F, flattening(Name), Proof) => variant(F, Name, Proof).
prove(!_: F, cnf_transformation(Name), Proof) => variant(F, Name, Proof).
prove(!_: F, duplicate_literal_removal(Name), Proof) => variant(F, Name, Proof).
prove(!_: F, reorient_equations(Name), Proof) => variant(F, Name, Proof).
prove(!_: F, resolution(P1, P2), Proof) => resolution(F, [P1, P2], Proof).
prove(!_: F, forward_subsumption_resolution(P1, P2), Proof) => resolution(F, [P1, P2], Proof).
prove(!_: F, backward_subsumption_resolution(P1, P2), Proof) => resolution(F, [P1, P2], Proof).
prove(!_: F, superposition(P1, P2), Proof) => paramodulation(F, [P1, P2], Proof).
prove(!_: F, forward_demodulation(P1, P2), Proof) => paramodulation(F, [P1, P2], Proof).
prove(!_: F, backward_demodulation(P1, P2), Proof) => paramodulation(F, [P1, P2], Proof).
prove(!_: F, equality_resolution(Name), Proof) => equality_resolution(F, Name, Proof).
prove(!_: F, trivial_inequality_removal(Name), Proof) => equality_resolution(F, Name, Proof).
prove(_, Record, Proof) => Proof = '$HOLE'(Record).

simplify(sym(sym(T)), S) :- simplify(T, S).
simplify(subst(C, _, R), S) :-
  free_of_term(❌, C),
  simplify(R, S).
simplify(subst('$CONTEXT'(C = ❌), E, R), S) :-
  free_of_term(❌, C),
  simplify(trans(R, E), S).
simplify(subst('$CONTEXT'(❌ = C), E, R), S) :-
  free_of_term(❌, C),
  simplify(trans(sym(E), R), S).
simplify(subst('$CONTEXT'(P = Q), E, R), S) :-
  free_of_term(❌, P),
  simplify(trans(R, cong('$CONTEXT'(Q), E)), S).
simplify(subst('$CONTEXT'(P = Q), E, R), S) :-
  free_of_term(❌, Q),
  simplify(trans(cong('$CONTEXT'(P), sym(E)), R), S).
simplify(subst('$CONTEXT'(P = Q), E, R), S) :-
  simplify(trans(trans(cong('$CONTEXT'(P), sym(E)), R), cong('$CONTEXT'(Q), E)), S).
simplify(T, S) :-
  T =.. [F|Ts],
  maplist(simplify, Ts, Ss),
  S =.. [F|Ss].

inhabit(Xs, X, T) :- member(X : T, Xs).
inhabit(_, X, T) :- type(X, T).
inhabit(_, '$HOLE', _).

fill_remaining_variables(Xs, X : T), var(X) => inhabit(Xs, X, T).
fill_remaining_variables(Xs, T), nonvar(T) =>
  T =.. [_|Ts],
  maplist(fill_remaining_variables(Xs), Ts).
fill_remaining_variables(_, _) => true.

print_step(Name, !Xs: Qs ==> P, Record) :-
  numbervars(Xs),
  enumerate_literals(Qs, Ls),
  format(
    "  ~w : ~@\n",
    [Name, agda(!Xs: Qs ==> P)]
  ),
  prove(!Xs: Ls ==> P, Record, Proof),
  fill_remaining_variables(Xs, Proof),
  simplify(Proof, Simplified),
  format(
    "  ~w~@~@ = ~@\n",
    [Name, maplist(space_then_agda, Xs), maplist(space_then_agda, Ls), agda(Simplified)]
  ).

/********************************************************************************
 * Preprocessing and the main loop
 ********************************************************************************/

load(_, conjecture, _, _) :- !.
load(Name, _, Formula, Record) :- assert(input(Name, Formula, Record)).

load(end_of_file) :- !.
load(tff(_, type, F : T)) :- !, assert(type(F, T)), load_all.
load(tff(Name, Role, Formula, Record)) :- load(Name, Role, Formula, Record), load_all.
load(fof(Name, Role, Formula, Record)) :- load(Name, Role, Formula, Record), load_all.

load_all :-
  read(Atom),
  load(Atom).

find_goal(Goal) :-
  input(_, Negated, inference(negated_conjecture, _, _)),
  ground(Negated),
  negation(Negated, Goal),
  !.
find_goal(⊥).

add_goal(P, _) :- nonvar(P).
add_goal(P, Goal) :- var(P), P = Goal.

namespace_step(Name, Namespaced) :- atom_concat('vampagda-', Name, Namespaced).
namespace_axiom(Name, Namespaced) :-
  getenv("VAMPAGDA_PRELUDE", _),
  !,
  atom_concat('vampagda-axiom-', Name, Namespaced).
namespace_axiom(Name, Name).

process_inference(file(_, Name), input(Namespaced)) :- namespace_axiom(Name, Namespaced).
process_inference(inference(Rule, _, Premises), Record) :-
  Rule =.. [RuleName|_],
  maplist(namespace_step, Premises, Namespaced),
  Record =.. [RuleName|Namespaced].

predicate(P, N) :-
  step(_, Horn, _),
  contains_predicate(Horn, P, N).

function(F, N) :-
  step(_, Horn, _),
  contains_function(Horn, F, N).

print_prelude(Goal) :-
  getenv("VAMPAGDA_PRELUDE", _),
  !,
  format("\
open import Relation.Binary.PropositionalEquality

postulate
  ɩ : Set
"),
  forall(type(Name, Type), format("  ~w : ~@\n", [Name, agda(Type)])),
  forall(step(_, Formula, input(Name)), (numbervars(Formula), format("  ~w : ~@\n", [Name, agda(Formula)]))),
  format("\n\nvampagda-goal : ~@\nvampagda-goal = ", [agda(Goal)]).
print_prelude(_).

default_type(Range, 0, Range).
default_type(Range, 1, $i > Range).
default_type(Range, N, ($i * Domain) > Range) :-
  N > 1,
  M is N - 1,
  default_type(Range, M, Domain > Range).

ensure_typed(_, Symbol, _) :- type(Symbol, _), !.
ensure_typed(Range, Symbol, Arity) :-
  default_type(Range, Arity, Type),
  assert(type(Symbol, Type)).

process_input(Name, Formula, Inference, Goal) :-
  ensure_universal(Formula, !Xs: F),
  horn(F, Qs ==> P),
  add_goal(P, Goal),
  process_inference(Inference, Record),
  namespace_step(Name, Namespaced),
  assert(step(Namespaced, !Xs: Qs ==> P, Record)),
  forall(contains_function(!Xs: Qs ==> P, Function, Arity), ensure_typed($i, Function, Arity)),
  forall(contains_predicate(!Xs: Qs ==> P, Predicate, Arity), ensure_typed($o, Predicate, Arity)).

main :-
  % load the proof into `input` tuples in the Prolog database
  load_all,
  % find (the first - should only be one!) goal
  find_goal(Goal),
  !,
  forall(input(Name, Formula, Inference), process_input(Name, Formula, Inference, Goal)),
  print_prelude(Goal),
  step(Target, ![]: [] ==> Goal, _),
  format("~@ where\n", [agda(Target)]),
  forall(step(Name, Horn, Record), print_step(Name, Horn, Record)),
  !.

:-initialization(main, main).
