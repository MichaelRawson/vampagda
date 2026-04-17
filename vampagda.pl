%prolog

:- consult(tptp).
:- dynamic(input/3).
:- dynamic(step/3).
:- dynamic(type/2).
:- dynamic(defined/1).
:- dynamic(goal/1).

% for writing clauses: binds slightly tighter than !
:- op(399, xfx, ==>).

/********************************************************************************
 * utility predicates
 ********************************************************************************/

% if a literal is negative, remove the negation
negation(~P, Q) => Q = P.
negation(L != R, Q) => Q = (L = R).
negation(_, _) => fail.

literal_atom(~P, A) => A = P.
literal_atom(L != R, A) => A = (L = R).
literal_atom(P, A) => A = P.

% transform literals of an original clause C:
% literals have flipped polarity as the result is C ==> G
literals($false, []) :- !.
literals($false | C, D) :- !, literals(C, D).
literals(NP | C, [P | D]) :- negation(NP, P), !, literals(C, D).
literals(P | C, [~P | D]) :- !, literals(C, D).
literals(NP, [P]) :- negation(NP, P), !.
literals(P, [~P]).

% does a clause contain an atom?
contains_atom(A, !_: C) :- member(L, C), literal_atom(L, A).

% does a clause contain a predicate p/n?
contains_predicate(P/N, Clause) :-
  contains_atom(Atom, Clause),
  Atom =.. [P|_],
  P \== (=), P \== (<=>),
  functor(Atom, P, N).

% does a clause contain a function f/n?
contains_function(F/N, Clause) :-
  contains_atom(Atom, Clause),
  sub_term(T, Atom),
  nonvar(T),
  T \== Atom,
  functor(T, F, N).

% if X is not given a sort annotation, assume X : ɩ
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
C is a 'context', i.e. S with holes punched in it where a rewrite happens.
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
  maplist(replace(From, To), Ss, Ts, Cs),
  C =.. [F|Cs].

/********************************************************************************
 * Agda printing routines
 ********************************************************************************/

% print agda terms
% clauses
agda(![]: F) => agda(F).
agda(!Xs: F) => format("∀~@ → ~@", [maplist(space_then_agda_varsort, Xs), agda(F)]).
agda([]) => goal(Goal), agda(Goal).
agda([L|C]) => format("~@ → ~@", [agda(L), agda(C)]).
agda(~A) => goal(Goal), format("(~@ → ~@)", [agda(A), agda(Goal)]).
% lambdas
agda(^[]: F) => agda(F).
agda(^Xs: F) => format("(λ~@ → ~@)", [maplist(space_then_agda, Xs), agda(F)]).
% equations
agda(L = R) => format("~@ ≡ ~@", [agda(L), agda(R)]).
% type declarations
agda(Domain > Range) => format("~@ → ~@", [agda(Domain), agda(Range)]).
agda(X * Y) => format("~@ → ~@", [agda(X), agda(Y)]).
% sort annotations should be discarded
agda(X : _) => agda(X).
% variables should be bound with Prolog numbervars first
agda('$VAR'(N)) => format("x~d", [N]).
% named literals
agda('$LIT'(N)) => format("l~w", [N]).
agda('$LIT'(N)-_) => format("l~w", [N]).
% inference steps that failed to reconstruct for some reason
agda('$FAILED'(Step)) => format("? -- ~p", [Step]).
% known terms
agda('$CONTEXT'(C)) => format("(λ ❌ → ~@)", [agda(C)]).
agda('$PROJ'(P)) => format("(λ { ~@ → x ; x → x })", [agda(P)]).
agda($i) => format("ɩ").
% lolol
agda($o) => format("Set").
agda($tType) => format("Set").
% general terms
agda(T), nonvar(T) =>
  T =.. [F|Args],
  ( Args == [], !, format("~w", [F])
  ; format("(~w~@)", [F, maplist(space_then_agda, Args)])).

space_then_agda(T) :- format(" ~@", [agda(T)]).
space_then_agda_varsort(X : S) :- format(" (~@ : ~@)", [agda(X), agda(S)]).

/********************************************************************************
 * Proof reconstruction
 ********************************************************************************/

% give each literal in the body of a clause a name
enumerate_literals([], _, []).
enumerate_literals([H|T], N, ['$LIT'(N)-H|E]) :-
  M is N + 1,
  enumerate_literals(T, M, E).
enumerate_literals(Xs, R) :- enumerate_literals(Xs, 0, R).

% try to use available literals to dispatch a list of goals Qi (modulo symmetry)
% if this fails, call `Solve`
match_literals([], _, [], _).
match_literals([Q|Qs], Ls, [Term|R], Solve) :-
  symmetric(Q, Q2, N, Term),
  member(N-Q2, Ls),
  match_literals(Qs, Ls, R, Solve).
match_literals([Q|Qs], Ls, [Term|R], Solve) :-
  call(Solve, Q, Term),
  match_literals(Qs, Ls, R, Solve).

% fail to solve a goal
no_alternative(_, _) :- fail.

% apply instantiation Ts and literal proofs Ls to P for a proof Term
apply_premise(P, Ts, Ls, Term) :- append(Ts, Ls, Args), Term =.. [P|Args].

% use a literal in a proof, possible instantiating the premise
instantiate(N-K, L, Proof) :-
  symmetric(K, KSym, N, Proof),
  unify_with_occurs_check(L, KSym).

% instantiation(C, Conclusion, LiteralProofs)
% can C be instantiated to match a subset of Conclusion modulo symmetry of equality?
% If so, proofs for each literal in LiteralProofs.
instantiation([], _, []).
instantiation([L|Rest], Conclusion, [LProof|RestProof]) :-
  member(K, Conclusion),
  instantiate(K, L, LProof),
  instantiation(Rest, Conclusion, RestProof).

% trivial Vampire steps where the conclusion is the premise,
% modulo symmetry, variable renaming and factoring
variant(Conclusion, Name, Proof) :-
  step(Name, !Xs: C, _),
  instantiation(C, Conclusion, Lits),
  apply_premise(Name, Xs, Lits, Proof).

% figure out how to use the major premise in a resolution step
major_resolution([L|Rest], Conclusion, Minor, [LProof|RestProof]) :-
  member(K, Conclusion),
  instantiate(K, L, LProof),
  major_resolution(Rest, Conclusion, Minor, RestProof).
major_resolution([~L|Rest], Conclusion, Minor, [(^[Pivot]: MinorProof)|RestProof]) :-
  Pivot = '$LIT'(pivot),
  step(Minor, !Ys: D, _),
  instantiation(D, [Pivot-L|Conclusion], MinorLits),
  apply_premise(Minor, Ys, MinorLits, MinorProof),
  instantiation(Rest, Conclusion, RestProof).

resolution(Conclusion, Major, Minor, Proof) :-
  step(Major, !Xs: C, _),
  major_resolution(C, Conclusion, Minor, Lits),
  apply_premise(Major, Xs, Lits, Proof).

% consider using either premise as the main premise for resolution
resolution(D, [P1, P2], Proof) :- resolution(D, P1, P2, Proof).
resolution(D, [P1, P2], Proof) :- resolution(D, P2, P1, Proof).

% give a proof term (simplified later) for rewriting:
% From -> To (justified by EqProof)
% in LBefore (justified by LProof)
% to obtain LAfter
rewrite(From, To, EqProof, LBefore, LAfter, LProof, subst('$CONTEXT'(Context), EqProof, LProof)) :-
  % since these are assumed to be literals, rewrite under one level of congruence
  replace_under(From, To, LBefore, LAfter, Context).

% rewrite one of Qs backwards (!) to get After
rewrite_literal_back(From, To, EqTerm, Qs, After, Proof) :-
  member(N-L, Qs),
  symmetric(L, Before, N, BeforeTerm),
  rewrite(To, From, EqTerm, Before, After, BeforeTerm, Proof).


% paramodulation-like steps
/*
paramodulation(E, Main, Side, Proof) :-
  step(Main, !Xs: C, _), step(Side, !Ys: D, _),
  member(~L = R, D),
  symmetric(L = R, From = To, SideTerm, RwTerm),
  match_literals(C, E, MainLits, rewrite_literal_back(From, To)).
  writeln([L = R, D]),
  fail,
  % use Qs to dispatch Ss
  match_literals(Ss, Qs, SideLits, no_alternative),
  apply_premise(Side, Ys, SideLits, SideTerm),
  % consider rewriting either L -> R or R -> L
  symmetric(L = R, From = To, SideTerm, RwTerm),
  % consider symmetry of the rewritten term
  symmetric(P, PBefore, PTerm, MainTerm),
  % rewrite PBefore into PAfter
  rewrite(From, To, RwTerm, PBefore, PAfter, MainTerm, Proof),
  % use Qs to dispatch Rs - each Qi may have to _also_ be rewritten
  match_literals(Rs, Qs, MainLits, rewrite_literal_back(From, To, sym(RwTerm), Qs)),
  !,
  apply_premise(Main, Xs, MainLits, PTerm).
*/

/*
unit_resulting_resolution(Ls, _, P, Proof) :-
  symmetric(P, Goal, N, Proof),
  member(N-Goal, Ls).
unit_resulting_resolution(Ls, Premises, P, Proof) :-
  symmetric(P, Goal, Term, Proof),
  select(Use, Premises, Remaining),
  step(Use, !Xs: Qs ==> Goal2, _),
  unify_with_occurs_check(Goal, Goal2),
  maplist(unit_resulting_resolution(Ls, Remaining), Qs, SubProofs),
  apply_premise(Use, Xs, SubProofs, Term).

% give a proof term (simplified later) for rewriting:
% From -> To (justified by EqProof)
% in LBefore (justified by LProof)
% to obtain LAfter
rewrite(From, To, EqProof, LBefore, LAfter, LProof, subst('$CONTEXT'(Context), EqProof, LProof)) :-
  % since these are assumed to be literals, rewrite under one level of congruence
  replace_under(From, To, LBefore, LAfter, Context).

% rewrite one of Qs backwards (!) to get After
rewrite_literal_back(From, To, EqTerm, Qs, After, Proof) :-
  member(N-L, Qs),
  symmetric(L, Before, N, BeforeTerm),
  rewrite(To, From, EqTerm, Before, After, BeforeTerm, Proof).

% dispatch a literal by reflexivity
refl(X = X, refl).

% ER-like steps
equality_resolution(Qs ==> P, Name, Proof) :-
  step(Name, !Xs: Rs ==> P2, _),
  % P will not be refl'd but may be symmetric
  symmetric(P, P2, Term, Proof),
  % use either Qs or refl to dispatch Rs
  match_literals(Rs, Qs, Lits, refl),
  !,
  apply_premise(Name, Xs, Lits, Term).

% unify rhs with '_'
blank(_, '_').
% pattern-match at this argument position and call it 'x'
pattern_match([L|Ls], [R|_], L, R, [x|Ps]) :- maplist(blank, Ls, Ps).
% no match at this argument position, continue
pattern_match([_|Ls], [_|Rs], L, R, ['_'|Ps]) :- pattern_match(Ls, Rs, L, R, Ps).

ta_injectivity(Qs ==> P, Name, Proof) :-
  step(Name, !Xs: Rs ==> (L = R), _),
  match_literals(Rs, Qs, Lits, no_alternative),
  apply_premise(Name, Xs, Lits, EqTerm),
  L =.. [Constructor|LArgs],
  R =.. [Constructor|RArgs],
  symmetric(P, LProj = RProj, cong('$PROJ'(Pattern), EqTerm), Proof),
  pattern_match(LArgs, RArgs, LProj, RProj, Fields),
  Pattern =.. [Constructor|Fields].
*/

% the big ol' dispatch based on the inference rule
%
% inputs can be used directly
prove(!Xs: C, input(Name), Proof) => apply_premise(Name, Xs, C, Proof).
/*
% definitions follow from reflexivity
% (since they are defined by Agda's definition mechanism)
prove(_, definition_introduction(_), Proof) => Proof = refl.
% definition *folding* is simply the original premise, since Agda will compute through defs
prove(!Xs: Qs ==> _, definition_folding([Parent|_]), Proof) => apply_premise(Parent, Xs, Qs, Proof).
% the negated conjecture ends up as P => P, which is the identity function
prove(![]: ['$LIT'(0)-P] ==> P, negated_conjecture(_), Proof) => Proof = '$LIT'(0).
*/
% various things that should be trivial
prove(!_: F, flattening([Name]), Proof) => variant(F, Name, Proof).
prove(!_: F, cnf_transformation([Name]), Proof) => variant(F, Name, Proof).
prove(!_: F, reorient_equations([Name]), Proof) => variant(F, Name, Proof).
prove(!_: F, condensation([Name]), Proof) => variant(F, Name, Proof).
prove(!_: F, duplicate_literal_removal([Name]), Proof) => variant(F, Name, Proof).
prove(!_: F, factoring([Name]), Proof) => variant(F, Name, Proof).
% resolution-like things
prove(!_: F, resolution([P1, P2]), Proof) => resolution(F, [P1, P2], Proof).
prove(!_: F, forward_subsumption_resolution([P1, P2]), Proof) => resolution(F, [P1, P2], Proof).
prove(!_: F, backward_subsumption_resolution([P1, P2]), Proof) => resolution(F, [P1, P2], Proof).
prove(!_: F, forward_literal_rewriting([P1, P2]), Proof) => resolution(F, [P1, P2], Proof).
/*
% unit resulting resolution
prove(!_: Qs ==> P, unit_resulting_resolution(Premises), Proof) => unit_resulting_resolution(Qs, Premises, P, Proof).
*/

% paramodulation-like things
prove(!_: F, superposition([P1, P2]), Proof) => paramodulation(F, P1, P2, Proof).
prove(!_: F, forward_demodulation([P1, P2]), Proof) => paramodulation(F, P1, P2, Proof).
prove(!_: F, backward_demodulation([P1, P2]), Proof) => paramodulation(F, P1, P2, Proof).
/*
% ER-like things
prove(!_: F, equality_resolution([Name]), Proof) => equality_resolution(F, Name, Proof).
prove(!_: F, trivial_inequality_removal([Name]), Proof) => equality_resolution(F, Name, Proof).
% term algebra things
prove(!_: F, term_algebras_injectivity_([Name]), Proof) => ta_injectivity(F, Name, Proof).
% used for Agda function definitions, always just by reflexivity
prove(_, agda_equation, Proof) => Proof = refl.
*/
% give up
prove(_, Record, Proof) => Proof = '$FAILED'(Record).

/********************************************************************************
 * Proof printing
 ********************************************************************************/

% simplify Agda terms according to various rules
% in particular, replace subst with some combination of trans/cong/sym where possible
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

% try and show that some domain of discourse is inhabited:
% using a variable that's in scope
inhabit(Xs, X, T) :- member(X : T, Xs).
% using a constant from the signature
inhabit(_, X, T) :- type(X, T).
% give up, a hole for the user to fill
inhabit(_, ?, _).

% ensure that all remaining (Prolog) variables in a proof term are filled
% at this point, Prolog variables represent "don't care" terms for Vampire:
% - consider deriving falsum from ![X]: p(X) and ![Y]: ~p(Y) -
% but Agda insists on an inhabitant, so we gotta go find one
fill_remaining_variables(Xs, X : T), var(X) => inhabit(Xs, X, T).
fill_remaining_variables(Xs, T), nonvar(T) =>
  T =.. [_|Ts],
  maplist(fill_remaining_variables(Xs), Ts).
fill_remaining_variables(_, _) => true.

% if required for the rest of the step, introduce a definition
introduce_definition_if_necessary(definition_introduction(F), _, L = R) =>
  select(T, [L, R], [Definition]),
  T =.. [F|Xs],
  !,
  format("  ~w = ~@\n", [F, agda(^Xs: Definition)]).
introduce_definition_if_necessary(_, _, _) => true.

% reconstruct and print a single proof step
print_step(Name, !Xs: C, Record) :-
  numbervars(Xs),
  enumerate_literals(C, Ls),
  % introduce_definition_if_necessary(Record, Xs, P),
  format(
    "  ~w : ~@\n",
    [Name, agda(!Xs: C)]
  ),
  prove(!Xs: Ls, Record, Proof),
  fill_remaining_variables(Xs, Proof),
  simplify(Proof, Simplified),
  format(
    "  ~w~@~@ = ~@\n",
    [Name, maplist(space_then_agda, Xs), maplist(space_then_agda, Ls), agda(Simplified)]
  ).

/********************************************************************************
 * Preprocessing and the main loop
 ********************************************************************************/

% insert proof steps into our own records as input(Name, Formula, Record) triples
% conjectures get ignored as the negated conjecture will show up
load(_, conjecture, _, _) :- !.
load(Name, _, Formula, Record) :- assert(input(Name, Formula, Record)).

load(end_of_file) :- !.
% type declaration stored in TPTP syntax
% implicit $i types resolved later
load(tff(_, type, F : T)) :- !, assert(type(F, T)), load_all.
load(tff(Name, Role, Formula, Record)) :- load(Name, Role, Formula, Record), load_all.
load(fof(Name, Role, Formula, Record)) :- load(Name, Role, Formula, Record), load_all.
load(cnf(Name, Role, Formula, Record)) :- load(Name, Role, Formula, Record), load_all.

% load everything available from stdin
load_all :-
  read(Atom),
  % load should call load_all again, except on EOF
  load(Atom).

% go looking for something that looks like a goal
find_goal(Goal) :-
  % should have been negated at some point
  input(_, Negated, inference(negated_conjecture, _, _)),
  % and be ground
  ground(Negated),
  % so un-negate it and we're done
  negation(Negated, Goal), !.
% handle the TPTP CNF case:
% this is a bit wonky as the input already contains (one or more) negated_conjectures,
% and it's unclear which one we should take aim at
% hack: assume we're trying to show falsum instead
find_goal(⊥).

% prefix step names to avoid name clashes
namespace_step(Name, Namespaced) :- atom_concat('vampagda-', Name, Namespaced).
% TPTP is vexing for axioms as they live in an implicitly different namespace in the TPTP world,
% but Agda disagrees
namespace_axiom(Name, Namespaced) :-
  % check for running standalone (otherwise we want axiom names to line up!)
  getenv("VAMPAGDA_STANDALONE", _), !,
  atom_concat('vampagda-axiom-', Name, Namespaced).
% if not running standalone
namespace_axiom(Name, Name).

% transform various proof records into an appropriate unified record
process_inference(file(_, Name), agda_equation) :- sub_atom(Name, _, _, _, '-clause-'), !.
process_inference(file(_, Name), input(Namespaced)) :- namespace_axiom(Name, Namespaced).
process_inference(inference(Rule, _, Premises), Record) :-
  Rule =.. [RuleName|_],
  maplist(namespace_step, Premises, Namespaced),
  Record =.. [RuleName|[Namespaced]].
process_inference(introduced(definition, [new_symbols(_, [F])], _), definition_introduction(F)) :-
  assert(defined(F)).

% if running standalone for testing, print a suitable prelude
print_prelude :-
  getenv("VAMPAGDA_STANDALONE", _),
  !,
  format("\
open import Relation.Binary.PropositionalEquality

postulate
  ɩ : Set
"),
  goal(Goal),
  % for any undeclared symbols in the goal, give them a default type
  forall(contains_function(Function/Arity, ![]: [Goal]), ensure_typed($i, Function, Arity)),
  forall(contains_predicate(Predicate/Arity, ![]: [Goal]), ensure_typed($o, Predicate, Arity)),
  % assert that iota at least is inhabited
  assert(type(inhabit, $i)),
  forall((type(Name, Type), \+defined(Name)), format("  ~w : ~@\n", [Name, agda(Type)])),
  forall(step(_, Formula, input(Name)), (numbervars(Formula), format("  ~w : ~@\n", [Name, agda(Formula)]))),
  format("\n\nvampagda-goal : ~@\nvampagda-goal = ", [agda(Goal)]).
% otherwise do nothing
print_prelude.

% compute the default type for a predicate or function with n arguments
default_type(Range, 0, Range).
default_type(Range, 1, $i > Range).
default_type(Range, N, ($i * Domain) > Range) :-
  N > 1,
  M is N - 1,
  default_type(Range, M, Domain > Range).

% ensure every symbol is typed, assigning a default type if not
ensure_typed(_, Symbol, _) :- type(Symbol, _), !.
ensure_typed(Range, Symbol, Arity) :-
  default_type(Range, Arity, Type),
  assert(type(Symbol, Type)).

% convert an input(...) record into a step(...) record
process_input(Name, Formula, Inference) :-
  % print([Name, Formula, Inference]), nl,
  % convert arbitrary clause-shaped things into an internal clause
  ensure_universal(Formula, !Xs: F),
  literals(F, Clause),
  % clean up a bit
  process_inference(Inference, Record),
  namespace_step(Name, Namespaced),
  % actually insert the step(...) record
  assert(step(Namespaced, !Xs: Clause, Record)),
  % for any undeclared symbols in the clause, give them a default type
  forall(contains_function(Function/Arity, !Xs: Clause), ensure_typed($i, Function, Arity)),
  forall(contains_predicate(Predicate/Arity, !Xs: Clause), ensure_typed($o, Predicate, Arity)).

main :-
  set_prolog_flag(occurs_check, true),
  % load the proof into `input` tuples in the Prolog database
  load_all,
  % find (the first - should only be one!) goal
  find_goal(Goal),
  assert(goal(Goal)),
  !,
  % process all the input(...)s into step(...)s
  forall(input(Name, Formula, Inference), process_input(Name, Formula, Inference)),
  % based on this, print a prelude if desired
  print_prelude,
  % find falsum
  step(Target, ![]: [], _),
  !,
  % this is what we want to give as "the answer"
  format("~@ where\n", [agda(Target)]),
  % then print justifications for each step
  forall(step(Name, Step, Record), print_step(Name, Step, Record)),
  !.

:-initialization(main, main).
