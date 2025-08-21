:- consult(tptp).
:- dynamic(step/5).

/********************************************************************************
 * utility predicates
 ********************************************************************************/

% is a formula positive?
% assumes no double-negations
positive(!_: F) => positive(F).
positive(~_) => false.
positive(_ != _) => false.
positive(_ = _) => true.
positive($false) => false.
positive(_) => true.

% consider both orientations of a literal on backtracking
symmetric(F, F, Premise, Premise).
symmetric(L = R, R = L, Premise, sym(Premise)).

% strip sort annotations from a variable
ignore_sort(X : _, Y) => X = Y.
ignore_sort(X, Y) => X = Y.

% strip negation from a formula
ignore_negation(L != R, L = R) :- !.
ignore_negation(~L, L) :- !.
ignore_negation(F, F).

% decompose a universal quantifier
universal(!Xs : F, Ys, F) :- !, maplist(ignore_sort, Xs, Ys).
universal(F, [], F).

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
% special-case equations
agda(L = R) => format("~@ ≡ ~@", [agda(L), agda(R)]).
% variables should be bound with Prolog numbervars first
agda('$VAR'(N)) => format("x~d", [N]).
% general terms
agda(T), nonvar(T) =>
  T =.. [F|Args],
  format("(~w~@)", [F, maplist(space_then_agda, Args)]).

space_then_agda(T) :- format(" ~@", [agda(T)]).

% output Agda type-decl "Name : Formula"
% also canonically number variables in Formula
agda_type(Name, [], F) :- format("  ~w : ~@\n", [Name, agda(F)]).
agda_type(Name, Xs, F) :-
  numbervars(Xs, 0, _),
  format("  ~w : ∀~@ → ~@\n", [Name, maplist(space_then_agda, Xs), agda(F)]).

% invoke agda_type, then print "Name x y z ... = " ready for a proof term
agda_prefix(Name, Xs, F) :-
  agda_type(Name, Xs, F),
  format("  ~w~@ = ", [Name, maplist(space_then_agda, Xs)]).

% use an existing Agda lemma
% any remaining Prolog variables are dont-cares but need to be inhabited
agda_premise(Premise) :-
  term_variables(Premise, Vars),
  maplist(=(inhabit), Vars),
  agda(Premise).

/*
Print the Agda proof term for a rewrite step.
Might specially handle some cases in future.
*/
agda_rw(L = R, Side, Main) :-
  !,
  format("rw (λ ❌ → ~@) (λ ❌ → ~@) ~@ ~@", [
    agda(L), agda(R),
    agda_premise(Main),
    agda_premise(Side)
  ]).
agda_rw(F, Side, Main) :-
  format("rw (λ ❌ → ~@) ~@ ~@", [
    agda(F),
    agda_premise(Main),
    agda_premise(Side)
  ]).

/********************************************************************************
 * proof rotation: convert a backwards proof into a forwards proof
 ********************************************************************************/

% assert a 'step' tuple into the Prolog database
% the order of assertions should be a topological sort of the proof DAG
assert_step(Name, Formula, Rule, Premises) :-
  universal(Formula, Xs, F),
  assert(step(Name, Xs, F, Rule, Premises)).
assert_step(Name, Formula, inference(Rule, _, Premises)) :- assert_step(Name, Formula, Rule, Premises).
assert_step(Name, Formula, file(_, Premise)) :- assert_step(Name, Formula, given, Premise).

% Name is obtained by forward reasoning
forward_step(Name, Formula, Inference) :-
  input(Name, Role, Formula, Inference),
  Role \== conjecture,
  positive(Formula).

/*
 * Turn inferences of the form
 *
 * ~F    G1, G2, ... Gn
 * --------------------
 *        ~F'
 *
 * into a "forward" inference of the form
 *
 * F'    G1, G2, ... Gn
 * --------------------
 *        F
 */
rotate_proof([Goal], file(_, _), Goal) :- !.
rotate_proof([Goal], inference(negated_conjecture, _, _), Goal) :- !.
rotate_proof(Parent, inference(Rule, _, Premises1), Goal) :-
  % there should be exactly one negative premise, find it...
  select(Name2, Premises1, Rest),
  input(Name2, _, Formula2, Inference2),
  \+positive(Formula2),
  !,
  % ...got it, now continue
  append(Parent, Rest, Premises2),
  ignore_negation(Formula2, F),
  assert_step(Name2, F, Rule, Premises2),
  rotate_proof([Name2], Inference2, Goal).

% rotate the proof held in the Prolog database and unify Goal with the name of the goal
rotate_proof(Goal) :-
  % forward steps first
  forall(forward_step(Name, Formula, Inference), assert_step(Name, Formula, Inference)),
  % find root of refutation
  input(_, _, $false, Inference),
  % chase it back up to the goal
  rotate_proof([], Inference, Goal).

/********************************************************************************
 * proof printing using the step tuples in the database
 ********************************************************************************/

immediate_from_parent(cnf_transformation).
immediate_from_parent(flattening).
immediate_from_parent(subsumption_resolution).

superposition(superposition).
superposition(forward_demodulation).
superposition(backward_demodulation).

print_step(Vars, _, given, Given) =>
  format("maybe_sym (~w~@)", [Given, maplist(space_then_agda, Vars)]).
print_step(_, F, Rule, [Main]), immediate_from_parent(Rule) =>
  step(Main, Vars, F, _, _),
  Premise =.. [Main|Vars],
  agda_premise(Premise).
print_step(_, _, immediate_from_parent_inequality_removal, []) => format("refl").
print_step(_, Rewritten, Rule, [Main, Side]), superposition(Rule) =>
  step(Main, MainVars, Rewrite, _, _),
  step(Side, SideVars, Equation, _, _),
  SidePremise =.. [Side|SideVars],
  MainPremise =.. [Main|MainVars],
  % consider both orientations of main and side premises...
  symmetric(Equation, From = To, SidePremise, SideSym),
  symmetric(Rewrite, In, MainPremise, MainSym),
  % ...and work out how to do the replacement
  replace(From, To, In, Rewritten, Context),
  % when we get here, cut!
  % we don't care how it was rewritten, just that it was
  !,
  agda_rw(Context, SideSym, MainSym).
print_step(_, _, Rule, Premises) =>
  % leave a hole for when we goofed
  format("? -- ~w ~w", [Rule, Premises]).

print_step(Name, Vars, Formula, Rule, Premises) :-
  agda_prefix(Name, Vars, Formula),
  print_step(Vars, Formula, Rule, Premises),
  nl.

main :-
  % load the proof into `input` tuples in the Prolog database
  load_all,
  % rotate it into a constructive proof in `step` tuples
  rotate_proof(Goal),
  % Goal is now the thing we want to show
  format("maybe_sym ~w where\n", [Goal]),
  % print every step out and justify it in the Agda "where" clause
  forall(step(Name, Vars, Formula, Rule, Premises), print_step(Name, Vars, Formula, Rule, Premises)).

:-initialization(main, main).
