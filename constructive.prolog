:- consult(tptp).
:- dynamic(input/4).
:- dynamic(proven/1).

agda(L = R) => format("~@ ≡ ~@", [agda(L), agda(R)]).
agda(!Xs: F) => format("∀~@ → ~@", [maplist(space_then_agda, Xs), agda(F)]).
agda(X : _) => format("~@", [agda(X)]).
% variables should be bound with numbervars first
agda('$VAR'(N)) => format("x~d", [N]).
agda(T), nonvar(T) =>
  T =.. [F|Args],
  format("(~w~@)", [F, maplist(space_then_agda, Args)]).

space_then_agda(T) :- format(" ~@", [agda(T)]).

agda_symmetric(T, lr) :- agda(T).
agda_symmetric(T, rl) :- agda(sym(T)).

% output Agda type-decl "Name : Formula"
% also canonically number variables in Formula
agda_type(Name, Formula) :-
  numbervars(Formula, 0, _),
  format("  ~w : ~@\n", [Name, agda(Formula)]).

% invoke agda_type, then print "Name x y z ... = " ready for a proof term
agda_prefix(Name, F) :-
  agda_type(Name, F),
  quantified(F, Xs, _),
  format("  ~w~@ = ", [Name, maplist(space_then_agda, Xs)]).


% leave a hole for when we goofed
todo(X) :- format("? -- ~w\n", [X]).

/*
replace(From, To, S, T, C)

Is it possible to make S into T by rewriting From into To?
T is assumed to be ground (as a result of numbervars).
C is a 'context' i.e. S, with holes punched in it where a rewrite happens.
'❌' marks the spot.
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

instantiate(Premise, Terms, Result) :-
  term_variables(Terms, Vars),
  maplist(=(inhabit), Vars),
  Result =.. [Premise|Terms].

/*
Print the Agda proof term for a rewrite step, specially handling some cases.

*/
rw(Side, FlipSide, Main, FlipMain, L = R) :-
  format("rw (λ ❌ → ~@) (λ ❌ → ~@) ~@ ~@\n", [
    agda(L), agda(R),
    agda_symmetric(Main, FlipMain),
    agda_symmetric(Side, FlipSide)
  ]).

/*
Produce an Agda proof term for a rewrite step.

s[l] = t[l]    l = r
--------------------
   s[r] = t[r]

modulo some unification - luckily, Prolog does that bit for us.

Main - the name of the premise that will be rewritten
Side - the name of the premise that will do the rewriting
Conclusion - the name of the present goal
QRewrite - the (quantified) formula corresponding to Main
QRewritten - the (quantified) formula corresponding to Conclusion

NB for backward rewrites, the proof DAG is rotated, so neither
input(Main, _, QRewrite, _).
nor
input(Conclusion, _, QRewritten, _).
hold.
*/
rewrite(Main, Side, Conclusion, QRewrite, QRewritten) :-
  agda_prefix(Conclusion, QRewritten),
  input(Side, _, QEquation, _),
  quantified(QRewrite, MainVars, Rewrite),
  quantified(QRewritten, _, Rewritten),
  quantified(QEquation, SideVars, Equation),
  % consider both orientations of main and side premises...
  symmetric(Equation, From = To, EquationLR),
  symmetric(Rewrite, Rewrite2, RewriteLR),
  % ...and work out how to do the replacement unification, by search
  replace(From, To, Rewrite2, Rewritten, Context),
  % when we get here, cut!
  % we don't care how it was rewritten, just that it was
  !,
  % Agda instantiations of main and side premises
  instantiate(Side, SideVars, SideTerm),
  instantiate(Main, MainVars, MainTerm),
  rw(SideTerm, EquationLR, MainTerm, RewriteLR, Context).

/*
Perform a forward rewrite step with positive equations.

First, recursively prove main/side premises, then invoke rewrite.
*/
forward_rewrite(Main, Side, Conclusion) :-
  forward_if_not_already(Side),
  forward_if_not_already(Main),
  input(Conclusion, _, Rewritten, _),
  input(Main, _, Rewrite, _),
  rewrite(Main, Side, Conclusion, Rewrite, Rewritten).

/*
trivial rules:
- rectification
- flattening
*/
forward_trivial(Conclusion, Formula, Parent) :-
  forward_if_not_already(Parent),
  agda_type(Conclusion, Formula),
  format("  ~w = ~w\n", [Conclusion, Parent]).

/*
Prove positive statements forwards, from the axioms.
*/
% axiom
forward(Conclusion, Formula, file(_, Original)) =>
  agda_prefix(Conclusion, Formula),
  quantified(Formula, Vars, _),
  format("maybe_sym (~w~@)\n", [Original, maplist(space_then_agda, Vars)]).
% CNF (but assume UEQ so should just be a variant)
forward(Conclusion, QFormula, inference(cnf_transformation, _, [Parent])) =>
  forward_if_not_already(Parent),
  agda_prefix(Conclusion, QFormula),
  input(Parent, _, QVariant, _),
  quantified(QFormula, _, Formula),
  quantified(QVariant, Ys, Formula),
  format("~w~@\n", [Parent, maplist(space_then_agda, Ys)]).
% rewrite rules
forward(Conclusion, _, inference(forward_demodulation, _, [Main, Side])) =>
  forward_rewrite(Main, Side, Conclusion).
forward(Conclusion, _, inference(superposition, _, [Main, Side])) =>
  forward_rewrite(Main, Side, Conclusion).
% trivial rules
forward(Conclusion, Formula, inference(rectify, _, [Parent])) =>
  forward_trivial(Conclusion, Formula, Parent).
forward(Conclusion, Formula, inference(flattening, _, [Parent])) =>
  forward_trivial(Conclusion, Formula, Parent).
% other
forward(Conclusion, Formula, Info) =>
  agda_prefix(Conclusion, Formula),
  todo([forward, Conclusion, Formula, Info]).

% invoke forward if we didn't already prove Name
forward_if_not_already(Name) :- proven(Name), !.
forward_if_not_already(Name) :-
  input(Name, _, Formula, Info),
  forward(Name, Formula, Info),
  assert(proven(Name)).

strip_negation(L != R, L = R) :- !.
strip_negation(~L, L) :- !.
strip_negation(F, F).

/*
Perform a backward rewrite step:

From Vampire's perspective:

s[l] != t[l]      l = r
-----------------------
      s[r] != t[r]

From Agda's perspective:

s[r] = t[r]       l = r
-----------------------
      s[l] = t[l]

First, prove the side premise, then invoke rewrite, then recursively show the main premise.
*/
backward_rewrite(Main, Side, Conclusion) :-
  forward_if_not_already(Side),
  input(Conclusion, _, Rewritten_, Inference),
  strip_negation(Rewritten_, Rewritten),
  input(Main, _, Rewrite_, _),
  strip_negation(Rewrite_, Rewrite),
  rewrite(Main, Side, Conclusion, Rewrite, Rewritten),
  backward(Conclusion, Inference).

/*
trivial rules:
- flattening (nothing to do, already in CNF)
- CNF transformation (nothing to do, already in CNF and ground)
*/
backward_trivial(Conclusion, Parent) :-
  input(Parent, _, NFormula, Inference),
  strip_negation(NFormula, Formula),
  agda_prefix(Parent, Formula),
  format("~w\n", Conclusion),
  backward(Parent, Inference).

/*
Chase negative statements backwards, from falsum to the conjecture.
*/
backward(_, file(_, _)) => true.
backward(_, inference(negated_conjecture, _, _)) => true.
% trivial rules
backward(Conclusion, inference(cnf_transformation, _, [Parent])) =>
  backward_trivial(Conclusion, Parent).
backward(Conclusion, inference(flattening, _, [Parent])) =>
  backward_trivial(Conclusion, Parent).
% rewrite rules
backward(Conclusion, inference(forward_demodulation, _, [Main, Side])) =>
  backward_rewrite(Conclusion, Side, Main).
backward(Conclusion, inference(superposition, _, [Main, Side])) =>
  backward_rewrite(Conclusion, Side, Main).
backward(Conclusion, Inference) => todo([todo_backward, Conclusion, Inference]).

% transform refuting t != t into a proof of t = t
refl(Name) :-
  input(Name, _, NFormula, Inference),
  strip_negation(NFormula, Formula),
  agda_prefix(Name, Formula),
  format("refl\n"),
  backward(Name, Inference).

% transform refuting s != t with s = t into a proof of s = t
falsum_by_resolution(Axiom, Goal) :-
  forward_if_not_already(Axiom),
  input(Goal, _, Negative, _),
  strip_negation(Negative, Positive),
  agda_prefix(Goal, Positive),
  input(Axiom, _, QEquation, _),
  quantified(QEquation, Xs, Equation),
  symmetric(Equation, Positive, Flip),
  instantiate(Axiom, Xs, Result),
  format("~@\n", [agda_symmetric(Result, Flip)]).

% start at $false and work backwards
falsum(inference(trivial_inequality_removal, _, [Main])) :- refl(Main).
falsum(inference(subsumption_resolution, _, [P1, P2])) :-
  input(P1, _, F1, _),
  input(P2, _, F2, _),
  (positive(F1), falsum_by_resolution(P1, P2) ; positive(F2), falsum_by_resolution(P2, P1)).

main :-
  load_all,
  input(Conj, negated_conjecture, _, _),
  format("maybe_sym ~w where\n", [Conj]),
  input(_, _, $false, Inference),
  falsum(Inference).

:-initialization(main, main).
