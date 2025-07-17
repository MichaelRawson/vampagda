:-consult(agda).
:-consult(tptp).
:-dynamic(input/4).
:-dynamic(proven/1).

agda(L = R) => format("~@ ≡ ~@", [agda(L), agda(R)]).
agda(!Xs: F) => format("∀~@ → ~@", [agda_list(Xs), agda(F)]).
% variables should be bound with numbervars first
agda('$VAR'(N)) => format("x~d", [N]).
agda(T), nonvar(T) =>
  T =.. [F|Args],
  format("(~w~@)", [F, agda_list(Args)]).

agda_list([]).
agda_list([T|Ts]) :- format(" ~@~@", [agda(T), agda_list(Ts)]).

agda_symmetric(T, lr) :- agda(T).
agda_symmetric(T, rl) :- agda(sym(T)).

% output Agda type-decl "Name : Formula"
% also canonically number variables in Formula
agda_type(Name, Formula) :-
  numbervars(Formula, 0, _),
  %ignore_negation(Formula, F),
  format("  ~w : ~@\n", [Name, agda(Formula)]).

% invoke agda_type, then print "Name x y z ... = " ready for a proof term
agda_prefix(Name, F) :-
  agda_type(Name, F),
  quantified(F, Xs, _),
  format("  ~w~@ = ", [Name, agda_list(Xs)]).


% leave a hole for when we goofed
todo(X) :- format("? -- ~w\n", [X]).

/*
replace(From, To, S, T, C)

Is it possible to make S into T by rewriting From into To?
T is assumed to be ground (as a result of numbervars).
C is a 'context': S, with holes punched in it where a rewrite happens - 'x' marks the spot.
*/
% S is the same as T here
replace(_, _, T, T, T).
% rewrite
replace(From, T, S, T, x) :-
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
  format("rw ~@ (λ x → ~@) ~@\n", [
    agda_symmetric(SideTerm, EquationLR),
    agda(Context),
    agda_symmetric(MainTerm, RewriteLR)
  ]).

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
Prove positive statements forwards, from the axioms.
*/
% axiom
forward(Conclusion, Formula, file(_, Original)) =>
  agda_type(Conclusion, Formula),
  format("  ~w = ~w\n", [Conclusion, Original]).
% rewrite rules
forward(Conclusion, _, inference(forward_demodulation, _, [Main, Side])) =>
  forward_rewrite(Main, Side, Conclusion).
forward(Conclusion, _, inference(superposition, _, [Main, Side])) =>
  forward_rewrite(Main, Side, Conclusion).
% other
forward(Conclusion, Formula, Info) => todo([forward, Conclusion, Formula, Info]).

% invoke forward if we didn't already prove Name
forward_if_not_already(Name) :- proven(Name), !.
forward_if_not_already(Name) :-
  input(Name, _, Formula, Info),
  forward(Name, Formula, Info),
  assert(proven(Name)).

strip_negation(L != R, L = R) :- !.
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
Chase negative statements backwards, from falsum to the conjecture.
*/
backward(_, file(_, _)) => true.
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

% start at $false and work backwards
falsum(inference(trivial_inequality_removal, _, [Main])) => refl(Main).

main :-
  load_all,
  input(Conj, negated_conjecture, _, _),
  format("~w where \n", [Conj]),
  input(_, _, $false, Inference),
  falsum(Inference).

:-initialization(main, main).
