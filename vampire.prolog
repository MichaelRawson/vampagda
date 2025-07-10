%------------------------------------------------------------------------------
%----These are used in the TPTP and need to exist before the 
%----transformations and formats are loaded. They are also declared at 
%----runtime in tptp2X/4.
:-op(70,fx,'$$').
:-op(80,fx,'$').
:-op(80,fx,'#').
:-op(90,xfx,/).     %----Rationals need to bind tighter than =
:-op(100,fx,++).
:-op(100,fx,--).
%----Postfix for !=
:-op(100,xf,'!').
%---- .. used for range in tptp2X. Needs to be stronger than :
:-op(400,xfx,'..').
%----! and ? are of higher precedence than : so ![X]:p(X) is :(![X],p(X))
%----Otherwise ![X]:![Y]:p(X,Y) cannot be parsed.
%----! is fy so Prolog can read !! (blah) as !(!(blah)) and it gets fixed
:-op(400,fy,!).
:-op(400,fx,?).
:-op(400,fx,^).
:-op(400,fx,'!>').
:-op(400,fx,'?*').
:-op(400,fx,'@-').
:-op(400,fx,'@+').
:-op(401,fx,'@@-').
:-op(401,fx,'@@+').
:-op(402,fx,'!!').
:-op(402,fx,'??').
:-op(403,yfx,*).     %----X product
:-op(403,yfx,+).     %----Union
%----= must bind more tightly than : for ! [X] : a = X. = must binder looser
%----than quantifiers for otherwise X = ! [Y] : ... is a syntax error (the =
%----grabs the quantifier). That means for THF it is necessary to bracket 
%----formula terms, e.g., a = (! [X] : p(X))
:-op(405,xfx,'=').
%---!= not possible because ! is special - see postfix cheat :-op(405,xfx,'!=').
:-op(440,xfy,>).     %----Type arrow
%----Made @ stronger than : for TH1 type construction, e.g., rs: stream @ rule
%----Need : stronger than binary connectives for ! [X] : p(X) <=> !Y ...
%----Need ~ and : equal and right-assoc for ![X] : ~p and for ~![X] : ...
:-op(450,fy,~).      %----Logical negation
:-op(450,xfy,:).
:-op(501,yfx,@).
:-op(1102,xfy,'|').
:-op(1102,xfx,'~|').
:-op(1103,xfy,&).
:-op(1103,xfx,~&).
:-op(1104,xfx,=>).
:-op(1104,xfx,<=).
:-op(1105,xfx,<=>).
:-op(1105,xfx,<~>).
:-op(1110,xfx,-->).
:-op(1150,xfx,:=).

:-dynamic(input/4).

load(end_of_file) :- !.
load(tff(Name, Role, Formula, Record)) :- asserta(input(Name, Role, Formula, Record)), load_all.
load(fof(Name, Role, Formula, Record)) :- asserta(input(Name, Role, Formula, Record)), load_all.

load_all :- read(Atom), load(Atom).

:- op(405, xfx, ≡).
:- op(400, fy, ∀).
:- op(450, xfy, →).

agda_variable_list([]).
agda_variable_list([X|Xs]) :- var_number(X, N), format(" x~d", [N]), agda_variable_list(Xs).

agda_term_list([]).
agda_term_list([T|Ts]) :- format(" "), agda(T), agda_term_list(Ts).

agda(L = R) => agda(L), format(" ≡ "), agda(R).
agda(!Xs: F) => format("∀"), agda_variable_list(Xs), format(" → "), agda(F).
agda(T), var_number(T, N) => format("x~d", [N]).
agda(T) =>
  T =.. [F|Args],
  format("(~w", [F]), agda_term_list(Args), format(")").
agda(T) => print(T).

claim(Name, L != R) => claim(Name, L = R).
claim(Name, Formula) =>
  numbervars(Formula, 0, _),
  format("  ~w : ", [Name]),
  agda(Formula), nl,
  format("  ~w = ", [Name]).

justify(_, file(_, Name)) => print(Name).
justify(_, Inference) => print(Inference).

todo(X) :-
  format("? -- "),
  print(X).

prove(_, negated_conjecture, _, _) => true.
prove(Name, axiom, Axiom, file(_, Original)) =>
  claim(Name, Axiom),
  print(Original), nl.
prove(_, _, $false, inference(trivial_inequality_removal, _, [Main])) =>
  input(Main, _, Conclusion, _),
  claim(Main, Conclusion),
  print(refl), nl.
prove(Name, _, _ != _, inference(forward_demodulation, [_, lhs(LHS), target(Target)], [Main, Side])) =>
  input(Main, _, Conclusion, _),
  claim(Main, Conclusion),
  todo([forward_demodulation, LHS, Target, Side, Name]), nl.
prove(Name, _, _ != _, inference(superposition, [_, _, _, lhs(LHS), target(Target)], [Main, Side])) =>
  input(Main, _, Conclusion, _),
  claim(Main, Conclusion),
  todo([superposition, LHS, Target, Side, Name]), nl.
prove(Name, _, !Xs: L = R, inference(forward_demodulation, [_, lhs(LHS), target(Target)], [Main, Side])) =>
  claim(Name, !Xs: L = R),
  todo([forward_demodulation, LHS, Target, Main, Side]), nl.
prove(Name, _, !Xs: L = R, inference(superposition, [_, _, _, lhs(LHS), target(Target)], [Main, Side])) =>
  claim(Name, !Xs: L = R),
  todo([superposition, LHS, Target, Main, Side]), nl.
prove(Name, Role, Formula, Info) => todo([Name, Role, Formula, Info]), nl.

main :-
  load_all,
  input(Conj, negated_conjecture, _, _),
  print(Conj), format(" where \n"),
  forall(input(Name, Role, Formula, Info), prove(Name, Role, Formula, Info)).

:-initialization(main, main).
