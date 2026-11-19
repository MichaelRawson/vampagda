Review #135A
===========================================================================
* Updated: Apr 25, 2026, 09:07:08 Europe/Lisbon

Overall merit
-------------
2. Weak reject

Reviewer expertise
------------------
2. Some familiarity

Paper summary
-------------
The submission "When Agda met Vampire" presents an approach to allow the use of the Vampire prover for some Agda problems. The key contributions are machinery for generating input files for Vampire from Agda definitions and theorems in SMT-LIB format, a script that generates an Agda proof from Vampire output and identifying a fragment of both FOL and DTT for which this process works. The first two functionalities are not integrated into Agda entirely but require the user to specify all necessary types, functions, axioms/assumptions and the goal, manually run Vampire on the output of this, manually run the translation script on Vampire's output and then copy the produced Agda code into the original Agda file. The fragment is that of Horn logic with equality.

Comments for authors
--------------------
This work fits into the scope of ITP and is in general interesting. The case study shows that this approach can generate useful results. I however fail to see the novelty in the contribution. Translations being lightweight on a small fragment is standard, even for more ambitious translations, like the one employed by Sledgehammer, which is lightweight on FOL-formulas, simply leaving them as-is. The fragment also seems pretty small, not translating any dependent type related features at all. While the statement that many problems are of the correct form is believable, many problems are also NOT of that form. Further, soundness of the translation is claimed in the abstract but then never discussed again. In general I see merit in trying to constructivise (ATP) proofs, but here this seems to be largely due to Friedmann and Burel, as you state yourself. The submission is in general well written and I could see an extended version, with more extensive empirical results, a larger translated fragment or similar extensions becoming interesting, but like this I cannot recommend for this paper to be accepted. Below I have left more in-depth comments regarding the submission.

Important content comments:

In the abstract you mention soundness but then never justify the soundness of your translation whatsoever.

In line 142 you claim that propositional equality "asserts that two terms are equal when they reduce to the same normal form". This seems like a very much non trivial meta theorem to me that should at least be backed up by a citation.

In lines 175ff. I do not understand what the type is. Is it an Agda type? If yes what does it look like? How does it represent a subset of SMT-LIB programs. What even is an SMT-LIB program? If there are answers to these questions they should appear in the text.

In lines 283ff. it is not clear to me if the programmer needs to write this "ze-uniq-v" themselves or if this happens automatically. This is a crucial to the usability of the program.

Further textual comments:

- The introduction does not include any citations regarding tools mentioned there (e.g. Lean, Agda, Rocq, Sledgehammer, CoqHammer and more), I believe that there should be such citations for these but I realise that maybe this was possibly done in the effort to anonymise the paper for review.
- l. 77: The use of "conceit" puzzles me here, I have never seen this word in this context and don't even 100% understand the meaning in this sentence after looking it up and even though I know the word as used in different contexts. Maybe use a bit more well-known phrasing here to aid understandability.
- l. 99: Similar thing for "elide" here, even though at least after looking the word up this time I understood the sentence. Maybe use "omit" instead.
- l. 100: An uncharitable reading of this sentence allows for questioning whether or not negative head literals exists, maybe "... positive literal, called the 'head' literal." could clear this confusion up.
- l. 102f.: Maybe mention that Q is the head literal here.
- Sec. 2.1 may benefit from a reference to a more in-depth explanation of Horn Logic.
- l. 162: "and because one author was familiar with its behaviour" is of course a good reason for using the tool, but uninteresting in regards to this paper. You should just remove this.
- l. 164f.: "uses a similar calculus" -> "based on a similar calculus", possibly one could mention superposition in this paragraph and make this more concrete then.
- l. 166: "by translating Horn clauses" it could be made more clear in the text, without looking at the citation title, what you translate the Horn clauses into.
- l. 168f.: Why is it interesting that you do the clarifications "given the audience"? Just make the clarifications. Also sounds very condescending.
- l. 176ff.: As you mention later, Vampire proves by refutation. This is inherently classical, since you prove a double negation and infer the original from this. This fact should be mentioned here as well.
- l. 187: You never use "falsum" again, why mention it here? If it is meant to clarify that the empty clause signifies falsity, using the more common "false" or "falsity" could be desirable.
- l. 188.3: "this can be" -> "these can be"
- l. 236: "definition quote" -> "definition, quote"
- l. 275f.: Something is wrong in the sentence, if "translate" is supposed to stay there, it is also misspelled.
- l. 245-254: Is the right hand side just what the SMT-LIB representation is supposed to look like or is this actual output generated by your program? This should be clarified.
- l. 285: "As can be seen", how am I supposed to see that the rest is performed automatically?
- l. 288: You use "kfun-ty" here but only introduced "kfun" earlier. Is this the same thing? Is it something different? If the latter is true then you should explain what it does.
- l. 290: "the following SMT-LIB" what? An object is missing here.
- l. 297: "restart afresh" seems redundant and also non-standard. If you want to say it like this maybe use "anew" or just leave out the word.
- footnote 5: Why is this relevant?
- l. 302: How can an inference be surprising? And surprising how? Is it surprising that it comes up, that it holds or something else entirely?
- l. 323.1: "we we" -> "we"
- l. 404: "neither" -> "either", you have a double negation here but only seem to want one. Also "goal" -> "goals".
- l. 418: "Finally we" -> "Finally, we"
- l. 471: "et al" -> "et al."

Meta-Review: Comments for authors
---------------------------------
We thank the authors for their submissions. While there are obviously some challenges in integrating Vampire with Agda, the consensus that emerged during the discussion is that the theoretical contributions are limited, the practicality is also limited (no dependent types), and the automation does not seem to be over and above what is available in some other systems (e.g., via CoqHammer or LeanHammer). Thus, the contribution is quite Agda-specific.


* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *


Review #135B
===========================================================================

Overall merit
-------------
3. Weak accept

Reviewer expertise
------------------
3. Knowledgeable

Paper summary
-------------
This paper seeks to automate proof search in Agda, using Vampire as a backend to construct proof terms. The main conceptual tool used to achieve this is by a reduction to a restricted yet relatively expressive fragment of Agda which the authors identify as "essentially equational Horn". In practice, this is done by converting Agda code to the SMT-LIB format, and then reconstruct a proof by having Vampire output a proof via the TSTP (Thousands of Solutions from Theorem Provers) / Prolog frontend.

Comments for authors
--------------------
This paper's contribution is certainly interesting and deserves publication, since it provides a solid and well-explained case for integrating Agda with ATPs like Vampire. At the same time the presentation is somewhat lacking and the paper definitely needs to be improved.

Some of this paper's strong points:
- The use case of roots of unity is compelling, and clearly shows how/why one might be interested to apply a "bruteforce" approach in Agda, since one does not really expect to get interesting computational content from a proof of the theorems in P14.
- The paper clearly maintains a concrete and actionable approach on how to apply the experience in this report in the real world, e.g., L399 (which however, as mentioned later in the detailed comments, I think should be explained a bit more in detail).

Some of this paper's weaknesses:
- The example of roots of unity is compelling, and given how promising this framework is I think the paper would really benefit from having some more examples of proofs, as opposed to using this much space to talk about details (e.g., L426 onwards) of this specific use-case.
- I think the paper could include more detailed observations on empirical data of the typechecking process (which, as Agda user, could be somewhat worrisome): at L434 it is stated that the generated proofs surpass 3000 lines of code; how slow is this typechecking process? Are the simplification steps and cut elimination steps for proofs (mentioned later) inevitable or skippable? This can be checked from the artifact but it should be reported more in detail in the paper too.
- A somewhat minor point: it is pretty well-known in the Agda community that the current Auto tools in Agda are very very limited in scope and certainly do not resemble anything like what is proposed here; this might not be apparent to the larger ATP community and I think it would be worth drawing a comparison to. I don't think it would be too difficult to find examples where Agsy/current tools in Agda manage to prove something that this tool can't, and (more importantly) vice versa.

General comments:
- One of the key implementation aspects this work revolves around is the choice of using the TPTP framework as the intermediate representation for proofs, which are them converted into Agda. I think this choice should mentioned more explicitly in the introduction, since it's the only missing piece someone knowledgeable in the area misses in order to immediately understand the high-level picture of the project. Also, as an outsider from the ATP community, it is not clear to me from the paper how ATP-agnostic this approach is; intuitively I would say it is, but perhaps there are non-trivial idiosyncracies related to Vampire.
- It would be good to add a condensed example to show what the final Agda proof looks like, at least to give a general impression of what the user should expect. Ultimately this is connected to the fact that Agda users almost always have to add/include proofs in Agda code, and often are interested in the ideas of the proof itself. Although, it is clear by looking at the artifact that the proof is machine generated and not so easy to extract insight from.
- Connected to the above point, it would be good to mimick as much as possible the format of equality chain proofs that Agda users already do in the wild: I am talking about this https://github.com/agda/agda-stdlib/blob/master/src/Relation/Binary/Reasoning/Setoid.agda and the example contained there.
- Again connected to the above point, it would be very interesting, perhaps for future work, to extend the framework to deal with setoid reasoning more in general, since in proof assistants without quotients such as Agda and Coq (but not Lean) one typically works with setoids up-to an equivalence relation (i.e., a setoid = set + an eq. rel on it). It should not be too hard to extend the framework to deal with setoids and setoid functions, which pop up in the Agda stdlib all the time and in projects too, e.g., https://github.com/agda/agda-categories/. This of course should be fully transparent to Vampire, it's just a small extension to the Prolog conversion which should then receive the information about which setoid relation to use.
- A technical observation: I believe that the remark on L455 to be particularly important as future work: it is a well-known theoretical result in the community interested in semantics of dependent type theory fact that there is a tight connection between dependent types in their full generality and *essentially algebraic theories*, which is very similar to the Horn clause identified in this paper, but with the main difference that now equations also appear as arguments of functions (i.e., terms into types which are not propositions). An example of essentially algebraic theory is that of categories: two sorts C_obj and C_arr, two functions src,tgt:C_arr -> C_arr and now the composition function depends on the fact that one can only compose two morphisms f,g:C_arr conditionally to src(f) = tgt(g). This idea can be used to do the entirety of dependent type theory, with models in categories with finite limits and Pi types; a reference is Section 5.2 of "Categories with Families: Unityped, Simply Typed, and Dependently Typed" of Castellan-Clairambault-Dybjer. It would be good to clarify in the paper why this conceptually simple change is hard to implement in Vampire: I suppose this is related to the distinction between formulas and terms, but I think it would be good to clarify.

More detailed comments and typos:

275: tranlsate
282: why is the hypothesis named e? Equalities are propositions anyways
331: "agnostic" should be in title case? Unless it refers to a specific theorem in some Agda codebase, for which however there is no link
332: difference -> different
348: "it rhymes" sounds a bit informal to me as a conclusion of a relevant observation, I would recommend changing this
349: "in order" can be removed
364: "e.g." -> ", e.g.,"
399: it would be good to give a brief indication of what each flag refers to and why it's useful in this context
403: should start with "Practical relevance" and "Non-triviality" with uppercase and end with period, as the previous list at 170
404: "built-in proof search" [of Agda] should specify explicitly the name of the procedure, e.g., Agsy along with a version number, since it was recently changed in version 2.7.0 and is based upon Mimer: https://odr.chalmers.se/items/aae6d187-8735-457c-89af-51117409bd51
419: denotes *the* (n+1)-th root of unity
419: maybe add a bib reference to Agda stdlib
427: I would add the theorem statements at the beginning of Section 4 in their own separate environment, and then add a reference to the eight + four theorems later at the end of the section.
432: add a reference to the artifact?
472: et al. requires a period after "al", this should be corrected everywhere
501: add a reference to Agsy


* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *


Review #135C
===========================================================================

Overall merit
-------------
3. Weak accept

Reviewer expertise
------------------
2. Some familiarity

Paper summary
-------------
This paper presents an integration of Automated Theorem Provers (in particular, Vampire) into the dependently typed proof assistant Agda.
The idea is to use Vampire to generate proofs for Agda theories automatically.
In order to do so the authors define a subset of Agda formulas that map to Horn Clauses with some extra features that Vampire supports.
The authors use Agda's reflection, macros and types to embed the translation process in Agda itself.
To translate classical logic proofs into constructive logic ones an encoding of the root goals as tautologies is used.
In addition, to translate the superposition calculus inferences into Agda proof terms a translation calculus is presented that will be executed by using an embedding of Prolog and TSTP logic output format of Vampire.
The authors present an example that checks automatically properties about commutative rings equipped with roots of unity for a specific encoding.

Comments for authors
--------------------
The paper is well written and of interest for the community.
In my opinion, there are only two weak spots in the presentation.
The first one is the justification for the tautology encoding of the root goal.
This justification is presented as trivial symbol manipulation, but some extra properties seem to be required by the small discussion in the subsubsection 3.3.1 (On Friedman).
Maybe a unified presentation of 3.3 and 3.3.1 would be clearer.
The second weak spot is the ground calculus for translating the Proofs to Agda.
The authors leave it to the reader to recreate the general calculus, and they don't provide any examples.
Thus, the paper would be stronger if more examples for the different parts of the integration process were included.

Small issues:

L236 - "definition, quote"
L275 - Fix "Macros tranlsate turn into the element of this type which is subsequently rendered as a string"
L332 - "a difference instance"
(After) L419 - The first occurrence of -omega^f shouln't contain n and k, because you are immediately using thos parameters in the next sentence without introduction.
(Page 13) - "In the middle we we"

