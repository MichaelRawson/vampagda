# Supplementary Materials


This folder contains supplementary materials for the paper
135: When Agda met Vampire.

The structure of the folder is as follows.

1. Extraction-related files
   - `Extract.agda` --- an interface to extraction defining
      several useful macros to facilitate translation of Agda
      terms into Vampire terms.
   - `Smt.agda` --- definition of a simple SMT-LIB AST used by
      macros in `Extract.agda` and conversion of ASTs to string.

2. Conversion of Vampire-generated proofs to Agda
   - `vampagda.prolog` --- a prolog script that turns Vampire-generated
     output into an Agda term. Developed and tested with SWI.

3. Case study
   - `ICplx.agda` --- a hand-written proof of the properties
      about the complex field with roots of unity.
   - `complex/` --- the same problem proven automatically by
     VampAgda:
     + `complex/defs.agda` --- basic definitions of axiomatic reals,
       complex numbers as a pair or reals and their operations,
       and SMT-LIB ASTs of these definitions called `props`.
     + `complex/propeties.agda` --- top-level file with all
       the properties proven by our tools, brought in from
       the individual files.
     + `complex/c-*.agda` --- ring properties of complex numbers,
       `complex/o-*.agda` --- roots-of-unity properties.
       Each file is structured as follows.  Firstly it defines
       the goal that we want to prove, e.g. `+ᶜ-comm : Commutative _+ᶜ_`.
       After that we prepare the input for the Vampire by defining
       `vamp-goal`, e.g.
       ```agda
       vamp-goal : String
       vamp-goal = print-prog (props ++ [ kgoal +ᶜ-comm ])
       ```
       Then we normalise `vamp-goal`, pass the string to Vampire,
       and then pipe Vampire's output into `vampagda.prolog`.
       This is the output that we copy-paste into the goal e.g.:
       ```agda
       +ᶜ-comm x y = vampagda-f51 where
         -- <output from prolog script>
       ```
4. Small example
   - `vec-agda` contains the definition and `vec-prop.agda`
      contain the property we want to prove using this definition.
      See subsection below for instructions.

5. Helper files
   - `tptp.prolog` --- TPTP operator declarations, taken from tptp2X.
   - `Refhelper.agda` --- a helper file used in `Extract.agda`.
   - `vampagda.agda-lib` --- Agda's library definition file.


## Versions of the software

* Agda version 2.8.0
* Agda Standard Library version 2.3
* SWI-Prolog version 9.2.9
* Vampire version 5.0.0


## Running

We consider a simple example that illustrates exact step that
are needed to run our prototype.  Consider the example we used
in the paper.  The file `vec.agda` contains definitions of a
rudimentary vector space (or a rudimentary group); 
and `vec-prop.agda` contains the property called `ze-uniq`,
that we want to prove automatically.

1. Open `vec-prop.agda` in Agda, and normalise the definition
   `ze-uniq-v` which returns the string that can be passed to
   vampire as input.

2. Turn the string into a file, e.g. in unix terminal:
   ```sh
   echo -e <STRING> > vec.smt
   ```
   which creates the file named `vec.smt`

3. Launch `vampire` with this file as input and pipe the output
   through the `vampagda.prolog` script, e.g.:
   ```sh
   vampire --mode casc --cores 10 vec.smt | swipl vampagda.prolog
   ```

4. Copy produced Agda code and replace the `?` in `ze-uniq`, and
   typecheck the file. Your result should resemble the one you
   see in the comment under `ze-uniq`.

