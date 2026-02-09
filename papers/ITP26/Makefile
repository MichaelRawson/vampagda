SRC := ITP26.tex \
			 intro.tex \
			 ITP26.bib  

all: ITP26.pdf

# Dependencies
ITP26.pdf: $(SRC)

.PHONY: ITP26.tex
ITP26.tex: latex/agda-intro.tex latex/example.tex

%.pdf: %.tex
	TEXINPUTS=./latex:$$TEXINPUTS latexmk -pdf -f -pdflatex='pdflatex -halt-on-error' $<

latex/%.tex : %.lagda
	agda --latex -l standard-library -i ../.. -i . $< #--only-scope-checking $<
	# Fucking LIPIcs style dies with Agda's output
	# what a piece of shit!
	sed -i -e 's/\[\\AgdaEmptyExtraSkip\]//' $@


# We are building this as if it was part of the vampagda library,
# so that we can easily access 
# latex/papers/ITP26/%.tex : %.lagda
# 	agda --latex -l standard-library -l vampagda -i . $< #--only-scope-checking $<
# 	# Fucking LIPIcs style dies with Agda's output
# 	# what a piece of shit!
# 	sed -i -e 's/\[\\AgdaEmptyExtraSkip\]//' $@

clean:
	latexmk -c
	$(RM) *.ptb *.bbl latex/*.tex
	$(RM) ITP26.pdf
