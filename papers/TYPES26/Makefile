SRC := TYPES26.tex \
			 intro.tex \
			 background.tex \
			 method.tex \
			 discussion.tex \
			 related.tex \
			 conclusions.tex \
			 TYPES26.bib  

all: TYPES26.pdf

# Dependencies
TYPES26.pdf: $(SRC)

# Literate Agda files
.PHONY: TYPES26.tex background.tex method.tex
method.tex: latex/agda-to-vampire.tex
background.tex: latex/agda-intro.tex
TYPES26.tex: latex/running-example.tex

%.pdf: %.tex
	TEXINPUTS=./latex:$$TEXINPUTS latexmk -pdf -f -pdflatex='pdflatex -halt-on-error' $<

latex/%.tex : %.lagda
	agda --latex -l standard-library -i ../.. -i . $< #--only-scope-checking $<
	# Fucking LIPIcs style dies with Agda's output
	# what a piece of shit!
	sed -i -e 's/\[\\AgdaEmptyExtraSkip\]//' $@

clean:
	latexmk -c
	$(RM) *.ptb *.bbl latex/*.tex
	$(RM) TYPES26.pdf
