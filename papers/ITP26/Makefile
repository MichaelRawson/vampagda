SRC := ITP26.tex \
			 intro.tex \
			 background.tex \
			 method.tex \
			 implementation.tex \
			 discussion.tex \
			 related.tex \
			 conclusions.tex \
			 ITP26.bib  

all: ITP26.pdf

# Dependencies
ITP26.pdf: $(SRC)

# Literate Agda files
.PHONY: ITP26.tex background.tex method.tex
method.tex: latex/agda-to-vampire.tex
background.tex: latex/agda-intro.tex
ITP26.tex: latex/running-example.tex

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
	$(RM) ITP26.pdf
