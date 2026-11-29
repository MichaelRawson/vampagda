# The literate Agda files are checked with types26.agda-lib (the standard
# library and the repository root, for Vampire), as in the editor.
AGDA_TEX := $(patsubst %.lagda,latex/%.tex,$(wildcard *.lagda))

all: TYPES26.pdf

TYPES26.pdf: $(wildcard *.tex) TYPES26.bib $(AGDA_TEX)
	TEXINPUTS=./latex:$$TEXINPUTS latexmk -pdf -f -pdflatex='pdflatex -halt-on-error' TYPES26.tex

# Fucking LIPIcs style dies with Agda's output
# what a piece of shit!
latex/%.tex: %.lagda
	agda --latex $<
	sed -i -e 's/\[\\AgdaEmptyExtraSkip\]//' $@

clean:
	latexmk -c
	$(RM) *.ptb *.bbl latex/*.tex
	$(RM) TYPES26.pdf

.PHONY: all clean
