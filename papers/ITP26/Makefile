SRC := ITP26.tex \
			 intro.tex \
			 ITP26.bib  

all: ITP26.pdf

# Dependencies
ITP26.pdf: $(SRC)

%.pdf: %.tex
	latexmk -pdf -f -pdflatex='pdflatex -halt-on-error' $<

clean:
	latexmk -c
	$(RM) *.ptb *.bbl 
	$(RM) ITP26.pdf
