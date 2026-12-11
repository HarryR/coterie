PANDOC ?= pandoc
PDF_ENGINE ?= pdflatex
PDF_INPUTS = README.md references.bib ieee-alphabetic.csl ref-footnotes.lua pdf-layout.lua header.tex Makefile
PDF_FLAGS = --pdf-engine="$(PDF_ENGINE)" --shift-heading-level-by=-1 --number-sections \
	--bibliography=references.bib --csl=ieee-alphabetic.csl --citeproc \
	--lua-filter=ref-footnotes.lua --lua-filter=pdf-layout.lua --include-in-header=header.tex \
	--variable=colorlinks:true --variable=linkcolor:coterielink \
	--variable=citecolor:coterielink --variable=urlcolor:coterielink \
	--metadata=link-citations:true --variable=papersize:a4 --variable=geometry:margin=16mm

.PHONY: pdf two-column clean
pdf two-column: README.pdf

.DELETE_ON_ERROR:
README.pdf: $(PDF_INPUTS)
	$(PANDOC) "$<" --output="$@" $(PDF_FLAGS)

clean:
	$(RM) README.pdf
