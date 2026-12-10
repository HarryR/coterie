PANDOC ?= pandoc
PDF_ENGINE ?= pdflatex
PDF_INPUTS = DRAFTv2.md references.bib alphabetic.csl Makefile
PDF_FLAGS = --pdf-engine="$(PDF_ENGINE)" --shift-heading-level-by=-1 \
	--bibliography=references.bib --csl=alphabetic.csl --citeproc \
	--metadata=link-citations:true --variable=papersize:a4

.PHONY: pdf two-column clean
pdf: DRAFTv2.pdf
two-column: DRAFTv2-two-column.pdf

.DELETE_ON_ERROR:
DRAFTv2.pdf: $(PDF_INPUTS)
	$(PANDOC) "$<" --output="$@" $(PDF_FLAGS) --variable=fontsize:11pt \
		--variable=geometry:"hmargin=28mm,vmargin=25mm"

DRAFTv2-two-column.pdf: $(PDF_INPUTS) pdf-layout.lua
	$(PANDOC) "$<" --output="$@" $(PDF_FLAGS) --lua-filter=pdf-layout.lua \
		--variable=geometry:margin=16mm

clean:
	$(RM) DRAFTv2.pdf DRAFTv2-two-column.pdf
