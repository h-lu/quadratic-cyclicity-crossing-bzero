# Compile the paper from the supplied vector figures, leaving originals intact.
export SOURCE_DATE_EPOCH := 1797638400
export TZ := UTC
export LC_ALL := C.UTF-8
LOG_ISSUES := Overfull|Underfull|^!|[Ww]arning([ :]|$$)|undefined references|Missing character|duplicate ignored

.PHONY: all typeset verify
all: typeset

typeset:
	mkdir -p build
	cd paper && latexmk -norc -g -pdf -interaction=nonstopmode -halt-on-error -outdir=../build core.tex > ../build/compile.txt 2>&1 || { tail -60 ../build/compile.txt; exit 1; }
	test -s build/core.log && test -s build/core.pdf
	! grep -nE '$(LOG_ISSUES)' build/core.log
	pdfinfo build/core.pdf | grep -E 'Pages|Page size|File size'

verify:
	sha256sum -c SHA256SUMS
	$(MAKE) --no-print-directory typeset
	cmp build/core.pdf output/pdf/crossing.pdf
	sha256sum -c SHA256SUMS

.PHONY: pdf clean
pdf: typeset
clean:
	rm -rf build
