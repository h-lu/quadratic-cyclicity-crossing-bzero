export SOURCE_DATE_EPOCH := 1797254400

.PHONY: core
core:
	mkdir -p build
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build core.tex
	! grep -nE 'Overfull|Underfull|^!|[Ww]arning([ :]|$$)|undefined references|Missing character|duplicate ignored' build/core.log
	mkdir -p output/pdf
	cp build/core.pdf output/pdf/crossing.pdf

.PHONY: clean pdf verify
clean:
	rm -rf build
pdf: core
verify:
	sha256sum -c SHA256SUMS
	$(MAKE) core
	sha256sum -c SHA256SUMS
