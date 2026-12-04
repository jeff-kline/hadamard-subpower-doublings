SHELL := /bin/sh
export SOURCE_DATE_EPOCH := 1796342400
export FORCE_SOURCE_DATE := 1

.PHONY: paper verify
paper:
	@mkdir -p build
	@cd paper && pdflatex -jobname=main -halt-on-error -interaction=batchmode -output-directory=../build '\pdftrailerid{}\input{main.tex}' >/dev/null
	@cd paper && pdflatex -jobname=main -halt-on-error -interaction=batchmode -output-directory=../build '\pdftrailerid{}\input{main.tex}' >/dev/null
	@! grep -E 'Warning:|Overfull|undefined references|undefined citations' build/main.log
	@cp build/main.pdf paper/main.pdf

verify:
	@mkdir -p build
	@node code/check.mjs > build/check.txt
	@cmp evidence/check.txt build/check.txt && echo 'MATCH all polynomial Gram and transfer checks'
