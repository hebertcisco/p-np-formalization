# Makefile for p-np-formalization (Lean 4, no Mathlib)
#
# Usage:
#   make          - typecheck PvsNP.lean (default)
#   make check    - same, via `lean` directly (no network needed)
#   make build    - build via `lake build` (needs lake + toolchain)
#   make clean    - remove lake build artifacts
#   make audit    - print axiom dependencies (propext / Classical.choice / Quot.sound only)
#   make toolchain- verify installed Lean/Lake versions

LEAN ?= lean
LAKE ?= lake
LEAN_FILE := PvsNP.lean
LEAN_OPTS ?=

.PHONY: all check build clean audit toolchain help

all: check

check:
	$(LEAN) $(LEAN_OPTS) $(LEAN_FILE)

build:
	$(LAKE) build

clean:
	rm -rf .lake build lake-package.log

audit:
	$(LEAN) $(LEAN_OPTS) $(LEAN_FILE) 2>&1 | grep -E "depends on axioms|axiom|error|warning" || true
	@echo "--- expected: only [propext, Classical.choice, Quot.sound], no sorryAx ---"

toolchain:
	$(LEAN) --version
	$(LAKE) --version

help:
	@echo "Targets: all(check) | check | build | clean | audit | toolchain"
