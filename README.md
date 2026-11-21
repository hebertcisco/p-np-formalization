# P vs NP — Formalization of the Statement in Lean 4

> **Status: the problem is OPEN.**
> This repository formalizes the *statement* `P = NP` as a Lean 4 proposition.
> It contains **no proof** of `P = NP` and **no proof** of `P ≠ NP`,
> no `sorry`, and no extra axioms.

The main file is [`PvsNP.lean`](PvsNP.lean). It uses **Lean 4 core only**
(no Mathlib dependency) and compiles with a plain `lean PvsNP.lean`.

## Quick start

Prerequisites: [Lean 4](https://lean-lang.org/) installed (e.g. via
[elan](https://github.com/leanprover/elan)). This repo pins
`leanprover/lean4:v4.36.0` in [`lean-toolchain`](lean-toolchain).
No network access is required to check the file.

```bash
# 1. Typecheck the formalization (recommended, offline)
make check
# equivalent to:
lean PvsNP.lean

# 2. Build as a Lake project (optional)
make build
# equivalent to:
lake build

# 3. Show the axiom audit (should list only propext, Classical.choice, Quot.sound)
make audit

# 4. Show toolchain versions
make toolchain
```

Expected output of `make check` ends with lines like:

```
'PvsNP.P_subset_NP' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.P_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
...
```

In particular there is **no `sorryAx`** anywhere.

## What is formalized

`PvsNP.lean` defines, from scratch:

| Section | Contents |
|---|---|
| 1 | `BitString`, `DecisionProblem`, `compl`, `ComplexityClass`, `PolyBounded` |
| 2 | `Dir`, `Sym`, `Tape` (two-way infinite tape as a window + blank) |
| 3 | `DTM`, `exec`, `DecidesInTime`, class `P` |
| 4 | `NTM` (two transition functions, Arora–Barak style), `exec`, `DecidesInTime`, classes `NP`, `coNP` |
| 5 | `pair` + `pair_injective`, `NPVerifier` (certificate definition), `VerifierNTMEquivalence` (**stated, not proved**) |
| 6 | `PEqNP : Prop := P = NP`, `PNeNP`, `PEqNP_or_PNeNP`, unfolding lemmas |
| 7 | Proved textbook facts: `P_subset_NP`, `PEqNP_iff_NP_subset_P`, `PNeNP_iff`, `P_compl`, `NP_eq_coNP_of_PEqNP`, `PNeNP_of_NP_ne_coNP` |
| 8 | Sanity check: explicit 3-state machine `firstBitOne`, `firstBitOne_mem_P`, `firstBitOne_mem_NP` |

See [`docs/FORMALIZATION.md`](docs/FORMALIZATION.md) for the modelling
choices and [`docs/AXIOMS.md`](docs/AXIOMS.md) for the axiom audit.

## Modelling choices

* **Decision problem:** a predicate on finite bit strings (`List Bool`).
* **Turing machine:** one two-way infinite tape, finite control (`Fin numStates`),
  finite tape alphabet (blank, `0`, `1`, plus `numWork` work symbols).
* **Time:** number of steps. Polynomial time means `T n ≤ c * n ^ k + c`.
* **P:** decided by a deterministic TM in polynomial time.
* **NP:** decided by a polynomial-time *nondeterministic* TM (at each step the
  machine picks one of two transition functions, as in Arora–Barak).
  The equivalent polynomial-time verifier / certificate definition is also given;
  the textbook equivalence of the two definitions is *stated*, not proved
  (proving it requires machine simulations out of scope here).
* All choices of model are standard and inessential for the classes P and NP
  (single- vs multi-tape, exact polynomial shape, binary vs larger alphabets).

## Repository layout

```
PvsNP.lean          # the formalization (Lean core only)
Makefile            # make check / make build / make audit / make clean
lakefile.toml       # Lake project wrapper (same file, no dependencies)
lean-toolchain      # pinned Lean version
docs/
  FORMALIZATION.md  # detailed definitions and theorem list
  AXIOMS.md         # axiom audit policy
README.md           # this file
CONTRIBUTING.md     # how to contribute
CODE_OF_CONDUCT.md  # community standards
CITATION.cff        # citation metadata
LICENSE             # MIT
```

## Reproducibility

* `lean PvsNP.lean` must exit with code 0 and print only the five
  `#print axioms` lines (all limited to standard classical axioms).
* CI (see `.github/workflows/lean.yml`) checks exactly this on a clean runner.
* There is intentionally **no Mathlib dependency**, so checking never
  downloads anything and never breaks on Mathlib upgrades.

## References

* S. Arora, B. Barak — *Computational Complexity: A Modern Approach*, Ch. 1–2.
* M. Sipser — *Introduction to the Theory of Computation*, §7.2–7.3.
* Clay Mathematics Institute — *P vs NP Problem Description* (Millennium Prize).

## License

MIT — see [LICENSE](LICENSE).

## Citation

See [CITATION.cff](CITATION.cff). In short: cite the repo URL plus the
commit hash you used; the statement formalized is `PvsNP.PEqNP`.
