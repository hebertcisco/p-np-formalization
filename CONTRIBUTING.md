# Contributing

Thanks for your interest in `p-np-formalization`!

## Scope

This repo formalizes the **statement** `P = NP`, plus easy facts around it.
Out of scope:

* claimed proofs of `P = NP` or `P ≠ NP` (they will not be merged —
  the problem is open and any such claim needs extraordinary scrutiny);
* proofs of `VerifierNTMEquivalence` unless they are fully checked,
  axiom-clean, and Mathlib-free (see below).

In scope: clearer docs, better names/comments, extra **easy** consequences
of the definitions, CI improvements, typo fixes.

## Requirements for any Lean change

1. **Lean core only.** Do not add Mathlib or any dependency.
   The file must still compile with a bare `lean PvsNP.lean`.
2. **No `sorry`, no `axiom`.** Run `make audit` and keep the
   `docs/AXIOMS.md` list up to date.
3. **Style:** keep `set_option autoImplicit false`, keep the section
   numbering stable, document new definitions with `/-- -/`
   docstrings referencing a textbook where possible.

## Workflow

```bash
make check    # must pass before pushing
make audit    # must show only standard axioms
```

Please open an issue first for anything beyond a trivial fix, so scope
can be agreed before you write code.

## Code of conduct

By participating you agree to abide by [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md).
