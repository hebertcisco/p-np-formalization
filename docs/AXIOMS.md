# Axiom audit policy

`PvsNP.lean` must depend **only** on Lean's standard classical axioms:

* `propext`
* `Classical.choice`
* `Quot.sound`

and in particular **never** on `sorryAx`.

## How to check

```bash
make check   # lean PvsNP.lean prints the five `#print axioms` lines
make audit   # grep-filtered view of the same
```

Expected (exact order may vary by Lean version, the set must not):

```
'PvsNP.P_subset_NP' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.P_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.NP_eq_coNP_of_PEqNP' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.PNeNP_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.firstBitOne_mem_NP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Rules for contributors

1. Do not add `axiom` declarations.
2. Do not use `sorry` (even temporarily — CI fails on `sorryAx`).
3. `Classical.*` (excluded middle, choice, `not_not`) is allowed;
   it only adds the three standard axioms above.
4. If a new `#print axioms` line appears, extend the list above and in
   `PvsNP.lean` so the audit stays complete.
