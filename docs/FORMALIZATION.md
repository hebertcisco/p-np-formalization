# Formalization notes

This document describes exactly what [`../PvsNP.lean`](../PvsNP.lean)
defines and proves, and what it deliberately does *not* prove.

## 1. Decision problems

```lean
abbrev BitString : Type := List Bool
abbrev DecisionProblem : Type := BitString → Prop
def compl (L : DecisionProblem) : DecisionProblem := fun w => ¬ L w
theorem compl_compl (L : DecisionProblem) : compl (compl L) = L
```

A language is its membership predicate. The complement involution uses
classical double-negation elimination (`Classical.not_not`).

## 2. Polynomial bounds

```lean
def PolyBounded (T : Nat → Nat) : Prop :=
  ∃ c k, ∀ n, T n ≤ c * n ^ k + c
```

Every polynomial with natural coefficients is dominated by some bound of
this shape, and every such bound is polynomial. The exact shape is
inessential for P and NP.

## 3. Machines

* Tape: `Tape Γ` with `left / head / right`, blank-filled infinities,
  `ofList / write / moveLeft / moveRight / move`.
* `Config numStates numWork`: `Fin numStates × Tape (Sym numWork)`.
* `DTM`: `numStates / numWork / start / accept / reject / accept_ne_reject / δ`.
* `NTM`: same, but `δ : Bool → Fin _ → Sym _ → Action _ _`
  (two transition functions selected by a choice bit — Arora–Barak style).
* `stepWith`: halting states are absorbing.
* `DTM.exec w t`, `NTM.exec w ch t` (path `ch : Nat → Bool`), halting predicates,
  `DecidesInTime` for each model.

## 4. Classes

```lean
def P : ComplexityClass := fun L => ∃ M T, PolyBounded T ∧ M.DecidesInTime L T
def NP : ComplexityClass := fun L => ∃ N T, PolyBounded T ∧ N.DecidesInTime L T
def coNP : ComplexityClass := fun L => NP (compl L)
def NPVerifier : ComplexityClass := fun L =>
  ∃ R q, P R ∧ PolyBounded q ∧
    ∀ w, L w ↔ ∃ c, c.length ≤ q w.length ∧ R (pair w c)
def VerifierNTMEquivalence : Prop := NPVerifier = NP  -- stated, not proved
```

## 5. The question

```lean
def PEqNP : Prop := P = NP
def PNeNP : Prop := ¬ PEqNP
theorem PEqNP_or_PNeNP : PEqNP ∨ PNeNP := Classical.em PEqNP
```

Plus unfolding/bridge lemmas: `PEqNP_iff_unfolded`,
`PEqNP_iff_PEqNPVerifier` (assumes `VerifierNTMEquivalence`),
`PEqNP_iff_NP_subset_P`, `PNeNP_iff`.

## 6. Proved facts (consistent with both answers)

* `DTM.toNTM`, `DTM.toNTM_exec`: every DTM embeds into an NTM.
* `P_subset_NP`: the easy inclusion.
* `DTM.swap`, `stepWith_swap`, `DTM.swap_exec`: swapping halting labels.
* `P_compl`, `P_compl_iff`: P is closed under complement.
* `NP_eq_coNP_of_PEqNP`: `P = NP → NP = coNP`.
* `PNeNP_of_NP_ne_coNP`: contrapositive.
* `firstBitOne`, `firstBitOne_decides`, `firstBitOne_mem_P`,
  `firstBitOne_mem_NP`: P is non-trivial.

## 7. Deliberate non-goals

* No proof of `PEqNP` or `PNeNP`.
* No proof of `VerifierNTMEquivalence` (would require simulating
  NTM paths as certificates and vice versa).
* No `sorry`, no `axiom`. Only Lean core + standard classical axioms
  (`propext`, `Classical.choice`, `Quot.sound`) via `Classical.*`.
