-- # The P versus NP problem — a formalization of the *statement* in Lean 4
--
--> **STATUS: THE PROBLEM IS OPEN.**
--> No proof of `P = NP` and no proof of `P ≠ NP` is known; the question is one of the
--> Clay Mathematics Institute's Millennium Prize Problems.
--> This file **only formalizes the statement** of the question as a Lean proposition
--> (`PvsNP.PEqNP`).  It does **not** prove `P = NP`, it does **not** prove `P ≠ NP`, and it
--> uses no `sorry` and no extra axioms.  The theorems in Section 7 are standard, easy facts
--> that are consistent with *both* possible answers.
--
-- ## Dependencies
--
-- None: the file uses **Lean 4 core only** (no Mathlib import), so it compiles as-is with
-- `lean PvsNP.lean`.  Everything needed is defined from scratch below.
--
-- ## Modelling choices (all standard, and all inessential for the classes P and NP)
--
-- * A *decision problem* is a predicate on finite bit strings `List Bool`.
-- * A *Turing machine* has one two-way infinite tape, a finite set of control states
--   (`Fin numStates`) and a finite tape alphabet (blank, `0`, `1`, plus `numWork` extra symbols).
-- * *Time* is the number of steps.  *Polynomial time* means `T n ≤ c * n ^ k + c`.
-- * **P** = problems decided by a deterministic TM in polynomial time.
-- * **NP** = problems decided by a polynomial-time *nondeterministic* TM (at each step the machine
--   picks one of two transition functions, as in Arora–Barak).  The equivalent "polynomial-time
--   verifier / certificate" definition is also given (Section 5); the textbook theorem that the two
--   agree is *stated* as a proposition but is not proved here.
--
-- ## Contents
--
-- 1. Decision problems, complexity classes, polynomial bounds
-- 2. Tapes
-- 3. Deterministic Turing machines and the class `P`
-- 4. Nondeterministic Turing machines and the class `NP`
-- 5. Verifiers (certificate definition of `NP`)
-- 6. **The question `P = NP`**
-- 7. Easy, fully proved facts around the question (none of them settles it)
-- 8. Sanity check: an explicit machine, so that `P` is visibly non-trivial

set_option autoImplicit false

namespace PvsNP

/-! ## 1. Decision problems, complexity classes, polynomial bounds -/

/-- The inputs of decision problems: finite binary strings. -/
abbrev BitString : Type := List Bool

/-- A **decision problem** (a *formal language*) over the alphabet `{0,1}`,
given by its membership predicate: `L w` means "`w` is a yes-instance". -/
abbrev DecisionProblem : Type := BitString → Prop

/-- The complement of a decision problem (yes-instances and no-instances swapped). -/
def compl (L : DecisionProblem) : DecisionProblem := fun w => ¬ L w

theorem compl_compl (L : DecisionProblem) : compl (compl L) = L :=
  funext fun _ => propext Classical.not_not

/-- A **complexity class** is a collection of decision problems,
represented by its membership predicate. -/
abbrev ComplexityClass : Type := DecisionProblem → Prop

/-- Two complexity classes are equal iff they have exactly the same members. -/
theorem class_eq_iff {C D : ComplexityClass} : C = D ↔ ∀ L, C L ↔ D L := by
  constructor
  · intro h L
    rw [h]
  · intro h
    funext L
    exact propext (h L)

/-- A time bound `T : ℕ → ℕ` is **polynomially bounded** if `T n ≤ c * n ^ k + c` for all `n`,
for some constants `c` and `k`.  (Every polynomial with natural coefficients is dominated by
a bound of this shape, and conversely.) -/
def PolyBounded (T : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, T n ≤ c * n ^ k + c

/-- Constant functions are polynomially bounded. -/
theorem polyBounded_const (c : Nat) : PolyBounded (fun _ => c) :=
  ⟨c, 0, fun n => Nat.le_add_left c (c * n ^ 0)⟩

/-! ## 2. Tapes -/

/-- Head movements of a Turing machine. -/
inductive Dir : Type where
  | left : Dir
  | right : Dir
  | stay : Dir
  deriving DecidableEq

/-- Tape symbols: the blank, the two input bits, and `k` additional work symbols.
So the tape alphabet is finite, with `k + 3` symbols. -/
inductive Sym (k : Nat) : Type where
  | blank : Sym k
  | bit : Bool → Sym k
  | work : Fin k → Sym k
  deriving DecidableEq

/-- A two-way infinite tape, stored as a finite window around the head:
`left` are the cells to the left of the head (nearest first), `head` is the scanned cell,
`right` are the cells to the right (nearest first).  Cells outside the window are blank. -/
structure Tape (Γ : Type) : Type where
  left : List Γ
  head : Γ
  right : List Γ

namespace Tape

variable {Γ : Type}

/-- The initial tape: the input word starts under the head; everything else is blank. -/
def ofList (blank : Γ) : List Γ → Tape Γ
  | [] => ⟨[], blank, []⟩
  | a :: as => ⟨[], a, as⟩

/-- Overwrite the scanned cell. -/
def write (a : Γ) (t : Tape Γ) : Tape Γ := { t with head := a }

/-- Move the head one cell to the left (a fresh cell is blank). -/
def moveLeft (blank : Γ) (t : Tape Γ) : Tape Γ :=
  match t.left with
  | [] => ⟨[], blank, t.head :: t.right⟩
  | a :: as => ⟨as, a, t.head :: t.right⟩

/-- Move the head one cell to the right (a fresh cell is blank). -/
def moveRight (blank : Γ) (t : Tape Γ) : Tape Γ :=
  match t.right with
  | [] => ⟨t.head :: t.left, blank, []⟩
  | a :: as => ⟨t.head :: t.left, a, as⟩

/-- Perform a head movement. -/
def move (blank : Γ) : Dir → Tape Γ → Tape Γ
  | Dir.left, t => moveLeft blank t
  | Dir.right, t => moveRight blank t
  | Dir.stay, t => t

end Tape

/-! ## 3. Deterministic Turing machines and the class `P` -/

/-- A **configuration** of a machine with `numStates` control states and `numWork` work symbols:
the current control state together with the tape contents and head position. -/
structure Config (numStates numWork : Nat) : Type where
  state : Fin numStates
  tape : Tape (Sym numWork)

/-- The initial configuration on input `w`: start state, `w` written on the tape,
head on the first symbol of `w`. -/
def Config.init {n k : Nat} (q₀ : Fin n) (w : BitString) : Config n k :=
  ⟨q₀, Tape.ofList Sym.blank (w.map Sym.bit)⟩

/-- The right-hand side of a transition rule: (next state, symbol to write, head movement). -/
abbrev Action (n k : Nat) : Type := Fin n × Sym k × Dir

/-- One computation step with transition function `δ` and halting states `acc`, `rej`.
Halting states are *absorbing*: in them the configuration no longer changes. -/
def stepWith {n k : Nat} (acc rej : Fin n) (δ : Fin n → Sym k → Action n k)
    (c : Config n k) : Config n k :=
  if c.state = acc ∨ c.state = rej then c
  else
    let r := δ c.state c.tape.head
    ⟨r.1, Tape.move Sym.blank r.2.2 (Tape.write r.2.1 c.tape)⟩

/-- A **deterministic Turing machine** (single tape, finite alphabet, finite control).
`δ q a = (q', a', d)` means: in state `q` reading `a`, switch to `q'`, write `a'`, move `d`. -/
structure DTM : Type where
  /-- Number of control states; the states are `Fin numStates`. -/
  numStates : Nat
  /-- Number of work symbols beyond blank, `0` and `1`. -/
  numWork : Nat
  /-- The start state. -/
  start : Fin numStates
  /-- The accepting halting state. -/
  accept : Fin numStates
  /-- The rejecting halting state. -/
  reject : Fin numStates
  /-- Accepting and rejecting are different. -/
  accept_ne_reject : accept ≠ reject
  /-- The transition function. -/
  δ : Fin numStates → Sym numWork → Action numStates numWork

namespace DTM

/-- Configurations of the machine `M`. -/
abbrev Cfg (M : DTM) : Type := Config M.numStates M.numWork

/-- The initial configuration of `M` on input `w`. -/
def init (M : DTM) (w : BitString) : M.Cfg := Config.init M.start w

/-- One step of `M`. -/
def step (M : DTM) (c : M.Cfg) : M.Cfg := stepWith M.accept M.reject M.δ c

/-- `M.exec w t` is the configuration of `M` on input `w` after exactly `t` steps. -/
def exec (M : DTM) (w : BitString) : Nat → M.Cfg
  | 0 => M.init w
  | t + 1 => M.step (M.exec w t)

/-- `M` **decides** `L` **in time** `T`: on every input `w`, after `T (|w|)` steps `M` sits in
the accepting state if `w ∈ L` and in the rejecting state if `w ∉ L`.
(Halting states are absorbing, so this says: `M` halts within `T (|w|)` steps, with the right answer.) -/
def DecidesInTime (M : DTM) (L : DecisionProblem) (T : Nat → Nat) : Prop :=
  ∀ w : BitString,
    (L w → (M.exec w (T w.length)).state = M.accept) ∧
    (¬ L w → (M.exec w (T w.length)).state = M.reject)

end DTM

/-- **The class P**: decision problems decidable by a deterministic Turing machine
in polynomial time. -/
def P : ComplexityClass := fun L =>
  ∃ (M : DTM) (T : Nat → Nat), PolyBounded T ∧ M.DecidesInTime L T

/-! ## 4. Nondeterministic Turing machines and the class `NP` -/

/-- A **nondeterministic Turing machine**: like a `DTM`, but with *two* transition functions
`δ false` and `δ true`; at every step the machine nondeterministically chooses which one to apply
(this is the model of Arora–Barak; it is equivalent to the more general "set-valued δ" model up
to a constant factor in running time). -/
structure NTM : Type where
  /-- Number of control states. -/
  numStates : Nat
  /-- Number of work symbols beyond blank, `0` and `1`. -/
  numWork : Nat
  /-- The start state. -/
  start : Fin numStates
  /-- The accepting halting state. -/
  accept : Fin numStates
  /-- The rejecting halting state. -/
  reject : Fin numStates
  /-- Accepting and rejecting are different. -/
  accept_ne_reject : accept ≠ reject
  /-- The two transition functions, selected by the choice bit. -/
  δ : Bool → Fin numStates → Sym numWork → Action numStates numWork

namespace NTM

/-- Configurations of the machine `N`. -/
abbrev Cfg (N : NTM) : Type := Config N.numStates N.numWork

/-- The initial configuration of `N` on input `w`. -/
def init (N : NTM) (w : BitString) : N.Cfg := Config.init N.start w

/-- One step of `N` using the transition function selected by the choice bit `b`. -/
def step (N : NTM) (b : Bool) (c : N.Cfg) : N.Cfg := stepWith N.accept N.reject (N.δ b) c

/-- `N.exec w ch t` is the configuration of `N` on input `w` after `t` steps along the
computation path described by the choice sequence `ch` (step `i` uses the bit `ch i`). -/
def exec (N : NTM) (w : BitString) (ch : Nat → Bool) : Nat → N.Cfg
  | 0 => N.init w
  | t + 1 => N.step (ch t) (N.exec w ch t)

/-- A configuration is halting if it is in the accepting or the rejecting state. -/
def Halted (N : NTM) (c : N.Cfg) : Prop := c.state = N.accept ∨ c.state = N.reject

/-- `N` **decides** `L` **in time** `T`: on every input `w`
* *every* computation path has halted after `T (|w|)` steps, and
* `w ∈ L` iff *some* computation path is in the accepting state after `T (|w|)` steps. -/
def DecidesInTime (N : NTM) (L : DecisionProblem) (T : Nat → Nat) : Prop :=
  ∀ w : BitString,
    (∀ ch : Nat → Bool, N.Halted (N.exec w ch (T w.length))) ∧
    (L w ↔ ∃ ch : Nat → Bool, (N.exec w ch (T w.length)).state = N.accept)

end NTM

/-- **The class NP**: decision problems decidable by a nondeterministic Turing machine
in polynomial time. -/
def NP : ComplexityClass := fun L =>
  ∃ (N : NTM) (T : Nat → Nat), PolyBounded T ∧ N.DecidesInTime L T

/-- **The class coNP**: problems whose complement is in `NP`. -/
def coNP : ComplexityClass := fun L => NP (compl L)

/-! ## 5. Verifiers (the certificate definition of `NP`) -/

/-- A standard injective pairing of two bit strings into one:
`pair x y` writes every bit of `x` twice, then the delimiter `01`, then `y`.
(It is injective — see `pair_injective` — and trivially decodable in linear time.) -/
def pair : BitString → BitString → BitString
  | [], y => false :: true :: y
  | b :: x, y => b :: b :: pair x y

/-- The pairing function really is injective, so `pair w c` faithfully encodes the pair `(w, c)`. -/
theorem pair_injective :
    ∀ (x x' y y' : BitString), pair x y = pair x' y' → x = x' ∧ y = y'
  | [], [], y, y', h => by
      simp [pair] at h
      exact ⟨rfl, h⟩
  | [], b :: x', y, y', h => by
      cases b <;> simp [pair] at h
  | b :: x, [], y, y', h => by
      cases b <;> simp [pair] at h
  | b :: x, b' :: x', y, y', h => by
      simp only [pair, List.cons.injEq] at h
      obtain ⟨rfl, -, h⟩ := h
      obtain ⟨rfl, rfl⟩ := pair_injective x x' y y' h
      exact ⟨rfl, rfl⟩

/-- **NP via polynomial-time verifiers.**  `L` has a polynomial-time *verifier* if there is a
relation `R`, decidable in polynomial time (`P R`, on encoded pairs `pair w c`), and a polynomial
bound `q` such that `w ∈ L` iff there is a *certificate* `c` with `|c| ≤ q(|w|)` and `R (pair w c)`. -/
def NPVerifier : ComplexityClass := fun L =>
  ∃ (R : DecisionProblem) (q : Nat → Nat),
    P R ∧ PolyBounded q ∧
    ∀ w : BitString, L w ↔ ∃ c : BitString, c.length ≤ q w.length ∧ R (pair w c)

/-- The classical theorem that the certificate definition and the nondeterministic-machine
definition of NP coincide (e.g. Sipser, *Introduction to the Theory of Computation*, §7.3;
Arora–Barak, *Computational Complexity*, Ch. 2).

This is only **stated** here, as a proposition; it is *not* proved in this file.
Nothing below depends on it, except `PEqNP_iff_PEqNPVerifier`, which assumes it. -/
def VerifierNTMEquivalence : Prop := NPVerifier = NP

/-! ## 6. The question `P = NP` -/

/-- **The P versus NP problem.**  Is every problem decidable by a polynomial-time nondeterministic
Turing machine also decidable by a polynomial-time deterministic Turing machine?

Formally: the complexity classes `P` and `NP` are equal.

**This problem is open.**  This file neither proves nor refutes `PEqNP`. -/
def PEqNP : Prop := P = NP

/-- The negation of `PEqNP`: `P ≠ NP`.  Also **open** — neither this nor `PEqNP` is proved here. -/
def PNeNP : Prop := ¬ PEqNP

/-- Classically, exactly one of the two answers is correct — but *which* one is not known. -/
theorem PEqNP_or_PNeNP : PEqNP ∨ PNeNP := Classical.em PEqNP

/-- `PEqNP` with all definitions unfolded: for every decision problem `L`, `L` is decidable in
polynomial time by a deterministic TM iff it is decidable in polynomial time by a
nondeterministic TM. -/
theorem PEqNP_iff_unfolded :
    PEqNP ↔ ∀ L : DecisionProblem,
      (∃ (M : DTM) (T : Nat → Nat), PolyBounded T ∧ M.DecidesInTime L T) ↔
      (∃ (N : NTM) (T : Nat → Nat), PolyBounded T ∧ N.DecidesInTime L T) :=
  class_eq_iff

/-- If one accepts the standard equivalence of the two definitions of NP, the question
`P = NP` can equally be phrased with polynomial-time verifiers. -/
theorem PEqNP_iff_PEqNPVerifier (h : VerifierNTMEquivalence) : PEqNP ↔ P = NPVerifier := by
  have h' : NPVerifier = NP := h
  unfold PEqNP
  rw [h']

/-! ## 7. Easy, fully proved facts around the question

These are standard textbook facts.  They hold whether or not `P = NP`;
none of them answers the question. -/

/-! ### 7.1 `P ⊆ NP` -/

/-- Every deterministic machine is a nondeterministic one whose two transition functions agree. -/
def DTM.toNTM (M : DTM) : NTM where
  numStates := M.numStates
  numWork := M.numWork
  start := M.start
  accept := M.accept
  reject := M.reject
  accept_ne_reject := M.accept_ne_reject
  δ := fun _ => M.δ

/-- Whatever choices are made, the nondeterministic version of `M` behaves exactly like `M`. -/
theorem DTM.toNTM_exec (M : DTM) (w : BitString) (ch : Nat → Bool) :
    ∀ t, M.toNTM.exec w ch t = M.exec w t
  | 0 => rfl
  | t + 1 => by
      show M.toNTM.step (ch t) (M.toNTM.exec w ch t) = M.step (M.exec w t)
      rw [DTM.toNTM_exec M w ch t]
      rfl

/-- **`P ⊆ NP`** (the easy inclusion): a deterministic polynomial-time decider is a
nondeterministic one that ignores its choices. -/
theorem P_subset_NP (L : DecisionProblem) (h : P L) : NP L := by
  obtain ⟨M, T, hT, hM⟩ := h
  refine ⟨M.toNTM, T, hT, fun w => ?_⟩
  obtain ⟨hacc, hrej⟩ := hM w
  have key : ∀ ch : Nat → Bool,
      M.toNTM.exec w ch (T w.length) = M.exec w (T w.length) :=
    fun ch => DTM.toNTM_exec M w ch _
  refine ⟨fun ch => ?_, ?_, ?_⟩
  · by_cases hL : L w
    · left
      show (M.toNTM.exec w ch (T w.length)).state = M.accept
      rw [key ch]
      exact hacc hL
    · right
      show (M.toNTM.exec w ch (T w.length)).state = M.reject
      rw [key ch]
      exact hrej hL
  · intro hL
    refine ⟨fun _ => false, ?_⟩
    show (M.toNTM.exec w (fun _ => false) (T w.length)).state = M.accept
    rw [key]
    exact hacc hL
  · rintro ⟨ch, hch⟩
    refine Classical.byContradiction fun hL => ?_
    have h1 : (M.exec w (T w.length)).state = M.reject := hrej hL
    have h2 : (M.exec w (T w.length)).state = M.accept := by
      rw [← key ch]
      exact hch
    exact M.accept_ne_reject (h2.symm.trans h1)

/-- `P = NP` is equivalent to the single inclusion `NP ⊆ P`. -/
theorem PEqNP_iff_NP_subset_P : PEqNP ↔ ∀ L, NP L → P L := by
  constructor
  · intro h L hL
    have h' : P = NP := h
    rw [h']
    exact hL
  · intro h
    show P = NP
    exact class_eq_iff.mpr fun L => ⟨P_subset_NP L, h L⟩

/-- `P ≠ NP` iff some problem in `NP` is not in `P`. -/
theorem PNeNP_iff : PNeNP ↔ ∃ L, NP L ∧ ¬ P L := by
  constructor
  · intro h
    refine Classical.byContradiction fun hne => h ?_
    rw [PEqNP_iff_NP_subset_P]
    intro L hL
    exact Classical.byContradiction fun hP => hne ⟨L, hL, hP⟩
  · rintro ⟨L, hNP, hP⟩ h
    exact hP ((PEqNP_iff_NP_subset_P.mp h) L hNP)

/-! ### 7.2 `P` is closed under complement, hence `P = NP → NP = coNP` -/

/-- Swapping the accepting and rejecting states of a machine. -/
def DTM.swap (M : DTM) : DTM where
  numStates := M.numStates
  numWork := M.numWork
  start := M.start
  accept := M.reject
  reject := M.accept
  accept_ne_reject := M.accept_ne_reject.symm
  δ := M.δ

/-- Swapping the two halting labels does not change which configurations are halting,
so it does not change the computation. -/
theorem stepWith_swap {n k : Nat} (acc rej : Fin n) (δ : Fin n → Sym k → Action n k)
    (c : Config n k) : stepWith rej acc δ c = stepWith acc rej δ c := by
  unfold stepWith
  by_cases h : c.state = acc ∨ c.state = rej
  · have h' : c.state = rej ∨ c.state = acc := h.symm
    simp [h, h']
  · have h' : ¬ (c.state = rej ∨ c.state = acc) := fun h2 => h h2.symm
    simp [h, h']

theorem DTM.swap_exec (M : DTM) (w : BitString) :
    ∀ t, M.swap.exec w t = M.exec w t
  | 0 => rfl
  | t + 1 => by
      show stepWith M.reject M.accept M.δ (M.swap.exec w t)
        = stepWith M.accept M.reject M.δ (M.exec w t)
      rw [DTM.swap_exec M w t]
      exact stepWith_swap _ _ _ _

/-- **`P` is closed under complement.** -/
theorem P_compl (L : DecisionProblem) (h : P L) : P (compl L) := by
  obtain ⟨M, T, hT, hM⟩ := h
  refine ⟨M.swap, T, hT, fun w => ?_⟩
  have e : M.swap.exec w (T w.length) = M.exec w (T w.length) := DTM.swap_exec M w _
  obtain ⟨hacc, hrej⟩ := hM w
  constructor
  · intro hc
    show (M.swap.exec w (T w.length)).state = M.reject
    rw [e]
    exact hrej hc
  · intro hnc
    have hnn : ¬¬ L w := hnc
    show (M.swap.exec w (T w.length)).state = M.accept
    rw [e]
    exact hacc (Classical.not_not.mp hnn)

theorem P_compl_iff (L : DecisionProblem) : P (compl L) ↔ P L := by
  constructor
  · intro h
    have h2 := P_compl (compl L) h
    rwa [compl_compl] at h2
  · exact P_compl L

/-- **If `P = NP` then `NP = coNP`.**  Equivalently (contrapositive): `NP ≠ coNP` would imply
`P ≠ NP`.  Whether `NP = coNP` is itself an open problem. -/
theorem NP_eq_coNP_of_PEqNP (h : PEqNP) : NP = coNP := by
  have h' : P = NP := h
  refine class_eq_iff.mpr fun L => ?_
  show NP L ↔ NP (compl L)
  rw [← h']
  exact (P_compl_iff L).symm

/-- Contrapositive form: if `NP ≠ coNP`, then `P ≠ NP`. -/
theorem PNeNP_of_NP_ne_coNP (h : NP ≠ coNP) : PNeNP :=
  fun hPNP => h (NP_eq_coNP_of_PEqNP hPNP)

/-! ## 8. Sanity check: an explicit machine

A concrete machine deciding "the first bit is `1`" in one step, showing that the definitions
behave as intended and that `P` is non-trivially populated. -/

/-- States: `0` start, `1` accept, `2` reject.  Look at the first cell; accept iff it holds `1`. -/
def firstBitOne : DTM where
  numStates := 3
  numWork := 0
  start := 0
  accept := 1
  reject := 2
  accept_ne_reject := by decide
  δ := fun _ s =>
    match s with
    | Sym.bit true => (1, s, Dir.stay)
    | _ => (2, s, Dir.stay)

theorem firstBitOne_decides :
    firstBitOne.DecidesInTime (fun w => w.head? = some true) (fun _ => 1) := by
  intro w
  cases w with
  | nil =>
      refine ⟨fun h => ?_, fun _ => rfl⟩
      simp at h
  | cons b w' =>
      cases b with
      | true => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
      | false => exact ⟨fun h => by simp at h, fun _ => rfl⟩

/-- The language "first bit is `1`" lies in `P` (via the explicit machine above)… -/
theorem firstBitOne_mem_P : P (fun w => w.head? = some true) :=
  ⟨firstBitOne, fun _ => 1, polyBounded_const 1, firstBitOne_decides⟩

/-- …and hence in `NP`, by `P ⊆ NP`. -/
theorem firstBitOne_mem_NP : NP (fun w => w.head? = some true) :=
  P_subset_NP _ firstBitOne_mem_P

/-! ## Axiom audit

`#print axioms` shows only the standard classical axioms (`propext`, `Classical.choice`,
`Quot.sound`), and in particular **no** `sorryAx`: nothing here is assumed or faked. -/

#print axioms P_subset_NP
#print axioms P_compl
#print axioms NP_eq_coNP_of_PEqNP
#print axioms PNeNP_iff
#print axioms firstBitOne_mem_NP

end PvsNP
