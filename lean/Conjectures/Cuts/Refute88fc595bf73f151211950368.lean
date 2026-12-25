import Mathlib
import Conjectures.Cuts.Refute88fc595bf73f151211950368.Shape
import Conjectures.Cuts.Refute88fc595bf73f151211950368.Coding
import Conjectures.Cuts.Refute88fc595bf73f151211950368.Robust

/- A counterexample to KC03. Row 174 has seven points, each with two
zero parity checks. Shape verifies the incidence and gap conditions.
Coding gives the masks, including those for the seven singleton cuts.
Robust proves recovery after a known erasure for arbitrary admissible
nonnegative real signals, with no restriction on their total mass. -/

theorem Conjectures.Cuts.Refute88fc595bf73f151211950368 : ¬ (open scoped Classical in
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let D := Finset.range 171
let idx := fun q : ℕ => (Q.filter fun x => x < q).card
let realCut := fun V : Finset ℕ => (cut V).image idx
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  ∃ V ∈ (Finset.range 169).powerset, realCut V = U ∨ realCut V = D \ U
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 12 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  robust D (I.image r)
∀ (r : ℕ → Finset ℕ) (owner : ℕ → ℕ), design r owner →
∀ i ∈ K, 3 ≤ (r i).card → ∃ x ∈ r i, ¬ enc {x}) := by
  intro h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := KC03Frame.shape
  have hsize : (KC03Frame.R 174).card = 7 := by
    rw [← KC03Frame.tab (i := 174) (Finset.mem_range.mpr (by decide))]
    decide +kernel
  obtain ⟨x,hx,hbad⟩ := h KC03Frame.R KC03Frame.label
    ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,KC03Frame.all_enc,KC03Frame.robust⟩
    174 (by decide) (by rw [hsize]; decide)
  exact hbad (KC03Frame.chosen_enc x hx)
