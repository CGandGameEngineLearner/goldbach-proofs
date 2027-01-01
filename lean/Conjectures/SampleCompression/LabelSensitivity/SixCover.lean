import Mathlib
import Conjectures.SampleCompression.LabelSensitivity.Rule
import Conjectures.SampleCompression.LabelSensitivity.SubsetSix

namespace PairCover

open PairSix PairRule

-- For i < j the key is 6*i+j. Each byte stores one output mask.
-- From the low byte upwards the labels (i,j) are 00, 10, 01, 11.
private def table : ℕ → ℕ
  | 1 => 0x2f2e2d2c
  | 2 => 0x25242120
  | 3 => 0x1b1e2706
  | 4 => 0x3936030c
  | 5 => 0x33321312
  | 8 => 0x0f0d0b09
  | 9 => 0x1a181210
  | 10 => 0x33302300
  | 11 => 0x26240604
  | 15 => 0x3f3b3733
  | 16 => 0x16120602
  | 17 => 0x3c381c18
  | 22 => 0x3d352d25
  | 23 => 0x29210901
  | 29 => 0x3f2f1f0f
  | _ => 0

private def readPair (i j : X) (a b : Bool) : Row :=
  row (table (6*i.val + j.val) >>> ((if a then 8 else 0) + (if b then 16 else 0)))

def g (i j : X) (a b : Bool) : Row :=
  if i < j then readPair i j a b else if j < i then readPair j i b a else row 0

theorem g_symm (i j : X) (a b : Bool) : g i j a b = g j i b a := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [g, h, not_lt.mpr h.le]
  · simp [g]
  · simp [g, h, not_lt.mpr h.le]

private def subset (a b c d e f : Bool) (i : X) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private abbrev check (h p : Row) : Prop :=
  (∃ i j, p i = true ∧ p j = true ∧ i ≠ j) →
  ∃ i j, p i = true ∧ p j = true ∧ i ≠ j ∧ ∀ k, p k = true → g i j (h i) (h j) k = h k

set_option maxHeartbeats 2000000 in
private theorem certificate : ∀ n ∈ masks, ∀ a b c d e f : Bool,
    check (row n) (subset a b c d e f) := by
  decide +kernel

theorem cover : Works H g := by
  refine ⟨g_symm, ?_⟩
  rintro _ ⟨n, hn, rfl⟩ S hS
  let p : Row := fun i => decide (i ∈ S)
  have he : subset (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) = p := by
    funext i
    fin_cases i <;> rfl
  have hc := certificate n hn (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
  rw [he] at hc
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hS
  obtain ⟨u, v, hu, hv, huv, h⟩ := hc ⟨i, j, decide_eq_true hi, decide_eq_true hj, hij⟩
  exact ⟨u, of_decide_eq_true hu, v, of_decide_eq_true hv, huv,
    fun k hk => h k (decide_eq_true hk)⟩

private def sensitive : Finset (X × X) :=
  {(0, 3), (3, 0), (0, 4), (4, 0), (1, 4), (4, 1)}

private theorem changed :
    ∀ i j k : X, i ≠ k → j ≠ k → ∀ a b c d : Bool,
      g i j a b k ≠ g i j c d k → (i, j) ∈ sensitive := by
  decide +kernel

theorem bound : Count H g ≤ 6 := by
  have hs : {p : X × X | Active H g p.1 p.2} ⊆ (↑sensitive : Set (X × X)) := by
    rintro ⟨i, j⟩ ⟨_, k, hi, hj, a, b, c, d, hne⟩
    exact changed i j k hi.ne hj.ne a b c d hne
  unfold Count
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [Set.ncard_coe_finset]
  decide +kernel

theorem achieves : ∃ d : Rule X, Works H d ∧ Count H d ≤ 6 :=
  ⟨g, cover, bound⟩

end PairCover
