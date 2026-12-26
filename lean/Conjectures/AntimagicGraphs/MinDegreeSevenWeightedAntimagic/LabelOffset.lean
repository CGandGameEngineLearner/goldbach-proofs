import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelGlue
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelTerminal

/-! Integer offsets for centers and leaves, and their residues modulo three. -/
namespace WAM.Label
open Finset

variable {X Y : Type}

def offA (s : Y → ZMod 3) (i j : Y → ℕ) (y : Y) : ℤ :=
  if s y = 1 then 3 * (i y : ℤ) - 2 else 3 * (j y : ℤ) - 1

def offB (s : Y → ZMod 3) (i j : Y → ℕ) (y : Y) : ℤ :=
  if s y = 1 then 3 * (j y : ℤ) - 1 else 3 * (i y : ℤ) - 2

def leaf (A : Y → ℤ) (i j : Y → ℕ) (y : Y) : ℤ :=
  A y + 3 * ((i y : ℤ) + (j y : ℤ) - 1)

lemma leaf_res (A : Y → ℤ) (i j : Y → ℕ) (y : Y) :
    (leaf A i j y : ZMod 3) = (A y : ZMod 3) := res_three _ _

lemma control_res (s : Y → ZMod 3) (hs : ∀ y, s y ≠ 0) (i j : Y → ℕ) (y : Y) :
    (offA s i j y : ZMod 3) = s y ∧ (offB s i j y : ZMod 3) = -s y := by
  have h₃ : (3 : ZMod 3) = 0 := by decide
  have h₂ : -(2 : ZMod 3) = 1 := by decide
  have he : s y = 1 ∨ s y = -1 :=
    (by decide : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = -1) _ (hs y)
  rcases he with he | he
  · simp [offA, offB, he, h₂, h₃]
  · simp [offA, offB, he, h₂, h₃, show (-1 : ZMod 3) ≠ 1 by decide]

variable [Fintype Y] {i j k : Y → ℕ}

lemma atA_eq (adj : Bool) (s : Y → ZMod 3) (hi : Index i) (hj : Index j) (y : Y) :
    (atA adj s i j y : ℤ) = offA s i j y + (adj.toNat : ℤ) := by
  have hy := bounds hi y
  have hz := bounds hj y
  unfold atA offA positive negative
  split <;> omega

lemma atB_eq (adj : Bool) (s : Y → ZMod 3) (hi : Index i) (hj : Index j) (y : Y) :
    (atB adj s i j y : ℤ) = offB s i j y + (adj.toNat : ℤ) := by
  have hy := bounds hi y
  have hz := bounds hj y
  unfold atB offB positive negative
  split <;> omega

lemma anchor_eq (adj : Bool) (hk : Index k) (y : Y) :
    (anchor adj (k y) : ℤ) = 3 * (k y : ℤ) - 2 * (adj.toNat : ℤ) := by
  have hy := bounds hk y
  cases adj <;> simp [anchor]
  omega

lemma off_total (adj : Bool) (s : Y → ZMod 3) (hi : Index i) (hj : Index j)
    (hk : Index k) (y : Y) :
    (anchor adj (k y) : ℤ) + ((atA adj s i j y : ℤ) + (atB adj s i j y : ℤ)) =
      3 * ((i y : ℤ) + (j y : ℤ) - 1) + 3 * (k y : ℤ) := by
  rw [anchor_eq adj hk, atA_eq adj s hi hj, atB_eq adj s hi hj]
  unfold offA offB
  split <;> ring

lemma anchor_sum (adj : Bool) (hk : Index k) (S : Finset Y) :
    (∑ y ∈ S, (anchor adj (k y) : ℤ)) =
      3 * (∑ y ∈ S, (k y : ℤ)) - 2 * S.card * (adj.toNat : ℤ) := by
  simp only [anchor_eq adj hk, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

variable [DecidableEq X]

def center (J : Controls X Y) (A : X → ℤ) (s : Y → ZMod 3) (i j : Y → ℕ) (x : X) : ℤ :=
  A x + ∑ y ∈ J.hit x, if J.a y = x then offA s i j y else offB s i j y

lemma center_res (J : Controls X Y) (A : X → ℤ) (s : Y → ZMod 3)
    (hs : ∀ y, s y ≠ 0) (i j : Y → ℕ) (x : X) :
    (center J A s i j x : ZMod 3) = J.score (fun x => (A x : ZMod 3)) s x := by
  rw [center, Int.cast_add, Int.cast_sum, Controls.score]
  congr 1
  apply sum_congr rfl
  intro y _
  unfold Controls.valAt
  split
  · exact (control_res s hs i j y).1
  · exact (control_res s hs i j y).2

lemma control_sum (J : Controls X Y) (adj : Bool) (s : Y → ZMod 3)
    (hi : Index i) (hj : Index j) (x : X) :
    (∑ y with J.a y = x, (atA adj s i j y : ℤ)) +
      (∑ y with J.b y = x, (atB adj s i j y : ℤ)) =
    (∑ y ∈ J.hit x, if J.a y = x then offA s i j y else offB s i j y) +
      ((J.hit x).card : ℤ) * (adj.toNat : ℤ) := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, sum_filter, sum_filter,
    ← sum_add_distrib, Controls.hit, sum_filter]
  apply sum_congr rfl
  intro y _
  rw [atA_eq adj s hi hj, atB_eq adj s hi hj]
  by_cases ha : J.a y = x
  · have hb : J.b y ≠ x := fun hh => J.ab y (ha.trans hh.symm)
    simp [ha, hb]
  · by_cases hb : J.b y = x <;> simp [ha, hb]

end WAM.Label
