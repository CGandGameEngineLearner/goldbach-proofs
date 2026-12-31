
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Realizations
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! A₁, A₂ and B₂ in the standard dihedral models. Simple indices
false and true denote the two adjacent reflections sr 0 and sr 1. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace SmallTypes
open DihedralGroup Finset

def simple {n : ℕ} [NeZero n] (b : Bool) : DihedralGroup n :=
  sr (if b then 1 else 0)

def length {n : ℕ} [NeZero n] : DihedralGroup n → ℕ
  | r j => 2 * min j.val (n - j.val)
  | sr j => if j.val ≤ 1 then 1 else 3

def a1 : Weyl Unit (DihedralGroup 1) where
  s _ := sr 0
  inj := by decide +kernel
  len := length
  zero := by decide +kernel
  inv := by decide +kernel
  square := by decide +kernel
  step := by decide +kernel
  desc := by decide +kernel
  exchange := by decide +kernel
  longest := sr 0
  reverseLen := by decide +kernel

def a2 : Weyl Bool (DihedralGroup 3) where
  s := simple
  inj := by decide +kernel
  len := length
  zero := by decide +kernel
  inv := by decide +kernel
  square := by decide +kernel
  step := by decide +kernel
  desc := by decide +kernel
  exchange := by decide +kernel
  longest := sr 2
  reverseLen := by decide +kernel

def b2 : Weyl Bool (DihedralGroup 4) where
  s := simple
  inj := by decide +kernel
  len := length
  zero := by decide +kernel
  inv := by decide +kernel
  square := by decide +kernel
  step := by decide +kernel
  desc := by decide +kernel
  exchange := by decide +kernel
  longest := r 2
  reverseLen := by decide +kernel

theorem orders : Fintype.card (DihedralGroup 1) = 2 ∧
    Fintype.card (DihedralGroup 3) = 6 ∧ Fintype.card (DihedralGroup 4) = 8 := by
  simp [DihedralGroup.card]

theorem rank_two_pairs : Fintype.card (Finset Bool × Finset Bool) = 16 := by
  simp [Fintype.card_finset]

theorem a2_braid : orderOf (a2.s false * a2.s true) = 3 :=
  show orderOf (r (1 : ZMod 3)) = 3 from orderOf_r_one

theorem b2_braid : orderOf (b2.s false * b2.s true) = 4 :=
  show orderOf (r (1 : ZMod 4)) = 4 from orderOf_r_one

theorem a2_opposition : a2.cut a2.longest univ {false} = {true} := by
  ext j
  cases j <;> simp [Weyl.mem_cut] <;> decide +kernel

theorem b2_opposition : b2.cut b2.longest univ {false} = {false} := by
  ext j
  cases j <;> simp [Weyl.mem_cut] <;> decide +kernel

end SmallTypes
end LFInfra.AubertZelevinsky
