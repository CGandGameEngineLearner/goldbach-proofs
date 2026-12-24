import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloBase
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D65

namespace M25.Cyclo
open NumberField NumberField.InfinitePlace
noncomputable section

abbrev Quint := Oˣ ⧸ (powMonoidHom 5 : Oˣ →* Oˣ).range

private theorem ker_size :
    Nat.card (nsmulAddMonoidHom (α := Additive Oˣ) 5).ker = 5 := by
  let D := (nsmulAddMonoidHom (α := Additive Oˣ) 5).ker
  have hu : rootU^5 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact fifth
  let f : Fin 5 → D := fun n =>
    ⟨Additive.ofMul (rootU^n.val), show (rootU^n.val)^5 = 1 by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hu, one_pow]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro n m he
      have hv := congrArg (fun z : D => (z.1.toMul : O)) he
      change ((rootU^n.val : Oˣ) : O) = ((rootU^m.val : Oˣ) : O) at hv
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hv
      exact Fin.ext (pow_injOn_Iio_orderOf (x := ξ)
        (by rw [prim.eq_orderOf.symm];exact n.isLt)
        (by rw [prim.eq_orderOf.symm];exact m.isLt) hv)
    · intro z
      have hz : z.1.toMul ^ 5 = 1 := z.property
      have hp : (z.1.toMul : O)^5 = 1 := by simpa using congrArg (fun x : Oˣ => (x:O)) hz
      obtain ⟨i,hi,h⟩ := prim.eq_pow_of_pow_eq_one hp
      refine ⟨⟨i,hi⟩,Subtype.ext (Additive.toMul.injective (Units.ext ?_))⟩
      change ((rootU ^ i : Oˣ) : O) = (z.1.toMul : O)
      rw [Units.val_pow_eq_pow_val]
      exact h
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_fin _)

theorem quint_card : Nat.card Quint = 25 := by
  have hr : NumberField.Units.rank L = 1 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero L (by decide : 2 < 5),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 5 L,
      Nat.totient_prime (by decide : Nat.Prime 5)]
  letI : Group.FG Oˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have h := AddSubgroup.index_range_nsmul_of_fg (Additive Oˣ) (by decide : (5:ℕ) ≠ 0)
  rw [NumberField.Units.finrank_eq, hr, ker_size] at h
  change (nsmulAddMonoidHom (α := Additive Oˣ) 5).range.index = 25
  norm_num at h ⊢
  exact h

end
end M25.Cyclo
