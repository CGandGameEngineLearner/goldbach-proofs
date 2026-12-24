import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Index
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Disc

namespace X13
open NumberField Polynomial NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

private theorem sqker (L : Type*) [Field L] [NumberField L] :
    Nat.card (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker = 2 := by
  classical
  let D := (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker
  let f : Bool → D := fun b =>
    if b then ⟨Additive.ofMul (-1 : (𝓞 L)ˣ), show ((-1 : (𝓞 L)ˣ)^2) = 1 by simp⟩
    else ⟨0, by simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      have h' := congrArg (fun z : D => (z.1.toMul : 𝓞 L)) h
      cases b <;> cases c <;> norm_num [f] at *
    · intro z
      have hz : z.1.toMul ^ 2 = 1 := z.property
      have hsq : (z.1.toMul : 𝓞 L)^2 = 1 := by
        simpa using congrArg (fun x : (𝓞 L)ˣ => (x : 𝓞 L)) hz
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact ⟨false, Subtype.ext (Additive.toMul.injective (Units.ext h.symm))⟩
      · exact ⟨true, Subtype.ext (Additive.toMul.injective (Units.ext h.symm))⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp)

theorem sqIndex (hm : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6) :
    Nat.card (Units.modPow (𝓞 K) 2) = 8 := by
  have hr : NumberField.Units.rank K = 2 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
      noReal hm, threeComplex hm hd]
  letI : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have h := AddSubgroup.index_range_nsmul_of_fg
    (Additive (𝓞 K)ˣ) (by decide : (2:ℕ) ≠ 0)
  rw [NumberField.Units.finrank_eq, hr, sqker K] at h
  change (nsmulAddMonoidHom (α := Additive (𝓞 K)ˣ) 2).range.index = 8
  norm_num at h ⊢
  exact h

end X13
