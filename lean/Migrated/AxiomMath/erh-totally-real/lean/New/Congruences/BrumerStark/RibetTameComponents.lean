import New.BrumerStark.CharacterFourierInterpolation
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! # Integral decomposition of the supported character order at the tame subgroup

Only the order of the tame subgroup is inverted. The supported roster can be any
finite family, including a proper subset of the characters in each tame fibre.
-/

noncomputable section
namespace ERH.DKRibet

open New.BrumerStark
open scoped Classical

variable {G O X : Type} [CommGroup G] [CommRing O] [IsDomain O]
  (H : Subgroup G) [Fintype H] (χ : X → G →* Oˣ)

private theorem tame_numerator (ψ : G →* Oˣ) (j : X) :
    characterEvaluation χ (characterNumerator H ψ) j =
      if ψ.comp H.subtype = (χ j).comp H.subtype then (Fintype.card H : O) else 0 := by
  let r := (Units.coeHom O).comp ((ψ.comp H.subtype)⁻¹ * (χ j).comp H.subtype)
  have he : characterEvaluation χ (characterNumerator H ψ) j = ∑ g : H, r g := by
    change MonoidAlgebra.lift O O G _ (∑ g : H, _) = _
    simp [r, MonoidAlgebra.lift_single, smul_eq_mul]
  rw [he]
  split_ifs with h
  · simp [r, h]
  · apply sum_hom_units_eq_zero
    intro hr
    apply h
    apply MonoidHom.ext
    intro g
    have hh := DFunLike.congr_fun hr g
    change (↑((ψ g)⁻¹ * χ j g) : O) = 1 at hh
    exact inv_mul_eq_one.mp (Units.ext hh)

/-- Tame characters actually occurring in the selected roster. -/
abbrev TameCharacter := Set.range fun i ↦ (χ i).comp H.subtype

variable {H χ}
private def tameLabel (i : X) : TameCharacter H χ := ⟨_, i, rfl⟩

variable (H χ)

/-- Characters in the selected roster with a given restriction. -/
abbrev TameFibre (c : TameCharacter H χ) := {i : X // (χ i).comp H.subtype = c.val}

private abbrev part (c : TameCharacter H χ) := fun i : TameFibre H χ c ↦ χ i.val

/-- Restrict a common integral coefficient to one tame character. -/
def restrictTame (c : TameCharacter H χ) :
    (characterEvaluation χ).range →+* (characterEvaluation (part H χ c)).range where
  toFun z := ⟨fun j ↦ z.val j.val, by
    obtain ⟨u, h⟩ := z.property
    exact ⟨u, funext fun j ↦ congrFun h j.val⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The character order is integrally the product of its nonempty tame fibres.
The inverse uses the tame Fourier numerators, normalized by the unit group order. -/
def tameCharacterEquiv [Finite X] (hcard : IsUnit (Fintype.card H : O)) :
    (characterEvaluation χ).range ≃+* ∀ c : TameCharacter H χ, (characterEvaluation (part H χ c)).range := by
  classical
  let proj := RingHom.pi (restrictTame H χ)
  refine RingEquiv.ofBijective proj ⟨?_, ?_⟩
  · intro x y eq
    apply Subtype.ext
    funext j
    let c := tameLabel (H := H) (χ := χ) j
    exact congrArg (fun z : (characterEvaluation (part H χ c)).range ↦ z.val ⟨j,rfl⟩) (congrFun eq c)
  · intro x
    let : Fintype (TameCharacter H χ) := Fintype.ofFinite _
    choose u hu using fun c ↦ (x c).property
    let rep (c : TameCharacter H χ) := c.property.choose
    let e (c : TameCharacter H χ) := (↑hcard.unit⁻¹ : O) • characterNumerator H (χ (rep c))
    have read (c : TameCharacter H χ) (j : X) :
        characterEvaluation χ (e c) j = if c = tameLabel (H := H) (χ := χ) j then 1 else 0 := by
      change MonoidAlgebra.lift O O G _ ((↑hcard.unit⁻¹ : O) • _) = _
      rw [map_smul, smul_eq_mul]
      change _ * characterEvaluation χ (characterNumerator H (χ (rep c))) j = _
      rw [tame_numerator, show (χ (rep c)).comp H.subtype = c.val from c.property.choose_spec]
      split_ifs with a b b
      · exact (congrArg ((↑hcard.unit⁻¹ : O) * ·) hcard.unit_spec.symm).trans hcard.unit.inv_mul
      · exact (b (Subtype.ext a)).elim
      · exact (a (congrArg Subtype.val b)).elim
      · exact mul_zero _
    let y := ∑ c, e c * u c
    refine ⟨(characterEvaluation χ).rangeRestrict y, ?_⟩
    funext c
    apply Subtype.ext
    funext j
    change (characterEvaluation χ y) j.val = (x c).val j
    have hj : tameLabel (H := H) (χ := χ) j.val = c := Subtype.ext j.property
    simp only [y, map_sum, Finset.sum_apply, map_mul, Pi.mul_apply, read, hj, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact congrFun (hu c) j

omit [IsDomain O] in
/-- The order of the prime-to-p complement is a unit in every integral
coefficient algebra of the p-adic integers. -/
theorem sylowComplement_card_isUnit {p : ℕ} [Fact p.Prime] [Finite G] [Algebra ℤ_[p] O]
    (P : Sylow p G) [Fintype (sylowComplement P)] : IsUnit (Fintype.card (sylowComplement P) : O) := by
  have hc : P.toSubgroup.IsComplement' (sylowComplement P) :=
    (Subgroup.exists_right_complement'_of_coprime P.card_coprime_index).choose_spec
  rw [← Nat.card_eq_fintype_card, ← hc.symm.index_eq_card]
  have unit : IsUnit (P.toSubgroup.index : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 P.not_dvd_index))
  simpa using unit.map (algebraMap ℤ_[p] O)

/-- Project onto the prime-to-p complement along the Sylow subgroup. -/
def tameProjection [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) : G →* sylowComplement P :=
  let hc : P.toSubgroup.IsComplement' (sylowComplement P) :=
    (Subgroup.exists_right_complement'_of_coprime P.card_coprime_index).choose_spec
  hc.symm.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' P.toSubgroup)

theorem tameProjection_restrict [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (h : sylowComplement P) : tameProjection P h.val = h := by
  let hc : P.toSubgroup.IsComplement' (sylowComplement P) :=
    (Subgroup.exists_right_complement'_of_coprime P.card_coprime_index).choose_spec
  apply hc.symm.QuotientMulEquiv.symm.injective
  exact hc.symm.QuotientMulEquiv.symm_apply_apply _

theorem tameProjection_sylow [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (h : P.toSubgroup) : tameProjection P h.val = 1 := by
  let hc : P.toSubgroup.IsComplement' (sylowComplement P) :=
    (Subgroup.exists_right_complement'_of_coprime P.card_coprime_index).choose_spec
  change hc.symm.QuotientMulEquiv (h.val : G ⧸ P.toSubgroup) = 1
  rw [(QuotientGroup.eq_one_iff _).mpr h.property, map_one]

omit [IsDomain O] in
/-- In residue characteristic p every character reduces to the lift of its
restriction to the tame complement. This holds in any reduced residue algebra. -/
theorem tameProjection_residue [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {k : Type} [CommRing k] [IsReduced k] [CharP k p] (red : O →+* k) (η : G →* Oˣ) (g : G) :
    red (η g : O) = red (η (tameProjection P g).val : O) := by
  let hc : P.toSubgroup.IsComplement' (sylowComplement P) :=
    (Subgroup.exists_right_complement'_of_coprime P.card_coprime_index).choose_spec
  obtain ⟨⟨u,h⟩,rfl⟩ := hc.2 g
  obtain ⟨n,hn⟩ := P.isPGroup u
  have hu : red (η u.val : O) = 1 := by
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p ^ n, ?_⟩
    rw [sub_pow_char_pow, one_pow, sub_eq_zero, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow,
      show u.val ^ p ^ n = 1 from congrArg Subtype.val hn, map_one, Units.val_one, map_one]
  simp only [map_mul, Units.val_mul, hu, tameProjection_sylow, tameProjection_restrict, one_mul]

end ERH.DKRibet
