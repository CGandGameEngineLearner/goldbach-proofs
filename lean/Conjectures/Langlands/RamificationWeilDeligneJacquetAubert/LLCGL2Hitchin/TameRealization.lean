
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.TameConverse
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCLocalFactors


/-!
# Realizing the regular parameters over a quadratic residue extension

Choose a generator of Eˣ, and use its norm as generator of kˣ. Every regular
inertia orbit can be evaluated by actual finite-field characters. The choice of an
eigenvalue in the orbit does not affect the Gauss coefficient.
-/

namespace LanglandsGaloisGeo.LLCGL2Hitchin.Converse
noncomputable section

open Fintype Algebra
variable {k E C : Type*} [Field k] [Field E] [Field C] [Fintype k] [Fintype E]
  [Algebra k E]

open DepthZero

/-- The chosen generator is shared by the extension and its norm twists. -/
def Generates {F : Type*} [Field F] (g : Fˣ) : Prop :=
  ∀ x : Fˣ, x ∈ Subgroup.zpowers g

variable {g : Eˣ}

omit [Fintype k] in
theorem Generates.norm (hg : Generates g) :
    Generates (Units.map (Algebra.norm k) g) := by
  intro a
  obtain ⟨x, rfl⟩ := FiniteField.unitsMap_norm_surjective k E a
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, (map_zpow _ _ _).symm⟩

theorem realize_value (hg : Generates g) {a : Cˣ} (ha : a ^ card E = a) :
    ∃ χ : MulChar E C, χ.toUnitHom g = a := by
  classical
  have ht : a ∈ rootsOfUnity (card Eˣ) C := by
    rw [mem_rootsOfUnity, Fintype.card_units]
    apply mul_right_cancel (b := a)
    rw [pow_sub_one_mul Fintype.card_ne_zero, one_mul, ha]
  exact ⟨MulChar.ofRootOfUnity ht hg, Units.ext (MulChar.ofRootOfUnity_spec ht hg)⟩

/-- Pull back a base-field character by the norm. -/
def normLift (η : MulChar k C) : MulChar E C :=
  ⟨η.toMonoidHom.comp (Algebra.norm k), by
    intro x hx
    change η (Algebra.norm k x) = 0
    rw [MulChar.apply_eq_zero_iff]
    simpa [isUnit_iff_ne_zero, Algebra.norm_ne_zero_iff] using hx⟩

/-- Restrict an extension-field character to the base field. -/
def central (χ : MulChar E C) : MulChar k C :=
  ⟨χ.toMonoidHom.comp (algebraMap k E).toMonoidHom, by
    intro x hx
    change χ (algebraMap k E x) = 0
    rw [MulChar.apply_eq_zero_iff]
    simpa [isUnit_iff_ne_zero] using hx⟩

/-- Inertia value of a base-field character at the norm generator. -/
def baseValue (g : Eˣ) (η : MulChar k C) : inertia (card k) C :=
  ⟨η.toUnitHom (Units.map (Algebra.norm k) g), by
    change (η.toUnitHom _ : Cˣ) ^ card k = _
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, ← map_pow, FiniteField.pow_card]⟩

/-- Record the pair of conjugate character values at the generator. -/
def pair (k : Type*) [Fintype k] (g : Eˣ) (χ : MulChar E C) : Sym2 Cˣ :=
  s(χ.toUnitHom g, χ.toUnitHom g ^ card k)

theorem realize_orbit (h₂ : Module.finrank k E = 2) (hg : Generates g)
    (o : Orbit (card k) C) : ∃ χ : MulChar E C, o.val = pair k g χ := by
  obtain ⟨a, ha, _, he⟩ := o.prop
  have ht : a ^ card E = a := by
    rw [Module.card_eq_pow_finrank (K := k), h₂, sq, pow_mul, ha]
  obtain ⟨χ, hχ⟩ := realize_value hg ht
  exact ⟨χ, by rw [he, pair, hχ]⟩

omit [Fintype E] [Field k] [Algebra k E] in
theorem regular_of_pair {o : Orbit (card k) C} {χ : MulChar E C}
    (hp : o.val = pair k g χ) : Regular k χ := by
  obtain ⟨a, _, ha, he⟩ := o.prop
  rw [he, pair, Sym2.eq_iff] at hp
  refine ⟨g, fun h => ha ?_⟩
  have h' : χ.toUnitHom g ^ card k = χ.toUnitHom g := by
    apply Units.ext
    rwa [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, ← map_pow]
  rw [h'] at hp
  rcases hp with h | h <;> exact h.2.trans h.1.symm

theorem pair_twist {o : Orbit (card k) C} {χ : MulChar E C}
    (hp : o.val = pair k g χ) (η : MulChar k C) :
    (o.twist (baseValue g η)).val = pair k g (χ * normLift η) := by
  have he : (χ * normLift η).toUnitHom g = χ.toUnitHom g * (baseValue g η).val := by
    apply Units.ext
    rw [MulChar.coe_toUnitHom, MulChar.mul_apply, Units.val_mul, MulChar.coe_toUnitHom]
    rfl
  have hf : (baseValue g η).val ^ card k = (baseValue g η).val := (baseValue g η).prop
  change o.val.map _ = _
  rw [hp, pair, Sym2.map_mk, pair, he, mul_pow, hf]

theorem restrict_value (h₂ : Module.finrank k E = 2)
    {o : Orbit (card k) C} {χ : MulChar E C} (hp : o.val = pair k g χ) :
    o.restrict = baseValue g (central χ) := by
  apply Subtype.ext
  apply Units.ext
  change (o.val.mul : C) = (central χ).toUnitHom (Units.map (Algebra.norm k) g)
  rw [hp, pair, Sym2.mul_mk, Units.val_mul, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom,
    MulChar.coe_toUnitHom, Units.coe_map]
  change _ = χ (algebraMap k E (Algebra.norm k (g : E)))
  rw [quadratic_norm h₂, map_mul, map_pow]

theorem center_of_restrict (h₂ : Module.finrank k E = 2) (hg : Generates g)
    {o o' : Orbit (card k) C} {χ χ' : MulChar E C}
    (hp : o.val = pair k g χ) (hp' : o'.val = pair k g χ')
    (he : o.restrict = o'.restrict) : SameCenter k χ χ' := by
  rw [restrict_value h₂ hp, restrict_value h₂ hp'] at he
  have hc : central (k := k) χ = central χ' := by
    apply (MulChar.eq_iff (Generates.norm (k := k) hg) (central χ) (central χ')).mpr
    exact congrArg (fun y : inertia (card k) C => y.val.val) he
  exact fun b => DFunLike.congr_fun hc b

/-- Finite Gauss coefficient with the inverse multiplicative character. -/
def coefficient (χ : MulChar E C) (ψ : AddChar k C) : C :=
  ∑ x : E, χ⁻¹ x * ψ (trace k E x)

theorem coefficient_eq (hg : Generates g) {χ χ' : MulChar E C}
    (h : pair k g χ = pair k g χ') (ψ : AddChar k C) :
    coefficient χ ψ = coefficient χ' ψ := by
  rw [pair, pair, Sym2.eq_iff] at h
  rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
  · have he : χ = χ' := (MulChar.eq_iff hg _ _).mpr (congrArg Units.val ha)
    rw [he]
  · have he : χ = χ' ^ card k := by
      apply (MulChar.eq_iff hg _ _).mpr
      simpa only [Units.ext_iff, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom,
        MulChar.pow_apply_coe] using ha
    refine Fintype.sum_equiv (FiniteField.frobeniusAlgEquivOfAlgebraic k E).toEquiv _ _ ?_
    intro x
    change _ = χ'⁻¹ (x ^ card k) * ψ (trace k E (x ^ card k))
    rw [he, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv',
      MulChar.pow_apply' _ Fintype.card_ne_zero, map_pow, trace_frob]

/-- Realized conductor-zero input to the local factor formulas. The uniformizer
power and u-variable are handled separately in the depth-zero parameter layer. -/
def residueData (h₂ : Module.finrank k E = 2) (hg : Generates g)
    (ψ : AddChar k C) : GaussData (card k) C where
  wild := 0
  not_one := Nat.zero_ne_one
  base a :=
    let η := (realize_value (Generates.norm (k := k) hg) (a := a.val) a.prop).choose
    ∑ x : k, η⁻¹ x * ψ x
  extension o := coefficient (realize_orbit h₂ hg o).choose ψ

theorem residue_extension (h₂ : Module.finrank k E = 2) (hg : Generates g)
    (ψ : AddChar k C) {o : Orbit (card k) C} {χ : MulChar E C}
    (hp : o.val = pair k g χ) :
    (residueData h₂ hg ψ).extension o = coefficient χ ψ :=
  coefficient_eq hg ((realize_orbit h₂ hg o).choose_spec.symm.trans hp) ψ

theorem residue_twist (h₂ : Module.finrank k E = 2) (hg : Generates g)
    (ψ : AddChar k C) {o : Orbit (card k) C} {χ : MulChar E C}
    (hp : o.val = pair k g χ) (η : MulChar k C) :
    (residueData h₂ hg ψ).extension (o.twist (baseValue g η)) =
      twistedGauss χ⁻¹ η⁻¹ ψ 1 := by
  rw [residue_extension h₂ hg ψ (pair_twist hp η)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MulChar.inv_apply_eq_inv', MulChar.mul_apply, mul_inv,
    MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', one_mul]
  rfl

theorem residue_base (h₂ : Module.finrank k E = 2) (hg : Generates g)
    (ψ : AddChar k C) (η : MulChar k C) :
    (residueData h₂ hg ψ).base (baseValue g η) = ∑ x : k, η⁻¹ x * ψ x := by
  let h := realize_value (Generates.norm (k := k) hg)
    (a := (baseValue g η).val) (baseValue g η).prop
  have he : h.choose = η := by
    apply (MulChar.eq_iff (Generates.norm (k := k) hg) _ _).mpr
    exact congrArg Units.val h.choose_spec
  change ∑ x : k, h.choose⁻¹ x * ψ x = _
  rw [he]

omit [Fintype E] [Field k] [Algebra k E] in
theorem Regular.inverse {χ : MulChar E C} (hχ : Regular k χ) :
    Regular k χ⁻¹ := by
  obtain ⟨x, hx⟩ := hχ
  exact ⟨x, by simpa only [MulChar.inv_apply_eq_inv', Ne, inv_inj] using hx⟩

variable [CharZero C] [HasEnoughRootsOfUnity C (Monoid.exponent kˣ)]

/-- Injectivity of the tame epsilon data on the regular inertia orbits with fixed
restriction. This applies to the explicit finite Gauss coefficients above. -/
theorem extension_rigid (h₂ : Module.finrank k E = 2) (hg : Generates g)
    {ψ : AddChar k C} (hψ : ψ ≠ 1) {o o' : Orbit (card k) C} (hc : o.restrict = o'.restrict)
    (he : ∀ a : inertia (card k) C, (residueData h₂ hg ψ).extension (o.twist a) =
      (residueData h₂ hg ψ).extension (o'.twist a)) :
    o = o' := by
  obtain ⟨χ, hp⟩ := realize_orbit h₂ hg o
  obtain ⟨χ', hp'⟩ := realize_orbit h₂ hg o'
  have hcent := center_of_restrict h₂ hg hp hp' hc
  have hci : SameCenter k χ⁻¹ χ'⁻¹ := by
    intro b
    rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hcent b]
  have ht (η : MulChar k C) : twistedGauss χ⁻¹ η ψ 1 = twistedGauss χ'⁻¹ η ψ 1 := by
    have h := he (baseValue g η⁻¹)
    rwa [residue_twist h₂ hg ψ hp, residue_twist h₂ hg ψ hp', inv_inv] at h
  have hs := inertia_pair h₂ hψ (regular_of_pair hp).inverse (regular_of_pair hp').inverse hci ht g
  apply Subtype.ext
  rw [hp, hp', pair, pair]
  simpa only [Sym2.eq_iff, Units.ext_iff, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom,
    MulChar.inv_apply_eq_inv', inv_pow, inv_inj] using hs

end
end LanglandsGaloisGeo.LLCGL2Hitchin.Converse
