import New.Congruences.FirstOrder.RitterWeissLayerCharacters
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.Sylow

/-!
# The cyclotomic class labels of the finite layer over the real base

The image of the signed cyclotomic class map is the full Galois group of the
layer over the maximal real subfield. The sign detects the restriction to the
quadratic CM field, and the cyclotomic kernel fixes precisely the layer.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.Selmer

section Layer

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω] (b : ℕ)

local notation "F" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "Γ" => Gal(New.Ω / E)
local notation "labels" => (ZMod (ℓ ^ b))ˣ × ℤˣ
local instance (b : ℕ) : Algebra F (layerField ℓ E b) := layerBaseAlgebra b
local notation "G" => H ≃ₐ[F] H

private theorem layerAction_true (g : Γ) :
    layerAction (ℓ := ℓ) b g true = layerAction b (1 : Γ) true * layerAction b g false := rfl

private theorem layerAction_false_mul (g t : Γ) :
    layerAction (ℓ := ℓ) b (g * t) false = layerAction b g false * layerAction b t false := rfl

/-- Multiplication of the actual automorphisms agrees with the product of
signed class labels. -/
theorem layerAction_mul (g t : Γ) (ε δ : Bool) :
    layerAction (ℓ := ℓ) b (g * t) (xor ε δ) = layerAction b g ε * layerAction b t δ := by
  let c := layerAction (ℓ := ℓ) b (1 : Γ) true
  let a (g : Γ) := layerAction (ℓ := ℓ) b g false
  have hs (g : Γ) : layerAction (ℓ := ℓ) b g true = c * a g := layerAction_true b g
  have hm : a (g * t) = a g * a t := layerAction_false_mul b g t
  have hc : a g * c = c * a g := (layerAction_commutes_star (ℓ := ℓ) b g false).eq
  have hcc : c * c = 1 := layerConj_sq b
  cases ε <;> cases δ
  · exact hm
  · change layerAction b (g * t) true = a g * layerAction b t true
    rw [hs, hs, hm, ← mul_assoc, ← hc, mul_assoc]
  · change layerAction b (g * t) true = layerAction b g true * a t
    rw [hs, hs, hm, mul_assoc]
  · change a (g * t) = layerAction b g true * layerAction b t true
    rw [hs, hs, hm, mul_assoc, ← mul_assoc (a g) c, hc, mul_assoc c (a g), ← mul_assoc c c, hcc, one_mul]

private theorem layerAction_false_ne_true (g t : Γ) :
    layerAction (ℓ := ℓ) b g false ≠ layerAction b t true := by
  intro he
  apply IsCMField.complexConj_ne_one E
  apply AlgEquiv.ext
  intro x
  have hx := congrArg Subtype.val (DFunLike.congr_fun he (algebraMap E H x))
  change g (algebraMap E New.Ω x) = New.cmConj (t (algebraMap E New.Ω x)) at hx
  rw [g.commutes, t.commutes, New.cmConj_algebraMap] at hx
  exact (algebraMap E New.Ω).injective hx.symm

/-- Equality on the layer detects both the sign on E and the cyclotomic class
over E. -/
theorem layerAction_eq_iff_class {g t : Γ} {ε δ : Bool} :
    layerAction (ℓ := ℓ) b g ε = layerAction b t δ ↔ layerClass ℓ E b g ε = layerClass ℓ E b t δ := by
  rw [layerClass_eq_iff]
  constructor
  · intro he
    have hs : ε = δ := by
      cases ε <;> cases δ
      · rfl
      · exact (layerAction_false_ne_true b g t he).elim
      · exact (layerAction_false_ne_true b t g he.symm).elim
      · rfl
    subst δ
    refine ⟨rfl, ?_⟩
    rw [← New.fixingSubgroup_fixedFieldOf (K := E) (layerKer ℓ E b)]
    intro x
    have hh := congrArg Subtype.val (DFunLike.congr_fun he (x : H))
    have ht : g • x.val = t • x.val := by
      cases ε
      · exact hh
      · exact New.cmConj.injective hh
    change (g⁻¹ * t) • x.val = x.val
    rw [mul_smul, ← ht, inv_smul_smul]
  · rintro ⟨rfl, hk⟩
    apply AlgEquiv.ext
    intro x
    have hx : (g⁻¹ * t) • x.val = x.val := x.property ⟨_, hk⟩
    have he : t • x.val = g • x.val := by
      simpa only [mul_smul, smul_inv_smul] using congrArg (fun z : New.Ω ↦ g • z) hx
    apply Subtype.ext
    cases ε
    · exact he.symm
    · exact congrArg New.cmConj he.symm

/-- Every automorphism over the real base has a signed native representative. -/
theorem exists_layerAction (s : G) : ∃ (g : Γ) (ε : Bool), layerAction b g ε = s := by
  let := isGalois_layer_over_real (ℓ := ℓ) (E := E) b
  let := IsScalarTower.of_algebraMap_eq (R := F) (S := H) (A := New.Ω) fun _ ↦ rfl
  obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective New.Ω s
  by_cases ht : t ∈ (toGalPlus E).range
  · obtain ⟨g, rfl⟩ := ht
    refine ⟨g, false, AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
    exact ((toGalPlus E g).restrictNormal_commutes H x).symm
  · have hcg : conjPlus E * t ∈ (toGalPlus E).range :=
      (Subgroup.mul_mem_iff_of_index_two index_range_toGalPlus).mpr
        (iff_of_false (notMem_range_toGalPlus isComplexConj_conjPlus) ht)
    obtain ⟨g, hg⟩ := hcg
    refine ⟨g, true, AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
    change New.cmConj (g x.val) = _
    have hgx : g x.val = New.cmConj (t x.val) := DFunLike.congr_fun hg x.val
    rw [hgx, New.cmConj_cmConj]
    exact (t.restrictNormal_commutes H x).symm

/-- Realized signed labels inside the native character index group. -/
def layerLabelSubgroup : Subgroup labels where
  carrier := {r | ∃ (g : Γ) (ε : Bool), layerClass ℓ E b g ε = r}
  one_mem' := ⟨1, false, layerClass_one⟩
  mul_mem' := by
    rintro _ _ ⟨g, ε, rfl⟩ ⟨t, δ, rfl⟩
    exact ⟨g * t, xor ε δ, layerClass_mul g t ε δ⟩
  inv_mem' := by
    rintro _ ⟨g, ε, rfl⟩
    refine ⟨g⁻¹, ε, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← layerClass_mul, inv_mul_cancel, Bool.xor_self, layerClass_one]

private def labelRepresentative (r : layerLabelSubgroup (ℓ := ℓ) (E := E) b) : Γ × Bool :=
  ⟨r.property.choose, r.property.choose_spec.choose⟩

omit [NumberField E] [IsCMField E] in
private theorem labelRepresentative_spec (r : layerLabelSubgroup (ℓ := ℓ) (E := E) b) :
    layerClass ℓ E b (labelRepresentative b r).1 (labelRepresentative b r).2 = r.val :=
  r.property.choose_spec.choose_spec

private def labelActionHom : layerLabelSubgroup (ℓ := ℓ) (E := E) b →* G where
  toFun r := layerAction b (labelRepresentative b r).1 (labelRepresentative b r).2
  map_one' := by
    change layerAction b _ _ = layerAction b (1 : Γ) false
    apply (layerAction_eq_iff_class b).2
    rw [labelRepresentative_spec, layerClass_one]
    rfl
  map_mul' r s := by
    rw [← layerAction_mul]
    apply (layerAction_eq_iff_class b).2
    rw [layerClass_mul, labelRepresentative_spec, labelRepresentative_spec, labelRepresentative_spec]
    rfl

/-- The full layer Galois group, as the subgroup of realized class labels. -/
def layerLabelEquiv : G ≃* layerLabelSubgroup (ℓ := ℓ) (E := E) b := by
  refine (MulEquiv.ofBijective (labelActionHom b) ⟨?_, ?_⟩).symm
  · intro r s h
    exact Subtype.ext <| (labelRepresentative_spec b r).symm.trans
      (((layerAction_eq_iff_class b).1 h).trans (labelRepresentative_spec b s))
  · intro s
    obtain ⟨g, ε, rfl⟩ := exists_layerAction b s
    let r : layerLabelSubgroup (ℓ := ℓ) (E := E) b := ⟨_, g, ε, rfl⟩
    exact ⟨r, (layerAction_eq_iff_class b).2 (labelRepresentative_spec b r)⟩

/-- The equivalence sends each actual twist to its prescribed label. -/
theorem layerLabelEquiv_apply (g : Γ) (ε : Bool) :
    (layerLabelEquiv (ℓ := ℓ) b (layerAction b g ε)).val = layerClass ℓ E b g ε := by
  let e := layerLabelEquiv (ℓ := ℓ) (E := E) b
  let r : layerLabelSubgroup (ℓ := ℓ) (E := E) b := ⟨_, g, ε, rfl⟩
  suffices he : e (layerAction b g ε) = r from congrArg Subtype.val he
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact ((layerAction_eq_iff_class b).2 (labelRepresentative_spec b r)).symm

/-- The real-base layer is abelian Galois for every prime and depth. -/
theorem isAbelianGalois_layer_over_real : IsAbelianGalois F H := by
  let := isGalois_layer_over_real (ℓ := ℓ) (E := E) b
  exact { is_comm.comm := fun x y ↦ (layerLabelEquiv (ℓ := ℓ) b).injective (by simp [mul_comm]) }

/-- Every odd ℓ-primary subgroup is cyclic. Its sign is trivial, so projection
to the cyclic units modulo ℓ^b is faithful. -/
theorem isCyclic_layer_pSubgroup (hℓ : ℓ ≠ 2) (P : Subgroup G) (hP : IsPGroup ℓ P) : IsCyclic P := by
  let e := layerLabelEquiv (ℓ := ℓ) (E := E) b
  let f := (layerLabelSubgroup (ℓ := ℓ) (E := E) b).subtype.comp (e.toMonoidHom.comp P.subtype)
  let s := (MonoidHom.snd (ZMod (ℓ ^ b))ˣ ℤˣ).comp f
  have hs (x : P) : s x = 1 := by
    obtain ⟨k, hk⟩ := hP.exists_pow_pow_eq_one x
    have hx : s x ^ (ℓ ^ k) = 1 := by rw [← map_pow, hk, map_one]
    rcases Int.units_eq_one_or (s x) with h | h
    · exact h
    · rw [h] at hx
      have hneg : (-1 : ℤ) ^ (ℓ ^ k) = 1 := congrArg Units.val hx
      rw [((Fact.out : ℓ.Prime).odd_of_ne_two hℓ).pow.neg_one_pow] at hneg
      norm_num at hneg
  let := ZMod.isCyclic_units_of_prime_pow ℓ Fact.out hℓ b
  apply isCyclic_of_injective ((MonoidHom.fst (ZMod (ℓ ^ b))ˣ ℤˣ).comp f)
  intro x y hxy
  apply Subtype.ext
  apply e.injective
  exact Subtype.ext (Prod.ext hxy ((hs x).trans (hs y).symm))

/-- The Sylow subgroup used for the odd-prime Tate calculation is cyclic. -/
theorem isCyclic_layer_sylow (hℓ : ℓ ≠ 2) (P : Sylow ℓ G) : IsCyclic P :=
  isCyclic_layer_pSubgroup b hℓ P.toSubgroup P.isPGroup

end Layer

section Dyadic

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "Γ" => Gal(New.Ω / E)

open scoped MonoidAlgebra Classical

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local instance (b : ℕ) : Algebra F (layerField 2 E b) := layerBaseAlgebra b
local notation "H₂" => layerField 2 E b
local notation "G₂" => H₂ ≃ₐ[F] H₂
local notation "labels₂" => (ZMod (2 ^ b))ˣ × ℤˣ

/-- The precise integral group-ring word in the dyadic caller, indexed by the
actual automorphisms. Each occurs once, with its inverse-label coefficient. -/
theorem inverseClassTheta_eq_sum_galois (θ : labels₂ → ℤ) :
    inverseClassTheta (E := E) b θ =
      ∑ s : G₂, θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.of ℤ G₂ s := by
  let L := layerLabelSubgroup (ℓ := 2) (E := E) b
  let e := layerLabelEquiv (ℓ := 2) (E := E) b
  let lift (r : labels₂) : Γ × Bool :=
    if hr : r⁻¹ ∈ L then labelRepresentative b ⟨r⁻¹, hr⟩ else (1, false)
  have hl (r : labels₂) (hr : r⁻¹ ∈ L) : layerClass 2 E b (lift r).1 (lift r).2 = r⁻¹ := by
    simp only [lift, dite_eq_left hr]
    exact labelRepresentative_spec b ⟨r⁻¹, hr⟩
  rw [inverseClassTheta_eq_sum_of_lifts b θ (fun r ↦ (lift r).1) (fun r ↦ (lift r).2) hl]
  symm
  apply Finset.sum_bij (fun s _ ↦ (e s).val⁻¹)
  · intro s _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change ((e s).val⁻¹)⁻¹ ∈ L
      rw [inv_inv]
      exact (e s).property⟩
  · intro s _ t _ h
    exact e.injective (Subtype.ext (inv_injective h))
  · intro r hr
    have hmem : r⁻¹ ∈ L := (Finset.mem_filter.mp hr).2
    let x : L := ⟨r⁻¹, hmem⟩
    exact ⟨e.symm x, Finset.mem_univ _, by rw [e.apply_symm_apply]; exact inv_inv r⟩
  · intro s _
    have hmem : ((e s).val⁻¹)⁻¹ ∈ L := by rw [inv_inv]; exact (e s).property
    have hs : s = layerAction b (lift (e s).val⁻¹).1 (lift (e s).val⁻¹).2 := by
      apply e.injective
      apply Subtype.ext
      change (e s).val = (layerLabelEquiv (ℓ := 2) b _).val
      rw [layerLabelEquiv_apply, hl _ hmem, inv_inv]
    exact congrArg (fun t ↦ θ (e s).val⁻¹ • MonoidAlgebra.of ℤ G₂ t) hs

end Dyadic

end New.OddPart.RitterWeiss.Tate
