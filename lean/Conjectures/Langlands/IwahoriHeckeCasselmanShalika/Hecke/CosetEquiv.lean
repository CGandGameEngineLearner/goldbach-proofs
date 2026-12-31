
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Orbit
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Extension by zero and descent along the two quotient maps. -/


noncomputable section
namespace LFInfra.Hecke

open scoped Pointwise Classical

variable {G : Type*} [Group G] {Δ : Submonoid G} {H J K L : Subgroup G}
variable {R : Type*} [CommSemiring R]

def kernels (R : Type*) [CommSemiring R] (H J : Subgroup G) :
    Submodule R (G ⧸ J →₀ R) :=
  { carrier := { f | ∀ h ∈ H, ∀ q, f (h • q) = f q },
    zero_mem' := fun _ _ _ => rfl, add_mem' := fun {f g} hf hg h hh q => by
      simp only [Finsupp.add_apply, hf h hh, hg h hh],
    smul_mem' := fun r f hf h hh q => by
      simp only [Finsupp.smul_apply, hf h hh] }

abbrev Kernel (R : Type*) [CommSemiring R] (H J : Subgroup G) :=
  ↥(kernels R H J)

theorem invariant (f : Kernel R H J) {h : G} (hh : h ∈ H) (q : G ⧸ J) :
    f.val (h • q) = f.val q := f.property h hh q

/-- The condition is imposed on all representatives, including outside Δ. -/
def Supported (Δ : Submonoid G) (f : Kernel R H J) : Prop :=
  ∀ x : G, x ∉ Δ → f.val (QuotientGroup.mk x) = 0

def supportedKernels (R : Type*) [CommSemiring R] (Δ : Submonoid G) (H J : Subgroup G) :
    Submodule R (Kernel R H J) :=
  { carrier := { f | Supported Δ f },
    zero_mem' := fun _ _ => rfl, add_mem' := fun {f g} hf hg x hx => by
      change f.val _ + g.val _ = 0
      rw [hf x hx, hg x hx, add_zero],
    smul_mem' := fun r f hf x hx => by
      change r • f.val _ = 0
      rw [hf x hx, smul_zero] }

/-- Use with `attr [local instance] LFInfra.Hecke.coeffModule`. -/
scoped instance coeffModule (Δ : Submonoid G) (H J : Subgroup G) (R : Type*) [CommSemiring R] :
    Module R (HeckeCosetModule Δ H J R) :=
  inferInstanceAs (Module R (HeckeCoset Δ H J →₀ R))

open scoped Hecke

def ofLinear : (HeckeCoset Δ H J →₀ R) ≃ₗ[R] HeckeCosetModule Δ H J R where
  toEquiv := HeckeCosetModule.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def basisElt (R : Type*) [CommSemiring R] (H J : Subgroup G) (x : Δ) :
    HeckeCosetModule Δ H J R :=
  HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk H J x) 1)

def descend (Δ : Submonoid G) : Kernel R H J →ₗ[R] HeckeCosetModule Δ H J R where
  toFun f := HeckeCosetModule.of (Finsupp.ofSupportFinite
    (fun D => f.val (QuotientGroup.mk (rep D).val))
    ((Set.Finite.preimage rep_injective.injOn f.val.support.finite_toSet).subset
      (fun _ h => Finsupp.mem_support_iff.mpr h)))
  map_add' _ _ := HeckeCosetModule.ext fun _ => rfl
  map_smul' _ _ := HeckeCosetModule.ext fun _ => rfl

theorem descend_apply (f : Kernel R H J) (x : Δ) :
    descend Δ f (HeckeCoset.mk H J x) = f.val (QuotientGroup.mk x.val) := by
  let D := HeckeCoset.mk H J x
  change f.val (QuotientGroup.mk (rep D).val) = _
  obtain ⟨a, ha, b, hb, e⟩ := mem_pieces.mp (mk_eq_iff.mp (mk_rep D))
  exact (invariant f ha (QuotientGroup.mk (rep D).val)).symm.trans
    (congrArg f.val ((QuotientGroup.mk_mul_of_mem _ hb).symm.trans
      (congrArg QuotientGroup.mk e.symm)))

section Expand

variable [IsHeckeTriple Δ H J]

def value (f : HeckeCosetModule Δ H J R) (q : G ⧸ J) : R :=
  if h : q.out ∈ Δ then f (HeckeCoset.mk H J ⟨q.out, h⟩) else 0

theorem value_mk (f : HeckeCosetModule Δ H J R) (x : G) :
    value f (QuotientGroup.mk x) =
      if h : x ∈ Δ then f (HeckeCoset.mk H J ⟨x, h⟩) else 0 := by
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J x
  have hj' : j.val ∈ Δ := IsHeckeTriple.mem_of_mem_right H j.property
  unfold value
  by_cases hx : x ∈ Δ
  · rw [dite_eq_left hx, dite_eq_left (hj.symm ▸ Δ.mul_mem hx hj' : (QuotientGroup.mk x : G ⧸ J).out ∈ Δ)]
    exact congrArg (fun D => f D) (mk_eq_of_coset_eq (QuotientGroup.out_eq' _))
  · rw [dite_eq_right hx, dite_eq_right]
    intro h
    rw [hj] at h
    have ht := Δ.mul_mem h (IsHeckeTriple.mem_of_mem_right H (J.inv_mem j.property))
    rw [mul_inv_cancel_right] at ht
    exact hx ht

theorem value_finite (f : HeckeCosetModule Δ H J R) : (Function.support (value f)).Finite := by
  let s := (HeckeCosetModule.of.symm f).support
  refine (s.finite_toSet.biUnion (fun D _ => pieces_finite H J (rep D))).subset ?_
  intro q hq
  change value f q ≠ 0 at hq
  unfold value at hq
  split at hq
  · rename_i h
    let D := HeckeCoset.mk H J (Δ := Δ) ⟨q.out, h⟩
    refine Set.mem_biUnion (x := D) (Finsupp.mem_support_iff.mpr hq) ?_
    have hq' := mk_eq_iff.mp (mk_rep D)
    change QuotientGroup.mk q.out ∈ pieces H J (rep D).val at hq'
    rwa [QuotientGroup.out_eq'] at hq'
  · exact (hq rfl).elim

theorem value_inv (f : HeckeCosetModule Δ H J R) (a : G) (ha : a ∈ H) (q : G ⧸ J) :
    value f (a • q) = value f q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change value f (QuotientGroup.mk (a * x)) = _
  rw [value_mk, value_mk]
  by_cases hx : x ∈ Δ
  · rw [dite_eq_left hx, dite_eq_left (Δ.mul_mem (IsHeckeTriple.mem_of_mem_left J ha) hx)]
    exact congrArg (fun D => f D)
      (mk_eq_iff.mpr (mem_pieces.mpr ⟨a, ha, 1, J.one_mem, (mul_one _).symm⟩)).symm
  · rw [dite_eq_right hx, dite_eq_right]
    intro h
    have ht := Δ.mul_mem (IsHeckeTriple.mem_of_mem_left J (H.inv_mem ha)) h
    rw [inv_mul_cancel_left] at ht
    exact hx ht

def expand : HeckeCosetModule Δ H J R →ₗ[R] Kernel R H J where
  toFun f := ⟨Finsupp.ofSupportFinite (value f) (value_finite f), value_inv f⟩
  map_add' f g := by
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    change value (f + g) q = value f q + value g q
    unfold value
    split
    · rfl
    · exact (add_zero _).symm
  map_smul' r f := by
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    change value (r • f) q = r • value f q
    unfold value
    split
    · rfl
    · exact (smul_zero _).symm

theorem expand_apply (f : HeckeCosetModule Δ H J R) (x : Δ) :
    (expand f).val (QuotientGroup.mk x.val) = f (HeckeCoset.mk H J x) :=
  (value_mk f x.val).trans (dite_eq_left x.property)

theorem expand_supported (f : HeckeCosetModule Δ H J R) : Supported Δ (expand f) :=
  fun x hx => (value_mk f x).trans (dite_eq_right hx)

theorem descend_expand (f : HeckeCosetModule Δ H J R) : descend Δ (expand f) = f := by
  apply HeckeCosetModule.ext
  intro D
  rw [← mk_rep D, descend_apply, expand_apply]

theorem expand_injective : Function.Injective (expand (Δ := Δ) (H := H) (J := J) (R := R)) :=
  Function.LeftInverse.injective descend_expand

theorem expand_descend (f : Kernel R H J) (hf : Supported Δ f) : expand (descend Δ f) = f := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  by_cases h : x ∈ Δ
  · exact (expand_apply _ (⟨x, h⟩ : Δ)).trans (descend_apply f _)
  · exact (expand_supported _ _ h).trans (hf _ h).symm

def supportedEquiv : HeckeCosetModule Δ H J R ≃ₗ[R] supportedKernels R Δ H J where
  toLinearMap := expand.codRestrict _ expand_supported
  invFun f := descend Δ f.val
  left_inv := descend_expand
  right_inv f := Subtype.ext (expand_descend f.val f.property)

end Expand

def cosetEquiv [IsHeckeTriple (⊤ : Submonoid G) H J] :
    HeckeCosetModule ⊤ H J R ≃ₗ[R] Kernel R H J where
  toLinearMap := expand
  invFun := descend ⊤
  left_inv := descend_expand
  right_inv f := expand_descend f (fun _ hx => (hx trivial).elim)

end LFInfra.Hecke
