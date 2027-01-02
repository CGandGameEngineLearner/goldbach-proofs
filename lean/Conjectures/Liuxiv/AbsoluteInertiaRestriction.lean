import Conjectures.Liuxiv.ValuationExtensionCenters
import Mathlib.RingTheory.Invariant.Basic

noncomputable section
namespace Liuxiv.AbsoluteInertiaRestriction
open Liuxiv.AbsoluteInertia Liuxiv.ValuationExtensionCenters
open Liuxiv.FunctionFieldWeilProjection
open scoped Pointwise

variable {k F : Type} [Field k] [Field F] [Algebra k F]
    (v : GlobalFunctionFieldPlace k F) (A : Above v)
    (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E] [Normal F E]

abbrev res : Absolute F →* (E ≃ₐ[F] E) :=
  AlgEquiv.restrictNormalHom E

def fixesResidues (g : E ≃ₐ[F] E) : Prop :=
  ∀ x : E, x.val ∈ A.val → (g x).val - x.val ∈ A.val.nonunits

def preservesRing (g : E ≃ₐ[F] E) : Prop :=
  ∀ x : E, (g x).val ∈ A.val ↔ x.val ∈ A.val

open IsLocalRing

section Local
omit [FiniteDimensional F E] [Normal F E]

private theorem cancel_den {x s t : SeparableClosure F} (hs : s ∈ A.val)
    (ht : t ∉ A.val.nonunits) (he : x * t = s) : x ∈ A.val := by
  rw [A.val.mem_nonunits_iff_or, not_or, not_not] at ht
  have h := A.val.mul_mem _ _ hs ht.2
  rwa [← he, mul_inv_cancel_right₀ ht.1] at h

private theorem diff_mem {x y : A.val} :
    x.val - y.val ∈ A.val.nonunits ↔ residue A.val x = residue A.val y := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact A.val.coe_mem_nonunits_iff (a := x-y)

private theorem pass_residue (x x' s s' t t' : SeparableClosure F)
    (hx : x ∈ A.val) (hs : s ∈ A.val) (hs' : s' ∈ A.val) (ht : t ∈ A.val) (ht' : t' ∈ A.val)
    (hne : t ∉ A.val.nonunits) (h : x * t = s) (h' : x' * t' = s')
    (h₁ : s' - s ∈ A.val.nonunits) (h₂ : t' - t ∈ A.val.nonunits) :
    x' - x ∈ A.val.nonunits := by
  have et := (diff_mem v A (x := ⟨t',ht'⟩) (y := ⟨t,ht⟩)).mp h₂
  have es := (diff_mem v A (x := ⟨s',hs'⟩) (y := ⟨s,hs⟩)).mp h₁
  have hn : residue A.val ⟨t,ht⟩ ≠ 0 := fun he => hne
    ((A.val.coe_mem_nonunits_iff (a := ⟨t,ht⟩)).mpr ((residue_eq_zero_iff _).mp he))
  have hn' : t' ∉ A.val.nonunits := fun he => hn (et.symm.trans
    ((residue_eq_zero_iff _).mpr ((A.val.coe_mem_nonunits_iff (a := ⟨t',ht'⟩)).mp he)))
  have hx' := cancel_den v A hs' hn' h'
  apply (diff_mem v A (x := ⟨x',hx'⟩) (y := ⟨x,hx⟩)).mpr
  apply mul_right_cancel₀ hn
  have e₁ : (⟨x,hx⟩ : A.val) * ⟨t,ht⟩ = ⟨s,hs⟩ := Subtype.ext h
  have e₂ : (⟨x',hx'⟩ : A.val) * ⟨t',ht'⟩ = ⟨s',hs'⟩ := Subtype.ext h'
  rw [← e₁, ← e₂, map_mul, map_mul, et] at es
  exact es

private theorem smul_ring (W : Above v) (σ : Absolute F) :
    σ • A.val = W.val ↔ ∀ x, σ x ∈ W.val ↔ x ∈ A.val := by
  constructor
  · intro he x
    rw [← he]
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := σ.surjective x
    exact ValuationSubring.smul_mem_pointwise_smul_iff.trans (h x).symm

private theorem moved (σ : Absolute F) : ∀ x : F,
    algebraMap F (SeparableClosure F) x ∈ σ • A.val ↔ x ∈ v.valSubring := by
  intro x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
    AlgEquiv.commutes, A.property]

private theorem common_stable (σ : Absolute F) {x : SeparableClosure F} (hx : x ∈ common v) :
    σ x ∈ common v := by
  apply (mem_common v _).mpr
  intro B
  exact ValuationSubring.mem_inv_pointwise_smul_iff.mp
    ((mem_common v _).mp hx ⟨σ⁻¹ • B.val, moved v B σ⁻¹⟩)

private theorem abs_inertia (σ : Absolute F) (hd : σ • A.val = A.val) :
    σ ∈ inertia A.val ↔ ∀ x ∈ A.val, σ x - x ∈ A.val.nonunits := by
  let g : A.val.decompositionSubgroup F := ⟨σ,hd⟩
  have he : σ ∈ inertia A.val ↔ g ∈ A.val.inertiaSubgroup F := by
    constructor
    · rintro ⟨s,hs,he⟩
      exact (show s = g from Subtype.ext he) ▸ hs
    · exact fun h => ⟨g,h,rfl⟩
  rw [he, ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  constructor
  · intro h x hx
    let y : A.val := ⟨x,hx⟩
    apply (diff_mem v A (x := g • y) (y := y)).mpr
    rw [ResidueField.residue_smul]
    exact DFunLike.congr_fun h _
  · intro h
    apply RingEquiv.ext
    intro y
    obtain ⟨z,rfl⟩ := residue_surjective y
    change g • residue A.val z = residue A.val z
    rw [← ResidueField.residue_smul]
    exact (diff_mem v A (x := g • z) (y := z)).mp (h z.val z.property)

private theorem ideal_move {S G : Type} [CommRing S] [Group G] [MulSemiringAction G S]
    (P Q : Ideal S) (g : G) : g • P = Q ↔ ∀ x, g • x ∈ Q ↔ x ∈ P := by
  constructor
  · intro h x
    rw [← h, Ideal.smul_mem_pointwise_smul_iff]
  · intro h
    ext x
    obtain ⟨y,rfl⟩ := (MulAction.surjective g) x
    exact Ideal.smul_mem_pointwise_smul_iff.trans (h y).symm

private def ringAt : Subring (SeparableClosure F) := common v ⊓ E.toSubring

private def primeAt : Ideal (ringAt v E) :=
  (center v A).comap (Subring.inclusion inf_le_left)

private theorem prime_mem (x : ringAt v E) :
    x ∈ primeAt v A E ↔ x.val ∈ A.val.nonunits := mem_center v A ⟨x.val,x.property.1⟩

private theorem prime_isPrime : (primeAt v A E).IsPrime := by
  have := center_isMaximal v A
  exact Ideal.comap_isPrime _ _

private theorem fraction (x : E) (hx : x.val ∈ A.val) :
    ∃ s t : ringAt v E, t ∉ primeAt v A E ∧ x.val * t.val = s.val := by
  obtain ⟨T,c,i,hi,he,hc,hs,hz⟩ := normalized_relation v x.val
  let y := denominator x.val T c i
  have hy : y ∈ common v := (mem_common v _).mpr fun B =>
    (denominator_integral v x.val T c i B hc hz).1
  have hy' : x.val * y ∈ common v := (mem_common v _).mpr fun B =>
    (denominator_integral v x.val T c i B hc hz).2
  have hyE : y ∈ E := by
    apply E.toSubring.sum_mem
    intro j _
    exact E.mul_mem (E.algebraMap_mem _) (E.toSubring.pow_mem x.property (j-i))
  let t : ringAt v E := ⟨y,hy,hyE⟩
  refine ⟨⟨_,hy',E.mul_mem x.property hyE⟩,t,?_,rfl⟩
  have hsub : t - 1 ∈ primeAt v A E := (prime_mem v A E _).mpr
    (denominator_reduces v x.val T c i A hx hi he hs)
  intro ht
  have h1 := (primeAt v A E).sub_mem ht hsub
  rw [sub_sub_cancel] at h1
  exact (prime_isPrime v A E).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem compare_centers (B : Above v) (σ : Absolute F)
    (hst : ∀ x ∈ E, σ x ∈ E) (hback : ∀ x ∈ E, σ⁻¹ x ∈ E)
    (he : ∀ x : ringAt v E, σ x.val ∈ B.val.nonunits ↔ x.val ∈ A.val.nonunits) :
    ∀ x : E, σ x.val ∈ B.val ↔ x.val ∈ A.val := by
  intro x
  constructor
  · intro hx
    obtain ⟨s,t,ht,eq⟩ := fraction v B E ⟨_,hst _ x.property⟩ hx
    let t' : ringAt v E := ⟨_, common_stable v σ⁻¹ t.property.1, hback _ t.property.2⟩
    have ht' : t'.val ∉ A.val.nonunits := by
      rw [← he]
      change σ (σ⁻¹ t.val) ∉ _
      rw [show σ (σ⁻¹ t.val) = t.val from σ.apply_symm_apply _]
      exact fun h => ht ((prime_mem v B E t).mpr h)
    apply cancel_den v A ((mem_common v _).mp (common_stable v σ⁻¹ s.property.1) A) ht'
    apply σ.injective
    rw [map_mul, show σ t'.val = t.val from σ.apply_symm_apply _,
      show σ (σ⁻¹ s.val) = s.val from σ.apply_symm_apply _]
    exact eq
  · intro hx
    obtain ⟨s,t,ht,eq⟩ := fraction v A E x hx
    apply cancel_den v B ((mem_common v _).mp (common_stable v σ s.property.1) B)
      (mt (he t).mp (mt (prime_mem v A E t).mpr ht))
    rw [← map_mul,eq]

end Local

section Tower

omit [FiniteDimensional F E] in
private theorem onto : Function.Surjective (res E) :=
  AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)

omit [FiniteDimensional F E] in
private theorem stable_field (σ : Absolute F) (x : SeparableClosure F) (hx : x ∈ E) :
    σ x ∈ E := by
  rw [← show (res E σ ⟨x,hx⟩).val = σ x from AlgEquiv.restrictNormalHom_apply E σ _]
  exact (res E σ _).property

private abbrev actRing : MulSemiringAction (E ≃ₐ[F] E) (ringAt v E) where
  smul g x := ⟨(g ⟨x.val,x.property.2⟩).val, by
    obtain ⟨σ,rfl⟩ := onto E g
    rw [res, AlgEquiv.restrictNormalHom_apply]
    exact common_stable v σ x.property.1, (g _).property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := Subtype.ext (congrArg (fun y : E => y.val) (map_zero g))
  smul_add g x y := Subtype.ext (congrArg (fun y : E => y.val) (map_add g
    (⟨x.val,x.property.2⟩ : E) ⟨y.val,y.property.2⟩))
  smul_one g := Subtype.ext (congrArg (fun y : E => y.val) (map_one g))
  smul_mul g x y := Subtype.ext (congrArg (fun y : E => y.val) (map_mul g
    (⟨x.val,x.property.2⟩ : E) ⟨y.val,y.property.2⟩))

local instance localAction (v : GlobalFunctionFieldPlace k F) (E : IntermediateField F (SeparableClosure F)) [Normal F E] : MulSemiringAction (E ≃ₐ[F] E) (ringAt v E) := actRing v E

omit [FiniteDimensional F E] in
private theorem act_val (σ : Absolute F) (x : ringAt v E) :
    (res E σ • x : ringAt v E).val = σ x.val := AlgEquiv.restrictNormalHom_apply E σ _

omit [FiniteDimensional F E] in
private theorem sub_res (B : Above v) (σ : Absolute F) :
    res E σ • primeAt v A E = primeAt v B E ↔
    ∀ x : E, σ x.val ∈ B.val ↔ x.val ∈ A.val := by
  rw [ideal_move]
  simp only [prime_mem, act_val]
  constructor
  · exact compare_centers v A E B σ (stable_field E σ) (stable_field E σ⁻¹)
  · intro h x
    rw [B.val.mem_nonunits_iff_or, A.val.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀]
    exact or_congr Iff.rfl (not_congr (h (⟨x.val,x.property.2⟩ : E)⁻¹))

omit [FiniteDimensional F E] in
private theorem sub_inertia (σ : Absolute F) :
    res E σ ∈ (primeAt v A E).inertia (E ≃ₐ[F] E) ↔
    ∀ x : E, x.val ∈ common v → σ x.val - x.val ∈ A.val.nonunits := by
  rw [Ideal.mem_inertia]
  constructor
  · intro h x hx
    have he := (prime_mem v A E _).mp (h ⟨_,hx,x.property⟩)
    change (res E σ • (⟨x.val,hx,x.property⟩ : ringAt v E) : ringAt v E).val - x.val ∈ _ at he
    rwa [act_val] at he
  · intro h x
    apply (prime_mem v A E _).mpr
    change (res E σ • x : ringAt v E).val - x.val ∈ _
    rw [act_val]
    exact h ⟨_,x.property.2⟩ x.property.1

variable (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L] [Normal F L]
    (hEL : E ≤ L)

omit [FiniteDimensional F E] in
include hEL in
private theorem finite_step :
    (∀ (σ : Absolute F) (B : Above v),
      (∀ x : E, σ x.val ∈ B.val ↔ x.val ∈ A.val) →
      ∃ τ : Absolute F, res E τ = res E σ ∧ ∀ x : L, τ x.val ∈ B.val ↔ x.val ∈ A.val) ∧
    (∀ σ : Absolute F, (∀ x : E, x.val ∈ common v → σ x.val - x.val ∈ A.val.nonunits) →
      ∃ τ : Absolute F, res E τ = res E σ ∧ ∀ x : L, x.val ∈ common v →
        τ x.val - x.val ∈ A.val.nonunits) := by
  let j : ringAt v E →+* ringAt v L := Subring.inclusion (inf_le_inf_left _ hEL)
  let _ := j.toAlgebra
  have hk : (res L).ker ≤ (res E).ker := by
    rw [res,res,IntermediateField.restrictNormalHom_ker,IntermediateField.restrictNormalHom_ker]
    exact IntermediateField.fixingSubgroup_le hEL
  let e := MonoidHom.liftOfSurjective (G₃ := E ≃ₐ[F] E) (res L) (onto L)
  let q := e ⟨res E,hk⟩
  have hq (σ : Absolute F) : q (res L σ) = res E σ :=
    DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply ⟨res E,hk⟩) :
      q.comp (res L) = res E) σ
  have sur : Function.Surjective q := by
    intro g
    obtain ⟨σ,rfl⟩ := onto E g
    exact ⟨_,hq σ⟩
  have compat (g : L ≃ₐ[F] L) (x : ringAt v E) :
      algebraMap (ringAt v E) (ringAt v L) (q g • x) = g • algebraMap (ringAt v E) (ringAt v L) x := by
    obtain ⟨σ,rfl⟩ := onto L g
    rw [hq]
    apply Subtype.ext
    change (res E σ • x : ringAt v E).val = (res L σ • j x : ringAt v L).val
    rw [act_val,act_val]; rfl
  have : Algebra.IsInvariant (ringAt v E) (ringAt v L) q.ker := by
    constructor
    intro x hx
    have hm : x.val ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have he : res E σ = 1 := by
        rw [← MonoidHom.mem_ker,res,IntermediateField.restrictNormalHom_ker]; exact hσ
      let g : q.ker := ⟨res L σ,(hq σ).trans he⟩
      exact (act_val v L σ x).symm.trans (congrArg Subtype.val (hx g))
    exact ⟨⟨x.val,x.property.1,hm⟩,rfl⟩
  have : SMulCommClass q.ker (ringAt v E) (ringAt v L) := by
    constructor
    intro g x y
    change g.val • (x • y) = x • (g.val • y)
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', ← compat, show q g.val = 1 from g.property, one_smul]
  have := prime_isPrime v A L
  have hover (B : Above v) : (primeAt v B L).LiesOver (primeAt v B E) := by
    constructor
    ext x
    rw [Ideal.mem_under,prime_mem,prime_mem]; rfl
  constructor
  · intro σ B h
    have he := (sub_res v A E B σ).mpr h
    have hh : ((res L σ) • primeAt v A L).under (ringAt v E) = (primeAt v B L).under (ringAt v E) := by
      rw [← (hover B).over, ← he]
      ext x
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← compat, map_inv, hq]
      exact Iff.rfl
    have := prime_isPrime v B L
    obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (ringAt v E) (ringAt v L)
      q.ker _ _ hh
    obtain ⟨τ,hτ⟩ := onto L (g.val * res L σ)
    refine ⟨τ, ?_, (sub_res v A L B τ).mp ?_⟩
    · rw [← hq, hτ, map_mul, show q g.val = 1 from g.property, one_mul, hq]
    · rw [hτ, mul_smul]; exact hg.symm
  · intro σ h
    have := hover A
    have he := (sub_inertia v A E σ).mpr h
    rw [← Ideal.map_inertia_of_surjective q q.ker (primeAt v A E) (primeAt v A L)
      sur le_rfl compat] at he
    obtain ⟨g,hg,hqg⟩ := he
    obtain ⟨τ,rfl⟩ := onto L g
    exact ⟨τ,(hq τ).symm.trans hqg,(sub_inertia v A L τ).mp hg⟩

end Tower

section Compact

private theorem simultaneous (σ : Absolute F) (C : Absolute F → SeparableClosure F → Prop)
    (depends : ∀ g g' x, g x = g' x → C g x → C g' x)
    (step : ∀ (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L] [Normal F L],
      E ≤ L → ∃ τ, res E τ = res E σ ∧ ∀ x : L, C τ x.val) :
    ∃ τ, res E τ = res E σ ∧ ∀ x, C τ x := by
  classical
  let U := {τ : Absolute F | res E τ = res E σ}
  have hu : IsCompact U := (isClosed_singleton.preimage
    (InfiniteGalois.restrictNormalHom_continuous E) : IsClosed U).isCompact
  let T := fun x => {τ : Absolute F | C τ x}
  have hclosed (x) : IsClosed (T x) := by
    let L := (FiniteGaloisIntermediateField.adjoin F {x}).toIntermediateField
    have hx : x ∈ L := FiniteGaloisIntermediateField.subset_adjoin F {x} (Set.mem_singleton x)
    have he : T x = res L ⁻¹' (res L '' T x) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro τ ⟨g,hg,he⟩
      apply depends g τ x _ hg
      have hh := congrArg (fun a : L ≃ₐ[F] L => (a ⟨x,hx⟩).val) he
      simpa only [res, AlgEquiv.restrictNormalHom_apply] using hh
    rw [he]
    exact (Set.toFinite _).isClosed.preimage (InfiniteGalois.restrictNormalHom_continuous L)
  obtain ⟨τ,hτ,ht⟩ := hu.inter_iInter_nonempty T hclosed (by
    intro s
    have : IsGalois F E := ⟨⟩
    let D := FiniteGaloisIntermediateField.adjoin F (s : Set (SeparableClosure F))
    let L := E ⊔ D.toIntermediateField
    have : IsGalois F L := inferInstanceAs (IsGalois F ↥(E ⊔ D.toIntermediateField))
    obtain ⟨τ,hτ,ht⟩ := step L le_sup_left
    refine ⟨τ,hτ,Set.mem_iInter₂.mpr fun x hx => ?_⟩
    have hx' : x ∈ D.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin F _ hx
    exact ht ⟨x,(show D.toIntermediateField ≤ L from le_sup_right) hx'⟩)
  exact ⟨τ,hτ,Set.mem_iInter.mp ht⟩

private theorem lift_ring (B : Above v) (σ : Absolute F)
    (he : ∀ x : E, σ x.val ∈ B.val ↔ x.val ∈ A.val) :
    ∃ τ : Absolute F, res E τ = res E σ ∧ τ • A.val = B.val := by
  obtain ⟨τ,hτ,ht⟩ := simultaneous E σ (fun g x => g x ∈ B.val ↔ x ∈ A.val)
    (fun g g' x h h' => h ▸ h') (fun L _ _ h => (finite_step v A E L h).1 σ B he)
  exact ⟨τ,hτ,(smul_ring v A B τ).mpr ht⟩

private theorem lift_inertia (σ : Absolute F)
    (he : ∀ x : E, x.val ∈ common v → σ x.val - x.val ∈ A.val.nonunits) :
    ∃ τ : Absolute F, res E τ = res E σ ∧ τ ∈ inertia A.val := by
  obtain ⟨τ,hτ,ht⟩ := simultaneous E σ
    (fun g x => x ∈ common v → g x - x ∈ A.val.nonunits)
    (fun g g' x h h' => h ▸ h') (fun L _ _ h => (finite_step v A E L h).2 σ he)
  have hfix : ∀ x ∈ A.val, τ x - x ∈ A.val.nonunits := by
    intro x hx
    obtain ⟨s,t,heq,hred⟩ := common_fraction v x
    have hn : t.val ∉ A.val.nonunits := by
      rw [← mem_center v A t, center, RingHom.mem_ker, hred A hx]
      exact one_ne_zero
    exact pass_residue v A x (τ x) s.val (τ s.val) t.val (τ t.val) hx
      ((mem_common v _).mp s.property A) ((mem_common v _).mp (common_stable v τ s.property) A)
      ((mem_common v _).mp t.property A) ((mem_common v _).mp (common_stable v τ t.property) A)
      hn heq (by rw [← map_mul,heq]) (ht _ s.property) (ht _ t.property)
  have hd : τ • A.val = A.val := by
    apply (smul_ring v A A τ).mpr
    intro x
    let L := (FiniteGaloisIntermediateField.adjoin F {x}).toIntermediateField
    have hx : x ∈ L := FiniteGaloisIntermediateField.subset_adjoin F {x} (Set.mem_singleton x)
    let _ := actRing v L
    have hI := (sub_inertia v A L τ).mpr (fun y => ht y.val)
    exact (sub_res v A L A τ).mp ((primeAt v A L).inertia_le_stabilizer hI) ⟨x,hx⟩
  exact ⟨τ,hτ,(abs_inertia v A τ hd).mpr hfix⟩

end Compact

theorem restriction (W : Above v) :
    (∀ g : E ≃ₐ[F] E,
      (g ∈ (A.val.decompositionSubgroup F).map (res E) ↔ preservesRing v A E g) ∧
      (g ∈ (inertia A.val).map (res E) ↔ fixesResidues v A E g) ∧
      (fixesResidues v A E g ↔
        ∀ x : E, x.val ∈ common v → (g x).val - x.val ∈ A.val.nonunits)) ∧
    ((∀ x : E, x.val ∈ A.val ↔ x.val ∈ W.val) ↔
      ∃ σ : Absolute F, res E σ = 1 ∧ σ • A.val = W.val) := by
  constructor
  · intro g
    obtain ⟨σ,rfl⟩ := onto E g
    have hin (hg : res E σ ∈ (inertia A.val).map (res E)) : fixesResidues v A E (res E σ) := by
      obtain ⟨τ,hτ,he⟩ := hg
      rw [← he]
      intro x hx
      rw [res, AlgEquiv.restrictNormalHom_apply]
      have hd : τ • A.val = A.val := by
        obtain ⟨s,_,rfl⟩ := hτ
        exact s.property
      exact (abs_inertia v A τ hd).mp hτ _ hx
    have hf (h : fixesResidues v A E (res E σ)) :
        ∀ x : E, x.val ∈ common v → (res E σ x).val - x.val ∈ A.val.nonunits :=
      fun x hx => h x ((mem_common v _).mp hx A)
    have hl (h : ∀ x : E, x.val ∈ common v → (res E σ x).val - x.val ∈ A.val.nonunits) :
        res E σ ∈ (inertia A.val).map (res E) := by
      obtain ⟨τ,he,ht⟩ := lift_inertia v A E σ (fun x hx => by
        simpa only [res,AlgEquiv.restrictNormalHom_apply] using h x hx)
      exact ⟨τ,ht,he⟩
    refine ⟨⟨?_,?_⟩, ⟨hin,fun h => hl (hf h)⟩, ⟨hf,fun h => hin (hl h)⟩⟩
    · rintro ⟨τ,hτ,he⟩
      rw [← he]
      intro x
      rw [res, AlgEquiv.restrictNormalHom_apply]
      exact (smul_ring v A A τ).mp hτ _
    · intro h
      obtain ⟨τ,he,ht⟩ := lift_ring v A E A σ (fun x => by
        simpa only [res,AlgEquiv.restrictNormalHom_apply] using h x)
      exact ⟨τ,ht,he⟩
  · constructor
    · intro h
      obtain ⟨τ,he,ht⟩ := lift_ring v A E W 1 (fun x => (h x).symm)
      exact ⟨τ,he.trans (map_one _),ht⟩
    · rintro ⟨σ,he,ht⟩ x
      have hx := (smul_ring v A W σ).mp ht x.val
      rw [← AlgEquiv.restrictNormalHom_apply E σ x, show AlgEquiv.restrictNormalHom E σ = 1 from he] at hx
      exact hx.symm

theorem integralModel (S : Type) [CommRing S] [MulSemiringAction (E ≃ₐ[F] E) S]
    (f : S →+* E) (inj : Function.Injective f)
    (equiv : ∀ (g : E ≃ₐ[F] E) x, f (g • x) = g (f x))
    (int : ∀ s, (f s).val ∈ A.val)
    (frac : ∀ x : E, x.val ∈ A.val → ∃ s t : S,
      (f t).val ∉ A.val.nonunits ∧ x * f t = f s)
    (P : Ideal S) (centerEq : ∀ s, s ∈ P ↔ (f s).val ∈ A.val.nonunits) :
    P.IsPrime ∧
    (A.val.decompositionSubgroup F).map (res E) =
      MulAction.stabilizer (E ≃ₐ[F] E) P ∧
    (inertia A.val).map (res E) = P.inertia (E ≃ₐ[F] E) ∧
    ∀ (I : Type) [MulAction (E ≃ₐ[F] E) I],
      (∀ σ ∈ inertia A.val, ∀ i : I, res E σ • i = i) ↔
      ∀ g ∈ P.inertia (E ≃ₐ[F] E), ∀ i : I, g • i = i := by
  have _faithful := inj
  let f₀ : S →+* A.val := (E.val.toRingHom.comp f).codRestrict A.val.toSubring int
  have prime : P.IsPrime := by
    have he : P = RingHom.ker ((residue A.val).comp f₀) := by
      ext x
      rw [centerEq, RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff]
      exact A.val.coe_mem_nonunits_iff (a := f₀ x)
    rw [he]
    exact RingHom.ker_isPrime _
  have test := (restriction v A E A).1
  have from_stab (g : E ≃ₐ[F] E) (hg : g ∈ MulAction.stabilizer (E ≃ₐ[F] E) P)
      (x : E) (hx : x.val ∈ A.val) : (g x).val ∈ A.val := by
    obtain ⟨s,t,hn,he⟩ := frac x hx
    have htn : t ∉ P := mt (centerEq t).mp hn
    have hgt : g • t ∉ P := mt (((ideal_move P P g).mp hg) t).mp htn
    apply cancel_den v A (int (g • s)) (mt (centerEq _).mpr hgt)
    rw [equiv,equiv,← IntermediateField.coe_mul,← map_mul,he]
  have decomp : (A.val.decompositionSubgroup F).map (res E) =
      MulAction.stabilizer (E ≃ₐ[F] E) P := by
    ext g
    rw [(test g).1]
    constructor
    · intro hg
      apply (ideal_move P P g).mpr
      intro x
      rw [centerEq,centerEq,equiv,A.val.mem_nonunits_iff_or,A.val.mem_nonunits_iff_or]
      have he : (g (f x)).val = 0 ↔ (f x).val = 0 := by
        change E.val (g (f x)) = 0 ↔ E.val (f x) = 0
        rw [map_eq_zero E.val, map_eq_zero E.val, map_eq_zero g]
      rw [he,← IntermediateField.coe_inv,← map_inv₀,← IntermediateField.coe_inv,hg]
    · intro hg x
      refine ⟨fun hx => ?_,from_stab g hg x⟩
      have h := from_stab g⁻¹ ((MulAction.stabilizer _ P).inv_mem hg) (g x) hx
      rwa [show g⁻¹ (g x) = x from g.symm_apply_apply _] at h
  have inert : (inertia A.val).map (res E) = P.inertia (E ≃ₐ[F] E) := by
    ext g
    rw [(test g).2.1, Ideal.mem_inertia]
    constructor
    · intro hg s
      rw [centerEq, map_sub, equiv]
      exact hg _ (int s)
    · intro hg x hx
      obtain ⟨s,t,ht,he⟩ := frac x hx
      have diff (s : S) : (f (g • s)).val - (f s).val ∈ A.val.nonunits := by
        have hd := (centerEq _).mp (hg s)
        rw [map_sub] at hd
        exact hd
      exact pass_residue v A x.val (g x).val _ _ _ _ hx (int s) (int (g • s)) (int t)
        (int (g • t)) ht (congrArg (fun y : E => y.val) he)
        (by rw [equiv,equiv,← IntermediateField.coe_mul,← map_mul,he]) (diff s) (diff t)
  refine ⟨prime,decomp,inert,?_⟩
  intro I _
  rw [← inert]
  constructor
  · rintro h _ ⟨σ,hσ,rfl⟩ i
    exact h σ hσ i
  · exact fun h σ hσ => h _ ⟨σ,hσ,rfl⟩

end Liuxiv.AbsoluteInertiaRestriction
end
