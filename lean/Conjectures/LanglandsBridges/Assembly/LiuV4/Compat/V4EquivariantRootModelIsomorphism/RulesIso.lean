-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.RulesIso in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 007d27aea287e7f93e6b70bf39217bc3daeefe44.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.KernelIso
namespace IsoPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity PinKernel PinWord FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] [IsAlgClosed K] {n m r : ℕ}
    {G : Subgroup (Sq K n)ˣ} {F : Subgroup (Sq K m)ˣ}
    {T : TorusChart r G} {S : TorusChart r F}
    {w : Fin n → Xr r} {d : Fin m → Xr r} {R : Finset (Xr r × Xr r)}
    {Δ : Finset (Xr r)} {c : Xr r → Xr r}
    {p : Xr r → Sq K n} {q : Xr r → Sq K m}
    {U V : Xr r → K → G} {Y Z : Xr r → K → F}
    {H H' : Weight r →+ ℤ}


open PinPair (Curve system_of_pairs heightVec dot_height)

omit [IsAlgClosed K] in
theorem normalized (f : Xr r → Xr r)
    (hu : ∀ x ∈ Δ, Curve w (f x) (U x))
    (hy : ∀ x ∈ Δ, Curve d (f x) (Y x))
    (z : G × F) (hz : z ∈ pairedT G F w d) :
    ∀ u ∈ family (pairCurves Δ U Y), z*u*z⁻¹ ∈ family (pairCurves Δ U Y) := by
  obtain ⟨t,ht,ht'⟩ := hz
  intro u hm
  refine Subgroup.closure_induction (k := values (pairCurves Δ U Y))
    (p := fun b _ => z*b*z⁻¹ ∈ family (pairCurves Δ U Y)) ?_ ?_ ?_ ?_ hm
  · rintro b ⟨i,a,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨i,(PinMatrix.ev t (f i.val)).val * a,?_⟩
    apply mul_inv_eq_iff_eq_mul.mpr
    exact Prod.ext ((hu _ i.property).scales t z.1 ht a) ((hy _ i.property).scales t z.2 ht' a)
  · simpa only [mul_one,mul_inv_cancel] using (family (pairCurves Δ U Y)).one_mem
  · intro x y _ _ hx hy
    simpa only [mul_assoc,inv_mul_cancel_left] using (family (pairCurves Δ U Y)).mul_mem hx hy
  · intro x _ hx
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using (family (pairCurves Δ U Y)).inv_mem hx

theorem rules (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hf : Model F d R) (hs : ∀ t, (S.t t).val = tor d t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (hreg' : ∀ x, Positive S F x → H' x ≠ 0)
    (he : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber T H) x)
    (he' : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber S H') x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x))
    (hq : ∀ x ∈ Δ, PinFlag.FullPair S d x (c x) (q x) (Y x) (Z x)) :
    Rules (pairedT G F w d) (pairCurves Δ U Y) (pairCurves Δ V Z) := by
  have A := system_of_pairs hg ht hreg (fun x => (he x).mp) hc hp
  have B := system_of_pairs hf hs hreg' (fun x => (he' x).mp) hc hq
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i a
    exact Prod.ext ((A.pos _ i.property).inv a) ((B.pos _ i.property).inv a)
  · intro i a
    exact Prod.ext ((A.neg _ i.property).inv a) ((B.neg _ i.property).inv a)
  · intro z hz x hx
    have h := normalized id A.pos B.pos z⁻¹ ((pairedT G F w d).inv_mem hz) x hx
    rwa [inv_inv] at h
  · exact normalized (fun x => -x) A.neg B.neg
  intro i a j
  by_cases hij : i = j
  · subst j
    refine ⟨a,?_⟩
    intro t h
    let z := Units.mk0 (1+a*t) h
    have htor : (PinFlag.coroot T (c i.val) z,PinFlag.coroot S (c i.val) z) ∈ pairedT G F w d :=
      ⟨fun k => z ^ c i.val k,A.coroot _ i.property z,B.coroot _ i.property z⟩
    refine ⟨_,htor,pairCurves Δ U Y i (a/z.val),Subgroup.subset_closure ⟨i,a/z.val,rfl⟩,?_⟩
    exact Prod.ext (A.exchange _ i.property a t z rfl) (B.exchange _ i.property a t z rfl)
  · refine ⟨0,?_⟩
    intro t _
    refine ⟨1,(pairedT G F w d).one_mem,pairCurves Δ U Y i a,
      Subgroup.subset_closure ⟨i,a,rfl⟩,?_⟩
    rw [zero_mul,add_zero,div_one,mul_one]
    have hv : i.val ≠ j.val := fun eq => hij (Subtype.ext eq)
    exact Prod.ext (A.commute _ i.property _ j.property hv a t).eq
      (B.commute _ i.property _ j.property hv a t).eq

set_option maxHeartbeats 950000 in
theorem kernel (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hf : Model F d R) (hs : ∀ t, (S.t t).val = tor d t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (hreg' : ∀ x, Positive S F x → H' x ≠ 0)
    (he : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber T H) x)
    (he' : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber S H') x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x))
    (hq : ∀ x ∈ Δ, PinFlag.FullPair S d x (c x) (q x) (Y x) (Z x)) :
    fiber (J w d Δ U V Y Z) = ⊥ := by
  have A := system_of_pairs hg ht hreg (fun x => (he x).mp) hc hp
  have B := system_of_pairs hf hs hreg' (fun x => (he' x).mp) hc hq
  have hd : PinPair.GeneratorDense d Δ Y Z :=
    PinDense.density hf hs ⟨H',hreg',fun x => (he' x).mpr⟩ hq
  apply fiber_trivial_of_dense hf (snd_dense_of_generators hg hd)
  have hrules := rules hg ht hf hs hreg hreg' he he' hc hp hq
  let s := heightVec H
  have pos (a) (ha : a ∈ Δ) : 0 < PinCheck.dot a s := by
    rw [show s = heightVec H from rfl,dot_height]
    exact ((he a).mp ha).1.2
  have neg (x) (hx : x ∈ Δ) : 0 < PinCheck.dot (-x) (-s) := by
    simpa only [PinCheck.dot,Pi.neg_apply,neg_mul_neg] using pos x hx
  refine unipotent hg hf (-s) hrules ?_ ?_ ?_
  · intro i a
    exact ⟨(A.neg _ i.property).lower hg _ (neg _ i.property) a,
      (B.neg _ i.property).lower hf _ (neg _ i.property) a⟩
  · intro i a
    exact ⟨(A.pos _ i.property).upper hg _ (pos _ i.property) a,
      (B.pos _ i.property).upper hf _ (pos _ i.property) a⟩
  · intro i
    exact ⟨(A.neg _ i.property).poly,(B.neg _ i.property).poly⟩

end
end IsoPair
