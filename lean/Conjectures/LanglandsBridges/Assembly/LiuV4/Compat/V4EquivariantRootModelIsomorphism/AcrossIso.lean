-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.AcrossIso in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 10889295d43393dde355fac927354133c56ab4ce.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.RulesIso
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.ReadIso
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.CellLiftIso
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

set_option maxHeartbeats 1200000 in
theorem across (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hf : Model F d R) (hs : ∀ t, (S.t t).val = tor d t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (hreg' : ∀ x, Positive S F x → H' x ≠ 0)
    (he : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber T H) x)
    (he' : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber S H') x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x))
    (hq : ∀ x ∈ Δ, PinFlag.FullPair S d x (c x) (q x) (Y x) (Z x)) :
    ∃ (e : G →* F) (P : Idx m → MP K n),
      (∀ (x : G) i, MvPolynomial.eval (point x.val) (P i) = point (e x).val i) ∧
      (∀ (t : Fin r → Kˣ) (x : G), x.val.val = tor w t → (e x).val.val = tor d t) ∧
      (∀ x ∈ Δ, ∀ a, e (U x a) = Y x a) ∧
      (∀ x ∈ Δ, ∀ a, e (V x a) = Z x a) := by
  have A := PinPair.system_of_pairs hg ht hreg (fun x => (he x).mp) hc hp
  have B := PinPair.system_of_pairs hf hs hreg' (fun x => (he' x).mp) hc hq
  have hd : PinPair.GeneratorDense w Δ U V :=
    PinDense.density hg ht ⟨H,hreg,fun x => (he x).mpr⟩ hp
  have hr := rules hg ht hf hs hreg hreg' he he' hc hp hq
  have hk := kernel hg ht hf hs hreg hreg' he he' hc hp hq
  obtain ⟨hu,hv⟩ := readBoth hg ht hf hs hreg hreg' he he' hc hp hq hk hr
  let s := PinPair.heightVec H
  have pos (a) (ha : a ∈ Δ) : 0 < PinCheck.dot a s := by
    rw [show s = PinPair.heightVec H from rfl,PinPair.dot_height]
    exact ((he a).mp ha).1.2
  have neg (x) (hx : x ∈ Δ) : 0 < PinCheck.dot (-x) (-s) := by
    simpa only [PinCheck.dot,Pi.neg_apply,neg_mul_neg] using pos x hx
  have hl (i : ↥Δ) (a : K) : Lower (height w (-s)) (pairCurves Δ V Z i a).1.val.val :=
    (A.neg _ i.property).lower hg _ (neg _ i.property) a
  have hr' (i : ↥Δ) (a : K) : Upper (height w (-s)) (pairCurves Δ U Y i a).1.val.val :=
    (A.pos _ i.property).upper hg _ (pos _ i.property) a
  obtain ⟨e,P,hP,heP⟩ := IsoPair.extend hg hf (fst_dense_of_generators hf hd) hr (height w (-s))
    hl hr' (fun i => ⟨(A.neg _ i.property).poly,(B.neg _ i.property).poly⟩) hu hv
  refine ⟨e,P,hP,?_,?_,?_⟩
  · intro t x hx
    obtain ⟨y,hy,hy'⟩ := hf.2.2.2.2.1 t
    have hym : (x,(⟨y,hy⟩ : F)) ∈ J w d Δ U V Y Z :=
      Subgroup.subset_closure (Or.inl ⟨t,hx,hy'⟩)
    have eq : e x = ⟨y,hy⟩ := heP ⟨_,hym⟩
    rw [eq]
    exact hy'
  · intro x hx a
    exact heP ⟨pairCurves Δ U Y ⟨x,hx⟩ a,
      Subgroup.subset_closure (Or.inr (Or.inl ⟨⟨x,hx⟩,a,rfl⟩))⟩
  · intro x hx a
    exact heP ⟨pairCurves Δ V Z ⟨x,hx⟩ a,
      Subgroup.subset_closure (Or.inr (Or.inr ⟨⟨x,hx⟩,a,rfl⟩))⟩

end
end IsoPair
