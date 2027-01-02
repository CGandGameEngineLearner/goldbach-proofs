import Conjectures.LanglandsBridges.Assembly.LiuV4.FormPlace
namespace LiuGlobalTransfer.Form
open Filter
set_option maxHeartbeats 4000000
theorem productEquiv (P : Type) (H : P → Type) [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    (H₂ : P → Type) [∀ v, Group (H₂ v)] [∀ v, TopologicalSpace (H₂ v)]
    (K' : ∀ v, Subgroup (H v)) (K : ∀ v, Subgroup (H₂ v)) (e : ∀ v, H v ≃ₜ* H₂ v)
    (hk : ∀ᶠ i in cofinite, ∀ x : H i, x ∈ K' i ↔ e i x ∈ K i) :
    let A := RestrictedProduct H (fun v => (K' v : Set (H v))) cofinite
    let A₂ := RestrictedProduct H₂ (fun v => (K v : Set (H₂ v))) cofinite
    ∃ E : A ≃ₜ* A₂, ∀ x v, E x v = e v (x v) := by
  intro A A₂
  have mp : ∀ᶠ i in cofinite, Set.MapsTo (e i) (K' i : Set _) (K i) :=
    hk.mono fun _ hi x hx => (hi x).mp hx
  have mi : ∀ᶠ i in cofinite, Set.MapsTo (e i).symm (K i : Set _) (K' i) :=
    hk.mono fun _ hi x hx => (hi _).mpr (by rw [ContinuousMulEquiv.apply_symm_apply];exact hx)
  let E : A ≃ₜ* A₂ := {
    toFun := RestrictedProduct.mapAlong H H₂ id tendsto_id (fun i => e i) mp
    invFun := RestrictedProduct.mapAlong H₂ H id tendsto_id (fun i => (e i).symm) mi
    left_inv := fun x => RestrictedProduct.ext _ _ fun i => (e i).symm_apply_apply _
    right_inv := fun x => RestrictedProduct.ext _ _ fun i => (e i).apply_symm_apply _
    map_mul' := fun x y => RestrictedProduct.ext _ _ fun i => map_mul (e i) (x i) (y i)
    continuous_toFun := RestrictedProduct.mapAlong_continuous H H₂ id tendsto_id _ mp fun i => (e i).continuous
    continuous_invFun := RestrictedProduct.mapAlong_continuous H₂ H id tendsto_id _ mi fun i => (e i).symm.continuous }
  exact ⟨E,fun _ _ => rfl⟩

open TMA EnvB Extension MvPolynomial
variable {F L I : Type} [Field F] [Field L] [Fintype I] [DecidableEq I]
  {H : Subgroup (U I (B F))}
def Van (H : Subgroup (U I (B F))) (f : MvPolynomial (ICv.Z I) (B F)) :=
  ∀ x ∈ H, eval (ICv.coord x) f = 0
def OverBase (H : Subgroup (U I (B F))) :=
  ∀ f, Van H f → f ∈ Ideal.span {q | Van H q ∧ ∃ a : MvPolynomial (ICv.Z I) F,
    MvPolynomial.map (algebraMap F (B F)) a = q}
theorem baseEquations (e : B F →+* L) (h : OverBase H) (x : U I L) :
    Point e H x ↔ ∀ a : MvPolynomial (ICv.Z I) F, Van H (MvPolynomial.map (algebraMap F (B F)) a) →
      eval₂Hom (e.comp (algebraMap F (B F))) (ICv.coord x) a = 0 := by
  have r (a : MvPolynomial (ICv.Z I) F) :
      eval₂Hom e (ICv.coord x) (MvPolynomial.map (algebraMap F (B F)) a) =
      eval₂Hom (e.comp (algebraMap F (B F))) (ICv.coord x) a := by
    rw [coe_eval₂Hom,eval₂_map]
    rfl
  constructor
  · intro u a ha
    rw [← r]
    exact u _ ha
  · intro u f hf
    apply (show Ideal.span {q | Van H q ∧ ∃ a : MvPolynomial (ICv.Z I) F,
      MvPolynomial.map (algebraMap F (B F)) a = q} ≤ RingHom.ker (eval₂Hom e (ICv.coord x)) from ?_) (h f hf)
    apply Ideal.span_le.mpr
    rintro q ⟨hq,a,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,r]
    exact u _ hq
end LiuGlobalTransfer.Form
