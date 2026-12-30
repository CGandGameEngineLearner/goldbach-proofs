import AvgMap147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open Averaging
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {J : Subgroup Aˣ} (P : A →ₗ[ℂ] A) (b : Dual ℂ (regularTuples J 1))

theorem retract (hd : SplitFiniteTranslations J J 1) (W : Submodule ℂ A)
    (hs : ∀ g : J, ∀ x ∈ W, Integration.conjMap g.val x ∈ W) :
    ∃ R : A →ₗ[ℂ] A, (∀ x, R x ∈ W) ∧ (∀ x ∈ W, R x = x) ∧
      ∀ g : J, ∀ x, R (Integration.conjMap g.val x) = Integration.conjMap g.val (R x) := by
  obtain ⟨Q,hQ,hf⟩ := lin_projection W
  obtain ⟨a,ha,hi⟩ := invariant_average hd
  refine ⟨avgRetraction Q a,?_,?_,equiv_ret Q a (fun g => hi g g.property)⟩
  · intro x
    by_contra hn
    obtain ⟨l,hl,hz⟩ := separate_one hn
    have e : averagedRead J Q l x = 0 := by
      apply Subtype.ext
      funext y
      exact hz _ (hs (y 0) _ (hQ _))
    rw [eval_ret,e,map_zero] at hl
    exact zero_ne_one hl
  intro x hx
  apply (Module.evalEquiv ℂ A).injective
  apply LinearMap.ext
  intro l
  change l (avgRetraction Q a x) = l x
  have e : averagedRead J Q l x = l x • 1 := by
    apply Subtype.ext
    funext y
    change l (Integration.conjMap (y 0).val (Q (Integration.conjMap ((y 0).val⁻¹) x))) = l x * 1
    rw [hf (Integration.conjMap ((y 0).val⁻¹) x) (hs (y 0)⁻¹ x hx),Integration.conj_mul,
      mul_inv_cancel,mul_one]
    simp [conj_apply]
  rw [eval_ret,e,map_smul,ha,smul_eq_mul,mul_one]

#print axioms retract


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


theorem split_directions (D : BasedDual G B r) (W : Submodule ℂ (Square m))
    (h : StableDirections B W) : ∃ R : Square m →ₗ[ℂ] Square m,
      (∀ X, R X ∈ W) ∧ (∀ X ∈ W, R X = X) ∧ StableDirections B (LinearMap.ker R) := by
  let E : Square m ≃ₐ[ℂ] End ℂ (Fin m → ℂ) := Matrix.toLinAlgEquiv'
  let V := W.map E.toLinearMap
  have eq (x : GLPoints m ℂ) (Y : Square m) :
      E (actMatrix x Y) = Integration.conjMap (asGL m x) (E Y) := by
    unfold actMatrix
    rw [map_mul,map_mul];rfl
  have hs (g : B.J) : ∀ X ∈ V, Integration.conjMap g.val X ∈ V := by
    rintro _ ⟨Y,hy,rfl⟩
    let x := (asGL m).symm g.val
    have he : asGL m x = g.val := (asGL m).apply_symm_apply _
    have hx : x ∈ neutral B := by change asGL m x ∈ B.J;rw [he];exact g.property
    exact ⟨_,h x hx Y hy,(eq x Y).trans (by rw [he];rfl)⟩
  obtain ⟨Q,hQ,hf,hc⟩ := retract (pure_split D) V hs
  let R := E.symm.toLinearMap.comp (Q.comp E.toLinearMap)
  refine ⟨R,?_,?_,?_⟩
  · intro X
    obtain ⟨Y,hY,he⟩ := hQ (E X)
    change E.symm (Q (E X)) ∈ W
    rw [← he]
    exact (E.symm_apply_apply Y).symm ▸ hY
  · intro X hx
    change E.symm (Q (E X)) = X
    rw [hf (E X) ⟨X,hx,rfl⟩,E.symm_apply_apply]
  intro x hx Y hy
  change E.symm (Q (E (actMatrix x Y))) = 0
  have h0 : Q (E Y) = 0 := E.symm.injective (by rw [map_zero]; exact hy)
  have h1 := hc ⟨asGL m x,hx⟩ (E Y)
  rw [h0,map_zero] at h1
  rw [eq,h1,map_zero]

#print axioms split_directions
