import Lib.Shimura.WeakNeron.TorsionPolarization.RationalSections

/-! # Clearing the denominators of a rational section on an affine open

A section regular where a chart function is invertible extends across the whole
affine after multiplication by a single power of that function. In particular a
frame near a point extends to a section on the affine which is a frame near that point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace New.WeakNeron.TorsionPolarization
open RationalUnits CubePerf

variable {X : Scheme.{0}} [IsIntegral X] {κ : Type}

/-- The transition function evaluated at the generic point of the integral scheme. -/
def genericTransition (M : LineBundle X κ) (i j : κ) : X.functionField :=
  M.transition i j _ (X.fromSpecStalk (genericPoint X))

theorem genericTransition_self (M : LineBundle X κ) {i : κ} (hi : genericPoint X ∈ M.opens i) :
    genericTransition M i i = 1 :=
  M.transition_self _ _ _ (PointFn.landsIn_fromSpecStalk hi)

theorem genericTransition_mul (M : LineBundle X κ) {i j l : κ} (hi : genericPoint X ∈ M.opens i)
    (hj : genericPoint X ∈ M.opens j) (hl : genericPoint X ∈ M.opens l) :
    genericTransition M i j * genericTransition M j l = genericTransition M i l :=
  M.transition_trans _ _ _ _ _ (PointFn.landsIn_fromSpecStalk hi) (PointFn.landsIn_fromSpecStalk hj)
    (PointFn.landsIn_fromSpecStalk hl)

theorem genericTransition_eq_germ (M : LineBundle X κ) {i j : κ}
    (h : genericPoint X ∈ M.opens i ⊓ M.opens j) :
    genericTransition M i j = X.presheaf.germ _ _ h (transUnit M i j).val :=
  (ofSection_transUnit M i j (PointFn.landsIn_fromSpecStalk h)).symm.trans
    (PointFn.ofSection_fromSpecStalk h _)

theorem genericTransition_mem (M : LineBundle X κ) {y : X} {i j : κ}
    (hi : y ∈ M.opens i) (hj : y ∈ M.opens j) : genericTransition M i j ∈ localSubring y := by
  have h : y ∈ M.opens i ⊓ M.opens j := ⟨hi,hj⟩
  rw [genericTransition_eq_germ M (genericPoint_mem h)]
  exact germ_mem h _ _

theorem genericTransition_inv (M : LineBundle X κ) {i j : κ} (hi : genericPoint X ∈ M.opens i)
    (hj : genericPoint X ∈ M.opens j) : (genericTransition M i j)⁻¹ = genericTransition M j i :=
  inv_eq_of_mul_eq_one_right ((genericTransition_mul M hi hj hi).trans (genericTransition_self M hi))

/-- A uniform power of the affine denominator clears all coordinates of a rational
section which is regular on its principal open. The bound works for all higher powers. -/
theorem exists_pow_mul_rationalCoefficients (M : LineBundle X κ) {V : X.Opens} (hV : IsAffineOpen V)
    (t : Γ(X,V)) (hD : genericPoint X ∈ X.basicOpen t) (r : κ → X.functionField)
    (hc : ∀ b d, genericPoint X ∈ M.opens b → genericPoint X ∈ M.opens d →
      genericTransition M b d * r d = r b)
    (hr : ∀ y ∈ X.basicOpen t, ∀ b, y ∈ M.opens b → r b ∈ localSubring y) :
    ∃ N : ℕ, ∀ y ∈ V, ∀ n ≥ N, ∀ b, y ∈ M.opens b →
      X.presheaf.germ V _ (X.basicOpen_le t hD) t ^ n * r b ∈ localSubring y := by
  let τ : X.functionField := X.presheaf.germ V _ (X.basicOpen_le t hD) t
  apply eventually_forall_of_compact hV.isCompact
  intro x hx
  obtain ⟨d,hd⟩ := M.isOpenCover.exists_mem x
  obtain ⟨a,ha,hxa⟩ := hV.exists_basicOpen_le (V := M.opens d) ⟨x,hd⟩ hx
  let U := X.basicOpen a
  have hUV : U ≤ V := X.basicOpen_le a
  let tU := rs X hUV t
  have e : X.basicOpen tU = U ⊓ X.basicOpen t := X.basicOpen_res t (homOfLE hUV).op
  have hη : genericPoint X ∈ U := genericPoint_mem hxa
  have hη' : genericPoint X ∈ X.basicOpen tU := e ▸ ⟨hη,hD⟩
  obtain ⟨N,hN⟩ := exists_pow_mul_mem (hV.basicOpen a) tU hη hη' (t := r d) fun y hy ↦ by
    rw [e] at hy
    exact hr y hy.2 d (ha hy.1)
  have et : X.presheaf.germ U _ hη tU = τ := X.presheaf.germ_res_apply (homOfLE hUV) _ _ _
  refine ⟨U,hxa,N,fun y hy n hn b hb ↦ ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpow : τ ^ N * r d ∈ localSubring y := et ▸ hN y hy
  have ht : τ ∈ localSubring y := germ_mem (hUV hy) _ t
  change τ ^ (N + m) * r b ∈ localSubring y
  rw [← hc b d (genericPoint_mem hb) (genericPoint_mem (ha hy))]
  convert mul_mem (mul_mem (genericTransition_mem M hb (ha hy)) (pow_mem ht m)) hpow using 1
  ring

/-- A rational coefficient in chart `j` gives a regular section on `V` and is a unit
on a neighbourhood of the specified point. No Noetherian hypothesis is needed. -/
theorem exists_affineRationalFrame (M : LineBundle X κ) {V : X.Opens} (hV : IsAffineOpen V)
    {x : X} (hx : x ∈ V) {j : κ} (hj : x ∈ M.opens j) :
    ∃ (c : X.functionField) (W : X.Opens), x ∈ W ∧ W ≤ V ⊓ M.opens j ∧ c ≠ 0 ∧
      (∀ y ∈ W, c ∈ localSubring y ∧ c⁻¹ ∈ localSubring y) ∧
      ∀ y ∈ V, ∀ b, y ∈ M.opens b → c * genericTransition M b j ∈ localSubring y := by
  obtain ⟨t,hW,hxW⟩ := hV.exists_basicOpen_le (V := M.opens j) ⟨x,hj⟩ hx
  have hD := genericPoint_mem hxW
  let τ : X.functionField := X.presheaf.germ V _ (X.basicOpen_le t hD) t
  obtain ⟨N,hN⟩ := exists_pow_mul_rationalCoefficients M hV t hD (fun b ↦ genericTransition M b j)
    (fun _ _ hb hd ↦ genericTransition_mul M hb hd (genericPoint_mem hj))
    (fun _ hy _ hb ↦ genericTransition_mem M hb (hW hy))
  refine ⟨τ ^ N,X.basicOpen t,hxW,le_inf (X.basicOpen_le t) hW,
    pow_ne_zero _ (inv_germ_mem t _ hxW).1,fun y hy ↦ ?_,fun y hy ↦ hN y hy N le_rfl⟩
  exact ⟨pow_mem (germ_mem (X.basicOpen_le t hy) _ t) _, inv_pow τ N ▸ pow_mem (inv_germ_mem t _ hy).2 N⟩

end New.WeakNeron.TorsionPolarization
