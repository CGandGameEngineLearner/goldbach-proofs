import New.Derivatives.Vacuum.AlgebraicThetaPowers

/-! # The cubical identity of an algebraic theta system

Positive auxiliary systems compare finite families with matching multipliers.
On the product the eight pullbacks in the theorem of the cube have matching
factors of automorphy, including their lattice characters.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.ThetaTori Complex

namespace ERH.VacuumDescent.CubicalFibreModel

variable {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
  {A X : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme X]
  {I J K : Type} [Finite I] [Finite J] [Finite K]
  {L : LineBundle A.left I} {M : LineBundle A.left J} {H : LineBundle A.left K}

/-- On a projective polarized complex torus finite theta presentations with
the same form and lattice character determine the same algebraic class.
Their common form may be degenerate. -/
theorem picClass_eq_of_matching_factors (u : Uniformisation A V) (emb : H.IsProjEmbedding A.hom)
    (par : H.picClass.ParallelogramLaw) {B : RealComplexForm V} {χ ψ : V → ℂ}
    {a : V → I → ℂ} {b : V → J → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L B χ a) (g : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) M B ψ b)
    (same : ∀ l ∈ u.lattice, ψ l = χ l) : L.picClass = M.picClass := by
  let g' : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) M B χ b :=
    ⟨g.isLinearSystem, h.isAppellHumbert, fun i ↦ ⟨(g.mem_thetaSpace i).1,
      fun l hl z ↦ (same l hl) ▸ (g.mem_thetaSpace i).2 l hl z⟩, g.hasFieldCoords⟩
  obtain ⟨C, ξ, θ, aux, pos⟩ := u.appell_humbert emb par
  have eventuallyPos : ∀ᶠ m : ℕ in Filter.atTop, IsPosRiemann (C + -((m : ℝ)⁻¹ • (-B))) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const (-B) (IsPosRiemann.eventually_add_neg (L := u.lattice) (B := C))
  obtain ⟨m, hm, hm0⟩ := (eventuallyPos.and (Filter.eventually_ne_atTop 0)).exists
  have : IsPosRiemann (m • C + B) := by simpa [← smul_assoc, hm0] using hm.nsmul hm0
  let U := (H.pow m).mul L
  let D := (H.pow m).mul M
  have hc := (aux.pow m).mul h
  have gc := (aux.pow m).mul g'
  have powers (n : ℕ) (hn : 1 < n) : n • U.picClass = n • D.picClass := by
    obtain ⟨T, _, N, f, co, full⟩ := exists_algebraic_theta_power u aux par hc.isAppellHumbert n hn
    have left := class_eq_of_complete u co full (hc.pow n).isLinearSystem (hc.pow n).hasFieldCoords
      (hc.pow n).mem_thetaSpace
    have right := class_eq_of_complete u co full (gc.pow n).isLinearSystem (gc.pow n).hasFieldCoords
      (gc.pow n).mem_thetaSpace
    simpa only [U, D, LineBundle.picClass_pow] using left.trans right.symm
  have two := powers 2 (by decide)
  have three := powers 3 (by decide)
  simp only [U, D, LineBundle.picClass_mul, smul_add] at two three
  linear_combination (norm := module) three - two

private theorem mem_lattice_of_linear_lift (u : Uniformisation A V) (v : Uniformisation X W)
    {t : X ⟶ A} {j : W →L[ℂ] V} (hj : ∀ w, u.expMap (j w) = v.expMap w ≫ t)
    {l : W} (hl : l ∈ v.lattice) : j l ∈ u.lattice := by
  have hz : (0 : ComplexPoint X) ≫ t = 0 := by simpa only [map_zero] using (hj 0).symm
  exact (u.eq_zero_iff _).mpr (by rw [hj, (v.eq_zero_iff _).mp hl, hz])

omit [Finite I] in
private theorem thetaCoords_of_linear_lift (u : Uniformisation A V) (v : Uniformisation X W)
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L B χ a)
    {t : X ⟶ A} {j : W →L[ℂ] V} (hj : ∀ w, u.expMap (j w) = v.expMap w ≫ t) :
    HasThetaCoords v.lattice (atGeneric (O := ℂ) v.expMap) (L.pull t.left) (B.pullForm j) (χ ∘ j) (a ∘ j) :=
  h.pull j (fun w ↦ by simp only [atGeneric_eq, hj, Over.comp_left]) fun _ ↦ mem_lattice_of_linear_lift u v hj

private theorem add_linear_lift (u : Uniformisation A V) (v : Uniformisation X W)
    {t₁ t₂ : X ⟶ A} {f₁ f₂ : W →L[ℂ] V}
    (h₁ : ∀ w, u.expMap (f₁ w) = v.expMap w ≫ t₁) (h₂ : ∀ w, u.expMap (f₂ w) = v.expMap w ≫ t₂) :
    ∀ w, u.expMap ((f₁+f₂) w) = v.expMap w ≫ (t₁+t₂) := by
  simp only [_root_.add_apply, map_add, comp_add, h₁, h₂, implies_true]

/-- The cubic difference at three homomorphisms with their marked linear
lifts. The lattice factors cancel by the semicharacter cocycle and the forms
cancel by bilinearity. -/
theorem theta_cube_at_linear_maps (u : Uniformisation A V) (v : Uniformisation X W)
    {N : LineBundle X.left K} (emb : N.IsProjEmbedding X.hom) (par : N.picClass.ParallelogramLaw)
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L B χ a)
    (x y z : X ⟶ A) (f g k : W →L[ℂ] V)
    (hx : ∀ w, u.expMap (f w) = v.expMap w ≫ x)
    (hy : ∀ w, u.expMap (g w) = v.expMap w ≫ y)
    (hz : ∀ w, u.expMap (k w) = v.expMap w ≫ z) :
    L.picClass.atPoint (x+y+z) + L.picClass.atPoint x + L.picClass.atPoint y + L.picClass.atPoint z =
      L.picClass.atPoint (x+y) + L.picClass.atPoint (x+z) + L.picClass.atPoint (y+z) + L.picClass.atPoint 0 := by
  let X₁ := thetaCoords_of_linear_lift u v h hx
  let Y₁ := thetaCoords_of_linear_lift u v h hy
  let Z₁ := thetaCoords_of_linear_lift u v h hz
  have xy := add_linear_lift u v hx hy
  have triple := thetaCoords_of_linear_lift u v h (add_linear_lift u v xy hz)
  have top := ((triple.mul X₁).mul Y₁).mul Z₁
  have bot := ((thetaCoords_of_linear_lift u v h xy).mul
    (thetaCoords_of_linear_lift u v h (add_linear_lift u v hx hz))).mul
    (thetaCoords_of_linear_lift u v h (add_linear_lift u v hy hz))
  have forms : B.pullForm (f+g+k) + B.pullForm f + B.pullForm g + B.pullForm k =
      B.pullForm (f+g) + B.pullForm (f+k) + B.pullForm (g+k) := by
    ext b c
    simp only [_root_.add_apply, pullForm_apply_apply, map_add]
    abel
  rw [forms] at top
  have eqn := picClass_eq_of_matching_factors v emb par top bot (by
    intro l hl
    have hf := mem_lattice_of_linear_lift u v hx hl
    have hg := mem_lattice_of_linear_lift u v hy hl
    have hk := mem_lattice_of_linear_lift u v hz hl
    simp only [Pi.mul_apply, Function.comp_apply, _root_.add_apply,
      h.isAppellHumbert.semicharacter _ (add_mem hf hg) _ hk, h.isAppellHumbert.semicharacter _ hf _ hg,
      h.isAppellHumbert.semicharacter _ hf _ hk, h.isAppellHumbert.semicharacter _ hg _ hk,
      map_add, ofReal_add, mul_add, exp_add]
    ring)
  rw [show L.picClass.atPoint (A := A) (T := X) 0 = 0 from atPoint_zero, add_zero]
  simpa only [Pic.atPoint, Pic.pull_picClass, LineBundle.picClass_mul] using eqn

/-- If the two cross terms of the lifted Hermitian form agree, the two
Poincaré pullbacks are algebraically isomorphic. The semicharacter on each
summand cancels, leaving the same alternating phase in both products. -/
theorem theta_pairing_eq_of_adjoint_lifts (u : Uniformisation A V) (v : Uniformisation X W)
    {N : LineBundle X.left K} (emb : N.IsProjEmbedding X.hom) (par : N.picClass.ParallelogramLaw)
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L B χ a)
    {x y x' y' : X ⟶ A} {f g f' g' : W →L[ℂ] V}
    (hx : ∀ w, u.expMap (f w) = v.expMap w ≫ x) (hy : ∀ w, u.expMap (g w) = v.expMap w ≫ y)
    (hx' : ∀ w, u.expMap (f' w) = v.expMap w ≫ x') (hy' : ∀ w, u.expMap (g' w) = v.expMap w ≫ y')
    (left : ∀ s t, B (f s) (g t) = B (f' s) (g' t))
    (right : ∀ s t, B (g s) (f t) = B (g' s) (f' t)) :
    L.picClass.pairing x y = L.picClass.pairing x' y' := by
  let U := thetaCoords_of_linear_lift u v h
    (add_linear_lift u v hx hy)
  let D := thetaCoords_of_linear_lift u v h
    (add_linear_lift u v hx' hy')
  have top := (U.mul (thetaCoords_of_linear_lift u v h hx')).mul (thetaCoords_of_linear_lift u v h hy')
  have bot := (D.mul (thetaCoords_of_linear_lift u v h hx)).mul (thetaCoords_of_linear_lift u v h hy)
  have forms : B.pullForm (f+g) + B.pullForm f' + B.pullForm g' =
      B.pullForm (f'+g') + B.pullForm f + B.pullForm g := by
    ext s t
    simp only [_root_.add_apply, pullForm_apply_apply, map_add, left, right]
    abel
  rw [forms] at top
  have eqn := picClass_eq_of_matching_factors v emb par top bot (by
    intro l hl
    have phase : B.riemannForm (g l) (f l) = B.riemannForm (g' l) (f' l) := by
      change (B (g l) (f l) - B (f l) (g l)).im / _ = _
      rw [left, right]
      rfl
    simp only [Pi.mul_apply, Function.comp_apply, _root_.add_apply,
      h.isAppellHumbert.semicharacter _ (mem_lattice_of_linear_lift u v hx hl) _ (mem_lattice_of_linear_lift u v hy hl),
      h.isAppellHumbert.semicharacter _ (mem_lattice_of_linear_lift u v hx' hl) _ (mem_lattice_of_linear_lift u v hy' hl), phase]
    ring)
  simp only [LineBundle.picClass_mul, ← Pic.pull_picClass] at eqn
  unfold Pic.pairing Pic.atPoint
  linear_combination (norm := module) eqn

end ERH.VacuumDescent.CubicalFibreModel
