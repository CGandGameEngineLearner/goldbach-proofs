import New.Derivatives.Vacuum.ProjectiveVacuumSection
import New.Derivatives.Vacuum.ReferencePolarizationFrame

/-! # Algebraizing a graph section after a CM isogeny -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.ThetaTori New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]

local notation "W" => InfinitePlace E × Unit → ℂ
local notation "Λ" => realLattice E Unit

private theorem exists_clear_traceOne : ∃ (m : ℕ) (q : 𝓞 E), m ≠ 0 ∧ (1 + traceOneStarInt E) * q = m := by
  let a := 1 + traceOneStarInt E
  have ha : a ≠ 0 := by
    intro h
    have neg : traceOneStarInt E = -1 := by linear_combination h
    have e := star_traceOneStarInt E
    rw [neg] at e
    norm_num at e
  let I : Ideal (𝓞 E) := Ideal.span {a}
  have hm : I.absNorm ≠ 0 := by
    rwa [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp I.absNorm_mem
  exact ⟨I.absNorm, q, hm, hq.symm⟩

private theorem pairing_nat_of_cube {c : Pic A.left} (cube : c.CubeLaw)
    {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ A) (d : ℕ) :
    c.pairing (d • x) y = d • c.pairing x y := by
  have bil (a b : T ⟶ A) : c.pairing (a+b) y = c.pairing a y + c.pairing b y := by
    unfold Pic.pairing
    linear_combination (norm := abel) cube a b y
  induction d with
  | zero => simp [Pic.pairing]
  | succ d ih => rw [succ_nsmul, bil, ih, succ_nsmul]

private theorem pairing_smul_class {T : Over (Spec (CommRingCat.of ℂ))} (c : Pic A.left)
    (x y : T ⟶ A) (d : ℕ) : (d • c).pairing x y = d • c.pairing x y := by
  simp [Pic.pairing, Pic.atPoint, smul_sub]

omit [ModuleObj (𝓞 E) A] in
/-- On a scalar pullback of a projective reference power, every theta function
is an algebraic section. The reference can be nonsymmetric: the cube gives
bilinearity of its pairing, which suffices to lift all dual translations. -/
theorem thetaSpace_le_range_reference_pull {I : Type} {N : LineBundle A.left I} {c : Pic A.left}
    (cube : c.CubeLaw) (u : Uniformisation A W) (lat : u.lattice = Λ) {d m r : ℕ}
    (hd : d ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (cls : N.picClass = d • c)
    {B : RealComplexForm W} {χ : W → ℂ} {b : W → (Fin r → I) → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) ((N.pull (m • 𝟙 A).left).pow r) B χ b)
    (form : B.riemannForm = (r*(m*(m*d))) • (fockForm (InfinitePlace E × Unit)).riemannForm) :
    RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval h).range := by
  let D := r*(m*(m*d))
  have hD : D ≠ 0 := mul_ne_zero hr (mul_ne_zero hm (mul_ne_zero hm hd))
  have hform : B.riemannForm = (D • fockForm (InfinitePlace E × Unit)).riemannForm := by
    rw [map_nsmul]; exact form
  have pos := isPosRiemann_fockForm (X := InfinitePlace E × Unit) |>.nsmul hD
  let : IsPosRiemann B := ⟨fun z hz ↦ hform ▸ pos.riemannForm_pos z hz⟩
  apply thetaSpace_le_range_of_lifts u h
  intro v hv
  have hv' : v ∈ RealComplexForm.dualLattice (L := Λ) (D • fockForm (InfinitePlace E × Unit)) := by
    rw [← lat]; intro l hl; rw [← hform]; exact hv l hl
  have per : D • v ∈ u.lattice := lat ▸ dualLattice_fockForm_le_realLattice
    (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)) (mem_dualLattice_nsmul.mp hv')
  have hv0 : D • u.expMap v = 0 := (u.expMap.map_nsmul D v).symm.trans ((u.eq_zero_iff _).mp per)
  have : IsAdditive (m • 𝟙 A) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  apply exists_isTranslationLift_iff.mpr
  rw [LineBundle.picClass_pow, pairing_smul_class, ← Pic.pull_picClass, pairing_comp, cls,
    pairing_smul_class, comp_nsmul, comp_nsmul, Category.comp_id, Category.comp_id]
  rw [pairing_nat_of_cube cube, pairing_comm, pairing_nat_of_cube cube, pairing_comm]
  simp only [← mul_smul]
  rw [show r * (d*(m*m)) = D by dsimp [D]; ring, ← pairing_nat_of_cube cube, ← comp_nsmul, hv0, comp_zero]
  simp [Pic.pairing]


/-- The positive numerator and globally generated denominator for the graph
after a CM isogeny. This is the cubical graph identity on the test map x,
including all powers; it does not use a Rosati adjunction. -/
private theorem graph_generated_twist_class {I J : Type} {N : LineBundle A.left I}
    {M : LineBundle A.left J} {c : Pic A.left} (cube : c.CubeLaw)
    (graph : M.picClass = traceOneGraphClass (E := E) c) {d : ℕ} (cls : N.picClass = d • c)
    (x : A ⟶ A) :
    ((M.pull (d • x).left).mul (((N.pull x.left).mul (N.pull (traceOneStarInt E • x).left)).pow d)).picClass =
      ((N.pull ((1 + traceOneStarInt E) • x).left).pow d).picClass := by
  obtain ⟨_, L, _, hL, _, sym⟩ := exists_rigidified_symmetric_graphLine (E := E) cube
  have par : M.picClass.ParallelogramLaw := by
    rw [graph]
    apply Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric (traceOneGraphClass_cubeLaw cube)
    rw [← hL]
    exact Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr sym)
  have sq : (M.pull (d • x).left).picClass = d^2 • M.picClass.atPoint x := by
    have comp : d • x = x ≫ (d • 𝟙 A) := by simp [comp_nsmul]
    rw [comp, ← Pic.pull_picClass, Over.comp_left, Pic.pull_comp]
    change (M.picClass.atPoint (d • 𝟙 A)).pull x.left = _
    rw [show M.picClass.atPoint (d • 𝟙 A) = _ by exact pull_nsmul_eq_sq_smul par d, map_nsmul]
    rfl
  have gx : M.picClass.atPoint x = c.atPoint ((1 + traceOneStarInt E) • x) -
      c.atPoint (traceOneStarInt E • x) - c.atPoint x := by
    rw [graph]
    simp [traceOneGraphClass, Pic.atPoint, Pic.pairing, ← c.pull_comp, ← Over.comp_left,
      comp_add, ModuleObj.comp_smul, add_smul, add_comm x]
    exact atPoint_zero (c := c)
  have nc (v : A ⟶ A) : (N.pull v.left).picClass = d • c.atPoint v := by
    rw [← Pic.pull_picClass, cls, map_nsmul]; rfl
  rw [LineBundle.picClass_mul]
  rw [sq, gx, LineBundle.picClass_pow, LineBundle.picClass_pow]
  rw [LineBundle.picClass_mul]
  rw [nc, nc, nc]
  module


/-- The analytic readings of a section of the graph become algebraic on a
specific scalar multiplication cover. Clear the denominator of (1+β)⁻¹,
algebraize on the resulting CM cover, then pull back by 1+β. -/
theorem exists_graphSection_on_multiple {I J : Type} (R : LineBundle A.left I) (M : LineBundle A.left J)
    (cube : R.picClass.CubeLaw) (graph : M.picClass = traceOneGraphClass (E := E) R.picClass)
    (u : Uniformisation A W) (lat : u.lattice = Λ)
    (cm : ∀ (a : 𝓞 E) z, u.expMap (cmActionFock E Unit a z) = a • u.expMap z)
    {d : ℕ} (hd : d ≠ 0) (proj : HasPolarizedProjectivePower (E := E) R (atGeneric (O := ℂ) u.expMap) d)
    (f : W → J → ℂ)
    (analytic : ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (M.opens i) → AnalyticAt ℂ (f · i) z)
    (trans : ∀ z i j, LandsIn (atGeneric (O := ℂ) u.expMap z) (M.opens i) →
      LandsIn (atGeneric (O := ℂ) u.expMap z) (M.opens j) →
      f z i = M.transition i j _ (atGeneric (O := ℂ) u.expMap z) * f z j)
    (per : ∀ l ∈ Λ, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (M.opens i) → f (z+l) i = f z i) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ s : (M.pull (m • 𝟙 A).left).H0 ℂ, ∀ z i,
      LandsIn (atGeneric (O := ℂ) u.expMap (m • z)) (M.opens i) →
      s.val i (.of ℂ) (atGeneric (O := ℂ) u.expMap z) = f (m • z) i := by
  obtain ⟨m,q,hm,hq⟩ := exists_clear_traceOne (E := E)
  obtain ⟨K,N,θ,B,χ,cls,⟨coords⟩,form⟩ := proj
  let t := atGeneric (O := ℂ) u.expMap
  let x : A ⟶ A := q • 𝟙 A
  let y : A ⟶ A := traceOneStarInt E • x
  let p : A ⟶ A := d • x
  let a := 1 + traceOneStarInt E
  let g : A ⟶ A := a • 𝟙 A
  let U := (N.pull (m • 𝟙 A).left).pow d
  let D := ((N.pull x.left).mul (N.pull y.left)).pow d
  let v : W →L[ℂ] W := d • cmActionFock E Unit q
  let w : W →L[ℂ] W := m • ContinuousLinearMap.id ℂ W
  have scalar : a • x = m • 𝟙 A := by simp [x, smul_smul, hq, a, Nat.cast_smul_eq_nsmul]
  have eqcls : ((M.pull p.left).mul D).picClass = U.picClass := by
    simpa only [p,D,U,y,← scalar] using graph_generated_twist_class cube graph cls x
  have hgen : D.IsLinearSystem := by
    exact LineBundle.IsLinearSystem.pi fun _ ↦ (coords.isLinearSystem.pull x.left).mul (coords.isLinearSystem.pull y.left)
  have mw (z) : t (w z) = t z ≫ (m • 𝟙 A).left := by
    change (u.expMap (m • z)).left = (u.expMap z ≫ (m • 𝟙 A)).left
    simp only [comp_nsmul, Category.comp_id, map_nsmul]
  have coord' := (coords.pull w mw (fun l (hl : l ∈ Λ) ↦ nsmul_mem hl m)).pow d
  have coordU : HasThetaCoords u.lattice t U _ _ _ := lat ▸ coord'
  have bform : riemannForm (d • B.pullForm w) = (d*(m*(m*d))) • (fockForm (InfinitePlace E × Unit)).riemannForm := by
    have pull : B.pullForm w = (m*m) • B := by
      ext v z
      change B (m • v) (m • z) = ((m*m) • B) v z
      rw [map_nsmul]
      simp only [FunLike.coe_smul, Pi.smul_apply, map_nsmul, mul_smul]
    rw [pull, map_nsmul, map_nsmul, form, smul_smul, smul_smul]
    congr 1
    ring
  have range := thetaSpace_le_range_reference_pull cube u lat hd hm hd cls coordU bform
  have point (z) : t (v z) = t z ≫ p.left := by
    change (u.expMap (d • cmActionFock E Unit q z)).left = (u.expMap z ≫ (d • x)).left
    simp only [map_nsmul, cm, x, comp_nsmul, ModuleObj.comp_smul, Category.comp_id]
  have lands (z i) : LandsIn (t z) ((M.pull p.left).opens i) ↔ LandsIn (t (v z)) (M.opens i) := by
    rw [LineBundle.pull_opens, landsIn_preimage, point]
  obtain ⟨s, hs⟩ := exists_section_of_generated_twist u hgen coordU range eqcls
    (fun z i ↦ f (v z) i) (fun z i hi ↦ (analytic _ i ((lands z i).mp hi)).comp (v.analyticAt z))
    (fun z i j hi hj ↦ by
      change _ = M.transition i j _ (t z ≫ p.left) * _
      rw [← point]
      exact trans (v z) i j ((lands z i).mp hi) ((lands z j).mp hj))
    (fun l hl z i hi ↦ by
      rw [map_add]; exact per (v l) (nsmul_mem ((isHermitianAction_realLattice E Unit).map_mem q _ (lat ▸ hl)) d)
        _ _ ((lands z i).mp hi))
  have comp : g ≫ p = (d*m) • 𝟙 A := by
    have gx : g ≫ x = a • x := by
      simp only [x, g, ModuleObj.comp_smul, Category.comp_id, smul_smul, mul_comm q a]
    rw [show p = d • x from rfl, comp_nsmul, gx, scalar, smul_smul]
  have line : M.pull ((d*m) • 𝟙 A).left = (M.pull p.left).pull g.left := by rw [← comp, Over.comp_left, LineBundle.pull_comp]
  let s' := pullSections (RingHom.id ℂ) (by simp [g.w]) line s
  refine ⟨d*m, mul_ne_zero hd hm, s', fun z i hi ↦ ?_⟩
  let bz := cmActionFock E Unit a z
  have pointg : t bz = t z ≫ g.left := by simp [t,bz,g,cm,← Over.comp_left]
  have vz : v bz = (d*m) • z := by
    change d • (cmActionFock E Unit q (cmActionFock E Unit a z)) = _
    have hqa : q * a = m := (mul_comm _ _).trans hq
    have coe : (q : E) * (a : E) = m := by exact_mod_cast hqa
    ext i
    simp only [Pi.smul_apply, nsmul_eq_mul, cmActionFock_apply, Nat.cast_mul]
    rw [← mul_assoc (Φ i.1 (q : E)), ← map_mul, coe, map_natCast]
    simp [mul_assoc]
  change s.val i (.of ℂ) (t z ≫ g.left) = _
  rw [← pointg, ← vz]
  exact hs bz i ((lands bz i).mpr (vz.symm ▸ hi))

end ERH.VacuumDescent.CubicalFibreModel
