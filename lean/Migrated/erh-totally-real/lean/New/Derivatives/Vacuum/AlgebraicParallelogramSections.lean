import New.Derivatives.Vacuum.TraceOneThetaLine
import Lib.General.Geometry.EffectiveProjectiveTwist
import New.Derivatives.Vacuum.EffectiveCubicalReference
import New.Derivatives.Vacuum.ThetaTranslationDescent

/-! # Algebraizing analytic sections on the original parallelogram line

Use an auxiliary projective embedding to clear a rational trivialization of
the inverse square of the given line. Opposite translates generate the
square of the resulting effective twist. The parallelogram identity then
algebraizes the prescribed readings on the doubling cover. Descent of the
readings along that isogeny gives the section on the original line.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.ThetaTori Complex

namespace ERH.VacuumDescent.CubicalFibreModel

variable {V : Type} [FinComplexSpace V] {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  {I J : Type} {L : LineBundle A.left I} {H : LineBundle A.left J} [Finite J]

/-- On the doubling cover of a parallelogram line there is a generated
denominator whose product with the line is a positive auxiliary power. -/
private theorem exists_generated_doubling_twist (emb : H.IsProjEmbedding A.hom)
    (aux : H.picClass.ParallelogramLaw) (par : L.picClass.ParallelogramLaw) :
    ∃ (d : ℕ) (_ : d ≠ 0) (K : Type) (D : LineBundle A.left K), D.IsLinearSystem ∧
      ((L.pull (2 • 𝟙 A).left).mul D).picClass = (H.pow d).picClass := by
  obtain ⟨m, hm, K, N, cls, s, hs⟩ := exists_effective_projective_twist emb (L.pow 2).inv
  change N.picClass = -(L.pow 2).picClass + m • H.picClass at cls
  rw [LineBundle.picClass_pow] at cls
  have q : N.picClass.ParallelogramLaw := by
    intro T x y
    have h₁ := par x y
    have h₂ := aux x y
    simp only [cls, Pic.atPoint, map_add, map_neg, map_nsmul] at h₁ h₂ ⊢
    linear_combination (norm := module) m • h₂ - 2 • h₁
  obtain ⟨ι, _, v, sv, gen⟩ := generators_square_of_parallelogram q s hs
  obtain ⟨p, eqn, _⟩ := LineBundle.exists_picClass_eq_pull_hyperplane (𝟙 A.left) sv
    (fun i K _ t hi ↦ gen i K t (by simpa using hi))
  refine ⟨2*m, Nat.mul_ne_zero (by decide) hm.ne', ι, _, (ProjSpace.isLinearSystem_hyperplaneBundle.pull p), ?_⟩
  have dbl : (L.pull (2 • 𝟙 A).left).picClass = 4 • L.picClass := by
    simpa [Pic.pull_picClass] using (Variety.pull_nsmul_eq_sq_smul par 2)
  rw [LineBundle.picClass_mul, dbl, ← eqn, LineBundle.picClass_pow, LineBundle.picClass_pow, cls]
  module

variable (u : Uniformisation A V)
local notation "e" => atGeneric (O := ℂ) u.expMap

/-- Every holomorphic, periodic family satisfying the chart transitions of a
parallelogram line is an algebraic section on its own cover. The auxiliary
embedding may have any polarization. -/
theorem exists_section_of_analytic_parallelogram (emb : H.IsProjEmbedding A.hom) (aux : H.picClass.ParallelogramLaw)
    (par : L.picClass.ParallelogramLaw) (f : V → I → ℂ)
    (analytic : ∀ z i, LandsIn (e z) (L.opens i) → AnalyticAt ℂ (f · i) z)
    (trans : ∀ z i j, LandsIn (e z) (L.opens i) → LandsIn (e z) (L.opens j) →
      f z i = L.transition i j _ (e z) * f z j)
    (period : ∀ l ∈ u.lattice, ∀ z i, LandsIn (e z) (L.opens i) → f (z+l) i = f z i) :
    ∃ s : L.H0 ℂ, ∀ z i, LandsIn (e z) (L.opens i) → s.val i (.of ℂ) (e z) = f z i := by
  obtain ⟨d, hd, K, D, gen, cls⟩ := exists_generated_doubling_twist emb aux par
  obtain ⟨B, χ, a, coords, pos⟩ := u.appell_humbert emb aux
  let : IsPosRiemann (d • B) := pos.nsmul hd
  have upper : (H.pow d).picClass.ParallelogramLaw := by
    intro T x y
    have eqn := congrArg (d • ·) (aux x y)
    simpa only [LineBundle.picClass_pow, Pic.atPoint, map_nsmul, smul_add, smul_comm d (2 : ℕ)] using eqn
  have range := thetaSpace_le_range_of_parallelogram u (coords.pow d) upper
  let π := (2 : ℕ) • 𝟙 A
  have mult (z : V) : u.expMap z ≫ π = u.expMap ((2 : ℕ) • z) := by
    simp only [π, comp_nsmul, Category.comp_id, map_nsmul]
  have lands (z : V) (i : I) : LandsIn (e z) ((L.pull π.left).opens i) ↔ LandsIn (e ((2 : ℕ) • z)) (L.opens i) := by
    change LandsIn (u.expMap z).left (π.left ⁻¹ᵁ L.opens i) ↔ _
    rw [landsIn_preimage, ← Over.comp_left, mult]
    rfl
  have geo (z : V) : e z ≫ π.left = e ((2 : ℕ) • z) := congrArg CommaMorphism.left (mult z)
  let twice : V →L[ℂ] V := (2 : ℕ) • ContinuousLinearMap.id ℂ V
  obtain ⟨s, read⟩ := exists_section_of_generated_twist u gen (coords.pow d) range cls
    (fun z i ↦ f (twice z) i)
    (fun z i hi ↦ (analytic _ _ ((lands z i).mp hi)).comp (twice.analyticAt z)) (by
      intro z i j hi hj
      have ht := trans ((2 : ℕ) • z) i j ((lands z i).mp hi) ((lands z j).mp hj)
      change _ = L.transition i j _ (e z ≫ π.left) * _
      rw [geo]
      exact ht) (by
      intro l hl z i hi
      change f (2 • (z+l)) i = f ((2 : ℕ) • z) i
      simpa only [nsmul_add] using period (2 • l) (nsmul_mem hl 2) ((2 : ℕ) • z) i ((lands z i).mp hi))
  have : IsIsogeny π := isIsogeny_multiple_of_uniformisation u (m := 2) (by decide)
  obtain ⟨v, hv⟩ := exists_section_of_isogeny L π s (by
    intro i y w eq hi
    obtain ⟨a,rfl⟩ := u.surjective y
    obtain ⟨b,rfl⟩ := u.surjective w
    have he := (mult a).symm.trans (eq.trans (mult b))
    have ha : LandsIn (e ((2 : ℕ) • a)) (L.opens i) := by rw [← geo]; exact hi
    have hb : LandsIn (e ((2 : ℕ) • b)) (L.opens i) := (show e ((2 : ℕ) • a) = e ((2 : ℕ) • b) from congrArg CommaMorphism.left he) ▸ ha
    have delta : (2 : ℕ) • a - (2 : ℕ) • b ∈ u.lattice := (u.eq_zero_iff _).mpr (by rw [map_sub, he, sub_self])
    refine (read a i ((lands a i).mpr ha)).trans (Eq.trans ?_ (read b i ((lands b i).mpr hb)).symm)
    change f ((2 : ℕ) • a) i = f ((2 : ℕ) • b) i
    simpa only [add_sub_cancel] using period _ delta ((2 : ℕ) • b) i hb)
  refine ⟨v, fun z i hi ↦ ?_⟩
  let w := (2 : ℂ)⁻¹ • z
  have hw : 2 • w = z := by
    change (2 : ℕ) • ((2 : ℂ)⁻¹ • z) = z
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have h := hv i (CommRingCat.of ℂ) (u.expMap w).left
  rw [← Over.comp_left, mult, hw] at h
  exact h.trans ((read w i ((lands w i).mpr (hw ▸ hi))).trans (congrArg (f · i) hw))

open ERH.VacuumDescent.AppellHumbertLine in
/-- A periodic analytic frame of a parallelogram line descends to an
algebraic trivialization with its exact coefficients. Algebraize the two
reciprocal sections and test their product on the dense complex points. -/
theorem exists_frame_of_periodic_coverFrame
    (emb : H.IsProjEmbedding A.hom) (aux : H.picClass.ParallelogramLaw) (par : L.picClass.ParallelogramLaw)
    (F : CoverFrame e L) (per : ∀ l ∈ u.lattice, ∀ z i, LandsIn (e z) (L.opens i) →
      F.value (z+l) i = F.value z i) :
    ∃ s : L.H0 ℂ, L.IsFrame s.val ∧
      ∀ z i, LandsIn (e z) (L.opens i) → F.value z i * s.val i (.of ℂ) (e z) = 1 := by
  have dual : L.inv.picClass.ParallelogramLaw := by
    intro T x y
    have h := par x y
    simp only [show L.inv.picClass = -L.picClass from rfl, Pic.atPoint, map_neg] at h ⊢
    linear_combination (norm := module) -h
  obtain ⟨s, hs⟩ := exists_section_of_analytic_parallelogram u emb aux par
    (fun z i ↦ (F.value z i)⁻¹) (fun z i hi ↦ (F.analytic z i hi).inv (F.nonzero z i hi)) (by
      intro z i j hi hj
      apply (mul_left_cancel₀ (F.nonzero z i hi))
      rw [mul_inv_cancel₀ (F.nonzero z i hi), ← mul_assoc, F.transition z i j hi hj, mul_inv_cancel₀ (F.nonzero z j hj)])
    (fun l hl z i hi ↦ congrArg Inv.inv (per l hl z i hi))
  obtain ⟨t, ht⟩ := exists_section_of_analytic_parallelogram u emb aux dual F.value F.analytic
    (fun z i j hi hj ↦ (F.transition z j i hj hi).symm.trans (mul_comm ..)) per
  have read (z i) (hi : LandsIn (e z) (L.opens i)) : F.value z i * s.val i (.of ℂ) (e z) = 1 := by
    rw [hs z i hi, mul_inv_cancel₀ (F.nonzero z i hi)]
  refine ⟨s, ⟨s.prop.1, fun i B x hi ↦ ?_⟩, read⟩
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  have reg : (1 : PointFn A.left).IsRegularOn (L.opens i) := by intro R R' f x hx; simp
  have ht' : (t.val i).IsRegularOn (L.opens i) := t.prop.1.1 i
  have prod := sep.pointFn_ext ((ht'.mul (s.prop.1.1 i)).mono (le_inf le_rfl le_rfl)) reg
    (fun z hz ↦ by simpa only [Pi.mul_apply, ht z i hz, Pi.one_apply] using read z i hz) B x hi
  exact isUnit_iff_exists_inv.mpr ⟨t.val i B x, (mul_comm ..).trans prod⟩

open ERH.VacuumDescent.AppellHumbertLine in
/-- For parallelogram lines, an equality of factors on the occupied charts
gives an algebraic isomorphism identifying the actual frames, including
their normalization. No global section of either line is needed. -/
theorem exists_isomorphism_of_matching_coverFrames {K : Type} {M : LineBundle A.left K}
    (emb : H.IsProjEmbedding A.hom) (aux : H.picClass.ParallelogramLaw)
    (parL : L.picClass.ParallelogramLaw) (parM : M.picClass.ParallelogramLaw)
    (F : CoverFrame e L) (G : CoverFrame e M)
    (factor : ∀ l ∈ u.lattice, ∀ z i j, LandsIn (e z) (L.opens i) → LandsIn (e z) (M.opens j) →
      F.value (z+l) i * G.value z j = F.value z i * G.value (z+l) j) :
    ∃ w : I × K → PointFn A.left, (L.mul M.inv).IsFrame w ∧
      ∀ z i j, LandsIn (e z) (L.opens i) → LandsIn (e z) (M.opens j) →
        F.value z i * w (i,j) (.of ℂ) (e z) = G.value z j := by
  have law : (L.mul M.inv).picClass.ParallelogramLaw := by
    intro T x y
    have h := parL x y
    have g := parM x y
    simp only [LineBundle.picClass_mul, show M.inv.picClass = -M.picClass from rfl, Pic.atPoint, map_add, map_neg] at h g ⊢
    linear_combination (norm := module) h - g
  obtain ⟨s, frame, one⟩ := exists_frame_of_periodic_coverFrame u emb aux law (F.ratio G) (by
    rintro l hl z ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := landsIn_inf.mp hz
    have per : e (z+l) = e z := u.atGeneric_add_of_mem l hl z
    apply (div_eq_div_iff (G.nonzero _ _ (per ▸ hj)) (G.nonzero z j hj)).mpr
    exact factor l hl z i j hi hj)
  refine ⟨s.val, frame, fun z i j hi hj ↦ ?_⟩
  have h := one z (i,j) (landsIn_inf.mpr ⟨hi,hj⟩)
  change F.value z i / G.value z j * s.val (i,j) (.of ℂ) (e z) = 1 at h
  field_simp [G.nonzero z j hj] at h
  exact h

end ERH.VacuumDescent.CubicalFibreModel
