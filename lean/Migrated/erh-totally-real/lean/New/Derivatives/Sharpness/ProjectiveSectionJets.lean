import New.Derivatives.Sharpness.GradedQuotientSections
import Lib.Shimura.ThetaGroup

/-!
# First jets of a very ample line at the marked quotient point

A projective embedding distinguishes maps from the dual numbers. Consequently
the sections of its hyperplane line give every section on the marked first
infinitesimal neighbourhood, over the residue field itself.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open AlgebraicGeometry CategoryTheory IntegralSectionJets Variety
open TrivSqZeroExt

variable {σ k : Type} [Field k]

private lemma augment_scalar (a : k) :
    augment σ k 1 (algebraMap k (JetRing σ k 1) a) = a :=
  MvPolynomial.constantCoeff_C σ a

private lemma firstJet_mul_eq_zero {x y : JetRing σ k 1}
    (hx : augment σ k 1 x = 0) (hy : augment σ k 1 y = 0) : x*y = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  have mem (v : MvPolynomial σ k) (h : MvPolynomial.constantCoeff v = 0) :
      v ∈ MvPolynomial.idealOfVars σ k := by
    rw [← pow_one (MvPolynomial.idealOfVars σ k), MvPolynomial.mem_pow_idealOfVars_iff']
    intro a ha
    have := a.degree_eq_zero_iff.mp (Nat.lt_one_iff.mp ha)
    simpa only [this, MvPolynomial.constantCoeff_eq] using h
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
  exact Ideal.mul_mem_mul (mem f hx) (mem g hy)

/-- A functional vanishing on constants gives a scalar tangent direction
even when the residue field has positive characteristic. -/
private def firstJetDual (l : JetRing σ k 1 →ₗ[k] k) (h1 : l 1 = 0) :
    JetRing σ k 1 →ₐ[k] TrivSqZeroExt k k where
  toFun x := ⟨augment σ k 1 x, l x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero l)
  map_add' x y := TrivSqZeroExt.ext (map_add _ x y) (map_add l x y)
  map_one' := TrivSqZeroExt.ext (map_one _) h1
  map_mul' x y := by
    apply TrivSqZeroExt.ext (map_mul _ x y)
    let a := augment σ k 1 x
    let b := augment σ k 1 y
    let c := algebraMap k (JetRing σ k 1)
    have h := firstJet_mul_eq_zero (x := x - c a) (y := y - c b)
      (by rw [map_sub, augment_scalar, sub_self]) (by rw [map_sub, augment_scalar, sub_self])
    have decomp : x*y = a • y + b • x - (a*b) • (1 : JetRing σ k 1) := by
      simp only [Algebra.smul_def, map_mul, mul_one]
      dsimp only [c] at h
      linear_combination h
    change l (x*y) = a * l y + l x * b
    rw [decomp, map_sub, map_add, map_smul, map_smul, map_smul, h1]
    simp [mul_comm]
  commutes' a := by
    refine TrivSqZeroExt.ext ?_ ?_
    · exact augment_scalar (σ := σ) a
    change l (algebraMap k (JetRing σ k 1) a) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

/-- The projective coordinate sections give every first jet in a chart
containing the marked point, provided the first neighbourhood embeds into
the variety. -/
theorem sectionOnJet_surjective_of_projEmbedding {Q : Over (Spec (CommRingCat.of k))} {J : Type}
    (V : LineBundle Q.left J) (emb : V.IsProjEmbedding Q.hom) (j : J)
    (y : Over.mk (specMap (algebraMap k (JetRing σ k 1))) ⟶ Q) [Mono y.left]
    (hy : LandsIn y.left (V.opens j)) : Function.Surjective (sectionOnJet V j y) := by
  rw [← LinearMap.range_eq_top]
  by_contra bad
  obtain ⟨l, hn, hl⟩ := (LinearMap.range (sectionOnJet V j y)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr bad)
  have vanish (b : J) : l (V.transition j b _ y.left) = 0 :=
    hl ⟨coordSection emb.isLinearSystem b, rfl⟩
  have h1 : l 1 = 0 := by simpa only [V.transition_self _ _ _ hy] using vanish j
  let u := firstJetDual l h1
  let v := firstJetDual (0 : JetRing σ k 1 →ₗ[k] k) rfl
  have base (φ : JetRing σ k 1 →ₐ[k] TrivSqZeroExt k k) :
      (specMap φ.toRingHom ≫ y.left) ≫ Q.hom = specMap (algebraMap k (TrivSqZeroExt k k)) := by
    rw [Category.assoc, y.w]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext φ.commutes)
  have eqn : specMap u.toRingHom ≫ y.left = specMap v.toRingHom ≫ y.left := by
    apply emb.eq_of_transition_eq (hy.comp _) (hy.comp _) _ ((base u).trans (base v).symm)
    intro b
    rw [emb.isLinearSystem.isRegularOn_transition j b (CommRingCat.ofHom u.toRingHom) _ hy,
      emb.isLinearSystem.isRegularOn_transition j b (CommRingCat.ofHom v.toRingHom) _ hy]
    exact TrivSqZeroExt.ext rfl (vanish b)
  have maps : CommRingCat.ofHom u.toRingHom = CommRingCat.ofHom v.toRingHom := Spec.map_injective ((cancel_mono y.left).1 eqn)
  apply hn
  ext x
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom maps) x)


/-- Change of frame to any representative of the same Picard class preserves
surjectivity onto the whole first neighbourhood. -/
theorem sectionOnJet_surjective_of_veryAmpleClass {Q : Over (Spec (CommRingCat.of k))}
    {I J : Type} (L : LineBundle Q.left I) (V : LineBundle Q.left J)
    (hclass : L.picClass = V.picClass) (emb : V.IsProjEmbedding Q.hom) (i : I)
    (y : Over.mk (specMap (algebraMap k (JetRing σ k 1))) ⟶ Q) [Mono y.left]
    (hy : LandsIn y.left (L.opens i)) : Function.Surjective (sectionOnJet L i y) := by
  let ψ := CommRingCat.ofHom (augment σ k 1)
  have ext : IsSqZeroExt ψ :=
    ⟨fun a ↦ ⟨algebraMap k _ a, augment_scalar a⟩, firstJet_mul_eq_zero⟩
  obtain ⟨j, hj0⟩ := V.exists_landsIn (Spec.map ψ ≫ y.left)
  have hj := ext.landsIn_of_comp hj0
  obtain ⟨F, u, frame, read⟩ := exists_isSectionLift (𝟙 Q)
    (show L.picClass = V.picClass.pull (𝟙 Q.left) by simpa using hclass)
  have hj' : LandsIn (y.left ≫ 𝟙 _) (V.opens j) := by simpa using hj
  let a := u (i,j) _ y.left
  obtain ⟨a', ha⟩ : IsUnit a := frame.2 (i,j) _ y.left (landsIn_inf.mpr ⟨hy, hj'⟩)
  intro x
  obtain ⟨s, hs⟩ := sectionOnJet_surjective_of_projEmbedding V emb j y hj ((↑a'⁻¹) * x)
  refine ⟨F s, ?_⟩
  change (F s).val i _ y.left = x
  have r := read s i j _ y.left hy hj'
  change (F s).val i _ y.left = a * s.val j _ (y.left ≫ 𝟙 _) at r
  rw [Category.comp_id] at r
  change (F s).val i _ y.left = a * sectionOnJet V j y s at r
  rw [r, hs, ← ha, ← mul_assoc, Units.mul_inv, one_mul]


private theorem firstJet_fieldPoints {K : CommRingCat} [IsReduced K]
    {f g : Spec K ⟶ Spec (CommRingCat.of (JetRing σ k 1))}
    (h : f ≫ specMap (algebraMap k (JetRing σ k 1)) = g ≫ specMap (algebraMap k (JetRing σ k 1))) :
    f = g := by
  let u := Spec.preimage f
  let v := Spec.preimage g
  have base : CommRingCat.ofHom (algebraMap k (JetRing σ k 1)) ≫ u =
      CommRingCat.ofHom (algebraMap k (JetRing σ k 1)) ≫ v := by
    apply Spec.map_injective
    simpa only [u, v, Spec.map_comp, Spec.map_preimage, specMap] using h
  have scal (a : k) : u (algebraMap k (JetRing σ k 1) a) = v (algebraMap k (JetRing σ k 1) a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom base) a
  have finitePoint (b : CommRingCat.of (JetRing σ k 1) ⟶ K) (x : JetRing σ k 1) :
      b x = b (algebraMap k _ (augment σ k 1 x)) := by
    let y := x - algebraMap k (JetRing σ k 1) (augment σ k 1 x)
    have hy : augment σ k 1 y = 0 := by simp [y, augment_scalar]
    have hh : b.hom y * b.hom y = 0 :=
      (b.hom.map_mul' y y).symm.trans ((congrArg b.hom (firstJet_mul_eq_zero hy hy)).trans b.hom.map_zero')
    have hz : b.hom y = 0 := (IsNilpotent.eq_zero ⟨2, by simpa [pow_two] using hh⟩)
    exact sub_eq_zero.mp ((map_sub b.hom x _).symm.trans hz)
  have eqn : u = v := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x ↦ (finitePoint u x).trans ((scal _).trans (finitePoint v x).symm)
  simpa only [u, v, Spec.map_preimage] using congrArg Spec.map eqn

/-- An embedded first neighbourhood over its residue field stays embedded
after an étale isogeny. Its two projections agree at each geometric point,
so their map into the kernel pair lands in the open diagonal. -/
theorem mono_firstJet_comp_etale {F Q : Over (Spec (CommRingCat.of k))}
    (y : Over.mk (specMap (algebraMap k (JetRing σ k 1))) ⟶ F) [Mono y.left]
    (q : F ⟶ Q) [Etale q.left] : Mono (y ≫ q).left := by
  constructor
  intro Z f g hfg
  let δ := Limits.pullback.diagonal q.left
  have h : (f ≫ y.left) ≫ q.left = (g ≫ y.left) ≫ q.left := by simpa only [Over.comp_left, Category.assoc] using hfg
  let t := Limits.pullback.lift (f ≫ y.left) (g ≫ y.left) h
  have inside : Set.range t ⊆ Set.range δ := by
    rintro _ ⟨r, rfl⟩
    let w := Z.fromSpecResidueField r
    have e : w ≫ f = w ≫ g := by
      apply firstJet_fieldPoints (K := Z.residueField r)
      have he := congrArg (fun v ↦ w ≫ v ≫ Q.hom) h
      simpa only [Category.assoc, Over.w, Over.mk_hom] using he
    have diag : w ≫ t = (w ≫ f ≫ y.left) ≫ δ := by
      apply Limits.pullback.hom_ext
      · simp [t, δ]
      · simpa only [t, δ, Category.assoc, Limits.pullback.lift_snd, Limits.pullback.diagonal_snd,
          Category.comp_id] using congrArg (· ≫ y.left) e.symm
    let o : Spec (Z.residueField r) := IsLocalRing.closedPoint (Z.residueField r)
    refine ⟨(w ≫ f ≫ y.left) o, ?_⟩
    change ((w ≫ f ≫ y.left) ≫ δ) o = t r
    rw [← diag]
    change t (w o) = t r
    exact congrArg t (Z.fromSpecResidueField_apply r o)
  let v := IsOpenImmersion.lift δ t inside
  have hv : v ≫ δ = t := IsOpenImmersion.lift_fac δ t inside
  apply (cancel_mono y.left).1
  have e₁ := congrArg (· ≫ Limits.pullback.fst q.left q.left) hv
  have e₂ := congrArg (· ≫ Limits.pullback.snd q.left q.left) hv
  exact (show f ≫ y.left = v from (by simpa [δ, t] using e₁.symm)).trans
    (show v = g ≫ y.left from (by simpa [δ, t] using e₂))

variable [Fintype σ] [DecidableEq σ]

/-- Very ampleness yields a section with unit constant and one section for
each prescribed cotangent coordinate. Their formal ratios have identity
Jacobian in the actual marked parameters. -/
theorem exists_marked_sections_of_veryAmpleClass {Q : Over (Spec (CommRingCat.of k))}
    {I J : Type} (L : LineBundle Q.left I) (V : LineBundle Q.left J)
    (hclass : L.picClass = V.picClass) (emb : V.IsProjEmbedding Q.hom) (i : I)
    (t : (d : ℕ) → Over.mk (specMap (algebraMap k (JetRing σ k d))) ⟶ Q)
    [Mono (t 1).left] (ht : ∀ d, LandsIn (t d).left (L.opens i))
    (step : ∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ k) (d+1)) ≫
      (t (d+1)).left = (t d).left) :
    let E := sectionExpansion L i t
    ∃ (u : L.H0 k) (s : σ → L.H0 k), MvPowerSeries.constantCoeff (E u) ≠ 0 ∧
      (∀ z, MvPowerSeries.constantCoeff (E (s z)) = 0) ∧
      IsUnit (Matrix.of fun z y ↦ MvPowerSeries.coeff (Finsupp.single y 1) (E (s z) * (E u)⁻¹)).det := by
  classical
  intro E
  let ev := seriesOnJet (σ := σ) (k := k) 1
  have surj := sectionOnJet_surjective_of_veryAmpleClass L V hclass emb i (t 1) (ht 1)
  obtain ⟨u, hu⟩ := surj 1
  choose s hs using fun i : σ ↦ surj (ev (MvPowerSeries.X i))
  have unit : ev (E u) = 1 := (seriesOnJet_sectionExpansion L i t ht step 1 u).trans hu
  have xs (i) : ev (E (s i)) = ev (MvPowerSeries.X i) :=
    (seriesOnJet_sectionExpansion L _ t ht step 1 _).trans (hs i)
  have coeffs {f g : MvPowerSeries σ k} (h : ev f = ev g) (a : σ →₀ ℕ) (ha : a.degree ≤ 1) :
      MvPowerSeries.coeff a f = MvPowerSeries.coeff a g := by
    exact congrFun ((jetRingCoeffs_seriesOnJet 1 f).symm.trans
      ((congrArg (jetRingCoeffs (σ := σ) (k := k) 1) h).trans (jetRingCoeffs_seriesOnJet 1 g))) ⟨a,ha⟩
  have h1 : MvPowerSeries.constantCoeff (E u) = 1 := by
    simpa only [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_one,
      ite_true] using coeffs (unit.trans (map_one ev).symm) 0 (by simp)
  have hi : ev (E u)⁻¹ = 1 := by
    have hh := congrArg ev (MvPowerSeries.mul_inv_cancel (E u) (by rw [h1]; exact one_ne_zero))
    simpa only [map_mul, unit, one_mul, map_one] using hh
  refine ⟨u, s, h1 ▸ one_ne_zero, fun z ↦ ?_, ?_⟩
  · simpa only [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_zero_X] using
      coeffs (xs z) 0 (by simp)
  · have hmat : (Matrix.of fun z y ↦ MvPowerSeries.coeff (Finsupp.single y 1) (E (s z) * (E u)⁻¹)) = 1 := by
      ext z y
      have e : ev (E (s z) * (E u)⁻¹) = ev (MvPowerSeries.X z) := by rw [map_mul, hi, mul_one, xs]
      change MvPowerSeries.coeff (Finsupp.single y 1) (E (s z) * (E u)⁻¹) = (1 : Matrix σ σ k) z y
      rw [coeffs e _ (by simp), MvPowerSeries.coeff_X, Matrix.one_apply]
      simp [Finsupp.single_eq_single_iff, eq_comm]
    rw [hmat, Matrix.det_one]
    exact isUnit_one


omit [Fintype σ] [DecidableEq σ] in
/-- A globally generated representative of the residual Picard class supplies
a section nonvanishing at the marked origin in the chosen frame. -/
theorem exists_nonvanishing_section_of_linearSystem {Q : Over (Spec (CommRingCat.of k))}
    {I J : Type} (L : LineBundle Q.left I) (V : LineBundle Q.left J)
    (hclass : L.picClass = V.picClass) (gen : V.IsLinearSystem) (i : I)
    (t : (d : ℕ) → Over.mk (specMap (algebraMap k (JetRing σ k d))) ⟶ Q)
    (ht : LandsIn (t 0).left (L.opens i)) :
    ∃ s : L.H0 k, MvPowerSeries.constantCoeff (sectionExpansion L i t s) ≠ 0 := by
  let ψ := CommRingCat.ofHom (augment σ k 0)
  let o := Spec.map ψ ≫ (t 0).left
  obtain ⟨j,hj⟩ := V.exists_landsIn o
  obtain ⟨F,u,frame,read⟩ := exists_isSectionLift (𝟙 Q)
    (show L.picClass = V.picClass.pull (𝟙 Q.left) by simpa using hclass)
  have hi : LandsIn o (L.opens i) := ht.comp _
  have hj' : LandsIn (o ≫ 𝟙 _) (V.opens j) := by simpa using hj
  let s := F (coordSection gen j)
  have val : s.val i _ o = u (i,j) _ o := by
    have h := read (coordSection gen j) i j _ o hi hj'
    change s.val i _ o = u (i,j) _ o * V.transition j j _ (o ≫ 𝟙 _) at h
    simpa only [Category.comp_id, V.transition_self _ _ _ hj, mul_one] using h
  have unit := frame.2 (i,j) _ o (landsIn_inf.mpr ⟨hi,hj'⟩)
  refine ⟨s, ?_⟩
  change IntegralSectionJets.coeff 0 (by simp) (sectionOnJet L i (t 0) s) ≠ 0
  have coeff (x : JetRing σ k 0) : IntegralSectionJets.coeff 0 (by simp) x = augment σ k 0 x := by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [coeff]
  change ψ (s.val i _ (t 0).left) ≠ 0
  rw [← s.prop.1.1 i ψ (t 0).left ht, show Spec.map ψ ≫ (t 0).left = o from rfl, val]
  exact unit.ne_zero

end New.LevelPrimeJetImage
