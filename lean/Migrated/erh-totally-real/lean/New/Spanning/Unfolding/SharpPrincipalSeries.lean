import New.Spanning.Unfolding.FillingAdmissible

namespace New.Filling.Fits

open NumberField MeasureTheory Real Finset
open scoped Classical ENNReal
open Subgroup

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}
  {ε : 𝔰.BesselIndex → ℤˣ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]
  {S : Filling E 𝔰} {V : Space E 𝔰.BesselIndex ε} {l : InfinitePlace E → HCParam ε}
  {kw : InfinitePlace E → ℕ → ℕ} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}

section Cutoff

/-- The full coordinate with its finite support, before multiplying by the real cutoff.
The sum over the arithmetic unipotent group computes this single coordinate. -/
private noncomputable def orbitValue (X : S.Fits V l kw Y η)
    (a : S.Classes × S.BesselCoord) (g : New.G E ε) : ℂ :=
  ∑' u : S.classUnipotent a.1, X.cutBessel a (X.ratEquiv u * g)

/-- Use the real cutoff selected by the family on the same full coordinate and finite coset. -/
noncomputable def cutBesselWith (X : S.Fits V l kw Y η)
    (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
    (a : S.Classes × S.BesselCoord) (g : New.G E ε) : ℂ :=
  (β a.1 (X.realHomeomorph g.1)).toReal •
    (if (S.classRep a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv g.2) ∈ S.principalLevel then
       S.besselFn .full (X.realHomeomorph g.1) a.2 else 0)

/-- The canonical partition recovers the original fitted coordinate pointwise. -/
theorem cutBesselWith_classCutoff (X : S.Fits V l kw Y η)
    (a : S.Classes × S.BesselCoord) (g : New.G E ε) :
    X.cutBesselWith S.classCutoff a g = X.cutBessel a g := by
  have h := X.cutBessel_ratEquiv_mul a g 1
  simp only [map_one, Subgroup.coe_one, one_mul] at h
  rw [h, cutBesselWith]
  split <;> simp

private theorem realChart_classUnipotent (X : S.Fits V l kw Y η) (c : S.Classes)
    (u : S.classUnipotent c) (x : New.G E ε) :
    X.realHomeomorph (X.ratEquiv u * x).1 = S.ratToInf u * X.realHomeomorph x.1 := by
  rw [X.realHomeomorph_mul, X.adelicEquiv_ratEquiv]
  rfl

private theorem orbitValue_mul (X : S.Fits V l kw Y η)
    (a : S.Classes × S.BesselCoord) (u : S.classUnipotent a.1) (x : New.G E ε) :
    X.orbitValue a (X.ratEquiv u * x) = X.orbitValue a x := by
  have h := (Equiv.mulRight u).tsum_eq
    (fun t : S.classUnipotent a.1 ↦ X.cutBessel a (X.ratEquiv t * x))
  change (∑' t : S.classUnipotent a.1, X.cutBessel a (X.ratEquiv (↑(t * u) : S.G E) * x)) = _ at h
  simpa only [orbitValue, Subgroup.coe_mul, map_mul, mul_assoc] using h

private theorem length_classUnipotent (X : S.Fits V l kw Y η) (c : S.Classes)
    (u : S.classUnipotent c) (x : New.G E ε) :
    S.scaledBesselLengthProd (X.realHomeomorph (X.ratEquiv u * x).1) =
      S.scaledBesselLengthProd (X.realHomeomorph x.1) := by
  rw [realChart_classUnipotent]
  obtain ⟨hu, -⟩ : u.val ∈ S.classUnipotent c := u.property
  unfold scaledBesselLengthProd
  refine prod_congr rfl fun v _ ↦ ?_
  simp only [Pi.mul_apply, scaledBesselLength,
    besselLength_besselS_mul (mem_partialUnitriangularGroup_of_mem_besselU (hu.ratToInf_mem_agreeWithOneOn v))]

variable [LocallyUnramifiedCM E]

private theorem cutBesselWith_on_orbit (X : S.Fits V l kw Y η) [S.IsAdmissible]
    (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
    (a : S.Classes × S.BesselCoord) (u : S.classUnipotent a.1) (x : New.G E ε) :
    X.cutBesselWith β a (X.ratEquiv u * x) =
      (β a.1 (S.ratToInf u * X.realHomeomorph x.1)).toReal • X.orbitValue a x := by
  rw [cutBesselWith, ← X.tsum_cutBessel_classUnipotent]
  change _ • X.orbitValue a _ = _
  rw [orbitValue_mul, realChart_classUnipotent]

private theorem eNorm_cutoff_smul {t : ℝ≥0∞} (h : t ≠ ∞) (z : ℂ) : ‖t.toReal • z‖ₑ = t * ‖z‖ₑ := by
  lift t to NNReal using h
  simp [eNorm_eq_nnNorm, Complex.nnNorm_real]

/-- Changing a nonnegative cutoff of orbit sum one preserves the entire coordinate norm
sum, even with a weight constant on the real unipotent orbits. -/
theorem tsum_weight_cutBesselWith_eq (X : S.Fits V l kw Y η) [S.IsAdmissible]
    (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
    (hβ : ∀ c y, ∑' u : S.classUnipotent c, β c (S.ratToInf u * y) = 1)
    (a : S.Classes × S.BesselCoord) (W : New.G E ε → ℝ≥0∞)
    (hW : ∀ (u : S.classUnipotent a.1) x, W (X.ratEquiv u * x) = W x)
    (g : New.G E ε) :
    ∑' γ : V.Γ, W (γ * g) * ‖X.cutBesselWith β a (γ * g)‖ₑ =
      ∑' γ : V.Γ, W (γ * g) * ‖X.cutBessel a (γ * g)‖ₑ := by
  let e := (cosetProdEquiv (S.classUnipotent a.1)).trans X.ratEquiv.toEquiv
  have hfibre (b : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
      (hb : ∀ c y, ∑' u : S.classUnipotent c, b c (S.ratToInf u * y) = 1)
      (x : New.G E ε) :
      ∑' u : S.classUnipotent a.1, W (X.ratEquiv u * x) * ‖X.cutBesselWith b a (X.ratEquiv u * x)‖ₑ =
        W x * ‖X.orbitValue a x‖ₑ := by
    have hfin (u : S.classUnipotent a.1) :
        b a.1 (S.ratToInf u * X.realHomeomorph x.1) ≠ ∞ :=
      ((le_tsum (fun t : S.classUnipotent a.1 ↦ b a.1 (S.ratToInf t * X.realHomeomorph x.1)) u).trans_lt
        ((hb _ _).trans_lt ENNReal.one_lt_top)).ne
    simp only [hW, cutBesselWith_on_orbit, eNorm_cutoff_smul (hfin _), ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right, hb, one_mul]
  have hsum (b : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
      (hb : ∀ c y, ∑' u : S.classUnipotent c, b c (S.ratToInf u * y) = 1) :
      ∑' γ : V.Γ, W (γ * g) * ‖X.cutBesselWith b a (γ * g)‖ₑ =
        ∑' q : S.G E ⧸ S.classUnipotent a.1,
          W (X.ratEquiv q.out⁻¹ * g) * ‖X.orbitValue a (X.ratEquiv q.out⁻¹ * g)‖ₑ := by
    rw [← e.tsum_eq, tsum_prod']
    exact tsum_congr fun q ↦ by simpa [e, mul_assoc] using hfibre b hb (X.ratEquiv q.out⁻¹ * g)
  simpa only [cutBesselWith_classCutoff] using
    (hsum β hβ).trans (hsum S.classCutoff S.tsum_classCutoff_eq_one).symm

private theorem hasSum_cutBesselWith (X : S.Fits V l kw Y η) [S.IsAdmissible]
    (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
    (hβ : ∀ c y, ∑' u : S.classUnipotent c, β c (S.ratToInf u * y) = 1)
    (a : S.Classes × S.BesselCoord) (g : New.G E ε) :
    HasSum (fun γ : V.Γ ↦ X.cutBesselWith β a (γ * g)) (∑' γ : V.Γ, X.cutBessel a (γ * g)) := by
  let e := (cosetProdEquiv (S.classUnipotent a.1)).trans X.ratEquiv.toEquiv
  obtain ⟨C, hC⟩ := X.exists_tsum_enorm_cutBessel_le a
  have hsum (b : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
      (hb : ∀ c y, ∑' u : S.classUnipotent c, b c (S.ratToInf u * y) = 1) :
      Summable (fun γ : V.Γ ↦ X.cutBesselWith b a (γ * g)) := by
    apply Summable.of_eNorm
    have h := X.tsum_weight_cutBesselWith_eq b hb a (fun _ ↦ 1) (fun _ _ ↦ rfl) g
    simp only [one_mul] at h
    exact (h.trans_lt ((hC g).trans_lt ENNReal.coe_lt_top)).ne
  have hgroup (b : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
      (hb : ∀ c y, ∑' u : S.classUnipotent c, b c (S.ratToInf u * y) = 1) :
      ∑' γ : V.Γ, X.cutBesselWith b a (γ * g) =
        ∑' q : S.G E ⧸ S.classUnipotent a.1, X.orbitValue a (X.ratEquiv q.out⁻¹ * g) := by
    rw [← e.tsum_eq]
    apply (e.summable_iff.2 (hsum b hb)).tsum_prod.trans
    refine tsum_congr fun q ↦ ?_
    simpa [e, mul_assoc, cutBesselWith_on_orbit] using tsum_toReal_smul_of_tsum_eq_one
      (hb a.1 (X.realHomeomorph (X.ratEquiv q.out⁻¹ * g).1)) (X.orbitValue a (X.ratEquiv q.out⁻¹ * g))
  apply (hsum β hβ).hasSum_iff.2
  simpa only [cutBesselWith_classCutoff] using
    (hgroup β hβ).trans (hgroup S.classCutoff S.tsum_classCutoff_eq_one).symm

/-- A measurable partition of unity gives an integrable full-group test against any form. -/
theorem integrable_mul_cutBesselWith (X : S.Fits V l kw Y η) [S.IsAdmissible]
    (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
    (hβ : ∀ c y, ∑' u : S.classUnipotent c, β c (S.ratToInf u * y) = 1)
    (hβm : ∀ c, Measurable (β c)) (a : S.Classes × S.BesselCoord)
    {e : GInf E ε → ℂ} {z : New.G E ε → ℂ} (hz : V.IsForm e z) :
    Integrable (fun g : New.G E ε ↦ z g * X.cutBesselWith β a g) := by
  have hcut : Measurable (X.cutBesselWith β a) := by
    change Measurable (fun g : New.G E ε ↦ X.cutBesselWith β a g)
    simp only [cutBesselWith, ← X.tsum_cutBessel_classUnipotent]
    fun_prop (disch := exact hβm _)
  have h_int : Integrable (X.cutBesselWith β a) := by
    refine ⟨hcut.aestronglyMeasurable, ?_⟩
    calc ∫⁻ g, ‖X.cutBesselWith β a g‖ₑ
      _ = ∫⁻ g, ∫⁻ γ : V.Γ, ‖X.cutBesselWith β a (γ • g)‖ₑ ∂.count ∂V.quotMeasure :=
        (lintegral_orbitMeasure_lintegral hcut.eNorm).symm
      _ < ⊤ := by
        simp_rw [lintegral_count]
        obtain ⟨M, hM⟩ := X.exists_tsum_enorm_cutBessel_le a
        apply IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _ ⟨M, fun g ↦ ?_⟩
        have h := X.tsum_weight_cutBesselWith_eq β hβ a (fun _ ↦ 1) (fun _ _ ↦ rfl) g
        simp only [one_mul] at h
        exact h.trans_le (hM g)
  simpa only [mul_comm, id] using hz.isBoundedMeasurable.integrable_mul_comp h_int id

/-- The full-group integral against a test form is unchanged by any measurable normalized
cutoff on the class orbits. -/
theorem integral_mul_cutBesselWith_eq (X : S.Fits V l kw Y η) [S.IsAdmissible]
    (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
    (hβ : ∀ c y, ∑' u : S.classUnipotent c, β c (S.ratToInf u * y) = 1)
    (hβm : ∀ c, Measurable (β c)) (a : S.Classes × S.BesselCoord)
    {e : GInf E ε → ℂ} {z : New.G E ε → ℂ} (hz : V.IsForm e z) :
    ∫ g : New.G E ε, z g * X.cutBesselWith β a g = ∫ g : New.G E ε, z g * X.cutBessel a g := by
  rw [← integral_quotMeasure_tsum_eq V.Γ (X.integrable_mul_cutBesselWith β hβ hβm a hz),
    ← X.integral_mul_tsum_cutBessel a hz]
  apply integral_congr_ae
  refine .of_forall fun g ↦ ?_
  have hi (γ : V.Γ) : z (γ * g) = z g := hz.rat_mul _ γ.property g
  simpa only [hi, tsum_mul_left] using
    congrArg (z g * ·) (X.hasSum_cutBesselWith β hβ a g).tsum_eq

/-- Every nonnegative partition of unity along the real class lattice produces the same
principal form. One length-tail constant works for all such cutoffs together. -/
theorem exists_principalSeries_allCutoffs (X : S.Fits V l kw Y η) [S.IsAdmissible]
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    ∃ M : NNReal, ∀ β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞,
      (∀ c y, ∑' u : S.classUnipotent c, β c (S.ratToInf u * y) = 1) →
      ∀ g : New.G E ε, let F := fun γ : V.Γ ↦ ∑ a, φ a * X.cutBesselWith β a (γ * g)
        (Summable (fun γ ↦ ‖F γ‖) ∧ HasSum F ((X.poincareMap φ : V.Form (typeKernel l ε)) g)) ∧
        ∀ B : ℝ, ENNReal.ofReal B ^ (2 * (𝔰.r ^ 3 * Core.numInfPlaces E)) *
          (∑' γ : V.Γ, if B ≤ S.scaledBesselLengthProd (X.realHomeomorph (γ * g).1) then
            ‖F γ‖ₑ else 0) ≤ (M : ℝ≥0∞) := by
  choose C hC using fun a : S.Classes × S.BesselCoord ↦ X.exists_tsum_lengthMoment_cutBessel_le a
  let M : ℝ≥0∞ := ∑ a, ‖φ a‖ₑ * C a
  have hM : M ≠ ∞ := ENNReal.sum_ne_top.2 fun a _ ↦ ENNReal.mul_ne_top eNorm_ne_top ENNReal.coe_ne_top
  refine ⟨M.toNNReal, fun β hβ g ↦ ?_⟩
  have hsum := hasSum_sum (s := univ) fun a _ ↦ (X.hasSum_cutBesselWith β hβ a g).mul_left (φ a)
  refine ⟨⟨hsum.summable.norm, ?_⟩, fun B ↦ ?_⟩
  · simpa only [X.coe_poincareMap, poincareSeries] using hsum
  · rw [ENNReal.coe_toNNReal hM]
    refine principalSeries_tail_sum_le _ _ (fun a ↦ φ a) C _ B (fun a ↦ ?_)
    have h := X.tsum_weight_cutBesselWith_eq β hβ a
      (fun x ↦ ENNReal.ofReal (S.scaledBesselLengthProd (X.realHomeomorph x.1)) ^
        (2 * (𝔰.r ^ 3 * Core.numInfPlaces E)))
      (fun u x ↦ by rw [X.length_classUnipotent a.1 u x]) g
    exact h.trans_le (hC a g)

end Cutoff

section Window

variable [WeilData E]
variable (X : S.Fits V l kw Y η)
    {C K D₀ A ν u : ℝ} (hC : 0 ≤ C) (hK : 2 ≤ K) (hA : 0 < A) (hν : 0 ≤ ν)
    (hu : sharpSeriesThreshold C K D₀ A ν ≤ u)
    (n : ℕ) (hn : 1 ≤ n) (hnU : (n : ℝ) ≤ D₀ * exp (ν * u))
    (hround : (K * exp (C * √(u * log u)) * u) ^ 6 ≤ log S.b)
    (hskew : ∀ v : InfinitePlace E, n / A ≤ ‖Φ v S.deltaE‖ ∧ ‖Φ v S.deltaE‖ ≤ A * n)
    (h_source : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (h_surj : Function.Surjective S.reduction)
    (h_N : (S.N : ℝ) ≤ S.b ^ (60 * 𝔰.n))
    (h_coord : (Fintype.card S.BesselCoord : ℝ) ≤ S.b ^ (2 * 𝔰.k * Core.numInfPlaces E))
    (h_dim : 0 < S.sourceDim)
    (h_index : ((S.N ^ 𝔰.k - 1 : ℕ) : ℝ) ^ Core.numInfPlaces E ≤
      (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ))
    (h_moment : S.mainSecondMoment / S.identitySecondMoment ∈
      Set.Icc (S.b ^ (11 * (𝔰.k * Core.numInfPlaces E))) ((S.M / S.b ^ 6) ^ (𝔰.k * Core.numInfPlaces E)))
    (h_mass : ((𝔰.r - 𝔰.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ 𝔰.ϱ) +
      2 * (Core.numInfPlaces E * (2 / (S.N : ℝ))) ≤ 2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2))
    (h_inv : S.defectIdele⁻¹.val ∈ Ô E)

include hC hK hA hν hu hn hnU hround hskew h_source h_surj h_N h_coord h_dim h_index h_moment h_mass h_inv
/-- The window and the finite record give admissibility of this very signed filling.
Inverse integrality supplies the denominator bound. -/
theorem _root_.New.Filling.isAdmissible_of_sharpSeriesWindow : S.IsAdmissible := by
  obtain ⟨hd, hm, hM⟩ := sharpSeries_realBounds hC hK hA hν hu n hn hnU hround hskew
  exact IsAdmissible.of_momentRatio_mem_Icc S h_source h_surj hd hm hM h_N h_coord h_dim
    h_index h_moment h_mass (S.defectDenNorm_le_of_inv_mem_Ô h_inv hm)

/-- On a fitted sharp divisor stage, the signed skew estimate, the conductor window and the
finite moment, index and mass data give absolute convergence to a principal form. The
radius bound is uniform over adelic points, and the last identity unfolds against any test
form. The source coordinates may already include the central translate and volume factor. -/
theorem exists_principalSeries_of_window
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    let F := fun (g : New.G E ε) (γ : V.Γ) ↦ ∑ a, φ a * X.cutBessel a (γ * g)
    ∃ (y : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel) (M : NNReal),
      (∀ g, Summable (fun γ ↦ ‖F g γ‖) ∧ HasSum (F g) ((y : V.Form (typeKernel l ε)) g)) ∧
      (∀ (g : New.G E ε) (B : ℝ), ENNReal.ofReal B ^ (2 * (𝔰.r ^ 3 * Core.numInfPlaces E)) *
        (∑' γ : V.Γ, if B ≤ S.scaledBesselLengthProd (X.realHomeomorph (γ * g).1) then
          ‖F g γ‖ₑ else 0) ≤ (M : ℝ≥0∞)) ∧
      ∀ {e : GInf E ε → ℂ} {z : New.G E ε → ℂ}, V.IsForm e z →
        Integrable (fun g ↦ z g * y.val g) V.Γ.quotMeasure ∧
        ∫ g, z g * y.val g ∂V.Γ.quotMeasure =
          ∑ a, φ a * ∫ g : New.G E ε, z g * X.cutBessel a g := by
  let _ := isAdmissible_of_sharpSeriesWindow hC hK hA hν hu n hn hnU hround hskew
    h_source h_surj h_N h_coord h_dim h_index h_moment h_mass h_inv
  obtain ⟨M, htail⟩ := X.exists_principalSeries_tail_le φ
  refine ⟨X.poincareMap φ, M, X.hasSum_principalSeries φ, htail, fun hz ↦ ?_⟩
  simpa only [X.coe_poincareMap] using X.integrable_and_integral_mul_poincareSeries φ hz

/-- At the same threshold, one principal form and one tail constant work for every choice
of nonnegative unipotent class cutoffs whose orbit sums are one. The Petersson integral of
the common form unfolds using any such measurable cutoff. -/
theorem exists_principalSeries_allCutoffs_of_window
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    ∃ (y : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel) (M : NNReal),
      (∀ β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞,
        (∀ c z, ∑' u : S.classUnipotent c, β c (S.ratToInf u * z) = 1) →
        ∀ g : New.G E ε, let F := fun γ : V.Γ ↦ ∑ a, φ a * X.cutBesselWith β a (γ * g)
          (Summable (fun γ ↦ ‖F γ‖) ∧ HasSum F ((y : V.Form (typeKernel l ε)) g)) ∧
          ∀ B : ℝ, ENNReal.ofReal B ^ (2 * (𝔰.r ^ 3 * Core.numInfPlaces E)) *
            (∑' γ : V.Γ, if B ≤ S.scaledBesselLengthProd (X.realHomeomorph (γ * g).1) then
              ‖F γ‖ₑ else 0) ≤ (M : ℝ≥0∞)) ∧
      ∀ (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞),
        (∀ c z, ∑' u : S.classUnipotent c, β c (S.ratToInf u * z) = 1) →
        (∀ c, Measurable (β c)) → ∀ {e : GInf E ε → ℂ} {z : New.G E ε → ℂ}, V.IsForm e z →
        Integrable (fun g ↦ z g * y.val g) V.Γ.quotMeasure ∧
        ∫ g, z g * y.val g ∂V.Γ.quotMeasure =
          ∑ a, φ a * ∫ g : New.G E ε, z g * X.cutBesselWith β a g := by
  let _ := isAdmissible_of_sharpSeriesWindow hC hK hA hν hu n hn hnU hround hskew
    h_source h_surj h_N h_coord h_dim h_index h_moment h_mass h_inv
  obtain ⟨M, h⟩ := X.exists_principalSeries_allCutoffs φ
  refine ⟨X.poincareMap φ, M, h, fun β hβ hβm _ _ hz ↦ ?_⟩
  simpa only [X.coe_poincareMap, X.integral_mul_cutBesselWith_eq β hβ hβm _ hz] using
    X.integrable_and_integral_mul_poincareSeries φ hz

end Window

end New.Filling.Fits
