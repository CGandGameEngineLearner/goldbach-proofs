import New.Derivatives.Field.HalfIdealBase
import New.Derivatives.Vacuum.CubicalSteinitz
import New.Derivatives.Vacuum.CubicalVacuumMean
import New.Derivatives.Vacuum.SpecialFibreThetaAction

/-! # The degree of the integral theta section line in a primitive section -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {L : Type} [Field L] [NumberField L] {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}

/-- A nonzero value on the geometric fibre detects the scalar of any integral multiple
of a section, at the particular embedding of the coefficient ring. -/
private theorem norm_coefficient_eq_one (ι : L →ₐ[ℚ] ℂ) (b : M.line.H0 (𝓞 L)) (a : 𝓞 L)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (h : M.NonzeroOnSpecialFibre ι.toRingHom (a • b).val p) :
    ‖ιₚ (ι (a : L))‖ = 1 := by
  obtain ⟨x, i, hx, -, hn⟩ := h
  change (Spec.preimage (x ≫ M.group.hom)).hom a * b.val i _ x ≠ 0 at hn
  rw [hx] at hn
  let f := (ι.toRingHom.comp (algebraMap (𝓞 L) L)).codRestrict embValRing.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp ι.toRingHom))
  have hres : IsLocalRing.residue embValRing (f a) ≠ 0 := by
    have := left_ne_zero_of_mul hn
    simpa only [integralBase, specMap, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, f] using this
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hres
  let g : embValRing →+* valRingCp p :=
    (ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun z ↦ z.property
  exact isUnit_integer_iff_norm_eq_one.mp (hu.map g)

/-- On the principalized degree-one pushforward, a section nonzero on every
geometric fibre differs from any chosen basis by a single global integral unit. -/
theorem exists_unit_smul_basis_of_nonzeroOnSpecialFibre (ι : L →ₐ[ℚ] ℂ)
    (b : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L))) (S : M.line.H0 (𝓞 L))
    (h : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], M.NonzeroOnSpecialFibre ι.toRingHom S.val p) :
    ∃ u : (𝓞 L)ˣ, S = (u : 𝓞 L) • b () := by
  let a := b.repr S ()
  have hS : a • b () = S := by simpa [a] using b.sum_repr S
  let e := ι.equivFieldRange
  let : NumberField ι.fieldRange :=
    { to_charZero := inferInstance, to_finiteDimensional := e.toLinearEquiv.finiteDimensional }
  obtain ⟨u, hu⟩ := New.isUnit_ringOfIntegers_of_forall_padicPlace_norm_eq_one
    (F := ι.fieldRange) (u := e (a : L))
    (fun p _ _ ↦ norm_coefficient_eq_one ι (b ()) a p (hS.symm ▸ h p))
  let eO := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  have hua : (u : 𝓞 ι.fieldRange) = eO a := Subtype.ext hu
  have ha : IsUnit a := by simpa using (hua ▸ u.isUnit : IsUnit (eO a)).map eO.symm.toMonoidHom
  obtain ⟨v, hv⟩ := ha
  exact ⟨v, hv.symm ▸ hS.symm⟩

/-- The integral section represented by the given cubical chart coefficients. On
every chart point this is exactly the original reading. -/
def integralSection {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) : M.line.H0 (𝓞 L) := by
  let t (i : M.chart) (A : CommRingCat) (x : Spec A ⟶ M.X) : A :=
    if LandsIn x (M.line.opens i) then S i A x else 0
  refine ⟨t, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i A B f x hx
    simpa only [t, ite_eq_left hx, ite_eq_left (hx.comp _)] using hS.1 i f x hx
  · intro i j A x hi hj
    simpa only [t, ite_eq_left hi, ite_eq_left hj] using hS.2 i j A x hi hj
  · intro i A x hx
    exact ite_eq_right hx

/-- A frame and its archimedean lengths specify a metric on the rank-one
pushforward of the cubical line. The frame may be any integral basis after
principalizing the pushforward. -/
structure SectionLineMetric (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))) where
  basis : Module.Basis Unit (𝓞 L) (M.line.H0 (𝓞 L))
  logFrameNorm : InfinitePlace L → ℝ

/-- The logarithm of the norm in the chosen integral frame, evaluated on a
nonzero section. The chart coordinates determine the section in the pushforward. -/
def SectionLineMetric.logNorm (m : SectionLineMetric M) {S : M.chart → PointFn M.X}
    (hS : M.line.IsSection S) (w : InfinitePlace L) : ℝ :=
  Real.log (w ((m.basis.repr (integralSection hS) () : 𝓞 L) : L)) + m.logFrameNorm w

/-- Since the reference frame generates the integral pushforward, its finite
index is one. The normalized Arakelov degree is its negative mean log norm. -/
def SectionLineMetric.normalizedDegree (m : SectionLineMetric M) : ℝ :=
  -(∑ w : InfinitePlace L, (w.mult : ℝ) * m.logFrameNorm w) / Module.finrank ℚ L

/-- The finite-content term of a primitive cubical section is zero. Consequently
its weighted mean log norm computes the degree in any integral frame. -/
theorem SectionLineMetric.mean_logNorm_eq_neg_degree (m : SectionLineMetric M)
    (ι : L →ₐ[ℚ] ℂ) {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (h : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], M.NonzeroOnSpecialFibre ι.toRingHom S p) :
    (∑ w : InfinitePlace L, (w.mult : ℝ) * m.logNorm hS w) / Module.finrank ℚ L =
      -m.normalizedDegree := by
  have hred (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      M.NonzeroOnSpecialFibre ι.toRingHom (integralSection hS).val p := by
    obtain ⟨x, i, hx, hi, hn⟩ := h p
    exact ⟨x, i, hx, hi, by simpa [integralSection, hi] using hn⟩
  obtain ⟨u, hu⟩ := exists_unit_smul_basis_of_nonzeroOnSpecialFibre ι m.basis _ hred
  have hcoeff : m.basis.repr (integralSection hS) () = (u : 𝓞 L) := by simp [hu]
  simp only [SectionLineMetric.logNorm, hcoeff, mul_add, Finset.sum_add_distrib,
    sum_mult_mul_log_unit_eq_zero, zero_add, SectionLineMetric.normalizedDegree, neg_div, neg_neg]

/-- The intrinsic integral content of a section is the ideal of its scalar
evaluations against the dual of the section module. -/
def sectionContent {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) : Ideal (𝓞 L) :=
  Ideal.span (Set.range (fun f : M.line.H0 (𝓞 L) →ₗ[𝓞 L] 𝓞 L ↦ f (integralSection hS)))

/-- The integral content is the unit ideal as soon as the section survives on
every geometric special fibre of a principalized section line. -/
theorem sectionContent_eq_top (m : SectionLineMetric M) (ι : L →ₐ[ℚ] ℂ)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (h : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], M.NonzeroOnSpecialFibre ι.toRingHom S p) :
    sectionContent hS = ⊤ := by
  obtain ⟨u, hu⟩ := exists_unit_smul_basis_of_nonzeroOnSpecialFibre ι m.basis (integralSection hS)
    (fun p _ _ ↦ by
      obtain ⟨x, i, hx, hi, hn⟩ := h p
      exact ⟨x, i, hx, hi, by simpa [integralSection, hi] using hn⟩)
  have hmem : m.basis.coord () (integralSection hS) ∈ sectionContent hS :=
    Ideal.subset_span ⟨m.basis.coord (), rfl⟩
  apply Ideal.eq_top_of_isUnit_mem _ hmem
  simp [hu, Module.Basis.coord_apply]

open New.Space
open scoped nonZeroDivisors
variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k}

/-- Physical data on the specific model scalar and field used at the endpoint.
The torsion chart compares the prescribed section with `T.F_vac`; the content
identification evaluates the dual of the same integral section module.
The remaining quantitative inputs are the degree of the metrized line
and the pointwise Gaussian estimate in this metric. -/
structure ThetaModelSection (P : Parameters k) (s : ℕ) (T : ERH.ThetaModel P s)
    (H : SerreTensorHeight P.F) where
  model : CubicalFibreModel (Spec (CommRingCat.of (𝓞 T.K)))
  S : model.chart → PointFn model.X
  section_mem : model.line.IsSection S
  chart : SignedCharts T.K.val.toRingHom model (P.E s)
  vacuum_eq : chart.sectionFunction S = T.F_vac
  theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
    Nonempty ((chart.torsionCharts section_mem).ReducedThetaStructure q (if q = 2 then 3 else 2))
  parallelogram : model.line.picClass.ParallelogramLaw
  primitive : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
    reducedPowerSection (σ := T.K.val.toRingHom) (M := model) (p := q) (N := 1) section_mem ≠ 0
  metric : SectionLineMetric model
  content : T.v = (sectionContent section_mem : FractionalIdeal (𝓞 T.K)⁰ T.K)
  degree : -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
    (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤ metric.normalizedDegree
  arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s), ‖σ (ratShift γ T.F_vac 0)‖ ≤
    Real.exp (metric.logNorm section_mem (InfinitePlace.mk (σ.toRingHom.comp T.K.val.toRingHom)) +
      ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))

private theorem ThetaModelSection.action {s : ℕ} {T : ERH.ThetaModel P s} {H : SerreTensorHeight P.F}
    (D : ThetaModelSection P s T H) (q : ℕ) [Fact q.Prime] [PadicPlace q] :
    Nonempty ((D.chart.torsionCharts D.section_mem).ResidueAction q (if q = 2 then 3 else 2)) :=
  ⟨(D.theta q).some.ofNonzeroReduction D.section_mem D.parallelogram (by split <;> decide) (D.primitive q)⟩

private theorem ThetaModelSection.survives {s : ℕ} {T : ERH.ThetaModel P s} {H : SerreTensorHeight P.F}
    (D : ThetaModelSection P s T H) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    D.model.NonzeroOnSpecialFibre T.K.val.toRingHom D.S p :=
  (D.chart.torsionCharts D.section_mem).nonzeroOnSpecialFibre D.section_mem (D.action p).some (by split <;> decide)

/-- The section content field of the given theta model is one. -/
theorem ThetaModelSection.content_eq_one {s : ℕ} {T : ERH.ThetaModel P s} {H : SerreTensorHeight P.F}
    (D : ThetaModelSection P s T H) : T.v = 1 := by
  rw [D.content, sectionContent_eq_top D.metric T.K.val D.section_mem D.survives]
  exact FractionalIdeal.coeIdeal_top (nonZeroDivisors (𝓞 T.K))

/-- Both vacuum inputs of `ERH.main_of_thetaModel` on the specified family,
without identifying its scalar with a classically chosen balanced scalar. -/
theorem primitive_and_vacuumMeanBound_of_sectionLineMetric
    (T : ∀ s, ERH.ThetaModel P s)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → SerreTensorHeight P.F)
    (Y : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (D : ∀ s, ThetaModelSection P s (T s) (H P.vacuumBottomCMType)) :
    (∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (T s).F_vac 0)‖ = 1) ∧ ERH.VacuumMeanBound P T := by
  let C := max (cubicalColmezSlope P) 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨fun s ↦ unit_reading P s (T s).a (D s).section_mem ((D s).chart.torsionCharts (D s).section_mem)
      (D s).vacuum_eq (D s).action,
    C * Module.finrank ℚ k, mul_nonneg hC (Nat.cast_nonneg _), fun s ↦ ?_⟩
  let height := (D s).metric.logNorm (D s).section_mem
  refine ⟨fun η ↦ height (InfinitePlace.mk η.toRingHom), ?_, (D s).arch⟩
  have hmean := cubicalEmbeddingMean_le_of_yuanZhang P s Y (AlgHom.id ℚ (T s).K) height
    (fun _ ↦ P.vacuumBottomCMType) (halfIdeal_stableHeightProduct P s J hJ (H P.vacuumBottomCMType))
    (by
      rw [(D s).metric.mean_logNorm_eq_neg_degree (T s).K.val (D s).section_mem (D s).survives]
      exact neg_le.mp (D s).degree)
  rw [avgOverComplexEmbs_eq_of]
  refine hmean.trans ((mul_le_mul_of_nonneg_right (le_max_left _ 0) (Nat.cast_nonneg _)).trans ?_)
  have hg : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) := by
    exact_mod_cast numInfPlaces_E_le_finrank_mul_q₁ P s
  have hq : 1 ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.mpr (NeZero.pos (P.q₁ s))
  have hq2 : (P.q₁ s : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by nlinarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hg.trans (mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg _))) hC

section AveragedColmezPhysicalCallers

open New.Space
open scoped MonoidalCategory nonZeroDivisors

/-- On the theta periods of the half-ideal the stable-product identity follows
from the class number isomorphism. The key formula uses the height of precisely
that Serre tensor. The finite-fibre condition and the quadratic mean are both
discharged by the half-ideal cubical constructor. -/
theorem hasIntegralVacuum_of_halfIdeal_cubicalSections {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (F : ∀ n : ℕ, (P.Φ n × Unit → ℂ) → ℂ) (hne : ∀ n, F n ≠ 0)
    (hθ : ∀ n, IsThetaFunction (P.halfIdealLattice n Unit) (F n))
    (D : ∀ n, (model n).TorsionCharts (E := P.E n) (ι n).toRingHom (F n) (S n))
    (actions : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((D n).ResidueAction q (if q = 2 then 3 else 2)))
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (height : ∀ n, InfinitePlace (L n) → ℝ)
    (keyFormula : ∀ n, (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (model n).NonzeroOnSpecialFibre (ι n).toRingHom (S n) p) →
      (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
      Module.finrank ℚ (L n) ≤
        (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P n)) / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n), ‖τ (ratShift γ (F n) 0)‖ ≤
      Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
        ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum :=
  hasIntegralVacuum_of_cubicalSections P L ι model S hS F hne
    (fun n ↦ (P.isThetaFunction_idealLattice_iff (F n)).2 (hθ n)) D actions _ height
    (cubicalVacuumMean_of_yuanZhang P hAvg L height
      (fun n ↦ (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P n)))
      (fun _ _ ↦ P.vacuumBottomCMType)
      (fun n ↦ halfIdeal_stableHeightProduct P n J hJ (H P.vacuumBottomCMType))
      fun n ↦ keyFormula n fun p _ _ ↦ (D n).nonzeroOnSpecialFibre (hS n) (actions n p).some
        (by split <;> decide)) arch

/-- The conjugate allowance of the same cubical section on its specified
coefficient embedding. The class number and averaged bottom height determine
its linear mean; the stage threshold is the one used by the torsion consumer. -/
theorem exists_intVacuum_conjugate_allowance_of_steinitz_cubicalSection {k : Type} [Field k]
    [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    (h_vac : P.HasIntegralVacuum)
    (L : Type) [Field L] [NumberField L] (ι : L →ₐ[ℚ] ℂ)
    (model : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
    (S : model.chart → PointFn model.X) (hS : model.line.IsSection S)
    (F : (P.Φ s × Unit → ℂ) → ℂ) (hne : F ≠ 0)
    (hθ : IsThetaFunction (P.halfIdealLattice s Unit) F)
    (D : model.TorsionCharts (E := P.E s) ι.toRingHom F S)
    (actions : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty (D.ResidueAction q (if q = 2 then 3 else 2)))
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (height : InfinitePlace L → ℝ)
    (keyFormula : (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      model.NonzeroOnSpecialFibre ι.toRingHom S p) →
      (∑ w : InfinitePlace L, (w.mult : ℝ) * height w) / Module.finrank ℚ L ≤
        (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
          (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi))
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s), ‖σ (ratShift γ F 0)‖ ≤
      Real.exp (height (InfinitePlace.mk (σ.toRingHom.comp ι.toRingHom)) +
        ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))))
    (h_q₁ : ((Module.finrank ℚ k : ℝ) *
        (max (cubicalColmezSlope P) 0 +
          2 * Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) +
        Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) / 64 ≤
      (P.q₁ s : ℝ)) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : IsGalois ℚ K')
      (M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ),
      ι.fieldRange ≤ K' ∧
      (∀ {B_const : ℝ}, 64 ≤ B_const → ∀ C : ℕ,
        New.avgOverComplexEmbs K' (fun η ↦ M_emb η C) ≤
          B_const * ((P.q₁ s : ℝ) * (C : ℝ) + 1) ^ 2) ∧
      ∀ (σ : ℂ ≃+* ℂ)
        {E' : Type} [Field E'] [CMType E'] [WeilData E']
        (φE : P.E s ≃+* E') {σ₁ : ℂ ≃+* ℂ}
        (_ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
        (e : P.Φ s ≃ NumberField.InfinitePlace E')
        (b : (Ô E')ˣ)
        {a_rate : ℝ} (_ : uniformGaussianRate P ≤ a_rate)
        (_ : ∀ w : NumberField.InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
        {m : Type} [Fintype m] [DecidableEq m] {ε : m → ℤˣ}
        (W : Space (P.E s) m ε) [W.IsStd] (W' : Space E' m ε) [W'.IsStd]
        {s₀ : P.Φ s → ℂ} {t : NumberField.InfinitePlace E' → ℂ}
        {Λ : 𝒮 W →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 W'}
        (_ : W.IsJetConjugationToPi W' (σ₁ : ℂ →+* ℂ) e s₀ t
          ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
        (x : m → 𝔸f (P.E s)) (g : Gf (P.E s) m) (y : m → 𝔸 E'),
        ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤
          Real.exp (M_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom (Fintype.card m)) := by
  let e := ι.equivFieldRange
  let : NumberField ι.fieldRange :=
    { to_charZero := inferInstance, to_finiteDimensional := e.toLinearEquiv.finiteDimensional }
  let v : (ι.fieldRange →ₐ[ℚ] ℂ) → ℝ :=
    fun η ↦ height (InfinitePlace.mk (η.comp e.toAlgHom).toRingHom)
  have hmean := cubicalEmbeddingMean_le_of_yuanZhang P s hAvg e.toAlgHom height
    (fun _ ↦ P.vacuumBottomCMType)
    (halfIdeal_stableHeightProduct P s J hJ (H P.vacuumBottomCMType))
    (keyFormula fun p _ _ ↦ D.nonzeroOnSpecialFibre hS (actions p).some (by split <;> decide))
  have havg : avgOverComplexEmbs ι.fieldRange v ≤
      max (cubicalColmezSlope P) 0 * (Core.numInfPlaces (P.E s) : ℝ) := by
    rw [avgOverComplexEmbs_eq_of]
    refine hmean.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  exact exists_intVacuum_conjugate_allowance_of_cubicalSections h_vac L ι model S hS F hne
    hθ D actions ι.fieldRange v (le_max_right _ 0) havg h_arch h_q₁

/-- Physical half-ideal form of `hasIntegralVacuum_of_translationLifts` (composing
`HalfIdealBase.halfIdealDenom_eq_map_bottom_mul_rel`, `CubicalFibreHalfIdeal.SignedCharts.ofHalfIdeal`,
`ReducedThetaStructure.ofNonzeroReduction`, and averaged Colmez via `halfIdeal_stableHeightProduct`). -/
theorem hasIntegralVacuum_of_halfIdeal_translationLifts {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (expMap : ∀ n, (InfinitePlace (P.E n) × Unit → ℂ) →+
      (Over.mk (complexBase (ι n).toRingHom) ⟶ (model n).group))
    (holomorphic : ∀ n z, HolomorphicAt (fun w ↦ (expMap n w).left) z)
    (period : ∀ n (l : Unit → P.E n),
      l () ∈ ((((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E n))) *
        P.relHalfIdealDenom n : Ideal (𝓞 (P.E n))) :
        FractionalIdeal (𝓞 (P.E n))⁰ (P.E n)))⁻¹ → expMap n (realImage l) = 0)
    (basis : ∀ n, (InfinitePlace (P.E n) × Unit → ℂ) → (model n).chart → ℂ)
    (nonzero : ∀ n z i, LandsIn (expMap n z).left ((model n).line.opens i) → basis n z i ≠ 0)
    (analytic : ∀ n z i, LandsIn (expMap n z).left ((model n).line.opens i) →
      AnalyticAt ℂ (basis n · i) z)
    (transition : ∀ n z i j, LandsIn (expMap n z).left ((model n).line.opens i) →
      LandsIn (expMap n z).left ((model n).line.opens j) →
      basis n z i * (model n).line.transition i j _ (expMap n z).left = basis n z j)
    (automorphy : ∀ n (l : Unit → P.E n),
      l () ∈ ((((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E n))) *
        P.relHalfIdealDenom n : Ideal (𝓞 (P.E n))) :
        FractionalIdeal (𝓞 (P.E n))⁰ (P.E n)))⁻¹ →
        ∀ z i, LandsIn (expMap n z).left ((model n).line.opens i) →
          basis n (z + realImage l) i = ahMultiplier l z * basis n z i)
    (rigidified : ∀ n j,
      LandsIn (complexBase (ι n).toRingHom) (((model n).line.pull (model n).origin).opens j) →
      basis n 0 j * (model n).rigidification j _ (complexBase (ι n).toRingHom) = 1)
    (theta : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      let chart := SignedCharts.ofHalfIdeal (P := P) (s := n) (expMap n) (holomorphic n)
        (fun l hl ↦ period n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (basis n) (nonzero n) (analytic n) (transition n)
        (fun l hl ↦ automorphy n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (rigidified n)
      Nonempty ((chart.torsionCharts (hS n)).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (parallelogram : ∀ n, (model n).line.picClass.ParallelogramLaw)
    (primitive : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := (ι n).toRingHom) (p := q) (N := 1) (hS n) ≠ 0)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (height : ∀ n, InfinitePlace (L n) → ℝ)
    (keyFormula : ∀ n, (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (model n).NonzeroOnSpecialFibre (ι n).toRingHom (S n) p) →
      (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
      Module.finrank ℚ (L n) ≤
        (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P n)) / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n),
      let chart := SignedCharts.ofHalfIdeal (P := P) (s := n) (expMap n) (holomorphic n)
        (fun l hl ↦ period n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (basis n) (nonzero n) (analytic n) (transition n)
        (fun l hl ↦ automorphy n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
        (rigidified n)
      ‖τ (ratShift γ (chart.sectionFunction (S n)) 0)‖ ≤
        Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
          ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum := by
  let chart := fun (n : ℕ) ↦ SignedCharts.ofHalfIdeal (P := P) (s := n) (expMap n) (holomorphic n)
      (fun l hl ↦ period n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
      (basis n) (nonzero n) (analytic n) (transition n)
      (fun l hl ↦ automorphy n l (P.halfIdealDenom_eq_map_bottom_mul_rel (s := n) ▸ hl))
      (rigidified n)
  have actions (n q : ℕ) [Fact q.Prime] [PadicPlace q] :
      Nonempty (((chart n).torsionCharts (hS n)).ResidueAction q (if q = 2 then 3 else 2)) :=
    ⟨(theta n q).some.ofNonzeroReduction (hS n) (parallelogram n) (by split <;> decide) (primitive n q)⟩
  exact hasIntegralVacuum_of_halfIdeal_cubicalSections P L ι model S hS
    (fun n ↦ (chart n).sectionFunction (S n))
    (fun n ↦ (chart n).sectionFunction_ne_zero_of_residueAction (hS n) (actions n))
    (fun n ↦ (P.isThetaFunction_idealLattice_iff _).1 ((chart n).isThetaFunction (hS n)))
    (fun n ↦ (chart n).torsionCharts (hS n)) actions J hJ H hAvg height keyFormula arch

/-- **Zero-content primitive `P.intVacuum` conjugate-allowance transfer directly from `SignedCharts`
+ `ReducedThetaStructure` + averaged Colmez:** eliminates `F`, `hne`, `hθ`, `D`, `ResidueAction`,
`generated`, and the separate mean bound via `ReducedThetaStructure.ofNonzeroReduction` and
`exists_intVacuum_conjugate_allowance_of_steinitz_cubicalSection`. -/
theorem exists_intVacuum_conjugate_allowance_of_translationLifts {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    (h_vac : P.HasIntegralVacuum)
    (L : Type) [Field L] [NumberField L] (ι : L →ₐ[ℚ] ℂ)
    (model : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
    (S : model.chart → PointFn model.X) (hS : model.line.IsSection S)
    (chart : SignedCharts ι.toRingHom model (P.E s))
    (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (parallelogram : Pic.ParallelogramLaw (A := model.group) model.line.picClass)
    (primitive : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := ι.toRingHom) (M := model) (p := q) (N := 1) hS ≠ 0)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (height : InfinitePlace L → ℝ)
    (keyFormula : (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      model.NonzeroOnSpecialFibre ι.toRingHom S p) →
      (∑ w : InfinitePlace L, (w.mult : ℝ) * height w) / Module.finrank ℚ L ≤
        (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
          (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi))
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s), ‖σ (ratShift γ (chart.sectionFunction S) 0)‖ ≤
      Real.exp (height (InfinitePlace.mk (σ.toRingHom.comp ι.toRingHom)) +
        ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))))
    (h_q₁ : ((Module.finrank ℚ k : ℝ) *
        (max (cubicalColmezSlope P) 0 +
          2 * Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) +
        Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) / 64 ≤
      (P.q₁ s : ℝ)) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : IsGalois ℚ K')
      (M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ),
      ι.fieldRange ≤ K' ∧
      (∀ {B_const : ℝ}, 64 ≤ B_const → ∀ C : ℕ,
        New.avgOverComplexEmbs K' (fun η ↦ M_emb η C) ≤
          B_const * ((P.q₁ s : ℝ) * (C : ℝ) + 1) ^ 2) ∧
      ∀ (σ : ℂ ≃+* ℂ)
        {E' : Type} [Field E'] [CMType E'] [WeilData E']
        (φE : P.E s ≃+* E') {σ₁ : ℂ ≃+* ℂ}
        (_ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
        (e : P.Φ s ≃ NumberField.InfinitePlace E')
        (b : (Ô E')ˣ)
        {a_rate : ℝ} (_ : uniformGaussianRate P ≤ a_rate)
        (_ : ∀ w : NumberField.InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
        {m : Type} [Fintype m] [DecidableEq m] {ε : m → ℤˣ}
        (W : Space (P.E s) m ε) [W.IsStd] (W' : Space E' m ε) [W'.IsStd]
        {s₀ : P.Φ s → ℂ} {t : NumberField.InfinitePlace E' → ℂ}
        {Λ : 𝒮 W →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 W'}
        (_ : W.IsJetConjugationToPi W' (σ₁ : ℂ →+* ℂ) e s₀ t
          ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
        (x : m → 𝔸f (P.E s)) (g : Gf (P.E s) m) (y : m → 𝔸 E'),
        ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤
          Real.exp (M_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom (Fintype.card m)) := by
  have hact (q : ℕ) [Fact q.Prime] [PadicPlace q] :
      Nonempty ((chart.torsionCharts hS).ResidueAction q (if q = 2 then 3 else 2)) :=
    ⟨(theta q).some.ofNonzeroReduction hS parallelogram (by split <;> decide) (primitive q)⟩
  exact exists_intVacuum_conjugate_allowance_of_steinitz_cubicalSection h_vac L ι model S hS
    (chart.sectionFunction S) (chart.sectionFunction_ne_zero_of_residueAction hS hact)
    ((P.isThetaFunction_idealLattice_iff _).1 (chart.isThetaFunction hS)) (chart.torsionCharts hS)
    hact J hJ H hAvg height keyFormula h_arch h_q₁

end AveragedColmezPhysicalCallers

end ERH.VacuumDescent.CubicalFibreModel
