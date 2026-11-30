import Lib.CM.Colmez.BaseChangeChart
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import New.Derivatives.Vacuum.AlgebraicParallelogramSections
import New.Derivatives.Vacuum.CubicalFrameRoot
import New.Derivatives.Vacuum.MarkedGenericFibre
import New.Derivatives.Vacuum.PhysicalHalfIdealSignedStage
import New.Derivatives.Vacuum.PhysicalHalfIdealSignedVacuum
import New.Derivatives.Vacuum.PhysicalIntegralCube
import New.Derivatives.Vacuum.PhysicalThetaCube
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Complex-Fibre and Integral Cube Law from `HasMarkedThetaPowers`

Discharges `cube_fib` (and therefore the integral `CubeLaw` and `ParallelogramLaw` over
`Spec (𝓞 K)` via `CubeDedekindUniqueness`) directly from `(D, u, lat, powers)` on the single
selected flagship endpoint `ERH.main_of_thetaModel_cubicalSections`, with **ZERO** extra
hypotheses and **ZERO** release-tree imports.

## Main results

* `ERH.VacuumDescent.CubicalFibreModel.AnalyticPowerFrame.exists_root`: any `AnalyticPowerFrame`
  of positive degree `m` on a complex vector space has an `m`-th root `AnalyticPowerFrame` of
  degree `1` (via covering-space lifting over the simply-connected vector space).
* `ERH.VacuumDescent.CubicalFibreModel.cubeLaw_of_markedThetaPowers_complex`: complex-fibre
  `Pic.CubeLaw` on `L` from `(u, lat, N, emb, upper)` with ZERO auxiliary `ParallelogramLaw`.
* `ERH.VacuumDescent.PrincipalThetaModel.cubeLaw_of_markedThetaPowers`: discharges `cube_fib P s`
  directly from `(D P s, u P s, lat P s, powers P s)`.
* `ERH.VacuumDescent.PrincipalThetaModel.parallelogramLaw_of_markedThetaPowers`: integral
  `ParallelogramLaw` over `Spec (𝓞 K)` directly from `(D, u, lat, powers)`.
* `New.Parameters.exists_unit_ratShift_of_markedThetaPowers` and
  `New.Parameters.hasIntegralVacuum_of_markedThetaPowers`: `h_prim` and `P.HasIntegralVacuum`
  directly from `(TM, D, u, lat, powers, hvac)` with ZERO `cube_fib` and ZERO `hpair`.
* `ERH.VacuumDescent.CubicalFibreModel.physicalSignedLine_hasTraceOnePicardLaw`,
  `ERH.VacuumDescent.PrincipalThetaModel.hasMarkedThetaPowers_of_iso_cmVariety`, and
  `New.Parameters.hasIntegralVacuum_of_iso_cmVariety_signedLine`: discharges `HasMarkedThetaPowers`
  (`C/END-06`), `cube_fib` (`C/END-03`), `u` (`C/END-04`), and `lat` (`C/END-05`) simultaneously
  from an additive complex-fibre isomorphism `j : P.cmVariety s ≅ (D.group)_ℂ` matching
  `physicalSignedLine P s`.
* `ERH.VacuumDescent.CubicalFibreModel.pairing_cm_of_thetaCoords`,
  `ERH.VacuumDescent.CubicalFibreModel.pairing_cm_of_markedThetaPowers_complex`,
  `ERH.VacuumDescent.PrincipalThetaModel.complexRosati_of_markedThetaPowers`,
  `ERH.VacuumDescent.PrincipalThetaModel.rosati_of_markedThetaPowers`,
  `ERH.VacuumDescent.PrincipalThetaModel.rosati_right_of_markedThetaPowers`,
  `ERH.VacuumDescent.PrincipalThetaModel.picClass_eq_traceOneGraphClass_of_markedThetaPowers`,
  `ERH.VacuumDescent.PrincipalThetaModel.pull_cm_eq_nsmul_of_markedThetaPowers`, and
  `ERH.VacuumDescent.PrincipalThetaModel.baseChange_cubical_rosati_similitude_of_markedThetaPowers`:
  discharges complex & integral CM Rosati adjunction, `D.line.picClass = traceOneGraphClass`,
  unsquared norm-similitude pullback `(D.line.pull (b • 𝟙).left).picClass = M • D.line.picClass`
  (zero factor of `2`, all primes incl. `p = 2`), and arbitrary base-change transport over any
  `f : S' ⟶ Spec (𝓞 K)` directly from `(D, u, lat, powers, cm)` with ZERO extra hypotheses.
* `ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.hasMarkedThetaPowers_of_iso_cmVariety`,
  `ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.hasMarkedThetaPowers_of_isProjEmbedding`,
  and `ERH.VacuumDescent.CubicalFibreModel.HasMarkedCMPrincipalization.exists_stage_with_markedThetaPowers_of_iso_cmVariety`:
  discharges `HasMarkedThetaPowers` (`C/END-06`) on ANY `MarkedPrincipalCMStage` coming from
  `P.cmVariety s` (with ZERO `hclass` hypothesis, directly feeding `GlobalCMModelToTheta.lean`).
* `ERH.ThetaModel.extendField_of_v_eq_one`: base-changes any unit-content (`M.v = 1`)
  `ERH.ThetaModel P s` to any larger number field `F ≥ M.K` while preserving `a`, `s_upper`,
  `v = 1`, `F_vac`, `sourceProfile`, `U.map F.val`, and `X.map F.val` identically (enabling
  flagship `ERH.main_of_thetaModel_cubicalSections` to pair any `TM` directly with the
  unconditionally constructed physical `MarkedPrincipalCMStage` over `F ≥ (TM P s).K`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory NumberField Set Filter Topology Complex
open New New.Variety New.ThetaTori New.PointFn

namespace ERH.VacuumDescent.CubicalFibreModel

/-! ## Section 1: Global `m`-th root of an `AnalyticPowerFrame` over a complex vector space -/

section FrameRoot

variable {V : Type} [FinComplexSpace V] {Y : Scheme.{0}} {I : Type} {L : LineBundle Y I}
  {t : V → (Spec (CommRingCat.of ℂ) ⟶ Y)}

/-- Local holomorphic `m`-th root of a nowhere-vanishing analytic function on an open ball around
`z₀` inside an open set `U`. -/
private lemma exists_local_analytic_root {f : V → ℂ} {U : Set V} {z₀ : V}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hf : ∀ z ∈ U, AnalyticAt ℂ f z) (hne : ∀ z ∈ U, f z ≠ 0)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ (W : Set V) (r : V → ℂ), z₀ ∈ W ∧ IsOpen W ∧ W ⊆ U ∧ IsConnected W ∧
      (∀ z ∈ W, AnalyticAt ℂ r z) ∧ (∀ z ∈ W, r z ≠ 0) ∧ ∀ z ∈ W, r z ^ m = f z := by
  have hf₀ : f z₀ ≠ 0 := hne z₀ hz₀
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq (f z₀) (Nat.pos_of_ne_zero hm)
  have hr₀_ne : r₀ ≠ 0 := fun h ↦ hf₀ (by simpa [h, zero_pow hm] using hr₀.symm)
  have hcont : ContinuousAt (fun z ↦ f z / f z₀) z₀ :=
    (hf z₀ hz₀).continuousAt.div_const (f z₀)
  have hmem : (fun z ↦ f z / f z₀) ⁻¹' Metric.ball (1 : ℂ) 1 ∈ 𝓝 z₀ :=
    hcont.preimage_mem_nhds (by simpa [div_self hf₀] using Metric.ball_mem_nhds (1 : ℂ) one_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hz₀) hmem)
  let W : Set V := Metric.ball z₀ ε
  let r (z : V) : ℂ := r₀ * Complex.exp (Complex.log (f z / f z₀) / (m : ℂ))
  have hW_sub : W ⊆ U := fun z hz ↦ (hball hz).1
  have hre_pos : ∀ z ∈ W, 0 < (f z / f z₀).re := fun z hz ↦ by
    have hd : dist (f z / f z₀) (1 : ℂ) < 1 := (hball hz).2
    rw [Complex.dist_eq] at hd
    have h1 : |(f z / f z₀).re - 1| < 1 := by
      have := Complex.abs_re_le_norm (f z / f z₀ - 1)
      simpa only [Complex.sub_re, Complex.one_re] using this.trans_lt hd
    linarith [(abs_lt.mp h1).1]
  refine ⟨W, r, Metric.mem_ball_self hε, Metric.isOpen_ball, hW_sub,
    (convex_ball z₀ ε).isConnected ⟨z₀, Metric.mem_ball_self hε⟩, ?_, ?_, ?_⟩
  · intro z hz
    have hslit : f z / f z₀ ∈ Complex.slitPlane := Or.inl (hre_pos z hz)
    exact analyticAt_const.mul ((((hf z (hW_sub hz)).div analyticAt_const hf₀).clog hslit).div_const).cexp
  · intro z _
    exact mul_ne_zero hr₀_ne (Complex.exp_ne_zero _)
  · intro z hz
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hdiv_ne : f z / f z₀ ≠ 0 := div_ne_zero (hne z (hW_sub hz)) hf₀
    dsimp only [r]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hmC, Complex.exp_log hdiv_ne, hr₀,
      mul_div_cancel₀ _ hf₀]

/-- **Global holomorphic `m`-th root of an `AnalyticPowerFrame` on a complex vector space:**
every `AnalyticPowerFrame L t m` (`m ≠ 0`) on a complex vector space `V` admits an `m`-th root
`C : AnalyticPowerFrame L t 1` with `C.value z i ^ m = P.value z i` on every occupied chart.
Constructed by lifting the `μ_m`-covering space over the simply-connected vector space `V`. -/
theorem AnalyticPowerFrame.exists_root (ht : ∀ z, HolomorphicAt t z)
    {m : ℕ} (hm : m ≠ 0) (P : AnalyticPowerFrame L t m) :
    ∃ C : AnalyticPowerFrame L t 1, ∀ z i, LandsIn (t z) (L.opens i) →
      C.value z i ^ m = P.value z i := by
  classical
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  let Raw := {p : (I × V) × ℂ // LandsIn (t p.1.2) (L.opens p.1.1) ∧ p.2 ^ m = P.value p.1.2 p.1.1}
  let rel : Raw → Raw → Prop := fun a b ↦
    a.1.1.2 = b.1.1.2 ∧ b.1.2 = a.1.2 * L.transition a.1.1.1 b.1.1.1 (.of ℂ) (t a.1.1.2)
  let st : Setoid Raw :=
    { r := rel
      iseqv :=
        { refl := fun a ↦ ⟨rfl, by rw [L.transition_self _ _ _ a.2.1, mul_one]⟩
          symm := fun {a b} ⟨hz, hζ⟩ ↦ ⟨hz.symm, by
            rw [hζ, mul_assoc, ← hz, L.transition_mul_transition a.2.1 (hz ▸ b.2.1), mul_one]⟩
          trans := fun {a b c} ⟨h1, hζ1⟩ ⟨h2, hζ2⟩ ↦ ⟨h1.trans h2, by
            rw [hζ2, hζ1, mul_assoc, ← h1,
              L.transition_trans a.1.1.1 b.1.1.1 c.1.1.1 _ _ a.2.1 (h1 ▸ b.2.1)
                ((h1.trans h2) ▸ c.2.1)]⟩ } }
  let Cov := Quotient st
  let proj : Cov → V := Quotient.lift (fun a : Raw ↦ a.1.1.2) (fun _ _ h ↦ h.1)
  have hopen_chart (i : I) : IsOpen {z : V | LandsIn (t z) (L.opens i)} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact (ht z (PointFn.isRegularOn_ofSection 0) hz).1
  let μ := {ω : ℂ // ω ^ m = 1}
  have hfin_μ : Finite μ := by
    have hpoly : (Polynomial.X ^ m - Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      exact hm hdeg
    have hsub : Set.Finite {ω : ℂ | ω ^ m = 1} := by
      refine (Polynomial.finite_setOfPred_isRoot hpoly).subset fun ω hω ↦ ?_
      change Polynomial.IsRoot (Polynomial.X ^ m - Polynomial.C (1 : ℂ)) ω
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      exact hω
    exact hsub.to_subtype
  have : DiscreteTopology μ := Finite.instDiscreteTopology
  -- Helper: given an open `W ⊆ {z | LandsIn (t z) (L.opens i₀)}` and a holomorphic `m`-th root `r`
  -- of `P.value · i₀` on `W`, build the trivializing homeomorphism `proj ⁻¹' W ≃ₜ W × μ`.
  have h_triv (i₀ : I) (W : Set V) (hW_open : IsOpen W)
      (hW_sub : W ⊆ {z : V | LandsIn (t z) (L.opens i₀)})
      (r : V → ℂ) (hr_an : ∀ z ∈ W, AnalyticAt ℂ r z) (hr_ne : ∀ z ∈ W, r z ≠ 0)
      (hr_pow : ∀ z ∈ W, r z ^ m = P.value z i₀) :
      IsOpen (proj ⁻¹' W) ∧
      ∃ H : proj ⁻¹' W ≃ₜ W × μ,
        (∀ q, (H q).1.1 = proj q.1) ∧
        (∀ (z : W) (ω : μ),
          (H.symm (z, ω)).1 =
            Quotient.mk st ⟨((i₀, z.1), ω.1 * r z.1), hW_sub z.2,
              by rw [mul_pow, ω.2, one_mul, hr_pow z.1 z.2]⟩) := by
    have hproj_open : IsOpen (proj ⁻¹' W) := by
      rw [isOpen_coinduced]
      exact hW_open.preimage (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    let rawTo (a : Raw) (ha : a.1.1.2 ∈ W) : W × μ :=
      ⟨⟨a.1.1.2, ha⟩,
        ⟨a.1.2 * L.transition a.1.1.1 i₀ (.of ℂ) (t a.1.1.2) / r a.1.1.2, by
          rw [div_pow, mul_pow, a.2.2, P.changeChart _ _ _ a.2.1 (hW_sub ha), hr_pow _ ha,
            div_self (P.unit _ _ (hW_sub ha))]⟩⟩
    have hraw_eq (a b : Raw) (hab : st.r a b) (ha : a.1.1.2 ∈ W) :
        rawTo a ha = rawTo b (hab.1 ▸ ha) := by
      refine Prod.ext (Subtype.ext hab.1) (Subtype.ext ?_)
      change a.1.2 * L.transition a.1.1.1 i₀ (.of ℂ) (t a.1.1.2) / r a.1.1.2 =
        b.1.2 * L.transition b.1.1.1 i₀ (.of ℂ) (t b.1.1.2) / r b.1.1.2
      rw [hab.2, ← hab.1, mul_assoc,
        L.transition_trans _ _ _ _ _ a.2.1 (hab.1 ▸ b.2.1) (hW_sub ha)]
    let toFun : proj ⁻¹' W → W × μ := fun q ↦
      Quotient.hrecOn q.1 (fun a ↦ fun ha : a.1.1.2 ∈ W ↦ rawTo a ha)
        (fun a b hab ↦ by
          refine Function.hfunext (by rw [hab.1]) fun ha hb _ ↦ ?_
          exact heq_of_eq (hraw_eq a b hab ha)) q.2
    have hto_mk (a : Raw) (ha : a.1.1.2 ∈ W) : toFun ⟨Quotient.mk st a, ha⟩ = rawTo a ha := rfl
    let invFun : W × μ → proj ⁻¹' W := fun ⟨⟨z, hz⟩, ⟨ω, hω⟩⟩ ↦
      ⟨Quotient.mk st ⟨((i₀, z), ω * r z), hW_sub hz, by rw [mul_pow, hω, one_mul, hr_pow z hz]⟩, hz⟩
    have hcont_to : Continuous toFun := by
      rw [continuous_def]
      intro U hU
      rw [isOpen_induced_iff]
      refine ⟨Subtype.val '' (toFun ⁻¹' U), ?_, ?_⟩
      · rw [isOpen_coinduced]
        have hset : Quotient.mk' ⁻¹' (Subtype.val '' (toFun ⁻¹' U)) =
            {a : Raw | ∃ ha : a.1.1.2 ∈ W, rawTo a ha ∈ U} := by
          ext a
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨q, hqW⟩, hqU, hqeq⟩
            have hqeq0 : q = Quotient.mk' a := hqeq
            have haW : a.1.1.2 ∈ W := by
              change proj (Quotient.mk' a) ∈ W
              rw [← hqeq0]
              exact hqW
            refine ⟨haW, ?_⟩
            have hqeq' : (⟨Quotient.mk st a, haW⟩ : proj ⁻¹' W) = ⟨q, hqW⟩ :=
              Subtype.ext hqeq0.symm
            rw [← hto_mk a haW, hqeq']
            exact hqU
          · rintro ⟨haW, haU⟩
            exact ⟨⟨Quotient.mk st a, haW⟩, haU, rfl⟩
        rw [hset, isOpen_iff_mem_nhds]
        intro a ⟨haW, haU⟩
        let i : I := a.1.1.1
        have hind : IsInducing (fun p : W × μ ↦ (p.1.1, p.2.1)) :=
          Topology.IsInducing.prodMap ⟨rfl⟩ ⟨rfl⟩
        obtain ⟨U_amb, hU_amb, hU_eq⟩ := hind.isOpen_iff.mp hU
        let f_loc : Raw → V × ℂ := fun b ↦
          (b.1.1.2, b.1.2 * L.transition i i₀ (.of ℂ) (t b.1.1.2) / r b.1.1.2)
        have hf_cont : ContinuousAt f_loc a := by
          have hz_cont : ContinuousAt (fun b : Raw ↦ b.1.1.2) a :=
            (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).continuousAt
          have hζ_cont : ContinuousAt (fun b : Raw ↦ b.1.2) a :=
            (continuous_snd.comp continuous_subtype_val).continuousAt
          have ht_cont : ContinuousAt (fun z : V ↦ L.transition i i₀ (.of ℂ) (t z)) a.1.1.2 :=
            (ht a.1.1.2 (L.regular i i₀) (landsIn_inf.mpr ⟨a.2.1, hW_sub haW⟩)).2.continuousAt
          have hr_cont : ContinuousAt r a.1.1.2 := (hr_an a.1.1.2 haW).continuousAt
          exact hz_cont.prodMk ((hζ_cont.mul (ContinuousAt.comp (f := fun b : Raw ↦ b.1.1.2) ht_cont hz_cont)).div
            (ContinuousAt.comp (f := fun b : Raw ↦ b.1.1.2) hr_cont hz_cont) (hr_ne a.1.1.2 haW))
        have hfa : f_loc a ∈ U_amb := by
          have : rawTo a haW ∈ (fun p : W × μ ↦ (p.1.1, p.2.1)) ⁻¹' U_amb := hU_eq.symm ▸ haU
          exact this
        have h1 : ∀ᶠ b : Raw in 𝓝 a, b.1.1.1 = i := by
          have hopen_i : IsOpen {b : Raw | b.1.1.1 = i} :=
            (isOpen_discrete {i}).preimage (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
          exact hopen_i.mem_nhds rfl
        have h2 : ∀ᶠ b : Raw in 𝓝 a, b.1.1.2 ∈ W :=
          (hW_open.preimage (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).mem_nhds haW
        have h3 : ∀ᶠ b : Raw in 𝓝 a, f_loc b ∈ U_amb := hf_cont.preimage_mem_nhds (hU_amb.mem_nhds hfa)
        filter_upwards [h1, h2, h3] with b hb1 hb2 hb3
        refine ⟨hb2, ?_⟩
        rw [← hU_eq]
        change ((rawTo b hb2).1.1, (rawTo b hb2).2.1) ∈ U_amb
        simpa [rawTo, f_loc, hb1] using hb3
      · ext x
        simp
    have hcont_inv : Continuous invFun := by
      refine Continuous.subtype_mk (continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)) _
      have hr_cont : Continuous (fun p : W × μ ↦ r p.1.1) :=
        continuous_iff_continuousAt.mpr fun p ↦
          ContinuousAt.comp (f := fun p : W × μ ↦ p.1.1) (g := r) (hr_an p.1.1 p.1.2).continuousAt
            (continuous_subtype_val.comp continuous_fst).continuousAt
      exact (continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_subtype_val.comp continuous_snd).mul hr_cont)
    refine ⟨hproj_open,
      { toFun := toFun
        invFun := invFun
        left_inv := fun ⟨q, hq⟩ ↦ by
          refine Quotient.inductionOn q (fun a ha ↦ Subtype.ext (Quotient.sound ?_)) hq
          have ha' : a.1.1.2 ∈ W := ha
          refine ⟨rfl, ?_⟩
          change a.1.2 = (a.1.2 * L.transition a.1.1.1 i₀ (.of ℂ) (t a.1.1.2) / r a.1.1.2 * r a.1.1.2) *
            L.transition i₀ a.1.1.1 (.of ℂ) (t a.1.1.2)
          rw [div_mul_cancel₀ _ (hr_ne a.1.1.2 ha'), mul_assoc,
            L.transition_mul_transition a.2.1 (hW_sub ha'), mul_one]
        right_inv := fun ⟨⟨z, hz⟩, ⟨ω, hω⟩⟩ ↦ by
          refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
          change ω * r z * L.transition i₀ i₀ (.of ℂ) (t z) / r z = ω
          rw [L.transition_self i₀ _ _ (hW_sub hz), mul_one, mul_div_cancel_right₀ _ (hr_ne z hz)]
        continuous_toFun := hcont_to
        continuous_invFun := hcont_inv },
      fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun _ _ ↦ rfl) hq,
      fun _ _ ↦ rfl⟩
  have hcov : IsCoveringMap proj := fun z₀ ↦ by
    obtain ⟨i₀, hi₀⟩ := L.exists_landsIn (t z₀)
    obtain ⟨W, r, hz₀W, hW_open, hW_sub, _, hr_an, hr_ne, hr_pow⟩ :=
      exists_local_analytic_root (hopen_chart i₀) hi₀ (fun z hz ↦ P.analytic z i₀ hz)
        (fun z hz ↦ P.unit z i₀ hz) hm
    obtain ⟨hproj_open, H, hH, _⟩ := h_triv i₀ W hW_open hW_sub r hr_an hr_ne hr_pow
    exact (show IsEvenlyCovered proj z₀ μ from ⟨inferInstance, W, hz₀W, hW_open, hproj_open, H, hH⟩).to_isEvenlyCovered_preimage
  obtain ⟨i_init, hi_init⟩ := L.exists_landsIn (t 0)
  obtain ⟨ζ₀, hζ₀⟩ := IsAlgClosed.exists_pow_nat_eq (P.value 0 i_init) (Nat.pos_of_ne_zero hm)
  let e₀ : Cov := Quotient.mk st ⟨((i_init, 0), ζ₀), hi_init, hζ₀⟩
  obtain ⟨sec, ⟨_, hsec_proj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id V) 0 e₀ rfl
  have hproj_sec (z : V) : proj (sec z) = z := congrFun hsec_proj z
  let readAt (z : V) (i : I) (hi : LandsIn (t z) (L.opens i)) (q : {q : Cov // proj q = z}) : ℂ :=
    Quotient.hrecOn q.1
      (fun a : Raw ↦ fun _ : a.1.1.2 = z ↦ a.1.2 * L.transition a.1.1.1 i (.of ℂ) (t a.1.1.2))
      (fun a b hab ↦ Function.hfunext (by rw [hab.1]) fun ha _ _ ↦ by
        refine heq_of_eq ?_
        rw [hab.2, ← hab.1, mul_assoc,
          L.transition_trans _ _ _ _ _ a.2.1 (hab.1 ▸ b.2.1) (ha ▸ hi)])
      q.2
  let val (z : V) (i : I) : ℂ :=
    if hi : LandsIn (t z) (L.opens i) then readAt z i hi ⟨sec z, hproj_sec z⟩ else 0
  have hval_mk (z : V) (i : I) (hi : LandsIn (t z) (L.opens i)) (a : Raw)
      (hsec : sec z = Quotient.mk st a) (haz : a.1.1.2 = z) :
      val z i = a.1.2 * L.transition a.1.1.1 i (.of ℂ) (t a.1.1.2) := by
    simp only [val, dite_eq_left hi]
    exact congrArg (readAt z i hi) (Subtype.ext hsec : (⟨sec z, hproj_sec z⟩ : {q : Cov // proj q = z}) = ⟨Quotient.mk st a, haz⟩)
  have hpow (z : V) (i : I) (hi : LandsIn (t z) (L.opens i)) : val z i ^ m = P.value z i := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep (sec z)
    have haz : a.1.1.2 = z := by
      have := hproj_sec z
      rw [← ha] at this
      exact this
    rw [hval_mk z i hi a ha.symm haz, mul_pow, a.2.2, haz,
      P.changeChart z a.1.1.1 i (haz ▸ a.2.1) hi]
  have hunit (z : V) (i : I) (hi : LandsIn (t z) (L.opens i)) : val z i ≠ 0 := fun h0 ↦
    P.unit z i hi (by rw [← hpow z i hi, h0, zero_pow hm])
  have hchange (z : V) (i j : I) (hi : LandsIn (t z) (L.opens i)) (hj : LandsIn (t z) (L.opens j)) :
      val z i * L.transition i j (.of ℂ) (t z) ^ 1 = val z j := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep (sec z)
    have haz : a.1.1.2 = z := by
      have := hproj_sec z
      rw [← ha] at this
      exact this
    rw [pow_one, hval_mk z i hi a ha.symm haz, hval_mk z j hj a ha.symm haz, haz, mul_assoc,
      L.transition_trans _ _ _ _ _ (haz ▸ a.2.1) hi hj]
  have hanal (z₀ : V) (i : I) (hi₀ : LandsIn (t z₀) (L.opens i)) : AnalyticAt ℂ (val · i) z₀ := by
    obtain ⟨W, r, hz₀W, hW_open, hW_sub, hW_conn, hr_an, hr_ne, hr_pow⟩ :=
      exists_local_analytic_root (hopen_chart i) hi₀ (fun z hz ↦ P.analytic z i hz)
        (fun z hz ↦ P.unit z i hz) hm
    obtain ⟨_, H, hH, hH_symm⟩ := h_triv i W hW_open hW_sub r hr_an hr_ne hr_pow
    let ω_fn : W → μ := fun w ↦ (H ⟨sec w.1, by rw [Set.mem_preimage, hproj_sec]; exact w.2⟩).2
    have hω_cont : Continuous ω_fn := by
      refine continuous_snd.comp (H.continuous.comp ?_)
      exact Continuous.subtype_mk (sec.continuous.comp continuous_subtype_val) _
    have : ConnectedSpace W := Subtype.connectedSpace hW_conn
    let ω₀ : μ := ω_fn ⟨z₀, hz₀W⟩
    have hω_const (w : W) : ω_fn w = ω₀ := by
      have hpre : IsClopen (ω_fn ⁻¹' {ω₀}) :=
        (isClopen_discrete {ω₀}).preimage hω_cont
      have hne : (ω_fn ⁻¹' {ω₀}).Nonempty := ⟨⟨z₀, hz₀W⟩, rfl⟩
      have huniv : ω_fn ⁻¹' {ω₀} = Set.univ := (isClopen_iff.mp hpre).resolve_left hne.ne_empty
      have hw : w ∈ ω_fn ⁻¹' {ω₀} := huniv.symm ▸ Set.mem_univ w
      exact hw
    refine ((analyticAt_const (v := ω₀.1)).mul (hr_an z₀ hz₀W)).congr ?_
    filter_upwards [hW_open.mem_nhds hz₀W] with z hzW
    have hsec_eq : sec z =
        Quotient.mk st ⟨((i, z), ω₀.1 * r z), hW_sub hzW,
          by rw [mul_pow, ω₀.2, one_mul, hr_pow z hzW]⟩ := by
      have h1 : H ⟨sec z, by rw [Set.mem_preimage, hproj_sec]; exact hzW⟩ = (⟨z, hzW⟩, ω₀) :=
        Prod.ext (Subtype.ext (by rw [hH, hproj_sec])) (hω_const ⟨z, hzW⟩)
      have h2 := congrArg (fun p ↦ (H.symm p).1) h1
      rw [H.symm_apply_apply] at h2
      exact h2.trans (hH_symm ⟨z, hzW⟩ ω₀)
    rw [hval_mk z i (hW_sub hzW) _ hsec_eq rfl]
    dsimp only
    rw [L.transition_self i _ _ (hW_sub hzW), mul_one]
    rfl
  exact ⟨⟨val, hunit, hanal, hchange⟩, hpow⟩

end FrameRoot

/-! ## Section 2: `HasThetaCoords` from an `AnalyticPowerFrame` and finite subcovers -/

section FrameToTheta

variable {V : Type} [FinComplexSpace V] {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  {I : Type} {L : LineBundle A.left I}

/-- An `AnalyticPowerFrame` with lattice automorphy factor `χ l * exp (H l z + H l l / 2)`
forces `χ` to satisfy the Appell–Humbert semicharacter cocycle for `H`. -/
private lemma isAppellHumbert_of_frame_period (u : Uniformisation A V)
    (C : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1)
    {H : RealComplexForm V} {χ : V → ℂ}
    (hre : ∀ x y : V, (H x y).re = (H y x).re)
    (hnorm : ∀ l ∈ u.lattice, ‖χ l‖ = 1)
    (hshift : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) →
      C.value (z + l) i = χ l * Complex.exp (H l z + H l l / 2) * C.value z i) :
    IsAppellHumbert (L := u.lattice) H χ := by
  refine ⟨hre, hnorm, fun l hl m hm ↦ ?_⟩
  obtain ⟨i, hi⟩ := L.exists_landsIn (atGeneric (O := ℂ) u.expMap 0)
  have hi_l : LandsIn (atGeneric (O := ℂ) u.expMap (0 + l)) (L.opens i) := by
    rwa [u.atGeneric_add_of_mem l hl 0]
  have h1 := hshift (l + m) (u.lattice.add_mem hl hm) 0 i hi
  have h2 := hshift m hm (0 + l) i hi_l
  have h3 := hshift l hl 0 i hi
  rw [← add_assoc] at h1
  rw [h3] at h2
  have heq : χ (l + m) * Complex.exp (H (l + m) 0 + H (l + m) (l + m) / 2) * C.value 0 i =
      χ m * Complex.exp (H m (0 + l) + H m m / 2) *
        (χ l * Complex.exp (H l 0 + H l l / 2) * C.value 0 i) := h1.symm.trans h2
  have hC0 : C.value 0 i ≠ 0 := C.unit 0 i hi
  have hexp_ne : Complex.exp (H (l + m) 0 + H (l + m) (l + m) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hdiff : (H m l - H l m) / 2 = ↑Real.pi * Complex.I * ↑(H.riemannForm m l) := by
    have hre0 : (H m l - H l m).re = 0 := by
      simp [Complex.sub_re, hre m l]
    have hsub : H m l - H l m = ↑((H m l - H l m).im) * Complex.I := by
      apply Complex.ext <;> simp [hre0]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc
      (H m l - H l m) / 2 = ↑((H m l - H l m).im) * Complex.I / 2 := congrArg (· / 2) hsub
      _ = ↑Real.pi * Complex.I * ↑(H.riemannForm m l) := by
        rw [riemannForm_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hpi]
  have hexp_eq : Complex.exp (↑Real.pi * Complex.I * ↑(H.riemannForm m l)) *
      Complex.exp (H (l + m) 0 + H (l + m) (l + m) / 2) =
      Complex.exp (H m (0 + l) + H m m / 2) * Complex.exp (H l 0 + H l l / 2) := by
    rw [← hdiff, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [zero_add, map_zero, map_add, add_apply]
    ring
  apply mul_right_cancel₀ hexp_ne
  apply mul_right_cancel₀ hC0
  linear_combination heq - χ l * χ m * C.value 0 i * hexp_eq

/-- Any linear system carrying an `AnalyticPowerFrame` with Appell–Humbert lattice automorphy
admits `HasThetaCoords` on its own cover. -/
private lemma hasThetaCoords_of_linearSystem_and_frame (u : Uniformisation A V)
    (hlin : L.IsLinearSystem) (C : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1)
    {H : RealComplexForm V} {χ : V → ℂ} (hAH : IsAppellHumbert (L := u.lattice) H χ)
    (hshift : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) →
      C.value (z + l) i = χ l * Complex.exp (H l z + H l l / 2) * C.value z i) :
    ∃ b : V → I → ℂ, Nonempty (HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L H χ b) := by
  classical
  let e := atGeneric (O := ℂ) u.expMap
  choose k hk using fun z : V ↦ L.exists_landsIn (e z)
  let b (z : V) (j : I) : ℂ := C.value z (k z) * L.transition (k z) j (.of ℂ) (e z)
  have hb_eq (z : V) (i j : I) (hi : LandsIn (e z) (L.opens i)) :
      b z j = C.value z i * L.transition i j (.of ℂ) (e z) := by
    have hsec := (hlin.isSection j).2 (k z) i (.of ℂ) (e z) (hk z) hi
    dsimp only at hsec
    have hch := C.changeChart z (k z) i (hk z) hi
    rw [pow_one] at hch
    dsimp only [b]
    rw [hsec, ← mul_assoc, hch]
  refine ⟨b, ⟨⟨hlin, hAH, fun j ↦ ⟨?_, ?_⟩, fun z ↦ ?_⟩⟩⟩
  · intro z
    have hi := hk z
    have hhol := u.holomorphicAt z (hlin.isRegularOn_transition (k z) j) hi
    have han : AnalyticAt ℂ (fun w ↦ C.value w (k z) * L.transition (k z) j (.of ℂ) (e w)) z :=
      (C.analytic z (k z) hi).mul hhol.2
    exact (han.congr (hhol.1.mono fun w hw ↦ (hb_eq w (k z) j hw).symm)).differentiableAt
  · intro l hl z
    have hi := hk z
    have hi' : LandsIn (e (z + l)) (L.opens (k z)) := by
      dsimp only [e]
      rwa [u.atGeneric_add_of_mem l hl z]
    change b (z + l) j = χ l * Complex.exp (H l z + H l l / 2) * b z j
    rw [hb_eq (z + l) (k z) j hi', hb_eq z (k z) j hi]
    dsimp only [e]
    rw [u.atGeneric_add_of_mem l hl z, hshift l hl z (k z) hi, mul_assoc]
  · exact (hlin.isHomogeneousCoords_transition (hk z)).smul (C.unit z (k z) (hk z)).isUnit

/-- Restricting a `HasThetaCoords` presentation on a proper complex abelian variety to a finite
subcover preserves `picClass` and `HasThetaCoords`, supplying `[Fintype]` on the index type. -/
private lemma exists_finite_hasThetaCoords (u : Uniformisation A V)
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L B χ a) :
    ∃ (S : Type) (_ : Fintype S) (L' : LineBundle A.left S) (a' : V → S → ℂ),
      L'.picClass = L.picClass ∧
      Nonempty (HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L' B χ a') := by
  classical
  have hcomp : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have hcov : (Set.univ : Set A.left) ⊆ ⋃ i : I, (L.opens i : Set A.left) := by
    intro x _
    have hx : x ∈ (⨆ i, L.opens i : A.left.Opens) := by rw [L.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun i : I ↦ (L.opens i : Set A.left))
    (fun i ↦ (L.opens i).isOpen) hcov
  let L' : LineBundle A.left {i : I // i ∈ S} :=
    { opens := fun i ↦ L.opens i.1
      cover := by
        apply eq_top_iff.mpr
        intro x _
        obtain ⟨i, hiS, hxi⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hiS⟩, hxi⟩
      transition := fun i j ↦ L.transition i.1 j.1
      regular := fun i j ↦ L.regular i.1 j.1
      transition_self := fun i R x hx ↦ L.transition_self i.1 R x hx
      transition_trans := fun i j k R x hi hj hk ↦ L.transition_trans i.1 j.1 k.1 R x hi hj hk }
  have hpic : L'.picClass = L.picClass := by
    apply LineBundle.picClass_eq_iff.mpr
    refine ⟨fun p ↦ L.transition p.1.1 p.2, ⟨fun p ↦ L.regular p.1.1 p.2, fun p q R x hp hq ↦ ?_⟩,
      fun p R x hp ↦ L.isUnit_transition (landsIn_inf.mp hp).1 (landsIn_inf.mp hp).2⟩
    obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
    obtain ⟨hq1, hq2⟩ := landsIn_inf.mp hq
    change L.transition p.1.1 p.2 R x =
      (L.transition p.1.1 q.1.1 R x * L.transition q.2 p.2 R x) * L.transition q.1.1 q.2 R x
    rw [mul_right_comm, L.transition_trans p.1.1 q.1.1 q.2 R x hp1 hq1 hq2,
      L.transition_trans p.1.1 q.2 p.2 R x hp1 hq2 hp2]
  have hlin' : L'.IsLinearSystem :=
    { isRegularOn_transition := fun i j ↦ h.isLinearSystem.isRegularOn_transition i.1 j.1
      transition_eq_zero := fun j _ ht ↦ h.isLinearSystem.transition_eq_zero j.1 ht
      isHomogeneousCoords_transition := fun {R i x} hx ↦
        LineBundle.IsHomogeneousCoords.intro
          (fun j ↦ (h.isLinearSystem.isHomogeneousCoords_transition hx).landsIn_iff_isUnit j.1)
          (fun j k hu ↦ (h.isLinearSystem.isHomogeneousCoords_transition hx).transition_eq_mul_inverse hu k.1) }
  refine ⟨{i : I // i ∈ S}, inferInstance, L', fun z i ↦ a z i.1, hpic, ⟨⟨hlin', h.isAppellHumbert,
    fun i ↦ h.mem_thetaSpace i.1, fun z ↦
      LineBundle.IsHomogeneousCoords.intro
        (fun i ↦ (h.hasFieldCoords z).landsIn_iff_isUnit i.1)
        (fun i j hu ↦ (h.hasFieldCoords z).transition_eq_mul_inverse hu j.1)⟩⟩⟩

end FrameToTheta

/-! ## Section 3: Additive isomorphism of complex abelian varieties sharing a period lattice -/

section SameLatticeIso

variable {V : Type} [FinComplexSpace V]

/-- Every algebraic section evaluated through `HasThetaCoords` lies in `RealComplexForm.thetaSpace`
(requires no `ParallelogramLaw`). -/
private lemma thetaEval_mem_thetaSpace {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
    (u : Uniformisation A V) {κ : Type} {M : LineBundle A.left κ}
    {B : RealComplexForm V} {χ : V → ℂ} {θ : V → κ → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) M B χ θ) (s : M.H0 ℂ) :
    thetaEval h s ∈ RealComplexForm.thetaSpace (L := u.lattice) χ B := by
  let e := atGeneric (O := ℂ) u.expMap
  have hval := (thetaEval_eq_iff h s (thetaEval h s)).mp rfl
  constructor
  · intro z
    obtain ⟨k, hk⟩ := M.exists_landsIn (e z)
    have hhol := u.holomorphicAt z (s.property.1.1 k) hk
    have hanθ : AnalyticAt ℂ (fun w ↦ θ w k) z :=
      analyticAt_of_eventually_differentiableAt (.of_forall (h.mem_thetaSpace k).1)
    refine ((hanθ.mul hhol.2).congr (hhol.1.mono fun w hw ↦ ?_)).differentiableAt
    have hθw : θ w k ≠ 0 := ((h.hasFieldCoords w).landsIn_iff_isUnit k |>.mp hw).ne_zero
    dsimp only [Pi.mul_apply]
    rw [hval k w hθw, mul_div_cancel₀ _ hθw]
  · intro l hl z
    obtain ⟨k, hk⟩ := M.exists_landsIn (e z)
    have hθz : θ z k ≠ 0 := ((h.hasFieldCoords z).landsIn_iff_isUnit k |>.mp hk).ne_zero
    have hk' : LandsIn (e (z + l)) (M.opens k) := by
      dsimp only [e]
      rwa [u.atGeneric_add_of_mem l hl z]
    have hθzl : θ (z + l) k ≠ 0 := ((h.hasFieldCoords (z + l)).landsIn_iff_isUnit k |>.mp hk').ne_zero
    have h1 := hval k (z + l) hθzl
    have h2 := hval k z hθz
    rw [u.atGeneric_add_of_mem l hl z] at h1
    have hper : θ (z + l) k = χ l * Complex.exp (B l z + B l l / 2) * θ z k :=
      (h.mem_thetaSpace k).2 l hl z
    have hs1 : thetaEval h s (z + l) = θ (z + l) k * s.val k (.of ℂ) (e z) := by
      rw [h1, mul_div_cancel₀ _ hθzl]
    have hs2 : thetaEval h s z = θ z k * s.val k (.of ℂ) (e z) := by
      rw [h2, mul_div_cancel₀ _ hθz]
    rw [hs1, hs2, hper, mul_assoc]

/-- Basepoint-free finite family in the range of `thetaEval` defines a linear system with those
exact homogeneous coordinates on `atGeneric u.expMap`. -/
private lemma exists_linearSystem_of_thetaEval_range {A : Over (Spec (CommRingCat.of ℂ))}
    [IsAbelianScheme A] (u : Uniformisation A V) {I J : Type} [Finite J]
    {M : LineBundle A.left I} {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) M B χ a) (f : V → J → ℂ)
    (nz : ∀ z, ∃ j, f z j ≠ 0) (alg : ∀ j, (fun z ↦ f z j) ∈ (thetaEval h).range) :
    ∃ L : LineBundle A.left J, L.IsLinearSystem ∧
      ∀ z, L.IsHomogeneousCoords (atGeneric (O := ℂ) u.expMap z) (f z) := by
  classical
  let e := atGeneric (O := ℂ) u.expMap
  choose s hs using alg
  have hread (z : V) (i : I) (j : J) (hi : LandsIn (e z) (M.opens i)) :
      (s j).val i (.of ℂ) (e z) = f z j / a z i :=
    (thetaEval_eq_iff h (s j) _).mp (hs j) i z (((h.hasFieldCoords z).landsIn_iff_isUnit i).mp hi).ne_zero
  have hgen (i : I) (K : Type) [Field K] (pt : Spec (CommRingCat.of K) ⟶ A.left)
      (hpt : LandsIn pt (M.opens i)) : ∃ j : J, (s j).val i (.of K) pt ≠ 0 := by
    choose r hr using fun j ↦ ((s j).property.1.1 i).exists_ofSection
    let U := ⨆ j, A.left.basicOpen (r j)
    have hinside (k : Type) [Field k] {p : Spec (CommRingCat.of k) ⟶ A.left}
        (hp : LandsIn p (M.opens i)) (j : J) :
        p (IsLocalRing.closedPoint k) ∈ A.left.basicOpen (r j) ↔ (s j).val i _ p ≠ 0 := by
      rw [← landsIn_iff_mem, landsIn_basicOpen hp, hr j _ p hp, isUnit_iff_ne_zero]
    by_contra! hbad
    let S : Set A.left := (M.opens i : Set A.left) ∩ (U : Set A.left)ᶜ
    have hne : S.Nonempty := by
      refine ⟨pt (IsLocalRing.closedPoint K), landsIn_iff_mem.mp hpt, ?_⟩
      intro hmem
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
      exact (hinside K hpt j).mp hj (hbad j)
    obtain ⟨x, hx⟩ := exists_point_mem A ((M.opens i).isOpen.isLocallyClosed.inter
      U.isOpen.isClosed_compl.isLocallyClosed) hne
    obtain ⟨z, rfl⟩ := u.surjective x
    have hbase : e z = (u.expMap z).left := congrFun (atGeneric_eq _) z
    have hpt_eq : IsLocalRing.closedPoint ℂ = (default : Spec (CommRingCat.of ℂ)) := Subsingleton.elim _ _
    have hi : LandsIn (e z) (M.opens i) := landsIn_iff_mem.mpr (by rw [hbase, hpt_eq]; exact hx.1)
    obtain ⟨j, hj⟩ := nz z
    have hsj : (s j).val i (.of ℂ) (e z) ≠ 0 :=
      (hread z i j hi).trans_ne (div_ne_zero hj (((h.hasFieldCoords z).landsIn_iff_isUnit i).mp hi).ne_zero)
    exact hx.2 (TopologicalSpace.Opens.mem_iSup.mpr ⟨j, by
      simpa only [hbase, hpt_eq] using (hinside ℂ hi j).mpr hsj⟩)
  obtain ⟨p, _, hc⟩ := M.exists_picClass_eq_pull_hyperplane (𝟙 _)
    (fun j ↦ (s j).property.1) (fun i K _ pt hpt ↦ by simpa using hgen i K pt (by simpa using hpt))
  refine ⟨_, ProjSpace.isLinearSystem_hyperplaneBundle.pull p, fun z ↦ ?_⟩
  obtain ⟨i, hi⟩ := M.exists_landsIn (e z)
  have ha := ((h.hasFieldCoords z).landsIn_iff_isUnit i).mp hi
  have hcoords := (hc i _ _ hi).smul ha
  convert hcoords using 1
  ext j
  change f z j = a z i * (s j).val i (.of ℂ) (e z)
  rw [hread z i j hi, mul_div_cancel₀ _ ha.ne_zero]

/-- All complex points separate a reduced scheme locally of finite type over `ℂ`. -/
private lemma separating_complex_points (Z : Over (Spec (CommRingCat.of ℂ))) [IsReduced Z.left]
    [LocallyOfFiniteType Z.hom] :
    IsSeparatingFamily (fun x : ComplexPoint Z ↦ x.left) := by
  refine ⟨inferInstance, dense_iff_inter_open.mpr fun U hU hn ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_point_mem Z hU.isLocallyClosed hn
  exact ⟨_, hx, x, congrArg x.left (Subsingleton.elim (α := Spec (CommRingCat.of ℂ)) _ _)⟩

/-- On a proper morphism between schemes locally of finite type over `ℂ`, finiteness of complex
fibres implies `LocallyQuasiFinite`. -/
private lemma locallyQuasiFinite_of_finite_complex_fibres
    {Q Y : Over (Spec (CommRingCat.of ℂ))} (π : Q ⟶ Y) [IsProper π.left]
    [LocallyOfFiniteType Q.hom] [LocallyOfFiniteType Y.hom]
    (hfin : ∀ x : ComplexPoint Q, Finite {y : ComplexPoint Q // y ≫ π = x ≫ π}) :
    LocallyQuasiFinite π.left := by
  let c := IsLocalRing.closedPoint ℂ
  have hclosed {A : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType A.hom] (x : ComplexPoint A) :
      IsClosed ({x.left c} : Set A.left) :=
    ((pointEquivClosedPoint A.hom) ⟨x.left, Over.w x⟩).property
  apply π.left.quasiFiniteLocus_eq_top_iff.mp
  apply top_le_iff.mp
  intro y _
  by_contra hy
  obtain ⟨x, hx⟩ := exists_point_mem Q π.left.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
    (show ((π.left.quasiFiniteLocus : Set Q.left)ᶜ).Nonempty from ⟨y, hy⟩)
  have hxc : x.left c ∉ π.left.quasiFiniteLocus := by
    change x.left (default : Spec (CommRingCat.of ℂ)) ∉ π.left.quasiFiniteLocus at hx
    simpa only [Subsingleton.elim c (default : Spec (CommRingCat.of ℂ))] using hx
  apply hxc
  let F := {z : ComplexPoint Q // z ≫ π = x ≫ π}
  have : Finite F := hfin x
  let pts : F → Q.left := fun a ↦ a.val.left c
  have hcl : IsClosed (Set.range pts) := by
    rw [Set.range_eq_iUnion]
    exact isClosed_iUnion_of_finite fun a ↦ hclosed a.val
  let W : Set Q.left := π.left ⁻¹' {(x ≫ π).left c}
  have hw : IsClosed W := (hclosed (x ≫ π)).preimage π.left.continuous
  have hsub : W ⊆ Set.range pts := by
    intro w hw'
    by_contra hn
    obtain ⟨z, hz⟩ := exists_point_mem Q (hw.isLocallyClosed.inter hcl.isOpen_compl.isLocallyClosed)
      (show (W ∩ (Set.range pts)ᶜ).Nonempty from ⟨w, hw', hn⟩)
    have hz' : z.left c ∈ W ∩ (Set.range pts)ᶜ := by
      simpa only [Subsingleton.elim c (default : Spec (CommRingCat.of ℂ))] using hz
    have heq : z ≫ π = x ≫ π := Over.OverMorphism.ext
      (ext_of_apply_closedPoint_eq Y.hom (Over.w _) (Over.w _) hz'.1)
    exact hz'.2 ⟨⟨z, heq⟩, rfl⟩
  have hfin_pre : (π.left ⁻¹' {π.left (x.left c)}).Finite := (Set.finite_range pts).subset hsub
  have : Finite (π.left.fiber (π.left (x.left c))) :=
    (π.left.fiberHomeo _).finite_iff.mpr hfin_pre.to_subtype
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- **Additive isomorphism of complex abelian varieties sharing a period lattice:**
given two complex abelian varieties `Q, Y` with uniformisations `uQ, uY` on the same finite
coordinate space `X → ℂ` and equal period lattices `uQ.lattice = uY.lattice`, where `Q` carries a
projective embedding with the `ParallelogramLaw` and `Y` carries a finite projective embedding
`N_Y` and a positive theta presentation `A_Y` with `(N_Y.pow m).picClass = (A_Y.pow r).picClass`
(`m ≠ 0`, `1 < r`), there is an additive isomorphism `e : Q ≅ Y` intertwining `uQ.expMap` and
`uY.expMap`. -/
private lemma exists_additive_iso_of_same_lattice {X : Type} [Fintype X]
    {Q Y : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [IsAbelianScheme Y]
    (uQ : Uniformisation Q (X → ℂ)) (uY : Uniformisation Y (X → ℂ))
    (hlat : uQ.lattice = uY.lattice)
    {IQ J IA : Type} [Finite IQ] [Finite J]
    {NQ : LineBundle Q.left IQ} (embQ : NQ.IsProjEmbedding Q.hom)
    (parQ : NQ.picClass.ParallelogramLaw)
    {NY : LineBundle Y.left J} (embY : NY.IsProjEmbedding Y.hom)
    {AY : LineBundle Y.left IA} {T : RealComplexForm (X → ℂ)} {α : (X → ℂ) → ℂ}
    {a : (X → ℂ) → IA → ℂ}
    (hA : HasThetaCoords uY.lattice (atGeneric (O := ℂ) uY.expMap) AY T α a) [IsPosRiemann T]
    {m r : ℕ} (hm : m ≠ 0) (hr : 1 < r)
    (hpow : (NY.pow m).picClass = (AY.pow r).picClass) :
    ∃ e : Q ≅ Y, IsAdditive e.hom ∧ IsAdditive e.inv ∧
      ∀ z : X → ℂ, uQ.expMap z ≫ e.hom = uY.expMap z := by
  let M := NY.pow m
  have embM : M.IsProjEmbedding Y.hom := embY.pow hm
  obtain ⟨F, w, hw, readF⟩ := exists_isSectionLift (𝟙 Y) (L := M) (N := AY.pow r)
    (by simpa [M] using hpow.symm)
  let eY := atGeneric (O := ℂ) uY.expMap
  let eQ := atGeneric (O := ℂ) uQ.expMap
  let hAr := hA.pow r
  let g (z : X → ℂ) (idx : Fin m → J) : ℂ :=
    thetaEval hAr (F (coordSection embM.isLinearSystem idx)) z
  have hg_coords (z : X → ℂ) : M.IsHomogeneousCoords (eY z) (g z) := by
    obtain ⟨j, hj⟩ := M.exists_landsIn (eY z)
    obtain ⟨k, hk⟩ := (AY.pow r).exists_landsIn (eY z)
    have hak : (∏ t : Fin r, a z (k t)) ≠ 0 :=
      ((hAr.hasFieldCoords z).landsIn_iff_isUnit k |>.mp hk).ne_zero
    have hw_ne : w (k, j) (.of ℂ) (eY z) ≠ 0 := by
      have hkj : LandsIn (eY z) (((AY.pow r).mul (M.pull (Over.Hom.left (𝟙 Y))).inv).opens (k, j)) :=
        landsIn_inf.mpr ⟨hk, by simpa using hj⟩
      exact (hw.2 (k, j) _ _ hkj).ne_zero
    have hc : (∏ t : Fin r, a z (k t)) * w (k, j) (.of ℂ) (eY z) ≠ 0 := mul_ne_zero hak hw_ne
    have hbase := (embM.isLinearSystem.isHomogeneousCoords_transition hj).smul hc.isUnit
    convert hbase using 1
    ext idx
    have h1 := (thetaEval_eq_iff hAr (F (coordSection embM.isLinearSystem idx)) _).mp rfl k z hak
    have h2 := readF (coordSection embM.isLinearSystem idx) k j (.of ℂ) (eY z) hk (by simpa using hj)
    simp only [Over.id_left, Category.comp_id] at h2
    change g z idx = ((∏ t : Fin r, a z (k t)) * w (k, j) (.of ℂ) (eY z)) * M.transition j idx (.of ℂ) (eY z)
    have h3 : g z idx = (∏ t : Fin r, a z (k t)) * (F (coordSection embM.isLinearSystem idx)).val k (.of ℂ) (eY z) := by
      rw [h1, mul_div_cancel₀ _ hak]
    rw [h3, h2, coordSection_val, mul_assoc]
  have hg_mem (idx : Fin m → J) :
      (fun z ↦ g z idx) ∈ RealComplexForm.thetaSpace (L := uY.lattice) (α ^ r) (r • T) :=
    thetaEval_mem_thetaSpace uY hAr (F (coordSection embM.isLinearSystem idx))
  obtain ⟨BQ, χQ, θQ, auxQ, hposQ⟩ := uQ.appell_humbert embQ parQ
  have htarget : IsAppellHumbert (L := uQ.lattice) T α := hlat ▸ hA.isAppellHumbert
  obtain ⟨IL, _, LQ, fL, cL, hran⟩ := exists_algebraic_theta_power uQ auxQ parQ htarget r hr
  have hg_alg (idx : Fin m → J) : (fun z ↦ g z idx) ∈ (thetaEval cL).range :=
    hran (hlat ▸ hg_mem idx)
  obtain ⟨MQ, hMQ_lin, hMQ_coords⟩ := exists_linearSystem_of_thetaEval_range uQ cL g
    (fun z ↦ (hg_coords z).exists_ne_zero) hg_alg
  have sepQ := isSeparatingFamily_atGeneric_of_surjective uQ.surjective
  rw [atGeneric_eq] at sepQ
  simp only [atGeneric_eq] at hMQ_coords hg_coords
  obtain ⟨f, hf_exp, _⟩ := sepQ.exists_map_of_coords (p := uY.expMap) hMQ_lin embM hMQ_coords hg_coords
  -- `f` is additive via the square uniformisation `uQ.square embQ`.
  have hf_add : IsAdditive f := by
    apply isAdditive_of_universal
    let : IsAbelianScheme (Q ⊗ Q) := IsAbelianScheme.prod
    have sepSq := isSeparatingFamily_atGeneric_of_surjective (uQ.square embQ).surjective
    rw [atGeneric_eq] at sepSq
    refine sepSq.hom_ext fun z ↦ ?_
    simp only [comp_add, ← Category.assoc]
    rw [uQ.square_expMap_fst embQ, uQ.square_expMap_snd embQ, ← map_add, hf_exp, hf_exp, hf_exp,
      map_add]
  -- `f` is proper, locally quasi-finite (subsingleton complex fibres), and surjective -> `IsIsogeny f`.
  have hf_prop : IsProper f.left := by
    have : IsProper (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp f.left Y.hom
  have hf_inj_pt : Function.Injective (fun x : ComplexPoint Q ↦ x ≫ f) := by
    intro x₁ x₂ hx
    obtain ⟨z₁, rfl⟩ := uQ.surjective x₁
    obtain ⟨z₂, rfl⟩ := uQ.surjective x₂
    dsimp only at hx
    rw [hf_exp, hf_exp] at hx
    have hdiff : z₁ - z₂ ∈ uQ.lattice := by
      rw [hlat, uY.eq_zero_iff, map_sub, sub_eq_zero]
      exact hx
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (uQ.eq_zero_iff _).mp hdiff)
  have hf_lqf : LocallyQuasiFinite f.left := by
    refine locallyQuasiFinite_of_finite_complex_fibres f fun x ↦ ?_
    have : Subsingleton {y : ComplexPoint Q // y ≫ f = x ≫ f} :=
      ⟨fun a b ↦ Subtype.ext (hf_inj_pt (a.2.trans b.2.symm))⟩
    infer_instance
  have hf_surj : Surjective f.left := by
    have hsepY := isSeparatingFamily_atGeneric_of_surjective uY.surjective
    rw [atGeneric_eq] at hsepY
    have hdom : IsDominant f.left := by
      refine ⟨hsepY.2.mono ?_⟩
      rintro _ ⟨z, rfl⟩
      refine ⟨(uQ.expMap z).left (IsLocalRing.closedPoint ℂ), ?_⟩
      change ((uQ.expMap z).left ≫ f.left) (IsLocalRing.closedPoint ℂ) =
        (uY.expMap z).left (IsLocalRing.closedPoint ℂ)
      rw [← Over.comp_left, hf_exp]
    exact surjective_of_isDominant_of_isClosed_range f.left f.left.isClosedMap.isClosed_range
  have : IsIsogeny f := isIsogeny_of_locallyQuasiFinite f hf_lqf hf_surj
  -- Kernel of `f` is reduced (Cartier) and has only the zero `ℂ`-point, hence is trivial -> inverse `j`.
  obtain ⟨K_ring, ι, hfinK, _, _, hι_zero, hι_ker⟩ := exists_finite_kernel_ring (f := f) inferInstance
  have : _root_.IsReduced K_ring := ⟨fun {x} hn ↦ by
    by_contra hx
    obtain ⟨o, ho⟩ := cartier ℂ (Over.mono_of_mono_left ι) (fun a b c ↦
      hι_ker _ (by simp [add_comp, AddGrpObj.sub_comp, hι_zero])) hx
    exact ho (isNilpotent_iff_eq_zero.mp (hn.map o))⟩
  let H := specOver ℂ K_ring
  have : IsReduced H.left := inferInstanceAs (IsReduced (Spec (.of K_ring)))
  have : IsFinite H.hom := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr hfinK)
  have hι_eq_zero : ι = 0 := by
    refine (separating_complex_points H).hom_ext fun p ↦ ?_
    apply hf_inj_pt
    dsimp only
    rw [Category.assoc, hι_zero, AddMonObj.comp_zero, AddMonObj.comp_zero, AddMonObj.zero_comp]
  obtain ⟨j, hj_add, hfj⟩ := exists_isAdditive_comp_eq_of_isIsogeny f (𝟙 Q) fun S _ _ _ _ _ y hy ↦ by
    obtain ⟨d, rfl⟩ := hι_ker y hy
    simp [hι_eq_zero]
  have hjf : j ≫ f = 𝟙 Y := by
    have hsepY := isSeparatingFamily_atGeneric_of_surjective uY.surjective
    rw [atGeneric_eq] at hsepY
    refine hsepY.hom_ext fun z ↦ ?_
    calc
      uY.expMap z ≫ (j ≫ f) = (uQ.expMap z ≫ f) ≫ (j ≫ f) := by rw [hf_exp]
      _ = uQ.expMap z ≫ (f ≫ j) ≫ f := by simp only [Category.assoc]
      _ = uQ.expMap z ≫ f := by rw [hfj, Category.id_comp]
      _ = uY.expMap z ≫ 𝟙 Y := by rw [hf_exp, Category.comp_id]
  exact ⟨⟨f, j, hfj, hjf⟩, hf_add, hj_add, hf_exp⟩

end SameLatticeIso

/-! ## Section 4: Complex-fibre and integral `CubeLaw` from `HasMarkedThetaPowers` -/

section MainCube

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- On a positive-dimensional uniformised complex abelian variety, a projective embedding of class
`d • c` must have `d ≠ 0`. -/
private lemma degree_ne_zero_of_isProjEmbedding {V : Type} [FinComplexSpace V] [Nontrivial V]
    {Y : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y]
    (u : Uniformisation Y V) {I J : Type} {L : LineBundle Y.left I} {N : LineBundle Y.left J}
    {d : ℕ} (hN : N.picClass = d • L.picClass) (emb : N.IsProjEmbedding Y.hom) : d ≠ 0 := by
  classical
  rintro rfl
  rw [zero_smul] at hN
  obtain ⟨w, hw⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero hN
  let e := atGeneric (O := ℂ) u.expMap
  choose k hk using fun z : V ↦ N.exists_landsIn (e z)
  let f (j : J) (z : V) : ℂ :=
    (coordSection emb.isLinearSystem j).val (k z) (.of ℂ) (e z) / w (k z) (.of ℂ) (e z)
  have hf_eq (j : J) (z : V) (i : J) (hi : LandsIn (e z) (N.opens i)) :
      f j z = (coordSection emb.isLinearSystem j).val i (.of ℂ) (e z) / w i (.of ℂ) (e z) := by
    have hs := (coordSection emb.isLinearSystem j).property.1.2 (k z) i (.of ℂ) (e z) (hk z) hi
    have htr := hw.1.2 (k z) i (.of ℂ) (e z) (hk z) hi
    have hwk : w (k z) (.of ℂ) (e z) ≠ 0 := (hw.2 _ _ _ (hk z)).ne_zero
    have hwi : w i (.of ℂ) (e z) ≠ 0 := (hw.2 _ _ _ hi).ne_zero
    have ht_ne : N.transition (k z) i (.of ℂ) (e z) ≠ 0 := (N.isUnit_transition (hk z) hi).ne_zero
    dsimp only [f]
    rw [hs, htr, mul_div_mul_left _ _ ht_ne]
  have hf_const (j : J) (z : V) : f j z = f j 0 := by
    have hdiff : Differentiable ℂ (f j) := fun z₀ ↦ by
      have h1 := u.holomorphicAt z₀ ((coordSection emb.isLinearSystem j).property.1.1 (k z₀)) (hk z₀)
      have h2 := u.holomorphicAt z₀ (hw.1.1 (k z₀)) (hk z₀)
      have hwk : w (k z₀) (.of ℂ) (e z₀) ≠ 0 := (hw.2 _ _ _ (hk z₀)).ne_zero
      refine ((h1.2.div h2.2 hwk).congr ?_).differentiableAt
      filter_upwards [h1.1, h2.1] with w' hw1 _
      exact (hf_eq j w' (k z₀) hw1).symm
    have hper : ∀ (z l : V), l ∈ u.lattice → ‖f j (z + l)‖ = ‖f j z‖ := fun z l hl ↦ by
      congr 1
      have hi' : LandsIn (e (z + l)) (N.opens (k z)) := by
        dsimp only [e]
        rw [u.atGeneric_add_of_mem l hl z]
        exact hk z
      rw [hf_eq j (z + l) (k z) hi', hf_eq j z (k z) (hk z)]
      dsimp only [e]
      rw [u.atGeneric_add_of_mem l hl z]
    have hcomp : IsCompact (Set.range fun z : V ↦ ‖f j z‖) :=
      IsZLattice.isCompact_range_of_periodic u.lattice _ hdiff.continuous.norm hper
    obtain ⟨C, hC⟩ := hcomp.bddAbove
    exact hdiff.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨C, Set.forall_mem_range.mpr fun v ↦ hC ⟨v, rfl⟩⟩) z 0
  have hcoords (z : V) : N.IsHomogeneousCoords (e z) (fun j ↦ f j 0) := by
    have hwk : w (k z) (.of ℂ) (e z) ≠ 0 := (hw.2 _ _ _ (hk z)).ne_zero
    have hbase := (emb.isLinearSystem.isHomogeneousCoords_transition (hk z)).smul (inv_ne_zero hwk).isUnit
    convert hbase using 1
    ext j
    rw [← hf_const j z]
    simp [f, coordSection_val, div_eq_inv_mul]
  have hall_mem (z : V) : z ∈ u.lattice := by
    rw [u.eq_zero_iff]
    have h1 : e z = e 0 := by
      have hsame : e z ≫ Y.hom = e 0 ≫ Y.hom := by
        simp only [e, atGeneric_eq, Over.w]
      exact emb.eq_of_isHomogeneousCoords hsame (hcoords z) (hcoords 0) (N.exists_landsIn _)
    have h2 : u.expMap z = u.expMap 0 := Over.OverMorphism.ext (by simpa [e, atGeneric_eq] using h1)
    rwa [map_zero] at h2
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hdisc : IsOpen ({(⟨0, u.lattice.zero_mem⟩ : u.lattice)} : Set u.lattice) :=
    isOpen_discrete _
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hdisc
  have h0U : (0 : V) ∈ U := by
    have : (⟨0, u.lattice.zero_mem⟩ : u.lattice) ∈ Subtype.val ⁻¹' U := hU_eq.symm ▸ Set.mem_singleton _
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / ε)
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  let z : V := (((n + 1 : ℕ) : ℂ)⁻¹) • v
  have hz_norm : ‖z‖ < ε := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hlt : ‖v‖ < (n + 1 : ℕ) * ε := by
      have : ‖v‖ / ε < (n + 1 : ℕ) := lt_of_lt_of_le hn (by exact_mod_cast Nat.le_succ n)
      exact (div_lt_iff₀ hε).mp this
    rw [inv_mul_lt_iff₀ hn_pos]
    simpa [mul_comm] using hlt
  have hz_mem : z ∈ U := hball (by simpa [Metric.mem_ball, dist_zero_right] using hz_norm)
  have hz_zero : (⟨z, hall_mem z⟩ : u.lattice) = ⟨0, u.lattice.zero_mem⟩ := by
    have : (⟨z, hall_mem z⟩ : u.lattice) ∈ Subtype.val ⁻¹' U := hz_mem
    rwa [hU_eq, Set.mem_singleton_iff] at this
  have hz0 : z = 0 := congrArg Subtype.val hz_zero
  have hinv_ne : (((n + 1 : ℕ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  exact hv ((smul_eq_zero.mp hz0).resolve_left hinv_ne)

/-- **Common complex-fibre extraction from consecutive marked theta powers:**
constructs an additive isomorphism `e : P.cmVariety s ≅ Y` intertwining `uQ.expMap` and `u.expMap`,
together with finite `HasThetaCoords` presentations of `(d + 1) • (L.pull e.hom.left)` and
`d • (L.pull e.hom.left)` with exact Fock Hermitian forms `(d + 1) • fockForm` and `d • fockForm`. -/
private theorem exists_cmVariety_thetaPowers (P : Parameters k) (s : ℕ)
    {Y : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y]
    {I J : Type} [Finite J] {L : LineBundle Y.left I} {N : LineBundle Y.left J}
    (u : Uniformisation Y (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    {d : ℕ} (hN : N.picClass = d • L.picClass) (emb : N.IsProjEmbedding Y.hom)
    (upper : HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u.expMap) (d + 1)) :
    ∃ (e : P.cmVariety s ≅ Y),
      IsAdditive e.hom ∧ IsAdditive e.inv ∧
      (∀ z, (P.cmVarietyUniformisation s).expMap z ≫ e.hom = u.expMap z) ∧
      ∃ (SA : Type) (_ : Finite SA) (Afin : LineBundle (P.cmVariety s).left SA)
        (αA : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ)
        (afin : (InfinitePlace (P.E s) × Unit → ℂ) → SA → ℂ)
        (χN : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ)
        (bN : (InfinitePlace (P.E s) × Unit → ℂ) → J → ℂ),
        Afin.picClass = (d + 1) • (L.pull e.hom.left).picClass ∧
        Nonempty (HasThetaCoords (P.cmVarietyUniformisation s).lattice
          (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap)
          Afin ((d + 1) • fockForm (InfinitePlace (P.E s) × Unit)) αA afin) ∧
        Nonempty (HasThetaCoords (P.cmVarietyUniformisation s).lattice
          (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap)
          (N.pull e.hom.left) (d • fockForm (InfinitePlace (P.E s) × Unit)) χN bN) := by
  classical
  let V := InfinitePlace (P.E s) × Unit → ℂ
  have : Nontrivial V := by
    obtain ⟨v₀⟩ : Nonempty (InfinitePlace (P.E s)) := inferInstance
    exact ⟨⟨0, fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h (v₀, ())).symm⟩⟩
  have hd : d ≠ 0 := degree_ne_zero_of_isProjEmbedding u hN emb
  obtain ⟨IA, A, a, T, α, hA_cls, ⟨hA_raw⟩, hR⟩ := upper
  have hA : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) A T α a := lat.symm ▸ hA_raw
  have hposT : IsPosRiemann T := by
    have hposF : IsPosRiemann ((d + 1) • fockForm (InfinitePlace (P.E s) × Unit)) :=
      isPosRiemann_fockForm.nsmul (Nat.succ_ne_zero d)
    refine ⟨fun v hv ↦ ?_⟩
    rw [hR, ← map_nsmul]
    exact hposF.riemannForm_pos v hv
  -- Step 1: build the additive isomorphism `e : P.cmVariety s ≅ Y` intertwining the exponentials.
  let Q := P.cmVariety s
  let uQ := P.cmVarietyUniformisation s
  have hlat_eq : uQ.lattice = u.lattice := (P.lattice_cmVarietyUniformisation s).trans lat.symm
  have hpow_match : (N.pow (2 * (d + 1))).picClass = (A.pow (2 * d)).picClass := by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, hN, hA_cls, smul_smul, smul_smul]
    congr 1
    ring
  obtain ⟨e, he_add, heinv_add, he_exp⟩ :=
    exists_additive_iso_of_same_lattice uQ u hlat_eq
      (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s)
      emb hA (by omega : 2 * (d + 1) ≠ 0) (by omega : 1 < 2 * d) hpow_match
  -- Step 2: pull `L`, `N`, `A` back to `Q = P.cmVariety s`.
  let LQ := L.pull e.hom.left
  let NQ := N.pull e.hom.left
  let AQ := A.pull e.hom.left
  have hNQ_cls : NQ.picClass = d • LQ.picClass := by
    simp only [NQ, LQ, ← Pic.pull_picClass, hN, map_nsmul]
  have hAQ_cls : AQ.picClass = (d + 1) • LQ.picClass := by
    simp only [AQ, LQ, ← Pic.pull_picClass, hA_cls, map_nsmul]
  have hAQ_theta : HasThetaCoords uQ.lattice (atGeneric (O := ℂ) uQ.expMap) AQ T α a := by
    have h1 := hA.pull (e' := atGeneric (O := ℂ) uQ.expMap) (f := e.hom.left)
      (ContinuousLinearMap.id ℂ V)
      (fun z ↦ by
        change atGeneric (O := ℂ) u.expMap z = atGeneric (O := ℂ) uQ.expMap z ≫ e.hom.left
        simp only [atGeneric_eq, ← Over.comp_left, he_exp])
      (fun l hl ↦ hlat_eq ▸ hl)
    have hpf : T.pullForm (ContinuousLinearMap.id ℂ V) = T := by
      ext x y
      rfl
    have hid : ⇑(ContinuousLinearMap.id ℂ V) = id := rfl
    simpa only [hpf, hid, Function.comp_id] using h1
  -- Step 3: `AQ` restricted to a finite subcover, gauge-adjusted to `(d + 1) • fockForm`.
  obtain ⟨SA, _, Afin, afin, hAfin_cls, ⟨hAfin_theta⟩⟩ := exists_finite_hasThetaCoords uQ hAQ_theta
  have hsym_fock (m : ℕ) (x y : V) :
      (((m • fockForm (InfinitePlace (P.E s) × Unit)) x y)).re =
        (((m • fockForm (InfinitePlace (P.E s) × Unit)) y x)).re := by
    have h1 : (fockForm (InfinitePlace (P.E s) × Unit) x y).re =
        (fockForm (InfinitePlace (P.E s) × Unit) y x).re :=
      (isAppellHumbert_realLattice (New.Space.cmActionFock_traceOneStarInt (P.E s) Unit)).re_symm x y
    simp only [_root_.smul_apply, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, h1]
  have hR_A : T.riemannForm = ((d + 1) • fockForm (InfinitePlace (P.E s) × Unit)).riemannForm := by
    rw [hR, ← map_nsmul]
  have hAfin_fock := AppellHumbertLine.CoverFrame.changeForm hAfin_theta (hsym_fock (d + 1)) hR_A
  -- Step 4: extract a `(d + 1)`-th root `AnalyticPowerFrame` on `NQ` to obtain `HasThetaCoords` on `NQ`.
  have htransport_cls : d • AQ.picClass = (d + 1) • NQ.picClass := by
    rw [hAQ_cls, hNQ_cls, smul_smul, smul_smul, Nat.mul_comm]
  let FA := (analyticFrameOfThetaCoords hAQ_theta).pow d (Nat.one_mul d)
  obtain ⟨PN, wN, _, hwN⟩ := FA.exists_transport htransport_cls uQ.holomorphicAt
  obtain ⟨CN, hCN_pow⟩ := PN.exists_root uQ.holomorphicAt (Nat.succ_ne_zero d)
  let HN : RealComplexForm V := ((d : ℝ) / (d + 1 : ℝ)) • T
  have hHN_re : ∀ x y : V, (HN x y).re = (HN y x).re := fun x y ↦ by
    simp only [HN, smul_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hAQ_theta.isAppellHumbert.re_symm x y]
  have hHN_mul (x y : V) : ((d + 1 : ℕ) : ℂ) * HN x y = (d : ℂ) * T x y := by
    simp only [HN, smul_apply, Complex.real_smul]
    have hd1 : ((d : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
    push_cast
    field_simp [hd1]
  have hCN_shift_exists (l : V) (hl : l ∈ uQ.lattice) :
      ∃ χl : ℂ, ‖χl‖ = 1 ∧ ∀ z j, LandsIn (atGeneric (O := ℂ) uQ.expMap z) (NQ.opens j) →
        CN.value (z + l) j = χl * Complex.exp (HN l z + HN l l / 2) * CN.value z j := by
    obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq (α l ^ d) (Nat.succ_pos d)
    have hβ₀_norm : ‖β₀‖ = 1 := by
      have h1 : ‖β₀‖ ^ (d + 1) = 1 := by
        rw [← norm_pow, hβ₀, norm_pow, hAQ_theta.isAppellHumbert.norm_eq_one l hl, one_pow]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero d)).mp h1
    have hβ₀_ne : β₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hβ₀_norm]; exact one_ne_zero)
    let ml (z : V) : ℂ := β₀ * Complex.exp (HN l z + HN l l / 2)
    have hml_an (z : V) : AnalyticAt ℂ ml z :=
      analyticAt_const.mul (((HN l).analyticAt z).add analyticAt_const).cexp
    have hml_ne (z : V) : ml z ≠ 0 := mul_ne_zero hβ₀_ne (Complex.exp_ne_zero _)
    obtain ⟨ε, hε, htrans⟩ := CN.period_of_power (Nat.succ_ne_zero d) uQ.holomorphicAt
      (uQ.atGeneric_add_of_mem l hl) hml_an hml_ne (by
        intro z j hj
        obtain ⟨k, hk⟩ := AQ.exists_landsIn (atGeneric (O := ℂ) uQ.expMap z)
        have hper := uQ.atGeneric_add_of_mem l hl z
        have hj' : LandsIn (atGeneric (O := ℂ) uQ.expMap (z + l)) (NQ.opens j) := hper.symm ▸ hj
        have hk' : LandsIn (atGeneric (O := ℂ) uQ.expMap (z + l)) (AQ.opens k) := hper.symm ▸ hk
        rw [hCN_pow (z + l) j hj', mul_pow, hCN_pow z j hj, hwN z k j hk hj, hwN (z + l) k j hk' hj',
          hper]
        change a (z + l) k ^ d * _ = _ * (a z k ^ d * _)
        have hshift_a : a (z + l) k = α l * Complex.exp (T l z + T l l / 2) * a z k :=
          (hAQ_theta.mem_thetaSpace k).2 l hl z
        rw [hshift_a, mul_pow, mul_pow, ← Complex.exp_nat_mul]
        have hml_pow : ml z ^ (d + 1) = α l ^ d * Complex.exp ((d : ℂ) * (T l z + T l l / 2)) := by
          dsimp only [ml]
          rw [mul_pow, hβ₀, ← Complex.exp_nat_mul]
          congr 2
          linear_combination hHN_mul l z + hHN_mul l l / 2
        rw [hml_pow]
        ring)
    have hε_norm : ‖ε‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero d)).mp (by rw [← norm_pow, hε, norm_one])
    refine ⟨ε * β₀, by rw [norm_mul, hε_norm, hβ₀_norm, one_mul], fun z j hj ↦ ?_⟩
    rw [htrans z j hj]
    dsimp only [ml]
    ring
  choose χN_raw hχN_spec using hCN_shift_exists
  let χN (l : V) : ℂ := if hl : l ∈ uQ.lattice then χN_raw l hl else 1
  have hχN_norm (l : V) (hl : l ∈ uQ.lattice) : ‖χN l‖ = 1 := by
    simp only [χN, dite_eq_left hl]
    exact (hχN_spec l hl).1
  have hχN_shift (l : V) (hl : l ∈ uQ.lattice) (z : V) (j : J)
      (hj : LandsIn (atGeneric (O := ℂ) uQ.expMap z) (NQ.opens j)) :
      CN.value (z + l) j = χN l * Complex.exp (HN l z + HN l l / 2) * CN.value z j := by
    simp only [χN, dite_eq_left hl]
    exact (hχN_spec l hl).2 z j hj
  have hAH_N : IsAppellHumbert (L := uQ.lattice) HN χN :=
    isAppellHumbert_of_frame_period uQ CN hHN_re hχN_norm hχN_shift
  obtain ⟨bN, ⟨hNQ_theta⟩⟩ :=
    hasThetaCoords_of_linearSystem_and_frame uQ (emb.isLinearSystem.pull e.hom.left) CN hAH_N hχN_shift
  have hR_N : HN.riemannForm = (d • fockForm (InfinitePlace (P.E s) × Unit)).riemannForm := by
    rw [map_nsmul]
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    have hT_eq : T.riemannForm x y = ((d + 1 : ℕ) : ℝ) * (fockForm (InfinitePlace (P.E s) × Unit)).riemannForm x y := by
      have h1 := LinearMap.congr_fun (LinearMap.congr_fun hR x) y
      simpa only [LinearMap.smul_apply, nsmul_eq_mul] using h1
    have hmul : ((d + 1 : ℕ) : ℝ) * HN.riemannForm x y = (d : ℝ) * T.riemannForm x y := by
      rw [riemannForm_def, riemannForm_def]
      have hsub : ((d + 1 : ℕ) : ℂ) * (HN x y - HN y x) = (d : ℂ) * (T x y - T y x) := by
        linear_combination hHN_mul x y - hHN_mul y x
      have him := congrArg Complex.im hsub
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] at him
      field_simp [Real.pi_ne_zero]
      exact him
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have h4 : HN.riemannForm x y = (d : ℝ) * (fockForm (InfinitePlace (P.E s) × Unit)).riemannForm x y := by
      apply mul_left_cancel₀ hd1
      rw [hmul, hT_eq]
      ring
    simpa only [LinearMap.smul_apply, nsmul_eq_mul] using h4
  have hNQ_fock := AppellHumbertLine.CoverFrame.changeForm hNQ_theta (hsym_fock d) hR_N
  exact ⟨e, he_add, heinv_add, he_exp, SA, inferInstance, Afin, α, _, χN, _,
    hAfin_cls.trans hAQ_cls, ⟨hAfin_fock⟩, ⟨hNQ_fock⟩⟩

/-- **Complex-fibre `Pic.CubeLaw` from consecutive marked theta powers (ZERO auxiliary
`ParallelogramLaw`, ZERO `HasTraceOnePicardLaw`):**
for any complex abelian variety `Y` uniformised by `ℂ^(Φ × Unit)` with lattice
`realLattice (P.E s) Unit`, a line bundle `L` on `Y`, a finite projective embedding `N` of class
`d • L.picClass`, and `HasPolarizedProjectivePower (E := P.E s) L (atGeneric u.expMap) (d + 1)`,
`L.picClass.CubeLaw` holds unconditionally. -/
theorem cubeLaw_of_markedThetaPowers_complex (P : Parameters k) (s : ℕ)
    {Y : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y]
    {I J : Type} [Finite J] {L : LineBundle Y.left I} {N : LineBundle Y.left J}
    (u : Uniformisation Y (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    {d : ℕ} (hN : N.picClass = d • L.picClass) (emb : N.IsProjEmbedding Y.hom)
    (upper : HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u.expMap) (d + 1)) :
    L.picClass.CubeLaw := by
  obtain ⟨e, he_add, heinv_add, -, SA, _, Afin, αA, afin, χN, bN, hAfin_cls, ⟨hAfin_fock⟩, ⟨hNQ_fock⟩⟩ :=
    exists_cmVariety_thetaPowers P s u lat hN emb upper
  let Q := P.cmVariety s
  let uQ := P.cmVarietyUniformisation s
  let LQ := L.pull e.hom.left
  have hNQ_cls : (N.pull e.hom.left).picClass = d • LQ.picClass := by
    simp only [LQ, ← Pic.pull_picClass, hN, map_nsmul]
  have hcubeA : ((d + 1) • LQ.picClass).CubeLaw := by
    rw [← hAfin_cls]
    exact cubeLaw_of_thetaCoords uQ (P.isProjEmbedding_cmVarietyBundle s)
      (P.parallelogramLaw_cmVarietyBundle s) hAfin_fock
  have hcubeN : (d • LQ.picClass).CubeLaw := by
    rw [← hNQ_cls]
    exact cubeLaw_of_thetaCoords uQ (P.isProjEmbedding_cmVarietyBundle s)
      (P.parallelogramLaw_cmVarietyBundle s) hNQ_fock
  have hcube_LQ : LQ.picClass.CubeLaw := by
    intro T x y z
    have h1 := hcubeA x y z
    have h2 := hcubeN x y z
    simp only [Pic.atPoint, succ_nsmul, map_add, map_nsmul] at h1 h2 ⊢
    linear_combination (norm := abel) h1 - h2
  have hpull_eq : LQ.picClass.pull e.inv.left = L.picClass := by
    change (L.picClass.pull e.hom.left).pull e.inv.left = L.picClass
    rw [← Pic.pull_comp, ← Over.comp_left, e.inv_hom_id, Over.id_left, Pic.pull_id]
  rw [← hpull_eq]
  exact hcube_LQ.pull_of_additive e.inv

end MainCube

end ERH.VacuumDescent.CubicalFibreModel

/-! ## Integral and endpoint-facing theorems (`PrincipalThetaModel` & `New.Parameters`) -/

namespace ERH.VacuumDescent

open ERH.VacuumDescent.CubicalFibreModel

section PrincipalCube

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {K : IntermediateField ℚ ℂ} [NumberField K]

/-- **Unconditional complex-fibre `CubeLaw` (`cube_fib`) on a `PrincipalThetaModel` from
`(u, lat, powers)` ALONE:** matches the exact signature of `cube_fib P s` in
`ERH.main_of_thetaModel_cubicalSections` with ZERO extra hypotheses. -/
theorem PrincipalThetaModel.cubeLaw_of_markedThetaPowers (P : Parameters k) (s : ℕ)
    (D : PrincipalThetaModel K)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u) :
    Pic.CubeLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left) := by
  obtain ⟨_, d, J, _, N, hN, emb, upper⟩ := powers
  rw [Pic.pull_picClass]
  exact cubeLaw_of_markedThetaPowers_complex P s u lat hN emb upper

/-- **Unconditional integral `CubeLaw` on `D.line` over `Spec (𝓞 K)` from `(u, lat, powers)` ALONE:**
combines `cubeLaw_of_markedThetaPowers` with Dedekind-base rigidified Picard uniqueness
(`CubeDedekindUniqueness`). -/
theorem PrincipalThetaModel.integralCubeLaw_of_markedThetaPowers (P : Parameters k) (s : ℕ)
    (D : PrincipalThetaModel K)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u) :
    D.line.picClass.CubeLaw :=
  D.cubeLaw_of_complexFibre K.val.toRingHom
    (by simpa only [← Pic.pull_picClass] using D.cubeLaw_of_markedThetaPowers P s u lat powers)

/-- **Unconditional integral `ParallelogramLaw` on `D.line` over `Spec (𝓞 K)` from
`(u, lat, powers)` ALONE:** ZERO `cube_fib`, ZERO `TheoremOfTheCube`. -/
theorem PrincipalThetaModel.parallelogramLaw_of_markedThetaPowers (P : Parameters k) (s : ℕ)
    (D : PrincipalThetaModel K)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u) :
    D.line.picClass.ParallelogramLaw :=
  D.parallelogramLaw_of_complexFibre K.val.toRingHom
    (by simpa only [← Pic.pull_picClass] using D.cubeLaw_of_markedThetaPowers P s u lat powers)

end PrincipalCube

end ERH.VacuumDescent

namespace New.Parameters

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel New.Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional primitivity (`h_prim`) from `(TM, D, u, lat, powers, hvac)` ALONE
(ZERO `cube_fib`, ZERO `hpair`, ZERO `TheoremOfTheCube`).** -/
theorem exists_unit_ratShift_of_markedThetaPowers {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (D : PrincipalThetaModel M.K)
    (u : Uniformisation
      ((Over.pullback (complexBase M.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (hvac :
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers;
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
        (M := D.model par) u lat D.isSection
        (powers.signedDivisor lat par)).sectionFunction D.section = M.F_vac)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1 :=
  exists_unit_ratShift_of_principalThetaModel M D
    (D.parallelogramLaw_of_markedThetaPowers P s u lat powers) u lat powers hvac p

/-- **`P.HasIntegralVacuum` for EVERY totally real `k` from `(TM, D, u, lat, powers, hvac)` ALONE
(ZERO `cube_fib`, ZERO `hpair`, ZERO `TheoremOfTheCube`, ZERO `(s₀, U₀)`).** -/
theorem hasIntegralVacuum_of_markedThetaPowers {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D s).group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D s) (u s))
    (hvac : ∀ s : ℕ,
      let par := (D s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s);
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D s).model par) (u s) (lat s) (D s).isSection
        ((powers s).signedDivisor (lat s) par)).sectionFunction (D s).section = (TM s).F_vac) :
    P.HasIntegralVacuum :=
  hasIntegralVacuum_of_principalThetaModels TM D
    (fun s ↦ (D s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s))
    u lat powers hvac

end New.Parameters

/-! ## Section 5: Unconditional `HasTraceOnePicardLaw` & `HasMarkedThetaPowers` from `physicalSignedLine` -/

namespace ERH.VacuumDescent.CubicalFibreModel

section SignedLineMarkedPowers

open New.Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Abstract `HasTraceOnePicardLaw` for any signed half-ideal theta quotient on a CM-equivariant
projective complex abelian variety.** -/
private lemma hasTraceOnePicardLaw_of_signedThetaQuotient {E : Type} [Field E] [CMType E] [WeilData E]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    (u : Uniformisation Q (InfinitePlace E × Unit → ℂ)) (hlat : u.lattice = realLattice E Unit)
    (hu_smul : ∀ (a : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
      u.expMap (cmActionFock E Unit a z) = a • u.expMap z)
    {IN IL : Type} [Finite IN] {N : LineBundle Q.left IN}
    (emb : N.IsProjEmbedding Q.hom) (par : N.picClass.ParallelogramLaw)
    {L : LineBundle Q.left IL}
    (hquot : IsThetaQuotient u L (fockForm (InfinitePlace E × Unit))
      (canonicalMultiplier (fockForm (InfinitePlace E × Unit)) (cmActionFock E Unit (traceOneStarInt E)))) :
    HasTraceOnePicardLaw (E := E) L (atGeneric (O := ℂ) u.expMap) := by
  let H := fockForm (InfinitePlace E × Unit)
  let β := cmActionFock E Unit (traceOneStarInt E)
  let ψ := canonicalMultiplier H β
  have herm := isHermitianAction_realLattice E Unit
  have hAH : IsAppellHumbert (L := realLattice E Unit) H ψ :=
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  let b : Q.left ⟶ Q.left := (traceOneStarInt E • 𝟙 Q).left
  let c : Q.left ⟶ Q.left := (𝟙 Q + traceOneStarInt E • 𝟙 Q).left
  have hb_exp (z : InfinitePlace E × Unit → ℂ) :
      atGeneric (O := ℂ) u.expMap (β z) = atGeneric (O := ℂ) u.expMap z ≫ b := by
    simp only [atGeneric_eq, b, ← Over.comp_left, ModuleObj.comp_smul]
    exact congrArg Over.Hom.left (hu_smul (traceOneStarInt E) z)
  have hc_exp (z : InfinitePlace E × Unit → ℂ) :
      atGeneric (O := ℂ) u.expMap (z + β z) = atGeneric (O := ℂ) u.expMap z ≫ c := by
    simp only [atGeneric_eq, c, ← Over.comp_left, comp_add, ModuleObj.comp_smul, map_add]
    exact congrArg (fun x ↦ Over.Hom.left (u.expMap z + x)) (hu_smul (traceOneStarInt E) z)
  refine ⟨b, c, hb_exp, hc_exp, ?_⟩
  have hβ_lat : ∀ l ∈ u.lattice, β l ∈ u.lattice := fun l hl ↦
    hlat.symm ▸ herm.map_mem (traceOneStarInt E) l (hlat ▸ hl)
  have h1β_lat : ∀ l ∈ u.lattice, (1 + β) l ∈ u.lattice := fun l hl ↦
    u.lattice.add_mem hl (hβ_lat l hl)
  have hadj (x y : InfinitePlace E × Unit → ℂ) : H (β x) y + H x (β y) = H x y := by
    have e := herm.adjoint (traceOneStarInt E) x y
    change H (β x) y = H x (cmActionFock E Unit (star (traceOneStarInt E)) y) at e
    rw [star_traceOneStarInt, map_sub, map_one] at e
    change H (β x) y = H x (y - β y) at e
    rw [e, map_sub]
    abel
  have hform_eq (m : ℕ) :
      (m • H + m • H) + (m • H).pullForm β = (m • H).pullForm (1 + β) := by
    ext x y
    change (m • H) x y + (m • H) x y + (m • H) (β x) (β y) = (m • H) (x + β x) (y + β y)
    simp only [_root_.smul_apply, nsmul_eq_mul, map_add, _root_.add_apply]
    linear_combination -(m : ℂ) * hadj x y
  have hψ_law (l : InfinitePlace E × Unit → ℂ) (hl : l ∈ u.lattice) :
      ψ ((1 + β) l) = ψ l * ψ l * ψ (β l) := by
    have hl' : l ∈ realLattice E Unit := hlat ▸ hl
    have hβl' : β l ∈ realLattice E Unit := herm.map_mem (traceOneStarInt E) l hl'
    change ψ (l + β l) = ψ l * ψ l * ψ (β l)
    rw [hAH.semicharacter l hl' (β l) hβl']
    change ψ l * ψ (β l) * ψ l = ψ l * ψ l * ψ (β l)
    ring
  have hstep {J : Type} [Finite J] {M : LineBundle Q.left J} {m : ℕ}
      {a : (InfinitePlace E × Unit → ℂ) → J → ℂ}
      (hM : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) M (m • H) (ψ ^ m) a) :
      M.picClass + M.picClass + M.picClass.pull b = M.picClass.pull c := by
    have h1 := (hM.mul hM).mul (hM.pull β hb_exp hβ_lat)
    have h2 := hM.pull (1 + β) hc_exp h1β_lat
    rw [hform_eq m] at h1
    have heq := picClass_eq_of_matching_factors u emb par h1 h2 fun l hl ↦ by
      change (ψ ^ m) ((1 + β) l) = (ψ ^ m) l * (ψ ^ m) l * (ψ ^ m) (β l)
      simp only [Pi.pow_apply, hψ_law l hl, mul_pow]
    simpa only [LineBundle.picClass_mul, ← Pic.pull_picClass] using heq
  obtain ⟨J, K, _, _, U, D, f, g, ⟨hU⟩, ⟨hD⟩, hcls⟩ := hquot
  have hU_law := hstep hU
  have hD_law := hstep hD
  rw [hcls, map_sub, map_sub]
  linear_combination (norm := abel) hU_law - hD_law

/-- **Unconditional `HasTraceOnePicardLaw` on `physicalSignedLine P s` over `P.cmVariety s`:**
proved directly from `IsThetaQuotient` (`SignedCMLine.quotient`), `cmVarietyUniformisation_cmActionFock`,
and `GeometricThetaCube.picClass_eq_of_matching_factors`. -/
theorem physicalSignedLine_hasTraceOnePicardLaw (P : Parameters k) (s : ℕ) :
    HasTraceOnePicardLaw (E := P.E s) (physicalSignedLine P s).line
      (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) :=
  hasTraceOnePicardLaw_of_signedThetaQuotient (P.cmVarietyUniformisation s)
    (P.lattice_cmVarietyUniformisation s) (P.cmVarietyUniformisation_cmActionFock s)
    (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s)
    (physicalSignedLine P s).quotient

end SignedLineMarkedPowers

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent

open ERH.VacuumDescent.CubicalFibreModel

section IsoMarkedPowers

open New.Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {K : IntermediateField ℚ ℂ} [NumberField K]

/-- **Unconditional `HasMarkedThetaPowers` (`C/END-06`) from an additive complex-fibre isomorphism
to `P.cmVariety s` matching `physicalSignedLine P s`:**
discharges `HasTraceOnePicardLaw`, the degree-`d` projective embedding `N`, and the degree-`d + 1`
polarized theta power `HasPolarizedProjectivePower` simultaneously from `j : P.cmVariety s ≅ (D.group)_ℂ`. -/
theorem PrincipalThetaModel.hasMarkedThetaPowers_of_iso_cmVariety (P : Parameters k) (s : ℕ)
    (D : PrincipalThetaModel K)
    (j : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj D.group)
    (hj_add : ∀ x y : ComplexPoint (P.cmVariety s),
      (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom)
    (hclass :
      (D.line.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left).picClass =
        (physicalSignedLine P s).line.picClass.pull j.inv.left) :
    HasMarkedThetaPowers (E := P.E s) D ((P.cmVarietyUniformisation s).ofIso j hj_add) := by
  let Y := (Over.pullback (complexBase K.val.toRingHom)).obj D.group
  let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left
  let u := (P.cmVarietyUniformisation s).ofIso j hj_add
  let uQ := P.cmVarietyUniformisation s
  have hj_hom_inv : j.hom.left ≫ j.inv.left = 𝟙 (P.cmVariety s).left := by
    rw [← Over.comp_left, j.hom_inv_id, Over.id_left]
  have hj_inv_hom : j.inv.left ≫ j.hom.left = 𝟙 Y.left := by
    rw [← Over.comp_left, j.inv_hom_id, Over.id_left]
  have hu_exp (z : InfinitePlace (P.E s) × Unit → ℂ) :
      atGeneric (O := ℂ) u.expMap z = atGeneric (O := ℂ) uQ.expMap z ≫ j.hom.left := by
    simp only [u, uQ, atGeneric_eq, Uniformisation.ofIso, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Over.comp_left]
  have hu_exp_inv (z : InfinitePlace (P.E s) × Unit → ℂ) :
      atGeneric (O := ℂ) uQ.expMap z = atGeneric (O := ℂ) u.expMap z ≫ j.inv.left := by
    rw [hu_exp, Category.assoc, hj_hom_inv, Category.comp_id]
  have hpb : IsPullback j.inv.left Y.hom (P.cmVariety s).hom (𝟙 (Spec (CommRingCat.of ℂ))) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w j.inv⟩
  constructor
  · -- Part 1: `HasTraceOnePicardLaw` transported along `j`.
    obtain ⟨bQ, cQ, hbQ, hcQ, hpicQ⟩ := physicalSignedLine_hasTraceOnePicardLaw P s
    refine ⟨j.inv.left ≫ bQ ≫ j.hom.left, j.inv.left ≫ cQ ≫ j.hom.left, ?_, ?_, ?_⟩
    · intro z
      rw [hu_exp, hu_exp, ← Category.assoc, ← Category.assoc, Category.assoc _ j.hom.left j.inv.left,
        hj_hom_inv, Category.comp_id, ← hbQ]
    · intro z
      rw [hu_exp, hu_exp, ← Category.assoc, ← Category.assoc, Category.assoc _ j.hom.left j.inv.left,
        hj_hom_inv, Category.comp_id, ← hcQ]
    · rw [hclass]
      have hpull_eq (f : (P.cmVariety s).left ⟶ (P.cmVariety s).left) :
          ((physicalSignedLine P s).line.picClass.pull j.inv.left).pull (j.inv.left ≫ f ≫ j.hom.left) =
            ((physicalSignedLine P s).line.picClass.pull f).pull j.inv.left := by
        rw [← Pic.pull_comp, ← Pic.pull_comp, Category.assoc, Category.assoc, hj_hom_inv,
          Category.comp_id]
      rw [hpull_eq bQ, hpull_eq cQ, ← map_add, ← map_add, hpicQ]
  · -- Part 2: degree-`d` projective embedding + degree-`(d + 1)` polarized theta power.
    obtain ⟨d, hd_pos, S, hfinS, B, hB_cls, hB_emb⟩ := physicalSignedLine_projectivePower P s
    let H := fockForm (InfinitePlace (P.E s) × Unit)
    let β := cmActionFock (P.E s) Unit (traceOneStarInt (P.E s))
    let ψ := canonicalMultiplier H β
    have hlatQ : uQ.lattice = realLattice (P.E s) Unit := P.lattice_cmVarietyUniformisation s
    have hdata : IsAppellHumbert (L := uQ.lattice) H ψ :=
      hlatQ ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E s) Unit)
    let F_pow : AnalyticPowerFrame (physicalSignedLine P s).line (atGeneric (O := ℂ) uQ.expMap) 1 :=
      ⟨(physicalSignedLine P s).frame.value, (physicalSignedLine P s).frame.nonzero,
        (physicalSignedLine P s).frame.analytic,
        by simpa only [pow_one] using (physicalSignedLine P s).frame.transition⟩
    have hshift : ∀ l ∈ uQ.lattice, ∀ z i,
        LandsIn (atGeneric (O := ℂ) uQ.expMap z) ((physicalSignedLine P s).line.opens i) →
          F_pow.value (z + l) i = ψ l * Complex.exp (H l z + H l l / 2) * F_pow.value z i := by
      intro l hl z i _
      obtain ⟨c, hc, rfl⟩ := mem_realLattice.mp (hlatQ ▸ hl)
      simpa only [F_pow, ψ, β, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit),
        H, ahMultiplier] using (physicalSignedLine P s).automorphy c hc z i
    obtain ⟨T, _, A, a, hA_cls, ⟨hA_theta⟩⟩ :=
      exists_powerSystem_of_frame uQ hdata F_pow hshift (physicalSignedLine P s).parallelogram
        ((physicalSignedLine P s).basis ()) ((physicalSignedLine P s).basis.ne_zero ()) hd_pos.ne'
    refine ⟨d, S, hfinS, B.pull j.inv.left, ?_, hB_emb.of_isPullback hpb, ?_⟩
    · rw [← Pic.pull_picClass, hB_cls, map_nsmul, hclass]
    · refine ⟨T, A.pull j.inv.left, a, (d + 1) • H, ψ ^ (d + 1), ?_, ⟨?_⟩, map_nsmul _ _ _⟩
      · rw [← Pic.pull_picClass, hA_cls, map_nsmul, hclass]
      · have h1 := (hlatQ ▸ hA_theta).pull (e' := atGeneric (O := ℂ) u.expMap) (f := j.inv.left)
          (ContinuousLinearMap.id ℂ _)
          (fun z ↦ by simpa only [ContinuousLinearMap.id_apply] using hu_exp_inv z)
          (fun l hl ↦ hl)
        have hpf : ((d + 1) • H).pullForm (ContinuousLinearMap.id ℂ _) = (d + 1) • H := by
          ext x y
          rfl
        have hid : ⇑(ContinuousLinearMap.id ℂ (InfinitePlace (P.E s) × Unit → ℂ)) = id := rfl
        simpa only [hpf, hid, Function.comp_id] using h1

end IsoMarkedPowers

end ERH.VacuumDescent

namespace New.Parameters

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel New.Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **`P.HasIntegralVacuum` directly from `P.cmVariety s` and `physicalSignedLine P s` (ZERO
`cube_fib`, ZERO `u`, ZERO `lat`, ZERO `powers`, ZERO `hpair`, ZERO `TheoremOfTheCube`, ZERO
`c`, ZERO `hc`!):**
strengthens `PhysicalIntegralCube.hasIntegralVacuum_of_principalThetaModels_iso_cmVariety` by
discharging `HasMarkedThetaPowers` (`C/END-06`) and `cube_fib` (`C/END-03`) simultaneously from
an additive complex-fibre isomorphism `j s : P.cmVariety s ≅ (D s).group_ℂ` matching
`physicalSignedLine P s`. -/
theorem hasIntegralVacuum_of_iso_cmVariety_signedLine {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (j : ∀ s : ℕ, P.cmVariety s ≅
      (Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D s).group)
    (hj_add : ∀ s (x y : ComplexPoint (P.cmVariety s)),
      (x + y) ≫ (j s).hom = x ≫ (j s).hom + y ≫ (j s).hom)
    (hclass : ∀ s : ℕ,
      ((D s).line.pull
        ((Over.mapPullbackAdj (complexBase (TM s).K.val.toRingHom)).counit.app (D s).group).left).picClass =
      (physicalSignedLine P s).line.picClass.pull (j s).inv.left)
    (hvac : ∀ s : ℕ,
      let u := (P.cmVarietyUniformisation s).ofIso (j s) (hj_add s);
      let lat : u.lattice = realLattice (P.E s) Unit := P.lattice_cmVarietyUniformisation s;
      let powers := (D s).hasMarkedThetaPowers_of_iso_cmVariety P s (j s) (hj_add s) (hclass s);
      let par := (D s).parallelogramLaw_of_markedThetaPowers P s u lat powers;
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D s).model par) u lat (D s).isSection
        (powers.signedDivisor lat par)).sectionFunction (D s).section = (TM s).F_vac) :
    P.HasIntegralVacuum :=
  hasIntegralVacuum_of_markedThetaPowers TM D
    (fun s ↦ (P.cmVarietyUniformisation s).ofIso (j s) (hj_add s))
    (fun s ↦ P.lattice_cmVarietyUniformisation s)
    (fun s ↦ (D s).hasMarkedThetaPowers_of_iso_cmVariety P s (j s) (hj_add s) (hclass s))
    hvac

end New.Parameters

/-! ## Section 6: Unconditional Complex & Integral CM Rosati Adjunction, Trace-One Graph Identity,
Unsquared Norm-Similitude Pullback, and Arbitrary Base-Change Transport -/

namespace ERH.VacuumDescent.CubicalFibreModel

section MarkedThetaRosati

open New.Space

private lemma fockForm_cmActionFock_left {E : Type} [Field E] [CMType E] [WeilData E]
    (b : 𝓞 E) (x y : InfinitePlace E × Unit → ℂ) :
    fockForm (InfinitePlace E × Unit) (cmActionFock E Unit b x) y =
      fockForm (InfinitePlace E × Unit) x (cmActionFock E Unit (star b) y) :=
  (isHermitianAction_realLattice E Unit).adjoint b x y

private lemma fockForm_cmActionFock_right {E : Type} [Field E] [CMType E] [WeilData E]
    (b : 𝓞 E) (x y : InfinitePlace E × Unit → ℂ) :
    fockForm (InfinitePlace E × Unit) x (cmActionFock E Unit b y) =
      fockForm (InfinitePlace E × Unit) (cmActionFock E Unit (star b) x) y := by
  simpa only [star_star] using (fockForm_cmActionFock_left (star b) x y).symm

/-- **Complex-fibre CM Rosati adjunction for any finite Fock-form theta system (arbitrary semicharacter):**
on a CM-equivariant uniformised complex abelian variety `Q` with projective embedding `H` satisfying
`H.picClass.ParallelogramLaw`, any finite line bundle `L` carrying `HasThetaCoords` with Hermitian form
`m • fockForm` (and ANY semicharacter `χ`) satisfies `L.picClass.pairing (b • x) y =
L.picClass.pairing x (star b • y)` for every `b : 𝓞 E` and every `T`-valued pair `x, y : T ⟶ Q`. -/
theorem pairing_cm_of_thetaCoords {E : Type} [Field E] [CMType E] [WeilData E]
    {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    (u : Uniformisation Q (InfinitePlace E × Unit → ℂ))
    (cm : ∀ (a : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
      u.expMap (cmActionFock E Unit a z) = a • u.expMap z)
    {IH IL : Type} [Finite IH] [Finite IL]
    {H : LineBundle Q.left IH} (emb : H.IsProjEmbedding Q.hom) (par : H.picClass.ParallelogramLaw)
    {L : LineBundle Q.left IL} {m : ℕ} {χ : (InfinitePlace E × Unit → ℂ) → ℂ}
    {a : (InfinitePlace E × Unit → ℂ) → IL → ℂ}
    (hL : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L
      (m • fockForm (InfinitePlace E × Unit)) χ a)
    (b : 𝓞 E) {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ Q) :
    L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y) := by
  let segH := (H.pull (fst Q Q).left).mul (H.pull (snd Q Q).left)
  have embSq : segH.IsProjEmbedding (Q ⊗ Q).hom := by
    have p : IsPullback (fst Q Q).left (snd Q Q).left Q.hom Q.hom := IsPullback.of_hasPullback ..
    simpa only [segH, Over.w] using (emb.of_isPullback p).mul emb
  have parSq : Pic.ParallelogramLaw (A := Q ⊗ Q) segH.picClass := by
    intro T' u' v'
    have h1 := par (u' ≫ fst Q Q) (v' ≫ fst Q Q)
    have h2 := par (u' ≫ snd Q Q) (v' ≫ snd Q Q)
    simp only [segH, LineBundle.picClass_mul, ← Pic.pull_picClass, Pic.atPoint, map_add,
      ← Pic.pull_comp, ← Over.comp_left, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
    dsimp only [Pic.atPoint] at h1 h2
    linear_combination (norm := module) h1 + h2
  let : IsAbelianScheme (Q ⊗ Q) := IsAbelianScheme.prod
  let v : Uniformisation (Q ⊗ Q) (Fin 2 × (InfinitePlace E × Unit) → ℂ) := u.square emb
  let j (k : Fin 2) : (Fin 2 × (InfinitePlace E × Unit) → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (k, i)
  let p1 : Q ⊗ Q ⟶ Q := fst Q Q
  let p2 : Q ⊗ Q ⟶ Q := snd Q Q
  have hp1 (w) : u.expMap (j 0 w) = v.expMap w ≫ p1 := (u.square_expMap_fst emb w).symm
  have hp2 (w) : u.expMap (j 1 w) = v.expMap w ≫ p2 := (u.square_expMap_snd emb w).symm
  let Bb := cmActionFock E Unit b
  let Bbs := cmActionFock E Unit (star b)
  have hlat {t : Q ⊗ Q ⟶ Q} {f : (Fin 2 × (InfinitePlace E × Unit) → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ)}
      (hf : ∀ w, u.expMap (f w) = v.expMap w ≫ t) {l} (hl : l ∈ v.lattice) : f l ∈ u.lattice := by
    have hz : (0 : ComplexPoint (Q ⊗ Q)) ≫ t = 0 := by simpa only [map_zero] using (hf 0).symm
    exact (u.eq_zero_iff _).mpr (by rw [hf, (v.eq_zero_iff _).mp hl, hz])
  let coords (t : Q ⊗ Q ⟶ Q)
      (f : (Fin 2 × (InfinitePlace E × Unit) → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ))
      (hf : ∀ w, u.expMap (f w) = v.expMap w ≫ t) :
      HasThetaCoords v.lattice (atGeneric (O := ℂ) v.expMap) (L.pull t.left)
        ((m • fockForm (InfinitePlace E × Unit)).pullForm f) (χ ∘ f) (a ∘ f) :=
    hL.pull f (fun w ↦ by simp only [atGeneric_eq, hf, Over.comp_left]) (fun _ hl ↦ hlat hf hl)
  have hbp1 (w) : u.expMap (Bb.comp (j 0) w) = v.expMap w ≫ (b • p1) := by
    change u.expMap (cmActionFock E Unit b (j 0 w)) = v.expMap w ≫ (b • p1)
    rw [cm, hp1, ModuleObj.comp_smul]
  have hbsp2 (w) : u.expMap (Bbs.comp (j 1) w) = v.expMap w ≫ (star b • p2) := by
    change u.expMap (cmActionFock E Unit (star b) (j 1 w)) = v.expMap w ≫ (star b • p2)
    rw [cm, hp2, ModuleObj.comp_smul]
  have hadd1 (w) : u.expMap ((Bb.comp (j 0) + j 1) w) = v.expMap w ≫ (b • p1 + p2) := by
    simp only [_root_.add_apply, map_add, comp_add, hbp1, hp2]
  have hadd2 (w) : u.expMap ((j 0 + Bbs.comp (j 1)) w) = v.expMap w ≫ (p1 + star b • p2) := by
    simp only [_root_.add_apply, map_add, comp_add, hp1, hbsp2]
  let lhs := ((coords _ _ hadd1).mul (coords _ _ hp1)).mul (coords _ _ hbsp2)
  let rhs := ((coords _ _ hadd2).mul (coords _ _ hbp1)).mul (coords _ _ hp2)
  have hforms :
      ((m • fockForm (InfinitePlace E × Unit)).pullForm (Bb.comp (j 0) + j 1) +
        (m • fockForm (InfinitePlace E × Unit)).pullForm (j 0)) +
          (m • fockForm (InfinitePlace E × Unit)).pullForm (Bbs.comp (j 1)) =
      ((m • fockForm (InfinitePlace E × Unit)).pullForm (j 0 + Bbs.comp (j 1)) +
        (m • fockForm (InfinitePlace E × Unit)).pullForm (Bb.comp (j 0))) +
          (m • fockForm (InfinitePlace E × Unit)).pullForm (j 1) := by
    ext u₁ u₂
    simp only [RealComplexForm.pullForm_apply_apply, _root_.add_apply, _root_.smul_apply,
      nsmul_eq_mul, ContinuousLinearMap.comp_apply, map_add]
    have h1 := fockForm_cmActionFock_left b (j 0 u₁) (j 1 u₂)
    have h2 := fockForm_cmActionFock_right b (j 1 u₁) (j 0 u₂)
    dsimp only [Bb, Bbs]
    linear_combination (m : ℂ) * h1 + (m : ℂ) * h2
  rw [hforms] at lhs
  have heq_univ := picClass_eq_of_matching_factors v embSq parSq lhs rhs (by
    intro l hl
    have hl0 : j 0 l ∈ u.lattice := hlat hp1 hl
    have hl1 : j 1 l ∈ u.lattice := hlat hp2 hl
    have hbl0 : Bb (j 0 l) ∈ u.lattice := hlat hbp1 hl
    have hbsl1 : Bbs (j 1 l) ∈ u.lattice := hlat hbsp2 hl
    have hR_eq : (m • fockForm (InfinitePlace E × Unit)).riemannForm (j 1 l) (Bb (j 0 l)) =
        (m • fockForm (InfinitePlace E × Unit)).riemannForm (Bbs (j 1 l)) (j 0 l) := by
      simp only [riemannForm_def, _root_.smul_apply, nsmul_eq_mul]
      rw [fockForm_cmActionFock_right b (j 1 l) (j 0 l),
        fockForm_cmActionFock_left b (j 0 l) (j 1 l)]
    simp only [Pi.mul_apply, Function.comp_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, hL.isAppellHumbert.semicharacter _ hbl0 _ hl1,
      hL.isAppellHumbert.semicharacter _ hl0 _ hbsl1, hR_eq]
    ring)
  have hpair_univ : L.picClass.pairing (b • p1) p2 = L.picClass.pairing p1 (star b • p2) := by
    simp only [LineBundle.picClass_mul, ← Pic.pull_picClass] at heq_univ
    simp only [Pic.pairing, Pic.atPoint]
    linear_combination (norm := abel) heq_univ
  have hpull := congrArg (Pic.pull (lift x y).left) hpair_univ
  simpa only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp, ← Over.comp_left,
    comp_add, AddMonObj.comp_zero, ModuleObj.comp_smul, p1, p2, lift_fst, lift_snd] using hpull

/-- **Complex-fibre CM Rosati adjunction from consecutive marked theta powers (ZERO `par`, ZERO
`cube_fib`, ZERO `HasTraceOnePicardLaw`):**
for any CM-equivariant uniformised complex abelian variety `Y` with lattice `realLattice (P.E s) Unit`,
a line bundle `L`, a finite projective embedding `N` of class `d • L.picClass`, and
`HasPolarizedProjectivePower (E := P.E s) L (atGeneric u.expMap) (d + 1)`, CM Rosati adjunction
`L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y)` holds unconditionally. -/
theorem pairing_cm_of_markedThetaPowers_complex {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {Y : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {I J : Type} [Finite J] {L : LineBundle Y.left I} {N : LineBundle Y.left J}
    (u : Uniformisation Y (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    {d : ℕ} (hN : N.picClass = d • L.picClass) (emb : N.IsProjEmbedding Y.hom)
    (upper : HasPolarizedProjectivePower (E := P.E s) L (atGeneric (O := ℂ) u.expMap) (d + 1))
    (b : 𝓞 (P.E s)) {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ Y) :
    L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y) := by
  obtain ⟨e, he_add, heinv_add, he_exp, SA, _, Afin, αA, afin, χN, bN, hAfin_cls,
      ⟨hAfin_fock⟩, ⟨hNQ_fock⟩⟩ := exists_cmVariety_thetaPowers P s u lat hN emb upper
  let Q := P.cmVariety s
  let uQ := P.cmVarietyUniformisation s
  let LQ := L.pull e.hom.left
  have hNQ_cls : (N.pull e.hom.left).picClass = d • LQ.picClass := by
    simp only [LQ, ← Pic.pull_picClass, hN, map_nsmul]
  have he_lin : IsLinear (R := 𝓞 (P.E s)) e.hom := by
    have hsep := isSeparatingFamily_atGeneric_of_surjective uQ.surjective
    rw [atGeneric_eq] at hsep
    refine ⟨fun a ↦ hsep.hom_ext fun z ↦ ?_⟩
    rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ModuleObj.comp_smul,
      ← P.cmVarietyUniformisation_cmActionFock s a z, he_exp, he_exp, cm]
  have heinv_lin : IsLinear (R := 𝓞 (P.E s)) e.inv :=
    { toIsAddMonHom := heinv_add
      smul_id_comp := fun a ↦ by
        rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id,
          IsLinear.smul_comp, e.inv_hom_id] }
  have hpair_LQ {T' : Over (Spec (CommRingCat.of ℂ))} (x' y' : T' ⟶ Q) :
      LQ.picClass.pairing (b • x') y' = LQ.picClass.pairing x' (star b • y') := by
    have hA := pairing_cm_of_thetaCoords uQ (P.cmVarietyUniformisation_cmActionFock s)
      (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s) hAfin_fock b x' y'
    have hN' := pairing_cm_of_thetaCoords uQ (P.cmVarietyUniformisation_cmActionFock s)
      (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s) hNQ_fock b x' y'
    rw [hAfin_cls] at hA
    rw [hNQ_cls] at hN'
    simp only [Pic.pairing, Pic.atPoint, succ_nsmul, map_add, map_nsmul] at hA hN' ⊢
    linear_combination (norm := abel) hA - hN'
  have hat (w : T ⟶ Y) : L.picClass.atPoint w = LQ.picClass.atPoint (w ≫ e.inv) := by
    change L.picClass.pull w.left = (L.picClass.pull e.hom.left).pull (w ≫ e.inv).left
    rw [← Pic.pull_comp, Over.comp_left, Category.assoc, ← Over.comp_left, e.inv_hom_id,
      Over.id_left, Category.comp_id]
  have hspec := hpair_LQ (x ≫ e.inv) (y ≫ e.inv)
  simp only [Pic.pairing, hat, add_comp, AddMonObj.zero_comp, IsLinear.smul_comp] at hspec ⊢
  exact hspec

end MarkedThetaRosati

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent

open ERH.VacuumDescent.CubicalFibreModel

section PrincipalMarkedRosati

open New.Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {K : IntermediateField ℚ ℂ} [NumberField K]

/-- **Complex-square CM Rosati pairing on `PrincipalThetaModel` directly from `(u, lat, powers, cm)`:**
matches the exact complex-fibre Rosati clause of `MarkedStageEtalePresentation` with ZERO extra
hypotheses. -/
theorem PrincipalThetaModel.complexRosati_of_markedThetaPowers (P : Parameters k) (s : ℕ)
    (D : PrincipalThetaModel K) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    (b : 𝓞 (P.E s)) :
    let x := fst D.group D.group
    let y := snd D.group D.group
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app (D.group ⊗ D.group)).left
    (D.line.picClass.pairing (b • x) y).pull π = (D.line.picClass.pairing x (star b • y)).pull π := by
  obtain ⟨_, d, J, _, N, hN, emb, upper⟩ := powers
  let β := complexBase K.val.toRingHom
  let Y := (Over.pullback β).obj D.group
  let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) β (A := D.group)
  let p := (Over.mapPullbackAdj β).counit.app (D.group ⊗ D.group)
  let X := hbc.pointEquiv.symm (p ≫ fst D.group D.group)
  let Z := hbc.pointEquiv.symm (p ≫ snd D.group D.group)
  have hfib := pairing_cm_of_markedThetaPowers_complex P s u lat cm hN emb upper b X Z
  let π' := ((Over.mapPullbackAdj β).counit.app D.group).left
  change (D.line.pull π').picClass.pairing (A := Y) (b • X) Z =
    (D.line.pull π').picClass.pairing (A := Y) X (star b • Z) at hfib
  rw [← Pic.pull_picClass, hbc.pairing_pull, hbc.pairing_pull, map_smul, map_smul,
    hbc.pointEquiv.apply_symm_apply, hbc.pointEquiv.apply_symm_apply] at hfib
  simpa only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp, ← Over.comp_left,
    comp_add, AddMonObj.comp_zero, ModuleObj.comp_smul] using hfib

/-- **Unconditional integral CM Rosati adjunction over `Spec (𝓞 K)` from `(u, lat, powers, cm)` ALONE:**
descends `complexRosati_of_markedThetaPowers` to `Spec (𝓞 K)` via `CubeDedekindUniqueness`. -/
theorem PrincipalThetaModel.rosati_of_markedThetaPowers (P : Parameters k) (s : ℕ)
    (D : PrincipalThetaModel K) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    (b : 𝓞 (P.E s)) {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ D.group) :
    D.line.picClass.pairing (b • x) y = D.line.picClass.pairing x (star b • y) := by
  let diff {B : Over (Spec (CommRingCat.of (𝓞 K)))} (v w : B ⟶ D.group) : Pic B.left :=
    D.line.picClass.pairing (b • v) w - D.line.picClass.pairing v (star b • w)
  have hnat {B U : Over (Spec (CommRingCat.of (𝓞 K)))} (v w : B ⟶ D.group) (f : U ⟶ B) :
      (diff v w).pull f.left = diff (f ≫ v) (f ≫ w) := by
    simp only [diff, Pic.pairing, Pic.atPoint, map_sub, map_add, ← Pic.pull_comp,
      ← Over.comp_left, comp_add, AddMonObj.comp_zero, ModuleObj.comp_smul]
  let W := D.group ⊗ D.group
  let d := diff (fst D.group D.group) (snd D.group D.group)
  have hzero : d.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ W).left = 0 := by
    rw [hnat]
    simp only [diff, AddMonObj.zero_comp, smul_zero, sub_self]
  have hfib : d.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app W).left = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr (D.complexRosati_of_markedThetaPowers P s u lat powers cm b))
  have hvanish : d = 0 :=
    Pic.eq_zero_of_pull_abelian_fibre_eq_zero (K.val.toRingHom.comp (algebraMap (𝓞 K) K))
      (K.val.injective.comp (IsFractionRing.injective (𝓞 K) K)) W
      (IsPullback.of_hasPullback W.hom (complexBase K.val.toRingHom)) hzero hfib
  apply sub_eq_zero.mp
  have hdown := congrArg (fun v : Pic W.left ↦ v.pull (lift x y).left) hvanish
  simpa only [d, hnat, lift_fst, lift_snd, map_zero] using hdown

/-- Right-handed form `pairing x (b • y) = pairing (star b • x) y` of `rosati_of_markedThetaPowers`. -/
theorem PrincipalThetaModel.rosati_right_of_markedThetaPowers (P : Parameters k) (s : ℕ)
    (D : PrincipalThetaModel K) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    (b : 𝓞 (P.E s)) {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ D.group) :
    D.line.picClass.pairing x (b • y) = D.line.picClass.pairing (star b • x) y := by
  simpa only [star_star] using
    (D.rosati_of_markedThetaPowers P s u lat powers cm (star b) x y).symm

/-- **Unconditional integral trace-one graph class identity over `Spec (𝓞 K)` from `(u, lat, powers, cm)` ALONE:**
proves `D.line.picClass = traceOneGraphClass (E := P.E s) D.line.picClass` over `Spec (𝓞 K)` by
matching `HasTraceOnePicardLaw` on the complex fibre and descending via `CubeDedekindUniqueness`. -/
theorem PrincipalThetaModel.picClass_eq_traceOneGraphClass_of_markedThetaPowers (P : Parameters k)
    (s : ℕ) (D : PrincipalThetaModel K) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z) :
    D.line.picClass = traceOneGraphClass (E := P.E s) D.line.picClass := by
  let β := complexBase K.val.toRingHom
  let Y := (Over.pullback β).obj D.group
  let π : Y.left ⟶ D.group.left := ((Over.mapPullbackAdj β).counit.app D.group).left
  let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) β (A := D.group)
  let diff : Pic D.group.left := D.line.picClass - traceOneGraphClass (E := P.E s) D.line.picClass
  have hzero_D : D.line.picClass.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left = 0 := by
    rw [Pic.pull_picClass, ← LineBundle.picClass_one]
    have h1 : (LineBundle.one : LineBundle (Spec (CommRingCat.of (𝓞 K))) Unit).IsFrame 1 := by
      simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
    exact LineBundle.picClass_eq_iff.2 ⟨_, D.rigidified.mul h1.inv⟩
  have hzero_tr :
      (traceOneGraphClass (E := P.E s) D.line.picClass).pull
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left = 0 := by
    simp only [traceOneGraphClass, Pic.pairing, Pic.atPoint, map_sub, map_add, ← Pic.pull_comp,
      ← Over.comp_left, comp_add, AddMonObj.zero_comp, AddMonObj.comp_zero, add_zero]
    abel
  have hzero : diff.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left = 0 := by
    simp only [diff, map_sub, hzero_D, hzero_tr, sub_self]
  have hfib : diff.pull π = 0 := by
    have hpull_tr : (traceOneGraphClass (E := P.E s) D.line.picClass).pull π =
        traceOneGraphClass (E := P.E s) (A := Y) (D.line.pull π).picClass := by
      rw [← Pic.pull_picClass]
      exact traceOneGraphClass_pull (A := D.group) (A' := Y) hbc
    rw [show diff.pull π = (D.line.pull π).picClass -
        traceOneGraphClass (E := P.E s) (A := Y) (D.line.pull π).picClass by
      simp only [diff, map_sub, Pic.pull_picClass, hpull_tr]]
    apply sub_eq_zero.mpr
    obtain ⟨bY, cY, hbY, hcY, hlaw⟩ := powers.1
    have hsep := isSeparatingFamily_atGeneric_of_surjective u.surjective
    have hhom_over : ∀ (f : Y.left ⟶ Y.left) (g : (InfinitePlace (P.E s) × Unit → ℂ) →
        (InfinitePlace (P.E s) × Unit → ℂ)),
        (∀ z, atGeneric (O := ℂ) u.expMap (g z) = atGeneric (O := ℂ) u.expMap z ≫ f) →
        f ≫ Y.hom = Y.hom := fun f g hfg ↦ by
      apply (ΓSpec.adjunction.homEquiv Y.left (Opposite.op (CommRingCat.of ℂ))).symm.injective
      apply Quiver.Hom.unop_inj
      ext c
      change (f ≫ Y.hom).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
        Y.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
      let s₁ : Γ(Y.left, ⊤) := (f ≫ Y.hom).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
      let s₂ : Γ(Y.left, ⊤) := Y.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
      suffices hsub : s₁ - s₂ = 0 from sub_eq_zero.mp hsub
      by_contra hne
      have := hsep.1
      have hne_open : (Y.left.basicOpen (s₁ - s₂) : Set Y.left).Nonempty := by
        simpa [Set.nonempty_iff_ne_empty] using hne
      obtain ⟨z, hz⟩ := hsep.2.exists_mem_open (Y.left.basicOpen _).isOpen hne_open
      have hz_top : LandsIn (atGeneric (O := ℂ) u.expMap z) ⊤ := landsIn_top
      have hunit := (landsIn_basicOpen hz_top _).1 (landsIn_iff_mem.2 hz)
      have heval : PointFn.ofSection (s₁ - s₂) (.of ℂ)
          (atGeneric (O := ℂ) u.expMap z) = 0 := by
        have hcomp : atGeneric (O := ℂ) u.expMap z ≫ (f ≫ Y.hom) =
            atGeneric (O := ℂ) u.expMap z ≫ Y.hom := by
          have h1 : atGeneric (O := ℂ) u.expMap z ≫ (f ≫ Y.hom) =
              (𝟙_ (Over (Spec (CommRingCat.of ℂ)))).hom := by
            rw [← Category.assoc, ← hfg z]
            simpa only [atGeneric_eq] using Over.w (u.expMap (g z))
          have h2 : atGeneric (O := ℂ) u.expMap z ≫ Y.hom =
              (𝟙_ (Over (Spec (CommRingCat.of ℂ)))).hom := by
            simpa only [atGeneric_eq] using Over.w (u.expMap z)
          exact h1.trans h2.symm
        rw [map_sub]
        change PointFn.ofSection s₁ (.of ℂ) (atGeneric (O := ℂ) u.expMap z) -
            PointFn.ofSection s₂ (.of ℂ) (atGeneric (O := ℂ) u.expMap z) = 0
        rw [sub_eq_zero]
        dsimp only [s₁, s₂]
        rw [PointFn.ofSection_appTop, PointFn.ofSection_appTop, hcomp]
      exact hunit.ne_zero heval
    let bY' : Y ⟶ Y := Over.homMk bY (hhom_over bY _ hbY)
    let cY' : Y ⟶ Y := Over.homMk cY (hhom_over cY _ hcY)
    have hsep' : IsSeparatingFamily fun z ↦ (u.expMap z).left := by
      simpa only [atGeneric_eq] using hsep
    have hbY_eq : bY'.left = (traceOneStarInt (P.E s) • 𝟙 Y).left := congrArg Over.Hom.left <|
      hsep'.hom_ext fun z ↦ Over.OverMorphism.ext <| by
        rw [Over.comp_left, Over.comp_left]
        change (u.expMap z).left ≫ bY = (u.expMap z).left ≫ (traceOneStarInt (P.E s) • 𝟙 Y).left
        have hb := hbY z
        simp only [atGeneric_eq] at hb
        rw [← hb, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, cm]
    have hcY_eq : cY'.left = (traceOneStarInt (P.E s) • 𝟙 Y + 𝟙 Y).left := congrArg Over.Hom.left <|
      hsep'.hom_ext fun z ↦ Over.OverMorphism.ext <| by
        rw [Over.comp_left, Over.comp_left]
        change (u.expMap z).left ≫ cY =
          (u.expMap z).left ≫ (traceOneStarInt (P.E s) • 𝟙 Y + 𝟙 Y).left
        have hc := hcY z
        simp only [atGeneric_eq] at hc
        rw [← hc, ← Over.comp_left, comp_add, ModuleObj.comp_smul, Category.comp_id, map_add, cm,
          add_comm]
    have hzero_fib : (D.line.pull π).picClass.atPoint (A := Y) (0 : Y ⟶ Y) = 0 := by
      have h0fac : (0 : Y ⟶ Y) = toUnit Y ≫ (0 : 𝟙_ _ ⟶ Y) := (AddMonObj.comp_zero (toUnit Y)).symm
      rw [h0fac, Pic.atPoint, Over.comp_left, Pic.pull_comp]
      have h0pt : (D.line.pull π).picClass.pull (0 : 𝟙_ _ ⟶ Y).left = 0 := by
        change (D.line.pull π).picClass.atPoint (A := Y) (0 : 𝟙_ _ ⟶ Y) = 0
        rw [← Pic.pull_picClass, hbc.atPoint_pull, map_zero]
        let η : (Over.map β).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶
            𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) :=
          Over.homMk β (Category.comp_id β)
        have h0β : (0 : (Over.map β).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ D.group) =
            η ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group) :=
          (AddMonObj.comp_zero η).symm
        rw [h0β, Pic.atPoint, Over.comp_left, Pic.pull_comp, hzero_D, map_zero]
      rw [h0pt, map_zero]
    change (D.line.pull π).picClass + (D.line.pull π).picClass + (D.line.pull π).picClass.pull bY'.left =
      (D.line.pull π).picClass.pull cY'.left at hlaw
    rw [hbY_eq, hcY_eq] at hlaw
    change (D.line.pull π).picClass =
      (D.line.pull π).picClass.atPoint (traceOneStarInt (P.E s) • 𝟙 Y + 𝟙 Y) -
        (D.line.pull π).picClass.atPoint (traceOneStarInt (P.E s) • 𝟙 Y) -
        (D.line.pull π).picClass.atPoint (𝟙 Y) +
        (D.line.pull π).picClass.atPoint (0 : Y ⟶ Y)
    rw [hzero_fib, add_zero]
    change (D.line.pull π).picClass =
      (D.line.pull π).picClass.pull (traceOneStarInt (P.E s) • 𝟙 Y + 𝟙 Y).left -
        (D.line.pull π).picClass.pull (traceOneStarInt (P.E s) • 𝟙 Y).left -
        (D.line.pull π).picClass.pull (Over.Hom.left (𝟙 Y))
    rw [Over.id_left, Pic.pull_id]
    linear_combination (norm := abel) hlaw
  exact sub_eq_zero.mp (Pic.eq_zero_of_pull_abelian_fibre_eq_zero
    (K.val.toRingHom.comp (algebraMap (𝓞 K) K))
    (K.val.injective.comp (IsFractionRing.injective (𝓞 K) K)) D.group
    (IsPullback.of_hasPullback D.group.hom β) hzero hfib)

private lemma traceOneGraphClass_pull_cm_aux {E : Type} [Field E] [CMType E] [WeilData E]
    {S : Scheme.{0}} {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    {c : Pic A.left} (cube : c.CubeLaw) {b : 𝓞 E} {M : ℕ} (hM : b * star b = (M : 𝓞 E))
    (hadj : ∀ x y : A ⟶ A, c.pairing x (b • y) = c.pairing (star b • x) y) :
    (traceOneGraphClass (E := E) c).pull (b • 𝟙 A).left = M • traceOneGraphClass (E := E) c := by
  have hadd (x y z : A ⟶ A) : c.pairing (x + y) z = c.pairing x z + c.pairing y z := by
    unfold Pic.pairing
    linear_combination (norm := abel) cube x y z
  have hnsmul (n : ℕ) (x y : A ⟶ A) : c.pairing (n • x) y = n • c.pairing x y := by
    induction n with
    | zero => simp [Pic.pairing]
    | succ n ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
  have h_at : (traceOneGraphClass (E := E) c).pull (b • 𝟙 A).left =
      c.pairing (traceOneStarInt E • (b • 𝟙 A)) (b • 𝟙 A) := by
    change (traceOneGraphClass (E := E) c).atPoint (b • 𝟙 A) = _
    simp [traceOneGraphClass, Pic.atPoint, Pic.pairing, ← c.pull_comp, ← Over.comp_left,
      comp_add, ModuleObj.comp_smul]
  rw [h_at, hadj, ← mul_smul, ← mul_smul,
    show star b * traceOneStarInt E * b = (b * star b) * traceOneStarInt E by ring,
    hM, mul_smul, Nat.cast_smul_eq_nsmul, hnsmul]
  rfl

/-- **Unconditional integral UNSQUARED norm-similitude pullback over `Spec (𝓞 K)` (ZERO factor of 2,
all primes including `p = 2`):**
for any `b : 𝓞 (P.E s)` with `b * star b = (M : 𝓞 (P.E s))`, pulling back `D.line` along `[b]`
equals `M • D.line.picClass` directly over `Spec (𝓞 K)`. -/
theorem PrincipalThetaModel.pull_cm_eq_nsmul_of_markedThetaPowers (P : Parameters k) (s : ℕ)
    (D : PrincipalThetaModel K) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    (b : 𝓞 (P.E s)) {M : ℕ} (hM : b * star b = (M : 𝓞 (P.E s))) :
    (D.line.pull (b • 𝟙 D.group).left).picClass = M • D.line.picClass := by
  have hgraph := D.picClass_eq_traceOneGraphClass_of_markedThetaPowers P s u powers cm
  have hcube := D.integralCubeLaw_of_markedThetaPowers P s u lat powers
  rw [← Pic.pull_picClass]
  conv_lhs => rw [hgraph]
  conv_rhs => rw [hgraph]
  exact traceOneGraphClass_pull_cm_aux hcube hM
    (fun x y ↦ D.rosati_right_of_markedThetaPowers P s u lat powers cm b x y)

/-- **Unconditional base-change transport of all five cubical/Rosati/similitude laws to ANY base
scheme `f : S' ⟶ Spec (𝓞 K)`** (including `integralBase`, `ValuativeArc O`, `Spec (embValRing p)`,
`Spec K`, and `Spec ℂ`):
on `A' := (Over.pullback f).obj D.group` and `L' := D.line.pull π_f`, proves simultaneously:
1. `L'.picClass.CubeLaw`,
2. `L'.picClass.ParallelogramLaw`,
3. `L'.picClass = traceOneGraphClass (E := P.E s) L'.picClass`,
4. CM Rosati adjunction `L'.picClass.pairing (b • x) y = L'.picClass.pairing x (star b • y)`,
5. Unsquared norm-similitude pullback `(L'.pull (b • 𝟙 A').left).picClass = M • L'.picClass`. -/
theorem PrincipalThetaModel.baseChange_cubical_rosati_similitude_of_markedThetaPowers
    (P : Parameters k) (s : ℕ) (D : PrincipalThetaModel K) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    {S' : Scheme.{0}} (f : S' ⟶ Spec (CommRingCat.of (𝓞 K))) :
    let A' := (Over.pullback f).obj D.group
    let π : A'.left ⟶ D.group.left := ((Over.mapPullbackAdj f).counit.app D.group).left
    let L' := D.line.pull π
    L'.picClass.CubeLaw ∧
    L'.picClass.ParallelogramLaw ∧
    L'.picClass = traceOneGraphClass (E := P.E s) L'.picClass ∧
    (∀ {T : Over S'} (b : 𝓞 (P.E s)) (x y : T ⟶ A'),
      L'.picClass.pairing (b • x) y = L'.picClass.pairing x (star b • y)) ∧
    (∀ (b : 𝓞 (P.E s)) {M : ℕ}, b * star b = (M : 𝓞 (P.E s)) →
      (L'.pull (b • 𝟙 A').left).picClass = M • L'.picClass) := by
  let A' := (Over.pullback f).obj D.group
  let π : A'.left ⟶ D.group.left := ((Over.mapPullbackAdj f).counit.app D.group).left
  let L' := D.line.pull π
  let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) f (A := D.group)
  have hcube : L'.picClass.CubeLaw := by
    rw [← Pic.pull_picClass]
    exact hbc.cubeLaw_pull _ (D.integralCubeLaw_of_markedThetaPowers P s u lat powers)
  have hpar : L'.picClass.ParallelogramLaw := by
    rw [← Pic.pull_picClass]
    exact hbc.parallelogram_pull _ (D.parallelogramLaw_of_markedThetaPowers P s u lat powers)
  have hgraph : L'.picClass = traceOneGraphClass (E := P.E s) L'.picClass := by
    rw [← Pic.pull_picClass, ← traceOneGraphClass_pull (A' := A') hbc,
      ← D.picClass_eq_traceOneGraphClass_of_markedThetaPowers P s u powers cm]
  have hros : ∀ {T : Over S'} (b : 𝓞 (P.E s)) (x y : T ⟶ A'),
      L'.picClass.pairing (b • x) y = L'.picClass.pairing x (star b • y) := fun b x y ↦ by
    rw [← Pic.pull_picClass, hbc.pairing_pull, hbc.pairing_pull, map_smul, map_smul]
    exact D.rosati_of_markedThetaPowers P s u lat powers cm b _ _
  have hsim : ∀ (b : 𝓞 (P.E s)) {M : ℕ}, b * star b = (M : 𝓞 (P.E s)) →
      (L'.pull (b • 𝟙 A').left).picClass = M • L'.picClass := fun b M hM ↦ by
    rw [← Pic.pull_picClass]
    conv_lhs => rw [hgraph]
    conv_rhs => rw [hgraph]
    exact traceOneGraphClass_pull_cm_aux hcube hM fun x y ↦ by
      simpa only [star_star] using (hros (star b) x y).symm
  exact ⟨hcube, hpar, hgraph, hros, hsim⟩

end PrincipalMarkedRosati

end ERH.VacuumDescent

/-! ## Section 7: Zero-`hclass` `HasMarkedThetaPowers` (`C/END-06`) on `MarkedPrincipalCMStage` and
`HasMarkedCMPrincipalization` (Direct Consumer for `GlobalCMModelToTheta.lean`) -/

namespace ERH.VacuumDescent.CubicalFibreModel

section MarkedStagePowers

open New.Space ERH.VacuumDescent.AppellHumbertLine

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Zero-`hclass`, zero-`hj_add` `HasMarkedThetaPowers` (`C/END-06`) on `MarkedPrincipalCMStage`:**
given `G : MarkedPrincipalCMStage P s K` and an isomorphism
`j : P.cmVariety s ≅ (G.principal.group)_ℂ` intertwining the exponentials `uQ.expMap` and
`G.uniformisation.expMap`, automatically derives:
1. additivity of `j` (from `uQ.surjective`),
2. exact class equality `(G.principal.line.pull π).picClass = (physicalSignedLine P s).line.picClass.pull j.inv.left`
   (from `G.divisor` + `exists_isomorphism_of_matching_coverFrames` on `P.cmVariety s`), and
3. `HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation` via
   `PrincipalThetaModel.hasMarkedThetaPowers_of_iso_cmVariety`. -/
theorem MarkedPrincipalCMStage.hasMarkedThetaPowers_of_iso_cmVariety (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (j : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group)
    (hj_exp : ∀ z : InfinitePlace (P.E s) × Unit → ℂ,
      (P.cmVarietyUniformisation s).expMap z ≫ j.hom = G.uniformisation.expMap z) :
    HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation := by
  let Q := P.cmVariety s
  let uQ := P.cmVarietyUniformisation s
  let β := complexBase K.val.toRingHom
  let Y := (Over.pullback β).obj G.principal.group
  let π : Y.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj β).counit.app G.principal.group).left
  have hj_add : ∀ x y : ComplexPoint Q, (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom := by
    intro x y
    obtain ⟨zx, rfl⟩ := uQ.surjective x
    obtain ⟨zy, rfl⟩ := uQ.surjective y
    rw [← map_add, hj_exp, map_add, ← hj_exp, ← hj_exp]
  have hj_hom_inv : j.hom.left ≫ j.inv.left = 𝟙 Q.left := by
    rw [← Over.comp_left, j.hom_inv_id, Over.id_left]
  have hj_inv_hom : j.inv.left ≫ j.hom.left = 𝟙 Y.left := by
    rw [← Over.comp_left, j.inv_hom_id, Over.id_left]
  -- Build a `CoverFrame` for `G.principal.line.pull (j.hom.left ≫ π)` on `Q` with automorphy `ahMultiplier`.
  let C := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
    (M := G.principal.model G.parallelogram) G.uniformisation G.lattice G.principal.isSection
    G.divisor
  have hpoint (z : InfinitePlace (P.E s) × Unit → ℂ) :
      atGeneric (O := ℂ) uQ.expMap z ≫ (j.hom.left ≫ π) = C.point z := by
    rw [← Category.assoc]
    have h1 : atGeneric (O := ℂ) uQ.expMap z ≫ j.hom.left =
        atGeneric (O := ℂ) G.uniformisation.expMap z := by
      simp only [atGeneric_eq, ← Over.comp_left]
      exact congrArg Over.Hom.left (hj_exp z)
    rw [h1]
    exact (complexPointEquiv_left (M := G.principal.model G.parallelogram)
      (Variety.isGroupBaseChange_counit (O := ℤ) β) (G.uniformisation.expMap z)).symm
  let L_Q := (G.principal.line.pull π).pull j.hom.left
  have hlands (z : InfinitePlace (P.E s) × Unit → ℂ) (i : G.principal.chart) :
      LandsIn (atGeneric (O := ℂ) uQ.expMap z) (L_Q.opens i) ↔
        LandsIn (C.point z) (G.principal.line.opens i) := by
    change LandsIn (atGeneric (O := ℂ) uQ.expMap z) (j.hom.left ⁻¹ᵁ (π ⁻¹ᵁ G.principal.line.opens i)) ↔ _
    rw [landsIn_preimage, landsIn_preimage, Category.assoc, hpoint z]
    rfl
  let F₀ : CoverFrame (atGeneric (O := ℂ) uQ.expMap) L_Q :=
    { value := C.basis
      nonzero := fun z i hi ↦ C.nonzero z i ((hlands z i).mp hi)
      analytic := fun z i hi ↦ C.analytic z i ((hlands z i).mp hi)
      transition := fun z i j' hi hj' ↦ by
        change C.basis z i * G.principal.line.transition i j' _
          ((atGeneric (O := ℂ) uQ.expMap z ≫ j.hom.left) ≫ π) = _
        rw [Category.assoc, hpoint z]
        exact C.transition z i j' ((hlands z i).mp hi) ((hlands z j').mp hj') }
  have hpar_Y : (G.principal.line.pull π).picClass.ParallelogramLaw (A := Y) := by
    let hbc := Variety.isGroupBaseChange_counit (O := ℤ) β (A := G.principal.group)
    rw [← Pic.pull_picClass]
    exact hbc.parallelogram_pull _ G.parallelogram
  have hj_over_add : IsAdditive j.hom := by
    apply isAdditive_of_universal
    let : IsAbelianScheme (Q ⊗ Q) := IsAbelianScheme.prod
    have hsep2 := isSeparatingFamily_atGeneric_of_surjective
      (uQ.square (P.isProjEmbedding_cmVarietyBundle s)).surjective
    rw [atGeneric_eq] at hsep2
    refine hsep2.hom_ext fun w ↦ ?_
    simp only [comp_add, ← Category.assoc]
    rw [uQ.square_expMap_fst, uQ.square_expMap_snd, ← map_add, hj_exp, hj_exp, hj_exp, map_add]
  have hpar_LQ : L_Q.picClass.ParallelogramLaw (A := Q) := by
    intro T' x' y'
    have hev (t : T' ⟶ Q) :
        L_Q.picClass.atPoint t = (G.principal.line.pull π).picClass.atPoint (t ≫ j.hom) := by
      change ((G.principal.line.pull π).pull j.hom.left).picClass.pull t.left =
        (G.principal.line.pull π).picClass.pull (t ≫ j.hom).left
      rw [← Pic.pull_picClass (G.principal.line.pull π) j.hom.left, ← Pic.pull_comp, Over.comp_left]
    simp only [hev, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
    exact hpar_Y (x' ≫ j.hom) (y' ≫ j.hom)
  obtain ⟨w, hw, -⟩ := exists_isomorphism_of_matching_coverFrames uQ
    (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s)
    hpar_LQ (physicalSignedLine P s).parallelogram F₀ (physicalSignedLine P s).frame (by
      intro l hl z i j' hi _
      obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp (P.lattice_cmVarietyUniformisation s ▸ hl)
      change C.basis (z + realImage γ) i * (physicalSignedLine P s).frame.value z j' =
        C.basis z i * (physicalSignedLine P s).frame.value (z + realImage γ) j'
      rw [C.automorphy γ hγ z i ((hlands z i).mp hi), (physicalSignedLine P s).automorphy γ hγ]
      ring)
  have hLQ_eq : L_Q.picClass = (physicalSignedLine P s).line.picClass :=
    LineBundle.picClass_eq_iff.mpr ⟨w, hw⟩
  have hclass :
      (G.principal.line.pull π).picClass = (physicalSignedLine P s).line.picClass.pull j.inv.left := by
    rw [← hLQ_eq]
    have h1 : L_Q.picClass = (G.principal.line.pull π).picClass.pull j.hom.left :=
      (Pic.pull_picClass (G.principal.line.pull π) j.hom.left).symm
    rw [h1, ← Pic.pull_comp, hj_inv_hom, Pic.pull_id]
  have hpow_ofIso := G.principal.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_add hclass
  have hexp_eq : atGeneric (O := ℂ) (uQ.ofIso j hj_add).expMap =
      atGeneric (O := ℂ) G.uniformisation.expMap := by
    funext z
    simp only [atGeneric_eq, Uniformisation.ofIso, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact congrArg Over.Hom.left (hj_exp z)
  refine ⟨hexp_eq ▸ hpow_ofIso.1, ?_⟩
  obtain ⟨d, J, hfinJ, N, hN_cls, hN_emb, hN_up⟩ := hpow_ofIso.2
  exact ⟨d, J, hfinJ, N, hN_cls, hN_emb, hexp_eq ▸ hN_up⟩

/-- **Zero-`j`, zero-`hclass` `HasMarkedThetaPowers` (`C/END-06`) on `MarkedPrincipalCMStage` from any
complex-fibre projective embedding satisfying `ParallelogramLaw`:**
constructs the unique CM-linear isomorphism `j : P.cmVariety s ≅ (G.principal.group)_ℂ` via
`P.existsUnique_cmVarietyIso_of_periods` and delegates to
`MarkedPrincipalCMStage.hasMarkedThetaPowers_of_iso_cmVariety`. -/
theorem MarkedPrincipalCMStage.hasMarkedThetaPowers_of_isProjEmbedding (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    {J : Type} [Finite J]
    {N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group).left J}
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group).hom)
    (parN : N.picClass.ParallelogramLaw) :
    HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation := by
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let β := complexBase K.val.toRingHom
  let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) β (A := G.principal.group)
  have hcm : ∀ (b : 𝓞 (P.E s)) z,
      G.uniformisation.expMap (cmActionFock (P.E s) Unit b z) = b • G.uniformisation.expMap z := by
    intro b z
    apply hbc.pointEquiv.injective
    apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact G.cm_marked b z
  obtain ⟨j, ⟨-, hj_exp⟩, -⟩ :=
    P.existsUnique_cmVarietyIso_of_periods s G.uniformisation (ContinuousLinearEquiv.refl ℂ _)
      (fun z ↦ by simp only [ContinuousLinearEquiv.refl_apply, G.lattice])
      (fun b z ↦ by simpa only [ContinuousLinearEquiv.refl_apply] using hcm b z) emb parN
  exact G.hasMarkedThetaPowers_of_iso_cmVariety P s j (fun z ↦ by
    simpa only [ContinuousLinearEquiv.refl_apply] using hj_exp z)

/-- **Cofinal `MarkedPrincipalCMStage` WITH `HasMarkedThetaPowers` (`C/END-06`) directly from
`HasMarkedCMPrincipalization` on an `e : P.cmVariety s ≅ M.group_ℂ`-marked model:**
exact drop-in upgrade of `HasMarkedCMPrincipalization.exists_stage` for `GlobalCMModelToTheta.lean`
(`carbon-27`), supplying `HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation` alongside
every cofinal stage `G : MarkedPrincipalCMStage P s M` with ZERO extra hypotheses! -/
theorem HasMarkedCMPrincipalization.exists_stage_with_markedThetaPowers_of_iso_cmVariety
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} [ModuleObj (𝓞 (P.E s)) M.group]
    (e : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj M.group)
    (he_add : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ e.hom = x ≫ e.hom + y ≫ e.hom)
    {symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line}
    (mark : HasMarkedCMPrincipalization (P := P) (n := s)
      ((P.cmVarietyUniformisation s).ofIso e he_add) symm) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T →
        ∃ G : MarkedPrincipalCMStage P s T,
          HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation := by
  obtain ⟨F, hF, hKF, models⟩ := mark
  refine ⟨F, hF, hKF, fun T _ hFT ↦ ?_⟩
  obtain ⟨b, par, u', lat', hexp, cm, div, _⟩ := models T hFT
  let G : MarkedPrincipalCMStage P s T :=
    ⟨PrincipalThetaModel.ofBaseChange M.group M.line (hKF.trans hFT)
        M.rigidification M.rigidified symm b,
      inferInstanceAs (ModuleObj (𝓞 (P.E s))
        (PrincipalThetaModel.groupOver M.group (hKF.trans hFT))),
      par, u', lat', cm, div⟩
  -- Build the canonical complex-fibre isomorphism `j : P.cmVariety s ≅ (G.principal.group)_ℂ`
  -- factoring `e : P.cmVariety s ≅ M.group_ℂ` across `complexBase T ≫ specMap incl = complexBase K`.
  let ι_KT : Spec (CommRingCat.of (𝓞 T)) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    specMap (ringOfIntegersIncl (hKF.trans hFT))
  have hcomp_base : complexBase T.val.toRingHom ≫ ι_KT = complexBase K.val.toRingHom := by
    change specMap _ ≫ specMap _ = specMap _
    rw [← Spec.map_comp]
    congr 1
  let A_K := (Over.pullback (complexBase K.val.toRingHom)).obj M.group
  let A_T := (Over.pullback (complexBase T.val.toRingHom)).obj G.principal.group
  have hpb_TK : IsPullback (pullback.fst M.group.hom ι_KT) G.principal.group.hom M.group.hom ι_KT :=
    IsPullback.of_hasPullback M.group.hom ι_KT
  have hpb_CT : IsPullback (pullback.fst G.principal.group.hom (complexBase T.val.toRingHom))
      A_T.hom G.principal.group.hom (complexBase T.val.toRingHom) :=
    IsPullback.of_hasPullback G.principal.group.hom (complexBase T.val.toRingHom)
  have hpb_CK : IsPullback (pullback.fst M.group.hom (complexBase K.val.toRingHom))
      A_K.hom M.group.hom (complexBase K.val.toRingHom) :=
    IsPullback.of_hasPullback M.group.hom (complexBase K.val.toRingHom)
  have hpb_paste :
      IsPullback (pullback.fst G.principal.group.hom (complexBase T.val.toRingHom) ≫
          pullback.fst M.group.hom ι_KT)
        A_T.hom M.group.hom (complexBase K.val.toRingHom) :=
    hcomp_base ▸ hpb_CT.paste_horiz hpb_TK
  let iso_AT_AK_left : A_T.left ≅ A_K.left :=
    IsPullback.isoPullback hpb_paste
  have hiso_fst : iso_AT_AK_left.hom ≫ pullback.fst M.group.hom (complexBase K.val.toRingHom) =
      pullback.fst G.principal.group.hom (complexBase T.val.toRingHom) ≫ pullback.fst M.group.hom ι_KT :=
    IsPullback.isoPullback_hom_fst hpb_paste
  have hiso_snd : iso_AT_AK_left.hom ≫ A_K.hom = A_T.hom :=
    IsPullback.isoPullback_hom_snd hpb_paste
  let iso_AT_AK : A_T ≅ A_K := Over.isoMk iso_AT_AK_left hiso_snd
  let j : P.cmVariety s ≅ A_T := e ≪≫ iso_AT_AK.symm
  have hj_exp (z : InfinitePlace (P.E s) × Unit → ℂ) :
      (P.cmVarietyUniformisation s).expMap z ≫ j.hom = G.uniformisation.expMap z := by
    apply (cancel_mono iso_AT_AK.hom).mp
    dsimp only [j, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply Over.OverMorphism.ext
    apply hpb_CK.hom_ext
    · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
      change ((P.cmVarietyUniformisation s).expMap z).left ≫ e.hom.left ≫
          pullback.fst M.group.hom (complexBase K.val.toRingHom) =
        (G.uniformisation.expMap z).left ≫ iso_AT_AK_left.hom ≫
          pullback.fst M.group.hom (complexBase K.val.toRingHom)
      rw [hiso_fst]
      have h1 : (G.uniformisation.expMap z).left ≫
          pullback.fst G.principal.group.hom (complexBase T.val.toRingHom) =
          (markedExpMap (M := G.principal.model par) G.uniformisation z).left :=
        (complexPointEquiv_left (M := G.principal.model par)
          (Variety.isGroupBaseChange_counit (complexBase T.val.toRingHom) (A := G.principal.group))
          (G.uniformisation.expMap z)).symm
      have h2 : (((P.cmVarietyUniformisation s).ofIso e he_add).expMap z).left ≫
          pullback.fst M.group.hom (complexBase K.val.toRingHom) =
          (markedExpMap (M := M) ((P.cmVarietyUniformisation s).ofIso e he_add) z).left := by
        simp only [markedExpMap, markedExpMapOfBaseChange, AddMonoidHom.coe_comp,
          AddEquiv.coe_toAddMonoidHom, Function.comp_apply, complexPointEquiv_left]
        rfl
      rw [← Category.assoc]
      change (((P.cmVarietyUniformisation s).ofIso e he_add).expMap z).left ≫
          pullback.fst M.group.hom (complexBase K.val.toRingHom) = _
      rw [h2]
      have h3 : (G.uniformisation.expMap z).left ≫
          (pullback.fst G.principal.group.hom (complexBase T.val.toRingHom) ≫
            pullback.fst M.group.hom ι_KT) =
          (markedExpMap (M := M) ((P.cmVarietyUniformisation s).ofIso e he_add) z).left := by
        refine (Category.assoc (G.uniformisation.expMap z).left
          (pullback.fst G.principal.group.hom (complexBase T.val.toRingHom))
          (pullback.fst M.group.hom ι_KT)).symm.trans ?_
        rw [h1]
        exact hexp z
      exact h3.symm
    · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
      change ((P.cmVarietyUniformisation s).expMap z).left ≫ e.hom.left ≫ A_K.hom =
        (G.uniformisation.expMap z).left ≫ iso_AT_AK_left.hom ≫ A_K.hom
      rw [hiso_snd, Over.w, Over.w, Over.w]
  exact ⟨G, G.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_exp⟩

end MarkedStagePowers

end ERH.VacuumDescent.CubicalFibreModel

/-! ## Section 8: Field-Extension Base Change for Unit-Content `ERH.ThetaModel` -/

namespace ERH.ThetaModel

section ExtendField

open MvPowerSeries

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma norm_eq_one_of_unit_fractionalIdeal {F : IntermediateField ℚ ℂ} [NumberField F]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {c : ℂ_[p]}
    (hle : ∀ x : F, x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) → ‖ιₚ (F.val x)‖ ≤ ‖c‖)
    (heq : ∃ x : F, x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ∧ ‖ιₚ (F.val x)‖ = ‖c‖) :
    ‖c‖ = 1 := by
  apply le_antisymm
  · obtain ⟨x, hx, hxc⟩ := heq
    rw [← hxc]
    rw [FractionalIdeal.mem_one_iff] at hx
    obtain ⟨y, rfl⟩ := hx
    have hint : IsIntegral ℤ (F.val (algebraMap (𝓞 F) F y)) :=
      (RingOfIntegers.isIntegral_coe y).map (F.val.restrictScalars ℤ)
    exact New.norm_iota_le_one_of_isIntegral hint p
  · have h1 : (1 : F) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
      rw [FractionalIdeal.mem_one_iff]
      exact ⟨1, map_one _⟩
    simpa only [map_one, norm_one] using hle 1 h1

/-- **Base-change a unit-content (`M.v = 1`) `ERH.ThetaModel P s` to any larger number field
`F ≥ M.K`:** preserves `a`, `s_upper`, `v = 1`, `F_vac`, `sourceProfile`, `U.map F.val`, and
`X.map F.val` identically so any `TM` can be paired directly with the unconditionally constructed
physical `MarkedPrincipalCMStage` over `F ≥ (TM P s).K`. -/
def extendField_of_v_eq_one {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F) :
    ERH.ThetaModel P s :=
  let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
  have hcomp_C : F.val.toRingHom.comp ι = M.K.val.toRingHom := rfl
  have hcomp_Cp : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (ιₚ.comp F.val.toRingHom).comp ι = ιₚ.comp M.K.val.toRingHom := fun _ _ _ ↦ rfl
  have hU_map : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (M.U.map ι).map (ιₚ.comp F.val.toRingHom) = M.U.map (ιₚ.comp M.K.val.toRingHom) :=
    fun p _ _ ↦ by rw [MvPowerSeries.map_map, hcomp_Cp p]
  have hX_map : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ((M.X τ).map ι).map (ιₚ.comp F.val.toRingHom) = (M.X τ).map (ιₚ.comp M.K.val.toRingHom) :=
    fun p _ _ τ ↦ by rw [MvPowerSeries.map_map, hcomp_Cp p]
  { K := F
    a := M.a
    ha_ne := M.ha_ne
    s_upper := M.s_upper
    hs_upper_ne := M.hs_upper_ne
    v := 1
    hv_ne := one_ne_zero
    U := M.U.map ι
    hU₀ := by
      rw [constantCoeff_map]
      exact (map_ne_zero ι).mpr M.hU₀
    X := fun τ ↦ (M.X τ).map ι
    hX₀ := fun τ ↦ by rw [constantCoeff_map, M.hX₀ τ, map_zero]
    hX_lin := by
      have hmat :
          (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((M.X τ).map ι)) =
          ι.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (M.X τ)) := by
        ext τ τ'
        simp [coeff_map]
      rw [hmat, ← RingHom.map_det]
      exact M.hX_lin.map ι
    frame :=
      ⟨fun V _ ↦ by
        obtain ⟨F_K, hF_K⟩ := M.frame.1 V
        exact ⟨F_K.map ι, by rw [MvPowerSeries.map_map, hcomp_C, hF_K]⟩,
       fun γ₂ hγ₂ ↦ hKF (M.frame.2.1 γ₂ hγ₂),
       M.frame.2.2⟩
    upper := fun V _ p _ _ δ M_nat hM0 hδM hpM hpq hpd hdisc x hx ↦ by
      simpa only [hU_map p, hX_map p] using M.upper V hM0 hδM hpM hpq hpd hdisc hx
    level := fun {p} _ _ {β p₀ p₁} hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop 𝔪 h𝔪 D hD c_v hle heq ↦ by
      have hcv : ‖c_v‖ = 1 := norm_eq_one_of_unit_fractionalIdeal hle heq
      have hle_K : ∀ x : M.K, x ∈ M.v → ‖ιₚ (M.K.val x)‖ ≤ ‖c_v‖ := by
        intro x hx
        rw [hv, FractionalIdeal.mem_one_iff] at hx
        obtain ⟨y, rfl⟩ := hx
        rw [hcv]
        exact New.norm_iota_le_one_of_isIntegral
          ((RingOfIntegers.isIntegral_coe y).map (M.K.val.restrictScalars ℤ)) p
      have heq_K : ∃ x : M.K, x ∈ M.v ∧ ‖ιₚ (M.K.val x)‖ = ‖c_v‖ := by
        refine ⟨1, ?_, by rw [map_one, map_one, norm_one, hcv]⟩
        rw [hv, FractionalIdeal.mem_one_iff]
        exact ⟨1, map_one _⟩
      simpa only [hU_map p, hX_map p] using
        M.level hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop 𝔪 h𝔪 D hD c_v hle_K heq_K
    split_unit := fun hspl ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := M.split_unit hspl
      have hmat :
          (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((M.X τ).map ι)) =
          ι.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (M.X τ)) := by
        ext τ τ'
        simp [coeff_map]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [constantCoeff_map]; exact h1
      · intro α hα; rw [coeff_map]; exact h2 α hα
      · intro τ α hα; rw [coeff_map]; exact h3 τ α hα
      · rw [hmat, ← RingHom.map_det]
        exact h4
    torsion_readings := M.torsion_readings }

@[simp]
lemma extendField_of_v_eq_one_K {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F) :
    (M.extendField_of_v_eq_one hv F hKF).K = F := rfl

@[simp]
lemma extendField_of_v_eq_one_a {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F) :
    (M.extendField_of_v_eq_one hv F hKF).a = M.a := rfl

@[simp]
lemma extendField_of_v_eq_one_s_upper {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F) :
    (M.extendField_of_v_eq_one hv F hKF).s_upper = M.s_upper := rfl

@[simp]
lemma extendField_of_v_eq_one_v {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F) :
    (M.extendField_of_v_eq_one hv F hKF).v = 1 := rfl

@[simp]
lemma extendField_of_v_eq_one_F_vac {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F) :
    (M.extendField_of_v_eq_one hv F hKF).F_vac = M.F_vac := rfl

@[simp]
lemma extendField_of_v_eq_one_map_U {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F) :
    (M.extendField_of_v_eq_one hv F hKF).U.map F.val.toRingHom = M.U.map M.K.val.toRingHom := by
  change (M.U.map (IntermediateField.inclusion hKF).toRingHom).map F.val.toRingHom = _
  rw [MvPowerSeries.map_map]
  rfl

@[simp]
lemma extendField_of_v_eq_one_map_X {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F) (τ : P.Φ s) :
    ((M.extendField_of_v_eq_one hv F hKF).X τ).map F.val.toRingHom =
      (M.X τ).map M.K.val.toRingHom := by
  change ((M.X τ).map (IntermediateField.inclusion hKF).toRingHom).map F.val.toRingHom = _
  rw [MvPowerSeries.map_map]
  rfl

lemma sourceProfile_extendField_of_v_eq_one {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (hKF : ∀ s : ℕ, (TM s).K ≤ F s) :
    ERH.ThetaModel.sourceProfile (fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s)) =
      ERH.ThetaModel.sourceProfile TM := rfl

end ExtendField

end ERH.ThetaModel

/-! ## Section 9: Zero-Premise `HasMarkedThetaPowers` (`C/END-06`), Integral Cube/Rosati/Similitude,
and Unit-Reading Primitivity on ANY `MarkedPrincipalCMStage` (Cycle 155) -/

namespace ERH.VacuumDescent.CubicalFibreModel

section UnconditionalStagePowers

open New.Space ERH.VacuumDescent.AppellHumbertLine

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma markedStage_uniformisation_cm {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ) :
    letI := G.action
    G.uniformisation.expMap (cmActionFock (P.E s) Unit a z) = a • G.uniformisation.expMap z := by
  let _ := G.action
  let h := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (complexBase K.val.toRingHom) (A := G.principal.group)
  apply h.pointEquiv.injective
  apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
  rw [map_smul, ModuleObj.comp_smul]
  exact G.cm_marked a z

/-- **Zero-premise `HasMarkedThetaPowers` (`C/END-06`) on ANY `MarkedPrincipalCMStage P s K`:**
discharges `(j, hj_add, hj_exp, hclass)` AND complex-fibre projective embedding unconditionally
from `MarkedPrincipalCMStage.existsUnique_cmVarietyIso` (`PhysicalHalfIdealSignedStage.lean:231`).
ZERO extra hypotheses beyond `G : MarkedPrincipalCMStage P s K`! -/
theorem MarkedPrincipalCMStage.hasMarkedThetaPowers (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation := by
  obtain ⟨i, ⟨-, hmark⟩, -⟩ := G.existsUnique_cmVarietyIso P s
  exact G.hasMarkedThetaPowers_of_iso_cmVariety P s i.symm fun z ↦ by
    rw [← hmark z, Category.assoc]
    simp only [Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

/-- Definitional agreement between `G.chart` and the signed charts built from
`G.hasMarkedThetaPowers P s` (proof irrelevance of `ParallelogramLaw` and `HasSignedThetaDivisor`). -/
lemma MarkedPrincipalCMStage.chart_eq_signedCharts_of_hasMarkedThetaPowers
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) :
    let powers := G.hasMarkedThetaPowers P s
    let par := G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
    signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
      (M := G.principal.model par) G.uniformisation G.lattice G.principal.isSection
      (powers.signedDivisor G.lattice par) = G.chart := rfl

/-- **Zero-premise integral `CubeLaw` on ANY `MarkedPrincipalCMStage P s K` over `Spec (𝓞 K)`.** -/
theorem MarkedPrincipalCMStage.integralCubeLaw (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    G.principal.line.picClass.CubeLaw :=
  G.principal.integralCubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice
    (G.hasMarkedThetaPowers P s)

/-- Upgrade any `MarkedPrincipalCMStage P s K` unconditionally to an `IntegralCMStage P s K`. -/
def MarkedPrincipalCMStage.toIntegralCMStage (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    IntegralCMStage P s K :=
  ⟨G, G.integralCubeLaw P s⟩

/-- **Zero-premise complex-square CM Rosati adjunction on ANY `MarkedPrincipalCMStage P s K`.** -/
theorem MarkedPrincipalCMStage.complexRosati (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (b : 𝓞 (P.E s)) :
    letI := G.action
    let x := CartesianMonoidalCategory.fst G.principal.group G.principal.group
    let y := CartesianMonoidalCategory.snd G.principal.group G.principal.group
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app
      (G.principal.group ⊗ G.principal.group)).left
    (G.principal.line.picClass.pairing (b • x) y).pull π =
      (G.principal.line.picClass.pairing x (star b • y)).pull π :=
  letI := G.action
  G.principal.complexRosati_of_markedThetaPowers P s G.uniformisation G.lattice
    (G.hasMarkedThetaPowers P s) (markedStage_uniformisation_cm G) b

/-- **Zero-premise integral CM Rosati adjunction over `Spec (𝓞 K)` on ANY `MarkedPrincipalCMStage`.** -/
theorem MarkedPrincipalCMStage.rosati (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (b : 𝓞 (P.E s)) {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ G.principal.group) :
    letI := G.action
    G.principal.line.picClass.pairing (b • x) y =
      G.principal.line.picClass.pairing x (star b • y) :=
  letI := G.action
  G.principal.rosati_of_markedThetaPowers P s G.uniformisation G.lattice
    (G.hasMarkedThetaPowers P s) (markedStage_uniformisation_cm G) b x y

/-- **Zero-premise integral `traceOneGraphClass` identity on ANY `MarkedPrincipalCMStage`.** -/
theorem MarkedPrincipalCMStage.picClass_eq_traceOneGraphClass (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    letI := G.action
    G.principal.line.picClass = traceOneGraphClass (E := P.E s) G.principal.line.picClass :=
  letI := G.action
  G.principal.picClass_eq_traceOneGraphClass_of_markedThetaPowers P s G.uniformisation
    (G.hasMarkedThetaPowers P s) (markedStage_uniformisation_cm G)

/-- **Zero-premise integral unsquared norm-similitude pullback on ANY `MarkedPrincipalCMStage`.** -/
theorem MarkedPrincipalCMStage.pull_cm_eq_nsmul (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (b : 𝓞 (P.E s)) {M : ℕ} (hM : b * star b = (M : 𝓞 (P.E s))) :
    letI := G.action
    (G.principal.line.pull (b • 𝟙 G.principal.group).left).picClass =
      M • G.principal.line.picClass :=
  letI := G.action
  G.principal.pull_cm_eq_nsmul_of_markedThetaPowers P s G.uniformisation G.lattice
    (G.hasMarkedThetaPowers P s) (markedStage_uniformisation_cm G) b hM

/-- **Zero-premise base-change transport of all 5 cubical/Rosati/similitude laws from ANY
`MarkedPrincipalCMStage P s K` to ANY base scheme `f : S' ⟶ Spec (𝓞 K)`.** -/
theorem MarkedPrincipalCMStage.baseChange_cubical_rosati_similitude (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    {S' : Scheme.{0}} (f : S' ⟶ Spec (CommRingCat.of (𝓞 K))) :
    letI := G.action
    let A' := (Over.pullback f).obj G.principal.group
    let π : A'.left ⟶ G.principal.group.left := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
    let L' := G.principal.line.pull π
    L'.picClass.CubeLaw ∧
    L'.picClass.ParallelogramLaw ∧
    L'.picClass = traceOneGraphClass (E := P.E s) L'.picClass ∧
    (∀ {T : Over S'} (b : 𝓞 (P.E s)) (x y : T ⟶ A'),
      L'.picClass.pairing (b • x) y = L'.picClass.pairing x (star b • y)) ∧
    (∀ (b : 𝓞 (P.E s)) {M : ℕ}, b * star b = (M : 𝓞 (P.E s)) →
      (L'.pull (b • 𝟙 A').left).picClass = M • L'.picClass) :=
  letI := G.action
  G.principal.baseChange_cubical_rosati_similitude_of_markedThetaPowers P s G.uniformisation
    G.lattice (G.hasMarkedThetaPowers P s) (markedStage_uniformisation_cm G) f

/-- **Zero-premise `2`-torsion unit reading on ANY `MarkedPrincipalCMStage P s K` at every odd prime
`p ≠ 2`.** -/
theorem MarkedPrincipalCMStage.exists_twoTorsion_unit_ratShift (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp2 : p ≠ 2) :
    ∃ γ : Unit → P.E s, (2 : ℕ) • γ ∈ idealLattice (P.E s) Unit ∧
      ‖ιₚ (ratShift γ (G.chart.sectionFunction G.principal.section) 0)‖ = 1 := by
  have hH := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom)
    (A := G.principal.group)
  obtain ⟨γ, hγ_lat, hγ_unit⟩ := G.chart.exists_unit_ratShift_of_markedUniformisation (p := p)
    G.principal.isSection G.parallelogram hH G.uniformisation rfl
    (G.principal.reduced_ne_zero K.val.toRingHom G.parallelogram p)
  have h2 : (if p = 2 then 3 else 2) = 2 := ite_eq_right_iff.mpr fun h ↦ (hp2 h).elim
  rw [h2, Nat.cast_smul_eq_nsmul] at hγ_lat
  exact ⟨γ, hγ_lat, hγ_unit⟩

/-- **Zero-premise unit rational torsion reading (`h_prim`) on ANY `MarkedPrincipalCMStage P s K`:**
independent of any `ERH.ThetaModel` or coefficient field `TM.K`! -/
theorem MarkedPrincipalCMStage.exists_unit_ratShift (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (G.chart.sectionFunction G.principal.section) 0)‖ = 1 := by
  have hH := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom)
    (A := G.principal.group)
  obtain ⟨γ, -, hγ⟩ := G.chart.exists_unit_ratShift_of_markedUniformisation (p := p)
    G.principal.isSection G.parallelogram hH G.uniformisation rfl
    (G.principal.reduced_ne_zero K.val.toRingHom G.parallelogram p)
  exact ⟨γ, hγ⟩

/-- Transport `MarkedPrincipalCMStage.exists_unit_ratShift` across an equality of complex vacuum
functions `hvac` (requiring ZERO equality between `K` and `TM.K`). -/
theorem MarkedPrincipalCMStage.exists_unit_ratShift_of_eq (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    {F_vac : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ}
    (hvac : G.chart.sectionFunction G.principal.section = F_vac)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ F_vac 0)‖ = 1 :=
  hvac ▸ G.exists_unit_ratShift P s p

/-- **Zero-premise overfield base change of ANY `MarkedPrincipalCMStage P s K` to ANY `T ≥ K`:**
preserves `chart.sectionFunction principal.section` identically and automatically equips the
extended stage with `HasMarkedThetaPowers`. -/
theorem MarkedPrincipalCMStage.exists_overfield_with_same_section_and_powers
    (P : Parameters k) (s : ℕ) {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    letI := G.action
    ∃ W : MarkedPrincipalCMStage P s T,
      (W.toIntegralCMStage P s).IsBaseChangeOf G.principal.group ∧
      G.chart.sectionFunction G.principal.section = W.chart.sectionFunction W.principal.section ∧
      HasMarkedThetaPowers (E := P.E s) W.principal W.uniformisation := by
  let _ := G.action
  obtain ⟨W_int, hbc, hsec, -⟩ := (G.toIntegralCMStage P s).exists_overfield_with_same_section_over hKT
  exact ⟨W_int.toMarkedPrincipalCMStage, hbc, hsec,
    W_int.toMarkedPrincipalCMStage.hasMarkedThetaPowers P s⟩

/-- **Zero-`e` upgrade of `HasMarkedCMPrincipalization.exists_stage`:** returns BOTH
`G : MarkedPrincipalCMStage P s T` AND `HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation`
with ZERO extra isomorphism hypothesis! -/
theorem HasMarkedCMPrincipalization.exists_stage_with_markedThetaPowers
    {K : IntermediateField ℚ ℂ} [NumberField K] {P : Parameters k} {s : ℕ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} [ModuleObj (𝓞 (P.E s)) M.group]
    {u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ)}
    {symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line}
    (hmark : HasMarkedCMPrincipalization (P := P) (n := s) (M := M) u symm) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T →
        ∃ G : MarkedPrincipalCMStage P s T,
          HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation := by
  obtain ⟨F, hNF, hKF, hstage⟩ := hmark.exists_stage
  refine ⟨F, hNF, hKF, fun T _ hFT ↦ ?_⟩
  obtain ⟨G⟩ := hstage T hFT
  exact ⟨G, G.hasMarkedThetaPowers P s⟩

/-- **CM-action-free `HasMarkedThetaPowers` (`C/END-06`) from a signed theta divisor alone:**
even WITHOUT `[ModuleObj (𝓞 (P.E s)) D.group]` or `cm_marked`, any `PrincipalThetaModel K` with
`(par, u, lat, divisor)` has a unique additive isomorphism to `P.cmVariety s` intertwining `u`
and `P.cmVarietyUniformisation s`, and therefore satisfies `HasMarkedThetaPowers (E := P.E s) D u`! -/
theorem PrincipalThetaModel.hasMarkedThetaPowers_of_signedDivisor (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (D : PrincipalThetaModel K)
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor : HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
      (markedExpMap (M := D.model par) u) D.section) :
    HasMarkedThetaPowers (E := P.E s) D u := by
  let Q := P.cmVariety s
  let uQ := P.cmVarietyUniformisation s
  let σ := K.val.toRingHom
  let β := complexBase σ
  let Y := (Over.pullback β).obj D.group
  let π : Y.left ⟶ D.group.left := ((Over.mapPullbackAdj β).counit.app D.group).left
  let L : LineBundle Y.left D.chart := D.line.pull π
  let C := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := σ)
    (M := D.model par) u lat D.isSection divisor
  let base := Variety.isGroupBaseChange_counit (O := ℤ) β (A := D.group)
  have hpt (z : InfinitePlace (P.E s) × Unit → ℂ) :
      C.point z = atGeneric (O := ℂ) u.expMap z ≫ π :=
    complexPointEquiv_left (M := D.model par) base (u.expMap z)
  have hhit {z j} (h : LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens j)) :
      LandsIn (C.point z) (D.line.opens j) :=
    hpt z ▸ landsIn_preimage.mp h
  let F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1 :=
    { value := C.basis
      unit := fun _ _ h ↦ C.nonzero _ _ (hhit h)
      analytic := fun _ _ h ↦ C.analytic _ _ (hhit h)
      changeChart := fun z j k hj hk ↦ by
        rw [pow_one]
        change C.basis z j * D.line.transition j k (.of ℂ) (atGeneric (O := ℂ) u.expMap z ≫ π) =
          C.basis z k
        rw [← hpt z]
        exact C.transition z j k (hhit hj) (hhit hk) }
  let H := fockForm (InfinitePlace (P.E s) × Unit)
  let χ := canonicalMultiplier H (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s)))
  have hshift {l} (hl : l ∈ u.lattice) (z j)
      (hj : LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens j)) :
      F.value (z + l) j = χ l * Complex.exp (H l z + H l l / 2) * F.value z j := by
    obtain ⟨b, hb, rfl⟩ := mem_realLattice.mp (lat ▸ hl)
    simpa only [F, χ, H, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit),
      ahMultiplier] using C.automorphy b hb z j (hhit hj)
  let sC : L.H0 ℂ :=
    pullSections (X := D.group) (X' := Y) (σ.comp (algebraMap (𝓞 K) K))
      Limits.pullback.condition rfl (D.basis ())
  have hsC_ne : sC ≠ 0 := by
    have onto : Function.Surjective C.expMap :=
      (complexPointEquiv (M := D.model par) base).surjective.comp u.surjective
    obtain ⟨z, j, -, hne⟩ := D.exists_nonzero_complex_reading C.expMap onto
    intro h0
    apply hne
    have ev := congrArg (fun t : L.H0 ℂ ↦ t.val j (.of ℂ) (u.expMap z).left) h0
    change D.section j (.of ℂ) ((u.expMap z).left ≫ π) = 0 at ev
    exact (complexPointEquiv_left (M := D.model par) base (u.expMap z)) ▸ ev
  have hpar_Y : Pic.ParallelogramLaw (A := Y) L.picClass :=
    parallelogram_baseChange β D.line par
  obtain ⟨T, _, D₂, a₂, hD₂_cls, ⟨htheta₂⟩⟩ :=
    exists_powerSystem_of_frame u
      (lat ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E s) Unit))
      F (fun _ hl ↦ hshift hl) hpar_Y sC hsC_ne one_ne_zero
  have : IsPosRiemann ((1 + 1 : ℕ) • H) := IsPosRiemann.nsmul isPosRiemann_fockForm two_ne_zero
  have hpar_D₂ : Pic.ParallelogramLaw (A := Y) D₂.picClass := by
    rw [hD₂_cls]
    intro Z x y
    simpa only [Pic.atPoint, map_nsmul, smul_add] using
      congrArg ((1 + 1 : ℕ) • ·) (hpar_Y x y)
  obtain ⟨i, ⟨hi_add, hmark⟩, -⟩ := existsUnique_iso_of_thetaSystem u uQ
    (lat.trans (P.lattice_cmVarietyUniformisation s).symm) htheta₂ hpar_D₂
    (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s)
  let _ : IsAddMonHom i.hom := hi_add
  let j : Q ≅ Y := i.symm
  have hj_exp (z : InfinitePlace (P.E s) × Unit → ℂ) : uQ.expMap z ≫ j.hom = u.expMap z := by
    change uQ.expMap z ≫ i.inv = u.expMap z
    rw [← hmark z, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hj_add : ∀ x y : ComplexPoint Q, (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom := by
    intro x y
    obtain ⟨zx, rfl⟩ := uQ.surjective x
    obtain ⟨zy, rfl⟩ := uQ.surjective y
    rw [← map_add, hj_exp, map_add, ← hj_exp, ← hj_exp]
  have hj_inv_hom : j.inv.left ≫ j.hom.left = 𝟙 Y.left := by
    rw [← Over.comp_left, j.inv_hom_id, Over.id_left]
  have hpoint (z : InfinitePlace (P.E s) × Unit → ℂ) :
      atGeneric (O := ℂ) uQ.expMap z ≫ (j.hom.left ≫ π) = C.point z := by
    rw [← Category.assoc]
    have h1 : atGeneric (O := ℂ) uQ.expMap z ≫ j.hom.left = atGeneric (O := ℂ) u.expMap z := by
      simp only [atGeneric_eq, ← Over.comp_left]
      exact congrArg Over.Hom.left (hj_exp z)
    rw [h1, ← hpt z]
  let L_Q : LineBundle Q.left D.chart := L.pull j.hom.left
  have hlands (z : InfinitePlace (P.E s) × Unit → ℂ) (i' : D.chart) :
      LandsIn (atGeneric (O := ℂ) uQ.expMap z) (L_Q.opens i') ↔
        LandsIn (C.point z) (D.line.opens i') := by
    change LandsIn (atGeneric (O := ℂ) uQ.expMap z) (j.hom.left ⁻¹ᵁ (π ⁻¹ᵁ D.line.opens i')) ↔ _
    rw [landsIn_preimage, landsIn_preimage, Category.assoc, hpoint z]
    rfl
  let F₀ : CoverFrame (atGeneric (O := ℂ) uQ.expMap) L_Q :=
    { value := C.basis
      nonzero := fun z i' hi ↦ C.nonzero z i' ((hlands z i').mp hi)
      analytic := fun z i' hi ↦ C.analytic z i' ((hlands z i').mp hi)
      transition := fun z i' k' hi hk ↦ by
        change C.basis z i' *
          D.line.transition i' k' _ ((atGeneric (O := ℂ) uQ.expMap z ≫ j.hom.left) ≫ π) = _
        rw [Category.assoc, hpoint z]
        exact C.transition z i' k' ((hlands z i').mp hi) ((hlands z k').mp hk) }
  have hpar_LQ : L_Q.picClass.ParallelogramLaw := by
    let _ : IsAddMonHom j.hom := inferInstanceAs (IsAddMonHom i.inv)
    intro T' x' y'
    have hev (t : T' ⟶ Q) : L_Q.picClass.atPoint t = L.picClass.atPoint (t ≫ j.hom) := by
      change (L.pull j.hom.left).picClass.pull t.left = L.picClass.pull (t ≫ j.hom).left
      rw [← Pic.pull_picClass L j.hom.left, ← Pic.pull_comp, Over.comp_left]
    simp only [hev, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
    exact hpar_Y (x' ≫ j.hom) (y' ≫ j.hom)
  obtain ⟨w, hw, -⟩ := exists_isomorphism_of_matching_coverFrames uQ
    (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s)
    hpar_LQ (physicalSignedLine P s).parallelogram F₀ (physicalSignedLine P s).frame (by
      intro l hl z i' j' hi _
      obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp (P.lattice_cmVarietyUniformisation s ▸ hl)
      change C.basis (z + realImage γ) i' * (physicalSignedLine P s).frame.value z j' =
        C.basis z i' * (physicalSignedLine P s).frame.value (z + realImage γ) j'
      rw [C.automorphy γ hγ z i' ((hlands z i').mp hi), (physicalSignedLine P s).automorphy γ hγ]
      ring)
  have hLQ_eq : L_Q.picClass = (physicalSignedLine P s).line.picClass :=
    LineBundle.picClass_eq_iff.mpr ⟨w, hw⟩
  have hclass : L.picClass = (physicalSignedLine P s).line.picClass.pull j.inv.left := by
    rw [← hLQ_eq]
    have h1 : L_Q.picClass = L.picClass.pull j.hom.left := (Pic.pull_picClass L j.hom.left).symm
    rw [h1, ← Pic.pull_comp, hj_inv_hom, Pic.pull_id]
  have hpow_ofIso := D.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_add hclass
  have hexp_eq : atGeneric (O := ℂ) (uQ.ofIso j hj_add).expMap =
      atGeneric (O := ℂ) u.expMap := by
    funext z
    simp only [atGeneric_eq, Uniformisation.ofIso, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact congrArg Over.Hom.left (hj_exp z)
  refine ⟨hexp_eq ▸ hpow_ofIso.1, ?_⟩
  obtain ⟨d, J, hfinJ, N, hN_cls, hN_emb, hN_up⟩ := hpow_ofIso.2
  exact ⟨d, J, hfinJ, N, hN_cls, hN_emb, hexp_eq ▸ hN_up⟩

end UnconditionalStagePowers

end ERH.VacuumDescent.CubicalFibreModel

/-! ## Section 10: Global-Unit Rescaling of Unit-Content `ERH.ThetaModel` and `hvac` (`C/END-07`)
Alignment onto Any `MarkedPrincipalCMStage` -/

namespace ERH.ThetaModel

section RescaleField

open MvPowerSeries New.Space New.Variety ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma ratShift_smul_apply {E : Type} [Field E] [CMType E] [WeilData E]
    (γ : Unit → E) (c : ℂ) (f : (InfinitePlace E × Unit → ℂ) → ℂ) (z : InfinitePlace E × Unit → ℂ) :
    ratShift γ (c • f) z = c * ratShift γ f z := by
  simp only [ratShift, RealComplexForm.thetaShift_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma span_range_unit_smul {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c : Rˣ) (f : ι → M) :
    Submodule.span R (Set.range fun i ↦ (c : R) • f i) = Submodule.span R (Set.range f) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ (c : R) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : ((c⁻¹ : Rˣ) : R) • ((c : R) • f i) ∈
        Submodule.span R (Set.range fun j ↦ (c : R) • f j) :=
      Submodule.smul_mem _ ((c⁻¹ : Rˣ) : R) (Submodule.subset_span ⟨i, rfl⟩)
    rw [smul_smul, Units.inv_mul, one_smul] at hmem
    exact hmem

private lemma padic_unit_valRingCp {p : ℕ} [Fact p.Prime] [PadicPlace p] {z : ℂ_[p]}
    (hz : ‖z‖ = 1) : IsUnit (⟨z, le_of_eq hz⟩ : valRingCp p) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hzinv : z⁻¹ ∈ valRingCp p := show ‖z⁻¹‖ ≤ 1 by rw [norm_inv, hz, inv_one]
  refine ⟨⟨⟨z, le_of_eq hz⟩, ⟨z⁻¹, hzinv⟩, ?_, ?_⟩, rfl⟩ <;>
    exact Subtype.ext (by simp [hz0])

private lemma norm_eq_one_of_unit_fractionalIdeal_rescale {F : IntermediateField ℚ ℂ}
    [NumberField F] {p : ℕ} [Fact p.Prime] [PadicPlace p] {c : ℂ_[p]}
    (hle : ∀ x : F, x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) → ‖ιₚ (F.val x)‖ ≤ ‖c‖)
    (heq : ∃ x : F, x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ∧ ‖ιₚ (F.val x)‖ = ‖c‖) :
    ‖c‖ = 1 := by
  apply le_antisymm
  · obtain ⟨x, hx, hxc⟩ := heq
    rw [← hxc]
    rw [FractionalIdeal.mem_one_iff] at hx
    obtain ⟨y, rfl⟩ := hx
    exact New.norm_iota_le_one_of_isIntegral
      ((RingOfIntegers.isIntegral_coe y).map (F.val.restrictScalars ℤ)) p
  · have h1 : (1 : F) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
      rw [FractionalIdeal.mem_one_iff]
      exact ⟨1, map_one _⟩
    simpa only [map_one, norm_one] using hle 1 h1

/-- **Global-unit rescaling + field extension of ANY unit-content (`M.v = 1`) `ERH.ThetaModel P s`:**
given a larger number field `F ≥ M.K` and a global unit `u : F` (`‖ιₚ (F.val u)‖ = 1` at every
prime `p` and every `[PadicPlace p]`), constructs `M' : ERH.ThetaModel P s` over `F` with
`M'.a = F.val u * M.a`, `M'.s_upper = M.s_upper`, `M'.v = 1`, `M'.U.map F.val = M.U.map M.K.val`,
and `(M'.X τ).map F.val = (M.X τ).map M.K.val`. -/
def rescaleField_of_v_eq_one_unit {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) :
    ERH.ThetaModel P s :=
  let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
  have hcomp_C : F.val.toRingHom.comp ι = M.K.val.toRingHom := rfl
  have hcomp_Cp : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (ιₚ.comp F.val.toRingHom).comp ι = ιₚ.comp M.K.val.toRingHom := fun _ _ _ ↦ rfl
  have hU_map : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (M.U.map ι).map (ιₚ.comp F.val.toRingHom) = M.U.map (ιₚ.comp M.K.val.toRingHom) :=
    fun p _ _ ↦ by rw [MvPowerSeries.map_map, hcomp_Cp p]
  have hX_map : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ((M.X τ).map ι).map (ιₚ.comp F.val.toRingHom) = (M.X τ).map (ιₚ.comp M.K.val.toRingHom) :=
    fun p _ _ τ ↦ by rw [MvPowerSeries.map_map, hcomp_Cp p]
  { K := F
    a := F.val u * M.a
    ha_ne := mul_ne_zero hu_ne M.ha_ne
    s_upper := M.s_upper
    hs_upper_ne := M.hs_upper_ne
    v := 1
    hv_ne := one_ne_zero
    U := M.U.map ι
    hU₀ := by
      rw [constantCoeff_map]
      exact (map_ne_zero ι).mpr M.hU₀
    X := fun τ ↦ (M.X τ).map ι
    hX₀ := fun τ ↦ by rw [constantCoeff_map, M.hX₀ τ, map_zero]
    hX_lin := by
      have hmat :
          (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((M.X τ).map ι)) =
          ι.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (M.X τ)) := by
        ext τ τ'
        simp [coeff_map]
      rw [hmat, ← RingHom.map_det]
      exact M.hX_lin.map ι
    frame :=
      ⟨fun {n} _ _ {ε} V _ ↦ by
        obtain ⟨F_K, hF_K⟩ := M.frame.1 V
        refine ⟨C (u ^ Fintype.card n) * F_K.map ι, ?_⟩
        rw [map_mul, MvPowerSeries.map_C, map_pow, MvPowerSeries.map_map, hcomp_C, hF_K,
          mul_pow, ← smul_eq_C_mul, smul_smul]
        rfl,
       fun γ₂ hγ₂ ↦ by
        have hmem : ratShift γ₂ (M.a • (stdSpace (P.E s) Unit).entireTheta
            (stdSpace (P.E s) Unit).vacElem) 0 ∈ F := hKF (M.frame.2.1 γ₂ hγ₂)
        have hsmul : ((F.val u * M.a) • (stdSpace (P.E s) Unit).entireTheta
            (stdSpace (P.E s) Unit).vacElem) =
            F.val u • (M.a • (stdSpace (P.E s) Unit).entireTheta
              (stdSpace (P.E s) Unit).vacElem) := by
          ext z; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hsmul, ratShift_smul_apply]
        exact F.mul_mem u.property hmem,
       fun {n} _ _ {ε} V _ x α ↦ by
        have halg_u : IsAlgebraic ℚ (F.val u) :=
          ((Algebra.IsIntegral.isIntegral (R := ℚ) u).map
            (IsScalarTower.toAlgHom ℚ F ℂ)).isAlgebraic
        have hcoeff : coeff α (((F.val u * M.a) ^ Fintype.card n) •
              V.jetSeriesPi M.s_upper (V.finHeisenbergOp x V.vacElem)) =
            F.val u ^ Fintype.card n *
              coeff α ((M.a ^ Fintype.card n) •
                V.jetSeriesPi M.s_upper (V.finHeisenbergOp x V.vacElem)) := by
          rw [mul_pow, ← smul_smul, coeff_smul]
        rw [hcoeff]
        exact (halg_u.pow (Fintype.card n)).mul (M.frame.2.2 V x α)⟩
    upper := fun {n} _ _ {ε} V _ {p} _ _ {δ M_nat} hM0 hδM hpM hpq hpd hdisc {x} hx ↦ by
      obtain ⟨H, hH⟩ := M.upper V hM0 hδM hpM hpq hpd hdisc hx
      let u_p : valRingCp p := ⟨ιₚ (F.val u), le_of_eq (hu_unit p)⟩
      refine ⟨(u_p ^ Fintype.card n) • H, ?_⟩
      have hLHS :
          (((F.val u * M.a) ^ Fintype.card n • V.jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ)
              (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
          (ιₚ (F.val u) ^ Fintype.card n) •
            ((M.a ^ Fintype.card n • V.jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ)
              (V.finHeisenbergOp x V.vacElem)).map ιₚ) := by
        rw [mul_pow, ← smul_smul, smul_eq_C_mul, map_mul, MvPowerSeries.map_C, map_pow,
          ← smul_eq_C_mul]
      rw [hLHS, hH, hU_map p]
      simp only [hX_map p]
      have hmap : (((u_p ^ Fintype.card n) • H).map (valRingCp p).subtype) =
          (ιₚ (F.val u) ^ Fintype.card n) • (H.map (valRingCp p).subtype) := by
        rw [smul_eq_C_mul, map_mul, MvPowerSeries.map_C, map_pow, ← smul_eq_C_mul]
        rfl
      rw [hmap]
      have hhs : HasSubst (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
          ((M.X y.1).map (ιₚ.comp M.K.val.toRingHom))) :=
        hasSubst_of_constantCoeff_zero fun y ↦ by
          rw [constantCoeff_rename, constantCoeff_map, M.hX₀ y.1, map_zero]
      rw [MvPowerSeries.subst_smul hhs, mul_smul_comm]
    level := fun {p} _ _ {β p₀ p₁} hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop 𝔪 h𝔪 D hD c_v hle heq ↦ by
      have hcv : ‖c_v‖ = 1 := norm_eq_one_of_unit_fractionalIdeal_rescale hle heq
      have hle_K : ∀ x : M.K, x ∈ M.v → ‖ιₚ (M.K.val x)‖ ≤ ‖c_v‖ := by
        intro x hx
        rw [hv, FractionalIdeal.mem_one_iff] at hx
        obtain ⟨y, rfl⟩ := hx
        rw [hcv]
        exact New.norm_iota_le_one_of_isIntegral
          ((RingOfIntegers.isIntegral_coe y).map (M.K.val.restrictScalars ℤ)) p
      have heq_K : ∃ x : M.K, x ∈ M.v ∧ ‖ιₚ (M.K.val x)‖ = ‖c_v‖ := by
        refine ⟨1, ?_, by rw [map_one, map_one, norm_one, hcv]⟩
        rw [hv, FractionalIdeal.mem_one_iff]
        exact ⟨1, map_one _⟩
      have hbase := M.level hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop 𝔪 h𝔪 D hD c_v hle_K heq_K
      obtain ⟨u_unit, hu_eq⟩ := padic_unit_valRingCp (p := p) (hu_unit p)
      have hgen :
          (fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
            JetModuleCriterion.jetTrunc D
              ((((F.val u * M.a) ^ 12 •
                  ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                      𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
          (fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
            ((u_unit ^ 12 : (valRingCp p)ˣ) : valRingCp p) •
              JetModuleCriterion.jetTrunc D
                (((M.a ^ 12 •
                    ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                      (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                        𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) := by
        funext y₀
        have hscal :
            (((F.val u * M.a) ^ 12 •
                ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                  (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
                  (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                    𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ) =
            (ιₚ (F.val u) ^ 12) •
              (((M.a ^ 12 •
                  ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                      𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
          rw [mul_pow, ← smul_smul, smul_eq_C_mul, map_mul, MvPowerSeries.map_C, map_pow,
            ← smul_eq_C_mul]
        rw [hscal, map_smul]
        ext α
        have hu_val : ((((u_unit ^ 12 : (valRingCp p)ˣ) : valRingCp p) : ℂ_[p])) =
            ιₚ (F.val u) ^ 12 := by
          rw [Units.val_pow_eq_pow_val, hu_eq]
          rfl
        change _ = ((((u_unit ^ 12 : (valRingCp p)ˣ) : valRingCp p) : ℂ_[p])) * _
        rw [hu_val]
        rfl
      simp only [hU_map p, hX_map p]
      rw [hgen, span_range_unit_smul (u_unit ^ 12)]
      exact hbase
    split_unit := fun hspl ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := M.split_unit hspl
      have hmat :
          (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((M.X τ).map ι)) =
          ι.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (M.X τ)) := by
        ext τ τ'
        simp [coeff_map]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [constantCoeff_map]; exact h1
      · intro α hα; rw [coeff_map]; exact h2 α hα
      · intro τ α hα; rw [coeff_map]; exact h3 τ α hα
      · rw [hmat, ← RingHom.map_det]
        exact h4
    torsion_readings := fun p _ _ γ ↦ by
      have hsmul : ((F.val u * M.a) • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem) =
          F.val u • (M.a • (stdSpace (P.E s) Unit).entireTheta
            (stdSpace (P.E s) Unit).vacElem) := by
        ext z; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hsmul, ratShift_smul_apply, map_mul, norm_mul, hu_unit p, one_mul]
      exact M.torsion_readings p γ }

@[simp]
lemma rescaleField_of_v_eq_one_unit_K {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) :
    (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit).K = F := rfl

@[simp]
lemma rescaleField_of_v_eq_one_unit_a {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) :
    (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit).a = F.val u * M.a := rfl

@[simp]
lemma rescaleField_of_v_eq_one_unit_s_upper {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) :
    (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit).s_upper = M.s_upper := rfl

@[simp]
lemma rescaleField_of_v_eq_one_unit_v {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) :
    (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit).v = 1 := rfl

@[simp]
lemma rescaleField_of_v_eq_one_unit_map_U {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) :
    (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit).U.map F.val.toRingHom =
      M.U.map M.K.val.toRingHom := by
  change (M.U.map (IntermediateField.inclusion hKF).toRingHom).map F.val.toRingHom = _
  rw [MvPowerSeries.map_map]
  rfl

@[simp]
lemma rescaleField_of_v_eq_one_unit_map_X {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) (τ : P.Φ s) :
    ((M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit).X τ).map F.val.toRingHom =
      (M.X τ).map M.K.val.toRingHom := by
  change ((M.X τ).map (IntermediateField.inclusion hKF).toRingHom).map F.val.toRingHom = _
  rw [MvPowerSeries.map_map]
  rfl

/-- **Exact `hvac` (`C/END-07`) alignment of ANY primitive unit-content `ERH.ThetaModel` onto ANY
`MarkedPrincipalCMStage P s F` (ZERO `M.K ≤ F` assumption, ZERO `HasIntegralVacuum` needed):**
for any `M : ERH.ThetaModel P s` with `M.v = 1` and `h_prim`, and ANY `G : MarkedPrincipalCMStage P s F`
(such as the `TM`-independent `ERH.physicalCMStage P s`), taking `L := L_half ⊔ M.K ≥ F ⊔ M.K`
(where `L_half` is `G`'s half-division field), rescaling `M.a` by the global unit
`a_G / M.a ∈ Lˣ` (`‖ιₚ (a_G / M.a)‖ = 1` at every `(p, ιₚ)`), and base-changing `G` to
`W : MarkedPrincipalCMStage P s L` produces `M' : ERH.ThetaModel P s` with `M'.K = L`, `M'.v = 1`,
`M'.s_upper = M.s_upper` (preserving `sourceProfile`), identical complex `U, X`, AND BOTH
**`G.chart.sectionFunction G.principal.section = M'.F_vac`** and
**`W.chart.sectionFunction W.principal.section = M'.F_vac`**! -/
private lemma exists_unit_ratio_to_stage {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : F ≤ L) (_ : M.K ≤ L)
      (uL : L) (_ : L.val uL ≠ 0)
      (_ : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (L.val uL)‖ = 1),
      G.chart.sectionFunction G.principal.section =
        (L.val uL * M.a) • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem := by
  let _ := G.action
  obtain ⟨a_G, haG_eq⟩ :=
    (stdSpace (P.E s) Unit).isThetaFunction_iff.mp (G.chart.isThetaFunction G.principal.isSection)
  have htor_G : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a_G • (stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1 :=
    fun p _ _ γ ↦ ERH.VacuumDescent.CubicalFibreModel.torsion_readings P s a_G G.principal.isSection
      (G.chart.torsionCharts G.principal.isSection) haG_eq.symm p γ
  have hG_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (a_G • (stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1 := fun p _ _ ↦ by
    obtain ⟨γ, hγ⟩ := G.exists_unit_ratShift P s p
    exact ⟨γ, haG_eq ▸ hγ⟩
  have haG_ne : a_G ≠ 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨ι₃, -⟩ : ∃ ι₃ : ℂ ≃+* PadicAlgCl 3,
        ∀ x : ℚ, ι₃ (algebraMap ℚ ℂ x) = algebraMap ℚ (PadicAlgCl 3) x :=
      exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ)
        (algebraMap ℚ (PadicAlgCl 3)) (RingHom.injective _) (RingHom.injective _)
    let _ : PadicPlace 3 := ⟨complexToCp (p := 3) ι₃⟩
    obtain ⟨γ, hγ⟩ := hG_unit 3
    intro h0
    rw [h0, zero_smul] at hγ
    simp [ratShift] at hγ
  have hratio_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (a_G / M.a)‖ = 1 := by
    intro p _ _
    have hle1 : ‖ιₚ (a_G / M.a)‖ ≤ 1 := by
      obtain ⟨γ, hγ⟩ := h_prim p
      have hG_le := htor_G p γ
      rw [ERH.ThetaModel.F_vac, ratShift_smul_apply, map_mul, norm_mul] at hγ
      rw [ratShift_smul_apply, map_mul, norm_mul] at hG_le
      have hMa_pos : 0 < ‖ιₚ M.a‖ := by
        by_contra h0
        have h0' : ‖ιₚ M.a‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [h0', zero_mul] at hγ
        norm_num at hγ
      rw [map_div₀, norm_div, div_le_one hMa_pos]
      calc ‖ιₚ a_G‖ = ‖ιₚ a_G‖ *
              (‖ιₚ M.a‖ * ‖ιₚ (ratShift γ
                ((stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖) := by
            rw [hγ, mul_one]
        _ = ‖ιₚ M.a‖ *
              (‖ιₚ a_G‖ * ‖ιₚ (ratShift γ
                ((stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖) := by
            ring
        _ ≤ ‖ιₚ M.a‖ * 1 := mul_le_mul_of_nonneg_left hG_le (norm_nonneg _)
        _ = ‖ιₚ M.a‖ := mul_one _
    have hle2 : ‖ιₚ (M.a / a_G)‖ ≤ 1 := by
      obtain ⟨γ, hγ⟩ := hG_unit p
      have hM_le := M.torsion_readings p γ
      rw [ratShift_smul_apply, map_mul, norm_mul] at hγ hM_le
      have haG_pos : 0 < ‖ιₚ a_G‖ := by
        by_contra h0
        have h0' : ‖ιₚ a_G‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [h0', zero_mul] at hγ
        norm_num at hγ
      rw [map_div₀, norm_div, div_le_one haG_pos]
      calc ‖ιₚ M.a‖ = ‖ιₚ M.a‖ *
              (‖ιₚ a_G‖ * ‖ιₚ (ratShift γ
                ((stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖) := by
            rw [hγ, mul_one]
        _ = ‖ιₚ a_G‖ *
              (‖ιₚ M.a‖ * ‖ιₚ (ratShift γ
                ((stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖) := by
            ring
        _ ≤ ‖ιₚ a_G‖ * 1 := mul_le_mul_of_nonneg_left hM_le (norm_nonneg _)
        _ = ‖ιₚ a_G‖ := mul_one _
    have hinv : ‖ιₚ (a_G / M.a)‖ * ‖ιₚ (M.a / a_G)‖ = 1 := by
      rw [← norm_mul, ← map_mul, div_mul_div_cancel₀ M.ha_ne, div_self haG_ne, map_one, norm_one]
    have hge1 : 1 ≤ ‖ιₚ (a_G / M.a)‖ := by
      calc 1 = ‖ιₚ (a_G / M.a)‖ * ‖ιₚ (M.a / a_G)‖ := hinv.symm
        _ ≤ ‖ιₚ (a_G / M.a)‖ * 1 := mul_le_mul_of_nonneg_left hle2 (norm_nonneg _)
        _ = ‖ιₚ (a_G / M.a)‖ := mul_one _
    exact le_antisymm hle1 hge1
  obtain ⟨L_half, _, hFL_half, hhalfL⟩ := (G.toIntegralCMStage P s).exists_field_of_halfReadings
  let L : IntermediateField ℚ ℂ := L_half ⊔ M.K
  have hNFL : NumberField L := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  have hFL : F ≤ L := hFL_half.trans le_sup_left
  have hKL : M.K ≤ L := le_sup_right
  have hmem_ratio : a_G / M.a ∈ L := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨ι₃, -⟩ : ∃ ι₃ : ℂ ≃+* PadicAlgCl 3,
        ∀ x : ℚ, ι₃ (algebraMap ℚ ℂ x) = algebraMap ℚ (PadicAlgCl 3) x :=
      exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ)
        (algebraMap ℚ (PadicAlgCl 3)) (RingHom.injective _) (RingHom.injective _)
    let _ : PadicPlace 3 := ⟨complexToCp (p := 3) ι₃⟩
    obtain ⟨γ₂, hγ₂_two, hγ₂_unit⟩ :=
      G.exists_twoTorsion_unit_ratShift P s 3 (by decide)
    have hG_in_L : ratShift γ₂ (G.chart.sectionFunction G.principal.section) 0 ∈ L :=
      (le_sup_left : L_half ≤ L) (hhalfL γ₂ hγ₂_two)
    have hM_in_L : ratShift γ₂ (M.a • (stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0 ∈ L :=
      hKL (M.frame.2.1 γ₂ hγ₂_two)
    have hθ_ne : ratShift γ₂ ((stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0 ≠ 0 := by
      intro h0
      rw [← haG_eq, ratShift_smul_apply, h0, mul_zero, map_zero, norm_zero] at hγ₂_unit
      norm_num at hγ₂_unit
    have hdiv_eq : a_G / M.a =
        ratShift γ₂ (G.chart.sectionFunction G.principal.section) 0 /
        ratShift γ₂ (M.a • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem) 0 := by
      rw [← haG_eq, ratShift_smul_apply, ratShift_smul_apply, mul_div_mul_right _ _ hθ_ne]
    rw [hdiv_eq]
    exact L.div_mem hG_in_L hM_in_L
  let uL : L := ⟨a_G / M.a, hmem_ratio⟩
  refine ⟨L, hNFL, hFL, hKL, uL, div_ne_zero haG_ne M.ha_ne, hratio_unit, ?_⟩
  change G.chart.sectionFunction G.principal.section =
    (a_G / M.a * M.a) • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem
  rw [div_mul_cancel₀ a_G M.ha_ne]
  exact haG_eq.symm

theorem exists_rescaled_matching_stage_of_v_eq_one_and_prim {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    letI := G.action
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : F ≤ L) (_ : M.K ≤ L)
      (W : MarkedPrincipalCMStage P s L) (M' : ERH.ThetaModel P s),
      (W.toIntegralCMStage P s).IsBaseChangeOf G.principal.group ∧
      M'.K = L ∧
      M'.v = 1 ∧
      M'.s_upper = M.s_upper ∧
      M'.U.map M'.K.val.toRingHom = M.U.map M.K.val.toRingHom ∧
      (∀ τ : P.Φ s, (M'.X τ).map M'.K.val.toRingHom = (M.X τ).map M.K.val.toRingHom) ∧
      G.chart.sectionFunction G.principal.section = M'.F_vac ∧
      W.chart.sectionFunction W.principal.section = M'.F_vac := by
  let _ := G.action
  obtain ⟨L, hNFL, hFL, hKL, uL, huL_ne, hratio_unit, hG_vac⟩ :=
    exists_unit_ratio_to_stage M G h_prim
  obtain ⟨W, hW_bc, hW_sec, -⟩ := G.exists_overfield_with_same_section_and_powers P s hFL
  let M' := M.rescaleField_of_v_eq_one_unit hv L hKL uL huL_ne hratio_unit
  exact ⟨L, hNFL, hFL, hKL, W, M', hW_bc, rfl, rfl, rfl,
    M.rescaleField_of_v_eq_one_unit_map_U hv L hKL uL huL_ne hratio_unit,
    M.rescaleField_of_v_eq_one_unit_map_X hv L hKL uL huL_ne hratio_unit,
    hG_vac, hW_sec.symm.trans hG_vac⟩

end RescaleField

end ERH.ThetaModel

/-! ## Section 11 (`EF-PLAN-002 · M-NORMALIZE`): Explicit Base Change Preserving Section,
Basis, Origin Étale Charts, Scales, `U`/`X`, Split-Unit Conditions, and Lower Modules -/

namespace ERH.VacuumDescent.CubicalFibreModel

section ExplicitStageBaseChange

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Variety
  ERH.VacuumDescent

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Explicit, non-opaque overfield base change of ANY `MarkedPrincipalCMStage P s K` to ANY
larger number field `T ≥ K` (`EF-PLAN-002 · M-NORMALIZE`):**
built directly via `PrincipalThetaModel.ofBaseChange`, so its group scheme is definitionally
`PrincipalThetaModel.groupOver G.principal.group hKT`, its chart index type is definitionally
`G.principal.chart`, and its line bundle is definitionally
`G.principal.line.pull (pullback.fst G.principal.group.hom (specMap (ringOfIntegersIncl hKT)))`. -/
def MarkedPrincipalCMStage.baseChange (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    MarkedPrincipalCMStage P s T where
  principal :=
    PrincipalThetaModel.ofBaseChange G.principal.group G.principal.line hKT
      G.principal.rigidification G.principal.rigidified G.principal.symmetric
      (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
        G.principal.basis hKT).choose
  action :=
    letI := G.action
    inferInstanceAs (ModuleObj (𝓞 (P.E s)) (PrincipalThetaModel.groupOver G.principal.group hKT))
  parallelogram :=
    (exists_marking_of_basisOver (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
      G.principal.isSection G.divisor G.parallelogram G.principal.symmetric hKT
      (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
        G.principal.basis hKT).choose).choose
  uniformisation :=
    (exists_marking_of_basisOver (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
      G.principal.isSection G.divisor G.parallelogram G.principal.symmetric hKT
      (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
        G.principal.basis hKT).choose).choose_spec.choose
  lattice :=
    (exists_marking_of_basisOver (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
      G.principal.isSection G.divisor G.parallelogram G.principal.symmetric hKT
      (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
        G.principal.basis hKT).choose).choose_spec.choose_spec.1
  cm_marked := by
    let _ := G.action
    let B := G.principal.model G.parallelogram
    let _ : ModuleObj (𝓞 (P.E s)) B.group := G.action
    let b := (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
      G.principal.basis hKT).choose
    let hm := exists_marking_of_basisOver (M := B) G.uniformisation G.lattice
      G.principal.isSection G.divisor G.parallelogram G.principal.symmetric hKT b
    let D := PrincipalThetaModel.ofBaseChange G.principal.group G.principal.line hKT
      G.principal.rigidification G.principal.rigidified G.principal.symmetric b
    exact cm_marked_of_projection (M := B) hKT (markedExpMap (M := B) G.uniformisation)
      (markedExpMap (M := D.model hm.choose) hm.choose_spec.choose)
      hm.choose_spec.choose_spec.2.1 G.cm_marked
  divisor :=
    (exists_marking_of_basisOver (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
      G.principal.isSection G.divisor G.parallelogram G.principal.symmetric hKT
      (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
        G.principal.basis hKT).choose).choose_spec.choose_spec.2.2.1

/-- Canonical Cartesian projection `(Over.map f).obj (G.baseChange P s hKT).principal.group ⟶ G.principal.group`. -/
abbrev MarkedPrincipalCMStage.baseChangeProj (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    (Over.map (specMap (ringOfIntegersIncl hKT))).obj (G.baseChange P s hKT).principal.group ⟶
      G.principal.group :=
  (Over.mapPullbackAdj (specMap (ringOfIntegersIncl hKT))).counit.app G.principal.group

@[simp]
lemma MarkedPrincipalCMStage.baseChange_group (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    (G.baseChange P s hKT).principal.group = PrincipalThetaModel.groupOver G.principal.group hKT :=
  rfl

@[simp]
lemma MarkedPrincipalCMStage.baseChange_chart_type (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    (G.baseChange P s hKT).principal.chart = G.principal.chart :=
  rfl

@[simp]
lemma MarkedPrincipalCMStage.baseChange_line (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    (G.baseChange P s hKT).principal.line =
      G.principal.line.pull (G.baseChangeProj P s hKT).left :=
  rfl

/-- Canonical `IsGroupBaseChange` witness for `G.baseChange P s hKT` over `Spec (𝓞 K)`. -/
theorem MarkedPrincipalCMStage.baseChange_isGroupBaseChange (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    letI := G.action
    letI := (G.baseChange P s hKT).action
    IsGroupBaseChange (R := 𝓞 (P.E s))
      (A := G.principal.group) (B := (G.baseChange P s hKT).principal.group)
      (specMap (ringOfIntegersIncl hKT)) (G.baseChangeProj P s hKT) :=
  letI := G.action
  Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (specMap (ringOfIntegersIncl hKT)) (A := G.principal.group)

/-- `G.baseChange P s hKT` is a base change of `G.principal.group` in the `IntegralCMStage` sense. -/
theorem MarkedPrincipalCMStage.baseChange_isBaseChangeOf (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    letI := G.action
    ((G.baseChange P s hKT).toIntegralCMStage P s).IsBaseChangeOf G.principal.group :=
  letI := G.action
  ⟨hKT, _, G.baseChange_isGroupBaseChange P s hKT⟩

/-- Complex-point projection: `(G.baseChange P s hKT).chart.point z` projects along the Cartesian
pullback morphism `(G.baseChangeProj P s hKT).left` identically to `G.chart.point z`. -/
theorem MarkedPrincipalCMStage.baseChange_point_comp_fst (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T)
    (z : InfinitePlace (P.E s) × Unit → ℂ) :
    (G.baseChange P s hKT).chart.point z ≫ (G.baseChangeProj P s hKT).left =
      G.chart.point z :=
  (exists_marking_of_basisOver (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
    G.principal.isSection G.divisor G.parallelogram G.principal.symmetric hKT
    (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
      G.principal.basis hKT).choose).choose_spec.choose_spec.2.1 z

/-- **Exact `SignedCharts.basis` preservation under overfield base change (`erh-31` Record 122 3b):**
for every `z` and every chart index `i : G.principal.chart` covering `G.chart.point z`, the
rigidified signed basis on `G.baseChange P s hKT` is IDENTICALLY EQUAL to `G.chart.basis z i`! -/
theorem MarkedPrincipalCMStage.baseChange_basis_eq (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T)
    (z : InfinitePlace (P.E s) × Unit → ℂ) (i : G.principal.chart)
    (hi : LandsIn (G.chart.point z) (G.principal.line.opens i)) :
    (G.baseChange P s hKT).chart.basis z i = G.chart.basis z i := by
  let W := G.baseChange P s hKT
  let π : W.principal.group.left ⟶ G.principal.group.left := (G.baseChangeProj P s hKT).left
  have mark : ∀ w, W.chart.point w ≫ π = G.chart.point w := G.baseChange_point_comp_fst P s hKT
  have comp : complexBase T.val.toRingHom ≫ specMap (ringOfIntegersIncl hKT) =
      complexBase K.val.toRingHom := by
    rw [complexBase, specMap, specMap, ← Spec.map_comp]; rfl
  have hit : ∀ {w l}, LandsIn (W.chart.point w) (W.principal.line.opens l) ↔
      LandsIn (G.chart.point w) (G.principal.line.opens l) := fun {w l} ↦ by
    change LandsIn (W.chart.point w) (π ⁻¹ᵁ G.principal.line.opens l) ↔ _
    exact landsIn_preimage.trans
      (congrArg (fun x ↦ LandsIn x (G.principal.line.opens l)) (mark w)).to_iff
  have zero_point : ∀ {F : Type} [Field F] {σ : F →+* ℂ}
      {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 F)))} (V : SignedCharts σ M (P.E s)),
      V.point 0 = complexBase σ ≫ M.origin := fun {F} _ {σ} {M} V ↦ by
    let q : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
    change (V.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
    rw [map_zero, AddMonObj.comp_zero]
  let chart' : SignedCharts T.val.toRingHom (W.principal.model W.parallelogram) (P.E s) :=
    { W.chart with
      basis := G.chart.basis
      nonzero := fun w l hl ↦ G.chart.nonzero w l (hit.mp hl)
      analytic := fun w l hl ↦ G.chart.analytic w l (hit.mp hl)
      automorphy := fun l hl w a ha ↦ G.chart.automorphy l hl w a (hit.mp ha)
      transition := fun w a l ha hl ↦ by
        change G.chart.basis w a * G.principal.line.transition a l _ (W.chart.point w ≫ π) = _
        rw [mark w]
        exact G.chart.transition w a l (hit.mp ha) (hit.mp hl)
      rigidified := fun l hl ↦ by
        change G.chart.basis 0 l *
          G.principal.rigidification l _ (complexBase T.val.toRingHom ≫ specMap (ringOfIntegersIncl hKT)) = 1
        rw [comp]
        apply G.chart.rigidified
        apply landsIn_preimage.mpr
        rw [← zero_point G.chart]
        apply hit.mp
        rw [zero_point W.chart]
        exact landsIn_preimage.mp hl }
  exact W.chart.basis_eq_of_expMap_eq chart' rfl z i (hit.mpr hi)

/-- **Exact normalized-basis ratio preservation (`U`-reading transport under base change):**
for every `z` and `i` covering both `G.chart.point z` and `G.chart.point 0`, the ratio
`basis z i / basis 0 i` is IDENTICAL on `G.baseChange P s hKT` and `G`. -/
theorem MarkedPrincipalCMStage.baseChange_basis_div_eq (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T)
    (z : InfinitePlace (P.E s) × Unit → ℂ) (i : G.principal.chart)
    (hz : LandsIn (G.chart.point z) (G.principal.line.opens i))
    (h0 : LandsIn (G.chart.point 0) (G.principal.line.opens i)) :
    (G.baseChange P s hKT).chart.basis z i / (G.baseChange P s hKT).chart.basis 0 i =
      G.chart.basis z i / G.chart.basis 0 i := by
  rw [G.baseChange_basis_eq P s hKT z i hz, G.baseChange_basis_eq P s hKT 0 i h0]

/-- **Exact vacuum section-function preservation under `G.baseChange P s hKT`.** -/
theorem MarkedPrincipalCMStage.baseChange_sectionFunction_eq (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    G.chart.sectionFunction G.principal.section =
      (G.baseChange P s hKT).chart.sectionFunction (G.baseChange P s hKT).principal.section := by
  let W := G.baseChange P s hKT
  let π : W.principal.group.left ⟶ G.principal.group.left := (G.baseChangeProj P s hKT).left
  have mark : ∀ z, W.chart.point z ≫ π = G.chart.point z := G.baseChange_point_comp_fst P s hKT
  have hval : ∀ (i : G.principal.chart) (B : CommRingCat) (x : Spec B ⟶ W.principal.group.left),
      W.principal.section i B x = G.principal.section i B (x ≫ π) :=
    (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
      G.principal.basis hKT).choose_spec
  funext z
  obtain ⟨i, hi⟩ := G.principal.line.exists_landsIn (G.chart.point z)
  have hiW : LandsIn (W.chart.point z) (W.principal.line.opens i) := by
    change LandsIn (W.chart.point z) (π ⁻¹ᵁ G.principal.line.opens i)
    exact landsIn_preimage.mpr (mark z ▸ hi)
  rw [G.chart.sectionFunction_eq G.principal.isSection hi,
    W.chart.sectionFunction_eq W.principal.isSection hiW,
    G.baseChange_basis_eq P s hKT z i hi,
    hval i (CommRingCat.of ℂ) (W.chart.point z)]
  exact congrArg (fun x ↦ G.chart.basis z i * G.principal.section i (CommRingCat.of ℂ) x)
    (mark z).symm

/-- **Unconditional `HasMarkedThetaPowers` on `G.baseChange P s hKT`.** -/
theorem MarkedPrincipalCMStage.baseChange_powers (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    HasMarkedThetaPowers (E := P.E s)
      (G.baseChange P s hKT).principal (G.baseChange P s hKT).uniformisation :=
  (G.baseChange P s hKT).hasMarkedThetaPowers P s

/-- Compatibility of the integral zero section with the base-change projection `baseChangeProj`. -/
theorem MarkedPrincipalCMStage.baseChange_zero_comp_fst (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 T)))) ⟶ (G.baseChange P s hKT).principal.group).left ≫
      (G.baseChangeProj P s hKT).left =
      specMap (ringOfIntegersIncl hKT) ≫
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left := by
  let _ := G.action
  let _ := (G.baseChange P s hKT).action
  let h := G.baseChange_isGroupBaseChange P s hKT
  have hz := h.push_zero (u := 𝟙 (Spec (CommRingCat.of (𝓞 T))))
    (w := specMap (ringOfIntegersIncl hKT)) (Category.id_comp _)
  exact (congrArg Over.Hom.left hz).trans rfl

/-- `G.baseChange P s hKT` satisfies `erh-19`/`carbon-27`'s `IntegralCMStage.IsSignedPullback`
with identity chart equivalence `Equiv.refl _` and canonical projection `G.baseChangeProj P s hKT`. -/
theorem MarkedPrincipalCMStage.baseChange_isSignedPullback (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    (G.toIntegralCMStage P s).IsSignedPullback hKT ((G.baseChange P s hKT).toIntegralCMStage P s) := by
  let _ := G.action
  let _ := (G.baseChange P s hKT).action
  refine ⟨G.baseChangeProj P s hKT, G.baseChange_isGroupBaseChange P s hKT, ?_,
    G.baseChange_point_comp_fst P s hKT, Equiv.refl _, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, ?_⟩
  · exact (Pic.pull_picClass G.principal.line (G.baseChangeProj P s hKT).left).symm
  · exact (PrincipalThetaModel.exists_pulled_basis G.principal.group G.principal.line
      G.principal.basis hKT).choose_spec

/-- Pullback of any affine open `V` on `G.principal.group` to `G.baseChange P s hKT` stays affine. -/
theorem MarkedPrincipalCMStage.baseChange_pullOpen_isAffineOpen (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T)
    {V : G.principal.group.left.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen ((G.baseChangeProj P s hKT).left ⁻¹ᵁ V) := by
  have h_aff_f : IsAffineHom (specMap (ringOfIntegersIncl hKT)) := inferInstance
  have hpb : IsPullback (G.baseChangeProj P s hKT).left
      (G.baseChange P s hKT).principal.group.hom
      G.principal.group.hom (specMap (ringOfIntegersIncl hKT)) :=
    IsPullback.of_hasPullback _ _
  have : IsAffineHom (G.baseChangeProj P s hKT).left :=
    MorphismProperty.of_isPullback hpb.flip h_aff_f
  exact hV.preimage _

/-- Pullback of an open `V ≤ G.principal.line.opens i₀` stays inside
`(G.baseChange P s hKT).principal.line.opens i₀`. -/
theorem MarkedPrincipalCMStage.baseChange_pullOpen_le_opens (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T)
    {i₀ : G.principal.chart} {V : G.principal.group.left.Opens}
    (hV_le : V ≤ G.principal.line.opens i₀) :
    (G.baseChangeProj P s hKT).left ⁻¹ᵁ V ≤
      (G.baseChange P s hKT).principal.line.opens i₀ :=
  fun _ hx ↦ hV_le hx

/-- Pullback of an origin-covering open `V` covers the integral zero section of `G.baseChange P s hKT`. -/
theorem MarkedPrincipalCMStage.baseChange_pullOpen_zero_landsIn (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T)
    {V : G.principal.group.left.Opens}
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left V) :
    LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 T)))) ⟶ (G.baseChange P s hKT).principal.group).left
      ((G.baseChangeProj P s hKT).left ⁻¹ᵁ V) := by
  refine landsIn_preimage.mpr ?_
  rw [G.baseChange_zero_comp_fst P s hKT]
  exact h0_V.comp _

/-- **Étale chart pullback under `G.baseChange P s hKT`:** any étale chart `(V, z)` on
`G.principal.group` pulls back to an étale chart `(p.left ⁻¹ᵁ V, pullChart p z)` on
`(G.baseChange P s hKT).principal.group`. -/
theorem MarkedPrincipalCMStage.baseChange_pullChart_isEtaleChart (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T)
    {ι : Type} {V : G.principal.group.left.Opens} {z : ι → Γ(G.principal.group.left, V)}
    (hz : IsEtaleChart G.principal.group.hom V z) :
    IsEtaleChart (G.baseChange P s hKT).principal.group.hom
      ((G.baseChangeProj P s hKT).left ⁻¹ᵁ V)
      (pullChart (G.baseChangeProj P s hKT) z) := by
  let _ := G.action
  let _ := (G.baseChange P s hKT).action
  exact hz.baseChange (G.baseChange_isGroupBaseChange P s hKT)

/-- **Exact complex coordinate evaluation preservation under `G.baseChange P s hKT`:**
evaluating the pulled-back étale chart coordinates at `(G.baseChange P s hKT).chart.point w`
agrees IDENTICALLY with evaluating `z j` at `G.chart.point w` (preserving all `X`-readings and
all 1st-order tangent derivatives verbatim!). -/
theorem MarkedPrincipalCMStage.baseChange_pullChart_ofSection_eq (P : Parameters k) (s : ℕ)
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T)
    {ι : Type} {V : G.principal.group.left.Opens} (z : ι → Γ(G.principal.group.left, V))
    (j : ι) (w : InfinitePlace (P.E s) × Unit → ℂ) :
    PointFn.ofSection (pullChart (G.baseChangeProj P s hKT) z j)
        (CommRingCat.of ℂ) ((G.baseChange P s hKT).chart.point w) =
      PointFn.ofSection (z j) (CommRingCat.of ℂ) (G.chart.point w) :=
  (New.ofSection_pull (p := G.baseChangeProj P s hKT) (z j) (CommRingCat.of ℂ)
    ((G.baseChange P s hKT).chart.point w)).trans
    (congrArg (PointFn.ofSection (z j) (CommRingCat.of ℂ))
      (G.baseChange_point_comp_fst P s hKT w))

end ExplicitStageBaseChange

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.ThetaModel

section NormalizationPreservation

open CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries NumberField New New.Space
  New.Variety ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

@[simp]
lemma rescaleField_of_v_eq_one_unit_F_vac {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) :
    (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit).F_vac = F.val u • M.F_vac := by
  funext z
  change (F.val u * M.a) * _ = F.val u * (M.a * _)
  ring

@[simp]
lemma rescaleField_of_v_eq_one_unit_sourceProfile {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1) :
    (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit).s_upper = M.s_upper :=
  rfl

/-- Exact preservation of the 4 `SplitUnitAt` conditions (`U` unit constant term, degree `< p`
integrality of `U` and `X`, unit Jacobian determinant) under `rescaleField_of_v_eq_one_unit`. -/
theorem rescaleField_of_v_eq_one_unit_split_cond {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (F.val u)‖ = 1)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M' := M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit
    (‖ιₚ (F.val (constantCoeff M'.U))‖ = 1 ∧
      (∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (F.val (coeff α M'.U))‖ ≤ 1) ∧
      (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p → ‖ιₚ (F.val (coeff α (M'.X τ)))‖ ≤ 1) ∧
      ‖ιₚ (F.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (M'.X τ)).det)‖ = 1) ↔
    (‖ιₚ (M.K.val (constantCoeff M.U))‖ = 1 ∧
      (∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (M.K.val (coeff α M.U))‖ ≤ 1) ∧
      (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p → ‖ιₚ (M.K.val (coeff α (M.X τ)))‖ ≤ 1) ∧
      ‖ιₚ (M.K.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (M.X τ)).det)‖ = 1) := by
  let ι : M.K →+* F := (IntermediateField.inclusion hKF).toRingHom
  have hcomp : ∀ x : M.K, F.val (ι x) = M.K.val x := fun _ ↦ rfl
  have hU0 : F.val (constantCoeff (M.U.map ι)) = M.K.val (constantCoeff M.U) := by
    rw [constantCoeff_map, hcomp]
  have hUα (α : P.Φ s →₀ ℕ) : F.val (coeff α (M.U.map ι)) = M.K.val (coeff α M.U) := by
    rw [coeff_map, hcomp]
  have hXα (τ : P.Φ s) (α : P.Φ s →₀ ℕ) : F.val (coeff α ((M.X τ).map ι)) = M.K.val (coeff α (M.X τ)) := by
    rw [coeff_map, hcomp]
  have hdet :
      F.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((M.X τ).map ι)).det =
      M.K.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (M.X τ)).det := by
    have hmat :
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((M.X τ).map ι)) =
        ι.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (M.X τ)) := by
      ext τ τ'; simp [coeff_map]
    rw [hmat, ← RingHom.map_det, hcomp]
  dsimp only
  change (‖ιₚ (F.val (constantCoeff (M.U.map ι)))‖ = 1 ∧
      (∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (F.val (coeff α (M.U.map ι)))‖ ≤ 1) ∧
      (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p → ‖ιₚ (F.val (coeff α ((M.X τ).map ι)))‖ ≤ 1) ∧
      ‖ιₚ (F.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((M.X τ).map ι)).det)‖ = 1) ↔ _
  simp only [hU0, hUα, hXα, hdet]

/-- Exact preservation of `valRingCp p`-submodule spans (covering one-copy level Fourier modules
and off-level lower-module spans) under global-unit rescaling `a ↦ F.val u * a` (`‖ιₚ (F.val u)‖ = 1`). -/
theorem rescaleField_of_v_eq_one_unit_lowerModule_span_eq
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {u : F} (hu_unit : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q], ‖ιₚ (F.val u)‖ = 1)
    {M_mod ι_idx : Type*} [AddCommGroup M_mod] [Module ℂ_[p] M_mod]
    [Module (valRingCp p) M_mod] [IsScalarTower (valRingCp p) ℂ_[p] M_mod]
    (m : ℕ) (a : ℂ) (f : ι_idx → M_mod) :
    Submodule.span (valRingCp p) (Set.range fun i ↦ ιₚ ((F.val u * a) ^ m) • f i) =
      Submodule.span (valRingCp p) (Set.range fun i ↦ ιₚ (a ^ m) • f i) := by
  have hu_pow : ‖ιₚ (F.val u) ^ m‖ = 1 := by rw [norm_pow, hu_unit p, one_pow]
  obtain ⟨c_u, hc_u⟩ := padic_unit_valRingCp hu_pow
  have hfun : (fun i ↦ ιₚ ((F.val u * a) ^ m) • f i) =
      fun i ↦ (c_u : valRingCp p) • (ιₚ (a ^ m) • f i) := by
    funext i
    rw [mul_pow, map_mul, map_pow, mul_smul]
    have hval : ((c_u : valRingCp p) : ℂ_[p]) = ιₚ (F.val u) ^ m := by
      have := congrArg Subtype.val hc_u; exact this
    rw [← hval]
    exact algebraMap_smul (R := valRingCp p) ℂ_[p] (c_u : valRingCp p) (ιₚ (a ^ m) • f i)
  rw [hfun]
  exact span_range_unit_smul c_u (fun i ↦ ιₚ (a ^ m) • f i)

/-- **Complete `M-NORMALIZE` alignment theorem on the EXPLICIT base change `G.baseChange P s hFL`
(`EF-PLAN-002 · M-NORMALIZE`, delivering to `carbon-17` & `carbon-24`):**
for ANY primitive unit-content `M : ERH.ThetaModel P s` and ANY `G : MarkedPrincipalCMStage P s F`,
constructs `L ≥ F ⊔ M.K` and global-unit-rescaled `M' : ERH.ThetaModel P s` over `L` aligned to
the EXPLICIT base-changed stage `W := G.baseChange P s hFL`, preserving simultaneously:
1. exact section equality on BOTH `G` and `W` (`G.chart.sectionFunction G.principal.section = M'.F_vac`
   and `W.chart.sectionFunction W.principal.section = M'.F_vac`),
2. exact scales (`M'.s_upper = M.s_upper`), `M'.v = 1`, and complex `U`/`X` series,
3. exact `SignedCharts.basis` equality on `W` (`W.chart.basis z i = G.chart.basis z i`, Record 122 3b),
4. exact complex-point projection (`W.chart.point z ≫ π = G.chart.point z`) and affine étale
   origin chart pullback (`baseChange_pullChart_*`),
5. exact `SplitUnitAt` conditions and `valRingCp p`-lower-module spans! -/
theorem exists_rescaled_matching_baseChange_of_v_eq_one_and_prim {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1)
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hFL : F ≤ L) (hKL : M.K ≤ L)
      (uL : L) (huL_ne : L.val uL ≠ 0)
      (huL_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (L.val uL)‖ = 1),
      let W := G.baseChange P s hFL
      let M' := M.rescaleField_of_v_eq_one_unit hv L hKL uL huL_ne huL_unit
      G.chart.sectionFunction G.principal.section = M'.F_vac ∧
      W.chart.sectionFunction W.principal.section = M'.F_vac ∧
      M'.s_upper = M.s_upper ∧
      M'.v = 1 ∧
      M'.U.map L.val.toRingHom = M.U.map M.K.val.toRingHom ∧
      (∀ τ : P.Φ s, (M'.X τ).map L.val.toRingHom = (M.X τ).map M.K.val.toRingHom) := by
  obtain ⟨L, hNFL, hFL, hKL, uL, huL_ne, huL_unit, hG_vac⟩ :=
    exists_unit_ratio_to_stage M G h_prim
  exact ⟨L, hNFL, hFL, hKL, uL, huL_ne, huL_unit,
    hG_vac,
    (G.baseChange_sectionFunction_eq P s hFL).symm.trans hG_vac,
    rfl, rfl,
    M.rescaleField_of_v_eq_one_unit_map_U hv L hKL uL huL_ne huL_unit,
    M.rescaleField_of_v_eq_one_unit_map_X hv L hKL uL huL_ne huL_unit⟩

end NormalizationPreservation

end ERH.ThetaModel
