import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiClockBase
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWApproxCoupling
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceShift
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MeasureTVExtension
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadHelpers

/-!
# Multi-Time Forward+Backward Coupling Engine & L¹ End-Piece Shift (§16.5)

Provides:
1. `exists_symm_cubeZ_tail`: monotone continuity tail bound for `(π β ω).symm (b i)`.
2. `bwdEndSeq_walk_eq_segPermE_symm` & `segPermE_quiet_round`: backward discrete torus
   identities eliminating floor off-by-one between `⌊(β - u) * N / β⌋₊` and `N - ⌊u * N / β⌋₊`.
3. `exists_multitime_coupling_engine`: simultaneous coupling of `orbit ω k x`, forward times
   `t ∈ F_t`, and backward end-piece times `u ∈ F_u` to a single discrete torus `disc ω`.
4. `multitime_shift_L1_bound`: continuous-time L¹ end-piece weight comparison
   `∑ j ∈ J_trunc, ∫ ω, |wt j - w_end j ω| ∂μ ≤ C_sh * β ^ (-r * s) * √(h / β)`.
-/

namespace TothJBE

open scoped Matrix Classical
open MeasureTheory Filter Topology

noncomputable section

/-! ## Section 1: Measurability, Backward Inverse Cube Tail, & Integral Helpers -/

lemma measurable_symm_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (β : ℝ) (y x : Fin d → ℤ) :
    MeasurableSet {ω | (π β ω).symm y = x} := by
  have heq : {ω | (π β ω).symm y = x} = (fun ω => π β ω x) ⁻¹' {y} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => by rw [← h, Equiv.apply_symm_apply],
      fun h => by rw [← h, Equiv.symm_apply_apply]⟩
  rw [heq]
  exact hπm β x (MeasurableSet.singleton y)

lemma measurable_right_eval {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (β t : ℝ) (y : Fin d → ℤ) :
    Measurable (fun ω => π (β - t) ω ((π β ω).symm y)) := by
  refine measurable_to_countable' fun z => ?_
  have heq : (fun ω => π (β - t) ω ((π β ω).symm y)) ⁻¹' {z} =
      ⋃ x : Fin d → ℤ, {ω | (π β ω).symm y = x} ∩ ((fun ω => π (β - t) ω x) ⁻¹' {z}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq]
    constructor
    · intro h; exact ⟨(π β ω).symm y, rfl, h⟩
    · rintro ⟨x, rfl, h⟩; exact h
  rw [heq]
  exact MeasurableSet.iUnion fun x =>
    (measurable_symm_eq π hπm β y x).inter (hπm (β - t) x (MeasurableSet.singleton z))

/-- Monotone continuity tail bound placing all backward endpoints `(π β ω).symm (b i)` inside
a finite cube `cubeZ 0 R_back` outside an event of probability `≤ ε`. -/
theorem exists_symm_cubeZ_tail {d r : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (β : ℝ) (b : Fin r → Fin d → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R_back : ℕ,
      MeasurableSet {ω | ∃ i : Fin r, (π β ω).symm (b i) ∉ cubeZ (0 : Fin d → ℤ) R_back} ∧
      (μ {ω | ∃ i : Fin r, (π β ω).symm (b i) ∉ cubeZ (0 : Fin d → ℤ) R_back}).toReal ≤ ε := by
  let G : ℕ → Set Ω := fun R =>
    {ω | ∀ i : Fin r, (π β ω).symm (b i) ∈ cubeZ (0 : Fin d → ℤ) R}
  have hGm : ∀ R : ℕ, MeasurableSet (G R) := fun R => by
    have heq : G R = ⋂ i : Fin r, ⋃ x ∈ cubeZ (0 : Fin d → ℤ) R, {ω | (π β ω).symm (b i) = x} := by
      ext ω; simp [G]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      Finset.measurableSet_biUnion _ fun x _ => measurable_symm_eq π hπm β (b i) x
  have hGmono : Monotone G := by
    intro R₁ R₂ h12 ω hω i
    have hmem := mem_cubeZ_zero_iff.mp (hω i)
    rw [mem_cubeZ_zero_iff]
    intro k; have ⟨hlo, hhi⟩ := hmem k; omega
  have hGuniv : (⋃ R : ℕ, G R) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let R : ℕ := Finset.univ.sup fun i : Fin r =>
      Finset.univ.sup fun k : Fin d => ((π β ω).symm (b i) k).natAbs
    refine ⟨R, fun i => ?_⟩
    rw [mem_cubeZ_zero_iff]; intro k
    have hle : ((π β ω).symm (b i) k).natAbs ≤ R := by
      have h1 : ((π β ω).symm (b i) k).natAbs ≤
          Finset.univ.sup (fun k' : Fin d => ((π β ω).symm (b i) k').natAbs) :=
        Finset.le_sup (f := fun k' : Fin d => ((π β ω).symm (b i) k').natAbs) (Finset.mem_univ k)
      have h2 : (Finset.univ.sup fun k' : Fin d => ((π β ω).symm (b i) k').natAbs) ≤ R :=
        Finset.le_sup (f := fun i' : Fin r =>
          Finset.univ.sup fun k' : Fin d => ((π β ω).symm (b i') k').natAbs) (Finset.mem_univ i)
      exact h1.trans h2
    omega
  have htend_e : Tendsto (fun R => μ (G R)) atTop (𝓝 1) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hGmono
    rwa [hGuniv, measure_univ] at h1
  have htend_r : Tendsto (fun R => (μ (G R)).toReal) atTop (𝓝 1) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_e
    simpa [Function.comp_def] using h1
  rw [Metric.tendsto_atTop] at htend_r
  obtain ⟨R_back, hR_back⟩ := htend_r ε hε
  have hdist := hR_back R_back le_rfl
  rw [Real.dist_eq] at hdist
  have hcompl_eq : (G R_back)ᶜ =
      {ω | ∃ i : Fin r, (π β ω).symm (b i) ∉ cubeZ (0 : Fin d → ℤ) R_back} := by
    ext ω; simp [G]
  refine ⟨R_back, hcompl_eq ▸ (hGm R_back).compl, ?_⟩
  rw [← hcompl_eq, measure_compl (hGm R_back) (measure_ne_top μ _), measure_univ]
  rw [ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)
    ENNReal.one_ne_top, ENNReal.toReal_one]
  have habs := abs_lt.mp hdist
  linarith

lemma integral_comp_disc {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (disc : Ω → EdgeCfg d L N hd)
    (hdisc : ∀ ωe : EdgeCfg d L N hd,
      (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧ MeasurableSet {ω | disc ω = ωe})
    (f : EdgeCfg d L N hd → ℝ) :
    ∫ ω, f (disc ω) ∂μ = ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * f ωe := by
  have huniv : (⋃ ωe ∈ (Finset.univ : Finset (EdgeCfg d L N hd)), {ω | disc ω = ωe}) = Set.univ := by
    ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (EdgeCfg d L N hd)))
      (fun ωe => {ω | disc ω = ωe}) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb; exact hab ((show disc ω = a from ha).symm.trans hb)
  have hint_on : ∀ ωe ∈ (Finset.univ : Finset (EdgeCfg d L N hd)),
      IntegrableOn (fun ω => f (disc ω)) {ω | disc ω = ωe} μ := by
    intro ωe _
    have hcongr : Set.EqOn (fun ω => f (disc ω)) (fun _ => f ωe) {ω | disc ω = ωe} :=
      fun ω hω => congrArg f hω
    exact (integrableOn_const (C := f ωe) (hs := measure_ne_top μ _)).congr_fun hcongr.symm (hdisc ωe).2
  rw [← setIntegral_univ, ← huniv,
    integral_biUnion_finset Finset.univ (fun ωe _ => (hdisc ωe).2) hdisj hint_on]
  apply Finset.sum_congr rfl; intro ωe _
  have hcongr : Set.EqOn (fun ω => f (disc ω)) (fun _ => f ωe) {ω | disc ω = ωe} :=
    fun ω hω => congrArg f hω
  rw [setIntegral_congr_fun (hdisc ωe).2 hcongr, setIntegral_const, smul_eq_mul,
    Measure.real, (hdisc ωe).1]

lemma integral_le_of_not_bad {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g₁ g₂ : Ω → ℝ} {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hg₁m : Measurable g₁) (hg₂m : Measurable g₂)
    (hg₁b : ∀ ω, |g₁ ω| ≤ M) (hg₂b : ∀ ω, |g₂ ω| ≤ M)
    (Bad : Set Ω) (hgood : ∀ ω, ω ∉ Bad → g₁ ω ≤ g₂ ω + η) :
    ∫ ω, g₁ ω ∂μ ≤ ∫ ω, g₂ ω ∂μ + η + 2 * M * (μ Bad).toReal := by
  let S : Set Ω := toMeasurable μ Bad
  have hSm : MeasurableSet S := measurableSet_toMeasurable μ Bad
  have hsub : Bad ⊆ S := subset_toMeasurable μ Bad
  have hμS : μ S = μ Bad := measure_toMeasurable Bad
  have hint1 : Integrable g₁ μ :=
    Integrable.of_bound hg₁m.aestronglyMeasurable M (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hg₁b ω)
  have hint2 : Integrable g₂ μ :=
    Integrable.of_bound hg₂m.aestronglyMeasurable M (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hg₂b ω)
  have hint_ind : Integrable (S.indicator (fun _ => 2 * M)) μ :=
    (integrable_const (2 * M)).indicator hSm
  have hpt : ∀ ω, g₁ ω ≤ g₂ ω + η + S.indicator (fun _ => 2 * M) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have h1 := (abs_le.mp (hg₁b ω)).2
      have h2 := (abs_le.mp (hg₂b ω)).1
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact hgood ω (fun h => hω (hsub h))
  have hmono := integral_mono hint1 ((hint2.add (integrable_const η)).add hint_ind) hpt
  rw [integral_add' (hint2.add (integrable_const η)) hint_ind,
    integral_add' hint2 (integrable_const η),
    integral_const, integral_indicator_const _ hSm,
    smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
    measure_univ, ENNReal.toReal_one, one_mul, hμS] at hmono
  linarith

/-! ## Section 2: Backward Torus Identity & Quiet-Round Switch Lemma -/

lemma segPermE_zero_numLayers {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) :
    segPermE hL hd ωe 0 (numLayers d N) (by simp) = edgeTorusPerm hL hd ωe := rfl

lemma bwdEndSeq_walk_eq_segPermE_symm {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (ωe : EdgeCfg d L N hd) (x : Tor d L) :
    ∀ (k : ℕ) (hk : k ≤ 2 * d * r_h),
      seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 hrN) x k hk =
        segPermE hL hd ωe 0 (numLayers d N - k) (by omega)
          ((edgeTorusPerm hL hd ωe).symm x) := by
  intro k hk
  induction k with
  | zero =>
    simp only [seqWalk, Nat.sub_zero]
    rw [segPermE_zero_numLayers, Equiv.apply_symm_apply]
  | succ k ih =>
    have hk_le : k ≤ 2 * d * r_h := by omega
    rw [seqWalk, ih hk_le]
    have hS : numLayers d N = 2 * d * N := rfl
    have hk1_le_S : k + 1 ≤ numLayers d N := by rw [hS]; nlinarith
    set m : ℕ := numLayers d N - (k + 1) with hm_def
    have hSk : numLayers d N - k = m + 1 := by omega
    have hstep_val : bwdEndSeq hd hN r_h hr1 hrN ⟨k, by omega⟩ = ⟨m, by omega⟩ := by
      apply Fin.ext
      rw [bwdEndSeq_val hd hN hr1 hrN ⟨k, by omega⟩]
      dsimp only; omega
    rw [hstep_val]
    have hseg : segPermE hL hd ωe 0 (numLayers d N - k) (by omega)
        ((edgeTorusPerm hL hd ωe).symm x) =
        layerPermE hL hd ωe ⟨m, by omega⟩
          (segPermE hL hd ωe 0 m (by omega) ((edgeTorusPerm hL hd ωe).symm x)) := by
      have hcast : segPermE hL hd ωe 0 (numLayers d N - k) (by omega) =
          segPermE hL hd ωe 0 (m + 1) (by omega) := by
        congr 1
      rw [hcast]
      change (layerPermE hL hd ωe ⟨0 + m, by omega⟩ * segPermE hL hd ωe 0 m (by omega)) _ = _
      simp only [Equiv.Perm.mul_apply, zero_add]
    rw [hseg, layerPermE_invol]

/-- Quiet-round bad event: some switch in round `r_q` anchored inside `cubeZ 0 (R_box + 1)` fires. -/
def BadRoundSw {d L N : ℕ} [NeZero L] {hd : 0 < d} (R_box r_q : ℕ)
    (ωe : EdgeCfg d L N hd) : Prop :=
  ∃ e : EdgeSw d L N hd,
    roundOf e.1.1 = r_q ∧
    e.1.2 ∈ (cubeZ (0 : Fin d → ℤ) (R_box + 1)).image (redT (L := L)) ∧
    ωe e = true

lemma edgeProb_single_sw_true {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β : ℝ} (e₀ : EdgeSw d L N hd) :
    edgeProb (L := L) β (fun ωe => ωe e₀ = true) = pEdge β N := by
  unfold edgeProb
  let rest := Finset.univ.erase e₀
  let eSplit : EdgeCfg d L N hd ≃ Bool × (↥rest → Bool) :=
    { toFun := fun ωe => (ωe e₀, fun e => ωe e.1)
      invFun := fun p e => if h : e = e₀ then p.1 else p.2 ⟨e, Finset.mem_erase.mpr ⟨h, Finset.mem_univ e⟩⟩
      left_inv := fun ωe => by funext e; by_cases h : e = e₀ <;> simp [h]
      right_inv := fun ⟨b, f⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨e, he⟩
          have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
          simp [hne] }
  rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have he₀ (b : Bool) (f : ↥rest → Bool) : eSplit.symm (b, f) e₀ = b :=
    congrArg Prod.fst (eSplit.apply_symm_apply (b, f))
  simp only [he₀, Bool.false_eq_true, ite_false, ite_true, Finset.sum_const_zero, add_zero]
  have htrue : ∀ f : ↥rest → Bool, edgeMass β (eSplit.symm (true, f)) =
      pEdge β N * ∏ e : ↥rest, if f e then pEdge β N else 1 - pEdge β N := by
    intro f
    have h0 := he₀ true f
    unfold edgeMass
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀), h0, ite_eq_left rfl]
    congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase e₀)]
    apply Finset.prod_congr rfl; intro e _
    have hne : e.1 ≠ e₀ := (Finset.mem_erase.mp e.2).1
    simp [eSplit, hne]
  simp_rw [htrue, ← Finset.mul_sum]
  have hsum1 : (∑ f : ↥rest → Bool, ∏ e : ↥rest, if f e then pEdge β N else 1 - pEdge β N) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : ↥rest) (b : Bool) => if b then pEdge β N else 1 - pEdge β N)]
    apply Finset.prod_eq_one; intro _ _
    rw [Fintype.sum_bool]; simp <;> ring
  rw [hsum1, mul_one]

lemma edgeProb_BadRoundSw_le {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β : ℝ} (hβ : 0 < β) (hN : 0 < N) (R_box r_q : ℕ) :
    edgeProb (L := L) (N := N) (hd := hd) β (BadRoundSw R_box r_q) ≤
      ((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) * (β / (N : ℝ)) := by
  let S_q : Finset (EdgeSw d L N hd) :=
    Finset.univ.filter fun e =>
      roundOf e.1.1 = r_q ∧
      e.1.2 ∈ (cubeZ (0 : Fin d → ℤ) (R_box + 1)).image (redT (L := L))
  have hle_sum : edgeProb (L := L) (N := N) (hd := hd) β (BadRoundSw R_box r_q) ≤
      ∑ e ∈ S_q, edgeProb (L := L) β (fun ωe => ωe e = true) := by
    refine (edgeProb_mono hβ hN ?_).trans
      (edgeProb_biUnion_le hβ hN S_q (fun e ωe => ωe e = true))
    rintro ωe ⟨e, hr, hv, ht⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hv⟩, ht⟩
  simp_rw [edgeProb_single_sw_true] at hle_sum
  rw [Finset.sum_const, nsmul_eq_mul] at hle_sum
  have hcard : S_q.card ≤ (2 * R_box + 3) ^ d * (2 * d) := by
    let T_img : Finset (Tor d L × Fin (2 * d)) :=
      ((cubeZ (0 : Fin d → ℤ) (R_box + 1)).image (redT (L := L))) ×ˢ Finset.univ
    let emb : EdgeSw d L N hd → Tor d L × Fin (2 * d) :=
      fun e => (e.1.2, ⟨e.1.1.val % (2 * d), Nat.mod_lt _ (by positivity)⟩)
    have hmaps : ∀ e ∈ S_q, emb e ∈ T_img := by
      intro e he
      have hv := (Finset.mem_filter.mp he).2.2
      exact Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩
    have hinj : Set.InjOn emb S_q := by
      intro e₁ he₁ e₂ he₂ heq
      have hr₁ : e₁.1.1.val / (2 * d) = r_q := (Finset.mem_filter.mp he₁).2.1
      have hr₂ : e₂.1.1.val / (2 * d) = r_q := (Finset.mem_filter.mp he₂).2.1
      have hv : e₁.1.2 = e₂.1.2 := congrArg Prod.fst heq
      have hmod : e₁.1.1.val % (2 * d) = e₂.1.1.val % (2 * d) :=
        congrArg (fun p => p.2.val) heq
      have hsval : e₁.1.1.val = e₂.1.1.val := by
        have h1 := Nat.div_add_mod e₁.1.1.val (2 * d)
        have h2 := Nat.div_add_mod e₂.1.1.val (2 * d)
        rw [hr₁, hmod] at h1
        rw [hr₂] at h2
        exact h1.symm.trans h2
      exact Subtype.ext (Prod.ext (Fin.ext hsval) hv)
    calc S_q.card ≤ T_img.card := Finset.card_le_card_of_injOn emb hmaps hinj
      _ = ((cubeZ (0 : Fin d → ℤ) (R_box + 1)).image (redT (L := L))).card * (2 * d) := by
          simp [T_img]
      _ ≤ (cubeZ (0 : Fin d → ℤ) (R_box + 1)).card * (2 * d) :=
          Nat.mul_le_mul_right _ Finset.card_image_le
      _ = (2 * R_box + 3) ^ d * (2 * d) := by
          rw [card_cubeZ]; congr 2
  have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
  have hcardR : (S_q.card : ℝ) ≤ ((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) := by
    have : ((S_q.card : ℕ) : ℝ) ≤ (((2 * R_box + 3) ^ d * (2 * d) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  calc edgeProb (L := L) (N := N) (hd := hd) β (BadRoundSw R_box r_q)
      ≤ (S_q.card : ℝ) * pEdge β N := hle_sum
    _ ≤ (((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ))) * (β / (N : ℝ)) :=
        mul_le_mul hcardR hp_le (pEdge_pos hβ hN).le (by positivity)

lemma segPermE_quiet_round {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {R_box r_q : ℕ} (hrq : r_q < N)
    {ωe : EdgeCfg d L N hd} (hquiet : ¬ BadRoundSw R_box r_q ωe)
    {x : Fin d → ℤ} (hx : x ∈ cubeZ (0 : Fin d → ℤ) R_box) (z : Tor d L)
    (hz : segPermE hL hd ωe 0 (2 * d * r_q) (by unfold numLayers; nlinarith) z = redT (L := L) x) :
    segPermE hL hd ωe 0 (2 * d * (r_q + 1)) (by unfold numLayers; nlinarith) z = redT (L := L) x := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ 2 * d),
      segPermE hL hd ωe 0 (2 * d * r_q + k) (by unfold numLayers; nlinarith) z = redT (L := L) x := by
    intro k hk
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have hk_lt : k < 2 * d := by omega
      have hprev := ih (by omega)
      set s : Fin (numLayers d N) := ⟨2 * d * r_q + k, by unfold numLayers; nlinarith⟩
      have hseg_s : segPermE hL hd ωe 0 (2 * d * r_q + (k + 1)) (by unfold numLayers; nlinarith) z =
          layerPermE hL hd ωe s (segPermE hL hd ωe 0 (2 * d * r_q + k) (by unfold numLayers; nlinarith) z) := by
        change (layerPermE hL hd ωe ⟨0 + (2 * d * r_q + k), _⟩ *
          segPermE hL hd ωe 0 (2 * d * r_q + k) _) z = _
        simp only [Equiv.Perm.mul_apply, zero_add, s]
      rw [hseg_s, hprev, layerPermE_apply]
      have hsw_false : ωe (edgeSwOf hL hd s (redT (L := L) x)) = false := by
        by_contra hne
        have htrue : ωe (edgeSwOf hL hd s (redT (L := L) x)) = true := by
          cases hb : ωe (edgeSwOf hL hd s (redT (L := L) x)) <;> simp_all
        apply hquiet
        refine ⟨edgeSwOf hL hd s (redT (L := L) x), ?_, ?_, htrue⟩
        · have hlay : (edgeSwOf hL hd s (redT (L := L) x)).1.1 = s := edgeSwOf_layer hL hd s _
          rw [hlay]; unfold roundOf
          dsimp only [s]
          rw [Nat.mul_add_div (by positivity : 0 < 2 * d), Nat.div_eq_of_lt hk_lt, add_zero]
        · have hmem_cube1 : ∀ y : Fin d → ℤ,
              (∀ j : Fin d, |y j - x j| ≤ 1) →
              redT (L := L) y ∈ (cubeZ (0 : Fin d → ℤ) (R_box + 1)).image (redT (L := L)) := by
            intro y hy
            refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
            rw [mem_cubeZ_zero_iff] at hx ⊢
            intro j; have ⟨hlo, hhi⟩ := hx j; have hdy := abs_le.mp (hy j); omega
          dsimp only [edgeSwOf]
          split_ifs with hanc
          · exact hmem_cube1 x (fun j => by simp)
          · have heq : prevT (redT (L := L) x) (mdir (layerM hd s)) =
                redT (L := L) (prevZ x (mdir (layerM hd s))) := by
              funext j
              by_cases hj : j = mdir (layerM hd s)
              · subst j; simp [prevT, redT, prevZ]
              · simp [prevT, redT, prevZ, hj]
            change prevT (redT (L := L) x) (mdir (layerM hd s)) ∈ (cubeZ (0 : Fin d → ℤ) (R_box + 1)).image (redT (L := L))
            rw [heq]
            exact hmem_cube1 (prevZ x (mdir (layerM hd s))) (fun j => by
              dsimp only [prevZ]; split_ifs <;> simp)
      rw [hsw_false]; rfl
  have hmul : 2 * d * (r_q + 1) = 2 * d * r_q + 2 * d := by ring
  simpa only [hmul] using hstep (2 * d) le_rfl

/-! ## Section 3: Simultaneous Multi-Time Forward + Backward Coupling Engine -/

set_option maxHeartbeats 650000 in
/-- Simultaneous coupling of the continuous-time interchange process `(Ω, μ, bells, π)` to a
single discrete torus configuration `disc ω` across all orbit times `k ≤ K₀`, all forward times
`t ∈ F_t ⊆ [0, β)`, and all backward end-piece times `u ∈ F_u ⊆ (0, β)`. -/
theorem exists_multitime_coupling_engine {d r : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (K₀ R_init : ℕ) (hK₀ : 1 ≤ K₀) (b : Fin r → Fin d → ℤ)
    (F_t F_u : Finset ℝ)
    (hFt : ∀ t ∈ F_t, 0 ≤ t ∧ t < β)
    (hFu : ∀ u ∈ F_u, 0 < u ∧ u < β)
    {ε : ℝ} (hε : 0 < ε) :
    let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
    let right := fun ω (i : Fin r) (u : ℝ) => π (β - u) ω ((π β ω).symm (b i))
    ∃ (R_box : ℕ) (L_coup : ℝ),
      R_init ≤ R_box ∧ max 100 ((2 * (R_box + 3) : ℕ) : ℝ) ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
            let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
            let disc : Ω → EdgeCfg d L N hd := fun ω e =>
              decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
            (∀ ωe : EdgeCfg d L N hd, (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧
              MeasurableSet {ω | disc ω = ωe}) ∧
            ∃ Bad : Set Ω, (μ Bad).toReal ≤ ε ∧
              ∀ ω, ω ∉ Bad →
                (∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init, ∀ k ≤ K₀,
                  orbit ω k x ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
                  redT (L := L) (orbit ω k x) =
                    ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k]) (redT (L := L) x)) ∧
                (∀ x, π 0 ω x = x) ∧
                (∀ t ∈ F_t, ∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init, ∀ k < K₀,
                  let r_t : ℕ := min (N - 1) (Nat.floor (t * (N : ℝ) / β))
                  π t ω (orbit ω k x) ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
                  redT (L := L) (π t ω (orbit ω k x)) =
                    segPermE hL hd (disc ω) 0 (2 * d * r_t)
                      (by unfold numLayers; have : r_t < N := lt_of_le_of_lt (min_le_left _ _) (by omega); rw [zero_add]; exact Nat.mul_le_mul_left _ this.le)
                      (redT (L := L) (orbit ω k x))) ∧
                (∀ u ∈ F_u, ∀ (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N),
                  ∀ hru : Nat.floor (u * (N : ℝ) / β) ≤ r_h,
                  ∀ i : Fin r,
                    right ω i u ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
                    redT (L := L) (right ω i u) =
                      seqWalk hL hd (disc ω) (bwdEndSeq hd hN r_h hr1 hrN) (redT (L := L) (b i))
                        (2 * d * Nat.floor (u * (N : ℝ) / β)) (Nat.mul_le_mul_left _ hru)) := by
  intro orbit right
  -- Step 1: Backward cube tail for `(π β ω).symm (b i)`
  obtain ⟨R_back, _, hBadBack_le⟩ :=
    exists_symm_cubeZ_tail μ π hπm β b (show 0 < ε / 4 by positivity)
  let BadBack : Set Ω := {ω | ∃ i : Fin r, (π β ω).symm (b i) ∉ cubeZ (0 : Fin d → ℤ) R_back}
  let R_init' : ℕ := max R_init R_back
  -- Step 2: Finite set of all times `F_all = {0} ∪ F_t ∪ (F_u.image (β - ·))`
  let F_all : Finset ℝ := insert 0 (F_t ∪ F_u.image (fun u => β - u))
  have h0_mem : (0 : ℝ) ∈ F_all := Finset.mem_insert_self 0 _
  have hFall_bounds : ∀ t ∈ F_all, 0 ≤ t ∧ t ≤ β := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨le_rfl, hβ.le⟩
    · rcases Finset.mem_union.mp ht' with ht1 | ht2
      · have ⟨h1, h2⟩ := hFt t ht1; exact ⟨h1, h2.le⟩
      · rcases Finset.mem_image.mp ht2 with ⟨u, hu, rfl⟩
        have ⟨h1, h2⟩ := hFu u hu; exact ⟨by linarith, by linarith⟩
  let ε_t : ℝ := ε / (2 * ((F_all.card : ℝ) + 1))
  have hεt : 0 < ε_t := by dsimp only [ε_t]; positivity
  -- Invoke `exists_multi_coupling_base` for each `t ∈ F_all`
  have hbase : ∀ t : ↥F_all,
      ∃ (L_t : ℝ) (R_t : ℕ),
        R_init' ≤ R_t ∧ max 100 ((2 * (R_t + 3) : ℕ) : ℝ) ≤ L_t ∧
        ∀ {L : ℕ} [NeZero L] (hL : Even L), L_t ≤ (L : ℝ) →
          ∃ N_t : ℝ, 1 ≤ N_t ∧
            ∀ {N : ℕ} (hN : 0 < N), N_t ≤ (N : ℝ) →
              let r_t : ℕ := min (N - 1) (Nat.floor (t.1 * (N : ℝ) / β))
              let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
              let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
              let disc : Ω → EdgeCfg d L N hd := fun ω e =>
                decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
              (∀ ωe : EdgeCfg d L N hd, (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧
                MeasurableSet {ω | disc ω = ωe}) ∧
              ∃ Bad_t : Set Ω, (μ Bad_t).toReal ≤ ε_t / 2 ∧
                ∀ ω, ω ∉ Bad_t →
                  (∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init', ∀ k ≤ K₀,
                    orbit ω k x ∈ cubeZ (0 : Fin d → ℤ) R_t ∧
                    redT (L := L) (orbit ω k x) =
                      ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k]) (redT (L := L) x)) ∧
                  (t.1 = 0 → ∀ x, π 0 ω x = x) ∧
                  (t.1 < β → (r_t : ℝ) * (β / (N : ℝ)) ≤ t.1 → t.1 ≤ ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)) →
                    ∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init', ∀ k < K₀,
                      π t.1 ω (orbit ω k x) ∈ cubeZ (0 : Fin d → ℤ) R_t ∧
                      redT (L := L) (π t.1 ω (orbit ω k x)) =
                        segPermE hL hd (disc ω) 0 (2 * d * r_t)
                          (by unfold numLayers; have : r_t < N := lt_of_le_of_lt (min_le_left _ _) (by omega); rw [zero_add]; exact Nat.mul_le_mul_left _ this.le)
                          (redT (L := L) (orbit ω k x))) := by
    intro t
    have ⟨ht0, htβ⟩ := hFall_bounds t.1 t.2
    obtain ⟨_, L_t, R_t, _, _, _, hRt_ge, hLt_ge, hL_fn⟩ :=
      exists_multi_coupling_base hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef
        K₀ R_init' ht0 htβ hεt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨L_t, R_t, hRt_ge, hLt_ge, hL_fn⟩
  choose L_t R_t hRt_ge hLt_ge hL_fn using hbase
  let R_box : ℕ := max R_init' (Finset.univ.sup R_t)
  let L_coup : ℝ := max (max 100 ((2 * (R_box + 3) : ℕ) : ℝ))
    (Finset.univ.sup' ⟨⟨0, h0_mem⟩, Finset.mem_univ _⟩ L_t)
  have hR_init_le : R_init ≤ R_box := (le_max_left R_init R_back).trans (le_max_left _ _)
  have hRt_le_box : ∀ t : ↥F_all, R_t t ≤ R_box := fun t =>
    (Finset.le_sup (f := R_t) (Finset.mem_univ t)).trans (le_max_right _ _)
  refine ⟨R_box, L_coup, hR_init_le, le_max_left _ _, ?_⟩
  intro L _ hL hL_ge
  have hL_ge_t : ∀ t : ↥F_all, L_t t ≤ (L : ℝ) := fun t =>
    ((Finset.le_sup' L_t (Finset.mem_univ t)).trans (le_max_right _ _)).trans hL_ge
  have hN_t_ex : ∀ t : ↥F_all, ∃ N_t : ℝ, 1 ≤ N_t ∧
      ∀ {N : ℕ} (hN : 0 < N), N_t ≤ (N : ℝ) →
        let r_t : ℕ := min (N - 1) (Nat.floor (t.1 * (N : ℝ) / β))
        let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
        let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
        let disc : Ω → EdgeCfg d L N hd := fun ω e =>
          decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
        (∀ ωe : EdgeCfg d L N hd, (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧
          MeasurableSet {ω | disc ω = ωe}) ∧
        ∃ Bad_t : Set Ω, (μ Bad_t).toReal ≤ ε_t / 2 ∧
          ∀ ω, ω ∉ Bad_t →
            (∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init', ∀ k ≤ K₀,
              orbit ω k x ∈ cubeZ (0 : Fin d → ℤ) (R_t t) ∧
              redT (L := L) (orbit ω k x) =
                ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k]) (redT (L := L) x)) ∧
            (t.1 = 0 → ∀ x, π 0 ω x = x) ∧
            (t.1 < β → (r_t : ℝ) * (β / (N : ℝ)) ≤ t.1 → t.1 ≤ ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)) →
              ∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init', ∀ k < K₀,
                π t.1 ω (orbit ω k x) ∈ cubeZ (0 : Fin d → ℤ) (R_t t) ∧
                redT (L := L) (π t.1 ω (orbit ω k x)) =
                  segPermE hL hd (disc ω) 0 (2 * d * r_t)
                    (by unfold numLayers; have : r_t < N := lt_of_le_of_lt (min_le_left _ _) (by omega); rw [zero_add]; exact Nat.mul_le_mul_left _ this.le)
                    (redT (L := L) (orbit ω k x))) :=
    fun t => hL_fn t hL (hL_ge_t t)
  choose N_t hNt1 hN_fn using hN_t_ex
  let N_u_min : ℝ := F_u.sum (fun u => β / u)
  let N_quiet : ℝ := 4 * ((F_u.card : ℝ) + 1) * ((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) * β / ε
  let N_coup : ℝ := max (max 1 (max N_u_min N_quiet))
    (Finset.univ.sup' ⟨⟨0, h0_mem⟩, Finset.mem_univ _⟩ N_t)
  refine ⟨N_coup, (le_max_left 1 _).trans (le_max_left _ _), ?_⟩
  intro N hN hN_ge sliceA sliceB disc
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge_t : ∀ t : ↥F_all, N_t t ≤ (N : ℝ) := fun t =>
    ((Finset.le_sup' N_t (Finset.mem_univ t)).trans (le_max_right _ _)).trans hN_ge
  have hdisc_law : ∀ ωe : EdgeCfg d L N hd,
      (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧ MeasurableSet {ω | disc ω = ωe} :=
    (hN_fn ⟨0, h0_mem⟩ hN (hN_ge_t ⟨0, h0_mem⟩)).1
  refine ⟨hdisc_law, ?_⟩
  have hBad_t_ex : ∀ t : ↥F_all, ∃ Bad_t : Set Ω, (μ Bad_t).toReal ≤ ε_t / 2 ∧
      ∀ ω, ω ∉ Bad_t →
        (∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init', ∀ k ≤ K₀,
          orbit ω k x ∈ cubeZ (0 : Fin d → ℤ) (R_t t) ∧
          redT (L := L) (orbit ω k x) =
            ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k]) (redT (L := L) x)) ∧
        (t.1 = 0 → ∀ x, π 0 ω x = x) ∧
        (t.1 < β → ((min (N - 1) (Nat.floor (t.1 * (N : ℝ) / β)) : ℕ) : ℝ) * (β / (N : ℝ)) ≤ t.1 →
          t.1 ≤ ((min (N - 1) (Nat.floor (t.1 * (N : ℝ) / β)) + 1 : ℕ) : ℝ) * (β / (N : ℝ)) →
          ∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init', ∀ k < K₀,
            π t.1 ω (orbit ω k x) ∈ cubeZ (0 : Fin d → ℤ) (R_t t) ∧
            redT (L := L) (π t.1 ω (orbit ω k x)) =
              segPermE hL hd (disc ω) 0 (2 * d * min (N - 1) (Nat.floor (t.1 * (N : ℝ) / β)))
                (by unfold numLayers; have : min (N - 1) (Nat.floor (t.1 * (N : ℝ) / β)) < N :=
                      lt_of_le_of_lt (min_le_left _ _) (by omega); rw [zero_add]; exact Nat.mul_le_mul_left _ this.le)
                (redT (L := L) (orbit ω k x))) :=
    fun t => (hN_fn t hN (hN_ge_t t)).2
  choose Bad_t hBadt_le hBadt_ok using hBad_t_ex
  -- Quiet-round bad sets for each `u ∈ F_u` at round `N - 1 - ⌊u * N / β⌋₊`
  let BadQ : ℝ → Set Ω := fun u =>
    {ω | BadRoundSw R_box (N - 1 - Nat.floor (u * (N : ℝ) / β)) (disc ω)}
  have hBadQ_le : ∀ u ∈ F_u, (μ (BadQ u)).toReal ≤ ε / (4 * ((F_u.card : ℝ) + 1)) := by
    intro u _
    let r_q : ℕ := N - 1 - Nat.floor (u * (N : ℝ) / β)
    have hset_eq : BadQ u = ⋃ ωe ∈ (Finset.univ.filter (BadRoundSw R_box r_q)), {ω | disc ω = ωe} := by
      ext ω; simp [BadQ, r_q]
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ.filter (BadRoundSw R_box r_q) : Finset (EdgeCfg d L N hd)) : Set _)
        (fun ωe => {ω | disc ω = ωe}) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]; intro ω ha hb; exact hab (ha.symm.trans hb)
    have hmeas_eq : (μ (BadQ u)).toReal = edgeProb (L := L) (N := N) (hd := hd) β (BadRoundSw R_box r_q) := by
      rw [hset_eq, measure_biUnion_finset hdisj (fun ωe _ => (hdisc_law ωe).2),
        ENNReal.toReal_sum (fun ωe _ => measure_ne_top μ _)]
      simp_rw [fun ωe => (hdisc_law ωe).1]
      unfold edgeProb
      rw [Finset.sum_filter]
    rw [hmeas_eq]
    refine (edgeProb_BadRoundSw_le (L := L) (hd := hd) hβ hN R_box r_q).trans ?_
    have hNq : N_quiet ≤ (N : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hN_ge)
    have hNq' : 4 * ((F_u.card : ℝ) + 1) * ((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) * β ≤
        (N : ℝ) * ε := by
      have := (div_le_iff₀ hε).mp hNq
      linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((F_u.card : ℝ) + 1))]
    calc _ = (((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) * β * (4 * ((F_u.card : ℝ) + 1))) / (N : ℝ) := by ring
         _ ≤ ε := (div_le_iff₀ hNpos).mpr (by linarith only [hNq'])
  let Bad : Set Ω := BadBack ∪ (⋃ t : ↥F_all, Bad_t t) ∪ (⋃ u ∈ F_u, BadQ u)
  have hBad_prob : (μ Bad).toReal ≤ ε := by
    have h1 : μ Bad ≤ μ BadBack + μ (⋃ t : ↥F_all, Bad_t t) + μ (⋃ u ∈ F_u, BadQ u) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    have h2 : μ (⋃ t : ↥F_all, Bad_t t) ≤ ∑ t : ↥F_all, μ (Bad_t t) :=
      measure_iUnion_fintype_le μ Bad_t
    have h3 : μ (⋃ u ∈ F_u, BadQ u) ≤ ∑ u ∈ F_u, μ (BadQ u) :=
      measure_biUnion_finset_le F_u BadQ
    have hcomb : μ Bad ≤ μ BadBack + (∑ t : ↥F_all, μ (Bad_t t)) + (∑ u ∈ F_u, μ (BadQ u)) :=
      h1.trans (add_le_add (add_le_add le_rfl h2) h3)
    have hnt_t : (∑ t : ↥F_all, μ (Bad_t t)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _
    have hnt_u : (∑ u ∈ F_u, μ (BadQ u)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _
    have hnt_rhs : μ BadBack + (∑ t : ↥F_all, μ (Bad_t t)) + (∑ u ∈ F_u, μ (BadQ u)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, hnt_t⟩, hnt_u⟩
    have hto := ENNReal.toReal_mono hnt_rhs hcomb
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, hnt_t⟩) hnt_u,
      ENNReal.toReal_add (measure_ne_top μ _) hnt_t,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)] at hto
    have hsum_t : (∑ t : ↥F_all, (μ (Bad_t t)).toReal) ≤ ε / 4 := by
      calc (∑ t : ↥F_all, (μ (Bad_t t)).toReal)
          ≤ ∑ _ : ↥F_all, ε_t / 2 := Finset.sum_le_sum fun t _ => hBadt_le t
        _ = (F_all.card : ℝ) * (ε_t / 2) := by simp
        _ ≤ ε / 4 := by
            dsimp only [ε_t]
            have hle : (F_all.card : ℝ) ≤ (F_all.card : ℝ) + 1 := by linarith
            have hdiv : (F_all.card : ℝ) * (ε / (2 * ((F_all.card : ℝ) + 1)) / 2) =
                (ε / 4) * ((F_all.card : ℝ) / ((F_all.card : ℝ) + 1)) := by field_simp <;> ring
            rw [hdiv]
            exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hle)
    have hsum_u : (∑ u ∈ F_u, (μ (BadQ u)).toReal) ≤ ε / 4 := by
      calc (∑ u ∈ F_u, (μ (BadQ u)).toReal)
          ≤ ∑ _ ∈ F_u, ε / (4 * ((F_u.card : ℝ) + 1)) := Finset.sum_le_sum hBadQ_le
        _ = (F_u.card : ℝ) * (ε / (4 * ((F_u.card : ℝ) + 1))) := by simp
        _ ≤ ε / 4 := by
            have hle : (F_u.card : ℝ) ≤ (F_u.card : ℝ) + 1 := by linarith
            have hdiv : (F_u.card : ℝ) * (ε / (4 * ((F_u.card : ℝ) + 1))) =
                (ε / 4) * ((F_u.card : ℝ) / ((F_u.card : ℝ) + 1)) := by field_simp <;> ring
            rw [hdiv]
            exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hle)
    exact (hto.trans (add_le_add (add_le_add hBadBack_le hsum_t) hsum_u)).trans (by linarith only [hε])
  refine ⟨Bad, hBad_prob, ?_⟩
  intro ω hnotBad
  have hnBack : ω ∉ BadBack := fun h => hnotBad (Or.inl (Or.inl h))
  have hnT : ∀ t : ↥F_all, ω ∉ Bad_t t := fun t h =>
    hnotBad (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, h⟩)))
  have hnQ : ∀ u ∈ F_u, ω ∉ BadQ u := fun u hu h =>
    hnotBad (Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, h⟩⟩))
  have hcube_mono : ∀ {R₁ R₂ : ℕ}, R₁ ≤ R₂ →
      ∀ x ∈ cubeZ (0 : Fin d → ℤ) R₁, x ∈ cubeZ (0 : Fin d → ℤ) R₂ := by
    intro R₁ R₂ h12 x hx
    rw [mem_cubeZ_zero_iff] at hx ⊢; intro k; have ⟨h1, h2⟩ := hx k; omega
  have hfloor_bounds : ∀ {t : ℝ}, 0 ≤ t → t < β →
      let r_t := min (N - 1) (Nat.floor (t * (N : ℝ) / β))
      r_t = Nat.floor (t * (N : ℝ) / β) ∧
      (r_t : ℝ) * (β / (N : ℝ)) ≤ t ∧ t ≤ ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)) := by
    intro t ht0 htβ r_t
    have hx_nn : 0 ≤ t * (N : ℝ) / β := by positivity
    have hx_lt : t * (N : ℝ) / β < (N : ℝ) := by
      rw [div_lt_iff₀ hβ]; rw [mul_comm (N : ℝ)]; exact mul_lt_mul_of_pos_right htβ hNpos
    have hfl_lt : Nat.floor (t * (N : ℝ) / β) < N :=
      (Nat.floor_lt hx_nn).mpr hx_lt
    have hr_eq : r_t = Nat.floor (t * (N : ℝ) / β) := min_eq_right (by omega)
    refine ⟨hr_eq, ?_, ?_⟩
    · rw [hr_eq]
      have h1 : (Nat.floor (t * (N : ℝ) / β) : ℝ) ≤ t * (N : ℝ) / β := Nat.floor_le hx_nn
      calc (Nat.floor (t * (N : ℝ) / β) : ℝ) * (β / (N : ℝ))
          ≤ (t * (N : ℝ) / β) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = t := by field_simp [hβ.ne', hNpos.ne']
    · rw [hr_eq]
      have h1 : t * (N : ℝ) / β ≤ ((Nat.floor (t * (N : ℝ) / β) + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.lt_floor_add_one _).le
      calc t = (t * (N : ℝ) / β) * (β / (N : ℝ)) := by field_simp [hβ.ne', hNpos.ne']
        _ ≤ ((Nat.floor (t * (N : ℝ) / β) + 1 : ℕ) : ℝ) * (β / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
  have hok0 := hBadt_ok ⟨0, h0_mem⟩ ω (hnT ⟨0, h0_mem⟩)
  refine ⟨?_, hok0.2.1 rfl, ?_, ?_⟩
  · -- Orbit coupling
    intro x hx k hk
    have hx' : x ∈ cubeZ (0 : Fin d → ℤ) R_init' := hcube_mono (le_max_left R_init R_back) x hx
    obtain ⟨hmem, hred⟩ := hok0.1 x hx' k hk
    exact ⟨hcube_mono (hRt_le_box ⟨0, h0_mem⟩) _ hmem, hred⟩
  · -- Forward times `t ∈ F_t`
    intro t ht x hx k hk
    have ht_all : t ∈ F_all := Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)
    have ⟨ht0, htβ⟩ := hFt t ht
    have ⟨_, hlo, hhi⟩ := hfloor_bounds ht0 htβ
    have hx' : x ∈ cubeZ (0 : Fin d → ℤ) R_init' := hcube_mono (le_max_left R_init R_back) x hx
    obtain ⟨hmem, hred⟩ :=
      (hBadt_ok ⟨t, ht_all⟩ ω (hnT ⟨t, ht_all⟩)).2.2 htβ hlo hhi x hx' k hk
    exact ⟨hcube_mono (hRt_le_box ⟨t, ht_all⟩) _ hmem, hred⟩
  · -- Backward end-piece times `u ∈ F_u`
    intro u hu r_h hr1 hrN hru_le i
    have ⟨hu0, huβ⟩ := hFu u hu
    have ht_all : β - u ∈ F_all :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
    have hbu0 : 0 ≤ β - u := by linarith
    have hbuβ : β - u < β := by linarith
    have ⟨hr_eq, hlo, hhi⟩ := hfloor_bounds hbu0 hbuβ
    -- `y = (π β ω).symm (b i) ∈ cubeZ 0 R_back ⊆ cubeZ 0 R_init'`
    have hy_back : (π β ω).symm (b i) ∈ cubeZ (0 : Fin d → ℤ) R_back := by
      by_contra hnot; exact hnBack ⟨i, hnot⟩
    have hy_init' : (π β ω).symm (b i) ∈ cubeZ (0 : Fin d → ℤ) R_init' :=
      hcube_mono (le_max_right R_init R_back) _ hy_back
    -- Orbit step 1 on `y` gives `redT y = (edgeTorusPerm (disc ω)).symm (redT (b i))`
    have horb1 := (hBadt_ok ⟨β - u, ht_all⟩ ω (hnT ⟨β - u, ht_all⟩)).1 _ hy_init' 1 hK₀
    have hred_y : redT (L := L) ((π β ω).symm (b i)) =
        (edgeTorusPerm hL hd (disc ω)).symm (redT (L := L) (b i)) := by
      have h1 : orbit ω 1 ((π β ω).symm (b i)) = b i := by
        dsimp only [orbit]; simp
      have h2 := horb1.2
      rw [h1, Function.iterate_one] at h2
      exact (Equiv.symm_apply_eq _).mpr h2 |>.symm
    -- Forward coupling at time `β - u` with `k = 0` gives `right ω i u`
    have hfwd := (hBadt_ok ⟨β - u, ht_all⟩ ω (hnT ⟨β - u, ht_all⟩)).2.2 hbuβ hlo hhi
      ((π β ω).symm (b i)) hy_init' 0 (by omega)
    have hright_box : right ω i u ∈ cubeZ (0 : Fin d → ℤ) R_box :=
      hcube_mono (hRt_le_box ⟨β - u, ht_all⟩) _ (by simpa [orbit, right] using hfwd.1)
    have hright_red : redT (L := L) (right ω i u) =
        segPermE hL hd (disc ω) 0 (2 * d * min (N - 1) (Nat.floor ((β - u) * (N : ℝ) / β)))
          (by unfold numLayers; have : min (N - 1) (Nat.floor ((β - u) * (N : ℝ) / β)) < N :=
                lt_of_le_of_lt (min_le_left _ _) (by omega); rw [zero_add]; exact Nat.mul_le_mul_left _ this.le)
          ((edgeTorusPerm hL hd (disc ω)).symm (redT (L := L) (b i))) := by
      have h2 := hfwd.2
      simp only [orbit, Function.iterate_zero_apply] at h2
      rw [hred_y] at h2
      exact h2
    -- Relate `r_t = ⌊(β - u) * N / β⌋₊` to `k_u = ⌊u * N / β⌋₊`
    set k_u : ℕ := Nat.floor (u * (N : ℝ) / β) with hku_def
    have hNu_ge : β / u ≤ (N : ℝ) := by
      have h1 : β / u ≤ N_u_min :=
        Finset.single_le_sum (f := fun u' => β / u') (fun u' hu' => div_nonneg hβ.le (hFu u' hu').1.le) hu
      exact h1.trans (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hN_ge))
    have hxu_ge1 : 1 ≤ u * (N : ℝ) / β := by
      rw [one_le_div hβ]
      have := (div_le_iff₀ hu0).mp hNu_ge
      linarith
    have hxu_ltN : u * (N : ℝ) / β < (N : ℝ) := by
      rw [div_lt_iff₀ hβ]; rw [mul_comm (N : ℝ)]; exact mul_lt_mul_of_pos_right huβ hNpos
    have hku_pos : 1 ≤ k_u := Nat.le_floor hxu_ge1
    have hku_ltN : k_u < N := (Nat.floor_lt (by positivity)).mpr hxu_ltN
    have hsub_val : (β - u) * (N : ℝ) / β = (N : ℝ) - u * (N : ℝ) / β := by
      field_simp [hβ.ne']
    have hrt_cases : min (N - 1) (Nat.floor ((β - u) * (N : ℝ) / β)) = N - k_u ∨
        min (N - 1) (Nat.floor ((β - u) * (N : ℝ) / β)) = N - 1 - k_u := by
      rw [hr_eq, hsub_val]
      have hfl_le : (k_u : ℝ) ≤ u * (N : ℝ) / β := Nat.floor_le (by positivity)
      have hfl_lt : u * (N : ℝ) / β < (k_u : ℝ) + 1 := Nat.lt_floor_add_one _
      rcases eq_or_lt_of_le hfl_le with heq | hlt
      · left
        rw [← heq]
        have hnat : (N : ℝ) - (k_u : ℝ) = ((N - k_u : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hku_ltN)]
        rw [hnat, Nat.floor_natCast]
      · right
        have hlo' : ((N - 1 - k_u : ℕ) : ℝ) ≤ (N : ℝ) - u * (N : ℝ) / β := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
        have hhi' : (N : ℝ) - u * (N : ℝ) / β < ((N - 1 - k_u : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
        exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨hlo', hhi'⟩
    refine ⟨hright_box, ?_⟩
    rw [bwdEndSeq_walk_eq_segPermE_symm hL hd hN hr1 hrN (disc ω) (redT (L := L) (b i)) (2 * d * k_u)]
    have hS_sub : numLayers d N - 2 * d * k_u = 2 * d * (N - k_u) := by
      unfold numLayers; rw [Nat.mul_sub_left_distrib]
    have hseg_eq (m n : ℕ) (hm : 0 + m ≤ numLayers d N) (hn : 0 + n ≤ numLayers d N)
        (x : Tor d L) (heq : m = n) :
        segPermE hL hd (disc ω) 0 m hm x = segPermE hL hd (disc ω) 0 n hn x := by
      subst n; rfl
    rcases hrt_cases with hcase1 | hcase2
    · rw [hright_red]
      apply hseg_eq
      rw [hcase1, hS_sub]
    · have hrq_lt : N - 1 - k_u < N := by omega
      have hrq_succ : (N - 1 - k_u) + 1 = N - k_u := by omega
      have hquiet : ¬ BadRoundSw R_box (N - 1 - k_u) (disc ω) := hnQ u hu
      have hz_eq : segPermE hL hd (disc ω) 0 (2 * d * (N - 1 - k_u)) (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ hrq_lt.le)
          ((edgeTorusPerm hL hd (disc ω)).symm (redT (L := L) (b i))) = redT (L := L) (right ω i u) := by
        rw [hright_red]; apply hseg_eq; rw [hcase2]
      have hup := segPermE_quiet_round hL hd hN hrq_lt hquiet hright_box
        ((edgeTorusPerm hL hd (disc ω)).symm (redT (L := L) (b i))) hz_eq
      rw [← hup]; apply hseg_eq; rw [hrq_succ, hS_sub]

/-! ## Section 4: Continuous-Time L¹ End-Piece Shift Bound -/

private lemma abs_prod_sub_prod_le_fin {r : ℕ} (f g : Fin r → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i : Fin r, f i - ∏ i : Fin r, g i| ≤ ∑ i : Fin r, |f i - g i| := by
  have hgen : ∀ (s : Finset (Fin r)), |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
          (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
      rw [hsplit]
      have hprod_le : ∀ t : Finset (Fin r), ∏ i ∈ t, |f i| ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          rw [Finset.prod_insert hb]
          exact mul_le_one₀ (hf b) (Finset.prod_nonneg fun _ _ => abs_nonneg _) iht
      have h1 : |(f a - g a) * ∏ i ∈ s, f i| ≤ |f a - g a| := by
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _) (hprod_le s)
      have h2 : |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg a)).trans ih
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact hgen Finset.univ

private lemma rw_prob_eq_kernel_one {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (N_p : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ i t, Measurable (N_p i t))
    (hN0 : ∀ i ξ, N_p i 0 ξ = 0)
    (hNmono : ∀ i ξ, Monotone (fun t => N_p i t ξ))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N_p (e i) (b i) ξ - N_p (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {t : ℝ} (ht : 0 < t) (x y : Fin d → ℤ) :
    let rw := fun (x : Fin d → ℤ) ξ t' i => x i + (N_p (i, true) t' ξ : ℤ) - (N_p (i, false) t' ξ : ℤ)
    (ν {ξ | rw x ξ t = y}).toReal = TothGreen.kernel t (fun i => y i - x i) := by
  intro rw
  let s : Fin 2 → ℝ := ![0, t]
  have hs0 : s 0 = 0 := rfl
  have hs_strict : StrictMono s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [s]
  let w : Fin 2 → (Fin d → ℤ) := ![x, y]
  have h1 := rw_multitime_prob_eq_prod_kernel (K := 1) Ξ ν N_p hNm hN0 hNmono hNlaw s hs0 hs_strict w
  have hset : {ξ | ∀ k : Fin 1, rw (w 0) ξ (s k.succ) = w k.succ} = {ξ | rw x ξ t = y} := by
    ext ξ; simp [s, w]
  dsimp only at h1
  rw [hset] at h1
  simpa [s, w] using h1

set_option maxHeartbeats 1550000 in
/-- Continuous-time L¹ end-piece weight comparison over all truncated tuples
`J_trunc = {j : Fin r → ℕ | ∑ i, (j i + 1) ≤ N_ent}`:
`∑ j ∈ J_trunc, ∫ ω, |wt j - w_end j ω| ∂μ ≤ C_sh * β ^ (-r * s) * √(h / β)`. -/
theorem multitime_shift_L1_bound {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) :
    ∃ (C_sh b_sh : ℝ), 0 < C_sh ∧ 1 < b_sh ∧
      ∀ {β : ℝ}, b_sh ≤ β →
      let s : ℝ := (d : ℝ) / 2
      let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
      let h : ℝ := β ^ (1 - δ)
      let N_ent : ℕ := Nat.floor (β ^ (δ / 4))
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ),
      (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
      (∀ e s' t', Measurable (fun ω => ((bells e ω).filter (fun u => s' < u ∧ u ≤ t')).card)) →
      (∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
        (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
        (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
        (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
          ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
      ∀ (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ)),
      (∀ t x, Measurable (fun ω => π t ω x)) →
      (∀ t : ℝ, 0 ≤ t → t ≤ β →
        μ {ω | ¬ (∀ x y, π t ω x = y ↔
          (∃ a : ℝ, a ≤ t ∧
            Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
              p.1 < r.1 ∧
              (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
              ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
            ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (N_p : (Fin d × Bool) → ℝ → Ξ → ℕ),
      (∀ i t, Measurable (N_p i t)) →
      (∀ i ξ, N_p i 0 ξ = 0) →
      (∀ i ξ, Monotone (fun t => N_p i t ξ)) →
      (∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a b : Fin n → ℝ) (k : Fin n → ℕ),
        (∀ i, 0 ≤ a i ∧ a i < b i) →
        (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
        (ν {ξ | ∀ i, N_p (e i) (b i) ξ - N_p (e i) (a i) ξ = k i}).toReal =
          ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
      ∀ {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (a b : Fin r → Fin d → ℤ)
        (ha_inj : Function.Injective a),
      let rw := fun (x : Fin d → ℤ) ξ t' i => x i + (N_p (i, true) t' ξ : ℤ) - (N_p (i, false) t' ξ : ℤ)
      let left := fun ω i => π h ω (a i)
      let right := fun ω i (t : ℝ) => π (β - t) ω ((π β ω).symm (b i))
      let wt := fun (j : Fin r → ℕ) => ∏ i : Fin r, (ν {ξ | rw (a i) ξ (((j i : ℝ) + 1) * β) = b i}).toReal
      let w_end := fun (j : Fin r → ℕ) (ω : Ω) =>
        ∏ i : Fin r, (ν {ξ | rw (left ω i) ξ (((j i : ℝ) + 1) * β - 2 * h) = right ω i h}).toReal
      let J_trunc : Finset (Fin r → ℕ) :=
        (Fintype.piFinset fun _ : Fin r => Finset.range N_ent).filter
          (fun j => ∑ i : Fin r, (j i + 1) ≤ N_ent)
      ∑ j ∈ J_trunc, ∫ ω, |wt j - w_end j ω| ∂μ ≤
        C_sh * β ^ (-((r : ℝ) * s)) * Real.sqrt (h / β) := by
  have hd : 0 < d := by omega
  obtain ⟨C_sh, hCsh_pos, hL1_torus⟩ := refMatchMass_L1_approx_kernel hd3 m hm1
  let s : ℝ := (d : ℝ) / 2
  let δ : ℝ := (s - 1) / (4 * s * ((m : ℝ) + 3))
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 12 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [hs_gt1, hm_nn]
  let b_sh : ℝ := max 16 ((4 : ℝ) ^ (1 / δ))
  have hb_gt1 : 1 < b_sh := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_sh, b_sh, hCsh_pos, hb_gt1, ?_⟩
  intro β hβ_b _ _ h N_ent Ω _ μ _ bells hbells_ran hcount_m hcount_law
    π hπm hπdef Ξ _ ν _ N_p hNm hN0 hNmono hNlaw r hr1 hrm a b ha_inj
    rw left right wt w_end J_trunc
  have hβ16 : 16 ≤ β := (le_max_left _ _).trans hβ_b
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  -- `4 * h ≤ β` and `2 ≤ h`
  have hβδ_ge4 : 4 ≤ β ^ δ := by
    have h4 : (4 : ℝ) ^ (1 / δ) ≤ β := (le_max_right _ _).trans hβ_b
    have h1 := Real.rpow_le_rpow (by positivity) h4 hδ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h1
    exact h1
  have h4h_le_β : 4 * h ≤ β := by
    have hmul : β ^ (1 - δ) * β ^ δ = β := by
      rw [← Real.rpow_add hβpos]; simp
    have h4le : 4 * h ≤ β ^ (1 - δ) * β ^ δ := by
      dsimp only [h]; nlinarith [Real.rpow_pos_of_pos hβpos (1 - δ)]
    linarith
  have hh_ge2 : 2 ≤ h := by
    have h1 : (2 : ℝ) ≤ (16 : ℝ) ^ (1 - δ) := by
      have h16 : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h16]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ_le])
    exact h1.trans (Real.rpow_le_rpow (by norm_num) hβ16 (by linarith only [hδ_le]))
  have hh_pos : 0 < h := by linarith
  have hh_lt_β : h < β := by linarith
  -- Bijection between `J_trunc` and `lapTuples A N_ent`
  let A : Finset (Fin d → ℤ) := Finset.univ.image a
  have hAcard : A.card = r := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAm : A.card ≤ m := by omega
  let eA : Fin r ≃ ↥A := Equiv.ofBijective (fun i => ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i₁ i₂ h => ha_inj (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
       exact ⟨i, Subtype.ext hi⟩⟩
  let φ : (Fin d → ℤ) → (Fin d → ℤ) := fun x =>
    if hx : x ∈ A then b (eA.symm ⟨x, hx⟩) else 0
  have hφ_a : ∀ i : Fin r, φ (a i) = b i := by
    intro i
    have hmem : a i ∈ A := (eA i).2
    dsimp only [φ]
    rw [dif_pos hmem]
    have heq : (⟨a i, hmem⟩ : ↥A) = eA i := rfl
    rw [heq, Equiv.symm_apply_apply]
  by_cases hJ_emp : J_trunc = ∅
  · rw [hJ_emp, Finset.sum_empty]
    positivity
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJ_emp
  have hNe_ne0 : N_ent ≠ 0 := by
    have hsum0 : ∑ i : Fin r, (j₀ i + 1) ≤ N_ent := (Finset.mem_filter.mp hj₀).2
    have hge_r : r ≤ ∑ i : Fin r, (j₀ i + 1) := by
      calc r = ∑ _ : Fin r, 1 := by simp
        _ ≤ ∑ i : Fin r, (j₀ i + 1) := Finset.sum_le_sum fun _ _ => by omega
    omega
  -- Prove bound with arbitrary `+ ε` and conclude via `le_of_forall_pos_le_add`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let M_J : ℝ := (J_trunc.card : ℝ) + 1
  have hMJ_pos : 0 < M_J := by dsimp only [M_J]; positivity
  -- Initial radius `R_init` containing all `a i` and `b i`
  let R_init : ℕ :=
    max (Finset.univ.sup fun i : Fin r => Finset.univ.sup fun k : Fin d => (a i k).natAbs)
        (Finset.univ.sup fun i : Fin r => Finset.univ.sup fun k : Fin d => (b i k).natAbs)
  have ha_init : ∀ i : Fin r, a i ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    intro i; rw [mem_cubeZ_zero_iff]; intro k
    have h1 : (a i k).natAbs ≤ R_init :=
      (Finset.le_sup (f := fun k' => (a i k').natAbs) (Finset.mem_univ k)).trans
      ((Finset.le_sup (f := fun i' => Finset.univ.sup fun k' => (a i' k').natAbs) (Finset.mem_univ i)).trans
        (le_max_left _ _))
    omega
  have hb_init : ∀ i : Fin r, b i ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    intro i; rw [mem_cubeZ_zero_iff]; intro k
    have h1 : (b i k).natAbs ≤ R_init :=
      (Finset.le_sup (f := fun k' => (b i k').natAbs) (Finset.mem_univ k)).trans
      ((Finset.le_sup (f := fun i' => Finset.univ.sup fun k' => (b i' k').natAbs) (Finset.mem_univ i)).trans
        (le_max_right _ _))
    omega
  -- Invoke `exists_multitime_coupling_engine` with `F_t = {h}`, `F_u = {h}`, `K₀ = 1`
  obtain ⟨R_box, L_coup, hR_init_box, hLc_ge, hEng_L⟩ :=
    exists_multitime_coupling_engine hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
      π hπm hπdef 1 R_init le_rfl b {h} {h}
      (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact ⟨hh_pos.le, hh_lt_β⟩)
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨hh_pos, hh_lt_β⟩)
      (show 0 < ε / (16 * M_J) by positivity)
  -- Pick `R_disp` large enough so `2 * m * exp(-(R_disp - 4*d*β)) ≤ ε / (4 * M_J)`
  let R_disp : ℕ :=
    max (Nat.ceil (5 * (d : ℝ) * β))
        (Nat.ceil (4 * (d : ℝ) * β + Real.log (8 * (m : ℝ) * M_J / ε + 1)))
  have hRdisp_5 : 5 * (d : ℝ) * β ≤ (R_disp : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hRdisp_exp : 2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) ≤ ε / (4 * M_J) := by
    have hge : 4 * (d : ℝ) * β + Real.log (8 * (m : ℝ) * M_J / ε + 1) ≤ (R_disp : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have harg : Real.log (8 * (m : ℝ) * M_J / ε + 1) ≤ (R_disp : ℝ) - 4 * (d : ℝ) * β := by linarith
    have hexp_le : Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) ≤
        (8 * (m : ℝ) * M_J / ε + 1)⁻¹ := by
      rw [Real.exp_neg]
      have hpos_arg : 0 < 8 * (m : ℝ) * M_J / ε + 1 := by positivity
      exact (inv_le_inv₀ (Real.exp_pos _) hpos_arg).mpr
        ((Real.exp_log hpos_arg).symm.le.trans (Real.exp_le_exp.mpr harg))
    have hpos_m : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hinv_le : (8 * (m : ℝ) * M_J / ε + 1)⁻¹ ≤ ε / (8 * (m : ℝ) * M_J) := by
      have h1 : 8 * (m : ℝ) * M_J / ε ≤ 8 * (m : ℝ) * M_J / ε + 1 := by linarith
      calc (8 * (m : ℝ) * M_J / ε + 1)⁻¹
          ≤ (8 * (m : ℝ) * M_J / ε)⁻¹ := inv_anti₀ (by positivity) h1
        _ = ε / (8 * (m : ℝ) * M_J) := by field_simp [hε.ne', hpos_m.ne', hMJ_pos.ne']
    calc 2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))
        ≤ 2 * (m : ℝ) * (ε / (8 * (m : ℝ) * M_J)) :=
          mul_le_mul_of_nonneg_left (hexp_le.trans hinv_le) (by positivity)
      _ = ε / (4 * M_J) := by field_simp [hpos_m.ne', hMJ_pos.ne']; ring
  -- Pick `Even L` huge enough for all constraints and exponential torus-wrap tail
  let L_tail_exp : ℝ := 4 * Real.sqrt ((N_ent : ℝ) * β + 1) *
    Real.log (1 + 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε)
  let L_req : ℝ := max (max L_coup (max 4 ((2 * (2 * R_box + 2 * R_disp) + 4 : ℕ) : ℝ)))
    (max (4 * Real.sqrt ((N_ent : ℝ) * β) + 1) L_tail_exp)
  let kL : ℕ := max 2 (Nat.ceil L_req)
  let L : ℕ := 2 * kL
  have hLpos : 0 < L := by dsimp only [L, kL]; omega
  haveI : NeZero L := ⟨hLpos.ne'⟩
  have hLeven : Even L := ⟨kL, by omega⟩
  have hL := hLeven
  have hL4 : 4 ≤ L := by dsimp only [L, kL]; omega
  have hL_ge_req : L_req ≤ (L : ℝ) := by
    have h1 : L_req ≤ (kL : ℝ) :=
      (Nat.le_ceil L_req).trans (by exact_mod_cast le_max_right 2 (Nat.ceil L_req))
    have h2 : (kL : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show kL ≤ 2 * kL by omega)
    exact h1.trans h2
  have hL_ge_coup : L_coup ≤ (L : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge_req
  have hL_disp : 2 * (2 * R_box + 2 * R_disp) ≤ L := by
    have h1 : ((2 * (2 * R_box + 2 * R_disp) + 4 : ℕ) : ℝ) ≤ (L : ℝ) :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL_ge_req
    have h2 : 2 * (2 * R_box + 2 * R_disp) + 4 ≤ L := by exact_mod_cast h1
    omega
  have hRL_box : 2 * R_box < L := by omega
  have hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ) := by
    have h1 : 4 * Real.sqrt ((N_ent : ℝ) * β) + 1 ≤ (L : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge_req
    linarith
  -- Get `N_coup` from `hEng_L`
  obtain ⟨N_coup, hNc1, hEng_N⟩ := hEng_L hLeven hL_ge_coup
  -- Pick `N` huge enough for `N_coup`, `1 ≤ h_disc`, `8 * √h * β ≤ N`, and small `O(1/N)` errors
  let N_err : ℝ := 128 * (m : ℝ) * (d : ℝ) * ((N_ent : ℝ) + 1) * β ^ 2 * M_J / ε
  let N_req : ℝ := max (max N_coup (max (2 * β) (8 * Real.sqrt h * β + 1))) N_err
  let N : ℕ := max 4 (Nat.ceil N_req)
  have hN : 0 < N := by dsimp only [N]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge_req : N_req ≤ (N : ℝ) :=
    (Nat.le_ceil N_req).trans (by exact_mod_cast le_max_right 4 (Nat.ceil N_req))
  have hN_ge_coup : N_coup ≤ (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hN_ge_req
  -- Invoke the coupling engine at `(L, N)`
  obtain ⟨hdisc_law, Bad, hBad_le, hBad_ok⟩ := hEng_N hN hN_ge_coup
  let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
  let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
  let disc : Ω → EdgeCfg d L N hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
  let r_h : ℕ := Nat.floor (h * (N : ℝ) / β)
  have hβ_le_N : 2 * β ≤ (N : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN_ge_req
  have hβ_div_N_le1 : β / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
  have hh_disc_le : (r_h : ℝ) * (β / (N : ℝ)) ≤ h := by
    have hfl : (r_h : ℝ) ≤ h * (N : ℝ) / β := Nat.floor_le (by positivity)
    calc (r_h : ℝ) * (β / (N : ℝ))
        ≤ (h * (N : ℝ) / β) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hfl (by positivity)
      _ = h := by field_simp [hβpos.ne', hNpos.ne']
  have hh_disc_ge : h - β / (N : ℝ) ≤ (r_h : ℝ) * (β / (N : ℝ)) := by
    have hfl : h * (N : ℝ) / β - 1 ≤ (r_h : ℝ) := by
      have := Nat.lt_floor_add_one (h * (N : ℝ) / β); linarith
    calc h - β / (N : ℝ) = (h * (N : ℝ) / β - 1) * (β / (N : ℝ)) := by
          field_simp [hβpos.ne', hNpos.ne']
      _ ≤ (r_h : ℝ) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hfl (by positivity)
  have hh_disc_ge1 : 1 ≤ (r_h : ℝ) * (β / (N : ℝ)) := by linarith
  have hrh1 : 1 ≤ r_h := by
    by_contra h0
    have hr0 : r_h = 0 := by omega
    rw [hr0] at hh_disc_ge1; norm_num at hh_disc_ge1
  have h4rh : 4 * r_h ≤ N := by
    have h1 : (4 : ℝ) * (r_h : ℝ) ≤ (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hh_disc_le (show (0 : ℝ) ≤ 4 * (N : ℝ) / β by positivity)
      have hl : (r_h : ℝ) * (β / (N : ℝ)) * (4 * (N : ℝ) / β) = 4 * (r_h : ℝ) := by
        field_simp [hβpos.ne', hNpos.ne']
      have hr : h * (4 * (N : ℝ) / β) ≤ (N : ℝ) := by
        rw [show h * (4 * (N : ℝ) / β) = (4 * h) * (N : ℝ) / β by ring, div_le_iff₀ hβpos]
        rw [mul_comm (N : ℝ) β]
        exact mul_le_mul_of_nonneg_right h4h_le_β hNpos.le
      linarith only [hmul, hl, hr]
    exact_mod_cast h1
  have hN_sqrt : 8 * Real.sqrt ((r_h : ℝ) * (β / (N : ℝ))) * β ≤ (N : ℝ) := by
    have h1 : 8 * Real.sqrt h * β + 1 ≤ (N : ℝ) :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN_ge_req
    have hsq : Real.sqrt ((r_h : ℝ) * (β / (N : ℝ))) ≤ Real.sqrt h := Real.sqrt_le_sqrt hh_disc_le
    linarith only [h1, mul_le_mul_of_nonneg_right hsq hβpos.le]
  -- Error budget for `err_RW` and `4 * d * β / N`
  let err_RW : ℝ := (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
    4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))
  have herr_N_term : (m : ℝ) * (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * (β / (N : ℝ))) ≤
      ε / (8 * M_J) := by
    have hNge : N_err ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge_req
    have h1 : 128 * (m : ℝ) * (d : ℝ) * ((N_ent : ℝ) + 1) * β ^ 2 * M_J ≤ ε * (N : ℝ) := by
      have := (div_le_iff₀ hε).mp hNge; linarith
    have h2 : (m : ℝ) * (d : ℝ) * (8 * (N_ent : ℝ) * β ^ 2 + 4 * β) ≤
        16 * (m : ℝ) * (d : ℝ) * ((N_ent : ℝ) + 1) * β ^ 2 := by
      have hβle : β ≤ β ^ 2 := by nlinarith only [hβ1]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hNe_nn : (0 : ℝ) ≤ (N_ent : ℝ) := Nat.cast_nonneg N_ent
      have hprod := mul_le_mul_of_nonneg_left
        (show 8 * (N_ent : ℝ) * β ^ 2 + 4 * β ≤ 16 * ((N_ent : ℝ) + 1) * β ^ 2 by
          linarith only [hβle, hβpos, show 0 ≤ (N_ent : ℝ) * β ^ 2 by positivity])
        (show 0 ≤ (m : ℝ) * (d : ℝ) by positivity)
      linarith only [hprod]
    have h3 : (m : ℝ) * (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * (β / (N : ℝ))) =
        ((m : ℝ) * (d : ℝ) * (8 * (N_ent : ℝ) * β ^ 2 + 4 * β)) / (N : ℝ) := by ring
    rw [h3, div_le_div_iff₀ hNpos (by positivity)]
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hMJ_pos.le]
  have herr_L_term : (m : ℝ) * (d : ℝ) * (4 * Real.exp 1 *
      Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤ ε / (16 * M_J) := by
      have hNe_pos : (0 : ℝ) < (N_ent : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNe_ne0)
      have hsq_pos : 0 < 4 * Real.sqrt ((N_ent : ℝ) * β) := by positivity
      have hsq_le : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ 4 * Real.sqrt ((N_ent : ℝ) * β + 1) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
      have hLge : L_tail_exp ≤ (L : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge_req
      have hlog_nn : 0 ≤ Real.log (1 + 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε) :=
        Real.log_nonneg (by linarith [show 0 ≤ 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε by positivity])
      have hratio : Real.log (1 + 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε) ≤
          (L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)) := by
        rw [le_div_iff₀ hsq_pos]
        calc Real.log (1 + 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε) *
              (4 * Real.sqrt ((N_ent : ℝ) * β))
            ≤ Real.log (1 + 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε) *
              (4 * Real.sqrt ((N_ent : ℝ) * β + 1)) :=
              mul_le_mul_of_nonneg_left hsq_le hlog_nn
          _ = L_tail_exp := by dsimp only [L_tail_exp]; ring
          _ ≤ (L : ℝ) := hLge
      have hpos_arg : 0 < 1 + 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε := by positivity
      have hexp_le : Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))) ≤
          ε / (64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J) := by
        rw [neg_div, Real.exp_neg]
        have h1 : (1 + 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε) ≤
            Real.exp ((L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))) :=
          (Real.exp_log hpos_arg).symm.le.trans (Real.exp_le_exp.mpr hratio)
        have h2 : 64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε ≤
            Real.exp ((L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))) := by linarith
        calc (Real.exp ((L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))⁻¹
            ≤ (64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J / ε)⁻¹ := inv_anti₀ (by positivity) h2
          _ = ε / (64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J) := by
              have hpos_m : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
              field_simp [hε.ne', hpos_m.ne', (show (0 : ℝ) < (d : ℝ) by positivity).ne',
                (Real.exp_pos 1).ne', hMJ_pos.ne']
      calc (m : ℝ) * (d : ℝ) * (4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))
          ≤ (m : ℝ) * (d : ℝ) * (4 * Real.exp 1 * (ε / (64 * (m : ℝ) * (d : ℝ) * Real.exp 1 * M_J))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
        _ = ε / (16 * M_J) := by
            have hpos_m : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
            field_simp [hpos_m.ne', (show (0 : ℝ) < (d : ℝ) by positivity).ne',
              (Real.exp_pos 1).ne', hMJ_pos.ne']; ring
  -- Rewrite `wt j` and `w_end j ω` in terms of `TothGreen.kernel`
  have hwt_eq : ∀ j : Fin r → ℕ, wt j =
      ∏ i : Fin r, TothGreen.kernel (((j i : ℝ) + 1) * β) (fun k => b i k - a i k) := by
    intro j; apply Finset.prod_congr rfl; intro i _
    exact rw_prob_eq_kernel_one Ξ ν N_p hNm hN0 hNmono hNlaw (by positivity) (a i) (b i)
  have hwend_eq : ∀ j : Fin r → ℕ, ∀ ω : Ω, w_end j ω =
      ∏ i : Fin r, TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h)
        (fun k => right ω i h k - left ω i k) := by
    intro j ω; apply Finset.prod_congr rfl; intro i _
    have hmid_pos : 0 < ((j i : ℝ) + 1) * β - 2 * h := by
      have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (j i)]
      linarith only [h4h_le_β, hβpos, mul_le_mul_of_nonneg_right this hβpos.le]
    exact rw_prob_eq_kernel_one Ξ ν N_p hNm hN0 hNmono hNlaw hmid_pos (left ω i) (right ω i h)
  -- Discrete surrogate `w_disc j ωe`
  let w_disc : (Fin r → ℕ) → EdgeCfg d L N hd → ℝ := fun j ωe =>
    ∏ i : Fin r, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j i + 1))
      (vEnd hL hd hN r_h hrh1 (by omega) ωe (redT (L := L) (b i)))
      (uEnd hL hd hN r_h ωe (redT (L := L) (a i)))
  -- Per-`j` comparison between `∫ |wt j - w_end j ω|` and discrete sum
  have hper_j : ∀ j ∈ J_trunc,
      ∫ ω, |wt j - w_end j ω| ∂μ ≤
        (∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * |w_disc j ωe - wt j|) +
          ((m : ℝ) * err_RW + (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ)))) +
          4 * (μ Bad).toReal := by
    intro j hj
    have hj_sum : ∑ i : Fin r, (j i + 1) ≤ N_ent := (Finset.mem_filter.mp hj).2
    have hwt_abs : |wt j| ≤ 1 := by
      rw [hwt_eq, abs_of_nonneg (Finset.prod_nonneg fun i _ => kernel_nonneg (by positivity) _)]
      exact Finset.prod_le_one₀ (fun i _ => kernel_nonneg (by positivity) _)
        (fun i _ => kernel_le_one (by positivity) _)
    have hwend_abs : ∀ ω, |w_end j ω| ≤ 1 := fun ω => by
      have hmid_nn : ∀ i : Fin r, 0 ≤ ((j i : ℝ) + 1) * β - 2 * h := fun i => by
        have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (j i)]
        linarith only [h4h_le_β, hβpos, mul_le_mul_of_nonneg_right this hβpos.le]
      rw [hwend_eq, abs_of_nonneg (Finset.prod_nonneg fun i _ => kernel_nonneg (hmid_nn i) _)]
      exact Finset.prod_le_one₀ (fun i _ => kernel_nonneg (hmid_nn i) _)
        (fun i _ => kernel_le_one (hmid_nn i) _)
    have hwdisc_abs : ∀ ωe, |w_disc j ωe| ≤ 1 := fun ωe => by
      have hnn : ∀ i : Fin r, 0 ≤ rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j i + 1))
          (vEnd hL hd hN r_h hrh1 (by omega) ωe (redT (L := L) (b i)))
          (uEnd hL hd hN r_h ωe (redT (L := L) (a i))) := fun _ =>
        rwSegMat_nonneg hd hN hβpos _ _ _ _
      have hle1 : ∀ i : Fin r, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j i + 1))
          (vEnd hL hd hN r_h hrh1 (by omega) ωe (redT (L := L) (b i)))
          (uEnd hL hd hN r_h ωe (redT (L := L) (a i))) ≤ 1 := fun _ =>
        rwSegMat_le_one hL hd hN hβpos _ _ _ _
      dsimp only [w_disc]
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hnn i)]
      exact Finset.prod_le_one₀ (fun i _ => hnn i) (fun i _ => hle1 i)
    -- Measurability of `|wt j - w_end j ω|` and `|w_disc j (disc ω) - wt j|`
    have hwend_m : Measurable (fun ω => |wt j - w_end j ω|) := by
      have h1 : Measurable (fun ω => w_end j ω) := by
        have : (fun ω => w_end j ω) = fun ω => ∏ i : Fin r,
            TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h)
              (fun k => right ω i h k - left ω i k) := funext (hwend_eq j)
        rw [this]
        refine Finset.measurable_prod Finset.univ fun i _ => ?_
        have hpair : Measurable (fun ω => (left ω i, right ω i h)) :=
          (hπm h (a i)).prodMk (measurable_right_eval π hπm β h (b i))
        let g := fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
          TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h) (fun k => p.2 k - p.1 k)
        have hg : Measurable (g ∘ (fun ω => (left ω i, right ω i h))) :=
          (measurable_of_countable g).comp hpair
        exact hg
      exact (measurable_const.sub h1).abs
    have hwdisc_m : Measurable (fun ω => |w_disc j (disc ω) - wt j|) := by
      intro s hs
      have heq : (fun ω => |w_disc j (disc ω) - wt j|) ⁻¹' s =
          ⋃ ωe : EdgeCfg d L N hd, ⋃ _ : |w_disc j ωe - wt j| ∈ s, {ω | disc ω = ωe} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iUnion fun ωe => MeasurableSet.iUnion fun _ => (hdisc_law ωe).2
    -- Pointwise comparison on `ω ∉ Bad`
    have hgood : ∀ ω, ω ∉ Bad →
        |wt j - w_end j ω| ≤ |w_disc j (disc ω) - wt j| +
          ((m : ℝ) * err_RW + (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ)))) := by
      intro ω hnotBad
      have hok := hBad_ok ω hnotBad
      have htri : |wt j - w_end j ω| ≤ |w_disc j (disc ω) - wt j| + |w_disc j (disc ω) - w_end j ω| := by
        have := abs_sub_le (wt j) (w_disc j (disc ω)) (w_end j ω)
        rw [abs_sub_comm (wt j) (w_disc j (disc ω))] at this
        exact this
      refine htri.trans (add_le_add le_rfl ?_)
      rw [hwend_eq]
      have htele := abs_prod_sub_prod_le_fin
        (fun i : Fin r => rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j i + 1))
          (vEnd hL hd hN r_h hrh1 (by omega) (disc ω) (redT (L := L) (b i)))
          (uEnd hL hd hN r_h (disc ω) (redT (L := L) (a i))))
        (fun i : Fin r => TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h)
          (fun k => right ω i h k - left ω i k))
        (fun i => by
          rw [abs_of_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _)]
          exact rwSegMat_le_one hL hd hN hβpos _ _ _ _)
        (fun i => by
          have hnn : 0 ≤ ((j i : ℝ) + 1) * β - 2 * h := by
            have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (j i)]
            linarith only [h4h_le_β, hβpos, mul_le_mul_of_nonneg_right this hβpos.le]
          rw [abs_of_nonneg (kernel_nonneg hnn _)]
          exact kernel_le_one hnn _)
      refine htele.trans ?_
      have hper_i : ∀ i : Fin r,
          |rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j i + 1))
              (vEnd hL hd hN r_h hrh1 (by omega) (disc ω) (redT (L := L) (b i)))
              (uEnd hL hd hN r_h (disc ω) (redT (L := L) (a i))) -
            TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h)
              (fun k => right ω i h k - left ω i k)| ≤
            err_RW + (d : ℝ) * (4 * (β / (N : ℝ))) := by
        intro i
        -- Match `left ω i` and `right ω i h` with `uEnd` and `vEnd`
        have hleft_ok := hok.2.2.1 h (Finset.mem_singleton_self h) (a i) (ha_init i) 0 zero_lt_one
        have hleft_box : left ω i ∈ cubeZ (0 : Fin d → ℤ) R_box := by
          simpa [left, Function.iterate_zero_apply] using hleft_ok.1
        have hleft_red : redT (L := L) (left ω i) = uEnd hL hd hN r_h (disc ω) (redT (L := L) (a i)) := by
          have h2 := hleft_ok.2
          simp only [Function.iterate_zero_apply] at h2
          rw [uEnd_eq_segPermE hL hd hN (r_h := r_h) (by omega)]
          have hrmin : min (N - 1) (Nat.floor (h * (N : ℝ) / β)) = r_h := min_eq_right (by omega)
          refine h2.trans ?_
          congr 2; rw [hrmin]
        have hright_ok := hok.2.2.2 h (Finset.mem_singleton_self h) r_h hrh1 (by omega) le_rfl i
        have hright_box : right ω i h ∈ cubeZ (0 : Fin d → ℤ) R_box := hright_ok.1
        have hright_red : redT (L := L) (right ω i h) =
            vEnd hL hd hN r_h hrh1 (by omega) (disc ω) (redT (L := L) (b i)) := hright_ok.2
        rw [← hleft_red, ← hright_red]
        let M_i : ℕ := (j i + 1) * N - 2 * r_h
        have hmid_eq : midLen d N r_h (j i + 1) = 2 * d * M_i :=
          midLen_eq_rounds (Nat.succ_pos _) (by omega)
        rw [hmid_eq]
        have hji_le_Ne : j i + 1 ≤ N_ent :=
          (Finset.single_le_sum (f := fun i' : Fin r => j i' + 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans hj_sum
        have hMi_le : M_i ≤ N_ent * N := by
          calc M_i ≤ (j i + 1) * N := Nat.sub_le _ _
            _ ≤ N_ent * N := Nat.mul_le_mul_right N hji_le_Ne
        have htMi_eq : (M_i : ℝ) * (β / (N : ℝ)) = ((j i : ℝ) + 1) * β - 2 * ((r_h : ℝ) * (β / (N : ℝ))) := by
          have h2rh_le : 2 * r_h ≤ (j i + 1) * N := by
            exact le_trans (show 2 * r_h ≤ N by omega) (Nat.le_mul_of_pos_left N (Nat.succ_pos _))
          dsimp only [M_i]
          rw [Nat.cast_sub h2rh_le]; push_cast
          field_simp [hNpos.ne']
        have htMi_ge1 : 1 ≤ (M_i : ℝ) * (β / (N : ℝ)) := by
          rw [htMi_eq]
          have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (j i)]
          linarith only [hβ16, h4h_le_β, hh_disc_le, mul_le_mul_of_nonneg_right this hβpos.le]
        have htMi_le : (M_i : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
          have : (M_i : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast hMi_le
          calc (M_i : ℝ) * (β / (N : ℝ))
              ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
        have hL_tail_i : 4 * Real.sqrt ((M_i : ℝ) * (β / (N : ℝ))) ≤ (L : ℝ) :=
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htMi_le) (by norm_num)).trans hL_tail
        have hxy : ∀ k : Fin d, 2 * (right ω i h k - left ω i k).natAbs ≤ L := by
          intro k
          have ⟨hl1, hl2⟩ := mem_cubeZ_zero_iff.mp hleft_box k
          have ⟨hr1', hr2'⟩ := mem_cubeZ_zero_iff.mp hright_box k
          omega
        have hs0_mod : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
          have hlt : 2 * d * r_h < numLayers d N := Nat.mul_lt_mul_of_pos_left (show r_h < N by omega) (by positivity)
          simp [midLayer, Nat.mod_eq_of_lt hlt, Nat.mul_mod_right]
        have happrox := rwSegMat_approx_kernel hL hL4 hd hN hβpos (midLayer hd hN r_h 0) hs0_mod
          M_i htMi_ge1 hL_tail_i (left ω i) (right ω i h) hxy
        have herr_le : (d : ℝ) * (8 * (M_i : ℝ) * (β / (N : ℝ)) ^ 2 +
            4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((M_i : ℝ) * (β / (N : ℝ)))))) ≤ err_RW := by
          dsimp only [err_RW]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
          apply add_le_add
          · calc
              _ = 8 * ((M_i : ℝ) * (β / (N : ℝ))) * (β / (N : ℝ)) := by ring
              _ ≤ 8 * ((N_ent : ℝ) * β) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htMi_le (by norm_num)) (by positivity)
              _ = 8 * (N_ent : ℝ) * β * (β / (N : ℝ)) := by ring
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htMi_le) (by norm_num))
        have htime_lip : |TothGreen.kernel ((M_i : ℝ) * (β / (N : ℝ))) (fun k => right ω i h k - left ω i k) -
            TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h) (fun k => right ω i h k - left ω i k)| ≤
            (d : ℝ) * (4 * (β / (N : ℝ))) := by
          have hmid_nn : 0 ≤ ((j i : ℝ) + 1) * β - 2 * h := by
            have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (j i)]
            linarith only [h4h_le_β, hβpos, mul_le_mul_of_nonneg_right this hβpos.le]
          have hlip := abs_kernel_sub_kernel_time_le hmid_nn (zero_le_one.trans htMi_ge1)
            (fun k => right ω i h k - left ω i k)
          have hdiff : |(M_i : ℝ) * (β / (N : ℝ)) - (((j i : ℝ) + 1) * β - 2 * h)| ≤ 2 * (β / (N : ℝ)) := by
            rw [htMi_eq]
            have : ((j i : ℝ) + 1) * β - 2 * ((r_h : ℝ) * (β / (N : ℝ))) -
                (((j i : ℝ) + 1) * β - 2 * h) = 2 * (h - (r_h : ℝ) * (β / (N : ℝ))) := by ring
            rw [this, abs_of_nonneg (by linarith only [hh_disc_le])]
            linarith only [hh_disc_ge]
          calc _ ≤ 2 * (d : ℝ) * |(M_i : ℝ) * (β / (N : ℝ)) - (((j i : ℝ) + 1) * β - 2 * h)| := hlip
            _ ≤ 2 * (d : ℝ) * (2 * (β / (N : ℝ))) := mul_le_mul_of_nonneg_left hdiff (by positivity)
            _ = (d : ℝ) * (4 * (β / (N : ℝ))) := by ring
        have htri2 := abs_sub_le
          (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * M_i)
            (redT (L := L) (right ω i h)) (redT (L := L) (left ω i)))
          (TothGreen.kernel ((M_i : ℝ) * (β / (N : ℝ))) (fun k => right ω i h k - left ω i k))
          (TothGreen.kernel (((j i : ℝ) + 1) * β - 2 * h) (fun k => right ω i h k - left ω i k))
        linarith only [htri2, happrox, herr_le, htime_lip]
      calc ∑ i : Fin r, _ ≤ ∑ _ : Fin r, (err_RW + (d : ℝ) * (4 * (β / (N : ℝ)))) :=
            Finset.sum_le_sum fun i _ => hper_i i
        _ = (r : ℝ) * (err_RW + (d : ℝ) * (4 * (β / (N : ℝ)))) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (err_RW + (d : ℝ) * (4 * (β / (N : ℝ)))) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hrm)
            dsimp only [err_RW]; positivity
        _ = (m : ℝ) * err_RW + (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ))) := by ring
    -- Integrate via `integral_le_of_not_bad` and `integral_comp_disc`
    have hint_le := integral_le_of_not_bad μ (M := 2) (η := (m : ℝ) * err_RW + (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ))))
      (by norm_num) (by dsimp only [err_RW]; positivity) hwend_m hwdisc_m
      (fun ω => by rw [abs_abs]; exact (abs_sub _ _).trans (by linarith only [hwt_abs, hwend_abs ω]))
      (fun ω => by rw [abs_abs]; exact (abs_sub _ _).trans (by linarith only [hwt_abs, hwdisc_abs (disc ω)]))
      Bad hgood
    rw [integral_comp_disc μ disc hdisc_law (fun ωe => |w_disc j ωe - wt j|)] at hint_le
    linarith only [hint_le]
  -- Wait: check if `J_trunc` is empty (covers `N_ent = 0` cleanly too!)
  -- Apply `edgeExp_bandLR_factor` to each `j ∈ J_trunc` and relate to `refMatchMass_L1_approx_kernel`!
  have hfactor_j : ∀ j : Fin r → ℕ,
      (∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * |w_disc j ωe - wt j|) =
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          |(∏ i : Fin r, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j i + 1))
              (vEnd hL hd hN r_h hrh1 (by omega) ωR (redT (L := L) (b i)))
              (uEnd hL hd hN r_h ωL (redT (L := L) (a i)))) - wt j| := by
    intro j
    refine edgeExp_bandLR_factor β (by omega : 2 * r_h ≤ N)
      (fun ωL ωR => |(∏ i : Fin r, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j i + 1))
        (vEnd hL hd hN r_h hrh1 (by omega) ωR (redT (L := L) (b i)))
        (uEnd hL hd hN r_h ωL (redT (L := L) (a i)))) - wt j|) ?_ ?_
    · intro ω₁ ω₂ ωR hag
      congr 2; apply Finset.prod_congr rfl; intro i _; congr 1
      have hQL := Q_L_all_agree hL hd hN r_h {redT (L := L) (a i)} (ω₁ := ω₁) (ω₂ := ω₂)
        (fun e he => by
          obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp he
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ht
          apply hag
          rw [edgeSwOf_layer]
          unfold roundOf
          rw [fwdEndSeq_val hd hN (by omega)]
          exact Nat.div_lt_of_lt_mul (by have := t.isLt; linarith))
      exact hQL.2 _ (Finset.mem_singleton_self _)
    · intro ωL ω₁ ω₂ hag
      congr 2; apply Finset.prod_congr rfl; intro i _; congr 1
      have hQR := Q_R_all_agree hL hd hN r_h hrh1 (by omega) {redT (L := L) (b i)} id (ω₁ := ω₁) (ω₂ := ω₂)
        (fun e he => by
          obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp he
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ht
          apply hag
          rw [edgeSwOf_layer]
          unfold roundOf
          rw [bwdEndSeq_val hd hN hrh1 (by omega)]
          exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * d)).mpr (by
            have := t.isLt; rw [mul_comm]
            have : 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * N := by
              have hsub := Nat.sub_add_cancel (show r_h ≤ N by omega)
              calc 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * ((N - r_h) + r_h) := by ring
                _ = 2 * d * N := by rw [hsub]
            omega))
      exact hQR.2 _ (Finset.mem_singleton_self _)
  -- Reindex `∑ j ∈ J_trunc` to `∑ jA ∈ lapTuples A N_ent`
  have hsum_reindex :
      (∑ j ∈ J_trunc, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          |(∏ i : Fin r, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j i + 1))
              (vEnd hL hd hN r_h hrh1 (by omega) ωR (redT (L := L) (b i)))
              (uEnd hL hd hN r_h ωL (redT (L := L) (a i)))) - wt j|) =
      ∑ jA ∈ lapTuples A N_ent, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          |(∏ x : ↥A, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (jA x))
              (vEnd hL hd hN r_h hrh1 (by omega) ωR (redT (L := L) (φ x.1)))
              (uEnd hL hd hN r_h ωL (redT (L := L) x.1))) -
           ∏ x : ↥A, TothGreen.kernel ((jA x : ℝ) * β) (fun k => φ x.1 k - x.1 k)| := by
    refine Finset.sum_bij (fun j _ => fun x : ↥A => j (eA.symm x) + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_lapTuples]
      have hsum := (Finset.mem_filter.mp hj).2
      refine ⟨fun x => ⟨Nat.succ_pos _, ?_⟩, ?_⟩
      · have hle := (Finset.single_le_sum (f := fun i : Fin r => j i + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (eA.symm x))).trans hsum
        exact hle
      · rw [← eA.sum_comp]; simpa using hsum
    · intro j₁ _ j₂ _ heq
      funext i
      have h1 := congrFun heq (eA i)
      simp only [Equiv.symm_apply_apply] at h1
      omega
    · intro jA hjA
      have ⟨hpos, hsum⟩ := mem_lapTuples.mp hjA
      refine ⟨fun i => jA (eA i) - 1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
        · have ⟨h1, h2⟩ := hpos (eA i); omega
        · have hrew : (∑ i : Fin r, (jA (eA i) - 1 + 1)) = ∑ x : ↥A, jA x := by
            rw [← eA.sum_comp]
            apply Finset.sum_congr rfl; intro i _
            have := (hpos (eA i)).1; omega
          rw [hrew]; exact hsum
      · funext x
        have := (hpos x).1; simp only [Equiv.apply_symm_apply]; omega
    · intro j _
      apply Finset.sum_congr rfl; intro ωL _
      apply Finset.sum_congr rfl; intro ωR _
      congr 2
      rw [hwt_eq]
      congr 1
      · rw [← eA.prod_comp]
        apply Finset.prod_congr rfl; intro i _
        have heAi : (eA i).1 = a i := rfl
        simp only [Equiv.symm_apply_apply, heAi, hφ_a]
      · rw [← eA.prod_comp]
        apply Finset.prod_congr rfl; intro i _
        have heAi : (eA i).1 = a i := rfl
        simp only [Equiv.symm_apply_apply, heAi, hφ_a, Nat.cast_add, Nat.cast_one]
  -- Apply `refMatchMass_L1_approx_kernel`!
  have hA_box : ∀ x ∈ A, x ∈ cubeZ (0 : Fin d → ℤ) R_box := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_cubeZ_zero_iff]; intro k
    have ⟨h1, h2⟩ := mem_cubeZ_zero_iff.mp (ha_init i) k; omega
  have hφ_box : ∀ x ∈ A, φ x ∈ cubeZ (0 : Fin d → ℤ) R_box := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hφ_a, mem_cubeZ_zero_iff]; intro k
    have ⟨h1, h2⟩ := mem_cubeZ_zero_iff.mp (hb_init i) k; omega
  have hL1 := hL1_torus hβ1 A φ hAne hAm N_ent R_box R_disp hA_box hφ_box hRdisp_5
    hLeven hL4 hN hRL_box hL_disp hL_tail r_h hrh1 h4rh hh_disc_ge1 hN_sqrt
  rw [hAcard] at hL1
  have hsqrt_le : Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) ≤ Real.sqrt (h / β) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hh_disc_le hβpos.le)
  have hcard_eq : (lapTuples A N_ent).card = J_trunc.card := by
    refine Finset.card_bij (fun jA _ => fun i : Fin r => jA (eA i) - 1) ?_ ?_ ?_
    · intro jA hjA
      have ⟨hpos, hsum⟩ := mem_lapTuples.mp hjA
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
      · have ⟨h1, h2⟩ := hpos (eA i); omega
      · have hrew : (∑ i : Fin r, (jA (eA i) - 1 + 1)) = ∑ x : ↥A, jA x := by
          rw [← eA.sum_comp]; apply Finset.sum_congr rfl; intro i _; have := (hpos (eA i)).1; omega
        rw [hrew]; exact hsum
    · intro j₁ hj₁ j₂ hj₂ heq
      funext x
      have h1 := congrFun heq (eA.symm x)
      have hp1 := ((mem_lapTuples.mp hj₁).1 x).1
      have hp2 := ((mem_lapTuples.mp hj₂).1 x).1
      simp only [Equiv.apply_symm_apply] at h1; omega
    · intro j hj
      have hsum := (Finset.mem_filter.mp hj).2
      refine ⟨fun x => j (eA.symm x) + 1, ?_, ?_⟩
      · rw [mem_lapTuples]
        refine ⟨fun x => ⟨Nat.succ_pos _, ?_⟩, ?_⟩
        · exact (Finset.single_le_sum (f := fun i : Fin r => j i + 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (eA.symm x))).trans hsum
        · rw [← eA.sum_comp]; simpa using hsum
      · funext i; simp
  -- Combine all bounds!
  have hsum_step : ∑ j ∈ J_trunc, ∫ ω, |wt j - w_end j ω| ∂μ ≤
      (∑ j ∈ J_trunc, ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * |w_disc j ωe - wt j|) +
        (J_trunc.card : ℝ) * (((m : ℝ) * err_RW + (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ)))) +
          4 * (μ Bad).toReal) := by
    calc ∑ j ∈ J_trunc, ∫ ω, |wt j - w_end j ω| ∂μ
        ≤ ∑ j ∈ J_trunc, ((∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * |w_disc j ωe - wt j|) +
            (((m : ℝ) * err_RW + (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ)))) + 4 * (μ Bad).toReal)) :=
          Finset.sum_le_sum fun j hj => by linarith only [hper_j j hj]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hfactor_j] at hsum_step
  rw [hsum_reindex] at hsum_step
  have hmain_le : C_sh * β ^ (-((r : ℝ) * s)) * Real.sqrt (((r_h : ℝ) * (β / (N : ℝ))) / β) ≤
      C_sh * β ^ (-((r : ℝ) * s)) * Real.sqrt (h / β) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hJ_le_MJ : (J_trunc.card : ℝ) ≤ M_J := by dsimp only [M_J]; linarith
  have htot_err : (J_trunc.card : ℝ) * (2 * ((m : ℝ) * err_RW) +
      (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ))) +
      2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) + 4 * (μ Bad).toReal) ≤ ε := by
    have herr_all : 2 * ((m : ℝ) * err_RW) + (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ))) +
        2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) + 4 * (μ Bad).toReal ≤
        ε / M_J := by
      have h1 : 2 * ((m : ℝ) * err_RW) + (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ))) ≤
          2 * ((m : ℝ) * (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) + 4 * (β / (N : ℝ)))) +
          2 * ((m : ℝ) * (d : ℝ) * (4 * Real.exp 1 *
            Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))) := by
        dsimp only [err_RW]
        have : 0 ≤ (m : ℝ) * (d : ℝ) * (4 * (β / (N : ℝ))) := by positivity
        linarith only [this]
      rw [show ε / (8 * M_J) = (ε / M_J) / 8 by ring] at herr_N_term
      rw [show ε / (16 * M_J) = (ε / M_J) / 16 by ring] at herr_L_term hBad_le
      rw [show ε / (4 * M_J) = (ε / M_J) / 4 by ring] at hRdisp_exp
      linarith only [h1, herr_N_term, herr_L_term, hRdisp_exp, hBad_le, show 0 < ε / M_J by positivity]
    calc (J_trunc.card : ℝ) * _ ≤ M_J * (ε / M_J) :=
          mul_le_mul hJ_le_MJ herr_all (by
            have h1 : 0 ≤ err_RW := by dsimp only [err_RW]; positivity
            have h2 : 0 ≤ (μ Bad).toReal := ENNReal.toReal_nonneg
            positivity) hMJ_pos.le
      _ = ε := mul_div_cancel₀ ε hMJ_pos.ne'
  rw [hcard_eq] at hL1
  linarith only [hsum_step, hL1, hmain_le, htot_err]

end
end TothJBE
