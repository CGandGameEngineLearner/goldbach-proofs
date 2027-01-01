import Mathlib
import Conjectures.EdgePublic.HcNilpotentCoadjointFourierCounterexample.HaarLinear

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix Classical

namespace HcNilCoadj

private lemma continuous_finset_sum_aux {X α ι : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) (f : ι → X → α)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have h2 : Continuous (fun x => ∑ j ∈ s, f j x) :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq]; exact h1.add h2

private lemma isLocallyConstant_const_mul {α : Type*} [TopologicalSpace α] (c : ℂ)
    {f : α → ℂ} (hf : IsLocallyConstant f) : IsLocallyConstant (fun x => c * f x) :=
  (IsLocallyConstant.const c).mul hf

lemma isLocallyConstant_indicator_of_isClopen {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsClopen S) :
    IsLocallyConstant (S.indicator (fun _ => (1 : ℂ))) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x ∈ S
  · exact ⟨S, hS.isOpen, hx, fun y hy => by rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]⟩
  · exact ⟨Sᶜ, hS.isClosed.isOpen_compl, hx, fun y hy => by
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩

lemma psi_zero {F : Type} [AddZeroClass F] {ψ : F → ℂ} (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) : ψ 0 = 1 := by
  have h := hadd 0 0
  rw [add_zero] at h
  have hne : ψ 0 ≠ 0 := by intro h0; have := hunit 0; simp [h0] at this
  exact mul_left_cancel₀ hne (by simpa using h.symm)

lemma psi_neg {F : Type} [AddGroup F] {ψ : F → ℂ} (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (x : F) : ψ (-x) = (ψ x)⁻¹ := by
  have h := hadd x (-x)
  rw [add_neg_cancel, psi_zero hunit hadd] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma psi_nsmul {F : Type} [AddMonoid F] {ψ : F → ℂ} (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (n : ℕ) (x : F) : ψ (n • x) = (ψ x) ^ n := by
  induction n with
  | zero => simp [psi_zero hunit hadd]
  | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]

section CharacterOnField

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

private lemma eq_one_of_unit_pow_dist_lt_one {z : ℂ} (hz : ‖z‖ = 1)
    (hlt : ∀ n : ℕ, ‖z ^ n - 1‖ < 1) : z = 1 := by
  by_contra hne
  have hre : ∀ n : ℕ, (1 / 2 : ℝ) < (z ^ n).re := by
    intro n
    have h1 : ‖z ^ n - 1‖ ^ 2 < 1 := by nlinarith [hlt n, norm_nonneg (z ^ n - 1)]
    have hnorm : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hsq : ‖z ^ n - 1‖ ^ 2 = 2 - 2 * (z ^ n).re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hnsq : (z ^ n).re * (z ^ n).re + (z ^ n).im * (z ^ n).im = 1 := by
        have := congr_arg (fun t : ℝ => t ^ 2) hnorm
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        simpa using this
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      linarith
    linarith
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ‖z - 1‖)
  let S : ℂ := ∑ k ∈ Finset.range N, z ^ k
  have hS_re : (N : ℝ) / 2 ≤ S.re := by
    have hsum : S.re = ∑ k ∈ Finset.range N, (z ^ k).re := by
      simp [S, Complex.re_sum]
    rw [hsum]
    have hle : ∑ _ ∈ Finset.range N, (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range N, (z ^ k).re :=
      Finset.sum_le_sum fun k _ => (hre k).le
    simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hle
  have hS_norm_ge : (N : ℝ) / 2 ≤ ‖S‖ := hS_re.trans (Complex.re_le_norm S)
  have hgeom : S * (z - 1) = z ^ N - 1 := by
    have := geom_sum_mul z N
    simpa [S] using this
  have hS_norm_le : ‖S‖ ≤ 2 / ‖z - 1‖ := by
    rw [le_div_iff₀ hpos, ← norm_mul, hgeom]
    have h1 : ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    rw [norm_pow, hz, one_pow, norm_one] at h1
    linarith
  have hbad : (N : ℝ) / 2 ≤ 2 / ‖z - 1‖ := hS_norm_ge.trans hS_norm_le
  have h4 : 4 / ‖z - 1‖ = 2 * (2 / ‖z - 1‖) := by ring
  linarith

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma psi_ball_trivial {ψ : F → ℂ} (hcont : Continuous ψ)
    (hunit : ∀ x, ‖ψ x‖ = 1) (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : F, ‖x‖ ≤ δ → ψ x = 1 := by
  have h0 : ψ 0 = 1 := psi_zero hunit hadd
  have hopen : IsOpen (ψ ⁻¹' Metric.ball (1 : ℂ) 1) := Metric.isOpen_ball.preimage hcont
  have hmem : (0 : F) ∈ ψ ⁻¹' Metric.ball (1 : ℂ) 1 := by
    simp [Set.mem_preimage, h0, Metric.mem_ball_self zero_lt_one]
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  refine ⟨r / 2, half_pos hr, fun x hx => ?_⟩
  apply eq_one_of_unit_pow_dist_lt_one (hunit x)
  intro n
  rw [← psi_nsmul hunit hadd n x]
  have hnx : ‖n • x‖ ≤ r / 2 := by
    induction n with
    | zero => simp [(half_pos hr).le]
    | succ n ih =>
      rw [succ_nsmul]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih hx)
  have hball : n • x ∈ Metric.ball (0 : F) r := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h1 := hsub hball
  simpa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using h1

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma psi_isLocallyConstant {ψ : F → ℂ} (hcont : Continuous ψ)
    (hunit : ∀ x, ‖ψ x‖ = 1) (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) :
    IsLocallyConstant ψ := by
  obtain ⟨δ, hδ, htriv⟩ := psi_ball_trivial hcont hunit hadd
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hδ) fun y hy => ?_
  have hle : ‖y - x‖ ≤ δ := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le
  have h1 : y = x + (y - x) := by abel
  rw [h1, hadd, htriv (y - x) hle, mul_one]

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma psi_exists_conductor {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    {ψ : F → ℂ} (hcont : Continuous ψ) (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (hnontriv : ∃ x, ψ x ≠ 1) :
    ∃ k₀ : ℤ, (∀ w : F, ‖w‖ ≤ ‖π‖ ^ k₀ → ψ w = 1) ∧
      (∃ w₀ : F, ‖w₀‖ = ‖π‖ ^ (k₀ - 1) ∧ ψ w₀ ≠ 1) := by
  have hπpos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπlt1 : ‖π‖ < 1 := by
    rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨δ, hδ, htriv⟩ := psi_ball_trivial hcont hunit hadd
  obtain ⟨x₀, hx₀⟩ := hnontriv
  have hx₀_ne : x₀ ≠ 0 := by intro h0; subst h0; exact hx₀ (psi_zero hunit hadd)
  obtain ⟨k_bad, hk_bad⟩ := hval x₀ hx₀_ne
  obtain ⟨m_good, hm_good⟩ := exists_pow_lt_of_lt_one hδ hπlt1
  let P : ℕ → Prop := fun n => ∀ w : F, ‖w‖ ≤ ‖π‖ ^ (k_bad + (n : ℤ)) → ψ w = 1
  have hex : ∃ n : ℕ, P n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (m_good - k_bad)
    refine ⟨n, fun w hw => htriv w ?_⟩
    have hle : (m_good : ℤ) ≤ k_bad + (n : ℤ) := by omega
    have hpow : ‖π‖ ^ (k_bad + (n : ℤ)) ≤ ‖π‖ ^ (m_good : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ hπpos hπlt1.le hle
    exact hw.trans (hpow.trans (by simpa using hm_good.le))
  let n0 : ℕ := Nat.find hex
  have hn0 : P n0 := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra h0
    have hn0_eq : n0 = 0 := by omega
    have h1 := hn0 x₀ (by rw [hn0_eq]; simp [hk_bad])
    exact hx₀ h1
  have hprev : ¬ P (n0 - 1) := Nat.find_min hex (by omega)
  simp only [P, not_forall] at hprev
  obtain ⟨w₀, hw₀_le, hw₀_ne1⟩ := hprev
  let k₀ : ℤ := k_bad + (n0 : ℤ)
  have hkprev : k_bad + ((n0 - 1 : ℕ) : ℤ) = k₀ - 1 := by omega
  rw [hkprev] at hw₀_le
  have hw₀_ne : w₀ ≠ 0 := by intro h0; subst h0; exact hw₀_ne1 (psi_zero hunit hadd)
  obtain ⟨m, hm⟩ := hval w₀ hw₀_ne
  have hm_ge : k₀ - 1 ≤ m := by
    by_contra hlt
    have hm_lt : m < k₀ - 1 := lt_of_not_ge hlt
    have hgt : ‖π‖ ^ (k₀ - 1) < ‖π‖ ^ m :=
      zpow_lt_zpow_right_of_lt_one₀ hπpos hπlt1 hm_lt
    linarith
  have hm_lt : m < k₀ := by
    by_contra hge
    have hm_ge' : k₀ ≤ m := le_of_not_gt hge
    have hle : ‖w₀‖ ≤ ‖π‖ ^ k₀ := by
      rw [hm]; exact zpow_le_zpow_right_of_le_one₀ hπpos hπlt1.le hm_ge'
    exact hw₀_ne1 (hn0 w₀ hle)
  have hm_eq : m = k₀ - 1 := by omega
  exact ⟨k₀, hn0, w₀, hm_eq ▸ hm, hw₀_ne1⟩

lemma addHaar_closedBall_zpow {π : F} (hπ0 : π ≠ 0) (m : ℤ) :
    (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m)) =
      (((modF (Units.mk0 π hπ0)) ^ m : ℝ≥0) : ℝ≥0∞) *
        (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) := by
  let πu : Fˣ := Units.mk0 π hπ0
  have hmod_pow : ∀ k : ℕ, modF (πu ^ k) = (modF πu) ^ k := by
    intro k
    induction k with
    | zero => simp [modF_one]
    | succ k ih => rw [pow_succ, modF_mul, ih, pow_succ]
  have hmod_zpow : ∀ z : ℤ, modF (πu ^ z) = (modF πu) ^ z := by
    intro z
    cases z with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, hmod_pow n]
    | negSucc n =>
      rw [zpow_negSucc, modF_inv, zpow_negSucc, hmod_pow (n + 1)]
  have hpre : (fun x : F => (↑(πu ^ m)⁻¹ : F) * x) ⁻¹' Metric.closedBall (0 : F) 1 =
      Metric.closedBall (0 : F) (‖π‖ ^ m) := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul]
    have hnorm_inv : ‖(↑(πu ^ m)⁻¹ : F)‖ = (‖π‖ ^ m)⁻¹ := by
      have h1 : ((πu ^ m : Fˣ) : F) = π ^ m := by
        rw [Units.val_zpow_eq_zpow_val]; rfl
      have h3 : ((πu ^ m : Fˣ) : F) * (↑(πu ^ m)⁻¹ : F) = 1 := Units.mul_inv (πu ^ m)
      have h4 := congr_arg norm h3
      rw [norm_mul, norm_one, h1, norm_zpow] at h4
      exact eq_inv_of_mul_eq_one_right h4
    rw [hnorm_inv, inv_mul_le_iff₀ (zpow_pos (norm_pos_iff.mpr hπ0) m), mul_one]
  have hm : Measurable (fun x : F => (↑(πu ^ m)⁻¹ : F) * x) := (continuous_const.mul continuous_id).measurable
  have hmap := congr_arg (fun μ : Measure F => μ (Metric.closedBall (0 : F) 1)) (map_mul_inv_addHaar (πu ^ m))
  rw [Measure.map_apply hm Metric.isClosed_closedBall.measurableSet, hpre,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hmod_zpow m] at hmap
  exact hmap

omit [SecondCountableTopology F] in
lemma integral_psi_closedBall {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    {ψ : F → ℂ} (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
    {k₀ : ℤ} (hgood : ∀ w : F, ‖w‖ ≤ ‖π‖ ^ k₀ → ψ w = 1)
    {w₀ : F} (hw₀_norm : ‖w₀‖ = ‖π‖ ^ (k₀ - 1)) (hw₀_ne : ψ w₀ ≠ 1)
    (m : ℤ) (u : F) :
    (∫ t in Metric.closedBall (0 : F) (‖π‖ ^ m), ψ (u * t) ∂(Measure.addHaar : Measure F)) =
      if ‖u‖ ≤ ‖π‖ ^ (k₀ - m) then
        (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ)
      else 0 := by
  have hπpos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπlt1 : ‖π‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  let B : Set F := Metric.closedBall (0 : F) (‖π‖ ^ m)
  by_cases hu : ‖u‖ ≤ ‖π‖ ^ (k₀ - m)
  · simp only [hu, ↓reduceIte]
    have hconst : ∀ t ∈ B, ψ (u * t) = 1 := fun t ht => by
      apply hgood
      rw [norm_mul]
      have ht' : ‖t‖ ≤ ‖π‖ ^ m := by simpa [B, Metric.mem_closedBall, dist_zero_right] using ht
      have h1 : ‖u‖ * ‖t‖ ≤ ‖π‖ ^ (k₀ - m) * ‖π‖ ^ m :=
        mul_le_mul hu ht' (norm_nonneg t) (zpow_nonneg hπpos.le _)
      rwa [← zpow_add₀ hπpos.ne', sub_add_cancel] at h1
    rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hconst, setIntegral_const]
    simp [Measure.real]
  · simp only [hu, ↓reduceIte]
    have hu_gt : ‖π‖ ^ (k₀ - m) < ‖u‖ := lt_of_not_ge hu
    have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hu_gt; linarith [zpow_pos hπpos (k₀ - m)]
    obtain ⟨ku, hku⟩ := hval u hu0
    have hku_lt : ku < k₀ - m := by
      by_contra hge
      have hle : ‖u‖ ≤ ‖π‖ ^ (k₀ - m) := by
        rw [hku]; exact zpow_le_zpow_right_of_le_one₀ hπpos hπlt1.le (le_of_not_gt hge)
      exact not_lt_of_ge hle hu_gt
    let t₀ : F := u⁻¹ * w₀
    have ht₀_mem : t₀ ∈ B := by
      simp only [B, Metric.mem_closedBall, dist_zero_right, t₀, norm_mul, norm_inv, hku, hw₀_norm]
      rw [← zpow_neg, ← zpow_add₀ hπpos.ne']
      exact zpow_le_zpow_right_of_le_one₀ hπpos hπlt1.le (by omega)
    have hshift : (fun t : F => t₀ + t) ⁻¹' B = B := by
      ext t
      simp only [Set.mem_preimage, B, Metric.mem_closedBall, dist_zero_right]
      have ht₀_le : ‖t₀‖ ≤ ‖π‖ ^ m := by simpa [B, Metric.mem_closedBall, dist_zero_right] using ht₀_mem
      constructor
      · intro h
        have ht : t = (t₀ + t) + (-t₀) := by abel
        rw [ht]
        exact (IsUltrametricDist.norm_add_le_max (t₀ + t) (-t₀)).trans
          (max_le h (by rwa [norm_neg]))
      · intro h
        exact (IsUltrametricDist.norm_add_le_max t₀ t).trans (max_le ht₀_le h)
    have hI : (∫ t in B, ψ (u * t) ∂(Measure.addHaar : Measure F)) =
        ψ w₀ * (∫ t in B, ψ (u * t) ∂(Measure.addHaar : Measure F)) := by
      have h1 : (∫ t in B, ψ (u * t) ∂(Measure.addHaar : Measure F)) =
          ∫ t in B, ψ (u * (t₀ + t)) ∂(Measure.addHaar : Measure F) := by
        rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
          ← integral_indicator Metric.isClosed_closedBall.measurableSet]
        have htr := integral_add_left_eq_self (fun t : F => B.indicator (fun s => ψ (u * s)) t)
          (μ := (Measure.addHaar : Measure F)) t₀
        rw [← htr]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        have hmem_iff : t₀ + t ∈ B ↔ t ∈ B := by
          have := Set.ext_iff.mp hshift t; simpa using this
        by_cases ht : t ∈ B
        · rw [Set.indicator_of_mem (hmem_iff.mpr ht), Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (fun h => ht (hmem_iff.mp h)), Set.indicator_of_notMem ht]
      conv_lhs => rw [h1]
      have h2 : ∀ t : F, ψ (u * (t₀ + t)) = ψ w₀ * ψ (u * t) := fun t => by
        rw [mul_add, hadd, show u * t₀ = w₀ by simp [t₀, hu0]]
      simp_rw [h2, integral_const_mul]
    have h0 : (ψ w₀ - 1) * (∫ t in B, ψ (u * t) ∂(Measure.addHaar : Measure F)) = 0 := by
      linear_combination -hI
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hw₀_ne)

end CharacterOnField

section PiFourier

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- Product Haar measure on `ι → F`. -/
noncomputable abbrev nuPi (ι : Type*) [Fintype ι] : Measure (ι → F) :=
  Measure.pi fun _ : ι => (Measure.addHaar : Measure F)

/-- Closed ball of radius `‖π‖^m` in `ι → F`. -/
noncomputable def ballPi {ι : Type*} (π : F) (m : ℤ) : Set (ι → F) :=
  Set.univ.pi (fun _ : ι => Metric.closedBall (0 : F) (‖π‖ ^ m))

omit [IsUltrametricDist F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma isCompact_ballPi {ι : Type*} [Fintype ι] (π : F) (m : ℤ) :
    IsCompact (ballPi (ι := ι) π m) :=
  isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) (‖π‖ ^ m)

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma isOpen_ballPi {ι : Type*} [Fintype ι] {π : F} (hπ0 : π ≠ 0) (m : ℤ) :
    IsOpen (ballPi (ι := ι) π m) := by
  have hpos : (‖π‖ ^ m) ≠ 0 := (zpow_pos (norm_pos_iff.mpr hπ0) m).ne'
  exact isOpen_set_pi Set.finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall (0 : F) hpos

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma ballPi_sum_mem {ι : Type*} {π : F} {m : ℤ} {x y : ι → F}
    (hx : x ∈ ballPi π m) (hy : y ∈ ballPi π m) : x + y ∈ ballPi π m := by
  intro p _
  simp only [Pi.add_apply, Metric.mem_closedBall, dist_zero_right]
  have hx' : ‖x p‖ ≤ ‖π‖ ^ m := by simpa [Metric.mem_closedBall, dist_zero_right] using hx p (Set.mem_univ p)
  have hy' : ‖y p‖ ≤ ‖π‖ ^ m := by simpa [Metric.mem_closedBall, dist_zero_right] using hy p (Set.mem_univ p)
  exact (IsUltrametricDist.norm_add_le_max (x p) (y p)).trans (max_le hx' hy')

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma ballPi_neg_mem {ι : Type*} {π : F} {m : ℤ} {x : ι → F}
    (hx : x ∈ ballPi π m) : -x ∈ ballPi π m := by
  intro p _
  simpa [Pi.neg_apply, Metric.mem_closedBall, dist_zero_right, norm_neg] using hx p (Set.mem_univ p)

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma ballPi_sub_mem {ι : Type*} {π : F} {m : ℤ} {x y : ι → F}
    (hx : x ∈ ballPi π m) (hy : y ∈ ballPi π m) : x - y ∈ ballPi π m := by
  rw [sub_eq_add_neg]; exact ballPi_sum_mem hx (ballPi_neg_mem hy)

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma ballPi_zero_mem {ι : Type*} {π : F} (hπ0 : π ≠ 0) (m : ℤ) :
    (0 : ι → F) ∈ ballPi π m := fun _ _ => by
  simp [Metric.mem_closedBall, (zpow_pos (norm_pos_iff.mpr hπ0) m).le]

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] in
lemma ballPi_mono {ι : Type*} {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) : ballPi (ι := ι) π m₂ ⊆ ballPi (ι := ι) π m₁ := by
  have hπpos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπlt1 : ‖π‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  intro x hx p hp
  have h1 : ‖x p‖ ≤ ‖π‖ ^ m₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx p hp
  have h2 : ‖π‖ ^ m₂ ≤ ‖π‖ ^ m₁ := zpow_le_zpow_right_of_le_one₀ hπpos hπlt1.le hm
  simpa [Metric.mem_closedBall, dist_zero_right] using h1.trans h2

/-- Product integral factorization on `Measure.pi` over a `Fintype`. -/
private lemma integral_pi_prod_fin : ∀ (n : ℕ) (g : Fin n → F → ℂ),
    (∀ i, Integrable (g i) (Measure.addHaar : Measure F)) →
    (∫ y : Fin n → F, (∏ i : Fin n, g i (y i)) ∂(nuPi (F := F) (Fin n))) =
      ∏ i : Fin n, (∫ t : F, g i t ∂(Measure.addHaar : Measure F))
  | 0, _, _ => by
    have h1 : (nuPi (F := F) (Fin 0)) Set.univ = 1 := by simp [nuPi]
    have : IsProbabilityMeasure (nuPi (F := F) (Fin 0)) := ⟨h1⟩
    simp
  | n + 1, g, hg => by
    let e : (Fin (n + 1) → F) ≃ᵐ F × (Fin n → F) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => F) 0
    have hmp : MeasurePreserving e (nuPi (F := F) (Fin (n + 1)))
        ((Measure.addHaar : Measure F).prod (nuPi (F := F) (Fin n))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (Measure.addHaar : Measure F)) 0
    have hcomp : ∀ y : Fin (n + 1) → F,
        (∏ i : Fin (n + 1), g i (y i)) =
        (fun p : F × (Fin n → F) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)) (e y) := fun y => by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hcomp]
    have hI := hmp.integral_comp' (g := fun p : F × (Fin n → F) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j))
    rw [hI, integral_prod_mul (g 0) (fun v : Fin n → F => ∏ j : Fin n, g j.succ (v j)),
      integral_pi_prod_fin n (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

lemma integral_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → F → ℂ)
    (hg : ∀ i, Integrable (g i) (Measure.addHaar : Measure F)) :
    (∫ y : ι → F, (∏ i : ι, g i (y i)) ∂(nuPi (F := F) ι)) =
      ∏ i : ι, (∫ t : F, g i t ∂(Measure.addHaar : Measure F)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E : (Fin (Fintype.card ι) → F) ≃ᵐ (ι → F) := MeasurableEquiv.piCongrLeft (fun _ => F) e
  have hmp : MeasurePreserving E (nuPi (F := F) (Fin (Fintype.card ι))) (nuPi (F := F) ι) :=
    measurePreserving_piCongrLeft (fun _ => (Measure.addHaar : Measure F)) e
  rw [← hmp.integral_comp']
  have hfn : ∀ v : Fin (Fintype.card ι) → F,
      (∏ i : ι, g i (E v i)) = ∏ k : Fin (Fintype.card ι), g (e k) (v k) := fun v => by
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hE : E v (e k) = v k := by
      change (Equiv.piCongrLeft (fun _ => F) e) v (e k) = v k
      exact Equiv.piCongrLeft_apply_apply (fun _ => F) e v k
    rw [hE]
  simp_rw [hfn]
  rw [integral_pi_prod_fin (Fintype.card ι) (fun k => g (e k)) (fun k => hg (e k)),
    Equiv.prod_comp e (fun i => ∫ t : F, g i t ∂(Measure.addHaar : Measure F))]

omit [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
/-- Every locally constant compactly supported function on `ι → F` is a finite sum of
constant multiples of indicators of pairwise disjoint cosets of `ballPi π m`. -/
lemma lc_cs_eq_finset_sum_ballPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    {φ : (ι → F) → ℂ} (hlc : IsLocallyConstant φ) (hcs : HasCompactSupport φ) :
    ∃ (m : ℤ) (S : Finset (ι → F)),
      (∀ y : ι → F, φ y = ∑ a ∈ S,
        φ a * ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y) := by
  have hπpos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπ0 : π ≠ 0 := norm_pos_iff.mp hπpos
  have hπlt1 : ‖π‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  have hloc : ∀ x : ι → F, ∃ m : ℤ, ∀ y ∈ (fun z => x + z) '' ballPi π m, φ y = φ x := by
    intro x
    have hopen : IsOpen (φ ⁻¹' {φ x}) := hlc {φ x}
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x rfl
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr hπlt1
    refine ⟨(m : ℤ), fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hy
    have hdist : dist (x + z) x < r := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have hle : ‖z‖ ≤ ‖π‖ ^ m := by
        rw [pi_norm_le_iff_of_nonneg (pow_nonneg hπpos.le m)]
        intro i
        simpa [Metric.mem_closedBall, dist_zero_right] using hz i (Set.mem_univ i)
      exact lt_of_le_of_lt hle hm
    exact hsub hdist
  choose m_of hm_of using hloc
  let U : (ι → F) → Set (ι → F) := fun x => (fun z => x + z) '' ballPi π (m_of x)
  have hU_open : ∀ x, IsOpen (U x) := fun x =>
    (Homeomorph.addLeft x).isOpenMap _ (isOpen_ballPi hπ0 (m_of x))
  have hcov : tsupport φ ⊆ ⋃ x ∈ tsupport φ, U x := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, ⟨0, ballPi_zero_mem hπ0 _, add_zero x⟩⟩
  obtain ⟨T₀s, hT₀s_sub, hT₀s_fin, hT₀s_cov⟩ :=
    hcs.elim_finite_subcover_image (fun x _ => hU_open x) hcov
  let T₀ : Finset (ι → F) := hT₀s_fin.toFinset
  have hT₀_cov : tsupport φ ⊆ ⋃ x ∈ T₀, U x := fun y hy => by
    obtain ⟨x, hxT, hyx⟩ := Set.mem_iUnion₂.mp (hT₀s_cov hy)
    exact Set.mem_iUnion₂.mpr ⟨x, hT₀s_fin.mem_toFinset.mpr hxT, hyx⟩
  by_cases hne : T₀.Nonempty
  · let m : ℤ := T₀.sup' hne m_of
    let V : (ι → F) → Set (ι → F) := fun a => (fun z => a + z) '' ballPi π m
    have hV_open : ∀ a, IsOpen (V a) := fun a =>
      (Homeomorph.addLeft a).isOpenMap _ (isOpen_ballPi hπ0 m)
    have hV_cov : tsupport φ ⊆ ⋃ a ∈ tsupport φ, V a := fun a ha =>
      Set.mem_iUnion₂.mpr ⟨a, ha, ⟨0, ballPi_zero_mem hπ0 _, add_zero a⟩⟩
    obtain ⟨S₀s, hS₀s_sub, hS₀s_fin, hS₀s_cov⟩ :=
      hcs.elim_finite_subcover_image (fun a _ => hV_open a) hV_cov
    let S₀ : Finset (ι → F) := hS₀s_fin.toFinset
    have hS₀_sub : ∀ a ∈ S₀, a ∈ tsupport φ := fun a ha =>
      hS₀s_sub (hS₀s_fin.mem_toFinset.mp ha)
    have hS₀_cov : tsupport φ ⊆ ⋃ a ∈ S₀, V a := fun y hy => by
      obtain ⟨a, haS, hya⟩ := Set.mem_iUnion₂.mp (hS₀s_cov hy)
      exact Set.mem_iUnion₂.mpr ⟨a, hS₀s_fin.mem_toFinset.mpr haS, hya⟩
    have hS₀_const : ∀ a ∈ S₀, ∀ z ∈ ballPi π m, φ (a + z) = φ a := by
      intro a ha z hz
      have ha_supp : a ∈ tsupport φ := hS₀_sub a ha
      obtain ⟨x, hxT, hax⟩ := Set.mem_iUnion₂.mp (hT₀_cov ha_supp)
      obtain ⟨z₀, hz₀, hax_eq⟩ := hax
      have hm_le : m_of x ≤ m := Finset.le_sup' m_of hxT
      have hz' : z ∈ ballPi π (m_of x) := ballPi_mono hq hπ hm_le hz
      have h1 : φ a = φ x := hm_of x a ⟨z₀, hz₀, hax_eq⟩
      have h2 : φ (a + z) = φ x := by
        refine hm_of x (a + z) ⟨z₀ + z, ballPi_sum_mem hz₀ hz', ?_⟩
        change x + (z₀ + z) = a + z
        rw [← add_assoc, show x + z₀ = a from hax_eq]
      exact h2.trans h1.symm
    have hdedup : ∀ Fset : Finset (ι → F),
        ∃ S : Finset (ι → F), S ⊆ Fset ∧
          (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (V a) (V b)) ∧
          (⋃ a ∈ Fset, V a) ⊆ (⋃ a ∈ S, V a) := by
      intro Fset
      induction Fset using Finset.induction_on with
      | empty => exact ⟨∅, Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
      | @insert x Fset hxF ih =>
        obtain ⟨S, hSF, hSdisj, hScov⟩ := ih
        by_cases hhit : ∃ a ∈ S, x - a ∈ ballPi π m
        · obtain ⟨a, haS, hxa⟩ := hhit
          refine ⟨S, hSF.trans (Finset.subset_insert x Fset), hSdisj, ?_⟩
          intro y hy
          obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
          rcases Finset.mem_insert.mp hb with hbx | hbF
          · rw [hbx] at hyb
            obtain ⟨z, hz, rfl⟩ := hyb
            refine Set.mem_iUnion₂.mpr ⟨a, haS, (x - a) + z, ballPi_sum_mem hxa hz, ?_⟩
            abel
          · exact hScov (Set.mem_iUnion₂.mpr ⟨b, hbF, hyb⟩)
        · push Not at hhit
          have hdisj_x : ∀ a ∈ S, Disjoint (V x) (V a) := by
            intro a haS
            rw [Set.disjoint_left]
            rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
            have hxa : x - a = z₂ - z₁ := by
              have h1 : x + z₁ = a + z₂ := heq.symm
              calc x - a = (x + z₁) - a - z₁ := by abel
                _ = (a + z₂) - a - z₁ := by rw [h1]
                _ = z₂ - z₁ := by abel
            exact hhit a haS (hxa ▸ ballPi_sub_mem hz₂ hz₁)
          refine ⟨insert x S, Finset.insert_subset_insert x hSF, ?_, ?_⟩
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with hax | haS <;>
              rcases Finset.mem_insert.mp hb with hbx | hbS
            · exact absurd (hax.trans hbx.symm) hab
            · rw [hax]; exact hdisj_x b hbS
            · rw [hbx]; exact (hdisj_x a haS).symm
            · exact hSdisj a haS b hbS hab
          · intro y hy
            obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
            rcases Finset.mem_insert.mp hb with hbx | hbF
            · rw [hbx] at hyb
              exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_insert_self _ _, hyb⟩
            · obtain ⟨a, haS, hya⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_iUnion₂.mpr ⟨b, hbF, hyb⟩))
              exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_of_mem haS, hya⟩
    obtain ⟨S, hSS₀, hSdisj, hScov⟩ := hdedup S₀
    refine ⟨m, S, fun y => ?_⟩
    by_cases hy : ∃ a ∈ S, y ∈ V a
    · obtain ⟨a₀, ha₀S, hya₀⟩ := hy
      obtain ⟨z₀, hz₀, rfl⟩ := hya₀
      have ha₀_mem : a₀ + z₀ ∈ (fun z => a₀ + z) '' ballPi π m := ⟨z₀, hz₀, rfl⟩
      rw [Finset.sum_eq_single a₀]
      · rw [Set.indicator_of_mem ha₀_mem, mul_one]
        exact hS₀_const a₀ (hSS₀ ha₀S) z₀ hz₀
      · intro b hbS hba
        have hnot : a₀ + z₀ ∉ V b := fun h =>
          Set.disjoint_left.mp (hSdisj a₀ ha₀S b hbS hba.symm) ha₀_mem h
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · intro hnot; exact absurd ha₀S hnot
    · push Not at hy
      have hynot : y ∉ tsupport φ := fun h => by
        obtain ⟨a, haS, hya⟩ := Set.mem_iUnion₂.mp (hScov (hS₀_cov h))
        exact hy a haS hya
      rw [image_eq_zero_of_notMem_tsupport hynot]
      symm
      refine Finset.sum_eq_zero fun a haS => ?_
      rw [Set.indicator_of_notMem (hy a haS), mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ∅, fun y => ?_⟩
    simp only [Finset.sum_empty]
    have hynot : y ∉ tsupport φ := fun h => by
      have h1 := hT₀_cov h
      simp [hne] at h1
    exact image_eq_zero_of_notMem_tsupport hynot

/-- Standard dot product on `ι → F`. -/
def dotPi {ι : Type*} [Fintype ι] (x y : ι → F) : F := ∑ i : ι, x i * y i

/-- Fourier transform on `ι → F` with respect to `nuPi` and additive character `ψ`. -/
noncomputable def ftPi {ι : Type*} [Fintype ι] (ψ : F → ℂ) (φ : (ι → F) → ℂ) (x : ι → F) : ℂ :=
  ∫ y : ι → F, φ y * ψ (dotPi x y) ∂(nuPi (F := F) ι)

/-- Inverse Fourier transform on `ι → F` with respect to `nuPi` and `ψ`. -/
noncomputable def ftPiInv {ι : Type*} [Fintype ι] (ψ : F → ℂ) (f : (ι → F) → ℂ) (y : ι → F) : ℂ :=
  ftPi (fun t => ψ (-t)) f y

lemma isAddLeftInvariant_nuPi (ι : Type*) [Fintype ι] :
    (nuPi (F := F) ι).IsAddLeftInvariant := by
  refine ⟨fun a => ?_⟩
  have hma : Measurable (fun x : ι → F => a + x) := (continuous_const.add continuous_id).measurable
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hma (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : ι → F => a + x) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : ι => (fun t : F => a i + t) ⁻¹' s i) := by
    ext x; simp [Set.mem_pi]
  rw [hpre, nuPi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : Measurable (fun t : F => a i + t) := (continuous_const.add continuous_id).measurable
  rw [← Measure.map_apply hmi (hs i), map_add_left_eq_self]

lemma isAddHaarMeasure_nuPi (ι : Type*) [Fintype ι] :
    (nuPi (F := F) ι).IsAddHaarMeasure := by
  have := isAddLeftInvariant_nuPi (F := F) ι
  exact Measure.IsAddHaarMeasure.mk

lemma ftPi_coset_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    {ψ : F → ℂ} (hcont : Continuous ψ) (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
    {k₀ : ℤ} (hgood : ∀ w : F, ‖w‖ ≤ ‖π‖ ^ k₀ → ψ w = 1)
    {w₀ : F} (hw₀_norm : ‖w₀‖ = ‖π‖ ^ (k₀ - 1)) (hw₀_ne : ψ w₀ ≠ 1)
    (m : ℤ) (a x : ι → F) :
    ftPi ψ (fun y => ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y) x =
      ψ (dotPi x a) *
        (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι *
        (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x := by
  have := isAddLeftInvariant_nuPi (F := F) ι
  have htr := integral_add_left_eq_self
    (fun y : ι → F => ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y * ψ (dotPi x y))
    (μ := nuPi (F := F) ι) a
  rw [ftPi, ← htr]
  have hpsi_sum : ∀ (S : Finset ι) (g : ι → F), ψ (∑ i ∈ S, g i) = ∏ i ∈ S, ψ (g i) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp [psi_zero hunit hadd]
    | @insert i S hi ih => rw [Finset.sum_insert hi, hadd, ih, Finset.prod_insert hi]
  have hfn : ∀ z : ι → F,
      ((fun w => a + w) '' ballPi π m).indicator (fun _ => (1 : ℂ)) (a + z) * ψ (dotPi x (a + z)) =
      ψ (dotPi x a) * ∏ i : ι, (Metric.closedBall (0 : F) (‖π‖ ^ m)).indicator (fun t => ψ (x i * t)) (z i) := by
    intro z
    have hdot : dotPi x (a + z) = dotPi x a + dotPi x z := by
      simp only [dotPi, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hdot, hadd]
    have hmem_iff : a + z ∈ (fun w => a + w) '' ballPi π m ↔ z ∈ ballPi π m := by
      constructor
      · rintro ⟨w, hw, heq⟩; have : w = z := add_left_cancel heq; exact this ▸ hw
      · intro hz; exact ⟨z, hz, rfl⟩
    by_cases hz : z ∈ ballPi π m
    · rw [Set.indicator_of_mem (hmem_iff.mpr hz), one_mul]
      congr 1
      rw [dotPi, hpsi_sum Finset.univ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem (fun h => hz (hmem_iff.mp h)), zero_mul]
      symm
      rw [mul_eq_zero]
      right
      have hex : ∃ i : ι, z i ∉ Metric.closedBall (0 : F) (‖π‖ ^ m) := by
        by_contra hall
        push Not at hall
        exact hz fun i _ => hall i
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Set.indicator_of_notMem hi₀]
  simp_rw [hfn, integral_const_mul]
  have hint : ∀ i : ι, Integrable
      ((Metric.closedBall (0 : F) (‖π‖ ^ m)).indicator (fun t => ψ (x i * t)))
      (Measure.addHaar : Measure F) := fun i => by
    have hcont_i : Continuous (fun t : F => ψ (x i * t)) :=
      hcont.comp (continuous_const.mul continuous_id)
    exact (hcont_i.continuousOn.integrableOn_compact (isCompact_closedBall (0 : F) (‖π‖ ^ m))).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  rw [integral_pi_prod _ hint]
  have hprod : ∏ i : ι, (∫ t : F, (Metric.closedBall (0 : F) (‖π‖ ^ m)).indicator (fun s => ψ (x i * s)) t
        ∂(Measure.addHaar : Measure F)) =
      (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι *
        (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x := by
    have hterm : ∀ i : ι, (∫ t : F, (Metric.closedBall (0 : F) (‖π‖ ^ m)).indicator (fun s => ψ (x i * s)) t
          ∂(Measure.addHaar : Measure F)) =
        if ‖x i‖ ≤ ‖π‖ ^ (k₀ - m) then
          (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ)
        else 0 := fun i => by
      rw [integral_indicator Metric.isClosed_closedBall.measurableSet]
      exact integral_psi_closedBall hq hπ hval hadd hgood hw₀_norm hw₀_ne m (x i)
    simp_rw [hterm]
    by_cases hx : x ∈ ballPi π (k₀ - m)
    · rw [Set.indicator_of_mem hx, mul_one]
      have hall : ∀ i : ι, ‖x i‖ ≤ ‖π‖ ^ (k₀ - m) := fun i => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx i (Set.mem_univ i)
      simp [hall]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hex : ∃ i : ι, ¬ ‖x i‖ ≤ ‖π‖ ^ (k₀ - m) := by
        by_contra hall
        push Not at hall
        exact hx fun i _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hall i
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [hprod, mul_assoc]

/-- Positive constant appearing in 1D Fourier inversion on `F`. -/
noncomputable def ftConst1 (π : F) (hπ0 : π ≠ 0) (k₀ : ℤ) : ℝ :=
  (((modF (Units.mk0 π hπ0)) ^ k₀ : ℝ≥0) : ℝ) *
    ((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1)).toReal ^ 2

lemma ftConst1_pos {π : F} (hπ0 : π ≠ 0) (k₀ : ℤ) : 0 < ftConst1 (F := F) π hπ0 k₀ := by
  have hmod : 0 < ((modF (Units.mk0 π hπ0)) ^ k₀ : ℝ≥0) := zpow_pos (modF_pos _) k₀
  have hball_pos : 0 < (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self zero_lt_one⟩)
      (measure_mono Metric.ball_subset_closedBall)
  have hball_lt : (Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1) < ⊤ :=
    (isCompact_closedBall (0 : F) 1).measure_lt_top
  have hreal_pos : 0 < ((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1)).toReal :=
    ENNReal.toReal_pos hball_pos.ne' hball_lt.ne
  unfold ftConst1
  positivity

lemma addHaar_closedBall_prod_eq_ftConst1 {π : F} (hπ0 : π ≠ 0) (k₀ m : ℤ) :
    ((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal *
      ((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ (k₀ - m)))).toReal =
      ftConst1 (F := F) π hπ0 k₀ := by
  rw [addHaar_closedBall_zpow hπ0 m, addHaar_closedBall_zpow hπ0 (k₀ - m),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hz : (((modF (Units.mk0 π hπ0)) ^ m : ℝ≥0) : ℝ) *
      (((modF (Units.mk0 π hπ0)) ^ (k₀ - m) : ℝ≥0) : ℝ) =
      (((modF (Units.mk0 π hπ0)) ^ k₀ : ℝ≥0) : ℝ) := by
    norm_cast
    rw [← zpow_add₀ (modF_ne_zero _), add_sub_cancel]
  unfold ftConst1
  calc (((modF (Units.mk0 π hπ0)) ^ m : ℝ≥0) : ℝ) *
        ((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1)).toReal *
        ((((modF (Units.mk0 π hπ0)) ^ (k₀ - m) : ℝ≥0) : ℝ) *
          ((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1)).toReal)
      = ((((modF (Units.mk0 π hπ0)) ^ m : ℝ≥0) : ℝ) *
          (((modF (Units.mk0 π hπ0)) ^ (k₀ - m) : ℝ≥0) : ℝ)) *
          ((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1)).toReal ^ 2 := by ring
    _ = (((modF (Units.mk0 π hπ0)) ^ k₀ : ℝ≥0) : ℝ) *
          ((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) 1)).toReal ^ 2 := by rw [hz]

lemma integrable_lc_cs_mul_psi {ι : Type*} [Fintype ι] {ψ : F → ℂ} (hcont : Continuous ψ)
    {φ : (ι → F) → ℂ} (hlc : IsLocallyConstant φ) (hcs : HasCompactSupport φ) (x : ι → F) :
    Integrable (fun y : ι → F => φ y * ψ (dotPi x y)) (nuPi (F := F) ι) := by
  have hcont_dot : Continuous (fun y : ι → F => dotPi x y) := by
    unfold dotPi
    exact continuous_finset_sum_aux Finset.univ (fun i (y : ι → F) => x i * y i) fun i _ =>
      continuous_const.mul (continuous_apply i)
  have hcont_f : Continuous (fun y : ι → F => φ y * ψ (dotPi x y)) :=
    hlc.continuous.mul (hcont.comp hcont_dot)
  have hcs_f : HasCompactSupport (fun y : ι → F => φ y * ψ (dotPi x y)) :=
    hcs.mul_right
  exact hcont_f.integrable_of_hasCompactSupport hcs_f

private lemma isLocallyConstant_finset_sum {X α : Type*} [TopologicalSpace X]
    (S : Finset α) (g : α → X → ℂ) (hlc : ∀ a ∈ S, IsLocallyConstant (g a)) :
    IsLocallyConstant (fun y => ∑ a ∈ S, g a y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun y : X => ∑ a ∈ (∅ : Finset α), g a y) = fun _ => (0 : ℂ) := by
      funext y; simp
    rw [h0]; exact IsLocallyConstant.const (0 : ℂ)
  | @insert a S ha ih =>
    have h1 := hlc a (Finset.mem_insert_self a S)
    have h2 := ih fun b hb => hlc b (Finset.mem_insert_of_mem hb)
    have heq : (fun y => ∑ b ∈ insert a S, g b y) = fun y => g a y + ∑ b ∈ S, g b y := by
      funext y; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

private lemma hasCompactSupport_finset_sum {X α : Type*} [TopologicalSpace X]
    (S : Finset α) (g : α → X → ℂ) (hcs : ∀ a ∈ S, HasCompactSupport (g a)) :
    HasCompactSupport (fun y => ∑ a ∈ S, g a y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun y : X => ∑ a ∈ (∅ : Finset α), g a y) = 0 := by funext y; simp
    rw [h0]; exact HasCompactSupport.zero
  | @insert a S ha ih =>
    have h1 := hcs a (Finset.mem_insert_self a S)
    have h2 := ih fun b hb => hcs b (Finset.mem_insert_of_mem hb)
    have heq : (fun y => ∑ b ∈ insert a S, g b y) = fun y => g a y + ∑ b ∈ S, g b y := by
      funext y; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

lemma ftPi_finset_sum {ι : Type*} [Fintype ι] {ψ : F → ℂ} (hcont : Continuous ψ)
    {α : Type*} (S : Finset α) (g : α → (ι → F) → ℂ)
    (hlc : ∀ a ∈ S, IsLocallyConstant (g a)) (hcs : ∀ a ∈ S, HasCompactSupport (g a))
    (x : ι → F) :
    ftPi ψ (fun y => ∑ a ∈ S, g a y) x = ∑ a ∈ S, ftPi ψ (g a) x := by
  induction S using Finset.induction_on with
  | empty => simp [ftPi]
  | @insert a S ha ih =>
    have hsum_lc : IsLocallyConstant (fun y => ∑ b ∈ S, g b y) :=
      isLocallyConstant_finset_sum S g fun b hb => hlc b (Finset.mem_insert_of_mem hb)
    have hsum_cs : HasCompactSupport (fun y => ∑ b ∈ S, g b y) :=
      hasCompactSupport_finset_sum S g fun b hb => hcs b (Finset.mem_insert_of_mem hb)
    have heq : (fun y => ∑ b ∈ insert a S, g b y) = fun y => g a y + ∑ b ∈ S, g b y := by
      funext y; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    simp only [ftPi, add_mul]
    rw [integral_add
      (integrable_lc_cs_mul_psi hcont (hlc a (Finset.mem_insert_self a S)) (hcs a (Finset.mem_insert_self a S)) x)
      (integrable_lc_cs_mul_psi hcont hsum_lc hsum_cs x)]
    congr 1
    exact ih (fun b hb => hlc b (Finset.mem_insert_of_mem hb)) (fun b hb => hcs b (Finset.mem_insert_of_mem hb))

omit [SecondCountableTopology F] in
lemma ftPi_const_mul {ι : Type*} [Fintype ι] (ψ : F → ℂ) (c : ℂ) (φ : (ι → F) → ℂ) (x : ι → F) :
    ftPi ψ (fun y => c * φ y) x = c * ftPi ψ φ x := by
  simp only [ftPi, mul_assoc, integral_const_mul]

lemma ftPi_add {ι : Type*} [Fintype ι] {ψ : F → ℂ} (hcont : Continuous ψ)
    {φ₁ φ₂ : (ι → F) → ℂ} (hlc₁ : IsLocallyConstant φ₁) (hcs₁ : HasCompactSupport φ₁)
    (hlc₂ : IsLocallyConstant φ₂) (hcs₂ : HasCompactSupport φ₂) (x : ι → F) :
    ftPi ψ (fun y => φ₁ y + φ₂ y) x = ftPi ψ φ₁ x + ftPi ψ φ₂ x := by
  simp only [ftPi, add_mul]
  exact integral_add (integrable_lc_cs_mul_psi hcont hlc₁ hcs₁ x)
    (integrable_lc_cs_mul_psi hcont hlc₂ hcs₂ x)

omit [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma isLocallyConstant_coset_indicator {ι : Type*} [Fintype ι] {π : F} (hπ0 : π ≠ 0)
    (m : ℤ) (a : ι → F) :
    IsLocallyConstant (((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ))) := by
  have hclopen : IsClopen ((fun z => a + z) '' ballPi π m) :=
    ⟨((isCompact_ballPi π m).image (continuous_const.add continuous_id)).isClosed,
      (Homeomorph.addLeft a).isOpenMap _ (isOpen_ballPi hπ0 m)⟩
  exact isLocallyConstant_indicator_of_isClopen hclopen

omit [IsUltrametricDist F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma hasCompactSupport_coset_indicator {ι : Type*} [Fintype ι] (π : F) (m : ℤ) (a : ι → F) :
    HasCompactSupport (((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ))) := by
  have hcomp : IsCompact ((fun z => a + z) '' ballPi π m) :=
    (isCompact_ballPi π m).image (continuous_const.add continuous_id)
  exact HasCompactSupport.intro' hcomp hcomp.isClosed fun y hy => Set.indicator_of_notMem hy _

lemma ftPi_lc_cs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    {ψ : F → ℂ} (hcont : Continuous ψ) (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (hnontriv : ∃ x, ψ x ≠ 1)
    {φ : (ι → F) → ℂ} (hlc : IsLocallyConstant φ) (hcs : HasCompactSupport φ) :
    IsLocallyConstant (ftPi ψ φ) ∧ HasCompactSupport (ftPi ψ φ) := by
  have hπpos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπ0 : π ≠ 0 := norm_pos_iff.mp hπpos
  obtain ⟨k₀, hgood, w₀, hw₀_norm, hw₀_ne⟩ := psi_exists_conductor hq hπ hval hcont hunit hadd hnontriv
  obtain ⟨m, S, hφ_eq⟩ := lc_cs_eq_finset_sum_ballPi hq hπ hlc hcs
  have hpsi_lc : IsLocallyConstant ψ := psi_isLocallyConstant hcont hunit hadd
  have hft_eq : ftPi ψ φ = fun x =>
      ∑ a ∈ S, (φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
        (ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x) := by
    funext x
    have hfun : φ = fun y => ∑ a ∈ S, φ a * ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y :=
      funext hφ_eq
    conv_lhs => rw [hfun]
    rw [ftPi_finset_sum hcont S
      (fun a y => φ a * ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y)
      (fun a _ => isLocallyConstant_const_mul (φ a) (isLocallyConstant_coset_indicator hπ0 m a))
      (fun a _ => (hasCompactSupport_coset_indicator π m a).mul_left)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ftPi_const_mul, ftPi_coset_indicator hq hπ hval hcont hunit hadd hgood hw₀_norm hw₀_ne m a x]
    ring
  rw [hft_eq]
  clear hφ_eq hft_eq
  have hind_clopen : IsClopen (ballPi (ι := ι) π (k₀ - m)) :=
    ⟨(isCompact_ballPi π (k₀ - m)).isClosed, isOpen_ballPi hπ0 (k₀ - m)⟩
  have hind_lc : IsLocallyConstant ((ballPi (ι := ι) π (k₀ - m)).indicator (fun _ => (1 : ℂ))) :=
    isLocallyConstant_indicator_of_isClopen hind_clopen
  have hterm_lc : ∀ a : ι → F, IsLocallyConstant (fun x : ι → F =>
      (φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
        (ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x)) := by
    intro a
    have hdot_cont : Continuous (fun x : ι → F => dotPi x a) :=
      continuous_finset_sum_aux Finset.univ (fun i (x : ι → F) => x i * a i) fun i _ =>
        (continuous_apply i).mul continuous_const
    exact isLocallyConstant_const_mul _ ((hpsi_lc.comp_continuous hdot_cont).mul hind_lc)
  have hlc_res : IsLocallyConstant (fun x : ι → F =>
      ∑ a ∈ S, (φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
        (ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x)) := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (fun x : ι → F => ∑ a ∈ (∅ : Finset (ι → F)),
          (φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
            (ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x)) = fun _ => (0 : ℂ) := by
        funext x; simp
      rw [h0]
      exact IsLocallyConstant.const (0 : ℂ)
    | @insert a S ha ih =>
      have h1 := hterm_lc a
      have heq : (fun x : ι → F =>
            ∑ b ∈ insert a S, (φ b * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
              (ψ (dotPi x b) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x)) =
          (fun x => (φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
            (ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x) +
            ∑ b ∈ S, (φ b * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
              (ψ (dotPi x b) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x)) := by
        funext x; exact Finset.sum_insert ha
      rw [heq]; exact h1.add ih
  have hcs_res : HasCompactSupport (fun x : ι → F =>
      ∑ a ∈ S, (φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
        (ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x)) := by
    refine HasCompactSupport.intro' (isCompact_ballPi π (k₀ - m)) (isCompact_ballPi π (k₀ - m)).isClosed ?_
    intro x hx
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [Set.indicator_of_notMem hx]
  exact ⟨hlc_res, hcs_res⟩

lemma ftPiInv_ftPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    {ψ : F → ℂ} (hcont : Continuous ψ) (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
    {k₀ : ℤ} (hgood : ∀ w : F, ‖w‖ ≤ ‖π‖ ^ k₀ → ψ w = 1)
    {w₀ : F} (hw₀_norm : ‖w₀‖ = ‖π‖ ^ (k₀ - 1)) (hw₀_ne : ψ w₀ ≠ 1)
    {φ : (ι → F) → ℂ} (hlc : IsLocallyConstant φ) (hcs : HasCompactSupport φ) (y : ι → F) :
    ftPiInv ψ (ftPi ψ φ) y =
      ((ftConst1 (F := F) π (norm_pos_iff.mp (by rw [hπ]; positivity)) k₀ : ℂ) ^ Fintype.card ι) * φ y := by
  have hπpos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπ0 : π ≠ 0 := norm_pos_iff.mp hπpos
  obtain ⟨m, S, hφ_eq⟩ := lc_cs_eq_finset_sum_ballPi hq hπ hlc hcs
  have hpsi_lc : IsLocallyConstant ψ := psi_isLocallyConstant hcont hunit hadd
  have hpsi_neg_cont : Continuous (fun t : F => ψ (-t)) := hcont.comp continuous_neg
  have hft_coset : ∀ a : ι → F,
      ftPiInv ψ (fun x => ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x) y =
        (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ (k₀ - m)))).toReal : ℂ) ^ Fintype.card ι *
        ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y := by
    intro a
    have hdot_symm : ∀ x : ι → F, dotPi x a + -(dotPi x y) = dotPi (a - y) x := fun x => by
      simp only [dotPi, Pi.sub_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have heq_int : ftPiInv ψ (fun x => ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x) y =
        ftPi ψ (fun x => ((fun z => (0 : ι → F) + z) '' ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x) (a - y) := by
      simp only [ftPiInv, ftPi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have h0img : (fun z : ι → F => (0 : ι → F) + z) '' ballPi π (k₀ - m) = ballPi π (k₀ - m) := by
        ext z; simp
      rw [h0img]
      have hmul : ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x * ψ (-(dotPi y x)) =
          (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x * (ψ (dotPi x a) * ψ (-(dotPi x y))) := by
        have hdot_comm : dotPi y x = dotPi x y := by
          simp only [dotPi]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hdot_comm]; ring
      rw [hmul, ← hadd, hdot_symm x]
    rw [heq_int, ftPi_coset_indicator hq hπ hval hcont hunit hadd hgood hw₀_norm hw₀_ne (k₀ - m) 0 (a - y)]
    have hdot0 : dotPi (a - y) 0 = 0 := by simp [dotPi]
    rw [hdot0, psi_zero hunit hadd, one_mul, sub_sub_cancel]
    congr 1
    have hmem : a - y ∈ ballPi π m ↔ y ∈ (fun z => a + z) '' ballPi π m := by
      constructor
      · intro h; refine ⟨-(a - y), ballPi_neg_mem h, by abel⟩
      · rintro ⟨z, hz, rfl⟩
        have : a - (a + z) = -z := by abel
        rw [this]; exact ballPi_neg_mem hz
    by_cases hy' : y ∈ (fun z => a + z) '' ballPi π m
    · rw [Set.indicator_of_mem (hmem.mpr hy'), Set.indicator_of_mem hy']
    · rw [Set.indicator_of_notMem (fun h => hy' (hmem.mp h)), Set.indicator_of_notMem hy']
  have hft_eq : ftPi ψ φ = fun x =>
      ∑ a ∈ S, (φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
        (ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x) := by
    funext x
    have hfun : φ = fun z => ∑ a ∈ S, φ a * ((fun w => a + w) '' ballPi π m).indicator (fun _ => (1 : ℂ)) z :=
      funext hφ_eq
    conv_lhs => rw [hfun]
    rw [ftPi_finset_sum hcont S
      (fun a z => φ a * ((fun w => a + w) '' ballPi π m).indicator (fun _ => (1 : ℂ)) z)
      (fun a _ => isLocallyConstant_const_mul (φ a) (isLocallyConstant_coset_indicator hπ0 m a))
      (fun a _ => (hasCompactSupport_coset_indicator π m a).mul_left)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ftPi_const_mul, ftPi_coset_indicator hq hπ hval hcont hunit hadd hgood hw₀_norm hw₀_ne m a x]
    ring
  rw [hft_eq, ftPiInv]
  have hind_clopen : IsClopen (ballPi (ι := ι) π (k₀ - m)) :=
    ⟨(isCompact_ballPi π (k₀ - m)).isClosed, isOpen_ballPi hπ0 (k₀ - m)⟩
  have hind_lc : IsLocallyConstant ((ballPi (ι := ι) π (k₀ - m)).indicator (fun _ => (1 : ℂ))) :=
    isLocallyConstant_indicator_of_isClopen hind_clopen
  rw [ftPi_finset_sum hpsi_neg_cont S
    (fun a x => (φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι) *
      (ψ (dotPi x a) * (ballPi π (k₀ - m)).indicator (fun _ => (1 : ℂ)) x))
    (fun a _ => by
      have hdot_cont : Continuous (fun x : ι → F => dotPi x a) :=
        continuous_finset_sum_aux Finset.univ (fun i (x : ι → F) => x i * a i) fun i _ =>
          (continuous_apply i).mul continuous_const
      exact isLocallyConstant_const_mul _ ((hpsi_lc.comp_continuous hdot_cont).mul hind_lc))
    (fun a _ => HasCompactSupport.intro' (isCompact_ballPi π (k₀ - m)) (isCompact_ballPi π (k₀ - m)).isClosed
      fun x hx => by simp [Set.indicator_of_notMem hx])]
  rw [hφ_eq y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ftPi_const_mul, show ftPi (fun t => ψ (-t)) _ y = ftPiInv ψ _ y from rfl, hft_coset a]
  have hc : (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) *
      (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ (k₀ - m)))).toReal : ℂ) =
      (ftConst1 (F := F) π hπ0 k₀ : ℂ) := by
    exact_mod_cast addHaar_closedBall_prod_eq_ftConst1 hπ0 k₀ m
  calc φ a * (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) ^ Fintype.card ι *
        ((((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ (k₀ - m)))).toReal : ℂ) ^ Fintype.card ι *
          ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y)
      = ((((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ m))).toReal : ℂ) *
          (((Measure.addHaar : Measure F) (Metric.closedBall (0 : F) (‖π‖ ^ (k₀ - m)))).toReal : ℂ)) ^ Fintype.card ι *
        (φ a * ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y) := by
          rw [mul_pow]; ring
    _ = ((ftConst1 (F := F) π hπ0 k₀ : ℂ) ^ Fintype.card ι) *
        (φ a * ((fun z => a + z) '' ballPi π m).indicator (fun _ => (1 : ℂ)) y) := by rw [hc]

lemma ftPi_ftPiInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    {ψ : F → ℂ} (hcont : Continuous ψ) (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
    {k₀ : ℤ} (hgood : ∀ w : F, ‖w‖ ≤ ‖π‖ ^ k₀ → ψ w = 1)
    {w₀ : F} (hw₀_norm : ‖w₀‖ = ‖π‖ ^ (k₀ - 1)) (hw₀_ne : ψ w₀ ≠ 1)
    {f : (ι → F) → ℂ} (hlc : IsLocallyConstant f) (hcs : HasCompactSupport f) (x : ι → F) :
    ftPi ψ (ftPiInv ψ f) x =
      ((ftConst1 (F := F) π (norm_pos_iff.mp (by rw [hπ]; positivity)) k₀ : ℂ) ^ Fintype.card ι) * f x := by
  let ψ' : F → ℂ := fun t => ψ (-t)
  have hcont' : Continuous ψ' := hcont.comp continuous_neg
  have hunit' : ∀ t, ‖ψ' t‖ = 1 := fun t => hunit (-t)
  have hadd' : ∀ t₁ t₂, ψ' (t₁ + t₂) = ψ' t₁ * ψ' t₂ := fun t₁ t₂ => by
    simp only [ψ', neg_add]; exact hadd (-t₁) (-t₂)
  have hgood' : ∀ w : F, ‖w‖ ≤ ‖π‖ ^ k₀ → ψ' w = 1 := fun w hw =>
    hgood (-w) (by rwa [norm_neg])
  have hw₀_ne' : ψ' w₀ ≠ 1 := by
    intro h1
    have h2 : ψ w₀ = 1 := by
      have hneg := psi_neg hunit hadd w₀
      rw [show ψ (-w₀) = 1 from h1] at hneg
      exact inv_eq_one.mp hneg.symm
    exact hw₀_ne h2
  have hinv_eq : ftPi ψ (ftPiInv ψ f) x = ftPiInv ψ' (ftPi ψ' f) x := by
    simp only [ftPiInv, ψ', neg_neg]
    rfl
  rw [hinv_eq]
  exact ftPiInv_ftPi hq hπ hval hcont' hunit' hadd' hgood' hw₀_norm hw₀_ne' hlc hcs x

lemma ftPiInv_lc_cs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    {ψ : F → ℂ} (hcont : Continuous ψ) (hunit : ∀ x, ‖ψ x‖ = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (hnontriv : ∃ x, ψ x ≠ 1)
    {f : (ι → F) → ℂ} (hlc : IsLocallyConstant f) (hcs : HasCompactSupport f) :
    IsLocallyConstant (ftPiInv ψ f) ∧ HasCompactSupport (ftPiInv ψ f) := by
  let ψ' : F → ℂ := fun t => ψ (-t)
  have hcont' : Continuous ψ' := hcont.comp continuous_neg
  have hunit' : ∀ t, ‖ψ' t‖ = 1 := fun t => hunit (-t)
  have hadd' : ∀ t₁ t₂, ψ' (t₁ + t₂) = ψ' t₁ * ψ' t₂ := fun t₁ t₂ => by
    simp only [ψ', neg_add]; exact hadd (-t₁) (-t₂)
  have hnontriv' : ∃ x, ψ' x ≠ 1 := by
    obtain ⟨x₀, hx₀⟩ := hnontriv
    exact ⟨-x₀, by simpa [ψ'] using hx₀⟩
  exact ftPi_lc_cs hq hπ hval hcont' hunit' hadd' hnontriv' hlc hcs

lemma map_scale_nuPi {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → Fˣ) :
    Measure.map (fun v : ι → F => fun i => (d i : F) * v i) (nuPi (F := F) ι) =
      (∏ i : ι, (modF (d i) : ℝ≥0∞)⁻¹) • nuPi (F := F) ι := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have heq : (fun (v : ι → F) (i : ι) => (d i : F) * v i) =
      fun (v : ι → F) (i : ι) =>
        (d i : F) * v i + ∑ q ∈ Finset.univ.filter (fun q => e.symm i < e.symm q), (0 : F) * v q := by
    funext v i; simp
  rw [heq, nuPi]
  exact map_upperTri_equiv e d (fun _ _ => 0)

lemma ftPi_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : F → ℂ} (hcont : Continuous ψ)
    {φ : (ι → F) → ℂ} (hlc : IsLocallyConstant φ) (hcs : HasCompactSupport φ)
    (c : Fˣ) (x : ι → F) :
    ftPi ψ (fun y => φ ((c : F) • y)) x =
      (((modF c) ^ Fintype.card ι : ℝ≥0) : ℂ)⁻¹ * ftPi ψ φ ((↑c⁻¹ : F) • x) := by
  let sc : (ι → F) → (ι → F) := fun y i => (c : F) * y i
  have hsc_meas : Measurable sc := Measurable.of_eval fun i => (continuous_const.mul (continuous_apply i)).measurable
  have hmap : Measure.map sc (nuPi (F := F) ι) =
      (((modF c) ^ Fintype.card ι : ℝ≥0) : ℝ≥0∞)⁻¹ • nuPi (F := F) ι := by
    rw [map_scale_nuPi (fun _ : ι => c), Finset.prod_const, Finset.card_univ, ENNReal.coe_pow, ENNReal.inv_pow]
  have hdot : ∀ y : ι → F, dotPi x y = dotPi ((↑c⁻¹ : F) • x) (sc y) := fun y => by
    simp only [dotPi, Pi.smul_apply, smul_eq_mul, sc]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc x i * y i = ((↑c⁻¹ : F) * (c : F)) * (x i * y i) := by rw [Units.inv_mul, one_mul]
      _ = (↑c⁻¹ : F) * x i * ((c : F) * y i) := by ring
  have hfn : ∀ y : ι → F, φ ((c : F) • y) * ψ (dotPi x y) =
      (fun z : ι → F => φ z * ψ (dotPi ((↑c⁻¹ : F) • x) z)) (sc y) := fun y => by
    rw [hdot y]; rfl
  simp only [ftPi]
  simp_rw [hfn]
  have hae : AEStronglyMeasurable (fun z : ι → F => φ z * ψ (dotPi ((↑c⁻¹ : F) • x) z))
      (Measure.map sc (nuPi (F := F) ι)) := by
    rw [hmap]
    exact (integrable_lc_cs_mul_psi hcont hlc hcs ((↑c⁻¹ : F) • x)).aestronglyMeasurable.smul_measure _
  rw [← integral_map hsc_meas.aemeasurable hae, hmap, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.coe_toReal, Complex.real_smul, Complex.ofReal_inv]

lemma ftPi_diag_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : F → ℂ} (hcont : Continuous ψ)
    {φ : (ι → F) → ℂ} (hlc : IsLocallyConstant φ) (hcs : HasCompactSupport φ)
    (d : ι → Fˣ) (hd : ∀ i, ‖(d i : F)‖ = 1) (x : ι → F) :
    ftPi ψ (fun y => φ (fun i => (↑(d i)⁻¹ : F) * y i)) x =
      ftPi ψ φ (fun i => (d i : F) * x i) := by
  let sc : (ι → F) → (ι → F) := fun y i => (↑(d i)⁻¹ : F) * y i
  have hsc_meas : Measurable sc := Measurable.of_eval fun i => (continuous_const.mul (continuous_apply i)).measurable
  have hmap : Measure.map sc (nuPi (F := F) ι) = nuPi (F := F) ι := by
    have h1 := map_scale_nuPi (F := F) (fun i : ι => (d i)⁻¹)
    have hprod : (∏ i : ι, (modF (d i)⁻¹ : ℝ≥0∞)⁻¹) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hnorm : ‖(↑(d i)⁻¹ : F)‖ = 1 := by
        have hmul : (d i : F) * (↑(d i)⁻¹ : F) = 1 := Units.mul_inv (d i)
        have h := congr_arg norm hmul
        rw [norm_mul, hd i, one_mul, norm_one] at h
        exact h
      rw [modF_eq_one_of_norm_eq_one _ hnorm, ENNReal.coe_one, inv_one]
    rw [hprod, one_smul] at h1
    exact h1
  have hdot : ∀ y : ι → F, dotPi x y = dotPi (fun i => (d i : F) * x i) (sc y) := fun y => by
    simp only [dotPi, sc]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc x i * y i = ((d i : F) * (↑(d i)⁻¹ : F)) * (x i * y i) := by rw [Units.mul_inv, one_mul]
      _ = (d i : F) * x i * ((↑(d i)⁻¹ : F) * y i) := by ring
  have hfn : ∀ y : ι → F, φ (fun i => (↑(d i)⁻¹ : F) * y i) * ψ (dotPi x y) =
      (fun z : ι → F => φ z * ψ (dotPi (fun i => (d i : F) * x i) z)) (sc y) := fun y => by
    change φ (sc y) * ψ (dotPi x y) = φ (sc y) * ψ (dotPi (fun i => (d i : F) * x i) (sc y))
    rw [hdot y]
  simp only [ftPi]
  simp_rw [hfn]
  have hae : AEStronglyMeasurable (fun z : ι → F => φ z * ψ (dotPi (fun i => (d i : F) * x i) z))
      (Measure.map sc (nuPi (F := F) ι)) := by
    rw [hmap]
    exact (integrable_lc_cs_mul_psi hcont hlc hcs (fun i => (d i : F) * x i)).aestronglyMeasurable
  rw [← integral_map hsc_meas.aemeasurable hae, hmap]

end PiFourier

section CoordFourier

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- Coordinate index set for `E` and `V` (all matrix entries except `(i₀, i₀)`). -/
abbrev IdxE (a : ℕ) (i₀ : Fin a) := {p : Fin a × Fin a // p ≠ (i₀, i₀)}

/-- Homeomorphism identifying `{X : Mat F a // X i₀ i₀ = 0}` with `IdxE a i₀ → F`. -/
def eE_coord {a : ℕ} (i₀ : Fin a) :
    {X : Mat F a // X i₀ i₀ = 0} ≃ₜ (IdxE a i₀ → F) where
  toFun X p := X.1 p.1.1 p.1.2
  invFun v := ⟨Matrix.of fun i k => if h : (i, k) = (i₀, i₀) then 0 else v ⟨(i, k), h⟩, by simp⟩
  left_inv X := by
    apply Subtype.ext; ext i k
    change (if h : (i, k) = (i₀, i₀) then 0 else X.1 i k) = X.1 i k
    split_ifs with h
    · have hi : i = i₀ := congr_arg Prod.fst h
      have hk : k = i₀ := congr_arg Prod.snd h
      rw [hi, hk]; exact X.2.symm
    · rfl
  right_inv v := by
    funext p
    change (if h : (p.1.1, p.1.2) = (i₀, i₀) then 0 else v ⟨(p.1.1, p.1.2), h⟩) = v p
    have hne : (p.1.1, p.1.2) ≠ (i₀, i₀) := p.2
    simp only [hne, ↓reduceDIte]
  continuous_toFun := continuous_pi fun p =>
    ((continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun k => ?_
    change Continuous (fun v : IdxE a i₀ → F => if h : (i, k) = (i₀, i₀) then (0 : F) else v ⟨(i, k), h⟩)
    by_cases h : (i, k) = (i₀, i₀)
    · simp only [h, ↓reduceDIte]; exact continuous_const
    · simp only [h, ↓reduceDIte]; exact continuous_apply (⟨(i, k), h⟩ : IdxE a i₀)

/-- Homeomorphism identifying `ker (trace : Mat F a → F)` with `IdxE a i₀ → F` (via transpose). -/
def eV_coord {a : ℕ} (i₀ : Fin a) :
    LinearMap.ker (Matrix.traceLinearMap (Fin a) F F) ≃ₜ (IdxE a i₀ → F) where
  toFun Y p := Y.1 p.1.2 p.1.1
  invFun v :=
    ⟨Matrix.of fun k i =>
      if h : (i, k) = (i₀, i₀) then
        -∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩
      else v ⟨(i, k), h⟩, by
      change ∑ i : Fin a, (Matrix.of fun k j =>
        if h : (j, k) = (i₀, i₀) then
          -∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩
        else v ⟨(j, k), h⟩) i i = 0
      have h1 := Finset.add_sum_erase Finset.univ
        (fun i : Fin a => (Matrix.of fun k j =>
          if h : (j, k) = (i₀, i₀) then
            -∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩
          else v ⟨(j, k), h⟩) i i)
        (Finset.mem_univ i₀)
      rw [← h1]
      have h0 : (Matrix.of fun k j =>
          if h : (j, k) = (i₀, i₀) then
            -∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩
          else v ⟨(j, k), h⟩) i₀ i₀ =
          -∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩ := by
        simp only [Matrix.of_apply, ↓reduceDIte]
      rw [h0]
      have hrest : ∑ r ∈ Finset.univ.erase i₀,
            (Matrix.of fun k j =>
              if h : (j, k) = (i₀, i₀) then
                -∑ s : Fin a, if hs : (s, s) = (i₀, i₀) then (0 : F) else v ⟨(s, s), hs⟩
              else v ⟨(j, k), h⟩) r r =
          ∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩ := by
        have h2 := Finset.add_sum_erase Finset.univ
          (fun r : Fin a => if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩)
          (Finset.mem_univ i₀)
        rw [← h2]
        simp only [↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : (r, r) ≠ (i₀, i₀) := fun heq => (Finset.ne_of_mem_erase hr) (congr_arg Prod.fst heq)
        simp only [Matrix.of_apply, hne, ↓reduceDIte]
      rw [hrest, neg_add_cancel]⟩
  left_inv Y := by
    apply Subtype.ext; ext k i
    change (if h : (i, k) = (i₀, i₀) then
        -∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else Y.1 r r
      else Y.1 k i) = Y.1 k i
    split_ifs with h
    · have hi : i = i₀ := congr_arg Prod.fst h
      have hk : k = i₀ := congr_arg Prod.snd h
      rw [hi, hk]
      have htr : ∑ r : Fin a, Y.1 r r = 0 := Y.2
      have h1 := Finset.add_sum_erase Finset.univ (fun r : Fin a => Y.1 r r) (Finset.mem_univ i₀)
      rw [← h1] at htr
      have hsum : (∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else Y.1 r r) =
          ∑ r ∈ Finset.univ.erase i₀, Y.1 r r := by
        have h2 := Finset.add_sum_erase Finset.univ
          (fun r : Fin a => if hr : (r, r) = (i₀, i₀) then (0 : F) else Y.1 r r)
          (Finset.mem_univ i₀)
        rw [← h2]
        simp only [↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : (r, r) ≠ (i₀, i₀) := fun heq => (Finset.ne_of_mem_erase hr) (congr_arg Prod.fst heq)
        simp only [hne, ↓reduceDIte]
      rw [hsum]
      exact (eq_neg_of_add_eq_zero_left htr).symm
    · rfl
  right_inv v := by
    funext p
    change (if h : (p.1.1, p.1.2) = (i₀, i₀) then
        -∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩
      else v ⟨(p.1.1, p.1.2), h⟩) = v p
    have hne : (p.1.1, p.1.2) ≠ (i₀, i₀) := p.2
    simp only [hne, ↓reduceDIte]
  continuous_toFun := continuous_pi fun p =>
    ((continuous_apply p.1.1).comp ((continuous_apply p.1.2).comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_pi fun k => continuous_pi fun i => ?_
    change Continuous (fun v : IdxE a i₀ → F =>
      if h : (i, k) = (i₀, i₀) then
        -∑ r : Fin a, if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩
      else v ⟨(i, k), h⟩)
    by_cases h : (i, k) = (i₀, i₀)
    · simp only [h, ↓reduceDIte]
      refine (continuous_finset_sum_aux Finset.univ
        (fun r (v : IdxE a i₀ → F) => if hr : (r, r) = (i₀, i₀) then (0 : F) else v ⟨(r, r), hr⟩)
        fun r _ => ?_).neg
      by_cases hr : (r, r) = (i₀, i₀)
      · simp only [hr, ↓reduceDIte]; exact continuous_const
      · simp only [hr, ↓reduceDIte]; exact continuous_apply (⟨(r, r), hr⟩ : IdxE a i₀)
    · simp only [h, ↓reduceDIte]
      exact continuous_apply (⟨(i, k), h⟩ : IdxE a i₀)

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] in
lemma eV_coord_add {a : ℕ} (i₀ : Fin a)
    (Y₁ Y₂ : LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) :
    eV_coord i₀ (Y₁ + Y₂) = eV_coord i₀ Y₁ + eV_coord i₀ Y₂ := by
  funext p; rfl

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] in
lemma eV_coord_smul {a : ℕ} (i₀ : Fin a) (c : F)
    (Y : LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) :
    eV_coord i₀ (c • Y) = c • eV_coord i₀ Y := by
  funext p; rfl

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] in
lemma eV_coord_zero {a : ℕ} (i₀ : Fin a) :
    eV_coord i₀ (0 : LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) = 0 := by
  funext p; rfl

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] in
lemma trace_eq_dotPi {a : ℕ} (i₀ : Fin a)
    (X : {X : Mat F a // X i₀ i₀ = 0})
    (Y : LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) :
    Matrix.trace (X.1 * Y.1) = dotPi (eE_coord i₀ X) (eV_coord i₀ Y) := by
  change (∑ i : Fin a, (X.1 * Y.1) i i) = ∑ q : IdxE a i₀, X.1 q.1.1 q.1.2 * Y.1 q.1.2 q.1.1
  simp only [Matrix.mul_apply]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  have h0 : (X.1 i₀ i₀) * (Y.1 i₀ i₀) = 0 := by rw [X.2, zero_mul]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin a × Fin a))
    (fun p : Fin a × Fin a => X.1 p.1 p.2 * Y.1 p.2 p.1) (Finset.mem_univ (i₀, i₀))
  rw [← h1, h0, zero_add]
  refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_erase.mp hp).1⟩ : IdxE a i₀))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congr_arg Subtype.val h)
    (fun q _ => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

/-- Any additive Haar measure on `ker trace` pushes forward under `eV_coord` to a positive
scalar multiple of `nuPi (IdxE a i₀)`. -/
lemma haar_map_eV_coord {a : ℕ} (i₀ : Fin a)
    (μ : @Measure (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F))
      (borel (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F))))
    [@Measure.IsAddHaarMeasure _ _ _ (borel _) μ] :
    ∃ c : ℝ≥0, 0 < c ∧
      @Measure.map _ _ (borel _) _ (eV_coord i₀) μ = (c : ℝ≥0∞) • nuPi (F := F) (IdxE a i₀) := by
  let _ : MeasurableSpace (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) :=
    borel (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F))
  have : BorelSpace (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) := ⟨rfl⟩
  let e := eV_coord (F := F) i₀
  let μ' : Measure (IdxE a i₀ → F) := Measure.map e μ
  have hleft : μ'.IsAddLeftInvariant := by
    refine ⟨fun v => ?_⟩
    have hv : Measurable (fun w : IdxE a i₀ → F => v + w) := (continuous_const.add continuous_id).measurable
    have hy : Measurable (fun y : LinearMap.ker (Matrix.traceLinearMap (Fin a) F F) => e.symm v + y) :=
      (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hv e.continuous.measurable]
    have hcomp : ((fun w => v + w) ∘ e) = e ∘ (fun y => e.symm v + y) := by
      funext y
      change v + e y = e (e.symm v + y)
      rw [eV_coord_add, e.apply_symm_apply]
    rw [hcomp, ← Measure.map_map e.continuous.measurable hy, map_add_left_eq_self]
  have hfin : IsFiniteMeasureOnCompacts μ' := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
    have hpre : e ⁻¹' K = e.symm '' K := by
      ext y; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hy; exact ⟨e y, hy, e.symm_apply_apply y⟩
      · rintro ⟨v, hv, rfl⟩; simpa using hv
    rw [hpre]
    exact (hK.image e.symm.continuous).measure_lt_top
  have hsf : SigmaFinite μ' := inferInstance
  have hnu : (nuPi (F := F) (IdxE a i₀)).IsAddHaarMeasure := isAddHaarMeasure_nuPi (F := F) (IdxE a i₀)
  have heq := Measure.isAddLeftInvariant_eq_smul μ' (nuPi (F := F) (IdxE a i₀))
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ' (nuPi (F := F) (IdxE a i₀))
  have hc_pos : 0 < c := by
    rw [pos_iff_ne_zero]
    intro hc0
    have hzero : μ' = 0 := by
      rw [heq]; change (c : ℝ≥0) • nuPi (F := F) (IdxE a i₀) = 0; simp [hc0]
    have hpos : 0 < μ' Set.univ := by
      rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
      exact isOpen_univ.measure_pos μ ⟨0, trivial⟩
    rw [hzero] at hpos
    simp at hpos
  refine ⟨c, hc_pos, ?_⟩
  ext s _
  have hs := congr_arg (fun m : Measure (IdxE a i₀ → F) => m s) heq
  rw [hs, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
    ENNReal.smul_def, smul_eq_mul]

/-- Coordinate representation of `ft`: the matrix Fourier transform equals `c * ftPi` under `eE_coord` and `eV_coord`. -/
lemma ft_eq_const_mul_ftPi {a : ℕ} (i₀ : Fin a)
    (μ : @Measure (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F))
      (borel (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F))))
    [@Measure.IsAddHaarMeasure _ _ _ (borel _) μ]
    (c : ℝ≥0)
    (hmap : @Measure.map _ _ (borel _) _ (eV_coord i₀) μ = (c : ℝ≥0∞) • nuPi (F := F) (IdxE a i₀))
    {ψ : F → ℂ} (hcont : Continuous ψ)
    {φ : LinearMap.ker (Matrix.traceLinearMap (Fin a) F F) → ℂ}
    (hlc : IsLocallyConstant φ) (hcs : HasCompactSupport φ)
    (X : {X : Mat F a // X i₀ i₀ = 0}) :
    (letI : MeasurableSpace (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) := borel _
     ∫ y : LinearMap.ker (Matrix.traceLinearMap (Fin a) F F),
       φ y * ψ (Matrix.trace (X.1 * y.1)) ∂μ) =
      (c : ℂ) * ftPi ψ (fun v => φ ((eV_coord i₀).symm v)) (eE_coord i₀ X) := by
  let _ : MeasurableSpace (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) := borel _
  have : BorelSpace (LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)) := ⟨rfl⟩
  let e := eV_coord (F := F) i₀
  have hfn : ∀ y : LinearMap.ker (Matrix.traceLinearMap (Fin a) F F),
      φ y * ψ (Matrix.trace (X.1 * y.1)) =
      (fun v : IdxE a i₀ → F => φ (e.symm v) * ψ (dotPi (eE_coord i₀ X) v)) (e y) := fun y => by
    dsimp only
    rw [e.symm_apply_apply, trace_eq_dotPi i₀ X y]
  simp_rw [hfn]
  have hlc' : IsLocallyConstant (fun v => φ (e.symm v)) := hlc.comp_continuous e.symm.continuous
  have hcs' : HasCompactSupport (fun v => φ (e.symm v)) := hcs.comp_homeomorph e.symm
  have hae : AEStronglyMeasurable (fun v : IdxE a i₀ → F => φ (e.symm v) * ψ (dotPi (eE_coord i₀ X) v))
      (Measure.map e μ) := by
    rw [hmap]
    exact (integrable_lc_cs_mul_psi hcont hlc' hcs' (eE_coord i₀ X)).aestronglyMeasurable.smul_measure _
  rw [← integral_map e.continuous.measurable.aemeasurable hae, hmap, integral_smul_measure,
    ENNReal.coe_toReal, Complex.real_smul]
  rfl

end CoordFourier

end HcNilCoadj
