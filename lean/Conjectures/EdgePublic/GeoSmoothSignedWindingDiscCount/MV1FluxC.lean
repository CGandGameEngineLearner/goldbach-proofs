import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Count
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1FluxB

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-! ### `MV4` Part B: Uniform unit-segment phase bound and `MV1` signed winding disc count -/

/-- `dargLine` is invariant under multiplying by `c ≠ 0` (for smooth `f`). -/
lemma dargLine_const_mul_sm {c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ} (hf : ContDiff ℝ sm f)
    (z₀ v : ℂ) (t : ℝ) :
    dargLine (fun w => c * f w) z₀ v t = dargLine f z₀ v t := by
  unfold dargLine
  have hcd : ContDiff ℝ sm (fun s : ℝ => f (z₀ + (s : ℂ) * v)) :=
    hf.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  rw [((hcd.differentiable smTop_ne_zero t).hasDerivAt.const_mul c).deriv]
  have heq : (fun s : ℝ => f (z₀ + (s : ℂ) * v)) = fun s : ℝ => f (z₀ + v * (s : ℂ)) :=
    funext fun s => congrArg f (by ring)
  rw [heq]; field_simp [hc]

/-- Rescaling identity for `windingNum`. -/
lemma windingNum_rescaleField (U : Field) (x₀ : ℂ) {h : ℝ} (_hh : 0 < h) (w : ℂ) (r : ℝ) :
    windingNum (rescaleField U x₀ h).1 w r =
      windingNum U.1 (x₀ + w / (Real.sqrt h : ℂ)) (r / Real.sqrt h) := by
  dsimp only [windingNum, rescaleField]
  congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
  have hfn : (fun s : ℝ => U.1 (x₀ + (w + (r : ℂ) * Complex.exp (Complex.I * (s : ℂ))) / (Real.sqrt h : ℂ))) =
      fun s : ℝ => U.1 (x₀ + w / (Real.sqrt h : ℂ) + ((r / Real.sqrt h : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ))) :=
    funext fun s => congrArg U.1 (by push_cast; ring)
  rw [hfn]
  have heq : x₀ + (w + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) / (Real.sqrt h : ℂ) =
      x₀ + w / (Real.sqrt h : ℂ) + ((r / Real.sqrt h : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
    push_cast; ring
  rw [heq]

/-- A real-analytic function `f : ℂ → ℝ` that is not identically zero has a nonvanishing
directional derivative of some finite order at every point of a line segment `[0, 1]`. -/
private lemma exists_iteratedDeriv_ne_zero_line {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (ha : ∀ z : ℂ, IsRealAnalyticAt2D f z) {v : ℂ} (hv : v ≠ 0)
    (hnotz : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, f ((t₀ : ℂ) * v) ≠ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℕ, iteratedDeriv k (fun s : ℝ => f ((s : ℂ) * v)) t ≠ 0 := by
  let g : ℝ → ℝ := fun s => f ((s : ℂ) * v)
  have hg_cd : ∀ n : ℕ, ContDiff ℝ n g := fun n =>
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hg_cont : ∀ k : ℕ, Continuous (iteratedDeriv k g) := fun k => by
    have := (hg_cd (k + 1)).continuous_iteratedDeriv k (by norm_cast; omega)
    exact this
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ k : ℕ, iteratedDeriv k g t = 0}
  have hS_closed : IsClosed S := by
    have : S = Set.Icc 0 1 ∩ ⋂ k : ℕ, {t : ℝ | iteratedDeriv k g t = 0} := by ext t; simp [S]
    rw [this]; exact isClosed_Icc.inter (isClosed_iInter fun k => isClosed_eq (hg_cont k) continuous_const)
  have hS_open_in : ∀ t ∈ S, ∃ ρ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < ρ → s ∈ S := by
    intro t ⟨_, ht_zero⟩
    obtain ⟨r, C, M, hr, hC, hM, hbd⟩ := ha ((t : ℂ) * v)
    set ρ := min (r / (‖v‖ + 1)) (1 / (4 * M * (‖v‖ + 1)))
    have hρ : 0 < ρ := lt_min (div_pos hr (by positivity)) (div_pos one_pos (by positivity))
    have hvan : ∀ s : ℝ, |s - t| < ρ → g s = 0 := fun s hs => by
      have hsr : |s - t| * ‖v‖ < r := by
        have h1 : |s - t| < r / (‖v‖ + 1) := lt_of_lt_of_le hs (min_le_left _ _)
        calc |s - t| * ‖v‖ ≤ |s - t| * (‖v‖ + 1) := by nlinarith [abs_nonneg (s - t)]
          _ < (r / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
          _ = r := div_mul_cancel₀ _ (by positivity)
      have h4m : 2 * M * (|s - t| * ‖v‖) ≤ 1 / 2 := by
        have h1 : |s - t| ≤ 1 / (4 * M * (‖v‖ + 1)) := (lt_of_lt_of_le hs (min_le_right _ _)).le
        have h2 := (le_div_iff₀ (by positivity : 0 < 4 * M * (‖v‖ + 1))).mp h1
        nlinarith [abs_nonneg (s - t), norm_nonneg v]
      let h : ℝ → ℝ := fun u => f ((t : ℂ) * v + (u : ℂ) * ((s - t : ℝ) : ℂ) * v)
      have hh_eq : ∀ u : ℝ, h u = g (t + u * (s - t)) := fun u => by
        dsimp [h, g]; congr 1; push_cast; ring
      have hh_cd : ∀ n : ℕ, ContDiff ℝ n h := fun n => by
        rw [show h = fun u => g (t + u * (s - t)) from funext hh_eq]
        exact (hg_cd n).comp (contDiff_const.add (contDiff_id.mul contDiff_const))
      have hh_zero : ∀ k : ℕ, iteratedDeriv k h 0 = 0 := fun k => by
        rw [show h = fun u => g (t + (s - t) * u) from funext fun u => by rw [hh_eq u]; ring_nf]
        have hsc : ∀ (n : ℕ) (a b x : ℝ), ContDiff ℝ (n : WithTop ℕ∞) g →
            iteratedDeriv n (fun u => g (a + b * u)) x = b ^ n * iteratedDeriv n g (a + b * x) := by
          intro n a b x hgn; induction n generalizing x with
          | zero => simp
          | succ n ihn =>
            rw [iteratedDeriv_succ, iteratedDeriv_succ]
            have hfn : iteratedDeriv n (fun u => g (a + b * u)) =
                fun u => b ^ n * iteratedDeriv n g (a + b * u) :=
              funext fun u => ihn u (hgn.of_le (by norm_cast; omega))
            rw [hfn]
            have hd := ((hgn.differentiable_iteratedDeriv n (by norm_cast; omega) (a + b * x)).hasDerivAt.comp x
              (((hasDerivAt_id x).const_mul b).const_add a)).const_mul (b ^ n)
            exact hd.deriv.trans (by ring)
        rw [hsc k t (s - t) 0 (hg_cd k)]; simp [ht_zero k]
      have hh_bd : ∀ n : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDeriv n h u| ≤ C * (1 / 2 : ℝ) ^ n * (n.factorial : ℝ) := fun n u hu => by
        have heq_l := iteratedDeriv_line_eq hf ((t : ℂ) * v) (((s - t : ℝ) : ℂ) * v) n u
        rw [show h = fun y : ℝ => f ((t : ℂ) * v + (y : ℂ) * (((s - t : ℝ) : ℂ) * v)) from
          funext fun y => by dsimp [h]; congr 1; ring]
        rw [heq_l]
        set w := ((s - t : ℝ) : ℂ) * v
        have hwm : ‖w‖ = |s - t| * ‖v‖ := by dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hu_ball : (t : ℂ) * v + (u : ℂ) * w ∈ Metric.ball ((t : ℂ) * v) r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) hu.2) (by rwa [hwm])
        calc _ ≤ ∑ p ∈ Finset.range (n + 1),
                  (Nat.choose n p : ℝ) * |w.re| ^ p * |w.im| ^ (n - p) *
                  |iterD p (n - p) f ((t : ℂ) * v + (u : ℂ) * w)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
                simp only [abs_mul, abs_pow, Nat.abs_cast, le_rfl]
          _ ≤ ∑ p ∈ Finset.range (n + 1),
                  (Nat.choose n p : ℝ) * ‖w‖ ^ n * (C * M ^ n * (n.factorial : ℝ)) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                have h1 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) p
                have h2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm w) (n - p)
                have h3 := hbd p (n - p) _ hu_ball; rw [Nat.add_sub_cancel' hpn] at h3
                have h12 : |w.re| ^ p * |w.im| ^ (n - p) ≤ ‖w‖ ^ n :=
                  (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
                    (by rw [← pow_add, Nat.add_sub_cancel' hpn])
                calc _ = (Nat.choose n p : ℝ) * (|w.re| ^ p * |w.im| ^ (n - p)) *
                        |iterD p (n - p) f ((t : ℂ) * v + (u : ℂ) * w)| := by ring
                  _ ≤ (Nat.choose n p : ℝ) * ‖w‖ ^ n * (C * M ^ n * (n.factorial : ℝ)) := by gcongr
          _ = C * (2 * M * ‖w‖) ^ n * (n.factorial : ℝ) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul,
                    show ∑ p ∈ Finset.range (n + 1), (Nat.choose n p : ℝ) = (2 : ℝ) ^ n by
                      exact_mod_cast Nat.sum_range_choose n]; ring
          _ ≤ C * (1 / 2 : ℝ) ^ n * (n.factorial : ℝ) := by
                rw [hwm]; gcongr
      have h1 : ∀ n : ℕ, |h 1| ≤ C * (1 / 2 : ℝ) ^ n := fun n => by
        obtain ⟨ξ, hξ, hξ_eq⟩ := taylor_mean_remainder_lagrange (f := h) (x₀ := 0) (x := 1) (n := n)
          (by norm_num) (by rw [Set.uIcc_of_le zero_le_one]; exact (hh_cd n).contDiffOn)
          (by
            rw [Set.uIcc_of_le zero_le_one, Set.uIoo_of_le zero_le_one]
            exact ((hh_cd (n + 1)).contDiffOn.differentiableOn_iteratedDerivWithin
              (by exact_mod_cast Nat.lt_succ_self n) (uniqueDiffOn_Icc zero_lt_one)).mono Set.Ioo_subset_Icc_self)
        rw [Set.uIoo_of_le zero_le_one] at hξ; rw [Set.uIcc_of_le zero_le_one] at hξ_eq
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hh_cd (n + 1)).contDiffAt ⟨hξ.1.le, hξ.2.le⟩] at hξ_eq
        have hpoly : taylorWithinEval h n (Set.Icc 0 1) 0 1 = 0 := by
          rw [taylor_within_apply]; refine Finset.sum_eq_zero fun k _ => ?_
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
            (hh_cd k).contDiffAt (by norm_num), hh_zero k]; simp
        rw [hpoly, sub_zero] at hξ_eq
        have hsub : h 1 = iteratedDeriv (n + 1) h ξ / ((n + 1).factorial : ℝ) := by simpa using hξ_eq
        have hfp : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
        rw [hsub, abs_div, abs_of_pos hfp]
        calc _ ≤ C * (1 / 2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) / ((n + 1).factorial : ℝ) :=
              div_le_div_of_nonneg_right (hh_bd (n + 1) ξ ⟨hξ.1.le, hξ.2.le⟩) hfp.le
          _ = C * (1 / 2 : ℝ) ^ (n + 1) := mul_div_cancel_right₀ _ hfp.ne'
          _ ≤ C * (1 / 2 : ℝ) ^ n := by rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
      have hh1 : h 1 = 0 := by
        by_contra hne
        have htend : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
        exact not_lt.mpr (ge_of_tendsto htend (Eventually.of_forall h1)) (abs_pos.mpr hne)
      simpa [hh_eq] using hh1
    refine ⟨ρ, hρ, fun s hs hst => ⟨hs, fun k => ?_⟩⟩
    have hev : g =ᶠ[𝓝 s] 0 :=
      Filter.mem_of_superset (Metric.ball_mem_nhds s (by linarith : 0 < ρ - |s - t|)) fun u hu => by
        rw [Metric.mem_ball, Real.dist_eq] at hu
        exact hvan u (by linarith [abs_sub_le u s t])
    have := Filter.EventuallyEq.iteratedDeriv_eq k hev
    simpa using this
  -- Connectedness of `[0, 1]` forces `S = ∅`!
  intro t ht; by_contra hno; push Not at hno
  have hS_ne : S.Nonempty := ⟨t, ht, hno⟩
  let T : Set ℝ := Set.Icc 0 1 \ S
  have hT_open_in : ∀ s ∈ T, ∃ ρ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - s| < ρ → u ∈ T := by
    intro s ⟨hsI, hs_nS⟩
    have : ∃ k, iteratedDeriv k g s ≠ 0 := by by_contra h; push Not at h; exact hs_nS ⟨hsI, h⟩
    obtain ⟨k, hk⟩ := this
    have ho : IsOpen {y : ℝ | iteratedDeriv k g y ≠ 0} :=
      isOpen_ne_fun (hg_cont k) continuous_const
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp ho s hk
    refine ⟨ρ, hρ, fun u hu hdist => ⟨hu, fun hS' => hsub (by simpa [Real.dist_eq] using hdist) (hS'.2 k)⟩⟩
  obtain ⟨t₀, ht₀I, ht₀_ne⟩ := hnotz
  have ht₀_T : t₀ ∈ T := ⟨ht₀I, fun h => ht₀_ne (by simpa [g] using h.2 0)⟩
  -- Use `isPreconnected_Icc` to get a contradiction from splitting `[0, 1]` into two disjoint open-in-Icc nonempty sets
  classical
  let radS : ℝ → ℝ := fun s => if hs : s ∈ S then Classical.choose (hS_open_in s hs) else 1
  let radT : ℝ → ℝ := fun s => if hs : s ∈ T then Classical.choose (hT_open_in s hs) else 1
  have hradS : ∀ s (hs : s ∈ S), 0 < radS s ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - s| < radS s → u ∈ S :=
    fun s hs => by simpa [radS, dite_eq_left hs] using Classical.choose_spec (hS_open_in s hs)
  have hradT : ∀ s (hs : s ∈ T), 0 < radT s ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - s| < radT s → u ∈ T :=
    fun s hs => by simpa [radT, dite_eq_left hs] using Classical.choose_spec (hT_open_in s hs)
  let U₁ : Set ℝ := ⋃ s ∈ S, Metric.ball s (radS s)
  let U₂ : Set ℝ := ⋃ s ∈ T, Metric.ball s (radT s)
  have hconn := isPreconnected_Icc (a := (0 : ℝ)) (b := 1)
  have hsub1 : S ⊆ U₁ := fun s hs => Set.mem_biUnion hs (Metric.mem_ball_self (hradS s hs).1)
  have hsub2 : T ⊆ U₂ := fun s hs => Set.mem_biUnion hs (Metric.mem_ball_self (hradT s hs).1)
  have hU1_o : IsOpen U₁ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hU2_o : IsOpen U₂ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun u hu => by
    by_cases h : u ∈ S; exact Or.inl (hsub1 h); exact Or.inr (hsub2 ⟨hu, h⟩)
  have hne1 : (Set.Icc (0 : ℝ) 1 ∩ U₁).Nonempty := ⟨t, ht, hsub1 ⟨ht, hno⟩⟩
  have hne2 : (Set.Icc (0 : ℝ) 1 ∩ U₂).Nonempty := ⟨t₀, ht₀I, hsub2 ht₀_T⟩
  obtain ⟨u, huI, hu1, hu2⟩ := hconn U₁ U₂ hU1_o hU2_o hcov hne1 hne2
  obtain ⟨s₁, hs₁, hd₁⟩ := Set.mem_iUnion₂.mp hu1
  obtain ⟨s₂, hs₂, hd₂⟩ := Set.mem_iUnion₂.mp hu2
  have hu_S : u ∈ S := (hradS s₁ hs₁).2 u huI (by simpa [Real.dist_eq] using hd₁)
  have hu_T : u ∈ T := (hradT s₂ hs₂).2 u huI (by simpa [Real.dist_eq] using hd₂)
  exact hu_T.2 hu_S

/-- `MV4`: Uniform bound on `|∫_0^L (darg ψ - A)|` along every zero-free straight segment
of length `L ≤ 1` in the bulk of `Ω`. -/
theorem mv4_unit_segment_phase {Ω : Set ℂ} (hΩ : SmoothDom Ω) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∃ (C_ph D_ph : ℝ) (M_ph : ℕ), 0 < C_ph ∧ 10 ≤ D_ph ∧ 1 ≤ M_ph ∧
      ∀ (κ b : ℝ) (U : Field) (z₀ v : ℂ) (L : ℝ),
        (M_ph : ℝ) ≤ κ → b ∈ Set.Icc l u →
        GeoMovingDisc.hMin Ω (Real.sqrt 2 * κ) (b * κ ^ 2) U →
        ‖v‖ = 1 → 0 ≤ L → L ≤ 1 →
        Metric.ball z₀ ((2 + D_ph) / Real.sqrt (b * κ ^ 2)) ⊆ Ω →
        let W := rescaleField U z₀ (b * κ ^ 2)
        (∀ t ∈ Set.Icc (0 : ℝ) L, W.1 ((t : ℂ) * v) ≠ 0) →
        |∫ t in (0 : ℝ)..L, segForm W 0 v t| ≤ C_ph := by
  obtain ⟨_, _, D₀, M₀_raw, _, _, hD₀, hM₀_raw, hsubseq⟩ := mv1_exists_subseq_limit hΩ hl hlu hu
  by_contra hno; dsimp only at hno; push Not at hno
  choose κ b U z₀ v L hκ hb hmin hv hL0 hL1 hball hnz hgt using fun n : ℕ =>
    hno (n + 1 : ℝ) (D₀ + (n : ℝ) + 10) (Nat.ceil M₀_raw + n + 1) (by positivity) (by linarith) (by omega)
  have hκ_ge : ∀ n, M₀_raw ≤ κ n := fun n =>
    le_trans (Nat.le_ceil M₀_raw)
      (le_trans (by exact_mod_cast (by omega : Nat.ceil M₀_raw ≤ Nat.ceil M₀_raw + n + 1)) (hκ n))
  have hh_tend : Tendsto (fun n => b n * κ n ^ 2) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (max B 0 / l))
    refine ⟨K, fun n hn => ?_⟩
    have hkn : Real.sqrt (max B 0 / l) ≤ κ n :=
      le_trans hK.le (le_trans (by exact_mod_cast (by omega : K ≤ Nat.ceil M₀_raw + n + 1)) (hκ n))
    have hsq : max B 0 / l ≤ κ n ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hkn 2
      rwa [Real.sq_sqrt (div_nonneg (le_max_right B 0) hl.le)] at this
    calc B ≤ max B 0 := le_max_left _ _
      _ = l * (max B 0 / l) := by field_simp [hl.ne']
      _ ≤ b n * κ n ^ 2 := mul_le_mul (hb n).1 hsq (by positivity) (by linarith [(hb n).1])
  have hball' : ∀ n, Metric.ball (z₀ n) (((n : ℝ) + 10 + D₀) / Real.sqrt (b n * κ n ^ 2)) ⊆ Ω := fun n => by
    have heq : (n : ℝ) + 10 + D₀ = 2 + (D₀ + (n : ℝ) + 10) - 2 := by ring
    exact Set.Subset.trans (Metric.ball_subset_ball (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))) (hball n)
  obtain ⟨φ, bstar, ustar, hφ_mono, hbstar, _, hu_cd, _, hu_min, hu_gl, hu_ne, hconv⟩ :=
    hsubseq κ b U z₀ (fun n => (n : ℝ) + 10) hκ_ge hb hh_tend hmin
      (fun n => by linarith) (tendsto_atTop_add_const_right _ 10 tendsto_natCast_atTop_atTop) hball'
  -- Extract further subsequence where `(v (φ n), L (φ n)) → (v_*, L_*)`
  have hcomp_vL : IsCompact (Metric.sphere (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_sphere 0 1).prod isCompact_Icc
  obtain ⟨⟨vstar, Lstar⟩, ⟨hvstar_m, hLstar_m⟩, ψ, hψ_mono, hψ_tend⟩ :=
    hcomp_vL.tendsto_subseq (x := fun n => (v (φ n), L (φ n)))
      fun n => ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hv (φ n), ⟨hL0 (φ n), hL1 (φ n)⟩⟩
  have hvstar : ‖vstar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvstar_m
  have hv_tend : Tendsto (fun n => v (φ (ψ n))) atTop (𝓝 vstar) :=
    continuous_fst.continuousAt.tendsto.comp hψ_tend
  have hb_pos : 0 < bstar := lt_of_lt_of_le hl hbstar.1
  have hb_lt : bstar < 1 := lt_of_le_of_lt hbstar.2 hu
  -- Discrete zeros of `ustar` guarantee `∃ t₀ ∈ [0, 1], ustar (t₀ * v_*) ≠ 0`
  have hfin : ({z ∈ Metric.closedBall (0 : ℂ) 1 | ustar z = 0}).Finite := by
    choose r_d hrd_pos hrd using entire_gl_discrete_zeros hb_pos hb_lt hu_min
      (fun z => hu_gl.2.1 z) hu_gl
    have hcl : IsClosed {z ∈ Metric.closedBall (0 : ℂ) 1 | ustar z = 0} :=
      Metric.isClosed_closedBall.inter (isClosed_eq hu_cd.continuous continuous_const)
    have hcpt := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl (fun _ h => h.1)
    obtain ⟨T, hT⟩ := hcpt.elim_finite_subcover (fun z : ℂ => Metric.ball z (r_d z))
      (fun _ => Metric.isOpen_ball) (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hrd_pos z)⟩)
    refine T.finite_toSet.subset fun w hw => ?_
    obtain ⟨z, hzT, hwz⟩ := Set.mem_iUnion₂.mp (hT hw)
    by_cases heq : w = z
    · subst heq; exact Finset.mem_coe.mpr hzT
    · exact absurd hw.2 (hrd z w hwz heq)
  have hex_nz : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ustar ((t₀ : ℂ) * vstar) ≠ 0 := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun t : ℝ => (t : ℂ) * vstar) := fun s t h => by
      have hv_ne : vstar ≠ 0 := fun h0 => by rw [h0, norm_zero] at hvstar; norm_num at hvstar
      exact_mod_cast mul_right_cancel₀ hv_ne h
    have hsub : (fun t : ℝ => (t : ℂ) * vstar) '' Set.Icc (0 : ℝ) 1 ⊆
        {z ∈ Metric.closedBall (0 : ℂ) 1 | ustar z = 0} := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, hall t ht⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1, hvstar, mul_one]; exact ht.2
    exact ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image (hinj.injOn)) (hfin.subset hsub)
  obtain ⟨t₀, ht₀, ht₀_nz⟩ := hex_nz
  -- Rotate by unit complex number `c` so `g(t) = (c * ustar (t * v_*)).re > 0` at `t₀`
  set c : ℂ := star (ustar ((t₀ : ℂ) * vstar)) / (‖ustar ((t₀ : ℂ) * vstar)‖ : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero (by simpa using ht₀_nz) (by exact_mod_cast (norm_pos_iff.mpr ht₀_nz).ne')
  let fstar : ℂ → ℝ := fun w => (c * ustar w).re
  have hfs_cd : ContDiff ℝ sm fstar := Complex.reCLM.contDiff.comp (contDiff_const.mul hu_cd)
  have hfs_an : ∀ w : ℂ, IsRealAnalyticAt2D fstar w := fun w => by
    obtain ⟨hr, hi⟩ := entireGL_isRealAnalyticAt2D (by positivity : 0 < 1 / bstar) hu_gl w
    have hlin : ∀ z, fstar z = c.re * (ustar z).re - c.im * (ustar z).im := fun z => by
      simp [fstar, Complex.mul_re]
    obtain ⟨r₁, C₁, M₁, hr₁, hC₁, hM₁, hb₁⟩ := hr
    obtain ⟨r₂, C₂, M₂, hr₂, hC₂, hM₂, hb₂⟩ := hi
    refine ⟨min r₁ r₂, (|c.re| * C₁ + |c.im| * C₂ + 1), max M₁ M₂, lt_min hr₁ hr₂, by positivity,
      lt_of_lt_of_le hM₁ (le_max_left _ _), fun p q y hy => ?_⟩
    have hy1 := Metric.ball_subset_ball (min_le_left _ _) hy
    have hy2 := Metric.ball_subset_ball (min_le_right _ _) hy
    have hu_re_cd : ContDiff ℝ sm (fun z => (ustar z).re) := Complex.reCLM.contDiff.comp hu_cd
    have hu_im_cd : ContDiff ℝ sm (fun z => (ustar z).im) := Complex.imCLM.contDiff.comp hu_cd
    rw [funext hlin, iterD_sub p q (contDiff_const.mul hu_re_cd) (contDiff_const.mul hu_im_cd),
        iterD_const_mul p q c.re hu_re_cd, iterD_const_mul p q c.im hu_im_cd]
    have h1 := hb₁ p q y hy1; have h2 := hb₂ p q y hy2
    have hm1 : M₁ ^ (p + q) ≤ (max M₁ M₂) ^ (p + q) := pow_le_pow_left₀ hM₁.le (le_max_left _ _) _
    have hm2 : M₂ ^ (p + q) ≤ (max M₁ M₂) ^ (p + q) := pow_le_pow_left₀ hM₂.le (le_max_right _ _) _
    calc |c.re * iterD p q (fun z => (ustar z).re) y - c.im * iterD p q (fun z => (ustar z).im) y|
        ≤ |c.re| * |iterD p q (fun z => (ustar z).re) y| + |c.im| * |iterD p q (fun z => (ustar z).im) y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |c.re| * (C₁ * M₁ ^ (p + q) * ((p + q).factorial : ℝ)) +
          |c.im| * (C₂ * M₂ ^ (p + q) * ((p + q).factorial : ℝ)) := by gcongr
      _ ≤ (|c.re| * C₁ + |c.im| * C₂ + 1) * (max M₁ M₂) ^ (p + q) * ((p + q).factorial : ℝ) := by
          have hf_nn : (0 : ℝ) ≤ ((p + q).factorial : ℝ) := Nat.cast_nonneg _
          have hM_nn : (0 : ℝ) ≤ (max M₁ M₂) ^ (p + q) := pow_nonneg (le_trans hM₁.le (le_max_left M₁ M₂)) _
          have h1' : |c.re| * (C₁ * M₁ ^ (p + q) * ((p + q).factorial : ℝ)) ≤
              |c.re| * (C₁ * (max M₁ M₂) ^ (p + q) * ((p + q).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hC₁) hf_nn) (abs_nonneg _)
          have h2' : |c.im| * (C₂ * M₂ ^ (p + q) * ((p + q).factorial : ℝ)) ≤
              |c.im| * (C₂ * (max M₁ M₂) ^ (p + q) * ((p + q).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hC₂) hf_nn) (abs_nonneg _)
          have h3' : 0 ≤ (max M₁ M₂) ^ (p + q) * ((p + q).factorial : ℝ) := mul_nonneg hM_nn hf_nn
          linarith only [h1', h2', h3']
  have hf_t₀_ne : fstar ((t₀ : ℂ) * vstar) ≠ 0 := by
    have hval : c * ustar ((t₀ : ℂ) * vstar) = (‖ustar ((t₀ : ℂ) * vstar)‖ : ℂ) := by
      dsimp [c]; rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀]
      exact_mod_cast (norm_pos_iff.mpr ht₀_nz).ne'
    dsimp [fstar]; rw [hval, Complex.ofReal_re]; exact (norm_pos_iff.mpr ht₀_nz).ne'
  let gstar : ℝ → ℝ := fun t => fstar ((t : ℂ) * vstar)
  have hnondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℕ, iteratedDeriv k gstar t ≠ 0 :=
    exists_iteratedDeriv_ne_zero_line hfs_cd hfs_an
      (fun h0 => by rw [h0, norm_zero] at hvstar; norm_num at hvstar) ⟨t₀, ht₀, hf_t₀_ne⟩
  -- Compactness cover of `[0, 1]` by finitely many open intervals where some `|iteratedDeriv k_j gstar| ≥ η_j > 0`
  have hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (k : ℕ) (δ η : ℝ), 0 < δ ∧ 0 < η ∧
      ∀ s ∈ Set.Icc (t - δ) (t + δ), η ≤ |iteratedDeriv k gstar s| := fun t ht => by
    obtain ⟨k, hk⟩ := hnondeg t ht
    have hgc : Continuous (iteratedDeriv k gstar) :=
      ((hfs_cd.of_le (WithTop.coe_le_coe.mpr le_top : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ sm)).comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)).continuous_iteratedDeriv k (by norm_cast; omega)
    set η := |iteratedDeriv k gstar t| / 2
    have hη : 0 < η := half_pos (abs_pos.mpr hk)
    obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.mp (continuous_abs.comp hgc).continuousAt η hη
    refine ⟨k, δ / 2, η, by positivity, hη, fun s hs => ?_⟩
    have hd : dist s t < δ := by
      rw [Real.dist_eq]
      have h1 : t - δ / 2 ≤ s := hs.1
      have h2 : s ≤ t + δ / 2 := hs.2
      have habs : |s - t| ≤ δ / 2 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
      linarith only [habs, hδ]
    have hlt := hsub hd; rw [Real.dist_eq] at hlt
    have hlt1 : -η < |iteratedDeriv k gstar s| - |iteratedDeriv k gstar t| := (abs_lt.mp hlt).1
    have hη_eq : η = |iteratedDeriv k gstar t| / 2 := rfl
    linarith only [hlt1, hη_eq]
  choose kk dd hh_e hdd_p hhh_p hloc_bd using fun t : Set.Icc (0 : ℝ) 1 => hloc t.1 t.2
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, Set.Ioo (t.1 - dd t) (t.1 + dd t) :=
    fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, ⟨by linarith [hdd_p ⟨s, hs⟩], by linarith [hdd_p ⟨s, hs⟩]⟩⟩
  obtain ⟨I_fin, hI_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Set.Ioo (t.1 - dd t) (t.1 + dd t)) (fun _ => isOpen_Ioo) hcov
  -- Uniform convergence of `iteratedDeriv k g_n` to `iteratedDeriv k gstar` on `[0, 1]`
  let W_r : ℕ → Field := fun n => radGauge (rescaleField (U (φ (ψ n))) (z₀ (φ (ψ n))) (b (φ (ψ n)) * κ (φ (ψ n)) ^ 2))
  let fn : ℕ → ℂ → ℝ := fun n w => (c * (W_r n).1 w).re
  let gn : ℕ → ℝ → ℝ := fun n t => fn n ((t : ℂ) * v (φ (ψ n)))
  have hfn_cd : ∀ n, ContDiff ℝ sm (fn n) := fun n =>
    Complex.reCLM.contDiff.comp (contDiff_const.mul
      (okS_radGauge (okS_rescaleField (hmin (φ (ψ n))).1 _ _)).1)
  have hconv_iter : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv k (gn n) s - iteratedDeriv k gstar s| < ε := by
    intro k ε hε
    have hsum_lim : ∀ p ∈ Finset.range (k + 1), ∃ Np : ℕ, ∀ n ≥ Np, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |(Nat.choose k p : ℝ) * (v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ (k - p) *
            iterD p (k - p) (fn n) ((s : ℂ) * v (φ (ψ n))) -
         (Nat.choose k p : ℝ) * vstar.re ^ p * vstar.im ^ (k - p) *
            iterD p (k - p) fstar ((s : ℂ) * vstar)| < ε / (k + 1 : ℝ) := by
      intro p _
      set q := k - p
      have hc_eq : ∀ (F : ℂ → ℂ), ContDiff ℝ sm F → ∀ w,
          iterD p q (fun y => (c * F y).re) w =
            c.re * iterD p q (fun y => (F y).re) w - c.im * iterD p q (fun y => (F y).im) w := fun F hF w => by
        have hF_re : ContDiff ℝ sm (fun y => (F y).re) := Complex.reCLM.contDiff.comp hF
        have hF_im : ContDiff ℝ sm (fun y => (F y).im) := Complex.imCLM.contDiff.comp hF
        rw [show (fun y => (c * F y).re) = fun y => c.re * (F y).re - c.im * (F y).im from
              funext fun y => by simp [Complex.mul_re],
            iterD_sub p q (contDiff_const.mul hF_re) (contDiff_const.mul hF_im),
            iterD_const_mul p q c.re hF_re, iterD_const_mul p q c.im hF_im]
      have hfu_c : Continuous (iterD p q fstar) := cont_of_sm (contDiff_iterD p q hfs_cd)
      obtain ⟨M_f, hMf⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hfu_c.continuousOn
      have hMf_nn : 0 ≤ M_f := (norm_nonneg _).trans (hMf 0 (Metric.mem_closedBall_self zero_le_one))
      have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hfu_c.continuousOn
      set Ch : ℝ := (Nat.choose k p : ℝ) + 1
      have hCh_p : 0 < Ch := by positivity
      obtain ⟨δ_u, hδ_u, hδ_ub⟩ := Metric.uniformContinuousOn_iff.mp huc
        (ε / (3 * (k + 1 : ℝ) * Ch)) (by positivity)
      set η_d := ε / (3 * (k + 1 : ℝ) * Ch * (|c.re| + |c.im| + 1))
      obtain ⟨N1, hN1⟩ := hconv p q 1 one_pos η_d (by positivity)
      have hpow_c : Continuous (fun w : ℂ => w.re ^ p * w.im ^ q) :=
        (Complex.continuous_re.pow p).mul (Complex.continuous_im.pow q)
      obtain ⟨δ_p, hδ_p, hδ_pb⟩ := Metric.continuousAt_iff.mp hpow_c.continuousAt
        (ε / (3 * (k + 1 : ℝ) * Ch * (M_f + 1))) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hv_tend (min δ_u δ_p) (lt_min hδ_u hδ_p)
      obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp (hψ_mono.tendsto_atTop.eventually_ge_atTop N1)
      refine ⟨max N2 N3, fun n hn s hs => ?_⟩
      have hn1 : N1 ≤ ψ n := hN3 n (le_trans (le_max_right _ _) hn)
      have hvn := hN2 n (le_trans (le_max_left _ _) hn)
      have hwn_m : (s : ℂ) * v (φ (ψ n)) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hs.1, hv (φ (ψ n)), mul_one]; exact hs.2
      have hws_m : (s : ℂ) * vstar ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hs.1, hvstar, mul_one]; exact hs.2
      have hvn_re : |(v (φ (ψ n))).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hv (φ (ψ n))).le
      have hvn_im : |(v (φ (ψ n))).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hv (φ (ψ n))).le
      have hvn_pw : |(v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_pow]
        calc |(v (φ (ψ n))).re| ^ p * |(v (φ (ψ n))).im| ^ q
            ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg _) hvn_re)
                (pow_le_one₀ (abs_nonneg _) hvn_im) (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have hT1 : |iterD p q (fn n) ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * v (φ (ψ n)))| ≤
          (|c.re| + |c.im|) * η_d := by
        rw [hc_eq (W_r n).1 (okS_radGauge (okS_rescaleField (hmin (φ (ψ n))).1 _ _)).1,
            hc_eq ustar hu_cd]
        have h1 := (hN1 (ψ n) hn1 _ hwn_m).1
        have h2 := (hN1 (ψ n) hn1 _ hwn_m).2.1
        calc _ = |c.re * (iterD p q (fun y => ((W_r n).1 y).re) _ - iterD p q (fun y => (ustar y).re) _) -
                  c.im * (iterD p q (fun y => ((W_r n).1 y).im) _ - iterD p q (fun y => (ustar y).im) _)| := by
                congr 1; ring
          _ ≤ |c.re| * |iterD p q (fun y => ((W_r n).1 y).re) _ - iterD p q (fun y => (ustar y).re) _| +
              |c.im| * |iterD p q (fun y => ((W_r n).1 y).im) _ - iterD p q (fun y => (ustar y).im) _| := by
                rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ (|c.re| + |c.im|) * η_d :=
                (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))).trans_eq (by ring)
      have hT2 : |iterD p q fstar ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * vstar)| <
          ε / (3 * (k + 1 : ℝ) * Ch) := by
        have hd_s : dist ((s : ℂ) * v (φ (ψ n))) ((s : ℂ) * vstar) < δ_u := by
          rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2)
            (lt_of_lt_of_le (by simpa [dist_eq_norm] using hvn) (min_le_left _ _))
        simpa [Real.dist_eq] using hδ_ub _ hwn_m _ hws_m hd_s
      have hT3 : |(v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q - vstar.re ^ p * vstar.im ^ q| <
          ε / (3 * (k + 1 : ℝ) * Ch * (M_f + 1)) := by
        simpa [Real.dist_eq] using hδ_pb (lt_of_lt_of_le hvn (min_le_right _ _))
      have hMf_s : |iterD p q fstar ((s : ℂ) * vstar)| ≤ M_f := by
        simpa [Real.norm_eq_abs] using hMf _ hws_m
      have hsplit : (Nat.choose k p : ℝ) * (v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q *
            iterD p q (fn n) ((s : ℂ) * v (φ (ψ n))) -
          (Nat.choose k p : ℝ) * vstar.re ^ p * vstar.im ^ q *
            iterD p q fstar ((s : ℂ) * vstar) =
          (Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q) *
            (iterD p q (fn n) ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * v (φ (ψ n)))) +
          (Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q) *
            (iterD p q fstar ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * vstar)) +
          (Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q - vstar.re ^ p * vstar.im ^ q) *
            iterD p q fstar ((s : ℂ) * vstar) := by ring
      rw [hsplit]
      have hch_le : (Nat.choose k p : ℝ) ≤ Ch := by dsimp [Ch]; linarith
      have hE1 : |(Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q) *
            (iterD p q (fn n) ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * v (φ (ψ n))))| <
          ε / (3 * (k + 1 : ℝ)) := by
        rw [abs_mul, abs_mul, Nat.abs_cast]
        calc _ ≤ Ch * 1 * ((|c.re| + |c.im|) * η_d) := by gcongr
          _ < Ch * ((|c.re| + |c.im| + 1) * η_d) := by
              have : 0 < η_d := by positivity
              nlinarith
          _ = ε / (3 * (k + 1 : ℝ)) := by
              dsimp [η_d]; field_simp [hCh_p.ne', (by positivity : (|c.re| + |c.im| + 1 : ℝ) ≠ 0),
                (by positivity : (k + 1 : ℝ) ≠ 0)]
      have hE2 : |(Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q) *
            (iterD p q fstar ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * vstar))| <
          ε / (3 * (k + 1 : ℝ)) := by
        rw [abs_mul, abs_mul, Nat.abs_cast]
        calc _ ≤ Ch * 1 * |iterD p q fstar ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * vstar)| := by gcongr
          _ < Ch * (ε / (3 * (k + 1 : ℝ) * Ch)) := by nlinarith
          _ = ε / (3 * (k + 1 : ℝ)) := by field_simp [hCh_p.ne', (by positivity : (k + 1 : ℝ) ≠ 0)]
      have hE3 : |(Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q - vstar.re ^ p * vstar.im ^ q) *
            iterD p q fstar ((s : ℂ) * vstar)| <
          ε / (3 * (k + 1 : ℝ)) := by
        rw [abs_mul, abs_mul, Nat.abs_cast]
        calc _ ≤ Ch * |(v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q - vstar.re ^ p * vstar.im ^ q| * (M_f + 1) := by
              have hle_m : |iterD p q fstar ((s : ℂ) * vstar)| ≤ M_f + 1 := by linarith
              gcongr
          _ < Ch * (ε / (3 * (k + 1 : ℝ) * Ch * (M_f + 1))) * (M_f + 1) := by
              have := mul_lt_mul_of_pos_left hT3 hCh_p
              exact mul_lt_mul_of_pos_right this (by positivity)
          _ = ε / (3 * (k + 1 : ℝ)) := by
              field_simp [hCh_p.ne', (by positivity : (M_f + 1 : ℝ) ≠ 0), (by positivity : (k + 1 : ℝ) ≠ 0)]
      have hsum_e : ε / (3 * (k + 1 : ℝ)) + ε / (3 * (k + 1 : ℝ)) + ε / (3 * (k + 1 : ℝ)) = ε / (k + 1 : ℝ) := by
        field_simp [(by positivity : (k + 1 : ℝ) ≠ 0)]; ring
      have h1_tri := abs_add_le ((Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q) * (iterD p q (fn n) ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * v (φ (ψ n)))) + (Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q) * (iterD p q fstar ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * vstar))) ((Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q - vstar.re ^ p * vstar.im ^ q) * iterD p q fstar ((s : ℂ) * vstar))
      have h2_tri := abs_add_le ((Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q) * (iterD p q (fn n) ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * v (φ (ψ n))))) ((Nat.choose k p : ℝ) * ((v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ q) * (iterD p q fstar ((s : ℂ) * v (φ (ψ n))) - iterD p q fstar ((s : ℂ) * vstar)))
      linarith only [h1_tri, h2_tri, hE1, hE2, hE3, hsum_e]
    choose Np hNp using fun p : Fin (k + 1) => hsum_lim p.val (Finset.mem_range.mpr p.isLt)
    refine ⟨Finset.univ.sup Np, fun n hn s hs => ?_⟩
    have h1 := iteratedDeriv_line_eq (hfn_cd n) 0 (v (φ (ψ n))) k s
    have h2 := iteratedDeriv_line_eq hfs_cd 0 vstar k s
    simp only [zero_add] at h1 h2
    change |iteratedDeriv k (fun t : ℝ => fn n ((t : ℂ) * v (φ (ψ n)))) s -
            iteratedDeriv k (fun t : ℝ => fstar ((t : ℂ) * vstar)) s| < ε
    rw [h1, h2, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ p ∈ Finset.range (k + 1),
              |(Nat.choose k p : ℝ) * (v (φ (ψ n))).re ^ p * (v (φ (ψ n))).im ^ (k - p) *
                  iterD p (k - p) (fn n) ((s : ℂ) * v (φ (ψ n))) -
               (Nat.choose k p : ℝ) * vstar.re ^ p * vstar.im ^ (k - p) *
                  iterD p (k - p) fstar ((s : ℂ) * vstar)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _p ∈ Finset.range (k + 1), (ε / (k + 1 : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) fun p hp => ?_
            exact hNp ⟨p, Finset.mem_range.mp hp⟩ n
              (le_trans (Finset.le_sup (f := Np) (Finset.mem_univ (⟨p, Finset.mem_range.mp hp⟩ : Fin (k + 1)))) hn) s hs
      _ = ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp [(by positivity : (k + 1 : ℝ) ≠ 0)]
  -- Pick `N_all` so all `j ∈ I_fin` satisfy `iteratedDeriv (kk j) (gn n) ≠ 0` on `[j - dd j, j + dd j] ∩ [0, 1]`
  choose Nj hNj using fun j : I_fin => hconv_iter (kk j.1) (hh_e j.1) (hhh_p j.1)
  obtain ⟨N_A, hN_A⟩ := hconv 0 0 1 one_pos 1 one_pos
  obtain ⟨N_A', hN_A'⟩ := Filter.eventually_atTop.mp (hψ_mono.tendsto_atTop.eventually_ge_atTop N_A)
  set K_tot : ℕ := ∑ j ∈ I_fin, kk j
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt ((K_tot + 1 : ℝ) * Real.pi + 4)
  set n := max (max (Finset.univ.sup Nj) N_A') N_big
  have hn_A : N_A ≤ ψ n := hN_A' n (le_trans (le_max_right _ _) (le_max_left _ _))
  have hgn_ne : ∀ j ∈ I_fin, ∀ s ∈ Set.Icc (max 0 (j.1 - dd j)) (min 1 (j.1 + dd j)),
      iteratedDeriv (kk j) (gn n) s ≠ 0 := fun j hj s hs => by
    have h01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
    have hjj : s ∈ Set.Icc (j.1 - dd j) (j.1 + dd j) := ⟨le_trans (le_max_right _ _) hs.1, le_trans hs.2 (min_le_right _ _)⟩
    have hclose := hNj ⟨j, hj⟩ n
      (le_trans (Finset.le_sup (f := Nj) (Finset.mem_univ (⟨j, hj⟩ : I_fin)))
        (le_trans (le_max_left _ _) (le_max_left _ _))) s h01
    have hlow := hloc_bd j s hjj
    intro hz; rw [hz, zero_sub, abs_neg] at hclose; linarith
  -- Bound zeros of `gn n` on `[0, L (φ (ψ n))]` by `K_tot`
  have hzero_bd : ∃ s_fin : Finset ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (L (φ (ψ n))), gn n t = 0 → t ∈ s_fin) ∧ s_fin.card ≤ K_tot := by
    have hper_j : ∀ j ∈ I_fin, ∃ sj : Finset ℝ,
        (∀ t ∈ Set.Icc (max 0 (j.1 - dd j)) (min 1 (j.1 + dd j)), gn n t = 0 → t ∈ sj) ∧ sj.card ≤ kk j := by
      intro j hj
      by_cases hle : max 0 (j.1 - dd j) ≤ min 1 (j.1 + dd j)
      · classical
        have hcd_k : ContDiff ℝ ((kk j : ℕ) : WithTop ℕ∞) (gn n) :=
          ((hfn_cd n).of_le (WithTop.coe_le_coe.mpr le_top : ((kk j : ℕ) : WithTop ℕ∞) ≤ sm)).comp
            (Complex.ofRealCLM.contDiff.mul contDiff_const)
        have hfin_j : ({t ∈ Set.Icc (max 0 (j.1 - dd j)) (min 1 (j.1 + dd j)) | gn n t = 0}).Finite := by
          by_contra hinf
          obtain ⟨sj, hsj_sub, hsj_card⟩ := Set.Infinite.exists_subset_card_eq hinf (kk j + 1)
          have hle_c := card_zeros_le_of_iteratedDeriv_ne_zero (kk j)
            (a := max 0 (j.1 - dd j)) (b := min 1 (j.1 + dd j)) (g := gn n)
            hle hcd_k (hgn_ne j hj) sj (fun t ht => hsj_sub ht)
          omega
        refine ⟨hfin_j.toFinset, fun t ht hzt => hfin_j.mem_toFinset.mpr ⟨ht, hzt⟩, ?_⟩
        exact card_zeros_le_of_iteratedDeriv_ne_zero (kk j)
          (a := max 0 (j.1 - dd j)) (b := min 1 (j.1 + dd j)) (g := gn n)
          hle hcd_k (hgn_ne j hj) hfin_j.toFinset (fun t ht => hfin_j.mem_toFinset.mp ht)
      · refine ⟨∅, fun t ht _ => absurd (ht.1.trans ht.2) hle, by simp⟩
    choose sj hsj_mem hsj_card using fun j : I_fin => hper_j j.1 j.2
    classical
    refine ⟨Finset.univ.biUnion sj, fun t ht hzt => ?_, ?_⟩
    · have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hL1 (φ (ψ n)))⟩
      obtain ⟨j, hj, hjt⟩ := Set.mem_iUnion₂.mp (hI_cov ht01)
      exact Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _,
        hsj_mem ⟨j, hj⟩ t ⟨max_le ht01.1 hjt.1.le, le_min ht01.2 hjt.2.le⟩ hzt⟩
    · calc (Finset.univ.biUnion sj).card
          ≤ ∑ j : I_fin, (sj j).card := Finset.card_biUnion_le
        _ ≤ ∑ j : I_fin, kk j.1 := Finset.sum_le_sum fun j _ => hsj_card j
        _ = K_tot := by rw [Finset.sum_coe_sort]
  obtain ⟨s_fin, hs_mem, hs_card⟩ := hzero_bd
  -- Apply `abs_integral_darg_le_of_card_zeros` to `t ↦ c * (W_r n).1 (t * v (φ (ψ n)))`
  let Wn_raw := rescaleField (U (φ (ψ n))) (z₀ (φ (ψ n))) (b (φ (ψ n)) * κ (φ (ψ n)) ^ 2)
  have hWn_ok : okS Wn_raw := okS_rescaleField (hmin (φ (ψ n))).1 _ _
  have hWr_ok : okS (W_r n) := okS_radGauge hWn_ok
  have hnz_r : ∀ t ∈ Set.Icc (0 : ℝ) (L (φ (ψ n))), (W_r n).1 ((t : ℂ) * v (φ (ψ n))) ≠ 0 :=
    fun t ht hz => hnz (φ (ψ n)) t ht ((radGauge_eq_zero_iff Wn_raw _).mp hz)
  have hdarg_bd : |∫ t in (0 : ℝ)..(L (φ (ψ n))), dargLine (W_r n).1 0 (v (φ (ψ n))) t| ≤
      (K_tot + 1 : ℝ) * Real.pi := by
    let fc : ℝ → ℂ := fun t => c * (W_r n).1 ((t : ℂ) * v (φ (ψ n)))
    have hfc_cd : ContDiff ℝ 1 fc :=
      (contDiff_const.mul ((hWr_ok.1.of_le one_le_smTop).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))
    have hfc_nz : ∀ t ∈ Set.Icc (0 : ℝ) (L (φ (ψ n))), fc t ≠ 0 :=
      fun t ht => mul_ne_zero hc_ne (hnz_r t ht)
    have hcongr : ∫ t in (0 : ℝ)..(L (φ (ψ n))), dargLine (W_r n).1 0 (v (φ (ψ n))) t =
        ∫ t in (0 : ℝ)..(L (φ (ψ n))), (deriv fc t / fc t).im :=
      intervalIntegral.integral_congr fun t _ => by
        rw [← dargLine_const_mul_sm hc_ne hWr_ok.1 0 (v (φ (ψ n))) t]
        simp [dargLine, fc]
    rw [hcongr]
    have hs_le : (s_fin.card : ℝ) ≤ (K_tot : ℝ) := by exact_mod_cast hs_card
    exact (abs_integral_darg_le_of_card_zeros (hL0 (φ (ψ n))) hfc_cd hfc_nz hs_mem).trans
      (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
  have hA_bd : |∫ t in (0 : ℝ)..(L (φ (ψ n))),
      ((v (φ (ψ n))).re * (W_r n).2.1 ((t : ℂ) * v (φ (ψ n))) +
       (v (φ (ψ n))).im * (W_r n).2.2 ((t : ℂ) * v (φ (ψ n))))| ≤ 4 := by
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L (φ (ψ n))) (C := 4)
      fun t ht => by
        rw [Set.uIoc_of_le (hL0 (φ (ψ n)))] at ht
        have hm : (t : ℂ) * v (φ (ψ n)) ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos ht.1, hv (φ (ψ n)), mul_one]; exact ht.2.trans (hL1 (φ (ψ n)))
        have hmn : ‖(t : ℂ) * v (φ (ψ n))‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hm
        have ⟨_, _, h1, h2⟩ := hN_A (ψ n) hn_A _ hm
        change |(W_r n).2.1 ((t : ℂ) * v (φ (ψ n))) - A0x ((t : ℂ) * v (φ (ψ n)))| ≤ 1 at h1
        change |(W_r n).2.2 ((t : ℂ) * v (φ (ψ n))) - A0y ((t : ℂ) * v (φ (ψ n)))| ≤ 1 at h2
        have hA0x : |A0x ((t : ℂ) * v (φ (ψ n)))| ≤ 1 := by
          dsimp [A0x]
          have him_le : |((t : ℂ) * v (φ (ψ n))).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hmn
          rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [him_le]
        have hA0y : |A0y ((t : ℂ) * v (φ (ψ n)))| ≤ 1 := by
          dsimp [A0y]
          have hre_le : |((t : ℂ) * v (φ (ψ n))).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hmn
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hre_le]
        have hax : |(W_r n).2.1 ((t : ℂ) * v (φ (ψ n)))| ≤ 2 := by
          linarith only [h1, hA0x, abs_sub_abs_le_abs_sub ((W_r n).2.1 ((t : ℂ) * v (φ (ψ n)))) (A0x ((t : ℂ) * v (φ (ψ n))))]
        have hay : |(W_r n).2.2 ((t : ℂ) * v (φ (ψ n)))| ≤ 2 := by
          linarith only [h2, hA0y, abs_sub_abs_le_abs_sub ((W_r n).2.2 ((t : ℂ) * v (φ (ψ n)))) (A0y ((t : ℂ) * v (φ (ψ n))))]
        have hvre : |(v (φ (ψ n))).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hv (φ (ψ n))).le
        have hvim : |(v (φ (ψ n))).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hv (φ (ψ n))).le
        rw [Real.norm_eq_abs]
        have hm1 : |(v (φ (ψ n))).re| * |(W_r n).2.1 ((t : ℂ) * v (φ (ψ n)))| ≤ 1 * 2 :=
          mul_le_mul hvre hax (abs_nonneg _) zero_le_one
        have hm2 : |(v (φ (ψ n))).im| * |(W_r n).2.2 ((t : ℂ) * v (φ (ψ n)))| ≤ 1 * 2 :=
          mul_le_mul hvim hay (abs_nonneg _) zero_le_one
        have htri := abs_add_le ((v (φ (ψ n))).re * (W_r n).2.1 ((t : ℂ) * v (φ (ψ n))))
          ((v (φ (ψ n))).im * (W_r n).2.2 ((t : ℂ) * v (φ (ψ n))))
        rw [abs_mul, abs_mul] at htri
        linarith only [htri, hm1, hm2]
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hL0 (φ (ψ n)))] at hnb
    linarith only [hnb, hL1 (φ (ψ n))]
  have hseg_eq : ∫ t in (0 : ℝ)..(L (φ (ψ n))), segForm Wn_raw 0 (v (φ (ψ n))) t =
      (∫ t in (0 : ℝ)..(L (φ (ψ n))), dargLine (W_r n).1 0 (v (φ (ψ n))) t) -
      (∫ t in (0 : ℝ)..(L (φ (ψ n))),
        ((v (φ (ψ n))).re * (W_r n).2.1 ((t : ℂ) * v (φ (ψ n))) +
         (v (φ (ψ n))).im * (W_r n).2.2 ((t : ℂ) * v (φ (ψ n))))) := by
    have hc_seg : ∫ t in (0 : ℝ)..(L (φ (ψ n))), segForm Wn_raw 0 (v (φ (ψ n))) t =
        ∫ t in (0 : ℝ)..(L (φ (ψ n))), segForm (W_r n) 0 (v (φ (ψ n))) t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (hL0 (φ (ψ n)))] at ht
        exact (segForm_radGauge hWn_ok 0 (v (φ (ψ n))) t (by simpa using hnz (φ (ψ n)) t ht)).symm
    rw [hc_seg]; unfold segForm
    have hi1 : IntervalIntegrable (fun t => dargLine (W_r n).1 0 (v (φ (ψ n))) t) volume 0 (L (φ (ψ n))) := by
      let fc : ℝ → ℂ := fun s => (W_r n).1 ((s : ℂ) * v (φ (ψ n)))
      have hcd : ContDiff ℝ sm fc := hWr_ok.1.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
      have hfc_d : Continuous (deriv fc) := hcd.continuous_deriv one_le_smTop
      have hcongr_d : (fun t : ℝ => dargLine (W_r n).1 0 (v (φ (ψ n))) t) =
          fun t : ℝ => (deriv fc t / fc t).im := funext fun t => by
        unfold dargLine; dsimp only [fc]; simp [zero_add]
      rw [hcongr_d]
      exact (Complex.continuous_im.comp_continuousOn
        (hfc_d.continuousOn.div hcd.continuous.continuousOn fun t ht => hnz_r t ht)).intervalIntegrable_of_Icc (hL0 (φ (ψ n)))
    have hcont2 : Continuous (fun t : ℝ =>
        (v (φ (ψ n))).re * (W_r n).2.1 (0 + (t : ℂ) * v (φ (ψ n))) +
        (v (φ (ψ n))).im * (W_r n).2.2 (0 + (t : ℂ) * v (φ (ψ n)))) :=
      (continuous_const.mul (hWr_ok.2.1.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).add
      (continuous_const.mul (hWr_ok.2.2.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
    simpa [zero_add] using intervalIntegral.integral_sub hi1 (hcont2.intervalIntegrable 0 (L (φ (ψ n))))
  have hbound : |∫ t in (0 : ℝ)..(L (φ (ψ n))), segForm Wn_raw 0 (v (φ (ψ n))) t| ≤
      (K_tot + 1 : ℝ) * Real.pi + 4 := by
    rw [hseg_eq]; exact (abs_sub _ _).trans (add_le_add hdarg_bd hA_bd)
  have hgt_n : ((φ (ψ n) : ℕ) : ℝ) + 1 <
      |∫ t in (0 : ℝ)..(L (φ (ψ n))), segForm Wn_raw 0 (v (φ (ψ n))) t| := hgt (φ (ψ n))
  have hn_le : (N_big : ℝ) ≤ ((φ (ψ n) : ℕ) : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _)
      (le_trans (hψ_mono.id_le n) (hφ_mono.id_le (ψ n)))
  linarith

end GeoMV1
