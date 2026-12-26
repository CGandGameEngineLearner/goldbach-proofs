import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.AssemblyAnalytic

/- Adapted for the quarter exponent from BH04.Assembly by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 2000000 in
theorem assembly_is_same (f : ℕ → NonDepBlock)
    (bd : (k : ℕ) → BlockData k (prevEndOf f k) (B1PrevOf f k) (avoidOf f k))
    (P : ℕ → Bool)
    (hfk : ∀ k, f k = ⟨(bd k).K, (bd k).δ, (bd k).ω, (bd k).p0_s, (bd k).m_tail, (bd k).L_blk, (bd k).η_blk⟩)
    (hK_exp : ∀ k, minK ≤ ((bd k).K : ℝ))
    (hK_mono : ∀ {i k : ℕ}, i < k → 9 * (bd i).K ^ 2 < ⌊(1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊)
    (hX_unb : ∀ x : ℝ, ∃ k : ℕ, x < (1 / 8 : ℝ) * (((bd k).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5))
    (hgPref_eq_dConv : ∀ (M X : ℕ), (X : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) →
      ∀ n ≤ X, (∏ k ∈ Finset.range M, hBlkOf (f k)) n = dConv P X n)
    (hA_bd : ∀ x : ℝ, 1 ≤ x → |A P x - x| ≤ 2 * x ^ ((1:ℝ)/4))
    (hreg : regular P (1 / 4) 2)
    : same P (1 / 4) := by
  let hBlk : ℕ → ArithmeticFunction ℝ := fun k => hBlkOf (f k)
  let gPref : ℕ → ArithmeticFunction ℝ := fun M => ∏ k ∈ Finset.range M, hBlk k
  have hF_an : ∀ s : ℂ, 1 / 4 < s.re → AnalyticAt ℂ (F P) s := fun s hs => (hreg.2.2.2 s hs).2.1
  -- 2. Prove `same P (1 / 4)` via `H_all` and the identity theorem
  let H_tail_blk : ℕ → ℂ → ℂ := fun i0 z => Complex.exp (∑' k : ℕ, (bd (i0 + k)).L_blk z)
  have hH_tail_an : ∀ (i0 : ℕ) (z : ℂ),
      1 / 4 + 1 / ((i0 : ℝ) + 10) < z.re → z.re < (i0 : ℝ) + 2 → |z.im| < (i0 : ℝ) + 2 →
      AnalyticAt ℂ (H_tail_blk i0) z ∧ H_tail_blk i0 z ≠ 0 := fun i0 z hz1 hz2 hz3 => by
    let U : Set ℂ := {w : ℂ | 1 / 4 + 1 / ((i0 : ℝ) + 10) < w.re} ∩
      ({w : ℂ | w.re < (i0 : ℝ) + 2} ∩ {w : ℂ | |w.im| < (i0 : ℝ) + 2})
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hzU : z ∈ U := ⟨hz1, hz2, hz3⟩
    have hterm_box : ∀ (k : ℕ) (w : ℂ), w ∈ U →
        AnalyticAt ℂ (bd (i0 + k)).L_blk w ∧ ‖(bd (i0 + k)).L_blk w‖ ≤ (1 / 2 : ℝ) ^ (i0 + k + 2) :=
      fun k w hw => by
        have hδ_le : (bd (i0 + k)).δ ≤ 1 / ((i0 : ℝ) + 10) := by
          rw [(bd (i0 + k)).hδ]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
        exact (bd (i0 + k)).hblk_L_box w
          (by linarith [show 1 / 4 + 1 / ((i0 : ℝ) + 10) < w.re from hw.1])
          (by push_cast; linarith [show w.re < (i0 : ℝ) + 2 from hw.2.1])
          (by push_cast; linarith [show |w.im| < (i0 : ℝ) + 2 from hw.2.2])
    have hunif : TendstoUniformlyOn (fun n w => ∑ k ∈ Finset.range n, (bd (i0 + k)).L_blk w)
        (fun w => ∑' k : ℕ, (bd (i0 + k)).L_blk w) atTop U :=
      tendstoUniformlyOn_tsum_nat (u := fun k => (1 / 2 : ℝ) ^ (i0 + k + 2))
        (by
          have : (fun k : ℕ => (1 / 2 : ℝ) ^ (i0 + k + 2)) = fun k => (1 / 2 : ℝ) ^ (i0 + 2) * (1 / 2 : ℝ) ^ k := by
            ext k; rw [← pow_add]; congr 1; omega
          rw [this]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
        (fun k w hw => (hterm_box k w hw).2)
    have hdiff_sum : DifferentiableOn ℂ (fun w => ∑' k : ℕ, (bd (i0 + k)).L_blk w) U :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn
        (Filter.Eventually.of_forall fun n => DifferentiableOn.fun_sum fun k _ w hw =>
          ((hterm_box k w hw).1.differentiableAt).differentiableWithinAt) hU_open
    have han_sum : AnalyticAt ℂ (fun w => ∑' k : ℕ, (bd (i0 + k)).L_blk w) z :=
      (hdiff_sum.analyticOnNhd hU_open) z hzU
    exact ⟨han_sum.cexp, Complex.exp_ne_zero _⟩
  let i0Of : ℂ → ℕ := fun s => ⌈max (1 / (s.re - 1 / 4)) (max s.re |s.im|)⌉₊ + 1
  let H_all : ℂ → ℂ := fun s =>
    (∏ k ∈ Finset.range (i0Of s), Complex.exp ((bd k).L_blk s)) * H_tail_blk (i0Of s) s
  have hH_indep : ∀ (s : ℂ) (m : ℕ), 1 / 4 < s.re → i0Of s ≤ m →
      H_all s = (∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk s)) * H_tail_blk m s := fun s m hs hm => by
    have hbox : ∀ k, i0Of s ≤ k → ‖(bd k).L_blk s‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k hk => by
      have hi0 := Nat.le_ceil (max (1 / (s.re - 1 / 4)) (max s.re |s.im|))
      have hk' : ⌈max (1 / (s.re - 1 / 4)) (max s.re |s.im|)⌉₊ ≤ k := by dsimp only [i0Of] at hk; omega
      have h1 : 1 / (s.re - 1 / 4) ≤ (k : ℝ) := (le_max_left _ _).trans (hi0.trans (by exact_mod_cast hk'))
      have h2 : s.re ≤ (k : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans (hi0.trans (by exact_mod_cast hk'))
      have h3 : |s.im| ≤ (k : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans (hi0.trans (by exact_mod_cast hk'))
      have hδ : (bd k).δ < s.re - 1 / 4 := by
        rw [(bd k).hδ]
        have hpos : 0 < s.re - 1 / 4 := by linarith
        have hk1 : 1 / (s.re - 1 / 4) < (k : ℝ) + 10 := by linarith
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hk1; linarith
      exact ((bd k).hblk_L_box s (by linarith) (by linarith) (by linarith)).2
    have hs_tail : Summable (fun k : ℕ => (bd (i0Of s + k)).L_blk s) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ (i0Of s + 2) * (1 / 2 : ℝ) ^ k)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun k => ?_
      refine (hbox (i0Of s + k) (by omega)).trans_eq ?_
      rw [← pow_add]; congr 1; omega
    have hsplit := hs_tail.sum_add_tsum_nat_add (m - i0Of s)
    have htail_eq : ∑' k : ℕ, (bd (i0Of s + (k + (m - i0Of s)))).L_blk s = ∑' k : ℕ, (bd (m + k)).L_blk s :=
      tsum_congr fun k => by rw [show i0Of s + (k + (m - i0Of s)) = m + k by omega]
    rw [htail_eq] at hsplit
    dsimp only [H_all, H_tail_blk]; rw [← hsplit, Complex.exp_add, Complex.exp_sum, ← mul_assoc]
    congr 1
    have hprod_eq : ∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk s) =
        (∏ k ∈ Finset.range (i0Of s), Complex.exp ((bd k).L_blk s)) *
        (∏ k ∈ Finset.range (m - i0Of s), Complex.exp ((bd (i0Of s + k)).L_blk s)) := by
      conv_lhs => rw [show m = i0Of s + (m - i0Of s) by omega]
      rw [Finset.prod_range_add]
    exact hprod_eq.symm
  have hH_an_nz : ∀ s : ℂ, 1 / 4 < s.re → AnalyticAt ℂ H_all s ∧ H_all s ≠ 0 := fun s hs => by
    let m : ℕ := i0Of s
    let U : Set ℂ := {w : ℂ | 1 / 4 + 1 / ((m : ℝ) + 10) < w.re} ∩
      ({w : ℂ | w.re < (m : ℝ) + 2} ∩ {w : ℂ | |w.im| < (m : ℝ) + 2})
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hsU : s ∈ U := by
      have hi0 := Nat.le_ceil (max (1 / (s.re - 1 / 4)) (max s.re |s.im|))
      have hm_eq : (m : ℝ) = (⌈max (1 / (s.re - 1 / 4)) (max s.re |s.im|)⌉₊ : ℝ) + 1 := by dsimp only [m, i0Of]; push_cast; ring
      have h1 : 1 / (s.re - 1 / 4) < (m : ℝ) + 10 := by linarith [(le_max_left _ _).trans hi0]
      have h2 : s.re < (m : ℝ) + 2 := by linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hi0]
      have h3 : |s.im| < (m : ℝ) + 2 := by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hi0]
      refine ⟨?_, h2, h3⟩
      have hpos : 0 < s.re - 1 / 4 := by linarith
      have := (div_lt_iff₀ hpos).mp h1
      have : 1 / ((m : ℝ) + 10) < s.re - 1 / 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      change 1 / 4 + 1 / ((m : ℝ) + 10) < s.re
      linarith
    have hloc : H_all =ᶠ[𝓝 s] fun w => (∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk w)) * H_tail_blk m w := by
      filter_upwards [hU_open.mem_nhds hsU] with w hw
      have hw1 : 1 / 4 + 1 / ((m : ℝ) + 10) < w.re := hw.1
      have hw2 : w.re < (m : ℝ) + 2 := hw.2.1
      have hw3 : |w.im| < (m : ℝ) + 2 := hw.2.2
      have hw100 : 1 / 4 < w.re := by linarith [show 0 < 1 / ((m : ℝ) + 10) by positivity]
      let M := max m (i0Of w)
      have h1 := hH_indep w M hw100 (le_max_right _ _)
      have h2 : (∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk w)) * H_tail_blk m w =
          (∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk w)) * H_tail_blk M w := by
        have hbox : ∀ k, m ≤ k → ‖(bd k).L_blk w‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k hk => by
          have hδ : (bd k).δ ≤ 1 / ((m : ℝ) + 10) := by
            rw [(bd k).hδ]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast (by omega : m + 10 ≤ k + 10))
          exact ((bd k).hblk_L_box w (by linarith) (by linarith [show (m:ℝ) ≤ k by exact_mod_cast hk])
            (by linarith [show (m:ℝ) ≤ k by exact_mod_cast hk])).2
        have hs_tail : Summable (fun k : ℕ => (bd (m + k)).L_blk w) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ (m + 2) * (1 / 2 : ℝ) ^ k)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun k => by
            refine (hbox (m + k) (by omega)).trans_eq ?_; rw [← pow_add]; congr 1; omega
        have hsplit := hs_tail.sum_add_tsum_nat_add (M - m)
        have hte : ∑' k : ℕ, (bd (m + (k + (M - m)))).L_blk w = ∑' k : ℕ, (bd (M + k)).L_blk w :=
          tsum_congr fun k => by rw [show m + (k + (M - m)) = M + k by omega]
        rw [hte] at hsplit
        dsimp only [H_tail_blk]; rw [← hsplit, Complex.exp_add, Complex.exp_sum, ← mul_assoc]
        congr 1; exact (by conv_lhs => rw [show M = m + (M - m) by omega]; rw [Finset.prod_range_add] :
          ∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk w) = _).symm
      rw [h1, ← h2]
    have hfin_an : AnalyticAt ℂ (fun w => ∏ k ∈ Finset.range m, Complex.exp ((bd k).L_blk w)) s :=
      Finset.analyticAt_fun_prod _ fun k _ => ((bd k).hblk_LS s hs).2.2
    have ⟨ht_an, ht_nz⟩ := hH_tail_an m s hsU.1 hsU.2.1 hsU.2.2
    refine ⟨(hfin_an.mul ht_an).congr hloc.symm, ?_⟩
    rw [hloc.eq_of_nhds]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _) ht_nz
  have hFP_eq_on_2 : ∀ s : ℂ, 2 < s.re → F P s = Z s * H_all s := fun s hs => by
    have ⟨_, hF_ab⟩ := abel_summation_F (by norm_num : (0:ℝ) < 2) hA_bd hs
    let gLim : ArithmeticFunction ℝ := ⟨fun n => dConv P n n, by simp [dConv]⟩
    have hgLim_eq : ∀ (M n : ℕ), (n : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) →
        gPref M n = gLim n := fun M n hn => by
      change gPref M n = dConv P n n
      exact hgPref_eq_dConv M n hn n le_rfl
    have hLS_gPref : ∀ M : ℕ,
        LSeriesSummable (fun n => (gPref M n : ℂ)) s ∧
        LSeries (fun n => (gPref M n : ℂ)) s = ∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk s) := fun M => by
      induction M with
      | zero =>
        have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) → LSeries.term (fun n => ((1 : ArithmeticFunction ℝ) n : ℂ)) s n = 0 :=
          fun n hn => by
            simp only [Finset.mem_singleton] at hn
            by_cases hn0 : n = 0
            · subst hn0; simp [LSeries.term]
            · rw [LSeries.term_of_ne_zero hn0, ArithmeticFunction.one_apply_ne hn]; simp
        exact ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans (by simp)⟩
      | succ M ih =>
        have hM_LS : LSeriesSummable (fun n => (hBlk M n : ℂ)) s ∧
            LSeries (fun n => (hBlk M n : ℂ)) s = Complex.exp ((bd M).L_blk s) := by
          dsimp only [hBlk, hBlkOf]; rw [hfk M]
          exact ⟨((bd M).hblk_LS s (by linarith)).1, ((bd M).hblk_LS s (by linarith)).2.1⟩
        have hconv : LSeries.convolution (fun n => (gPref M n : ℂ)) (fun n => (hBlk M n : ℂ)) =
            fun n => (gPref (M + 1) n : ℂ) := by
          ext n; rw [show gPref (M + 1) = gPref M * hBlk M from Finset.prod_range_succ _ M,
            ArithmeticFunction.mul_apply, LSeries.convolution_def]; push_cast; rfl
        exact ⟨by rw [← hconv]; exact ih.1.convolution hM_LS.1,
          by rw [← hconv, LSeries_convolution' ih.1 hM_LS.1, ih.2, hM_LS.2, Finset.prod_range_succ]⟩
    have hgPref_L1 : ∀ M : ℕ,
        Summable (fun n : ℕ => |gPref M n| / (n : ℝ)) ∧ ∑' n : ℕ, |gPref M n| / (n : ℝ) ≤ 3 := fun M => by
      have h1 : Summable (fun n : ℕ => |gPref M n| / (n : ℝ) ^ (1 : ℝ)) ∧
          ∑' n : ℕ, |gPref M n| / (n : ℝ) ^ (1 : ℝ) ≤ ∏ k ∈ Finset.range M, (1 + (1 / 2 : ℝ) ^ (k + 2)) := by
        induction M with
        | zero =>
          have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) → |((1 : ArithmeticFunction ℝ) n)| / (n : ℝ) ^ (1:ℝ) = 0 :=
            fun n hn => by simp only [Finset.mem_singleton] at hn; rw [ArithmeticFunction.one_apply_ne hn]; simp
          exact ⟨summable_of_ne_finset_zero hsupp, by
            rw [show gPref 0 = 1 from rfl, tsum_eq_sum hsupp]; simp⟩
        | succ M ih =>
          rw [show gPref (M + 1) = gPref M * hBlk M from Finset.prod_range_succ _ M]
          have hM_s : Summable (fun n : ℕ => |hBlk M n| / (n : ℝ) ^ (1:ℝ)) := by
            have h100 : Summable (fun n : ℕ => |hBlk M n| / (n : ℝ) ^ ((1:ℝ)/4)) := by
              dsimp only [hBlk, hBlkOf]; rw [hfk M]; exact (bd M).hblk_L1_sum
            exact h100.of_nonneg_of_le (fun _ => by positivity) fun n => by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                  (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by norm_num))
          have hM_bd : ∑' n : ℕ, |hBlk M n| / (n : ℝ) ^ (1:ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (M + 2) := by
            have h := (bd M).hblk_L1_one
            have heq : ∀ n : ℕ, |hBlk M n| / (n : ℝ) ^ (1:ℝ) = |hBlkOf ⟨(bd M).K, (bd M).δ, (bd M).ω, (bd M).p0_s, (bd M).m_tail, (bd M).L_blk, (bd M).η_blk⟩ n| / (n : ℝ) := fun n => by
              dsimp only [hBlk]; rw [hfk M, Real.rpow_one]
            simp_rw [heq]; simpa only [hBlkOf, posABOf, one_div, inv_pow] using h
          have ⟨hs', hbd'⟩ := conv_weighted_L1_le (by norm_num : (0:ℝ) ≤ 1) ih.1 hM_s
          exact ⟨hs', hbd'.trans (by rw [Finset.prod_range_succ]; exact mul_le_mul ih.2 hM_bd (tsum_nonneg fun _ => by positivity) (by positivity))⟩
      have hprod_le3 : ∏ k ∈ Finset.range M, (1 + (1 / 2 : ℝ) ^ (k + 2)) ≤ 3 := by
        calc _ ≤ Real.exp (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2)) := by
              rw [Real.exp_sum]; gcongr with e _; rw [add_comm]; exact Real.add_one_le_exp _
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
              have h1' : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
              rw [h1', geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1),
                show ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ M) by ring]
              nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) M])
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact ⟨by simpa [Real.rpow_one] using h1.1, by simpa [Real.rpow_one] using h1.2.trans hprod_le3⟩
    have hgLim_L1 : Summable (fun n : ℕ => |gLim n| / (n : ℝ)) ∧ ∑' n : ℕ, |gLim n| / (n : ℝ) ≤ 3 := by
      have hpart : ∀ R : ℕ, ∑ n ∈ Finset.range R, |gLim n| / (n : ℝ) ≤ 3 := fun R => by
        obtain ⟨M, hM⟩ := hX_unb (R : ℝ)
        have heq : ∑ n ∈ Finset.range R, |gLim n| / (n : ℝ) = ∑ n ∈ Finset.range R, |gPref M n| / (n : ℝ) :=
          Finset.sum_congr rfl fun n hn => by
            rw [hgLim_eq M n (lt_of_lt_of_le (by exact_mod_cast (Finset.mem_range.mp hn)) hM.le)]
        rw [heq]; exact ((hgPref_L1 M).1.sum_le_tsum _ fun _ _ => by positivity).trans (hgPref_L1 M).2
      have hs' := summable_of_sum_range_le (fun _ => by positivity) hpart
      exact ⟨hs', hs'.tsum_le_of_sum_range_le hpart⟩
    have hLS_gLim : LSeriesSummable (fun n => (gLim n : ℂ)) s := by
      refine (hgLim_L1.1.mul_left 1).of_norm_bounded fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term]
      · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        rw [one_mul, LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hnp
          (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by linarith : (1:ℝ) ≤ s.re))
    have hd_conv : LSeries.convolution (fun _ => (1 : ℂ)) (fun n => (gLim n : ℂ)) = fun n => (d P n : ℂ) := by
      ext n
      obtain ⟨M, hM⟩ := hX_unb (n : ℝ)
      have heq_d := d_eq_zeta_mul_dConv P (X := n) le_rfl
      have hLHS_r : (d P n : ℝ) = ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * gLim) n := by
        rw [heq_d, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun p hp => ?_
        have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        have hp2 : p.2 ≤ n := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨p.1, by linarith⟩) le_rfl
        congr 1; change dConv P n p.2 = dConv P p.2 p.2
        rw [← hgPref_eq_dConv M n hM p.2 hp2, hgPref_eq_dConv M p.2 (lt_of_le_of_lt (by exact_mod_cast hp2) hM) p.2 le_rfl]
      rw [LSeries.convolution_def, ← Complex.ofReal_natCast, hLHS_r, ArithmeticFunction.mul_apply]
      push_cast; refine Finset.sum_congr rfl fun p hp => ?_
      have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hp1 : p.1 ≠ 0 := fun h0 => hne (by rw [← hmul, h0, zero_mul])
      rw [show ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.1) = 1 by
        change (ArithmeticFunction.zeta p.1 : ℝ) = 1; simp [ArithmeticFunction.zeta_apply, hp1]]
      simp
    have hLS_zeta : LSeriesSummable (fun _ => (1 : ℂ)) s ∧ LSeries (fun _ => (1 : ℂ)) s = riemannZeta s := by
      refine ⟨by
        have h := Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)
        refine h.of_norm_bounded fun n => ?_
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · rw [LSeries.term_of_ne_zero hn0, norm_div, norm_one,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), one_div, Real.rpow_neg (Nat.cast_nonneg _)], ?_⟩
      rw [zeta_eq_tsum_one_div_nat_cpow (by linarith : 1 < s.re)]
      unfold LSeries; refine tsum_congr fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term, Complex.zero_cpow (show s ≠ 0 by intro h; rw [h] at hs; simp at hs; linarith)]
      · rw [LSeries.term_of_ne_zero hn0]
    have hLS_prod : LSeries (fun n => (d P n : ℂ)) s = riemannZeta s * LSeries (fun n => (gLim n : ℂ)) s := by
      rw [← hd_conv, LSeries_convolution' hLS_zeta.1 hLS_gLim, hLS_zeta.2]
    have hgLim_eq_H : LSeries (fun n => (gLim n : ℂ)) s = H_all s := by
      have htend_H : Tendsto (fun M => ∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk s)) atTop (𝓝 (H_all s)) := by
        let i0 := i0Of s
        have hbox : ∀ k, i0 ≤ k → ‖(bd k).L_blk s‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k hk => by
          have hi0 := Nat.le_ceil (max (1 / (s.re - 1 / 4)) (max s.re |s.im|))
          have hk' : ⌈max (1 / (s.re - 1 / 4)) (max s.re |s.im|)⌉₊ ≤ k := by dsimp only [i0, i0Of] at hk; omega
          have h1 : 1 / (s.re - 1 / 4) ≤ (k : ℝ) := (le_max_left _ _).trans (hi0.trans (by exact_mod_cast hk'))
          have h2 : s.re ≤ (k : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans (hi0.trans (by exact_mod_cast hk'))
          have h3 : |s.im| ≤ (k : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans (hi0.trans (by exact_mod_cast hk'))
          have hδ : (bd k).δ < s.re - 1 / 4 := by
            rw [(bd k).hδ]; rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (by linarith : 0 < s.re - 1 / 4)).mp (by linarith : 1 / (s.re - 1 / 4) < (k : ℝ) + 10); linarith
          exact ((bd k).hblk_L_box s (by linarith) (by linarith) (by linarith)).2
        have hts : Summable (fun k : ℕ => (bd (i0 + k)).L_blk s) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ (i0 + 2) * (1 / 2 : ℝ) ^ k)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun k => by
            refine (hbox (i0 + k) (by omega)).trans_eq ?_; rw [← pow_add]; congr 1; omega
        have ht1 : Tendsto (fun m => (∏ k ∈ Finset.range i0, Complex.exp ((bd k).L_blk s)) *
            Complex.exp (∑ k ∈ Finset.range m, (bd (i0 + k)).L_blk s)) atTop (𝓝 (H_all s)) :=
          (Complex.continuous_exp.tendsto _ |>.comp hts.hasSum.tendsto_sum_nat).const_mul _
        refine ht1.comp (tendsto_sub_atTop_nat i0) |>.congr' ?_
        filter_upwards [eventually_ge_atTop i0] with M hM
        dsimp only [Function.comp_apply]
        rw [Complex.exp_sum]
        have hpa := Finset.prod_range_add (fun k => Complex.exp ((bd k).L_blk s)) i0 (M - i0)
        rw [show i0 + (M - i0) = M by omega] at hpa
        exact hpa.symm
      have htend_L : Tendsto (fun M => ∏ k ∈ Finset.range M, Complex.exp ((bd k).L_blk s)) atTop
          (𝓝 (LSeries (fun n => (gLim n : ℂ)) s)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let R : ℕ := ⌈6 / ε⌉₊ + 1
        obtain ⟨M0, hM0⟩ := hX_unb (R : ℝ)
        refine ⟨M0, fun M hMM0 => ?_⟩
        rw [dist_eq_norm, ← (hLS_gPref M).2]
        have hMR : (R : ℝ) < (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) := by
          refine lt_of_lt_of_le hM0 ?_
          by_cases heq : M = M0
          · subst heq; exact le_rfl
          · have hg := hK_mono (by omega : M0 < M)
            have h1 : (1 / 8 : ℝ) * (((bd M0).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5) ≤ 9 * ((bd M0).K ^ 2 : ℝ) := by
              have hN1 : (1 : ℝ) ≤ (((bd M0).K ^ 2 : ℕ) : ℝ) := (aBox_bounds (hK_exp M0)).hN_ge1
              have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2:ℝ)/5 ≤ 1)
              rw [Real.rpow_one] at this; push_cast at this ⊢
              linarith [show (0 : ℝ) ≤ ((bd M0).K : ℝ) ^ 2 by positivity]
            have h2 : (9 * (bd M0).K ^ 2 : ℝ) < (⌊(1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5)⌋₊ : ℝ) := by
              exact_mod_cast hg
            linarith [Nat.floor_le (by positivity : 0 ≤ (1 / 8 : ℝ) * (((bd M).K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5))]
        have hdiff_eq : LSeries (fun n => (gPref M n : ℂ)) s - LSeries (fun n => (gLim n : ℂ)) s =
            ∑' n : ℕ, (LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n) :=
          ((hLS_gPref M).1.tsum_sub hLS_gLim).symm
        rw [hdiff_eq]
        have hbd_n : ∀ n : ℕ, ‖LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n‖ ≤
            (|gPref M n| / (n : ℝ) + |gLim n| / (n : ℝ)) / (R : ℝ) := fun n => by
          by_cases hnR : n < R
          · have heq := hgLim_eq M n (lt_of_lt_of_le (by exact_mod_cast hnR) hMR.le)
            simp [LSeries.term, heq]; positivity
          · push Not at hnR
            have hn0 : n ≠ 0 := by omega
            have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
            have hn_s : (n : ℝ) * (R : ℝ) ≤ (n : ℝ) ^ s.re := by
              calc (n : ℝ) * (R : ℝ) ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hnR) hnp.le
                _ = (n : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_one (n : ℝ), ← Real.rpow_add hnp]; norm_num
                _ ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) hs.le
            calc _ ≤ ‖LSeries.term (fun n => (gPref M n : ℂ)) s n‖ + ‖LSeries.term (fun n => (gLim n : ℂ)) s n‖ := norm_sub_le _ _
              _ = (|gPref M n| + |gLim n|) / (n : ℝ) ^ s.re := by
                  rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div,
                    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), add_div]
              _ ≤ (|gPref M n| + |gLim n|) / ((n : ℝ) * (R : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hn_s
              _ = (|gPref M n| / (n : ℝ) + |gLim n| / (n : ℝ)) / (R : ℝ) := by ring
        have hsub_summ : Summable (fun n : ℕ => ‖LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n‖) := by
          have heq_t : (fun n : ℕ => LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n) =
              fun n => LSeries.term ((fun k => (gPref M k : ℂ)) - (fun k => (gLim k : ℂ))) s n := by
            ext n; by_cases hn : n = 0 <;> simp [LSeries.term, hn, sub_div]
          exact ((hLS_gPref M).1.sub hLS_gLim).norm.congr fun n => by
            congr 1; exact (congrFun heq_t n).symm
        calc ‖∑' n : ℕ, (LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n)‖
            ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (gPref M n : ℂ)) s n - LSeries.term (fun n => (gLim n : ℂ)) s n‖ :=
              norm_tsum_le_tsum_norm hsub_summ
          _ ≤ ∑' n : ℕ, (|gPref M n| / (n : ℝ) + |gLim n| / (n : ℝ)) / (R : ℝ) :=
              hsub_summ.tsum_le_tsum hbd_n (((hgPref_L1 M).1.add hgLim_L1.1).div_const _)
          _ = ((∑' n : ℕ, |gPref M n| / (n : ℝ)) + (∑' n : ℕ, |gLim n| / (n : ℝ))) / (R : ℝ) := by
              rw [tsum_div_const, (hgPref_L1 M).1.tsum_add hgLim_L1.1]
          _ ≤ (3 + 3) / (R : ℝ) := div_le_div_of_nonneg_right (add_le_add (hgPref_L1 M).2 hgLim_L1.2) (by positivity)
          _ < ε := by
              have hR : 6 / ε < (R : ℝ) :=
                (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈6 / ε⌉₊ < R))
              rw [show (3 + 3 : ℝ) = 6 by norm_num, div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hε).mp hR; linarith
      exact tendsto_nhds_unique htend_L htend_H
    rw [hF_ab, hLS_prod, hgLim_eq_H]
    have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    field_simp [hζ_ne]
  have hF_eq_all : ∀ s : ℂ, 1 / 4 < s.re → F P s = Z s * H_all s := by
    let Ω : Set ℂ := {s : ℂ | 1 / 4 < s.re}
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
    have hΩ_conn : IsPreconnected Ω := (convex_halfSpace_re_gt (1 / 4 : ℝ)).isPreconnected
    have hF_on : AnalyticOnNhd ℂ (F P) Ω := fun s hs => hF_an s hs
    have hRHS_on : AnalyticOnNhd ℂ (fun s => Z s * H_all s) Ω := fun s hs =>
      analyticAt_Z.mul (hH_an_nz s hs).1
    have hmem3 : (3 : ℂ) ∈ Ω := by simp [Ω]; norm_num
    have hev : F P =ᶠ[𝓝 (3 : ℂ)] fun s => Z s * H_all s :=
      Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (3 : ℂ) ∈ {w : ℂ | (2 : ℝ) < w.re} by simp; norm_num))
        fun s hs => hFP_eq_on_2 s hs
    exact fun s hs => hF_on.eqOn_of_preconnected_of_eventuallyEq hRHS_on hΩ_conn hmem3 hev hs
  have hsame : same P (1 / 4) := fun s hs => by
    unfold eqOrd
    have hloc : F P =ᶠ[𝓝 s] Z * H_all :=
      Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show s ∈ {w : ℂ | (1 / 4 : ℝ) < w.re} from hs)) fun z hz => hF_eq_all z hz
    rw [analyticOrderAt_congr hloc, analyticOrderAt_mul analyticAt_Z (hH_an_nz s hs).1,
      (hH_an_nz s hs).1.analyticOrderAt_eq_zero.mpr (hH_an_nz s hs).2, add_zero]
  exact hsame

end Quarter
end
