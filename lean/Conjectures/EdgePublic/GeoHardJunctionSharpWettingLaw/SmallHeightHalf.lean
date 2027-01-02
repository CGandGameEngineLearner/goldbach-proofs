import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeight
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightDeriv

/-!
  Half-line small-height problem (V08 section 3):
  `halfMin a : ℕ → ℝ`, `halfH a : ℝ`, uniqueness, oddness, monotonicity,
  `|a| q^i ≤ |halfMin a i| ≤ 2 |a| q^i`, Green-kernel representation `(U10)`,
  amplitude `ampA : ℝ → ℝ` (continuous, odd, strictMono, `|a| ≤ |ampA a|`, `|ampA a - a| ≤ C |a|^3`),
  gap expansion `(U2)`, `halfH` regularity (`H'(a) = dL1 a (s_1(a))`, `|H(c) - c^2/4| ≤ C c^4`),
  `(U11)` double-sided bound for `a * b ≤ 0`, and `(U12)` midpoint expansion
  `|E_m(a,b) - H(a) - H(b) + ampA a * ampA b * q^m| ≤ C * m * q^{2m}`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Half-line minimizer `halfMin` and energy `halfH` -/

noncomputable def halfE (v : ℕ → ℝ) : ℝ := ∑' i : ℕ, edgeL (v i) (v (i + 1))

def halfAdm (δ a : ℝ) : Set (ℕ → ℝ) :=
  {v | v 0 = a ∧ (∀ i, |v i| ≤ δ) ∧ Summable (fun i => v i ^ 2)}

lemma halfE_summable {v : ℕ → ℝ} (hv : ∀ i, |v i| ≤ δ₁) (hs : Summable (fun i => v i ^ 2)) :
    Summable (fun i => edgeL (v i) (v (i + 1))) := by
  refine Summable.of_nonneg_of_le (fun i => le_trans (by positivity) (edgeL_bounds (hv i) (hv (i + 1))).1)
    (fun i => (edgeL_bounds (hv i) (hv (i + 1))).2) ?_
  exact ((hs.add ((summable_nat_add_iff 1).mpr hs)).mul_left (1 / 2 : ℝ))

private lemma edgeL_tendsto {u v : ℕ → ℝ} {x y : ℝ}
    (hu : Tendsto u atTop (nhds x)) (hv : Tendsto v atTop (nhds y)) :
    Tendsto (fun n => edgeL (u n) (v n)) atTop (nhds (edgeL x y)) := by
  unfold edgeL rr
  have h1 : Tendsto (fun n => ((u n) ^ 2 + (v n) ^ 2) / 2) atTop (nhds ((x ^ 2 + y ^ 2) / 2)) :=
    ((hu.pow 2).add (hv.pow 2)).div_const 2
  have h2 : Tendsto (fun n => (3 : ℝ) / 8 * (Real.sqrt (1 - (u n + v n) ^ 2) - 1)) atTop
      (nhds ((3 : ℝ) / 8 * (Real.sqrt (1 - (x + y) ^ 2) - 1))) :=
    (((((tendsto_const_nhds.sub ((hu.add hv).pow 2)).sqrt).sub tendsto_const_nhds).const_mul ((3 : ℝ) / 8)))
  exact h1.add h2

private lemma abs_tsum_le {f : ℕ → ℝ} (hf : Summable (fun j => |f j|)) :
    |∑' j, f j| ≤ ∑' j, |f j| := by
  have h : Summable (fun j => ‖f j‖) := by simpa only [Real.norm_eq_abs] using hf
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h

private lemma qPow_three_mul_eq (j : ℕ) : qPow (3 * j) = (1 / 27 : ℝ) ^ j := by
  unfold qPow
  rw [one_div, inv_pow, show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_neg]

private lemma qPow_two_mul_eq (j : ℕ) : (3 : ℝ) ^ (j : ℤ) * qPow (3 * j) = (1 / 9 : ℝ) ^ j := by
  unfold qPow
  rw [← zpow_add₀ (by norm_num), one_div, inv_pow, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num,
    ← pow_mul, ← zpow_natCast, ← zpow_neg]
  congr 1; push_cast; ring

private lemma one_div_nine_pow_eq (k : ℕ) : (1 / 9 : ℝ) ^ k = (3 : ℝ) ^ (-2 * (k : ℤ)) := by
  rw [one_div, inv_pow, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_neg]
  congr 1

lemma finMin_zero_to_half {a : ℝ} (ha : |a| ≤ δ₁) {m : ℕ} (hm : 1 ≤ m) :
    (fun i : ℕ => if h : i ≤ m then finMin a 0 m ⟨i, by omega⟩ else 0) ∈ halfAdm δ₁ a := by
  have hspec := (finMin_spec hm ha (by rw [abs_zero]; exact δ₁_pos.le)).1
  refine ⟨by simp [hspec.1], fun i => by dsimp only; split_ifs with h; exact hspec.2.2 _; rw [abs_zero]; exact δ₁_pos.le, ?_⟩
  exact summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun i hi => by
    simp only [Finset.mem_range, not_lt] at hi; dsimp only; rw [dite_eq_right (by omega)]; norm_num

lemma half_min_exists_unique {a : ℝ} (ha : |a| ≤ δ₁) :
    ∃! s : ℕ → ℝ, s ∈ halfAdm δ₁ a ∧ ∀ w ∈ halfAdm δ₁ a, halfE s ≤ halfE w := by
  -- Define `s_i = lim_{m→∞} finMin a 0 m i` (exists by compactness via diagonal / monotone check!).
  -- In fact, `finE a 0 m` is nonincreasing in `m` and bounded below by `0`!
  have hmono_E : ∀ m : ℕ, 1 ≤ m → finE a 0 (m + 1) ≤ finE a 0 m := by
    intro m hm
    let w : Fin (m + 2) → ℝ := fun j => if h : j.val ≤ m then finMin a 0 m ⟨j.val, by omega⟩ else 0
    have hsp := (finMin_spec hm ha (by rw [abs_zero]; exact δ₁_pos.le)).1
    have hw : w ∈ finAdm δ₁ a 0 (m + 1) :=
      ⟨by simp [w, hsp.1], by simp [w, show ¬(m + 1 ≤ m) by omega],
       fun j => by dsimp [w]; split_ifs with h; exact hsp.2.2 _; rw [abs_zero]; exact δ₁_pos.le⟩
    have hFw : finF (m + 1) w = finE a 0 m := by
      unfold finF finE
      rw [Fin.sum_univ_castSucc]
      have hlast : edgeL (w (Fin.last m).castSucc) (w (Fin.last m).succ) = 0 := by
        have h1 : w (Fin.last m).castSucc = 0 := by
          dsimp [w]; rw [dite_eq_left (by simp)]; exact hsp.2.1
        have h2 : w (Fin.last m).succ = 0 := by dsimp [w]; rw [dite_eq_right (by simp)]
        rw [h1, h2]; simp [edgeL, rr_zero]
      rw [hlast, add_zero]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp [w]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]; rfl
    exact ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).2 hw).trans_eq hFw
  -- Extract pointwise limit by diagonal subsequence on the compact space `ℕ → [-δ₁, δ₁]` (Tychonoff!).
  let ext : ℕ → (ℕ → ℝ) := fun m i => if h : i ≤ m + 1 then finMin a 0 (m + 1) ⟨i, by omega⟩ else 0
  have hext_mem : ∀ m : ℕ, ext m ∈ Set.pi Set.univ (fun _ : ℕ => Set.Icc (-δ₁) δ₁) := by
    intro m i _; dsimp [ext]; split_ifs with h
    · exact abs_le.mp ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).1.2.2 _)
    · exact ⟨by linarith [δ₁_pos], δ₁_pos.le⟩
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : ℕ => Set.Icc (-δ₁) δ₁)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨s, hs_mem, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq hext_mem
  have hs_pt : ∀ i : ℕ, Tendsto (fun n => ext (φ n) i) atTop (nhds (s i)) :=
    fun i => (continuous_apply i).continuousAt.tendsto.comp hφ_lim
  have hs_abs : ∀ i : ℕ, |s i| ≤ δ₁ := fun i => abs_le.mpr (hs_mem i (Set.mem_univ i))
  have hs0 : s 0 = a := by
    have hc : Tendsto (fun n => ext (φ n) 0) atTop (nhds a) :=
      tendsto_const_nhds.congr fun n => by
        dsimp only [ext]; rw [dite_eq_left (Nat.zero_le _)]
        exact ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).1.1).symm
    exact tendsto_nhds_unique (hs_pt 0) hc
  have hs_decay : ∀ i : ℕ, |s i| ≤ 2 * |a| * qPow i := by
    intro i
    have hbd : ∀ᶠ n in atTop, |ext (φ n) i| ≤ 2 * |a| * qPow i := by
      filter_upwards [eventually_ge_atTop i] with n hn
      have hφ_le : n ≤ φ n := hφ_mono.id_le n
      have hi : i ≤ φ n + 1 := by omega
      dsimp only [ext]; rw [dite_eq_left hi]
      have hd := finMin_decay (by omega : 1 ≤ φ n + 1) ha (by rw [abs_zero]; exact δ₁_pos.le) ⟨i, by omega⟩
      simp only [abs_zero, zero_mul, add_zero] at hd
      linarith [hd]
    exact le_of_tendsto (hs_pt i).abs hbd
  have hs_summ : Summable (fun i => s i ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9) (by norm_num : (1 / 9 : ℝ) < 1)).mul_left (4 * a ^ 2))
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hs_decay i) 2
    rw [sq_abs] at h1
    have hq2 : qPow i ^ 2 = (1 / 9 : ℝ) ^ i := by
      unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow, sq, ← mul_pow]
      rw [← inv_pow]; ring
    nlinarith only [h1, hq2, sq_abs a]
  have hs_adm : s ∈ halfAdm δ₁ a := ⟨hs0, hs_abs, hs_summ⟩
  -- For any `w ∈ halfAdm δ₁ a`, compare with truncation `w_m` on `{0, ..., m}` (setting `w_m(m+1) = 0`)!
  have hs_min : ∀ w ∈ halfAdm δ₁ a, halfE s ≤ halfE w := by
    intro w hw
    have hw_sum := halfE_summable hw.2.1 hw.2.2
    have hE_le_w : ∀ N : ℕ, ∑ i ∈ Finset.range N, edgeL (s i) (s (i + 1)) ≤ halfE w := by
      intro N
      have hfin_lim : Tendsto (fun n => ∑ i ∈ Finset.range N, edgeL (ext (φ n) i) (ext (φ n) (i + 1)))
          atTop (nhds (∑ i ∈ Finset.range N, edgeL (s i) (s (i + 1)))) := by
        induction N with
        | zero => simp
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (edgeL_tendsto (hs_pt k) (hs_pt (k + 1)))
      have hbd : ∀ᶠ n in atTop,
          ∑ i ∈ Finset.range N, edgeL (ext (φ n) i) (ext (φ n) (i + 1)) ≤ halfE w + w (φ n) ^ 2 / 2 := by
        filter_upwards [eventually_ge_atTop N] with n hn
        set m := φ n + 1
        have hφ_le : n ≤ φ n := hφ_mono.id_le n
        have hNm : N ≤ m := by omega
        have h1 : ∑ i ∈ Finset.range N, edgeL (ext (φ n) i) (ext (φ n) (i + 1)) ≤ finE a 0 m := by
          unfold finE finF
          have hsub : ∑ i ∈ Finset.range N, edgeL (ext (φ n) i) (ext (φ n) (i + 1)) =
              ∑ i ∈ Finset.range N, (if h : i < m then edgeL (finMin a 0 m ⟨i, by omega⟩) (finMin a 0 m ⟨i + 1, by omega⟩) else 0) :=
            Finset.sum_congr rfl fun i hi => by
              rw [Finset.mem_range] at hi; rw [dite_eq_left (by omega)]
              dsimp only [ext]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
          rw [hsub]
          calc _ ≤ ∑ i ∈ Finset.range m, (if h : i < m then edgeL (finMin a 0 m ⟨i, by omega⟩) (finMin a 0 m ⟨i + 1, by omega⟩) else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNm) fun i _ _ => by
                  split_ifs
                  · exact le_trans (by positivity) (edgeL_bounds ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).1.2.2 _) ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).1.2.2 _)).1
                  · norm_num
            _ = ∑ i : Fin m, edgeL (finMin a 0 m i.castSucc) (finMin a 0 m i.succ) :=
                (Finset.sum_bij (fun (i : Fin m) _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
                  (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
                  (fun i _ => by rw [dite_eq_left i.isLt]; rfl)).symm
        let wt : Fin (m + 1) → ℝ := fun j => if j.val < m then w j.val else 0
        have hwt : wt ∈ finAdm δ₁ a 0 m :=
          ⟨by simp [wt, show 0 < m by omega, hw.1], by simp [wt],
           fun j => by dsimp only [wt]; split_ifs; exact hw.2.1 _; rw [abs_zero]; exact δ₁_pos.le⟩
        have h2 : finE a 0 m ≤ finF m wt := (finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).2 hwt
        have h3 : finF m wt ≤ (∑ i ∈ Finset.range (φ n), edgeL (w i) (w (i + 1))) + w (φ n) ^ 2 / 2 := by
          unfold finF
          have hsum_eq : ∑ i : Fin (φ n + 1), edgeL (wt i.castSucc) (wt i.succ) =
              (∑ i ∈ Finset.range (φ n), edgeL (w i) (w (i + 1))) + edgeL (w (φ n)) 0 := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_bij (fun (i : Fin (φ n)) _ => i.val)
                (fun i _ => Finset.mem_range.mpr i.isLt)
                (fun _ _ _ _ h => Fin.ext h)
                (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
                (fun i _ => by
                  have h1 : i.val < m := by omega
                  have h2 : i.val + 1 < m := by omega
                  dsimp only [wt, Fin.val_castSucc, Fin.val_succ]; rw [ite_eq_left h1, ite_eq_left h2])
            · have h1 : φ n < m := by omega
              have h2 : ¬(φ n + 1 < m) := by omega
              dsimp only [wt, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; rw [ite_eq_left h1, ite_eq_right h2]
          rw [hsum_eq]
          linarith [(edgeL_bounds (hw.2.1 (φ n)) (by rw [abs_zero]; exact δ₁_pos.le : |(0 : ℝ)| ≤ δ₁)).2]
        have h4 : ∑ i ∈ Finset.range (φ n), edgeL (w i) (w (i + 1)) ≤ halfE w :=
          hw_sum.sum_le_tsum _ fun i _ => le_trans (by positivity) (edgeL_bounds (hw.2.1 i) (hw.2.1 (i + 1))).1
        linarith
      have hrhs_lim : Tendsto (fun n => halfE w + w (φ n) ^ 2 / 2) atTop (nhds (halfE w)) := by
        simpa using tendsto_const_nhds.add ((hw.2.2.tendsto_atTop_zero.comp hφ_mono.tendsto_atTop).div_const 2)
      exact le_of_tendsto_of_tendsto hfin_lim hrhs_lim hbd
    exact (halfE_summable hs_abs hs_summ).tsum_le_of_sum_range_le hE_le_w
  refine ⟨s, ⟨hs_adm, hs_min⟩, fun t ⟨ht_adm, ht_min⟩ => ?_⟩
  -- Uniqueness via Euler-Lagrange + strong convexity on `s` and `t`!
  have hEL : ∀ j : ℕ, 1 ≤ j →
      2 * s j - (3 / 8) * (gFun (s (j - 1) + s j) + gFun (s j + s (j + 1))) = 0 := by
    intro j hj
    set grad := 2 * s j - (3 / 8) * (gFun (s (j - 1) + s j) + gFun (s j + s (j + 1)))
    have hstep : ∀ u : ℝ, |s j + u| ≤ δ₁ → 0 ≤ grad * u + u ^ 2 := by
      intro u hu
      let s' := Function.update s j (s j + u)
      have hs' : s' ∈ halfAdm δ₁ a :=
        ⟨by dsimp [s']; rw [Function.update_of_ne (by omega)]; exact hs0,
         fun i => by by_cases hi : i = j; subst hi; simp [s', hu]; simp [s', Function.update_of_ne hi, hs_abs i],
         by
           refine (summable_nat_add_iff (j + 1)).mp ?_
           refine ((summable_nat_add_iff (j + 1)).mpr hs_summ).congr fun n => ?_
           dsimp [s']; rw [Function.update_of_ne (by omega)]⟩
      have hdiff : halfE s' - halfE s =
          (edgeL (s (j - 1)) (s j + u) - edgeL (s (j - 1)) (s j)) +
          (edgeL (s j + u) (s (j + 1)) - edgeL (s j) (s (j + 1))) := by
        unfold halfE
        rw [← (halfE_summable hs'.2.1 hs'.2.2).tsum_sub (halfE_summable hs_abs hs_summ)]
        rw [tsum_eq_sum (s := ({j - 1, j} : Finset ℕ))]
        · rw [Finset.sum_pair (by omega)]
          have h1 : s' (j - 1) = s (j - 1) := Function.update_of_ne (by omega) _ _
          have h2 : s' (j - 1 + 1) = s j + u := by rw [show j - 1 + 1 = j by omega]; simp [s']
          have h3 : s' j = s j + u := by simp [s']
          have h4 : s' (j + 1) = s (j + 1) := Function.update_of_ne (by omega) _ _
          rw [h1, h2, h3, h4, show j - 1 + 1 = j by omega]
        · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have h1 : s' i = s i := Function.update_of_ne hi.2 _ _
          have h2 : s' (i + 1) = s (i + 1) := Function.update_of_ne (by omega) _ _
          rw [h1, h2, sub_self]
      have hsc1 := (edgeL_strong_convex (hs_abs (j - 1)) (hs_abs j) (hs_abs (j - 1)) hu).2
      have hsc2 := (edgeL_strong_convex (hs_abs j) (hs_abs (j + 1)) hu (hs_abs (j + 1))).2
      have hle : halfE s ≤ halfE s' := hs_min s' hs'
      have hg_eq : dL2 (s (j - 1)) (s j) + dL1 (s j) (s (j + 1)) = grad := by
        unfold dL2 dL1 grad; ring
      ring_nf at hsc1 hsc2
      rw [show 1 + j = j + 1 by omega] at hsc2
      have hu_eq : u * dL2 (s (j - 1)) (s j) + u * dL1 (s j) (s (j + 1)) = grad * u := by rw [← hg_eq]; ring
      linarith
    have hbd : ∀ t : ℝ, |t| ≤ 1 / 8 → |(3 / 8 : ℝ) * gFun t| ≤ (2 / 5) * |t| := by
      intro t ht
      have := (gFun_diff_bounds ht (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
      rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at this
      rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num]; linarith
    have hb1 := hbd (s (j - 1) + s j) ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hs_abs (j - 1), hs_abs j]))
    have hb2 := hbd (s j + s (j + 1)) ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hs_abs j, hs_abs (j + 1)]))
    have hb1' : |(3 / 8 : ℝ) * gFun (s (j - 1) + s j)| ≤ (4 / 5) * δ₁ := by
      calc _ ≤ (2 / 5) * |s (j - 1) + s j| := hb1
        _ ≤ (2 / 5) * (δ₁ + δ₁) := by gcongr; exact (abs_add_le _ _).trans (add_le_add (hs_abs _) (hs_abs _))
        _ = (4 / 5) * δ₁ := by ring
    have hb2' : |(3 / 8 : ℝ) * gFun (s j + s (j + 1))| ≤ (4 / 5) * δ₁ := by
      calc _ ≤ (2 / 5) * |s j + s (j + 1)| := hb2
        _ ≤ (2 / 5) * (δ₁ + δ₁) := by gcongr; exact (abs_add_le _ _).trans (add_le_add (hs_abs _) (hs_abs _))
        _ = (4 / 5) * δ₁ := by ring
    have hneg_ok : -δ₁ < s j → grad ≤ 0 := by
      intro hgt; by_contra hpos; push Not at hpos
      set u := -min ((s j + δ₁) / 2) (grad / 2)
      have hu_neg : u < 0 := by dsimp [u]; linarith [lt_min (by linarith : 0 < (s j + δ₁) / 2) (by linarith : 0 < grad / 2)]
      nlinarith only [hstep u (by rw [abs_le]; constructor <;> linarith [min_le_left ((s j + δ₁) / 2) (grad / 2), (abs_le.mp (hs_abs j)).2]),
        hu_neg, hpos, min_le_right ((s j + δ₁) / 2) (grad / 2)]
    have hpos_ok : s j < δ₁ → 0 ≤ grad := by
      intro hlt; by_contra hneg; push Not at hneg
      set u := min ((δ₁ - s j) / 2) (-grad / 2)
      have hu_pos : 0 < u := lt_min (by linarith) (by linarith)
      nlinarith only [hstep u (by rw [abs_le]; constructor <;> linarith [min_le_left ((δ₁ - s j) / 2) (-grad / 2), (abs_le.mp (hs_abs j)).1]),
        hu_pos, hneg, min_le_right ((δ₁ - s j) / 2) (-grad / 2)]
    by_cases htop : s j = δ₁
    · have := hneg_ok (by linarith [δ₁_pos]); dsimp only [grad] at this ⊢; rw [htop] at this hb1' hb2'
      linarith [(abs_le.mp hb1').2, (abs_le.mp hb2').2, δ₁_pos]
    · by_cases hbot : s j = -δ₁
      · have := hpos_ok (by linarith [δ₁_pos]); dsimp only [grad] at this ⊢; rw [hbot] at this hb1' hb2'
        linarith [(abs_le.mp hb1').1, (abs_le.mp hb2').1, δ₁_pos]
      · exact le_antisymm (hneg_ok (lt_of_le_of_ne (abs_le.mp (hs_abs j)).1 (Ne.symm hbot)))
          (hpos_ok (lt_of_le_of_ne (abs_le.mp (hs_abs j)).2 htop))
  -- Compare `halfE t - halfE s ≥ (1/10) ∑ ((t_i - s_i)^2 + (t_{i+1} - s_{i+1})^2)`!
  have hlin_zero : Summable (fun i => dL1 (s i) (s (i + 1)) * (t i - s i) + dL2 (s i) (s (i + 1)) * (t (i + 1) - s (i + 1))) ∧
      ∑' i, (dL1 (s i) (s (i + 1)) * (t i - s i) + dL2 (s i) (s (i + 1)) * (t (i + 1) - s (i + 1))) = 0 := by
    have hbd_d : ∀ i : ℕ, |dL1 (s i) (s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) ∧
        |dL2 (s i) (s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) := by
      intro i
      have hg := (gFun_diff_bounds ((abs_add_le (s i) (s (i + 1))).trans (by unfold δ₁ at *; linarith [hs_abs i, hs_abs (i + 1)]))
        (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
      rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at hg
      constructor
      · unfold dL1
        have := abs_sub (s i) ((3 / 8) * gFun (s i + s (i + 1)))
        rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at this
        linarith [abs_add_le (s i) (s (i + 1)), abs_nonneg (s i), abs_nonneg (s (i + 1))]
      · unfold dL2
        have := abs_sub (s (i + 1)) ((3 / 8) * gFun (s i + s (i + 1)))
        rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at this
        linarith [abs_add_le (s i) (s (i + 1)), abs_nonneg (s i), abs_nonneg (s (i + 1))]
    have hsu_d1 : Summable (fun i => dL1 (s i) (s (i + 1)) * (t i - s i)) := by
      refine Summable.of_norm_bounded (g := fun i => 4 * (s i ^ 2 + s (i + 1) ^ 2 + (t i ^ 2 + s i ^ 2))) ?_ ?_
      · exact (((hs_summ.add ((summable_nat_add_iff 1).mpr hs_summ)).add (ht_adm.2.2.add hs_summ)).mul_left 4)
      · intro i; rw [Real.norm_eq_abs, abs_mul]
        have hmul := mul_le_mul (hbd_d i).1 (abs_sub (t i) (s i)) (abs_nonneg _) (by positivity)
        nlinarith only [hmul, sq_nonneg (|s i| - |t i|), sq_nonneg (|s (i + 1)| - |t i|),
          sq_nonneg (|s i| - |s (i + 1)|), sq_abs (s i), sq_abs (s (i + 1)), sq_abs (t i),
          abs_nonneg (s i), abs_nonneg (s (i + 1)), abs_nonneg (t i)]
    have hsu_d2 : Summable (fun i => dL2 (s i) (s (i + 1)) * (t (i + 1) - s (i + 1))) := by
      refine Summable.of_norm_bounded (g := fun i => 4 * (s i ^ 2 + s (i + 1) ^ 2 + (t (i + 1) ^ 2 + s (i + 1) ^ 2))) ?_ ?_
      · exact (((hs_summ.add ((summable_nat_add_iff 1).mpr hs_summ)).add (((summable_nat_add_iff 1).mpr ht_adm.2.2).add ((summable_nat_add_iff 1).mpr hs_summ))).mul_left 4)
      · intro i; rw [Real.norm_eq_abs, abs_mul]
        have hmul := mul_le_mul (hbd_d i).2 (abs_sub (t (i + 1)) (s (i + 1))) (abs_nonneg _) (by positivity)
        nlinarith only [hmul, sq_nonneg (|s i| - |t (i + 1)|), sq_nonneg (|s (i + 1)| - |t (i + 1)|),
          sq_nonneg (|s i| - |s (i + 1)|), sq_abs (s i), sq_abs (s (i + 1)), sq_abs (t (i + 1)),
          abs_nonneg (s i), abs_nonneg (s (i + 1)), abs_nonneg (t (i + 1))]
    refine ⟨hsu_d1.add hsu_d2, ?_⟩
    have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N,
        (dL1 (s i) (s (i + 1)) * (t i - s i) + dL2 (s i) (s (i + 1)) * (t (i + 1) - s (i + 1))) =
        dL2 (s (N - 1)) (s N) * (t N - s N) * (if 0 < N then 1 else 0) := by
      intro N; induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        cases k with
        | zero => simp [ht_adm.1, hs0]
        | succ k' =>
          simp only [Nat.succ_pos, ↓reduceIte, mul_one, show k' + 1 + 1 - 1 = k' + 1 by omega,
            show k' + 1 - 1 = k' by omega]
          have he := hEL (k' + 1) (by omega)
          rw [show k' + 1 - 1 = k' by omega] at he
          have : dL2 (s k') (s (k' + 1)) + dL1 (s (k' + 1)) (s (k' + 1 + 1)) = 0 := by
            unfold dL2 dL1; linarith
          linear_combination (t (k' + 1) - s (k' + 1)) * this
    have hlim1 := (hsu_d1.add hsu_d2).hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N : ℕ => dL2 (s (N - 1)) (s N) * (t N - s N) * (if 0 < N then 1 else 0)) atTop (nhds 0) := by
      have hs0' : Tendsto s atTop (nhds 0) := hs_summ.tendsto_atTop_zero.sqrt |> fun h => by
        refine Metric.tendsto_atTop.mpr fun ε hε => ?_
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_summ.tendsto_atTop_zero (ε ^ 2) (by positivity)
        exact ⟨N, fun n hn => by
          have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at this
          rw [Real.dist_eq, sub_zero]; nlinarith only [this, sq_abs (s n), abs_nonneg (s n), hε]⟩
      have ht0' : Tendsto t atTop (nhds 0) := by
        refine Metric.tendsto_atTop.mpr fun ε hε => ?_
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_adm.2.2.tendsto_atTop_zero (ε ^ 2) (by positivity)
        exact ⟨N, fun n hn => by
          have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at this
          rw [Real.dist_eq, sub_zero]; nlinarith only [this, sq_abs (t n), abs_nonneg (t n), hε]⟩
      have hd2_lim : Tendsto (fun N : ℕ => dL2 (s (N - 1)) (s N)) atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using ((hs0'.abs.comp (tendsto_sub_atTop_nat 1)).add hs0'.abs).const_mul 2)
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [Real.norm_eq_abs]
        have h := (hbd_d (N - 1)).2
        rw [show N - 1 + 1 = N by omega] at h
        exact h
      have h1_lim : Tendsto (fun N : ℕ => if 0 < N then (1 : ℝ) else 0) atTop (nhds 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop 1] with N hN; rw [ite_eq_left (by omega : 0 < N)])
      have hfin := (hd2_lim.mul (ht0'.sub hs0')).mul h1_lim
      simpa using hfin
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun N => (hpart N).symm)
  have hd_summ : Summable (fun i => (t i - s i) ^ 2 + (t (i + 1) - s (i + 1)) ^ 2) := by
    have hd : Summable (fun i => (t i - s i) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by nlinarith only [sq_nonneg (t i + s i)])
        ((ht_adm.2.2.add hs_summ).mul_left 2)
    exact hd.add ((summable_nat_add_iff 1).mpr hd)
  have hsc_sum : (1 / 10 : ℝ) * ∑' i : ℕ, ((t i - s i) ^ 2 + (t (i + 1) - s (i + 1)) ^ 2) ≤
      halfE t - halfE s := by
    have hEt : Summable (fun i => edgeL (t i) (t (i + 1))) := halfE_summable ht_adm.2.1 ht_adm.2.2
    have hEs : Summable (fun i => edgeL (s i) (s (i + 1))) := halfE_summable hs_abs hs_summ
    have hsub_summ : Summable (fun i => (edgeL (t i) (t (i + 1)) - edgeL (s i) (s (i + 1))) -
        (dL1 (s i) (s (i + 1)) * (t i - s i) + dL2 (s i) (s (i + 1)) * (t (i + 1) - s (i + 1)))) :=
      (hEt.sub hEs).sub hlin_zero.1
    have hpt : ∀ i : ℕ, (1 / 10 : ℝ) * ((t i - s i) ^ 2 + (t (i + 1) - s (i + 1)) ^ 2) ≤
        (edgeL (t i) (t (i + 1)) - edgeL (s i) (s (i + 1))) -
        (dL1 (s i) (s (i + 1)) * (t i - s i) + dL2 (s i) (s (i + 1)) * (t (i + 1) - s (i + 1))) :=
      fun i => by have := (edgeL_strong_convex (hs_abs i) (hs_abs (i + 1)) (ht_adm.2.1 i) (ht_adm.2.1 (i + 1))).1; linarith
    have hle := (hd_summ.mul_left (1 / 10 : ℝ)).tsum_le_tsum hpt hsub_summ
    rw [tsum_mul_left, (hEt.sub hEs).tsum_sub hlin_zero.1, hEt.tsum_sub hEs, hlin_zero.2, sub_zero] at hle
    exact hle
  have heq_E : halfE t = halfE s := le_antisymm (ht_min s hs_adm) (hs_min t ht_adm)
  have hsum0 : ∑' i : ℕ, ((t i - s i) ^ 2 + (t (i + 1) - s (i + 1)) ^ 2) = 0 := by
    have hnn : 0 ≤ ∑' i : ℕ, ((t i - s i) ^ 2 + (t (i + 1) - s (i + 1)) ^ 2) :=
      tsum_nonneg fun i => add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  funext i
  have hi_le : (t i - s i) ^ 2 + (t (i + 1) - s (i + 1)) ^ 2 ≤ 0 := by
    rw [← hsum0]; exact hd_summ.le_tsum i (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith only [hi_le, sq_nonneg (t i - s i), sq_nonneg (t (i + 1) - s (i + 1))]

noncomputable def halfMin (a : ℝ) : ℕ → ℝ :=
  if h : |a| ≤ δ₁ then Classical.choose (half_min_exists_unique h) else fun _ => 0

noncomputable def halfH (a : ℝ) : ℝ := halfE (halfMin a)

lemma halfMin_spec {a : ℝ} (ha : |a| ≤ δ₁) :
    halfMin a ∈ halfAdm δ₁ a ∧ ∀ w ∈ halfAdm δ₁ a, halfH a ≤ halfE w := by
  unfold halfH; rw [halfMin, dite_eq_left ha]
  exact (Classical.choose_spec (half_min_exists_unique ha)).1

lemma halfMin_eq_of_min {a : ℝ} (ha : |a| ≤ δ₁) {w : ℕ → ℝ}
    (hw : w ∈ halfAdm δ₁ a) (hmin : ∀ t ∈ halfAdm δ₁ a, halfE w ≤ halfE t) :
    w = halfMin a := by
  unfold halfMin; rw [dite_eq_left ha]
  exact (Classical.choose_spec (half_min_exists_unique ha)).2 w ⟨hw, hmin⟩

lemma halfMin_zero : halfMin 0 = fun _ => 0 := by
  symm; refine halfMin_eq_of_min (by simp [δ₁_pos.le])
    ⟨rfl, fun _ => by simp [δ₁_pos.le], summable_of_ne_finset_zero (s := ∅) fun _ _ => by simp⟩
    fun t ht => ?_
  unfold halfE
  rw [show ∑' _ : ℕ, edgeL (0 : ℝ) 0 = 0 by simp [edgeL, rr_zero]]
  exact tsum_nonneg fun i => le_trans (by positivity) (edgeL_bounds (ht.2.1 i) (ht.2.1 (i + 1))).1

lemma halfH_zero : halfH 0 = 0 := by
  unfold halfH halfE; rw [halfMin_zero]; simp [edgeL, rr_zero]

lemma halfMin_neg {a : ℝ} (ha : |a| ≤ δ₁) : halfMin (-a) = fun i => -halfMin a i := by
  have hs := halfMin_spec ha
  have hev : ∀ w : ℕ → ℝ, halfE (fun i => -w i) = halfE w := fun w => by
    unfold halfE; congr 1; funext i; unfold edgeL
    simp only [neg_sq, show -w i + -w (i + 1) = -(w i + w (i + 1)) by ring, rr_neg]
  symm; refine halfMin_eq_of_min (by rwa [abs_neg])
    ⟨by simp [hs.1.1], fun i => by simpa using hs.1.2.1 i, by simpa using hs.1.2.2⟩
    fun w hw => ?_
  have hw' : (fun i => -w i) ∈ halfAdm δ₁ a :=
    ⟨by simp [hw.1], fun i => by simpa using hw.2.1 i, by simpa using hw.2.2⟩
  rw [hev, ← hev w]; exact hs.2 _ hw'

lemma halfH_neg {a : ℝ} (ha : |a| ≤ δ₁) : halfH (-a) = halfH a := by
  unfold halfH; rw [halfMin_neg ha]; unfold halfE; congr 1; funext i; unfold edgeL
  simp only [neg_sq, show -halfMin a i + -halfMin a (i + 1) = -(halfMin a i + halfMin a (i + 1)) by ring, rr_neg]

lemma halfMin_decay {a : ℝ} (ha : |a| ≤ δ₁) (i : ℕ) :
    |halfMin a i| ≤ 2 * |a| * qPow i := by
  -- Extract from `finMin a 0 m` using uniqueness of `halfMin`!
  let ext : ℕ → (ℕ → ℝ) := fun m j => if h : j ≤ m + 1 then finMin a 0 (m + 1) ⟨j, by omega⟩ else 0
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : ℕ => Set.Icc (-δ₁) δ₁)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨s, hs_mem, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (x := ext) (fun m j _ => by
      dsimp only [ext]; split_ifs with h
      · exact abs_le.mp ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).1.2.2 _)
      · exact ⟨by linarith [δ₁_pos], δ₁_pos.le⟩)
  have hs_pt : ∀ j : ℕ, Tendsto (fun n => ext (φ n) j) atTop (nhds (s j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp hφ_lim
  have hs_decay : ∀ j : ℕ, |s j| ≤ 2 * |a| * qPow j := fun j =>
    le_of_tendsto (hs_pt j).abs (by
      filter_upwards [eventually_ge_atTop j] with n hn
      have hφ_le : n ≤ φ n := hφ_mono.id_le n
      have hj : j ≤ φ n + 1 := by omega
      dsimp only [ext]; rw [dite_eq_left hj]
      simpa [abs_zero] using by
        have hd := finMin_decay (by omega : 1 ≤ φ n + 1) ha (by rw [abs_zero]; exact δ₁_pos.le) ⟨j, by omega⟩
        simp only [abs_zero, zero_mul, add_zero] at hd
        linarith [hd])
  have hs_adm : s ∈ halfAdm δ₁ a :=
    ⟨tendsto_nhds_unique (hs_pt 0) (tendsto_const_nhds.congr fun n => by
        dsimp only [ext]; rw [dite_eq_left (Nat.zero_le _)]
        exact ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).1.1).symm),
     fun j => abs_le.mpr (hs_mem j (Set.mem_univ j)),
     Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hs_decay j) 2
        rw [sq_abs] at h1
        have hq2 : qPow j ^ 2 = (1 / 9 : ℝ) ^ j := by
          unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow, sq, ← mul_pow, ← inv_pow]; ring
        nlinarith only [h1, hq2, sq_abs a])
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9) (by norm_num : (1 / 9 : ℝ) < 1)).mul_left (4 * a ^ 2))⟩
  have hs_min : ∀ w ∈ halfAdm δ₁ a, halfE s ≤ halfE w := by
    intro w hw
    have hw_sum := halfE_summable hw.2.1 hw.2.2
    refine (halfE_summable hs_adm.2.1 hs_adm.2.2).tsum_le_of_sum_range_le fun N => ?_
    have hfin_lim : Tendsto (fun n => ∑ j ∈ Finset.range N, edgeL (ext (φ n) j) (ext (φ n) (j + 1)))
        atTop (nhds (∑ j ∈ Finset.range N, edgeL (s j) (s (j + 1)))) := by
      induction N with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (edgeL_tendsto (hs_pt k) (hs_pt (k + 1)))
    have hbd : ∀ᶠ n in atTop,
        ∑ j ∈ Finset.range N, edgeL (ext (φ n) j) (ext (φ n) (j + 1)) ≤ halfE w + w (φ n) ^ 2 / 2 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      set m := φ n + 1
      have hφ_le : n ≤ φ n := hφ_mono.id_le n
      have h1 : ∑ j ∈ Finset.range N, edgeL (ext (φ n) j) (ext (φ n) (j + 1)) ≤ finE a 0 m := by
        unfold finE finF
        have hsub : ∑ j ∈ Finset.range N, edgeL (ext (φ n) j) (ext (φ n) (j + 1)) =
            ∑ j ∈ Finset.range N, (if h : j < m then edgeL (finMin a 0 m ⟨j, by omega⟩) (finMin a 0 m ⟨j + 1, by omega⟩) else 0) :=
          Finset.sum_congr rfl fun j hj => by
            rw [Finset.mem_range] at hj; rw [dite_eq_left (by omega)]
            dsimp only [ext]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        rw [hsub]
        calc _ ≤ ∑ j ∈ Finset.range m, (if h : j < m then edgeL (finMin a 0 m ⟨j, by omega⟩) (finMin a 0 m ⟨j + 1, by omega⟩) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => by
                split_ifs
                · exact le_trans (by positivity) (edgeL_bounds ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).1.2.2 _) ((finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).1.2.2 _)).1
                · norm_num
          _ = ∑ j : Fin m, edgeL (finMin a 0 m j.castSucc) (finMin a 0 m j.succ) :=
              (Finset.sum_bij (fun (j : Fin m) _ => j.val) (fun j _ => Finset.mem_range.mpr j.isLt)
                (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ => by rw [dite_eq_left j.isLt]; rfl)).symm
      let wt : Fin (m + 1) → ℝ := fun j => if j.val < m then w j.val else 0
      have hwt : wt ∈ finAdm δ₁ a 0 m :=
        ⟨by simp [wt, show 0 < m by omega, hw.1], by simp [wt],
         fun j => by dsimp only [wt]; split_ifs; exact hw.2.1 _; rw [abs_zero]; exact δ₁_pos.le⟩
      have h2 : finE a 0 m ≤ finF m wt := (finMin_spec (by omega) ha (by rw [abs_zero]; exact δ₁_pos.le)).2 hwt
      have h3 : finF m wt ≤ (∑ j ∈ Finset.range (φ n), edgeL (w j) (w (j + 1))) + w (φ n) ^ 2 / 2 := by
        unfold finF; rw [Fin.sum_univ_castSucc]
        have heq1 : ∑ j : Fin (φ n), edgeL (wt j.castSucc.castSucc) (wt j.castSucc.succ) =
            ∑ j ∈ Finset.range (φ n), edgeL (w j) (w (j + 1)) :=
          Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr j.isLt)
            (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
            (fun j _ => by
              dsimp only [wt, Fin.val_castSucc, Fin.val_succ]
              rw [ite_eq_left (by omega), ite_eq_left (by omega)])
        have hlast : edgeL (wt (Fin.last (φ n)).castSucc) (wt (Fin.last (φ n)).succ) ≤ w (φ n) ^ 2 / 2 := by
          dsimp only [wt, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
          rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          have hb := (edgeL_bounds (hw.2.1 (φ n)) (by rw [abs_zero]; exact δ₁_pos.le : |(0 : ℝ)| ≤ δ₁)).2
          linarith
        linarith
      have h4 : ∑ j ∈ Finset.range (φ n), edgeL (w j) (w (j + 1)) ≤ halfE w :=
        hw_sum.sum_le_tsum (Finset.range (φ n)) fun j _ =>
          le_trans (by positivity) (edgeL_bounds (hw.2.1 j) (hw.2.1 (j + 1))).1
      linarith
    have hrhs_lim : Tendsto (fun n => halfE w + w (φ n) ^ 2 / 2) atTop (nhds (halfE w)) := by
      simpa using tendsto_const_nhds.add ((hw.2.2.tendsto_atTop_zero.comp hφ_mono.tendsto_atTop).div_const 2)
    exact le_of_tendsto_of_tendsto hfin_lim hrhs_lim hbd
  have heq : s = halfMin a := halfMin_eq_of_min ha hs_adm hs_min
  rw [← heq]; exact hs_decay i

lemma halfMin_EL {a : ℝ} (ha : |a| ≤ δ₁) {j : ℕ} (hj : 1 ≤ j) :
    2 * halfMin a j - (3 / 8) *
      (gFun (halfMin a (j - 1) + halfMin a j) + gFun (halfMin a j + halfMin a (j + 1))) = 0 := by
  set s := halfMin a
  have hs := halfMin_spec ha
  set grad := 2 * s j - (3 / 8) * (gFun (s (j - 1) + s j) + gFun (s j + s (j + 1)))
  have hstep : ∀ u : ℝ, |s j + u| ≤ δ₁ → 0 ≤ grad * u + u ^ 2 := by
    intro u hu
    let s' := Function.update s j (s j + u)
    have hs' : s' ∈ halfAdm δ₁ a :=
      ⟨by dsimp [s']; rw [Function.update_of_ne (by omega)]; exact hs.1.1,
       fun i => by
         by_cases hi : i = j
         · subst hi; simp [s', hu]
         · dsimp only [s']; rw [Function.update_of_ne hi]; exact hs.1.2.1 i,
       (summable_nat_add_iff (j + 1)).mp (((summable_nat_add_iff (j + 1)).mpr hs.1.2.2).congr fun n => by
         dsimp [s']; rw [Function.update_of_ne (by omega)])⟩
    have hdiff : halfE s' - halfE s =
        (edgeL (s (j - 1)) (s j + u) - edgeL (s (j - 1)) (s j)) +
        (edgeL (s j + u) (s (j + 1)) - edgeL (s j) (s (j + 1))) := by
      unfold halfE
      rw [← (halfE_summable hs'.2.1 hs'.2.2).tsum_sub (halfE_summable hs.1.2.1 hs.1.2.2)]
      rw [tsum_eq_sum (s := ({j - 1, j} : Finset ℕ))]
      · rw [Finset.sum_pair (by omega)]
        dsimp only [s']
        rw [Function.update_of_ne (by omega : j - 1 ≠ j), show j - 1 + 1 = j by omega,
          Function.update_self, Function.update_of_ne (by omega : j + 1 ≠ j)]
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        dsimp only [s']
        rw [Function.update_of_ne hi.2, Function.update_of_ne (by omega : i + 1 ≠ j), sub_self]
    have hsc1 := (edgeL_strong_convex (hs.1.2.1 (j - 1)) (hs.1.2.1 j) (hs.1.2.1 (j - 1)) hu).2
    have hsc2 := (edgeL_strong_convex (hs.1.2.1 j) (hs.1.2.1 (j + 1)) hu (hs.1.2.1 (j + 1))).2
    have hle : halfE s ≤ halfE s' := hs.2 s' hs'
    have hg_eq : dL2 (s (j - 1)) (s j) + dL1 (s j) (s (j + 1)) = grad := by
      unfold dL2 dL1 grad; ring
    change halfE s ≤ halfE s' at hle
    ring_nf at hsc1 hsc2
    rw [show 1 + j = j + 1 by omega] at hsc2
    have hu_eq : u * dL2 (s (j - 1)) (s j) + u * dL1 (s j) (s (j + 1)) = grad * u := by rw [← hg_eq]; ring
    linarith
  have hbd : ∀ t : ℝ, |t| ≤ 1 / 8 → |(3 / 8 : ℝ) * gFun t| ≤ (2 / 5) * |t| := fun t ht => by
    have := (gFun_diff_bounds ht (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
    rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at this
    rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num]; linarith
  have hb1 := hbd (s (j - 1) + s j) ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hs.1.2.1 (j - 1), hs.1.2.1 j]))
  have hb2 := hbd (s j + s (j + 1)) ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hs.1.2.1 j, hs.1.2.1 (j + 1)]))
  have hb1' : |(3 / 8 : ℝ) * gFun (s (j - 1) + s j)| ≤ (4 / 5) * δ₁ :=
    hb1.trans (by have := (abs_add_le (s (j - 1)) (s j)).trans (add_le_add (hs.1.2.1 _) (hs.1.2.1 _)); linarith)
  have hb2' : |(3 / 8 : ℝ) * gFun (s j + s (j + 1))| ≤ (4 / 5) * δ₁ :=
    hb2.trans (by have := (abs_add_le (s j) (s (j + 1))).trans (add_le_add (hs.1.2.1 _) (hs.1.2.1 _)); linarith)
  have hneg_ok : -δ₁ < s j → grad ≤ 0 := by
    intro hgt; by_contra hpos; push Not at hpos
    set u := -min ((s j + δ₁) / 2) (grad / 2)
    have hu_neg : u < 0 := by dsimp [u]; linarith [lt_min (by linarith : 0 < (s j + δ₁) / 2) (by linarith : 0 < grad / 2)]
    nlinarith only [hstep u (by rw [abs_le]; constructor <;> linarith [min_le_left ((s j + δ₁) / 2) (grad / 2), (abs_le.mp (hs.1.2.1 j)).2]),
      hu_neg, hpos, min_le_right ((s j + δ₁) / 2) (grad / 2)]
  have hpos_ok : s j < δ₁ → 0 ≤ grad := by
    intro hlt; by_contra hneg; push Not at hneg
    set u := min ((δ₁ - s j) / 2) (-grad / 2)
    have hu_pos : 0 < u := lt_min (by linarith) (by linarith)
    nlinarith only [hstep u (by rw [abs_le]; constructor <;> linarith [min_le_left ((δ₁ - s j) / 2) (-grad / 2), (abs_le.mp (hs.1.2.1 j)).1]),
      hu_pos, hneg, min_le_right ((δ₁ - s j) / 2) (-grad / 2)]
  by_cases htop : s j = δ₁
  · have := hneg_ok (by linarith [δ₁_pos]); dsimp only [grad] at this ⊢; rw [htop] at this hb1' hb2'
    linarith [(abs_le.mp hb1').2, (abs_le.mp hb2').2, δ₁_pos]
  · by_cases hbot : s j = -δ₁
    · have := hpos_ok (by linarith [δ₁_pos]); dsimp only [grad] at this ⊢; rw [hbot] at this hb1' hb2'
      linarith [(abs_le.mp hb1').1, (abs_le.mp hb2').1, δ₁_pos]
    · exact le_antisymm (hneg_ok (lt_of_le_of_ne (abs_le.mp (hs.1.2.1 j)).1 (Ne.symm hbot)))
        (hpos_ok (lt_of_le_of_ne (abs_le.mp (hs.1.2.1 j)).2 htop))

lemma halfMin_sign_mono {a : ℝ} (ha : |a| ≤ δ₁) :
    (0 ≤ a → ∀ i : ℕ, 0 ≤ halfMin a i) ∧ (a ≤ 0 → ∀ i : ℕ, halfMin a i ≤ 0) := by
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ δ₁ → ∀ i : ℕ, 0 ≤ halfMin x i := by
    intro x hx0 hx1 i
    have hx : |x| ≤ δ₁ := by rw [abs_of_nonneg hx0]; exact hx1
    have hs := halfMin_spec hx
    let sp : ℕ → ℝ := fun k => |halfMin x k|
    have hsp_adm : sp ∈ halfAdm δ₁ x :=
      ⟨by dsimp [sp]; rw [hs.1.1, abs_of_nonneg hx0], fun k => by simpa [sp] using hs.1.2.1 k,
       by simpa [sp, sq_abs] using hs.1.2.2⟩
    have hle_pt : ∀ k : ℕ, edgeL (sp k) (sp (k + 1)) ≤ edgeL (halfMin x k) (halfMin x (k + 1)) := by
      intro k; unfold edgeL; dsimp [sp]; rw [sq_abs, sq_abs]
      have htri : |halfMin x k + halfMin x (k + 1)| ≤ |halfMin x k| + |halfMin x (k + 1)| := abs_add_le _ _
      have hrr : rr (|halfMin x k| + |halfMin x (k + 1)|) ≤ rr (halfMin x k + halfMin x (k + 1)) := by
        rw [← rr_abs (halfMin x k + halfMin x (k + 1))]; exact rr_anti (abs_nonneg _) htri
      linarith
    have hle_E : halfE sp ≤ halfE (halfMin x) :=
      (halfE_summable hsp_adm.2.1 hsp_adm.2.2).tsum_le_tsum hle_pt (halfE_summable hs.1.2.1 hs.1.2.2)
    have heq : sp = halfMin x := halfMin_eq_of_min hx hsp_adm fun w hw => hle_E.trans (hs.2 w hw)
    rw [← heq]; exact abs_nonneg _
  refine ⟨fun ha0 i => hpos a ha0 (by rwa [abs_of_nonneg ha0] at ha) i, fun ha0 i => ?_⟩
  have h := hpos (-a) (by linarith) (by rwa [abs_of_nonpos ha0] at ha) i
  have hn := congrFun (halfMin_neg ha) i
  linarith

/-! ### Nonlinearity `n_j`, Green kernel `(U10)`, amplitude `ampA`, and `(U2)` -/

noncomputable def halfN (a : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else
    fNonlin (halfMin a (j - 1) + halfMin a j) + fNonlin (halfMin a j + halfMin a (j + 1))

lemma halfN_bounds {a : ℝ} (ha : |a| ≤ δ₁) (j : ℕ) :
    |halfN a j| ≤ 620 * |a| ^ 3 * qPow (3 * j) := by
  by_cases hj0 : j = 0
  · subst hj0; simp only [halfN, ↓reduceIte, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg a) 3)) (zpow_pos (by norm_num) _).le
  · unfold halfN; rw [ite_eq_right hj0]
    have h1 := halfMin_decay ha (j - 1)
    have h2 := halfMin_decay ha j
    have h3 := halfMin_decay ha (j + 1)
    have hq_pos : ∀ k : ℕ, 0 < qPow k := fun k => zpow_pos (by norm_num) _
    have hqm : qPow (j - 1) = 3 * qPow j := by
      unfold qPow; rw [show -((j - 1 : ℕ) : ℤ) = -(j : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]; norm_num; ring
    have hqp : qPow (j + 1) = qPow j / 3 := by
      unfold qPow; rw [show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1 by omega, zpow_sub₀ (by norm_num)]; norm_num
    rw [hqm] at h1; rw [hqp] at h3
    have hs1 : |halfMin a (j - 1) + halfMin a j| ≤ 8 * |a| * qPow j :=
      (abs_add_le _ _).trans (by linarith)
    have hs2 : |halfMin a j + halfMin a (j + 1)| ≤ 8 * |a| * qPow j :=
      (abs_add_le _ _).trans (by nlinarith only [h2, h3, hq_pos j, abs_nonneg a])
    have hab1 : |halfMin a (j - 1) + halfMin a j| ≤ 1 / 8 :=
      (abs_add_le (halfMin a (j - 1)) (halfMin a j)).trans
        (by have h1' := (halfMin_spec ha).1.2.1 (j - 1); have h2' := (halfMin_spec ha).1.2.1 j
            unfold δ₁ at h1' h2'; linarith)
    have hab2 : |halfMin a j + halfMin a (j + 1)| ≤ 1 / 8 :=
      (abs_add_le (halfMin a j) (halfMin a (j + 1))).trans
        (by have h1' := (halfMin_spec ha).1.2.1 j; have h2' := (halfMin_spec ha).1.2.1 (j + 1)
            unfold δ₁ at h1' h2'; linarith)
    have hf1 := fNonlin_abs_le hab1
    have hf2 := fNonlin_abs_le hab2
    have hq3 : qPow j ^ 3 = qPow (3 * j) := by
      unfold qPow; rw [pow_succ, sq, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
    have hcube1 : |halfMin a (j - 1) + halfMin a j| ^ 3 ≤ 512 * |a| ^ 3 * qPow (3 * j) := by
      calc _ ≤ (8 * |a| * qPow j) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hs1 3
        _ = 512 * |a| ^ 3 * qPow j ^ 3 := by ring
        _ = 512 * |a| ^ 3 * qPow (3 * j) := by rw [hq3]
    have hcube2 : |halfMin a j + halfMin a (j + 1)| ^ 3 ≤ 512 * |a| ^ 3 * qPow (3 * j) := by
      calc _ ≤ (8 * |a| * qPow j) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hs2 3
        _ = 512 * |a| ^ 3 * qPow j ^ 3 := by ring
        _ = 512 * |a| ^ 3 * qPow (3 * j) := by rw [hq3]
    have htri := abs_add_le (fNonlin (halfMin a (j - 1) + halfMin a j)) (fNonlin (halfMin a j + halfMin a (j + 1)))
    have hnn : 0 ≤ |a| ^ 3 * qPow (3 * j) := mul_nonneg (pow_nonneg (abs_nonneg a) 3) (hq_pos _).le
    nlinarith only [htri, hf1, hf2, hcube1, hcube2, hnn]

lemma halfN_neg {a : ℝ} (ha : |a| ≤ δ₁) (j : ℕ) : halfN (-a) j = -halfN a j := by
  by_cases hj0 : j = 0
  · subst hj0; simp [halfN]
  · unfold halfN; rw [ite_eq_right hj0, ite_eq_right hj0, halfMin_neg ha]
    rw [show -halfMin a (j - 1) + -halfMin a j = -(halfMin a (j - 1) + halfMin a j) by ring,
      show -halfMin a j + -halfMin a (j + 1) = -(halfMin a j + halfMin a (j + 1)) by ring,
      fNonlin_neg, fNonlin_neg]; ring

lemma halfMin_mono_lip {a1 a2 : ℝ} (ha1 : |a1| ≤ δ₁) (ha2 : |a2| ≤ δ₁) :
    (a1 ≤ a2 → ∀ j : ℕ, halfMin a1 j ≤ halfMin a2 j) ∧
    (∀ j : ℕ, |halfMin a2 j - halfMin a1 j| ≤ |a2 - a1|) := by
  set d : ℕ → ℝ := fun j => halfMin a2 j - halfMin a1 j
  have hEL_diff : ∀ j : ℕ, 1 ≤ j →
      2 * d j = (3 / 8 : ℝ) * ((gFun (halfMin a2 (j - 1) + halfMin a2 j) - gFun (halfMin a1 (j - 1) + halfMin a1 j)) +
        (gFun (halfMin a2 j + halfMin a2 (j + 1)) - gFun (halfMin a1 j + halfMin a1 (j + 1)))) := by
    intro j hj; have h1 := halfMin_EL ha1 hj; have h2 := halfMin_EL ha2 hj; dsimp [d]; linarith
  have hd_lim : Tendsto d atTop (nhds 0) := by
    have hlim : ∀ a : ℝ, |a| ≤ δ₁ → Tendsto (halfMin a) atTop (nhds 0) := fun a ha => by
      refine squeeze_zero_norm (halfMin_decay ha) ?_
      have hq : Tendsto (fun j : ℕ => (1 / 3 : ℝ) ^ j) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun j : ℕ => 2 * |a| * qPow j) = fun j : ℕ => 2 * |a| * (1 / 3 : ℝ) ^ j := by
        ext j; unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [heq]; simpa using hq.const_mul (2 * |a|)
    simpa [d] using (hlim a2 ha2).sub (hlim a1 ha1)
  have hmono : a1 ≤ a2 → ∀ j : ℕ, halfMin a1 j ≤ halfMin a2 j := by
    intro hle; by_contra hnot; push Not at hnot
    obtain ⟨j0, hj0⟩ := hnot
    have hneg : d j0 < 0 := by dsimp [d]; linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd_lim (-d j0) (by linarith)
    have hge_outside : ∀ j : ℕ, N ≤ j → d j0 < d j := fun j hj => by
      have := hN j hj; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith
    obtain ⟨jm, _, hjm⟩ := Finset.exists_min_image (Finset.range (max N (j0 + 1))) d
      (Finset.nonempty_range_iff.mpr (by omega))
    have hjm_min : ∀ j : ℕ, d jm ≤ d j := fun j => by
      by_cases hj : j < max N (j0 + 1)
      · exact hjm j (Finset.mem_range.mpr hj)
      · have := hge_outside j (by omega)
        have h0 := hjm j0 (Finset.mem_range.mpr (by omega))
        linarith
    have hjm_neg : d jm < 0 := lt_of_le_of_lt (hjm j0 (Finset.mem_range.mpr (by omega))) hneg
    have hjm_pos : 1 ≤ jm := by
      by_contra h0; have hjm0 : jm = 0 := by omega
      dsimp only [d] at hjm_neg; rw [hjm0, (halfMin_spec ha2).1.1, (halfMin_spec ha1).1.1] at hjm_neg; linarith
    have hg_lb : ∀ x y : ℝ, |x| ≤ 1 / 8 → |y| ≤ 1 / 8 → 2 * d jm ≤ x - y →
        (4 / 5 : ℝ) * d jm ≤ (3 / 8 : ℝ) * (gFun x - gFun y) := by
      intro x y hx hy hxy
      by_cases hnonneg : y ≤ x
      · have hpos : 0 ≤ gFun x - gFun y := by
          have hd := (gFun_diff_bounds hx hy).1
          have hfn : 0 ≤ fNonlin x - fNonlin y :=
            sub_nonneg.mpr (fNonlin_mono (abs_le.mp hy) (abs_le.mp hx) hnonneg)
          unfold fNonlin at hfn; linarith
        linarith
      · push Not at hnonneg
        have hgd := (gFun_diff_bounds hx hy).1
        rw [show |x - y| = y - x by rw [abs_of_neg (sub_neg.mpr hnonneg)]; ring] at hgd
        have hle_g : -(16 / 15 : ℝ) * (y - x) ≤ gFun x - gFun y := by linarith [(abs_le.mp hgd).1]
        linarith
    have hs1_bd : ∀ a : ℝ, |a| ≤ δ₁ → ∀ k : ℕ, |halfMin a k + halfMin a (k + 1)| ≤ 1 / 8 := fun a ha k =>
      (abs_add_le (halfMin a k) (halfMin a (k + 1))).trans
        (by have h1' := (halfMin_spec ha).1.2.1 k; have h2' := (halfMin_spec ha).1.2.1 (k + 1)
            unfold δ₁ at h1' h2'; linarith)
    have hL1 := hg_lb (halfMin a2 (jm - 1) + halfMin a2 jm) (halfMin a1 (jm - 1) + halfMin a1 jm)
      (by simpa [show jm - 1 + 1 = jm by omega] using hs1_bd a2 ha2 (jm - 1))
      (by simpa [show jm - 1 + 1 = jm by omega] using hs1_bd a1 ha1 (jm - 1))
      (by have := hjm_min (jm - 1); dsimp [d] at this ⊢; linarith)
    have hL2 := hg_lb (halfMin a2 jm + halfMin a2 (jm + 1)) (halfMin a1 jm + halfMin a1 (jm + 1))
      (hs1_bd a2 ha2 jm) (hs1_bd a1 ha1 jm)
      (by have := hjm_min (jm + 1); dsimp [d] at this ⊢; linarith)
    linarith [hEL_diff jm hjm_pos]
  have hlip : ∀ j : ℕ, |d j| ≤ |a2 - a1| := by
    by_contra hnot; push Not at hnot
    obtain ⟨j0, hj0⟩ := hnot
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd_lim |d j0| (by linarith [abs_nonneg (a2 - a1)])
    have hlt_out : ∀ j : ℕ, N ≤ j → |d j| < |d j0| := fun j hj => by
      have := hN j hj; rwa [Real.dist_eq, sub_zero] at this
    obtain ⟨jm, _, hjm⟩ := Finset.exists_max_image (Finset.range (max N (j0 + 1))) (fun j => |d j|)
      (Finset.nonempty_range_iff.mpr (by omega))
    have hjm_max : ∀ j : ℕ, |d j| ≤ |d jm| := fun j => by
      by_cases hj : j < max N (j0 + 1)
      · exact hjm j (Finset.mem_range.mpr hj)
      · exact (hlt_out j (by omega)).le.trans (hjm j0 (Finset.mem_range.mpr (by omega)))
    have hjm_gt : |a2 - a1| < |d jm| := lt_of_lt_of_le hj0 (hjm j0 (Finset.mem_range.mpr (by omega)))
    have hjm_pos : 1 ≤ jm := by
      by_contra h0; have hjm0 : jm = 0 := by omega
      dsimp only [d] at hjm_gt; rw [hjm0, (halfMin_spec ha2).1.1, (halfMin_spec ha1).1.1] at hjm_gt; linarith
    have hs1_bd : ∀ a : ℝ, |a| ≤ δ₁ → ∀ k : ℕ, |halfMin a k + halfMin a (k + 1)| ≤ 1 / 8 := fun a ha k =>
      (abs_add_le (halfMin a k) (halfMin a (k + 1))).trans
        (by have h1' := (halfMin_spec ha).1.2.1 k; have h2' := (halfMin_spec ha).1.2.1 (k + 1)
            unfold δ₁ at h1' h2'; linarith)
    have hg1 := (gFun_diff_bounds
      (by simpa [show jm - 1 + 1 = jm by omega] using hs1_bd a2 ha2 (jm - 1))
      (by simpa [show jm - 1 + 1 = jm by omega] using hs1_bd a1 ha1 (jm - 1))).1
    have hg2 := (gFun_diff_bounds (hs1_bd a2 ha2 jm) (hs1_bd a1 ha1 jm)).1
    have hE := congrArg abs (hEL_diff jm hjm_pos)
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at hE
    have htri := abs_add_le
      (gFun (halfMin a2 (jm - 1) + halfMin a2 jm) - gFun (halfMin a1 (jm - 1) + halfMin a1 jm))
      (gFun (halfMin a2 jm + halfMin a2 (jm + 1)) - gFun (halfMin a1 jm + halfMin a1 (jm + 1)))
    have ht1 : |(halfMin a2 (jm - 1) + halfMin a2 jm) - (halfMin a1 (jm - 1) + halfMin a1 jm)| ≤ |d (jm - 1)| + |d jm| := by
      simpa [d, add_sub_add_comm] using abs_add_le (d (jm - 1)) (d jm)
    have ht2 : |(halfMin a2 jm + halfMin a2 (jm + 1)) - (halfMin a1 jm + halfMin a1 (jm + 1))| ≤ |d jm| + |d (jm + 1)| := by
      simpa [d, add_sub_add_comm] using abs_add_le (d jm) (d (jm + 1))
    linarith [hjm_max (jm - 1), hjm_max (jm + 1), abs_nonneg (a2 - a1)]
  exact ⟨hmono, hlip⟩

lemma halfN_mono {a1 a2 : ℝ} (ha1 : |a1| ≤ δ₁) (ha2 : |a2| ≤ δ₁) (hle : a1 ≤ a2) (j : ℕ) :
    halfN a1 j ≤ halfN a2 j := by
  by_cases hj0 : j = 0
  · subst hj0; simp [halfN]
  · unfold halfN; rw [ite_eq_right hj0, ite_eq_right hj0]
    have hm := (halfMin_mono_lip ha1 ha2).1 hle
    have hs : ∀ a : ℝ, |a| ≤ δ₁ → ∀ k : ℕ, |halfMin a k + halfMin a (k + 1)| ≤ 1 / 8 := fun a ha k =>
      (abs_add_le (halfMin a k) (halfMin a (k + 1))).trans
        (by have h1' := (halfMin_spec ha).1.2.1 k; have h2' := (halfMin_spec ha).1.2.1 (k + 1)
            unfold δ₁ at h1' h2'; linarith)
    have h1 := fNonlin_mono
      (abs_le.mp (by simpa [show j - 1 + 1 = j by omega] using hs a1 ha1 (j - 1)))
      (abs_le.mp (by simpa [show j - 1 + 1 = j by omega] using hs a2 ha2 (j - 1)))
      (add_le_add (hm (j - 1)) (hm j))
    have h2 := fNonlin_mono (abs_le.mp (hs a1 ha1 j)) (abs_le.mp (hs a2 ha2 j))
      (add_le_add (hm j) (hm (j + 1)))
    linarith

/-! ### Green-kernel representation `(U10)` and amplitude `ampA` -/

noncomputable def halfGreen (i j : ℕ) : ℝ :=
  ((3 : ℝ) ^ (-((if i ≤ j then j - i else i - j : ℕ) : ℤ)) - (3 : ℝ) ^ (-((i + j : ℕ) : ℤ))) / (8 / 3)

noncomputable def ampWeight (j : ℕ) : ℝ :=
  ((3 : ℝ) ^ (j : ℤ) - (3 : ℝ) ^ (-(j : ℤ))) / (8 / 3)

lemma halfGreen_nonneg (i j : ℕ) : 0 ≤ halfGreen i j := by
  unfold halfGreen
  refine div_nonneg ?_ (by norm_num)
  have h1 : -((i + j : ℕ) : ℤ) ≤ -((if i ≤ j then j - i else i - j : ℕ) : ℤ) := by split_ifs <;> omega
  linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h1]

lemma halfGreen_le_qPow (i j : ℕ) :
    halfGreen i j ≤ (3 / 8 : ℝ) * qPow (if i ≤ j then j - i else i - j) := by
  unfold halfGreen qPow
  have hpos := zpow_pos (by norm_num : (0 : ℝ) < 3) (-((i + j : ℕ) : ℤ))
  linarith

lemma ampWeight_nonneg (j : ℕ) : 0 ≤ ampWeight j := by
  unfold ampWeight
  exact div_nonneg (by
    linarith [one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 3) (show (0 : ℤ) ≤ j by omega),
      zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (show -(j : ℤ) ≤ 0 by omega)]) (by norm_num)

lemma ampWeight_le (j : ℕ) : ampWeight j ≤ (3 / 8 : ℝ) * (3 : ℝ) ^ (j : ℤ) := by
  unfold ampWeight
  have := zpow_pos (by norm_num : (0 : ℝ) < 3) (-(j : ℤ))
  linarith

lemma halfMin_green_rep {a : ℝ} (ha : |a| ≤ δ₁) (i : ℕ) :
    halfMin a i = qPow i * a + ∑' j : ℕ, halfGreen i j * halfN a j := by
  have hsumm : ∀ k : ℕ, Summable (fun j : ℕ => halfGreen k j * halfN a j) := fun k => by
    refine Summable.of_norm_bounded (g := fun j : ℕ => 300 * |a| ^ 3 * (1 / 27 : ℝ) ^ j)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 27) (by norm_num : (1 / 27 : ℝ) < 1)).mul_left _) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfGreen_nonneg k j)]
    have hg : halfGreen k j ≤ 3 / 8 :=
      (halfGreen_le_qPow k j).trans (by
        have : qPow (if k ≤ j then j - k else k - j) ≤ 1 := by
          unfold qPow; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        linarith)
    have hn := halfN_bounds ha j
    have hq3 : qPow (3 * j) = (1 / 27 : ℝ) ^ j := qPow_three_mul_eq j
    rw [hq3] at hn
    calc _ ≤ (3 / 8 : ℝ) * (620 * |a| ^ 3 * (1 / 27 : ℝ) ^ j) :=
          mul_le_mul hg hn (abs_nonneg _) (by norm_num)
      _ ≤ 300 * |a| ^ 3 * (1 / 27 : ℝ) ^ j := by
          nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 27) j, pow_nonneg (abs_nonneg a) 3]
  let rhs : ℕ → ℝ := fun k => qPow k * a + ∑' j : ℕ, halfGreen k j * halfN a j
  have hrhs0 : rhs 0 = a := by
    simp [rhs, qPow, show ∀ j, halfGreen 0 j = 0 from fun j => by unfold halfGreen; simp]
  have hrec : ∀ k : ℕ, 1 ≤ k → (10 / 3 : ℝ) * rhs k - rhs (k - 1) - rhs (k + 1) = halfN a k := by
    intro k hk
    have hq_rec : (10 / 3 : ℝ) * qPow k - qPow (k - 1) - qPow (k + 1) = 0 := by
      unfold qPow
      rw [show -((k - 1 : ℕ) : ℤ) = -(k : ℤ) + 1 by omega, show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega,
        zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num)]; norm_num; ring
    have hg_rec : ∀ j : ℕ, (10 / 3 : ℝ) * halfGreen k j - halfGreen (k - 1) j - halfGreen (k + 1) j =
        if j = k then 1 else 0 := by
      intro j
      unfold halfGreen
      have hp_sub : ∀ n : ℤ, (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ n / 3 := fun n => by rw [zpow_sub₀ (by norm_num)]; norm_num
      have hp_add : ∀ n : ℤ, (3 : ℝ) ^ (n + 1) = (3 : ℝ) ^ n * 3 := fun n => by rw [zpow_add₀ (by norm_num)]; norm_num
      by_cases h1 : j < k - 1
      · rw [ite_eq_right (by omega : j ≠ k),
          ite_eq_right (by omega : ¬(k ≤ j)), ite_eq_right (by omega : ¬(k - 1 ≤ j)), ite_eq_right (by omega : ¬(k + 1 ≤ j))]
        have e1 : -((k - 1 - j : ℕ) : ℤ) = -((k - j : ℕ) : ℤ) + 1 := by omega
        have e2 : -((k + 1 - j : ℕ) : ℤ) = -((k - j : ℕ) : ℤ) - 1 := by omega
        have e3 : -((k - 1 + j : ℕ) : ℤ) = -((k + j : ℕ) : ℤ) + 1 := by omega
        have e4 : -((k + 1 + j : ℕ) : ℤ) = -((k + j : ℕ) : ℤ) - 1 := by omega
        rw [e1, e2, e3, e4, hp_add, hp_sub, hp_add, hp_sub]; ring
      · by_cases h1' : j = k - 1
        · rw [ite_eq_right (by omega : j ≠ k),
            ite_eq_right (by omega : ¬(k ≤ j)), ite_eq_left (by omega : k - 1 ≤ j), ite_eq_right (by omega : ¬(k + 1 ≤ j))]
          have e1 : -((k - j : ℕ) : ℤ) = -1 := by omega
          have e2 : -((j - (k - 1) : ℕ) : ℤ) = 0 := by omega
          have e3 : -((k + 1 - j : ℕ) : ℤ) = -2 := by omega
          have e4 : -((k - 1 + j : ℕ) : ℤ) = -((k + j : ℕ) : ℤ) + 1 := by omega
          have e5 : -((k + 1 + j : ℕ) : ℤ) = -((k + j : ℕ) : ℤ) - 1 := by omega
          rw [e1, e2, e3, e4, e5, hp_add, hp_sub]; norm_num; ring
        · by_cases h2 : k < j
          · rw [ite_eq_right (by omega : j ≠ k),
              ite_eq_left (by omega : k ≤ j), ite_eq_left (by omega : k - 1 ≤ j), ite_eq_left (by omega : k + 1 ≤ j)]
            have e1 : -((j - (k - 1) : ℕ) : ℤ) = -((j - k : ℕ) : ℤ) - 1 := by omega
            have e2 : -((j - (k + 1) : ℕ) : ℤ) = -((j - k : ℕ) : ℤ) + 1 := by omega
            have e3 : -((k - 1 + j : ℕ) : ℤ) = -((k + j : ℕ) : ℤ) + 1 := by omega
            have e4 : -((k + 1 + j : ℕ) : ℤ) = -((k + j : ℕ) : ℤ) - 1 := by omega
            rw [e1, e2, e3, e4, hp_sub, hp_add, hp_add, hp_sub]; ring
          · have hjk : j = k := by omega
            rw [hjk, ite_eq_left rfl,
              ite_eq_left le_rfl, ite_eq_left (by omega : k - 1 ≤ k), ite_eq_right (by omega : ¬(k + 1 ≤ k))]
            have e1 : -((k - (k - 1) : ℕ) : ℤ) = -1 := by omega
            have e2 : -((k + 1 - k : ℕ) : ℤ) = -1 := by omega
            have e3 : -((k - k : ℕ) : ℤ) = 0 := by omega
            have e4 : -((k - 1 + k : ℕ) : ℤ) = -((k + k : ℕ) : ℤ) + 1 := by omega
            have e5 : -((k + 1 + k : ℕ) : ℤ) = -((k + k : ℕ) : ℤ) - 1 := by omega
            rw [e1, e2, e3, e4, e5, hp_add, hp_sub]; norm_num; ring
    have hs1 := (hsumm k).mul_left (10 / 3 : ℝ)
    have hsum_eq : (10 / 3 : ℝ) * (∑' j, halfGreen k j * halfN a j) -
        (∑' j, halfGreen (k - 1) j * halfN a j) - (∑' j, halfGreen (k + 1) j * halfN a j) =
        ∑' j, ((10 / 3 : ℝ) * halfGreen k j - halfGreen (k - 1) j - halfGreen (k + 1) j) * halfN a j := by
      rw [← tsum_mul_left, ← hs1.tsum_sub (hsumm (k - 1)), ← (hs1.sub (hsumm (k - 1))).tsum_sub (hsumm (k + 1))]
      congr 1; funext j; ring
    have hval : ∑' j, (if j = k then (1 : ℝ) else 0) * halfN a j = halfN a k := by
      rw [tsum_eq_single k (fun j hj => by simp [hj])]; simp
    dsimp [rhs]
    calc _ = ((10 / 3 : ℝ) * qPow k - qPow (k - 1) - qPow (k + 1)) * a +
            ((10 / 3 : ℝ) * (∑' j, halfGreen k j * halfN a j) -
              (∑' j, halfGreen (k - 1) j * halfN a j) - (∑' j, halfGreen (k + 1) j * halfN a j)) := by ring
      _ = halfN a k := by rw [hq_rec, zero_mul, zero_add, hsum_eq]; simp_rw [hg_rec]; exact hval
  let d : ℕ → ℝ := fun k => halfMin a k - rhs k
  have hd0 : d 0 = 0 := by simp [d, hrhs0, (halfMin_spec ha).1.1]
  have hd_rec : ∀ k : ℕ, 1 ≤ k → (10 / 3 : ℝ) * d k = d (k - 1) + d (k + 1) := by
    intro k hk
    have hEL := halfMin_EL ha hk
    have hn_eq : (10 / 3 : ℝ) * halfMin a k - halfMin a (k - 1) - halfMin a (k + 1) = halfN a k := by
      unfold halfN; rw [ite_eq_right (by omega)]; unfold fNonlin; linarith
    have hr := hrec k hk
    dsimp [d]; linarith
  have hd_lim : Tendsto d atTop (nhds 0) := by
    have h1 : Tendsto (halfMin a) atTop (nhds 0) := by
      refine squeeze_zero_norm (halfMin_decay ha) ?_
      have heq : (fun j : ℕ => 2 * |a| * qPow j) = fun j : ℕ => 2 * |a| * (1 / 3 : ℝ) ^ j := by
        ext j; unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [heq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).const_mul (2 * |a|)
    have h2 : Tendsto rhs atTop (nhds 0) := by
      have hq : Tendsto (fun k : ℕ => qPow k * a) atTop (nhds 0) := by
        have heq : (fun j : ℕ => qPow j * a) = fun j : ℕ => (1 / 3 : ℝ) ^ j * a := by
          ext j; unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [heq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).mul_const a
      have hsum_z : Tendsto (fun k : ℕ => ∑' j : ℕ, halfGreen k j * halfN a j) atTop (nhds 0) := by
        refine squeeze_zero_norm (fun k => ?_)
          (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).const_mul (3000 * |a| ^ 3))
        rw [Real.norm_eq_abs]
        have hbd : ∀ j : ℕ, |halfGreen k j * halfN a j| ≤
            250 * |a| ^ 3 * qPow (if k ≤ j then j - k else k - j) * qPow (3 * j) := fun j => by
          rw [abs_mul, abs_of_nonneg (halfGreen_nonneg k j)]
          have hnn : 0 ≤ (3 / 8 : ℝ) * qPow (if k ≤ j then j - k else k - j) :=
            mul_nonneg (by norm_num) (zpow_pos (by norm_num) _).le
          have hmul := mul_le_mul (halfGreen_le_qPow k j) (halfN_bounds ha j) (abs_nonneg _) hnn
          have hprod_nn : 0 ≤ |a| ^ 3 * qPow (if k ≤ j then j - k else k - j) * qPow (3 * j) :=
            mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg a) 3) (zpow_pos (by norm_num) _).le)
              (zpow_pos (by norm_num) _).le
          have hrew : (3 / 8 : ℝ) * qPow (if k ≤ j then j - k else k - j) * (620 * |a| ^ 3 * qPow (3 * j)) =
              (2325 / 10 : ℝ) * (|a| ^ 3 * qPow (if k ≤ j then j - k else k - j) * qPow (3 * j)) := by ring
          rw [hrew] at hmul; nlinarith only [hmul, hprod_nn]
        have hprod : ∀ j : ℕ, qPow (if k ≤ j then j - k else k - j) * qPow (3 * j) ≤ qPow k * (1 / 9 : ℝ) ^ j := fun j => by
          unfold qPow
          rw [← zpow_add₀ (by norm_num), one_div_nine_pow_eq j, ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by split_ifs <;> omega)
        have hgeom : ∑' j : ℕ, (1 / 9 : ℝ) ^ j = 9 / 8 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        have hmaj : Summable (fun j : ℕ => 250 * |a| ^ 3 * qPow k * (1 / 9 : ℝ) ^ j) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        calc |∑' j, halfGreen k j * halfN a j|
            ≤ ∑' j, |halfGreen k j * halfN a j| := abs_tsum_le (hsumm k).abs
          _ ≤ ∑' j, 250 * |a| ^ 3 * qPow k * (1 / 9 : ℝ) ^ j :=
              (hsumm k).abs.tsum_le_tsum (fun j => (hbd j).trans (by
                have := mul_le_mul_of_nonneg_left (hprod j) (by positivity : 0 ≤ 250 * |a| ^ 3)
                linarith)) hmaj
          _ = 250 * |a| ^ 3 * qPow k * (9 / 8) := by rw [tsum_mul_left, hgeom]
          _ ≤ 3000 * |a| ^ 3 * (1 / 3 : ℝ) ^ k := by
              have hqk : qPow k = (1 / 3 : ℝ) ^ k := by unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
              have hinv : (1 / 3 : ℝ) ^ k = (3 ^ k)⁻¹ := by rw [one_div, inv_pow]
              rw [hqk, hinv]
              nlinarith only [pow_nonneg (abs_nonneg a) 3, inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k)]
      simpa [rhs] using hq.add hsum_z
    simpa [d] using h1.sub h2
  have hd_zero : d i = 0 := by
    by_contra hne
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd_lim |d i| (abs_pos.mpr hne)
    obtain ⟨jm, _, hjm⟩ := Finset.exists_max_image (Finset.range (max N (i + 1))) (fun k => |d k|)
      (Finset.nonempty_range_iff.mpr (by omega))
    have hjm_max : ∀ k : ℕ, |d k| ≤ |d jm| := fun k => by
      by_cases hk : k < max N (i + 1)
      · exact hjm k (Finset.mem_range.mpr hk)
      · have := hN k (by omega); rw [Real.dist_eq, sub_zero] at this
        exact this.le.trans (hjm i (Finset.mem_range.mpr (by omega)))
    have hjm_pos : 0 < |d jm| := lt_of_lt_of_le (abs_pos.mpr hne) (hjm i (Finset.mem_range.mpr (by omega)))
    have hj_ge1 : 1 ≤ jm := by
      by_contra h0; have hjm0 : jm = 0 := by omega
      rw [hjm0, hd0, abs_zero] at hjm_pos; linarith
    have he := congrArg abs (hd_rec jm hj_ge1)
    rw [abs_mul, show |(10 / 3 : ℝ)| = 10 / 3 by norm_num] at he
    linarith [abs_add_le (d (jm - 1)) (d (jm + 1)), hjm_max (jm - 1), hjm_max (jm + 1)]
  dsimp [d, rhs] at hd_zero; linarith

noncomputable def ampA0 (a : ℝ) : ℝ := a + ∑' j : ℕ, ampWeight j * halfN a j

noncomputable def ampA (a : ℝ) : ℝ :=
  if a < -δ₁ then ampA0 (-δ₁) + (a + δ₁)
  else if a ≤ δ₁ then ampA0 a
  else ampA0 δ₁ + (a - δ₁)

lemma ampA0_summable {a : ℝ} (ha : |a| ≤ δ₁) :
    Summable (fun j : ℕ => ampWeight j * halfN a j) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => 250 * |a| ^ 3 * (1 / 9 : ℝ) ^ j)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ampWeight_nonneg j)]
  have hp : (3 : ℝ) ^ (j : ℤ) * qPow (3 * j) = (1 / 9 : ℝ) ^ j := qPow_two_mul_eq j
  calc _ ≤ ((3 / 8 : ℝ) * (3 : ℝ) ^ (j : ℤ)) * (620 * |a| ^ 3 * qPow (3 * j)) :=
        mul_le_mul (ampWeight_le j) (halfN_bounds ha j) (abs_nonneg _) (by positivity)
    _ = (2325 / 10 : ℝ) * |a| ^ 3 * ((3 : ℝ) ^ (j : ℤ) * qPow (3 * j)) := by ring
    _ ≤ 250 * |a| ^ 3 * (1 / 9 : ℝ) ^ j := by
        rw [hp]; nlinarith only [pow_nonneg (abs_nonneg a) 3, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) j]

lemma ampA0_neg {a : ℝ} (ha : |a| ≤ δ₁) : ampA0 (-a) = -ampA0 a := by
  unfold ampA0
  have h1 : (fun j => ampWeight j * halfN (-a) j) = fun j => -(ampWeight j * halfN a j) := by
    ext j; rw [halfN_neg ha]; ring
  rw [h1, tsum_neg]; ring

lemma ampA0_bounds {a : ℝ} (ha : |a| ≤ δ₁) :
    |a| ≤ |ampA0 a| ∧ |ampA0 a - a| ≤ 300 * |a| ^ 3 := by
  have hdiff : |ampA0 a - a| ≤ 300 * |a| ^ 3 := by
    unfold ampA0; rw [add_sub_cancel_left]
    have hmaj : Summable (fun j : ℕ => 250 * |a| ^ 3 * (1 / 9 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hbd : ∀ j : ℕ, |ampWeight j * halfN a j| ≤ 250 * |a| ^ 3 * (1 / 9 : ℝ) ^ j := fun j => by
      rw [abs_mul, abs_of_nonneg (ampWeight_nonneg j)]
      have hp : (3 : ℝ) ^ (j : ℤ) * qPow (3 * j) = (1 / 9 : ℝ) ^ j := qPow_two_mul_eq j
      calc _ ≤ ((3 / 8 : ℝ) * (3 : ℝ) ^ (j : ℤ)) * (620 * |a| ^ 3 * qPow (3 * j)) :=
            mul_le_mul (ampWeight_le j) (halfN_bounds ha j) (abs_nonneg _) (by positivity)
        _ = (2325 / 10 : ℝ) * |a| ^ 3 * (1 / 9 : ℝ) ^ j := by rw [← hp]; ring
        _ ≤ _ := by nlinarith only [pow_nonneg (abs_nonneg a) 3, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) j]
    calc |∑' j, ampWeight j * halfN a j|
        ≤ ∑' j, |ampWeight j * halfN a j| := abs_tsum_le (ampA0_summable ha).abs
      _ ≤ ∑' j, 250 * |a| ^ 3 * (1 / 9 : ℝ) ^ j := (ampA0_summable ha).abs.tsum_le_tsum hbd hmaj
      _ = 250 * |a| ^ 3 * (9 / 8) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      _ ≤ 300 * |a| ^ 3 := by nlinarith only [pow_nonneg (abs_nonneg a) 3]
  have hge : |a| ≤ |ampA0 a| := by
    have h0' : |(0 : ℝ)| ≤ δ₁ := by rw [abs_zero]; exact δ₁_pos.le
    rcases le_or_gt 0 a with hp | hn
    · have hnn : 0 ≤ ∑' j, ampWeight j * halfN a j :=
        tsum_nonneg fun j => mul_nonneg (ampWeight_nonneg j) (by
          have := halfN_mono h0' ha hp j; simpa [halfN, halfMin_zero, fNonlin_zero] using this)
      unfold ampA0; rw [abs_of_nonneg hp, abs_of_nonneg (by linarith)]; linarith
    · have h := ampA0_neg ha
      have hnn : 0 ≤ ∑' j, ampWeight j * halfN (-a) j := tsum_nonneg fun j =>
        mul_nonneg (ampWeight_nonneg j) (by
          have hnm := halfN_mono (a1 := 0) (a2 := -a) h0' (by rwa [abs_neg]) (by linarith) j
          have hz0 : halfN 0 j = 0 := by unfold halfN; split_ifs; rfl; simp [halfMin_zero, fNonlin_zero]
          linarith)
      have ha' : -a ≤ ampA0 (-a) := by unfold ampA0; linarith
      rw [h] at ha'; rw [abs_of_neg hn, abs_of_neg (by linarith)]; linarith
  exact ⟨hge, hdiff⟩

lemma ampA_props :
    Continuous ampA ∧ StrictMono ampA ∧
    (∀ a : ℝ, ampA (-a) = -ampA a) ∧
    (∀ a : ℝ, |a| ≤ δ₀ → |a| ≤ |ampA a| ∧ |ampA a - a| ≤ 300 * |a| ^ 3) := by
  have hcont0 : ContinuousOn ampA0 (Set.Icc (-δ₁) δ₁) := by
    refine continuousOn_id.add ?_
    refine continuousOn_tsum (u := fun j : ℕ => 250 * δ₁ ^ 3 * (1 / 9 : ℝ) ^ j)
      (fun j => ?_) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (fun j a ha => ?_)
    · by_cases hj0 : j = 0
      · subst hj0; simp [halfN]; exact continuousOn_const
      · have hcm : ∀ k : ℕ, ContinuousOn (fun a : ℝ => halfMin a k) (Set.Icc (-δ₁) δ₁) := fun k a ha =>
          Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε, hε, fun b hb hdb => by
            rw [Real.dist_eq] at hdb ⊢
            exact ((halfMin_mono_lip (abs_le.mpr ha) (abs_le.mpr hb)).2 k).trans_lt hdb⟩
        have hcf : ContinuousOn fNonlin (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) := fun t ht =>
          (hasDerivAt_fNonlin (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).continuousAt.continuousWithinAt
        have hmap : ∀ k : ℕ, Set.MapsTo (fun a : ℝ => halfMin a k + halfMin a (k + 1)) (Set.Icc (-δ₁) δ₁) (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) :=
          fun k a ha => abs_le.mp ((abs_add_le (halfMin a k) (halfMin a (k + 1))).trans (by
            have h1' := (halfMin_spec (abs_le.mpr ha)).1.2.1 k
            have h2' := (halfMin_spec (abs_le.mpr ha)).1.2.1 (k + 1)
            unfold δ₁ at h1' h2'; linarith))
        have hfn_c : ContinuousOn (fun a : ℝ => fNonlin (halfMin a (j - 1) + halfMin a j) + fNonlin (halfMin a j + halfMin a (j + 1))) (Set.Icc (-δ₁) δ₁) :=
          (hcf.comp (f := fun a => halfMin a (j - 1) + halfMin a j) ((hcm (j - 1)).add (hcm j))
            (by simpa [show j - 1 + 1 = j by omega] using hmap (j - 1))).add
            (hcf.comp (f := fun a => halfMin a j + halfMin a (j + 1)) ((hcm j).add (hcm (j + 1))) (hmap j))
        exact continuousOn_const.mul (hfn_c.congr fun a _ => by cases j with | zero => exact absurd rfl hj0 | succ _ => rfl)
    · have ha' : |a| ≤ δ₁ := abs_le.mpr ha
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ampWeight_nonneg j)]
      have hp : (3 : ℝ) ^ (j : ℤ) * qPow (3 * j) = (1 / 9 : ℝ) ^ j := qPow_two_mul_eq j
      have ha3 : |a| ^ 3 ≤ δ₁ ^ 3 := pow_le_pow_left₀ (abs_nonneg a) ha' 3
      calc _ ≤ ((3 / 8 : ℝ) * (3 : ℝ) ^ (j : ℤ)) * (620 * |a| ^ 3 * qPow (3 * j)) :=
            mul_le_mul (ampWeight_le j) (halfN_bounds ha' j) (abs_nonneg _) (by positivity)
        _ = (2325 / 10 : ℝ) * |a| ^ 3 * (1 / 9 : ℝ) ^ j := by rw [← hp]; ring
        _ ≤ 250 * δ₁ ^ 3 * (1 / 9 : ℝ) ^ j := by
            nlinarith only [ha3, pow_nonneg (abs_nonneg a) 3, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) j]
  have hsm0 : StrictMonoOn ampA0 (Set.Icc (-δ₁) δ₁) := fun a ha b hb hab => by
    unfold ampA0
    have hle : ∑' j, ampWeight j * halfN a j ≤ ∑' j, ampWeight j * halfN b j :=
      (ampA0_summable (abs_le.mpr ha)).tsum_le_tsum
        (fun j => mul_le_mul_of_nonneg_left (halfN_mono (abs_le.mpr ha) (abs_le.mpr hb) hab.le j) (ampWeight_nonneg j))
        (ampA0_summable (abs_le.mpr hb))
    linarith
  have hcont : Continuous ampA := by
    have hL : ContinuousOn ampA (Set.Iic (-δ₁)) :=
      ContinuousOn.congr (f := fun x : ℝ => ampA0 (-δ₁) + (x + δ₁))
        (continuousOn_const.add (continuousOn_id.add continuousOn_const))
        (fun a ha => by
          unfold ampA; rcases lt_or_eq_of_le (Set.mem_Iic.mp ha) with h | rfl
          · rw [ite_eq_left h]
          · rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith [δ₁_pos])]; ring)
    have hM : ContinuousOn ampA (Set.Icc (-δ₁) δ₁) :=
      hcont0.congr fun a ha => by unfold ampA; rw [ite_eq_right (not_lt.mpr ha.1), ite_eq_left ha.2]
    have hR : ContinuousOn ampA (Set.Ici δ₁) :=
      ContinuousOn.congr (f := fun x : ℝ => ampA0 δ₁ + (x - δ₁))
        (continuousOn_const.add (continuousOn_id.sub continuousOn_const))
        (fun a ha => by
          unfold ampA; rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | h
          · rw [ite_eq_right (by linarith [δ₁_pos]), ite_eq_left le_rfl]; ring
          · rw [ite_eq_right (by linarith [δ₁_pos]), ite_eq_right (not_le.mpr h)])
    have hLM : ContinuousOn ampA (Set.Iic δ₁) := by
      have hun : Set.Iic (-δ₁) ∪ Set.Icc (-δ₁) δ₁ = Set.Iic δ₁ := by
        ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
        constructor; rintro (h | ⟨_, h⟩) <;> linarith [δ₁_pos]
        intro h; by_cases hx : x ≤ -δ₁; left; exact hx; right; exact ⟨by linarith, h⟩
      rw [← hun]; exact hL.union_of_isClosed hM isClosed_Iic isClosed_Icc
    have hall : Set.Iic δ₁ ∪ Set.Ici δ₁ = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]; exact le_total x δ₁
    rw [← continuousOn_univ, ← hall]
    exact hLM.union_of_isClosed hR isClosed_Iic isClosed_Ici
  have hsm : StrictMono ampA := fun a b hab => by
    unfold ampA
    have hmid : ampA0 (-δ₁) < ampA0 δ₁ := hsm0 ⟨le_rfl, by linarith [δ₁_pos]⟩ ⟨by linarith [δ₁_pos], le_rfl⟩ (by linarith [δ₁_pos])
    rcases lt_or_ge a (-δ₁) with ha1 | ha1
    · rw [ite_eq_left ha1]
      rcases lt_or_ge b (-δ₁) with hb1 | hb1
      · rw [ite_eq_left hb1]; linarith
      · rw [ite_eq_right (not_lt.mpr hb1)]
        rcases le_or_gt b δ₁ with hb2 | hb2
        · rw [ite_eq_left hb2]
          have : ampA0 (-δ₁) ≤ ampA0 b := by
            rcases eq_or_lt_of_le hb1 with rfl | hlt
            · exact le_rfl
            · exact (hsm0 ⟨le_rfl, by linarith [δ₁_pos]⟩ ⟨hb1, hb2⟩ hlt).le
          linarith
        · rw [ite_eq_right (not_le.mpr hb2)]; linarith
    · rw [ite_eq_right (not_lt.mpr ha1)]
      rcases le_or_gt a δ₁ with ha2 | ha2
      · rw [ite_eq_left ha2, ite_eq_right (not_lt.mpr (ha1.trans hab.le))]
        rcases le_or_gt b δ₁ with hb2 | hb2
        · rw [ite_eq_left hb2]; exact hsm0 ⟨ha1, ha2⟩ ⟨ha1.trans hab.le, hb2⟩ hab
        · rw [ite_eq_right (not_le.mpr hb2)]
          have : ampA0 a ≤ ampA0 δ₁ := by
            rcases eq_or_lt_of_le ha2 with rfl | hlt
            · exact le_rfl
            · exact (hsm0 ⟨ha1, ha2⟩ ⟨by linarith [δ₁_pos], le_rfl⟩ hlt).le
          linarith
      · rw [ite_eq_right (not_le.mpr ha2), ite_eq_right (not_lt.mpr (by linarith [δ₁_pos])),
          ite_eq_right (not_le.mpr (by linarith))]; linarith
  have hodd : ∀ a : ℝ, ampA (-a) = -ampA a := fun a => by
    unfold ampA
    have hneg_d := ampA0_neg (by rw [abs_of_pos δ₁_pos] : |δ₁| ≤ δ₁)
    by_cases h1 : a < -δ₁
    · rw [ite_eq_left h1, ite_eq_right (by linarith [δ₁_pos]), ite_eq_right (by linarith [δ₁_pos]), hneg_d]; ring
    · by_cases h2 : a ≤ δ₁
      · rw [ite_eq_right h1, ite_eq_left h2]
        by_cases heq : a = δ₁
        · rw [heq, ite_eq_right (by linarith [δ₁_pos]), ite_eq_left (by linarith [δ₁_pos]), hneg_d]
        · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ampA0_neg (abs_le.mpr ⟨by linarith, h2⟩)]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by linarith), hneg_d]; ring
  have hbd : ∀ a : ℝ, |a| ≤ δ₀ → |a| ≤ |ampA a| ∧ |ampA a - a| ≤ 300 * |a| ^ 3 := fun a ha => by
    have ha1 : |a| ≤ δ₁ := ha.trans δ₀_lt_δ₁.le
    unfold ampA; rw [ite_eq_right (by linarith [(abs_le.mp ha1).1]), ite_eq_left (abs_le.mp ha1).2]
    exact ampA0_bounds ha1
  exact ⟨hcont, hsm, hodd, hbd⟩

lemma halfMin_asymp {a : ℝ} (ha : |a| ≤ δ₁) (i : ℕ) :
    |halfMin a i - ampA0 a * qPow i| ≤ 1000 * |a| ^ 3 * qPow (3 * i) := by
  rw [halfMin_green_rep ha i]
  unfold ampA0
  have hdiff : (qPow i * a + ∑' j, halfGreen i j * halfN a j) -
      (a + ∑' j, ampWeight j * halfN a j) * qPow i =
      ∑' j, (halfGreen i j - ampWeight j * qPow i) * halfN a j := by
    have hs1 : Summable (fun j => halfGreen i j * halfN a j) :=
      Summable.of_norm_bounded (g := fun j => 300 * |a| ^ 3 * (1 / 27 : ℝ) ^ j)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfGreen_nonneg i j)]
          have h1 : halfGreen i j ≤ 3 / 8 := (halfGreen_le_qPow i j).trans (by
            have : qPow (if i ≤ j then j - i else i - j) ≤ 1 := by unfold qPow; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
            linarith)
          have h2 := halfN_bounds ha j
          have hq3 : qPow (3 * j) = (1 / 27 : ℝ) ^ j := qPow_three_mul_eq j
          rw [hq3] at h2
          exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by
            nlinarith only [pow_nonneg (abs_nonneg a) 3, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 27) j])
    have hs2 := (ampA0_summable ha).mul_right (qPow i)
    rw [add_mul, mul_comm a (qPow i), ← tsum_mul_right, show ∀ a b c : ℝ, (a + b) - (a + c) = b - c by intros; ring,
      ← hs1.tsum_sub hs2]
    congr 1; funext j; ring
  rw [hdiff]
  have hcancel : ∀ j : ℕ, j ≤ i → halfGreen i j - ampWeight j * qPow i = 0 := by
    intro j hji; unfold halfGreen ampWeight qPow
    by_cases heq : i = j
    · subst heq; rw [ite_eq_left le_rfl]
      have h1 : (3 : ℝ) ^ (i : ℤ) * (3 : ℝ) ^ (-(i : ℤ)) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
      have h2 : (3 : ℝ) ^ (-(i : ℤ)) * (3 : ℝ) ^ (-(i : ℤ)) = (3 : ℝ) ^ (-((i + i : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [Nat.sub_self, Nat.cast_zero, neg_zero, zpow_zero]
      calc _ = ((1 - (3 : ℝ) ^ (-((i + i : ℕ) : ℤ))) -
              ((3 : ℝ) ^ (i : ℤ) * (3 : ℝ) ^ (-(i : ℤ)) - (3 : ℝ) ^ (-(i : ℤ)) * (3 : ℝ) ^ (-(i : ℤ)))) / (8 / 3) := by ring
        _ = 0 := by rw [h1, h2]; ring
    · rw [ite_eq_right (by omega : ¬(i ≤ j))]
      have h1 : (3 : ℝ) ^ (j : ℤ) * (3 : ℝ) ^ (-(i : ℤ)) = (3 : ℝ) ^ (-((i - j : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      have h2 : (3 : ℝ) ^ (-(j : ℤ)) * (3 : ℝ) ^ (-(i : ℤ)) = (3 : ℝ) ^ (-((i + j : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      calc _ = ((3 : ℝ) ^ (-((i - j : ℕ) : ℤ)) - (3 : ℝ) ^ (-((i + j : ℕ) : ℤ)) -
              ((3 : ℝ) ^ (j : ℤ) * (3 : ℝ) ^ (-(i : ℤ)) - (3 : ℝ) ^ (-(j : ℤ)) * (3 : ℝ) ^ (-(i : ℤ)))) / (8 / 3) := by ring
        _ = 0 := by rw [h1, h2]; ring
  have hgt_bd : ∀ j : ℕ, i < j → |halfGreen i j - ampWeight j * qPow i| * |halfN a j| ≤
      300 * |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ) ^ (j - i) := by
    intro j hij
    have hg_ub : 0 ≤ halfGreen i j := halfGreen_nonneg i j
    have hg_le : halfGreen i j ≤ (3 / 8 : ℝ) * qPow (j - i) := by
      simpa [hij.le] using halfGreen_le_qPow i j
    have ha_nn : 0 ≤ ampWeight j * qPow i := mul_nonneg (ampWeight_nonneg j) (zpow_pos (by norm_num) _).le
    have ha_le : ampWeight j * qPow i ≤ (3 / 8 : ℝ) * (3 : ℝ) ^ ((j - i : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_right (ampWeight_le j) (zpow_pos (by norm_num : (0 : ℝ) < 3) (-(i : ℤ))).le
      have h1 : (3 : ℝ) ^ (j : ℤ) * (3 : ℝ) ^ (-(i : ℤ)) = (3 : ℝ) ^ ((j - i : ℕ) : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      unfold qPow; linarith
    have hq_cmp : qPow (j - i) ≤ (3 : ℝ) ^ ((j - i : ℕ) : ℤ) := by
      unfold qPow; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hdiff_le : |halfGreen i j - ampWeight j * qPow i| ≤ (3 / 8 : ℝ) * (3 : ℝ) ^ ((j - i : ℕ) : ℤ) := by
      rw [abs_le]; constructor <;> linarith
    have hpow : (3 : ℝ) ^ ((j - i : ℕ) : ℤ) * qPow (3 * j) = qPow (3 * i) * (1 / 9 : ℝ) ^ (j - i) := by
      unfold qPow
      rw [← zpow_add₀ (by norm_num), one_div_nine_pow_eq (j - i), ← zpow_add₀ (by norm_num)]
      congr 1; omega
    calc _ ≤ ((3 / 8 : ℝ) * (3 : ℝ) ^ ((j - i : ℕ) : ℤ)) * (620 * |a| ^ 3 * qPow (3 * j)) :=
          mul_le_mul hdiff_le (halfN_bounds ha j) (abs_nonneg _) (by positivity)
      _ = (2325 / 10 : ℝ) * |a| ^ 3 * ((3 : ℝ) ^ ((j - i : ℕ) : ℤ) * qPow (3 * j)) := by ring
      _ ≤ 300 * |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ) ^ (j - i) := by
          rw [hpow]
          have hnn : 0 ≤ |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ) ^ (j - i) :=
            mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg a) 3) (zpow_pos (by norm_num) _).le) (pow_nonneg (by norm_num) _)
          have hrew : (2325 / 10 : ℝ) * |a| ^ 3 * (qPow (3 * i) * (1 / 9 : ℝ) ^ (j - i)) =
              (2325 / 10 : ℝ) * (|a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ) ^ (j - i)) := by ring
          rw [hrew]; nlinarith only [hnn]
  have hsum_eq : ∑' j : ℕ, (halfGreen i j - ampWeight j * qPow i) * halfN a j =
      ∑' k : ℕ, (halfGreen i (k + (i + 1)) - ampWeight (k + (i + 1)) * qPow i) * halfN a (k + (i + 1)) := by
    have hss : Summable (fun j => (halfGreen i j - ampWeight j * qPow i) * halfN a j) := by
      refine Summable.of_norm_bounded (g := fun j => 300 * |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ) ^ (j - i)) ?_ fun j => ?_
      · rw [← summable_nat_add_iff (i + 1)]
        refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9) (by norm_num)).mul_left
          (300 * |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ))).congr fun k => ?_
        have : k + (i + 1) - i = k + 1 := by omega
        rw [this, pow_succ]; ring
      · rw [Real.norm_eq_abs, abs_mul]
        by_cases hj : j ≤ i
        · rw [hcancel j hj, abs_zero, zero_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg a) 3))
            (zpow_pos (by norm_num) _).le) (pow_nonneg (by norm_num) _)
        · exact hgt_bd j (by omega)
    rw [← hss.sum_add_tsum_nat_add (i + 1)]
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_range] at hj; rw [hcancel j (by omega), zero_mul]), zero_add]
  rw [hsum_eq]
  have hmaj : Summable (fun k : ℕ => 300 * |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9) (by norm_num)).mul_left
      (300 * |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ))).congr fun k => by rw [pow_succ]; ring
  have hbd_k : ∀ k : ℕ, |(halfGreen i (k + (i + 1)) - ampWeight (k + (i + 1)) * qPow i) * halfN a (k + (i + 1))| ≤
      300 * |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ) ^ (k + 1) := fun k => by
    rw [abs_mul]; simpa [show k + (i + 1) - i = k + 1 by omega] using hgt_bd (k + (i + 1)) (by omega)
  have hs_k : Summable (fun k : ℕ => |(halfGreen i (k + (i + 1)) - ampWeight (k + (i + 1)) * qPow i) * halfN a (k + (i + 1))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd_k hmaj
  calc |∑' k, (halfGreen i (k + (i + 1)) - ampWeight (k + (i + 1)) * qPow i) * halfN a (k + (i + 1))|
      ≤ ∑' k, |(halfGreen i (k + (i + 1)) - ampWeight (k + (i + 1)) * qPow i) * halfN a (k + (i + 1))| := abs_tsum_le hs_k
    _ ≤ ∑' k, 300 * |a| ^ 3 * qPow (3 * i) * (1 / 9 : ℝ) ^ (k + 1) := hs_k.tsum_le_tsum hbd_k hmaj
    _ = 300 * |a| ^ 3 * qPow (3 * i) * ((1 / 9 : ℝ) * (9 / 8)) := by
        rw [tsum_mul_left, show (fun k : ℕ => (1 / 9 : ℝ) ^ (k + 1)) = fun k => (1 / 9 : ℝ) * (1 / 9 : ℝ) ^ k by
          ext k; rw [pow_succ]; ring, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ ≤ 1000 * |a| ^ 3 * qPow (3 * i) := by
        have hnn : 0 ≤ |a| ^ 3 * qPow (3 * i) := mul_nonneg (pow_nonneg (abs_nonneg a) 3) (zpow_pos (by norm_num) _).le
        nlinarith only [hnn]

lemma halfH_hasDerivAt {a : ℝ} (ha : |a| < δ₁) :
    HasDerivAt halfH (dL1 a (halfMin a 1)) a := by
  have ha_le : |a| ≤ δ₁ := ha.le
  set s := halfMin a
  have hs := halfMin_spec ha_le
  have hbd : ∀ y : ℝ, |y| ≤ δ₁ →
      |halfH y - halfH a - dL1 a (s 1) * (y - a)| ≤ 3 * (y - a) ^ 2 := by
    intro y hy
    set sy := halfMin y
    have hsy := halfMin_spec hy
    -- Upper bound: replace `s 0 = a` by `y`!
    let t : ℕ → ℝ := Function.update s 0 y
    have ht_adm : t ∈ halfAdm δ₁ y :=
      ⟨by simp [t], fun i => by
         cases i with
         | zero => simp [t, hy]
         | succ n => dsimp only [t]; rw [Function.update_of_ne (Nat.succ_ne_zero n)]; exact hs.1.2.1 (n + 1),
       (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hs.1.2.2).congr fun n => by
         dsimp [t]; rw [Function.update_of_ne (by omega)])⟩
    have hdiff_up : halfE t - halfE s = edgeL y (s 1) - edgeL a (s 1) := by
      unfold halfE
      rw [← (halfE_summable ht_adm.2.1 ht_adm.2.2).tsum_sub (halfE_summable hs.1.2.1 hs.1.2.2)]
      rw [tsum_eq_single 0 (fun i hi => by
        dsimp only [t]; rw [Function.update_of_ne hi, Function.update_of_ne (Nat.succ_ne_zero i)]; dsimp only [s]; rw [sub_self])]
      dsimp only [t]; rw [Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)]; dsimp only [s]; rw [hs.1.1]
    have hsc_up := (edgeL_strong_convex ha_le (hs.1.2.1 1) hy (hs.1.2.1 1)).2
    have hup : halfH y - halfH a - dL1 a (s 1) * (y - a) ≤ (1 / 2 : ℝ) * (y - a) ^ 2 := by
      have hm := hsy.2 t ht_adm
      change halfH y - halfE s - _ ≤ _
      nlinarith only [hm, hdiff_up, hsc_up]
    -- Lower bound: replace `sy 0 = y` by `a`!
    let u : ℕ → ℝ := Function.update sy 0 a
    have hu_adm : u ∈ halfAdm δ₁ a :=
      ⟨by simp [u], fun i => by
         cases i with
         | zero => simp [u, ha_le]
         | succ n => dsimp only [u]; rw [Function.update_of_ne (Nat.succ_ne_zero n)]; exact hsy.1.2.1 (n + 1),
       (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hsy.1.2.2).congr fun n => by
         dsimp [u]; rw [Function.update_of_ne (by omega)])⟩
    have hdiff_lo : halfE sy - halfE u = edgeL y (sy 1) - edgeL a (sy 1) := by
      unfold halfE
      rw [← (halfE_summable hsy.1.2.1 hsy.1.2.2).tsum_sub (halfE_summable hu_adm.2.1 hu_adm.2.2)]
      rw [tsum_eq_single 0 (fun i hi => by
        dsimp only [u]; rw [Function.update_of_ne hi, Function.update_of_ne (Nat.succ_ne_zero i)]; dsimp only [sy]; rw [sub_self])]
      dsimp only [u]; rw [Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)]; dsimp only [sy]; rw [hsy.1.1]
    have hsc_lo := (edgeL_strong_convex ha_le (hsy.1.2.1 1) hy (hsy.1.2.1 1)).1
    have hlo1 : dL1 a (sy 1) * (y - a) ≤ halfH y - halfH a := by
      have hm := hs.2 u hu_adm
      change _ ≤ halfE sy - halfH a
      nlinarith only [hm, hdiff_lo, hsc_lo, sq_nonneg (y - a)]
    have hd_lip : |dL1 a (sy 1) - dL1 a (s 1)| ≤ (2 / 5 : ℝ) * |y - a| := by
      unfold dL1
      rw [show (a - (3 / 8) * gFun (a + sy 1)) - (a - (3 / 8) * gFun (a + s 1)) =
        -(3 / 8) * (gFun (a + sy 1) - gFun (a + s 1)) by ring,
        abs_mul, show |-(3 / 8 : ℝ)| = 3 / 8 by norm_num]
      have hg := (gFun_diff_bounds
        ((abs_add_le a (sy 1)).trans (by unfold δ₁ at *; linarith [hsy.1.2.1 1]))
        ((abs_add_le a (s 1)).trans (by unfold δ₁ at *; linarith [hs.1.2.1 1]))).1
      rw [show (a + sy 1) - (a + s 1) = sy 1 - s 1 by ring] at hg
      have hl := (halfMin_mono_lip ha_le hy).2 1
      linarith
    have hprod : |(dL1 a (sy 1) - dL1 a (s 1)) * (y - a)| ≤ (2 / 5 : ℝ) * (y - a) ^ 2 := by
      rw [abs_mul]; nlinarith only [hd_lip, sq_abs (y - a), abs_nonneg (y - a)]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hprod).1, sq_nonneg (y - a)], by linarith [sq_nonneg (y - a)]⟩
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h1 : ∀ᶠ y in nhdsWithin a ({a}ᶜ), y ∈ Set.Icc (-δ₁) δ₁ :=
    nhdsWithin_le_nhds (Icc_mem_nhds (a := -δ₁) (b := δ₁) (abs_lt.mp ha).1 (abs_lt.mp ha).2)
  have h2 : ∀ᶠ y in nhdsWithin a ({a}ᶜ), |y - a| < ε / 3 :=
    (Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds) (ε / 3) (by linarith)).mono
      fun y hy => by simpa [Real.dist_eq] using hy
  filter_upwards [self_mem_nhdsWithin, h1, h2] with y hy hI hdist
  rw [Real.dist_eq, slope_def_field]
  have hne : y - a ≠ 0 := sub_ne_zero.mpr hy
  have hrew : |(halfH y - halfH a) / (y - a) - dL1 a (s 1)| =
      |halfH y - halfH a - dL1 a (s 1) * (y - a)| / |y - a| := by
    rw [← abs_div]; congr 1; field_simp [hne]
  rw [hrew, div_lt_iff₀ (abs_pos.mpr hne)]
  nlinarith only [hbd y (abs_le.mpr hI), hdist, sq_abs (y - a), abs_pos.mpr hne]

lemma halfH_d1_err {a : ℝ} (ha : |a| ≤ δ₁ / 2) :
    |dL1 a (halfMin a 1) - a / 2| ≤ 1000 * |a| ^ 3 := by
  have ha_le : |a| ≤ δ₁ := by linarith [δ₁_pos]
  have hs1 := halfMin_asymp ha_le 1
  have hq1 : qPow 1 = 1 / 3 := by unfold qPow; norm_num
  have hq3 : qPow 3 = 1 / 27 := by unfold qPow; norm_num
  rw [hq1, show 3 * 1 = 3 by rfl, hq3] at hs1
  have hA := (ampA0_bounds ha_le).2
  have hs1' : |halfMin a 1 - a / 3| ≤ 140 * |a| ^ 3 := by
    have hid : halfMin a 1 - a / 3 = (halfMin a 1 - ampA0 a * (1 / 3)) + (ampA0 a - a) * (1 / 3) := by ring
    rw [hid]; have htri := abs_add_le (halfMin a 1 - ampA0 a * (1 / 3)) ((ampA0 a - a) * (1 / 3))
    rw [abs_mul, show |(1 / 3 : ℝ)| = 1 / 3 by norm_num] at htri
    nlinarith only [htri, hs1, hA, pow_nonneg (abs_nonneg a) 3]
  have hab : |a + halfMin a 1| ≤ 1 / 8 :=
    (abs_add_le a (halfMin a 1)).trans (by
      have h1' := (halfMin_spec ha_le).1.2.1 1; unfold δ₁ at ha_le h1'; linarith)
  have hf := fNonlin_abs_le hab
  have hsum_abs : |a + halfMin a 1| ≤ 2 * |a| := by
    have hd := halfMin_decay ha_le 1; rw [hq1] at hd
    have htri := abs_add_le a (halfMin a 1)
    nlinarith only [htri, hd, abs_nonneg a]
  have hf' : |fNonlin (a + halfMin a 1)| ≤ 5 * |a| ^ 3 := by
    have hc := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 3
    nlinarith only [hf, hc, pow_nonneg (abs_nonneg a) 3]
  have hid : dL1 a (halfMin a 1) - a / 2 =
      -(3 / 8 : ℝ) * (halfMin a 1 - a / 3) - (3 / 8 : ℝ) * fNonlin (a + halfMin a 1) := by
    unfold dL1 fNonlin; ring
  rw [hid]
  have htri := abs_sub (-(3 / 8 : ℝ) * (halfMin a 1 - a / 3)) ((3 / 8 : ℝ) * fNonlin (a + halfMin a 1))
  rw [abs_mul, abs_neg, abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at htri
  nlinarith only [htri, hs1', hf', pow_nonneg (abs_nonneg a) 3]

lemma halfH_taylor {z c : ℝ} (hz : |z| ≤ δ₁ / 2) (hc : |c| ≤ δ₁ / 2) :
    |halfH c - halfH z - (z / 2) * (c - z) - (1 / 4 : ℝ) * (c - z) ^ 2| ≤
      1000 * max |c| |z| ^ 3 * |c - z| := by
  set R := max |c| |z|
  have hR_le : R ≤ δ₁ / 2 := max_le hc hz
  have hR_nn : 0 ≤ R := (abs_nonneg c).trans (le_max_left _ _)
  let F : ℝ → ℝ := fun t => halfH t - halfH z - (z / 2) * (t - z) - (1 / 4 : ℝ) * (t - z) ^ 2
  have hFd : ∀ t : ℝ, |t| ≤ R → HasDerivAt F (dL1 t (halfMin t 1) - t / 2) t := by
    intro t ht
    have ht' : |t| < δ₁ := by linarith [δ₁_pos]
    have h1 := (((halfH_hasDerivAt ht').sub_const (halfH z)).sub
      (((hasDerivAt_id t).sub_const z).const_mul (z / 2))).sub
      ((((hasDerivAt_id t).sub_const z).pow 2).const_mul ((1 / 4 : ℝ)))
    exact (h1.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [F, Pi.sub_apply, Pi.pow_apply, id_eq])
  have hbd : ∀ t : ℝ, |t| ≤ R → |dL1 t (halfMin t 1) - t / 2| ≤ 1000 * R ^ 3 := fun t ht =>
    (halfH_d1_err (ht.trans hR_le)).trans (by
      have := pow_le_pow_left₀ (abs_nonneg t) ht 3; linarith)
  have hlin_d : ∀ s : ℝ, HasDerivAt (fun x => 1000 * R ^ 3 * (x - z)) (1000 * R ^ 3) s := fun s =>
    (((hasDerivAt_id s).sub_const z).const_mul (1000 * R ^ 3)).congr_deriv (by ring)
  rcases le_or_gt z c with hzc | hcz
  · have hmem : ∀ s ∈ Set.Icc z c, |s| ≤ R := fun s hs =>
      abs_le.mpr ⟨by linarith [neg_abs_le z, le_max_right |c| |z|, hs.1],
        by linarith [le_abs_self c, le_max_left |c| |z|, hs.2]⟩
    let gU : ℝ → ℝ := fun x => 1000 * R ^ 3 * (x - z) - F x
    have hU := monotoneOn_of_deriv_nonneg (f := gU) (convex_Icc z c)
      (fun s hs => ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sub
        (hFd s (hmem s hs)).continuousAt).continuousWithinAt)
      (fun s hs => ((hlin_d s).sub (hFd s (hmem s (interior_subset hs)))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        have hgd : HasDerivAt gU (1000 * R ^ 3 - (dL1 s (halfMin s 1) - s / 2)) s := (hlin_d s).sub (hFd s (hmem s hs'))
        rw [hgd.deriv]; linarith [(abs_le.mp (hbd s (hmem s hs'))).2])
      (Set.left_mem_Icc.mpr hzc) (Set.right_mem_Icc.mpr hzc) hzc
    let gL : ℝ → ℝ := fun x => F x + 1000 * R ^ 3 * (x - z)
    have hL := monotoneOn_of_deriv_nonneg (f := gL) (convex_Icc z c)
      (fun s hs => ((hFd s (hmem s hs)).continuousAt.add
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt)
      (fun s hs => ((hFd s (hmem s (interior_subset hs))).add (hlin_d s)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        have hgd : HasDerivAt gL ((dL1 s (halfMin s 1) - s / 2) + 1000 * R ^ 3) s := (hFd s (hmem s hs')).add (hlin_d s)
        rw [hgd.deriv]; linarith [(abs_le.mp (hbd s (hmem s hs'))).1])
      (Set.left_mem_Icc.mpr hzc) (Set.right_mem_Icc.mpr hzc) hzc
    dsimp only [gU, gL, F] at hU hL; norm_num at hU hL
    rw [abs_of_nonneg (by linarith : 0 ≤ c - z)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hmem : ∀ s ∈ Set.Icc c z, |s| ≤ R := fun s hs =>
      abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |z|, hs.1],
        by linarith [le_abs_self z, le_max_right |c| |z|, hs.2]⟩
    let gU : ℝ → ℝ := fun x => F x + 1000 * R ^ 3 * (x - z)
    have hU := monotoneOn_of_deriv_nonneg (f := gU) (convex_Icc c z)
      (fun s hs => ((hFd s (hmem s hs)).continuousAt.add
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt)
      (fun s hs => ((hFd s (hmem s (interior_subset hs))).add (hlin_d s)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        have hgd : HasDerivAt gU ((dL1 s (halfMin s 1) - s / 2) + 1000 * R ^ 3) s := (hFd s (hmem s hs')).add (hlin_d s)
        rw [hgd.deriv]; linarith [(abs_le.mp (hbd s (hmem s hs'))).1])
      (Set.left_mem_Icc.mpr hcz.le) (Set.right_mem_Icc.mpr hcz.le) hcz.le
    let gL : ℝ → ℝ := fun x => 1000 * R ^ 3 * (x - z) - F x
    have hL := monotoneOn_of_deriv_nonneg (f := gL) (convex_Icc c z)
      (fun s hs => ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sub
        (hFd s (hmem s hs)).continuousAt).continuousWithinAt)
      (fun s hs => ((hlin_d s).sub (hFd s (hmem s (interior_subset hs)))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        have hgd : HasDerivAt gL (1000 * R ^ 3 - (dL1 s (halfMin s 1) - s / 2)) s := (hlin_d s).sub (hFd s (hmem s hs'))
        rw [hgd.deriv]; linarith [(abs_le.mp (hbd s (hmem s hs'))).2])
      (Set.left_mem_Icc.mpr hcz.le) (Set.right_mem_Icc.mpr hcz.le) hcz.le
    dsimp only [gU, gL, F] at hU hL; norm_num at hU hL
    rw [abs_of_neg (by linarith : c - z < 0)]; exact abs_le.mpr ⟨by linarith, by linarith⟩

end GeoHardJunction
