import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeight
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightDeriv
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightHalf

/-!
  Interaction energy `P_m(a, b) = E_m(a, b) - H(a) - H(b)`:
  `(U11)` double-sided lower bound for `a * b ≤ 0`,
  `(U12)` midpoint expansion `|P_m(a, b) + ampA a * ampA b * q^m| ≤ C * m * q^{2m}`,
  and `(U2)` amplitude/gap expansion for the half-line minimizer.
-/

namespace GeoHardJunction

open Filter Topology

lemma qPow_eq_zpow (i : ℕ) : qPow i = (3 : ℝ) ^ (-(i : ℤ)) := rfl

lemma qPow_pos (i : ℕ) : 0 < qPow i := zpow_pos (by norm_num) _

lemma qPow_add (i j : ℕ) : qPow (i + j) = qPow i * qPow j := by
  unfold qPow; rw [← zpow_add₀ (by norm_num)]; congr 1; omega

lemma qPow_two_mul (i : ℕ) : qPow (2 * i) = qPow i ^ 2 := by
  rw [sq, ← qPow_add, show i + i = 2 * i by omega]

lemma qPow_one : qPow 1 = 1 / 3 := by unfold qPow; norm_num

lemma qPow_le_one (i : ℕ) : qPow i ≤ 1 :=
  zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

lemma qPow_anti {i j : ℕ} (h : i ≤ j) : qPow j ≤ qPow i :=
  zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Lower bound `|a| * q^i ≤ |halfMin a i|` (from `(U10)` and `fNonlin` monotonicity/oddness). -/
lemma halfMin_abs_ge {a : ℝ} (ha : |a| ≤ δ₁) (i : ℕ) :
    |a| * qPow i ≤ |halfMin a i| := by
  rw [halfMin_green_rep ha i]
  have hsum_nn : ∀ x : ℝ, |x| ≤ δ₁ → 0 ≤ x → 0 ≤ ∑' j : ℕ, halfGreen i j * halfN x j := by
    intro x hx hx0
    exact tsum_nonneg fun j => mul_nonneg (halfGreen_nonneg i j) (by
      have hnm := halfN_mono (a1 := 0) (a2 := x) (by rw [abs_zero]; exact δ₁_pos.le) hx hx0 j
      have hz0 : halfN 0 j = 0 := by unfold halfN; split_ifs; rfl; simp [halfMin_zero, fNonlin_zero]
      linarith)
  rcases le_or_gt 0 a with hp | hn
  · have hnn := hsum_nn a ha hp
    rw [abs_of_nonneg hp, abs_of_nonneg (by linarith [mul_nonneg (qPow_pos i).le hp])]
    linarith
  · have hnn := hsum_nn (-a) (by rwa [abs_neg]) (by linarith)
    have hneg : ∑' j, halfGreen i j * halfN (-a) j = -(∑' j, halfGreen i j * halfN a j) := by
      rw [show (fun j => halfGreen i j * halfN (-a) j) = fun j => -(halfGreen i j * halfN a j) by
        ext j; rw [halfN_neg ha]; ring, tsum_neg]
    rw [hneg] at hnn
    rw [abs_of_neg hn, abs_of_nonpos (by linarith [mul_nonpos_of_nonneg_of_nonpos (qPow_pos i).le hn.le])]
    linarith

/-- `(U11)` lower bound on `E_m(a, 0) - H(a) ≥ (1/10) * a^2 * q^{2m}`! -/
lemma finE_zero_sub_halfH_lb {a : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) :
    (1 / 10 : ℝ) * a ^ 2 * qPow (2 * m) ≤ finE a 0 m - halfH a := by
  let ext : ℕ → ℝ := fun i => if h : i ≤ m then finMin a 0 m ⟨i, by omega⟩ else 0
  have hsp := (finMin_spec hm ha (by rw [abs_zero]; exact δ₁_pos.le)).1
  have hext_adm : ext ∈ halfAdm δ₁ a :=
    ⟨by dsimp only [ext]; rw [dite_eq_left (Nat.zero_le m)]; exact hsp.1,
     fun i => by dsimp only [ext]; split_ifs with h; exact hsp.2.2 _; rw [abs_zero]; exact δ₁_pos.le,
     summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun i hi => by
       rw [Finset.mem_range, not_lt] at hi; dsimp only [ext]; rw [dite_eq_right (by omega)]; norm_num⟩
  have hE_eq : halfE ext = finE a 0 m := by
    unfold halfE finE finF
    rw [tsum_eq_sum (s := Finset.range m)]
    · refine (Finset.sum_bij (fun (i : Fin m) _ => i.val)
        (fun i _ => Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by
          dsimp only [ext]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]; rfl)).symm
    · intro i hi; rw [Finset.mem_range, not_lt] at hi
      have h1 : ext i = 0 := by
        dsimp only [ext]; by_cases h : i = m
        · rw [h, dite_eq_left le_rfl]; exact hsp.2.1
        · rw [dite_eq_right (by omega)]
      have h2 : ext (i + 1) = 0 := by dsimp only [ext]; rw [dite_eq_right (by omega)]
      rw [h1, h2]; simp [edgeL, rr_zero]
  set s := halfMin a
  have hs := halfMin_spec ha
  have hbd_d : ∀ i : ℕ, |dL1 (s i) (s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) ∧
      |dL2 (s i) (s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) := fun i => by
    have hg := (gFun_diff_bounds
      ((abs_add_le (s i) (s (i + 1))).trans (by have h1' := hs.1.2.1 i; have h2' := hs.1.2.1 (i + 1); unfold δ₁ at h1' h2'; linarith))
      (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
    rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at hg
    exact ⟨by unfold dL1; have := abs_sub (s i) ((3 / 8) * gFun (s i + s (i + 1)))
              rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at this
              linarith [abs_add_le (s i) (s (i + 1)), abs_nonneg (s i), abs_nonneg (s (i + 1))],
           by unfold dL2; have := abs_sub (s (i + 1)) ((3 / 8) * gFun (s i + s (i + 1)))
              rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at this
              linarith [abs_add_le (s i) (s (i + 1)), abs_nonneg (s i), abs_nonneg (s (i + 1))]⟩
  have hsu1 : Summable (fun i => dL1 (s i) (s (i + 1)) * (ext i - s i)) :=
    Summable.of_norm_bounded (g := fun i => 4 * (s i ^ 2 + s (i + 1) ^ 2 + (ext i ^ 2 + s i ^ 2)))
      (((hs.1.2.2.add ((summable_nat_add_iff 1).mpr hs.1.2.2)).add (hext_adm.2.2.add hs.1.2.2)).mul_left 4)
      fun i => by
        rw [Real.norm_eq_abs, abs_mul]
        have hmul := mul_le_mul (hbd_d i).1 (abs_sub (ext i) (s i)) (abs_nonneg _) (by positivity)
        nlinarith only [hmul, sq_nonneg (|s i| - |ext i|), sq_nonneg (|s (i + 1)| - |ext i|),
          sq_nonneg (|s i| - |s (i + 1)|), sq_abs (s i), sq_abs (s (i + 1)), sq_abs (ext i),
          abs_nonneg (s i), abs_nonneg (s (i + 1)), abs_nonneg (ext i)]
  have hsu2 : Summable (fun i => dL2 (s i) (s (i + 1)) * (ext (i + 1) - s (i + 1))) :=
    Summable.of_norm_bounded (g := fun i => 4 * (s i ^ 2 + s (i + 1) ^ 2 + (ext (i + 1) ^ 2 + s (i + 1) ^ 2)))
      (((hs.1.2.2.add ((summable_nat_add_iff 1).mpr hs.1.2.2)).add
        (((summable_nat_add_iff 1).mpr hext_adm.2.2).add ((summable_nat_add_iff 1).mpr hs.1.2.2))).mul_left 4)
      fun i => by
        rw [Real.norm_eq_abs, abs_mul]
        have hmul := mul_le_mul (hbd_d i).2 (abs_sub (ext (i + 1)) (s (i + 1))) (abs_nonneg _) (by positivity)
        nlinarith only [hmul, sq_nonneg (|s i| - |ext (i + 1)|), sq_nonneg (|s (i + 1)| - |ext (i + 1)|),
          sq_nonneg (|s i| - |s (i + 1)|), sq_abs (s i), sq_abs (s (i + 1)), sq_abs (ext (i + 1)),
          abs_nonneg (s i), abs_nonneg (s (i + 1)), abs_nonneg (ext (i + 1))]
  have hlin0 : ∑' i : ℕ, (dL1 (s i) (s (i + 1)) * (ext i - s i) + dL2 (s i) (s (i + 1)) * (ext (i + 1) - s (i + 1))) = 0 := by
    have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N,
        (dL1 (s i) (s (i + 1)) * (ext i - s i) + dL2 (s i) (s (i + 1)) * (ext (i + 1) - s (i + 1))) =
        dL2 (s (N - 1)) (s N) * (ext N - s N) * (if 0 < N then 1 else 0) := by
      intro N; induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        cases k with
        | zero =>
          simp only [hext_adm.1, show s 0 = a from hs.1.1, sub_self, mul_zero,
            Nat.lt_irrefl, ↓reduceIte, zero_add, Nat.zero_lt_succ, mul_one]
        | succ k' =>
          simp only [Nat.succ_pos, ↓reduceIte, mul_one, show k' + 1 + 1 - 1 = k' + 1 by omega,
            show k' + 1 - 1 = k' by omega]
          have he := halfMin_EL ha (by omega : 1 ≤ k' + 1)
          rw [show k' + 1 - 1 = k' by omega] at he
          have : dL2 (s k') (s (k' + 1)) + dL1 (s (k' + 1)) (s (k' + 1 + 1)) = 0 := by
            unfold dL2 dL1; linarith
          linear_combination (ext (k' + 1) - s (k' + 1)) * this
    have hlim2' : Tendsto (fun N : ℕ => dL2 (s (N - 1)) (s N) * (ext N - s N) * (if 0 < N then 1 else 0)) atTop (nhds 0) := by
      have hs0 : Tendsto s atTop (nhds 0) := by
        refine squeeze_zero_norm (halfMin_decay ha) ?_
        have heq : (fun j : ℕ => 2 * |a| * qPow j) = fun j : ℕ => 2 * |a| * (1 / 3 : ℝ) ^ j := by
          ext j; unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [heq]; simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).const_mul (2 * |a|)
      refine squeeze_zero_norm' (a := fun N => 2 * (|s (N - 1)| + |s N|) * |s N|) ?_ ?_
      · filter_upwards [eventually_ge_atTop (m + 1)] with N hN
        rw [Real.norm_eq_abs, ite_eq_left (by omega), mul_one, abs_mul,
          show ext N = 0 by dsimp only [ext]; rw [dite_eq_right (by omega)], zero_sub, abs_neg]
        exact mul_le_mul_of_nonneg_right (by simpa [show N - 1 + 1 = N by omega] using (hbd_d (N - 1)).2) (abs_nonneg _)
      · have hs1 : Tendsto (fun N : ℕ => |s (N - 1)|) atTop (nhds 0) :=
          hs0.abs.comp (tendsto_sub_atTop_nat 1)
        simpa only [abs_zero, add_zero, mul_zero] using ((hs1.add hs0.abs).const_mul 2).mul hs0.abs
    exact tendsto_nhds_unique (hsu1.add hsu2).hasSum.tendsto_sum_nat (hlim2'.congr fun N => (hpart N).symm)
  have hds_summ : Summable (fun i : ℕ => (ext i - s i) ^ 2 + (ext (i + 1) - s (i + 1)) ^ 2) := by
    have hd : Summable (fun i => (ext i - s i) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by nlinarith only [sq_nonneg (ext i + s i)])
        ((hext_adm.2.2.add hs.1.2.2).mul_left 2)
    exact hd.add ((summable_nat_add_iff 1).mpr hd)
  have hEt := halfE_summable hext_adm.2.1 hext_adm.2.2
  have hEs := halfE_summable hs.1.2.1 hs.1.2.2
  have hsc := (hds_summ.mul_left (1 / 10 : ℝ)).tsum_le_tsum
    (fun i => by have := (edgeL_strong_convex (hs.1.2.1 i) (hs.1.2.1 (i + 1)) (hext_adm.2.1 i) (hext_adm.2.1 (i + 1))).1; linarith)
    ((hEt.sub hEs).sub (hsu1.add hsu2))
  rw [tsum_mul_left, (hEt.sub hEs).tsum_sub (hsu1.add hsu2), hEt.tsum_sub hEs, hlin0, sub_zero] at hsc
  change (1 / 10 : ℝ) * ∑' i : ℕ, ((ext i - s i) ^ 2 + (ext (i + 1) - s (i + 1)) ^ 2) ≤ halfE ext - halfH a at hsc
  rw [hE_eq] at hsc
  have hsm_le : s m ^ 2 ≤ ∑' i : ℕ, ((ext i - s i) ^ 2 + (ext (i + 1) - s (i + 1)) ^ 2) := by
    have hm_val : (ext m - s m) ^ 2 = s m ^ 2 := by
      dsimp only [ext]; rw [dite_eq_left le_rfl, show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext rfl, hsp.2.1]; ring
    calc s m ^ 2 ≤ (ext m - s m) ^ 2 + (ext (m + 1) - s (m + 1)) ^ 2 := by rw [hm_val]; linarith [sq_nonneg (ext (m + 1) - s (m + 1))]
      _ ≤ _ := hds_summ.le_tsum m fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsm_lb : a ^ 2 * qPow (2 * m) ≤ s m ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg a) (qPow_pos m).le) (halfMin_abs_ge ha m) 2
    rw [mul_pow, sq_abs, sq_abs, ← qPow_two_mul] at h1; exact h1
  linarith

/-- `(U11)`: full lower bound on `P_m(a, b) = E_m(a, b) - H(a) - H(b)` for `a * b ≤ 0`. -/
lemma finP_lower_bound {a b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) (hsgn : a * b ≤ 0) :
    |a * b| / ((3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ))) +
      (1 / 10 : ℝ) * (a ^ 2 + b ^ 2) * qPow (2 * m) ≤
      finE a b m - halfH a - halfH b := by
  have h1 := finE_mixed_lb hm ha hb hsgn
  have h2 := finE_zero_sub_halfH_lb hm ha
  have h3 := finE_zero_sub_halfH_lb hm hb
  rw [show finE b 0 m = finE 0 b m from finE_rev hm (by rw [abs_zero]; exact δ₁_pos.le) hb] at h3
  linarith

private lemma finD_min {x : ℝ} {n : ℕ} (hx : |x| ≤ δ₁) (hn : 1 ≤ n) :
    (∀ c : ℝ, |c| ≤ δ₁ → 0 ≤ finE x c n + halfH c - halfH x) ∧
    finE x (halfMin x n) n + halfH (halfMin x n) - halfH x = 0 := by
  have hcat_le : ∀ c : ℝ, |c| ≤ δ₁ → halfH x ≤ finE x c n + halfH c := by
    intro c hc
    let cat : ℕ → ℝ := fun i => if h : i < n then finMin x c n ⟨i, by omega⟩ else halfMin c (i - n)
    have hsp := (finMin_spec hn hx hc).1
    have hsc := (halfMin_spec hc).1
    have hcat_adm : cat ∈ halfAdm δ₁ x :=
      ⟨by dsimp only [cat]; rw [dite_eq_left (by omega)]; exact hsp.1,
       fun i => by dsimp only [cat]; split_ifs with h; exact hsp.2.2 _; exact hsc.2.1 _,
       (summable_nat_add_iff n).mp (hsc.2.2.congr fun r => by
         dsimp only [cat]; rw [dite_eq_right (by omega), show r + n - n = r by omega])⟩
    have hcat_E : halfE cat = finE x c n + halfH c := by
      unfold halfE
      rw [← (halfE_summable hcat_adm.2.1 hcat_adm.2.2).sum_add_tsum_nat_add n]
      congr 1
      · unfold finE finF
        refine (Finset.sum_bij (fun (i : Fin n) _ => i.val)
          (fun i _ => Finset.mem_range.mpr i.isLt)
          (fun _ _ _ _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by
            dsimp only [cat]; rw [dite_eq_left i.isLt]
            by_cases h1 : i.val + 1 < n
            · rw [dite_eq_left h1]; rfl
            · rw [dite_eq_right h1, show i.val + 1 - n = 0 by omega, hsc.1,
                show i.succ = Fin.last n from Fin.ext (by dsimp; omega), hsp.2.1]; rfl)).symm
      · unfold halfH halfE; congr 1; funext r
        dsimp only [cat]; rw [dite_eq_right (by omega), dite_eq_right (by omega),
          show r + n - n = r by omega, show r + n + 1 - n = r + 1 by omega]
    exact ((halfMin_spec hx).2 cat hcat_adm).trans_eq hcat_E
  refine ⟨fun c hc => sub_nonneg.mpr (hcat_le c hc), ?_⟩
  set s := halfMin x
  have hs := halfMin_spec hx
  have hs_n : |s n| ≤ δ₁ := hs.1.2.1 n
  let pref : Fin (n + 1) → ℝ := fun i => s i.val
  let tail : ℕ → ℝ := fun r => s (r + n)
  have hsplit : finF n pref + halfE tail = halfH x := by
    unfold halfH halfE
    rw [← (halfE_summable hs.1.2.1 hs.1.2.2).sum_add_tsum_nat_add n]
    congr 1
    · unfold finF; exact Fin.sum_univ_eq_sum_range (fun i => edgeL (s i) (s (i + 1))) n
    · congr 1; funext r; dsimp only [tail]; rw [show r + n + 1 = r + 1 + n by omega]
  have hle1 : finE x (s n) n ≤ finF n pref := (finMin_spec hn hx hs_n).2 ⟨hs.1.1, rfl, fun i => hs.1.2.1 _⟩
  have hle2 : halfH (s n) ≤ halfE tail := (halfMin_spec hs_n).2 tail ⟨by simp [tail], fun r => hs.1.2.1 _, (summable_nat_add_iff n).mpr hs.1.2.2⟩
  linarith [hcat_le (s n) hs_n]

private lemma finD_tay {x : ℝ} {n : ℕ} {c : ℝ} (hx : |x| ≤ δ₁) (hn : 1 ≤ n)
    (hsn : |halfMin x n| ≤ δ₁ / 4) (hc : |c| ≤ δ₁ / 2) :
    |finE x c n + halfH c - halfH x - (1 / 2 : ℝ) * (c - halfMin x n) ^ 2| ≤
      1500 * ((n : ℝ) * qPow (2 * n) + max |c| |halfMin x n| ^ 2) * (c - halfMin x n) ^ 2 +
      2000 * max |c| |halfMin x n| ^ 3 * |c - halfMin x n| := by
  set s0 := halfMin x n
  have hD0 := finD_min hx hn
  have hderiv0 : dL2 (finMin x s0 n ⟨n - 1, by omega⟩) s0 + dL1 s0 (halfMin s0 1) = 0 := by
    have hd := (finE_hasDerivAt_b hn hx (by linarith [δ₁_pos] : |s0| < δ₁)).add
      (halfH_hasDerivAt (by linarith [δ₁_pos] : |s0| < δ₁)) |>.sub_const (halfH x)
    have hloc : IsLocalMin (fun t => finE x t n + halfH t - halfH x) s0 :=
      Filter.eventually_of_mem
        (Icc_mem_nhds (a := -δ₁) (b := δ₁) (by linarith [(abs_le.mp hsn).1, δ₁_pos]) (by linarith [(abs_le.mp hsn).2, δ₁_pos]))
        fun t ht => by dsimp only; rw [hD0.2]; exact hD0.1 t (abs_le.mpr ht)
    exact hloc.hasDerivAt_eq_zero hd
  have hT1 := finE_d2_taylor hn hx (by linarith [δ₁_pos] : |s0| ≤ δ₁ / 2) hc
  have hT2 := halfH_taylor (by linarith [δ₁_pos] : |s0| ≤ δ₁ / 2) hc
  have hd1 := halfH_d1_err (by linarith [δ₁_pos] : |s0| ≤ δ₁ / 2)
  have hid : finE x c n + halfH c - halfH x - (1 / 2 : ℝ) * (c - s0) ^ 2 =
      (finE x c n - finE x s0 n - dL2 (finMin x s0 n ⟨n - 1, by omega⟩) s0 * (c - s0) - (1 / 4 : ℝ) * (c - s0) ^ 2) +
      (halfH c - halfH s0 - (s0 / 2) * (c - s0) - (1 / 4 : ℝ) * (c - s0) ^ 2) -
      (dL1 s0 (halfMin s0 1) - s0 / 2) * (c - s0) := by
    linear_combination hD0.2 + (c - s0) * hderiv0
  rw [hid]
  have hs3 : |s0| ^ 3 ≤ max |c| |s0| ^ 3 := pow_le_pow_left₀ (abs_nonneg s0) (le_max_right _ _) 3
  have htri1 := abs_sub
    ((finE x c n - finE x s0 n - dL2 (finMin x s0 n ⟨n - 1, by omega⟩) s0 * (c - s0) - (1 / 4 : ℝ) * (c - s0) ^ 2) +
      (halfH c - halfH s0 - (s0 / 2) * (c - s0) - (1 / 4 : ℝ) * (c - s0) ^ 2))
    ((dL1 s0 (halfMin s0 1) - s0 / 2) * (c - s0))
  have htri2 := abs_add_le
    (finE x c n - finE x s0 n - dL2 (finMin x s0 n ⟨n - 1, by omega⟩) s0 * (c - s0) - (1 / 4 : ℝ) * (c - s0) ^ 2)
    (halfH c - halfH s0 - (s0 / 2) * (c - s0) - (1 / 4 : ℝ) * (c - s0) ^ 2)
  rw [abs_mul] at htri1
  have hm1 : |dL1 s0 (halfMin s0 1) - s0 / 2| * |c - s0| ≤ 1000 * max |c| |s0| ^ 3 * |c - s0| :=
    mul_le_mul_of_nonneg_right (hd1.trans (by linarith)) (abs_nonneg _)
  linarith

/-- `(U12)`: midpoint expansion of `P_m(a, b) = E_m(a, b) - H(a) - H(b)` uniformly on `|a|, |b| ≤ δ₁`. -/
lemma finP_midpoint_asymp :
    ∀ a b : ℝ, |a| ≤ δ₀ → |b| ≤ δ₀ → ∀ m : ℕ, 1 ≤ m →
      |finE a b m - halfH a - halfH b + ampA a * ampA b * qPow m| ≤ 10 ^ 7 * (m : ℝ) * qPow m ^ 2 := by
  -- Choose `M0` so that for `m ≥ M0`, `k = m / 2`, `l = m - k`, `|z|, |w| ≤ δ₁ / 4`,
  -- and `|v_k(a,b;m)| ≤ 4 * δ₀ * q^k ≤ δ₁ / 4` and `|z + w| ≤ δ₁ / 2`!
  -- Actually `q^k = 3^{-k} ≤ 1/9` for `k ≥ 2` (`m ≥ 4`), and `4 * δ₀ * (1/9) = 4/180 = 1/45 < 1/32 = δ₁/2`!
  -- Wait: `δ₀ = 1/20`, `δ₁ = 1/16`, `δ₁ / 2 = 1/32 = 0.03125`, `δ₁ / 4 = 1/64 = 0.015625`.
  -- For `k ≥ 3` (`m ≥ 6`): `q^k ≤ 1/27`, `4 * (1/20) * (1/27) = 1/135 = 0.0074 < 1/64 = δ₁/4`!
  -- For `1 ≤ m < 6`: bounded trivially by a fixed constant `10^6`!
  intro a b ha0 hb0 m hm
  have ha : |a| ≤ δ₁ := ha0.trans δ₀_lt_δ₁.le
  have hb : |b| ≤ δ₁ := hb0.trans δ₀_lt_δ₁.le
  have hAa := (ampA_props.2.2.2 a ha0)
  have hAb := (ampA_props.2.2.2 b hb0)
  by_cases hsmall : m < 6
  · have hE := (finMin_energy_sum_le hm ha hb).1
    have hE_nn : 0 ≤ finE a b m := by
      unfold finE finF
      exact Finset.sum_nonneg fun i _ =>
        le_trans (by positivity) (edgeL_bounds ((finMin_spec hm ha hb).1.2.2 i.castSucc) ((finMin_spec hm ha hb).1.2.2 i.succ)).1
    have hH_bd : ∀ x : ℝ, |x| ≤ δ₁ → 0 ≤ halfH x ∧ halfH x ≤ x ^ 2 / 2 := fun x hx =>
      ⟨tsum_nonneg fun i => le_trans (by positivity) (edgeL_bounds ((halfMin_spec hx).1.2.1 _) ((halfMin_spec hx).1.2.1 _)).1,
       ((halfMin_spec hx).2 (fun i => if i = 0 then x else 0)
         ⟨rfl, fun i => by dsimp only; split_ifs; exact hx; rw [abs_zero]; exact δ₁_pos.le,
          summable_of_ne_finset_zero (s := Finset.range 1) fun i hi => by
            rw [Finset.mem_range, not_lt] at hi; simp [show i ≠ 0 by omega]⟩).trans (by
         unfold halfE
         rw [tsum_eq_single 0 (fun i hi => by simp [hi, edgeL, rr_zero])]
         have hb' := (edgeL_bounds hx (by rw [abs_zero]; exact δ₁_pos.le : |(0 : ℝ)| ≤ δ₁)).2
         dsimp only; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]; linarith)⟩
    have hqm_lb : (1 / 729 : ℝ) ≤ qPow m := by
      unfold qPow; calc (1 / 729 : ℝ) = (3 : ℝ) ^ (-(6 : ℤ)) := by norm_num
        _ ≤ (3 : ℝ) ^ (-(m : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hAa_ub : |ampA a| ≤ 1 := by
      have h1 : |ampA a| ≤ |a| + 300 * |a| ^ 3 := by
        have := abs_sub_abs_le_abs_sub (ampA a) a; linarith [hAa.2]
      have h3 : |a| ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg a) ha0 3
      unfold δ₀ at ha0; linarith
    have hAb_ub : |ampA b| ≤ 1 := by
      have h1 : |ampA b| ≤ |b| + 300 * |b| ^ 3 := by
        have := abs_sub_abs_le_abs_sub (ampA b) b; linarith [hAb.2]
      have h3 : |b| ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg b) hb0 3
      unfold δ₀ at hb0; linarith
    have htot : |finE a b m - halfH a - halfH b + ampA a * ampA b * qPow m| ≤ 2 := by
      rw [abs_le]; have hHa := hH_bd a ha; have hHb := hH_bd b hb
      have hprod : |ampA a * ampA b * qPow m| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (qPow_pos m)]
        exact (mul_le_mul (mul_le_mul hAa_ub hAb_ub (abs_nonneg _) (by norm_num)) (qPow_le_one m) (qPow_pos m).le (by norm_num)).trans (by norm_num)
      unfold δ₁ at ha hb
      have ha2 : a ^ 2 ≤ 1 / 256 := by nlinarith only [sq_abs a, abs_nonneg a, ha]
      have hb2 : b ^ 2 ≤ 1 / 256 := by nlinarith only [sq_abs b, abs_nonneg b, hb]
      constructor <;> linarith [(abs_le.mp hprod).1, (abs_le.mp hprod).2]
    have hrhs : (2 : ℝ) ≤ 10 ^ 7 * (m : ℝ) * qPow m ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith only [hm1, hqm_lb]
    exact htot.trans hrhs
  · -- Main case `m ≥ 6`!
    set k := m / 2
    set l := m - k
    have hk3 : 3 ≤ k := by omega
    have hl3 : 3 ≤ l := by omega
    have hkl : k + l = m := by omega
    have hlk : l ≤ k + 1 := by omega
    set z := halfMin a k
    set w := halfMin b l
    have hqk_le : qPow k ≤ 1 / 27 := by
      unfold qPow; calc _ ≤ (3 : ℝ) ^ (-(3 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 27 := by norm_num
    have hql_le : qPow l ≤ qPow k := qPow_anti (by omega)
    have hz_bd : |z| ≤ 2 * |a| * qPow k := halfMin_decay ha k
    have hw_bd : |w| ≤ 2 * |b| * qPow l := halfMin_decay hb l
    have hzw_abs : |z| ≤ δ₁ / 4 ∧ |w| ≤ δ₁ / 4 := by
      unfold δ₀ at ha0 hb0; unfold δ₁
      constructor <;> nlinarith only [hz_bd, hw_bd, ha0, hb0, hqk_le, hql_le, qPow_pos k, qPow_pos l]
    have hzw_sum : |z + w| ≤ δ₁ / 2 := (abs_add_le _ _).trans (by linarith [hzw_abs.1, hzw_abs.2])
    -- Key optimality identity for `D_k(a, c) = E_k(a, c) + H(c) - H(a) ≥ 0, D_k(a, z) = 0`!
    have hD_tay : ∀ (x : ℝ) (n : ℕ) (c : ℝ), |x| ≤ δ₁ → 1 ≤ n →
        |halfMin x n| ≤ δ₁ / 4 → |c| ≤ δ₁ / 2 →
        |finE x c n + halfH c - halfH x - (1 / 2 : ℝ) * (c - halfMin x n) ^ 2| ≤
          1500 * ((n : ℝ) * qPow (2 * n) + max |c| |halfMin x n| ^ 2) * (c - halfMin x n) ^ 2 +
          2000 * max |c| |halfMin x n| ^ 3 * |c - halfMin x n| :=
      fun _ _ _ hx hn hsn hc => finD_tay hx hn hsn hc
    have hsplit_E : ∀ c : ℝ, |c| ≤ δ₁ → finE a b m ≤ finE a c k + finE c b l := by
      intro c hc
      let cat : Fin (m + 1) → ℝ := fun i =>
        if h : i.val ≤ k then finMin a c k ⟨i.val, by omega⟩ else finMin c b l ⟨i.val - k, by omega⟩
      have hsk := (finMin_spec (m := k) (by omega) ha hc).1
      have hsl := (finMin_spec (m := l) (by omega) hc hb).1
      have hcat_adm : cat ∈ finAdm δ₁ a b m :=
        ⟨by dsimp only [cat]; exact hsk.1,
         by dsimp only [cat]; rw [dite_eq_right (by simp; omega)]
            rw [show (⟨(Fin.last m).val - k, by omega⟩ : Fin (l + 1)) = Fin.last l from Fin.ext rfl]
            exact hsl.2.1,
         fun i => by dsimp only [cat]; split_ifs with h; exact hsk.2.2 _; exact hsl.2.2 _⟩
      have hFcat : finF m cat = finE a c k + finE c b l := by
        unfold finF finE
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < k)]
        congr 1
        · refine Finset.sum_bij (fun (i : Fin m) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
            (fun i hi => by
              have hlt := (Finset.mem_filter.mp hi).2
              dsimp only [cat]
              rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega),
                dite_eq_left (by simp only [Fin.val_succ]; omega)]
              congr 2)
        · refine Finset.sum_bij (fun (i : Fin m) _ => ⟨i.val - k, by
            have := i.isLt; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i1 h1 i2 h2 heq => by
              have h1' := not_lt.mp (Finset.mem_filter.mp h1).2
              have h2' := not_lt.mp (Finset.mem_filter.mp h2).2
              exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
            (fun r _ => ⟨⟨r.val + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have hge := not_lt.mp (Finset.mem_filter.mp hi).2
              dsimp only [cat]
              by_cases heq : i.val = k
              · rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega),
                  dite_eq_right (by simp only [Fin.val_succ]; omega),
                  show (⟨i.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega), hsk.2.1,
                  show (⟨i.val - k, by omega⟩ : Fin l).castSucc = 0 from Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega), hsl.1]
                congr 2; exact Fin.ext (by simp only [Fin.val_succ]; omega)
              · rw [dite_eq_right (by simp only [Fin.val_castSucc]; omega),
                  dite_eq_right (by simp only [Fin.val_succ]; omega)]
                congr 2 <;> exact Fin.ext (by simp only [Fin.val_succ]; omega))
      exact ((finMin_spec hm ha hb).2 hcat_adm).trans_eq hFcat
    have hsplit_eq : ∃ cm : ℝ, |cm| ≤ 4 * δ₀ * qPow k ∧ finE a b m = finE a cm k + finE cm b l := by
      set cm := finMin a b m ⟨k, by omega⟩
      have hcm_bd : |cm| ≤ 4 * δ₀ * qPow k := by
        have h1 := finMin_decay hm ha hb ⟨k, by omega⟩
        simp only [show m - k = l by omega] at h1
        have hql' : qPow l ≤ qPow k := qPow_anti (by omega : k ≤ l)
        have hsum : |a| * qPow k + |b| * qPow l ≤ 2 * δ₀ * qPow k := by
          have hb_l : |b| * qPow l ≤ δ₀ * qPow k :=
            mul_le_mul hb0 hql' (qPow_pos l).le (by unfold δ₀; norm_num)
          have ha_k : |a| * qPow k ≤ δ₀ * qPow k :=
            mul_le_mul_of_nonneg_right ha0 (qPow_pos k).le
          linarith
        linarith
      have hcm_le : |cm| ≤ δ₁ := by unfold δ₀ at hcm_bd; unfold δ₁; nlinarith only [hcm_bd, hqk_le]
      let p1 : Fin (k + 1) → ℝ := fun i => finMin a b m ⟨i.val, by omega⟩
      let p2 : Fin (l + 1) → ℝ := fun i => finMin a b m ⟨i.val + k, by omega⟩
      have hp1 : p1 ∈ finAdm δ₁ a cm k := ⟨(finMin_spec hm ha hb).1.1, rfl, fun i => (finMin_spec hm ha hb).1.2.2 _⟩
      have hp2 : p2 ∈ finAdm δ₁ cm b l :=
        ⟨by dsimp only [p2, cm]; congr 1; exact Fin.ext (by simp),
         by dsimp only [p2]; rw [show (⟨(Fin.last l).val + k, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by dsimp; omega)]
            exact (finMin_spec hm ha hb).1.2.1,
         fun i => (finMin_spec hm ha hb).1.2.2 _⟩
      have hF : finE a b m = finF k p1 + finF l p2 := by
        unfold finE finF
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < k)]
        congr 1
        · exact Finset.sum_bij (fun (i : Fin m) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        · exact Finset.sum_bij (fun (i : Fin m) _ => ⟨i.val - k, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun i1 h1 i2 h2 heq => Fin.ext (by
              have := congrArg Fin.val heq; dsimp at this
              have := not_lt.mp (Finset.mem_filter.mp h1).2
              have := not_lt.mp (Finset.mem_filter.mp h2).2; omega))
            (fun r _ => ⟨⟨r.val + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have hge := not_lt.mp (Finset.mem_filter.mp hi).2
              congr 2 <;> exact Fin.ext (by dsimp; omega))
      have hg1 : finE a cm k ≤ finF k p1 := (finMin_spec (by omega) ha hcm_le).2 hp1
      have hg2 : finE cm b l ≤ finF l p2 := (finMin_spec (by omega) hcm_le hb).2 hp2
      exact ⟨cm, hcm_bd, le_antisymm (hsplit_E cm hcm_le) (by linarith)⟩
    obtain ⟨cm, hcm_bd, hcm_eq⟩ := hsplit_eq
    -- Evaluate error of `P_m(a,b)` vs `-z * w` at both `c = z + w` (upper bound) and `c = cm` (lower bound)!
    have herr_at : ∀ c : ℝ, |c| ≤ qPow k / 2 →
        |finE a c k + finE c b l - halfH a - halfH b - ((1 / 2 : ℝ) * (c - z - w) ^ 2 - z * w)| ≤
          10 ^ 5 * (m : ℝ) * qPow k ^ 4 := by
      intro c hc
      have hc_le : |c| ≤ δ₁ / 2 := hc.trans (by unfold δ₁; linarith [hqk_le])
      have hT1 := hD_tay a k c ha (by omega) hzw_abs.1 hc_le
      have hT2 := hD_tay b l c hb (by omega) hzw_abs.2 hc_le
      have hT3 := halfH_taylor (by rw [abs_zero]; unfold δ₁; linarith : |(0 : ℝ)| ≤ δ₁ / 2) hc_le
      rw [halfH_zero, sub_zero, zero_div, zero_mul, sub_zero, abs_zero, max_eq_left (abs_nonneg c),
        show c - 0 = c by ring] at hT3
      have hH_err : |2 * halfH c - c ^ 2 / 2| ≤ 2000 * |c| ^ 4 := by
        have h4 : |c| ^ 3 * |c| = |c| ^ 4 := by ring
        rw [abs_le]; constructor <;> nlinarith only [h4, (abs_le.mp hT3).1, (abs_le.mp hT3).2, sq_abs c]
      have hql2 : qPow (2 * l) ≤ qPow (2 * k) := qPow_anti (by omega)
      have hq2k : qPow (2 * k) = qPow k ^ 2 := qPow_two_mul k
      have hz_le_q : |z| ≤ qPow k :=
        calc |z| ≤ 2 * |a| * qPow k := hz_bd
          _ ≤ 2 * δ₀ * qPow k := mul_le_mul_of_nonneg_right (by linarith) (qPow_pos k).le
          _ ≤ qPow k := by unfold δ₀; linarith [qPow_pos k]
      have hw_le_q : |w| ≤ qPow k :=
        calc |w| ≤ 2 * |b| * qPow l := hw_bd
          _ ≤ 2 * δ₀ * qPow k := mul_le_mul (by linarith) hql_le (qPow_pos l).le (by unfold δ₀; norm_num)
          _ ≤ qPow k := by unfold δ₀; linarith [qPow_pos k]
      have hc_q : |c| ≤ qPow k := hc.trans (by linarith [qPow_pos k])
      have hcz : |c - z| ≤ 2 * qPow k := (abs_sub _ _).trans (by linarith)
      have hcw : |c - w| ≤ 2 * qPow k := (abs_sub _ _).trans (by linarith)
      have hmz : max |c| |z| ≤ qPow k := max_le hc_q hz_le_q
      have hmw : max |c| |w| ≤ qPow k := max_le hc_q hw_le_q
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show k ≤ m by omega)
      have hlm : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show l ≤ m by omega)
      have hT1_ub : |finE a c k + halfH c - halfH a - (1 / 2 : ℝ) * (c - z) ^ 2| ≤ 16000 * (m : ℝ) * qPow k ^ 4 := by
        have h1 : (c - z) ^ 2 ≤ 4 * qPow k ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hcz 2; rw [sq_abs] at this; linarith [show (2 * qPow k) ^ 2 = 4 * qPow k ^ 2 by ring]
        have h2 : max |c| |z| ^ 2 ≤ qPow k ^ 2 := pow_le_pow_left₀ ((abs_nonneg c).trans (le_max_left _ _)) hmz 2
        have h3 : max |c| |z| ^ 3 ≤ qPow k ^ 3 := pow_le_pow_left₀ ((abs_nonneg c).trans (le_max_left _ _)) hmz 3
        have hkp : (k : ℝ) * qPow (2 * k) ≤ (m : ℝ) * qPow k ^ 2 := by
          rw [hq2k]; exact mul_le_mul_of_nonneg_right hkm (sq_nonneg _)
        have hp1 : ((k : ℝ) * qPow (2 * k) + max |c| |z| ^ 2) * (c - z) ^ 2 ≤
            4 * ((m : ℝ) + 1) * qPow k ^ 4 := by
          have hsum : (k : ℝ) * qPow (2 * k) + max |c| |z| ^ 2 ≤ ((m : ℝ) + 1) * qPow k ^ 2 := by linarith
          calc _ ≤ ((m : ℝ) + 1) * qPow k ^ 2 * (4 * qPow k ^ 2) :=
              mul_le_mul hsum h1 (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg (qPow k)))
            _ = 4 * ((m : ℝ) + 1) * qPow k ^ 4 := by ring
        have hp2 : max |c| |z| ^ 3 * |c - z| ≤ 2 * qPow k ^ 4 := by
          calc _ ≤ qPow k ^ 3 * (2 * qPow k) := mul_le_mul h3 hcz (abs_nonneg _) (pow_nonneg (qPow_pos k).le 3)
            _ = 2 * qPow k ^ 4 := by ring
        have hq4 : 0 ≤ qPow k ^ 4 := pow_nonneg (qPow_pos k).le 4
        have hm_q4 : qPow k ^ 4 ≤ (m : ℝ) * qPow k ^ 4 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 hq4
        linarith
      have hT2_ub : |finE c b l + halfH c - halfH b - (1 / 2 : ℝ) * (c - w) ^ 2| ≤ 16000 * (m : ℝ) * qPow k ^ 4 := by
        have hc1 : |c| ≤ δ₁ := hc_le.trans (by unfold δ₁; linarith)
        have hr := finE_rev (by omega : 1 ≤ l) hc1 hb
        rw [← hr]
        have h1 : (c - w) ^ 2 ≤ 4 * qPow k ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hcw 2; rw [sq_abs] at this; linarith [show (2 * qPow k) ^ 2 = 4 * qPow k ^ 2 by ring]
        have h2 : max |c| |w| ^ 2 ≤ qPow k ^ 2 := pow_le_pow_left₀ ((abs_nonneg c).trans (le_max_left _ _)) hmw 2
        have h3 : max |c| |w| ^ 3 ≤ qPow k ^ 3 := pow_le_pow_left₀ ((abs_nonneg c).trans (le_max_left _ _)) hmw 3
        have hlp : (l : ℝ) * qPow (2 * l) ≤ (m : ℝ) * qPow k ^ 2 := by
          calc (l : ℝ) * qPow (2 * l) ≤ (m : ℝ) * qPow (2 * k) :=
              mul_le_mul hlm hql2 (qPow_pos _).le (by linarith)
            _ = (m : ℝ) * qPow k ^ 2 := by rw [hq2k]
        have hp1 : ((l : ℝ) * qPow (2 * l) + max |c| |w| ^ 2) * (c - w) ^ 2 ≤
            4 * ((m : ℝ) + 1) * qPow k ^ 4 := by
          have hsum : (l : ℝ) * qPow (2 * l) + max |c| |w| ^ 2 ≤ ((m : ℝ) + 1) * qPow k ^ 2 := by linarith
          calc _ ≤ ((m : ℝ) + 1) * qPow k ^ 2 * (4 * qPow k ^ 2) :=
              mul_le_mul hsum h1 (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg (qPow k)))
            _ = 4 * ((m : ℝ) + 1) * qPow k ^ 4 := by ring
        have hp2 : max |c| |w| ^ 3 * |c - w| ≤ 2 * qPow k ^ 4 := by
          calc _ ≤ qPow k ^ 3 * (2 * qPow k) := mul_le_mul h3 hcw (abs_nonneg _) (pow_nonneg (qPow_pos k).le 3)
            _ = 2 * qPow k ^ 4 := by ring
        have hq4 : 0 ≤ qPow k ^ 4 := pow_nonneg (qPow_pos k).le 4
        have hm_q4 : qPow k ^ 4 ≤ (m : ℝ) * qPow k ^ 4 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 hq4
        linarith
      have hH_ub : |2 * halfH c - c ^ 2 / 2| ≤ 2000 * (m : ℝ) * qPow k ^ 4 := by
        have hc4 : |c| ^ 4 ≤ qPow k ^ 4 := pow_le_pow_left₀ (abs_nonneg c) hc_q 4
        have hm_q4 : qPow k ^ 4 ≤ (m : ℝ) * qPow k ^ 4 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 (pow_nonneg (qPow_pos k).le 4)
        linarith
      have hid : (finE a c k + finE c b l - halfH a - halfH b) - ((1 / 2 : ℝ) * (c - z - w) ^ 2 - z * w) =
          (finE a c k + halfH c - halfH a - (1 / 2 : ℝ) * (c - z) ^ 2) +
          (finE c b l + halfH c - halfH b - (1 / 2 : ℝ) * (c - w) ^ 2) -
          (2 * halfH c - c ^ 2 / 2) := by ring
      rw [hid]
      have h1 := abs_sub
        ((finE a c k + halfH c - halfH a - (1 / 2 : ℝ) * (c - z) ^ 2) +
          (finE c b l + halfH c - halfH b - (1 / 2 : ℝ) * (c - w) ^ 2))
        (2 * halfH c - c ^ 2 / 2)
      have h2 := abs_add_le
        (finE a c k + halfH c - halfH a - (1 / 2 : ℝ) * (c - z) ^ 2)
        (finE c b l + halfH c - halfH b - (1 / 2 : ℝ) * (c - w) ^ 2)
      have hm_nn : 0 ≤ (m : ℝ) * qPow k ^ 4 := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (qPow_pos k).le 4)
      linarith
    have hP_asymp : |finE a b m - halfH a - halfH b + z * w| ≤ 10 ^ 5 * (m : ℝ) * qPow k ^ 4 := by
      have hup : finE a b m - halfH a - halfH b + z * w ≤ 10 ^ 5 * (m : ℝ) * qPow k ^ 4 := by
        have hz_q : |z| ≤ qPow k / 10 :=
          calc |z| ≤ 2 * |a| * qPow k := hz_bd
            _ ≤ 2 * δ₀ * qPow k := mul_le_mul_of_nonneg_right (by linarith) (qPow_pos k).le
            _ = qPow k / 10 := by unfold δ₀; ring
        have hw_q : |w| ≤ qPow k / 10 :=
          calc |w| ≤ 2 * |b| * qPow l := hw_bd
            _ ≤ 2 * δ₀ * qPow k := mul_le_mul (by linarith) hql_le (qPow_pos l).le (by unfold δ₀; norm_num)
            _ = qPow k / 10 := by unfold δ₀; ring
        have hzw_q : |z + w| ≤ qPow k / 2 := (abs_add_le _ _).trans (by linarith [qPow_pos k])
        have he := herr_at (z + w) hzw_q
        have hs := hsplit_E (z + w) (hzw_sum.trans (by linarith [δ₁_pos]))
        have hz0 : (1 / 2 : ℝ) * (z + w - z - w) ^ 2 = 0 := by ring
        rw [hz0, zero_sub] at he; linarith [(abs_le.mp he).2]
      have hlo : -(10 ^ 5 * (m : ℝ) * qPow k ^ 4) ≤ finE a b m - halfH a - halfH b + z * w := by
        have hcm_q : |cm| ≤ qPow k / 2 :=
          hcm_bd.trans (by unfold δ₀; linarith [qPow_pos k])
        have he := herr_at cm hcm_q
        rw [hcm_eq]
        have hsq : 0 ≤ (1 / 2 : ℝ) * (cm - z - w) ^ 2 := by positivity
        linarith [(abs_le.mp he).1]
      exact abs_le.mpr ⟨hlo, hup⟩
    -- Replace `z * w` with `ampA a * ampA b * qPow m` using `halfMin_asymp`!
    have hz_as := halfMin_asymp ha k
    have hw_as := halfMin_asymp hb l
    have hAa_eq : ampA a = ampA0 a := by
      unfold ampA; rw [ite_eq_right (by linarith [(abs_le.mp ha).1]), ite_eq_left (abs_le.mp ha).2]
    have hAb_eq : ampA b = ampA0 b := by
      unfold ampA; rw [ite_eq_right (by linarith [(abs_le.mp hb).1]), ite_eq_left (abs_le.mp hb).2]
    have hqkl : qPow k * qPow l = qPow m := by rw [← qPow_add, hkl]
    have hql_lb : qPow k / 3 ≤ qPow l := by
      unfold qPow
      have h1 : (3 : ℝ) ^ (-(k : ℤ)) / 3 = (3 : ℝ) ^ (-(k : ℤ) - 1) := by
        rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
      rw [h1]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hqm_rel : qPow k ^ 4 ≤ 81 * qPow m ^ 2 := by
      rw [← hqkl, mul_pow]
      have hsq : qPow k ^ 2 / 9 ≤ qPow l ^ 2 := by nlinarith only [hql_lb, qPow_pos k, qPow_pos l]
      nlinarith only [hsq, sq_nonneg (qPow k)]
    have hzw_as : |z * w - ampA a * ampA b * qPow m| ≤ 1000 * qPow m ^ 2 := by
      rw [hAa_eq, hAb_eq, ← hqkl]
      have hid : z * w - ampA0 a * ampA0 b * (qPow k * qPow l) =
          (z - ampA0 a * qPow k) * w + (ampA0 a * qPow k) * (w - ampA0 b * qPow l) := by ring
      rw [hid]
      have hq3k : qPow (3 * k) = qPow k ^ 3 := by unfold qPow; rw [pow_succ, sq, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
      have hq3l : qPow (3 * l) = qPow l ^ 3 := by unfold qPow; rw [pow_succ, sq, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
      have h1 : |z - ampA0 a * qPow k| * |w| ≤ (1000 * |a| ^ 3 * qPow k ^ 3) * (2 * |b| * qPow l) :=
        mul_le_mul (by rwa [hq3k] at hz_as) hw_bd (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg a) 3)) (pow_nonneg (qPow_pos k).le 3))
      have hA_le : |ampA0 a| ≤ 1 := by
        have hdiff := (ampA0_bounds ha).2
        have h3 : |a| ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg a) ha 3
        unfold δ₁ at ha; linarith [abs_sub_abs_le_abs_sub (ampA0 a) a]
      have h2 : |ampA0 a * qPow k| * |w - ampA0 b * qPow l| ≤ qPow k * (1000 * |b| ^ 3 * qPow l ^ 3) := by
        rw [abs_mul, abs_of_pos (qPow_pos k)]
        exact mul_le_mul (by nlinarith only [hA_le, qPow_pos k]) (by rwa [hq3l] at hw_as) (abs_nonneg _) (qPow_pos k).le
      have htri := abs_add_le ((z - ampA0 a * qPow k) * w) ((ampA0 a * qPow k) * (w - ampA0 b * qPow l))
      rw [abs_mul, abs_mul] at htri
      have ha3 : |a| ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg a) ha0 3
      have hb3 : |b| ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg b) hb0 3
      have ha3b : |a| ^ 3 * |b| ≤ 1 / 160000 := by
        have := mul_le_mul ha3 hb0 (abs_nonneg b) (by positivity)
        unfold δ₀ at this; linarith
      have hk_rel : qPow k ^ 3 * qPow l ≤ 3 * qPow m ^ 2 := by
        rw [← hqkl, mul_pow]
        have : qPow k ^ 2 / 3 ≤ qPow k * qPow l := by nlinarith only [hql_lb, qPow_pos k]
        nlinarith only [this, qPow_pos k, qPow_pos l]
      have hl_rel : qPow k * qPow l ^ 3 ≤ qPow m ^ 2 := by
        rw [← hqkl, mul_pow]
        calc qPow k * qPow l ^ 3 = (qPow k * qPow l ^ 2) * qPow l := by ring
          _ ≤ (qPow k * qPow l ^ 2) * qPow k := mul_le_mul_of_nonneg_left hql_le (mul_nonneg (qPow_pos k).le (sq_nonneg _))
          _ = qPow k ^ 2 * qPow l ^ 2 := by ring
      have hq3l_nn : 0 ≤ qPow k ^ 3 * qPow l := mul_nonneg (pow_nonneg (qPow_pos k).le 3) (qPow_pos l).le
      have hql3_nn : 0 ≤ qPow k * qPow l ^ 3 := mul_nonneg (qPow_pos k).le (pow_nonneg (qPow_pos l).le 3)
      have hb1 : (1000 * |a| ^ 3 * qPow k ^ 3) * (2 * |b| * qPow l) ≤ (1 / 80 : ℝ) * (qPow k ^ 3 * qPow l) := by
        have hrew : (1000 * |a| ^ 3 * qPow k ^ 3) * (2 * |b| * qPow l) = 2000 * (|a| ^ 3 * |b|) * (qPow k ^ 3 * qPow l) := by ring
        rw [hrew]; nlinarith only [ha3b, hq3l_nn]
      have hb2 : qPow k * (1000 * |b| ^ 3 * qPow l ^ 3) ≤ (1 / 8 : ℝ) * (qPow k * qPow l ^ 3) := by
        have hrew : qPow k * (1000 * |b| ^ 3 * qPow l ^ 3) = 1000 * |b| ^ 3 * (qPow k * qPow l ^ 3) := by ring
        rw [hrew]; nlinarith only [hb3, hql3_nn]
      rw [hqkl]
      linarith [sq_nonneg (qPow m)]
    have htri := abs_sub (finE a b m - halfH a - halfH b + z * w) (z * w - ampA a * ampA b * qPow m)
    have hrew : (finE a b m - halfH a - halfH b + z * w) - (z * w - ampA a * ampA b * qPow m) =
        finE a b m - halfH a - halfH b + ampA a * ampA b * qPow m := by ring
    rw [hrew] at htri
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : 10 ^ 5 * (m : ℝ) * qPow k ^ 4 ≤ 81 * 10 ^ 5 * (m : ℝ) * qPow m ^ 2 := by
      nlinarith only [hqm_rel, hm1, sq_nonneg (qPow m)]
    nlinarith only [htri, hP_asymp, hzw_as, h1, hm1, sq_nonneg (qPow m)]

end GeoHardJunction
