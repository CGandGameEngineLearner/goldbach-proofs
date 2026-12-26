import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.TailH

/- Adapted for the quarter exponent from BH04.TailH by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 600000 in
lemma hPow2_quarter {R : Finset ℕ} {N : ℕ} (hN : 10 ^ 16 ≤ N) (hR : ∀ m ∈ R, N ≤ m)
    (hsmall : (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/2) ≤ 1 / 2) :
    hPow2 R 1 = 1 ∧
    (∀ n, 0 ≤ hPow2 R n) ∧
    (∀ n, 2 ≤ n → n < N ^ 2 → hPow2 R n = 0) ∧
    Summable (fun n : ℕ => hPow2 R n / (n : ℝ) ^ ((1:ℝ)/4)) ∧
    ∑' n : ℕ, hPow2 R n / (n : ℝ) ^ ((1:ℝ)/4) ≤ Real.exp (2 * (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/2)) ∧
    (∀ s : ℂ, 1 / 4 < s.re →
      LSeriesSummable (fun n => (hPow2 R n : ℂ)) s ∧
      LSeries (fun n => (hPow2 R n : ℂ)) s = ∏ m ∈ R, (1 - ((m ^ 2 : ℕ) : ℂ) ^ (-s))⁻¹) := by
  have hbase : ∀ (S : Finset ℕ), (∀ m ∈ S, N ≤ m) →
      hPow2 S 1 = 1 ∧
      (∀ n, 0 ≤ hPow2 S n) ∧
      (∀ n, 2 ≤ n → n < N ^ 2 → hPow2 S n = 0) ∧
      (∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, hPow2 S n / (n : ℝ) ^ ((1:ℝ)/4) ≤
        ∏ m ∈ S, (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4))⁻¹) ∧
      (∀ s : ℂ, 1 / 4 < s.re →
        LSeriesSummable (fun n => (hPow2 S n : ℂ)) s ∧
        LSeries (fun n => (hPow2 S n : ℂ)) s = ∏ m ∈ S, (1 - ((m ^ 2 : ℕ) : ℂ) ^ (-s))⁻¹) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp [hPow2], fun n => by
          change 0 ≤ (1 : ArithmeticFunction ℝ) n
          rw [ArithmeticFunction.one_apply]; split_ifs <;> norm_num,
        fun n hn _ => by
          change (1 : ArithmeticFunction ℝ) n = 0
          exact ArithmeticFunction.one_apply_ne (by omega),
        fun M => by
          simp only [hPow2, Finset.prod_empty]
          by_cases hM : 1 ≤ M
          · rw [Finset.sum_eq_single 1]
            · simp
            · intro n _ hne; exact by rw [ArithmeticFunction.one_apply_ne hne]; simp
            · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) h
          · simp [Finset.Icc_eq_empty (by omega)],
        fun s _ => by
          have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) →
              LSeries.term (fun n => (hPow2 ∅ n : ℂ)) s n = 0 := fun n hn => by
            simp only [Finset.mem_singleton] at hn
            by_cases hn0 : n = 0
            · subst hn0; simp [LSeries.term]
            · rw [LSeries.term_of_ne_zero hn0]; change ((1 : ArithmeticFunction ℝ) n : ℂ) / _ = 0
              rw [ArithmeticFunction.one_apply_ne hn]; simp
          refine ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans ?_⟩
          simp [hPow2, LSeries.term_of_ne_zero one_ne_zero]⟩
    | @insert a S ha ih =>
      have ⟨h1, hnn, hzero, hbd, hls⟩ := ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))
      have haN : N ≤ a := hS a (Finset.mem_insert_self a S)
      have ha2 : 2 ≤ a ^ 2 := by nlinarith
      have heq_f : hPow2 (insert a S) = geoAF (a ^ 2) * hPow2 S := by
        simp [hPow2, Finset.prod_insert ha]
      refine ⟨by rw [heq_f, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
          Finset.sum_singleton, geoAF_apply, ite_eq_left ⟨one_ne_zero, 0, pow_zero _⟩, one_mul, h1],
        fun n => by
          rw [heq_f, ArithmeticFunction.mul_apply]
          exact Finset.sum_nonneg fun p _ => mul_nonneg
            (by rw [geoAF_apply]; split_ifs <;> norm_num) (hnn p.2),
        fun n hn2 hnN => by
          rw [heq_f, ArithmeticFunction.mul_apply]
          refine Finset.sum_eq_zero fun p hp => ?_
          have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          have hp1 : p.1 ≠ 0 := fun h0 => hne (by rw [← hmul, h0, zero_mul])
          have hp2 : p.2 ≠ 0 := fun h0 => hne (by rw [← hmul, h0, mul_zero])
          by_cases h1eq : p.1 = 1
          · have h2eq : p.2 = n := by rw [h1eq, one_mul] at hmul; exact hmul
            rw [h2eq, hzero n hn2 hnN, mul_zero]
          · rw [geoAF_apply, ite_eq_right (by
              rintro ⟨_, k, hk⟩
              cases k with
              | zero => simp at hk; exact h1eq hk.symm
              | succ k =>
                have hd : a ^ 2 ∣ p.1 := ⟨(a ^ 2) ^ k, by rw [← hk, pow_succ, mul_comm]⟩
                have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hp1) hd
                have : p.1 ≤ n := Nat.le_of_dvd (by omega) ⟨p.2, hmul.symm⟩
                nlinarith), zero_mul],
        fun M => by
          rw [heq_f, Finset.prod_insert ha]
          have hg_nn : ∀ n, 0 ≤ geoAF (a ^ 2) n := fun n => by
            rw [geoAF_apply]; split_ifs <;> norm_num
          have hsub_mul : ∑ n ∈ Finset.Icc 1 M, (geoAF (a ^ 2) * hPow2 S) n / (n : ℝ) ^ ((1:ℝ)/4) ≤
              (∑ x ∈ Finset.Icc 1 M, geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/4)) *
              (∑ y ∈ Finset.Icc 1 M, hPow2 S y / (y : ℝ) ^ ((1:ℝ)/4)) := by
            have hL : ∑ n ∈ Finset.Icc 1 M, (geoAF (a ^ 2) * hPow2 S) n / (n : ℝ) ^ ((1:ℝ)/4) =
                ∑ x ∈ (Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal,
                  (geoAF (a ^ 2) x.2.1 / (x.2.1 : ℝ) ^ ((1:ℝ)/4)) *
                  (hPow2 S x.2.2 / (x.2.2 : ℝ) ^ ((1:ℝ)/4)) := by
              rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [ArithmeticFunction.mul_apply, Finset.sum_div]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul,
                Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
            rw [hL]
            calc _ = ∑ y ∈ ((Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal).image (fun x => x.2),
                    (geoAF (a ^ 2) y.1 / (y.1 : ℝ) ^ ((1:ℝ)/4)) *
                    (hPow2 S y.2 / (y.2 : ℝ) ^ ((1:ℝ)/4)) := by
                  rw [Finset.sum_image]
                  intro ⟨n1, p1, q1⟩ h1 ⟨n2, p2, q2⟩ h2 heq
                  dsimp only at heq
                  have hp : p1 = p2 := congrArg Prod.fst heq
                  have hq : q1 = q2 := congrArg Prod.snd heq
                  subst hp; subst hq
                  have h1d := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h1).2).1
                  have h2d := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h2).2).1
                  dsimp only at h1d h2d
                  have hn : n1 = n2 := h1d.symm.trans h2d
                  cases hn; rfl
              _ ≤ ∑ y ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
                    (geoAF (a ^ 2) y.1 / (y.1 : ℝ) ^ ((1:ℝ)/4)) *
                    (hPow2 S y.2 / (y.2 : ℝ) ^ ((1:ℝ)/4)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ =>
                    mul_nonneg (div_nonneg (hg_nn _) (by positivity)) (div_nonneg (hnn _) (by positivity)))
                  rcases Finset.mem_image.mp hy with ⟨⟨n, p1, p2⟩, hx, rfl⟩
                  have ⟨hn, hd⟩ := Finset.mem_sigma.mp hx
                  have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
                  have hp1 : 0 < p1 := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, zero_mul])
                  have hp2 : 0 < p2 := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, mul_zero])
                  exact Finset.mem_product.mpr
                    ⟨Finset.mem_Icc.mpr ⟨hp1, le_trans (Nat.le_mul_of_pos_right p1 hp2) (hmul.symm ▸ (Finset.mem_Icc.mp hn).2)⟩,
                     Finset.mem_Icc.mpr ⟨hp2, le_trans (Nat.le_mul_of_pos_left p2 hp1) (hmul.symm ▸ (Finset.mem_Icc.mp hn).2)⟩⟩
              _ = _ := by
                  rw [Finset.sum_product, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  exact (Finset.mul_sum (Finset.Icc 1 M) (fun y => hPow2 S y / (y : ℝ) ^ ((1:ℝ)/4))
                    (geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/4))).symm
          have hgeo_bd : ∑ x ∈ Finset.Icc 1 M, geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/4) ≤
              (1 - ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4))⁻¹ := by
            have hr0 : 0 ≤ ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) := by positivity
            have hr1 : ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < a ^ 2)) (by norm_num)
            have hle_sum : ∑ x ∈ Finset.Icc 1 M, geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/4) ≤
                ∑ k ∈ Finset.range (M + 1), (((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4)) ^ k := by
              rw [show ∑ x ∈ Finset.Icc 1 M, geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/4) =
                ∑ x ∈ (Finset.Icc 1 M).filter (fun x => ∃ k, (a ^ 2) ^ k = x), (x : ℝ) ^ (-(1:ℝ)/4) by
                  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x hx => ?_
                  have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
                  by_cases hk : ∃ k, (a ^ 2) ^ k = x
                  · rw [geoAF_apply, ite_eq_left ⟨hx0, hk⟩, ite_eq_left hk, one_div,
                      ← Real.rpow_neg (Nat.cast_nonneg _)]; congr 1; ring
                  · rw [geoAF_apply, ite_eq_right (fun h => hk h.2), ite_eq_right hk, zero_div]]
              refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
                (s := ((Finset.Icc 1 M).filter (fun x => ∃ k, (a ^ 2) ^ k = x)).image
                  (fun x => if h : ∃ k, (a ^ 2) ^ k = x then Classical.choose h else 0))
                (t := Finset.range (M + 1)) ?_ (fun _ _ _ => by positivity))
              · rw [Finset.sum_image]
                · refine Finset.sum_le_sum fun x hx => ?_
                  have hex := (Finset.mem_filter.mp hx).2
                  rw [dite_eq_left hex]
                  have hspec : (a ^ 2) ^ Classical.choose hex = x := Classical.choose_spec hex
                  have hx_c : (x : ℝ) = (((a ^ 2 : ℕ) : ℝ) ^ (Classical.choose hex : ℕ)) := by
                    exact_mod_cast hspec.symm
                  rw [hx_c, ← Real.rpow_natCast ((a ^ 2 : ℕ) : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
                    ← Real.rpow_natCast (((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4)), ← Real.rpow_mul (Nat.cast_nonneg _)]
                  ring_nf; exact le_rfl
                · intro x1 hx1 x2 hx2 heq
                  have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
                  dsimp only at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
                  rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, heq]
              · intro k hk
                rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
                have hex := (Finset.mem_filter.mp hx).2
                rw [dite_eq_left hex, Finset.mem_range]
                have hle : (a ^ 2) ^ Classical.choose hex ≤ M :=
                  (Classical.choose_spec hex).symm ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
                have h2 : 2 ^ Classical.choose hex ≤ (a ^ 2) ^ Classical.choose hex := Nat.pow_le_pow_left ha2 _
                have hlt := Nat.lt_two_pow_self (n := Classical.choose hex)
                omega
            refine hle_sum.trans ?_
            rw [geom_sum_eq hr1.ne, inv_eq_one_div]
            have hneg : ((((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4)) ^ (M + 1) - 1) / (((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) - 1) =
                (1 - (((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4)) ^ (M + 1)) / (1 - ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4)) := by
              have h1' : ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) - 1 ≠ 0 := by linarith
              have h2' : 1 - ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) ≠ 0 := by linarith
              rw [div_eq_div_iff h1' h2']; ring
            rw [hneg]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (M + 1)]) (by linarith)
          exact hsub_mul.trans (mul_le_mul hgeo_bd (hbd M)
            (Finset.sum_nonneg fun _ _ => div_nonneg (hnn _) (by positivity))
            (inv_nonneg.mpr (by
              have hlt : ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg
                  (show (1 : ℝ) < ((a ^ 2 : ℕ) : ℝ) by exact_mod_cast (by nlinarith : 1 < a ^ 2))
                  (by norm_num : -(1:ℝ)/4 < 0)
              linarith))),
        fun s hs => by
          have hg := LSeries_geoAF ha2 (by linarith)
          have hS' := hls s hs
          have hconv : LSeries.convolution (fun n => (geoAF (a ^ 2) n : ℂ)) (fun n => (hPow2 S n : ℂ)) =
              (fun n => (hPow2 (insert a S) n : ℂ)) := by
            ext n; rw [heq_f, ArithmeticFunction.mul_apply, LSeries.convolution_def]
            push_cast; rfl
          exact ⟨by rw [← hconv]; exact hg.1.convolution hS'.1,
            by rw [← hconv, LSeries_convolution' hg.1 hS'.1, hg.2, hS'.2, Finset.prod_insert ha]⟩⟩
  have ⟨h1, hnn, hzero, hbd, hls⟩ := hbase R hR
  have hprod_le : ∏ m ∈ R, (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4))⁻¹ ≤
      Real.exp (2 * (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/2)) := by
    have hfac : ∀ m ∈ R, (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4))⁻¹ ≤ Real.exp (2 * (N : ℝ) ^ (-(1:ℝ)/2)) := fun m hm => by
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hR m hm
      have hr : ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) ≤ (N : ℝ) ^ (-(1:ℝ)/2) := by
        push_cast
        have hNsq : (N : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ (2 : ℕ) := by gcongr
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hNsq (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hhalf : (N : ℝ) ^ (-(1:ℝ)/2) ≤ 1 / 2 := by
        have hN16 : (10 ^ 16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hN50 : (2 : ℝ) ≤ (N : ℝ) ^ ((1:ℝ)/2) := by
          have h5 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) := by
            have : (2 : ℝ) ^ (2 : ℕ) ≤ (10 ^ 16 : ℝ) := by norm_num
            linarith
          have hr := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hr
          norm_num at hr; exact hr
        rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) by ring, Real.rpow_neg (by linarith),
          inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      have hr0 : 0 ≤ ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) := by positivity
      have h1' : (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4))⁻¹ ≤ 1 + 2 * ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      exact h1'.trans (by linarith [Real.add_one_le_exp (2 * (N : ℝ) ^ (-(1:ℝ)/2))])
    calc ∏ m ∈ R, (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4))⁻¹
        ≤ ∏ _m ∈ R, Real.exp (2 * (N : ℝ) ^ (-(1:ℝ)/2)) :=
          Finset.prod_le_prod₀ (fun m hm => by
            have hm2 : (1 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by have := hR m hm; nlinarith : 1 < m ^ 2)
            have hlt : ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/4) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg hm2 (by norm_num : -(1:ℝ)/4 < 0)
            exact inv_nonneg.mpr (by linarith)) hfac
      _ = Real.exp (2 * (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/2)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; ring_nf
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, hPow2 R n / (n : ℝ) ^ ((1:ℝ)/4) ≤
      Real.exp (2 * (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/2)) := fun M => by
    cases M with
    | zero => simp; exact (Real.exp_pos _).le
    | succ M =>
      have hs : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hs, Finset.sum_insert (by simp), show hPow2 R 0 = 0 from (hPow2 R).map_zero,
        zero_div, zero_add]
      exact (hbd M).trans hprod_le
  have hsum : Summable (fun n : ℕ => hPow2 R n / (n : ℝ) ^ ((1:ℝ)/4)) :=
    summable_of_sum_range_le (fun n => div_nonneg (hnn n) (by positivity)) hpart
  exact ⟨h1, hnn, hzero, hsum, hsum.tsum_le_of_sum_range_le hpart, hls⟩

end Quarter
end

