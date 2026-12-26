import Conjectures.Goldbach.SurplusAffineHingeSize.ConclusionDefs

/-! The two hinge heights are both admissible for the row bound. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace SASH.Endgame

-- The telescoping estimate is adapted from
-- Conjectures.Goldbach.SurplusAffineTrim.
set_option maxHeartbeats 2500000 in
private lemma prod_one_sub_inv_sq_eq (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) = ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.prod_insert hnot, ih hk1]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      push_cast
      field_simp
      ring

set_option maxHeartbeats 2500000 in
private lemma twin_prime_tprod_ge_half :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_nn : ∀ p : ℕ, 0 ≤ f p := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hden : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by linarith)]; exact hden
      linarith
    · norm_num
  have hf_le1 : ∀ p : ℕ, f p ≤ 1 := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · norm_num
  have hfin_ge_half : ∀ s : Finset ℕ, (1 / 2 : ℝ) ≤ ∏ p ∈ s, f p := by
    intro s
    let s1 := s.filter (fun p => p.Prime ∧ 2 < p)
    have heq_s1 : ∏ p ∈ s, f p = ∏ p ∈ s1, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      dsimp only [s1, f]
      rw [Finset.prod_filter]
    rw [heq_s1]
    let t := s1.image (fun p => p - 1)
    have hinj : Set.InjOn (fun p => p - 1) (s1 : Set ℕ) := by
      intro p hp q hq heq
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
      dsimp only at heq
      omega
    have ht_eq : ∏ p ∈ s1, (1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 from Nat.cast_sub (by omega)]
    rw [ht_eq]
    let K := max 2 (t.sup id)
    have ht_sub : t ⊆ Finset.Icc 2 K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hle_sup : p - 1 ≤ t.sup id := Finset.le_sup (f := id) hm
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hle_sup (le_max_right _ _)⟩
    have hge_Icc : ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
      have hsplit :
          ∏ m ∈ Finset.Icc 2 K, (1 - 1 / ((m : ℝ) ^ 2)) =
            (∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2))) *
              (∏ m ∈ Finset.Icc 2 K \ t, (1 - 1 / ((m : ℝ) ^ 2))) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht_sub]
      rw [hsplit]
      have hrest_le1 : ∏ m ∈ Finset.Icc (2 : ℕ) K \ t, (1 - 1 / ((m : ℝ) ^ 2)) ≤ 1 := by
        have h := Finset.prod_le_prod₀ (s := Finset.Icc (2 : ℕ) K \ t)
          (f := fun m : ℕ => 1 - 1 / ((m : ℝ) ^ 2)) (g := fun _ : ℕ => (1 : ℝ))
          (fun m hm => by
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
            have : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
            linarith)
          (fun m _ => by
            have hnn : 0 ≤ 1 / ((m : ℝ) ^ 2) := by positivity
            linarith)
        simpa only [Finset.prod_const_one] using h
      have ht_nn : 0 ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) ^ 2)) := by
        refine Finset.prod_nonneg (fun m hm => ?_)
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (ht_sub hm)).1
        have : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      nlinarith
    have hval := prod_one_sub_inv_sq_eq K (by omega)
    have hK_ge : (1 / 2 : ℝ) ≤ ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    exact hK_ge.trans (by linarith)
  have hsum_term : Summable (fun p : ℕ => f p - 1) := by
    have hmaj : Summable (fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hmaj_sub : Summable (fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      have h0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := hmaj
      have hcomp : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2)) := by
        rw [← summable_nat_add_iff 1]
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] using h0
      exact hcomp.congr_cofinite (Filter.eventually_cofinite.mpr (by
        refine (Set.finite_singleton 0).subset ?_
        intro n hn
        simp only [Set.mem_ofPred_eq] at hn
        by_contra hne
        exact hn (ite_eq_right hne)))
    refine Summable.of_norm_bounded (g := fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)) hmaj_sub ?_
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp3 : 3 ≤ p := hp.2
      rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 from Nat.cast_sub (by omega)]
      have hnn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      simp only [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact le_refl _
    · simp only [sub_self, norm_zero]
      positivity
  have hmult : Multipliable f := by
    have h := Real.multipliable_one_add_of_summable hsum_term
    simpa only [add_sub_cancel] using h
  have htend : Filter.Tendsto (fun n : ℕ => ∏ p ∈ Finset.range n, f p) Filter.atTop (nhds (∏' p : ℕ, f p)) :=
    hmult.hasProd.tendsto_prod_nat
  exact ge_of_tendsto htend (Filter.Eventually.of_forall (fun n => hfin_ge_half (Finset.range n)))

set_option maxHeartbeats 2500000 in
lemma product_pos (N : ℕ) : 0 < product N := by
  apply Finset.prod_pos
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

lemma product_le_sigma (N : ℕ) : product N ≤ sigma N := by
  exact le_mul_of_one_le_left (product_pos N).le (by linarith [twin_prime_tprod_ge_half])

set_option maxHeartbeats 2500000 in
lemma M_pos {N : ℕ} (hn : 2 ≤ N) : 0 < M N := by
  have hp := (product_pos N).trans_le (product_le_sigma N)
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  unfold M
  positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private lemma low_cutoff :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/3:ℝ) < lo N := by
  have h := (isLittleO_log_rpow_rpow_atTop ((300:ℕ):ℝ) (show 0 < (2:ℝ)/3 by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop (2:ℕ)] with N hp hn
  have hn1 : (1:ℝ) < N := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn1
  have hl := Real.log_pos hn1
  have hp' : (Real.log N)^300 < (N:ℝ)^((2:ℝ)/3) := by
    change ‖Real.log N ^ ((300:ℕ):ℝ)‖ ≤ 1/2 * ‖(N:ℝ)^((2:ℝ)/3)‖ at hp
    rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at hp
    linarith only [hp,Real.rpow_pos_of_pos hn0 ((2:ℝ)/3)]
  rw [lo, lt_div_iff₀ (by positivity)]
  refine (mul_lt_mul_of_pos_left hp' (Real.rpow_pos_of_pos hn0 _)).trans_eq ?_
  rw [← Real.rpow_add hn0,show (1:ℝ)/3+2/3 = 1 by norm_num, Real.rpow_one]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
lemma heights {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (he' : ε < 1/1000) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ (N:ℝ)^(1/3:ℝ) < lo N ∧
      0 < Y N ∧ 0 < Z N ε ∧
      ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^(1/2-δ) →
      δ/2 ≤ height N g (Y N) ∧ height N g (Y N) + lx N g ≤ 0.501 ∧
      δ/2 ≤ height N g (Z N ε) ∧ height N g (Z N ε) + lx N g ≤ 0.501 := by
  have h := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (zero_lt_one : (0:ℝ) < 1)).bound
    (show 0 < δ/6 by positivity)
  have top : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually h,low_cutoff,eventually_ge_atTop (2:ℕ)] with N hp hlo hn
  have hn1 : (1:ℝ) < N := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn1
  have hl := Real.log_pos hn1
  change ‖Real.log (Real.log N) ^ ((4:ℕ):ℝ)‖ ≤ δ/6 * ‖(Real.log N)^((1:ℝ))‖ at hp
  rw [Real.rpow_natCast, Real.rpow_one,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg hl.le] at hp
  have hy : 0 < Y N := by unfold Y; positivity
  have hz : 0 < Z N ε := by unfold Z; positivity
  refine ⟨hn,hlo,hy,hz,?_⟩
  intro g hg hg'
  have hg0 : (0:ℝ) < g := by exact_mod_cast hg
  have hlg := Real.log_le_log hg0 hg'
  rw [Real.log_rpow hn0] at hlg
  have hye : Real.log (Y N) = (1:ℝ)/2 * Real.log N - 3*(Real.log (Real.log N))^4 := by
    rw [Y, Real.log_mul (by positivity) (by positivity), Real.log_exp,Real.log_sqrt hn0.le]
    ring
  have hze : Real.log (Z N ε) = (1/2+ε)*Real.log N := Real.log_rpow hn0 _
  unfold height lx
  rw [Real.log_div hy.ne' hg0.ne', Real.log_div hz.ne' hg0.ne', hye,hze,← add_div,← add_div]
  refine ⟨(le_div_iff₀ hl).mpr ?_,(div_le_iff₀ hl).mpr ?_,
    (le_div_iff₀ hl).mpr ?_,(div_le_iff₀ hl).mpr ?_⟩
  · linarith only [hp,hlg]
  · linarith only [hl,show 0 ≤ Real.log (Real.log N)^4 by positivity]
  · nlinarith only [hlg,mul_pos hd hl,mul_pos he hl]
  · linarith only [mul_lt_mul_of_pos_right he' hl]

end SASH.Endgame
