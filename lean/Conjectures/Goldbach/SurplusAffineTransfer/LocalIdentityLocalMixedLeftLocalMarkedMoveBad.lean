import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeftLocalMarkedMoveDefs

/- The prime-power box and counting lemmas are adapted from the verified
   Conjectures.Goldbach.SurplusAffineRealPair. -/
open Finset Filter
noncomputable section
namespace SAXTMV

private noncomputable def rpBox (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/2)⌋₊ ×ˢ
  (Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/3)⌋₊ ×ˢ Finset.Icc 1 ⌊Real.log N/Real.log 2⌋₊)

def rpBad (N : ℕ) : Finset ℕ :=
  (rpBox N).image (fun t => t.1^t.2.2 * t.2.1) ∪
  (rpBox N).image (fun t => t.2.1^t.2.2 * t.1)

set_option maxHeartbeats 2500000 in
lemma rpBad_card (N : ℕ) : ((rpBad N).card:ℝ) ≤
    2 * (N:ℝ)^((5:ℝ)/6) * (Real.log N/Real.log 2) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL := Real.log_natCast_nonneg N
  have hq : ((rpBox N).card:ℝ) ≤
      (N:ℝ)^((1:ℝ)/2) * ((N:ℝ)^((1:ℝ)/3) * (Real.log N/Real.log 2)) := by
    simp only [rpBox, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
    gcongr <;> exact Nat.floor_le (by positivity)
  have hcard : (rpBad N).card ≤ (rpBox N).card + (rpBox N).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hcast : ((rpBad N).card:ℝ) ≤ ((rpBox N).card:ℝ) + (rpBox N).card := by exact_mod_cast hcard
  rw [← mul_assoc, ← Real.rpow_add_of_nonneg (Nat.cast_nonneg N) (by norm_num) (by norm_num),
      show (1:ℝ)/2+1/3=5/6 by norm_num] at hq
  linarith

set_option maxHeartbeats 2500000 in
private lemma rpExp {N k p : ℕ} (hp : 2 ≤ p) (hk : p ^ k ≤ N) :
    (k:ℝ) ≤ Real.log N / Real.log 2 := by
  have hpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2 : (2:ℝ)^k ≤ N := by exact_mod_cast (Nat.pow_le_pow_left hp k).trans hk
  have hh := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ hpos).mpr hh

set_option maxHeartbeats 2500000 in
private lemma rpIn {a b k N : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h1 : a^2 ≤ N) (h2 : b^3 ≤ N) (h3 : (k:ℝ) ≤ Real.log N / Real.log 2) :
    a^k * b ∈ rpBad N ∧ b^k * a ∈ rpBad N := by
  have root (d j : ℕ) (hj : 0 < j) (hd : d^j ≤ N) :
      (d:ℝ) ≤ (N:ℝ)^((1:ℝ)/j) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity), Real.rpow_natCast]
    exact_mod_cast hd
  have hm : (a,b,k) ∈ rpBox N := by
    simp only [rpBox, Finset.mem_product, Finset.mem_Icc]
    have ha' := root _ _ (by decide : 0 < 2) h1
    have hb' := root _ _ (by decide : 0 < 3) h2
    norm_num only [Nat.cast_ofNat] at ha' hb'
    exact ⟨⟨ha,Nat.le_floor ha'⟩,⟨hb,Nat.le_floor hb'⟩,hk,Nat.le_floor h3⟩
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,b,k),hm,rfl⟩),
         Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b,k),hm,rfl⟩)⟩

set_option maxHeartbeats 2500000 in
lemma rpPrime {N m : ℕ} (hm : m ≤ N) (hgood : m ∉ rpBad N)
    (hpow : IsPrimePow m) : m.Prime := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  by_cases h : k = 1
  · simpa [h] using hp
  have hsq := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ k)).trans hm
  have hN : 1 ≤ N := le_trans (Nat.pow_pos hp.pos) hm
  have hmul := (rpIn hp.pos (by decide : 0 < 1) hk hsq (by simpa using hN) (rpExp hp.two_le hm)).1
  exact False.elim (hgood (by simpa using hmul))

set_option maxHeartbeats 2500000 in
lemma rpSimple {N m r : ℕ} (h4 : 4 ≤ N) (hm : 0 < m) (hmN : m ≤ N)
    (hgood : m ∉ rpBad N) (hr : r.Prime) (hr3 : N < r^3) : ¬ r^2 ∣ m := by
  rintro ⟨b,rfl⟩
  have hb : 0 < b := Nat.pos_of_mul_pos_left hm
  have hbr : b < r := by
    by_contra! h
    exact (not_le_of_gt hr3) (calc
      r^3 = r^2*r := pow_succ _ _
      _ ≤ r^2*b := Nat.mul_le_mul_left _ h
      _ ≤ N := hmN)
  have hb3 : b^3 ≤ N := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hbr.le 2)).trans hmN
  have hr2 : r^2 ≤ N := (Nat.le_mul_of_pos_right _ hb).trans hmN
  have hk := rpExp (by decide : 2 ≤ 2) (show 2^2 ≤ N from h4)
  exact hgood (rpIn hr.pos hb (by decide : 0 < 2) hr2 hb3 hk).1

set_option maxHeartbeats 2500000 in
lemma rpLog {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (Real.log N)^k ≤ b*(N:ℝ)^s := by
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).def hb)
  obtain ⟨n,hn⟩ := exists_nat_gt x₀
  refine ⟨n,fun N hN => ?_⟩
  have ht := hx₀ (N:ℝ) (hn.le.trans (by exact_mod_cast hN))
  have hp := Real.rpow_nonneg (Nat.cast_nonneg N) s
  simp only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg hp,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) k)] at ht
  exact ht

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
theorem sigma_ge_one (N : ℕ) : 1 ≤ sigma N := by
  unfold sigma
  apply one_le_mul_of_one_le_of_one_le
  · linarith [twin_prime_tprod_ge_half]
  · apply Finset.one_le_prod₀
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]
    linarith

end SAXTMV
