import Conjectures.TriangleLogSaving.Gv03.BonAlt

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

-- The prime-product injection for the cost is from our earlier GU06 proof.
private lemma bill (y k : ℕ) (hy : 2 ≤ y) :
    (∑ s ∈ y.primesLE.powerset.filter (fun s => s.card ≤ k), ∏ p ∈ s, (p:ℝ))
      ≤ (y:ℝ)^(2*k) := by
  let S := y.primesLE.powerset.filter (fun s => s.card ≤ k)
  have aux (s : Finset ℕ) (hs : s ∈ S) : (∏ p ∈ s, p) ∈ Icc 1 (y^k) := by
    obtain ⟨a,c⟩ := mem_filter.mp hs
    have h := mem_powerset.mp a
    refine mem_Icc.mpr ⟨prod_pos (fun p hp => (Nat.prime_of_mem_primesLE (h hp)).pos), ?_⟩
    calc
      _ ≤ ∏ _p ∈ s, y := prod_le_prod (fun p hp => Nat.le_of_mem_primesLE (h hp))
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) c
  have inj (s : Finset ℕ) (hs : s ∈ S) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE
      (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have hc : S.card ≤ y^k := by
    suffices S.card ≤ (Icc 1 (y^k)).card by simpa using this
    exact card_le_card_of_injOn (fun s => ∏ p ∈ s, p) aux
      (fun s hs t ht e => (inj s hs).symm.trans ((congrArg Nat.primeFactors e).trans (inj t ht)))
  calc
    _ ≤ ∑ _s ∈ S, (y:ℝ)^k := sum_le_sum fun s hs => by
      rw [← Nat.cast_prod]
      exact_mod_cast (mem_Icc.mp (aux s hs)).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private def co (K i : ℕ) : ℝ := if i < K then (-1)^i else 0
private def endCo (K i : ℕ) : ℝ := if i = K then 1 else 0

private lemma atPoint (S : Finset ℕ) (K : ℕ) :
    |(∑ s ∈ S.powerset, co K s.card) - (if S = ∅ then 1 else 0)| ≤
      ∑ s ∈ S.powerset, endCo K s.card := by
  have eq (r : ℕ) : S.powerset.filter (fun s => s.card = r) = powersetCard r S := by
    ext s; simp
  have h : (∑ s ∈ S.powerset, co K s.card) =
      ∑ r ∈ range K, (-1:ℝ)^r * S.card.choose r := by
    simp only [co, ← sum_filter]
    rw [← sum_fiberwise_of_maps_to (g := fun s : Finset ℕ => s.card) (s := S.powerset.filter (fun s => s.card < K))
      (t := range K) (fun _ h => mem_range.mpr (mem_filter.mp h).2)]
    refine sum_congr rfl fun r hr => ?_
    rw [filter_filter, show S.powerset.filter (fun s => s.card < K ∧ s.card = r) =
      powersetCard r S by
        ext s
        simp only [mem_filter, mem_powerset, mem_powersetCard]
        have := mem_range.mp hr
        grind]
    rw [sum_congr rfl (g := fun _ => (-1:ℝ)^r) (fun s hs =>
      congrArg (fun n : ℕ => (-1:ℝ)^n) (mem_powersetCard.mp hs).2),
      sum_const, nsmul_eq_mul, card_powersetCard, mul_comm]
  rw [h]
  simp only [endCo, ← sum_filter, eq, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
  simpa only [card_eq_zero] using altErr S.card K

private lemma quad (P I : Finset ℕ) (bad : ℕ → ℕ → Prop) [∀ i p, Decidable (bad i p)]
    (w : ℕ → ℝ) (f : ℕ → ℝ) :
    (∑ s ∈ P.powerset, f s.card * ∑ i ∈ I.filter (fun i => ∀ p ∈ s, bad i p), w i) =
      ∑ i ∈ I, (∑ s ∈ (P.filter (bad i)).powerset, f s.card) * w i := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_mul]
  have eq : P.powerset.filter (fun s => ∀ p ∈ s, bad i p) = (P.filter (bad i)).powerset := by
    ext s; simp only [mem_filter, mem_powerset, subset_iff]; grind
  rw [eq]

private lemma truncSum (P I : Finset ℕ) (K : ℕ)
    (bad : ℕ → ℕ → Prop) [∀ i p, Decidable (bad i p)] (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |(∑ s ∈ P.powerset, co K s.card * ∑ i ∈ I.filter (fun i => ∀ p ∈ s, bad i p), w i) -
      (∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬bad i p), w i)| ≤
      ∑ s ∈ P.powerset, endCo K s.card * ∑ i ∈ I.filter (fun i => ∀ p ∈ s, bad i p), w i := by
  rw [quad, quad, sum_filter, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h := mul_le_mul_of_nonneg_right (atPoint (P.filter (bad i)) K) (hw i)
  have eq : (P.filter (bad i) = ∅) ↔ (∀ p ∈ P, ¬bad i p) := by simp
  rw [← abs_of_nonneg (hw i), ← abs_mul, abs_of_nonneg (hw i), sub_mul, ite_mul, one_mul, zero_mul] at h
  simpa only [eq] using h


private lemma truncModel (P : Finset ℕ) (K : ℕ) (μ : ℕ → ℝ) (hm : ∀ p ∈ P, 0 ≤ μ p) :
    |(∑ s ∈ P.powerset, co K s.card * ∏ p ∈ s, μ p) - ∏ p ∈ P, (1-μ p)| +
      (∑ s ∈ P.powerset, endCo K s.card * ∏ p ∈ s, μ p) ≤
      2 * (∏ p ∈ P, (1+2*μ p)) / 2^K := by
  simp only [sub_eq_add_neg, prod_one_add, prod_neg, prod_mul_distrib, prod_const,
    ← sum_neg_distrib, ← sum_add_distrib, mul_sum, sum_div]
  refine (add_le_add_left (abs_sum_le_sum_abs _ _) _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  have hu : 0 ≤ ∏ p ∈ s, μ p := prod_nonneg fun p hp => hm _ (mem_powerset.mp hs hp)
  by_cases h : s.card < K
  · simp [co,endCo,h,ne_of_lt h]
    positivity
  have h1 : (∏ p ∈ s, μ p) ≤ 2^s.card * (∏ p ∈ s, μ p) / 2^K := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_gt h)) hu
  have h2 : endCo K s.card ≤ 1 := by unfold endCo; split <;> norm_num
  simp only [co, ite_eq_right h, zero_mul, zero_add, abs_neg, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hu]
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right h2 hu]

private lemma truncApprox (y K : ℕ) (hy : 2 ≤ y) (A B : Finset ℕ → ℝ)
    (E : ℝ) (he : 0 ≤ E) (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (hz : ∀ i, K < i → f i = 0)
    (hd : ∀ s ⊆ oddP y, s.card ≤ K → |A s - B s| ≤ E * ∏ p ∈ s, (p:ℝ)) :
    |(∑ s ∈ (oddP y).powerset, f s.card * A s) -
      (∑ s ∈ (oddP y).powerset, f s.card * B s)| ≤ E * (y:ℝ)^(2*K) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bill y K hy) he)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq : ∑ s ∈ (oddP y).powerset, |f s.card * A s - f s.card * B s| =
      ∑ s ∈ (oddP y).powerset.filter (fun s => s.card ≤ K), |f s.card * A s - f s.card * B s| :=
    (sum_subset (filter_subset _ _) (by
      intro s hs h
      have hn : K < s.card := lt_of_not_ge fun hle => h (mem_filter.mpr ⟨hs,hle⟩)
      simp [hz _ hn])).symm
  rw [eq, mul_sum]
  apply le_trans (b := ∑ s ∈ (oddP y).powerset.filter (fun s => s.card ≤ K), E * ∏ p ∈ s, (p:ℝ))
  · refine sum_le_sum ?_
    intro s hs
    obtain ⟨hs, hc⟩ := mem_filter.mp hs
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hd s (mem_powerset.mp hs) hc)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro s hs
    obtain ⟨hs, hc⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hs).trans (erase_subset _ _)), hc⟩

theorem truncated (y K : ℕ) (hy : 2 ≤ y) (I : Finset ℕ)
    (bad : ℕ → ℕ → Prop) [∀ i p, Decidable (bad i p)] (w μ : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ p ∈ oddP y, 0 ≤ μ p)
    (m E : ℝ) (hl : 0 ≤ m) (he : 0 ≤ E)
    (hd : ∀ s ⊆ oddP y, s.card ≤ K →
       |(∑ i ∈ I.filter (fun i => ∀ p ∈ s, bad i p), w i) - m * ∏ p ∈ s, μ p| ≤
         E * ∏ p ∈ s, (p:ℝ)) :
    |(∑ i ∈ I.filter (fun i => ∀ p ∈ oddP y, ¬bad i p), w i) -
        m * ∏ p ∈ oddP y, (1-μ p)| ≤
      2 * m * (∏ p ∈ oddP y, (1+2*μ p)) / 2^K + 2 * E * (y:ℝ)^(2*K) := by
  let A (s : Finset ℕ) := ∑ i ∈ I.filter (fun i => ∀ p ∈ s, bad i p), w i
  let B (s : Finset ℕ) := m * ∏ p ∈ s, μ p
  have stepA (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (hz : ∀ i, K < i → f i = 0) :
      |(∑ s ∈ (oddP y).powerset, f s.card * A s) -
        m * (∑ s ∈ (oddP y).powerset, f s.card * ∏ p ∈ s, μ p)| ≤ E * (y:ℝ)^(2*K) := by
    rw [mul_sum]
    simp_rw [mul_left_comm m (f _)]
    exact truncApprox y K hy A B E he f hf hz hd
  have hc := stepA (co K) (by intro i; unfold co; split <;> simp [abs_pow])
    (fun i h => by simp [co, not_lt.mpr h.le])
  have hend := stepA (endCo K) (by intro i; unfold endCo; split <;> simp)
    (fun i h => by simp [endCo, ne_of_gt h])
  have ht := mul_le_mul_of_nonneg_left (truncModel _ K μ hm) hl
  rw [mul_add, ← abs_of_nonneg hl, ← abs_mul, abs_of_nonneg hl, mul_sub, ← mul_div_assoc,
    ← mul_assoc, mul_comm m 2] at ht
  have hp := truncSum (oddP y) I K bad w hw
  dsimp only [A] at hc hend
  obtain ⟨hp1,hp2⟩ := abs_le.mp hp
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  have he2 := (abs_le.mp hend).2
  have hs := le_sub_iff_add_le.mpr ht
  obtain ⟨hs1,hs2⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith only [hp2,hc1,he2,hs1],
    by linarith only [hp1,hc2,he2,hs2]⟩

end CellP
