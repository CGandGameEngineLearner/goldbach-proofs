import Conjectures.TriangleLogSaving.Db08.Defs

open Finset
namespace DBEnd
open scoped Classical

private theorem mertRow (w n : ℕ) (hn : n ∈ range w) :
    (∑ p ∈ small w, if p ∣ n+1 then Real.log p else 0) ≤ Real.log w := by
  have h : (small w).filter (fun p => p ∣ n+1) = (n+1).primeFactors := by
    ext p
    simp only [small, mem_filter, mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hp⟩, hd⟩
      exact ⟨hp, hd, by omega⟩
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨⟨hp.two_le, (Nat.le_of_dvd (by omega) hd).trans (mem_range.mp hn)⟩, hp⟩, hd⟩
  rw [← sum_filter, h]
  have hpos : ∀ p ∈ (n+1).primeFactors, (0:ℝ) < p := by
    intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  rw [← Real.log_prod (f := fun p : ℕ => (p:ℝ)) (fun p hp => (hpos p hp).ne')]
  apply Real.log_le_log (prod_pos hpos)
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd (Nat.succ_pos n) (Nat.prod_primeFactors_dvd (n+1))).trans
    (mem_range.mp hn)

private theorem mertLog (w : ℕ) (hw : 2 ≤ w) :
    (∑ p ∈ small w, Real.log p / (p:ℝ)) ≤ 2*Real.log w := by
  have hw' : (0:ℝ) < w := by positivity
  apply le_of_mul_le_mul_left _ hw'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ small w, 2 * ∑ n ∈ range w, if p ∣ n+1 then Real.log p else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp2, hpw⟩ := mem_Icc.mp (mem_filter.mp hp).1
      have hpp : (0:ℝ) < p := by positivity
      have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
      have hd : 1 ≤ w / p := Nat.div_pos hpw (by omega)
      have hl : w ≤ 2 * (w / p) * p := by
        have hh := Nat.mod_add_div w p
        have hr := Nat.mod_lt w (show 0 < p by omega)
        nlinarith [Nat.mul_le_mul_left p hd]
      have hc : (w:ℝ) ≤ 2 * ((w / p : ℕ):ℝ) * p := by exact_mod_cast hl
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples, ← mul_div_assoc,
        div_le_iff₀ hpp]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hlog
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      have hi := sum_le_sum (s := range w) (mertRow w)
      rw [sum_const, card_range, nsmul_eq_mul] at hi
      linarith

private def survivorsM (w : ℕ) (s : Finset ℕ) :=
  (Icc 1 w).filter fun n => ∀ p ∈ s, ¬ p ∣ n

private theorem mertStep (w p : ℕ) (hp : 2 ≤ p) (s : Finset ℕ) :
    (1 - 1 / (p:ℝ)) * (∑ n ∈ survivorsM w s, (n:ℝ)⁻¹) ≤
      ∑ n ∈ survivorsM w (insert p s), (n:ℝ)⁻¹ := by
  let t := (survivorsM w s).filter fun n => p ∣ n
  have hid (n : ℕ) (hn : n ∈ t) : n / p * p = n :=
    Nat.div_mul_cancel (mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n : ℕ => n / p) (↑t) := by
    intro a ha b hb hab
    exact (hid a ha).symm.trans ((congrArg (· * p) hab).trans (hid b hb))
  have hsub : t.image (fun n => n / p) ⊆ survivorsM w s := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hi, hs⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨h1, hw⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans hw⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd h1 (mem_filter.mp hn).2) (by omega)
    · intro q hq hd
      apply hs q hq
      rw [← hid n hn]
      exact dvd_mul_of_dvd_left hd p
  have hremove : (∑ n ∈ t, (n:ℝ)⁻¹) ≤
      1 / (p:ℝ) * ∑ n ∈ survivorsM w s, (n:ℝ)⁻¹ := by
    calc
      _ = 1 / (p:ℝ) * ∑ n ∈ t.image (fun n => n / p), (n:ℝ)⁻¹ := by
        rw [sum_image hinj, mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have h : ((n/p:ℕ):ℝ) * p = n := by exact_mod_cast hid n hn
        rw [one_div, ← mul_inv_rev, h]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (by positivity)
  have he : (survivorsM w s).filter (fun n => ¬ p ∣ n) = survivorsM w (insert p s) := by
    ext n
    simp only [survivorsM, mem_filter, forall_mem_insert]
    tauto
  have hsum := sum_filter_add_sum_filter_not (survivorsM w s) (fun n => p ∣ n)
    (fun n => (n:ℝ)⁻¹)
  rw [he] at hsum
  dsimp [t] at hremove
  linarith

private theorem mertSieve (w : ℕ) (s : Finset ℕ) (hs : s ⊆ small w) :
    (∏ p ∈ s, (1 - 1 / (p:ℝ))) * Real.log w ≤
      ∑ n ∈ survivorsM w s, (n:ℝ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty =>
    have hh := log_le_harmonic_floor (w:ℝ) (by positivity)
    simpa [survivorsM, harmonic_eq_sum_Icc] using hh
  | @insert p s hp ih =>
    have h2 := (mem_Icc.mp (mem_filter.mp (hs (mem_insert_self p s))).1).1
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    rw [prod_insert hp, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih ((subset_insert p s).trans hs))
      (sub_nonneg.mpr (div_le_self zero_le_one h1))).trans (mertStep w p h2 s)

theorem mert (w : ℕ) (hw : 2 ≤ w) :
    (∑ p ∈ small w, Real.log p / (p:ℝ)) ≤ 2*Real.log w ∧
    (∏ p ∈ small w, (1 - 1 / (p:ℝ))) * Real.log w ≤ 1 := by
  refine ⟨mertLog w hw, (mertSieve w (small w) (by rfl)).trans ?_⟩
  have hsub : survivorsM w (small w) ⊆ {1} := by
    intro n hn
    obtain ⟨hi, hs⟩ := mem_filter.mp hn
    obtain ⟨h1, hnw⟩ := mem_Icc.mp hi
    rw [mem_singleton]
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hd := Nat.minFac_dvd n
    exact hs n.minFac (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd h1 hd).trans hnw⟩, hp⟩) hd
  exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans (by simp)

end DBEnd
