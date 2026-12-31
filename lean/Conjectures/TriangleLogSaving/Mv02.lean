import Mathlib
import Conjectures.Goldbach.Davenport1937UniformMobiusExponentialSum

namespace EBMax
open Finset

private theorem restrict_square {S T : Finset ℕ} (h : T ⊆ S) (f : ℕ → ℝ) :
    (∑ n ∈ T, (f n)^2) ≤ ∑ n ∈ S, (f n)^2 :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

/-- Bound a varying initial segment by splitting at the midpoint and charging the
full left half at most once. The square inequality below keeps the loss
in the square root of the estimate linear in the number of levels. -/
private theorem prefix_bound (S : Finset ℕ) (F : ℕ → ℕ → ℝ) (W : ℕ → ℝ)
    (d : ℕ) (h : ∀ a b : ℕ, a ≤ b → b ≤ 2^d →
      (∑ n ∈ S, (F n b - F n a)^2) ≤ W b - W a)
    (u : ℕ → ℕ) (hu : ∀ n ∈ S, u n ≤ 2^d) :
    (∑ n ∈ S, (F n (u n) - F n 0)^2) ≤ ((d:ℝ)+1)^2 * (W (2^d) - W 0) := by
  induction d generalizing S F W u with
  | zero =>
    simp only [pow_zero] at h hu
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul]
    refine le_trans (sum_le_sum ?_) (h 0 1 (by omega) le_rfl)
    intro n hn
    have : u n = 0 ∨ u n = 1 := by have := hu n hn; omega
    rcases this with h0 | h1
    · rw [h0, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
    · rw [h1]
  | succ d ih =>
    let M := 2^d
    have hM : 2^(d+1) = M + M := by rw [pow_succ]; exact Nat.mul_two _
    let L := S.filter fun n => u n ≤ M
    let R := S.filter fun n => ¬ u n ≤ M
    have hL : L ⊆ S := filter_subset _ _
    have hR : R ⊆ S := filter_subset _ _
    have hleft := ih L F W (fun a b hab hb =>
      (restrict_square hL (fun n => F n b - F n a)).trans
        (h a b hab (by rw [hM]; change b ≤ M at hb; omega))) u
      (fun n hn => (mem_filter.mp hn).2)
    have hright := ih R (fun n j => F n (M+j)) (fun j => W (M+j))
      (fun a b hab hb =>
        (restrict_square hR (fun n => F n (M+b) - F n (M+a))).trans
          (h (M+a) (M+b) (by omega) (by rw [hM]; change b ≤ M at hb; omega)))
      (fun n => u n - M) (by
        intro n hn
        have hle := hu n (hR hn)
        rw [hM] at hle
        change u n - M ≤ M
        omega)
    simp only [Nat.add_zero] at hright
    have hmle : M ≤ 2^(d+1) := by rw [hM]; exact Nat.le_add_right M M
    have hW : W M ≤ W (2^(d+1)) := sub_nonneg.mp (le_trans
      (sum_nonneg fun n _ => sq_nonneg _) (h M _ hmle le_rfl))
    have hfull := (restrict_square hR (fun n => F n M - F n 0)).trans
      ((h 0 M (Nat.zero_le _) hmle).trans (sub_le_sub hW (le_refl (W 0))))
    let A : ℝ := d + 1
    have ha : 0 < A := by unfold A; positivity
    have hsq :
        A * (∑ n ∈ S, (F n (u n) - F n 0)^2) ≤
          (A+1) * ((∑ n ∈ L, (F n (u n) - F n 0)^2) +
            ((∑ n ∈ R, (F n (M+(u n-M)) - F n M)^2) +
              A * ∑ n ∈ R, (F n M - F n 0)^2)) := by
      have hsplit := sum_filter_add_sum_filter_not S (fun n => u n ≤ M)
        (fun n => (F n (u n) - F n 0)^2)
      rw [← hsplit, mul_add, mul_add]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
      · rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
        apply sum_le_sum
        intro n hn
        have hn' : ¬ u n ≤ M := (mem_filter.mp hn).2
        rw [Nat.add_sub_of_le (by omega : M ≤ u n)]
        linarith only [sq_nonneg ((F n (u n) - F n M) - A*(F n M - F n 0))]
    apply le_of_mul_le_mul_left _ ha
    refine hsq.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add hleft (add_le_add hright (mul_le_mul_of_nonneg_left hfull ha.le)))
        (show 0 ≤ A+1 by positivity)) ?_
    rw [hM, Nat.cast_succ]
    change (A + 1) * (A^2 * (W M - W 0) +
      (A^2 * (W (M+M) - W M) + A * (W (M+M) - W 0))) ≤
        A * ((A + 1)^2 * (W (M+M) - W 0))
    exact le_of_eq (by ring)

theorem truncate (S : Finset ℕ) (F : ℕ → ℕ → ℝ) (W : ℕ → ℝ) (d : ℕ)
    (h : ∀ a b : ℕ, a ≤ b → b ≤ 2^d →
      (∑ n ∈ S, (F n b - F n a)^2) ≤ W b - W a) (u v : ℕ → ℕ)
    (hu : ∀ n ∈ S, u n ≤ 2^d) (hv : ∀ n ∈ S, v n ≤ 2^d) :
    (∑ n ∈ S, (F n (v n) - F n (u n))^2) ≤
      4 * ((d:ℝ)+1)^2 * (W (2^d) - W 0) := by
  have h1 := prefix_bound S F W d h u hu
  have h2 := prefix_bound S F W d h v hv
  calc
    _ ≤ ∑ n ∈ S, ((F n (u n) - F n 0)^2 + (F n (v n) - F n 0)^2) * 2 := by
      refine sum_le_sum fun n _ => ?_
      linarith only [sq_nonneg (F n (u n) + F n (v n) - 2*F n 0)]
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib]
      linarith only [h1,h2]

end EBMax

namespace EBMax
open Finset
open scoped ComplexConjugate

/- Finite Fourier orthogonality, with a period longer than the full support. -/
private lemma ebOrth {N : ℕ} (hN : N ≠ 0) (z : ℂ) (hz : IsPrimitiveRoot z N)
    {a b : ℕ} (ha : a < N) (hb : b < N) :
    (∑ j ∈ range N, (z ^ a * conj (z ^ b)) ^ j) =
      if a = b then (N : ℂ) else 0 := by
  have hz1 : z ^ b * conj (z ^ b) = 1 := by
    rw [Complex.mul_conj', norm_pow, hz.norm'_eq_one hN]
    simp
  by_cases hab : a = b
  · rw [ite_eq_left hab, hab, hz1]
    simp
  rw [ite_eq_right hab]
  have hd : z ^ a * conj (z ^ b) - 1 ≠ 0 := by
    intro h
    have hh := sub_eq_zero.mp h
    apply hab
    apply hz.pow_inj ha hb
    calc
      z ^ a = z ^ a * (z ^ b * conj (z ^ b)) := by rw [hz1, mul_one]
      _ = (z ^ a * conj (z ^ b)) * z ^ b := by ring
      _ = z ^ b := by rw [hh, one_mul]
  apply (mul_eq_zero.mp _).resolve_right hd
  rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm a N, Nat.mul_comm b N, pow_mul, pow_mul, hz.pow_eq_one]
  simp

private lemma ebParseval {N : ℕ} (hN : N ≠ 0) (z : ℂ) (hz : IsPrimitiveRoot z N)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a < N) (c : ℕ → ℝ) :
    (∑ j ∈ range N, ‖∑ a ∈ S, (c a : ℂ) * (z ^ a) ^ j‖ ^ 2) =
      (N : ℝ) * ∑ a ∈ S, c a ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal, map_pow]
  calc
    _ = ∑ j ∈ range N, ∑ a ∈ S, ∑ b ∈ S,
          (c a : ℂ) * (c b : ℂ) * (z ^ a * conj (z ^ b)) ^ j := by
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [mul_pow, map_pow]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      simp_rw [← mul_sum]
      calc
        _ = ∑ b ∈ S, if a = b then (N : ℂ) * (c a : ℂ) ^ 2 else 0 := by
          apply sum_congr rfl
          intro b hb
          rw [ebOrth hN z hz (hS a ha) (hS b hb)]
          by_cases h : a = b
          · rw [ite_eq_left h, ite_eq_left h, h]
            ring
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        _ = _ := by simp [ha]

private lemma ebCoeff (m k n : ℕ) (Y : Finset ℕ) (b : ℝ) :
    (if m * k ≤ n ∧ n - m * k ∈ Y then b else 0) =
    ∑ y ∈ Y, if m * k + y = n then b else 0 := by
  by_cases h : m * k ≤ n
  · have hiff (y : ℕ) : m * k + y = n ↔ n - m * k = y := by omega
    simp [h, hiff]
  · have hn (y : ℕ) : m * k + y ≠ n := by omega
    simp [h, hn]

private lemma ebProduct {N : ℕ} (m : ℕ) (K Y : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ k ∈ K, ∀ y ∈ Y, m * k + y < N) (z : ℂ) (j : ℕ) :
    (∑ n ∈ range N, (↑(∑ k ∈ K, if m * k ≤ n ∧ n - m * k ∈ Y then f k else 0) : ℂ) *
      (z ^ n) ^ j) =
    (∑ k ∈ K, (f k : ℂ) * (z ^ (m * k)) ^ j) * (∑ y ∈ Y, (z ^ y) ^ j) := by
  simp_rw [ebCoeff, Complex.ofReal_sum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro y hy
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [sum_ite_eq_of_mem _ _ _ (mem_range.mpr (h k hk y hy)), pow_add, mul_pow]
  ring

theorem conv (X m : ℕ) (K Y : Finset ℕ) (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ α : ℝ, ‖∑ k ∈ K, (f k : ℂ) * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * ((α * (k : ℝ) : ℝ) : ℂ))‖ ≤ B) :
    (∑ n ∈ Finset.Ioc X (2*X),
      (∑ k ∈ K, if m*k ≤ n ∧ n-m*k ∈ Y then f k else 0)^2) ≤ B^2 * (Y.card : ℝ) := by
  let N := 2 * X + K.sup (fun k => m * k) + Y.sup id + 1
  have hN : 0 < N := by unfold N; omega
  have hy (y : ℕ) (hy : y ∈ Y) : y < N := by
    have : y ≤ Y.sup id := le_sup (f := id) hy
    unfold N
    omega
  have hsum (k : ℕ) (hk : k ∈ K) (y : ℕ) (hy : y ∈ Y) : m * k + y < N := by
    have : y ≤ Y.sup id := le_sup (f := id) hy
    have : m * k ≤ K.sup (fun k => m * k) := le_sup (f := fun k => m * k) hk
    unfold N
    omega
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / N)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN.ne'
  let c := fun n : ℕ => ∑ k ∈ K, if m*k ≤ n ∧ n-m*k ∈ Y then f k else 0
  have hfreq (j : ℕ) : ‖∑ k ∈ K, (f k : ℂ) * (z ^ (m * k)) ^ j‖ ≤ B := by
    refine le_trans (le_of_eq ?_) (hf ((j : ℝ) * m / N))
    congr 1
    apply sum_congr rfl
    intro k _
    unfold z
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hY : (∑ j ∈ range N, ‖∑ y ∈ Y, (z ^ y) ^ j‖ ^ 2) = (N : ℝ) * Y.card := by
    simpa using ebParseval hN.ne' z hz Y hy (fun _ => 1)
  have hsub : Ioc X (2 * X) ⊆ range N := by
    intro n hn
    have := (mem_Ioc.mp hn).2
    rw [mem_range]
    unfold N
    omega
  change (∑ n ∈ Ioc X (2 * X), c n ^ 2) ≤ _
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg (c n)))
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) by exact_mod_cast hN)
  rw [← ebParseval hN.ne' z hz (range N) (fun _ h => mem_range.mp h) c]
  calc
    _ ≤ ∑ j ∈ range N, B ^ 2 * ‖∑ y ∈ Y, (z ^ y) ^ j‖ ^ 2 := by
      apply sum_le_sum
      intro j _
      unfold c
      rw [ebProduct m K Y f hsum, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hfreq j) 2)
        (sq_nonneg _)
    _ = _ := by rw [← mul_sum, hY]; ring

end EBMax

namespace EBMax

open Finset

def Dav : Prop := (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C_dav : ℝ, 0 < C_dav ∧
    ∀ (x α : ℝ),
      3 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (n : ℝ) : ℝ) : ℂ))‖ ≤
        C_dav * x / ((Real.log x) ^ A))

noncomputable def mob (m k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) / Real.log ((m*k : ℕ) : ℝ)

private lemma eb_inv_log (n : ℕ) :
    0 ≤ 1 / Real.log (n : ℝ) ∧ 1 / Real.log (n : ℝ) ≤ 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · have h : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
      (by linarith [Real.log_two_gt_d9] : (1 : ℝ)/2 ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have h0 : 0 < Real.log (n : ℝ) := by linarith
    exact ⟨by positivity, (div_le_iff₀ h0).mpr (by linarith)⟩

private lemma eb_mu (k : ℕ) : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))

theorem mob_le (m k : ℕ) : |mob m k| ≤ 2 := by
  rw [mob, div_eq_mul_one_div, abs_mul, abs_of_nonneg (eb_inv_log _).1]
  exact (mul_le_mul (eb_mu k) (eb_inv_log _).2 (eb_inv_log _).1 zero_le_one).trans_eq
    (one_mul _)

noncomputable section

private def ebPhase (α : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (k : ℝ) : ℝ) : ℂ))

private lemma eb_phase_norm (α : ℝ) (k : ℕ) : ‖ebPhase α k‖ = 1 := by
  simp [ebPhase, Complex.norm_exp]

private def ebOsc (α : ℝ) (k : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius k : ℤ) : ℂ) * ebPhase α k

private lemma eb_triv (α : ℝ) (t : ℕ) :
    ‖∑ k ∈ Ioc 0 t, ebOsc α k‖ ≤ (t : ℝ) := by
  calc
    _ ≤ ∑ _k ∈ Ioc 0 t, (1 : ℝ) := by
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [ebOsc, norm_mul, eb_phase_norm, mul_one, ← Complex.ofReal_intCast,
        Complex.norm_real, Real.norm_eq_abs]
      exact eb_mu k
    _ = _ := by simp

private lemma eb_log_scale {X b : ℕ} (hX : 1025 ≤ X) (hb : X ≤ b^12) :
    1 ≤ (b : ℝ) ∧ 0 < Real.log X ∧ Real.log X ≤ 12 * Real.log b := by
  have hb0 : 1 ≤ b := by
    by_contra! h
    have : b = 0 := by omega
    simp [this] at hb
    omega
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  refine ⟨by exact_mod_cast hb0, Real.log_pos hX1, ?_⟩
  have h := Real.log_le_log (zero_lt_one.trans hX1)
    (show (X : ℝ) ≤ (b : ℝ)^12 by exact_mod_cast hb)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

/-- The trivial estimate takes care of all prefixes up to twice the square root. -/
private lemma eb_short {X b : ℕ} (hX : 1025 ≤ X) (hb : X ≤ b^12) (a : ℕ) :
    2 * Real.sqrt b ≤
      (2 * 24^a * (a.factorial : ℝ)) * (b : ℝ) / (Real.log X)^a := by
  obtain ⟨hb1,hL,hLb⟩ := eb_log_scale hX hb
  have hf : 0 < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  have hg := Real.pow_div_factorial_le_exp (Real.log b / 2)
    (div_nonneg (Real.log_nonneg hb1) (by norm_num)) a
  rw [Real.exp_half, Real.exp_log (zero_lt_one.trans_le hb1), div_le_iff₀ hf] at hg
  have hLg : Real.log X ≤ 24 * (Real.log b / 2) := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * Real.sqrt b * (24 * (Real.log b / 2)) ^ a :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLg _) (by positivity)
    _ ≤ 2 * Real.sqrt b * (24^a * (Real.sqrt b * (a.factorial : ℝ))) := by
      rw [mul_pow]
      gcongr
    _ = _ := by
      have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) b)
      linear_combination (2 * 24^a * (a.factorial : ℝ)) * hsq

private lemma eb_prefix (dav : Dav) (a : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X b : ℕ, 1025 ≤ X → X ≤ b^12 →
      2 ≤ K * (b : ℝ) / (Real.log X)^a ∧
      ∀ t ≤ b, ∀ α : ℝ,
        ‖∑ k ∈ Ioc 0 t, ebOsc α k‖ ≤ K * (b : ℝ) / (Real.log X)^a := by
  obtain ⟨D,hD,hd⟩ := dav ((a+1 : ℕ) : ℝ) (by positivity)
  let K := 2 * 24^a * (a.factorial : ℝ) + 2 * 24^a * D
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro X b hX hb
  obtain ⟨hb1,hL,hLb⟩ := eb_log_scale hX hb
  have hs : 2 * Real.sqrt b ≤ K * (b : ℝ) / (Real.log X)^a := by
    refine (eb_short hX hb a).trans ?_
    unfold K
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨(by linarith [Real.one_le_sqrt.mpr hb1]), ?_⟩
  intro t ht α
  by_cases hsmall : (t : ℝ) ≤ 2 * Real.sqrt b
  · exact (eb_triv α t).trans (hsmall.trans hs)
  have ht2 : 2 < (t : ℝ) := by linarith [Real.one_le_sqrt.mpr hb1]
  have ht3 : 3 ≤ (t : ℝ) := by
    exact_mod_cast (show 3 ≤ t from (by exact_mod_cast ht2 : 2 < t))
  have hsq : (b : ℝ) ≤ (t : ℝ)^2 := by
    have : Real.sqrt b ≤ (t : ℝ) := by linarith [Real.sqrt_nonneg (b : ℝ)]
    exact (Real.sqrt_le_iff.mp this).2
  have hLt : Real.log X ≤ 24 * Real.log t := by
    have h := Real.log_le_log (zero_lt_one.trans_le hb1) hsq
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have htL : 1 / 2 ≤ Real.log (t : ℝ) := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht2.le, Real.log_two_gt_d9]
  have htL0 : 0 < Real.log (t : ℝ) := by linarith
  have h := hd t α ht3
  rw [Nat.floor_natCast, Real.rpow_natCast] at h
  have hI : Ioc 0 t = Icc 1 t := by ext; simp [Nat.succ_le_iff]
  rw [hI]
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ D * (b : ℝ) * (24 * Real.log (t : ℝ))^a := by gcongr
    _ ≤ (2 * 24^a * D) * (b : ℝ) * (Real.log (t : ℝ))^(a+1) := by
      rw [pow_succ, mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left htL
        (show 0 ≤ 2 * D * (b : ℝ) * 24^a * Real.log (t : ℝ)^a by positivity)]
    _ ≤ _ := by
      unfold K
      gcongr
      exact le_add_of_nonneg_left (by positivity)


private lemma eb_interval {B : ℝ} {b : ℕ} (s : ℕ → ℂ)
    (hp : ∀ t ≤ b, ‖∑ k ∈ Ioc 0 t, s k‖ ≤ B) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ b) :
    ‖∑ k ∈ Ioc i j, s k‖ ≤ B + B := by
  have he : (∑ k ∈ Ioc i j, s k) = (∑ k ∈ Ioc 0 j, s k) - ∑ k ∈ Ioc 0 i, s k := by
    rw [← sum_Ioc_consecutive s (Nat.zero_le i) hi]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (hp _ hj) (hp _ (hi.trans hj)))

/-- Discrete summation by parts. The shifted endpoint keeps the first weight
outside the telescoping differences, including for the empty interval. -/
private lemma eb_abel {B : ℝ} {i j : ℕ} (s : ℕ → ℂ) (w : ℕ → ℝ)
    (hij : i ≤ j) (hp : ∀ t, i ≤ t → t ≤ j → ‖∑ k ∈ Ioc i t, s k‖ ≤ B)
    (hw : ∀ k, i < k → 0 ≤ w k ∧ w (k + 1) ≤ w k) :
    ‖∑ k ∈ Ioc i j, s k * (w k : ℂ)‖ ≤ B * w (i + 1) := by
  let P (t : ℕ) := ∑ k ∈ Ioc i t, s k
  let T (t : ℕ) := ∑ k ∈ Ioc i t, s k * (w k : ℂ)
  have step : ∀ t, i ≤ t → t ≤ j →
      ‖T t - P t * (w (t + 1) : ℂ)‖ ≤ B * (w (i + 1) - w (t + 1)) := by
    intro t hit
    induction t, hit using Nat.le_induction with
    | base =>
      intro _
      unfold T P
      rw [Finset.Ioc_self, sum_empty, sum_empty, zero_mul, sub_self, norm_zero, sub_self, mul_zero]
    | succ t hit ih =>
      intro htj
      have hd := sub_nonneg.mpr (hw (t + 1) (by omega)).2
      have he : T (t+1) - P (t+1) * (w (t+2) : ℂ) =
          (T t - P t * (w (t+1) : ℂ)) + P (t+1) * ((w (t+1) - w (t+2) : ℝ) : ℂ) := by
        unfold T P
        rw [sum_Ioc_succ_top hit, sum_Ioc_succ_top hit, Complex.ofReal_sub]
        ring
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
      exact (add_le_add (ih (by omega))
        (mul_le_mul_of_nonneg_right (hp _ (by omega) htj) hd)).trans_eq (by ring)
  change ‖T j‖ ≤ _
  calc
    _ ≤ ‖T j - P j * (w (j+1) : ℂ)‖ + ‖P j * (w (j+1) : ℂ)‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ B * (w (i + 1) - w (j + 1)) + B * w (j+1) := by
      have hh := (hw (j+1) (by omega)).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
      exact add_le_add (step j hij le_rfl)
        (mul_le_mul_of_nonneg_right (hp j hij le_rfl) hh)
    _ = _ := by ring

private lemma eb_weighted {B : ℝ} {b m : ℕ} (hm : 1 ≤ m) (hB : 2 ≤ B) (α : ℝ)
    (hp : ∀ t ≤ b, ‖∑ k ∈ Ioc 0 t, ebOsc α k‖ ≤ B) (t : ℕ) (ht : t ≤ b) :
    ‖∑ k ∈ Ioc 0 t, (mob m k : ℂ) * ebPhase α k‖ ≤ 5 * B := by
  by_cases h1 : 1 ≤ t
  · let w (k : ℕ) := 1 / Real.log ((m * k : ℕ) : ℝ)
    have hw (k : ℕ) (hk : 1 < k) : 0 ≤ w k ∧ w (k + 1) ≤ w k := by
      have hmul : 1 < ((m * k : ℕ) : ℝ) := by
        exact_mod_cast hk.trans_le (Nat.le_mul_of_pos_left k hm)
      exact ⟨(eb_inv_log _).1, one_div_le_one_div_of_le (Real.log_pos hmul)
        (Real.log_le_log (zero_lt_one.trans hmul)
          (Nat.cast_le.mpr (Nat.mul_le_mul_left m (Nat.le_succ k))))⟩
    have hsum := eb_abel (ebOsc α) w h1 (fun _ hi hj =>
      eb_interval (ebOsc α) hp hi (hj.trans ht)) hw
    have he (k : ℕ) : (mob m k : ℂ) * ebPhase α k = ebOsc α k * (w k : ℂ) := by
      unfold mob ebOsc w
      rw [div_eq_mul_one_div, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring
    rw [← sum_Ioc_consecutive (fun k => (mob m k : ℂ) * ebPhase α k)
      (Nat.zero_le 1) h1, show Ioc 0 1 = ({1} : Finset ℕ) from Nat.Ioc_succ_singleton 0,
      sum_singleton]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, eb_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sum_congr rfl (fun k _ => he k)]
    have hw2 : w (1 + 1) ≤ 2 := (eb_inv_log _).2
    exact (add_le_add (mob_le m 1) (hsum.trans (mul_le_mul_of_nonneg_left hw2
      (by linarith)))).trans (by linarith)
  · have h0 : t = 0 := by omega
    subst t
    rw [Finset.Ioc_self, sum_empty, norm_zero]
    linarith

theorem mob_est (dav : Dav) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X m b : ℕ, 1025 ≤ X → 1 ≤ m → X ≤ b^12 →
    ∀ i j : ℕ, i ≤ j → j ≤ b → ∀ α : ℝ,
    ‖∑ k ∈ Finset.Ioc i j, (mob m k : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (k : ℝ) : ℝ) : ℂ))‖ ≤
      C * (b : ℝ) / (Real.log X)^a := by
  obtain ⟨K,hK,h⟩ := eb_prefix dav a
  refine ⟨10*K, by positivity, ?_⟩
  intro X m b hX hm hb i j hi hj α
  obtain ⟨hB,hp⟩ := h X b hX hb
  refine (eb_interval (fun k => (mob m k : ℂ) * ebPhase α k)
    (eb_weighted hm hB α (fun t ht => hp t ht α)) hi hj).trans_eq ?_
  ring

end
end EBMax

namespace EBMax
open Finset
noncomputable section

def bins (X : ℕ) := Finset.Icc 1 (2*X)
def width (X m : ℕ) := 2*X / m
def depth (X : ℕ) := Nat.log 2 (2*X) + 1

def coef (c m : ℕ) := ∑ e ∈ m.divisors.filter (c < ·), ArithmeticFunction.vonMangoldt e
def src (c q : ℕ) : ℝ :=
  ∑ e ∈ q.divisors.filter (c < ·),
    (∑ k ∈ (q/e).divisors.filter (c < ·), (ArithmeticFunction.moebius k : ℝ)) *
      ArithmeticFunction.vonMangoldt e
def up (m n h : ℕ) := min (h/m) ((3*n)/(4*m))
def lo (m n c h : ℕ) := min (up m n h) (max c (n/(2*m)))
def band (m n c h : ℕ) := Ioc (lo m n c h) (up m n h)
def base (n h : ℕ) := (range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n ∧ q ≤ h


theorem in_band {m n k c h : ℕ} (hm : 0 < m) :
    k ∈ band m n c h ↔ c < k ∧ m*k ∈ base n h := by
  have h2 : 0 < 2*m := by omega
  have h4 : 0 < 4*m := by omega
  simp only [band, lo, up, mem_Ioc, min_lt_iff, max_lt_iff, le_min_iff,
    Nat.le_div_iff_mul_le hm, Nat.le_div_iff_mul_le h4, Nat.div_lt_iff_lt_mul h2,
    base, mem_filter, mem_range]
  rw [show k * (4*m) = 4 * (m*k) by ring, show k * (2*m) = 2 * (m*k) by ring,
      Nat.mul_comm k m]
  constructor
  · rintro ⟨(ha | hb), hc, hd⟩
    · rcases ha with ha | ha
      · have := (Nat.div_lt_iff_lt_mul hm).mp ha
        rw [Nat.mul_comm k m] at this
        omega
      · have := (Nat.div_lt_iff_lt_mul h4).mp ha
        rw [show k * (4*m) = 4 * (m*k) by ring] at this
        omega
    · omega
  · omega

private lemma mvSwap {q e k c : ℕ}
    (he : e ∈ q.divisors.filter (c < ·))
    (hk : k ∈ (q/e).divisors.filter (c < ·)) :
    k ∈ q.divisors.filter (c < ·) ∧ e ∈ (q/k).divisors.filter (c < ·) := by
  simp only [mem_filter, Nat.mem_divisors] at he hk ⊢
  have hdiv : e * k ∣ q := (Nat.dvd_div_iff_mul_dvd he.1.1).mp hk.1.1
  have hkun : k ∣ q := dvd_trans (dvd_mul_left _ _) hdiv
  have hpos : 0 < q / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he.1.2) hkun)
    (by omega)
  refine ⟨⟨⟨hkun, he.1.2⟩, hk.2⟩, ⟨⟨?_, hpos.ne'⟩, he.2⟩⟩
  rw [Nat.dvd_div_iff_mul_dvd hkun, Nat.mul_comm]
  exact hdiv

theorem src_eq (c q : ℕ) :
    src c q = ∑ k ∈ q.divisors.filter (c < ·),
      (ArithmeticFunction.moebius k : ℝ) * coef c (q/k) := by
  unfold src coef
  simp only [sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun y => ⟨y.2, y.1⟩)
  · intro x hx
    exact mem_sigma.mpr (mvSwap (mem_sigma.mp hx).1 (mem_sigma.mp hx).2)
  · intro y hy
    exact mem_sigma.mpr (mvSwap (mem_sigma.mp hy).1 (mem_sigma.mp hy).2)
  · intros; rfl
  · intros; rfl
  · intros; rfl

theorem reindex {X n c h : ℕ} (hn : n ≤ 2*X) (f : ℕ → ℝ) :
    (∑ q ∈ base n h, f q * src c q / Real.log q) =
    ∑ m ∈ bins X, coef c m * ∑ k ∈ band m n c h, f (m*k) * mob m k := by
  simp_rw [src_eq]
  simp only [mul_sum, sum_div]
  rw [sum_sigma', sum_sigma']
  apply sum_nbij' (fun x => ⟨x.1/x.2, x.2⟩) (fun y => ⟨y.1*y.2, y.2⟩)
  · rintro ⟨q, k⟩ hx
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
    rcases hx with ⟨hq, ⟨hdiv, hq0⟩, hck⟩
    have hpos : 0 < q / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdiv)
      (by omega)
    have hlt : q < n := mem_range.mp (mem_filter.mp hq).1
    have hle := Nat.div_le_self q k
    simp only [mem_sigma, bins, mem_Icc, in_band hpos, Nat.div_mul_cancel hdiv]
    exact ⟨⟨hpos, by omega⟩, hck, hq⟩
  · rintro ⟨m, k⟩ hy
    simp only [mem_sigma, bins, mem_Icc] at hy
    have hpos : 0 < m := hy.1.1
    obtain ⟨hck, hb⟩ := (in_band hpos).mp hy.2
    have hk : 0 < k := by omega
    exact mem_sigma.mpr ⟨hb, mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_mul_left _ _, (Nat.mul_pos hpos hk).ne'⟩, hck⟩⟩
  · rintro ⟨q, k⟩ hx
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
    simp only [Nat.div_mul_cancel hx.2.1.1]
  · rintro ⟨m, k⟩ hy
    simp only [mem_sigma, bins, mem_Icc] at hy
    have hck := ((in_band hy.1.1).mp hy.2).1
    have hk : 0 < k := by omega
    simp only [Nat.mul_div_cancel m hk]
  · rintro ⟨q, k⟩ hx
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
    simp only [mob, Nat.div_mul_cancel hx.2.1.1]
    ring

end
end EBMax

namespace EBMax
open Finset Filter


private theorem weighted_cs {S M : Finset ℕ} (f : ℕ → ℝ) (D T : ℕ → ℕ → ℝ) {L B : ℝ}
    (hf : ∀ m ∈ M, 0 < f m)
    (hd : ∀ n ∈ S, ∀ m ∈ M, |D n m| ≤ L)
    (ht : ∀ m ∈ M, (∑ n ∈ S, (T n m)^2) ≤ B * f m ^ 2) :
    (∑ n ∈ S, (∑ m ∈ M, D n m * T n m)^2) ≤ (∑ m ∈ M, f m)^2 * L^2 * B := by
  have hp : (∑ n ∈ S, ∑ m ∈ M, L^2 * ((T n m)^2 / f m)) ≤ ∑ m ∈ M, L^2 * (B * f m) := by
    rw [sum_comm]
    refine sum_le_sum fun m hm => ?_
    rw [← mul_sum, ← sum_div]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg L)
    rw [div_le_iff₀ (hf m hm), mul_assoc, ← sq]
    exact ht m hm
  calc
    _ ≤ ∑ n ∈ S, (∑ m ∈ M, f m) * (∑ m ∈ M, L^2 * ((T n m)^2 / f m)) := by
      refine sum_le_sum fun n hn => ?_
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul M (fun m hm => (hf m hm).le)
        (fun m hm => mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hf m hm).le))
        (fun m hm => ?_)
      rw [mul_pow, ← sq_abs (D n m)]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd n hn m hm) 2)
        (sq_nonneg _)).trans_eq ?_
      have := hf m hm
      field_simp
    _ ≤ (∑ m ∈ M, f m) * ∑ m ∈ M, L^2 * (B * f m) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hp (sum_nonneg fun m hm => (hf m hm).le)
    _ = _ := by rw [← mul_sum, ← mul_sum]; ring

private theorem sum_width (X : ℕ) :
    (∑ m ∈ bins X, (width X m : ℝ)) ≤ ((2*X:ℕ):ℝ) * (1 + Real.log ((2*X:ℕ):ℝ)) := by
  have hh := harmonic_le_one_add_log (2*X)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from (mem_Icc.mp hm).1)
  rw [← div_eq_mul_inv, le_div_iff₀ hm']
  exact_mod_cast Nat.div_mul_le_self (2*X) m

private theorem depth_le {X : ℕ} (hl : 1 < Real.log X)
    (hl' : Real.log ((2*X:ℕ):ℝ) ≤ 2 * Real.log X) :
    (depth X:ℝ) + 1 ≤ 6 * Real.log X := by
  have h := Real.natLog_le_logb (2*X) 2
  rw [Real.logb, Nat.cast_ofNat] at h
  have h2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h' : (Nat.log 2 (2*X):ℝ) ≤ 4 * Real.log X :=
    h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).2 (by nlinarith))
  unfold depth
  push_cast
  linarith

theorem weighted (a : ℕ) (ε C : ℝ) (he : 0 < ε) (hC : 0 < C) :
    ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ D T : ℕ → ℕ → ℝ,
      (∀ n ∈ Finset.Ioc X (2*X), ∀ m ∈ bins X, |D n m| ≤ Real.log ((2*X:ℕ):ℝ)) →
      (∀ m ∈ bins X, (∑ n ∈ Finset.Ioc X (2*X), (T n m)^2) ≤
        100000 * ((depth X : ℝ)+1)^4 * C * (width X m : ℝ)^2 * (X:ℝ) /
          (Real.log X)^(a+10)) →
      (∑ n ∈ Finset.Ioc X (2*X), (∑ m ∈ bins X, D n m * T n m)^2) <
        ε * (X:ℝ)^3 / (Real.log X)^a := by
  let K : ℝ := 6^2 * 2^2 * 100000 * 6^4 * C
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (max 1 (K / ε))))
  refine ⟨max N 1025, le_max_right _ _, ?_⟩
  intro X hX D T hd ht
  have hXL : max 1 (K / ε) < Real.log X := hN X (le_trans (le_max_left _ _) hX)
  have hl := (max_lt_iff.mp hXL).1
  have hl0 : 0 < Real.log X := by linarith
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have hx0 : 0 < (X:ℝ) := by linarith
  have hK : K < (Real.log X)^2 * ε :=
    ((div_lt_iff₀ he).mp (max_lt_iff.mp hXL).2).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) he.le)
  have hl' : Real.log ((2*X:ℕ):ℝ) ≤ 2 * Real.log X := by
    push_cast
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num) hx]
  have hl'0 : 0 ≤ Real.log ((2*X:ℕ):ℝ) := by
    apply Real.log_nonneg
    push_cast
    linarith
  have hf : ∀ m ∈ bins X, 0 < (width X m : ℝ) := by
    intro m hm
    exact_mod_cast Nat.div_pos (mem_Icc.mp hm).2 (mem_Icc.mp hm).1
  have hsum : (∑ m ∈ bins X, (width X m:ℝ)) ≤ 6 * (X:ℝ) * Real.log X := by
    apply (sum_width X).trans
    push_cast at hl' ⊢
    nlinarith [mul_le_mul_of_nonneg_left
      (show 1 + Real.log (2 * (X:ℝ)) ≤ 3 * Real.log X by linarith) hx0.le]
  have hsum0 : 0 ≤ ∑ m ∈ bins X, (width X m:ℝ) := sum_nonneg fun m hm => (hf m hm).le
  have hdep := depth_le hl hl'
  let B : ℝ := 100000 * ((depth X : ℝ)+1)^4 * C * (X:ℝ) / (Real.log X)^(a+10)
  refine (weighted_cs (fun m => (width X m:ℝ)) D T (B := B) hf hd
    (fun m hm => (ht m hm).trans_eq (by dsimp [B]; ring))).trans_lt ?_
  calc
    _ ≤ (6 * (X:ℝ) * Real.log X)^2 * (2 * Real.log X)^2 *
          (100000 * (6 * Real.log X)^4 * C * (X:ℝ) / (Real.log X)^(a+10)) := by
      unfold B
      gcongr
    _ = K * (X:ℝ)^3 / ((Real.log X)^a * (Real.log X)^2) := by
      rw [pow_add]
      unfold K
      field_simp
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = K * ((X:ℝ)^3 * (Real.log X)^a) := by ring
        _ < (Real.log X)^2 * ε * ((X:ℝ)^3 * (Real.log X)^a) :=
          mul_lt_mul_of_pos_right hK (by positivity)
        _ = _ := by ring

end EBMax

namespace EBMax
open Finset
noncomputable section


def wave (m : ℕ) (K Y : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ K, if m*k ≤ n ∧ n-m*k ∈ Y then mob m k else 0

def good (X t : ℕ) := (bins X).filter fun y => ¬ y.Prime ∧ y.minFac ≤ t
def layer (X a b : ℕ) := good X b \ good X a

def Four (m b : ℕ) (U : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ b → ∀ α : ℝ,
    ‖∑ k ∈ Ioc i j, (mob m k : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (k : ℝ) : ℝ) : ℂ))‖ ≤ U

theorem block {X m b i j : ℕ} {U : ℝ} (Y : Finset ℕ)
    (hU : 0 ≤ U) (hf : Four m b U) (hmob : ∀ k, |mob m k| ≤ 2)
    (hij : i ≤ j) (hjb : j ≤ b) :
    (∑ n ∈ Ioc X (2*X), (wave m (Ioc i j) Y n)^2) ≤
      U * 2 * ((j:ℝ)-i) * Y.card := by
  let A := 2 * ((j:ℝ)-i)
  have ht : 0 ≤ A := mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr hij))
  have h : ∀ α : ℝ, ‖∑ k ∈ Ioc i j, (mob m k : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (k : ℝ) : ℝ) : ℂ))‖ ≤ min U A := by
    intro α
    refine le_min (hf i j hij hjb α) ?_
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (2:ℝ)) ?_).trans_eq ?_)
    · intro k _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      simpa using hmob k
    · rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hij, mul_comm]
  have he : min U A ^ 2 ≤ U * A := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hU ht) hU
  refine (conv X m (Ioc i j) Y (mob m) (min U A) h).trans ?_
  rw [mul_assoc U 2]
  exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)

theorem waveDiff (m n : ℕ) (Y : Finset ℕ) {i j : ℕ} (hij : i ≤ j) :
    wave m (Ioc 0 j) Y n - wave m (Ioc 0 i) Y n = wave m (Ioc i j) Y n := by
  have hd : Disjoint (Ioc 0 i) (Ioc i j) :=
    disjoint_left.mpr fun _ hx hy => (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2
  unfold wave
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le i) hij, sum_union hd, add_sub_cancel_left]

def price (X b : ℕ) (U : ℝ) := 4 * ((depth X:ℝ)+1)^2 * (U * 2 * (b : ℝ))

theorem waveMax {X m b : ℕ} {U : ℝ} (Y : Finset ℕ)
    (hU : 0 ≤ U) (hf : Four m b U) (hmob : ∀ k, |mob m k| ≤ 2)
    (hb : b ≤ 2 * X) (u v : ℕ → ℕ)
    (hu : ∀ n ∈ Ioc X (2*X), u n ≤ v n)
    (hv : ∀ n ∈ Ioc X (2*X), v n ≤ b) :
    (∑ n ∈ Ioc X (2*X), (wave m (Ioc (u n) (v n)) Y n)^2) ≤
      price X b U * Y.card := by
  let F := fun n i => wave m (Ioc 0 (min i b)) Y n
  let W := fun i : ℕ => U * 2 * ((min i b : ℕ) : ℝ) * Y.card
  have hd : 2*X ≤ 2^depth X := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hh : ∀ i j : ℕ, i ≤ j → j ≤ 2^depth X →
      (∑ n ∈ Ioc X (2*X), (F n j - F n i)^2) ≤ W j - W i := by
    intro i j hii _
    have hmi : min i b ≤ min j b := min_le_min hii le_rfl
    simp only [F, waveDiff _ _ _ hmi]
    exact (block Y hU hf hmob hmi (min_le_right _ _)).trans_eq (by unfold W; ring)
  have h := truncate (Ioc X (2*X)) F W (depth X) hh u v
    (fun n hn => ((hu n hn).trans (hv n hn)).trans (hb.trans hd))
    (fun n hn => (hv n hn).trans (hb.trans hd))
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine sum_congr rfl fun n hn => ?_
    dsimp only [F]
    rw [min_eq_left (hv n hn), min_eq_left ((hu n hn).trans (hv n hn)), waveDiff m n Y (hu n hn)]
  · unfold price W
    rw [min_eq_right (hb.trans hd), min_eq_left (Nat.zero_le b), Nat.cast_zero]
    ring


theorem good_sub {X a b : ℕ} (hab : a ≤ b) : good X a ⊆ good X b := by
  intro y hy
  obtain ⟨h,hn,hm⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h,hn,hm.trans hab⟩

theorem layerDiff (X m n : ℕ) (K : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    wave m K (good X b) n - wave m K (good X a) n = wave m K (layer X a b) n := by
  unfold wave layer
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h : n - m*k ∈ good X a → n - m*k ∈ good X b := fun hx => good_sub hab hx
  simp only [mem_sdiff]
  split_ifs <;> grind

theorem twoMax {X m b : ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hf : Four m b U) (hmob : ∀ k, |mob m k| ≤ 2)
    (hb : b ≤ 2 * X) (u v : ℕ → ℕ)
    (hu : ∀ n ∈ Ioc X (2*X), u n ≤ v n)
    (hv : ∀ n ∈ Ioc X (2*X), v n ≤ b)
    (s t : ℕ → ℕ) (hs : ∀ n, s n ≤ t n) (ht : ∀ n, t n ≤ 2*X) :
    (∑ n ∈ Ioc X (2*X), (wave m (Ioc (u n) (v n)) (layer X (s n) (t n)) n)^2) ≤
      64 * ((depth X:ℝ)+1)^4 * U * (b:ℝ) * X := by
  let F := fun n i => wave m (Ioc (u n) (v n)) (good X i) n
  let W := fun i : ℕ => price X b U * (good X i).card
  have hd : 2*X ≤ 2^depth X := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hh : ∀ i j : ℕ, i ≤ j → j ≤ 2^depth X →
      (∑ n ∈ Ioc X (2*X), (F n j - F n i)^2) ≤ W j - W i := by
    intro i j hij _
    simp only [F, layerDiff X m _ _ hij]
    refine (waveMax (layer X i j) hU hf hmob hb u v hu hv).trans_eq ?_
    have hsub : good X i ⊆ good X j := good_sub hij
    rw [layer, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), mul_sub]
  have h := truncate (Ioc X (2*X)) F W (depth X) hh s t
    (fun n _ => ((hs n).trans (ht n)).trans hd) (fun n _ => (ht n).trans hd)
  have hp : 0 ≤ price X b U := by unfold price; positivity
  have hcard : ((good X (2^depth X)).card:ℝ) ≤ 2 * (X:ℝ) := by
    have hc : (good X (2^depth X)).card ≤ (bins X).card := card_le_card (filter_subset _ _)
    rw [bins,Nat.card_Icc] at hc
    exact_mod_cast (show (good X (2^depth X)).card ≤ 2 * X by omega)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine sum_congr rfl fun n _ => ?_
    dsimp only [F]
    rw [layerDiff X m n _ (hs n)]
  · have hw : W (2^depth X) - W 0 ≤ price X b U * (2 * (X:ℝ)) := by
      unfold W
      exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left hcard hp)
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4 * ((depth X:ℝ)+1)^2)).trans_eq ?_
    unfold price
    ring


theorem coef_bound {X m : ℕ} (hm : m ∈ bins X) (c : ℕ) :
    |coef c m| ≤ Real.log ((2*X:ℕ) : ℝ) := by
  have hp := mem_Icc.mp hm
  have h : 0 ≤ coef c m := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg h]
  calc
    _ ≤ ∑ i ∈ m.divisors, ArithmeticFunction.vonMangoldt i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log (m:ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (Nat.cast_pos.mpr hp.1) (Nat.cast_le.mpr hp.2)

def cut (X n j : ℕ) := Nat.findGreatest (fun p : ℕ => p^j ≤ n) (2*X)

theorem cut_iff {X n j p : ℕ} (hj : 0 < j) (hp : p ≤ 2*X) :
    p ≤ cut X n j ↔ p^j ≤ n := by
  refine ⟨fun h => (Nat.pow_le_pow_left h j).trans ?_, fun h => Nat.le_findGreatest hp h⟩
  exact Nat.findGreatest_spec (P := fun p : ℕ => p^j ≤ n) (Nat.zero_le _)
    (show 0^j ≤ n by rw [zero_pow hj.ne']; exact Nat.zero_le _)

theorem cut_mono (X n : ℕ) : cut X n 3 ≤ cut X (n^2) 5 := by
  have h : cut X n 3 ≤ 2*X := Nat.findGreatest_le _
  have hc := (cut_iff (n:=n) (by decide : 0 < 3) h).mp le_rfl
  apply (cut_iff (n:=n^2) (by decide : 0 < 5) h).mpr
  by_cases hz : cut X n 3 = 0
  · simp [hz]
  refine le_trans ?_ (Nat.pow_le_pow_left hc 2)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide)

def mix (X n m c h : ℕ) :=
  3 * wave m (band m n c h) (layer X (cut X n 3) (2*X)) n -
  10 * wave m (band m n c h) (layer X (cut X n 3) (cut X (n^2) 5)) n

def sign (n q : ℕ) : ℝ :=
  if ¬ (n-q).Prime ∧ n < (n-q).minFac^3 then
    if (n-q).minFac^5 ≤ n^2 then -7 else 3
  else 0

theorem layer_iff {X y n t : ℕ} (hy : y ∈ bins X) (h : y.minFac ≤ 2*X) :
    y ∈ layer X (cut X n 3) t ↔ ¬ y.Prime ∧ n < y.minFac^3 ∧ y.minFac ≤ t := by
  simp only [layer, good, mem_sdiff, mem_filter, hy, true_and, cut_iff (by decide : 0 < 3) h]
  grind

theorem mix_eq {X n c h m : ℕ} (hn : n ≤ 2*X) (hm : 0 < m) :
    mix X n m c h = ∑ k ∈ band m n c h, sign n (m*k) * mob m k := by
  unfold mix wave
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hx := ((in_band hm).mp hk).2
  have hq : m*k < n := mem_range.mp (mem_filter.mp hx).1
  have hy : n-m*k ∈ bins X := mem_Icc.mpr ⟨by omega, by omega⟩
  have hp := (Nat.minFac_le (show 0 < n-m*k by omega)).trans (mem_Icc.mp hy).2
  simp only [hq.le, true_and, layer_iff hy hp, hp, and_true,
    cut_iff (by decide : 0 < 5) hp, sign]
  split_ifs <;> first | ring1 | grind


theorem mixMax {X m : ℕ} (hm : m ∈ bins X)
    (c h : ℕ → ℕ) (hc : ∀ n ∈ Ioc X (2*X), n ≤ (c n)^12 ∧ c n ≤ n ∧ h n ≤ n)
    (a : ℕ) (C : ℝ) (hC : 0 < C)
    (hf : X ≤ (width X m)^12 →
      Four m (width X m) (C * (width X m:ℝ) / (Real.log X)^a)) :
    (∑ n ∈ Ioc X (2*X), (mix X n m (c n) (h n))^2) ≤
      100000 * ((depth X : ℝ)+1)^4 * C * (width X m : ℝ)^2 * (X:ℝ) / (Real.log X)^a := by
  let b := width X m
  let u := fun n => lo m n (c n) (h n)
  let v := fun n => up m n (h n)
  have hm0 : 0 < m := (mem_Icc.mp hm).1
  have hu : ∀ n ∈ Ioc X (2*X), u n ≤ v n := fun n _ => min_le_left _ _
  have hv : ∀ n ∈ Ioc X (2*X), v n ≤ b := fun n hn =>
    (min_le_left _ _).trans (Nat.div_le_div_right (((hc n hn).2.2).trans (mem_Ioc.mp hn).2))
  have hl := Real.log_natCast_nonneg X
  by_cases hb : X ≤ (width X m)^12
  · let U := C * (width X m:ℝ) / (Real.log X)^a
    have hU : 0 ≤ U := by unfold U; positivity
    have bound := twoMax hU (hf hb) (mob_le m) (Nat.div_le_self _ _) u v hu hv
    let f := fun n => wave m (Ioc (u n) (v n)) (layer X (cut X n 3) (2*X)) n
    let g := fun n => wave m (Ioc (u n) (v n)) (layer X (cut X n 3) (cut X (n^2) 5)) n
    have ha := bound (fun n => cut X n 3) (fun _ => 2*X)
      (fun _ => Nat.findGreatest_le _) (fun _ => le_rfl)
    have hb' := bound (fun n => cut X n 3) (fun n => cut X (n^2) 5)
      (fun n => cut_mono X n) (fun _ => Nat.findGreatest_le _)
    have h1 : (∑ n ∈ Ioc X (2*X), (mix X n m (c n) (h n))^2) ≤
        ∑ n ∈ Ioc X (2*X), (18 * (f n)^2 + 200 * (g n)^2) := by
      refine sum_le_sum fun n _ => ?_
      change (3*f n - 10*g n)^2 ≤ _
      linarith only [sq_nonneg (3*f n + 10*g n)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 18))
      (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 200))
    refine (h1.trans h2).trans ?_
    let R := ((depth X : ℝ)+1)^4 * C * (width X m : ℝ)^2 * (X:ℝ) / (Real.log X)^a
    have hn : 0 ≤ R := by unfold R; positivity
    calc
      _ = 13952 * R := by unfold U R; ring
      _ ≤ 100000 * R := by linarith
      _ = _ := by unfold R; ring
  · have hzero : ∀ n ∈ Ioc X (2*X), band m n (c n) (h n) = ∅ := by
      intro n hn
      have hbn : b < c n := by
        by_contra! he
        exact hb (((mem_Ioc.mp hn).1.le.trans (hc n hn).1).trans (Nat.pow_le_pow_left he 12))
      have hv' := hv n hn
      have hle : up m n (h n) ≤ max (c n) (n/(2*m)) :=
        (hv'.trans hbn.le).trans (le_max_left _ _)
      rw [band, lo, min_eq_left hle, Ioc_self]
    rw [sum_eq_zero (fun n hn => by simp [mix, wave, hzero n hn])]
    positivity


def R (n c h : ℕ) := ∑ q ∈ ((range n).filter fun q =>
    n < 2*q ∧ 4*q ≤ 3*n ∧ ¬ (n-q).Prime ∧ n < (n-q).minFac^3).filter (· ≤ h),
    (if (n-q).minFac^5 ≤ n^2 then (-7:ℝ) else 3) * src c q / Real.log q

theorem regroup {X n c h : ℕ} (hn : n ≤ 2*X) :
    R n c h = ∑ m ∈ bins X, coef c m * mix X n m c h := by
  calc
    _ = ∑ q ∈ base n h, sign n q * src c q / Real.log q := by
      unfold R base
      simp only [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      unfold sign
      split_ifs <;> first | ring1 | grind
    _ = _ := (reindex hn (sign n)).trans (sum_congr rfl fun m hm => by
      rw [mix_eq hn (mem_Icc.mp hm).1])

theorem finish (dav : Dav) :
    ∀ a : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    ∀ c h : ℕ → ℕ, (∀ n ∈ Ioc X (2*X), n ≤ (c n)^12 ∧ c n ≤ n ∧ h n ≤ n) →
    (∑ n ∈ Ioc X (2*X), (R n (c n) (h n))^2) < ε * (X:ℝ)^3 / (Real.log X)^a := by
  intro a ε he
  obtain ⟨C,hC,hf⟩ := mob_est dav (a+10)
  obtain ⟨X₀,hlarge,hb⟩ := weighted a ε C he hC
  refine ⟨X₀,hlarge,fun X hX c h hc => ?_⟩
  have h1 := hb X hX (fun n m => coef (c n) m) (fun n m => mix X n m (c n) (h n))
    (fun _ _ _ hm => coef_bound hm _)
    (fun m hm => mixMax hm c h hc (a+10) C hC (fun hw =>
      hf X m (width X m) (hlarge.trans hX) (mem_Icc.mp hm).1 hw))
  refine lt_of_eq_of_lt (sum_congr rfl fun n hn => ?_) h1
  rw [regroup (mem_Ioc.mp hn).2]

end
end EBMax

theorem Conjectures.TriangleLogSaving.Mv02 : (open scoped Classical in
let Q := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ 4*q ≤ 3*n ∧ ¬ (n-q).Prime ∧ n < (n-q).minFac^3
let w := fun (n q : ℕ) =>
  if (n-q).minFac^5 ≤ n^2 then (-7:ℝ) else 3
let mu := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)
let vm := fun e : ℕ => ArithmeticFunction.vonMangoldt e
let V := fun (c q : ℕ) => ∑ e ∈ q.divisors.filter (c < ·),
  (∑ k ∈ (q/e).divisors.filter (c < ·), mu k) * vm e
let R := fun (n c h : ℕ) => ∑ q ∈ (Q n).filter (· ≤ h),
  w n q * V c q / Real.log q
∀ a : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
  ∀ c h : ℕ → ℕ, (∀ n ∈ Finset.Ioc X (2*X), n ≤ (c n)^12 ∧ c n ≤ n ∧ h n ≤ n) →
  (∑ n ∈ Finset.Ioc X (2*X), (R n (c n) (h n))^2) <
    ε * (X:ℝ)^3 / (Real.log X)^a) := by
  exact EBMax.finish Conjectures.Goldbach.Davenport1937UniformMobiusExponentialSum
