import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorAFacts
import Conjectures.Goldbach.KcTargetThm12Existence.FixedKRectangularDefs

/-!
The window hypothesis, dyadic partition, count, rough Moebius identity and
Vaughan coefficient below are adapted from the Goldbach community module
Conjectures.Goldbach.KcOmegaTargetBetahat.WindowEta, sections 1 and 3
(Apache-2.0). We use identical cuts on both axes. Roughness implies
coprimality on each axis, so the cofactor coefficient needs only a norm bound.
-/

namespace TriangleDensity
namespace TypeTwo

open Finset Filter KcSieveInterior KcThm26.MinRed
open scoped Classical

noncomputable section

/-- The window interface, kept here so the box argument uses only the definitions. -/
def FixedKRoughWindowBoundEta (θ₂ ζ _C E Alam ν : ℝ) (k : ℕ) : Prop :=
  ∃ B₀ : ℝ, 2 ≤ B₀ ∧
    ∀ δ η W σ τ : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 → 0 < W → 0 < τ →
    0 ≤ E / 2 + σ / 2 - ν - τ →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L := Real.log (N : ℝ)
    let z := Real.exp (L ^ ζ)
    ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ →
      (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
      lam k ≤ Alam * L ^ ν →
    let G := KcThm26.MinRed.fixedKDivisorWeight N k lam
    ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) → M₁ * M₂ ≤ N →
    ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
    ∀ u v : ℕ, η * (N : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ (1 - η) * (N : ℝ) →
    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ (n = 1 ∨ z < (n.minFac : ℝ))) →
    ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → KcThm26.MinRed.CoeffMeanSquare N c W σ →
      ‖∑ m ∈ Ioc a b,
          (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0) *
          ∑ n ∈ (Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
            β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-(E / 2 + σ / 2 - ν - τ))

/- The two independent dyadic partitions cost at most two powers of the log. -/

private theorem typeII_dyadic (g : ℕ → ℂ) (D n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x =
      ∑ x ∈ Finset.Ioc D (D * 2 ^ n), g x := by
  induction n with
  | zero => simp [Finset.Ioc_eq_empty_of_le]
  | succ n ih =>
    have h : D * 2 ^ (n + 1) = 2 * (D * 2 ^ n) := by ring
    rw [Finset.sum_range_succ, ih, h]
    exact Finset.sum_Ioc_consecutive g (Nat.le_mul_of_pos_right D (Nat.two_pow_pos n))
      (Nat.le_mul_of_pos_left _ (by norm_num))

private theorem typeII_sum_dyadic (g : ℕ → ℂ) (D N n : ℕ) (hN : N ≤ D * 2 ^ n)
    (hg : ∀ x, N < x → g x = 0) :
    ∑ x ∈ Finset.Icc (D + 1) N, g x =
      ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x := by
  rw [typeII_dyadic, Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) (fun x hx hx' => hg x ?_)
  rw [Finset.mem_Ioc] at hx hx'
  exact lt_of_not_ge (fun h => hx' ⟨hx.1, h⟩)

private theorem typeII_sum_dyadic2 (f : ℕ → ℕ → ℂ) (D R N n : ℕ)
    (hND : N ≤ D * 2 ^ n) (hNR : N ≤ R * 2 ^ n)
    (hf : ∀ d r, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) → f d r = 0) :
    ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (R * 2 ^ j) (2 * (R * 2 ^ j)), f d r := by
  have h1 : ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
        ∑ r ∈ Finset.Icc (R + 1) N, f d r := by
    refine typeII_sum_dyadic (fun d => ∑ r ∈ Finset.Icc (R + 1) N, f d r) D N n hND
      (fun d hd => Finset.sum_eq_zero (fun r hr => ?_))
    have hr1 : 1 ≤ r := le_trans (Nat.le_add_left 1 R) (Finset.mem_Icc.mp hr).1
    exact hf d r (by omega) hr1 (Or.inl hd)
  rw [h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
  exact typeII_sum_dyadic (fun r => f d r) R N n hNR (fun r hr => hf d r hd1 (by omega) (Or.inr hr))

private theorem typeII_count (N : ℕ) (hN : 2 ≤ N) (hL : 3 ≤ Real.log (N : ℝ)) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
  push_cast; linarith

private theorem typeII_nu_eq (z : ℝ) (m : ℕ) :
    KcSieveInterior.nu z m = (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) := by
  unfold KcSieveInterior.nu KcSieveInterior.Rz
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_cases h1 : m = 1
  · subst h1; simp
  have hiff : (∀ p ∈ m.primeFactors, z < (p : ℝ)) ↔ z < (m.minFac : ℝ) := by
    constructor
    · intro h; exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd m, hm.ne'⟩)
    · intro h p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hle' : ((m.minFac : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
      exact lt_of_lt_of_le h hle'
  by_cases h : z < (m.minFac : ℝ)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left (Or.inr h), mul_one]
  · have hor : ¬ (m = 1 ∨ z < (m.minFac : ℝ)) := by rintro (h' | h') <;> [exact h1 h'; exact h h']
    rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right hor, mul_zero]

private def vaughanBeta (s : ℝ) (N R r : ℕ) : ℂ :=
  if R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ r ≤ N then
    (KcSieveInterior.cV ((N : ℝ) ^ s) r * KcSieveInterior.Rz (KcSieveInterior.zz zeta N) r) /
      (Real.log (N : ℝ) : ℂ)
  else 0

private theorem vaughanBeta_norm_le_one {s : ℝ} {N : ℕ} (hN : 2 ≤ N) (R r : ℕ) :
    ‖vaughanBeta s N R r‖ ≤ 1 := by
  unfold vaughanBeta
  split_ifs with h
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast show 1 ≤ r by omega
    have hrN : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2.2.2
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
    have hcV : ‖KcSieveInterior.cV ((N : ℝ) ^ s) r‖ ≤ Real.log (r : ℝ) := by
      unfold KcSieveInterior.cV
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ ℓ : ℕ, ‖((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt ℓ := fun ℓ => by
        rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      simp only [h1]
      rw [← ArithmeticFunction.vonMangoldt_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hRz : ‖KcSieveInterior.Rz (KcSieveInterior.zz zeta N) r‖ ≤ 1 := by
      unfold KcSieveInterior.Rz; split_ifs <;> simp
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, div_le_one hL]
    calc _ ≤ Real.log (r : ℝ) * 1 := mul_le_mul hcV hRz (norm_nonneg _) (Real.log_nonneg hr1)
      _ ≤ Real.log (N : ℝ) := by simpa using Real.log_le_log (by positivity) hrN
  · simp

private theorem vaughanBeta_support {s : ℝ} {N R r : ℕ} (h : vaughanBeta s N R r ≠ 0) :
    R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ (r = 1 ∨ KcSieveInterior.zz zeta N < (r.minFac : ℝ)) := by
  unfold vaughanBeta at h
  split_ifs at h with hR
  · refine ⟨hR.1, hR.2.1, hR.2.2.1, ?_⟩
    by_contra! hbad
    have hp : r.minFac ∈ r.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hbad.1, Nat.minFac_dvd r, by omega⟩
    have hzero : KcSieveInterior.Rz (KcSieveInterior.zz zeta N) r = 0 := by
      unfold KcSieveInterior.Rz; exact ite_eq_right fun hall => (not_lt.mpr hbad.2) (hall _ hp)
    simp [hzero] at h
  · exact False.elim (h rfl)

private theorem rz_zero {N m : ℕ} {z : ℝ} (hdy : Dyadic N) (hz : 2 ≤ z)
    (hm : 0 < m) (hbad : ¬ m.Coprime N) : Rz z m = 0 := by
  unfold Rz
  apply ite_eq_right
  intro hrough
  apply hbad
  obtain ⟨k, _, rfl⟩ := hdy
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro hd
  have hp := hrough 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hm.ne'⟩)
  exact (not_lt.mpr hz) (by simpa using hp)

private theorem weight_eq (e : ℝ) (N : ℕ) (c : ℕ → ℂ) (u : ℕ) :
    fixedKDivisorWeight N bands (lam e N) c u = Gf e N bands c u := by
  unfold fixedKDivisorWeight Gf
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, KcThm26.InA, inA, KcThm26.markSet, Pset]

private theorem coeff_bound (N : ℕ) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    CoeffMeanSquare N c 1 0 := by
  intro U _ _
  calc ∑ q ∈ Icc 1 U, ‖c q‖ ^ 2
      ≤ ∑ _q ∈ Icc 1 U, (1 : ℝ) := by
        refine Finset.sum_le_sum fun q _ => ?_
        simpa using pow_le_pow_left₀ (norm_nonneg (c q)) (hc q) 2
    _ = 1 * (U : ℝ) * Real.log (N : ℝ) ^ (-(0 : ℝ)) := by
        simp [Nat.card_Icc]

private def term (s e : ℝ) (N : ℕ) (c : ℕ → ℂ) (d r : ℕ) : ℂ :=
  nu (zz zeta N) d * cV ((N : ℝ) ^ s) r * Rz (zz zeta N) r * Fc e eta N bands c (d * r)

private def box (s e : ℝ) (N : ℕ) (c : ℕ → ℂ) (D R : ℕ) : ℂ :=
  ∑ d ∈ Ioc D (2 * D), ∑ r ∈ Ioc R (2 * R), term s e N c d r

private def windowSum (s e : ℝ) (N : ℕ) (c : ℕ → ℂ) (D R : ℕ) : ℂ :=
  ∑ m ∈ Ioc D (2 * D),
    (if m = 1 ∨ zz zeta N < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
    (if m.Coprime N then (1 : ℂ) else 0) *
    ∑ r ∈ (Ioc R (2 * R)).filter
        (fun r => r.Coprime N ∧ u0 eta N ≤ m * r ∧ m * r ≤ v0 eta N),
      vaughanBeta s N R r * fixedKDivisorWeight N bands (lam e N) c (N - m * r)

private theorem upper_le (N : ℕ) : v0 eta N ≤ N := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_left (Nat.cast_nonneg N) (by norm_num [eta])

private theorem term_zero {N d r : ℕ} (s e : ℝ) (c : ℕ → ℂ) (h : N < d * r) :
    term s e N c d r = 0 := by
  have hout : ¬ (u0 eta N ≤ d * r ∧ d * r ≤ v0 eta N) :=
    fun hw => (not_le.mpr h) (hw.2.trans (upper_le N))
  simp only [term, Fc, ite_eq_right hout, mul_zero]

/- On the support of both rough factors, the coprimality restrictions of the
window hold automatically. The normalization of the second factor costs one log. -/
set_option maxHeartbeats 1200000 in
private theorem box_eq {N : ℕ} (s e : ℝ) (c : ℕ → ℂ) (D R : ℕ)
    (hdy : Dyadic N) (hz : 2 ≤ zz zeta N) (hL : 0 < Real.log (N : ℝ)) :
    box s e N c D R = (Real.log (N : ℝ) : ℂ) * windowSum s e N c D R := by
  have hLc : (Real.log (N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold box term windowSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmpos : 0 < m := (Finset.mem_Ioc.mp hm).1.pos
  rw [← typeII_nu_eq (zz zeta N) m, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hRr, hrR⟩ := Finset.mem_Ioc.mp hr
  by_cases hwin : u0 eta N ≤ m * r ∧ m * r ≤ v0 eta N
  · have hmrN := hwin.2.trans (upper_le N)
    have hrN : r ≤ N := (Nat.le_mul_of_pos_left r hmpos).trans hmrN
    by_cases hmcop : Nat.Coprime m N
    · by_cases hrcop : Nat.Coprime r N
      · have hcond : Nat.Coprime r N ∧ u0 eta N ≤ m * r ∧ m * r ≤ v0 eta N :=
          ⟨hrcop, hwin⟩
        have hvb : R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ r ≤ N := ⟨hRr, hrR, hrcop, hrN⟩
        simp only [Fc, ite_eq_left hwin, ite_eq_left hmcop, ite_eq_left hcond, vaughanBeta, ite_eq_left hvb, weight_eq]
        field_simp [hLc]
      · simp [hrcop, rz_zero hdy hz hRr.pos hrcop]
    · simp [hmcop, nu, rz_zero hdy hz hmpos hmcop]
  · have hcond : ¬ (Nat.Coprime r N ∧ u0 eta N ≤ m * r ∧ m * r ≤ v0 eta N) :=
      fun h => hwin h.2
    simp only [Fc, ite_eq_right hwin, ite_eq_right hcond, mul_zero]

set_option maxHeartbeats 1000000 in
private theorem third_bound {s e B : ℝ} {N : ℕ} {c : ℕ → ℂ}
    (hN : 2 ≤ N) (hdy : Dyadic N) (hL : 3 ≤ Real.log (N : ℝ))
    (hcut : 1 ≤ cut s N ∧ (N : ℝ) ^ (s / 2) ≤ (cut s N : ℝ)) (hB : 0 ≤ B)
    (hbox : ∀ D R : ℕ, (N : ℝ) ^ (s / 2) ≤ (D : ℝ) → (N : ℝ) ^ (s / 2) ≤ (R : ℝ) →
      D * R ≤ N → ‖windowSum s e N c D R‖ ≤ B) :
    ‖third s N (Fc e eta N bands c)‖ ≤ 9 * Real.log (N : ℝ) ^ (3 : ℕ) * B := by
  let D := cut s N
  let n := Nat.log 2 N + 1
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have hz : 2 ≤ zz zeta N := by
    have hpow : (1 : ℝ) ≤ Real.log (N : ℝ) ^ zeta :=
      Real.one_le_rpow (by linarith) (by norm_num [zeta])
    exact le_trans (by linarith : (2 : ℝ) ≤ Real.log (N : ℝ) ^ zeta + 1) (Real.add_one_le_exp _)
  have hsize : N < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) N
  have hND : N ≤ D * 2 ^ n := hsize.le.trans (Nat.le_mul_of_pos_left _ hcut.1)
  have hsplit : third s N (Fc e eta N bands c) =
      ∑ i ∈ range n, ∑ j ∈ range n, box s e N c (D * 2 ^ i) (D * 2 ^ j) := by
    refine typeII_sum_dyadic2 (term s e N c) D D N n hND hND ?_
    intro d r hd hr h
    exact term_zero s e c (h.elim (fun h' => h'.trans_le (Nat.le_mul_of_pos_right d hr))
      (fun h' => h'.trans_le (Nat.le_mul_of_pos_left r hd)))
  have hside (i : ℕ) : (N : ℝ) ^ (s / 2) ≤ ((D * 2 ^ i : ℕ) : ℝ) :=
    hcut.2.trans (by exact_mod_cast Nat.le_mul_of_pos_right D (Nat.two_pow_pos i))
  have hpiece (i j : ℕ) :
      ‖box s e N c (D * 2 ^ i) (D * 2 ^ j)‖ ≤ Real.log (N : ℝ) * B := by
    by_cases h : D * 2 ^ i * (D * 2 ^ j) ≤ N
    · rw [box_eq s e c _ _ hdy hz hLp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLp.le]
      exact mul_le_mul_of_nonneg_left (hbox _ _ (hside i) (hside j) h) hLp.le
    · have hzero : box s e N c (D * 2 ^ i) (D * 2 ^ j) = 0 := by
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
        exact term_zero s e c ((lt_of_not_ge h).trans_le
          (Nat.mul_le_mul (Finset.mem_Ioc.mp hd).1.le (Finset.mem_Ioc.mp hr).1.le))
      rw [hzero, norm_zero]
      exact mul_nonneg hLp.le hB
  have hcount : (n : ℝ) ≤ 3 * Real.log (N : ℝ) := typeII_count N hN hL
  rw [hsplit]
  calc
    _ ≤ ∑ _i ∈ range n, ∑ _j ∈ range n, Real.log (N : ℝ) * B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpiece i j)
    _ = (n : ℝ) * ((n : ℝ) * (Real.log (N : ℝ) * B)) := by
      simp only [Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ (3 * Real.log (N : ℝ)) * ((3 * Real.log (N : ℝ)) * (Real.log (N : ℝ) * B)) := by
      gcongr
    _ = 9 * Real.log (N : ℝ) ^ (3 : ℕ) * B := by ring

/- Scales and absorption of six logarithms. -/

private theorem eventually_cut {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ cut s N ∧ (N : ℝ) ^ (s / 2) ≤ (cut s N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (s / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < s / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop 2] with N hN hpow
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hfloor : (N : ℝ) ^ s < (cut s N : ℝ) + 1 := Nat.lt_floor_add_one _
  have heq : (N : ℝ) ^ s = (N : ℝ) ^ (s / 2) * (N : ℝ) ^ (s / 2) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  rw [heq] at hfloor
  have hcut : (N : ℝ) ^ (s / 2) ≤ (cut s N : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hpos (s / 2)).le]
  exact ⟨by exact_mod_cast (show (1 : ℝ) ≤ (cut s N : ℝ) by linarith), hcut⟩

private theorem eventually_lam (B : ℝ) {e : ℝ} (he : 0 < e) (he' : e < 1 / 10) :
    ∀ᶠ N : ℕ in atTop, B * Real.log (Real.log (N : ℝ)) ≤ lam e N 1 ∧
      lam e N bands ≤ Real.log (N : ℝ) ^ (1 / 10 : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow := ((isLittleO_log_rpow_atTop (by linarith : 0 < e / 2)).const_mul_left B).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N₀, hN₀⟩ := aFacts_eventually_const_rpow_le ((7 : ℝ) ^ (bands - 1))
    (e / 2) (1 / 10) (by linarith)
  filter_upwards [hlog.eventually hlow, hlog.eventually_ge_atTop 0, eventually_ge_atTop N₀]
    with N hsmall hL hN
  rw [aFacts_lam_one, aFacts_lam_eq]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL (e / 2)), one_mul] at hsmall
  exact ⟨(le_abs_self _).trans hsmall, hN₀ N hN⟩

private theorem eventually_absorb (C : ℝ) {a t : ℝ} (ha : 6 < a) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop,
      9 * Real.log (N : ℝ) ^ (6 : ℕ) * (C * (N : ℝ) * Real.log (N : ℝ) ^ (-a)) ≤
        t * (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := aFacts_eventually_const_rpow_le (9 * C / t) 6 a ha
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 2] with N hN hN2
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
  have h := hN₀ N hN
  have hpow : Real.log (N : ℝ) ^ (6 : ℝ) = Real.log (N : ℝ) ^ (6 : ℕ) := by
    simp
  rw [hpow, div_mul_eq_mul_div, div_le_iff₀ ht] at h
  calc
    _ = (9 * C * Real.log (N : ℝ) ^ (6 : ℕ) / Real.log (N : ℝ) ^ a) * (N : ℝ) := by
      rw [Real.rpow_neg hL.le]
      ring
    _ ≤ t * (N : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hL a), mul_comm t]
      exact h

/- The Type II estimate with its analytic input exposed. -/
set_option maxHeartbeats 1500000 in
theorem of_window {C E : ℝ}
    (hw : FixedKRoughWindowBoundEta (1 / 10) zeta C E 1 (1 / 10) bands)
    (ha : 6 < E / 2 + 0 / 2 - 1 / 10 - 1)
    {s e : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4000)
    (he : 0 < e) (he' : e < 1 / 10) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in Filter.atTop, Dyadic N →
      ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) → lg N ^ 3 * ‖third s N (testWeight e N f)‖ ≤ t * (N : ℝ) := by
  obtain ⟨B₀, _, hB₀⟩ := hw
  obtain ⟨C₀, hC₀, N₀, hN₀⟩ := hB₀ (s / 2) eta 1 0 1 (by positivity) (by linarith)
    (by norm_num [eta]) (by norm_num [eta]) one_pos one_pos (by linarith)
  obtain ⟨N₁, hN₁⟩ := aFacts_eventually_log_gt 3
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁, eventually_ge_atTop 2,
    eventually_cut hs, eventually_lam B₀ he he', eventually_absorb C₀ ha ht]
    with N hN hN' hN2 hcut hlam habs
  intro hdy f hf
  have hL := hN₁ N hN'
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  let c : ℕ → ℂ := fun n => (f n : ℂ)
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by simpa [c, Complex.norm_real, Real.norm_eq_abs] using hf n
  let a := E / 2 + 0 / 2 - 1 / 10 - 1
  let B := C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-a)
  suffices hthird : ‖third s N (Fc e eta N bands c)‖ ≤ 9 * Real.log (N : ℝ) ^ (3 : ℕ) * B by
    calc
      _ ≤ lg N ^ 3 * (9 * Real.log (N : ℝ) ^ (3 : ℕ) * B) :=
        mul_le_mul_of_nonneg_left hthird (pow_nonneg hLp.le 3)
      _ = 9 * Real.log (N : ℝ) ^ (6 : ℕ) * B := by unfold lg; ring
      _ ≤ t * (N : ℝ) := habs
  refine third_bound (s := s) (e := e) (B := B) (c := c) hN2 hdy hL.le hcut ?_ ?_
  · dsimp only [B]
    positivity
  intro D R hD hR hDR
  have hu : eta * (N : ℝ) ≤ (u0 eta N : ℝ) := Nat.le_ceil _
  have hv : (v0 eta N : ℝ) ≤ (1 - eta) * (N : ℝ) :=
    Nat.floor_le (mul_nonneg (by norm_num [eta]) (Nat.cast_nonneg N))
  exact hN₀ N hN (lam e N) hlam.1 hlam.2
    (fun i hi _ => (aFacts_lam_succ e N i hi).ge) (by simpa only [one_mul] using hlam.2)
    D R hD hR hDR D (2 * D) le_rfl le_rfl (u0 eta N) (v0 eta N) hu hv
    (vaughanBeta s N R) (fun r => vaughanBeta_norm_le_one hN2 R r)
    (fun _ hr => vaughanBeta_support hr) c hc (coeff_bound N hc)

end
end TypeTwo
end TriangleDensity
