import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part003
import Conjectures.Erdos.P99.Part034
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part042
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part045
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part050

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Slim.S02.PRow
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
variable {Q : Par}
theorem r_comb {F h : ℕ} (C : List ℤ) : ∀ (R : List Pr) (B : List ℕ) (d : ℕ → ℕ → ℤ), R.length = C.length → B.length = C.length →
    (∀ m < C.length, IsPack F h (R.getD m ⟨0, 0⟩).re (fun i => (B.getD m 0 : ℕ) + d m i) ∧ IsPack F h (R.getD m ⟨0, 0⟩).im (fun i => (B.getD m 0 : ℕ) - d m i)) →
    IsPack F h (comb C R) (fun i => (biasS C B : ℕ) + ∑ m ∈ Finset.range C.length, C.getD m 0 * d m i) := by
  induction C with
  | nil =>
    intro R B d _ _ _
    have e1 : comb [] R = 0 := rfl
    have e2 : biasS [] B = 0 := rfl
    rw [e1, e2]
    exact (zero_pack F h).congr fun i _ => by simp
  | cons z C ih =>
    intro R B d hR hB H
    rcases R with _ | ⟨x, R⟩
    · simp at hR
    rcases B with _ | ⟨b, B⟩
    · simp at hB
    have h0 := H 0 (Nat.succ_pos _)
    have h1 := ih R B (fun m => d (m + 1)) (by simpa using hR) (by simpa using hB) fun m hm => H (m + 1) (Nat.succ_lt_succ hm)
    have e1 : comb (z :: C) (x :: R) = (z.toNat * x.re + (-z).toNat * x.im) + comb C R := rfl
    have e2 : biasS (z :: C) (b :: B) = z.natAbs * b + biasS C B := rfl
    rw [e1, e2]
    refine (((h0.1.smul _).add (h0.2.smul _)).add h1).congr fun i _ => ?_
    rw [List.length_cons, Finset.sum_range_succ', Nat.cast_add, Nat.cast_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have t1 : (z.toNat : ℤ) + ((-z).toNat : ℤ) = (z.natAbs : ℤ) := by omega
    have t2 : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
    linear_combination (b : ℤ) * t1 + d 0 i * t2
theorem r_sum (C : List ℤ) : ∀ (x : ℕ → ℝ) {E : ℝ}, (∀ m < C.length, |x m| ≤ E) →
    |∑ m ∈ Finset.range C.length, ((C.getD m 0 : ℤ) : ℝ) * x m| ≤ (((C.map Int.natAbs).sum : ℕ) : ℝ) * E := by
  induction C with
  | nil => intro x E _; simp
  | cons z C ih =>
    intro x E hx
    have h1 := ih (fun m => x (m + 1)) fun m hm => hx (m + 1) (Nat.succ_lt_succ hm)
    have h2 : |(z : ℝ) * x 0| ≤ (z.natAbs : ℝ) * E := by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hx 0 (Nat.succ_pos _)) (abs_nonneg _)
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (add_comm _ _)))
theorem r_per (β : ℝ) (q : ℕ) : bv (β + π / 3 * q) = bv β := by
  have e1 : cos (3 * (β + π / 3 * q)) / sin (3 * (β + π / 3 * q)) = cos (3 * β) / sin (3 * β) := by
    rw [show 3 * (β + π / 3 * q) = 3 * β + q * π by ring, cos_add_nat_mul_pi, sin_add_nat_mul_pi, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  have e2 : ∀ (z : ℝ) (c : ℕ), z = 6 * c → cos (z * (β + π / 3 * q)) = cos (z * β) ∧ sin (z * (β + π / 3 * q)) = sin (z * β) := by
    rintro _ c rfl
    rw [show 6 * (c : ℝ) * (β + π / 3 * q) = 6 * c * β + ((c * q : ℕ) : ℝ) * (2 * π) by push_cast; ring]
    exact ⟨cos_add_nat_mul_two_pi _ _, sin_add_nat_mul_two_pi _ _⟩
  have a := e2 6 1 (by norm_num)
  have b := e2 12 2 (by norm_num)
  have c := e2 18 3 (by norm_num)
  funext m
  simp only [bv, e1, a.1, a.2, b.1, b.2, c.1, c.2]
theorem r_cot {K : ℕ} (hK : 0 < K) (x : ℕ) : |cos (π * x / K) / sin (π * x / K)| ≤ K / 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have j : ∀ z : ℕ, 0 < z → 2 * z ≤ K → 2 / (K : ℝ) ≤ sin (π * z / K) := fun z h0 h1 => by
    have h0' : (1 : ℝ) ≤ z := by exact_mod_cast h0
    have h1' : 2 * (z : ℝ) ≤ K := by exact_mod_cast h1
    have h2 := Real.mul_le_sin (x := π * z / K) (by positivity) (by rw [div_le_iff₀ hK']; nlinarith [Real.pi_pos])
    refine le_trans ?_ h2
    rw [show 2 / π * (π * z / K) = 2 * z / K by have := Real.pi_pos.ne'; field_simp]
    gcongr
    linarith
  have hy := Nat.mod_lt x hK
  have ex : (x : ℝ) = K * ((x / K : ℕ) : ℝ) + ((x % K : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod x K).symm
  rw [show π * x / K = π * ((x % K : ℕ) : ℝ) / K + ((x / K : ℕ) : ℝ) * π by rw [ex]; field_simp; ring, cos_add_nat_mul_pi, sin_add_nat_mul_pi,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  generalize x % K = y at hy
  rcases Nat.eq_zero_or_pos y with rfl | h0
  · simp only [Nat.cast_zero, mul_zero, zero_div, sin_zero, div_zero, abs_zero]
    positivity
  have hs : 2 / (K : ℝ) ≤ sin (π * y / K) := by
    by_cases h1 : 2 * y ≤ K
    · exact j y h0 h1
    · have h2 := j (K - y) (by omega) (by omega)
      rwa [Nat.cast_sub hy.le, show π * ((K : ℝ) - y) / K = π - π * y / K by field_simp, sin_pi_sub] at h2
  have hp : 0 < sin (π * y / K) := lt_of_lt_of_le (by positivity) hs
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc |cos (π * y / K)| ≤ 1 := abs_cos_le_one _
    _ = K / 2 * (2 / K) := by field_simp
    _ ≤ _ := by gcongr
theorem r_bv (r i m : ℕ) : |bv (nodeB Q r i) m| ≤ 2 ^ Q.L := by
  have L1 : (1 : ℝ) ≤ 2 ^ Q.L := one_le_pow₀ (by norm_num)
  rcases m with _ | _ | _ | _ | _ | _ | _ | m
  · have h := r_cot (K := 2 ^ (Q.L + 1)) (by positivity) (r + Q.mm * i)
    have e : π * ((r + Q.mm * i : ℕ) : ℝ) / ((2 ^ (Q.L + 1) : ℕ) : ℝ) = 3 * nodeB Q r i := by
      unfold nodeB Par.nn
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_succ]
      push_cast
      field_simp
      ring
    rw [e] at h
    refine h.trans (le_of_eq ?_)
    rw [Nat.cast_pow, pow_succ]
    push_cast
    ring
  · exact (abs_cos_le_one _).trans L1
  · exact (abs_sin_le_one _).trans L1
  · exact (abs_cos_le_one _).trans L1
  · exact (abs_sin_le_one _).trans L1
  · exact (abs_cos_le_one _).trans L1
  · exact (abs_sin_le_one _).trans L1
  · have : bv (nodeB Q r i) (m + 7) = 0 := rfl
    rw [this, abs_zero]
    positivity
theorem r_kk (w : IntWave) : 21678028 * 21678028 ≤ kk w := by
  have h : ∀ n, 21678028 ≤ Sound.Bounds.KI n := fun n => by unfold Sound.Bounds.KI; split <;> norm_num
  exact Nat.mul_le_mul (h _) (h _)
theorem r_mu (k : CP) (w : IntWave) : 0 ≤ lam w ∧ lam w ≤ 9 / 8 ∧ (mu k w : ℝ) ≤ 2 ^ k.a * lam w ∧ 2 ^ k.a * lam w ≤ mu k w + 1 := by
  have h := r_kk w
  have h0 : 0 < kk w := lt_of_lt_of_le (by norm_num) h
  have h0' : (0 : ℝ) < kk w := by exact_mod_cast h0
  have h' : (21678028 : ℝ) * 21678028 ≤ kk w := by exact_mod_cast h
  have e : 2 ^ k.a * lam w = ((2 ^ k.a * 506306251562500 : ℕ) : ℝ) / kk w := by unfold lam; push_cast; ring
  have em : mu k w = 2 ^ k.a * 506306251562500 / kk w := rfl
  rw [e, em]
  refine ⟨by unfold lam; positivity, ?_, Nat.cast_div_le, ?_⟩
  · unfold lam
    rw [div_le_iff₀ h0']
    linarith
  · rw [div_le_iff₀ h0']
    generalize 2 ^ k.a * 506306251562500 = X
    have h2 : X ≤ (X / kk w + 1) * kk w := by have := Nat.lt_div_mul_add (a := X) h0; linarith
    exact_mod_cast h2
theorem r_real {a s T G M Λ N S μ l A B : ℝ} (ha : 0 < a) (hs : 0 < s) (hT : 0 < T) (hG : 0 < G) (hM : 2 ^ 20 ≤ M) (hΛ : 1 ≤ Λ) (e : G * T = a * s * 2 ^ 21)
    (h1 : Λ * G ≤ N * 16) (h4 : M * 32 ≤ G) (h6 : M * Λ ^ 2 * 16 ≤ s) (h7 : M * Λ * 8 ≤ a) (hS : S ≤ 2 ^ 17) (hA : |A - s * B| ≤ S * (2 * Λ ^ 2))
    (hB : |B| ≤ S * Λ) (l0 : 0 ≤ l) (l1 : l ≤ 9 / 8) (m0 : 0 ≤ μ) (m1 : μ ≤ a * l) (m2 : a * l ≤ μ + 1) :
    |l / 2 ^ 21 * B| ≤ 9 / 8 * Λ / 16 ∧ |μ * A / T - G * (l / 2 ^ 21 * B)| ≤ G / M / 16 - 1 / 2 ∧ |μ * A / T| ≤ 3 / 2 * N - 1 / 2 := by
  have M0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have L0 : 0 < Λ := by linarith
  have b : |B| ≤ 2 ^ 17 * Λ := hB.trans (by gcongr)
  have c1 : |l / 2 ^ 21 * B| ≤ 9 / 8 * Λ / 16 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc l / 2 ^ 21 * |B| ≤ 9 / 8 / 2 ^ 21 * (2 ^ 17 * Λ) := by gcongr
      _ = _ := by ring
  have c2 : |μ * A - a * s * l * B| ≤ T * (G / M / 16 - 1 / 2) := by
    rw [show μ * A - a * s * l * B = μ * (A - s * B) + (μ - a * l) * (s * B) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul μ, abs_mul (μ - a * l), abs_mul s, abs_of_nonneg m0, abs_of_pos hs]
    have u1 : μ * |A - s * B| ≤ (a * (9 / 8)) * (2 ^ 17 * (2 * Λ ^ 2)) :=
      mul_le_mul (m1.trans (by gcongr)) (hA.trans (by gcongr)) (abs_nonneg _) (by positivity)
    have u2 : |μ - a * l| * (s * |B|) ≤ 1 * (s * (2 ^ 17 * Λ)) :=
      mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (by gcongr) (by positivity) one_pos.le
    rw [show T * (G / M / 16 - 1 / 2) = G * T / (16 * M) - T / 2 by ring, e, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add u1 u2) (T / 2)) (by positivity)).trans ?_
    have v1 := mul_le_mul_of_nonneg_left h6 ha.le
    have v2 := mul_le_mul_of_nonneg_left h7 hs.le
    have v3 := mul_le_mul_of_nonneg_left h4 hT.le
    have v4 := mul_pos ha hs
    nlinarith
  have c3 : |μ * A / T - G * (l / 2 ^ 21 * B)| ≤ G / M / 16 - 1 / 2 := by
    have e1 : a * s * l * B = G * T * (l / 2 ^ 21 * B) := by rw [e]; ring
    rw [show μ * A / T - G * (l / 2 ^ 21 * B) = (μ * A - G * T * (l / 2 ^ 21 * B)) / T by field_simp, ← e1, abs_div, abs_of_pos hT, div_le_iff₀ hT, mul_comm _ T]
    exact c2
  refine ⟨c1, c3, ?_⟩
  have h2 := abs_add_le (μ * A / T - G * (l / 2 ^ 21 * B)) (G * (l / 2 ^ 21 * B))
  rw [sub_add_cancel, abs_mul G, abs_of_pos hG] at h2
  have h3 := mul_le_mul_of_nonneg_left c1 hG.le
  have h5 : G ≤ N * 16 := by nlinarith
  have h8 : G / M ≤ N * 16 / 2 ^ 20 := div_le_div₀ (by linarith) h5 (by norm_num) hM
  nlinarith
theorem rowG_spec {Q : Par} {k : CP} (h : GoodF Q k) {r : ℕ} (hr : r < Q.mm) {w : IntWave} (hw : WOK w) {f : ℤ × ℤ → ℤ} (hf : ((coefs f w).map Int.natAbs).sum ≤ 2 ^ 17) :
    ∃ g : ℕ → ℤ, IsPack Q.F Q.n (rowG Q k (Q.n / 6) (baseQ Q k r) (coefs f w) (mu k w)) (fun j => g j + 2 ^ (Q.sm + 2)) ∧
      ∀ j < Q.n, 2 * |g j| ≤ 3 * 2 ^ Q.sm ∧ |(g j : ℝ) - 2 ^ k.sg * gpart f w (nodeB Q r j)| ≤ 2 ^ k.sg / 2 ^ k.sm / 16 ∧ |gpart f w (nodeB Q r j)| ≤ 9 / 8 * 2 ^ Q.L / 16 := by
  obtain ⟨h7, d, hd⟩ := base_spec h hr
  have hn : Q.n / 6 * 6 = Q.n := Nat.div_mul_cancel h.six
  have n0 : 0 < Q.n := Nat.mul_pos (by have := h.good.c_lo; omega) h.good.nc_pos
  have H0 : 0 < Q.n / 6 := by omega
  have t1 := h.t_lo
  have h2 := h.h2
  have F0 : 0 < Q.F := by omega
  have hc := r_comb (coefs f w) (baseQ Q k r) (biases k) d h7 rfl fun m hm => ⟨(hd m hm).1, (hd m hm).2.1⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, A = fun i => ∑ m ∈ Finset.range (coefs f w).length, (coefs f w).getD m 0 * d m i := ⟨_, rfl⟩
  obtain ⟨l0, l1, m1, m2⟩ := r_mu k w
  have pw : ∀ {x y : ℕ}, x ≤ y → (2 : ℝ) ^ x ≤ 2 ^ y := fun hxy => pow_le_pow_right₀ (by norm_num) hxy
  have key : ∀ i < Q.n / 6, |gpart f w (nodeB Q r i)| ≤ 9 / 8 * 2 ^ Q.L / 16 ∧
      |(mu k w : ℝ) * A i / 2 ^ k.t - 2 ^ k.sg * gpart f w (nodeB Q r i)| ≤ 2 ^ k.sg / 2 ^ k.sm / 16 - 1 / 2 ∧ |(mu k w : ℝ) * A i / 2 ^ k.t| ≤ 3 / 2 * 2 ^ Q.sm - 1 / 2 := by
    intro i hi
    have e4 : (4 : ℝ) ^ Q.L = (2 ^ Q.L) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine r_real (a := 2 ^ k.a) (s := 2 ^ k.s) (S := (((coefs f w).map Int.natAbs).sum : ℕ)) (by positivity) (by positivity) (by positivity) (by positivity) (pw h.sm_lo)
      (one_le_pow₀ (by norm_num)) ?_ ?_ ?_ ?_ ?_ (by exact_mod_cast hf) ?_ (r_sum (coefs f w) _ fun m _ => r_bv r i m) l0 l1 (Nat.cast_nonneg _) m1 m2
    · rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := h.t_hi
      unfold CP.sg
      omega
    · have := pw h.h1
      rw [pow_add, pow_add] at this
      norm_num at this ⊢
      exact this
    · have := pw h.h4
      rw [pow_add] at this
      norm_num at this ⊢
      exact this
    · have := pw h.h6
      rw [pow_add, pow_add, mul_comm 2 Q.L, pow_mul] at this
      norm_num at this ⊢
      exact this
    · have := pw h.h7
      rw [pow_add, pow_add] at this
      norm_num at this ⊢
      exact this
    · have h3 := r_sum (coefs f w) (fun m => (d m i : ℝ) - 2 ^ k.s * bv (nodeB Q r i) m) (E := 2 * (2 ^ Q.L) ^ 2) fun m hm => by
        refine ((hd m hm).2.2 i hi).2.trans ?_
        have : (1 : ℝ) ≤ (2 ^ Q.L) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
        split_ifs
        · rw [e4]
        · linarith
      refine le_trans (le_of_eq (congrArg abs ?_)) h3
      rw [hA]
      push_cast
      rw [Finset.mul_sum]
      change _ - ∑ m ∈ Finset.range (coefs f w).length, _ = _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
  have eT : (2 : ℤ) ^ k.t = 2 * 2 ^ (k.t - 1) := by rw [← pow_succ']; congr 1; omega
  have e8 : (2 : ℤ) ^ (k.t + (Q.sm + 3)) = 8 * (2 ^ Q.sm * 2 ^ k.t) := by rw [pow_add, pow_add]; ring
  have hZ : ∀ i < Q.n / 6, 0 ≤ (mu k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t ∧
      (mu k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t < 2 ^ (k.t + (Q.sm + 3)) := by
    intro i hi
    have h3 := (key i hi).2.2
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k.t), div_le_iff₀ (by positivity)] at h3
    have h4 : 2 * |(mu k w : ℝ) * A i| ≤ (3 * 2 ^ Q.sm - 1) * 2 ^ k.t := by linarith
    have h5 : 2 * |(mu k w : ℤ) * A i| ≤ (3 * 2 ^ Q.sm - 1) * 2 ^ k.t := by exact_mod_cast h4
    have h6 := neg_abs_le ((mu k w : ℤ) * A i)
    have h7 := le_abs_self ((mu k w : ℤ) * A i)
    have h8 : (0 : ℤ) < 2 ^ Q.sm * 2 ^ k.t := by positivity
    have h9 : (0 : ℤ) < 2 ^ (k.t - 1) := by positivity
    rw [e8, pow_add _ Q.sm 2]
    constructor <;> nlinarith
  have p1 := (((hc.smul (mu k w)).add (const_pack F0 _ (2 ^ (Q.sm + 2 + k.t) + 2 ^ (k.t - 1)))).sub (const_pack F0 _ (mu k w * biasS (coefs f w) (biases k))) fun i hi => by
    have h3 := (hZ i hi).1
    rw [hA] at h3
    push_cast
    rw [pow_add _ (Q.sm + 2) k.t]
    linarith).congr (g := fun i => (mu k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t) fun i _ => by
      rw [hA]
      push_cast
      rw [pow_add _ (Q.sm + 2) k.t]
      ring
  have p2 := p1.mask (s := k.t) (m := Q.sm + 3) F0 (fun i hi => (hZ i hi).1) (fun i hi => (hZ i hi).2.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))) (by omega)
    fun i hi => (hZ i hi).2
  have p3 : IsPack Q.F (Q.n / 6 * 6) (rowG Q k (Q.n / 6) (baseQ Q k r) (coefs f w) (mu k w)) _ := (rep_pack (Nat.mul_pos H0 F0) 6).nest p2
  rw [hn] at p3
  refine ⟨fun j => ((mu k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t, p3.congr fun j _ => ?_, fun j _ => ?_⟩
  · beta_reduce
    rw [one_mul, Int.add_mul_ediv_right _ _ (by positivity)]
  · beta_reduce
    have eg : gpart f w (nodeB Q r j) = gpart f w (nodeB Q r (j % (Q.n / 6))) := by
      have : nodeB Q r j = nodeB Q r (j % (Q.n / 6)) + π / 3 * ((j / (Q.n / 6) : ℕ) : ℝ) := by
        have e1 : (Q.nn : ℝ) = Q.mm * (((Q.n / 6 : ℕ) : ℝ) * 6) := by
          have := h.good.nn_eq
          rw [← hn] at this
          exact_mod_cast this
        have e2 : (j : ℝ) = ((Q.n / 6 : ℕ) : ℝ) * ((j / (Q.n / 6) : ℕ) : ℝ) + ((j % (Q.n / 6) : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod j (Q.n / 6)).symm
        have e3 : (0 : ℝ) < Q.nn := by exact_mod_cast h.good.nn_pos
        unfold nodeB
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        nth_rw 1 [e2]
        rw [← sub_eq_iff_eq_add', ← sub_div, div_eq_iff e3.ne', e1]
        ring
      unfold gpart
      rw [this, r_per]
    rw [eg]
    obtain ⟨k1, k2, k3⟩ := key (j % (Q.n / 6)) (Nat.mod_lt _ H0)
    have fe := Tab.floor_err ((mu k w : ℤ) * A (j % (Q.n / 6))) t1
    rw [Int.cast_mul, Int.cast_natCast] at fe
    refine ⟨?_, ?_, k1⟩
    · have h3 := abs_sub_abs_le_abs_sub ((((mu k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t : ℤ) : ℝ) ((mu k w : ℝ) * A (j % (Q.n / 6)) / 2 ^ k.t)
      have h4 : 2 * |((((mu k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t : ℤ) : ℝ)| ≤ 3 * 2 ^ Q.sm := by linarith
      exact_mod_cast h4
    · linarith [(abs_sub_le _ _ _).trans (add_le_add fe k2)]
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S02.PPole
open Real
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
set_option maxRecDepth 100000 in
theorem p_div (A : ℕ) {D : ℕ} (hD : 0 < D) : |(((A + D) / (2 * D) : ℕ) : ℝ) - (A : ℝ) / (2 * (D : ℝ))| ≤ 1 / 2 := by
  have h1 : (2 * D : ℝ) * ((A + D) / (2 * D) : ℕ) + ((A + D) % (2 * D) : ℕ) = A + D := by exact_mod_cast Nat.div_add_mod (A + D) (2 * D)
  have h2 : (((A + D) % (2 * D) : ℕ) : ℝ) < 2 * D := by exact_mod_cast Nat.mod_lt (A + D) (by omega : 0 < 2 * D)
  have h3 : (0 : ℝ) ≤ ((A + D) % (2 * D) : ℕ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) < 2 * D := by exact_mod_cast (by omega : 0 < 2 * D)
  generalize (((A + D) / (2 * D) : ℕ) : ℝ) = q at *
  have a : (A : ℝ) / (2 * D) ≤ q + 1 / 2 := by rw [div_le_iff₀ h4]; linarith
  have b : q - 1 / 2 ≤ (A : ℝ) / (2 * D) := by rw [le_div_iff₀ h4]; linarith
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem p_kk (w : IntWave) : 0 < kk w := Nat.mul_pos (Sound.Bounds.KI_pos _) (Sound.Bounds.KI_pos _)
set_option maxRecDepth 100000 in
theorem p_eq (k : CP) (w : IntWave) (n : ℕ) : poleN k w n =
    (2 * n * 506306251562500 * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm) + 3 * kk w * 2 ^ 180) / (2 * (3 * kk w * 2 ^ 180)) := rfl
set_option maxRecDepth 100000 in
theorem p_D (w : IntWave) : 0 < 3 * kk w * 2 ^ 180 := Nat.mul_pos (Nat.mul_pos (by norm_num) (p_kk w)) (by positivity)
set_option maxRecDepth 100000 in
theorem p_zero (k : CP) (w : IntWave) : poleN k w 0 = 0 := by
  rw [p_eq, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (lt_mul_of_one_lt_left (p_D w) (by norm_num))
set_option maxRecDepth 100000 in
theorem p_N (k : CP) (w : IntWave) (n : ℕ) :
    |(poleN k w n : ℝ) - 2 ^ k.sm * (lam w * n) / (3 * 2 ^ 20) * (7952612221854180428156873215033002147388781540663 * uu)| ≤ 1 / 2 := by
  have h := p_div (2 * n * 506306251562500 * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm)) (p_D w)
  rw [← p_eq] at h
  have hk : (0 : ℝ) < kk w := by exact_mod_cast p_kk w
  have hr : (kk w : ℝ) * (kk w : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  refine (le_of_eq ?_).trans h
  congr 2
  rw [eq_div_iff (by push_cast; positivity), lam, uu, div_eq_mul_inv _ (kk w : ℝ)]
  push_cast
  linear_combination (2 * n * 506306251562500 * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm)) * hr
set_option maxRecDepth 100000 in
theorem p_pi : |7952612221854180428156873215033002147388781540663 * uu - π * √3| ≤ π * √3 / 2 ^ 64 := by
  have h1 := pi_sqrt3_hi
  have h2 := pi_sqrt3_lo
  have h3 := uu_pos
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem p_pos {k : CP} (hsm : k.sm ≤ 62) (w : IntWave) (n : ℕ) (h : lam w * n * (π / √3) / 2 ^ 20 ≤ 1 / 2) :
    |(poleN k w n : ℝ) - 2 ^ k.sm * (lam w * n * (π / √3) / 2 ^ 20)| ≤ 1 := by
  have hN := p_N k w n
  have hP := p_pi
  have hY : 0 ≤ π * √3 := by positivity
  have l0 : 0 ≤ lam w := by unfold lam; positivity
  have M1 : (2 : ℝ) ^ k.sm ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) hsm
  rw [w_pi] at h ⊢
  generalize 7952612221854180428156873215033002147388781540663 * uu = P at *
  generalize π * √3 = Y at *
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ k.sm * (lam w * n) / (3 * 2 ^ 20) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have b : 2 ^ k.sm * (lam w * n * (Y / 3) / 2 ^ 20) = T * Y := by rw [hT]; ring
  have c : T * Y ≤ 2 ^ 62 * (1 / 2) := by rw [← b]; exact mul_le_mul M1 h (by positivity) (by positivity)
  have d := mul_le_mul_of_nonneg_left hP T0
  rw [← hT] at hN
  rw [b, show (poleN k w n : ℝ) - T * Y = (poleN k w n - T * P) + T * (P - Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg T0]
  linarith
set_option maxRecDepth 100000 in
theorem p_dig {k : CP} (hsm : k.sm ≤ 62) (w : IntWave) (z : ℤ) (h : |lam w * z * (π / √3) / 2 ^ 20| ≤ 1 / 2) :
    ∃ v : ℤ, ((Nat.sub (Nat.add (Nat.pow 2 k.sm) (poleN k w (Int.toNat z))) (poleN k w (Int.toNat (Int.neg z))) : ℕ) : ℤ) = v + 2 ^ k.sm ∧
      |(v : ℝ) - 2 ^ k.sm * (lam w * z * (π / √3) / 2 ^ 20)| ≤ 1 := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [Int.toNat_natCast, show Int.toNat (Int.neg (n : ℤ)) = 0 by show (-(n : ℤ)).toNat = 0; omega, p_zero]
    refine ⟨poleN k w n, ?_, ?_⟩
    · show ((2 ^ k.sm + poleN k w n : ℕ) : ℤ) = _
      push_cast; ring
    · simp only [Int.cast_natCast] at h ⊢
      exact p_pos hsm w n ((le_abs_self _).trans h)
  · rw [show Int.toNat (-(n : ℤ)) = 0 by omega, show Int.toNat (Int.neg (-(n : ℤ))) = n by show (-(-(n : ℤ))).toNat = n; omega, p_zero]
    simp only [Int.cast_neg, Int.cast_natCast] at h ⊢
    have e : lam w * -(n : ℝ) * (π / √3) / 2 ^ 20 = -(lam w * n * (π / √3) / 2 ^ 20) := by ring
    rw [e, abs_neg] at h
    have h1 := (le_abs_self _).trans h
    have p := p_pos hsm w n h1
    have le : poleN k w n ≤ 2 ^ k.sm := by
      have h2 := (abs_le.1 p).2
      have M0 : (0 : ℝ) < 2 ^ k.sm := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 M0.le
      have h4 : (poleN k w n : ℝ) < 2 ^ k.sm + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    refine ⟨-(poleN k w n : ℤ), ?_, ?_⟩
    · show ((2 ^ k.sm + 0 - poleN k w n : ℕ) : ℤ) = _
      rw [Nat.add_zero, Nat.cast_sub le]
      push_cast; ring
    · rw [e]
      refine (le_of_eq ?_).trans p
      rw [← abs_neg]
      congr 1
      push_cast; ring
set_option maxRecDepth 100000 in
theorem p_six {F h : ℕ} (hh : 0 < h) (G : ℤ → ℕ) (w : IntWave) (u : ℕ → ℤ) (hu : ∀ a < 6, (G ((jas w).getD a 0) : ℤ) = u a) :
    IsPack F (h * 6) (catL (Nat.mul F h) (mapL G (jas w))) (fun j => if j % h = 0 then u (j / h) else 0) := by
  refine catL_pack (w := F) (c := h) (f := fun j : ℕ => if j % h = 0 then u (j / h) else 0) (mapL G (jas w)) fun z hz => ?_
  change z < 6 at hz
  have g : (mapL G (jas w)).getD z 0 = G ((jas w).getD z 0) := by interval_cases z <;> rfl
  rw [g]
  have h1 : IsPack F h (G ((jas w).getD z 0)) (fun t => if t = 0 then (G ((jas w).getD z 0) : ℤ) else 0) := by simp [IsPack, hh]
  refine h1.congr fun t ht => ?_
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mul_add_div hh, Nat.div_eq_of_lt ht, Nat.add_zero, hu z hz]
set_option maxRecDepth 100000 in
theorem poleR_spec {k : CP} {h : ℕ} (hh : 0 < h) (hF : 0 < k.F) (hsm : k.sm ≤ 62) {w : IntWave} (hw : WOK w) {x : ℤ} (hx : ∀ a < 6, |poleV w x a| ≤ 1 / 2) :
    ∃ v : ℕ → ℤ, IsPack k.F (h * 6) (poleR k h w x) (fun j => if j % h = 0 then v (j / h) + 2 ^ k.sm else 0) ∧ ∀ a < 6, |(v a : ℝ) - 2 ^ k.sm * poleV w x a| ≤ 1 := by
  have e : ∀ a, poleV w x a = lam w * (Int.mul x ((jas w).getD a 0) : ℤ) * (π / √3) / 2 ^ 20 := fun a => by
    rw [poleV, show Int.mul x ((jas w).getD a 0) = x * (jas w).getD a 0 from rfl, Int.cast_mul]
    ring
  have H := fun (a : ℕ) (ha : a < 6) => p_dig hsm w (Int.mul x ((jas w).getD a 0)) (by rw [← e]; exact hx a ha)
  choose! v hv using H
  exact ⟨v, p_six hh _ w (fun a => v a + 2 ^ k.sm) fun a ha => (hv a ha).1, fun a ha => by rw [e]; exact (hv a ha).2⟩
end E99Hoop.Slim.S02
end

section -- E99Hoop.Frame
open scoped EuclideanGeometry
namespace Erdos99Lean
theorem erdos_99_of_theorem01
    (h : ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ A : Finset R2d, A.card = n →
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
      (∀ B : Finset R2d, B.card = n → (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) →
        Metric.diam (A : Set R2d) ≤ Metric.diam (B : Set R2d)) → HasUnitTriangle A) :
    Erdos99.erdos_99_prop := by
  obtain ⟨n₂, h⟩ := h
  rw [erdos_99_iff_isOptimal]
  filter_upwards [Filter.eventually_ge_atTop n₂] with n hn A hA
  exact h n hn A hA.1 (fun p hp q hq hpq => hA.2.1.1 p hp q hq hpq)
    (fun B hB hsep => hA.diam_le_of_separated hB hsep)
def IsBareHoop (A : Finset R2d) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) ∧
  ∃ k : ℕ, 3 ≤ k ∧ ∃ v : ZMod k → R2d, Function.Injective v ∧ (∀ i, v i ∈ A) ∧
    (∀ i, dist (v i) (v (i + 1)) = 1) ∧
    (∀ i, ∀ p ∈ A, p ≠ v i → p ≠ v (i + 1) →
      0 < (v (i + 1) 0 - v i 0) * (p 1 - v i 1) - (v (i + 1) 1 - v i 1) * (p 0 - v i 0)) ∧
    (∀ i, ∃ p ∈ A, dist (v i) p = Metric.diam (A : Set R2d)) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∃ i, (p = v i ∧ q = v (i + 1)) ∨ (q = v i ∧ p = v (i + 1)))
theorem erdos_99_of_halves
    (h1 : ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ A : Finset R2d, IsLexMinimalOptimum n A → IsBareHoop A)
    (h2 : ∃ D₀ : ℝ, ∀ (n : ℕ) (A : Finset R2d), IsMinimalOptimum n A → IsBareHoop A →
      Metric.diam (A : Set R2d) < D₀) :
    Erdos99.erdos_99_prop := by
  obtain ⟨n₁, h1⟩ := h1
  obtain ⟨D₀, h2⟩ := h2
  rw [erdos_99_iff_isOptimal]
  have hD : ∀ᶠ n : ℕ in Filter.atTop, D₀ + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
    have hc : (0 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by positivity
    have ht : Filter.Tendsto (fun n : ℕ => 2 * Real.sqrt 3 * (n : ℝ) / Real.pi) Filter.atTop Filter.atTop := by
      refine ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc).congr (fun n => ?_)
      ring
    exact (Real.tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (D₀ + 2)
  filter_upwards [Filter.eventually_ge_atTop n₁, hD] with n hn hDn A hA
  by_contra htri
  obtain ⟨B, hB⟩ := exists_isLexMinimalOptimum n ⟨A, hA, htri⟩
  have h3 := h2 n B hB.isMinimalOptimum (h1 n hn B hB)
  have h4 := hB.isMinimalOptimum.isOptimal.sqrt_sub_two_le_diam
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.RowCount
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem IsLexMinimalOptimum.skeleton_rowCount {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) :
    2 * (E99.Skeleton.skeleton A).card ≤
      (Erdos99.unitEdges (E99.Skeleton.skeleton A)).card +
        (Erdos99.diamPairs (E99.Skeleton.skeleton A)).card + 2 :=
  E99.SkeletonMain.skeleton_rowCount (n := n) (A := A)
    ((isLexMinimalOptimum_iff_isContactMinimal n A).1 hA :
      E99.ContactMinimal.IsContactMinimal n A) hn
noncomputable def diamEdges (A : Finset R2d) : Finset (Sym2 R2d) :=
  (diamPairs A).image (fun z => s(z.1, z.2))
theorem mk_mem_diamEdges (A : Finset R2d) (p q : R2d) :
    s(p, q) ∈ diamEdges A ↔ p ∈ A ∧ q ∈ A ∧ dist p q = Metric.diam (A : Set R2d) := by
  unfold diamEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzpq⟩
    have hz' := (mem_diamPairs A z.1 z.2).1 hz
    rcases Sym2.eq_iff.mp hzpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact hz'
    · rw [← h1, ← h2]
      exact ⟨hz'.2.1, hz'.1, by rw [dist_comm]; exact hz'.2.2⟩
  · intro h
    exact ⟨(p, q), (mem_diamPairs A p q).2 h, rfl⟩
theorem mk_mem_factory_diamPairs (X : Finset R2d) (p q : R2d) :
    s(p, q) ∈ Erdos99.diamPairs X ↔
      p ∈ X ∧ q ∈ X ∧ p ≠ q ∧ dist p q = Metric.diam (X : Set R2d) := by
  unfold Erdos99.diamPairs Erdos99.diam
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzpq⟩
    obtain ⟨hz1, hz2, hz3⟩ := Finset.mem_filter.1 hz
    obtain ⟨hz4, hz5⟩ := Finset.mem_product.1 hz1
    rcases Sym2.eq_iff.mp hzpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact ⟨hz4, hz5, hz2, hz3⟩
    · rw [← h1, ← h2]
      exact ⟨hz5, hz4, fun h => hz2 h.symm, by rw [dist_comm]; exact hz3⟩
  · rintro ⟨hp, hq, hne, hd⟩
    exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hne, hd⟩, rfl⟩
theorem factory_unitEdges_core (A : Finset R2d) : Erdos99.unitEdges (core A) = unitEdges A := by
  rw [← unitEdges_eq_factory]
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mk_mem_unitEdges, mk_mem_unitEdges, mem_core, mem_core]
    constructor
    · rintro ⟨⟨hp, -⟩, ⟨hq, -⟩, hd⟩
      exact ⟨hp, hq, hd⟩
    · rintro ⟨hp, hq, hd⟩
      exact ⟨⟨hp, q, hq, hd⟩, ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩, hd⟩
theorem diam_core {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    Metric.diam (core A : Set R2d) = Metric.diam (A : Set R2d) := by
  apply le_antisymm
  · exact Metric.diam_mono (Finset.coe_subset.2 (core_subset A)) A.finite_toSet.isBounded
  · obtain ⟨p0, hp0, -⟩ := hA.1.1.2.1.2
    obtain ⟨p, hp, q, hq, hd⟩ := exists_dist_eq_diam A ⟨p0, hp0⟩
    have hsub := diamPoints_subset_core n A hA
    have hpC : p ∈ core A := hsub ((mem_diamPoints A p).2 ⟨hp, q, hq, hd⟩)
    have hqC : q ∈ core A :=
      hsub ((mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩)
    rw [← hd]
    exact dist_le_diam (core A) p q hpC hqC
theorem factory_diamPairs_core {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    Erdos99.diamPairs (core A) = diamEdges A := by
  have hsub := diamPoints_subset_core n A hA
  have hD : 1 ≤ Metric.diam (A : Set R2d) := one_le_diam A hA.1.1.2.1
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mk_mem_factory_diamPairs, mk_mem_diamEdges, diam_core hA]
    constructor
    · rintro ⟨hp, hq, -, hd⟩
      exact ⟨core_subset A hp, core_subset A hq, hd⟩
    · rintro ⟨hp, hq, hd⟩
      refine ⟨hsub ((mem_diamPoints A p).2 ⟨hp, q, hq, hd⟩),
        hsub ((mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩), ?_, hd⟩
      intro hpq
      rw [hpq, dist_self] at hd
      linarith
theorem edgesWithin_core (A : Finset R2d) : edgesWithin A (core A) = unitEdges A := by
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mk_mem_edgesWithin, mk_mem_unitEdges, mem_core, mem_core]
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, ⟨h.1, q, h.2.1, h.2.2⟩, ⟨h.2.1, p, h.1, by rw [dist_comm]; exact h.2.2⟩⟩
theorem numUnitPairs_eq_two_mul (A : Finset R2d) : numUnitPairs A = 2 * (unitEdges A).card := by
  have h := card_pairsWithin A A
  have h1 : pairsWithin A A = unitPairs A := by
    unfold pairsWithin
    exact Finset.filter_true_of_mem (fun z hz =>
      ⟨((mem_unitPairs A z.1 z.2).1 hz).1, ((mem_unitPairs A z.1 z.2).1 hz).2.1⟩)
  have h2 : edgesWithin A A = unitEdges A := by
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      rw [mk_mem_edgesWithin, mk_mem_unitEdges]
      exact ⟨fun h => h.1, fun h => ⟨h, h.1, h.2.1⟩⟩
  rw [h1, h2] at h
  exact h
theorem numDiamPairs_eq_two_mul (A : Finset R2d) (hD : 0 < Metric.diam (A : Set R2d)) :
    numDiamPairs A = 2 * (diamEdges A).card := by
  have hmaps : ∀ z ∈ diamPairs A, s(z.1, z.2) ∈ diamEdges A := by
    intro z hz
    exact (mk_mem_diamEdges A z.1 z.2).2 ((mem_diamPairs A z.1 z.2).1 hz)
  have hcount := Finset.card_eq_sum_card_fiberwise
    (f := fun z : R2d × R2d => s(z.1, z.2)) (s := diamPairs A) (t := diamEdges A) hmaps
  unfold numDiamPairs
  rw [hcount, Finset.sum_const_nat (m := 2), mul_comm]
  intro e he
  induction e using Sym2.ind with
  | _ p q =>
    obtain ⟨hp, hq, hd⟩ := (mk_mem_diamEdges A p q).1 he
    have hne : p ≠ q := by
      intro hEq
      rw [hEq, dist_self] at hd
      linarith
    rw [Finset.card_eq_two]
    refine ⟨(p, q), (q, p), fun hEq => hne (Prod.mk.inj hEq).1, ?_⟩
    ext z
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hz⟩
      have hz' : s(z.1, z.2) = s(p, q) := hz
      rcases Sym2.eq_iff.mp hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    · rintro (hz | hz)
      · rw [hz]
        exact ⟨(mem_diamPairs A p q).2 ⟨hp, hq, hd⟩, rfl⟩
      · rw [hz]
        exact ⟨(mem_diamPairs A q p).2 ⟨hq, hp, by rw [dist_comm]; exact hd⟩, Sym2.eq_swap⟩
theorem IsLexMinimalOptimum.rowCount {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (hn : 3 ≤ n) : 2 * (core A).card ≤ (unitEdges A).card + (diamEdges A).card + 2 := by
  have h := hA.skeleton_rowCount hn
  rw [← core_eq_skeleton, factory_unitEdges_core, factory_diamPairs_core hA] at h
  exact h
theorem IsLexMinimalOptimum.rowCount_all {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) :
    2 * (core A).card ≤ (unitEdges A).card + (diamEdges A).card + 2 := by
  by_cases hn : 3 ≤ n
  · exact hA.rowCount hn
  · have hc : A.card = n := hA.1.1.1
    have h1 : (core A).card ≤ A.card := card_core_le A
    obtain ⟨p, hp, q, hq, hd⟩ := hA.1.1.2.1.2
    have hU : 0 < (unitEdges A).card :=
      Finset.card_pos.2 ⟨s(p, q), (mk_mem_unitEdges A p q).2 ⟨hp, hq, hd⟩⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam A ⟨p, hp⟩
    have hΔ : 0 < (diamEdges A).card :=
      Finset.card_pos.2 ⟨s(x, y), (mk_mem_diamEdges A x y).2 ⟨hx, hy, hxy⟩⟩
    omega
theorem IsLexMinimalOptimum.rowCount_ordered {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) :
    4 * (core A).card ≤ numUnitPairs A + numDiamPairs A + 4 := by
  have h := hA.rowCount_all
  have h1 := numUnitPairs_eq_two_mul A
  have h2 := numDiamPairs_eq_two_mul A (lt_of_lt_of_le one_pos (one_le_diam A hA.1.1.2.1))
  omega
theorem core_euler_sides {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) :
    2 * ((unitEdges A).card : ℤ) + 4 * (numUnitComps (core A) : ℤ) + (ellOut (core A) : ℤ) +
      excessB (core A) ≤ 4 * ((core A).card : ℤ) := by
  have hSA : core A ⊆ A := core_subset A
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hSA
  have hFs : ∀ f ∈ boundedFaces (core A),
      f ∈ unitFaces (core A) ∧ f ≠ outerFace (core A) := by
    intro f hf
    have hf' := (mem_boundedFaces (core A) hS f).1 hf
    exact ⟨hf'.1, fun h => (outerFace_spec (core A) hS).2 (h ▸ hf'.2)⟩
  have h := plane_unit_count_sides (Erdos99.cVerts (core A)) (Erdos99.cVerts_sep hS)
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hSA)) (outerFace (core A))
    (outerFace_spec (core A) hS).1 (boundedFaces (core A)) hFs
  have hE : ((EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card : ℤ) =
      (edgesWithin A (core A)).card := by
    exact_mod_cast card_cUnitEdges_eq_edgesWithin A (core A) hSA
  have hV : ((Erdos99.cVerts (core A)).card : ℤ) = (core A).card := by
    exact_mod_cast cVerts_card (core A)
  rw [hE, hV, edgesWithin_core] at h
  exact h
theorem IsLexMinimalOptimum.comps_ellOut_add_excessB_le {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) :
    4 * (numUnitComps (core A) : ℤ) + (ellOut (core A) : ℤ) + excessB (core A) ≤
      2 * ((diamEdges A).card : ℤ) + 4 := by
  have h1 := core_euler_sides hA.1.1.sep hA.1.2.1
  have h2 : (2 : ℤ) * ((core A).card : ℤ) ≤
      ((unitEdges A).card : ℤ) + ((diamEdges A).card : ℤ) + 2 := by
    exact_mod_cast hA.rowCount_all
  linarith
theorem IsLexMinimalOptimum.ellOut_add_excessB_le {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) :
    (ellOut (core A) : ℤ) + excessB (core A) ≤ 2 * ((diamEdges A).card : ℤ) := by
  have h := hA.comps_ellOut_add_excessB_le
  have hc : (1 : ℤ) ≤ numUnitComps (core A) := by
    exact_mod_cast numUnitComps_pos (core_nonempty A hA.1.1.2.1)
  linarith
theorem IsLexMinimalOptimum.ellOut_add_excessB_le_numDiamPairs {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) :
    (ellOut (core A) : ℤ) + excessB (core A) ≤ (numDiamPairs A : ℤ) := by
  have h := hA.ellOut_add_excessB_le
  have h2 : (numDiamPairs A : ℤ) = 2 * ((diamEdges A).card : ℤ) := by
    exact_mod_cast numDiamPairs_eq_two_mul A
      (lt_of_lt_of_le one_pos (one_le_diam A hA.1.1.2.1))
  linarith
theorem IsLexMinimalOptimum.ellOut_le {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    ellOut (core A) ≤ 2 * (diamEdges A).card := by
  have h := hA.ellOut_add_excessB_le
  have hB := excessB_nonneg hA.1.1.sep hA.1.2.1 (core_subset A)
  have h3 : (ellOut (core A) : ℤ) ≤ 2 * ((diamEdges A).card : ℤ) := by linarith
  exact_mod_cast h3
theorem IsLexMinimalOptimum.diam_le_card_diamEdges {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) :
    Metric.diam (A : Set R2d) ≤ ((diamEdges A).card : ℝ) := by
  have h1 := hA.two_mul_diam_le_ellOut
  have h2 : (ellOut (core A) : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) := by
    exact_mod_cast hA.ellOut_le
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.PocketApex
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem same_side_aux {x1 y1 x2 y2 M : ℝ} (hM : 0 < M) (h2 : (x1 - M) ^ 2 + y1 ^ 2 ≤ M ^ 2)
    (h3 : x2 ^ 2 + y2 ^ 2 ≤ M ^ 2) (hcd : (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = M ^ 2)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hx : x1 ≤ x2) : False := by
  have hx1 : 0 ≤ x1 := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hM h, sq_nonneg x1, sq_nonneg y1]
  have hx2 : x2 ≤ M := by
    by_contra h
    push Not at h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < x2 + M), sq_nonneg y2]
  rcases le_total y1 y2 with h | h
  · nlinarith [mul_pos hy1 (by linarith : 0 < 2 * y2 - y1), mul_nonneg hx1 (by linarith : 0 ≤ 2 * x2 - x1)]
  · nlinarith [mul_pos hy2 (by linarith : 0 < 2 * y1 - y2),
      mul_nonneg (by linarith : 0 ≤ M - x2) (by linarith : 0 ≤ x2 - x1 + (M - x1))]
theorem same_side_false {x1 y1 x2 y2 M : ℝ} (hM : 0 < M)
    (h1 : x1 ^ 2 + y1 ^ 2 ≤ M ^ 2) (h2 : (x1 - M) ^ 2 + y1 ^ 2 ≤ M ^ 2)
    (h3 : x2 ^ 2 + y2 ^ 2 ≤ M ^ 2) (h4 : (x2 - M) ^ 2 + y2 ^ 2 ≤ M ^ 2)
    (hcd : (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = M ^ 2) (hy : 0 < y1 * y2) : False := by
  have key : ∀ u1 u2 : ℝ, x1 ^ 2 + u1 ^ 2 ≤ M ^ 2 → (x1 - M) ^ 2 + u1 ^ 2 ≤ M ^ 2 →
      x2 ^ 2 + u2 ^ 2 ≤ M ^ 2 → (x2 - M) ^ 2 + u2 ^ 2 ≤ M ^ 2 →
      (x2 - x1) ^ 2 + (u2 - u1) ^ 2 = M ^ 2 → 0 < u1 → 0 < u2 → False := by
    intro u1 u2 k1 k2 k3 k4 kcd hu1 hu2
    rcases le_total x1 x2 with hx | hx
    · exact same_side_aux hM k2 k3 kcd hu1 hu2 hx
    · exact same_side_aux hM k4 k1 (by rw [← kcd]; ring) hu2 hu1 hx
  rcases lt_trichotomy y1 0 with h | h | h
  · have hy2 : y2 < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonpos_iff.2 (Or.inr ⟨h.le, hc⟩)]
    exact key (-y1) (-y2) (by rw [neg_sq]; exact h1) (by rw [neg_sq]; exact h2) (by rw [neg_sq]; exact h3)
      (by rw [neg_sq]; exact h4) (by rw [← hcd]; ring) (by linarith) (by linarith)
  · rw [h, zero_mul] at hy
    exact lt_irrefl 0 hy
  · have hy2 : 0 < y2 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonpos_iff.2 (Or.inl ⟨h.le, hc⟩)]
    exact key y1 y2 h1 h2 h3 h4 hcd h hy2
theorem coord_bounds {x y M : ℝ} (hM : 0 < M) (h1 : x ^ 2 + y ^ 2 ≤ M ^ 2) (h2 : (x - M) ^ 2 + y ^ 2 ≤ M ^ 2) :
    0 ≤ x ∧ x ≤ M := by
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hM h, sq_nonneg x, sq_nonneg y]
  · by_contra h
    push Not at h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < x + M), sq_nonneg y]
theorem exists_root_of_mul_nonpos {s t : ℝ} (h : s * t ≤ 0) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (1 - l) * s + l * t = 0 := by
  by_cases hst : s = t
  · subst hst
    have hs : s = 0 := by nlinarith [sq_nonneg s]
    exact ⟨0, le_refl 0, zero_le_one, by rw [hs]; ring⟩
  · have hne : s - t ≠ 0 := sub_ne_zero.2 hst
    have hpos : 0 < (s - t) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have hl : (s * s - s * t) / (s - t) ^ 2 * (s - t) ^ 2 = s * s - s * t := div_mul_cancel₀ _ hpos.ne'
    refine ⟨(s * s - s * t) / (s - t) ^ 2, div_nonneg (by nlinarith) hpos.le, (div_le_one hpos).2 (by nlinarith), ?_⟩
    have h0 : ((1 - (s * s - s * t) / (s - t) ^ 2) * s + (s * s - s * t) / (s - t) ^ 2 * t) * (s - t) ^ 2 = 0 := by
      linear_combination (t - s) * hl
    exact (mul_eq_zero.1 h0).resolve_right hpos.ne'
theorem det2_eq_zero_of_mem_segment {x y z : R2d} (hz : z ∈ segment ℝ x y) :
    Erdos99.det2 (y - x) (z - x) = 0 := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  obtain rfl : s = 1 - t := by linarith
  simp only [det2_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
theorem dist_lt_of_mem_openSegment {p x y q : R2d} {D : ℝ} (hx : dist p x ≤ D) (hy : dist p y ≤ D)
    (hxy : x ≠ y) (hq : q ∈ openSegment ℝ x y) : dist p q < D := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  obtain rfl : t = 1 - s := by linarith
  have hD : 0 ≤ D := le_trans dist_nonneg hx
  have key : dist p (s • x + (1 - s) • y) ^ 2 =
      s * dist p x ^ 2 + (1 - s) * dist p y ^ 2 - s * (1 - s) * dist x y ^ 2 := by
    rw [Erdos99.dist_sq_coord, Erdos99.dist_sq_coord, Erdos99.dist_sq_coord, Erdos99.dist_sq_coord]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hx2 : dist p x ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
  have hy2 : dist p y ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
  have hxy2 : 0 < dist x y ^ 2 := pow_pos (dist_pos.2 hxy) 2
  have h1 := mul_le_mul_of_nonneg_left hx2 hs.le
  have h2 := mul_le_mul_of_nonneg_left hy2 ht.le
  have h3 := mul_pos (mul_pos hs ht) hxy2
  have hlt : dist p (s • x + (1 - s) • y) ^ 2 < D ^ 2 := by
    rw [key]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hD hlt
theorem segments_meet {a b c d : R2d} {L : ℝ} (hL : 0 < L) (hab : dist a b = L) (hcd : dist c d = L)
    (hac : dist a c ≤ L) (had : dist a d ≤ L) (hbc : dist b c ≤ L) (hbd : dist b d ≤ L) :
    ∃ z, z ∈ segment ℝ a b ∧ z ∈ segment ℝ c d := by
  obtain ⟨X, hX⟩ : ∃ X : R2d → ℝ, ∀ x, X x = Erdos99.det2 (x - a) (rot90 (b - a)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : R2d → ℝ, ∀ x, Y x = Erdos99.det2 (b - a) (x - a) := ⟨_, fun _ => rfl⟩
  have hLL : L ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    rw [← hab, Erdos99.dist_sq_coord]
  have I1 : ∀ x, X x ^ 2 + Y x ^ 2 = L ^ 2 * dist a x ^ 2 := by
    intro x
    rw [hX, hY, hLL, Erdos99.dist_sq_coord]
    simp only [det2_eq, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]
    ring
  have I2 : ∀ x, (X x - L ^ 2) ^ 2 + Y x ^ 2 = L ^ 2 * dist b x ^ 2 := by
    intro x
    rw [hX, hY, hLL, Erdos99.dist_sq_coord]
    simp only [det2_eq, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]
    ring
  have I3 : (X d - X c) ^ 2 + (Y d - Y c) ^ 2 = L ^ 2 * dist c d ^ 2 := by
    rw [hX, hX, hY, hY, hLL, Erdos99.dist_sq_coord]
    simp only [det2_eq, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply]
    ring
  have hle : ∀ p q : R2d, dist p q ≤ L → L ^ 2 * dist p q ^ 2 ≤ (L ^ 2) ^ 2 := by
    intro p q hpq
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hpq 2) (sq_nonneg L)
    rw [show (L ^ 2) ^ 2 = L ^ 2 * L ^ 2 by ring]
    exact h
  have hM : 0 < L ^ 2 := pow_pos hL 2
  have c1 : X c ^ 2 + Y c ^ 2 ≤ (L ^ 2) ^ 2 := by rw [I1]; exact hle a c hac
  have c2 : (X c - L ^ 2) ^ 2 + Y c ^ 2 ≤ (L ^ 2) ^ 2 := by rw [I2]; exact hle b c hbc
  have d1 : X d ^ 2 + Y d ^ 2 ≤ (L ^ 2) ^ 2 := by rw [I1]; exact hle a d had
  have d2 : (X d - L ^ 2) ^ 2 + Y d ^ 2 ≤ (L ^ 2) ^ 2 := by rw [I2]; exact hle b d hbd
  have cd : (X d - X c) ^ 2 + (Y d - Y c) ^ 2 = (L ^ 2) ^ 2 := by rw [I3, hcd]; ring
  rcases le_or_gt (Y c * Y d) 0 with hsign | hsign
  ·
    obtain ⟨l, hl0, hl1, hl⟩ := exists_root_of_mul_nonpos hsign
    obtain ⟨hXc0, hXc1⟩ := coord_bounds hM c1 c2
    obtain ⟨hXd0, hXd1⟩ := coord_bounds hM d1 d2
    obtain ⟨z, hz⟩ : ∃ z : R2d, z = (1 - l) • c + l • d := ⟨_, rfl⟩
    have hYz : Y z = (1 - l) * Y c + l * Y d := by
      rw [hY, hY, hY, hz]
      simp only [det2_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hXz : X z = (1 - l) * X c + l * X d := by
      rw [hX, hX, hX, hz]
      simp only [det2_eq, rot90_apply_zero, rot90_apply_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have hXz0 : 0 ≤ X z := by
      rw [hXz]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hl1) hXc0) (mul_nonneg hl0 hXd0)
    have hXz1 : X z ≤ L ^ 2 := by
      rw [hXz]
      have k1 := mul_le_mul_of_nonneg_left hXc1 (sub_nonneg.2 hl1)
      have k2 := mul_le_mul_of_nonneg_left hXd1 hl0
      have k3 : (1 - l) * L ^ 2 + l * L ^ 2 = L ^ 2 := by ring
      linarith
    have hJ : Erdos99.det2 (b - a) (rot90 (b - a)) = L ^ 2 := by
      rw [hLL, det2_eq, rot90_apply_zero, rot90_apply_one]
      simp only [PiLp.sub_apply]
      ring
    have hcr := det2_cramer (b - a) (rot90 (b - a)) (z - a)
    have hXz' : Erdos99.det2 (z - a) (rot90 (b - a)) = X z := (hX z).symm
    have hYz' : Erdos99.det2 (b - a) (z - a) = Y z := (hY z).symm
    rw [hJ, hXz', hYz', hYz, hl, zero_smul, add_zero] at hcr
    have hza : z - a = (X z / L ^ 2) • (b - a) := by
      rw [← inv_smul_smul₀ hM.ne' (z - a), hcr, smul_smul, div_eq_inv_mul]
    refine ⟨z, ⟨1 - X z / L ^ 2, X z / L ^ 2, ?_, div_nonneg hXz0 hM.le, by ring, ?_⟩,
      ⟨1 - l, l, by linarith, hl0, by ring, hz.symm⟩⟩
    · rw [sub_nonneg, div_le_one hM]
      exact hXz1
    · have e3 : (1 - X z / L ^ 2) • a + (X z / L ^ 2) • b = a + (X z / L ^ 2) • (b - a) := by module
      rw [e3, ← hza]
      abel
  ·
    exact (same_side_false hM c1 c2 d1 d2 cd hsign).elim
theorem IsLexMinimalOptimum.b3d {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : R2d} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set R2d)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set R2d)) (hθwp : ∠ v w wp = θp) :
    ∃ z, z ∈ segment ℝ v wm ∧ z ∈ segment ℝ w wp ∧
      Erdos99.det2 (wm - v) (wp - w) ≠ 0 ∧
      (∀ y, Erdos99.det2 (wm - v) (y - v) = 0 → Erdos99.det2 (wp - w) (y - w) = 0 → y = z) ∧
      (wm = wp → z = wm) ∧
      (wm ≠ wp → z ∈ openSegment ℝ v wm ∧ z ∈ openSegment ℝ w wp) := by
  obtain ⟨⟨hθm0, hθm1⟩, ⟨hθp0, hθp1⟩, -, hHm, hHp, -⟩ :=
    h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hmin : IsMinimalOptimum n A := h.1
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le zero_lt_one (one_le_diam A hmin.1.2.1)
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hdl : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Metric.diam (A : Set R2d) := fun p hp q hq => dist_le_diam A p q hp hq
  obtain ⟨z, hz1, hz2⟩ := segments_meet hD hvwm hwwp (hdl v hvA w hwA) (hdl v hvA wp hwp) (hdl wm hwm w hwA)
    (hdl wm hwm wp hwp)
  have hang : ∀ a b x : R2d, ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro a b x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have hsC := (h.isCcwHullSide_core_iff_edgeT v w).2 hs
  have hwmC : wm ∈ core A :=
    diamPoints_subset_core n A h ((mem_diamPoints A wm).2 ⟨hwm, v, hvA, by rw [dist_comm]; exact hvwm⟩)
  have hwpC : wp ∈ core A :=
    diamPoints_subset_core n A h ((mem_diamPoints A wp).2 ⟨hwp, w, hwA, by rw [dist_comm]; exact hwwp⟩)
  have hwm_side : 0 ≤ 1 * Erdos99.det2 (w - v) (wm - v) := by
    rw [one_mul]
    exact hsC.2.2.2 wm hwmC
  have hwp_side : 0 ≤ -1 * Erdos99.det2 (v - w) (wp - w) := by
    have e : -1 * Erdos99.det2 (v - w) (wp - w) = Erdos99.det2 (w - v) (wp - v) := by
      simp only [det2_eq, PiLp.sub_apply]
      ring
    rw [e]
    exact hsC.2.2.2 wp hwpC
  have hcm := (cos_sin_of_det2 (Or.inl rfl) hwm_side).1
  have hcp := (cos_sin_of_det2 (Or.inr rfl) hwp_side).1
  rw [← hang, hθwm] at hcm
  rw [← hang, hθwp] at hcp
  have hcosm : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθm1⟩
  have hcosp : 0 < Real.cos θp := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθp1⟩
  have hwmv : wm ≠ v := by
    intro e
    rw [e, dist_self] at hvwm
    linarith
  have hwpw : wp ≠ w := by
    intro e
    rw [e, dist_self] at hwwp
    linarith
  have hvw : v ≠ w := hs.2.2.1
  have hue : 0 < inner ℝ (wm - v) (w - v) := by
    rw [hcm]
    exact mul_pos (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hwmv)) (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hvw))))
      hcosm
  have hpe : inner ℝ (wp - w) (w - v) < 0 := by
    have e : inner ℝ (wp - w) (w - v) = -inner ℝ (wp - w) (v - w) := by
      rw [← inner_neg_right, neg_sub]
    rw [e, hcp]
    have := mul_pos (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hwpw)) (norm_pos_iff.2 (sub_ne_zero.2 hvw))) hcosp
    linarith
  have hnp : Erdos99.det2 (wm - v) (wp - w) ≠ 0 := by
    intro h0
    have key : Erdos99.det2 (wm - v) (w - v) * inner ℝ (wp - w) (w - v) -
        Erdos99.det2 (wp - w) (w - v) * inner ℝ (wm - v) (w - v) =
        Erdos99.det2 (wm - v) (wp - w) * inner ℝ (w - v) (w - v) := by
      simp only [det2_eq, E99.Skeleton.inner_eq_coord]
      ring
    rw [h0, zero_mul] at key
    have e : Erdos99.det2 (wp - w) (w - v) = -Erdos99.det2 (wp - w) (v - w) := by
      simp only [det2_eq, PiLp.sub_apply]
      ring
    rw [e] at key
    have k1 := mul_pos_of_neg_of_neg hHm hpe
    have k2 := mul_pos hHp hue
    nlinarith [k1, k2]
  have hzm := det2_eq_zero_of_mem_segment hz1
  have hzp := det2_eq_zero_of_mem_segment hz2
  have huniq : ∀ y, Erdos99.det2 (wm - v) (y - v) = 0 → Erdos99.det2 (wp - w) (y - w) = 0 → y = z := by
    intro y hy1 hy2
    have e1 : Erdos99.det2 (wm - v) (y - z) = 0 := by
      have : Erdos99.det2 (wm - v) (y - z) = Erdos99.det2 (wm - v) (y - v) - Erdos99.det2 (wm - v) (z - v) := by
        simp only [det2_eq, PiLp.sub_apply]
        ring
      rw [this, hy1, hzm, sub_zero]
    have e2 : Erdos99.det2 (y - z) (wp - w) = 0 := by
      have : Erdos99.det2 (y - z) (wp - w) =
          -(Erdos99.det2 (wp - w) (y - w) - Erdos99.det2 (wp - w) (z - w)) := by
        simp only [det2_eq, PiLp.sub_apply]
        ring
      rw [this, hy2, hzp, sub_zero, neg_zero]
    have hcr := det2_cramer (wm - v) (wp - w) (y - z)
    rw [e1, e2, zero_smul, zero_smul, add_zero] at hcr
    exact sub_eq_zero.1 ((smul_eq_zero.1 hcr).resolve_left hnp)
  refine ⟨z, hz1, hz2, hnp, huniq, ?_, ?_⟩
  ·
    intro hmp
    refine (huniq wm ?_ ?_).symm
    · simp only [det2_eq, PiLp.sub_apply]
      ring
    · rw [← hmp]
      simp only [det2_eq, PiLp.sub_apply]
      ring
  ·
    intro hmp
    have hzv : z ≠ v := by
      intro e
      rw [e] at hzp
      linarith
    have hzw : z ≠ w := by
      intro e
      rw [e] at hzm
      linarith
    have hzwm : z ≠ wm := by
      intro e
      rw [e] at hz2
      have hwmw : wm ≠ w := fun e' => hzw (e.trans e')
      have ho := mem_openSegment_of_ne_left_right (Ne.symm hwmw) hmp.symm hz2
      have := dist_lt_of_mem_openSegment (hdl v hvA w hwA) (hdl v hvA wp hwp) (Ne.symm hwpw) ho
      linarith
    have hzwp : z ≠ wp := by
      intro e
      rw [e] at hz1
      have hwpv : wp ≠ v := fun e' => hzv (e.trans e')
      have ho := mem_openSegment_of_ne_left_right (Ne.symm hwpv) (Ne.symm hmp).symm hz1
      have := dist_lt_of_mem_openSegment (by rw [dist_comm]; exact hdl v hvA w hwA) (hdl w hwA wm hwm)
        hwmv.symm ho
      linarith
    exact ⟨mem_openSegment_of_ne_left_right (Ne.symm hzv) (Ne.symm hzwm) hz1,
      mem_openSegment_of_ne_left_right (Ne.symm hzw) (Ne.symm hzwp) hz2⟩
end Erdos99Lean
end

section -- E99Hoop.Cert.CircTab
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert.CT
noncomputable section
def dig (F x i : ℕ) : ℕ := x / 2 ^ (F * i) % 2 ^ F
theorem dig_lt (F x i : ℕ) : dig F x i < 2 ^ F := Nat.mod_lt _ (by positivity)
theorem dig_sum (F x n : ℕ) : ∑ i ∈ Finset.range n, dig F x i * 2 ^ (F * i) = x % 2 ^ (F * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, dig, Nat.mul_succ, pow_add, Nat.mod_mul]
    ring
theorem dig_pack {F x n : ℕ} (h : x < 2 ^ (F * n)) : IsPack F n x (fun i => (dig F x i : ℤ)) := by
  have h1 := natsum_pack F n (dig F x)
  rwa [dig_sum, Nat.mod_eq_of_lt h] at h1
theorem digC_eq {F c z l x : ℕ} (hl : l < c) : digC F c z l x = dig F x (c * z + l) := by
  have e : digC F c z l x = ((x >>> (F * c * z)) &&& (2 ^ (F * c) - 1)) >>> (F * l) &&& (2 ^ F - 1) := rfl
  obtain ⟨k, rfl⟩ : ∃ k, c = l + 1 + k := ⟨c - (l + 1), by omega⟩
  rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, dig]
  have e1 : (2 : ℕ) ^ (F * (l + 1 + k)) = 2 ^ (F * l) * (2 ^ F * 2 ^ (F * k)) := by rw [← pow_add, ← pow_add]; congr 1; ring
  rw [e1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  ring
theorem all_zip {α β : Type} (f : α → β → Bool) (a : α) (b : β) : ∀ (l : List α) (m : List β), allL (fun x : Bool => x) (zipL f l m) = true →
    ∀ i < l.length, i < m.length → f (l.getD i a) (m.getD i b) = true := by
  intro l
  induction l with
  | nil => intro m _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons x l ih =>
    intro m h i hi hm
    cases m with
    | nil => exact absurd hm (Nat.not_lt_zero _)
    | cons y m =>
      rw [allL_eq, zipL_eq, List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih m (by rw [allL_eq, zipL_eq]; exact h.2) i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hm)
theorem all_mem {α : Type} {f : α → Bool} {l : List α} (h : allL f l = true) {x : α} (hx : x ∈ l) : f x = true := by
  rw [allL_eq, List.all_eq_true] at h
  exact h x hx
theorem getD_mem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem l d hi]
  exact List.getElem_mem hi
theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.succ (lenL l) = _; rw [ih]; rfl
def cw0 : CW := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def iw0 : IntWave := ⟨0, 0, (0, 0), [], []⟩
theorem shape_sound {P : Par} {cws : List (List CW)} {T : List IntWave} {circ : Circ} (hw : CWS cws T) (h : circShape P cws circ = true) :
    circ.length = P.mm ∧ ∀ r < P.mm, (circ.getD r []).length = 5 ∧ ∀ p < 5, ((circ.getD r []).getD p []).length = ((groupsI T).getD p []).length ∧
      ∀ i < ((groupsI T).getD p []).length, (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).re < 2 ^ (P.F * P.n) ∧
        (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).im < 2 ^ (P.F * P.n) := by
  obtain ⟨h1, h2⟩ := andB_true h
  have hl : circ.length = P.mm := by rw [← lenL_eq]; exact Nat.eq_of_beq_eq_true h1
  refine ⟨hl, fun r hr => ?_⟩
  have h3 := all_mem h2 (getD_mem circ [] (by rw [hl]; exact hr))
  obtain ⟨h4, h5⟩ := andB_true h3
  have hl5 : (circ.getD r []).length = 5 := by rw [← lenL_eq]; exact Nat.eq_of_beq_eq_true h4
  refine ⟨hl5, fun p hp => ?_⟩
  have h6 := all_zip _ [] [] _ _ h5 p (by rw [hw.1]; exact hp) (by rw [hl5]; exact hp)
  obtain ⟨h7, h8⟩ := andB_true h6
  have hlp : ((circ.getD r []).getD p []).length = ((groupsI T).getD p []).length := by
    rw [← (hw.2 p hp).1, ← lenL_eq, ← lenL_eq]
    exact Nat.eq_of_beq_eq_true h7
  refine ⟨hlp, fun i hi => ?_⟩
  obtain ⟨h9, h10⟩ := andB_true (all_mem h8 (getD_mem _ ⟨0, 0⟩ (by rw [hlp]; exact hi)))
  exact ⟨Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10⟩
theorem all2_sound {f : CW → Pr → Bool} {cws : List (List CW)} {row : List (List Pr)} (h : all2 f cws row = true) {p i : ℕ} (hp : p < cws.length) (hp' : p < row.length)
    (hi : i < (cws.getD p []).length) (hi' : i < (row.getD p []).length) : f ((cws.getD p []).getD i cw0) ((row.getD p []).getD i ⟨0, 0⟩) = true :=
  all_zip f cw0 ⟨0, 0⟩ _ _ (all_zip _ [] [] _ _ h p hp hp') i hi hi'
def GB (T : List IntWave) : Prop := ∀ (β : ℝ) (p i : ℕ), p < 5 → i < ((groupsI T).getD p []).length →
  ‖gw (changed (((groupsI T).getD p []).getD i iw0).toCoef) β‖ ≤ 3 / 10
theorem chunk_sound {P : Par} {cws : List (List CW)} {T : List IntWave} (hw : CWS cws T) (hG : GB T) (hsm : P.sm ≤ 62) (hF : P.F ≤ 128) (hL : P.L ≤ 62)
    {m r z l : ℕ} {row : List (List Pr)} (h : chunkC P cws m r z row = true) (hl : l < P.c) (hx : r + m * (P.c * z + l) < P.nn) (h5 : row.length = 5)
    {p i : ℕ} (hp : p < 5) (hlp : (row.getD p []).length = ((groupsI T).getD p []).length) (hi : i < ((groupsI T).getD p []).length) :
    DigOK P.sm (dig P.F ((row.getD p []).getD i ⟨0, 0⟩).re (P.c * z + l)) (dig P.F ((row.getD p []).getD i ⟨0, 0⟩).im (P.c * z + l))
      (gw (changed (((groupsI T).getD p []).getD i iw0).toCoef) (2 * π * ((r + m * (P.c * z + l) : ℕ) : ℝ) / P.nn)) := by
  have hmem : l ∈ iota 0 P.c := by
    rw [iota_eq, List.mem_range']
    exact ⟨l, hl, by omega⟩
  have h1 := all_mem h hmem
  have hcw := (hw.2 p hp).2 i hi
  have hlc := (hw.2 p hp).1
  have hb : ∀ y : ℕ, digC P.F P.c z l y < 2 ^ 128 := fun y => by
    rw [digC_eq hl]
    exact (dig_lt _ _ _).trans_le (Nat.pow_le_pow_right (by norm_num) hF)
  rw [← digC_eq hl, ← digC_eq hl]
  have hx' : r + m * (P.c * z + l) < 12 * 2 ^ P.L := hx
  have e2 : Nat.add r (Nat.mul m (Nat.add (Nat.mul P.c z) l)) = r + m * (P.c * z + l) := rfl
  simp only [e2] at h1
  generalize r + m * (P.c * z + l) = x at *
  have e3 : Nat.mul 2 (Nat.pow 2 P.L) = 2 * 2 ^ P.L := rfl
  rw [e3] at h1
  cases hb2 : Nat.beq (Nat.mod x (2 * 2 ^ P.L)) 0 with
  | false =>
    rw [hb2] at h1
    obtain ⟨k1, k2⟩ := andB_true h1
    have k3 := all2_sound k2 (by rw [hw.1]; exact hp) (by rw [h5]; exact hp) (by rw [hlc]; exact hi) (by rw [hlp]; exact hi)
    exact waveC_sound (nodeX_ok hL hx') hcw hsm (hb _) (hb _) k1 (hG _ p i hp hi) k3
  | true =>
    rw [hb2] at h1
    have k3 := all2_sound h1 (by rw [hw.1]; exact hp) (by rw [h5]; exact hp) (by rw [hlc]; exact hi) (by rw [hlp]; exact hi)
    have hQ : 0 < 2 * 2 ^ P.L := by positivity
    have hm : x % (2 * 2 ^ P.L) = 0 := Nat.eq_of_beq_eq_true hb2
    have ha : x / (2 * 2 ^ P.L) < 6 := by
      rw [Nat.div_lt_iff_lt_mul hQ]
      omega
    have k4 := waveZ_sound ha hcw hsm (hb _) (hb _) k3
    have hβ : π / 3 * ((x / (2 * 2 ^ P.L) : ℕ) : ℝ) = 2 * π * (x : ℝ) / (P.nn : ℝ) := by
      have h6 : x = 2 * 2 ^ P.L * (x / (2 * 2 ^ P.L)) := by
        have := Nat.mod_add_div x (2 * 2 ^ P.L)
        omega
      have h7 : (x : ℝ) = 2 * 2 ^ P.L * ((x / (2 * 2 ^ P.L) : ℕ) : ℝ) := by exact_mod_cast h6
      have h8 : (P.nn : ℝ) = 12 * 2 ^ P.L := by unfold Par.nn; push_cast; ring
      rw [h8]
      generalize ((x / (2 * 2 ^ P.L) : ℕ) : ℝ) = y at *
      rw [h7]
      field_simp
      ring
    rw [hβ] at k4
    exact k4
def cover : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], s, e => decide (e ≤ s)
  | x :: ls, s, e => decide (x.1 ≤ s) && cover ls (x.1 + x.2) e
theorem cover_sound : ∀ (ls : List (ℕ × ℕ)) (s e : ℕ), cover ls s e = true → ∀ k, s ≤ k → k < e → ∃ x ∈ ls, x.1 ≤ k ∧ k < x.1 + x.2
  | [], s, e, h, k, h1, h2 => by
    simp only [cover, decide_eq_true_eq] at h
    omega
  | x :: ls, s, e, h, k, h1, h2 => by
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases h3 : k < x.1 + x.2
    · exact ⟨x, by simp, by omega, h3⟩
    · obtain ⟨y, hy, h4⟩ := cover_sound ls (x.1 + x.2) e h.2 k (by omega) h2
      exact ⟨y, by simp [hy], h4⟩
def tdOf (P : Par) (circ : Circ) : Dig := fun r p i j =>
  ((dig P.F (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).re j : ℤ) - 2 ^ P.sm, (dig P.F (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).im j : ℤ) - 2 ^ P.sm)
theorem mm_mul {P : Par} (hP : P.Good) : P.mm * P.n = P.nn := Nat.div_mul_cancel hP.nodes
theorem all_digits {P : Par} {cws : List (List CW)} {T : List IntWave} {circ : Circ} (hw : CWS cws T) (hG : GB T) (hP : P.Good) (hsm : P.sm ≤ 62) (hF : P.F ≤ 128)
    (hL : P.L ≤ 62) (hsh : circShape P cws circ = true) {cuts : List (ℕ × ℕ)} (hc : ∀ x ∈ cuts, circOK P cws circ x.1 x.2 = true)
    (hcov : cover cuts 0 (P.mm * P.nc) = true) {r p i j : ℕ} (hr : r < P.mm) (hp : p < 5) (hi : i < ((groupsI T).getD p []).length) (hj : j < P.n) :
    DigOK P.sm (dig P.F (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).re j) (dig P.F (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).im j)
      (gw (changed (((groupsI T).getD p []).getD i iw0).toCoef) (2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn)) := by
  obtain ⟨-, h2⟩ := shape_sound hw hsh
  obtain ⟨h5, h6⟩ := h2 r hr
  have hc0 := hP.c_pos
  have hn : P.n = P.c * P.nc := rfl
  have hz : j / P.c < P.nc := by
    rw [Nat.div_lt_iff_lt_mul hc0, mul_comm, ← hn]
    exact hj
  have ht : r * P.nc + j / P.c < P.mm * P.nc := by
    calc r * P.nc + j / P.c < r * P.nc + P.nc := Nat.add_lt_add_left hz _
      _ = (r + 1) * P.nc := by ring
      _ ≤ P.mm * P.nc := Nat.mul_le_mul_right _ hr
  obtain ⟨x, hx, hx1, hx2⟩ := cover_sound cuts 0 _ hcov _ (Nat.zero_le _) ht
  have h7 := all_mem (hc x hx) (x := r * P.nc + j / P.c) (by
    rw [iota_eq, List.mem_range']
    exact ⟨r * P.nc + j / P.c - x.1, by omega, by omega⟩)
  have d1 : Nat.div (r * P.nc + j / P.c) P.nc = r := by
    show (r * P.nc + j / P.c) / P.nc = r
    rw [mul_comm, Nat.mul_add_div hP.nc_pos, Nat.div_eq_of_lt hz, add_zero]
  have d2 : Nat.mod (r * P.nc + j / P.c) P.nc = j / P.c := by
    show (r * P.nc + j / P.c) % P.nc = _
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  have d3 : Nat.div (Nat.mul 12 (Nat.pow 2 P.L)) (Nat.mul P.c P.nc) = P.mm := rfl
  simp only [d1, d2, d3, nthL_eq] at h7
  have hjj : P.c * (j / P.c) + j % P.c = j := Nat.div_add_mod j P.c
  have hlt : r + P.mm * j < P.nn := by
    rw [← mm_mul hP]
    calc r + P.mm * j < P.mm + P.mm * j := Nat.add_lt_add_right hr _
      _ = P.mm * (j + 1) := by ring
      _ ≤ P.mm * P.n := Nat.mul_le_mul_left _ hj
  have := chunk_sound hw hG hsm hF hL h7 (Nat.mod_lt j hc0) (by rw [hjj]; exact hlt) h5 hp (h6 p hp).1 hi
  rwa [hjj] at this
theorem waveNum_eq (T : List IntWave) {p : ℕ} : waveNum (wavesOf (groupsW T)) p = ((groupsI T).getD p []).length := by
  unfold waveNum wavesOf
  have h : ∀ (Ws : List (List WaveCoef)) (f : WaveCoef → Wave), ((Ws.map fun g : List WaveCoef => g.map f).getD p []).length = (Ws.getD p []).length := by
    intro Ws f
    have := List.getD_map Ws [] (n := p) (fun g : List WaveCoef => g.map f)
    rw [List.map_nil] at this
    rw [this, List.length_map]
  rw [h, groupsW_getD, List.length_map]
theorem waveAt_eq (T : List IntWave) {p i : ℕ} (hi : i < ((groupsI T).getD p []).length) :
    waveAt (groupsW T) p i = changed (((groupsI T).getD p []).getD i iw0).toCoef := by
  unfold waveAt
  rw [groupsW_getD, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map, List.getD_eq_getElem _ _ hi]
theorem GB_of {T : List IntWave} (h : ∀ β : ℝ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) : GB T := by
  intro β p i hp hi
  refine le_trans (List.single_le_sum (fun x hx => ?_) _ ?_) (h β)
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _
  · rw [groupsW_flatten, List.map_map]
    refine List.mem_map.2 ⟨((groupsI T).getD p []).getD i iw0, ?_, rfl⟩
    exact List.mem_flatten.2 ⟨_, getD_mem _ [] (by simpa [groupsI] using hp), getD_mem _ iw0 hi⟩
theorem re_im_le (z : ℂ) : |z.re| + |z.im| ≤ 3 / 2 * ‖z‖ := by
  have h1 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (|z.re| - |z.im|)]
theorem circ_of {T : List IntWave} {cws : List (List CW)} (hw : CWS cws T) (hWs : WavesOK (groupsW T))
    (hS : ∀ β : ℝ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (P : Par) (circ : Circ) (cuts : List (ℕ × ℕ)) (hP : P.Good)
    (hpar : P.sm ≤ 62 ∧ P.F ≤ 128 ∧ P.L ≤ 62) (hsh : circShape P cws circ = true) (hc : ∀ x ∈ cuts, circOK P cws circ x.1 x.2 = true)
    (hcov : cover cuts 0 (P.mm * P.nc) = true) :
    (∃ td : Dig, CircHolds P (wavesOf (groupsW T)) circ td ∧ CircBd P (wavesOf (groupsW T)) td ∧ CircOK P (groupsW T) td) ∧
      ∀ i : ℕ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10 := by
  obtain ⟨hsm, hF, hL⟩ := hpar
  have hG := GB_of hS
  have hd := fun {r p i j : ℕ} (hr : r < P.mm) (hp : p < 5) (hi : i < ((groupsI T).getD p []).length) (hj : j < P.n) =>
    all_digits hw hG hP hsm hF hL hsh hc hcov hr hp hi hj
  refine ⟨⟨tdOf P circ, ?_, ?_, ?_⟩, fun i => hS _⟩
  · obtain ⟨h1, h2⟩ := shape_sound hw hsh
    refine ⟨h1, fun r hr => ⟨(h2 r hr).1, fun p hp => ?_⟩⟩
    obtain ⟨h3, h4⟩ := (h2 r hr).2 p hp
    rw [waveNum_eq]
    refine ⟨h3, fun i hi => ⟨?_, ?_⟩⟩
    · exact (dig_pack (h4 i hi).1).congr fun j _ => by simp [tdOf]
    · exact (dig_pack (h4 i hi).2).congr fun j _ => by simp [tdOf]
  · intro r hr j hj
    set β : ℝ := 2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn with hβ
    have hp0 : (0 : ℝ) < 2 ^ P.sm := by positivity
    have h1 : ∀ p ∈ Finset.range 5, ∀ i ∈ Finset.range ((groupsI T).getD p []).length,
        (|((tdOf P circ r p i j).1 : ℝ)| + |((tdOf P circ r p i j).2 : ℝ)|) ≤ 2 ^ P.sm * (3 / 2 * ‖gw (waveAt (groupsW T) p i) β‖) + 2 := by
      intro p hp i hi
      have hi' := Finset.mem_range.1 hi
      obtain ⟨a, b⟩ := hd hr (Finset.mem_range.1 hp) hi' hj
      rw [waveAt_eq T hi']
      rw [← hβ] at a b
      generalize gw (changed (((groupsI T).getD p []).getD i iw0).toCoef) β = G at *
      have g := mul_le_mul_of_nonneg_left (re_im_le G) hp0.le
      have key : ∀ x y : ℝ, |x - 2 ^ P.sm * y| ≤ 1 → |x| ≤ 2 ^ P.sm * |y| + 1 := by
        intro x y hxy
        have e : x = 2 ^ P.sm * y + (x - 2 ^ P.sm * y) := by ring
        calc |x| = |2 ^ P.sm * y + (x - 2 ^ P.sm * y)| := by rw [← e]
          _ ≤ |2 ^ P.sm * y| + |x - 2 ^ P.sm * y| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul, abs_of_pos hp0]; linarith
      have a' := key _ _ a
      have b' := key _ _ b
      simp only [tdOf]
      push_cast
      linarith
    have h2 := Finset.sum_le_sum fun p hp => Finset.sum_le_sum (h1 p hp)
    have hlen : ∀ p < 5, ((groupsI T).getD p []).length ≤ 9 := fun p hp => by
      have := (hWs.2 p hp).1
      rwa [groupsW_getD, List.length_map] at this
    have h3 : ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range ((groupsI T).getD p []).length, (2 ^ P.sm * (3 / 2 * ‖gw (waveAt (groupsW T) p i) β‖) + 2) ≤
        2 ^ P.sm * (3 / 2 * (3 / 10)) + 90 := by
      have h4 := sum_groups (groupsW T) (fun w : WaveCoef => ‖gw w β‖) ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩
      rw [hWs.1] at h4
      have h5 : ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range ((groupsI T).getD p []).length, ‖gw (waveAt (groupsW T) p i) β‖ ≤ 3 / 10 := by
        refine le_trans (le_of_eq ?_) (hS β)
        rw [← h4]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show ((groupsW T).getD p []).length = ((groupsI T).getD p []).length by rw [groupsW_getD, List.length_map]]
        rfl
      have h6 : ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range ((groupsI T).getD p []).length, (2 : ℝ) ≤ 90 := by
        calc _ ≤ ∑ p ∈ Finset.range 5, (18 : ℝ) := Finset.sum_le_sum fun p hp => by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have : (((groupsI T).getD p []).length : ℝ) ≤ 9 := by exact_mod_cast hlen p (Finset.mem_range.1 hp)
              linarith
          _ = 90 := by rw [Finset.sum_const, Finset.card_range]; norm_num
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 3 / 2)) hp0.le
      linarith
    have h7 := h2.trans h3
    have h20 : (2 : ℝ) ^ 20 ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) hP.sm_lo
    have h8 : (2 : ℝ) * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range ((groupsI T).getD p []).length, (|((tdOf P circ r p i j).1 : ℝ)| + |((tdOf P circ r p i j).2 : ℝ)|) ≤
        2 ^ P.sm := by
      norm_num at h20
      linarith
    simp only [waveNum_eq]
    exact_mod_cast h8
  · intro r hr p hp i hi j hj
    rw [groupsW_getD, List.length_map] at hi
    rw [waveAt_eq T hi]
    obtain ⟨a, b⟩ := hd hr hp hi hj
    simp only [tdOf]
    push_cast at a b ⊢
    exact ⟨a, b⟩
end
end E99Hoop.PairCert.CT
namespace E99Hoop.PairCert
theorem circ_R (P : Par) (circ : Circ) (cuts : List (ℕ × ℕ)) (hP : P.Good) (hpar : P.sm ≤ 62 ∧ P.F ≤ 128 ∧ P.L ≤ 62) (hsh : circShape P cwR circ = true)
    (hc : ∀ x ∈ cuts, circOK P cwR circ x.1 x.2 = true) (hcov : CT.cover cuts 0 (P.mm * P.nc) = true) :
    (∃ td : Dig, CircHolds P (wavesOf (groupsW tableR)) circ td ∧ CircBd P (wavesOf (groupsW tableR)) td ∧ CircOK P (groupsW tableR) td) ∧
      ∀ i : ℕ, ((groupsW tableR).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10 :=
  CT.circ_of CT.cwR_ok wavesOK_R CT.gsum_R P circ cuts hP hpar hsh hc hcov
theorem circ_A (P : Par) (circ : Circ) (cuts : List (ℕ × ℕ)) (hP : P.Good) (hpar : P.sm ≤ 62 ∧ P.F ≤ 128 ∧ P.L ≤ 62) (hsh : circShape P cwA circ = true)
    (hc : ∀ x ∈ cuts, circOK P cwA circ x.1 x.2 = true) (hcov : CT.cover cuts 0 (P.mm * P.nc) = true) :
    (∃ td : Dig, CircHolds P (wavesOf (groupsW tableA)) circ td ∧ CircBd P (wavesOf (groupsW tableA)) td ∧ CircOK P (groupsW tableA) td) ∧
      ∀ i : ℕ, ((groupsW tableA).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10 :=
  CT.circ_of CT.cwA_ok wavesOK_A CT.gsum_A P circ cuts hP hpar hsh hc hcov
end E99Hoop.PairCert
end

section -- E99Hoop.Slim.S02.LevS
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound
noncomputable section
def cP (P : Par) (s : Sd) : Corner :=
  ⟨(interp P.con ((s.p1 + s.A + 3145728) * 2 ^ P.ff + s.B)).1 ++ (interp P.con ((s.p1 + s.A + 3145728) * 2 ^ P.ff - s.B)).1,
    (interp P.con ((s.p1 + s.A + 3145728) * 2 ^ P.ff + s.B)).2 ++ (interp P.con ((s.p1 + s.A + 3145728) * 2 ^ P.ff - s.B)).2, s.e1, s.p1 / P.st⟩
def cM (P : Par) (s : Sd) : Corner :=
  ⟨(interp P.con ((s.p2 + 9437184 - s.A) * 2 ^ P.ff + s.B)).2 ++ (interp P.con ((s.p2 + 9437184 - s.A) * 2 ^ P.ff - s.B)).2,
    (interp P.con ((s.p2 + 9437184 - s.A) * 2 ^ P.ff + s.B)).1 ++ (interp P.con ((s.p2 + 9437184 - s.A) * 2 ^ P.ff - s.B)).1, s.e2, s.p2 / P.st⟩
structure SdFits (P : Par) (ne : ℕ) (s : Sd) : Prop where
  p1 : s.p1 < 12582912
  p2 : s.p2 < 12582912
  A : s.A ≤ 6291456
  B : s.B ≤ 3 * 2 ^ (20 + P.ff)
  e1 : s.e1 < ne
  e2 : s.e2 < ne
def SideStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (s : Sd),
  P.Good → groups.length = 5 → (∀ g ∈ groups, g.length ≤ 9) → CircHolds P groups T td → CircBd P groups td →
  (∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) → SdFits P Es.length s →
  IsPack P.F (2 * kwOf groups * P.n) (sideW (conW P (kwOf groups)) P.con (tvOf P groups T) (ewsOf P groups Es) s)
      (wd groups P.n fun im p i j => part im (Xint P td ed [cP P s, cM P s] p i j) + 4 * 2 ^ P.sx) ∧
    ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, |part im (Xint P td ed [cP P s, cM P s] p i j)| ≤ 3 * 2 ^ P.sx
def trn (n s : ℕ) (f : ℕ → ℤ) (D : ℕ) : ℤ := f (D / n * n + (D % n + s) % n)
def ctD (n : ℕ) (g : ℕ → ℤ) (D : ℕ) : ℤ := 8 * g D - trn n 1 g D - trn n (n - 1) g D
def Tm.z (t : Tm) : ℤ := if t.ng then -(t.w : ℤ) else t.w
def recD (n : ℕ) (h : ℕ → ℕ → ℤ) (r : List Tm) (D : ℕ) : ℤ := (r.map fun t : Tm => t.z * trn n t.r (h t.i) D).sum
structure PackRoom (P : Par) (l : LP) (Dc : ℕ) : Prop where
  sx : P.sx + 9 ≤ P.F
  kR_lo : 96 * 2 ^ P.sx * l.Wm ≤ l.kR
  kR_hi : 64 * l.kR ≤ 2 ^ P.F
  Dc_le : Dc ≤ l.Wm
  m1_lo : 1 ≤ l.m1
  m1_hi : l.m1 ≤ P.sx
  dvd : 2 ^ l.m1 ∣ bR P l Dc
  bw : l.bw + 3 ≤ P.F
def CtlStmt : Prop := ∀ (P : Par) (kw x : ℕ) (l : LP) (Dc : ℕ) (g : ℕ → ℤ), P.Good → PackRoom P l Dc →
  IsPack P.F (2 * kw * P.n) x (fun D => g D + 4 * 2 ^ P.sx) → (∀ D < 2 * kw * P.n, |g D| ≤ 3 * 2 ^ P.sx) →
  IsPack P.F (2 * kw * P.n) (ctlT (conW P kw) (conN (conW P kw) P l Dc) x) (fun D => ctD P.n g D + 56 * 2 ^ P.sx) ∧ ∀ D < 2 * kw * P.n, |ctD P.n g D| ≤ 40 * 2 ^ P.sx
def RecStmt : Prop := ∀ (P : Par) (kw : ℕ) (l : LP) (Dc : ℕ) (xs : List ℕ) (h : ℕ → ℕ → ℤ) (r : List Tm), P.Good → PackRoom P l Dc →
  (∀ i < xs.length, IsPack P.F (2 * kw * P.n) (xs.getD i 0) (fun D => h i D + 56 * 2 ^ P.sx) ∧ ∀ D < 2 * kw * P.n, |h i D| ≤ 40 * 2 ^ P.sx) →
  recOK l P.n xs.length Dc r = true →
  IsPack P.F (2 * kw * P.n) (recW (conW P kw) (conN (conW P kw) P l Dc) xs r) (fun D => recD P.n h r D + ((l.kR : ℤ) + 56 * 2 ^ P.sx * Dc)) ∧
    ∀ D < 2 * kw * P.n, |recD P.n h r D| ≤ 40 * 2 ^ P.sx * l.Wm
def CutStmt : Prop := ∀ (P : Par) (kw : ℕ) (l : LP) (Dc c up x : ℕ) (X : ℕ → ℤ), P.Good → PackRoom P l Dc →
  (c = 1 ∧ up = (conN (conW P kw) P l Dc).up1 ∨ c = 3 ∧ up = (conN (conW P kw) P l Dc).up3) →
  IsPack P.F (2 * kw * P.n) x (fun D => X D + ((c * bR P l Dc : ℕ) : ℤ)) → (∀ D < 2 * kw * P.n, |X D| ≤ ((c * bR P l Dc : ℕ) : ℤ)) →
  nodeC (conN (conW P kw) P l Dc) (cutQ (conN (conW P kw) P l Dc) l up x) = true →
  ∃ z : ℕ → ℤ, IsPack P.F (2 * kw * P.n) (nodeZ (conN (conW P kw) P l Dc) (cutQ (conN (conW P kw) P l Dc) l up x)) (fun D => z D + 2 ^ l.bw) ∧
    ∀ D < 2 * kw * P.n, -2 ^ l.bw ≤ z D ∧ z D < 2 ^ l.bw ∧ 2 * |2 ^ l.m1 * z D - X D| ≤ 2 ^ l.m1
def SI.z (s : SI) : ℤ := if s.ng then -(s.v : ℤ) else s.v
def ctN (tt N k : ℕ) : ℤ := (csL tt N (k % N)).1.z
def snN (tt N k : ℕ) : ℤ := (csL tt N (k % N)).2.z
structure TransRoom (P : Par) (l : LP) : Prop where
  H_pos : 0 < l.H
  H_even : 2 ∣ l.H
  H_dvd : 2 * l.H ∣ 12582912
  ld : 2 * l.H ≤ 2 ^ l.ld
  tt_pos : 0 < l.tt
  tt_hi : l.tt ≤ 2 ^ 140
  room : 2 ^ (l.bw + 12) * l.tt ^ 2 ≤ 2 ^ P.F
  F_lo : 16 ≤ P.F
  ext : l.ext ≤ P.n
structure GrpOK (groups : List (List PairCert.Wave)) : Prop where
  len : groups.length = 5
  even : ∀ g ∈ groups, (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 0)).length ≤ 4
  odd : ∀ g ∈ groups, (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 1)).length ≤ 4
  first : 1 ≤ (groups.getD 0 []).length
def cT (P : Par) (l : LP) (kw ext : ℕ) : ConT := conT P.F (Nat.mul P.c P.nc) ext kw l.H l.bw l.tt l.ld
def dT (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext e0 : ℕ) : TD :=
  tdOf (cT P l (kwOf groups) ext) (Nat.mul P.c P.nc) P.F l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) e0 groups (Nat.mul (Nat.pow 2 l.bw) (conW P (kwOf groups)).d2)
def ZHolds (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (Z : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  IsPack P.F (2 * kwOf groups * P.n) Z (wd groups P.n fun im p i j => part im (z p i j) + 2 ^ l.bw) ∧
    ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw
def Vz (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j : ℕ) : ℤ := Vint groups (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) z 1 x y j
def XStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a ext e0 : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → GrpOK groups → TransRoom P l → ext ≤ P.n →
  3 * 2 ^ (P.F - 3) ≤ e0 → e0 ≤ 6 * 2 ^ (P.F - 3) → l.tt * a ≤ 2 ^ (P.F - 3) → ZHolds P l groups Z z →
  (∀ x < 2 * l.H, ∀ y < 2 * l.H, ∀ j < P.n, |Vz l groups z x y j| ≤ 2 ^ (P.F - 4)) ∧
  (posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a).length = l.H ∧
  ∀ x < l.H, IsPack P.F (2 * l.H * (P.n + ext)) ((posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a).getD x (0, 0)).1
      (fun D => Vz l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) + l.tt * a + e0 - 2 ^ (P.F - 3)) ∧
    IsPack P.F (2 * l.H * (P.n + ext)) ((posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a).getD x (0, 0)).2
      (fun D => Vz l groups z (x + l.H) (D / (P.n + ext)) (D % (P.n + ext) % P.n) + l.tt * a + e0 - 2 ^ (P.F - 3))
def PosStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → GrpOK groups → TransRoom P l → 4 * (θ + 1) ≤ 2 ^ P.F →
  ZHolds P l groups Z z → posOK (cT P l (kwOf groups) 0) (dT P l groups 0 (Nat.sub (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.succ θ))) Z a = true →
  ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ
structure TabRoom (P : Par) (l : LP) : Prop where
  F_even : 2 ∣ P.F
  F_lo : 16 ≤ P.F
  m2 : l.m2 + P.F / 2 ≤ P.F + 2
def TabHolds (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (a τ : ℕ) : Prop :=
  ∃ f g : ℕ → ℕ → ℕ → ℤ, IsPack P.F (l.H * (2 * l.H * (P.n + l.ext))) τ (fun D => f (D / (2 * l.H * (P.n + l.ext))) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext)) +
      2 ^ (P.F / 2) * g (D / (2 * l.H * (P.n + l.ext))) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext))) ∧
    ∀ x < l.H, ∀ y < 2 * l.H, ∀ r < P.n + l.ext, (0 ≤ f x y r ∧ f x y r < 2 ^ (P.F / 2 - 3) ∧ 0 ≤ g x y r ∧ g x y r < 2 ^ (P.F / 2 - 3)) ∧
      Vz l groups z x y (r % P.n) + l.tt * a + 2 ^ (l.m2 + P.F / 2 - 5) < 2 ^ l.m2 * (f x y r + 1) ∧
      Vz l groups z (x + l.H) y (r % P.n) + l.tt * a + 2 ^ (l.m2 + P.F / 2 - 5) < 2 ^ l.m2 * (g x y r + 1)
def cB (P : Par) (l : LP) (θ ac : ℕ) : ConB := conB P.F (Nat.mul P.c P.nc) l.ext l.H l.m2 l.tt θ ac
def TabStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ ac : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → GrpOK groups → TransRoom P l → TabRoom P l →
  ZHolds P l groups Z z → a ≤ (cT P l (kwOf groups) l.ext).am →
  (fun ts : List (Prod Nat Nat) => allL (blkC (cT P l (kwOf groups) l.ext) (cB P l θ ac)) ts = true →
      TabHolds P l groups z a (catP (cT P l (kwOf groups) l.ext).ld (cB P l θ ac).bl (mapL (blkN (cB P l θ ac)) ts)))
    (posL (cT P l (kwOf groups) l.ext) (dT P l groups l.ext (Nat.add (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.pow 2 (Nat.sub (Nat.add l.m2 (cB P l θ ac).h) 5)))) Z a)
def TripStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (z₁ z₂ z₃ : ℕ → ℕ → ℕ → ℤ × ℤ) (a₁ a₂ a₃ τ₁ τ₂ τ₃ s θ ac : ℕ), P.Good → TransRoom P l → TabRoom P l →
  TabHolds P l groups z₁ a₁ τ₁ → TabHolds P l groups z₂ a₂ τ₂ → TabHolds P l groups z₃ a₃ τ₃ → s ≤ l.ext →
  Nat.beq (Nat.land (Nat.add (Nat.add (Nat.add τ₁ (cB P l θ ac).cst) τ₂) (shZ (cB P l θ ac) τ₃ s)) (cB P l θ ac).tp2) 0 = true →
  ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z₁ x y j + Vz l groups z₂ x y j + Vz l groups z₃ x y ((j + s) % P.n) + l.tt * (a₁ + a₂ + a₃ + ac) ≤ θ
def TrigN (tt N : ℕ) (ct sn : ℕ → ℤ) (eT : ℝ) : Prop :=
  ∀ k : ℕ, |(ct k : ℝ) - tt * Real.cos (2 * π * k / N)| ≤ eT ∧ |(sn k : ℝ) - tt * Real.sin (2 * π * k / N)| ≤ eT
def ESide (P : Par) (C : StepConst) (D1 eT gs : ℝ) (tt K : ℕ) : ℝ :=
  40 * K / 2 ^ P.sm + 40 * gs / 2 ^ P.sw + 4 * gs * (1 / 2 ^ P.se + 2560 / 2 ^ P.su) + 3 / 4 * K / 2 ^ P.sx + 8 * gs * eT / tt +
    2 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 2 * D1 * fine P 1
def sdG (ws : List WaveCoef) (O : R2d) (R : ℝ) (n : ℕ) (s : Sd) (t : ℤ) : ℝ :=
  S04.Gs ws O R (2 * π / n * t + ang s.p1) (2 * π / n * t + ang s.p1 + 2 * ang s.A)
def shr (R : ℝ) (A : ℕ) : ℝ := R ^ 2 / 2 * Real.sin (2 * ang A) - √3 / 12
def RealSideStmt : Prop := ∀ (P : Par) (Ws : List (List WaveCoef)) (C : StepConst) (D1 : ℝ) (td ed : Dig) (ct sn : ℕ → ℤ) (tt N : ℕ) (eT gs : ℝ) (a : ℕ) (offs : List Off) (s : Sd),
  P.Good → WavesOK Ws → ChBounds Ws.flatten C D1 → CircOK P Ws td → CircBd P (wavesOf Ws) td → TrigN tt N ct sn eT → 0 < N → 0 ≤ eT → eT ≤ 1 → 1024 ≤ tt → 0 ≤ gs → gs ≤ 1 →
  (∀ i : ℕ, (Ws.flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs) → (2560 : ℝ) ≤ 2 ^ P.su / 1000 →
  SdFits P offs.length s → (offs.getD s.e1 ⟨0, 0, 0⟩).f = s.p1 % P.st → (offs.getD s.e2 ⟨0, 0, 0⟩).f = s.p2 % P.st → (s.p1 + 2 * s.A) % 12582912 = s.p2 → a ≤ 1048576 →
  |fine P s.B - Real.arccos (circR (π / 6 + ang a) * Real.sin (ang s.A))| ≤ fine P 1 →
  (∀ e < offs.length, ∀ p < 5, ∀ i < waveNum (wavesOf Ws) p, ∀ j < P.n,
      |((ed e p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD e ⟨0, 0, 0⟩).f) p (((wavesOf Ws).getD p []).getD i ⟨0, true⟩))| ≤
        1 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
      |((ed e p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD e ⟨0, 0, 0⟩).f) p (((wavesOf Ws).getD p []).getD i ⟨0, true⟩))| ≤
        1 + 2 ^ P.se * (2560 / 2 ^ P.su)) →
  ∀ x y j : ℕ, j < P.n →
    |(Vint (wavesOf Ws) ct sn (Xint P td ed [cP P s, cM P s]) 1 x y j : ℝ) / (2 ^ P.sx * (tt : ℝ) ^ 2) -
        (sdG Ws.flatten (S04.gridN N x y) (circR (π / 6 + ang a)) P.n s j + shr (circR (π / 6 + ang a)) s.A)| ≤ ESide P C D1 eT gs tt Ws.flatten.length
def KapStmt : Prop := ∀ a A : ℕ, a ≤ 1048576 → A ≤ 6291456 →
  |(kapU (csU (1048576 + a)).s A : ℝ) - 2 ^ 60 * (1 - shr (circR (π / 6 + ang a)) A)| ≤ 3
structure TabL (Ws : List (List WaveCoef)) (P : Par) (G : Glob) (circ : Circ) (gs : ℝ) : Prop where
  good : P.Good
  waves : WavesOK Ws
  groups : G.groups = wavesOf Ws
  grp : GrpOK (wavesOf Ws)
  pow : ∃ M : ℕ, PowOK P G M
  tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P Ws td
  gsum : ∀ i : ℕ, (Ws.flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs
  gs_mem : 0 ≤ gs ∧ gs ≤ 1
  EE_le : (2560 : ℝ) ≤ 2 ^ P.su / 1000
def ctR (f : ℤ → ℝ) (t : ℤ) : ℝ := (8 * f t - f (t - 1) - f (t + 1)) / 6
def recR (f : ℕ → ℤ → ℝ) (r : List Tm) (t : ℤ) : ℝ := (r.map fun τ : Tm => (τ.z : ℝ) * f τ.i (t + τ.r)).sum
def nodeR (ws : List WaveCoef) (O : R2d) (R : ℝ) (n : ℕ) (L : Lvl) (d : Nd) (t : ℤ) : ℝ :=
  (fun f : ℕ → ℤ → ℝ => recR f (L.rP.getD d.x []) t + recR f (L.rM.getD d.y []) t + recR f (L.rV.getD d.v []) (t + d.s))
    fun i => ctR (sdG ws O R n (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩))
structure LevRoom (Ws : List (List WaveCoef)) (P : Par) (C : StepConst) (D1 gs : ℝ) (l : LP) (Dc : ℕ) : Prop where
  pack : PackRoom P l Dc
  trans : TransRoom P l
  tab : TabRoom P l
  θ_le : 4 * (thMax P l Dc + 1) ≤ 2 ^ P.F
  ch : ChBounds Ws.flatten C D1
  ff_hi : P.ff ≤ 42
  tt_lo : 1024 ≤ l.tt
  err : ∃ eT : ℝ, 0 ≤ eT ∧ eT < 1 ∧ TrigN l.tt (2 * l.H) (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) eT ∧
    2 ^ 60 * (5 / 3 * ESide P C D1 eT gs l.tt Ws.flatten.length) + 3 ≤ l.e1
  cut : 2 ^ 60 * ((Ws.flatten.length : ℝ) / 2 ^ (P.sx - l.m1)) ≤ l.er
def saOf (L : Lvl) : ℕ := (csU (Nat.add 1048576 L.a)).s
def offsOf (P : Par) (L : Lvl) : List Off := mapL (offA P.su (saOf L)) L.fs
def sdsOf (P : Par) (L : Lvl) : List Sd := mapL (fillB (tabAt (Nat.add 21 P.ff)) (saOf L)) L.sd
def kapsOf (P : Par) (L : Lvl) : List ℕ := mapL (fun d : Sd => kapU (saOf L) d.A) (sdsOf P L)
def levS (P : Par) (l : LP) (L : Lvl) : Bool := levC P l (tabAt (Nat.add 20 P.ff)) (saOf L) (offsOf P L) (sdsOf P L) L
def esL (P : Par) (G : Glob) (offs : List Off) : List (List (List (List Pr))) :=
  mapL (fun o : Off => eTable P.con G.groups (mapL (powers P.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks P.con G.sinT G.cosT o.x1 o.x2))) offs
def sdV (P : Par) (td : Dig) (ed : Dig) (L : Lvl) (im : Bool) (p i s j : ℕ) : ℤ :=
  part im (Xint P td ed [cP P ((sdsOf P L).getD s ⟨0, 0, 0, 0, 0, 0⟩), cM P ((sdsOf P L).getD s ⟨0, 0, 0, 0, 0, 0⟩)] p i j)
def ct6 (n : ℕ) (v : ℕ → ℤ) (j : ℕ) : ℤ := 8 * v j - v ((j + 1) % n) - v ((j + (n - 1)) % n)
def rcV (n : ℕ) (v : ℕ → ℕ → ℤ) (r : List Tm) (j : ℕ) : ℤ := (r.map fun t : Tm => t.z * ct6 n (v t.i) ((j + t.r) % n)).sum
def tsV (n : ℕ) (v : ℕ → ℕ → ℤ) (L : Lvl) (d : Nd) (j : ℕ) : ℤ :=
  rcV n v (L.rP.getD d.x []) j + rcV n v (L.rM.getD d.y []) j + rcV n v (L.rV.getD d.v []) ((j + d.s) % n)
def kR (P : Par) (l : LP) (L : Lvl) (r : List Tm) : ℕ := kapR l.e1 (kapsOf P L) r
def TestInt (P : Par) (l : LP) (L : Lvl) (groups : List (List PairCert.Wave)) (td : Dig) (ed : Dig) (d : Nd) : Prop :=
  d.x < L.rP.length ∧ d.y < L.rM.length ∧ d.v < L.rV.length ∧ d.s ≤ P.n ∧ 1 ≤ kR P l L (L.rP.getD d.x []) ∧ 1 ≤ kR P l L (L.rM.getD d.y []) ∧ 1 ≤ kR P l L (L.rV.getD d.v []) ∧
  ∃ (A : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ),
    6 * 2 ^ (P.sx - l.m1) * l.tt * (kR P l L (L.rP.getD d.x []) + kR P l L (L.rM.getD d.y []) + kR P l L (L.rV.getD d.v []) + (L.Dc * L.m + l.er)) ≤ 2 ^ 60 * A ∧
    (∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, 2 * |2 ^ l.m1 * part im (z p i j) - tsV P.n (sdV P td ed L im p i) L d j| ≤ 3 * 2 ^ l.m1) ∧
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * A ≤ thMax P l L.Dc
def IntStmt : Prop := ∀ (P : Par) (G : Glob) (circ : Circ) (l : LP) (L : Lvl) (td : Dig) (ed : Dig), P.Good → GrpOK G.groups → PackRoom P l L.Dc → TransRoom P l → TabRoom P l →
  4 * (thMax P l L.Dc + 1) ≤ 2 ^ P.F → CircHolds P G.groups circ td → CircBd P G.groups td →
  (∀ e < L.fs.length, ETabHolds P G.groups ((esL P G (offsOf P L)).getD e []) (ed e) ∧ EBd P G.groups (ed e)) → levOK P l G circ L = true →
  levS P l L = true ∧ ∀ e ∈ L.pe, ∀ d ∈ e.nds, TestInt P l L G.groups td ed d
def EdOK (P : Par) (groups : List (List PairCert.Wave)) (L : Lvl) (ed : Dig) : Prop :=
  ∀ e < (offsOf P L).length, ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n,
    |((ed e p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase (circR (π / 6 + ang L.a)) (2 * π * j / P.n + ang ((offsOf P L).getD e ⟨0, 0, 0⟩).f) p ((groups.getD p []).getD i ⟨0, true⟩))| ≤
      1 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
    |((ed e p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase (circR (π / 6 + ang L.a)) (2 * π * j / P.n + ang ((offsOf P L).getD e ⟨0, 0, 0⟩).f) p ((groups.getD p []).getD i ⟨0, true⟩))| ≤
      1 + 2 ^ P.se * (2560 / 2 ^ P.su)
def EStmt : Prop := ∀ (Ws : List (List WaveCoef)) (P : Par) (G : Glob) (circ : Circ) (gs : ℝ) (l : LP) (L : Lvl), TabL Ws P G circ gs → levS P l L = true →
  ∃ ed : Dig, (∀ e < L.fs.length, ETabHolds P G.groups ((esL P G (offsOf P L)).getD e []) (ed e) ∧ EBd P G.groups (ed e)) ∧ EdOK P G.groups L ed
def RealStmt : Prop := ∀ (Ws : List (List WaveCoef)) (P : Par) (C : StepConst) (D1 gs : ℝ) (l : LP) (L : Lvl) (td : Dig) (ed : Dig), P.Good → WavesOK Ws →
  CircOK P Ws td → CircBd P (wavesOf Ws) td → (∀ i : ℕ, (Ws.flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs) → 0 ≤ gs → gs ≤ 1 → (2560 : ℝ) ≤ 2 ^ P.su / 1000 →
  LevRoom Ws P C D1 gs l L.Dc → levS P l L = true → EdOK P (wavesOf Ws) L ed → ∀ d : Nd, TestInt P l L (wavesOf Ws) td ed d →
  ∀ x y : ℕ, x < 2 * l.H → y < 2 * l.H → ∀ t : ℤ, nodeR Ws.flatten (S04.gridN (2 * l.H) x y) (circR (π / 6 + ang L.a)) P.n L d t ≤ -((L.Dc : ℝ) * L.m / 2 ^ 60)
def CoreStmt : Prop := ∀ (Ws : List (List WaveCoef)) (P : Par) (G : Glob) (circ : Circ) (C : StepConst) (D1 gs : ℝ) (l : LP) (L : Lvl),
  TabL Ws P G circ gs → LevRoom Ws P C D1 gs l L.Dc → levOK P l G circ L = true →
  ∀ e ∈ L.pe, ∀ d ∈ e.nds, ∀ x y : ℕ, x < 2 * l.H → y < 2 * l.H → ∀ t : ℤ,
    nodeR Ws.flatten (S04.gridN (2 * l.H) x y) (circR (π / 6 + ang L.a)) P.n L d t ≤ -((L.Dc : ℝ) * L.m / 2 ^ 60)
def LinkStmt : Prop := ∀ (ws : List WaveCoef) (N n st : ℕ) (ps : List S04.Pan) (L : Lvl), 0 < n → n * st = 12582912 → lnkOK st ps L = true →
  (∀ e ∈ L.pe, ∀ d ∈ e.nds, ∀ x y : ℕ, x < N → y < N → ∀ t : ℤ, nodeR ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) n L d t ≤ -((L.Dc : ℝ) * L.m / 2 ^ 60)) →
  ∀ p ∈ ps, p.n = n → p.Holds ws N
def PanStmt2 : Prop := ∀ (Ws : List (List WaveCoef)) (P : Par) (G : Glob) (circ : Circ) (C : StepConst) (D1 gs : ℝ) (l : LP) (ps : List S04.Pan),
  TabL Ws P G circ gs → LevRoom Ws P C D1 gs l 324 → panOK P l G circ ps = true → ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H)
end
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S04.Cover
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
inductive LvT where
  | o : LvT
  | t : LvT
  | l : LvT
  | s : LvT
  | y : LvT
  | z : LvT
  | q (k : Nat) : LvT
  | a (x : Nat) (l r : LvT) : LvT
  | u (x : Nat) (l r : LvT) : LvT
  | v (x : Nat) (l r : LvT) : LvT
namespace Cov_
inductive RT where
  | nil : RT
  | node (h a u₀ u₁ v₀ v₁ m : Nat) (l r : RT) : RT
def lvH (a : Nat) : Nat := Nat.mod (Nat.mul (Nat.succ a) 1583458089876325171) 2305843009213693951
def insR (h a u₀ u₁ v₀ v₁ m : Nat) (t : RT) : RT :=
  @RT.rec (fun _ => RT) (RT.node h a u₀ u₁ v₀ v₁ m RT.nil RT.nil)
    (fun h' a' p₀ p₁ q₀ q₁ m' l r il ir => @Bool.rec (fun _ => RT) (RT.node h' a' p₀ p₁ q₀ q₁ m' l ir) (RT.node h' a' p₀ p₁ q₀ q₁ m' il r) (Nat.ble h h')) t
def findR (t : RT) (h a u₀ u₁ v₀ v₁ m : Nat) : Bool :=
  @RT.rec (fun _ => Bool) false
    (fun h' a' p₀ p₁ q₀ q₁ m' _ _ il ir => @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) ir il (Nat.ble h h'))
      (orB (andB (andB (Nat.beq a a') (Nat.ble m m')) (andB (andB (Nat.ble p₀ u₀) (Nat.ble u₁ p₁)) (andB (Nat.ble q₀ v₀) (Nat.ble v₁ q₁)))) il) (Nat.beq h h')) t
def hasT (t : RT) (a u₀ u₁ v₀ v₁ m : Nat) : Bool := letN m (fun m : Nat => letN (lvH a) (fun h : Nat => findR t h a u₀ u₁ v₀ v₁ m))
def insRecs (R : List Rec) : RT :=
  @List.rec Rec (fun _ => RT) RT.nil (fun r _ ih => letN r.a (fun a : Nat => letN r.u₀ (fun u₀ : Nat => letN r.u₁ (fun u₁ : Nat => letN r.v₀ (fun v₀ : Nat =>
    letN r.v₁ (fun v₁ : Nat => letN r.m (fun m : Nat => letN (lvH a) (fun h : Nat => insR h a u₀ u₁ v₀ v₁ m ih)))))))) R
variable (K : LConst)
def withA (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) (f : Nat → Bool) : Bool :=
  andB (andB (insideB a₀ a₁ u₀ u₁ v₀ v₁)
      (andB (Nat.ble 1 (cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) u₁))))) (Nat.ble 1 (cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) v₁)))))))
    (letN (sqN (Nat.sub a₁ a₀) (bA K a₀ a₁ u₀ u₁ v₀ v₁)) f)
def stripS (S : RT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  withA K a₀ a₁ u₀ u₁ v₀ v₁ (fun A : Nat => andB (hasT S a₀ u₀ u₁ v₀ v₁ A) (hasT S a₁ u₀ u₁ v₀ v₁ A))
def stripY (S : RT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  withA K a₀ a₁ u₀ u₁ v₀ v₁ (fun A : Nat => andB (hasT S a₀ u₀ u₁ v₀ v₁ 0) (hasT S a₁ u₀ u₁ v₀ v₁ (Nat.mul 4 A)))
def stripQ (S : RT) (k a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  andB (Nat.ble k 128) (withA K a₀ a₁ u₀ u₁ v₀ v₁ (fun A : Nat => andB (hasT S a₀ u₀ u₁ v₀ v₁ (cmN (Nat.mul k k) 4096 A))
    (hasT S a₁ u₀ u₁ v₀ v₁ (cmN (Nat.mul (Nat.sub 128 k) (Nat.sub 128 k)) 4096 A))))
def leafR (S : RT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  withLoss K a₀ a₁ u₀ u₁ v₀ v₁ (fun A U V : Nat => letN (Nat.add (Nat.add A U) V) (fun m : Nat =>
    andB (andB (andB (hasT S a₀ u₀ u₀ v₀ v₀ m) (hasT S a₀ u₀ u₀ v₁ v₁ m)) (andB (hasT S a₀ u₁ u₁ v₀ v₀ m) (hasT S a₀ u₁ u₁ v₁ v₁ m)))
      (andB (andB (hasT S a₁ u₀ u₀ v₀ v₀ m) (hasT S a₁ u₀ u₀ v₁ v₁ m)) (andB (hasT S a₁ u₁ u₁ v₀ v₀ m) (hasT S a₁ u₁ u₁ v₁ v₁ m)))))
def zeroR (S : RT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  andB (andB (Nat.beq a₀ 0) (andB (Nat.beq u₀ 0) (Nat.beq v₀ 0)))
    (withLoss K a₀ a₁ u₀ u₁ v₀ v₁ (fun A U V : Nat =>
      andB (andB (hasT S a₁ 0 0 0 0 (Nat.mul 4 A)) (andB (hasT S 0 u₁ u₁ 0 0 (Nat.mul 4 U)) (hasT S 0 0 0 v₁ v₁ (Nat.mul 4 V))))
        (andB (andB (hasT S a₁ u₁ u₁ 0 0 (Nat.mul 4 (Nat.add A U))) (hasT S a₁ 0 0 v₁ v₁ (Nat.mul 4 (Nat.add A V))))
          (andB (hasT S 0 u₁ u₁ v₁ v₁ (Nat.mul 4 (Nat.add U V))) (hasT S a₁ u₁ u₁ v₁ v₁ (Nat.mul 4 (Nat.add (Nat.add A U) V)))))))
def covT (w : Nat) (S : RT) (T : LvT) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @LvT.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun a₀ _ u₀ _ v₀ v₁ => outB a₀ u₀ v₀ v₁) (fun a₀ _ _ _ _ _ => Nat.ble 1048576 (Nat.add a₀ w)) (leafR K S) (stripS K S) (stripY K S) (zeroR K S) (stripQ K S)
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ x u₀ u₁ v₀ v₁) (ir x a₁ u₀ u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ x v₀ v₁) (ir a₀ a₁ x u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ u₁ v₀ x) (ir a₀ a₁ u₀ u₁ x v₁)) T
end Cov_
def hasR (R : List Rec) (a u₀ u₁ v₀ v₁ m : Nat) : Bool := Cov_.hasT (Cov_.insRecs R) a u₀ u₁ v₀ v₁ m
def covB (K : LConst) (w : Nat) (R : List Rec) (T : LvT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool := Cov_.covT K w (Cov_.insRecs R) T a₀ a₁ u₀ u₁ v₀ v₁
def tipRB (K : LConst) (w : Nat) (R : List Rec) : Bool :=
  andB (andB (Nat.ble 1 w) (andB (Nat.ble w 256) (Nat.ble 1 (cosq (RN (Nat.sub 1048576 w))))))
    (letN (Nat.sub 1048576 w) (fun a : Nat => letN (tipN K w) (fun m : Nat =>
      andB (hasR R a 0 0 0 0 m) (andB (hasR R a 0 0 w w m) (hasR R a w w w w m)))))
def Cov (Φ : R2d → R2d → ℝ) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ) : Prop :=
  ∀ x y z : ℝ, Tree_.Mem ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ x y z → 0 ≤ x → 0 ≤ y → y ≤ z → z ≤ π / 2 - 3 * x - y - z → Tree_.RClaim Φ x y z 0
namespace Cov_
open Tree_
theorem claim_sub {Φ : R2d → R2d → ℝ} {r s : Rec} (h : r.Claim Φ) (ha : s.a = r.a) (hm : s.m ≤ r.m) (h0 : r.u₀ ≤ s.u₀) (h1 : s.u₁ ≤ r.u₁)
    (h2 : r.v₀ ≤ s.v₀) (h3 : s.v₁ ≤ r.v₁) : s.Claim Φ := by
  intro y z y0 y1 z0 z1 hs
  rw [ha] at hs ⊢
  have hm' : (s.m : ℝ) ≤ (r.m : ℝ) := by exact_mod_cast hm
  exact RClaim.mono (h y z ((ang_mono h0).trans y0) (y1.trans (ang_mono h1)) ((ang_mono h2).trans z0) (z1.trans (ang_mono h3)) hs)
    (div_le_div_of_nonneg_right hm' (by positivity))
def RAll (p : Rec → Prop) : RT → Prop
  | .nil => True
  | .node _ a u₀ u₁ v₀ v₁ m l r => p ⟨a, u₀, u₁, v₀, v₁, m⟩ ∧ RAll p l ∧ RAll p r
theorem insR_all {p : Rec → Prop} {h a u₀ u₁ v₀ v₁ m : ℕ} (hp : p ⟨a, u₀, u₁, v₀, v₁, m⟩) : ∀ t : RT, RAll p t → RAll p (insR h a u₀ u₁ v₀ v₁ m t)
  | .nil, _ => ⟨hp, trivial, trivial⟩
  | .node h' a' p₀ p₁ q₀ q₁ m' l r, ht => by
    have e : insR h a u₀ u₁ v₀ v₁ m (RT.node h' a' p₀ p₁ q₀ q₁ m' l r) =
        @Bool.rec (fun _ => RT) (RT.node h' a' p₀ p₁ q₀ q₁ m' l (insR h a u₀ u₁ v₀ v₁ m r)) (RT.node h' a' p₀ p₁ q₀ q₁ m' (insR h a u₀ u₁ v₀ v₁ m l) r)
          (Nat.ble h h') := rfl
    rw [e]
    cases Nat.ble h h'
    · exact ⟨ht.1, ht.2.1, insR_all hp r ht.2.2⟩
    · exact ⟨ht.1, insR_all hp l ht.2.1, ht.2.2⟩
theorem insRecs_all {p : Rec → Prop} : ∀ R : List Rec, (∀ r ∈ R, p r) → RAll p (insRecs R)
  | [], _ => trivial
  | r :: R, h => by
    have h1 : p r := h r List.mem_cons_self
    have h2 := insR_all (h := lvH r.a) (a := r.a) (u₀ := r.u₀) (u₁ := r.u₁) (v₀ := r.v₀) (v₁ := r.v₁) (m := r.m) h1 _
      (insRecs_all R fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    have e : insRecs (r :: R) = letN r.a (fun a : ℕ => letN r.u₀ (fun u₀ : ℕ => letN r.u₁ (fun u₁ : ℕ => letN r.v₀ (fun v₀ : ℕ =>
      letN r.v₁ (fun v₁ : ℕ => letN r.m (fun m : ℕ => letN (lvH a) (fun h : ℕ => insR h a u₀ u₁ v₀ v₁ m (insRecs R)))))))) := rfl
    rw [e]
    simp only [letN_eq]
    exact h2
theorem findR_ok {Φ : R2d → R2d → ℝ} {h a u₀ u₁ v₀ v₁ m : ℕ} : ∀ t : RT, RAll (fun r : Rec => r.Claim Φ) t → findR t h a u₀ u₁ v₀ v₁ m = true →
    Rec.Claim Φ ⟨a, u₀, u₁, v₀, v₁, m⟩
  | .nil, _, hf => absurd (show false = true from hf) Bool.false_ne_true
  | .node h' a' p₀ p₁ q₀ q₁ m' l r, ht, hf => by
    have e : findR (.node h' a' p₀ p₁ q₀ q₁ m' l r) h a u₀ u₁ v₀ v₁ m =
        @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (findR r h a u₀ u₁ v₀ v₁ m) (findR l h a u₀ u₁ v₀ v₁ m) (Nat.ble h h'))
          (orB (andB (andB (Nat.beq a a') (Nat.ble m m')) (andB (andB (Nat.ble p₀ u₀) (Nat.ble u₁ p₁)) (andB (Nat.ble q₀ v₀) (Nat.ble v₁ q₁))))
            (findR l h a u₀ u₁ v₀ v₁ m)) (Nat.beq h h') := rfl
    rw [e] at hf
    cases h1 : Nat.beq h h'
    · rw [h1] at hf
      cases h2 : Nat.ble h h'
      · rw [h2] at hf
        exact findR_ok r ht.2.2 hf
      · rw [h2] at hf
        exact findR_ok l ht.2.1 hf
    · rw [h1] at hf
      have hf' : orB (andB (andB (Nat.beq a a') (Nat.ble m m')) (andB (andB (Nat.ble p₀ u₀) (Nat.ble u₁ p₁)) (andB (Nat.ble q₀ v₀) (Nat.ble v₁ q₁))))
          (findR l h a u₀ u₁ v₀ v₁ m) = true := hf
      rcases orB_iff.1 hf' with hn | hl
      · obtain ⟨k1, k2⟩ := andB_iff.1 hn
        obtain ⟨k3, k4⟩ := andB_iff.1 k1
        obtain ⟨k5, k6⟩ := andB_iff.1 k2
        obtain ⟨k7, k8⟩ := andB_iff.1 k5
        obtain ⟨k9, k10⟩ := andB_iff.1 k6
        exact claim_sub ht.1 (Nat.eq_of_beq_eq_true k3) (ble_iff.1 k4) (ble_iff.1 k7) (ble_iff.1 k8) (ble_iff.1 k9) (ble_iff.1 k10)
      · exact findR_ok l ht.2.1 hl
section leaves
variable {ws : List WaveCoef} {C : StepConst} {K : LConst} {S : RT} {w : ℕ}
theorem hasT_ok {Φ : R2d → R2d → ℝ} (hS : RAll (fun r : Rec => r.Claim Φ) S) {a u₀ u₁ v₀ v₁ m : ℕ} (h : hasT S a u₀ u₁ v₀ v₁ m = true) :
    Rec.Claim Φ ⟨a, u₀, u₁, v₀, v₁, m⟩ := by
  unfold hasT at h
  simp only [letN_eq] at h
  exact findR_ok S hS h
theorem hasT_pt {Φ : R2d → R2d → ℝ} (hS : RAll (fun r : Rec => r.Claim Φ) S) {a u v m : ℕ} (hs : 3 * a + u + v ≤ 3 * 2 ^ 20) (h : hasT S a u u v v m = true)
    {x : ℝ} (hx : x ≤ (m : ℝ) / 2 ^ 60) : NClaim Φ a u v x := by
  have k := ang_mono hs
  rw [Tree_.ang_add, Tree_.ang_add, ang_mul, ang_mul, ang_full] at k
  push_cast at k
  have h1 : RClaim Φ (ang a) (ang u) (ang v) ((m : ℝ) / 2 ^ 60) := hasT_ok hS h (ang u) (ang v) le_rfl le_rfl le_rfl le_rfl (by linarith)
  exact RClaim.mono h1 hx
theorem withA_ok (hK : K.Is C) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} {f : ℕ → Bool} (h : withA K a₀ a₁ u₀ u₁ v₀ v₁ f = true) :
    Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ∧ ∃ A : ℕ, f A = true ∧ Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ (A : ℝ) / 2 ^ 60 := by
  unfold withA at h
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := andB_iff.1 h1
  obtain ⟨h5, h6⟩ := andB_iff.1 h4
  rw [letN_eq] at h2
  have hin := insideB_ok h3
  have hbox : Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    obtain ⟨ha, hu, hv, hs, hau, hav⟩ := hin
    refine ⟨ha, hu, hv, ?_, ?_, ?_⟩ <;> norm_num <;> assumption
  exact ⟨hbox, _, h2, sqN_ok (bA_up hK hin (ble_iff.1 h5) (ble_iff.1 h6))⟩
theorem bend {m₀ m₁ L M p q x κ : ℝ} (hpq : p < q) (h0 : p ≤ x) (h1 : x ≤ q) (hM : 0 ≤ M) (hL : (q - p) ^ 2 / 8 * M ≤ L) (e0 : κ ^ 2 * L ≤ m₀)
    (e1 : (2 - κ) ^ 2 * L ≤ m₁) : 0 ≤ ((q - x) * m₀ + (x - p) * m₁) / (q - p) - M * ((x - p) * (q - x)) / 2 := by
  have hw : 0 < q - p := by linarith
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = x - p := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = q - x := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have hr0 : 0 ≤ r := by linarith
  have ew : q - p = s + r := by linarith
  rw [← hs, ← hr, ew]
  rw [ew] at hw hL
  rw [sub_nonneg, le_div_iff₀ hw]
  have k1 : s * r * 4 * ((s + r) ^ 2 / 8 * M) ≤ s * r * 4 * L := mul_le_mul_of_nonneg_left hL (by positivity)
  have k2 : r * (κ ^ 2 * L) + s * ((2 - κ) ^ 2 * L) ≤ r * m₀ + s * m₁ := add_le_add (mul_le_mul_of_nonneg_left e0 hr0) (mul_le_mul_of_nonneg_left e1 hs0)
  have k3 := mul_le_mul_of_nonneg_right k2 hw.le
  have k4 : 0 ≤ L * (r * κ - s * (2 - κ)) ^ 2 := by positivity
  have i1 : (r * (κ ^ 2 * L) + s * ((2 - κ) ^ 2 * L)) * (s + r) = L * (r * κ - s * (2 - κ)) ^ 2 + s * r * 4 * L := by ring
  have i2 : M * (s * r) / 2 * (s + r) * (s + r) = s * r * 4 * ((s + r) ^ 2 / 8 * M) := by ring
  refine le_of_mul_le_mul_right ?_ hw
  rw [i2]
  linarith
set_option maxRecDepth 20000 in
theorem strip_cov (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ}
    (hin : Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩) {L κ : ℝ} {m₀ m₁ : ℕ} (hL : Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ L) (e0 : κ ^ 2 * L ≤ (m₀ : ℝ) / 2 ^ 60)
    (e1 : (2 - κ) ^ 2 * L ≤ (m₁ : ℝ) / 2 ^ 60) (c0 : Rec.Claim (tablePhi ws) ⟨a₀, u₀, u₁, v₀, v₁, m₀⟩) (c1 : Rec.Claim (tablePhi ws) ⟨a₁, u₀, u₁, v₀, v₁, m₁⟩) :
    Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz _
  have hpi := Real.pi_pos
  have hx0 : ang a₀ ≤ x := lower hx hm.x0
  have hx1 : x ≤ ang a₁ := hm.x1
  have hy0 : ang u₀ ≤ y := lower hy hm.y0
  have hy1 : y ≤ ang u₁ := hm.y1
  have hz0 : ang v₀ ≤ z := lower (hy.trans hyz) hm.z0
  have hz1 : z ≤ ang v₁ := hm.z1
  have hin' := inside_real hin
  simp only at hin'
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hin'
  have a0 := Tree_.ang_nonneg a₀
  have u0 := Tree_.ang_nonneg u₀
  have v0 := Tree_.ang_nonneg v₀
  have r0 : RClaim (tablePhi ws) (ang a₀) y z ((m₀ : ℝ) / 2 ^ 60) := c0 y z hy0 hy1 hz0 hz1 (by change 3 * ang a₀ + y + z ≤ π / 2; linarith)
  have r1 : RClaim (tablePhi ws) (ang a₁) y z ((m₁ : ℝ) / 2 ^ 60) := c1 y z hy0 hy1 hz0 hz1 (by change 3 * ang a₁ + y + z ≤ π / 2; linarith)
  have h := hA (π / 6 + ang a₀) (π / 6 + ang a₁) y z (ang u₁) (ang v₁) (ang u₀ + ang v₀) (ang u₁ + ang v₁) _ _
    (by linarith) (by linarith) (by linarith) hy1 (by linarith) hz1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) r0 r1 (π / 6 + x) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  refine bend (L := L) (κ := κ) (by linarith) (by linarith) (by linarith) (boundA_nonneg hC hF (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) (le_trans (le_of_eq ?_) hL) e0 e1
  rw [Box.lossA]
  simp only
  rw [ang_sub hin.1.le, show π / 6 + ang a₁ - (π / 6 + ang a₀) = ang a₁ - ang a₀ by ring]
theorem cast_mul4 (n : ℕ) : ((Nat.mul 4 n : ℕ) : ℝ) = 4 * n := by
  have e : Nat.mul 4 n = 4 * n := rfl
  rw [e]
  push_cast
  rfl
theorem stripS_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S)
    {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : stripS K S a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨hin, A, hf, hL⟩ := withA_ok hK h
  obtain ⟨c0, c1⟩ := andB_iff.1 hf
  exact strip_cov hC hF hA hin (κ := 1) hL (le_of_eq (by ring)) (le_of_eq (by ring)) (hasT_ok hS c0) (hasT_ok hS c1)
theorem stripY_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S)
    {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : stripY K S a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨hin, A, hf, hL⟩ := withA_ok hK h
  obtain ⟨c0, c1⟩ := andB_iff.1 hf
  refine strip_cov hC hF hA hin (κ := 0) hL (le_of_eq ?_) (le_of_eq ?_) (hasT_ok hS c0) (hasT_ok hS c1)
  · rw [Nat.cast_zero]
    ring
  · rw [cast_mul4]
    ring
theorem cmN_ge (c A : ℕ) : (c : ℝ) / 4096 * ((A : ℝ) / 2 ^ 60) ≤ ((cmN c 4096 A : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := succ_div (Nat.mul c A) 4096 (by norm_num)
  have e : ((Nat.mul c A : ℕ) : ℝ) = (c : ℝ) * A := Nat.cast_mul c A
  rw [e] at h1
  have h2 : (c : ℝ) * A / 4096 ≤ ((cmN c 4096 A : ℕ) : ℝ) := by exact_mod_cast h1
  calc (c : ℝ) / 4096 * ((A : ℝ) / 2 ^ 60) = (c : ℝ) * A / 4096 / 2 ^ 60 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h2 (by positivity)
theorem stripQ_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S)
    {k a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : stripQ K S k a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨hk, h'⟩ := andB_iff.1 h
  have hk' : k ≤ 128 := ble_iff.1 hk
  obtain ⟨hin, A, hf, hL⟩ := withA_ok hK h'
  obtain ⟨c0, c1⟩ := andB_iff.1 hf
  refine strip_cov hC hF hA hin (κ := (k : ℝ) / 64) hL (le_trans (le_of_eq ?_) (cmN_ge _ _)) (le_trans (le_of_eq ?_) (cmN_ge _ _)) (hasT_ok hS c0) (hasT_ok hS c1)
  · have e : ((Nat.mul k k : ℕ) : ℝ) = (k : ℝ) * k := Nat.cast_mul k k
    rw [e]
    ring
  · have e1 : ((Nat.sub 128 k : ℕ) : ℝ) = 128 - k := by
      have e2 : ((128 - k : ℕ) : ℝ) = ((128 : ℕ) : ℝ) - k := Nat.cast_sub hk'
      rw [Nat.cast_ofNat] at e2
      exact e2
    have e : ((Nat.mul (Nat.sub 128 k) (Nat.sub 128 k) : ℕ) : ℝ) = (128 - k) * (128 - k) := by
      have e3 : ((Nat.mul (Nat.sub 128 k) (Nat.sub 128 k) : ℕ) : ℝ) = ((Nat.sub 128 k : ℕ) : ℝ) * ((Nat.sub 128 k : ℕ) : ℝ) := Nat.cast_mul _ _
      rw [e3, e1]
    rw [e]
    ring
theorem leafR_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C) (hA : LineALemma ws C)
    (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : leafR K S a₀ a₁ u₀ u₁ v₀ v₁ = true) :
    Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨hin, A, U, V, hf, hA', hU, hV⟩ := withLoss_ok hK h
  simp only [letN_eq, andB_iff] at hf
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩ := hf
  have hsum : Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ + Box.lossU C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ + Box.lossV C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤
      ((Nat.add (Nat.add A U) V : ℕ) : ℝ) / 2 ^ 60 := by
    have e : ((Nat.add (Nat.add A U) V : ℕ) : ℝ) = A + U + V := by
      have e' : Nat.add (Nat.add A U) V = A + U + V := rfl
      rw [e']
      push_cast
      rfl
    rw [e, add_div, add_div]
    linarith
  have hOK : Tree.OK (NClaim (tablePhi ws)) C 0 .leaf ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    refine ⟨hin, ?_⟩
    obtain ⟨i1, i2, i3, i4, -, -⟩ := hin
    simp only at i1 i2 i3 i4
    intro a ha u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hu hv
    rcases ha with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact hasT_pt hS (by omega) (by assumption) hsum
  exact fun x y z hm hx hy hyz _ => leaf_claim hC hF hB hA hOK hm hx hy (hy.trans hyz)
theorem zeroR_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C) (hA : LineALemma ws C)
    (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : zeroR K S a₀ a₁ u₀ u₁ v₀ v₁ = true) :
    Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  unfold zeroR at h
  obtain ⟨hz, h'⟩ := andB_iff.1 h
  obtain ⟨z1, hz'⟩ := andB_iff.1 hz
  obtain ⟨z2, z3⟩ := andB_iff.1 hz'
  obtain ⟨hin, A, U, V, hf, hA', hU, hV⟩ := withLoss_ok hK h'
  simp only [andB_iff] at hf
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6, c7⟩ := hf
  have m4 : ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) / 2 ^ 60 → 4 * x ≤ ((Nat.mul 4 n : ℕ) : ℝ) / 2 ^ 60 := by
    intro n x hx
    rw [cast_mul4, mul_div_assoc]
    linarith
  have pl : ∀ (n k : ℕ) (x y : ℝ), x ≤ (n : ℝ) / 2 ^ 60 → y ≤ (k : ℝ) / 2 ^ 60 → x + y ≤ ((Nat.add n k : ℕ) : ℝ) / 2 ^ 60 := by
    intro n k x y hx hy
    have e : ((Nat.add n k : ℕ) : ℝ) = n + k := Nat.cast_add n k
    rw [e, add_div]
    linarith
  have hOK : Tree.OK (NClaim (tablePhi ws)) C 0 .zero ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    have i4 : 3 * a₁ + u₁ + v₁ ≤ 3 * 2 ^ 20 := hin.2.2.2.1
    refine ⟨hin, Nat.eq_of_beq_eq_true z1, Nat.eq_of_beq_eq_true z2, Nat.eq_of_beq_eq_true z3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hasT_pt hS (by omega) c1 (m4 _ _ hA')
    · exact hasT_pt hS (by omega) c2 (m4 _ _ hU)
    · exact hasT_pt hS (by omega) c3 (m4 _ _ hV)
    · exact hasT_pt hS (by omega) c4 (m4 _ _ (pl _ _ _ _ hA' hU))
    · exact hasT_pt hS (by omega) c5 (m4 _ _ (pl _ _ _ _ hA' hV))
    · exact hasT_pt hS (by omega) c6 (m4 _ _ (pl _ _ _ _ hU hV))
    · exact hasT_pt hS (by omega) c7 (m4 _ _ (pl _ _ _ _ (pl _ _ _ _ hA' hU) hV))
  exact fun x y z hm hx hy hyz _ => zero_claim hC hF hB hA hOK hm hx hy (hy.trans hyz)
theorem outB_ok {Φ : R2d → R2d → ℝ} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : outB a₀ u₀ v₀ v₁ = true) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  have hO : Box.Outside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    unfold outB at h
    rcases orB_iff.1 h with h' | h'
    · obtain ⟨h1, h2⟩ := andB_iff.1 h'
      exact Or.inl ⟨ble_iff.1 h1, ble_iff.1 h2⟩
    · obtain ⟨h1, h2⟩ := andB_iff.1 h'
      refine Or.inr ⟨ble_iff.1 h1, ?_⟩
      have h3 : 3145728 ≤ 3 * a₀ + u₀ + 2 * v₀ := ble_iff.1 h2
      norm_num
      exact h3
  exact fun x y z hm hx hy hyz hzb => (out_false hO hm hx hy hyz hzb).elim
set_option maxRecDepth 20000 in
theorem tip_cov (hC : StepBounds ws C) (hs : ClaimSymm (tablePhi ws)) (hB : LineBLemma ws C) (hT : TipLineLemma ws C) (htip : TipOK (NClaim (tablePhi ws)) C w)
    {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : Nat.ble 1048576 (Nat.add a₀ w) = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  have h0 : 1048576 ≤ a₀ + w := ble_iff.1 h
  have h1 := ang_mono h0
  rw [Tree_.ang_add, ang_30] at h1
  intro x y z hm hx hy hyz hzb
  have hx0 : ang a₀ ≤ x := lower hx hm.x0
  exact tip_claim hC hs hB hT htip hx (by linarith) hy hyz hzb
end leaves
end Cov_
section join
open Tree_
variable {Φ : R2d → R2d → ℝ} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ}
theorem Cov.a (c : ℕ) (hl : Cov Φ a₀ c u₀ u₁ v₀ v₁) (hr : Cov Φ c a₁ u₀ u₁ v₀ v₁) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz hzb
  rcases le_or_gt x (ang c) with h1 | h1
  · exact hl x y z ⟨h1, hm.y1, hm.z1, hm.x0, hm.y0, hm.z0⟩ hx hy hyz hzb
  · exact hr x y z ⟨hm.x1, hm.y1, hm.z1, .inr h1, hm.y0, hm.z0⟩ hx hy hyz hzb
theorem Cov.u (c : ℕ) (hl : Cov Φ a₀ a₁ u₀ c v₀ v₁) (hr : Cov Φ a₀ a₁ c u₁ v₀ v₁) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz hzb
  rcases le_or_gt y (ang c) with h1 | h1
  · exact hl x y z ⟨hm.x1, h1, hm.z1, hm.x0, hm.y0, hm.z0⟩ hx hy hyz hzb
  · exact hr x y z ⟨hm.x1, hm.y1, hm.z1, hm.x0, .inr h1, hm.z0⟩ hx hy hyz hzb
theorem Cov.v (c : ℕ) (hl : Cov Φ a₀ a₁ u₀ u₁ v₀ c) (hr : Cov Φ a₀ a₁ u₀ u₁ c v₁) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz hzb
  rcases le_or_gt z (ang c) with h1 | h1
  · exact hl x y z ⟨hm.x1, hm.y1, h1, hm.x0, hm.y0, hm.z0⟩ hx hy hyz hzb
  · exact hr x y z ⟨hm.x1, hm.y1, hm.z1, hm.x0, hm.y0, .inr h1⟩ hx hy hyz hzb
end join
section main
variable {ws : List WaveCoef} {C : StepConst} {K : LConst}
theorem Cov_.covT_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hs : ClaimSymm (tablePhi ws)) (hB : LineBLemma ws C) (hA : LineALemma ws C)
    (hT : TipLineLemma ws C) {w : ℕ} (htip : TipOK (NClaim (tablePhi ws)) C w) {S : Cov_.RT} (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) :
    ∀ (T : LvT) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ), Cov_.covT K w S T a₀ a₁ u₀ u₁ v₀ v₁ = true → Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁
  | .o, _, _, _, _, _, _, h => Cov_.outB_ok h
  | .t, _, _, _, _, _, _, h => Cov_.tip_cov hC hs hB hT htip h
  | .l, _, _, _, _, _, _, h => Cov_.leafR_ok hK hC hF hB hA hS h
  | .s, _, _, _, _, _, _, h => Cov_.stripS_ok hK hC hF hA hS h
  | .y, _, _, _, _, _, _, h => Cov_.stripY_ok hK hC hF hA hS h
  | .z, _, _, _, _, _, _, h => Cov_.zeroR_ok hK hC hF hB hA hS h
  | .q _, _, _, _, _, _, _, h => Cov_.stripQ_ok hK hC hF hA hS h
  | .a x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.a x (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₁ _ _ _ _ _ _ h'.1) (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₂ _ _ _ _ _ _ h'.2)
  | .u x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.u x (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₁ _ _ _ _ _ _ h'.1) (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₂ _ _ _ _ _ _ h'.2)
  | .v x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.v x (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₁ _ _ _ _ _ _ h'.1) (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₂ _ _ _ _ _ _ h'.2)
theorem tipOK_of_tipRB (hK : K.Is C) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (h : tipRB K w R = true) : TipOK (NClaim (tablePhi ws)) C w := by
  unfold tipRB hasR at h
  simp only [letN_eq] at h
  obtain ⟨h0, h'⟩ := andB_iff.1 h
  obtain ⟨h1, h0'⟩ := andB_iff.1 h0
  obtain ⟨h2, h3⟩ := andB_iff.1 h0'
  obtain ⟨h4, h''⟩ := andB_iff.1 h'
  obtain ⟨h5, h6⟩ := andB_iff.1 h''
  have hS := Cov_.insRecs_all R hR
  have hn := tipN_ok (C := C) hK (ble_iff.1 h3)
  have w1 : 1 ≤ w := ble_iff.1 h1
  have w2 : w ≤ 256 := ble_iff.1 h2
  have e0 : (2 : ℕ) ^ 20 - w = Nat.sub 1048576 w := by norm_num
  have e1 : Nat.sub 1048576 w = 1048576 - w := rfl
  unfold TipOK
  rw [e0]
  exact ⟨w1, w2.trans (by norm_num), Cov_.hasT_pt hS (by rw [e1]; omega) h4 hn, Cov_.hasT_pt hS (by rw [e1]; omega) h5 hn,
    Cov_.hasT_pt hS (by rw [e1]; omega) h6 hn⟩
theorem cov_of_covB (hK : K.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (hs : ClaimSymm (tablePhi ws)) {w : ℕ}
    (ht : TipOK (NClaim (tablePhi ws)) C w) {R' : List Rec} (hR' : ∀ r ∈ R', r.Claim (tablePhi ws)) {T : LvT} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ}
    (h : covB K w R' T a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ :=
  Cov_.covT_ok hK hC (StepBounds.four_self hC hws) hs (lineBLemma hC) (lineALemma hC hws hG) (tipLineLemma hC) ht (Cov_.insRecs_all R' hR') T _ _ _ _ _ _ h
open Tree_ in
theorem sortedCert_of_cov (h : Cov (tablePhi ws) 0 1048576 0 1572864 0 1572864) : SortedCert (tablePhi ws) := by
  intro x y ω α A₁ A₂ A₃ _ _ _ _ _ _ hsh h12 h23
  obtain ⟨h0, h1, h2, h3, hsum⟩ := hsh
  have e3 : A₃ = π - A₁ - A₂ := by linarith
  subst e3
  have r1 : ang 1572864 = π / 4 := by
    rw [ang]
    norm_num
    ring
  have hroot : Mem ⟨0, 1048576, 0, 1572864, 0, 1572864⟩ (α - π / 6) (A₁ - α) (A₂ - α) := by
    refine ⟨?_, ?_, ?_, .inl rfl, .inl rfl, .inl rfl⟩
    · change α - π / 6 ≤ ang 1048576
      rw [ang_30]
      linarith
    · change A₁ - α ≤ ang 1572864
      rw [r1]
      linarith
    · change A₂ - α ≤ ang 1572864
      rw [r1]
      linarith
  have h' := h _ _ _ hroot (by linarith) (by linarith) (by linarith) (by linarith)
  rw [RClaim, show π / 6 + (α - π / 6) = α by ring, show α + (A₁ - α) = A₁ by ring, show α + (A₂ - α) = A₂ by ring] at h'
  have h4 := h' (x • e 0 + y • e (π / 3)) ω
  rwa [sub_zero, excess] at h4
theorem sortedCert_of_records (hK : K.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    (hs : ClaimSymm (tablePhi ws)) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} {T : LvT} (ht : tipRB K w R = true)
    (h : covB K w R T 0 1048576 0 1572864 0 1572864 = true) : SortedCert (tablePhi ws) :=
  sortedCert_of_cov (cov_of_covB hK hC hG hws hs (tipOK_of_tipRB hK hR ht) hR h)
def Rec.swap (r : Rec) : Rec := ⟨r.a, r.v₀, r.v₁, r.u₀, r.u₁, r.m⟩
theorem Rec.claim_swap {Φ : R2d → R2d → ℝ} (hs : ClaimSymm Φ) {r : Rec} (h : r.Claim Φ) : r.swap.Claim Φ := by
  intro y z y0 y1 z0 z1 hsum
  change 3 * ang r.a + y + z ≤ π / 2 at hsum
  exact hs _ _ _ _ (h z y z0 z1 y0 y1 (by linarith))
end main
end
end E99Hoop.Slim.S04
end
