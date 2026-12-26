import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part003
import Conjectures.Erdos.P99.Part005
import Conjectures.Erdos.P99.Part021
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part048
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part050
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part055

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

section -- E99Hoop.Slim.S02.KRow
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert
variable {K : List ℕ} {s : List ℤ}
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
theorem r_mu (k : CP) {w : IntWave} (hw : WOK K s w) : 0 ≤ lam K w ∧ lam K w ≤ 6 / 5 ∧ (mu K k w : ℝ) ≤ 2 ^ k.a * lam K w ∧ 2 ^ k.a * lam K w ≤ mu K k w + 1 := by
  have h0 := hw.kpos
  have h0' : (0 : ℝ) < kk K w := by exact_mod_cast h0
  have h' : (5 : ℝ) * kz K ≤ 6 * kk K w := by exact_mod_cast hw.lam6
  have e : 2 ^ k.a * lam K w = ((2 ^ k.a * kz K : ℕ) : ℝ) / kk K w := by unfold lam; push_cast; ring
  have em : mu K k w = 2 ^ k.a * kz K / kk K w := rfl
  rw [e, em]
  refine ⟨by unfold lam; positivity, ?_, Nat.cast_div_le, ?_⟩
  · unfold lam
    rw [div_le_iff₀ h0']
    linarith
  · rw [div_le_iff₀ h0']
    generalize 2 ^ k.a * kz K = X
    have h2 : X ≤ (X / kk K w + 1) * kk K w := by have := Nat.lt_div_mul_add (a := X) h0; linarith
    exact_mod_cast h2
theorem r_real {a s T G M Λ N S μ l A B : ℝ} (ha : 0 < a) (hs : 0 < s) (hT : 0 < T) (hG : 0 < G) (hM : 2 ^ 20 ≤ M) (hΛ : 1 ≤ Λ) (e : G * T = a * s * 2 ^ 21)
    (h1 : Λ * G ≤ N * 16) (h4 : M * 32 ≤ G) (h6 : M * Λ ^ 2 * 16 ≤ s) (h7 : M * Λ * 8 ≤ a) (hS : S ≤ 147456) (hA : |A - s * B| ≤ S * (2 * Λ ^ 2))
    (hB : |B| ≤ S * Λ) (l0 : 0 ≤ l) (l1 : l ≤ 6 / 5) (m0 : 0 ≤ μ) (m1 : μ ≤ a * l) (m2 : a * l ≤ μ + 1) :
    |l / 2 ^ 21 * B| ≤ 27 / 20 * Λ / 16 ∧ |μ * A / T - G * (l / 2 ^ 21 * B)| ≤ G / M / 16 - 1 / 2 ∧ |μ * A / T| ≤ 3 / 2 * N - 1 / 2 := by
  have M0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have L0 : 0 < Λ := by linarith
  have b : |B| ≤ 147456 * Λ := hB.trans (by gcongr)
  have c1 : |l / 2 ^ 21 * B| ≤ 27 / 20 * Λ / 16 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc l / 2 ^ 21 * |B| ≤ 6 / 5 / 2 ^ 21 * (147456 * Λ) := by gcongr
      _ = _ := by ring
  have c2 : |μ * A - a * s * l * B| ≤ T * (G / M / 16 - 1 / 2) := by
    rw [show μ * A - a * s * l * B = μ * (A - s * B) + (μ - a * l) * (s * B) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul μ, abs_mul (μ - a * l), abs_mul s, abs_of_nonneg m0, abs_of_pos hs]
    have u1 : μ * |A - s * B| ≤ (a * (6 / 5)) * (147456 * (2 * Λ ^ 2)) :=
      mul_le_mul (m1.trans (by gcongr)) (hA.trans (by gcongr)) (abs_nonneg _) (by positivity)
    have u2 : |μ - a * l| * (s * |B|) ≤ 1 * (s * (147456 * Λ)) :=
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
theorem rowG_spec {Q : Par} {k : CP} (h : GoodF Q k) {r : ℕ} (hr : r < Q.mm) {w : IntWave} (hw : WOK K s w) {f : ℤ × ℤ → ℤ} (hf : ((coefs f w).map Int.natAbs).sum ≤ 147456) :
    ∃ g : ℕ → ℤ, IsPack Q.F Q.n (rowG Q k (Q.n / 6) (baseQ Q k r) (coefs f w) (mu K k w)) (fun j => g j + 2 ^ (Q.sm + 2)) ∧
      ∀ j < Q.n, 2 * |g j| ≤ 3 * 2 ^ Q.sm ∧ |(g j : ℝ) - 2 ^ k.sg * gpart K f w (nodeB Q r j)| ≤ 2 ^ k.sg / 2 ^ k.sm / 16 ∧ |gpart K f w (nodeB Q r j)| ≤ 27 / 20 * 2 ^ Q.L / 16 := by
  obtain ⟨h7, d, hd⟩ := base_spec h hr
  have hn : Q.n / 6 * 6 = Q.n := Nat.div_mul_cancel h.six
  have n0 : 0 < Q.n := Nat.mul_pos (by have := h.good.c_lo; omega) h.good.nc_pos
  have H0 : 0 < Q.n / 6 := by omega
  have t1 := h.t_lo
  have h2 := h.h2
  have F0 : 0 < Q.F := by omega
  have hc := r_comb (coefs f w) (baseQ Q k r) (biases k) d h7 rfl fun m hm => ⟨(hd m hm).1, (hd m hm).2.1⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, A = fun i => ∑ m ∈ Finset.range (coefs f w).length, (coefs f w).getD m 0 * d m i := ⟨_, rfl⟩
  obtain ⟨l0, l1, m1, m2⟩ := r_mu k hw
  have pw : ∀ {x y : ℕ}, x ≤ y → (2 : ℝ) ^ x ≤ 2 ^ y := fun hxy => pow_le_pow_right₀ (by norm_num) hxy
  have key : ∀ i < Q.n / 6, |gpart K f w (nodeB Q r i)| ≤ 27 / 20 * 2 ^ Q.L / 16 ∧
      |(mu K k w : ℝ) * A i / 2 ^ k.t - 2 ^ k.sg * gpart K f w (nodeB Q r i)| ≤ 2 ^ k.sg / 2 ^ k.sm / 16 - 1 / 2 ∧ |(mu K k w : ℝ) * A i / 2 ^ k.t| ≤ 3 / 2 * 2 ^ Q.sm - 1 / 2 := by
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
  have hZ : ∀ i < Q.n / 6, 0 ≤ (mu K k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t ∧
      (mu K k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t < 2 ^ (k.t + (Q.sm + 3)) := by
    intro i hi
    have h3 := (key i hi).2.2
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k.t), div_le_iff₀ (by positivity)] at h3
    have h4 : 2 * |(mu K k w : ℝ) * A i| ≤ (3 * 2 ^ Q.sm - 1) * 2 ^ k.t := by linarith
    have h5 : 2 * |(mu K k w : ℤ) * A i| ≤ (3 * 2 ^ Q.sm - 1) * 2 ^ k.t := by exact_mod_cast h4
    have h6 := neg_abs_le ((mu K k w : ℤ) * A i)
    have h7 := le_abs_self ((mu K k w : ℤ) * A i)
    have h8 : (0 : ℤ) < 2 ^ Q.sm * 2 ^ k.t := by positivity
    have h9 : (0 : ℤ) < 2 ^ (k.t - 1) := by positivity
    rw [e8, pow_add _ Q.sm 2]
    constructor <;> nlinarith
  have p1 := (((hc.smul (mu K k w)).add (const_pack F0 _ (2 ^ (Q.sm + 2 + k.t) + 2 ^ (k.t - 1)))).sub (const_pack F0 _ (mu K k w * biasS (coefs f w) (biases k))) fun i hi => by
    have h3 := (hZ i hi).1
    rw [hA] at h3
    push_cast
    rw [pow_add _ (Q.sm + 2) k.t]
    linarith).congr (g := fun i => (mu K k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t) fun i _ => by
      rw [hA]
      push_cast
      rw [pow_add _ (Q.sm + 2) k.t]
      ring
  have p2 := p1.mask (s := k.t) (m := Q.sm + 3) F0 (fun i hi => (hZ i hi).1) (fun i hi => (hZ i hi).2.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))) (by omega)
    fun i hi => (hZ i hi).2
  have p3 : IsPack Q.F (Q.n / 6 * 6) (rowG Q k (Q.n / 6) (baseQ Q k r) (coefs f w) (mu K k w)) _ := (rep_pack (Nat.mul_pos H0 F0) 6).nest p2
  rw [hn] at p3
  refine ⟨fun j => ((mu K k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t, p3.congr fun j _ => ?_, fun j _ => ?_⟩
  · beta_reduce
    rw [one_mul, Int.add_mul_ediv_right _ _ (by positivity)]
  · beta_reduce
    have eg : gpart K f w (nodeB Q r j) = gpart K f w (nodeB Q r (j % (Q.n / 6))) := by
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
    have fe := Tab.floor_err ((mu K k w : ℤ) * A (j % (Q.n / 6))) t1
    rw [Int.cast_mul, Int.cast_natCast] at fe
    refine ⟨?_, ?_, k1⟩
    · have h3 := abs_sub_abs_le_abs_sub ((((mu K k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t : ℤ) : ℝ) ((mu K k w : ℝ) * A (j % (Q.n / 6)) / 2 ^ k.t)
      have h4 : 2 * |((((mu K k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t : ℤ) : ℝ)| ≤ 3 * 2 ^ Q.sm := by linarith
      exact_mod_cast h4
    · linarith [(abs_sub_le _ _ _).trans (add_le_add fe k2)]
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S02.KWave
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert
variable {K : List ℕ} {s : List ℤ}
theorem w_gw {w : IntWave} (hw : WOK K s w) (β : ℝ) :
    gw (S04.chg s w.toCoef) β = lam K w * (w.toCoef.W (e β) * w.toCoef.E ((1 / 2 : ℝ) • e β)) := by
  have h1 := S04.Pos_.W_chg s w.toCoef (e β)
  have h2 : S04.kb s w.p.natAbs * S04.kb s w.q.natAbs = (lam K w)⁻¹ := by
    have a : S04.kb s w.p.natAbs = (nm s w.p.natAbs : ℝ) / (nm s 0 : ℝ) := rfl
    have b : S04.kb s w.q.natAbs = (nm s w.q.natAbs : ℝ) / (nm s 0 : ℝ) := rfl
    rw [a, b, hw.np, hw.nq, hw.n0, lam, inv_div, div_mul_div_comm]
    simp only [kk, kz, Nat.mul_eq, Nat.cast_mul, Int.cast_natCast]
  replace h1 : (S04.chg s w.toCoef).W (e β) = w.toCoef.W (e β) / ((S04.kb s w.p.natAbs * S04.kb s w.q.natAbs : ℝ) : ℂ) := h1
  rw [gw, h1, h2, show (S04.chg s w.toCoef).E ((1 / 2 : ℝ) • e β) = w.toCoef.E ((1 / 2 : ℝ) • e β) from rfl, Complex.ofReal_inv, div_inv_eq_mul]
  ring
theorem w_V {w : IntWave} (hw : WOK K s w) (β : ℝ) :
    Complex.exp ((phase 1 β w.p.natAbs (wv w) : ℝ) * Complex.I) = w.toCoef.E ((1 / 2 : ℝ) • e β) ^ 2 := by
  have h := Round.E_phase w.toCoef w.p.natAbs (by have := hw.p0; show w.p = _; omega) 1 β
  refine Eq.trans h.symm ?_
  rw [sq, ← WaveCoef.E_add]
  congr 1
  module
noncomputable def w_S (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : ℝ :=
  ((Int.mul 3 (f w.c) : ℤ) : ℝ) * (Real.cos (3 * β) / Real.sin (3 * β)) + (f (w.α.getD 0 (0, 0)) : ℝ) * Real.cos (6 * β) + (f (w.β.getD 0 (0, 0)) : ℝ) * Real.sin (6 * β) +
    (f (w.α.getD 1 (0, 0)) : ℝ) * Real.cos (12 * β) + (f (w.β.getD 1 (0, 0)) : ℝ) * Real.sin (12 * β) + (f (w.α.getD 2 (0, 0)) : ℝ) * Real.cos (18 * β) +
      (f (w.β.getD 2 (0, 0)) : ℝ) * Real.sin (18 * β)
theorem w_gpart (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : gpart K f w β = lam K w / 2 ^ 21 * w_S f w β := by
  rw [gpart]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl
theorem w_neg (w : IntWave) (β : ℝ) : w_S fN w β = -w_S Prod.fst w β := by
  have h : ∀ z, fN z = -z.1 := fun _ => rfl
  have h3 : ∀ x : ℤ, Int.mul 3 x = 3 * x := fun _ => rfl
  simp only [w_S, h, h3]
  push_cast
  ring
theorem w_c20 (z : ℤ × ℤ) : coef20 z = ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) / 2 ^ 20 := by
  have : ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) / 2 ^ 20 = (((z.1 : ℝ) / 1048576 : ℝ) : ℂ) + (((z.2 : ℝ) / 1048576 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  apply Complex.ext <;> simp [coef20]
theorem w_kappa {w : IntWave} (hw : WOK K s w) (β : ℝ) : w.toCoef.kappa β = ((w_S Prod.fst w β : ℂ) + (w_S Prod.snd w β : ℂ) * Complex.I) / 2 ^ 20 := by
  have h3 : ∀ x : ℤ, Int.mul 3 x = 3 * x := fun _ => rfl
  rw [WaveCoef.kappa, cot3, show w.toCoef.deg = 3 from hw.deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show ((6 * (0 + 1) : ℕ) : ℝ) = 6 by norm_num, show ((6 * (1 + 1) : ℕ) : ℝ) = 12 by norm_num, show ((6 * (2 + 1) : ℕ) : ℝ) = 18 by norm_num]
  simp only [IntWave.toCoef, w_c20, w_S, h3]
  push_cast
  ring
theorem w_alg (l P Q S C : ℂ) (hc : S ^ 2 + C ^ 2 = 1) :
    l * ((P + Q * Complex.I) / 2 ^ 20 * S * (C + S * Complex.I)) = (l / 2 ^ 21 * Q + l / 2 ^ 21 * (-P) * Complex.I) * ((C + S * Complex.I) ^ 2 - 1) := by
  have hI := Complex.I_mul_I
  linear_combination (l / 2 ^ 20 * S * (C + S * Complex.I) * P + l / 2 ^ 21 * (Q - P * Complex.I) * S ^ 2) * hI - l / 2 ^ 21 * (Q - P * Complex.I) * hc
theorem gw_wave {w : IntWave} (hw : WOK K s w) {β : ℝ} (hs : Real.sin (3 * β) ≠ 0) :
    gw (S04.chg s w.toCoef) β = ((gpart K fI w β : ℂ) + (gpart K fN w β : ℂ) * Complex.I) * (Complex.exp ((phase 1 β w.p.natAbs (wv w) : ℝ) * Complex.I) - 1) := by
  rw [w_gw hw, w_V hw, WaveCoef.W_e _ hs, WaveCoef.E_half, w_kappa hw, w_gpart, w_gpart, w_neg, show w_S fI w β = w_S Prod.snd w β from rfl]
  have h := w_alg (lam K w) (w_S Prod.fst w β) (w_S Prod.snd w β) (Real.sin (π * inner ℝ w.toCoef.k (e β)) : ℝ) (Real.cos (π * inner ℝ w.toCoef.k (e β)) : ℝ)
    (by exact_mod_cast Real.sin_sq_add_cos_sq _)
  push_cast at h ⊢
  linear_combination h
theorem w_J (w : IntWave) {a : ℕ} (ha : a < 6) : inner ℝ w.toCoef.k (J (e (π / 3 * a))) = (((jas w).getD a 0 : ℤ) : ℝ) * (√3 / 3) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hd : ∀ x : ℝ, x / √3 = x * (√3 / 3) := fun x => by
    rw [div_eq_iff (by positivity)]
    linear_combination (-x / 3) * h3
  have h : inner ℝ w.toCoef.k (J (e (π / 3 * a))) = -(w.p * Real.sin (π / 3 * a)) + (2 * w.q - w.p) / √3 * Real.cos (π / 3 * a) := by
    rw [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, mul_neg]
    rfl
  have C := Real.cos_pi_div_three
  have S := Real.sin_pi_div_three
  rw [h, hd]
  interval_cases a
  · rw [show π / 3 * ((0 : ℕ) : ℝ) = 0 by simp, Real.cos_zero, Real.sin_zero, show (jas w).getD 0 0 = 2 * w.q - w.p from rfl]
    push_cast; ring
  · rw [show π / 3 * ((1 : ℕ) : ℝ) = π / 3 by simp, C, S, show (jas w).getD 1 0 = w.q - 2 * w.p from rfl]
    push_cast; ring
  · rw [show π / 3 * ((2 : ℕ) : ℝ) = π - π / 3 by push_cast; ring, Real.cos_pi_sub, Real.sin_pi_sub, C, S, show (jas w).getD 2 0 = -w.p - w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((3 : ℕ) : ℝ) = π by push_cast; ring, Real.cos_pi, Real.sin_pi, show (jas w).getD 3 0 = w.p - 2 * w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((4 : ℕ) : ℝ) = π / 3 + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi, C, S, show (jas w).getD 4 0 = 2 * w.p - w.q from rfl]
    push_cast; ring
  · rw [show π / 3 * ((5 : ℕ) : ℝ) = 2 * π - π / 3 by push_cast; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, C, S, show (jas w).getD 5 0 = w.p + w.q from rfl]
    push_cast; ring
theorem w_pi : π / √3 = π * √3 / 3 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-π) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
theorem gw_pole {w : IntWave} (hw : WOK K s w) {a : ℕ} (ha : a < 6) :
    gw (S04.chg s w.toCoef) (π / 3 * a) = (poleV K w w.c.1 a : ℂ) + (poleV K w w.c.2 a : ℂ) * Complex.I ∧ Complex.exp ((phase 1 (π / 3 * a) w.p.natAbs (wv w) : ℝ) * Complex.I) = 1 := by
  have hs : Real.sin (3 * (π / 3 * a)) = 0 := by
    rw [show 3 * (π / 3 * (a : ℝ)) = (a : ℕ) * π by ring]
    exact Real.sin_nat_mul_pi a
  have hθ : Real.sin (π * inner ℝ w.toCoef.k (e (π / 3 * a))) = 0 := sin_pi_inner_row w.toCoef.k_mem hs
  have hc := Real.sin_sq_add_cos_sq (π * inner ℝ w.toCoef.k (e (π / 3 * a)))
  rw [hθ] at hc
  have hcc : ((Real.cos (π * inner ℝ w.toCoef.k (e (π / 3 * a))) : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow]
    norm_cast
    linarith
  rw [w_gw hw, w_V hw, WaveCoef.W_row _ hs, WaveCoef.E_half, hθ, w_J w ha, show w.toCoef.c = coef20 w.c from rfl, w_c20, poleV, poleV, w_pi]
  generalize Real.cos (π * inner ℝ w.toCoef.k (e (π / 3 * a))) = X at *
  generalize (jas w).getD a 0 = j
  push_cast
  constructor
  · linear_combination (lam K w : ℂ) * (((w.c.1 : ℂ) + (w.c.2 : ℂ) * Complex.I) / 2 ^ 20) * (π * (j * ((√3 : ℝ) / 3))) * hcc
  · linear_combination hcc
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S04.Const5
namespace E99Hoop.Slim.S04
noncomputable section
def const5R15N24 : StepConst5 := ⟨105000, 17528, 7147, 3263, 2127, 3005, 166.4, 12.82, 0.974, 0.278⟩
def const5A15N32 : StepConst5 := ⟨105000, 18526, 7978, 4242, 2734, 3723, 129.2, 10.05, 0.824, 0.266⟩
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.FB50Jet
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds
namespace E99Hoop.Slim.S04.FB_.A8
noncomputable section
structure Apri (z : ℝ) (S P : ℕ → ℝ) : Prop where
  s0 : 1 ≤ S 0
  s1 : ∀ j < 8, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * z * S (j - i) ≤ S (j + 1)
  p1 : ∀ j < 8, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 ≤ 1 ∧
    3 * (∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * 3 ^ i * S (j + 1 - i)) +
      ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) ≤ 3 * (j + 1) * x * P j ∧
    3 * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 3 ^ i * S (j - i)) +
      ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) ≤ y * P j
variable {w : WaveCoef} {z : ℝ} {S P : ℕ → ℝ}
theorem Apri.sin_cos (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j ≤ 8) :
    ∀ t : ℝ, |iteratedDeriv j (sinP w) t| ≤ S j ∧ |iteratedDeriv j (cosP w) t| ≤ S j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro t
    rcases j with _ | j
    · simp only [iteratedDeriv_zero]
      exact ⟨(Real.abs_sin_le_one _).trans h.s0, (Real.abs_cos_le_one _).trans h.s0⟩
    · have h1 : ∀ i ≤ j, |iteratedDeriv i (ph1 w) t| ≤ z := fun i _ => by
        rw [iter_ph1]
        exact (abs_ph1_le w _).trans hz
      rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_sinP, deriv_cosP]
      constructor
      · exact (abs_iter_mul_le (contDiff_ph1 w) (contDiff_cosP w) (fun _ => z) S j t h1 fun i hi =>
          (ih i (by omega) (by omega) t).2).trans (h.s1 j (by omega))
      · refine (abs_iter_mul_le (contDiff_ph1 w) (contDiff_sinP w).neg (fun _ => z) S j t h1 fun i hi => ?_).trans (h.s1 j (by omega))
        rw [iteratedDeriv_fun_neg, abs_neg]
        exact (ih i (by omega) (by omega) t).1
theorem Apri.pol (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j < 8) : ∀ t : ℝ, |iteratedDeriv j (polP w) t| ≤ P j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨t₀, h1, h2⟩ := exists_max ((contDiff_polP w (m := (⊤ : ℕ∞))).continuous_iteratedDeriv j (by exact_mod_cast le_top))
      (periodic_iter (periodic_polP w) j)
    rw [← iteratedDeriv_succ] at h2
    intro t
    refine (h1 t).trans ?_
    obtain ⟨x, y, hx, hy, hxy, hX, hY⟩ := h.p1 j hj
    have hR : ∀ n ≤ 8, |iteratedDeriv n (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀| ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 ^ i * S (n - i) := fun n hn =>
      abs_iter_mul_le (contDiff_cosN 3) (contDiff_sinP w) (fun i => 3 ^ i) S n t₀ (fun i _ => abs_iter_cosN 3 (by norm_num) i t₀)
        fun i hi => (h.sin_cos hz i (hi.trans hn) t₀).1
    have key : |Real.cos (3 * t₀)| ≥ x ∨ |Real.sin (3 * t₀)| ≥ y := by
      by_contra hcon
      push Not at hcon
      have a1 := mul_self_lt_mul_self (abs_nonneg _) hcon.1
      have a2 := mul_self_lt_mul_self (abs_nonneg _) hcon.2
      rw [abs_mul_abs_self] at a1 a2
      nlinarith [Real.sin_sq_add_cos_sq (3 * t₀)]
    have hD : ∀ i : ℕ, |iteratedDeriv i (fun t : ℝ => Real.sin (3 * t)) t₀| ≤ 3 ^ i := fun i => abs_iter_sinN 3 (by norm_num) i t₀
    rcases key with hc | hs
    · have e1 := polP_leibniz w (j + 1) t₀
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at e1
      simp only [Nat.sub_zero, zero_add, Nat.add_sub_cancel, h2, mul_zero, add_zero, Nat.choose_one_right] at e1
      have e2 : iteratedDeriv 1 (fun t : ℝ => Real.sin (3 * t)) t₀ = 3 * Real.cos (3 * t₀) := by
        rw [iter_sinN]
        simp only [pow_one, Nat.cast_one, one_mul, Real.sin_add_pi_div_two]
      rw [e2] at e1
      set Z₁ := ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * iteratedDeriv (i + 1 + 1) (fun t : ℝ => Real.sin (3 * t)) t₀ *
        iteratedDeriv (j + 1 - (i + 1 + 1)) (polP w) t₀ with hZ
      have hZ1 : |Z₁| ≤ ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) := by
        rw [hZ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (Nat.cast_nonneg _)) (ih _ (by omega) (by omega) t₀) (abs_nonneg _) (by positivity)
      have e3 : ((j + 1 : ℕ) : ℝ) * (3 * Real.cos (3 * t₀)) * iteratedDeriv j (polP w) t₀ =
          3 * iteratedDeriv (j + 1) (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀ - Z₁ := by linarith
      have e4 : 3 * ((j : ℝ) + 1) * |Real.cos (3 * t₀)| * |iteratedDeriv j (polP w) t₀| ≤
          3 * (∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * 3 ^ i * S (j + 1 - i)) +
            ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) := by
        have e5 := congrArg abs e3
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e5
        have e6 := abs_sub (3 * iteratedDeriv (j + 1) (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀) Z₁
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e6
        have e7 := hR (j + 1) (by omega)
        push_cast at e5
        linarith
      have e8 : 3 * ((j : ℝ) + 1) * x * |iteratedDeriv j (polP w) t₀| ≤ 3 * ((j : ℝ) + 1) * |Real.cos (3 * t₀)| * |iteratedDeriv j (polP w) t₀| := by
        gcongr
      exact le_of_mul_le_mul_left ((e8.trans e4).trans hX) (by positivity)
    · have e1 := polP_leibniz w j t₀
      rw [Finset.sum_range_succ'] at e1
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero] at e1
      set Z₁ := ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) (fun t : ℝ => Real.sin (3 * t)) t₀ *
        iteratedDeriv (j - (i + 1)) (polP w) t₀ with hZ
      have hZ1 : |Z₁| ≤ ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) := by
        rw [hZ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (Nat.cast_nonneg _)) (ih _ (by omega) (by omega) t₀) (abs_nonneg _) (by positivity)
      have e3 : Real.sin (3 * t₀) * iteratedDeriv j (polP w) t₀ =
          3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀ - Z₁ := by linarith
      have e4 : |Real.sin (3 * t₀)| * |iteratedDeriv j (polP w) t₀| ≤ 3 * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 3 ^ i * S (j - i)) +
          ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) := by
        have e5 := congrArg abs e3
        rw [abs_mul] at e5
        have e6 := abs_sub (3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀) Z₁
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e6
        have e7 := hR j (by omega)
        linarith
      have e8 : y * |iteratedDeriv j (polP w) t₀| ≤ |Real.sin (3 * t₀)| * |iteratedDeriv j (polP w) t₀| := by gcongr
      exact le_of_mul_le_mul_left ((e8.trans e4).trans hY) hy
theorem Apri.wave (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j < 8) (t : ℝ) :
    ‖iteratedDeriv j (wt w) t‖ ≤ ‖w.c‖ * P j + ∑ l ∈ Finset.range w.deg, (‖w.α l‖ + ‖w.β l‖) *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((6 * (l + 1) : ℕ) : ℝ) ^ i * S (j - i) := by
  rw [iter_W]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.pol hz j hj t) (norm_nonneg _)
  · have hS : ∀ i ≤ j, |iteratedDeriv i (sinP w) t| ≤ S i := fun i hi => (h.sin_cos hz i (by omega) t).1
    have h1 := abs_iter_mul_le (contDiff_cosN ((6 * (l + 1) : ℕ) : ℝ)) (contDiff_sinP w) (fun i => ((6 * (l + 1) : ℕ) : ℝ) ^ i) S j t
      (fun i _ => abs_iter_cosN _ (Nat.cast_nonneg _) i t) hS
    have h2 := abs_iter_mul_le (contDiff_sinN ((6 * (l + 1) : ℕ) : ℝ)) (contDiff_sinP w) (fun i => ((6 * (l + 1) : ℕ) : ℝ) ^ i) S j t
      (fun i _ => abs_iter_sinN _ (Nat.cast_nonneg _) i t) hS
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
def AprOK (n : ℕ) (S P : ℕ → ℕ) : Prop :=
  1024 ≤ S 0 ∧ (∀ j < 8, ∑ i ∈ Finset.range (j + 1), j.choose i * Zn n * S (j - i) ≤ S (j + 1) * 2 ^ 24) ∧
  ∀ j < 8, (XYD j).2.2 * (3 * (∑ i ∈ Finset.range (j + 1 + 1), (j + 1).choose i * 3 ^ i * S (j + 1 - i)) +
      ∑ i ∈ Finset.range j, (j + 1).choose (i + 1 + 1) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1))) ≤ 3 * (j + 1) * (XYD j).1 * P j ∧
    (XYD j).2.2 * (3 * (∑ i ∈ Finset.range (j + 1), j.choose i * 3 ^ i * S (j - i)) +
      ∑ i ∈ Finset.range j, j.choose (i + 1) * 3 ^ (i + 1) * P (j - (i + 1))) ≤ (XYD j).2.1 * P j
instance (n : ℕ) (S P : ℕ → ℕ) : Decidable (AprOK n S P) := by unfold AprOK; infer_instance
theorem AprOK.apri {n : ℕ} {S P : ℕ → ℕ} (h : AprOK n S P) :
    Apri ((Zn n : ℝ) / 2 ^ 24) (fun j => (S j : ℝ) / 1024) (fun j => (P j : ℝ) / 1024) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [le_div_iff₀ (by norm_num), one_mul]
    exact_mod_cast h0
  · have h3 : ((∑ i ∈ Finset.range (j + 1), j.choose i * Zn n * S (j - i) : ℕ) : ℝ) ≤ ((S (j + 1) * 2 ^ 24 : ℕ) : ℝ) := by exact_mod_cast h1 j hj
    push_cast at h3
    have e : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((Zn n : ℝ) / 2 ^ 24) * ((S (j - i) : ℝ) / 1024) =
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Zn n : ℝ) * (S (j - i) : ℝ)) / (2 ^ 24 * 1024) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    ring
  · obtain ⟨hX, hY, hD, hXY⟩ := XYD_ok j
    obtain ⟨h3, h4⟩ := h2 j hj
    generalize (XYD j).1 = X at *
    generalize (XYD j).2.1 = Y at *
    generalize (XYD j).2.2 = D at *
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    refine ⟨(X : ℝ) / D, (Y : ℝ) / D, by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      exact_mod_cast hXY
    · have h5 : ((D * (3 * (∑ i ∈ Finset.range (j + 1 + 1), (j + 1).choose i * 3 ^ i * S (j + 1 - i)) +
          ∑ i ∈ Finset.range j, (j + 1).choose (i + 1 + 1) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1))) : ℕ) : ℝ) ≤
          ((3 * (j + 1) * X * P j : ℕ) : ℝ) := by exact_mod_cast h3
      have e : ∀ i : ℕ, j + 1 - (i + 1 + 1) = j - (i + 1) := fun i => by omega
      push_cast at h5
      simp only [e]
      simp only [mul_div_assoc', ← Finset.sum_div, ← add_div]
      rw [show 3 * ((j : ℝ) + 1) * X / D * (P j : ℝ) / 1024 = (3 * ((j : ℝ) + 1) * X * P j) / D / 1024 by ring]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [le_div_iff₀ hD', mul_comm]
      exact h5
    · have h5 : ((D * (3 * (∑ i ∈ Finset.range (j + 1), j.choose i * 3 ^ i * S (j - i)) +
          ∑ i ∈ Finset.range j, j.choose (i + 1) * 3 ^ (i + 1) * P (j - (i + 1))) : ℕ) : ℝ) ≤ ((Y * P j : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at h5
      simp only [mul_div_assoc', ← Finset.sum_div, ← add_div]
      rw [show (Y : ℝ) / D * (P j : ℝ) / 1024 = (Y * P j : ℝ) / D / 1024 by ring]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [le_div_iff₀ hD', mul_comm]
      exact h5
def aprS (n : ℕ) : List ℕ :=
  match n with
  | 1 => [1024, 3715, 17192, 93034, 568732, 3844907, 28333093, 225184609, 1914679953]
  | 3 => [1024, 6434, 46860, 381717, 3409401, 32950212, 341278637, 3760472603, 43825826321]
  | 4 => [1024, 7430, 61336, 560247, 5568865, 59555110, 679474205, 8216572383, 104760766302]
  | 7 => [1024, 9829, 104165, 1198248, 14792531, 194362104, 2700790566, 39489247048, 605024410715]
  | 9 => [1024, 11144, 132422, 1694822, 23142746, 334778388, 5102086753, 81554031751, 1362212242206]
  | 12 => [1024, 12868, 174573, 2530026, 38872473, 629481070, 10693413451, 189836197314, 3510566976252]
  | _ => []
def aprP (n : ℕ) : List ℕ :=
  match n with
  | 1 => [8484, 76355, 939849, 14845549, 291058327, 6879505050, 196242127068, 6517826759020]
  | 3 => [11883, 106945, 1426051, 23821605, 482033092, 11568536914, 332148903444, 11058708908771]
  | 4 => [13128, 118150, 1619095, 27672435, 568621676, 13767764891, 397065078308, 13246403794043]
  | 7 => [16127, 145140, 2117067, 38367630, 823899445, 20530590118, 602078969541, 20258987321422]
  | 9 => [17770, 163633, 2440466, 45634429, 1006132836, 25560650781, 759124023131, 25731433265895]
  | 12 => [19925, 200483, 3122304, 60037188, 1364245636, 36278794019, 1088363820564, 37313250818246]
  | _ => []
theorem apr_all : ∀ n ∈ ([1, 3, 4, 7, 9, 12] : List ℕ), AprOK n (fun j => (aprS n).getD j 0) (fun j => (aprP n).getD j 0) := by decide +kernel
def apW (r : IntWave) (j : ℕ) : ℕ :=
  nsq (r.c.1.natAbs ^ 2 + r.c.2.natAbs ^ 2) * (aprP (nn r)).getD j 0 +
    ∑ l ∈ Finset.range 3, (nsq ((r.α.getD l (0, 0)).1.natAbs ^ 2 + (r.α.getD l (0, 0)).2.natAbs ^ 2) +
      nsq ((r.β.getD l (0, 0)).1.natAbs ^ 2 + (r.β.getD l (0, 0)).2.natAbs ^ 2)) *
      ∑ i ∈ Finset.range (j + 1), j.choose i * (6 * (l + 1)) ^ i * (aprS (nn r)).getD (j - i) 0
theorem apW_ge {r : IntWave} (hr : RowOK r) (hn : RowN r) (j : ℕ) (hj : j < 8) (t : ℝ) :
    ‖iteratedDeriv j (wt r.toCoef) t‖ * 2 ^ 30 ≤ (apW r j : ℝ) := by
  have h := (apr_all _ hn).apri.wave (le_Zn r) j hj t
  have hd : r.toCoef.deg = 3 := hr.1
  rw [hd] at h
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 30)
  refine h1.trans ?_
  rw [add_mul, Finset.sum_mul, apW]
  push_cast
  refine add_le_add ?_ (Finset.sum_le_sum fun l _ => ?_)
  · have h2 := mul_le_mul_of_nonneg_right (norm_coef20 r.c) (Nat.cast_nonneg ((aprP (nn r)).getD j 0) : (0 : ℝ) ≤ _)
    refine le_trans (le_of_eq ?_) h2
    rw [show r.toCoef.c = coef20 r.c from rfl]
    ring
  · have h2 := add_le_add (norm_coef20 (r.α.getD l (0, 0))) (norm_coef20 (r.β.getD l (0, 0)))
    have h3 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (6 * ((l : ℝ) + 1)) ^ i * (((aprS (nn r)).getD (j - i) 0 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    refine le_trans (le_of_eq ?_) h4
    rw [show r.toCoef.α l = coef20 (r.α.getD l (0, 0)) from rfl, show r.toCoef.β l = coef20 (r.β.getD l (0, 0)) from rfl]
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
theorem apW_sum (T : List IntWave) (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (i : ℕ) (ch : Bool) (j : ℕ) (hj : j < 8) (t : ℝ) :
    wsum (gw i ch) T j t * 2 ^ 54 ≤ (((T.map fun r => wN i ch r * apW r j).sum : ℕ) : ℝ) := by
  induction T with
  | nil => simp [wsum]
  | cons r T ih =>
    have h1 := ih fun r' h => hT r' (by simp [h])
    obtain ⟨h2, h3⟩ := hT r (by simp)
    have h4 := mul_le_mul (gw_le h2 i ch) (apW_ge h2 h3 j hj t) (by positivity) (Nat.cast_nonneg _)
    rw [wsum_cons, List.map_cons, List.sum_cons]
    push_cast at h1 ⊢
    nlinarith
theorem size5_all : ∀ n ∈ ([1, 3, 4, 7, 9, 12] : List ℕ), (aprP n).getD 5 0 ≤ 35430000 * 1024 := by decide
theorem size5 {r : IntWave} (hn : RowN r) (t : ℝ) : |Pd r.toCoef 5 t| ≤ ((35430000 : ℕ) : ℝ) := by
  refine ((apr_all _ hn).apri.pol (le_Zn r) 5 (by norm_num) t).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast size5_all _ hn
end
end E99Hoop.Slim.S04.FB_.A8
end

section -- E99Hoop.Slim.S04.Tip5Def
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04.Tip5
noncomputable section
def qB (C : StepConst) (C5 : StepConst5) (Z : ℝ) : ℝ :=
  C5.c50 + 4 * (Z * C5.c41) + 6 * (Z ^ 2 * C5.c32 + Z * C.c31) + 4 * (Z ^ 3 * C5.c23 + 3 * Z ^ 2 * C.c22 + Z * C.c21) +
    (Z ^ 4 * C5.c14 + 6 * Z ^ 3 * C.c13 + 7 * Z ^ 2 * C.c12 + Z * C.c11)
def qZ (C : StepConst) (C5 : StepConst5) (Z : ℝ) : ℝ :=
  C5.c41 + 4 * (C.c31 + Z * C5.c32) + 6 * (C.c21 + 3 * Z * C.c22 + Z ^ 2 * C5.c23) + 4 * (C.c11 + 7 * Z * C.c12 + 6 * Z ^ 2 * C.c13 + Z ^ 3 * C5.c14) +
    (C.c01 + 15 * Z * C.c02 + 25 * Z ^ 2 * C.c03 + 10 * Z ^ 3 * C.c04 + Z ^ 4 * C5.c05)
def sideT (ws : List WaveCoef) (O m : R2d) (δ B t : ℝ) : ℝ := sideVal ws (O + rot t m) (t + δ) B
def Rad (m : R2d) (δ B P Q : ℝ) : Prop :=
  2 * ‖m - (1 / 2 : ℝ) • e (δ - B)‖ ≤ P ∧ 2 * ‖m + (1 / 2 : ℝ) • e (δ - B)‖ ≤ Q ∧ 2 * ‖m - (1 / 2 : ℝ) • e (δ + B)‖ ≤ Q ∧
    2 * ‖m + (1 / 2 : ℝ) • e (δ + B)‖ ≤ P
def Near (Z₁ Z₂ : ℝ) (m : R2d) (δ B : ℝ) (m' : R2d) (δ' B' u w : ℝ) : Prop :=
  |δ - δ'| + |B - B'| ≤ u ∧ 2 * ‖m - m'‖ + u ≤ w ∧ ((Rad m δ B Z₁ Z₂ ∧ Rad m' δ' B' Z₁ Z₂) ∨ (Rad m δ B Z₂ Z₁ ∧ Rad m' δ' B' Z₂ Z₁))
def mY (R A₂ θ : ℝ) : R2d := (R * Real.cos A₂) • e (θ + A₂)
def dY (A₂ θ : ℝ) : ℝ := θ + A₂ + π / 2
def mX (R A₁ θ : ℝ) : R2d := (R * Real.cos A₁) • e (θ - A₁)
def dX (A₁ θ : ℝ) : ℝ := θ - A₁ + π / 2
def mF (R A₁ A₂ θ : ℝ) : R2d := (R * Real.cos (π - A₁ - A₂)) • e (θ + π + A₂ - A₁)
def dF (A₁ A₂ θ : ℝ) : ℝ := θ + π + A₂ - A₁ + π / 2
def op (R A : ℝ) : ℝ := Real.arccos (R * Real.sin A)
def three (ws : List WaveCoef) (O v : R2d) (R A₁ A₂ θ t : ℝ) : ℝ :=
  sideT ws O (mY R A₂ θ + v) (dY A₂ θ) (op R A₂) t + sideT ws O (mF R A₁ A₂ θ + v) (dF A₁ A₂ θ) (op R (π - A₁ - A₂)) t +
    sideT ws O (mX R A₁ θ + v) (dX A₁ θ) (op R A₁) t
def TipNear (Z₁ Z₂ α₀ α b₁ b₂ U W : ℝ) : Prop :=
  ∃ (θ : ℝ) (v : R2d) (u₁ u₂ u₃ w₁ w₂ w₃ : ℝ),
    Near Z₁ Z₂ (mY (circR α) (α + b₂) 0) (dY (α + b₂) 0) (op (circR α) (α + b₂)) (mY (circR α₀) α₀ θ + v) (dY α₀ θ) (op (circR α₀) α₀) u₁ w₁ ∧
    Near Z₁ Z₂ (mF (circR α) (α + b₁) (α + b₂) 0) (dF (α + b₁) (α + b₂) 0) (op (circR α) (π - (α + b₁) - (α + b₂)))
      (mF (circR α₀) α₀ α₀ θ + v) (dF α₀ α₀ θ) (op (circR α₀) (π - α₀ - α₀)) u₂ w₂ ∧
    Near Z₁ Z₂ (mX (circR α) (α + b₁) 0) (dX (α + b₁) 0) (op (circR α) (α + b₁)) (mX (circR α₀) α₀ θ + v) (dX α₀ θ) (op (circR α₀) α₀) u₃ w₃ ∧
    u₁ + u₂ + u₃ ≤ U ∧ w₁ + w₂ + w₃ ≤ W
def TurnB (ws : List WaveCoef) (α b₁ b₂ D : ℝ) : Prop :=
  ∀ O : R2d, ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun t : ℝ => fL ws O α t (2 * b₁) (2 * b₂)) F1 F2 F3 F4 ∧ ∀ t : ℝ, |F4 t| ≤ D
structure TipK where
  zero : Bool
  ka : ℕ
  kb : ℕ
namespace TipK
variable (K : TipK)
def da (α : ℝ) : ℝ := if K.zero = true then α - π / 6 else π / 3 - α
def Reg (α s : ℝ) : Prop := if K.zero = true then α ≤ π / 6 + π / 180 ∧ s ≤ π / 180 else 3 * π / 10 ≤ α
def bd (α s : ℝ) : ℝ := (K.ka : ℝ) * K.da α + (K.kb : ℝ) * s
def Ok (ws : List WaveCoef) : Prop :=
  ∀ α b₁ b₂ : ℝ, AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)) → K.Reg α (b₁ + b₂) → TurnB ws α b₁ b₂ (K.bd α (b₁ + b₂))
end TipK
def errT (D Mc : ℝ) (n : ℕ) (d Kx νx Ky : ℝ) : ℝ := 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * D + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * Mc
def sTop (p : Pan) : ℕ := (p.toRec 0).u₁ + (p.toRec 0).v₁
end
end E99Hoop.Slim.S04.Tip5
namespace E99Hoop.Slim.S04
noncomputable section
def Pan.ErrT (p : Pan) (C : StepConst) (K : Tip5.TipK) (m' : ℕ) : Prop :=
  0 < p.n ∧ 0 < p.g ∧ p.a ≤ 2 ^ 20 ∧ p.j₀ ≤ p.j₁ ∧ p.k₀ ≤ p.k₁ ∧ 2 * p.a + p.g * (p.hx + p.hy) ≤ 4 * 2 ^ 20 ∧
    K.Reg (π / 6 + ang p.a) (ang (Tip5.sTop p)) ∧ ∃ M₁ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₃ ∧
    SideLe C (circR (π / 6 + ang p.a)) (ang (2 ^ 20 + p.a + p.g * min p.lx p.ly)) (ang (2 ^ 20 + p.a + p.g * max p.hx p.hy)) M₁ ∧
    SideLe C (circR (π / 6 + ang p.a)) (ang (4 * 2 ^ 20 - (2 * p.a + p.g * (p.hx + p.hy)))) (ang (4 * 2 ^ 20 - (2 * p.a + p.g * (p.lx + p.ly)))) M₃ ∧
    (m' : ℝ) / 2 ^ 60 + Tip5.errT (K.bd (π / 6 + ang p.a) (ang (Tip5.sTop p))) (M₁ + M₃) p.n (2 * ang p.g) ((p.Kx : ℝ) / 1152) ((p.νx : ℝ) / 9)
      ((p.Ky : ℝ) / 1152) ≤ (p.m : ℝ) / 2 ^ 60
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S02.KBnd
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.KBnd
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
open E99Hoop.Sound (wt derivSum_eq FourBounds)
open E99Hoop.Sound.Bounds (RowOK PolSize norm_k_sq wsum grid nodeOK Key spans RowN nn Zn nn_cast le_Zn div_cast_le polSize)
noncomputable section
def kn (n : ℕ) : ℕ :=
  match n with
  | 0 => 11000634
  | 1 => 10888660
  | 2 => 10575194
  | _ => 10086614
theorem kn_pos (n : ℕ) : 0 < kn n := by
  unfold kn
  split <;> norm_num
theorem kb_kn {n : ℕ} (hn : n ≤ 3) : kb s24 n = (kn n : ℝ) / (kn 0 : ℝ) := by
  interval_cases n
  · rw [Pos_.kb24_0]; norm_num [kn]
  · rw [Pos_.kb24_1]; norm_num [kn]
  · rw [Pos_.kb24_2]; norm_num [kn]
  · rw [Pos_.kb24_3]; norm_num [kn]
def gK (i : ℕ) (r : IntWave) : ℝ := (π * ‖r.toCoef.k‖) ^ i / (kb s24 r.p.natAbs * kb s24 r.q.natAbs)
def wK (i : ℕ) (r : IntWave) : ℕ := Zn (nn r) ^ i * 2 ^ 24 * (kn 0 * kn 0) / (2 ^ (24 * i) * (kn r.p.natAbs * kn r.q.natAbs)) + 1
def Row (r : IntWave) : Prop := r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5
instance (r : IntWave) : Decidable (Row r) := by unfold Row; infer_instance
theorem gK_nonneg {r : IntWave} (hr : Row r) (i : ℕ) : 0 ≤ gK i r := by
  have h1 := kb_s24_pos _ hr.1
  have h2 := kb_s24_pos _ hr.2.1
  have h3 := Real.pi_pos
  unfold gK
  positivity
theorem gK_le {r : IntWave} (hr : Row r) (i : ℕ) : gK i r * 2 ^ 24 ≤ (wK i r : ℝ) := by
  have h0 : 0 ≤ π * ‖r.toCoef.k‖ := by have := Real.pi_pos; positivity
  have h1 : (π * ‖r.toCoef.k‖) ^ i ≤ ((Zn (nn r) : ℝ) / 2 ^ 24) ^ i := pow_le_pow_left₀ h0 (le_Zn r) i
  have k0 : (0 : ℝ) < kn 0 := by exact_mod_cast kn_pos 0
  have k1 : (0 : ℝ) < kn r.p.natAbs := by exact_mod_cast kn_pos _
  have k2 : (0 : ℝ) < kn r.q.natAbs := by exact_mod_cast kn_pos _
  refine le_trans ?_ (div_cast_le _ _ (Nat.mul_pos (by positivity) (Nat.mul_pos (kn_pos _) (kn_pos _))))
  rw [gK, kb_kn hr.1, kb_kn hr.2.1]
  have h2 : (π * ‖r.toCoef.k‖) ^ i / ((kn r.p.natAbs : ℝ) / kn 0 * ((kn r.q.natAbs : ℝ) / kn 0)) * 2 ^ 24 ≤
      ((Zn (nn r) : ℝ) / 2 ^ 24) ^ i / ((kn r.p.natAbs : ℝ) / kn 0 * ((kn r.q.natAbs : ℝ) / kn 0)) * 2 ^ 24 := by gcongr
  refine h2.trans (le_of_eq ?_)
  push_cast
  rw [div_pow, ← pow_mul]
  field_simp
  norm_num
theorem derivSum_eq_wsum {T : List IntWave} (hT : ∀ r ∈ T, Row r) (j i : ℕ) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map (chg s24)) j i t = wsum (gK i) T j t := by
  rw [derivSum_eq, wsum, List.map_map, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun r hr => ?_
  have h3 : 0 < kb s24 r.p.natAbs * kb s24 r.q.natAbs := mul_pos (kb_s24_pos _ (hT r hr).1) (kb_s24_pos _ (hT r hr).2.1)
  simp only [Function.comp_apply, Pos_.k_chg, Pos_.iteratedDeriv_wt_chg, gK]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show r.toCoef.p = r.p from rfl, show r.toCoef.q = r.q from rfl, abs_of_pos h3]
  ring
theorem down {T : List IntWave} (hT : ∀ r ∈ T, Row r) (hN : ∀ r ∈ T, RowN r) (j : ℕ) (t : ℝ) : wsum (gK 0) T j t ≤ 10 / 36 * wsum (gK 1) T j t := by
  refine Sound.Bounds.wsum_le_wsum (10 / 36) (fun r hr => ?_) j t
  have h1 := norm_k_sq r.toCoef
  rw [show ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) from (nn_cast r).symm] at h1
  have h2 : 1 ≤ nn r := by
    have := hN r hr
    simp only [RowN, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have h3 : (1 : ℝ) ≤ nn r := by exact_mod_cast h2
  have h6 := Real.pi_gt_d4
  have h9 : 1154 / 1000 ≤ ‖r.toCoef.k‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1]
    linarith
  have h10 : 36 / 10 ≤ π * ‖r.toCoef.k‖ := by
    norm_num at h6
    nlinarith
  have h11 : gK 1 r = π * ‖r.toCoef.k‖ * gK 0 r := by simp only [gK]; ring
  have h12 := mul_le_mul_of_nonneg_right h10 (gK_nonneg (hT r hr) 0)
  rw [h11]
  linarith
theorem sum0 {T : List IntWave} {C : StepConst} (hF : FourBounds ((T.map IntWave.toCoef).map (chg s24)) C) (hT : ∀ r ∈ T, Row r)
    (hR : ∀ r ∈ T, RowOK r ∧ RowN r) {ns : List (ℤ × ℕ)} (hns : spans ns) {κ : Key} (hj : κ.j = 0) (hW : κ.W = T.map (wK 0)) (hok : ∀ n ∈ ns, nodeOK T [κ] n = true)
    (hM : 10 / 36 * C.c21 * 2 ^ 21 ≤ (κ.M : ℝ)) (t : ℝ) : derivSum ((T.map IntWave.toCoef).map (chg s24)) 0 0 t * 2 ^ 64 ≤ (κ.C : ℝ) := by
  have h := grid hns hok (fun r hr => (hR r hr).1) (fun r hr s => polSize (hR r hr).2 s) (fun r hr => gK_nonneg (hT r hr) 0) (wK 0) (fun r hr => gK_le (hT r hr) 0)
    (κ := κ) (by simp) (by rw [hj]; norm_num) hW hM (fun s => by
      rw [hj]
      exact (down hT (fun r hr => (hR r hr).2) (0 + 2) s).trans
        (mul_le_mul_of_nonneg_left ((derivSum_eq_wsum hT 2 1 s).symm.trans_le (hF.k21 s)) (by norm_num))) t
  rw [hj] at h
  rw [derivSum_eq_wsum hT]
  exact h
theorem raw24 : ∀ i ≤ 3, ∀ j ≤ 3, i + j ≤ 5 → 1 ≤ 1135 / 1000 * (kb s24 i * kb s24 j) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> first
    | (exfalso; omega)
    | (simp only [Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3]; norm_num)
theorem raw_le {T : List IntWave} (hT : ∀ r ∈ T, Row r) (j i : ℕ) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map (chg s24)) j i t ≤ 1135 / 1000 * derivSum (T.map IntWave.toCoef) j i t := by
  rw [derivSum_eq_wsum hT, Sound.Bounds.derivSum_eq_wsum]
  refine Sound.Bounds.wsum_le_wsum _ (fun r hr => ?_) j t
  obtain ⟨h1, h2, h3⟩ := hT r hr
  have h0 : 0 < kb s24 r.p.natAbs * kb s24 r.q.natAbs := mul_pos (kb_s24_pos _ h1) (kb_s24_pos _ h2)
  have hp := Real.pi_pos
  have h5 : 0 ≤ (π * ‖r.toCoef.k‖) ^ i := by positivity
  simp only [gK, Sound.Bounds.gw, Bool.false_eq_true, if_false, div_one]
  rw [div_le_iff₀ h0]
  have h6 := mul_le_mul_of_nonneg_left (raw24 _ h1 _ h2 h3) h5
  linarith
theorem row_R : ∀ r ∈ Num_.R15.tabS, Row r := by decide +kernel
theorem row_A : ∀ r ∈ W15b198.tableA, Row r := by decide +kernel
theorem deg_of {T : List IntWave} (h : ∀ r ∈ T, Row r) : ∀ w ∈ T.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5 := by
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr
def nodesR : List (ℤ × ℕ) := [(-2000, 124782), (122782, 182660), (305442, 269723), (575165, 269723), (829216, 254051), (1020865, 192162), (1213027, 211627),
  (1424654, 283678), (1708332, 283678), (1959386, 251054), (2141060, 186578), (2327638, 210153), (2537791, 286384), (2824175, 286384), (3060037, 235862),
  (3211784, 151747), (3355590, 143806)]
def nodesA : List (ℤ × ℕ) := [(-2000, 197983), (195983, 245226), (441209, 292097), (733306, 292097), (933476, 200170), (1057327, 125736), (1183063, 150255),
  (1333318, 241751), (1575069, 279534), (1854603, 279534), (2044929, 190326), (2161920, 118895), (2280815, 152807), (2433622, 241431), (2675053, 284284),
  (2959337, 284284), (3177240, 217903), (3392596, 215356)]
def kR : Key := ⟨0, Num_.R15.tabS.map (wK 0), 41131636, 5349555781375769968⟩
def kA : Key := ⟨0, W15b198.tableA.map (wK 0), 42145015, 5349555781375769968⟩
theorem spans_R : spans nodesR := ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem spans_A : spans nodesA := ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok_R : ∀ n ∈ nodesR, nodeOK Num_.R15.tabS [kR] n = true := List.all_eq_true.1 (by decide +kernel : nodesR.all (nodeOK Num_.R15.tabS [kR]) = true)
theorem ok_A : ∀ n ∈ nodesA, nodeOK W15b198.tableA [kA] n = true := List.all_eq_true.1 (by decide +kernel : nodesA.all (nodeOK W15b198.tableA [kA]) = true)
theorem split_chg {r a b : IntWave} (l l' : List IntWave) (h : Num_.R15.IsSum r a b) (hr : Row r) (j i : ℕ) (t : ℝ) :
    derivSum (((l ++ r :: l').map IntWave.toCoef).map (chg s24)) j i t ≤ derivSum (((l ++ a :: b :: l').map IntWave.toCoef).map (chg s24)) j i t := by
  have hp := Real.pi_pos
  have ea : kb s24 a.toCoef.p.natAbs * kb s24 a.toCoef.q.natAbs = kb s24 r.toCoef.p.natAbs * kb s24 r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.1, h.1.2.1]
  have eb : kb s24 b.toCoef.p.natAbs * kb s24 b.toCoef.q.natAbs = kb s24 r.toCoef.p.natAbs * kb s24 r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.2.2.1, h.1.2.2.2]
  have h1 : (π * ‖(chg s24 r.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (chg s24 r.toCoef)) t‖ ≤
      (π * ‖(chg s24 a.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (chg s24 a.toCoef)) t‖ +
      (π * ‖(chg s24 b.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (chg s24 b.toCoef)) t‖ := by
    rw [Pos_.k_chg, Pos_.k_chg, Pos_.k_chg, Pos_.iteratedDeriv_wt_chg, Pos_.iteratedDeriv_wt_chg, Pos_.iteratedDeriv_wt_chg, ea, eb, h.k_eq.1, h.k_eq.2, h.iter, add_div, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith
theorem sum_R (t : ℝ) : derivSum ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) 0 0 t ≤ 29 / 100 := by
  have a := sum0 (fourBounds_s24' (deg_of row_R) (E99Hoop.Sound.StepBounds.four Num_.R15.bounds)) row_R Num_.R15.rows spans_R (κ := kR) rfl rfl ok_R
    (by norm_num [scaleC, constR15, kR]) t
  have s : derivSum (((Num_.R15.pre ++ Num_.R15.wR :: Num_.R15.post).map IntWave.toCoef).map (chg s24)) 0 0 t ≤
      derivSum ((Num_.R15.tabS.map IntWave.toCoef).map (chg s24)) 0 0 t := split_chg Num_.R15.pre Num_.R15.post Num_.R15.isSum (by decide) 0 0 t
  rw [Num_.R15.tab_eq]
  exact s.trans (((le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)).2 a).trans (by norm_num [kR]))
theorem sum_A (t : ℝ) : derivSum ((W15b198.tableA.map IntWave.toCoef).map (chg s24)) 0 0 t ≤ 29 / 100 := by
  have a := sum0 (fourBounds_s24' (deg_of row_A) (E99Hoop.Sound.StepBounds.four stepBounds_A15)) row_A Num_.A15.rows spans_A (κ := kA) rfl rfl ok_A
    (by norm_num [scaleC, constA15, kA]) t
  exact ((le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)).2 a).trans (by norm_num [kA])
theorem row_R' : ∀ r ∈ W15b198.tableR, Row r := by decide +kernel
def gC (s : List ℤ) (T : List IntWave) : List (List WaveCoef) := (groupsI T).map fun g : List IntWave => g.map fun r : IntWave => chg s r.toCoef
theorem chg_conjNeg (s : List ℤ) (w : WaveCoef) : chg s w.conjNeg = (chg s w).conjNeg := by
  refine IntWave.waveCoef_ext rfl rfl ?_ rfl (fun j => ?_) fun j => ?_ <;>
  · simp only [chg, WaveCoef.conjNeg, Int.natAbs_neg, map_div₀, Complex.conj_ofReal]
    ring
theorem sum_gC (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (F : WaveCoef → ℝ) (hF : ∀ w : WaveCoef, F w.conjNeg = F w) :
    ((gC s T).flatten.map F).sum = (((T.map IntWave.toCoef).map (chg s)).map F).sum := by
  rw [show (gC s T).flatten = (groupsI T).flatten.map fun r : IntWave => chg s r.toCoef by rw [gC, List.map_flatten],
    List.map_map, (hT.map _).sum_eq, List.map_map, List.map_map, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, normI]
  split
  · rw [IntWave.toCoef_cn, chg_conjNeg, hF]
  · rfl
theorem derivSum_gC (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (j i : ℕ) (t : ℝ) :
    derivSum (gC s T).flatten j i t = derivSum ((T.map IntWave.toCoef).map (chg s)) j i t := by
  rw [derivSum_dTerm, derivSum_dTerm]
  exact sum_gC s hT (dTerm j i t) (dTerm_conjNeg j i t)
theorem gsum_gC (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (β : ℝ) :
    ((gC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum = derivSum ((T.map IntWave.toCoef).map (chg s)) 0 0 β := by
  rw [← derivSum_gC s hT]
  simp only [CT.norm_gw, derivSum, pow_zero, one_mul, iteratedDeriv_zero]
theorem ch_gC (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) {C : StepConst} (h : FourBounds ((T.map IntWave.toCoef).map (chg s)) C) {a b D : ℝ}
    (ha : ∀ t, derivSum ((T.map IntWave.toCoef).map (chg s)) 1 0 t ≤ a) (hb : ∀ t, derivSum ((T.map IntWave.toCoef).map (chg s)) 0 1 t ≤ b) (hD : a + b ≤ D) :
    ChBounds (gC s T).flatten C D := by
  have k := derivSum_gC s hT
  exact ⟨fun t => (k 4 0 t).le.trans (h.k40 t), fun t => (k 3 1 t).le.trans (h.k31 t), fun t => (k 2 2 t).le.trans (h.k22 t),
    fun t => (k 2 1 t).le.trans (h.k21 t), fun t => (k 1 3 t).le.trans (h.k13 t), fun t => (k 1 2 t).le.trans (h.k12 t), fun t => (k 1 1 t).le.trans (h.k11 t),
    fun t => (k 0 4 t).le.trans (h.k04 t), fun t => (k 0 3 t).le.trans (h.k03 t), fun t => (k 0 2 t).le.trans (h.k02 t), fun t => (k 0 1 t).le.trans (h.k01 t),
    fun t => by rw [k, k]; exact (add_le_add (ha t) (hb t)).trans hD⟩
theorem perm_R : GroupPerm W15b198.tableR := by
  unfold GroupPerm
  decide +kernel
theorem perm_A : GroupPerm W15b198.tableA := by
  unfold GroupPerm
  decide +kernel
theorem gsum24_R (β : ℝ) : ((gC s24 W15b198.tableR).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 29 / 100 := (gsum_gC s24 perm_R β).trans_le (sum_R β)
theorem gsum24_A (β : ℝ) : ((gC s24 W15b198.tableA).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 29 / 100 := (gsum_gC s24 perm_A β).trans_le (sum_A β)
theorem ch24_R : ChBounds (gC s24 W15b198.tableR).flatten constR15N24 (233 / 100) :=
  ch_gC s24 perm_R four_R15N24 (fun t => (raw_le row_R' 1 0 t).trans (mul_le_mul_of_nonneg_left (stepBounds_R15.h10 t) (by norm_num))) four_R15N24.k01
    (by norm_num [constR15, constR15N24])
theorem ch24_A : ChBounds (gC s24 W15b198.tableA).flatten constA15N24 (233 / 100) :=
  ch_gC s24 perm_A four_A15N24 (fun t => (raw_le row_A 1 0 t).trans (mul_le_mul_of_nonneg_left (stepBounds_A15.h10 t) (by norm_num))) four_A15N24.k01
    (by norm_num [constA15, constA15N24])
end
end E99Hoop.Slim.S02.KBnd
end

section -- E99Hoop.Slim.S18.Lev2Both
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
theorem const_chain (k : ℝ) : TurnH.Chain4 (fun _ : ℝ => k) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) :=
  ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _⟩
theorem prod_chain {F F1 F2 F3 F4 H H1 H2 H3 H4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) (k : TurnH.Chain4 H H1 H2 H3 H4) :
    ∃ P1 P2 P3 P4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => F s * H s) P1 P2 P3 P4 ∧ ∀ (s : ℝ) (c m : ℕ → ℝ),
      (F s = c 0 ∧ F1 s = c 1 ∧ F2 s = c 2 ∧ F3 s = c 3 ∧ F4 s = c 4) → (H s = m 0 ∧ H1 s = m 1 ∧ H2 s = m 2 ∧ H3 s = m 3 ∧ H4 s = m 4) →
        |P4 s| ≤ prod4 c m := by
  refine ⟨fun s => F1 s * H s + F s * H1 s, fun s => F2 s * H s + 2 * (F1 s * H1 s) + F s * H2 s,
    fun s => F3 s * H s + 3 * (F2 s * H1 s) + 3 * (F1 s * H2 s) + F s * H3 s,
    fun s => F4 s * H s + 4 * (F3 s * H1 s) + 6 * (F2 s * H2 s) + 4 * (F1 s * H3 s) + F s * H4 s, ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩, ?_⟩
  · exact (h.d1 s).mul (k.d1 s)
  · exact (((h.d2 s).mul (k.d1 s)).add ((h.d1 s).mul (k.d2 s))).congr_deriv (by ring)
  · exact ((((h.d3 s).mul (k.d1 s)).add (((h.d2 s).mul (k.d2 s)).const_mul 2)).add ((h.d1 s).mul (k.d3 s))).congr_deriv (by ring)
  · exact (((((h.d4 s).mul (k.d1 s)).add (((h.d3 s).mul (k.d2 s)).const_mul 3)).add (((h.d2 s).mul (k.d3 s)).const_mul 3)).add
      ((h.d1 s).mul (k.d4 s))).congr_deriv (by ring)
  · rintro s c m ⟨a0, a1, a2, a3, a4⟩ ⟨b0, b1, b2, b3, b4⟩
    show |F4 s * H s + 4 * (F3 s * H1 s) + 6 * (F2 s * H2 s) + 4 * (F1 s * H3 s) + F s * H4 s| ≤ prod4 c m
    rw [a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, prod4]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [neg_abs_le (c 4 * m 0), neg_abs_le (c 3 * m 1), neg_abs_le (c 2 * m 2), neg_abs_le (c 1 * m 3), neg_abs_le (c 0 * m 4)]
    · linarith only [le_abs_self (c 4 * m 0), le_abs_self (c 3 * m 1), le_abs_self (c 2 * m 2), le_abs_self (c 1 * m 3), le_abs_self (c 0 * m 4)]
theorem nsq (a b c t β γ : ℝ) : ‖a • e t + (b • J (e β) + c • J (e γ))‖ ^ 2 =
    a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b * Real.sin (β - t) - 2 * a * c * Real.sin (γ - t) + 2 * b * c * Real.cos (β - γ) := by
  rw [norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, J_zero_coord, J_one_coord, Real.sin_sub, Real.cos_sub]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq t + b ^ 2 * Real.sin_sq_add_cos_sq β + c ^ 2 * Real.sin_sq_add_cos_sq γ
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.W3.Stmt
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3
noncomputable section
structure K3 (F : Type) where
  c30 : F
  c21 : F
  c12 : F
  c03 : F
  c20 : F
  c11 : F
  c02 : F
  c10 : F
  c01 : F
structure Three (ws : List WaveCoef) (K : K3 ℝ) : Prop where
  k30 : ∀ t : ℝ, derivSum ws 3 0 t ≤ K.c30
  k21 : ∀ t : ℝ, derivSum ws 2 1 t ≤ K.c21
  k12 : ∀ t : ℝ, derivSum ws 1 2 t ≤ K.c12
  k03 : ∀ t : ℝ, derivSum ws 0 3 t ≤ K.c03
  k20 : ∀ t : ℝ, derivSum ws 2 0 t ≤ K.c20
  k11 : ∀ t : ℝ, derivSum ws 1 1 t ≤ K.c11
  k02 : ∀ t : ℝ, derivSum ws 0 2 t ≤ K.c02
  k10 : ∀ t : ℝ, derivSum ws 1 0 t ≤ K.c10
  k01 : ∀ t : ℝ, derivSum ws 0 1 t ≤ K.c01
def Interp3Stmt : Prop := ∀ (F F1 F2 F3 F4 : ℝ → ℝ) (M l : ℝ), TurnH.Chain4 F F1 F2 F3 F4 → F 0 = 0 → 0 < l → l < 1 →
  (∀ s : ℝ, 0 ≤ s → s ≤ 1 → |F3 s| ≤ M) → ∀ s : ℝ, l ≤ s → s ≤ 1 →
    F s ≤ s * (((1 - s) * (F l / l) + (s - l) * F 1) / (1 - l)) + M * (s * (s - l) * (1 - s)) / 6
def pr {F : Type} [Field F] (K : K3 F) (T b a r e2 e3 C2 C3 : F) : F :=
  2 * K.c30 * T ^ 3 + 6 * K.c21 * T ^ 2 * r + 6 * K.c12 * T * r ^ 2 + 2 * K.c03 * (a + b) * r ^ 2 + 6 * K.c20 * T * e2 +
    6 * K.c11 * (e2 * r + T * (2 * C2 + e2 + b ^ 2)) + 6 * K.c02 * r * (2 * C2 + e2 + b ^ 2) + 2 * K.c10 * e3 +
    2 * K.c01 * (2 * C3 + e3 + 3 * b * e2 + b ^ 3)
def SideCubStmt : Prop := ∀ (ws : List WaveCoef) (K : K3 ℝ), Three ws K → ∀ (m : R2d) (φ₀ p θ₀ τ : ℝ) (h h1 h2 h3 h4 B B1 B2 B3 B4 : ℝ → ℝ),
  TurnH.Chain4 h h1 h2 h3 h4 → TurnH.Chain4 B B1 B2 B3 B4 →
    ∃ S1 S2 S3 S4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => sideVal ws (m - h s • e (φ₀ + p * s)) (θ₀ + τ * s) (B s)) S1 S2 S3 S4 ∧
      ∀ s Tp Tm e2 e3 a C2 C3 rp rm : ℝ, |τ + B1 s| ≤ Tp → |τ - B1 s| ≤ Tm → |B2 s| ≤ e2 → |B3 s| ≤ e3 → 0 ≤ a →
        4 * (h1 s ^ 2 + (h s * p) ^ 2) ≤ a ^ 2 → |h2 s| + 2 * |h1 s| * |p| + |h s| * p ^ 2 ≤ C2 →
        |h3 s| + 3 * |h2 s| * |p| + 3 * |h1 s| * p ^ 2 + |h s| * |p| ^ 3 ≤ C3 → 0 ≤ rp → a ^ 2 + Tm ^ 2 ≤ rp ^ 2 → 0 ≤ rm → a ^ 2 + Tp ^ 2 ≤ rm ^ 2 →
          |S3 s| ≤ (pr K Tp Tm a rp e2 e3 C2 C3 + pr K Tm Tp a rm e2 e3 C2 C3) / 2
structure SB (F : Type) where
  U : F
  H1 : F
  H2 : F
  H3 : F
  e2 : F
  e3 : F
def SideBd (f : ℝ → ℝ) (n : SB ℝ) (b1 : ℝ) : Prop := ∃ h h1 h2 h3 h4 B B1 B2 B3 B4 : ℝ → ℝ, TurnH.Chain4 h h1 h2 h3 h4 ∧ TurnH.Chain4 B B1 B2 B3 B4 ∧
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → h s = f s ∧ B s = Real.arccos (f s) ∧ |f s| < 1 ∧ |f s| ≤ n.U ∧ |h1 s| ≤ n.H1 ∧ |h2 s| ≤ n.H2 ∧ |h3 s| ≤ n.H3 ∧
    |B1 s - b1| ≤ n.e2 ∧ |B2 s| ≤ n.e2 ∧ |B3 s| ≤ n.e3
def e3F {F : Type} [Field F] (S U H1 H2 H3 : F) : F := H3 / S + 3 * U * H1 * H2 / S ^ 3 + H1 ^ 3 * (1 + 2 * U ^ 2) / S ^ 5
def mkSB {F : Type} [Field F] (S u0 y1 y2 H3 z2 : F) : SB F :=
  let H2 : F := y2 + H3
  let H1 : F := y1 + H2
  let U : F := u0 + H1
  let e3 : F := e3F S U H1 H2 H3
  ⟨U, H1, H2, H3, z2 + e3, e3⟩
def shortZ {F : Type} [Field F] (S D b : F) : SB F :=
  mkSB S (1 / 2) (8661 / 10000 * b) ((b ^ 2 + 8 * D * b) / 2)
    ((4157 / 100 * D ^ 2 * b + 17321 / 10000 * b ^ 3 + (b ^ 3 + 80 * D ^ 3 + 12 * D * b ^ 2) * b) / 2) (4619 / 1000 * D * b)
def farZ {F : Type} [Field F] (S D t l : F) : SB F :=
  mkSB S (8661 / 10000) (l / 2) (8661 / 10000 * (D ^ 2 + 6 * D * t + t ^ 2))
    (11 / 20 * D ^ 3 + 2265 / 100 * D ^ 2 * t + 33 / 20 * D * t ^ 2 + t ^ 3 / 2 +
      (40 * D ^ 3 * t + 13 / 5 * D ^ 2 * t ^ 2 + 39 / 5 * D * t ^ 3 + 867 / 1000 * t ^ 4)) (13857 / 1000 * D * t)
def sideU {F : Type} [Field F] (S W b g : F) : SB F :=
  mkSB S (1 / 2) (28868 / 100000 * b) (b * (4 * g / 9 + b / 18))
    ((5334 / 1000 * W ^ 2 * b + 634 / 1000 * b ^ 3 + (b ^ 3 + 619 / 100 * W ^ 3 + 4206 / 1000 * W * b ^ 2) * b) / 2) (5133 / 10000 * b * g)
def ShortZStmt : Prop := ∀ S D b Δ β : ℝ, 0 ≤ Δ → Δ ≤ D → 0 ≤ β → β ≤ b → D ≤ 1 / 20 → b ≤ 1 / 20 → 0 < S → S ^ 2 ≤ 1 - (shortZ S D b).U ^ 2 →
  SideBd (fun s : ℝ => circR (π / 6 + Δ * s) * Real.sin (π / 6 + (Δ + β) * s)) (shortZ S D b) (-β)
def FarZStmt : Prop := ∀ S D t l Δ σ : ℝ, 0 ≤ Δ → Δ ≤ D → 0 ≤ σ → σ ≤ t → |σ - Δ| ≤ l → D ≤ 1 / 20 → t ≤ 1 / 10 → 0 < S → S ^ 2 ≤ 1 - (farZ S D t l).U ^ 2 →
  SideBd (fun s : ℝ => circR (π / 6 + Δ * s) * Real.sin (π / 3 + (2 * Δ + σ) * s)) (farZ S D t l) (Δ - σ)
def SideUStmt : Prop := ∀ S W b g w β γ : ℝ, 0 ≤ w → w ≤ W → 0 ≤ β → β ≤ b → 0 ≤ γ → γ ≤ g → 3 * w = β + γ → W ≤ 1 / 25 → 0 < S →
  S ^ 2 ≤ 1 - (sideU S W b g).U ^ 2 →
    SideBd (fun s : ℝ => circR (π / 3 - w * s) * Real.sin (π / 3 + (β - w) * s)) (sideU S W b g) (-(β / 3))
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.S04.V2.Chains
open Real
namespace E99Hoop.Slim.S04.V2
open E99Hoop.Slim.S18
namespace Chains
variable {a : ℝ}
theorem kt_d (h : Real.sin a ≠ 0) : HasDerivAt kt (-(1 + kt a ^ 2)) a :=
  ((Real.hasDerivAt_cos a).div (Real.hasDerivAt_sin a) h).congr_deriv (by
    unfold kt
    field_simp
    ring)
theorem kt2_d (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kt a ^ 2) (2 * kt a * -(1 + kt a ^ 2)) a :=
  ((kt_d h).mul (kt_d h)).congr_deriv (by ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq (kt x))
theorem circ_d (h : Real.sin a ≠ 0) : HasDerivAt circR (-(circR a * kt a)) a :=
  ((hasDerivAt_const a (1 : ℝ)).div ((Real.hasDerivAt_sin a).const_mul 2) (mul_ne_zero two_ne_zero h)).congr_deriv (by
    unfold circR kt
    field_simp
    ring)
theorem k0 (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kD a 0) (kD a 1) a := kt_d h
theorem k1 (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kD a 1) (kD a 2) a :=
  ((kt2_d h).const_add 1).neg.congr_deriv (by simp only [kD]; ring)
theorem k2 (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kD a 2) (kD a 3) a :=
  (((kt_d h).const_mul 2).mul ((kt2_d h).const_add 1)).congr_deriv (by simp only [kD]; ring)
theorem k3 (h : Real.sin a ≠ 0) : HasDerivAt (fun a : ℝ => kD a 3) (kD a 4) a :=
  ((((kt2_d h).const_add 1).const_mul 2).mul (((kt2_d h).const_mul 3).const_add 1)).neg.congr_deriv (by simp only [kD]; ring)
theorem sin_d (s : ℝ) : HasDerivAt (fun a : ℝ => Real.sin (a + s)) (Real.cos (a + s)) a :=
  ((hasDerivAt_id a).add_const s).sin.congr_deriv (mul_one _)
theorem cos_d (s : ℝ) : HasDerivAt (fun a : ℝ => Real.cos (a + s)) (-Real.sin (a + s)) a :=
  ((hasDerivAt_id a).add_const s).cos.congr_deriv (mul_one _)
theorem first (h : Real.sin a ≠ 0) (b : ℝ) : circR a * Real.sin (a + b) = (Real.cos b + kt a * Real.sin b) / 2 ∧
    circR a * Real.cos (a + b) = (kt a * Real.cos b - Real.sin b) / 2 := by
  rw [Real.sin_add, Real.cos_add]
  unfold circR kt
  constructor <;> field_simp
end Chains
open Chains
theorem levelChains : S18.LevelChainsStmt := by
  refine ⟨fun p q hs => ?_, fun a h => ⟨fun b => first h.ne' b, fun s => ?_⟩⟩
  · replace hs : ∀ a : ℝ, p ≤ a → a ≤ q → Real.sin a ≠ 0 := fun a h1 h2 => (hs a h1 h2).ne'
    refine ⟨⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩, fun b => ⟨⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩,
      ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩⟩, fun s => ⟨⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩,
      ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩⟩⟩ <;> have h := hs a h1 h2
    · exact circ_d h
    · exact ((circ_d h).mul (kt_d h)).neg.congr_deriv (by simp only [rD]; ring)
    · exact ((circ_d h).mul (((kt2_d h).const_mul 2).const_add 1)).congr_deriv (by simp only [rD]; ring)
    · exact (((circ_d h).mul (kt_d h)).mul (((kt2_d h).const_mul 6).const_add 5)).neg.congr_deriv (by simp only [rD, Pi.mul_apply]; ring)
    · exact (((k0 h).mul_const (Real.sin b)).const_add (Real.cos b)).div_const 2
    · exact ((k1 h).mul_const (Real.sin b)).div_const 2
    · exact ((k2 h).mul_const (Real.sin b)).div_const 2
    · exact ((k3 h).mul_const (Real.sin b)).div_const 2
    · exact (((k0 h).mul_const (Real.cos b)).sub_const (Real.sin b)).div_const 2
    · exact ((k1 h).mul_const (Real.cos b)).div_const 2
    · exact ((k2 h).mul_const (Real.cos b)).div_const 2
    · exact ((k3 h).mul_const (Real.cos b)).div_const 2
    · exact (((cos_d s).add ((k0 h).mul (sin_d s))).div_const 2).congr_deriv (by simp only [cF]; ring)
    · exact ((((sin_d s).neg.add ((k1 h).mul (sin_d s))).add ((k0 h).mul (cos_d s))).div_const 2).congr_deriv (by simp only [cF]; ring)
    · exact (((((cos_d s).neg.add ((k2 h).mul (sin_d s))).add (((k1 h).const_mul 2).mul (cos_d s))).sub ((k0 h).mul (sin_d s))).div_const 2).congr_deriv
        (by simp only [cF]; ring)
    · exact ((((((sin_d s).add ((k3 h).mul (sin_d s))).add (((k2 h).const_mul 3).mul (cos_d s))).sub (((k1 h).const_mul 3).mul (sin_d s))).sub
        ((k0 h).mul (cos_d s))).div_const 2).congr_deriv (by simp only [cF]; ring)
    · exact ((((k0 h).mul (cos_d s)).sub (sin_d s)).div_const 2).congr_deriv (by simp only [mF]; ring)
    · exact ((((cos_d s).neg.add ((k1 h).mul (cos_d s))).sub ((k0 h).mul (sin_d s))).div_const 2).congr_deriv (by simp only [mF]; ring)
    · exact (((((sin_d s).add ((k2 h).mul (cos_d s))).sub (((k1 h).const_mul 2).mul (sin_d s))).sub ((k0 h).mul (cos_d s))).div_const 2).congr_deriv
        (by simp only [mF]; ring)
    · exact ((((((cos_d s).add ((k3 h).mul (cos_d s))).sub (((k2 h).const_mul 3).mul (sin_d s))).sub (((k1 h).const_mul 3).mul (cos_d s))).add
        ((k0 h).mul (sin_d s))).div_const 2).congr_deriv (by simp only [mF]; ring)
  · rw [show 2 * a + s = a + (a + s) by ring]
    exact first h.ne' (a + s)
end E99Hoop.Slim.S04.V2
end

section -- E99Hoop.Slim.S04.V2.Paths
open Real E99Hoop.Sound
namespace E99Hoop.Slim.S04.V2
noncomputable section
namespace Paths_
def glue (p q : ℝ) (P F Q : ℝ → ℝ) (s : ℝ) : ℝ := if s < p then P s else if s ≤ q then F s else Q s
theorem glue_mid {p q s : ℝ} (P F Q : ℝ → ℝ) (h1 : p ≤ s) (h2 : s ≤ q) : glue p q P F Q s = F s := by
  rw [glue, if_neg (not_lt.2 h1), if_pos h2]
theorem glue_left {p q s : ℝ} {P F : ℝ → ℝ} (Q : ℝ → ℝ) (hpq : p ≤ q) (hP : P p = F p) (h : s ≤ p) : glue p q P F Q s = P s := by
  rcases h.lt_or_eq with h1 | h1
  · rw [glue, if_pos h1]
  · subst h1
    rw [glue_mid P F Q le_rfl hpq, hP]
theorem glue_right {p q s : ℝ} (P : ℝ → ℝ) {F Q : ℝ → ℝ} (hpq : p ≤ q) (hQ : Q q = F q) (h : q ≤ s) : glue p q P F Q s = Q s := by
  rcases h.lt_or_eq with h1 | h1
  · rw [glue, if_neg (not_lt.2 (hpq.trans h)), if_neg (not_le.2 h1)]
  · subst h1
    rw [glue_mid P F Q hpq le_rfl, hQ]
theorem hasDerivAt_glue {p q : ℝ} (hpq : p ≤ q) {P P' F F' Q Q' : ℝ → ℝ} (hP : ∀ s : ℝ, HasDerivAt P (P' s) s)
    (hF : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F (F' s) s) (hQ : ∀ s : ℝ, HasDerivAt Q (Q' s) s)
    (h1 : P p = F p) (h1' : P' p = F' p) (h2 : Q q = F q) (h2' : Q' q = F' q) (s : ℝ) :
    HasDerivAt (glue p q P F Q) (glue p q P' F' Q' s) s := by
  have hr : HasDerivWithinAt (glue p q P F Q) (glue p q P' F' Q' s) (Set.Ici s) s := by
    rcases lt_or_ge s p with h | h
    · rw [glue_left Q' hpq h1' h.le]
      refine (hP s).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_left Q hpq h1 h.le)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy
      exact glue_left Q hpq h1 (le_of_lt hy)
    · rcases lt_or_ge s q with k | k
      · rw [glue_mid P' F' Q' h k.le]
        refine (hF s h k.le).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_mid P F Q h k.le)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds k), self_mem_nhdsWithin] with y hy hy'
        exact glue_mid P F Q (h.trans hy') (le_of_lt hy)
      · rw [glue_right P' hpq h2' k]
        refine (hQ s).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_right P hpq h2 k)
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact glue_right P hpq h2 (k.trans hy)
  have hl : HasDerivWithinAt (glue p q P F Q) (glue p q P' F' Q' s) (Set.Iic s) s := by
    rcases lt_or_ge q s with h | h
    · rw [glue_right P' hpq h2' h.le]
      refine (hQ s).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_right P hpq h2 h.le)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with y hy
      exact glue_right P hpq h2 (le_of_lt hy)
    · rcases lt_or_ge p s with k | k
      · rw [glue_mid P' F' Q' k.le h]
        refine (hF s k.le h).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_mid P F Q k.le h)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds k), self_mem_nhdsWithin] with y hy hy'
        exact glue_mid P F Q (le_of_lt hy) (le_trans hy' h)
      · rw [glue_left Q' hpq h1' k]
        refine (hP s).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_left Q hpq h1 k)
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact glue_left Q hpq h1 (le_trans hy k)
  have h := hl.union hr
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h
def T3 (c a3 a4 : ℝ) (s : ℝ) : ℝ := a3 + a4 * (s - c)
def T2 (c a2 a3 a4 : ℝ) (s : ℝ) : ℝ := a2 + a3 * (s - c) + a4 / 2 * ((s - c) * (s - c))
def T1 (c a1 a2 a3 a4 : ℝ) (s : ℝ) : ℝ := a1 + a2 * (s - c) + a3 / 2 * ((s - c) * (s - c)) + a4 / 6 * ((s - c) * (s - c) * (s - c))
def T0 (c a0 a1 a2 a3 a4 : ℝ) (s : ℝ) : ℝ :=
  a0 + a1 * (s - c) + a2 / 2 * ((s - c) * (s - c)) + a3 / 6 * ((s - c) * (s - c) * (s - c)) + a4 / 24 * ((s - c) * (s - c) * (s - c) * (s - c))
theorem d_x (c s : ℝ) : HasDerivAt (fun y : ℝ => y - c) 1 s := (hasDerivAt_id' s).sub_const c
theorem d_x2 (c s : ℝ) : HasDerivAt (fun y : ℝ => (y - c) * (y - c)) (2 * (s - c)) s := by
  refine ((d_x c s).mul (d_x c s)).congr_deriv ?_
  ring
theorem d_x3 (c s : ℝ) : HasDerivAt (fun y : ℝ => (y - c) * (y - c) * (y - c)) (3 * ((s - c) * (s - c))) s := by
  refine ((d_x2 c s).mul (d_x c s)).congr_deriv ?_
  ring
theorem d_x4 (c s : ℝ) : HasDerivAt (fun y : ℝ => (y - c) * (y - c) * (y - c) * (y - c)) (4 * ((s - c) * (s - c) * (s - c))) s := by
  refine ((d_x3 c s).mul (d_x c s)).congr_deriv ?_
  ring
theorem d_T3 (c a3 a4 s : ℝ) : HasDerivAt (T3 c a3 a4) a4 s := by
  refine (((d_x c s).const_mul a4).const_add a3).congr_deriv ?_
  ring
theorem d_T2 (c a2 a3 a4 s : ℝ) : HasDerivAt (T2 c a2 a3 a4) (T3 c a3 a4 s) s := by
  refine ((((d_x c s).const_mul a3).const_add a2).add ((d_x2 c s).const_mul (a4 / 2))).congr_deriv ?_
  rw [T3]
  ring
theorem d_T1 (c a1 a2 a3 a4 s : ℝ) : HasDerivAt (T1 c a1 a2 a3 a4) (T2 c a2 a3 a4 s) s := by
  refine ((((d_x c s).const_mul a2).const_add a1).add ((d_x2 c s).const_mul (a3 / 2)) |>.add ((d_x3 c s).const_mul (a4 / 6))).congr_deriv ?_
  rw [T2]
  ring
theorem d_T0 (c a0 a1 a2 a3 a4 s : ℝ) : HasDerivAt (T0 c a0 a1 a2 a3 a4) (T1 c a1 a2 a3 a4 s) s := by
  refine ((((d_x c s).const_mul a1).const_add a0).add ((d_x2 c s).const_mul (a2 / 2)) |>.add ((d_x3 c s).const_mul (a3 / 6)) |>.add
    ((d_x4 c s).const_mul (a4 / 24))).congr_deriv ?_
  rw [T1]
  ring
theorem T3_c (c a3 a4 : ℝ) : T3 c a3 a4 c = a3 := by rw [T3]; ring
theorem T2_c (c a2 a3 a4 : ℝ) : T2 c a2 a3 a4 c = a2 := by rw [T2]; ring
theorem T1_c (c a1 a2 a3 a4 : ℝ) : T1 c a1 a2 a3 a4 c = a1 := by rw [T1]; ring
theorem T0_c (c a0 a1 a2 a3 a4 : ℝ) : T0 c a0 a1 a2 a3 a4 c = a0 := by rw [T0]; ring
end Paths_
open Paths_ in
theorem extendStmt : S18.ExtendStmt := by
  intro p q F F1 F2 F3 F4 hpq h
  refine ⟨glue p q (T0 p (F p) (F1 p) (F2 p) (F3 p) (F4 p)) F (T0 q (F q) (F1 q) (F2 q) (F3 q) (F4 q)),
    glue p q (T1 p (F1 p) (F2 p) (F3 p) (F4 p)) F1 (T1 q (F1 q) (F2 q) (F3 q) (F4 q)),
    glue p q (T2 p (F2 p) (F3 p) (F4 p)) F2 (T2 q (F2 q) (F3 q) (F4 q)),
    glue p q (T3 p (F3 p) (F4 p)) F3 (T3 q (F3 q) (F4 q)),
    glue p q (fun _ : ℝ => F4 p) F4 (fun _ : ℝ => F4 q), ⟨?_, ?_, ?_, ?_⟩, fun s h1 h2 => ⟨glue_mid _ _ _ h1 h2, glue_mid _ _ _ h1 h2,
      glue_mid _ _ _ h1 h2, glue_mid _ _ _ h1 h2, glue_mid _ _ _ h1 h2⟩⟩
  · exact hasDerivAt_glue hpq (d_T0 _ _ _ _ _ _) h.d1 (d_T0 _ _ _ _ _ _) (T0_c _ _ _ _ _ _) (T1_c _ _ _ _ _) (T0_c _ _ _ _ _ _) (T1_c _ _ _ _ _)
  · exact hasDerivAt_glue hpq (d_T1 _ _ _ _ _) h.d2 (d_T1 _ _ _ _ _) (T1_c _ _ _ _ _) (T2_c _ _ _ _) (T1_c _ _ _ _ _) (T2_c _ _ _ _)
  · exact hasDerivAt_glue hpq (d_T2 _ _ _ _) h.d3 (d_T2 _ _ _ _) (T2_c _ _ _ _) (T3_c _ _ _) (T2_c _ _ _ _) (T3_c _ _ _)
  · exact hasDerivAt_glue hpq (d_T3 _ _ _) h.d4 (d_T3 _ _ _) (T3_c _ _ _) rfl (T3_c _ _ _) rfl
namespace Paths_
def iv (c : ℝ → ℕ → ℝ) (a : ℝ) : ℝ := (√(1 - c a 0 ^ 2))⁻¹
def b2 (c : ℝ → ℕ → ℝ) (a : ℝ) : ℝ := -(c a 2 * iv c a + c a 0 * (c a 1 * c a 1) * (iv c a * iv c a * iv c a))
def b3 (c : ℝ → ℕ → ℝ) (a : ℝ) : ℝ :=
  -(c a 3 * iv c a + 3 * (c a 0 * c a 1 * c a 2) * (iv c a * iv c a * iv c a) +
    c a 1 * c a 1 * c a 1 * (1 + 2 * (c a 0 * c a 0)) * (iv c a * iv c a * iv c a * iv c a * iv c a))
def b4 (c : ℝ → ℕ → ℝ) (a : ℝ) : ℝ :=
  -(c a 4 * iv c a + c a 0 * (4 * (c a 1 * c a 3) + 3 * c a 2 ^ 2) * iv c a ^ 3 + c a 2 * (6 * c a 1 ^ 2 * (1 + 2 * c a 0 ^ 2) * iv c a ^ 5) +
    c a 0 * (c a 1 ^ 4 * (9 + 6 * c a 0 ^ 2) * iv c a ^ 7))
theorem one_sub_pos {x : ℝ} (h : |x| < 1) : 0 < 1 - x ^ 2 := by
  have h1 := (sq_lt_one_iff_abs_lt_one x).2 h
  linarith
theorem iv_pos {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : 0 < iv c a := inv_pos.2 (Real.sqrt_pos.2 (one_sub_pos h))
theorem iv_sq {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : iv c a ^ 2 * (1 - c a 0 ^ 2) = 1 := by
  have h1 := one_sub_pos h
  rw [iv, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
theorem d_iv {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) (h0 : HasDerivAt (fun x : ℝ => c x 0) (c a 1) a) :
    HasDerivAt (iv c) (c a 0 * c a 1 * iv c a ^ 3) a := by
  have d1 : HasDerivAt (fun x : ℝ => 1 - c x 0 ^ 2) (-(2 * (c a 0 * c a 1))) a := by
    rw [show (fun x : ℝ => 1 - c x 0 ^ 2) = fun x : ℝ => 1 - c x 0 * c x 0 from funext fun x => by ring]
    refine ((h0.mul h0).const_sub 1).congr_deriv ?_
    ring
  refine ((d1.sqrt (one_sub_pos h).ne').inv (Real.sqrt_pos.2 (one_sub_pos h)).ne').congr_deriv ?_
  rw [iv]
  ring
theorem d_iv3 {c : ℝ → ℕ → ℝ} {a k : ℝ} (hi : HasDerivAt (iv c) (k * iv c a ^ 3) a) :
    HasDerivAt (fun x : ℝ => iv c x * iv c x * iv c x) (3 * k * iv c a ^ 5) a := by
  have h2 : HasDerivAt (fun x : ℝ => iv c x * iv c x) (2 * k * iv c a ^ 4) a := by
    refine (hi.mul hi).congr_deriv ?_
    ring
  refine (h2.mul hi).congr_deriv ?_
  ring
theorem d_iv5 {c : ℝ → ℕ → ℝ} {a k : ℝ} (hi : HasDerivAt (iv c) (k * iv c a ^ 3) a) :
    HasDerivAt (fun x : ℝ => iv c x * iv c x * iv c x * iv c x * iv c x) (5 * k * iv c a ^ 7) a := by
  have h4 : HasDerivAt (fun x : ℝ => iv c x * iv c x * iv c x * iv c x) (4 * k * iv c a ^ 6) a := by
    refine ((d_iv3 hi).mul hi).congr_deriv ?_
    ring
  refine (h4.mul hi).congr_deriv ?_
  ring
theorem aB1 (c : ℕ → ℝ) : S18.aB c 1 = -(c 1 / √(1 - c 0 ^ 2)) := rfl
theorem aB2 (c : ℕ → ℝ) : S18.aB c 2 = |c 2| / √(1 - c 0 ^ 2) + |c 0| * c 1 ^ 2 / √(1 - c 0 ^ 2) ^ 3 := rfl
theorem aB3 (c : ℕ → ℝ) : S18.aB c 3 =
    |c 3| / √(1 - c 0 ^ 2) + 3 * |c 0 * c 1 * c 2| / √(1 - c 0 ^ 2) ^ 3 + |c 1| ^ 3 * (1 + 2 * c 0 ^ 2) / √(1 - c 0 ^ 2) ^ 5 := rfl
theorem aB4 (c : ℕ → ℝ) : S18.aB c 4 =
    |c 4| / √(1 - c 0 ^ 2) + |c 0| * (4 * |c 1 * c 3| + 3 * c 2 ^ 2) / √(1 - c 0 ^ 2) ^ 3 + 6 * c 1 ^ 2 * |c 2| * (1 + 2 * c 0 ^ 2) / √(1 - c 0 ^ 2) ^ 5 +
      |c 0| * c 1 ^ 4 * (9 + 6 * c 0 ^ 2) / √(1 - c 0 ^ 2) ^ 7 := rfl
theorem ab {u k : ℝ} (hk : 0 ≤ k) : |u * k| = |u| * k := by rw [abs_mul, abs_of_nonneg hk]
theorem ab2 (x y : ℝ) : |-(x + y)| ≤ |x| + |y| := by
  rw [abs_neg]
  exact abs_add_le _ _
theorem ab3 (x y z : ℝ) : |-(x + y + z)| ≤ |x| + |y| + |z| := by
  rw [abs_neg]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
theorem ab4 (x y z w : ℝ) : |-(x + y + z + w)| ≤ |x| + |y| + |z| + |w| := by
  rw [abs_neg]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
theorem b2_le {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : |b2 c a| ≤ S18.aB (c a) 2 := by
  have hi := iv_pos h
  have e : S18.aB (c a) 2 = |c a 2| * iv c a + |c a 0| * (c a 1 ^ 2 * iv c a ^ 3) := by
    rw [aB2, iv]
    ring
  have e' : b2 c a = -(c a 2 * iv c a + c a 0 * (c a 1 ^ 2 * iv c a ^ 3)) := by
    rw [b2]
    ring
  rw [e, e']
  refine (ab2 _ _).trans (le_of_eq ?_)
  rw [ab hi.le, ab (by positivity)]
theorem b3_le {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : |b3 c a| ≤ S18.aB (c a) 3 := by
  have hi := iv_pos h
  have e : S18.aB (c a) 3 = |c a 3| * iv c a + |c a 0 * c a 1 * c a 2| * (3 * iv c a ^ 3) + |c a 1| ^ 3 * ((1 + 2 * c a 0 ^ 2) * iv c a ^ 5) := by
    rw [aB3, iv]
    ring
  have e' : b3 c a = -(c a 3 * iv c a + c a 0 * c a 1 * c a 2 * (3 * iv c a ^ 3) + c a 1 ^ 3 * ((1 + 2 * c a 0 ^ 2) * iv c a ^ 5)) := by
    rw [b3]
    ring
  rw [e, e']
  refine (ab3 _ _ _).trans (le_of_eq ?_)
  rw [ab hi.le, ab (u := c a 0 * c a 1 * c a 2) (by positivity), ab (u := c a 1 ^ 3) (by positivity), abs_pow]
theorem b4_le {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : |b4 c a| ≤ S18.aB (c a) 4 := by
  have hi := iv_pos h
  have e : S18.aB (c a) 4 = |c a 4| * iv c a + |c a 0| * (4 * |c a 1 * c a 3| + 3 * c a 2 ^ 2) * iv c a ^ 3 +
      |c a 2| * (6 * c a 1 ^ 2 * (1 + 2 * c a 0 ^ 2) * iv c a ^ 5) + |c a 0| * (c a 1 ^ 4 * (9 + 6 * c a 0 ^ 2) * iv c a ^ 7) := by
    rw [aB4, iv]
    ring
  have k : |4 * (c a 1 * c a 3) + 3 * c a 2 ^ 2| ≤ 4 * |c a 1 * c a 3| + 3 * c a 2 ^ 2 := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul 4, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ 3 * c a 2 ^ 2 by positivity)]
  rw [e, b4]
  refine (ab4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add (le_of_eq (ab hi.le)) ?_) (le_of_eq (ab (by positivity)))) (le_of_eq (ab (by positivity))))
  rw [ab (by positivity : (0 : ℝ) ≤ iv c a ^ 3), abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (abs_nonneg _)) (by positivity)
end Paths_
open Paths_ in
theorem arcPathStmt : S18.ArcPathStmt := by
  intro p q c hc hlt
  refine ⟨b2 c, b3 c, b4 c, ⟨fun a hp hq => ?_, fun a hp hq => ?_, fun a hp hq => ?_, fun a hp hq => ?_⟩,
    fun a hp hq => ⟨b2_le (hlt a hp hq), b3_le (hlt a hp hq), b4_le (hlt a hp hq)⟩⟩
  all_goals
    have h := hlt a hp hq
    have h0 : HasDerivAt (fun x : ℝ => c x 0) (c a 1) a := hc.d1 a hp hq
    have h1 : HasDerivAt (fun x : ℝ => c x 1) (c a 2) a := hc.d2 a hp hq
    have h2 : HasDerivAt (fun x : ℝ => c x 2) (c a 3) a := hc.d3 a hp hq
    have h3 : HasDerivAt (fun x : ℝ => c x 3) (c a 4) a := hc.d4 a hp hq
    have hi := d_iv h h0
    have k := iv_sq h
  · obtain ⟨n1, n2⟩ := abs_lt.1 h
    refine ((Real.hasDerivAt_arccos n1.ne' n2.ne).comp a h0).congr_deriv ?_
    show _ = S18.aB (c a) 1
    rw [aB1]
    ring
  · rw [show (fun x : ℝ => S18.aB (c x) 1) = fun x : ℝ => -(c x 1 * iv c x) from funext fun x => by rw [aB1, iv, div_eq_mul_inv]]
    refine ((h1.mul hi).neg).congr_deriv ?_
    rw [b2]
    ring
  · have h11 : HasDerivAt (fun x : ℝ => c x 1 * c x 1) (2 * (c a 1 * c a 2)) a := by
      refine (h1.mul h1).congr_deriv ?_
      ring
    have h011 : HasDerivAt (fun x : ℝ => c x 0 * (c x 1 * c x 1)) (c a 1 ^ 3 + 2 * (c a 0 * c a 1 * c a 2)) a := by
      refine (h0.mul h11).congr_deriv ?_
      ring
    refine (((h2.mul hi).add (h011.mul (d_iv3 hi))).neg).congr_deriv ?_
    rw [b3]
    linear_combination (c a 1 ^ 3 * iv c a ^ 3) * k
  · have h01 : HasDerivAt (fun x : ℝ => c x 0 * c x 1) (c a 1 ^ 2 + c a 0 * c a 2) a := by
      refine (h0.mul h1).congr_deriv ?_
      ring
    have h012 : HasDerivAt (fun x : ℝ => 3 * (c x 0 * c x 1 * c x 2)) (3 * ((c a 1 ^ 2 + c a 0 * c a 2) * c a 2 + c a 0 * c a 1 * c a 3)) a :=
      (h01.mul h2).const_mul 3
    have h11 : HasDerivAt (fun x : ℝ => c x 1 * c x 1) (2 * (c a 1 * c a 2)) a := by
      refine (h1.mul h1).congr_deriv ?_
      ring
    have h111 : HasDerivAt (fun x : ℝ => c x 1 * c x 1 * c x 1) (3 * (c a 1 ^ 2 * c a 2)) a := by
      refine (h11.mul h1).congr_deriv ?_
      ring
    have h00 : HasDerivAt (fun x : ℝ => 1 + 2 * (c x 0 * c x 0)) (4 * (c a 0 * c a 1)) a := by
      refine (((h0.mul h0).const_mul 2).const_add 1).congr_deriv ?_
      ring
    have hw : HasDerivAt (fun x : ℝ => c x 1 * c x 1 * c x 1 * (1 + 2 * (c x 0 * c x 0)))
        (3 * (c a 1 ^ 2 * c a 2) * (1 + 2 * (c a 0 * c a 0)) + c a 1 * c a 1 * c a 1 * (4 * (c a 0 * c a 1))) a := h111.mul h00
    refine ((((h3.mul hi).add (h012.mul (d_iv3 hi))).add (hw.mul (d_iv5 hi))).neg).congr_deriv ?_
    rw [b4]
    linear_combination (3 * c a 1 ^ 2 * c a 2 * iv c a ^ 3 + 4 * c a 0 * c a 1 ^ 4 * iv c a ^ 5) * k
end
end E99Hoop.Slim.S04.V2
end

section -- E99Hoop.Slim.S18.Lev2Far
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
namespace Far
theorem chain_cadd {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) (c : ℝ) : TurnH.Chain4 (fun s : ℝ => c + F s) F1 F2 F3 F4 :=
  ⟨fun s => (h.d1 s).const_add c, h.d2, h.d3, h.d4⟩
theorem chain_vadd {F F1 F2 F3 F4 : ℝ → R2d} (h : TurnH.Chain4 F F1 F2 F3 F4) (X : R2d) : TurnH.Chain4 (fun s : ℝ => X + F s) F1 F2 F3 F4 :=
  ⟨fun s => (h.d1 s).const_add X, h.d2, h.d3, h.d4⟩
theorem chain_ray {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) (v : R2d) : TurnH.Chain4 (fun s : ℝ => (-F s) • v) (fun s : ℝ => (-F1 s) • v)
    (fun s : ℝ => (-F2 s) • v) (fun s : ℝ => (-F3 s) • v) (fun s : ℝ => (-F4 s) • v) :=
  ⟨fun s => (h.d1 s).neg.smul_const v, fun s => (h.d2 s).neg.smul_const v, fun s => (h.d3 s).neg.smul_const v, fun s => (h.d4 s).neg.smul_const v⟩
theorem chain_prod {F F1 F2 F3 F4 G G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) (k : TurnH.Chain4 G G1 G2 G3 G4) :
    TurnH.Chain4 (fun s : ℝ => F s * G s) (fun s : ℝ => F1 s * G s + F s * G1 s) (fun s : ℝ => F2 s * G s + 2 * (F1 s * G1 s) + F s * G2 s)
      (fun s : ℝ => F3 s * G s + 3 * (F2 s * G1 s) + 3 * (F1 s * G2 s) + F s * G3 s)
      (fun s : ℝ => F4 s * G s + 4 * (F3 s * G1 s) + 6 * (F2 s * G2 s) + 4 * (F1 s * G3 s) + F s * G4 s) := by
  refine ⟨fun s => (h.d1 s).mul (k.d1 s), fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine (((h.d2 s).mul (k.d1 s)).add ((h.d1 s).mul (k.d2 s))).congr_deriv ?_
    ring
  · refine ((((h.d3 s).mul (k.d1 s)).add (((h.d2 s).mul (k.d2 s)).const_mul 2)).add ((h.d1 s).mul (k.d3 s))).congr_deriv ?_
    ring
  · refine (((((h.d4 s).mul (k.d1 s)).add (((h.d3 s).mul (k.d2 s)).const_mul 3)).add (((h.d2 s).mul (k.d3 s)).const_mul 3)).add ((h.d1 s).mul (k.d4 s))).congr_deriv ?_
    ring
theorem prod4_le (c m : ℕ → ℝ) : |c 4 * m 0 + 4 * (c 3 * m 1) + 6 * (c 2 * m 2) + 4 * (c 1 * m 3) + c 0 * m 4| ≤ prod4 c m := by
  have h0 := abs_le.1 (le_refl |c 4 * m 0|)
  have h1 := abs_le.1 (le_refl |c 3 * m 1|)
  have h2 := abs_le.1 (le_refl |c 2 * m 2|)
  have h3 := abs_le.1 (le_refl |c 1 * m 3|)
  have h4 := abs_le.1 (le_refl |c 0 * m 4|)
  rw [prod4]
  exact abs_le.2 ⟨by linarith only [h0.1, h1.1, h2.1, h3.1, h4.1], by linarith only [h0.2, h1.2, h2.2, h3.2, h4.2]⟩
theorem J_far (ψ θ : ℝ) : J (e (ψ + π / 2 + θ)) = -e (ψ + θ) := by
  rw [show ψ + π / 2 + θ = ψ + θ + π / 2 by ring]
  apply ext2
  · show -Real.sin (ψ + θ + π / 2) = -Real.cos (ψ + θ)
    rw [Real.sin_add_pi_div_two]
  · show Real.cos (ψ + θ + π / 2) = -Real.sin (ψ + θ)
    rw [Real.cos_add_pi_div_two]
theorem speed (ψ B n b Z : ℝ) {κ σ : ℝ} (hκ : κ = 1 ∨ κ = -1) (hσ : σ = 1 ∨ σ = -1) (hZ : 4 * n ^ 2 + b ^ 2 + 4 * (κ * σ) * n * b * Real.cos B = Z) :
    2 * ‖(-n) • e ψ + (σ * (1 / 2)) • ((κ * b) • J (e (ψ + π / 2 + κ * B)))‖ ≤ √Z := by
  have h1 : (-n) • e ψ + (σ * (1 / 2)) • ((κ * b) • J (e (ψ + π / 2 + κ * B))) = (-n) • e ψ + (-(σ * (1 / 2) * (κ * b))) • e (ψ + κ * B) := by
    rw [J_far]
    module
  have hc : Real.cos (ψ - (ψ + κ * B)) = Real.cos B := by
    rcases hκ with rfl | rfl
    · rw [show ψ - (ψ + 1 * B) = -B by ring, Real.cos_neg]
    · rw [show ψ - (ψ + -1 * B) = B by ring]
  have h2 : ‖(-n) • e ψ + (-(σ * (1 / 2) * (κ * b))) • e (ψ + κ * B)‖ ^ 2 = Z / 4 := by
    rw [norm_add_sq_real, norm_e_mul, norm_e_mul, sq_abs, sq_abs, inner_smul_left, inner_smul_right, inner_e_e, hc, ← hZ]
    simp only [conj_trivial]
    rcases hσ with rfl | rfl <;> rcases hκ with rfl | rfl <;> ring
  rw [h1]
  refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
  rw [mul_pow, h2]
  ring
theorem abs_pm {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) (x : ℝ) : |κ * x| = |x| := by
  rcases hκ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]
theorem n_far (ψ n σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {v : R2d} {a : ℝ} (h : ‖v‖ ≤ a) : 2 * ‖(-n) • e ψ + (σ * (1 / 2)) • v‖ ≤ 2 * |n| + a := by
  have h1 := norm_add_le ((-n) • e ψ) ((σ * (1 / 2)) • v)
  rw [norm_e_mul, abs_neg, norm_smul, Real.norm_eq_abs, abs_pm hσ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  linarith only [h, h1]
theorem far_step {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (O : R2d) (ψ : ℝ) {κ κ' σ : ℝ}
    (hκ : κ = 1 ∨ κ = -1) (hκ' : κ' = 1 ∨ κ' = -1) (hσ : σ = 1 ∨ σ = -1) {B B1 B2 B3 B4 N N1 N2 N3 N4 : ℝ → ℝ}
    (hB : TurnH.Chain4 B B1 B2 B3 B4) (hN : TurnH.Chain4 N N1 N2 N3 N4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun a : ℝ => stepU ws (ψ + π / 2 + κ * B a) (O + ((-N a) • e ψ + (σ * (1 / 2)) • e (ψ + π / 2 + κ' * B a)))) F1 F2 F3 F4 ∧
      ∀ a x2 x3 x4 Z : ℝ, |B2 a| ≤ x2 → |B3 a| ≤ x3 → |B4 a| ≤ x4 → 4 * N1 a ^ 2 + B1 a ^ 2 + 4 * (κ' * σ) * N1 a * B1 a * Real.cos (B a) = Z →
        |F4 a| ≤ quart C |B1 a| x2 x3 x4 (√Z) (2 * |N2 a| + ej2 |B1 a| x2) (2 * |N3 a| + ej3 |B1 a| x2 x3) (2 * |N4 a| + ej4 |B1 a| x2 x3 x4) := by
  have hp := chain_cadd (hB.const_mul κ) (ψ + π / 2)
  have hq := chain_cadd (hB.const_mul κ') (ψ + π / 2)
  obtain ⟨E1, E2, E3, E4, hE, bE⟩ := ePath _ _ _ _ _ hq
  have e1 : ∀ a : ℝ, E1 a = (κ' * B1 a) • J (e (ψ + π / 2 + κ' * B a)) := by
    intro a
    have h := (hasDerivAt_e (ψ + π / 2 + κ' * B a)).scomp a (hq.d1 a)
    exact (hE.d1 a).unique h
  have hy := chain_vadd ((chain_ray hN (e ψ)).add (chain_smul hE (σ * (1 / 2)))) O
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := quartStmt ws C hF hk _ _ _ _ _ _ _ _ _ _ hp hy
  refine ⟨F1, F2, F3, F4, hc, fun a x2 x3 x4 Z k2 k3 k4 hZ => ?_⟩
  obtain ⟨-, n2, n3, n4⟩ := bE a |B1 a| x2 x3 x4 (abs_pm hκ' _).le ((abs_pm hκ' _).le.trans k2) ((abs_pm hκ' _).le.trans k3) ((abs_pm hκ' _).le.trans k4)
  refine hb a _ _ _ _ _ _ _ _ (abs_pm hκ _).le ((abs_pm hκ _).le.trans k2) ((abs_pm hκ _).le.trans k3) ((abs_pm hκ _).le.trans k4) ?_
    (n_far ψ (N2 a) σ hσ n2) (n_far ψ (N3 a) σ hσ n3) (n_far ψ (N4 a) σ hσ n4)
  show 2 * ‖(-N1 a) • e ψ + (σ * (1 / 2)) • E1 a‖ ≤ √Z
  rw [e1]
  exact speed ψ (B a) (N1 a) (B1 a) Z hκ' hσ hZ
theorem sideVal_far (ws : List WaveCoef) (O v : R2d) (τ B n : ℝ) : sideVal ws (O + (-n) • v) τ B =
    1 / 2 * (stepU ws (τ + 1 * B) (O + ((-n) • v + (-1 * (1 / 2) : ℝ) • e (τ + -1 * B))) + stepU ws (τ + 1 * B) (O + ((-n) • v + (1 * (1 / 2) : ℝ) • e (τ + -1 * B))) +
      stepU ws (τ + -1 * B) (O + ((-n) • v + (-1 * (1 / 2) : ℝ) • e (τ + 1 * B))) + stepU ws (τ + -1 * B) (O + ((-n) • v + (1 * (1 / 2) : ℝ) • e (τ + 1 * B)))) := by
  have e1 : τ + 1 * B = τ + B := by ring
  have e2 : τ + -1 * B = τ - B := by ring
  have h1 : ∀ w : R2d, O + ((-n) • v + (-1 * (1 / 2) : ℝ) • w) = O + (-n) • v - (1 / 2 : ℝ) • w := fun w => by module
  have h2 : ∀ w : R2d, O + ((-n) • v + (1 * (1 / 2) : ℝ) • w) = O + (-n) • v + (1 / 2 : ℝ) • w := fun w => by module
  rw [e1, e2, h1, h1, h2, h2, sideVal]
  ring
theorem gs_far (ws : List WaveCoef) (O : R2d) {R c m a s ψ t b₁ b₂ : ℝ} (hR : R < 1) (hc : R * Real.sin (2 * a + s) = c) (hm : R * Real.cos (2 * a + s) = m)
    (hs : s = b₁ + b₂) (hψ : ψ = t + π + (b₂ - b₁)) :
    Gs ws O R (t + 2 * a + 2 * b₂) (t - 2 * a - 2 * b₁ + 2 * π) = sideVal ws (O + (-m) • e ψ) (ψ + π / 2) (Real.arccos c) + c * m + √3 / 12 := by
  have eA : (t - 2 * a - 2 * b₁ + 2 * π - (t + 2 * a + 2 * b₂)) / 2 = π - (2 * a + s) := by rw [hs]; ring
  have eM : (t + 2 * a + 2 * b₂ + (t - 2 * a - 2 * b₁ + 2 * π)) / 2 = ψ := by rw [hψ]; ring
  have eD : t - 2 * a - 2 * b₁ + 2 * π - (t + 2 * a + 2 * b₂) = 2 * (π - (2 * a + s)) := by rw [hs]; ring
  have eB : Bs R (π - (2 * a + s)) = Real.arccos c := by rw [Bs, if_pos hR, Real.sin_pi_sub, hc]
  have eC : R * Real.cos (π - (2 * a + s)) = -m := by rw [Real.cos_pi_sub, ← hm]; ring
  have eS : R ^ 2 / 2 * Real.sin (2 * (π - (2 * a + s))) = -(c * m) := by
    rw [Real.sin_two_mul, Real.cos_pi_sub, Real.sin_pi_sub, ← hc, ← hm]
    ring
  rw [Gs, eA, eM, eD, eB, eC, eS]
  ring
theorem circR_lt {a : ℝ} (h0 : π / 6 < a) (h1 : a ≤ π / 2) : 0 < Real.sin a ∧ 0 < circR a ∧ circR a < 1 := by
  have hpi := Real.pi_pos
  have h2 : 1 / 2 < Real.sin a := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [hpi]) h1 h0
  have h3 : 0 < 2 * Real.sin a := by linarith only [h2]
  refine ⟨by linarith only [h2], ?_, ?_⟩
  · rw [circR]
    exact one_div_pos.2 h3
  · rw [circR, div_lt_one h3]
    linarith only [h2]
theorem onFour_add {f g : ℝ → ℝ} {p q M N : ℝ} (hf : OnFour f p q M) (hg : OnFour g p q N) : OnFour (fun s : ℝ => f s + g s) p q (M + N) := by
  obtain ⟨F, eF, hF⟩ := hf
  obtain ⟨G, eG, hG⟩ := hg
  refine ⟨fun s => F s + G s, fun s h0 h1 => ?_, lf_add hF hG⟩
  show F s + G s = f s + g s
  rw [eF s h0 h1, eG s h0 h1]
end Far
open Far
theorem levFar (hE : ExtendStmt) (hA : ArcPathStmt) (hL : LevelChainsStmt) : LevFarStmt := by
  intro ws C hF hk O t b₁ b₂ p q M hp hpq hq hM
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = b₁ + b₂ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = t + π + (b₂ - b₁) := ⟨_, rfl⟩
  rw [← hs] at hM
  have hR : ∀ a : ℝ, p ≤ a → a ≤ q → 0 < Real.sin a ∧ 0 < circR a ∧ circR a < 1 := fun a h0 h1 => circR_lt (hp.trans_le h0) (h1.trans hq)
  obtain ⟨hL1, hL2⟩ := hL
  obtain ⟨-, -, hcm⟩ := hL1 p q fun a h0 h1 => (hR a h0 h1).1
  obtain ⟨hc, hm⟩ := hcm s
  have hv : ∀ a : ℝ, p ≤ a → a ≤ q → circR a * Real.sin (2 * a + s) = cF s a 0 ∧ circR a * Real.cos (2 * a + s) = mF s a 0 := fun a h0 h1 =>
    (hL2 a (hR a h0 h1).1).2 s
  have h1c : ∀ a : ℝ, p ≤ a → a ≤ q → |cF s a 0| < 1 := by
    intro a h0 h1
    obtain ⟨-, r0, r1⟩ := hR a h0 h1
    rw [← (hv a h0 h1).1, abs_mul, abs_of_pos r0]
    exact (mul_le_of_le_one_right r0.le (Real.abs_sin_le_one _)).trans_lt r1
  obtain ⟨B2, B3, B4, hB, bB⟩ := hA p q (cF s) hc h1c
  obtain ⟨G, G1, G2, G3, G4, cG, eG⟩ := hE p q _ _ _ _ _ hpq hB
  obtain ⟨K, K1, K2, K3, K4, cK, eK⟩ := hE p q _ _ _ _ _ hpq hc
  obtain ⟨N, N1, N2, N3, N4, cN, eN⟩ := hE p q _ _ _ _ _ hpq hm
  have hP : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hQ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨a1, a2, a3, a4, ca, ba⟩ := far_step hF hk O ψ (κ := 1) (κ' := -1) (σ := -1) hP hQ hQ cG cN
  obtain ⟨b1, b2, b3, b4, cb, bb⟩ := far_step hF hk O ψ (κ := 1) (κ' := -1) (σ := 1) hP hQ hP cG cN
  obtain ⟨c1, c2, c3, c4, cc, bc⟩ := far_step hF hk O ψ (κ := -1) (κ' := 1) (σ := -1) hQ hP hQ cG cN
  obtain ⟨d1, d2, d3, d4, cd, bd⟩ := far_step hF hk O ψ (κ := -1) (κ' := 1) (σ := 1) hQ hP hP cG cN
  have h3 : TurnH.Chain4 (fun _ : ℝ => √3 / 12) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) :=
    ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _⟩
  have hall := ((((((ca.add cb).add cc).add cd).const_mul (1 / 2)).add (chain_prod cK cN)).add h3)
  refine ⟨_, fun a h0 h1 => ?_, _, _, _, _, hall, fun a h0 h1 => ?_⟩
  · obtain ⟨v1, v2⟩ := hv a h0 h1
    have g1 : G a = Real.arccos (cF s a 0) := (eG a h0 h1).1
    have g2 : N a = mF s a 0 := (eN a h0 h1).1
    have g3 : K a = cF s a 0 := (eK a h0 h1).1
    show _ = Gs ws O (circR a) (t + 2 * a + 2 * b₂) (t - 2 * a - 2 * b₁ + 2 * π)
    rw [gs_far ws O (hR a h0 h1).2.2 v1 v2 hs hψ, sideVal_far, ← g1, ← g2, ← g3]
  · obtain ⟨g0, g1, g2, g3, g4⟩ := eG a h0 h1
    obtain ⟨n0, n1, n2, n3, n4⟩ := eN a h0 h1
    obtain ⟨k0, k1, k2, k3, k4⟩ := eK a h0 h1
    obtain ⟨x2, x3, x4⟩ := bB a h0 h1
    have hcos : Real.cos (G a) = cF s a 0 := by
      have h := abs_lt.1 (h1c a h0 h1)
      rw [g0]
      exact Real.cos_arccos h.1.le h.2.le
    rw [← g2] at x2
    rw [← g3] at x3
    rw [← g4] at x4
    have r1 := ba a _ _ _ (4 * mF s a 1 ^ 2 + aB (cF s a) 1 ^ 2 + 4 * mF s a 1 * aB (cF s a) 1 * cF s a 0) x2 x3 x4 (by rw [hcos, n1, g1]; ring)
    have r2 := bb a _ _ _ (4 * mF s a 1 ^ 2 + aB (cF s a) 1 ^ 2 - 4 * mF s a 1 * aB (cF s a) 1 * cF s a 0) x2 x3 x4 (by rw [hcos, n1, g1]; ring)
    have r3 := bc a _ _ _ (4 * mF s a 1 ^ 2 + aB (cF s a) 1 ^ 2 - 4 * mF s a 1 * aB (cF s a) 1 * cF s a 0) x2 x3 x4 (by rw [hcos, n1, g1]; ring)
    have r4 := bd a _ _ _ (4 * mF s a 1 ^ 2 + aB (cF s a) 1 ^ 2 + 4 * mF s a 1 * aB (cF s a) 1 * cF s a 0) x2 x3 x4 (by rw [hcos, n1, g1]; ring)
    rw [g1, n2, n3, n4] at r1 r2 r3 r4
    have r5 := abs_le.1 (prod4_le (cF s a) (mF s a))
    have kM := hM a h0 h1
    simp only [levF] at kM
    have j1 := abs_le.1 r1
    have j2 := abs_le.1 r2
    have j3 := abs_le.1 r3
    have j4 := abs_le.1 r4
    show |1 / 2 * (a4 a + b4 a + c4 a + d4 a) + (K4 a * N a + 4 * (K3 a * N1 a) + 6 * (K2 a * N2 a) + 4 * (K1 a * N3 a) + K a * N4 a) + 0| ≤ M
    rw [k0, k1, k2, k3, k4, n0, n1, n2, n3, n4]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [kM, j1.1, j2.1, j3.1, j4.1, r5.1]
    · linarith only [kM, j1.2, j2.2, j3.2, j4.2, r5.2]
theorem levelFour (h2 : LevShortStmt) (h3 : LevFarStmt) : LevelFourStmt := by
  intro ws C hF hk O t b₁ b₂ p q M₁ M₂ M₃ hp hpq hq hM
  have s1 := (h2 ws C hF hk O t b₂ p q M₁ hp hpq hq fun a h0 h1 => (hM a h0 h1).1).1
  have s2 := h3 ws C hF hk O t b₁ b₂ p q M₂ hp hpq hq fun a h0 h1 => (hM a h0 h1).2.1
  have s3 := (h2 ws C hF hk O t b₁ p q M₃ hp hpq hq fun a h0 h1 => (hM a h0 h1).2.2).2
  exact onFour_add (onFour_add s1 s2) s3
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.LevelAna
open E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
theorem sideFour_holds : SideFourStmt := sideFour quartStmt arcStmt
theorem cellLe_holds : CellLe := cellLe flStmt
end E99Hoop.Slim.S18
end

section -- E99Hoop.Box.Defs
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
def disk (R : ℝ) (o y : R2d) (s : ℝ) : Set R2d := Metric.closedBall (o + R • y) (R * s)
structure Lim (G : Set R2d) (R : ℕ → ℝ) (Y : ℕ → Finset R2d) (o : ℕ → R2d) (tri : ℕ → Finset (Finset R2d)) (μ : Measure R2d) : Prop where
  isOpen : IsOpen G
  sep : ∀ n, Sep (Y n : Set R2d)
  del : ∀ n, IsDelaunay (Y n) (tri n)
  top : Tendsto R atTop atTop
  clean : ∀ (y : R2d) (s : ℝ), 0 ≤ s → Metric.closedBall y s ⊆ G → ∀ᶠ n in atTop, CleanOn (tri n) (disk (R n) (o n) y s)
  weak : ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ G →
    Tendsto (fun n => (R n)⁻¹ * ∑ T ∈ tri n, exF T * f ((R n)⁻¹ • (centroid T - o n))) atTop (𝓝 (∫ x, f x ∂μ))
def FitsAt (R : ℕ → ℝ) (Y : ℕ → Finset R2d) (o : ℕ → R2d) (σ ε : ℝ) (d : ℕ → ℝ) (y : R2d) (s : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ oL : R2d, Fits (unitLattice (d n) oL) (Y n : Set R2d) (disk (R n) (o n) y s) σ (ε * (R n * s) ^ 2)
def FitsSlab (R : ℕ → ℝ) (Y : ℕ → Finset R2d) (o : ℕ → R2d) (σ ε : ℝ) (d : ℕ → ℝ) (x : R2d) (φ l a c ρ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ oL : R2d, Fits (unitLattice (d n) oL) (Y n : Set R2d)
    (slab (o n + R n • x) φ (R n * (l * ρ)) (R n * (a * ρ)) (R n * (c * ρ))) σ (ε * (R n * ρ) ^ 2)
structure Classes (G : Set R2d) (R : ℕ → ℝ) (Y : ℕ → Finset R2d) (o : ℕ → R2d) (μ : Measure R2d) where
  ι : Type
  countable : Countable ι
  E : ι → Set R2d
  part : Dens.IsPartition G E
  dir : ι → ℕ → ℝ
  far : ∀ i j, i ≠ j → Tendsto (fun n => R n * tiltDist (dir i n) (dir j n)) atTop atTop
  fits : ∀ᵐ x, ∀ i, x ∈ E i → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∃ d, FitsAt R Y o σ ε d x s ∧ Limit.Near R d (dir i)
  iso : ∃ C : ℝ, 0 ≤ C ∧ Dens.Iso G μ E C
instance {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {μ : Measure R2d} (K : Classes G R Y o μ) : Countable K.ι := K.countable
def ClassesExist : Prop :=
  ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ],
    G.Nonempty → Lim G R Y o tri μ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Classes G (R ∘ φ) (Y ∘ φ) (o ∘ φ) μ)
def CollarFits : Prop :=
  ∀ (l a c κ : ℝ), 0 < l → a < c → 0 < κ → ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0,
    ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ], Lim G R Y o tri μ →
      ∀ (K : Classes G R Y o μ) (x : R2d) (φ ρ : ℝ), 0 < ρ → slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ) ⊆ G →
        μ.real (slab x φ ((l + κ) * ρ) ((a - κ) * ρ) ((c + κ) * ρ)) < ϑ * ρ →
        ∃ d : ℕ → ℝ, FitsSlab R Y o σ ε d x φ l a c ρ ∧
          ∀ i, volume.real (slab x φ (l * ρ) (a * ρ) (c * ρ) \ K.E i) ≤ l * (c - a) * ρ ^ 2 → Limit.Near R d (K.dir i)
def SideFits : Prop :=
  ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ], Lim G R Y o tri μ →
    ∀ (K : Classes G R Y o μ) (j : K.ι) (x c : R2d) (φ : ℝ), x ∈ G → c ≠ 0 → ‖c‖⁻¹ • c = e (φ + π / 2) → Dens.FlatAt μ x c → Dens.FillsHalf (K.E j) x c →
      ∀ (l a c' σ ε η : ℝ), 0 < l → 0 < a → a < c' → 0 < σ → 0 < ε → 0 < η → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (K.dir j n) ≤ η) ∧ FitsSlab R Y o σ ε d x φ l a c' ρ
def PairFloor (b : ℝ) : Prop :=
  ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ], Lim G R Y o tri μ →
    ∀ (K : Classes G R Y o μ) (i j : K.ι) (x c : R2d), x ∈ G → i ≠ j → c ≠ 0 → Dens.FlatAt μ x c → Dens.FillsHalf (K.E i) x (-c) → Dens.FillsHalf (K.E j) x c →
      b * ‖c‖ ≤ 1
def LemmaA : Prop :=
  ∀ {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ], Lim G R Y o tri μ →
    ∀ (K : Classes G R Y o μ) (P L : K.ι) (x c : R2d), x ∈ G → P ≠ L → c ≠ 0 → Limit.Near R (K.dir P) (fun _ => 0) → Limit.Near R (K.dir L) (fun _ => π / 6) →
      Dens.FlatAt μ x c → Dens.FillsHalf (K.E L) x (-c) → Dens.FillsHalf (K.E P) x c → cStar * c 1 ≤ 1
def rect (Hb : ℝ) : Set R2d := {z | 0 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < Hb}
def band (y₁ y₂ : ℝ) : Set R2d := {z | 0 < z 0 ∧ z 0 < 1 ∧ y₁ < z 1 ∧ z 1 < y₂}
open Classical in
def exWith (𝒯 : Finset (Finset R2d)) (U : Set R2d) (g : Finset R2d → ℝ) : ℝ := ∑ T ∈ 𝒯 with centroid T ∈ U, exF T * g T
structure BoxLim (κ b M Hb : ℝ) (Y : ℕ → Finset R2d) (tri : ℕ → Finset (Finset R2d)) (a : ℕ → R2d) (ℓ H x : ℕ → ℝ) (μ : Measure R2d) where
  lim : Lim (rect Hb) ℓ Y a tri μ
  K : Classes (rect Hb) ℓ Y a μ
  Hb_ge : 4 * κ ≤ Hb
  Hb_le : Hb ≤ 200
  height : Tendsto (fun n => H n / ℓ n) atTop (𝓝 Hb)
  weakBox : ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (ℓ n)⁻¹ * exWith (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) fun T => f ((ℓ n)⁻¹ • (centroid T - a n))) atTop (𝓝 (∫ z, f z ∂μ))
  mass : μ.real Set.univ ≤ M
  supp : μ {z | ¬ (0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ Hb)} = 0
  P : K.ι
  L : K.ι
  ne : P ≠ L
  dirP : Limit.Near ℓ (K.dir P) fun _ => 0
  dirL : Limit.Near ℓ (K.dir L) fun n => π / 6 + x n
  areaP : volume.real (band (Hb - κ) Hb \ K.E P) ≤ κ / 16
  areaL : volume.real (band 0 κ \ K.E L) ≤ κ / 16
  massP : μ.real (band (Hb - κ) Hb) ≤ κ * b / 16
  massL : μ.real (band 0 κ) ≤ κ * b / 16
def BoxLimits : Prop :=
  ∃ c₂ > 0, ∀ (κ b M η η₂ : ℝ), 0 < κ → κ ≤ 1 / 100 → 0 < b → 0 ≤ M → 0 ≤ η → 0 ≤ η₂ → η₂ ≤ c₂ →
    ∀ (Y : ℕ → Finset R2d) (tri : ℕ → Finset (Finset R2d)) (a : ℕ → R2d) (ℓ H x : ℕ → ℝ), (∀ n, Sep (Y n : Set R2d)) → (∀ n, IsDelaunay (Y n) (tri n)) →
      (∀ n, 1 ≤ ℓ n) → Tendsto ℓ atTop atTop → (∀ n, |x n| ≤ 1 / 100) → (∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)) →
      (∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) ≤ M * ℓ n) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Hb : ℝ) (μ : Measure R2d), IsFiniteMeasure μ ∧
        Nonempty (BoxLim κ b M Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ)
structure Vert (κ b s Hb : ℝ) {ι : Type} (m : Measure R2d) (E : ι → Set R2d) (P L : ι) : Prop where
  κ_pos : 0 < κ
  b_pos : 0 < b
  s_pos : 0 < s
  height : 4 * κ ≤ Hb
  part : Dens.IsPartition (rect Hb) E
  iso : ∃ C : ℝ, 0 ≤ C ∧ Dens.Iso (rect Hb) m E C
  ne : P ≠ L
  areaP : volume.real (band (Hb - κ) Hb \ E P) ≤ κ / 16
  areaL : volume.real (band 0 κ \ E L) ≤ κ / 16
  massP : m.real (band (Hb - κ) Hb) ≤ κ * b / 16
  massL : m.real (band 0 κ) ≤ κ * b / 16
  priceAll : ∀ᵐ x ∂m, x ∈ rect Hb → ∀ (i j : ι) (c : R2d), i ≠ j → c ≠ 0 → Dens.FlatAt m x c → Dens.FillsHalf (E i) x (-c) → Dens.FillsHalf (E j) x c → b * ‖c‖ ≤ 1
  pricePL : ∀ᵐ x ∂m, x ∈ rect Hb → ∀ c : R2d, c ≠ 0 → Dens.FlatAt m x c → Dens.FillsHalf (E L) x (-c) → Dens.FillsHalf (E P) x c → s * c 1 ≤ 1
def VertFloor : Prop :=
  ∀ {κ b s Hb : ℝ} {ι : Type} [Countable ι] {m : Measure R2d} [IsFiniteMeasure m] {E : ι → Set R2d} {P L : ι}, Vert κ b s Hb m E P L → s ≤ 2 * b →
    s ≤ m.real (rect Hb)
def VertStrip : Prop :=
  ∀ {κ b s Hb : ℝ} {ι : Type} [Countable ι] {m : Measure R2d} [IsFiniteMeasure m] {E : ι → Set R2d} {P L : ι}, Vert κ b s Hb m E P L → s < 2 * b →
    m.real (rect Hb) ≤ s → ∃ lo hi : ℝ, 3 * κ / 4 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Hb - 3 * κ / 4 ∧ hi - lo ≤ s / b ∧ m (band 0 lo) = 0 ∧ m (band hi Hb) = 0
end
end E99Hoop.Box
end

section -- E99Hoop.Zigzag.Defs
open scoped EuclideanGeometry Topology
open Real Filter
namespace E99Hoop
namespace Zigzag
noncomputable section
structure Para where
  η : ℝ
  h : ℝ
  L : ℝ
  B : ℝ
  t : ℕ → ℝ
  H : ℕ → ℝ
  𝒰 : Ultrafilter ℕ
namespace Para
variable (S : Para)
def Win (n : ℕ) (α c : ℝ) : Prop :=
  ∃ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (ℓ : ℝ), 1 ≤ ℓ ∧ S.L ≤ S.h * ℓ ∧ ℓ * (1 + S.B) ≤ S.η * S.H n ∧
    IsWindow Y 𝒯 α ℓ S.h S.η (S.t n) ∧ windowEx 𝒯 α ℓ S.h ≤ c * ℓ
def Supplied (ν : R2d) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in (S.𝒰 : Filter ℕ), ∃ α : ℝ, dist (e (α + π / 2)) ν ≤ ε ∧ S.Win n α (c + ε)
def price (ν : R2d) : ℝ := sInf {c | S.Supplied ν c}
structure Ok (τ₀ η₁ L₁ r : ℝ) : Prop where
  η_pos : 0 < S.η
  η_le : S.η ≤ η₁
  h_pos : 0 < S.h
  h_le : S.h ≤ S.η
  le_h : S.η ≤ 2 * S.h
  L_ge : L₁ ≤ S.L
  B_nonneg : 0 ≤ S.B
  H_top : Tendsto S.H (S.𝒰 : Filter ℕ) atTop
  tilt : ∀ᶠ n in (S.𝒰 : Filter ℕ), |S.t n - τ₀| ≤ r
def Floor (W : ℝ) : Prop := ∀ᶠ n in (S.𝒰 : Filter ℕ), ∃ τ : ℝ, |τ - S.t n| ≤ S.B / S.H n ∧ W ≤ eRim τ
end Para
def PriceBounds (b : ℝ) : Prop :=
  ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ L₁ : ℝ, ∃ r > 0, ∀ S : Para, S.η = η → S.Ok τ₀ η₁ L₁ r →
    ∀ ν : R2d, ‖ν‖ = 1 → S.Supplied ν (S.price ν) ∧ b / 2 ≤ S.price ν ∧ S.price ν ≤ C
def SawtoothWall : Prop :=
  ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ L₁ : ℝ, ∃ r > 0, ∀ S : Para, S.η = η → S.Ok τ₀ η₁ L₁ r →
    ∀ (W : ℝ) (m : ℕ) (lam : Fin m → ℝ) (ν : Fin m → R2d), S.Floor W → (∀ i, 0 ≤ lam i) → (∀ i, ‖ν i‖ = 1) → ∑ i, lam i • ν i = e (π / 2) →
      W - C * √η ≤ ∑ i, lam i * S.price (ν i)
def Moves : Prop :=
  ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ ε > 0, ∃ R : ℝ, 0 ≤ R ∧ ∃ r > 0, ∀ τ : ℝ, |τ - τ₀| ≤ r → ∀ x y : R2d, ∃ v : R2d, ‖v‖ ≤ R ∧
    (∃ p ∈ latVec 0, ‖v - x - p‖ ≤ ε) ∧ ∃ q ∈ latVec τ, ‖v - y - q‖ ≤ ε
def ZigzagWall' : Prop :=
  ∀ M : ℝ, ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ L₀ : ℝ, ∃ r > 0,
    ∀ (τ h : ℝ) (Y Y' : Finset R2d) (𝒯 𝒯' : Finset (Finset R2d)) (φ φ' ℓ ℓ' lam lam' : ℝ), |τ - τ₀| ≤ r → 0 < h → h ≤ η →
      1 ≤ ℓ → 1 ≤ ℓ' → L₀ ≤ h * ℓ → L₀ ≤ h * ℓ' → IsWindow Y 𝒯 φ ℓ h η τ → IsWindow Y' 𝒯' φ' ℓ' h η τ →
      0 ≤ lam → 0 ≤ lam' → lam + lam' ≤ M → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * (windowEx 𝒯 φ ℓ h / ℓ) + lam' * (windowEx 𝒯' φ' ℓ' h / ℓ') + C * √η
theorem ZigzagWall'.zigzagWall (h : ZigzagWall') : ZigzagWall := by
  intro M
  obtain ⟨η₁, h1, C, hC⟩ := h M
  refine ⟨η₁, h1, C, fun τ₀ hτ η h2 h3 => ?_⟩
  obtain ⟨L₀, r, hr, h4⟩ := hC τ₀ hτ η h2 h3
  exact ⟨L₀, r, hr, fun τ h Y Y' 𝒯 𝒯' φ φ' ℓ ℓ' lam lam' a1 a2 a3 _ => h4 τ h Y Y' 𝒯 𝒯' φ φ' ℓ ℓ' lam lam' a1 a2 a3⟩
end
end Zigzag
end E99Hoop
end
