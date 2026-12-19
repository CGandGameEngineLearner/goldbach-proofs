import Conjectures.OddPerfect.UpwardOrderUnconditional.QuinticScale

/-! Iterate the layer estimate and isolate all analytic hypotheses
required for QUINTIC2 (7). -/
namespace UpwardOrder.Quintic
open Finset
open scoped Classical
noncomputable section

def geo : ℕ → ℕ
  | 0 => 0
  | n+1 => 7 * geo n + 1

theorem geo_spec (n : ℕ) : 6*geo n + 1 = 7^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih, geo]; ring

/-- The coefficient is the geometric sum, not a power per target. -/
theorem sweep (M : ℕ) (W I Z : ℕ → ℕ)
    (h : ∀ i < M, W (i+1) ≤ 7*W i + Z i ∧ I i ≤ 7*W i + Z i) :
    (∑ i ∈ range M, I i) ≤ geo M * (7*W 0 + ∑ i ∈ range M, Z i) := by
  induction M generalizing W I Z with
  | zero => simp [geo]
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos n)
    have ht := ih (fun i => W (i+1)) (fun i => I (i+1)) (fun i => Z (i+1))
      (fun i hi => h (i+1) (by omega))
    simp only [zero_add] at ht h0
    rw [sum_range_succ', sum_range_succ' Z, geo]
    have hb := Nat.mul_le_mul_left (geo n)
      (show 7*W 1 + (∑ i ∈ range n, Z (i+1)) ≤
        7*(7*W 0 + ((∑ i ∈ range n, Z (i+1)) + Z 0)) by omega)
    rw [show (7*geo n+1) * (7*W 0 + ((∑ i ∈ range n, Z (i+1)) + Z 0)) =
       geo n*(7*(7*W 0 + ((∑ i ∈ range n, Z (i+1)) + Z 0))) +
       (7*W 0 + ((∑ i ∈ range n, Z (i+1)) + Z 0)) by ring]
    omega

#print axioms geo_spec
#print axioms sweep

/-- Layer data. C bounds the initial cut, exceptional targets and the
two error allowances on each layer. The step field subtracts the mass
which becomes internal when a layer is included in the cut. -/
structure Chain (M C T : ℕ) where
  layer : ℕ → Layer
  W : ℕ → ℕ
  leave : ℕ → ℕ
  start : W 0 ≤ C
  target : T ≤ C + ∑ i ∈ range M, (layer i).incoming
  valid : ∀ i < M, (layer i).Valid C
  errors : ∀ i < M, (layer i).sa.card + (layer i).sd.card ≤ leave i + C
  boundary : ∀ i < M, leave i ≤ W i
  step : ∀ i < M, W (i+1) + leave i ≤ W i + (layer i).incoming

namespace Chain
variable {M C T : ℕ} (P : Chain M C T)

/-- Common bound for individual layer costs. -/
theorem capped (Z : ℕ → ℕ) (hc : ∀ i < M, 2*(P.layer i).pairs.card ≤ Z i) :
    3*T ≤ 3*C + geo M * (21*C + M*(28*C) + ∑ i ∈ range M, Z i) := by
  let cost := fun i => 28*C + Z i
  have hs : ∀ i < M, 3*P.W (i+1) ≤ 7*(3*P.W i) + cost i ∧
      3*(P.layer i).incoming ≤ 7*(3*P.W i) + cost i := by
    intro i hi
    have := Layer.layer_bound (P.valid i hi)
    have := P.errors i hi
    have := P.boundary i hi
    have := P.step i hi
    have := hc i hi
    unfold cost
    omega
  have hsum := sweep M (fun i => 3*P.W i) (fun i => 3*(P.layer i).incoming) cost hs
  rw [← mul_sum] at hsum
  simp only [cost,sum_add_distrib,sum_const,smul_eq_mul,card_range] at hsum
  have hin := Nat.mul_le_mul_left (geo M)
    (show 7*(3*P.W 0) + (M*(28*C) + ∑ i ∈ range M, Z i) ≤
        21*C + M*(28*C) + ∑ i ∈ range M, Z i by have := P.start; omega)
  have := P.target
  omega

theorem pair_total : 3*T ≤ 3*C + geo M *
    (21*C + M*(28*C) + 2*∑ i ∈ range M, (P.layer i).pairs.card) := by
  rw [mul_sum]
  exact P.capped _ (fun _ _ => le_rfl)

theorem matched_total (N : ℕ)
    (he : ∀ i < M, ∃ E : Layer.Ends (P.layer i), E.separated N) :
    3*T ≤ 3*C + geo M * (21*C + M*(28*C) +
      ((∑ i ∈ range M, (P.layer i).G.card) + M*(2*N))) := by
  have hh := P.capped (fun i => (P.layer i).G.card + 2*N) (by
    intro i hi
    obtain ⟨E,hE⟩ := he i hi
    exact E.matching hE)
  simpa only [sum_add_distrib,sum_const,card_range,smul_eq_mul] using hh

/-- Explicit finite version prior to passage to a limit. -/
theorem refined {a c N : ℕ} (hc : 0 < c)
    (he : ∀ i < M, ∃ E : Layer.Ends (P.layer i), Nonempty (E.ScaleData N a c)) :
    3*T ≤ 3*C + geo M * (21*C + M*(28*C) + M*(2*(Nat.sqrt a / c + N))) := by
  have hh := P.capped (fun _ => 2*(Nat.sqrt a / c + N)) (by
    intro i hi
    obtain ⟨E,⟨d⟩⟩ := he i hi
    have h := E.pairs_sqrt d hc
    have hle : (P.layer i).pairs.card - N ≤ Nat.sqrt a / c := by
      rw [Nat.le_div_iff_mul_le hc, mul_comm, Nat.mul_sub]
      omega
    omega)
  simpa only [sum_const,card_range,smul_eq_mul] using hh

#print axioms capped
#print axioms pair_total
#print axioms matched_total
#print axioms refined

end Chain


/-- Uniformity in the threshold is essential. No bound on the size
of a matching or the number of targets appears among these assumptions. -/
structure Family (M C : ℕ) (T a : ℕ → ℕ) where
  chain : ∀ n, Chain M C (T n)
  analytic : ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ n, ∀ i < M,
    ∃ E : Layer.Ends ((chain n).layer i), Nonempty (E.ScaleData N (a n) c)

namespace Family
variable {M C : ℕ} {T a : ℕ → ℕ} (P : Family M C T a)

include P in
theorem uniform_sqrt (k : ℕ) :
    ∃ A : ℕ, ∀ n, A ≤ a n → k*T n ≤ Nat.sqrt (a n) := by
  let c := 4*k*geo M*M + 1
  have hc : 0 < c := Nat.succ_pos _
  obtain ⟨N,hN⟩ := P.analytic c hc
  let F := 3*C + geo M*(21*C + M*(28*C) + M*(2*N))
  refine ⟨(2*k*F)^2, ?_⟩
  intro n hn
  let s := Nat.sqrt (a n)
  have hF : 2*k*F ≤ s := Nat.le_sqrt'.mpr hn
  have ht : T n ≤ F + 2*geo M*M*(s/c) := by
    have hh := (P.chain n).refined hc (hN n)
    apply le_trans (show T n ≤ 3*T n by omega)
    refine hh.trans (le_of_eq ?_)
    unfold F s
    ring
  have hq : 2*k*(2*geo M*M*(s/c)) ≤ s := by
    rw [show 2*k*(2*geo M*M*(s/c)) = (4*k*geo M*M)*(s/c) by ring]
    exact (Nat.mul_le_mul_right _ (show 4*k*geo M*M ≤ c by unfold c; omega)).trans
      (Nat.mul_div_le s c)
  have hh := Nat.mul_le_mul_left (2*k) ht
  rw [mul_add, mul_assoc 2 k (T n)] at hh
  change k*T n ≤ s
  omega

open Filter Asymptotics

include P in
theorem little_o (ha : Tendsto a atTop atTop) :
    (fun n => (T n : ℝ)) =o[atTop] (fun n => Real.sqrt (a n : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  obtain ⟨A,hA⟩ := P.uniform_sqrt k
  filter_upwards [ha.eventually (eventually_ge_atTop A)] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : (k : ℝ)*T n ≤ Real.sqrt (a n) := by
    have hsq := Nat.le_sqrt'.mp (hA n hn)
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
  have h1 : (1 : ℝ) ≤ (k : ℝ)*ε := (div_lt_iff₀ hε).mp hk |>.le
  calc
    (T n : ℝ) = 1*T n := by ring
    _ ≤ ((k : ℝ)*ε)*T n := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ε*((k : ℝ)*T n) := by ring
    _ ≤ ε * Real.sqrt (a n) := mul_le_mul_of_nonneg_left hs hε.le

#print axioms uniform_sqrt
#print axioms little_o

end Family
end
end UpwardOrder.Quintic
