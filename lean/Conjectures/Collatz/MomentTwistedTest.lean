import Mathlib

open Finset Filter
open scoped Topology

namespace WeightedTime

private noncomputable def mass (ρ : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ρ^i * f i

private lemma extend {ρ : ℝ} (p : 0 ≤ ρ) {f : ℕ → ℝ} (nn : ∀ i, 0 ≤ f i) :
    Monotone (fun n => mass ρ n f) := by
  intro n m hm
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun i _ _ => mul_nonneg (pow_nonneg p _) (nn i))

/-- At arbitrarily high mass the last term is a negligible fraction.
Only finite sums enter this selection argument. -/
private lemma select {L ρ ε : ℝ} {C : ℕ → ℝ}
    (pL : 0 < L) (p : 0 < ρ) (inv : ρ*L = 1) (e : 0 < ε)
    (low : ∀ n, L^n ≤ C n)
    (lim : Tendsto (fun n : ℕ => Real.log (C n) / (n:ℝ)) atTop (𝓝 (Real.log L))) :
    ∃ n : ℕ, 1 ≤ ε * mass ρ (n+1) C ∧ ρ^n * C n ≤ ε * mass ρ (n+1) C := by
  have cp (i) := (pow_pos pL i).trans_le (low i)
  have many (n : ℕ) : (n:ℝ) ≤ mass ρ n C := by
    calc
      _ = ∑ _i ∈ range n, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        simpa only [← mul_pow,inv,one_pow] using mul_le_mul_of_nonneg_left (low i) (pow_nonneg p.le i)
  obtain ⟨N,hn⟩ := exists_nat_gt (1/ε)
  have enough (i : ℕ) (h : N ≤ i) : 1 ≤ ε * mass ρ i C := by
    rw [mul_comm, ← div_le_iff₀ e]
    exact hn.le.trans ((Nat.cast_le.mpr h).trans (many i))
  have asc := extend p.le (fun i => (cp i).le)
  by_contra! bad
  have ratio (i) (h : N ≤ i) : ε * mass ρ i C ≤ ρ^i * C i :=
    (mul_le_mul_of_nonneg_left (asc (Nat.le_succ _)) e.le).trans
      (bad i (enough _ (by omega))).le
  have grow (i : ℕ) (h : N ≤ i) :
      (1+ε)^i / (1+ε)^N ≤ ε * mass ρ i C := by
    induction i,h using Nat.le_induction with
    | base => rw [div_self (by positivity)]; exact enough _ le_rfl
    | succ i hi ih =>
      rw [pow_succ, mul_div_right_comm]
      have m : mass ρ (i+1) C = mass ρ i C + ρ^i * C i := sum_range_succ _ _
      rw [m]
      linarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+ε),
        mul_le_mul_of_nonneg_left (ratio i hi) e.le]
  have log0 : Real.log L + Real.log ρ = 0 := by
    rw [← Real.log_mul pL.ne' p.ne', mul_comm,inv,Real.log_one]
  have gap := (lim.add_const (Real.log ρ)).eventually_lt
    ((tendsto_const_nhds (x := Real.log (1+ε))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log ((1+ε)^N))))
    (by linarith only [log0,Real.log_pos (show 1 < 1+ε by linarith)])
  obtain ⟨i,hi,ni,lt⟩ := ((eventually_ge_atTop N).and ((eventually_gt_atTop 0).and gap)).exists
  have b := Real.log_le_log (by positivity) ((grow i hi).trans (ratio i hi))
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_mul (by positivity) (cp i).ne',
    Real.log_pow] at b
  have d := mul_lt_mul_of_pos_right lt (by exact_mod_cast ni : 0 < (i:ℝ))
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ (by positivity : (i:ℝ) ≠ 0)] at d
  simp only [Real.log_pow] at b d
  linarith only [b,d]

private lemma shift {ρ : ℝ} {f g : ℕ → ℝ} (h n : ℕ) (p : 0 ≤ ρ)
    (nn : ∀ i, 0 ≤ f i) (step : ∀ i, f (i+h) ≤ g i) :
    mass ρ n f ≤ mass ρ h f + ρ^h * mass ρ n g := by
  refine (extend p nn (show n ≤ h+n by omega)).trans ?_
  dsimp [mass]
  rw [sum_range_add, mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  rw [pow_add,mul_assoc,Nat.add_comm h i]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (step i) (pow_nonneg p _))
    (pow_nonneg p _)

private noncomputable def diff (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => C 0
  | i+1 => C (i+1) - C i

private lemma summation (ρ : ℝ) (n : ℕ) (C : ℕ → ℝ) :
    mass ρ (n+1) (diff C) = (1-ρ)*mass ρ (n+1) C + ρ*(ρ^n*C n) := by
  have s : mass ρ (n+1) (diff C) = mass ρ (n+1) C - ρ*mass ρ n C := by
    unfold mass
    rw [sum_range_succ',sum_range_succ' (fun i => ρ^i*C i),mul_sum]
    simp only [diff,mul_sub,sum_sub_distrib]
    simp_rw [pow_succ' ρ, mul_assoc]
    ring
  rw [s, show mass ρ (n+1) C = mass ρ n C + ρ^n*C n from sum_range_succ _ _]
  ring

private lemma steps {ρ q : ℝ} {X D T : ℕ → ℝ} (n : ℕ) (p : 0 ≤ ρ) (pq : 0 ≤ q)
    (xp : ∀ i, 0 ≤ X i) (dp : ∀ i, 0 ≤ D i) (tp : ∀ i, 0 ≤ T i)
    (z : X 0 ≤ Real.sqrt (D 0 * T 0))
    (rec : ∀ i, X (i+1) ≤ q * X i + Real.sqrt (D (i+1)*T (i+1))) :
    (1 - ρ*q) * mass ρ (n+1) X ≤
      Real.sqrt (mass ρ (n+1) D * mass ρ (n+1) T) := by
  let U := fun i => Real.sqrt (D i * T i)
  have aux : mass ρ (n+1) X ≤ ρ*q*mass ρ n X + mass ρ (n+1) U := by
    unfold mass
    rw [sum_range_succ', sum_range_succ' (fun i => ρ^i*U i),← add_assoc,
      mul_sum, ← sum_add_distrib]
    refine add_le_add (sum_le_sum fun i _ => ?_) ?_
    · exact (mul_le_mul_of_nonneg_left (rec i) (pow_nonneg p (i+1))).trans_eq (by
        dsimp [U];rw [pow_succ];ring)
    · simpa only [pow_zero,one_mul] using z
  have sq : mass ρ (n+1) U ≤ Real.sqrt (mass ρ (n+1) D * mass ρ (n+1) T) := by
    have d (i : ℕ) := mul_nonneg (pow_nonneg p i) (dp i)
    have t (i : ℕ) := mul_nonneg (pow_nonneg p i) (tp i)
    have b := Real.sum_sqrt_mul_sqrt_le (range (n+1)) d t
    rw [Real.sqrt_mul (show 0 ≤ mass ρ (n+1) D from sum_nonneg fun i _ => d i)]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) b
    intro i _
    change ρ^i * Real.sqrt (D i*T i) = _
    rw [← Real.sqrt_mul (d i), mul_mul_mul_comm,Real.sqrt_mul (mul_self_nonneg _),
      Real.sqrt_mul_self (pow_nonneg p i)]
  have ms := mul_le_mul_of_nonneg_left (extend p xp (Nat.le_succ n)) (mul_nonneg p pq)
  linarith only [aux,sq,ms]

private lemma price {ρ q Y A B α β Z : ℝ} (g : 0 < 1-ρ*q)
    (z : 0 < Z) (bd : Y ≤ Z) (nn : 0 ≤ A) (pp : 0 ≤ B)
    (u : A ≤ α * Z) (v : B ≤ β * Z)
    (e : (1-ρ*q)*Y ≤ Real.sqrt (A*B)) :
    Y ≤ min 1 (Real.sqrt (α*β)/(1-ρ*q)) * Z := by
  rw [min_mul_of_nonneg _ _ z.le,one_mul]
  refine le_min bd ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ g,mul_comm]
  refine e.trans ?_
  have t := Real.sqrt_le_sqrt (mul_le_mul u v pp (nn.trans u))
  rw [mul_mul_mul_comm α Z β Z, Real.sqrt_mul' _ (mul_self_nonneg _),
    Real.sqrt_mul_self z.le] at t
  exact t

private lemma positive {f : ℕ → ℝ} {ρ : ℝ} (n : ℕ) (p : 0 ≤ ρ)
    (nn : ∀ i, 0 ≤ f i) : 0 ≤ mass ρ n f :=
  sum_nonneg fun i _ => mul_nonneg (pow_nonneg p _) (nn i)

private lemma weighted_sum {m : ℕ} (W : Fin m → ℝ) (H : Fin m → ℕ → ℝ)
    (ρ : ℝ) (n : ℕ) :
    mass ρ n (fun s => ∑ k, W k * H k s) = ∑ k, W k * mass ρ n (H k) := by
  simp only [mass,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => mul_left_comm _ _ _


end WeightedTime

open WeightedTime

theorem Conjectures.Collatz.MomentTwistedTest : (by
  classical
  exact ∀ (h l m : ℕ) (C : ℕ → ℝ) (W q : Fin m → ℝ)
      (H T : Fin m → ℕ → ℝ) (L : ℝ), 1 ≤ h → 1 ≤ l → 1 < L →
      C 0 = 1 → Monotone C → (∀ n, L ^ n ≤ C n) →
      Filter.Tendsto (fun n : ℕ => Real.log (C n) / (n : ℝ)) Filter.atTop (nhds (Real.log L)) →
      (∀ k, 0 ≤ W k ∧ 0 ≤ q k ∧ q k ≤ 1) →
      (∀ k, H k 0 = 1 ∧ T k 0 = 1) →
      (∀ k s, 0 ≤ H k s ∧ H k s ≤ C s ∧ 0 ≤ T k s) →
      (∀ k s, H k (s + 1) ≤ q k * H k s +
        Real.sqrt ((C (s + 1) - C s) * T k (s + 1))) →
      (∀ k s, T k (s + l) ≤ C s * T k l) →
      (∀ s, C (s + h) - C (s + h - 1) ≤ ∑ k, W k * H k s) →
      let ρ := 1 / L
      let D := 1 - ρ
      D ≤ ρ ^ h * ∑ k, W k * min 1 (Real.sqrt (D * ρ ^ l * T k l) / (1 - ρ * q k))) := by
  intro h l m C W q H T L hh _ pl c0 mono low lim pq init bd recu tail goal ρ D
  have pL : 0 < L := by linarith
  have rp : 0 < ρ := by unfold ρ; positivity
  have inv : ρ*L = 1 := one_div_mul_cancel pL.ne'
  have r1 : ρ < 1 := (div_lt_one pL).mpr pl
  have gap (k) : 0 < 1-ρ*q k :=
    sub_pos.mpr ((mul_le_of_le_one_right rp.le (pq k).2.2).trans_lt r1)
  have dp (i : ℕ) : 0 ≤ diff C i := by
    cases i with
    | zero => simp [diff,c0]
    | succ i => exact sub_nonneg.mpr (mono (Nat.le_succ _))
  let f := fun (ε : ℝ) (k : Fin m) => min 1
    (Real.sqrt ((D+ε) * (ε * mass ρ l (T k) + ρ^l * T k l)) / (1-ρ*q k))
  let F := fun ε => ε * mass ρ h (diff C) + ρ^h * ∑ k, W k * f ε k
  have bound (ε : ℝ) (pe : 0 < ε) : D ≤ F ε := by
    obtain ⟨n,big,last⟩ := WeightedTime.select pL rp inv pe low lim
    let Z := mass ρ (n+1) C
    have z : 0 < Z := pos_of_mul_pos_right (zero_lt_one.trans_le big) pe.le
    have cut {g : ℕ → ℝ} (i) (t : ∀ j, 0 ≤ g j) :
        mass ρ i g ≤ ε * mass ρ i g * Z := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (positive _ rp.le t) big
    have u : mass ρ (n+1) (diff C) ≤ (D+ε) * Z := by
      rw [summation,add_mul]
      apply add_le_add le_rfl
      exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg rp.le _)
        ((pow_pos pL n).le.trans (low n))) r1.le).trans last
    have est (k) : mass ρ (n+1) (H k) ≤ f ε k * Z := by
      have hp (i) := (bd k i).1
      have tp (i) := (bd k i).2.2
      have v := shift l (n+1) rp.le tp (tail k)
      have e : mass ρ (n+1) (fun i => C i * T k l) = T k l * Z := by
        unfold Z mass
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [e] at v
      have v' : mass ρ (n+1) (T k) ≤ (ε * mass ρ l (T k) + ρ^l * T k l) * Z := by
        rw [add_mul,mul_assoc (ρ^l)]
        exact v.trans (add_le_add (cut l tp) le_rfl)
      exact price (gap k) z (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (bd k i).2.1 (pow_nonneg rp.le _))
        (positive _ rp.le dp) (positive _ rp.le tp) u v'
        (steps n rp.le (pq k).2.1 hp dp tp (by simp [diff,c0,(init k).1,(init k).2]) (recu k))
    have d (i) : diff C (i+h) ≤ ∑ k, W k * H k i := by
      rw [show i+h = i+h-1+1 by omega, diff, Nat.sub_add_cancel (by omega)]
      exact goal i
    have a := shift h (n+1) rp.le dp d
    rw [weighted_sum] at a
    apply le_of_mul_le_mul_right _ z
    have lower : D*Z ≤ mass ρ (n+1) (diff C) := by
      rw [summation]
      exact le_add_of_nonneg_right (mul_nonneg rp.le (mul_nonneg (pow_nonneg rp.le _)
        ((pow_pos pL n).le.trans (low n))))
    refine lower.trans (a.trans ?_)
    unfold F
    rw [add_mul,mul_assoc (ρ^h),sum_mul]
    refine add_le_add (cut h dp) (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (pow_nonneg rp.le _))
    intro k _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (est k) (pq k).1
  have cf : Continuous F := by
    unfold F f
    fun_prop
  have final : D ≤ F 0 := ge_of_tendsto (cf.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (eventually_mem_nhdsWithin.mono fun x hx => bound x hx)
  simpa [F,f,mul_assoc] using final
