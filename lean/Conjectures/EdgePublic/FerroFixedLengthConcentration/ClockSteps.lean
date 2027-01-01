import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockKernelMass
noncomputable section
namespace FTOD.FixedClock.Gap
open Filter Finset Equiv Matrix NormedSpace EndWindow.Last
open scoped Classical Topology Matrix.Norms.L2Operator

variable {l : ℕ}


lemma step_nz : (1 : ZMod (l+3)) ≠ 0 := by
  intro h
  have ht : ((1:ℕ) : ZMod (l+3)) = 0 := by simpa only [Nat.cast_one] using h
  have hh := congrArg ZMod.val ht
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh
  contradiction

def runs (D : Finset (E l)) (F : W l → ℝ) (n : ℕ) (w : W l) :=
  (gen tick D ^ n *ᵥ F) w

def mark (G : ℕ → W l → ℝ) (n : ℕ) (w : W l) := (n:ℝ) * G (n-1) w

def toll (U : W l → ℝ) :=
  ∀ (a b : Equiv.Perm (X l)) (S : Finset (E l)) (i : E l),
      U (a * tau l i * b, insert i S) ≤ 6 * U (a*b,S)

lemma runs_zero (D : Finset (E l)) (F : W l → ℝ) (w : W l) :
    runs D F 0 w = F w := by simp [runs]

lemma mark_zero (G : ℕ → W l → ℝ) (w : W l) :
    mark G 0 w = 0 := by simp [mark]

lemma mark_succ (G : ℕ → W l → ℝ) (n : ℕ) (w : W l) :
    mark G (n+1) w = ((n:ℝ)+1)*G n w := by simp [mark]

lemma runs_succ (D : Finset (E l)) (F : W l → ℝ) (n : ℕ) (w : W l) :
    runs D F (n+1) w = ∑ i ∈ D, runs D F n (tick i w) :=
  gen_next tick D F w n

lemma runs_nn (D : Finset (E l)) {U : W l → ℝ} (hu : ∀ w, 0 ≤ U w)
    (n : ℕ) (w : W l) : 0 ≤ runs D U n w := by
  induction n generalizing w with
  | zero => simpa only [runs_zero] using hu w
  | succ n ih =>
    rw [runs_succ]
    exact sum_nonneg fun _ _ => ih _

lemma mark_nn {G : ℕ → W l → ℝ} (h : ∀ n w, 0 ≤ G n w) (n : ℕ) (w : W l) :
    0 ≤ mark G n w :=
  mul_nonneg (Nat.cast_nonneg _) (h _ _)

lemma runs_toll (D : Finset (E l)) {U : W l → ℝ} (h : toll U) (n : ℕ) :
    toll (runs D U n) := by
  induction n with
  | zero =>
    intro a b S i
    simpa only [runs_zero] using h a b S i
  | succ n ih =>
    intro a b S i
    rw [runs_succ,runs_succ,Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [tick, mul_assoc,insert_comm j i]
    exact ih a (b*tau l j) (insert j S) i

lemma mark_toll {G : ℕ → W l → ℝ} (h : ∀ n, toll (G n)) (n : ℕ) :
    toll (mark G n) := by
  intro a b S i
  rw [mark,mark,mul_left_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left (h _ a b S i) (Nat.cast_nonneg _)

lemma toll_tick {U : W l → ℝ} (h : toll U) (i : E l) (w : W l) :
    U (tick i w) ≤ 6 * U w := by
  simpa only [mul_one,tick] using h w.1 1 w.2 i

lemma runs_mark (D : Finset (E l)) (F : W l → ℝ) (n : ℕ) (w : W l) :
    mark (runs D F) (n+1) w =
      (∑ i ∈ D, mark (runs D F) n (tick i w)) + runs D F n w := by
  rw [mark_succ]
  cases n with
  | zero => simp only [Nat.cast_zero,zero_add,one_mul,mark_zero,sum_const_zero]
  | succ n => simp only [mark_succ,runs_succ, ← Finset.mul_sum,Nat.cast_add,Nat.cast_one]; ring

lemma runs_double (D : Finset (E l)) (F : W l → ℝ) (n : ℕ) (w : W l) :
    mark (mark (runs D F)) (n+1) w =
      (∑ i ∈ D, mark (mark (runs D F)) n (tick i w)) + 2 * mark (runs D F) n w := by
  rw [mark_succ]
  cases n with
  | zero => simp only [mark_zero,mul_zero,sum_const_zero,add_zero]
  | succ n =>
    simp only [mark_succ, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
    have h := runs_mark D F n w
    rw [mark_succ] at h
    rw [show (∑ i ∈ D, mark (runs D F) n (tick i w)) = (n:ℝ)*runs D F n w by
      linarith only [h]]
    ring

variable {s : ℝ} {F U : W l → ℝ}

lemma runs_abs (hf : ∀ w, |F w| ≤ U w) (n : ℕ) (w : W l) :
    |runs univ F n w| ≤ runs univ U n w := by
  induction n generalizing w with
  | zero => simpa only [runs_zero] using hf w
  | succ n ih =>
    rw [runs_succ,runs_succ]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ih _)

def cost (s : ℝ) (U : W l → ℝ) (n : ℕ) (w : W l) :=
  2592 * mark (mark (runs univ U)) n w + 72 * s * mark (runs univ U) n w

lemma cost_nn (hs : 0 ≤ s) (hu : ∀ w, 0 ≤ U w) (n : ℕ) (w : W l) :
    0 ≤ cost s U n w := by
  have h1 := mark_nn (runs_nn univ hu) n w
  have h2 := mark_nn (mark_nn (runs_nn univ hu)) n w
  unfold cost
  positivity

lemma cost_succ (s : ℝ) (U : W l → ℝ) (n : ℕ) (w : W l) :
    cost s U (n+1) w = (∑ i, cost s U n (tick i w)) +
      (5184 * mark (runs univ U) n w + 72 * s * runs univ U n w) := by
  unfold cost
  rw [runs_double, runs_mark, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

def coeff (s : ℝ) (n : ℕ) := s^n / (n.factorial:ℝ)

def Sum (s : ℝ) (G : ℕ → W l → ℝ) (w : W l) (a : ℝ) :=
  HasSum (fun n => coeff s n * G n w) a

lemma ker_hasSum {A I : Type} [Fintype A] [DecidableEq A]
    (d : I → A → A) (D : Finset I) (F : A → ℝ) (s : ℝ) (x : A) :
    HasSum (fun n => coeff s n * (gen d D ^ n *ᵥ F) x) (runKer d D s F x) := by
  let M := s • gen d D
  have he : HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹) • M^n) (exp M) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
  have h := hasSum_sum (s := (univ : Finset A)) fun y _ =>
    (Pi.hasSum.mp (Pi.hasSum.mp he x) y).mul_right (F y)
  refine h.congr_fun fun n => ?_
  simp only [coeff,M,smul_pow,Matrix.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma sum_runs (D : Finset (E l)) (F : W l → ℝ) (s : ℝ) (w : W l) :
    Sum s (runs D F) w (runKer tick D s F w) :=
  ker_hasSum tick D F s w

lemma sum_univ (F : W l → ℝ) (s : ℝ) :
    Sum s (runs univ F) (zeroW l) (∑ w, ker l s w * F w) :=
  sum_runs _ _ _ _

lemma sum_mark {s c : ℝ} {G : ℕ → W l → ℝ} {w : W l}
    (h : Sum s G w c) : Sum s (mark G) w (s*c) := by
  unfold Sum at *
  rw [← hasSum_nat_add_iff' 1,sum_range_one,mark_zero,mul_zero,sub_zero]
  refine (h.mul_left s).congr_fun fun n => ?_
  rw [mark_succ,coeff,coeff,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hh : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

lemma sum_cost (U : W l → ℝ) (s : ℝ) :
    Sum s (cost s U) (zeroW l) (2664*s^2 * ∑ w, ker l s w * U w) := by
  have h := sum_mark (sum_univ U s)
  have h' := sum_mark h
  unfold Sum at *
  have hz := (h'.mul_left 2592).add (h.mul_left (72*s))
  rw [show 2664*s^2 * ∑ w, ker l s w * U w =
    2592 * (s*(s*∑ w, ker l s w * U w)) + 72*s*(s*∑ w, ker l s w * U w) by ring]
  refine hz.congr_fun fun n => ?_
  rw [cost]
  ring

end FTOD.FixedClock.Gap
