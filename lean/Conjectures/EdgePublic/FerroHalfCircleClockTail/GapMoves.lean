import Conjectures.EdgePublic.FerroHalfCircleClockTail.GapLocal
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelMass
noncomputable section
namespace FTOD.HC.Gap
open Filter Finset Equiv Matrix NormedSpace EndWindow.Last
open scoped Classical Topology Matrix.Norms.L2Operator

variable {l : ℕ}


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

lemma shifted (x : X l) (F : W l → ℝ) (n : ℕ) (w : W l) :
    runs (far x) (fun v => F (tick (x,0) v)) n w =
      runs (far x) F n (tick (x,0) w) := by
  induction n generalizing w with
  | zero => simp only [runs_zero]
  | succ n ih =>
    rw [runs_succ,runs_succ]
    exact sum_congr rfl fun i hi => by rw [ih,far_tick hi]

lemma split_all (x : X l) (f : E l → ℝ) :
    (∑ i, f i) = (∑ i ∈ far x, f i) + ∑ i ∈ near x, f i :=
  (sum_sdiff (subset_univ _) : (∑ i ∈ univ \ near x, f i) +
    (∑ i ∈ near x, f i) = ∑ i, f i).symm

lemma far_le (x : X l) (f : E l → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ far x, f i) ≤ ∑ i, f i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

lemma near_le (x : X l) (f : E l → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i, |f i| ≤ C) :
    |∑ i ∈ near x, f i| ≤ 12 * C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hf i).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_bound x) hc

end FTOD.HC.Gap
