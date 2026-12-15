import Conjectures.Goldbach.PoleLong.Bands
import Conjectures.Goldbach.PoleLong.PrimePower

/-! A real Euclidean tensor test for the close-pair obstruction.
The coordinate system is fixed. No tensor spectrum theorem is needed. -/
noncomputable section
namespace HeckeShadow
open Finset Filter HeckeSparseMoments

/-- Squared Frobenius norm of the sum of the outer products v(p) v(p)ᵀ. -/
def energy {ι : Type} [Fintype ι] (P : Finset ℕ) (v : ℕ → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (∑ p ∈ P, v p i * v p j)^2

theorem energy_eq {ι : Type} [Fintype ι] (P : Finset ℕ) (v : ℕ → ι → ℝ) :
    energy P v = ∑ p ∈ P, ∑ q ∈ P, (∑ i, v p i * v q i)^2 := by
  have swap (f : ι → ℕ → ℝ) : (∑ i, ∑ p ∈ P, f i p) = ∑ p ∈ P, ∑ i, f i p := sum_comm
  simp only [energy, pow_two, Finset.sum_mul_sum]
  simp_rw [swap]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private theorem sin_bound (j : ℕ) (t : ℝ) :
    |Real.sin (j*t)| ≤ j * |Real.sin t| := by
  cases j with
  | zero => simp
  | succ m =>
    rw [← Vaaler.U_sin, abs_mul, mul_comm, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (char_bound m t) (abs_nonneg _)

theorem cos_bound (j : ℕ) (a b : ℝ) :
    |Real.cos (j*a) - Real.cos (j*b)| ≤ (j:ℝ)^2 * |Real.cos a - Real.cos b| := by
  rw [Real.cos_sub_cos, Real.cos_sub_cos,
    show ((j:ℝ)*a+j*b)/2 = j*((a+b)/2) by ring,
    show ((j:ℝ)*a-j*b)/2 = j*((a-b)/2) by ring]
  simp only [abs_mul]
  calc
    _ ≤ |(-2:ℝ)| * (j*|Real.sin ((a+b)/2)|) * (j*|Real.sin ((a-b)/2)|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sin_bound j _) (abs_nonneg _))
        (sin_bound j _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

def freq {M : ℕ} (i : Fin M × Bool) : ℕ :=
  if i.2 then 2 * i.1.val else i.1.val

def wave (M : ℕ) (p : ℕ) (i : Fin M × Bool) := Real.cos (freq i * angle p)

private theorem double_norm (t : ℝ) :
    7/16 ≤ Real.cos t ^ 2 + Real.cos (2*t) ^ 2 := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (2 * Real.cos t ^ 2 - 3/4)]

private theorem close_dot {n M p q : ℕ} (hn : 4032 ≤ n)
    (hM : 128*(M:ℝ)^2 ≤ cutoff n) (hp : p ∈ central n) (hq : q ∈ central n)
    (h : |value q - value p| < 8 / cutoff n) :
    (M:ℝ) / 4 ≤ ∑ i, wave M p i * wave M q i := by
  have hδ : 0 < cutoff n := Real.exp_pos _
  have hc (j : ℕ) (hj : j ≤ 2*M) :
      |Real.cos (j*angle q) - Real.cos (j*angle p)| ≤ 1/4 := by
    have hb := cos_bound j (angle q) (angle p)
    have cos_eq (r : ℕ) (hr : r ∈ central n) : Real.cos (angle r) = value r := by
      obtain ⟨hl,hu⟩ := abs_le.mp (large_value_bound hn hr)
      exact Real.cos_arccos hl hu
    rw [cos_eq q hq, cos_eq p hp] at hb
    have hj' : (j:ℝ) ≤ 2*M := by exact_mod_cast hj
    refine hb.trans ((mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hj' 2)
      h.le (abs_nonneg _) (sq_nonneg _)).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ hδ]
    linarith
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Fin M, (1/4:ℝ) := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h₁ := sq_le_sq.mpr ((hc i (by omega)).trans (le_abs_self _))
      have h₂ := sq_le_sq.mpr ((hc (2*i) (by omega)).trans (le_abs_self _))
      simp only [Fintype.sum_bool, wave, freq, ite_true, Bool.false_eq_true, ite_false,
        Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h₂ ⊢
      nlinarith [double_norm (i*angle p), double_norm (i*angle q)]

theorem pair_energy {n M : ℕ} (hn : 4032 ≤ n) (hM : 128*(M:ℝ)^2 ≤ cutoff n) :
    ((M:ℝ)/4)^2 * closePairs n ≤ energy (central n) (wave M) := by
  rw [energy_eq, closePairs, mul_sum]
  apply sum_le_sum
  intro p hp
  let A := (central n).filter fun q => |value q - value p| < 8 / cutoff n
  calc
    _ = ∑ _q ∈ A, ((M:ℝ)/4)^2 := by simp [A, mul_comm]
    _ ≤ ∑ q ∈ A, (∑ i, wave M p i * wave M q i)^2 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq',h⟩ := mem_filter.mp hq
      exact pow_le_pow_left₀ (by positivity) (close_dot hn hM hp hq' h) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- The Fourier coordinates can also be evaluated at prime powers, with no angles. -/
def arithCos (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => DeltaMean.a p / 2
  | m+2 => (DeltaMean.a (p^(m+2)) - DeltaMean.a (p^m)) / 2

private theorem shift (m : ℕ) (t : ℝ) :
    Vaaler.U (m+2) t = Vaaler.U m t + 2 * Real.cos (((m+2:ℕ):ℝ)*t) := by
  rw [trace_expansion, trace_expansion, sum_range_succ, sum_range_succ']
  have h (i : ℕ) : 2*((i+1:ℕ):ℝ)-((m+2:ℕ):ℝ) = 2*(i:ℝ)-m := by push_cast; ring
  rw [show 2*((m+2:ℕ):ℝ)-((m+2:ℕ):ℝ) = ((m+2:ℕ):ℝ) by ring]
  simp only [h,Nat.cast_zero,mul_zero,zero_sub,neg_mul,Real.cos_neg]
  ring

theorem arithCos_eq {p : ℕ} (hp : p.Prime) (m : ℕ) :
    arithCos p m = Real.cos (m*angle p) := by
  match m with
  | 0 => simp [arithCos]
  | 1 => rw [arithCos, ← twice_cos_angle hp, Nat.cast_one, one_mul]; ring
  | m+2 =>
    rw [arithCos, ← trace_prime_power hp, ← trace_prime_power hp m, shift]
    ring

def arithEnergy (n M : ℕ) : ℝ :=
  energy (central n) (fun p (i : Fin M × Bool) => arithCos p (freq i))

theorem arithEnergy_eq (n M : ℕ) : arithEnergy n M = energy (central n) (wave M) := by
  unfold arithEnergy energy
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  apply sum_congr rfl
  intro p hp
  have hpr : p.Prime := (mem_filter.mp hp).2
  simp only [arithCos_eq hpr, wave]

theorem failure_energy : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∀ M : ℕ, 128*(M:ℝ)^2 ≤ cutoff n →
      (n:ℝ)^2 * M^2 ≤ 262144 * deg n * (Real.log n)^2 * arithEnergy n M := by
  filter_upwards [failure_pairs, eventually_ge_atTop 4032] with n hf hn
  intro he hfail M hM
  rw [arithEnergy_eq]
  calc
    _ ≤ 16384 * deg n * (Real.log n)^2 * closePairs n * (M:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (hf he hfail) (sq_nonneg _)
    _ = 262144 * deg n * (Real.log n)^2 * (((M:ℝ)/4)^2 * closePairs n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_energy hn hM) (by positivity)

def TensorSaving : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → ∃ M : ℕ, 128*(M:ℝ)^2 ≤ cutoff n ∧
    262144 * deg n * (Real.log n)^2 * arithEnergy n M < (n:ℝ)^2 * M^2

theorem from_tensor (h : TensorSaving) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [h, failure_energy] with n hs hf
  intro he
  obtain ⟨M,hM,hlt⟩ := hs he
  exact of_not_not fun hn => (not_lt_of_ge (hf he hn M hM)) hlt

end HeckeShadow

theorem HeckeShadow.frozen_of_tensor (h : HeckeShadow.TensorSaving) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p%30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact HeckeShadow.from_tensor h
