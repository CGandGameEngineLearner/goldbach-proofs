import QuadraticLog
import QuotientSplit
import FirstCellCount

open Finset Real
namespace ButheAnchor.Seven

def score (q : ℕ) : ℤ := 12*((2*q+1:ℕ):ℤ)*logQ q-24*(unitQ:ℤ)*q+23*(unitQ:ℤ)
def error (q : ℕ) : ℕ := 400000000+24*(2*q+1)
abbrev scoreScale : ℕ := 24*unitQ
abbrev errorScale : ℕ := 9600000000

theorem score_spec {q : ℕ} (hp : 0<q) (hm : q<2^40) :
    |Real.log q.factorial-(score q:ℝ)/scoreScale| ≤ (error q:ℝ)/errorScale := by
  have r := stirlingWindow (k:=1) (by decide) hp
  rw [show remainder 1=1 by norm_num [remainder]] at r
  unfold remainder at r
  have le := abs_le.mp (logQ_correct hp hm)
  have non : (0:ℝ) ≤ (q:ℝ)+1/2 := by positivity
  have lhs := mul_le_mul_of_nonneg_left le.1 non
  have rhs := mul_le_mul_of_nonneg_left le.2 non
  unfold score error scoreScale errorScale
  push_cast
  apply abs_le.mpr
  constructor <;> norm_num [unitQ] at r lhs rhs ⊢ <;> linarith only [r.1,r.2,lhs,rhs]

def totalScore (c : ℕ → ℤ) := ∑ i ∈ range 1999999, c i*score (arg i)
def totalError (c : ℕ → ℤ) := ∑ i ∈ range 1999999, (c i).natAbs*error (arg i)
noncomputable def logSum (c : ℕ → ℤ) :=
  ∑ i ∈ range 1999999, (c i:ℝ)*Real.log (arg i).factorial

theorem sums_spec (c : ℕ → ℤ) :
    |logSum c-(totalScore c:ℝ)/scoreScale| ≤ (totalError c:ℝ)/errorScale := by
  unfold logSum totalScore totalError
  rw [Int.cast_sum,Nat.cast_sum,sum_div,sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨hp,hm⟩ := arg_bounds (mem_range.mp hi)
  have ab : ((c i).natAbs:ℝ)=|(c i:ℝ)| := by
    rw [←Int.cast_abs, ←Int.natCast_natAbs, Int.cast_natCast]
  rw [Int.cast_mul]
  conv_rhs => rw [Nat.cast_mul, ab]
  rw [show (c i:ℝ)*Real.log (arg i).factorial - ((c i:ℝ)*score (arg i))/scoreScale =
    (c i:ℝ)*(Real.log (arg i).factorial-(score (arg i):ℝ)/scoreScale) by ring,abs_mul]
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (score_spec hp hm) (abs_nonneg (c i:ℝ))

def expectedScore : ℤ := 6755399691203639146401807184
def expectedError : ℕ := 4017035531177936

theorem concrete_window {c : ℕ → ℤ} (s : totalScore c=expectedScore) (e : totalError c=expectedError) :
    999999618588 ≤ logSum c ∧ logSum c ≤ 1000000455471 := by
  have h := abs_le.mp (sums_spec c)
  rw [s,e] at h
  norm_num [expectedScore,expectedError,scoreScale,errorScale,unitQ] at h
  constructor <;> linarith

theorem anchor_of_integer_checks (s : totalScore coeff=expectedScore) (e : totalError coeff=expectedError) :
    |Chebyshev.psi (A:ℝ)-(A:ℝ)|≤500000 := by
  have h := concrete_window s e
  rw [exact_anchor_sum]
  change |logSum coeff-(1000000000000:ℝ)| ≤ 500000
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem first_cell_of_integer_checks (s : totalScore coeff=expectedScore) (e : totalError coeff=expectedError)
    {t : ℝ} (lo : 1000000000000 ≤ t) (hi : t ≤ 1000004194304) :
    -(0.80:ℝ) ≤ (t-Chebyshev.psi t)/Real.sqrt t ∧ (t-Chebyshev.psi t)/Real.sqrt t ≤ 0.81 :=
  ButheRow.Macrocell.buthe_of_anchor (anchor_of_integer_checks s e) lo hi

end ButheAnchor.Seven
