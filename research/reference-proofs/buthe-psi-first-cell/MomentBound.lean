import AnchorGroups

open Finset Real

namespace ButheAnchor.Seven

def scale : ℕ := 2^40
def exponent (q : ℕ) := q.log2+1
def digit (q : ℕ) := (2^(exponent q)-q)*2^(40-exponent q)

private theorem coordinates {q : ℕ} (hp : 0<q) (hmax : q < 2^40) :
    0 ≤ (digit q:ℝ)/scale ∧ (digit q:ℝ)/scale ≤ 1/2 ∧
    (q:ℝ) = (2:ℝ)^(exponent q)*(1-(digit q:ℝ)/scale) := by
  have hlo : 2^q.log2 ≤ q := Nat.log2_self_le hp.ne'
  have hhi : q < 2^(exponent q) := Nat.lt_log2_self
  have hk : exponent q ≤ 40 := by
    unfold exponent
    by_contra! hh
    have hpow : (2:ℕ)^40 ≤ 2^q.log2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have prod : (2:ℝ)^(exponent q)*(2:ℝ)^(40-exponent q) = (scale:ℝ) := by
    rw [← pow_add,Nat.add_sub_of_le hk]; norm_num [scale]
  have digitR : (digit q:ℝ) = ((2:ℝ)^(exponent q)-q)*2^(40-exponent q) := by
    simp [digit,Nat.cast_sub hhi.le]
  have half : (2:ℝ)^(exponent q) ≤ 2*(q:ℝ) := by
    unfold exponent; rw [pow_succ]
    exact_mod_cast (show 2^q.log2*2 ≤ 2*q by omega)
  have pos : (0:ℝ) < scale := by norm_num [scale]
  have power : (0:ℝ) < 2^(40-exponent q) := by positivity
  refine ⟨by positivity, (div_le_iff₀ pos).2 ?_, ?_⟩
  · rw [digitR,←prod]
    nlinarith [mul_nonneg (sub_nonneg.mpr half) power.le]
  · rw [digitR,←prod]
    field_simp
    <;> ring

noncomputable def taylor (x : ℝ) := ∑ i ∈ range 32, x^(i+1)/(i+1)

theorem log_window {q : ℕ} (hp : 0<q) (hmax : q<2^40) :
    |Real.log (q:ℝ) - ((exponent q:ℝ)*Real.log 2 - taylor ((digit q:ℝ)/scale))| ≤
      1/(2:ℝ)^32 := by
  obtain ⟨nn,hl,eq⟩ := coordinates hp hmax
  let x : ℝ := (digit q:ℝ)/scale
  change 0 ≤ x at nn
  change x ≤ 1/2 at hl
  change (q:ℝ) = 2^(exponent q)*(1-x) at eq
  have hx : |x|<1 := by rw [abs_of_nonneg nn]; linarith
  have z := Real.abs_log_sub_add_sum_range_le hx 32
  rw [abs_of_nonneg nn] at z
  have l : Real.log (q:ℝ) = (exponent q:ℝ)*Real.log 2 + Real.log (1-x) := by
    rw [eq,Real.log_mul (by positivity) (by linarith : (1-x)≠0), Real.log_pow]
  have den : 0 < 1-x := by linarith
  have e : x^(32+1)/(1-x) ≤ 1/(2:ℝ)^32 := by
    apply (div_le_iff₀ den).2
    have qpow := pow_le_pow_left₀ nn hl 33
    norm_num1 at qpow ⊢
    linarith
  change |Real.log (q:ℝ)-((exponent q:ℝ)*Real.log 2-taylor x)| ≤ _
  rw [l,show (exponent q:ℝ)*Real.log 2 + Real.log (1-x) -
    ((exponent q:ℝ)*Real.log 2-taylor x) = taylor x + Real.log (1-x) by ring]
  exact z.trans e

noncomputable def estimate (q : ℕ) : ℝ :=
  ((q:ℝ)+1/2)*((exponent q:ℝ)*Real.log 2-taylor ((digit q:ℝ)/scale))-q+23/24

theorem factorial_window {q : ℕ} (hp : 0<q) (hmax : q<2^40) :
    |Real.log q.factorial-estimate q| ≤ 1/24+((q:ℝ)+1/2)/2^32 := by
  have r := stirlingWindow (k:=1) (by decide) hp
  have r1 : remainder 1=1 := by norm_num [remainder]
  rw [r1] at r
  have le := abs_le.mp (log_window hp hmax)
  have non : (0:ℝ) ≤ (q:ℝ)+1/2 := by positivity
  have lhs := mul_le_mul_of_nonneg_left le.1 non
  have rhs := mul_le_mul_of_nonneg_left le.2 non
  unfold remainder at r
  unfold estimate
  apply abs_le.mpr
  constructor <;> norm_num1 at * <;> linarith only [r.1,r.2,lhs,rhs]

end ButheAnchor.Seven
