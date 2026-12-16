module

public import EHP.SamplingErrorConstants

@[expose] public section
noncomputable section
namespace EHP

/-- A rational upper bound for the trigonometric sampling error, throughout
the finite interpolation range. -/
theorem sampledErrorBound_seven (m k : ℕ) (hk : 7≤k) (hn : 28≤m+k) :
    sampledErrorBound m k ≤ (17/10:ℝ)*m/(k:ℝ)^2 := by
  let K : ℝ := k
  let x := Real.pi/(2*K)
  let A := K*Real.sin x
  let α := 1/A-2/Real.pi
  let β := 2/Real.pi-Real.cos x/A
  have hK : (7:ℝ)≤K := by
    dsimp only [K]
    exact_mod_cast hk
  have hKp : 0<K := by linarith
  have hx : 0<x := by dsimp only [x]; positivity
  have hxK : x*K=Real.pi/2 := by dsimp only [x]; field_simp
  have hsq : x^2*K^2=Real.pi^2/4 := by rw [←mul_pow,hxK]; ring
  have hp2 : Real.pi^2<10 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have hx2 : x^2≤6/100 := by
    nlinarith only [hsq,hp2,mul_nonneg (sq_nonneg x) (show 0≤K^2-49 by nlinarith only [hK])]
  have hA : 0<A := sampledSine_denominator_pos k (by omega)
  have hupper : A≤Real.pi/2 := by
    dsimp only [A]; nlinarith only [mul_le_mul_of_nonneg_left (Real.sin_le hx.le) hKp.le,hxK]
  have hlower : (Real.pi/2)*(1-x^2/6)≤A := by
    have hh := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hx.le) hKp.le
    have he : K*(x-x^3/6)=(Real.pi/2)*(1-x^2/6) := by rw [←hxK]; ring
    exact he ▸ hh
  have hA99 : Real.pi/2*(99/100:ℝ)≤A := by
    apply le_trans _ hlower
    exact mul_le_mul_of_nonneg_left (by linarith only [hx2]) (by positivity)
  have hα : 2*Real.pi*α*K^2≤169/100 := by
    have hnum : K^2*(Real.pi-2*A)≤Real.pi^3/24 := by
      have hh : Real.pi-2*A≤Real.pi*(x^2/6) := by nlinarith only [hlower]
      have h := mul_le_mul_of_nonneg_left hh (sq_nonneg K)
      nlinarith only [h,congrArg (fun a:ℝ => Real.pi*a/6) hsq]
    have he : 2*Real.pi*α*K^2=2*(K^2*(Real.pi-2*A))/A := by dsimp [α]; field_simp
    rw [he]
    apply (div_le_iff₀ hA).mpr
    have hp' := mul_le_mul_of_nonneg_left hp2.le (show 0≤Real.pi by positivity)
    nlinarith only [hnum,hA99,hp',Real.pi_pos]
  have hcos := Real.one_sub_sq_div_two_le_cos (x:=x)
  have hcos₀ : 0≤Real.cos x := by linarith only [hcos,hx2]
  have hβ : β*K^2≤Real.pi/4 := by
    have ht := div_le_div_of_nonneg_left hcos₀ hA hupper
    have hbase : 2/Real.pi-Real.cos x/(Real.pi/2)≤x^2/Real.pi := by
      apply (le_of_mul_le_mul_right (a:=Real.pi) _ Real.pi_pos)
      field_simp
      nlinarith only [hcos]
    have hh : β≤x^2/Real.pi := by dsimp [β]; linarith only [ht,hbase]
    have h := mul_le_mul_of_nonneg_right hh (sq_nonneg K)
    have he : x^2/Real.pi*K^2=Real.pi/4 := by field_simp; nlinarith only [hsq]
    rwa [he] at h
  have hβ₀ : 0≤β := sampledSine_lower_error_nonneg k (by omega)
  let D := 2*((m+k:ℕ):ℝ)-1
  have hD : (55:ℝ)≤D := by
    dsimp only [D]
    have h : (28:ℝ)≤(m+k:ℕ) := by exact_mod_cast hn
    linarith only [h]
  have hD₀ : 0<D := by linarith
  have hpow : (95/117:ℝ)^(m+k)≤1/100 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num)
  have htail : 2*Real.pi*(4*β/D*(95/117:ℝ)^(m+k))*K^2≤1/100 := by
    have hpre : 0≤4*β/D := by positivity
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hpre)
      (show 0≤2*Real.pi*K^2 by positivity)
    have hreduce : 2*Real.pi*K^2*(4*β/D*(1/100))≤1/100 := by
      have h := mul_le_mul_of_nonneg_left hβ (show 0≤8*Real.pi by positivity)
      field_simp
      nlinarith only [h,hD,hp2]
    calc
      _ = 2*Real.pi*K^2*(4*β/D*(95/117:ℝ)^(m+k)) := by ring
      _ ≤ _ := hh.trans hreduce
  change 2*Real.pi*(m:ℝ)*(α+4*β/D*(95/117:ℝ)^(m+k))≤(17/10:ℝ)*m/K^2
  apply (le_div_iff₀ (sq_pos_of_pos hKp)).mpr
  have h := mul_le_mul_of_nonneg_right (add_le_add hα htail) (Nat.cast_nonneg (α:=ℝ) m)
  nlinarith only [h]

end EHP
