import Conjectures.Goldbach.PoleLong.PoleWaves

/-! The exact Abel limit on the nonzero, absolutely distinct prime samples. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter Jacobi
open scoped Topology

theorem cos_value {p : ℕ} (hp : p.Prime) : Real.cos (angle p) = value p := by
  obtain ⟨hl,hu⟩ := abs_le.mp (prime_value_bound hp)
  exact Real.cos_arccos hl hu

theorem strict_square {p : ℕ} (hp : p.Prime) : value p ^ 2 ≠ 1 := by
  intro he
  have hc := square_integer hp.pos 1
  rw [he] at hc
  norm_num at hc
  have hh : coeffTau p ^ 2 = (2:ℤ)^2 * (p:ℤ)^11 := by
    have : (coeffTau p:ℝ)^2 = (2:ℝ)^2 * (p:ℝ)^11 := by linarith
    exact_mod_cast this
  have ht := congrArg Int.natAbs hh
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  have hv := congrArg (fun u : ℕ => u.factorization p) ht
  change ((coeffTau p).natAbs^2).factorization p = ((2:ℕ)^2*p^11).factorization p at hv
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero _ hp.ne_zero)] at hv
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    hp.factorization_self] at hv
  omega

theorem sin_prod (a b : ℝ) :
    Real.sin (a-b) * Real.sin (a+b) = Real.cos b ^ 2 - Real.cos a ^ 2 := by
  rw [Real.sin_sub,Real.sin_add]
  linear_combination Real.cos b ^ 2 * Real.sin_sq_add_cos_sq a -
    Real.cos a ^ 2 * Real.sin_sq_add_cos_sq b

theorem point_zero {r : ℝ} (hu : r < 1) : point r 0 = 1 := by
  simp [point,lens,div_self (pow_ne_zero 2 (sub_ne_zero.mpr hu.ne'))]

theorem point_vanish {a : ℝ} (ha : Real.sin a ≠ 0) :
    Tendsto (fun r => point r a) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have h : ContinuousAt (fun r => point r a) 1 := by
    unfold point lens
    fun_prop (disch := norm_num [ha])
  have he : point 1 a = 0 := by norm_num [point,lens]
  rw [← he]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

theorem kernel_limit {n p q : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hp : p ∈ samples n a) (hq : q ∈ samples n a) :
    Tendsto (fun r => kernel r (angle p) (angle q)) (𝓝[<] (1:ℝ))
      (𝓝 (if p = q then (1:ℝ)/2 else 0)) := by
  have hs := sample_proper (Y:=n) ha
  have hpr := hs.1 _ hp
  by_cases he : p = q
  · subst q
    have h : Real.sin (angle p) ≠ 0 := by
      intro he
      have ht := Real.sin_sq_add_cos_sq (angle p)
      rw [he,cos_value hpr] at ht
      exact strict_square hpr (by linarith)
    have hh : Real.sin (angle p + angle p) ≠ 0 := by
      rw [← two_mul,Real.sin_two_mul,cos_value hpr]
      exact mul_ne_zero (mul_ne_zero (by norm_num) h) (sample_nonzero ha hp).2
    have hz : Tendsto (fun r => point r (angle p-angle p)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
      rw [sub_self]
      exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hr =>
        (point_zero hr).symm)
    simpa only [kernel,ite_true,add_zero] using (hz.add (point_vanish hh)).div_const 2
  · have h : Real.sin (angle p-angle q) * Real.sin (angle p+angle q) ≠ 0 := by
      rw [sin_prod,cos_value hpr,cos_value (hs.1 _ hq)]
      exact hs.diff hq hp (Ne.symm he)
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    rw [ite_eq_right he]
    simpa only [kernel,zero_add,zero_div] using ((point_vanish h₁).add (point_vanish h₂)).div_const 2

theorem residue (n : ℕ) {a : Fin 30} (ha : a.val.Coprime 30) :
    Tendsto (trace (samples n a)) (𝓝[<] (1:ℝ)) (𝓝 ((samples n a).card / (2:ℝ))) := by
  have h := tendsto_finsetSum (s:=samples n a) fun p hp =>
    tendsto_finsetSum (s:=samples n a) fun q hq => kernel_limit ha hp hq
  have he : ∑ p ∈ samples n a, ∑ q ∈ samples n a, (if p=q then (1:ℝ)/2 else 0) =
      (samples n a).card / (2:ℝ) := by
    calc
      _ = ∑ _p ∈ samples n a, (1:ℝ)/2 := by
        refine sum_congr rfl fun p hp => ?_
        simp [hp]
      _ = _ := by simp [div_eq_mul_inv]
  rw [← he]
  exact h

end HeckeShadow.Pole
