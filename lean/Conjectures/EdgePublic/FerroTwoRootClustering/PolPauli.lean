import Conjectures.EdgePublic.FerroTwoRootClustering.PolTrace

noncomputable section
namespace FTOD.Two

open Filter Matrix Axis Equiv Finset
open scoped Topology Classical
variable {l : ℕ} {β m : ℝ}

private lemma odd_raw (B : Finset (X l)) (σ : Perm (X l)) (q : ℕ) :
    pauliRaw B σ 0 (2*q+1) = 0 := by
  let f := fun u : X l → Bool =>
    if u ∘ σ = u then (∑ i ∈ B, spinValue (u i))^(2*q+1) else 0
  let g := @Lee.invertSpin (X l)
  have hg : Function.Involutive g := by
    intro u
    funext i
    simp [g,Lee.invertSpin]
  have hf (u) : f (g u) = -f u := by
    have hev : g u ∘ σ = g u ↔ u ∘ σ = u :=
      hg.injective.eq_iff (a:=u ∘ σ) (b:=u)
    unfold f
    rw [if_congr hev rfl rfl]
    split
    · simp only [g,Lee.invertSpin,spinValue_not,sum_neg_distrib]
      exact (show Odd (2*q+1) from ⟨q,rfl⟩).neg_pow _
    · simp
  have hh : (∑ u, f (g u)) = ∑ u, f u :=
    Fintype.sum_equiv hg.toPerm _ _ fun _ => rfl
  simp only [hf,sum_neg_distrib] at hh
  rw [pauli_zero]
  change ∑ u, f u = 0
  linarith only [hh]

theorem odd_thermal (B : Finset (X l)) (β : ℝ) (ρ : Perm (X l)) (q : ℕ) :
    thermal l β (az B^(2*q+1) * FSM.T ρ) = 0 := by
  rw [← coeff_az,pauliMean,pauliSum]
  simp only [odd_raw,mul_zero,sum_const_zero,zero_div]

variable (s : Scale)

theorem marked_sphere (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ)
    (ρ : ∀ n, Perm (X (s.l n))) (hρ : ∀ n, ρ n * ρ n = 1) :
    Tendsto (fun n => thermal (s.l n) β (casimir (s.block n)^q * FSM.T (ρ n)) -
      m^(2*q) * thermal (s.l n) β (FSM.T (ρ n))) atTop (𝓝 0) := by
  have hl := s.centered_square_zero hb (mag_range hb hg).1 hs (s.tail hb hg) q
  have hu := hl.sqrt
  rw [Real.sqrt_zero] at hu
  refine squeeze_zero_norm (fun n => ?_) hu
  have hh := twist_cs hb (hρ n) (s.centered_symm m q n)
  rw [Real.norm_eq_abs]
  have hi := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hh :
    |thermal (s.l n) β (s.centered m q n * FSM.T (ρ n))|^2 ≤ thermal (s.l n) β (s.centered m q n ^ 2))
  rw [Scale.centered,sub_mul, Matrix.smul_mul,one_mul,thermal_sub,thermal_smul] at hi
  exact hi

def evenTerm (m : ℝ) (q : ℕ) := m^(2*q)/(2*(q:ℝ)+1)

theorem marked_az (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ)
    (ρ : ∀ n, Perm (X (s.l n))) (hρ : ∀ n, ρ n * ρ n = 1) :
    Tendsto (fun n => thermal (s.l n) β (az (s.block n)^(2*q) * FSM.T (ρ n)) -
      evenTerm m q * thermal (s.l n) β (FSM.T (ρ n))) atTop (𝓝 0) := by
  have hr := s.pauli_rotate (fun n => coeff β (ρ n)) (fun n => coeff_sum hb (hρ n)) q
  simp only [coeff_sphere,coeff_az] at hr
  have hh := ((marked_sphere s hb hg hs q ρ hρ).sub hr).div_const (2*(q:ℝ)+1)
  rw [sub_zero,zero_div] at hh
  refine hh.congr fun n => ?_
  unfold evenTerm
  field_simp
  ring

theorem plain_az (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ) :
    Tendsto (fun n => thermal (s.l n) β (az (s.block n)^(2*q))) atTop (𝓝 (evenTerm m q)) := by
  have hh := (marked_az s hb hg hs q (fun _ => 1) (fun _ => one_mul _)).add_const (evenTerm m q)
  simpa only [unit_T, mul_one,thermal_one _ hb,sub_add_cancel,zero_add] using hh

end FTOD.Two
