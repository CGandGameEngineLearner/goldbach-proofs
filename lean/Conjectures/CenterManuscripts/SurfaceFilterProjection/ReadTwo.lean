import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Circuit
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.MainCompare

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
-- Two-term version of SurfaceCore.reading, using const_expansion to remove all lower terms.
theorem readingTwo (n : ℕ) (c r : ℚ) (f ρ g : Polynomial ℚ) (hf0 : f ≠ 0)
    (hlin : ∀ x y : ℚ, f ∣ C x + C y * (X - C c) → x = 0 ∧ y = 0)
    (hρ : f ∣ ρ - (X - C c)) (hρ2 : f ^ (n + 2) ∣ ρ ^ 2 - C r) (hg : IsCoprime f g)
    (Dq b : ℚ) (α' β' γ' : Polynomial ℚ) (hα : f ^ (n + 2) ∣ α' - C Dq * ρ)
    (hβ : f ^ (n + 2) ∣ β' - C (Dq * b)) (hγ : f ^ (n + 2) ∣ γ' - C Dq)
    (E : P3) (u : Polynomial ℚ)
    (hu : f ^ (n + 2) ∣ u - evQ ![f * g * α', f * g * β', f * g * γ'] E)
    (hux : (f * g)^n ∣ u) :
    f ^ (n+2) ∣ u - ((f*g)^n * (C (Dq^n) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent n E)) +
      (f*g)^(n+1) * (C (Dq^(n+1)) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent (n+1) E))) := by
  set F := f * g
  set M := E.totalDegree + n + 3
  have hE' := sum_hc E M (by omega)
  -- linear forms of each homogeneous piece
  have hlin' : ∀ j, ∃ xy : ℚ × ℚ, f ^ (n + 2) ∣
      evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E) - (C xy.1 + C xy.2 * ρ) := by
    intro j
    obtain ⟨x, y, h⟩ := evQ_lin (f ^ (n + 2)) ρ r b hρ2 (MvPolynomial.homogeneousComponent j E)
    exact ⟨(x, y), h⟩
  choose xy hxy using hlin'
  -- each piece of u
  have piece : ∀ j, f ^ (n + 2) ∣
      evQ ![F * α', F * β', F * γ'] (MvPolynomial.homogeneousComponent j E) -
        F ^ j * (C (Dq ^ j * (xy j).1) + C (Dq ^ j * (xy j).2) * ρ) := by
    intro j
    have hh := MvPolynomial.homogeneousComponent_isHomogeneous j E
    have e1 : evQ ![F * α', F * β', F * γ'] (MvPolynomial.homogeneousComponent j E) =
        F ^ j * evQ ![α', β', γ'] (MvPolynomial.homogeneousComponent j E) := by
      rw [← evQ_smul hh]; congr 1; congr 1; funext i; fin_cases i <;> rfl
    have e2 : evQ ![C Dq * ρ, C (Dq * b), C Dq] (MvPolynomial.homogeneousComponent j E) =
        C (Dq ^ j) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E) := by
      rw [map_pow, ← evQ_smul hh]; congr 1; congr 1; funext i; fin_cases i <;> simp [map_mul]
    have c1 := evQ_congr (f ^ (n + 2)) ![α', β', γ'] ![C Dq * ρ, C (Dq * b), C Dq]
      (fun i => by
        fin_cases i
        · simpa using hα
        · simpa [map_mul] using hβ
        · simpa using hγ) (MvPolynomial.homogeneousComponent j E)
    rw [e2] at c1
    have c2 := hxy j
    rw [e1]
    have : F ^ j * evQ ![α', β', γ'] (MvPolynomial.homogeneousComponent j E) -
        F ^ j * (C (Dq ^ j * (xy j).1) + C (Dq ^ j * (xy j).2) * ρ) =
        F ^ j * ((evQ ![α', β', γ'] (MvPolynomial.homogeneousComponent j E) -
          C (Dq ^ j) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E)) +
          C (Dq ^ j) * (evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E) -
            (C (xy j).1 + C (xy j).2 * ρ))) := by
      simp only [map_mul]; ring
    rw [this]
    exact dvd_mul_of_dvd_right (dvd_add c1 (dvd_mul_of_dvd_right c2 _)) _
  set T := fun j => F ^ j * (C (Dq ^ j * (xy j).1) + C (Dq ^ j * (xy j).2) * ρ)
  have hT : f ^ (n + 2) ∣ u - ∑ j ∈ Finset.range M, T j := by
    have : u - ∑ j ∈ Finset.range M, T j = (u - evQ ![F * α', F * β', F * γ'] E) +
        ∑ j ∈ Finset.range M, (evQ ![F * α', F * β', F * γ']
          (MvPolynomial.homogeneousComponent j E) - T j) := by
      rw [Finset.sum_sub_distrib, ← map_sum, hE']; ring
    rw [this]
    exact dvd_add hu (Finset.dvd_sum (fun j _ => piece j))
  have hdvdF : ∀ j, n ≤ j → f ^ n ∣ T j := by
    intro j hj
    have : F ^ j = f ^ n * (g ^ n * F ^ (j - n)) := by
      rw [show j = n + (j - n) by omega, pow_add]; simp only [F, mul_pow]
      rw [show n + (j - n) - n = j - n by omega]; ring
    simp only [T]; rw [this, mul_assoc]; exact dvd_mul_right _ _
  have hdvdF1 : ∀ j, n + 2 ≤ j → f ^ (n + 2) ∣ T j := by
    intro j hj
    have : F ^ j = f ^ (n + 2) * (g ^ (n + 2) * F ^ (j - (n + 2))) := by
      rw [show j = (n + 2) + (j - (n + 2)) by omega, pow_add]; simp only [F, mul_pow]
      rw [show n + 2 + (j - (n + 2)) - (n + 2) = j - (n + 2) by omega]; ring
    simp only [T]; rw [this, mul_assoc]; exact dvd_mul_right _ _
  have hsplit : ∑ j ∈ Finset.range M, T j =
      ∑ j ∈ Finset.range n, T j + (T n + T (n+1) + ∑ j ∈ Finset.Ico (n + 2) M, T j) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le n) (show n ≤ M by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show n < M by omega), Finset.sum_eq_sum_Ico_succ_bot (show n+1 < M by omega), ← Finset.range_eq_Ico,add_assoc (T n)]
  have hB : f ^ (n + 2) ∣ ∑ j ∈ Finset.Ico (n + 2) M, T j :=
    Finset.dvd_sum (fun j hj => hdvdF1 j (Finset.mem_Ico.mp hj).1)
  have hun : f ^ n ∣ u := by
    obtain ⟨_,hux⟩ := hux; rw [hux]; simp only [F, mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hlow : f ^ n ∣ ∑ j ∈ Finset.range n, T j := by
    have h1 : f ^ n ∣ u - ∑ j ∈ Finset.range M, T j := (pow_dvd_pow f (by omega)).trans hT
    have h2 : f ^ n ∣ ∑ j ∈ Finset.range M, T j := (dvd_sub_right hun).mp h1
    rw [hsplit] at h2
    have h3 : f ^ n ∣ T n + T (n+1) + ∑ j ∈ Finset.Ico (n + 2) M, T j :=
      dvd_add (dvd_add (hdvdF n le_rfl) (hdvdF (n+1) (by omega))) ((pow_dvd_pow f (by omega)).trans hB)
    exact (dvd_add_left h3).mp h2
  have hzero := const_expansion c f ρ g hf0 hlin hρ hg n (fun j => Dq ^ j * (xy j).1)
    (fun j => Dq ^ j * (xy j).2) hlow
  have hsum0 : ∑ j ∈ Finset.range n, T j = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      obtain ⟨h1, h2⟩ := hzero j (Finset.mem_range.mp hj)
      simp only [T, h1, h2, map_zero, zero_mul, add_zero, mul_zero])
  have hterm (j : ℕ) : f^(n+2) ∣ T j - F ^ j *
      (C (Dq ^ j) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E)) := by
    let K := C (Dq ^ j * (xy j).1) + C (Dq ^ j * (xy j).2) * ρ
    have hK2 : f ^ (n + 2) ∣ K - C (Dq ^ j) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E) := by
      have h := hxy j
      have e : K - C (Dq ^ j) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E) =
            -(C (Dq ^ j) * (evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E) -
              (C (xy j).1 + C (xy j).2 * ρ))) := by
        simp only [K, map_mul]; ring
      rw [e]; exact (dvd_neg).mpr (dvd_mul_of_dvd_right h _)
    exact (by rw [show T j = F^j*K from rfl, ← mul_sub]; exact dvd_mul_of_dvd_right hK2 _)
  rw [hsplit, hsum0, zero_add] at hT
  have hh := dvd_add (dvd_add hT hB) (dvd_add (hterm n) (hterm (n+1)))
  convert hh using 1
  simp only [F]
  ring

end
end SFP
