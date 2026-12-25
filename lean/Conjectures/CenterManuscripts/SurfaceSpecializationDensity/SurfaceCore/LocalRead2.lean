import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LocalRead

/-!
The reading (eval24) at one place.
-/

namespace SurfaceCore

open Polynomial

noncomputable section

theorem evQ_sq (x : Fin 3 → Polynomial ℚ) (p : P3) :
    evQ x (sq p) = evQ (fun i => x i ^ 2) p := by
  have h : (evQ x).comp (sq : P3 →ₐ[ℤ] P3).toRingHom = evQ (fun i => x i ^ 2) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evQ, sq]
    · intro i; fin_cases i <;> simp [evQ, sq]
  exact congrArg (fun φ : P3 →+* _ => φ p) h

theorem sum_hc (E : P3) (M : ℕ) (hM : E.totalDegree < M) :
    ∑ j ∈ Finset.range M, MvPolynomial.homogeneousComponent j E = E := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent E]
  refine (Finset.sum_subset (fun j hj => by simp at hj ⊢; omega) (fun j _ hj => ?_)).symm
  simp at hj
  exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)

/-- The reading at one place. -/
theorem reading (n : ℕ) (c r : ℚ) (f ρ g : Polynomial ℚ) (hf0 : f ≠ 0)
    (hlin : ∀ x y : ℚ, f ∣ C x + C y * (X - C c) → x = 0 ∧ y = 0)
    (hρ : f ∣ ρ - (X - C c)) (hρ2 : f ^ (n + 1) ∣ ρ ^ 2 - C r) (hg : IsCoprime f g)
    (Dq b : ℚ) (α' β' γ' : Polynomial ℚ) (hα : f ^ (n + 1) ∣ α' - C Dq * ρ)
    (hβ : f ^ (n + 1) ∣ β' - C (Dq * b)) (hγ : f ^ (n + 1) ∣ γ' - C Dq)
    (E : P3) (u Xp : Polynomial ℚ)
    (hu : f ^ (n + 1) ∣ u - evQ ![f * g * α', f * g * β', f * g * γ'] E)
    (hux : u = (f * g) ^ n * Xp)
    (pz Mo : P3) (hMo : evQ ![ρ, C b, 1] Mo = ρ)
    (hE : MvPolynomial.homogeneousComponent n E = Mo * sq pz) :
    f ∣ Xp - C (Dq ^ n) * ρ * evQ ![C r, C (b ^ 2), 1] pz := by
  set F := f * g
  set M := E.totalDegree + n + 2
  have hE' := sum_hc E M (by omega)
  -- linear forms of each homogeneous piece
  have hlin' : ∀ j, ∃ xy : ℚ × ℚ, f ^ (n + 1) ∣
      evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent j E) - (C xy.1 + C xy.2 * ρ) := by
    intro j
    obtain ⟨x, y, h⟩ := evQ_lin (f ^ (n + 1)) ρ r b hρ2 (MvPolynomial.homogeneousComponent j E)
    exact ⟨(x, y), h⟩
  choose xy hxy using hlin'
  -- each piece of u
  have piece : ∀ j, f ^ (n + 1) ∣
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
    have c1 := evQ_congr (f ^ (n + 1)) ![α', β', γ'] ![C Dq * ρ, C (Dq * b), C Dq]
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
  have hT : f ^ (n + 1) ∣ u - ∑ j ∈ Finset.range M, T j := by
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
  have hdvdF1 : ∀ j, n + 1 ≤ j → f ^ (n + 1) ∣ T j := by
    intro j hj
    have : F ^ j = f ^ (n + 1) * (g ^ (n + 1) * F ^ (j - (n + 1))) := by
      rw [show j = (n + 1) + (j - (n + 1)) by omega, pow_add]; simp only [F, mul_pow]
      rw [show n + 1 + (j - (n + 1)) - (n + 1) = j - (n + 1) by omega]; ring
    simp only [T]; rw [this, mul_assoc]; exact dvd_mul_right _ _
  have hsplit : ∑ j ∈ Finset.range M, T j =
      ∑ j ∈ Finset.range n, T j + (T n + ∑ j ∈ Finset.Ico (n + 1) M, T j) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le n) (show n ≤ M by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show n < M by omega), ← Finset.range_eq_Ico]
  have hB : f ^ (n + 1) ∣ ∑ j ∈ Finset.Ico (n + 1) M, T j :=
    Finset.dvd_sum (fun j hj => hdvdF1 j (Finset.mem_Ico.mp hj).1)
  have hun : f ^ n ∣ u := by
    rw [hux]; simp only [F, mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hlow : f ^ n ∣ ∑ j ∈ Finset.range n, T j := by
    have h1 : f ^ n ∣ u - ∑ j ∈ Finset.range M, T j := (pow_dvd_pow f (by omega)).trans hT
    have h2 : f ^ n ∣ ∑ j ∈ Finset.range M, T j := (dvd_sub_right hun).mp h1
    rw [hsplit] at h2
    have h3 : f ^ n ∣ T n + ∑ j ∈ Finset.Ico (n + 1) M, T j :=
      dvd_add (hdvdF n le_rfl) ((pow_dvd_pow f (by omega)).trans hB)
    exact (dvd_add_left h3).mp h2
  have hzero := const_expansion c f ρ g hf0 hlin hρ hg n (fun j => Dq ^ j * (xy j).1)
    (fun j => Dq ^ j * (xy j).2) hlow
  have hsum0 : ∑ j ∈ Finset.range n, T j = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      obtain ⟨h1, h2⟩ := hzero j (Finset.mem_range.mp hj)
      simp only [T, h1, h2, map_zero, zero_mul, add_zero, mul_zero])
  have htop : f ^ (n + 1) ∣ u - T n := by
    rw [hsplit, hsum0, zero_add] at hT
    have := dvd_add hT hB
    convert this using 1; ring
  set K := C (Dq ^ n * (xy n).1) + C (Dq ^ n * (xy n).2) * ρ
  have hXK : f ∣ Xp - K := by
    have e : u - T n = f ^ n * (g ^ n * (Xp - K)) := by
      simp only [T, hux, F, mul_pow, K]; ring
    rw [e, pow_succ] at htop
    have h2 := (mul_dvd_mul_iff_left (pow_ne_zero n hf0)).mp htop
    exact (IsCoprime.pow_right hg).dvd_of_dvd_mul_left h2
  have hK2 : f ∣ K - C (Dq ^ n) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent n E) := by
    have h := (dvd_pow_self f (by omega : n + 1 ≠ 0)).trans (hxy n)
    have e : K - C (Dq ^ n) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent n E) =
        -(C (Dq ^ n) * (evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent n E) -
          (C (xy n).1 + C (xy n).2 * ρ))) := by
      simp only [K, map_mul]; ring
    rw [e]; exact (dvd_neg).mpr (dvd_mul_of_dvd_right h _)
  have hval : evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent n E) =
      ρ * evQ (fun i => (![ρ, C b, 1] i) ^ 2) pz := by
    rw [hE, map_mul, hMo, evQ_sq]
  have hc3 : f ∣ evQ (fun i => (![ρ, C b, 1] i) ^ 2) pz - evQ ![C r, C (b ^ 2), 1] pz := by
    refine evQ_congr f _ _ (fun i => ?_) pz
    fin_cases i
    · exact (dvd_pow_self f (by omega : n + 1 ≠ 0)).trans hρ2
    · simp
    · simp
  have e : Xp - C (Dq ^ n) * ρ * evQ ![C r, C (b ^ 2), 1] pz =
      (Xp - K) + (K - C (Dq ^ n) * evQ ![ρ, C b, 1] (MvPolynomial.homogeneousComponent n E)) +
        C (Dq ^ n) * ρ * (evQ (fun i => (![ρ, C b, 1] i) ^ 2) pz - evQ ![C r, C (b ^ 2), 1] pz) := by
    rw [hval]; ring
  rw [e]
  exact dvd_add (dvd_add hXK hK2) (dvd_mul_of_dvd_right hc3 _)

end

end SurfaceCore
