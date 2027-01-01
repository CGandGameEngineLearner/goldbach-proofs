import Conjectures.LanglandsBridges.Assembly.SupportSlope

namespace LiuEisenstein
noncomputable section
variable {G : Type} [Group G] {Γ M Q : Subgroup G} {n : ℕ} {D : Chart n}

/-- Cancel a point-dependent intercept, but retain a single exponential rate for all g. -/
theorem cancelLoss (A B C L τ loss w size : ℝ) (h : ℕ) (hτ : 0 ≤ τ)
    (hsize : size ≤ C + L * h) (hslope : (h : ℝ) / 2 - loss ≤ w)
    (u v : ℝ) (hu : u ≤ Real.exp (A + B * h)) (hv : v ≤ Real.exp (size - τ*w))
    (hv0 : 0 ≤ v) :
    Real.exp (-τ * loss) * (u*v) ≤
      Real.exp (A+C) * (Real.exp (B+L) * Real.exp (-τ/2)) ^ h := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hu hv hv0 (Real.exp_pos _).le) (Real.exp_pos (-τ * loss)).le)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hslope hτ]

/-- Re-normalize only the auxiliary estimate. The series and its Hecke identities
are always those of the original, unscaled inducing section. -/
theorem LeviSection.ofExponential (S : LeviSection D Γ M Q)
    (h : Cosets Γ Q → ℕ) (C q : ℕ) (hq : 1 ≤ q)
    (cnt : ∀ k, Set.Finite {i | h i = k} ∧ Set.ncard {i | h i = k} ≤ C * q ^ k)
    (g₀ : G) (i₀ : Cosets Γ Q) (unique : ∀ i, h i = 0 ↔ i = i₀)
    (a : D.Ω → ℂˣ) (unit : ∀ x, (a x : ℂ) * S.induce x (i₀.out.val⁻¹ * g₀) = 1)
    (A D₀ : G → ℝ) (B L : ℝ) (loss : G → ℕ) (zero : loss g₀ = 0)
    (τ : D.Ω → ℝ) (depth : ∀ x, 0 ≤ τ x)
    (rad : ∀ x, (q : ℝ) * Real.exp (B+L) * Real.exp (-τ x/2) < 1)
    (cont : Continuous (fun x => Real.exp (-τ x/2)))
    (small : ∀ ε : ℝ, 0 < ε → ∃ x, Real.exp (-τ x/2) < ε)
    (c : Q → ℂ) (Z : Q → Fin n → ℤ) (η : Fin n → ℝ)
    (mon : ∀ x p, (a x : ℂ) * S.value x p = c p * ∏ j, x.val j ^ Z p j)
    (monoBound : ∀ x (v : Fin n → ℤ), ‖∏ j, x.val j ^ v j‖ ≤
      Real.exp ((∑ j, |(v j : ℝ)|) - τ x * ∑ j, η j * (v j : ℝ)))
    (data : ∀ g (i : Cosets Γ Q) (p : Q), p.val⁻¹ * (i.out.val⁻¹ * g) ∈ M →
      ‖c p‖ ≤ Real.exp (A g + B * h i) ∧
      (∑ j, |(Z p j : ℝ)|) ≤ D₀ g + L * h i ∧
      (h i : ℝ)/2 - loss g ≤ ∑ j, η j * (Z p j : ℝ)) :
    ∃ b : ∀ g, ShellBounds S g, ∃ g₀ i₀,
      (∀ i, (b g₀).h i = 0 ↔ i = i₀) ∧ (∀ x, (b g₀).term x i₀ = 1) ∧
      Continuous (b g₀).r ∧ ∀ ε : ℝ, 0 < ε → ∃ x, (b g₀).r x < ε := by
  classical
  let f := fun g x => Real.exp (-τ x * (loss g : ℝ))
  let scale := fun g x => Units.mk0 ((f g x : ℂ) * (a x : ℂ))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Units.ne_zero _))
  have bound (g : G) (x : D.Ω) (i : Cosets Γ Q) :
      ‖(scale g x : ℂ) * S.induce x (i.out.val⁻¹ * g)‖ ≤
      Real.exp (A g+D₀ g) * (Real.exp (B+L) * Real.exp (-τ x/2)) ^ h i := by
    apply S.onSupport x _ _ _ (by positivity)
    intro p hp
    obtain ⟨hcoeff,hsize,hslope⟩ := data g i p hp
    rw [← norm_mul, ← norm_mul, mul_assoc]
    change ‖((f g x : ℂ) * (a x : ℂ)) * S.value x p‖ ≤ _
    rw [mul_assoc, mon, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < f g x from Real.exp_pos _), norm_mul]
    exact cancelLoss _ _ _ _ _ _ _ _ _ (depth x) hsize hslope _ _ hcoeff (monoBound x (Z p))
      (norm_nonneg _)
  let b : ∀ g, ShellBounds S g := fun g => {
    h := h, C := C, q := q, A := Real.exp (A g+D₀ g), B := Real.exp (B+L)
    r := fun x => Real.exp (-τ x/2), scale := scale g, hq := hq
    hA := (Real.exp_pos _).le, hB := (Real.exp_pos _).le, count := cnt
    radius := fun x => ⟨(Real.exp_pos _).le,rad x⟩, bound := bound g }
  refine ⟨b,g₀,i₀,unique,?_,cont,small⟩
  intro x
  change ((f g₀ x : ℂ) * (a x : ℂ)) * S.induce x (i₀.out.val⁻¹ * g₀) = 1
  simp [f,zero,unit]

/-- Derive the normalized Laurent form from the original twist, with the modulus
and fixed twist bundled into `δ`. No division by a zero section is permitted. -/
theorem LeviSection.relativeMonomial (S : LeviSection D Γ M Q)
    (p₀ : Q) (δ : Q → ℂˣ) (Z : Q → Fin n → ℤ)
    (law : ∀ x p, (S.twist x (S.proj p) : ℂ) = (δ p : ℂ) * ∏ j, x.val j ^ Z p j)
    (a : D.Ω → ℂˣ) (unit : ∀ x, (a x : ℂ) * S.value x p₀ = 1) :
    let c := fun p => (δ p : ℂ) * S.φ (S.proj p)
    ∀ x p, (a x : ℂ) * S.value x p = (c p / c p₀) * ∏ j, x.val j ^ (Z p j - Z p₀ j) := by
  intro c x p
  let χ := fun p => ∏ j, x.val j ^ Z p j
  have eq (q : Q) : S.value x q = c q * χ q := by
    unfold LeviSection.value c χ
    rw [law]; ring
  have he := unit x
  rw [eq] at he
  have inv : (a x : ℂ) = (c p₀ * χ p₀)⁻¹ := eq_inv_of_mul_eq_one_left he
  have ratio : (∏ j, x.val j ^ (Z p j - Z p₀ j)) = χ p / χ p₀ := by
    unfold χ
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_sub₀ (D.nz x j) _ _
  rw [ratio, inv, eq, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

#print axioms LeviSection.relativeMonomial
#print axioms LeviSection.ofExponential
end
end LiuEisenstein
