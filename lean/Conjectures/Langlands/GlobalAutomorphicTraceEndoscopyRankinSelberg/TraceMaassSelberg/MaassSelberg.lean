
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Green


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open scoped ComplexConjugate InnerProductSpace
variable {C : Type} [Fintype C]

def plane (u m : ℂ) (n : ℕ) : ℂ := u ^ n + m * (u⁻¹) ^ n

/-- Incoming coefficient 1, outgoing coefficient m. Core orthogonality
is unnecessary for the two-point identity. -/
structure Eisenstein (J : Jacobi C) (u m : ℂ) (φ : Wave C) : Prop where
  nonzero : u ≠ 0
  eigen : J.Eigen u φ
  constant : ∀ n, ray φ n = plane u m n

theorem conj_plane (u m : ℂ) (n : ℕ) :
    conj (plane u m n) = plane (conj u) (conj m) n := by simp [plane]

theorem plane_recurrence {a : ℂ} (ha : a ≠ 0) (m : ℂ) (n : ℕ) :
    plane a m n + plane a m (n+2) = eigenvalue a * plane a m (n+1) := by
  simp only [plane, eigenvalue, pow_succ]
  field_simp
  ring

def direct (a b m r : ℂ) (T : ℕ) : ℂ :=
  (a*b)^(T+1) - m*r*((a*b)⁻¹)^T

def mixed (a b m r : ℂ) (T : ℕ) : ℂ :=
  m*(a⁻¹)^T*b^(T+1) - r*a^(T+1)*(b⁻¹)^T

def maassSelberg (a b m r : ℂ) (T : ℕ) : ℂ :=
  direct a b m r T / (a*b-1) + mixed a b m r T / (b-a)

theorem eigen_difference {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a*b*(eigenvalue a - eigenvalue b) = (a-b)*(a*b-1) := by
  unfold eigenvalue
  field_simp
  ring

theorem plane_flux {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (m r : ℂ) (T : ℕ) :
    a*b*(plane a m (T+1)*plane b r T - plane a m T*plane b r (T+1)) =
      (a-b)*direct a b m r T - (a*b-1)*mixed a b m r T := by
  simp only [plane, direct, mixed, mul_inv, mul_pow, pow_succ]
  field_simp
  ring

variable {J : Jacobi C} {u v m r : ℂ} {φ ψ : Wave C}

theorem Eisenstein.boundary (hu : Eisenstein J u m φ) (hv : Eisenstein J v r ψ) (T : ℕ) :
    (eigenvalue u - eigenvalue (conj v)) * pairing J.w T φ ψ =
    plane u m (T+1) * plane (conj v) (conj r) T -
    plane u m T * plane (conj v) (conj r) (T+1) := by
  simpa only [flux, hu.constant, hv.constant, conj_plane, eigenvalue, map_add, map_inv₀]
    using J.eigen_green hu.eigen hv.eigen T

/-- Denominator-free form. This holds also at either collision. -/
theorem Eisenstein.cleared (hu : Eisenstein J u m φ) (hv : Eisenstein J v r ψ) (T : ℕ) :
    (u-conj v)*(u*conj v-1)*pairing J.w T φ ψ =
      (u-conj v)*direct u (conj v) m (conj r) T -
      (u*conj v-1)*mixed u (conj v) m (conj r) T := by
  have hb : conj v ≠ 0 := by simpa using hv.nonzero
  rw [← eigen_difference hu.nonzero hb, mul_assoc, hu.boundary hv,
    plane_flux hu.nonzero hb]

theorem Eisenstein.pair (hu : Eisenstein J u m φ) (hv : Eisenstein J v r ψ)
    (h₁ : u * conj v ≠ 1) (h₂ : u ≠ conj v) (T : ℕ) :
    pairing J.w T φ ψ = maassSelberg u (conj v) m (conj r) T := by
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h₂) (sub_ne_zero.mpr h₁))
  rw [hu.cleared hv]
  unfold maassSelberg
  have h₃ := sub_ne_zero.mpr (Ne.symm h₂)
  have h₄ := sub_ne_zero.mpr h₁
  field_simp
  ring

theorem exact_maass_selberg (hu : Eisenstein J u m φ) (hv : Eisenstein J v r ψ)
    (h₁ : u * conj v ≠ 1) (h₂ : u ≠ conj v) (T : ℕ) :
    ⟪packet J.w T ψ, packet J.w T φ⟫_ℂ =
      ((u * conj v)^(T+1) - m * conj r * ((u * conj v)⁻¹)^T) / (u * conj v - 1) +
      (m*(u⁻¹)^T*(conj v)^(T+1) - conj r*u^(T+1)*((conj v)⁻¹)^T) / (conj v - u) :=
  (hilbert_pairing J.pos T φ ψ).trans (hu.pair hv h₁ h₂ T)

theorem scaled_maass_selberg (hu : Eisenstein J u m φ) (hv : Eisenstein J v r ψ)
    (h₁ : u * conj v ≠ 1) (h₂ : u ≠ conj v) (T : ℕ) (c d : ℂ) :
    pairing J.w T (c • φ) (d • ψ) =
      c * conj d * maassSelberg u (conj v) m (conj r) T := by
  rw [pairing_smul_left, pairing_smul_right, hu.pair hv h₁ h₂, mul_assoc]

theorem unit_product (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num

theorem Eisenstein.scattering_product (h : Eisenstein J u m φ)
    (hu : ‖u‖ = 1) (hne : u ≠ conj u) : m * conj m = 1 := by
  have e := h.cleared h 0
  simp only [unit_product hu, direct, pow_zero, one_pow, mul_one, sub_self,
    mul_zero, zero_mul, sub_zero] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr hne))).symm

theorem Eisenstein.unitary (h : Eisenstein J u m φ) (hu : ‖u‖ = 1) (hne : u ≠ conj u) :
    ‖m‖ = 1 := by
  have e := h.scattering_product hu hne
  apply_fun norm at e
  rw [norm_mul, Complex.norm_conj, norm_one] at e
  nlinarith [norm_nonneg m]

end LanglandsAutomorphic.TraceMaassSelberg
