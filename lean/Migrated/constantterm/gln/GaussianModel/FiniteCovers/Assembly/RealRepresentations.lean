-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Defs
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.UnitarySpectra
import GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations Filter Automorphic Polynomial
open LanglandsGroupTheory.Forms (powerSum)
open Motives.Arithmetic (eq_of_power_sums)
open scoped ComplexConjugate

variable {Z : Flow} (R : Rep Z) {z : Z} {α : ℂ} {Λ : Local Z} {a : ℕ}

def size (a : ℕ) (z : Z) : ℝ := Real.exp (a * Z.pos z / 2)

theorem size_pow (z : Z) (n : ℕ) : size a (z ^ n) = size a z ^ n := by
  rw [size, size, ← Real.exp_nat_mul, Z.pos_pow]; congr 1; ring

theorem size_eq {x : ℝ} (p : 0 < x) (h : Z.pos z = Real.log x) : size a z = √x ^ a := by
  rw [size, h, mul_div_assoc, Real.exp_nat_mul, Real.exp_half, Real.exp_log p]

theorem theta_of_mem (m : z ∈ R.H) : R.Θ z = (size R.a z : ℂ) • (R.ρ ⟨z, m⟩).1 := dite_eq_left m

theorem theta_pow (m : z ∈ R.H) (n : ℕ) : R.Θ (z ^ n) = R.Θ z ^ n := by
  rw [theta_of_mem R m, theta_of_mem R (pow_mem m n), _root_.smul_pow, size_pow, Complex.ofReal_pow, ← SubmonoidClass.coe_pow, ← map_pow]; rfl

theorem tr_pow (m : z ∈ R.H) (n : ℕ) : R.tr (z ^ n) = powerSum (R.Θ z).charpoly.roots n := by
  rw [Rep.tr, theta_pow R m, Motives.Induction.trace_pow]; rfl

theorem isChar_trace : IsChar R.d fun x : R.H => (R.ρ x).1.trace :=
  ⟨(Submonoid.subtype _).comp R.ρ.toMonoidHom, continuous_subtype_val.comp R.ρ.continuous, fun x => (R.ρ x).2, fun _ => rfl⟩

theorem roots_smul {n : Type} [Fintype n] [DecidableEq n] (c : ℂ) (A : Matrix n n ℂ) : (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) :=
  eq_of_power_sums fun k => by
    rw [← Motives.Induction.trace_pow, _root_.smul_pow, Matrix.trace_smul, Motives.Induction.trace_pow]
    simp [mul_pow, Multiset.sum_map_mul_left]

theorem norm_unitary_root {d} {A : Matrix.unitaryGroup (Fin d) ℂ} (h : α ∈ A.1.charpoly.roots) : ‖α‖ = 1 := by
  have := (LanglandsGroupTheory.Forms.isSpectrum_roots (Matrix.unitaryGroup (Fin d) ℂ).subtype continuous_subtype_val (·.2)).norm_eq (g := A) (z := α)
  rw [Submonoid.subtype_apply] at this
  exact this h

open scoped ComplexOrder in
theorem eq_one_of_trace_card {n : Type} [Fintype n] [DecidableEq n] {A : Matrix.unitaryGroup n ℂ} (h : A.1.trace = Fintype.card n) : A = 1 :=
  Subtype.ext <| sub_eq_zero.1 <| Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 <| by
    simp [mul_sub, sub_mul, show A.1.conjTranspose * A.1 = 1 from A.2.1, h]

theorem eq_one_of_trace {d} {A : Matrix.unitaryGroup (Fin d) ℂ} (h : A.1.trace = d) : A = 1 := eq_one_of_trace_card (by simpa)

theorem roots_of_mem (m : z ∈ R.H) : (R.Θ z).charpoly.roots = (R.ρ ⟨z, m⟩).1.charpoly.roots.map ((size R.a z : ℂ) * ·) := by
  rw [theta_of_mem R m, roots_smul]

theorem norm_root (m : z ∈ R.H) (h : α ∈ (R.Θ z).charpoly.roots) : ‖α‖ = size R.a z := by
  rw [roots_of_mem R m, Multiset.mem_map] at h
  obtain ⟨x, h, rfl⟩ := h
  rw [norm_mul, norm_unitary_root h, mul_one]
  exact Complex.norm_of_nonneg (Real.exp_pos _).le

def monomials (a : ℕ) : AddSubmonoid (ℂˣ → ℂ) where
  carrier := {f | ∃ (d : ℕ) (h : Fin d → ℕ), (∀ i, h i ≤ a) ∧ ∀ u, f u = ∑ i, u.1 ^ h i * conj u.1 ^ (a - h i)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨_, h, l, e⟩ ⟨_, h', l', e'⟩ =>
    ⟨_, Fin.append h h', Fin.addCases (by simpa) (by simpa), by simp [e, e', Fin.sum_univ_add]⟩

structure IsInduced (R' : Rep Z) : Prop where
  real : R'.IsReal
  weight : R'.a = R.a
  tr : ∃ s : Multiset Z, (∃ g ∈ s, g ∈ R.H) ∧ ∀ z, R'.tr z = (s.map fun g => R.tr (g * z * g⁻¹) + conj (R.tr (g * z * g⁻¹))).sum

namespace IsInduced
variable {R} {R' : Rep Z} (h : IsInduced R R')
include h

end IsInduced
end FiniteCoverTheory.Join
