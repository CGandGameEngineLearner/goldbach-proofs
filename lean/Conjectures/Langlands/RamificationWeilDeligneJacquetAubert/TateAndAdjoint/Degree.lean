
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Poisson
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Continuation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A splitting of the degree lattice identifies the idele classes with ℤ × K.
The section need not be a homomorphism. We descend the theta sum through
principal ideles before using inversion on the compact kernel. -/
noncomputable section
open Filter Topology
namespace LanglandsAutomorphic.TateAndAdjoint

open MeasureTheory

variable {F A K : Type*} [Field F] [CommRing A] [Algebra F A]

def principal (F A : Type*) [Field F] [CommRing A] [Algebra F A] : Fˣ →* Aˣ :=
  Units.map (algebraMap F A).toMonoidHom

def theta (F : Type*) [Field F] [Algebra F A] (f : A → ℂ) (a : Aˣ) : ℂ :=
  ∑' x : Fˣ, f ((a : A) * algebraMap F A (x : F))

theorem theta_full (D : AdelicData F A) {f : A → ℂ} (hf : f ∈ D.S) (a : Aˣ) :
    theta F f a + f 0 = ∑' x : F, f ((a : A) * algebraMap F A x) := by
  classical
  rw [(D.summable hf a).tsum_eq_add_tsum_ite 0, map_zero, mul_zero, add_comm]
  congr 1
  have e : Function.Injective (fun x : Fˣ => (x : F)) := Units.val_injective
  let g (x : F) := if x = 0 then 0 else f ((a : A) * algebraMap F A x)
  have hg : ∀ x ∉ Set.range (fun x : Fˣ => (x : F)), g x = 0 := by
    intro x hx
    by_cases h : x = 0
    · simp [g, h]
    exact (hx ⟨Units.mk0 x h, rfl⟩).elim
  simpa [Function.comp_def, theta, g] using e.tsum_eq (f := g) (fun x hx => by by_contra hn; exact hx (hg x hn))

theorem theta_principal (f : A → ℂ) (a : Aˣ) (x : Fˣ) :
    theta F f (a * principal F A x) = theta F f a := by
  simpa [theta, mul_assoc, principal] using (Equiv.mulLeft x).tsum_eq
    (fun b : Fˣ => f ((a : A) * algebraMap F A (b : F)))

variable [CommGroup K] [TopologicalSpace K]

structure DegreeModel (D : AdelicData F A) (K : Type*) [CommGroup K] [TopologicalSpace K] where
  q : ℂ
  δ : ℕ
  step : δ ≠ 0
  large : 1 < ‖q ^ δ‖
  classes : Aˣ →* Multiplicative ℤ × K
  lift : ℤ → K → Aˣ
  section_eq : ∀ n k, classes (lift n k) = (Multiplicative.ofAdd n, k)
  exact : ∀ a, classes a = 1 ↔ ∃ b, principal F A b = a
  modulus : ∀ a, D.modulus a = (q ^ δ) ^ (-(classes a).1.toAdd)
  bounded : ∀ f ∈ D.S, ∃ L : ℕ, ∀ a : Aˣ, f a ≠ 0 → ‖D.modulus a‖ ≤ ‖q ^ δ‖ ^ L
  smooth : ∀ f ∈ D.S, ∀ n, Continuous (fun k => theta F f (lift n k))

namespace DegreeModel
variable {D : AdelicData F A} (M : DegreeModel D K)

theorem Q_ne : M.q ^ M.δ ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one M.large)

theorem Q_ne_one : M.q ^ M.δ ≠ 1 := fun h => by
  have := M.large
  rw [h, norm_one] at this
  exact lt_irrefl _ this

theorem descend (f : A → ℂ) {a b : Aˣ} (h : M.classes a = M.classes b) :
    theta F f a = theta F f b := by
  obtain ⟨x, hx⟩ := (M.exact (b⁻¹ * a)).mp (by rw [map_mul, map_inv, h, inv_mul_cancel])
  rw [← theta_principal f b x, hx, mul_inv_cancel_left]

theorem reflect {f : A → ℂ} (hf : f ∈ D.S) (n : ℤ) (k : K) :
    theta F f (M.lift n k) + f 0 =
      (M.q ^ M.δ) ^ n * (theta F (D.fourier f) (M.lift (-n) k⁻¹) + D.fourier f 0) := by
  have he : M.classes (M.lift n k)⁻¹ = M.classes (M.lift (-n) k⁻¹) := by
    rw [map_inv, M.section_eq, M.section_eq]
    rfl
  rw [theta_full D hf, D.poisson hf, ← theta_full D (D.fourier_mem hf),
    M.descend _ he, M.modulus, M.section_eq]
  simp

theorem compact_support {f : A → ℂ} (hf : f ∈ D.S) :
    ∃ L : ℕ, ∀ n : ℕ, L < n → ∀ k, theta F f (M.lift (-n) k) = 0 := by
  obtain ⟨L, hL⟩ := M.bounded f hf
  refine ⟨L, fun n hn k => ?_⟩
  unfold theta
  rw [← tsum_zero (β := Fˣ) (α := ℂ)]
  apply tsum_congr
  intro x
  let a := M.lift (-n) k * principal F A x
  change f (a : A) = 0
  by_contra h
  have ha := hL a h
  have he : M.classes (principal F A x) = 1 := (M.exact _).mpr ⟨x, rfl⟩
  rw [M.modulus, show M.classes a = (Multiplicative.ofAdd (-(n : ℤ)), k) by
    unfold a; rw [map_mul, he, mul_one, M.section_eq]] at ha
  change ‖(M.q ^ M.δ) ^ (- -(n : ℤ))‖ ≤ ‖M.q ^ M.δ‖ ^ L at ha
  rw [neg_neg, zpow_natCast, norm_pow] at ha
  exact (pow_lt_pow_right₀ M.large hn).not_ge ha

end DegreeModel

end LanglandsAutomorphic.TateAndAdjoint

