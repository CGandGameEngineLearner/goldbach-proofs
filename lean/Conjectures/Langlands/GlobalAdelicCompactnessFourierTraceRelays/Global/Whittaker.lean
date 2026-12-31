import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Ring

namespace LanglandsBCKit.GlobalInterfaces

/-! Fourier data for unfolding. The additive character is continuous.
The expansion is a convergent sum, with no finite support hypothesis
at the infinite places. The second form carries the dual convention. -/

noncomputable section
namespace LanglandsBCGlobal.Rankin

open MeasureTheory

variable {F Q G : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q] [Group G]

structure FrameLaws {F Q G : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q] [Group G]
    (rational : Subgroup G) (n : Q → G) (t : Fˣ → G) (psi : AddChar Q ℂ) : Prop where
  nZero : n 0 ∈ rational
  nAdd : ∀ x y, ∃ γ ∈ rational, n x * n y = γ * n (x + y)
  torus : ∀ a, t a ∈ rational
  continuous : Continuous psi
  nontrivial : psi ≠ 0

def Frame (F Q G : Type*) [Field F] [AddCommGroup Q] [TopologicalSpace Q] [Group G] :=
  {d : Subgroup G × (Q → G) × (Fˣ → G) × AddChar Q ℂ //
    FrameLaws d.1 d.2.1 d.2.2.1 d.2.2.2}

namespace Frame

variable (D : Frame F Q G)

abbrev rational : Subgroup G := D.1.1
abbrev n : Q → G := D.1.2.1
abbrev t : Fˣ → G := D.1.2.2.1
abbrev psi : AddChar Q ℂ := D.1.2.2.2

theorem nZero : D.n 0 ∈ D.rational := D.2.nZero
theorem nAdd (x y : Q) : ∃ γ ∈ D.rational, D.n x * D.n y = γ * D.n (x + y) := D.2.nAdd x y
theorem torus (a : Fˣ) : D.t a ∈ D.rational := D.2.torus a
theorem continuous : Continuous D.psi := D.2.continuous
theorem nontrivial : D.psi ≠ 0 := D.2.nontrivial

end Frame

def Invariant (H : Subgroup G) (f : G → ℂ) : Prop := ∀ h ∈ H, ∀ g, f (h * g) = f g

def product (a b f : G → ℂ) (g : G) : ℂ := a g * b g * f g

structure Balance (D : Frame F Q G) (B : Subgroup G) (a b f : G → ℂ) : Prop where
  first : Invariant D.rational a
  second : Invariant D.rational b
  sectionInv : Invariant B f
  unipotent : ∀ x g, f (D.n x * g) = f g
  central : ∀ z : Subgroup.center G, ∀ g h,
    a (z.val * g) * b (z.val * h) * f (z.val * h) = a g * b h * f h

namespace Frame

variable (D : Frame F Q G) [MeasurableSpace Q] (μ : Measure Q)

def coefficient (a : G → ℂ) (g : G) : ℂ := ∫ x, a (D.n x * g) * D.psi (-x) ∂μ

def opposite (b : G → ℂ) (g : G) : ℂ := ∫ x, b (D.n x * g) * D.psi x ∂μ

def Expansion (a : G → ℂ) : Prop :=
  ∀ g, HasSum (fun t => D.coefficient μ a (D.t t * g)) (a g)

def projected (a b f : G → ℂ) (g : G) : ℂ := D.coefficient μ a g * b g * f g

variable {D a b f} {B : Subgroup G}

theorem central (h : Balance D B a b f) (z : Subgroup.center G) (g : G) :
    D.projected μ a b f (z.val * g) = D.projected μ a b f g := by
  unfold projected coefficient
  simp only [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc (D.n x), Subgroup.mem_center_iff.mp z.property, mul_assoc z.val]
  calc
    _ = a (z.val * (D.n x * g)) * b (z.val * g) * f (z.val * g) * D.psi (-x) := by ring
    _ = _ := by rw [h.central]; ring

theorem translated (h : Balance D B a b f) (incl : B ≤ D.rational)
    {u : G} (hu : u ∈ B) (hc : ∀ x, D.n x * u = u * D.n x) (g : G) :
    D.projected μ a b f (u * g) = D.projected μ a b f g := by
  have e : D.coefficient μ a (u * g) = D.coefficient μ a g := by
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_assoc, hc, mul_assoc, h.first u (incl hu)]
  rw [projected, projected, e, h.second u (incl hu), h.sectionInv u hu]

variable [MeasurableAdd Q] [μ.IsAddLeftInvariant]

theorem equivariant (ha : Invariant D.rational a) (g : G) (y : Q) :
    D.coefficient μ a (D.n y * g) = D.psi y * D.coefficient μ a g := by
  unfold coefficient
  rw [← integral_add_left_eq_self (μ := μ) (fun x => a (D.n x * g) * D.psi (-x)) y,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨γ, hγ, e⟩ := D.nAdd x y
  rw [← mul_assoc, e, mul_assoc, ha _ hγ, add_comm x y, mul_left_comm, ← AddChar.map_add_eq_mul]
  simp

theorem fiber (h : Balance D B a b f) (g : G) :
    (∫ x, D.projected μ a b f (D.n x * g) ∂μ) =
      D.coefficient μ a g * D.opposite μ b g * f g := by
  unfold projected opposite
  simp_rw [equivariant μ h.first, h.unipotent]
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  ring

end Frame
end LanglandsBCGlobal.Rankin
end

end LanglandsBCKit.GlobalInterfaces
