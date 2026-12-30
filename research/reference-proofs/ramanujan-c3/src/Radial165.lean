import Compare165
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

variable {X : Type} [MeasurableSpace X] (ν : Measure X) (p : X → G)
structure Radial where
  q : ℝ
  large : 1 < q
  cell : ℕ → Set X
  meas : ∀ n, MeasurableSet (cell n)
  sep : Pairwise (fun i j => Disjoint (cell i) (cell j))
  cover : (⋃ n, cell n) = univ
  finite : ∀ n, ν (cell n) ≠ ∞
  vol : ∀ n, ν.real (cell n) = if n = 0 then 1 else (1-q⁻¹)*q^n
  b : Lattice r
  z : A.Z
  root : Real.sqrt (F.modulus μ b) = q⁻¹
  decomp : ∀ n t, t ∈ cell n → ∃ (m : N) (k : A.K), p t = A.point m (n • b) * (z^n).val * k.val

variable (R : A.Radial μ ν p)
theorem weight_nsmul (h : F.Laws) (x : SatTorus r) (a : Lattice r) (n : ℕ) :
    weight (F := F) μ x (n • a) = weight (F := F) μ x a ^ n := by
  induction n with
  | zero => simp [weight,delta_zero μ h,monomial]
  | succ n ih => rw [succ_nsmul,weight_add μ h,ih,pow_succ]

variable {A μ ν p} in
def Radial.ratio (R : A.Radial μ ν p) (x : SatTorus r) := (A.χ R.z : ℂ) * monomial x R.b

theorem radial_read (h : F.Laws) (x : SatTorus r) (n : ℕ) (t : X) (ht : t ∈ R.cell n) :
    A.sectionValue μ x (p t) = ((R.q : ℂ)⁻¹ * R.ratio x)^n := by
  obtain ⟨m,k,e⟩ := R.decomp n t ht
  rw [e,A.section_read,map_pow,Units.val_pow_eq_pow_val,weight_nsmul μ h,← mul_pow,
    weight,R.root,Complex.ofReal_inv,Radial.ratio,mul_left_comm]
#print axioms radial_read
