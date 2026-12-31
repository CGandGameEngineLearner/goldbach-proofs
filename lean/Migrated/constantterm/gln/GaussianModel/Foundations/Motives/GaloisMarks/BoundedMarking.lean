-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.GaloisMarks.MarkingAverages
import GaussianModel.Foundations.Motives.GaloisMarks.GridRounding
import GaussianModel.Foundations.Motives.Reductions.Curve
import GaussianModel.Foundations.Statement.ExistenceOfCurves
import GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology Marks
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos Acts)
variable {L : Lin} [World L] {M N ι t ξ : ℝ}

theorem _root_.GaussianFoundations.Flag.MomentLE.mono {y : L.SubspaceFlag} (h : y.MomentLE M) (l : M ≤ N) : y.MomentLE N := le_trans h (by gcongr)

theorem _root_.GaussianFoundations.Flag.MomentLE.norm_le {y : L.SubspaceFlag} (h : y.MomentLE M) (l : 1 ≤ M) : ‖y‖ ≤ M := by
  have n : 0 ≤ᵐ[y.law] fun x => x ^ 4 := .of_forall fun x => by dsimp; positivity
  have i := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) n).1 (ne_top_of_le_ne_top (by simp) h)
  rw [MomentLE, ← ofReal_integral_eq_lintegral_ofReal i n, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h
  refine sqrt_le_iff.2 ⟨by linarith, (integral_mono (g := fun x => (1 + x ^ 4) / 2) y.integrable_sq (by fun_prop) fun x => ?_).trans ?_⟩
  · linarith [sq_nonneg (x ^ 2 - 1)]
  · rw [integral_div, integral_add (by fun_prop) i]; simp; nlinarith

namespace Marking
variable (m : Marking L)

variable {m} in
theorem Bounded.mono (h : m.Bounded M) (l : M ≤ N) : m.Bounded N := ⟨h.genus.trans l, h.moment.mono l, fun p k => h.good p (l.trans_lt k)⟩

instance : m.field.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 m.isGalois

abbrev G := GalQ ⧸ m.field.fixingSubgroup

instance : DiscreteTopology m.G := QuotientGroup.discreteTopology m.field.fixingSubgroup_isOpen
instance : Fintype m.G := @Fintype.ofFinite _ finite_of_compact_of_discrete

theorem isLocallyConstant_mk : IsLocallyConstant fun σ : GalQ => (σ : m.G) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

def γ : m.G →* Aut L := QuotientGroup.lift _ m.act m.act_eq_one

theorem isLocallyConstant_act : IsLocallyConstant m.act := m.isLocallyConstant_mk.comp m.γ

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D)

theorem isMarks : IsMarks D fun ω => m.act (F ω) := .of_frobenius F fun _ => m.isLocallyConstant_act

theorem isAvg (ι t ξ) : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => (m.act (F ω))⁻¹ • m.flag := avg_windowLoads ((m.isMarks F).map (·⁻¹ • m.flag)) ..

variable [Averages L]

@[simp] theorem mean_avg : (m.avg F ι t ξ).mean = 0 := by simp [avg, mean_average (m.isAvg F ι t ξ), m.mean_eq]

theorem norm_avg_le : ‖m.avg F ι t ξ‖ ≤ ‖m.flag‖ := by
  have := m.flag.norm_nonneg
  grw [avg, (m.isAvg F ι t ξ).norm_le, (m.isAvg F ι t ξ).integral_le (C := ‖m.flag‖) (fun _ => Flag.norm_nonneg _) (by simp), degree_windowLoads_le, one_mul]

omit [Averages L] in
theorem isMarks_upper (ι t ξ k) : IsMarks D (m.upper F ι t ξ · k) :=
  (m.isMarks F).map₂ (.of_prime id) fun g (p : Nat.Primes) => g ^ k • m.avg F ι t (ξ + k * log p)

end Marking

namespace Marks
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) (ok : ℕ → Prop) {m : Marking L}

structure Models (A : Setup D m.G) (M : ℝ) : Prop where
  le : A.BoundsData (M ^ 8)
  bounded : m.Bounded M
  big : 10000 ≤ M
  γ (σ : GalQ) : A.γ σ = m.act σ
  frob (ω) : A.F ω = F ω
  good (p) : m.Good p ∧ ok p → p ∈ A.C.good
  near : d2 A.m m.flag ≤ M⁻¹

def HasModels (ι M : ℝ) : Prop := ∀ m : Marking L, m.Bounded M → ∀ (t x y) (z : L.SubspaceFlag), 0 < x → x ≤ y → y < ι → y - x ≤ ι / 2 →
  ∃ A : Setup D m.G, Models F ok A M ∧ A.ι = ι ∧ A.t = t ∧ A.x = x ∧ A.y = y ∧ z.In (On A.S ·)

variable {F ok}

namespace Models
variable {A : Setup D m.G} (h : Models F ok A M)
include h

variable [Averages L] (f : Beyond (M ^ 8) ξ)
include f

end Models
end GaussianFoundations.Motives.Marks
