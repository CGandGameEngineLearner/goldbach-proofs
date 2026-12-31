
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Laurent

/-! Degree is positive on a uniformizer. The degree lattice has step δ,
so Q = q^δ and w = χ(π)u^δ. The origin terms A,B include the integral
of the compact character. No convergence is assumed for the dual series. -/
noncomputable section
open Filter Topology
namespace LanglandsAutomorphic.TateAndAdjoint

structure ShellPair where
  Q : ℂ
  A : ℂ
  B : ℂ
  c : ℤ → ℂ
  d : ℤ → ℂ
  N : ℕ
  cutoff : ∀ n : ℕ, N < n → c (-n) = 0 ∧ d (-n) = 0
  reflection : ∀ n : ℤ, c n + A = Q ^ n * (d (-n) + B)
  nonzero : Q ≠ 0

namespace ShellPair
variable (P : ShellPair)

def dual : ShellPair where
  Q := P.Q
  A := P.B
  B := P.A
  c := P.d
  d := P.c
  N := P.N
  cutoff n h := (P.cutoff n h).symm
  nonzero := P.nonzero
  reflection n := by
    rw [P.reflection, neg_neg, zpow_neg, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero n P.nonzero),
      one_mul]

theorem center : P.c 0 + P.A = P.d 0 + P.B := by
  simpa using P.reflection 0

def part (c : ℤ → ℂ) (t : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (P.N + 1), t ^ n * c (-(n : ℤ))

def regular (w : ℂ) : ℂ :=
  P.part P.c w⁻¹ + P.part P.d (P.Q * w) - P.c 0

def Z (w : ℂ) : ℂ :=
  P.regular w + P.B / (1 - P.Q * w) - P.A / (1 - w)

def integral (w : ℂ) := ∑' n : ℤ, w ^ n * P.c n

theorem negative (w : ℂ) :
    HasSum (fun n : ℕ => w ^ (-(n : ℤ)) * P.c (-n)) (P.part P.c w⁻¹) := by
  simp only [zpow_neg, zpow_natCast, ← inv_pow]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [(P.cutoff n (by simpa [Finset.mem_range] using hn)).1, mul_zero]

theorem positive {w : ℂ} (hw : ‖w‖ < 1) (hq : ‖P.Q * w‖ < 1) :
    HasSum (fun n : ℕ => w ^ (n : ℤ) * P.c n)
      (P.part P.d (P.Q * w) + P.B / (1 - P.Q * w) - P.A / (1 - w)) := by
  have hp : HasSum (fun n : ℕ => (P.Q * w) ^ n * P.d (-n)) (P.part P.d (P.Q * w)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [(P.cutoff n (by simpa [Finset.mem_range] using hn)).2, mul_zero]
  simp only [div_eq_mul_inv]
  refine ((hp.add ((hasSum_geometric_of_norm_lt_one hq).mul_left P.B)).sub
    ((hasSum_geometric_of_norm_lt_one hw).mul_left P.A)).congr_fun ?_
  intro n
  rw [eq_sub_of_add_eq (P.reflection n), zpow_natCast, zpow_natCast, mul_pow]
  ring

theorem convergence {w : ℂ} (hw : ‖w‖ < 1) (hq : ‖P.Q * w‖ < 1) :
    HasSum (fun n : ℤ => w ^ n * P.c n) (P.Z w) := by
  have h := HasSum.of_nat_of_neg (f := fun n : ℤ => w ^ n * P.c n)
    (P.positive hw hq) (P.negative w)
  convert h using 1
  unfold Z regular
  rw [zpow_zero]
  ring

theorem continuation {w : ℂ} (hw : ‖w‖ < 1) (hq : ‖P.Q * w‖ < 1) :
    P.integral w = P.Z w := (P.convergence hw hq).tsum_eq

theorem functional_equation {w : ℂ} (hw : w ≠ 0) (h₁ : 1 - w ≠ 0)
    (h₂ : 1 - P.Q * w ≠ 0) :
    P.dual.Z (P.Q * w)⁻¹ = P.Z w := by
  have hQ := P.nonzero
  have e : P.Q * (P.Q * w)⁻¹ = w⁻¹ := by field_simp
  have flip (x : ℂ) (hx : x ≠ 0) (h : 1 - x ≠ 0) (a : ℂ) :
      a / (1 - x⁻¹) = a - a / (1 - x) := by
    rw [show 1 - x⁻¹ = -(1 - x) / x by field_simp; ring]
    field_simp
    ring
  change P.part P.d ((P.Q * w)⁻¹)⁻¹ + P.part P.c (P.Q * (P.Q * w)⁻¹) - P.d 0 +
    P.A / (1 - P.Q * (P.Q * w)⁻¹) - P.B / (1 - (P.Q * w)⁻¹) = _
  rw [inv_inv, e, flip w hw h₁, flip _ (mul_ne_zero hQ hw) h₂,
    show P.d 0 = P.c 0 + P.A - P.B from eq_sub_of_add_eq P.center.symm]
  unfold Z regular
  ring

theorem global_FE {u q z : ℂ} {δ : ℕ} (hq : P.Q = q ^ δ)
    (hu : z * u ^ δ ≠ 0) (h₁ : 1 - z * u ^ δ ≠ 0) (h₂ : 1 - P.Q * (z * u ^ δ) ≠ 0) :
    P.dual.Z (z⁻¹ * (q⁻¹ * u⁻¹) ^ δ) = P.Z (z * u ^ δ) := by
  rw [← P.functional_equation hu h₁ h₂, hq, mul_pow, inv_pow, inv_pow, mul_inv, mul_inv]
  congr 1
  ring

theorem meromorphic {f : ℂ → ℂ} {u : ℂ} (hf : MeromorphicAt f u) :
    MeromorphicAt (fun x => P.Z (f x)) u := by
  have m (c : ℤ → ℂ) (g : ℂ → ℂ) (hg : MeromorphicAt g u) :
      MeromorphicAt (fun x => P.part c (g x)) u :=
    MeromorphicAt.fun_sum (G := fun (n : ℕ) (x : ℂ) => g x ^ n * c (-(n : ℤ)))
      (fun n _ => (hg.pow n).mul (MeromorphicAt.const (c (-n)) u))
  have h := (MeromorphicAt.const P.Q u).mul hf
  exact ((((m P.c _ hf.inv).add (m P.d _ h)).sub (MeromorphicAt.const (P.c 0) u)).add
    ((MeromorphicAt.const P.B u).div ((MeromorphicAt.const 1 u).sub h))).sub
    ((MeromorphicAt.const P.A u).div ((MeromorphicAt.const 1 u).sub hf))

theorem analytic_regular {w : ℂ} (hw : w ≠ 0) : AnalyticAt ℂ P.regular w := by
  unfold regular part
  fun_prop (disch := assumption)

theorem analytic {w : ℂ} (hw : w ≠ 0) (h₁ : 1 - w ≠ 0) (h₂ : 1 - P.Q * w ≠ 0) :
    AnalyticAt ℂ P.Z w := by
  have := P.analytic_regular hw
  unfold Z
  fun_prop (disch := assumption)

open LaurentPolynomial

/-- Polynomial certificate valid on the entire punctured plane. -/
def numeratorPart (z : ℂ) (δ : ℕ) : LaurentPolynomial ℂ :=
  (∑ n ∈ Finset.range (P.N + 1), (C z⁻¹ * T (-(δ : ℤ))) ^ n * C (P.c (-n))) +
  (∑ n ∈ Finset.range (P.N + 1), (C P.Q * (C z * T δ)) ^ n * C (P.d (-n))) -
  C (P.c 0)

theorem eval_part (z : ℂ) (δ : ℕ) (u : ℂˣ) :
    eval₂ (RingHom.id ℂ) u (P.numeratorPart z δ) = P.regular (z * (u : ℂ) ^ δ) := by
  simp only [numeratorPart, regular, part, map_add, map_sub, map_sum, map_pow, map_mul,
    eval₂_C, eval₂_T_neg_n, eval₂_T_n, RingHom.id_apply, mul_inv, inv_pow, Units.val_inv_eq_inv_val]

theorem laurent (hA : P.A = 0) (hB : P.B = 0) (z : ℂ) (δ : ℕ) :
    ∃ p : LaurentPolynomial ℂ, ∀ u : ℂˣ,
      P.Z (z * (u : ℂ) ^ δ) = eval₂ (RingHom.id ℂ) u p := by
  refine ⟨P.numeratorPart z δ, fun u => ?_⟩
  simp [Z, hA, hB, P.eval_part]

theorem rational (z : ℂ) (δ : ℕ) :
    ∃ p : LaurentPolynomial ℂ, ∀ u : ℂˣ, ∀ w : ℂ, w = z * (u : ℂ) ^ δ →
      1 - w ≠ 0 → 1 - P.Q * w ≠ 0 →
      P.Z w = eval₂ (RingHom.id ℂ) u p / ((1 - w) * (1 - P.Q * w)) := by
  let W : LaurentPolynomial ℂ := C z * T δ
  refine ⟨P.numeratorPart z δ * ((1 - W) * (1 - C P.Q * W)) +
    C P.B * (1 - W) - C P.A * (1 - C P.Q * W), ?_⟩
  intro u w ew h₁ h₂
  simp only [W, map_add, map_sub, map_mul, map_one, P.eval_part, eval₂_C, eval₂_T_n,
    RingHom.id_apply, ← ew]
  unfold Z
  field_simp

end ShellPair

end LanglandsAutomorphic.TateAndAdjoint

