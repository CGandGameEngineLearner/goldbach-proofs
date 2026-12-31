
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Coefficient
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Ramified
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierExample


/-!
# Local Godement–Jacquet and Casselman–Shalika

Both specializations use the same normalized valuation ring, the same
uniformizer, and the positive square root of the residue cardinality.
-/
noncomputable section
namespace LanglandsAutomorphic.GodementJacquetCS
open Finset MatrixFourier Whittaker

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  (U : Uniformizer F)

def rootQ (q : ℕ) := (Real.sqrt q : ℂ)

theorem rootQ_sq (q : ℕ) : rootQ q ^ 2 = q := by
  rw [rootQ, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

theorem rootQ_ne {q : ℕ} (h : 1 < q) : rootQ q ≠ 0 := by
  intro he
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans h).ne'
  exact hq (by rw [← rootQ_sq, he, zero_pow (by decide : 2 ≠ 0)])

theorem casselman_shalika (hn : n ≠ 0) {ψ : F → ℂ}
    (ha : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ht : ∀ x, ‖x‖ ≤ 1 → ψ x = 1)
    (hd : ∃ b : F, ‖b‖ ≤ 1 ∧ ψ (b * U.π⁻¹) ≠ 1)
    (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃! W : GroupOf n F → ℂ, Spherical (MatrixFourier.integers F) ψ W ∧
      Eigen (MatrixFourier.integers F) (norm_pos_iff.mp U.norm_pos) (rootQ U.q) z W ∧
      W 1 = CS.gk U.q z ∧ ∀ u, unipotent u → ∀ (m : Fin n → ℤ) k,
        k ∈ compact (MatrixFourier.integers F) n →
        W (u * torus (norm_pos_iff.mp U.norm_pos) m * k) =
          ψ (simpleSum u) * (CS.halfModulus (rootQ U.q) m * CS.gk U.q z * CS.χ z m) :=
  casselman_shalika_full hn (norm_pos_iff.mp U.norm_pos) U.digits U.valued ha ht hd
    (rootQ_sq U.q) (rootQ_ne U.q_gt) hz

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]

/-- The matrix coefficient is evaluated on the actual double cosets.
Both displayed series sum absolutely, including the special value u = 0. -/
theorem godement_jacquet {ψ : F → ℂ}
    (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ∀ a, ‖ψ a‖ = 1)
    (ht : ∀ x, ‖x‖ ≤ 1 → ψ x = 1)
    (hd : ∃ b : F, ‖b‖ ≤ 1 ∧ ψ (b * U.π⁻¹) ≠ 1)
    (z : Fin n → ℂ) (u : ℂ) (hu : ∀ i, ‖z i * u‖ < 1) :
    let D := U.data n ψ ha hn ht hd
    let b := rootQ U.q
    U.dvr.coefficient b z 1 = 1 ∧
    HasSum (fun d => (∑ l ∈ GJ.partitions n d,
      (U.multiplicity l : ℂ) * U.dvr.coefficient b z (U.power l)) *
        ((b ^ (n-1))⁻¹ * u) ^ d) (GJ.zeta D b z u D.standard) ∧
    HasSum (GJ.term D b z u D.standard) (∏ i, (1 - z i * u)⁻¹) := by
  let D := U.data n ψ ha hn ht hd
  have hb := rootQ_ne U.q_gt
  refine ⟨U.dvr.coefficient_one _ _, ?_, GJ.standard_series D hb hu⟩
  rw [GJ.zeta, (GJ.standard_series D hb hu).tsum_eq]
  refine (U.cartan_principal hb z hu).congr_fun fun d => ?_
  exact congrArg (· * (((rootQ U.q) ^ (n - 1))⁻¹ * u) ^ d) (sum_congr rfl fun l hl => congrArg ((U.multiplicity l : ℂ) * ·) (U.dvr.coefficient_eq (rootQ U.q) z (U.power_shell ((GJ.in_degree l d).mp (mem_filter.mp hl).1))))

/-- On the common convergence domain these are the two honest integrals.
For all other parameters use GJ.quotient_equation or GJ.functional_equation. -/
theorem godement_jacquet_equation (D : Data F n) {f : Mat F n → ℂ}
    (hf : f ∈ D.schwartz) {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) {u : ℂ} (hu : u ≠ 0)
    (h : ∀ i, ‖z i * u‖ < 1) (h' : ∀ i, ‖z⁻¹ i * GJ.dualPoint D.q u‖ < 1) :
    GJ.zeta D (rootQ D.q) z⁻¹ (GJ.dualPoint D.q u) (D.fourier f) /
        GJ.principal z⁻¹ (GJ.dualPoint D.q u) =
      GJ.zeta D (rootQ D.q) z u f / GJ.principal z u :=
  GJ.integral_equation D (rootQ_ne D.q_gt) hz hu hf h h'

end LanglandsAutomorphic.GodementJacquetCS
