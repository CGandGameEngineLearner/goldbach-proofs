import Lib.Adelic.Unitary.Defs

/-! # Compact finite frames of integral changes of fixed determinant -/

noncomputable section
open NumberField Matrix New Set
open scoped Classical

namespace ERH.DKRibet

variable (F : Type) [Field F] [NumberField F]
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "M" => Matrix (Fin 2) (Fin 2) (𝔸f F)

/-- At a fixed nonzero determinant the integral matrices lie in a compact set
of the finite adelic general linear group, including control of the inverse
at primes dividing the determinant. -/
theorem hilbert_integral_frames_compact (m : ℕ) (hm : 0 < m) :
    ∃ S : Set G, IsCompact S ∧ ∀ g : G, (∀ i j, g.val i j ∈ Ô F) →
      g.val.det = m → g ∈ S := by
  let t := algebraMap F (𝔸f F) ((m : F)⁻¹)
  let graph (A : M) := (A, MulOpposite.op (t • A.adjugate))
  let K : Set M := (Ô F : Set (𝔸f F)).matrix
  have hK : IsCompact K := isCompact_Ô.matrix
  have hgraph : Continuous graph := by
    dsimp [graph]
    fun_prop
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (hK.image hgraph), ?_⟩
  intro g hg he
  change Units.embedProduct M g ∈ graph '' K
  refine ⟨g.val,hg,?_⟩
  have ht : g.det.val * t = 1 := by
    rw [GeneralLinearGroup.val_det_apply, he]
    change (m : 𝔸f F) * algebraMap F (𝔸f F) ((m : F)⁻¹) = 1
    rw [← map_natCast (algebraMap F (𝔸f F)) m, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), map_one]
  have hinv : g⁻¹.val = t • g.val.adjugate := by
    rw [coe_units_inv, inv_def, ← GeneralLinearGroup.val_det_apply, Ring.inverse_unit,
      Units.inv_eq_of_mul_eq_one_right ht]
  exact Prod.ext rfl (congrArg MulOpposite.op hinv.symm)

end ERH.DKRibet
