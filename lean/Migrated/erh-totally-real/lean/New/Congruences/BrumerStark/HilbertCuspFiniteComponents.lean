import New.Congruences.BrumerStark.HilbertStrongApproximation
import Lib.ClassField.Places.Ideles
import Lib.Adelic.Unitary.Defs

/-! # A compact set of finite representatives for Hilbert GL₂ -/

noncomputable section
open New NumberField Matrix Set Subgroup
open scoped Classical Pointwise

namespace ERH.DKRibet
variable (F : Type) [Field F] [NumberField F]
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

private def firstDiagonal {R : Type*} [CommRing R] : Rˣ →* GL (Fin 2) R where
  toFun t := diagGL ![t,1]
  map_one' := by change diagGL _ = 1; convert (map_one diagGL) using 2; funext i; fin_cases i <;> rfl
  map_mul' t u := by
    change diagGL _ = diagGL _ * diagGL _
    rw [← map_mul]
    congr 1
    funext i
    fin_cases i <;> simp

private theorem firstDiagonal_integral {t : (𝔸f F)ˣ} (ht : t ∈ idelesUnitOff (K := F) ∅) :
    firstDiagonal t ∈ intGL (Fin 2) (Ô F) := by
  rw [idelesUnitOff_empty] at ht
  change t.val ∈ Ô F ∧ t⁻¹.val ∈ Ô F at ht
  rw [mem_intGL, ← map_inv]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [firstDiagonal, Matrix.diagonal, ht.1, ht.2]

private theorem firstDiagonal_principal (u : Fˣ) :
    firstDiagonal (principalIdele u) = rat (firstDiagonal u) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [firstDiagonal, Matrix.diagonal, principalIdele]

/-- One compact set of finite frames meets every rational orbit. The compact
set depends only on the field, including fields of nontrivial class number. -/
theorem hilbert_exists_compact_finite_representatives :
    ∃ S : Set G, IsCompact S ∧ ∀ g : G, ∃ δ : GL (Fin 2) F, rat δ * g ∈ S := by
  let U := idelesUnitOff (K := F) ∅
  let H : Subgroup (𝔸f F)ˣ := principalIdele.range ⊔ U
  let := finiteIndex_idele_subgroup_of_isOpen H
    (Subgroup.isOpen_mono le_sup_right (isOpen_idelesUnitOff ∅))
    (fun u _ ↦ Subgroup.mem_sup_left ⟨u,rfl⟩)
  let Q := (𝔸f F)ˣ ⧸ H
  let K := intGL (Fin 2) (Ô F)
  let reps (q : Q) : G := firstDiagonal q.out
  refine ⟨range reps * (K : Set G), (finite_range reps).isCompact.mul (isCompact_intGL isCompact_Ô),
    fun g ↦ ?_⟩
  let t := g.det
  have ddet : t = (firstDiagonal t).det := by
    apply Units.ext
    simp [firstDiagonal, GeneralLinearGroup.val_det_apply]
  obtain ⟨ρ, -, k, hk, hg⟩ := hilbert_rational_level_decomposition g (firstDiagonal t) ddet K
    (isOpen_intGL isOpen_Ô)
  let q : Q := QuotientGroup.mk t
  have hq : q.out⁻¹ * t ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q)
  obtain ⟨_, ⟨u,rfl⟩, w, hw, hmul⟩ := Subgroup.mem_sup.mp hq
  have ht : t = principalIdele u * q.out * w := by
    calc t = q.out * (q.out⁻¹ * t) := (mul_inv_cancel_left _ _).symm
         _ = _ := by rw [← hmul]; ac_rfl
  refine ⟨(ρ * firstDiagonal u)⁻¹, ?_⟩
  have he : g = rat (ρ * firstDiagonal u) * (reps q * (firstDiagonal w * k)) := by
    calc g = rat ρ * firstDiagonal t * k := hg
         _ = _ := by rw [ht, map_mul, map_mul, map_mul, firstDiagonal_principal]; dsimp only [reps]; group
  rw [he, map_inv, inv_mul_cancel_left]
  exact Set.mul_mem_mul (mem_range_self q) (K.mul_mem (firstDiagonal_integral F hw) hk)

end ERH.DKRibet
