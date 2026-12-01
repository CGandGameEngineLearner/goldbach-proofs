import New.Congruences.BrumerStark.HilbertHeckeResidues
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.General.LinearAlgebra.HermiteForm

/-! # Reduction of the marked Hilbert level in the degree-one Hecke correspondence

Conjugating a marked integral matrix by diag(π,1) preserves the marked row
congruence. Integrality imposes one further condition on the upper-right entry,
namely vanishing at the residue field of the place.
-/

noncomputable section
open New NumberField Matrix
open scoped Classical

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]
local notation "GL₂" => GL (Fin 2)
local notation "lastRow" => (![0,1] : Fin 2 → 𝔸f F)

/-- The diagonal element whose double coset acts by T or by U. -/
def hilbertHeckeDiagonal (w : FinPlace F) : GL₂ (𝔸f F) := diagGL ![hilbertPrimeIdele w,1]

/-- The reduction at w of a matrix of the actual Hilbert level. -/
def hilbertLevelReduction (N : Ideal (𝓞 F)) (w : FinPlace F) :
    hilbertFrameLevel N lastRow →* GL₂ (ResField w) :=
  (intGL.map (reduceAt w)).comp (Subgroup.inclusion (show hilbertFrameLevel N lastRow ≤ intGL _ _ from fun _ h ↦ h.1))

private theorem primeIdele_integral (w : FinPlace F) : (hilbertPrimeIdele w).val ∈ Ô F := by
  apply mem_Ô.mpr
  intro v
  by_cases h : v = w
  · subst v
    simp [hilbertPrimeIdele, ← WithZero.exp_zero, WithZero.exp_le_exp]
  · simp [hilbertPrimeIdele, locIdele_apply_of_ne h]

private theorem level_mul_first (N : Ideal (𝓞 F)) (t : 𝔸f F) (ht : t ∈ Ô F)
    {y : Fin 2 → 𝔸f F} (hy : y ∈ N • hilbertIntegralRows F (Fin 2)) :
    (![y 0 * t, y 1] : Fin 2 → 𝔸f F) ∈ N • hilbertIntegralRows F (Fin 2) := by
  let d := Matrix.diagonal (![t, 1] : Fin 2 → 𝔸f F)
  have hm : y ᵥ* d ∈ N • hilbertIntegralRows F (Fin 2) := by
    refine Submodule.smul_induction_on
      (p := fun z : Fin 2 → 𝔸f F ↦ z ᵥ* d ∈ N • hilbertIntegralRows F (Fin 2)) hy ?_ ?_
    · intro a ha z hz
      rw [smul_vecMul]
      apply Submodule.smul_mem_smul ha
      intro j
      rw [vecMul_diagonal]
      fin_cases j
      · exact (Ô F).mul_mem (hz 0) ht
      · simpa using hz 1
    · intro x z hx hz
      rw [add_vecMul]
      exact add_mem hx hz
  have he : y ᵥ* d = ![y 0 * t, y 1] := by
    ext1 j
    fin_cases j <;> simp [d, vecMul_diagonal]
  exact he ▸ hm

private theorem integral_of_same_det {g k : GL₂ (𝔸f F)} (hk : k ∈ intGL _ (Ô F))
    (hd : g.det = k.det) (hg : ∀ i j, g i j ∈ Ô F) : g ∈ intGL _ (Ô F) := by
  apply mem_intGL_Ô.mpr
  intro v
  have hv := (mem_intGL_iff_det.mp ((mem_intGL_Ô.mp hk) v)).2
  apply mem_intGL_iff_det.mpr
  refine ⟨fun i j ↦ mem_Ô.mp (hg i j) v, ?_⟩
  have he := congrArg Units.val (congrArg (Units.map (evalAt v).toMonoidHom) hd)
  simpa only [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det] using!
    (show Valued.v ((g.map (evalAt v)).det.val) = 1 from
      (congrArg Valued.v (show (g.map (evalAt v)).det.val = (k.map (evalAt v)).det.val from he)).trans hv)

/-- The intersection of the level with its diagonal conjugate is the inverse
image of the residue subgroup fixing the second coordinate line. -/
theorem hilbert_level_conjugate_iff (N : Ideal (𝓞 F)) (w : FinPlace F)
    (k : hilbertFrameLevel N lastRow) :
    (hilbertHeckeDiagonal w)⁻¹ * k.val * hilbertHeckeDiagonal w ∈ hilbertFrameLevel N lastRow ↔
      hilbertLevelReduction N w k 0 1 = 0 := by
  let π := hilbertPrimeIdele w
  let g := (hilbertHeckeDiagonal w)⁻¹ * k.val * hilbertHeckeDiagonal w
  let entry (i j : Fin 2) : Ô F := ⟨k.val i j, (mem_intGL.mp k.prop.1).1 i j⟩
  have hmat : g.val = !![(entry 0 0).val, (entry 0 1).val * π⁻¹.val;
                       (entry 1 0).val * π.val, (entry 1 1).val] := by
    dsimp only [g, hilbertHeckeDiagonal]
    rw [← map_inv diagGL]
    ext1 i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, coe_diagGL, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply,
        of_apply, entry, π] <;> simp [mul_comm]
  change g ∈ hilbertFrameLevel N lastRow ↔ reduceAt w (entry 0 1) = 0
  have hoff : reduceAt w (entry 0 1) = 0 ↔ (entry 0 1).val * π⁻¹.val ∈ Ô F := by
    simpa only [map_zero, ZeroMemClass.coe_zero, sub_zero] using hilbert_residue_eq_iff w (entry 0 1) 0
  rw [hoff]
  constructor
  · intro h
    have hb := (mem_intGL.mp h.1).1 0 1
    simpa only [hmat, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one] using! hb
  · intro hb
    have hπ := primeIdele_integral w
    refine ⟨integral_of_same_det k.prop.1 (by simp [g, mul_comm]) ?_, ?_⟩
    · intro i j
      rw [hmat]
      fin_cases i <;> fin_cases j
      · exact (entry 0 0).prop
      · exact hb
      · exact (Ô F).mul_mem (entry 1 0).prop hπ
      · exact (entry 1 1).prop
    · have h := level_mul_first N π.val hπ k.prop.2
      convert! h using 1
      ext1 i
      fin_cases i <;> simp [hmat, entry, vecMul, dotProduct, Fin.sum_univ_two]

end ERH.DKRibet
