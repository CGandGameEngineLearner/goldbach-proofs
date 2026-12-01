import New.Congruences.BrumerStark.HilbertHeckeReduction

/-! # The two residue orbits at a Hilbert level

At a place dividing N every member of Γ₁(N) fixes the last row modulo w.
Off N it contains the matrix swapping the two coordinates at w alone. This
accounts for the extra representative in the good-prime operator.
-/

noncomputable section
open New NumberField Matrix
open scoped Classical

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]
local notation "GL₂" => GL (Fin 2)
local notation "lastRow" => (![0,1] : Fin 2 → 𝔸f F)

private theorem level_valuation_lt {N : Ideal (𝓞 F)} {w : FinPlace F} (hw : w.asIdeal ∣ N)
    {y : Fin 2 → 𝔸f F} (hy : y ∈ N • hilbertIntegralRows F (Fin 2)) (j : Fin 2) :
    Valued.v (y j w) < 1 := by
  refine Submodule.smul_induction_on (p := fun y ↦ Valued.v (y j w) < 1) hy ?_ ?_
  · intro a ha z hz
    have h : Valued.v (algebraMap F (LocField w) (a : F)) < 1 := by
      simpa only [v_algebraMap_eq_valuation, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
        using! (Ideal.dvd_iff_le.mp hw ha)
    change Valued.v ((algebraMap F (LocField w) a) * z j w) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_right' (mem_Ô.mp (hz j) w)).trans_lt h
  · intro y z hy hz
    exact Valued.v.map_add_lt hy hz

/-- The bottom-right entry of the actual level reduces to one at every level prime. -/
theorem hilbert_level_bottom_right (N : Ideal (𝓞 F)) (w : FinPlace F) (hw : w.asIdeal ∣ N)
    (k : hilbertFrameLevel N lastRow) : hilbertLevelReduction N w k 1 1 = 1 := by
  let x : Ô F := ⟨k.val 1 1,(mem_intGL.mp k.prop.1).1 1 1⟩
  change reduceAt w x = 1
  rw [← sub_eq_zero, ← map_one (reduceAt w), ← map_sub, reduceAt_eq_zero]
  have h := level_valuation_lt hw k.prop.2 1
  simpa [x, vecMul, dotProduct, Fin.sum_univ_two] using! h

private def exchange (w : FinPlace F) : Matrix (Fin 2) (Fin 2) (𝔸f F) :=
  let e := idem {w}
  !![1-e,e;e,1-e]

/-- The matrix which interchanges the coordinates at w and is the identity elsewhere. -/
def hilbertHeckeSwap (w : FinPlace F) : GL₂ (𝔸f F) :=
  Units.mkOfMulEqOne (exchange w) (exchange w) (by
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [exchange, Matrix.mul_apply, Fin.sum_univ_two, sub_mul, mul_sub, idem_mul_self])

theorem hilbertHeckeSwap_mem (N : Ideal (𝓞 F)) (w : FinPlace F) (hoff : ¬ w.asIdeal ∣ N) :
    hilbertHeckeSwap w ∈ hilbertFrameLevel N lastRow := by
  have hi : ∀ i j, exchange w i j ∈ Ô F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [exchange, idem_mem_Ô, Subring.sub_mem]
  refine ⟨mem_intGL.mpr ⟨hi,hi⟩, hilbert_supported_row_mem_level hoff _ ?_ ?_⟩
  · intro j
    fin_cases j <;> simp [hilbertHeckeSwap, exchange, idem_mem_Ô]
  · intro v hv j
    fin_cases j <;> simp [hilbertHeckeSwap, exchange, hv]

/-- Conjugating the horizontal diagonal by the single-place interchange gives the
vertical neighbour, while the components away from w stay the identity. -/
theorem hilbertHeckeSwap_diagonal (w : FinPlace F) :
    hilbertHeckeSwap w * hilbertHeckeDiagonal w = diagGL ![1,hilbertPrimeIdele w] * hilbertHeckeSwap w := by
  apply Units.ext
  ext1 i j
  fin_cases i <;> fin_cases j <;> ext1 v <;> by_cases hv : v = w <;>
    simp [hilbertHeckeSwap, hilbertHeckeDiagonal, exchange, hilbertPrimeIdele, Matrix.mul_apply,
      Fin.sum_univ_two, hv, locIdele_apply_of_ne]

/-- At w the integral level representative has the ordinary two-by-two interchange
as its reduction. -/
theorem hilbertHeckeSwap_reduction (N : Ideal (𝓞 F)) (w : FinPlace F) (hoff : ¬w.asIdeal ∣ N) :
    (hilbertLevelReduction N w ⟨hilbertHeckeSwap w, hilbertHeckeSwap_mem N w hoff⟩).val = !![0,1;1,0] := by
  let e : Ô F := ⟨idem {w}, idem_mem_Ô _⟩
  have he : reduceAt w e = 1 := by simp [e]
  have hd : reduceAt w (1-e) = 0 := by rw [map_sub, map_one, he, sub_self]
  ext1 i j
  fin_cases i <;> fin_cases j
  · exact hd
  · exact he
  · exact he
  · exact hd

end ERH.DKRibet
