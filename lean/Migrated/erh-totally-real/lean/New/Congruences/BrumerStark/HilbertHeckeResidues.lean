import New.Congruences.BrumerStark.HilbertAdelicHeckeSum
import Lib.Adelic.Adeles.IdeleModulus

/-! # Residues of the affine Hilbert Hecke representatives

The rational translation s on the determinant component u has finite upper-right
entry −s/u. Its residue at w labels an affine neighbour. Every residue occurs
once, and changing its lift is right translation by an element of the marked level.
-/

noncomputable section
open New New.CMType New.BrumerStark NumberField Matrix FractionalIdeal
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]
local notation "GL₂" => GL (Fin 2)
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "upper" => GeneralLinearGroup.upperRightHom

private theorem offset_integral (u t : (𝔸f F)ˣ) (s : F) :
    hilbertChartOffset u s * t⁻¹.val ∈ Ô F ↔ s ∈ colonSubgroup (ideleDivisor F u⁻¹).val (ideleDivisor F t).val := by
  have h := hilbert_idele_coordinate_integral (u⁻¹ * t⁻¹) s
  rw [mem_colonSubgroup, ← mem_inv_mul_iff (ideleDivisor F u⁻¹).ne_zero]
  simpa [hilbertChartOffset, mul_assoc, Units.val_inv_eq_inv_val, mul_comm, mul_left_comm] using h

/-- Two integral entries agree modulo w exactly when their difference is divisible
by the uniformizer idele in the integral adeles. -/
theorem hilbert_residue_eq_iff (w : FinPlace F) (x y : Ô F) :
    reduceAt w x = reduceAt w y ↔ (x.val - y.val) * (hilbertPrimeIdele w)⁻¹.val ∈ Ô F := by
  rw [← sub_eq_zero, ← map_sub, reduceAt_eq_zero, mem_Ô]
  have he : (hilbertPrimeIdele w)⁻¹ = locIdele w (uniformizer w)⁻¹ := (map_inv _ _).symm
  rw [he]
  change Valued.v ((x.val - y.val) w) < 1 ↔ _
  constructor
  · intro h v
    by_cases hv : v = w
    · subst v
      simpa only [finAdele_mul_apply, locIdele_apply_self, Units.val_inv_eq_inv_val, mul_comm]
        using (v_uniformizer_inv_mul_le_one_iff.mpr h)
    · simpa only [finAdele_mul_apply, locIdele_apply_of_ne hv, inv_one, mul_one]
        using (mem_Ô.mp ((Ô F).sub_mem x.prop y.prop) v)
  · intro h
    apply v_uniformizer_inv_mul_le_one_iff.mp
    simpa only [finAdele_mul_apply, locIdele_apply_self, Units.val_inv_eq_inv_val, mul_comm] using h w

/-- Reducing the actual upper-right entries gives a bijection from the rational chart
representatives onto the residue field of the completion. -/
theorem hilbertChartReps_residues (u : (𝔸f F)ˣ) (w : FinPlace F) {S : Finset F}
    (hS : HilbertChartReps u w S) (hc : S.card = w.q) :
    ∃ e : S ≃ ResField w, ∀ s : S, ∃ t : Ô F, t.val = hilbertChartOffset u s.val ∧ reduceAt w t = e s := by
  let t (s : S) : Ô F := ⟨hilbertChartOffset u s, by
    simpa only [map_one, Units.val_one, inv_one, mul_one] using
      (offset_integral u 1 s.val).mpr (by simpa only [map_one, Units.val_one] using hS.1 s.val s.prop)⟩
  let f (s : S) := reduceAt w (t s)
  have hinj : Function.Injective f := by
    intro s s' h
    have he := (hilbert_residue_eq_iff w (t s) (t s')).mp h
    have hd : hilbertChartOffset u (s.val - s'.val) = (t s).val - (t s').val := by
      simp only [hilbertChartOffset, map_sub, t, neg_mul, neg_sub, sub_mul]
      abel
    rw [← hd] at he
    have hdiff := (offset_integral u (hilbertPrimeIdele w) _).mp he
    rw [hilbertPrimeIdele_divisor] at hdiff
    obtain ⟨r, _, unique⟩ := hS.2 s.val (hS.1 s.val s.prop)
    exact Subtype.ext ((unique _ ⟨s.prop, by simp⟩).trans
      (unique _ ⟨s'.prop, by simpa only [mul_one] using hdiff⟩).symm)
  let _ := Fintype.ofFinite (ResField w)
  have hcard : Fintype.card S = Fintype.card (ResField w) := by
    rw [Fintype.card_coe, hc, ← Nat.card_eq_fintype_card, card_ResField]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hcard⟩),
    fun s ↦ ⟨t s, rfl, rfl⟩⟩

/-- Integral unipotent translations fix the marked row at any level. -/
theorem hilbert_upper_mem_level (N : Ideal (𝓞 F)) (z : 𝔸f F) (hz : z ∈ Ô F) :
    upper z ∈ hilbertFrameLevel N ![0,1] := by
  constructor
  · apply mem_intGL.mpr
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [hz]
  · have he : (![0,1] : Fin 2 → 𝔸f F) ᵥ* (upper z).val = ![0,1] := by
      ext1 i
      fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
    rw [he, sub_self]
    exact zero_mem _

/-- Two integral upper-right lifts of the same residue give the same right coset at
the actual marked level, including primes dividing that level. -/
theorem hilbertHeckeTranslate_change_lift (N : Ideal (𝓞 F)) (w : FinPlace F) (x y : Ô F)
    (hxy : reduceAt w x = reduceAt w y) :
    ∃ k ∈ hilbertFrameLevel N ![0,1], hilbertHeckeTranslate w x.val = hilbertHeckeTranslate w y.val * k := by
  let π := hilbertPrimeIdele w
  let z := (x.val - y.val) * π⁻¹.val
  refine ⟨upper z, hilbert_upper_mem_level N z ((hilbert_residue_eq_iff w x y).mp hxy), ?_⟩
  apply Units.ext
  ext1 i j
  fin_cases i <;> fin_cases j <;>
    simp [hilbertHeckeTranslate, Matrix.mul_apply, Fin.sum_univ_two, z, π,
      mul_comm, mul_assoc, sub_mul]

/-- A lift at w, with zero upper-right entry at every other place. -/
def hilbertResidueLift (w : FinPlace F) (r : ResField w) : Ô F :=
  let z := (IsLocalRing.residue_surjective (R := LocInt w) r).choose
  ⟨singleAdele w z.val, mem_Ô.mpr fun v ↦ by
    by_cases hv : v = w
    · subst v
      simpa only [singleAdele_same] using (mem_LocInt.mp z.prop)
    · simp [singleAdele_of_ne hv]⟩

theorem hilbertResidueLift_spec (w : FinPlace F) (r : ResField w) :
    reduceAt w (hilbertResidueLift w r) = r := by
  let z := (IsLocalRing.residue_surjective (R := LocInt w) r).choose
  have he : (⟨(hilbertResidueLift w r).val w, mem_Ô.mp (hilbertResidueLift w r).prop w⟩ : LocInt w) = z :=
    Subtype.ext (singleAdele_same w _)
  exact (congrArg (IsLocalRing.residue (LocInt w)) he).trans
    (IsLocalRing.residue_surjective (R := LocInt w) r).choose_spec

/-- Every right-invariant vector has the same affine sum with the fixed single-place
representatives, independently of the determinant component or the rational lifts. -/
theorem hilbert_sum_local_residues (N : Ideal (𝓞 F)) (u : (𝔸f F)ˣ) (w : FinPlace F)
    [Fintype (ResField w)] {S : Finset F} (hS : HilbertChartReps u w S) (hc : S.card = w.q)
    (f : GL₂ (𝔸f F) → ℂ) (hf : ∀ g k, k ∈ hilbertFrameLevel N ![0,1] → f (g*k) = f g) :
    ∑ s ∈ S, f (hilbertChartTranslate u w s) =
      ∑ r : ResField w, f (diagGL ![u,1] * hilbertHeckeTranslate w (hilbertResidueLift w r).val) := by
  obtain ⟨e, he⟩ := hilbertChartReps_residues u w hS hc
  rw [← Finset.sum_coe_sort]
  apply Fintype.sum_equiv e
  intro s
  obtain ⟨t, ht, hr⟩ := he s
  obtain ⟨k,hk,h⟩ := hilbertHeckeTranslate_change_lift N w t (hilbertResidueLift w (e s))
    (hr.trans (hilbertResidueLift_spec w (e s)).symm)
  rw [hilbertChartTranslate, ← ht, h, ← mul_assoc, hf _ _ hk]

end ERH.DKRibet
