import New.Congruences.BrumerStark.HilbertAdelicLattice
import Lib.CM.ReflexIdeals
import Lib.General.Groups.CongruenceSubgroups

/-!
# Finite adelic frames for Hilbert ideal-class charts

A diagonal finite idele realizes the rational row lattice A × 𝓞 for any nonzero
fractional ideal A, with the last standard row as an exact rational mark.
-/

noncomputable section

open New New.CMType NumberField Matrix FractionalIdeal IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F

private theorem integral_idele_iff (u : (𝔸f F)ˣ) : u.val ∈ Ô F ↔ (ideleDivisor F u).val ≤ 1 := by
  let A := (ideleDivisor F u).val
  have ha : A ≠ 0 := (ideleDivisor F u).ne_zero
  have hc (v : FinPlace F) := (exists_idele_divisor_hom (K := F)).choose_spec.1 u v
  rw [mem_Ô]
  constructor
  · intro h
    have h0 (v : FinPlace F) : 0 ≤ count F v A := (hc v).mp (h v)
    have he : A = (↑(∏ᶠ v : FinPlace F, v.asIdeal ^ (count F v A).toNat) : FI) := by
      calc
        A = ∏ᶠ v : FinPlace F, (v.asIdeal : FI) ^ ((count F v A).toNat : ℤ) := by
          simp only [Int.toNat_of_nonneg (h0 _), finprod_heightOneSpectrum_factorization' F ha]
        _ = _ := by simp [↓zpow_natCast, ← coeIdeal_pow, ← coeIdeal_finprod]
    change A ≤ 1
    rw [he]
    exact coeIdeal_le_one
  · intro h v
    apply (hc v).mpr
    change 0 ≤ count F v A
    simpa only [count_one] using count_mono F v ha h

private theorem inverse_idele_mem (t : (𝔸f F)ˣ) (A : FIˣ) (ht : ideleDivisor F t = A) (a : F) :
    algebraMap F (𝔸f F) a * t⁻¹.val ∈ Ô F ↔ a ∈ A.val := by
  by_cases ha : a = 0
  · simp [ha, show (0 : F) ∈ A.val from Submodule.zero_mem _]
  let x := Units.mk0 a ha
  change (principalIdele x * t⁻¹).val ∈ Ô F ↔ _
  rw [integral_idele_iff, map_mul, map_inv, ht, ideleDivisor_principal, Units.val_mul,
    Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, ← spanSingleton_le_iff_mem]
  change spanSingleton (𝓞 F)⁰ a * A.val⁻¹ ≤ 1 ↔ spanSingleton (𝓞 F)⁰ a ≤ A.val
  constructor
  · intro h
    simpa only [mul_assoc, inv_mul_cancel₀ A.ne_zero, mul_one, one_mul] using mul_le_mul_left h A.val
  · intro h
    simpa only [mul_inv_cancel₀ A.ne_zero] using mul_le_mul_left h A.val⁻¹

/-- A diagonal finite idele frame cuts out exactly its associated ideal-class lattice. -/
theorem hilbert_diagonal_chart (u : (𝔸f F)ˣ) :
    let A := ideleDivisor F u⁻¹
    let g := diagGL (![u,1] : Fin 2 → (𝔸f F)ˣ)
    (∀ x : Fin 2 → F, x ∈ hilbertFrameLattice g ↔ x 0 ∈ A.val ∧ x 1 ∈ (1 : FI)) ∧
      hilbertFrameCoordinates g ![0,1] = ![0,1] := by
  let A := ideleDivisor F u⁻¹
  have hu (a : F) : algebraMap F (𝔸f F) a * u.val ∈ Ô F ↔ a ∈ A.val := by
    simpa only [inv_inv] using inverse_idele_mem u⁻¹ A rfl a
  let g := diagGL (![u,1] : Fin 2 → (𝔸f F)ˣ)
  have h (x : Fin 2 → F) (j : Fin 2) : hilbertFrameCoordinates g x j =
      algebraMap F (𝔸f F) (x j) * (![u,1] j : (𝔸f F)ˣ).val := by
    simp [g, hilbertFrameCoordinates, diagGL, vecMul_diagonal]
  change (∀ x : Fin 2 → F, x ∈ hilbertFrameLattice g ↔ x 0 ∈ A.val ∧ x 1 ∈ (1 : FI)) ∧
    hilbertFrameCoordinates g ![0,1] = ![0,1]
  refine ⟨fun x ↦ ?_, ?_⟩
  · change (∀ j, hilbertFrameCoordinates g x j ∈ Ô F) ↔ _
    simp only [h, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Units.val_one, mul_one, hu, algebraMap_mem_Ô, and_congr_right_iff]
    intro _
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨fun hx ↦ ⟨⟨_, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.prop⟩
  · ext j
    fin_cases j <;> simp [h]

/-- Every nonzero fractional ideal is represented by a marked diagonal frame. -/
theorem exists_hilbert_chart_frame (A : FIˣ) :
    ∃ g : GL (Fin 2) (𝔸f F),
      (∀ x : Fin 2 → F, x ∈ hilbertFrameLattice g ↔ x 0 ∈ A.val ∧ x 1 ∈ (1 : FI)) ∧
      hilbertFrameCoordinates g ![0,1] = ![0,1] := by
  obtain ⟨t, ht⟩ := ideleDivisor_surjective F A
  exact ⟨_, by simpa only [inv_inv, ht] using hilbert_diagonal_chart t⁻¹⟩

end ERH.DKRibet
