import New.Congruences.BrumerStark.HilbertHeckeCosets
import New.Congruences.BrumerStark.HilbertGroupHecke

/-! # The native finite Hecke operator on the normalized Hilbert vector
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix
open scoped Classical

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "J" => hilbertFrameLevel N (![0,1] : Fin 2 → 𝔸f F)

/-- Eigenvector identity for the existing double-coset operator in the right regular
representation. It includes unramified T and all U at primes of F over p. -/
def HasHilbertDoubleCosetReadings (p k : ℕ) (N : Ideal (𝓞 F)) (b : Ideal (𝓞 F) → ℂ)
    (f : (V → GL (Fin 2) ℝ) → G → ℂ) : Prop :=
  ∀ (w : FinPlace F), (¬w.asIdeal ∣ N) ∨ w.asIdeal ∈ above F p → ∀ x,
    heckeCoset (rightRegular ℂ G ℂ) (hilbertFrameLevel N ![0,1]) (hilbertHeckeDiagonal w) (f x) =
      ((w.q : ℂ) * ((((w.q : ℝ)⁻¹) ^ ((k : ℝ)/2) : ℝ) : ℂ) * b w.asIdeal) • f x

/-- The normalized adelic realization is an eigenvector of the actual native Hecke
operator at the good primes and at the primes of ordinarity of the same constituent. -/
theorem hilbertFullGroupValue_heckeCoset (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) :
    HasHilbertDoubleCosetReadings p k N (fun I ↦ ι (a I)) (hilbertFullGroupValue H hN) := by
  intro w hw x
  let _ := Fintype.ofFinite (ResField w)
  let f := hilbertFullGroupValue H hN x
  have hf : f ∈ levelSpace (rightRegular ℂ G ℂ) J := by
    apply mem_levelSpace.mpr
    intro k
    funext g
    exact (hilbertFullGroupValue_level H hN x g k.val k.prop).trans (by simp [f])
  rw [hilbert_heckeCoset_eq_sum N w _ f hf]
  funext g
  have h := hilbertFullGroupValue_hecke H hN w x g
  dsimp only at h
  have hq : (w.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.q_ne_zero
  by_cases hd : w.asIdeal ∣ N
  · have he := h.2 (hw.resolve_left (not_not.mpr hd))
    simp only [hd, ite_true, zero_add, Finset.sum_apply, rightRegular_apply_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [f, ← mul_assoc, mul_inv_cancel₀ hq, one_mul] using congrArg ((w.q : ℂ) * ·) he
  · have he := h.1 hd
    simp only [hd, ite_false, Pi.add_apply, Finset.sum_apply, rightRegular_apply_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [f, ← mul_assoc, mul_inv_cancel₀ hq, one_mul] using congrArg ((w.q : ℂ) * ·) he

end ERH.DKRibet
