import New.Congruences.BrumerStark.HilbertWeightSpecialization
import New.Congruences.BrumerStark.QuotientCharacter

/-!
# The ordinary quotient character across a Wiles weight chart

Wiles, Invent. Math. 94 (1988), Theorem 2.2.2: the local form of an ordinary representation is
obtained at a new weight from the weights where it is known. In the chart of Lemma 2.2.3
(`HasWilesWeightChart`: a common numerator `N` over the weight ring `R` with denominator `z`,
`ρ(g) = w(z)⁻¹ w(N(g))` at the new weight `w`, and at each source weight either `z` and the
bottom row of `N` vanish or `N` is `z` times a conjugate of the source representation), the
condition "the restriction to a subgroup `D` has the quotient character `δ`" is a system of
polynomial identities in the entries of `N` and in `z δ`. It holds at every source weight, so it
holds over `R` when the source weights separate `R`, and it specialises to the new weight.

No hypothesis is made at the source weights where the chart degenerates: there the bottom row
of the numerator vanishes, and the scaled condition holds for that reason.
-/

namespace ERH.DKRibet

open Matrix

variable {G R K ι : Type} [Group G] [CommRing R] [Field K]

/-- The quotient character condition is invariant under conjugation. -/
theorem HasQuotientCharacter.conj {D : Type*} {ρ : D → GL (Fin 2) K} {δ : D → K}
    (h : HasQuotientCharacter (fun g ↦ (ρ g).val) δ) (P : GL (Fin 2) K) :
    HasQuotientCharacter (fun g ↦ (P⁻¹ * ρ g * P).val) δ := by
  rw [hasQuotientCharacter_iff_exists_functional] at h ⊢
  obtain ⟨l, hl, hlρ⟩ := h
  refine ⟨l ᵥ* P.val, fun h0 ↦ hl ?_, fun g ↦ ?_⟩
  · have : (l ᵥ* P.val) ᵥ* (P⁻¹).val = 0 := by rw [h0, Matrix.zero_vecMul]
    rwa [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.vecMul_one] at this
  · rw [Units.val_mul, Units.val_mul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, ← Matrix.vecMul_vecMul,
      hlρ g, Matrix.smul_vecMul]

/-- A matrix family with identically zero bottom row has the quotient character `0`. -/
theorem hasQuotientCharacter_zero_of_bottom_row {D : Type*} {S : Type*} [CommRing S]
    (N : D → Matrix (Fin 2) (Fin 2) S) (h : ∀ g j, N g 1 j = 0) :
    HasQuotientCharacter N (fun _ ↦ 0) := by
  intro g k i j
  simp [quotientRow, h]

/-- **The quotient character at the new weight of a Wiles chart.** Let `D` be a subgroup of `G`
and `δ : D → R` a function with values in the weight ring. If the source weights separate `R`
and, at every source weight where the chart does not degenerate, the source representation
restricted to `D` has the quotient character `point i ∘ δ`, then the representation at the new
weight restricted to `D` has the quotient character `w ∘ δ`. -/
theorem HasWilesWeightChart.hasQuotientCharacter {point : ι → R →+* K}
    {r : ι → G →* GL (Fin 2) K} {w : R →+* K} {ρ : G →* GL (Fin 2) K}
    (chart : HasWilesWeightChart point r w ρ)
    (hsep : ∀ x : R, (∀ i, point i x = 0) → x = 0) (D : Subgroup G) (δ : D → R)
    (hsource : ∀ i, HasQuotientCharacter (fun g : D ↦ (r i g).val) (fun g ↦ point i (δ g))) :
    HasQuotientCharacter (fun g : D ↦ (ρ g).val) (fun g ↦ w (δ g)) := by
  obtain ⟨z, N, hz, source, target⟩ := chart
  -- the scaled condition over the weight ring
  have hR : HasQuotientCharacter (fun g : D ↦ N g) (fun g ↦ z * δ g) := by
    refine hasQuotientCharacter_of_forall_map point hsep fun i ↦ ?_
    rcases source i with ⟨hzi, hrow⟩ | ⟨P, hP⟩
    · have h0 := hasQuotientCharacter_zero_of_bottom_row
        (fun g : D ↦ (N g).map (point i)) (fun g j ↦ by simpa using hrow g j)
      convert h0 using 2 with g
      rw [map_mul, hzi, zero_mul]
    · have h1 := ((hsource i).conj P).smul (point i z)
      convert h1 using 2 with g g
      · exact hP g
      · rw [map_mul]
  -- specialise to the new weight and divide by the denominator
  have hw := hR.map w
  have hw' : HasQuotientCharacter (fun g : D ↦ w z • (ρ g).val) (fun g ↦ w z * w (δ g)) := by
    convert hw using 2 with g g
    · rw [target g, smul_smul, mul_inv_cancel₀ hz, one_smul]
    · rw [map_mul]
  exact hasQuotientCharacter_of_smul (fun x hx ↦ (mul_eq_zero.mp hx).resolve_left hz) hw'

/-- The triangular form at the new weight: in a suitable basis the restriction to `D` is upper
triangular with lower right entry `w ∘ δ`. -/
theorem HasWilesWeightChart.exists_triangular {point : ι → R →+* K}
    {r : ι → G →* GL (Fin 2) K} {w : R →+* K} {ρ : G →* GL (Fin 2) K}
    (chart : HasWilesWeightChart point r w ρ)
    (hsep : ∀ x : R, (∀ i, point i x = 0) → x = 0) (D : Subgroup G) (δ : D → R)
    (hsource : ∀ i, HasQuotientCharacter (fun g : D ↦ (r i g).val) (fun g ↦ point i (δ g))) :
    ∃ M : GL (Fin 2) K, ∀ g : D,
      (M⁻¹ * ρ g * M).val 1 0 = 0 ∧ (M⁻¹ * ρ g * M).val 1 1 = w (δ g) :=
  (hasQuotientCharacter_iff_exists_triangular (ρ.comp D.subtype) (fun g ↦ w (δ g))).mp
    (chart.hasQuotientCharacter hsep D δ hsource)

end ERH.DKRibet
