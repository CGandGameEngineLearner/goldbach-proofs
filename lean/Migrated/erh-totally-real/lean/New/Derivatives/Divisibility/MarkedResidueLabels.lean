import New.Derivatives.Vacuum.RankOneMarkedTranslates
import Lib.Weil.DualPair.DivisionPhases

/-! # Finite local labels for the literal endpoint jet test

At the places over the reading prime, a label cleared by δ has a
representative z/δ with z in the finite ring of residues modulo δ.
The other components of the finite adele remain arbitrary. The signed
vectors at two representatives differ by an integral Heisenberg period. -/

noncomputable section
open New NumberField MvPowerSeries Space stdLattice
open scoped Classical
namespace New
variable {E : Type} [Field E] [NumberField E]

/-- The chosen lift of one of the finite residue classes modulo the actual clearer. -/
def residueLift (δ : 𝓞 E) (c : 𝓞 E ⧸ Ideal.span {δ}) : 𝓞 E :=
  (Ideal.Quotient.mk_surjective c).choose

theorem card_residueLabels (δ : 𝓞 E) :
    Nat.card (𝓞 E ⧸ Ideal.span {δ}) = (Ideal.span {δ}).absNorm := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- Put the chosen residue over the specified places, keeping the given outside part. -/
def markedResidueLabel (S : Set (FinPlace E)) (δ : 𝓞 E) (c : 𝓞 E ⧸ Ideal.span {δ}) (y : 𝔸f E) : 𝔸f E :=
  idem S * algebraMap E (𝔸f E) ((residueLift δ c : E) / δ) + idem Sᶜ * y

/-- Reduction of integral finite adeles at the physical denominator, with no restriction
on its common primes with the discriminant. -/
def denominatorReduction (δ : 𝓞 E) (hδ : δ ≠ 0) : Ô E →+* 𝓞 E ⧸ Ideal.span {δ} :=
  (exists_reduction_and_idele_generator (Ideal.span_singleton_eq_bot.not.mpr hδ)).choose

theorem residueLift_gap (δ : 𝓞 E) (hδ : δ ≠ 0) (z : Ô E) :
    ∃ k : Ô E, algebraMap E (𝔸f E) ((residueLift δ (denominatorReduction δ hδ z)) : E) - z.val =
      algebraMap E (𝔸f E) (δ : E) * k.val := by
  let I : Ideal (𝓞 E) := Ideal.span {δ}
  let d := denominatorReduction δ hδ
  let r := residueLift δ (d z)
  have h := (exists_reduction_and_idele_generator (I := I) (Ideal.span_singleton_eq_bot.not.mpr hδ)).choose_spec
  have hr : d (algebraMap (𝓞 E) (Ô E) r - z) = 0 := by
    have hd : d (algebraMap (𝓞 E) (Ô E) r) = Ideal.Quotient.mk I r := h.1 r
    rw [map_sub,hd]
    exact sub_eq_zero.mpr (Ideal.Quotient.mk_surjective (d z)).choose_spec
  have hm := h.2.1.mp hr
  change _ ∈ (Ideal.span {δ}).map (algebraMap (𝓞 E) (Ô E)) at hm
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hm
  obtain ⟨k,hk⟩ := hm
  exact ⟨k,congrArg Subtype.val hk⟩

private theorem markedLabel_period (S : Set (FinPlace E)) {δ : 𝓞 E} (hδ : δ ≠ 0)
    (x : 𝔸f E) (hx : idem S * (algebraMap E (𝔸f E) (δ : E) * x) ∈ Ô E) :
    let z : Ô E := ⟨_,hx⟩
    markedResidueLabel S δ (denominatorReduction δ hδ z) x - x ∈ Ô E := by
  intro z
  let D := algebraMap E (𝔸f E) (δ : E)
  let r := residueLift δ (denominatorReduction δ hδ z)
  obtain ⟨k,hk⟩ := residueLift_gap δ hδ z
  have hd : (δ : E) ≠ 0 := fun h ↦ hδ (Subtype.ext h)
  have hs : D * algebraMap E (𝔸f E) ((r : E) / δ) = algebraMap E (𝔸f E) (r : E) := by
    dsimp only [D]
    rw [← map_mul, mul_comm, div_mul_cancel₀ _ hd]
  have hz : idem S * z.val = z.val := by
    change idem S * (idem S * _) = idem S * _
    rw [← mul_assoc,idem_mul_self]
  have H : D * (markedResidueLabel S δ (denominatorReduction δ hδ z) x - x) = D * (idem S * k.val) := by
    rw [markedResidueLabel, idem_compl]
    change D * (idem S * algebraMap E (𝔸f E) ((r : E) / δ) + (1-idem S) * x - x) = _
    change algebraMap E (𝔸f E) (r : E) - z.val = D * k.val at hk
    linear_combination (norm := ring) (idem S) * hs + (idem S) * hk + hz
  have hcancel : IsUnit D := (isUnit_iff_ne_zero.mpr hd).map (algebraMap E (𝔸f E))
  rw [hcancel.mul_left_cancel H]
  exact (Ô E).mul_mem (idem_mem_Ô S) k.prop

/-- All adelic translates with δ-integral components over S are covered modulo
integral periods by these finite local labels. -/
theorem exists_markedResidueLabel (S : Set (FinPlace E)) {δ : 𝓞 E} (hδ : δ ≠ 0) (x : 𝔸f E)
    (hx : ∀ w ∈ S, Valued.v (evalAt w (algebraMap E (𝔸f E) (δ : E) * x)) ≤ 1) :
    ∃ c : 𝓞 E ⧸ Ideal.span {δ}, markedResidueLabel S δ c x - x ∈ Ô E := by
  have hz : idem S * (algebraMap E (𝔸f E) (δ : E) * x) ∈ Ô E := by
    apply mem_Ô.mpr
    intro w
    change Valued.v (idem S w * ((algebraMap E (𝔸f E) (δ : E)) * x) w) ≤ 1
    by_cases hw : w ∈ S
    · rw [idem_apply,ite_eq_left hw,one_mul]
      exact hx w hw
    · simp [hw]
  exact ⟨_,markedLabel_period S hδ x hz⟩

namespace Parameters
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p]
local notation "W" => stdSpace (P.E s) Unit
/-- Rank-one marked integrality from tests on the finite set of local residues of δ.
The exact signed Heisenberg phase disappears upon taking the endpoint norm. -/
theorem integralMarkedTranslateDerivatives_of_residueLabels {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)}
    (hδ : δ ≠ 0) {D : ℕ}
    (H : ∀ (c : 𝓞 (P.E s) ⧸ Ideal.span {δ}) (y : 𝔸f (P.E s)) (d : P.Φ s × Unit →₀ ℕ),
      ‖ιₚ (jet ℂ (MvPolynomial.monomial d 1) ((W).jetSeriesPi (markedDerivativeScale t δ D)
        ((W).finHeisenbergOp (fun _ ↦ markedResidueLabel {w : FinPlace (P.E s) | (p : 𝓞 (P.E s)) ∈ w.asIdeal} δ c y) (intVacuum W))))‖ ≤ 1) :
    IntegralMarkedTranslateDerivatives (p := p) W t δ D := by
  intro x hx d
  obtain ⟨c,hc⟩ := exists_markedResidueLabel {w : FinPlace (P.E s) | (p : 𝓞 (P.E s)) ∈ w.asIdeal} hδ (x ()) (hx ())
  let y : Unit → 𝔸f (P.E s) := fun _ ↦ markedResidueLabel {w : FinPlace (P.E s) | (p : 𝓞 (P.E s)) ∈ w.asIdeal} δ c (x ())
  have hi : y - x ∈ stdLattice (P.E s) Unit := by rintro ⟨⟩; exact hc
  obtain ⟨ζ,hζ,he⟩ : ∃ ζ : ℂ, ‖ιₚ ζ‖ = 1 ∧ (W).finHeisenbergOp x (W).vacElem = ζ • (W).finHeisenbergOp y (W).vacElem := by
    have hadd : x + (y - x) = y := by abel
    have hphase := (W).finHeisenbergOp_vacuum_period x (y-x) hi
    rw [hadd] at hphase
    exact ⟨_,norm_map_selfDualAddChar (P := P) (s := s) ιₚ _,hphase⟩
  have he' : (W).finHeisenbergOp x (intVacuum W) = ζ • (W).finHeisenbergOp y (intVacuum W) := by
    rw [intVacuum,map_smul,he,smul_comm,map_smul]
  rw [he',map_smul,map_smul,smul_eq_mul,map_mul,norm_mul,hζ,one_mul]
  exact H c (x ()) d

end Parameters
end New
