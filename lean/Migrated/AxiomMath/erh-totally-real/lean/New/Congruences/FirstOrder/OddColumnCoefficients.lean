import New.Congruences.FirstOrder.OddColumnDepth
import New.Congruences.Lifting.CupOrthogonalityBounds
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Descent of the odd Selmer budget to ℤ_ℓ

The Galois action on each coefficient quotient acts by scalars in ℤ_ℓ. A basis of
the coefficient ring therefore splits the odd cocycle module, including its local conditions.
-/

namespace New.Selmer

open Module Submodule Finset Filter CoeffRing IsLocalRing
open scoped Matrix.Module

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E]

private noncomputable def quotientCoordinates {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : Basis ι ℤ_[ℓ] A) (ν : ℕ) :
    QuotSpan (ℓ ^ ν : A) ≃ₗ[ℤ_[ℓ]] (ι → QuotSpan (ℓ ^ ν : ℤ_[ℓ])) := by
  let q := (ℓ : ℤ_[ℓ]) ^ ν
  let P := (Ideal.span {(ℓ : A) ^ ν}).restrictScalars ℤ_[ℓ]
  let Q := Submodule.pi Set.univ (fun _ : ι ↦ Ideal.span {q})
  refine (Submodule.Quotient.equiv P Q B.equivFun ?_).trans (Submodule.quotientPi _)
  ext x
  rw [Submodule.mem_map_equiv]
  change B.equivFun.symm x ∈ Ideal.span {(ℓ : A) ^ ν} ↔ ∀ i ∈ Set.univ, x i ∈ Ideal.span {q}
  simp only [Ideal.mem_span_singleton, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨y, hy⟩ i
    refine ⟨B.equivFun y i, ?_⟩
    have h : B.equivFun.symm x = q • y := by simpa [q, Algebra.smul_def] using hy
    simpa only [LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul] using
      congrFun (congrArg B.equivFun h) i
  · intro h
    choose y hy using h
    refine ⟨B.equivFun.symm y, ?_⟩
    have hxy : x = q • y := funext hy
    rw [hxy, map_smul, Algebra.smul_def]
    simp [q]

omit [NumberField.IsCMField E] in
private lemma tateTwist_smul_entry {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A]
    {M : Type} [AddCommGroup M] [Module A M] [Module ℤ_[ℓ] M] [IsScalarTower ℤ_[ℓ] A M]
    (e : ℕ) (g : Gal(Ω/E)) (v : Unit → M) :
    (tateTwist ℓ E A e g • v) () = cyclotomicInv ℓ E ℤ_[ℓ] g ^ e • v () := by
  simp only [Matrix.Module.smul_apply, Fintype.sum_unique]
  change (tateTwist ℓ E A e g () ()) • v () = _
  rw [tateTwist_apply]
  have h : cyclotomicInv ℓ E A g = algebraMap ℤ_[ℓ] A (cyclotomicInv ℓ E ℤ_[ℓ] g) := rfl
  rw [h, ← map_pow, algebraMap_smul]

private noncomputable def shaOddMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℤ_[ℓ] A] [Algebra ℤ_[ℓ] B] {e ν : ℕ}
    (f : QuotSpan (ℓ ^ ν : A) →ₗ[ℤ_[ℓ]] QuotSpan (ℓ ^ ν : B)) :
    shaOdd ℓ E A e ν →ₗ[ℤ_[ℓ]] shaOdd ℓ E B e ν where
  toFun z := ⟨fun g u ↦ f (z.1 g u), by
    obtain ⟨hz, ho, hc, hi, _, hl⟩ := (mem_shaOdd.trans (and_congr_right fun _ ↦
      and_congr_right fun _ ↦ mem_selmerModule_iff)).1 z.2
    apply mem_shaOdd.2
    refine ⟨fun g hg ↦ by funext u; simp [hz g hg],
      fun he g ↦ by funext u; simp [ho he g], mem_selmerModule_iff.2 ⟨?_, ?_, ?_, ?_⟩⟩
    · intro g h
      funext u
      cases u
      simp only [hc g h, Pi.add_apply, map_add, tateTwist_smul_entry, map_smul]
    · intro g hg
      funext u
      simp [hi g hg]
    · simp [obeying]
    · exact hl.comp (fun v u ↦ f (v u))⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_add f _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_smul f _ _)

/-- Each basis coordinate of the coefficient ring gives a base-valued odd cocycle. -/
noncomputable def shaOddEquivPi {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : Basis ι ℤ_[ℓ] A) (e ν : ℕ) :
    shaOdd ℓ E A e ν ≃ₗ[ℤ_[ℓ]] (ι → shaOdd ℓ E ℤ_[ℓ] e ν) := by
  let q := quotientCoordinates B ν
  let F : shaOdd ℓ E A e ν →ₗ[ℤ_[ℓ]] (ι → shaOdd ℓ E ℤ_[ℓ] e ν) :=
    LinearMap.pi fun i ↦ shaOddMap ((LinearMap.proj i).comp q.toLinearMap)
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro z w h
    refine Subtype.ext (funext fun g ↦ funext fun u ↦ q.injective (funext fun i ↦ ?_))
    exact congrArg (fun f : ι → shaOdd ℓ E ℤ_[ℓ] e ν ↦ (f i).1 g u) h
  · intro z
    let w : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : A) :=
      fun g u ↦ q.symm (fun i ↦ (z i).1 g u)
    have hw : w ∈ shaOdd ℓ E A e ν := by
      let t (i : ι) := shaOddMap (E := E) (e := e)
        (q.symm.toLinearMap.comp (LinearMap.single ℤ_[ℓ] (fun _ : ι ↦ QuotSpan (ℓ ^ ν : ℤ_[ℓ])) i)) (z i)
      have hsum : w = ∑ i, (t i).1 := by
        funext g u
        simp only [Finset.sum_apply]
        change q.symm _ = ∑ i, q.symm (Pi.single i ((z i).1 g u))
        rw [← map_sum, univ_sum_single]
      rw [hsum]
      exact sum_mem fun i _ ↦ (t i).2
    refine ⟨⟨w, hw⟩, funext fun i ↦ Subtype.ext (funext fun g ↦ funext fun u ↦ ?_)⟩
    exact congrFun (q.apply_symm_apply (fun j ↦ (z j).1 g u)) i

/-- Extension of the integral coefficient ring multiplies the odd cocycle length by
the length of its quotient by ℓ, for every exponent and every finite depth. -/
theorem length_shaOdd_eq_base_mul {A : Type} [CommRing A] [PadicIntegerRing A ℓ] (e ν : ℕ) :
    length A (shaOdd ℓ E A e ν) = length ℤ_[ℓ] (shaOdd ℓ E ℤ_[ℓ] e ν) *
      length A (QuotSpan (ℓ : A)) := by
  classical
  let B := Module.Free.chooseBasis ℤ_[ℓ] A
  let : Fintype (Module.Free.ChooseBasisIndex ℤ_[ℓ] A) := Fintype.ofFinite _
  apply (ENat.mul_left_strictMono (length_pos (R := ResidueField ℤ_[ℓ]) (M := ResidueField A)).ne'
    length_ne_top).injective
  dsimp only
  rw [← length_restrictScalars, mul_assoc, Lift.length_quotient_mul_length_residueField,
    (shaOddEquivPi (E := E) B e ν).length_eq, length_pi_of_fintype]
  simp [finrank_eq_card_basis B, nsmul_eq_mul, mul_comm]

/-- The normalized odd cocycle length is independent of the coefficient ring. -/
theorem normLength_shaOdd_eq_base (O : CoeffRing ℓ) (e ν : ℕ) :
    O.normLength (length O (shaOdd ℓ E O e ν)) = length ℤ_[ℓ] (shaOdd ℓ E ℤ_[ℓ] e ν) := by
  rw [length_shaOdd_eq_base_mul, length_quot_span_eq_addVal]
  have h := normLength_addVal_pow (O := O) 1
  simp only [pow_one, Nat.cast_one] at h
  cases length ℤ_[ℓ] (shaOdd ℓ E ℤ_[ℓ] e ν) using ENat.recTopCoe with
  | top =>
    have hn : IsDiscreteValuationRing.addVal O (ℓ : ↑O) ≠ 0 := fun hz ↦ by simp [hz] at h
    simp [ENat.top_mul hn, normLength_top]
  | coe n =>
    simp [normLength_natCast_mul, h]

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P}

/-- One test over the base ring at the explicit depth is equivalent to the full budget. -/
theorem oddColumnCostLe_iff_base {b : ℕ} :
    OddColumnCostLe D ℓ b ↔
      ∑ e ∈ range D.t, length ℤ_[ℓ] (shaOdd ℓ D.E ℤ_[ℓ] e (b + 1)) ≤ b := by
  rw [oddColumnCostLe_iff_at_succ]
  simp only [normLength_shaOdd_eq_base, frequently_const]
  change (∑ e ∈ _, ENat.toENNRealRingHom _) ≤ _ ↔ _
  rw [← map_sum]
  exact ENat.toENNReal_le_natCast

theorem oddColumnBudget_iff_base {X : ℕ} :
    OddColumnBudget D ℓ X ↔
      let b := D.t * padicValNat ℓ X
      ∑ e ∈ range D.t, length ℤ_[ℓ] (shaOdd ℓ D.E ℤ_[ℓ] e (b + 1)) ≤ b :=
  oddColumnCostLe_iff_base

end New.Selmer
