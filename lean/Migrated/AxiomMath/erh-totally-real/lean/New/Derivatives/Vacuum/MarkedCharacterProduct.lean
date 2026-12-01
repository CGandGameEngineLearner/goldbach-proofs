import New.Derivatives.Vacuum.CMPrimeTorsion

/-! # Products of supported formal characters on a marked CM chart -/

noncomputable section

open NumberField New New.Space MvPowerSeries
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

section Product

variable {R F ι Λ Ω : Type*} [CommRing R] [CommRing F] [Fintype ι]

/-- The differential of a series, evaluated on a given tangent vector after
extension of coefficients. -/
def markedDifferential (f : R →+* F) (v : ι → F) (G : MvPowerSeries ι R) : F :=
  ∑ i, f (coeff (Finsupp.single i 1) G) * v i

omit [Fintype ι] in
private theorem coeff_linear_eq (i : ι) (G : MvPowerSeries ι R) :
    coeff (Finsupp.single i 1) G = constantCoeff (pderiv i G) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp

private theorem markedDifferential_prod {J : Type*} (s : Finset J)
    (f : R →+* F) (v : ι → F) (G : J → MvPowerSeries ι R)
    (one : ∀ j, constantCoeff (G j) = 1) :
    markedDifferential f v (∏ j ∈ s, G j) = ∑ j ∈ s, markedDifferential f v (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [markedDifferential,coeff_linear_eq]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ← ih]
    unfold markedDifferential
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [coeff_linear_eq,Derivation.leibniz,smul_eq_mul,one,add_mul,add_comm]

/-- Multiply one normalized integral series for each represented prime.
When its tangent is supported on that prime, the resulting differential on
a marked line is the differential of the unique contributing factor. -/
theorem exists_product_at_places [Finite Λ] (w : Λ → Ω) (Q : Λ → MvPowerSeries ι R)
    (S : MvPowerSeries ι R →ₐ[R] MvPowerSeries ι R) (n : ℕ)
    (f : R →+* F) (v : Λ → ι → F)
    (one : ∀ t, constantCoeff (Q t) = 1) (pow : ∀ t, S (Q t) = Q t ^ n)
    (away : ∀ t l, w l ≠ w t → markedDifferential f (v l) (Q t) = 0) :
    ∃ G : MvPowerSeries ι R, constantCoeff G = 1 ∧ S G = G ^ n ∧
      ∀ l, ∃ t, w l = w t ∧ markedDifferential f (v l) G = markedDifferential f (v l) (Q t) := by
  classical
  let := Fintype.ofFinite (Set.range w)
  let t (b : Set.range w) := b.property.choose
  have ht (b : Set.range w) : w (t b) = b := b.property.choose_spec
  refine ⟨∏ b : Set.range w, Q (t b),by simp [one],by simp [map_prod,pow,Finset.prod_pow],?_⟩
  intro l
  let b : Set.range w := ⟨w l, l, rfl⟩
  refine ⟨t b,(ht b).symm,?_⟩
  rw [markedDifferential_prod _ _ _ _ (fun c ↦ one (t c))]
  apply Finset.sum_eq_single b
  · intro c _ h
    exact away _ _ fun e ↦ h (Subtype.ext ((ht c).symm.trans e.symm))
  · simp

end Product

section Radius

variable {E : Type} [Field E] [NumberField E] [PlaceEmbedding E] {p : ℕ} [Fact p.Prime] [PadicPlace p]

open Fin.NatCast in
/-- Periodic orbit radius with the multiplicities of the actual CM type. -/
def markedRowRadius (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : InfinitePlace E)
    (r : ℕ+) (j : ℕ) : ℚ :=
  New.CarryWeight.radius p r (fun n ↦
    ((Finset.univ.filter fun l : InfinitePlace E ↦ ∀ a : 𝓞 E,
      reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ (n : Fin r).val).card : ℚ) /
      ((placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx ℤ : ℚ)) j

private theorem residue_pow_mod (τ : InfinitePlace E) {r : ℕ+}
    (card : Fintype.card (𝓞 E ⧸ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal) = p ^ (r : ℕ))
    (a : 𝓞 E) (i : ℕ) :
    reducedCMEmbedding p (Φ τ) a ^ p ^ (i % (r : ℕ)) = reducedCMEmbedding p (Φ τ) a ^ p ^ i := by
  let x := reducedCMEmbedding p (Φ τ) a
  have frob : x ^ p ^ (r : ℕ) = x := by
    let y := Ideal.Quotient.mk (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal a
    change (cmPrimeResidue p (Φ τ) y) ^ p ^ (r : ℕ) = cmPrimeResidue p (Φ τ) y
    rw [← card, ← map_pow, FiniteField.pow_card]
  have cycles (t : ℕ) : x ^ (p ^ (r : ℕ)) ^ t = x := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ,pow_mul,ih,frob]
  change x ^ _ = x ^ _
  calc x ^ p ^ (i % (r : ℕ)) = (x ^ (p ^ (r : ℕ)) ^ (i / (r : ℕ))) ^ p ^ (i % (r : ℕ)) := by rw [cycles]
       _ = x ^ p ^ i := by rw [← pow_mul p,← pow_mul,← pow_add,Nat.div_add_mod]

open Fin.NatCast in
/-- Changing the starting embedding rotates the CM multiplicities and the
radius together. Thus the radius at a marked line can be read starting at
that very line. -/
theorem markedRowRadius_eq_at_mark {τ l : InfinitePlace E} {r : ℕ+} (j : Fin r)
    (card : Fintype.card (𝓞 E ⧸ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal) = p ^ (r : ℕ))
    (same : placeOfEmb (ιₚ.comp (Φ l)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (row : ∀ a, reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ j.val) :
    markedRowRadius p τ r j.val = markedRowRadius p l r 0 := by
  unfold markedRowRadius New.CarryWeight.radius
  rw [same]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun S : Finset (InfinitePlace E) ↦ (p : ℚ) ^ ((r : ℕ) - 1 - i) *
    ((S.card : ℚ) / ((placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx ℤ : ℚ)))
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add, Fin.val_natCast, Nat.mod_mod]
  apply forall_congr' fun a ↦ ?_
  have cardl : Fintype.card (𝓞 E ⧸ (placeOfEmb (ιₚ.comp (Φ l))).asIdeal) = p ^ (r : ℕ) := by rwa [same]
  rw [residue_pow_mod τ card, residue_pow_mod l cardl, row a, ← pow_mul, ← pow_add, Nat.add_assoc]

end Radius

end ERH.VacuumDescent.CubicalFibreModel
