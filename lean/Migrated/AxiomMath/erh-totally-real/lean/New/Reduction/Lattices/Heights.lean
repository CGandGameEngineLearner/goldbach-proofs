import Lib.ClassField.Places.ValuationSubrings
import Lib.General.NumberTheory.PadicLimitsValuation
import Lib.General.NumberTheory.TotallyRealBase

/-!
# The height of a family over a number field: products, monotonicity and the product formula

A height for families of complex numbers indexed by the pairs `ι` of a prime `l` and an isomorphism
`ℂ ≃+* ℚ̄_l` (`New.PrimePadicIso`), generalised from `ℚ` to a number field `F ⊆ ℂ` (roadmap §3.3,
`def:height`, `thm:productformula`).

For a number field `F : IntermediateField ℚ ℂ`, each `ι : PrimePadicIso` induces a finite place
`ι.placeBelow F : FinPlace F` above `ι.prime`. For a function `h : FinPlace F → ℝ` and a prime `l`,
`New.avgOverPrimesAbove F l h` weights each finite place `v ∣ l` by `e(v) f(v) / [F : ℚ]`.

* `New.HeightLe c y`: for some number field `F ⊆ ℂ`, some multiplier `H : ℂ` (`H ≠ 0`), some
  `α : ℝ` and `h : FinPlace F → ℝ`, the conjugates of `H` are bounded by `exp α`, the numbers
  `H * y ι` are bounded `l`-adically by `exp (h (ι.placeBelow F))`, and
  `α + ∑ l ∈ T, avgOverPrimesAbove F l h ≤ c` over every finite set `T` of primes.
* `New.HeightLe.of_mul_le_over`, `New.HeightLe.of_le_over`: constructors over an arbitrary number
  field `F ⊆ ℂ` with place-indexed (possibly signed) exponents `e : FinPlace F → ℝ`.
* `New.HeightLe.of_mul_le`, `New.HeightLe.of_le`, `New.HeightLe.mono`, `New.HeightLe.mul`,
  `New.HeightLe.prod`, `New.HeightLe.pow`: the calculus of heights (compositum `F₁ ⊔ F₂` for
  products; `F = ⊥` recovers rational-prime bounds).
* `New.HeightLe.nonneg_of_one`: the constant family `1` has height at least `0`, by the product
  formula (`New.log_product_formula`) for the norm of `H` from `F ⊔ ℚ⟮H⟯` to `ℚ`
  (`thm:productformula`). `New.HeightLe.neg_le_of_norm_map_le` is the form for a number `z ≠ 0`.

## Relation to the literature

The multiplier H, and so the bound at infinity, does not depend on ι, while y ι and the finite-place
exponents h_v may depend on the place of a number field F below ι. Related work: Gaudron, Pentes des
fibrés vectoriels adéliques sur un corps global, 2006; Bombieri–Gubler, Heights in Diophantine
Geometry, ch. 1, 2006.
-/

noncomputable section

open Algebra Module Real Finset Filter IntermediateField AdjoinSimple Padic PadicAlgCl NumberField

namespace New

/-- A prime `l` together with an isomorphism of `ℂ` with the algebraic closure `ℚ̄_l` of `ℚ_l`. -/
structure PrimePadicIso : Type where
  /-- The prime `l`. -/
  prime : Nat.Primes
  /-- The isomorphism `ℂ ≃+* ℚ̄_l`. -/
  iso : ℂ ≃+* PadicAlgCl prime

/-! ### Places below `ι`, embedding averages, pullback and conjugation invariance -/

/-- The `ℚ`-algebra embedding `F →ₐ[ℚ] ℚ̄_l` obtained by restricting `ι.iso : ℂ ≃+* ℚ̄_l` to a
subfield `F` of `ℂ`. -/
def PrimePadicIso.emb (ι : PrimePadicIso) (F : IntermediateField ℚ ℂ) :
    F →ₐ[ℚ] PadicAlgCl ι.prime :=
  (ι.iso.toRingHom.comp F.val.toRingHom).toRatAlgHom

/-- The finite place of a number field `F ⊆ ℂ` induced by `ι : PrimePadicIso`. -/
def PrimePadicIso.placeBelow (ι : PrimePadicIso) (F : IntermediateField ℚ ℂ) [NumberField F] :
    FinPlace F :=
  placeOfEmb (ι.emb F).toRingHom

/-- The finite place of an abstract number field `k` with complex embedding `emb : k →+* ℂ`
induced by `ι : PrimePadicIso`. -/
def PrimePadicIso.placeBelowEmb (ι : PrimePadicIso) {k : Type} [Field k] [NumberField k]
    (emb : k →+* ℂ) : FinPlace k :=
  placeOfEmb (ι.iso.toRingHom.comp emb)

/-- The place induced by `φ ∘ f` is the comap along `f` of the place induced by `φ`. -/
lemma placeOfEmb_comp {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) {l : ℕ} [Fact l.Prime] (φ : L →+* PadicAlgCl l) :
    placeOfEmb (φ.comp f) = FinPlace.comap f (placeOfEmb φ) := by
  ext x
  simp [FinPlace.mem_comap, mem_placeOfEmb]

/-- Restricting `ι.placeBelow L` along an inclusion `F ≤ L` of number fields inside `ℂ` yields
`ι.placeBelow F`. -/
lemma PrimePadicIso.comap_placeBelow {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (ι : PrimePadicIso) :
    FinPlace.comap (IntermediateField.inclusion hFL).toRingHom (ι.placeBelow L) =
      ι.placeBelow F := by
  rw [placeBelow, placeBelow, ← placeOfEmb_comp]
  rfl

/-- The bottom intermediate field `⊥ ⊆ ℂ` (isomorphic to `ℚ`) is a number field. -/
lemma numberField_bot : NumberField (⊥ : IntermediateField ℚ ℂ) :=
  { to_finiteDimensional := (IntermediateField.botEquiv ℚ ℂ).symm.toLinearEquiv.finiteDimensional }

/-- The rational prime lying below a finite place `v ∈ finPlacesAbove F l` has absolute norm `l`. -/
lemma absNorm_comap_of_mem_finPlacesAbove {F : Type} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) {v : FinPlace F} (hv : v ∈ finPlacesAbove F l) :
    Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ (𝓞 F))) = l := by
  have h_mem : (l : ℤ) ∈ v.asIdeal.comap (algebraMap ℤ (𝓞 F)) := by
    simpa [Ideal.mem_comap] using (mem_finPlacesAbove_iff hl).1 hv
  have h_prime_comap : (v.asIdeal.comap (algebraMap ℤ (𝓞 F))).IsPrime := Ideal.IsPrime.comap _
  have h_eq : v.asIdeal.comap (algebraMap ℤ (𝓞 F)) = Ideal.span {(l : ℤ)} := by
    have h_le : Ideal.span {(l : ℤ)} ≤ v.asIdeal.comap (algebraMap ℤ (𝓞 F)) :=
      (Ideal.span_singleton_le_iff_mem _).2 h_mem
    have h_max : (Ideal.span {(l : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hl).irreducible
    exact (h_max.eq_of_le h_prime_comap.ne_top h_le).symm
  rw [h_eq, Ideal.absNorm_span_singleton]
  simp

/-- The rational prime lying below `placeOfEmb φ` has absolute norm `l`. -/
lemma absNorm_comap_placeOfEmb {F : Type} [Field F] [NumberField F] {l : ℕ}
    [hl : Fact l.Prime] (φ : F →ₐ[ℚ] PadicAlgCl l) :
    Ideal.absNorm ((placeOfEmb φ.toRingHom).asIdeal.comap (algebraMap ℤ (𝓞 F))) = l :=
  absNorm_comap_of_mem_finPlacesAbove hl.out
    ((mem_finPlacesAbove_iff hl.out).2 (natCast_mem_placeOfEmb (σ := φ.toRingHom)))

/-- Complex conjugation on `ℂ` as a `ℚ`-algebra automorphism. -/
def complexConjRatEquiv : ℂ ≃ₐ[ℚ] ℂ :=
  { (starRingAut : ℂ ≃+* ℂ) with commutes' := fun q ↦ by simp }

/-- The smallest subfield of `ℂ` containing `F` and closed under complex conjugation: `F ⊔ F̄`. -/
def conjClosure (F : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  F ⊔ F.map complexConjRatEquiv.toAlgHom

lemma le_conjClosure (F : IntermediateField ℚ ℂ) : F ≤ conjClosure F := le_sup_left

instance numberField_conjClosure (F : IntermediateField ℚ ℂ) [NumberField F] :
    NumberField (conjClosure F) := by
  have : FiniteDimensional ℚ (F.map complexConjRatEquiv.toAlgHom) :=
    (F.equivMap complexConjRatEquiv.toAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ (conjClosure F) :=
    IntermediateField.finiteDimensional_sup F (F.map complexConjRatEquiv.toAlgHom)
  exact { to_finiteDimensional := this }

/-- `conjClosure F` is stable under complex conjugation. -/
lemma star_mem_conjClosure {F : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ conjClosure F) :
    star x ∈ conjClosure F := by
  change complexConjRatEquiv x ∈ conjClosure F
  have h_map : (conjClosure F).map complexConjRatEquiv.toAlgHom ≤ conjClosure F := by
    rw [conjClosure, IntermediateField.map_sup, IntermediateField.map_map]
    have h_comp : complexConjRatEquiv.toAlgHom.comp complexConjRatEquiv.toAlgHom =
        AlgHom.id ℚ ℂ := AlgHom.ext fun z ↦ by simp [complexConjRatEquiv]
    rw [h_comp, IntermediateField.map_id]
    exact sup_le le_sup_right le_sup_left
  exact h_map ⟨x, hx, rfl⟩

/-- Complex conjugation restricted to `conjClosure F` as a `ℚ`-algebra automorphism. -/
def conjClosureEquiv (F : IntermediateField ℚ ℂ) : conjClosure F ≃ₐ[ℚ] conjClosure F :=
  AlgEquiv.ofBijective
    { toFun x := ⟨star x.1, star_mem_conjClosure x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' _ _ := Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' _ _ := Subtype.ext (by simp)
      commutes' q := Subtype.ext (by simp) }
    ⟨fun x y h ↦ Subtype.ext (star_injective (congrArg Subtype.val h)),
      fun y ↦ ⟨⟨star y.1, star_mem_conjClosure y.2⟩, Subtype.ext (star_star y.1)⟩⟩

/-- Complex conjugation on finite places of `conjClosure F`. -/
def conjClosurePlace (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : FinPlace (conjClosure F)) : FinPlace (conjClosure F) :=
  FinPlace.comap (conjClosureEquiv F).toRingHom v

/-- `ι.conj` induces the conjugate place of `ι.placeBelow (conjClosure F)`. -/
lemma PrimePadicIso.placeBelow_conj (F : IntermediateField ℚ ℂ) [NumberField F]
    (ι : PrimePadicIso) :
    (⟨ι.prime, starRingAut.trans ι.iso⟩ : PrimePadicIso).placeBelow (conjClosure F) =
      conjClosurePlace F (ι.placeBelow (conjClosure F)) := by
  rw [placeBelow, placeBelow, conjClosurePlace, ← placeOfEmb_comp]
  rfl

/-- Averaging over finite places above `l` is invariant under complex conjugation on
`conjClosure F`. -/
lemma avgOverPrimesAbove_conjClosurePlace (F : IntermediateField ℚ ℂ) [NumberField F] (l : ℕ)
    (h : FinPlace (conjClosure F) → ℝ) :
    avgOverPrimesAbove (conjClosure F) l (fun v ↦ h (conjClosurePlace F v)) =
      avgOverPrimesAbove (conjClosure F) l h := by
  by_cases hl : l.Prime
  · have : Fact l.Prime := ⟨hl⟩
    let e_alg : (conjClosure F →ₐ[ℚ] PadicAlgCl l) ≃ (conjClosure F →ₐ[ℚ] PadicAlgCl l) :=
      { toFun φ := φ.comp (conjClosureEquiv F).toAlgHom
        invFun φ := φ.comp (conjClosureEquiv F).symm.toAlgHom
        left_inv φ := AlgHom.ext fun x ↦ by simp
        right_inv φ := AlgHom.ext fun x ↦ by simp }
    have hpos : (finrank ℚ (conjClosure F) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    apply mul_left_cancel₀ hpos
    rw [← sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove (conjClosure F),
      ← sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove (conjClosure F)]
    refine Fintype.sum_equiv e_alg _ _ fun φ ↦ ?_
    rw [conjClosurePlace, ← placeOfEmb_comp]
    rfl
  · simp [avgOverPrimesAbove, finPlacesAbove, hl]

/-! ### Averaging over complex embeddings of an arbitrary number field `k` or `F ⊆ ℂ` -/

/-- Average of a real-valued function `a : (k →ₐ[ℚ] ℂ) → ℝ` over all `ℚ`-embeddings of an arbitrary
number field `k` into `ℂ`. -/
def avgOverComplexEmbsOf (k : Type) [Field k] [NumberField k]
    (a : (k →ₐ[ℚ] ℂ) → ℝ) : ℝ :=
  (∑ φ : k →ₐ[ℚ] ℂ, a φ) / finrank ℚ k

/-- Average of a real-valued function `a : (F →ₐ[ℚ] ℂ) → ℝ` over all `ℚ`-embeddings of a number
field `F ⊆ ℂ` into `ℂ`. -/
def avgOverComplexEmbs (F : IntermediateField ℚ ℂ) [NumberField F]
    (a : (F →ₐ[ℚ] ℂ) → ℝ) : ℝ :=
  (∑ φ : F →ₐ[ℚ] ℂ, a φ) / finrank ℚ F

lemma avgOverComplexEmbs_eq_of (F : IntermediateField ℚ ℂ) [NumberField F]
    (a : (F →ₐ[ℚ] ℂ) → ℝ) : avgOverComplexEmbs F a = avgOverComplexEmbsOf F a := rfl

lemma avgOverComplexEmbsOf_const (k : Type) [Field k] [NumberField k] (α : ℝ) :
    avgOverComplexEmbsOf k (fun _ ↦ α) = α := by
  have hpos : (finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [avgOverComplexEmbsOf, sum_const, card_univ, AlgHom.card ℚ k ℂ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos]

lemma avgOverComplexEmbs_const (F : IntermediateField ℚ ℂ) [NumberField F] (α : ℝ) :
    avgOverComplexEmbs F (fun _ ↦ α) = α :=
  avgOverComplexEmbsOf_const F α

lemma avgOverComplexEmbs_add (F : IntermediateField ℚ ℂ) [NumberField F]
    (a b : (F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs F (a + b) = avgOverComplexEmbs F a + avgOverComplexEmbs F b := by
  simp only [avgOverComplexEmbs, Pi.add_apply, sum_add_distrib, add_div]

lemma avgOverComplexEmbs_const_mul (F : IntermediateField ℚ ℂ) [NumberField F]
    (r : ℝ) (a : (F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs F (fun φ ↦ r * a φ) = r * avgOverComplexEmbs F a := by
  rw [avgOverComplexEmbs, avgOverComplexEmbs, ← mul_sum, mul_div_assoc]

lemma avgOverComplexEmbsOf_sum (k : Type) [Field k] [NumberField k] {ι : Type*} (s : Finset ι)
    (a : ι → (k →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbsOf k (fun φ ↦ ∑ i ∈ s, a i φ) = ∑ i ∈ s, avgOverComplexEmbsOf k (a i) := by
  simp only [avgOverComplexEmbsOf, sum_div]
  rw [Finset.sum_comm]

/-- Pullback invariance of `avgOverComplexEmbsOf` along any `ℚ`-algebra homomorphism `f : K →ₐ[ℚ] L`
between arbitrary number fields. -/
lemma avgOverComplexEmbsOf_comap_hom {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] (f : K →ₐ[ℚ] L) (a : (K →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbsOf L (fun ψ ↦ a (ψ.comp f)) = avgOverComplexEmbsOf K a := by
  classical
  let : Algebra K L := f.toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' f.comp_algebraMap.symm
  let res : (L →ₐ[ℚ] ℂ) → (K →ₐ[ℚ] ℂ) := fun ψ ↦ ψ.comp f
  have h_fiber (φ : K →ₐ[ℚ] ℂ) :
      (Finset.univ.filter fun ψ : L →ₐ[ℚ] ℂ ↦ res ψ = φ).card = finrank K L := by
    let : Algebra K ℂ := φ.toRingHom.toAlgebra
    have : IsScalarTower ℚ K ℂ := .of_algebraMap_eq' φ.comp_algebraMap.symm
    let e : {ψ : L →ₐ[ℚ] ℂ // res ψ = φ} ≃ (L →ₐ[K] ℂ) :=
      { toFun ψ := { ψ.1 with commutes' := fun x ↦ AlgHom.congr_fun ψ.2 x }
        invFun ψ := ⟨ψ.restrictScalars ℚ, AlgHom.ext fun x ↦ ψ.commutes x⟩
        left_inv _ := Subtype.ext (AlgHom.ext fun _ ↦ rfl)
        right_inv _ := AlgHom.ext fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, AlgHom.card K L ℂ]
  have h_sum : ∑ ψ : L →ₐ[ℚ] ℂ, a (res ψ) = finrank K L * ∑ φ : K →ₐ[ℚ] ℂ, a φ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.sum_congr rfl fun ψ hψ ↦ by rw [(Finset.mem_filter.1 hψ).2],
      Finset.sum_const, h_fiber φ, nsmul_eq_mul]
  have hK_pos : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hKL_pos : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h_mul : (finrank ℚ L : ℝ) = finrank K L * finrank ℚ K := by
    rw [mul_comm]
    exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
  rw [avgOverComplexEmbsOf, avgOverComplexEmbsOf, h_sum, h_mul]
  field_simp [hK_pos, hKL_pos]

/-- Pullback invariance of `avgOverComplexEmbs` along any inclusion `F ≤ L` of number fields
inside `ℂ`. -/
lemma avgOverComplexEmbs_comap {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (a : (F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs L (fun ψ ↦ a (ψ.comp (IntermediateField.inclusion hFL))) =
      avgOverComplexEmbs F a :=
  avgOverComplexEmbsOf_comap_hom (IntermediateField.inclusion hFL) a

/-- Complex conjugation induces a self-inverse bijection on `conjClosure F →ₐ[ℚ] ℂ`, sending
`φ ↦ conj ∘ φ ∘ conj`, which preserves `avgOverComplexEmbs`. -/
lemma avgOverComplexEmbs_conjClosure (F : IntermediateField ℚ ℂ) [NumberField F]
    (a : (conjClosure F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs (conjClosure F)
        (fun φ ↦ a (complexConjRatEquiv.toAlgHom.comp (φ.comp (conjClosureEquiv F).toAlgHom))) =
      avgOverComplexEmbs (conjClosure F) a := by
  let e : (conjClosure F →ₐ[ℚ] ℂ) ≃ (conjClosure F →ₐ[ℚ] ℂ) :=
    { toFun φ := complexConjRatEquiv.toAlgHom.comp (φ.comp (conjClosureEquiv F).toAlgHom)
      invFun φ := complexConjRatEquiv.toAlgHom.comp (φ.comp (conjClosureEquiv F).toAlgHom)
      left_inv φ := AlgHom.ext fun x ↦ by
        change star (star (φ ⟨star (star x.1), _⟩)) = φ x
        simp
      right_inv φ := AlgHom.ext fun x ↦ by
        change star (star (φ ⟨star (star x.1), _⟩)) = φ x
        simp }
  rw [avgOverComplexEmbs, avgOverComplexEmbs]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-! ### Height of a family over a number field (archimedean mean over embeddings) -/

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

/-- **Height over a number field (`def:height`, roadmap §3.3, upgraded to archimedean mean over
embeddings for R9 / Stage-2 averaged Colmez).** The family `y`, with one complex number for each
pair `ι` of a prime `l` and an isomorphism `ℂ ≃+* ℚ̄_l`, has height at most `c`: there exist a
number field `F ⊆ ℂ`, a multiplier `H : ℂ` (`H ≠ 0`), a real `α`, embedding-indexed archimedean
bounds `a : (F →ₐ[ℚ] ℂ) → ℝ`, and finite-place bounds `h : FinPlace F → ℝ` such that
`‖σ H‖ ≤ exp (a (σ|_F))` for all `σ : ℂ ≃+* ℂ`, `avgOverComplexEmbs F a ≤ α`,
`‖ι.iso (H * y ι)‖ ≤ exp (h (ι.placeBelow F))` for all `ι`, and
`α + ∑ l ∈ T, avgOverPrimesAbove F l h ≤ c` for every finite set `T` of primes. -/
def HeightLe (c : ℝ) (y : PrimePadicIso → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (H : ℂ) (α : ℝ)
    (a : (F →ₐ[ℚ] ℂ) → ℝ) (h : FinPlace F → ℝ),
    H ≠ 0 ∧
    -- `log |σ H| ≤ a (σ|_F)` for all `σ`, with mean `⟨a⟩_∞ ≤ α`
    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
    avgOverComplexEmbs F a ≤ α ∧
    -- `log ‖ι (H y_ι)‖ ≤ h_{v(ι)}` for all `ι`
    (∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (h (ι.placeBelow F))) ∧
    -- `α + ∑ ⟨h⟩_l ≤ c`, for the sum over every finite set of primes
    ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, avgOverPrimesAbove F l h ≤ c

/-- The product formula for `ℚ`, in logarithms: `log |q| + ∑ log |q|_p = 0` (`log q` is `log |q|`
and `log 0 = 0`), the sum taken over the primes below any bound `M` that exceeds the absolute value
of the numerator of `q` and the denominator of `q`. -/
lemma log_product_formula {M : ℕ} {q : ℚ} (h_num_lt : q.num.natAbs < M) (h_den_lt : q.den < M) :
    log q + ∑ p ∈ range M with p.Prime, log (padicNorm p q) = 0 := by
  -- Factor the numerator and the denominator into primes and take logarithms; the term of `p`
  -- in `log |q|` is `v_p(q) * log p`, which cancels `log |q|_p = -v_p(q) * log p`.
  obtain rfl | hq := eq_or_ne q 0
  · simp
  have log_nat {n : ℕ} (hn : n ≠ 0) (hnM : n < M) :
      log n = ∑ p ∈ range M with p.Prime, padicValNat p n * log p := by
    conv_lhs => rw [← Nat.prod_pow_prime_multiplicity n hn M hnM]
    simp +contextual [log_prod, Nat.Prime.ne_zero, Nat.padicValNat_def, Nat.Prime.ne_one, hn]
  have log_q : log q = log q.num.natAbs - log q.den := by simp [q.cast_def, log_div, hq]
  have log_norm (p : ℕ) (hp : p.Prime) :
      log (padicNorm p q) = (padicValNat p q.den - padicValNat p q.num.natAbs) * log p := by
    simp [padicNorm.eq_zpow_of_ne_zero hq, padicValRat, padicValInt, Nat.padicValNat_def]
  rw [log_q, log_nat (by simpa using hq) h_num_lt, log_nat q.den_nz h_den_lt]
  rw [sum_congr rfl fun p hp ↦ log_norm p (mem_filter.1 hp).2]
  simp [sub_mul]

namespace HeightLe

/-! ### The calculus of heights -/

/-- Let `y`, `y'` be families of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`. If `y` has height at most `c ≤ c'`, and `y' ι` is `l`-adically no
larger than `y ι` under each `ι.iso`, then `y'` has height at most `c'`. -/
lemma mono (hy : HeightLe c y) (hc : c ≤ c')
    (h_le : ∀ ι : PrimePadicIso, ‖ι.iso (y' ι)‖ ≤ ‖ι.iso (y ι)‖) : HeightLe c' y' := by
  obtain ⟨F, hF, H, α, a, h, hH, ha, ha_mean, he, h_sum⟩ := hy
  refine ⟨F, hF, H, α, a, h, hH, ha, ha_mean, fun ι ↦ ?_, fun T hT ↦ (h_sum T hT).trans hc⟩
  calc ‖ι.iso (H * y' ι)‖ ≤ ‖ι.iso (H * y ι)‖ := by
        simpa only [map_mul, norm_mul] using mul_le_mul_of_nonneg_left (h_le ι) (norm_nonneg _)
    _ ≤ exp (h (ι.placeBelow F)) := he ι

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, of height at most `c ≤ c'`. Multiplying `y ι` by a rational power
`N ι ^ e ι` of a natural number `N ι` prime to `l` gives a family of height at most `c'`. -/
lemma rpow_mul (hy : HeightLe c y) (hc : c ≤ c') {N : PrimePadicIso → ℕ}
    (hN : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (N ι)) (e : PrimePadicIso → ℚ) :
    HeightLe c' fun ι : PrimePadicIso ↦ ((N ι : ℝ) ^ (e ι : ℝ) : ℝ) * y ι := by
  -- The positive integral power `(N ι ^ e ι) ^ (e ι).den` is an integral power of `N ι`, which is
  -- a unit at the prime of `ι`; so `N ι ^ e ι` has norm `1` under `ι.iso`.
  refine hy.mono hc fun ι ↦ ?_
  have h_exp : (e ι : ℝ) * (e ι).den = (e ι).num := mod_cast (e ι).mul_den_eq_num
  have h_pow : (((N ι : ℝ) ^ (e ι : ℝ) : ℝ) : ℂ) ^ (e ι).den = (N ι : ℂ) ^ (e ι).num := by
    simp [← Complex.ofReal_pow, ← rpow_mul_natCast, h_exp]
  have h_unit : ‖ι.iso ((N ι : ℝ) ^ (e ι : ℝ) : ℝ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (e ι).den_nz, ← norm_pow, ← map_pow, h_pow]
    simp [(hN ι).norm_natCast_eq_one]
  rw [map_mul, norm_mul, h_unit, one_mul]

/-- Abstract-number-field constructor for `HeightLe` with archimedean mean over embeddings: works
for ANY abstract number field `k` equipped with a complex embedding `emb : k →+* ℂ` (transporting
onto `emb.toRatAlgHom.fieldRange ⊆ ℂ` while preserving both `avgOverComplexEmbs` and
`avgOverPrimesAbove`). -/
lemma of_mul_mean_le_of_emb {k : Type} [Field k] [NumberField k] (emb : k →+* ℂ) {H : ℂ} {α : ℝ}
    {a : (k →ₐ[ℚ] ℂ) → ℝ} {e : FinPlace k → ℝ} (hH : H ≠ 0)
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp (a (σ.toRingHom.comp emb).toRatAlgHom))
    (ha_mean : avgOverComplexEmbsOf k a ≤ α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e (ι.placeBelowEmb emb)))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, avgOverPrimesAbove k l e ≤ c) :
    HeightLe c y := by
  let F : IntermediateField ℚ ℂ := emb.toRatAlgHom.fieldRange
  let eqv : k ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField emb.toRatAlgHom
  have : NumberField F := { to_finiteDimensional := eqv.toLinearEquiv.finiteDimensional }
  let aF : (F →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ a (ψ.comp eqv.toAlgHom)
  let eF : FinPlace F → ℝ := fun w ↦ e (FinPlace.comap eqv.toRingHom w)
  refine ⟨F, inferInstance, H, α, aF, eF, hH, fun σ ↦ ?_, ?_, fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · have h_comp : (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom.comp eqv.toAlgHom =
        (σ.toRingHom.comp emb).toRatAlgHom := AlgHom.ext fun x ↦ rfl
    simpa only [aF, h_comp] using ha σ
  · rw [avgOverComplexEmbs_eq_of, show avgOverComplexEmbsOf F aF = avgOverComplexEmbsOf k a from
      avgOverComplexEmbsOf_comap_hom eqv.toAlgHom a]
    exact ha_mean
  · have h_pl : FinPlace.comap eqv.toRingHom (ι.placeBelow F) = ι.placeBelowEmb emb := by
      rw [PrimePadicIso.placeBelow, PrimePadicIso.placeBelowEmb, ← placeOfEmb_comp]
      rfl
    simpa only [eF, h_pl] using he ι
  · have h_avg (l : ℕ) : avgOverPrimesAbove F l eF = avgOverPrimesAbove k l e :=
      avgOverPrimesAbove_comap eqv.toRingHom l e
    simpa only [h_avg] using h_sum T hT

/-- Place-indexed constructor with archimedean mean over embeddings of any number field `F ⊆ ℂ`
(R9 / Stage-2 averaged Colmez): if `H ≠ 0` has `‖σ H‖ ≤ exp (a (σ|_F))` for all `σ : ℂ ≃+* ℂ`,
`avgOverComplexEmbs F a ≤ α`, `‖ι.iso (H * y ι)‖ ≤ exp (e (ι.placeBelow F))` for all `ι`, and
`α + ∑ l ∈ T, avgOverPrimesAbove F l e ≤ c` for every finite set `T` of primes, then `HeightLe c y`. -/
lemma of_mul_mean_le_over (F : IntermediateField ℚ ℂ) [NumberField F] {H : ℂ} {α : ℝ}
    {a : (F →ₐ[ℚ] ℂ) → ℝ} {e : FinPlace F → ℝ} (hH : H ≠ 0)
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom))
    (ha_mean : avgOverComplexEmbs F a ≤ α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e (ι.placeBelow F)))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, avgOverPrimesAbove F l e ≤ c) :
    HeightLe c y :=
  of_mul_mean_le_of_emb F.val.toRingHom hH ha ha_mean he h_sum

/-- Place-indexed constructor over any number field `F ⊆ ℂ`: if `H ≠ 0` has `‖σ H‖ ≤ exp α` for
all `σ : ℂ ≃+* ℂ`, `‖ι.iso (H * y ι)‖ ≤ exp (e (ι.placeBelow F))` for all `ι`, and
`α + ∑ l ∈ T, avgOverPrimesAbove F l e ≤ c` for every finite set `T` of primes, then `HeightLe c y`.
The exponents `e v` may have any sign. -/
lemma of_mul_le_over (F : IntermediateField ℚ ℂ) [NumberField F] {H : ℂ} {α : ℝ}
    {e : FinPlace F → ℝ} (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e (ι.placeBelow F)))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, avgOverPrimesAbove F l e ≤ c) :
    HeightLe c y :=
  of_mul_mean_le_over F (a := fun _ ↦ α) hH hα (avgOverComplexEmbs_const F α).le he h_sum

/-- Place-indexed constructor with `H = 1, α = 0` over any number field `F ⊆ ℂ`. -/
lemma of_le_over (F : IntermediateField ℚ ℂ) [NumberField F] {e : FinPlace F → ℝ}
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, avgOverPrimesAbove F l e ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e (ι.placeBelow F))) : HeightLe c y :=
  of_mul_le_over F (α := 0) one_ne_zero (by simp) (by simpa using h_norm) (by simpa using h_sum)

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`. Suppose `H ≠ 0` has `|σ H| ≤ exp α` for all automorphisms `σ` of
`ℂ`, `H * y ι` has `l`-adic norm at most `exp (e l)` under each `ι.iso`, and `α + ∑ e l ≤ c` for the
sum over every finite set of primes. Then `y` has height at most `c`. The `e l` may have any
sign. -/
lemma of_mul_le {H : ℂ} {α : ℝ} {e : ℕ → ℝ} (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e ι.prime))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, e l ≤ c) : HeightLe c y := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  let f : FinPlace (⊥ : IntermediateField ℚ ℂ) → ℝ :=
    fun v ↦ e (Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ _)))
  refine of_mul_le_over (⊥ : IntermediateField ℚ ℂ) (e := f) hH hα (fun ι ↦ ?_) (fun T hT ↦ ?_)
  · have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    have h_eq : f (ι.placeBelow ⊥) = e ι.prime := by
      dsimp only [f]
      rw [PrimePadicIso.placeBelow, absNorm_comap_placeOfEmb]
    rw [h_eq]
    exact he ι
  · have h_avg (l : ℕ) (hl : l.Prime) :
        avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l f = e l := by
      have h_congr :
          avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l f =
            avgOverPrimesAbove (⊥ : IntermediateField ℚ ℂ) l (fun _ ↦ e l) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        dsimp only [f]
        rw [absNorm_comap_of_mem_finPlacesAbove hl hv]
      rw [h_congr, avgOverPrimesAbove_const _ hl]
    rw [sum_congr rfl fun l hl ↦ h_avg l (hT l hl)]
    exact h_sum T hT

/-- If reals `e l` have sum at most `c` over every finite set of primes, and `y ι` has `l`-adic norm
at most `exp (e l)` under `ι.iso` for every pair `ι` of a prime `l = ι.prime` and an isomorphism
`ι.iso : ℂ ≃+* ℚ̄_l`, then the family `y` has height at most `c`. -/
lemma of_le {e : ℕ → ℝ} (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe c y :=
  of_mul_le (α := 0) one_ne_zero (by simp) (by simpa using h_norm) (by simpa using h_sum)

/-- Abstract-number-field mean-over-embeddings `inv_const`: for any `[Field k] [NumberField k]`
with embedding `emb : k →+* ℂ`, if `H ≠ 0` has `‖σ H‖ ≤ exp (a (σ ∘ emb))` with
`avgOverComplexEmbs k a ≤ c`, then the constant family `H⁻¹` has height at most `c`. -/
lemma inv_const_mean_of_emb {k : Type} [Field k] [NumberField k] (emb : k →+* ℂ) {H : ℂ}
    {a : (k →ₐ[ℚ] ℂ) → ℝ} (hH : H ≠ 0)
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp (a (σ.toRingHom.comp emb).toRatAlgHom))
    (ha_mean : avgOverComplexEmbsOf k a ≤ c) :
    HeightLe c fun _ : PrimePadicIso ↦ H⁻¹ :=
  of_mul_mean_le_of_emb emb (α := c) (e := 0) hH ha ha_mean (by simp [hH])
    (fun T _ ↦ by simp [avgOverPrimesAbove])

/-- If `H ≠ 0` and `|σ H| ≤ exp c` for all automorphisms `σ` of `ℂ`, then the constant family `H⁻¹`,
indexed by the pairs `ι` of a prime `l` and an isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, has height at most
`c`. -/
lemma inv_const {H : ℂ} (hH : H ≠ 0) (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp c) :
    HeightLe c fun _ : PrimePadicIso ↦ H⁻¹ :=
  of_mul_le (e := 0) hH h_conj (by simp [hH]) (by simp)

/-- Let `y`, `y'` be families of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, of height at most `c` and `c'`; then the pointwise product
`y * y'` has height at most `c + c'`. -/
lemma mul (hy : HeightLe c y) (hy' : HeightLe c' y') : HeightLe (c + c') (y * y') := by
  obtain ⟨F₁, hF₁, H₁, α₁, a₁, h₁, hH₁, ha₁, ha₁_mean, he₁, h_sum₁⟩ := hy
  obtain ⟨F₂, hF₂, H₂, α₂, a₂, h₂, hH₂, ha₂, ha₂_mean, he₂, h_sum₂⟩ := hy'
  let F : IntermediateField ℚ ℂ := F₁ ⊔ F₂
  have : NumberField F := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F₁ F₂ }
  let a₁' : (F →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ a₁ (ψ.comp (IntermediateField.inclusion le_sup_left))
  let a₂' : (F →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ a₂ (ψ.comp (IntermediateField.inclusion le_sup_right))
  let e₁ : FinPlace F → ℝ := fun w ↦ h₁ (FinPlace.comap (IntermediateField.inclusion le_sup_left).toRingHom w)
  let e₂ : FinPlace F → ℝ := fun w ↦ h₂ (FinPlace.comap (IntermediateField.inclusion le_sup_right).toRingHom w)
  refine of_mul_mean_le_over F (H := H₁ * H₂) (α := α₁ + α₂) (a := a₁' + a₂') (e := e₁ + e₂)
    (mul_ne_zero hH₁ hH₂) (fun σ ↦ ?_) ?_ (fun ι ↦ ?_) (fun T hT ↦ ?_)
  · calc ‖σ (H₁ * H₂)‖ = ‖σ H₁‖ * ‖σ H₂‖ := by rw [map_mul, norm_mul]
      _ ≤ exp (a₁ (σ.toRingHom.comp F₁.val.toRingHom).toRatAlgHom) *
            exp (a₂ (σ.toRingHom.comp F₂.val.toRingHom).toRatAlgHom) :=
          mul_le_mul (ha₁ σ) (ha₂ σ) (norm_nonneg _) (exp_nonneg _)
      _ = exp ((a₁' + a₂') (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) := by
          rw [← exp_add, Pi.add_apply]; rfl
  · rw [avgOverComplexEmbs_add]
    dsimp only [a₁', a₂']
    rw [avgOverComplexEmbs_comap le_sup_left a₁, avgOverComplexEmbs_comap le_sup_right a₂]
    exact add_le_add ha₁_mean ha₂_mean
  · calc ‖ι.iso (H₁ * H₂ * (y * y') ι)‖ = ‖ι.iso (H₁ * y ι)‖ * ‖ι.iso (H₂ * y' ι)‖ := by
          rw [Pi.mul_apply, mul_mul_mul_comm, map_mul, norm_mul]
      _ ≤ exp (h₁ (ι.placeBelow F₁)) * exp (h₂ (ι.placeBelow F₂)) :=
          mul_le_mul (he₁ ι) (he₂ ι) (norm_nonneg _) (exp_nonneg _)
      _ = exp ((e₁ + e₂) (ι.placeBelow F)) := by
          rw [← exp_add, Pi.add_apply]
          have h1 : e₁ (ι.placeBelow F) = h₁ (ι.placeBelow F₁) :=
            congrArg h₁ (ι.comap_placeBelow (le_sup_left : F₁ ≤ F))
          have h2 : e₂ (ι.placeBelow F) = h₂ (ι.placeBelow F₂) :=
            congrArg h₂ (ι.comap_placeBelow (le_sup_right : F₂ ≤ F))
          rw [h1, h2]
  · simp only [avgOverPrimesAbove_add, e₁, e₂, avgOverPrimesAbove_comap, sum_add_distrib]
    linarith [h_sum₁ T hT, h_sum₂ T hT]

/-- Heights add in finite products: if each `y i`, a family indexed by the pairs `ι` of a prime `l`
and an isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, has height at most `c i`, then the pointwise product of the
`y i` has height at most the sum of the `c i`. -/
lemma prod {κ : Type*} {s : Finset κ} {c : κ → ℝ} {y : κ → PrimePadicIso → ℂ}
    (hy : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s, c i) (∏ i ∈ s, y i) := by
  induction s using cons_induction with
  | empty => exact of_le (e := 0) (by simp) (by simp)
  | cons i s hi ih =>
    simpa using (hy i (mem_cons_self i s)).mul (ih fun j hj ↦ hy j (mem_cons_of_mem hj))

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, of height at most `c`; then its pointwise power `y ^ n` has height
at most `n * c`. -/
lemma pow (hy : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  simpa using prod (s := range n) fun _ _ ↦ hy

private lemma norm_algebraMap_norm_le_complex {F L : IntermediateField ℚ ℂ} [NumberField F]
    [NumberField L] (hFL : F ≤ L) (HL : L) {α : ℝ} {a : (F →ₐ[ℚ] ℂ) → ℝ}
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ HL‖ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom))
    (ha_mean : avgOverComplexEmbs F a ≤ α) :
    ‖algebraMap ℚ ℂ (Algebra.norm ℚ HL)‖ ≤ exp (finrank ℚ L * α) := by
  have h_conj (σ : L →ₐ[ℚ] ℂ) :
      ‖σ HL‖ ≤ exp (a (σ.comp (IntermediateField.inclusion hFL))) := by
    obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* ℂ, ∀ x : L, ι x = σ x :=
      exists_ringEquiv_extend rfl L.val.toRingHom σ.toRingHom Subtype.val_injective σ.injective
    have h_comp : (ι.toRingHom.comp F.val.toRingHom).toRatAlgHom =
        σ.comp (IntermediateField.inclusion hFL) :=
      AlgHom.ext fun x ↦ hι (IntermediateField.inclusion hFL x)
    have h_eq : σ HL = ι HL := (hι HL).symm
    rw [h_eq, ← h_comp]
    exact ha ι
  have h_sum_le : ∑ σ : L →ₐ[ℚ] ℂ, a (σ.comp (IntermediateField.inclusion hFL)) ≤
      finrank ℚ L * α := by
    have hL_pos : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
    have h_avg : avgOverComplexEmbs L (fun σ ↦ a (σ.comp (IntermediateField.inclusion hFL))) ≤ α := by
      rwa [avgOverComplexEmbs_comap hFL a]
    exact (div_le_iff₀ hL_pos).1 h_avg |>.trans_eq (mul_comm _ _)
  calc ‖algebraMap ℚ ℂ (Algebra.norm ℚ HL)‖
      = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ HL‖ := by rw [norm_eq_prod_embeddings, norm_prod]
    _ ≤ ∏ σ : L →ₐ[ℚ] ℂ, exp (a (σ.comp (IntermediateField.inclusion hFL))) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ _ ↦ h_conj σ
    _ = exp (∑ σ : L →ₐ[ℚ] ℂ, a (σ.comp (IntermediateField.inclusion hFL))) := (exp_sum _ _).symm
    _ ≤ exp (finrank ℚ L * α) := exp_le_exp.2 h_sum_le

private lemma norm_iso_le_of_placeBelow {F : IntermediateField ℚ ℂ} [NumberField F] {H : ℂ}
    {h : FinPlace F → ℝ} (he : ∀ ι : PrimePadicIso, ‖ι.iso H‖ ≤ exp (h (ι.placeBelow F)))
    (l : ℕ) [hl : Fact l.Prime] (ι : ℂ ≃+* PadicAlgCl l) :
    ‖ι H‖ ≤ exp (h (placeOfEmb (ι.toRingHom.comp F.val.toRingHom))) :=
  he ⟨⟨l, hl.out⟩, ι⟩

private lemma norm_algebraMap_norm_le_padic {F L : IntermediateField ℚ ℂ} [NumberField F]
    [NumberField L] (hFL : F ≤ L) (HL : L) (l : ℕ) [hl : Fact l.Prime] {h : FinPlace F → ℝ}
    (h_padic : ∀ ι : ℂ ≃+* PadicAlgCl l,
      ‖ι (HL : ℂ)‖ ≤ exp (h (placeOfEmb (ι.toRingHom.comp F.val.toRingHom)))) :
    ‖algebraMap ℚ (PadicAlgCl l) (Algebra.norm ℚ HL)‖ ≤
      exp (finrank ℚ L * avgOverPrimesAbove F l h) := by
  have h_emb (ψ : L →ₐ[ℚ] PadicAlgCl l) :
      ‖ψ HL‖ ≤ exp (h (FinPlace.comap (IntermediateField.inclusion hFL).toRingHom
        (placeOfEmb ψ.toRingHom))) := by
    obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* PadicAlgCl l, ∀ a : L, ι a = ψ a :=
      exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl L.val.toRingHom ψ.toRingHom
        Subtype.val_injective ψ.injective
    have h_comp : ι.toRingHom.comp F.val.toRingHom =
        ψ.toRingHom.comp (IntermediateField.inclusion hFL).toRingHom :=
      RingHom.ext fun x ↦ hι (IntermediateField.inclusion hFL x)
    have h_place : placeOfEmb (ι.toRingHom.comp F.val.toRingHom) =
        FinPlace.comap (IntermediateField.inclusion hFL).toRingHom (placeOfEmb ψ.toRingHom) := by
      rw [h_comp, placeOfEmb_comp]
    have h_bound := h_padic ι
    rw [h_place] at h_bound
    have h_eq : ψ HL = ι HL := (hι HL).symm
    rw [h_eq]
    exact h_bound
  have h_sum_eq :
      ∑ ψ : L →ₐ[ℚ] PadicAlgCl l,
          h (FinPlace.comap (IntermediateField.inclusion hFL).toRingHom (placeOfEmb ψ.toRingHom)) =
        finrank ℚ L * avgOverPrimesAbove F l h := by
    rw [← avgOverPrimesAbove_comap (IntermediateField.inclusion hFL).toRingHom l h]
    exact sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove L (l := l)
      (fun w ↦ h (FinPlace.comap (IntermediateField.inclusion hFL).toRingHom w))
  calc ‖algebraMap ℚ (PadicAlgCl l) (Algebra.norm ℚ HL)‖
      = ∏ ψ : L →ₐ[ℚ] PadicAlgCl l, ‖ψ HL‖ := by rw [norm_eq_prod_embeddings, norm_prod]
    _ ≤ ∏ ψ : L →ₐ[ℚ] PadicAlgCl l,
          exp (h (FinPlace.comap (IntermediateField.inclusion hFL).toRingHom
            (placeOfEmb ψ.toRingHom))) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ψ _ ↦ h_emb ψ
    _ = exp (finrank ℚ L * avgOverPrimesAbove F l h) := by rw [← exp_sum, h_sum_eq]

private lemma nonneg_of_one_over {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (HL : L) (hH : HL ≠ 0) {α c : ℝ} {a : (F →ₐ[ℚ] ℂ) → ℝ} {h : FinPlace F → ℝ}
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ HL‖ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom))
    (ha_mean : avgOverComplexEmbs F a ≤ α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (HL : ℂ)‖ ≤ exp (h (ι.placeBelow F)))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, avgOverPrimesAbove F l h ≤ c) :
    0 ≤ c := by
  let q : ℚ := Algebra.norm ℚ HL
  let n : ℕ := finrank ℚ L
  have hq : q ≠ 0 := norm_ne_zero_iff.2 hH
  have h_inf : log q ≤ n * α := by
    rw [← log_abs, log_le_iff_le_exp (by simpa using hq)]
    have h1 := norm_algebraMap_norm_le_complex hFL HL ha ha_mean
    simpa [q, n] using h1
  have h_fin (l : ℕ) (hl : l.Prime) : log (padicNorm l q) ≤ n * avgOverPrimesAbove F l h := by
    have : Fact l.Prime := ⟨hl⟩
    rw [← Padic.eq_padicNorm, log_le_iff_le_exp (norm_pos_iff.2 (Rat.cast_ne_zero.2 hq)),
      ← PadicAlgCl.norm_extends]
    exact norm_algebraMap_norm_le_padic hFL HL l (norm_iso_le_of_placeBelow he l)
  let N : ℕ := q.num.natAbs + q.den + 1
  refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.2 (finrank_pos : 0 < n))
  calc 0 = log q + ∑ l ∈ range N with l.Prime, log (padicNorm l q) :=
      (log_product_formula (by omega) (by omega)).symm
    _ ≤ n * α + ∑ l ∈ range N with l.Prime, n * avgOverPrimesAbove F l h :=
      add_le_add h_inf (sum_le_sum fun l hl ↦ h_fin l (mem_filter.1 hl).2)
    _ = n * (α + ∑ l ∈ range N with l.Prime, avgOverPrimesAbove F l h) := by rw [mul_add, mul_sum]
    _ ≤ n * c := mul_le_mul_of_nonneg_left (h_sum _ fun l hl ↦ (mem_filter.1 hl).2) n.cast_nonneg

/-- **All-readings boundedness forces algebraicity (PR `#1401` `global-volume-consumer-audit.md` §4):**
if a complex number `H : ℂ` is bounded at every `l`-adic reading `ι : ℂ ≃+* PadicAlgCl l` by
`exp (h (placeOfEmb (ι|_F)))` for a number field `F ⊆ ℂ`, then `H` is algebraic over `ℚ`. -/
lemma isAlgebraic_of_placeBelow_le {F : IntermediateField ℚ ℂ} [NumberField F] {H : ℂ}
    {h : FinPlace F → ℝ} (l : ℕ) [Fact l.Prime]
    (h_padic : ∀ ι : ℂ ≃+* PadicAlgCl l,
      ‖ι H‖ ≤ exp (h (placeOfEmb (ι.toRingHom.comp F.val.toRingHom)))) : IsAlgebraic ℚ H := by
  have h_ne : (Finset.univ : Finset (F →ₐ[ℚ] PadicAlgCl l)).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, AlgHom.card ℚ F (PadicAlgCl l)]
    exact finrank_pos
  obtain ⟨φ₀, -, hφ₀⟩ := Finset.exists_max_image Finset.univ
    (fun φ : F →ₐ[ℚ] PadicAlgCl l ↦ h (placeOfEmb φ.toRingHom)) h_ne
  refine isAlgebraic_of_norm_complexToCp_le (ℓ := l) (c := exp (h (placeOfEmb φ₀.toRingHom)))
    fun ι ↦ ?_
  have h_norm : ‖complexToCp (p := l) ι H‖ = ‖ι H‖ := norm_algebraMap' ℂ_[l] (ι H)
  rw [h_norm]
  exact (h_padic ι).trans (exp_le_exp.2 (hφ₀ (ι.toRingHom.comp F.val.toRingHom).toRatAlgHom
    (Finset.mem_univ _)))

/-- **The product formula over a number field (`thm:productformula`, roadmap §3.3).** If the
constant family `1` has height at most `c`, then `0 ≤ c`. -/
lemma nonneg_of_one (h_one : HeightLe c 1) : 0 ≤ c := by
  obtain ⟨F, hF, H, α, a, h, hH, ha, ha_mean, he, h_sum⟩ := h_one
  have he' (ι : PrimePadicIso) : ‖ι.iso H‖ ≤ exp (h (ι.placeBelow F)) := by
    simpa using he ι
  have h_alg : IsAlgebraic ℚ H :=
    isAlgebraic_of_placeBelow_le 2 (norm_iso_le_of_placeBelow he' 2)
  let L : IntermediateField ℚ ℂ := F ⊔ ℚ⟮H⟯
  have : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional h_alg.isIntegral
  have : NumberField L := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F ℚ⟮H⟯ }
  let HL : L := ⟨H, (le_sup_right : ℚ⟮H⟯ ≤ L) (IntermediateField.mem_adjoin_simple_self ℚ H)⟩
  have hHL : HL ≠ 0 := fun h0 ↦ hH (congrArg Subtype.val h0)
  exact nonneg_of_one_over (le_sup_left : F ≤ L) HL hHL ha ha_mean he' h_sum

/-- Abstract-number-field mean-over-embeddings product-formula comparison: for any abstract number
field `k` with embedding `emb : k →+* ℂ`, if `z ≠ 0`, `HeightLe c (fun _ ↦ z)`, and
`‖σ z‖ ≤ exp (a (σ ∘ emb))` with `avgOverComplexEmbs k a ≤ c'`, then `-c ≤ c'`. -/
lemma neg_le_of_mean_norm_map_le_of_emb {k : Type} [Field k] [NumberField k] (emb : k →+* ℂ)
    {z : ℂ} {a : (k →ₐ[ℚ] ℂ) → ℝ} (h_height : HeightLe c fun _ : PrimePadicIso ↦ z) (hz : z ≠ 0)
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp (a (σ.toRingHom.comp emb).toRatAlgHom))
    (ha_mean : avgOverComplexEmbsOf k a ≤ c') : -c ≤ c' := by
  have h_one : HeightLe (c' + c) 1 := by
    simpa [Pi.mul_def, Pi.one_def, hz] using (inv_const_mean_of_emb emb hz ha ha_mean).mul h_height
  linarith [h_one.nonneg_of_one]

/-- Mean-over-embeddings product-formula comparison (R9 / Stage-2 averaged Colmez): if `z ≠ 0`,
the constant family `z` has height at most `c`, and `‖σ z‖ ≤ exp (a (σ|_F))` for all `σ : ℂ ≃+* ℂ`
with `avgOverComplexEmbs F a ≤ c'`, then `-c ≤ c'`. -/
lemma neg_le_of_mean_norm_map_le (F : IntermediateField ℚ ℂ) [NumberField F] {z : ℂ}
    {a : (F →ₐ[ℚ] ℂ) → ℝ} (h_height : HeightLe c fun _ : PrimePadicIso ↦ z) (hz : z ≠ 0)
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom))
    (ha_mean : avgOverComplexEmbs F a ≤ c') : -c ≤ c' :=
  neg_le_of_mean_norm_map_le_of_emb F.val.toRingHom h_height hz ha ha_mean

/-- A consequence of the product formula: if `z ≠ 0`, the constant family `z` has height at most
`c`, and `|σ z| ≤ exp c'` for all automorphisms `σ` of `ℂ`, then `-c ≤ c'`. -/
lemma neg_le_of_norm_map_le {z : ℂ} (h_height : HeightLe c fun _ : PrimePadicIso ↦ z) (hz : z ≠ 0)
    (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp c') : -c ≤ c' := by
  -- The product of the constant families `z⁻¹` and `z` is the constant family `1`.
  have h_one : HeightLe (c' + c) 1 := by
    simpa [Pi.mul_def, Pi.one_def, hz] using (inv_const hz h_conj).mul h_height
  linarith [h_one.nonneg_of_one]

end HeightLe

end New

end
