import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Basic.UnivLE
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Faithful diagonal characters and the size of the test algebras

A diagnostic for the character-lattice step of the cocharacter apartment task, motivated
by @loveandbeepbrother's goldbach-proofs issue #16475. The first criterion works over any field. The second
retains the nonarchimedean hypotheses and allows both universes to vary independently.
-/

namespace CharacterTests

universe u v

/-- Every diagonal character family passing the indicated algebra tests spans the lattice. -/
def Detects (F : Type u) [Field F] : Prop :=
  ∀ (r n : ℕ) (χ : Fin n → Fin r → ℤ),
    (∀ (A : Type v) [CommRing A] [Algebra F A],
      Function.Injective (fun t : Fin r → Aˣ => fun i : Fin n => ∏ j, (t j) ^ (χ i j))) →
    Submodule.span ℤ (Set.range χ) = ⊤

private theorem lowerTest {F : Type u} [Field F] {r n : ℕ} {χ : Fin n → Fin r → ℤ}
    (h : ∀ (A : Type v) [CommRing A] [Algebra F A],
      Function.Injective (fun t : Fin r → Aˣ => fun i : Fin n => ∏ j, (t j) ^ (χ i j))) :
    ∀ (A : Type u) [CommRing A] [Algebra F A] [Small.{v} A],
      Function.Injective (fun t : Fin r → Aˣ => fun i : Fin n => ∏ j, (t j) ^ (χ i j)) := by
  intro A _ _ _ a b hEq
  let e := (Shrink.algEquiv.{v} F A).symm
  let φ : Aˣ →* (Shrink.{v} A)ˣ := Units.map e.toMonoidHom
  have hinj : Function.Injective φ := Units.map_injective e.injective
  have eab : (fun j => φ (a j)) = (fun j => φ (b j)) := by
    apply h (Shrink.{v} A)
    funext i
    have h' := congrArg φ (congrFun hEq i)
    simpa only [map_prod, map_zpow] using h'
  exact funext fun j => hinj (congrFun eab j)

/-- The group ring of the character lattice quotient detects every missing weight. -/
theorem detects_of_small (F : Type u) [Field F] [Small.{v} F] : Detects.{u, v} F := by
  classical
  intro r n χ h
  let S := Submodule.span ℤ (Set.range χ)
  let G := (Fin r → ℤ) ⧸ S
  have smallGroupRing : Small.{v} (AddMonoidAlgebra F G) :=
    small_of_injective (f := fun x : AddMonoidAlgebra F G => fun g => x.coeff g) fun _ _ h' =>
      AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => congrFun h' g)
  let ι : Multiplicative G →* (AddMonoidAlgebra F G)ˣ :=
    (AddMonoidAlgebra.of F G).toHomUnits
  have hi : Function.Injective ι := fun a b hh =>
    AddMonoidAlgebra.of_injective (R := F) (M := G) (congrArg Units.val hh)
  let e : Fin r → (Fin r → ℤ) := fun j => Pi.single j 1
  let T := fun j => ι (Multiplicative.ofAdd (S.mkQ (e j)))
  have ord (x : Fin r → ℤ) : ∑ j, x j • e j = x := by
    ext k
    simp [e, Finset.sum_apply, Pi.single_apply]
  have ev (x : Fin r → ℤ) : (∏ j, T j ^ (x j)) = ι (Multiplicative.ofAdd (S.mkQ x)) := by
    conv_rhs => rw [← ord x, map_sum, ofAdd_sum, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_smul, ofAdd_zsmul, map_zpow]
  have hT : T = fun _ => 1 := by
    apply lowerTest h (AddMonoidAlgebra F G)
    funext i
    change (∏ j, T j ^ (χ i j)) = _
    rw [ev]
    have hz : S.mkQ (χ i) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨i, rfl⟩)
    simp [hz]
  refine top_unique fun x _ => ?_
  have hx := (ev x).symm
  rw [hT] at hx
  have ex : ι (Multiplicative.ofAdd (S.mkQ x)) = ι 1 := by simpa using hx
  exact (Submodule.Quotient.mk_eq_zero S).mp (Multiplicative.ofAdd.injective (hi ex))
/-- If the test universe is too small, all available algebras are trivial.
The single zero weight already contradicts detection. -/
theorem small_of_detects (F : Type u) [Field F] (h : Detects.{u, v} F) : Small.{v} F := by
  classical
  by_contra hF
  have hspan := h 1 1 (fun _ _ => 0) (by
    intro A _ _
    have hA : Subsingleton A := by
      by_contra hnt
      let _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hnt
      exact hF (small_of_injective (algebraMap F A).injective)
    intro x y _
    exact Subsingleton.elim _ _)
  have hx : (fun _ : Fin 1 => (1 : ℤ)) ∈
      Submodule.span ℤ (Set.range (fun _ : Fin 1 => fun _ : Fin 1 => (0 : ℤ))) := by
    rw [hspan]
    exact Submodule.mem_top
  have hle : Submodule.span ℤ (Set.range (fun _ : Fin 1 => fun _ : Fin 1 => (0 : ℤ))) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.zero_mem _
  have hz : (fun _ : Fin 1 => (1 : ℤ)) = 0 := hle hx
  exact one_ne_zero (congrFun hz (0 : Fin 1))

/-- The exact size requirement for one fixed field, with no assumptions on its norm. -/
theorem field_criterion (F : Type u) [Field F] : Detects.{u, v} F ↔ Small.{v} F :=
  ⟨small_of_detects F, fun _ => detects_of_small F⟩

/-- The character-lattice implication from the apartment problem, at independent levels. -/
def CHStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F], Detects.{u, v} F

theorem sufficient [UnivLE.{u, v}] : CHStatement.{u, v} := by
  intro F _ _
  exact detects_of_small F

open scoped Valued

/-- The rational function field at infinity realizes arbitrarily many distinct constants. -/
theorem largeField (α : Type u) (hα : ¬ Small.{v} α) (K : Type u) [Field K] (f : α → K)
    (hf : Function.Injective f) : ¬ CHStatement.{u, v} := by
  classical
  intro h
  let _ : Valued (RatFunc K) (WithZero (Multiplicative ℤ)) := RatFunc.inftyValued K
  let _ : (RatFunc.inftyValuation K).RankOne := Classical.choice (by
    apply Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
    exact MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono)
  have hf' : Function.Injective (RatFunc.C (K := K) ∘ f) := RatFunc.C_injective.comp hf
  have hsmall := small_of_detects (RatFunc K) (h (RatFunc K))
  exact hα (small_of_injective hf')

theorem necessary (h : CHStatement.{u, v}) : UnivLE.{u, v} := by
  constructor
  intro α
  by_contra hα
  let R := MvPolynomial α ℚ
  let K := FractionRing R
  exact largeField α hα K (algebraMap R K ∘ MvPolynomial.X)
    ((IsFractionRing.injective R K).comp MvPolynomial.X_injective) h

/-- The exact requirement for the universal nonarchimedean statement. -/
theorem criterion : CHStatement.{u, v} ↔ UnivLE.{u, v} :=
  ⟨necessary, fun _ => sufficient⟩

theorem fails : ¬ CHStatement.{u + 1, u} :=
  fun h => not_small_type.{u, 0} ((necessary h).small (Type u))

theorem same_level : CHStatement.{u, u} := sufficient.{u, u}

end CharacterTests
