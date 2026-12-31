import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.CharacterTransfer
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Frobenius
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.LinearLifts
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Monodromy
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Parameters
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Satake
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Split
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Transfer
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Examples.TwoSigns
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Adjunction
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Bernstein
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.BinomialBound
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.CompactProjection
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Conductor
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.CosetSums
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Displacements
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.DivisionAction
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.DivisionBreaks
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.DivisionField
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Dyadic
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.DyadicCatalogue
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Euler
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Factors
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.FiberPolynomial
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Flags
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.GL2Labels
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.GL2Loci
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Generators
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeAverage
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeClassification
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeCorner
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeLinks
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeQuotient
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeReconstruction
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IndexValuation
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.InertiaIndex
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IntegerContinuity
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IntegralBreaks
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IntegralGeneration
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IntegralOrbit
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Interpolation
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LevelMaps
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LowerGroups
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LowerValues
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.MinimalTwists
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.PrimitiveDigit
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.PrimitiveTorsion
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.PrincipalLevel
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.RamificationAverage
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.RamificationSum
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Reciprocity
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.SimpleQuotient
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Smooth
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TorsionDistance
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TorsionOrbit
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TorsionOrders
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TowerProduct
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Twist
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Uniformizer
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.UnitLayers
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.WeilDeligne
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.WeilNorm
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.WeilQuotient

open LanglandsBCKit.LocalInterfaces

set_option maxHeartbeats 1600000 in
theorem Conjectures.Langlands.LocalRamificationHeckeThetaRelays :
    (
      ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
        let J := {K : OpenSubgroup G // IsCompact (K : Set G)}
        let C := fun K : J => Representation.ofMulAction ℂ G (G ⧸ K.val.toSubgroup)
        let d := fun K : J => (MonoidAlgebra.single (QuotientGroup.mk (1 : G)) 1 :
          MonoidAlgebra ℂ (G ⧸ K.val.toSubgroup))
        ∀ z : ∀ K : J, (C K).IntertwiningMap (C K),
        ((∀ K (a : (C K).IntertwiningMap (C K)), z K * a = a * z K) ∧
          ∀ K L : J, K.val ≤ L.val → ∀ f : (C K).IntertwiningMap (C L),
            f (d K) = d L → (z L).comp f = f.comp (z K)) ↔
        ∀ (K L : J) (f : (C K).IntertwiningMap (C L)), (z L).comp f = f.comp (z K)) ∧
    (
      ∀ (Γ W L : Type*) [Group Γ] [Group W] [Group L] (p : L →* W) (b : Γ →* W),
        let P := (CategoryTheory.Functor.whiskeringRight (CategoryTheory.SingleObj Γ)
          (CategoryTheory.SingleObj L) (CategoryTheory.SingleObj W)).obj p.toFunctor
        ∀ A B : P.Fiber b.toFunctor,
          Nonempty (CategoryTheory.Iso A B) ↔
          ∃ x : p.ker, ∀ g : Γ,
            x.val * (CategoryTheory.SingleObj.mapHom Γ L).symm A.val g =
              (CategoryTheory.SingleObj.mapHom Γ L).symm B.val g * x.val) ∧
    (
      ∀ (K L E : Type*) [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
        [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L]
        [FiniteDimensional K E] [IsGalois K E]
        [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
        [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
        [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
        [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation E)]
        [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)]
        (π : K) (x : ℕ → E) (d : ℕ),
        let q := Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation K).integer)
        let Q := Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation E).integer)
        let G := fun i : ℕ => {s : L ≃ₐ[K] L | ∀ y : L, ValuativeRel.valuation L y ≤ 1 →
          ValuativeRel.valuation L (s y - y) ≤ ValuativeRel.uniformizer L ^ (i+1)}
        ValuativeRel.valuation K π = ValuativeRel.uniformizer K →
        (∀ k ≤ d, x (k+1) = algebraMap K E π * x k + x k ^ q) →
        x d ≠ 0 → x (d+1) = 0 →
        IntermediateField.adjoin K (insert (x 0) {y : E | y ^ Q = y}) = ⊤ →
        ∀ i : ℕ, G (i+1) ⊂ G i →
          Nat.card (G 0) ∣ ∑ j ∈ Finset.range i, Nat.card (G (j+1))) ∧
    (
      ∀ (K E : Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
        [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
        [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
        [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation E)],
        ∃ z : (ValuativeRel.valuation E).integer,
          ValuativeRel.valuation E ((z : E) - (z : E) ^
            Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation E).integer)) =
            ValuativeRel.uniformizer E ∧
          Algebra.adjoin (ValuativeRel.valuation K).integer {z} = ⊤) ∧
    (
      ∀ (H X Y T : Type*) [Group H] (A : H →* Equiv.Perm X) (B : H →* Equiv.Perm Y)
        (f : X → T) (g : Y → T) (c : T → ℕ),
        let m := fun x => ∀ a, c (f x) ≤ c (f (A a x))
        let n := fun y => ∀ a, c (g y) ≤ c (g (B a y))
        (∀ x z, m x → m z → (∀ a, f (A a x) = f (A a z)) → x = z) →
        (∀ y w, n y → n w → (∀ a, g (B a y) = g (B a w)) → y = w) →
        (∀ x, m x → ∃ y, ∀ a, f (A a x) = g (B a y)) →
        (∀ y, n y → ∃ x, ∀ a, g (B a y) = f (A a x)) →
        ∃! e : X ≃ Y, (∀ x, f x = g (e x)) ∧ ∀ a x, e (A a x) = B a (e x)) ∧
    (
      ∀ (K L E : Type*) [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
        [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L]
        [FiniteDimensional K E] [IsGalois K E]
        [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
        [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
        [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
        [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation E)]
        [(ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation L)],
        ∃ (D : (E ≃ₐ[K] E) → ℕ) (d : (L ≃ₐ[K] L) → ℕ) (e : ℕ),
          D 1 = 0 ∧ d 1 = 0 ∧
          (∀ t, t ≠ 1 → ∀ n : ℕ, (∀ x : E, ValuativeRel.valuation E x ≤ 1 →
            ValuativeRel.valuation E (t x - x) ≤ ValuativeRel.uniformizer E ^ (n+1)) ↔ n < D t) ∧
          (∀ t, t ≠ 1 → ∀ n : ℕ, (∀ x : L, ValuativeRel.valuation L x ≤ 1 →
            ValuativeRel.valuation L (t x - x) ≤ ValuativeRel.uniformizer L ^ (n+1)) ↔ n < d t) ∧
          (∀ π : L, ValuativeRel.valuation L π = ValuativeRel.uniformizer L →
            ValuativeRel.valuation E (algebraMap L E π) = ValuativeRel.uniformizer E ^ e) ∧
          ∀ t : L ≃ₐ[K] L, t ≠ 1 →
            let _ := Fintype.ofFinite {g : E ≃ₐ[K] E // AlgEquiv.restrictNormalHom L g = t}
            (∑ i : {g : E ≃ₐ[K] E // AlgEquiv.restrictNormalHom L g = t}, D i.val) = e * d t) ∧
    (
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
        (∃ U : OpenSubgroup G, IsCompact (U : Set G)) →
        let B : CategoryTheory.ObjectProperty (Rep.{0} ℂ G) := fun X =>
          (∀ x : X.V, ∃ U : OpenSubgroup G, ∀ g ∈ U, X.ρ g x = x) ∧
          Representation.IsIrreducible X.ρ
        let X := Quotient (CategoryTheory.isIsomorphicSetoid B.FullSubcategory)
        let J := {K : OpenSubgroup G // IsCompact (K : Set G)}
        let C := fun K : J => Representation.ofMulAction ℂ G (G ⧸ K.val.toSubgroup)
        let H := fun K => (C K).IntertwiningMap (C K)
        let T := Σ K : J, {S : Ideal (H K)ᵐᵒᵖ // IsCoatom S}
        ∃ p : T → X, Function.Surjective p ∧ ∀ x y : T,
          p x = p y ↔ ∃ a : (C x.1).IntertwiningMap (C y.1),
            (∃ b : (C y.1).IntertwiningMap (C x.1), MulOpposite.op (a.comp b) ∉ y.2.val) ∧
            ∀ t : H x.1, MulOpposite.op t ∈ x.2.val →
              ∀ b : (C y.1).IntertwiningMap (C x.1), MulOpposite.op (a.comp (t.comp b)) ∈ y.2.val) ∧
    (
      ∀ (K E : Type*) [Field K] [Field E] [Algebra K E] [ValuativeRel E]
        [TopologicalSpace E] [IsNonarchimedeanLocalField E] (s : E ≃ₐ[K] E) (x : E),
        ValuativeRel.valuation E x = ValuativeRel.uniformizer E →
        (∀ z : E, ValuativeRel.valuation E z ≤ 1 →
          ValuativeRel.valuation E (s z - z) ≤ ValuativeRel.uniformizer E) →
        ∀ i : ℕ, (∀ y : E, ValuativeRel.valuation E y ≤ 1 →
          ValuativeRel.valuation E (s y - y) ≤ ValuativeRel.uniformizer E ^ (i+1)) ↔
          ValuativeRel.valuation E (s x - x) ≤ ValuativeRel.uniformizer E ^ (i+1)) ∧
    (
      ∀ (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
        [IsNonarchimedeanLocalField K] (k : ℕ) (H U : Subgroup Kˣ),
        (∀ x : Kˣ, x ∈ U ↔ ValuativeRel.valuation K (x : K) = 1) →
        (∀ x : Kˣ, x ∈ H ↔ ValuativeRel.valuation K (x : K) = 1 ∧
          ValuativeRel.valuation K ((x : K) - 1) ≤ ValuativeRel.uniformizer K ^ (k + 1)) →
        let q := Nat.card (IsLocalRing.ResidueField (ValuativeRel.valuation K).integer)
        H.relIndex U = q ^ (k + 1) - q ^ k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ _ J C d z
    constructor
    · rintro ⟨central,compatible⟩
      exact (LanglandsBCLocal.Coset.Hecke.coherentIff z).mp
        ⟨central,fun K L le => compatible K L le _ (LanglandsBCLocal.Coset.transitionDelta le)⟩
    · intro h
      exact ⟨fun K a => h K K a,fun K L _ f _ => h K L f⟩
  · intro Γ W L _ _ _ p b P A B
    exact Iff.trans (show Nonempty (CategoryTheory.Iso A B) ↔
      LanglandsBCLocal.Parameters.label A = LanglandsBCLocal.Parameters.label B from
      ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩)
      (LanglandsBCLocal.Parameters.labelEq A B)
  · intro K L E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π x d
      q Q G hπ step last done gen i hi
    have c : LanglandsBCLocal.Local.DivisionField π x d := ⟨⟨hπ,step,last,done⟩,gen⟩
    exact LanglandsBCLocal.Local.DivisionField.breaks (L := L) c i hi
  · intro K E _ _ _ _ _ _ _ _ _ _ _ _
    exact LanglandsBCLocal.Local.Tower.monogenic (K := K) (E := E)
  · intro H X Y T _ A B f g c m n l r h k
    apply LanglandsBCLocal.Orbit.correspondence (c := c)
    · exact fun x z hx hz e => l x z hx hz (congrFun e)
    · exact fun y w hy hw e => r y w hy hw (congrFun e)
    · exact fun x hx => (h x hx).imp (fun _ e => funext e)
    · exact fun y hy => (k y hy).imp (fun _ e => funext e)
  · intro K L E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    let _ := LanglandsBCLocal.Local.Tower.intermediate (K := K) (L := L) (E := E)
    obtain ⟨D,h1,hD⟩ := LanglandsBCLocal.Local.Tower.lengths (K := K) (E := E)
    obtain ⟨d,h2,hd⟩ := LanglandsBCLocal.Local.Tower.lengths (K := K) (E := L)
    exact ⟨D,d,(IsLocalRing.maximalIdeal (ValuativeRel.valuation E).integer).ramificationIdx
      (ValuativeRel.valuation L).integer,h1,h2,hD,hd,
      fun _ h => LanglandsBCLocal.Local.Tower.indexValuation h,
      LanglandsBCLocal.Local.Tower.sumOverLifts hD hd⟩
  · intro G _ _ _ h B X J C H T
    obtain ⟨U,hU⟩ := h
    have c : Nonempty (LanglandsBCLocal.Coset.Level G) := ⟨⟨U,hU⟩⟩
    exact ⟨LanglandsBCLocal.Coset.Hecke.realize,LanglandsBCLocal.Coset.Hecke.spectrumSurjective c,
      fun x y => (LanglandsBCLocal.Coset.Hecke.sameClass x y).symm⟩
  · intro K E _ _ _ _ _ _ s x hx h i
    exact LanglandsBCLocal.Local.uniformizerTest (s := s) hx h i
  · intro K _ _ _ _ k H U hu hh
    have hU : U = LanglandsBCLocal.Local.unitLayer K 0 :=
      SetLike.ext (fun x => (hu x).trans (LanglandsBCLocal.Local.memUnitZero K x).symm)
    have hH : H = LanglandsBCLocal.Local.unitLayer K (k+1) := SetLike.ext hh
    rw [hH,hU]
    exact LanglandsBCLocal.Local.unitLayerIndex K k
