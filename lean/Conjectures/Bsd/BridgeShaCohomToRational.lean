import Mathlib
import Conjectures.Bsd.ClosureBridgeShaMega
import Conjectures.Bsd.PortShaClosureLiftsConjugate
import Conjectures.Bsd.PortShaCrossedConjugate
import Conjectures.Bsd.PortShaCrossedEvaluation
import Conjectures.Bsd.PortShaCrossedZero
import Conjectures.Bsd.PortShaQuotientCoboundaries
import Conjectures.Bsd.PortShaRestrictionCoboundary

/-!
Comparison for degree-one Tate–Shafarevich groups.
Based on the comparison in openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaCohomology.lean and ShaFiniteness/Comparator.lean.
Copyright 2026 The Formal Conjectures Authors. Portions of Mathlib copyright
2026 Edison Xie. Authors include Edison Xie and David Kurniadi Angdinata.
Licensed under Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modified to use six approved BSD lemmas, make the embedding-independent
restriction criterion explicit and work with the frozen Galois representation.
-/

noncomputable section

namespace LocalClassComparison

open Conjectures.Bsd CategoryTheory ContinuousCohomology Field

section One

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : TopRep ℤ G}

/-- Lift a class once and keep the same lift for every localization. -/
def representative (x : continuousCohomology 1 A) : cocycles A 1 :=
  ((PortShaQuotientCoboundaries A.homogeneousCochains).1 x).choose

theorem represents (x : continuousCohomology 1 A) :
    (π A 1).hom (representative x) = x :=
  ((PortShaQuotientCoboundaries A.homogeneousCochains).1 x).choose_spec

def crossed (x : continuousCohomology 1 A) : C(G, A) :=
  ((A.homogeneousCochains.iCycles 1).hom (representative x)).val 1

theorem law (x : continuousCohomology 1 A) (s t : G) :
    crossed x (s * t) = crossed x s + A.ρ s (crossed x t) :=
  PortShaCrossedEvaluation G A (representative x) s t

/-- Compare representatives without requiring an additive choice of lifts. -/
theorem eq_iff (x y : continuousCohomology 1 A) :
    x = y ↔ ∃ P : A, ∀ g, crossed x g - crossed y g = A.ρ g P - P := by
  have e : (π A 1).hom (representative x - representative y) = 0 ↔ x = y := by
    rw [map_sub, represents, represents, sub_eq_zero]
  refine e.symm.trans ((PortShaCrossedZero G A _).trans ?_)
  dsimp only [crossed]
  rw [map_sub]
  rfl

/-- Conjugating the restriction homomorphism and precomposing by any map
preserve local triviality, even for a differently chosen embedding. -/
theorem transfer {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {D : Type} (x : continuousCohomology 1 A) (φ : H →ₜ* G)
    (hx : (ContinuousCohomology.map φ (𝟙 _) (X := A) 1).hom x = 0)
    (r : D → G) (b : D → H) (τ : G) (comm : ∀ g, r g * τ = τ * φ (b g)) :
    ∃ Q : A, ∀ g, crossed x (r g) = A.ρ (r g) Q - Q := by
  obtain ⟨P, hp⟩ := PortShaRestrictionCoboundary G A H φ (representative x)
    (by rwa [represents])
  exact ⟨A.ρ τ P - crossed x τ, PortShaCrossedConjugate G A (crossed x) (law x)
    D r (fun g => φ (b g)) τ P comm (fun g => hp (b g))⟩

end One

section Embeddings

variable {K L M : Type} [Field K] [Field L] [Field M]

def prolong (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  let := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

theorem prolong_base (f : K →+* L) (x : K) :
    prolong f (algebraMap K _ x) = algebraMap L _ (f x) := by
  let := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

theorem prolong_map (f : K →+* L) (g : absoluteGaloisGroup L) (u : AlgebraicClosure K) :
    prolong f ((absoluteGaloisGroup.map f g).toAlgHom u) = g.toAlgHom (prolong f u) := by
  let := f.toAlgebra
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let := j.toAlgebra
  exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) u

theorem at_embedding {A : TopRep ℤ (absoluteGaloisGroup K)}
    (x : continuousCohomology 1 A) (f : K →+* L)
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map f) (𝟙 _) (X := A) 1).hom x = 0)
    (b : L →+* M) (j : AlgebraicClosure K →+* AlgebraicClosure M)
    (comm : ∀ u, j (algebraMap K _ u) = algebraMap M _ (b (f u)))
    (r : absoluteGaloisGroup M → absoluteGaloisGroup K)
    (act : ∀ g u, j ((r g).toAlgHom u) = g.toAlgHom (j u)) :
    ∃ Q : A, ∀ g, crossed x (r g) = A.ρ (r g) Q - Q := by
  obtain ⟨τ, eq⟩ := PortShaClosureLiftsConjugate K M j ((prolong b).comp (prolong f))
    (by intro u; rw [comm, RingHom.comp_apply, prolong_base, prolong_base])
  apply transfer x (absoluteGaloisGroup.map f) hx r (absoluteGaloisGroup.map b) τ
  intro g
  apply AlgEquiv.ext
  intro u
  apply j.injective
  change j ((r g).toAlgHom (τ.toAlgHom u)) =
    j (τ.toAlgHom ((absoluteGaloisGroup.map f (absoluteGaloisGroup.map b g)).toAlgHom u))
  rw [act, eq, eq, RingHom.comp_apply, RingHom.comp_apply, prolong_map, prolong_map]

end Embeddings

open NumberField IsDedekindDomain
open scoped Classical

/-- The discrete representation used in both frozen targets. -/
def geometric {K : Type} [Field K] (E : WeierstrassCurve.Affine K) :
    TopRep ℤ (absoluteGaloisGroup K) :=
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let act := fun σ : absoluteGaloisGroup K =>
    (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom :
        (E.baseChange (AlgebraicClosure K)).Point →+
        (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap,
      continuous_of_discreteTopology⟩ :
      (E.baseChange (AlgebraicClosure K)).Point →L[ℤ]
        (E.baseChange (AlgebraicClosure K)).Point)
  TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
    (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))

def localKernel {K : Type} [Field K] [NumberField K]
    (A : TopRep ℤ (absoluteGaloisGroup K)) : AddSubgroup (continuousCohomology 1 A) :=
  tateShafarevich (fun v : InfinitePlace K => v.Completion) A 1 ⊓
    tateShafarevich (fun v : HeightOneSpectrum (RingOfIntegers K) => v.adicCompletion K) A 1

section Rational

open Conjectures.Bsd.ShaSeedMainMega
variable (E : WeierstrassCurve.Affine ℚ)

def toCrossed (x : continuousCohomology 1 (geometric E)) : Galois.cocycles E ℚ Qbar := by
  have : DiscreteTopology (geometric E) := ⟨rfl⟩
  exact ⟨fun σ => crossed x σ, (IsLocallyConstant.iff_continuous (crossed x)).2
    (crossed x).continuous, law x⟩

/-- Injectivity already holds on the entire global H¹. -/
def globalEmbedding : continuousCohomology 1 (geometric E) ↪ Galois.H1 E ℚ Qbar where
  toFun x := QuotientAddGroup.mk (toCrossed E x)
  inj' := by
    intro x y he
    obtain ⟨P, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    exact (eq_iff x y).2 ⟨P, fun g =>
      congrArg (fun z : Galois.cocycles E ℚ Qbar => z.val g) hp.symm⟩

theorem vanishes {L M : Type} [Field L] [Algebra ℚ L] [Field M] [CharZero M]
    (x : continuousCohomology 1 (geometric E))
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map (algebraMap ℚ L))
       (𝟙 _) (X := geometric E) 1).hom x = 0) (b : L →+* M) :
    Galois.res E M (Galois.embedding M) (globalEmbedding E x) = 0 := by
  let j := Galois.embedding M
  have square : ∀ u : ℚ, j (algebraMap ℚ _ u) = algebraMap M _ (b (algebraMap ℚ L u)) :=
    DFunLike.congr_fun (Subsingleton.elim (j.toRingHom.comp (algebraMap ℚ Qbar))
      ((algebraMap M (AlgebraicClosure M)).comp (b.comp (algebraMap ℚ L))))
  obtain ⟨Q, hQ⟩ := at_embedding x _ hx b j.toRingHom square (Galois.resG M j)
    (Galois.resG_spec M j)
  change (QuotientAddGroup.mk (Galois.resZ E M j (toCrossed E x)) :
    Galois.LocalH1 E M) = 0
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨Galois.incl E j Q, ?_⟩
  refine (Galois.resZ_coboundary E M j Q).symm.trans ?_
  exact Subtype.ext (funext fun g => congrArg (Galois.incl E j) (hQ g).symm)

/-- Map the joint kernel into the classical rational group. The two changes
of completion are only used in this step. -/
def embedding : localKernel (geometric E) ↪ Sha E where
  toFun x := by
    refine ⟨globalEmbedding E x.val, ?_⟩
    apply AddMonoidHom.mem_ker.mpr
    apply Prod.ext
    · let v : InfinitePlace ℚ := default
      have trivial := (mem_tateShafarevich _ _ _ _).mp x.property.1 v
      exact vanishes E x.val trivial
        (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)).toRingHom
    · funext p
      let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
      have trivial := (mem_tateShafarevich _ _ _ _).mp x.property.2 v
      exact vanishes E x.val trivial
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv.toRingHom
  inj' := fun _ _ h => Subtype.ext ((globalEmbedding E).injective (congrArg Subtype.val h))

end Rational

end LocalClassComparison

theorem Conjectures.Bsd.BridgeShaCohomToRational : (Conjectures.Bsd.BridgeShaMega.CohomToRationalBridge) := by
  intro main E hE _
  have := main E hE
  exact Finite.of_injective (LocalClassComparison.embedding E)
    (LocalClassComparison.embedding E).injective
