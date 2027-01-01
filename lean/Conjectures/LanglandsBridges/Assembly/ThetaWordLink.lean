import Conjectures.LanglandsBridges.Assembly.WhittakerWords
import Conjectures.LanglandsBridges.V4ThetaRestrictedSlicesToWhittakerWords

namespace LiuCuspLink
open MeasureTheory AdjointSatake LiuAssembly Conjectures.LanglandsBridges
attribute [local instance] quotientMeasurable
set_option maxHeartbeats 3000000

/-- v4 Proposition 6.6, Claim 6.7 to Step 4. One and the same functional
is used in the unfolding formula and the compact quotient pairing. -/
theorem thetaWordLink {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ K : Subgroup G) (ho : IsOpen (K : Set G)) (d : Period Γ) (g : G)
    (weight : PeriodDomain Γ d.N → ℂ) (hw : Integrable weight d.μ) : (by
  classical
  exact
    let M := Orbit Γ K → ℂ
    ∀ (I A : Type) [TopologicalSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
      (U : Set I)
      (X : I → Type) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
      (Y : I → Type) [∀ i, MeasurableSpace (Y i)]
      (μ : MeasureTheory.Measure A) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
      (ν : ∀ i, MeasureTheory.Measure (X i)) [∀ i, MeasureTheory.SigmaFinite (ν i)]
      (τ : ∀ i, MeasureTheory.Measure (Y i)) [∀ i, MeasureTheory.SigmaFinite (τ i)]
      (coord : ∀ i, A → X i) (C : ∀ i, Set (X i)) (split : ∀ i, A ≃ᵐ X i × Y i)
      (H : I → Type) [∀ i, Monoid (H i)] (χ : ∀ i, H i →* ℂ)
      (κ : ∀ i, H i → X i → ℂ) (W : A → ℂ) (w c : ℂ)
      (Θ : (∀ i, H i) → M) (L : M →ₗ[ℂ] ℂ) (T : ∀ i, H i →* Module.End ℂ M),
    let box := fun (D : ∀ i, Set (X i)) => {x : A | ∀ i, coord i x ∈ D i}
    let support := fun h : (∀ i, H i) => {i | h i ≠ 1}
    let good := fun h => (support h).Finite ∧ support h ⊆ U
    let addAt := fun (h : ∀ i, H i) (i : I) (a : H i) => Function.update h i (a * h i)
    let kernel := fun (s : Finset I) (h : ∀ i, H i) (x : A) =>
      if ∀ i ∉ s, coord i x ∈ C i then W x * ∏ i ∈ s, κ i (h i) (coord i x) else 0
    let sites := Σ i : U, H i.val
    let op := fun u : sites => T u.1.val u.2
    let val := fun u : sites => χ u.1.val u.2
    (∀ h, L h = ∫ x, weight x * h (periodClass Γ K d.N g x) ∂d.μ) →
    (∀ i, Continuous (coord i)) → (∀ x : A, {i | coord i x ∉ C i}.Finite) →
    (∀ i, IsCompact (C i) ∧ IsOpen (C i)) →
    (∀ D : ∀ i, Set (X i), (∀ i, IsCompact (D i)) → {i | D i ≠ C i}.Finite → IsCompact (box D)) →
    μ (box C) ≠ 0 → Continuous W → w ≠ 0 → c ≠ 0 → (∀ x ∈ box C, W x = w) →
    (∀ i a, Continuous (κ i a) ∧ HasCompactSupport (κ i a)) →
    (∀ i, κ i 1 = (C i).indicator (fun _ => (1 : ℂ))) →
    (∀ i ∈ U, MeasureTheory.MeasurePreserving (split i) μ ((ν i).prod (τ i))) →
    (∀ i ∈ U, ∀ x y, coord i ((split i).symm (x,y)) = x) →
    (∀ i ∈ U, ∀ j, j ≠ i → ∀ x x' y, coord j ((split i).symm (x,y)) = coord j ((split i).symm (x',y))) →
    (∀ i ∈ U, ∀ a : H i, ∀ᵐ y ∂(τ i),
      (∫ x, W ((split i).symm (x,y)) * κ i a x ∂(ν i)) =
        χ i a * (∫ x, W ((split i).symm (x,y)) * κ i 1 x ∂(ν i))) →
    (∀ h, ∀ hh : good h, L (Θ h) = c * ∫ x, kernel hh.1.toFinset h x ∂μ) →
    (∀ i ∈ U, ∀ (a : H i) h, good h → T i a (Θ h) = Θ (addAt h i a)) →
    ∀ [Module (MvPolynomial sites ℂ) (Orbit Γ K →₀ ℂ)]
      [IsScalarTower ℂ (MvPolynomial sites ℂ) (Orbit Γ K →₀ ℂ)]
      [Module.Finite (MvPolynomial sites ℂ) (Orbit Γ K →₀ ℂ)],
    (∀ i h b, evaluate (op i h) b = evaluate h ((MvPolynomial.X i : MvPolynomial sites ℂ) • b)) →
    ∃ h : M, h ≠ 0 ∧ ∀ i, op i h = val i • h) := by
  classical
  intro M I A _ _ _ _ U X _ _ _ _ Y _ μ _ ν _ τ _ coord C split H _ χ κ W w c Θ L T box support good addAt kernel sites op val pairing
    coordC tail compact boxCompact positive cont nw nc base smooth unit splitMeasure proj off slices unfoldTheta update _ _ _ transposed
  obtain ⟨_,nonzero,mom,_⟩ := V4ThetaRestrictedSlicesToWhittakerWords I A M U X Y μ ν τ coord C split H χ κ W w c Θ L T
    coordC tail compact boxCompact positive cont nw nc base smooth unit splitMeasure proj off slices unfoldTheta update
  exact fromWhittakerWords Γ K ho d g weight hw val (Θ 1) op transposed
    (by rw [← pairing]; exact nonzero) (fun s => by rw [← pairing,← pairing]; exact mom s)

#print axioms thetaWordLink
end LiuCuspLink
