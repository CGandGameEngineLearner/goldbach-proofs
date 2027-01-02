import Conjectures.LanglandsBridges.V4FunIntrinsicAutomorphicTensorFactor
import Conjectures.LanglandsBridges.V4CuspFiniteSphericalBoundaryCutoff

open Conjectures.LanglandsBridges
namespace LiuSpherical
set_option maxHeartbeats 1600000

/-- Conditional assembly. Only the good-place double cosets are indexed as tests.
The finite witness, boundary comparison and reduction hypotheses remain inputs. -/
theorem cuspFactors :
  (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set I),
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let reps := fun (i : I) (h : G i) (n : ℕ) (g : Fin n → G i) =>
      (∀ a, a ∈ DoubleCoset.doubleCoset h (K i) (K i) ↔ ∃ j, (g j)⁻¹ * a ∈ K i) ∧
      ∀ j k, (g j)⁻¹ * g k ∈ K i → j = k

    let J := (i : U) × G i.val
    ∀ (P : Type) [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
      [MeasurableSpace A] [BorelSpace A] [PartialOrder P] [Finite P]
      (Δ D : Subgroup A) [DiscreteTopology Δ]
      (m : MeasureTheory.Measure A) [MeasureTheory.Measure.IsHaarMeasure m]
      [MeasureTheory.Measure.IsMulRightInvariant m]
      (Y : P → Type) [∀ p, TopologicalSpace (Y p)] [∀ p, CompactSpace (Y p)]
      [∀ p, MeasurableSpace (Y p)] [∀ p, BorelSpace (Y p)]
      (μ : ∀ p, MeasureTheory.Measure (Y p)) [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
      (u : ∀ p, Y p → A) (B : Finset A)
      (n : J → ℕ) (g : ∀ j : J, Fin (n j) → G j.1.val) (z : ∀ i, G i → ℂ)
      (T : J → Module.End ℂ (A → ℂ))
      (R W : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)]
      [∀ p, Algebra.FiniteType ℂ (R p)] [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
      (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (W p)) (b : ∀ p, J → R p)
      (ct : ∀ p, (A → ℂ) →ₗ[ℂ] W p),
    let c := fun j : J => z j.1.val j.2
    let a := fun (j : J) (l : Fin (n j)) => loc j.1.val (g j l)
    let tr := fun g (f : A → ℂ) x => f (x*g)
    let cyc := fun f => Submodule.span ℂ (Set.range (fun g => tr g f))
    let base := fun f : A → ℂ => (∀ δ ∈ Δ, ∀ x, f (δ*x) = f x) ∧
      ∀ k ∈ D, tr k f = f
    let small := fun x : A => ∃ δ ∈ Δ, ∃ z ∈ B, ∃ k ∈ D, x = δ*z*k
    let vanish := fun (p : P) (f : A → ℂ) => ∀ x : A,
      MeasureTheory.Integrable (fun y => f (u p y*x)) (μ p) ∧
      (∫ y, f (u p y*x) ∂(μ p)) = 0
    let lower := fun p f => ∀ q : P, q < p → ct q f = 0
    let hit := fun (f : A → ℂ) (i : J) =>
      ∃ e : ℕ, 0 < e ∧ ((T i - c i • (1 : Module.End ℂ (A → ℂ))) ^ e) f = 0
    IsOpen (D : Set A) → IsCompact (D : Set A) → (∀ p, Continuous (u p)) →
    (∀ x, ¬ small x → ∃ p, ∀ y : Y p, ∃ δ ∈ Δ, ∃ k ∈ D, u p y*x = δ*x*k) →
    (∀ i f, T i f = ∑ j, tr (a i j) f) →
    (∀ i f, base f → base (T i f) ∧ ∀ j, T i (T j f) = T j (T i f)) →
    (∀ p f, base f → (ct p f = 0 ↔ vanish p f)) →
    (∀ p i f, base f → lower p f →
      lower p (T i f) ∧ ct p (T i f) = act p (b p i) (ct p f)) →
    (∀ p, ∀ χ : R p →ₐ[ℂ] ℂ, ∃ i, χ (b p i) ≠ c i) →
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ D) →
    (∀ j : J, reps j.1.val j.2 (n j) (g j)) →
    (∀ S : Finset J, ∃ f : A → ℂ, base f ∧ f ≠ 0 ∧ ∀ i ∈ S, hit f i) →
    let part := fun (i : I) f => Submodule.span ℂ (Set.range fun a : G i => tr (loc i a) f)
    let rest := fun (i : I) f => Submodule.span ℂ (Set.range fun a : {a : A // a i = 1} => tr a.val f)
    let fixed := fun (i : I) f => ∀ k ∈ K i, tr (loc i k) f = f
    ∃ f : A → ℂ, f ≠ 0 ∧ base f ∧ (∀ j, T j f = c j • f) ∧
    (∀ y ∈ cyc f, (∀ δ ∈ Δ, ∀ x, y (δ*x) = y x) ∧
      IsLocallyConstant (fun g => tr g y) ∧ (∀ p, vanish p y) ∧ (y ≠ 0 → cyc y = cyc f)) ∧
    (∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → tr a f = f) ∧
    ∀ i ∈ U,
      (∀ y ∈ part i f, y ≠ 0 → part i y = part i f) ∧
      (∀ y ∈ rest i f, y ≠ 0 → rest i y = rest i f) ∧
      (∀ y ∈ part i f, fixed i y ↔ ∃ z : ℂ, y = z • f) ∧
      (∀ y, y ∈ rest i f ↔ (y ∈ cyc f ∧ fixed i y)) ∧
      (∀ h n g, reps i h n g → ∀ y ∈ cyc f, fixed i y →
        (∑ j, tr (loc i (g j)) y) = z i h • y) ∧
      ∃ e : TensorProduct ℂ ↥(part i f) ↥(rest i f) ≃ₗ[ℂ] ↥(cyc f),
        ∀ (g : G i) (b : A), b i = 1 → ∀ (x : part i f) (y : rest i f),
          x.val = tr (loc i g) f → y.val = tr b f →
          (e (TensorProduct.tmul ℂ x y)).val = tr (loc i g * b) f) := by
  classical
  intro I G _ _ _ _ K U A loc reps J P _ _ _ _ _ _ _ _ Δ D _ m _ _ Y _ _ _ _ μ _ u B n g z T R W _ _ _ _ _ act b ct
    c a tr cyc base small vanish lower hit op cp cu outside tf st cz transport exclude koc level rep witness
  obtain ⟨S,cutoff⟩ := V4CuspFiniteSphericalBoundaryCutoff A J P Δ D m Y μ u B n a
    (fun _ _ => 1) c T R W act b ct op cp cu outside (by simpa using tf) st cz transport exclude
  obtain ⟨v,hv,nv,test⟩ := witness S
  obtain ⟨f,_,nf,bf,eig,irr⟩ := (cutoff v hv test).2.2.2 nv
  refine ⟨f,nf,bf,eig,irr,?_⟩
  apply V4FunIntrinsicAutomorphicTensorFactor I G K U f z koc nf
    (fun y hy => ⟨(irr y hy).2.1,(irr y hy).2.2.2⟩)
    (fun i hi k hk => bf.2 _ (level i hi k hk))
  intro i hi h
  let j : J := ⟨⟨i,hi⟩,h⟩
  exact ⟨n j,g j,rep j,(tf j f).symm.trans (eig j)⟩

#print axioms cuspFactors
end LiuSpherical
