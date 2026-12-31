import Conjectures.LanglandsBridges.Assembly.WeylChamber
import Conjectures.LanglandsBridges.BridgeV1UnfoldedWeylConstantTerm
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 5200000
theorem unfoldChamber : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      ∀ (D : Type) (δ : D → ↥Γ),
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) →

      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →
      ℓ ≠ 0 → (∀ v : V, v ≠ 0 → Submodule.span ℂ (Set.range (fun p => τ p v)) = ⊤) →
      ∀ (v : V), v ≠ 0 → (∀ p : ↥P, p.val ∈ L → h p = 1 ∧ τ p v = v) →
      ∀ (Z U : Type) [MeasurableSpace U] [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]
        (μ : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure μ]
        (u : U → G) (o : D) (b : ℕ) (tag : D → Option (Fin b)) (z : Z → G)
        (mu : Ω → Z → ℂ) (nu : Ω → Fin b → Z → ℂ)
        (c : Fin b → Z → ℝ) (θ : Fin b → Z → D × U → D × U),
      let X := Σ x : Ω, {f : G → V // sectionAt x f}
      let F := fun x : X => fun g => ℓ (x.2.val g)
      let m := (MeasureTheory.Measure.count : MeasureTheory.Measure D).prod μ
      let mass := fun i => m.restrict {p | tag p.1 = some i}
      let term := fun x g (p : D × U) => F x ((δ p.1).val * (u p.2 * g))
      tag o = none →
      (∀ x g t, term x g (o,t) = F x g) →
      (∀ x g, MeasureTheory.Integrable (term x g) m) →
      (∀ x g, (∫ p, (if tag p.1 = none ∧ p.1 ≠ o then term x g p else 0) ∂m) = 0) →
      (∀ x a g, F x (z a * g) = mu x.1 a * F x g) →
      (∀ i a, 0 < c i a) →
      (∀ i a, Measurable (θ i a) ∧ MeasureTheory.Measure.map (θ i a) (mass i) = ENNReal.ofReal (c i a) • mass i) →
      (∀ i a x g, ∀ᵐ p ∂(mass i),
        term x (z a * g) p = nu x.1 i a * term x g (θ i a p)) →
      (∀ i, ∃ (a : Z) (m n : Fin N → ℤ) (c₀ k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c₀ : ℂ))) ∧
          (c i a : ℂ) * nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ)))) →
      ∃ U : Set (Fin N → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧
        ∃ ev' : U → O →ₐ[ℂ] ℂ,
        let sec := fun (x : U) (f : G → V) =>
          (∀ p : ↥P, ∀ a, f (p.val * a) = (ev' x (mon p) / pt (mon p)) • τ p (f a)) ∧
          ∀ a, ∀ k ∈ L, f (a*k) = f a
        (∀ x f, sec x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) ∧
        (∀ x f, sec x f → (∀ a, HasSum (fun i => ℓ (f ((δ i).val * a))) 0) → f = 0) ∧
        (∀ x, ∃ f, f 1 = v ∧ sec x f ∧ ∃ g, (∑' i, ℓ (f ((δ i).val * g))) ≠ 0) ∧
        (∀ (x : U) (j : Fin N), x.val j ≠ 0) ∧
        (∀ (x : U) (v : Fin N → ℤ) (a : ℂ),
          ev' x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j)) := by
  classical
  intro G V _ _ _ _ _ _ P L Γ τ ℓ N Ω O _ _ _ e ev pt h mon sectionAt D δ hsum
    ho hn h0 hev hℓ hir v nv lev Z U _ _ _ _ μ _ u o b tag z mu nu c θ X F m mass term
    ht iden int bad main pos push move ex
  obtain ⟨ct,w,_,hw,_,eig,_⟩ := BridgeV1UnfoldedWeylConstantTerm G U D X Z μ u
    (fun i => (δ i).val) o b tag z F (fun x => mu x.1) (fun x => nu x.1) c θ
    ht iden int bad main pos push move
  refine weylChamber G V P L Γ τ ℓ N Ω O e ev pt h D δ hsum ho hn h0 hev hℓ hir v nv lev
    Z z ct b mu (fun x i a => (c i a : ℂ) * nu x i a) ?_ ?_ ex
  · exact fun x f hf => main ⟨x,f,hf⟩
  intro x f hf
  let y : X := ⟨x,f,hf⟩
  exact ⟨w y,hw y,eig y⟩
#print axioms unfoldChamber
end V1Assembly
