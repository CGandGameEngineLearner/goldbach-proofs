import Conjectures.LanglandsBridges.Assembly.DiscardedIntegral
namespace V1Assembly.TraceRoute
open MeasureTheory
def OrbitVanishing {G H V T : Type} [Group G] [Group H] [MeasurableSpace T] {N : ℕ}
    (P : Subgroup G) (q : ↥P →* H) (h : ↥P →* Multiplicative (Fin N → ℤ))
    (W : V → H → ℂ) (B : Set T) (m : Measure T) (r : T → G) : Prop :=
  MeasurableSet B → ∀ (f : G → V) (b : ↥P →* ℂˣ),
    (∀ p, h p = 1 → b p = 1) →
    (∀ p : ↥P, ∀ g a, W (f (p.val*g)) a = (b p : ℂ) * W (f g) (a * q p)) →
    ∀ g : G, Integrable (fun t => W (f (r t * g)) 1) m →
    (∫ t, B.indicator (fun s => W (f (r s * g)) 1) t ∂m) = 0

set_option maxHeartbeats 3600000
variable {N G D M V : Type} [Group N] [Group G] [Group M] {P Γ : Subgroup G}
    [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {Λ : Subgroup N} [Countable (↥Λ)] {e : N →* G} {δ : D → ↥Γ}
    {q : ↥P →* M} {n : ℕ} {h : ↥P →* Multiplicative (Fin n → ℤ)}
    {W : V → M → ℂ}

theorem sumDiscarded (S : Set D) (I : Set D)
    (part : ∀ d, d ∈ S ↔ ∃ i : I, d ∈ rationalCell P Λ e δ (δ i.val))
    (dis : ∀ i j : I, ∀ d, d ∈ rationalCell P Λ e δ (δ i.val) →
      d ∈ rationalCell P Λ e δ (δ j.val) → i = j)
    (chart : ∀ i : I, Discarded Λ e q h W (δ i.val)) (en : Enumerated P Λ e δ)
    (rat : ∀ x : ↥Λ, e x.val ∈ Γ)
    (left : ∀ d : ↥P, d.val ∈ Γ → ∀ v a, W v (q d * a) = W v a)
    (hr : ∀ d : ↥P, d.val ∈ Γ → h d = 1)
    (U : Set N) (μ : Measure U) [IsProbabilityMeasure μ] (vol : Measure N) [vol.IsHaarMeasure]
    (E : (↥Λ) × U ≃ᵐ N) (he : ∀ g x, E (g,x) = g.val * x.val)
    (me : MeasurePreserving E (Measure.count.prod μ) vol)
    : OrbitVanishing P q h W {p : D × U | p.1 ∈ S}
        (Measure.count.prod μ) (fun p => (δ p.1).val * e p.2.val) := by
  classical
  intro mb f b unit law g hi
  have eq := orbitPartition μ S I (fun i => rationalCell P Λ e δ (δ i.val)) part dis
  have hs := hi.restrict (s := {p : D × U | p.1 ∈ S})
  rw [eq] at hs
  rw [integral_indicator mb,eq,integral_sum_measure hs]
  rw [← tsum_zero (β := I) (α := ℂ)]
  apply tsum_congr
  intro i
  exact (chart i).integral en rat left hr U μ vol E he me f b unit law g hi.restrict
#print axioms sumDiscarded
end V1Assembly.TraceRoute
