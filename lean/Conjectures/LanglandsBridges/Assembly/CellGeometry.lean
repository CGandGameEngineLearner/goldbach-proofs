import Conjectures.LanglandsBridges.Assembly.PeriodAtlas
namespace V1Assembly.TraceRoute
open MeasureTheory
variable {G V D : Type} [Group G] [AddCommGroup V] [Module ℂ V] {N : ℕ}

def CellGeometry [TopologicalSpace G] (P Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
    (ℓ : V →ₗ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)) (δ : D → ↥Γ) : Prop :=
  ∃ (H : Type) (_ : Group H) (q : ↥P →* H) (W : V → H → ℂ) (η : Fin N → ℂˣ),
    (∀ v, ℓ v = W v 1) ∧
    (∀ p v a, W (τ p v) a = (degreeChar h η p : ℂ) * W v (a * q p)) ∧
    (∀ (a : ℂ) v t, W (a • v) t = a * W v t) ∧
    ∃ (Z U : Type) (_ : MeasurableSpace U) (_ : TopologicalSpace U) (_ : OpensMeasurableSpace U)
      (_ : CompactSpace U) (_ : Countable D) (_ : MeasurableSpace D) (_ : MeasurableSingletonClass D)
      (μ : Measure U) (_ : IsProbabilityMeasure μ)
      (u : U → G) (o : D) (b : ℕ) (tag : D → Option (Fin b)) (z : Z → ↥P)
      (n : Fin b → Z → Fin N → ℤ) (c : Fin b → Z → ℝ) (θ : Fin b → Z → D × U → D × U),
      let m := (Measure.count : Measure D).prod μ
      let mass := fun i => m.restrict {p | tag p.1 = some i}
      let r := fun p : D × U => (δ p.1).val * u p.2
      let B := {p : D × U | tag p.1 = none ∧ p.1 ≠ o}
      tag o = none ∧ Continuous u ∧
      (∀ t, ∃ p : ↥P, (δ o).val * u t = p.val ∧ h p = 1 ∧ ∀ w, ℓ (τ p w) = ℓ w) ∧
      PeriodAtlas P q h W B m r ∧
      (∀ a w, W w (q (z a)) = W w 1) ∧
      (∀ i a, 0 < c i a) ∧
      (∀ i a, Measurable (θ i a) ∧ Measure.map (θ i a) (mass i) = ENNReal.ofReal (c i a) • mass i) ∧
      (∀ i a, ∀ᵐ t ∂(mass i), ∃ p : ↥P, r t * (z a).val = p.val * r (θ i a t) ∧
        (h p).toAdd = n i a ∧ ∀ w, W w (q p) = W w 1) ∧
      (∀ i, ∃ a, (h (z a)).toAdd ≠ n i a)

noncomputable def sectionChar {O : Type} [CommRing O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O)
    (pt ev : O →ₐ[ℂ] ℂ) (P : Subgroup G) (h : ↥P →* Multiplicative (Fin N → ℤ))
    (η : Fin N → ℂˣ) : ↥P →* ℂˣ :=
  let mon := fun p : ↥P => e (AddMonoidAlgebra.single (h p).toAdd 1)
  let b : ↥P →* ℂ := {
    toFun := fun p => ev (mon p) / pt (mon p)
    map_one' := by
      have hm : mon 1 = 1 := by unfold mon; rw [map_one]; exact map_one e
      rw [hm,map_one,map_one,div_one]
    map_mul' := by
      intro p q
      have m : mon (p*q) = mon p * mon q := by
        unfold mon
        rw [← map_mul,AddMonoidAlgebra.single_mul_single,one_mul,map_mul h]
        rfl
      rw [m,map_mul,map_mul,div_mul_div_comm] }
  b.toHomUnits * degreeChar h η
end V1Assembly.TraceRoute
