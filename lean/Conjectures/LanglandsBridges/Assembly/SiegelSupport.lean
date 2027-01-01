import Conjectures.LanglandsBridges.BridgeV1SiegelContractionUniformCuspSupport

example : (by
  classical
  exact
    ∀ (G Z : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (H J : Subgroup G) (r : ℕ) (t : (Fin r → ℕ) → G),
      let Y := DoubleCoset.Quotient (H : Set G) (J : Set G)
      let cl := DoubleCoset.mk H J
      ∀ (deg : Y → Z) (N : Fin r → Subgroup G)
        (F : Type) [NormedField F] (ϖ : F) (m : Fin r → ℕ)
        (w : ∀ i, Fin (m i) → Fin r → ℕ)
        (B : Fin r → Type) [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)]
        [∀ i, IsTopologicalGroup (B i)]
        (away : ∀ i, ↥(N i) →* B i) (loc : ∀ i, ↥(N i) → (Fin (m i) → F))
        (conj : ∀ i, (Fin r → ℕ) → ↥(N i) → ↥(N i)),
      IsOpen (J : Set G) → ϖ ≠ 0 → ‖ϖ‖ < 1 →
      (∀ i a, 0 < w i a i) →
      (∀ i, Topology.IsEmbedding (fun x => (loc i x, away i x))) →
      (∀ i, loc i 1 = 0) →
      (∀ i, Dense (away i '' {x : ↥(N i) | x.val ∈ H})) →
      (∀ i n x, (conj i n x).val = (t n)⁻¹ * x.val * t n ∧
        away i (conj i n x) = away i x ∧
        ∀ a, loc i (conj i n x) a = ϖ ^ (∑ j, w i a j * n j) * loc i x a) →
      (∀ z : Z, ∃ C : Set G, IsCompact C ∧
        ∀ y, deg y = z → ∃ n, ∃ x ∈ C, y = cl (t n * x)) →
      ∀ (D : Fin r → Type) [∀ i, MeasurableSpace (D i)]
        (μ : ∀ i, MeasureTheory.Measure (D i)) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
        (u : ∀ i, D i → ↥(N i)),
      (∀ i, IsCompact (Set.range (u i))) →
      let ct := fun i (f : Y → ℂ) (g : G) => ∫ b, f (cl ((u i b).val * g)) ∂(μ i)
      (∀ C : Set G, IsCompact C → ∃ M : ℕ,
        ∀ i (n : Fin r → ℕ), M ≤ n i → ∀ x ∈ C,
          (∀ b, ∃ γ : ↥(N i), γ.val ∈ H ∧
            (t n * x)⁻¹ * (γ.val⁻¹ * (u i b).val) * (t n * x) ∈ J) ∧
          ∀ f : Y → ℂ, ct i f (t n * x) = f (cl (t n * x))) ∧
      ∀ z : Z, ∃ A : Finset Y, ∀ f : Y → ℂ,
        (∀ i, ct i f = 0) → ∀ y, deg y = z → f y ≠ 0 → y ∈ A) := Conjectures.LanglandsBridges.BridgeV1SiegelContractionUniformCuspSupport
#print axioms Conjectures.LanglandsBridges.BridgeV1SiegelContractionUniformCuspSupport
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 1200000

theorem siegelIntegralSupport : (by
  classical
  exact
    ∀ (G Q : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [PartialOrder Q] (H : Q → Subgroup G) (J : Subgroup G) (Z : Q → Type),
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      IsOpen (J : Set G) →
      ∀ (D : Q → Q → Type) [∀ p q, TopologicalSpace (D p q)]
        [∀ p q, CompactSpace (D p q)] [∀ p q, MeasurableSpace (D p q)]
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        [∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q)]
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) →
      ∀ (q : Q) (r : ℕ) (t : (Fin r → ℕ) → G) (p : Fin r → Q)
        (N : Fin r → Subgroup G)
        (F : Type) [NormedField F] (ϖ : F) (m : Fin r → ℕ)
        (w : ∀ i, Fin (m i) → Fin r → ℕ)
        (B : Fin r → Type) [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)]
        [∀ i, IsTopologicalGroup (B i)]
        (away : ∀ i, ↥(N i) →* B i) (loc : ∀ i, ↥(N i) → (Fin (m i) → F))
        (conj : ∀ i, (Fin r → ℕ) → ↥(N i) → ↥(N i)),

      (∀ i, p i < q) →
      (∀ i b, u (p i) q b ∈ N i) →
      ϖ ≠ 0 → ‖ϖ‖ < 1 →
      (∀ i a, 0 < w i a i) →
      (∀ i, Topology.IsEmbedding (fun x => (loc i x, away i x))) →
      (∀ i, loc i 1 = 0) →
      (∀ i, Dense (away i '' {x : ↥(N i) | x.val ∈ H q})) →
      (∀ i n x, (conj i n x).val = (t n)⁻¹ * x.val * t n ∧
        away i (conj i n x) = away i x ∧
        ∀ a, loc i (conj i n x) a = ϖ ^ (∑ j, w i a j * n j) * loc i x a) →
      (∀ z : Z q, ∃ C : Set G, IsCompact C ∧
        ∀ y, deg q y = z → ∃ n, ∃ x ∈ C, y = cl q (t n * x)) →

      let cusp := fun f : Y q → ℂ => ∀ p, p < q → ∀ a : G,
        (∫ t, f (cl q (u p q t * a)) ∂(μ p q)) = 0
      ∀ z : Z q, ∃ A : Finset (Y q), ∀ f : Y q → ℂ,
        cusp f → ∀ y, deg q y = z → f y ≠ 0 → y ∈ A) := by
  classical
  intro G Q _ _ _ _ H J Z Y cl hJ D _ _ _ μ _ u deg hu q r t p N F _ ϖ m w B _ _ _ away loc
    conj hp hN hϖ hnorm hw he hl hd hc hcov cusp z
  let v : ∀ i, D (p i) q → ↥(N i) := fun i b => ⟨u (p i) q b, hN i b⟩
  have hk : ∀ i, IsCompact (Set.range (v i)) := by
    intro i
    exact isCompact_range ((hu (p i) q (hp i).le).subtype_mk (hN i))
  obtain ⟨A, hA⟩ := (BridgeV1SiegelContractionUniformCuspSupport G (Z q) (H q) J r t
    (deg q) N F ϖ m w B away loc conj hJ hϖ hnorm hw he hl hd hc hcov
    (fun i => D (p i) q) (fun i => μ (p i) q) v hk).2 z
  exact ⟨A, fun f hf => hA f (fun i => funext (hf (p i) (hp i)))⟩
#print axioms siegelIntegralSupport
end V1Assembly
