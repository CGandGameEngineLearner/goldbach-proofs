import New.Congruences.BrumerStark.OrdinaryHilbertAttachment
import New.Congruences.BrumerStark.RibetOrdinaryCocycle

/-! # The continuous class on the ordinary Eisenstein quotient -/

namespace ERH.DKRibet

open New Matrix

/-- Write the global representation in the eigenbasis of the distinguished element.
Conjugation preserves the Hecke trace with no integrality condition on the basis. -/
def inGlobalBasis {G K : Type*} [Group G] [CommRing K]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (U : GL (Fin 2) K) :
    G →* Matrix (Fin 2) (Fin 2) K where
  toFun g := ↑U⁻¹ * ρ g * ↑U
  map_one' := by simp
  map_mul' g h := by simp [Matrix.mul_assoc]

/-- Equations (117)–(122) on the actual ordinary quotient. The integral Hecke trace,
its residue on arbitrary Galois elements, the continuous cocycle, the vanishing on the
designated inertia, and the generation by the restriction to an abelian layer are outputs.
The input `hcong` is read solely on unramified Hecke operators. The final comparison takes
place in the chosen global basis of the same product representation.

The local ratios that enlarge B at primes in Σ, the eigenbasis itself, and the ordinary
cuspidal eigensystems are needed to apply this theorem to the class-field construction. -/
theorem hilbert_ribet_class (F ι : Type) [Field F] [NumberField F] [Algebra F Ω]
    (p weight : ℕ) [Fact p.Prime] (bad : Finset (FinPlace F))
    (ψ : ι → Gal(Ω/F) →* (PadicAlgCl p)ˣ) (a : ι → FinPlace F → PadicAlgCl p)
    (hρ : ∀ i, OrdinaryHilbertAttachment F p weight bad (ψ i) (a i))
    {T W : Type} [CommRing T] [TopologicalSpace T] [CompactSpace T]
    [Algebra T (ι → PadicAlgCl p)] [CommRing W] [TopologicalSpace W] [T2Space W]
    (φ : T →+* W) (hT : Continuous (algebraMap T (ι → PadicAlgCl p))) (hφ : Continuous φ)
    (α δ : Gal(Ω/F) →* Tˣ) (hαδ : Continuous fun g ↦ φ (α g) + φ (δ g))
    (hδ : Continuous fun g ↦ algebraMap T (ι → PadicAlgCl p) (↑(δ g)⁻¹ : T))
    (hecke : FinPlace F → T)
    (heig : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ i, algebraMap T (ι → PadicAlgCl p) (hecke v) i = a i v)
    (hcong : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g → φ (hecke v) = φ (α g) + φ (δ g)) :
    ∃ ρ : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p),
      (∀ i, IsOrdinaryHilbertRepresentation F p weight bad (ψ i) (a i) (ρ i)) ∧
      ∀ (U : GL (Fin 2) (ι → PadicAlgCl p)) (τ : Gal(Ω/F)) (l₁ l₂ : T),
      let D := inGlobalBasis (hilbertFamilyMatrix ρ) U
      D τ = !![algebraMap T _ l₁, 0; 0, algebraMap T _ l₂] → IsUnit (l₁ - l₂) →
      φ l₁ = φ (α τ) → φ l₂ = φ (δ τ) →
      ∀ (B : Submodule T (ι → PadicAlgCl p)) (hb : ∀ g, D g 0 1 ∈ B)
        (I : Set Gal(Ω/F)) (precision : T),
      let b (g : Gal(Ω/F)) : B := ⟨D g 0 1, hb g⟩
      let L := ordinaryRelations φ (b '' I) precision
      ∃ κ : Gal(Ω/F) → (B ⧸ L), Continuous κ ∧
        (∀ g, κ g = (↑(δ g)⁻¹ : T) • L.mkQ (b g)) ∧
        (∀ g h, κ (g*h) = κ g + (↑((α/δ) g) : T) • κ h) ∧
        (∀ g ∈ I, κ g = 0) ∧
        ∀ (Q : Type) [CommGroup Q] (π : Gal(Ω/F) →* Q), IsUnit ((↑((α/δ) τ) : T) - 1) →
          Submodule.span T (κ '' (π.ker : Set Gal(Ω/F))) = Submodule.span T (Set.range κ) := by
  obtain ⟨ρ, tr, hrep, htr⟩ := integral_family_trace F ι p weight bad ψ a hρ _ φ hT hφ
    _ hαδ hecke heig hcong
  refine ⟨ρ, hrep, ?_⟩
  intro U τ l₁ l₂ D hτ hunit hl₁ hl₂ B hb I precision b L
  have htrace (g) : algebraMap T _ (tr g) = (D g).trace :=
    (htr g).1.trans (trace_units_conj' U _).symm
  obtain ⟨x, y, had⟩ := diagonal_of_traces D tr htrace τ l₁ l₂ hτ hunit φ α δ hl₁ hl₂
    (fun g ↦ (htr g).2)
  let κ (g : Gal(Ω/F)) := (↑(δ g)⁻¹ : T) • L.mkQ (b g)
  have hfamily : Continuous (hilbertFamilyMatrix ρ) := by
    apply continuous_matrix
    intro i j
    apply continuous_pi
    intro f
    have H : Continuous (fun g : Gal(Ω/F) ↦ (ρ f g).val) := Units.continuous_val.comp (hrep f).1
    exact (continuous_apply j).comp ((continuous_apply i).comp H)
  have hD : Continuous D := (continuous_const.mul hfamily).mul continuous_const
  have hentry : Continuous fun g ↦ D g 0 1 :=
    (continuous_apply 1).comp ((continuous_apply 0).comp hD)
  have hcont : Continuous κ := by
    dsimp only [κ]
    simp_rw [← L.mkQ.map_smul]
    apply L.continuous_mkQ.comp
    apply continuous_induced_rng.2
    change Continuous (fun g ↦ (↑(δ g)⁻¹ : T) • D g 0 1)
    simp only [Algebra.smul_def]
    exact hδ.mul hentry
  have hm := upperRight_cocycle D B hb L.mkQ α δ φ
    (fun _ ht _ ↦ ordinaryRelations_kill φ _ precision ht _) had
  refine ⟨κ, hcont, fun _ ↦ rfl, hm, fun g hg ↦ ?_, fun Q _ π hu ↦ ?_⟩
  · dsimp only [κ]
    rw [ordinaryRelations_kill_exceptional φ (b '' I) precision ⟨g, hg, rfl⟩, smul_zero]
  · apply span_restricted_cocycle π (α/δ) κ hm τ _ hu
    have hz : b τ = 0 := Subtype.ext (by change D τ 0 1 = 0; rw [hτ]; rfl)
    simp [κ, hz]

end ERH.DKRibet
