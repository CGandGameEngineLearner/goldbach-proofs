import New.Derivatives.Vacuum.YuanZhangStageIndex
import New.Derivatives.Vacuum.YuanZhangCyclicLieOfRaynaud

/-!
# The stage index identity `h_idx` from Raynaud's rows on the geometric fibres

`ERH.MarkedCotangent.h_idx_of_cyclic_lieLattice` (carbon-4) proves
`2 log [𝓛 : 𝓞_L^{Φ_s}] / [L : ℚ] = stageDiscrCorrection P s` for a finitely generated lattice
`𝓛 ⊆ L^{Φ_s}` stable under `𝓞 (P.E s)`, with integral eigenlines (`h_eig`) and cyclic modulo
every maximal ideal of `𝓞 L` (`h_cyc`).

Here `h_cyc` is replaced by its geometric source. `HasSeparatingRowsAt emb 𝓛 h_stable Q` says:
the reduction `𝓛 ⧸ Q 𝓛` is compared with a tangent space `Ω^ι'` over a field `Ω` of the residue
characteristic `p` of `Q` by a semilinear map carrying the action of `a ∈ 𝓞 E` to matrices `M a`
and keeping independent pairs independent, and for every prime `w ∣ p` of `𝓞 E` there are rows
over `Ω` which separate the vectors killed by the `M b`, `b ∈ w`, and are eigen-rows of one
`M a₀` there with pairwise distinct eigenvalues. For `𝓛` the Lie lattice of an abelian scheme
with complex multiplication these rows are the gradients of Raynaud's generators of the
coordinate ring of the kernel of `w` on the fibre over `Ω`.

`h_idx_of_separatingRows`: `h_idx` for a lattice with `HasSeparatingRowsAt` at every maximal
ideal.
-/

noncomputable section

namespace ERH.MarkedCotangent

open New New.Colmez New.Arakelov NumberField Matrix

variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]

/-- **Raynaud's rows on a geometric fibre at `Q`.** A comparison of `𝓛 ⧸ Q 𝓛` with a tangent
space over a field `Ω` of the residue characteristic, and for every prime `w` of `𝓞 E` above
that characteristic rows over `Ω` that separate the tangent vectors killed by `w` and are
eigen-rows of one element there, with pairwise distinct eigenvalues. -/
def HasSeparatingRowsAt (emb : ι → E →+* L) (𝓛 : Submodule (𝓞 L) (ι → L))
    (h_stable : ∀ (a : 𝓞 E) (x : ι → L), x ∈ 𝓛 → (fun i ↦ emb i a * x i) ∈ 𝓛)
    (Q : Ideal (𝓞 L)) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (Ω ι' : Type) (_ : Field Ω) (_ : Fintype ι')
    (φ : 𝓞 L ⧸ Q →+* Ω) (θ : (𝓛 ⧸ (Q • ⊤ : Submodule (𝓞 L) 𝓛)) →ₛₗ[φ] (ι' → Ω))
    (M : 𝓞 E → Matrix ι' ι' Ω),
    (p : 𝓞 L) ∈ Q ∧
    (∀ a v, θ (quotAction (fun i ↦ ringOfIntegersMap (emb i)) 𝓛 h_stable Q a v) = M a *ᵥ θ v) ∧
    (∀ b : Fin 2 → 𝓛 ⧸ (Q • ⊤ : Submodule (𝓞 L) 𝓛),
      LinearIndependent (𝓞 L ⧸ Q) b → LinearIndependent Ω (θ ∘ b)) ∧
    ∀ w ∈ finPlacesAbove E p, ∃ (J : Type) (G : J → ι' → Ω) (μ : J → Ω) (a₀ : 𝓞 E),
      Function.Injective μ ∧
      (∀ (j : J) (v : ι' → Ω), (∀ b ∈ w.asIdeal, M b *ᵥ v = 0) →
        G j ⬝ᵥ (M a₀ *ᵥ v) = μ j * (G j ⬝ᵥ v)) ∧
      ∀ v : ι' → Ω, (∀ b ∈ w.asIdeal, M b *ᵥ v = 0) → (∀ j, G j ⬝ᵥ v = 0) → v = 0

/-- Raynaud's rows at `Q` give the hypothesis `h_cyc` at `Q`. -/
theorem HasSeparatingRowsAt.exists_generator [Fintype ι] {emb : ι → E →+* L}
    {𝓛 : Submodule (𝓞 L) (ι → L)}
    {h_stable : ∀ (a : 𝓞 E) (x : ι → L), x ∈ 𝓛 → (fun i ↦ emb i a * x i) ∈ 𝓛}
    {Q : Ideal (𝓞 L)} (h : HasSeparatingRowsAt emb 𝓛 h_stable Q) (hQ : Q.IsMaximal)
    (h_fg : 𝓛.FG) :
    ∃ m ∈ 𝓛,
      𝓛 ≤ Submodule.span (𝓞 L) (Set.range fun a : 𝓞 E ↦ fun i ↦ emb i a * m i) ⊔ Q • 𝓛 := by
  obtain ⟨p, hp, Ω, ι', _, _, φ, θ, M, hpQ, h_equiv, h_li, h_ray⟩ := h
  exact h_cyc_of_separating_rows emb 𝓛 h_fg h_stable Q p hpQ φ θ M h_equiv h_li h_ray

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **`h_idx` from Raynaud's rows on the geometric fibres.** For a finitely generated lattice
`𝓛 ⊆ L^{Φ_s}` stable under `𝓞 (P.E s)`, with integral eigenlines and with Raynaud's rows at every
maximal ideal of `𝓞 L`:
`2 log [𝓛 : 𝓞_L^{Φ_s}] / [L : ℚ] = stageDiscrCorrection P s`. -/
theorem h_idx_of_separatingRows (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    (𝓛 : Submodule (𝓞 L) (P.Φ s → L)) (h_fg : 𝓛.FG)
    (h_stable : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → L), x ∈ 𝓛 → (fun τ ↦ emb τ a * x τ) ∈ 𝓛)
    (h_rows : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → HasSeparatingRowsAt emb 𝓛 h_stable Q)
    (h_eig : ∀ (τ : P.Φ s) (y : L), Pi.single τ y ∈ 𝓛 ↔ y ∈ (algebraMap (𝓞 L) L).range) :
    2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun τ : P.Φ s ↦
      (Pi.single τ 1 : P.Φ s → L))).toAddSubgroup.relIndex 𝓛.toAddSubgroup : ℝ) /
        (Module.finrank ℚ L : ℝ) =
      ERH.MarkedCotangent.stageDiscrCorrection P s :=
  h_idx_of_cyclic_lieLattice P s emb hemb 𝓛 h_fg h_stable
    (fun Q hQ ↦ (h_rows Q hQ).exists_generator hQ h_fg) h_eig

end ERH.MarkedCotangent
