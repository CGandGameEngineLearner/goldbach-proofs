import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Smooth representations with compact open stabilizing subgroups

Smoothness is a predicate on a Mathlib representation. The coefficient ring has
no topology. We require a compact open subgroup fixing each vector, allowing
its full stabilizer to be noncompact.
-/

noncomputable section

namespace LFInfra.RepAuto

open Representation

variable {G R V W : Type*} [Group G] [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Tensor by a rank-one character, using the canonical identification with
the original module. -/
def twist (χ : G →* Rˣ) (ρ : Representation R G V) : Representation R G V where
  toFun g := (χ g : R) • ρ g
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, mul_apply_eq_comp,
      map_smul, mul_smul]
    exact smul_comm _ _ _

@[simp]
theorem twist_apply (χ : G →* Rˣ) (ρ : Representation R G V) (g : G) (v : V) :
    twist χ ρ g v = (χ g : R) • ρ g v := rfl

variable [TopologicalSpace G]

/-- A single compact open subgroup suffices to start the smooth induction
construction. No choice of a distinguished subgroup is part of the data. -/
def HasCompactOpen (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G)

/-- Each vector is fixed by some compact open subgroup. -/
def Smooth (ρ : Representation R G V) : Prop :=
  ∀ v : V, ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧
    ∀ k ∈ K, ρ k v = v

variable {ρ : Representation R G V} {σ : Representation R G W}

theorem Smooth.hasCompactOpen (h : Smooth ρ) : HasCompactOpen G := by
  obtain ⟨K, hK, hK', _⟩ := h 0
  exact ⟨K, hK, hK'⟩

/-- Smoothness passes to equivariant quotients. -/
theorem Smooth.of_surjective (h : Smooth ρ) (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) : Smooth σ := by
  intro w
  obtain ⟨v, rfl⟩ := hf w
  obtain ⟨K, hc, ho, hfix⟩ := h v
  exact ⟨K, hc, ho, fun k hk => by rw [← f.isIntertwining, hfix k hk]⟩

/-- Intersect a fixing subgroup with a closed subgroup. -/
theorem Smooth.restrict (h : Smooth ρ) (M : Subgroup G) (hM : IsClosed (M : Set G)) :
    Smooth (ρ.comp M.subtype) := by
  intro v
  obtain ⟨K, hc, ho, hfix⟩ := h v
  exact ⟨K.comap M.subtype, hM.isClosedEmbedding_subtypeVal.isCompact_preimage hc,
    ho.preimage continuous_subtype_val, fun m hm => hfix m hm⟩

variable [IsTopologicalGroup G]

/-- With the discrete coefficient convention, smoothness of a character
amounts to openness of its kernel. -/
theorem Smooth.twist (h : Smooth ρ) (χ : G →* Rˣ) (hχ : IsOpen (χ.ker : Set G)) :
    Smooth (twist χ ρ) := by
  intro v
  obtain ⟨K, hc, ho, hfix⟩ := h v
  refine ⟨K ⊓ χ.ker, hc.inter_right (χ.ker.isClosed_of_isOpen hχ), ho.inter hχ, ?_⟩
  intro k hk
  rw [twist_apply, hfix k hk.1, MonoidHom.mem_ker.mp hk.2, Units.val_one, one_smul]

/-- The conjugate of a compact open level is again compact open. -/
theorem conjugate_level (K : Subgroup G) (hc : IsCompact (K : Set G))
    (ho : IsOpen (K : Set G)) (g : G) :
    IsCompact (K.comap (MulAut.conj g⁻¹).toMonoidHom : Set G) ∧
      IsOpen (K.comap (MulAut.conj g⁻¹).toMonoidHom : Set G) := by
  refine ⟨?_, ho.preimage (IsTopologicalGroup.continuous_conj g⁻¹)⟩
  have he : (K.comap (MulAut.conj g⁻¹).toMonoidHom : Set G) =
      (fun k => g * k * g⁻¹) '' (K : Set G) := by
    ext k
    change g⁻¹ * k * (g⁻¹)⁻¹ ∈ K ↔ _
    constructor
    · exact fun hk => ⟨_, hk, by simp [mul_assoc]⟩
    · rintro ⟨l, hl, rfl⟩
      simpa [mul_assoc] using hl
  rw [he]
  exact hc.image (IsTopologicalGroup.continuous_conj g)

end LFInfra.RepAuto
