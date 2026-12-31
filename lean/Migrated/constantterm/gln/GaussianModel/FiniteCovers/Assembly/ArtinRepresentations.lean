-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Assembly.Eigenvalues
import GaussianModel.FiniteCovers.Statement.GaloisEigenvalues
import GaussianModel.Foundations.SlidingFunctions.Systems.Ideals
import GaussianModel.FiniteCovers.Algebraicity.Defs
import GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl
import Mathlib.Topology.Algebra.ClopenNhdofOne

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter Topology LanglandsGroupTheory FiniteCoverTheory.Statement
open GaussianFoundations.Motives (Qbar GalQ inertia)
open GaussianFoundations.SlidingFunctions (IsFrobAt)
open Maass.Legs (primesAbove eventually_primesAbove mem_primesAbove)

variable {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {F : Type} [Field F] [NumberField F]
  {k : IntermediateField ℚ Qbar} [NumberField k] {e : k ≃+* F} {Λ : Labels S.E.toCover F} {d a : ℕ} {ρ : Unitary Λ.group d}
  {α : Ideles.Place F → Multiset ℂ} {g : GaloisGroup F ≃ₜ* k.fixingSubgroup}

theorem eventually_inertia {U : Set GalQ} (h : U ∈ 𝓝 1) : ∀ᶠ p : Nat.Primes in cofinite, ↑(inertia p) ⊆ U :=
  have ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar U).1 h
  (Motives.eventually_primes_iff.2 (Motives.eventually_inertia_le E)).mono fun _ l _ m => le (l m)

theorem eventually_galois {Θ : Integers.Theta L'} {N : Cover Θ Z} (m : IsMorphism S.E.toCover N (.id Z)) {U : Set GalQ} (h : U ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ z, IsFrobenius N p z → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * S.T.galois z ∈ U := by
  obtain ⟨V, n, mul⟩ := exists_nhds_one_split h
  obtain ⟨Y, q, lie, small⟩ := exists_lie_hom (S.T.galois.continuous.tendsto' 1 1 (map_one S.T.galois) n)
  filter_upwards [m.frobenius q.1 lie, S.eventually_inClass, eventually_inertia n] with p conj ⟨θ, cls, frob⟩ un z f
  obtain ⟨g, e : q θ = q _⟩ := conj z θ f frob
  obtain ⟨σ, s, i⟩ := SlidingFunctions.Packets.isFrobMod_of_inClass (SlidingFunctions.Packets.inClass_conj cls g⁻¹)
  refine ⟨σ, s, ?_⟩
  convert mul _ (un i) (S.T.galois _) (small ((g⁻¹ * θ * g⁻¹⁻¹)⁻¹ * z) (by simp [e, mul_assoc])) using 1
  simp [mul_assoc]

end FiniteCoverTheory.Join
