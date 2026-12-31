
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Basic.Complex.Basic

/-! # Integration on compact subgroups of a smooth representation

The normalized integral is the average on a finite quotient by the normal core
of any open subgroup fixing the vector. Comparing two such sums by a double
average proves independence without choosing compatible coset representatives.
-/

noncomputable section
open Representation

namespace LanglandsAutomorphic.TateAndAdjoint.Jacquet

variable {G V W : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G W}

/-- Smoothness in its open stabilizer form. -/
def Smooth (π : Representation ℂ G V) : Prop :=
  ∀ v : V, ∃ U : OpenSubgroup G, ∀ g ∈ U, π g v = v

theorem Smooth.restrict (h : Smooth ρ) (K : Subgroup G) :
    Smooth (ρ.comp K.subtype) := by
  intro v
  obtain ⟨U, hU⟩ := h v
  exact ⟨OpenSubgroup.comap K.subtype continuous_subtype_val U, fun g hg => hU g hg⟩

section Compact
variable [IsTopologicalGroup G] [CompactSpace G]

abbrev Q (U : OpenSubgroup G) := G ⧸ U.toSubgroup.normalCore

abbrev enumeration (U : OpenSubgroup G) : Fintype (Q U) := by
  letI : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Fintype.ofFinite _

/-- Sampling operator on coset representatives. It gives the integral on U-fixed inputs. -/
def sample (π : Representation ℂ G V) (U : OpenSubgroup G) : Module.End ℂ V :=
  let _ := enumeration U
  (Fintype.card (Q U) : ℂ)⁻¹ • ∑ i : Q U, π i.out

theorem sample_apply (U : OpenSubgroup G) (v : V) :
    let _ := enumeration U
    sample ρ U v = (Fintype.card (Q U) : ℂ)⁻¹ • ∑ i : Q U, ρ i.out v := by
  let _ := enumeration U
  simp only [sample, LinearMap.smul_apply, LinearMap.sum_apply]

theorem sample_const (U : OpenSubgroup G) (f : V →ₗ[ℂ] W) (v : V) (w : W)
    (hf : ∀ g, f (ρ g v) = w) : f (sample ρ U v) = w := by
  let _ := enumeration U
  rw [sample_apply, map_smul, map_sum]
  simp only [hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

omit [IsTopologicalGroup G] [CompactSpace G] in
private theorem rep_out {U : OpenSubgroup G} {v : V} (hv : ∀ g ∈ U, ρ g v = v)
    {g : G} {i : Q U} (hi : (g : Q U) = i) : ρ g v = ρ i.out v := by
  have h := U.toSubgroup.normalCore_le (QuotientGroup.eq.mp (hi.trans
    (QuotientGroup.out_eq' i).symm))
  calc
    _ = ρ g (ρ (g⁻¹ * i.out) v) := by rw [hv _ h]
    _ = _ := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

theorem sample_fixed {U : OpenSubgroup G} {v : V} (hv : ∀ g ∈ U, ρ g v = v)
    (x : G) : ρ x (sample ρ U v) = sample ρ U v := by
  let _ := enumeration U
  rw [sample_apply, map_smul, map_sum]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (x : Q U)) (fun i => ρ i.out v))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_apply_eq_comp, ← map_mul]
  exact rep_out hv (by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl)

theorem sample_translate {U : OpenSubgroup G} {v : V} (hv : ∀ g ∈ U, ρ g v = v)
    (x : G) : sample ρ U (ρ x v) = sample ρ U v := by
  let _ := enumeration U
  rw [sample_apply, sample_apply]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight (x : Q U)) (fun i => ρ i.out v))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_apply_eq_comp, ← map_mul]
  exact rep_out hv (by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl)

theorem sample_independent {U T : OpenSubgroup G} {v : V}
    (hu : ∀ g ∈ U, ρ g v = v) (ht : ∀ g ∈ T, ρ g v = v) :
    sample ρ U v = sample ρ T v := by
  calc
    _ = sample ρ T (sample ρ U v) :=
      (sample_const T LinearMap.id _ _ (sample_fixed hu)).symm
    _ = _ := sample_const U _ _ _ (sample_translate ht)

def integral (h : Smooth ρ) (v : V) : V := sample ρ (h v).choose v

private theorem integral_eq (h : Smooth ρ) {U : OpenSubgroup G} {v : V}
    (hu : ∀ g ∈ U, ρ g v = v) : integral h v = sample ρ U v :=
  sample_independent (h v).choose_spec hu

/-- Probability Haar integral for a smooth representation of a compact group. -/
def average (h : Smooth ρ) : Module.End ℂ V where
  toFun := integral h
  map_add' v w := by
    obtain ⟨U, hu⟩ := h v
    obtain ⟨T, ht⟩ := h w
    have hv : ∀ g ∈ U ⊓ T, ρ g v = v := fun g hg => hu g hg.1
    have hw : ∀ g ∈ U ⊓ T, ρ g w = w := fun g hg => ht g hg.2
    have hs : ∀ g ∈ U ⊓ T, ρ g (v + w) = v + w :=
      fun g hg => by rw [map_add, hv g hg, hw g hg]
    rw [integral_eq h hs, integral_eq h hv, integral_eq h hw, map_add]
  map_smul' c v := by
    obtain ⟨U, hu⟩ := h v
    have hs : ∀ g ∈ U, ρ g (c • v) = c • v := fun g hg => by rw [map_smul, hu g hg]
    rw [integral_eq h hs, integral_eq h hu, map_smul]
    rfl

theorem average_eq (h : Smooth ρ) {U : OpenSubgroup G} {v : V}
    (hu : ∀ g ∈ U, ρ g v = v) : average h v = sample ρ U v := by
  change integral h v = _
  exact integral_eq h hu

theorem average_fixed (h : Smooth ρ) (v : V) (x : G) : ρ x (average h v) = average h v :=
  sample_fixed (h v).choose_spec x

theorem average_translate (h : Smooth ρ) (v : V) (x : G) :
    average h (ρ x v) = average h v := by
  obtain ⟨U, hu⟩ := h v
  obtain ⟨T, ht⟩ := h (ρ x v)
  have hv : ∀ g ∈ U ⊓ T, ρ g v = v := fun g hg => hu g hg.1
  have hw : ∀ g ∈ U ⊓ T, ρ g (ρ x v) = ρ x v := fun g hg => ht g hg.2
  rw [average_eq h hv, average_eq h hw, sample_translate hv]

theorem average_const (h : Smooth ρ) (f : V →ₗ[ℂ] W) (v : V) (w : W)
    (hf : ∀ g, f (ρ g v) = w) : f (average h v) = w :=
  sample_const (h v).choose f v w hf

theorem average_id (h : Smooth ρ) (v : V) (hv : ∀ g, ρ g v = v) :
    average h v = v := average_const h LinearMap.id _ _ hv

theorem map_average (h : Smooth ρ) (k : Smooth τ) (f : V →ₗ[ℂ] W)
    (hf : ∀ g v, f (ρ g v) = τ g (f v)) (v : V) :
    f (average h v) = average k (f v) := by
  obtain ⟨U, hu⟩ := h v
  have hw : ∀ g ∈ U, τ g (f v) = f v := fun g hg => by rw [← hf, hu g hg]
  rw [average_eq h hu, average_eq k hw, sample_apply, sample_apply, map_smul, map_sum]
  simp only [hf]

end Compact

section Subgroups
variable [IsTopologicalGroup G]

/-- Averaging over an arbitrary compact subgroup of the ambient group. -/
def project (h : Smooth ρ) (K : Subgroup G) (hc : IsCompact (K : Set G)) : Module.End ℂ V :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  average (h.restrict K)

theorem project_fixed (h : Smooth ρ) {K : Subgroup G} (hc : IsCompact (K : Set G))
    (v : V) (g : G) (hg : g ∈ K) : ρ g (project h K hc v) = project h K hc v := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  exact average_fixed (h.restrict K) v ⟨g, hg⟩

theorem project_translate (h : Smooth ρ) {K : Subgroup G} (hc : IsCompact (K : Set G))
    (v : V) (g : G) (hg : g ∈ K) : project h K hc (ρ g v) = project h K hc v := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  exact average_translate (h.restrict K) v ⟨g, hg⟩

theorem project_const (h : Smooth ρ) {K : Subgroup G} (hc : IsCompact (K : Set G))
    (f : V →ₗ[ℂ] W) (v : V) (w : W)
    (hf : ∀ g ∈ K, f (ρ g v) = w) : f (project h K hc v) = w := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  exact average_const (h.restrict K) f v w fun g => hf _ g.property

theorem map_project (h : Smooth ρ) (k : Smooth τ) (f : ρ.IntertwiningMap τ)
    {K : Subgroup G} (hc : IsCompact (K : Set G)) (v : V) :
    f (project h K hc v) = project k K hc (f v) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  exact map_average (h.restrict K) (k.restrict K) f.toLinearMap
    (fun g => IntertwiningMap.isIntertwining ρ τ f g) v

end Subgroups

end LanglandsAutomorphic.TateAndAdjoint.Jacquet
