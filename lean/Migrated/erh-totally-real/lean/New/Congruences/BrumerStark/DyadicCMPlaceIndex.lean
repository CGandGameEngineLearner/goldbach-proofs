import New.Congruences.BrumerStark.CMRayNormIndex

/-! # The degree-zero index in the CM ray-class comparison

DKSW §2 uses the places above Σ fixed by complex conjugation, including
every infinite place. Restrict the arithmetic orbit roster to this set
before taking the order of the minus Ritter–Weiss module. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField GroundTheory.Global.AdeleBaseChange LinearMap
open scoped DiscreteCoefficients NumberField.AdeleRing

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
  [IsTotallyReal F] [IsCMField K]

omit [NumberField F] in
theorem cmConjugation_commutes (g : K ≃ₐ[F] K) : Commute (cmConjugation F K) g := by
  ext x
  let φ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  apply φ.injective
  exact (IsCMField.complexEmbedding_complexConj K φ (g x)).trans
    (IsCMField.complexEmbedding_complexConj K (φ.comp g.toRingHom) x).symm

open Classical in
/-- The finite places of the chosen set lying above Σ_c. -/
def cmFixedPlaces (F : Type) [Field F] [IsTotallyReal F] [Algebra F K] (B : Finset (FinPlace K)) :=
  B.filter fun w ↦ cmConjugation F K • w = w

variable (B : Finset (FinPlace K)) (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)

include hB in
omit [NumberField F] in
theorem cmFixedPlaces_stable (g : K ≃ₐ[F] K) (w : FinPlace K) (hw : w ∈ cmFixedPlaces F B) :
    g • w ∈ cmFixedPlaces F B := by
  classical
  obtain ⟨hw,hc⟩ := Finset.mem_filter.1 hw
  exact Finset.mem_filter.2 ⟨hB g w hw, by rw [← mul_smul, (cmConjugation_commutes g).eq, mul_smul, hc]⟩

local notation "S" => cmFixedPlaces F B
local notation "A" => (Finset.univ : Finset (InfinitePlace K))
local notation "c" => cmConjugation F K

omit [NumberField F] [IsTotallyReal F] [IsCMField K] in
private theorem stableArch (g : K ≃ₐ[F] K) (w : InfinitePlace K) (_ : w ∈ A) : g • w ∈ A :=
  Finset.mem_univ _
omit [IsCMField K] in
private theorem complexOffArch (w : InfinitePlace K) (hw : w ∉ A) : w.IsComplex :=
  (hw (Finset.mem_univ w)).elim

variable (w₀ : InfinitePlace K)
local notation "i₀" => (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _) : A) : S ⊕ A)
local notation "D" => orbitDecomposition (F := F) S A i₀
local notation "emb" => orbitEmbedding (F := F) S A i₀

omit [NumberField F] in
/-- Every place of the resulting arithmetic roster is fixed, including the
nonrepresentative cosets of each decomposition subgroup. -/
theorem cmConjugation_mem_orbitCore (j : exceptionalOrbits (F := F) S A) : c ∈ (D j).normalCore := by
  classical
  have fix (i : S ⊕ A) : c • indexedPlace S A i = indexedPlace S A i := by
    cases i with
    | inl w => exact congrArg Sum.inl (Finset.mem_filter.1 w.property).2
    | inr w => exact congrArg Sum.inr (cmConjugation_fixes w.val)
  intro g
  change (g * c * g⁻¹) • orbitPlace S A i₀ j = _
  rw [← (cmConjugation_commutes g).eq, mul_inv_cancel_right]
  exact fix _

variable (T : Set (FinPlace K)) (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
/-- The residual idèles of the fixed-place cone, with the ordinary ray level at T. -/
abbrev cmFixedResidualCoefficient := localizedResidualCoefficient S A T (cmFixedPlaces_stable B hB)
  (stableArch (F := F)) hT (complexOffArch (K := K))

local notation "u" => cmFixedResidualCoefficient B hB T hT

/-- The order of the integral minus Ritter–Weiss module on Σ_c for
this CM field. The exponent uses the actual primes upstairs. The only Tate
data are representatives of the local/global classes and compatibility. -/
theorem cm_fixed_ray_order (hdisj : Disjoint (↑B : Set (FinPlace K)) T) (hfin : T.Finite)
    (z : New.Z2 (galoisClassRep F K)) (p : ∀ j, New.Z2 (orbitLocalRep (F := F) S A i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (D j)) (emb j)) :
    let M := AssembledModule z D p emb h u
    let R := Additive (IdeleRayClassGroup K S T) ⧸ rayNorm (galoisClassRep F K) (rayIdeleSubgroup K S T) c
    Finite (M ⧸ normImage c M) ∧ Nat.card (M ⧸ normImage c M) =
      Nat.card R * 2 ^ ((cmFixedPlaces F B).card + Fintype.card (InfinitePlace K) - 1) := by
  classical
  let : Nonempty (exceptionalOrbits (F := F) S A) := ⟨orbitOf S A i₀⟩
  let roster := exceptionalCosetEquiv S A i₀ (cmFixedPlaces_stable B hB) (stableArch (F := F))
  have hcard : Nat.card (Σ j, (K ≃ₐ[F] K) ⧸ D j) = (cmFixedPlaces F B).card + Fintype.card (InfinitePlace K) := by
    rw [Nat.card_congr roster, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      Finset.card_univ]
  have hST : Disjoint (↑S : Set (FinPlace K)) T :=
    hdisj.mono_left (fun _ hw ↦ (Finset.mem_filter.mp hw).1)
  have H := card_idelic_assembled_minus (K := K) (ρ := galoisClassRep F K) D emb u S A
    (rayIdeleSubgroup K S T) (fun w hw _ ⟨x,hx⟩ ↦ hx ▸ locIdele_mem_rayIdeleSubgroup_of_mem_left hST hw _)
    (translatedPlace S A i₀ (cmFixedPlaces_stable B hB) (stableArch (F := F)))
    (translatedPlace_cover S A i₀ (cmFixedPlaces_stable B hB) (stableArch (F := F)))
    (exceptional_local_range S A i₀ (cmFixedPlaces_stable B hB) (stableArch (F := F)))
    (residualCoefficient_range _ _ _ _ _ _) z p h c cmConjugation_sq
    (cmConjugation_mem_orbitCore B w₀)
  rw [hcard] at H
  let : Finite (IdeleRayClassGroup K S T) := finite_ideleRayClassGroup hfin
  let : Finite (Additive (IdeleRayClassGroup K S T)) := inferInstanceAs (Finite (IdeleRayClassGroup K S T))
  let N := rayNorm (galoisClassRep F K) (rayIdeleSubgroup K S T) c
  let : Finite (Additive (IdeleRayClassGroup K S T) ⧸ N) := Finite.of_surjective _ N.mkQ_surjective
  have hr : Nat.card (Additive (IdeleRayClassGroup K S T) ⧸ N) ≠ 0 := Nat.card_pos.ne'
  exact ⟨Nat.finite_of_card_ne_zero (H ▸ mul_ne_zero hr (by positivity)), H⟩

/-- DKSW (24) and (25) on the same cone. Multiplication by the ordinary real ray
class number expresses the ratio without division or any assumption at the prime two. -/
theorem cm_fixed_cone_class_number (hdisj : Disjoint (↑B : Set (FinPlace K)) T) (hfin : T.Finite)
    (hsmooth : ∀ ζ : Kˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits K T → ζ = 1)
    (z : New.Z2 (galoisClassRep F K)) (p : ∀ j, New.Z2 (orbitLocalRep (F := F) S A i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (D j)) (emb j)) :
    let M := AssembledModule z D p emb h u
    let π := FinPlace.below (maximalRealSubfield K) (L := K)
    Nat.card (M ⧸ normImage c M) * Nat.card (IdeleRayClassGroup (maximalRealSubfield K) (π '' ↑S) (π '' T)) =
      Nat.card (IdeleRayClassGroup K S T) * 2 ^ ((cmFixedPlaces F B).card + Fintype.card (InfinitePlace K) - 1) := by
  classical
  have stable := cmFixedPlaces_stable B hB
  have hs (x) (hx : x ∈ rayIdeleSubgroup K S T) : star x ∈ rayIdeleSubgroup K S T :=
    BrumerStark.CMRay.transport_mem_ray c (stable _) (hT _) (hT _) hx
  have hc := BrumerStark.CMRay.card_ray_eq_minus_mul_real
    (fun w (hw : w ∈ S) ↦ (Finset.mem_filter.1 hw).2) hs hsmooth
  dsimp only at hc
  rw [BrumerStark.CMRay.comap_ray_real («S» := (↑S : Set (FinPlace K))) stable] at hc
  intro M π
  rw [(cm_fixed_ray_order B hB w₀ T hT hdisj hfin z p h).2, hc]
  ac_rfl

end New.OddPart.RitterWeiss.Tate
