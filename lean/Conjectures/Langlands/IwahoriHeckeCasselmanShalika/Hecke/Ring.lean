
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Operator
import Mathlib.Algebra.Algebra.Defs

/-! Multiplication on Mathlib's Hecke coset module. Structures are opt-in locally. -/


noncomputable section
namespace LFInfra.Hecke

open scoped Pointwise Classical

variable {G : Type*} [Group G] {Δ : Submonoid G} {H J K L : Subgroup G}
variable {R : Type*} [CommSemiring R]

open scoped Hecke

def mixed [IsHeckeTriple Δ H J] [IsHeckeTriple Δ J K] :
    HeckeCosetModule Δ H J R →ₗ[R] HeckeCosetModule Δ J K R →ₗ[R] HeckeCosetModule Δ H K R :=
  ((convolution.comp expand).compl₂ expand).compr₂ (descend Δ)

theorem expand_mixed [IsHeckeTriple Δ H J] [IsHeckeTriple Δ J K]
    [IsHeckeTriple Δ H K] (f : HeckeCosetModule Δ H J R) (g : HeckeCosetModule Δ J K R) :
    expand (mixed f g) = conv (expand f) (expand g) :=
  expand_descend _ (supported_conv (expand_supported f) (expand_supported g))

theorem mixed_assoc [IsHeckeTriple Δ H J] [IsHeckeTriple Δ J K] [IsHeckeTriple Δ K L]
    (f : HeckeCosetModule Δ H J R) (g : HeckeCosetModule Δ J K R) (h : HeckeCosetModule Δ K L R) :
    letI := IsHeckeTriple.trans (Δ := Δ) (H₁ := H) (H₂ := J) (H₃ := K)
    letI := IsHeckeTriple.trans (Δ := Δ) (H₁ := J) (H₂ := K) (H₃ := L)
    mixed (mixed f g) h = mixed f (mixed g h) := by
  have := IsHeckeTriple.trans (Δ := Δ) (H₁ := H) (H₂ := J) (H₃ := K)
  have := IsHeckeTriple.trans (Δ := Δ) (H₁ := J) (H₂ := K) (H₃ := L)
  have := IsHeckeTriple.trans (Δ := Δ) (H₁ := H) (H₂ := J) (H₃ := L)
  apply expand_injective
  rw [expand_mixed, expand_mixed, expand_mixed, expand_mixed, conv_assoc]

theorem action_mixed {V : Type*} [AddCommMonoid V] [Module R V] (ρ : Representation R G V)
    [IsHeckeTriple Δ H J] [IsHeckeTriple Δ J K]
    (f : HeckeCosetModule Δ H J R) (g : HeckeCosetModule Δ J K R) :
    letI := IsHeckeTriple.trans (Δ := Δ) (H₁ := H) (H₂ := J) (H₃ := K)
    action ρ (mixed f g) = (action ρ f).comp (action ρ g) := by
  have := IsHeckeTriple.trans (Δ := Δ) (H₁ := H) (H₂ := J) (H₃ := K)
  change operator ρ (expand (mixed f g)) = _
  rw [expand_mixed, operator_conv]
  rfl

def identity (Δ : Submonoid G) (H : Subgroup G) (R : Type*) [CommSemiring R] :
    HeckeRing Δ H R := basisElt R H H (1 : Δ)

theorem expand_identity [IsHeckeTriple Δ H H] :
    expand (identity Δ H R) = unitKernel R H := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  rw [identity, basis_apply]
  change (if q ∈ pieces H H 1 then (1 : R) else 0) =
    Finsupp.single (QuotientGroup.mk 1) 1 q
  rw [Finsupp.single_apply]
  have eq : q ∈ pieces H H 1 ↔ QuotientGroup.mk 1 = q := by
    rw [pieces_eq_orbit]
    constructor
    · rintro ⟨a, rfl⟩
      change (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk (a.val * 1)
      rw [QuotientGroup.eq, inv_one, one_mul, mul_one]
      exact a.property
    · rintro rfl
      exact MulAction.mem_orbit_self _
  simp only [eq]

theorem identity_mixed [IsHeckeTriple Δ H J] [IsHeckeTriple Δ H H]
    (f : HeckeCosetModule Δ H J R) : mixed (identity Δ H R) f = f := by
  apply expand_injective
  rw [expand_mixed, expand_identity, unit_conv]

theorem mixed_identity [IsHeckeTriple Δ H J] [IsHeckeTriple Δ J J]
    (f : HeckeCosetModule Δ H J R) : mixed f (identity Δ J R) = f := by
  apply expand_injective
  rw [expand_mixed, expand_identity, conv_unit]

scoped instance heckeSemiring (Δ : Submonoid G) (H : Subgroup G)
    (R : Type*) [CommSemiring R] [IsHeckeTriple Δ H H] : Semiring (HeckeRing Δ H R) where
  __ := (inferInstance : AddCommMonoid (HeckeCosetModule Δ H H R))
  one := identity Δ H R
  mul := fun f g => mixed f g
  one_mul := identity_mixed
  mul_one := mixed_identity
  mul_assoc := mixed_assoc
  zero_mul f := LinearMap.congr_fun (map_zero mixed) f
  mul_zero f := map_zero (mixed f)
  left_distrib f := map_add (mixed f)
  right_distrib f g h := LinearMap.congr_fun (map_add mixed f g) h

scoped instance heckeRing (Δ : Submonoid G) (H : Subgroup G)
    (R : Type*) [CommRing R] [IsHeckeTriple Δ H H] : Ring (HeckeRing Δ H R) where
  __ := heckeSemiring Δ H R
  __ := (inferInstance : AddCommGroup (HeckeCosetModule Δ H H R))



scoped instance heckeAlgebra (Δ : Submonoid G) (H : Subgroup G)
    (R : Type*) [CommSemiring R] [IsHeckeTriple Δ H H] : Algebra R (HeckeRing Δ H R) :=
  Algebra.ofModule (fun r f g => LinearMap.congr_fun (map_smul mixed r f) g)
    (fun r f g => map_smul (mixed f) r g)

theorem expand_mul [IsHeckeTriple Δ H H] (f g : HeckeRing Δ H R) :
    expand (f * g) = conv (expand f) (expand g) := expand_mixed f g

theorem expand_one [IsHeckeTriple Δ H H] :
    expand (1 : HeckeRing Δ H R) = unitKernel R H := expand_identity

end LFInfra.Hecke
