import Lib.CM.ReflexPolarization
import Lib.ClassField.Global.ExistenceTheorem

/-! # The reflex norm on Artin symbols

The image of the global units of the reflex field is finite: its elements
are integral and have absolute value one in every complex embedding. Hence
taking the closure of the principal ideles in the source introduces no
additional reflex norms. This gives the *principal*, rather than just
topologically principal, ambiguity in Milne, Complex Multiplication, 9.9. -/

noncomputable section
open NumberField QuotientGroup Set
open scoped Classical

namespace New

private theorem isQuotientMap_globalArtin {K : Type} [Field K] [NumberField K] [Algebra K Ω]
    (Γ : Type) [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] :
    Topology.IsQuotientMap (artinMap (K := K) Γ) :=
  ((artinMap (K := K) Γ).isOpenMap_of_sigmaCompact (artinMap_surjective Γ)
    continuous_artinMap).isQuotientMap continuous_artinMap (artinMap_surjective Γ)

/-- The kernel of the finite Artin map lies in the closure of the principal ideles. -/
theorem artin_ker_le_principal_closure (K : Type) [Field K] [NumberField K] [Algebra K Ω] :
    (artinMap Gal(Ω/K)).ker ≤ (principalIdele (K := K)).range.topologicalClosure := by
  let H := (principalIdele (K := K)).range.topologicalClosure
  have : IsClosed (H : Set (𝔸f K)ˣ) := Subgroup.isClosed_topologicalClosure _
  obtain ⟨μ, _, hμ⟩ := exists_comp_artinMap Gal(Ω/K) (mk' H) continuous_mk fun x _ ↦
    (eq_one_iff _).mpr ((principalIdele (K := K)).range.le_topologicalClosure ⟨x,rfl⟩)
  intro a ha
  apply (eq_one_iff _).mp
  exact (hμ a 1 (by simpa only [QuotientGroup.mk_one] using (MonoidHom.mem_ker.mp ha))).symm.trans (map_one μ)

private theorem image_closure_mem_map {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [TopologicalSpace H] [T1Space H]
    (f : G →* H) (hf : Continuous f) (P U : Subgroup G) (ho : U.IsOpen)
    (hfin : (f '' ((U : Set G) ∩ P)).Finite) {a : G} (ha : a ∈ P.topologicalClosure) :
    f a ∈ P.map f := by
  let V := {b : G | a / b ∈ U}
  have hV : IsOpen V := ho.preimage (show Continuous (fun b : G ↦ a / b) by fun_prop)
  obtain ⟨b, hub, hb⟩ := mem_closure_iff.mp ha V hV (by simp [V])
  have ha' : a / b ∈ closure ((U : Set G) ∩ P) :=
    ho.inter_closure ⟨hub,P.topologicalClosure.div_mem ha (P.le_topologicalClosure hb)⟩
  obtain ⟨c, hc, he⟩ := hfin.isClosed.closure_eq ▸
    (image_closure_subset_closure_image hf ⟨a / b, ha', rfl⟩)
  refine ⟨c*b,P.mul_mem hc.2 hb,?_⟩
  rw [map_mul, he, map_div, div_mul_cancel]

namespace CMType
variable (E : Type) [Field E] [CMType E] (baseEmb : E →ₐ[ℚ] galoisClosureC E)
local notation "R" => reflexField E
local notation "N" => reflexFiniteNorm E baseEmb

/-- The reflex norms of principal ideles which are units at all finite places
form a finite set. No choice of generators of the unit lattice is needed. -/
theorem finite_reflexNorm_global_units :
    ((Units.map N) '' ((idelesUnitOff (K := R) ∅ : Set (𝔸f R)ˣ) ∩ ((principalIdele (K := R)).range : Set (𝔸f R)ˣ))).Finite := by
  apply Set.Finite.of_finite_image (f := Units.val) _ Units.val_injective.injOn
  apply ((Embeddings.finite_of_norm_le E ℂ 1).image (algebraMap E (𝔸f E))).subset
  rintro _ ⟨_, ⟨_, ⟨hu, x, rfl⟩, rfl⟩, rfl⟩
  rw [idelesUnitOff_empty] at hu
  let u : (𝓞 R)ˣ := {
    val := ⟨x.val,algebraMap_mem_Ô.mp hu.1⟩
    inv := ⟨(x⁻¹).val,algebraMap_mem_Ô.mp hu.2⟩
    val_inv := Subtype.ext x.val_inv
    inv_val := Subtype.ext x.inv_val }
  let y := reflexNorm E baseEmb x.val
  refine ⟨y,⟨?_,?_⟩,(reflexFiniteNorm_diagonal E baseEmb x.val).symm⟩
  · exact algebraMap_mem_Ô.mp ((reflexFiniteNorm_diagonal E baseEmb x.val) ▸
      reflexFiniteNorm_integral E baseEmb hu.1)
  · intro φ
    have hp := congrArg (fun z : E ↦ ‖φ z‖) (reflexNorm_mul_star E baseEmb x.val)
    have hnorm : |Algebra.norm ℚ x.val| = 1 := NumberField.Units.norm R u
    simp only [map_mul, norm_mul, map_star_complex, norm_star, RingHom.map_rat_algebraMap] at hp
    change ‖φ y‖ * ‖φ y‖ = _ at hp
    have hr : |(Algebra.norm ℚ x.val : ℝ)| = 1 := by exact_mod_cast hnorm
    change ‖φ y‖ * ‖φ y‖ = ‖(Algebra.norm ℚ x.val : ℂ)‖ at hp
    rw [Complex.norm_ratCast, hr] at hp
    nlinarith [norm_nonneg (φ y)]

variable [Algebra (reflexField E) Ω]

/-- Two representatives of the same Artin symbol have reflex norms differing
by the reflex norm of one actual global element of the reflex field. -/
theorem exists_principal_reflexNorm_of_artin_eq (a b : (𝔸f R)ˣ)
    (h : artinMap Gal(Ω/R) a = artinMap Gal(Ω/R) b) :
    ∃ x : Rˣ, a.map N = principalIdele (x.map (reflexNorm E baseEmb)) * b.map N := by
  have ha := artin_ker_le_principal_closure R
    (show a / b ∈ (artinMap Gal(Ω/R)).ker by rw [MonoidHom.mem_ker, map_div, h, div_self'])
  obtain ⟨_, ⟨x,rfl⟩, he⟩ := image_closure_mem_map (Units.map N)
    ((continuous_reflexFiniteNorm E baseEmb).units_map _) _ _ (isOpen_idelesUnitOff ∅)
    (finite_reflexNorm_global_units E baseEmb) ha
  refine ⟨x,?_⟩
  rw [reflexFiniteNorm_principalIdele, map_div] at he
  rw [he, div_mul_cancel]

/-- The idelic value on the abelianized Galois group. The quotient uses the
actual diagonal field units, without taking a topological closure. The input
Artin map uses the library's inverse-arithmetic Frobenius convention. -/
def idelicReflexClass : TopologicalAbelianization Gal(Ω/(reflexField E)) →*
    (𝔸f E)ˣ ⧸ (principalIdele (K := E)).range :=
  (artinMap Gal(Ω/(reflexField E))).liftOfSurjective (artinMap_surjective _) ⟨
    (mk' _).comp (Units.map N), by
      intro a ha
      obtain ⟨x,hx⟩ := exists_principal_reflexNorm_of_artin_eq E baseEmb a 1
        (by rw [map_one]; exact ha)
      exact (eq_one_iff _).mpr ⟨_,by simpa using hx.symm⟩⟩

theorem idelicReflexClass_artin (a : (𝔸f R)ˣ) :
    idelicReflexClass E baseEmb (artinMap Gal(Ω/(reflexField E)) a) = QuotientGroup.mk (a.map N) :=
  (artinMap Gal(Ω/(reflexField E))).liftOfRightInverse_comp_apply _ _ _ a

@[fun_prop] theorem continuous_idelicReflexClass : Continuous (idelicReflexClass E baseEmb) := by
  apply (isQuotientMap_globalArtin (K := reflexField E) Gal(Ω/(reflexField E))).continuous_iff.mpr
  exact (continuous_mk.comp ((continuous_reflexFiniteNorm E baseEmb).units_map _)).congr
    fun x ↦ (idelicReflexClass_artin E baseEmb x).symm

variable [Algebra E Ω]

/-- The unique homomorphism on abelianized Galois groups induced by the
marked CM type (Milne 9.8). -/
def reflexGaloisNorm : TopologicalAbelianization Gal(Ω/(reflexField E)) →*
    TopologicalAbelianization Gal(Ω/E) :=
  (QuotientGroup.lift _ (artinMap Gal(Ω/E)) (by
    rintro _ ⟨x,rfl⟩
    exact artinMap_principalIdele_eq_one_of_isTotallyPositive
      (Cohomology.isTotallyPositive_of_isTotallyComplex x.val))).comp (idelicReflexClass E baseEmb)

theorem reflexGaloisNorm_artin (a : (𝔸f R)ˣ) :
    reflexGaloisNorm E baseEmb (artinMap Gal(Ω/(reflexField E)) a) =
      artinMap Gal(Ω/E) (a.map N) := by
  rw [reflexGaloisNorm, MonoidHom.comp_apply, idelicReflexClass_artin]
  rfl

theorem reflexGaloisNorm_unique (f : TopologicalAbelianization Gal(Ω/(reflexField E)) →*
    TopologicalAbelianization Gal(Ω/E))
    (h : ∀ a, f (artinMap Gal(Ω/(reflexField E)) a) = artinMap Gal(Ω/E) (a.map N)) :
    f = reflexGaloisNorm E baseEmb := by
  apply MonoidHom.ext
  intro g
  obtain ⟨a,rfl⟩ := artinMap_surjective Gal(Ω/(reflexField E)) g
  exact (h a).trans (reflexGaloisNorm_artin E baseEmb a).symm

end CMType
end New
