import Lib.ClassField.GaloisCohomology.ContinuousCocycles
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The Tate two-extension of a cocycle

For a finite group, write the integral regular representation in coefficient
coordinates. A two-cocycle acts on the sum of its coefficient module and the
augmentation kernel by an upper triangular action. This constructs the middle
term of DKSW (48), for the global and local choices of fundamental class.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open LinearMap

variable (G : Type*) [Group G] [Fintype G]

/-- Augmentation of an integral group ring in coefficient coordinates. -/
def aug : (G → ℤ) →ₗ[ℤ] ℤ := ∑ i : G, LinearMap.proj i

omit [Group G] in
@[simp] theorem aug_apply (x : G → ℤ) : aug G x = ∑ i, x i := by
  simp [aug]

/-- The integral augmentation lattice. -/
abbrev Delta := ker (aug G)

variable {G}

/-- Left translation of the augmentation lattice. -/
def translate (g : G) : Delta G →ₗ[ℤ] Delta G :=
  ((LinearMap.pi fun i : G ↦ (proj (g⁻¹ * i)).comp (ker (aug G)).subtype) :
      Delta G →ₗ[ℤ] (G → ℤ)).codRestrict _ fun x ↦ by
    change aug G (fun i ↦ x.val (g⁻¹ * i)) = 0
    rw [aug_apply]
    exact (Equiv.sum_comp (Equiv.mulLeft g⁻¹) x.val).trans
      ((aug_apply G x.val).symm.trans x.property)

theorem translate_apply (g : G) (x : Delta G) (i : G) :
    (translate g x).val i = x.val (g⁻¹ * i) := rfl

variable {M : Type*} [AddCommGroup M]

/-- Evaluation of a cochain on an integral divisor. -/
def evaluate (a : G → M) : (G → ℤ) →ₗ[ℤ] M where
  toFun x := ∑ i, x i • a i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' n x := by simp [Finset.smul_sum, smul_smul]

theorem evaluate_translate (a : G → M) (g : G) (x : Delta G) :
    evaluate a (translate g x).val = evaluate (fun i ↦ a (g * i)) x.val := by
  change (∑ i, x.val (g⁻¹ * i) • a i) = ∑ i, x.val i • a (g * i)
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun i ↦ x.val (g⁻¹ * i) • a i)]
  simp

variable [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M]
  {ρ : Representation ℤ G M} (f : New.Z2 ρ)

omit [Fintype G] in
private theorem cocycle_one_left (i : G) : f.val (1, i) = f.val (1, 1) := by
  have h := f.property.2 1 1 i
  simp only [one_mul, map_one, one_apply_eq_self] at h
  exact sub_eq_zero.mp (add_right_cancel (h.symm.trans (zero_add _).symm))

private theorem twist_one (x : Delta G) :
    evaluate (fun i ↦ f.val (1, i)) x.val = 0 := by
  change (∑ i, x.val i • f.val (1, i)) = 0
  simp_rw [cocycle_one_left f]
  rw [← Finset.sum_smul, ← aug_apply G, show aug G x.val = 0 from x.property, zero_smul]

private theorem twist_mul (g h : G) (x : Delta G) :
    evaluate (fun i ↦ f.val (g * h, i)) x.val =
      ρ g (evaluate (fun i ↦ f.val (h, i)) x.val) +
      evaluate (fun i ↦ f.val (g, i)) (translate h x).val := by
  rw [evaluate_translate]
  simp only [evaluate, coe_mk, AddHom.coe_mk, map_sum, map_zsmul]
  simp_rw [f.property.2 g h, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_smul, ← aug_apply G, show aug G x.val = 0 from x.property, zero_smul, sub_zero]
  apply add_comm

/-- The middle term of the Tate extension of `f`, including its group action.
The term of the action involving `f` is essential even though the underlying
sequence of abelian groups splits. -/
def action : Representation ℤ G (M × Delta G) where
  toFun g :=
    ((ρ g).comp (fst ℤ M (Delta G)) +
      (evaluate (fun i ↦ f.val (g, i))).comp ((ker (aug G)).subtype.comp (snd ℤ M (Delta G)))).prod
      ((translate g).comp (snd ℤ M (Delta G)))
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change ρ 1 x.1 + evaluate (fun i ↦ f.val (1,i)) x.2.val = x.1
      simp [twist_one]
    · apply Subtype.ext
      funext i
      change x.2.val (1⁻¹ * i) = _
      simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change ρ (g*h) x.1 + evaluate (fun i ↦ f.val (g*h,i)) x.2.val =
        ρ g (ρ h x.1 + evaluate (fun i ↦ f.val (h,i)) x.2.val) +
        evaluate (fun i ↦ f.val (g,i)) (translate h x.2).val
      rw [map_mul, twist_mul, map_add, add_assoc]
      rfl
    · apply Subtype.ext
      funext i
      change x.2.val ((g*h)⁻¹ * i) = x.2.val (h⁻¹ * (g⁻¹ * i))
      simp [mul_assoc]

/-- Coefficient coordinates for the integral group ring of a finite group. -/
def coordinates (G : Type*) [Fintype G] :
    MonoidAlgebra ℤ G ≃ₗ[ℤ] (G → ℤ) :=
  (MonoidAlgebra.coeffLinearEquiv ℤ).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ G)

omit [TopologicalSpace G] in
theorem coordinates_regular (g : G) (z : MonoidAlgebra ℤ G) (i : G) :
    coordinates G (Representation.leftRegular ℤ G g z) i = coordinates G z (g⁻¹ * i) :=
  Representation.coeff_ofMulAction g z i

/-- Inclusion of the coefficients into the Tate term. -/
def inclusion : ρ.IntertwiningMap (action f) :=
  ⟨inl ℤ M (Delta G), fun g ↦ by
    apply LinearMap.ext
    intro m
    apply Prod.ext
    · change ρ g m = ρ g m + evaluate _ 0
      simp
    · exact (map_zero (translate g)).symm⟩

/-- Differential from the Tate term to the actual integral regular representation. -/
def differential : (action f).IntertwiningMap (Representation.leftRegular ℤ G) :=
  ⟨(coordinates G).symm.toLinearMap ∘ₗ (Delta G).subtype ∘ₗ snd ℤ M (Delta G), fun g ↦ by
    apply LinearMap.ext
    intro x
    apply (coordinates G).injective
    funext i
    change coordinates G ((coordinates G).symm (translate g x.2).val) i =
      coordinates G (Representation.leftRegular ℤ G g ((coordinates G).symm x.2.val)) i
    rw [LinearEquiv.apply_symm_apply, coordinates_regular]
    change x.2.val (g⁻¹ * i) = coordinates G ((coordinates G).symm x.2.val) (g⁻¹ * i)
    rw [LinearEquiv.apply_symm_apply]⟩

/-- Equivariant augmentation to the trivial representation. -/
def augmentation (G : Type*) [Group G] [Fintype G] :
    (Representation.leftRegular ℤ G).IntertwiningMap (Representation.trivial ℤ G ℤ) :=
  ⟨(aug G).comp (coordinates G).toLinearMap, fun g ↦ by
    apply LinearMap.ext
    intro z
    change aug G (coordinates G (Representation.leftRegular ℤ G g z)) = aug G (coordinates G z)
    simp only [aug_apply, coordinates_regular]
    exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (coordinates G z)⟩

theorem inclusion_injective : Function.Injective (inclusion f) :=
  fun _ _ h ↦ congrArg Prod.fst h

theorem exact_inclusion_differential :
    Function.Exact (inclusion f) (differential f) := by
  intro x
  change (coordinates G).symm x.2.val = 0 ↔ ∃ m : M, (m, (0 : Delta G)) = x
  rw [EmbeddingLike.map_eq_zero_iff]
  constructor
  · intro h
    exact ⟨x.1, Prod.ext rfl (Subtype.ext h.symm)⟩
  · rintro ⟨m, rfl⟩
    rfl

theorem exact_differential_augmentation :
    Function.Exact (differential f) (augmentation G) := by
  intro z
  change aug G (coordinates G z) = 0 ↔ ∃ x : M × Delta G, (coordinates G).symm x.2.val = z
  constructor
  · intro hz
    exact ⟨(0, ⟨_, hz⟩), (coordinates G).symm_apply_apply z⟩
  · rintro ⟨x, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    exact x.2.property

omit [TopologicalSpace G] in
theorem augmentation_surjective : Function.Surjective (augmentation G) := by
  classical
  intro n
  refine ⟨(coordinates G).symm (Pi.single 1 n), ?_⟩
  change aug G (coordinates G ((coordinates G).symm _)) = n
  simp [Pi.single_apply]

section Bar

open Classical in
/-- The bar element [g] − [1] in the augmentation ideal. -/
def bar (g : G) : Delta G :=
  ⟨Pi.single g 1 - Pi.single 1 1, by simp [mem_ker, Pi.single_apply]⟩

omit [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M] in
theorem evaluate_bar (a : G → M) (g : G) :
    evaluate a (bar g).val = a g - a 1 := by
  classical
  change evaluate a (Pi.single g 1 - Pi.single 1 1) = _
  rw [map_sub]
  simp [evaluate, Pi.single_apply, ite_smul]

omit [TopologicalSpace G] in
private theorem translate_bar (g h : G) : translate g (bar h) + bar g = bar (g * h) := by
  classical
  apply Subtype.ext
  funext i
  change (bar h).val (g⁻¹ * i) + (bar g).val i = (bar (g * h)).val i
  simp only [bar, Pi.sub_apply, Pi.single_apply]
  simp only [inv_mul_eq_iff_eq_mul, mul_one]
  abel

omit [Fintype G] in
private theorem cocycle_one_right (g : G) : f.val (g, 1) = ρ g (f.val (1, 1)) := by
  simpa using f.property.2 g 1 1

/-- Lift of the standard bar 1-cocycle to the extension. The constant first
coordinate also handles unnormalized representatives. -/
def barLift (g : G) : M × Delta G := (f.val (1, 1), bar g)

/-- The boundary of the lifted bar cochain recovers the supplied cocycle. -/
theorem barLift_coboundary (g h : G) :
    action f g (barLift f h) - barLift f (g * h) + barLift f g = inclusion f (f.val (g, h)) := by
  apply Prod.ext
  · change ρ g (f.val (1, 1)) + evaluate (fun i ↦ f.val (g, i)) (bar h).val -
      f.val (1, 1) + f.val (1, 1) = f.val (g, h)
    rw [evaluate_bar, ← cocycle_one_right]
    abel
  · change translate g (bar h) - bar (g * h) + bar g = 0
    rw [← translate_bar]
    abel

end Bar

end New.OddPart.RitterWeiss.Tate
