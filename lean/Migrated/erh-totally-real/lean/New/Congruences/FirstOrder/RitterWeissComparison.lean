import New.Congruences.FirstOrder.RitterWeissTate

/-!
# Comparison of local and global Tate terms

A coefficient map and compatible degree-two classes give a map of Tate
two-extensions. Induction from the decomposition group then gives the
equivariant square of DKSW (52).
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open LinearMap
variable {G H : Type*} [Group G] [Group H] (φ : G →* H)

/-- The map on integral group rings induced by a group homomorphism. -/
def regularMap : (Representation.leftRegular ℤ G).IntertwiningMap
    ((Representation.leftRegular ℤ H).comp φ) :=
  ⟨(MonoidAlgebra.mapDomainRingHom ℤ φ).toAddMonoidHom.toIntLinearMap, fun g ↦ by
    apply LinearMap.ext
    intro z
    change MonoidAlgebra.mapDomainRingHom ℤ φ (Representation.leftRegular ℤ G g z) =
      Representation.leftRegular ℤ H (φ g) (MonoidAlgebra.mapDomainRingHom ℤ φ z)
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp [map_add, hx, hy]
    | single i n =>
      change MonoidAlgebra.mapDomain φ (Representation.ofMulAction ℤ G G g (.single i n)) =
        Representation.ofMulAction ℤ H H (φ g) (MonoidAlgebra.mapDomain φ (.single i n))
      simp [smul_eq_mul]⟩

variable [Fintype G] [Fintype H] {N : Type*} [AddCommGroup N]

omit [Group G] in
private theorem coordinates_single [DecidableEq G] (i : G) (n : ℤ) :
    coordinates G (MonoidAlgebra.single i n) = Pi.single i n :=
  Finsupp.linearEquivFunOnFinite_single ℤ ℤ G i n

omit [Group G] in
private theorem evaluate_single (a : G → N) [DecidableEq G] (i : G) (n : ℤ) :
    evaluate a (Pi.single i n) = n • a i := by
  simp [evaluate, Pi.single_apply, ite_smul]

/-- Evaluating after pushforward is evaluation on the pulled-back cochain. -/
theorem evaluate_regularMap (a : H → N) (z : MonoidAlgebra ℤ G) :
    evaluate a (coordinates H (regularMap φ z)) = evaluate (a ∘ φ) (coordinates G z) := by
  classical
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single i n =>
    change evaluate a (coordinates H (MonoidAlgebra.mapDomain φ (.single i n))) = _
    simp [MonoidAlgebra.mapDomain_single, coordinates_single, evaluate_single]

theorem augmentation_regularMap (z : MonoidAlgebra ℤ G) :
    augmentation H (regularMap φ z) = augmentation G z := by
  classical
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single i n =>
    change aug H (coordinates H (MonoidAlgebra.mapDomain φ (.single i n))) =
      aug G (coordinates G (.single i n))
    simp [MonoidAlgebra.mapDomain_single, coordinates_single, Pi.single_apply]

/-- Pushforward on augmentation ideals. -/
def deltaMap : Delta G →ₗ[ℤ] Delta H :=
  ((coordinates H).toLinearMap ∘ₗ (regularMap φ).toLinearMap ∘ₗ
    (coordinates G).symm.toLinearMap ∘ₗ (Delta G).subtype).codRestrict _ fun x ↦ by
      change augmentation H (regularMap φ ((coordinates G).symm x.val)) = 0
      rw [augmentation_regularMap]
      change aug G (coordinates G ((coordinates G).symm x.val)) = 0
      rw [LinearEquiv.apply_symm_apply]
      exact x.property

theorem evaluate_deltaMap (a : H → N) (x : Delta G) :
    evaluate a (deltaMap φ x).val = evaluate (a ∘ φ) x.val := by
  change evaluate a (coordinates H (regularMap φ ((coordinates G).symm x.val))) = _
  rw [evaluate_regularMap, LinearEquiv.apply_symm_apply]

private theorem coordinates_translate (g : G) (x : Delta G) :
    (coordinates G).symm (translate g x).val =
      Representation.leftRegular ℤ G g ((coordinates G).symm x.val) := by
  apply (coordinates G).injective
  funext i
  rw [LinearEquiv.apply_symm_apply, coordinates_regular, LinearEquiv.apply_symm_apply]
  rfl

theorem deltaMap_translate (g : G) (x : Delta G) :
    deltaMap φ (translate g x) = translate (φ g) (deltaMap φ x) := by
  apply Subtype.ext
  funext i
  change coordinates H (regularMap φ ((coordinates G).symm (translate g x).val)) i =
    coordinates H (regularMap φ ((coordinates G).symm x.val)) ((φ g)⁻¹ * i)
  rw [coordinates_translate, (regularMap φ).isIntertwining]
  apply coordinates_regular

variable {M : Type*} [AddCommGroup M] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace N] [DiscreteTopology N]
  {ρ : Representation ℤ G M} {σ : Representation ℤ H N} (f : New.Z2 ρ) (F : New.Z2 σ)
  (u : ρ.IntertwiningMap (σ.comp φ)) (c : G → N)
  (hc : ∀ g h, F.val (φ g, φ h) = u (f.val (g, h)) + (σ (φ g) (c h) - c (g*h) + c g))

include hc in
private theorem comparison_twist (g : G) (x : Delta G) :
    evaluate (fun j ↦ F.val (φ g, j)) (deltaMap φ x).val =
      u (evaluate (fun i ↦ f.val (g, i)) x.val) + σ (φ g) (evaluate c x.val) -
      evaluate c (translate g x).val := by
  rw [evaluate_deltaMap, evaluate_translate]
  simp only [evaluate, coe_mk, AddHom.coe_mk, Function.comp_apply, map_sum, map_zsmul]
  simp_rw [hc, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_smul, ← aug_apply G, show aug G x.val = 0 from x.property, zero_smul]
  abel

/-- The local-to-global map between the Tate terms, including the cochain
correction for arbitrary compatible representatives. -/
def comparison : (action f).IntertwiningMap ((action F).comp φ) :=
  ⟨((u.toLinearMap ∘ₗ fst ℤ M (Delta G)) -
    evaluate c ∘ₗ (Delta G).subtype ∘ₗ snd ℤ M (Delta G)).prod
    (deltaMap φ ∘ₗ snd ℤ M (Delta G)), fun g ↦ by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · change u (ρ g x.1 + evaluate (fun i ↦ f.val (g,i)) x.2.val) -
          evaluate c (translate g x.2).val =
          σ (φ g) (u x.1 - evaluate c x.2.val) +
            evaluate (fun j ↦ F.val (φ g,j)) (deltaMap φ x.2).val
        rw [map_add, u.isIntertwining, map_sub, comparison_twist φ f F u c hc]
        change σ (φ g) (u x.1) + _ - _ = _
        abel
      · exact deltaMap_translate φ g x.2⟩

theorem comparison_inclusion (m : M) :
    comparison φ f F u c hc (inclusion f m) = inclusion F (u m) := by
  apply Prod.ext
  · change u m - evaluate c 0 = u m
    simp
  · exact map_zero (deltaMap φ)

theorem comparison_differential (x : M × Delta G) :
    differential F (comparison φ f F u c hc x) = regularMap φ (differential f x) :=
  (coordinates H).symm_apply_apply _

section Classes

variable (j : G →ₜ* H) (v : ρ.IntertwiningMap (σ.comp j.toMonoidHom))

/-- Compatibility of the fundamental classes in precisely the native continuous
cohomology group of the local group with global coefficients. -/
def CompatibleClasses : Prop :=
  New.pairMapH2 (ρ := σ) (ρ' := σ.comp j.toMonoidHom) j LinearMap.id (fun _ _ ↦ rfl)
      (Submodule.Quotient.mk F) =
    New.pairMapH2 (ρ := ρ) (ρ' := σ.comp j.toMonoidHom) (.id G) v.toLinearMap v.isIntertwining
      (Submodule.Quotient.mk f)

omit [Fintype G] [Fintype H] in
theorem exists_comparison_cochain (h : CompatibleClasses f F j v) :
    ∃ c : G → N, Continuous c ∧ ∀ g i,
      F.val (j g, j i) = v (f.val (g, i)) + (σ (j g) (c i) - c (g*i) + c g) := by
  obtain ⟨c, hcont, hc⟩ := (Submodule.Quotient.eq _).mp h
  refine ⟨c, hcont, fun g i ↦ ?_⟩
  have he := hc g i
  change F.val (j g, j i) - v (f.val (g, i)) = σ (j g) (c i) - c (g*i) + c g at he
  rw [← he]
  abel

end Classes

end New.OddPart.RitterWeiss.Tate
