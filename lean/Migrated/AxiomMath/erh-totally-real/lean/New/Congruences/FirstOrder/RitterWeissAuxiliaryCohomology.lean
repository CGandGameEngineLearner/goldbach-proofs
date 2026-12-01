import New.Congruences.FirstOrder.RitterWeissUpperCohomology
import New.Congruences.FirstOrder.RitterWeissLowerKernel

/-! # Restricting the extra regular summands to a decomposition subgroup

The auxiliary upper source gains one copy of the integral regular module per
unramified orbit. Its restriction has trivial first and second cohomology.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open scoped MonoidAlgebra

variable {D : Type} [Group D] (P : Subgroup D)

private theorem h1_bot (r : D)
    (z : conjImageInS (⊥ : Subgroup D) P r → ℤ[(⊥ : Subgroup D)])
    (hz : ∀ g h, z (g * h) = z g + Representation.leftRegular ℤ (⊥ : Subgroup D) g.val (z h)) :
    ∃ m, ∀ g, z g = Representation.leftRegular ℤ (⊥ : Subgroup D) g.val m - m := by
  have h := hz 1 1
  simp only [one_mul, OneMemClass.coe_one, map_one, one_apply_eq_self] at h
  refine ⟨0, fun g ↦ ?_⟩
  rw [Subsingleton.elim g 1, map_zero, sub_zero]
  exact (add_left_cancel (a := z 1) ((add_zero _).trans h)).symm

private theorem h2_bot (r : D)
    (F : conjImageInS (⊥ : Subgroup D) P r × conjImageInS (⊥ : Subgroup D) P r → ℤ[(⊥ : Subgroup D)]) :
    ∃ c : conjImageInS (⊥ : Subgroup D) P r → ℤ[(⊥ : Subgroup D)], ∀ g h,
      F (g,h) = Representation.leftRegular ℤ (⊥ : Subgroup D) g.val (c h) - c (g * h) + c g := by
  refine ⟨fun _ ↦ F (1,1), fun g h ↦ ?_⟩
  rw [Subsingleton.elim g 1, Subsingleton.elim h 1]
  simp

variable [Fintype D]

/-- Vanishing in both degrees for the restriction of the full regular module
to any subgroup of the layer group. -/
theorem auxiliaryRegular_h1_h2 :
    letI := restrictSubgroupModule P ℤ[D]
    New.Selmer.H1Vanishes ℤ P ℤ[D] ∧ New.Selmer.H2Vanishes ℤ P ℤ[D] := by
  classical
  let S : Subgroup D := ⊥
  let ρ := Representation.leftRegular ℤ S
  let U := (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule
  let _ := restrictSubgroupModule P ℤ[D]
  let _ := restrictSubgroupModule P U
  let e := restrictSubgroupLinearEquiv P ((inducedRegularEquiv S).trans
    (Representation.ofMulActionSelfAsModuleEquiv (k := ℤ) («G» := D)))
  exact ⟨h1Vanishes_of_linearEquiv e (h1Vanishes_ind S P ρ (h1_bot P)),
    h2Vanishes_of_linearEquiv e (h2Vanishes_ind S P ρ fun r F _ ↦ h2_bot P r F)⟩

/-- Restrict the two integral cohomology groups along a subgroup of the
arithmetic Galois group, with the module structure induced by its inclusion. -/
abbrev RestrictionH1H2 (M : Type) [AddCommGroup M] [Module ℤ[D] M] : Prop :=
  letI := restrictSubgroupModule P M
  New.Selmer.H1Vanishes ℤ P M ∧ New.Selmer.H2Vanishes ℤ P M

/-- Adding the regular summands of the chosen unramified roster preserves
the two vanishing conditions needed on the source. -/
theorem restrictionH1H2_of_regular_summands {X M I : Type}
    [AddCommGroup X] [Module ℤ[D] X] [AddCommGroup M] [Module ℤ[D] M]
    (e : X ≃ₗ[ℤ[D]] M × (I → ℤ[D])) (h : RestrictionH1H2 P M) : RestrictionH1H2 P X := by
  let _ := restrictSubgroupModule P X
  let _ := restrictSubgroupModule P M
  let _ := restrictSubgroupModule P ℤ[D]
  let eP := restrictSubgroupLinearEquiv P e
  let iso : X ≃ₗ[ℤ[P]] M × (I → ℤ[D]) :=
    { toFun := eP
      invFun := eP.symm
      left_inv := eP.symm_apply_apply
      right_inv := eP.apply_symm_apply
      map_add' := eP.map_add
      map_smul' := eP.map_smul }
  obtain ⟨h1, h2⟩ := auxiliaryRegular_h1_h2 P
  exact ⟨h1Vanishes_of_linearEquiv iso.symm (h1Vanishes_prod h.1 (h1Vanishes_pi fun _ : I ↦ h1)),
    h2Vanishes_of_linearEquiv iso.symm (h2Vanishes_prod h.2 (h2Vanishes_pi fun _ : I ↦ h2))⟩

/-- Transfer through the surjective enlarged upper comparison, with the
residual and local hypotheses on its original source and the global Tate
hypotheses on its original target. -/
theorem restrictionH1H2_kernel_of_regular_summands {X M C I : Type}
    [AddCommGroup X] [Module ℤ[D] X] [AddCommGroup M] [Module ℤ[D] M]
    [AddCommGroup C] [Module ℤ[D] C] [Fintype P]
    (e : X ≃ₗ[ℤ[D]] M × (I → ℤ[D])) (v : X →ₗ[ℤ[D]] C) (hv : Function.Surjective v)
    (hM : RestrictionH1H2 P M)
    (hC : letI := restrictSubgroupModule P C
      New.Selmer.H1Vanishes ℤ P C ∧ H0TateVanishes P C) : RestrictionH1H2 P (LinearMap.ker v) := by
  let _ := restrictSubgroupModule P X
  let _ := restrictSubgroupModule P C
  let _ := restrictSubgroupModule P (LinearMap.ker v)
  obtain ⟨h1, h2⟩ := restrictionH1H2_of_regular_summands P e hM
  obtain ⟨k1,k2⟩ := h1_h2_ker_of_surjective_of_h0Tate (restrictSubgroupLinearMap P v) hv h1 h2 hC.1 hC.2
  let u := kerRestrictSubgroupEquiv P v
  exact ⟨h1Vanishes_of_linearEquiv u k1, h2Vanishes_of_linearEquiv u k2⟩

variable {X Y V W : Type} [AddCommGroup X] [Module ℤ[D] X]
    [AddCommGroup Y] [Module ℤ[D] Y] [AddCommGroup V] [Module ℤ[D] V]
    [AddCommGroup W] [Module ℤ[D] W]

/-- Vanishing of ordinary cohomology in degrees one and two on the
degree-zero local term of a comparison square. -/
abbrev LocalUpperVanishing (_ : TateSquare ℤ[D] X Y V W) := RestrictionH1H2 P X

/-- The global degree-zero term needs vanishing in ordinary degree one
and Tate degree zero. -/
abbrev GlobalUpperVanishing [Fintype P] (_ : TateSquare ℤ[D] X Y V W) : Prop :=
  letI := restrictSubgroupModule P V
  New.Selmer.H1Vanishes ℤ P V ∧ H0TateVanishes P V

end New.OddPart.RitterWeiss.Tate
