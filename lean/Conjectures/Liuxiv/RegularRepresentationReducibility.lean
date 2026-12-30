import Conjectures.Liuxiv.ChevalleyChar0TensorSs
import Conjectures.Liuxiv.RegularRepresentationJordan
import Conjectures.Liuxiv.UnipotentRadicalCriterion

/-!
# Complete reducibility under regular changes of representation

Liu, 2612.0205v2, Setting 2.1 and Proposition 2.5, Step 2 (pp. 7–10, 15–16).
In the complex model, realize polynomials in coefficients and inverse coefficients
using Chevalley's tensor theorem. Each coefficient of the new action may have a
different witness. Right translation places them all in a common semisimple module.
-/

namespace Liuxiv.RegularRepresentationReducibility

open RegularRepresentationJordan FiniteIndexCompleteReducibility CommutingTwistReducibility
open ParameterTransferReductivity FunctorialityFromReciprocity WeilGroupDegree LGroupHomomorphism
open SemidirectProduct UnipotentRadicalCriterion Representation

variable {D V U : Type} [Group D] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]

def SemisimpleCoefficient (f : D → ℂ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (σ : Representation ℂ D W) (w : W) (l : Module.Dual ℂ W),
    IsSemisimpleModule (MonoidAlgebra ℂ D) σ.asModule ∧ f = fun g => l (σ g w)

omit [FiniteDimensional ℂ V] in
private theorem cr_iff (R : Representation ℂ D V) :
    IsCompletelyReducibleOn R ⊤ ↔ IsSemisimpleModule (MonoidAlgebra ℂ D) R.asModule := by
  rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  constructor
  · intro h
    constructor
    intro X
    obtain ⟨Y, hy, hp⟩ := h X.toSubmodule (fun g _ _ hx => X.apply_mem_toSubmodule g hx)
    let Z : Subrepresentation R := ⟨Y, fun g v hv => hy g trivial v hv⟩
    exact ⟨Z, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hp.inf_eq_bot),
      codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hp.sup_eq_top)⟩
  · intro h X hx
    let Y : Subrepresentation R := ⟨X, fun g v hv => hx g trivial v hv⟩
    obtain ⟨Z, hp⟩ := exists_isCompl Y
    exact ⟨Z.toSubmodule, fun g _ _ hv => Z.apply_mem_toSubmodule g hv,
      disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hp.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hp.sup_eq_top)⟩

theorem coefficient_realization (R : Representation ℂ D V)
    (hs : IsCompletelyReducibleOn R ⊤) (f : D → ℂ) (hf : f ∈ coefficientAlgebra R) :
    SemisimpleCoefficient f := by
  have hr := (cr_iff R).mp hs
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, l, rfl | rfl⟩ := hx
    · exact ⟨V, inferInstance, inferInstance, inferInstance, R, v, l, hr, rfl⟩
    · have hd := (Conjectures.Liuxiv.ChevalleyChar0TensorSs D V V R R hr hr).2.1
      exact ⟨Module.Dual ℂ V, inferInstance, inferInstance, inferInstance, R.dual, l, Module.Dual.eval ℂ V v, hd, rfl⟩
  | algebraMap c =>
    refine ⟨ℂ, inferInstance, inferInstance, inferInstance, Representation.trivial ℂ D ℂ, c, LinearMap.id, ?_, rfl⟩
    apply (cr_iff _).mp
    intro X _
    obtain ⟨Y, hy⟩ := exists_isCompl X
    exact ⟨Y, fun _ _ _ hv => hv, hy⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨W, _, _, _, A, x, l, ha, rfl⟩ := hx
    obtain ⟨Z, _, _, _, B, y, m, hb, rfl⟩ := hy
    exact ⟨W × Z, inferInstance, inferInstance, inferInstance, A.prod B, (x, y), l.coprod m, Chevalley.gsProd ha hb, rfl⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨W, _, _, _, A, x, l, ha, rfl⟩ := hx
    obtain ⟨Z, _, _, _, B, y, m, hb, rfl⟩ := hy
    have ht := (Conjectures.Liuxiv.ChevalleyChar0TensorSs D W Z A B ha hb).1
    refine ⟨TensorProduct ℂ W Z, inferInstance, inferInstance, inferInstance, A.tprod B, TensorProduct.tmul ℂ x y,
      TensorProduct.lift (l.smulRight m), ht, ?_⟩
    funext g
    simp [Representation.tprod_apply]

/-- Translation on the argument makes each coefficient map equivariant. -/
private def shifts (D : Type) [Group D] : Representation ℂ D (D → ℂ) where
  toFun g := LinearMap.pi fun x => LinearMap.proj (R := ℂ) (φ := fun _ : D => ℂ) (x * g)
  map_one' := by ext f x; change f (x * 1) = f x; rw [mul_one]
  map_mul' g h := by ext f x; change f (x * (g * h)) = f (x * g * h); rw [mul_assoc]

private def coefficients (S : Representation ℂ D V) (l : Module.Dual ℂ V) :
    S.asModule →ₗ[MonoidAlgebra ℂ D] (shifts D).asModule :=
  IntertwiningMap.equivLinearMapAsModule S (shifts D)
    ⟨LinearMap.pi (fun g => l.comp (S g)), fun g => by
      ext x t
      change l (S t (S g x)) = l (S (t * g) x)
      rw [map_mul]
      rfl⟩

/-- Sum of all semisimple submodules of the right translation representation. -/
private noncomputable def core (D : Type) [Group D] : Submodule (MonoidAlgebra ℂ D) (shifts D).asModule :=
  ⨆ X ∈ {Y : Submodule (MonoidAlgebra ℂ D) (shifts D).asModule |
    IsSemisimpleModule (MonoidAlgebra ℂ D) Y}, X

private theorem mem_core {f : D → ℂ} (hf : SemisimpleCoefficient f) :
    f ∈ core D := by
  obtain ⟨W, _, _, _, A, w, l, ha, rfl⟩ := hf
  let F := coefficients A l
  have hle : F.range ≤ core D :=
    le_biSup (fun X => X) (show IsSemisimpleModule (MonoidAlgebra ℂ D) F.range from
      IsSemisimpleModule.range F)
  exact hle ⟨w, rfl⟩

theorem completely_reducible_iff_coefficients (S : Representation ℂ D U) :
    IsCompletelyReducibleOn S ⊤ ↔
      ∀ (u : U) (l : Module.Dual ℂ U), SemisimpleCoefficient (fun g => l (S g u)) := by
  constructor
  · intro hs u l
    exact ⟨U, inferInstance, inferInstance, inferInstance, S, u, l, (cr_iff S).mp hs, rfl⟩
  intro h
  have : IsSemisimpleModule (MonoidAlgebra ℂ D) (core D) :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
      (p := fun X => X) (fun _ hx => hx)
  -- Evaluation at the identity recovers the coordinates, so this finite family separates points.
  let b := Module.finBasis ℂ U
  let F (i : Fin (Module.finrank ℂ U)) : S.asModule →ₗ[MonoidAlgebra ℂ D] core D :=
    (coefficients S (b.coord i)).codRestrict (core D) fun x => mem_core (h x (b.coord i))
  apply (cr_iff S).mpr
  apply IsSemisimpleModule.of_injective (M := Fin (Module.finrank ℂ U) → core D)
    (LinearMap.pi F)
  intro x y he
  apply b.ext_elem
  intro i
  have ht := congrArg (fun u : core D => (show D → ℂ from u.val) 1) (congrFun he i)
  change b.coord i (S 1 x) = b.coord i (S 1 y) at ht
  rw [map_one] at ht
  exact ht

theorem regular_completely_reducible (R : Representation ℂ D V) (S : Representation ℂ D U)
    (hf : RegularOver R S) (hs : IsCompletelyReducibleOn R ⊤) :
    IsCompletelyReducibleOn S ⊤ := by
  apply (completely_reducible_iff_coefficients S).mpr
  exact fun u l => coefficient_realization R hs _ (hf u l)

theorem regular_restriction {A : Type} [Group A] (R : Representation ℂ D V)
    (S : Representation ℂ D U) (hf : RegularOver R S) (q : A →* D)
    (hs : IsCompletelyReducibleOn (R.comp q) ⊤) :
    IsCompletelyReducibleOn (S.comp q) ⊤ := by
  refine regular_completely_reducible (R.comp q) (S.comp q) ?_ hs
  intro u l
  change (fun a => l (S (q a) u)) ∈ coefficientAlgebra (R.comp q)
  have ht : ∀ f ∈ coefficientAlgebra R, (fun a => f (q a)) ∈ coefficientAlgebra (R.comp q) := by
    intro f h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      apply Algebra.subset_adjoin
      obtain ⟨v, m, rfl | rfl⟩ := hx
      · exact ⟨v, m, Or.inl rfl⟩
      · exact ⟨v, m, Or.inr (by simp)⟩
    | algebraMap c => exact (coefficientAlgebra _).algebraMap_mem c
    | add _ _ _ _ h₁ h₂ => exact (coefficientAlgebra _).add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact (coefficientAlgebra _).mul_mem h₁ h₂
  exact ht _ (hf u l)

variable {Γ Δ G H : Type} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))

theorem regular_transfer
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1) (m : ℕ) (hm : 0 < m)
    (hpm : p (w₁ ^ m) = 1) (hfin : Finite ((geomSubgroup c).map (alphaHom c p φG φH d)))
    (ρ : weilSubgroup c →* G ⋊[φG] Δ) (hρ : ∀ w, (ρ w).right = p w)
    (B : G ⋊[φG] Δ →* Module.End ℂ V) (T : H ⋊[φH] Δ →* Module.End ℂ U)
    (hf : RegularOver (B.comp inl) ((T.comp inl).comp d.f))
    (hs : IsCompletelyReducibleOn (B.comp ρ) ⊤)
    (ht : (T (inl (a1 c p φG φH d w₁ m))).IsSemisimple) :
    IsCompletelyReducibleOn (T.comp (transferParam p φG φH d ρ hρ)) ⊤ ∧
      TrivialUnipotentRadical (T.comp (transferParam p φG φH d ρ hρ)) := by
  -- Restrict the source before applying the regular change on the connected factor.
  have hsub := restrict_normal (B.comp ρ) p.ker hs
  have h0 : IsCompletelyReducibleOn ((B.comp inl).comp (kernelPart c p φG ρ hρ)) ⊤ := by
    have he : (B.comp inl).comp (kernelPart c p φG ρ hρ) = (B.comp ρ).comp p.ker.subtype := by
      ext x : 1
      apply congrArg B
      ext
      · rfl
      · exact (hρ x.val |>.trans x.property).symm
    rw [he]
    intro X hx
    obtain ⟨Y, hy, hp⟩ := hsub X (fun x h => hx ⟨x, h⟩ trivial)
    exact ⟨Y, fun x _ => hy x.val x.property, hp⟩
  have hr := regular_restriction _ _ hf (kernelPart c p φG ρ hρ) h0
  have hfull := transfer_completely_reducible c p φG φH d w₁ hw₁ m hm hpm hfin ρ hρ T hr ht
  exact ⟨hfull, radical_trivial _ hfull⟩

end Liuxiv.RegularRepresentationReducibility
