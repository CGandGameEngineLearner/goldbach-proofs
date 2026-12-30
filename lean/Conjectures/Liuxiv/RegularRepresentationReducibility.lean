import Conjectures.Liuxiv.ChevalleyChar0TensorSs
import Conjectures.Liuxiv.RegularRepresentationJordan
import Conjectures.Liuxiv.UnipotentRadicalCriterion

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
private theorem module_iff (R : Representation ℂ D V) :
    IsCompletelyReducibleOn R ⊤ ↔ IsSemisimpleModule (MonoidAlgebra ℂ D) R.asModule := by
  rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  constructor
  · intro h
    constructor
    intro X
    obtain ⟨Y, hy, hc⟩ := h X.toSubmodule (fun g _ _ hx => X.apply_mem_toSubmodule g hx)
    let T : Subrepresentation R := ⟨Y, fun g _ hx => hy g (Subgroup.mem_top _) _ hx⟩
    exact ⟨T, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
      codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩
  · intro h X hx
    let T : Subrepresentation R := ⟨X, fun g _ hv => hx g (Subgroup.mem_top _) _ hv⟩
    obtain ⟨Y, hc⟩ := exists_isCompl T
    exact ⟨Y.toSubmodule, fun g _ _ hv => Y.apply_mem_toSubmodule g hv,
      disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.sup_eq_top)⟩

theorem coefficient_realization (R : Representation ℂ D V)
    (hs : IsCompletelyReducibleOn R ⊤) (f : D → ℂ) (hf : f ∈ coefficientAlgebra R) :
    SemisimpleCoefficient f := by
  have hr := (module_iff R).mp hs
  refine Algebra.adjoin_induction (p := fun x _ => SemisimpleCoefficient x) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨v, l, rfl | rfl⟩
    · exact ⟨V, inferInstance, inferInstance, inferInstance, R, v, l, hr, rfl⟩
    · exact ⟨Module.Dual ℂ V, inferInstance, inferInstance, inferInstance, R.dual, l,
        Module.Dual.eval ℂ V v, (Conjectures.Liuxiv.ChevalleyChar0TensorSs D V V R R hr hr).2.1, rfl⟩
  · intro c
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, Representation.trivial ℂ D ℂ,
      c, LinearMap.id, Chevalley.gsTriv D, rfl⟩
  · rintro _ _ _ _ ⟨X, _, _, _, P, x, l, hp, rfl⟩ ⟨Y, _, _, _, Q, y, m, hq, rfl⟩
    exact ⟨X × Y, inferInstance, inferInstance, inferInstance, P.prod Q, (x, y),
      l.coprod m, Chevalley.gsProd hp hq, rfl⟩
  · rintro _ _ _ _ ⟨X, _, _, _, P, x, l, hp, rfl⟩ ⟨Y, _, _, _, Q, y, m, hq, rfl⟩
    refine ⟨TensorProduct ℂ X Y, inferInstance, inferInstance, inferInstance, P.tprod Q,
      TensorProduct.tmul ℂ x y, (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map l m),
      (Conjectures.Liuxiv.ChevalleyChar0TensorSs D X Y P Q hp hq).1, ?_⟩
    funext g
    rw [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.map_tmul]
    rfl

-- Right translation makes each coefficient map an intertwiner.
private noncomputable def shifts (D : Type) [Group D] : Representation ℂ D (D → ℂ) where
  toFun g := LinearMap.pi fun t => LinearMap.proj (t * g)
  map_one' := by ext f t; change f (t * 1) = f t; rw [mul_one]
  map_mul' g h := by ext f t; change f (t * (g * h)) = f (t * g * h); rw [mul_assoc]

omit [FiniteDimensional ℂ V] in
private noncomputable def coeffMap (R : Representation ℂ D V) (l : Module.Dual ℂ V) :
    R.asModule →ₗ[MonoidAlgebra ℂ D] (shifts D).asModule :=
  IntertwiningMap.equivLinearMapAsModule R (shifts D)
    ⟨LinearMap.pi fun g => l.comp (R g), fun g => by
      apply LinearMap.ext
      intro v
      funext t
      change l (R t (R g v)) = l (R (t * g) v)
      rw [map_mul]; rfl⟩

private theorem realize_into_sum (S : Representation ℂ D U)
    (h : ∀ (u : U) (l : Module.Dual ℂ U), SemisimpleCoefficient (fun g => l (S g u))) :
    IsSemisimpleModule (MonoidAlgebra ℂ D) S.asModule := by
  let s := {N : Submodule (MonoidAlgebra ℂ D) (shifts D).asModule |
    IsSemisimpleModule (MonoidAlgebra ℂ D) N}
  let L := ⨆ N ∈ s, N
  have hL : IsSemisimpleModule (MonoidAlgebra ℂ D) L :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (p := id) (s := s) (fun _ hn => hn)
  have hm (l : Module.Dual ℂ U) (u : S.asModule) : coeffMap S l u ∈ L := by
    obtain ⟨W, _, _, _, P, w, m, hp, he⟩ := h (S.asModuleEquiv u) l
    have hn : (coeffMap P m).range ∈ s := IsSemisimpleModule.range (coeffMap P m)
    have hle : (coeffMap P m).range ≤ L := by
      unfold L
      exact le_iSup_of_le (coeffMap P m).range (le_iSup_of_le hn le_rfl)
    apply hle
    exact ⟨P.asModuleEquiv.symm w, he.symm⟩
  let b := Module.finBasis ℂ U
  let F : S.asModule →ₗ[MonoidAlgebra ℂ D] (Fin (Module.finrank ℂ U) → L) :=
    LinearMap.pi fun i => (coeffMap S (b.coord i)).codRestrict L (hm _)
  refine IsSemisimpleModule.of_injective (M := Fin (Module.finrank ℂ U) → L) F ?_
  intro x y he
  apply S.asModuleEquiv.injective
  apply b.ext_elem
  intro i
  have eq := congrFun (congrArg (shifts D).asModuleEquiv (congrArg Subtype.val (congrFun he i))) 1
  change b.coord i (S 1 (S.asModuleEquiv x)) = b.coord i (S 1 (S.asModuleEquiv y)) at eq
  rw [map_one] at eq
  exact eq

theorem completely_reducible_iff_coefficients (S : Representation ℂ D U) :
    IsCompletelyReducibleOn S ⊤ ↔
      ∀ (u : U) (l : Module.Dual ℂ U), SemisimpleCoefficient (fun g => l (S g u)) := by
  constructor
  · exact fun h u l => coefficient_realization S h _ (Algebra.subset_adjoin ⟨u, l, Or.inl rfl⟩)
  · exact fun h => (module_iff S).mpr (realize_into_sum S h)

theorem regular_completely_reducible (R : Representation ℂ D V) (S : Representation ℂ D U)
    (hf : RegularOver R S) (hs : IsCompletelyReducibleOn R ⊤) :
    IsCompletelyReducibleOn S ⊤ :=
  (completely_reducible_iff_coefficients S).mpr fun u l => coefficient_realization R hs _ (hf u l)

theorem regular_restriction {A : Type} [Group A] (R : Representation ℂ D V)
    (S : Representation ℂ D U) (hf : RegularOver R S) (q : A →* D)
    (hs : IsCompletelyReducibleOn (R.comp q) ⊤) :
    IsCompletelyReducibleOn (S.comp q) ⊤ := by
  apply regular_completely_reducible (R.comp q) _ _ hs
  intro u l
  let α : (D → ℂ) →ₐ[ℂ] (A → ℂ) := AlgHom.pi (fun a => Pi.evalAlgHom ℂ _ (q a))
  have hle : coefficientAlgebra R ≤ (coefficientAlgebra (R.comp q)).comap α := by
    apply Algebra.adjoin_le
    rintro _ ⟨v, m, rfl | rfl⟩
    · exact Algebra.subset_adjoin (s := {a | ∃ (v : V) (l : Module.Dual ℂ V),
        a = (fun g => l (R (q g) v)) ∨ a = (fun g => l (R (q g⁻¹) v))}) ⟨v, m, Or.inl rfl⟩
    · apply Algebra.subset_adjoin
      refine ⟨v, m, Or.inr ?_⟩
      funext g
      change m (R ((q g)⁻¹) v) = m (R (q g⁻¹) v)
      rw [map_inv q]
  exact hle (hf u l)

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
  have hker := restrict_normal (B.comp ρ) p.ker hs
  have he (x : p.ker) : inl (kernelPart c p φG ρ hρ x) = ρ x.val :=
    SemidirectProduct.ext rfl ((hρ x.val).trans x.property).symm
  have hsrc : IsCompletelyReducibleOn ((B.comp inl).comp (kernelPart c p φG ρ hρ)) ⊤ := by
    intro X hx
    obtain ⟨Y, hy, hc⟩ := hker X (by
      intro w hw u hu
      have h := hx ⟨w, hw⟩ (Subgroup.mem_top _) u hu
      simp only [MonoidHom.comp_apply, he] at h
      exact h)
    refine ⟨Y, ?_, hc⟩
    intro w _ u hu
    simp only [MonoidHom.comp_apply, he]
    exact hy w.val w.property u hu
  have hreg := regular_restriction (B.comp inl) ((T.comp inl).comp d.f) hf
    (kernelPart c p φG ρ hρ) hsrc
  have h := transfer_completely_reducible c p φG φH d w₁ hw₁ m hm hpm hfin ρ hρ T hreg ht
  exact ⟨h, radical_trivial _ h⟩

end Liuxiv.RegularRepresentationReducibility
