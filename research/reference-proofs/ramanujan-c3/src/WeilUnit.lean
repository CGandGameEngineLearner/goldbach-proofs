import UnitSpan
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (φ : W × SL →* B.G)

def weilAction : W →* End ℂ V := (Units.coeHom _).comp (weilUnits φ)

omit [FiniteDimensional ℂ V] in
theorem complete_inertia (h : Completes P φ) (i : D.degree.ker) :
    weilAction φ i.val = (P.r i.val).val.val := by
  have e := h.1.1 i.val
  have he : D.half i.val = 1 := halfNorm_inertia _ _ _ i
  rw [he,map_one] at e
  exact congrArg (fun a : B.G => a.val.val) e

theorem bounded_iff_frobenius (h : Completes P φ) :
    BoundedWeil (B := B) φ ↔ UnitSpan (weilAction φ D.frob) := by
  refine ⟨fun hb => bounded_unit_span (weilAction φ) hb D.frob,?_⟩
  intro hs x l
  let I := inertiaImage P.r D.degree.ker
  have : Finite I := P.inertiaFinite
  choose C hC using fun a : I => bounded_powers (weilAction φ) D.frob hs x (l.comp a.val.val.val)
  obtain ⟨R,hR⟩ := (Set.finite_range C).bddAbove
  refine ⟨R,fun w => ?_⟩
  let k := (D.degree w).toAdd
  let i : D.degree.ker := ⟨w * (D.frob ^ k)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    simp [D.degree_frob,k]⟩
  let a : I := ⟨P.r i.val,⟨i,rfl⟩⟩
  have hw : w = i.val * D.frob ^ k := (inv_mul_cancel_right _ _).symm
  change ‖l (weilAction φ w x)‖ ≤ R
  rw [hw,map_mul,mul_apply_eq_comp,complete_inertia P φ h]
  exact (hC a k).trans (hR (Set.mem_range_self a))

theorem pure_iff_frobenius :
    PureZero P ↔ ∃ ψ : W × SL →* B.G,
      Completes P ψ ∧ UnitSpan (weilAction ψ D.frob) := by
  exact exists_congr fun ψ => and_congr_right fun h => bounded_iff_frobenius P ψ h
