import PureIntertwinerAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.UnitaryTransport
open GroupModel Module MeasureTheory
noncomputable section
variable {A H V W : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : H →* End ℂ W}

def stabilizer (π : A →* End ℂ V) (v : V) : Subgroup A where
  carrier := {g | π g v = v}
  one_mem' := by change π 1 v = v;rw [map_one];rfl
  mul_mem' := by
    intro a b ha hb
    change π (a*b) v = v
    rw [map_mul,mul_apply_eq_comp,show π b v = v from hb];exact ha
  inv_mem' := by
    intro a ha
    have e := congrArg (π a⁻¹) (show π a v = v from ha)
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one] at e
    exact e.symm

theorem compact_orbit (K : Subgroup A) (hk : IsCompact (K : Set A)) (v : V) (hv : SmoothVector π v) :
    ∃ (d : ℕ) (t : Fin d → A), 0 < d ∧ (∀ i, t i ∈ K) ∧ ∑ i, π (t i) v ∈ fixedSpace π K := by
  let L := stabilizer π v
  let S := L.comap K.subtype
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : Finite (K ⧸ S) := S.quotient_finite_of_isOpen
    ((show IsOpen (L : Set A) from hv).preimage continuous_subtype_val)
  let e := (Finite.equivFin (K ⧸ S)).symm
  let t (i : Fin (Nat.card (K ⧸ S))) : K := (e i).out
  have ht (i) : (↑(t i) : K ⧸ S) = e i := QuotientGroup.out_eq' _
  refine ⟨_,fun i => (t i).val,Nat.card_pos,fun i => (t i).property,?_⟩
  intro u hu
  let a : K := ⟨u,hu⟩
  let p := e.trans ((MulAction.toPerm a).trans e.symm)
  rw [map_sum]
  conv => rhs;rw [← Equiv.sum_comp p (fun i => π (t i).val v)]
  apply Finset.sum_congr rfl
  intro i _
  have h : (t (p i))⁻¹ * (a * t i) ∈ S := by
    apply QuotientGroup.eq.mp
    rw [ht]
    change e (e.symm (a • e i)) = a • (↑(t i) : K ⧸ S)
    rw [ht,Equiv.apply_symm_apply]
  have z : π ((t (p i)).val⁻¹ * (u * (t i).val)) v = v := h
  have k := congrArg (π (t (p i)).val) z
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left,map_mul,mul_apply_eq_comp] at k
  exact k
