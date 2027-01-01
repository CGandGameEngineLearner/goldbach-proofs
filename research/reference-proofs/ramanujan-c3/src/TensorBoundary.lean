import PairEigen
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B)


open TensorProduct in
def TensorBoundary : Prop :=
  ∀ y : V ⊗[ℂ] V, y ≠ 0 → nilSquare P.N y = 0 →
    ∀ z : ℂ, TensorProduct.map (P.r D.frob).val.val (P.r D.frob).val.val y = z • y → ‖z‖ ≤ 1

omit [FiniteDimensional ℂ V] in
theorem primitive_bound (h : TensorBoundary P) {U : Submodule ℂ V} {a : ℂ}
    (ha : PrimitiveValue P U a) : ‖a‖ ≤ 1 := by
  obtain ⟨j,x,_,hx,hm,hn,he⟩ := ha
  have hw := P.covariance D.frob
  have hs : (P.r D.frob).val.val * P.N =
      ((D.half D.frob : ℂ)^2 • P.N) * (P.r D.frob).val.val := by
    rw [← hw,conj_apply,mul_assoc _ ((P.r D.frob).val⁻¹).val,Units.inv_mul,mul_one]
  obtain ⟨y,hy,hk,hz⟩ := primitive_square _ _ P.frobeniusSemisimple _ (Units.ne_zero _) hs
    x j a hx hm hn he
  have hb := h y hy hk _ hz
  rw [norm_pow] at hb
  nlinarith [norm_nonneg a]

theorem bounded_det_unit (A : End ℂ V)
    (hb : ∀ a : ℂ, A.HasEigenvalue a → ‖a‖ ≤ 1) (hd : ‖LinearMap.det A‖ = 1) : UnitRoots A := by
  have h (a : ℂ) (ha : a ∈ A.charpoly.roots) : ‖a‖ ≤ 1 := hb _
    ((End.hasEigenvalue_iff_isRoot_charpoly A a).mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp ha))
  have aux (S : Multiset ℂ) (hs : S ≤ A.charpoly.roots) : ‖S.prod‖ ≤ 1 := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons z S ih =>
      rw [Multiset.prod_cons,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h z
        (Multiset.mem_of_le hs (Multiset.mem_cons_self z S)))).trans
          (ih ((Multiset.le_cons_self S z).trans hs))
  intro x hx z he
  have hz : A.HasEigenvalue z := End.hasEigenvalue_of_hasEigenvector
    (show A.HasEigenvector z x from ⟨End.mem_eigenspace_iff.mpr he,hx⟩)
  have hm := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly A z).mp hz)
  obtain ⟨S,hs⟩ := Multiset.exists_cons_of_mem hm
  have hh := aux S (hs.symm ▸ Multiset.le_cons_self S z)
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly),hs,
    Multiset.prod_cons,norm_mul] at hd
  exact le_antisymm (hb z hz) (by nlinarith [norm_nonneg z])
