import Conjectures.LanglandsBridges.Assembly.FlagShell

namespace LiuEisenstein
variable {G K : Type} [Group G] [Field K] {Γ Q : Subgroup G} {m : ℕ}

/-- Specialize the rational row method of BridgeV1AdelicFlagHeightAndGrowth
 to the actual inverted quotient representatives used in `series`. The identity
 class has a prescribed pivot even when `Quotient.out` does not choose 1. -/
theorem cosetFlagRow (o : Fin m) (ρ : Γ →* Matrix (Fin m) (Fin m) K)
    (stab : ∀ a : Γ, a.val ∈ Q ↔ ∀ j, j ≠ o → ρ a o j = 0) :
    ∃ (w : Cosets Γ Q → Fin m → K) (pivot : Cosets Γ Q → Fin m),
      Function.Injective w ∧ (∀ i, w i (pivot i) = 1) ∧
      (∀ i j, w i j = ρ (i.out⁻¹) o j / ρ (i.out⁻¹) o (pivot i)) ∧
      (∀ i, ρ (i.out⁻¹) o (pivot i) ≠ 0) ∧
      (∀ j, w (QuotientGroup.mk (1 : Γ)) j = if j = o then 1 else 0) := by
  classical
  have nz (i : Cosets Γ Q) : ∃ k, ρ (i.out⁻¹) o k ≠ 0 := by
    by_contra! h
    have e : (ρ (i.out⁻¹) * ρ i.out) o o = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun k _ => by rw [h k, zero_mul])] at e
    exact zero_ne_one e
  choose k hk using nz
  let w := fun (i : Cosets Γ Q) (j : Fin m) => ρ (i.out⁻¹) o j / ρ (i.out⁻¹) o (k i)
  refine ⟨w,k,?_,fun i => div_self (hk i),fun _ _ => rfl,hk,?_⟩
  · intro i j hij
    have prop : ∀ l, ρ (i.out⁻¹) o l =
        (ρ (i.out⁻¹) o (k i) / ρ (j.out⁻¹) o (k j)) * ρ (j.out⁻¹) o l := by
      intro l
      have he : ρ (i.out⁻¹) o l / ρ (i.out⁻¹) o (k i) =
          ρ (j.out⁻¹) o l / ρ (j.out⁻¹) o (k j) := congrFun hij l
      rw [div_eq_iff (hk i)] at he
      rw [he]; ring
    have rel : i.out⁻¹ * j.out ∈ Q.subgroupOf Γ := by
      refine (stab (i.out⁻¹ * j.out)).2 ?_
      intro l hl
      rw [map_mul, Matrix.mul_apply]
      rw [Finset.sum_congr rfl fun e _ => by rw [prop e, mul_assoc], ← Finset.mul_sum,
          ← Matrix.mul_apply, ← map_mul, inv_mul_cancel, map_one, Matrix.one_apply_ne hl.symm, mul_zero]
    have eq : (QuotientGroup.mk i.out : Cosets Γ Q) = QuotientGroup.mk j.out :=
      QuotientGroup.eq.mpr rel
    exact i.out_eq.symm.trans (eq.trans j.out_eq)
  · let i : Cosets Γ Q := QuotientGroup.mk (1 : Γ)
    have hi : (QuotientGroup.mk i.out : Cosets Γ Q) = QuotientGroup.mk (1 : Γ) := i.out_eq
    have mem : i.out⁻¹ ∈ Q.subgroupOf Γ := by
      simpa using (QuotientGroup.eq.mp hi)
    have h := (stab (i.out⁻¹)).mp mem
    have pivot : k i = o := by_contra fun hn => hk i (h _ hn)
    intro j
    change w i j = _
    by_cases hj : j = o
    · rw [ite_eq_left hj, hj, ← pivot]
      exact div_self (hk i)
    · simp [w,hj,h _ hj]

#print axioms cosetFlagRow
end LiuEisenstein
