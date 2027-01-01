import Conjectures.LanglandsBridges.Assembly.LeviDirection

namespace LiuEisenstein
open Finset
variable {Λ I : Type} [AddCommGroup Λ] [Fintype I]

/-- The integral multiples needed in fixedLeviDirection already lie in the
coroot lattice. In particular no primitive fundamental coweight is needed. -/
theorem scaledDualDirections (α : I → Λ →+ ℤ) (coroot : I → Λ)
    (A : Matrix I I ℤ) (hA : A.Nondegenerate) (eval : ∀ i j, α i (coroot j) = A i j) :
    ∀ i, ∃ v : Λ, 0 < α i v ∧ ∀ j, j ≠ i → α j v = 0 := by
  classical
  intro i
  let v := ∑ j, A.adjugate j i • coroot j
  have eq (j : I) : α j v = A.det * (if j = i then 1 else 0) := by
    unfold v
    rw [map_sum]
    simp only [map_zsmul, eval, zsmul_eq_mul, Int.cast_id]
    conv_lhs => enter [2, k]; rw [mul_comm]
    change (A * A.adjugate) j i = _
    rw [Matrix.mul_adjugate, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hdet : A.det ≠ 0 := Matrix.nondegenerate_iff_det_ne_zero.mp hA
  rcases lt_or_gt_of_ne hdet with h | h
  · refine ⟨-v, ?_, ?_⟩
    · simpa [eq] using h
    · intro j hj; simp [eq,hj]
  · refine ⟨v, ?_, ?_⟩
    · simpa [eq] using h
    · intro j hj; simp [eq,hj]

/-- A based, finite crystallographic root system supplies nondegeneracy.
The matching condition allows a larger cocharacter lattice with central directions. -/
theorem cartanDirections {ι R M N : Type} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic] (b : P.Base)
    [Fintype b.support] (α : b.support → Λ →+ ℤ) (coroot : b.support → Λ)
    (eval : ∀ i j, α i (coroot j) = P.pairingIn ℤ i j) :
    ∀ i, ∃ v : Λ, 0 < α i v ∧ ∀ j, j ≠ i → α j v = 0 := by
  exact scaledDualDirections α coroot b.cartanMatrix b.cartanMatrix_nondegenerate eval

/-- The normalized tensor row and all its relative exponents arise from the
same invariant integral direction, even for a nontrivial diagram action. -/
theorem cartanFlagInput {ι R M N G Δ : Type} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
    {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic] (b : P.Base)
    [Fintype b.support] (α : b.support → Λ →+ ℤ) (coroot : b.support → Λ)
    (eval : ∀ i j, α i (coroot j) = P.pairingIn ℤ i j)
    [Group Δ] [Fintype Δ] [DistribMulAction Δ Λ] [MulAction Δ b.support]
    (J : Set b.support) (stable : ∀ δ : Δ, ∀ i, δ • i ∈ J ↔ i ∈ J)
    (compat : ∀ δ : Δ, ∀ i x, α i (δ • x) = α (δ⁻¹ • i) x)
    {r d : ℕ} (o : Fin d) (wt : Fin r → Fin d → Λ →+ ℤ)
    (lower : ∀ j l, l ≠ o → ∃ c : b.support → ℕ, (∃ i ∉ J, 0 < c i) ∧
      ∀ x, wt j o x - wt j l x = ∑ i, (c i : ℤ) * α i x)
    {K : Type} [Field K] [Group G] {Γ Q : Subgroup G}
    (ρ : Fin r → Γ →* Matrix (Fin d) (Fin d) K)
    (stab : ∀ g : Γ, g.val ∈ Q ↔ ∀ j l, l ≠ o → ρ j g o l = 0) :
    ∃ v : Λ, (∀ δ : Δ, δ • v = v) ∧ (∀ i ∈ J, α i v = 0) ∧ (∀ i ∉ J, 0 < α i v) ∧
      ∃ (m : ℕ) (t : Fin m) (w : Cosets Γ Q → Fin m → K) (a : Fin m → ℕ)
        (e : Fin m ≃ (Fin r → Fin d)) (pivot : Cosets Γ Q → Fin m) (z : ℤ),
        Function.Injective w ∧ (∀ i, w i (pivot i) = 1) ∧
        (∀ l, w (QuotientGroup.mk (1 : Γ)) l = if l = t then 1 else 0) ∧
        (∀ l, l ≠ t → a l < a t) ∧ (∀ l, (a l : ℤ) = (∑ j, wt j (e l j) v) + z) ∧
        (∀ i l, w i l = (∏ j, ρ j (i.out⁻¹) o (e l j)) /
          (∏ j, ρ j (i.out⁻¹) o (e (pivot i) j))) ∧
        (∀ i, (∏ j, ρ j (i.out⁻¹) o (e (pivot i) j)) ≠ 0) := by
  obtain ⟨v,fix,zero,pos,weights,shift,cast,gap⟩ := integralFlagExponents o α J
    (cartanDirections b α coroot eval) stable compat wt lower
  obtain ⟨m,t,w,a,e,p,inj,piv,seed,high,eq,form,nz⟩ := simultaneousFlagRow ρ o stab weights gap
  refine ⟨v,fix,zero,pos,m,t,w,a,e,p,∑ j, shift j,inj,piv,seed,high,?_,form,nz⟩
  intro l
  rw [eq, Nat.cast_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => cast j _

#print axioms cartanFlagInput
#print axioms scaledDualDirections
#print axioms cartanDirections
end LiuEisenstein
