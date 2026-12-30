import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Folding along the diagonal
Jihao Liu, liuxiv:2612.0205v2, Lemmas 10.11–10.12, Theorem 10.13 and
Corollary 10.14 (pp. 116–124). The comparison and Gysin inputs to Step 5
are stated explicitly in Thm1013Step5Data.
-/

namespace Liuxiv.FoldingDiagonalProjection

universe u v u₁ u₂

/-- Ordered product, with index zero on the left. -/
def finProd {A : Type u} [Monoid A] : ∀ {n : ℕ}, (Fin n → A) → A
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun j => f j.succ)

def diagProj {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (fold : Fin m → Module.End R M) : Module.End R M :=
  finProd (fun i => 1 - fold i)

def stratumProj {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (fold : Fin m → Module.End R M) (I : Finset (Fin m)) : Module.End R M :=
  finProd (fun i => if i ∈ I then 1 - fold i else fold i)

def ringHomToEnd {R : Type u} [CommRing R] (f : R →+* R) : Module.End ℤ R :=
  f.toAddMonoidHom.toIntLinearMap

section Decomposition

variable {A : Type u} [Ring A] {n : ℕ}

private theorem ordered_comm (x : A) (f : Fin n → A)
    (h : ∀ i, Commute x (f i)) : Commute x (finProd f) := by
  induction n with
  | zero => exact Commute.one_right _
  | succ n ih =>
    rw [finProd]
    exact (h 0).mul_right (ih (fun j => f j.succ) (fun j => h j.succ))

/-- Move a multiplier up to one designated factor, leaving the product ordered. -/
private theorem ordered_at (x : A) (f : Fin n → A)
    (h : ∀ i, Commute x (f i)) (i : Fin n) (b : Bool)
    (hi : x * f i = if b then 0 else f i) :
    x * finProd f = if b then 0 else finProd f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [finProd]
    cases i using Fin.cases with
    | zero =>
      rw [← mul_assoc, hi]
      cases b <;> simp
    | succ i =>
      rw [← mul_assoc, (h 0).eq, mul_assoc,
        ih (fun j => f j.succ) (fun j => h j.succ) i hi]
      cases b <;> simp

/-- Distributivity for two choices at each index, without a commutative ring. -/
private theorem sum_choices (f : Fin n → Bool → A)
    (h : ∀ i, f i true + f i false = 1) :
    ∑ b : Fin n → Bool, finProd (fun i => f i (b i)) = 1 := by
  induction n with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    let step := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    have split (b : Bool × (Fin n → Bool)) :
        finProd (fun i => f i (step b i)) =
          f 0 b.1 * finProd (fun j => f j.succ (b.2 j)) := by
      rw [finProd]
      simp [step, Fin.consEquiv]
    rw [← Equiv.sum_comp step, Fintype.sum_prod_type]
    simp_rw [split, ← Finset.mul_sum, ih (fun j => f j.succ) (fun j => h j.succ)]
    simpa only [mul_one, Fintype.sum_bool] using h 0

private def boolSubsets (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun I i := decide (i ∈ I)
  invFun b := Finset.univ.filter fun i => b i
  left_inv I := Finset.ext fun i => by simp
  right_inv b := funext fun i => by simp

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  {m : ℕ} (fold : Fin m → Module.End R M)

private theorem sum_strata : ∑ I, stratumProj fold I = 1 := by
  let f (i : Fin m) (b : Bool) := if b then 1 - fold i else fold i
  refine (Fintype.sum_equiv (boolSubsets m) (stratumProj fold)
    (fun b => finProd fun i => f i (b i)) ?_).trans (sum_choices f ?_)
  · intro I
    apply congrArg (@finProd _ _ m)
    funext i
    by_cases h : i ∈ I <;> simp [f, boolSubsets, h]
  · intro i
    exact sub_add_cancel _ _

variable (hidem : ∀ i, fold i * fold i = fold i)
    (hcomm : ∀ i j, Commute (fold i) (fold j))

include hidem hcomm in
private theorem fold_stratum (i : Fin m) (I : Finset (Fin m)) :
    let P := stratumProj fold I
    Commute (fold i) P ∧ fold i * P = if i ∈ I then 0 else P := by
  let f (j : Fin m) := if j ∈ I then 1 - fold j else fold j
  have hc (j : Fin m) : Commute (fold i) (f j) := by
    dsimp [f]
    split
    · exact (Commute.one_right _).sub_right (hcomm i j)
    · exact hcomm i j
  have hi : fold i * f i = if decide (i ∈ I) then 0 else f i := by
    by_cases h : i ∈ I <;> simp [f, h, mul_sub, hidem]
  refine ⟨ordered_comm _ _ hc, ?_⟩
  simpa only [decide_eq_true_eq, stratumProj, f] using ordered_at _ _ hc i _ hi

include hidem hcomm in
private theorem different_strata (I J : Finset (Fin m)) (hne : I ≠ J) :
    stratumProj fold I * stratumProj fold J = 0 := by
  have h : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := by
    by_contra! h
    exact hne (Finset.ext h)
  obtain ⟨i, hi⟩ := h
  have hI := fold_stratum fold hidem hcomm i I
  have hJ := fold_stratum fold hidem hcomm i J
  have mid : (if i ∈ I then 0 else stratumProj fold I) * stratumProj fold J =
      stratumProj fold I * (if i ∈ J then 0 else stratumProj fold J) := by
    rw [← hI.2, ← hJ.2, hI.1.eq, mul_assoc]
  by_cases h₁ : i ∈ I
  · have h₂ : i ∉ J := fun h₂ => hi (iff_of_true h₁ h₂)
    simpa [h₁, h₂] using mid.symm
  · have h₂ : i ∈ J := by
      by_contra hn
      exact hi (iff_of_false h₁ hn)
    simpa [h₁, h₂] using mid

end Decomposition

theorem lemma10_12_part1_idempotent_decomposition {R : Type u} {M : Type v}
    [CommRing R] [AddCommGroup M] [Module R M] {m : ℕ} (fold : Fin m → Module.End R M)
    (hidem : ∀ i : Fin m, fold i * fold i = fold i)
    (hcomm : ∀ i j : Fin m, Commute (fold i) (fold j)) :
    (∀ I : Finset (Fin m), stratumProj fold I * stratumProj fold I = stratumProj fold I) ∧
    (∀ I J : Finset (Fin m), I ≠ J → stratumProj fold I * stratumProj fold J = 0) ∧
    (∑ I : Finset (Fin m), stratumProj fold I = 1) ∧
    (∀ i : Fin m, fold i = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => i ∉ I),
      stratumProj fold I) ∧
    (diagProj fold = stratumProj fold Finset.univ ∧
      diagProj fold * diagProj fold = diagProj fold ∧
      ∀ i : Fin m, fold i * diagProj fold = 0 ∧ diagProj fold * fold i = 0) := by
  have orth := different_strata fold hidem hcomm
  have idem (I : Finset (Fin m)) : stratumProj fold I * stratumProj fold I =
      stratumProj fold I := by
    calc
      _ = ∑ J, stratumProj fold I * stratumProj fold J :=
        (Finset.sum_eq_single_of_mem I (Finset.mem_univ I)
          (fun J _ h => orth I J (Ne.symm h))).symm
      _ = _ := by rw [← Finset.mul_sum, sum_strata, mul_one]
  have hd : diagProj fold = stratumProj fold Finset.univ := by
    simp [diagProj, stratumProj]
  refine ⟨idem, orth, sum_strata fold, ?_, hd, ?_, ?_⟩
  · intro i
    rw [Finset.sum_filter]
    calc
      _ = ∑ I, fold i * stratumProj fold I := by rw [← Finset.mul_sum, sum_strata, mul_one]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro I _
        rw [(fold_stratum fold hidem hcomm i I).2]
        by_cases hi : i ∈ I <;> simp [hi]
  · rw [hd]
    exact idem _
  · intro i
    rw [hd]
    have h := fold_stratum fold hidem hcomm i Finset.univ
    rw [← h.1.eq, h.2, ite_eq_left (Finset.mem_univ _)]
    exact ⟨rfl, rfl⟩


private theorem monoFixedByProduct {R : Type u} [CommRing R] {m : ℕ}
    (f : Fin m → Module.End ℤ R) (x : R) (hx : ∀ i, f i x = 0) :
    diagProj f x = x := by
  unfold diagProj
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [finProd, mul_apply_eq_comp, ih (fun j => f j.succ) (fun j => hx j.succ)]
    exact show x - f 0 x = x by rw [hx, sub_zero]

private theorem monoKilledByProduct {R : Type u} [CommRing R] {m : ℕ}
    (f : Fin m → Module.End ℤ R) (hcomm : ∀ i j, Commute (f i) (f j))
    (x : R) (i : Fin m) (hx : f i x = x) : diagProj f x = 0 := by
  unfold diagProj
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [finProd]
    cases i using Fin.cases with
    | zero =>
      have hc : Commute (1 - f 0) (finProd (fun j : Fin m => 1 - f j.succ)) := by
        apply ordered_comm
        intro j
        exact (Commute.one_left _).sub_left
          ((Commute.one_right _).sub_right (hcomm 0 j.succ))
      have he : (1 - f 0) x = 0 := show x - f 0 x = 0 by rw [hx, sub_self]
      rw [hc.eq, mul_apply_eq_comp, he, map_zero]
    | succ j =>
      rw [mul_apply_eq_comp,
        ih (fun a => f a.succ) (fun a b => hcomm a.succ b.succ) j hx, map_zero]

theorem lemma10_12_part3_monomial_sieve {m : ℕ} {R : Type u} [CommRing R]
    (fold : Fin m → (R →+* R)) (N : Fin m → R)
    (hkill : ∀ i : Fin m, fold i (N i) = 0) (k : Fin m → ℕ)
    (hall : ∀ j : Fin m, 1 ≤ k j) :
    diagProj (fun i => ringHomToEnd (fold i)) (∏ j : Fin m, N j ^ k j) =
      ∏ j : Fin m, N j ^ k j := by
  apply monoFixedByProduct
  intro i
  change fold i (∏ j : Fin m, N j ^ k j) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [map_pow, hkill, zero_pow (Nat.ne_of_gt (hall i))]

theorem lemma10_12_part3_monomial_missing_zero {m : ℕ} {R : Type u} [CommRing R]
    (fold : Fin m → (R →+* R))
    (hcomm : ∀ i j : Fin m, Commute (ringHomToEnd (fold i)) (ringHomToEnd (fold j)))
    (N : Fin m → R) (hfix : ∀ i j : Fin m, j ≠ i → fold i (N j) = N j)
    (k : Fin m → ℕ) (i₀ : Fin m) (hk0 : k i₀ = 0) :
    diagProj (fun i => ringHomToEnd (fold i)) (∏ j : Fin m, N j ^ k j) = 0 := by
  refine monoKilledByProduct _ hcomm _ i₀ ?_
  change fold i₀ (∏ j : Fin m, N j ^ k j) = _
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [map_pow]
  by_cases h : j = i₀
  · rw [h, hk0, pow_zero, pow_zero]
  · rw [hfix i₀ j h]

theorem lemma10_12_part3_multinomial_factorial {m : ℕ} {R : Type u} [CommRing R]
    (fold : Fin m → (R →+* R))
    (hcomm : ∀ i j : Fin m, Commute (ringHomToEnd (fold i)) (ringHomToEnd (fold j)))
    (N : Fin m → R) (hkill : ∀ i : Fin m, fold i (N i) = 0)
    (hfix : ∀ i j : Fin m, j ≠ i → fold i (N j) = N j) :
    diagProj (fun i => ringHomToEnd (fold i)) ((∑ j : Fin m, N j) ^ m) =
      (m.factorial : ℤ) • (∏ j : Fin m, N j) := by
  let D := diagProj (fun i => ringHomToEnd (fold i))
  have hon : D (∏ j : Fin m, N j) = ∏ j : Fin m, N j := by
    simpa only [pow_one] using
      lemma10_12_part3_monomial_sieve fold N hkill (fun _ => 1) (fun _ => le_rfl)
  let e : Equiv.Perm (Fin m) → (Fin m → Fin m) := fun σ => σ
  have he : Function.Injective e := by
    intro σ τ h
    exact Equiv.ext (fun i => congrFun h i)
  have hoff : ∀ p ∉ Set.range e, D (∏ j : Fin m, N (p j)) = 0 := by
    intro p hp
    have hns : ¬ Function.Surjective p := by
      intro h
      exact hp ⟨Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr h, h⟩, rfl⟩
    obtain ⟨i, hi⟩ := not_forall.mp hns
    refine monoKilledByProduct _ hcomm _ i ?_
    change fold i (∏ j : Fin m, N (p j)) = _
    rw [map_prod]
    exact Finset.prod_congr rfl (fun j _ => hfix i (p j) (fun h => hi ⟨j, h⟩))
  rw [Fintype.sum_pow, map_sum]
  have hsum := Fintype.sum_of_injective e he (fun _ => ∏ j : Fin m, N j)
    (fun p => D (∏ j : Fin m, N (p j))) hoff (by
      intro σ
      change (∏ j : Fin m, N j) = D (∏ j : Fin m, N (σ j))
      rw [Equiv.prod_comp σ N, hon])
  rw [← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    natCast_zsmul]

/-- The factorial from the diagonal projection times the product of doubled root heights. -/
def eigenScalar {Φ : Type u₁} [Fintype Φ] (ht : Φ → ℤ) : ℤ :=
  ((Fintype.card Φ).factorial : ℤ) * ∏ β : Φ, (2 * ht β)

theorem lemma10_12_part3_eigenScalar_ne_zero {Φ : Type u₁} [Fintype Φ] (ht : Φ → ℤ)
    (hht : ∀ β : Φ, ht β ≠ 0) :
    eigenScalar ht ≠ 0 ∧
    (∀ (k : Type u) [Field k] [CharZero k], ((eigenScalar ht : ℤ) : k) ≠ 0) ∧
    (Even (Fintype.card Φ) → (∏ β : Φ, (-2 * ht β)) = ∏ β : Φ, (2 * ht β)) := by
  have h : eigenScalar ht ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun β _ => mul_ne_zero (by decide) (hht β))
  refine ⟨h, fun _ _ _ => Int.cast_ne_zero.mpr h, ?_⟩
  intro he
  simp only [neg_mul, Finset.prod_neg, Finset.card_univ, he.neg_one_pow, one_mul]

/-- Untwist the diagonal action by applying the inverse group element at each index. -/
def cor10_14_step1_regular_rep_untwist {Z : Type u₁} {U : Type u₂} [Group Z] [MulAction Z U] :
    (Z → U) ≃ (Z → U) where
  toFun h z := z⁻¹ • h z
  invFun h z := z • h z
  left_inv h := funext fun z => smul_inv_smul z (h z)
  right_inv h := funext fun z => inv_smul_smul z (h z)

theorem cor10_14_step1_regular_rep_untwist_equivariant {Z : Type u₁} {U : Type u₂}
    [Group Z] [MulAction Z U] (g : Z) (h : Z → U) :
    cor10_14_step1_regular_rep_untwist (fun z => g • h (g⁻¹ * z)) =
      fun z => cor10_14_step1_regular_rep_untwist h (g⁻¹ * z) := by
  funext z
  change z⁻¹ • g • h (g⁻¹ * z) = (g⁻¹ * z)⁻¹ • h (g⁻¹ * z)
  rw [mul_inv_rev, inv_inv, mul_smul]

/-- Input for the last contradiction in Theorem 10.13 and the deduction of Corollary 10.14. -/
structure Thm1013Step5Data (Φ : Type u₁) (RepZ : Type u₂) (k : Type u) (V1Space : Type v)
    [Fintype Φ] [Field k] [CharZero k] [AddCommGroup V1Space] [Module k V1Space] where
  ht : Φ → ℤ
  ht_ne_zero : ∀ β : Φ, ht β ≠ 0
  V1_nonzero : ∃ v : V1Space, v ≠ 0
  KZero : Prop
  vanFWZero : RepZ → Prop
  AsZero : Prop
  gys_eRho_zero : Prop
  eRho_zero : Prop
  eq10_10_step4 : AsZero → ¬ KZero → gys_eRho_zero
  gys_injective_step5 : gys_eRho_zero → eRho_zero
  eRho_acts_as_eigenScalar : eRho_zero → ∀ v : V1Space, ((eigenScalar ht : ℤ) : k) • v = 0
  KZero_implies_all_vanFWZero : KZero → ∀ W : RepZ, vanFWZero W

theorem thm10_13_step5_vanishing {Φ : Type u₁} {RepZ : Type u₂} {k : Type u}
    {V1Space : Type v} [Fintype Φ] [Field k] [CharZero k] [AddCommGroup V1Space]
    [Module k V1Space] (ctx : Thm1013Step5Data Φ RepZ k V1Space) (hAs : ctx.AsZero) :
    ctx.KZero ∧ ∀ W : RepZ, ctx.vanFWZero W := by
  have hK : ctx.KZero := by
    apply Classical.byContradiction
    intro hn
    have he := ctx.gys_injective_step5 (ctx.eq10_10_step4 hAs hn)
    have hc := (lemma10_12_part3_eigenScalar_ne_zero ctx.ht ctx.ht_ne_zero).2.1 k
    obtain ⟨v, hv⟩ := ctx.V1_nonzero
    apply hv
    calc
      v = (((eigenScalar ctx.ht : ℤ) : k)⁻¹ * ((eigenScalar ctx.ht : ℤ) : k)) • v := by
        rw [inv_mul_cancel₀ hc, one_smul]
      _ = 0 := by rw [mul_smul, ctx.eRho_acts_as_eigenScalar he v, smul_zero]
  exact ⟨hK, ctx.KZero_implies_all_vanFWZero hK⟩

theorem sample_folding_concrete_checks :
    (let htA2 : Fin 6 → ℤ := ![1, 1, 2, -1, -1, -2]
     eigenScalar htA2 = -184320 ∧ eigenScalar htA2 ≠ 0 ∧
      (∏ β : Fin 6, (-2 * htA2 β)) = ∏ β : Fin 6, (2 * htA2 β)) ∧
    (let R := (Fin 2 → Bool) → ℤ
     let N : Fin 2 → R := fun j v => if v j then 1 else 0
     let fold : Fin 2 → (R →+* R) := fun i =>
       { toFun := fun f v => f (Function.update v i false)
         map_one' := rfl
         map_mul' := fun _ _ => rfl
         map_zero' := rfl
         map_add' := fun _ _ => rfl }
     diagProj (fun i => ringHomToEnd (fold i)) ((∑ j : Fin 2, N j) ^ 2) =
        (2 : ℤ) • (∏ j : Fin 2, N j)) := by
  constructor
  · simp only [eigenScalar, Fintype.card_fin, Fin.prod_univ_succ, Fin.prod_univ_zero]
    decide
  · intro R N fold
    rw [Fin.sum_univ_two, Fin.prod_univ_two]
    funext v
    let a : ℤ := if v 0 then 1 else 0
    let b : ℤ := if v 1 then 1 else 0
    change ((a + b) ^ 2 - (a + 0) ^ 2) - ((0 + b) ^ 2 - (0 + 0) ^ 2) =
      (2 : ℤ) • (a * b)
    unfold a b
    cases v 0 <;> cases v 1 <;> decide
end Liuxiv.FoldingDiagonalProjection
