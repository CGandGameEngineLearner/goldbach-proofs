import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.PolynomialAveraging

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/PureInnerClassFiniteness/Instability.lean c8547c8922fd55627a66fb72812c9b0cf0d69a5dda64c35fa2ef07bad102f803
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
section HKBasis

/-!
Simultaneous adapted bases over a field. Refine a weight order by breaking ties
with the coordinate index. For each prescribed first coordinate in one basis,
maximize the first coordinate in the other basis. A shared pivot could then be
eliminated, contradicting maximality.
-/

noncomputable section
namespace PIIntegral100.HK
open Matrix hiding mul_inv_rev

variable {K : Type} [Field K] {n : ℕ} {α : Type} [LinearOrder α]

private def First (w : Fin n → α) (j : Fin n) (x : Fin n → K) : Prop :=
  x j ≠ 0 ∧ ∀ i, x i ≠ 0 → w j ≤ w i

private theorem first_exists (w : Fin n → α) (x : Fin n → K) (hx : x ≠ 0) :
    ∃ j, First w j x := by
  classical
  let s := Finset.univ.filter fun j => x j ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j, hj, hm⟩ := s.exists_min_image w hs
  exact ⟨j, (Finset.mem_filter.mp hj).2,
    fun i hi => hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

private theorem first_sub {w : Fin n → α} {i j : Fin n} {x y : Fin n → K}
    (hx : First w i x) (hy : First w j y) (h : w i < w j) (c : K) :
    First w i (x - c • y) := by
  have hyi : y i = 0 := by
    by_contra hne
    exact h.not_ge (hy.2 i hne)
  refine ⟨by simpa only [Pi.sub_apply, Pi.smul_apply, hyi, smul_zero, sub_zero] using hx.1,
    fun k hk => ?_⟩
  by_cases hxk : x k ≠ 0
  · exact hx.2 _ hxk
  have hyk : y k ≠ 0 := by
    intro hzero
    exact hk (by simp [not_ne_iff.mp hxk, hzero])
  exact h.le.trans (hy.2 _ hyk)

private theorem best_pivot (M : MatG n K) (w z : Fin n → α) (j : Fin n) :
    ∃ (p : Fin n) (x : Fin n → K), First w j x ∧ First z p (M.val *ᵥ x) ∧
      ∀ y, First w j y → ∃ k, z k ≤ z p ∧ (M.val *ᵥ y) k ≠ 0 := by
  classical
  let s := Finset.univ.filter fun p =>
    ∃ x : Fin n → K, First w j x ∧ First z p (M.val *ᵥ x)
  have aux : ∀ y, First w j y → ∃ k ∈ s, (M.val *ᵥ y) k ≠ 0 := by
    intro y hy
    have hne : M.val *ᵥ y ≠ 0 := by
      intro h
      have he : y = 0 := Matrix.mulVec_injective_iff_isUnit.mpr M.isUnit
        (h.trans (Matrix.mulVec_zero M.val).symm)
      exact hy.1 (congrFun he j)
    obtain ⟨k, hk⟩ := first_exists z _ hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hk⟩, hk.1⟩
  have hs : s.Nonempty := by
    have h : First w j (Pi.single j (1 : K)) := by
      refine ⟨by simp, fun i hi => ?_⟩
      by_cases he : i = j
      · rw [he]
      exact False.elim (hi (Pi.single_eq_of_ne he _))
    obtain ⟨i, hi, _⟩ := aux _ h
    exact ⟨i, hi⟩
  obtain ⟨p, hp, hm⟩ := s.exists_max_image z hs
  obtain ⟨x, hx, hz⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨p, x, hx, hz, fun y hy => ?_⟩
  obtain ⟨k, hk, hk'⟩ := aux y hy
  exact ⟨k, hm _ hk, hk'⟩

private theorem echelon (M : MatG n K) (w z : Fin n → α) (hw : Function.Injective w)
    (hz : Function.Injective z) :
    ∃ (X : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)),
      (∀ j, First w j (fun i => X i j)) ∧
      (∀ j, First z (σ j) (fun i => (M.val * X) i j)) := by
  choose p x hx hMx hm using best_pivot M w z
  have hd : ∀ i j, w i < w j → p i ≠ p j := by
    intro i j hij heq
    let c := (M.val *ᵥ x i) (p i) / (M.val *ᵥ x j) (p i)
    obtain ⟨k, hk, hne⟩ := hm i _ (first_sub (hx i) (hx j) hij c)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hne
    rcases hk.eq_or_lt with he | hlt
    · have hk' : k = p i := hz he
      have hden : (M.val *ᵥ x j) (p i) ≠ 0 := heq.symm ▸ (hMx j).1
      exact hne (by rw [hk']; exact sub_eq_zero.mpr (div_mul_cancel₀ _ hden).symm)
    · have h1 : (M.val *ᵥ x i) k = 0 := by
        by_contra h
        exact hlt.not_ge ((hMx i).2 k h)
      have h2 : (M.val *ᵥ x j) k = 0 := by
        by_contra h
        exact hlt.not_ge (heq.symm ▸ (hMx j).2 k h)
      exact hne (by rw [h1, h2, mul_zero, sub_zero])
  have hp : Function.Injective p := by
    intro i j h
    rcases lt_trichotomy (w i) (w j) with hlt | he | hgt
    · exact (hd i j hlt h).elim
    · exact hw he
    · exact (hd j i hgt h.symm).elim
  exact ⟨Matrix.of fun i j => x j i, Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp),
    hx, hMx⟩

private theorem first_product (w : Fin n → α) (hw : Function.Injective w)
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ j, First w (σ j) (fun i => M i j)) (x : Fin n → K) (hx : x ≠ 0) :
    ∃ j, First (w ∘ σ) j x ∧ (M *ᵥ x) (σ j) ≠ 0 := by
  obtain ⟨j, hj⟩ := first_exists (w ∘ σ) _ hx
  refine ⟨j, hj, ?_⟩
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single j]
  · exact mul_ne_zero (hM j).1 hj.1
  · intro i _ hij
    by_cases hxi : x i = 0
    · exact mul_eq_zero_of_right _ hxi
    have hMij : M (σ j) i = 0 := by
      by_contra h
      exact hij (σ.injective (hw (le_antisymm ((hM i).2 _ h) (hj.2 i hxi))))
    exact mul_eq_zero_of_left hMij _
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem echelon_unit (w : Fin n → α) (hw : Function.Injective w)
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ j, First w j (fun i => M i j)) :
    IsUnit M := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  by_contra hne
  obtain ⟨j, _, hj⟩ := first_product w hw (Equiv.refl _) M hM (x-y) (sub_ne_zero.mpr hne)
  exact hj (by rw [Matrix.mulVec_sub, h, sub_self]; rfl)

private theorem echelon_inverse (w : Fin n → α) (hw : Function.Injective w)
    (σ : Equiv.Perm (Fin n)) (M : MatG n K) (hM : ∀ j, First w (σ j) (fun i => M.val i j)) :
    ∀ i j, (M⁻¹).val i j ≠ 0 → w j ≤ w (σ i) := by
  intro i j h
  let x := fun k => (M⁻¹).val k j
  have hx : x ≠ 0 := fun he => h (congrFun he i)
  obtain ⟨k, hk, hne⟩ := first_product w hw σ M.val hM x hx
  change (M.val * (M⁻¹).val) (σ k) j ≠ 0 at hne
  rw [Units.mul_inv, Matrix.one_apply] at hne
  have he : σ k = j := by
    by_contra hkj
    exact hne (ite_eq_right hkj)
  rw [← he]
  exact hk.2 i h

/-- Two weighted bases have a common refinement. The inverse transitions are
included so that the two filtrations are identified in both directions. -/
theorem common_basis (A B : MatG n K) (w z : Fin n → ℝ) :
    ∃ (C : MatG n K) (σ : Equiv.Perm (Fin n)),
      (∀ i j, (A⁻¹*C).val i j ≠ 0 → w j ≤ w i) ∧
      (∀ i j, (B⁻¹*C).val i j ≠ 0 → z (σ j) ≤ z i) ∧
      (∀ i j, (C⁻¹*A).val i j ≠ 0 → w j ≤ w i) ∧
      (∀ i j, (C⁻¹*B).val i j ≠ 0 → z j ≤ z (σ i)) := by
  let u := fun i => toLex (w i, i)
  let v := fun i => toLex (z i, i)
  have hu : Function.Injective u := fun _ _ h => congrArg Prod.snd (toLex.injective h)
  have hv : Function.Injective v := fun _ _ h => congrArg Prod.snd (toLex.injective h)
  obtain ⟨X, σ, hX, hY⟩ := echelon (B⁻¹ * A) u v hu hv
  obtain ⟨T, hT⟩ := echelon_unit u hu X hX
  subst X
  let C := A * T
  have hA : ∀ j, First u j (fun i => (A⁻¹*C).val i j) := by
    rw [show A⁻¹*C = T from inv_mul_cancel_left _ _]
    exact hX
  have hB : ∀ j, First v (σ j) (fun i => (B⁻¹*C).val i j) := by
    rw [show B⁻¹*C = B⁻¹*A*T from (mul_assoc _ _ _).symm]
    exact hY
  have hAi := echelon_inverse u hu (Equiv.refl _) (A⁻¹*C) hA
  have hBi := echelon_inverse v hv σ (B⁻¹*C) hB
  rw [mul_inv_rev, inv_inv] at hAi hBi
  refine ⟨C, σ, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · exact (Prod.Lex.toLex_le_toLex'.mp ((hA j).2 i h)).1
  · exact (Prod.Lex.toLex_le_toLex'.mp ((hB j).2 i h)).1
  · exact (Prod.Lex.toLex_le_toLex'.mp (hAi i j h)).1
  · exact (Prod.Lex.toLex_le_toLex'.mp (hBi i j h)).1

end PIIntegral100.HK
end

end HKBasis

section HKBasisVal

/-!
Diagonal reduction over an arbitrary valuation subring. Taking an entry of
maximum multiplicative valuation makes every elimination coefficient integral.
The active set shrinks after clearing each pivot row and column.
-/

noncomputable section
namespace PIIntegral100.HK
open Matrix hiding map_mul map_one

variable {n : ℕ}

section Shear

variable {S : Type} [CommRing S]

private def pillar (p : Fin n) (c : Fin n → S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j => if j = p then c i else 0

private theorem pillar_mul (p : Fin n) (c : Fin n → S) (A : Matrix (Fin n) (Fin n) S)
    (i j : Fin n) : (pillar p c * A) i j = c i * A p j := by
  simp [Matrix.mul_apply, pillar, ite_mul]

private theorem pillar_sq (p : Fin n) (c : Fin n → S) (hc : c p = 0) :
    pillar p c * pillar p c = 0 := by
  ext i j
  rw [pillar_mul]
  simp [pillar, hc]

private def shear (p : Fin n) (c : Fin n → S) (hc : c p = 0) :
    Matrix.GeneralLinearGroup (Fin n) S where
  val := 1 - pillar p c
  inv := 1 + pillar p c
  val_inv := by
    rw [sub_mul, one_mul, mul_add, mul_one, pillar_sq p c hc, add_zero, add_sub_cancel_right]
  inv_val := by
    rw [add_mul, one_mul, mul_sub, mul_one, pillar_sq p c hc, sub_zero, sub_add_cancel]

private theorem shear_map {T : Type} [CommRing T] (f : S →+* T) (p : Fin n)
    (c : Fin n → S) (hc : c p = 0) :
    (Matrix.GeneralLinearGroup.map f (shear p c hc)).val = 1 - pillar p (fun i => f (c i)) := by
  ext i j
  change f ((1 - pillar p c) i j) = _
  simp [Matrix.sub_apply, Matrix.one_apply, pillar, apply_ite f]

end Shear

variable {L : Type} [Field L]

private abbrev upGL (R : ValuationSubring L) :
    Matrix.GeneralLinearGroup (Fin n) R →* MatG n L :=
  Matrix.GeneralLinearGroup.map (algebraMap R L)

/-- Only the active square may have off-diagonal entries. -/
private def Active (s : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) L) : Prop :=
  ∀ i j, i ≠ j → A i j ≠ 0 → i ∈ s ∧ j ∈ s

private theorem Active.transpose {s : Finset (Fin n)} {A : Matrix (Fin n) (Fin n) L}
    (h : Active s A) : Active s Aᵀ :=
  fun i j hij hne => (h j i hij.symm hne).symm

private theorem clear_column (R : ValuationSubring L) {s : Finset (Fin n)}
    {A : Matrix (Fin n) (Fin n) L} (hA : Active s A) {p : Fin n} (hp : p ∈ s)
    (hm : ∀ i ∈ s, R.valuation (A i p) ≤ R.valuation (A p p)) :
    ∃ U : Matrix.GeneralLinearGroup (Fin n) R,
      Active s ((upGL R U).val * A) ∧
      (∀ i, i ≠ p → ((upGL R U).val * A) i p = 0) ∧
      (∀ j, ((upGL R U).val * A) p j = A p j) := by
  have hcoef (i : Fin n) : ∃ a : R, (i = p ∨ i ∉ s → a = 0) ∧
      (i ≠ p → (a : L) * A p p = A i p) := by
    by_cases hi : i = p
    · exact ⟨0, fun _ => rfl, fun h => (h hi).elim⟩
    by_cases his : i ∈ s
    · obtain ⟨a, ha⟩ := (R.valuation_le_iff _ _).mp (hm i his)
      exact ⟨a, fun h => (h.elim hi (fun he => he his)).elim, fun _ => ha⟩
    · have hzero : A i p = 0 := by
        by_contra hne
        exact his (hA _ _ hi hne).1
      exact ⟨0, fun _ => rfl, fun _ => by rw [hzero]; exact zero_mul _⟩
  choose c hc hc' using hcoef
  let U := shear p c (hc p (.inl rfl))
  have hentry (i j : Fin n) : ((upGL R U).val * A) i j = A i j - (c i : L) * A p j := by
    unfold upGL U
    rw [shear_map, sub_mul, one_mul, Matrix.sub_apply, pillar_mul]
    rfl
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i j hij hne
    by_cases ha : A i j ≠ 0
    · exact hA _ _ hij ha
    have hi : i ∈ s := by
      by_contra his
      apply hne
      rw [hentry, hc i (.inr his), not_ne_iff.mp ha]
      change (0 : L) - 0 * A p j = 0
      rw [zero_mul, sub_zero]
    refine ⟨hi, ?_⟩
    by_cases hj : p = j
    · exact hj ▸ hp
    have hapj : A p j ≠ 0 := by
      intro he
      exact hne (by rw [hentry, not_ne_iff.mp ha, he, mul_zero, sub_zero])
    exact (hA _ _ hj hapj).2
  · intro i hi
    rw [hentry, hc' i hi, sub_self]
  · intro j
    rw [hentry, hc p (.inl rfl)]
    change A p j - 0 * A p j = A p j
    rw [zero_mul, sub_zero]

private theorem choose_pivot (R : ValuationSubring L) {s : Finset (Fin n)}
    (hs : s.Nonempty) {M : MatG n L} (hM : Active s M.val) :
    ∃ p ∈ s, ∃ T : Matrix.GeneralLinearGroup (Fin n) R,
      Active s (M * upGL R T).val ∧
      ∀ i ∈ s, ∀ j ∈ s, R.valuation ((M * upGL R T).val i j) ≤
        R.valuation ((M * upGL R T).val p p) := by
  obtain ⟨⟨p, q⟩, hpq, hm⟩ := (s ×ˢ s).exists_max_image
    (fun t => R.valuation (M.val t.1 t.2)) (hs.product hs)
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  let T := Matrix.GeneralLinearGroup.swap R p q
  have he : (M * upGL R T).val = M.val * Matrix.swap L p q := by
    unfold T upGL
    rw [Matrix.GeneralLinearGroup.map_swap]
    rfl
  have hval (i : Fin n) (hi : i ∈ s) (j : Fin n) (hj : j ∈ s) :
      R.valuation (M.val i j) ≤ R.valuation (M.val p q) :=
    hm (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
  refine ⟨p, hp, T, ?_, ?_⟩
  · rw [he]
    intro i j hij hne
    by_cases hj : j = p
    · subst j
      rw [Matrix.mul_swap_apply_left] at hne
      by_cases hi : i = q
      · exact ⟨hi.symm ▸ hq, hp⟩
      exact ⟨(hM _ _ hi hne).1, hp⟩
    by_cases hj' : j = q
    · subst j
      rw [Matrix.mul_swap_apply_right] at hne
      by_cases hi : i = p
      · exact ⟨hi.symm ▸ hp, hq⟩
      exact ⟨(hM _ _ hi hne).1, hq⟩
    rw [Matrix.mul_swap_of_ne hj hj'] at hne
    exact hM _ _ hij hne
  · intro i hi j hj
    rw [he, Matrix.mul_swap_apply_left]
    by_cases hjp : j = p
    · rw [hjp, Matrix.mul_swap_apply_left]
      exact hval _ hi _ hq
    by_cases hjq : j = q
    · rw [hjq, Matrix.mul_swap_apply_right]
      exact hval _ hi _ hp
    rw [Matrix.mul_swap_of_ne hjp hjq]
    exact hval _ hi _ hj

private theorem reduce_active (R : ValuationSubring L) {s : Finset (Fin n)}
    (hs : s.Nonempty) {M : MatG n L} (hM : Active s M.val) :
    ∃ p ∈ s, ∃ U V : Matrix.GeneralLinearGroup (Fin n) R,
      Active (s.erase p) (upGL R U * M * upGL R V).val := by
  obtain ⟨p, hp, T, hA, hm⟩ := choose_pivot R hs hM
  let A := M * upGL R T
  obtain ⟨U, hB, hcol, hrow⟩ := clear_column R hA hp (fun i hi => hm i hi p hp)
  let B := (upGL R U).val * A.val
  have hm' (i : Fin n) (hi : i ∈ s) : R.valuation (Bᵀ i p) ≤ R.valuation (Bᵀ p p) := by
    rw [Matrix.transpose_apply, Matrix.transpose_apply]
    unfold B A
    rw [hrow, hrow]
    exact hm _ hp _ hi
  obtain ⟨W, hD, hrow', hcol'⟩ := clear_column R hB.transpose hp hm'
  let V := (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) W).unop
  let D := (upGL R W).val * Bᵀ
  have hD' : Active (s.erase p) Dᵀ := by
    intro i j hij hne
    obtain ⟨hi, hj⟩ := hD.transpose _ _ hij hne
    have hip : i ≠ p := by
      intro he
      subst i
      exact hne (hrow' j hij.symm)
    have hjp : j ≠ p := by
      intro he
      subst j
      exact hne ((hcol' i).trans (hcol _ hij))
    exact ⟨Finset.mem_erase.mpr ⟨hip, hi⟩, Finset.mem_erase.mpr ⟨hjp, hj⟩⟩
  refine ⟨p, hp, U, T * V, ?_⟩
  have he : (upGL R U * M * upGL R (T * V)).val = Dᵀ := by
    unfold D B A
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, map_mul,
      ← mul_assoc, mul_assoc (upGL R U) M]
    rfl
  rw [he]
  exact hD'

private theorem make_diagonal (R : ValuationSubring L) (s : Finset (Fin n))
    (M : MatG n L) (hM : Active s M.val) :
    ∃ (U V : Matrix.GeneralLinearGroup (Fin n) R) (d : Fin n → L),
      (upGL R U * M * upGL R V).val = Matrix.diagonal d := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp, U, V, h⟩ := reduce_active R hs hM
      obtain ⟨U', V', d, hd⟩ := ih _ (Finset.erase_ssubset hp) _ h
      refine ⟨U' * U, V * V', d, ?_⟩
      simpa only [map_mul, mul_assoc] using hd
    · refine ⟨1, 1, fun i => M.val i i, ?_⟩
      rw [map_one, one_mul, mul_one]
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
      rw [Matrix.diagonal_apply_ne _ hij]
      by_contra hne
      exact hs ⟨i, (hM _ _ hij hne).1⟩

/-- A matrix over the fraction field is a diagonal matrix between two
invertible integral matrices, with no rank-one or discreteness assumption. -/
theorem val_factor (R : ValuationSubring L) (A : MatG n L) :
    ∃ (U V : Matrix.GeneralLinearGroup (Fin n) R) (d : Fin n → L),
      (∀ j, d j ≠ 0) ∧ A.val = U.val.map (fun x : R => (x : L)) * Matrix.diagonal d *
        V.val.map (fun x : R => (x : L)) := by
  obtain ⟨U, V, d, hd⟩ := make_diagonal R Finset.univ A
    (fun _ _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hu : IsUnit (Matrix.diagonal d) := hd ▸ (upGL R U * A * upGL R V).isUnit
  refine ⟨U⁻¹, V⁻¹, d, fun j => (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hu) j).ne_zero, ?_⟩
  rw [← hd]
  change A.val = (upGL R U⁻¹ * (upGL R U * A * upGL R V) * upGL R V⁻¹).val
  rw [map_inv, map_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
    mul_inv_cancel_right]

end PIIntegral100.HK
end

end HKBasisVal

section HKValue

/-!
A valuative Hilbert--Mumford criterion for simultaneous right translation.
The argument works over an arbitrary algebraically closed field. It does
not require the valuative extension to have rank one or a discrete value
group. Only the finite set of weights occurring after specialization enters
the conversion to real weights.
-/

noncomputable section

/-! ### Valuative lifting of an orbit closure condition -/

namespace PIIntegral100.HK

open MvPolynomial

variable {K : Type} [Field K]

/-- A point in the closure of an affine image can be reached by reduction
of a point over a field extension, for a suitable valuation subring. -/
theorem value_place {B I : Type} [CommRing B] (a : K →+* B) (x : I → B)
    (h : ∀ p : MvPolynomial I K, eval₂Hom a x p = 0 → eval (fun _ => 0) p = 0) :
    ∃ (L : Type) (_ : Field L) (R : ValuationSubring L) (e : K →+* R) (φ : B →+* L),
      (R.subtype.comp e = φ.comp a) ∧ ∀ i, φ (x i) ∈ R.nonunits := by
  let A := MvPolynomial I K
  let m : Ideal A := RingHom.ker (eval (fun _ : I => (0 : K)))
  have hm : m.IsPrime := RingHom.ker_isPrime _
  let f := eval₂Hom a x
  let T := m.primeCompl.map f
  have hT : Disjoint ((⊥ : Ideal B) : Set B) (T : Set B) := by
    rw [Set.disjoint_left]
    rintro b hb ⟨p, hp, rfl⟩
    exact hp (h p (Ideal.mem_bot.mp hb))
  obtain ⟨q, hq, _, hd⟩ := (⊥ : Ideal B).exists_le_prime_disjoint T hT
  let L := FractionRing (B ⧸ q)
  let φ : B →+* L := (algebraMap (B ⧸ q) L).comp (Ideal.Quotient.mk q)
  let g : A →+* L := φ.comp f
  have hg (p : A) (hp : g p = 0) : p ∈ m := by
    by_contra hn
    have ht : f p ∈ T := ⟨p, hn, rfl⟩
    apply Set.disjoint_left.mp hd _ ht
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply IsFractionRing.injective (B ⧸ q) L
    rw [map_zero]
    exact hp
  have hI : m.map g.rangeRestrict ≠ ⊤ := by
    intro ht
    have h1 : 1 ∈ m.map g.rangeRestrict := (Ideal.eq_top_iff_one _).mp ht
    obtain ⟨p, hp, hp1⟩ :=
      (Ideal.mem_map_iff_of_surjective _ g.rangeRestrict_surjective).mp h1
    have hx : p - 1 ∈ m := hg _ (by
      rw [map_sub, map_one, sub_eq_zero]
      exact congrArg Subtype.val hp1)
    exact hm.ne_top (m.eq_top_iff_one.mpr (by simpa using m.sub_mem hp hx))
  obtain ⟨R, hR, hRm⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have ha (k : K) : (φ.comp a) k ∈ R.toSubring := by
    apply hR
    exact ⟨C k, congrArg φ (eval₂Hom_C a x k)⟩
  refine ⟨L, inferInstance, R, (φ.comp a).codRestrict R.toSubring ha, φ, rfl, ?_⟩
  intro i
  apply hRm
  have hi : X i ∈ m := by
    change eval (fun _ : I => (0 : K)) (X i) = 0
    simp
  exact ⟨g.rangeRestrict (X i), Ideal.mem_map_of_mem _ hi, congrArg φ (eval₂Hom_X' a x i)⟩

variable {n : ℕ} {Y : Type}

private theorem value_eval_pi {S I : Type} (x : I → S → K)
    (p : MvPolynomial I K) (s : S) :
    eval₂Hom (Pi.constRingHom S K) x p s = eval (fun i => x i s) p := by
  change (Pi.evalRingHom (fun _ : S => K) s) (eval₂Hom _ _ _) = _
  rw [map_eval₂Hom]
  rfl

/-- Simultaneous specialization of all the matrix evaluations of a family.
No finiteness hypothesis on the set of samples or on the family is required. -/
theorem value_family (S : Subgroup (MatG n K)) (hS : ∀ x : MatG n K, x ∈ S ↔ x.val.det = 1)
    (f : Matrix (Fin n) (Fin n) K → Y → K) (p : Y → MvPolynomial (Fin n × Fin n) K)
    (hf : ∀ x y, f x y = eval (fun ij => x ij.1 ij.2) (p y))
    (hcl : ¬ ∃ P : MvPolynomial (Matrix (Fin n) (Fin n) K × Y) K,
      eval (fun _ => 0) P = 0 ∧ ∀ s : S, eval (fun z => f (z.1 * s.val.val) z.2) P = 1) :
    ∃ (L : Type) (_ : Field L) (R : ValuationSubring L) (e : K →+* R) (A : MatG n L),
      A.val.det = 1 ∧ ∀ (x : Matrix (Fin n) (Fin n) K) (y : Y),
        eval₂Hom (R.subtype.comp e)
          (fun ij => (x.map (R.subtype.comp e) * A.val) ij.1 ij.2) (p y) ∈ R.nonunits := by
  let x : Matrix (Fin n) (Fin n) K × Y → S → K := fun z s => f (z.1 * s.val.val) z.2
  let a := Pi.constRingHom S K
  have h (P : MvPolynomial (Matrix (Fin n) (Fin n) K × Y) K) (hP : eval₂Hom a x P = 0) :
      eval (fun _ => 0) P = 0 := by
    by_contra hn
    apply hcl
    refine ⟨1 - C ((eval (fun _ => 0) P)⁻¹) * P, by
      rw [map_sub, map_one, map_mul, eval_C, inv_mul_cancel₀ hn, sub_self], ?_⟩
    intro s
    have hs : eval (fun z => f (z.1 * s.val.val) z.2) P = 0 :=
      (value_eval_pi x P s).symm.trans (congrFun hP s)
    rw [map_sub, map_one, map_mul, hs, mul_zero, sub_zero]
  obtain ⟨L, hL, R, e, φ, he, hx⟩ := value_place a x h
  let B : Matrix (Fin n) (Fin n) (S → K) := Matrix.of (fun i j s => s.val.val i j)
  have hB : B.det = 1 := by
    funext s
    change (Pi.evalRingHom (fun _ : S => K) s) B.det = 1
    rw [RingHom.map_det]
    exact (hS s.val).mp s.property
  have hA : (φ.mapMatrix B).det = 1 := by rw [← φ.map_det, hB, map_one]
  let A := Matrix.GeneralLinearGroup.mkOfDetNeZero (φ.mapMatrix B)
    (ne_of_eq_of_ne hA one_ne_zero)
  refine ⟨L, hL, R, e, A, hA, ?_⟩
  intro M y
  let b := fun ij : Fin n × Fin n => (M.map a * B) ij.1 ij.2
  have hb : eval₂Hom a b (p y) = x (M, y) := by
    funext s
    rw [value_eval_pi]
    change _ = f (M * s.val.val) y
    rw [hf]
    congr 2
    funext ij
    change (Pi.evalRingHom (fun _ : S => K) s) ((M.map a * B) ij.1 ij.2) = _
    simp only [Matrix.mul_apply, map_sum, map_mul]
    rfl
  have hh := hx (M, y)
  rw [← hb, map_eval₂Hom, ← he] at hh
  have haux : (fun i => φ (b i)) =
      (fun ij : Fin n × Fin n => (M.map (R.subtype.comp e) * A.val) ij.1 ij.2) := by
    rw [he]
    funext ij
    simp only [b, Matrix.mul_apply, map_sum, map_mul]
    rfl
  rw [haux] at hh
  exact hh

end PIIntegral100.HK

/-! ### Polynomial families over the valuation subring -/

namespace PIIntegral100.HK

open MvPolynomial

variable {K L I : Type} [Field K] [Field L]

/-- A coefficientwise linear form commutes with evaluation at base points,
so testing all base points detects membership in any linear subspace. -/
private theorem value_coeff_linear [Infinite K] [Algebra K L]
    (p : MvPolynomial I L) (M : Submodule K L)
    (hp : ∀ x : I → K, eval (fun i => algebraMap K L (x i)) p ∈ M)
    (m : I →₀ ℕ) : p.coeff m ∈ M := by
  classical
  by_contra hm
  obtain ⟨f, hf, hM⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
  let q := ∑ j ∈ p.support, monomial j (f (p.coeff j))
  have hq : q = 0 := by
    apply MvPolynomial.funext
    intro x
    have hx : f (eval (fun i => algebraMap K L (x i)) p) = 0 := by
      apply (Submodule.mem_bot K).mp
      rw [← hM]
      exact Submodule.mem_map.mpr ⟨_, hp x, rfl⟩
    unfold q
    rw [map_zero, ← hx, eval_eq _ p, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_monomial, Finsupp.prod, mul_comm, mul_comm (p.coeff j)]
    have he := f.map_smul (∏ i ∈ j.support, x i ^ j i) (p.coeff j)
    simpa only [Algebra.smul_def, map_prod, map_pow, Algebra.algebraMap_self_apply] using he.symm
  have hs : m ∈ p.support := mem_support_iff.mpr (fun he => hf (by rw [he, map_zero]))
  apply hf
  have h := congrArg (fun p : MvPolynomial I K => p.coeff m) hq
  simpa [q, coeff_sum, hs] using h

private theorem value_mul_mem (R : ValuationSubring L) {a b : L}
    (ha : a ∈ R.nonunits) (hb : b ∈ R) : a * b ∈ R.nonunits := by
  rw [R.mem_nonunits_iff, map_mul]
  have hle := (R.valuation_le_one_iff _).mpr hb
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hle) (R.mem_nonunits_iff.mp ha)

theorem value_coeff_small [Infinite K] (R : ValuationSubring L) (e : K →+* R)
    (p : MvPolynomial I L)
    (hp : ∀ x : I → K, eval (fun i => (R.subtype.comp e) (x i)) p ∈ R.nonunits)
    (m : I →₀ ℕ) : p.coeff m ∈ R.nonunits := by
  let : Algebra K L := (R.subtype.comp e).toAlgebra
  let M : Submodule K L :=
    ⟨R.nonunits.toAddSubmonoid, fun c x hx => by
      rw [Algebra.smul_def, mul_comm]
      exact value_mul_mem R hx (e c).property⟩
  exact value_coeff_linear p M hp m

theorem value_extends [Infinite K] (R : ValuationSubring L) (e : K →+* R)
    (p : MvPolynomial I L)
    (hp : ∀ x : I → K, eval (fun i => (R.subtype.comp e) (x i)) p ∈ R.nonunits)
    (y : I → R) : eval (fun i => (y i : L)) p ∈ R.nonunits := by
  rw [eval_eq]
  apply sum_mem
  intro m _
  apply value_mul_mem R (value_coeff_small R e p hp m)
  exact prod_mem fun i _ => pow_mem (y i).property _

variable {n : ℕ} {B D : Type} [CommRing B] [CommRing D]

/-- Right substitution of one matrix of constants into the variable matrix. -/
def value_tr (e : K →+* B) (A : Matrix (Fin n) (Fin n) B) :
    MvPolynomial (Fin n × Fin n) K →+* MvPolynomial (Fin n × Fin n) B :=
  eval₂Hom (C.comp e) (fun ij => ∑ k, X (ij.1, k) * C (A k ij.2))

theorem value_tr_eval (e : K →+* B) (A M : Matrix (Fin n) (Fin n) B)
    (p : MvPolynomial (Fin n × Fin n) K) :
    eval (fun ij => M ij.1 ij.2) (value_tr e A p) =
      eval₂Hom e (fun ij => (M * A) ij.1 ij.2) p := by
  unfold value_tr
  rw [map_eval₂Hom]
  apply eval₂Hom_congr _ _ rfl
  · ext r
    simp
  · funext ij
    simp [Matrix.mul_apply]

theorem value_tr_map (e : K →+* B) (A : Matrix (Fin n) (Fin n) B)
    (p : MvPolynomial (Fin n × Fin n) K) (φ : B →+* D) :
    MvPolynomial.map φ (value_tr e A p) = value_tr (φ.comp e) (A.map φ) p := by
  unfold value_tr
  rw [map_eval₂Hom]
  apply eval₂Hom_congr _ _ rfl
  · ext r
    simp
  · funext ij
    simp

/-- After a diagonal right translation, each monomial acquires precisely the
product of its column weights, counted with multiplicity. -/
theorem value_diag [Infinite K] (R : ValuationSubring L) (e : K →+* R)
    (p : MvPolynomial (Fin n × Fin n) L) (d : Fin n → L)
    (hp : ∀ x : Fin n × Fin n → K, eval (fun ij => (R.subtype.comp e) (x ij) * d ij.2) p
      ∈ R.nonunits) (m : (Fin n × Fin n) →₀ ℕ) :
    p.coeff m * (∏ ij : Fin n × Fin n, d ij.2 ^ m ij) ∈ R.nonunits := by
  classical
  let b (j : (Fin n × Fin n) →₀ ℕ) := p.coeff j * ∏ ij : Fin n × Fin n, d ij.2 ^ j ij
  let q := ∑ j ∈ p.support, monomial j (b j)
  have hc (j : (Fin n × Fin n) →₀ ℕ) : q.coeff j = b j := by
    by_cases hj : j ∈ p.support
    · simp [q, hj]
    · simp [q, b, hj, notMem_support_iff.mp hj]
  change b m ∈ R.nonunits
  rw [← hc m]
  apply value_coeff_small R e q
  intro x
  have he : eval (fun ij => (R.subtype.comp e) (x ij)) q =
      eval (fun ij => (R.subtype.comp e) (x ij) * d ij.2) p := by
    unfold q
    rw [map_sum, eval_eq' _ p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp only [b, mul_pow, Finset.prod_mul_distrib]
    ring
  rw [he]
  exact hp x

variable {Y : Type}

/-- Right substitution carries a uniformly finitely spanned family to a
uniformly finitely spanned family. -/
theorem value_span (A : Matrix (Fin n) (Fin n) K) (p : Y → MvPolynomial (Fin n × Fin n) K)
    (hp : ∃ s : Finset (MvPolynomial (Fin n × Fin n) K),
      ∀ y, p y ∈ Submodule.span K (s : Set _)) :
    ∃ s : Finset (MvPolynomial (Fin n × Fin n) K),
      ∀ y, value_tr (RingHom.id K) A (p y) ∈ Submodule.span K (s : Set _) := by
  classical
  obtain ⟨s, hs⟩ := hp
  let T := value_tr (RingHom.id K) A
  refine ⟨s.image T, fun y => ?_⟩
  have hy := hs y
  generalize p y = p₀ at hy ⊢
  change T p₀ ∈ _
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem T hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    have ht : T (c • x) = c • T x := by
      simp only [smul_eq_C_mul, map_mul, T, value_tr, eval₂Hom_C, RingHom.comp_apply,
        RingHom.id_apply]
    rw [ht]
    exact Submodule.smul_mem _ c hx

theorem value_finite_support (p : Y → MvPolynomial I K)
    (hp : ∃ s : Finset (MvPolynomial I K), ∀ y, p y ∈ Submodule.span K (s : Set _)) :
    ∃ T : Finset (I →₀ ℕ), ∀ m, m ∈ T ↔ ∃ y, m ∈ (p y).support := by
  classical
  obtain ⟨s, hs⟩ := hp
  let U := s.biUnion MvPolynomial.support
  have hu (y : Y) : (p y).support ⊆ U := by
    have hy := hs y
    generalize p y = p₀ at hy ⊢
    induction hy using Submodule.span_induction with
    | mem x hx =>
      intro m hm
      exact Finset.mem_biUnion.mpr ⟨x, hx, hm⟩
    | zero => simp
    | add x z _ _ hx hz => exact support_add.trans (Finset.union_subset hx hz)
    | smul c x _ hx => exact support_smul.trans hx
  refine ⟨U.filter (fun m => ∃ y, m ∈ (p y).support), fun m => ?_⟩
  rw [Finset.mem_filter]
  exact and_iff_right_of_imp fun ⟨y, hy⟩ => hu y hy

end PIIntegral100.HK

/-! ### Transfer of simultaneous strict inequalities to real weights -/

namespace PIIntegral100.HK

variable {ι Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Fourier--Motzkin elimination with integral rows. Only strict homogeneous
inequalities are needed, so the source group need not be divisible. -/
private theorem value_strict (u : ι → Γ) (s : Finset ι) (C : Finset (ι → ℤ))
    (hu : ∀ c ∈ C, 0 < ∑ i ∈ s, c i • u i) :
    ∃ w : ι → ℝ, ∀ c ∈ C, 0 < ∑ i ∈ s, (c i : ℝ) * w i := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    refine ⟨fun _ => 0, fun c hc => ?_⟩
    simpa using hu c hc
  | @insert a s ha ih =>
    let P := C.filter (fun c => 0 < c a)
    let N := C.filter (fun c => c a < 0)
    let Z := C.filter (fun c => c a = 0)
    let mix (cd : (ι → ℤ) × (ι → ℤ)) (i : ι) :=
      (-cd.2 a) * cd.1 i + cd.1 a * cd.2 i
    let D := Z ∪ (P ×ˢ N).image mix
    have hD (b : ι → ℤ) (hb : b ∈ D) : 0 < ∑ i ∈ s, b i • u i := by
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨hb', he⟩ := Finset.mem_filter.mp hb
        simpa only [Finset.sum_insert ha, he, zero_smul, zero_add] using hu b hb'
      · obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
        obtain ⟨hc', hc0⟩ := Finset.mem_filter.mp hc
        obtain ⟨hd', hd0⟩ := Finset.mem_filter.mp hd
        have hmix : 0 < ∑ i ∈ insert a s, mix (c,d) i • u i := by
          simp only [mix, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
          exact add_pos (zsmul_pos (hu c hc') (neg_pos.mpr hd0)) (zsmul_pos (hu d hd') hc0)
        have he : mix (c,d) a = 0 := by dsimp [mix]; ring
        simpa only [Finset.sum_insert ha, he, zero_smul, zero_add] using hmix
    obtain ⟨w, hw⟩ := ih D hD
    let t (c : ι → ℤ) := ∑ i ∈ s, (c i : ℝ) * w i
    let r (c : ι → ℤ) := -t c / (c a : ℝ)
    have hpn : ∀ l ∈ P.image r, ∀ h ∈ N.image r, l < h := by
      intro l hl h hh
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hh
      have hc0 : (0 : ℝ) < c a := Int.cast_pos.mpr (Finset.mem_filter.mp hc).2
      have hd0 : (d a : ℝ) < 0 := Int.cast_lt_zero.mpr (Finset.mem_filter.mp hd).2
      have he : t (mix (c,d)) = (-(d a : ℝ)) * t c + (c a : ℝ) * t d := by
        simp only [t, mix, Int.cast_add, Int.cast_mul, Int.cast_neg, add_mul, mul_assoc,
          Finset.sum_add_distrib, Finset.mul_sum]
      have hpos : 0 < t (mix (c,d)) := hw _ (Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨(c,d), Finset.mem_product.mpr ⟨hc, hd⟩, rfl⟩)
      rw [he] at hpos
      dsimp only [r]
      rw [lt_div_iff_of_neg hd0, div_mul_eq_mul_div, lt_div_iff₀ hc0]
      linarith
    obtain ⟨v, hlo, hhi⟩ := Order.exists_between_finsets _ _ hpn
    refine ⟨Function.update w a v, ?_⟩
    intro c hc
    rw [Finset.sum_insert ha, Function.update_self]
    have he : ∑ i ∈ s, (c i : ℝ) * Function.update w a v i = t c := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    rw [he]
    rcases lt_trichotomy (c a) 0 with h | h | h
    · have h' := hhi (r c) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, h⟩))
      have h'' := (lt_div_iff_of_neg (Int.cast_lt_zero.mpr h : (c a : ℝ) < 0)).mp h'
      linarith
    · rw [h, Int.cast_zero, zero_mul, zero_add]
      exact hw _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, h⟩))
    · have h' := hlo (r c) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, h⟩))
      have h'' := (div_lt_iff₀ (Int.cast_pos.mpr h : (0 : ℝ) < c a)).mp h'
      linarith

/-- Project away the constant vector before strict elimination. The integer
projection is multiplied by the cardinality to avoid division in the source. -/
private theorem value_centered [Fintype ι] (u : ι → Γ) (hu : ∑ i, u i = 0)
    (C : Finset (ι → ℤ)) (hC : ∀ c ∈ C, 0 < ∑ i, c i • u i) :
    ∃ w : ι → ℝ, (∑ i, w i) = 0 ∧ ∀ c ∈ C, 0 < ∑ i, (c i : ℝ) * w i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    refine ⟨fun _ => 0, by simp, fun c hc => ?_⟩
    simpa using hC c hc
  | inr hn =>
    let n : ℤ := Fintype.card ι
    let proj (c : ι → ℤ) (i : ι) := n * c i - ∑ j, c j
    have hp (d : ι → ℤ) (hd : d ∈ C.image proj) : 0 < ∑ i, d i • u i := by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      simp only [proj, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hu, smul_zero, sub_zero]
      exact zsmul_pos (hC c hc) (Int.natCast_pos.mpr Fintype.card_pos)
    obtain ⟨v, hv⟩ := value_strict u Finset.univ (C.image proj) hp
    refine ⟨fun i => (n : ℝ) * v i - ∑ j, v j, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib, ← Finset.mul_sum, n, nsmul_eq_mul]
    intro c hc
    have he : (∑ i, (proj c i : ℝ) * v i) =
        ∑ i, (c i : ℝ) * ((n : ℝ) * v i - ∑ j, v j) := by
      simp only [proj, Int.cast_sub, Int.cast_mul, Int.cast_sum, mul_sub, sub_mul,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← he]
    exact hv _ (Finset.mem_image_of_mem _ hc)

variable {n : ℕ}

private theorem value_monomials (u : Fin n → Γ) (hu : ∑ i, u i = 0)
    (T : Finset ((Fin n × Fin n) →₀ ℕ))
    (hT : ∀ m ∈ T, 0 < ∑ ij : Fin n × Fin n, m ij • u ij.2) :
    ∃ w : Fin n → ℝ, (∑ i, w i) = 0 ∧
      ∀ m ∈ T, 0 < ∑ ij : Fin n × Fin n, (m ij : ℝ) * w ij.2 := by
  classical
  let row (m : (Fin n × Fin n) →₀ ℕ) (j : Fin n) := ∑ i, (m (i,j) : ℤ)
  have hrow (c : Fin n → ℤ) (hc : c ∈ T.image row) : 0 < ∑ j, c j • u j := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
    have h := hT m hm
    rw [Fintype.sum_prod_type, Finset.sum_comm] at h
    simpa only [row, Finset.sum_smul, natCast_zsmul] using h
  obtain ⟨w, hw, hpos⟩ := value_centered u hu (T.image row) hrow
  refine ⟨w, hw, ?_⟩
  intro m hm
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa only [row, Int.cast_sum, Int.cast_natCast, Finset.sum_mul]
    using hpos _ (Finset.mem_image_of_mem _ hm)

/-- On any finite monomial set, the signs of strictly contracting weights
of a diagonal determinant-unit matrix are realized by real SL-weights. -/
theorem value_weights {L : Type} [Field L] (R : ValuationSubring L)
    (d : Fin n → L) (hd : ∀ i, d i ≠ 0) (hdet : R.valuation (∏ i, d i) = 1)
    (T : Finset ((Fin n × Fin n) →₀ ℕ))
    (hT : ∀ m ∈ T, R.valuation (∏ ij : Fin n × Fin n, d ij.2 ^ m ij) < 1) :
    ∃ w : Fin n → ℝ, (∑ i, w i) = 0 ∧
      ∀ m ∈ T, 0 < ∑ ij : Fin n × Fin n, (m ij : ℝ) * w ij.2 := by
  let v (i : Fin n) := Units.mk0 (R.valuation (d i)) ((map_ne_zero _).mpr (hd i))
  have hv : (∏ i, v i) = 1 := by
    apply Units.ext
    rw [map_prod] at hdet
    simpa only [Units.coe_prod, v, Units.val_mk0, Units.val_one] using hdet
  let u (i : Fin n) := -Additive.ofMul (v i)
  have hu : ∑ i, u i = 0 := by
    simp only [u, Finset.sum_neg_distrib, ← ofMul_prod, hv, ofMul_one, neg_zero]
  apply value_monomials u hu T
  intro m hm
  have ht : (∏ ij : Fin n × Fin n, v ij.2 ^ m ij) < 1 := by
    apply Units.val_lt_val.mp
    simpa only [map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val, Units.val_one, v, Units.val_mk0]
      using hT m hm
  simp only [u, smul_neg, Finset.sum_neg_distrib, neg_pos, ← ofMul_pow, ← ofMul_prod]
  exact Additive.ofMul_lt.mpr ht

end PIIntegral100.HK

/-! ### Reduction and specialization of a change of basis -/

namespace PIIntegral100.HK

open MvPolynomial

variable {K L : Type} [Field K] [Field L] {n : ℕ}

/-- Specialize a finite list of integral elements to the algebraically closed
base field, preserving each polynomial relation true modulo the maximal ideal. -/
private theorem value_locus [IsAlgClosed K] (R : ValuationSubring L) (e : K →+* R)
    {I : Type} [Finite I] (x : I → R) :
    ∃ z : I → K, ∀ P : MvPolynomial I K,
      eval₂Hom e x P ∈ IsLocalRing.maximalIdeal R → eval z P = 0 := by
  let J := (IsLocalRing.maximalIdeal R).comap (eval₂Hom e x)
  have hJ : J ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  obtain ⟨m, hm, hle⟩ := J.exists_le_maximal hJ
  obtain ⟨z, hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
  refine ⟨z, fun P hp => ?_⟩
  have hPm : P ∈ m := hle hp
  rw [hz, mem_vanishingIdeal_singleton_iff] at hPm
  exact hPm

/-- The change of basis can be specialized at once for every polynomial,
with support only decreasing upon reduction and specialization. -/
theorem value_specialize [IsAlgClosed K] (R : ValuationSubring L) (e : K →+* R)
    (V : Matrix.GeneralLinearGroup (Fin n) R) :
    ∃ B : MatG n K, ∀ (p : MvPolynomial (Fin n × Fin n) K) (m : (Fin n × Fin n) →₀ ℕ),
      m ∈ (value_tr (RingHom.id K) B.val p).support → IsUnit ((value_tr e V.val p).coeff m) := by
  let I := Option (Fin n × Fin n)
  let U : Matrix (Fin n) (Fin n) (MvPolynomial I K) :=
    Matrix.of (fun i j => X (some (i,j)))
  let x : I → R := fun t =>
    match t with
    | some ij => V.val ij.1 ij.2
    | none => (V⁻¹).val.det
  let φ := eval₂Hom e x
  have hφ : U.map φ = V.val := by
    apply Matrix.ext
    intro i j
    exact eval₂Hom_X' e x (some (i,j))
  obtain ⟨z, hz⟩ := value_locus R e x
  have hB : (U.map (eval z)).det ≠ 0 := by
    have h := hz (U.det * X none - 1) (by
      change φ (U.det * X none - 1) ∈ _
      rw [map_sub, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hφ, map_one]
      have he : φ (X none) = (V⁻¹).val.det := eval₂Hom_X' e x none
      rw [he, ← Matrix.det_mul, V.mul_inv, Matrix.det_one, sub_self]
      exact Ideal.zero_mem _)
    rw [map_sub, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, map_one, sub_eq_zero] at h
    exact left_ne_zero_of_mul (ne_of_eq_of_ne h one_ne_zero)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hB, fun p m hm => ?_⟩
  let Q := value_tr C U p
  have hφC : φ.comp C = e :=
    RingHom.ext fun k => eval₂Hom_C e x k
  have hQC : MvPolynomial.map φ Q = value_tr e V.val p := by
    unfold Q
    rw [value_tr_map, hφ, hφC]
  have heC : (eval z).comp C = RingHom.id K :=
    RingHom.ext fun k => eval_C k
  have hQe : MvPolynomial.map (eval z) Q =
      value_tr (RingHom.id K) (U.map (eval z)) p := by
    unfold Q
    rw [value_tr_map, heC]
  change m ∈ (value_tr (RingHom.id K) (U.map (eval z)) p).support at hm
  rw [← hQe, mem_support_iff, coeff_map] at hm
  rw [← hQC, coeff_map]
  by_contra h
  exact hm (hz _ h)

private theorem value_unit_det (R : ValuationSubring L)
    (U : Matrix.GeneralLinearGroup (Fin n) R) :
    R.valuation (U.val.map R.subtype).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact R.valuation_unit U.det

/-- Taking determinants in the integral diagonal factorization shows that
the total weight vanishes. -/
theorem value_det (R : ValuationSubring L) (A : MatG n L)
    (U V : Matrix.GeneralLinearGroup (Fin n) R) (d : Fin n → L)
    (hA : A.val.det = 1)
    (hfac : A.val = U.val.map R.subtype * Matrix.diagonal d * V.val.map R.subtype) :
    R.valuation (∏ i, d i) = 1 := by
  have h := congrArg R.valuation hA
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul,
      value_unit_det, value_unit_det, map_one, one_mul, mul_one] at h
  exact h

private theorem value_lift_integral [Infinite K] (R : ValuationSubring L) (e : K →+* R)
    (A : MatG n L) (p : MvPolynomial (Fin n × Fin n) K)
    (hp : ∀ x : Matrix (Fin n) (Fin n) K, eval₂Hom (R.subtype.comp e)
      (fun ij => (x.map (R.subtype.comp e) * A.val) ij.1 ij.2) p ∈ R.nonunits)
    (M : Matrix (Fin n) (Fin n) R) :
    eval₂Hom (R.subtype.comp e)
      (fun ij => (M.map R.subtype * A.val) ij.1 ij.2) p ∈ R.nonunits := by
  let E := R.subtype.comp e
  let q := value_tr E A.val p
  have hq (x : Fin n × Fin n → K) : eval (fun ij => E (x ij)) q ∈ R.nonunits := by
    let X₀ : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x (i,j)
    have he : (fun ij => E (x ij)) =
        (fun ij : Fin n × Fin n => (X₀.map E) ij.1 ij.2) := by
      funext ij
      cases ij
      rfl
    unfold q
    rw [he, value_tr_eval E A.val (X₀.map E) p]
    exact hp X₀
  rw [← value_tr_eval (R.subtype.comp e) A.val (M.map R.subtype) p]
  exact value_extends R e q hq (fun ij => M ij.1 ij.2)

private theorem value_cancel_left (R : ValuationSubring L) (A : MatG n L)
    (U V : Matrix.GeneralLinearGroup (Fin n) R) (d : Fin n → L)
    (hfac : A.val = U.val.map R.subtype * Matrix.diagonal d * V.val.map R.subtype)
    (M : Matrix (Fin n) (Fin n) R) :
    (M * (U⁻¹).val).map R.subtype * A.val =
      M.map R.subtype * Matrix.diagonal d * V.val.map R.subtype := by
  have h : (M * (U⁻¹).val).map R.subtype * U.val.map R.subtype = M.map R.subtype := by
    rw [← RingHom.mapMatrix_apply R.subtype, ← RingHom.mapMatrix_apply R.subtype U.val,
      ← map_mul, Matrix.mul_assoc, U.inv_mul, Matrix.mul_one, RingHom.mapMatrix_apply]
  rw [hfac, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

/-- After extending from base points to integral points one can remove the
left integral factor. The right integral factor remains in the coefficients. -/
theorem value_factored [Infinite K] (R : ValuationSubring L) (e : K →+* R)
    (A : MatG n L) (U V : Matrix.GeneralLinearGroup (Fin n) R) (d : Fin n → L)
    (hfac : A.val = U.val.map R.subtype * Matrix.diagonal d * V.val.map R.subtype)
    (p : MvPolynomial (Fin n × Fin n) K)
    (hp : ∀ x : Matrix (Fin n) (Fin n) K, eval₂Hom (R.subtype.comp e)
      (fun ij => (x.map (R.subtype.comp e) * A.val) ij.1 ij.2) p ∈ R.nonunits)
    (m : (Fin n × Fin n) →₀ ℕ)
    (hm : IsUnit ((value_tr e V.val p).coeff m)) :
    R.valuation (∏ ij : Fin n × Fin n, d ij.2 ^ m ij) < 1 := by
  let E := R.subtype.comp e
  let r := MvPolynomial.map R.subtype (value_tr e V.val p)
  have hr (x : Fin n × Fin n → K) :
      eval (fun ij => E (x ij) * d ij.2) r ∈ R.nonunits := by
    let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => e (x (i,j))
    let B := M.map R.subtype * Matrix.diagonal d
    have hb : (fun ij : Fin n × Fin n => E (x ij) * d ij.2) =
        (fun ij : Fin n × Fin n => B ij.1 ij.2) := by
      funext ij
      unfold B
      rw [Matrix.mul_diagonal]
      rfl
    rw [hb]
    unfold r
    rw [value_tr_map, value_tr_eval]
    have h := value_lift_integral R e A p hp (M * (U⁻¹).val)
    rw [value_cancel_left R A U V d hfac M] at h
    exact h
  have h := value_diag R e r d hr m
  rw [R.mem_nonunits_iff, map_mul] at h
  unfold r at h
  rw [coeff_map, show R.valuation (R.subtype ((value_tr e V.val p).coeff m)) = 1 from
    (R.valuation_eq_one_iff _).mp hm, one_mul] at h
  exact h

end PIIntegral100.HK

/-! ### Valuative criterion for right SL translates -/

namespace PIIntegral100.HK

open MvPolynomial

/-- If no polynomial in finitely many evaluations separates the right SL orbit
from the zero family, then after one change of basis every surviving monomial
has positive column weight for the same trace-zero real vector. -/
theorem hm_value {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} {Y : Type}
    (S : Subgroup (MatG n K)) (hS : ∀ x : MatG n K, x ∈ S ↔ x.val.det = 1)
    (f : Matrix (Fin n) (Fin n) K → Y → K) (p : Y → MvPolynomial (Fin n × Fin n) K)
    (hf : ∀ x y, f x y = eval (fun ij => x ij.1 ij.2) (p y))
    (hp : ∃ s : Finset (MvPolynomial (Fin n × Fin n) K),
      ∀ y, p y ∈ Submodule.span K (s : Set _))
    (hcl : ¬ ∃ P : MvPolynomial (Matrix (Fin n) (Fin n) K × Y) K,
      eval (fun _ => 0) P = 0 ∧ ∀ s : S, eval (fun z => f (z.1 * s.val.val) z.2) P = 1) :
    ∃ (A : MatG n K) (w : Fin n → ℝ) (p : Y → MvPolynomial (Fin n × Fin n) K),
      (∑ j, w j) = 0 ∧
      (∀ x y, f (x * (A⁻¹).val) y = eval (fun ij => x ij.1 ij.2) (p y)) ∧
      (∀ y m, m ∈ (p y).support → 0 < ∑ ij : Fin n × Fin n, (m ij : ℝ) * w ij.2) ∧
      ∃ s : Finset (MvPolynomial (Fin n × Fin n) K), ∀ y, p y ∈ Submodule.span K (s : Set _) := by
  obtain ⟨L, hL, R, e, A, hA, hsmall⟩ := value_family S hS f p hf hcl
  obtain ⟨U, V, d, hd, hfac⟩ := val_factor R A
  have hdet := value_det R A U V d hA hfac
  obtain ⟨B, hB⟩ := value_specialize R e V
  let q := fun y => value_tr (RingHom.id K) B.val (p y)
  have hq := value_span B.val p hp
  obtain ⟨T, hT⟩ := value_finite_support q hq
  have hpos (m : (Fin n × Fin n) →₀ ℕ) (hm : m ∈ T) :
      R.valuation (∏ ij : Fin n × Fin n, d ij.2 ^ m ij) < 1 := by
    obtain ⟨y, hy⟩ := (hT m).mp hm
    exact value_factored R e A U V d hfac (p y) (fun x => hsmall x y) m (hB _ m hy)
  obtain ⟨w, hw, hwpos⟩ := value_weights R d hd hdet T hpos
  refine ⟨B⁻¹, w, q, hw, ?_, fun y m hm => hwpos m ((hT m).mpr ⟨y, hm⟩), hq⟩
  intro x y
  unfold q
  rw [inv_inv, hf, value_tr_eval]
  rfl

end PIIntegral100.HK
end

end HKValue

section HKFlag

noncomputable section

/-!
Column weights of matrix polynomials.  We use real weights throughout.  No
choice of a common denominator is needed for the optimal flag argument.
-/

namespace PIIntegral100.HK.Flag
open MvPolynomial hiding funext
open scoped Pointwise

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Expon (n : ℕ) := Pair n →₀ ℕ
abbrev Poly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Pair n) K
abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

variable {n : ℕ} {K Y : Type} [Field K]

/-- A uniform finite set of exponents for a family, allowing infinitely many members. -/
def Limited (p : Y → Poly n K) : Prop :=
  ∃ s : Finset (Expon n), ∀ y, (p y).support ⊆ s

theorem Limited.fixed (p : Poly n K) : Limited (fun _ : Y => p) :=
  ⟨p.support, fun _ => Finset.Subset.refl _⟩

theorem Limited.scalar (c : Y → K) : Limited (n := n) (fun y => C (c y)) :=
  ⟨{0}, fun _ => support_monomial_subset⟩

theorem Limited.add {p q : Y → Poly n K} (hp : Limited p) (hq : Limited q) :
    Limited (fun y => p y + q y) := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  exact ⟨s ∪ t, fun y => support_add.trans (Finset.union_subset_union (hs y) (ht y))⟩

theorem Limited.mul {p q : Y → Poly n K} (hp : Limited p) (hq : Limited q) :
    Limited (fun y => p y * q y) := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  exact ⟨s + t, fun y => (support_mul _ _).trans (Finset.add_subset_add (hs y) (ht y))⟩

theorem Limited.sum {α : Type} (s : Finset α) {p : α → Y → Poly n K}
    (hp : ∀ a, Limited (p a)) : Limited (fun y => ∑ a ∈ s, p a y) := by
  choose t ht using hp
  refine ⟨s.biUnion t, fun y m hm => ?_⟩
  obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp (support_sum hm)
  exact Finset.mem_biUnion.mpr ⟨a, ha, ht a y h⟩

theorem Limited.span {p : Y → Poly n K} (hp : Limited p) :
    ∃ s : Finset (Poly n K), ∀ y, p y ∈ Submodule.span K (s : Set _) := by
  classical
  obtain ⟨s, hs⟩ := hp
  refine ⟨s.image (fun m => monomial m 1), fun y => ?_⟩
  rw [Finset.coe_image, ← restrictSupport_eq_span, mem_restrictSupport_iff]
  exact hs y

/-- Substitute the entries of the matrix product X B. -/
def shift (B : Mat n K) : Poly n K →ₐ[K] Poly n K :=
  bind₁ (fun ij => ∑ k, X (ij.1, k) * C (B k ij.2))

theorem eval_bind {α β : Type} (x : β → K) (u : α → MvPolynomial β K)
    (p : MvPolynomial α K) :
    eval x (bind₁ u p) = eval (fun i => eval x (u i)) p :=
  eval₂Hom_bind₁ (RingHom.id K) x u p

def atMat (x : Mat n K) : Poly n K →+* K :=
  eval (fun ij => x ij.1 ij.2)

theorem eval_shift (B x : Mat n K) (p : Poly n K) :
    atMat x (shift B p) = atMat (x * B) p := by
  simp only [atMat, shift, eval_bind, map_sum, map_mul, eval_X, eval_C, Matrix.mul_apply]

theorem poly_ext [Infinite K] {p q : Poly n K} (h : ∀ x, atMat x p = atMat x q) :
    p = q :=
  MvPolynomial.funext (fun x => h (Matrix.of fun i j => x (i, j)))

theorem limited_shift_one (q : Poly n K) : Limited (fun B : Mat n K => shift B q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [shift, bind₁_C_right]
    exact Limited.fixed _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p ij hp =>
    simp only [map_mul]
    refine Limited.mul (q := fun B => shift B (X ij)) hp ?_
    simp only [shift, bind₁_X_right]
    apply Limited.sum (n := n) (Y := Mat n K) (K := K) (Finset.univ : Finset (Fin n))
      (p := fun k B => X (ij.1, k) * C (B k ij.2))
    intro k
    exact (Limited.fixed (Y := Mat n K) (X (ij.1, k) : Poly n K)).mul
      (Limited.scalar (fun B : Mat n K => B k ij.2))

theorem limited_shift {p : Y → Poly n K}
    (hp : ∃ s : Finset (Poly n K), ∀ y, p y ∈ Submodule.span K (s : Set _)) :
    ∃ t : Finset (Expon n), ∀ (B : Mat n K) y, (shift B (p y)).support ⊆ t := by
  obtain ⟨s, hs⟩ := hp
  choose u hu using (fun q : Poly n K => limited_shift_one q)
  let t := s.biUnion u
  refine ⟨t, fun B y => ?_⟩
  let W := (restrictSupport K (t : Set _)).comap (shift B).toLinearMap
  have h : Submodule.span K (s : Set _) ≤ W := by
    apply Submodule.span_le.mpr
    intro q hq
    change shift B q ∈ restrictSupport K (t : Set _)
    rw [mem_restrictSupport_iff]
    intro m hm
    exact Finset.mem_biUnion.mpr ⟨q, hq, hu q B hm⟩
  have hy : shift B (p y) ∈ restrictSupport K (t : Set (Expon n)) := h (hs y)
  rw [mem_restrictSupport_iff] at hy
  exact hy

def score (w : Fin n → ℝ) (m : Expon n) : ℝ :=
  ∑ ij : Pair n, (m ij : ℝ) * w ij.2

theorem score_add (w : Fin n → ℝ) (m m' : Expon n) :
    score w (m + m') = score w m + score w m' := by
  simp only [score, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem score_single (w : Fin n → ℝ) (ij : Pair n) :
    score w (Finsupp.single ij 1) = w ij.2 := by
  simp [score, Finsupp.single_apply, ite_mul]

def Above (w : Fin n → ℝ) (r : ℝ) (p : Poly n K) : Prop :=
  ∀ m ∈ p.support, r ≤ score w m

variable {w z : Fin n → ℝ} {r t : ℝ}

theorem Above.weaken {p : Poly n K} (h : Above w r p) (ht : t ≤ r) : Above w t p :=
  fun m hm => ht.trans (h m hm)

theorem Above.scalar (w : Fin n → ℝ) (c : K) : Above (K := K) w 0 (C c) := by
  intro m hm
  obtain rfl : m = 0 := Finset.mem_singleton.mp (support_monomial_subset hm)
  simp [score]

theorem Above.mul {p q : Poly n K} (hp : Above w r p) (hq : Above w t q) :
    Above w (r + t) (p * q) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  rw [score_add]
  exact add_le_add (hp _ ha) (hq _ hb)

theorem Above.pow {p : Poly n K} (hp : Above w r p) (k : ℕ) :
    Above w ((k : ℝ) * r) (p ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero, Nat.cast_zero, zero_mul, C_1] using Above.scalar w (1 : K)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hp

theorem Above.prod {α : Type} (s : Finset α) {p : α → Poly n K} {b : α → ℝ}
    (h : ∀ a, Above w (b a) (p a)) : Above w (∑ a ∈ s, b a) (∏ a ∈ s, p a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Finset.prod_empty, C_1] using Above.scalar w (1 : K)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a).mul ih

theorem Above.sum {α : Type} (s : Finset α) {p : α → Poly n K}
    (h : ∀ a ∈ s, Above w r (p a)) : Above w r (∑ a ∈ s, p a) := by
  intro m hm
  obtain ⟨a, ha, hm⟩ := Finset.mem_biUnion.mp (support_sum hm)
  exact h a ha m hm

theorem above_shift_X (B : Mat n K) (hB : ∀ i j, B i j ≠ 0 → w j ≤ z i)
    (ij : Pair n) : Above z (w ij.2) (shift B (X ij)) := by
  rw [shift, bind₁_X_right]
  apply Above.sum
  intro k _
  by_cases hk : B k ij.2 = 0
  · simp [hk, Above]
  have hx : Above z (w ij.2) (X (ij.1, k) : Poly n K) := by
    intro m hm
    rw [support_X, Finset.mem_singleton] at hm
    rw [hm, score_single]
    exact hB k ij.2 hk
  simpa only [add_zero] using hx.mul (Above.scalar z (B k ij.2))

theorem Above.shifted {p : Poly n K} (hp : Above w r p)
    (B : Mat n K) (hB : ∀ i j, B i j ≠ 0 → w j ≤ z i) :
    Above z r (shift B p) := by
  rw [p.as_sum, map_sum]
  apply Above.sum
  intro m hm
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by intros; exact pow_zero _), map_mul, map_prod]
  have h1 : Above z 0 (shift B (C (p.coeff m))) := by
    rw [shift, bind₁_C_right]
    exact Above.scalar z _
  have h2 : Above z (score w m) (∏ ij : Pair n, shift B (X ij ^ m ij)) := by
    unfold score
    apply Above.prod
    intro ij
    rw [map_pow]
    exact (above_shift_X B hB ij).pow _
  exact (h1.mul h2).weaken (by rw [zero_add]; exact hp _ hm)

end PIIntegral100.HK.Flag

/-!
For each basis the normalized instability inequalities cut out a closed
polyhedron.  Uniform finite support leaves only finitely many such polyhedra.
A shortest feasible weight is unique after transport to a common basis.
-/

namespace PIIntegral100.HK.Flag
open MvPolynomial hiding funext

variable {n : ℕ} {K Y : Type} [Field K]

def exponents (p : Y → Poly n K) (A : MatG n K) : Set (Expon n) :=
  {m | ∃ y, m ∈ (shift (A⁻¹).val (p y)).support}

def chamber (s : Set (Expon n)) : Set (Fin n → ℝ) :=
  {w | (∑ i, w i) = 0 ∧ ∀ m ∈ s, 1 ≤ score w m}

def energy (w : Fin n → ℝ) : ℝ := ∑ i, (w i)^2

theorem exponents_bounded {p : Y → Poly n K}
    (hp : ∃ s : Finset (Poly n K), ∀ y, p y ∈ Submodule.span K (s : Set _)) :
    ∃ s : Set (Expon n), s.Finite ∧ ∀ A, exponents p A ⊆ s := by
  obtain ⟨t, ht⟩ := limited_shift hp
  refine ⟨t, t.finite_toSet, fun A m hm => ?_⟩
  obtain ⟨y, hy⟩ := hm
  exact ht (A⁻¹).val y hy

theorem chamber_closed (s : Set (Expon n)) : IsClosed (chamber s) := by
  have he : chamber s = {w : Fin n → ℝ | (∑ i, w i) = 0} ∩
      ⋂ m ∈ s, {w : Fin n → ℝ | 1 ≤ score w m} := by
    ext w
    simp [chamber]
  rw [he]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
  apply isClosed_iInter
  intro m
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const (by unfold score; fun_prop)

theorem chamber_nonempty {s : Set (Expon n)} (hs : s.Finite)
    (w : Fin n → ℝ) (hw : (∑ i, w i) = 0) (hpos : ∀ m ∈ s, 0 < score w m) :
    (chamber s).Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨w, hw, fun _ hm => False.elim hm⟩
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image s (score w) hs hne
  refine ⟨fun i => w i / score w m, ?_, ?_⟩
  · rw [← Finset.sum_div, hw, zero_div]
  · intro k hk
    have he : score (fun i => w i / score w m) k = score w k / score w m := by
      simp only [score, ← mul_div_assoc, Finset.sum_div]
    rw [he, le_div_iff₀ (hpos _ hm), one_mul]
    exact hmin _ hk

theorem shortest {T : Set (Fin n → ℝ)} (hT : IsClosed T) (h : T.Nonempty) :
    ∃ w ∈ T, ∀ z ∈ T, energy w ≤ energy z := by
  obtain ⟨w, hw⟩ := h
  let M := energy w + 1
  let B := Set.Icc (fun _ : Fin n => -M) (fun _ => M)
  have inBox (v : Fin n → ℝ) (hv : energy v ≤ energy w) : v ∈ B := by
    have hsq (i : Fin n) : (v i)^2 ≤ energy w :=
      le_trans (Finset.single_le_sum (f := fun j => (v j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hv
    constructor
    · intro i
      change -(energy w + 1) ≤ v i
      nlinarith [hsq i, sq_nonneg (v i + 1)]
    · intro i
      change v i ≤ energy w + 1
      nlinarith [hsq i, sq_nonneg (v i - 1)]
  have hK : IsCompact (B ∩ T) := isCompact_Icc.inter_right hT
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn ⟨w, inBox w le_rfl, hw⟩
    (show Continuous energy by unfold energy; fun_prop).continuousOn
  refine ⟨u, hu.2, fun v hv => ?_⟩
  rcases le_total (energy v) (energy w) with hl | hl
  · exact hmin ⟨inBox v hl, hv⟩
  · exact le_trans (hmin ⟨inBox w le_rfl, hw⟩) hl

theorem optimal_exists {p : Y → Poly n K}
    (hp : ∃ s : Finset (Poly n K), ∀ y, p y ∈ Submodule.span K (s : Set _))
    (A : MatG n K) (w : Fin n → ℝ) (hw : (∑ i, w i) = 0)
    (hpos : ∀ m ∈ exponents p A, 0 < score w m) :
    ∃ (B : MatG n K) (z : Fin n → ℝ), z ∈ chamber (exponents p B) ∧
      ∀ (C : MatG n K), ∀ v ∈ chamber (exponents p C), energy z ≤ energy v := by
  obtain ⟨t, ht, ht'⟩ := exponents_bounded hp
  have hf : (Set.range (exponents p)).Finite := by
    apply ht.powerset.subset
    rintro _ ⟨B, rfl⟩
    exact ht' B
  let T := ⋃ s ∈ Set.range (exponents p), chamber s
  have hT : IsClosed T := hf.isClosed_biUnion (fun s _ => chamber_closed s)
  have hmem (v : Fin n → ℝ) : v ∈ T ↔ ∃ B, v ∈ chamber (exponents p B) := by
    simp [T]
  obtain ⟨v, hv⟩ := chamber_nonempty (ht.subset (ht' A)) w hw hpos
  obtain ⟨z, hz, hmin⟩ := shortest hT ⟨v, (hmem v).mpr ⟨A, hv⟩⟩
  obtain ⟨B, hB⟩ := (hmem z).mp hz
  exact ⟨B, z, hB, fun C u hu => hmin u ((hmem u).mpr ⟨C, hu⟩)⟩

def average (w z : Fin n → ℝ) : Fin n → ℝ := fun i => (w i + z i) / 2

theorem average_mem {s : Set (Expon n)} {w z : Fin n → ℝ}
    (hw : w ∈ chamber s) (hz : z ∈ chamber s) : average w z ∈ chamber s := by
  constructor
  · simp only [average, ← Finset.sum_div, Finset.sum_add_distrib, hw.1, hz.1, add_zero,
      zero_div]
  intro m hm
  have h : score (average w z) m = (score w m + score z m) / 2 := by
    simp only [score, average, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [h]
  linarith [hw.2 m hm, hz.2 m hm]

theorem equal_of_optimal {w z : Fin n → ℝ} (hz : energy z = energy w)
    (h : energy w ≤ energy (average w z)) : w = z := by
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hlt : energy (average w z) < ∑ j, ((w j)^2 + (z j)^2) / 2 := by
    apply Finset.sum_lt_sum
    · intro j _
      unfold average
      nlinarith [sq_nonneg (w j - z j)]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      unfold average
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hlt
  change energy (average w z) < (energy w + energy z) / 2 at hlt
  linarith

theorem shift_comp [Infinite K] (A B : MatG n K) (q : Poly n K) :
    shift (B⁻¹*A).val (shift (A⁻¹).val q) = shift (B⁻¹).val q := by
  apply poly_ext
  intro x
  rw [eval_shift, eval_shift, eval_shift, Matrix.mul_assoc,
    ← Units.val_mul, mul_inv_cancel_right]

theorem transfer [Infinite K] {p : Y → Poly n K} {A B : MatG n K}
    {w z : Fin n → ℝ} (hw : w ∈ chamber (exponents p A)) (hz : (∑ i, z i) = 0)
    (h : ∀ i j, (B⁻¹*A).val i j ≠ 0 → w j ≤ z i) :
    z ∈ chamber (exponents p B) := by
  refine ⟨hz, fun m hm => ?_⟩
  obtain ⟨y, hy⟩ := hm
  have ha : Above w 1 (shift (A⁻¹).val (p y)) :=
    fun k hk => hw.2 k ⟨y, hk⟩
  rw [← shift_comp A B] at hy
  exact ha.shifted _ h m hy

/-- Two minimizing bases with the same weight define the same filtration. -/
theorem unique_flag [Infinite K] {p : Y → Poly n K} {A B : MatG n K}
    {w : Fin n → ℝ} (hA : w ∈ chamber (exponents p A)) (hB : w ∈ chamber (exponents p B))
    (hmin : ∀ (C : MatG n K), ∀ z ∈ chamber (exponents p C), energy w ≤ energy z) :
    ∀ i j, (A⁻¹*B).val i j ≠ 0 → w j ≤ w i := by
  obtain ⟨C, σ, hAC, _, hCA, hCB⟩ := common_basis A B w w
  let z : Fin n → ℝ := fun i => w (σ i)
  have hz : (∑ i, z i) = 0 := (Equiv.sum_comp σ w).trans hA.1
  have h1 : w ∈ chamber (exponents p C) := transfer hA hA.1 hCA
  have h2 : z ∈ chamber (exponents p C) := transfer hB hz hCB
  have he : w = z := equal_of_optimal (Equiv.sum_comp σ (fun i => (w i)^2))
    (hmin C _ (average_mem h1 h2))
  intro i j hij
  have hprod : (A⁻¹*C)*(C⁻¹*B) = A⁻¹*B := by rw [mul_assoc, mul_inv_cancel_left]
  rw [← hprod, Units.val_mul, Matrix.mul_apply] at hij
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  have h₁ := hAC i k (left_ne_zero_of_mul hk)
  have h₂ : w j ≤ z k := hCB k j (right_ne_zero_of_mul hk)
  exact h₂.trans ((congrFun he k).symm.le.trans h₁)

variable {G : Type} [Group G]

/-- A weighted filtration in an irreducible representation has a single jump. -/
theorem trivial_weight (ρ : G →* MatG n K) (hρ : Irred ρ) (A : MatG n K)
    (w : Fin n → ℝ) (hw : (∑ i, w i) = 0)
    (h : ∀ g i j, (A⁻¹*(ρ g * A)).val i j ≠ 0 → w j ≤ w i) :
    w = 0 := by
  have hle (j i : Fin n) : w j ≤ w i := by
    let V : Set (Fin n → K) := {x | ∀ k, w k < w j → (A⁻¹).val.mulVec x k = 0}
    let M : AddSubmonoid (Fin n → K) :=
      ⟨⟨V, by
          intro x y hx hy k hk
          rw [Matrix.mulVec_add, Pi.add_apply, hx k hk, hy k hk, zero_add]⟩, by
          intro k _
          rw [Matrix.mulVec_zero, Pi.zero_apply]⟩
    let W : Submodule K (Fin n → K) :=
      ⟨M, by
        intro a x hx k hk
        rw [Matrix.mulVec_smul, Pi.smul_apply, hx k hk, smul_zero]⟩
    have hinv (g : G) (x : Fin n → K) (hx : x ∈ W) : (ρ g).val.mulVec x ∈ W := by
      intro k hk
      have he : (A⁻¹).val.mulVec ((ρ g).val.mulVec x) =
          (A⁻¹*(ρ g*A)).val.mulVec ((A⁻¹).val.mulVec x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul,
          ← Units.val_mul, mul_assoc, mul_inv_cancel_right]
      rw [he]
      change (∑ l, (A⁻¹*(ρ g*A)).val k l * (A⁻¹).val.mulVec x l) = 0
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : (A⁻¹*(ρ g*A)).val k l = 0
      · exact mul_eq_zero_of_left hl _
      · exact mul_eq_zero_of_right _ (hx l (lt_of_le_of_lt (h g k l hl) hk))
    let v (k : Fin n) := A.val.mulVec (Pi.single k (1 : K))
    have hv (k : Fin n) : (A⁻¹).val.mulVec (v k) = Pi.single k (1 : K) := by
      unfold v
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have hmem : v j ∈ W := by
      intro k hk
      rw [hv, Pi.single_eq_of_ne (show k ≠ j from ne_of_apply_ne w hk.ne)]
    rcases hρ W hinv with hbot | htop
    · rw [hbot, Submodule.mem_bot] at hmem
      have h₁ := hv j
      rw [hmem, Matrix.mulVec_zero] at h₁
      have h₂ : (0 : K) = 1 := by
        simpa only [Pi.zero_apply, Pi.single_eq_same] using congrFun h₁ j
      exact (zero_ne_one h₂).elim
    · by_contra! hji
      have hi : v i ∈ W := htop.symm ▸ Submodule.mem_top
      have h₀ := hi i hji
      rw [hv, Pi.single_eq_same] at h₀
      exact one_ne_zero h₀
  funext j
  have he : (∑ i, w i) = ∑ _ : Fin n, w j :=
    Finset.sum_congr rfl (fun i _ => (hle i j).antisymm (hle j i))
  rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left (by exact_mod_cast j.pos.ne')

theorem preserve [Infinite K] {p : Y → Poly n K} (ρ : G →* MatG n K)
    (f : Mat n K → Y → K) (hf : ∀ x y, f x y = atMat x (p y))
    (hs : ∀ g y, ∃ (y' : Y) (c : K), ∀ x, f (x * (ρ g).val) y = c * f x y')
    {A : MatG n K} {w : Fin n → ℝ} (hw : w ∈ chamber (exponents p A)) (g : G) :
    w ∈ chamber (exponents p (ρ g * A)) := by
  refine ⟨hw.1, fun m hm => ?_⟩
  obtain ⟨y, hy⟩ := hm
  obtain ⟨y', c, hc⟩ := hs g⁻¹ y
  have he : shift ((ρ g * A)⁻¹).val (p y) =
      C c * shift (A⁻¹).val (p y') := by
    apply poly_ext
    intro x
    rw [eval_shift, map_mul, eval_shift, ← hf, ← hf, mul_inv_rev,
      Units.val_mul, ← Matrix.mul_assoc, ← map_inv ρ, hc]
    simp only [atMat, eval_C]
  rw [he] at hy
  have ha : Above w 1 (shift (A⁻¹).val (p y')) := fun k hk => hw.2 k ⟨y', hk⟩
  simpa only [zero_add] using ((Above.scalar w c).mul ha) m hy

/-- A nonzero semi-invariant family with irreducible right action has no
strictly positive weight in any basis. -/
theorem no_instability [Infinite K] (ρ : G →* MatG n K) (hρ : Irred ρ)
    (f : Mat n K → Y → K) (p : Y → Poly n K) (hf : ∀ x y, f x y = atMat x (p y))
    (hp : ∃ s : Finset (Poly n K), ∀ y, p y ∈ Submodule.span K (s : Set _))
    (hn : ∃ x y, f x y ≠ 0)
    (hs : ∀ g y, ∃ (y' : Y) (c : K), ∀ x, f (x * (ρ g).val) y = c * f x y')
    (B : MatG n K) (z : Fin n → ℝ) (q : Y → Poly n K) (hz : (∑ i, z i) = 0)
    (he : ∀ x y, f (x * (B⁻¹).val) y = atMat x (q y))
    (hpos : ∀ y m, m ∈ (q y).support → 0 < score z m) : False := by
  have hB : ∀ m ∈ exponents p B, 0 < score z m := by
    rintro m ⟨y, hy⟩
    have hq : shift (B⁻¹).val (p y) = q y := by
      apply poly_ext
      intro x
      rw [eval_shift, ← hf, he]
    rw [hq] at hy
    exact hpos y m hy
  obtain ⟨A, w, hw, hmin⟩ := optimal_exists hp B z hz hB
  have hw0 : w = 0 := trivial_weight ρ hρ A w hw.1
    (fun g => unique_flag hw (preserve ρ f hf hs hw g) hmin)
  obtain ⟨x, y, hxy⟩ := hn
  have hne : shift (A⁻¹).val (p y) ≠ 0 := by
    intro heq
    have h := congrArg (atMat (x * A.val)) heq
    rw [eval_shift, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, ← hf, map_zero] at h
    exact hxy h
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hne
  have h := hw.2 m ⟨y, mem_support_iff.mpr hm⟩
  norm_num [hw0, score] at h

end PIIntegral100.HK.Flag

/-!
Fix a single block.  Translate the regular function in that block and clear
a uniform power of the determinant.  A further determinant factor makes the
extension zero on all singular matrices.
-/

namespace PIIntegral100.HK.Flag
open MvPolynomial hiding funext

variable {K : Type} [Field K] {n : ℕ}

def generic (n : ℕ) (K : Type) [Field K] : Mat n (Poly n K) :=
  Matrix.of fun i j => X (i, j)

theorem generic_eval (x : Mat n K) : (atMat x).mapMatrix (generic n K) = x := by
  ext i j
  change eval (fun ij : Pair n => x ij.1 ij.2) (X (i,j)) = x i j
  rw [eval_X]

theorem generic_det (x : Mat n K) : atMat x (generic n K).det = x.det := by
  rw [RingHom.map_det, generic_eval]

theorem generic_adj (x : MatG n K) (i j : Fin n) :
    atMat x.val ((generic n K).adjugate i j) = x.val.det * (x⁻¹).val i j := by
  have he : x.val.adjugate = x.val.det • (x⁻¹).val := by
    calc
      _ = x.val.adjugate * x.val * (x⁻¹).val := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = _ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  change (atMat x.val).mapMatrix (generic n K).adjugate i j = _
  rw [RingHom.map_adjugate, generic_eval, he, Matrix.smul_apply, smul_eq_mul]

variable {ι : Type} [DecidableEq ι] {d : ι → ℕ}

def ins (i : ι) (x : MatG (d i) K) : Blocks d K := Pi.mulSingle i x

theorem ins_mul (i : ι) (x y : MatG (d i) K) :
    ins (d := d) i (x * y) = ins i x * ins i y :=
  Pi.mulSingle_mul (f := fun j => MatG (d j) K) i x y

theorem ins_one (i : ι) : ins (d := d) i (1 : MatG (d i) K) = 1 := by
  simp [ins]

def Cleared (i : ι) (D : Blocks d K → K) : Prop :=
  ∃ (N : ℕ) (p : Blocks d K → Poly (d i) K), Limited p ∧
    ∀ (x : MatG (d i) K) (y : Blocks d K),
      atMat x.val (p y) = x.val.det ^ N * D (y * ins i x)

variable {i : ι} {D E : Blocks d K → K}

theorem Cleared.scalar (i : ι) (c : K) : Cleared i (fun _ : Blocks d K => c) := by
  refine ⟨0, fun _ => C c, Limited.fixed _, ?_⟩
  intro x y
  simp [atMat]

theorem Cleared.add (hD : Cleared i D) (hE : Cleared i E) :
    Cleared i (fun y => D y + E y) := by
  obtain ⟨N, p, hp, he⟩ := hD
  obtain ⟨M, q, hq, hf⟩ := hE
  let δ := (generic (d i) K).det
  refine ⟨N+M, fun y => p y * δ^M + q y * δ^N,
    (hp.mul (Limited.fixed _)).add (hq.mul (Limited.fixed _)), ?_⟩
  intro x y
  simp only [δ, map_add, map_mul, map_pow, he, hf, generic_det, pow_add]
  ring

theorem Cleared.mul (hD : Cleared i D) (hE : Cleared i E) :
    Cleared i (fun y => D y * E y) := by
  obtain ⟨N, p, hp, he⟩ := hD
  obtain ⟨M, q, hq, hf⟩ := hE
  refine ⟨N+M, fun y => p y * q y, hp.mul hq, ?_⟩
  intro x y
  rw [map_mul, he, hf, pow_add]
  ring

theorem Cleared.coord_direct (i : ι) (a b : Fin (d i)) :
    Cleared i (fun y : Blocks d K => (y i).val a b) := by
  let q : Fin (d i) → Blocks d K → Poly (d i) K :=
    fun k y => C ((y i).val a k) * X (k,b)
  have hq (k : Fin (d i)) : Limited (q k) :=
    (Limited.scalar (fun y : Blocks d K => (y i).val a k)).mul
      (Limited.fixed (X (k,b) : Poly (d i) K))
  refine ⟨0, fun y => ∑ k, q k y, Limited.sum _ hq, ?_⟩
  intro x y
  simp only [atMat, q, map_sum, map_mul, eval_C, eval_X, pow_zero, one_mul,
    Pi.mul_apply, ins, Pi.mulSingle_eq_same, Units.val_mul, Matrix.mul_apply]

theorem Cleared.coord_inverse (i : ι) (a b : Fin (d i)) :
    Cleared i (fun y : Blocks d K => ((y i)⁻¹).val a b) := by
  let q : Fin (d i) → Blocks d K → Poly (d i) K :=
    fun k y => (generic (d i) K).adjugate a k * C (((y i)⁻¹).val k b)
  have hq (k : Fin (d i)) : Limited (q k) :=
    (Limited.fixed (Y := Blocks d K) ((generic (d i) K).adjugate a k)).mul
      (Limited.scalar (fun y : Blocks d K => ((y i)⁻¹).val k b))
  refine ⟨1, fun y => ∑ k, q k y, Limited.sum _ hq, ?_⟩
  intro x y
  simp only [q, map_sum, map_mul, generic_adj, pow_one, Pi.mul_apply,
    ins, Pi.mulSingle_eq_same, mul_inv_rev, Units.val_mul, Matrix.mul_apply]
  simp only [atMat, eval_C, Finset.mul_sum, mul_assoc]

theorem Cleared.coord (i : ι) (a : BSlot d) :
    Cleared i (fun y : Blocks d K => bcoord y a) := by
  rcases a with ⟨j, v⟩
  by_cases hj : j = i
  · subst j
    rcases v with ⟨b, k, l⟩
    cases b
    · exact Cleared.coord_inverse i k l
    · exact Cleared.coord_direct i k l
  · refine ⟨0, fun y => C (PIIntegral100.coord (y j) v), Limited.scalar _, ?_⟩
    intro x y
    simp only [atMat, eval_C, bcoord, Pi.mul_apply, ins, Pi.mulSingle_eq_of_ne hj,
      mul_one, pow_zero, one_mul]

theorem cleared_of_reg (i : ι) (hD : RegOn bcoord D) : Cleared i D := by
  obtain ⟨P, hP⟩ := hD
  rw [show D = (fun y => eval (bcoord y) P) from funext hP]
  clear hP
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact Cleared.scalar i _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p a hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (Cleared.coord i a)

def Extended (i : ι) (D : Blocks d K → K) (N : ℕ)
    (f : Mat (d i) K → Blocks d K → K) : Prop :=
  (∀ (x : MatG (d i) K) y, f x.val y = x.val.det ^ N * D (y * ins i x)) ∧
  ∀ (x : Mat (d i) K) y, x.det = 0 → f x y = 0

theorem extend (i : ι) (hD : RegOn bcoord D) :
    ∃ (N : ℕ) (f : Mat (d i) K → Blocks d K → K) (p : Blocks d K → Poly (d i) K),
      Extended i D N f ∧ Limited p ∧ ∀ x y, f x y = atMat x (p y) := by
  obtain ⟨N, p, hp, he⟩ := cleared_of_reg i hD
  let q := fun y => p y * (generic (d i) K).det
  refine ⟨N+1, fun x y => atMat x (q y), q, ⟨?_, ?_⟩, hp.mul (Limited.fixed _),
    fun _ _ => rfl⟩
  · intro x y
    simp only [q, map_mul, he, generic_det, pow_succ]
    ring
  · intro x y hx
    simp only [q, map_mul, generic_det, hx, mul_zero]

variable {N : ℕ} {f : Mat (d i) K → Blocks d K → K}

theorem Extended.nonzero (hf : Extended i D N f) (hD : ∃ y, D y ≠ 0) :
    ∃ x y, f x y ≠ 0 := by
  obtain ⟨y, hy⟩ := hD
  refine ⟨(1 : MatG (d i) K).val, y, ?_⟩
  rw [hf.1, ins_one, mul_one, Units.val_one, Matrix.det_one, one_pow, one_mul]
  exact hy

theorem Extended.semi {G : Type} [Group G] (hf : Extended i D N f)
    (ρ : G →* Blocks d K) (χ : G → K) (hχ : ∀ g y, D (y * ρ g) = χ g * D y) :
    ∀ g y, ∃ (y' : Blocks d K) (c : K), ∀ x, f (x * (ρ g i).val) y = c * f x y' := by
  intro g y
  let v := y * ins i (ρ g i) * (ρ g)⁻¹
  have hv (z : MatG (d i) K) : y * ins i (z * ρ g i) = v * ins i z * ρ g := by
    funext j
    by_cases h : j = i
    · subst j
      simp [v, ins, mul_assoc]
    · simp [v, ins, Pi.mulSingle_eq_of_ne h, mul_assoc]
  refine ⟨v, (ρ g i).val.det ^ N * χ g, fun x => ?_⟩
  by_cases hx : x.det = 0
  · rw [hf.2 _ y (by rw [Matrix.det_mul, hx, zero_mul]), hf.2 _ v hx, mul_zero]
  · let z := Matrix.GeneralLinearGroup.mkOfDetNeZero x hx
    change f (z * ρ g i).val y = _ * f z.val v
    rw [hf.1, hf.1, hv, hχ, Units.val_mul, Matrix.det_mul, mul_pow]
    ring

variable {S : Subgroup (MatG (d i) K)}

theorem Extended.evaluation (hf : Extended i D N f)
    (hS : ∀ x : MatG (d i) K, x ∈ S ↔ x.val.det = 1)
    (z : Mat (d i) K × Blocks d K) :
    ∃ Q : MvPolynomial (Blocks d K) K, eval (fun _ => 0) Q = 0 ∧
      ∀ s : S, eval (fun y => D (y * ins i s.val)) Q = f (z.1 * s.val.val) z.2 := by
  rcases z with ⟨x, y⟩
  by_cases hx : x.det = 0
  · refine ⟨0, map_zero _, fun s => ?_⟩
    exact (map_zero _).trans (hf.2 _ _ (by rw [Matrix.det_mul, hx, zero_mul])).symm
  · let a := Matrix.GeneralLinearGroup.mkOfDetNeZero x hx
    refine ⟨C (a.val.det ^ N) * X (y * ins i a), by simp, fun s => ?_⟩
    rw [map_mul, eval_C, eval_X]
    change a.val.det ^ N * D (y * ins i a * ins i s.val) = f (a * s.val).val y
    rw [hf.1, ins_mul, Units.val_mul, Matrix.det_mul, (hS s.val).mp s.property,
      mul_one, mul_assoc]

theorem Extended.descend (hf : Extended i D N f)
    (hS : ∀ x : MatG (d i) K, x ∈ S ↔ x.val.det = 1)
    (h : ∃ P : MvPolynomial (Mat (d i) K × Blocks d K) K, eval (fun _ => 0) P = 0 ∧
      ∀ s : S, eval (fun z => f (z.1 * s.val.val) z.2) P = 1) :
    ∃ Q : MvPolynomial (Blocks d K) K, eval (fun _ => 0) Q = 0 ∧
      ∀ s : S, eval (fun y => D (y * ins i s.val)) Q = 1 := by
  obtain ⟨P, h0, h1⟩ := h
  choose q hq0 hq using (hf.evaluation hS)
  refine ⟨bind₁ q P, ?_, fun s => ?_⟩
  · rw [eval_bind]
    simpa only [hq0] using h0
  · rw [eval_bind]
    simpa only [hq] using h1 s

end PIIntegral100.HK.Flag

/-!
Separation of the zero function from translates by the special linear
subgroup of one block.  Other blocks can be changed freely in the test
points.  Thus simultaneous semi-invariance suffices.
-/

namespace PIIntegral100.HK
open MvPolynomial hiding funext

theorem separate_block {K ι G : Type} [Field K] [IsAlgClosed K]
    [DecidableEq ι] [Group G] {d : ι → ℕ} (ρ : G →* Blocks d K) (i : ι)
    (hρ : Irred ((Pi.evalMonoidHom (fun j => MatG (d j) K) i).comp ρ))
    (S : Subgroup (MatG (d i) K))
    (hS : ∀ x : MatG (d i) K, x ∈ S ↔ x.val.det = 1)
    (D : Blocks d K → K) (hreg : RegOn bcoord D) (hD : ∃ x, D x ≠ 0)
    (χ : G → K) (hχ : ∀ g x, D (x * ρ g) = χ g * D x) :
    ∃ P : MvPolynomial (Blocks d K) K, eval (fun _ => 0) P = 0 ∧
      ∀ s : S, eval (fun x => D (x * Pi.mulSingle i s.val)) P = 1 := by
  obtain ⟨N, f, p, he, hp, hf⟩ := Flag.extend i hreg
  apply he.descend hS
  by_contra hcl
  obtain ⟨B, z, q, hz, hq, hpos, _⟩ := hm_value S hS f p hf hp.span hcl
  exact Flag.no_instability _ hρ f p hf hp.span (he.nonzero hD)
    (he.semi ρ χ hχ) B z q hz hq hpos

end PIIntegral100.HK
end

end HKFlag

section BKStepCore

/-! Successive special-linear averaging. At each stage retain one homogeneous
piece nonzero at the distinguished semi-invariant. This keeps the transformed
function semi-invariant and allows separation on the next block. -/

noncomputable section
namespace PIIntegral100.BK
open MvPolynomial
variable {K : Type} [Field K] {M I : Type}

private def scalePoly (P : MvPolynomial M K) (f : M → K) : Polynomial K :=
  ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial i (eval f (homogeneousComponent i P))

private lemma scalePoly_eval (P : MvPolynomial M K) (f : M → K) (c : K) :
    Polynomial.eval c (scalePoly P f) = eval (c • f) P := by
  unfold scalePoly
  rw [Polynomial.eval_finsetSum]
  calc
    _ = ∑ i ∈ Finset.range (P.totalDegree + 1),
        eval (c • f) (homogeneousComponent i P) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.eval_monomial,
        (homogeneousComponent_isHomogeneous i P).eval_smul, mul_comm]
    _ = _ := by rw [← map_sum, sum_homogeneousComponent]

private lemma scalePoly_coeff (P : MvPolynomial M K) (f : M → K) (i : ℕ)
    (hi : i ∈ Finset.range (P.totalDegree + 1)) :
    (scalePoly P f).coeff i = eval f (homogeneousComponent i P) := by
  simp only [scalePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  simp [hi]

private lemma piece [Infinite K] {P : MvPolynomial M K} {D : M → K}
    (hP : eval 0 P = 0) (hD : eval D P ≠ 0) :
    ∃ (Q : MvPolynomial M K) (k : ℕ), eval 0 Q = 0 ∧ eval D Q ≠ 0 ∧
      Q.IsHomogeneous k ∧
      ∀ f g : M → K, (∀ c : K, eval (c • f) P = eval (c • g) P) → eval f Q = eval g Q := by
  have hn : (∑ i ∈ Finset.range (P.totalDegree + 1),
      eval D (homogeneousComponent i P)) ≠ 0 := by
    rwa [← map_sum, sum_homogeneousComponent]
  obtain ⟨k,hk,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨homogeneousComponent k P, k, ?_, hne, homogeneousComponent_isHomogeneous k P, ?_⟩
  · rw [eval_zero, constantCoeff_eq] at hP ⊢
    simp [coeff_homogeneousComponent,hP]
  intro f g h
  have e : scalePoly P f = scalePoly P g := by
    apply Polynomial.funext
    intro c
    rw [scalePoly_eval, scalePoly_eval, h]
  rw [← scalePoly_coeff P f k hk, ← scalePoly_coeff P g k hk, e]

section Orbit
variable [Group M]

def orbit (Q : MvPolynomial M K) (f : M → K) (x : M) : K :=
  eval (fun y => f (y*x)) Q

lemma orbit_one (Q : MvPolynomial M K) (f : M → K) : orbit Q f 1 = eval f Q := by
  simp only [orbit,mul_one]

def assemble (Q : MvPolynomial M K) (v : I → M) (P : MvPolynomial I K) :
    MvPolynomial M K := bind₁ (fun i => rename (fun z => z * v i) Q) P

lemma orbit_assemble (Q : MvPolynomial M K) (v : I → M) (P : MvPolynomial I K)
    (f : M → K) (x : M) :
    orbit (assemble Q v P) f x = eval (fun i => orbit Q f (v i * x)) P := by
  unfold assemble orbit
  rw [HK.Flag.eval_bind]
  simp only [eval_rename, Function.comp_def, mul_assoc]

lemma assemble_zero {Q : MvPolynomial M K} {P : MvPolynomial I K}
    (hQ : eval 0 Q = 0) (v : I → M) (hP : eval 0 P = 0) : eval 0 (assemble Q v P) = 0 := by
  unfold assemble
  rw [HK.Flag.eval_bind]
  have h (i : I) : eval (0 : M → K) (rename (fun z => z * v i) Q) = 0 := by
    rw [eval_rename]
    exact hQ
  simp only [h]
  exact hP
end Orbit

variable {ι : Type} {d : ι → ℕ}

def SameDet (t : Finset ι) (x y : Blocks d K) : Prop :=
  (∀ i, (x i).val.det = (y i).val.det) ∧ ∀ i, i ∉ t → x i = y i

lemma SameDet.left {t : Finset ι} {x y : Blocks d K} (h : SameDet t x y)
    (z : Blocks d K) : SameDet t (z*x) (z*y) := by
  constructor
  · intro i
    simp only [Pi.mul_apply, Units.val_mul, Matrix.det_mul, h.1]
  · intro i hi
    simp only [Pi.mul_apply, h.2 i hi]

def Stable (W : Submodule K (Blocks d K → K)) (t : Finset ι)
    (Q : MvPolynomial (Blocks d K) K) : Prop :=
  ∀ f ∈ W, ∀ x y, SameDet t x y → orbit Q f x = orbit Q f y

lemma stable_piece [Infinite K] {W : Submodule K (Blocks d K → K)}
    {t : Finset ι} {P : MvPolynomial (Blocks d K) K} {D : Blocks d K → K}
    (hP : eval 0 P = 0) (hD : eval D P ≠ 0) (h : Stable W t P) :
    ∃ (Q : MvPolynomial (Blocks d K) K) (k : ℕ),
      eval 0 Q = 0 ∧ eval D Q ≠ 0 ∧ Q.IsHomogeneous k ∧ Stable W t Q := by
  obtain ⟨Q,k,h0,h1,hh,he⟩ := piece hP hD
  refine ⟨Q,k,h0,h1,hh,fun f hf x y hxy => ?_⟩
  unfold orbit
  apply he
  intro c
  exact h (c • f) (W.smul_mem c hf) x y hxy

lemma reg_orbit (Q : MvPolynomial (Blocks d K) K) {D : Blocks d K → K}
    (hD : RegOn bcoord D) : RegOn bcoord (orbit Q D) := by
  obtain ⟨p,hp⟩ := hD
  have hz : BMat (tests (@bcoord K _ ι d)) (fun (_ : Unit) (x : Blocks d K) => x) :=
    fun _ => Bdd.coord _ _
  have hu : Bdd (tests bcoord) (fun (_ : Unit) (x : Blocks d K) => orbit Q D x) := by
    apply Bdd.poly (fun _ x y => D (y*x)) _ Q
    intro y
    simp only [hp]
    exact Bdd.poly _ ((BMat.const _ (fun _ : Unit => y)).mul hz) p
  obtain ⟨s,hs⟩ := hu
  exact packet_reg (hs ())

variable [DecidableEq ι]
open HK.Flag (ins ins_mul)

lemma same_insert {t : Finset ι} {i : ι} {x y : Blocks d K}
    (h : SameDet (insert i t) x y)
    (S : Subgroup (MatG (d i) K)) (hS : ∀ u : MatG (d i) K, u ∈ S ↔ u.val.det = 1) :
    ∃ u : S, SameDet t x (ins i u.val * y) := by
  let u := x i * (y i)⁻¹
  have hu : u.val.det = 1 := by
    have e : Matrix.GeneralLinearGroup.det (x i) = Matrix.GeneralLinearGroup.det (y i) :=
      Units.ext (h.1 i)
    have e' : Matrix.GeneralLinearGroup.det u = 1 := by
      rw [show u = _ from rfl, map_mul, map_inv, e, mul_inv_cancel]
    exact congrArg Units.val e'
  have he : (ins (d := d) i u * y) i = x i := by
    simp [ins,u]
  refine ⟨⟨u, (hS _).mpr hu⟩, ?_, ?_⟩
  · intro j
    change (x j).val.det = ((ins i u * y) j).val.det
    by_cases hij : j = i
    · subst j; rw [he]
    simp only [Pi.mul_apply, ins, Pi.mulSingle_eq_of_ne hij, one_mul, h.1]
  · intro j hj
    change x j = (ins i u * y) j
    by_cases hij : j = i
    · subst j; exact he.symm
    simp only [Pi.mul_apply, ins, Pi.mulSingle_eq_of_ne hij, one_mul]
    exact h.2 j (by simp [hij,hj])

abbrev space (s : Finset (MvPolynomial (BSlot d) K)) :
    Submodule K (Blocks d K → K) := packet (tests bcoord) s

lemma bounded_orbit (s : Finset (MvPolynomial (BSlot d) K))
    (i : ι) (S : Subgroup (MatG (d i) K)) (R : MvPolynomial (Blocks d K) K) :
    ∃ t : Finset (MvPolynomial (Slot (d i)) K), ∀ f ∈ space s, ∀ x : Blocks d K,
      (fun u : S => orbit R f (ins i u.val * x)) ∈ packet (tests (fun u : S => coord u.val)) t := by
  let A := (space s) × Blocks d K
  let b := tests (fun u : S => coord u.val)
  have h : Bdd b (fun (a : A) (u : S) => orbit R a.1.val (ins i u.val * a.2)) := by
    apply Bdd.poly (fun (a : A) (u : S) y => a.1.val (y * (ins i u.val * a.2))) _ R
    intro y
    exact Bdd.family bcoord s (fun a : A => a.1.val) (fun a => a.1.property)
      (fun a u => y * (ins i u.val * a.2))
      ((BMat.const b (fun _ : A => y)).mul
        ((BMat.single i S).mul (BMat.const b (fun a : A => a.2))))
  obtain ⟨t,ht⟩ := h
  exact ⟨t, fun f hf x => ht (⟨f,hf⟩,x)⟩

omit [DecidableEq ι] in
lemma stable_assemble {W : Submodule K (Blocks d K → K)} {t : Finset ι}
    {Q : MvPolynomial (Blocks d K) K} (hQ : Stable W t Q) (v : I → Blocks d K)
    (P : MvPolynomial I K) : Stable W t (assemble Q v P) := by
  intro f hf x y hxy
  rw [orbit_assemble, orbit_assemble]
  have e (i : I) := hQ f hf _ _ (hxy.left (v i))
  rw [funext e]

lemma average_insert (s : Finset (MvPolynomial (BSlot d) K)) (i : ι)
    (S : Subgroup (MatG (d i) K)) (hS : ∀ u : MatG (d i) K, u ∈ S ↔ u.val.det = 1)
    (hav : PLift (fun u : S => coord u.val)) {t : Finset ι} {D : Blocks d K → K}
    {R : MvPolynomial (Blocks d K) K}
    (hR : Stable (space s) t R) (h0 : eval 0 R = 0)
    (h1 : ∀ u : S, orbit R D (ins i u.val) = 1) :
    ∃ P : MvPolynomial (Blocks d K) K, eval 0 P = 0 ∧ eval D P ≠ 0 ∧
      Stable (space s) (insert i t) P := by
  obtain ⟨a,ha⟩ := bounded_orbit s i S R
  obtain ⟨U,hU0,hU1,hU⟩ := hav a
  let v (u : S) : Blocks d K := ins i u.val
  refine ⟨assemble R v U, assemble_zero h0 v hU0, ?_, ?_⟩
  · rw [← orbit_one, orbit_assemble]
    simp only [mul_one,v,h1,hU1,ne_eq,one_ne_zero,not_false_eq_true]
  intro f hf x y hxy
  obtain ⟨u,hu⟩ := same_insert hxy S hS
  rw [orbit_assemble, orbit_assemble]
  let F (g : S) := orbit R f (v g * y)
  have e : (fun g : S => orbit R f (v g * x)) = (fun g => F (g*u)) := by
    funext g
    rw [hR _ hf _ _ (hu.left (v g))]
    simp only [F,v,Subgroup.coe_mul,ins_mul,mul_assoc]
  rw [e]
  exact hU F (ha f hf y) u

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {G : Type} [Group G]

include p in
theorem stable_all (ρ : G →* Blocks d K)
    (hir : ∀ i, Irred ((Pi.evalMonoidHom (fun j => MatG (d j) K) i).comp ρ))
    (χ : G → K) (D : Blocks d K → K) (hreg : RegOn bcoord D) (hne : D 1 ≠ 0)
    (hχ : ∀ g x, D (x * ρ g) = χ g * D x)
    (s : Finset (MvPolynomial (BSlot d) K)) (t : Finset ι) :
    ∃ (Q : MvPolynomial (Blocks d K) K) (k : ℕ),
      eval 0 Q = 0 ∧ eval D Q ≠ 0 ∧ Q.IsHomogeneous k ∧ Stable (space s) t Q := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨X 1,1,eval_X 1,?_,isHomogeneous_X K _,?_⟩
    · rwa [eval_X]
    intro f _ x y h
    rw [show x = y from funext fun j => h.2 j (Finset.notMem_empty _)]
  | @insert i t _ ih =>
    obtain ⟨Q,k,h0,h1,hh,hs⟩ := ih
    let S : Subgroup (MatG (d i) K) := Matrix.GeneralLinearGroup.det.ker
    have hS (u : MatG (d i) K) : u ∈ S ↔ u.val.det = 1 := by
      change Matrix.GeneralLinearGroup.det u = 1 ↔ _
      exact ⟨fun e => congrArg Units.val e, fun e => Units.ext e⟩
    have hd : ∃ x, orbit Q D x ≠ 0 := ⟨1, by rwa [orbit_one]⟩
    have he (g : G) (x : Blocks d K) :
        orbit Q D (x * ρ g) = χ g ^ k * orbit Q D x := by
      unfold orbit
      simp only [← mul_assoc,hχ]
      exact hh.eval_smul (χ g) _
    obtain ⟨A,hA0,hA1⟩ := HK.separate_block ρ i (hir i) S hS (orbit Q D) (reg_orbit Q hreg)
      hd (fun g => χ g ^ k) he
    have hA (u : S) : orbit (assemble Q id A) D (ins i u.val) = 1 := by
      rw [orbit_assemble]
      exact hA1 u
    obtain ⟨P,hP0,hP1,hP⟩ := average_insert s i S hS (SA.plift (p := p) _ S hS)
      (stable_assemble hs id A) (assemble_zero h0 id hA0) hA
    exact stable_piece hP0 hP1 hP

end PIIntegral100.BK
end

end BKStepCore

section BKStep

/-! After special-linear averaging, the orbit depends only on determinants.
Along the twisted action of the original group this gives a finite span of
characters. Eliminate each nontrivial character by a difference of translates. -/

noncomputable section
namespace PIIntegral100.BK
open MvPolynomial
open scoped Classical
variable {K : Type} [Field K] {G M : Type} [Group G] [Group M]

def characters (G K : Type) [Group G] [Field K] : (G →* K) →* (G → K) where
  toFun j := j
  map_one' := rfl
  map_mul' _ _ := rfl

def twist (ρ : G →* M) (τ : G →* K) (f : M → K) (g : G) : M → K :=
  fun x => f (x * ρ g) * τ g

lemma twist_one (ρ : G →* M) (τ : G →* K) (f : M → K) : twist ρ τ f 1 = f := by
  funext x
  simp [twist]

lemma twist_mul (ρ : G →* M) (τ : G →* K) (f : M → K) (g h : G) :
    twist ρ τ (twist ρ τ f h) g = twist ρ τ f (g*h) := by
  funext x
  simp only [twist,map_mul,mul_assoc]
  rw [mul_comm (τ h)]

def translate (ρ : G →* M) (τ : G →* K) (g : G) (Q : MvPolynomial M K) :
    MvPolynomial M K :=
  bind₁ (fun x => X (x * ρ g) * C (τ g)) Q

lemma eval_translate (ρ : G →* M) (τ : G →* K) (g : G) (Q : MvPolynomial M K) (f : M → K) :
    eval f (translate ρ τ g Q) = eval (twist ρ τ f g) Q := by
  unfold twist
  simp only [translate, HK.Flag.eval_bind, map_mul, eval_X, eval_C]

private lemma drop_char {s : Finset (G →* K)} {j : G →* K} {F : G → K}
    (h : F ∈ packet (characters G K) (insert j s)) (u : G) :
    (fun g => F (u*g) - j u * F g) ∈ packet (characters G K) s := by
  let V := packet (characters G K) s
  unfold packet at h
  induction h using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨k,hk,rfl⟩ := hF
    have e : (fun g => k (u*g) - j u * k g) = (k u - j u) • characters G K k := by
      funext g
      change k (u*g) - j u * k g = (k u - j u) * k g
      rw [map_mul,sub_mul]
    change (fun g => k (u*g) - j u * k g) ∈ V
    rw [e]
    rcases Finset.mem_insert.mp hk with hj|hs
    · subst k; rw [sub_self,zero_smul]; exact V.zero_mem
    exact V.smul_mem _ (packet_mem _ hs)
  | zero => simp; exact V.zero_mem
  | add F H _ _ ih jh =>
    have e : (fun g => (F+H) (u*g) - j u * (F+H) g) =
        (fun g => F (u*g) - j u * F g) + (fun g => H (u*g) - j u * H g) := by
      funext g
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact V.add_mem ih jh
  | smul r F _ ih =>
    have e : (fun g => (r • F) (u*g) - j u * (r • F) g) =
        r • (fun g => F (u*g) - j u * F g) := by
      funext g
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [e]
    exact V.smul_mem r ih

private lemma proj_char (ρ : G →* M) (τ : G →* K) (W : Submodule K (M → K))
    (D : M → K) (hD : ∀ u, twist ρ τ D u = D)
    (s : Finset (G →* K)) (Q : MvPolynomial M K)
    (h0 : eval 0 Q = 0) (h1 : eval D Q ≠ 0)
    (hs : ∀ f ∈ W, (fun g => eval (twist ρ τ f g) Q) ∈ packet (characters G K) (insert 1 s)) :
    ∃ P : MvPolynomial M K, eval 0 P = 0 ∧ eval D P = 1 ∧
      ∀ f ∈ W, ∀ g, eval (twist ρ τ f g) P = eval f P := by
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    refine ⟨C (eval D Q)⁻¹ * Q,by rw [map_mul,h0,mul_zero],?_,?_⟩
    · rw [map_mul, eval_C, inv_mul_cancel₀ h1]
    intro f hf g
    have ht (F : G → K) (hF : F ∈ packet (characters G K) (insert 1 ∅)) : F g = F 1 := by
      unfold packet at hF
      induction hF using Submodule.span_induction with
      | mem F h =>
        obtain ⟨k,hk,rfl⟩ := h
        have hk' : k = 1 := by simpa using hk
        subst k
        rfl
      | zero => rfl
      | add _ _ _ _ h₁ h₂ => rw [Pi.add_apply,Pi.add_apply,h₁,h₂]
      | smul _ _ _ h => rw [Pi.smul_apply,Pi.smul_apply,h]
    have e := ht _ (hs f hf)
    rw [twist_one] at e
    rw [map_mul,map_mul,eval_C,eval_C,e]
  | @insert j s _ ih =>
    by_cases hj : j = 1
    · subst j
      simp only [Finset.insert_idem] at hs
      exact ih Q h0 h1 hs
    obtain ⟨u,hu⟩ : ∃ u, j u ≠ 1 := by
      by_contra! h
      exact hj (MonoidHom.ext h)
    let R := translate ρ τ u Q - C (j u) * Q
    apply ih R
    · have hz : twist ρ τ (0 : M → K) u = 0 := by funext x; simp [twist]
      rw [show R = _ from rfl,map_sub,eval_translate,hz,map_mul,h0,mul_zero,sub_zero]
    · change eval D (translate ρ τ u Q - C (j u) * Q) ≠ 0
      rw [map_sub,eval_translate,hD,map_mul,eval_C,← one_sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) h1
    intro f hf
    have h := hs f hf
    rw [Finset.insert_comm] at h
    simp only [R,map_sub, eval_translate, twist_mul, map_mul, eval_C]
    exact drop_char h u

private lemma inv_character (ρ : G →* M) (χ : G → K) (D : M → K) (hne : D 1 ≠ 0)
    (hχ : ∀ g x, D (x * ρ g) = χ g * D x) :
    ∃ τ : G →* K, (∀ g, τ g = (χ g)⁻¹) ∧ ∀ g, twist ρ τ D g = D := by
  have h (g : G) : D (ρ g) = χ g * D 1 := by simpa using hχ g 1
  have h1 : χ 1 = 1 := by
    apply mul_right_cancel₀ hne
    rw [← h, map_one, one_mul]
  have hm (g u : G) : χ (g*u) = χ g * χ u := by
    apply mul_right_cancel₀ hne
    rw [← h, map_mul, hχ, h]
    ring
  let τ : G →* K :=
    { toFun := fun g => (χ g)⁻¹
      map_one' := by rw [h1,inv_one]
      map_mul' := fun g u => by rw [hm,mul_inv] }
  refine ⟨τ,fun _ => rfl,fun g => ?_⟩
  have hn : χ g ≠ 0 := by
    intro he
    have e := hm g g⁻¹
    rw [mul_inv_cancel,h1,he,zero_mul] at e
    exact one_ne_zero e
  funext x
  change D (x * ρ g) * (χ g)⁻¹ = D x
  rw [hχ,mul_comm (χ g),mul_assoc,mul_inv_cancel₀ hn,mul_one]

variable {ι : Type} {d : ι → ℕ} {n : ℕ}

/-- At dimension zero the unique determinant equals one, so no distinguished
coordinate is needed there. -/
private def representative (x : MatG n K) : MatG n K where
  val := Matrix.diagonal (fun i : Fin n => if i.val = 0 then
    (Matrix.GeneralLinearGroup.det x).val else 1)
  inv := Matrix.diagonal (fun i : Fin n => if i.val = 0 then
    ((Matrix.GeneralLinearGroup.det x)⁻¹).val else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext i
    split_ifs
    · exact Units.mul_inv (Matrix.GeneralLinearGroup.det x)
    exact one_mul _
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext i
    split_ifs
    · exact Units.inv_mul (Matrix.GeneralLinearGroup.det x)
    exact one_mul _

private lemma representative_det (x : MatG n K) : (representative x).val.det = x.val.det := by
  cases n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n =>
    change (Matrix.diagonal (fun i : Fin (n+1) =>
        if i.val = 0 then (Matrix.GeneralLinearGroup.det x).val else 1)).det = _
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp

private lemma rep_bound {A : Type} (ρ : G →* Blocks d K) :
    BMat (characters G K) (fun (_ : A) g i => representative (ρ g i)) := by
  rintro ⟨i,u,j,k⟩
  let δ := Matrix.GeneralLinearGroup.det.comp
    ((Pi.evalMonoidHom (fun l => MatG (d l) K) i).comp ρ)
  cases u
  · change Bdd (characters G K) (fun (_ : A) g =>
      Matrix.diagonal (fun a : Fin (d i) => if a.val = 0 then ((δ g)⁻¹).val else 1) j k)
    by_cases he : j = k
    · subst k
      simp only [Matrix.diagonal_apply_eq]
      by_cases hj : j.val = 0
      · simp only [ite_eq_left hj]
        exact Bdd.basic _ ((Units.coeHom K).comp δ⁻¹)
      simp only [ite_eq_right hj]
      exact Bdd.const _ _
    simp only [Matrix.diagonal_apply_ne _ he]
    exact Bdd.const _ _
  · change Bdd (characters G K) (fun (_ : A) g =>
      Matrix.diagonal (fun a : Fin (d i) => if a.val = 0 then (δ g).val else 1) j k)
    by_cases he : j = k
    · subst k
      simp only [Matrix.diagonal_apply_eq]
      by_cases hj : j.val = 0
      · simp only [ite_eq_left hj]
        exact Bdd.basic _ ((Units.coeHom K).comp δ)
      simp only [ite_eq_right hj]
      exact Bdd.const _ _
    simp only [Matrix.diagonal_apply_ne _ he]
    exact Bdd.const _ _

private lemma bounded_twist [Fintype ι] (ρ : G →* Blocks d K) (τ : G →* K)
    (s : Finset (MvPolynomial (BSlot d) K)) (Q : MvPolynomial (Blocks d K) K)
    (hs : Stable (space s) Finset.univ Q) :
    Bdd (characters G K) (fun (f : space s) g => eval (twist ρ τ f.val g) Q) := by
  let r (g : G) : Blocks d K := fun i => representative (ρ g i)
  have he (f : space s) (g : G) :
      eval (twist ρ τ f.val g) Q = eval (fun x => f.val (x * r g) * τ g) Q := by
    have h : SameDet Finset.univ (ρ g) (r g) :=
      ⟨fun i => (representative_det _).symm, by simp⟩
    have h' := hs (τ g • f.val) ((space s).smul_mem _ f.property) (ρ g) (r g) h
    unfold twist
    simpa only [orbit,Pi.smul_apply,smul_eq_mul,mul_comm (τ g)] using h'
  simp only [he]
  apply Bdd.poly (fun (f : space s) g x => f.val (x * r g) * τ g) _ Q
  intro x
  have hb := Bdd.family bcoord s (fun f : space s => f.val) (fun f => f.property)
    (fun _ g => x * r g)
    ((BMat.const (characters G K) (fun _ : space s => x)).mul (rep_bound ρ))
  exact hb.mul (Bdd.basic _ τ)

variable [Fintype ι] [DecidableEq ι] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

include p in
/-- Geometric reductivity on a family of functions in irreducible block
coordinates, twisted by an arbitrary character fixing the distinguished input. -/
theorem invariant (ρ : G →* Blocks d K)
    (hir : ∀ i, Irred ((Pi.evalMonoidHom (fun j => MatG (d j) K) i).comp ρ)) :
    HasInvariant ρ := by
  intro χ D hreg hne hχ s
  obtain ⟨Q,_,h0,h1,_,hs⟩ := stable_all (p := p) ρ hir χ D hreg hne hχ s Finset.univ
  obtain ⟨τ,he,hτ⟩ := inv_character ρ χ D hne hχ
  obtain ⟨t,ht⟩ := bounded_twist ρ τ s Q hs
  obtain ⟨P,hP0,hP1,hP⟩ := proj_char ρ τ (space s) D hτ t Q h0 h1
    (fun f hf => packet_mono (Finset.subset_insert _ _) (ht ⟨f,hf⟩))
  refine ⟨P,hP0,hP1,fun f hf g => ?_⟩
  have ht' := hP f hf g
  unfold twist at ht'
  simpa only [he,div_eq_mul_inv] using ht'

end PIIntegral100.BK
end

end BKStep
