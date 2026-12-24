import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.CutInvariance
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.OrderedJoinComplex

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### OrderedCup -/
section PortOrderedCup
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The consecutive face from vertex s through vertex s+r, with inherited
position ordering. Adjacent cup-product factors share their endpoint. -/
def OrderedJoinFace.segment {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) (s r : ℕ) (h : s+r ≤ q) : OrderedJoinFace N r H where
  positions := (OrderEmbedding.ofStrictMono
    (fun i : Fin (r+1) => (⟨s+i.val, by omega⟩ : Fin (q+1)))
    (by intro i j hij; exact Nat.add_lt_add_left hij s)).trans σ.positions
  colors := fun i => σ.colors ⟨s+i.val, by omega⟩

@[simp]
theorem OrderedJoinFace.segment_translate {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (t : H) (s r : ℕ) (h : s+r≤q) :
    (σ.translate t).segment s r h = (σ.segment s r h).translate t := rfl

/-- The Alexander--Whitney ordered cup formula. -/
def orderedCupRaw {F H : Type*} [Field F] {N r s : ℕ}
    (u : OrderedJoinFace N r H → F) (v : OrderedJoinFace N s H → F)
    (σ : OrderedJoinFace N (r+s) H) : F :=
  u (σ.segment 0 r (by omega)) * v (σ.segment r s le_rfl)

/-- The ordered cup product of invariant quotient cochains. -/
def orderedCup (F H : Type*) [Field F] [AddCommGroup H] {N r s : ℕ}
    (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s) :
    OrderedJoinCochain F H N (r+s) :=
  ⟨orderedCupRaw u v, by
    intro σ t
    simp only [orderedCupRaw, OrderedJoinFace.segment_translate]
    rw [u.property, v.property]⟩

@[simp]
theorem orderedCup_apply (F H : Type*) [Field F] [AddCommGroup H] {N r s : ℕ}
    (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s)
    (σ : OrderedJoinFace N (r+s) H) :
    orderedCup F H u v σ = u (σ.segment 0 r (by omega))* v (σ.segment r s le_rfl) := rfl

/-- Splitting a finite sum at the chosen cup-product endpoint. -/
theorem sum_fin_split_at {M : Type*} [AddCommMonoid M] (r s : ℕ)
    (f : Fin (r+s+2) → M) :
    (∑ i, f i) =
      (∑ i : Fin (r+1), f ⟨i.val, by omega⟩) +
        ∑ j : Fin (s+1), f ⟨r+1+j.val, by omega⟩ := by
  have h : r+s+2=(r+1)+(s+1) := by omega
  rw [← Equiv.sum_comp (finCongr h.symm) f, Fin.sum_univ_add]
  rfl

lemma segment_delete_left {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) (i : Fin (r+1)) :
    (σ.delete ⟨i.val, by omega⟩).segment 0 r (by omega) =
      (σ.segment 0 (r+1) (by omega)).delete i.castSucc := by
  have hi (j : Fin (r+1)) :
      (⟨i.val, by omega⟩ : Fin (r+s+2)).succAbove (⟨j.val, by omega⟩ : Fin (r+s+1)) =
        (⟨(i.castSucc.succAbove j).val, by omega⟩ : Fin (r+s+2)) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def, not_true_eq_false]
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete,
      RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.coe_succAboveOrderEmb,
      Nat.zero_add] using congrArg σ.positions (hi j)
  · funext j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.zero_add] using congrArg σ.colors (hi j)

lemma segment_delete_left_back {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) (i : Fin (r+1)) :
    (σ.delete ⟨i.val, by omega⟩).segment r s le_rfl =
      σ.segment (r+1) s (by omega) := by
  have hi (j : Fin (s+1)) :
      (⟨i.val, by omega⟩ : Fin (r+s+2)).succAbove ⟨r+j.val, Nat.add_lt_add_left j.isLt r⟩ =
        (⟨r+1+j.val, by omega⟩ : Fin (r+s+2)) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def]
      <;> omega
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    exact congrArg σ.positions (hi j)
  · funext j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.zero_add] using congrArg σ.colors (hi j)

lemma segment_delete_right_front {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) (i : Fin (s+1)) :
    (σ.delete ⟨r+1+i.val, by omega⟩).segment 0 r (by omega) =
      σ.segment 0 r (by omega) := by
  have hi (j : Fin (r+1)) :
      (⟨r+1+i.val, by omega⟩ : Fin (r+s+2)).succAbove (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.le_add_right r s) 1)⟩ : Fin (r+s+1)) =
        (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right r s) 1) (Nat.le_succ _))⟩ : Fin (r+s+2)) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def]
      <;> omega
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete,
      RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.coe_succAboveOrderEmb,
      Nat.zero_add] using congrArg σ.positions (hi j)
  · funext j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.zero_add] using congrArg σ.colors (hi j)

lemma segment_delete_right {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) (i : Fin (s+1)) :
    (σ.delete ⟨r+1+i.val, by omega⟩).segment r s le_rfl =
      (σ.segment r (s+1) (by omega)).delete i.succ := by
  have hi (j : Fin (s+1)) :
      (⟨r+1+i.val, by omega⟩ : Fin (r+s+2)).succAbove ⟨r+j.val, Nat.add_lt_add_left j.isLt r⟩ =
        (⟨r+(i.succ.succAbove j).val, by omega⟩ : Fin (r+s+2)) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def]
      <;> omega
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    exact congrArg σ.positions (hi j)
  · funext j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.zero_add] using congrArg σ.colors (hi j)

lemma segment_front_delete_last {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) :
    (σ.segment 0 (r+1) (by omega)).delete (Fin.last (r+1)) =
      σ.segment 0 r (by omega) := by
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simp [OrderedJoinFace.segment, OrderedJoinFace.delete, RelEmbedding.trans_apply,
      OrderEmbedding.coe_ofStrictMono]
  · funext j
    simp [OrderedJoinFace.segment, OrderedJoinFace.delete]

lemma segment_back_delete_zero {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) :
    (σ.segment r (s+1) (by omega)).delete 0 =
      σ.segment (r+1) s (by omega) := by
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simp [OrderedJoinFace.segment, OrderedJoinFace.delete, RelEmbedding.trans_apply,
      OrderEmbedding.coe_ofStrictMono, Nat.add_comm, Nat.add_left_comm]
    apply Fin.ext
    exact Nat.add_assoc _ _ _ |>.symm
  · funext j
    simp [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.add_comm, Nat.add_left_comm]

/-- The full Leibniz rule, with its actual degree sign, for the ordered
Alexander--Whitney cup formula and alternating deletion differential. -/
theorem orderedCupRaw_leibniz {F H : Type*} [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinFace N r H → F) (v : OrderedJoinFace N s H → F)
    (σ : OrderedJoinFace N (r+s+1) H) :
    joinCoboundaryRaw F H (orderedCupRaw u v) σ =
      joinCoboundaryRaw F H u (σ.segment 0 (r+1) (by omega)) *
        v (σ.segment (r+1) s (by omega)) +
      (-1 : F)^r * u (σ.segment 0 r (by omega)) *
        joinCoboundaryRaw F H v (σ.segment r (s+1) (by omega)) := by
  rw [joinCoboundaryRaw, sum_fin_split_at r s]
  simp only [orderedCupRaw, segment_delete_left, segment_delete_left_back,
    segment_delete_right_front, segment_delete_right]
  conv_rhs =>
    arg 1; arg 1
    rw [joinCoboundaryRaw, Fin.sum_univ_castSucc]
  conv_rhs =>
    arg 2; arg 2
    rw [joinCoboundaryRaw, Fin.sum_univ_succ]
  simp only [Fin.val_last, Fin.val_zero, pow_zero, one_mul,
    segment_front_delete_last, segment_back_delete_zero, Fin.val_castSucc]
  have hs : (∑ j : Fin (s+1), (-1 : F)^(r+1+j.val) *
        (u (σ.segment 0 r (by omega)) *
          v ((σ.segment r (s+1) (by omega)).delete j.succ))) =
      (-1 : F)^r * u (σ.segment 0 r (by omega)) *
        ∑ j : Fin (s+1), (-1 : F)^j.succ.val *
          v ((σ.segment r (s+1) (by omega)).delete j.succ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show r+1+j.val=r+j.succ.val by simp only [Fin.val_succ]; omega, pow_add]
    ring
  rw [hs]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, pow_succ]
  ring

/-- The Leibniz identity for invariant orbit-cell cochains, evaluated on an
actual ordered face. -/
theorem orderedCup_leibniz_apply (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s)
    (σ : OrderedJoinFace N (r+s+1) H) :
    joinCoboundary F H N (r+s) (orderedCup F H u v) σ =
      joinCoboundary F H N r u (σ.segment 0 (r+1) (by omega)) *
        v (σ.segment (r+1) s (by omega)) +
      (-1 : F)^r * u (σ.segment 0 r (by omega)) *
        joinCoboundary F H N s v (σ.segment r (s+1) (by omega)) :=
  orderedCupRaw_leibniz u v σ

/-- The cup product of genuine quotient cocycles is a cocycle. -/
theorem orderedCup_cocycle (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s)
    (hu : joinCoboundary F H N r u = 0) (hv : joinCoboundary F H N s v = 0) :
    joinCoboundary F H N (r+s) (orderedCup F H u v) = 0 := by
  apply Subtype.ext
  funext σ
  change joinCoboundary F H N (r+s) (orderedCup F H u v) σ = 0
  rw [orderedCup_leibniz_apply, hu, hv]
  simp

@[simp]
theorem orderedCup_add_left (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u₁ u₂ : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s) :
    orderedCup F H (u₁+u₂) v = orderedCup F H u₁ v + orderedCup F H u₂ v := by
  apply Subtype.ext
  funext σ
  exact add_mul _ _ _

@[simp]
theorem orderedCup_add_right (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinCochain F H N r) (v₁ v₂ : OrderedJoinCochain F H N s) :
    orderedCup F H u (v₁+v₂) = orderedCup F H u v₁ + orderedCup F H u v₂ := by
  apply Subtype.ext
  funext σ
  exact mul_add _ _ _

end AsymptoticSierksma
end
end PortOrderedCup

/-! ### RootedCochains -/
section PortRootedCochains
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

section TensorSums
variable (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
  [Fintype I] [DecidableEq I]

/-- A coefficient independent of one color has zero tensor sum, by the
actual sum-of-colors relation in that tensor factor. -/
theorem independent_color_tensor_sum_eq_zero (i : I) (f : (I → H) → F)
    (hf : ∀ w x, f (Function.update w i x) = f w) :
    (∑ w : I → H, f w • wordTensor F I H w) = 0 := by
  classical
  let e := Equiv.funSplitAt i H
  rw [← Equiv.sum_comp e.symm (fun w => f w • wordTensor F I H w)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r hr
  let w := e.symm (0,r)
  have he (x : H) : e.symm (x,r) = Function.update w i x := by
    funext j
    by_cases hj : j = i
    · subst j; simp [w,e,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [w,e,Equiv.funSplitAt,Equiv.piSplitAt,hj]
  simp_rw [he, hf]
  rw [← Finset.smul_sum, wordTensor_sum_update, smul_zero]

end TensorSums

section Roots
variable (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]

/-- Rooting fixes the actual first position to color zero and sums the
remaining color words in the literal tensor power. -/
def rootedTensor (b : ℕ) : OrderedJoinCochain F H b b →ₗ[F] ColorTensor F (Fin b) H where
  toFun u := ∑ w : Fin b → H, u (OrderedJoinFace.top (Fin.cons (0 : H) w)) • wordTensor F (Fin b) H w
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

@[simp]
theorem rootedTensor_apply (b : ℕ) (u : OrderedJoinCochain F H b b) :
    rootedTensor F H b u =
      ∑ w : Fin b → H, u (OrderedJoinFace.top (Fin.cons (0 : H) w)) • wordTensor F (Fin b) H w := rfl

omit [Fintype H] in
/-- Changing the color of a deleted nonroot vertex cannot change that face. -/
theorem delete_nonroot_update (b : ℕ) (w : Fin (b+1) → H) (i : Fin (b+1)) (x : H) :
    (OrderedJoinFace.top (Fin.cons (0 : H) (Function.update w i x))).delete i.succ =
      (OrderedJoinFace.top (Fin.cons (0 : H) w)).delete i.succ := by
  apply OrderedJoinFace.ext
  · rfl
  · funext j
    change Fin.cons (α := fun _ : Fin (b+2) => H) 0 (Function.update w i x) (i.succ.succAbove j) =
      Fin.cons (α := fun _ : Fin (b+2) => H) 0 w (i.succ.succAbove j)
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.succ_succAbove_succ, Fin.cons_succ]
      exact Function.update_of_ne (Fin.succAbove_ne i j) x w

/-- Every nonroot summand of the rooted coboundary vanishes, with its
actual alternating sign left in place. -/
theorem rooted_nonroot_deletion_eq_zero (b : ℕ)
    (v : OrderedJoinCochain F H (b+1) b) (i : Fin (b+1)) :
    (∑ w : Fin (b+1) → H,
      ((-1 : F)^i.succ.val * v ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete i.succ)) •
        wordTensor F (Fin (b+1)) H w) = 0 := by
  apply independent_color_tensor_sum_eq_zero F H (Fin (b+1)) i
  intro w x
  rw [delete_nonroot_update]

/-- Free simultaneous-translation orbits of nonempty words are parameterized
by the first color and the remaining differences from it. -/
def rootedOrbitEquiv (b : ℕ) : H × (Fin b → H) ≃ (Fin (b+1) → H) where
  toFun tr := Fin.cons tr.1 (fun i => tr.2 i+tr.1)
  invFun w := (w 0, fun i => w i.succ-w 0)
  left_inv := by intro tr; cases tr; simp
  right_inv := by intro w; funext i; cases i using Fin.cases <;> simp

omit [Fintype H] in
@[simp]
theorem rootedOrbitEquiv_apply (b : ℕ) (t : H) (r : Fin b → H) :
    rootedOrbitEquiv H b (t,r) = fun i => Fin.cons (α := fun _ : Fin (b+1) => H) 0 r i+t := by
  funext i
  cases i using Fin.cases <;> simp [rootedOrbitEquiv]

/-- An invariant weighted sum over nonempty color words is a genuine cyclic
norm, with the orbit representatives rooted in their first tensor factor. -/
theorem invariant_tensor_sum_eq_norm (b : ℕ) (f : (Fin (b+1) → H) → F)
    (hf : ∀ w t, f (fun i => w i+t) = f w) :
    (∑ w, f w • wordTensor F (Fin (b+1)) H w) =
      ∑ t : H, colorTensorTranslation F H (Fin (b+1)) t
        (∑ r : Fin b → H, f (Fin.cons (0 : H) r) •
          wordTensor F (Fin (b+1)) H (Fin.cons (0 : H) r)) := by
  rw [← Equiv.sum_comp (rootedOrbitEquiv H b)
    (fun w => f w • wordTensor F (Fin (b+1)) H w)]
  simp only [Fintype.sum_prod_type, rootedOrbitEquiv_apply, hf,
    map_sum, map_smul, colorTensorTranslation_wordTensor]

omit [Fintype H] in
/-- Deletion of the rooted vertex leaves precisely the unrooted color word;
translation of that word is translation of this actual codimension-one face. -/
theorem root_deleted_translate (b : ℕ) (w : Fin (b+1) → H) (t : H) :
    (OrderedJoinFace.top (Fin.cons (0 : H) (fun i => w i+t))).delete 0 =
      ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete 0).translate t := by
  apply OrderedJoinFace.ext
  · rfl
  · funext i
    simp [OrderedJoinFace.delete, OrderedJoinFace.top, OrderedJoinFace.translate]

omit [Fintype H] in
/-- The invariant quotient cochain supplies exactly the invariant
coefficient required in the orbit decomposition. -/
theorem root_deleted_coefficient_invariant (b : ℕ)
    (v : OrderedJoinCochain F H (b+1) b) (w : Fin (b+1) → H) (t : H) :
    v ((OrderedJoinFace.top (Fin.cons (0 : H) (fun i => w i+t))).delete 0) =
      v ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete 0) := by
  rw [root_deleted_translate]
  exact v.property _ t

/-- Expanding the actual differential leaves only the positive-sign root
face; every other deletion vanishes by the color relation. -/
theorem rooted_coboundary_eq_root_deletion (b : ℕ)
    (v : OrderedJoinCochain F H (b+1) b) :
    rootedTensor F H (b+1) (joinCoboundary F H (b+1) b v) =
      ∑ w : Fin (b+1) → H,
        v ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete 0) •
          wordTensor F (Fin (b+1)) H w := by
  rw [rootedTensor_apply]
  simp only [joinCoboundary_apply, Finset.sum_smul]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul]
  have hz : (∑ i : Fin (b+1), ∑ w : Fin (b+1) → H,
      ((-1 : F)^i.succ.val * v ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete i.succ)) •
        wordTensor F (Fin (b+1)) H w) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact rooted_nonroot_deletion_eq_zero F H b v i
  rw [hz, add_zero]

/-- The root of every actual quotient coboundary is a norm. This is uniform
in the field and finite color group, and includes all positive dimensions. -/
theorem rooted_coboundary_is_norm (b : ℕ)
    (v : OrderedJoinCochain F H (b+1) b) :
    ∃ z : ColorTensor F (Fin (b+1)) H,
      rootedTensor F H (b+1) (joinCoboundary F H (b+1) b v) =
        ∑ t : H, colorTensorTranslation F H (Fin (b+1)) t z := by
  rw [rooted_coboundary_eq_root_deletion]
  exact ⟨_, invariant_tensor_sum_eq_norm F H b _ (root_deleted_coefficient_invariant F H b v)⟩

end Roots
end AsymptoticSierksma
end
end PortRootedCochains

/-! ### TopCoboundary -/
section PortTopCoboundary
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Transport only the displayed degree of a quotient cochain. -/
def cochainDegreeEquiv (F H : Type*) [Field F] [AddCommGroup H] (N : ℕ)
    {q r : ℕ} (h : q=r) : OrderedJoinCochain F H N q ≃ₗ[F] OrderedJoinCochain F H N r :=
  h ▸ LinearEquiv.refl F (OrderedJoinCochain F H N q)

/-- The genuine top coboundary in a positive-dimensional ordered join. -/
def topCoboundary (F H : Type*) [Field F] [AddCommGroup H] (b : ℕ) (hb : 0<b) :
    OrderedJoinCochain F H b (b-1) →ₗ[F] OrderedJoinCochain F H b b :=
  (cochainDegreeEquiv F H b (Nat.sub_add_cancel (by omega : 1≤b))).toLinearMap.comp
    (joinCoboundary F H b (b-1))

/-- Rooting an actual top coboundary gives a norm for every positive degree. -/
theorem rooted_topCoboundary_is_norm (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (b : ℕ) (hb : 0<b) (v : OrderedJoinCochain F H b (b-1)) :
    ∃ z : ColorTensor F (Fin b) H,
      rootedTensor F H b (topCoboundary F H b hb v) =
        ∑ t : H, colorTensorTranslation F H (Fin b) t z := by
  cases b with
  | zero => omega
  | succ b =>
    simpa only [topCoboundary, Nat.succ_sub_one, cochainDegreeEquiv,
      LinearEquiv.refl_toLinearMap, LinearMap.id_comp] using
      rooted_coboundary_is_norm F H b v

end AsymptoticSierksma
end
end PortTopCoboundary

/-! ### GradedCochains -/
section PortGradedCochains
noncomputable section
namespace AsymptoticSierksma

/-- Changing only the displayed dimension of an ordered face. -/
def OrderedJoinFace.castDegree {N q r : ℕ} {H : Type*} (h : q=r)
    (σ : OrderedJoinFace N q H) : OrderedJoinFace N r H := h ▸ σ

@[simp]
theorem OrderedJoinFace.segment_castDegree {N q r : ℕ} {H : Type*} (h : q=r)
    (σ : OrderedJoinFace N q H) (a b : ℕ) (hab : a+b≤r) :
    (σ.castDegree h).segment a b hab = σ.segment a b (by omega) := by
  subst r
  rfl

@[simp]
theorem cochainDegreeEquiv_apply (F H : Type*) [Field F] [AddCommGroup H] (N : ℕ)
    {q r : ℕ} (h : q=r) (u : OrderedJoinCochain F H N q) (σ : OrderedJoinFace N r H) :
    cochainDegreeEquiv F H N h u σ = u (σ.castDegree h.symm) := by
  subst r
  rfl

@[simp]
theorem cochainDegreeEquiv_refl (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ)
    (h : q=q) : cochainDegreeEquiv F H N h = LinearEquiv.refl F (OrderedJoinCochain F H N q) := rfl

/-- The graded Leibniz equality, with only the necessary natural-number
parenthesization transport displayed explicitly. -/
theorem orderedCup_leibniz (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s) :
    joinCoboundary F H N (r+s) (orderedCup F H u v) =
      cochainDegreeEquiv F H N (by omega : (r+1)+s=r+s+1)
        (orderedCup F H (joinCoboundary F H N r u) v) +
      (-1 : F)^r • orderedCup F H u (joinCoboundary F H N s v) := by
  apply Subtype.ext
  funext σ
  rw [orderedCup_leibniz_apply]
  change _ = cochainDegreeEquiv F H N (by omega : (r+1)+s=r+s+1)
    (orderedCup F H (joinCoboundary F H N r u) v) σ +
    (-1 : F)^r * orderedCup F H u (joinCoboundary F H N s v) σ
  simp only [cochainDegreeEquiv_apply, orderedCup_apply, OrderedJoinFace.segment_castDegree]
  ring

/-- Grading transport commutes with the genuine cochain differential. -/
theorem joinCoboundary_degreeEquiv (F H : Type*) [Field F] [AddCommGroup H]
    {N q r : ℕ} (h : q=r) (u : OrderedJoinCochain F H N q) :
    joinCoboundary F H N r (cochainDegreeEquiv F H N h u) =
      cochainDegreeEquiv F H N (congrArg (fun n=>n+1) h) (joinCoboundary F H N q u) := by
  subst r
  rfl

/-- A coboundary times a cocycle is the coboundary of the actual cup product. -/
theorem orderedCup_coboundary_left (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (a : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s)
    (hv : joinCoboundary F H N s v = 0) :
    cochainDegreeEquiv F H N (by omega : r+s+1=(r+1)+s)
      (joinCoboundary F H N (r+s) (orderedCup F H a v)) =
        orderedCup F H (joinCoboundary F H N r a) v := by
  apply Subtype.ext
  funext σ
  simp only [cochainDegreeEquiv_apply]
  rw [joinCoboundary_apply]
  change joinCoboundaryRaw F H (orderedCupRaw a v) (σ.castDegree _) = _
  rw [orderedCupRaw_leibniz]
  have hv' (τ : OrderedJoinFace N (s+1) H) : joinCoboundaryRaw F H v τ = 0 :=
    congrArg (fun c : OrderedJoinCochain F H N (s+1) => c τ) hv
  rw [hv', mul_zero, add_zero]
  simp only [orderedCup_apply, OrderedJoinFace.segment_castDegree]
  rfl

/-- The explicit two-factor transgression: replace the first factor, then
the second, with the degree sign required by the Leibniz identity. -/
def orderedCupPrimitive (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (a : OrderedJoinCochain F H N r)
    (u' : OrderedJoinCochain F H N (r+1)) (b : OrderedJoinCochain F H N s)
    (v : OrderedJoinCochain F H N (s+1)) : OrderedJoinCochain F H N (r+s+1) :=
  orderedCup F H a v + (-1 : F)^(r+1) •
    cochainDegreeEquiv F H N (by omega : (r+1)+s=r+s+1) (orderedCup F H u' b)

/-- Exact cup-product transgression on every ordered face. The hypotheses
are actual cocycle and coboundary equations, and the primitive is explicit. -/
theorem orderedCupPrimitive_coboundary (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (a : OrderedJoinCochain F H N r)
    (u u' : OrderedJoinCochain F H N (r+1)) (b : OrderedJoinCochain F H N s)
    (v v' : OrderedJoinCochain F H N (s+1))
    (ha : joinCoboundary F H N r a = u-u')
    (hb : joinCoboundary F H N s b = v-v')
    (hu' : joinCoboundary F H N (r+1) u' = 0)
    (hv : joinCoboundary F H N (s+1) v = 0)
    (σ : OrderedJoinFace N (r+s+2) H) :
    joinCoboundary F H N (r+s+1) (orderedCupPrimitive F H a u' b v) σ =
      u (σ.segment 0 (r+1) (by omega))* v (σ.segment (r+1) (s+1) (by omega)) -
        u' (σ.segment 0 (r+1) (by omega))* v' (σ.segment (r+1) (s+1) (by omega)) := by
  simp only [orderedCupPrimitive, map_add, map_smul, joinCoboundary_degreeEquiv]
  change joinCoboundary F H N (r+(s+1)) (orderedCup F H a v) σ +
    (-1 : F)^(r+1) *
      (cochainDegreeEquiv F H N _
        (joinCoboundary F H N ((r+1)+s) (orderedCup F H u' b))) σ = _
  rw [orderedCup_leibniz_apply, cochainDegreeEquiv_apply, orderedCup_leibniz_apply]
  rw [ha, hb, hu', hv]
  simp only [OrderedJoinFace.segment_castDegree]
  change (u (σ.segment 0 (r+1) (by omega))-u' (σ.segment 0 (r+1) (by omega))) *
      v (σ.segment (r+1) (s+1) (by omega)) + (-1 : F)^r *
      a (σ.segment 0 r (by omega)) * 0 +
    (-1 : F)^(r+1) * (0 * b (σ.segment (r+2) s (by omega)) +
      (-1 : F)^(r+1) * u' (σ.segment 0 (r+1) (by omega)) *
        (v (σ.segment (r+1) (s+1) (by omega))-v' (σ.segment (r+1) (s+1) (by omega)))) = _
  have hsign : (-1 : F)^(r+1) * (-1 : F)^(r+1) = 1 := by
    rw [← mul_pow]; simp
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  simp_rw [← mul_assoc]
  rw [hsign]
  ring

set_option synthInstance.maxHeartbeats 130000 in
/-- Exact two-factor telescoping in the invariant quotient cochain spaces. -/
theorem orderedCupPrimitive_coboundary_eq (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (a : OrderedJoinCochain F H N r)
    (u u' : OrderedJoinCochain F H N (r+1)) (b : OrderedJoinCochain F H N s)
    (v v' : OrderedJoinCochain F H N (s+1))
    (ha : joinCoboundary F H N r a = u-u')
    (hb : joinCoboundary F H N s b = v-v')
    (hu' : joinCoboundary F H N (r+1) u' = 0)
    (hv : joinCoboundary F H N (s+1) v = 0) :
    joinCoboundary F H N (r+s+1) (orderedCupPrimitive F H a u' b v) =
      cochainDegreeEquiv F H N (by omega : (r+1)+(s+1)=r+s+2)
        (orderedCup F H u v - orderedCup F H u' v') := by
  apply Subtype.ext
  funext σ
  change joinCoboundary F H N (r+s+1) (orderedCupPrimitive F H a u' b v) σ = _
  rw [orderedCupPrimitive_coboundary F H a u u' b v v' ha hb hu' hv]
  simp only [map_sub]
  change _ = cochainDegreeEquiv F H N _ (orderedCup F H u v) σ -
    cochainDegreeEquiv F H N _ (orderedCup F H u' v') σ
  simp only [cochainDegreeEquiv_apply, orderedCup_apply, OrderedJoinFace.segment_castDegree]

end AsymptoticSierksma
end
end PortGradedCochains

/-! ### CarryClosed -/
section PortCarryClosed
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual vertex-label carry cochain is closed in the signed orbit complex. -/
theorem vertexCarry_closed (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]
    (χ : H →+ ZMod p) (a : EquivariantVertexLabel p N H χ) :
    joinCoboundary (ZMod p) H N 2 (vertexCarryCochain p N H χ a) = 0 := by
  apply Subtype.ext
  funext σ
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ, vertexCarryCochain, OrderedJoinFace.delete]
  norm_num [Fin.succAbove] at ⊢
  have hh := carry_cocycle p
    (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
    (a.val (σ.positions 2) (σ.colors 2)) (a.val (σ.positions 3) (σ.colors 3))
  linear_combination hh

/-- The explicit primitive for changing both label choices in two carry factors. -/
def vertexCarryCupPrimitive (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]
    (χ ψ : H →+ ZMod p)
    (a a' : EquivariantVertexLabel p N H χ) (b b' : EquivariantVertexLabel p N H ψ) :
    OrderedJoinCochain (ZMod p) H N 3 :=
  orderedCupPrimitive (ZMod p) H
    (vertexCarryPrimitive p N H χ a a') (vertexCarryCochain p N H χ a)
    (vertexCarryPrimitive p N H ψ b b') (vertexCarryCochain p N H ψ b')

/-- Actual two-factor carry naturality, with its primitive constructed from
the least-lift corrections and the signed Alexander--Whitney formula. -/
theorem vertexCarryCup_sub_eq_coboundary (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]
    (χ ψ : H →+ ZMod p)
    (a a' : EquivariantVertexLabel p N H χ) (b b' : EquivariantVertexLabel p N H ψ) :
    orderedCup (ZMod p) H (vertexCarryCochain p N H χ a') (vertexCarryCochain p N H ψ b') -
      orderedCup (ZMod p) H (vertexCarryCochain p N H χ a) (vertexCarryCochain p N H ψ b) =
    joinCoboundary (ZMod p) H N 3 (vertexCarryCupPrimitive p N H χ ψ a a' b b') := by
  symm
  exact orderedCupPrimitive_coboundary_eq (ZMod p) H
    (vertexCarryPrimitive p N H χ a a')
    (vertexCarryCochain p N H χ a') (vertexCarryCochain p N H χ a)
    (vertexCarryPrimitive p N H ψ b b')
    (vertexCarryCochain p N H ψ b') (vertexCarryCochain p N H ψ b)
    (vertexCarry_sub_eq_coboundary p N H χ a a').symm
    (vertexCarry_sub_eq_coboundary p N H ψ b b').symm
    (vertexCarry_closed p N H χ a) (vertexCarry_closed p N H ψ b')

end AsymptoticSierksma
end
end PortCarryClosed

/-! ### EvenCupPower -/
section PortEvenCupPower
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (F H : Type*) [Field F] [AddCommGroup H] (N : ℕ)

@[simp]
theorem OrderedJoinFace.segment_self {M q : ℕ} {K : Type*}
    (σ : OrderedJoinFace M q K) (h : 0+q≤q) : σ.segment 0 q h = σ := by
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro i
    change σ.positions ⟨0+i.val,_⟩ = σ.positions i
    simp
  · funext i; simp [OrderedJoinFace.segment]

/-- The ordered cup power of a degree-two cochain, including the degree-zero unit. -/
def evenCupPower (u : OrderedJoinCochain F H N 2) : (k : ℕ) → OrderedJoinCochain F H N (2*k)
  | 0 => ⟨fun _ => 1, by intro σ t; rfl⟩
  | k+1 => cochainDegreeEquiv F H N (by omega : 2+2*k=2*(k+1))
      (orderedCup F H u (evenCupPower u k))

set_option synthInstance.maxHeartbeats 130000 in
/-- Every power of an actual degree-two cocycle is closed. -/
theorem evenCupPower_closed (u : OrderedJoinCochain F H N 2)
    (hu : joinCoboundary F H N 2 u = 0) (k : ℕ) :
    joinCoboundary F H N (2*k) (evenCupPower F H N u k) = 0 := by
  induction k with
  | zero =>
    apply Subtype.ext
    funext σ
    simp [joinCoboundary_apply, evenCupPower, Fin.sum_univ_succ]
  | succ k ih =>
    rw [evenCupPower,joinCoboundary_degreeEquiv,orderedCup_cocycle F H u _ hu ih,map_zero]

/-- Explicit positive-length power transgression, replacing factors in order. -/
def evenCupPowerPrimitive (u v : OrderedJoinCochain F H N 2)
    (a : OrderedJoinCochain F H N 1) : (k : ℕ) → OrderedJoinCochain F H N (2*k+1)
  | 0 => a
  | k+1 => cochainDegreeEquiv F H N (by omega : 1+(2*k+1)+1=2*(k+1)+1)
      (orderedCupPrimitive F H a v (evenCupPowerPrimitive u v a k) (evenCupPower F H N u (k+1)))

set_option synthInstance.maxHeartbeats 130000 in
/-- The chosen transgression has exactly the difference of the two cup powers as boundary. -/
theorem evenCupPowerPrimitive_coboundary (u v : OrderedJoinCochain F H N 2)
    (a : OrderedJoinCochain F H N 1)
    (ha : joinCoboundary F H N 1 a=u-v)
    (hu : joinCoboundary F H N 2 u=0) (hv : joinCoboundary F H N 2 v=0) (k : ℕ) :
    joinCoboundary F H N (2*k+1) (evenCupPowerPrimitive F H N u v a k) =
      cochainDegreeEquiv F H N (by omega : 2*(k+1)=2*k+1+1)
        (evenCupPower F H N u (k+1)-evenCupPower F H N v (k+1)) := by
  induction k with
  | zero =>
    apply Subtype.ext
    funext σ
    have hh := congrArg (fun z : OrderedJoinCochain F H N 2 => z σ) ha
    simpa [evenCupPowerPrimitive,evenCupPower,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.castDegree] using hh
  | succ k ih =>
    rw [evenCupPowerPrimitive,joinCoboundary_degreeEquiv]
    have hh := orderedCupPrimitive_coboundary_eq F H a u v
      (evenCupPowerPrimitive F H N u v a k)
      (evenCupPower F H N u (k+1)) (evenCupPower F H N v (k+1)) ha
      (by simpa only [cochainDegreeEquiv_refl, LinearEquiv.refl_apply] using ih) hv (evenCupPower_closed F H N u hu (k+1))
    rw [hh]
    apply Subtype.ext
    funext σ
    simp [evenCupPower,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.segment_castDegree]
    rfl

end AsymptoticSierksma
end
end PortEvenCupPower

/-! ### PositionShift -/
section PortPositionShift
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Translate each position's color independently. -/
def OrderedJoinFace.positionShift {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (s : Fin (N+1) → H) : OrderedJoinFace N q H :=
  ⟨σ.positions, fun i => σ.colors i+s (σ.positions i)⟩

@[simp]
theorem OrderedJoinFace.positionShift_delete {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N (q+1) H) (s : Fin (N+1) → H) (i : Fin (q+2)) :
    (σ.positionShift s).delete i = (σ.delete i).positionShift s := rfl

@[simp]
theorem OrderedJoinFace.positionShift_translate {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (s : Fin (N+1) → H) (t : H) :
    (σ.translate t).positionShift s = (σ.positionShift s).translate t := by
  apply OrderedJoinFace.ext
  · rfl
  · funext i; simp [positionShift, translate, add_right_comm]

/-- Pullback by independent position shifts on genuine quotient cochains. -/
def positionShiftCochain (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ)
    (s : Fin (N+1) → H) : OrderedJoinCochain F H N q →ₗ[F] OrderedJoinCochain F H N q where
  toFun u := ⟨fun σ => u (σ.positionShift s), by
    intro σ t
    change u ((σ.translate t).positionShift s) = u (σ.positionShift s)
    rw [OrderedJoinFace.positionShift_translate,u.property]⟩
  map_add' u v := rfl
  map_smul' c u := rfl

@[simp]
theorem positionShiftCochain_apply (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ)
    (s : Fin (N+1) → H) (u : OrderedJoinCochain F H N q) (σ : OrderedJoinFace N q H) :
    positionShiftCochain F H N q s u σ = u (σ.positionShift s) := rfl

/-- Independent shifts commute with the actual signed deletion differential. -/
theorem positionShiftCochain_coboundary (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ)
    (s : Fin (N+1) → H) (u : OrderedJoinCochain F H N q) :
    positionShiftCochain F H N (q+1) s (joinCoboundary F H N q u) =
      joinCoboundary F H N q (positionShiftCochain F H N q s u) := by
  apply Subtype.ext
  funext σ
  simp [joinCoboundary_apply]

@[simp]
theorem positionShiftCochain_degreeEquiv (F H : Type*) [Field F] [AddCommGroup H]
    {N q r : ℕ} (s : Fin (N+1) → H) (h : q=r) (u : OrderedJoinCochain F H N q) :
    positionShiftCochain F H N r s (cochainDegreeEquiv F H N h u) =
      cochainDegreeEquiv F H N h (positionShiftCochain F H N q s u) := by
  subst r
  rfl

/-- Root-fixed position shifts act on nonroot words by ordinary pointwise addition. -/
theorem positionShiftCochain_rooted_top (F H : Type*) [Field F] [AddCommGroup H] (N : ℕ)
    (t w : Fin N → H) (u : OrderedJoinCochain F H N N) :
    positionShiftCochain F H N N (Fin.cons 0 t) u (OrderedJoinFace.top (Fin.cons 0 w)) =
      u (OrderedJoinFace.top (Fin.cons 0 (w+t))) := by
  rw [positionShiftCochain_apply]
  apply congrArg (fun σ => u σ)
  apply OrderedJoinFace.ext
  · rfl
  · funext i
    cases i using Fin.cases <;> simp [OrderedJoinFace.positionShift,OrderedJoinFace.top]

end AsymptoticSierksma
end
end PortPositionShift

/-! ### JordanBlock -/
section PortJordanBlock
open Module
namespace AsymptoticSierksma
variable (F : Type*) [Field F]

/-- Vectors supported on the first `n` coordinates of a size-`s` block. -/
def prefixSubspace (s n : ℕ) : Submodule F (Fin s → F) := by
  refine ⟨⟨⟨{f | ∀ i, n ≤ i.val → f i = 0}, ?_⟩, ?_⟩, ?_⟩
  · intro f g hf hg i hi; simp [hf i hi, hg i hi]
  · simp
  · intro c f hf i hi; simp [hf i hi]

/-- Explicit coordinates on a initial segment subspace. -/
def prefixEquiv (s n : ℕ) : prefixSubspace F s n ≃ₗ[F] (Fin (min s n) → F) where
  toFun f i := f.val ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
  invFun g := ⟨fun i => if h : i.val < min s n then g ⟨i.val,h⟩ else 0, by
    intro i hi
    dsimp
    rw [dite_eq_right (by omega)]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    dsimp
    split_ifs with hi
    · rfl
    · symm; apply f.property i; omega
  right_inv g := by
    funext i
    dsimp
    simp [i.isLt]
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl

lemma finrank_prefixSubspace (s n : ℕ) :
    finrank F (prefixSubspace F s n) = min s n := by
  rw [(prefixEquiv F s n).finrank_eq]
  simp

/-- The `n`th power of the descending nilpotent shift on `s` coordinates. -/
def shiftBy (s n : ℕ) : Module.End F (Fin s → F) where
  toFun f i := if h : i.val + n < s then f ⟨i.val + n, h⟩ else 0
  map_add' f g := by ext i; dsimp; split_ifs <;> simp
  map_smul' c f := by ext i; dsimp; split_ifs <;> simp

lemma ker_shiftBy (s n : ℕ) : LinearMap.ker (shiftBy F s n) = prefixSubspace F s n := by
  ext f
  constructor
  · intro hf i hi
    have hidx : i.val - n < s := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    have hsum : i.val - n + n = i.val := Nat.sub_add_cancel hi
    have hv := congrFun hf ⟨i.val - n, hidx⟩
    change (if h : i.val - n + n < s then f ⟨i.val-n+n,h⟩ else 0) = 0 at hv
    simpa [hsum, i.isLt] using hv
  · intro hf
    ext i
    change (if h : i.val + n < s then f ⟨i.val+n,h⟩ else 0) = 0
    split_ifs with hi
    · apply hf
      change n ≤ i.val + n
      omega
    · rfl

lemma range_shiftBy (s n : ℕ) : LinearMap.range (shiftBy F s n) = prefixSubspace F s (s-n) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩ i hi
    change (if h : i.val + n < s then g ⟨i.val+n,h⟩ else 0) = 0
    rw [dite_eq_right (by omega)]
  · intro hf
    let g : Fin s → F := fun j => if n ≤ j.val then
      f ⟨j.val-n, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else 0
    refine ⟨g, ?_⟩
    ext i
    change (if h : i.val + n < s then g ⟨i.val+n,h⟩ else 0) = f i
    split_ifs with hi
    · simp [g]
    · symm; apply hf i; omega

lemma shiftBy_zero (s : ℕ) : shiftBy F s 0 = 1 := by
  apply LinearMap.ext
  intro f
  funext i
  simp [shiftBy]

lemma shiftBy_add (s n m : ℕ) : shiftBy F s (n+m) = shiftBy F s n * shiftBy F s m := by
  apply LinearMap.ext
  intro f
  funext i
  change (if h : i.val+(n+m)<s then f ⟨i.val+(n+m),h⟩ else 0) =
    (if h : i.val+n<s then
      (if h' : i.val+n+m<s then f ⟨i.val+n+m,h'⟩ else 0) else 0)
  simp only [Nat.add_assoc]
  by_cases h : i.val + (n + m) < s
  · have hi : i.val + n < s := by omega
    simp [h, hi]
  · by_cases hi : i.val + n < s <;> simp [h, hi]

lemma shiftBy_eq_zero (s n : ℕ) (hs : s ≤ n) : shiftBy F s n = 0 := by
  apply LinearMap.ext
  intro f
  funext i
  change (if h : i.val+n < s then f ⟨i.val+n,h⟩ else 0) = 0
  rw [dite_eq_right (by omega)]

lemma shiftBy_pow (s n : ℕ) : (shiftBy F s 1)^n = shiftBy F s n := by
  induction n with
  | zero => simpa using (shiftBy_zero F s).symm
  | succ n ih => rw [pow_succ, ih, ←shiftBy_add]

lemma shift_nilpotent (s n : ℕ) (hs : s ≤ n) : (shiftBy F s 1)^n = 0 := by
  rw [shiftBy_pow, shiftBy_eq_zero F s n hs]

lemma finrank_ker_shift (s n : ℕ) :
    finrank F (LinearMap.ker ((shiftBy F s 1)^n)) = min s n := by
  rw [shiftBy_pow, ker_shiftBy, finrank_prefixSubspace]

lemma finrank_range_shift (s n : ℕ) :
    finrank F (LinearMap.range ((shiftBy F s 1)^n)) = s-n := by
  rw [shiftBy_pow, range_shiftBy, finrank_prefixSubspace, min_eq_right (Nat.sub_le _ _)]

/-- The kernel/image subquotient on an actual size-`s` nilpotent Jordan block
has dimension `min(s,p-s)` when `p=2*a+1`. No prime or characteristic
hypothesis is needed for this single-block linear algebra statement. -/
theorem finrank_block_subquotient (a s : ℕ) (hs : s ≤ 2 * a + 1) :
    finrank F ((LinearMap.ker ((shiftBy F s 1)^(a+1))) ⧸
      (LinearMap.range ((shiftBy F s 1)^a)).comap
        (LinearMap.ker ((shiftBy F s 1)^(a+1))).subtype) =
      min s (2 * a + 1 - s) := by
  have hUK : LinearMap.range ((shiftBy F s 1)^a) ≤
      LinearMap.ker ((shiftBy F s 1)^(a+1)) := by
    rw [shiftBy_pow, shiftBy_pow, range_shiftBy, ker_shiftBy]
    intro f hf i hi
    apply hf i
    omega
  rw [Submodule.finrank_quotient,
    (Submodule.comapSubtypeEquivOfLe hUK).finrank_eq,
    finrank_ker_shift, finrank_range_shift]
  omega

end AsymptoticSierksma
end PortJordanBlock

/-! ### NewtonBasis -/
section PortNewtonBasis
/-!
# Translation is one Jordan block

The normalized falling-factorial basis identifies translation minus identity
on coefficient arrays of length `n ≤ p` with the explicit descending shift.
This verifies the single-factor representation used in Appendix A.
-/


noncomputable section
open Polynomial Module
namespace AsymptoticSierksma

variable (F : Type*) [Field F] [DecidableEq F]

def descendingSequence : Polynomial.Sequence F where
  elems' := descPochhammer F
  degree_eq' n := by
    rw [degree_eq_natDegree (monic_descPochhammer F n).ne_zero, descPochhammer_natDegree]

lemma descCoeff_independent (n : ℕ) :
    LinearIndependent F (fun i : Fin n => Polynomial.toFn n (descPochhammer F i.val)) := by
  apply LinearIndependent.of_comp (Polynomial.ofFn n)
  have hpoly (i : Fin n) : Polynomial.ofFn n (Polynomial.toFn n (descPochhammer F i.val)) =
      descPochhammer F i.val := by
    apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    simp
  convert (descendingSequence F).linearIndependent.comp Fin.val Fin.val_injective using 1
  funext i
  exact hpoly i

def descendingBasis (n : ℕ) : Basis (Fin n) F (Fin n → F) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (descCoeff_independent F n) (by simp)

@[simp] lemma descendingBasis_apply (n : ℕ) (i : Fin n) :
    descendingBasis F n i = Polynomial.toFn n (descPochhammer F i.val) := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i

omit [DecidableEq F] in
lemma taylor_one_desc_succ (n : ℕ) :
    Polynomial.taylor (1 : F) (descPochhammer F (n+1)) =
      (X+1) * descPochhammer F n := by
  rw [Polynomial.taylor_apply, descPochhammer_succ_left, mul_comp, X_comp,
    comp_assoc, sub_comp, X_comp, one_comp]
  simp

omit [DecidableEq F] in
lemma desc_difference (n : ℕ) :
    Polynomial.taylor (1 : F) (descPochhammer F (n+1)) - descPochhammer F (n+1) =
      (n+1 : F) • descPochhammer F n := by
  rw [taylor_one_desc_succ, descPochhammer_succ_right]
  simp only [smul_eq_C_mul, map_add, map_natCast, map_one]
  ring

lemma zmod_factorial_ne_zero (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
  omega

def newtonBasis (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) :
    Basis (Fin n) (ZMod p) (Fin n → ZMod p) :=
  (descendingBasis (ZMod p) n).isUnitSMul (w := fun i : Fin n => (i.val.factorial : ZMod p)⁻¹)
    (fun i => isUnit_iff_ne_zero.mpr (inv_ne_zero (zmod_factorial_ne_zero p i.val (i.isLt.trans_le hn))))

@[simp] lemma newtonBasis_apply (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) (i : Fin n) :
    newtonBasis p n hn i =
      (i.val.factorial : ZMod p)⁻¹ • Polynomial.toFn n (descPochhammer (ZMod p) i.val) := by
  rw [newtonBasis, Basis.isUnitSMul_apply, descendingBasis_apply]

lemma newtonBasis_difference_zero (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) (hpos : 0<n) :
    (shiftCoeffs n (1 : ZMod p) - 1) (newtonBasis p n hn ⟨0,hpos⟩) = 0 := by
  apply Polynomial.injective_ofFn n
  have h1 : Polynomial.ofFn n (Polynomial.toFn n (1 : (ZMod p)[X])) = 1 := by
    apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    simpa using hpos
  simp [newtonBasis_apply, map_sub, ofFn_shiftCoeffs, h1]

lemma newtonBasis_difference_succ (p n j : ℕ) [Fact p.Prime] (hn : n ≤ p) (hj : j+1<n) :
    (shiftCoeffs n (1 : ZMod p) - 1) (newtonBasis p n hn ⟨j+1,hj⟩) =
      newtonBasis p n hn ⟨j,by omega⟩ := by
  apply Polynomial.injective_ofFn n
  have hj0 : j<n := by omega
  have hb (k : ℕ) (hk : k<n) :
      Polynomial.ofFn n (Polynomial.toFn n (descPochhammer (ZMod p) k)) =
      descPochhammer (ZMod p) k := by
    apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    simpa using hk
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, newtonBasis_apply,
    map_smul, ofFn_shiftCoeffs, hb (j+1) hj, hb j hj0]
  rw [desc_difference]
  rw [smul_smul]
  congr 1
  have hn0 := zmod_factorial_ne_zero p j (hj0.trans_le hn)
  have hn1 : (j+1 : ZMod p) ≠ 0 := by
    have h : ((j+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (hj.trans_le hn)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hn0, hn1]

/-- In normalized falling-factorial coordinates, translation minus identity is
exactly the descending size-`n` nilpotent Jordan shift. -/
theorem shiftCoeffs_jordan (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) :
    (newtonBasis p n hn).equivFun.toLinearMap.comp (shiftCoeffs n (1 : ZMod p) - 1) =
      (shiftBy (ZMod p) n 1).comp (newtonBasis p n hn).equivFun.toLinearMap := by
  apply (newtonBasis p n hn).ext
  intro i
  rcases i with ⟨i,hi⟩
  cases i with
  | zero =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      newtonBasis_difference_zero p n hn hi, map_zero]
    funext j
    dsimp [shiftBy]
    split_ifs with hj
    · rw [Basis.repr_self_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> simp_all
    · rfl
  | succ i =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      newtonBasis_difference_succ p n i hn hi]
    funext j
    dsimp [shiftBy]
    split_ifs with hj
    · rw [Basis.repr_self_apply, Basis.repr_self_apply]
      simp only [Fin.ext_iff]
      simp only [Nat.add_right_cancel_iff]
    · rw [Basis.repr_self_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> simp_all

end AsymptoticSierksma
end
end PortNewtonBasis

/-! ### WordAction -/
section PortWordAction
noncomputable section
open scoped BigOperators Matrix
namespace AsymptoticSierksma

/-- The polynomial space with its ordinary monomial coefficient coordinates. -/
abbrev WordSpace (p k : ℕ) := WordExponent p k → ZMod p

/-- Simultaneous translation as an actual linear automorphism of the full
bounded polynomial space. Its inverse is translation by the negative amount. -/
def wordAction (p k : ℕ) [Fact p.Prime] (c : ZMod p) :
    WordSpace p k ≃ₗ[ZMod p] WordSpace p k :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (wordTranslationMatrix p k c))
    (Matrix.toLin' (wordTranslationMatrix p k (-c)))
    (by rw [← Matrix.toLin'_mul, ← wordTranslationMatrix_add, add_neg_cancel,
      wordTranslationMatrix_zero, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← wordTranslationMatrix_add, neg_add_cancel,
      wordTranslationMatrix_zero, Matrix.toLin'_one])

@[simp] theorem wordAction_toLinearMap (p k : ℕ) [Fact p.Prime] (c : ZMod p) :
    (wordAction p k c).toLinearMap = Matrix.toLin' (wordTranslationMatrix p k c) := rfl

@[simp] theorem wordAction_symm_toLinearMap (p k : ℕ) [Fact p.Prime] (c : ZMod p) :
    (wordAction p k c).symm.toLinearMap = Matrix.toLin' (wordTranslationMatrix p k (-c)) := rfl

/-- The actual polynomial translation action has period `p`. -/
theorem wordAction_pow_prime (p k : ℕ) [Fact p.Prime] :
    ((wordAction p k 1).toLinearMap)^p = 1 := by
  have h := congrArg
    (Matrix.toLinAlgEquiv' : Matrix (WordExponent p k) (WordExponent p k) (ZMod p) ≃ₐ[ZMod p]
      Module.End (ZMod p) (WordSpace p k))
    (wordTranslationMatrix_one_pow_prime p k)
  have hact : Matrix.toLinAlgEquiv' (wordTranslationMatrix p k 1) =
      (wordAction p k 1).toLinearMap := by
    ext v i
    rfl
  simpa only [map_pow, map_one, hact] using h

/-- The common compression theorem applies to the actual multivariate
polynomial action, with no representation-theoretic hypothesis. -/
theorem exists_word_compression (p k : ℕ) [Fact p.Prime] :
    let τ := wordAction p k 1
    let T := τ.toLinearMap - 1
    let C := Subquotient (LinearMap.range (T ^ ((p-1)/2)))
      (LinearMap.ker (T ^ (p - (p-1)/2)))
    ∃ (ι : C →ₗ[ZMod p] WordSpace p k) (π : WordSpace p k →ₗ[ZMod p] C),
      π.comp ι = LinearMap.id ∧
      ∀ L : Module.End (ZMod p) (WordSpace p k),
        π.comp ((cyclicTrace p τ L).comp ι) = 0 := by
  exact exists_cyclic_compression (Fact.out : p.Prime) (by omega)
    (wordAction p k 1) (wordAction_pow_prime p k)

end AsymptoticSierksma
end
end PortWordAction

/-! ### BlockDecomposition -/
section PortBlockDecomposition
/-!
# Dimensions from explicit Jordan decompositions

Similarity invariance and finite direct-sum additivity for the kernel/image
compression. An explicit Jordan decomposition is a visible input: these
lemmas do not assume or claim existence of the required tensor decomposition.
-/


noncomputable section
open Module LinearMap Finset
namespace AsymptoticSierksma

section Generic
variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N]

/-- A similarity carries kernels to kernels. -/
def intertwiningKerEquiv (e : M ≃ₗ[F] N) (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) :
    LinearMap.ker T ≃ₗ[F] LinearMap.ker S where
  toFun x := ⟨e x.val, by
    have he := LinearMap.congr_fun h x.val
    change e (T x.val) = S (e x.val) at he
    rw [x.property, map_zero] at he
    exact he.symm⟩
  invFun y := ⟨e.symm y.val, by
    apply e.injective
    have he := LinearMap.congr_fun h (e.symm y.val)
    have hy : S y.val = 0 := y.property
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, hy, map_zero] using he⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- A similarity carries images to images. -/
def intertwiningRangeEquiv (e : M ≃ₗ[F] N) (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) :
    LinearMap.range T ≃ₗ[F] LinearMap.range S where
  toFun x := ⟨e x.val, by
    obtain ⟨u,hu⟩ := x.property
    refine ⟨e u, ?_⟩
    have he := LinearMap.congr_fun h u
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hu] using he.symm⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨v,hv⟩ := y.property
    refine ⟨e.symm v, ?_⟩
    apply e.injective
    have he := LinearMap.congr_fun h (e.symm v)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, hv] using he⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

lemma intertwining_pow (e : M ≃ₗ[F] N) (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) (n : ℕ) :
    e.toLinearMap.comp (T^n) = (S^n).comp e.toLinearMap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change e.toLinearMap.comp ((T^n).comp T) = ((S^n).comp S).comp e.toLinearMap
    rw [←comp_assoc, ih, comp_assoc, h, ←comp_assoc]

/-- Dimension of a nested subspace quotient, as a difference of dimensions. -/
lemma finrank_subquotient_of_le [FiniteDimensional F M] (U K : Submodule F M) (hUK : U ≤ K) :
    finrank F (K ⧸ U.comap K.subtype) = finrank F K - finrank F U := by
  rw [Submodule.finrank_quotient, (Submodule.comapSubtypeEquivOfLe hUK).finrank_eq]

/-- The numerical kernel/image dimension. Under the nilpotence condition,
this equals the dimension of the actual compression quotient. -/
def compressionDimension [FiniteDimensional F M] (a : ℕ) (T : Module.End F M) : ℕ :=
  finrank F (LinearMap.ker (T^(a+1))) - finrank F (LinearMap.range (T^a))

lemma compressionDimension_similarity [FiniteDimensional F M] [FiniteDimensional F N]
    (a : ℕ) (e : M ≃ₗ[F] N) (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) :
    compressionDimension a T = compressionDimension a S := by
  unfold compressionDimension
  rw [(intertwiningKerEquiv e _ _ (intertwining_pow e T S h (a+1))).finrank_eq,
    (intertwiningRangeEquiv e _ _ (intertwining_pow e T S h a)).finrank_eq]

lemma range_le_ker_of_nilpotent (a : ℕ) (T : Module.End F M) (hT : T^(2*a+1)=0) :
    LinearMap.range (T^a) ≤ LinearMap.ker (T^(a+1)) := by
  rintro y ⟨x,rfl⟩
  change (T^(a+1)) ((T^a) x) = 0
  rw [←Module.End.mul_apply, ←pow_add]
  have he : a+1+a = 2*a+1 := by omega
  rw [he,hT,LinearMap.zero_apply]

lemma compressionDimension_eq_quotient [FiniteDimensional F M]
    (a : ℕ) (T : Module.End F M) (hT : T^(2*a+1)=0) :
    compressionDimension a T =
      finrank F ((LinearMap.ker (T^(a+1))) ⧸
        (LinearMap.range (T^a)).comap (LinearMap.ker (T^(a+1))).subtype) := by
  rw [finrank_subquotient_of_le _ _ (range_le_ker_of_nilpotent a T hT)]
  rfl

end Generic

section Pi
variable {F ι : Type*} [Field F] [Fintype ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]

/-- Kernels of a direct sum of operators are the direct sum of their kernels. -/
def piKernelEquiv (T : ∀ i, Module.End F (M i)) :
    LinearMap.ker (LinearMap.piMap T) ≃ₗ[F] (∀ i, LinearMap.ker (T i)) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext (fun i => (x i).property)⟩
  left_inv _x := rfl
  right_inv _x := rfl
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

/-- Images of a direct sum of operators are the direct sum of their images. -/
def piRangeEquiv (T : ∀ i, Module.End F (M i)) :
    LinearMap.range (LinearMap.piMap T) ≃ₗ[F] (∀ i, LinearMap.range (T i)) where
  toFun x i := ⟨x.val i, by
    obtain ⟨u,hu⟩ := x.property
    exact ⟨u i, congrFun hu i⟩⟩
  invFun x := ⟨fun i => (x i).val, by
    choose u hu using fun i => (x i).property
    exact ⟨u, funext hu⟩⟩
  left_inv _x := rfl
  right_inv _x := rfl
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

omit [Fintype ι] in
lemma piMap_pow (T : ∀ i, Module.End F (M i)) (n : ℕ) :
    (LinearMap.piMap T)^n = LinearMap.piMap (fun i => (T i)^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply LinearMap.ext
    intro x
    funext i
    simp [LinearMap.piMap, pow_succ, Module.End.mul_apply]

lemma finrank_ker_piMap_pow [∀ i, FiniteDimensional F (M i)]
    (T : ∀ i, Module.End F (M i)) (n : ℕ) :
    finrank F (LinearMap.ker ((LinearMap.piMap T)^n)) =
      ∑ i, finrank F (LinearMap.ker ((T i)^n)) := by
  rw [piMap_pow, (piKernelEquiv _).finrank_eq, Module.finrank_pi_fintype]

lemma finrank_range_piMap_pow [∀ i, FiniteDimensional F (M i)]
    (T : ∀ i, Module.End F (M i)) (n : ℕ) :
    finrank F (LinearMap.range ((LinearMap.piMap T)^n)) =
      ∑ i, finrank F (LinearMap.range ((T i)^n)) := by
  rw [piMap_pow, (piRangeEquiv _).finrank_eq, Module.finrank_pi_fintype]

lemma compressionDimension_piMap [∀ i, FiniteDimensional F (M i)]
    (a : ℕ) (T : ∀ i, Module.End F (M i))
    (hUK : ∀ i, LinearMap.range ((T i)^a) ≤ LinearMap.ker ((T i)^(a+1))) :
    compressionDimension a (LinearMap.piMap T) = ∑ i, compressionDimension a (T i) := by
  unfold compressionDimension
  rw [finrank_ker_piMap_pow, finrank_range_piMap_pow]
  exact (Finset.sum_tsub_distrib Finset.univ (fun i _ => Submodule.finrank_mono (hUK i))).symm

end Pi

section Blocks
variable (F : Type*) [Field F] {ι : Type*} [Fintype ι]

/-- The actual compression dimension of a finite direct sum of nilpotent blocks. -/
theorem compressionDimension_blocks (a : ℕ) (sizes : ι → ℕ)
    (hs : ∀ i, sizes i ≤ 2*a+1) :
    compressionDimension a (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)) =
      ∑ i, min (sizes i) (2*a+1-sizes i) := by
  rw [compressionDimension_piMap]
  · apply Finset.sum_congr rfl
    intro i hi
    unfold compressionDimension
    rw [finrank_ker_shift, finrank_range_shift]
    have h := hs i
    omega
  · intro i
    rw [shiftBy_pow, shiftBy_pow, range_shiftBy, ker_shiftBy]
    intro f hf j hj
    apply hf j
    have h := hs i
    omega

/-- Any explicit Jordan decomposition gives the stated weighted block count.
Existence of a decomposition is a visible hypothesis of this bridge lemma. -/
theorem compressionDimension_of_jordan
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : ℕ) (T : Module.End F V) (sizes : ι → ℕ)
    (hs : ∀ i, sizes i ≤ 2*a+1)
    (e : V ≃ₗ[F] (∀ i, Fin (sizes i) → F))
    (he : e.toLinearMap.comp T =
      (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)).comp e.toLinearMap) :
    compressionDimension a T = ∑ i, min (sizes i) (2*a+1-sizes i) := by
  rw [compressionDimension_similarity a e T _ he, compressionDimension_blocks F a sizes hs]

/-- The actual kernel/image quotient has the weighted dimension of any explicit
finite Jordan decomposition. -/
theorem finrank_subquotient_of_jordan
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : ℕ) (T : Module.End F V) (sizes : ι → ℕ)
    (hs : ∀ i, sizes i ≤ 2*a+1)
    (e : V ≃ₗ[F] (∀ i, Fin (sizes i) → F))
    (he : e.toLinearMap.comp T =
      (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)).comp e.toLinearMap) :
    finrank F ((LinearMap.ker (T^(a+1))) ⧸
      (LinearMap.range (T^a)).comap (LinearMap.ker (T^(a+1))).subtype) =
      ∑ i, min (sizes i) (2*a+1-sizes i) := by
  have hT : T^(2*a+1) = 0 := by
    apply LinearMap.ext
    intro x
    apply e.injective
    have h := LinearMap.congr_fun (intertwining_pow e T _ he (2*a+1)) x
    rw [piMap_pow] at h
    have hz : (LinearMap.piMap (fun i => (shiftBy F (sizes i) 1)^(2*a+1))) = 0 := by
      apply LinearMap.ext
      intro f
      funext i
      change ((shiftBy F (sizes i) 1)^(2*a+1)) (f i) = 0
      rw [shift_nilpotent F _ _ (hs i), LinearMap.zero_apply]
    rw [hz] at h
    simpa using h
  rw [←compressionDimension_eq_quotient a T hT,
    compressionDimension_of_jordan F a T sizes hs e he]

end Blocks
end AsymptoticSierksma
end
end PortBlockDecomposition
