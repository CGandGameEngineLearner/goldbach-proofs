import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GC02

open Finset
abbrev Idx (k : ℕ) := (Fin k → Fin 3) × Bool
def off (k R i : ℕ) (a : Idx k) : ℤ :=
  (∑ j : Fin k, (((a.1 j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)) +
    if a.2 then (R:ℤ)^(3*k+i) else -(R:ℤ)^(3*k+i)
noncomputable def wt (k : ℕ) (a : Idx k) : ℝ := ∏ j : Fin k, if (a.1 j).val = 1 then (-1:ℝ) else 1

noncomputable def op (k R i : ℕ) (f : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ a : Idx k, wt k a * f (z - off k R i a)

end GC02

namespace GC02

open Finset

theorem expand (k R i : ℕ) (f : ℤ →₀ ℝ) (z : ℤ) :
    op k R i f z =
    ∑ a : Fin k → Fin 3,
      let d := ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)
      let q := (R:ℤ)^(3*k+i)
      (∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1) * (f (z-d-q) + f (z-d+q)) := by
  unfold op Idx
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  simp only [wt, off, Bool.false_eq_true, ite_false, ite_true, sub_add_eq_sub_sub, sub_neg_eq_add,
    mul_add]

theorem extreme (k R i : ℕ) (_hk : 0 < k) (hR : 200*3^k ≤ R) (_hi : i < 3) :
    ∃ a : Idx k, wt k a ≠ 0 ∧ ∀ b : Idx k, b ≠ a → off k R i b < off k R i a := by
  have h₁ : 0 < (3:ℕ)^k := by positivity
  have hr : (0:ℤ) < R := by omega
  let a : Fin k → Fin 3 := fun _ => 2
  refine ⟨(a,true), ?_, ?_⟩
  · simp [wt, a]
  rintro ⟨b,v⟩ hne
  let D (f : Fin k → Fin 3) (j : Fin k) := (((f j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)
  have le (j : Fin k) (_ : j ∈ univ) : D b j ≤ D a j := by
    unfold D
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ha : (a j).val = 2 := rfl
    omega
  have hm : 0 < (R:ℤ)^(3*k+i) := by positivity
  cases v
  · exact add_lt_add_of_le_of_lt (sum_le_sum le) (show -(R:ℤ)^(3*k+i) < (R:ℤ)^(3*k+i) by omega)
  · have hb : b ≠ a := fun h => hne (by rw [h])
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
    have hlt : D b j < D a j := by
      unfold D
      apply mul_lt_mul_of_pos_right _ (by positivity)
      have ha : (a j).val = 2 := rfl
      omega
    exact add_lt_add_left (sum_lt_sum le ⟨j,mem_univ _,hlt⟩) _


private noncomputable def point (z : ℤ) : ℝ := if z = 0 then 1 else 0

private theorem impulse (k R i : ℕ) (hk : 0 < k) (hR : 200*3^k ≤ R) (hi : i < 3) :
    ∃ f : ℤ →₀ ℝ, f ≠ 0 ∧ f.support.card ≤ 2*3^k ∧
      ∀ z : ℤ, f z = op k R i point z := by
  let S := univ.image (off k R i)
  have hs (z : ℤ) (hz : op k R i point z ≠ 0) : z ∈ S := by
    by_contra h
    apply hz
    refine sum_eq_zero fun a _ => ?_
    have hne : z - off k R i a ≠ 0 :=
      fun he => h (mem_image.mpr ⟨a,mem_univ _,(sub_eq_zero.mp he).symm⟩)
    rw [point, ite_eq_right hne, mul_zero]
  let f := Finsupp.onFinset S (op k R i point) hs
  have hf (z : ℤ) : f z = op k R i point z := Finsupp.onFinset_apply
  refine ⟨f, ?_, ?_, hf⟩
  · obtain ⟨a,ha,hmax⟩ := extreme k R i hk hR hi
    intro hf0
    have h := hf (off k R i a)
    rw [hf0,Finsupp.zero_apply,op,sum_eq_single_of_mem a (mem_univ _)] at h
    · rw [sub_self,point,ite_eq_left rfl,mul_one] at h
      exact ha h.symm
    · intro b _ hba
      have hne := (sub_pos.mpr (hmax b hba)).ne'
      rw [point, ite_eq_right hne,mul_zero]
  · have hsub : f.support ⊆ S := Finsupp.support_onFinset_subset
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_univ]
    simp [Idx,mul_comm]

theorem upper (k R i j : ℕ) (hk : 0 < k) (hR : 200*3^k ≤ R) (hi : i < 3) (hj : j < 3) :
    ∃ f g : ℤ →₀ ℝ, f ≠ 0 ∧ g ≠ 0 ∧ f.support.card + g.support.card ≤ 4*3^k ∧
      ∀ z, op k R i f z = op k R j g z := by
  obtain ⟨f,hf,hfs,hfe⟩ := impulse k R j hk hR hj
  obtain ⟨g,hg,hgs,hge⟩ := impulse k R i hk hR hi
  refine ⟨f,g,hf,hg,by omega,?_⟩
  intro z
  simp only [op,hfe,hge,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sub_right_comm, mul_left_comm]

end GC02

namespace GC02

noncomputable def tri (t : ℤ) (h : ℤ → ℝ) (x : ℤ) : ℝ :=
  h (x+t) - h x + h (x-t)

noncomputable def cascade : ℕ → ℕ → ℤ → ℤ → (ℤ → ℝ) → ℤ → ℝ
  | 0, _, _, q, f, z => f z + f (z-q)
  | n+1, R, t, q, f, z => tri t (cascade n R (t*R) q f) z

end GC02

namespace GC02
open Finset

private def digs (k R : ℕ) (t : ℤ) (a : Fin k → Fin 3) : ℤ :=
  ∑ j : Fin k, (((a j).val:ℤ)-1) * t * (R:ℤ)^j.val

private noncomputable def digitOp (k R : ℕ) (t : ℤ) (g : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ a : Fin k → Fin 3, wt k (a,true) * g (z - digs k R t a)

private lemma digs_cons (k R : ℕ) (t : ℤ) (i : Fin 3) (a : Fin k → Fin 3) :
    digs (k+1) R t (Fin.cons i a) =
      ((i.val:ℤ)-1) * t + digs k R (t*R) a := by
  unfold digs
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

private lemma digit_level (k R : ℕ) (t : ℤ) (g : ℤ → ℝ) (z : ℤ) :
    digitOp (k+1) R t g z = tri t (digitOp k R (t*R) g) z := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin 3)
  have he (i : Fin 3) :
      (∑ a : Fin k → Fin 3, wt (k+1) (e (i,a),true) * g (z - digs (k+1) R t (e (i,a)))) =
      (if i.val = 1 then (-1:ℝ) else 1) * digitOp k R (t*R) g (z - ((i.val:ℤ)-1)*t) := by
    unfold digitOp
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change wt (k+1) (Fin.cons i a,true) * g (z - digs (k+1) R t (Fin.cons i a)) = _
    rw [digs_cons, sub_add_eq_sub_sub]
    simp only [wt, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  unfold digitOp
  rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three, he, he, he]
  norm_num [tri, digitOp, sub_eq_add_neg]

private lemma digit_cascade (k R : ℕ) (t q : ℤ) (f : ℤ → ℝ) (z : ℤ) :
    digitOp k R t (fun u => f u + f (u-q)) z = cascade k R t q f z := by
  induction k generalizing t z with
  | zero => simp [digitOp, wt, digs, cascade]
  | succ k ih =>
    rw [digit_level,cascade]
    unfold tri
    simp only [ih]

theorem op_cascade (k R i : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    op k R i f z =
      cascade k R (2*(R:ℤ)^(i*k)) (2*(R:ℤ)^(3*k+i)) f (z+(R:ℤ)^(3*k+i)) := by
  rw [← digit_cascade]
  unfold op Idx digitOp
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  have hd : digs k R (2*(R:ℤ)^(i*k)) a =
      ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val) := by
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  simp only [hd, wt, off, Bool.false_eq_true, ite_false, ite_true]
  rw [add_comm, ← mul_add]
  congr 2 <;> congr 1 <;> omega

theorem uncertainty_of_cascade
    (hb : ∀ (k R : ℕ) (t q : ℤ),
      200 * 3^k ≤ R → 0 < t → 0 < q → t * (R:ℤ)^k ∣ q →
      ∀ (X Y : Finset ℤ) (f : ℤ → ℝ), (∃ x, f x ≠ 0) →
        (∀ x, f x ≠ 0 → x ∈ X) → (∀ y, cascade k R t q f y ≠ 0 → y ∈ Y) →
        2 * 3^k ≤ X.card * Y.card)
    (k R i : ℕ) (hR : 200*3^k ≤ R) (hi : i < 3) (X Y : Finset ℤ) (f : ℤ → ℝ)
    (hn : ∃ x, f x ≠ 0) (hx : ∀ x, f x ≠ 0 → x ∈ X)
    (hy : ∀ y, op k R i f y ≠ 0 → y ∈ Y) : 2*3^k ≤ X.card * Y.card := by
  have h₁ : 0 < (3:ℕ)^k := by positivity
  have hr : (0:ℤ) < R := by omega
  let t := 2*(R:ℤ)^(i*k)
  let u := (R:ℤ)^(3*k+i)
  let S := Y.image (fun y => y+u)
  have hd : t * (R:ℤ)^k ∣ 2*u := by
    unfold t u
    rw [mul_assoc, ← pow_add]
    apply mul_dvd_mul_left
    apply pow_dvd_pow
    have hl := Nat.mul_le_mul_right k (show i+1 ≤ 3 by omega)
    rw [add_mul, one_mul] at hl
    omega
  have hs : ∀ y, cascade k R t (2*u) f y ≠ 0 → y ∈ S := by
    intro y h
    refine mem_image.mpr ⟨y-u,hy _ ?_,by omega⟩
    rw [op_cascade]
    change cascade k R t (2*u) f (y-u+u) ≠ 0
    rwa [sub_add_cancel]
  exact (hb k R t (2*u) hR (by unfold t; positivity) (by unfold u; positivity)
    hd X S f hn hx hs).trans (Nat.mul_le_mul_left _ card_image_le)

end GC02

namespace GC02

open Finset

private theorem step_residue (x y t M i j : ℤ) (R : ℕ)
    (ht : t ≠ 0) (hM : M = t * (R : ℤ) ∨ M = -(t * (R : ℤ)))
    (hxy : x % M = y % M) (hij : (x+t*i) % M = (y+t*j) % M)
    (h₁ : i < j + (R : ℤ)) (h₂ : j < i + (R : ℤ)) : i = j := by
  have hu : t*i ≡ t*j [ZMOD M] :=
    Int.ModEq.add_left_cancel (show x ≡ y [ZMOD M] from hxy) hij
  have hv : t*i ≡ t*j [ZMOD t * (R : ℤ)] := by
    rcases hM with hm | hm
    · rwa [hm] at hu
    · rw [hm] at hu
      exact Int.modEq_neg.mp hu
  have he := Int.modEq_iff_dvd.mp (Int.ModEq.mul_left_cancel' ht hv)
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

private theorem tri_side (h : ℤ → ℝ) (C : Finset ℤ) (x t M : ℤ) (R : ℕ)
    (ht : t ≠ 0) (hM : M = t * (R : ℤ) ∨ M = -(t * (R : ℤ)))
    (hR : 6 * C.card < R) (hx : h x ≠ 0)
    (hc : ∀ z, h z ≠ 0 → z % M ∈ C) :
    ∃ i : ℤ, 0 < i ∧ i ≤ 3*(C.card : ℤ) ∧ tri t h (x+t*i) ≠ 0 := by
  by_contra hno
  have hzero : ∀ i : ℤ, 0 < i → i ≤ 3*(C.card : ℤ) → tri t h (x+t*i) = 0 := by
    intro i hi hi'
    by_contra hg
    exact hno ⟨i, hi, hi', hg⟩
  have seq : ∀ j : ℕ, j ≤ C.card → h (x+t*(3*(j:ℤ))) ≠ 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using hx
    | succ j ih =>
      intro hj
      have ha := hzero (3*(j:ℤ)+1) (by omega) (by omega)
      have hb := hzero (3*(j:ℤ)+2) (by omega) (by omega)
      unfold tri at ha hb
      rw [show x+t*(3*(j:ℤ)+1)+t=x+t*(3*(j:ℤ)+2) by ring,
        show x+t*(3*(j:ℤ)+1)-t=x+t*(3*(j:ℤ)) by ring] at ha
      rw [show x+t*(3*(j:ℤ)+2)+t=x+t*(3*((j.succ:ℕ):ℤ)) by push_cast; ring,
        show x+t*(3*(j:ℤ)+2)-t=x+t*(3*(j:ℤ)+1) by ring] at hb
      intro hz
      apply ih (by omega)
      linarith only [ha, hb, hz]
  have hh : (range (C.card+1)).card ≤ C.card := by
    refine card_le_card_of_injOn (fun j : ℕ => (x+t*(3*(j:ℤ))) % M) ?_ ?_
    · intro j hj
      exact hc _ (seq j (Nat.le_of_lt_succ (mem_range.mp hj)))
    · intro i hi j hj hij
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have := step_residue x x t M (3*(i:ℤ)) (3*(j:ℤ)) R ht hM rfl hij
        (by omega) (by omega)
      omega
  rw [card_range] at hh
  omega

private theorem tri_middle (h : ℤ → ℝ) (C : Finset ℤ) (x t : ℤ) (R : ℕ)
    (ht : 0 < t) (hR : 6 * C.card < R) (hx : h x ≠ 0)
    (hc : ∀ z, h z ≠ 0 → z % (t*(R:ℤ)) ∈ C) (hsmall : C.card ≤ 1) :
    tri t h x ≠ 0 := by
  have nz : ∀ a : ℤ, a = 1 ∨ a = -1 → h (x+t*a) = 0 := by
    intro a ha
    by_contra hne
    have he := card_le_one.mp hsmall _ (hc _ hne) _ (hc x hx)
    have hpos := card_pos.mpr (show C.Nonempty from ⟨_, hc x hx⟩)
    have hh := step_residue x x t (t*(R:ℤ)) a 0 R ht.ne' (Or.inl rfl) rfl
      (by simpa only [mul_zero, add_zero] using he) (by omega) (by omega)
    omega
  have h1 := nz 1 (Or.inl rfl)
  have h2 := nz (-1) (Or.inr rfl)
  rw [mul_one] at h1
  rw [mul_neg_one, ← sub_eq_add_neg] at h2
  simpa [tri, h1, h2] using hx

theorem tri_neighborhood (h : ℤ → ℝ) (C H Y : Finset ℤ) (t c : ℤ) (R : ℕ)
    (ht : 0 < t) (hR : 6 * C.card < R)
    (hc : ∀ z, h z ≠ 0 → z % (t*(R:ℤ)) ∈ C)
    (hH : ∀ x ∈ H, h x ≠ 0 ∧ x % (t*(R:ℤ)) = c)
    (hy : ∀ z, tri t h z ≠ 0 → z ∈ Y) :
    3 * H.card ≤ C.card * Y.card := by
  classical
  let M := t*(R:ℤ)
  let B := fun x : ℤ => Y.filter fun z =>
      ∃ i : ℤ, -(3*(C.card:ℤ)) ≤ i ∧ i ≤ 3*(C.card:ℤ) ∧ z = x+t*i
  have hdis : (↑H : Set ℤ).PairwiseDisjoint B := by
    intro x hx y hy' hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_, i, hi, hi', he⟩ := mem_filter.mp hz
    obtain ⟨_, j, hj, hj', he'⟩ := mem_filter.mp hz'
    have hxy : x % M = y % M := (hH x hx).2.trans (hH y hy').2.symm
    have hej : x+t*i = y+t*j := he.symm.trans he'
    have hij := step_residue x y t M i j R ht.ne' (Or.inl rfl) hxy
      (congrArg (fun v => v % M) hej) (by omega) (by omega)
    subst j
    exact hne (add_right_cancel hej)
  have hsingle : ∀ x ∈ H, 3 ≤ C.card * (B x).card := by
    intro x hx
    have hx' := (hH x hx).1
    have hcpos := card_pos.mpr (show C.Nonempty from ⟨_, hc x hx'⟩)
    obtain ⟨i, hi, hi', hi₀⟩ := tri_side h C x t M R ht.ne' (Or.inl rfl) hR hx' hc
    obtain ⟨j, hj, hj', hj₀⟩ := tri_side h C x (-t) M R (by omega)
      (Or.inr (by simp only [M, neg_mul, neg_neg])) hR hx' hc
    have hj₁ : tri t h (x + -t*j) ≠ 0 := by
      intro he
      apply hj₀
      unfold tri at he ⊢
      rw [← sub_eq_add_neg, sub_neg_eq_add]
      linarith only [he]
    have hu : x+t*i ∈ B x :=
      mem_filter.mpr ⟨hy _ hi₀, i, by omega, hi', rfl⟩
    have hv : x + -t*j ∈ B x :=
      mem_filter.mpr ⟨hy _ hj₁, -j, by omega, by omega, by ring⟩
    have hi₁ : 0 < t*i := mul_pos ht hi
    have hj₂ : 0 < t*j := mul_pos ht hj
    have hleft : x + -t*j < x := by rw [neg_mul]; omega
    by_cases hsmall : C.card ≤ 1
    · have hx₀ := tri_middle h C x t R ht hR hx' hc hsmall
      have hB : x ∈ B x := mem_filter.mpr ⟨hy _ hx₀, 0, by omega, by omega, by ring⟩
      have hthree : 2 < (B x).card :=
        two_lt_card.mpr ⟨_, hv, _, hB, _, hu, by omega, by omega, by omega⟩
      exact le_trans (show 3 ≤ 1*3 by decide) (Nat.mul_le_mul hcpos hthree)
    · have htwo : 1 < (B x).card := one_lt_card.mpr ⟨_, hv, _, hu, by omega⟩
      exact le_trans (show 3 ≤ 2*2 by decide) (Nat.mul_le_mul (by omega) htwo)
  have hsub : H.biUnion B ⊆ Y := by
    intro z hz
    obtain ⟨x, _, h⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp h).1
  calc
    3 * H.card = ∑ _x ∈ H, (3 : ℕ) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ H, C.card * (B x).card := sum_le_sum hsingle
    _ = C.card * (H.biUnion B).card := by rw [card_biUnion hdis, Finset.mul_sum]
    _ ≤ C.card * Y.card := Nat.mul_le_mul_left _ (card_le_card hsub)

end GC02

namespace GC02
open Finset

private theorem cascade_limits (n R : ℕ) (t q : ℤ)
    (hR : 0 < R) (ht : 0 < t) (hq : 0 < q)
    (X : Finset ℤ) (f : ℤ → ℝ) (hn : X.Nonempty) (hx : ∀ z, f z ≠ 0 ↔ z ∈ X) :
    ∃ u v : ℤ, u < v ∧ cascade n R t q f u ≠ 0 ∧ cascade n R t q f v ≠ 0 ∧
      ∀ z, cascade n R t q f z ≠ 0 → u ≤ z ∧ z ≤ v := by
  induction n generalizing t with
  | zero =>
    let a := X.min' hn
    let b := X.max' hn
    have ha : a ∈ X := X.min'_mem hn
    have hb : b ∈ X := X.max'_mem hn
    have hab : a ≤ b := X.min'_le _ hb
    have hmem : ∀ z, f z ≠ 0 → a ≤ z ∧ z ≤ b := by
      intro z hz
      exact ⟨X.min'_le _ ((hx z).mp hz), X.le_max' _ ((hx z).mp hz)⟩
    have h₁ : f (a-q) = 0 := by
      by_contra h
      have := hmem _ h
      omega
    have h₂ : f (b+q) = 0 := by
      by_contra h
      have := hmem _ h
      omega
    refine ⟨a, b+q, by omega, ?_, ?_, ?_⟩
    · simpa only [cascade, h₁, add_zero] using (hx a).mpr ha
    · simpa only [cascade, h₂, add_sub_cancel_right, zero_add] using (hx b).mpr hb
    · intro z hz
      by_cases h : f z = 0
      · have h' : f (z-q) ≠ 0 := by simpa only [cascade, h, zero_add] using hz
        have := hmem _ h'
        omega
      · have := hmem _ h
        omega
  | succ n ih =>
    have ht' : 0 < t * (R:ℤ) := mul_pos ht (by omega)
    obtain ⟨a,b,hab,ha,hb,hmem⟩ := ih _ ht'
    let g := cascade n R (t*R) q f
    have hout : ∀ z, z < a ∨ b < z → g z = 0 := by
      intro z hz
      by_contra hnz
      have := hmem _ hnz
      omega
    refine ⟨a-t, b+t, by omega, ?_, ?_, ?_⟩
    · change tri t g (a-t) ≠ 0
      rw [tri, sub_add_cancel, hout (a-t) (by omega), hout (a-t-t) (by omega),
        sub_zero, add_zero]
      exact ha
    · change tri t g (b+t) ≠ 0
      rw [tri, add_sub_cancel_right, hout (b+t+t) (by omega), hout (b+t) (by omega),
        sub_zero, zero_add]
      exact hb
    · intro z hz
      change tri t g z ≠ 0 at hz
      by_contra hnz
      apply hz
      rw [tri, hout (z+t) (by omega), hout z (by omega), hout (z-t) (by omega),
        sub_zero, add_zero]

private theorem cascade_congr (n R : ℕ) (M t q : ℤ)
    (ht : M ∣ t) (hq : M ∣ q) (f g : ℤ → ℝ) (z : ℤ)
    (he : ∀ x : ℤ, x % M = z % M → f x = g x) :
    cascade n R t q f z = cascade n R t q g z := by
  induction n generalizing t z with
  | zero =>
    have hs : z-q ≡ z [ZMOD M] := by
      rw [Int.modEq_iff_dvd, sub_sub_cancel]
      exact hq
    rw [cascade, cascade, he z rfl, he (z-q) hs]
  | succ n ih =>
    have hplus : z+t ≡ z [ZMOD M] := Int.add_modEq_left_iff.mpr ht
    have hminus : z-t ≡ z [ZMOD M] := by
      rw [Int.modEq_iff_dvd, sub_sub_cancel]
      exact ht
    have htr : M ∣ t * (R:ℤ) := dvd_mul_of_dvd_left ht _
    rw [cascade, cascade, tri, tri, ih _ htr z he,
      ih _ htr (z+t) (fun x h => he x (h.trans hplus)),
      ih _ htr (z-t) (fun x h => he x (h.trans hminus))]

private theorem cascade_origin (n R : ℕ) (M t q : ℤ)
    (ht : M ∣ t) (hq : M ∣ q) (f : ℤ → ℝ) (z : ℤ)
    (hz : cascade n R t q f z ≠ 0) :
    ∃ x, f x ≠ 0 ∧ x % M = z % M := by
  by_contra hn
  have he : ∀ x : ℤ, x % M = z % M → f x = (fun _ => (0 : ℝ)) x := by
    intro x hx
    by_contra h
    exact hn ⟨x,h,hx⟩
  apply hz
  rw [cascade_congr n R M t q ht hq f _ z he]
  clear hz hn he ht
  induction n generalizing t z with
  | zero => rw [cascade, add_zero]
  | succ n ih =>
    rw [cascade, tri, ih, ih, ih, sub_zero, add_zero]

private theorem cascade_two (n R : ℕ) (t q : ℤ)
    (hR : 0 < R) (ht : 0 < t) (hq : 0 < q)
    (X Y : Finset ℤ) (f : ℤ → ℝ) (hn : X.Nonempty)
    (hx : ∀ z, f z ≠ 0 ↔ z ∈ X)
    (hy : ∀ y, cascade n R t q f y ≠ 0 → y ∈ Y) : 2 ≤ Y.card := by
  obtain ⟨u,v,huv,hu,hv,_⟩ := cascade_limits n R t q hR ht hq X f hn hx
  exact one_lt_card.mpr ⟨_, hy _ hu, _, hy _ hv, huv.ne⟩

private theorem cascade_exact (k R : ℕ) (t q : ℤ)
    (hR : 200 * 3^k ≤ R) (ht : 0 < t) (hq : 0 < q)
    (hd : t * (R : ℤ)^k ∣ q)
    (X Y : Finset ℤ) (f : ℤ → ℝ)
    (hn : X.Nonempty)
    (hx : ∀ z, f z ≠ 0 ↔ z ∈ X)
    (hy : ∀ y, cascade k R t q f y ≠ 0 → y ∈ Y) :
    2 * 3^k ≤ X.card * Y.card := by
  induction k generalizing t X Y f with
  | zero =>
    have hR' : 0 < R := by rw [pow_zero] at hR; omega
    have hh := cascade_two 0 R t q hR' ht hq X Y f hn hx hy
    exact le_trans (show 2 * 3^0 ≤ 1*2 by decide) (Nat.mul_le_mul (card_pos.mpr hn) hh)
  | succ k ih =>
    have h₃ : 0 < 3^k := Nat.pow_pos (by decide)
    have hR' : 200 * 3^k ≤ R := by rw [pow_succ] at hR; omega
    have hR₀ : 0 < R := by omega
    by_cases large : 2 * 3^(k+1) ≤ X.card
    · have hh := cascade_two (k+1) R t q hR₀ ht hq X Y f hn hx hy
      have hl := Nat.mul_le_mul_left X.card (show 1 ≤ Y.card by omega)
      rw [mul_one] at hl
      exact large.trans hl
    let M := t * (R : ℤ)
    have hM : 0 < M := mul_pos ht (by omega)
    have hd' : M * (R : ℤ)^k ∣ q := by
      unfold M
      rwa [pow_succ', ← mul_assoc] at hd
    have hdM : M ∣ q := dvd_trans (dvd_mul_right _ _) hd'
    let C := X.image (fun x => x % M)
    let layer := fun c : ℤ => X.filter fun x => x % M = c
    have hC : C.Nonempty := image_nonempty.mpr hn
    have hC' : C.card ≤ X.card := card_image_le
    have hR₁ : 6 * C.card < R := by omega
    obtain ⟨c, hc, hmin⟩ := exists_min_image C (fun a => (layer a).card) hC
    have hcard : (layer c).card * C.card ≤ X.card := by
      calc
        _ = ∑ _a ∈ C, (layer c).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ C, (layer a).card := sum_le_sum hmin
        _ = (X.filter fun x => x % M ∈ C).card :=
          sum_card_fiberwise_eq_card_filter X C (fun x => x % M)
        _ ≤ _ := card_filter_le _ _
    obtain ⟨x, hx₀, hxc⟩ := mem_image.mp hc
    have hn' : (layer c).Nonempty := ⟨x, mem_filter.mpr ⟨hx₀,hxc⟩⟩
    let g := fun x : ℤ => if x % M = c then f x else 0
    have hg : ∀ z, g z ≠ 0 ↔ z ∈ layer c := by
      intro z
      by_cases h : z % M = c
      · simp [g, layer, h, hx]
      · simp [g, layer, h]
    obtain ⟨u,v,_,_,_,hlen⟩ := cascade_limits k R M q hR₀ hM hq (layer c) g hn' hg
    let I := (range ((v-u).toNat+1)).image fun i : ℕ => u + (i:ℤ)
    let H := I.filter fun z => cascade k R M q g z ≠ 0
    have hH : ∀ z, cascade k R M q g z ≠ 0 → z ∈ H := by
      intro z hz
      have h := hlen z hz
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(z-u).toNat, mem_range.mpr ?_, ?_⟩, hz⟩ <;> omega
    have hrec := ih M hR' hM hd' (layer c) H g hn' hg hH
    have hsup : ∀ z, cascade k R M q f z ≠ 0 → z % M ∈ C := by
      intro z hz
      obtain ⟨a,ha,he⟩ := cascade_origin k R M M q (dvd_refl _) hdM f z hz
      exact mem_image.mpr ⟨a, (hx _).mp ha, he⟩
    have hgood : ∀ z ∈ H, cascade k R M q f z ≠ 0 ∧ z % M = c := by
      intro z hz
      have h₁ := (mem_filter.mp hz).2
      obtain ⟨a,ha,he⟩ := cascade_origin k R M M q (dvd_refl _) hdM g z h₁
      have hzc : z % M = c := he.symm.trans (mem_filter.mp ((hg _).mp ha)).2
      refine ⟨?_, hzc⟩
      have heq : ∀ b : ℤ, b % M = z % M → f b = g b := by
        intro b hb
        exact (ite_eq_left (hb.trans hzc)).symm
      rw [cascade_congr k R M M q (dvd_refl _) hdM f g z heq]
      exact h₁
    have hnbr := tri_neighborhood (cascade k R M q f) C H Y t c R ht hR₁ hsup hgood
      (fun z hz => hy z (by rw [cascade]; exact hz))
    calc
      2 * 3^(k+1) = 3*(2*3^k) := by ring
      _ ≤ 3*((layer c).card * H.card) := Nat.mul_le_mul_left _ hrec
      _ = (layer c).card * (3 * H.card) := by ring
      _ ≤ (layer c).card * (C.card * Y.card) := Nat.mul_le_mul_left _ hnbr
      _ = ((layer c).card * C.card) * Y.card := (mul_assoc _ _ _).symm
      _ ≤ X.card * Y.card := Nat.mul_le_mul_right _ hcard

theorem cascade_bound (k R : ℕ) (t q : ℤ)
    (hR : 200 * 3^k ≤ R) (ht : 0 < t) (hq : 0 < q)
    (hd : t * (R : ℤ)^k ∣ q)
    (X Y : Finset ℤ) (f : ℤ → ℝ)
    (hn : ∃ x, f x ≠ 0)
    (hx : ∀ x, f x ≠ 0 → x ∈ X)
    (hy : ∀ y, cascade k R t q f y ≠ 0 → y ∈ Y) :
    2 * 3^k ≤ X.card * Y.card := by
  obtain ⟨x,h₀⟩ := hn
  let X' := X.filter fun z => f z ≠ 0
  have hn' : X'.Nonempty := ⟨x, mem_filter.mpr ⟨hx x h₀,h₀⟩⟩
  have hx' : ∀ z, f z ≠ 0 ↔ z ∈ X' := fun z =>
    ⟨fun h => mem_filter.mpr ⟨hx z h,h⟩, fun h => (mem_filter.mp h).2⟩
  exact (cascade_exact k R t q hR ht hq hd X' Y f hn' hx' hy).trans
    (Nat.mul_le_mul_right _ (card_filter_le _ _))

end GC02

namespace GC02

theorem uncertainty (k R i : ℕ) (hR : 200*3^k ≤ R) (hi : i < 3) (X Y : Finset ℤ)
    (f : ℤ → ℝ) (hn : ∃ x, f x ≠ 0) (hx : ∀ x, f x ≠ 0 → x ∈ X)
    (hy : ∀ y, op k R i f y ≠ 0 → y ∈ Y) : 2*3^k ≤ X.card * Y.card :=
  uncertainty_of_cascade cascade_bound k R i hR hi X Y f hn hx hy

end GC02

namespace GC02
open Finset

private theorem shifted_quot (P R : ℤ) (hP : 0 < P) (S : Finset ℤ)
    (hS : 12 * ((S.card : ℤ) + 1) + 6 ≤ R) :
    ∃ H : ℤ → ℤ, ∀ x ∈ S, ∀ u v : ℤ, P * R ∣ v → |u-v| ≤ 4*P →
      H (x+u) = H x + v := by
  let Q := P * R
  have hQ : 0 < Q := mul_pos hP (by omega)
  let bad := fun x : ℤ => (Q - x % Q + 4*P) / (12*P)
  have hcard : (S.image bad).card < (Icc (1:ℤ) (S.card + 1)).card := by
    rw [Int.card_Icc]
    have := card_image_le (s := S) (f := bad)
    omega
  obtain ⟨t, ht, hbad⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  let c := 12*P*t
  have hc₁ : 12*P ≤ c := by unfold c; nlinarith
  have hc₂ : c + 6*P ≤ Q := by
    have h := mul_le_mul_of_nonneg_left (show 12*t+6 ≤ R by omega) hP.le
    unfold Q c
    linarith
  refine ⟨fun y => Q * ((y+c)/Q), ?_⟩
  intro x hx u v hv hd
  have hx₀ := Int.emod_nonneg x hQ.ne'
  have hx₁ := Int.emod_lt_of_pos x hQ
  have away : x % Q + c + 4*P < Q ∨ Q + 4*P ≤ x % Q + c := by
    by_contra h
    apply hbad
    apply mem_image.mpr
    refine ⟨x, hx, ?_⟩
    unfold bad
    exact ((Int.ediv_emod_unique (a := Q - x % Q + 4*P) (q := t)
      (r := Q - x % Q + 4*P - c) (show 0 < 12*P by omega)).mpr
      ⟨by unfold c; omega, by omega, by omega⟩).1
  obtain ⟨q, hq⟩ : ∃ q : ℤ, 4*P ≤ x+c-Q*q ∧ x+c-Q*q+4*P < Q := by
    have h := Int.emod_add_mul_ediv x Q
    rcases away with h | h
    · exact ⟨x/Q, by omega, by omega⟩
    · exact ⟨x/Q+1, by rw [mul_add, mul_one]; omega, by rw [mul_add, mul_one]; omega⟩
  obtain ⟨l,hl⟩ := hv
  change v = Q*l at hl
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have h₁ : (x+c)/Q = q :=
    ((Int.ediv_emod_unique (r := x+c-Q*q) hQ).mpr ⟨by omega, by omega, by omega⟩).1
  have h₂ : (x+u+c)/Q = q+l := by
    refine ((Int.ediv_emod_unique (r := x+c-Q*q+(u-v)) hQ).mpr ?_).1
    rw [mul_add]
    omega
  dsimp only
  rw [h₁,h₂,mul_add,hl]

private def idxPos (k i : ℕ) : Option (Fin k) → ℕ
  | none => 3*k+i
  | some l => i*k+l.val

private def coeff {k : ℕ} (a : Idx k) : Option (Fin k) → ℤ
  | none => if a.2 then 1 else -1
  | some l => (((a.1 l).val:ℤ)-1)*2

private theorem coeff_bound {k : ℕ} (a : Idx k) (z : Option (Fin k)) :
    |coeff a z| ≤ 2 := by
  cases z with
  | none => rw [coeff]; split <;> norm_num
  | some l =>
    have := (a.1 l).isLt
    rw [coeff,abs_le]
    omega

private theorem digit_repr (k R i : ℕ) (a : Idx k) :
    off k R i a = ∑ z : Option (Fin k), coeff a z * (R:ℤ) ^ idxPos k i z := by
  rw [Fintype.sum_option,add_comm]
  simp only [coeff,idxPos,off]
  split <;> simp

private theorem idxPos_unique {k i j : ℕ} (hi : i < 3) (hj : j < 3)
    (x y : Option (Fin k)) (h : idxPos k i x = idxPos k j y) :
    i = j ∧ x = y := by
  have h₁ := Nat.mul_le_mul_right k hi
  have h₂ := Nat.mul_le_mul_right k hj
  rw [Nat.succ_mul] at h₁ h₂
  cases x <;> cases y <;> simp only [idxPos] at h
  · exact ⟨by omega,rfl⟩
  · omega
  · omega
  · rcases lt_trichotomy i j with hlt|heq|hgt
    · have := Nat.mul_le_mul_right k hlt
      rw [Nat.succ_mul] at this
      omega
    · subst j
      exact ⟨rfl,congrArg some (Fin.ext (by omega))⟩
    · have := Nat.mul_le_mul_right k hgt
      rw [Nat.succ_mul] at this
      omega

private theorem geom_digit (R : ℕ) (hR : 2 ≤ (R:ℤ)) (t : ℕ) :
    (∑ n ∈ range (t+1), 2*(R:ℤ)^n) ≤ 4*(R:ℤ)^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ,pow_succ]
    have hc := mul_le_mul_of_nonneg_left hR (show 0 ≤ (R:ℤ)^t by positivity)
    linarith

private def high {k : ℕ} (R i : ℕ) (a : Idx k) (t : ℕ) :=
  ∑ z : Option (Fin k), if t ≤ idxPos k i z then coeff a z * (R:ℤ)^idxPos k i z else 0

private theorem high_dvd {k : ℕ} (R i : ℕ) (a : Idx k) (t : ℕ) :
    (R:ℤ)^t ∣ high R i a t := by
  unfold high
  apply Finset.dvd_sum
  intro z _
  split
  · next h => exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
  · exact dvd_zero _

private theorem low_bound {k R i : ℕ} (hR : 2 ≤ (R:ℤ)) (hi : i < 3)
    (a : Idx k) (t : ℕ) : |off k R i a - high R i a (t+1)| ≤ 4*(R:ℤ)^t := by
  let L := univ.filter fun z => idxPos k i z < t+1
  have hsub : L.image (idxPos k i) ⊆ range (t+1) := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (mem_filter.mp hz).2
  have inj : Set.InjOn (idxPos k i) (L : Set (Option (Fin k))) :=
    fun x _ y _ h => (idxPos_unique hi hi x y h).2
  have hsum : off k R i a - high R i a (t+1) =
      ∑ z ∈ L, coeff a z * (R:ℤ)^idxPos k i z := by
    rw [digit_repr, high, ← sum_sub_distrib]
    unfold L
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : t+1 ≤ idxPos k i z
    · simp only [h, not_lt.mpr h, ite_true, ite_false, sub_self]
    · simp only [h, lt_of_not_ge h, ite_true, ite_false, sub_zero]
  rw [hsum]
  calc
    _ ≤ ∑ z ∈ L, |coeff a z * (R:ℤ)^idxPos k i z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ L.image (idxPos k i), 2*(R:ℤ)^n := by
      rw [sum_image inj]
      refine sum_le_sum fun z _ => ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (R:ℤ)^idxPos k i z by positivity)]
      exact mul_le_mul_of_nonneg_right (coeff_bound a z) (by positivity)
    _ ≤ ∑ n ∈ range (t+1), 2*(R:ℤ)^n :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := geom_digit R hR t

private theorem high_steps {k R : ℕ} (hk : 0 < k) (hR : 200*3^k ≤ R) (S : Finset ℤ)
    (hs : S.card < 4*3^k) (t : ℕ) :
    ∃ H : ℤ → ℤ, ∀ x ∈ S, ∀ i < 3, ∀ a : Idx k,
      H (x + off k R i a) = H x + high R i a t := by
  have hp : 3 ≤ (3:ℕ)^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 3 by decide) hk
  have hR' : 2 ≤ (R:ℤ) := by omega
  cases t with
  | zero =>
    refine ⟨id, fun x _ i _ a => ?_⟩
    simp only [id_eq, digit_repr, high, Nat.zero_le, ite_true]
  | succ t =>
    have hp' : 0 < (R:ℤ)^t := pow_pos (by omega) _
    obtain ⟨H, hh⟩ := shifted_quot _ (R:ℤ) hp' S (by omega)
    refine ⟨H,fun x hx i hi a => hh x hx _ _ ?_ (low_bound hR' hi a t)⟩
    rw [← pow_succ]
    exact high_dvd _ _ _ _

private theorem high_diff {k : ℕ} (R i : ℕ) (a : Idx k) (t : ℕ) :
    high R i a t - high R i a (t+1) =
      ∑ z : Option (Fin k), if idxPos k i z = t then coeff a z * (R:ℤ)^idxPos k i z else 0 := by
  unfold high
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> omega

private theorem digit_step {k R i : ℕ} (hk : 0 < k) (hR : 200*3^k ≤ R) (hi : i < 3)
    (S : Finset ℤ) (hs : S.card < 4*3^k) (z : Option (Fin k)) :
    ∃ H : ℤ → ℤ, ∀ x ∈ S, ∀ j < 3, ∀ a : Idx k,
      H (x + off k R j a) = H x +
        if j = i then coeff a z * (R:ℤ)^idxPos k i z else 0 := by
  obtain ⟨f, hf⟩ := high_steps hk hR S hs (idxPos k i z)
  obtain ⟨g, hg⟩ := high_steps hk hR S hs (idxPos k i z + 1)
  refine ⟨fun x => f x - g x, ?_⟩
  intro x hx j hj a
  dsimp only
  rw [hf x hx j hj a,hg x hx j hj a,add_sub_add_comm,high_diff]
  apply congrArg (f x - g x + ·)
  by_cases hji : j = i
  · subst j
    rw [sum_eq_single_of_mem z (mem_univ _),ite_eq_left rfl,ite_eq_left rfl]
    intro y _ hne
    exact ite_eq_right fun h => hne (idxPos_unique hi hi y z h).2
  · rw [ite_eq_right hji]
    refine sum_eq_zero fun y _ => ?_
    exact ite_eq_right fun h => hji (idxPos_unique hj hi y z h).1

theorem split_off (k R i j : ℕ) (hk : 0 < k) (hR : 200*3^k ≤ R) (hi : i < 3)
    (hj : j < 3) (hne : i ≠ j) (S : Finset ℤ) (hs : S.card < 4*3^k) :
    ∃ ρ : ℤ → ℤ, (∀ x ∈ S, ∀ a : Idx k, ρ (x + off k R i a) = ρ x + off k R i a) ∧
      (∀ x ∈ S, ∀ a : Idx k, ρ (x + off k R j a) = ρ x) := by
  let f := fun z => Classical.choose (digit_step hk hR hi S hs z)
  have step (z : Option (Fin k)) (x : ℤ) (hx : x ∈ S) (l : ℕ) (hl : l < 3) (a : Idx k) :
      f z (x + off k R l a) = f z x +
        if l = i then coeff a z * (R:ℤ)^idxPos k i z else 0 :=
    Classical.choose_spec (digit_step hk hR hi S hs z) x hx l hl a
  refine ⟨fun x => ∑ z : Option (Fin k), f z x, ?_, ?_⟩
  · intro x hx a
    dsimp only
    conv_rhs => rw [digit_repr, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by rw [step z x hx i hi, ite_eq_left rfl]
  · intro x hx a
    exact sum_congr rfl fun z _ => by rw [step z x hx j hj, ite_eq_right hne.symm, add_zero]

theorem off_injective (k R i : ℕ) (hk : 0 < k) (hR : 200*3^k ≤ R) (hi : i < 3) :
    Function.Injective (off k R i) := by
  intro a b hab
  have hp : 3 ≤ (3:ℕ)^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 3 by decide) hk
  have hp' : (R:ℤ) ≠ 0 := by omega
  have eq (z : Option (Fin k)) : coeff a z = coeff b z := by
    obtain ⟨H,hH⟩ := digit_step hk hR hi {0} (by rw [card_singleton];omega) z
    have ha := hH 0 (mem_singleton_self _) i hi a
    have hb := hH 0 (mem_singleton_self _) i hi b
    rw [hab,hb,ite_eq_left rfl,ite_eq_left rfl] at ha
    exact mul_right_cancel₀ (pow_ne_zero _ hp') (add_left_cancel ha).symm
  refine Prod.ext ?_ ?_
  · funext l
    have h := eq (some l)
    simp only [coeff] at h
    exact Fin.ext (by omega)
  · have h := eq none
    cases ha : a.2 <;> cases hb : b.2 <;> simp [coeff,ha,hb] at h ⊢

end GC02

namespace GC02
open Finset
noncomputable def row (ρ : ℤ → ℤ) (f : ℤ →₀ ℝ) (a y : ℤ) : ℝ :=
  if ρ (a+y) = a then f (a+y) else 0

noncomputable def rows (k R j : ℕ) (N : Finset ℤ) : Submodule ℝ (ℤ → ℝ) := by
  refine Submodule.ofLinearComb
    {g | ∃ f : ℤ → ℝ, (∀ x, f x ≠ 0 → x ∈ N) ∧ op k R j f = g} ?_ ?_
  · exact ⟨op k R j (fun _ => 0), fun _ => 0, by simp, rfl⟩
  · rintro f ⟨u,hu,rfl⟩ g ⟨v,hv,rfl⟩ a b
    refine ⟨fun x => a * u x + b * v x,?_,?_⟩
    · intro x hx
      by_contra h
      have hu' := not_not.mp (mt (hu x) h)
      have hv' := not_not.mp (mt (hv x) h)
      exact hx (by simp [hu',hv'])
    · funext y
      simp only [op, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
        mul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
        (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem row_eq (k R i j : ℕ) (f g : ℤ →₀ ℝ) (ρ : ℤ → ℤ)
    (hi : ∀ x ∈ f.support, ∀ b : Idx k, ρ (x + off k R i b) = ρ x + off k R i b)
    (hj : ∀ x ∈ g.support, ∀ b : Idx k, ρ (x + off k R j b) = ρ x)
    (hop : ∀ z, op k R i f z = op k R j g z) (a : ℤ) :
    (∑ b : Idx k, wt k b • row ρ f (a - off k R i b)) = op k R j (row ρ g a) := by
  funext y
  rw [Finset.sum_apply]
  trans if ρ (a+y) = a then op k R i f (a+y) else 0
  · have hs : (if ρ (a+y) = a then op k R i f (a+y) else 0) =
        ∑ b : Idx k, if ρ (a+y) = a then wt k b * f (a+y-off k R i b) else 0 := by
      rw [Finset.sum_ite_irrel,Finset.sum_const_zero]
      rfl
    rw [hs]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul,row,sub_add_eq_add_sub]
    by_cases h : f (a+y-off k R i b) = 0
    · simp [h]
    have he := hi _ (Finsupp.mem_support_iff.mpr h) b
    rw [sub_add_cancel] at he
    simp only [mul_ite,mul_zero,he,eq_sub_iff_add_eq]
  · rw [hop]
    have hs : (if ρ (a+y) = a then op k R j g (a+y) else 0) =
        ∑ b : Idx k, if ρ (a+y) = a then wt k b * g (a+y-off k R j b) else 0 := by
      rw [Finset.sum_ite_irrel,Finset.sum_const_zero]
      rfl
    rw [hs,op]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold row
    rw [← add_sub_assoc]
    by_cases h : g (a + y - off k R j b) = 0
    · simp [h]
    have he := hj _ (Finsupp.mem_support_iff.mpr h) b
    rw [sub_add_cancel] at he
    rw [he, mul_ite, mul_zero]

end GC02

namespace GC02
open Finset

theorem elim_row (k R i j : ℕ) (hk : 0 < k) (hR : 200*3^k ≤ R) (hib : i < 3)
    (f g : ℤ →₀ ℝ) (ρ : ℤ → ℤ)
    (hi : ∀ x ∈ f.support, ∀ b : Idx k, ρ (x + off k R i b) = ρ x + off k R i b)
    (hj : ∀ x ∈ g.support, ∀ b : Idx k, ρ (x + off k R j b) = ρ x)
    (hop : ∀ z, op k R i f z = op k R j g z) :
    ∀ a, row ρ f a ∈ rows k R j (g.support.image (fun x => x - ρ x)) := by
  classical
  let V := rows k R j (g.support.image (fun x => x - ρ x))
  have hg : ∀ a, op k R j (row ρ g a) ∈ V := by
    intro a
    refine ⟨row ρ g a, ?_, rfl⟩
    intro y hy
    unfold row at hy
    split at hy
    next h => exact mem_image.mpr ⟨a+y,Finsupp.mem_support_iff.mpr hy,by rw [h];omega⟩
    next => contradiction
  let S := (f.support.image ρ).filter fun a => row ρ f a ∉ V
  have bad (a : ℤ) (ha : row ρ f a ∉ V) : a ∈ S := by
    refine mem_filter.mpr ⟨?_,ha⟩
    by_contra h
    apply ha
    suffices row ρ f a = 0 by rw [this]; exact V.zero_mem
    funext y
    simp only [row, Pi.zero_apply]
    split
    next e =>
      by_contra hn
      exact h (mem_image.mpr ⟨a+y,Finsupp.mem_support_iff.mpr hn,e⟩)
    next => rfl
  intro x
  by_contra hx
  have ne : S.Nonempty := ⟨x,bad x hx⟩
  let a := S.max' ne
  have ha : row ρ f a ∉ V := (mem_filter.mp (S.max'_mem ne)).2
  obtain ⟨b,hb,hmax⟩ := extreme k R i hk hR hib
  let z := a + off k R i b
  let H : Idx k → (ℤ → ℝ) := fun t => wt k t • row ρ f (z - off k R i t)
  have hs : ∑ t, H t ∈ V := by
    dsimp only [H]
    rw [row_eq k R i j f g ρ hi hj hop z]
    exact hg z
  have hr : ∑ t ∈ univ.erase b, H t ∈ V := by
    apply V.sum_mem
    intro t ht
    apply V.smul_mem
    by_contra ht'
    have hh : z - off k R i t ≤ a := S.le_max' _ (bad _ ht')
    have := hmax t (mem_erase.mp ht).1
    dsimp only [z] at hh
    omega
  rw [← add_sum_erase univ H (mem_univ b)] at hs
  have h := V.sub_mem hs hr
  rw [add_sub_cancel_right] at h
  apply ha
  apply (V.smul_mem_iff hb).mp
  simpa only [H,z,add_sub_cancel_right] using h

end GC02

namespace GC02
open Finset
theorem projection
    (unc : ∀ (k R i : ℕ), 200*3^k ≤ R → i < 3 → ∀ (X Y : Finset ℤ) (f : ℤ → ℝ),
      (∃ x, f x ≠ 0) → (∀ x, f x ≠ 0 → x ∈ X) → (∀ y, op k R i f y ≠ 0 → y ∈ Y) →
      2*3^k ≤ X.card * Y.card)
    (k R i j : ℕ) (hk : 0 < k) (hR : 200*3^k ≤ R) (hib : i < 3) (hjb : j < 3)
    (f g : ℤ →₀ ℝ) (ρ : ℤ → ℤ)
    (hi : ∀ x ∈ f.support, ∀ b : Idx k, ρ (x + off k R i b) = ρ x + off k R i b)
    (hj : ∀ x ∈ g.support, ∀ b : Idx k, ρ (x + off k R j b) = ρ x)
    (hop : ∀ z, op k R i f z = op k R j g z) :
    (f.support.image ρ).card * (2*3^k) ≤ (g.support.image (fun x => x - ρ x)).card * f.support.card := by
  let X := g.support.image (fun x => x - ρ x)
  let A := f.support.image ρ
  let F := fun a => f.support.filter fun x => ρ x = a
  have hf : ∑ a ∈ A, (F a).card = f.support.card := by
    dsimp only [F,A]
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    exact fun _ h => mem_image_of_mem _ h
  calc
    _ = ∑ _ ∈ A, 2*3^k := by simp [A]
    _ ≤ ∑ a ∈ A, X.card * (F a).card := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨u,hu,he⟩ := elim_row k R i j hk hR hib f g ρ hi hj hop a
      let Y := (F a).image (fun x => x - a)
      have hn : ∃ t, u t ≠ 0 := by
        obtain ⟨t,ht,et⟩ := mem_image.mp ha
        have hz : row ρ f a (t-a) ≠ 0 := by
          rw [row,add_sub_cancel,ite_eq_left et]
          exact Finsupp.mem_support_iff.mp ht
        by_contra! H
        rw [← he] at hz
        exact hz (by simp [op,H])
      have hy : ∀ y, op k R j u y ≠ 0 → y ∈ Y := by
        intro y h
        rw [he] at h
        unfold row at h
        split at h
        next he' =>
          exact mem_image.mpr ⟨a+y,mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,he'⟩,by omega⟩
        next => contradiction
      exact (unc k R j hR hjb X Y u hn hu hy).trans (Nat.mul_le_mul_left _ card_image_le)
    _ = _ := by rw [← Finset.mul_sum,hf]
end GC02

namespace GC02
open Finset

private theorem combine_card (M N F G C : ℕ) (hM : 0 < M) (hN : 0 < N)
    (h₁ : M*C ≤ N*F) (h₂ : N*C ≤ M*G) : 2*C ≤ F+G := by
  have prod : C*C ≤ F*G := by
    apply (mul_le_mul_iff_right₀ (Nat.mul_pos hM hN)).mp
    calc
      _ = (M*C)*(N*C) := by ring
      _ ≤ (N*F)*(M*G) := Nat.mul_le_mul h₁ h₂
      _ = _ := by ring
  have prod' : (C:ℤ)*C ≤ (F:ℤ)*G := by exact_mod_cast prod
  have h : 2*(C:ℤ) ≤ (F:ℤ)+G := by
    nlinarith [sq_nonneg ((F:ℤ)-G), Int.natCast_nonneg F, Int.natCast_nonneg G, Int.natCast_nonneg C]
  exact_mod_cast h

theorem complete
    (H : ∀ (k R i j : ℕ), 0 < k → 200*3^k ≤ R → i < 3 → j < 3 →
      ∀ (f g : ℤ →₀ ℝ) (ρ : ℤ → ℤ),
        (∀ x ∈ f.support, ∀ b : Idx k, ρ (x + off k R i b) = ρ x + off k R i b) →
        (∀ x ∈ g.support, ∀ b : Idx k, ρ (x + off k R j b) = ρ x) →
        (∀ z, op k R i f z = op k R j g z) →
        (f.support.image ρ).card * (2*3^k) ≤
          (g.support.image (fun x => x - ρ x)).card * f.support.card) :
(open scoped Classical in
∀ k R : ℕ, 0 < k → 200 * 3^k ≤ R →
let h := fun (i : ℕ) (g : ℤ →₀ ℝ) (z : ℤ) =>
 ∑ a : Fin k → Fin 3,
   let d := ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)
   let q := (R:ℤ)^(3*k+i)
   (∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1) * (g (z-d-q) + g (z-d+q))
∀ i j : ℕ, i < 3 → j < 3 → i ≠ j →
∀ b : ℕ, (∃ f g : ℤ →₀ ℝ, f ≠ 0 ∧ g ≠ 0 ∧ f.support.card + g.support.card ≤ b ∧
 ∀ z : ℤ, h i f z = h j g z) ↔ 4*3^k ≤ b) := by
  intro k R hk hR h i j hi hj hij b
  constructor
  · rintro ⟨f,g,hf,hg,hb,he⟩
    by_contra hsmall
    have hs : (f.support ∪ g.support).card < 4*3^k :=
      (card_union_le _ _).trans_lt (by omega)
    obtain ⟨ρ, hρ, hρ'⟩ := split_off k R i j hk hR hi hj hij _ hs
    have h₁ (x : ℤ) (hx : x ∈ f.support) (a : Idx k) :
        ρ (x + off k R i a) = ρ x + off k R i a :=
      hρ x (mem_union.mpr (.inl hx)) a
    have h₂ (x : ℤ) (hx : x ∈ g.support) (a : Idx k) :
        ρ (x + off k R j a) = ρ x :=
      hρ' x (mem_union.mpr (.inr hx)) a
    have hop (z : ℤ) : op k R i f z = op k R j g z := by
      rw [expand,expand]
      exact he z
    let σ : ℤ → ℤ := fun x => x - ρ x
    have hfg := H k R i j hk hR hi hj f g ρ h₁ h₂ hop
    have hgf := H k R j i hk hR hj hi g f σ
      (by intro x hx a; unfold σ; rw [h₂ x hx]; omega)
      (by intro x hx a; unfold σ; rw [h₁ x hx]; omega)
      (fun z => (hop z).symm)
    have undo : (fun x => x - σ x) = ρ := by funext x; unfold σ; omega
    rw [undo] at hgf
    have hf' := card_pos.mpr ((Finsupp.support_nonempty_iff.mpr hf).image ρ)
    have hg' := card_pos.mpr ((Finsupp.support_nonempty_iff.mpr hg).image σ)
    have := combine_card _ _ _ _ _ hf' hg' hfg hgf
    omega
  · intro hb
    obtain ⟨f,g,hf,hg,hc,he⟩ := upper k R i j hk hR hi hj
    refine ⟨f,g,hf,hg,hc.trans hb,?_⟩
    intro z
    have hz := he z
    rw [expand,expand] at hz
    exact hz

end GC02

theorem Conjectures.TriangleLogSaving.Gc02 : (open scoped Classical in
∀ k R : ℕ, 0 < k → 200 * 3^k ≤ R →
let h := fun (i : ℕ) (g : ℤ →₀ ℝ) (z : ℤ) =>
 ∑ a : Fin k → Fin 3,
   let d := ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)
   let q := (R:ℤ)^(3*k+i)
   (∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1) * (g (z-d-q) + g (z-d+q))
∀ i j : ℕ, i < 3 → j < 3 → i ≠ j →
∀ b : ℕ, (∃ f g : ℤ →₀ ℝ, f ≠ 0 ∧ g ≠ 0 ∧ f.support.card + g.support.card ≤ b ∧
 ∀ z : ℤ, h i f z = h j g z) ↔ 4*3^k ≤ b) := by
  exact GC02.complete (GC02.projection GC02.uncertainty)
