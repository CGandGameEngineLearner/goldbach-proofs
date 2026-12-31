import Conjectures.TriangleLogSaving.Gp03

-- Adapted from kamyururi's verified TriangleLogSaving.Gp03 and Gu01.
open Finset
open scoped Classical
namespace SignedGF
noncomputable section
open GpTree GpMove

def conv (P : ℤ →₀ ℝ) (f : ℤ → ℝ) (z : ℤ) : ℝ := ∑ p ∈ P.support, P p * f (z-p)

private lemma exchange (A : Finset ℤ) (P W : ℤ →₀ ℝ)
    (X Y U V : ℤ →₀ ℝ) (hu : U.support ⊆ A) (hv : V.support ⊆ A)
    (hxy : ∀ z, conv W X z = conv P Y z) (z : ℤ) :
    conv P (fun t => ∑ a ∈ A, (X (t-a) * V a - Y (t-a) * U a)) z =
      ∑ b ∈ X.support, (conv P V (z-b) - conv W U (z-b)) * X b := by
  have aux (D : ℤ →₀ ℝ) (G : ℤ →₀ ℝ) (hg : G.support ⊆ A) :
      ∑ a ∈ A, conv D X (z-a) * G a = ∑ b ∈ X.support, conv D G (z-b) * X b := by
    simp only [conv, sum_mul]
    rw [sum_comm, sum_comm (s := X.support)]
    refine sum_congr rfl fun p _ => ?_
    simp_rw [show ∀ a : ℤ, z-a-p = z-p-a from fun a => by omega]
    simp_rw [mul_assoc, ← mul_sum]
    rw [flip (Subset.refl X.support) hg]
  have ex : conv P (fun t => ∑ a ∈ A, (X (t-a) * V a - Y (t-a) * U a)) z =
      (∑ a ∈ A, conv P X (z-a) * V a) - ∑ a ∈ A, conv P Y (z-a) * U a := by
    unfold conv
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [show ∀ p : ℤ, z-p-a = z-a-p from fun p => by omega,
      mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
  rw [ex]
  simp_rw [← hxy, sub_mul, sum_sub_distrib]
  rw [aux _ V hv, aux _ U hu]

private lemma lead {P : ℤ →₀ ℝ} (hp : P.support.Nonempty) {H : ℤ → ℝ} {z : ℤ}
    (hb : ∃ d, ∀ t, H t ≠ 0 → d ≤ t)
    (hc : ∀ t < z, conv P H t = 0) :
    P (P.support.min' hp) * H (z-(P.support.min' hp:ℤ)) = conv P H z := by
  have at_first (r : ℤ) (h : ∀ t, H t ≠ 0 → r ≤ t) :
      conv P H (r+(P.support.min' hp:ℤ)) = P (P.support.min' hp) * H r := by
    unfold conv
    rw [sum_eq_single_of_mem _ (min'_mem P.support hp), add_sub_cancel_right]
    intro a ha hne
    apply mul_eq_zero_of_right
    by_contra hn
    have := h _ hn
    have := min'_le P.support a ha
    omega
  have early (t : ℤ) (ht : H t ≠ 0) : z-(P.support.min' hp:ℤ) ≤ t := by
    obtain ⟨m, hm, hl⟩ := Int.exists_least_of_bdd (P := fun t => H t ≠ 0) hb ⟨t,ht⟩
    by_contra hn
    have := hl t ht
    exact (mul_ne_zero (Finsupp.mem_support_iff.mp (min'_mem P.support hp)) hm)
      ((at_first m hl).symm.trans (hc _ (by omega)))
  simpa only [sub_add_cancel] using (at_first _ early).symm

private lemma edge (A : Finset ℤ) (ha : 0 ∈ A) (P W : ℤ →₀ ℝ) (hp : P.support.Nonempty)
    (X Y U V : ℤ →₀ ℝ) (hu : U.support ⊆ A) (hv : V.support ⊆ A)
    (hxy : ∀ z, conv W X z = conv P Y z)
    (x : ℤ) (hx : x ∈ X.support) (hl : ∀ b ∈ X.support, x ≤ b)
    (r : ℤ) (hr : ∀ t, conv P V t - conv W U t ≠ 0 → r ≤ t) :
    let j := r - (P.support.min' hp:ℤ)
    ∑ a ∈ A, (X (x+(j-a)) * V a - Y (x+(j-a)) * U a) =
      ((conv P V r - conv W U r) / P (P.support.min' hp)) * X x := by
  let H : ℤ → ℝ := fun t => ∑ a ∈ A, (X (t-a) * V a - Y (t-a) * U a)
  have hb : ∃ d, ∀ t, H t ≠ 0 → d ≤ t := by
    let B := X.support ∪ Y.support
    have hB : B.Nonempty := ⟨x,mem_union_left _ hx⟩
    have hA : A.Nonempty := ⟨0,ha⟩
    refine ⟨B.min' hB + A.min' hA,fun t ht => ?_⟩
    by_contra hn
    apply ht
    refine sum_eq_zero fun a ma => ?_
    have no : t-a ∉ B := by
      intro hm
      have := min'_le B _ hm
      have := min'_le A a ma
      omega
    rw [zero_off (show X.support ⊆ B from subset_union_left) no,
        zero_off (show Y.support ⊆ B from subset_union_right) no, zero_mul, zero_mul, sub_self]
  have hc (t : ℤ) (ht : t < x+r) : conv P H t = 0 := by
    rw [show conv P H t = _ from exchange A P W X Y U V hu hv hxy t]
    refine sum_eq_zero fun b mb => ?_
    apply mul_eq_zero_of_left
    by_contra hn
    have := hl b mb
    have := hr _ hn
    omega
  have h := lead hp hb hc
  rw [show conv P H (x+r) = _ from exchange A P W X Y U V hu hv hxy _,
    sum_eq_single_of_mem x hx, add_sub_cancel_left] at h
  · dsimp only
    simp_rw [show ∀ a, x+(r-(P.support.min' hp:ℤ)-a) = x+r-(P.support.min' hp:ℤ)-a from fun a => by omega]
    rw [div_mul_eq_mul_div,eq_div_iff (Finsupp.mem_support_iff.mp (min'_mem P.support hp)),mul_comm]
    exact h
  · intro b mb ne
    apply mul_eq_zero_of_left
    by_contra hn
    have := hl b mb
    have := hr _ hn
    omega

private lemma separate (A : Finset ℤ) (ha : 0 ∈ A) (P W : ℤ →₀ ℝ)
    (U V : ℤ →₀ ℝ) (hu : U.support ⊆ A) (hv : V.support ⊆ A)
    (h : ¬ ∀ z, conv W U z = conv P V z) :
    ∃ r, conv P V r - conv W U r ≠ 0 ∧
      ∀ t, conv P V t - conv W U t ≠ 0 → r ≤ t := by
  push Not at h
  obtain ⟨z,hz⟩ := h
  refine Int.exists_least_of_bdd (P := fun r => conv P V r - conv W U r ≠ 0)
    ?_ ⟨z, sub_ne_zero.mpr (Ne.symm hz)⟩
  have hA : A.Nonempty := ⟨0,ha⟩
  let B := P.support ∪ W.support
  have hb : B.Nonempty := by
    by_contra h0
    have hp : P.support = ∅ := eq_empty_of_forall_notMem fun _ hm => h0 ⟨_, mem_union_left _ hm⟩
    have hw : W.support = ∅ := eq_empty_of_forall_notMem fun _ hm => h0 ⟨_, mem_union_right _ hm⟩
    exact hz (by simp [conv,hp,hw])
  refine ⟨A.min' hA + B.min' hb,fun t ht => ?_⟩
  by_contra hn
  have hn' (p : ℤ) (mb : p ∈ B) : t-p ∉ A := by
    intro hm
    have := min'_le A _ hm
    have := min'_le B _ mb
    omega
  apply ht
  unfold conv
  rw [sum_eq_zero (fun p mp => mul_eq_zero_of_right _ (zero_off hv (hn' p (mem_union_left _ mp)))),
      sum_eq_zero (fun p mp => mul_eq_zero_of_right _ (zero_off hu (hn' p (mem_union_right _ mp)))), sub_self]

lemma step (k : ℕ) (S : Finset ℤ) (P W : ℤ →₀ ℝ) (hp : P.support.Nonempty)
    (X Y : ℤ → ℤ →₀ ℝ)
    (hX : ∀ x ∈ S, x ∈ (X x).support)
    (hl : ∀ x ∈ S, ∀ b ∈ (X x).support, x ≤ b)
    (he : ∀ x ∈ S, ∀ z, conv W (X x) z = conv P (Y x) z)
    (hlarge : ∀ U V : ℤ →₀ ℝ, U ≠ 0 → (∀ z, conv W U z = conv P V z) →
      2*k < U.support.card + V.support.card)
    (A : Finset ℤ) (ha : 0 ∈ A) (hk : A.card < k) (u : ℤ) (hu : u ∈ S) :
    let f := fun (x a : ℤ) => X x (x+a)
    let g := fun (x a : ℤ) => Y x (x+a)
    ∃ (J : Finset ℤ) (F : (ℤ → ℝ × ℝ) →ₗ[ℝ] ℝ), J.card ≤ k ∧
      F (view f g A u) ≠ 0 ∧ ∀ x ∈ S, F (view f g A x) ≠ 0 →
        ∃ a ∈ J, a ∉ A ∧ (f x a ≠ 0 ∨ g x a ≠ 0) := by
  intro f g
  let U := cut A (f u)
  let V := cut A (g u)
  have hU : U.support ⊆ A := cut_sub _ _
  have hV : V.support ⊆ A := cut_sub _ _
  have h0 : f u 0 ≠ 0 := by
    simpa only [f, add_zero] using Finsupp.mem_support_iff.mp (hX u hu)
  have ne : U ≠ 0 := by
    intro hz
    apply h0
    rw [← atCut (f u) ha]
    exact congrArg (fun v : ℤ →₀ ℝ => v 0) hz
  obtain ⟨r,hr,hmin⟩ := separate A ha P W U V hU hV (by
    intro eq
    have := hlarge U V ne eq
    have := card_le_card hU
    have := card_le_card hV
    omega)
  let j := r-(P.support.min' hp:ℤ)
  let c := (conv P V r - conv W U r) / P (P.support.min' hp)
  refine ⟨A.image (fun a => j-a), test A U V j c,
    card_image_le.trans hk.le, pivot A ha f g u j h0 c (div_ne_zero hr (Finsupp.mem_support_iff.mp (min'_mem P.support hp))), ?_⟩
  intro x hx bad
  by_contra hn
  have vis (a : ℤ) (ma : a ∈ A) : view f g A x (j-a) = (f x (j-a), g x (j-a)) := by
    by_cases mi : j-a ∈ A
    · simp [view,mi]
    have hz : ¬(f x (j-a) ≠ 0 ∨ g x (j-a) ≠ 0) :=
      fun h => hn ⟨j-a, mem_image.mpr ⟨a,ma,rfl⟩,mi,h⟩
    push Not at hz
    simp [view,mi,hz.1,hz.2]
  apply bad
  rw [test_value,sub_eq_zero]
  have eq := edge A ha P W hp (X x) (Y x) U V hU hV (he x hx)
    x (hX x hx) (hl x hx) r hmin
  have vx : (view f g A x 0).1 = X x x := by simp [view,ha,f]
  rw [vx]
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun a ma => ?_
  rw [vis a ma]
end
end SignedGF
