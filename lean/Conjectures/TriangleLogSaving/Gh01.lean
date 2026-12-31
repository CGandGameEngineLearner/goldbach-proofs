import Mathlib
private lemma bound154 (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b) :
    (a+b)*|u+v| ≤ 4 * max |b*u+a*v-b*v| |b*u+a*v-a*u| := by
  let X := b*u+a*v-b*v
  let Y := b*u+a*v-a*u
  let M := max |X| |Y|
  let d := a^2-a*b+b^2
  have hd : 0 < d := by unfold d; nlinarith [sq_pos_of_pos hs, sq_nonneg (a-b)]
  have he : d*(u+v) = (2*a-b)*X + (2*b-a)*Y := by unfold d X Y; ring
  have aux : (a+b)*(|2*a-b| + |2*b-a|) ≤ 4*d := by
    unfold d
    by_cases hx : 0 ≤ 2*a-b
    · rw [abs_of_nonneg hx]
      by_cases hy : 0 ≤ 2*b-a
      · rw [abs_of_nonneg hy];nlinarith [sq_nonneg (a-b)]
      · rw [abs_of_neg (not_le.mp hy)];nlinarith [sq_nonneg (a-2*b)]
    · rw [abs_of_neg (not_le.mp hx),abs_of_nonneg (show 0 ≤ 2*b-a by linarith)]
      nlinarith [sq_nonneg (b-2*a)]
  apply le_of_mul_le_mul_left _ hd
  calc
    d*((a+b)*|u+v|) = (a+b)*|d*(u+v)| := by rw [abs_mul,abs_of_pos hd];ring
    _ ≤ (a+b)*((|2*a-b|+|2*b-a|)*M) := by
      rw [he,add_mul _ _ M]
      apply mul_le_mul_of_nonneg_left _ hs.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ ≤ d*(4*M) := by
      rw [← mul_assoc,← mul_assoc, mul_comm d]
      exact mul_le_mul_of_nonneg_right aux ((abs_nonneg X).trans (le_max_left _ _))


theorem Conjectures.TriangleLogSaving.Gh01 : (open scoped Classical in
let fit := fun K : ℝ => ∀ C D : Finset ℕ, C.Nonempty →
 (∀ x ∈ C ∪ D, x % 3 ≠ 0) → ∀ s : ℝ,
 let counts := fun (A : Finset ℕ) (j : ℕ) =>
  (((A ×ˢ C).filter fun p => (p.1 + p.2) % 3 = j).card:ℝ)
 let f := fun j => counts D j - s * counts C j
 (C.card:ℝ) * |(D.card:ℝ)-s*C.card| ≤
  K * max |f 0 - f 1| |f 0 - f 2|
fit 4 ∧ ∀ K : ℝ, fit K → 4 ≤ K) := by
  classical
  intro fit
  constructor
  · intro C D hC h s counts f
    let N := fun (A : Finset ℕ) (i : ℕ) => ((A.filter fun x => x % 3 = i).card : ℝ)
    have card (A : Finset ℕ) (hA : A ⊆ C ∪ D) : (A.card : ℝ) = N A 1 + N A 2 := by
      unfold N
      simp only [← Finset.sum_boole,← Finset.sum_add_distrib]
      have e : (A.card : ℝ) = ∑ _x ∈ A, (1:ℝ) := by simp
      rw [e]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := h x (hA hx)
      split_ifs <;> first | norm_num1; done | omega
    have hc (A : Finset ℕ) (hA : A ⊆ C ∪ D) :
        counts A 0 = N A 1 * N C 2 + N A 2 * N C 1 ∧
        counts A 1 = N A 2 * N C 2 ∧ counts A 2 = N A 1 * N C 1 := by
      unfold counts N
      simp only [← Finset.sum_boole, Finset.sum_product,Finset.sum_mul]
      simp only [Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine ⟨?_,?_,?_⟩ <;> apply Finset.sum_congr rfl <;> intro x hx <;>
        apply Finset.sum_congr rfl <;> intro y hy <;>
        have hx' := h x (hA hx) <;> have hy' := h y (Finset.mem_union_left D hy) <;>
        split_ifs <;> first | norm_num1; done | omega
    have h1 : C ⊆ C ∪ D := Finset.subset_union_left
    have h2 : D ⊆ C ∪ D := Finset.subset_union_right
    have ha := hc C h1
    have hb := hc D h2
    have pos : 0 < N C 1 + N C 2 := by rw [← card C h1]; exact_mod_cast hC.card_pos
    have res := bound154 (N C 1) (N C 2) (N D 1-s*N C 1) (N D 2-s*N C 2)
      (by unfold N; positivity) (by unfold N; positivity) pos
    unfold f
    rw [card C h1,card D h2,ha.1,ha.2.1,ha.2.2,hb.1,hb.2.1,hb.2.2]
    convert res using 1 <;> ring_nf
  · intro K h
    have a := h {1,2} {1,2} (by simp) (by decide) 0
    have e : ({1,2}:Finset ℕ) ×ˢ ({1,2}:Finset ℕ) = {(1,1),(1,2),(2,1),(2,2)} := by decide
    norm_num [e,Finset.filter_insert,Finset.filter_singleton] at a
    exact a
