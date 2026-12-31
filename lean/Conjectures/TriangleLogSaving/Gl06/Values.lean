import Conjectures.TriangleLogSaving.Gl06.Board

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG

private lemma shiftCount {n : ℕ} {E : Finset ℕ} {Z : Finset ℤ} (d : ℤ) :
    let a := ∑ x ∈ E, if (n:ℤ)-x-d ∈ Z then (1:ℝ) else 0
    0 ≤ a ∧ a ≤ Z.card ∧
    ∀ R ⊆ Z, (∀ y ∈ R, y+d ∈ mirror n E) → (R.card:ℝ) ≤ a := by
  dsimp only
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let f := fun x : ℕ => (n:ℤ)-x-d
  let A := E.filter fun x => f x ∈ Z
  have hi : Function.Injective f := by
    intro x y he
    unfold f at he
    omega
  have eq : (A.image f).card = A.card := card_image_of_injective _ hi
  refine ⟨by positivity, Nat.cast_le.mpr ?_,?_⟩
  · change A.card ≤ Z.card
    rw [← eq]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  intro R hr hm
  apply Nat.cast_le.mpr
  change R.card ≤ A.card
  rw [← eq]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,he⟩ := hm y hy
  have hf : f x = y := by unfold f; omega
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hf.symm ▸ hr hy⟩,hf⟩

theorem colSum {n : ℕ} {E : Finset ℕ} {Z : Finset ℤ} (d : ℤ) :
   let W := fun x : ℕ => col Z d ((n:ℤ)-x)
   (∑ x ∈ E, W x) ≤ 2*(Z.card:ℝ) ∧
   ∀ R ⊆ Z, (∀ y ∈ R, y+d ∈ mirror n E) →
      (R.card:ℝ) ≤ ∑ x ∈ E, W x ∧
      ((∀ y ∈ R, y-d ∈ mirror n E) → 2*(R.card:ℝ) ≤ ∑ x ∈ E, W x) := by
  have a := shiftCount (n := n) (E := E) (Z := Z) d
  have b := shiftCount (n := n) (E := E) (Z := Z) (-d)
  simp only [sub_neg_eq_add] at b
  simp only [col,sum_add_distrib]
  refine ⟨by rw [two_mul]; exact add_le_add a.2.1 b.2.1,?_⟩
  intro R hr hm
  have ha := a.2.2 R hr hm
  refine ⟨ha.trans (le_add_of_nonneg_right b.1),?_⟩
  intro hn
  rw [two_mul]
  exact add_le_add ha (b.2.2 R hr (by simpa only [sub_eq_add_neg] using hn))

theorem values (E B : Finset ℕ) (r : ℝ) (g : Fin 4 → ℕ → ℝ)
    (hg : ∀ i : Fin 3, ∀ x ∈ E, g i.castSucc x = 0 ∨ g i.castSucc x = 1)
    (hv : ∀ i : Fin 3, 19*r/10 ≤ ∑ x ∈ E ∩ B, g i.castSucc x ∧
       (∑ x ∈ E ∩ B, g i.castSucc x) ≤ 2*r)
    (h4 : 9*r/10 ≤ ∑ x ∈ E ∩ B, g 3 x) :
    (∀ i : Fin 3, 19*r/10 ≤ (((E.filter (fun x => g i.castSucc x = 1)) ∩ B).card:ℝ) ∧
       (((E.filter (fun x => g i.castSucc x = 1)) ∩ B).card:ℝ) ≤ 2*r) ∧
    33*r/10 ≤ ∑ x ∈ E ∩ B, ∑ i, (1/2:ℝ)*g i x := by
  constructor
  · intro i
    have e : (∑ x ∈ E ∩ B, g i.castSucc x) =
        (((E.filter (fun x => g i.castSucc x = 1)) ∩ B).card:ℝ) := by
      calc
        _ = ∑ x ∈ E ∩ B, if g i.castSucc x = 1 then (1:ℝ) else 0 := by
          refine sum_congr rfl fun x hx => ?_
          rcases hg i x (mem_inter.mp hx).1 with h|h <;> simp [h]
        _ = _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
          congr 2
          ext x
          simp [and_assoc,and_comm,and_left_comm]
    rw [← e]
    exact hv i
  rw [sum_comm,Fin.sum_univ_castSucc,Fin.sum_univ_three]
  simp only [← mul_sum]
  rw [show Fin.last 3 = (3 : Fin 4) by rfl]
  linarith only [(hv 0).1,(hv 1).1,(hv 2).1,h4]

end SpanG
