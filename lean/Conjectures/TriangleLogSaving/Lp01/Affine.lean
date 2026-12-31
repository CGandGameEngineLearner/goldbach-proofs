import Conjectures.TriangleLogSaving.Lp01.PBase

namespace LP01
open Finset

def χ (S : Finset ℕ) (x : ℕ) : ℕ := if x ∈ S then 1 else 0
noncomputable def edges (h : ℕ) : Finset ℕ := A.filter fun j => (j+h) % k ∈ A

lemma sum_parity {ι : Type} (F : Finset ι) (f g : ι → ℕ)
    (h : ∀ a ∈ F, f a % 2 = g a % 2) :
    (∑ a ∈ F, f a) % 2 = (∑ a ∈ F, g a) % 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have ha' := h a (mem_insert_self _ _)
    have ih' := ih (fun x hx => h x (mem_insert_of_mem hx))
    omega

lemma c_sum {S : Finset ℕ} (hs : S ⊆ A) (h : ℕ) :
    C S h = ∑ j ∈ edges h, χ S j * χ S ((j+h) % k) := by
  have he : S.filter (fun x => (x+h) % k ∈ S) =
      (edges h).filter (fun x => x ∈ S ∧ (x+h) % k ∈ S) := by
    ext x
    simp only [edges, mem_filter]
    exact ⟨fun hx => ⟨⟨hs hx.1,hs hx.2⟩,hx⟩,fun hx => hx.2⟩
  rw [C,he,card_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : x ∈ S <;> simp [χ,hx]

theorem b_sum {S : Finset ℕ} (hs : S ⊆ A) (h : ℕ) :
    b S h = ((edges h).card + ∑ j ∈ edges h, (χ S j + χ S ((j+h) % k))) % 2 := by
  rw [b,c_sum hs,c_sum (sdiff_subset : A \ S ⊆ A),card_eq_sum_ones,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_parity
  intro x hx
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  by_cases h₁ : x ∈ S <;> by_cases h₂ : (x+h) % k ∈ S <;>
    simp [χ,h₁,h₂,ha,hb]

theorem b_add {S T U V : Finset ℕ}
    (hs : S ⊆ A) (ht : T ⊆ A) (hu : U ⊆ A) (hv : V ⊆ A)
    (hp : ∀ x ∈ A, (χ S x + χ T x) % 2 = (χ U x + χ V x) % 2) (h : ℕ) :
    (b S h + b T h) % 2 = (b U h + b V h) % 2 := by
  let w := fun (W : Finset ℕ) (x : ℕ) => χ W x + χ W ((x+h) % k)
  have he : ((∑ x ∈ edges h, w S x) + ∑ x ∈ edges h, w T x) % 2 =
      ((∑ x ∈ edges h, w U x) + ∑ x ∈ edges h, w V x) % 2 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_parity
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    have h₁ := hp x ha
    have h₂ := hp _ hb
    unfold w
    omega
  rw [b_sum hs,b_sum ht,b_sum hu,b_sum hv]
  unfold w at he
  omega

end LP01
