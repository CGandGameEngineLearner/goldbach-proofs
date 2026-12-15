import Conjectures.OddPerfect.UpwardOrderUnconditional.QuinticLayer

/-! A shared column forces an exact square identity. The external p-adic
argument which bounds such collisions remains a hypothesis. -/
namespace UpwardOrder.Quintic
open Finset
open scoped Classical
noncomputable section

theorem shared_identity {u E F v w Y Z : ℤ} (hu : Prime u)
    (hy : 0 < Y) (hz : 0 < Z) (hne : Y ≠ Z)
    (h₁ : Y^2 = 4*E*u*v-3) (h₂ : Z^2 = 4*F*u*w-3) :
    ∃ t : ℤ, t ≠ 0 ∧ (Z = Y+t*u ∨ Z = -Y+t*u) ∧
      (2*t)^2 * (4*E*u*v-3) = (4*F*w-4*E*v-t^2*u)^2 := by
  have hd : u ∣ (Z-Y)*(Z+Y) := by
    refine ⟨4*F*w-4*E*v, ?_⟩
    linear_combination h₂ - h₁
  obtain ⟨t,ht⟩ : ∃ t : ℤ, Z = Y+t*u ∨ Z = -Y+t*u := by
    rcases hu.dvd_or_dvd hd with ⟨t, ht⟩|⟨t, ht⟩
    · exact ⟨t, Or.inl (by rw [mul_comm t u]; omega)⟩
    · exact ⟨t, Or.inr (by rw [mul_comm t u]; omega)⟩
  refine ⟨t, ?_, ht, ?_⟩
  · rintro rfl
    simp only [zero_mul, add_zero] at ht
    omega
  · rw [← h₁]
    rcases ht with h|h <;> rw [h] at h₂
    · have he : 4*F*w-4*E*v-t^2*u = 2*t*Y := by
        apply mul_left_cancel₀ hu.ne_zero
        linear_combination h₁ - h₂
      rw [he]; ring
    · have he : 4*F*w-4*E*v-t^2*u = -(2*t*Y) := by
        apply mul_left_cancel₀ hu.ne_zero
        linear_combination h₁ - h₂
      rw [he]; ring

#print axioms shared_identity

namespace Layer
variable {L : Layer} {err : ℕ}

/-- Ordered arithmetic endpoints of every exceptional two-output row. -/
structure Ends (L : Layer) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  exponent : ℕ → ℕ
  row : ∀ y ∈ L.pairs, left y ∈ L.G ∧ right y ∈ L.G ∧
    left y % 5 = 2 ∧ right y % 5 = 4 ∧
    y^2+y+1 = L.p^(exponent y)*left y*right y

theorem ends_exist (h : L.Valid err) : Nonempty (Ends L) := by
  have hh : ∀ x : ℕ, ∃ u v k : ℕ, x ∈ L.pairs → u ∈ L.G ∧ v ∈ L.G ∧
      u % 5 = 2 ∧ v % 5 = 4 ∧ x^2+x+1 = L.p^k*u*v := by
    intro x
    by_cases hx : x ∈ L.pairs
    · obtain ⟨ha,hs,ht,hg⟩ := mem_filter.mp hx
      obtain ⟨u,hu,v,hv,k,he,hm,hn,hi,hj,_⟩ := two_support h ha hs ht
      exact ⟨u,v,k,fun _ => ⟨hg u hu hi, hg v hv hj, hm, hn, he⟩⟩
    · exact ⟨0,0,0,fun hf => (hx hf).elim⟩
  choose u v k hk using hh
  exact ⟨⟨u,v,k,hk⟩⟩

namespace Ends
variable (E : Ends L)

def kept (N : ℕ) := L.pairs.filter fun y => N ≤ y

/-- Input from the paper's square obstruction. The two congruence classes
exclude cross collisions, so only like endpoints must be controlled. -/
def separated (N : ℕ) : Prop :=
  ∀ y ∈ kept (L := L) N, ∀ z ∈ kept (L := L) N, y ≠ z →
    E.left y ≠ E.left z ∧ E.right y ≠ E.right z

theorem discard (N : ℕ) :
    L.pairs.card ≤ (kept (L := L) N).card + N := by
  have hs : L.pairs ⊆ kept (L := L) N ∪ range N := by
    intro x hx
    rw [mem_union, mem_range]
    exact (lt_or_ge x N).imp_right (fun hn => mem_filter.mpr ⟨hx,hn⟩) |>.symm
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by rw [card_range]))

variable {N : ℕ}

theorem endpoint_sum (h : E.separated N) (k : ℕ → ℕ) :
    ∑ y ∈ kept (L := L) N, (k (E.left y) + k (E.right y)) ≤
      ∑ u ∈ L.G, k u := by
  let S := kept (L := L) N
  have hs : ∀ y ∈ S, y ∈ L.pairs := fun _ hy => (mem_filter.mp hy).1
  have hl : Set.InjOn E.left S := by
    intro y hy z hz he
    exact by_contra fun hne => (h y hy z hz hne).1 he
  have hr : Set.InjOn E.right S := by
    intro y hy z hz he
    exact by_contra fun hne => (h y hy z hz hne).2 he
  have hd : Disjoint (S.image E.left) (S.image E.right) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,he⟩ := mem_image.mp hv
    have := (E.row y (hs y hy)).2.2.1
    have := (E.row z (hs z hz)).2.2.2.1
    omega
  have hsub : S.image E.left ∪ S.image E.right ⊆ L.G := by
    intro u hu
    rcases mem_union.mp hu with hl'|hr'
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hl'
      exact (E.row y (hs y hy)).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hr'
      exact (E.row y (hs y hy)).2.1
  have hc := sum_le_sum_of_subset_of_nonneg (f := k) hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hd, sum_image hl, sum_image hr] at hc
  rw [sum_add_distrib]
  exact hc

theorem matching (h : E.separated N) : 2*L.pairs.card ≤ L.G.card + 2*N := by
  have hv := E.endpoint_sum h (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hv
  have := discard (L := L) N
  omega

#print axioms ends_exist
#print axioms discard
#print axioms endpoint_sum
#print axioms matching

end Ends
end Layer
end
end UpwardOrder.Quintic
