import Conjectures.TriangleLogSaving.Nx04.Match
import Conjectures.TriangleLogSaving.Nx04.Expand

namespace XFour
open Finset

def Matching (S : Finset (ℕ × ℕ)) : Prop :=
  S.card = 56 ∧ (∀ p ∈ S, p.1 ∈ D ∧ p.2 ∈ D) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

instance (S : Finset (ℕ × ℕ)) : Decidable (Matching S) := by
  unfold Matching
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
lemma matchOK (i j k : ℕ) : Matching (ties i j k) := by
  unfold ties
  split <;> decide +kernel

lemma distance (W : Finset ℕ) (i j k : ℕ)
    (h : ∀ p ∈ ties i j k, p.1 ∈ W ∨ p.2 ∈ W) : 56 ≤ W.card := by
  obtain ⟨card,_,dis⟩ := matchOK i j k
  let f := fun p : ℕ × ℕ => if p.1 ∈ W then p.1 else p.2
  have hf : (ties i j k).image f ⊆ W := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    unfold f
    split
    · assumption
    · exact (h p hp).resolve_left (by assumption)
  have inj : Set.InjOn f (ties i j k) := by
    intro p hp q hq eq
    by_contra n
    obtain ⟨a,b,c,d⟩ := dis p hp q hq n
    unfold f at eq
    split at eq <;> split at eq <;> contradiction
  rw [← card, ← card_image_of_injOn inj]
  exact card_le_card hf

lemma nonsingular (a b c d e f g h l u v w : ℝ)
    (hn : a*(e*l-f*h)-b*(d*l-f*g)+c*(d*h-e*g) ≠ 0)
    (p : a*u + b*v + c*w = 0) (q : d*u + e*v + f*w = 0)
    (r : g*u + h*v + l*w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hn, (mul_eq_zero.mp ?_).resolve_left hn,
    (mul_eq_zero.mp ?_).resolve_left hn⟩
  · linear_combination (e*l-f*h)*p + (c*h-b*l)*q + (b*f-c*e)*r
  · linear_combination (f*g-d*l)*p + (a*l-c*g)*q + (c*d-a*f)*r
  · linear_combination (d*h-e*g)*p + (b*g-a*h)*q + (a*e-b*d)*r

lemma nullrow (d : ℕ → ℝ) : ∑ i ∈ I, (rel i : ℝ) * sc d (r i) = 0 := by
  have z (j : ℕ) (h : j ∈ I) (n : j ∉ D) : ∑ i ∈ I, (adj j i : ℝ) * sc d (r i) = 0 := by
    rw [expand_sum adj ptsOK mat d j h,ite_eq_right n]
  simp only [rel,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
    z 171 (by decide) (by decide),z 172 (by decide) (by decide),
    z 173 (by decide) (by decide),z 174 (by decide) (by decide),mul_zero,add_zero]

lemma triple (s : ℕ → ℝ) {i j k : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (ij : i < j) (jk : j < k)
    (hs : ∀ t ∈ I, s t ≠ 0 → t ∈ ({i,j,k} : Finset ℕ))
    (a : ℕ → ℤ) (h : ∑ x ∈ I, (a x : ℝ) * s x = 0) :
    (a i : ℝ) * s i + (a j : ℝ) * s j + (a k : ℝ) * s k = 0 := by
  have sub : ({i,j,k} : Finset ℕ) ⊆ I := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  rw [← sum_subset sub] at h
  · rw [sum_insert (by simp [ij.ne,(ij.trans jk).ne]),sum_insert (by simp [jk.ne]),
      sum_singleton,← add_assoc] at h
    exact h
  · intro t ht out
    have q : s t = 0 := by_contra fun a => out (hs t ht a)
    rw [q,mul_zero]

lemma far (d : ℕ → ℝ) (i j k : ℕ)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (ij : i < j) (jk : j < k)
    (hs : ∀ t ∈ I, sc d (r t) ≠ 0 → t ∈ ({i,j,k} : Finset ℕ))
    (ne : ∃ x ∈ D, d x ≠ 0)
    (ok : ∀ p ∈ ties i j k, det i j k p.1 p.2 ≠ 0) :
    ∀ p ∈ ties i j k, d p.1 ≠ 0 ∨ d p.2 ≠ 0 := by
  intro p hp
  by_contra! hz
  obtain ⟨u,v⟩ := (matchOK i j k).2.1 p hp
  let s := fun t => sc d (r t)
  have z (t : ℕ) (ht : t ∈ D) (zt : d t = 0) :
      ∑ x ∈ I, (adj t x : ℝ) * s x = 0 := by
    have ti := (show D ⊆ I from range_mono (by decide : 171 ≤ 175)) ht
    unfold s
    rw [expand_sum adj ptsOK mat d t ti,ite_eq_left ht,zt,mul_zero]
  have f := triple s hi hj hk ij jk hs
  have a := f rel (nullrow d)
  have b := f (adj p.1) (z _ u hz.1)
  have c := f (adj p.2) (z _ v hz.2)
  have h : (det i j k p.1 p.2 : ℝ) ≠ 0 := by exact_mod_cast ok p hp
  simp only [det,Int.cast_add,Int.cast_sub,Int.cast_mul] at h
  obtain ⟨h1,h2,h3⟩ := nonsingular _ _ _ _ _ _ _ _ _ _ _ _ h a b c
  have hd : ∀ t ∈ I, sc d (r t) = 0 := by
    intro t ht
    by_contra out
    have ht' := hs t ht out
    simp only [mem_insert,mem_singleton] at ht'
    rcases ht' with rfl|rfl|rfl
    · exact out h1
    · exact out h2
    · exact out h3
  obtain ⟨x,hx,n⟩ := ne
  exact n (inject d hd x hx)

end XFour
