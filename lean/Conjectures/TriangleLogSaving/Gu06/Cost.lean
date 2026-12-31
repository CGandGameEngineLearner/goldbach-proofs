import Conjectures.TriangleLogSaving.Gu06.Masks

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RoughH

def Supply (n : ℕ) (t : ℝ) (C : ℝ) := ∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∀ D : Finset ℤ, D.card ≤ r → apt D →
    (∀ x : ℕ, n ≤ 4*x → 32*x ≤ 9*n → ∀ a ∈ D, ((x:ℤ)+a).natAbs ≠ 1) →
    (n:ℝ) ≤ C * t^(20*r) * (windowH n (t^20) D).card

def Cap (n : ℕ) (t : ℝ) := ∀ D : Finset ℤ, 1 ≤ D.card → D.card ≤ 6 →
    (∀ a ∈ D, |a| ≤ 2*(n:ℤ)) →
    ((cloud n (t^20) D).card:ℝ) * t^(20*D.card-1) ≤ n

def Times (n m : ℕ) (J : Finset ℕ) :=
    (∀ j ∈ J, 0 < j ∧ 32*j ≤ n) ∧
    (∀ x y : ℕ, n ≤ 4*x → 32*y ≤ 9*n → x < y → x % m = y % m → y-x ∈ J)

def Long (n m : ℕ) (H : Finset ℕ) :=
    ∀ d ∈ H, 6*m ∣ d ∧ n < 8*d ∧ 6*d ≤ n

theorem charge {α : Type} [DecidableEq α] (A B : Finset α) (f : α → ℕ)
    (h : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a ≠ b → a ∈ B ∨ b ∈ B) :
    A.card ≤ (A.image f).card + B.card := by
  have hi : Set.InjOn f (↑(A \ B) : Set α) := by
    intro a ha b hb he
    obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
    obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
    by_contra hn
    exact (h a ha b hb he hn).elim ha' hb'
  have hh : (A \ B).card ≤ (A.image f).card := by
    rw [← card_image_of_injOn hi]
    exact card_le_card (image_subset_image sdiff_subset)
  exact (card_le_card_sdiff_add_card (s := A) (t := B)).trans (Nat.add_le_add_right hh _)

theorem bill {α ι : Type} [DecidableEq α] (K : Finset ι) (D : ι → Finset ℤ) (f : ι → ℕ → α)
    {n : ℕ} {t : ℝ} (ht : 1 ≤ t) (cap : Cap n t) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 6)
    (hc : ∀ i ∈ K, (D i).card = r ∧ (∀ a ∈ D i, |a| ≤ 2*(n:ℤ))) :
    ((K.biUnion fun i => (cloud n (t^20) (D i)).image (f i)).card:ℝ) * t^(20*r-1) ≤ (K.card:ℝ)*n := by
  have ht0 : 0 < t := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity))
  rw [Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ _ ∈ K, (n:ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨he,hb⟩ := hc i hi
      have h := cap (D i) (he.symm ▸ hr) (he.symm ▸ hr') hb
      rw [he] at h
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)) h
    _ = _ := by simp

theorem oneCase {n m : ℕ} {C t : ℝ} {J : Finset ℕ}
    (hn : 1024 ≤ n) (ht : 1 ≤ t) (hC : 1 ≤ C)
    (ha : Supply n t C) (hb : Cap n t) (hj : Times n m J)
    (a : ℤ) (ha0 : a = 0 ∨ a = -(n:ℤ)) :
    ∃ d : ℕ, let U := windowH n (t^20) {a}
             U ⊆ zone n ∧ (n:ℝ) ≤ C*t^20*(((U.image fun x => x % m).card:ℝ)+d) ∧
             (d:ℝ)*t^39 ≤ J.card*(n:ℝ) := by
  let U := windowH n (t^20) {a}
  let D := fun j : ℕ => ({a,a+j} : Finset ℤ)
  let f := fun (j x : ℕ) => x+j
  let B := J.biUnion fun j => (cloud n (t^20) (D j)).image (f j)
  have hb' : (B.card:ℝ)*t^39 ≤ J.card*(n:ℝ) := by
    refine bill J D f ht hb 2 (by decide) (by decide) ?_
    intro j hj'
    obtain ⟨hl,hu⟩ := hj.1 j hj'
    refine ⟨by simp [D,show a ≠ a+j by omega], ?_⟩
    intro b h
    simp only [D, mem_insert, mem_singleton] at h
    rw [abs_le]
    omega
  have aux : ∀ x ∈ U, ∀ y ∈ U, x < y → x % m=y % m → y ∈ B := by
    intro x hx y hy hxy he
    obtain ⟨u,hx1,-⟩ := mem_filter.mp hx
    obtain ⟨v,-,hy2⟩ := mem_filter.mp hy
    have h := hj.2 x y hx1 hy2 hxy he
    refine mem_biUnion.mpr ⟨_,h,mem_image.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp u).1,?_⟩,by dsimp [f]; omega⟩⟩
    intro b h'
    simp only [D, mem_insert, mem_singleton] at h'
    rcases h' with eq | eq <;> subst b
    · exact (mem_filter.mp u).2 _ (mem_singleton_self a)
    rw [show (x:ℤ) + (a + ↑(y-x)) = (y:ℤ)+a by omega]
    exact (mem_filter.mp v).2 _ (mem_singleton_self a)
  have hcard := charge U B (fun x => x % m) (by
    intro x hx y hy h ne
    rcases ne.lt_or_gt with h' | h'
    · exact Or.inr (aux x hx y hy h' h)
    · exact Or.inl (aux y hy x hx h' h.symm))
  refine ⟨B.card,?_,?_,hb'⟩
  · intro x hx
    obtain ⟨-,h1,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩
  · have h := ha 1 le_rfl (by decide) {a} (by simp)
      (fun p hp => by simp [residues]; exact hp.one_lt)
      (by intro x hx hy b h; rw [mem_singleton] at h; omega)
    have ht0 : 0 < t := by linarith
    have hC0 : 0 < C := by linarith
    exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity))
