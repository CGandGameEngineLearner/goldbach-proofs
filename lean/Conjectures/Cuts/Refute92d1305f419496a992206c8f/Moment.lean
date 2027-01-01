import Conjectures.Cuts.Refute92d1305f419496a992206c8f.TransitBase
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Support

open Finset Filter Real
open scoped Classical
noncomputable section
namespace AsymG

private lemma moveRange {n D x : ℕ} (hx : x ∈ move n D) : x + D ≤ n := by
  have h := (mem_Icc.mp (mem_filter.mp hx).1)
  unfold lo hiB at h
  omega

theorem keep_low {n D : ℕ} (g : Room n) (s : Step n D) (C : Finset ℕ)
    (ha : z n 25 ≤ ((move n D).card:ℝ)) (he : ((noise n D C).card:ℝ) ≤ z n 29) :
    z n 25 ≤ 2*((keep n D C).card:ℝ) := by
  have hsub : keep n D C ⊆ move n D := filter_subset _ _
  have hmiss : (move n D \ keep n D C).card ≤ (noise n D C).card := by
    refine card_le_card_of_injOn (fun x => n-x) ?_ ?_
    · intro x hx
      exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hx))
    · intro x hx y hy heq
      have hu := moveRange (mem_sdiff.mp hx).1
      have hv := moveRange (mem_sdiff.mp hy).1
      change n-x = n-y at heq
      omega
  have hc : ((move n D).card:ℝ) ≤ (noise n D C).card + ((keep n D C).card:ℝ) := by
    exact_mod_cast (show (move n D).card ≤ (noise n D C).card + (keep n D C).card by
      rw [← card_sdiff_add_card_eq_card hsub]
      exact Nat.add_le_add_right hmiss _)
  have ht : 2 ≤ T n := by linarith only [g.big]
  have _ := s
  linarith only [ha,he,hc,g.zstep (by decide : 25 < 29),
    mul_le_mul_of_nonneg_right ht (g.zp 29).le]

private lemma crossFirst {n : ℕ} {X Y : Finset ℕ} (hx : fits n X) (hy : fits n Y) :
    ∑ d ∈ W n, (d:ℝ)*cross X Y d =
      X.card * (∑ y ∈ Y, (y:ℝ)) - Y.card * (∑ x ∈ X, (x:ℝ)) := by
  simp_rw [cross_sum,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ X, ∑ y ∈ Y, ((y:ℝ)-x) := by
      refine sum_congr rfl fun x h => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y k => ?_
      have hd : (y:ℤ)-x ∈ W n := mem_Icc.mpr (by have := hx x h; have := hy y k; omega)
      simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,ite_eq_left hd,Int.cast_sub,Int.cast_natCast]
    _ = _ := by simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]

private lemma allResidues (X : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ range m, (X.filter fun x => x % m = i).card) = X.card := by
  simp only [card_filter]
  rw [sum_comm]
  simp [Nat.mod_lt _ hm]

private lemma exchange {n D : ℕ} (C : Finset ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ nextC n D C, f x) + (∑ p ∈ keep n D C, f (n-p)) =
      (∑ x ∈ C, f x) + ∑ p ∈ keep n D C, f (n-(p+D)) := by
  obtain ⟨hs,hd⟩ := direct (n:=n) (D:=D) C
  have h (p : ℕ) (hp : p ∈ keep n D C) := moveRange (mem_filter.mp hp).1
  have hrem : (∑ x ∈ flip n (keep n D C), f x) = ∑ p ∈ keep n D C, f (n-p) := by
    apply sum_image
    intro x hx y hy he
    have := h x hx
    have := h y hy
    change n-x=n-y at he
    omega
  have hadd : (∑ x ∈ flip n ((keep n D C).image (· + D)), f x) =
      ∑ p ∈ keep n D C, f (n-(p+D)) := by
    unfold flip
    rw [image_image]
    apply sum_image
    intro x hx y hy he
    have := h x hx
    have := h y hy
    change n-(x+D)=n-(y+D) at he
    omega
  rw [nextC, sum_union (Disjoint.mono_left sdiff_subset hd.symm), hadd, ← hrem]
  rw [add_right_comm, sum_sdiff hs]

theorem moment {n D : ℕ} (g : Room n) (s : Step n D) {C : Finset ℕ} (r : ready n C) :
    ∑ d ∈ W n, (d:ℝ)*gain (nextC n D C) (B n) d =
      2 * ((B n).card:ℝ) * D * (keep n D C).card := by
  have _ := g
  have hb : fits n (B n) := fun _ h => (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  have hc : fits n C := fun _ h => (mem_Icc.mp (mem_filter.mp (r.1.1.1 h)).1).2
  have ha : fits n (nextC n D C) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact hc x (mem_sdiff.mp h).1
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact Nat.sub_le _ _
  have hbc : (B n).card = C.card := by
    have hm : 0 < 2*modN n := by have := s.mp; omega
    rw [← allResidues (B n) hm, ← allResidues C hm]
    exact sum_congr rfl r.1.2.1
  have hsize : ((nextC n D C).card:ℝ) = (B n).card := by
    rw [hbc]
    simpa using exchange (n:=n) (D:=D) C (fun _ => 1)
  have hsum : (∑ x ∈ nextC n D C, (x:ℝ)) + D * ((keep n D C).card:ℝ) =
      ∑ x ∈ B n, (x:ℝ) := by
    have he := exchange (n:=n) (D:=D) C (fun x => (x:ℝ))
    have hp : (∑ p ∈ keep n D C, ((n-p:ℕ):ℝ)) =
        (∑ p ∈ keep n D C, ((n-(p+D):ℕ):ℝ)) + (keep n D C).card * (D:ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun p h => ?_
      have := moveRange (mem_filter.mp h).1
      exact_mod_cast (show n-p = n-(p+D)+D by omega)
    have hs := congrArg (fun x : ℕ => (x:ℝ)) r.2.1
    simp only [Nat.cast_sum] at hs
    linarith only [he,hp,hs]
  simp only [gain,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    crossFirst ha ha,crossFirst hb hb,crossFirst ha hb,crossFirst hb ha,hsize]
  rw [← hsum]
  ring

end AsymG
