import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Tables
-- SPDX-License-Identifier: Apache-2.0

/-
SPDX-License-Identifier: Apache-2.0
Counting simultaneous prescriptions of all block primes. Projections
onto the degree parameters and the prime table can be counted separately.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter
open FlatThree

abbrev Trial (n L : ℕ) := Box L × Row n

def trials (n L : ℕ) : Finset (Trial n L) := univ ×ˢ rows n

variable {n L : ℕ} {e e' : Trial n L} {S B : Block} {P : Family}
  {m : Box L → I → ℕ} {r : Block → R}

def stamp (m : Box L → I → ℕ) (e : Trial n L) (B : Block) :=
  stone (m e.1) (readRow e.2) B

def matchesAll (n : ℕ) (m : Box L → I → ℕ) (P : Family) (r : Block → R) :=
  (trials n L).filter fun e => ∀ B ∈ P, stamp m e B = r B

theorem trial_mem : e ∈ trials n L ↔ e.2 ∈ rows n := by simp [trials]

theorem trials_card (n L : ℕ) :
    (trials n L).card = Fintype.card (Box L) * (rows n).card := by
  rw [trials,card_product,card_univ]

theorem Frame.box_ne (h : Frame n L) : Nonempty (Box L) :=
  ⟨fun _ => ⟨0,h.pos⟩⟩

theorem Frame.trials_pos (h : Frame n L) (s : Supply n) : 0 < (trials n L).card := by
  obtain ⟨v,hv⟩ := s.rows
  obtain ⟨x⟩ := h.box_ne
  exact card_pos.mpr ⟨(x,v),trial_mem.mpr hv⟩

theorem stamp_degree (a : ∀ x, Labels n S (m x)) (t : Tiling S P)
    (h : e ∈ matchesAll n m P r) (hb : B ∈ P) :
    degreeOf (m e.1) B = (r B).natDegree := by
  obtain ⟨hv,he⟩ := mem_filter.mp h
  rw [← he B hb,stamp,(a e.1).deg (rowTable (trial_mem.mp hv)) (t.sub hb) (t.pos _ hb)]

theorem Offset.projection (a : ∀ x, Labels n S (m x)) (u : Offset S m)
    (hr : 0 ∈ S) (t : Tiling S P) (r : Block → R) :
    ((matchesAll n m P r).image Prod.fst).card * L^(P.card-1) ≤ Fintype.card (Box L) := by
  refine u.fibre hr t _ fun x hx y hy B hb => ?_
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨e',he',rfl⟩ := mem_image.mp hy
  exact (stamp_degree a t he hb).trans (stamp_degree a t he' hb).symm

theorem rows_projection (a : ∀ x, Labels n S (m x)) (s : Supply n) (t : Tiling S P)
    (h : e ∈ matchesAll n m P r) :
    ((matchesAll n m P r).image Prod.snd).card * 3^n ≤ (rows n).card * (2*n)^P.card := by
  have hv := trial_mem.mp (mem_filter.mp h).1
  refine (a e.1).tableCount s t hv _ ?_ ?_
  · intro v hu
    obtain ⟨e',he',rfl⟩ := mem_image.mp hu
    exact trial_mem.mp (mem_filter.mp he').1
  intro v hu B hb
  obtain ⟨e',he',rfl⟩ := mem_image.mp hu
  have hx : degreeOf (m e.1) B = degreeOf (m e'.1) B :=
    (stamp_degree a t h hb).trans (stamp_degree a t he' hb).symm
  change readRow e'.2 (degreeOf (m e.1) B) = stamp m e B
  rw [hx,(mem_filter.mp h).2 _ hb]
  exact (mem_filter.mp he').2 _ hb

theorem match_estimate (a : ∀ x, Labels n S (m x)) (u : Offset S m)
    (s : Supply n) (t : Tiling S P) (r : Block → R) :
    (matchesAll n m P r).card * (L^(P.card-1)*3^n) ≤ (trials n L).card * (2*n)^P.card := by
  let E := matchesAll n m P r
  rcases E.eq_empty_or_nonempty with h|⟨e,he⟩
  · unfold E at h; rw [h,card_empty,zero_mul]; exact Nat.zero_le _
  have hs : E ⊆ E.image Prod.fst ×ˢ E.image Prod.snd :=
    fun e he' => mem_product.mpr ⟨mem_image_of_mem _ he',mem_image_of_mem _ he'⟩
  have h₁ := card_le_card hs
  rw [card_product] at h₁
  have h₂ := u.projection a (a e.1).root t r
  have h₃ := rows_projection a s t he
  apply (Nat.mul_le_mul_right _ h₁).trans
  rw [mul_mul_mul_comm,trials_card,mul_assoc (Fintype.card (Box L))]
  exact Nat.mul_le_mul h₂ h₃

def rangeBound : ℕ := 2*1006202^4

theorem range_cost (h : Frame n L) {j : ℕ} (hj : 1 ≤ j) (hl : j ≤ 5) :
    (2*n)^j ≤ rangeBound * (L^(j-1)*n) := by
  have h₁ : 2*n ≤ 1006202*L := by have := h.hi; omega
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 1006202) (by omega : j-1 ≤ 4)
  have h₃ := Nat.pow_le_pow_left h₁ (j-1)
  rw [mul_pow 1006202 L] at h₃
  calc
    _ = (2*n)^(j-1)*(2*n) := by rw [← pow_succ,Nat.sub_add_cancel hj]
    _ ≤ (1006202^4*L^(j-1))*(2*n) :=
      Nat.mul_le_mul_right _ (h₃.trans (Nat.mul_le_mul_right _ h₂))
    _ = _ := by unfold rangeBound; ring

theorem Frame.match_bound (h : Frame n L) (a : ∀ x, Labels n S (m x)) (u : Offset S m)
    (s : Supply n) (t : Tiling S P) (r : Block → R) :
    (matchesAll n m P r).card * (primes n).card ≤ (trials n L).card * rangeBound := by
  obtain ⟨x⟩ := h.box_ne
  obtain ⟨B,hb,_⟩ := t.cover (a x).root
  have hj := card_pos.mpr (show P.Nonempty from ⟨B,hb⟩)
  have hl : P.card ≤ 5 := t.count.trans (by simpa [I] using card_le_univ S)
  have e := match_estimate a u s t r
  have hn := (a x).pos
  have h₁ := Nat.mul_le_mul_left (L^(P.card-1)) (primes_max hn)
  have h₂ := Nat.mul_le_mul_left (trials n L).card (range_cost h hj hl)
  apply Nat.le_of_mul_le_mul_right (c := L^(P.card-1)*n) _ (Nat.mul_pos (Nat.pow_pos h.pos) hn)
  rw [mul_assoc,mul_left_comm (primes n).card,mul_assoc]
  exact (Nat.mul_le_mul_left _ h₁).trans (e.trans h₂)

end GenThree.Counter
