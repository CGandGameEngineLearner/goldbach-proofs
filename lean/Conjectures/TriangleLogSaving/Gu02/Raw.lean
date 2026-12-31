import Conjectures.TriangleLogSaving.Gu02.World

open Finset
open scoped Classical
noncomputable section
namespace ShiftR

variable {k h n m d e b : ℕ} {l t : ℝ}

private theorem collapse (w : Stage k h n m d e b) (p : ℕ) (hp : p ∣ 210) :
    ((root4 n m b).image fun a : ℤ => (a : ZMod p)) = {-(3*(n:ZMod p))} := by
  have hb : ((b*m:ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (dvd_mul_of_dvd_left (hp.trans w.wheel) _)
  have ht : (210:ZMod p) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 210 p).mpr hp
  have hr : (420:ZMod p) = 0 := by
    rw [show (420:ZMod p) = 210+210 by norm_num,ht,add_zero]
  simp only [root4, image_insert, image_singleton, Int.cast_neg, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, ht, hr, hb, add_zero, zero_sub]
  simp

private theorem six (w : Stage k h n m d e b) (p : ℕ) (hp : p.Prime) :
    ((root6 n m b).image fun a : ℤ => (a : ZMod p)).card < p := by
  by_cases h6 : 6 < p
  · exact lt_of_le_of_lt card_image_le (lt_of_le_of_lt (by
      unfold root6 root4
      grw [card_union_le, card_insert_le, card_insert_le, card_insert_le, card_insert_le]
      simp) h6)
  have hc : p = 2 ∨ p = 3 ∨ p = 5 := by
    have := hp.two_le
    interval_cases p <;> first | decide | contradiction
  rcases hc with rfl|rfl|rfl
  · have hn : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (even_iff_two_dvd.mp w.evenN)
    have hm : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (even_iff_two_dvd.mp w.evenM)
    rw [root6,image_union,collapse w 2 (by decide)]
    simp [hn,hm]
  · have hh : (h : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp w.h3
    have hs : (h : ZMod 3) = 1 ∨ (h : ZMod 3) = -1 := by
      exact (show ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1 by decide) _ hh
    rw [root6,image_union,collapse w 3 (by decide)]
    have hz : (3:ZMod 3) = 0 := by decide
    simp only [hz,zero_mul,neg_zero,image_insert,image_singleton,Int.cast_sub,Int.cast_add,
      Int.cast_natCast, w.nH, Nat.cast_mul]
    rw [union_eq_right.mpr (by
      rcases hs with hs|hs <;> simp [hs])]
    exact lt_of_le_of_lt (card_insert_le _ _) (by simp)
  · rw [root6,image_union,collapse w 5 (by decide)]
    grw [card_union_le,card_image_le,card_insert_le]
    simp

private theorem five (w : Stage k h n m d e b) (p : ℕ) (hp : p.Prime) :
    ((root5 n m b).image fun a : ℤ => (a : ZMod p)).card < p := by
  by_cases h5 : 5 < p
  · apply lt_of_le_of_lt card_image_le
    unfold root5 root4
    grw [card_insert_le,card_insert_le,card_insert_le,card_insert_le]
    simpa using h5
  have hd : p ∣ 210 := by
    have := hp.two_le
    interval_cases p <;> first | decide | contradiction
  rw [root5,image_insert,collapse w p hd]
  by_cases he : p = 2
  · subst p
    have hn : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (even_iff_two_dvd.mp w.evenN)
    have hm : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (even_iff_two_dvd.mp w.evenM)
    simp [hn,hm,show (210:ZMod 2) = 0 by decide]
  · grw [card_insert_le,card_singleton]
    have := hp.two_le
    omega

private theorem rawOdd (g : FieldG k h n l t) (x : ℕ) (hx : l < Real.log x.minFac) :
    Odd x := by
  by_contra ho
  have he : 2 ∣ x := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
  have hm : (x.minFac:ℝ) ≤ 2 := by
    exact_mod_cast Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) he
  have hu := Real.log_le_sub_one_of_pos (show 0 < (x.minFac:ℝ) by
    exact_mod_cast Nat.minFac_pos x)
  linarith [g.level]

private theorem rawSw (w : Stage k h n m d e b) (g : FieldG k h n l t) (x : ℕ)
    (hx : x ∈ smallF n l (root4 n m b)) : sw n m b l x := by
  obtain ⟨hr,hf⟩ := mem_filter.mp hx
  obtain ⟨hl,hh⟩ := mem_Icc.mp hr
  have hmn : 100000*m ≤ n := by rw [w.nH,mul_comm]; exact Nat.mul_le_mul_left m w.high
  have := w.hu
  have := w.npos
  have h1 := hf (-(3*(n:ℤ))) (by simp [root4])
  have h2 := hf ((210:ℤ)-3*n) (by simp [root4])
  have h3 := hf ((210:ℤ)+↑(b*m)-3*n) (by simp [root4])
  have h4 := hf ((420:ℤ)+↑(b*m)-3*n) (by simp [root4])
  rw [show ((x:ℤ) + -(3*(n:ℤ))).natAbs = 3*n-x by omega] at h1
  rw [show ((x:ℤ) + ((210:ℤ)-3*n)).natAbs = 3*n-(x+210) by omega] at h2
  rw [show ((x:ℤ) + ((210:ℤ)+↑(b*m)-3*n)).natAbs = 3*n-(x+210+b*m) by omega] at h3
  rw [show ((x:ℤ) + ((420:ℤ)+↑(b*m)-3*n)).natAbs = 3*n-(x+420+b*m) by omega] at h4
  refine ⟨⟨by omega,by omega,?_⟩,h1,h2,h3,h4⟩
  obtain ⟨i,hi⟩ := rawOdd g _ h1
  obtain ⟨j,hj⟩ := w.evenN
  rw [Nat.odd_iff]
  omega

private theorem rawGood (w : Stage k h n m d e b) (g : FieldG k h n l t) (x : ℕ)
    (hx : x < n) (hu : l < Real.log (n+x).minFac) : goodA n l x := by
  refine ⟨hx,?_,hu⟩
  obtain ⟨i,hi⟩ := rawOdd g _ hu
  obtain ⟨j,hj⟩ := w.evenN
  rw [Nat.odd_iff]
  omega

theorem raw (k h n m d e b : ℕ) (l t : ℝ) (w : Stage k h n m d e b) (g : FieldG k h n l t) :
    let R := smallF n l (root4 n m b)
    let S := smallF n l (root6 n m b)
    let Z := smallF n l (root5 n m b)
    let U := smallF n l {(n:ℤ)}
    (100000*(n:ℝ) ≤ t^100*R.card ∧ ∀ x ∈ R, sw n m b l x) ∧
    (100000*(n:ℝ) ≤ t^150*S.card ∧ ∀ x ∈ S, both n m b l x) ∧
    (100000*(n:ℝ) ≤ t^125*Z.card ∧ ∀ x ∈ Z, extra n m b l x) ∧
    (100000*(n:ℝ) ≤ t^25*U.card ∧ ∀ x ∈ U, goodA n l x) := by
  have hmn : 100000*m ≤ n := by rw [w.nH,mul_comm]; exact Nat.mul_le_mul_left m w.high
  have := w.hu
  have := w.npos
  have room (x : ℕ) (hl : n < 8*x) (hu : 5*x ≤ n) (a : ℤ) (ha : a ∈ root4 n m b) :
      ((x:ℤ)+a).natAbs ≠ 1 := by
    simp only [root4, mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> omega
  refine ⟨⟨?_,rawSw w g⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · refine g.lo 4 (by decide) (by decide) (root4 n m b) ?_ ?_ room
    · unfold root4
      grw [card_insert_le,card_insert_le,card_insert_le]
      simp
    · intro p hp
      exact lt_of_le_of_lt (card_le_card (image_mono _ (show root4 n m b ⊆ root6 n m b from
        subset_union_left))) (six w p hp)
  · refine g.lo 6 (by decide) (by decide) (root6 n m b) ?_ (six w) ?_
    · unfold root6 root4
      grw [card_union_le,card_insert_le,card_insert_le,card_insert_le,card_insert_le]
      simp
    · intro x hl hu a ha
      simp only [root6,mem_union,mem_insert,mem_singleton] at ha
      rcases ha with ha|rfl|rfl
      · exact room x hl hu a ha
      · omega
      · omega
  · intro x hx
    obtain ⟨hr,hf⟩ := mem_filter.mp hx
    have hs := rawSw w g x (mem_filter.mpr ⟨hr,fun a ha => hf a (mem_union_left _ ha)⟩)
    obtain ⟨hl,hh⟩ := mem_Icc.mp hr
    have h1 := hf ((n:ℤ)-m) (by simp [root6])
    have h2 := hf ((n:ℤ)+m) (by simp [root6])
    rw [show ((x:ℤ)+((n:ℤ)-m)).natAbs = n+(x-m) by omega] at h1
    rw [show ((x:ℤ)+((n:ℤ)+m)).natAbs = n+(x+m) by omega] at h2
    exact ⟨hs,rawGood w g _ (by omega) h1,rawGood w g _ (by omega) h2⟩
  · refine g.lo 5 (by decide) (by decide) (root5 n m b) ?_ (five w) ?_
    · unfold root5 root4
      grw [card_insert_le,card_insert_le,card_insert_le,card_insert_le]
      simp
    · intro x hl hu a ha
      rcases mem_insert.mp ha with rfl|ha
      · omega
      · exact room x hl hu a ha
  · intro x hx
    obtain ⟨hr,hf⟩ := mem_filter.mp hx
    have hs := rawSw w g x (mem_filter.mpr ⟨hr,fun a ha => hf a (mem_insert_of_mem ha)⟩)
    obtain ⟨hl,hh⟩ := mem_Icc.mp hr
    have h1 := hf ((n:ℤ)+210+↑(b*m)) (by simp [root5])
    rw [show ((x:ℤ)+((n:ℤ)+210+↑(b*m))).natAbs = n+(x+210+b*m) by omega] at h1
    exact ⟨hs,rawGood w g _ (by omega) h1⟩
  · refine g.lo 1 (by decide) (by decide) {(n:ℤ)} (by simp) ?_ ?_
    · intro p hp
      simpa using hp.one_lt
    · intro x _ _ a ha
      rw [mem_singleton.mp ha]
      omega
  · intro x hx
    obtain ⟨hr,hf⟩ := mem_filter.mp hx
    obtain ⟨hl,hh⟩ := mem_Icc.mp hr
    have h1 := hf n (by simp)
    rw [show ((x:ℤ)+n).natAbs = n+x by omega] at h1
    exact rawGood w g x (by omega) h1

end ShiftR
