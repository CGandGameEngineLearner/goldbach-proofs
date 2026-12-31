import Mathlib
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


def sym (S : Finset ℤ) (w : ℤ → ℝ) := ∀ d : ℤ,
  (∑ x ∈ S, w (x+d)) = ∑ x ∈ S, w (x-d)

structure Corona (C : Finset ℤ) (a : ℤ) (E : Set ℤ) (p : ℕ) (r : ZMod p) : Prop where
  prime : p.Prime
  odd : Odd p
  nz : r ≠ 0
  left : (a : ZMod p) = -r
  right : ∀ x ∈ C, (x : ZMod p) = r
  hole : ∀ x ∈ E, (x : ZMod p) ≠ 0
  cover : ∀ t : ℤ, (∀ x ∈ C, x + t ∈ E) → t = 0

variable {C : Finset ℤ} {a : ℤ} {E : Set ℤ} {p : ℕ} {r : ZMod p}

theorem shift_step (h : Corona C a E p r) (w : ℤ → ℝ) (he : sym (insert a C) w)
    (z : ZMod p) (h₁ : ∀ x : ℤ, (x : ZMod p) = z → w x = 0)
    (h₂ : ∀ x : ℤ, (x : ZMod p) = -z → w x = 0) :
    ∀ d : ℤ, (d : ZMod p) = z+r → w (a-d) = ∑ x ∈ C, w (x+d) := by
  have : Fact p.Prime := ⟨h.prime⟩
  have hp : (2 : ZMod p) ≠ 0 := by
    have hk : 2 < p := by have := h.prime.two_le; obtain ⟨k,hk⟩ := h.odd; omega
    have := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hk)
    simpa using this
  have ha : a ∉ C := by
    intro h'
    apply h.nz
    exact (mul_eq_zero.mp (show (2 : ZMod p)*r = 0 by
      rw [two_mul, ← neg_eq_iff_add_eq_zero, ← h.left, h.right a h'])).resolve_left hp
  intro d hd
  have ht := he d
  rw [sum_insert ha, sum_insert ha, h₁ (a+d) (by push_cast; rw [h.left, hd];ring),
    sum_eq_zero (s := C) (f := fun x => w (x-d)) (fun x hx =>
       h₂ (x-d) (by push_cast; rw [h.right x hx, hd]; ring)), zero_add, add_zero] at ht
  exact ht.symm


private theorem shift_eval (h : Corona C a E p r) (w : ℤ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x, w x ≠ 0 → x ∈ E) (he : sym (insert a C) w)
    (z : ZMod p) (h₁ : ∀ x : ℤ, (x : ZMod p) = z → w x = 0)
    (h₂ : ∀ x : ℤ, (x : ZMod p) = -z → w x = 0) :
    (∀ x : ℤ, (x : ZMod p) = z+2*r → w x = if x = a then w a else 0) ∧
    (∀ x : ℤ, (x : ZMod p) = -(z+2*r) → w x = if x ∈ C then w a else 0) := by
  have ht := shift_step h w he z h₁ h₂
  have aux (x : ℤ) (hx : (x : ZMod p) = z+2*r) :
      w x = if x = a then w a else 0 := by
    split
    · exact congrArg w ‹x = a›
    by_contra hne
    have han := h.cover (a-x) (by
      intro y hy
      apply hs
      rw [show y+(a-x)=a-(x-y) by ring, ht _ (by push_cast; rw [hx,h.right y hy];ring)]
      apply ne_of_gt
      exact lt_of_lt_of_le (show 0 < w (y+(x-y)) by rw [show y+(x-y)=x by ring]; exact lt_of_le_of_ne (hw x) (Ne.symm hne))
        (single_le_sum (f := fun b => w (b+(x-y))) (fun b _ => hw _) hy))
    omega
  refine ⟨aux, ?_⟩
  intro x hx
  rw [show w x = ∑ y ∈ C, w (y+(a-x)) by
    simpa only [sub_sub_cancel] using ht (a-x) (by push_cast; rw [hx,h.left];ring)]
  calc
    _ = ∑ y ∈ C, if x = y then w a else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [aux _ (by push_cast; rw [h.right y hy, h.left, hx];ring)]
      split_ifs <;> first | rfl | omega
    _ = _ := by simp


private theorem ends (h : Corona C a E p r) (d : ℕ) (hd : d < p) (he : Even d) :
    (d : ZMod p)*r ≠ r ∧
    ((d : ZMod p)*r = -r → d+1=p) := by
  have : Fact p.Prime := ⟨h.prime⟩
  constructor
  · intro hr
    have hd' : (d : ZMod p) = 1 := mul_right_cancel₀ h.nz (hr.trans (one_mul _).symm)
    have ht := congrArg ZMod.val hd'
    have hon : (1:ℕ) < p := h.prime.one_lt
    rw [ZMod.val_natCast_of_lt hd, ← Nat.cast_one (R := ZMod p), ZMod.val_natCast_of_lt hon] at ht
    obtain ⟨k,hk⟩ := he
    omega
  · intro hr
    have hz : ((↑(d+1 : ℕ) : ZMod p))*r = 0 := by push_cast; rw [add_mul,hr,one_mul,neg_add_cancel]
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_right h.nz)
    have := Nat.le_of_dvd (by omega) hdiv
    omega

private theorem reps (h : Corona C a E p r) (u : ZMod p) :
    ∃ d : ℕ, d < p ∧ Even d ∧ (u = (d:ZMod p)*r ∨ u = -((d:ZMod p)*r)) := by
  have : Fact p.Prime := ⟨h.prime⟩
  let v := u/r
  have hv : (↑v.val : ZMod p)*r = u := by rw [ZMod.natCast_zmod_val]; exact div_mul_cancel₀ _ h.nz
  have hl := v.val_lt
  by_cases e : Even v.val
  · exact ⟨_,hl,e,Or.inl hv.symm⟩
  obtain ⟨k,hk⟩ := h.odd
  rw [Nat.even_iff] at e
  refine ⟨p-v.val, by omega, Nat.even_iff.mpr (by omega), Or.inr ?_⟩
  rw [Nat.cast_sub hl.le, ZMod.natCast_self, zero_sub,neg_mul, hv, neg_neg]

theorem solve (h : Corona C a E p r) (w : ℤ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x, w x ≠ 0 → x ∈ E) (he : sym (insert a C) w) :
    ∀ x, w x = if x ∈ insert a C then w a else 0 := by
  have step (k : ℕ) (hk : 2*k < p) :
      let t := ((↑(2*k : ℕ) : ZMod p))*r
      (∀ x : ℤ, (x : ZMod p) = t → w x = if x = a then w a else 0) ∧
      (∀ x : ℤ, (x : ZMod p) = -t → w x = if x ∈ C then w a else 0) := by
    induction k with
    | zero =>
      simp only [mul_zero, Nat.cast_zero, zero_mul, neg_zero]
      have hz (x : ℤ) (hx : (x : ZMod p) = 0) : w x = 0 :=
        by_contra fun hh => h.hole x (hs x hh) hx
      constructor
      · intro x hx; rw [hz x hx, ite_eq_right]; rintro rfl; exact h.nz (neg_eq_zero.mp (h.left.symm.trans hx))
      · intro x hx; rw [hz x hx, ite_eq_right]; intro h';exact h.nz ((h.right x h').symm.trans hx)
    | succ k ih =>
      have hl : 2*k < p := by omega
      obtain ⟨u,v⟩ := ih hl
      have hn : (↑(2*k : ℕ) : ZMod p)*r ≠ -r := by
        intro hi
        have := (ends h _ hl (even_two_mul k)).2 hi
        omega
      dsimp only
      rw [show (↑(2*(k+1) : ℕ) : ZMod p)*r = (↑(2*k : ℕ) : ZMod p)*r+2*r by push_cast;ring]
      refine shift_eval h w hw hs he _ ?_ ?_
      · intro x hx
        rw [u x hx, ite_eq_right]
        rintro rfl;exact hn (hx.symm.trans h.left)
      · intro x hx
        rw [v x hx, ite_eq_right]
        intro hc
        exact hn (neg_eq_iff_eq_neg.mp (hx.symm.trans (h.right x hc)))
  intro x
  obtain ⟨d,hd,hv,hx⟩ := reps h (x:ZMod p)
  have hn := (ends h d hd hv).1
  obtain ⟨k,rfl⟩ := hv
  rw [← two_mul] at hn hd hx
  rcases hx with hx|hx
  · rw [(step k hd).1 x hx]
    have hh : x ∉ C := fun hc => hn (hx.symm.trans (h.right x hc))
    simp [hh]
  · rw [(step k hd).2 x hx]
    have hh : x ≠ a := by
      rintro rfl; exact hn (neg_injective (hx.symm.trans h.left))
    simp [hh]

end Crown
