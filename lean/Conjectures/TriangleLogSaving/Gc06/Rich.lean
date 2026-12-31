import Conjectures.TriangleLogSaving.Gc06.Close

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
namespace TileC
open GreenTao Finset

def localRich (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (a b δ : ℝ) : Prop :=
    δ * (b-a) * N ≤ ∑ x : ZMod N, if a*N ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ b*N then f x else 0

private theorem shortCount {N : ℕ} [NeZero N] (A W : ℝ) (hw : 1 ≤ W) :
    ((univ.filter fun x : ZMod N => A ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ A + 3*W/4).card:ℝ)
      ≤ 2*W := by
  let X := univ.filter fun x : ZMod N => A ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ A + 3*W/4
  have lo (x) (hx : x ∈ X) : ⌈A⌉₊ ≤ x.val := Nat.ceil_le.mpr (mem_filter.mp hx).2.1
  have hc : X.card ≤ (range (⌊W⌋₊+1)).card := by
    refine card_le_card_of_injOn (fun x => x.val - ⌈A⌉₊) ?_ ?_
    · intro x hx
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [Nat.cast_sub (lo x hx)]
      linarith [(mem_filter.mp hx).2.2, Nat.le_ceil A]
    · intro x hx y hy h
      apply ZMod.val_injective
      have := lo x hx
      have := lo y hy
      change x.val - ⌈A⌉₊ = y.val - ⌈A⌉₊ at h
      omega
  rw [card_range] at hc
  change (X.card:ℝ) ≤ _
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  linarith [Nat.floor_le (by linarith : 0 ≤ W)]

private theorem shifts {N : ℕ} [NeZero N] (W : ℝ) (hw : W < N) (hp : 1 ≤ W) :
    W/4 ≤ ((univ.filter fun y : ZMod N => (y.val:ℝ) ≤ W/4).card:ℝ) := by
  have hv (i) (hi : i ∈ range (⌊W/4⌋₊+1)) : i < N := by
    have h : (i:ℝ) ≤ W/4 := (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (Nat.floor_le (by linarith))
    exact_mod_cast (by linarith : (i:ℝ) < N)
  have hc : (range (⌊W/4⌋₊+1)).card ≤
      (univ.filter fun y : ZMod N => (y.val:ℝ) ≤ W/4).card := by
    refine card_le_card_of_injOn (fun i => (i : ZMod N)) ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt (hv i hi)]
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans
        (Nat.floor_le (by linarith))
    · intro i hi j hj h
      simpa only [ZMod.val_natCast_of_lt (hv i hi), ZMod.val_natCast_of_lt (hv j hj)]
        using congrArg ZMod.val h
  rw [card_range] at hc
  refine le_trans ?_ (Nat.cast_le.mpr hc)
  push_cast
  exact (Nat.lt_floor_add_one _).le

private theorem oneShift {N : ℕ} [NeZero N] (A W δ : ℝ) (ha : 0 ≤ A) (hw : 1 ≤ W)
    (hb : A+W < N) (hd : 0 < δ) (f g : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hl : δ*W/2 ≤ ∑ z : ZMod N, if A+W/4 ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ A+3*W/4 then f z else 0)
    (hs : ((univ.filter fun z : ZMod N =>
      A ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ A+W ∧ δ/16 ≤ g z).card:ℝ) < δ*W/8)
    (y : ZMod N) (hy : (y.val:ℝ) ≤ W/4) :
    δ*W/4 ≤ ∑ x : ZMod N, (if A ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ A+3*W/4 then (1:ℝ) else 0) *
      (f (x+y) - g (x+y)) := by
  let P (x : ZMod N) := A ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ A+3*W/4
  let Q (z : ZMod N) := A ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ A+W ∧ δ/16 ≤ g z
  let I (z : ZMod N) := A+W/4 ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ A+3*W/4
  have hn : (0:ℝ) ≤ y.val := by positivity
  have hpt (x : ZMod N) :
      (if I (x+y) then f (x+y) else 0) - (if Q (x+y) then 1 else 0) -
        (if P x then δ/16 else 0) ≤
      (if P x then (1:ℝ) else 0) * (f (x+y) - g (x+y)) := by
    by_cases hx : P x
    · rw [ite_eq_left hx, ite_eq_left hx, one_mul]
      have hxy : A ≤ ((x+y).val:ℝ) ∧ ((x+y).val:ℝ) ≤ A+W := by
        have hlt : x.val+y.val < N := by
          exact_mod_cast (by linarith [hx.2] : (x.val:ℝ)+y.val < N)
        rw [ZMod.val_add_of_lt hlt, Nat.cast_add]
        constructor <;> linarith [hx.1, hx.2]
      by_cases hq : Q (x+y)
      · rw [ite_eq_left hq]
        split <;> linarith [(hg (x+y)).2, hf (x+y)]
      have ht : g (x+y) < δ/16 := lt_of_not_ge fun e => hq ⟨hxy.1,hxy.2,e⟩
      rw [ite_eq_right hq]
      split <;> linarith [hf (x+y)]
    · have hi : ¬ I (x+y) := by
        intro h
        have hle : y.val ≤ (x+y).val := by
          exact_mod_cast (by linarith [h.1] : (y.val:ℝ) ≤ (x+y).val)
        have eq := ZMod.val_sub hle
        rw [add_sub_cancel_right] at eq
        apply hx
        unfold P
        rw [eq, Nat.cast_sub hle]
        constructor <;> linarith [h.1,h.2]
      rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hi]
      split <;> norm_num
  have H := sum_le_sum (s := univ) fun x _ => hpt x
  erw [sum_sub_distrib, sum_sub_distrib,
    Equiv.sum_comp (Equiv.addRight y) (fun z => if I z then f z else 0),
    Equiv.sum_comp (Equiv.addRight y) (fun z => if Q z then (1:ℝ) else 0),
    ← sum_filter, ← sum_filter, ← sum_filter] at H
  simp only [sum_const, nsmul_eq_mul, mul_one] at H
  rw [← sum_filter] at hl
  refine le_trans ?_ H
  have hcard := mul_le_mul_of_nonneg_right (shortCount (N := N) A W hw) (by positivity : 0 ≤ δ/16)
  unfold I Q P
  linarith

theorem modelRich {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (a b : ℝ)
    (ha : 1/2 ≤ a) (hab : a < b) (hb : b ≤ 51/100) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∀ (r : ℕ), 2 ≤ r → ∀ f g : ZMod N → ℝ,
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      localRich N f ((3*a+b)/4) ((a+3*b)/4) δ →
      CutSmall r N (fun x => f x - g x) ε →
      (δ/8)*(b-a)*N ≤ ((univ.filter fun x : ZMod N =>
        a*N ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ b*N ∧ δ/16 ≤ g x).card:ℝ) := by
  have hp := sub_pos.mpr hab
  refine ⟨δ^2*(b-a)^2/32, by positivity, ⌈1/(b-a)⌉₊, ?_⟩
  intro N inst hN r hr f g hf hg hl hc
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let W := (b-a)*N
  let A := a*N
  have hw : 1 ≤ W := by
    rw [show W = (N:ℝ)*(b-a) by unfold W; ring]
    exact (div_le_iff₀ hp).mp (Nat.ceil_le.mp hN)
  have hA : 0 ≤ A := mul_nonneg (by linarith) hn.le
  have hB : A + W < N := by
    unfold A W
    nlinarith
  unfold localRich at hl
  rw [show ((3*a+b)/4)*N = A+W/4 by unfold A W; ring,
      show ((a+3*b)/4)*N = A+3*W/4 by unfold A W; ring,
      show δ * ((a+3*b)/4 - (3*a+b)/4) * N = δ*W/2 by unfold W; ring] at hl
  rw [show b*N = A+W by unfold A W; ring,
      show δ/8*(b-a)*N = δ*W/8 by unfold W; ring]
  by_contra! hs
  let X (x : ZMod N) : ℝ := if A ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ A+3*W/4 then 1 else 0
  let Y (y : ZMod N) : ℝ := if (y.val:ℝ) ≤ W/4 then 1 else 0
  have H := (le_abs_self _).trans (cutBox hr _ _ hc X Y
    (by intro x; unfold X; split <;> norm_num) (by intro y; unfold Y; split <;> norm_num))
  rw [sum_comm] at H
  have step (y : ZMod N) : Y y * (δ*W/4) ≤
      ∑ x : ZMod N, X x * Y y * (f (x+y) - g (x+y)) := by
    by_cases hy : (y.val:ℝ) ≤ W/4
    · simp only [Y, ite_eq_left hy, one_mul, mul_one]
      exact oneShift A W δ hA hw hB hd f g hf hg hl hs y hy
    simp only [Y, ite_eq_right hy, mul_zero, zero_mul, sum_const_zero, le_refl]
  have low := (sum_le_sum (s := univ) fun y _ => step y).trans H
  rw [← sum_mul] at low
  unfold Y at low
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at low
  have hw' : 0 < W := by linarith
  have hh := (mul_le_mul_of_nonneg_right (shifts (N := N) W (by linarith) hw)
    (by positivity : 0 ≤ δ*W/4)).trans low
  have eq : δ^2*(b-a)^2/32 * N^2 = δ^2*W^2/32 := by unfold W; ring
  rw [eq] at hh
  have ht := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le hd1) (sq_nonneg W)
  linarith [show 0 < δ*W^2 by positivity]

end TileC
