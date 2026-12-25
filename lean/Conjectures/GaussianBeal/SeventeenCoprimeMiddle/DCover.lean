import Conjectures.GaussianBeal.SeventeenCoprimeMiddle.Core
import Conjectures.GaussianBeal.SeventeenCoprimeMiddle.XCover

noncomputable section

namespace SeventeenCoprimeMiddleMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

/-! ### Section 5b: Local estimates and global bound for D-cover -/

private lemma localPN_D_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0) (ht : VExact p.val (x ^ 2 - y ^ 2) 0) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
  have h1 := OrderTriple.square_unit hx hp2
  have h2 := OrderTriple.square_unit hy hp2
  obtain ⟨ha, hb⟩ := OrderTriple.unit_add_sub h1 h2 ht
  apply localPN_zeros ha.val hb.val
  intro z hz
  have hzu : JExact (z ^ 3) 0 0 := by rw [hz]; simpa using ha.div hb
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1z : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hz, show (x + y) / (x - y) - 1 = 2 * y / (x - y) by field_simp [hb.val.ne]; ring]
      simpa using ((OrderTriple.two_unit hp2).mul h2.val).div hb.val
    exact net_three_unit_pn hw hp3 hzu h1z
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

private lemma localPN_D_away_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hm : 3 ≤ m) (hy : JExact (y ^ 2) 0 0)
    (ht : JExact (x ^ 2 - y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2u : VExact p.val (2 : PadicAlgCl p.val) 0 := OrderTriple.two_unit hp2
  have hfar : ∀ {a b : ℝ}, JExact (x + y) a (a - 1) → JExact (x - y) b (b - 1) →
      min a b = 0 → 3 ≤ |a - b| →
      LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
    intro a b ha hb hmin hab
    refine localPN_given ha.val hb.val (r := if p.val = 3 then -19 / 110 else 0) ?_ (by simp [hmin])
    intro z hz
    have hzu : JExact (z ^ 3) (a - b) (a - b - 1) := by rw [hz]; exact ha.div_loss hb
    by_cases hp3 : p.val = 3
    · simp only [hp3, ↓reduceIte]
      have h := net_off_pn (p := p) (m := a - b) (D := 1) (d := -1 / 2) hw hzu
        (fun _ h0 => by rw [h0, abs_zero] at hab; linarith)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; norm_num)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; linarith)
      simpa [show (19 : ℝ) / 55 * (-1 / 2) = -19 / 110 by norm_num] using h
    · simp only [hp3, ↓reduceIte]
      have h := net_off_pn (p := p) (m := a - b) (D := 1) (d := 0) hw hzu
        (fun h => (hp3 h).elim)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3])
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; linarith)
      simpa using h
  rcases ht.peel_sq (OrderTriple.root_square hy) h2u (by linarith) (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩
  · exact hfar (by simpa using ha) (by simpa using hb) (min_eq_left (by linarith))
      (le_trans (by linarith) (neg_le_abs _))
  · exact hfar (by simpa using ha) (by simpa using hb) (min_eq_right (by linarith))
      (le_trans (by linarith) (le_abs_self _))

private lemma localPN_D_short_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hm : 17 ≤ m) (hx : JExact (x ^ 2) 0 0)
    (hy : JExact (y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (2 * rC * m) := by
  have hmR : (17 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((m : ℝ) / 2) := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := hvx.add_of_lt hvy.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound (by linarith)
  have hr2 : JExact ((y / x) ^ 2) m ((m : ℝ) - 1) := by
    rw [div_pow]; simpa only [sub_zero] using hy.div_loss (hx.mono (by norm_num))
  have hr : JExact (y / x) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (y / x) / (1 - y / x)) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (y / x)) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (1 - y / x) 0 (0 - 1) :=
      (JExact.one.sub_of_lt hr.bound (by linarith)).mono (le_min (by norm_num) (by linarith))
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - 1) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    rw [hz, show (x + y) / (x - y) - 1 = 2 * (y / x) / (1 - y / x) by
      have h1ne : 1 - y / x ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
      field_simp [hb.ne, hvx.ne, h1ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · have hch := Neighbours.chart_three hw hp3 (b := true) hzb (by linarith)
    rw [show OrderTriple.contact3 true ((m : ℝ) / 2) = (m : ℝ) / 2 - 3 / 2 by
          norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
        show OrderTriple.extra true = 1 / 2 by rfl] at hch
    have hbid := bid_short_rate (p := p) (c := (m : ℝ) / 2 - 3 / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold rC; linarith)
  · have hch := Neighbours.chart_ordinary hw hp3 (b := true) hzb (by linarith)
    have hbid := bid_short_rate (p := p) (c := (m : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold rC; linarith)

private lemma localPN_D_long_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) (5 * k : ℕ) (((5 * k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (5 * k : ℕ) - (if p.val = 3 ∧ k = 1 then 10 * rB + 19 / 110 else 0)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5k : ((5 * k : ℕ) : ℝ) = 5 * k := by push_cast; ring
  have hvx : VExact p.val x ((5 * k : ℝ) / 2) := by
    rw [h5k] at hx; simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  have hr2 : JExact ((x / y) ^ 2) (5 * (k : ℝ)) (5 * (k : ℝ) - 1) := by
    rw [h5k] at hx; rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (x / y) / (x / y - 1)) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (x / y)) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (x / y - 1) 0 (0 - 1) := by
      rw [show x / y - 1 = -(1 - x / y) by ring]
      exact ((JExact.one.sub_of_lt hr.bound (by linarith)).mono
        (le_min (by norm_num) (by linarith))).neg
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - Shape.ε false) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    rw [hz, sub_neg_eq_add,
        show (x + y) / (x - y) + 1 = 2 * (x / y) / (x / y - 1) by
          field_simp [hb.ne, hvy.ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [hp3, and_self, ↓reduceIte]
      have hzu : JExact (z ^ 3) 0 0 := by
        have h1 : JBound (z ^ 3 - (-1)) (5 / 2) (5 / 2 - 1) := by
          simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, mul_one] at hzb
          exact hzb
        have h2 := JExact.one.neg.add_of_lt h1 (by norm_num)
        rw [show -1 + (z ^ 3 - -1) = z ^ 3 by ring] at h2
        exact h2.mono (by norm_num)
      have h1z : VExact p.val (z ^ 3 - 1) 0 := by
        have h1 : VBound p.val (z ^ 3 + 1) (5 / 2) := by
          simpa [Shape.ε, sub_neg_eq_add] using hzb.val
        have h2 := (OrderTriple.two_unit hp2).neg.add_of_lt h1 (by norm_num)
        rwa [show -(2 : PadicAlgCl p.val) + (z ^ 3 + 1) = z ^ 3 - 1 by ring] at h2
      have hnet := net_three_unit_pn hw hp3 hzu h1z
      have heq : 2 * rB * ((5 * 1 : ℕ) : ℝ) - (10 * rB + 19 / 110) = -19 / 110 := by
        push_cast; ring
      rwa [heq]
    · simp only [hk1, and_false, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hch := Neighbours.chart_three hw hp3 (b := false) hzb (by linarith)
      rw [show OrderTriple.contact3 false (5 * (k : ℝ) / 2) = 5 * (k : ℝ) / 2 - 1 / 2 by
            simp [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      have hbid := bid_long9_rate (p := p) (c := 5 * (k : ℝ) / 2 - 1 / 2) (by linarith)
      exact hch.net (by linarith) (by linarith) hbid (by rw [h5k]; unfold rB; linarith)
  · simp only [hp3, false_and, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long_rate (p := p) (c := 5 * (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by rw [h5k]; unfold rB; linarith)

private lemma localPN_D_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k)
    (hx : JExact (x ^ 2) ((5 * k : ℕ) / 2 : ℝ) ((5 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y) (rB * (5 * k : ℕ) - 59 / 220) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5k : ((5 * k : ℕ) : ℝ) / 2 = 5 * (k : ℝ) / 2 := by push_cast; ring
  rw [h5k] at hx
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x (5 * (k : ℝ) / 4) := by
    have h := hx.val.of_pow (by decide : 2 ≠ 0)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  let D : ℝ := if Even k then 1 else 3 / 2
  have hr2 : JExact ((x / y) ^ 2) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) := by
    rw [div_pow]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) from hx).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hr : JExact (x / y) (5 * (k : ℝ) / 4) (5 * (k : ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (x / y)) (5 * (k : ℝ) / 4 + 1) (5 * (k : ℝ) / 4 - D) := by
    have h := h2J.mul hr
    have h1 : (1 : ℝ) + 5 * (k : ℝ) / 4 = 5 * (k : ℝ) / 4 + 1 := by ring
    rw [h1] at h
    exact h.mono (le_min (by linarith) (by dsimp [D]; split <;> linarith))
  have hrm1 : JExact (x / y - 1) 0 (min 0 (5 * (k : ℝ) / 4 - D - 1)) := by
    rw [show x / y - 1 = -(1 - x / y) by ring]
    exact (JExact.one.sub_of_lt hr.bound (by linarith)).neg
  have hfrac : JExact (2 * (x / y) / (x / y - 1)) (5 * (k : ℝ) / 4 + 1) (5 * (k : ℝ) / 4 - D) := by
    have h := h2r.div hrm1
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min (0 : ℝ) (5 * (k : ℝ) / 4 - D - 1) :=
      le_min (by dsimp [D]; split <;> linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 + 1 = 2 * (x / y) / (x / y - 1) := by
    rw [hz]; field_simp [hb.ne, hvy.ne]; ring
  by_cases hk1 : k = 1
  · subst hk1
    have hnotE : ¬ Even (1 : ℕ) := by decide
    have hD1 : D = 3 / 2 := by simp [D, hnotE]
    rw [hD1] at hfrac
    have hzu : JExact (z ^ 3) 0 (-1 / 4) := by
      have h1 := JExact.one.neg.add_of_lt hfrac.bound (by norm_num)
      rw [show -1 + 2 * (x / y) / (x / y - 1) = z ^ 3 by linear_combination -hzeq] at h1
      exact h1.mono (by norm_num)
    have hnet := net_two_unit_pn hw hp hzu (by norm_num)
    obtain ⟨s, c, d, r, a, hc, h1, h2, h3, h4⟩ := hnet
    exact ⟨s, c, d, r, a, hc, h1, h2, h3, le_trans (by unfold rB; norm_num) h4⟩
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    let meff : ℝ := 5 * (k : ℝ) / 4 - (D - 1)
    have hmeff_ge : 5 / 2 ≤ meff := by
      dsimp [meff, D]
      split_ifs with hev
      · linarith
      · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
        linarith
    have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by dsimp [meff, D]; split <;> linarith) (by dsimp [meff]; linarith)
    have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
    have hbid := bid_long_rate (p := p) (c := meff) hmeff_ge
    refine hch.net (by linarith) (by linarith) hbid ?_
    have h5kN : ((5 * k : ℕ) : ℝ) = 5 * k := by push_cast; ring
    rw [h5kN]; unfold rB; dsimp [meff, D]; split_ifs <;> linarith

private lemma localPN_D_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0)
    (hdiff : JExact (x ^ 2 - y ^ 2) ((3 * k : ℕ) / 2 : ℝ)
      ((3 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (x + y) (x - y) (-59 / 220) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3k : ((3 * k : ℕ) : ℝ) / 2 = 3 * (k : ℝ) / 2 := by push_cast; ring
  rw [h3k] at hdiff
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  let r := x / y
  let D : ℝ := if Even k then 1 else 3 / 2
  have hr2_unit : JExact (r ^ 2) 0 0 := by rw [div_pow]; simpa using hx.div hy
  have hrm1_sq : JExact (r ^ 2 - 1) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) := by
    have heq : r ^ 2 - 1 = (x ^ 2 - y ^ 2) / y ^ 2 := by
      dsimp [r]; rw [div_pow, sub_div, div_self hy.val.ne]
    rw [heq]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2 - y ^ 2) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) from hdiff).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  by_cases hk1 : k = 1
  · subst hk1
    have hnotE : ¬ Even (1 : ℕ) := by decide
    have hD1 : D = 3 / 2 := by simp [D, hnotE]
    rw [hD1] at hrm1_sq
    norm_num at hrm1_sq
    have h34 : VExact p.val (r - 1) (3 / 4) ∧ VExact p.val (r + 1) (3 / 4) := by
      have hprod : VExact p.val ((r - 1) * (r + 1)) (3 / 2) := by
        rw [show (r - 1) * (r + 1) = r ^ 2 - 1 by ring]; exact hrm1_sq.val
      obtain ⟨v, hv⟩ := VExact.exists (p := p.val) (left_ne_zero_of_mul hprod.ne)
      have hv_lt : v < 1 := by
        by_contra! hge
        have hb2 : VBound p.val (r + 1) 1 := by
          rw [show r + 1 = (r - 1) + 2 by ring]; exact (hv.bound.mono hge).add h2val.bound
        have := hprod.bound_iff.mp ((hv.bound.mono hge).mul hb2)
        linarith
      have hv2 : VExact p.val (r + 1) v := by
        rw [show r + 1 = (r - 1) + 2 by ring]; exact hv.add_of_lt h2val.bound hv_lt
      have heq := (hv.mul hv2).unique hprod
      have hv34 : v = 3 / 4 := by linarith
      subst hv34; exact ⟨hv, hv2⟩
    have hxy_p : VExact p.val (x + y) (3 / 4) := by
      rw [show x + y = y * (r + 1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul h34.2
    have hxy_m : VExact p.val (x - y) (3 / 4) := by
      rw [show x - y = y * (r - 1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul h34.1
    refine localPN_given hxy_p hxy_m (r := -57 / 110) ?_ (by norm_num)
    intro z hz
    have hrJ : JExact r 0 (-1) := by simpa using OrderTriple.root_square hr2_unit
    have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
    have hrm1J : JExact (r - 1) (3 / 4) (-1) :=
      (hrJ.bound.sub (JExact.one.bound.mono le_rfl (by norm_num))).exact h34.1
    have hq : JExact (2 / (r - 1)) (1 / 4) (-3 / 2) := by
      have h := h2J.div hrm1J
      rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have hzu : JExact (z ^ 3) 0 (-3 / 2) := by
      rw [hz, show (x + y) / (x - y) = 1 + 2 / (r - 1) by
        dsimp [r]; field_simp [hxy_m.ne, hvy.ne, h34.1.ne]; ring]
      exact (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
    have hnet := net_two_unit_pn hw hp hzu (by norm_num)
    convert hnet using 1; norm_num
  · have hk2 : 2 ≤ k := by omega
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hD_lt : D + 1 < 3 * (k : ℝ) / 2 := by
      dsimp [D]
      split_ifs with hev
      · linarith
      · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
        linarith
    have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
    have hpeel : (JExact (r - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (r + 1) 1 0) ∨
        (JExact (r + 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (r - 1) 1 0) := by
      have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) →
          ‖t - 1‖ ≤ ‖t + 1‖ →
          JExact (t - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (t + 1) 1 0 := by
        intro t ht hle
        have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
          rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg, max_eq_left hle])
        have hnear : VBound p.val (t - 1) (3 * (k : ℝ) / 2 - 1) := by
          apply h2val.cancel_left; rw [add_sub_cancel]
          apply ht.val.bound.of_norm_le
          rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
          exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
        have htp : VExact p.val (t + 1) 1 := by
          rw [show t + 1 = 2 + (t - 1) by ring]; exact h2val.add_of_lt hnear (by linarith)
        have htm : VExact p.val (t - 1) (3 * (k : ℝ) / 2 - 1) := by
          have h := ht.val.div htp
          rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by have := htp.ne; field_simp; ring] at h
          exact h
        have hjb := (ht.bound.mono (by linarith : 3 * (k : ℝ) / 2 - D + 1 ≤ 3 * (k : ℝ) / 2)
          (by linarith)).peel_one (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
          le_rfl (hnear.mono (by linarith)) (by linarith)
        have htmJ : JExact (t - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) :=
          ((hjb.tighten htm.bound).mono le_rfl (by linarith)).exact htm
        have htpJ : JExact (t + 1) 1 0 := by
          have h2J : JBound (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).tighten h2val.bound
          have hsumJ := h2J.add (htmJ.bound.mono (by linarith) (by linarith))
          rw [show (2 : PadicAlgCl p.val) + (t - 1) = t + 1 by ring] at hsumJ
          exact hsumJ.exact htp
        exact ⟨htmJ, htpJ⟩
      rcases le_total ‖r - 1‖ ‖r + 1‖ with hle | hle
      · exact Or.inl (haux r hrm1_sq hle)
      · right
        have h := haux (-r) (by rwa [neg_sq])
          (by rw [show -r - 1 = -(r + 1) by ring, show -r + 1 = -(r - 1) by ring,
              norm_neg, norm_neg]; exact hle)
        exact ⟨by rw [show r + 1 = -(-r - 1) by ring]; exact h.1.neg,
               by rw [show r - 1 = -(-r + 1) by ring]; exact h.2.neg⟩
    have hfinish : ∀ {a b : ℝ}, JExact (r + 1) a (a - D) → JExact (r - 1) b (b - D) →
        min a b = 1 → |a - b| = 3 * (k : ℝ) / 2 - 2 → LocalPN p w (x + y) (x - y) (-59 / 220) := by
      intro a b ha hb hmin hab
      have hxy_p : VExact p.val (x + y) a := by
        rw [show x + y = y * (r + 1) by dsimp [r]; field_simp [hvy.ne]]
        simpa using hvy.mul ha.val
      have hxy_m : VExact p.val (x - y) b := by
        rw [show x - y = y * (r - 1) by dsimp [r]; field_simp [hvy.ne]]
        simpa using hvy.mul hb.val
      refine localPN_given hxy_p hxy_m (r := 19 / 55 * (-2 / 3)) ?_ ?_
      · intro z hz
        have hzu : JExact (z ^ 3) (a - b) (a - b - D) := by
          rw [hz, show (x + y) / (x - y) = (r + 1) / (r - 1) by
            dsimp [r]; field_simp [hvy.ne, hb.val.ne]]
          exact ha.div_loss hb
        refine net_off_pn (p := p) (m := a - b) (D := D) (d := -2 / 3) hw hzu
          (fun h => by omega) ?_ ?_
        · simp [Shape.vd, Shape.wild, Shape.n, hp]; norm_num
        · simp [Shape.vd, Shape.wild, Shape.n, hp, hab]
          dsimp [D]; split_ifs with hev
          · linarith
          · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
            have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
            linarith
      · rw [hmin]; norm_num
    rcases hpeel with ⟨hm, hp1⟩ | ⟨hp1, hm⟩
    · exact hfinish (hp1.mono (by linarith)) hm (min_eq_left (by linarith))
        (by rw [abs_of_nonpos (by linarith)]; ring)
    · exact hfinish hp1 (hm.mono (by linarith)) (min_eq_right (by linarith))
        (by rw [abs_of_nonneg (by linarith)]; ring)

lemma ineq_D {a b c : GaussianInt} {n : ℕ} (hn : 17 ≤ n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hc2 : ¬ 2 ∣ gN c) (hc_re : ¬ (2 : ℤ) ∣ (c ^ n).re) (hc_im : (2 : ℤ) ∣ (c ^ n).im)
    (heqn : a ^ 3 + b ^ 5 = c ^ n)
    (hno_neg : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ 5) = (r : Qbar) * embG i hi (c ^ n)) :
    rC * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ 5) : ℝ) -
      (59 / 220) * log 2 - (10 * rB + 19 / 110) * log 3 ≤
      log 2 / 2 + log (Real.sqrt (gN (b ^ 5) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6 +
        log 3 / 4 - 0.3028927 := by
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Shape.Root, Shape.e] using hi)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ 5)) (show 0 < 2 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 2 by decide)
  let A : Bool → Qbar := fun e => x e + y e
  let B : Bool → Qbar := fun e => x e - y e
  have hne : ∀ e : Bool, A e ≠ 0 ∧ B e ≠ 0 := by
    intro e
    have hdiff : x e ^ 2 - y e ^ 2 ≠ 0 := by
      rw [hx e, hy e, ← map_sub, show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn]
      exact embG_ne_zero _ _ (neg_ne_zero.mpr (pow_ne_zero 3 ha0))
    rw [sq_sub_sq] at hdiff
    exact ⟨left_ne_zero_of_mul hdiff, right_ne_zero_of_mul hdiff⟩
  let H : ℝ := log 2 / 2 + log (Real.sqrt (gN (b ^ 5) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6
  have hcomp := comparison_PN (ι := Bool) i w A B H (dTargetG b c n) hi2 hw hne ?_
    (sum_dTargetG b c n).fin ?_ ?_
  · rwa [(sum_dTargetG b c n).eq] at hcomp
  · intro e u hu
    have hv : u ^ 3 * (x e - y e) = x e + y e := (eq_div_iff (hne e).2).mp hu
    have hsp := d_split_gauss hw (hiB e) ha0 hb0 hc0 heqn (hno_neg (iB e) (hiB e)) (hx e) (hy e) hv
    refine ⟨hsp.1, ?_⟩
    rcases hsp.2 with hI | hW | hF
    · left
      intro σ τ hst
      have h1 := hI σ τ hst
      cases e
      · simp only [iB, Bool.false_eq_true, ↓reduceIte, map_neg] at h1
        exact neg_inj.mp h1
      · simpa [iB] using h1
    · exact Or.inr (Or.inl hW)
    · exact Or.inr (Or.inr hF)
  · intro σ
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hpt (e : Bool) : termInfinity (σ (A e)) (σ (B e)) ≤ H := by
      have hnx : ‖σ (x e)‖ ^ 2 = Real.sqrt (gN (b ^ 5) : ℝ) := by
        rw [← norm_pow, ← map_pow, hx e, embG_map, embG_complex_norm]
      have hny : ‖σ (y e)‖ ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) := by
        rw [← norm_pow, ← map_pow, hy e, embG_map, embG_complex_norm]
      have hpos : 0 < ‖σ (x e)‖ ^ 2 + ‖σ (y e)‖ ^ 2 := by
        rw [hnx, hny]
        have hcp : (0 : ℝ) < gN (c ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
        positivity
      have hle := termInfinity_parall (σ (x e)) (σ (y e)) hpos
      simp only [A, B, map_add, map_sub]
      rw [hnx, hny] at hle
      exact hle
    calc ∑ e : Bool, termInfinity (σ (A e)) (σ (B e))
        ≤ ∑ _e : Bool, H := Finset.sum_le_sum fun e _ => hpt e
      _ = 2 * H := by simp [Finset.sum_const]
  · intro p σ
    have hσw : Shape.hex.Root (σ w) := hw.map σ
    have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hσiB (e : Bool) : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hx_emb (e : Bool) : (σ (x e)) ^ 2 = embG (σ (iB e)) (hσiB e) (b ^ 5) := by
      rw [← map_pow, hx e, embG_map]
    have hy_emb (e : Bool) : (σ (y e)) ^ 2 = embG (σ (iB e)) (hσiB e) (c ^ n) := by
      rw [← map_pow, hy e, embG_map]
    have hpair : (∃ dT dF : ℝ,
        LocalPN p (σ w) (σ (A true)) (σ (B true)) dT ∧
        LocalPN p (σ w) (σ (A false)) (σ (B false)) dF ∧
        2 * dTargetG b c n p ≤ dT + dF) →
        ∃ d : Bool → ℝ, (∀ e, LocalPN p (σ w) (σ (A e)) (σ (B e)) (d e)) ∧
          2 * dTargetG b c n p ≤ ∑ e, d e := by
      rintro ⟨dT, dF, hT, hF, hsum⟩
      refine ⟨fun e => if e then dT else dF, fun e => by cases e <;> simp [hT, hF], ?_⟩
      simp; linarith
    apply hpair
    rcases OrderTriple.prime_cases p.val with hp2 | hp3 | hp5
    · -- p = 2
      have hfac_cn : (gN (c ^ n)).factorization p.val = 0 := by
        rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hc2, mul_zero]
      have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c n p) := by
        intro e
        simp only [A, B, map_add, map_sub]
        have hcnJ : JExact ((σ (y e)) ^ 2) 0 0 := by
          rw [hy_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hc_re hc_im
        rcases two_div_a_or_b hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, _⟩
        · obtain ⟨hbre, hbim⟩ := b5_even_im_of_a_even ha2 hc_re hc_im heqn
          have hb5J : JExact ((σ (x e)) ^ 2) 0 0 := by
            rw [hx_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hbre hbim
          have hdiffJ : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2)
              ((3 * (gN a).factorization 2 : ℕ) / 2 : ℝ)
              ((3 * (gN a).factorization 2 : ℕ) / 2 -
                (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
            rw [hx_emb e, hy_emb e, ← map_sub,
                show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
            exact (embG_two_pow_jet hp2 (hσiB e) a ha0 (by decide) ha2).neg
          have hk_pos : 1 ≤ (gN a).factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
          have hfac_b5 : (gN (b ^ 5)).factorization p.val = 0 := by
            rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.factorization_eq_zero_of_not_dvd hb_nd, mul_zero]
          have hdT : dTargetG b c n p = -59 / 220 := by
            unfold dTargetG
            rw [hfac_cn, hfac_b5]
            simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; norm_num
          rw [hdT]
          exact localPN_D_two_a hp2 hσw hk_pos hb5J hcnJ hdiffJ
        · have hb5J : JExact ((σ (x e)) ^ 2) ((5 * (gN b).factorization 2 : ℕ) / 2 : ℝ)
              ((5 * (gN b).factorization 2 : ℕ) / 2 -
                (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
            rw [hx_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by decide) hb2
          have hk_pos : 1 ≤ (gN b).factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
          have hfac_b5 : (gN (b ^ 5)).factorization p.val = 5 * (gN b).factorization 2 := by
            rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          have hdT : dTargetG b c n p = rB * (5 * (gN b).factorization 2 : ℕ) - 59 / 220 := by
            unfold dTargetG
            rw [hfac_cn, hfac_b5]
            simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
          rw [hdT]
          exact localPN_D_two_b hp2 hσw hk_pos hb5J hcnJ
      exact ⟨dTargetG b c n p, dTargetG b c n p, hconj true, hconj false, by linarith⟩
    · -- p = 3
      have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c n p) := by
        intro e
        simp only [A, B, map_add, map_sub]
        obtain ⟨ka, _, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := 5) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hb5J
        rw [← hy_emb e] at hcnJ
        have hfac_cn : (gN (c ^ n)).factorization p.val = 2 * (n * kc) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkc_eq]; ring
        have hfac_b5 : (gN (b ^ 5)).factorization p.val = 2 * (5 * kb) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkb_eq]; ring
        have hdT : dTargetG b c n p =
            2 * rC * (n * kc : ℕ) + 2 * rB * (5 * kb : ℕ) - (10 * rB + 19 / 110) := by
          unfold dTargetG
          rw [hfac_cn, hfac_b5]
          simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          push_cast; ring
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · rw [hdT, hkc0, hkb0]
            have hle : 2 * rC * ((n * 0 : ℕ) : ℝ) + 2 * rB * ((5 * 0 : ℕ) : ℝ) - (10 * rB + 19 / 110) ≤
                -19 / 110 := by unfold rB; norm_num
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit (by omega) hσw (by simpa [hkb0] using hb5J)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd (by omega) hσw (m := 3 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
          · have hloc := localPN_D_long_odd (by omega) hσw (k := kb) (by omega)
              (by simp only [hkb0, ↓reduceIte] at hb5J; exact hb5J) (by simpa [hkc0] using hcnJ)
            refine hloc.mono ?_
            rw [hdT, hkc0]; simp only [mul_zero, Nat.cast_zero, zero_add]
            split_ifs <;> unfold rB <;> linarith
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hloc := localPN_D_short_odd (by omega) hσw (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb5J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          refine hloc.mono ?_
          rw [hdT, hkb0]; unfold rB; norm_num
      exact ⟨dTargetG b c n p, dTargetG b c n p, hconj true, hconj false, by linarith⟩
    · -- p >= 5
      have hp2 : p.val ≠ 2 := by omega
      have hp3 : p.val ≠ 3 := by omega
      obtain ⟨ka1, ka2, _, hka1, hka2⟩ := odd_p_embG_jets hp2 hσi a ha0
      obtain ⟨kb1, kb2, hkb_sum, hkb1, hkb2⟩ := odd_p_embG_jets hp2 hσi b hb0
      obtain ⟨kc1, kc2, hkc_sum, hkc1, hkc2⟩ := odd_p_embG_jets hp2 hσi c hc0
      have hconj : ∀ (e : Bool) (ka kb kc : ℕ),
          JExact (embG (σ (iB e)) (hσiB e) a) ka (if ka = 0 then 0 else (ka : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) b) kb (if kb = 0 then 0 else (kb : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) c) kc (if kc = 0 then 0 else (kc : ℝ) - 1) →
          LocalPN p (σ w) (σ (A e)) (σ (B e)) (2 * rC * (n * kc : ℕ) + 2 * rB * (5 * kb : ℕ)) := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        simp only [A, B, map_add, map_sub]
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := 5) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hb5J
        rw [← hy_emb e] at hcnJ
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · simp only [hkc0, hkb0, mul_zero, Nat.cast_zero, add_zero]
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit hp2 hσw (by simpa [hkb0] using hb5J)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd hp2 hσw (m := 3 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
          · simp only [hkc0, mul_zero, Nat.cast_zero, zero_add]
            have h := localPN_D_long_odd hp2 hσw (k := kb) (by omega)
              (by simp only [hkb0, ↓reduceIte] at hb5J; exact hb5J) (by simpa [hkc0] using hcnJ)
            simpa [hp3] using h
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          simp only [hkb0, mul_zero, Nat.cast_zero, add_zero]
          exact localPN_D_short_odd hp2 hσw (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb5J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
      have hT := hconj true ka1 kb1 kc1 (by simpa [iB] using hka1)
        (by simpa [iB] using hkb1) (by simpa [iB] using hkc1)
      have hF := hconj false ka2 kb2 kc2 (by simpa [iB] using hka2)
        (by simpa [iB] using hkb2) (by simpa [iB] using hkc2)
      refine ⟨_, _, hT, hF, ?_⟩
      unfold dTargetG
      simp only [hp2, hp3, ↓reduceIte, sub_zero]
      rw [gN_pow, gN_pow, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          ← hkc_sum, ← hkb_sum]
      push_cast; ring_nf; exact le_rfl

/-! ### Section 6: Unit rotation and the Master Theorem -/

lemma unit_rotate_even_im {a b c : GaussianInt} {n : ℕ}
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ 3 + b ^ 5 = c ^ n) :
    ∃ a' b' c' : GaussianInt,
      gN a' = gN a ∧ gN b' = gN b ∧ gN c' = gN c ∧
      (IsCoprime a b → IsCoprime a' b') ∧
      (IsCoprime a c → IsCoprime a' c') ∧
      (IsCoprime b c → IsCoprime b' c') ∧
      ¬ (2 : ℤ) ∣ (c' ^ n).re ∧ (2 : ℤ) ∣ (c' ^ n).im ∧
      a' ^ 3 + b' ^ 5 = c' ^ n := by
  have hodd_pow : ¬ 2 ∣ gN (c ^ n) := by
    rw [gN_pow]; exact fun hd => hc2 (Nat.prime_two.dvd_of_dvd_pow hd)
  by_cases him : (2 : ℤ) ∣ (c ^ n).im
  · have hre : ¬ (2 : ℤ) ∣ (c ^ n).re := by
      intro hre; apply hodd_pow; rw [two_dvd_gN_iff]; exact dvd_sub hre him
    exact ⟨a, b, c, rfl, rfl, rfl, id, id, id, hre, him, heqn⟩
  · have hre : (2 : ℤ) ∣ (c ^ n).re := by
      have hnd : ¬ (2 : ℤ) ∣ ((c ^ n).re - (c ^ n).im) := mt two_dvd_gN_iff.mpr hodd_pow
      omega
    have hn_odd : Odd n := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
      · exfalso; apply him
        have hc2_even : ¬ (2 : ℤ) ∣ (c ^ 2).re ∧ (2 : ℤ) ∣ (c ^ 2).im := by
          have hpar : ¬ (2 : ℤ) ∣ (c.re - c.im) := mt two_dvd_gN_iff.mpr hc2
          refine ⟨?_, ⟨c.re * c.im, by simp [sq]; ring⟩⟩
          have : (c ^ 2).re = c.re ^ 2 - c.im ^ 2 := by simp [sq]; ring
          rw [this]; intro ⟨k, hk⟩
          have : (c.re - c.im) * (c.re + c.im) = 2 * k := by linarith
          have h1 : (c.re - c.im) % 2 = 1 := by omega
          have h2 : (c.re + c.im) % 2 = 1 := by omega
          have h3 : ((c.re - c.im) * (c.re + c.im)) % 2 = 1 := by
            rw [Int.mul_emod, h1, h2]; decide
          omega
        have hpow_even : ∀ k : ℕ, (2 : ℤ) ∣ ((c ^ 2) ^ k).im := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ]
            change (2 : ℤ) ∣ (((c ^ 2) ^ k).re * (c ^ 2).im + ((c ^ 2) ^ k).im * (c ^ 2).re)
            exact dvd_add (dvd_mul_of_dvd_right hc2_even.2 _) (dvd_mul_of_dvd_left ih _)
        rw [show n = 2 * m by omega, pow_mul]
        exact hpow_even m
      · exact hodd
    let u : GaussianInt := ⟨0, -1⟩
    have hu4 : u ^ 4 = 1 := by decide
    have huN : gN u = 1 := by decide
    have hu_unit : IsUnit u :=
      ⟨⟨u, u ^ 3, by rw [← pow_succ', hu4], by rw [← pow_succ, hu4]⟩, rfl⟩
    have hpow_mod : ∀ m : ℕ, u ^ m = u ^ (m % 4) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hu4, one_pow, one_mul]
    have hnn_mod : (n * n) % 4 = 1 := by
      obtain ⟨m, rfl⟩ := hn_odd
      have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
      rw [this]; omega
    let a' := u ^ 3 * a
    let b' := u * b
    let c' := u ^ n * c
    have ha'N : gN a' = gN a := by simp [a', gN_mul, gN_pow, huN]
    have hb'N : gN b' = gN b := by simp [b', gN_mul, huN]
    have hc'N : gN c' = gN c := by simp [c', gN_mul, gN_pow, huN]
    have hcop_mul : ∀ {x y : GaussianInt} {u1 u2 : GaussianInt},
        IsUnit u1 → IsUnit u2 → IsCoprime x y → IsCoprime (u1 * x) (u2 * y) := by
      intro x y u1 u2 ⟨w1, hw1⟩ ⟨w2, hw2⟩ ⟨s, t, hst⟩
      refine ⟨s * ↑w1⁻¹, t * ↑w2⁻¹, ?_⟩
      rw [← hw1, ← hw2]
      calc s * ↑w1⁻¹ * (↑w1 * x) + t * ↑w2⁻¹ * (↑w2 * y)
          = s * (((↑w1⁻¹ * ↑w1 : GaussianInt)) * x) + t * (((↑w2⁻¹ * ↑w2 : GaussianInt)) * y) := by ring
        _ = s * x + t * y := by simp
        _ = 1 := hst
    have hc'n : c' ^ n = u * c ^ n := by
      dsimp [c']
      rw [mul_pow, ← pow_mul, hpow_mod (n * n), hnn_mod, pow_one]
    have heqn' : a' ^ 3 + b' ^ 5 = c' ^ n := by
      rw [hc'n]; dsimp [a', b']
      rw [mul_pow, mul_pow, ← pow_mul, hpow_mod 9, hpow_mod 5]
      norm_num; linear_combination u * heqn
    have hre' : ¬ (2 : ℤ) ∣ (c' ^ n).re := by
      rw [hc'n]; simp [u]; omega
    have him' : (2 : ℤ) ∣ (c' ^ n).im := by
      rw [hc'n]; simp [u]; exact hre
    refine ⟨a', b', c', ha'N, hb'N, hc'N,
      fun h => hcop_mul (hu_unit.pow 3) hu_unit h,
      fun h => hcop_mul (hu_unit.pow 3) (hu_unit.pow n) h,
      fun h => hcop_mul hu_unit (hu_unit.pow n) h,
      hre', him', heqn'⟩

private lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

private lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at h
  have hinv : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

theorem master_bound (a b c : GaussianInt) (n : ℕ) (hn : 17 ≤ n)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ 3 + b ^ 5 = c ^ n) :
    max (gN b ^ 5) (gN c ^ n) < 2 ^ 196 := by
  obtain ⟨a', b', c', haN, hbN, hcN, hab', hac', hbc', hc_re, hc_im, heqn'⟩ :=
    unit_rotate_even_im hc2 heqn
  rw [← hbN, ← hcN]
  have hab'' := hab' hab
  have hac'' := hac' hac
  have hbc'' := hbc' hbc
  have ha' : 2 ≤ gN a' := haN ▸ ha
  have hb' : 2 ≤ gN b' := hbN ▸ hb
  have hc' : 2 ≤ gN c' := hcN ▸ hc
  have hc2' : ¬ 2 ∣ gN c' := hcN ▸ hc2
  have ha0 : a' ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b' ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c' ≠ 0 := gN_pos_iff.mp (by omega)
  have hX := ineq_X hn ha0 hb0 hc0 hab'' hac'' hbc'' hc2' hc_re hc_im heqn'
  let M : ℕ := max (gN (b' ^ 5)) (gN (c' ^ n))
  let m : ℕ := min (gN (b' ^ 5)) (gN (c' ^ n))
  have hM_eq : M = max (gN b' ^ 5) (gN c' ^ n) := by simp [M, gN_pow]
  rw [← hM_eq]
  have hNa_pos : (0 : ℝ) < gN (a' ^ 3) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 3 ha0)
  have hNb_pos : (0 : ℝ) < gN (b' ^ 5) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 5 hb0)
  have hNc_pos : (0 : ℝ) < gN (c' ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le hNb_pos (by exact_mod_cast le_max_left _ _)
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := lt_min (gN_pos_iff.mpr (pow_ne_zero 5 hb0)) (gN_pos_iff.mpr (pow_ne_zero n hc0))
    exact_mod_cast this
  have hsqrt4_eq (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← rpow_mul hx]; norm_num
  have hfinish_of_log : ∀ k : ℕ, log (M : ℝ) < (k : ℝ) * log 2 → M < 2 ^ k := by
    intro k hlog
    have hlt : (M : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1 : log (M : ℝ) < log ((2 : ℝ) ^ k) := by rw [log_pow]; exact hlog
      exact (log_lt_log_iff hM_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)).mp h1
    exact_mod_cast hlt
  apply hfinish_of_log 196
  rw [Nat.cast_ofNat]
  -- Case 0: Negative rational ratio b'^5 / c'^n = r < 0
  by_cases hneg : ∃ (i : Qbar) (hi : i ^ 2 = -1) (r : ℚ),
      r < 0 ∧ embG i hi (b' ^ 5) = (r : Qbar) * embG i hi (c' ^ n)
  · obtain ⟨i0, hi0, r, hr_neg, hrat⟩ := hneg
    have hNb_eq : (gN (b' ^ 5) : ℚ) = r ^ 2 * (gN (c' ^ n) : ℚ) := by
      let σ : Qbar →+* ℂ := Classical.ofNonempty
      have hσi : (σ i0) ^ 2 = -1 := by rw [← map_pow, hi0, map_neg, map_one]
      have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hrat
      rw [map_mul, map_ratCast, norm_mul, mul_pow, embG_map, embG_map,
          embG_complex_norm_sq, embG_complex_norm_sq] at hσ
      have hnr : ‖((r : ℚ) : ℂ)‖ ^ 2 = ((r ^ 2 : ℚ) : ℝ) := by
        rw [Complex.norm_ratCast, sq_abs]; push_cast; rfl
      rw [hnr] at hσ
      exact Rat.cast_injective (α := ℝ) (by push_cast at hσ ⊢; exact hσ)
    have hNa_eq : (gN (a' ^ 3) : ℚ) = (1 - r) ^ 2 * (gN (c' ^ n) : ℚ) := by
      have ha_rat : embG i0 hi0 (a' ^ 3) = ((1 - r : ℚ) : Qbar) * embG i0 hi0 (c' ^ n) := by
        have hsub : embG i0 hi0 (a' ^ 3) = embG i0 hi0 (c' ^ n) - embG i0 hi0 (b' ^ 5) := by
          rw [← map_sub, show c' ^ n - b' ^ 5 = a' ^ 3 by linear_combination -heqn']
        rw [hsub, hrat]; push_cast; ring
      let σ : Qbar →+* ℂ := Classical.ofNonempty
      have hσi : (σ i0) ^ 2 = -1 := by rw [← map_pow, hi0, map_neg, map_one]
      have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) ha_rat
      rw [map_mul, map_ratCast, norm_mul, mul_pow, embG_map, embG_map,
          embG_complex_norm_sq, embG_complex_norm_sq] at hσ
      have hnr : ‖(((1 - r : ℚ) : ℂ))‖ ^ 2 = (((1 - r) ^ 2 : ℚ) : ℝ) := by
        rw [Complex.norm_ratCast, sq_abs]; push_cast; rfl
      rw [hnr] at hσ
      exact Rat.cast_injective (α := ℝ) (by push_cast at hσ ⊢; exact hσ)
    have hev_rat (x : ℕ) (q : ℚ) (hx0 : x ≠ 0) (hq0 : q ≠ 0)
        (heq : (x : ℚ) = q ^ 2 * (gN (c' ^ n) : ℚ)) : Even (x.factorization 2) := by
      have hnat : q.den ^ 2 * x = q.num.natAbs ^ 2 * gN (c' ^ n) := by
        have h1 : (q.den : ℚ) ^ 2 * (x : ℚ) = (q.num : ℚ) ^ 2 * (gN (c' ^ n) : ℚ) := by
          calc (q.den : ℚ) ^ 2 * (x : ℚ)
              = (q * (q.den : ℚ)) ^ 2 * (gN (c' ^ n) : ℚ) := by rw [heq]; ring
            _ = (q.num : ℚ) ^ 2 * (gN (c' ^ n) : ℚ) := by rw [Rat.mul_den_eq_num]
        have h2 : ((q.den : ℤ) ^ 2) * (x : ℤ) = (q.num ^ 2) * (gN (c' ^ n) : ℤ) := by
          exact_mod_cast h1
        have h3 := congrArg Int.natAbs h2
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h3
      have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
      have hfac := congrArg (fun t : ℕ => t.factorization 2) hnat
      rw [Nat.factorization_mul (pow_ne_zero 2 q.den_ne_zero) hx0,
          Nat.factorization_mul (pow_ne_zero 2 hnum0) (gN_pos_iff.mpr (pow_ne_zero n hc0)).ne',
          Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hc2', mul_zero, add_zero] at hfac
      exact ⟨q.num.natAbs.factorization 2 - q.den.factorization 2, by omega⟩
    have hev_a : Even ((gN a').factorization 2) := by
      have h3 := hev_rat (gN (a' ^ 3)) (1 - r) (gN_pos_iff.mpr (pow_ne_zero 3 ha0)).ne'
        (by linarith) hNa_eq
      rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h3
      obtain ⟨t, ht⟩ := h3
      exact ⟨t - (gN a').factorization 2, by omega⟩
    have hev_b : Even ((gN b').factorization 2) := by
      have h5 := hev_rat (gN (b' ^ 5)) r (gN_pos_iff.mpr (pow_ne_zero 5 hb0)).ne'
        (by linarith) hNb_eq
      rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h5
      obtain ⟨t, ht⟩ := h5
      exact ⟨t - 2 * (gN b').factorization 2, by omega⟩
    have hxTwo : xTwoDef a' b' = 57 / 100 := by unfold xTwoDef; simp [hev_a, hev_b]
    rw [hxTwo] at hX
    have hNa_sum : Real.sqrt (gN (a' ^ 3) : ℝ) =
        Real.sqrt (gN (c' ^ n) : ℝ) + Real.sqrt (gN (b' ^ 5) : ℝ) := by
      have h1 : (gN (a' ^ 3) : ℝ) = (1 - (r : ℝ)) ^ 2 * (gN (c' ^ n) : ℝ) := by exact_mod_cast hNa_eq
      have h2 : (gN (b' ^ 5) : ℝ) = (r : ℝ) ^ 2 * (gN (c' ^ n) : ℝ) := by exact_mod_cast hNb_eq
      have hrR : (r : ℝ) < 0 := by exact_mod_cast hr_neg
      rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by linarith : 0 ≤ 1 - (r : ℝ)),
          Real.sqrt_sq_eq_abs, abs_of_neg hrR]
      ring
    have hpoly : ∀ u : ℝ, (1 + u) ^ 7 ≤ 9 * (1 + u ^ 2) ^ 4 := by
      intro u
      have hid : 9 * (1 + u ^ 2) ^ 4 - (1 + u) ^ 7 =
          8 * (1 - 7 / 16 * u - 1 / 2 * u ^ 2 - 1 / 4 * u ^ 3 - 1 / 2 * u ^ 4) ^ 2 +
          687 / 32 * (u - 184 / 229 * u ^ 2 - 116 / 229 * u ^ 3 - 40 / 229 * u ^ 4) ^ 2 +
          7131 / 229 * (u ^ 2 - 8353 / 14262 * u ^ 3 - 1606 / 7131 * u ^ 4) ^ 2 +
          465215 / 28524 * (u ^ 3 - 2254 / 4897 * u ^ 4) ^ 2 +
          6416 / 4897 * (u ^ 4) ^ 2 := by ring
      have hnn : 0 ≤ 9 * (1 + u ^ 2) ^ 4 - (1 + u) ^ 7 := by rw [hid]; positivity
      linarith
    have hhom : ∀ p q : ℝ, 0 < p → p * (p + q) ^ 7 ≤ 9 * (p ^ 2 + q ^ 2) ^ 4 := by
      intro p q hp
      have h := mul_le_mul_of_nonneg_left (hpoly (q / p)) (pow_nonneg hp.le 8)
      have hL : p ^ 8 * (1 + q / p) ^ 7 = p * (p + q) ^ 7 := by field_simp [hp.ne']
      have hR : p ^ 8 * (9 * (1 + (q / p) ^ 2) ^ 4) = 9 * (p ^ 2 + q ^ 2) ^ 4 := by
        field_simp [hp.ne']
      rwa [hL, hR] at h
    let sx : ℝ := Real.sqrt (Real.sqrt (gN (c' ^ n) : ℝ))
    let sy : ℝ := Real.sqrt (Real.sqrt (gN (b' ^ 5) : ℝ))
    have hsx_pos : 0 < sx := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNc_pos)
    have hsy_pos : 0 < sy := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNb_pos)
    have hsum_sq : sx ^ 2 + sy ^ 2 = Real.sqrt (gN (a' ^ 3) : ℝ) := by
      dsimp [sx, sy]
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _), hNa_sum]
    have hpow4 : (sx ^ 2 + sy ^ 2) ^ 4 = (gN (a' ^ 3) : ℝ) ^ 2 := by
      rw [hsum_sq, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hNa_pos.le]
    have hmax_bd : max sx sy * (sx + sy) ^ 7 ≤ 9 * (gN (a' ^ 3) : ℝ) ^ 2 := by
      rw [← hpow4]
      rcases le_total sx sy with h | h
      · rw [max_eq_right h, add_comm sx sy, add_comm (sx ^ 2) (sy ^ 2)]
        exact hhom sy sx hsy_pos
      · rw [max_eq_left h]
        exact hhom sx sy hsx_pos
    have hmax4 : (max sx sy) ^ 4 = (M : ℝ) := by
      have hsx4 : sx ^ 4 = (gN (c' ^ n) : ℝ) := by
        dsimp [sx]; rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hNc_pos.le]
      have hsy4 : sy ^ 4 = (gN (b' ^ 5) : ℝ) := by
        dsimp [sy]; rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hNb_pos.le]
      dsimp [M]; rw [Nat.cast_max]
      rcases le_total (gN (b' ^ 5) : ℝ) (gN (c' ^ n) : ℝ) with h | h
      · have hle : sy ≤ sx := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
        rw [max_eq_left hle, max_eq_right h, hsx4]
      · have hle : sx ≤ sy := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
        rw [max_eq_right hle, max_eq_left h, hsy4]
    have hlog_arch : log (sx + sy) / 6 ≤
        log 3 / 21 + log (gN (a' ^ 3) : ℝ) / 21 - log (M : ℝ) / 168 := by
      have hmax_pos : 0 < max sx sy := lt_of_lt_of_le hsx_pos (le_max_left _ _)
      have h1 := log_le_log (by positivity) hmax_bd
      rw [log_mul hmax_pos.ne' (pow_pos (by positivity) 7).ne', log_pow,
          log_mul (by norm_num) (pow_pos hNa_pos 2).ne', log_pow,
          show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, log_pow] at h1
      have h2 : log (M : ℝ) = 4 * log (max sx sy) := by
        rw [← hmax4, log_pow]; norm_num
      push_cast at h1; linarith
    have hM_le_Na : (M : ℝ) ≤ (gN (a' ^ 3) : ℝ) := by
      have hle_sqrt : Real.sqrt (M : ℝ) ≤ Real.sqrt (gN (a' ^ 3) : ℝ) := by
        rw [hNa_sum]
        dsimp [M]
        rw [Nat.cast_max]
        rcases le_total (gN (b' ^ 5) : ℝ) (gN (c' ^ n) : ℝ) with h | h
        · rw [max_eq_right h]; linarith [Real.sqrt_nonneg (gN (b' ^ 5) : ℝ)]
        · rw [max_eq_left h]; linarith [Real.sqrt_nonneg (gN (c' ^ n) : ℝ)]
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle_sqrt
      rwa [Real.mul_self_sqrt hM_pos.le, Real.mul_self_sqrt hNa_pos.le] at hsq
    have hlog_M_le : log (M : ℝ) ≤ log (gN (a' ^ 3) : ℝ) := log_le_log hM_pos hM_le_Na
    unfold rA at hX
    change 1.16925 / 24 * log (gN (a' ^ 3) : ℝ) - 57 / 100 * log 2 - 19 / 110 * log 3 ≤
      log 2 / 2 + log (sx + sy) / 6 + log 3 / 4 - 0.3028927 at hX
    linarith only [hX, hlog_arch, hlog_M_le, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
  · -- Not negative rational ratio: Case A/C vs Case B at K = 2^31
    by_cases hcase : (2 ^ 31 : ℕ) * m ≤ M
    · -- Case A/C: min <= M / 2^31
      have hratio : (m : ℝ) / (M : ℝ) ≤ (2 : ℝ) ^ (-31 : ℝ) := by
        have h1 : ((2 ^ 31 : ℕ) : ℝ) * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcase
        rw [div_le_iff₀ hM_pos, show (-31 : ℝ) = -((31 : ℕ) : ℝ) by norm_num,
            rpow_neg (by norm_num), rpow_natCast]
        have h2 : (2 : ℝ) ^ (31 : ℕ) > 0 := by positivity
        rw [← mul_le_mul_iff_right₀ h2, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
        push_cast at h1; linarith
      have ht_le : ((m : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 4) ≤ 1 / 215 := by
        have h1 := rpow_le_rpow (by positivity) hratio (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
        have h2 : (2 : ℝ) ^ (-31 * (1 / 4 : ℝ)) ≤ 1 / 215 := by
          have hpow : (215 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
          have h3 : (215 : ℝ) ≤ (2 : ℝ) ^ ((31 : ℝ) / 4) := by
            have := rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← rpow_natCast (215 : ℝ) 4, ← rpow_mul (by norm_num),
                ← rpow_natCast (2 : ℝ) 31, ← rpow_mul (by norm_num)] at this
            norm_num at this; exact this
          rw [show (-31 : ℝ) * (1 / 4) = -((31 : ℝ) / 4) by ring, rpow_neg (by norm_num),
              one_div, inv_le_inv₀ (by positivity) (by norm_num)]
          exact h3
        exact h1.trans h2
      have ht2_le : Real.sqrt ((m : ℝ) / (M : ℝ)) ≤ 1 / 46340 := by
        have h1 : ((m : ℝ) / (M : ℝ)) ≤ 1 / 46340 ^ 2 := by
          have h2 : (46340 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
          have h3 : (2 : ℝ) ^ (-31 : ℝ) ≤ 1 / 46340 ^ 2 := by
            rw [show (-31 : ℝ) = -((31 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num),
                rpow_natCast, one_div, inv_le_inv₀ (by positivity) (by positivity)]
            exact h2
          exact hratio.trans h3
        have h1s : Real.sqrt (1 / (46340 : ℝ) ^ 2) = 1 / 46340 := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by norm_num)]
        exact (Real.sqrt_le_sqrt h1).trans_eq h1s
      have hNa_lb : (1 - 1 / 46340 : ℝ) ^ 2 * (M : ℝ) ≤ (gN (a' ^ 3) : ℝ) := by
        have htri : Real.sqrt (M : ℝ) - Real.sqrt (m : ℝ) ≤ Real.sqrt (gN (a' ^ 3) : ℝ) := by
          have hc_emb := embG_complex_norm Complex.I Complex.I_sq (c' ^ n)
          have hb_emb := embG_complex_norm Complex.I Complex.I_sq (b' ^ 5)
          have ha_emb := embG_complex_norm Complex.I Complex.I_sq (a' ^ 3)
          have hsub_eq : embG Complex.I Complex.I_sq (a' ^ 3) =
              embG Complex.I Complex.I_sq (c' ^ n) - embG Complex.I Complex.I_sq (b' ^ 5) := by
            rw [← map_sub, show c' ^ n - b' ^ 5 = a' ^ 3 by linear_combination -heqn']
          have h1 := norm_sub_norm_le (embG Complex.I Complex.I_sq (c' ^ n)) (embG Complex.I Complex.I_sq (b' ^ 5))
          have h2 := norm_sub_norm_le (embG Complex.I Complex.I_sq (b' ^ 5)) (embG Complex.I Complex.I_sq (c' ^ n))
          rw [norm_sub_rev] at h2
          rw [← hsub_eq, ha_emb, hb_emb, hc_emb] at h1 h2
          dsimp [M, m]; rw [Nat.cast_max, Nat.cast_min]
          rcases le_total (gN (b' ^ 5) : ℝ) (gN (c' ^ n) : ℝ) with h | h
          · rw [max_eq_right h, min_eq_left h]; exact h1
          · rw [max_eq_left h, min_eq_right h]; exact h2
        have hfactor : (1 - 1 / 46340 : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt (M : ℝ) - Real.sqrt (m : ℝ) := by
          have hm_le : Real.sqrt (m : ℝ) ≤ (1 / 46340 : ℝ) * Real.sqrt (M : ℝ) := by
            rw [← div_le_iff₀ (Real.sqrt_pos.mpr hM_pos), ← Real.sqrt_div hm_pos.le]
            exact ht2_le
          linarith
        have hcomb : (1 - 1 / 46340 : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt (gN (a' ^ 3) : ℝ) :=
          hfactor.trans htri
        have hsq := mul_self_le_mul_self (by positivity) hcomb
        calc (1 - 1 / 46340 : ℝ) ^ 2 * (M : ℝ)
            = ((1 - 1 / 46340 : ℝ) * Real.sqrt (M : ℝ)) * ((1 - 1 / 46340 : ℝ) * Real.sqrt (M : ℝ)) := by
              rw [mul_mul_mul_comm, Real.mul_self_sqrt hM_pos.le, sq]
          _ ≤ Real.sqrt (gN (a' ^ 3) : ℝ) * Real.sqrt (gN (a' ^ 3) : ℝ) := hsq
          _ = (gN (a' ^ 3) : ℝ) := Real.mul_self_sqrt hNa_pos.le
      have hlog_Na : log (M : ℝ) - 1 / 10000 ≤ log (gN (a' ^ 3) : ℝ) := by
        have h1 := log_le_log (by positivity) hNa_lb
        rw [log_mul (by positivity) hM_pos.ne', log_pow] at h1
        have h2 := log_one_sub_ge (x := 1 / 46340) (by norm_num) (by norm_num)
        push_cast at h1; linarith
      have harch_sum : Real.sqrt (Real.sqrt (gN (c' ^ n) : ℝ)) + Real.sqrt (Real.sqrt (gN (b' ^ 5) : ℝ)) ≤
          (1 + 1 / 215 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [hsqrt4_eq _ hNc_pos.le, hsqrt4_eq _ hNb_pos.le]
        have hpair_eq : (gN (c' ^ n) : ℝ) ^ ((1 : ℝ) / 4) + (gN (b' ^ 5) : ℝ) ^ ((1 : ℝ) / 4) =
            (M : ℝ) ^ ((1 : ℝ) / 4) + (m : ℝ) ^ ((1 : ℝ) / 4) := by
          dsimp [M, m]; rw [Nat.cast_max, Nat.cast_min]
          rcases le_total (gN (b' ^ 5) : ℝ) (gN (c' ^ n) : ℝ) with h | h
          · rw [max_eq_right h, min_eq_left h]
          · rw [max_eq_left h, min_eq_right h, add_comm]
        rw [hpair_eq]
        have hm_le : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (1 / 215 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← div_le_iff₀ (rpow_pos_of_pos hM_pos _), ← div_rpow hm_pos.le hM_pos.le]
          exact ht_le
        linarith
      have hlog_arch : log (Real.sqrt (Real.sqrt (gN (c' ^ n) : ℝ)) +
          Real.sqrt (Real.sqrt (gN (b' ^ 5) : ℝ))) ≤ 1 / 215 + log (M : ℝ) / 4 := by
        have h1 := log_le_log (by positivity) harch_sum
        rw [log_mul (by positivity) (rpow_pos_of_pos hM_pos _).ne', log_rpow hM_pos] at h1
        have h2 := log_one_add_le (x := 1 / 215) (by norm_num)
        linarith
      have hxTwo_le : xTwoDef a' b' ≤ 57 / 88 := by unfold xTwoDef; split_ifs <;> norm_num
      have hxTwo_log : xTwoDef a' b' * log 2 ≤ 57 / 88 * log 2 :=
        mul_le_mul_of_nonneg_right hxTwo_le (by linarith [log_two_gt_d9])
      unfold rA at hX
      linarith only [hX, hlog_Na, hlog_arch, hxTwo_log, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
    · -- Case B: M < 2^31 * m
      have hD := ineq_D hn ha0 hb0 hc0 hab'' hac'' hbc'' hc2' hc_re hc_im heqn'
        (fun i hi ⟨r, hr, heq⟩ => hneg ⟨i, hi, r, hr, heq⟩)
      have hm_lb : (M : ℝ) ≤ ((2 ^ 31 : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast (show M ≤ 2 ^ 31 * m by omega)
      have hlog_m : log (M : ℝ) - 31 * log 2 ≤ log (m : ℝ) := by
        have h1 := log_le_log hM_pos hm_lb
        rw [log_mul (by positivity) hm_pos.ne', Nat.cast_pow, Nat.cast_ofNat, log_pow] at h1
        push_cast at h1; linarith
      have hcomb_bc : (rC + rB) * log (M : ℝ) - rC * (31 * log 2) ≤
          rC * log (gN (c' ^ n) : ℝ) + rB * log (gN (b' ^ 5) : ℝ) := by
        dsimp [M, m] at hlog_m ⊢
        rw [Nat.cast_max, Nat.cast_min] at hlog_m
        rw [Nat.cast_max]
        rcases le_total (gN (b' ^ 5) : ℝ) (gN (c' ^ n) : ℝ) with h | h
        · rw [max_eq_right h, min_eq_left h] at hlog_m
          rw [max_eq_right h]
          unfold rC rB at *; linarith [log_two_gt_d9]
        · rw [max_eq_left h, min_eq_right h] at hlog_m
          rw [max_eq_left h]
          unfold rC rB at *; linarith [log_two_gt_d9]
      have harch_D : log (Real.sqrt (gN (b' ^ 5) : ℝ) + Real.sqrt (gN (c' ^ n) : ℝ)) ≤
          log 2 + log (M : ℝ) / 2 := by
        have hsum_le : Real.sqrt (gN (b' ^ 5) : ℝ) + Real.sqrt (gN (c' ^ n) : ℝ) ≤
            2 * Real.sqrt (M : ℝ) := by
          have hbM : (gN (b' ^ 5) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left _ _
          have hcM : (gN (c' ^ n) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
          linarith [Real.sqrt_le_sqrt hbM, Real.sqrt_le_sqrt hcM]
        have h1 := log_le_log (by positivity) hsum_le
        rw [log_mul (by norm_num) (Real.sqrt_pos.mpr hM_pos).ne', Real.log_sqrt hM_pos.le] at h1
        exact h1
      unfold rC rB at hD hcomb_bc
      linarith only [hD, hcomb_bc, harch_D, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]

end SeventeenCoprimeMiddleMaster
end
