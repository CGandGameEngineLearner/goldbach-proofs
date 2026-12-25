import Conjectures.GaussianBeal.SeventeenCoprimeMiddle.Core

noncomputable section

namespace SeventeenCoprimeMiddleMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

/-! ### Section 5: Local estimates and global bounds for X-cover and D-cover -/

def rA : ℝ := 1.16925 / 24
def rC : ℝ := 0.07544
def rB : ℝ := 0.028146

def xTwoDef (a b : GaussianInt) : ℝ :=
  if Even ((gN a).factorization 2) ∧ Even ((gN b).factorization 2) then 57 / 100 else 57 / 88

def xTargetG (a b : GaussianInt) (p : Nat.Primes) : ℝ :=
  rA * ((gN (a ^ 3)).factorization p.val : ℝ) -
    (if p.val = 2 then xTwoDef a b else 0) -
    (if p.val = 3 then 19 / 110 else 0)

def dTargetG (b c : GaussianInt) (n : ℕ) (p : Nat.Primes) : ℝ :=
  rC * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB * ((gN (b ^ 5)).factorization p.val : ℝ) -
    (if p.val = 2 then 59 / 220 else 0) -
    (if p.val = 3 then 10 * rB + 19 / 110 else 0)

lemma sum_xTargetG (a b : GaussianInt) :
    HasPrimeSum (xTargetG a b)
      (rA * log (gN (a ^ 3) : ℝ) - xTwoDef a b * log 2 - (19 / 110) * log 3) := by
  have h := (((HasPrimeSum.factorization (gN (a ^ 3))).const_mul rA).sub
    (HasPrimeSum.two.const_mul (xTwoDef a b))).sub
    (HasPrimeSum.three.const_mul (19 / 110))
  refine h.congr fun p => ?_
  simp [xTargetG, mul_ite]

lemma sum_dTargetG (b c : GaussianInt) (n : ℕ) :
    HasPrimeSum (dTargetG b c n)
      (rC * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ 5) : ℝ) -
        (59 / 220) * log 2 - (10 * rB + 19 / 110) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul rC).add
    ((HasPrimeSum.factorization (gN (b ^ 5))).const_mul rB)).sub
    (HasPrimeSum.two.const_mul (59 / 220))).sub
    (HasPrimeSum.three.const_mul (10 * rB + 19 / 110))
  refine h.congr fun p => ?_
  simp [dTargetG, mul_ite]

private def rot4 {K : Type*} [CommRing K] (i y : K) : Fin 4 → K
  | 0 => y
  | 1 => i * y
  | 2 => -y
  | 3 => -(i * y)

private lemma rot4_pow {K : Type*} [CommRing K] (i y : K) (hi : i ^ 2 = -1) (k : Fin 4) :
    rot4 i y k ^ 4 = y ^ 4 := by
  fin_cases k
  · rfl
  · simp only [rot4]; rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi]; ring
  · simp only [rot4]; ring
  · simp only [rot4]; rw [neg_pow, show (-1 : K) ^ 4 = 1 by norm_num, one_mul, mul_pow,
        show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi]; ring

private lemma rot4_map {K L : Type*} [CommRing K] [CommRing L] (σ : K →+* L) (i y : K) (k : Fin 4) :
    σ (rot4 i y k) = rot4 (σ i) (σ y) k := by
  fin_cases k <;> simp [rot4]

private def orbitPN {p : Nat.Primes} (w i r : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ d0 d1 d2 d3 : ℝ,
    LocalPN p w (i * (1 + r)) (1 - r) d0 ∧
    LocalPN p w (i * (1 + i * r)) (1 - i * r) d1 ∧
    LocalPN p w (i * (1 + -r)) (1 - -r) d2 ∧
    LocalPN p w (i * (1 + -(i * r))) (1 - -(i * r)) d3 ∧
    g ≤ d0 + d1 + d2 + d3

private lemma orbitPN_neg {p : Nat.Primes} {w i r : PadicAlgCl p.val} {g : ℝ}
    (h : orbitPN (p := p) w i (-r) g) : orbitPN (p := p) w i r g := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  simp only [mul_neg, neg_neg] at h1 h2 h3
  exact ⟨d2, d3, d0, d1, h2, h3, h0, h1, by linarith⟩

private lemma orbitPN_i {p : Nat.Primes} {w i r : PadicAlgCl p.val} {g : ℝ}
    (hi : i ^ 2 = -1) (h : orbitPN (p := p) w i (i * r) g) : orbitPN (p := p) w i r g := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  rw [show i * (i * r) = -r by rw [← mul_assoc, ← sq, hi, neg_one_mul]] at h1 h3
  rw [neg_neg] at h3
  exact ⟨d3, d0, d1, d2, h3, h0, h1, h2, by linarith⟩

private lemma orbitPN_to_fin4 {p : Nat.Primes} {w i x y : PadicAlgCl p.val} {g : ℝ}
    (hx : VExact p.val x 0) (h : orbitPN (p := p) w i (y / x) g) :
    ∃ d : Fin 4 → ℝ, (∀ k, LocalPN p w (i * (x + rot4 i y k)) (x - rot4 i y k) (d k)) ∧
      g ≤ ∑ k : Fin 4, d k := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  refine ⟨![d0, d1, d2, d3], ?_, ?_⟩
  · intro k
    fin_cases k
    · simpa [rot4] using localPN_lift hx h0
    · have h1' : LocalPN p w (i * (1 + i * y / x)) (1 - i * y / x) d1 := by
        simpa [mul_div_assoc] using h1
      simpa [rot4] using localPN_lift hx h1'
    · have h2' : LocalPN p w (i * (1 + (-y) / x)) (1 - (-y) / x) d2 := by
        simpa [neg_div] using h2
      simpa [rot4] using localPN_lift hx h2'
    · have h3' : LocalPN p w (i * (1 + (-(i * y)) / x)) (1 - (-(i * y)) / x) d3 := by
        simpa [neg_div, mul_div_assoc] using h3
      simpa [rot4] using localPN_lift hx h3'
  · simp [Fin.sum_univ_four]; linarith

private lemma localPN_X_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (hx : JExact (x ^ 4) 0 0) (hy : JExact (y ^ 4) 0 0) (ht : VExact p.val (x ^ 4 - y ^ 4) 0) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
  have hu := OrderTriple.fourth_unit hx hp2
  have hv := OrderTriple.fourth_unit hy hp2
  have hu2 : JExact (x ^ 2) 0 0 := by rw [sq]; simpa using hu.mul hu
  have hv2 : JExact (y ^ 2) 0 0 := by rw [sq]; simpa using hv.mul hv
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul] at ht
  obtain ⟨ha, hb⟩ := OrderTriple.unit_add_sub hu2 hv2 ht
  obtain ⟨hc, hd⟩ := OrderTriple.unit_add_sub hu hv hb.val
  have he : JExact (i * x) 0 0 := by simpa using (OrderTriple.i_jet hi hp2).mul hu
  have hf : VExact p.val ((i * x) ^ 2 - y ^ 2) 0 := by
    rw [mul_pow, hi, neg_one_mul, ← neg_add']; exact ha.val.neg
  have hg := (OrderTriple.unit_add_sub he hv hf).1
  apply localPN_zeros (by simpa using (OrderTriple.i_val hi).mul hc.val) hd.val
  intro z hz
  have hzu : JExact (z ^ 3) 0 0 := by
    rw [hz]; simpa using ((OrderTriple.i_jet hi hp2).mul hc).div hd
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hz, show i * (x + y) / (x - y) - 1 = (1 + i) * (i * x + y) / (x - y) by
        field_simp [hd.val.ne]; linear_combination -x * hi]
      simpa using ((OrderTriple.val_one_i hi (OrderTriple.two_unit hp2)).mul hg.val).div hd.val
    exact net_three_unit_pn hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

private lemma localPN_X_off_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {m : ℕ} (hm : 4 ≤ m) (hx : JExact (x ^ 4) 0 0) (hy : JExact (y ^ 4) m ((m : ℝ) - 1)) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy := hy.val.of_pow (by decide)
  have hpos : (0 : ℝ) < (m : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    simpa using (OrderTriple.i_val hi).mul (hvx.add_of_lt hvy.bound hpos)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound hpos
  have hr4 : JExact ((y / x) ^ 4) m ((m : ℝ) - 1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (by norm_num))
  have hr : JExact (y / x) ((m : ℝ) / 4) ((m : ℝ) / 4 - 1) := by
    have h4 : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 0 := by
      simpa [hp2] using (OrderTriple.four_val (p := p.val))
    simpa using hr4.of_pow h4
  have hr0 : JExact (y / x) ((m : ℝ) / 4) 0 := hr.mono (by linarith)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = i * (1 + y / x) / (1 - y / x) := by
    rw [hz]; field_simp [hvx.ne]
  have hzu : JExact (z ^ 3) 0 0 := by
    have h := OrderTriple.unit_quotient (r := y / x) (t := (m : ℝ) / 4) (d := 0) (v := 0) (L := 0)
      (by linarith) le_rfl hr0 (OrderTriple.two_unit hp2)
      (by simpa using OrderTriple.i_jet hi hp2) le_rfl (by norm_num) hzeq
    simpa using h
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hzeq, show i * (1 + y / x) / (1 - y / x) - 1 =
          ((i - 1) + (i + 1) * (y / x)) / (1 - y / x) by
        have h1ne : 1 - y / x ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
        field_simp [h1ne]; ring]
      have hi1 : VExact p.val (i - 1) 0 := by
        have := OrderTriple.val_one_i (i := -i) (by rw [neg_sq]; exact hi) (OrderTriple.two_unit hp2)
        have hneg := this.neg
        rw [show -(1 + -i) = i - 1 by ring] at hneg
        simpa using hneg
      have hnum : VExact p.val ((i - 1) + (i + 1) * (y / x)) 0 := by
        have hbd : VBound p.val ((i + 1) * (y / x)) ((m : ℝ) / 4) := by
          have hb1 : VBound p.val (i + 1) 0 :=
            (OrderTriple.i_val hi).bound.add VExact.one.bound
          simpa using hb1.mul hr.val.bound
        exact hi1.add_of_lt hbd (by linarith)
      simpa using hnum.div (VExact.one.sub_of_lt hr.val.bound (by linarith))
    exact net_three_unit_pn hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

private lemma localPN_X_off_odd_swap {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {m : ℕ} (hm : 4 ≤ m) (hx : JExact (x ^ 4) m ((m : ℝ) - 1)) (hy : JExact (y ^ 4) 0 0) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx := hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have hpos : (0 : ℝ) < (m : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    rw [add_comm]
    simpa using (OrderTriple.i_val hi).mul (hvy.add_of_lt hvx.bound hpos)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]
    exact (hvy.sub_of_lt hvx.bound hpos).neg
  have hr4 : JExact ((x / y) ^ 4) m ((m : ℝ) - 1) := by
    rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) ((m : ℝ) / 4) 0 := by
    have h4 : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 0 := by
      simpa [hp2] using (OrderTriple.four_val (p := p.val))
    exact (by simpa using hr4.of_pow h4 : JExact (x / y) ((m : ℝ) / 4) ((m : ℝ) / 4 - 1)).mono
      (by linarith)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = (-i) * (1 + x / y) / (1 - x / y) := by
    have h1ne : 1 - x / y ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
    rw [hz, eq_div_iff h1ne, div_mul_eq_mul_div, div_eq_iff hb.ne]
    field_simp [hvy.ne]; ring
  have hzu : JExact (z ^ 3) 0 0 := by
    have h := OrderTriple.unit_quotient (i := -i) (r := x / y) (t := (m : ℝ) / 4) (d := 0) (v := 0) (L := 0)
      (by linarith) le_rfl hr (OrderTriple.two_unit hp2)
      (by simpa using (OrderTriple.i_jet hi hp2).neg) le_rfl (by norm_num) hzeq
    simpa using h
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hzeq, show (-i) * (1 + x / y) / (1 - x / y) - 1 =
          ((-i - 1) + (1 - i) * (x / y)) / (1 - x / y) by
        have h1ne : 1 - x / y ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
        field_simp [h1ne]; ring]
      have hi1 : VExact p.val (-i - 1) 0 := by
        have := (OrderTriple.val_one_i hi (OrderTriple.two_unit hp2)).neg
        rw [show -(1 + i) = -i - 1 by ring] at this
        simpa using this
      have hnum : VExact p.val ((-i - 1) + (1 - i) * (x / y)) 0 := by
        have hbd : VBound p.val ((1 - i) * (x / y)) ((m : ℝ) / 4) := by
          have hb1 : VBound p.val (1 - i) 0 :=
            VExact.one.bound.sub (OrderTriple.i_val hi).bound
          simpa using hb1.mul hr.val.bound
        exact hi1.add_of_lt hbd (by linarith)
      simpa using hnum.div (VExact.one.sub_of_lt hr.val.bound (by linarith))
    exact net_three_unit_pn hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

private lemma orbitPN_on_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i r : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {k : ℕ} (hk : 1 ≤ k) (hr4 : JExact (r ^ 4 - 1) (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1)) :
    orbitPN (p := p) w i r
      (1.16925 * k - (if p.val = 3 then 38 / 55 else 0)) := by
  have hm3 : 3 ≤ 3 * k := by omega
  have hmR : (3 : ℝ) ≤ (3 * k : ℕ) := by exact_mod_cast hm3
  have h2u : VExact p.val (2 : PadicAlgCl p.val) 0 := OrderTriple.two_unit hp2
  have hchosen : ∀ {r' : PadicAlgCl p.val},
      JExact (r' - 1) (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1) →
      JExact (r' + 1) 0 (0 - 1) →
      orbitPN (p := p) w i r' (1.16925 * k - (if p.val = 3 then 38 / 55 else 0)) := by
    intro r' hr1 hr2
    have h1m : JExact (1 - r') (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1) := by
      rw [← neg_sub]; exact hr1.neg
    have h1p : JExact (1 + r') 0 (0 - 1) := add_comm r' 1 ▸ hr2
    have hfar : ∀ {s : PadicAlgCl p.val} {a b : ℝ},
        JExact (1 + s) a (a - 1) → JExact (1 - s) b (b - 1) →
        min a b = 0 → 3 ≤ |a - b| →
        LocalPN p w (i * (1 + s)) (1 - s) (if p.val = 3 then -19 / 110 else 0) := by
      intro s a b ha hb hmin hab
      have hi' : JExact i 0 (0 - 1) := OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
      have hia : JExact (i * (1 + s)) a (a - 1) := by simpa only [zero_add] using hi'.mul_loss ha
      refine localPN_given hia.val hb.val (r := if p.val = 3 then -19 / 110 else 0) ?_ (by simp [hmin])
      intro z hz
      have hzu : JExact (z ^ 3) (a - b) (a - b - 1) := by rw [hz]; exact hia.div_loss hb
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
    have hfar0 := hfar h1p h1m (min_eq_left (by linarith))
      (le_trans (by linarith) (neg_le_abs _))
    have hfar2 : LocalPN p w (i * (1 + -r')) (1 - -r') (if p.val = 3 then -19 / 110 else 0) :=
      hfar (s := -r') (a := (3 * k : ℕ)) (b := 0)
        (by rw [← sub_eq_add_neg]; exact h1m) (by rw [sub_neg_eq_add]; exact h1p)
        (min_eq_right (by linarith)) (le_trans (by linarith) (le_abs_self _))
    obtain ⟨haT, hbT, hcT⟩ := OrderTriple.chart_X hi true h2u (by linarith) (by linarith) hr1
    obtain ⟨haF, hbF, hcF⟩ := OrderTriple.chart_X hi false h2u (by linarith) (by linarith) hr1
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg, zero_div] at haT hbT hcT haF hbF hcF
    by_cases hp3 : p.val = 3
    · simp only [hp3, ↓reduceIte]
      have hL3 : Neighbours.Lease3 (Neighbours.Bid p) (3 * k : ℕ)
          (if k = 1 then 1.030488 else 2.066245 + 0.45182 * ((3 * k : ℕ) - 5)) := by
        by_cases hk1 : k = 1
        · subst hk1; simp; exact Neighbours.tri_three le_rfl
        · simp only [hk1, ↓reduceIte]
          have h5 : (5 : ℝ) ≤ (3 * k : ℕ) := by exact_mod_cast (show 5 ≤ 3 * k by omega)
          exact Neighbours.tri_five h5 le_rfl
      obtain ⟨aS, aL, hbS, hbL, hsum⟩ := hL3
      have hloc3 : LocalPN p w (i * (1 + -(i * r'))) (1 - -(i * r')) (aS + 1 / 2) := by
        apply localPN_zeros haT hbT
        intro z hz
        have hch := Neighbours.chart_three hw hp3 (b := true) (by rwa [hz]) hmR
        rw [show OrderTriple.contact3 true (3 * k : ℕ) = (3 * k : ℕ) - 3 / 2 by
              norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
            show OrderTriple.extra true = 1 / 2 by rfl] at hch
        exact hch.net (by linarith) (by linarith) hbS le_rfl
      have hloc1 : LocalPN p w (i * (1 + i * r')) (1 - i * r') aL := by
        apply localPN_zeros haF hbF
        intro z hz
        have hzb : JBound (z ^ 3 - Shape.ε false) (3 * k : ℕ) ((3 * k : ℕ) - 1) := by
          rw [hz, Shape.ε]; simpa only [Bool.false_eq_true, ↓reduceIte] using hcF
        have hch := Neighbours.chart_three hw hp3 (b := false) hzb hmR
        rw [show OrderTriple.contact3 false (3 * k : ℕ) = (3 * k : ℕ) - 1 / 2 by
              simp [OrderTriple.contact3, OrderTriple.extra],
            show OrderTriple.extra false = 0 by rfl] at hch
        exact hch.net (by linarith) (by linarith) hbL (by linarith)
      refine ⟨-19 / 110, aL, -19 / 110, aS + 1 / 2, by simpa [hp3] using hfar0, hloc1,
        by simpa [hp3] using hfar2, hloc3, ?_⟩
      by_cases hk1 : k = 1
      · subst hk1; simp at hsum; linarith
      · simp only [hk1, ↓reduceIte] at hsum
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        have h3k : ((3 * k : ℕ) : ℝ) = 3 * k := by push_cast; ring
        rw [h3k] at hsum
        linarith
    · simp only [hp3, ↓reduceIte]
      obtain ⟨aS, aL, hbS, hbL, hsum⟩ := Neighbours.lease_base (p := p) (3 * k) hm3
      have hloc3 : LocalPN p w (i * (1 + -(i * r'))) (1 - -(i * r')) aS := by
        apply localPN_zeros haT hbT
        intro z hz
        have hch := Neighbours.chart_ordinary hw hp3 (b := true) (by rwa [hz]) (by linarith)
        exact hch.net (by linarith) (by linarith) hbS (by linarith)
      have hloc1 : LocalPN p w (i * (1 + i * r')) (1 - i * r') aL := by
        apply localPN_zeros haF hbF
        intro z hz
        have hch := Neighbours.chart_ordinary hw hp3 (b := false)
          (by simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) _ _)) (by linarith)
        exact hch.net (by linarith) (by linarith) hbL (by linarith)
      have h3k : ((3 * k : ℕ) : ℝ) = 3 * k := by push_cast; ring
      rw [h3k] at hsum
      refine ⟨0, aL, 0, aS, by simpa [hp3] using hfar0, hloc1, by simpa [hp3] using hfar2, hloc3, ?_⟩
      linarith
  have hsq : ∀ {r' : PadicAlgCl p.val},
      JExact (r' ^ 2 - 1) (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1) →
      orbitPN (p := p) w i r' (1.16925 * k - (if p.val = 3 then 38 / 55 else 0)) := by
    intro r' hr2
    rcases hr2.peel_sq_one h2u (by linarith) (by linarith) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hchosen (by simpa using ha) (by simpa using hb)
    · apply orbitPN_neg
      exact hchosen (by rw [show -r' - 1 = -(r' + 1) by ring]; simpa using ha.neg)
        (by rw [show -r' + 1 = -(r' - 1) by ring]; simpa using hb.neg)
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul] at hr4
  rcases hr4.peel_sq_one h2u (by linarith) (by linarith) with ⟨ha, _⟩ | ⟨ha, _⟩
  · exact hsq (by simpa using ha)
  · apply orbitPN_i hi
    apply hsq
    rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
    simpa using ha.neg

private lemma localPN_X_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 4) 0 0)
    (hy : JExact (y ^ 4) ((5 * k : ℕ) / 2 : ℝ) ((5 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (i * (x + y)) (x - y) (-(if Even k then 19 / 55 else 57 / 88)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5k : ((5 * k : ℕ) : ℝ) / 2 = 5 * (k : ℝ) / 2 := by push_cast; ring
  rw [h5k] at hy
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h4val : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 2 := by
    simpa [hp] using (OrderTriple.four_val (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y (5 * (k : ℝ) / 8) := by
    have h := hy.val.of_pow (by decide : 4 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  have hpos : (0 : ℝ) < 5 * (k : ℝ) / 8 := by linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    have h := (OrderTriple.i_val hi).mul (hvx.add_of_lt hvy.bound hpos)
    rwa [zero_add] at h
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound hpos
  let D : ℝ := if Even k then 1 else 3 / 2
  have hD_le : D ≤ 3 / 2 := by dsimp [D]; split <;> norm_num
  have hD_ge : 1 ≤ D := by dsimp [D]; split <;> norm_num
  have hr4 : JExact ((y / x) ^ 4) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) := by
    rw [div_pow]
    have h := hy.div_loss (hx.mono (show (0 : ℝ) - D ≤ 0 by linarith))
    rwa [sub_zero] at h
  have hr : JExact (y / x) (5 * (k : ℝ) / 8) (5 * (k : ℝ) / 8 - D - 2) := by
    have h := hr4.of_pow h4val
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  let L : ℝ := if Even k then 1 else 15 / 8
  have hL1 : 1 ≤ L := by dsimp [L]; split <;> norm_num
  have hLd : -L ≤ 1 + (5 * (k : ℝ) / 8 - D - 2) := by
    dsimp [L, D]
    split_ifs with hev
    · obtain ⟨q, hq⟩ := hev
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith
    · linarith
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = i * (1 + y / x) / (1 - y / x) := by rw [hz]; field_simp [hvx.ne]
  have hiL : JExact i 0 (0 - L) :=
    (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by linarith)
  have hzu : JExact (z ^ 3) 0 (-L) := by
    simpa using OrderTriple.unit_quotient hpos (by norm_num) hr h2val hiL (by linarith) hLd hzeq
  have hnet := net_two_unit_pn hw hp hzu (by linarith)
  have hval : 19 / 55 * (-L) = -(if Even k then 19 / 55 else 57 / 88) := by
    dsimp [L]; split <;> norm_num
  rwa [hval] at hnet

private lemma localPN_X_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 4) 0 0) (hy : JExact (y ^ 4) 0 0)
    (hdiff : JExact (x ^ 4 - y ^ 4) ((3 * k : ℕ) / 2 : ℝ)
      ((3 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    orbitPN (p := p) w i (y / x)
      (4 * (rA * (3 * k : ℕ) - (if Even k then 57 / 100 else 57 / 88))) := by
  have h3k : ((3 * k : ℕ) : ℝ) / 2 = 3 * (k : ℝ) / 2 := by push_cast; ring
  rw [h3k] at hdiff
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h4val : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 2 := by
    simpa [hp] using (OrderTriple.four_val (p := p.val))
  have h1i : VExact p.val (1 + i) (1 / 2) := OrderTriple.val_one_i hi h2val
  have h1ni : VExact p.val (1 - i) (1 / 2) := by
    have := OrderTriple.val_one_i (i := -i) (by rw [neg_sq]; exact hi) h2val
    simpa [sub_eq_add_neg] using this
  let r := y / x
  let D : ℝ := if Even k then 1 else 3 / 2
  have hD_le : D ≤ 3 / 2 := by dsimp [D]; split <;> norm_num
  have hD_ge : 1 ≤ D := by dsimp [D]; split <;> norm_num
  have hr4_unit : JExact (r ^ 4) 0 0 := by rw [div_pow]; simpa using hy.div hx
  have h1mr4 : JExact (r ^ 4 - 1) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) := by
    have heq : r ^ 4 - 1 = -(x ^ 4 - y ^ 4) / x ^ 4 := by
      dsimp [r]; rw [div_pow, neg_sub, sub_div, div_self hx.val.ne]
    rw [heq]
    have h := hdiff.neg.div_loss (hx.mono (show (0 : ℝ) - D ≤ 0 by linarith))
    rwa [sub_zero] at h
  have hr_unit : VExact p.val r 0 := by simpa using hr4_unit.val.of_pow (by decide)
  by_cases hk1 : k = 1
  · subst hk1
    have hnotE : ¬ Even (1 : ℕ) := by decide
    simp only [hnotE, ↓reduceIte, Nat.cast_one, mul_one] at h1mr4 ⊢
    have hD1 : D = 3 / 2 := by simp [D]
    rw [hD1] at h1mr4
    have hall_38 : ∀ s : PadicAlgCl p.val, s ^ 4 = r ^ 4 → VExact p.val (1 - s) (3 / 8) := by
      intro s hs4
      have hprod : VExact p.val ((1 - s) * (1 + s) * (1 - i * s) * (1 + i * s)) (3 / 2) := by
        have heq : (1 - s) * (1 + s) * (1 - i * s) * (1 + i * s) = -(r ^ 4 - 1) := by
          rw [← hs4]; linear_combination -(1 - s ^ 2) * s ^ 2 * hi
        rw [heq]; exact h1mr4.val.neg
      have hne0 : 1 - s ≠ 0 := fun e => hprod.ne (by simp [e])
      obtain ⟨v, hv⟩ := VExact.exists (p := p.val) hne0
      have hlt_half : v < 1 / 2 := by
        by_contra! hge
        have hb1 : VBound p.val (1 - s) (1 / 2) := hv.bound.mono hge
        have hb2 : VBound p.val (1 + s) (1 / 2) := by
          rw [show 1 + s = 2 - (1 - s) by ring]
          exact (h2val.bound.mono (by norm_num)).sub hb1
        have hb3 : VBound p.val (1 - i * s) (1 / 2) := by
          rw [show 1 - i * s = (1 - i) + i * (1 - s) by ring]
          exact h1ni.bound.add (by simpa using (OrderTriple.i_val hi).bound.mul hb1)
        have hb4 : VBound p.val (1 + i * s) (1 / 2) := by
          rw [show 1 + i * s = (1 + i) - i * (1 - s) by ring]
          exact h1i.bound.sub (by simpa using (OrderTriple.i_val hi).bound.mul hb1)
        have htot := (((hb1.mul hb2).mul hb3).mul hb4)
        have hle := hprod.bound_iff.mp htot
        norm_num at hle
      have hv2 : VExact p.val (1 + s) v := by
        rw [show 1 + s = -(1 - s) + 2 by ring]
        exact hv.neg.add_of_lt h2val.bound (by linarith)
      have hv3 : VExact p.val (1 - i * s) v := by
        have h3 : VExact p.val (i * (1 - s)) v := by simpa using (OrderTriple.i_val hi).mul hv
        rw [show 1 - i * s = i * (1 - s) + (1 - i) by ring]
        exact h3.add_of_lt h1ni.bound hlt_half
      have hv4 : VExact p.val (1 + i * s) v := by
        have h4 : VExact p.val (-(i * (1 - s))) v := by simpa using ((OrderTriple.i_val hi).mul hv).neg
        rw [show 1 + i * s = -(i * (1 - s)) + (1 + i) by ring]
        exact h4.add_of_lt h1i.bound hlt_half
      have hsum := (((hv.mul hv2).mul hv3).mul hv4).unique hprod
      rwa [show v = 3 / 8 by linarith] at hv
    have hrJ : JExact r 0 (-2) := by
      have := (show JExact (r ^ 4) 0 (0 - 0) by simpa using hr4_unit).of_pow h4val
      simpa using this
    have hpt : ∀ s : PadicAlgCl p.val, s ^ 4 = r ^ 4 → JExact s 0 (-2) →
        LocalPN p w (i * (1 + s)) (1 - s) (1 / 8 - 133 / 220) := by
      intro s hs4 hsJ
      have h1ms := hall_38 s hs4
      have h1ps : VExact p.val (1 + s) (3 / 8) := by
        simpa [sub_neg_eq_add] using hall_38 (-s) (by rw [neg_pow, show (-1 : PadicAlgCl p.val) ^ 4 = 1 by norm_num, one_mul, hs4])
      have hia : VExact p.val (i * (1 + s)) (3 / 8) := by
        simpa using (OrderTriple.i_val hi).mul h1ps
      refine localPN_given hia h1ms (r := -133 / 220) ?_ (by norm_num)
      intro z hz
      have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
      have h2s : JExact (2 * s) 1 (-1) := by
        have h := h2J.mul hsJ
        rw [add_zero] at h
        exact h.mono (le_min (by norm_num) (by norm_num))
      have h1msJ : JExact (1 - s) (3 / 8) (-2) :=
        ((JExact.one.bound.mono le_rfl (by norm_num)).sub hsJ.bound).exact h1ms
      have hq : JExact (2 * s / (1 - s)) (5 / 8) (-7 / 4) := by
        have h := h2s.div h1msJ
        rw [show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num] at h
        exact h.mono (le_min (by norm_num) (by norm_num))
      have h1q : JExact (1 + 2 * s / (1 - s)) 0 (-7 / 4) :=
        (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
      have hiJ : JExact i 0 (-1) := by
        simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
      have hzu : JExact (z ^ 3) 0 (-7 / 4) := by
        rw [hz, show i * (1 + s) / (1 - s) = i * (1 + 2 * s / (1 - s)) by
          field_simp [h1ms.ne]; ring]
        simpa using (hiJ.mul h1q).mono (by norm_num)
      have hnet := net_two_unit_pn hw hp hzu (by norm_num)
      convert hnet using 1; norm_num
    have hiJ : JExact i 0 (-1) := by
      simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
    have hirJ : JExact (i * r) 0 (-2) := by
      simpa using (hiJ.mul hrJ).mono (by norm_num)
    refine ⟨1 / 8 - 133 / 220, 1 / 8 - 133 / 220, 1 / 8 - 133 / 220, 1 / 8 - 133 / 220,
      hpt r rfl hrJ,
      hpt (i * r) (by calc (i * r) ^ 4 = (i ^ 2) ^ 2 * r ^ 4 := by ring
                           _ = r ^ 4 := by rw [hi]; ring) hirJ,
      hpt (-r) (by rw [neg_pow]; norm_num) hrJ.neg,
      hpt (-(i * r)) (by calc (-(i * r)) ^ 4 = (i ^ 2) ^ 2 * r ^ 4 := by ring
                              _ = r ^ 4 := by rw [hi]; ring) hirJ.neg,
      ?_⟩
    unfold rA; norm_num
  · by_cases hk2 : k = 2
    · subst hk2
      have hE2 : Even (2 : ℕ) := ⟨1, rfl⟩
      simp only [hE2, ↓reduceIte, Nat.cast_ofNat] at h1mr4 ⊢
      have hD2 : D = 1 := by simp [D]
      rw [hD2] at h1mr4
      norm_num at h1mr4
      have hsq_case : ∀ s : PadicAlgCl p.val, JExact (s ^ 2 - 1) 2 1 →
          orbitPN (p := p) w i s (4 * (rA * (3 * 2 : ℕ) - 57 / 100)) := by
        intro s hs2
        have hv1 : VExact p.val (1 - s) 1 ∧ VExact p.val (1 + s) 1 := by
          have hprod : VExact p.val ((1 - s) * (1 + s)) 2 := by
            rw [show (1 - s) * (1 + s) = -(s ^ 2 - 1) by ring]; exact hs2.val.neg
          obtain ⟨v, hv⟩ := VExact.exists (p := p.val) (left_ne_zero_of_mul hprod.ne)
          have hveq : v = 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hv2 : VExact p.val (1 + s) v := by
                rw [show 1 + s = -(1 - s) + 2 by ring]; exact hv.neg.add_of_lt h2val.bound hlt
              have := (hv.mul hv2).unique hprod
              linarith
            · have hv2 : VExact p.val (1 + s) 1 := by
                rw [show 1 + s = 2 - (1 - s) by ring]; exact h2val.sub_of_lt hv.bound hgt
              have := (hv.mul hv2).unique hprod
              linarith
          subst hveq
          refine ⟨hv, ?_⟩
          have hv2 := hprod.div hv
          rw [mul_div_cancel_left₀ _ hv.ne] at hv2
          rwa [show (2 : ℝ) - 1 = 1 by norm_num] at hv2
        have hs2J : JExact (s ^ 2) 0 0 := by
          have h := JExact.one.add_of_lt hs2.bound (by norm_num : (0 : ℝ) < 2)
          rw [add_sub_cancel] at h
          exact h.mono (by norm_num)
        have hsJ : JExact s 0 (-1) := by simpa using OrderTriple.root_square hs2J
        have hiJ : JExact i 0 (-1) := by
          simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
        have hisJ : JExact (i * s) 0 (-1) := by
          simpa using (show JExact i 0 (0 - 1) by simpa using hiJ).mul_loss
            (show JExact s 0 (0 - 1) by simpa using hsJ)
        have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
        have hfar_k2 : ∀ t : PadicAlgCl p.val, VExact p.val (1 - t) 1 → VExact p.val (1 + t) 1 →
            JExact t 0 (-1) → LocalPN p w (i * (1 + t)) (1 - t) (1 / 3 - 38 / 55) := by
          intro t h1mt h1pt htJ
          have hia : VExact p.val (i * (1 + t)) 1 := by simpa using (OrderTriple.i_val hi).mul h1pt
          refine localPN_given hia h1mt (r := -38 / 55) ?_ (by norm_num)
          intro z hz
          have h2t : JExact (2 * t) 1 0 := by
            have h := h2J.mul htJ; rw [add_zero] at h
            exact h.mono (le_min (by norm_num) (by norm_num))
          have h1mtJ : JExact (1 - t) 1 (-1) :=
            ((JExact.one.bound.mono le_rfl (by norm_num)).sub htJ.bound).exact h1mt
          have hq : JExact (2 * t / (1 - t)) 0 (-2) := by
            have h := h2t.div h1mtJ; rw [sub_self] at h
            exact h.mono (le_min (by norm_num) (by norm_num))
          have h1q : JExact (1 + 2 * t / (1 - t)) 0 (-2) := by
            have hv0 : VExact p.val (1 + 2 * t / (1 - t)) 0 := by
              have : 1 + 2 * t / (1 - t) = (1 + t) / (1 - t) := by field_simp [h1mt.ne]; ring
              rw [this]; simpa using h1pt.div h1mt
            exact ((JExact.one.bound.mono le_rfl (by norm_num)).add hq.bound).exact hv0
          have hzu : JExact (z ^ 3) 0 (-2) := by
            rw [hz, show i * (1 + t) / (1 - t) = i * (1 + 2 * t / (1 - t)) by
              field_simp [h1mt.ne]; ring]
            simpa using (hiJ.mul h1q).mono (by norm_num)
          have hnet := net_two_unit_pn hw hp hzu (by norm_num)
          convert hnet using 1; norm_num
        have hmid_k2 : ∀ t : PadicAlgCl p.val, VExact p.val (1 - t) (1 / 2) →
            VExact p.val (1 + t) (1 / 2) → JExact t 0 (-1) →
            LocalPN p w (i * (1 + t)) (1 - t) (1 / 6 - 19 / 55) := by
          intro t h1mt h1pt htJ
          have hia : VExact p.val (i * (1 + t)) (1 / 2) := by
            simpa using (OrderTriple.i_val hi).mul h1pt
          refine localPN_given hia h1mt (r := -19 / 55) ?_ (by norm_num)
          intro z hz
          have h2t : JExact (2 * t) 1 0 := by
            have h := h2J.mul htJ; rw [add_zero] at h
            exact h.mono (le_min (by norm_num) (by norm_num))
          have h1mtJ : JExact (1 - t) (1 / 2) (-1) :=
            ((JExact.one.bound.mono le_rfl (by norm_num)).sub htJ.bound).exact h1mt
          have hq : JExact (2 * t / (1 - t)) (1 / 2) (-1) := by
            have h := h2t.div h1mtJ; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
            exact h.mono (le_min (by norm_num) (by norm_num))
          have h1q : JExact (1 + 2 * t / (1 - t)) 0 (-1) :=
            (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
          have hzu : JExact (z ^ 3) 0 (-1) := by
            rw [hz, show i * (1 + t) / (1 - t) = i * (1 + 2 * t / (1 - t)) by
              field_simp [h1mt.ne]; ring]
            simpa using (hiJ.mul h1q).mono (by norm_num)
          have hnet := net_two_unit_pn hw hp hzu (by norm_num)
          convert hnet using 1; norm_num
        have h1m_is : VExact p.val (1 - i * s) (1 / 2) := by
          rw [show 1 - i * s = (1 - i) + i * (1 - s) by ring]
          exact h1ni.add_of_lt (by simpa using (OrderTriple.i_val hi).bound.mul hv1.1.bound) (by norm_num)
        have h1p_is : VExact p.val (1 + i * s) (1 / 2) := by
          rw [show 1 + i * s = (1 + i) - i * (1 - s) by ring]
          exact h1i.sub_of_lt (by simpa using (OrderTriple.i_val hi).bound.mul hv1.1.bound) (by norm_num)
        refine ⟨1 / 3 - 38 / 55, 1 / 6 - 19 / 55, 1 / 3 - 38 / 55, 1 / 6 - 19 / 55,
          hfar_k2 s hv1.1 hv1.2 hsJ,
          hmid_k2 (i * s) h1m_is h1p_is hisJ,
          hfar_k2 (-s) (by simpa [sub_neg_eq_add] using hv1.2)
            (by simpa [← sub_eq_add_neg] using hv1.1) hsJ.neg,
          hmid_k2 (-(i * s)) (by simpa [sub_neg_eq_add] using h1p_is)
            (by simpa [← sub_eq_add_neg] using h1m_is) hisJ.neg,
          ?_⟩
        unfold rA; norm_num
      have h1mr4' : JExact ((r ^ 2) ^ 2 - 1) 3 (3 - 1) := by
        rw [← pow_mul, show 2 * 2 = 4 by decide]; norm_num; exact h1mr4
      rcases h1mr4'.peel_sq_one h2val (by norm_num) (by norm_num) with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hsq_case r (by norm_num at ha; exact ha)
      · apply orbitPN_i hi
        apply hsq_case (i * r)
        rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
        norm_num at ha; exact ha.neg
    · -- k >= 3
      have hk3 : 3 ≤ k := by omega
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hpeel : ∀ {s : PadicAlgCl p.val} {m : ℝ},
          JExact (s ^ 2 - 1) m (m - D) → D + 1 < m →
          (JExact (s - 1) (m - 1) (m - 1 - D) ∧ JExact (s + 1) 1 0) ∨
          (JExact (s + 1) (m - 1) (m - 1 - D) ∧ JExact (s - 1) 1 0) := by
        intro s m hs hm
        have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
        have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) m (m - D) →
            ‖t - 1‖ ≤ ‖t + 1‖ → JExact (t - 1) (m - 1) (m - 1 - D) ∧ JExact (t + 1) 1 0 := by
          intro t ht hle
          have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
            rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (by rw [norm_neg, max_eq_left hle])
          have hnear : VBound p.val (t - 1) (m - 1) := by
            apply h2val.cancel_left
            rw [add_sub_cancel]
            apply ht.val.bound.of_norm_le
            rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
            exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
          have htp : VExact p.val (t + 1) 1 := by
            rw [show t + 1 = 2 + (t - 1) by ring]
            exact h2val.add_of_lt hnear (by linarith)
          have htm : VExact p.val (t - 1) (m - 1) := by
            have h := ht.val.div htp
            rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by
              have := htp.ne; field_simp; ring] at h
            exact h
          have hjb : JBound (t - 1) (m - D) (m - D - 1) := by
            have h1 := (ht.bound.mono (by linarith : m - D + 1 ≤ m) (by linarith)).peel_one
              (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
              le_rfl (hnear.mono (by linarith)) (by linarith)
            simpa only [add_sub_cancel_right] using h1
          have htmJ : JExact (t - 1) (m - 1) (m - 1 - D) :=
            ((hjb.tighten htm.bound).mono le_rfl (by linarith)).exact htm
          have htpJ : JExact (t + 1) 1 0 := by
            have h2J : JBound (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).tighten h2val.bound
            have hsumJ := h2J.add (htmJ.bound.mono (by linarith) (by linarith))
            rw [show (2 : PadicAlgCl p.val) + (t - 1) = t + 1 by ring] at hsumJ
            exact hsumJ.exact htp
          exact ⟨htmJ, htpJ⟩
        rcases le_total ‖s - 1‖ ‖s + 1‖ with hle | hle
        · exact Or.inl (haux s hs hle)
        · right
          have h := haux (-s) (by rwa [neg_sq])
            (by rw [show -s - 1 = -(s + 1) by ring, show -s + 1 = -(s - 1) by ring,
                norm_neg, norm_neg]; exact hle)
          exact ⟨by rw [show s + 1 = -(-s - 1) by ring]; exact h.1.neg,
                 by rw [show s - 1 = -(-s + 1) by ring]; exact h.2.neg⟩
      have hchosen : ∀ {s : PadicAlgCl p.val},
          JExact (s - 1) (3 * (k : ℝ) / 2 - 2) (3 * (k : ℝ) / 2 - 2 - D) →
          JExact (s + 1) 1 0 →
          orbitPN (p := p) w i s (4 * (rA * (3 * k : ℕ) - (if Even k then 57 / 100 else 57 / 88))) := by
        intro s hs1 hsp1
        have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
        have h1ms : JExact (1 - s) (3 * (k : ℝ) / 2 - 2) (3 * (k : ℝ) / 2 - 2 - D) := by
          rw [← neg_sub]; exact hs1.neg
        have h1ps : JExact (1 + s) 1 (1 - D) := (add_comm s 1 ▸ hsp1).mono (by linarith)
        have hfar : ∀ {t : PadicAlgCl p.val} {a b : ℝ},
            JExact (1 + t) a (a - D) → JExact (1 - t) b (b - D) →
            min a b = 1 → |a - b| = 3 * (k : ℝ) / 2 - 3 →
            LocalPN p w (i * (1 + t)) (1 - t) (1 / 3 + 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3)) := by
          intro t a b ha hb hmin hab
          have hiJ : JExact i 0 (0 - D) :=
            (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by linarith)
          have hia : JExact (i * (1 + t)) a (a - D) := by simpa only [zero_add] using hiJ.mul_loss ha
          refine localPN_given hia.val hb.val (r := 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3)) ?_ (by rw [hmin]; linarith)
          intro z hz
          have hzu : JExact (z ^ 3) (a - b) (a - b - D) := by rw [hz]; exact hia.div_loss hb
          refine net_off_pn (p := p) (m := a - b) (D := D)
            (d := min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3)) hw hzu (fun h => by omega)
            (le_trans (min_le_left _ _) (by simp [Shape.vd, Shape.wild, Shape.n, hp]))
            (le_trans (min_le_right _ _) (by simp [Shape.vd, Shape.wild, Shape.n, hp, hab]))
        have hfar0 := hfar h1ps h1ms (min_eq_left (by linarith)) (by
          rw [abs_of_nonpos (by linarith)]; ring)
        have hfar2 : LocalPN p w (i * (1 + -s)) (1 - -s)
            (1 / 3 + 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3)) :=
          hfar (t := -s) (a := 3 * (k : ℝ) / 2 - 2) (b := 1)
            (by rw [← sub_eq_add_neg]; exact h1ms) (by rw [sub_neg_eq_add]; exact h1ps)
            (min_eq_right (by linarith)) (by rw [abs_of_nonneg (by linarith)]; ring)
        let meff : ℝ := 3 * (k : ℝ) / 2 - 2 - (D - 1)
        have hmeff_ge2 : 2 ≤ meff := by dsimp [meff, D]; split <;> linarith
        have hmeff_le : meff ≤ 3 * (k : ℝ) / 2 - 2 := by dsimp [meff, D]; split <;> linarith
        have hs1_bd : JBound (s - 1) meff (meff - 1) :=
          hs1.bound.mono hmeff_le (by dsimp [meff]; linarith)
        have hturn : ∀ j : Bool,
            VExact p.val (i * (1 + -Shape.ε j * i * s)) (1 / 2) ∧
            VExact p.val (1 - -Shape.ε j * i * s) (1 / 2) ∧
            JBound (i * (1 + -Shape.ε j * i * s) / (1 - -Shape.ε j * i * s) - Shape.ε j)
              meff (meff - 1) := by
          intro j
          have he : (Shape.ε j : PadicAlgCl p.val) ^ 2 = 1 := by cases j <;> simp [Shape.ε]
          have h1 : VExact p.val (1 + -Shape.ε j * i * s) (1 / 2) :=
            OrderTriple.turn_val (by rw [mul_pow, neg_sq, he, hi, one_mul]) h2val hs1.val
              (by linarith)
          have h2 : VExact p.val (1 - -Shape.ε j * i * s) (1 / 2) := by
            rw [sub_eq_add_neg, ← neg_mul]
            exact OrderTriple.turn_val (by rw [neg_sq, mul_pow, neg_sq, he, hi, one_mul])
              h2val hs1.val (by linarith)
          refine ⟨by simpa using (OrderTriple.i_val hi).mul h1, h2, ?_⟩
          let q := (s - 1) / 2
          have heq : s = 1 + 2 * q := by unfold q; ring
          have hq := hs1_bd.div_loss (JExact.two_of h2val)
          have hq0 : JBound q 0 (0 - 1) := hq.mono (by linarith) (by linarith)
          have h1q : JBound (1 + q) 0 (0 - 1) := (JExact.one.bound.mono le_rfl (by norm_num)).add hq0
          have h2q : JBound (2 * q) meff (meff - 1) := by
            rw [show 2 * q = s - 1 by unfold q; ring]; exact hs1_bd
          have h4 : JBound (2 * q * (1 + q)) meff (meff - 1) := by
            simpa only [add_zero] using h2q.mul_loss h1q
          have hd : JExact (1 + 2 * q * (1 + q)) 0 (0 - 1) :=
            (JExact.one.add_of_lt h4 (by linarith)).mono (le_min (by norm_num) (by linarith))
          have hi' : JBound i 0 (0 - 1) :=
            (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).bound
          have heJ : JBound (Shape.ε j : PadicAlgCl p.val) 0 (0 - 1) := by
            cases j
            · simpa [Shape.ε] using JExact.one.neg.bound.mono le_rfl (by norm_num)
            · simpa [Shape.ε] using JExact.one.bound.mono le_rfl (by norm_num)
          have h5 : JBound (i * (1 + q) + Shape.ε j * q) 0 (0 - 1) := by
            simpa only [add_zero] using (hi'.mul_loss h1q).add (heJ.mul_loss hq0)
          have hne_t : 1 - -Shape.ε j * i * (1 + 2 * q) ≠ 0 := by rw [← heq]; exact h2.ne
          rw [heq, OrderTriple.turn_formula hi he hd.val.ne hne_t]
          simpa only [add_zero, sub_zero] using (h2q.neg.mul_loss h5).div_loss hd
        obtain ⟨haT, hbT, hcT⟩ := hturn true
        obtain ⟨haF, hbF, hcF⟩ := hturn false
        simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg] at haT hbT hcT haF hbF hcF
        have hloc_active : ∃ aS aL : ℝ,
            LocalPN p w (i * (1 + -(i * s))) (1 - -(i * s)) (aS + 1 / 6) ∧
            LocalPN p w (i * (1 + i * s)) (1 - i * s) (aL + 1 / 6) ∧
            (if k = 3 then 0.249024 else if k = 4 then 1.6603 else 2.13706 + 0.45182 * (meff - 5)) ≤ aS + aL := by
          by_cases hk3' : k = 3
          · refine ⟨0.249024, 0, ?_, ?_, by simp [hk3']⟩
            · refine localPN_given haT hbT (r := 0.249024) ?_ (by norm_num)
              intro z hz
              have hzb : JBound (z ^ 3 - 1) (3 / 2) (3 / 2 - 1) :=
                (by rwa [hz] : JBound (z ^ 3 - 1) meff (meff - 1)).mono (by linarith) (by linarith)
              have hch := Neighbours.chart_ordinary hw (by omega) (b := true) hzb (by norm_num)
              rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num] at hch
              exact hch.net (by norm_num) (by norm_num)
                (Neighbours.Bid.of_income (by norm_num) Neighbours.baseS3) (by norm_num)
            · refine localPN_given haF hbF (r := 0) ?_ (by norm_num)
              intro z hz
              have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
                simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) meff (meff - 1))
              have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
              have hbid0 : Neighbours.Bid p (Shape.hex.weightLog false) meff (meff - 1) 0 := by
                apply Neighbours.Bid.of_income (w := 0) le_rfl
                unfold Neighbours.income
                rw [OrderTriple.cut_zero (by norm_num) (by norm_num),
                    OrderTriple.cut_zero (by norm_num) (by norm_num),
                    OrderTriple.cut_zero (by norm_num) (by norm_num),
                    OrderTriple.cut_zero (by norm_num) (by norm_num),
                    min_eq_left (by linarith : (0 : ℝ) ≤ meff),
                    min_eq_left (by linarith : (0 : ℝ) ≤ meff - 1),
                    min_eq_left (by linarith : (0 : ℝ) ≤ 2 * meff - (meff - 1))]
                norm_num
              exact hch.net (by linarith) (by linarith) hbid0 (by norm_num)
          · by_cases hk4 : k = 4
            · have hme4 : meff = 4 := by
                subst hk4; dsimp [meff, D]; have hE4 : Even (4 : ℕ) := ⟨2, rfl⟩
                simp only [hE4, ↓reduceIte]; norm_num
              obtain ⟨aS, aL, hbS, hbL, hsum⟩ := Neighbours.lease_four (p := p) (g := 1.6603) le_rfl
              refine ⟨aS, aL, ?_, ?_, by simp [hk4]; exact hsum⟩
              · refine localPN_given haT hbT (r := aS) ?_ (by norm_num)
                intro z hz
                have hch := Neighbours.chart_ordinary hw (by omega) (b := true)
                  (by rw [hme4] at hcT; rwa [hz]) (by norm_num)
                exact hch.net (by norm_num) (by norm_num) hbS (by norm_num)
              · refine localPN_given haF hbF (r := aL) ?_ (by norm_num)
                intro z hz
                have hch := Neighbours.chart_ordinary hw (by omega) (b := false)
                  (by rw [hme4] at hcF; simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) 4 (4 - 1)))
                  (by norm_num)
                exact hch.net (by norm_num) (by norm_num) hbL (by norm_num)
            · have hk5 : 5 ≤ k := by omega
              have hk5R : (5 : ℝ) ≤ k := by exact_mod_cast hk5
              have hme5 : 5 ≤ meff := by dsimp [meff, D]; split <;> linarith
              obtain ⟨aS, aL, hbS, hbL, hsum⟩ :=
                Neighbours.lease_five (p := p) hme5 (g := 2.13706 + 0.45182 * (meff - 5)) le_rfl
              refine ⟨aS, aL, ?_, ?_, by simp [hk3', hk4]; exact hsum⟩
              · refine localPN_given haT hbT (r := aS) ?_ (by norm_num)
                intro z hz
                have hch := Neighbours.chart_ordinary hw (by omega) (b := true)
                  (by rwa [hz]) (by linarith)
                exact hch.net (by linarith) (by linarith) hbS (by norm_num)
              · refine localPN_given haF hbF (r := aL) ?_ (by norm_num)
                intro z hz
                have hch := Neighbours.chart_ordinary hw (by omega) (b := false)
                  (by simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) meff (meff - 1)))
                  (by linarith)
                exact hch.net (by linarith) (by linarith) hbL (by norm_num)
        obtain ⟨aS, aL, hloc3, hloc1, hact⟩ := hloc_active
        refine ⟨1 / 3 + 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3), aL + 1 / 6,
          1 / 3 + 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3), aS + 1 / 6,
          hfar0, hloc1, hfar2, hloc3, ?_⟩
        by_cases hk3' : k = 3
        · subst hk3'
          have hnotE : ¬ Even (3 : ℕ) := by decide
          have hD3 : D = 3 / 2 := by simp [D, hnotE]
          simp only [hnotE, ↓reduceIte, hD3] at hact ⊢
          norm_num [rA] at hact ⊢; linarith
        · by_cases hk4 : k = 4
          · subst hk4
            have hE4 : Even (4 : ℕ) := ⟨2, rfl⟩
            have hD4 : D = 1 := by simp [D, hE4]
            simp only [hk3', ↓reduceIte, hE4, hD4] at hact ⊢
            norm_num [rA] at hact ⊢; linarith
          · have hk5 : 5 ≤ k := by omega
            have hk5R : (5 : ℝ) ≤ k := by exact_mod_cast hk5
            have hmin0 : min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3) = 0 :=
              min_eq_left (by dsimp [D]; split <;> linarith)
            rw [hmin0, mul_zero, add_zero]
            simp only [hk3', hk4, ↓reduceIte] at hact
            have h3kR : ((3 * k : ℕ) : ℝ) = 3 * k := by push_cast; ring
            rw [h3kR]
            unfold rA
            dsimp [meff, D] at hact ⊢
            split_ifs at hact ⊢ <;> linarith
      have hsq_step : ∀ {s : PadicAlgCl p.val},
          JExact (s ^ 2 - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) →
          orbitPN (p := p) w i s (4 * (rA * (3 * k : ℕ) - (if Even k then 57 / 100 else 57 / 88))) := by
        intro s hs2
        rcases hpeel hs2 (by dsimp [D]; split <;> linarith) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hchosen (by simpa [show 3 * (k : ℝ) / 2 - 1 - 1 = 3 * (k : ℝ) / 2 - 2 by ring] using ha) hb
        · apply orbitPN_neg
          exact hchosen
            (by rw [show -s - 1 = -(s + 1) by ring]
                simpa [show 3 * (k : ℝ) / 2 - 1 - 1 = 3 * (k : ℝ) / 2 - 2 by ring] using ha.neg)
            (by rw [show -s + 1 = -(s - 1) by ring]; exact hb.neg)
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul] at h1mr4
      rcases hpeel h1mr4 (by dsimp [D]; split <;> linarith) with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hsq_step ha
      · apply orbitPN_i hi
        apply hsq_step
        rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
        exact ha.neg

lemma two_div_a_or_b {a b c : GaussianInt} {n : ℕ}
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ 3 + b ^ 5 = c ^ n) :
    (2 ∣ gN a ∧ ¬ 2 ∣ gN b) ∨ (2 ∣ gN b ∧ ¬ 2 ∣ gN a) := by
  have h1i_not_c : ¬ (⟨1, 1⟩ : GaussianInt) ∣ c := mt one_add_i_dvd_iff.mp hc2
  have hodd_pow (z : GaussianInt) (m : ℕ) (h : ¬ 2 ∣ gN z) : ¬ 2 ∣ gN (z ^ m) := by
    rw [gN_pow]
    exact fun hd => h (Nat.prime_two.dvd_of_dvd_pow hd)
  have hc_odd : ¬ 2 ∣ gN (c ^ n) := hodd_pow c n hc2
  by_cases ha2 : 2 ∣ gN a
  · left; refine ⟨ha2, ?_⟩
    intro hb2
    apply hc_odd
    rw [← heqn]
    have h1 := one_add_i_dvd_iff.mpr ha2
    have h2 := one_add_i_dvd_iff.mpr hb2
    exact one_add_i_dvd_iff.mp (dvd_add (dvd_pow h1 (by decide)) (dvd_pow h2 (by decide)))
  · right; refine ⟨?_, ha2⟩
    by_contra hb2
    have hpar (z : GaussianInt) (h : ¬ 2 ∣ gN z) : (z.re - z.im) % 2 = 1 := by
      have hnd : ¬ (2 : ℤ) ∣ (z.re - z.im) := mt two_dvd_gN_iff.mpr h
      omega
    have h1 := hpar (a ^ 3) (hodd_pow a 3 ha2)
    have h2 := hpar (b ^ 5) (hodd_pow b 5 hb2)
    have h3 := hpar (c ^ n) hc_odd
    have hre : (c ^ n).re = (a ^ 3).re + (b ^ 5).re := by rw [← heqn]; rfl
    have him : (c ^ n).im = (a ^ 3).im + (b ^ 5).im := by rw [← heqn]; rfl
    omega

lemma b5_even_im_of_a_even {a b c : GaussianInt} {n : ℕ}
    (ha2 : 2 ∣ gN a) (hc_re : ¬ (2 : ℤ) ∣ (c ^ n).re) (hc_im : (2 : ℤ) ∣ (c ^ n).im)
    (heqn : a ^ 3 + b ^ 5 = c ^ n) :
    ¬ (2 : ℤ) ∣ (b ^ 5).re ∧ (2 : ℤ) ∣ (b ^ 5).im := by
  obtain ⟨q, hq⟩ := one_add_i_dvd_iff.mpr ha2
  have ha3 : (2 : ℤ) ∣ (a ^ 3).re ∧ (2 : ℤ) ∣ (a ^ 3).im := by
    have hcube : (⟨1, 1⟩ : GaussianInt) ^ 3 = ⟨-2, 2⟩ := by decide
    have h1 : a ^ 3 = ⟨-2, 2⟩ * q ^ 3 := by rw [hq, mul_pow, hcube]
    rw [h1]
    constructor
    · refine ⟨-(q ^ 3).re - (q ^ 3).im, ?_⟩; simp; ring
    · refine ⟨(q ^ 3).re - (q ^ 3).im, ?_⟩; simp; ring
  have hre : (b ^ 5).re = (c ^ n).re - (a ^ 3).re := by
    have := congrArg Zsqrtd.re heqn; simp at this; linarith
  have him : (b ^ 5).im = (c ^ n).im - (a ^ 3).im := by
    have := congrArg Zsqrtd.im heqn; simp at this; linarith
  refine ⟨?_, ?_⟩
  · intro hb; apply hc_re; rw [show (c ^ n).re = (b ^ 5).re + (a ^ 3).re by linarith]
    exact dvd_add hb ha3.1
  · rw [him]; exact dvd_sub hc_im ha3.2

lemma ineq_X {a b c : GaussianInt} {n : ℕ} (hn : 17 ≤ n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hc2 : ¬ 2 ∣ gN c) (hc_re : ¬ (2 : ℤ) ∣ (c ^ n).re) (hc_im : (2 : ℤ) ∣ (c ^ n).im)
    (heqn : a ^ 3 + b ^ 5 = c ^ n) :
    rA * log (gN (a ^ 3) : ℝ) - xTwoDef a b * log 2 - 19 / 110 * log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) +
        Real.sqrt (Real.sqrt (gN (b ^ 5) : ℝ))) / 6 + log 3 / 4 - 0.3028927 := by
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := by
    change i ^ 2 + ((0 : ℕ) : Qbar) * i + 1 = 0 at hi
    simp only [Nat.cast_zero, zero_mul, add_zero] at hi
    linear_combination hi
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 4 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ 5)) (show 0 < 4 by decide)
  let A : Bool × Fin 4 → Qbar := fun p => iB p.1 * (x p.1 + rot4 (iB p.1) (y p.1) p.2)
  let B : Bool × Fin 4 → Qbar := fun p => x p.1 - rot4 (iB p.1) (y p.1) p.2
  have hXY_ne : c ^ n ≠ b ^ 5 := by
    intro h; apply pow_ne_zero 3 ha0; linear_combination heqn + h
  have hne : ∀ q : Bool × Fin 4, A q ≠ 0 ∧ B q ≠ 0 := by
    rintro ⟨e, k⟩
    have hy4 : rot4 (iB e) (y e) k ^ 4 = embG (iB e) (hiB e) (b ^ 5) :=
      (rot4_pow (iB e) (y e) (hiB e) k).trans (hy e)
    have hdiff : x e ^ 4 - rot4 (iB e) (y e) k ^ 4 ≠ 0 := by
      rw [hx e, hy4, ← map_sub]; exact embG_ne_zero _ _ (sub_ne_zero.mpr hXY_ne)
    have hi_ne : iB e ≠ 0 := fun h0 => by have := hiB e; rw [h0] at this; norm_num at this
    have hsum_ne : x e + rot4 (iB e) (y e) k ≠ 0 := by
      intro h0; apply hdiff
      have : x e = -rot4 (iB e) (y e) k := eq_neg_of_add_eq_zero_left h0
      rw [this, neg_pow, show (-1 : Qbar) ^ 4 = 1 by norm_num, one_mul, sub_self]
    have hsub_ne : x e - rot4 (iB e) (y e) k ≠ 0 := by
      intro h0; apply hdiff; rw [sub_eq_zero.mp h0, sub_self]
    exact ⟨mul_ne_zero hi_ne hsum_ne, hsub_ne⟩
  let H : ℝ := log 2 / 2 + log (Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) +
    Real.sqrt (Real.sqrt (gN (b ^ 5) : ℝ))) / 6
  have hcomp := comparison_PN (ι := Bool × Fin 4) i w A B H (xTargetG a b) hi2 hw hne ?_
    (sum_xTargetG a b).fin ?_ ?_
  · rwa [(sum_xTargetG a b).eq] at hcomp
  · rintro ⟨e, k⟩ u hu
    have hy4 : rot4 (iB e) (y e) k ^ 4 = embG (iB e) (hiB e) (b ^ 5) :=
      (rot4_pow (iB e) (y e) (hiB e) k).trans (hy e)
    have hv : u ^ 3 * (x e - rot4 (iB e) (y e) k) = iB e * (x e + rot4 (iB e) (y e) k) :=
      (eq_div_iff (hne (e, k)).2).mp hu
    have hu0 : u ^ 3 ≠ 0 := hu.symm ▸ div_ne_zero (hne (e, k)).1 (hne (e, k)).2
    have hsp := x_split_gauss hw (hiB e) hXY_ne (hx e) hy4 hv hu0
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
    have hcard : (Fintype.card (Bool × Fin 4) : ℝ) = 8 := by simp
    rw [hcard]
    have hpt : ∀ q : Bool × Fin 4, termInfinity (σ (A q)) (σ (B q)) ≤ H := by
      rintro ⟨e, k⟩
      have hσi : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
      have hnx : ‖σ (x e)‖ ^ 2 = Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) := by
        have h4 : (‖σ (x e)‖ ^ 2) ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) := by
          rw [← pow_mul, show 2 * 2 = 4 by decide, ← norm_pow, ← map_pow, hx e, embG_map,
              embG_complex_norm]
        rw [← Real.sqrt_sq (sq_nonneg ‖σ (x e)‖), h4]
      have hny : ‖σ (rot4 (iB e) (y e) k)‖ ^ 2 = Real.sqrt (Real.sqrt (gN (b ^ 5) : ℝ)) := by
        have h4 : (‖σ (rot4 (iB e) (y e) k)‖ ^ 2) ^ 2 = Real.sqrt (gN (b ^ 5) : ℝ) := by
          rw [← pow_mul, show 2 * 2 = 4 by decide, ← norm_pow, ← map_pow,
              rot4_pow (iB e) (y e) (hiB e) k, hy e, embG_map, embG_complex_norm]
        rw [← Real.sqrt_sq (sq_nonneg _), h4]
      have hpos : 0 < ‖σ (x e)‖ ^ 2 + ‖σ (rot4 (iB e) (y e) k)‖ ^ 2 := by
        rw [hnx, hny]
        have hcp : (0 : ℝ) < gN (c ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
        positivity
      have hle := termInfinity_parall_i hσi (σ (x e)) (σ (rot4 (iB e) (y e) k)) hpos
      simp only [A, B, map_mul, map_add, map_sub]
      rw [hnx, hny] at hle
      exact hle
    calc ∑ q : Bool × Fin 4, termInfinity (σ (A q)) (σ (B q))
        ≤ ∑ _q : Bool × Fin 4, H := Finset.sum_le_sum fun q _ => hpt q
      _ = 8 * H := by simp [Finset.sum_const, Finset.card_univ]
  · intro p σ
    have hσw : Shape.hex.Root (σ w) := hw.map σ
    have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hσiB (e : Bool) : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
    have hcard : (Fintype.card (Bool × Fin 4) : ℝ) = 8 := by simp
    rw [hcard]
    have hsplit_pair : (∃ dT dF : Fin 4 → ℝ,
        (∀ k, LocalPN p (σ w) (σ (A (true, k))) (σ (B (true, k))) (dT k)) ∧
        (∀ k, LocalPN p (σ w) (σ (A (false, k))) (σ (B (false, k))) (dF k)) ∧
        8 * xTargetG a b p ≤ (∑ k, dT k) + (∑ k, dF k)) →
        ∃ d : Bool × Fin 4 → ℝ, (∀ q, LocalPN p (σ w) (σ (A q)) (σ (B q)) (d q)) ∧
          8 * xTargetG a b p ≤ ∑ q, d q := by
      rintro ⟨dT, dF, hT, hF, hsum⟩
      refine ⟨fun q => if q.1 then dT q.2 else dF q.2, ?_, ?_⟩
      · rintro ⟨e, k⟩; cases e <;> simp [hT, hF]
      · rw [Fintype.sum_prod_type]; simp; linarith
    apply hsplit_pair
    have hx_emb (e : Bool) : (σ (x e)) ^ 4 = embG (σ (iB e)) (hσiB e) (c ^ n) := by
      rw [← map_pow, hx e, embG_map]
    have hy_emb (e : Bool) : (σ (y e)) ^ 4 = embG (σ (iB e)) (hσiB e) (b ^ 5) := by
      rw [← map_pow, hy e, embG_map]
    have hAB_eq (e : Bool) (k : Fin 4) :
        σ (A (e, k)) = σ (iB e) * (σ (x e) + rot4 (σ (iB e)) (σ (y e)) k) ∧
        σ (B (e, k)) = σ (x e) - rot4 (σ (iB e)) (σ (y e)) k := by
      simp [A, B, rot4_map]
    rcases OrderTriple.prime_cases p.val with hp2 | hp3 | hp5
    · -- p = 2
      have hconj : ∀ e : Bool, ∃ d : Fin 4 → ℝ,
          (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
          4 * xTargetG a b p ≤ ∑ k, d k := by
        intro e
        have hcnJ : JExact ((σ (x e)) ^ 4) 0 0 := by
          rw [hx_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hc_re hc_im
        rcases two_div_a_or_b hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, ha_nd⟩
        · obtain ⟨hbre, hbim⟩ := b5_even_im_of_a_even ha2 hc_re hc_im heqn
          have hb5J : JExact ((σ (y e)) ^ 4) 0 0 := by
            rw [hy_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hbre hbim
          have hdiffJ : JExact ((σ (x e)) ^ 4 - (σ (y e)) ^ 4)
              ((3 * (gN a).factorization 2 : ℕ) / 2 : ℝ)
              ((3 * (gN a).factorization 2 : ℕ) / 2 -
                (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ 5 = a ^ 3 by linear_combination -heqn]
            exact embG_two_pow_jet hp2 (hσiB e) a ha0 (by decide) ha2
          have hk_pos : 1 ≤ (gN a).factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
          have horb := localPN_X_two_a hp2 hσw (hσiB e) hk_pos hcnJ hb5J hdiffJ
          have hvx : VExact p.val (σ (x e)) 0 := by simpa using hcnJ.val.of_pow (by decide)
          obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
          refine ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, ?_⟩
          have hfac_a3 : (gN (a ^ 3)).factorization 2 = 3 * (gN a).factorization 2 := by
            rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          have hb_even : Even ((gN b).factorization 2) := by
            rw [Nat.factorization_eq_zero_of_not_dvd hb_nd]; exact ⟨0, rfl⟩
          have hdef_eq : xTwoDef a b = if Even ((gN a).factorization 2) then 57 / 100 else 57 / 88 := by
            unfold xTwoDef; simp [hb_even]
          have hxT : xTargetG a b p = rA * (3 * (gN a).factorization 2 : ℕ) -
              (if Even ((gN a).factorization 2) then 57 / 100 else 57 / 88) := by
            unfold xTargetG; simp only [hp2, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide, sub_zero, hdef_eq, hfac_a3]
          rw [hxT]; exact hsum
        · have hb5J : JExact ((σ (y e)) ^ 4) ((5 * (gN b).factorization 2 : ℕ) / 2 : ℝ)
              ((5 * (gN b).factorization 2 : ℕ) / 2 -
                (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
            rw [hy_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by decide) hb2
          have hk_pos : 1 ≤ (gN b).factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
          have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k)))
              (-(if Even ((gN b).factorization 2) then 19 / 55 else 57 / 88)) := by
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            exact localPN_X_two_b hp2 hσw (hσiB e) hk_pos hcnJ (hyk.symm ▸ hb5J)
          refine ⟨fun _ => -(if Even ((gN b).factorization 2) then 19 / 55 else 57 / 88), hloc, ?_⟩
          have hfac_a3 : (gN (a ^ 3)).factorization 2 = 0 := by
            rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.factorization_eq_zero_of_not_dvd ha_nd, mul_zero]
          have ha_even : Even ((gN a).factorization 2) := by
            rw [Nat.factorization_eq_zero_of_not_dvd ha_nd]; exact ⟨0, rfl⟩
          have hdef_eq : xTwoDef a b = if Even ((gN b).factorization 2) then 57 / 100 else 57 / 88 := by
            unfold xTwoDef; simp [ha_even]
          have hxT : xTargetG a b p = -(if Even ((gN b).factorization 2) then 57 / 100 else 57 / 88) := by
            unfold xTargetG
            simp only [hp2, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide, hdef_eq, hfac_a3, Nat.cast_zero, mul_zero, zero_sub, sub_zero]
          rw [hxT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; split_ifs <;> norm_num
      obtain ⟨dT, hT, hsT⟩ := hconj true
      obtain ⟨dF, hF, hsF⟩ := hconj false
      exact ⟨dT, dF, hT, hF, by linarith⟩
    · -- p = 3
      have hconj : ∀ e : Bool, ∃ d : Fin 4 → ℝ,
          (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
          4 * xTargetG a b p ≤ ∑ k, d k := by
        intro e
        obtain ⟨ka, hka_eq, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := 5) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hcnJ
        rw [← hy_emb e] at hb5J
        have hfac_a3 : (gN (a ^ 3)).factorization 3 = 6 * ka := by
          rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]; omega
        have hxT : xTargetG a b p = rA * (6 * ka : ℕ) - 19 / 110 := by
          unfold xTargetG; simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hfac_a3]; ring
        by_cases hka0 : ka = 0
        · rw [hka0] at hxT
          have hval_diff : VExact p.val ((σ (x e)) ^ 4 - (σ (y e)) ^ 4) 0 := by
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ 5 = a ^ 3 by linear_combination -heqn]
            simpa [hka0] using ha3J.val
          have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (-19 / 110) := by
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            by_cases hkb0 : kb = 0
            · by_cases hkc0 : kc = 0
              · have h := localPN_X_unit (by omega) hσw (hσiB e)
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                  (by rw [hyk]; exact hval_diff)
                simpa [hp3] using h
              · have h := localPN_X_off_odd_swap (by omega) hσw (hσiB e) (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                simpa [hp3] using h
            · have hkc0 : kc = 0 := by
                by_contra hne
                exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
                  ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
              have h := localPN_X_off_odd (by omega) hσw (hσiB e) (m := 5 * kb) (by omega)
                (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
              simpa [hp3] using h
          refine ⟨fun _ => -19 / 110, hloc, ?_⟩
          rw [hxT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
        · have hka1 : 1 ≤ ka := by omega
          have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hab hkaJ.val hkbJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kb by omega)⟩
          have hkc0 : kc = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hac hkaJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hx0 : JExact ((σ (x e)) ^ 4) 0 0 := by simpa [hkc0] using hcnJ
          have hvx : VExact p.val (σ (x e)) 0 := by simpa using hx0.val.of_pow (by decide)
          have hr4 : JExact ((σ (y e) / σ (x e)) ^ 4 - 1) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
            rw [div_pow, show (σ (y e)) ^ 4 / (σ (x e)) ^ 4 - 1 =
                -(((σ (x e)) ^ 4 - (σ (y e)) ^ 4) / (σ (x e)) ^ 4) by
              field_simp [hvx.ne]; ring]
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ 5 = a ^ 3 by linear_combination -heqn,
                ← hx_emb e]
            simp only [hka0, ↓reduceIte] at ha3J
            simpa only [sub_zero] using (ha3J.div_loss (hx0.mono (by norm_num))).neg
          have horb := orbitPN_on_odd (by omega) hσw (hσiB e) hka1 hr4
          simp only [hp3, ↓reduceIte] at horb
          obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
          refine ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, ?_⟩
          rw [hxT]
          have h6k : ((6 * ka : ℕ) : ℝ) = 6 * ka := by push_cast; ring
          rw [h6k]; unfold rA at *; linarith
      obtain ⟨dT, hT, hsT⟩ := hconj true
      obtain ⟨dF, hF, hsF⟩ := hconj false
      exact ⟨dT, dF, hT, hF, by linarith⟩
    · -- p >= 5
      have hp2 : p.val ≠ 2 := by omega
      have hp3 : p.val ≠ 3 := by omega
      obtain ⟨ka1, ka2, hka_sum, hka1, hka2⟩ := odd_p_embG_jets hp2 hσi a ha0
      obtain ⟨kb1, kb2, _, hkb1, hkb2⟩ := odd_p_embG_jets hp2 hσi b hb0
      obtain ⟨kc1, kc2, _, hkc1, hkc2⟩ := odd_p_embG_jets hp2 hσi c hc0
      have hconj : ∀ (e : Bool) (ka kb kc : ℕ),
          JExact (embG (σ (iB e)) (hσiB e) a) ka (if ka = 0 then 0 else (ka : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) b) kb (if kb = 0 then 0 else (kb : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) c) kc (if kc = 0 then 0 else (kc : ℝ) - 1) →
          ∃ d : Fin 4 → ℝ, (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
            1.16925 * ka ≤ ∑ k, d k := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := 5) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hcnJ
        rw [← hy_emb e] at hb5J
        by_cases hka0 : ka = 0
        · subst hka0
          have hval_diff : VExact p.val ((σ (x e)) ^ 4 - (σ (y e)) ^ 4) 0 := by
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ 5 = a ^ 3 by linear_combination -heqn]
            simpa using ha3J.val
          have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) 0 := by
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            by_cases hkb0 : kb = 0
            · by_cases hkc0 : kc = 0
              · have h := localPN_X_unit hp2 hσw (hσiB e)
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                  (by rw [hyk]; exact hval_diff)
                simpa [hp3] using h
              · have h := localPN_X_off_odd_swap hp2 hσw (hσiB e) (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                simpa [hp3] using h
            · have hkc0 : kc = 0 := by
                by_contra hne
                exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
                  ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
              have h := localPN_X_off_odd hp2 hσw (hσiB e) (m := 5 * kb) (by omega)
                (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
              simpa [hp3] using h
          refine ⟨fun _ => 0, hloc, by simp⟩
        · have hka1 : 1 ≤ ka := by omega
          have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hab hkaJ.val hkbJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kb by omega)⟩
          have hkc0 : kc = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hac hkaJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hx0 : JExact ((σ (x e)) ^ 4) 0 0 := by simpa [hkc0] using hcnJ
          have hvx : VExact p.val (σ (x e)) 0 := by simpa using hx0.val.of_pow (by decide)
          have hr4 : JExact ((σ (y e) / σ (x e)) ^ 4 - 1) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
            rw [div_pow, show (σ (y e)) ^ 4 / (σ (x e)) ^ 4 - 1 =
                -(((σ (x e)) ^ 4 - (σ (y e)) ^ 4) / (σ (x e)) ^ 4) by
              field_simp [hvx.ne]; ring]
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ 5 = a ^ 3 by linear_combination -heqn,
                ← hx_emb e]
            simp only [hka0, ↓reduceIte] at ha3J
            simpa only [sub_zero] using (ha3J.div_loss (hx0.mono (by norm_num))).neg
          have horb := orbitPN_on_odd hp2 hσw (hσiB e) hka1 hr4
          simp only [hp3, ↓reduceIte, sub_zero] at horb
          obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
          exact ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, hsum⟩
      obtain ⟨dT, hT, hsT⟩ := hconj true ka1 kb1 kc1 (by simpa [iB] using hka1)
        (by simpa [iB] using hkb1) (by simpa [iB] using hkc1)
      obtain ⟨dF, hF, hsF⟩ := hconj false ka2 kb2 kc2 (by simpa [iB] using hka2)
        (by simpa [iB] using hkb2) (by simpa [iB] using hkc2)
      refine ⟨dT, dF, hT, hF, ?_⟩
      have hxT : xTargetG a b p = rA * (3 * (ka1 + ka2) : ℕ) := by
        unfold xTargetG
        simp only [hp2, hp3, ↓reduceIte, sub_zero, gN_pow, Nat.factorization_pow,
            Finsupp.smul_apply, smul_eq_mul, ← hka_sum]
      rw [hxT]
      have hcast : ((3 * (ka1 + ka2) : ℕ) : ℝ) = 3 * ((ka1 : ℝ) + (ka2 : ℝ)) := by push_cast; ring
      rw [hcast]; unfold rA; linarith


end SeventeenCoprimeMiddleMaster
end
