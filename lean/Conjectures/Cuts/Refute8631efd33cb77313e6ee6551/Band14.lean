import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band14A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section BoxTensor. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.BoxWeight FiveCycle.SievePrimitive FiveCycle.SieveBands

namespace FiveCycle.BoxTensor

set_option maxHeartbeats 650000 in
private noncomputable def exactWeight (A : Finset ℕ) (k m : ℕ) : ℝ :=
  ∑ t : Slots A k, if base t = m then 1 else 0

set_option maxHeartbeats 650000 in
private theorem exact_nonneg (A : Finset ℕ) (k m : ℕ) : 0 ≤ exactWeight A k m := by
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

set_option maxHeartbeats 650000 in
private theorem exact_le (A : Finset ℕ) (k m : ℕ) : exactWeight A k m ≤ weight A k m := by
  rw [exactWeight, formula]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : base t = m
  · simp [h]
  · rw [if_neg h]
    split <;> norm_num

set_option maxHeartbeats 650000 in
private theorem base_lower {A : Finset ℕ} {k L : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (t : Slots A k) : L^k ≤ base t := by
  simpa [base] using (Finset.prod_le_prod' (s := Finset.univ) (f := fun _ : Fin k => L)
    (g := fun i => (t i).val) fun i _ => hL _ (t i).property)

set_option maxHeartbeats 650000 in
private theorem paired {A : Finset ℕ} (k j u : ℕ) :
    weight A (k+j) u = ∑ t : Slots A k, ∑ s : Slots A j,
      if base t * base s ∣ u then (1 : ℝ) else 0 := by
  let f (z : Slots A k × Slots A j) : ℝ := if base z.1 * base z.2 ∣ u then 1 else 0
  rw [formula, ← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv (Fin.appendEquiv k j).symm
  intro z
  have he : base z = base (fun i : Fin k => z (Fin.castAdd j i)) *
      base (fun i : Fin j => z (Fin.natAdd k i)) := Fin.prod_univ_add _
  change (if base z ∣ u then (1 : ℝ) else 0) = f ((Fin.appendEquiv k j).symm z)
  rw [he]
  rfl

set_option maxHeartbeats 650000 in
private theorem pair_count {A : Finset ℕ} {Q x L k j u : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hu : 0 < u) (hux : u ≤ x)
    (t : Slots A k) (s : Slots A j) :
    (∑ m ∈ Finset.Ioc (Q^4) x, ∑ n ∈ Finset.Ioc (Q^4) x,
      if base t = m ∧ base s ∣ n ∧ m*n = u then (1 : ℝ) else 0) =
      if base t * base s ∣ u then 1 else 0 := by
  let I := Finset.Ioc (Q^4) x
  by_cases hd : base t * base s ∣ u
  · let n₀ := u / base t
    have ht := hQk.trans_le (base_lower hL t)
    have hs := hQj.trans_le (base_lower hL s)
    have hm : base t ∣ u := (dvd_mul_right _ _).trans hd
    have he : base t * n₀ = u := Nat.mul_div_cancel' hm
    have hd' : base s ∣ n₀ := (Nat.dvd_div_iff_mul_dvd hm).mpr
      (by simpa only [mul_comm (base s) (base t)] using hd)
    have hn0 : 0 < n₀ := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
      omega
    have htm : base t ∈ I := Finset.mem_Ioc.mpr ⟨ht, (Nat.le_of_dvd hu hm).trans hux⟩
    have htn : n₀ ∈ I := Finset.mem_Ioc.mpr
      ⟨hs.trans_le (Nat.le_of_dvd hn0 hd'), (Nat.div_le_self _ _).trans hux⟩
    rw [if_pos hd, Finset.sum_eq_single (base t)]
    · rw [Finset.sum_eq_single n₀]
      · simp [hd', he]
      · intro n _ hn
        have hn' : base t*n ≠ u := fun h =>
          hn (Nat.eq_of_mul_eq_mul_left (by omega) (h.trans he.symm))
        simp [hn']
      · exact fun h => (h htn).elim
    · intro m _ hm'
      simp [Ne.symm hm']
    · exact fun h => (h htm).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro n _
    apply if_neg
    rintro ⟨rfl, hs, rfl⟩
    exact hd (Nat.mul_dvd_mul_left _ hs)

set_option maxHeartbeats 650000 in
private theorem convolution {A : Finset ℕ} {Q x L k j u : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hu : 0 < u) (hux : u ≤ x) :
    (∑ m ∈ Finset.Ioc (Q^4) x, ∑ n ∈ Finset.Ioc (Q^4) x,
      if m*n = u then exactWeight A k m * weight A j n else 0) = weight A (k+j) u := by
  let I := Finset.Ioc (Q^4) x
  let f (m n : ℕ) (t : Slots A k) (s : Slots A j) : ℝ :=
    if base t = m ∧ base s ∣ n ∧ m*n = u then 1 else 0
  have hexpand (m n : ℕ) :
      (if m*n = u then exactWeight A k m * weight A j n else 0) =
        ∑ t : Slots A k, ∑ s : Slots A j, f m n t s := by
    by_cases hmn : m*n = u
    · rw [if_pos hmn, exactWeight, formula, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ht : base t = m <;> by_cases hs : base s ∣ n <;> simp [f, hmn, ht, hs]
    · simp [f, hmn]
  change (∑ m ∈ I, ∑ n ∈ I, _) = _
  simp_rw [hexpand]
  calc
    _ = ∑ m ∈ I, ∑ t : Slots A k, ∑ s : Slots A j, ∑ n ∈ I, f m n t s := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
    _ = ∑ t : Slots A k, ∑ s : Slots A j, ∑ m ∈ I, ∑ n ∈ I, f m n t s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [paired]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      exact pair_count hL hQk hQj hu hux t s

set_option maxHeartbeats 650000 in
theorem bound {A : Finset ℕ} (ha : Primes A) {k j x L C Q l : ℕ}
    (hL : ∀ q ∈ A, L ≤ q) (hL' : 1 < L) (hxC : x < L^(C+1)) (hC : 0 < C)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hx : 0 < x) (hQ : 0 < Q) (hl : x ≤ 2^l)
    (e : ℕ) :
    (∑ i ∈ packets Q Q (fun _ => False),
      ‖SievePrimitive.sum ((Finset.Icc 1 x).filter fun u => u.Coprime e)
        (weight A (k+j)) i‖) ≤ 6 * ((C : ℝ)^(k+j))^2 * (x : ℝ) * ((l : ℝ)+1)^3 := by
  let mask (f : ℕ → ℝ) (u : ℕ) := if u.Coprime e then f u else 0
  let a := mask (exactWeight A k)
  let b := mask (weight A j)
  let w := mask (weight A (k+j))
  let I := Finset.Ioc (Q^4) x
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hab (n : ℕ) (hn : n ∈ I) : |a n| ≤ (C : ℝ)^(k+j) ∧ |b n| ≤ (C : ℝ)^(k+j) := by
    obtain ⟨hn0, hnx⟩ := Finset.mem_Ioc.mp hn
    by_cases he : n.Coprime e
    · have hb₀ : 0 ≤ weight A j n := by unfold weight; positivity
      simp only [a, b, mask, if_pos he, abs_of_nonneg (exact_nonneg A k n), abs_of_nonneg hb₀]
      exact ⟨(exact_le A k n).trans ((cap ha hL hL' hxC (by omega) hnx k).trans
          (pow_le_pow_right₀ hC1 (show k ≤ k+j by omega))),
        (cap ha hL hL' hxC (by omega) hnx j).trans
          (pow_le_pow_right₀ hC1 (show j ≤ k+j by omega))⟩
    · simp only [a, b, mask, if_neg he, abs_zero]
      exact ⟨by positivity, by positivity⟩
  have hw (u : ℕ) (hu : u ∈ Finset.Icc 1 x) : w u =
      ∑ m ∈ I, ∑ n ∈ I, if m*n = u then a m*b n else 0 := by
    have hpoint (m n : ℕ) :
        (if m*n = u then a m*b n else 0) =
          if u.Coprime e then (if m*n = u then exactWeight A k m * weight A j n else 0) else 0 := by
      by_cases hmn : m*n = u
      · rw [if_pos hmn, if_pos hmn, ← hmn]
        have he : (m*n).Coprime e ↔ m.Coprime e ∧ n.Coprime e := Nat.coprime_mul_iff_left
        by_cases hm : m.Coprime e
        · by_cases hn : n.Coprime e
          · simp only [a, b, mask, if_pos hm, if_pos hn, if_pos (he.mpr ⟨hm, hn⟩)]
          · simp only [a, b, mask, if_pos hm, if_neg hn, if_neg (fun h => hn (he.mp h).2), mul_zero]
        · simp only [a, mask, if_neg hm, if_neg (fun h => hm (he.mp h).1), zero_mul]
      · simp [hmn]
    simp_rw [hpoint]
    by_cases he : u.Coprime e
    · simp only [w, mask, if_pos he]
      exact (convolution hL hQk hQj (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2).symm
    · simp only [w, mask, if_neg he, Finset.sum_const_zero]
  have hsum (i : Packet) :
      SievePrimitive.sum ((Finset.Icc 1 x).filter fun u => u.Coprime e) (weight A (k+j)) i =
        SievePrimitive.sum (Finset.Icc 1 x) w i := by
    simp only [SievePrimitive.sum, Finset.sum_filter, w, mask]
    apply Finset.sum_congr rfl
    intro u _
    by_cases he : u.Coprime e
    · rw [if_pos he, if_pos he]
    · rw [if_neg he, if_neg he, Complex.ofReal_zero, zero_mul]
  simp_rw [hsum]
  exact BoxGram.bound hx hQ hl (by positivity) w a b hab hw

end FiveCycle.BoxTensor
end

/- Upstream section BoxEstimate. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreError FiveCycle.BoxPrice FiveCycle.SievePrimitive FiveCycle.SieveBands
open FiveCycle.BoxSplit FiveCycle.BoxRange FiveCycle.PrimeInput

namespace FiveCycle.BoxEstimate

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)

set_option maxHeartbeats 650000 in
noncomputable def low (D : ℕ) := 2 * (D * BoxWeight.mass b.A b.k)
set_option maxHeartbeats 650000 in
noncomputable def high (l : ℕ) := 6 * ((b.C:ℝ)^b.k)^2 * (x:ℝ) * ((l:ℝ)+1)^3
set_option maxHeartbeats 650000 in
noncomputable def loss (D R l : ℕ) :=
  C*R^5*low b D*(top z)^8 + C/R*high b l*(top z)^4

set_option maxHeartbeats 650000 in
structure Scale (D R l Q : ℕ) : Prop where
  room : 6*b.k ≤ b.L
  small : ∀ a : BoxWeight.Slots b.A b.k, BoxWeight.base a ≤ D
  cut : ∃ k j : ℕ, b.k = k+j ∧ Q^4 < b.L^k ∧ Q^4 < b.L^j
  pos : 0 < R
  power : x ≤ 2^l
  level : Z*z^440 ≤ Q

variable {D R l Q : ℕ}

set_option maxHeartbeats 650000 in
theorem level_pos (h : Scale b D R l Q) : 0 < Q := by
  have ht := b.ht
  have hy := b.hy
  have hz := b.hz
  have hs := b.hs
  exact lt_of_lt_of_le (Nat.mul_pos (by omega) (pow_pos (by omega) _)) h.level

set_option maxHeartbeats 650000 in
theorem distribution (h : Scale b D R l Q) :
    budget (mid 3 z) Q (error (Finset.Icc 1 x) (BoxWeight.weight b.A b.k) Q) ≤ loss b D R l := by
  have hx : 0 < x := by have := b.room; omega
  have hz : 1 < z := by have := b.ht; have := b.hy; have := b.hz; have := b.hs; omega
  have ha : 0 ≤ low b D := by
    unfold low BoxWeight.mass
    positivity
  have hb : 0 ≤ high b l := by unfold high; positivity
  refine BoxCharge.budget_bound (ScoreBand.start z).1 hz
    (fun q hq => ((ScoreBand.band le_rfl).mp hq).2.2) h.pos ha hb ?_ ?_
  · intro V hv i hi
    refine (BoxSmall.bound hi hv b.hp h.small x).trans_eq ?_
    unfold low
    ring
  intro V _
  obtain ⟨k,j,hk,hk',hj⟩ := h.cut
  have hu := BoxTensor.bound b.hp b.lo b.hl b.cap b.hc hk' hj hx (level_pos b h) h.power (modulus V)
  unfold high
  rw [hk]
  exact hu

set_option maxHeartbeats 650000 in
theorem supply (h : Scale b D R l Q) {j : ℕ} (hj : Z ≤ 2^j)
    {N : ℝ} (hc :
      (2^K + Real.log Q / Real.log B) * loss b D R l +
      2 * BoxCount.bulk b * ScoreBand.fee T Y z B K j + N*(b.C:ℝ)^b.k ≤ BoxCount.lower b) :
    ∃ c : CleanSupply.Raw (x+1) T Z B H, N ≤ (c.I.card:ℝ) := by
  obtain ⟨hp,hs⟩ := ScoreBand.start z
  have hq := Real.log_nonneg (by exact_mod_cast level_pos b h : 1 ≤ (Q:ℝ))
  have hb := Real.log_nonneg (by exact_mod_cast b.hb.le : 1 ≤ (B:ℝ))
  exact BoxCount.supply b h.room hj (control _ _ hp hs Q) h.level
    (le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (distribution b h)
      (by positivity)) le_rfl) le_rfl) hc)

end FiveCycle.BoxEstimate
end

/- Upstream section BoxDyadic. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.BoxRange FiveCycle.BoxEstimate

namespace FiveCycle.BoxDyadic

set_option maxHeartbeats 850000 in
def bits (s m : ℕ) := 24*s*s*m
set_option maxHeartbeats 850000 in
def smooth (s m : ℕ) := 24*s*m
set_option maxHeartbeats 850000 in
def left (s m : ℕ) := (12*s-9)*m
set_option maxHeartbeats 850000 in
def right (s m : ℕ) := m*(12*s-3)
set_option maxHeartbeats 850000 in
def choices (s m : ℕ) := BoxMass.band (2^left s m) (2^right s m)
set_option maxHeartbeats 850000 in
def X (s m : ℕ) := 2^bits s m
set_option maxHeartbeats 850000 in
def T (s m : ℕ) := 2^smooth s m
set_option maxHeartbeats 850000 in
def Y (s d m : ℕ) := 2^(bits s m/(2*d))
set_option maxHeartbeats 850000 in
def Z (s d m : ℕ) := 2^(bits s m/d)
set_option maxHeartbeats 850000 in
def z (s m : ℕ) := 2^(bits s m/40000)
set_option maxHeartbeats 850000 in
def B (s m : ℕ) := 2^(bits s m/20)
set_option maxHeartbeats 850000 in
def Q (s m : ℕ) := 2^(bits s m/50)
set_option maxHeartbeats 850000 in
def D (s m : ℕ) := 2^(right s m * (2*s))

set_option maxHeartbeats 850000 in
structure Parameters (s d : ℕ) : Prop where
  big : 100000 ≤ d
  wide : 2*d ≤ s
  grid : 40000 ∣ s
  exactD : d ∣ s

variable {s d m : ℕ} (p : Parameters s d)

include p

set_option maxHeartbeats 850000 in
theorem lengths (m : ℕ) :
    smooth s m * s = bits s m ∧ bits s m/(2*d)*(2*d) = bits s m ∧
    bits s m/d*d = bits s m ∧ bits s m/40000*40000 = bits s m ∧
    bits s m/20*20 = bits s m ∧ bits s m/50*50 = bits s m := by
  have hh : 40000 ∣ bits s m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right p.grid _) _
  have hd : 2*d ∣ bits s m := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (mul_dvd_mul (by decide : 2 ∣ 24) p.exactD) _) _
  exact ⟨by unfold smooth bits; ring,Nat.div_mul_cancel hd,
    Nat.div_mul_cancel ((dvd_mul_left _ _).trans hd),Nat.div_mul_cancel hh,
    Nat.div_mul_cancel (dvd_trans (by decide : 20 ∣ 40000) hh),
    Nat.div_mul_cancel (dvd_trans (by decide : 50 ∣ 40000) hh)⟩

set_option maxHeartbeats 850000 in
theorem widths (hm : 0 < m) :
    100 ≤ s ∧ 24 ≤ smooth s m ∧ s ≤ bits s m ∧
    left s m * (2*s) + smooth s m ≥ bits s m ∧
    bits s m < left s m * (4*s+1) ∧ bits s m/50 * 4 < left s m*s ∧
    right s m * (2*s)+m ≤ bits s m ∧ 3*m + left s m ≤ right s m ∧
    right s m ≤ smooth s m ∧ m ≤ left s m := by
  have hs : 100 ≤ s := by have := p.big; have := p.wide; omega
  have hh : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have he : left s m + 9*m = 12*s*m := by
    unfold left; rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have hu : right s m + 3*m = 12*s*m := by
    unfold right; rw [mul_comm m,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have ha := congrArg (fun t => t*s) he
  have hb := congrArg (fun t => t*s) hu
  have hl : 100 * (s*m) ≤ s*s*m := by
    rw [mul_assoc s]; exact Nat.mul_le_mul_right _ hs
  have hk : s ≤ s*m := Nat.le_mul_of_pos_right _ hm
  have hf : bits s m / 50 * 50 ≤ bits s m := Nat.div_mul_le_self _ _
  unfold bits at hf
  unfold bits smooth
  refine ⟨hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 850000 in
theorem scale (hm : 0 < m) :
    smooth s m ≤ bits s m/(2*d) ∧ bits s m/(2*d) ≤ bits s m/d ∧
    bits s m/d ≤ bits s m/40000 ∧ bits s m/40000 < bits s m ∧
    bits s m/d + bits s m/40000 * 440 ≤ bits s m / 50 ∧
    bits s m/50 ≤ bits s m/20 := by
  obtain ⟨hl,_,_,_,_,_⟩ := lengths p m
  have hd := p.big
  have hs := p.wide
  have hb := (widths p hm).2.2.1
  have he : bits s m/d ≤ bits s m/100000 :=
    Nat.div_le_div_left hd (by omega)
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).mpr
    ((Nat.mul_le_mul_left _ hs).trans hl.le),
    Nat.div_le_div_left (by omega) (by omega),?_,?_,?_,?_⟩ <;> omega

end FiveCycle.BoxDyadic
end

/- Upstream section BoxPlace. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.BoxRange FiveCycle.BoxEstimate FiveCycle.BoxDyadic

namespace FiveCycle.BoxPlace

variable {s d m K H : ℕ}

set_option maxHeartbeats 850000 in
def data (p : Parameters s d) (hm : 0 < m) (hk : X s m+1 ≤ H * T s m^K) :
    Data (X s m) (T s m) (Y s d m) (Z s d m) (z s m) (B s m) H K := by
  have hs := (widths p hm).1
  have ht := (widths p hm).2.1
  have hb := (widths p hm).2.2.1
  have hx := (widths p hm).2.2.2.1
  have hc := (widths p hm).2.2.2.2.1
  have hr := (widths p hm).2.2.2.2.2.2.2.2.1
  have hl := (widths p hm).2.2.2.2.2.2.2.2.2
  have hy := (scale p hm).1
  have hz := (scale p hm).2.1
  have hz' := (scale p hm).2.2.1
  have hsmall := (scale p hm).2.2.2.1
  have hroom : 2^5 ≤ X s m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  refine {
    A := choices s m
    k := 2*s
    C := 4*s
    L := 2^left s m
    hp := fun _ h => (Finset.mem_filter.mp h).2
    lo := fun _ h => (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1.le
    hi := fun _ h => (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2.trans
      (Nat.pow_le_pow_right (by decide) hr)
    hl := one_lt_pow₀ (by decide) (by omega)
    cap := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) hc
    hc := by omega
    hx := by rw [T,← pow_mul,← pow_add]; exact Nat.pow_le_pow_right (by decide) hx
    ht := le_trans (by decide : 3 ≤ 2^24) (Nat.pow_le_pow_right (by decide) ht)
    hy := Nat.pow_le_pow_right (by decide) hy
    hz := Nat.pow_le_pow_right (by decide) hz
    hs := Nat.pow_le_pow_right (by decide) hz'
    hb := one_lt_pow₀ (by decide) (by omega)
    hk := hk
    room := by omega
    small := ?_ }
  rw [Nat.le_div_iff_mul_le (by decide),z,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hsmall

set_option maxHeartbeats 850000 in
theorem ready (p : Parameters s d) (hm : 0 < m) (hk : X s m+1 ≤ H * T s m^K)
    (hu : 6*(2*s) ≤ 2^m) :
    Scale (data p hm hk) (D s m) ((bits s m+1)^9) (bits s m) (Q s m) := by
  obtain ⟨_,_,_,_,_,hc,_,_,_,hl⟩ := widths p hm
  obtain ⟨_,_,_,_,he,_⟩ := scale p hm
  have hc' : Q s m ^ 4 < (2^left s m)^s := by
    rw [Q,← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) hc
  refine ⟨hu.trans (Nat.pow_le_pow_right (by decide) hl),?_,⟨s,s,by change 2*s = _; ring,
    hc',hc'⟩,by positivity,le_rfl,?_⟩
  · intro a
    change (∏ i : Fin (2*s), (a i).val) ≤ 2^(right s m * (2*s))
    rw [pow_mul]
    have hi (i : Fin (2*s)) : (a i).val ≤ 2^right s m :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (a i).property).1).2
    simpa using! (Finset.prod_le_prod' (s := Finset.univ) (f := fun i => (a i).val)
      (g := fun _ => 2^right s m) (fun i _ => hi i))
  rw [Z,z,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

end FiveCycle.BoxPlace
end

/- Upstream section SievePeak. -/
section
namespace FiveCycle.SievePeak

set_option maxHeartbeats 600000 in
noncomputable def kernel (b : ℝ) (j n : ℕ) :=
  (Real.log n)^j / Real.exp (b * Real.log n)

set_option maxHeartbeats 600000 in
private noncomputable def profile (b : ℝ) (j : ℕ) (x : ℝ) :=
  x^j * Real.exp (-(b*x))

set_option maxHeartbeats 600000 in
private theorem kernel_eq_profile (b : ℝ) (j n : ℕ) :
    kernel b j n = profile b j (Real.log n) := by
  rw [kernel, profile, Real.exp_neg, div_eq_mul_inv]

set_option maxHeartbeats 600000 in
private theorem derivative (b x : ℝ) (j : ℕ) :
    HasDerivAt (profile b (j+1))
      (x^j * Real.exp (-(b*x)) * ((j:ℝ)+1-b*x)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(b*y))) (Real.exp (-(b*x)) * (-b)) x :=
    (hasDerivAt_const_mul (x := x) b).neg.exp
  have h := (hasDerivAt_pow (j+1) x).mul he
  change HasDerivAt (profile b (j+1)) _ x at h
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

set_option maxHeartbeats 600000 in
theorem peak {b : ℝ} (hb : 0 < b) (j U Y : ℕ) :
    FiveCycle.SieveInterval.Peak U Y (kernel b j) := by
  intro a n c ha han hnc _
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hAn := (Real.log_le_log_iff ha0 hn0).mpr (Nat.cast_le.mpr han)
  have hNc := (Real.log_le_log_iff hn0 hc0).mpr (Nat.cast_le.mpr hnc)
  rw [kernel_eq_profile, kernel_eq_profile, kernel_eq_profile]
  cases j with
  | zero =>
    apply (min_le_right _ _).trans
    simp only [profile, pow_zero, one_mul, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hNc hb.le
  | succ j =>
    let m := ((j : ℝ) + 1) / b
    have hm : 0 ≤ m := div_nonneg (by positivity) hb.le
    have haLog : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
    have hd : Differentiable ℝ (profile b (j+1)) := fun x =>
      (derivative b x j).differentiableAt
    have hInc : MonotoneOn (profile b (j+1)) (Set.Icc 0 m) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 m) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      obtain ⟨hx0, hxm⟩ := Set.mem_Icc.mp (interior_subset hx)
      have hxb := (le_div_iff₀ hb).mp hxm
      rw [(derivative b x j).deriv]
      exact mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_pos _).le)
        (sub_nonneg.mpr (by simpa only [mul_comm b x] using hxb))
    have hDec : AntitoneOn (profile b (j+1)) (Set.Ici m) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici m) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      have hmx : m ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have hbx := (div_le_iff₀ hb).mp hmx
      rw [(derivative b x j).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg (hm.trans hmx) _) (Real.exp_pos _).le)
        (sub_nonpos.mpr (by simpa only [mul_comm b x] using hbx))
    by_cases hnm : Real.log n ≤ m
    · exact (min_le_left _ _).trans (hInc ⟨haLog,hAn.trans hnm⟩ ⟨haLog.trans hAn,hnm⟩ hAn)
    · have hmn := le_of_lt (lt_of_not_ge hnm)
      exact (min_le_right _ _).trans (hDec hmn (hmn.trans hNc) hNc)

set_option maxHeartbeats 600000 in
theorem bound {b : ℝ} (hb : 0 < b) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ kernel b j n ∧ kernel b j n ≤ (j.factorial : ℝ) / b^j := by
  have hLog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hFactorial : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  unfold kernel
  refine ⟨div_nonneg (pow_nonneg hLog _) (Real.exp_pos _).le, ?_⟩
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hb _)).2
  have hs := Real.pow_div_factorial_le_exp (b * Real.log n) (mul_nonneg hb.le hLog) j
  rw [mul_pow, div_le_iff₀ hFactorial] at hs
  simpa only [mul_comm] using hs

end FiveCycle.SievePeak
end

/- Upstream section SieveTaylor. -/
section
open scoped BigOperators Classical
open LSeries DirichletCharacter FiveCycle.SievePeak Filter

namespace FiveCycle.SieveTaylor

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

set_option maxHeartbeats 600000 in
theorem log_term (f : ℕ → ℂ) (b : ℝ) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    term (logMul^[j] f) (b : ℂ) n = (kernel b j n : ℂ) * f n := by
  have he : logMul^[j] f n = (Complex.log n)^j * f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', logMul, ih, pow_succ']
      ring
  rw [term_of_ne_zero hn.ne',he,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    ← Complex.natCast_log]
  unfold kernel
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_exp,Complex.ofReal_mul,mul_comm (b:ℂ)]
  ring

set_option maxHeartbeats 600000 in
theorem derivative (hχ : ∀ a b : ℕ, a < b →
    ‖∑ n ∈ Finset.Ioc a b, χ (n : ZMod q)‖ ≤ 2*q) (j : ℕ) :
    ‖iteratedDeriv j (LFunction χ) 2‖ ≤ ((j.factorial:ℝ) / 2^j) * (2*q) := by
  have he : LFunction χ =ᶠ[nhds (2:ℂ)] LSeries (fun n : ℕ => (χ n : ℂ)) := by
    have h : {z : ℂ | 1 < z.re} ∈ nhds (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h] with z hz
    exact LFunction_eq_LSeries χ hz
  have hab : abscissaOfAbsConv (fun n : ℕ => (χ n : ℂ)) < (2:ℂ).re := by
    rw [absicssaOfAbsConv_eq_one (NeZero.ne q),← EReal.coe_one,EReal.coe_lt_coe_iff]
    norm_num
  rw [he.iteratedDeriv_eq j,LSeries_iteratedDeriv j hab,norm_mul,norm_pow,norm_neg,
    norm_one,one_pow,one_mul]
  let f := term (logMul^[j] (fun n : ℕ => (χ n : ℂ))) 2
  have hs : Summable f := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (by rw [absicssaOfAbsConv_logPowMul]; exact hab)
  have ht := hs.hasSum.tendsto_sum_nat.norm
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hi : Finset.Ioc 0 (N-1) = Finset.Ico 1 N := by
    ext i
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  have hw : (∑ n ∈ Finset.range N, f n) =
      ∑ n ∈ Finset.Ioc 0 (N-1), (kernel 2 j n : ℂ) * χ (n : ZMod q) := by
    have hh : (∑ n ∈ Finset.Ioc 0 (N-1), f n) = ∑ n ∈ Finset.range N, f n := by
      rw [hi,Finset.sum_Ico_eq_sub f hN]
      simp [f]
    rw [← hh]
    refine Finset.sum_congr rfl fun n hn => ?_
    simpa only [Complex.ofReal_ofNat] using log_term (fun n : ℕ => (χ n : ℂ)) 2 j (Finset.mem_Ioc.mp hn).1
  rw [hw]
  exact SieveInterval.single _ _ (by positivity) (by positivity)
    (fun n hn => bound (by norm_num) j (Finset.mem_Ioc.mp hn).1)
    (peak (by norm_num) j _ _) (fun a b _ hab _ => hχ a b hab)

set_option maxHeartbeats 600000 in
theorem upper (hn : χ ≠ 1) (hχ : ∀ a b : ℕ, a < b →
    ‖∑ n ∈ Finset.Ioc a b, χ (n : ZMod q)‖ ≤ 2*q)
    {z : ℂ} (hz : ‖z-2‖ ≤ 3/2) : ‖LFunction χ z‖ ≤ 8*q := by
  have hg : HasSum (fun j : ℕ => (3/4:ℝ)^j * (2*q)) (8*q) := by
    rw [show 8*(q:ℝ) = (1-3/4)⁻¹ * (2*(q:ℝ)) by ring]
    exact (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).mul_right (2*(q:ℝ))
  refine (Complex.hasSum_taylorSeries_of_entire (differentiable_LFunction hn) 2 z
    ).norm_le_of_bounded hg ?_
  intro j
  simp only [smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ (j.factorial:ℝ)⁻¹ * ((3/2:ℝ)^j * ((j.factorial:ℝ)/2^j * (2*q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
        (derivative hχ j) (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      have hh := Nat.factorial_pos j
      rw [div_pow,div_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow]
      field_simp

end FiveCycle.SieveTaylor
end

/- Upstream section SieveInverse. -/
section
open scoped BigOperators Classical  ArithmeticFunction.Moebius
open LSeries DirichletCharacter

namespace FiveCycle.SieveInverse

variable {q : ℕ} [NeZero q] {a : ℝ}

set_option maxHeartbeats 600000 in
theorem absolute (ha : 1 < a) :
    HasSum (fun n => ‖term 1 (a : ℂ) n‖) ‖riemannZeta a‖ := by
  have hs : 1 < (a:ℂ).re := by simpa using ha
  have h := (LSeriesSummable_one_iff.mpr hs).hasSum
  change HasSum _ (LSeries 1 (a : ℂ)) at h
  rw [LSeries_one_eq_riemannZeta hs] at h
  open scoped ComplexOrder in
    have he (n : ℕ) : (↑‖term 1 (a:ℂ) n‖ : ℂ) = term 1 (a:ℂ) n :=
      Complex.norm_of_nonneg' (term_nonneg (a := 1) (n := n) (by simp) a)
    apply Complex.hasSum_ofReal.mp
    simp only [he,Complex.norm_of_nonneg' (riemannZeta_pos_of_one_lt ha).le]
    exact h

set_option maxHeartbeats 600000 in
theorem lower (χ : DirichletCharacter ℂ q) (ha : 1 < a) :
    1 ≤ ‖LFunction χ a‖ * ‖riemannZeta a‖ := by
  have hs : 1 < (a:ℂ).re := by simpa using ha
  have hh := LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have he := LSeries.mul_mu_eq_one χ hs
  rw [LFunction_eq_LSeries χ hs]
  calc
    (1:ℝ) = ‖LSeries (fun n : ℕ => (χ n : ℂ)) a‖ * ‖LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (μ n : ℂ))) a‖ := by rw [← norm_mul,he,norm_one]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hh.hasSum.norm_le_of_bounded (absolute ha) ?_)
        (norm_nonneg _)
      intro n
      refine norm_term_le _ ?_
      rw [Pi.mul_apply,Pi.one_apply,norm_one,norm_mul]
      refine mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) ?_
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

end FiveCycle.SieveInverse
end

/- Upstream section SieveLog. -/
section
open scoped Topology
open Metric

namespace FiveCycle.SieveLog

variable {f : ℂ → ℂ} {c : ℂ} {r K : ℝ}

set_option maxHeartbeats 600000 in
private theorem normalized (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ G : ℂ → ℂ, G c = 0 ∧ (∀ z ∈ ball c r, HasDerivAt G (logDeriv f z) z) ∧
      ∀ z ∈ ball c r, f z = f c * Complex.exp (G z) := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c r) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨G,h0,hG⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨G,h0,hG,?_⟩
  let g := fun z => Complex.exp (G z)
  have hg (z) (hz : z ∈ ball c r) : HasDerivAt g (g z * logDeriv f z) z :=
    (hG z hz).cexp
  have hgn (z) (_ : z ∈ ball c r) : g z ≠ 0 := Complex.exp_ne_zero _
  have he : Set.EqOn (logDeriv f) (logDeriv g) (ball c r) := by
    intro z hz
    rw [logDeriv_apply g, (hg z hz).deriv, mul_div_cancel_left₀ _ (hgn z hz)]
  obtain ⟨a,_,ha⟩ := (logDeriv_eqOn_iff hf
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    isOpen_ball (convex_ball c r).isPreconnected hgn hne).mp he
  have hac : f c = a := by
    simpa [g,h0] using ha (mem_ball_self hr)
  intro z hz
  rw [hac]
  exact ha hz

set_option maxHeartbeats 600000 in
theorem cauchy (hr : 0 < r) (hk : 0 < K) (hf : DifferentiableOn ℂ f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0)
    (hb : ∀ z ∈ ball c r, ‖f z‖ ≤ Real.exp K * ‖f c‖) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv f) c‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) := by
  obtain ⟨G,h0,hG,he⟩ := normalized hr hf hne
  have hd : DifferentiableOn ℂ G (ball c r) :=
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  have ht (z) (hz : z ∈ ball 0 r) : z + c ∈ ball c r := by
    simpa [mem_ball,dist_eq_norm] using hz
  have hp (z) (hz : z ∈ ball 0 r) : (G (z+c)).re ≤ K := by
    have hh := hb _ (ht z hz)
    rw [he _ (ht z hz),norm_mul,Complex.norm_exp,mul_comm] at hh
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right hh
      (norm_pos_iff.mpr (hne c (mem_ball_self hr))))
  have heq : logDeriv f =ᶠ[nhds c] deriv G := by
    filter_upwards [ball_mem_nhds c hr] with z hz
    exact (hG z hz).deriv.symm
  rw [heq.iteratedDeriv_eq m, ← iteratedDeriv_succ']
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (by positivity)
    (hd.diffContOnCl_ball (closedBall_subset_ball (by linarith))) ?_
  intro z hz
  have hz0 : ‖z-c‖ = r/2 := mem_sphere_iff_norm.mp hz
  have hd' : DifferentiableOn ℂ (fun u => G (u+c)) (ball 0 r) :=
    hd.comp (differentiableOn_id.add_const c) (fun u hu => ht u hu)
  have hh := Complex.borelCaratheodory_zero hk hd' (fun {u} hu => hp u hu) hr
    (mem_ball_zero_iff.mpr (show ‖z-c‖ < r by linarith)) (by simp [h0])
  rw [sub_add_cancel,hz0] at hh
  refine hh.trans_eq ?_
  field_simp
  ring

end FiveCycle.SieveLog
end

/- Upstream section SieveDivide. -/
section
open Metric

namespace FiveCycle.SieveDivide

set_option maxHeartbeats 600000 in
structure Disk (f : ℂ → ℂ) (c : ℂ) (r M : ℝ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ f (ball c (4*r))
  bounded : ∀ z ∈ closedBall c (3*r), ‖f z‖ ≤ M
  center : f c ≠ 0
  side : ∀ z ∈ ball c r, f z = 0 → z.re ≤ c.re

variable {f : ℂ → ℂ} {c ρ : ℂ} {r M K : ℝ}

set_option maxHeartbeats 600000 in
theorem divide (h : Disk f c r M) (hρ : ρ ∈ ball c r) (hz : f ρ = 0) :
    ∃ g : ℂ → ℂ, Disk g c r M ∧ 2 * ‖f c‖ ≤ ‖g c‖ ∧
      logDeriv f c = (c-ρ)⁻¹ + logDeriv g c := by
  have hr := h.pos
  let d := dslope f ρ
  let g (z : ℂ) := (↑(2*r) : ℂ) * d z
  have hd : DifferentiableOn ℂ d (ball c (4*r)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds
      (ball_subset_ball (show r ≤ 4*r by linarith) hρ))).mpr h.diff
  have hg : DifferentiableOn ℂ g (ball c (4*r)) := hd.const_mul _
  have he (z : ℂ) : (z-ρ) * d z = f z := by
    simpa [d,smul_eq_mul,hz] using sub_smul_dslope f ρ z
  have hn (z : ℂ) : ‖g z‖ = 2*r*‖d z‖ := by
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he' (z : ℂ) : ‖z-ρ‖ * ‖d z‖ = ‖f z‖ := by rw [← norm_mul,he]
  have hc : 2 * ‖f c‖ ≤ ‖g c‖ := by
    rw [hn,← he' c,← mul_assoc]
    have ht : ‖c-ρ‖ < r := by rw [← dist_eq_norm,dist_comm]; exact hρ
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hc' : g c ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr h.center)) hc)
  refine ⟨g,⟨hr,hg,?_,hc',?_⟩,hc,?_⟩
  · intro z hz'
    have hcl := hg.diffContOnCl_ball (closedBall_subset_ball (show 3*r < 4*r by linarith))
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl ?_
      (by rw [closure_ball c (by positivity : 3*r ≠ 0)]; exact hz')
    intro w hw
    rw [frontier_ball c (by positivity : 3*r ≠ 0)] at hw
    have hu := h.bounded w (sphere_subset_closedBall hw)
    have ht := dist_triangle w ρ c
    rw [mem_sphere] at hw
    have hdist : dist ρ c < r := hρ
    rw [hn]
    refine le_trans ?_ ((he' w).le.trans hu)
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro z hm h0
    apply h.side z hm
    have ht : d z = 0 := (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast
      (show 2*r ≠ 0 by positivity))
    rw [← he,ht,mul_zero]
  · have hne : c - ρ ≠ 0 := (mul_ne_zero_iff.mp ((he c).symm ▸ h.center : (c-ρ)*d c ≠ 0)).1
    have hd0 : d c ≠ 0 := fun hh => h.center (by rw [← he,hh,mul_zero])
    have hfun : f = fun z => (z-ρ) * d z := funext fun z => (he z).symm
    have hg' : logDeriv g c = logDeriv d c :=
      logDeriv_const_mul c _ (by exact_mod_cast (show 2*r ≠ 0 by positivity))
    rw [hg', hfun]
    change logDeriv ((fun z : ℂ => z - ρ) * d) c = _
    rw [logDeriv_mul c hne hd0 (by fun_prop)
      (hd.differentiableAt (ball_mem_nhds c (by positivity)))]
    simp [logDeriv_apply,one_div]

set_option maxHeartbeats 600000 in
private theorem lower_aux (hK : 0 < K) (n : ℕ) (h : Disk f c r M)
    (hk : M ≤ Real.exp K * ‖f c‖) (hn : M < 2^n * ‖f c‖) :
    -(4*K/r) ≤ (logDeriv f c).re := by
  have hr := h.pos
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact False.elim (hn.not_ge (h.bounded c (mem_closedBall_self (by positivity))))
  | succ n ih =>
    by_cases hz : ∀ z ∈ ball c r, f z ≠ 0
    · have h0 := SieveLog.cauchy hr hK
        (h.diff.mono (ball_subset_ball (show r ≤ 4*r by linarith))) hz
        (fun z hz' => (h.bounded z (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith)) hz')).trans hk) 0
      rw [iteratedDeriv_zero] at h0
      norm_num at h0
      have hh := (Complex.abs_re_le_norm (logDeriv f c)).trans h0
      refine le_trans ?_ (abs_le.mp hh).1
      apply le_of_eq
      field_simp
      ring
    · push Not at hz
      obtain ⟨ρ,hρ,hzero⟩ := hz
      obtain ⟨g,hg,hc,he⟩ := divide h hρ hzero
      have hfg : ‖f c‖ ≤ ‖g c‖ := by linarith [norm_nonneg (f c)]
      have hn' : M < 2^n * ‖g c‖ := by
        rw [pow_succ,mul_assoc] at hn
        exact hn.trans_le (mul_le_mul_of_nonneg_left hc (by positivity))
      rw [he,Complex.add_re]
      refine le_add_of_nonneg_of_le ?_ (ih hg
        (hk.trans (mul_le_mul_of_nonneg_left hfg (Real.exp_pos K).le)) hn')
      rw [Complex.inv_re,Complex.sub_re]
      exact div_nonneg (sub_nonneg.mpr (h.side ρ hρ hzero)) (Complex.normSq_nonneg _)

set_option maxHeartbeats 600000 in
theorem lower (h : Disk f c r M) (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f c‖) :
    -(4*K/r) ≤ (logDeriv f c).re := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M / ‖f c‖) (by norm_num : (1:ℝ) < 2)
  exact lower_aux hK n h hk ((div_lt_iff₀ (norm_pos_iff.mpr h.center)).mp hn)

set_option maxHeartbeats 600000 in
theorem at_zero (h : Disk f c r M) (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f c‖)
    (hρ : ρ ∈ ball c r) (hz : f ρ = 0) :
    ((c-ρ)⁻¹).re - 4*K/r ≤ (logDeriv f c).re := by
  obtain ⟨g,hg,hc,he⟩ := divide h hρ hz
  have hfg : ‖f c‖ ≤ ‖g c‖ := by linarith [norm_nonneg (f c)]
  rw [he,Complex.add_re,sub_eq_add_neg]
  exact add_le_add le_rfl (lower hg hK
    (hk.trans (mul_le_mul_of_nonneg_left hfg (Real.exp_pos K).le)))

end FiveCycle.SieveDivide
end

/- Upstream section SieveZero. -/
section
open Metric FiveCycle.SieveDivide

namespace FiveCycle.SieveZero

set_option maxHeartbeats 600000 in
noncomputable def center (a : ℝ) : ℂ := 1 + ↑a

set_option maxHeartbeats 600000 in
noncomputable def score (f : ℂ → ℂ) (a : ℝ) := a * (logDeriv f (center a)).re

set_option maxHeartbeats 600000 in
def Near (f : ℂ → ℂ) (a : ℝ) := ∃ z ∈ closedBall (1:ℂ) (a/100), f z = 0

set_option maxHeartbeats 600000 in
structure Test (f : ℂ → ℂ) (a : ℝ) : Prop where
  lower : -(1/100) ≤ score f a
  zero : Near f a → 95/100 ≤ score f a

variable {a r M K : ℝ} {f : ℂ → ℂ} {ρ : ℂ}

set_option maxHeartbeats 600000 in
theorem dist_one (ha : 0 < a) : dist (center a) 1 = a := by
  simp [center,dist_eq_norm,abs_of_pos ha]

set_option maxHeartbeats 600000 in
private theorem near_bound (ha : 0 < a) (hρ : ρ ∈ closedBall (1:ℂ) (a/100)) :
    96/100 ≤ a * ((center a-ρ)⁻¹).re := by
  have ht := mem_closedBall.mp hρ
  have hu : ‖center a-ρ‖ ≤ a + a/100 := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans (add_le_add (dist_one ha).le ht)
  have hl : 99/100 * a ≤ (center a-ρ).re := by
    rw [dist_eq_norm] at ht
    have hh := (Complex.re_le_norm (ρ-1)).trans ht
    simp only [center,Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re] at hh ⊢
    linarith
  have hp : 0 < ‖center a-ρ‖ :=
    lt_of_lt_of_le (by positivity : 0 < 99/100*a)
      (hl.trans (Complex.re_le_norm _))
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ hp.le hu 2
  nlinarith only [he,mul_le_mul_of_nonneg_left hl ha.le,sq_nonneg a]

set_option maxHeartbeats 600000 in
theorem test (h : Disk f (center a) r M) (ha : 0 < a) (har : a+a/100 < r)
    (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f (center a)‖)
    (hsize : a * (4*K/r) ≤ 1/100) : Test f a := by
  constructor
  · have hh := mul_le_mul_of_nonneg_left (lower h hK hk) ha.le
    unfold score
    linarith
  · rintro ⟨z,hz,h0⟩
    have hz' : z ∈ ball (center a) r := by
      rw [mem_ball,dist_comm]
      exact lt_of_le_of_lt ((dist_triangle_right _ _ _).trans
        (add_le_add (dist_one ha).le (mem_closedBall.mp hz))) har
    have hh := mul_le_mul_of_nonneg_left (at_zero h hK hk hz' h0) ha.le
    unfold score
    linarith only [hh,hsize,near_bound ha hz]

set_option maxHeartbeats 600000 in
theorem nonreal {g : ℂ → ℂ} {p : ℝ} (hf : Test f a) (hg : Test g a)
    (hp : -(11/10) ≤ p) (h : 3*p + 4*score f a + score g a ≤ 0) : ¬Near f a := by
  intro hn
  linarith only [hf.zero hn,hg.lower,hp,h]

set_option maxHeartbeats 600000 in
theorem unique {g j : ℂ → ℂ} {p : ℝ} (hf : Test f a) (hg : Test g a) (hj : Test j a)
    (hp : -(11/10) ≤ p) (h : p + score f a + score g a + score j a ≤ 0) :
    Near f a → ¬Near g a := by
  intro hn hm
  linarith only [hf.zero hn,hg.zero hm,hj.lower,hp,h]

set_option maxHeartbeats 600000 in
theorem moment (hn : ¬Near f a) {δ : ℝ} (hd : 0 < δ) (hr : 0 < r)
    (hδ : r + δ ≤ a/100) (hK : 0 < K)
    (hf : DifferentiableOn ℂ f (ball (center δ) r))
    (hb : ∀ z ∈ ball (center δ) r, ‖f z‖ ≤ Real.exp K * ‖f (center δ)‖) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv f) (center δ)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) := by
  refine SieveLog.cauchy hr hK hf ?_ hb m
  intro z hz h0
  apply hn
  refine ⟨z,mem_closedBall.mpr ?_,h0⟩
  exact (dist_triangle z (center δ) 1).trans
    ((add_le_add (mem_ball.mp hz).le (dist_one hd).le).trans hδ)

end FiveCycle.SieveZero
end

/- Upstream section SieveLocal. -/
section
open scoped BigOperators Classical
open Metric DirichletCharacter FiveCycle.SieveZero FiveCycle.SieveDivide

namespace FiveCycle.SieveLocal

set_option maxHeartbeats 600000 in
private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

set_option maxHeartbeats 600000 in
private theorem partial_of_nontrivial {m : ℕ} [NeZero m]
    (f : DirichletCharacter ℂ m) (hf : f ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, f (n : ZMod m)‖ ≤ (m : ℝ) := by
  refine PeriodRemainder.partial_le (fun n => f (n : ZMod m)) m (NeZero.pos m) ?_ ?_
    (fun n => f.norm_le_one _) N
  · intro n
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [sum_range_eq_sum_zmod f]
    exact MulChar.sum_eq_zero_of_ne_one hf

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a K r : ℝ}

set_option maxHeartbeats 600000 in
theorem upper (hn : χ ≠ 1) (ha : 0 < a) (ha' : a ≤ 1) {z : ℂ}
    (hz : z ∈ closedBall (center a) (3/10)) : ‖LFunction χ z‖ ≤ 8*q := by
  refine SieveTaylor.upper hn (fun u v huv => SieveInterval.shift
    (fun n => χ (n : ZMod q)) (partial_of_nontrivial χ hn) huv.le) ?_
  have h : ‖center a-2‖ ≤ 1 := by
    have hh : center a - 2 = ↑(a-1:ℝ) := by unfold center; push_cast; ring
    rw [hh,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht := dist_triangle z (center a) 2
  simp only [dist_eq_norm] at ht
  linarith only [ht,h,mem_closedBall_iff_norm.mp hz]

set_option maxHeartbeats 600000 in
theorem ratio (χ : DirichletCharacter ℂ q) (ha : 0 < a)
    (hk : 8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K) :
    8*q ≤ Real.exp K * ‖LFunction χ (center a)‖ := by
  have hl := SieveInverse.lower χ (show 1 < 1+a by linarith)
  rw [Complex.ofReal_add,Complex.ofReal_one] at hl
  calc
    (8:ℝ)*q ≤ (8*q) * (‖LFunction χ (center a)‖ * ‖riemannZeta (center a)‖) :=
      le_mul_of_one_le_right (by positivity) hl
    _ = (8*q * ‖riemannZeta (center a)‖) * ‖LFunction χ (center a)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

set_option maxHeartbeats 600000 in
theorem test (hn : χ ≠ 1) (ha : 0 < a) (ha' : a ≤ 1/100) (hK : 0 < K)
    (hk : 8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K) (hsize : 4000*a*K ≤ 1) :
    Test (LFunction χ) a := by
  have hnz (z : ℂ) (hz : 1 < z.re) : LFunction χ z ≠ 0 := by
    rw [LFunction_eq_LSeries χ hz]
    exact LSeries_ne_zero_of_one_lt_re χ hz
  have hc : 1 < (center a).re := by simp [center,ha]
  refine SieveZero.test (r := 1/10) ?_ ha (by linarith) hK (ratio χ ha hk) (by linarith)
  refine ⟨by norm_num,(differentiable_LFunction hn).differentiableOn,
    fun z hz => upper hn ha (by linarith) ?_, hnz _ hc,?_⟩
  · norm_num at hz ⊢
    exact hz
  · intro z _ h
    exact (le_of_not_gt fun h' => hnz z h' h).trans hc.le

set_option maxHeartbeats 600000 in
theorem moment (hn : χ ≠ 1) (hzero : ¬Near (LFunction χ) a)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 < r) (hr' : r ≤ 3/10)
    (hda : r + d ≤ a/100) (hK : 0 < K)
    (hk : 8*q * ‖riemannZeta (center d)‖ ≤ Real.exp K) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) :=
  SieveZero.moment hzero hd hr hda hK (differentiable_LFunction hn).differentiableOn
    (fun _ hz => (upper hn hd hd' (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hr') hz)).trans (ratio χ hd hk)) m

end FiveCycle.SieveLocal
end

/- Upstream section SieveTwist. -/
section
open scoped BigOperators Classical  ArithmeticFunction
open LSeries DirichletCharacter FiveCycle.SievePeak FiveCycle.SieveZero

namespace FiveCycle.SieveTwist

variable {a : ℝ} {q m n : ℕ} [NeZero q] [NeZero m] [NeZero n]

set_option maxHeartbeats 600000 in
noncomputable def mass (a : ℝ) (n : ℕ) := a * (kernel (1+a) 0 n * Λ n)

set_option maxHeartbeats 600000 in
theorem nonneg (ha : 0 < a) (n : ℕ) : 0 ≤ mass a n := by
  unfold mass kernel
  positivity

set_option maxHeartbeats 600000 in
theorem series (χ : DirichletCharacter ℂ q) (ha : 0 < a) :
    HasSum (fun n : ℕ => mass a n * (χ (n : ZMod q)).re) (-score (LFunction χ) a) := by
  have hs : 1 < (center a).re := by simp [center,ha]
  have h := (LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  change HasSum _ (LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (center a)) at h
  rw [LSeries_twist_vonMangoldt_eq χ hs, ← deriv_LFunction_eq_deriv_LSeries χ hs,
    ← LFunction_eq_LSeries χ hs,neg_div,← logDeriv_apply] at h
  have hh := (Complex.hasSum_re h).mul_left a
  rw [Complex.neg_re,mul_neg] at hh
  refine hh.congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,mass]
  have he := FiveCycle.SieveTaylor.log_term ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (1+a) 0 (Nat.pos_of_ne_zero hn)
  rw [Function.iterate_zero_apply, Complex.ofReal_add, Complex.ofReal_one] at he
  unfold center mass
  rw [he,Pi.mul_apply]
  simp only [Complex.re_ofReal_mul,Complex.re_mul_ofReal]
  ring

set_option maxHeartbeats 600000 in
theorem principal (ha : 0 < a) : HasSum (mass a) (-score riemannZeta a) := by
  have h := series (1 : DirichletCharacter ℂ 1) ha
  rw [LFunction_modOne_eq] at h
  refine h.congr_fun ?_
  intro n
  simp [Subsingleton.eq_one (n : ZMod 1)]

set_option maxHeartbeats 600000 in
private theorem trig (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4*z.re + (z^2).re := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply] at ht
  rw [pow_two,Complex.mul_re]
  nlinarith only [ht,sq_nonneg (1+z.re)]

set_option maxHeartbeats 600000 in
theorem three (χ : DirichletCharacter ℂ q) (ha : 0 < a) :
    3 * score riemannZeta a + 4 * score (LFunction χ) a + score (LFunction (χ^2)) a ≤ 0 := by
  have hh := (((principal ha).mul_left (3:ℝ)).add
    ((series χ ha).mul_left (4:ℝ))).add (series (χ^2) ha)
  have he (n : ℕ) :
      0 ≤ 3 * mass a n + 4 * (mass a n * (χ (n : ZMod q)).re) +
        mass a n * ((χ^2) (n : ZMod q)).re := by
    rw [MulChar.pow_apply' _ two_ne_zero]
    linarith only [mul_nonneg (nonneg ha n) (trig _ (χ.norm_le_one (n : ZMod q)))]
  linarith only [hh.nonneg he]

set_option maxHeartbeats 600000 in
theorem four (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (ξ : DirichletCharacter ℂ q) (ha : 0 < a) (hχ : χ^2 = 1)
    (he : ∀ k : ℕ, ξ (k : ZMod q) = χ (k : ZMod m) * ψ (k : ZMod n)) :
    score riemannZeta a + score (LFunction χ) a + score (LFunction ψ) a +
      score (LFunction ξ) a ≤ 0 := by
  have hh := (((principal ha).add (series χ ha)).add (series ψ ha)).add (series ξ ha)
  have hu (k : ℕ) : 0 ≤ 1 + (χ (k : ZMod m)).re + (ψ (k : ZMod n)).re +
      (ξ (k : ZMod q)).re := by
    rw [he k]
    have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans (ψ.norm_le_one (k : ZMod n)))).1
    rcases (MulChar.isQuadratic_iff_sq_eq_one.mpr hχ) (k : ZMod m) with h|h|h <;>
      simp only [h,zero_mul,one_mul,neg_mul,Complex.neg_re,Complex.one_re,Complex.zero_re] <;>
      linarith
  have hw (k : ℕ) :
      0 ≤ mass a k + mass a k * (χ (k : ZMod m)).re + mass a k * (ψ (k : ZMod n)).re +
        mass a k * (ξ (k : ZMod q)).re := by
    linarith only [mul_nonneg (nonneg ha k) (hu k)]
  linarith only [hh.nonneg hw]

end FiveCycle.SieveTwist
end

/- Upstream section SievePole. -/
section
open scoped Topology
open Metric DirichletCharacter FiveCycle.SieveZero

namespace FiveCycle.SievePole

set_option maxHeartbeats 600000 in
private noncomputable abbrev G := LFunctionTrivChar₁ 1

set_option maxHeartbeats 600000 in
private theorem g_one : G 1 = 1 := by simp [G,LFunctionTrivChar₁]

set_option maxHeartbeats 600000 in
private theorem pole {a : ℝ} (ha : 0 < a) :
    G (center a) = ↑a * riemannZeta (center a) ∧
    logDeriv G (center a) = logDeriv riemannZeta (center a) + (a:ℂ)⁻¹ := by
  have hn : center a ≠ 1 := by
    intro he
    have := dist_one ha
    rw [he,dist_self] at this
    exact ha.ne this
  have hz : riemannZeta (center a) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp [center,ha])
  have he : G (center a) = ↑a * riemannZeta (center a) := by
    unfold G LFunctionTrivChar₁
    rw [Function.update_of_ne hn,LFunctionTrivChar,LFunction_modOne_eq]
    simp [center]
  refine ⟨he,?_⟩
  rw [logDeriv_apply, logDeriv_apply, he, deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hn,
    LFunctionTrivChar,LFunction_modOne_eq,show center a - 1 = (a:ℂ) by simp [center]]
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

set_option maxHeartbeats 600000 in
theorem radius : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a < ε →
    a * ‖riemannZeta (center a)‖ ≤ 2 ∧ -(11/10) ≤ score riemannZeta a := by
  have hd : Differentiable ℂ G := differentiable_LFunctionTrivChar₁ 1
  have hc : ContinuousAt (logDeriv G) 1 :=
    (hd.contDiff.continuous_deriv le_rfl).continuousAt.div hd.continuous.continuousAt
      (by rw [g_one]; exact one_ne_zero)
  have hc0 : ContinuousAt center 0 := by unfold center; fun_prop
  have he : center 0 = 1 := by simp [center]
  have hc' : ContinuousAt (fun a => (logDeriv G (center a)).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((he.symm ▸ hc : ContinuousAt
      (logDeriv G) (center 0)).comp hc0)
  have hp : ContinuousAt (score G) 0 := continuousAt_id.mul hc'
  have hl : ∀ᶠ a : ℝ in nhds 0, -(1/10) < score G a :=
    hp.eventually (lt_mem_nhds (by norm_num [score]))
  have hhi : ∀ᶠ a : ℝ in nhds 0, ‖G (center a)‖ < 2 := by
    have h : ContinuousAt (fun a => ‖G (center a)‖) 0 :=
      (hd.continuous.continuousAt.comp hc0).norm
    exact h.eventually (gt_mem_nhds (by norm_num [he,g_one]))
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hl.and hhi)
  refine ⟨ε,hε,?_⟩
  intro a ha hεa
  obtain ⟨h1,h2⟩ := hb a (show a ∈ ball (0:ℝ) ε by simpa [abs_of_pos ha] using hεa)
  rw [(pole ha).1,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le] at h2
  refine ⟨h2.le,?_⟩
  unfold score at h1 ⊢
  rw [(pole ha).2,Complex.add_re,← Complex.ofReal_inv,Complex.ofReal_re,mul_add,
    mul_inv_cancel₀ ha.ne'] at h1
  linarith

end FiveCycle.SievePole
end

/- Upstream section SieveCross. -/
section
namespace FiveCycle.SieveCross

set_option maxHeartbeats 600000 in
theorem cross {m n : ℕ} [NeZero m] [NeZero n]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (h2 : χ^2 = 1)
    (hne : (⟨m,χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨n,ψ⟩) :
    ∃ ξ : DirichletCharacter ℂ (m*n), ξ ≠ 1 ∧
      ∀ k : ℕ, ξ (k : ZMod (m*n)) = χ (k : ZMod m) * ψ (k : ZMod n) := by
  letI : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let dm : m ∣ m*n := dvd_mul_right m n
  let dn : n ∣ m*n := dvd_mul_left n m
  let F : DirichletCharacter ℂ (m*n) := DirichletCharacter.changeLevel dm χ
  let G : DirichletCharacter ℂ (m*n) := DirichletCharacter.changeLevel dn ψ
  refine ⟨F * G, ?_, ?_⟩
  · intro h
    have hF2 : F * F = 1 := by
      change DirichletCharacter.changeLevel dm χ * DirichletCharacter.changeLevel dm χ = 1
      rw [← map_mul, ← pow_two, h2, map_one]
    have hFG : F = G := mul_left_cancel (hF2.trans h.symm)
    have hF : F.conductor = m := (χ.conductor_changeLevel dm).trans hχ
    have hG : G.conductor = n := (ψ.conductor_changeLevel dn).trans hψ
    have hm : m = n := hF.symm.trans ((congrArg DirichletCharacter.conductor hFG).trans hG)
    subst n
    have hEq : DirichletCharacter.changeLevel (dvd_mul_right m m) χ =
        DirichletCharacter.changeLevel (dvd_mul_right m m) ψ := hFG
    have hsame := DirichletCharacter.changeLevel_injective (dvd_mul_right m m) hEq
    exact hne (congrArg (fun ω : DirichletCharacter ℂ m =>
      (⟨m,ω⟩ : Σ r : ℕ, DirichletCharacter ℂ r)) hsame)
  · intro k
    by_cases hk : IsUnit (k : ZMod (m*n))
    · have hCoprime : IsCoprime (k : ℤ) ((m*n : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ _).mp hk)
      have hFk : F (k : ZMod (m*n)) = χ (k : ZMod m) := by
        simpa only [Int.cast_natCast] using χ.changeLevel_eq_cast_of_dvd' dm hCoprime
      have hGk : G (k : ZMod (m*n)) = ψ (k : ZMod n) := by
        simpa only [Int.cast_natCast] using ψ.changeLevel_eq_cast_of_dvd' dn hCoprime
      rw [MulChar.mul_apply, hFk, hGk]
    · rw [(F * G).map_nonunit hk]
      by_cases hkm : k.Coprime m
      · have hkn : ¬k.Coprime n := fun h =>
          hk ((ZMod.isUnit_iff_coprime _ _).mpr (hkm.mul_right h))
        rw [ψ.map_nonunit (fun h => hkn ((ZMod.isUnit_iff_coprime _ _).mp h)), mul_zero]
      · rw [χ.map_nonunit (fun h => hkm ((ZMod.isUnit_iff_coprime _ _).mp h)), zero_mul]

end FiveCycle.SieveCross
end

/- Upstream section SievePage. -/
section
open scoped Classical
open DirichletCharacter FiveCycle.SieveZero

namespace FiveCycle.SievePage

set_option maxHeartbeats 600000 in
abbrev Family := Σ n : ℕ, DirichletCharacter ℂ n

set_option maxHeartbeats 600000 in
def Exceptional (R : ℕ) (a : ℝ) (i : Family) : Prop :=
  1 < i.1 ∧ i.1 ≤ R ∧ i.2.IsPrimitive ∧
    ∃ _ : NeZero i.1, Near (LFunction i.2) a

set_option maxHeartbeats 600000 in
structure Single (R : ℕ) (a : ℝ) : Prop where
  quadratic : ∀ i, Exceptional R a i → i.2 ^ 2 = 1
  unique : ∀ i j, Exceptional R a i → Exceptional R a j → i = j

set_option maxHeartbeats 600000 in
structure Small (a : ℝ) : Prop where
  pos : 0 < a
  size : a ≤ 1/100
  zeta : a * ‖riemannZeta (center a)‖ ≤ 2
  score_le : -(11/10) ≤ score riemannZeta a

set_option maxHeartbeats 600000 in
theorem small : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a < ε → Small a := by
  obtain ⟨ε,hε,h⟩ := SievePole.radius
  refine ⟨min ε (1/100),by positivity,?_⟩
  intro a ha hl
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  exact ⟨ha,h2.le,h a ha h1 |>.1,h a ha h1 |>.2⟩

variable {a K d : ℝ} {R q : ℕ}

set_option maxHeartbeats 600000 in
private theorem sufficient (ha : Small a) (h : 16*q ≤ a * Real.exp K) :
    8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K := by
  apply le_of_mul_le_mul_left _ ha.pos
  have hh := mul_le_mul_of_nonneg_left ha.zeta (by positivity : 0 ≤ (8:ℝ)*q)
  linarith only [hh,h]

set_option maxHeartbeats 600000 in
private theorem uniform [NeZero q] (ha : Small a) (hK : 0 < K) (hsize : 4000*a*K ≤ 1)
    (h : 16*(R:ℝ)^2 ≤ a * Real.exp K) (hq : q ≤ R^2)
    {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) : Test (LFunction χ) a := by
  refine SieveLocal.test hn ha.pos ha.size hK (sufficient ha (le_trans ?_ h)) hsize
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by norm_num)

set_option maxHeartbeats 600000 in
private theorem nonprincipal [NeZero q] {χ : DirichletCharacter ℂ q}
    (hi : χ.IsPrimitive) (hq : 1 < q) : χ ≠ 1 :=
  fun h => hq.ne' (hi.symm.trans (eq_one_iff_conductor_eq_one.mp h))

set_option maxHeartbeats 600000 in
theorem single (ha : Small a) (hK : 0 < K) (hsize : 4000*a*K ≤ 1)
    (h : 16*(R:ℝ)^2 ≤ a * Real.exp K) : Single R a := by
  have hr : R ≤ R^2 := by rw [pow_two]; nlinarith
  have hc : ∀ i, Exceptional R a i → i.2^2 = 1 := by
    rintro ⟨q,χ⟩ ⟨hq,hR,hi,hne,hz⟩
    change χ^2 = 1
    by_contra ht
    exact SieveZero.nonreal (uniform ha hK hsize h (hR.trans hr) (nonprincipal hi hq))
      (uniform ha hK hsize h (hR.trans hr) ht) ha.score_le (SieveTwist.three χ ha.pos) hz
  refine ⟨hc,?_⟩
  rintro ⟨m,χ⟩ ⟨n,ψ⟩ hχ hψ
  have h2 := hc _ hχ
  obtain ⟨hm,hmR,hmi,hme,hmz⟩ := hχ
  obtain ⟨hn,hnR,hni,hne,hnz⟩ := hψ
  change NeZero m at hme
  change NeZero n at hne
  change m ≤ R at hmR
  change n ≤ R at hnR
  have hmn : m*n ≤ R^2 := by rw [pow_two]; exact Nat.mul_le_mul hmR hnR
  by_contra hdiff
  obtain ⟨ξ,ht,he⟩ := SieveCross.cross χ ψ hmi hni h2 hdiff
  exact SieveZero.unique (uniform ha hK hsize h (hmR.trans hr) (nonprincipal hmi hm))
    (uniform ha hK hsize h (hnR.trans hr) (nonprincipal hni hn))
    (uniform ha hK hsize h hmn ht) ha.score_le (SieveTwist.four χ ψ ξ ha.pos h2 he) hmz hnz

set_option maxHeartbeats 600000 in
theorem moment (ha : Small a) (hd : Small d) (hd' : d ≤ a/200)
    (hK : 0 < K) (h : 16*(R:ℝ) ≤ d * Real.exp K)
    [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hR : q ≤ R) (hi : χ.IsPrimitive)
    (hgood : ¬Exceptional R a ⟨q,χ⟩) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (a/400)^(m+1) := by
  have hp := ha.pos
  have hs := ha.size
  have hd0 := hd.size
  rw [show a/400 = a/200/2 by ring]
  exact SieveLocal.moment (nonprincipal hi hq)
    (fun hz => hgood ⟨hq,hR,hi,inferInstance,hz⟩)
    hd.pos (by linarith) (by positivity) (by linarith) (by linarith) hK
    (sufficient hd ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hR) (by norm_num : (0:ℝ) ≤ 16)).trans h)) m

end FiveCycle.SievePage
end
