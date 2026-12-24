import Conjectures.CenterManuscripts.GoelRationalPowers.R05Link
import Conjectures.CenterManuscripts.GoelRationalPowers.R08Accuracy

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat.Power

variable {a b c t x : ℚ} {u : ℝ} {B d n : ℕ} {f : ℕ → ℚ}

theorem rescale (hB : 0 < B) (hd : 0 < d) (hn : errStart (scale B d) ≤ n)
    (hr : |1-t| * rate B ^ n ≤ ((B * (B*B) : ℕ):ℚ)) (R : ℕ)
    (hp : 0 < u) (hu : u^d = ↑|a|) (hc : 0 < c) (hb : c^d = b)
    (ht : t = x^d * (a⁻¹ * b⁻¹ ^ n)) :
    |(↑|x|:ℝ) - u * (↑(c^n * iterate d t (prec (scale B d) R)):ℝ)| *
      (R:ℝ)^n ≤ |(↑|x|:ℝ)| := by
  let v := u * (c:ℝ)^n
  let z := (↑|x|:ℝ) / v
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hv : 0 < v := by unfold v; positivity
  have h0 : 0 ≤ (↑|x|:ℝ) := by exact_mod_cast abs_nonneg x
  have hz : 0 ≤ z := div_nonneg h0 hv.le
  have e : z^d = |(t:ℝ)| := by
    have hb' : 0 < b := hb ▸ pow_pos hc d
    have et : |t| = |x|^d / (|a| * b^n) := by
      rw [ht,abs_mul,abs_pow,abs_mul,abs_inv,abs_pow,abs_inv,abs_of_pos hb',
        div_eq_mul_inv,mul_inv,inv_pow]
    have hpow : ((c:ℝ)^n)^d = (b:ℝ)^n := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,← Rat.cast_pow,hb]
    unfold z v
    rw [div_pow,mul_pow,hu,hpow]
    exact_mod_cast et.symm
  have h := scaled_close hB hd hn hr R hz e
  rw [abs_of_nonneg h0,Rat.cast_mul,Rat.cast_pow,← mul_assoc]
  change |(↑|x|:ℝ) - v * _| * _ ≤ _
  have hvz : v*z = (↑|x|:ℝ) := mul_div_cancel₀ _ hv.ne'
  have r := mul_le_mul_of_nonneg_left h hv.le
  rw [← mul_assoc,← abs_of_pos hv,← abs_mul,mul_sub,hvz,abs_of_pos hv,hvz] at r
  exact r

def termCost (B d : ℕ) :=
  productCost B (iterationCost (productCost B (3^B)) d (prec (scale B d) (powAcc d B)))

theorem approximation (hf : Series B f) (ha : Box B a) (hb : Box B b)
    (pb : 0 < b) (hc : Box B c) (pc : 0 < c) (eq : c^d = b) (hd : 0 < d)
    (hn : errStart (scale B d) ≤ n) (hx : f n = x^d)
    (hr : |1-f n * (a⁻¹ * b⁻¹ ^ n)| * rate B ^ n ≤ ((B * (B*B) : ℕ):ℚ))
    (hp : 0 < u) (hu : u^d = ↑|a|) :
    ∃ v : ℕ → ℚ, Series (termCost B d) v ∧
      |(↑|x|:ℝ) - u * (v n:ℝ)| * (powAcc d B:ℝ)^n ≤ |(↑|x|:ℝ)| := by
  let t (m : ℕ) := f m * (a⁻¹ * b⁻¹ ^ m)
  let j := prec (scale B d) (powAcc d B)
  have ht : Series (productCost B (3^B)) t :=
    hf.mul (series_monomial ha.inv hb.inv (inv_pos.mpr pb))
  have hs : Series B (fun m ↦ c^m) :=
    (series_monomial (box_one hc.pos) hc pc).congr (by simp)
  refine ⟨fun m ↦ c^m * iterate d (t m) j,hs.mul (series_iterate ht d j),?_⟩
  exact rescale ha.pos hd hn hr _ hp hu pc eq (by rw [hx])

end SparseRat.Power
