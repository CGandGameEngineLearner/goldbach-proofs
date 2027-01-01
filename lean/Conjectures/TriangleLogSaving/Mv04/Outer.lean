import Conjectures.TriangleLogSaving.Mv04.OuterBudget
import Conjectures.TriangleLogSaving.Mv04.OuterTail
import Conjectures.TriangleLogSaving.Mv04.OuterModel
import Conjectures.TriangleLogSaving.Mv04.OuterTransfer

-- SPDX-License-Identifier: Apache-2.0
-- Model bound adapted from TriangleLogSaving.Mv08.Conclusion.
open Finset Filter MvPairEight MvPairEight.Distribution MvPairEight.ModelTransfer Mv01Sum1
open scoped Classical
noncomputable section
namespace MVFour
namespace Outer

def total (n : ℕ) : ℝ :=
  let r := par n
  let z := radius r
  let P := oddPrimes z
  modelTotal (sampleSet P) (sampleDivs P) (weight P) P (U n) (Y n) 1 (z^r)

set_option maxRecDepth 8000 in
theorem total_small :
    ∀ᶠ n : ℕ in atTop, total n ≤ 1 / (par n:ℝ)^11 := by
  filter_upwards [scales, par_top.eventually prime_model] with n hscale hm
  let z := (2:ℕ)^(par n^560)
  let W := z^(par n)
  let h := U n
  have hz : 2 ≤ z := radius_two hscale.1
  obtain ⟨_,_,_,_,_,hs,hb,_⟩ := hscale
  refine hm (z:=z) (W:=W) (uniform_law (oddPrimes_prime z)) rfl rfl (oddPrimes_sub z)
    (oddPrimes_all hz) (by decide : 0 < (1:ℕ)) hs (estrip h (Y n)) ?_
    (fun e => ((Icc 1 h).filter ((2 * base (oddPrimes z)).Coprime ·)).filter
      (fun b => Y n/1 < e*b*W)) ?_
  · intro e he
    exact ⟨(mem_filter.mp he).2.2,(mem_Icc.mp (mem_filter.mp he).1).2⟩
  · intro e he b hbt
    obtain ⟨hb', hsize⟩ := mem_filter.mp hbt
    have hcop := (mem_filter.mp hb').2
    rw [oddPrimes_mul hz] at hcop
    refine ⟨?_,hcop⟩
    have hh := (mem_Icc.mp (mem_filter.mp he).1).2
    rw [Nat.div_one] at hsize
    exact lt_of_not_ge (fun hle => (not_lt.mpr ((Nat.mul_le_mul_right W
      (Nat.mul_le_mul hh hle)).trans hb)) hsize)

lemma strip_sum {n z : ℕ} (hn : 4^12 ≤ n) (he : Even n)
    {u : ℕ → ℝ} (hw : ∀ q ∈ Icc 1 n, 0 ≤ u q)
    (hQ : ∀ q ∈ Qset n, 1 ≤ (par n:ℝ)^4 * u q) :
    (∑ q ∈ Qset n, |tail n q|) ≤
      (par n:ℝ)^4 * ∑ q ∈ Icc 1 n, u q * datum (oddPrimes z) (U n) (Y n) 1 q := by
  let D := datum (oddPrimes z) (U n) (Y n) 1
  have hp (q : ℕ) : 0 ≤ D q := datum_nonneg _ _ _ _ _
  have hsub : Qset n ⊆ Icc 1 n :=
    fun _ hq => mem_Icc.mpr ⟨qpos hq,(mem_range.mp (mem_filter.mp hq).1).le⟩
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
    mul_nonneg (by positivity) (mul_nonneg (hw _ hq) (hp q)))
  refine sum_le_sum fun q hq => ?_
  rw [← mul_assoc]
  exact (tail_datum hn he hq).trans (le_mul_of_one_le_left (hp q) (hQ q hq))

set_option maxRecDepth 8000 in
private theorem cost {n r L M : ℝ} (hn : 0 ≤ n) (hr : 1 ≤ r)
    (hL : 0 < L) (hl : 3072 * L ≤ r^563)
    (hM : M ≤ n/r^556) :
    r^4 * (M * (1/r^11) + (M+n) * (1/r^567)) ≤ n / (1024 * L) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hmn : M ≤ n := hM.trans (div_le_self hn (one_le_pow₀ hr))
  calc
    _ ≤ r^4 * ((n/r^556) * (1/r^11) + (n+n) * (1/r^567)) := by gcongr
    _ = n * 3 / r^563 := by
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = n * (3072 * L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hn

end Outer
open Outer

set_option maxRecDepth 8000 in
theorem outer (hs : SieveBound) : OuterBound := by
  filter_upwards [eventually_ge_atTop (4^12), scales, total_small, tail_small, hs]
    with n hn hscale htot htail hS
  intro he
  obtain ⟨u,M,hw,hQ,hM,hm,hE⟩ := hS he
  obtain ⟨hr,hlog,_,hl,hg,_,_,hsize⟩ := hscale
  let r := par n
  let z := radius r
  let P := oddPrimes z
  have hpos : 1 ≤ z := (by decide : 1 ≤ 2).trans (radius_two hr)
  have hp : ∀ p ∈ P, Odd p := fun p h => (oddPrimes_prime z p h).odd_of_ne_two (mem_erase.mp h).1
  have hpz : ∀ p ∈ P, p ≤ z := fun _ h => (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp (oddPrimes_sub z h)).2
  have hW := pieces_le hpos hpz r
  have hx := sample_bound (h:=U n) (Y:=Y n) (j:=1) (uniform_law (oddPrimes_prime z))
    hw hM hp hW (one_le_pow₀ hpos) hsize hg hE
  refine (strip_sum (z:=z) hn he hw hQ).trans
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  refine le_trans ?_ (cost (Nat.cast_nonneg n) (by exact_mod_cast hr : 1 ≤ (par n:ℝ))
    (zero_lt_one.trans_le hlog) hl hm)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left htot hM)
    (mul_le_mul_of_nonneg_left htail (by positivity))) (by positivity)

end MVFour
