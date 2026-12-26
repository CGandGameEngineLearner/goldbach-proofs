import Conjectures.Goldbach.SurplusAffineHingeSize.Weight

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

open scoped Topology

def markedSum (N J : ℕ) (a : Finset ℕ → ℝ) (e : Finset ℕ) :=
  ∑ p ∈ e, lx N p * clip N J (e.erase p) (a e - lx N p)

lemma lx_nonneg {N p : ℕ} (hN : 3 ≤ N) (hp : p ∈ Nat.primesLE N) :
    0 ≤ lx N p := div_nonneg (Energy.logp (Nat.mem_primesLE.mp hp).2).le
      (zero_le_one.trans (Energy.logN hN))

set_option maxHeartbeats 2500000 in
lemma weighted_shift (N J : ℕ) (hN : 3 ≤ N) (a : Finset ℕ → ℝ) :
    (∑ e ∈ (Nat.primesLE N).powerset, wt e * markedSum N J a e) ≤
    ∑ e ∈ (Nat.primesLE N).powerset, wt e * ∑ p ∈ Nat.primesLE N,
      v p * lx N p * clip N J e (a (insert p e) - lx N p) := by
  let P := Nat.primesLE N
  let f (p : ℕ) (s : Finset ℕ) := wt s *
    (v p * lx N p * clip N J s (a (insert p s) - lx N p))
  let g (p : ℕ) (s : Finset ℕ) := wt s *
    (lx N p * clip N J (s.erase p) (a s - lx N p))
  calc
    _ = ∑ s ∈ P.powerset, ∑ p ∈ s, g p s := by simp [markedSum,mul_sum,P,g]
    _ = ∑ p ∈ P, ∑ s ∈ (P.erase p).powerset, g p (insert p s) := incidence _ _
    _ ≤ ∑ p ∈ P, ∑ s ∈ P.powerset, f p s := by
      refine sum_le_sum fun p hp => ?_
      have sub : (P.erase p).powerset ⊆ P.powerset := fun s hs =>
        mem_powerset.mpr ((mem_powerset.mp hs).trans (erase_subset _ _))
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
      · refine sum_congr rfl fun s hs => ?_
        have hn : p ∉ s := fun h => (notMem_erase _ _) (mem_powerset.mp hs h)
        unfold g f wt
        rw [prod_insert hn,erase_insert hn]
        ring
      · intro s hs _
        exact mul_nonneg (wt_nonneg (mem_powerset.mp hs)) (mul_nonneg
          (mul_nonneg (Energy.v_pos (Nat.mem_primesLE.mp hp).2).le (lx_nonneg hN hp))
          (clip_nn ..))
    _ = _ := by simp only [P,f,mul_sum]; rw [sum_comm]

def raw (N J : ℕ) (a : Finset ℕ → ℝ) (e : Finset ℕ) :=
  2 * |∫ t in (0:ℝ)..(a e), part N J e t| + markedSum N J a e

lemma raw_nn {N : ℕ} (hN : 3 ≤ N) (J : ℕ) (a : Finset ℕ → ℝ) {e : Finset ℕ}
    (he : e ⊆ Nat.primesLE N) : 0 ≤ raw N J a e :=
  le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)) (le_add_of_nonneg_right (sum_nonneg fun p hp =>
    mul_nonneg (lx_nonneg hN (he hp)) (clip_nn ..)))

set_option maxHeartbeats 2500000 in
lemma raw_bound (hb : CosineBounds) :
    ∃ B : ℝ, 0 < B ∧ ∀ N J : ℕ, 3 ≤ N → 1/Real.log N ≤ width N → width N ≤ 1/2 →
    ∀ (z : ℝ) (a : Finset ℕ → ℝ), (∀ e, a e ∈ Set.Icc (0:ℝ) 1) →
    (∀ e, |a e-z| ≤ width N) →
    ∑ e ∈ (Nat.primesLE N).powerset, wt e * raw N J a e ≤ B := by
  obtain ⟨A,hA,h⟩ := shift_budget
  obtain ⟨C,hC,hc⟩ := total_budget hb
  refine ⟨(4+A)*C,by positivity,?_⟩
  intro N J hn hw hu z a ha hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc N J hn) (show 0 ≤ (4:ℝ)+A by positivity))
  unfold raw
  simp_rw [mul_add]
  rw [sum_add_distrib]
  refine le_trans (add_le_add le_rfl (weighted_shift N J hn a)) ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← mul_add, mul_left_comm (4+A),right_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (h N J hn hw hu z
    (fun p => a (insert p e)) (fun _ => hz _) e)) (wt_nonneg (mem_powerset.mp he))
  linarith [part_integral N J e (width N) (ha e)]
end SASH
