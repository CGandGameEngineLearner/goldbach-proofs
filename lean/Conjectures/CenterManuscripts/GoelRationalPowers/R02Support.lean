import Conjectures.CenterManuscripts.GoelRationalQuotients.G28Extract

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

variable {K : Type} [Field K] [NumberField K] {B d n : ℕ} {S : Finset (Place K)}
  {x : ℚ} {f : ℕ → ℚ} {w : Place K}

def Cover (B : ℕ) (S : Finset (Place K)) : Prop :=
  (∀ v, Place.infinite v ∈ S) ∧
  (∀ w ∉ S, ∀ i : ℕ, 0 < i → i ≤ B → w.abs (i : K) = 1) ∧
  truncatedCount {v | Place.finite v ∈ S} ≤ 2 * ((B:ℝ)*B)

theorem cover_exists (B : ℕ) : ∃ S : Finset (Place K), Cover B S := by
  let b : Fin B → K := fun i ↦ ((i.val+1 : ℕ):K)
  have hn (i) : b i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  obtain ⟨S,hi,hu,hc⟩ := PowerSum.exists_places hn
  refine ⟨S,hi,?_,hc.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  · intro w hw i h1 h2
    cases i with
    | zero => omega
    | succ i => exact hu _ hw ⟨i,by omega⟩
  · calc
      _ ≤ ∑ _i : Fin B, (B:ℝ) := sum_le_sum fun i _ ↦ by
        unfold b
        rw [absLogHeight₁_natCast]
        exact (Real.log_le_self (by positivity)).trans (Nat.cast_le.mpr i.isLt)
      _ = _ := by simp [nsmul_eq_mul]

theorem Cover.unit (h : Cover B S) (hw : w ∉ S) (hx : Box B x) (hn : x ≠ 0) :
    w.abs (x:K) = 1 := by
  have e : w.abs (x.num:K) = w.abs (x.num.natAbs:K) := by
    rw [Nat.cast_natAbs]
    rcases le_total 0 x.num with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.cast_neg,AbsoluteValue.map_neg]
  rw [Rat.cast_def,map_div₀,e,h.2.1 w hw _ (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hn)) hx.1,
    h.2.1 w hw _ x.pos hx.2,div_one]

theorem Cover.integral (h : Cover B S) (hw : w ∉ S) (hf : Series B f) (n : ℕ) :
    w.abs (f n : K) ≤ 1 := by
  classical
  have nonarch : IsNonarchimedean w.abs := by
    cases w with
    | infinite v => exact (hw (h.1 v)).elim
    | finite v => exact Place.isNonarchimedean_abs_finite v
  obtain ⟨ι,_,a,b,_,ha,hb,hp,e⟩ := hf
  rw [e, Rat.cast_sum]
  by_cases he : (univ : Finset ι).Nonempty
  · refine (nonarch.apply_sum_le_sup he).trans (sup'_le he _ fun i _ ↦ ?_)
    by_cases h0 : a i = 0
    · simp [h0]
    rw [Rat.cast_mul,Rat.cast_pow,map_mul,map_pow,h.unit hw (ha i) h0,
      h.unit hw (hb i) (hp i).ne',one_pow,one_mul]
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty,map_zero]
    norm_num

theorem Cover.integral_root (h : Cover B S) (hw : w ∉ S) (hf : Series B f)
    (hd : 0 < d) (he : f n = x^d) : w.abs (x:K) ≤ 1 := by
  have ht := h.integral hw hf n
  rw [he,Rat.cast_pow,map_pow] at ht
  exact le_of_pow_le_pow_left₀ hd.ne' zero_le_one (by rwa [one_pow])

end SparseRat.Power
