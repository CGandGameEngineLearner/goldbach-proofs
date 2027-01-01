import Mathlib
import Conjectures.Oeis.KimberlingDigitApproximation.Greedy

/-! Finite digit approximants cannot improve on affine prediction in row order. -/
namespace DigitRank
noncomputable section
variable {u v w : Seq} {s : ℝ} {k : ℕ} {z : ℂ}

theorem Fit.plus_regular (hs : 0 < s) (hv : Regular k v) :
    Fit k s (u+v) ↔ Fit k s u := by
  constructor
  · intro h
    have hm := h.add ((hv.smul (-1)).fit hs)
    simpa only [neg_one_smul,add_neg_cancel_right] using hm
  · exact fun h => h.add (hv.fit hs)

theorem Fit.bounded (hs : 0 < s) (h : u-v ∈ uniform) : Fit k s u ↔ Fit k s v := by
  have e : v-u ∈ uniform := by simpa only [neg_sub] using uniform.neg_mem h
  exact ⟨fun h' => h'.tolerate (Lower.of_bounded hs e),
    fun h' => h'.tolerate (Lower.of_bounded hs h)⟩

theorem Fit.weight (hs : 0 < s) (z : ℂ) :
    Fit k s (z • u) ↔ z = 0 ∨ Fit k s u := by
  by_cases hz : z = 0
  · have h : Fit k s (0:Seq) := (Lower.of_bounded hs (uniform.zero_mem)).fit k
    simp [hz,h]
  · rw [or_iff_right hz]
    exact ⟨fun h => h.cancel hz,fun h => h.smul z⟩

end
end DigitRank

namespace RankTriples.Triple
noncomputable section
open DigitRank
variable {a b c : ℕ → ℕ} (S : Triple a b c) {k : ℕ} {s : ℝ}
include S

theorem middle_growth (h : Lower s (embed (err b))) :
    Lower s (embed (column 6 b)) := by
  have hb (n : ℕ) : b n ≤ 20*n+2 := by
    induction n with
    | zero => simp [S.hb]
    | succ n ih =>
      have := S.jump_bound n
      omega
  refine h.sample (L:=22) (by norm_num : (0:ℝ) ≤ 15) fun n hn => ⟨b n,by specialize hb n; omega,?_⟩
  rw [norm_embed,norm_embed]
  have hz : column 6 b n = err b (b n) + 15 := by rw [err,S.br_eval]; unfold column; omega
  rw [hz]
  push_cast
  simpa using abs_add_le (err b (b n):ℝ) 15

theorem middle_rate (hk : 2 ≤ k) (hs : 0 < s) :
    Fit k s (entries b) ↔ Lower s (embed (err b)) := by
  have h : embed (column 6 b) = (6:ℂ) • entries b + (fun n : ℕ => (-11:ℂ)*n+0) := by
    ext1 n
    simp [embed,column,entries]
    ring
  have hf : Fit k s (embed (column 6 b)) ↔ Fit k s (entries b) := by
    rw [h,Fit.plus_regular hs (Regular.affine _ _ _),Fit.weight hs,or_iff_right (by norm_num : (6:ℂ) ≠ 0)]
  rw [← hf]
  constructor
  · intro h'
    have H := S.columns (column 6 b) (Or.inr (Or.inl rfl))
    exact H.cover_lower (H.close S.controlled hk hs h')
  · intro h'
    exact (S.middle_growth h').fit k

theorem row_rate (hk : 2 ≤ k) (hs : 0 < s) (p q r : ℂ) :
    Fit k s (combine p q r a b c) ↔ 2*p+q+3*r = 0 ∨ Lower s (embed (err b)) := by
  have he : combine p q r a b c - (2*p+q+3*r) • entries b ∈ uniform := by
    rw [S.combine_lag,sub_right_comm,sub_self,zero_sub]
    exact uniform.neg_mem (uniform.smul_mem _ S.lag_uniform)
  rw [Fit.bounded hs he,Fit.weight hs,S.middle_rate hk hs]

end
end RankTriples.Triple

/-! The count space has two independent fluctuations even modulo
power-saving approximations in any positional base. -/
namespace DigitRank
noncomputable section
variable {g : IntSeq} {k D : ℕ} {s : ℝ}

theorem Control.mixture (h : Control g D) (hk : 2 ≤ k) (hs : 0 < s) (p q : ℂ) :
    Fit k s (p • embed g + q • half (embed g)) ↔
      (p = 0 ∧ q = 0) ∨ Lower s (embed g) := by
  have hr : 1 < (k:ℝ)^s := Real.one_lt_rpow (by exact_mod_cast (show 1 < k by omega)) hs
  have hm := (admissible k hr).add_mem
    ((admissible k hr).smul_mem p (h.admits k hr))
    ((admissible k hr).smul_mem q (h.half_admits k hr))
  constructor
  · intro hf
    apply or_iff_not_imp_right.mpr
    intro hn
    have h2 : 1 < (↑(2:ℕ):ℝ)^s := Real.one_lt_rpow (by norm_num) hs
    have hw := hf.reflect hk hs hm.1 (small.lower hk hm.2)
    have he : star (embed g) = embed g := by ext1; simp [embed]
    exact independent_half he h.1.localBound (h.admits 2 h2).2
      (fun hh => hn (small.lower (le_refl 2) hh)) (hw.small (le_refl 2))
  · rintro (⟨rfl,rfl⟩|hu)
    · rw [zero_smul,zero_smul,add_zero]
      exact (Lower.of_bounded hs (uniform.zero_mem)).fit k
    · have hh : Lower s (half (embed g)) := by
        refine hu.sample (L:=1) le_rfl fun n _ => ⟨n/2,by omega,?_⟩
        simp [half]
      exact ((hu.smul p).add (hh.smul q)).fit k

end
end DigitRank

namespace RankTriples.Triple
noncomputable section
open DigitRank
variable {a b c : ℕ → ℕ} (S : Triple a b c) {k : ℕ} {s : ℝ}
include S

theorem count_rate (hk : 2 ≤ k) (hs : 0 < s) (p q r : ℂ) :
    Fit k s (combine p q r (rank a) (rank b) (rank c)) ↔
      (p = q ∧ q = r) ∨ Lower s (embed (err b)) := by
  let A := combine p q r (rank a) (rank b) (rank c)
  have sum (n : ℕ) : (rank a n:ℂ) + rank b n + rank c n = n := by exact_mod_cast S.counts n
  let t := 3*p + 6*q + 2*r
  let v : Seq := (fun i : ℕ => t * i + 0) + (-11:ℂ) • A
  have hb : embed (err b) - embed (counted 6 b) ∈ uniform := by
    refine ⟨4,fun i => ?_⟩
    have h' : err b i - counted 6 b i = -4 := by unfold counted err; ring
    change ‖(err b i:ℂ) - counted 6 b i‖ ≤ _
    rw [← Int.cast_sub,h']
    norm_num
  have he : (q-r) • embed (err b) + (p-r) • half (embed (err b)) - v =
      (q-r) • (embed (err b) - embed (counted 6 b)) +
        (p-r) • (half (embed (err b)) - embed (counted 3 a)) := by
    ext1 i
    simp only [v,t,A,combine,embed,counted,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    push_cast
    linear_combination 11 * r * sum i
  have hu := uniform.add_mem (uniform.smul_mem (q-r) hb) (uniform.smul_mem (p-r) S.rank_defect)
  rw [← he] at hu
  have hv : Fit k s v ↔ Fit k s A := by
    unfold v
    rw [add_comm,Fit.plus_regular hs (Regular.affine _ _ _),Fit.weight hs,
      or_iff_right (by norm_num : (-11:ℂ) ≠ 0)]
  have hco : q-r = 0 ∧ p-r = 0 ↔ p = q ∧ q = r := by
    rw [sub_eq_zero,sub_eq_zero]
    exact ⟨fun h => ⟨h.2.trans h.1.symm,h.1⟩,fun h => ⟨h.2,h.1.trans h.2⟩⟩
  change Fit k s A ↔ _
  rw [← hv,← Fit.bounded hs hu,S.controlled.mixture hk hs,hco]

end
end RankTriples.Triple
