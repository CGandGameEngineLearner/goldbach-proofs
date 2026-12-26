import Conjectures.TriangleLogSaving.Oz05.OGGroup
import Conjectures.TriangleLogSaving.Oz05.OGCalc

namespace OZG
open Finset RowZ0.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem old_codes : ∀ i ∈ O, code i = PairErasure.code i := by decide +kernel

theorem old_row {i : ℕ} (hi : i < 181) : row i = PairErasure.row i := by
  unfold row
  rw [old_codes i (mem_range.mpr hi)]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem repair_row : ∀ k ∈ range 42, row (181+k) = OW02.w k := by decide +kernel

noncomputable def sig (b : ℕ) (d : ℕ → ℝ) (i : ℕ) :=
  if i < 183 then lin d (label b i) else 0

theorem old_sig {i : ℕ} (hi : i < 181) (b : ℕ) (d : ℕ → ℝ) :
    sig b d i = PairErasure.lin d i := by
  rw [sig,ite_eq_left (by omega : i < 183),label,ite_eq_left hi,lin,old_row hi]
  rfl

theorem inv_cast (x i : ℕ) : (inverse x i : ℝ) = PairErasure.Rank.coeff x i := by
  simp [inverse,PairErasure.Rank.coeff]

def vanishes (d : ℕ → ℝ) (t : ℕ) :=
  if t < 171 then d t = 0 else lin d (181+(t-171)) = 0

theorem extra_sum (b : ℕ) {d : ℕ → ℝ} {t : ℕ} (ht : t < 213) (hz : vanishes d t) :
    ∑ i ∈ range 184, sig b d i * (extra t i : ℝ) = 0 := by
  have sub := range_mono (show 181 ≤ 184 by decide)
  rw [← sum_subset sub (show ∀ i ∈ range 184, i ∉ range 181 → sig b d i * (extra t i : ℝ) = 0 from
    fun i _ hi => by simp [extra,mt mem_range.mpr hi])]
  unfold vanishes at hz
  by_cases a : t < 171
  · rw [ite_eq_left a] at hz
    have eq := PairErasure.Rank.recover d (x := t) (mem_range.mpr (by omega : t < 181))
    rw [ite_eq_left (show t ∈ PairErasure.D from mem_range.mpr a),hz,mul_zero] at eq
    refine Eq.trans ?_ eq
    apply sum_congr rfl
    intro i hi
    rw [old_sig (mem_range.mp hi),extra,ite_eq_left (mem_range.mp hi),ite_eq_left a,inv_cast,mul_comm]
  · rw [ite_eq_right a] at hz
    have ha : t-171 < 42 := by omega
    have hz' : PairErasure.obs (OW02.w (t-171)) d = 0 := by
      rw [← repair_row _ (mem_range.mpr ha)]
      exact hz
    refine Eq.trans ?_ (OW03.orth_fastR ha hz')
    apply sum_congr rfl
    intro i hi
    rw [old_sig (mem_range.mp hi),extra,ite_eq_left (mem_range.mp hi),ite_eq_right a,mul_comm]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
private theorem extra_bound : ∀ t ∈ range 213, ∀ i ∈ range 184, |extra t i| ≤ (2:ℤ)^32 := by
  decide +kernel

theorem lift_packed {b t : ℕ} (hb : b ∈ range 3) (ht : t < 213) :
    Packed (liftCol b t) (liftPack b t) := by
  have pk := base_packed hb
  constructor
  · intro i hi k
    have h := scalar _ (smallV _ hb i (mem_range.mpr hi)) (0:Fin 5)
    have a := extra_bound t (mem_range.mpr ht) i (mem_range.mpr hi)
    fin_cases k
    · change |(base b i).get 0 + extra t i| ≤ (2:ℤ)^34
      exact (abs_add_le _ _).trans ((add_le_add h a).trans (by norm_num))
    · exact pk.bound i hi 1
    · exact pk.bound i hi 2
    · exact pk.bound i hi 3
    · exact pk.bound i hi 4
  · intro k
    fin_cases k
    · change (totalV b).get 0 + acc (extra t) 184 =
        ∑ i ∈ range 184, ((base b i).get 0 + extra t i) * (2:ℤ)^(192*i)
      simp only [pk.fields,acc_eq,add_mul,sum_add_distrib]
    · exact pk.fields 1
    · exact pk.fields 2
    · exact pk.fields 3
    · exact pk.fields 4

theorem lift_faithful {b t : ℕ} {d : ℕ → ℝ}
    (hf : faithful (base b) (sig b d)) (ht : t < 213) (hz : vanishes d t) :
    faithful (liftCol b t) (sig b d) := by
  intro k
  fin_cases k
  · change ∑ i ∈ range 184, sig b d i * (((base b i).get 0 + extra t i : ℤ) : ℝ) = 0
    simp only [Int.cast_add,mul_add,sum_add_distrib,extra_sum b ht hz,add_zero]
    exact hf 0
  · exact hf 1
  · exact hf 2
  · exact hf 3
  · exact hf 4

end OZG
