import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Params

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical
variable {K k l : ℕ}

lemma small_bound (hK : minK ≤ (K:ℝ)) (hlog : budget k ≤ Real.log ((K^2:ℕ):ℝ))
    (hq : QBlkProps K k) (hl : l ∈ Ico 1 (C2Blk*(k+1))) :
    uCutBlk k^2 * (32 * (6 * ∑ i, qBlk K k i)^l) /
      (tLinBlk k l 0 ^ 2 * (((K^2:ℕ):ℝ)^l)^((1:ℝ)/2)) ≤
      1 / (20*((C2Blk*(k+1):ℕ):ℝ)) := by
  have h := budget_cost hlog hl
  have ht := lin_pos k l 0
  have hl1 := (mem_Ico.mp hl).1
  have hc : (0:ℝ) < ((C2Blk*(k+1):ℕ):ℝ) := by exact_mod_cast (by have := mem_Ico.mp hl; omega : 0 < C2Blk*(k+1))
  set L := Real.log ((K^2:ℕ):ℝ)
  set kp := ((k+1:ℕ):ℝ)
  have hk := (aBox_bounds hK).hK_pos
  have hL : 1 ≤ L := by linarith [(aBox_bounds hK).hlogN]
  have hL0 : 0 < L := by linarith
  have hM := hq.hM_le
  rw [N_half] at hM
  have hq' : 6 * ∑ i, qBlk K k i ≤ 18 * kp * K / L := by
    rw [show 18*kp*K/L=18*(kp*K/L) by ring]
    linarith only [hq.hsum_all,hM]
  have hq0 : 0 ≤ ∑ i, qBlk K k i := sum_nonneg fun e _ => (hq.hq01 e).1
  have he : (((K^2:ℕ):ℝ)^l)^((1:ℝ)/2) = (K:ℝ)^l := by
    rw [N_power,←Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity)]
  rw [he]
  have hpow : (6 * ∑ i, qBlk K k i)^l ≤ (18 * kp)^l * (K:ℝ)^l / L := by
    refine (pow_le_pow_left₀ (by positivity) hq' l).trans ?_
    rw [div_pow,mul_pow _ (K:ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) hL0 (le_self_pow₀ hL (by omega))
  unfold smallCost at h
  calc _ ≤ uCutBlk k^2 * (32 * ((18 * kp)^l * (K:ℝ)^l / L)) /
          (tLinBlk k l 0^2 * (K:ℝ)^l) := by gcongr
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)] at h
      field_simp
      <;> linarith only [h]

lemma small_linear (hK : minK ≤ (K:ℝ)) (hlog : budget k ≤ Real.log ((K^2:ℕ):ℝ))
    (hq : QBlkProps K k) (hl : l ∈ Ico 1 (C2Blk*(k+1))) (c : Finset (BlkIdx K) → ℝ)
    (hc : ∀ J ∈ univ.powersetCard l, |c J| ≤ 1) :
    let N := ((K^2:ℕ):ℝ)
    probE (qBlk K k) (fun ω => if tLinBlk k l 0 ≤ |∑ J ∈ univ.powersetCard l,
      (N^(-(l:ℝ)/4)*c J) * ∏ i ∈ J, etaE (qBlk K k) i ω| then 1 else 0) ≤
      1 / (20*((C2Blk*(k+1):ℕ):ℝ)) := by
  intro N
  have hn : 0 < N := (aBox_bounds hK).hN_pos
  let S (w) := ∑ J ∈ univ.powersetCard l, c J * ∏ i ∈ J, etaE (qBlk K k) i w
  have hs : probE (qBlk K k) (fun w => (S w)^2) ≤ 32 * (6 * ∑ i, qBlk K k i)^l := by
    simpa [S,initial] using bern_prefix _ hq.hq01 l c hc (fun _ => 0) (fun _ => 0)
  have ht := lin_pos k l 0
  have h := probE_markov hq.hq01 (f:=fun w => S w ^ 2) (fun _ => sq_nonneg _)
    (by positivity : 0 < tLinBlk k l 0 ^ 2 * (N^l)^((1:ℝ)/2))
  refine le_trans (probE_mono hq.hq01 ?_) (h.trans (le_trans
    (div_le_div_of_nonneg_right ?_ (by positivity)) (small_bound hK hlog hq hl)))
  · intro w
    simp_rw [mul_assoc,←mul_sum]
    change (if tLinBlk k l 0 ≤ |N^(-(l:ℝ)/4)*S w| then (1:ℝ) else 0) ≤ _
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hn _)]
    by_cases hp : tLinBlk k l 0 ≤ N^(-(l:ℝ)/4)*|S w|
    · have he : N^(-(l:ℝ)/4) = (N^l)^(-(1:ℝ)/4) := by
        rw [←Real.rpow_natCast _ l,←Real.rpow_mul hn.le]; congr 1; ring
      rw [ite_eq_left hp]
      rw [he] at hp
      rw [ite_eq_left (thresh_sq (by positivity) le_rfl ht hp)]
    · rw [ite_eq_right hp]; split <;> norm_num
  · exact hs.trans (le_mul_of_one_le_left (by
      have h0 : 0 ≤ ∑ i, qBlk K k i := sum_nonneg fun e _ => (hq.hq01 e).1
      positivity) (one_le_pow₀ (uCutBlk_ge1 k)))
end Quarter
