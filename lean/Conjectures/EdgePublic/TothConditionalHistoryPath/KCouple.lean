import Conjectures.EdgePublic.TothConditionalHistoryPath.KPath
import Conjectures.EdgePublic.TothConditionalHistoryPath.KDist
import Conjectures.EdgePublic.TothConditionalHistoryPath.RawPath

namespace Path765
open RefreshPath Finset
open TothMixing (d1 KN PN G)
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
noncomputable section

lemma pn_vanish {k : ℕ} (π : G k) : van k (PN k π) := by
  intro i hi
  have h : (TothMixing.cycMultiset π).card ≤ k := by
    rw [TothMixing.cycMultiset_eq_cycles_map, Multiset.card_map]
    exact card_image_le.trans (by simp)
  unfold PN TothMixing.multisetToY
  rw [List.getD_eq_default]
  · simp
  · simpa using h.trans hi

lemma read_eq {k : ℕ} (hk : 0 < k) (a : ℝ) (π : G k) :
    readK k a π = scl a (PN k π) := by
  funext i
  rw [readK,scl,Usha411.stickSorted hk]
  rfl

lemma rp_kn {k : ℕ} (hk : 0 < k) {u q : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) {F : List Y → ℝ} (hf : observable F)
    (n : ℕ) (w : List Y) (π : G k) :
    |recPath k u q F n w π - rp u q F n w (PN k π)| ≤ 3*((n:ℝ)+1)^2/k := by
  induction n generalizing w π with
  | zero =>
    change |F (w ++ [readK k u π])-F (w ++ [scl u (PN k π)])| ≤ _
    rw [read_eq hk,sub_self,abs_zero]
    positivity
  | succ n ih =>
    rw [rec_succ,rp,read_eq hk,Nat.cast_succ]
    let v := w ++ [scl u (PN k π)]
    have hL : Lips (3*((n:ℝ)+1)) (rp u q F n v) := by
      intro x y hx hy
      exact (rp_lip hu hu' hq hq' hf n v x y hx hy).trans
        (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (d_nn _ _))
    have hh : K_op k (recPath k u q F n v) π = KN (recPath k u q F n v) π := by
      simp only [K_op,KN,one_div]
    rw [hh]
    exact Usha411.prefixApprox hk hq hq' (by positivity : 0 ≤ (n:ℝ)+1)
      (rp_bound hq hq' hf n v) hL (ih v) π

lemma tiny {k : ℕ} (hk : 0 < k) {x : Y} (hx : State x) {i : ℕ} (hi : k ≤ i) :
    x i ≤ 1/(k:ℝ) := by
  rw [le_div_iff₀' (Nat.cast_pos.mpr hk)]
  calc (k:ℝ) * x i = ∑ _j ∈ range k, x i := by simp
    _ ≤ ∑ j ∈ range k, x j := sum_le_sum fun j hj =>
      hx.1 ((mem_range.mp hj).le.trans hi)
    _ ≤ _ := sum_bound hx.2.1 hx.2.2 _

lemma match_coord {x y : Y} {a u E : ℝ} {k m N : ℕ} (hk : 0 < k)
    (hm : k ≤ m) (hN : m ≤ N) (hx : State x) (hy : State y) (hv : van m y)
    (hE : 1/(k:ℝ) ≤ E) (hD : preD N x (scl a y) ≤ E) (i : ℕ) :
    |x i - scl u y i| ≤ E + |a-u| := by
  have h : |x i - a * y i| ≤ E := by
    by_cases h : i < N
    · exact (single_le_sum (f:=fun j => |x j - scl a y j|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr h)).trans hD
    · rw [hv i (by omega),mul_zero,sub_zero,abs_of_nonneg (hx.2.1 i)]
      exact (tiny hk hx (by omega)).trans hE
  refine (abs_sub_le _ (a * y i) _).trans (add_le_add h ?_)
  rw [scl,← sub_mul,abs_mul,abs_of_nonneg (hy.2.1 i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (RefreshPath.unit (state_mem hy) i)

set_option maxHeartbeats 600000 in
lemma ir_diff {k : ℕ} (hk : 0 < k) {a p u q E : ℝ}
    (ha : 1/8 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {F : List Y → ℝ} (hf : observable F) (hE : 1/(k:ℝ) ≤ E)
    (n : ℕ) {m : ℕ} (hm : k ≤ m) {x y : Y} (hx : State x) (hy : State y) (hv : van m y)
    (hD : preD (m+2*n) x (scl a y) ≤ E)
    {v w : List Y} (hw : Seen (E+|a-u|) v w) :
    |ip a p F n v x - rp u q F n w y| ≤ E+|a-u|+n*(32*E+2*|p-q|) := by
  have ha0 : 0 < a := by linarith
  have he0 : 0 ≤ E := (by positivity : (0:ℝ) ≤ 1/k).trans hE
  induction n generalizing m x y v w with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact (hw.push (x:=x) (y:=scl u y) (match_coord hk hm (by omega) hx hy hv hE hD)).test
      (by positivity) hf
  | succ n ih =>
    have hpush := hw.push (x:=x) (y:=scl u y) (match_coord hk hm (by omega) hx hy hv hE hD)
    have hpz := prob_state ha0 ha' hx
    have hpq : d1 (prob a x) y ≤ 16*E := by
      have h1 := prob_small ha0 ha' hx hy hv
      have h2 := (preD_mono (show m ≤ m+2*(n+1) by omega) x (scl a y)).trans hD
      linarith only [h1,h2,mul_le_mul_of_nonneg_right ha (d_nn (prob a x) y)]
    have hm' : k ≤ m+1 := by omega
    have h0 := ih hm' hx hy (fun i hi => hv i (by omega))
      ((preD_mono (by omega : m+1+2*n ≤ m+2*(n+1)) _ _).trans hD) hpush
    rw [ip_step,rp,op,kernel_eq,kernel_mix ha0 ha' hx _ (ip_bound ha0.le ha' hp hp' hf _ _)]
    refine (mix_gap hpz hy hx hy hp hp' (ip_bound ha0.le ha' hp hp' hf _ _)
      (rp_bound hq hq' hf _ _) h0 ?_).trans ?_
    · intro i j hi _
      refine pay_gap hx hy (by positivity : 0 ≤ 1+2*16*(n:ℝ)) (by positivity : 0 ≤ 1+2*1*(n:ℝ))
        (ip_lip ha ha' hp hp' hf n _) (rp_lip hu hu' hq hq' hf n _) i j ?_ ?_
      · intro t ht
        obtain ⟨hz,hw',hv',h⟩ := d_cut ha0 hx hy hv (show m+1 ≤ m+1+2*n by omega) i ht
        rw [show m+1+2*n+1 = m+2*(n+1) by omega] at h
        exact ih hm' hz hw' hv' (h.trans hD) hpush
      · intro hij
        obtain ⟨hz,hw',hv',h⟩ := d_join ha0 hx hy hv (show m+1 ≤ m+1+2*n by omega)
          (show i < m from lt_of_not_ge (fun h => hi (hv i h))) hij
        rw [show m+1+2*n+1 = m+2*(n+1) by omega] at h
        exact ih hm' hz hw' hv' (h.trans hD) hpush
    · rw [Nat.cast_succ]
      linarith only [hpq]

end
end Path765
