import Conjectures.TriangleLogSaving.Gr05.Slice
import Conjectures.TriangleLogSaving.Gr05.Gain

/- Applying the progression sieve from Slice, based on Gc07 (tiphereth-a),
   Gf05 (kamyururi) and BinaryShiftShortMixedEnergy. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown
open SiftGU

def tips (N n u v : ℕ) : Finset ℤ :=
  let U := (u:ℤ)-4*N
  let V := (v:ℤ)-4*N
  {U,-U,V,-V,U-n,V-n}

def form (N n u v : ℕ) : Finset ℤ := insert 0 (tips N n u v)
def W (N n u v : ℕ) : ℝ := (cost (discr (form N n u v)))^7

theorem seven {N n u v : ℕ} (hN : 0 < N) (hn : n ∈ targ N) (hu : u ∈ off N)
    (hv : v ∈ off N) (g : good N u v) : (tips N n u v).card = 6 ∧ 0 ∉ tips N n u v := by
  simp only [targ, off, mem_Icc, good] at hn hu hv g
  simp only [tips]
  constructor
  · repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
    rfl
  · simp only [mem_insert, mem_singleton]
    omega

theorem armed {N n u v z : ℕ} (hn : n ∈ targ N) (hz : z ∈ rows N n u v) :
    ∀ a ∈ tips N n u v, 4*N ≤ ((z:ℤ)+a).natAbs ∧ ((z:ℤ)+a).natAbs.Prime := by
  simp only [rows, mem_filter, cent, arm, area, targ, mem_Icc] at hn hz
  obtain ⟨hc,⟨ha,hb,pa,pb,pc⟩,⟨hd,he,pd,pe,pf⟩,_⟩ := hz
  have hpos := pa.pos
  intro a h
  simp only [tips, mem_insert, mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · convert And.intro (show 4*N ≤ hi N z u by omega) pa using 2 <;> unfold hi <;> omega
  · convert And.intro (show 4*N ≤ lo N z u by omega) pb using 2 <;> unfold lo at hb ⊢ <;> omega
  · convert And.intro (show 4*N ≤ hi N z v by omega) pd using 2 <;> unfold hi <;> omega
  · convert And.intro (show 4*N ≤ lo N z v by omega) pe using 2 <;> unfold lo at he ⊢ <;> omega
  · convert And.intro (show 4*N ≤ n-hi N z u by omega) pc using 2 <;> unfold hi at ha ⊢ <;> omega
  · convert And.intro (show 4*N ≤ n-hi N z v by omega) pf using 2 <;> unfold hi at hd ⊢ <;> omega

private lemma modelCut {N : ℕ} (hl : 32 ≤ log N) (hN : 0 < N) : Y N < N := by
  have h : 0 < (N:ℝ) := by positivity
  apply Nat.floor_lt (Real.exp_pos _).le |>.mpr
  rw [← Real.log_lt_log_iff (exp_pos _) h, Real.log_exp, Real.log_mul (by norm_num) h.ne']
  apply Real.sqrt_lt' (by linarith) |>.mpr
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 23)]

theorem model : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → cost q ≤ 2 → ∀ᶠ N : ℕ in atTop,
    ∀ n ∈ targ N, ∀ u ∈ off N, ∀ v ∈ off N, good N u v → ∀ r : ℕ,
    (((rows N n u v).filter (fun z => z % q = r % q)).card:ℝ)*q*(level N)^6*root N ≤ C*N*W N n u v ∧
    (((score N n u v).filter (fun z => z % q = r % q)).card:ℝ)*q*(level N)^7 ≤ C*N*W N n u v := by
  obtain ⟨C,hC,hs⟩ := slice
  refine ⟨C,hC,?_⟩
  intro q hq hcost
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs q hq hcost, lim.eventually_ge_atTop 32, eventually_ge_atTop 1]
    with N hS hl hN
  intro n hn u hu v hv g r
  obtain ⟨h6,h0⟩ := seven hN hn hu hv g
  have h7 : (form N n u v).card = 7 := by rw [form,card_insert_of_notMem h0,h6]
  have hy := modelCut hl hN
  have H (z) (hz : z ∈ rows N n u v) :
      z ≤ 16*N ∧ avoids (form N n u v) (Y N) z := by
    obtain ⟨hc,_,_,hclean⟩ := mem_filter.mp hz
    have ⟨_,hbound⟩ := mem_Icc.mp hc
    refine ⟨by omega, ?_⟩
    intro a ha p hp
    rcases mem_insert.mp ha with rfl|ha
    · rw [add_zero, Int.natCast_dvd_natCast]
      exact hclean p hp
    · obtain ⟨h,pr⟩ := armed hn hz a ha
      exact DualSieve319.strong_excl (n:=4*N) ⟨pr, by omega⟩ (by omega) hp
  constructor
  · have ht := hS _ (tips N n u v) 6 h7 (subset_insert _ _) h6 (by decide) (by decide)
      ((rows N n u v).filter (fun z => z % q = r % q)) r
    simp only [show 7-6 = 1 by decide, pow_one] at ht
    apply ht
    intro z hz
    obtain ⟨hz,hr⟩ := mem_filter.mp hz
    refine ⟨(H z hz).1,hr,(H z hz).2,?_⟩
    intro a ha
    obtain ⟨h,pr⟩ := armed hn hz a ha
    exact ⟨by omega,pr⟩
  · have ht := hS _ _ 7 h7 (Subset.refl _) h7 (by decide) (by decide)
      ((score N n u v).filter (fun z => z % q = r % q)) r
    simp only [Nat.sub_self, pow_zero, mul_one] at ht
    apply ht
    intro z hz
    obtain ⟨hz,hr⟩ := mem_filter.mp hz
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    refine ⟨(H z hz).1,hr,(H z hz).2,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · have hc := (mem_Icc.mp (mem_filter.mp hz).1).1
      rw [add_zero, Int.natAbs_natCast]
      exact ⟨by omega,hp⟩
    · obtain ⟨h,pr⟩ := armed hn hz a ha
      exact ⟨by omega,pr⟩

end Crown
