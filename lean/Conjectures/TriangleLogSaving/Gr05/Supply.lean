import Conjectures.TriangleLogSaving.Gr05.Find
import Conjectures.TriangleLogSaving.Gr05.Thin
import Conjectures.TriangleLogSaving.Gr05.Shape

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem retainCount {s t : ℕ} {c N w : ℝ}
    (hw : 0 ≤ w) (hc : c*N ≤ s*w) (he : w ≤ c/52*N) (h : s ≤ 26*(t+1)) :
    c/52*N ≤ t*w := by
  have hh : (s:ℝ) ≤ 26*((t:ℝ)+1) := by exact_mod_cast h
  linarith only [he,hc.trans (mul_le_mul_of_nonneg_right hh hw)]

private theorem detoursBound (N u v : ℕ) : (detours N u v).card ≤ 5 := by
  unfold detours
  dsimp only
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  exact le_of_eq (card_singleton _)

theorem supply (a : ℝ) (ha : 0 < a) :
   ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ, ∀ᶠ N : ℕ in atTop, Uniform N → a * root N ≤ cash N → a * (N:ℝ) ≤ (∑ z ∈ cent N, rough N z) * root N →
   ∃ n ∈ targ N, ∃ u ∈ off N, ∃ v ∈ off N, good N u v ∧ ∃ p : ℕ, p ≤ Q ∧ p.Prime ∧ Odd p ∧ ∃ r : ZMod p, r ≠ 0 ∧
     ∃ b : ℕ, (b:ZMod p) = -r ∧ ∃ C : Finset ℕ, (∀ z ∈ C, (z:ZMod p) = r) ∧
       insert b C ⊆ safeRows N n u v ∧ spaced (insert b C) (detours N u v) ∧
       c*N ≤ (C.card:ℝ)*(level N)^6*root N ∧
       c*N ≤ ((C.filter Nat.Prime).card:ℝ)*(level N)^7 := by
  obtain ⟨c,hc,Q,hf⟩ := find a ha
  refine ⟨c/52,by positivity,Q,?_⟩
  have ht := ((isLittleO_log_rpow_rpow_atTop (7:ℕ) (by norm_num : (0:ℝ)<1)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show 0 < c/52 by positivity)
  have lim : Tendsto level atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hf,ht,lim.eventually_ge_atTop 1] with N hfind hE hL
  intro hU hcash hrough
  obtain ⟨n,hn,u,hu,v,hv,g,p,hp,hpr,ho,r,hr,h1,h2,b,hb,hb'⟩ := hfind hU hcash hrough
  let S := (safeRows N n u v).filter fun (z : ℕ) => (z:ZMod p) = r
  let T := (safeScore N n u v).filter fun (z : ℕ) => (z:ZMod p) = r
  have hsub : T ⊆ S := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hz).1,hs⟩,he⟩
  have hne : b ∉ S := by
    intro hm
    have he : -r = r := hb'.symm.trans (mem_filter.mp hm).2
    let : Fact p.Prime := ⟨hpr⟩
    have hzero : (2:ZMod p)*r = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp he
    have hh : ((2:ℕ):ZMod p) = 0 := by
      push_cast
      exact (mul_eq_zero.mp hzero).resolve_right hr
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    have := hpr.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  obtain ⟨C,hcs,hsp,hc1,hc2⟩ :=
    thin (detours N u v) (detoursBound N u v) S T b hsub hne
  have hl : 0 < level N := by linarith
  change ‖(level N)^((7:ℕ):ℝ)‖ ≤ c/52*‖(N:ℝ)^(1:ℝ)‖ at hE
  rw [rpow_natCast,rpow_one,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hE
  refine ⟨n,hn,u,hu,v,hv,g,p,hp,hpr,ho,r,hr,b,hb',C,
    fun z hz => (mem_filter.mp (hcs hz)).2,
    insert_subset hb (hcs.trans (filter_subset _ _)),hsp,?_,?_⟩
  · have hr' : root N ≤ level N := (sqrt_le_iff).mpr ⟨hl.le,by nlinarith⟩
    have hr0 : 0 ≤ root N := sqrt_nonneg _
    rw [pow_succ] at hE
    rw [mul_assoc] at h1 ⊢
    exact retainCount (by positivity) h1
      ((mul_le_mul_of_nonneg_left hr' (by positivity)).trans hE) hc1
  · have hCT : C ∩ T ⊆ C.filter Nat.Prime := by
      intro z hz
      obtain ⟨hz,htz⟩ := mem_inter.mp hz
      exact mem_filter.mpr ⟨hz,(mem_filter.mp (mem_filter.mp (mem_filter.mp htz).1).1).2⟩
    exact retainCount (by positivity) h2 hE
      (hc2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (card_le_card hCT))))

end Crown
