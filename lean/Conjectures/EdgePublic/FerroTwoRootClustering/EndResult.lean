import Conjectures.EdgePublic.FerroTwoRootClustering.EndLimit

noncomputable section
namespace FTOD.Two

open Filter Finset Root
open scoped Topology Classical

variable {β m ε δ : ℝ}

private lemma simultaneous {P : Z → ℕ → Prop} (S : Finset Z)
    (h : ∀ z ∈ S, ∃ n : ℕ, 0 < n ∧ ∀ᶠ r in atTop, n ∣ r+3 → P z r) :
    ∃ n : ℕ, 0 < n ∧ 2 ∣ n ∧ ∀ᶠ r in atTop, n ∣ r+3 → ∀ z ∈ S, P z r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨2, by decide, dvd_refl _, Eventually.of_forall fun _ _ _ hz =>
      (notMem_empty _ hz).elim⟩
  | @insert z S _ ih =>
    obtain ⟨n,hn,h₁⟩ := h z (mem_insert_self ..)
    obtain ⟨k,hk,h2,h₂⟩ := ih fun y hy => h y (mem_insert_of_mem hy)
    refine ⟨k*n,Nat.mul_pos hk hn,dvd_mul_of_dvd_left h2 _,?_⟩
    filter_upwards [h₁,h₂] with r hr hs hd w hw
    rcases mem_insert.mp hw with rfl|hw'
    · exact hr (dvd_trans (dvd_mul_left _ _) hd)
    exact hs (dvd_trans (dvd_mul_right _ _) hd) w hw'

private lemma separate {u p a : ℝ} (he : 0 < ε) (hme : |m| ≤ 1/2)
    (hδ : δ ≤ 1) (hδε : δ ≤ ε/8) (hu : |u-m| ≤ δ)
    (ha : |1/2 + (3/2)*p - a| ≤ δ) (hp : ε ≤ |3*p/4 - m^2|) :
    ε ≤ |a - (1/2 + 2*u^2)| := by
  have hd := (abs_nonneg _).trans hu
  have hs : |u+m| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
      (abs_le.mp hme).1,(abs_le.mp hme).2,hδ]
  have hsq : |u^2 - m^2| ≤ δ*2 := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul hs hu (abs_nonneg _) (by norm_num) |>.trans_eq (mul_comm _ _)
  by_contra! h
  apply not_lt.mpr hp
  rw [abs_lt]
  constructor <;> linarith only [he,hδε,(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_lt.mp h).1,(abs_lt.mp h).2,(abs_le.mp hsq).1,(abs_le.mp hsq).2,hd]

private lemma fin_bound (hb : 0 < β) (hg : Mag β m) (hL : Links β m)
    (hT : SquareTail β) (p : Z → ℝ)
    (hp : ∀ z, Tendsto (connection β z) atTop (𝓝 (p z))) (he : 0 < ε) :
    {z : Z | z ≠ 0 ∧ ε ≤ |3*p z/4 - m^2|}.Finite := by
  let δ := min 1 (ε/8)
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨t,ht,hpolar,hs⟩ := hL δ hd
  obtain ⟨C,_,hc⟩ := hT t ht
  have hm : |m| ≤ 1/2 := by rw [abs_of_nonneg (mag_range hb hg).1]; exact (mag_range hb hg).2
  by_contra hi
  have hinf : {z : Z | z ≠ 0 ∧ ε ≤ |3*p z/4 - m^2|}.Infinite := hi
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε^2)
  obtain ⟨S,hS,hcard⟩ := hinf.exists_subset_card_eq N
  let A := fun (r : ℕ) (x : X r) => |bond r β t x - (1/2 + 2 * (polar r β t)^2)|^2
  have hh (z : Z) (hz : z ∈ S) :
      ∃ n : ℕ, 0 < n ∧ ∀ᶠ r in atTop, n ∣ r+3 → ε^2 ≤ A r (md r z) := by
    obtain ⟨hz',hz''⟩ := hS hz
    obtain ⟨n,hn,_,hs'⟩ := hs z hz'
    refine ⟨n,hn,?_⟩
    filter_upwards [hs',hpolar] with r hr hu hdv
    have hm' := ((bond_limit hb hz' (hp z)).sub_const (bond r β t (md r z))).abs
    have hh := le_of_tendsto hm' (hr hdv)
    exact pow_le_pow_left₀ he.le (separate he hm (min_le_left _ _) (min_le_right _ _) hu hh hz'') _
  obtain ⟨n,hn,h2,hj⟩ := simultaneous (P:=fun z r => ε^2 ≤ A r (md r z)) S hh
  obtain ⟨r,⟨hr,hm'⟩,hdv⟩ := select_number hn (hj.and (md_distinct S))
  have hu : (N:ℝ)*ε^2 ≤ C := by
    calc
      _ = ∑ _z ∈ S, ε^2 := by rw [sum_const,hcard,nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, A r (md r z) := sum_le_sum (hr hdv)
      _ = ∑ y ∈ S.image (md r), A r y := (sum_image hm').symm
      _ ≤ ∑ y, A r y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ C := hc r (even_iff_two_dvd.mpr (dvd_trans h2 hdv))
  exact (not_lt.mpr hu) ((div_lt_iff₀ (sq_pos_of_pos he)).mp hN)

theorem final_step {β m : ℝ} (hb : 0 < β) (hg : Mag β m) (hL : Links β m)
    (hT : SquareTail β) :
    ∃ p : Z → ℝ, (∀ z, Tendsto (fun l => av l β
      (fun σ => if ∃ j : ℕ, (σ^j) 0 = md l z then 1 else 0)) atTop (𝓝 (p z))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z, R ≤ Real.sqrt (∑ i, (z i:ℝ)^2) →
        |3*p z/4-m^2| < ε := by
  choose p hp using connection_limit hb hL
  refine ⟨p,hp,fun ε he => ?_⟩
  let r := fun z : Z => Real.sqrt (∑ i, (z i:ℝ)^2)
  obtain ⟨C,hC⟩ := (((fin_bound hb hg hL hT p hp he).insert 0).image r).bddAbove
  refine ⟨C+1,fun z hz => ?_⟩
  by_contra! h
  have hu : r z ≤ C := hC ⟨z, by
    by_cases hz' : z = 0
    · exact .inl hz'
    exact .inr ⟨hz',h⟩,rfl⟩
  exact (not_le.mpr (lt_add_one C)) (hz.trans hu)

end FTOD.Two
