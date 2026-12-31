import Conjectures.TriangleLogSaving.Gq05.Ratio
import Conjectures.TriangleLogSaving.Gq05.SelectAll
import Conjectures.TriangleLogSaving.Gq05.Table

-- Adapted from our private GL06 Harvest, now selecting seven row groups simultaneously.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace VertexQ
open Crown EngineQ

theorem wp : 0 < wheel :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primesLE hp).pos

private theorem towerSlope (i : Fin 7) (k : K) :
    slope k (.base i) = if groupOf k.1 = i then (if k.2 = 2 then -1 else 1) else 0 := by
  have hx (j : Fin 10) : extra (vec (.base i)) j = 0 := by
    fin_cases j <;> simp [extra,D,vec]
  have hy (j : Fin 10) : tag (vec (.base i)) j = 0 := by
    fin_cases j <;> simp [tag,S,H,D,vec]
  have hz : H (vec (.base i)) = 0 := by simp [H,vec]
  simp only [slope,test,row,hx,hy,hz]
  simp only [X,vec]
  split_ifs <;> simp_all <;> omega

private theorem fullRows {T : ℕ} (ht : 1 ≤ T) :
    (grid Var T wheel).filter (wins (scale*T) univ chosen (valAt (model T))) =
    (grid Var T wheel).filter (fun z => ∀ i, rowok T i z) := by
  have aux := fun z => @table T z ht
  generalize grid Var T wheel = W at aux ⊢
  apply filter_congr
  intro z hz
  simpa using aux z hz univ

private theorem shortRows {T : ℕ} (ht : 1 ≤ T) (i : Fin 7) :
    (grid Var T wheel).filter (wins (scale*T) (univ \ towers i) (chosen \ towers i)
      (valAt (model T))) =
    (grid Var T wheel).filter (fun z => ∀ j, j ≠ i → rowok T j z) := by
  have eq (P : Finset K) : P \ towers i = P.filter fun k => groupOf k.1 ∈ univ.erase i := by
    ext k
    simp [towers]
  rw [eq,eq]
  have aux := fun z => @table T z ht
  generalize grid Var T wheel = W at aux ⊢
  apply filter_congr
  intro z hz
  simpa using aux z hz (univ.erase i)

theorem harvest : ∃ k : ℝ, 0 < k ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    ∃ z ∈ grid Var T wheel, (∀ i, rowok T i z) ∧
     ∀ i, k * ((scale*T:ℕ):ℝ) ≤ ((pool T z i).card:ℝ) * root (scale*T)^(charge i) := by
  obtain ⟨a,ha,h⟩ := ratio (I:=Var) (J:=K) scale wheel (by norm_num [scale]) wp
    (fun p hp h => dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨h,hp⟩))
  let d : ℝ := scale * (2*(wheel:ℝ))
  have hd : 0 < d := by
    have hw := wp
    have hs : 0 < scale := by norm_num [scale]
    unfold d
    positivity
  refine ⟨a/8/d, by positivity, ?_⟩
  have tr : Tendsto root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ts : Tendsto (fun T : ℕ => scale*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T (by norm_num [scale])) tendsto_id
  filter_upwards [h,eventually_ge_atTop wheel,(tr.comp ts).eventually_ge_atTop 1] with T hg ht hr hw
  have ht1 : 1 ≤ T := wp.trans_le ht
  have hf : frame (scale*T) T univ (valAt (model T)) := by
    unfold frame
    have b := fun z => @bounds T 1 (model T) z
    generalize grid Var T 1 = W at b ⊢
    intro z hz k _
    exact space (place ht1 (fun i => (b z hz i).1)) k
  have b := fun z => @bounds T wheel (model T) z
  have hh (i : Fin 7) := hg univ chosen (towers i) (valAt (model T)) slope early
    (affine _) (subset_univ _) (subset_univ _) (by simp [K]) directions hf .line
    (fun k _ => along k)
    (by
      generalize grid Var T wheel = W at b ⊢
      intro z hz j _
      exact (initial hw (v := sample (model T) z) (fun n => (b z hz n).2)).1 j)
    (.base i) (by
      intro j hj
      rw [towerSlope, ite_eq_left (mem_filter.mp hj).2]
      split <;> simp) (by
      intro j hj
      rw [towerSlope, ite_eq_right (by simpa [towers] using (mem_sdiff.mp hj).2)])
  have hp := (hh 0).1
  rw [fullRows ht1] at hp
  have hdif (i : Fin 7) := (hh i).2
  have sel := selectAll Var.base (by intro i j h; cases h; rfl) (rowok T) charge a ha
    (root (scale*T)) hr hp (fun z _ i j hj y _ => others T z i j hj y) (by
      intro i
      specialize hdif i
      rw [fee,fullRows ht1,shortRows ht1] at hdif
      exact hdif)
  have hs := fun z => @poolsize T z ht1
  generalize grid Var T wheel = W at hs sel ⊢
  obtain ⟨z,hz,hok,hpools⟩ := sel
  refine ⟨z,hz,hok,fun i => ?_⟩
  rw [hs z hz]
  have hl := (cells_size T wheel wp ht).2.2
  have hk : ((scale*T:ℕ):ℝ) ≤ d * (cells T wheel).card := by
    unfold d
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ a/8/d)) ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
  exact hpools i

end VertexQ
