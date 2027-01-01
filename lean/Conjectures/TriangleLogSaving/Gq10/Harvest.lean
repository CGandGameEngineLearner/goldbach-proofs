import Conjectures.TriangleLogSaving.Gq10.Ratio
import Conjectures.TriangleLogSaving.Gq10.SelectAll
import Conjectures.TriangleLogSaving.Gq10.Table
import Conjectures.TriangleLogSaving.Gq10.Tags

-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Harvest, now selecting seven row groups simultaneously.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ
open Crown EngineD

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

private theorem fullRows {T : ℕ} {base : V} (ht : 1 ≤ T) (hb : ValidBase T base) (gate : (Var → ℕ) → Prop) :
    (grid Var T wheel).filter (wins gate (scale*T) univ chosen (valAt base)) =
    (grid Var T wheel).filter (fun z => gate z ∧ ∀ i, rowok T base i z) := by
  have aux := fun z => @table T base z ht hb gate
  generalize grid Var T wheel = W at aux ⊢
  apply filter_congr
  intro z hz
  simpa using aux z hz univ

private theorem shortRows {T : ℕ} {base : V} (ht : 1 ≤ T) (hb : ValidBase T base) (gate : (Var → ℕ) → Prop) (i : Fin 7) :
    (grid Var T wheel).filter (wins gate (scale*T) (univ \ towers i) (chosen \ towers i)
      (valAt base)) =
    (grid Var T wheel).filter (fun z => gate z ∧ ∀ j, j ≠ i → rowok T base j z) := by
  have eq (P : Finset K) : P \ towers i = P.filter fun k => groupOf k.1 ∈ univ.erase i := by
    ext k
    simp [towers]
  rw [eq,eq]
  have aux := fun z => @table T base z ht hb gate
  generalize grid Var T wheel = W at aux ⊢
  apply filter_congr
  intro z hz
  simpa using aux z hz (univ.erase i)

private lemma tollBound {T : ℕ} {base : V} (ht : 1 ≤ T) (hb : ValidBase T base) (i : Fin 7) :
    ∀ z ∈ grid Var T wheel,
      ((towers i).image (fun k => slope k (.base i) * valAt base k z)).card ≤ toll i := by
  have b := fun z => @bounds T wheel base z
  generalize grid Var T wheel = W at b ⊢
  intro z hz
  let v := sample base z
  have h : RangeData (scale*T) v := place ht hb (fun l => (b z hz l).1)
  rw [← (tally h i).1]
  refine (card_le_card (t := (gs v i).image (fun a => X v i+a)) ?_).trans card_image_le
  intro a ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
  have e := (mem_filter.mp hk).2
  refine mem_image.mpr ⟨loc v k,mem_image_of_mem _ hk,?_⟩
  rw [offsetEq v k e,towerSlope,ite_eq_left e]
  change _ = (if k.2 = 2 then (-1:ℤ) else 1) * test k v
  split <;> simp

theorem harvest : ∃ k : ℝ, 0 < k ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℕ in atTop,
    ∀ base : V, ValidBase T base → ∀ bad : ℕ → Prop,
    δ * (grid Var T wheel).card ≤ (((grid Var T wheel).filter (onTarget base bad)).card:ℝ) →
    ∃ z ∈ grid Var T wheel, onTarget base bad z ∧ (∀ i, rowok T base i z) ∧
     ∀ i, k * ((scale*T:ℕ):ℝ) ≤ ((pool T base z i).card:ℝ) * root (scale*T)^(charge i) := by
  obtain ⟨a,ha,h⟩ := ratio (I:=Var) (J:=K) scale wheel (by norm_num [scale]) wp
    (fun p hp h => dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨h,hp⟩))
  let d : ℝ := scale * (2*(wheel:ℝ))
  have hd : 0 < d := by
    have hw := wp
    have hs : 0 < scale := by norm_num [scale]
    unfold d
    positivity
  refine ⟨a/8/d, by positivity, ?_⟩
  intro δ hδ
  specialize h δ hδ
  have tr : Tendsto root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ts : Tendsto (fun T : ℕ => scale*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T (by norm_num [scale])) tendsto_id
  filter_upwards [h,eventually_ge_atTop wheel,(tr.comp ts).eventually_ge_atTop 1] with T hg ht hr base hav bad frac
  let gate := onTarget base bad
  have stab (i : Fin 7) : Stable gate (.base i) := stableOn base bad _ (by simp [H,S,vec])
  have ht1 : 1 ≤ T := wp.trans_le ht
  have hf : frame (scale*T) T univ (valAt base) := by
    unfold frame
    have b := fun z => @bounds T 1 base z
    generalize grid Var T 1 = W at b ⊢
    intro z hz k _
    exact space (place ht1 hav (fun i => (b z hz i).1)) k
  have b := fun z => @bounds T wheel base z
  have hh (i : Fin 7) := hg univ chosen (towers i) (valAt base) slope early gate frac
    (affine _) (subset_univ _) (subset_univ _) (by simp [K]) (directions base bad) hf .line
    (stableOn base bad .line (by rfl))
    (fun k _ => along k)
    (by
      generalize grid Var T wheel = W at b ⊢
      intro z hz j _
      exact (hav.2 (sample base z) (fun n => (b z hz n).2)).1 j)
    (toll i) ((cheap i).1.trans (by decide)) (.base i) (stab i) (tollBound ht1 hav i) (by
      intro j hj
      rw [towerSlope, ite_eq_left (mem_filter.mp hj).2]
      split <;> simp) (by
      intro j hj
      rw [towerSlope, ite_eq_right (by simpa [towers] using (mem_sdiff.mp hj).2)])
  have hp := (hh 0).1
  rw [fullRows ht1 hav gate] at hp
  have hdif (i : Fin 7) := (hh i).2
  have sel := selectAll Var.base (by intro i j h; cases h; rfl) (rowok T base) charge a ha
    (root (scale*T)) hr gate stab hp (fun z _ i j hj y _ => others T base z i j hj y) (by
      intro i
      specialize hdif i
      rw [(cheap i).2,fullRows ht1 hav gate,shortRows ht1 hav gate] at hdif
      exact hdif)
  have hs := fun z => @poolsize T base z ht1 hav
  generalize grid Var T wheel = W at hs sel ⊢
  obtain ⟨z,hz,hgate,hok,hpools⟩ := sel
  refine ⟨z,hz,hgate,hok,fun i => ?_⟩
  rw [hs z hz]
  have hl := (cells_size T wheel wp ht).2.2
  have hk : ((scale*T:ℕ):ℝ) ≤ d * (cells T wheel).card := by
    unfold d
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ a/8/d)) ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
  exact hpools i

end DenseQ
