import Conjectures.TriangleLogSaving.Gl06.Grow
import Conjectures.TriangleLogSaving.Gl06.Table
import Conjectures.TriangleLogSaving.Gl06.Many
import Conjectures.TriangleLogSaving.Gl06.BanExtra

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown

theorem wp : 0 < wheel :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primesLE hp).pos

theorem growAll : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    c*(grid Var T wheel).card ≤
      (((grid Var T wheel).filter (fun z => ∀ j, rowok T j z)).card:ℝ) * root (scale*T) ^ 140 := by
  obtain ⟨c,hc,h⟩ := grow (I:=Var) (J:=K) scale wheel (by norm_num [scale]) wp
    (fun p hp h => dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨h,hp⟩))
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with T hg ht hw
  have hs : chosen ⊆ (univ : Finset K) := subset_univ _
  have h0 := fun z => @place T 1 ht z
  have hF : frame (scale*T) T univ (valAt (model T)) := by
    unfold frame
    generalize grid Var T 1 = W at h0 ⊢
    exact fun z hz k _ => space (h0 z hz) k
  have hf : frame (scale*T) T univ (valAt (model T)) :=
    hF
  have ia := fun z => @initial T ht hw z
  have ta := fun z => @table T z ht
  generalize grid Var T wheel = W at hg ia ta ⊢
  have e := hg univ chosen (valAt (model T)) slope (affine _) hs chosenCount
    (by simp [K]) directions hf .line (fun k _ => along k)
    (fun z hz => ⟨tags _, fun j _ => (ia z hz).1 j⟩)
  refine le_trans e (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro z hz
  obtain ⟨hz,hw'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,ta z hz hw'⟩

def factor : ℝ := scale * (2*(wheel:ℝ))

theorem factor1 : 1 ≤ factor := by
  have a : 1 ≤ (wheel:ℝ) := by exact_mod_cast wp
  unfold factor
  norm_num [scale]
  linarith

theorem rootInf : Tendsto root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem atScale : Tendsto (fun T : ℕ => scale*T) atTop atTop :=
  tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T (by norm_num [scale])) tendsto_id

theorem harvest : ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    ∃ z ∈ grid Var T wheel, (∀ i, rowok T i z) ∧
      ((scale*T:ℕ):ℝ) ≤ factor * (pool T z 0).card *
        (root (scale*T)^21*root (scale*T)^(1/4:ℝ)) := by
  obtain ⟨c,hc,h⟩ := growAll
  have b := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp
    (rootInf.comp atScale)).eventually (eventually_ge_atTop (factor^6/c))
  filter_upwards [h,b,eventually_ge_atTop wheel,rootInf.comp atScale |>.eventually
    (eventually_ge_atTop 1),atScale.eventually thinRows] with T hg hb ht hr he hw
  let N := scale*T
  change 1 ≤ root N at hr
  have ht1 := wp.trans_le ht
  obtain ⟨hv,_,hl⟩ := cells_size T wheel wp ht
  have hk : (N:ℝ) ≤ factor * (cells T wheel).card := by
    unfold factor N
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  have hv2 := fun z => @poolsize T z ht1
  have hv3 := fun z => @place T wheel ht1 z
  have hv4 := fun z => @play T z ht1 hw
  have hm := many Var.base (by intro i j h; cases h; rfl) hv (rowok T) c hc
    (root N) hr factor factor1 (by rw [mul_comm];exact (div_le_iff₀ hc).mp hb) (hg hw)
  generalize grid Var T wheel = W at hv2 hv3 hv4 hm ⊢
  have h2 : ∀ z ∈ W, ∀ (i : Fin 6), i ≠ 0 →
      (((cells T wheel).filter (fun y => rowok T i (repl (.base i) z y))).card:ℝ) * root N^(charge i) ≤
       factor * (cells T wheel).card * root N^(1/32:ℝ) := by
    intro z hz i _
    rw [← hv2 z hz]
    let v := sample (model T) z
    obtain ⟨a,d,e,l⟩ := fees (hv3 z hz) i
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by linarith) _))
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr l) (by positivity)) ?_
    apply he (fs v i) (gs v i) (pool T z i) a (d.trans (by decide)) (fun a ha => (e a ha).trans (by omega))
    intro x hx
    obtain ⟨m,_,q,_⟩ := hv4 z hz i x hx
    exact ⟨by omega,m⟩
  obtain ⟨z,hz,h1,h3⟩ := hm (fun z _ i j h y _ => others T z i j h y) h2
  refine ⟨z,hz,h1,?_⟩
  rw [hv2 z hz,mul_assoc]
  exact hk.trans (mul_le_mul_of_nonneg_left h3 (by linarith [factor1]))

end SpanG
