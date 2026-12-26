import Conjectures.TriangleLogSaving.Am15.Z20Remote
import Conjectures.TriangleLogSaving.Am15.Z18AimLip

section PartAllMean
noncomputable section
namespace Many
open Osc Finset
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ} {a j : ℤ}

namespace Hall
lemma one_group (h : Hall S b T l) (ha : a ∈ tiers) :
    Mom (law K) 2 (fun x => ∑ i ∈ S.group b T (halfStep l) a, S.alignMean i T l x)
      (b.w 1150000) := by
  by_cases hh : a = 100000
  · subst a
    refine b.rows (by decide) (h.size_group ha _) (j := -1799960) ?_ (by decide)
    intro i hi
    have he := common_level (group_common hi)
    exact (h.bench (group_mem hi)).align_good (h.step (group_mem hi)) h.large h.freq
      h.low h.cap he.1 he.2
  have hx := (tiers_iff.mp ha).1
  refine b.rows (by decide) (h.size_group ha _) (j := a-1259950) ?_
    (by unfold tierSize;split <;> omega)
  intro i hi
  have he := common_level (group_common hi)
  exact (h.bench (group_mem hi)).align_rest (h.step (group_mem hi)) h.large h.freq
    h.low h.cap (by omega) he.1 he.2

lemma grouped_mean (h : Hall S b T l) :
    Mom (law K) 2 (fun x => ∑ i ∈ common S S b T (halfStep l) 2280000, S.alignMean i T l x)
      (b.w 1150001) := by
  have hm := b.rows (by decide : 1 ≤ 2) (tier_count h.fund.toRich)
    (fun _ ha => h.one_group ha) (k := 1150001) le_rfl
  exact hm.eq_ae (Filter.Eventually.of_forall fun x => group_sum S b T (halfStep l)
    (fun i => S.alignMean i T l x))

lemma all_mean (h : Hall S b T l) :
    Mom (law K) 2 (S.meanTotal T l (indices T)) (b.w 1160000) := by
  have hx := b.rows (by decide : 1 ≤ 2) (h.discard_pair (halfStep l))
    (fun _ hi => h.tiny_mean hi) (k := 1150000) (by decide)
  have hh := (hx.add h.grouped_mean).weak (b.add (k := 1160000) (by decide) (by decide))
  simp only [sum_sdiff (common_sub S S b T (halfStep l) 2280000)] at hh
  exact (hh.eq_ae h.align_eq).halve

lemma lose_cell (h : Hall S b T l) (hj : j ∈ indices T \ S.keep b T) :
    Mom (law K) 2 (S.cellWave T l j) (b.w (-500000)) :=
  (h.bench (mem_sdiff.mp hj).1).omit (h.tiny hj) h.large h.freq

lemma kept_mean (h : Hall S b T l) :
    Mom (law K) 2 (S.meanTotal T l (S.keep b T)) (b.w 1170000) := by
  have hx := b.rows (by decide : 1 ≤ 2) h.discard (f := S.cellMean T l)
    (fun j hj => (h.lose_cell hj).reduce _) (k := 1150000) (by decide)
  have hy := (h.all_mean.sub hx).weak (b.add (k := 1170000) (by decide) (by decide))
  unfold Spec.meanTotal at *
  simp only [sum_sdiff_eq_sub (keep_sub S b T),sub_sub_cancel] at hy
  exact hy
end Hall
end Many
end
end PartAllMean

section PartIpSum
noncomputable section
namespace Many
open Osc
open MeasureTheory Finset
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l A : ℝ} {s : Finset ℤ}

lemma Hall.corr_eq (h : Hall S b T l) :
    S.corrSum b T l =
      avgSq (S.waveTotal T l (S.keep b T)) - avgSq (S.meanTotal T l (S.keep b T)) := by
  have hw := avgSq_sum (s := S.keep b T) (fun _ hj => h.wave (keep_mem hj))
  have hm := avgSq_sum (s := S.keep b T) (fun _ hj => h.mean (keep_mem hj))
  unfold Spec.waveTotal Spec.meanTotal
  rw [hw,hm]
  simp only [Spec.corrSum,Spec.entry,Spec.correlation,corr,sum_sub_distrib]
  rfl
end Many
end
end PartIpSum

section PartTotalCost
noncomputable section
namespace Many
open Osc
open Finset
open PrimeRows (X)
variable {K : ℕ} {S U : Spec K} {b : Base} {T l : ℝ}

namespace Hall
lemma keep_ip (h : Hall S b T l) :
    ‖avgSq (S.waveTotal T l (S.keep b T)) - S.corrSum b T l‖ ≤ b.w 2340000 := by
  rw [h.corr_eq,sub_sub_cancel]
  exact h.kept_mean.avgSq.trans ((b.pow _ 2).trans_le (b.le (by decide)))

lemma kept_wave (h : Hall S b T l) :
    Mom (law K) 2 (S.waveTotal T l (S.keep b T)) (b.w 1201000) := by
  refine (h.waves (keep_sub S b T)).avgSq_make (b.nn _) ?_
  rw [b.pow]
  exact (norm_le_norm_sub_add _ _).trans (b.add_le h.keep_ip h.corr_size (by decide) (by decide))

lemma lose (h : Hall S b T l) :
    Mom (law K) 2 (fun x => S.waveTotal T l (indices T) x -
      S.waveTotal T l (S.keep b T) x) (b.w 1150000) := by
  have hx := b.rows (by decide : 1 ≤ 2) h.discard
    (fun j hj => h.lose_cell hj) (k := 1150000) (by decide)
  simpa only [Spec.waveTotal,sum_sdiff_eq_sub (keep_sub S b T)] using hx

lemma full_wave (h : Hall S b T l) :
    Mom (law K) 2 (S.waveTotal T l (indices T)) (b.w 1201001) :=
  (h.kept_wave.via_diff h.lose).weak (b.add le_rfl (by decide))

lemma full_cost (h : Hall S b T l) :
    ‖avgSq (S.waveTotal T l (indices T)) - S.corrSum b T l‖ ≤ b.w 2370000 := by
  have h₀ := h.full_wave.ip_diff h.full_wave h.kept_wave h.kept_wave h.lose h.lose
  rw [b.prod,b.prod] at h₀
  have he := h₀.trans (b.add (k := 2360000) (by decide) (by decide))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (avgSq (S.waveTotal T l (S.keep b T))) _).trans
    (b.add_le he h.keep_ip (by decide) (by decide))

lemma full_diff (h : Hall S b T l) (hu : Hall U b T l) :
    ‖avgSq (S.waveTotal T l (indices T)) - avgSq (U.waveTotal T l (indices T))‖ ≤
      b.w 2399500 :=
  b.thru h.full_cost (h.corr_diff hu) hu.full_cost (by decide) (by decide) (by decide)
end Hall
end Many
end
end PartTotalCost

section PartScore
noncomputable section
namespace Many
open Osc
open Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S U : Spec K} {b : Base} {T l : ℝ}

def Spec.bill (S : Spec K) (T l : ℝ) :=
  score (S.waveTotal T l (indices T)) (S.diagTotal T l (indices T))

lemma Hall.bill_int (h : Hall S b T l) : Integrable (S.bill T l) (law K) :=
  score_int h.full_wave (h.diags (Subset.refl _))

lemma Hall.bill_diff (h : Hall S b T l) (hu : Hall U b T l) :
    |(∫ x, S.bill T l x ∂law K) - ∫ x, U.bill T l x ∂law K| ≤ b.w 2399600 := by
  unfold Spec.bill
  rw [score_ev h.full_wave (h.diags (Subset.refl _)),
    score_ev hu.full_wave (hu.diags (Subset.refl _)),← Complex.sub_re,sub_sub_sub_comm]
  exact (Complex.abs_re_le_norm _).trans
    (b.lift_sub (h.full_diff hu) (h.diag_diff hu) (by decide) (by decide))
end Many
end
end PartScore

section PartVenue
noncomputable section
namespace Many
open Osc Finset MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ} {j : ℤ}

lemma Hall.venue (h : Hall S b T l) :
    Venue S.bright T l (b.w 3) := by
  refine ⟨h.large,h.freq,h.slab_finite,fun _ hj => (h.bench hj).cell.pack,
    fun _ hj => (h.bench hj).cell.table,fun _ hj => ?_⟩
  exact ⟨b.w 2,b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) le_rfl,(h.bench hj).count⟩

lemma Cell.raw_pack {u : ℝ} (h : Cell S u) : Pack (tile u 4) S.unheld :=
  (mobile S.g S.d).pack S.hg h.big (tile_comp _ _) fun _ hz => (h.close _ hz).zone
lemma Cell.raw_table {u : ℝ} (h : Cell S u) : Table (tile u 4) S.unheld :=
  (mobile S.g S.d).table S.hg S.g.logpos (tile_comp _ _) fun _ hz => (h.close _ hz).inner

lemma Hall.raw_count (h : Hall S b T l) (hj : j ∈ indices T) :
    Mom (law K) 4 (tally (tile j 4) S.unheld (cover j)) (b.w 2) := by
  have hc := (h.bench hj).cell
  have ht := cover_test j
  have hh := hc.raw_table.rooted (ht.sub.trans interior_subset)
  have hm := hc.raw_pack.rooted_meas (unit_gain ht.one) ht hh
  apply Mom.mixed ((axes S.g.Q K).image (ix K)) hm
  intro x
  refine ((h.rehold x).bench hj).count.eq_ae (Eventually.of_forall fun y => ?_)
  exact (S.rehold_tally x y _ _).symm

lemma Hall.free_venue (h : Hall S b T l) : Venue S.unheld T l (b.w 3) := by
  refine ⟨h.large,h.freq,?_,fun _ hj => (h.bench hj).cell.raw_pack,
    fun _ hj => (h.bench hj).cell.raw_table,fun _ hj => ?_⟩
  · intro x
    rw [Spec.unheld,Scheme.zeros_eq]
    exact (mobile S.g S.d).scene_finite S.hg x S.g.logpos (slab_comp _ _) fun _ hz => h.inside hz
  exact ⟨b.w 2,b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) le_rfl,h.raw_count hj⟩
end Many
end
end PartVenue

section PartScreenScore
noncomputable section
namespace Many
open Osc
open Finset MeasureTheory
open PrimeRows (X)
open scoped Classical
variable {K : ℕ} {S U : Spec K} {b : Base} {T l a c A : ℝ}
    {F : X K → ℂ → ℂ}

lemma Hall.raw_int (h : Hall S b T l) (a c : ℝ) :
    Integrable (chargeAt S.unheld T l a c) (law K) :=
  h.free_venue.charge_int a c

lemma Hall.charge_bound (h : Hall S b T l) (a c : ℝ) :
    |∫ x, chargeAt S.bright T l a c x ∂law K| ≤ b.w 4800020 := by
  have hx : seats T (b.w 3) ≤ b.w 2400005 :=
    b.sum_bound h.count (fun _ _ => le_rfl) le_rfl
  exact score_bound ((h.venue.window a c).weak hx) ((h.venue.square a c).weak hx)

lemma Hall.charge_eq (h : Hall S b T l) (he : Clear T l a c) :
    chargeAt S.bright T l a c = S.bill T l := by
  funext x
  unfold chargeAt Spec.bill score
  rw [h.venue.clear_eq he,h.venue.clear_eq he,h.wave_eq,h.diag_eq]

lemma Hall.charge_diff (h : Hall S b T l) (hu : Hall U b T l)
    (he : Clear T l a c) :
    |(∫ x, chargeAt S.bright T l a c x ∂law K) -
      ∫ x, chargeAt U.bright T l a c x ∂law K| ≤ b.w 2399600 := by
  rw [h.charge_eq he,hu.charge_eq he]
  exact h.bill_diff hu

lemma Hall.charge_crude (h : Hall S b T l) (hu : Hall U b T l) (a c : ℝ) :
    |(∫ x, chargeAt S.bright T l a c x ∂law K) -
      ∫ x, chargeAt U.bright T l a c x ∂law K| ≤ b.w 4800021 :=
  (abs_sub ..).trans (b.add_le (h.charge_bound a c) (hu.charge_bound a c) le_rfl le_rfl)
end Many
end
end PartScreenScore

section PartRelease
noncomputable section
namespace Many
open Osc
open MeasureTheory Finset Filter
open PrimeRows (X coord)
variable {K : ℕ} {S U : Spec K} {b : Base} {a c T l C : ℝ}

lemma unlock (s t : Finset ℕ) {F G : X K → ℝ} (hf : Integrable F (law K)) (hg : Integrable G (law K))
    (hb : ∀ x : X K,
      |(∫ y, F (renew s x y) ∂law K) - ∫ y, G (renew t x y) ∂law K| ≤ C) :
    |(∫ x, F x ∂law K) - ∫ x, G x ∂law K| ≤ C := by
  have hi : Integrable (fun x => ∫ y, F (renew s x y) ∂law K) (law K) :=
    ((renew_mp s).integrable_comp_of_integrable hf).integral_prod_left
  have hj : Integrable (fun x => ∫ y, G (renew t x y) ∂law K) (law K) :=
    ((renew_mp t).integrable_comp_of_integrable hg).integral_prod_left
  rw [show (∫ x, F x ∂law K) = ∫ x, ∫ y, F (renew s x y) ∂law K ∂law K from choose_int _ hf,
    show (∫ x, G x ∂law K) = ∫ x, ∫ y, G (renew t x y) ∂law K ∂law K from choose_int _ hg,
    ← integral_sub hi hj,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall ?_)).trans
  · simp
  exact fun x => (Real.norm_eq_abs _).trans_le (hb x)

lemma Hall.released (h : Hall S b T l) (hu : Hall U b T l)
    (hb : ∀ x : X K, |(∫ y, chargeAt (S.rehold x).bright T l a c y ∂law K) -
      ∫ y, chargeAt (U.rehold x).bright T l a c y ∂law K| ≤ C) :
    |(∫ x, chargeAt S.unheld T l a c x ∂law K) -
      ∫ x, chargeAt U.unheld T l a c x ∂law K| ≤ C := by
  refine unlock (axes S.g.Q K) (axes U.g.Q K) (h.raw_int _ _) (hu.raw_int _ _) ?_
  intro x
  simp_rw [S.rehold_charge,U.rehold_charge]
  exact hb x

lemma Hall.raw_diff (h : Hall S b T l) (hu : Hall U b T l) (he : Clear T l a c) :
    |(∫ x, chargeAt S.unheld T l a c x ∂law K) -
      ∫ x, chargeAt U.unheld T l a c x ∂law K| ≤ b.w 2399600 :=
  h.released hu fun x => (h.rehold x).charge_diff (hu.rehold x) he

lemma Hall.raw_crude (h : Hall S b T l) (hu : Hall U b T l) (a c : ℝ) :
    |(∫ x, chargeAt S.unheld T l a c x ∂law K) -
      ∫ x, chargeAt U.unheld T l a c x ∂law K| ≤ b.w 4800021 :=
  h.released hu fun x => (h.rehold x).charge_crude (hu.rehold x) a c
end Many
end
end PartRelease

section PartChamber
noncomputable section
namespace Many
open Osc
open Complex Finset
variable {K : ℕ} {t E L : ℝ} {S : Spec K} {b : Base} {j : ℕ} {z : ℂ}

structure Chamber (g : Grid K) (b : Base) : Prop extends Ready g b where
  fund : Fund b
  reserve : Reserve g b
  rem : ∀ z, Close K z → ∀ k, ‖small K (Real.log K) z k‖ ≤ b.w (-5000000000000)
  vast : b.w 1000000000000000 ≤ K

lemma aperture (p : Pane K t E L) (ha : Chamber S.g b) (hc : S.c ∈ Set.Icc t (t+E))
    (hf : L/Real.log K ≤ b.w 3000000) :
    Hall S b (E/K*Real.log K) (L/Real.log K) := by
  have hr : Armed S b := ⟨ha.toReady,ha.rem⟩
  have ht := mul_le_mul_of_nonneg_right p.dy p.hp.le
  have hl : b.w 2300000 ≤ E/K*Real.log K :=
    (b.le (show 2300000 ≤ 2400000 by decide)).trans
      (ha.log.ge.trans (le_mul_of_one_le_left p.hp.le (by linarith [p.dx])))
  refine ⟨hr,ha.fund,ha.reserve,hl,ht,p.view.freq,hf,?_⟩
  intro i hi u hu
  have hs (w : ℂ) (hw : w ∈ tile (i+u) 4) : Site K S.c w := by
    refine p.site hc ?_ hw.2
    have hw' := hw.1
    have hx : |w.re| ≤ |w.re-(i+u)|+|(i:ℝ)+u| := by
      simpa only [sub_add_cancel] using abs_add_le (w.re-(i+u)) (i+u)
    linarith [indices_bound hi,abs_add_le (i:ℝ) u,p.log]
  exact ⟨⟨⟨p.large,p.log,fun w hw => (hs w hw).touch⟩⟩,hs,hr,ha.fund,ha.reserve⟩

def setup (g : Grid K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) (t E : ℝ) (u : Tune) (j : ℕ) : Spec K :=
  ⟨g,G,hg,peak t (E/K) j,u⟩

lemma open_window {g : Grid K} {G : ℂ → ℂ} (p : Pane K t E L) (ha : Chamber g b)
    (hg : Rsv.IsLogGamma G) (hf : L/Real.log K ≤ b.w 3000000) (hj : j < K) (u : Tune) :
    Hall (Many.setup g hg t E u j) b (E/K*Real.log K) (L/Real.log K) :=
  aperture p ha (p.peak_inside hj) hf
end Many
end
end PartChamber

section PartRescale
noncomputable section
namespace Many
open Osc MeasureTheory Finset
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ}
lemma Hall.orig_finite (h : Hall S b T l) (x : X K) :
    (zeros (slab T l) (S.orig x)).Finite :=
  (mobile S.g S.d).scene_finite S.hg x S.g.logpos (slab_comp _ _) (fun _ hz => h.inside hz)

lemma Hall.uncast (h : Hall S b T l) (f : ℂ → ℂ) (x : X K) :
    tally (slab T l) S.unheld f x = tally (slab T l) S.orig f x := by
  rw [tally,tally,Spec.unheld,Scheme.zeros_eq]
  have e := h.orig_finite x
  unfold Spec.orig at e ⊢
  rw [finsum_mem_eq_finite_toFinset_sum _ e,finsum_mem_eq_finite_toFinset_sum _ e]
  refine sum_congr rfl fun z hz => ?_
  have hu := h.inside (e.mem_toFinset.mp hz).1
  rw [Scheme.order_eq _ S.hg x hu]

lemma Hall.cast_charge (h : Hall S b T l) (a c : ℝ) (x : X K) :
    chargeAt S.unheld T l a c x = chargeAt S.orig T l a c x := by
  simp only [chargeAt,score,h.uncast]
end Many
end
end PartRescale

section PartWindowLaw
noncomputable section
namespace Many
open Osc
open MeasureTheory Finset
open PrimeRows (X)
variable {G : ℂ → ℂ} {K : ℕ} {t E L : ℝ} {b : Base} {g : Grid K} {j : ℕ}

def windowAt (G : ℂ → ℂ) (K Q : ℕ) (t E L : ℝ) (u : Tune) (j : ℕ) (x : X K) :=
  oneWindow t E (E/K) L (peak t (E/K) j) (rnd G K Q (lifted x u) x)

def obsAt (G : ℂ → ℂ) (K Q : ℕ) (t E L : ℝ) (u : Tune) (x : X K) :=
  ∑ j ∈ range K, windowAt G K Q t E L u j x

def deltaAt (G : ℂ → ℂ) (K Q : ℕ) (t E L : ℝ) (u v : Tune) (j : ℕ) :=
  (∫ x, windowAt G K Q t E L u j x ∂law K) - ∫ x, windowAt G K Q t E L v j x ∂law K

structure WindowLaw (G : ℂ → ℂ) (K Q : ℕ) (t E L : ℝ) (b : Base) : Prop where
  integ : ∀ j < K, ∀ u, Integrable (windowAt G K Q t E L u j) (law K)
  crude : ∀ j < K, ∀ u v, |deltaAt G K Q t E L u v j| ≤ b.w 4800021
  good : ∀ j, 1 ≤ j → j+2 ≤ K → ∀ u v, |deltaAt G K Q t E L u v j| ≤ b.w 2399600

lemma single_window (p : Pane K t E L) (ha : Chamber g b)
    (hg : Rsv.IsLogGamma G) (hf : L/Real.log K ≤ b.w 3000000) (hj : j < K) (u : Tune) :
    windowAt G K g.Q t E L u j = chargeAt (Many.setup g hg t E u j).unheld
      (E/K*Real.log K) (L/Real.log K) (slopeAt (Real.log K) E)
      (shiftAt t E (peak t (E/K) j)) := by
  funext x
  have hw := open_window p ha hg hf hj u
  rw [hw.cast_charge]
  exact p.view.one_charge (p.finite hg _) x rfl (hw.orig_finite x)

lemma window_law (p : Pane K t E L) (ha : Chamber g b)
    (hg : Rsv.IsLogGamma G) (hf : L/Real.log K ≤ b.w 3000000) :
    WindowLaw G K g.Q t E L b := by
  constructor
  · intro j hj u
    rw [single_window p ha hg hf hj]
    exact (open_window p ha hg hf hj u).raw_int _ _
  · intro j hj u v
    rw [deltaAt,single_window p ha hg hf hj,single_window p ha hg hf hj]
    exact (open_window p ha hg hf hj u).raw_crude (open_window p ha hg hf hj v) _ _
  intro j hj hk u v
  have hj' : j < K := by omega
  rw [deltaAt,single_window p ha hg hf hj',single_window p ha hg hf hj']
  exact (open_window p ha hg hf hj' u).raw_diff (open_window p ha hg hf hj' v) (p.clear hj hk)
end Many
end
end PartWindowLaw

section PartWhole
noncomputable section
namespace Many
open Osc
open MeasureTheory Finset
variable {G : ℂ → ℂ} {K Q : ℕ} {t E L : ℝ} {b : Base} {g : Grid K}

namespace WindowLaw
lemma obs_int (hw : WindowLaw G K Q t E L b) (u : Tune) :
    Integrable (obsAt G K Q t E L u) (law K) :=
  integrable_finsetSum _ fun j hj => hw.integ j (mem_range.mp hj) u

lemma obs_avg (hw : WindowLaw G K Q t E L b) (u : Tune) :
    (∫ x, obsAt G K Q t E L u x ∂law K) =
      ∑ j ∈ range K, ∫ x, windowAt G K Q t E L u j x ∂law K :=
  integral_finsetSum _ fun j hj => hw.integ j (mem_range.mp hj) u

lemma obs_diff (hw : WindowLaw G K Q t E L b) (hk : 1 ≤ K) (u v : Tune) :
    |(∫ x, obsAt G K Q t E L u x ∂law K) - ∫ x, obsAt G K Q t E L v x ∂law K| ≤
      K*b.w 2399600 + b.w 4800022 := by
  let s : Finset ℕ := {0,K-1}
  have hs : s ⊆ range K := by
    intro i hi
    simp only [s,mem_insert,mem_singleton] at hi
    rw [mem_range];omega
  have hc : (s.card:ℝ) ≤ b.w 1 := by
    apply le_trans _ b.w2
    exact_mod_cast (show s.card ≤ 2 from card_le_two)
  rw [hw.obs_avg,hw.obs_avg,← sum_sub_distrib]
  change |∑ j ∈ range K, deltaAt G K Q t E L u v j| ≤ _
  rw [← sum_sdiff hs,← Real.norm_eq_abs]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le ..).trans
    apply (sum_le_card_nsmul _ _ (b.w 2399600) ?_).trans
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((card_le_card sdiff_subset).trans_eq (card_range K))) (b.nn _)
    intro j hj
    simp only [mem_sdiff,mem_range,s,mem_insert,mem_singleton] at hj
    rw [Real.norm_eq_abs]
    exact hw.good j (by omega) (by omega) u v
  exact b.sum_norm hc (j := 4800021)
    (fun j hj => (Real.norm_eq_abs _).trans_le (hw.crude j (mem_range.mp (hs hj)) u v)) le_rfl

lemma total (hw : WindowLaw G K g.Q t E L b) (ha : Chamber g b) (u v : Tune) :
    |(∫ x, obsAt G K g.Q t E L u x ∂law K) - ∫ x, obsAt G K g.Q t E L v x ∂law K| ≤
      K*b.w 2399601 := by
  have hk : 1 ≤ (K:ℝ) := (b.ge (by decide)).trans ha.vast
  have hs : b.w 4800022 ≤ K*b.w 2399600 :=
    (b.le (by decide)).trans (ha.vast.trans
      (le_mul_of_one_le_right (by positivity) (b.ge (by decide))))
  apply (hw.obs_diff (by exact_mod_cast hk) u v).trans
  apply le_trans (add_le_add le_rfl hs)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (b.add le_rfl le_rfl) (by positivity)
end WindowLaw
end Many
end
end PartWhole
