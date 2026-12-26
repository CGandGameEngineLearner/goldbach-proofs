import Conjectures.TriangleLogSaving.Br01.Z44WindowRead
import Conjectures.TriangleLogSaving.Br01.Z38Piece
import Conjectures.TriangleLogSaving.Br01.Z31Assemble

section PartTotalCost
noncomputable section
namespace Osc
open Finset
open PrimeRows (X)
variable {K : ℕ} {S U : Spec K} {b : Base} {T l : ℝ}

namespace Hall
lemma keep_ip (h : Hall S b T l) :
    ‖avgSq (S.waveTotal T l (S.keep b T)) - S.corrSum b T l‖ ≤ b.w 2240000 := by
  rw [h.corr_eq,sub_sub_cancel]
  exact h.kept_mean.avgSq.trans ((b.pow _ 2).trans_le (b.le (by decide)))

lemma kept_wave (h : Hall S b T l) :
    Mom (law K) 2 (S.waveTotal T l (S.keep b T)) (b.w 1201000) := by
  refine (h.waves (keep_sub S b T)).avgSq_make (b.nn _) ?_
  rw [b.pow]
  exact (norm_le_norm_sub_add _ _).trans (b.add_le h.keep_ip h.corr_size (by decide) (by decide))

lemma lose (h : Hall S b T l) :
    Mom (law K) 2 (fun x => S.waveTotal T l (indices T) x -
      S.waveTotal T l (S.keep b T) x) (b.w 1100005) := by
  have hx := b.rows (by decide : 1 ≤ 2) h.discard
    (fun j hj => (h.wave (mem_sdiff.mp hj).1).short) (k := 1100005) le_rfl
  simpa only [Spec.waveTotal,sum_sdiff_eq_sub (keep_sub S b T)] using hx

lemma full_wave (h : Hall S b T l) :
    Mom (law K) 2 (S.waveTotal T l (indices T)) (b.w 1201001) :=
  (h.kept_wave.via_diff h.lose).weak (b.add le_rfl (by decide))

lemma full_cost (h : Hall S b T l) :
    ‖avgSq (S.waveTotal T l (indices T)) - S.corrSum b T l‖ ≤ b.w 2350000 := by
  have h₀ := h.full_wave.ip_diff h.full_wave h.kept_wave h.kept_wave h.lose h.lose
  rw [b.prod,b.prod] at h₀
  have he := h₀.trans (b.add (k := 2310000) (by decide) (by decide))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (avgSq (S.waveTotal T l (S.keep b T))) _).trans
    (b.add_le he h.keep_ip (by decide) (by decide))

lemma full_diff (h : Hall S b T l) (hu : Hall U b T l) :
    ‖avgSq (S.waveTotal T l (indices T)) - avgSq (U.waveTotal T l (indices T))‖ ≤
      b.w 2399500 :=
  b.thru h.full_cost (h.corr_diff hu) hu.full_cost (by decide) (by decide) (by decide)
end Hall
end Osc
end
end PartTotalCost

section PartScore
noncomputable section
namespace Osc
open Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S U : Spec K} {b : Base} {T l : ℝ}

def score (F G : X K → ℂ) (x : X K) := ‖F x‖^2 - (G x).re
def Spec.bill (S : Spec K) (T l : ℝ) :=
  score (S.waveTotal T l (indices T)) (S.diagTotal T l (indices T))

variable {F G : X K → ℂ} {A B : ℝ}
lemma score_int (hf : Mom (law K) 2 F A) (hg : Mom (law K) 4 G B) :
    Integrable (score F G) (law K) :=
  hf.power_int.sub hg.int.re

lemma score_ev (hf : Mom (law K) 2 F A) (hg : Mom (law K) 4 G B) :
    (∫ x, score F G x ∂law K) = (avgSq F - ev G).re := by
  unfold score
  rw [integral_sub hf.power_int (show Integrable (fun x => (G x).re) _ from hg.int.re),
    avgSq_eq,Complex.sub_re,Complex.ofReal_re,ev]
  exact congrArg ((∫ x, ‖F x‖^2 ∂law K) - ·) (integral_re hg.int)

lemma score_bound (hf : Mom (law K) 4 F (b.w 2400005))
    (hg : Mom (law K) 4 G (b.w 2400005)) :
    |∫ x, score F G x ∂law K| ≤ b.w 4800020 := by
  rw [score_ev hf.short hg]
  apply (Complex.abs_re_le_norm _).trans
  exact b.lift_sub (hf.short.avgSq.trans_eq (b.pow _ 2)) hg.mean (by decide) (by decide)

lemma Hall.bill_int (h : Hall S b T l) : Integrable (S.bill T l) (law K) :=
  score_int h.full_wave (h.diags (Subset.refl _))

lemma Hall.bill_diff (h : Hall S b T l) (hu : Hall U b T l) :
    |(∫ x, S.bill T l x ∂law K) - ∫ x, U.bill T l x ∂law K| ≤ b.w 2399600 := by
  unfold Spec.bill
  rw [score_ev h.full_wave (h.diags (Subset.refl _)),
    score_ev hu.full_wave (hu.diags (Subset.refl _)),← Complex.sub_re,sub_sub_sub_comm]
  exact (Complex.abs_re_le_norm _).trans
    (b.lift_sub (h.full_diff hu) (h.diag_diff hu) (by decide) (by decide))
end Osc
end
end PartScore

section PartScreen
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

def screen (a c : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  if |a*z.re+c| < 1 then f z else 0
def miss (a c : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  f z * (1-track reCLM a c z)^n

lemma bell_positive {x : ℝ} (h : |x| < 1) : 0 < bell x := by
  rw [bell_raw h.le]
  apply pow_pos
  apply Real.cos_pos_of_mem_Ioo
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  exact ⟨by linarith [mul_lt_mul_of_pos_left ha Real.pi_pos],
    by linarith [mul_lt_mul_of_pos_left hb Real.pi_pos]⟩

lemma screen_limit (a c : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    Tendsto (fun n : ℕ => f z - miss a c n f z) atTop (𝓝 (screen a c f z)) := by
  unfold screen miss track
  simp only [reCLM_apply]
  split_ifs with h
  · have hn : ‖(1:ℂ) - (bell (a*z.re+c):ℂ)‖ < 1 := by
      rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (bell_le _))]
      linarith [bell_positive h]
    simpa only [mul_zero,sub_zero] using
      (tendsto_const_nhds (x := f z)).sub
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).const_mul (f z))
  simp [bell_off (le_of_not_gt h)]

lemma screen_dom (a c : ℝ) (f : ℂ → ℂ) (z : ℂ) : ‖screen a c f z‖ ≤ ‖f z‖ := by
  unfold screen;split <;> simp

lemma screen_mul (a c : ℝ) (f g : ℂ → ℂ) (z : ℂ) :
    screen a c (fun w => f w*g w) z = f z * screen a c g z := by
  unfold screen;split <;> simp
end Osc
end
end PartScreen

section PartScreenMeas
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
variable {ι : Type} [Fintype ι] {D : Set ℂ} {F : (ι → ℝ) → ℂ → ℂ}
    {f : ℂ → ℂ} {A : ℝ}

lemma Pack.mild_meas (h : Pack D F) (h' : Table D F) (hf : Mild f A)
    (hs : tsupport f ⊆ interior D) :
    AEStronglyMeasurable (tally D F f) (cube ι) := by
  have ht := (hf.weak (le_max_left A 1)).test h.comp hs (le_max_right A 1)
  exact h.rooted_meas (unit_gain ht.one) ht (h'.rooted (hs.trans interior_subset))

lemma Pack.miss_meas (h : Pack D F) (h' : Table D F) (a c : ℝ) (n : ℕ)
    (hf : Mild f A) (hs : tsupport f ⊆ interior D) :
    AEStronglyMeasurable (tally D F (miss a c n f)) (cube ι) := by
  induction n generalizing f A with
  | zero => rw [show miss a c 0 f = f by funext z;simp [miss]];exact h.mild_meas h' hf hs
  | succ n ih =>
    have ht := track_mild reCLM abs_re_le_norm (le_max_left 1 |a|) (le_max_right 1 |a|) c
    have hx := ih (hf.mul ht) (tsupport_mul_subset_left.trans hs)
    have he : miss a c (n+1) f = fun z => miss a c n f z -
        miss a c n (fun w => f w*track reCLM a c w) z := by
      funext z;unfold miss;rw [pow_succ];ring
    rw [he,h'.sub]
    exact (ih hf hs).sub hx

lemma Pack.screen_meas (h : Pack D F) (h' : Table D F)
    (hf : Mild f A) (hs : tsupport f ⊆ interior D) (a c : ℝ) :
    AEStronglyMeasurable (tally D F (screen a c f)) (cube ι) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n : ℕ => tally D F (fun z => f z - miss a c n f z)) ?_ ?_
  · intro n
    rw [h'.sub]
    exact (h.mild_meas h' hf hs).sub (h.miss_meas h' a c n hf hs)
  exact Eventually.of_forall (h'.limit (fun z _ => screen_limit a c f z))
end Osc
end
end PartScreenMeas

section PartVenue
noncomputable section
namespace Osc
open Finset MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l a c A : ℝ}
    {F : X K → ℂ → ℂ} {f : ℂ → ℂ} {j : ℤ}

structure Venue (F : X K → ℂ → ℂ) (T l A : ℝ) : Prop where
  large : 1 ≤ T
  freq : 2 ≤ l
  finite : ∀ x, (zeros (slab T l) (F x)).Finite
  pack : ∀ j ∈ indices T, Pack (tile j 4) F
  table : ∀ j ∈ indices T, Table (tile j 4) F
  count : ∀ j ∈ indices T, ∃ C : ℝ, 10^12*C ≤ A ∧
    Mom (law K) 4 (tally (tile j 4) F (cover j)) C

def Spec.unheld (S : Spec K) := model S.G K (tune S.u) S.c

lemma Hall.venue (h : Hall S b T l) :
    Venue S.subject T l (b.w 3) := by
  refine ⟨h.large,h.freq,h.slab_finite,fun _ hj =>
    (h.bench hj).cell.held_pack S.hg _ _,fun _ hj =>
    (h.bench hj).cell.held_table S.hg _ _,fun _ hj => ?_⟩
  exact ⟨b.w 2,b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) le_rfl,(h.bench hj).count⟩

lemma Hall.plain_venue (h : Hall S b T l) : ∃ A, Venue S.unheld T l A := by
  obtain ⟨C,_,hc⟩ := count_moment
  refine ⟨10^12*(C * Real.log (Real.log K)),h.large,h.freq,?_,
    fun _ hj => (h.bench hj).cell.pack S.hg _, fun _ hj => (h.bench hj).cell.table S.hg _,
    fun _ hj => ⟨_,le_rfl,hc S.hg (h.bench hj).cell _⟩⟩
  exact fun x => localF_finite S.hg (tune S.u) x S.g.logpos (slab_comp _ _) (fun _ hz => h.inside hz)

lemma Venue.read (h : Venue F T l A) (hj : j ∈ indices T)
    (hw : Weigh j l f) (hm : Mild f (smoothBudget l)) (a c : ℝ) :
    Mom (law K) 4 (tally (tile j 4) F (screen a c f)) A := by
  have he := (h.pack _ hj).screen_meas (h.table _ hj) hm hw.test.sub a c
  obtain ⟨C,hc,hcnt⟩ := h.count _ hj
  have hd := (h.table _ hj).dominated (by positivity : (0:ℝ) ≤ 10^12)
    (fun z _ => (screen_dom a c f z).trans (hw.dom z))
  exact (hcnt.to_norm.scale_major (by positivity) he (Eventually.of_forall hd)).weak hc
end Osc
end
end PartVenue

section PartSeat
noncomputable section
namespace Osc
open Finset MeasureTheory Filter
open scoped Classical
open PrimeRows (X)
variable {K : ℕ} {T l a c A : ℝ}
    {F : X K → ℂ → ℂ} {f : ℂ → ℂ} {j : ℤ} {g : ℝ → ℂ → ℂ}

def seats (T A : ℝ) := ∑ _ ∈ indices T, A

lemma Venue.seat (h : Venue F T l A) (hj : j ∈ indices T) (hw : Weigh j l f)
    (ho : ∀ z ∉ slab T l, f z = 0) (a c : ℝ) (x : X K) :
    tally (tile j 4) F (screen a c f) x =
      trace (F x) (screen a c f) (h.finite x).toFinset := by
  rw [(h.table _ hj).eq]
  apply trace_sets
  intro z _ hz
  have he : f z ≠ 0 := by intro he;exact hz (by simp [screen,he])
  exact ⟨fun _ => Classical.byContradiction (fun hn => he (ho z hn)),
    fun _ => interior_subset (hw.test.sub (subset_tsupport _ he))⟩

lemma Venue.gather (h : Venue F T l A) (hw : ∀ j, Weigh j l (g j))
    (hm : ∀ j, Mild (g j) (smoothBudget l))
    (ho : ∀ z ∉ slab T l, f z = 0)
    (he : ∀ j z, g j z = (bell (z.re-j):ℂ)*f z) (a c : ℝ) :
    Mom (law K) 4 (tally (slab T l) F (screen a c f)) (seats T A) := by
  have hu := Mom.sum (indices T) (fun j : ℤ => tally (tile j 4) F (screen a c (g j)))
    (fun _ => A) (show 1 ≤ 4 by decide) (fun j hj => h.read hj (hw _) (hm _) a c)
  refine hu.eq_ae (Eventually.of_forall fun x => ?_)
  have hh (i : ℤ) (hi : i ∈ indices T) := h.seat hi (hw _)
    (by intro z hz;rw [he,ho _ hz,mul_zero]) a c x
  dsimp only
  rw [sum_congr rfl hh,tally,finsum_mem_eq_finite_toFinset_sum _ (h.finite x)]
  unfold trace
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hp := (h.finite x).mem_toFinset.mp hz
  have ht : (∑ i ∈ indices T, (bell (z.re-i):ℂ)) = 1 := by
    simpa only [add_zero] using bell_partition ((slab_mem h.large h.freq).mp hp.1).1
      (t := 0) (by norm_num)
  have ht' (i : ℤ) : screen a c (g i) z = (bell (z.re-i):ℂ)*screen a c f z := by
    unfold screen;rw [he];split <;> simp
  simp only [ht',← mul_sum,← sum_mul,ht,one_mul]

lemma Venue.window (h : Venue F T l A) (a c : ℝ) :
    Mom (law K) 4 (tally (slab T l) F (screen a c (Osc.window T l))) (seats T A) :=
  h.gather (g := fun j => piece j T l) (fun _ => weigh_piece _ h.large h.freq)
    (fun _ => piece_mild _ h.large (by linarith [h.freq])) (fun _ hz => window_off h.large h.freq hz)
    (fun j => piece_as j T l) a c

lemma Venue.square (h : Venue F T l A) (a c : ℝ) :
    Mom (law K) 4 (tally (slab T l) F (screen a c (fun z => (squareWindow T l z:ℂ))))
      (seats T A) :=
  h.gather (g := fun j => diag j T l) (fun _ => weigh_diag _ h.large h.freq)
    (fun _ => diag_mild _ h.large (by linarith [h.freq]))
    (fun z hz => by simp [squareWindow,window_off h.large h.freq hz]) (fun j => diag_as j T l) a c
end Osc
end
end PartSeat

section PartScreenScore
noncomputable section
namespace Osc
open Finset MeasureTheory
open PrimeRows (X)
open scoped Classical
variable {K : ℕ} {S U : Spec K} {b : Base} {T l a c A : ℝ}
    {F : X K → ℂ → ℂ}

def chargeAt (F : X K → ℂ → ℂ) (T l a c : ℝ) :=
  score (tally (slab T l) F (screen a c (window T l)))
    (tally (slab T l) F (screen a c (fun z => (squareWindow T l z:ℂ))))

def Clear (T l a c : ℝ) := ∀ z ∈ slab T l, |a*z.re+c| < 1

lemma Venue.charge_int (h : Venue F T l A) (a c : ℝ) :
    Integrable (chargeAt F T l a c) (law K) :=
  score_int (h.window a c).short (h.square a c)

lemma Hall.raw_int (h : Hall S b T l) (a c : ℝ) :
    Integrable (chargeAt S.unheld T l a c) (law K) :=
  h.plain_venue.choose_spec.charge_int a c

lemma Hall.charge_bound (h : Hall S b T l) (a c : ℝ) :
    |∫ x, chargeAt S.subject T l a c x ∂law K| ≤ b.w 4800020 := by
  have hx : seats T (b.w 3) ≤ b.w 2400005 :=
    b.sum_bound h.count (fun _ _ => le_rfl) le_rfl
  exact score_bound ((h.venue.window a c).weak hx) ((h.venue.square a c).weak hx)

lemma Venue.clear_eq (h : Venue F T l A) (he : Clear T l a c) (f : ℂ → ℂ) (x : X K) :
    tally (slab T l) F (screen a c f) x = trace (F x) f (h.finite x).toFinset := by
  rw [tally,finsum_mem_eq_finite_toFinset_sum _ (h.finite x),trace]
  exact sum_congr rfl fun z hz => by rw [screen,ite_eq_left (he z ((h.finite x).mem_toFinset.mp hz).1)]

lemma Hall.charge_eq (h : Hall S b T l) (he : Clear T l a c) :
    chargeAt S.subject T l a c = S.bill T l := by
  funext x
  unfold chargeAt Spec.bill score
  rw [h.venue.clear_eq he,h.venue.clear_eq he,h.wave_eq,h.diag_eq]

lemma Hall.charge_diff (h : Hall S b T l) (hu : Hall U b T l)
    (he : Clear T l a c) :
    |(∫ x, chargeAt S.subject T l a c x ∂law K) -
      ∫ x, chargeAt U.subject T l a c x ∂law K| ≤ b.w 2399600 := by
  rw [h.charge_eq he,hu.charge_eq he]
  exact h.bill_diff hu

lemma Hall.charge_crude (h : Hall S b T l) (hu : Hall U b T l) (a c : ℝ) :
    |(∫ x, chargeAt S.subject T l a c x ∂law K) -
      ∫ x, chargeAt U.subject T l a c x ∂law K| ≤ b.w 4800021 :=
  (abs_sub ..).trans (b.add_le (h.charge_bound a c) (hu.charge_bound a c) le_rfl le_rfl)
end Osc
end
end PartScreenScore
