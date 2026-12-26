import Conjectures.TriangleLogSaving.Br01.Z43Slices

section PartWindowRead
noncomputable section
namespace Osc
open Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S U : Spec K} {b : Base} {T l : ℝ} {j : ℤ} {s : Finset ℤ}

namespace Spec
variable (S : Spec K)
def cellWave (T l : ℝ) (j : ℤ) := S.reader j (piece j T l)
def cellDiag (T l : ℝ) (j : ℤ) := S.reader j (diag j T l)
def cellMean (T l : ℝ) (j : ℤ) := S.mean j (piece j T l)
def waveTotal (T l : ℝ) (s : Finset ℤ) (x : X K) := ∑ j ∈ s, S.cellWave T l j x
def diagTotal (T l : ℝ) (s : Finset ℤ) (x : X K) := ∑ j ∈ s, S.cellDiag T l j x
def meanTotal (T l : ℝ) (s : Finset ℤ) (x : X K) := ∑ j ∈ s, S.cellMean T l j x
def altTotal (T l : ℝ) (x : X K) :=
  ∑ j ∈ indices T, S.reader (j+halfStep l) (piece (j+halfStep l) T l) x
end Spec

namespace Hall
lemma wave (h : Hall S b T l) (hj : j ∈ indices T) :
    Mom (law K) 4 (S.cellWave T l j) (b.w 3) :=
  (h.bench hj).reader (weigh_piece _ h.large h.freq)

lemma mean (h : Hall S b T l) (hj : j ∈ indices T) :
    Mom (law K) 4 (S.cellMean T l j) (b.w 3) :=
  (h.bench hj).mean (weigh_piece _ h.large h.freq)

lemma diag (h : Hall S b T l) (hj : j ∈ indices T) :
    Mom (law K) 4 (S.cellDiag T l j) (b.w 3) :=
  (h.bench hj).reader (weigh_diag _ h.large h.freq)

lemma waves (h : Hall S b T l) (hs : s ⊆ indices T) :
    Mom (law K) 4 (S.waveTotal T l s) (b.w 2400005) :=
  b.rows (by decide) ((Nat.cast_le.mpr (card_le_card hs)).trans h.count)
    (fun _ hj => h.wave (hs hj)) le_rfl

lemma means (h : Hall S b T l) (hs : s ⊆ indices T) :
    Mom (law K) 4 (S.meanTotal T l s) (b.w 2400005) :=
  b.rows (by decide) ((Nat.cast_le.mpr (card_le_card hs)).trans h.count)
    (fun _ hj => h.mean (hs hj)) le_rfl

lemma diags (h : Hall S b T l) (hs : s ⊆ indices T) :
    Mom (law K) 4 (S.diagTotal T l s) (b.w 2400005) :=
  b.rows (by decide) ((Nat.cast_le.mpr (card_le_card hs)).trans h.count)
    (fun _ hj => h.diag (hs hj)) le_rfl

lemma diag_ev (h : Hall S b T l) :
    ev (S.diagTotal T l (indices T)) = ∑ j ∈ indices T, ev (S.cellDiag T l j) :=
  integral_finsetSum _ (fun _ hj => (h.diag hj).int)

lemma diag_diff (h : Hall S b T l) (hu : Hall U b T l) :
    ‖ev (S.diagTotal T l (indices T))-ev (U.diagTotal T l (indices T))‖ ≤ b.w 2000000 := by
  let q := common S U b T 0 525000
  have hx := common_sub S U b T 0 525000
  have hs : (q.card:ℝ) ≤ b.w 2400002 := (Nat.cast_le.mpr (card_le_card hx)).trans h.count
  have he := h.omit_count hu (a := 525000) (by decide) 0 (Subset.refl (indices T))
  rw [h.diag_ev,hu.diag_ev,← sum_sub_distrib,← sum_sdiff hx]
  refine b.lift_add (i := 1900000) (j := 1900000) ?_ ?_ (by decide) (by decide)
  · refine b.sum_norm he (j := 4) ?_ (by decide)
    intro j hj
    have hj' := (mem_sdiff.mp hj).1
    exact b.lift_sub (h.diag hj').mean (hu.diag hj').mean le_rfl le_rfl
  refine b.sum_norm hs (j := -610000) ?_ (by decide)
  intro j hj
  have hm := common_pair hj
  exact (h.bench (hx hj)).diagonal (hu.bench (hx hj)) (weigh_diag _ h.large h.freq) h.cap hm.1 hm.2
end Hall
end Osc
end
end PartWindowRead

section PartSlab
noncomputable section
namespace Osc
open Complex Finset
open PrimeRows (X)
open scoped ComplexConjugate Classical

def slab (T l : ℝ) := tile 0 T ∩ band l
def window (T l : ℝ) (z : ℂ) := (bell (z.re/T):ℂ)*cut (l*z.im)*tone l z
def squareWindow (T l : ℝ) (z : ℂ) := (‖window T l z‖^2:ℝ)

variable {K : ℕ} {S : Spec K} {b : Base} {T l t j : ℝ} {z : ℂ}

lemma band_height (hl : 2 ≤ l) (hz : z ∈ band l) : |z.im| ≤ 1 := by
  change |l*z.im| ≤ 2 at hz
  rw [abs_mul,abs_of_pos (by linarith : 0 < l)] at hz
  nlinarith [abs_nonneg z.im]

lemma slab_mem (ht : 1 ≤ T) (hl : 2 ≤ l) :
    z ∈ slab T l ↔ |z.re| ≤ T ∧ z ∈ band l := by
  simp only [slab,Set.mem_inter_iff,tile,Set.mem_setOf_eq,sub_zero]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,(band_height hl h.2).trans ht⟩,h.2⟩⟩

lemma slab_comp (T l : ℝ) : IsCompact (slab T l) := (tile_comp 0 T).inter_right (band_closed l)

lemma window_off (ht : 1 ≤ T) (hl : 2 ≤ l) (hz : z ∉ slab T l) : window T l z = 0 := by
  rw [slab_mem ht hl,not_and_or] at hz
  rcases hz with h|h
  · have hp := zero_lt_one.trans_le ht
    have hh : 1 ≤ |z.re/T| := by
      rw [abs_div,abs_of_pos hp,le_div_iff₀ hp,one_mul];exact le_of_not_ge h
    simp [window,bell_off hh]
  have he : 2 ≤ |l*z.im| := le_of_not_ge h
  simp [window,cut_off he]

lemma piece_as (j T l : ℝ) (z : ℂ) :
    piece j T l z = (bell (z.re-j):ℂ)*window T l z := by
  unfold piece flat window;ring

lemma diag_as (j T l : ℝ) (z : ℂ) :
    diag j T l z = (bell (z.re-j):ℂ)*squareWindow T l z := by
  rw [squareWindow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [diag,window,map_mul,conj_ofReal];ring

lemma bell_partition (hz : |z.re| ≤ T) (ht : |t| ≤ 2) :
    (∑ i ∈ indices T, (bell (z.re-(i+t)):ℂ)) = 1 := by
  have he := partition (T := T+2) (x := z.re-t) ((abs_sub ..).trans (add_le_add hz ht))
  simp_rw [show ∀ i : ℤ, z.re-((i:ℝ)+t) = z.re-t-i from fun i => by ring]
  exact_mod_cast he

lemma Hall.inside (h : Hall S b T l) (hz : z ∈ slab T l) :
    Zone K (chart (Real.log K) S.c z) := by
  obtain ⟨hx,hy⟩ := (slab_mem h.large h.freq).mp hz
  by_contra hn
  have he := partition (T := T+2) (x := z.re) (by linarith)
  have hh (i : ℤ) (hi : i ∈ indices T) : bell (z.re-i) = 0 := by
    apply bell_off
    by_contra! hg
    exact hn ((h.bench hi).cell.close z ⟨by linarith,by linarith [band_height h.freq hy]⟩).zone
  exact zero_ne_one ((sum_eq_zero hh).symm.trans he)

lemma Hall.slab_finite (h : Hall S b T l) (x : X K) :
    (zeros (slab T l) (S.subject x)).Finite :=
  localF_finite S.hg (tune S.u) (lock (fun _ => S.b) x) S.g.logpos
    (slab_comp _ _) (fun _ hz => h.inside hz)
end Osc
end
end PartSlab

section PartPartition
noncomputable section
namespace Osc
open Finset
open PrimeRows (X)
open scoped Classical
variable {K : ℕ} {S : Spec K} {b : Base} {T l t j : ℝ} {f F : ℂ → ℂ}

lemma trace_sets {A B : Set ℂ} (ha : (zeros A F).Finite) (hb : (zeros B F).Finite)
    (he : ∀ z, F z = 0 → f z ≠ 0 → (z ∈ A ↔ z ∈ B)) :
    trace F f ha.toFinset = trace F f hb.toFinset := by
  let C := ha.toFinset ∩ hb.toFinset
  have hx : trace F f C = trace F f ha.toFinset := by
    refine sum_subset inter_subset_left (fun z hz hn => ?_)
    suffices f z = 0 by simp [this]
    by_contra hf
    have ht := ha.mem_toFinset.mp hz
    exact hn (mem_inter.mpr ⟨hz,hb.mem_toFinset.mpr ⟨(he z ht.2 hf).mp ht.1,ht.2⟩⟩)
  have hy : trace F f C = trace F f hb.toFinset := by
    refine sum_subset inter_subset_right (fun z hz hn => ?_)
    suffices f z = 0 by simp [this]
    by_contra hf
    have ht := hb.mem_toFinset.mp hz
    exact hn (mem_inter.mpr ⟨ha.mem_toFinset.mpr ⟨(he z ht.2 hf).mpr ht.1,ht.2⟩,hz⟩)
  exact hx.symm.trans hy

lemma Hall.trace_piece (h : Hall S b T l) (hc : Bench S b j) (hf : Weigh j l f)
    (ho : ∀ z ∉ slab T l, f z = 0) (x : X K) :
    S.reader j f x = trace (S.subject x) f (h.slab_finite x).toFinset := by
  refine ((hc.cell.held_table S.hg (tune S.u) (fun _ => S.b)).eq f x).trans ?_
  apply trace_sets
  intro z _ hz
  refine ⟨fun _ => Classical.byContradiction (fun he => hz (ho z he)),fun _ => ?_⟩
  exact interior_subset (hf.test.sub (subset_tsupport _ hz))

lemma Hall.trace_sum (h : Hall S b T l) (ht : |t| ≤ 2)
    (hf : ∀ z ∉ slab T l, f z = 0)
    (hw : ∀ j : ℝ, Weigh j l (fun z => (bell (z.re-j):ℂ)*f z)) (x : X K) :
    (∑ i ∈ indices T,
      S.reader (i+t) (fun z => (bell (z.re-(i+t)):ℂ)*f z) x) =
      trace (S.subject x) f (h.slab_finite x).toFinset := by
  have he (i : ℤ) (hi : i ∈ indices T) :=
    h.trace_piece (h.atCell i hi t ht) (hw _) (by intro z hz;rw [hf z hz,mul_zero]) x
  rw [sum_congr rfl he]
  unfold trace
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hp := (h.slab_finite x).mem_toFinset.mp hz
  have ht' := bell_partition ((slab_mem h.large h.freq).mp hp.1).1 ht
  rw [← mul_sum,← sum_mul,ht',one_mul]

lemma Hall.trace_wave (h : Hall S b T l) (ht : |t| ≤ 2) (x : X K) :
    (∑ i ∈ indices T, S.reader (i+t) (piece (i+t) T l) x) =
      trace (S.subject x) (window T l) (h.slab_finite x).toFinset := by
  have he (j : ℝ) : piece j T l = fun z => (bell (z.re-j):ℂ)*window T l z :=
    funext (piece_as j T l)
  simp_rw [he]
  exact h.trace_sum ht (fun _ hz => window_off h.large h.freq hz)
    (fun j => (he j) ▸ weigh_piece j h.large h.freq) x

lemma Hall.wave_eq (h : Hall S b T l) (x : X K) :
    S.waveTotal T l (indices T) x =
      trace (S.subject x) (window T l) (h.slab_finite x).toFinset := by
  simpa only [add_zero] using! h.trace_wave (t := 0) (by norm_num) x

lemma Hall.alt_eq (h : Hall S b T l) :
    S.altTotal T l = S.waveTotal T l (indices T) :=
  funext fun x => (h.trace_wave (half_le h.freq) x).trans (h.wave_eq x).symm

lemma Hall.diag_eq (h : Hall S b T l) (x : X K) :
    S.diagTotal T l (indices T) x =
      trace (S.subject x) (fun z => (squareWindow T l z:ℂ)) (h.slab_finite x).toFinset := by
  have he (j : ℝ) : Osc.diag j T l = fun z => (bell (z.re-j):ℂ)*squareWindow T l z :=
    funext (diag_as j T l)
  unfold Spec.diagTotal Spec.cellDiag
  simp_rw [he]
  simpa only [add_zero] using h.trace_sum (t := 0) (by norm_num)
    (f := fun z => (squareWindow T l z:ℂ))
    (fun z hz => by simp [squareWindow,window_off h.large h.freq hz])
    (fun j => (he j) ▸ weigh_diag j h.large h.freq) x
end Osc
end
end PartPartition

section PartMeanId
noncomputable section
namespace Osc
open MeasureTheory Filter Finset
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ}

lemma project_sum {ι : Type} {s : Finset ι} {F : ι → X K → ℂ} {A : ℝ}
    (r : Finset ℕ) (hf : ∀ i ∈ s, Mom (law K) 4 (F i) A) :
    project r (fun x => ∑ i ∈ s, F i x) =ᵐ[law K] fun x => ∑ i ∈ s, project r (F i) x := by
  have hx : ∀ᵐ x ∂law K, ∀ i ∈ s, Integrable (fun y => F i (renew r x y)) (law K) :=
    (eventually_all_finset s).mpr fun i hi => ((hf i hi).pull (renew_mp r)).int.prod_right_ae
  filter_upwards [hx] with x hx
  exact integral_finsetSum s hx

lemma Hall.align_eq (h : Hall S b T l) :
    (fun x => ∑ j ∈ indices T, S.alignMean j T l x) =ᵐ[law K]
    fun x => S.meanTotal T l (indices T) x + S.meanTotal T l (indices T) x := by
  have hu := project_sum S.g.body (fun _ hj => h.wave hj)
  have hv := project_sum (s := indices T)
    (F := fun j : ℤ => S.reader (j+halfStep l) (piece (j+halfStep l) T l))
    S.g.body (fun _ hj => (h.step hj).reader (weigh_piece _ h.large h.freq))
  change project S.g.body (S.altTotal T l) =ᵐ[law K] _ at hv
  rw [h.alt_eq] at hv
  filter_upwards [hv.symm.trans hu] with x hx
  unfold Spec.alignMean
  rw [sum_add_distrib]
  exact congrArg (S.meanTotal T l (indices T) x + ·) hx
end Osc
end
end PartMeanId

section PartAllMean
noncomputable section
namespace Osc
open Finset
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ}

lemma common_mono (S U : Spec K) (b : Base) (T t : ℝ) {a c : ℤ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1300000) :
    common S U b T t a ⊆ common S U b T t c := by
  intro j hj
  obtain ⟨hx,hy⟩ := common_level hj ha (hac.trans hc)
  refine mem_sdiff.mpr ⟨common_sub _ _ _ _ _ _ hj,?_⟩
  intro h
  rcases mem_union.mp h with h|h
  · exact (mem_filter.mp h).2 (by simpa only [add_zero] using (hx.loosen hac hc).amp)
  exact (mem_filter.mp h).2 (hy.loosen hac hc).amp

lemma Hall.all_mean (h : Hall S b T l) :
    Mom (law K) 2 (S.meanTotal T l (indices T)) (b.w 1110000) := by
  let t := halfStep l
  let r := common S S b T t 1300000
  let q := common S S b T t 525000
  have hr : r ⊆ indices T := common_sub .. 
  have hq : q ⊆ r := common_mono _ _ _ _ _ (by decide) (by decide) le_rfl
  let F := fun j : ℤ => S.alignMean j T l
  have hx : Mom (law K) 2 (fun x => ∑ j ∈ indices T \ r, F j x) (b.w 1100010) := by
    refine b.rows (by decide) (h.omit_count h le_rfl t (Subset.refl _)) (j := 4) ?_ (by decide)
    intro j hj
    have hi := (mem_sdiff.mp hj).1
    exact (h.bench hi).align_size (h.step hi) h.large h.freq
  have hy : Mom (law K) 2 (fun x => ∑ j ∈ r \ q, F j x) (b.w 900000) := by
    refine b.rows (by decide) (h.omit_count h (a := 525000) (by decide) t hr)
      (j := -989960) ?_ (by decide)
    intro j hj
    have hk := (mem_sdiff.mp hj).1
    have he := common_level hk (by decide) le_rfl
    exact (h.bench (hr hk)).align_rest (h.step (hr hk)) h.large h.freq h.low h.cap he.1 he.2
  have hz : Mom (law K) 2 (fun x => ∑ j ∈ q, F j x) (b.w 610000) := by
    refine b.rows (by decide) ((Nat.cast_le.mpr (card_le_card (hq.trans hr))).trans h.count)
      (j := -1799960) ?_ (by decide)
    intro j hj
    have hi := hr (hq hj)
    have he := common_level hj (by decide) (by decide)
    exact (h.bench hi).align_good (h.step hi) h.large h.freq h.low h.cap he.1 he.2
  have hm := (hx.add (hy.add hz)).weak (b.add_le le_rfl
    (b.add (k := 1000000) (by decide) (by decide)) (k := 1110000) (by decide) (by decide))
  simp only [sum_sdiff hq,sum_sdiff hr] at hm
  exact (hm.eq_ae h.align_eq).halve

lemma Hall.kept_mean (h : Hall S b T l) :
    Mom (law K) 2 (S.meanTotal T l (S.keep b T)) (b.w 1120000) := by
  have hx := b.rows (by decide : 1 ≤ 2) h.discard
    (fun j hj => (h.mean (mem_sdiff.mp hj).1).short) (k := 1100005) le_rfl
  have hy := (h.all_mean.sub hx).weak (b.add (k := 1120000) (by decide) (by decide))
  unfold Spec.meanTotal at *
  simp only [sum_sdiff_eq_sub (keep_sub S b T),sub_sub_cancel] at hy
  exact hy
end Osc
end
end PartAllMean

section PartIpSum
noncomputable section
namespace Osc
open MeasureTheory Finset
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l A : ℝ} {s : Finset ℤ}

def avgSq (F : X K → ℂ) := ip F F

lemma avgSq_eq (F : X K → ℂ) :
    avgSq F = ((∫ x, ‖F x‖^2 ∂law K : ℝ):ℂ) := by
  simp only [avgSq,ip,ev,paired,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal]

lemma avgSq_norm (F : X K → ℂ) : ‖avgSq F‖ = ∫ x, ‖F x‖^2 ∂law K := by
  rw [avgSq_eq,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]

lemma Mom.avgSq {F : X K → ℂ} (hf : Mom (law K) 2 F A) : ‖Osc.avgSq F‖ ≤ A^2 :=
  (avgSq_norm F).trans_le hf.power

lemma Mom.avgSq_make {F : X K → ℂ} {B : ℝ} (hf : Mom (law K) 4 F A)
    (hb : 0 ≤ B) (he : ‖Osc.avgSq F‖ ≤ B^2) : Mom (law K) 2 F B :=
  make (by decide) hb hf.meas hf.short.power_int ((avgSq_norm F).symm.trans_le he)

lemma avgSq_sum {F : ℤ → X K → ℂ} (hf : ∀ i ∈ s, Mom (law K) 4 (F i) A) :
    avgSq (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, ∑ k ∈ s, ip (F j) (F k) := by
  have hi (j : ℤ) (hj : j ∈ s) (k : ℤ) (hk : k ∈ s) :
      Integrable (fun x => F j x * conj (F k x)) (law K) :=
    ((hf j hj).mul_one (hf k hk).conj).int
  simp only [avgSq,ip,ev,paired,map_sum,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun j hj => integrable_finsetSum _ (hi j hj))]
  exact sum_congr rfl fun j hj => integral_finsetSum _ (hi j hj)

lemma Hall.corr_eq (h : Hall S b T l) :
    S.corrSum b T l =
      avgSq (S.waveTotal T l (S.keep b T)) - avgSq (S.meanTotal T l (S.keep b T)) := by
  have hw := avgSq_sum (s := S.keep b T) (fun _ hj => h.wave (keep_mem hj))
  have hm := avgSq_sum (s := S.keep b T) (fun _ hj => h.mean (keep_mem hj))
  unfold Spec.waveTotal Spec.meanTotal
  rw [hw,hm]
  simp only [Spec.corrSum,Spec.entry,Spec.correlation,corr,sum_sub_distrib]
  rfl
end Osc
end
end PartIpSum
