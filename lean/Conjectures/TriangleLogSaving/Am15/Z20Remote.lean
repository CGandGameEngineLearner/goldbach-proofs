import Conjectures.TriangleLogSaving.Am15.Z19Common

section PartRemote
noncomputable section
namespace Many
open Osc
open Finset
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ} {a c j k m : ℤ}

def Spec.entry (S : Spec K) (T l : ℝ) (j k : ℤ) :=
  S.correlation j k (piece j T l) (piece k T l)
def Spec.remote (S : Spec K) (b : Base) (T l : ℝ) (j k : ℤ) :=
  if b.w 1000 ≤ distAt j k then ‖S.entry T l j k‖ else 0

lemma remote_nn (S : Spec K) (b : Base) (T l : ℝ) (j k : ℤ) :
    0 ≤ S.remote b T l j k := by unfold Spec.remote;split <;> simp

lemma remote_swap (S : Spec K) (b : Base) (T l : ℝ) (j k : ℤ) :
    S.remote b T l k j = S.remote b T l j k := by
  rw [Spec.remote,Spec.remote,dist_flip k j]
  split
  · exact corr_swap _ _ _
  rfl

namespace Hall
lemma remote_shell (h : Hall S b T l) (ha : a ∈ tiers) (hc : c ∈ tiers) (hac : a ≤ c)
    (hm : m ∈ slices c) :
    (∑ j ∈ S.batch b T a, ∑ k ∈ shell (S.batch b T c) b c j m, S.remote b T l j k)
      ≤ b.w 2399450 := by
  have hm' : 1000 ≤ m ∧ m ≤ stopAt c := mem_Icc.mp hm
  have ht := tier_bound ha hc hac hm'.1 hm'.2
  refine b.sum_bound (h.batch ha)
    (j := (if m = stopAt c then tierSize c else m+2)+(410-m-min m (tierSave a))) ?_ (by omega)
  intro j hj
  apply b.sum_piece (shell_count h.fund.toRich hm (h.batch hc) j)
  intro k hk
  obtain ⟨hk',he⟩ := shell_mem hk
  have hx := batch_mem hj
  have hy := batch_mem hk'
  have hd : Apart b K j k a c m :=
    ⟨hm'.1,by rw [max_eq_right hac];exact hm'.2,he.1,h.diff hx hy⟩
  rw [Spec.remote,ite_eq_left ((b.le hm'.1).trans he.1)]
  exact (h.bench hx).far (h.bench hy) (weigh_piece _ h.large h.freq)
    (weigh_piece _ h.large h.freq) h.cap (batch_level hj) (batch_level hk') hd (tier_save _)

lemma remote_le (h : Hall S b T l) (ha : a ∈ tiers) (hc : c ∈ tiers) (hac : a ≤ c) :
    (∑ j ∈ S.batch b T a, ∑ k ∈ S.batch b T c, S.remote b T l j k) ≤ b.w 2399451 := by
  have hx (j : ℤ) (_ : j ∈ S.batch b T a) :=
    shell_sum (s := S.batch b T c) (b := b) (j := j)
      (f := S.remote b T l j) (fun k _ => remote_nn ..) hc
      (fun k _ hn => ite_eq_right hn)
  apply (sum_le_sum hx).trans
  rw [sum_comm]
  refine b.sum_bound (slice_count h.fund.toRich hc) (j := 2399450) ?_ (by decide)
  intro m hm;exact h.remote_shell ha hc hac hm

lemma remote_batch (h : Hall S b T l) (ha : a ∈ tiers) (hc : c ∈ tiers) :
    (∑ j ∈ S.batch b T a, ∑ k ∈ S.batch b T c, S.remote b T l j k) ≤ b.w 2399451 := by
  rcases le_total a c with he|he
  · exact h.remote_le ha hc he
  rw [sum_comm]
  exact (sum_congr rfl (fun k _ => sum_congr rfl (fun j _ =>
    remote_swap S b T l k j))).trans_le (h.remote_le hc ha he)

lemma remote (h : Hall S b T l) :
    (∑ j ∈ S.keep b T, ∑ k ∈ S.keep b T, S.remote b T l j k) ≤ b.w 2399460 := by
  have ht := tier_count h.fund.toRich
  rw [← batch_sum S b T]
  refine b.sum_bound ht (j := 2399452) ?_ (by decide)
  intro a ha
  rw [sum_comm,← batch_sum S b T]
  refine b.sum_bound ht (j := 2399451) ?_ le_rfl
  intro c hc
  rw [sum_comm]
  exact h.remote_batch ha hc
end Hall
end Many
end
end PartRemote

section PartWindowPair
noncomputable section
namespace Many
open Osc
open Finset
variable {K : ℕ} {S U : Spec K} {b : Base} {T l : ℝ} {j k : ℤ} {s : Finset ℤ}

def Spec.corrSum (S : Spec K) (b : Base) (T l : ℝ) :=
  ∑ j ∈ S.keep b T, ∑ k ∈ S.keep b T, S.entry T l j k

def Spec.closeSum (S : Spec K) (b : Base) (T l : ℝ) (s : Finset ℤ) :=
  closeRect b (S.entry T l) s s

namespace Hall
lemma entry (h : Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T) :
    ‖S.entry T l j k‖ ≤ b.w 7 :=
  (h.bench hj).corr_size (h.bench hk) (weigh_piece _ h.large h.freq) (weigh_piece _ h.large h.freq)

lemma cut_cost (h : Hall S b T l) :
    ‖S.corrSum b T l - S.closeSum b T l (S.keep b T)‖ ≤ b.w 2399460 := by
  rw [Spec.corrSum,Spec.closeSum,closeRect,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine le_trans (sum_le_sum ?_) h.remote
  intro j _
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun k _ => ?_)
  unfold Spec.remote closeAt
  split <;> simp

lemma cut_to (h : Hall S b T l) (hs : s ⊆ S.keep b T)
    (hx : ((S.keep b T \ s).card:ℝ) ≤ b.w 2300002) :
    ‖S.corrSum b T l - S.closeSum b T l s‖ ≤ b.w 2399470 := by
  have he := h.fund.thin_rect (f := S.entry T l) hs hx
    (fun _ hj _ hk => h.entry (keep_mem hj) (keep_mem hk)) (k := 2310000) (by decide)
  have ht := b.lift_add h.cut_cost he (k := 2399470) (by decide) (by decide)
  simpa only [Spec.closeSum,sub_add_sub_cancel] using ht

lemma corr_size (h : Hall S b T l) : ‖S.corrSum b T l‖ ≤ b.w 2401100 := by
  have hx := (Nat.cast_le.mpr (card_le_card (keep_sub S b T))).trans h.count
  have he : ‖S.closeSum b T l (S.keep b T)‖ ≤ b.w 2401050 :=
    h.fund.close_rect hx (fun _ hj _ hk _ => h.entry (keep_mem hj) (keep_mem hk)) (by decide)
  exact (norm_le_norm_sub_add _ _).trans (b.add_le h.cut_cost he (by decide) (by decide))

lemma close_diff (h : Hall S b T l) (hu : Hall U b T l) :
    let q := common S U b T 0 100000
    ‖S.closeSum b T l q - U.closeSum b T l q‖ ≤ b.w 2000000 := by
  let q := common S U b T 0 100000
  have hx := common_sub S U b T 0 100000
  have hs : (q.card:ℝ) ≤ b.w 2400002 := (Nat.cast_le.mpr (card_le_card hx)).trans h.count
  dsimp only [Spec.closeSum]
  rw [close_sub]
  refine h.fund.close_rect hs (j := -480000) ?_ (by decide)
  intro j hj k hk hd
  obtain ⟨ha,ha'⟩ := common_pair hj
  obtain ⟨hc,hc'⟩ := common_pair hk
  exact (h.bench (hx hj)).near (h.bench (hx hk)) (hu.bench (hx hj)) (hu.bench (hx hk))
    (weigh_piece _ h.large h.freq) (weigh_piece _ h.large h.freq)
    h.cap ha hc ha' hc' hd

lemma corr_diff (h : Hall S b T l) (hu : Hall U b T l) :
    ‖S.corrSum b T l - U.corrSum b T l‖ ≤ b.w 2399480 := by
  obtain ⟨hs,ht⟩ := common_keep S U b T
  have h₁ := h.omit_count hu 0 (keep_sub S b T)
  have h₂ := h.omit_count hu 0 (keep_sub U b T)
  exact b.thru (h.cut_to hs (h₁.trans (b.le (by decide)))) (h.close_diff hu)
    (hu.cut_to ht (h₂.trans (b.le (by decide)))) (by decide) (by decide) (by decide)
end Hall
end Many
end
end PartWindowPair

section PartWindowRead
noncomputable section
namespace Many
open Osc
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
    ‖ev (S.diagTotal T l (indices T))-ev (U.diagTotal T l (indices T))‖ ≤ b.w 2320000 := by
  let q := common S U b T 0 100000
  have hx := common_sub S U b T 0 100000
  have hs : (q.card:ℝ) ≤ b.w 2400002 := (Nat.cast_le.mpr (card_le_card hx)).trans h.count
  have he := h.omit_count hu 0 (Subset.refl (indices T))
  rw [h.diag_ev,hu.diag_ev,← sum_sub_distrib,← sum_sdiff hx]
  refine b.lift_add (i := 2310000) (j := 2310000) ?_ ?_ (by decide) (by decide)
  · refine b.sum_norm he (j := 4) ?_ (by decide)
    intro j hj
    have hj' := (mem_sdiff.mp hj).1
    exact b.lift_sub (h.diag hj').mean (hu.diag hj').mean le_rfl le_rfl
  refine b.sum_norm hs (j := -610000) ?_ (by decide)
  intro j hj
  have hm := common_pair hj
  exact (h.bench (hx hj)).diagonal (hu.bench (hx hj)) (weigh_diag _ h.large h.freq) h.cap hm.1 hm.2
end Hall
end Many
end
end PartWindowRead

section PartSlab
noncomputable section
namespace Many
open Osc
open Complex Finset
open PrimeRows (X)
open scoped ComplexConjugate Classical
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ} {z : ℂ}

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
    (zeros (slab T l) (S.bright x)).Finite := by
  rw [Spec.bright,Scheme.zeros_eq]
  exact (frozen S.g.Q K S.d).scene_finite S.hg x S.g.logpos (slab_comp _ _) (fun _ hz => h.inside hz)
end Many
end
end PartSlab

section PartPartition
noncomputable section
namespace Many
open Osc
open Finset
open PrimeRows (X)
open scoped Classical
variable {K : ℕ} {S : Spec K} {b : Base} {T l t j : ℝ} {f F : ℂ → ℂ}

lemma Hall.trace_piece (h : Hall S b T l) (hc : Bench S b j) (hf : Weigh j l f)
    (ho : ∀ z ∉ slab T l, f z = 0) (x : X K) :
    S.reader j f x = trace (S.bright x) f (h.slab_finite x).toFinset := by
  refine (hc.cell.table.eq f x).trans ?_
  apply trace_sets
  intro z _ hz
  refine ⟨fun _ => Classical.byContradiction (fun he => hz (ho z he)),fun _ => ?_⟩
  exact interior_subset (hf.test.sub (subset_tsupport _ hz))

lemma Hall.trace_sum (h : Hall S b T l) (ht : |t| ≤ 2)
    (hf : ∀ z ∉ slab T l, f z = 0)
    (hw : ∀ j : ℝ, Weigh j l (fun z => (bell (z.re-j):ℂ)*f z)) (x : X K) :
    (∑ i ∈ indices T,
      S.reader (i+t) (fun z => (bell (z.re-(i+t)):ℂ)*f z) x) =
      trace (S.bright x) f (h.slab_finite x).toFinset := by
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
      trace (S.bright x) (window T l) (h.slab_finite x).toFinset := by
  have he (j : ℝ) : piece j T l = fun z => (bell (z.re-j):ℂ)*window T l z :=
    funext (piece_as j T l)
  simp_rw [he]
  exact h.trace_sum ht (fun _ hz => window_off h.large h.freq hz)
    (fun j => (he j) ▸ weigh_piece j h.large h.freq) x

lemma Hall.wave_eq (h : Hall S b T l) (x : X K) :
    S.waveTotal T l (indices T) x =
      trace (S.bright x) (window T l) (h.slab_finite x).toFinset := by
  simpa only [add_zero] using! h.trace_wave (t := 0) (by norm_num) x

lemma Hall.alt_eq (h : Hall S b T l) :
    S.altTotal T l = S.waveTotal T l (indices T) :=
  funext fun x => (h.trace_wave (half_le h.freq) x).trans (h.wave_eq x).symm

lemma Hall.diag_eq (h : Hall S b T l) (x : X K) :
    S.diagTotal T l (indices T) x =
      trace (S.bright x) (fun z => (squareWindow T l z:ℂ)) (h.slab_finite x).toFinset := by
  have he (j : ℝ) : Osc.diag j T l = fun z => (bell (z.re-j):ℂ)*squareWindow T l z :=
    funext (diag_as j T l)
  unfold Spec.diagTotal Spec.cellDiag
  simp_rw [he]
  simpa only [add_zero] using h.trace_sum (t := 0) (by norm_num)
    (f := fun z => (squareWindow T l z:ℂ))
    (fun z hz => by simp [squareWindow,window_off h.large h.freq hz])
    (fun j => (he j) ▸ weigh_diag j h.large h.freq) x
end Many
end
end PartPartition

section PartMeanId
noncomputable section
namespace Many
open Osc
open MeasureTheory Filter Finset
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ}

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
end Many
end
end PartMeanId

section PartRanks
noncomputable section
namespace Many
open Osc Finset
variable {K : ℕ} {S : Spec K} {b : Base} {T l j k : ℝ} {a i : ℤ}

lemma amp_shift (h : Ready S.g b) (hd : |j-k| ≤ 2) :
    |S.amp j-S.amp k| ≤ b.w (-2399998) := by
  have ht : |j-k|/Real.log K ≤ b.w (-2399999) := by
    rw [h.log]
    exact (div_le_div_of_nonneg_right (hd.trans b.w2) (b.nn _)).trans_eq (b.div _ _)
  exact (S.amp_lip j k).trans (b.mul_le h.cap ht (div_nonneg (abs_nonneg _) S.g.logpos.le)
    (by decide))

lemma amp_tiny (hr : Ready S.g b) (hd : |j-k| ≤ 2) (hn : ¬Level S b k 2280000) :
    S.amp j ≤ b.w (-2279999) := by
  have hx : S.amp k ≤ b.w (-2280000) := le_of_not_ge (fun hh => hn (Level.full hr hh))
  have ho := sub_le_iff_le_add.mp ((le_abs_self _).trans (amp_shift (S := S) hr hd))
  exact ho.trans (b.add_le le_rfl hx (by decide) le_rfl)

lemma Hall.tiny_pair (h : Hall S b T l)
    (hj : i ∈ indices T \ common S S b T (halfStep l) 2280000) :
    S.amp i ≤ b.w (-2279999) ∧ S.amp (i+halfStep l) ≤ b.w (-2279999) := by
  have hh := h.armed.toReady
  have he : |(i:ℝ)-(i+halfStep l)| ≤ 2 := by rw [sub_add_cancel_left,abs_neg];exact half_le h.freq
  rcases not_common (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2 with hn|hn
  · exact ⟨amp_tiny hh (by simp) hn,amp_tiny hh (by rw [abs_sub_comm];exact he) hn⟩
  exact ⟨amp_tiny hh he hn,amp_tiny hh (by simp) hn⟩

lemma Hall.tiny (h : Hall S b T l) (hj : i ∈ indices T \ S.keep b T) :
    S.amp i ≤ b.w (-2279999) := by
  exact amp_tiny (k := i) h.armed.toReady (by simp)
    (fun hl => (mem_sdiff.mp hj).2 (keep_pair (mem_sdiff.mp hj).1 hl))

lemma Hall.tiny_mean (h : Hall S b T l)
    (hj : i ∈ indices T \ common S S b T (halfStep l) 2280000) :
    Mom (law K) 2 (S.alignMean i T l) (b.w (-499999)) := by
  have hh := h.tiny_pair hj
  have hi := (mem_sdiff.mp hj).1
  exact ((((h.bench hi).omit hh.1 h.large h.freq).reduce S.g.body).add
    (((h.step hi).omit hh.2 h.large h.freq).reduce S.g.body)).weak (b.add le_rfl le_rfl)
end Many
end
end PartRanks
