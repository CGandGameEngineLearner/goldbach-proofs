import Conjectures.TriangleLogSaving.Br01.Z42TrueMean

section PartSlices
noncomputable section
namespace Osc
open Finset
open scoped Classical

def slices (c : ℤ) := Icc (1000:ℤ) (stopAt c)
def inside (b : Base) (c j k m : ℤ) :=
  b.w m ≤ distAt j k ∧ (m = stopAt c ∨ distAt j k ≤ b.w (m+1))
def shell (s : Finset ℤ) (b : Base) (c j m : ℤ) :=
  s.filter (fun k => inside b c j k m)

variable {b : Base} {s : Finset ℤ} {a c j k m : ℤ}

lemma Rich.slice_count (h : Rich b) (hc : c ∈ tiers) : ((slices c).card:ℝ) ≤ b.w 1 := by
  have hp := tier_pos hc
  have hn : 0 ≤ stopAt c + 1 - 1000 := by unfold stopAt;omega
  rw [slices,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg hn]
  apply h.num
  push_cast
  unfold stopAt
  push_cast
  linarith [show (0:ℝ) ≤ c by exact_mod_cast hp.1]

lemma slice_exists (hc : c ∈ tiers) (hd : b.w 1000 ≤ distAt j k) :
    ∃ m ∈ slices c, inside b c j k m := by
  have hp := tier_pos hc
  let t := (slices c).filter (fun m => b.w m ≤ distAt j k)
  have hn : t.Nonempty := ⟨1000,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl,by unfold stopAt;omega⟩,hd⟩⟩
  let m := t.max' hn
  obtain ⟨hm,hh⟩ := mem_filter.mp (t.max'_mem hn)
  have hx : 1000 ≤ m ∧ m ≤ stopAt c := mem_Icc.mp hm
  refine ⟨m,hm,hh,?_⟩
  by_cases he : m = stopAt c
  · exact Or.inl he
  right
  by_contra! ht
  have hy : m+1 ∈ t := mem_filter.mpr ⟨mem_Icc.mpr (by omega),ht.le⟩
  have hb : m+1 ≤ m := t.le_max' _ hy
  omega

lemma shell_mem (he : k ∈ shell s b c j m) : k ∈ s ∧ inside b c j k m :=
  mem_filter.mp he

lemma Rich.shell_count (h : Rich b) (hm : m ∈ slices c)
    (hs : (s.card:ℝ) ≤ b.w (tierSize c)) (j : ℤ) :
    ((shell s b c j m).card:ℝ) ≤ b.w (if m = stopAt c then tierSize c else m+2) := by
  have ht : 1000 ≤ m := (mem_Icc.mp hm).1
  split_ifs with he
  · exact (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans hs
  refine (h.around (a := j) (i := m+1) (by omega) ?_).trans (b.le (by omega))
  intro k hk
  exact (shell_mem hk).2.2.resolve_left he

lemma shell_sum {f : ℤ → ℝ} (hf : ∀ k ∈ s, 0 ≤ f k)
    (hc : c ∈ tiers) (hz : ∀ k ∈ s, ¬ b.w 1000 ≤ distAt j k → f k = 0) :
    ∑ k ∈ s, f k ≤ ∑ m ∈ slices c, ∑ k ∈ shell s b c j m, f k := by
  simp only [shell,sum_filter]
  rw [sum_comm (s := slices c)]
  refine sum_le_sum fun k hk => ?_
  have hn (m : ℤ) (_ : m ∈ slices c) :
      0 ≤ if inside b c j k m then f k else 0 := by split <;> simp [hf k hk]
  by_cases he : b.w 1000 ≤ distAt j k
  · obtain ⟨m,hm,hh⟩ := slice_exists hc he
    have hf' := single_le_sum hn hm
    rw [ite_eq_left hh] at hf'
    exact hf'
  exact (hz k hk he).trans_le (sum_nonneg hn)
end Osc
end
end PartSlices

section PartRemote
noncomputable section
namespace Osc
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
  apply b.sum_piece (h.fund.shell_count hm (h.batch hc) j)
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
  refine b.sum_bound (h.fund.slice_count hc) (j := 2399450) ?_ (by decide)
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
  have ht : (tiers.card:ℝ) ≤ b.w 1 := by
    rw [show tiers.card = 3 by decide]
    exact h.fund.num (by norm_num)
  rw [← batch_sum S b T]
  refine b.sum_bound ht (j := 2399452) ?_ (by decide)
  intro a ha
  rw [sum_comm,← batch_sum S b T]
  refine b.sum_bound ht (j := 2399451) ?_ le_rfl
  intro c hc
  rw [sum_comm]
  exact h.remote_batch ha hc
end Hall
end Osc
end
end PartRemote

section PartCommon
noncomputable section
namespace Osc
open Finset
variable {K : ℕ} {S U : Spec K} {b : Base} {T l t : ℝ} {a j : ℤ} {s : Finset ℤ}

def Spec.poor (S : Spec K) (b : Base) (T t : ℝ) (a : ℤ) :=
  (indices T).filter fun j : ℤ => ¬ b.w (-a) ≤ S.amp (j+t)

def common (S U : Spec K) (b : Base) (T t : ℝ) (a : ℤ) :=
  indices T \ (S.poor b T 0 a ∪ U.poor b T t a)

lemma Hall.poor (h : Hall S b T l) (ha : a ≤ 1300000) (t : ℝ) :
    ((S.poor b T t a).card:ℝ) ≤ b.w (2400002-a) := by
  refine h.few (filter_subset ..) ha t ?_
  exact fun _ hj => le_of_not_ge (mem_filter.mp hj).2

lemma keep_sub (S : Spec K) (b : Base) (T : ℝ) : S.keep b T ⊆ indices T :=
  filter_subset _ _

lemma Hall.discard (h : Hall S b T l) :
    (((indices T \ S.keep b T).card):ℝ) ≤ b.w 1100002 := by
  refine (h.few sdiff_subset (a := 1300000) le_rfl 0 ?_).trans (b.le (by decide))
  intro j hj
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hj
  rw [add_zero]
  exact le_of_not_ge (fun he => hn (mem_filter.mpr ⟨hi,he⟩))

lemma Hall.omit_count (h : Hall S b T l) (hu : Hall U b T l)
    (ha : a ≤ 1300000) (t : ℝ) (hs : s ⊆ indices T) :
    ((s \ common S U b T t a).card:ℝ) ≤ b.w (2400003-a) := by
  have hx : s \ common S U b T t a ⊆ S.poor b T 0 a ∪ U.poor b T t a := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    by_contra hn
    exact hj' (mem_sdiff.mpr ⟨hs hj,hn⟩)
  apply (Nat.cast_le.mpr ((card_le_card hx).trans (card_union_le ..))).trans
  rw [Nat.cast_add]
  exact b.add_le (h.poor ha 0) (hu.poor ha t) (by omega) (by omega)

lemma common_sub (S U : Spec K) (b : Base) (T t : ℝ) (a : ℤ) :
    common S U b T t a ⊆ indices T := sdiff_subset

lemma common_level (hj : j ∈ common S U b T t a) (ha : 0 ≤ a) (hb : a ≤ 1300000) :
    Level S b j a ∧ Level U b (j+t) a := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hj
  refine ⟨⟨ha,hb,?_⟩,⟨ha,hb,?_⟩⟩
  · by_contra h
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hi,by simpa only [add_zero] using h⟩))
  · by_contra h
    exact hn (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))

lemma common_pair (hj : j ∈ common S U b T 0 525000) :
    Level S b j 525000 ∧ Level U b j 525000 := by
  simpa only [add_zero] using common_level hj (by decide) (by decide)

lemma Level.loosen {q : ℝ} {c : ℤ} (h : Level S b q a) (ha : a ≤ c) (hc : c ≤ 1300000) :
    Level S b q c := ⟨h.lo.trans ha,hc,(b.le (by omega)).trans h.amp⟩

lemma common_keep (S U : Spec K) (b : Base) (T : ℝ) :
    common S U b T 0 525000 ⊆ S.keep b T ∧ common S U b T 0 525000 ⊆ U.keep b T := by
  have hi := common_sub S U b T 0 525000
  exact ⟨fun _ hj => mem_filter.mpr ⟨hi hj,((common_pair hj).1.loosen (by decide) le_rfl).amp⟩,
    fun _ hj => mem_filter.mpr ⟨hi hj,((common_pair hj).2.loosen (by decide) le_rfl).amp⟩⟩
end Osc
end
end PartCommon

section PartRect
noncomputable section
namespace Osc
open Finset
variable {b : Base} {i j k : ℤ} {s t : Finset ℤ} {f g : ℤ → ℤ → ℂ}

def closeAt (b : Base) (f : ℤ → ℤ → ℂ) (j k : ℤ) :=
  if b.w 1000 ≤ distAt j k then 0 else f j k
def closeRect (b : Base) (f : ℤ → ℤ → ℂ) (s t : Finset ℤ) :=
  ∑ j ∈ s, ∑ k ∈ t, closeAt b f j k

lemma Rich.close_row (h : Rich b) (hf : ∀ k ∈ t, distAt i k ≤ b.w 1000 → ‖f i k‖ ≤ b.w j) :
    ‖∑ k ∈ t, closeAt b f i k‖ ≤ b.w (1001+j) := by
  let z := t.filter (fun k => ¬ b.w 1000 ≤ distAt i k)
  have hx (k) (hk : k ∈ z) : distAt i k ≤ b.w 1000 := le_of_not_ge (mem_filter.mp hk).2
  have he : ∑ k ∈ z, f i k = ∑ k ∈ t, closeAt b f i k := by
    rw [show z = _ from rfl,sum_filter]
    exact sum_congr rfl (fun k _ => by simp only [closeAt,ite_not])
  rw [← he]
  exact b.sum_norm (h.around (by decide : (0:ℤ) ≤ 1000) hx)
    (fun k hk => hf k (mem_filter.mp hk).1 (hx k hk)) le_rfl

lemma Rich.close_rect (h : Rich b) (hs : (s.card:ℝ) ≤ b.w i)
    (hf : ∀ a ∈ s, ∀ c ∈ t, distAt a c ≤ b.w 1000 → ‖f a c‖ ≤ b.w j)
    (he : i+(1001+j) ≤ k) : ‖closeRect b f s t‖ ≤ b.w k :=
  b.sum_norm hs (fun a ha => h.close_row (hf a ha)) he

lemma close_swap (b : Base) (f : ℤ → ℤ → ℂ) (s t : Finset ℤ) :
    closeRect b f s t = closeRect b (fun a c => f c a) t s := by
  unfold closeRect
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => sum_congr rfl (fun c _ => by rw [closeAt,closeAt,dist_flip a c]))

lemma close_sub (b : Base) (f g : ℤ → ℤ → ℂ) (s t : Finset ℤ) :
    closeRect b f s t-closeRect b g s t = closeRect b (fun a c => f a c-g a c) s t := by
  unfold closeRect
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun c _ => ?_)
  unfold closeAt;split <;> simp

lemma close_diff (b : Base) (f : ℤ → ℤ → ℂ) (hs : s ⊆ t) :
    closeRect b f t t - closeRect b f s s =
      closeRect b f (t \ s) t + closeRect b f s (t \ s) := by
  unfold closeRect
  simp only [sum_sdiff_eq_sub hs,sum_sub_distrib]
  abel

lemma Rich.thin_rect (h : Rich b) (hs : s ⊆ t) (ht : ((t \ s).card:ℝ) ≤ b.w i)
    (hf : ∀ a ∈ t, ∀ c ∈ t, ‖f a c‖ ≤ b.w j)
    (he : i+(1001+j)+1 ≤ k) :
    ‖closeRect b f t t - closeRect b f s s‖ ≤ b.w k := by
  rw [close_diff _ _ hs,close_swap _ _ s (t \ s)]
  exact b.lift_add
    (h.close_rect ht (fun a ha c hc _ => hf a (sdiff_subset ha) c hc) le_rfl)
    (h.close_rect ht (fun a ha c hc _ => hf c (hs hc) a (sdiff_subset ha)) le_rfl) he he
end Osc
end
end PartRect

section PartWindowPair
noncomputable section
namespace Osc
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
    (hx : ((S.keep b T \ s).card:ℝ) ≤ b.w 1875003) :
    ‖S.corrSum b T l - S.closeSum b T l s‖ ≤ b.w 2399470 := by
  have he := h.fund.thin_rect (f := S.entry T l) hs hx
    (fun _ hj _ hk => h.entry (keep_mem hj) (keep_mem hk)) (k := 1900000) (by decide)
  have ht := b.lift_add h.cut_cost he (k := 2399470) (by decide) (by decide)
  simpa only [Spec.closeSum,sub_add_sub_cancel] using ht

lemma corr_size (h : Hall S b T l) : ‖S.corrSum b T l‖ ≤ b.w 2401100 := by
  have hx := (Nat.cast_le.mpr (card_le_card (keep_sub S b T))).trans h.count
  have he : ‖S.closeSum b T l (S.keep b T)‖ ≤ b.w 2401050 :=
    h.fund.close_rect hx (fun _ hj _ hk _ => h.entry (keep_mem hj) (keep_mem hk)) (by decide)
  exact (norm_le_norm_sub_add _ _).trans (b.add_le h.cut_cost he (by decide) (by decide))

lemma close_diff (h : Hall S b T l) (hu : Hall U b T l) :
    let q := common S U b T 0 525000
    ‖S.closeSum b T l q - U.closeSum b T l q‖ ≤ b.w 2000000 := by
  let q := common S U b T 0 525000
  have hx := common_sub S U b T 0 525000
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
  have h₁ := h.omit_count hu (a := 525000) (by decide) 0 (keep_sub S b T)
  have h₂ := h.omit_count hu (a := 525000) (by decide) 0 (keep_sub U b T)
  exact b.thru (h.cut_to hs (h₁.trans (b.le (by decide)))) (h.close_diff hu)
    (hu.cut_to ht (h₂.trans (b.le (by decide)))) (by decide) (by decide) (by decide)
end Hall
end Osc
end
end PartWindowPair
