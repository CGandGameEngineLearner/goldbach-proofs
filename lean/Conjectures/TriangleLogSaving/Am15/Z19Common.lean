import Conjectures.TriangleLogSaving.Am15.Z18AimLip

section PartCommon
noncomputable section
namespace Many
open Osc Finset
open scoped Classical
variable {K : ℕ} {S U : Spec K} {b : Base} {T l t : ℝ} {a j : ℤ} {s : Finset ℤ}

def common (S U : Spec K) (b : Base) (T t : ℝ) (a : ℤ) :=
  (indices T).filter fun j : ℤ => Level S b j a ∧ Level U b (j+t) a

lemma common_sub (S U : Spec K) (b : Base) (T t : ℝ) (a : ℤ) :
    common S U b T t a ⊆ indices T := filter_subset _ _

lemma common_level (hj : j ∈ common S U b T t a) : Level S b j a ∧ Level U b (j+t) a :=
  (mem_filter.mp hj).2

lemma common_pair (hj : j ∈ common S U b T 0 100000) :
    Level S b j 100000 ∧ Level U b j 100000 := by
  simpa only [add_zero] using common_level hj

def Spec.keep (S : Spec K) (b : Base) (T : ℝ) := common S S b T 0 2280000

lemma keep_sub (S : Spec K) (b : Base) (T : ℝ) : S.keep b T ⊆ indices T :=
  common_sub ..

lemma keep_mem (hj : j ∈ S.keep b T) : j ∈ indices T := keep_sub _ _ _ hj

lemma keep_pair (hj : j ∈ indices T) (hl : Level S b j 2280000) :
    j ∈ S.keep b T := mem_filter.mpr ⟨hj,hl,by simpa only [add_zero] using hl⟩

lemma common_keep (S U : Spec K) (b : Base) (T : ℝ) :
    common S U b T 0 100000 ⊆ S.keep b T ∧ common S U b T 0 100000 ⊆ U.keep b T := by
  have hi := common_sub S U b T 0 100000
  exact ⟨fun _ hj => keep_pair (hi hj) ((common_pair hj).1.loosen (by decide) le_rfl),
    fun _ hj => keep_pair (hi hj) ((common_pair hj).2.loosen (by decide) le_rfl)⟩

lemma split_card {A : Type} {s : Finset A} (p q : A → Prop) (i : ℤ)
    (hh : ∀ j ∈ s, p j ∨ q j)
    (hp : ∀ v : Finset A, v ⊆ s → (∀ j ∈ v, p j) → (v.card:ℝ) ≤ b.w i)
    (hq : ∀ v : Finset A, v ⊆ s → (∀ j ∈ v, q j) → (v.card:ℝ) ≤ b.w i) :
    (s.card:ℝ) ≤ b.w (i+1) := by
  have hx : s ⊆ s.filter p ∪ s.filter q := by
    intro j hj
    exact mem_union.mpr ((hh j hj).imp (fun hu => mem_filter.mpr ⟨hj,hu⟩)
      (fun hu => mem_filter.mpr ⟨hj,hu⟩))
  apply (Nat.cast_le.mpr ((card_le_card hx).trans (card_union_le ..))).trans
  rw [Nat.cast_add]
  exact b.add_le (hp _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
    (hq _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2)) le_rfl le_rfl

lemma not_common (hi : j ∈ indices T) (hn : j ∉ common S U b T t a) :
    (¬ Level S b j a) ∨ ¬ Level U b (j+t) a := by
  exact or_iff_not_imp_left.mpr fun h h' => hn (mem_filter.mpr ⟨hi,not_not.mp h,h'⟩)

lemma Hall.omit_count (h : Hall S b T l) (hu : Hall U b T l)
    (t : ℝ) (hs : s ⊆ indices T) :
    ((s \ common S U b T t 100000).card:ℝ) ≤ b.w 2300002 := by
  refine split_card (fun j : ℤ => ¬ Level S b j 100000)
    (fun j => ¬ Level U b (j+t) 100000) 2300001
    (fun _ hj => not_common (hs (mem_sdiff.mp hj).1) (mem_sdiff.mp hj).2) ?_ ?_
  · intro v hv hp
    refine (h.few_bad (hv.trans (sdiff_subset.trans hs)) (a := 100000) le_rfl (by decide) 0 ?_
      (fun _ _ => .inl rfl)).trans (b.le (by decide))
    simpa only [add_zero] using hp
  intro v hv hp
  exact (hu.few_bad (a := 100000) (hv.trans (sdiff_subset.trans hs)) le_rfl (by decide) t hp
    (fun _ _ => .inl rfl)).trans (b.le (by decide))

lemma Hall.discard_pair (h : Hall S b T l) (t : ℝ) :
    ((indices T \ common S S b T t 2280000).card:ℝ) ≤ b.w 1640003 := by
  refine split_card (fun j : ℤ => ¬ Level S b j 2280000)
    (fun j => ¬ Level S b (j+t) 2280000) 1640002
    (fun _ hj => not_common (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2) ?_ ?_
  · intro v hv hp
    refine h.few_tiny (hv.trans sdiff_subset) 0 ?_
    simpa only [add_zero] using hp
  exact fun v hv hp => h.few_tiny (hv.trans sdiff_subset) t hp

lemma Hall.discard (h : Hall S b T l) :
    ((indices T \ S.keep b T).card:ℝ) ≤ b.w 1640003 := h.discard_pair 0
end Many
end
end PartCommon

section PartTiers
noncomputable section
namespace Many
open Osc Finset
open scoped Classical
variable {K : ℕ} {S : Spec K} {b : Base} {T l t : ℝ} {j a c : ℤ}

def tiers := Icc (100000:ℤ) 2280000
def tierSize (a : ℤ) := if a = 100000 then (2400002:ℤ) else 2400003-a
def tierSave (a : ℤ) := if a = 100000 then (650000:ℤ) else 0

lemma tiers_iff : a ∈ tiers ↔ 100000 ≤ a ∧ a ≤ 2280000 := mem_Icc
lemma tier_pos (ha : a ∈ tiers) : 0 ≤ a ∧ a ≤ 2280000 := by rw [tiers_iff] at ha;omega
lemma tier_save (a : ℤ) : tierSave a = 0 ∨ a = 100000 ∧ tierSave a = 650000 := by
  unfold tierSave;split <;> simp_all
lemma tier_count (hr : Rich b) : (tiers.card:ℝ) ≤ b.w 1 := by
  rw [tiers,Int.card_Icc]
  apply hr.num
  norm_num

lemma tier_bound (ha : a ∈ tiers) (hc : c ∈ tiers) (hac : a ≤ c)
    {m : ℤ} (hm : 1000 ≤ m) (he : m ≤ stopAt c) :
    tierSize a + (if m = stopAt c then tierSize c else m+2) +
      (410-m-min m (tierSave a)) ≤ 2399450 := by
  rw [tiers_iff] at ha hc
  unfold stopAt at *
  unfold tierSize tierSave
  split_ifs <;> omega

def Spec.options (S : Spec K) (b : Base) (T t : ℝ) (j : ℤ) :=
  tiers.filter fun a => j ∈ common S S b T t a
def Spec.rank (S : Spec K) (b : Base) (T t : ℝ) (j : ℤ) :=
  if h : (S.options b T t j).Nonempty then (S.options b T t j).min' h else 2280000
def Spec.group (S : Spec K) (b : Base) (T t : ℝ) (a : ℤ) :=
  (common S S b T t 2280000).filter fun j => S.rank b T t j = a
def Spec.batch (S : Spec K) (b : Base) (T : ℝ) (a : ℤ) := S.group b T 0 a

lemma options_nonempty (hj : j ∈ common S S b T t 2280000) :
    (S.options b T t j).Nonempty :=
  ⟨2280000,mem_filter.mpr ⟨tiers_iff.mpr ⟨by decide,le_rfl⟩,hj⟩⟩
lemma rank_mem (hj : j ∈ common S S b T t 2280000) :
    S.rank b T t j ∈ S.options b T t j := by
  rw [Spec.rank,dif_pos (options_nonempty hj)]
  exact min'_mem _ _
lemma group_common (hj : j ∈ S.group b T t a) : j ∈ common S S b T t a := by
  obtain ⟨hx,rfl⟩ := mem_filter.mp hj
  exact (mem_filter.mp (rank_mem hx)).2
lemma group_mem (hj : j ∈ S.group b T t a) : j ∈ indices T :=
  common_sub _ _ _ _ _ _ (group_common hj)
lemma batch_mem (hj : j ∈ S.batch b T a) : j ∈ indices T := group_mem hj
lemma batch_level (hj : j ∈ S.batch b T a) : Level S b j a :=
  (common_level (group_common hj)).1

lemma group_not (ha : 100000 < a) (hb : a ≤ 2280000) (hj : j ∈ S.group b T t a) :
    j ∉ common S S b T t (a-1) := by
  intro hh
  obtain ⟨hx,he⟩ := mem_filter.mp hj
  have hm : a-1 ∈ S.options b T t j := mem_filter.mpr ⟨tiers_iff.mpr (by omega),hh⟩
  rw [Spec.rank,dif_pos (options_nonempty hx)] at he
  have hl := min'_le _ _ hm
  omega
end Many
end
end PartTiers

section PartGroupSize
noncomputable section
namespace Many
open Osc Finset
open scoped Classical
variable {K : ℕ} {S : Spec K} {b : Base} {T l t : ℝ} {j a : ℤ}

lemma Hall.size_group (h : Hall S b T l) (ha : a ∈ tiers) (t : ℝ) :
    ((S.group b T t a).card:ℝ) ≤ b.w (tierSize a) := by
  have hs : S.group b T t a ⊆ indices T := fun _ hj => group_mem hj
  obtain ⟨hl,hu⟩ := tiers_iff.mp ha
  unfold tierSize
  split_ifs with he
  · exact (Nat.cast_le.mpr (card_le_card hs)).trans h.count
  have hx : 100000 < a := by omega
  rw [show 2400003-a = (2400001-(a-1))+1 by omega]
  refine split_card (fun j : ℤ => ¬ Level S b j (a-1))
    (fun j => ¬ Level S b (j+t) (a-1)) _
    (fun _ hj => not_common (hs hj) (group_not hx hu hj)) ?_ ?_
  · intro v hv hp
    refine h.few_bad (hv.trans hs) (by omega : 100000 ≤ a-1) (by omega) 0 ?_ ?_
    · simpa only [add_zero] using hp
    intro i hi
    exact Or.inr (by simpa only [add_zero] using (common_level (mem_filter.mp (hv hi)).1).1)
  intro v hv hp
  exact h.few_bad (hv.trans hs) (by omega) (by omega) t hp
    (fun _ hi => Or.inr (common_level (mem_filter.mp (hv hi)).1).2)

lemma Hall.batch (h : Hall S b T l) (ha : a ∈ tiers) :
    ((S.batch b T a).card:ℝ) ≤ b.w (tierSize a) := h.size_group ha 0

lemma group_sum {M : Type} [AddCommMonoid M] (S : Spec K) (b : Base) (T t : ℝ) (f : ℤ → M) :
    ∑ a ∈ tiers, ∑ j ∈ S.group b T t a, f j = ∑ j ∈ common S S b T t 2280000, f j :=
  sum_fiberwise_of_maps_to (g := S.rank b T t)
    (fun j hj => (mem_filter.mp (rank_mem hj)).1) f
lemma batch_sum (S : Spec K) (b : Base) (T : ℝ) (f : ℤ → ℝ) :
    ∑ a ∈ tiers, ∑ j ∈ S.batch b T a, f j = ∑ j ∈ S.keep b T, f j :=
  group_sum _ _ _ 0 f
end Many
end
end PartGroupSize

section PartSlices
noncomputable section
namespace Many
open Osc
open Finset
open scoped Classical

variable {b : Base} {s : Finset ℤ} {a c j k m : ℤ}

lemma slice_count (h : Rich b) (hc : c ∈ tiers) : ((slices c).card:ℝ) ≤ b.w 1 := by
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

lemma shell_count (h : Rich b) (hm : m ∈ slices c)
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
end Many
end
end PartSlices
