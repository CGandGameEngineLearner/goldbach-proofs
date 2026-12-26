import Conjectures.TriangleLogSaving.Ou01.Bridge
import Conjectures.TriangleLogSaving.Ou01.Rank
import Conjectures.TriangleLogSaving.Oz02.Classify

namespace OZFinite
open Finset

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem oldCodes : ∀ i : Fin 181, ouRM i.val = PairErasure.code i.val := by decide +kernel

theorem oldRows (i : ℕ) (hi : i < 181) : ouRow i = PairErasure.row i := by
  unfold ouRow PairErasure.row
  have h : ouRM i = PairErasure.code i := oldCodes ⟨i,hi⟩
  rw [h]
  rfl

theorem full : Full := by
  intro w hw
  apply PairErasure.full_rank
  intro i hi
  have hi' : i < 181 := mem_range.mp hi
  have h := hw i hi'
  rw [oldRows i hi'] at h
  exact h

def Unique (M : Finset (Finset ℕ)) : Prop :=
  ∀ w v : ℕ → ℝ, PairErasure.Pos w → PairErasure.Pos v →
    (∀ C ∈ M, (PairErasure.obs C w)^2 = (PairErasure.obs C v)^2) →
    ∀ x ∈ range 171, w x = v x

def Safe (M : Finset (Finset ℕ)) : Prop := ∀ C ∈ M, Unique (M.erase C)

def family (m : ℕ) := PairErasure.M ∪ additions m

theorem mem_family (m : ℕ) (U : Finset ℕ) :
    U ∈ family m ↔ ∃ i < 187, included m i = true ∧ ouRow i = U := by
  rw [family, mem_union, PairErasure.M, additions,mem_image,mem_image]
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩)
    · have hi' : i < 181 := mem_range.mp hi
      exact ⟨i,by omega,by simp [included,hi'],oldRows i hi'⟩
    · obtain ⟨hj',ht⟩ := mem_filter.mp hj
      have h6 : j < 6 := mem_range.mp hj'
      exact ⟨181+j,by omega,by simp [included,ht],extra_rows ⟨j,h6⟩⟩
  · rintro ⟨i,hi,hin,rfl⟩
    by_cases h : i < 181
    · exact Or.inl ⟨i,mem_range.mpr h,(oldRows i h).symm⟩
    right
    have h6 : i - 181 < 6 := by omega
    have he : 181 + (i-181) = i := by omega
    have hh : m.testBit (i-181) = true := by simpa [included,h] using hin
    refine ⟨i-181,mem_filter.mpr ⟨mem_range.mpr h6,hh⟩,?_⟩
    have hz : ouRow (181 + (i-181)) = extra (i-181) := extra_rows ⟨i-181,h6⟩
    rw [he] at hz
    exact hz.symm

theorem unique_iff (m : ℕ) : Unique (family m) ↔ Valid false m := by
  constructor
  · intro h e he w v hw hv hs
    apply h w v hw hv
    intro C hc
    obtain ⟨i,hi,hi',rfl⟩ := (mem_family m C).mp hc
    exact hs i hi hi' (by have := he.resolve_left (by decide); omega)
  · intro h w v hw hv hs
    apply h 187 (.inr rfl) w v hw hv
    intro i hi hi' _
    exact hs (ouRow i) ((mem_family m _).mpr ⟨i,hi,hi',rfl⟩)

theorem safe_iff (m : ℕ) : Safe (family m) ↔ Valid true m := by
  constructor
  · intro h e _ w v hw hv hs
    by_cases he : ouRow e ∈ family m
    · apply h _ he w v hw hv
      intro C hc
      obtain ⟨hn,hc'⟩ := mem_erase.mp hc
      obtain ⟨i,hi,hi',rfl⟩ := (mem_family m _).mp hc'
      exact hs i hi hi' (fun h' => hn (congrArg ouRow h'))
    · have h0 : ouRow 0 ∈ family m := (mem_family m _).mpr ⟨0,by decide,by simp [included],rfl⟩
      apply h _ h0 w v hw hv
      intro C hc
      have h' := (mem_erase.mp hc).2
      obtain ⟨i,hi,hi',rfl⟩ := (mem_family m _).mp h'
      exact hs i hi hi' (fun eq => he (eq ▸ h'))
  · intro h C hc w v hw hv hs
    obtain ⟨e,he,he',rfl⟩ := (mem_family m _).mp hc
    apply h e (.inl rfl) w v hw hv
    intro i hi hi' hne
    exact hs (ouRow i) (mem_erase.mpr ⟨fun h' => hne (ouInj i e hi he h'),
      (mem_family m _).mpr ⟨i,hi,hi',rfl⟩⟩)

theorem answer (H : Finset (Finset ℕ)) (hh : H ∈ inside.powerset) :
    (Unique (PairErasure.M ∪ H) ↔ ShapeI H) ∧
    (Safe (PairErasure.M ∪ H) ↔ ShapeS H) := by
  rw [all_choices] at hh
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hh
  have h := classified full m (mem_range.mp hm)
  exact ⟨(unique_iff m).trans h.1,(safe_iff m).trans h.2⟩

end OZFinite
