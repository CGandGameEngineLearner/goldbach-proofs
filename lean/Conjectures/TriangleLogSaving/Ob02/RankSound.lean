import Conjectures.TriangleLogSaving.Ob02.RankCheck
namespace OBTwo
open Finset OBPack
set_option maxRecDepth 4096 in
lemma bsub {i : ℕ} (hi : i ∈ O) : band i ⊆ D := by
  have h : i < 176 := mem_range.mp (mem_sdiff.mp hi).1
  unfold band
  split
  · exact Subset.rfl
  exact fun x hx => mem_range.mpr (subtest ⟨i,by omega⟩ x hx)
set_option maxRecDepth 4096 in
lemma bookLaw {i : ℕ} (hi : i ∈ O) : book i = code 171 (cell i) := by
  have e : D.filter (· ∈ band i) = band i := by
    ext x
    simp only [mem_filter,and_iff_right_of_imp (fun h => bsub hi h)]
  change (∑ x ∈ band i, B^x) = ∑ x ∈ D, cell i x * B^x
  conv_lhs => rw [← e,sum_filter]
  simp only [cell,ite_mul,one_mul,zero_mul]
set_option maxRecDepth 4096 in
lemma atomLaw (i : ℕ) (hi : i < 171) : unitCode i = code 171 (atom i) := by
  simp [OBPack.code,atom,unitCode,ite_mul,hi]
set_option maxRecDepth 4096 in
lemma dotAtom (a : ℕ → ℝ) (i : ℕ) (hi : i < 171) : dot 171 (atom i) a = a i := by
  simp [dot,atom,ite_mul,hi]
set_option maxRecDepth 4096 in
lemma stepSound (v : Pivot) (s : soundStep v) (d : List ℕ)
    (h : allowed v d) (a : ℕ → ℝ)
    (zero : ∀ i ∈ O, dot 171 (cell i) a = 0)
    (old : ∀ i ∈ d, i < 171 ∧ a i = 0) : v.x < 171 ∧ a v.x = 0 := by
  obtain ⟨x,m,l,bd,eq⟩ := s
  have k := transfer 171 cell atom book unitCode v.l ((v.x,v.m)::v.t)
    (fun p hp => bookLaw (l p hp))
    (by
      intro p hp
      apply atomLaw
      rcases List.mem_cons.mp hp with rfl | ht
      · exact x
      · exact (old _ (h p ht)).1)
    (by intro i j;unfold cell;split <;> norm_num)
    (by intro i j;unfold atom;split <;> norm_num) bd eq
  have z : dot 171 (row atom ((v.x,v.m)::v.t)) a = 0 := by
    apply Eq.trans _ (dotZero 171 cell v.l a (fun p hp => zero _ (l p hp)))
    unfold dot
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [k i (mem_range.mp hi)]
  have r : dot 171 (row atom v.t) a = 0 := by
    apply dotZero
    intro p hp
    obtain ⟨u,q⟩ := old _ (h p hp)
    rwa [dotAtom _ _ u]
  rw [consDot,dotAtom _ _ x,r,add_zero] at z
  exact ⟨x,(mul_eq_zero.mp z).resolve_left (by exact_mod_cast m)⟩

set_option maxRecDepth 4096 in
def sequenceOK : List Pivot → List ℕ → Bool
  | [], _ => true
  | v::l, d => decide (allowed v d) && sequenceOK l (v.x::d)
set_option maxRecDepth 4096 in
lemma solve (l : List Pivot) (d : List ℕ) (s : okR l) (h : sequenceOK l d = true)
    (a : ℕ → ℝ) (zero : ∀ i ∈ O, dot 171 (cell i) a = 0)
    (old : ∀ i ∈ d, i < 171 ∧ a i = 0) : ∀ i ∈ l.map Pivot.x, a i = 0 := by
  induction l generalizing d with
  | nil => exact fun i hi => absurd hi (List.not_mem_nil)
  | cons v l ih =>
    rw [sequenceOK] at h
    have hg := Bool.and_eq_true _ _ |>.mp h
    have head := stepSound v (s v List.mem_cons_self) d (of_decide_eq_true hg.1) a zero old
    have step : ∀ i ∈ v.x :: d, i < 171 ∧ a i = 0 := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | oldi
      · exact head
      · exact old _ oldi
    intro i hi
    rw [List.map_cons] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact head.2
    exact ih (v.x::d) (fun p hp => s p (List.mem_cons_of_mem _ hp)) hg.2 step i hi
end OBTwo
