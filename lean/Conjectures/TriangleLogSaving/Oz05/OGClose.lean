import Conjectures.TriangleLogSaving.Oz05.OGKernel
import Conjectures.TriangleLogSaving.Oz05.OGMeet
import Conjectures.TriangleLogSaving.Oz05.OGRule
import Conjectures.TriangleLogSaving.Oz05.OGFind

namespace OZG
open Finset RowZ0.Gale

variable {e b k a x : ℕ} {s : List ℕ} {m d : ℕ → ℝ}

theorem force_zero (h : Scene e m d) {l : List ℕ}
    (ha : ∀ i ∈ l, i ∈ active e m d) (hg : sidesGap x l = true) : x < 171 ∧ d x = 0 := by
  simp only [sidesGap,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.not_eq_true',incl,beq_iff_eq] at hg
  obtain ⟨hx,j,hj,ht,i,hi,hn,sub⟩ := hg
  refine ⟨hx,h.wall (ha _ hi) (ha _ hj) (sub_code sub)
    (mem_row.mpr ⟨mem_range.mpr hx,ht⟩) ?_⟩
  intro hr
  rw [(mem_row.mp hr).2] at hn
  cases hn

def appropriate (b : ℕ) (d : ℕ → ℝ) (s : List ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, linked b i j = true → sig b d i = sig b d j

theorem gap_absurd (hb : b ∈ range 3) (h : Scene e m d)
    (hl : listed (sig b d) a s) (ag : appropriate b d s)
    {l : List ℕ} (ha : ∀ i ∈ l, i ∈ active e m d)
    (ok : pushGap b s l k = true) : False := by
  unfold pushGap at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨ht,hz⟩ := force_zero h ha ok.1
  have aux := lift_faithful (faithful_base hb d) (t := chooseX b (tag s) k)
    (by omega) (by rw [vanishes,ite_eq_left ht]; exact hz)
  exact reject hl aux ag (lift_packed hb (by omega)) ok.2

theorem ext_absurd (hb : b ∈ range 3) (hl : listed (sig b d) 183 s)
    (ag : appropriate b d s) (ok : outside b s = true) : False := by
  refine exclude hl (faithful_base hb d) ag ?_
  unfold outside at ok
  generalize clusters b s = l at *
  split at ok
  · rw [bne_iff_ne] at ok
    exact ok
  · contradiction

theorem checked_absurd (hb : b ∈ range 3) (hk : k ∈ candidate b) (h42 : k < 42)
    (he : e ∈ I) (h : Scene e m d) (hl : listed (sig b d) a s)
    (act : ∀ i ∈ s, label b i ∈ active e m d)
    (extraAct : a ≠ 183 → lin d (181+k) ≠ 0 → 181+k ∈ active e m d)
    (ok : checkSupport b s = true) : False := by
  have lt : ∀ i ∈ s, i < 183 := by
    intro i hi
    by_contra hn
    exact ((hl.2.2.2.2 _).mp hi).2.2 (ite_eq_right hn)
  have ag : appropriate b d s := by
    intro i hi j hj hz
    rw [sig,sig,ite_eq_left (lt i hi),ite_eq_left (lt j hj)]
    exact tied_of_link h (act i hi) (act j hj) hz
  have ma : ∀ i ∈ s.map (label b), i ∈ active e m d := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact act j hj
  simp only [checkSupport,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with (ok|ok)|⟨outsideOk,more⟩
  · exact reject hl (faithful_base hb d) ag (base_packed hb) ok
  · exact gap_absurd hb h hl ag ma ok
  by_cases ha : a = 183
  · exact ext_absurd hb (ha ▸ hl) ag outsideOk
  have supportOk := List.all_eq_true.mp more k hk
  rw [repair,Bool.and_eq_true] at supportOk
  by_cases hz : lin d (181+k) = 0
  · have van : vanishes d (171+k) := by
      simpa [vanishes] using hz
    exact reject hl (lift_faithful (faithful_base hb d) (by omega) van) ag
      (lift_packed hb (by omega)) supportOk.1
  have ak := extraAct ha hz
  have touchAll : (s.all fun i => touch (code (181+k)) (onRow b i)) = true :=
    List.all_eq_true.mpr fun i hi => touch_of_meet (h.common he ak (act i hi))
  rw [ite_eq_left touchAll] at supportOk
  apply gap_absurd hb h hl ag _ supportOk.2
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact ak
  · exact ma _ hi

/-- For a fixed pair and a third repair, no nonzero difference can hide. -/
theorem no_hidden (hb : b ∈ range 3) (hk : k ∈ candidate b) (h42 : k < 42)
    (root : ∀ i < 183, rootTest b (checkSupport b) i = true)
    (he : e ∈ I) (h : Scene e m d) (ha : a < 184)
    (act : ∀ i < 183, i ≠ a → lin d (label b i) ≠ 0 → label b i ∈ active e m d)
    (extraAct : a ≠ 183 → lin d (181+k) ≠ 0 → 181+k ∈ active e m d) :
    ∀ x ∈ D, d x = 0 := by
  classical
  let S := (range 184).filter fun i => i ≠ a ∧ sig b d i ≠ 0
  have mb (i : ℕ) : i ∈ S ↔ i < 184 ∧ i ≠ a ∧ sig b d i ≠ 0 := by
    simp [S]
  have lt : ∀ i ∈ S, i < 183 := by
    intro i hi
    by_contra hn
    exact ((mb _).mp hi).2.2 (ite_eq_right hn)
  have useS : ∀ i ∈ S, label b i ∈ active e m d := by
    intro i hi
    have hz := ((mb _).mp hi).2
    apply act i (lt _ hi) hz.1
    simpa only [sig,ite_eq_left (lt _ hi)] using hz.2
  have empty : ¬ S.Nonempty := by
    intro hn
    obtain ⟨s,nd,ms,hc⟩ := cover_test root S lt hn fun i hi j hj =>
      touch_of_meet (h.common he (useS _ hi) (useS _ hj))
    have hl : listed (sig b d) a s := by
      refine ⟨ha,fun hh => ((mb _).mp ((ms _).mp hh)).2.1 rfl,nd,?_,
        fun i => (ms i).trans (mb i)⟩
      obtain ⟨i,hi⟩ := hn
      have : i ∈ s := (ms i).mpr hi
      exact List.ne_nil_of_mem this
    exact checked_absurd hb hk h42 he h hl (fun i hi => useS _ ((ms _).mp hi)) extraAct hc
  have hs (i : ℕ) (hi : i < 184) (ne : i ≠ a) : sig b d i = 0 := by
    by_contra hn
    exact empty ⟨i,(mb i).mpr ⟨hi,ne,hn⟩⟩
  have hz : sig b d a = 0 := by
    have bal := faithful_base hb d
    have only : ∀ j : Fin 5, sig b d a * ((base b a).get j : ℝ) = 0 := by
      intro j
      have bsum := bal j
      rw [sum_eq_single_of_mem a (mem_range.mpr ha)] at bsum
      · exact bsum
      · intro i hi ne
        rw [term,hs i (mem_range.mp hi) ne,zero_mul]
    have avail : ∀ u ∈ range 3, ∀ i ∈ range 184, ∃ j : Fin 5, (base u i).get j ≠ 0 := by
      decide +kernel
    obtain ⟨j,hj⟩ := avail b hb a (mem_range.mpr ha)
    exact (mul_eq_zero.mp (only j)).resolve_right (by exact_mod_cast hj)
  apply PairErasure.full_rank
  intro i hi
  have hi' : i < 181 := mem_range.mp hi
  rw [← old_sig hi' b]
  by_cases eq : i = a
  · exact eq.symm ▸ hz
  exact hs i (by omega) eq

end OZG
