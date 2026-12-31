import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.IMarginal
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SpinLaw

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section

variable {d l : ℕ} {W : Type} [MeasurableSpace W]
  {ρ : Measure W} [IsProbabilityMeasure ρ] {β s : ℝ} {L : Bells d l}

def early (s : ℝ) (L : Bells d l) := L.filter (fun p => decide (p.2 ≤ s))

lemma early_cnt (s : ℝ) (L : Bells d l) (z : E d l) (A : Set ℝ) :
    cnt (early s L) z A = cnt L z (A ∩ Set.Iic s) := by
  unfold cnt early
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  simp [and_assoc,and_comm]
  rw [Bool.and_comm]

lemma early_read (s : ℝ) {L : W → Bells d l} (hm : Readable L) :
    Readable (fun w => early s (L w)) := by
  intro z A hA
  simp only [early_cnt]
  exact hm _ _ (hA.inter measurableSet_Iic)

lemma early_valid (s : ℝ) (hL : valid β L) : valid β (early s L) :=
  ⟨fun p hp => hL.1 p (List.mem_filter.mp hp).1, hL.2.filter _⟩

lemma early_meas (hd : 0 < d) (hβ : 0 < β) (s : ℝ) {L : W → Bells d l}
    (hL : ∀ w, valid β (L w)) (hm : Readable L)
    (F : Perm (X d l) → ℝ) : Measurable (fun w => F (term (early s (L w)))) :=
  term_meas hd hβ (fun w => early_valid s (hL w)) (early_read s hm) F

lemma early_law (hd : 0 < d) (hs : 0 < s) (hb : s ≤ β) {L : W → Bells d l}
    (hL : ∀ w, valid β (L w)) (hm : Readable L)
    (hl : Usha409.countLaw β ρ (fun w => cnt (L w))) (F : Perm (X d l) → ℝ) :
    (∫ w, F (term (early s (L w))) ∂ρ) = avg d l s F := by
  have hv (w) : valid s (early s (L w)) :=
    ⟨fun p hp => ⟨((early_valid s (hL w)).1 p hp).1,
       of_decide_eq_true (List.mem_filter.mp hp).2⟩,(hL w).2.filter _⟩
  have hc : Usha409.countLaw s ρ (fun w => cnt (early s (L w))) := by
    intro n u A k hA hdis
    have he (i) : A i ∩ Set.Iic s = A i :=
      Set.inter_eq_left.mpr fun _ h => ((hA i).2 h).2
    simp only [early_cnt,he]
    exact hl n u A k (fun i =>
      ⟨(hA i).1,(hA i).2.trans (Set.Ioc_subset_Ioc_right hb)⟩) hdis
  exact (directLaw hd hs hv (early_read s hm) hc F).2

lemma early_zero (hL : valid β L) : term (early 0 L) = 1 := by
  have he : early 0 L = [] := List.filter_eq_nil_iff.mpr fun p hp hh =>
    (hL.1 p hp).1.not_ge (of_decide_eq_true hh)
  simp [he,term]
private lemma early_split (s : ℝ) (hL : valid β L) :
    L = L.filter (fun p => decide (p.2 ≤ s)) ++ L.filter (fun p => decide (s < p.2)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp hL.2
    by_cases hs : p.2 ≤ s
    · have he := ih ⟨fun _ h => hL.1 _ (List.mem_cons_of_mem _ h),hl⟩
      simpa only [List.filter_cons,decide_eq_true hs,decide_eq_false (not_lt.mpr hs),
        Bool.false_eq_true, ↓reduceIte, List.cons_append,List.cons.injEq,true_and] using he
    · have hgt (q) (hq : q ∈ L) := (lt_of_not_ge hs).trans (hp q hq)
      have h1 : L.filter (fun p => decide (p.2 ≤ s)) = [] :=
        List.filter_eq_nil_iff.mpr fun q hq h => (not_le.mpr (hgt q hq)) (of_decide_eq_true h)
      have h2 : L.filter (fun p => decide (s < p.2)) = L :=
        List.filter_eq_self.mpr fun q hq => decide_eq_true (hgt q hq)
      simp [hs,lt_of_not_ge hs,h1,h2]


lemma spin_conjugate (s : ℝ) (hL : valid β L) :
    term (spin β s L) = term (early s L) * term L * (term (early s L))⁻¹ := by
  let R := L.filter (fun p => decide (s < p.2))
  have h : term L = term R * term (early s L) := by
    conv_lhs => rw [early_split s hL]
    simp [term,R,early]
  rw [h, ← mul_assoc, mul_inv_cancel_right]
  simp only [term,spin,early,R,List.map_map, Function.comp_def, List.map_append, List.reverse_append,
    List.prod_append]

end
end Hide801
