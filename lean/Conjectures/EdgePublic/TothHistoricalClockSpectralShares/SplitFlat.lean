import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Split

noncomputable section
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory Air495
open scoped Classical
namespace HC10

variable {A : Type} {m : ℕ}

lemma flat_succ (x : Vec (m+1) (List A)) :
    flat x = x 0 ++ flat (fun i : Fin m => x i.succ) := by
  simp only [flat, List.ofFn_succ, List.flatten_cons]

private lemma count_flat [DecidableEq A] (a : A) (x : Vec m (List A)) :
    (flat x).count a = ∑ j, (x j).count a := by
  induction m with
  | zero => simp [flat]
  | succ m ih =>
    rw [flat_succ, List.count_append, ih, Fin.sum_univ_succ]

private lemma count_block [DecidableEq A] (q : A → Fin m) (a : A) (j : Fin m) (w : List A) :
    (block q w j).count a = if q a = j then w.count a else 0 := by
  induction w with
  | nil => simp [block]
  | cons b w ih =>
    rw [block_cons]
    by_cases h : b = a
    · subst b
      by_cases he : q a = j <;> simp [he, ih]
    · by_cases he : q b = j <;> simp [he, ih, h]

lemma flat_perm (q : A → Fin m) (w : List A) : (flat (block q w)).Perm w := by
  apply List.perm_iff_count.mpr
  intro a
  rw [count_flat]
  simp [count_block]

lemma flat_insert (x : Vec m (List A)) (j : Fin m) (hj : x j = []) (a : A) :
    (flat (Function.update x j [a])).Perm (a::flat x) := by
  apply List.perm_iff_count.mpr
  intro b
  rw [count_flat, List.count_cons, count_flat, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => (x i).count b) (Finset.mem_univ j)]
  have he : (∑ i ∈ Finset.univ.erase j, (Function.update x j [a] i).count b) =
      ∑ i ∈ Finset.univ.erase j, (x i).count b := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he, hj, Function.update_self, List.count_cons, List.count_nil, zero_add, zero_add, add_comm]

variable [MeasurableSpace A]

lemma cat_meas : Measurable (fun p : List A × List A => p.1 ++ p.2) := by
  suffices h : Measurable (fun p : List A × List A => p.2 ++ p.1) from h.comp measurable_swap
  apply listProdMeas
  intro n
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.nil_append]
    exact measurable_fst
  | succ n ih =>
    simp only [List.ofFn_succ, List.cons_append]
    have ht : Measurable (fun p : List A × (Fin (n+1) → A) =>
        (p.1, fun i : Fin n => p.2 i.succ)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    exact consMeas.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk (ih.comp ht))

lemma flat_meas : Measurable (flat (m := m) (B := A)) := by
  induction m with
  | zero =>
    change Measurable (fun v : Vec 0 (List A) => flat v)
    simp only [flat, List.ofFn_zero]
    exact measurable_const
  | succ m ih =>
    have ht : Measurable (fun v : Vec (m+1) (List A) => fun i : Fin m => v i.succ) :=
      Measurable.of_eval fun i => measurable_pi_apply i.succ
    change Measurable (fun v : Vec (m+1) (List A) => flat v)
    simp only [flat_succ]
    exact cat_meas.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

lemma filter_meas (p : A → Bool) (hp : MeasurableSet {x | p x = true}) :
    Measurable (fun w : List A => w.filter p) := by
  apply (listMeas _).mpr
  intro n
  induction n with
  | zero =>
    simp only [List.ofFn_zero]
    exact measurable_const
  | succ n ih =>
    have ht : Measurable (fun v : Fin (n+1) → A => fun i : Fin n => v i.succ) :=
      Measurable.of_eval fun i => measurable_pi_apply i.succ
    simp only [List.ofFn_succ, List.filter_cons]
    have hm : MeasurableSet {v : Fin (n+1) → A | p (v 0) = true} := hp.preimage (measurable_pi_apply 0)
    exact Measurable.ite hm
      (consMeas.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))) (ih.comp ht)

def liftF {d l : ℕ} (f : Air495.Y → ℝ) (x : Vec m (Z d l)) : ℝ :=
  f (score (flat x))

lemma lift_meas (d l m : ℕ) (f : Air495.Y → ℝ) :
    Measurable (liftF (d := d) (l := l) (m := m) f) :=
  (scoreAny f).comp flat_meas

variable {d l : ℕ} {β : ℝ} {q : E d l × ℝ → Fin m}

lemma lift_avg (hd : 3 ≤ d) (hβ : 0 < β) (hq : Measurable q) (f : Air495.Y → ℝ)
    (_hf : ∃ C, ∀ y, |f y| ≤ C) :
    (∫ x, liftF f x ∂Measure.pi (cells (mark d l β) (vol d l β) q)) =
    ∫ w, f (score w) ∂clocks d l β := by
  let _ := markProb d l hd hβ
  rw [← split_law _ _ q (markVolPos d l hd hβ) hq,
    integral_map (block_meas q hq).aemeasurable (lift_meas d l m f).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [clocks_valid d l hd hβ] with w hw
  exact congrArg f (scorePerm _ _ (flat_perm q w).symm hw).symm

end HC10
end
