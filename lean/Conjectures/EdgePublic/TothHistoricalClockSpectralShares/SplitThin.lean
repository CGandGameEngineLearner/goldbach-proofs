import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SplitFlat

noncomputable section
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory Air495
open scoped Classical
namespace HC10

variable {d l m : ℕ} {β : ℝ} {q : E d l × ℝ → Fin m}

lemma valid_append_ae (hd : 3 ≤ d) (hβ : 0 < β) {w : Z d l} (hw : valid w) :
    ∀ᵐ v ∂clocks d l β, valid (w ++ v) := by
  let _ := markProb d l hd hβ
  have hvr {n : ℕ} (a : Fin n → E d l × ℝ) :
      (∀ x ∈ List.ofFn a, valid (x::w)) ↔ ∀ i, valid (a i :: w) := by
    constructor
    · intro h i
      exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro h x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact h i
  have ha : ∀ᵐ v ∂clocks d l β, ∀ x ∈ v, valid (x::w) := by
    have hm : MeasurableSet {v : Z d l | ∀ x ∈ v, valid (x::w)} := by
      rw [listSetMeas]
      intro n
      have he : {a : Fin n → E d l × ℝ | List.ofFn a ∈ {v | ∀ x ∈ v, valid (x::w)}} =
          ⋂ i : Fin n, {a | valid (a i :: w)} := by
        ext a
        rw [Set.mem_iInter]
        exact hvr a
      rw [he]
      refine MeasurableSet.iInter fun i => ?_
      have hi : Measurable (fun a : Fin n → E d l × ℝ => a i :: w) :=
        consMeas.comp ((measurable_pi_apply i).prodMk measurable_const)
      exact validMeas.preimage hi
    rw [clocks, lawSum, Measure.ae_sum_iff]
    intro n
    apply Measure.ae_smul_measure
    rw [iid, ae_map_iff ofFnMeas.aemeasurable hm]
    have hp : ∀ᵐ a : Fin n → E d l × ℝ ∂Measure.pi (fun _ => mark d l β),
        ∀ i : Fin n, valid (a i :: w) := by
      apply ae_all_iff.mpr
      intro i
      refine ae_of_ae_map (μ := Measure.pi (fun _ : Fin n => mark d l β))
        (p := fun y => valid (y :: w)) (measurable_pi_apply i).aemeasurable ?_
      rw [(measurePreserving_eval (fun _ : Fin n => mark d l β) i).map_eq]
      exact palmValidCons d l hβ hw
    filter_upwards [hp] with a h
    exact (hvr a).mpr h
  filter_upwards [ha, clocks_valid d l hd hβ] with v hv hv'
  rw [valid, List.map_append, List.nodup_append']
  refine ⟨hw, hv', ?_⟩
  intro t ht ht'
  obtain ⟨x, hx, hx'⟩ := List.mem_map.mp ht'
  exact (List.nodup_cons.mp (hv x hx)).1 (hx'.symm ▸ ht)

namespace Thin
variable {A : Type}

def keep (q : A → Fin m) (S : Finset (Fin m)) (x : A) := decide (q x ∈ S)

def join (q : A → Fin m) (S : Finset (Fin m)) (w v : List A) :=
  w.filter (keep q S) ++ v.filter (fun x => !(keep q S x))

lemma filter_block (q : A → Fin m) (f : Fin m → Bool) (j : Fin m) (w : List A) :
    block q (w.filter (fun a => f (q a))) j =
      if f j then block q w j else [] := by
  induction w with
  | nil => simp [block]
  | cons a w ih =>
    by_cases h : q a = j
    · subst j
      cases hf : f (q a) <;> simp [block_cons, ih, hf]
    · cases hf : f (q a) <;> simp [block_cons, ih, hf, h]

lemma join_block (q : A → Fin m) (S : Finset (Fin m)) (w v : List A) :
    block q (join q S w v) =
      fun j => if j ∈ S then block q w j else block q v j := by
  funext j
  have hp (x y : List A) : block q (x ++ y) j = block q x j ++ block q y j :=
    List.filter_append x y
  unfold join keep
  rw [hp, filter_block q (fun i => decide (i ∈ S)), filter_block q (fun i => !decide (i ∈ S))]
  by_cases h : j ∈ S <;> simp [h]

lemma join_meas [MeasurableSpace A] {q : A → Fin m} (hq : Measurable q) (S : Finset (Fin m)) :
    Measurable (fun p : List A × List A => join q S p.1 p.2) := by
  have h1 : MeasurableSet {x | keep q S x = true} := by
    simp only [keep, decide_eq_true_eq]
    exact hq (t := {i | i ∈ S}) (Set.toFinite _).measurableSet
  have h2 : MeasurableSet {x | (!keep q S x) = true} := by
    simpa [keep, Set.compl_ofPred] using h1.compl
  exact cat_meas.comp (((filter_meas _ h1).comp measurable_fst).prodMk
    ((filter_meas _ h2).comp measurable_snd))

lemma join_valid (q : E d l × ℝ → Fin m) (S : Finset (Fin m)) {w v : Z d l}
    (hw : valid (w ++ v)) : valid (join q S w v) :=
  List.Nodup.sublist ((List.Sublist.append List.filter_sublist
    List.filter_sublist).map _) hw

end Thin
end HC10
end
