import Conjectures.TriangleLogSaving.Jg13.RowInj
import Conjectures.TriangleLogSaving.Jg13.Join
import Conjectures.TriangleLogSaving.Jg13.Expand
import Conjectures.TriangleLogSaving.Jg13.Separate
import Conjectures.TriangleLogSaving.Jg13.Graph
import Conjectures.TriangleLogSaving.Jg13.Totals
import Conjectures.TriangleLogSaving.Jg13.Rank
import Mathlib.Tactic.FinCases

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset

lemma mat (j : ℕ) (hj : j ∈ I) (x : ℕ) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denomAt j else 0 := by
  rw [totalOK j hj]
  exact colOK j hj ⟨x, mem_range.mp hx⟩

lemma ann (d : ℕ → ℝ) (o : Fin nFlags) (ho : extra o ∈ D → d (extra o) = 0) :
    ∀ l : Fin 5, (∑ i ∈ I, (vecAt o i l : ℝ) * sc d (r i)) = 0 := by
  have hs := expand_sum adj ptsOK mat d
  have hz (i : ℕ) (hi : i ∈ I) (ho : i ∉ D) :
      ∑ j ∈ I, (adj i j : ℝ) * sc d (r j) = 0 := by
    rw [hs i hi, ite_eq_right ho]
  intro l
  fin_cases l
  · refine Eq.trans (sum_congr rfl ?_) (hz 171 (by decide) (by decide))
    intro i hi; rw [vecAt, vecOK i hi]; rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 172 (by decide) (by decide))
    intro i hi; rw [vecAt, vecOK i hi]; rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 173 (by decide) (by decide))
    intro i hi; rw [vecAt, vecOK i hi]; rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 174 (by decide) (by decide))
    intro i hi; rw [vecAt, vecOK i hi]; rfl
  · have inI : ∀ a : Fin nFlags, extra a ∈ I := by decide +kernel
    change (∑ i ∈ I, (adj (extra o) i : ℝ) * sc d (r i)) = 0
    rw [hs _ (inI o)]
    split
    · next h => rw [ho h, mul_zero]
    · rfl

def coherent (d : ℕ → ℝ) (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T,
    ¬ Disjoint (r i) (r j) ∧ (r i ⊆ r j → sc d (r i) = sc d (r j) ∧
      ∀ x ∈ r j, x ∉ r i → d x = 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
lemma flagRules_ok : flagRules.all (fun t =>
    decide (r t.2.1 ⊆ r t.1 ∧ extra t.2.2 ∈ r t.1 ∧ extra t.2.2 ∉ r t.2.1)) = true := by
  decide +kernel

lemma extra0_not_D : extra ⟨0, by unfold nFlags; omega⟩ ∉ D := by decide +kernel

lemma flag_zero_coord {d : ℕ → ℝ} {T : Finset ℕ} (h : coherent d T) :
    extra (flag T) ∈ D → d (extra (flag T)) = 0 := by
  unfold flag
  cases hfind : flagRules.find? (fun t => decide (t.1 ∈ T ∧ t.2.1 ∈ T)) with
  | none =>
    intro hD; exact absurd hD extra0_not_D
  | some t =>
    intro _
    have hmem := List.mem_of_find?_eq_some hfind
    have hsat0 := @List.find?_some _ (fun t : ℕ × ℕ × Fin nFlags => decide (t.1 ∈ T ∧ t.2.1 ∈ T)) _ _ hfind
    have hsat : t.1 ∈ T ∧ t.2.1 ∈ T := of_decide_eq_true hsat0
    have hok := of_decide_eq_true (List.all_eq_true.mp flagRules_ok t hmem)
    exact ((h t.2.1 hsat.2 t.1 hsat.1).2 hok.1).2 (extra t.2.2) hok.2.1 hok.2.2

lemma project (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (d : ℕ → ℝ) (e : ℕ) (he : e ∈ I) (T : Finset ℕ) (ht : T ⊆ I) (en : e ∉ T)
    (sup : ∀ j ∈ I, j ≠ e → sc d (r j) ≠ 0 → j ∈ T) (h : coherent d T) :
    sc d (r e) = 0 := by
  apply forced T (fun i => sc d (r i)) e he en _ sup _ ht
  · by_cases non : T.Nonempty
    · refine groupRoot T ht non ?_ root
      intro i hi j hj lt
      exact (graphOK i (ht hi) j (ht hj) lt).resolve_right (h i hi j hj).1
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact sound [] emp
  · intro j hj
    unfold rep
    split
    · next w =>
      exact ⟨w.2, ((h j hj _ w.2).2 (KBScene.ownerOK j (ht hj)).2).1⟩
    · exact ⟨hj, rfl⟩
  · exact ann d (flag T) (flag_zero_coord h)

lemma recover (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (hp : pairOK) (hs : sweepOK) (e : ℕ) (he : e ∈ I) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ I, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2) :
    ∀ x ∈ D, w x = v x := by
  classical
  by_contra hn
  let d := w - v
  let s := fun i => sc d (r i)
  let T := (I.erase e).filter fun i => s i ≠ 0
  have ti : T ⊆ I := (filter_subset ..).trans (erase_subset ..)
  have te : e ∉ T := fun z => (mem_erase.mp (mem_filter.mp z).1).1 rfl
  have co : coherent d T := by
    have h := restrictActive e w v hw hv hg hn hp hs
    intro i hi j hj
    exact h i (ti hi) (mem_erase.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
      j (ti hj) (mem_erase.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2
  have ez : s e = 0 := project root emp d e he T ti te
    (fun _ hj ne nz => mem_filter.mpr ⟨mem_erase.mpr ⟨ne, hj⟩, nz⟩) co
  have all (i : ℕ) (hi : i ∈ I) : s i = 0 := by
    apply project root emp d i hi (T.erase i) ((erase_subset ..).trans ti) (by simp)
    · intro j hj nij n
      exact mem_erase.mpr ⟨nij, mem_filter.mpr ⟨mem_erase.mpr ⟨fun a => n (a ▸ ez), hj⟩, n⟩⟩
    · exact fun a ha b hb => co a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  apply hn
  intro x hx
  have xi := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 175))
  have f := expand_sum adj ptsOK mat d x xi
  rw [ite_eq_left hx, sum_eq_zero (fun i hi => by rw [show sc d (r i) = 0 from all i hi, mul_zero])] at f
  exact sub_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_left (by exact_mod_cast (denomPos x hx).ne'))

lemma bridge (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (hp : pairOK) (hs : sweepOK) (E : Finset ℕ) (hE : E ∈ I.image r)
    (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ U ∈ (I.image r).erase E, sc w U ^ 2 = sc v U ^ 2) :
    ∀ x ∈ D, w x = v x := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hE
  apply recover root emp hp hs e he w v hw hv
  intro i hi ne
  exact hg _ (mem_erase.mpr ⟨fun eq => ne (rowInjective hi he eq), mem_image_of_mem r hi⟩)
end JG13K
