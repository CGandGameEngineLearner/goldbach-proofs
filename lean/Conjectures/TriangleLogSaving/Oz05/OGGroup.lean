import Conjectures.TriangleLogSaving.Oz05.OGDual

namespace OZG
open Finset RowZ0.Gale

def uniform (y : ℕ → ℝ) (s : List ℕ) := ∀ i ∈ s, ∀ j ∈ s, y i = y j

theorem grouped {b : ℕ} (y : ℕ → ℝ) (s : List ℕ)
    (ag : ∀ i ∈ s, ∀ j ∈ s, linked b i j = true → y i = y j) :
    (clusters b s).flatten.Perm s ∧ ∀ a ∈ clusters b s, uniform y a := by
  induction s with
  | nil => simp [clusters]
  | cons i t ih =>
    obtain ⟨hp,hu⟩ := ih (fun a ha j hj => ag _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hj))
    let p := fun u : List ℕ => u.any (linked b i)
    let l := (clusters b t).filter p
    let r := (clusters b t).filter (fun x => !p x)
    have perm : (l ++ r).Perm (clusters b t) := List.filter_append_perm _ _
    have hc : clusters b (i::t) = (i::l.flatten)::r := by
      rw [clusters,List.partition_eq_filter_filter]
      rfl
    rw [hc]
    constructor
    · have z := perm.flatten.trans hp
      rw [List.flatten_append] at z
      simpa only [List.flatten_cons,List.cons_append] using z.cons i
    · intro a ha
      rcases List.mem_cons.mp ha with h|h
      · subst a
        have same : ∀ j ∈ i::l.flatten, y i = y j := by
          intro j hj
          rcases List.mem_cons.mp hj with hji|hji
          · rw [hji]
          obtain ⟨w,hw,hj'⟩ := List.mem_flatten.mp hji
          obtain ⟨hw',hany⟩ := List.mem_filter.mp hw
          obtain ⟨z,hz,hiz⟩ := List.any_eq_true.mp hany
          have zt := hp.mem_iff.mp (List.mem_flatten.mpr ⟨w,hw',hz⟩)
          exact (ag i (by simp) z (List.mem_cons_of_mem _ zt) hiz).trans (hu w hw' z hz j hj')
        exact fun j hj k hk => (same j hj).symm.trans (same k hk)
      · exact hu a (List.mem_filter.mp h).1

noncomputable def val (y : ℕ → ℝ) (a : List ℕ) := (a.map y).headD 0

noncomputable def term (y : ℕ → ℝ) (f : ℕ → V) (k : Fin 5) (i : ℕ) :=
  y i * ((f i).get k : ℝ)

lemma val_eq {y : ℕ → ℝ} {s : List ℕ} (u : uniform y s) {i : ℕ} (hi : i ∈ s) :
    y i = val y s := by
  cases s with
  | nil => simp at hi
  | cons a t => exact u _ hi a (by simp)

lemma addCols_eq (f : ℕ → V) (k : Fin 5) (s : List ℕ) :
    ((addCols f s).get k : ℝ) = (s.map fun i => ((f i).get k : ℝ)).sum := by
  induction s with
  | nil => fin_cases k <;> simp [addCols,zeroV,V.get]
  | cons i t ih => rw [addCols,V.plus_get,Int.cast_add,ih,List.map_cons,List.sum_cons]

lemma col_sum (f : ℕ → V) (k : Fin 5) {y : ℕ → ℝ} {s : List ℕ} (u : uniform y s) :
    (s.map (term y f k)).sum = val y s * ((addCols f s).get k : ℝ) := by
  rw [addCols_eq,← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun i hi => by rw [term,val_eq u hi]

lemma cell_sum (f : ℕ → V) (p : V) (k : Fin 5) {y : ℕ → ℝ}
    {s : List ℕ} (u : uniform y s) :
    (s.map (term y f k)).sum = val y s * ((cell f p s).get k : ℝ) := by
  cases s with
  | nil => simp [val]
  | cons a s => exact col_sum f k u

def faithful (f : ℕ → V) (y : ℕ → ℝ) :=
  ∀ k : Fin 5, ∑ i ∈ range 184, term y f k i = 0

def listed (y : ℕ → ℝ) (e : ℕ) (s : List ℕ) : Prop :=
  e < 184 ∧ e ∉ s ∧ s.Nodup ∧ s ≠ [] ∧
  (∀ i : ℕ, i ∈ s ↔ i < 184 ∧ i ≠ e ∧ y i ≠ 0)

lemma rows_sum {y : ℕ → ℝ} {e : ℕ} {s : List ℕ} {f : ℕ → V}
    (hl : listed y e s) (hf : faithful f y) (k : Fin 5) :
    (s.map (term y f k)).sum + term y f k e = 0 := by
  have sub : insert e s.toFinset ⊆ range 184 := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hm
    · exact mem_range.mpr hl.1
    exact mem_range.mpr ((hl.2.2.2.2 _).mp (List.mem_toFinset.mp hm)).1
  have he : e ∉ s.toFinset := by simpa using hl.2.1
  have heq : ∑ i ∈ insert e s.toFinset, term y f k i = 0 := by
    refine (sum_subset sub ?_).trans (hf k)
    intro i hi hn
    simp only [mem_insert,List.mem_toFinset,not_or] at hn
    have hz : y i = 0 := by
      by_contra hz
      exact hn.2 ((hl.2.2.2.2 _).mpr ⟨mem_range.mp hi,hn.1,hz⟩)
    rw [term,hz,zero_mul]
  rw [sum_insert he,List.sum_toFinset _ hl.2.2.1,add_comm] at heq
  exact heq

end OZG
