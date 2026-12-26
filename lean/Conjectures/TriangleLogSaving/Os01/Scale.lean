import Conjectures.TriangleLogSaving.Os01.Push
import Conjectures.TriangleLogSaving.Os01.Stripe
import Conjectures.TriangleLogSaving.Os01.Orient

namespace OS01.Scale
open Finset
open scoped Classical

abbrev Sheet := List (ℕ × Trial)

/- Adapt the OR03.Counts test to each weighted sheet. Check the shape of a single test without constructing the full product. -/
private def valid (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide ((x < 171 ∧ y < 171 ∧ z < 171 ∧ u < 171) ∧
    ((x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)))

private lemma valid_iff (t : ℕ × ℕ × ℕ × ℕ) : valid t = true ↔ t ∈ tests := by
  rcases t with ⟨x,y,z,u⟩
  simp only [valid,decide_eq_true_eq,tests,mem_filter,mem_product,D,K.D,mem_range]

private def reads (m : ℕ) (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide (m.testBit x = true ↔ ¬ m.testBit y = true) &&
    if x = z then decide (m.testBit x = true ↔ ¬ m.testBit u = true)
    else decide (m.testBit z = true ↔ m.testBit u = true)

private lemma reads_iff (C : Finset ℕ) (t : Trial) : reads (mark C) t = true ↔ hit C t := by
  rcases t with ⟨x,y,z,u⟩
  by_cases h : x = z <;> simp only [reads,hit,h,Bool.and_eq_true,
    ↓reduceIte,decide_eq_true_eq,mem_mark]


def deficit (t : Trial) : Bool :=
  valid t && (((I \ L).filter fun i => reads (K.code false i) t).card == 1)

private lemma base_ok (t : Trial) (a : deficit t = true) :
    t ∈ tests ∧ count B t = 1 := by
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp a
  replace hc := beq_iff_eq.mp hc
  constructor
  · rw [← valid_iff t]
    exact hv
  have same : ((I \ L).filter fun i => hit (r i) t) =
      ((I \ L).filter fun i => reads (K.code false i) t) := by
    apply filter_congr
    intro i hi
    rw [← mark_row hi,reads_iff]
  rw [count,B,filter_image,same,card_image_of_injOn]
  · exact hc
  · intro i hi j hj he
    exact row_inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 he

def total : Sheet → ℕ
  | [] => 0
  | (w,_) :: tail => w + total tail

noncomputable def charge (C : Finset ℕ) : Sheet → ℕ
  | [] => 0
  | (w,t) :: tail => (if hit C t then w else 0) + charge C tail

/- Once a choice of tests exceeds d there is no need to take more. -/
def excess (d : ℕ) : Sheet → List (List Trial)
  | [] => []
  | (w,t) :: tail =>
    (if d < w then [[t]] else (excess (d - w) tail).map (t :: ·)) ++ excess d tail

private theorem pick {C : Finset ℕ} {d : ℕ} {A : Sheet} (h : d < charge C A) :
    ∃ g ∈ excess d A, ∀ t ∈ g, hit C t := by
  induction A generalizing d with
  | nil => simp [charge] at h
  | cons v a ih =>
    obtain ⟨w,t⟩ := v
    rw [charge] at h
    by_cases a' : hit C t
    · rw [ite_eq_left a'] at h
      by_cases b : d < w
      · exact ⟨[t],by simp [excess,b],by simpa using a'⟩
      obtain ⟨g,hg,v⟩ := ih (show d - w < charge C a by omega)
      refine ⟨t :: g,?_,?_⟩
      · rw [excess,ite_eq_right b]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|h'
        · exact a'
        · exact v x h'
    · rw [ite_eq_right a',zero_add] at h
      obtain ⟨g,hg,v⟩ := ih h
      exact ⟨g,by rw [excess]; exact List.mem_append_right _ hg,v⟩

set_option maxRecDepth 8192 in
private theorem demand {H : Finset (Finset ℕ)} (f : both H) {A : Sheet}
    (h : A.all (fun a => deficit a.2) = true) :
    total A ≤ ∑ C ∈ H, charge C A := by
  induction A with
  | nil => simp [charge,total]
  | cons v a ih =>
    obtain ⟨w,t⟩ := v
    obtain ⟨hx,ha⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ht,b⟩ := base_ok t hx
    have hit2 : 2 ≤ count (B ∪ H) t := by
      by_cases q : t.1 = t.2.2.1
      · exact f.2.1 t ht q
      · exact f.2.2 t ht q
    have add : count (B ∪ H) t ≤ count B t + count H t := by
      unfold count
      rw [filter_union]
      exact card_union_le _ _
    have pos : 0 < count H t := by omega
    obtain ⟨C,hc⟩ := card_pos.mp pos
    obtain ⟨ch,good⟩ := mem_filter.mp hc
    simp only [total,charge,sum_add_distrib]
    refine Nat.add_le_add ?_ (ih ha)
    have le := single_le_sum (f := fun X => if hit X t then w else 0)
      (s := H) (fun _ _ => Nat.zero_le _) ch
    rw [ite_eq_left good] at le
    exact le

private theorem fresh {H : Finset (Finset ℕ)} (f : both H) {C : Finset ℕ} (hc : C ∈ H) :
    free (insert C B) := by
  apply eq_empty_of_forall_notMem
  intro F hh
  obtain ⟨h,w⟩ := mem_filter.mp hh
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have inc : insert C B ⊆ B ∪ H := by
    intro U hu
    exact (mem_insert.mp hu).elim (fun e => mem_union_right _ (e.symm ▸ hc))
      (mem_union_left _)
  have z : F ∈ quads (B ∪ H) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans inc,sz⟩,w⟩
  rw [show quads (B ∪ H) = ∅ from f.1] at z
  exact notMem_empty F z

def checked (i d : ℕ) (A : Sheet) (paths : List OR03.Sweep.Trace) : Bool :=
  OR03.Sweep.check (stripe i) ((excess d A).flatMap layouts) paths

set_option maxRecDepth 8192 in
theorem lower {i d g : ℕ} {A : Sheet} {paths : List OR03.Sweep.Trace}
    (len : g * d < total A) (base : A.all (fun a => deficit a.2) = true)
    (check : checked i d A paths = true)
    {H : Finset (Finset ℕ)} (v : basic H) (f : both H)
    (law : ∀ C ∈ H, OL.Law.dot (mark C) (stripe i) = false) : g+1 ≤ H.card := by
  have cost (C : Finset ℕ) (hc : C ∈ H) : charge C A ≤ d := by
    by_contra! h
    obtain ⟨l,hl,m⟩ := pick h
    obtain ⟨y,hy,r⟩ := can_lay_out m
    exact Push.exclude ⟨v C hc,fresh f hc⟩ (law C hc) check y
      (List.mem_flatMap.mpr ⟨l,hl,hy⟩) r
  have le := (demand f base).trans (sum_le_card_nsmul H (fun C => charge C A) d cost)
  rw [smul_eq_mul] at le
  by_contra! small
  exact len.not_ge (le.trans (Nat.mul_le_mul_right d (by omega)))

end OS01.Scale
