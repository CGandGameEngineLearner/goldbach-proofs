import Conjectures.TriangleLogSaving.Gl06.Setup

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG

private lemma firstRow {j : Fin 10} (h : groupOf j = 0) : j = 0 := by
  fin_cases j <;> simp_all [groupOf]

theorem gs_zero (v : V) : gs v 0 = insert (-H v) (rest v) := by
  have e : gs v 0 = univ.image (off v) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp hz
      have ej : j = 0 := firstRow (mem_filter.mp hj).2
      subst j
      exact mem_image.mpr ⟨k,mem_univ _,by simp [loc,extra]⟩
    intro hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(0,k),mem_filter.mpr ⟨mem_univ _,rfl⟩,by simp [loc,extra]⟩
  rw [e]
  ext z
  simp [rest,arms,Fin.exists_fin_succ,off,tag]
  tauto

private lemma upper (v : V) (i : Fin 6) : (gs v i).card ≤ 22 := by
  let A := univ.filter (fun j : Fin 10 => groupOf j = i)
  have e : (univ.filter (fun k : K => groupOf k.1 = i)) = A ×ˢ (univ : Finset (Fin 11)) := by
    ext k
    simp [A]
  have h : A.card ≤ 2 := by unfold A; fin_cases i <;> decide
  unfold gs
  refine card_image_le.trans ?_
  rw [e,card_product,card_univ,Fintype.card_fin]
  omega

private lemma boundLoc {N : ℕ} {v : V} (h : RangeData N v) (k : K) : |loc v k| ≤ 30*(N:ℤ) := by
  have := h.ds
  have := h.hh
  have := h.ss
  have a : |extra v k.1| ≤ (N:ℤ) := by
    generalize k.1 = j
    rw [abs_le]
    fin_cases j <;> simp [extra,diff] <;> omega
  have b : |off v k.2| ≤ 29*(N:ℤ) := by
    generalize k.2 = j
    fin_cases j <;> simp [off,tag,abs_le] <;> omega
  exact (abs_add_le _ _).trans (by omega)

private def cert (v : V) (i : Fin 6) (f : Bool) (l : ℤ) : List K → Prop
  | [] => True
  | k :: ks => groupOf k.1 = i ∧ (f = true → sharp k) ∧ l < loc v k ∧ cert v i f (loc v k) ks

private lemma certCard (v : V) (i : Fin 6) (f : Bool) (l : ℤ) (ks : List K)
    (hc : cert v i f l ks) :
    ks.length ≤ (if f then fs v i else gs v i).card := by
  let A := if f then fs v i else gs v i
  suffices ks.length ≤ (A.filter fun x => l < x).card from this.trans (card_filter_le _ _)
  induction ks generalizing l with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hg,hf,hl,hr⟩ := hc
    have hm : loc v k ∈ A := by
      unfold A
      split
      next h => exact mem_image.mpr ⟨k,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hf h⟩,hg⟩,rfl⟩
      next => exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
    have sub : (A.filter fun x => loc v k < x) ⊂ A.filter fun x => l < x := by
      refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hl.trans (mem_filter.mp hx).2⟩,fun e => ?_⟩
      exact lt_irrefl _ (mem_filter.mp (e (mem_filter.mpr ⟨hm,hl⟩))).2
    exact Nat.succ_le_of_lt ((ih _ hr).trans_lt (card_lt_card sub))

private lemma lower0 {N : ℕ} {v : V} (h : RangeData N v) :
    charge 0 ≤ (gs v 0).card + (fs v 0).card := by
  have := h.ds
  have := h.hh
  have := h.ss
  have := h.big
  have hg : 11 ≤ (gs v 0).card := by
    refine certCard v 0 false (-30*(N:ℤ)) [(0,2),(0,1),(0,10),(0,9),(0,8),(0,7),(0,3),(0,4),(0,5),(0,6),(0,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  have hf : 10 ≤ (fs v 0).card := by
    refine certCard v 0 true (-30*(N:ℤ)) [(0,2),(0,1),(0,9),(0,8),(0,7),(0,3),(0,4),(0,5),(0,6),(0,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  exact Nat.add_le_add hg hf

private lemma lower1 {N : ℕ} {v : V} (h : RangeData N v) :
    charge 1 ≤ (gs v 1).card + (fs v 1).card := by
  have := h.ds
  have := h.hh
  have := h.ss
  have := h.big
  have hg : 11 ≤ (gs v 1).card := by
    refine certCard v 1 false (-30*(N:ℤ)) [(1,2),(1,1),(1,10),(1,9),(1,8),(1,7),(1,3),(1,4),(1,5),(1,6),(1,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  have hf : 3 ≤ (fs v 1).card := by
    refine certCard v 1 true (-30*(N:ℤ)) [(1,2),(1,1),(1,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  exact Nat.add_le_add hg hf

private lemma lower2 {N : ℕ} {v : V} (h : RangeData N v) :
    charge 2 ≤ (gs v 2).card + (fs v 2).card := by
  have := h.ds
  have := h.hh
  have := h.ss
  have := h.big
  have hg : 20 ≤ (gs v 2).card := by
    refine certCard v 2 false (-30*(N:ℤ)) [(2,2),(3,2),(2,1),(3,1),(2,10),(3,10),(2,9),(3,9),(2,8),(2,7),(3,8),(3,7),(3,3),(3,4),(2,5),(3,5),(2,6),(3,6),(2,0),(3,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  have hf : 6 ≤ (fs v 2).card := by
    refine certCard v 2 true (-30*(N:ℤ)) [(2,2),(3,2),(2,1),(3,1),(2,0),(3,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  exact Nat.add_le_add hg hf

private lemma lower3 {N : ℕ} {v : V} (h : RangeData N v) :
    charge 3 ≤ (gs v 3).card + (fs v 3).card := by
  have := h.ds
  have := h.hh
  have := h.ss
  have := h.big
  have hg : 20 ≤ (gs v 3).card := by
    refine certCard v 3 false (-30*(N:ℤ)) [(4,2),(5,2),(4,1),(5,1),(4,10),(5,10),(4,9),(4,8),(4,7),(5,9),(4,4),(5,8),(5,7),(5,3),(5,4),(5,5),(4,6),(5,6),(4,0),(5,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  have hf : 6 ≤ (fs v 3).card := by
    refine certCard v 3 true (-30*(N:ℤ)) [(4,2),(5,2),(4,1),(5,1),(4,0),(5,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  exact Nat.add_le_add hg hf

private lemma lower4 {N : ℕ} {v : V} (h : RangeData N v) :
    charge 4 ≤ (gs v 4).card + (fs v 4).card := by
  have := h.ds
  have := h.hh
  have := h.ss
  have := h.big
  have hg : 20 ≤ (gs v 4).card := by
    refine certCard v 4 false (-30*(N:ℤ)) [(6,2),(7,2),(6,1),(7,1),(6,10),(7,10),(6,9),(6,8),(6,7),(6,3),(7,9),(7,8),(7,7),(7,3),(7,4),(7,5),(6,6),(7,6),(6,0),(7,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  have hf : 6 ≤ (fs v 4).card := by
    refine certCard v 4 true (-30*(N:ℤ)) [(6,2),(7,2),(6,1),(7,1),(6,0),(7,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  exact Nat.add_le_add hg hf

private lemma lower5 {N : ℕ} {v : V} (h : RangeData N v) :
    charge 5 ≤ (gs v 5).card + (fs v 5).card := by
  have := h.ds
  have := h.hh
  have := h.ss
  have := h.big
  have hg : 21 ≤ (gs v 5).card := by
    refine certCard v 5 false (-30*(N:ℤ)) [(8,2),(9,2),(8,1),(9,1),(8,10),(8,9),(8,8),(8,7),(8,3),(8,4),(8,5),(9,10),(9,9),(9,8),(9,7),(9,3),(9,4),(9,5),(9,6),(8,0),(9,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  have hf : 6 ≤ (fs v 5).card := by
    refine certCard v 5 true (-30*(N:ℤ)) [(8,2),(9,2),(8,1),(9,1),(8,0),(9,0)] ?_
    simp [cert,loc,groupOf,sharp,extra,diff,off,tag]
    omega
  exact Nat.add_le_add hg hf

theorem fees {N : ℕ} {v : V} (h : RangeData N v) (i : Fin 6) :
    fs v i ⊆ gs v i ∧ (gs v i).card ≤ 22 ∧ (∀ a ∈ gs v i, |a| ≤ 30*(N:ℤ)) ∧
    charge i ≤ (gs v i).card + (fs v i).card := by
  refine ⟨image_mono (loc v) (filter_subset_filter (fun k : K => groupOf k.1 = i) (subset_univ chosen)), upper v i, ?_, ?_⟩
  · intro a ha
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    exact boundLoc h k
  fin_cases i
  · exact lower0 h
  · exact lower1 h
  · exact lower2 h
  · exact lower3 h
  · exact lower4 h
  · exact lower5 h

end SpanG
