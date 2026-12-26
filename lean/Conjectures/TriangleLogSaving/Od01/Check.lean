import Mathlib
import Conjectures.TriangleLogSaving.Od01.Tables
import Conjectures.TriangleLogSaving.Od01.Tapes
import Conjectures.TriangleLogSaving.Od01.VerifyA
import Conjectures.TriangleLogSaving.Od01.VerifyB

/- ColumnsM -/

namespace Reed.Fence
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 180000000 in
theorem col_ok : (List.range 171).all (fun x => (List.range 175).all fun i =>
    (col x).testBit i == (code 0 i).testBit x) = true := by
  decide +kernel

theorem bit_old {x k : ℕ} (hx : x < 171) (hk : k ∈ I) :
    (col x).testBit k = true ↔ x ∈ old k := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp col_ok x
    (List.mem_range.mpr hx)) k (List.mem_range.mpr (mem_range.mp hk))
  have link : old k = cells (code 0 k) := actual 0 (by decide) k hk
  rw [link, mem_cells, beq_iff_eq.mp test, and_iff_right (show x ∈ D from mem_range.mpr hx)]

theorem old_bits {b i : ℕ} (hb : b ∈ D) (hi : i ∈ I) :
    (code 0 i).testBit b = true ↔ b ∈ old i := by
  have link : old i = cells (code 0 i) := actual 0 (by decide) i hi
  rw [link, mem_cells, and_iff_right hb]

theorem test_dropBits (a b i : ℕ) :
    (dropBits a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i ≠ true := by
  rw [dropBits, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem showRest (g : Gate) (i j k : ℕ) (hk : k ∈ I) (ki : k ≠ i) (kj : k ≠ j)
    (hx : g.x < 171) (hy : g.y < 171) (hz : g.z < 171) (hw : g.w < 171)
    (h : sep (old k) g.x g.y ∧ ¬sep (old k) g.z g.w) :
    (g.rest i j).testBit k = true := by
  unfold sep at h
  rw [← bit_old hx hk, ← bit_old hy hk, ← bit_old hz hk, ← bit_old hw hk] at h
  simp only [Gate.rest, test_dropBits, Nat.testBit_or, Nat.one_shiftLeft,
    Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm ki, Ne.symm kj, decide_false, Bool.or_false]
  cases ax : (col g.x).testBit k <;> cases ay : (col g.y).testBit k <;>
    cases az : (col g.z).testBit k <;> cases aw : (col g.w).testBit k <;>
      simp [ax,ay,az,aw] at h ⊢
end Reed.Fence

/- FlagM -/

namespace Reed.Fence
open Finset
open scoped Classical

def Gate.flag (g : Gate) (U : Finset ℕ) : Prop := sep U g.x g.y ∧ ¬ sep U g.z g.w
def Gate.distinct (g : Gate) : Prop :=
  g.x < 171 ∧ g.y < 171 ∧ g.z < 171 ∧ g.w < 171 ∧
  g.x ≠ g.y ∧ g.x ≠ g.z ∧ g.w ≠ g.x ∧ g.w ≠ g.y ∧ g.w ≠ g.z

theorem countBound {g : Gate} (d : g.distinct) {H : Finset (Finset ℕ)}
    (h : separates H) : 2 ≤ (H.filter g.flag).card := by
  rcases d with ⟨x,y,z,w,xy,xz,wx,wy,wz⟩
  by_cases e : g.y = g.z
  · have n := (h g.x (mem_range.mpr x) g.y (mem_range.mpr y) g.w
      (mem_range.mpr w) xy wx.symm wy.symm).1
    apply n.trans
    apply card_le_card
    intro U mem
    obtain ⟨hu,h1,h2⟩ := mem_filter.mp mem
    refine mem_filter.mpr ⟨hu,h1,?_⟩
    rw [← e]
    unfold sep at *
    tauto
  · have n := (h g.x (mem_range.mpr x) g.y (mem_range.mpr y) g.z
      (mem_range.mpr z) xy xz e).2 g.w (mem_range.mpr w) wx wy wz
    apply n.trans
    apply card_le_card
    intro U hu
    obtain ⟨k,l⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨k,l⟩

theorem oneOnly {g : Gate} (d : g.distinct) {r : ℕ → Finset ℕ}
    (h : separates (I.image r)) (k : ℕ)
    (single : ∀ n ∈ I, g.flag (r n) → n = k) : False := by
  have le : ((I.image r).filter g.flag).card ≤ 1 := by
    apply card_le_one.mpr
    intro U hu V hv
    obtain ⟨u,gU⟩ := mem_filter.mp hu
    obtain ⟨v,gV⟩ := mem_filter.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    obtain ⟨y,hy,rfl⟩ := mem_image.mp v
    rw [single x hx gU,single y hy gV]
  have hi := countBound d h
  omega

theorem flag_eq {g : Gate} (d : g.distinct) (u : ℕ) :
    g.flag (cells u) ↔ g.visible u = true := by
  rcases d with ⟨x,y,z,w,_⟩
  simp only [Gate.flag, sep,mem_cells,D,mem_range,x,y,z,w,true_and,Gate.visible]
  cases u.testBit g.x <;> cases u.testBit g.y <;> cases u.testBit g.z <;>
    cases u.testBit g.w <;> decide

end Reed.Fence

/- ChecksM -/

namespace Reed.Fence
open Finset

theorem old_cell (i : ℕ) (hi : i ∈ K) : old i = cells (code 0 i) :=
  actual 0 (by decide) i (mem_range.mpr (mem_Ico.mp hi).2)

theorem other_cell {i j : ℕ} (hi : i ∈ K) (hj : j ∈ K) (u : ℕ) :
    (old i ∪ old j) \ cells u = cells (dropBits (together i j) u) := by
  rw [old_cell i hi,old_cell j hj]
  ext x
  simp only [mem_sdiff, mem_union, mem_cells, test_dropBits, together,
    Nat.testBit_or, Bool.or_eq_true]
  tauto

theorem force {i j u : ℕ} (hf : fits i j (cells u)) {g : Gate}
    (hp : g.justified i j = true) : g.hold u (dropBits (together i j) u) = true := by
  obtain ⟨hi,hj,lt,_,_,_,_,_,joint0⟩ := hf
  have h := joint0.2.1.1
  unfold Gate.justified at hp
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  have val : g.distinct := hp.1
  obtain ⟨hx,hy,hz,hw,_⟩ := hp.1
  have whereRest (k : ℕ) (hk : k ∈ I)
      (hit : g.flag (amend i j (cells u) k)) :
      (k = i ∧ g.visible u = true) ∨
      (k = j ∧ g.visible (dropBits (together i j) u) = true) ∨
      (g.extra ≠ 0 ∧ k = g.extra-1) := by
    unfold amend at hit
    split_ifs at hit with ki kj
    · exact Or.inl ⟨ki, (flag_eq val u).mp hit⟩
    · rw [other_cell hi hj] at hit
      exact Or.inr (Or.inl ⟨kj,(flag_eq val _).mp hit⟩)
    · have ht := showRest g i j k hk ki kj hx hy hz hw hit
      rw [hp.2] at ht
      split_ifs at ht with he
      · simp at ht
      · rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at ht
        exact Or.inr (Or.inr ⟨he, ht.symm⟩)
  unfold Gate.hold
  split_ifs with e
  · rw [Bool.and_eq_true]
    constructor
    · by_contra missing
      refine oneOnly val h j ?_
      intro n hn hit
      rcases whereRest n hn hit with a|a|a
      · exact (missing a.2).elim
      · exact a.1
      · exact (a.1 e).elim
    · by_contra missing
      refine oneOnly val h i ?_
      intro n hn hit
      rcases whereRest n hn hit with a|a|a
      · exact a.1
      · exact (missing a.2).elim
      · exact (a.1 e).elim
  · rw [Bool.or_eq_true]
    by_contra no
    refine oneOnly val h (g.extra-1) ?_
    intro n hn hit
    rcases whereRest n hn hit with a|a|a
    · exact (no (Or.inl a.2)).elim
    · exact (no (Or.inr a.2)).elim
    · exact a.2
end Reed.Fence

/- MergeM -/

namespace Reed.Fence
theorem passedM : plans.all Plan.review = true := by
  rw [← List.take_append_drop 175 plans, List.all_append, partM0, Bool.true_and]
  rw [← List.take_append_drop 88 (plans.drop 175), List.all_append, partM1, Bool.true_and]
  rw [← List.take_append_drop 13 ((plans.drop 175).drop 88), List.all_append, partM2, Bool.true_and]
  rw [← List.take_append_drop 12 (((plans.drop 175).drop 88).drop 13), List.all_append, partM3, Bool.true_and]
  rw [← List.take_append_drop 8 ((((plans.drop 175).drop 88).drop 13).drop 12), List.all_append, partM4, Bool.true_and]
  rw [← List.take_append_drop 17 (((((plans.drop 175).drop 88).drop 13).drop 12).drop 8), List.all_append, partM5, Bool.true_and]
  exact partM6
end Reed.Fence
