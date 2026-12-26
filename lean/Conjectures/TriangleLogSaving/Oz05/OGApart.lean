import Conjectures.TriangleLogSaving.Oz05.OGPairs
import Conjectures.TriangleLogSaving.Oz05.OGSegment0
import Conjectures.TriangleLogSaving.Oz05.OGSegment1
import Conjectures.TriangleLogSaving.Oz05.OGSegment2
import Conjectures.TriangleLogSaving.Oz05.OGSegment3
import Conjectures.TriangleLogSaving.Oz05.OGSegment4
import Conjectures.TriangleLogSaving.Oz05.OGSegment5
import Conjectures.TriangleLogSaving.Oz05.OGSegment6
import Conjectures.TriangleLogSaving.Oz05.OGSegment7
import Conjectures.TriangleLogSaving.Oz05.OGSegment8
import Conjectures.TriangleLogSaving.Oz05.OGSegment9
import Conjectures.TriangleLogSaving.Oz05.OGSegment10
import Conjectures.TriangleLogSaving.Oz05.OGSegment11
import Conjectures.TriangleLogSaving.Oz05.OGSegment12
import Conjectures.TriangleLogSaving.Oz05.OGSegment13

/- Adapted from Ow04 in the Goldbach Proofs repository under Apache-2.0.
   This version uses all 42 repairs as possible sides. Only the 181 original
   readings are available as auxiliary rows. All new tables and witnesses
   are generated for these restrictions. -/
/- Adapted to the 223 rows of OW04 from Oj04, Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f3ac0d6f02e17f7dd7ff39b0557c866a59188203/lean/Conjectures/TriangleLogSaving/Oj04
The disjoint-pair masks and traces are regenerated for OW04. Row 177
is partitioned into rows 1, 6 and 8 to handle an exceptional erasure. -/

/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj04: changed completion, incidence tables, linear algebra
and support certificates. The original proof structure is used with the
new row data and fresh kernel checks. -/

-- Peeling
namespace OZG.Peel
open Finset

variable {e i j x r s p q y t a b : ℕ} {m d : ℕ → ℝ}

theorem encode_mem {l : List ℕ} : On (encode l) x ↔ x ∈ l := by
  induction l with
  | nil => simp [encode,On]
  | cons a l ih => rw [encode,on_or,on_pow,ih,List.mem_cons,eq_comm (a := a)]

theorem on_apart (hi : i ∈ I) (hj : j ∈ I) :
    On (apart i) j ↔ code i &&& code j = 0 := by
  have h := eq_of_beq (List.all_eq_true.mp
    (List.all_eq_true.mp apart_ok i (List.mem_range.mpr (mem_range.mp hi)))
    j (List.mem_range.mpr (mem_range.mp hj)))
  rw [On,h,beq_iff_eq]

theorem in_block {l : List ℕ} (h : On (block i l) j) :
    ∃ r ∈ l, tiny (code i &&& code r) = true ∧ On (apart r) j := by
  induction l with
  | nil => exact (off_zero _ h).elim
  | cons r l ih =>
    rw [block] at h
    split at h
    next hr =>
      rcases on_or.mp h with h|h
      · exact ⟨r,List.mem_cons_self,hr,h⟩
      · obtain ⟨s,hs,a,b⟩ := ih h
        exact ⟨s,List.mem_cons_of_mem _ hs,a,b⟩
    · obtain ⟨s,hs,a,b⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ hs,a,b⟩

/-- Among two support points of a wide side, at least one is not the
unique point where the erased measurement meets that side. -/
theorem free_point (wide : Wide (support d) (code i)) (e : ℕ) :
    ∃ x ∈ support d, x ∈ row i ∧
      ∀ r, x ∈ row r → tiny (code i &&& code r) = true → r ≠ e := by
  obtain ⟨x,hx,y,hy,ne,xi,yi⟩ := wide
  by_cases h : On (code e) x ∧ tiny (code i &&& code e) = true
  · refine ⟨y,hy,mem_row.mpr ⟨(mem_support.mp hy).1,yi⟩,?_⟩
    intro r hr sm eq
    subst r
    exact ne (tiny_unique sm (on_and.mpr ⟨xi,h.1⟩)
      (on_and.mpr ⟨yi,(mem_row.mp hr).2⟩))
  · refine ⟨x,hx,mem_row.mpr ⟨(mem_support.mp hx).1,xi⟩,?_⟩
    intro r hr sm eq
    subst r
    exact h ⟨(mem_row.mp hr).2,sm⟩

theorem must_partner (h : Scene e m d) (hi : i ∈ active e m d) (hj : j ∈ active e m d)
    (hd : Disjoint (row i) (row j)) (hz : ∑ x ∈ D, d x = 0)
    (wide : Wide (support d) (code i)) : On (partners i) j := by
  obtain ⟨x,hx,xi,free⟩ := free_point wide e
  have xD := (mem_support.mp hx).1
  have ii := active_label hi
  have jj := active_label hj
  have ij := (on_apart ii jj).mpr ((code_disjoint ii jj).mpr hd)
  have eq := eq_of_beq (List.all_eq_true.mp
    (List.all_eq_true.mp block_ok x (List.mem_range.mpr (mem_range.mp xD)))
    i ((mem_column xD).mpr ⟨ii,xi⟩))
  have hs : On ((partners i ||| block i (prior x)) &&& apart i) j := eq.symm ▸ ij
  rcases on_or.mp (on_and.mp hs).1 with h₁|h₁
  · exact h₁
  obtain ⟨r,hr,sm,pr⟩ := in_block h₁
  obtain ⟨iro,xr⟩ := (mem_prior xD).mp hr
  have ir := oi iro
  have al : Alone (support d) r := by
    refine ⟨x,hx,xr,?_⟩
    intro z hZ zr
    have zi : z ∈ row i := (mem_union.mp (h.inside hi hj hd hZ)).resolve_right
      (disjoint_left.mp ((code_disjoint ir jj).mp ((on_apart ir jj).mp pr)) zr)
    exact tiny_unique sm
      (on_and.mpr ⟨(mem_row.mp zi).2,(mem_row.mp zr).2⟩)
      (on_and.mpr ⟨(mem_row.mp xi).2,(mem_row.mp xr).2⟩)
  exact (no_pure h hi hj hd hz wide iro (free r xr sm) al ((on_apart ir jj).mp pr)).elim

theorem two_target (hi : i ∈ I) (hj : j ∈ I) (hij : i < j)
    (u : On (partners i) j) (v : On (partners j) i) : j ∈ targets i := by
  have hh := List.all_eq_true.mp
    (List.all_eq_true.mp two_ok i (List.mem_range.mpr (mem_range.mp hi)))
    j (List.mem_range.mpr (mem_range.mp hj))
  apply encode_mem.mp
  simp only [u,v,decide_eq_true hij,Bool.and_self,Bool.not_true,Bool.false_or] at hh
  exact hh

theorem through_mem (hi : i ∈ I) (hy : y ∈ D) :
    On (through i y) j ↔ j ∈ I ∧ y ∈ row j ∧ Disjoint (row i) (row j) := by
  rw [through,on_and,encode_mem,mem_column hy]
  constructor
  · rintro ⟨⟨hj,hyj⟩,ap⟩
    exact ⟨hj,hyj,(code_disjoint hi hj).mp ((on_apart hi hj).mp ap)⟩
  · rintro ⟨hj,hyj,dj⟩
    exact ⟨⟨hj,hyj⟩,(on_apart hi hj).mpr ((code_disjoint hi hj).mpr dj)⟩

theorem outside_mem : On (outside i y) j ↔
    (On (through i y) j ∧ ¬ On (partners i) j) ∧ j ∈ O := by
  rw [outside,on_and]
  apply and_congr
  · simp only [On,Nat.testBit_xor,Nat.testBit_and]
    cases (through i y).testBit j <;> cases (partners i).testBit j <;> decide
  · rw [On,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,O,mem_range]

theorem outside_only (h : Scene e m d) (hi : i ∈ active e m d)
    (hz : ∑ x ∈ D, d x = 0) (wide : Wide (support d) (code i))
    (hy : y ∈ support d) (sub : ∀ z ∈ support d, z ∉ row i → z = y)
    (ho : On (outside i y) j) : j = e := by
  obtain ⟨⟨th,hn⟩,jo⟩ := outside_mem.mp ho
  obtain ⟨ij,yj,dj⟩ := (through_mem (active_label hi) (mem_support.mp hy).1).mp th
  by_contra ne
  have al : Alone (support d) j := ⟨y,hy,yj,fun z hz' zj =>
    sub z hz' (disjoint_left.mp dj.symm zj)⟩
  exact hn (must_partner h hi (active_of_alone h jo ne hz al) dj hz wide)

theorem tiny_of_only {v : ℕ} (h : ∀ j, On v j → j = e) : tiny v = true := by
  by_cases h0 : v = 0
  · simp [tiny,h0]
  have on : On v e := (h _ (Nat.testBit_log2 h0)) ▸ Nat.testBit_log2 h0
  have vv : v = 2^e := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hj => on_pow.mpr (h j hj).symm,fun hj => (on_pow.mp hj) ▸ on⟩
  rw [tiny,vv,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
  by_cases eq : e = j
  · simp [eq]
  · simp [eq]

theorem one_target (hi : i ∈ I) (hy : y ∈ D)
    (hp : On (through i y &&& partners i) j)
    (only : ∀ r, On (outside i y) r → r = e) : 223+y ∈ targets i := by
  have hh := List.all_eq_true.mp
    (List.all_eq_true.mp one_ok i (List.mem_range.mpr (mem_range.mp hi)))
    y (List.mem_range.mpr (mem_range.mp hy))
  apply encode_mem.mp
  have hn := on_ne hp
  have ht := tiny_of_only only
  simp [hn,ht] at hh
  exact hh

theorem one_allowed (he : e ∈ I)
    (only : ∀ r, On (outside i y) r → r = e) : On (startOne i y) e := by
  unfold startOne
  split
  · exact on_full he
  next hn =>
    have hh := Nat.testBit_log2 hn
    exact (only _ hh) ▸ hh

end OZG.Peel

namespace OZG.Peel
open Finset

variable {e i j y : ℕ} {m d : ℕ → ℝ}

theorem two_ordered (cert : Segment 0 893) (he : e ∈ I) (h : Scene e m d)
    (hi : i ∈ active e m d) (hj : j ∈ active e m d)
    (hd : Disjoint (row i) (row j)) (hz : ∑ x ∈ D, d x = 0)
    (n : 3 ≤ (support d).card) (lt : i < j)
    (allowedErase : i = 0 ∧ j = 177 → e ≠ 116)
    (a : Wide (support d) (code i)) (b : Wide (support d) (code j)) : False := by
  have ii := active_label hi
  have jj := active_label hj
  have ht := two_target ii jj lt (must_partner h hi hj hd hz a)
    (must_partner h hj hi hd.symm hz b)
  apply safe_of_all cert ii ht (support d) e
  · simpa only [second,known,ite_eq_left (mem_range.mp jj : j < 223)] using
      two_game he h hi hj hd hz n a b
  · rw [allowed, ite_eq_left (mem_range.mp jj : j < 223)]
    split
    next hij => exact on_xor (on_full he) (fun hx => allowedErase hij (on_pow.mp hx).symm)
    · exact on_full he

theorem one_ordered (cert : Segment 0 893) (he : e ∈ I) (h : Scene e m d)
    (hi : i ∈ active e m d) (hj : j ∈ active e m d)
    (hd : Disjoint (row i) (row j)) (hz : ∑ x ∈ D, d x = 0)
    (n : 3 ≤ (support d).card) (a : Wide (support d) (code i))
    (b : Alone (support d) j) : False := by
  obtain ⟨y,hy,yj,hu⟩ := b
  have ys := (mem_support.mp hy).1
  have ii := active_label hi
  have jj := active_label hj
  have hy' : ∀ z ∈ support d, z ∉ row i → z = y := by
    intro z hz' hn
    exact hu z hz' ((mem_union.mp (h.inside hi hj hd hz')).resolve_left hn)
  have hth : On (through i y) j := (through_mem ii ys).mpr ⟨jj,yj,hd⟩
  have only : ∀ r, On (outside i y) r → r = e := fun _ => outside_only h hi hz a hy hy'
  have ht := one_target ii ys (on_and.mpr ⟨hth,must_partner h hi hj hd hz a⟩) only
  have hn : ¬ 223+y < 223 := by omega
  have hsub : 223+y-223 = y := by omega
  apply safe_of_all cert ii ht (support d) e
  · simpa only [second,known,ite_eq_right hn,hsub] using one_game he h hz n a hy hy'
  · simpa only [allowed,ite_eq_right hn,hsub] using
      one_allowed he only

theorem split_row (h : Scene e m d) (hi : i ∈ active e m d) (hz : ∑ x ∈ D, d x = 0) :
    Wide (support d) (code i) ∨ Alone (support d) i := by
  obtain ⟨x,hx⟩ := h.hits hi hz
  obtain ⟨hX,hr⟩ := mem_inter.mp hx
  by_cases w : Wide (support d) (code i)
  · exact Or.inl w
  right
  refine ⟨x,hX,hr,?_⟩
  intro z hz' zr
  by_contra ne
  exact w ⟨z,hz',x,hX,ne,(mem_row.mp zr).2,(mem_row.mp hr).2⟩

theorem conclusion (cert : Segment 0 893) (he : e ∈ I) (h : Scene e m d)
    (hi : i ∈ active e m d) (hj : j ∈ active e m d)
    (hd : Disjoint (row i) (row j)) (hz : ∑ x ∈ D, d x = 0)
    (n : 3 ≤ (support d).card)
    (ok : ((i = 0 ∧ j = 177) ∨ (j = 0 ∧ i = 177)) → e ≠ 116) : False := by
  rcases split_row h hi hz with a|a <;> rcases split_row h hj hz with b|b
  · rcases lt_trichotomy i j with lt|eq|gt
    · exact two_ordered cert he h hi hj hd hz n lt (fun h => ok (.inl h)) a b
    · subst j
      obtain ⟨x,hx⟩ := h.hits hi hz
      exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_inter.mp hx).2
    · exact two_ordered cert he h hj hi hd.symm hz n gt (fun h => ok (.inr h)) b a
  · exact one_ordered cert he h hi hj hd hz n a b
  · exact one_ordered cert he h hj hi hd.symm hz n b a
  · obtain ⟨x,_,_,u⟩ := a
    obtain ⟨y,_,_,v⟩ := b
    have ht : support d ⊆ ({x,y} : Finset ℕ) := by
      intro z hz'
      rcases mem_union.mp (h.inside hi hj hd hz') with h₁|h₂
      · exact mem_insert.mpr (Or.inl (u z hz' h₁))
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (v z hz' h₂)))
    have hh := n.trans ((card_le_card ht).trans (card_insert_le x {y}))
    simp at hh

end OZG.Peel

-- Disjoint
/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj04: changed completion, incidence tables, linear algebra
and support certificates. The original proof structure is used with the
new row data and fresh kernel checks. -/

namespace OZG.Peel

theorem all_safe : Segment 0 893 :=
  (((((((((((((sectionPass0.join sectionPass1).join sectionPass2).join sectionPass3).join sectionPass4).join sectionPass5).join sectionPass6).join sectionPass7).join sectionPass8).join sectionPass9).join sectionPass10).join sectionPass11).join sectionPass12).join sectionPass13)

end OZG.Peel

namespace OZG
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem parts :
    row 177 = row 1 ∪ row 6 ∪ row 8 ∧ Disjoint (row 1) (row 6) ∧
    Disjoint (row 1 ∪ row 6) (row 8) ∧ Disjoint (row 0) (row 1) ∧
    Disjoint (row 0) (row 6) ∧ Disjoint (row 0) (row 8) := by
  decide +kernel

private theorem edge_case {m d : ℕ → ℝ} (h : Scene 116 m d)
    (hp : 0 ∈ active 116 m d) (hq : 177 ∈ active 116 m d) (hz : ∑ x ∈ D, d x = 0)
    (n : 3 ≤ (support d).card) : False := by
  obtain ⟨split177,d16,d168,d01,d06,d08⟩ := parts
  have zero (j : ℕ) (hj : j ∈ O.erase 116) (hd : Disjoint (row 0) (row j))
      (hne : j ≠ 177) : ∑ x ∈ row j, d x = 0 := by
    have hl : lin d j = 0 := by
      by_contra hn
      exact Peel.conclusion Peel.all_safe (by decide) h hp (activate h hj hn)
        hd hz n (by rintro (⟨_,h⟩|⟨_,h⟩) <;> omega)
    rw [lin_eq d (oi (mem_erase.mp hj).2),hz] at hl
    linarith only [hl]
  apply (mem_active.mp hq).2
  rw [lin_eq d (active_label hq),hz,split177,sum_union d168,sum_union d16,
    zero 1 (by decide) d01 (by decide), zero 6 (by decide) d06 (by decide),
    zero 8 (by decide) d08 (by decide)]
  norm_num

/-- If two surviving active rows are disjoint, the difference has fewer
than three nonzero coordinates. -/
theorem large_impossible {e p q : ℕ} {m d : ℕ → ℝ}
    (he : e ∈ I) (h : Scene e m d) (hp : p ∈ active e m d) (hq : q ∈ active e m d)
    (hd : Disjoint (row p) (row q)) (hz : ∑ x ∈ D, d x = 0)
    (n : 3 ≤ (support d).card) : False :=
  by
    by_cases bad : ((p = 0 ∧ q = 177) ∨ (q = 0 ∧ p = 177)) ∧ e = 116
    · rcases bad with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),rfl⟩
      · exact edge_case h hp hq hz n
      · exact edge_case h hq hp hz n
    exact Peel.conclusion Peel.all_safe he h hp hq hd hz n (fun a b => bad ⟨a,b⟩)

end OZG
