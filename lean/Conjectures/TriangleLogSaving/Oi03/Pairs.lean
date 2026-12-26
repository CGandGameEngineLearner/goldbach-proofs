import Mathlib
import Conjectures.TriangleLogSaving.Oi03.Data
import Conjectures.TriangleLogSaving.Oi03.Half

namespace Orchard
open Finset
namespace LinkPair
open Orchard.Tilt

def mark (a b c x i : ℕ) : Bool :=
  decide (x < 171) && ((rowCode a).testBit x == i.testBit 0) &&
  ((rowCode b).testBit x == i.testBit 1) && ((rowCode c).testBit x == i.testBit 2)

def check (h x y a b c u v : ℕ) : Bool :=
  decide (h ∈ I ∧ a ∈ keep ∧ b ∈ keep ∧ c ∈ keep) &&
  !(rowCode h).testBit u && !(rowCode h).testBit v &&
  mark a b c 164 0 && mark a b c x 7 && mark a b c u 1 && mark a b c v 2 && mark a b c y 4

theorem marked (rows : ∀ i ∈ I, r i = cells (rowCode i)) {a b c x i : ℕ}
    (ha : a ∈ keep) (hb : b ∈ keep) (hc : c ∈ keep) (hm : mark a b c x i) :
    tag (r a) (r b) (r c) i x := by
  simp only [mark, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨⟨hx,ea⟩,eb⟩,ec⟩ := hm
  have dx : x ∈ D := mem_range.mpr hx
  rw [rows _ (mem_sdiff.mp ha).1, rows _ (mem_sdiff.mp hb).1, rows _ (mem_sdiff.mp hc).1]
  simp [tag, mem_cells, dx, ea, eb, ec]

theorem rule {U A E C : Finset ℕ} {x y u v : ℕ}
    (hu : U ∈ pool) (ha : A ∈ B) (he : E ∈ B) (hc : C ∈ B)
    (p0 : tag A E C 0 164) (p7 : tag A E C 7 x)
    (p1 : tag A E C 1 u) (p2 : tag A E C 2 v) (p4 : tag A E C 4 y)
    (nu : u ∉ U) (nv : v ∉ U) (hx : 164 ∈ U) (xx : x ∈ U) : y ∈ U := by
  classical
  by_contra ny
  have h7 : hit A E C 7 := ⟨x, p7⟩
  have p : takeAt A E C U 0 := ⟨164,hx,p0⟩
  have q : takeAt A E C U 7 := ⟨x,xx,p7⟩
  have u1 : takeAt A E C (D \ U) 1 := ⟨u,mem_sdiff.mpr ⟨p1.1,nu⟩,p1⟩
  have v2 : takeAt A E C (D \ U) 2 := ⟨v,mem_sdiff.mpr ⟨p2.1,nv⟩,p2⟩
  have y4 : takeAt A E C (D \ U) 4 := ⟨y,mem_sdiff.mpr ⟨p4.1,ny⟩,p4⟩
  obtain ⟨m,hm,mU,mA,mE,mC⟩ := Orchard.Tilt.join
    (base ⟨u,p1⟩ ⟨v,p2⟩ ⟨y,p4⟩ h7)
    (tilt p q p h7 (by decide)) (tilt u1 v2 y4 h7 (by decide))
  obtain ⟨_,_,_,miss,ban⟩ := mem_filter.mp hu
  apply ban
  refine ⟨{U,A,E,C}, mem_powersetCard.mpr ⟨?_,?_⟩, m, hm, ?_⟩
  · intro V hV
    simp at hV
    rcases hV with rfl|rfl|rfl|rfl <;> simp [ha,he,hc]
  · have n : ∀ V ∈ B, U ≠ V := fun _ h e => miss (e.symm ▸ h)
    have ua : u ∈ A := p1.2.1.mpr (by decide)
    have ve : v ∈ E := p2.2.2.1.mpr (by decide)
    have ae : A ≠ E := fun e => (by decide : (1:ℕ).testBit 1 ≠ true) (p1.2.2.1.mp (e ▸ ua))
    have ac : A ≠ C := fun e => (by decide : (1:ℕ).testBit 2 ≠ true) (p1.2.2.2.mp (e ▸ ua))
    have ec : E ≠ C := fun e => (by decide : (2:ℕ).testBit 2 ≠ true) (p2.2.2.2.mp (e ▸ ve))
    simp [n A ha,n E he,n C hc,ae,ac,ec]
  · intro V hV
    simp at hV
    rcases hV with rfl|rfl|rfl|rfl <;> assumption

theorem force (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ} {h : ℕ}
    (hu : U ∈ pool) (sub : U ⊆ r h) (ha : 164 ∈ U)
    (x y a b c u v : ℕ) (cert : check h x y a b c u v) : x ∈ U → y ∈ U := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi,ia,ib,ic⟩,nu⟩,nv⟩,t0⟩,t7⟩,t1⟩,t2⟩,t4⟩ := cert
  have out {z : ℕ} (nz : (rowCode h).testBit z = false) : z ∉ U := by
    intro hz
    have g := sub hz
    rw [rows h hi, mem_cells, nz] at g
    exact Bool.false_ne_true g.2
  have take : ∀ j ∈ keep, r j ∈ B := fun j hj => mem_image.mpr ⟨j,hj,rfl⟩
  exact rule hu (take a ia) (take b ib) (take c ic)
    (marked rows ia ib ic t0) (marked rows ia ib ic t7) (marked rows ia ib ic t1)
    (marked rows ia ib ic t2) (marked rows ia ib ic t4) (out nu) (out nv) ha

end LinkPair

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem coupled6 (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ pool) (sub : U ⊆ r 6) (ha : 164 ∈ U) : coupled pairs6 U := by
  have go := LinkPair.force rows hu sub ha
  simp [coupled, pairs6]
  exact ⟨go 109 150 12 18 110 6 3 (by decide +kernel), go 150 109 15 20 110 41 6 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem coupled13 (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ pool) (sub : U ⊆ r 13) (ha : 164 ∈ U) : coupled pairs13 U := by
  have go := LinkPair.force rows hu sub ha
  simp [coupled, pairs13]
  exact ⟨⟨go 133 167 1 18 26 0 3 (by decide +kernel), go 167 133 4 23 26 105 32 (by decide +kernel)⟩,
         ⟨go 110 163 1 18 38 0 3 (by decide +kernel), go 163 110 7 14 38 67 31 (by decide +kernel)⟩,
         ⟨go 120 151 3 18 42 2 3 (by decide +kernel), go 151 120 8 23 42 64 32 (by decide +kernel)⟩,
         ⟨go 85 138 3 18 80 2 3 (by decide +kernel), go 138 85 2 14 80 1 31 (by decide +kernel)⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem coupled19 (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ pool) (sub : U ⊆ r 19) (ha : 164 ∈ U) : coupled pairs19 U := by
  have go := LinkPair.force rows hu sub ha
  simp [coupled, pairs19]
  exact ⟨⟨go 1 28 2 10 160 9 2 (by decide +kernel), go 28 1 5 12 160 134 6 (by decide +kernel)⟩,
         ⟨go 44 79 0 10 161 10 2 (by decide +kernel), go 79 44 2 15 161 3 63 (by decide +kernel)⟩,
         ⟨go 30 43 1 9 162 0 7 (by decide +kernel), go 43 30 2 12 162 3 6 (by decide +kernel)⟩,
         ⟨go 20 105 3 12 163 2 6 (by decide +kernel), go 105 20 4 9 163 111 7 (by decide +kernel)⟩,
         ⟨go 11 57 1 10 164 0 2 (by decide +kernel), go 57 11 0 11 164 10 0 (by decide +kernel)⟩,
         ⟨go 58 113 3 9 164 2 10 (by decide +kernel), go 113 58 5 12 164 134 6 (by decide +kernel)⟩⟩

end Orchard
