import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Topology

/-
SPDX-License-Identifier: Apache-2.0
-/

/-!
## A countable family of closed pieces

Away from countably many Cantor coordinates, the uncovered remainder
of a countable open cover eventually has a uniform bound in a given
column on some cylinder. Points exceeding this bound form countably
many closed pieces, each covered by an initial segment of the cover.
-/

noncomputable section
namespace CylinderSpace

open Set

variable {Y : Type*} [TopologicalSpace Y] {A : Data} {e : Y ≃ X}

def Piece (U : ℕ → Set Y) (S : Set Y) : Prop :=
  IsClosed S ∧ ∃ n : ℕ, ∀ y ∈ S, ∃ i ≤ n, y ∈ U i

def tailSet (e : Y ≃ X) (U : ℕ → Set Y) (n : ℕ) : Set X :=
  {x | ∀ i ≤ n, e.symm x ∉ U i}

def cell (A : Data) (e : Y ≃ X) (t : ℕ × Word × ℕ) : Set Y :=
  {y | key t.2.1.1 (A (e y)).r = t.2.1 ∧ (A (e y)).a t.1 = t.2.2}

def pieces (A : Data) (e : Y ≃ X) (U : ℕ → Set Y) :=
  range (cell A e) ∩ {S | Piece U S}

theorem count_pieces (A : Data) (e : Y ≃ X) (U : ℕ → Set Y) :
    (pieces A e U).Countable := (countable_range _).mono inter_subset_left

namespace Model

variable (d : Model A e)

include d

theorem tail_bad {U : ℕ → Set Y} (op : ∀ n, IsOpen (U n))
    (cov : ∀ y, ∃ n, y ∈ U n) (i : ℕ) :
    (Bad A (tailSet e U) i).Countable := by
  by_contra h
  obtain ⟨y,c⟩ := capture d.toDone _ _ h
  obtain ⟨l,hl⟩ := cov (e.symm y)
  obtain ⟨n,hn⟩ := (d.opened _).mp (op _) _ hl
  obtain ⟨m,le,x,hx,p,_⟩ := c (max l n)
  apply hx l ((le_max_left _ _).trans le)
  apply hn
  simpa only [basic,mem_preimage,e.apply_symm_apply] using (d.laws y).dec (le_max_right l n) p

theorem cell_closed (t : ℕ × Word × ℕ) : IsClosed (cell A e t) := by
  rcases t with ⟨i,w,q⟩
  constructor
  apply (d.opened _).mpr
  intro y hy
  let n := w.1 + i + q + 1
  refine ⟨n,fun z hz h => hy ?_⟩
  have hr := ((d.laws (e y)).near n _ hz).down (show w.1 ≤ n by dsimp [n]; omega)
  change key w.1 (A (e z)).r = w ∧ (A (e z)).a i = q at h
  have hi : i < n := by dsimp [n]; omega
  have hq : (A (e z)).a i ≤ n := by rw [h.2]; dsimp [n]; omega
  exact ⟨hr.eq_key.trans h.1, ((d.laws _).levels _ _ hz _ hi hq).symm.trans h.2⟩

theorem local_cover {U : ℕ → Set Y} (y : Y)
    (h : (A (e y)).r ∉ ⋃ i, Bad A (tailSet e U) i) :
    ∃ n, ∀ z ∈ basic A e y n, z ≠ y → z ∈ ⋃₀ pieces A e U := by
  let k := (A (e y)).k
  have h' : (A (e y)).r ∉ Bad A (tailSet e U) k :=
    fun g => h (mem_iUnion.mpr ⟨k,g⟩)
  obtain ⟨n,hn⟩ := not_forall.mp h'
  refine ⟨n,fun z hz ne => ?_⟩
  let q := (A (e z)).a k
  let r := (A (e y)).r
  have large : n < q := (d.laws _).jump n _ hz (fun eq => ne (e.injective eq))
  let t := (k,key n r,q)
  refine mem_sUnion.mpr ⟨cell A e t,⟨mem_range_self _,d.cell_closed t,n,?_⟩,?_⟩
  · intro w hw
    change key n (A (e w)).r = key n r ∧ (A (e w)).a k = q at hw
    by_contra! a
    apply hn
    refine ⟨e w,?_,near_of_key hw.1.symm,hw.2.symm ▸ large⟩
    intro i l
    rw [e.symm_apply_apply]
    exact a i l
  · exact ⟨((d.laws _).near n _ hz).eq_key.symm,rfl⟩

end Model

end CylinderSpace
