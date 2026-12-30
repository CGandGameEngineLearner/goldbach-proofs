import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Cells

/-
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace CylinderSpace

open Set

variable {Y : Type*} [TopologicalSpace Y] {A : Data} {e : Y ≃ X}

namespace Model

variable (d : Model A e)

include d

/-- Only points off the discrete base need special treatment above
the exceptional positions. Their neighborhoods have countable union. -/
theorem reduce_exceptions {T : Set R} (h : T.Countable) :
    ∃ O : Set Y, O.Countable ∧ IsOpen O ∧
      ∀ y, (A (e y)).r ∈ T → y ∉ O → basic A e y 0 ⊆ {y} := by
  let J := (fun i => (A (Sum.inr i)).r) ⁻¹' T
  have cj : J.Countable := h.preimage d.inj
  let v (i : Stage) := e.symm (Sum.inr i)
  let O := ⋃ i ∈ J, basic A e (v i) 0
  refine ⟨O,?_,?_,?_⟩
  · exact cj.biUnion fun i _ => (d.laws (e (v i))).small.preimage e.injective
  · exact isOpen_iUnion fun i => isOpen_iUnion fun _ => d.open_basic _ _
  · intro y hy no z hz
    cases a : e y with
    | inl g =>
      apply e.injective
      change e z ∈ (A (e y)).B 0 at hz
      rw [a,d.base] at hz
      exact (mem_singleton_iff.mp hz).trans a.symm
    | inr i =>
      rw [a] at hy
      have eq : y = v i := (e.eq_symm_apply).mpr a
      apply (no _).elim
      exact mem_iUnion₂.mpr ⟨i,hy,eq.symm ▸ d.mem_basic y 0⟩

theorem shrink {U : ℕ → Set Y} (op : ∀ n, IsOpen (U n))
    (cov : ∀ y, ∃ n, y ∈ U n) :
    ∃ C : Set (Set Y), C.Countable ∧ (∀ S ∈ C, Piece U S) ∧ ⋃₀ C = univ := by
  have := d.sep
  let T := ⋃ i, Bad A (tailSet e U) i
  have ct : T.Countable := countable_iUnion (d.tail_bad op cov)
  obtain ⟨O,co,oo,exc⟩ := d.reduce_exceptions ct
  let P := pieces A e U
  let L := (O ∪ ⋃₀ P)ᶜ
  have closed {S : Set Y} (h : S ⊆ L) : IsClosed S := by
    constructor
    apply (d.opened _).mpr
    intro y hy
    by_cases oy : y ∈ O
    · obtain ⟨n,hn⟩ := (d.opened _).mp oo y oy
      exact ⟨n,fun z hz g => (h g) (Or.inl (hn hz))⟩
    by_cases b : (A (e y)).r ∈ T
    · exact ⟨0,fun z hz => (mem_singleton_iff.mp (exc y b oy hz)).symm ▸ hy⟩
    obtain ⟨n,hn⟩ := d.local_cover (U:=U) y b
    exact ⟨n,fun z hz g => (h g) (Or.inr (hn z hz (fun a => hy (a ▸ g))))⟩
  let Q := (fun y : Y => ({y} : Set Y)) '' O
  let H := range fun n => L ∩ U n
  refine ⟨P ∪ Q ∪ H, ((count_pieces _ _ _).union (co.image _)).union
    (countable_range _),?_,?_⟩
  · rintro S ((p|⟨y,_,rfl⟩)|⟨n,rfl⟩)
    · exact p.2
    · obtain ⟨n,hn⟩ := cov y
      exact ⟨isClosed_singleton,n,fun z hz => ⟨n,le_rfl,(mem_singleton_iff.mp hz).symm ▸ hn⟩⟩
    · exact ⟨closed inter_subset_left,n,fun _ hz => ⟨n,le_rfl,hz.2⟩⟩
  · apply eq_univ_of_forall
    intro y
    by_cases a : y ∈ O ∪ ⋃₀ P
    · rcases a with p|p
      · exact mem_sUnion.mpr ⟨{y},Or.inl (Or.inr ⟨y,p,rfl⟩),rfl⟩
      · obtain ⟨S,s,t⟩ := mem_sUnion.mp p
        exact mem_sUnion.mpr ⟨S,Or.inl (Or.inl s),t⟩
    · obtain ⟨n,hn⟩ := cov y
      exact mem_sUnion.mpr ⟨_,Or.inr ⟨n,rfl⟩,a,hn⟩

end Model

end CylinderSpace
