import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Capture

/-
SPDX-License-Identifier: Apache-2.0
-/

/-! The equivalence allows us to realize the same example in any universe. -/

noncomputable section
namespace CylinderSpace

open Set Topology Filter

variable {Y : Type*} {A : Data} {e : Y ≃ X}

def basic (A : Data) (e : Y ≃ X) (y : Y) (n : ℕ) := e ⁻¹' (A (e y)).B n

abbrev space (d : Done A) (e : Y ≃ X) : TopologicalSpace Y where
  IsOpen U := ∀ y ∈ U, ∃ n, basic A e y n ⊆ U
  isOpen_univ _ _ := ⟨0,subset_univ _⟩
  isOpen_inter _ _ l r y h := by
    obtain ⟨n,hn⟩ := l y h.1
    obtain ⟨m,hm⟩ := r y h.2
    exact ⟨max n m,fun z hz => ⟨hn ((d.laws _).dec (le_max_left _ _) hz),
      hm ((d.laws _).dec (le_max_right _ _) hz)⟩⟩
  isOpen_sUnion _ p y h := by
    obtain ⟨s,hs,hy⟩ := mem_sUnion.mp h
    obtain ⟨n,hn⟩ := p _ hs y hy
    exact ⟨n,hn.trans (subset_sUnion_of_mem hs)⟩

structure Model (A : Data) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ X)  : Prop extends Done A where
  opened : ∀ U : Set Y, IsOpen U ↔ ∀ y ∈ U, ∃ n, basic A e y n ⊆ U

theorem realize (d : Done A) (e : Y ≃ X) : @Model A Y (space d e) e := by
  let _ := space d e
  exact ⟨d,fun _ => Iff.rfl⟩

namespace Model

variable [TopologicalSpace Y] (d : Model A e)

include d

theorem mem_basic (y : Y) (n : ℕ) : y ∈ basic A e y n := (d.laws _).contains n

theorem open_basic (y : Y) (n : ℕ) : IsOpen (basic A e y n) := by
  apply (d.opened _).mpr
  intro z hz
  obtain ⟨m,hm⟩ := d.control (e z) (e y) n
  exact ⟨m,fun t ht => (hm _ ht).mpr hz⟩

theorem closed_basic (y : Y) (n : ℕ) : IsClosed (basic A e y n) := by
  constructor
  apply (d.opened _).mpr
  intro z hz
  obtain ⟨m,hm⟩ := d.control (e z) (e y) n
  exact ⟨m,fun t ht b => hz ((hm _ ht).mp b)⟩

theorem sep : T1Space Y := by
  constructor
  intro y
  constructor
  apply (d.opened _).mpr
  intro z hz
  let n := (A (e y)).a (A (e z)).k
  refine ⟨n,fun w hw eq => ?_⟩
  obtain rfl := mem_singleton_iff.mp eq
  exact (lt_irrefl n) ((d.laws _).jump _ _ hw (fun a => hz (e.injective a).symm))

theorem separation : T3Space Y := by
  have := d.sep
  have : RegularSpace Y := by
    apply RegularSpace.of_hasBasis (ι:=fun _ : Y => ℕ) (s:=basic A e) (p:=fun _ _ => True)
    · intro y
      constructor
      intro U
      constructor
      · intro hu
        obtain ⟨V,sub,vo,yv⟩ := mem_nhds_iff.mp hu
        obtain ⟨n,hn⟩ := (d.opened V).mp vo _ yv
        exact ⟨n,trivial,hn.trans sub⟩
      · rintro ⟨n,_,hn⟩
        exact Filter.mem_of_superset ((d.open_basic _ _).mem_nhds (d.mem_basic y n)) hn
    · exact fun y n _ => d.closed_basic y n
  exact {}

theorem layers :
    ∃ s : ℕ → Set Y, (⋃ n, s n) = univ ∧ ∀ n, TopologicalSpace.MetrizableSpace (s n) := by
  let s (n : ℕ) := {y : Y | ((A (e y)).k,(A (e y)).a (A (e y)).k) = n.unpair}
  refine ⟨s,eq_univ_of_forall (fun y => ?_),fun n => ?_⟩
  · refine mem_iUnion.mpr ⟨Nat.pair (A (e y)).k ((A (e y)).a (A (e y)).k),?_⟩
    simp [s]
  · have h : IsDiscrete (s n) := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro y hy
      let k := (A (e y)).k
      let m := (A (e y)).a k
      refine ⟨basic A e y m,d.open_basic _ _,?_⟩
      ext z
      refine ⟨fun hz => ?_,fun eq => ?_⟩
      · apply mem_singleton_iff.mpr
        by_contra ne
        have gt := (d.laws _).jump _ _ hz.1 (fun eq => ne (e.injective eq))
        obtain ⟨p,q⟩ := Prod.mk.inj (hz.2.trans hy.symm)
        rw [p] at q
        exact gt.ne q.symm
      · rw [mem_singleton_iff.mp eq]
        exact ⟨d.mem_basic _ _,hy⟩
    have := isDiscrete_iff_discreteTopology.mp h
    infer_instance

end Model

end CylinderSpace
