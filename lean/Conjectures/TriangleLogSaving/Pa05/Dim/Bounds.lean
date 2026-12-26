import Conjectures.TriangleLogSaving.Pa05.Dim.LowerOld
import Conjectures.TriangleLogSaving.Pa05.Dim.OneSpan
import Conjectures.TriangleLogSaving.Pa05.Dim.TriJoint
import Conjectures.TriangleLogSaving.Pa05.Dim.Depend

/- SPDX-License-Identifier: Apache-2.0
   Two independent equations on the wide set, one on the narrow set.
   These give matching upper bounds by removing pivot coordinates. -/
namespace CollisionSpan
open Finset XFour
open scoped Classical

lemma kernel_two {a b c d x y : ℝ} (hne : a*d-b*c ≠ 0)
    (h : a*x+b*y = 0) (h' : c*x+d*y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left hne
    linear_combination d*h - b*h'
  · apply (mul_eq_zero.mp ?_).resolve_left hne
    linear_combination a*h' - c*h

set_option maxRecDepth 16384 in
lemma wide_only {z : V} (hz : z ∈ space M)
    (h : ∀ i : Fin 181, i.val ∈ (wide.erase 0).erase 9 → z i = 0)
    (i : ℕ) (hi : i ∈ I) (ni : i ≠ 0) (nj : i ≠ 9) : get z i = 0 := by
  by_cases hw : i ∈ wide
  · rw [get_eval _ i (mem_range.mp hi)]
    exact h ⟨i,mem_range.mp hi⟩ (mem_erase.mpr ⟨nj,mem_erase.mpr ⟨ni,hw⟩⟩)
  exact wide_space z hz i hi hw

theorem base_upper : Module.finrank ℝ (space M) ≤ 119 := by
  obtain ⟨big,_,count,_,o,n,_,det,_⟩ := sizes
  rw [← count]
  refine rank_upper _ _ ((erase_subset _ _).trans ((erase_subset _ _).trans big)) ?_
  intro z hz h
  have sum2 (p : ℕ → ℤ) (hp : ann p z) :
      (p 0:ℝ)*get z 0 + (p 9:ℝ)*get z 9 = 0 := by
    have sub : ({0,9} : Finset ℕ) ⊆ I := insert_subset o (singleton_subset_iff.mpr n)
    unfold ann at hp
    rw [← sum_subset sub] at hp
    · rw [sum_insert (by decide : 0 ∉ ({9} : Finset ℕ)),sum_singleton] at hp
      exact hp
    · intro i hi ni
      simp only [mem_insert,mem_singleton,not_or] at ni
      rw [wide_only hz h i hi ni.1 ni.2,mul_zero]
  have det' : (u 0:ℝ)*v 9 - (u 9:ℝ)*v 0 ≠ 0 := by
    unfold minor at det
    exact_mod_cast det
  obtain ⟨l,rh⟩ := kernel_two det' (sum2 _ (base_ann Up.neutral_u z hz))
    (sum2 _ (base_ann Up.neutral_v z hz))
  funext i
  change z i = 0
  rw [← get_eval z i.val i.isLt]
  by_cases a : i.val = 0
  · rwa [a]
  by_cases b : i.val = 9
  · rwa [b]
  exact wide_only hz h i.val (mem_range.mpr i.isLt) a b

theorem original : Module.finrank ℝ (space M) = 119 := le_antisymm base_upper base_lower

def Covered : Prop :=
  ∀ k ∈ range 42, one k = Submodule.span ℝ (vector k '' (↑(lit k) : Set ℕ))

lemma joint_support (all : Covered) : ∀ z ∈ joint, supported narrow z := by
  refine support_span ?_
  intro z hz
  obtain ⟨k,hk,mem⟩ := (show ∃ k ∈ range 42, z ∈ one k from hz)
  rw [all k hk] at mem
  refine support_span (A := vector k '' (↑(lit k) : Set ℕ)) ?_ z mem
  rintro _ ⟨n,hn,rfl⟩
  intro i hi no
  rw [get_eval _ _ (mem_range.mp hi)]
  have absent : i ∉ S n := fun h => no (allNarrow k hk n hn h)
  simp only [vector,seed,absent,ite_false]

theorem joint_upper (all : Covered) : Module.finrank ℝ joint ≤ 71 := by
  obtain ⟨_,small,_,count,_,_,h27,_,nz⟩ := sizes
  rw [← count]
  refine rank_upper _ _ ((erase_subset _ _).trans small) ?_
  intro z hz h
  have outside (i : ℕ) (hi : i ∈ I) (ne : i ≠ 27) : get z i = 0 := by
    by_cases hn : i ∈ narrow
    · rw [get_eval _ _ (mem_range.mp hi)]
      exact h ⟨i,mem_range.mp hi⟩ (mem_erase.mpr ⟨ne,hn⟩)
    exact joint_support all z hz i hi hn
  have ha := base_ann Up.neutral_u z (joint_old hz)
  unfold ann at ha
  rw [sum_eq_single_of_mem 27 h27
    (fun i hi ne => by rw [outside i hi ne,mul_zero])] at ha
  have pivot : get z 27 = 0 := (mul_eq_zero.mp ha).resolve_left (by exact_mod_cast nz)
  funext i
  change z i = 0
  rw [← get_eval z i.val i.isLt]
  by_cases a : i.val = 27
  · rwa [a]
  exact outside _ (mem_range.mpr i.isLt) a

theorem span_basis (all : Covered) (k : ℕ) (hk : k ∈ range 42) :
    one k = Submodule.span ℝ (vector k '' (↑(basisIds k) : Set ℕ)) := by
  rw [all k hk]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,rfl⟩
    by_cases hs : k ∈ special
    · by_cases ha : n = optionA k
      · subst n; exact redundant k hs
      exact Submodule.subset_span ⟨n,show n ∈ basisIds k by
        rw [basisIds,ite_eq_left hs]
        exact mem_erase.mpr ⟨ha,hn⟩,rfl⟩
    rw [basisIds,ite_eq_right hs]
    exact Submodule.subset_span ⟨n,hn,rfl⟩
  apply Submodule.span_mono
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨n,basis_subset k hn,rfl⟩

theorem one_upper (all : Covered) (k : ℕ) (hk : k ∈ range 42) :
    Module.finrank ℝ (one k) ≤ (basisIds k).card := by
  rw [span_basis all k hk,← Finset.coe_image]
  exact le_trans (finrank_span_finset_le_card (R := ℝ) _) (card_image_le)

end CollisionSpan
