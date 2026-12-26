import Conjectures.TriangleLogSaving.Pa05.Meet.Bands
import Conjectures.TriangleLogSaving.Pa05.Meet.Allocation
import Conjectures.TriangleLogSaving.Pa05.Meet.TreesBound
import Conjectures.TriangleLogSaving.Pa05.Dim.Certificate
import Conjectures.TriangleLogSaving.Pa05.Dim.Bounds
import Conjectures.TriangleLogSaving.Pa05.Meet.SinglesBound

/- SPDX-License-Identifier: Apache-2.0
   Ordinary pairs span at least 55 dimensions. Their two cores have
   dimension at least 30 each and fit inside the same 55-dimensional
   envelope. Exceptional pairs share a diagonal set of generators,
   and the rest have one null equation per component. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical

theorem rank_one (all : Covered) (k : ℕ) (hk : k ∈ range 42) :
    Module.finrank ℝ (one k) = cost k :=
  le_antisymm (one_upper all k hk) (one_lower all_checked k hk)

theorem listed_upper (all : Covered) {k l m : ℕ} {H : Finset ℕ} {bs : List (Finset ℕ)}
    (hk : k ∈ range 42) (hl : l ∈ range 42) (h : boundCheck k l m H bs) :
    Module.finrank ℝ (one k ⊔ one l : Submodule ℝ V) ≤ m := by
  let C := Submodule.span ℝ (vector k '' (↑H : Set ℕ))
  obtain ⟨hb,priceEq,f,g⟩ := h
  have sub : (one k ⊔ one l : Submodule ℝ V) ≤ C ⊔ bands bs := by
    rw [all k hk,all l hl]
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro z ⟨n,hn,rfl⟩
      rcases f n hn with share|cover
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨n,share,rfl⟩)
      · exact Submodule.mem_sup_right (in_bands all_checked k n hk hn bs cover)
    · rintro z ⟨n,hn,rfl⟩
      rcases g n hn with ⟨share,eq⟩|cover
      · have e : vector k n = vector l n := by
          funext i
          unfold vector seed
          by_cases hi : i.val ∈ S n
          · rw [ite_eq_left hi,ite_eq_left hi,eq i.val hi]
          · rw [ite_eq_right hi,ite_eq_right hi]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨n,share,e⟩)
      · exact Submodule.mem_sup_right (in_bands all_checked l n hl hn bs cover)
  have card : Module.finrank ℝ C ≤ H.card := by
    unfold C
    rw [← coe_image]
    exact le_trans (finrank_span_finset_le_card (R := ℝ) _) card_image_le
  refine le_trans (Submodule.finrank_mono sub)
    (le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _) ?_)
  exact (Nat.add_le_add card (price_bound bs hb)).trans (le_of_eq priceEq)

lemma core_subset (k) (hk : k ∈ range 42) :
    coreSpan k ≤ one k ∧ coreSpan k ≤ bands threeBlocks := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,rfl⟩
    exact in_space (all_checked k hk) (mem_union_left _ hn)
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,rfl⟩
    exact in_bands all_checked k n hk (mem_union_left _ hn) _ (normal_form.2.2 n hn)

theorem low_floor (k l) (hk : k ∈ range 42) (hl : l ∈ range 42) :
    5 ≤ commonDim k l := by
  have a := core_subset k hk
  have b := core_subset l hl
  have h := Submodule.finrank_mono (sup_le a.2 b.2)
  have bound : Module.finrank ℝ (bands threeBlocks) ≤ 55 :=
    (price_bound _ normal_form.1).trans (le_of_eq normal_form.2.1)
  have u := Submodule.finrank_sup_add_finrank_inf_eq (coreSpan k) (coreSpan l)
  have p := core_lower all_checked k hk
  have q := core_lower all_checked l hl
  have sub : (coreSpan k ⊓ coreSpan l : Submodule ℝ V) ≤ (one k ⊓ one l : Submodule ℝ V) :=
    inf_le_inf a.1 b.1
  exact le_trans (by omega) (Submodule.finrank_mono sub)

theorem meet_count (all : Covered) (k l m : ℕ) (hk : k ∈ range 42) (hl : l ∈ range 42)
    (eq : Module.finrank ℝ (one k ⊔ one l : Submodule ℝ V) = m) :
    commonDim k l = commonCount k l m := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (one k) (one l)
  rw [rank_one all k hk,rank_one all l hl,eq] at h
  unfold commonDim commonCount
  omega

theorem low_ceiling (all : Covered) (k l) (hk : k ∈ range 42) (hl : l ∈ range 42)
    (h : ∀ n ∈ core, independentAt k l n) : commonDim k l ≤ 9 := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (one k) (one l)
  rw [rank_one all k hk,rank_one all l hl] at eq
  have b := generic_lower all_checked k l hk hl h
  have u := sizes_one k hk
  have v := sizes_one l hl
  unfold commonDim
  omega

theorem high_exact (all : Covered) {k l m : ℕ} (h : (k,l,m) ∈ cases5) :
    commonDim k l = commonCount k l m := by
  obtain ⟨hk,hl,_⟩ := high _ h
  exact meet_count all k l m hk hl (le_antisymm
    (listed_upper all hk hl (sufficient _ _ _ h)) (exceptional_lower all_checked k l m h))

end CollisionSpan
