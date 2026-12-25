import Mathlib
import Conjectures.TriangleLogSaving.Nf01.Aux2

/- Based on NF01 by rainbowxxx, CGandGameEngineLearner/goldbach-proofs, Apache-2.0. Modified for NZ01. -/

namespace Nz01Proof
open Nf01Proof

theorem select_matched {L_int R_int W M K u : ℕ} {A P : Finset ℕ} {cap : ℕ → ℕ}
    (hW : 0 < W) (hLR : W ≤ R_int - L_int) (hM : 0 < M) (hK : 1 ≤ K)
    (hA : A ⊆ Finset.range M)
    (hP_sub : P ⊆ Finset.Ico L_int R_int)
    (hcell_le : ∀ j < (R_int - L_int) / W, ∀ a < M,
      ((P ∩ Finset.Ico (blkPt L_int R_int W j) (blkPt L_int R_int W (j + 1))).filter
        (fun q => q % M = a)).card ≤ K * cap j)
    (hpool : ∀ a ∈ A, K * u ≤ (P.filter (fun q => q % M = a)).card) :
    ∃ S ⊆ P, S.card = u * A.card ∧
      (∀ j < (R_int - L_int) / W, ∀ a < M,
        ((S ∩ Finset.Ico (blkPt L_int R_int W j) (blkPt L_int R_int W (j + 1))).filter
          (fun q => q % M = a)).card ≤ cap j) ∧
      ∀ a < M, (S.filter (fun q => q % M = a)).card = if a ∈ A then u else 0 := by
  let N := (R_int - L_int) / W
  let I := fun j => Finset.Ico (blkPt L_int R_int W j) (blkPt L_int R_int W (j + 1))
  let fiber := fun a => P.filter (fun q => q % M = a)
  have select : ∀ a ∈ A, ∃ V ⊆ fiber a, V.card = u ∧
      ∀ j < N, (V ∩ I j).card ≤ cap j := by
    intro a ha
    have hsub : fiber a ⊆ P := Finset.filter_subset _ _
    have hupper : ∀ j < N, ∀ b < M,
        ((fiber a ∩ I j).filter (fun q => q % M = b)).card ≤ K * cap j := by
      intro j hj b hb
      refine (Finset.card_le_card ?_).trans (hcell_le j hj b hb)
      intro q hq
      obtain ⟨hq',hres⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqa,hqI⟩ := Finset.mem_inter.mp hq'
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hsub hqa,hqI⟩,hres⟩
    obtain ⟨U,hU,hcap,hcard⟩ := exists_capped_pool hW hLR hM hK (hsub.trans hP_sub) hupper
    have hmin : u ≤ U.card := Nat.le_of_mul_le_mul_left
      ((hpool a ha).trans hcard) hK
    obtain ⟨V,hV,hs⟩ := Finset.exists_subset_card_eq hmin
    refine ⟨V,hV.trans hU,hs,?_⟩
    intro j hj
    refine (Finset.card_le_card ?_).trans (hcap j hj a (Finset.mem_range.mp (hA ha)))
    intro q hq
    obtain ⟨hqV,hqI⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hV hqV,hqI⟩,
      (Finset.mem_filter.mp (hU (hV hqV))).2⟩
  choose! V hV hsize hcap using select
  let S := A.biUnion V
  have hdisj : Set.PairwiseDisjoint (A : Set ℕ) V := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr ?_
    intro q hqa hqb
    exact hne ((Finset.mem_filter.mp (hV a ha hqa)).2.symm.trans
      (Finset.mem_filter.mp (hV b hb hqb)).2)
  have hfiber (a : ℕ) : S.filter (fun q => q % M = a) = if a ∈ A then V a else ∅ := by
    ext q
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hs,hres⟩
      obtain ⟨b,hb,hq⟩ := Finset.mem_biUnion.mp hs
      have he : b = a := (Finset.mem_filter.mp (hV b hb hq)).2.symm.trans hres
      subst b
      rwa [ite_eq_left hb]
    · split
      · rename_i ha
        intro hq
        exact ⟨Finset.mem_biUnion.mpr ⟨a,ha,hq⟩,(Finset.mem_filter.mp (hV a ha hq)).2⟩
      · simp
  refine ⟨S,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨a,ha,hqa⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp (hV a ha hqa)).1
  · unfold S
    rw [Finset.card_biUnion hdisj]
    calc
      _ = ∑ _a ∈ A, u := Finset.sum_congr rfl hsize
      _ = u * A.card := by simp [Nat.mul_comm]
  · intro j hj a _
    have he : ((S ∩ I j).filter (fun q => q % M = a)) =
        (S.filter (fun q => q % M = a)) ∩ I j := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_inter]
      tauto
    rw [he,hfiber]
    split
    · next ha => exact hcap a ha j hj
    · simp
  · intro a _
    rw [hfiber]
    split
    · next ha => exact hsize a ha
    · simp

theorem match_down {M : ℕ} {S T : Finset ℕ} (hM : 0 < M)
    (hmatch : ∀ a < M, (S.filter (fun q => q % M = a)).card =
      (T.filter (fun q => q % M = a)).card)
    {m : ℕ} (hm : m ∣ M) (a : ℕ) (ha : a < m) :
    (S.filter (fun q => q % m = a)).card = (T.filter (fun q => q % m = a)).card := by
  have decomp (U : Finset ℕ) (b : ℕ) :
      (U.filter (fun q => q % m = b)).card =
      ∑ i ∈ (Finset.range M).filter (fun i => i % m = b),
        (U.filter (fun q => q % M = i)).card := by
    let idx := (Finset.range M).filter (fun i => i % m = b)
    let f := fun i => U.filter (fun q => q % M = i)
    have hdisj : Set.PairwiseDisjoint (idx : Set ℕ) f := by
      intro i _ j _ hne
      exact Finset.disjoint_left.mpr fun _ hi hj =>
        hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    have he : U.filter (fun q => q % m = b) = idx.biUnion f := by
      ext q
      simp only [idx, f, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hq,hb⟩
        exact ⟨q % M,⟨Nat.mod_lt q hM,(Nat.mod_mod_of_dvd q hm).trans hb⟩,hq,rfl⟩
      · rintro ⟨i,⟨_,hi⟩,hq,hqi⟩
        exact ⟨hq,by rw [← Nat.mod_mod_of_dvd q hm,hqi,hi]⟩
    rw [he,Finset.card_biUnion hdisj]
  have h : (S.filter (fun q => q % m = a % m)).card =
      (T.filter (fun q => q % m = a % m)).card := by
    rw [decomp, decomp]
    exact Finset.sum_congr rfl fun i hi => hmatch i
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  simpa only [Nat.mod_eq_of_lt ha] using h

end Nz01Proof
