import Conjectures.EdgePublic.TothMarkedLongGaps.ResidualRank
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorBase
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset SymSplitMergeArcs

private lemma scaleK {k : ℕ} (π : Perm (Fin k)) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    descRank ((cyclesOf π).val.map (fun C => a * ((C.card:ℝ) / k))) i = a * ranksK k π i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h : cyclesOf π = ∅ := by simp [cyclesOf]
    simp [h,ranksK,descRank]
  let m := (cyclesOf π).val.map (fun C => (C.card:ℝ) / k)
  let f (x : ℝ) := a * x
  rw [ranksK_eq_descRank_cyclesOf hk]
  have he : m.map f = (cyclesOf π).val.map (fun C => a * ((C.card:ℝ) / k)) := by
    rw [show m = _ from rfl, Multiset.map_map]
    rfl
  rw [← he]
  change descRank (m.map f) i = a * descRank m i
  rcases ha.eq_or_lt with ha | ha
  · have hz : ∀ t ∈ m.map f, t = 0 := by
      intro t ht
      rcases Multiset.mem_map.mp ht with ⟨_,_,rfl⟩
      simp [f,← ha]
    rw [← ha,zero_mul]
    unfold descRank
    by_cases hi : i < ((m.map f).sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hz _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    rw [List.getD_eq_default _ _ (not_lt.mp hi)]
  have hmono : StrictMono f := fun _ _ h => mul_lt_mul_of_pos_left h ha
  unfold descRank
  rw [← Multiset.map_sort f m (· ≥ ·) (· ≥ ·) (fun _ _ _ _ => hmono.le_iff_le.symm)]
  have h := List.getD_map (m.sort (· ≥ ·)) 0 (n := i) f
  rw [show f 0 = 0 by simp [f]] at h
  exact h

theorem residualBound {d l r n : ℕ} (root : Fin r → X d l) (σ : Perm (X d l))
    (ρ : Perm (Fin n)) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (φ : Finset (Fin n) → Finset (X d l)) (hinj : Function.Injective φ)
    (hmem : ∀ C ∈ cyclesOf ρ, φ C ∈ freeCycles root σ)
    (hmass : ∀ C ∈ cyclesOf ρ, ((φ C).card:ℝ) / V d l = ∑ i ∈ C,v i)
    {M : ℝ} (hM : 0 ≤ M)
    (hsm : ∀ C ∈ freeCycles root σ, C ∉ (cyclesOf ρ).image φ → (C.card:ℝ) / V d l ≤ M)
    (j : ℕ) : |residual root σ j - (∑ i, v i) * ranksK n ρ j| ≤ M + dev n ρ v := by
  let s := (cyclesOf ρ).image φ
  let t := freeCycles root σ
  let z (C : Finset (X d l)) := (C.card:ℝ) / V d l
  have hst : s ⊆ t := by
    intro D hD
    rcases mem_image.mp hD with ⟨C,hC,rfl⟩
    exact hmem C hC
  have hA : ∀ x ∈ s.val.map z, 0 ≤ x := by
    intro x hx
    obtain ⟨D,_,rfl⟩ := Multiset.mem_map.mp hx
    dsimp only [z]
    positivity
  have hB : ∀ x ∈ (t \ s).val.map z, 0 ≤ x ∧ x ≤ M := by
    intro x hx
    obtain ⟨D,hD,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hD,hDs⟩ := mem_sdiff.mp hD
    exact ⟨by dsimp only [z];positivity,hsm D hD hDs⟩
  have h := descRank_add_bounded hA (fun x hx => (hB x hx).1) hM
    (fun x hx => (hB x hx).2) j
  have he : s.val.map z + (t \ s).val.map z = freeSizes root σ := by
    rw [← Multiset.map_add, Finset.sdiff_val, add_tsub_cancel_of_le (Finset.val_le_iff.mpr hst)]
    rfl
  rw [he, ← residualRank] at h
  have ha : 0 ≤ ∑ i, v i := sum_nonneg fun _ _ => hv _
  have he' : 0 ≤ dev n ρ v := by
    unfold dev
    split
    · rename_i hn
      exact le_trans (abs_nonneg _) (Finset.le_sup'
        (fun x => |(∑ y ∈ orbitOf ρ x, v y) - (lenK n ρ x : ℝ) * ((∑ j, v j) / (n : ℝ))|)
        (mem_univ (⟨0,hn⟩ : Fin n)))
    exact le_rfl
  have herr : |descRank (s.val.map z) j - (∑ i, v i) * ranksK n ρ j| ≤ dev n ρ v := by
    rw [← scaleK ρ _ ha,show s = _ from rfl, image_val_of_injOn hinj.injOn, Multiset.map_map]
    refine descRank_abs_sub_le _ (fun C _ => by dsimp [z]; positivity)
      (fun C _ => by positivity) he' ?_ j
    intro C hC
    obtain ⟨x,_,rfl⟩ := mem_image.mp hC
    rw [Function.comp_apply, show z (φ (orbitOf ρ x)) = _ from hmass _ hC, card_orbitOf]
    have hn : 1 ≤ n := (Nat.zero_le x.val).trans_lt x.isLt
    unfold dev
    rw [dite_eq_left hn,mul_div_assoc' (∑ i,v i)]
    convert le_sup' (s := (univ : Finset (Fin n))) (f:= fun x =>
      |(∑ y ∈ orbitOf ρ x, v y) - (lenK n ρ x : ℝ) * ((∑ j, v j) / (n : ℝ))|)
      (mem_univ x) using 1
    congr 2
    ring
  rw [abs_le] at herr ⊢
  constructor <;> linarith [h.1,h.2]

end
end Mark783
