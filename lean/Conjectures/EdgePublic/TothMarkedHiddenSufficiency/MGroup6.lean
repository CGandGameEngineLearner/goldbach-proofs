import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup2

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Equiv CyclicFourierFejer

def arcImg {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (C : Finset (Fin k)) := C.biUnion (inArc σ T hT)

lemma endpoint_in {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (i : Fin k) : T i ∈ inArc σ T hT i :=
  mem_image.mpr ⟨_,mem_Icc.mpr ⟨inLen_pos σ T hT i,le_rfl⟩,iterate_inLen_eq σ T hT i⟩

lemma arcImg_injective {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) : Function.Injective (arcImg σ T hT) := by
  have h (C : Finset (Fin k)) (i : Fin k) : T i ∈ arcImg σ T hT C ↔ i ∈ C := by
    constructor
    · intro h
      obtain ⟨j,hj,hij⟩ := mem_biUnion.mp h
      have he : i = j := by
        by_contra hn
        exact disjoint_left.mp (inArc_disjoint σ T hT hn) (endpoint_in σ T hT i) hij
      exact he.symm ▸ hj
    exact fun hi => mem_biUnion.mpr ⟨i,hi,endpoint_in σ T hT i⟩
  intro C D he
  ext i
  rw [← h C i, he, h D i]

lemma arcImg_mass {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (C : Finset (Fin k)) :
    ((arcImg σ T hT C).card:ℝ) / V d l = ∑ i ∈ C, segWeight σ T hT i := by
  have hd : Set.PairwiseDisjoint (C:Set (Fin k)) (inArc σ T hT) :=
    fun _ _ _ _ h => inArc_disjoint σ T hT h
  unfold arcImg segWeight
  rw [card_biUnion hd, Nat.cast_sum, sum_div]
  simp_rw [card_inArc]

lemma arcImg_mem {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (τ : Perm (Fin k)) (C : Finset (Fin k))
    (hC : C ∈ cyclesOf (segPerm σ T hT * τ)) :
    arcImg σ T hT C ∈ cyclesOfX (σ * liftPerm T hT τ) := by
  let ρ := σ * liftPerm T hT τ
  let π := segPerm σ T hT * τ
  let pt (i : Fin k) (n : ℕ) := (σ : X d l → X d l)^[n] (T ((segPerm σ T hT)⁻¹ i))
  have hstep (i : Fin k) (n : ℕ) (hn : 1 ≤ n) (hle : n < inLen σ T hT i) :
      ρ (pt i n) = pt i (n+1) := by
    have hnT (j : Fin k) : T j ≠ pt i n :=
      ((outLen_spec σ T _).2.2.2 n hn hle j).symm
    change σ (liftPerm T hT τ (pt i n)) = _
    rw [liftPerm_apply_not_mem hT τ hnT]
    exact (Function.iterate_succ_apply' _ n _).symm
  have hinv (i : Fin k) : (segPerm σ T hT)⁻¹ (π i) = τ i := by
    simp [π]
  have hfst (i : Fin k) : ρ (T i) = pt (π i) 1 := by
    change σ (liftPerm T hT τ (T i)) = σ (T _)
    rw [liftPerm_apply_mem, hinv]
  have hit (i : Fin k) (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ inLen σ T hT (π i)) :
      (ρ : X d l → X d l)^[n] (T i) = pt (π i) n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact hfst i
      rw [ih h (by omega),hstep _ _ h (by omega)]
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  refine mem_image.mpr ⟨T x, mem_univ _, ?_⟩
  have hTcycle (i : Fin k) (hi : i ∈ orbitOf π x) : T i ∈ cycleFinset ρ (T x) := by
    obtain ⟨n,rfl⟩ := sameCycle_iff_exists_nat_iterate.mp (mem_orbitOf.mp hi)
    clear hi
    induction n with
    | zero => exact self_mem_cycleFinset _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let j := (π : Fin k → Fin k)^[n] x
      rw [← cycleFinset_eq_of_mem ih, mem_cycleFinset_iff_exists_iterate]
      refine ⟨inLen σ T hT (π j),?_⟩
      exact (hit j _ (inLen_pos σ T hT _) le_rfl).trans (iterate_inLen_eq σ T hT _)
  change cycleFinset ρ (T x) = arcImg σ T hT (orbitOf π x)
  ext v
  constructor
  · intro hv
    obtain ⟨m,rfl⟩ := (mem_cycleFinset_iff_exists_iterate _ _ _).mp hv
    clear hv
    induction m with
    | zero => exact mem_biUnion.mpr ⟨x,self_mem_orbitOf π x,endpoint_in σ T hT x⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨j,hj,hv⟩ := mem_biUnion.mp ih
      obtain ⟨n,hn,he⟩ := mem_image.mp hv
      obtain ⟨hn0,hn1⟩ := mem_Icc.mp hn
      change pt j n = _ at he
      rw [← he]
      rcases hn1.eq_or_lt with h | h
      · have hπ : π j ∈ orbitOf π x := by
          apply mem_orbitOf.mpr
          refine (mem_orbitOf.mp hj).trans (sameCycle_iff_exists_nat_iterate.mpr ⟨1,rfl⟩)
        rw [h, show pt j _ = T j from iterate_inLen_eq σ T hT j, hfst]
        exact mem_biUnion.mpr ⟨π j,hπ,mem_image.mpr
          ⟨1,mem_Icc.mpr ⟨le_rfl,inLen_pos σ T hT _⟩,rfl⟩⟩
      rw [hstep j n hn0 h]
      exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨n+1,mem_Icc.mpr ⟨by omega,h⟩,rfl⟩⟩
  intro hv
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  obtain ⟨hn0,hn1⟩ := mem_Icc.mp hn
  let i := π⁻¹ j
  have he : π i = j := π.apply_symm_apply j
  have hi : i ∈ orbitOf π x := by
    apply mem_orbitOf.mpr
    refine (mem_orbitOf.mp hj).trans (Equiv.Perm.SameCycle.symm ?_)
    exact sameCycle_iff_exists_nat_iterate.mpr ⟨1,he⟩
  rw [← cycleFinset_eq_of_mem (hTcycle i hi), mem_cycleFinset_iff_exists_iterate]
  exact ⟨n,by simpa only [he] using hit i n hn0 (by rw [he];exact hn1)⟩

end
end Mark783

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset SymSplitMergeArcs CyclicFourierFejer

variable {d l r : ℕ}

def freeCycles (root : Fin r → X d l) (σ : Perm (X d l)) :=
  (cyclesOfX σ).filter (fun C => ∀ j, root j ∉ C)

private lemma root_avoid (root : Fin r → X d l) (σ : Perm (X d l)) (x : X d l) :
    (∀ j : Fin r, ∀ u : Fin (V d l), d0 σ x u.val ≠ root j) ↔
      ∀ j, root j ∉ cycleFinset σ x := by
  constructor
  · intro h j hj
    obtain ⟨i,hi,he⟩ := mem_image.mp hj
    have hle : cycleLen σ x ≤ V d l := by
      rw [← card_cycleFinset, card_cycleFinset_eq_len]
      exact len_le_V d l σ x
    exact h j ⟨i,(mem_range.mp hi).trans_le hle⟩ he
  · intro h j i hi
    exact h j ((mem_cycleFinset_iff_exists_iterate σ x (root j)).mpr ⟨i.val,hi⟩)

private lemma freeAbove (root : Fin r → X d l) (σ : Perm (X d l)) (j : ℕ) :
    (∑ x : X d l, if j ≤ len d l σ x ∧
      (∀ i : Fin r, ∀ u : Fin (V d l), d0 σ x u.val ≠ root i)
      then (1:ℝ)/len d l σ x else 0) =
    (((freeCycles root σ).filter (fun C => j ≤ C.card)).card:ℝ) := by
  have hall : (cyclesOfX σ).biUnion id = univ := by
    ext x
    simp only [mem_univ, mem_biUnion, id_eq, iff_true]
    exact ⟨cycleFinset σ x, mem_image.mpr ⟨x, mem_univ _, rfl⟩, self_mem_cycleFinset σ x⟩
  have hd : Set.PairwiseDisjoint (cyclesOfX σ : Set (Finset (X d l))) id :=
    fun _ h _ h' hne => cycleFinset_disjoint_of_ne h h' hne
  conv_lhs => rw [← hall, sum_biUnion hd]
  rw [freeCycles, filter_filter, ← sum_boole]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  let C := cycleFinset σ x
  let p := (∀ i : Fin r, root i ∉ C) ∧ j ≤ C.card
  have hs (y : X d l) (hy : y ∈ C) :
      (if j ≤ len d l σ y ∧ (∀ i : Fin r, ∀ u : Fin (V d l), d0 σ y u.val ≠ root i)
       then (1:ℝ) / len d l σ y else 0) = if p then (1:ℝ)/C.card else 0 := by
    dsimp only [p,C]
    simp only [root_avoid, ← card_cycleFinset_eq_len,
      SegmentSwapRanks.cycleFinset_eq_of_mem hy, and_comm]
  have hpos : (0:ℝ) < C.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,self_mem_cycleFinset σ x⟩)
  rw [id_eq, sum_congr rfl hs,sum_const,nsmul_eq_mul]
  change _ = if p then 1 else 0
  split <;> simp [hpos.ne']

def freeSizes (root : Fin r → X d l) (σ : Perm (X d l)) : Multiset ℝ :=
  (freeCycles root σ).val.map (fun C => (C.card:ℝ) / V d l)

theorem freeSizesNN (root : Fin r → X d l) (σ : Perm (X d l)) :
    ∀ x ∈ freeSizes root σ, 0 ≤ x := by
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨C, _, rfl⟩
  positivity

-- Threshold argument adapted to the residual cycle filter.
theorem residualRank (root : Fin r → X d l) (σ : Perm (X d l)) (i : ℕ) :
    residual root σ i = descRank (freeSizes root σ) i := by
  let m := freeSizes root σ
  have hv : (0:ℝ) < V d l := Nat.cast_pos.mpr (V_pos d l)
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, n ≤ V d l ∧ descRank m i = (n:ℝ) / V d l := by
    unfold descRank
    by_cases hi : i < (m.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ _ hi]
      obtain ⟨C, _, he⟩ := Multiset.mem_map.mp
        ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
      exact ⟨C.card, (card_le_univ C).trans (card_X d l).le, he.symm⟩
    rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact ⟨0, Nat.zero_le _, by simp⟩
  unfold residual
  dsimp only
  simp_rw [freeAbove]
  have hiff (j : ℕ) (hj : 1 ≤ j) : (i:ℝ) < (((freeCycles root σ).filter (fun C => j ≤ C.card)).card:ℝ) ↔ j ≤ n := by
    have hcard : ((freeCycles root σ).filter (fun C => j ≤ C.card)).card =
        (m.filter (fun x => (j:ℝ) / V d l ≤ x)).card := by
      simp only [m, freeSizes, Multiset.filter_map, Multiset.card_map]
      have he : (freeCycles root σ).filter (fun C => j ≤ C.card) =
          (freeCycles root σ).filter (fun C => (j:ℝ) / V d l ≤ (C.card:ℝ) / V d l) := by
        ext C
        simp only [mem_filter, div_le_div_iff_of_pos_right hv, Nat.cast_le]
      rw [he]
      rfl
    rw [Nat.cast_lt, hcard,
      ← descRank_ge_iff (freeSizesNN root σ) (div_pos (Nat.cast_pos.mpr hj) hv) i, hn',
      div_le_div_iff_of_pos_right hv, Nat.cast_le]
  simp only [Nat.cast_lt] at hiff
  change _ = descRank m i
  rw [hn']
  congr 1
  norm_cast
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact Nat.zero_le n
    exact (hiff j h).mp (mem_filter.mp hj).2
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact Nat.zero_le _
  exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), (hiff n h).mpr le_rfl⟩)


end
end Mark783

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

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

private lemma uncut_bound {d l k : ℕ} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (τ : Perm (Fin k)) (x : X d l)
    (h : ∀ j, T j ∉ cycleFinset σ x) :
    ((cycleFinset (σ * liftPerm T hT τ) x).card:ℝ) / V d l ≤ maxUncut σ T := by
  have he (n : ℕ) : ((σ * liftPerm T hT τ : Perm (X d l)) : X d l → X d l)^[n] x =
      (σ : X d l → X d l)^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      have hnT (j : Fin k) : T j ≠ (σ : X d l → X d l)^[n] x :=
        fun hj => h j ((mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨n,hj.symm⟩)
      change σ (liftPerm T hT τ _) = _
      rw [liftPerm_apply_not_mem hT τ hnT]
  have hc : cycleFinset (σ * liftPerm T hT τ) x = cycleFinset σ x := by
    ext y
    simp only [mem_cycleFinset_iff_exists_iterate,he]
  rw [hc,card_cycleFinset_eq_len]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact Finset.le_sup (f:=fun v => len d l σ v) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem residualGeom {d l r m k : ℕ} {root : Fin r → X d l}
    {σ : Perm (X d l)} {T : Fin k → X d l} (hT : Function.Injective T)
    (start stop : Fin m → Fin k) (hs : Function.Injective start)
    (ht : Function.Injective stop) (hr : Set.range start = Set.range stop)
    (hmark : ∀ j, j ∈ Set.range start ↔ ∃ i, root i ∈ inArc σ T hT j)
    (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c))) :
    let π := encode start stop hs ht hr c γ o ρ
    let σ' := σ * liftPerm T hT ((segPerm σ T hT)⁻¹ * π)
    let w := fun x : U start => segWeight σ T hT x.val
    let v := fun i => w (tailEq c i).val
    ∀ j, |residual root σ' j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
      maxUncut σ T + dev (N c) ρ v := by
  intro π σ' w v j
  let τ := (segPerm σ T hT)⁻¹ * π
  have hπ : segPerm σ T hT * τ = π := by simp [τ]
  let φ (C : Finset (Fin (N c))) := arcImg σ T hT (C.image (tailMap c))
  have hφ : Function.Injective φ :=
    (arcImg_injective σ T hT).comp (image_injective (tailMap_inj c))
  have hfull (x : Fin k) : arcImg σ T hT (orbitOf π x) ∈ cyclesOfX σ' := by
    refine arcImg_mem σ T hT τ _ ?_
    rw [hπ]
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have hfree (C) (hC : C ∈ cyclesOf ρ) : φ C ∈ freeCycles root σ' := by
    refine mem_filter.mpr ⟨?_,?_⟩
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hC
      unfold φ
      rw [← orbit_tail start stop hs ht hr c γ o ρ]
      exact hfull _
    intro i hi
    obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact (tailEq c x).val.property ((hmark _).mpr ⟨i,hi⟩)
  have hm (C) (_ : C ∈ cyclesOf ρ) : ((φ C).card:ℝ) / V d l = ∑ i ∈ C,v i := by
    unfold φ
    rw [arcImg_mass, sum_image (tailMap_inj c).injOn]
    rfl
  have hv (i : Fin (N c)) : 0 ≤ v i := by dsimp only [v,w,segWeight]; positivity
  have hleft (D : Finset (X d l)) (hD : D ∈ freeCycles root σ')
      (hs' : D ∉ (cyclesOf ρ).image φ) : (D.card:ℝ) / V d l ≤ maxUncut σ T := by
    obtain ⟨hX,hR⟩ := mem_filter.mp hD
    obtain ⟨x,_,rfl⟩ := mem_image.mp hX
    refine uncut_bound σ T hT τ x ?_
    intro y hy
    have hu : x ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
      rw [biUnion_inArc_eq σ T hT]
      exact mem_filter.mpr ⟨mem_univ _,y,hy⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    have he : cycleFinset σ' x = arcImg σ T hT (orbitOf π i) := by
      by_contra hne
      exact disjoint_left.mp (cycleFinset_disjoint_of_ne hX (hfull i) hne)
        (self_mem_cycleFinset σ' x) (mem_biUnion.mpr ⟨i,self_mem_orbitOf π i,hi⟩)
    have hno (m' : Fin m) : start m' ∉ orbitOf π i := by
      intro ha
      obtain ⟨b,hb⟩ := (hmark _).mp (Set.mem_range_self m')
      apply hR b
      rw [he]
      exact mem_biUnion.mpr ⟨_,ha,hb⟩
    obtain ⟨i',hi'⟩ := free_orbit_tail start stop hs ht hr c γ o ρ i hno
    apply hs'
    refine mem_image.mpr ⟨orbitOf ρ i',mem_image.mpr ⟨i',mem_univ _,rfl⟩,?_⟩
    rw [he,← hi']
    unfold φ
    rw [← orbit_tail start stop hs ht hr c γ o ρ]
  rw [← tailSum c w]
  exact residualBound root σ' ρ v hv φ hφ hfree hm (by unfold maxUncut; positivity) hleft j

end
end Mark783
