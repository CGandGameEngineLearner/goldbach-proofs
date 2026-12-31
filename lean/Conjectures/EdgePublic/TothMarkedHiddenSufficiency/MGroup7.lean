import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup1
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup2
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup6
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup3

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

variable {d l r m k : ℕ}

variable {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
  {hT : Function.Injective T} {cut : ℕ} {a b : Fin m → Fin r}

lemma color_total {ι : Type} [Fintype ι] (c : ι → Fin (m+1)) (w : ι → ℝ)
    (o : BOrd c) (j : Fin m) :
    ∑ i : Fin (BLen c j), w (o j i).val = bucket w c j.castSucc := by
  change (∑ i : Fin (BLen c j), (fun x : A c j.castSucc => w x.val) (o j i)) = _
  rw [Equiv.sum_comp (o j) (fun x : A c j.castSucc => w x.val), bucket]
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

lemma gap_error (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    {i j : Fin k} {s t : ℕ} (hs : s ≤ inLen σ T hT i) (ht : t ≤ inLen σ T hT j)
    {n : ℕ} (A : Fin n → Fin k) :
    |((s + (∑ u, inLen σ T hT (A u)) + t : ℕ) : ℝ) / V d l -
      (∑ u, segWeight σ T hT (A u))| ≤
      2 * Real.sqrt (∑ x : Fin k, (segWeight σ T hT x)^2) := by
  have hs' : (s:ℝ) / V d l ≤ segWeight σ T hT i :=
    div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have ht' : (t:ℝ) / V d l ≤ segWeight σ T hT j :=
    div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have he : ((s + (∑ u, inLen σ T hT (A u)) + t : ℕ) : ℝ) / V d l -
      (∑ u, segWeight σ T hT (A u)) = (s:ℝ) / V d l + (t:ℝ) / V d l := by
    simp only [Nat.cast_add, Nat.cast_sum, add_div, segWeight, Finset.sum_div]
    ring
  rw [he,abs_of_nonneg (by positivity),two_mul]
  exact add_le_add (hs'.trans (seg_sqrt σ T hT i)) (ht'.trans (seg_sqrt σ T hT j))

lemma gaps_aux (h : Safe root cut σ T) (he : event root cut a b σ)
    (start stop : Fin m → Fin k) (hs : Function.Injective start)
    (ht : Function.Injective stop) (hr : Set.range start = Set.range stop)
    (hmark : ∀ j, j ∈ Set.range start ↔ Marked root σ T hT j)
    (hsx : ∀ i, root (a i) ∈ inArc σ T hT (start i))
    (htx : ∀ i, FirstIn root σ T hT (stop i) (b i))
    (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c)))
    (i : Fin m) :
    let π := encode start stop hs ht hr c γ o ρ
    let σ' := rejoin σ T hT π
    let w := fun x : U start => segWeight σ T hT x.val
    ends root σ' (a i) (b (γ i)) ∧
      |(gap root σ' (a i) : ℝ) / V d l - bucket w c i.castSucc| ≤
        2 * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) := by
  intro π σ' w
  let P (j : Fin (BLen c i)) := (o i j).val.val
  have hP (j : Fin (BLen c i)) : ¬ Marked root σ T hT (P j) :=
    fun hm => (o i j).val.property ((hmark _).mpr hm)
  have hi : cut < gap root σ (a i) := (he.1 _).mpr ⟨i,rfl⟩
  obtain ⟨s,hsi,hs'⟩ := clear_first h hi (hsx i) π
  have hv := clear_chain (π:=π) P (start i)
    (encode_in start stop hs ht hr c γ o ρ i) hP
  have hh : π ((π : Fin k → Fin k)^[BLen c i] (start i)) = stop (γ i) := by
    have hz := encode_hit start stop hs ht hr c γ o ρ i
    rw [Function.iterate_succ_apply'] at hz
    exact hz
  have hf : FirstIn root σ T hT (π ((π : Fin k → Fin k)^[BLen c i] (start i))) (b (γ i)) := by
    rw [hh]
    exact htx _
  obtain ⟨t,hti,hgap,hends⟩ := clear_last (hs'.comp hv) hf
  rw [hh] at hti
  refine ⟨hends,?_⟩
  change |(gap root (rejoin σ T hT π) (a i) : ℝ) / V d l - bucket w c i.castSucc| ≤ _
  rw [hgap, ← color_total c w o i]
  exact gap_error σ T hT hsi hti P

lemma match_ends (hroot : Function.Injective root) (hb : Function.Injective b)
    (γ : Perm (Fin m)) (h : ∀ i, ends root σ (a i) (b (γ i))) (τ : Perm (Fin m)) :
    (∀ i, ends root σ (a i) (b (τ i))) ↔ γ = τ := by
  constructor
  · intro hw
    apply Equiv.ext
    intro i
    exact hb (hroot ((h i).symm.trans (hw i)))
  · rintro rfl
    exact h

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

variable {d l r m k : ℕ}

theorem geom {root : Fin r → X d l} (hroot : Function.Injective root)
    {a b : Fin m → Fin r} (ha : Function.Injective a) (hb : Function.Injective b)
    {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l} (hT : Function.Injective T)
    (h : Safe root cut σ T) (he : event root cut a b σ) :
    ∃ (start stop : Fin m → Fin k) (hs : Function.Injective start) (ht : Function.Injective stop)
      (hr : Set.range start = Set.range stop),
      ∀ (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c))),
      let π := encode start stop hs ht hr c γ o ρ
      let σ' := σ * liftPerm T hT ((segPerm σ T hT)⁻¹ * π)
      let w := fun x : U start => segWeight σ T hT x.val
      let v := fun i => w (tailEq c i).val
      (∀ τ : Perm (Fin m), (∀ i, ends root σ' (a i) (b (τ i))) ↔ γ = τ) ∧
      (∀ i, |(gap root σ' (a i) : ℝ) / V d l - bucket w c i.castSucc| ≤
        2 * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2)) ∧
      (∀ j, |residual root σ' j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
        maxUncut σ T + dev (N c) ρ v) := by
  obtain ⟨start,stop,hs,ht,hr,hmark,hsx,htx⟩ := ports hroot ha hT h he
  refine ⟨start,stop,hs,ht,hr,?_⟩
  intro c γ o ρ π σ' w v
  have H := gaps_aux h he start stop hs ht hr hmark hsx htx c γ o ρ
  exact ⟨match_ends hroot hb γ (fun i => (H i).1),fun i => (H i).2,
    residualGeom hT start stop hs ht hr hmark c γ o ρ⟩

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

variable {d l r m k : ℕ}

lemma cut_le_one (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    cutMass σ T hT ≤ 1 := by
  have disj : Set.PairwiseDisjoint (univ : Finset (Fin k)) (inArc σ T hT) :=
    fun _ _ _ _ hne => inArc_disjoint σ T hT hne
  have hc : ∑ j, inLen σ T hT j ≤ V d l := by
    calc
      _ = (univ.biUnion (inArc σ T hT)).card := by
        rw [card_biUnion disj]
        exact sum_congr rfl fun _ _ => (card_inArc _ _ _ _).symm
      _ ≤ Fintype.card (X d l) := card_le_univ _
      _ = _ := card_X d l
  unfold cutMass segWeight
  rw [← sum_div, div_le_one (Nat.cast_pos.mpr (V_pos d l))]
  exact_mod_cast hc

lemma weight_data (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    {start : Fin m → Fin k} (_hs : Function.Injective start) (η : ℝ) :
    let w := fun x : U start => segWeight σ T hT x.val
    let S := Real.sqrt (∑ i, (segWeight σ T hT i)^2)
    (∀ x, 0 ≤ w x) ∧ (∑ i, w i ≤ 1) ∧
    |(∑ i, w i)-η| ≤ (m:ℝ)*S + |cutMass σ T hT - η| ∧
    Real.sqrt (∑ i, w i ^ 2) ≤ S := by
  intro w S
  let A := univ.filter (fun i => i ∉ Set.range start)
  let B := univ \ A
  have split (f : Fin k → ℝ) :
      (∑ j : U start, f j.val) + (∑ j ∈ B, f j) = ∑ j, f j := by
    unfold B
    have ha : (∑ j : U start, f j.val) = ∑ j ∈ A, f j :=
      (sum_subtype _ (by simp [A]) f).symm
    rw [ha,add_comm,sum_sdiff (subset_univ A)]
  have hb : B.card ≤ m := by
    have he : B = univ.image start := by
      ext j
      simp [B,A]
    rw [he]
    exact card_image_le.trans_eq (by simp)
  have hnn (i : Fin k) : 0 ≤ segWeight σ T hT i := by unfold segWeight; positivity
  have hb0 : 0 ≤ ∑ j ∈ B, segWeight σ T hT j := sum_nonneg fun i _ => hnn i
  have hb1 : ∑ j ∈ B, segWeight σ T hT j ≤ (m:ℝ)*S := by
    calc
      _ ≤ ∑ _ ∈ B, S := sum_le_sum fun j _ => seg_sqrt σ T hT j
      _ = (B.card:ℝ)*S := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (Real.sqrt_nonneg _)
  have hp : (∑ j, w j) + (∑ j ∈ B, segWeight σ T hT j) = cutMass σ T hT :=
    split (segWeight σ T hT)
  refine ⟨fun x => hnn x.val, by linarith only [hb0,hp,cut_le_one σ T hT], ?_, ?_⟩
  · refine (abs_sub_le _ (cutMass σ T hT) _).trans (add_le_add_left ?_ _)
    rw [← hp, sub_add_cancel_left, abs_neg, abs_of_nonneg hb0]
    exact hb1
  · exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right
      (sum_nonneg (s:=B) (f:= fun i => (segWeight σ T hT i)^2) (fun _ _ => sq_nonneg _))).trans_eq
      (split (fun i => (segWeight σ T hT i)^2)))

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

variable {d l r m k : ℕ}

def branchPay {root : Fin r → X d l}
    {a b : Fin m → Fin r} (τ : Perm (Fin m))
    (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ)
    (σ : Perm (X d l)) :=
  if ∀ i, ends root σ (a i) (b (τ i)) then
    f (fun i => (gap root σ (a i):ℝ)/V d l) (residual root σ) else 0

lemma encoded_err {root : Fin r → X d l} {a b : Fin m → Fin r}
    {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l} (hT : Function.Injective T)
    (h : Safe root cut σ T) (he : event root cut a b σ) (τ : Perm (Fin m))
    (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (ideal : ℝ)
    (start stop : Fin m → Fin k) (hs : Function.Injective start) (ht : Function.Injective stop)
    (hr : Set.range start = Set.range stop)
    (hcard : Fintype.card (BData (U start) m) = (m + Fintype.card (U start)).factorial)
    (hh : ∀ (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c))),
      let π := encode start stop hs ht hr c γ o ρ
      let σ' := rejoin σ T hT π
      (∀ i, ends root σ' (a i) (b (τ i))) ↔ γ = τ) :
    unifK k (fun π => err root cut a b τ f ideal (σ * liftPerm T hT π)) =
    (1 / ((m + Fintype.card (U start)).factorial:ℝ)) *
      (∑ c : U start → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Perm (Fin (N c)),
        let σ' := rejoin σ T hT (encode start stop hs ht hr c τ o ρ)
        f (fun i => (gap root σ' (a i):ℝ)/V d l) (residual root σ')) - ideal := by
  let A (π : Perm (Fin k)) := branchPay (root:=root) (a:=a) (b:=b) τ f (rejoin σ T hT π)
  have eq : unifK k (fun π => err root cut a b τ f ideal (σ * liftPerm T hT π)) =
      unifK k A - ideal := by
    rw [← unifK_mul_left k (segPerm σ T hT)⁻¹]
    have hpt (π : Perm (Fin k)) :
        err root cut a b τ f ideal (rejoin σ T hT π) = A π - ideal := by
      unfold err
      exact ite_eq_left ((safe_event hT h a b ((segPerm σ T hT)⁻¹ * π)).mpr he)
    change unifK k (fun π => err root cut a b τ f ideal (rejoin σ T hT π)) = _
    simp_rw [hpt]
    rw [unifK_sub, unifK_const]
  rw [eq,unif_encode start stop hs ht hr hcard A]
  apply congrArg (fun z : ℝ => 1 / ((m+Fintype.card (U start)).factorial:ℝ) * z - ideal)
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single τ]
  · apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    intro ρ _
    exact ite_eq_left ((hh c τ o ρ).mpr rfl)
  · intro γ _ hγ
    apply sum_eq_zero
    intro o _
    apply sum_eq_zero
    intro ρ _
    exact ite_eq_right (fun hx => hγ ((hh c γ o ρ).mp hx))
  · simp

end
end Mark783
