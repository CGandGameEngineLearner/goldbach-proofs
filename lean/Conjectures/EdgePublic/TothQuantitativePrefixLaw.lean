import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling
import Conjectures.EdgePublic.TothParameterContinuityModuli

/- The finite switching estimates below extend the published Apache-2.0
   TothEarlyWindowSharpCovariance files (WindowCouplingQ31, SegmentSwapRanks
   and BallDecouplingQ31) from two observations to a weighted product.
   For the infinite lattice comparison we use UshaPair.late_pair,
   UshaPair.late_same and UshaNear.oneRound, public auxiliary lemmas in
   Conjectures.EdgePublic.TothParameterContinuityModuli.
   Here the full mask and the same conjugating permutation are kept at all times. -/

namespace Usha411

open Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel PoissonInsertion NearestArcPrep NearestArcTail BoxReconnectQ25 LocalRateAndBoxQ3
open CutSegmentQ26 BallDecouplingQ31 WindowGoodEventQ31 WindowParamsQ31
open SegmentSwapRanks SymRankBasics WindowCouplingQ31
open scoped Classical


lemma geom_mask {I M : Type} [Monoid M] (L : List I) (mask : I → Bool) (f : I → M) :
    (L.map (fun i => if mask i then f i else 1)).prod = ((L.filter mask).map f).prod := by
  induction L with
  | nil => rfl
  | cons a L ih => cases ha : mask a <;> simp [ha,ih]

lemma geom_prefix {d l r k R a_h h : ℕ} (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    (L : List (Fin h)) (hl : L.Nodup) (hlen : L.length ≤ h) (τ : Equiv.Perm (Fin k)) (q : ℕ) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let mask : Fin h → Bool := fun i =>
      decide (isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w))
    |ranks d l ((σ * liftPerm T hT τ) * (L.map (fun i => step d l (e i))).reverse.prod) q -
     ranks d l ((σ * liftPerm T hT τ) * ((L.filter mask).map (fun i => step d l (e i))).prod) q|
      ≤ (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by
  intro σ T hT mask
  have hd := pairSep_imp_disj_ends hR hsep
  let f (i : Fin h) := step d l (e i)
  have rev : (L.map f).reverse.prod = (L.map f).prod := by
    apply (List.reverse_perm _).prod_eq'
    rw [← List.map_reverse,List.pairwise_map]
    apply List.pairwise_of_forall
    intro i j
    by_cases hij : i = j
    · subst j; exact Commute.refl _
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hd i j hij
    exact step_comm_of_disj_ends h₁ h₂ h₃ h₄
  have inj := List.nodup_iff_injective_get.mp hl
  have cut := hgood.2.1
  have orb := hgood.2.2.1
  have heff (i : Fin L.length) (hi : (mask ∘ L.get) i = false) :
      ¬ isEffEdge d l a_h σ (e (L.get i)) := by
    intro he
    have hc : mask (L.get i) = true := decide_eq_true ((hgood.1 _).mp he)
    exact Bool.false_ne_true (hi.symm.trans hc)
  have h₁ := ranks_mul_net_sub_eff_le (a_h := a_h) σ T hT τ (e ∘ L.get)
    (fun i j hij => hd _ _ (inj.ne hij)) (fun i => cut (L.get i))
    (fun i j hij => orb _ _ (inj.ne hij)) (mask ∘ L.get) heff q
  have full : net d l L.length (e ∘ L.get) = (L.map f).prod := by
    change ((List.finRange L.length).map (f ∘ L.get)).prod = _
    rw [← List.map_map,List.map_get_finRange]
  have eff : (((List.finRange L.length).filter (mask ∘ L.get)).map (f ∘ L.get)).prod =
      ((L.filter mask).map f).prod := by
    rw [← List.map_map,← List.filter_map,List.map_get_finRange]
  change |ranks d l (_ * net d l L.length (e ∘ L.get)) q -
      ranks d l (_ * (((List.finRange L.length).filter (mask ∘ L.get)).map (f ∘ L.get)).prod) q| ≤ _ at h₁
  rw [full,eff,← rev] at h₁
  exact h₁.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity)) (by positivity))

lemma geom_segments {d l h k : ℕ} (hk1 : 1 ≤ k) (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T)
    (e : Fin h → E d l) (mask : Fin h → Bool) (p : Fin h → Fin k × Fin k)
    (hmem : ∀ i, mask i = true →
      (e i).1 ∈ inArc σ T hT (p i).1 ∧ edgeEnd2 (e i) ∈ inArc σ T hT (p i).2)
    (hpair : ∀ i j, mask i = true → mask j = true →
      (i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2) ∧ (p i).1 ≠ (p j).2)
    {η : ℝ} (hη : 0 ≤ η) (L : List (Fin h)) (hl : L.Nodup)
    (τ : Equiv.Perm (Fin k)) (q : ℕ) :
    let π := (segPerm σ T hT * τ) *
      (L.map (fun i => if mask i then Equiv.swap (p i).1 (p i).2 else 1)).prod
    |ranks d l ((σ * liftPerm T hT τ) *
      ((L.filter mask).map (fun i => step d l (e i))).prod) q - η * ranksK k π q| ≤
      maxUncut σ T +
      (univ : Finset (Fin k)).sup' ⟨⟨0,hk1⟩,mem_univ _⟩
        (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
          (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|) +
      (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
      |cutMass σ T hT - η| := by
  intro π
  let J := L.filter mask
  let a (s : Fin J.length) := (p (J.get s)).1
  let b (s : Fin J.length) := (p (J.get s)).2
  have inj : Function.Injective J.get := List.nodup_iff_injective_get.mp (hl.filter mask)
  have hj (s : Fin J.length) : mask (J.get s) = true := (List.mem_filter.mp (J.get_mem s)).2
  have ha : Function.Injective a := fun i j hij => by
    by_contra h
    exact ((hpair _ _ (hj i) (hj j)).1 (inj.ne h)).1 hij
  have hb : Function.Injective b := fun i j hij => by
    by_contra h
    exact ((hpair _ _ (hj i) (hj j)).1 (inj.ne h)).2 hij
  have hv := ranks_disjoint_swaps_sub_ranksK_le hk1 σ T hT τ a b
    (fun i => (e (J.get i)).1) (fun i => edgeEnd2 (e (J.get i)))
    ha hb (fun i j => (hpair _ _ (hj i) (hj j)).2)
    (fun i => (hmem _ (hj i)).1) (fun i => (hmem _ (hj i)).2) hη q
  let F (i : Fin h) := segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))
  have hsum : (∑ s, (segWeight σ T hT (a s) + segWeight σ T hT (b s))) ≤ ∑ i, F i := by
    calc
      _ ≤ ∑ s : Fin J.length, F (J.get s) := by
        apply sum_le_sum
        intro i _
        exact add_le_add (segWeight_le_segWeightAt σ T hT (hmem _ (hj i)).1)
          (segWeight_le_segWeightAt σ T hT (hmem _ (hj i)).2)
      _ = ∑ i ∈ univ.image J.get, F i := (sum_image inj.injOn).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => add_nonneg (segWeightAt_nonneg σ T hT _) (segWeightAt_nonneg σ T hT _)
  have real_prod :
      ((List.finRange J.length).map
        (fun i => Equiv.swap (e (J.get i)).1 (edgeEnd2 (e (J.get i))))).prod =
        (J.map (fun i => step d l (e i))).prod := by
    let f (i : Fin h) := step d l (e i)
    change ((List.finRange J.length).map (f ∘ J.get)).prod = _
    rw [← List.map_map,List.map_get_finRange]
  have fin_prod :
      ((List.finRange J.length).map (fun i => Equiv.swap (a i) (b i))).prod =
      (L.map (fun i => if mask i then Equiv.swap (p i).1 (p i).2 else 1)).prod := by
    let f (i : Fin h) := Equiv.swap (p i).1 (p i).2
    change ((List.finRange J.length).map (f ∘ J.get)).prod =
      (L.map (fun i => if mask i then f i else 1)).prod
    rw [← List.map_map,List.map_get_finRange,geom_mask]
  rw [real_prod,fin_prod] at hv
  exact hv.trans (add_le_add (add_le_add le_rfl hsum) le_rfl)

-- Following WindowCouplingPrep, choose the two segment labels of each
-- effective proposal once. Their restrictions work for all prefixes.
lemma prefix_geometry {d l r k R a_h h : ℕ} (hk1 : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    {η : ℝ} (hη : 0 ≤ η) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let mask : Fin h → Bool := fun i =>
      decide (isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w))
    ∃ p : Fin h → Fin k × Fin k,
      (∀ i j, mask i = true → mask j = true →
        (i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2) ∧ (p i).1 ≠ (p j).2) ∧
      ∀ (j : Fin (h+1)) (τ : Equiv.Perm (Fin k)) (q : ℕ),
        let π := (segPerm σ T hT * τ) *
          (((List.finRange h).take j.val).map (fun i => if mask i then Equiv.swap (p i).1 (p i).2 else 1)).prod
        |ranks d l ((σ * liftPerm T hT τ) *
          (((List.finRange h).take j.val).map (fun i => step d l (e i))).reverse.prod) q -
           η * ranksK k π q| ≤
          (h:ℝ) * (a_h:ℝ) / (V d l:ℝ) +
          maxUncut σ T +
          (univ : Finset (Fin k)).sup' ⟨⟨0,hk1⟩,mem_univ _⟩
            (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
              (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|) +
          (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
          |cutMass σ T hT - η| := by
  intro σ T hT mask
  have arcs (i : Fin h) (hi : mask i = true) :=
    hgood.2.2.2.1 i ((hgood.1 i).mpr (of_decide_eq_true hi))
  have sep := hgood.2.2.2.2
  have choosePair (i : Fin h) : ∃ p : Fin k × Fin k, mask i = true →
      (e i).1 ∈ inArc σ T hT p.1 ∧ edgeEnd2 (e i) ∈ inArc σ T hT p.2 := by
    by_cases hi : mask i = true
    · obtain ⟨a,ha⟩ := (arcs i hi).1
      obtain ⟨b,hb⟩ := (arcs i hi).2.1
      exact ⟨(a,b),fun _ => ⟨ha,hb⟩⟩
    · exact ⟨(⟨0,hk1⟩,⟨0,hk1⟩),fun h' => (hi h').elim⟩
  choose p hp using choosePair
  have pair : ∀ i j, mask i = true → mask j = true →
      (i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2) ∧ (p i).1 ≠ (p j).2 := by
    intro i j hi hj
    obtain ⟨ai,bi⟩ := hp i hi
    obtain ⟨aj,bj⟩ := hp j hj
    constructor
    · intro hij
      constructor
      · intro eij
        rw [← eij] at aj
        exact sep i j hij _ ⟨Or.inl ai,Or.inl aj⟩
      · intro eij
        rw [← eij] at bj
        exact sep i j hij _ ⟨Or.inr bi,Or.inr bj⟩
    · intro eij
      rw [← eij] at bj
      by_cases hij : i = j
      · subst j
        exact (arcs i hi).2.2 _ ⟨ai,bj⟩
      · exact sep i j hij _ ⟨Or.inl ai,Or.inr bj⟩
  refine ⟨p,pair,?_⟩
  intro j τ q π
  let L := (List.finRange h).take j.val
  have hl : L.Nodup := (List.nodup_finRange h).sublist (List.take_sublist _ _)
  have hlen : L.length ≤ h := by simp [L]
  have h₁ := geom_prefix hR hsep hgood L hl hlen τ q
  have h₂ := geom_segments hk1 σ T hT e mask p hp pair hη L hl τ q
  have htri := abs_sub_le (ranks d l ((σ * liftPerm T hT τ) *
     (L.map (fun i => step d l (e i))).reverse.prod) q)
     (ranks d l ((σ * liftPerm T hT τ) *
       ((L.filter mask).map (fun i => step d l (e i))).prod) q)
     (η * ranksK k π q)
  refine htri.trans ((add_le_add h₁ h₂).trans_eq ?_)
  simp only [add_assoc]
  rfl

end Usha411

namespace Usha411

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Equiv

lemma chAvg {k : ℕ} {u : Perm (Fin k) → ℝ} {c : ℝ} (h : ∀ π, |u π| ≤ c) :
    |unifK k u| ≤ c :=
  abs_le.mpr ⟨(unifK_const k (-c)).symm.le.trans (unifK_mono fun π => (abs_le.mp (h π)).1),
    (unifK_mono fun π => (abs_le.mp (h π)).2).trans (unifK_const k c).le⟩

lemma chMix {k : ℕ} {l M : ℝ} (h : 0 ≤ l) (h' : l ≤ 1) (hm : 0 ≤ M)
    {u : Perm (Fin k) → ℝ} (hu : ∀ π, |u π| ≤ M) (π : Perm (Fin k)) :
    |(1-l)*u π + l*K_op k u π| ≤ M := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg (sub_nonneg.mpr h')]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hu π) (sub_nonneg.mpr h'))
    (mul_le_mul_of_nonneg_left (K_op_abs_le k u hm hu π) h)).trans_eq (by ring)

noncomputable def chFold {n : ℕ} (k : ℕ) (l e : ℝ)
    (f : Fin (n+1) → (ℕ → ℝ) → ℝ) (L : List (Fin (n+1))) : Perm (Fin k) → ℝ :=
  L.foldr (fun j (u : Perm (Fin k) → ℝ) π =>
    f j (fun i => e * ranksK k π i) * ((1-l)*u π + l*K_op k u π)) (fun _ => 1)

lemma chBnd {k n : ℕ} {l : ℝ} (e : ℝ) (h : 0 ≤ l) (h' : l ≤ 1)
    {f : Fin (n+1) → (ℕ → ℝ) → ℝ} (hf : ∀ j, bl (f j))
    (L : List (Fin (n+1))) (π : Perm (Fin k)) : |chFold k l e f L π| ≤ 1 := by
  induction L generalizing π with
  | nil => exact (abs_one (α := ℝ)).le
  | cons j L ih =>
    change |f j (fun i => e * ranksK k π i) *
      ((1-l)*chFold k l e f L π + l*K_op k (chFold k l e f L) π)| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((hf j).1 _)).trans (chMix h h' zero_le_one ih π)

lemma absFold {k n : ℕ} (_hk : 1 ≤ k) (l e : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (_he : 0 ≤ e) (_he' : e ≤ 1) (f : Fin (n+1) → (ℕ → ℝ) → ℝ)
    (hf : ∀ j, bl (f j)) :
    |unifK k ((List.finRange (n+1)).foldr (fun j (u : Perm (Fin k) → ℝ) π =>
      f j (fun i => e * ranksK k π i) * ((1-l)*u π + l*K_op k u π)) (fun _ => 1))| ≤ 1 :=
  chAvg (chBnd e hl hl' hf (List.finRange (n+1)))

lemma changeFold {k n : ℕ} (_hk : 1 ≤ k) (l₁ l₂ e₁ e₂ : ℝ)
    (hl : 0 ≤ l₁) (hl' : l₁ ≤ 1) (hm : 0 ≤ l₂) (hm' : l₂ ≤ 1)
    (_ha : 0 ≤ e₁) (_ha' : e₁ ≤ 1) (_hb : 0 ≤ e₂) (_hb' : e₂ ≤ 1)
    (f : Fin (n+1) → (ℕ → ℝ) → ℝ) (hf : ∀ j, bl (f j)) :
    |unifK k ((List.finRange (n+1)).foldr (fun j (u : Perm (Fin k) → ℝ) π =>
      f j (fun i => e₁ * ranksK k π i) * ((1-l₁)*u π + l₁*K_op k u π)) (fun _ => 1)) -
     unifK k ((List.finRange (n+1)).foldr (fun j (u : Perm (Fin k) → ℝ) π =>
      f j (fun i => e₂ * ranksK k π i) * ((1-l₂)*u π + l₂*K_op k u π)) (fun _ => 1))| ≤
      (1+(n:ℝ))*(|e₁-e₂|+2*|l₁-l₂|) := by
  let D := |e₁-e₂|+2*|l₁-l₂|
  have hd (L : List (Fin (n+1))) (π : Perm (Fin k)) :
      |chFold k l₁ e₁ f L π - chFold k l₂ e₂ f L π| ≤ (L.length:ℝ) * D := by
    induction L generalizing π with
    | nil => simp [chFold]
    | cons j L ih =>
      let u := chFold k l₁ e₁ f L
      let v := chFold k l₂ e₂ f L
      let X (e : ℝ) := f j (fun i => e * ranksK k π i)
      let A := (1-l₁)*u π+l₁*K_op k u π
      let B := (1-l₂)*v π+l₂*K_op k v π
      have hv : ∀ ρ, |v ρ| ≤ 1 := chBnd e₂ hm hm' hf L
      have b : |B| ≤ 1 := chMix hm hm' zero_le_one hv π
      have hv' : |K_op k v π - v π| ≤ 2 :=
        (abs_sub _ _).trans ((add_le_add (K_op_abs_le k v zero_le_one hv π)
           (hv π)).trans_eq (by norm_num))
      have hp : 0 ≤ (L.length:ℝ) * D := by unfold D; positivity
      have h := chMix hl hl' hp (u := fun ρ => u ρ - v ρ) ih π
      rw [K_op_sub] at h
      have ha : |A - B| ≤ L.length * D + 2 * |l₁-l₂| := by
        rw [show A-B = ((1-l₁)*(u π-v π)+l₁*(K_op k u π-K_op k v π)) +
          (l₁-l₂)*(K_op k v π - v π) by unfold A B; ring]
        refine (abs_add_le _ _).trans (add_le_add h ?_)
        rw [abs_mul,mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left hv' (abs_nonneg _)
      have hx : |X e₁ - X e₂| ≤ |e₁-e₂| := by
        apply (hf j).2
        intro i
        rw [← sub_mul,abs_mul,abs_of_nonneg (ranksK_nonneg k π i)]
        exact mul_le_of_le_one_right (abs_nonneg _) (ranksK_le_one k π i)
      change |X e₁ * A - X e₂ * B| ≤ _
      rw [show X e₁ * A - X e₂ * B = X e₁ * (A-B) + (X e₁-X e₂)*B by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ((hf j).1 _)).trans ha)
        ((mul_le_of_le_one_right (abs_nonneg _) b).trans hx)).trans_eq ?_
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      unfold D
      ring
  rw [← unifK_sub]
  apply chAvg
  intro π
  refine (hd (List.finRange (n+1)) π).trans_eq ?_
  rw [List.length_finRange,Nat.cast_add,Nat.cast_one,add_comm (n:ℝ)]

end Usha411

namespace Usha411
open MeasureTheory RefreshPath
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeArcs
open scoped Classical

-- These ordering and remainder computations are reused from our proof of
-- TothLocalClockIndependence, with a different dependency list.
lemma stickSorted {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    ranksK k π = TothMixing.multisetToY k (TothMixing.cycMultiset π) := by
  let scale (x : ℕ) := (x : ℝ) / k
  have hmono : StrictMono scale := fun _ _ h =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (Nat.cast_pos.mpr hk)
  let M := TothMixing.cycMultiset π
  have hmap : M.map scale = (cyclesOf π).val.map (fun C => (C.card : ℝ) / k) := by
    unfold M
    rw [TothMixing.cycMultiset_eq_cycles_map, Multiset.map_map]
    rfl
  funext i
  rw [ranksK_eq_descRank_cyclesOf hk, ← hmap]
  unfold descRank
  have he := Multiset.map_sort scale M (· ≥ ·) (· ≥ ·) (fun _ _ _ _ => hmono.le_iff_le.symm)
  rw [← he]
  have hz : scale 0 = 0 := by simp [scale]
  have h := List.getD_map (M.sort (· ≥ ·)) 0 (n := i) scale
  rw [hz] at h
  exact h

lemma stickRemainder {u : ℕ → ℝ} (hu : ∀ i, 0 < u i ∧ u i < 1) (m : ℕ) :
    remainder u m ∈ Set.Icc (0:ℝ) 1 := by
  have hh (i : ℕ) : 0 ≤ 1 - u i := sub_nonneg.mpr (hu i).2.le
  refine ⟨Finset.prod_nonneg fun i _ => hh i, ?_⟩
  exact Finset.prod_le_one₀ (fun i _ => hh i) (fun i _ => sub_le_self _ (hu i).1.le)

lemma stickMean {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {U : Θ → ℕ → ℝ} (hU : Measurable U)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) (m : ℕ) :
    Integrable (fun θ => remainder (U θ) m) ν ∧
      (∫ θ, remainder (U θ) m ∂ν) = (1 / 2 : ℝ) ^ m := by
  constructor
  · have hm : Measurable (fun θ => remainder (U θ) m) :=
      Finset.measurable_prod _ fun j _ => measurable_const.sub ((measurable_pi_apply j).comp hU)
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact ae_of_all _ fun θ => by
      have hs := stickRemainder (hu θ) m
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
  let T := fun (θ : Θ) (i : Fin m) => U θ i.val
  let F := fun v : Fin m → ℝ => ∏ i, (1 - v i)
  have ht : Measurable T := measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hU
  have hf : Continuous F := by unfold F; fun_prop
  have hI : (∫ x : ℝ, 1 - x ∂TothMixing.unif1) = 1/2 := by
    rw [TothMixing.unif1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := fun x => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  calc
    _ = ∫ θ, F (T θ) ∂ν := integral_congr_ae (ae_of_all _ fun θ =>
      (Fin.prod_univ_eq_prod_range (fun i => 1 - U θ i) m).symm)
    _ = ∫ v, F v ∂(ν.map T) :=
      (integral_map ht.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [show ν.map T = TothMixing.unifN m from TothMixing.law_U_fin hU hu hlaw m]
      unfold F TothMixing.unifN
      rw [integral_fintype_prod_eq_prod (fun _ : Fin m => fun x : ℝ => 1 - x)]
      simp [hI]

lemma stickRate {k : ℕ} (hk : 0 < k) :
    let m := ⌊Real.sqrt (k:ℝ)⌋₊
    2 * (m:ℝ) / k + 2 * (1 / 2 : ℝ) ^ m ≤ 8 / Real.sqrt (k:ℝ) := by
  intro m
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hs := Real.sqrt_pos.mpr hk'
  have h1 : 2 * (m:ℝ) / k ≤ 2 / Real.sqrt (k:ℝ) := by
    rw [div_le_div_iff₀ hk' hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Nat.floor_le hs.le) hs.le).trans_eq
        (Real.mul_self_sqrt hk'.le)) (by norm_num)
  have h2 : Real.sqrt (k:ℝ) ≤ (2:ℝ)^m := by
    refine (Nat.lt_floor_add_one (Real.sqrt (k:ℝ))).le.trans ?_
    exact_mod_cast (show m + 1 ≤ 2^m from Nat.lt_two_pow_self)
  have h3 : (1/2:ℝ)^m ≤ 1 / Real.sqrt (k:ℝ) := by
    rw [one_div, inv_pow, one_div]
    exact inv_anti₀ hs h2
  calc
    _ ≤ 2 / Real.sqrt (k:ℝ) + 2 * (1 / Real.sqrt (k:ℝ)) :=
      (add_le_add h1 (mul_le_mul_of_nonneg_left h3 (by norm_num)))
    _ = 4 / Real.sqrt (k:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hs.le

open Filter Topology
open TothMixing (d1 PN KN G)

/-- A d1-Lipschitz observable is continuous for coordinatewise convergence on
probability vectors, by bounding both tails by their unassigned mass. -/
lemma pathContinuous {F : Y → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x y, State x → State y → |F x - F y| ≤ L * d1 x y) :
    ContinuousOn F {x : Y | State x} := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let tail (m : ℕ) (z : Y) := 1 - ∑ i ∈ Finset.range m, z i
  have lim : Tendsto (fun m => L * (tail m x + tail m x)) atTop (𝓝 0) := by
    have hlx : Tendsto (fun m => tail m x) atTop (𝓝 0) := by
      simpa [tail] using (tendsto_const_nhds (x := (1:ℝ))).sub hx.2.2.tendsto_sum_nat
    simpa using (hlx.add hlx).const_mul L
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  let bound (y : Y) := L * ((∑ i ∈ Finset.range m, |y i - x i|) + (tail m y + tail m x))
  have hc : Continuous bound := by unfold bound tail; fun_prop
  have hb : bound x < ε := by simpa [bound] using hm
  have mass {z} (hz : State z) : HasSum (fun i => z (i+m)) (tail m z) := by
    apply (hasSum_nat_add_iff m).mpr
    simpa [tail] using hz.2.2
  filter_upwards [nhdsWithin_le_nhds ((hc.tendsto x).eventually (gt_mem_nhds hb)),
      self_mem_nhdsWithin] with y hy hy'
  rw [Real.dist_eq]
  refine (hl y x hy' hx).trans_lt (lt_of_le_of_lt ?_ hy)
  apply mul_le_mul_of_nonneg_left _ hL
  rw [d1, ← (hy'.2.2.summable.sub hx.2.2.summable).abs.sum_add_tsum_nat_add m]
  apply add_le_add_right
  have ht := (mass hy').add (mass hx)
  refine ((mass hy').summable.sub (mass hx).summable).abs.tsum_le_tsum
    (fun j => ?_) ht.summable |>.trans_eq ht.tsum_eq
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hy'.2.1 _), abs_of_nonneg (hx.2.1 _)])

lemma pathIntegrable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → Y} (hP : Measurable P) (hp : ∀ᵐ θ ∂ν, State (P θ))
    {F : Y → ℝ} {L : ℝ} (hL : 0 ≤ L) (hb : ∀ x, State x → |F x| ≤ 1)
    (hl : ∀ x y, State x → State y → |F x - F y| ≤ L * d1 x y) :
    Integrable (fun θ => F (P θ)) ν := by
  have hμ : (ν.map P).restrict {x | State x} = ν.map P :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_map_iff hP.aemeasurable TothMixing.measurableSet_state).mpr hp)
  have hm := (pathContinuous hL hl).aemeasurable (μ := ν.map P) TothMixing.measurableSet_state
  rw [hμ] at hm
  refine Integrable.of_bound (hm.comp_measurable hP).aestronglyMeasurable 1 ?_
  exact hp.mono fun θ hθ => (Real.norm_eq_abs _).trans_le (hb _ hθ)

/-- Compare all coordinates simultaneously before applying the Lipschitz estimate. -/
lemma stickDistance {k : ℕ} (hk : 0 < k) (m : ℕ) (u p : Y)
    (hu : ∀ i, 0 < u i ∧ u i < 1) (hp : Antitone p ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, p i = u (e i) * ∏ j ∈ Finset.range (e i), (1-u j)) :
    d1 (TothMixing.multisetToY k (TothMixing.stickList k u)) p ≤
      2 * (m:ℝ) / k + 2 * remainder u m := by
  obtain ⟨ha,e,h⟩ := hp
  let y := fun j => u j * remainder u j
  have hy (j) : y j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu j).1.le (stickRemainder hu j).1,
      (mul_le_of_le_one_right (hu j).1.le (stickRemainder hu j).2).trans (hu j).2.le⟩
  have hp' : p = rank y := by
    have pe : p = y ∘ e := funext h
    have pb : ∀ j, p j ∈ Set.Icc (0:ℝ) 1 := fun j => pe.symm ▸ hy (e j)
    exact (rank_fixed ha (fun j => (pb j).1) (fun j => (pb j).2)).symm.trans
      ((congrArg rank pe).trans (rank_perm y e))
  let l := TothMixing.stickList k u
  let x := fun j => (l.getD j 0 : ℝ) / k
  have hx : Summable x := by
    apply summable_of_ne_finset_zero (s := Finset.range l.length)
    intro j hj
    unfold x
    rw [List.getD_eq_default l 0 (not_lt.mp (mt Finset.mem_range.mpr hj)), Nat.cast_zero,
      zero_div]
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [hp', ← TothMixing.rank_list_eq_multisetToY hk _ (TothMixing.stickList_sum k u)]
  refine (TothMixing.rank_l1_contr (fun _ => by unfold x; positivity) (fun i => (hy i).1)
    hx (TothMixing.gem_summable_and_le_one hu).1).trans ?_
  calc
    d1 x y = (∑' j, |(l.getD j 0 : ℝ) - (k:ℝ)*y j|) / k := by
      rw [d1, ← tsum_div_const]
      refine tsum_congr fun j => ?_
      conv_rhs =>
        rw [← abs_of_pos hkr, ← abs_div]
      simp only [abs_of_pos hkr, sub_div, mul_div_cancel_left₀ _ hkr.ne', x]
    _ ≤ (2 * (m:ℝ) + 2 * k * remainder u m) / k :=
      div_le_div_of_nonneg_right (TothMixing.d1_stickList_gem m k u hu) hkr.le
    _ = _ := by rw [add_div]; field_simp

lemma stickPath {k : ℕ} (hk : 0 < k) {Θ : Type} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {U P : Θ → Y}
    (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (F : Y → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ x, State x → |F x| ≤ 1)
    (hl : ∀ x y, State x → State y → |F x - F y| ≤ L * d1 x y) :
    |unifK k (F ∘ PN k) - ∫ θ, F (P θ) ∂ν| ≤ L * (8 / Real.sqrt (k : ℝ)) := by
  let m := ⌊Real.sqrt (k:ℝ)⌋₊
  let obs (z : Multiset ℕ) := F (TothMixing.multisetToY k z)
  let A (θ : Θ) := obs (TothMixing.stickList k (U θ))
  have stateA (θ) : State (TothMixing.multisetToY k (TothMixing.stickList k (U θ))) :=
    TothMixing.multisetToY_state hk
      ((Multiset.sum_coe _).trans (TothMixing.stickList_sum k (U θ)))
  have HA : unifK k (F ∘ PN k) = ∫ θ, A θ ∂ν := by
    unfold A
    rw [TothMixing.integral_stickList_eq_EN hU hu hlaw k obs]
    simp only [unifK, TothMixing.EN, one_div, PN, obs, Function.comp_apply]
  have ai : Integrable A ν := by
    have hm : Measurable A := by
      have hh := (TothMixing.stickListFin_measurable k obs).comp
        (measurable_pi_iff.mpr (fun i : Fin k => (measurable_pi_apply i.val).comp hU))
      simpa only [Function.comp_def, TothMixing.stickListFin_eq] using hh
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun θ =>
      (Real.norm_eq_abs _).trans_le (hb _ (stateA θ)))
  have pst := initial_states hu hlaw hp
  have bi := pathIntegrable hP pst hL hb hl
  obtain ⟨ir, er⟩ := stickMean hU hu hlaw m
  rw [HA, ← integral_sub ai bi]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ θ, L * (2 * (m:ℝ) / k + 2 * remainder (U θ) m) ∂ν := by
      apply integral_mono_ae (ai.sub bi).abs
        (((integrable_const _).add (ir.const_mul 2)).const_mul L)
      filter_upwards [pst] with θ hθ
      exact (hl _ _ (stateA θ) hθ).trans
        (mul_le_mul_of_nonneg_left (stickDistance hk m (U θ) (P θ) (hu θ) (hp θ)) hL)
    _ = L * (2 * (m:ℝ) / k + 2 * (1/2:ℝ)^m) := by
      rw [integral_const_mul, integral_add (integrable_const _) (ir.const_mul 2),
        integral_const_mul, er]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (stickRate hk) hL

lemma prefixMix {p x y B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : |x| ≤ B) (hy : |y| ≤ B) : |(1-p)*x + p*y| ≤ B := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp')]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hy hp)).trans_eq (by ring)

lemma prefixMixDiff {p x y x' y' B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : |x-x'| ≤ B) (hy : |y-y'| ≤ B) :
    |((1-p)*x + p*y)-((1-p)*x' + p*y')| ≤ B := by
  rw [show ((1-p)*x + p*y)-((1-p)*x' + p*y') = (1-p)*(x-x') + p*(y-y') by ring]
  exact prefixMix hp hp' hx hy

lemma prefixStep {p L : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L)
    {v g : Y → ℝ} (hv : TothMixing.bl v) (hg : ∀ x, State x → |g x| ≤ 1)
    (hl : ∀ x y, State x → State y → |g x-g y| ≤ L * d1 x y) :
    (∀ x, State x → |v x * op p g x| ≤ 1) ∧
    (∀ x y, State x → State y →
      |v x * op p g x - v y * op p g y| ≤ (L+3) * d1 x y) := by
  have hb (x) (hx : State x) : |op p g x| ≤ 1 :=
    prefixMix hp hp' (hg x hx) (TothMixing.K_bound_state hg hx)
  constructor
  · intro x hx
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv.1 _)).trans (hb x hx)
  intro x y hx hy
  have hn : 0 ≤ d1 x y := tsum_nonneg (fun _ => abs_nonneg _)
  have ho : |op p g x - op p g y| ≤ (L+2) * d1 x y :=
    prefixMixDiff hp hp'
      ((hl x y hx hy).trans (mul_le_mul_of_nonneg_right (by linarith) hn))
      (TothMixing.K_lip_state hL hg hl hx hy)
  rw [show v x * op p g x - v y * op p g y =
      (v x-v y) * op p g x + v y * (op p g x-op p g y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (hb x hx)).trans (TothMixing.bl_lip_d1 hv hx hy))
    ((mul_le_of_le_one_left (abs_nonneg _) (hv.1 _)).trans ho)).trans_eq (by ring)

lemma prefixApprox {k : ℕ} (hk : 0 < k) {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) {g : Y → ℝ} (hg : ∀ x, State x → |g x| ≤ 1)
    (hl : ∀ x y, State x → State y → |g x-g y| ≤ 3*r * d1 x y)
    {A : G k → ℝ} (ha : ∀ π, |A π - g (PN k π)| ≤ 3*r^2/k)
    (π : G k) :
    |(1-p)*A π + p*KN A π - op p g (PN k π)| ≤ 3*(r+1)^2/k := by
  have kr : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have he : |KN A π - KN (g ∘ PN k) π| ≤ 3*r^2/k := by
    rw [← TothMixing.KN_sub]
    exact TothMixing.KN_bound hk (by positivity) ha π
  have inc : 3*r^2/k + 2*(3*r)/k ≤ 3*(r+1)^2/k := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) kr.le
  refine prefixMixDiff hp hp'
    ((ha π).trans ((le_add_of_nonneg_right (by positivity)).trans inc)) ?_
  exact (abs_sub_le _ (KN (g ∘ PN k) π) _).trans
    ((add_le_add he (TothMixing.KN_approx_K hk (by positivity) hg hl π)).trans inc)

lemma prefixFold {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {I : Type} (f : I → Y → ℝ) (hf : ∀ j, TothMixing.bl (f j)) (l : List I) :
    let g := l.foldr (fun j u x => f j x * op p u x) (fun _ => 1)
    let A := l.foldr (fun j (u : G k → ℝ) π =>
      f j (PN k π) * ((1-p)*u π + p*KN u π)) (fun _ => 1)
    (∀ x, State x → |g x| ≤ 1) ∧
    (∀ x y, State x → State y → |g x-g y| ≤ 3*(l.length:ℝ) * d1 x y) ∧
    (∀ π, |A π - g (PN k π)| ≤ 3*(l.length:ℝ)^2/k) := by
  induction l with
  | nil => simp
  | cons j t ih =>
    obtain ⟨hb, hl, he⟩ := ih
    have step := prefixStep hp hp' (by positivity) (hf j) hb hl
    refine ⟨step.1, ?_, ?_⟩
    · intro x y hx hy
      simpa only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one] using step.2 x y hx hy
    · intro π
      simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((hf j).1 _)).trans
        (prefixApprox hk hp hp' (by positivity) hb hl he π)

lemma prefixUniform {k : ℕ} (u v : G k → ℝ) (B : ℝ) (h : ∀ π, |u π-v π| ≤ B) :
    |unifK k u - unifK k v| ≤ B := by
  rw [← unifK_sub, abs_le]
  constructor
  · exact (unifK_const k (-B)).symm.le.trans (unifK_mono fun π => (abs_le.mp (h π)).1)
  · exact (unifK_mono fun π => (abs_le.mp (h π)).2).trans_eq (unifK_const k B)

lemma prefixRate {k n : ℕ} (hk : 16 ≤ k) (hn : (n:ℝ) ≤ Real.sqrt (k:ℝ)/4) :
    3 * (((n+1 : ℕ):ℝ))^2/k +
      3 * ((n+1 : ℕ):ℝ) * (8 / Real.sqrt (k:ℝ)) ≤
      27 * (1 + (n:ℝ)) / Real.sqrt (k:ℝ) := by
  have hs : 4 ≤ Real.sqrt (k:ℝ) := by
    have h : (16:ℝ) ≤ k := by exact_mod_cast hk
    rw [show (4:ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt h
  have hp : 0 < Real.sqrt (k:ℝ) := by linarith
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : (n:ℝ)+1 ≤ Real.sqrt (k:ℝ) := by linarith
  have hc : ((n:ℝ)+1)*Real.sqrt (k:ℝ) ≤ (k:ℝ) :=
    (mul_le_mul_of_nonneg_right hl hp.le).trans_eq (Real.mul_self_sqrt hk'.le)
  push_cast
  have he : 3 * ((n:ℝ)+1)^2/k ≤ 3 * ((n:ℝ)+1)/Real.sqrt (k:ℝ) := by
    rw [div_le_div_iff₀ hk' hp, sq, ← mul_assoc, mul_assoc _ ((n:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  exact (add_le_add_left he _).trans_eq (by ring)

lemma prefixIdeal (k : ℕ) (hk : 16 ≤ k) (lam : ℝ) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (η : ℝ) (hη : 0 ≤ η) (huη : η ≤ 1) (n : ℕ) (hn : (n:ℝ) ≤ Real.sqrt (k:ℝ)/4)
    (f : Fin (n+1) → Y → ℝ) (a : Fin (n+1) → ℝ)
    (hs : (∑ j, a j) ≤ 1)
    (hf : ∀ j, 0 ≤ a j ∧ Measurable (f j) ∧ (∀ x, |f j x| ≤ 1) ∧
      ∀ x y (r : ℝ), (∀ i, |x i-y i| ≤ r) → |f j x-f j y| ≤ a j*r)
    (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → Y) (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) :
    |unifK k ((List.finRange (n+1)).foldr (fun j (u : G k → ℝ) π =>
      f j (fun i => η * ranksK k π i) * ((1-lam)*u π + lam*K_op k u π)) (fun _ => 1)) -
       ∫ θ, ((List.finRange (n+1)).foldr (fun j (u : Y → ℝ) x =>
         f j (fun i => η*x i)*((1-lam)*u x + lam*kernel u x)) (fun _ => 1)) (P θ) ∂ν| ≤
      27 * (1 + (n:ℝ)) / Real.sqrt (k:ℝ) := by
  have hk0 : 0 < k := by omega
  let φ (j : Fin (n+1)) (x : Y) := f j (fun i => η*x i)
  have hφ (j) : TothMixing.bl (φ j) := by
    have hj : a j ≤ 1 := (Finset.single_le_sum (f := a)
      (fun i _ => (hf i).1) (Finset.mem_univ j)).trans hs
    refine ⟨fun _ => (hf j).2.2.1 _, ?_⟩
    intro x y r hr
    refine ((hf j).2.2.2 _ _ r ?_).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hr 0)) hj)
    intro i
    rw [← mul_sub, abs_mul, abs_of_nonneg hη]
    exact (mul_le_of_le_one_left (abs_nonneg _) huη).trans (hr i)
  let l := List.finRange (n+1)
  let V := l.foldr (fun j u x => φ j x * op lam u x) (fun _ => 1)
  let A := l.foldr (fun j (u : G k → ℝ) π =>
    φ j (PN k π)*((1-lam)*u π + lam*KN u π)) (fun _ => 1)
  obtain ⟨hb, hl, he⟩ := prefixFold hk0 hlam hlam1 φ hφ l
  have ha := prefixUniform A (V ∘ PN k) _ he
  have hz := stickPath hk0 hU hP hu hlaw hp V _ (by positivity) hb hl
  have hkn : K_op k = KN (N := k) := by
    funext u π
    simp only [K_op, KN, one_div]
  have hr : ∀ π : G k, ranksK k π = PN k π := stickSorted hk0
  simp only [hkn, hr]
  refine (abs_sub_le (unifK k A) (unifK k (V ∘ PN k)) _).trans ?_
  refine (add_le_add ha hz).trans ?_
  simpa only [l, List.length_finRange] using prefixRate hk hn

end Usha411

namespace Usha411
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel CycleWindowQ14 LocalRateAndBoxQ3 WindowParamsQ31 PoissonInsertion
open SparsityBootstrapBase SparsityBootstrap BoxVarianceQ5
open scoped Classical

lemma etaCut {d l : ℕ} (hd : 3 ≤ d) (hl : 1 ≤ l) :
    a_loc l ≤ l+3 ∧ (↑(l+3 : ℕ) : ℝ) ≤ Real.sqrt (V d l : ℝ) ∧
    V d l < (a_loc l + 1) ^ (8*d) := by
  have h1 : (1:ℝ) ≤ (l:ℝ)+3 := by linarith [Nat.cast_nonneg (α:=ℝ) l]
  refine ⟨max_le (by omega) ?_, ?_, ?_⟩
  · have ht := Real.rpow_le_rpow_of_exponent_le h1 (show (1/8:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at ht
    refine (Nat.floor_mono ht).trans ?_
    rw [show (l:ℝ)+3 = ((l+3:ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast]
  · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (show (l+3)^2 ≤ V d l from pow_le_pow_right₀ (by omega) (by omega))
  · have hlt : ((l:ℝ)+3) ^ (1/8:ℝ) < (a_loc l:ℝ)+1 :=
      (Nat.lt_floor_add_one _).trans_le (by
        gcongr
        exact le_max_right _ _)
    have he : (((l:ℝ)+3) ^ (1/8:ℝ)) ^ (8:ℕ) = l+3 := by
      simpa using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ (l:ℝ)+3) (n:=8) (by decide)
    have hi : (l:ℝ)+3 < ((a_loc l:ℝ)+1) ^ (8:ℕ) :=
      he.symm.trans_lt (pow_lt_pow_left₀ hlt (by positivity) (by decide))
    rw [pow_mul]
    exact pow_lt_pow_left₀ (by exact_mod_cast hi) (Nat.zero_le _) (by omega)

lemma etaScale {d l : ℕ} (hd : 3 ≤ d) (hl : 1 ≤ l)
    (hz : ((8*d+1:ℕ):ℝ) ≤ Z_fn (V d l)) (hs : Z_fn (V d l) ≤ Real.sqrt (V d l : ℝ)) :
    Φ_fn d (a_loc l) + (⌊Real.sqrt (V d l : ℝ)⌋₊ : ℝ) / V d l ≤
      (((8*d+1:ℕ):ℝ)+1) * Z_fn (V d l) ^ (-chi_exp d) := by
  let D := ((8*d+1:ℕ):ℝ)
  have dp : 0 < D := by unfold D; positivity
  have hp : 0 < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hz1 : 1 ≤ Z_fn (V d l) := le_trans (by exact_mod_cast (show 1 ≤ 8*d+1 by omega)) hz
  have hzp : 0 < Z_fn (V d l) := zero_lt_one.trans_le hz1
  obtain ⟨hc, _, hv⟩ := etaCut hd hl
  have hn : a_loc l ≤ V d l := hc.trans (by
    unfold V
    simpa using (pow_le_pow_right₀ (a := l+3) (by omega) (show 1 ≤ d by omega)))
  have rr : Z_fn (V d l) ≤ D * Z_fn (a_loc l) := UshaScale.ratio (by omega) hn hv
  have ha : 1 ≤ Z_fn (a_loc l) := by
    apply le_of_mul_le_mul_left _ dp
    rw [mul_one]
    exact hz.trans rr
  have hphi : Φ_fn d (a_loc l) ≤ D / Z_fn (V d l) := by
    refine (show Φ_fn d (a_loc l) = 1/(Z_fn (a_loc l))^(d-2) from
      UshaScale.scaledPhi hd _).trans_le ?_
    rw [div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le ha) _) hzp, one_mul]
    exact rr.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ ha (by omega)) dp.le)
  have hfrac : (⌊Real.sqrt (V d l : ℝ)⌋₊ : ℝ) / V d l ≤ 1/Z_fn (V d l) := by
    rw [div_le_div_iff₀ hp hzp, one_mul]
    exact (mul_le_mul (Nat.floor_le (Real.sqrt_nonneg _)) hs hzp.le
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hp.le)
  have hchi : chi_exp d ≤ 1 := by
    unfold chi_exp
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  refine (add_le_add hphi hfrac).trans ?_
  rw [← add_div, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hz1 (neg_le_neg hchi)

lemma etaWindow {d : ℕ} (hd : 3 ≤ d) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (l : ℕ) (β : ℝ), N ≤ l → 1 < β →
      β₀_Q5 d ≤ β → β ≤ M → |eta_L d l β - pLong d l (a_loc l) β| ≤
        C * Z_fn (V d l : ℝ) ^ (-chi_exp d) := by
  let B := 4 * (B_boot d M * (k_boot d M:ℝ))
  let D := |C_win_up_cov d M| + 1
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨n₁,h₁⟩ := exists_N_Z_fn_ge d hd ((8*d+1:ℕ):ℝ)
  obtain ⟨n₂,h₂⟩ := exists_N_log_pow_le_rpow d hd 1 1 (show (0:ℝ) < 1 by norm_num)
  refine ⟨D * (((8*d+1:ℕ):ℝ)+1), by positivity, n₁+n₂+L₀_Q5 d M+⌈B⌉₊+1, ?_⟩
  intro l β hl hb hb0 hM
  have hb' : 0 < β := zero_lt_one.trans hb
  obtain ⟨hloc,hroot,_⟩ := etaCut hd (l := l) (by omega)
  have hV : 0 < (V d l:ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hV1 : 1 ≤ (V d l:ℝ) := by exact_mod_cast V_pos d l
  let m := ⌊Real.sqrt (V d l:ℝ)⌋₊
  have hm : a_loc l ≤ m := hloc.trans (Nat.le_floor hroot)
  have hmV : m ≤ V d l := by
    have hsq : Real.sqrt (V d l:ℝ) ≤ V d l :=
      (Real.sqrt_le_left hV.le).mpr (le_self_pow₀ hV1 (by decide))
    exact Nat.cast_le.mp ((Nat.floor_le (Real.sqrt_nonneg _)).trans hsq)
  have hmpos : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := a_loc_ge_4 l; omega)
  have hbnd : 4 * (B_boot d β * (k_boot d β:ℝ)) ≤ Real.sqrt (V d l:ℝ) := by
    have bh : 0 ≤ B_boot d M := div_nonneg (zero_le_one.trans (C0_boot_ge_one d))
      (p_boot_pos (hb'.trans_le hM)).le
    have hbb : B_boot d β * (k_boot d β:ℝ) ≤ B_boot d M * (k_boot d M:ℝ) :=
      mul_le_mul (B_boot_mono_cov d hb' hM) (Nat.cast_le.mpr (k_boot_mono_cov d hb' hM))
        (Nat.cast_nonneg _) bh
    refine (mul_le_mul_of_nonneg_left hbb (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    exact (Nat.le_ceil B).trans ((Nat.cast_le.mpr (show ⌈B⌉₊ ≤ l+3 by omega)).trans hroot)
  have hq : B_boot d β * (k_boot d β:ℝ) / (V d l:ℝ) ≤ 1/(4 * (m:ℝ)) := by
    rw [div_le_div_iff₀ hV (by positivity), one_mul, mul_left_comm]
    rw [← mul_assoc]
    exact (mul_le_mul hbnd (Nat.floor_le (Real.sqrt_nonneg _)) hmpos.le
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hV.le)
  have hL : L₀_Q5 d β ≤ l+3 := (L₀_Q5_mono_cov d hb.le hM).trans (by omega)
  have hw := prob_cycle_window_le hd hb0 hL (a_loc_ge_4 l) hm hmV hq 0
  have hwin : C_win d β ≤ D :=
    (C_win_le_up_cov hd ((sixteen_le_β₀_Q5 d).trans hb0) hM).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hz : Z_fn (V d l) ≤ Real.sqrt (V d l:ℝ) := by
    have ht := h₂ l (by omega)
    rw [pow_one, one_mul, Real.rpow_one] at ht
    exact (Z_fn_le_log hV.le).trans (ht.trans hroot)
  have he := etaScale hd (l := l) (by omega) (h₁ l (by omega)) hz
  have hn : 0 ≤ Φ_fn d (a_loc l) + (m:ℝ) / V d l :=
    (add_nonneg (Φ_fn_pos d (Nat.cast_nonneg _)).le (div_nonneg hmpos.le hV.le))
  have hle : pLong d l m β ≤ pLong d l (a_loc l) β := by
    apply avg_mono d l β hb'.le
    intro σ
    split_ifs <;> norm_num; omega
  change |pLong d l m β - pLong d l (a_loc l) β| ≤ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), mul_assoc]
  unfold pLong
  rw [← avg_sub]
  refine le_trans ?_ (hw.trans (mul_le_mul hwin he hn dp.le))
  apply avg_mono d l β hb'.le
  intro σ
  split_ifs <;> norm_num; omega

end Usha411

namespace Usha411

open MeasureTheory TothCapstone
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel WindowParamsQ31 BallDecouplingQ31 LocalRateAndBoxQ3 CycleWindowQ14
open BoxVarianceQ5 NearestArcPrep PoissonInsertion
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open scoped Classical

lemma lamRotate {d l : ℕ} (hd : 1 ≤ d) (i : Fin d) (β : ℝ) :
    lambda_L d l hd β =
      avg d l β (fun σ => if isEffEdge d l (a_loc l) σ (0,i) then (1:ℝ) else 0) := by
  let j : Fin d := ⟨0,hd⟩
  let ρ := Equiv.swap j i
  let A := coordSwapX (l := l) ρ
  have hdir : ρ⁻¹ j = i := by simp [ρ]
  have hv : A (0 + eVecT d (l+3) j) = 0 + eVecT d (l+3) i := by
    simp only [A, zero_add, coordSwapX_eVecT, hdir]
  unfold lambda_L
  rw [avg_eq_seqAvg, avg_eq_seqAvg,
    ← seqAvg_relabel (coordSwapE (l := l) ρ) β
      (fun n w => if isEffEdge d l (a_loc l) (net d l n w) (0,i) then (1:ℝ) else 0)]
  apply congrArg (seqAvg d l β)
  funext n w
  have hnet : net d l n (fun t => coordSwapE ρ (w t)) =
      A * net d l n w * (A : Equiv.Perm (X d l))⁻¹ := by
    simpa only [net, A, List.map_map, Function.comp_def] using
      list_prod_coordSwapE ρ ((List.finRange n).map w)
  rw [hnet, isEffEdge_conj_iff _ _ (0,j) (0,i) (coordSwapX_zero ρ) hv]

lemma lamLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d l : ℕ} (β : ℝ) (p : Ω → Equiv.Perm (X d l))
    (hlaw : ∀ P : Equiv.Perm (X d l) → Prop, μ.real {ω | P (p ω)} ≤
      avg d l β (fun σ => if P σ then (1:ℝ) else 0))
    (P : Equiv.Perm (X d l) → Prop) :
    avg d l β (fun σ => if P σ then (1:ℝ) else 0) = μ.real {ω | P (p ω)} := by
  refine le_antisymm ?_ (hlaw P)
  let A := {ω | P (p ω)}
  have hu : 1 ≤ μ.real A + μ.real Aᶜ := by
    simpa [measureReal_def] using (measureReal_union_le (μ := μ) A Aᶜ)
  have hc : μ.real Aᶜ ≤ 1 - avg d l β (fun σ => if P σ then (1:ℝ) else 0) := by
    refine (hlaw (fun σ => ¬ P σ)).trans_eq ?_
    rw [← avg_const d l β 1, ← avg_sub]
    apply congrArg (avg d l β)
    funext σ
    by_cases h : P σ <;> simp [h, avg_const]
  change _ ≤ μ.real A
  linarith only [hu,hc]

def lamAvoid {α : Type} (p : Equiv.Perm α) (x z : α) : Prop :=
  ∀ j : ℕ, 0 < j → ((p : α → α)^[j]) x ≠ z

def lamBrief {α : Type} (p : Equiv.Perm α) (k : ℕ) (x z : α) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ k → ((p : α → α)^[j]) x ≠ z

def lamTip {d : ℕ} (i : Fin d) : Lat d := fun j => if j = i then 1 else 0

lemma lamRed {d l : ℕ} (i : Fin d) :
    red (l+3) (0 : Lat d) = 0 ∧ red (l+3) (lamTip i) = eVecT d (l+3) i := by
  constructor
  · ext; simp [red]
  · funext j; by_cases h : j = i <;> simp [red,lamTip,eVecT,h]

lemma lamEff {d l k : ℕ} (i : Fin d) (σ : Equiv.Perm (X d l)) :
    isEffEdge d l k σ (0,i) ↔
      lamBrief σ k 0 0 ∧ lamBrief σ k (eVecT d (l+3) i) (eVecT d (l+3) i) ∧
      lamBrief σ k 0 (eVecT d (l+3) i) ∧ lamBrief σ k (eVecT d (l+3) i) 0 := by
  simp only [isEffEdge, zero_add, lt_len_iff_iter_ne, lamBrief]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨fun j hj h' => (h j hj h').1, fun j hj h' => (h j hj h').2⟩,
     fun h j hj h' => ⟨h.1 j hj h', h.2 j hj h'⟩⟩

lemma lamStay {d l k : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hr : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hg : ω ∈ GoodInf bells β)
    (hvol : 2*(k*k+4) ≤ l+3)
    (hshort : ∀ x : Lat d, (∀ j, (x j).natAbs ≤ k*k+1) →
      ω ∉ ⋃ m, FwdPathDyadic bells β x k m)
    (x z : Lat d) (hx : ∀ i, (x i).natAbs ≤ 1) (hz : ∀ i, (z i).natAbs ≤ 1) :
    lamBrief (contTorusPerm bells β (l+3) hd ω) k (red (l+3) x) (red (l+3) z) ↔
      lamBrief (πInf bells β hβ hd hr ω) k x z := by
  let p : X d l → X d l := contTorusPerm bells β (l+3) hd ω
  let q : Lat d → Lat d := πInf bells β hβ hd hr ω
  have stay (j : ℕ) (hj : j ≤ k) :
      emb (p^[j] (red (l+3) x)) = q^[j] x ∧ ∀ i, (q^[j] x i).natAbs ≤ j*k+1 := by
    induction j with
    | zero =>
      refine ⟨emb_red_of_natAbs_lt (fun i => by have := hx i; omega), ?_⟩
      simpa using hx
    | succ j ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      have hjk : j*k+k ≤ k*k := by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right k hj
      have hrx : p^[j] (red (l+3) x) = red (l+3) (q^[j] x) :=
        (red_emb _).symm.trans (congrArg (red (l+3)) ha)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hrx, Nat.succ_mul]
      have t := UshaNear.oneRound hβ hd hr hg (q^[j] x) hb
        (by omega : 2*(j*k+1+k+3) ≤ l+3) (hshort _ (fun i => by have := hb i; omega))
      exact ⟨t.1,fun i => by rw [Nat.add_right_comm (j*k) k 1]; exact t.2 i⟩
  have he : emb (red (l+3) z) = z :=
    emb_red_of_natAbs_lt (fun i => by have := hz i; omega)
  constructor
  · intro h j hj hjk hu
    apply h j hj hjk
    exact (red_emb _).symm.trans (congrArg (red (l+3)) ((stay j hjk).1.trans hu))
  · intro h j hj hjk hu
    apply h j hj hjk
    exact (stay j hjk).1.symm.trans ((congrArg emb hu).trans he)

lemma lamControl {d l k : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (ν : Ω → Equiv.Perm (Lat d)) (hν : ∀ᵐ ω ∂μ, ν ω = πInf bells β hβ hd hRange ω)
    (hvol : 2*(k*k+4) ≤ l+3) (x z : Lat d)
    (hx : ∀ i, (x i).natAbs ≤ 1) (hz : ∀ i, (z i).natAbs ≤ 1)
    {B : ℝ} (hlate : μ.real {ω | ¬ lamAvoid (ν ω) x z ∧
      ∀ j : ℕ, 0 < j → j < k → ((ν ω : Lat d → Lat d)^[j]) x ≠ z} ≤ B) :
    μ.real {ω | ¬ (lamBrief (contTorusPerm bells β (l+3) hd ω) k (red (l+3) x) (red (l+3) z)
        ↔ lamAvoid (ν ω) x z)} ≤
      B + (2*(k:ℝ)^2+5)^d * ((2*(d:ℝ)*β)^k / (k.factorial:ℝ)) := by
  let m := k*k+2
  let S := UshaRed.latBox (d := d) (fun _ => -(m:ℤ)) (2*m+1)
  let T (u : Lat d) := ⋃ n, FwdPathDyadic bells β u k n
  let bad := {ω | ¬(ω ∈ GoodInf bells β ∧ ν ω = πInf bells β hβ hd hRange ω)}
  let late := {ω | ¬ lamAvoid (ν ω) x z ∧
      ∀ j : ℕ, 0 < j → j < k → ((ν ω : Lat d → Lat d)^[j]) x ≠ z}
  have hg : ∀ᵐ ω ∂μ, ω ∈ GoodInf bells β :=
    ae_iff.mpr (measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois)
  have hb : μ.real bad = 0 := by
    exact congrArg ENNReal.toReal (ae_iff.mp (hg.and hν))
  have hs : μ.real (⋃ u ∈ S, T u) ≤
      (2*(k:ℝ)^2+5)^d * ((2*(d:ℝ)*β)^k / (k.factorial:ℝ)) := by
    refine (measureReal_biUnion_finset_le S T).trans ?_
    calc
      _ ≤ ∑ _u ∈ S, (2*(d:ℝ)*β)^k / (k.factorial:ℝ) := by
        refine Finset.sum_le_sum fun u _ => ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        exact measure_iUnion_FwdPathDyadic_le hβ μ bells hMeas hPois u k
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [S, m, UshaRed.card_latBox]
        push_cast
        ring
  refine (measureReal_mono (μ := μ) (s₂ := late ∪ bad ∪ ⋃ u ∈ S, T u) ?_).trans ?_
  · intro ω hω
    by_contra hn
    have hh : ω ∈ GoodInf bells β ∧ ν ω = πInf bells β hβ hd hRange ω := by
      by_contra he
      exact hn (.inl (.inr he))
    have ht : ∀ u : Lat d, (∀ j, (u j).natAbs ≤ k*k+1) →
        ω ∉ ⋃ n, FwdPathDyadic bells β u k n := by
      intro u hu ht
      refine hn (.inr (Set.mem_iUnion₂.mpr ⟨u, ?_, ht⟩))
      apply Fintype.mem_piFinset.mpr
      intro j
      simp only [Finset.mem_Ico, m]
      have := hu j
      omega
    have him := lamStay hβ hd hRange hh.1 hvol ht x z hx hz
    rw [← hh.2] at him
    apply hω
    refine him.trans ⟨fun h => ?_, fun h j hj _ => h j hj⟩
    by_contra he
    exact hn (.inl (.inl ⟨he,fun j hj hjk => h j hj hjk.le⟩))
  · refine (measureReal_union_le _ _).trans (add_le_add ?_ hs)
    exact (measureReal_union_le _ _).trans (by rw [hb,add_zero]; exact hlate)

lemma lamBoth {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B C D : Ω → Prop} {s t : ℝ}
    (h : μ.real {ω | ¬(A ω ↔ B ω)} ≤ s) (h' : μ.real {ω | ¬(C ω ↔ D ω)} ≤ t) :
    μ.real {ω | ¬(A ω ∧ C ω ↔ B ω ∧ D ω)} ≤ s+t := by
  refine (measureReal_mono (s₂ := {ω | ¬(A ω ↔ B ω)} ∪ {ω | ¬(C ω ↔ D ω)}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h h'))
  intro ω hω
  by_cases hab : A ω ↔ B ω
  · exact .inr (fun hcd => hω (and_congr hab hcd))
  · exact .inl hab

def lamInfinite {d : ℕ} (ν : Equiv.Perm (Lat d)) (y : Lat d) : Prop :=
  lamAvoid ν 0 0 ∧ lamAvoid ν y y ∧
    ¬(lamAvoid ν 0 0 ∧ lamAvoid ν y y ∧ ∃ j : ℕ, ((ν : Lat d → Lat d)^[j]) 0 = y) ∧
    ¬(lamAvoid ν 0 0 ∧ lamAvoid ν y y ∧ ∃ j : ℕ, ((ν : Lat d → Lat d)^[j]) y = 0)

lemma lamCross {d : ℕ} (ν : Equiv.Perm (Lat d)) (y : Lat d) (hy : y ≠ 0) :
    lamInfinite ν y ↔ lamAvoid ν 0 0 ∧ lamAvoid ν y y ∧ lamAvoid ν 0 y ∧ lamAvoid ν y 0 := by
  constructor
  · rintro ⟨h0,hy',h₁,h₂⟩
    exact ⟨h0,hy',fun j _ he => h₁ ⟨h0,hy',j,he⟩,fun j _ he => h₂ ⟨h0,hy',j,he⟩⟩
  · rintro ⟨h0,hy',h₁,h₂⟩
    refine ⟨h0,hy',?_,?_⟩
    · rintro ⟨_,_,j,he⟩
      cases j with
      | zero => exact hy he.symm
      | succ j => exact h₁ _ (Nat.succ_pos _) he
    · rintro ⟨_,_,j,he⟩
      cases j with
      | zero => exact hy he
      | succ j => exact h₂ _ (Nat.succ_pos _) he

lemma lamFinish {d l : ℕ} (hd : 1 ≤ d) (i : Fin d) (β : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Equiv.Perm (X d l)) (ν : Ω → Equiv.Perm (Lat d))
    (hlaw : ∀ P : Equiv.Perm (X d l) → Prop, μ.real {ω | P (p ω)} ≤
      avg d l β (fun σ => if P σ then (1:ℝ) else 0))
    {B : ℝ} (hat : ∀ x z : Lat d, (x = 0 ∨ x = lamTip i) → (z = 0 ∨ z = lamTip i) →
      μ.real {ω | ¬ (lamBrief (p ω) (a_loc l) (red (l+3) x) (red (l+3) z)
        ↔ lamAvoid (ν ω) x z)} ≤ B) :
    |lambda_L d l hd β - μ.real {ω | lamInfinite (ν ω) (lamTip i)}| ≤ 4*B ∧
    |pLong d l (a_loc l) β - μ.real {ω | lamAvoid (ν ω) 0 0}| ≤ 4*B := by
  have hzero := hat 0 0 (.inl rfl) (.inl rfl)
  have hyy := hat (lamTip i) (lamTip i) (.inr rfl) (.inr rfl)
  have h0y := hat 0 (lamTip i) (.inl rfl) (.inr rfl)
  have hy0 := hat (lamTip i) 0 (.inr rfl) (.inl rfl)
  have hh := lamBoth hzero (lamBoth hyy (lamBoth h0y hy0))
  have hy : lamTip i ≠ 0 := by
    intro he
    simpa [lamTip] using congrFun he i
  have hv := lamRed (l := l) i
  simp only [hv.1,hv.2] at hh hzero
  constructor
  · rw [lamRotate hd i, lamLaw μ β p hlaw (fun σ => isEffEdge d l (a_loc l) σ (0,i))]
    apply UshaCut.close_prob
    simp only [Set.mem_ofPred_eq, lamEff, lamCross _ _ hy]
    exact hh.trans (by linarith)
  · have hp : pLong d l (a_loc l) β = μ.real {ω | a_loc l < len d l (p ω) 0} := by
      unfold pLong
      have hh' : (fun σ => if a_loc l < len d l σ 0 then (1:ℝ) else 0) =
          (fun σ => @ite ℝ (a_loc l < len d l σ 0) (Classical.propDecidable _) 1 0) := by
        funext σ
        split_ifs <;> rfl
      rw [hh']
      exact lamLaw μ β p hlaw (fun σ => a_loc l < len d l σ 0)
    rw [hp]
    apply UshaCut.close_prob
    have hnn := measureReal_nonneg.trans hzero
    simp only [Set.mem_ofPred_eq, lt_len_iff_iter_ne]
    exact hzero.trans (by linarith)

lemma lamBounds {d : ℕ} (hd : 3 ≤ d) (l : ℕ) (hl : 4^8 ≤ l) :
    let k := a_loc l
    2*(k*k+4) ≤ l+3 ∧ k ≤ V d l ∧ V d l < (k+1)^(8*d) := by
  intro k
  let r := ((l:ℝ)+3) ^ (1/8 : ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr8 : r ^ 8 = (l:ℝ)+3 := by
    simpa [r] using Real.rpow_inv_natCast_pow
      (show (0:ℝ) ≤ (l:ℝ)+3 by positivity) (by decide : (8:ℕ) ≠ 0)
  have f : ⌊r⌋₊^8 ≤ l+3 := by
    have hh := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr) 8).trans_eq hr8
    exact_mod_cast hh
  have hk8 : k^8 ≤ l+3 := by
    change (max 4 ⌊r⌋₊)^8 ≤ l+3
    rcases max_choice 4 ⌊r⌋₊ with h|h
    · rw [h]
      exact hl.trans (Nat.le_add_right _ _)
    · rwa [h]
  have hlt : l+3 < (k+1)^8 := by
    have hh : r < (k:ℝ)+1 := (Nat.lt_floor_add_one r).trans_le
      (add_le_add_left (Nat.cast_le.mpr (le_max_right 4 ⌊r⌋₊)) 1)
    have tt := pow_lt_pow_left₀ hh hr (by decide : (8:ℕ) ≠ 0)
    rw [hr8] at tt
    exact_mod_cast tt
  have hk : 4 ≤ k := a_loc_ge_4 l
  refine ⟨?_, (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) k).trans
    (hk8.trans (Nat.le_self_pow (by omega : d ≠ 0) _)), ?_⟩
  · have hkk : 16 ≤ k*k := Nat.mul_le_mul hk hk
    have hh := Nat.mul_le_mul_right (k*k) hk
    have ht : 2*(k*k+4) ≤ k^3 := by rw [pow_succ',pow_two]; omega
    exact ht.trans ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 8)).trans hk8)
  · rw [pow_mul]
    exact Nat.pow_lt_pow_left hlt (by omega)

lemma lamPhi {d l k : ℕ} (hd : 3 ≤ d) (hz : 1 ≤ Z_fn (V d l : ℝ))
    (hk : k ≤ V d l) (hv : V d l < (k+1)^(8*d)) :
    Φ_fn d k ≤ ((8*d+1:ℕ):ℝ)^(d-2) * (Z_fn (V d l:ℝ))^(-chi_exp d) := by
  have hdz : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hχ : chi_exp d ≤ ((d-2 : ℕ) : ℝ) := by
    unfold chi_exp
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    exact div_le_self (by linarith) (by linarith)
  have hratio : Z_fn (V d l:ℝ) ≤ ((8*d+1:ℕ):ℝ) * Z_fn k :=
    UshaScale.ratio (by omega : 1 ≤ 8*d) hk hv
  have hpow := (Real.rpow_le_rpow_of_exponent_le hz hχ).trans
    ((Real.rpow_natCast _ (d-2)).le.trans (pow_le_pow_left₀ (by linarith) hratio _))
  rw [mul_pow] at hpow
  have heq : Φ_fn d k = 1 / Z_fn k^(d-2) := UshaScale.scaledPhi hd k
  have hp := Z_fn_pos (Nat.cast_nonneg k)
  rw [heq, Real.rpow_neg (by linarith : 0 ≤ Z_fn (V d l:ℝ)), ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (by linarith) _), one_mul]
  exact hpow

lemma lamFast {d k : ℕ} (hd : 3 ≤ d) (hk : 4 ≤ k) {β M : ℝ} (hβ : 0 < β) (hm : β ≤ M) :
    (2*(k:ℝ)^2+5)^d * ((2*(d:ℝ)*β)^k / (k.factorial:ℝ)) ≤
    (Real.exp (2^(5*d)*(2*(d:ℝ)*M)) + d) * Φ_fn d k := by
  let δ : ℝ := ((k:ℝ)^(5*d))⁻¹
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hδ : 0 < δ := by unfold δ; positivity
  have hM := hβ.trans_le hm
  have hpow : (k:ℝ)^(5*d) ≤ 1/δ := by simp [δ]
  have tail := UshaReplay.timeTail hk (show (0:ℝ) ≤ 2*d*M by positivity) hδ hpow
  have hphi : Φ_fn d k = 1 / Z_fn k^(d-2) := UshaScale.scaledPhi hd k
  have hp := Z_fn_pos (Nat.cast_nonneg k)
  rw [hphi, one_div, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans ?_ tail
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm (by positivity)) k)
      (by positivity)).trans (le_add_of_nonneg_right (by positivity))) (by positivity)) (by positivity)

lemma lamWitness {d l : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hb : β₀_Q5 d ≤ β)
    (hβ : 0 < β) (hM : β ≤ M) (hd₀ : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (ν : Ω → Equiv.Perm (Lat d)) (hν : ∀ᵐ ω ∂μ, ν ω = πInf bells β hβ hd₀ hRange ω)
    (i : Fin d) (hvol : 2*(a_loc l*a_loc l+4) ≤ l+3) :
    let k := a_loc l
    let D := 4 * (6 * C_win_up d M * Φ_fn d k +
      (2*(k:ℝ)^2+5)^d * ((2*(d:ℝ)*β)^k / (k.factorial:ℝ)))
    |lambda_L d l hd₀ β - μ.real {ω | lamInfinite (ν ω) (lamTip i)}| ≤ D ∧
    |pLong d l k β - μ.real {ω | lamAvoid (ν ω) 0 0}| ≤ D := by
  intro k D
  have hk : 4 ≤ k := a_loc_ge_4 l
  have hpos : ∀ x : Lat d, (x = 0 ∨ x = lamTip i) → ∀ j, (x j).natAbs ≤ 1 := by
    rintro x (rfl|rfl) j
    · simp
    · unfold lamTip
      split <;> simp
  refine lamFinish hd₀ i β μ (contTorusPerm bells β (l+3) hd₀) ν
    (fun P => UshaTail.prob_by_avg hβ hd₀ μ bells hRange hMeas hPois l P)
    (B := 6 * C_win_up d M * Φ_fn d k + (2*(k:ℝ)^2+5)^d *
      ((2*(d:ℝ)*β)^k / (k.factorial:ℝ))) ?_
  intro x z hx hz
  refine lamControl hβ hd₀ μ bells hRange hMeas hPois ν hν hvol x z (hpos x hx) (hpos z hz) ?_
  by_cases he : x = z
  · subst z
    exact UshaPair.late_same hd hb hβ hd₀ μ bells hRange hMeas hPois ν hν k hk hM x
  · refine UshaPair.late_pair hd hb hβ hd₀ μ bells hRange hMeas hPois ν hν k hk hM i x z ?_
    change (x=0 ∧ z=lamTip i) ∨ (x=lamTip i ∧ z=0)
    rcases hx with hx|hx <;> rcases hz with hz|hz
    · exact (he (hx.trans hz.symm)).elim
    · exact Or.inl ⟨hx,hz⟩
    · exact Or.inr ⟨hx,hz⟩
    · exact (he (hx.trans hz.symm)).elim

lemma lambdaRate {d : ℕ} (hd : 3 ≤ d) (M : ℝ) : (by
  classical
  exact (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (l : ℕ) (β : ℝ),
 N ≤ l → 1 < β → β₀_Q5 d ≤ β → β ≤ M →
let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

∀ i : Fin d,
let y : X := fun j => if j = i then 1 else 0
let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
let rho := (μ {ω | one ω ∨ two ω}).toReal
let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal

let _ := (hit, rho, mix)
|lambda_L d l (by omega) β - lam| ≤ C * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ∧
|pLong d l (a_loc l) β - η| ≤ C * (Z_fn (V d l : ℝ)) ^ (-chi_exp d))) := by
  obtain ⟨Nz,hz⟩ := exists_N_Z_fn_ge d hd 1
  let A := Real.exp (2^(5*d)*(2*(d:ℝ)*M)) + d
  let W := 6 * |C_win_up d M| + A
  let H := ((8*d+1:ℕ):ℝ)^(d-2)
  have hA : 0 < A := by unfold A; positivity
  have hW : 0 < W := by unfold W; positivity
  have hH : 0 < H := by unfold H; positivity
  refine ⟨4 * W * H, by positivity, max Nz (4^8), ?_⟩
  intro l β hl h1 hb hm X E tip touches Ω m μ hp bells count hr hmeas hpois quiet step
    π _hπ hpath orbit hit free η i y one two rho mix lam _
  have hβ := zero_lt_one.trans h1
  have hd₀ : 0 < d := by omega
  have ha : ∀ᵐ ω ∂μ, π β ω = πInf bells β hβ hd₀ hr ω :=
    ae_iff.mpr (ae_eq_πInf_of_frozen_spec hβ hd₀ μ bells hr hmeas hpois π
      (hpath β hβ.le le_rfl))
  obtain ⟨hv,hk,ht⟩ := lamBounds hd l ((le_max_right _ _).trans hl)
  have hres := lamWitness hd hb hβ hm hd₀ μ bells hr hmeas hpois (π β) ha i hv
  have hφ := lamPhi hd (hz l ((le_max_left _ _).trans hl)) hk ht
  let k := a_loc l
  have hcost : 4 * (6 * C_win_up d M * Φ_fn d k +
      (2*(k:ℝ)^2+5)^d * ((2*(d:ℝ)*β)^k / (k.factorial:ℝ))) ≤
      4 * W * H * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
    calc
      _ ≤ 4 * (6 * |C_win_up d M| * Φ_fn d k + A * Φ_fn d k) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
            (Φ_fn_pos d (Nat.cast_nonneg k)).le)
          (lamFast hd (a_loc_ge_4 l) hβ hm)) (by norm_num)
      _ = (4 * W) * Φ_fn d k := by rw [← add_mul, ← mul_assoc]
      _ ≤ (4 * W) * (H * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) :=
        mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  exact ⟨hres.1.trans hcost, hres.2.trans hcost⟩

end Usha411

namespace Usha411

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open Finset
open scoped Classical
noncomputable section

lemma prefAbsProd {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    |∏ i, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => hf i

lemma prefDiff {α : Type} [Fintype α] (f g : α → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i, f i) - ∏ i, g i| ≤ ∑ i, |f i - g i| := by
  generalize (univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hb : |∏ j ∈ s, f j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => hf j
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i-g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans ih)

lemma prefU {k : ℕ} {f : Equiv.Perm (Fin k) → ℝ} {c : ℝ}
    (hf : ∀ π, |f π| ≤ c) : |unifK k f| ≤ c := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact (unifK_const k (-c)).symm.le.trans (unifK_mono fun π => (abs_le.mp (hf π)).1)
  · exact (unifK_mono fun π => (abs_le.mp (hf π)).2).trans (unifK_const k c).le

def maskWeight {h : ℕ} (lam : ℝ) (u : Fin h → Bool) : ℝ :=
  ∏ i, if u i then lam else 1 - lam

def maskOf {d l h : ℕ} (R ah : ℕ) (e : Fin h → E d l) (n : ℕ) (w : Fin n → E d l) :
    Fin h → Bool :=
  fun i => decide (isEffBallList d l ah (e i) (subseqIn (edgeBall d l R (e i).1) n w))

lemma prefBall {d l h R ah : ℕ} (hd1 : 1 ≤ d) {a : ℝ} (_ha : 0 ≤ a)
    (e : Fin h → E d l) (hsep : PairSep d l R h e)
    (F : (Fin h → Bool) → ℝ) (hF : ∀ p, |F p| ≤ 1) :
    seqAvg d l a (fun n w => F (maskOf R ah e n w)) =
    ∑ p, maskWeight (lambda_ball d l hd1 R ah a) p * F p := by
  let ind (p : Fin h → Bool) (i : Fin h) (L : List (E d l)) : ℝ :=
    if p i = decide (isEffBallList d l ah (e i) L) then 1 else 0
  let B (i : Fin h) := edgeBall d l R (e i).1
  have hB : Pairwise fun i j => Disjoint (B i) (B j) :=
    fun i j hij => edgeBall_disjoint_of_dist_gt (hsep i j hij)
  have hb (p : Fin h → Bool) (i L) : |ind p i L| ≤ 1 := by unfold ind; split <;> norm_num
  let ψ (p : Fin h → Bool) (n : ℕ) (w : Fin n → E d l) :=
    F p * ∏ i, ind p i (subseqIn (B i) n w)
  have h1 : (fun n w => F (maskOf R ah e n w)) =
      fun n w => ∑ p : Fin h → Bool, ψ p n w := by
    funext n w
    have he (p : Fin h → Bool) :
        ψ p n w = if p = maskOf R ah e n w then F p else 0 := by
      simp only [ψ, ind, prod_boole, mem_univ, forall_const, B,
        show (p = maskOf R ah e n w) = (∀ i, p i = maskOf R ah e n w i) from propext funext_iff,
        maskOf, mul_ite, mul_one, mul_zero]
    simp_rw [he]
    simp
  have hψ (p) (_ : p ∈ univ) (n w) : |ψ p n w| ≤ 1 := by
    unfold ψ
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (prefAbsProd _ fun i => hb _ _ _)).trans (hF p)
  rw [h1, BoxReconnectQ25.seqAvg_sum a univ ψ zero_le_one hψ]
  refine sum_congr rfl fun p _ => ?_
  unfold ψ
  rw [seqAvg_mul_const, seqAvg_fin_disjoint_prod B hB a (ind p) zero_le_one (hb p), mul_comm]
  congr 1
  apply prod_congr rfl
  intro i _
  let A (n : ℕ) (w : Fin n → E d l) : ℝ :=
    if isEffBallList d l ah (e i) (subseqIn (B i) n w) then 1 else 0
  have hA : seqAvg d l a A = lambda_ball d l hd1 R ah a :=
    lambda_ball_eq_any_edge hd1 R ah a (e i)
  cases hi : p i
  · have eqn : (fun n w => ind p i (subseqIn (B i) n w)) =
        fun n w => (1:ℝ) - A n w := by
      funext n w
      unfold ind A
      rw [hi]
      by_cases hh : isEffBallList d l ah (e i) (subseqIn (B i) n w) <;> simp [hh]
    rw [eqn, seqAvg_sub d l a (φ := fun _ _ => 1) (ψ := A) zero_le_one
      (by simp) (by intro n w; unfold A; split <;> norm_num), seqAvg_const, hA]
    simp
  · have eqn : (fun n w => ind p i (subseqIn (B i) n w)) = A := by
      funext n w
      unfold ind A
      rw [hi]
      by_cases hh : isEffBallList d l ah (e i) (subseqIn (B i) n w) <;> simp [hh]
    rw [eqn, hA]
    simp

variable {k h : ℕ}

def pairValue (F : Fin (h+1) → Equiv.Perm (Fin k) → ℝ)
    (u : Fin h → Bool) (p : Fin h → Fin k × Fin k) (π : Equiv.Perm (Fin k)) : ℝ :=
  ∏ j : Fin (h+1), F j (π * (((List.finRange h).take j.val).map
    (fun i => if u i then Equiv.swap (p i).1 (p i).2 else 1)).prod)

def branch (F : Fin (h+1) → Equiv.Perm (Fin k) → ℝ)
    (u : Fin h → Bool) (π : Equiv.Perm (Fin k)) : ℝ :=
  1 / (k : ℝ)^(2*h) * ∑ p, pairValue F u p π

def valMask (F : Fin (h+1) → Equiv.Perm (Fin k) → ℝ)
    (u : Fin h → Bool) : ℝ := unifK k (branch F u)

def pathFold (lam : ℝ) (F : Fin (h+1) → Equiv.Perm (Fin k) → ℝ) :
    Equiv.Perm (Fin k) → ℝ :=
  (List.finRange (h+1)).foldr (fun j (z : Equiv.Perm (Fin k) → ℝ) π =>
    F j π * ((1-lam) * z π + lam * K_op k z π)) (fun _ => 1)

lemma pairSplit {α : Type} [Fintype α] (f : (Fin (h+1) → α) → ℝ) :
    (∑ p, f p) = ∑ y : α, ∑ z : Fin h → α, f (Fin.cons y z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (h+1) => α)).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma pairStep (F : Fin (h+1+1) → Equiv.Perm (Fin k) → ℝ)
    (b : Bool) (u : Fin h → Bool) (q : Fin k × Fin k) (p : Fin h → Fin k × Fin k)
    (π : Equiv.Perm (Fin k)) :
    pairValue F (Fin.cons b u) (Fin.cons q p) π =
    F 0 π * pairValue (fun j => F j.succ) u p
      (π * if b then Equiv.swap q.1 q.2 else 1) := by
  unfold pairValue
  rw [Fin.prod_univ_succ, List.finRange_succ (n := h)]
  simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, mul_one,
    Fin.val_succ, List.take_succ_cons, ← List.map_take, List.map_cons, Fin.cons_zero,
    List.map_map, Function.comp_def, Fin.cons_succ, List.prod_cons, mul_assoc]

lemma branchStep (hk : 1 ≤ k) (F : Fin (h+1+1) → Equiv.Perm (Fin k) → ℝ)
    (b : Bool) (u : Fin h → Bool) (π : Equiv.Perm (Fin k)) :
    branch F (Fin.cons b u) π = F 0 π *
      (if b then K_op k (branch (fun j => F j.succ) u) π
       else branch (fun j => F j.succ) u π) := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  unfold branch
  rw [pairSplit, Nat.mul_add, Nat.mul_one, pow_add]
  simp_rw [pairStep, ← mul_sum]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mul_one, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  · simp only [ite_true, K_op, Fintype.sum_prod_type, ← mul_sum]
    ring

lemma weightStep (lam : ℝ) (b : Bool) (u : Fin h → Bool) :
    maskWeight (h := h+1) lam (Fin.cons b u) = (if b then lam else 1-lam) * maskWeight lam u := by
  unfold maskWeight
  rw [Fin.prod_univ_succ]
  simp

lemma foldStep (lam : ℝ) (F : Fin (h+1+1) → Equiv.Perm (Fin k) → ℝ) (π : Equiv.Perm (Fin k)) :
    pathFold lam F π = F 0 π * ((1-lam)*pathFold lam (fun j => F j.succ) π +
      lam*K_op k (pathFold lam (fun j => F j.succ)) π) := by
  unfold pathFold
  rw [List.finRange_succ (n := h+1), List.foldr_cons, List.foldr_map]

lemma foldStart (hk : 1 ≤ k) (lam : ℝ)
    (F : Fin (0+1) → Equiv.Perm (Fin k) → ℝ) (π : Equiv.Perm (Fin k)) :
    pathFold lam F π = F 0 π := by
  unfold pathFold
  rw [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil,
    K_op_const hk]
  ring

lemma kSumBranch {α : Type} [Fintype α] (c : α → ℝ)
    (g : α → Equiv.Perm (Fin k) → ℝ) (π : Equiv.Perm (Fin k)) :
    K_op k (fun ρ => ∑ i, c i * g i ρ) π = ∑ i, c i * K_op k (g i) π := by
  unfold K_op
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := univ (α := α))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  ring

lemma pathExpand (hk : 1 ≤ k) (lam : ℝ) (F : Fin (h+1) → Equiv.Perm (Fin k) → ℝ) :
    pathFold lam F = fun π => ∑ u, maskWeight lam u * branch F u π := by
  induction h with
  | zero =>
    funext π
    rw [foldStart hk]
    simp [maskWeight, branch, pairValue]
  | succ h ih =>
    funext π
    rw [foldStep, ih, kSumBranch, pairSplit, Fintype.sum_bool]
    simp_rw [weightStep, branchStep hk]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    ring

lemma maskExpand (hk : 1 ≤ k) (lam : ℝ) (F : Fin (h+1) → Equiv.Perm (Fin k) → ℝ) :
    unifK k (pathFold lam F) = ∑ u, maskWeight lam u * valMask F u := by
  rw [pathExpand hk, unifK_sum]
  simp only [unifK_smul, valMask]

lemma pairBound {F : Fin (h+1) → Equiv.Perm (Fin k) → ℝ} (hF : ∀ j π, |F j π| ≤ 1)
    (u : Fin h → Bool) (p : Fin h → Fin k × Fin k) (π : Equiv.Perm (Fin k)) :
    |pairValue F u p π| ≤ 1 := prefAbsProd _ fun _ => hF _ _

lemma pairCard (k h : ℕ) : (Fintype.card (Fin h → Fin k × Fin k) : ℝ) = (k : ℝ) ^ (2*h) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_two, ← pow_mul]
  push_cast
  rfl

lemma valBound (hk : 1 ≤ k) {F : Fin (h+1) → Equiv.Perm (Fin k) → ℝ}
    (hF : ∀ j π, |F j π| ≤ 1) (u : Fin h → Bool) :
    |valMask F u| ≤ 1 := by
  apply prefU
  intro π
  unfold branch
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ)^(2*h))]
  have h1 : |∑ p, pairValue F u p π| ≤ ∑ _ : Fin h → Fin k × Fin k, (1:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => pairBound hF _ _ _)
  rw [sum_const, card_univ, nsmul_eq_mul, pairCard, mul_one] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (one_div_mul_cancel (by positivity))

variable {k m : ℕ}

def apart (u : Fin m → Bool) (p : Fin m → Fin k × Fin k) : Prop :=
  ∀ i j, u i = true → u j = true →
   (i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2) ∧ (p i).1 ≠ (p j).2

lemma pairSame {F : Fin (m+1) → Equiv.Perm (Fin k) → ℝ}
    (hF : ∀ j γ π, F j (γ * π * γ⁻¹) = F j π)
    {u : Fin m → Bool} {p q : Fin m → Fin k × Fin k} (hp : apart u p) (hq : apart u q) :
    unifK k (pairValue F u p) = unifK k (pairValue F u q) := by
  let S := {i : Fin m // u i = true}
  let e := (Fintype.equivFin S).symm
  have pairs (r : Fin m → Fin k × Fin k) (hr : apart u r) :
      Function.Injective (fun i => (r (e i).1).1) ∧
      Function.Injective (fun i => (r (e i).1).2) ∧ ∀ i j, (r (e i).1).1 ≠ (r (e j).1).2 := by
    have d (i j) := hr _ _ (e i).2 (e j).2
    refine ⟨?_, ?_, fun i j => (d i j).2⟩
    · exact fun i j H => e.injective (Subtype.ext (by_contra fun w => ((d i j).1 w).1 H))
    · exact fun i j H => e.injective (Subtype.ext (by_contra fun w => ((d i j).1 w).2 H))
  obtain ⟨a,b,c⟩ := pairs p hp
  obtain ⟨d,f,g⟩ := pairs q hq
  obtain ⟨γ, hγ⟩ := exists_perm_map_disjoint_pairs _ _ _ _ a b c d f g
  have h (i) (hi : u i = true) : γ (p i).1 = (q i).1 ∧ γ (p i).2 = (q i).2 := by
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    simpa only [hj] using hγ j
  have hs (i : Fin m) :
      (if u i then Equiv.swap (q i).1 (q i).2 else 1) =
      MulAut.conj γ (if u i then Equiv.swap (p i).1 (p i).2 else 1) := by
    split
    · rename_i hi
      rw [← (h i hi).1, ← (h i hi).2, Equiv.swap_apply_apply, MulAut.conj_apply]
    · exact (map_one _).symm
  rw [← unifK_conj k γ (pairValue F u q)]
  congr 1
  funext π
  apply prod_congr rfl
  intro j _
  rw [show γ * π * γ⁻¹ = MulAut.conj γ π from rfl]
  have hq' (L : List (Fin m)) :
      (L.map (fun i => if u i then Equiv.swap (q i).1 (q i).2 else 1)).prod =
      MulAut.conj γ (L.map (fun i => if u i then Equiv.swap (p i).1 (p i).2 else 1)).prod := by
    rw [map_list_prod, List.map_map]
    simp_rw [Function.comp_def, hs]
  rw [hq', ← map_mul, MulAut.conj_apply, hF]

lemma pairCollision {F : Fin (m+1) → Equiv.Perm (Fin k) → ℝ}
    (hk : 1 ≤ k) (hF : ∀ j γ π, F j (γ * π * γ⁻¹) = F j π)
    (hbd : ∀ j π, |F j π| ≤ 1) {u : Fin m → Bool} {p : Fin m → Fin k × Fin k}
    (hp : apart u p) :
    |unifK k (pairValue F u p) - valMask F u| ≤ 8*(m:ℝ)^2/k := by
  have hk_pos : (0:ℝ) < k := by positivity
  let flat (e : Fin m → Fin k × Fin k) : Fin m ⊕ Fin m → Fin k := Sum.elim (fun s => (e s).1) (fun s => (e s).2)
  let GoodE : Finset (Fin m → Fin k × Fin k) := univ.filter (fun e => Function.Injective (flat e))
  have hbad_card : ((univ \ GoodE).card : ℝ) ≤ 4 * (m : ℝ) ^ 2 * (k : ℝ) ^ (2 * m) / (k : ℝ) := by
    let flatEquiv : (Fin m → Fin k × Fin k) ≃ (Fin m ⊕ Fin m → Fin k) :=
      { toFun := flat
        invFun := fun g s => (g (Sum.inl s), g (Sum.inr s))
        left_inv := fun e => by funext s; simp [flat]
        right_inv := fun g => by funext x; cases x <;> rfl }
    have hsub : (univ \ GoodE).image flatEquiv ⊆
        ((univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m))).biUnion
          (fun pq => if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅) := by
      intro g hg
      rcases mem_image.mp hg with ⟨e, he, rfl⟩
      have hnot : ¬ Function.Injective (flat e) := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ e, h⟩)
      unfold Function.Injective at hnot; push Not at hnot
      rcases hnot with ⟨p, q, hpq, hne⟩
      refine mem_biUnion.mpr ⟨(p, q), mem_product.mpr ⟨mem_univ p, mem_univ q⟩, ?_⟩
      rw [ite_eq_left hne]; exact mem_filter.mpr ⟨mem_univ _, hpq⟩
    have hpair_card : ∀ p q : Fin m ⊕ Fin m, p ≠ q →
        (univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g p = g q)).card * k = k ^ (2 * m) := by
      intro p q hpq
      have hbij : (univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g p = g q)).card =
          Fintype.card ({ x : Fin m ⊕ Fin m // x ≠ q } → Fin k) := by
        let e1 : { g : Fin m ⊕ Fin m → Fin k // g p = g q } ≃ ({ x : Fin m ⊕ Fin m // x ≠ q } → Fin k) :=
          { toFun := fun g x => g.1 x.1
            invFun := fun h => ⟨fun x => if hx : x = q then h ⟨p, hpq⟩ else h ⟨x, hx⟩, by
              dsimp only; rw [dite_eq_right hpq, dite_eq_left rfl]⟩
            left_inv := fun g => by
              apply Subtype.ext; funext x; dsimp only
              by_cases hx : x = q
              · subst hx; rw [dite_eq_left rfl]; exact g.2
              · rw [dite_eq_right hx]
            right_inv := fun h => by
              funext ⟨x, hx⟩; dsimp only; rw [dite_eq_right hx] }
        rw [← Fintype.card_subtype, Fintype.card_congr e1]
      rw [hbij, Fintype.card_fun, Fintype.card_fin]
      have hsub_card : Fintype.card { x : Fin m ⊕ Fin m // x ≠ q } + 1 = 2 * m := by
        have h1 : Fintype.card { x : Fin m ⊕ Fin m // x ≠ q } = ((univ : Finset (Fin m ⊕ Fin m)).erase q).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [h1, card_erase_of_mem (mem_univ q), card_univ, Fintype.card_sum, Fintype.card_fin]
        have hm1 : 1 ≤ 2 * m := by
          have : 0 < Fintype.card (Fin m ⊕ Fin m) := Fintype.card_pos_iff.mpr ⟨p⟩
          rw [Fintype.card_sum, Fintype.card_fin] at this; omega
        omega
      rw [← pow_succ, hsub_card]
    have hnat_le : (univ \ GoodE).card * k ≤ (2 * m) * (2 * m) * k ^ (2 * m) := by
      have hcard_eq := card_image_of_injective (univ \ GoodE) flatEquiv.injective
      rw [← hcard_eq]
      calc ((univ \ GoodE).image flatEquiv).card * k
          ≤ (((univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m))).biUnion
              (fun pq => if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅)).card * k :=
            Nat.mul_le_mul_right k (card_le_card hsub)
        _ ≤ (∑ pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)),
              (if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅).card) * k :=
            Nat.mul_le_mul_right k card_biUnion_le
        _ = ∑ pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)),
              (if pq.1 ≠ pq.2 then univ.filter (fun g : Fin m ⊕ Fin m → Fin k => g pq.1 = g pq.2) else ∅).card * k :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _pq ∈ (univ : Finset (Fin m ⊕ Fin m)) ×ˢ (univ : Finset (Fin m ⊕ Fin m)), k ^ (2 * m) := by
            apply sum_le_sum; intro pq _
            by_cases hne : pq.1 ≠ pq.2
            · rw [ite_eq_left hne, hpair_card pq.1 pq.2 hne]
            · rw [ite_eq_right hne, card_empty, zero_mul]; exact Nat.zero_le _
        _ = (2 * m) * (2 * m) * k ^ (2 * m) := by
            rw [sum_const, card_product, card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]; ring
    rw [le_div_iff₀ hk_pos]
    have hR : (((univ \ GoodE).card * k : ℕ) : ℝ) ≤ (((2*m)*(2*m)*k^(2*m) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_le
    push_cast at hR
    linarith only [hR]
  let W := fun q => unifK k (pairValue F u q)
  have hW (q) : |W q| ≤ 1 := prefU (pairBound hbd u q)
  have heq (q) (hq : q ∈ GoodE) : W q = W p := by
    apply pairSame hF _ hp
    have hinj := (mem_filter.mp hq).2
    intro i j _ _
    exact ⟨fun hij => ⟨fun h => hij (Sum.inl.inj (hinj h)), fun h => hij (Sum.inr.inj (hinj h))⟩,
      fun h => Sum.inl_ne_inr (hinj h)⟩
  let r := (k:ℝ)^(2*m)
  have hr : 0 < r := by unfold r; positivity
  have hc : 1/r * ∑ _q : Fin m → Fin k × Fin k, W p = W p := by
    rw [sum_const, card_univ, nsmul_eq_mul, pairCard, ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]
  have hv : valMask F u = 1/r * ∑ q, W q := by
    unfold valMask branch W
    rw [unifK_smul, unifK_sum]
  change |W p - valMask F u| ≤ _
  rw [hv, ← hc, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1/r)]
  have hz : ∑ q ∈ GoodE, (W p - W q) = 0 := sum_eq_zero fun q hq => sub_eq_zero.mpr (heq q hq).symm
  rw [← sum_sdiff (subset_univ GoodE), hz, add_zero]
  have hb : |∑ q ∈ univ \ GoodE, (W p - W q)| ≤ ((univ \ GoodE).card:ℝ)*2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := univ \ GoodE) (f := fun q => |W p-W q|) (g := fun _ => (2:ℝ))
       fun q _ => (abs_sub _ _).trans (by linarith [hW p,hW q]))
  calc
    _ ≤ 1/r * ((4*(m:ℝ)^2*r/k)*2) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hbad_card (by norm_num))) (by positivity)
    _ = _ := by field_simp; ring

lemma maxUncut_nonneg {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) :
    0 ≤ maxUncut σ T := by
  unfold maxUncut; positivity


lemma maxUncut_le_one {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) :
    maxUncut σ T ≤ 1 := by
  unfold maxUncut
  rw [div_le_one (Nat.cast_pos.mpr (V_pos d l))]
  have hsup : (Finset.univ.filter (fun v : X d l => ∀ j : Fin k, T j ∉ CyclicFourierFejer.cycleFinset σ v)).sup
      (len d l σ) ≤ V d l :=
    Finset.sup_le fun v _ => (len_spec d l σ v).2.1
  exact_mod_cast hsup


lemma abs_unifK_le {k : ℕ} (f : Equiv.Perm (Fin k) → ℝ) :
    |unifK k f| ≤ unifK k (fun π => |f π|) := by
  unfold unifK; rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

def rawPath {d l h : ℕ} (f : Fin (h+1) → (ℕ → ℝ) → ℝ) (e : Fin h → E d l)
    (σ : Equiv.Perm (X d l)) : ℝ :=
  ∏ j : Fin (h+1), f j (ranks d l (σ *
    (((List.finRange h).take j.val).map (fun i => step d l (e i))).reverse.prod))

lemma rawBound {d l h : ℕ} {f : Fin (h+1) → (ℕ → ℝ) → ℝ}
    (hf : ∀ j x, |f j x| ≤ 1) (e : Fin h → E d l)
    (σ : Equiv.Perm (X d l)) : |rawPath f e σ| ≤ 1 :=
  prefAbsProd _ fun j => hf j _

lemma lowBudget {h : ℕ} (f : Fin (h+1) → (ℕ → ℝ) → ℝ) (c : Fin (h+1) → ℝ) (hs : (∑ j, c j) ≤ 1)
    (hf : ∀ j, 0 ≤ c j ∧ Measurable (f j) ∧ (∀ x, |f j x| ≤ 1) ∧
      ∀ x y (r : ℝ), (∀ i, |x i-y i| ≤ r) → |f j x-f j y| ≤ c j*r) :
    ∀ j, bl (f j) := by
  intro j
  refine ⟨(hf j).2.2.1,fun x y r hxy => ((hf j).2.2.2 x y r hxy).trans ?_⟩
  have hc := (single_le_sum (s := univ) (f := c) (fun i _ => (hf i).1) (mem_univ j)).trans hs
  exact mul_le_of_le_one_left ((abs_nonneg _).trans (hxy 0)) hc

lemma productTransfer {h k : ℕ} (A B : Fin (h+1) → Equiv.Perm (Fin k) → ℝ)
    (c : Fin (h+1) → ℝ) (hs : (∑ j, c j) ≤ 1)
    (hA : ∀ j π, |A j π| ≤ 1) (hB : ∀ j π, |B j π| ≤ 1)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ j, unifK k (fun π => |A j π - B j π|) ≤ c j * D) :
    |unifK k (fun π => ∏ j, A j π) - unifK k (fun π => ∏ j, B j π)| ≤ D := by
  rw [← unifK_sub]
  refine (abs_unifK_le _).trans ((unifK_mono fun π => prefDiff _ _
    (fun j => hA j π) (fun j => hB j π)).trans ?_)
  rw [unifK_sum]
  exact (sum_le_sum fun j _ => h j).trans (by rw [← sum_mul]; exact mul_le_of_le_one_left hD hs)

lemma goodPrefix {d l r k R a_h h : ℕ} (hk1 : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    {η : ℝ} (hη : 0 ≤ η) (f : Fin (h+1) → (ℕ → ℝ) → ℝ) (c : Fin (h+1) → ℝ) (hs : (∑ j, c j) ≤ 1)
    (hf : ∀ j, 0 ≤ c j ∧ Measurable (f j) ∧ (∀ x, |f j x| ≤ 1) ∧
      ∀ x y (r : ℝ), (∀ i, |x i-y i| ≤ r) → |f j x-f j y| ≤ c j*r) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let u := maskOf R a_h e n w
    let F := fun j (π : Equiv.Perm (Fin k)) => f j (fun i => η * ranksK k π i)
    |unifK k (fun τ => rawPath f e (σ * liftPerm T hT τ)) - valMask F u| ≤
      2 * maxUncut σ T + 2 * |cutMass σ T hT - η| +
      2 * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) +
      (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
      (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ) := by
  intro σ T hT u F
  obtain ⟨p,hp,hr⟩ := prefix_geometry hk1 hR hsep hgood hη
  have hFC : ∀ j γ π, F j (γ * π * γ⁻¹) = F j π := by
    intro j γ π
    unfold F
    simp only [ranksK_conj_inv]
  have hFb : ∀ j π, |F j π| ≤ 1 := fun j π => (hf j).2.2.1 _
  have hcol := pairCollision hk1 hFC hFb (u := u) (p := p) hp
  let dvt (π : Equiv.Perm (Fin k)) := (univ : Finset (Fin k)).sup' ⟨⟨0,hk1⟩,mem_univ _⟩
    (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
    (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|)
  let s := segPerm σ T hT
  let ρ (j : Fin (h+1)) := (((List.finRange h).take j.val).map
    (fun i => if u i then Equiv.swap (p i).1 (p i).2 else 1)).prod
  let A (j : Fin (h+1)) (τ : Equiv.Perm (Fin k)) := f j (ranks d l
    ((σ * liftPerm T hT τ) * (((List.finRange h).take j.val).map (fun i => step d l (e i))).reverse.prod))
  let B (j : Fin (h+1)) (τ : Equiv.Perm (Fin k)) := F j (s * τ * ρ j)
  let W := (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))))
  let D := (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
    Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) + W + |cutMass σ T hT - η|
  have hm := maxUncut_nonneg σ T
  have hw : 0 ≤ W := sum_nonneg fun _ _ => add_nonneg (segWeightAt_nonneg _ _ _ _) (segWeightAt_nonneg _ _ _ _)
  have hD : 0 ≤ D := by unfold D; positivity
  have hA : ∀ j τ, |A j τ| ≤ 1 := fun j _ => (hf j).2.2.1 _
  have hB : ∀ j τ, |B j τ| ≤ 1 := fun j _ => hFb j _
  have hh : ∀ j, unifK k (fun τ => |A j τ - B j τ|) ≤ c j * D := by
    intro j
    have hpoint (τ) :
        |A j τ - B j τ| ≤ c j * ((h:ℝ)*(a_h:ℝ)/V d l + maxUncut σ T + dvt (s * τ * ρ j) + W +
          |cutMass σ T hT - η|) :=
      (hf j).2.2.2 _ _ _ (hr j τ)
    refine (unifK_mono hpoint).trans ?_
    rw [unifK_smul]
    apply mul_le_mul_of_nonneg_left _ (hf j).1
    simp_rw [unifK_add, unifK_const]
    rw [unifK_mul_left k s (fun π => dvt (π * ρ j)), unifK_mul_right k (ρ j) dvt]
    have hv : unifK k dvt ≤ Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) :=
      unifK_max_cycle_dev_le hk1 (segWeight σ T hT)
    unfold D
    linarith only [hv]
  have h1 := productTransfer A B c hs hA hB hD hh
  have he : unifK k (fun π => ∏ j, B j π) = unifK k (pairValue F u p) :=
    unifK_mul_left k s (pairValue F u p)
  rw [he] at h1
  refine (abs_sub_le _ (unifK k (pairValue F u p)) _).trans ((add_le_add h1 hcol).trans ?_)
  unfold D W
  linarith [abs_nonneg (cutMass σ T hT - η), Real.sqrt_nonneg (∑ j : Fin k, (segWeight σ T hT j)^2)]

lemma seqTransfer {d l : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (φ ψ : ∀ n : ℕ, (Fin n → E d l) → ℝ)
    (b : ∀ n : ℕ, (Fin n → E d l) → ℝ)
    (D : Equiv.Perm (X d l) → ℝ)
    (hφ : ∀ n e, |φ n e| ≤ 1) (hψ : ∀ n e, |ψ n e| ≤ 1)
    (hb : ∀ n e, |b n e| ≤ 1)
    (h : ∀ n e, |φ n e - ψ n e| ≤ 2 * b n e + D (net d l n e)) :
    |seqAvg d l a φ - seqAvg d l a ψ| ≤ 2 * seqAvg d l a b + avg d l a D := by
  let B := ∑ σ, |D σ|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hD (σ) : |D σ| ≤ B := single_le_sum (f := fun σ => |D σ|) (fun _ _ => abs_nonneg _) (mem_univ σ)
  have h2 (n e) : |2 * b n e| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by norm_num) (hb n e)
  have hsum (n e) : |2*b n e+D (net d l n e)| ≤ 2+B :=
    (abs_add_le _ _).trans (add_le_add (h2 _ _) (hD _))
  have h3 (n e) : |φ n e - ψ n e| ≤ 2+B :=
    (abs_sub _ _).trans (by linarith only [hφ n e, hψ n e, hB])
  have h4 : seqAvg d l a (fun n e => 2*b n e + D (net d l n e)) =
      2*seqAvg d l a b + avg d l a D := by
    rw [seqAvg_add d l a (φ := fun n e => 2*b n e) (ψ := fun n e => D (net d l n e))
      (B := 2+B) (by positivity) (fun n e => le_add_of_le_of_nonneg (h2 n e) hB)
      (fun n e => le_add_of_nonneg_of_le (by norm_num) (hD _)), seqAvg_mul_const]
    rfl
  rw [← h4]
  apply abs_sub_le_iff.mpr
  constructor
  · rw [← seqAvg_sub d l a zero_le_one hφ hψ]
    exact seqAvg_le_seqAvg d l ha (by positivity) h3 hsum fun n e =>
      (le_abs_self _).trans (h n e)
  · rw [← seqAvg_sub d l a zero_le_one hψ hφ]
    exact seqAvg_le_seqAvg d l ha (B := 2+B) (by positivity)
      (fun n e => by rw [abs_sub_comm]; exact h3 n e) hsum
      fun n e => (le_abs_self _).trans (by rw [abs_sub_comm]; exact h n e)

open CycleWindowQ14

lemma fixedPrefix {d l h : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : (h : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4)
    (f : Fin (h+1) → (ℕ → ℝ) → ℝ) (c : Fin (h+1) → ℝ) (hs : (∑ j, c j) ≤ 1)
    (hf : ∀ j, 0 ≤ c j ∧ Measurable (f j) ∧ (∀ x, |f j x| ≤ 1) ∧
      ∀ x y (r : ℝ), (∀ i, |x i-y i| ≤ r) → |f j x-f j y| ≤ c j*r) :
    let r := r_param d l
    let k := k_param d l
    let R := R_ball_param l
    let ah := a_loc l
    let lam := lambda_ball d l (by omega) R ah a
    let η := eta_L d l a
    let F_K := fun j (π : Equiv.Perm (Fin k)) => f j (fun i => η * ranksK k π i)
    |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ =>
        unifK k (fun τ => rawPath f e (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))))) -
      unifK k (pathFold lam F_K)| ≤
      (12 * C_p + 14) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
  intro r k R ah lam η F_K
  change (h : ℝ) ≤ Real.sqrt (k : ℝ) / 4 at hh
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hη0 : 0 ≤ η := by linarith [spec.heta_lo]
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hinv_k_le : 1 / (k : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.mul_self_sqrt hk_pos.le]
    exact div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hsq
  have h4h2_le : 4 * (h : ℝ) ^ 2 / (k : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have h4h : 4 * (h : ℝ) ≤ Real.sqrt (k : ℝ) := by linarith only [hh]
    have hstep : 4 * (h : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith only [h4h, hksq, hsqrtk_pos]
    rw [div_le_div_iff₀ hk_pos hsqrtk_pos]
    nlinarith only [hstep, Nat.cast_nonneg (α := ℝ) h]
  have hΦ_bd : ∀ p, |valMask F_K p| ≤ 1 := valBound hk1 fun j π => (hf j).2.2.1 _
  set B_2 : ℝ := unifK k (pathFold lam F_K)
  have hB2_bd : |B_2| ≤ 1 := absFold hk1 lam η (lambda_ball_bounds hd1 R ah ha0).1
    spec.hlam_hi hη0 spec.heta_hi f (lowBudget f c hs hf)
  let ψ_real (z : X d l) (t : BoxInj d l r k) (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    unifK k (fun τ => rawPath f e (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))
  have hψ_bd : ∀ z t e σ, |ψ_real z t e σ| ≤ 1 :=
    fun _ _ _ _ => prefU fun _ => rawBound (fun j => (hf j).2.2.1) _ _
  have hper_e : ∀ z t e,
      |avg d l a (ψ_real z t e) - B_2| ≤
      2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
      2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
      2 * avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
      2 * avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
      2 * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
      ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ)) := by
    intro z t e
    let sat (σ : Equiv.Perm (X d l)) : ℝ := ∑ i : Fin h,
      (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
       segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))
    have hsat_nn : ∀ σ, 0 ≤ sat σ := fun σ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (segWeightAt_nonneg _ _ _ _) (segWeightAt_nonneg _ _ _ _)
    by_cases hsep : PairSep d l R h e
    · rw [ite_eq_left hsep, mul_zero, zero_add]
      have hB2_eq : B_2 = seqAvg d l a (fun n w => valMask F_K (maskOf R ah e n w)) :=
        (maskExpand hk1 lam F_K).trans (prefBall hd1 ha0 e hsep _ hΦ_bd).symm
      rw [hB2_eq, avg_eq_seqAvg]
      let D (σ : Equiv.Perm (X d l)) :=
        2 * maxUncut σ (shiftedCut t z) +
        2 * |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η| +
        2 * Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
        sat σ + ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ)^2/k)
      have hpt : ∀ n w, |ψ_real z t e (net d l n w) - valMask F_K (maskOf R ah e n w)| ≤
          2 * (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) + D (net d l n w) := by
        intro n w
        by_cases hg : GoodH d l r k R ah h z t e n w
        · rw [ite_eq_left hg, mul_zero, zero_add]
          unfold D
          rw [← add_assoc]
          exact goodPrefix hk1 spec.hR_ge8 hsep hg hη0 f c hs hf
        · rw [ite_eq_right hg, mul_one]
          have hnn : 0 ≤ D (net d l n w) := by
            have hmu' := maxUncut_nonneg (net d l n w) (shiftedCut t z)
            have := hsat_nn (net d l n w)
            unfold D
            positivity
          exact (abs_sub _ _).trans (by
            linarith only [hψ_bd z t e (net d l n w), hΦ_bd (maskOf R ah e n w), hnn])
      refine (seqTransfer ha0 (fun n w => ψ_real z t e (net d l n w))
        (fun n w => valMask F_K (maskOf R ah e n w))
        (fun n w => if GoodH d l r k R ah h z t e n w then (0:ℝ) else 1) D
        (fun _ _ => hψ_bd z t e _) (fun _ _ => hΦ_bd _) (by intros; split <;> norm_num) hpt).trans_eq ?_
      unfold D
      simp only [avg_add, avg_mul_const, avg_const, add_assoc, sat]
    · rw [ite_eq_right hsep, mul_one]
      have h2 : |avg d l a (ψ_real z t e) - B_2| ≤ 2 := by
        have havg_bd : |avg d l a (ψ_real z t e)| ≤ 1 :=
          (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) (hψ_bd z t e)).trans_eq (avg_const d l a 1))
        linarith [abs_sub (avg d l a (ψ_real z t e)) B_2]
      have hnn_good : 0 ≤ seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) := by
        calc (0 : ℝ) = seqAvg d l a (fun _ _ => 0) := (seqAvg_const d l a 0).symm
          _ ≤ _ := seqAvg_le_seqAvg d l ha0 (B := 1) zero_le_one (fun _ _ => by simp)
              (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      have hnn_mu : 0 ≤ avg d l a (fun σ => maxUncut σ (shiftedCut t z)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
      have hnn_cm : 0 ≤ avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => abs_nonneg _
      have hnn_rt : 0 ≤ avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ fun _ => Real.sqrt_nonneg _
      have hnn_sat : 0 ≤ avg d l a sat := by
        calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
          _ ≤ _ := avg_mono d l a ha0 _ _ hsat_nn
      have hnn_rem : 0 ≤ (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ) := by positivity
      linarith
  -- Average `hper_e` over `(z, t, e)`:
  have hconst_B2 : B_2 = boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun _ => B_2)) := by
    rw [edgeAvg_const d l h hd1, boxCutAvg_const spec.hr_le spec.hkr]
  rw [hconst_B2, ← boxCutAvg_sub]
  have hsep_bd : edgeAvg d l h (fun e =>
      if PairSep d l R h e then (0 : ℝ) else 1) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    calc edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1)
        ≤ (h : ℝ) ^ 2 * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := edgeAvg_not_pairSep_le hd1
      _ ≤ (h : ℝ) ^ 2 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hball_ovl (sq_nonneg _)
      _ = (h : ℝ) ^ 2 / (k : ℝ) := by ring
      _ ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
          have hnn : 0 ≤ (h : ℝ) ^ 2 / (k : ℝ) := by positivity
          have h4eq : 4 * (h : ℝ) ^ 2 / (k : ℝ) = 4 * ((h : ℝ) ^ 2 / (k : ℝ)) := by ring
          linarith only [h4h2_le, hnn, h4eq]
  have hCp_nn : 0 ≤ C_p := by
    have h0 : (0 : ℝ) ≤ boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) := by
      calc (0 : ℝ) = boxCutAvg d l r k (fun _ _ => 0) := (boxCutAvg_const spec.hr_le spec.hkr 0).symm
        _ ≤ _ := boxCutAvg_mono fun z t => by
            calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
              _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
    have h1 : (0 : ℝ) ≤ C_p / Real.sqrt (k : ℝ) := h0.trans spec.huncut
    by_contra hc; push Not at hc
    have hneg : C_p / Real.sqrt (k : ℝ) < 0 := div_neg_of_neg_of_pos hc hsqrtk_pos
    linarith only [h1, hneg]
  have hsat_avg : boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
      avg d l a (fun σ => ∑ i : Fin h,
        (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
         segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) ≤
      2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hzt : ∀ (z : X d l) (t : BoxInj d l r k), edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
        (2 * (h : ℝ)) * avg d l a (fun σ =>
          ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := fun z t => by
      have hcomm : edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) =
          avg d l a (fun σ => edgeAvg d l h (fun e => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i))))) := by
        unfold edgeAvg; rw [← avg_sum, ← avg_mul_const]
      rw [hcomm, ← avg_mul_const]
      apply congrArg (avg d l a); funext σ
      exact edgeAvg_sum_segWeightAt hd1 σ (shiftedCut t z) (shiftedCut_injective t z)
    simp_rw [hzt]; rw [boxCutAvg_smul]
    calc (2 * (h : ℝ)) * boxCutAvg d l r k (fun z t => avg d l a _)
        ≤ (2 * (h : ℝ)) * (C_p / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hwsq (by positivity)
      _ = (2 * C_p * (h : ℝ)) * (1 / (k : ℝ)) := by ring
      _ ≤ (2 * C_p * (h : ℝ)) * (1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_k_le (by positivity)
      _ = 2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  have hgood_bd := prob_not_goodH_le hd ha0 spec hh
  have hineff_bd : (h : ℝ) * (ah : ℝ) / (V d l : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    calc (h : ℝ) * (ah : ℝ) / (V d l : ℝ)
        = (h : ℝ) * ((ah : ℝ) / (V d l : ℝ)) := by ring
      _ ≤ (h : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hineff_shift (Nat.cast_nonneg h)
      _ ≤ (h : ℝ) * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hinv_k_le (Nat.cast_nonneg h)
      _ = (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  calc |boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (ψ_real z t e)) -
          edgeAvg d l h (fun _ => B_2))|
      ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => |avg d l a (ψ_real z t e) - B_2|)) := by
        refine (boxCutAvg_abs_le _).trans (boxCutAvg_mono fun z t => ?_)
        rw [← edgeAvg_sub]; exact edgeAvg_abs_le _
    _ ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          2 * (if PairSep d l R h e then (0 : ℝ) else 1) +
          2 * seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) +
          2 * avg d l a (fun σ => maxUncut σ (shiftedCut t z)) +
          2 * avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|) +
          2 * avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
          avg d l a (fun σ => ∑ i : Fin h,
            (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
             segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))) +
          ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ)))) :=
        boxCutAvg_mono fun z t => edgeAvg_mono (hper_e z t)
    _ = 2 * edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1) +
        2 * boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) +
        2 * boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
          Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (fun σ => ∑ i : Fin h,
          (segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (e i).1 +
           segWeightAt σ (shiftedCut t z) (shiftedCut_injective t z) (edgeEnd2 (e i)))))) +
        ((h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ)) := by
        have hr_le : r ≤ l + 3 := spec.hr_le
        have hkr : k ≤ r ^ d := spec.hkr
        simp only [edgeAvg_add, edgeAvg_smul, edgeAvg_const d l h hd1]
        simp only [boxCutAvg_add, boxCutAvg_smul, boxCutAvg_const hr_le hkr]
    _ ≤ 2 * ((h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * ((2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * (C_p / Real.sqrt (k : ℝ)) +
        2 * C_p * (h : ℝ) / Real.sqrt (k : ℝ) +
        ((h : ℝ) / Real.sqrt (k : ℝ) + 2 * (h : ℝ) / Real.sqrt (k : ℝ)) := by
        have h1 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) ≤ C_p / Real.sqrt (k : ℝ) := spec.huncut
        have h2 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) ≤ C_p / Real.sqrt (k : ℝ) := spec.hmass
        have h3 : boxCutAvg d l r k (fun z t => avg d l a (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) ≤ C_p / Real.sqrt (k : ℝ) := spec.hsqrt_wsq
        change boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) ≤ (2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ) at hgood_bd
        linarith only [hsep_bd, hgood_bd, h1, h2, h3, hsat_avg, hineff_bd, h4h2_le, show 8 * (h : ℝ)^2 / k = 2 * (4 * (h : ℝ)^2 / k) by ring, show 2 * (h:ℝ) / Real.sqrt k = 2 * ((h:ℝ) / Real.sqrt k) by ring]
    _ = (6 * C_p + (6 * C_p + 13) * (h : ℝ)) / Real.sqrt (k : ℝ) := by ring
    _ ≤ (12 * C_p + 14) * (1 + (h : ℝ)) / Real.sqrt (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) h]

open CycleWindowQ14

lemma reconAvg {d l h k : ℕ} (a : ℝ)
    (T : Fin k → X d l) (hT : Function.Injective T)
    (g : (Fin h → E d l) → Equiv.Perm (X d l) → ℝ) :
    unifK k (fun τ => avg d l a (fun σ => edgeAvg d l h (fun e => g e (σ * liftPerm T hT τ)))) =
    edgeAvg d l h (fun e => avg d l a (fun σ => unifK k (fun τ => g e (σ * liftPerm T hT τ)))) := by
  unfold edgeAvg
  simp only [avg_mul_const, avg_sum, unifK_smul, unifK_sum]
  unfold unifK
  simp only [avg_mul_const, avg_sum]

lemma jointPrefix {d l h : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : (h : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4)
    (f : Fin (h+1) → (ℕ → ℝ) → ℝ) (c : Fin (h+1) → ℝ) (hs : (∑ j, c j) ≤ 1)
    (hf : ∀ j, 0 ≤ c j ∧ Measurable (f j) ∧ (∀ x, |f j x| ≤ 1) ∧
      ∀ x y (r : ℝ), (∀ i, |x i-y i| ≤ r) → |f j x-f j y| ≤ c j*r) :
    let k := k_param d l
    let lam := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
    let η := eta_L d l a
    |avg d l a (fun σ =>
       (∑ e : Fin h → E d l, ∏ j : Fin (h+1), f j (ranks d l
        ((((List.finRange h).take j.val).map (fun i => step d l (e i))).reverse.prod * σ))) /
        ((d:ℝ)*V d l)^h) -
     unifK k ((List.finRange (h+1)).foldr (fun j (u : Equiv.Perm (Fin k) → ℝ) π =>
      f j (fun i => η * ranksK k π i) * ((1-lam)*u π + lam*K_op k u π)) (fun _ => 1))| ≤
    (14 * C_p + 30) * (1 + (h:ℝ)) / Real.sqrt (k:ℝ) := by
  intro k lam η
  let r := r_param d l
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hsqrtk_pos : 0 < Real.sqrt (k:ℝ) := by positivity
  have hCp_nn : 0 ≤ C_p := by
    have h0 : (0 : ℝ) ≤ boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) := by
      calc (0 : ℝ) = boxCutAvg d l r k (fun _ _ => 0) := (boxCutAvg_const spec.hr_le spec.hkr 0).symm
        _ ≤ _ := boxCutAvg_mono fun z t => by
            calc (0 : ℝ) = avg d l a (fun _ => 0) := (avg_const d l a 0).symm
              _ ≤ _ := avg_mono d l a ha0 _ _ fun σ => maxUncut_nonneg _ _
    have h1 : (0 : ℝ) ≤ C_p / Real.sqrt (k : ℝ) := h0.trans spec.huncut
    by_contra hc; push Not at hc
    have hneg : C_p / Real.sqrt (k : ℝ) < 0 := div_neg_of_neg_of_pos hc hsqrtk_pos
    linarith only [h1, hneg]
  let G (σ : Equiv.Perm (X d l)) := edgeAvg d l h (fun e => rawPath f e σ)
  have hG (σ) : |G σ| ≤ 1 :=
    edgeAvg_le_of_bound hd1 fun _ => rawBound (fun j => (hf j).2.2.1) _ _
  have eqG : (fun σ =>
      (∑ e : Fin h → E d l, ∏ j : Fin (h+1), f j (ranks d l
        ((((List.finRange h).take j.val).map (fun i => step d l (e i))).reverse.prod * σ))) /
        ((d:ℝ)*V d l)^h) = G := by
    funext σ
    unfold G edgeAvg rawPath
    rw [card_E, Nat.cast_mul, one_div, div_eq_inv_mul]
    refine congrArg (fun x : ℝ => (((d:ℝ)*V d l)^h)⁻¹ * x) ?_
    exact sum_congr rfl fun e _ => prod_congr rfl fun j _ =>
      congrArg (f j) (ranks_mul_comm d l σ _)
  rw [eqG]
  have hq : |boxCutAvg d l r k (fun z t => unifK k (fun τ =>
      avg d l a (fun σ => G (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)))) -
      avg d l a G| ≤ 3 / Real.sqrt (k:ℝ) := spec.hQ25 G hG
  rw [abs_sub_comm] at hq
  have hfix := fixedPrefix hd ha0 spec hh f c hs hf
  have hq' : |avg d l a G - boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
      avg d l a (fun σ => unifK k (fun τ =>
        rawPath f e (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)))))| ≤
      3 / Real.sqrt (k:ℝ) := by
    unfold G at hq
    simp_rw [reconAvg] at hq
    exact hq
  refine (abs_sub_le _ _ _).trans ((add_le_add hq' hfix).trans ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

end
end Usha411

namespace Usha411

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical

lemma topJoint {d l n : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha0 : 0 ≤ a)
    (f : Fin (n+1) → (ℕ → ℝ) → ℝ) (hf : ∀ j, bl (f j)) :
    |avg d l a (fun σ =>
       (∑ e : Fin n → E d l, ∏ j : Fin (n+1), f j (ranks d l
        ((((List.finRange n).take j.val).map (fun i => step d l (e i))).reverse.prod * σ))) /
        ((d:ℝ)*V d l)^n)| ≤ 1 := by
  refine (avg_abs_le d l ha0 _).trans (avg_le_const d l a 1 ha0 _ ?_)
  intro σ
  have h1 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : 0 < (V d l:ℝ) := Nat.cast_pos.mpr (V_pos d l)
  rw [abs_div, abs_of_pos (by positivity : 0 < ((d:ℝ)*V d l)^n), div_le_iff₀ (by positivity), one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (1:ℝ)) ?_).trans_eq ?_)
  · intro e _
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => (hf j).1 _
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_E]
    simp

lemma topIdeal {n : ℕ} {I : ℝ}
    (h : ∀ k : ℕ, 16 ≤ k → (n:ℝ) ≤ Real.sqrt (k:ℝ)/4 →
      ∃ v : ℝ, |v| ≤ 1 ∧ |v-I| ≤ 27 * (1+(n:ℝ))/Real.sqrt (k:ℝ)) : |I| ≤ 2 := by
  let r := 27*(1+n)
  have hr : (r:ℝ) = 27*(1+(n:ℝ)) := by simp [r]
  have hr' : 27 ≤ r := by unfold r; omega
  have hs : Real.sqrt ((r^2:ℕ):ℝ) = 27*(1+(n:ℝ)) := by
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity), hr]
  obtain ⟨v,hv,he⟩ := h (r^2) (by nlinarith) (by rw [hs]; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [hs, div_self (by positivity), abs_sub_comm] at he
  linarith [abs_sub_abs_le_abs_sub I v]

lemma topJoin {J B A I P L T R s w : ℝ} (hw : 0 ≤ w) (e u v g m : ℝ)
    (hJ : |J-B| ≤ (14*P+30)*w/s)
    (hB : |B-A| ≤ w*(|e-u|+2*|g-m|))
    (hA : |A-I| ≤ 27*w/s)
    (hη : |e-v| ≤ T*R) (hp : |v-u| ≤ L*R) (hlam : |g-m| ≤ 1/s + L*R) :
    |J-I| ≤ (14*P+59)*w/s + w*((T+3*L)*R) := by
  have h := (abs_sub_le e v u).trans (add_le_add hη hp)
  refine (abs_sub_le J B I).trans ((add_le_add hJ
    ((abs_sub_le B A I).trans (add_le_add (hB.trans
      (mul_le_mul_of_nonneg_left (add_le_add h
        (mul_le_mul_of_nonneg_left hlam (by norm_num))) hw)) hA))).trans_eq ?_)
  ring

lemma topUniform (d N : ℕ) {P A : ℝ} (hP : 0 < P) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l n : ℕ) (J I : ℝ),
    let R := Z_fn (V d l:ℝ) ^ (-chi_exp d)
    let s := Real.sqrt (k_param d l:ℝ)
    |J| ≤ 1 → |I| ≤ 2 →
    (N ≤ l → 1/s ≤ P*R ∧ ((n:ℝ) ≤ s/4 →
      |J-I| ≤ (14*P+59)*(1+(n:ℝ))/s + (1+(n:ℝ))*(A*R))) →
    |J-I| ≤ C*(1+(n:ℝ))*R := by
  let F (l : ℕ) := Z_fn (V d l:ℝ) ^ (-chi_exp d)
  have hf (l) : 0 < F l := Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg _)) _
  let D := (14*P+59)*P+A
  let B := ∑ i ∈ Finset.range N, 3 / F i
  have hd : 0 < D := by unfold D; positivity
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => div_nonneg (by norm_num) (hf i).le
  refine ⟨max B D, hd.trans_le (le_max_right _ _), ?_⟩
  intro l n J I R s hJ hI h
  have hr : 0 < R := hf l
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have ht := (abs_sub J I).trans ((add_le_add hJ hI).trans_eq (by norm_num : (1:ℝ)+2=3))
  by_cases hl : N ≤ l
  · obtain ⟨hi,hh⟩ := h hl
    refine le_trans (b := D*(1+(n:ℝ))*R) ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by positivity)) hr.le)
    by_cases hns : (n:ℝ) ≤ s/4
    · refine (hh hns).trans ?_
      rw [show (14*P+59)*(1+(n:ℝ))/s = (14*P+59)*(1+(n:ℝ))*(1/s) by ring]
      refine (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) le_rfl).trans_eq ?_
      unfold D
      ring
    · have hs : 0 < s := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (by
        have := k_param_ge_16 d l; omega))
      calc
        _ ≤ 3 := ht
        _ ≤ (12*(1+(n:ℝ)))*(1/s) := by
          rw [← mul_div_assoc, le_div_iff₀ hs]
          linarith
        _ ≤ (12*(1+(n:ℝ)))*(P*R) := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = (12*P)*(1+(n:ℝ))*R := by ring
        _ ≤ _ := by
          have hdp : 12*P ≤ D := by unfold D; nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            hdp (by positivity)) hr.le
  · have hm : 3/R ≤ B := Finset.single_le_sum (f := fun i => 3/F i)
      (fun i _ => div_nonneg (by norm_num) (hf i).le) (Finset.mem_range.mpr (lt_of_not_ge hl))
    exact ht.trans ((div_le_iff₀ hr).mp (hm.trans ((le_max_left B D).trans
      (le_mul_of_one_le_right (hb.trans (le_max_left _ _)) (by linarith)))))

lemma topBall {d l : ℕ} {a M P c : ℝ} {hd : 3 ≤ d}
    (h : WindowParamsSpec d l hd a M P c) (ha : 0 ≤ a) :
    |lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a -
      lambda_L d l (by omega) a| ≤ 1/Real.sqrt (k_param d l : ℝ) := by
  have hk : 1 ≤ (k_param d l:ℝ) := by exact_mod_cast (show 1 ≤ k_param d l by
    have := h.hk_ge16; omega)
  have hs : Real.sqrt (k_param d l:ℝ) ≤ k_param d l :=
    (Real.sqrt_le_left (zero_le_one.trans hk)).mpr (le_self_pow₀ hk (by decide))
  exact ((abs_lambda_ball_sub_lambda_L_le (by omega) ha h.hfit).trans h.hball_err).trans
    (one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (zero_lt_one.trans_le hk)) hs)

end Usha411

section

open Usha411
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical


theorem Conjectures.EdgePublic.TothQuantitativePrefixLaw : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C : ℝ, 0 < C ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

∀ i : Fin d,
let y : X := fun j => if j = i then 1 else 0
let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
let rho := (μ {ω | one ω ∨ two ω}).toReal
let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
let K := fun (f : Y → ℝ) (x : Y) =>
 ∑' i, ∑' j, x i*x j*(if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k)))
let H := fun (t : ℝ) (f : Y → ℝ) (x : Y) =>
 Real.exp (-t) * ∑' j : ℕ, t^j / (j.factorial : ℝ) * (K^[j] f) x
let mean := fun (f : Y → ℝ) => ∫ θ, f (P θ) ∂ν
let cov := fun (t : ℝ) (f g : Y → ℝ) =>
 mean (fun x => (f x-mean f)*(H t g x-mean g))

let joint := fun (l n : ℕ) (s : ℝ) (f : Fin (n+1) → Y → ℝ) =>
 avg l s (fun σ =>
 ((∑ e : Fin n → E l, ∏ j : Fin (n+1), f j (ranks l
  ((((List.finRange n).take j.val).map (fun i => step l (e i))).reverse.prod*σ))) /
  ((d:ℝ)*V l)^n))
let ideal := fun (n : ℕ) (f : Fin (n+1) → Y → ℝ) =>
 mean ((List.finRange (n+1)).foldr (fun j (u : Y → ℝ) => fun x =>
 f j (fun k => η*x k)*((1-lam)*u x+lam*K u x)) (fun _ => 1))

let Z := fun t : ℝ => Real.log (Real.exp 1+t)/Real.log (Real.log (Real.exp (Real.exp 1)+t))
let χ := ((d:ℝ)-2)/(2*((d:ℝ)+2))
let Φ := fun t : ℝ => (Z t)^(2-(d:ℝ))

∀ (l n : ℕ) (f : Fin (n+1) → Y → ℝ) (a : Fin (n+1) → ℝ),
 (∑ j, a j) ≤ 1 →
 (∀ j, 0 ≤ a j ∧ Measurable (f j) ∧ (∀ x, |f j x| ≤ 1) ∧
  ∀ x y (r : ℝ), (∀ i, |x i-y i| ≤ r) → |f j x-f j y| ≤ a j*r) →
 |joint l n β f-ideal n f| ≤ C*(1+(n:ℝ))*(Z (V l))^(-χ))) := by
  classical
  intro d hd
  obtain ⟨b,hb,hw⟩ := exists_window_params_spec hd
  have hb' : 1 < b := by linarith [sixteen_le_β₀_Q5 d]
  refine ⟨b,hb',?_⟩
  intro M hM
  obtain ⟨P₀,c,N₀,hP₀,hc,_,hsp⟩ := hw hM
  obtain ⟨L,hL,N₁,hla⟩ := lambdaRate hd M
  obtain ⟨T,hT,N₂,het⟩ := etaWindow hd M
  obtain ⟨C,hC,hfin⟩ := topUniform d (N₀+N₁+N₂) hP₀ (by positivity : 0 < T+3*L)
  refine ⟨C,hC,?_⟩
  intro β hbβ hβM X₀ E₀ tip touches Ω m μ hμ bells count hr hm hp quiet st
    π hπ hpath orbit hit free η i y one two rho mix lam
    X₁ E₁ V₁ st₁ net₁ avg₁ len₁ above₁ ranks₁
    Θ ms ν hν U P hU hP hu hlaw hs Y₁ sort K H mean cov joint ideal Z χ Φ
    l n f a ha hf
  have hβ := hb'.trans_le hbβ
  have hb0 : β₀_Q5 d ≤ β := by linarith only [hb,hbβ]
  have hz := (zero_lt_one.trans hβ).le
  have he : 0 ≤ η := ENNReal.toReal_nonneg
  have he' : η ≤ 1 := measureReal_le_one
  have hl : 0 ≤ lam := ENNReal.toReal_nonneg
  have hl' : lam ≤ 1 := measureReal_le_one
  have hbl (j) : bl (f j) := by
    have hj : a j ≤ 1 := (Finset.single_le_sum (f := a)
      (fun i _ => (hf i).1) (Finset.mem_univ j)).trans ha
    exact ⟨(hf j).2.2.1,fun x y r h =>
      ((hf j).2.2.2 x y r h).trans (mul_le_of_le_one_left ((abs_nonneg _).trans (h 0)) hj)⟩
  have hid (k : ℕ) (hk : 16 ≤ k) (hn : (n:ℝ) ≤ Real.sqrt (k:ℝ)/4) :=
    prefixIdeal k hk lam hl hl' η he he' n hn f a ha hf Θ ν U P hU hP hu hlaw hs
  refine hfin l n (joint l n β f) (ideal n f) (topJoint (l := l) hd hz f hbl) ?_ ?_
  · apply topIdeal (n := n)
    intro k hk hn
    exact ⟨_, absFold (k := k) (by omega) lam η hl hl' he he' f hbl, hid k hk hn⟩
  intro hN
  have spec := hsp l β (by omega) hbβ hβM
  refine ⟨spec.hinv_sqrt_k,?_⟩
  intro hn
  obtain ⟨hla',heta'⟩ := hla l β (by omega) hβ hb0 hβM Ω μ bells hr hm hp π hπ hpath i
  have hj := jointPrefix hd hz spec hn f a ha hf
  have hh := changeFold (k := k_param d l) (by have := spec.hk_ge16; omega)
    _ lam _ η (hc.le.trans spec.hlam_lo) spec.hlam_hi hl hl'
    ((by norm_num : (0:ℝ) ≤ 1/4).trans spec.heta_lo) spec.heta_hi he he' f hbl
  exact topJoin (by positivity : 0 ≤ 1+(n:ℝ)) _ η _ _ lam hj hh
    (hid _ spec.hk_ge16 hn) (het l β (by omega) hβ hb0 hβM) heta'
    ((abs_sub_le _ _ _).trans (add_le_add (topBall spec hz) hla'))

end
