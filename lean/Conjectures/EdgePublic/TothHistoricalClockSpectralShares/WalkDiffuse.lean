import Conjectures.EdgePublic.TothHiddenClockThreshold.HistPairPoint
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkNear
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkMark

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach Proofs contributors, Conjectures.EdgePublic.TothHiddenClockThreshold.
Consolidated SepHop SepSeq SepRoots SepPair SepFinite SepApprox Diffuse and removed unused dependencies to avoid conflicting namespace declarations.
-/

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l h R K a n : ℕ}

def HopClear (R K : ℕ) (e : Fin h → E d l) (n : ℕ) (w : Fin n → E d l) : Prop :=
  ∀ i, ∀ z : X d l, torusDist d (l+3) (e i).1 z < R →
    hopCount ((List.finRange n).map w) z < K

def hopLoss (d R K : ℕ) (β : ℝ) :=
  ((2 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ K

lemma hop_bad_le (e : Fin h → E d l) (R K : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    seqAvg d l β (fun n w => if HopClear R K e n w then (0:ℝ) else 1) ≤
      (h:ℝ) * hopLoss d R K β := by
  let A (i : Fin h) := univ.filter fun z : X d l => torusDist d (l+3) (e i).1 z ≤ R
  let B := univ.biUnion A
  let f (z : X d l) (n : ℕ) (w : Fin n → E d l) :=
    if K ≤ hopCount ((List.finRange n).map w) z then (1:ℝ) else 0
  have hn (z n w) : 0 ≤ f z n w := by unfold f; split <;> norm_num
  have hb (z n w) : f z n w ≤ 1 := by unfold f; split <;> norm_num
  have hc : (B.card : ℝ) ≤ (h:ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ d := by
    have h' : B.card ≤ h * (2 * R + 1) ^ d :=
      calc
        _ ≤ ∑ i, (A i).card := card_biUnion_le
        _ ≤ ∑ _i : Fin h, (2 * R + 1) ^ d := sum_le_sum fun i _ => card_dist_le d l R (e i).1
        _ = _ := by simp
    exact_mod_cast h'
  calc
    _ ≤ seqAvg d l β (fun n w => ∑ z ∈ B, f z n w) := by
      refine seqAvg_le_seqAvg d l hβ (B := max 1 (B.card:ℝ)) (by positivity)
        (fun _ _ => by split <;> simp) (fun n w => ?_) (fun n w => ?_)
      · rw [abs_of_nonneg (sum_nonneg fun z _ => hn z n w)]
        exact (sum_le_sum (s := B) (fun z _ => hb z n w)).trans (by simp)
      split
      · exact sum_nonneg fun z _ => hn z n w
      · rename_i hbad
        unfold HopClear at hbad
        push Not at hbad
        obtain ⟨i,z,hz,hk⟩ := hbad
        have hz' : z ∈ B := mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hz.le⟩⟩
        exact le_trans (by simp [f,hk]) (single_le_sum (fun z _ => hn z n w) hz')
    _ = ∑ z ∈ B, seqAvg d l β (f z) :=
      BoxReconnectQ25.seqAvg_sum β B f zero_le_one fun z _ n w =>
        (abs_of_nonneg (hn z n w)).le.trans (hb z n w)
    _ ≤ ∑ _z ∈ B, Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ K :=
      sum_le_sum fun z _ => prob_hopCount_ge_le hβ z K
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by unfold hopLoss; ring)

lemma hop_edge_iff {e : Fin h → E d l} {w : Fin n → E d l}
    (hfit : 1 + (a+1)*K < R) (hc : HopClear R K e n w) (i : Fin h) :
    isEffEdge d l a (net d l n w) (e i) ↔
      isEffBallList d l a (e i) (subseqIn (edgeBall d l R (e i).1) n w) := by
  have ht := isEffEdge_iff_isEffBallList_of_hopCount (e i) ((List.finRange n).map w) hfit (hc i)
  rw [show (((List.finRange n).map w).map (step d l)).prod = net d l n w by
    unfold net; rw [List.map_map]; rfl] at ht
  exact ht

lemma hop_short {e : Fin h → E d l} {w : Fin n → E d l}
    (hfit : 1 + (a+1)*K < R) (hc : HopClear R K e n w) (i : Fin h)
    (x : X d l) (hx : torusDist d (l+3) (e i).1 x ≤ 1) {s : ℕ} (hs : s ≤ a) :
    torusDist d (l+3) (e i).1 ((net d l n w : X d l → X d l)^[s] x) < R := by
  have ht : ∀ t ≤ s,
      torusDist d (l+3) (e i).1 ((net d l n w : X d l → X d l)^[t] x) ≤ 1 + t*K := by
    intro t hts
    induction t with
    | zero => simpa using hx
    | succ t ih =>
      let z := (net d l n w : X d l → X d l)^[t] x
      have hz : torusDist d (l+3) (e i).1 z ≤ 1+t*K := ih (by omega)
      have hz' := Nat.mul_le_mul_right K (show t ≤ a+1 by omega)
      have hh := hc i z (by omega)
      have hhop : torusDist d (l+3) z (net d l n w z) ≤ hopCount ((List.finRange n).map w) z := by
        simpa only [net,List.map_map,Function.comp_def] using
          torusDist_prod_le_hopCount ((List.finRange n).map w) z
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      exact (torusDist_triangle d (l+3) (e i).1 z (net d l n w z)).trans (by omega)
  exact (ht s le_rfl).trans_lt ((Nat.add_le_add_left
    (Nat.mul_le_mul_right K (show s ≤ a+1 by omega)) 1).trans_lt hfit)

end
end Hide801

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l h R K a n k r m : ℕ} {β : ℝ}

lemma sep_seq {R K : ℕ} (hβ : 0 ≤ β) (e : Fin h → E d l)
    (F : Perm (X d l) → ℝ) (G : ∀ n, (Fin n → E d l) → ℝ)
    (Z : Perm (X d l) → ℝ)
    (hf : ∀ σ, |F σ| ≤ 1) (hg : ∀ n w, |G n w| ≤ 1) (hz : ∀ σ, 0 ≤ Z σ)
    (hp : ∀ n w, HopClear R K e n w → |F (net d l n w) - G n w| ≤ Z (net d l n w)) :
    |avg d l β F - seqAvg d l β G| ≤
      2 * ((h:ℝ) * hopLoss d R K β) + avg d l β Z := by
  let P (n : ℕ) (w : Fin n → E d l) := if HopClear R K e n w then (0:ℝ) else 1
  let U (n : ℕ) (w : Fin n → E d l) := 2*P n w + Z (net d l n w)
  let C : ℝ := ∑ σ, Z σ
  have hc : 0 ≤ C := sum_nonneg fun σ _ => hz σ
  have hzc (σ) : Z σ ≤ C := single_le_sum (fun σ _ => hz σ) (mem_univ _)
  have hb (n w) : |2 * P n w| ≤ 2 := by unfold P; split <;> norm_num
  have hu (n w) : |U n w| ≤ 2+C := (abs_add_le _ _).trans
    (add_le_add (hb n w) ((abs_of_nonneg (hz _)).le.trans (hzc _)))
  have hh (n w) : |F (net d l n w) - G n w| ≤ U n w := by
    unfold U P
    split
    · simpa only [mul_zero,zero_add] using hp n w ‹_›
    · rw [mul_one]
      exact (abs_sub _ _).trans (by linarith [hf (net d l n w), hg n w, hz (net d l n w)])
  have hx : |avg d l β F - seqAvg d l β G| ≤ seqAvg d l β U := by
    rw [avg_eq_seqAvg]
    have aux (A B : ∀ n, (Fin n → E d l) → ℝ) (ha : ∀ n w, |A n w| ≤ 1)
        (hb : ∀ n w, |B n w| ≤ 1) (hle : ∀ n w, |A n w-B n w| ≤ U n w) :
        seqAvg d l β A - seqAvg d l β B ≤ seqAvg d l β U := by
      rw [← seqAvg_sub d l β zero_le_one ha hb]
      refine seqAvg_le_seqAvg d l hβ (B := 2+C) (by positivity) (fun n w => ?_)
        hu (fun n w => (le_abs_self _).trans (hle n w))
      exact (hle n w).trans ((le_abs_self _).trans (hu n w))
    apply abs_le.mpr
    refine ⟨?_, aux _ _ (fun _ _ => hf _) hg hh⟩
    have he := aux G (fun n w => F (net d l n w)) hg (fun _ _ => hf _)
      (fun n w => by rw [abs_sub_comm]; exact hh n w)
    linarith only [he]
  refine hx.trans ?_
  unfold U
  rw [seqAvg_add d l β (B := 2+C) (by positivity)
    (fun n w => (hb n w).trans (le_add_of_nonneg_right hc))
    (fun _ _ => (abs_of_nonneg (hz _)).le.trans ((hzc _).trans
      (le_add_of_nonneg_left (by norm_num)))), seqAvg_mul_const, avg_eq_seqAvg d l β Z]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hop_bad_le e R K hβ) (by norm_num)) _

lemma sep_sat (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (x : X d l) : segWeightAt σ T hT x ≤ size σ T hT := by
  unfold segWeightAt
  by_cases hx : ∃ j, x ∈ inArc σ T hT j
  · obtain ⟨j,hj⟩ := hx
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => ite_eq_right
      (fun h => disjoint_left.mp (inArc_disjoint σ T hT hi) h hj)),ite_eq_left hj]
    exact Real.le_sqrt_of_sq_le (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j))
  push Not at hx
  simp only [hx, ↓reduceIte, sum_const_zero]
  exact Real.sqrt_nonneg _

lemma sep_fail {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin (k_param d l) → X d l}
    (hT : Function.Injective T) (ha : a ≤ a_loc l)
    (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n) (hf : ¬ Safe root a σ T) :
    2 ≤ cost root a n m 0 2 (eta_L d l β) β σ T hT := by
  apply le_add_of_nonneg_of_le (add_nonneg (loss_nn le_rfl (by norm_num) _ _ _) (by positivity))
  apply le_mul_of_one_le_right (by norm_num)
  unfold Safe at hf
  rcases not_and_or.mp hf with h|h
  · push Not at h
    obtain ⟨i,t,ht,hit⟩ := h
    have := scale_pos d l
    exact le_add_of_le_of_nonneg (pin_one i (ht.trans ha) hit) (add_nonneg
      (med_nn _ _ _ _) (by unfold maxUncut size; positivity))
  push Not at h
  obtain ⟨i,hi,hc⟩ := h
  exact le_add_of_nonneg_of_le (pin_nn _ _ _) (tail_large hT (scale_pos d l) hn i hi hc)

end
end Hide801

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l h R K a n k r : ℕ}

abbrev sepN (h : ℕ) := Fintype.card (Fin h × Bool)

def sepIdx (i : Fin h) (b : Bool) := Fintype.equivFin (Fin h × Bool) (i,b)

def sepOwner (u : Fin (sepN h)) := ((Fintype.equivFin (Fin h × Bool)).symm u).1

def sepRoot (e : Fin h → E d l) (u : Fin (sepN h)) : X d l :=
  if ((Fintype.equivFin (Fin h × Bool)).symm u).2
  then edgeEnd2 (e (sepOwner u)) else (e (sepOwner u)).1

lemma sep_cases (u : Fin (sepN h)) : ∃ i b, sepIdx i b = u := by
  obtain ⟨⟨i,b⟩,hu⟩ := (Fintype.equivFin (Fin h × Bool)).surjective u
  exact ⟨i,b,hu⟩

@[simp] lemma sep_owner (i : Fin h) (b : Bool) :
    sepOwner (sepIdx i b) = i := by simp [sepOwner,sepIdx]

@[simp] lemma sep_F (e : Fin h → E d l) (i : Fin h) :
    sepRoot e (sepIdx i false) = (e i).1 := by simp [sepRoot,sepOwner,sepIdx]

@[simp] lemma sep_T (e : Fin h → E d l) (i : Fin h) :
    sepRoot e (sepIdx i true) = edgeEnd2 (e i) := by simp [sepRoot,sepOwner,sepIdx]

lemma sep_dist (e : Fin h → E d l) (u : Fin (sepN h)) :
    torusDist d (l+3) (e (sepOwner u)).1 (sepRoot e u) ≤ 1 := by
  obtain ⟨i,b,rfl⟩ := sep_cases u
  cases b
  · simp [torusDist,zmodDist]
  · rw [sep_owner,sep_T]
    exact torusDist_eVecT_le_one d l _ _

variable {e : Fin h → E d l} {σ : Perm (X d l)}

def Apart (e : Fin h → E d l) (a : ℕ) (σ : Perm (X d l)) : Prop :=
  ∀ (u v : Fin (sepN h)) (s : ℕ), s ≤ a →
    d0 σ (sepRoot e u) s = sepRoot e v → sepOwner u = sepOwner v

lemma apart_hop {w : Fin n → E d l} (hsep : PairSep d l R h e)
    (hfit : 1 + (a+1)*K < R) (hc : HopClear R K e n w) :
    Apart e a (net d l n w) := by
  intro u v s hs hxy
  have hu := hop_short hfit hc (sepOwner u) _ (sep_dist e u) hs
  unfold d0 at hxy
  rw [hxy] at hu
  have hv := sep_dist e v
  rw [torusDist_symm] at hv
  have ht := torusDist_triangle d (l+3) (e (sepOwner u)).1 (sepRoot e v) (e (sepOwner v)).1
  by_contra hn
  have := hsep _ _ hn
  omega

lemma sep_inj (ha : Apart e a σ) : Function.Injective (sepRoot e) := by
  intro u v hh
  have ho := ha u v 0 (by omega) hh
  obtain ⟨i,b,rfl⟩ := sep_cases u
  obtain ⟨j,c,rfl⟩ := sep_cases v
  simp only [sep_owner] at ho
  subst j
  have hn : (e i).1 ≠ edgeEnd2 (e i) := by
    intro he
    have hw := congrFun he (e i).2
    have : Fact (1 < l+3) := ⟨by omega⟩
    simp [edgeEnd2,NearestArcPrep.eVecT] at hw
  cases b <;> cases c <;> simp only [sep_F,sep_T] at hh <;> first | rfl | exact (hn hh).elim | exact (hn hh.symm).elim

lemma sep_long (ha : Apart e a σ) (i : Fin h) (heff : isEffEdge d l a σ (e i))
    (b : Bool) : a < gap (sepRoot e) σ (sepIdx i b) := by
  by_contra! hg
  obtain ⟨ht,_,⟨v,hv⟩,_⟩ := gap_spec (sepRoot e) σ (sepIdx i b)
  have ho := ha _ _ _ hg hv
  obtain ⟨j,c,rfl⟩ := sep_cases v
  simp only [sep_owner] at ho
  subst j
  obtain ⟨h1,h2,h3⟩ := heff
  have hL := (lt_len_iff_iter_ne σ _).mp h1 _ ht hg
  have hR := (lt_len_iff_iter_ne σ _).mp h2 _ ht hg
  have hh := h3 _ ht hg
  cases b <;> cases c <;> simp only [sep_F, sep_T, d0,edgeEnd2] at hv <;>
    first | exact hL hv | exact hR hv | exact hh.1 hv | exact hh.2 hv

lemma sep_owner_long {T : Fin k → X d l} {hT : Function.Injective T}
    (ha : Apart e a σ) (hs : Safe (sepRoot e) a σ T) {j : Fin k} (i : Fin h)
    (hm : (e i).1 ∈ inArc σ T hT j ∨ edgeEnd2 (e i) ∈ inArc σ T hT j) :
    ∃ u, sepOwner u = i ∧ sepRoot e u ∈ inArc σ T hT j ∧ a < gap (sepRoot e) σ u := by
  let A := (Icc 1 (inLen σ T hT j)).filter fun t =>
    ∃ u, sepOwner u = i ∧ point σ T hT j t = sepRoot e u
  have hA : A.Nonempty := by
    rcases hm with hm|hm
    · obtain ⟨t,ht,hx⟩ := mem_image.mp hm
      exact ⟨t,mem_filter.mpr ⟨ht,sepIdx i false,sep_owner _ _,hx.trans (sep_F e i).symm⟩⟩
    · obtain ⟨t,ht,hx⟩ := mem_image.mp hm
      exact ⟨t,mem_filter.mpr ⟨ht,sepIdx i true,sep_owner _ _,hx.trans (sep_T e i).symm⟩⟩
  let s := A.max' hA
  obtain ⟨ht,u,hu,hp⟩ := mem_filter.mp (A.max'_mem hA)
  obtain ⟨hl,hh⟩ := mem_Icc.mp ht
  refine ⟨u,hu,hp ▸ point_mem hl hh,?_⟩
  have hw := point_diff hs hh hp
  obtain ⟨hg,_,⟨v,hv⟩,_⟩ := gap_spec (sepRoot e) σ u
  by_contra! hle
  have ho := (ha _ _ _ hle hv).symm.trans hu
  rw [← hp,point_step] at hv
  have hs' : s + gap (sepRoot e) σ u ≤ s := A.le_max' _
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,v,ho,hv⟩)
  omega

lemma sep_good {z : X d l} {t : BoxInj d l r k} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hfit : 1 + (a+1)*K < R) (hc : HopClear R K e n w)
    (hs : Safe (sepRoot e) a (net d l n w) (shiftedCut t z)) :
    GoodH d l r k R a h z t e n w := by
  have ha := apart_hop hsep hfit hc
  have hi := sep_inj ha
  refine ⟨hop_edge_iff hfit hc, ?_, ?_, ?_, ?_⟩
  · intro i s hsa j
    have hp (b : Bool) : d0 (net d l n w) (sepRoot e (sepIdx i b)) s ≠ shiftedCut t z j :=
      fun hq => hs.1 _ _ hsa ⟨j,hq.symm⟩
    simpa only [sep_F,sep_T,d0] using And.intro (hp false) (hp true)
  · intro i j hij s hsa
    have hp (b c : Bool) :
        d0 (net d l n w) (sepRoot e (sepIdx i b)) s ≠ sepRoot e (sepIdx j c) :=
      fun hq => hij (by simpa only [sep_owner] using ha _ _ _ hsa hq)
    simpa only [sep_F,sep_T,d0] using
      And.intro (hp false false) (And.intro (hp false true) (And.intro (hp true false) (hp true true)))
  · intro i he
    have hl := sep_long ha i he
    have hm (b : Bool) := long_mem (shiftedCut_injective t z) hs (hl b)
    refine ⟨by simpa using hm false, by simpa using hm true, ?_⟩
    rintro j ⟨hx,hy⟩
    have hh := long_unique hi hs (hT := shiftedCut_injective t z) (j := j)
      (hl false) (hl true) (by simpa using hx) (by simpa using hy)
    have hbc := (Fintype.equivFin (Fin h × Bool)).injective hh
    simp at hbc
  · rintro i j hij u ⟨hx,hy⟩
    obtain ⟨x,hxi,hx',hlx⟩ := sep_owner_long ha hs i hx
    obtain ⟨y,hyj,hy',hly⟩ := sep_owner_long ha hs j hy
    have he := long_unique hi hs hlx hly hx' hy'
    exact hij (hxi.symm.trans ((congrArg sepOwner he).trans hyj))

end
end Hide801

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783
open History726

variable {d l h i j R K a m n : ℕ} {β M P c : ℝ} {f : (ℕ → ℝ) → ℝ}

def sepObs (hij : i+j=h) (e : Fin h → E d l) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :=
  f (ranks d l (σ * leftNet d l hij e)) * f (ranks d l (σ * rightNet d l hij e))

def sepKernel (d l : ℕ) (β : ℝ) (f : (ℕ → ℝ) → ℝ) (m : ℕ) :=
  let k := k_param d l
  let F := fun π : Perm (Fin k) => f (fun i => eta_L d l β * ranksK k π i)
  unifK k (fun π => F π * ((K_op k)^[m] F π))

def sepMean {d : ℕ} (hd : 3 ≤ d) (l h R a : ℕ) (β : ℝ) (f : (ℕ → ℝ) → ℝ) :=
  let p := lambda_ball d l (by omega) R a β
  ∑ m ∈ range (h+1), (Nat.choose h m:ℝ) * p^m * (1-p)^(h-m) * sepKernel d l β f m

private lemma uniform_abs {k : ℕ} (F : Perm (Fin k) → ℝ) (hb : ∀ π, |F π| ≤ 1) :
    |unifK k F| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨(unifK_const k (-1)).symm.le.trans (unifK_mono fun π => (abs_le.mp (hb π)).1),
    (unifK_mono fun π => (abs_le.mp (hb π)).2).trans (unifK_const k 1).le⟩

lemma sep_obs_bd (hij : i+j=h) (e : Fin h → E d l) (hf : bl f) (σ : Perm (X d l)) :
    |sepObs hij e f σ| ≤ 1 := by
  unfold sepObs
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.1 _)).trans (hf.1 _)

lemma sep_kernel_bd (d l : ℕ) (β : ℝ) (hf : bl f) (m : ℕ) : |sepKernel d l β f m| ≤ 1 := by
  let F := fun π : Perm (Fin (k_param d l)) => f (fun i => eta_L d l β * ranksK _ π i)
  refine uniform_abs _ (fun π => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.1 _)).trans
    (K_op_iter_abs_le _ F zero_le_one (fun _ => hf.1 _) m π)

lemma sep_mean_bd (hd : 3 ≤ d) (l h R a : ℕ) (hβ : 0 ≤ β) (hf : bl f) :
    |sepMean hd l h R a β f| ≤ 1 := by
  let p := lambda_ball d l (by omega) R a β
  have hp : 0 ≤ p ∧ p ≤ 1 := lambda_ball_bounds _ _ _ hβ
  have hq := sub_nonneg.mpr hp.2
  have hp' := hp.1
  unfold sepMean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ range (h+1), p^m * (1-p)^(h-m) * (Nat.choose h m:ℝ) := by
      apply sum_le_sum
      intro m _
      rw [abs_mul, abs_of_nonneg (by change 0 ≤ _ * p^m * (1-p)^(h-m); positivity)]
      exact (mul_le_of_le_one_right (by change 0 ≤ _ * p^m * (1-p)^(h-m); positivity)
        (sep_kernel_bd d l β hf m)).trans_eq (by ring)
    _ = 1 := by rw [← add_pow]; simp

def sepSmall (h k a V : ℕ) := (h:ℝ) * a / V + 4 * (h:ℝ)^2/k

lemma sep_point {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hij : i+j=h)
    {e : Fin h → E d l} (hf : bl f) (hR : 8 ≤ R) (hsep : PairSep d l R h e)
    (hfit : 1 + (a+1)*K < R) (ha : a ≤ a_loc l)
    (hm : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ m)
    {z : X d l} {t : BoxInj d l (r_param d l) (k_param d l)} {w : Fin n → E d l}
    (hc : HopClear R K e n w) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    |unifK (k_param d l) (fun τ => sepObs hij e f (σ * liftPerm T hT τ)) -
      sepKernel d l β f (ballEffCount d l R a h e n w)| ≤
      sepSmall h (k_param d l) a (V d l) +
      cost (sepRoot e) a m h 0 2 (eta_L d l β) β σ T hT := by
  intro σ T hT
  have hsc := scale_pos d l
  by_cases hs : Safe (sepRoot e) a σ T
  · have hg := sep_good hsep hfit hc hs
    have hk : 1 ≤ k_param d l := by have := sp.hk_ge16; omega
    have he : 0 ≤ eta_L d l β := le_trans (by norm_num) sp.heta_lo
    have hq := paired_pointwise hij hk hR hsep hg he f hf
    have hw : 0 ≤ size σ T hT := Real.sqrt_nonneg _
    have hv : (∑ i, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) ≤
        (h:ℝ) * (size σ T hT + size σ T hT) := by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (sum_le_sum (s:=univ) (g := fun _ : Fin h => size σ T hT + size σ T hT) fun i _ =>
          by exact add_le_add (sep_sat σ T hT (e i).1) (sep_sat σ T hT (edgeEnd2 (e i))))
    refine hq.trans ?_
    have hx : 0 ≤ scale (k_param d l) * (maxUncut σ T + size σ T hT) :=
      mul_nonneg hsc.le (add_nonneg (by unfold maxUncut; positivity) hw)
    unfold cost loss sepSmall
    simp only [sub_self, abs_zero]
    unfold σ T hT size at *
    nlinarith only [hv,hx,pin_nn (sepRoot e) (net d l n w) (shiftedCut t z),
      med_nn (sepRoot e) a m (net d l n w),hw,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) hw]
  · have hm' := sep_fail (β:=β) (m:=h) hT ha hm hs
    refine (abs_sub _ _).trans ((add_le_add (uniform_abs _ (fun _ => sep_obs_bd hij e hf _))
      (sep_kernel_bd d l β hf _)).trans ?_)
    rw [one_add_one_eq_two]
    exact le_add_of_nonneg_of_le (by unfold sepSmall; positivity) hm'

end
end Hide801

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783
open History726

variable {d l h i j R K a m n : ℕ} {β M P c : ℝ} {f : (ℕ → ℝ) → ℝ}

lemma sep_cost_nn {root : Fin h → X d l} (σ : Perm (X d l))
    (T : Fin (k_param d l) → X d l) (hT : Function.Injective T) :
    0 ≤ cost root a n m 0 2 (eta_L d l β) β σ T hT := by
  have := scale_pos d l
  exact add_nonneg (add_nonneg (loss_nn le_rfl (by norm_num) _ _ _) (by positivity))
    (mul_nonneg (by norm_num) (add_nonneg (pin_nn _ _ _) (add_nonneg
      (med_nn _ _ _ _) (by unfold maxUncut size; positivity))))

lemma sep_finite {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hβ : 0 ≤ β)
    (hij : i+j=h) {e : Fin h → E d l} (hf : bl f) (hR : 8 ≤ R)
    (hsep : PairSep d l R h e) (hfit : 1 + (a+1)*K < R) (ha : a ≤ a_loc l)
    (hm : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ m) :
    |avg d l β (sepObs hij e f) - sepMean hd l h R a β f| ≤
      3 / Real.sqrt (k_param d l:ℝ) + (2 * ((h:ℝ) * hopLoss d R K β) +
        (sepSmall h (k_param d l) a (V d l) + total h (sepN h) (k_param d l)
          0 2 P 0 (avg d l β (med (sepRoot e) a m)))) := by
  let k := k_param d l
  let r := r_param d l
  let F := sepObs hij e f
  let B := sepMean hd l h R a β f
  let ψ (z : X d l) (t : BoxInj d l r k) (σ : Perm (X d l)) :=
    unifK k (fun τ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))
  let W (z : X d l) (t : BoxInj d l r k) (σ : Perm (X d l)) :=
    cost (sepRoot e) a m h 0 2 (eta_L d l β) β σ (shiftedCut t z) (shiftedCut_injective t z)
  have hrec : |avg d l β F - recon β F| ≤ 3 / Real.sqrt (k:ℝ) := by
    rw [abs_sub_comm, recon_eq]
    exact sp.hQ25 F (sep_obs_bd hij e hf)
  refine (abs_sub_le _ (recon β F) _).trans (add_le_add hrec ?_)
  have heq : B = seqAvg d l β (fun n w =>
      sepKernel d l β f (ballEffCount d l R a h e n w)) :=
    (seqAvg_ball_count_eq_binom (a_h:=a) (by omega : 1 ≤ d) hβ e hsep (sepKernel d l β f)).symm
  have hpt (z) (t : BoxInj d l r k) :
      |avg d l β (ψ z t) - B| ≤ 2 * ((h:ℝ) * hopLoss d R K β) +
        (sepSmall h k a (V d l) + avg d l β (W z t)) := by
    rw [heq]
    have hb (σ : Perm (X d l)) : |ψ z t σ| ≤ 1 := by
      apply abs_le.mpr
      exact ⟨(unifK_const k (-1)).symm.le.trans (unifK_mono fun π =>
        (abs_le.mp (sep_obs_bd hij e hf _)).1), (unifK_mono fun π =>
        (abs_le.mp (sep_obs_bd hij e hf _)).2).trans (unifK_const k 1).le⟩
    have hc := sep_seq (R:=R) (K:=K) hβ e (ψ z t) (fun n w =>
      sepKernel d l β f (ballEffCount d l R a h e n w))
      (fun σ => sepSmall h k a (V d l) + W z t σ)
      hb (fun _ _ => sep_kernel_bd _ _ _ hf _)
      (fun σ => add_nonneg (by unfold sepSmall; positivity) (sep_cost_nn σ _ _))
      (fun _ _ hc => sep_point sp hij hf hR hsep hfit ha hm (z:=z) (t:=t) hc)
    simpa only [avg_add, avg_const] using hc
  change |boxCutAvg d l r k (fun z t => avg d l β (ψ z t)) - B| ≤ _
  rw [← boxCutAvg_const sp.hr_le sp.hkr B, ← boxCutAvg_sub]
  refine (boxCutAvg_abs_le _).trans ((boxCutAvg_mono hpt).trans ?_)
  rw [boxCutAvg_add,boxCutAvg_const sp.hr_le sp.hkr,boxCutAvg_add,
    boxCutAvg_const sp.hr_le sp.hkr]
  have hw := cost_bound (root:=sepRoot e) (m:=h) (s:=a) (n:=m) (ε:=0) (η:=eta_L d l β)
    sp (by norm_num : (0:ℝ) ≤ 2)
  simp only [sub_self, abs_zero] at hw
  exact add_le_add le_rfl (add_le_add le_rfl hw)

end
end Hide801

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783
open History726

private lemma eventual_all_choices {α : ℕ → Type} (ne : ∀ l, Nonempty (α l))
    (P : (l : ℕ) → α l → Prop) (h : ∀ e : ∀ l, α l, ∀ᶠ l in atTop, P l (e l)) :
    ∀ᶠ l in atTop, ∀ e, P l e := by
  have hex (l) : ∃ e, P l e → ∀ x, P l x := by
    by_cases hu : ∀ x, P l x
    · exact ⟨Classical.choice (ne l),fun _ => hu⟩
    push Not at hu
    obtain ⟨e,he⟩ := hu
    exact ⟨e,fun hh => (he hh).elim⟩
  choose e he using hex
  exact (h e).mono he

private lemma sep_a_zero {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ}
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a : ℕ → ℕ} (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l) :
    Tendsto (fun l => (a l:ℝ) / V d l) atTop (𝓝 0) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hk) (Eventually.of_forall fun l => by positivity)
  filter_upwards [sp,ha'] with l hl ha
  refine le_trans ?_ hl.hcut_ovl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast ((ha.trans (Nat.le_succ _)).trans
    (Nat.le_mul_of_pos_left _ (by have := hl.hk_ge16; omega)))

lemma sep_limit {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ} (h : HitSmall d β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : Tendsto a atTop atTop) (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hball : Tendsto (fun l => hopLoss d (R l) (K l) β) atTop (𝓝 0))
    (i : ℕ) (e : ∀ l, Fin i → E d l) :
    Tendsto (fun l => 3 / Real.sqrt (k_param d l:ℝ) + (2 * ((i:ℝ) * hopLoss d (R l) (K l) β) +
        (sepSmall i (k_param d l) (a l) (V d l) + total i (sepN i) (k_param d l)
          0 2 P 0 (avg d l β (med (sepRoot (e l)) (a l) (large d a l)))))) atTop (𝓝 0) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  have hq := Real.tendsto_sqrt_atTop.comp hk
  have hz := sep_a_zero hd sp ha'
  have hv : Tendsto (fun l => avg d l β (med (sepRoot (e l)) (a l) (large d a l))) atTop (𝓝 0) := by
    apply (medium_limit hd h (fun l => sepRoot (e l)) ha hz).congr'
    filter_upwards [ha'] with l hl
    rw [small,min_eq_left hl]
  have ht := total_limit hd i (sepN i) 0 2 P (tendsto_const_nhds (x:=(0:ℝ))) hv
  have ht' := (ht.sub (hv.const_mul 4)).sub
    ((tendsto_const_nhds (x:=(6:ℝ))).div_atTop hq)
  simp only [add_sub_cancel_left, mul_zero, sub_zero, Function.comp_def] at ht'
  have hs := (hz.const_mul (i:ℝ)).add
    ((tendsto_const_nhds (x:=4*(i:ℝ)^2)).div_atTop hk)
  simpa only [sepSmall, mul_div_assoc, mul_zero, add_zero, Function.comp_def] using
    ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop hq).add
      (((hball.const_mul (i:ℝ)).const_mul 2).add (hs.add ht'))

private lemma sep_unappend {d l i : ℕ} (u v : Fin i → E d l) (f : (ℕ → ℝ) → ℝ) :
    sepObs (i:=i) (j:=i) rfl (Fin.append u v) f =
      (fun σ => f (ranks d l (σ * net d l i u)) * f (ranks d l (σ * net d l i v))) := by
  have hx : (Fin.append u v ∘ Fin.castAdd i) = u := by funext j; simp
  have hy : (Fin.append u v ∘ Fin.natAdd i) = v := funext (Fin.append_right u v)
  have hx' : (Fin.append u v ∘ Fin.cast rfl ∘ Fin.castAdd i) = u := hx
  have hy' : (Fin.append u v ∘ Fin.cast rfl ∘ Fin.natAdd i) = v := hy
  funext σ
  unfold sepObs leftNet rightNet
  rw [hx',hy']

theorem sep_approx {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ} (hβ : 0 ≤ β)
    (h : Mark783.HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : Tendsto a atTop atTop) (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hR : ∀ᶠ l in atTop, 8 ≤ R l)
    (hfit : ∀ᶠ l in atTop, 1 + (a l+1) * K l < R l)
    (hball : Tendsto (fun l => ((2 * R l + 1 : ℕ) : ℝ) ^ d *
      Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ K l) atTop (𝓝 0))
    (i : ℕ) (f : (ℕ → ℝ) → ℝ) (hf : SymRankBasics.bl f) :
    ∃ B : ℕ → ℝ, (∀ l, |B l| ≤ 1) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop,
      ∀ e₁ e₂ : Fin i → E d l, PairSep d l (R l) (i+i) (Fin.append e₁ e₂) →
      |avg d l β (fun σ => f (ranks d l (σ * net d l i e₁)) *
        f (ranks d l (σ * net d l i e₂))) - B l| ≤ ε := by
  refine ⟨fun l => sepMean hd l (i+i) (R l) (a l) β f, fun l => sep_mean_bd hd l _ _ _ hβ hf,?_⟩
  intro ε hε
  let z (l : ℕ) : Fin i → E d l := fun _ => (0,⟨0,by omega⟩)
  apply eventual_all_choices (α:=fun l => Fin i → E d l) (fun l => ⟨z l⟩)
  intro u
  apply eventual_all_choices (α:=fun l => Fin i → E d l) (fun l => ⟨z l⟩)
  intro v
  have hlim := sep_limit hd h sp ha ha' (K:=K) (R:=R) hball (i+i)
    (fun l => Fin.append (u l) (v l))
  filter_upwards [sp,ha',hR,hfit,hlim.eventually (gt_mem_nhds hε)] with l hl hal hr ht he
  intro hp
  rw [← sep_unappend]
  exact (sep_finite hl hβ rfl hf hr hp ht hal (Nat.le_add_left _ _)).trans he.le

end
end Hide801

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

variable {M P c : ℝ}

def diff (d l : ℕ) (β : ℝ) (D : E d l → ℝ) (n : ℕ) (f : (ℕ → ℝ) → ℝ) :=
  avg d l β (fun σ => (walk D n f σ - walk (flat d l) n f σ)^2)

lemma diff_zero (hd : 3 ≤ d) (hβ : 0 ≤ β)
    (h : Mark783.HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {D : ∀ l, E d l → ℝ} (hp : ∀ l, Prob (D l))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hD : ∀ l e, D l e ≤ b l)
    (n : ℕ) {f : (ℕ → ℝ) → ℝ} (hf : bl f) :
    Tendsto (fun l => diff d l β (D l) n f) atTop (𝓝 0) := by
  let W (l) := max (b l) (1 / (V d l:ℝ))
  have hW (l) : 0 ≤ W l := le_trans (by positivity) (le_max_right _ _)
  have hw (l e) : D l e ≤ W l := (hD _ _).trans (le_max_left _ _)
  have hv (l e) : flat d l e ≤ W l := by
    apply le_trans _ (le_max_right _ _)
    unfold flat
    rw [card_E,Nat.cast_mul]
    apply one_div_le_one_div_of_le (Mark783.volP d l)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast show 1 ≤ d by omega)
  have ht : Tendsto W atTop (𝓝 0) := by
    simpa only [W,max_self] using hb.max ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (Mark783.volInf hd))
  obtain ⟨a,K,R,ha,ha',hR,hfit,hball,hz⟩ := scales hd β hW ht
  obtain ⟨B,hB,hs⟩ := sep_approx hd hβ h sp ha ha' hR hfit hball n f hf
  have hthin : Tendsto (fun l => thin d (n+n) (R l) (W l)) atTop (𝓝 0) := by
    simpa only [thin, mul_assoc, mul_left_comm, mul_comm, mul_zero, zero_mul] using
      ((hz.const_mul (d:ℝ)).const_mul ((n+n:ℕ):ℝ)).const_mul ((n+n:ℕ):ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he1 : 0 < ε / 16 := by positivity
  filter_upwards [hs (ε/16) he1,hthin.eventually (gt_mem_nhds he1)] with l hl hq
  have hnn : 0 ≤ diff d l β (D l) n f := avg_nonneg _ _ hβ fun σ => sq_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  refine lt_of_le_of_lt (walk_sq (n:=n) (R:=R l) hβ (hW l) (hp l)
    (flat_prob hd l) (hw l) (hv l) (hB l) he1.le hf.1 hl) ?_
  linarith only [hq,he]

end
end Hide801
