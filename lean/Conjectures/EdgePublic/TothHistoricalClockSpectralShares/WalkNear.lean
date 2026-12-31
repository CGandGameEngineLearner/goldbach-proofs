import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach Proofs contributors, Conjectures.EdgePublic.TothHiddenClockThreshold.
Consolidated Weights Overlap Walk Near and removed unused dependencies to avoid conflicting namespace declarations.
-/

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

variable {Y : Type} [Fintype Y]

def Prob (p : Y → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

def wt (p : Fin n → Y → ℝ) (x : Fin n → Y) := ∏ i, p i (x i)

lemma prob_wt {p : Fin n → Y → ℝ} (hp : ∀ i, Prob (p i)) : Prob (wt p) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hp i).1 _,?_⟩
  unfold wt
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (hp i).2

lemma prob_le {p : Y → ℝ} (hp : Prob p) (f : Y → ℝ) {b : ℝ} (h : ∀ y, f y ≤ b) :
    ∑ y, p y * f y ≤ b := by
  refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (hp.1 y))).trans_eq ?_
  rw [← sum_mul,hp.2,one_mul]

lemma prob_abs_le {p : Y → ℝ} (hp : Prob p) (f : Y → ℝ) {b : ℝ} (h : ∀ y, |f y| ≤ b) :
    |∑ y, p y * f y| ≤ b := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (prob_le hp (fun y => |f y|) h))
  exact sum_le_sum fun y _ => by rw [abs_mul, abs_of_nonneg (hp.1 _)]

def exch (i : Fin n) : (Y × (Fin n → Y)) ≃ (Y × (Fin n → Y)) :=
  ⟨(fun p => (p.2 i, Function.update p.2 i p.1)),
   (fun p => (p.2 i, Function.update p.2 i p.1)),
   by rintro ⟨y,x⟩; simp, by rintro ⟨y,x⟩; simp⟩

omit [Fintype Y] in
lemma wt_swap (p : Fin n → Y → ℝ) (i : Fin n) (x : Fin n → Y) (y : Y) :
    p i (x i) * wt p (Function.update x i y) = p i y * wt p x := by
  unfold wt
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => p j (x j)) (mem_univ i),
    Function.update_self, mul_left_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma wt_pair_le {p : Fin n → Y → ℝ} (hp : ∀ i, Prob (p i)) {i j : Fin n} (hij : i ≠ j)
    (F : Y → Y → ℝ) {b : ℝ} (h : ∀ y, (∑ z, p i z * F z y) ≤ b) :
    ∑ x, wt p x * F (x i) (x j) ≤ b := by
  let A (a : Y × (Fin n → Y)) := (p i a.1 * wt p a.2) * F (a.2 i) (a.2 j)
  have he : ∀ y x, A (exch i (y,x)) = wt p x * (p i y * F y (x j)) := by
    intro y x
    change p i (x i) * wt p (Function.update x i y) *
      F (Function.update x i y i) (Function.update x i y j) = _
    rw [wt_swap, Function.update_self, Function.update_of_ne hij.symm, mul_comm (p i y), mul_assoc]
  have hh := (exch i).sum_comp A
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  simp only [he] at hh
  unfold A at hh
  rw [sum_comm, sum_comm (s := (univ : Finset Y)) (t := (univ : Finset (Fin n → Y)))] at hh
  simp only [← mul_sum, mul_assoc, ← sum_mul, (hp i).2, one_mul] at hh
  rw [← hh]
  exact prob_le (prob_wt hp) _ fun x => h (x j)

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

variable {R : ℕ} {W : ℝ}
def thin (d n R : ℕ) (W : ℝ) :=
  (n:ℝ)*((n:ℝ)*(((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W)))

def badPair (d l R : ℕ) (a b : E d l) := if torusDist d (l+3) a.1 b.1 ≤ 2*R then (1:ℝ) else 0

lemma overlap (hW : 0 ≤ W) {p : E d l → ℝ} (h : ∀ e, p e ≤ W) (y : E d l) :
    ∑ e, p e * badPair d l R e y ≤ ((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W) := by
  calc
    _ ≤ ∑ e, W * badPair d l R e y := sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_right (h e) (by unfold badPair; positivity)
    _ = ((univ.filter (fun x : X d l => torusDist d (l+3) x y.1 ≤ 2*R)).card : ℝ) *
        (d*W) := by
      have stepX (x : X d l) : (∑ j : Fin d, W * badPair d l R (x,j) y) =
          if torusDist d (l+3) x y.1 ≤ 2*R then d*W else 0 := by
        change (∑ _ : Fin d, W * (if torusDist d (l+3) x y.1 ≤ 2*R then (1:ℝ) else 0)) = _
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        split <;> simp
      rw [Fintype.sum_prod_type]
      simp_rw [stepX]
      rw [← sum_filter, sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show _ ≤ (4 * R + 1)^d from by
        convert card_torusBall_le d (l+3) y.1 (2*R) using 2
        ring)

def pen (e : Fin n → E d l) (R : ℕ) (i j : Fin n) : ℝ :=
  if i = j then 0 else badPair d l R (e i) (e j)

lemma pen_nn (e : Fin n → E d l) (R : ℕ) (i j : Fin n) :
    0 ≤ pen e R i j := by unfold pen badPair; positivity

lemma sep_le_pen (e : Fin n → E d l) :
    (if PairSep d l R n e then (0:ℝ) else 1) ≤ ∑ i, ∑ j, pen e R i j := by
  split
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pen_nn _ _ _ _
  · rename_i h
    unfold PairSep at h
    push Not at h
    obtain ⟨i,j,hij,h⟩ := h
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => pen_nn _ _ _ _) (mem_univ i))
    refine le_trans ?_ (single_le_sum (fun _ _ => pen_nn _ _ _ _) (mem_univ j))
    simp only [pen,badPair,hij,h,↓reduceIte,le_refl]

lemma bad_le {p : Fin n → E d l → ℝ} (hp : ∀ i, Prob (p i))
    (hW : 0 ≤ W) (hw : ∀ i u, p i u ≤ W) :
    ∑ e, wt p e * (if PairSep d l R n e then (0:ℝ) else 1) ≤ thin d n R W := by
  have hb (i j : Fin n) :
      ∑ e, wt p e * pen e R i j ≤ ((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W) := by
    by_cases hij : i = j
    · simp only [pen,hij,↓reduceIte,mul_zero,sum_const_zero]
      positivity
    · simp only [pen,hij,↓reduceIte]
      exact wt_pair_le hp hij (badPair d l R) (overlap hW (hw i))
  refine (sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (sep_le_pen (R:=R) e) ((prob_wt hp).1 e)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  have he (i : Fin n) : ∑ e, ∑ j, wt p e * pen e R i j ≤
      (n:ℝ) * (((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W)) := by
    rw [sum_comm]
    exact (sum_le_sum fun j _ => hb i j).trans_eq (by simp)
  exact (sum_le_sum fun i _ => he i).trans_eq (by simp [thin])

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

variable {P Q : E d l → ℝ} {f : (ℕ → ℝ) → ℝ}

def walk (P : E d l → ℝ) (n : ℕ) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :=
  ∑ e, wt (fun _ : Fin n => P) e * f (ranks d l (σ * net d l n e))

lemma walk_le (hp : Prob P) (hf : ∀ x, |f x| ≤ 1) (n : ℕ) (σ : Perm (X d l)) :
    |walk P n f σ| ≤ 1 := prob_abs_le (prob_wt (fun _ => hp)) _ fun _ => hf _

lemma walk_zero (P : E d l → ℝ) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :
    walk P 0 f σ = f (ranks d l σ) := by
  simp [walk,wt,net]

lemma walk_succ (P : E d l → ℝ) (n : ℕ) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :
    walk P (n+1) f σ = ∑ e, P e * walk P n f (σ * step d l e) := by
  unfold walk
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E d l)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change wt _ (Fin.cons e v) * f (ranks d l (σ * net d l (n+1) (Fin.cons e v))) = _
  have hnet : net d l (n+1) (Fin.cons e v) = step d l e * net d l n v := by
    simp [net,List.finRange_succ,Function.comp_def]
  unfold wt
  rw [hnet, ← mul_assoc σ, Fin.prod_univ_succ, Fin.cons_zero, mul_assoc]
  simp only [Fin.cons_succ]

def flat (d l : ℕ) (_ : E d l) : ℝ := 1 / (Fintype.card (E d l):ℝ)

lemma flat_prob (hd : 3 ≤ d) (l : ℕ) : Prob (flat d l) := by
  have hp : 0 < Fintype.card (E d l) := by
    rw [card_E]
    exact Nat.mul_pos (by omega) (V_pos d l)
  refine ⟨fun _ => by unfold flat; positivity,?_⟩
  simp only [flat,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma walk_flat (d l n : ℕ) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :
    walk (flat d l) n f σ = edgeAvg d l n (fun e => f (ranks d l (σ * net d l n e))) := by
  unfold edgeAvg walk wt flat
  simp only [prod_const,card_univ,Fintype.card_fin,one_div,inv_pow,← mul_sum]

lemma avg_walk_mul (β : ℝ) (P Q : E d l → ℝ) (n : ℕ) (f : (ℕ → ℝ) → ℝ) :
    avg d l β (fun σ => walk P n f σ * walk Q n f σ) =
      ∑ e : Fin (n+n) → E d l,
        wt (Fin.append (fun _ : Fin n => P) (fun _ : Fin n => Q)) e *
        avg d l β (fun σ =>
          f (ranks d l (σ * net d l n (e ∘ Fin.castAdd n))) *
          f (ranks d l (σ * net d l n (e ∘ Fin.natAdd n)))) := by
  rw [← (Fin.appendEquiv (α:=E d l) n n).sum_comp,Fintype.sum_prod_type]
  let A := fun (e : Fin n → E d l) σ => f (ranks d l (σ * net d l n e))
  have hg (σ : Perm (X d l)) : walk P n f σ * walk Q n f σ =
      ∑ x, ∑ y, (wt (fun _ => P) x * wt (fun _ => Q) y) * (A x σ * A y σ) := by
    unfold walk
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp only [hg, avg_sum, avg_mul_const]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have h (x y : Fin n → E d l) :
      wt (Fin.append (fun _ : Fin n => P) (fun _ : Fin n => Q)) (Fin.append x y) =
        wt (fun _ => P) x * wt (fun _ => Q) y := by
    unfold wt
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  change _ = wt _ (Fin.append x y) * _
  rw [h]
  simp only [Fin.appendEquiv_apply,Function.comp_def,Fin.append_left,Fin.append_right,A]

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

variable {W ε B : ℝ} {R : ℕ} {P Q : E d l → ℝ} {f : (ℕ → ℝ) → ℝ}

lemma sep_weighted {p : Fin n → E d l → ℝ} (hp : ∀ i, Prob (p i))
    (hW : 0 ≤ W) (hw : ∀ i u, p i u ≤ W) (hB : |B| ≤ 1)
    (he : 0 ≤ ε) (A : (Fin n → E d l) → ℝ) (ha : ∀ e, |A e| ≤ 1)
    (hs : ∀ e, PairSep d l R n e → |A e - B| ≤ ε) :
    |(∑ e, wt p e * A e) - B| ≤ ε + 2 * thin d n R W := by
  have hprob := prob_wt hp
  have hpt (e) : |A e - B| ≤ ε + 2*(if PairSep d l R n e then (0:ℝ) else 1) := by
    split
    · simpa using hs e (by assumption)
    · refine (abs_sub _ _).trans ((add_le_add (ha e) hB).trans ?_)
      linarith only [he]
  have hEq : (∑ e, wt p e * A e) - B = ∑ e, wt p e * (A e - B) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hprob.2,one_mul]
  rw [hEq]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun e _ => (abs_mul _ _).trans_le ((congrArg
    (fun z => z * |A e - B|) (abs_of_nonneg (hprob.1 e))).trans_le
      (mul_le_mul_of_nonneg_left (hpt e) (hprob.1 e)))).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,hprob.2,one_mul,mul_left_comm _ (2:ℝ),← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bad_le hp hW hw) (by norm_num))

def PairOK (d l : ℕ) (β : ℝ) (n R : ℕ) (f : (ℕ → ℝ) → ℝ) (B ε : ℝ) :=
  ∀ x y : Fin n → E d l, PairSep d l R (n+n) (Fin.append x y) →
    |avg d l β (fun σ => f (ranks d l (σ * net d l n x)) *
      f (ranks d l (σ * net d l n y))) - B| ≤ ε

lemma walk_pair (hβ : 0 ≤ β) (hW : 0 ≤ W) (hp : Prob P) (hq : Prob Q)
    (hw : ∀ e, P e ≤ W) (hv : ∀ e, Q e ≤ W)
    (hB : |B| ≤ 1) (he : 0 ≤ ε) (hf : ∀ x, |f x| ≤ 1)
    (hs : PairOK d l β n R f B ε) :
    |avg d l β (fun σ => walk P n f σ * walk Q n f σ) - B| ≤
      ε + 2 * thin d (n+n) R W := by
  let p := Fin.append (fun _ : Fin n => P) (fun _ : Fin n => Q)
  have pp (i) : Prob (p i) ∧ ∀ e, p i e ≤ W := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [p,Fin.append_left] using And.intro hp hw
    · simpa only [p,Fin.append_right] using And.intro hq hv
  rw [avg_walk_mul]
  apply sep_weighted (p:=p) (fun i => (pp i).1) hW (fun i => (pp i).2) hB he
  · intro e
    refine (avg_abs_le _ _ hβ _).trans (avg_le_const _ _ _ _ hβ _ fun σ => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hf _)
  · intro e
    obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv (α:=E d l) n n).surjective e
    intro hh
    simp only [Fin.appendEquiv_apply,Function.comp_def,Fin.append_left,Fin.append_right]
    exact hs x y hh

lemma walk_sq (hβ : 0 ≤ β) (hW : 0 ≤ W) (hp : Prob P) (hq : Prob Q)
    (hw : ∀ e, P e ≤ W) (hv : ∀ e, Q e ≤ W)
    (hB : |B| ≤ 1) (he : 0 ≤ ε) (hf : ∀ x, |f x| ≤ 1)
    (hs : PairOK d l β n R f B ε) :
    avg d l β (fun σ => (walk P n f σ - walk Q n f σ)^2) ≤
      4*(ε + 2 * thin d (n+n) R W) := by
  have h₁ := (abs_le.mp (walk_pair hβ hW hp hp hw hw hB he hf hs)).2
  have h₂ := (abs_le.mp (walk_pair hβ hW hp hq hw hv hB he hf hs)).1
  have h₃ := (abs_le.mp (walk_pair hβ hW hq hq hv hv hB he hf hs)).2
  have h (x y : ℝ) : (x-y)^2 = x*x - 2*(x*y) + y*y := by ring
  simp only [h,avg_add,avg_sub,avg_mul_const]
  linarith only [h₁,h₂,h₃]

end
end Hide801
