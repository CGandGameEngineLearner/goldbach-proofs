import Conjectures.EdgePublic.TothConditionalHistoryPath.RawPath

/- The path-switching argument adapts Usha411 in
   Conjectures.EdgePublic.TothQuantitativePrefixLaw, by ushuaia05,
   commit 46f2727af48528cbd27dba887d5f64981926c550 (Apache-2.0),
   and the earlier TothEarlyWindowSharpCovariance argument by overmanou.
   Here the path functional is arbitrary, the two edge words share one
   initial permutation, and the comparison is centered conditionally. -/

namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Usha411

variable {k h : ℕ}

def record (η : ℝ) (u : Fin h → Bool) (p : Fin h → Fin k × Fin k)
    (π : Equiv.Perm (Fin k)) : List (ℕ → ℝ) :=
  List.ofFn fun j : Fin (h+1) => readK k η (π * (((List.finRange h).take j.val).map
    (fun i => if u i then Equiv.swap (p i).1 (p i).2 else 1)).prod)

def branchVal (η : ℝ) (F : List (ℕ → ℝ) → ℝ) (L : List (ℕ → ℝ))
    (u : Fin h → Bool) (π : Equiv.Perm (Fin k)) :=
  1 / (k : ℝ)^(2*h) * ∑ p, F (L ++ record η u p π)

lemma recordStep (η : ℝ) (b : Bool) (u : Fin h → Bool)
    (q : Fin k × Fin k) (p : Fin h → Fin k × Fin k) (π : Equiv.Perm (Fin k)) :
    record η (Fin.cons b u) (Fin.cons q p) π =
      readK k η π :: record η u p (π * if b then Equiv.swap q.1 q.2 else 1) := by
  unfold record
  rw [List.ofFn_succ, List.finRange_succ (n := h)]
  simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, mul_one,
    Fin.val_succ, List.take_succ_cons, ← List.map_take, List.map_cons, Fin.cons_zero,
    List.map_map, Function.comp_def, Fin.cons_succ, List.prod_cons, mul_assoc]

lemma branch_rec (hk : 1 ≤ k) (η : ℝ) (F : List (ℕ → ℝ) → ℝ) (L : List (ℕ → ℝ))
    (b : Bool) (u : Fin h → Bool) (π : Equiv.Perm (Fin k)) :
    branchVal η F L (Fin.cons b u) π =
      (if b then K_op k (branchVal η F (L ++ [readK k η π]) u) π
       else branchVal η F (L ++ [readK k η π]) u π) := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  unfold branchVal
  rw [pairSplit, Nat.mul_add, Nat.mul_one, pow_add]
  simp_rw [recordStep]
  simp only [List.append_assoc, List.singleton_append]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mul_one, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  · simp only [ite_true, K_op, Fintype.sum_prod_type, ← mul_sum]
    ring

lemma recExpand (hk : 1 ≤ k) (η q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (h : ℕ) (L : List (ℕ → ℝ)) :
    recPath k η q F h L = fun π => ∑ u : Fin h → Bool, maskWeight q u * branchVal η F L u π := by
  induction h generalizing L with
  | zero =>
    funext π
    change F (L ++ [readK k η π]) = _
    simp [maskWeight, branchVal, record]
  | succ h ih =>
    funext π
    rw [rec_succ, ih, kSumBranch, pairSplit, Fintype.sum_bool]
    simp_rw [weightStep, branch_rec hk]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    ring

lemma mask_mass (q : ℝ) (h : ℕ) : (∑ u : Fin h → Bool, maskWeight q u) = 1 := by
  induction h with
  | zero => simp [maskWeight]
  | succ h ih =>
    rw [pairSplit, Fintype.sum_bool]
    simp_rw [weightStep]
    simp only [ite_true, Bool.false_eq_true, ite_false, ← mul_sum, ih]
    ring

def center (x y : ℝ) : ℝ := (x-y)/2

lemma center_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |center x y| ≤ 1 := by
  unfold center
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub x y]

def centered (η q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (u : Fin h → Bool) (p : Fin h → Fin k × Fin k) (π : Equiv.Perm (Fin k)) :=
  center (F (record η u p π)) (finitePath k η q F h π)

def cb (η q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (u : Fin h → Bool) (π : Equiv.Perm (Fin k)) :=
  1 / (k : ℝ)^(2*h) * ∑ p, centered η q F u p π

lemma centered_zero (hk : 1 ≤ k) (η q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (h : ℕ) (π : Equiv.Perm (Fin k)) :
    (∑ u : Fin h → Bool, maskWeight q u * cb η q F u π) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have eq (u : Fin h → Bool) :
      cb η q F u π = (branchVal η F [] u π - finitePath k η q F h π)/2 := by
    unfold cb centered center branchVal
    rw [← Finset.sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, pairCard]
    simp only [List.nil_append]
    field_simp
  simp_rw [eq, ← mul_div_assoc, mul_sub]
  rw [← Finset.sum_div, sum_sub_distrib, ← sum_mul, mask_mass, one_mul]
  have a := congrFun (recExpand hk η q F h []) π
  change finitePath k η q F h π = _ at a
  rw [← a, sub_self, zero_div]

lemma sum_fork {α : Type} [Fintype α] (n : ℕ) (f g : (Fin n → α) → ℝ) :
    (∑ e : Fin (n+n) → α, f (e ∘ Fin.castAdd n) * g (e ∘ Fin.natAdd n)) =
      (∑ a, f a) * (∑ b, g b) := by
  have hh := (Fin.appendEquiv (α:=α) n n).symm.sum_comp (fun p => f p.1 * g p.2)
  rw [Fintype.sum_prod_type] at hh
  exact hh.trans (by simp_rw [← mul_sum, ← sum_mul])

lemma prod_fork {α : Type} (n : ℕ) (f : Fin (n+n) → α) (w : α → ℝ) :
    (∏ i, w (f i)) = (∏ i, w ((f ∘ Fin.castAdd n) i)) * (∏ i, w ((f ∘ Fin.natAdd n) i)) :=
  Fin.prod_univ_add _

def pairBoth (η q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (u : Fin (h+h) → Bool) (p : Fin (h+h) → Fin k × Fin k) (π : Equiv.Perm (Fin k)) :=
  centered η q F (u ∘ Fin.castAdd h) (p ∘ Fin.castAdd h) π *
  centered η q F (u ∘ Fin.natAdd h) (p ∘ Fin.natAdd h) π

def maskBoth (k : ℕ) (η q : ℝ) (F : List (ℕ → ℝ) → ℝ) (u : Fin (h+h) → Bool) :=
  unifK k (fun π => 1 / (k:ℝ)^(2*(h+h)) * ∑ p, pairBoth η q F u p π)

lemma maskBoth_zero (hk : 1 ≤ k) (η q : ℝ) (F : List (ℕ → ℝ) → ℝ) (h : ℕ) :
    (∑ u : Fin (h+h) → Bool, maskWeight q u * maskBoth k η q F u) = 0 := by
  have aux (u : Fin (h+h) → Bool) (π : Equiv.Perm (Fin k)) :
      1 / (k:ℝ)^(2*(h+h)) * ∑ p, pairBoth η q F u p π =
      cb η q F (u ∘ Fin.castAdd h) π * cb η q F (u ∘ Fin.natAdd h) π := by
    unfold cb pairBoth
    rw [sum_fork h (fun p => centered η q F (u ∘ Fin.castAdd h) p π)
      (fun p => centered η q F (u ∘ Fin.natAdd h) p π), mul_add, pow_add]
    ring
  unfold maskBoth
  simp_rw [aux]
  have eq (π : Equiv.Perm (Fin k)) :
      (∑ u : Fin (h+h) → Bool, maskWeight q u *
        (cb η q F (u ∘ Fin.castAdd h) π * cb η q F (u ∘ Fin.natAdd h) π)) = 0 := by
    let A (v : Fin h → Bool) := maskWeight q v * cb η q F v π
    calc
      _ = ∑ u : Fin (h+h) → Bool, A (u ∘ Fin.castAdd h) * A (u ∘ Fin.natAdd h) := by
        apply sum_congr rfl
        intro u _
        unfold A maskWeight
        rw [Fin.prod_univ_add]
        simp only [Function.comp_apply]
        ring
      _ = 0 := by rw [sum_fork h A A, show (∑ v, A v) = 0 from centered_zero hk η q F h π, zero_mul]
  have hz := congrArg (unifK k) (funext eq)
  simp only [unifK_sum, unifK_smul, unifK_const] at hz
  exact hz


end
end Path765
