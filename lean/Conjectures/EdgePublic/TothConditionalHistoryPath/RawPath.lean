import Conjectures.EdgePublic.TothConditionalHistoryPath.Base

namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Usha411

def rawSide {d l n : ℕ} (F : List (ℕ → ℝ) → ℝ)
    (e : Fin n → E d l) (σ : Equiv.Perm (X d l)) :=
  F (List.ofFn (fun j : Fin (n+1) => ranks d l
    (σ * (((List.finRange n).take j.val).map (fun i => step d l (e i))).reverse.prod)))

lemma actual_eq {d l : ℕ} (F : List (ℕ → ℝ) → ℝ) (n : ℕ) (σ : Equiv.Perm (X d l)) :
    actual d l F n σ = edgeAvg d l n (fun e => rawSide F e σ) := by
  unfold actual edgeAvg rawSide
  rw [card_E, Nat.cast_mul, one_div, div_eq_inv_mul]
  refine congrArg (fun x : ℝ => (((d:ℝ)*V d l)^n)⁻¹ * x) ?_
  refine sum_congr rfl fun e _ => congrArg F (congrArg List.ofFn ?_)
  exact funext fun j => ranks_mul_comm d l σ _

lemma actual_bound {d l : ℕ} (hd : 3 ≤ d)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F) (n : ℕ) (σ : Equiv.Perm (X d l)) :
    |actual d l F n σ| ≤ 1 := by
  rw [actual_eq]
  exact edgeAvg_le_of_bound (by omega) fun e => hf.1 _

def readK (k : ℕ) (u : ℝ) (π : Equiv.Perm (Fin k)) (i : ℕ) := u * ranksK k π i

def recPath (k : ℕ) (u q : ℝ) (F : List (ℕ → ℝ) → ℝ) (n : ℕ)
    (p : List (ℕ → ℝ)) (π : Equiv.Perm (Fin k)) :=
  let go := fun (h : List (ℕ → ℝ) → Equiv.Perm (Fin k) → ℝ) (p : List (ℕ → ℝ)) γ =>
    (1-q)*h (p ++ [readK k u γ]) γ + q * K_op k (h (p ++ [readK k u γ])) γ
  (go^[n] (fun p γ => F (p ++ [readK k u γ]))) p π

lemma rec_succ {k : ℕ} (u q : ℝ) (F : List (ℕ → ℝ) → ℝ) (n : ℕ)
    (p : List (ℕ → ℝ)) (π : Equiv.Perm (Fin k)) :
    recPath k u q F (n+1) p π =
      (1-q)*recPath k u q F n (p ++ [readK k u π]) π +
       q * K_op k (recPath k u q F n (p ++ [readK k u π])) π := by
  unfold recPath
  simp only [Function.iterate_succ_apply']

lemma finite_bound {k : ℕ} (hk : 1 ≤ k)
    (u q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    (n : ℕ) (π : Equiv.Perm (Fin k)) :
    |finitePath k u q F n π| ≤ 1 := by
  suffices h : ∀ p γ, |recPath k u q F n p γ| ≤ 1 from h [] π
  induction n with
  | zero => exact fun p γ => hf.1 _
  | succ n ih =>
    intro p γ
    rw [rec_succ]
    exact Usha411.chMix hq hq' zero_le_one (ih _) γ

lemma readK_conj {k : ℕ} (u : ℝ) (γ π : Equiv.Perm (Fin k)) :
    readK k u (γ * π * γ⁻¹) = readK k u π := by
  funext i
  unfold readK
  rw [ranksK_conj_inv]

lemma finite_conj {k : ℕ} (u q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (n : ℕ) (γ π : Equiv.Perm (Fin k)) :
    finitePath k u q F n (γ * π * γ⁻¹) = finitePath k u q F n π := by
  suffices h : ∀ p ρ, recPath k u q F n p (γ * ρ * γ⁻¹) = recPath k u q F n p ρ from h [] π
  induction n with
  | zero =>
    intro p ρ
    change F (p ++ [readK k u (γ * ρ * γ⁻¹)]) = F (p ++ [readK k u ρ])
    rw [readK_conj]
  | succ n ih =>
    intro p ρ
    rw [rec_succ, rec_succ, readK_conj, ih]
    refine congrArg (fun r => (1-q)*recPath k u q F n (p ++ [readK k u ρ]) ρ + q * r) ?_
    unfold K_op
    apply congrArg ((1 / (k:ℝ)^2) * ·)
    rw [← Equiv.sum_comp γ]
    apply sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp γ]
    apply sum_congr rfl
    intro j _
    rw [Equiv.swap_apply_apply, show γ * ρ * γ⁻¹ * (γ * Equiv.swap i j * γ⁻¹) =
       γ * (ρ * Equiv.swap i j) * γ⁻¹ by group]
    exact ih _ _


end
end Path765
