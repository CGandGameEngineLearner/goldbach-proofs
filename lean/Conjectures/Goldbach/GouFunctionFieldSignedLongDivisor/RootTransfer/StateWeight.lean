import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.SheetEstimates

/-!
# Counting the states of the coefficient transfer

Each variable contributes a two-term subset factor and one geometric
series. The displacement cut N is absent from the upper bound.
-/

noncomputable section
open scoped Classical BigOperators
open Dwork TgfqtShortProof Finset LongDivisor

namespace RootTransfer

variable {n N k : ℕ} {c : ℝ}

def stateBase (c : ℝ) :=
  c ^ (1/8:ℝ) * (1+decayC c 1) * (1/(1-decayC c (1/2)))

theorem decay_half_lt (hc : 1 < c) : decayC c (1/2) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hc (by norm_num)

theorem stateBase_pos (hc : 1 < c) : 0 < stateBase c := by
  have := decayC_pos hc 1
  have := sub_pos.mpr (decay_half_lt hc)
  unfold stateBase
  positivity

def stateCost (c : ℝ) (n N k : ℕ) := stateWeightC c (fun _ : State n N k => 0) price

theorem stateCost_nn (hc : 1 < c) (n N k : ℕ) : 0 ≤ stateCost c n N k :=
  stateWeightC_nn hc _ _

def indexBox (d : Cut (Fin n) N) (i : Fin n) : Fin (N+1) :=
  ⟨d.val i,Nat.lt_succ_of_le ((Finsupp.le_degree i d.val).trans d.prop)⟩

theorem indexBox_inj : Function.Injective (indexBox (n:=n) (N:=N)) := by
  intro d e h
  apply Cut.inj
  ext i
  exact congrArg Fin.val (congrFun h i)

theorem index_sum (hc : 1 < c) (n N : ℕ) :
    (∑ d : Cut (Fin n) N, decayC c (1/2)^d.val.degree) ≤ (1/(1-decayC c (1/2)))^n := by
  let z := decayC c (1/2)
  have hz : 0 ≤ z := (decayC_pos hc _).le
  have hbox := box_product (indexBox (n:=n) (N:=N)) indexBox_inj
    (fun _ v => z^v.val) (fun _ _ => pow_nonneg hz _)
  have hd (d : Cut (Fin n) N) : (∏ i, z ^ (indexBox d i).val) = z^d.val.degree := by
    rw [prod_pow_eq_pow_sum]
    exact congrArg (z^·) (Finsupp.sum_fintype d.val (fun _ n => n) (by simp)).symm
  simp only [hd,prod_const,card_univ,Fintype.card_fin] at hbox
  exact hbox.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hz _)
    (geom_fin hz (decay_half_lt hc) _) _)

theorem pick_sum (n : ℕ) (z : ℝ) :
    (∑ k ∈ range (n+1), ∑ _ : Pick (Fin n) k, z^k) = (1+z)^n := by
  have h := Finset.prod_one_add (f:=fun _ : Fin n => z) univ
  simp only [powerset_univ,prod_const,card_univ,Fintype.card_fin] at h
  rw [h,← sum_fiberwise_of_maps_to (g:=fun s : Finset (Fin n) => s.card) (t:=range (n+1))
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ s).trans (Fintype.card_fin n).le)))]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_subtype _ (fun s => show s ∈ univ.filter (fun s : Finset (Fin n) => s.card = k) ↔
    s.card = k by simp)]
  exact sum_congr rfl fun s _ => by rw [s.property]

theorem state_term (hc : 1 < c) (i : State n N k) :
    decayC c (0 + price i) =
      (c^(1/8:ℝ))^n * decayC c 1 ^ k * decayC c (1/2)^i.2.val.degree := by
  have he : 0 + price i =
      (-(1/8:ℝ))*n + 1*k + (1/2:ℝ)*i.2.val.degree := by unfold price; ring
  rw [he,decayC_add hc,decayC_add hc,decayC_mul hc,decayC_mul hc,decayC_mul hc]
  simp [decayC]

theorem state_sum (hc : 1 < c) (n N : ℕ) :
    (∑ k ∈ range (n+1), stateCost c n N k) ≤ stateBase c ^ n := by
  let A := ∑ d : Cut (Fin n) N, decayC c (1/2)^d.val.degree
  have h (k : ℕ) :
      stateCost c n N k = (c^(1/8:ℝ))^n * (∑ _ : Pick (Fin n) k, decayC c 1 ^ k) * A := by
    unfold stateCost stateWeightC A
    rw [Fintype.sum_prod_type]
    simp only [state_term hc,mul_sum,sum_mul]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [← Finset.sum_mul,← Finset.mul_sum,pick_sum,stateBase,mul_pow,mul_pow]
  have := decayC_pos hc 1
  exact mul_le_mul_of_nonneg_left (index_sum hc n N) (by positivity)

end RootTransfer
