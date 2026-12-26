import Mathlib

namespace PeakRiseProof
open Finset

private def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
private def W (t x : ℕ) := ((range t).filter (fun i => X i x % 2 = 1)).card

private theorem xzero (x : ℕ) : X 0 x = x := rfl
private theorem step (i x : ℕ) : X (i+1) x = T (X i x) := rfl
private theorem wzero (x : ℕ) : W 0 x = 0 := by simp [W]
private theorem wstep (i x : ℕ) :
    W (i+1) x = W i x + if X i x % 2 = 1 then 1 else 0 := by
  unfold W
  rw [range_add_one, filter_insert]
  split <;> simp [mem_filter]
private theorem teven (x : ℕ) (he : x % 2 = 0) : 2*T x = x := by
  unfold T
  rw [ite_eq_left he]
  omega
private theorem todd (x : ℕ) (ho : x % 2 = 1) : 2*T x = 3*x+1 := by
  unfold T
  rw [ite_eq_right (by omega : ¬ x % 2 = 0)]
  omega

private noncomputable def slack (m x i : ℕ) : ℝ :=
  (W i x : ℝ) - 3 * (m : ℝ) * Real.log (((2:ℝ)^i * (X i x : ℝ)) / ((3:ℝ)^(W i x) * (x : ℝ)))

private noncomputable def gain (k : ℕ) : ℝ :=
  (k:ℝ) - 3 + 3 * ((2:ℝ)/3)^k

-- An odd step contributes at most 1/(3X) to the logarithmic correction.
private theorem slack_step (m x i : ℕ) (hm : 0 < m) (hx : 0 < x) (hi : m ≤ X i x) :
    slack m x i + (if X i x % 2 = 1 then 1 - (m:ℝ) / (X i x:ℝ) else 0) ≤
      slack m x (i+1) := by
  have hp : 0 < (X i x : ℝ) := by exact_mod_cast lt_of_lt_of_le hm hi
  unfold slack
  rw [wstep, step, pow_succ (2:ℝ), mul_assoc ((2:ℝ)^i) 2]
  by_cases ho : X i x % 2 = 1
  · have he : 2 * (T (X i x) : ℝ) = 3 * (X i x : ℝ) + 1 := by
      exact_mod_cast todd (X i x) ho
    rw [ite_eq_left ho, ite_eq_left ho, he, pow_succ (3:ℝ), Nat.cast_add, Nat.cast_one]
    let c : ℝ := 1 + 1 / (3 * (X i x : ℝ))
    have cp : 0 < c := by unfold c; positivity
    have ratio :
        (2:ℝ)^i * (3 * (X i x : ℝ) + 1) / ((3:ℝ)^(W i x) * 3 * x) =
        ((2:ℝ)^i * (X i x : ℝ) / ((3:ℝ)^(W i x) * x)) * c := by
      unfold c
      field_simp
    rw [ratio, Real.log_mul (by positivity) cp.ne']
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos cp)
      (by positivity : 0 ≤ 3*(m:ℝ))
    have hc : 3 * (m:ℝ) * (c - 1) = (m:ℝ) / (X i x : ℝ) := by
      unfold c
      rw [add_sub_cancel_left]
      field_simp
    rw [hc] at h
    linarith only [h]
  · have he : 2 * (T (X i x) : ℝ) = (X i x : ℝ) := by
      exact_mod_cast teven (X i x) (by omega)
    rw [ite_eq_right ho, ite_eq_right ho, he, add_zero, add_zero]

-- Remove the interval with largest right endpoint. Every other interval
-- ends at or before its left endpoint, even if endpoints are shared.
private theorem pack (F : ℕ → ℝ) (u v : ℕ → ℕ) (g : ℕ → ℝ)
    (S : Finset ℕ) (A : ℕ)
    (mono : ∀ i j, i ≤ j → j ≤ A → F i ≤ F j)
    (hv : ∀ i ∈ S, u i < v i ∧ v i ≤ A)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ u j ∨ v j ≤ u i)
    (cost : ∀ i ∈ S, g i ≤ F (v i) - F (u i)) :
    ∑ i ∈ S, g i ≤ F A - F 0 := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · rw [he,sum_empty]
      exact sub_nonneg.mpr (mono _ _ (Nat.zero_le _) le_rfl)
    obtain ⟨k,hk,hmax⟩ := exists_max_image S v hn
    have kt := hv k hk
    have sub : S.erase k ⊆ S := erase_subset _ _
    have left : ∀ i ∈ S.erase k, u i < v i ∧ v i ≤ u k := by
      intro i hi
      have hi' := sub hi
      have h := hv i hi'
      have h' := hmax i hi'
      rcases sep i hi' k hk (mem_erase.mp hi).1 with e|e
      · exact ⟨h.1,e⟩
      · omega
    have small := ih (S.erase k) (erase_ssubset hk) (u k)
      (fun i j hij hj => mono i j hij (by omega)) left
      (fun i hi j hj => sep i (sub hi) j (sub hj)) (fun i hi => cost i (sub hi))
    rw [← sum_erase_add _ _ hk]
    linarith only [small, cost k hk, mono (v k) A kt.2 le_rfl]

private theorem inc (m x A : ℕ) (hm : 0 < m) (hx : 0 < x)
    (floorX : ∀ i : ℕ, i ≤ A → m ≤ X i x) :
    ∀ i j, i ≤ j → j ≤ A → slack m x i ≤ slack m x j := by
  intro i j hij hA
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h := floorX k (by omega)
    have h' : (m:ℝ) ≤ X k x := by exact_mod_cast h
    have hp : (0:ℝ) < X k x := by exact_mod_cast hm.trans_le h
    have hs := slack_step m x k hm hx h
    apply (ih (by omega)).trans
    split at hs
    · linarith [(div_le_one hp).mpr h']
    · simpa using hs

-- Walk backwards through the interval. Even steps preserve the required
-- rise; each odd step pays for one level of the geometric sum.
private theorem segment (m x A : ℕ) (hm : 0 < m) (hx : 0 < x)
    (floorX : ∀ i : ℕ, i ≤ A → m ≤ X i x)
    (u v k : ℕ) (hu : u ≤ v) (hv : v ≤ A)
    (h : 3^k * (X u x + 1) ≤ 2^k * (X v x + 1)) :
    gain k ≤ slack m x v - slack m x u := by
  induction v, hu using Nat.le_induction generalizing k with
  | base =>
    have ht := Nat.le_of_mul_le_mul_right h (by omega : 0 < X u x + 1)
    have hk : k = 0 := by
      by_contra hn
      exact (Nat.pow_lt_pow_left (by decide : 2 < 3) hn).not_ge ht
    simp [hk, gain]
  | succ v huv ih =>
    have mono := inc m x A hm hx floorX
    have hv' : v ≤ A := by omega
    cases k with
    | zero =>
      have := mono u (v+1) (by omega) hv
      norm_num [gain]
      linarith
    | succ k =>
      rw [step] at h
      by_cases he : X v x % 2 = 0
      · have ht := teven _ he
        have h' := h.trans (Nat.mul_le_mul_left _ (show T (X v x)+1 ≤ X v x+1 by omega))
        have prev := ih (k+1) hv' h'
        linarith only [prev,mono v (v+1) (by omega) hv]
      have ho : X v x % 2 = 1 := by omega
      have ht := todd _ ho
      have h' : 3^k * (X u x + 1) ≤ 2^k * (X v x + 1) := by
        rw [pow_succ, pow_succ, mul_assoc, mul_assoc (2^k),
          show 2*(T (X v x)+1) = 3*(X v x+1) by omega] at h
        rw [mul_left_comm (3^k) 3, mul_left_comm (2^k) 3] at h
        exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
      have hnum : 3^k * m ≤ 2^k * X v x := by
        have h1 := floorX u (by omega)
        have a := Nat.mul_le_mul_left (3^k) h1
        have b : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
        rw [Nat.mul_add, Nat.mul_add, mul_one, mul_one] at h'
        omega
      have hp : 0 < (X v x:ℝ) := by exact_mod_cast hm.trans_le (floorX _ hv')
      have hratio : (m:ℝ) / X v x ≤ ((2:ℝ)/3)^k := by
        rw [div_pow, div_le_div_iff₀ hp (by positivity), mul_comm (m:ℝ)]
        exact_mod_cast hnum
      have hstep := slack_step m x v hm hx (floorX _ hv')
      rw [ite_eq_left ho] at hstep
      have hgain : gain (k+1) = gain k + 1 - ((2:ℝ)/3)^k := by
        unfold gain
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        ring
      rw [hgain]
      have prev := ih k hv' h'
      linarith only [prev, hstep, hratio]

end PeakRiseProof

open PeakRiseProof in
theorem Conjectures.Collatz.PeakRiseBudget : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; ∀ (x A m : ℕ) (S : Finset ℕ) (u v l : ℕ → ℕ), 0 < m → (∀ i : ℕ, i ≤ A → m ≤ X i x) → (∀ i ∈ S, u i < v i ∧ v i ≤ A ∧ 3 ^ (l i) * (X (u i) x + 1) ≤ 2 ^ (l i) * (X (v i) x + 1)) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ≤ u j ∨ v j ≤ u i) → 3 * (m : ℝ) * Real.log (((2 : ℝ) ^ A * (X A x : ℝ)) / ((3 : ℝ) ^ (W A x) * (x : ℝ))) + (∑ i ∈ S, ((l i : ℝ) - 3 + 3 * ((2 : ℝ) / 3) ^ (l i))) ≤ (W A x : ℝ))) := by
  dsimp only
  intro x A m S u v l hm floorX rises sep
  have h0 : m ≤ x := floorX 0 (Nat.zero_le A)
  have hx := hm.trans_le h0
  have h := pack (slack m x) u v (fun i => gain (l i)) S A (inc m x A hm hx floorX)
    (fun i hi => ⟨(rises i hi).1,(rises i hi).2.1⟩) sep
    (fun i hi => segment m x A hm hx floorX _ _ _ (rises i hi).1.le
      (rises i hi).2.1 (rises i hi).2.2)
  have hz : slack m x 0 = 0 := by
    simp [slack, wzero, xzero, ne_of_gt hx]
  rw [hz, sub_zero] at h
  exact (le_sub_iff_add_le'.mp h)
