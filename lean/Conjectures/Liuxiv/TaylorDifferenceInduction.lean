import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Taylor-coefficient strong induction for commuting difference operators

Formalizes the algebraic strong-induction step in the proof of Theorem 3.2 (p. 13) of
Jihao Liu, *Global Langlands functoriality over function fields*, `liuxiv:2612.0205v1`.

Given a family of pairwise commuting endomorphism Taylor-coefficient sequences `P a i`
preserving a submodule `D` and satisfying the Cauchy-product recurrence
`∑ i ∈ Finset.range (k + 1), P a i (f (k - i)) ∈ D`, every product of `k + 1` zero-order
operators `P (a 0) 0 * ⋯ * P (a k) 0` maps `f k` into `D`. In particular, for Bernstein–Lapid
Lemma 9.1, repeating the zero-order difference-operator character list `k + 1` times annihilates
the `k`-th Taylor coefficient modulo `D`.
-/

namespace Liuxiv.TaylorDifferenceInduction

section GeneralInduction

variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {Λ : Type*}

/-- Ordered product of `k + 1` zero-order operators `P (a 0) 0 * ⋯ * P (a k) 0`. -/
def zeroOrderProd (P : Λ → ℕ → Module.End R M) (k : ℕ) (a : Fin (k + 1) → Λ) :
    Module.End R M :=
  (List.ofFn (fun r : Fin (k + 1) => P (a r) 0)).prod

/-- List-indexed ordered product of zero-order operators, used for clean prefix/suffix splitting. -/
def listZeroOrderProd (P : Λ → ℕ → Module.End R M) (L : List Λ) : Module.End R M :=
  (L.map fun a => P a 0).prod

theorem zeroOrderProd_eq_listZeroOrderProd (P : Λ → ℕ → Module.End R M)
    (k : ℕ) (a : Fin (k + 1) → Λ) :
    zeroOrderProd P k a = listZeroOrderProd P (List.ofFn a) := by
  simp [zeroOrderProd, listZeroOrderProd, List.map_ofFn, Function.comp_def]

/-- Any product of zero-order operators preserves an invariant submodule `D`. -/
theorem listZeroOrderProd_mem_submodule (P : Λ → ℕ → Module.End R M)
    (D : Submodule R M) (hD : ∀ (a : Λ) (i : ℕ), ∀ x ∈ D, P a i x ∈ D)
    (L : List Λ) {x : M} (hx : x ∈ D) :
    listZeroOrderProd P L x ∈ D := by
  induction L with
  | nil =>
    simpa [listZeroOrderProd] using hx
  | cons b L ih =>
    simp only [listZeroOrderProd, List.map_cons, List.prod_cons, mul_apply_eq_comp]
    exact hD b 0 _ ih

/-- Commutativity of any single Taylor-coefficient operator `P a i` with an ordered product
of zero-order operators. -/
theorem commute_listZeroOrderProd (P : Λ → ℕ → Module.End R M)
    (hcomm : ∀ (a b : Λ) (i j : ℕ), Commute (P a i) (P b j))
    (a : Λ) (i : ℕ) (L : List Λ) :
    Commute (P a i) (listZeroOrderProd P L) := by
  induction L with
  | nil =>
    simp [listZeroOrderProd]
  | cons b L ih =>
    simp only [listZeroOrderProd, List.map_cons, List.prod_cons]
    exact (hcomm a b i 0).mul_right ih

/-- Commuting decomposition identity on the Cauchy recurrence: applying a product `Q` of
zero-order operators to the `k`-th Cauchy recurrence separates the leading term `Q (P a 0 (f k))`
from the higher-order tail `∑ i < k, P a (i + 1) (Q (f (k - (i + 1))))`. -/
theorem listZeroOrderProd_cauchy_decomp (P : Λ → ℕ → Module.End R M)
    (hcomm : ∀ (a b : Λ) (i j : ℕ), Commute (P a i) (P b j))
    (L : List Λ) (a : Λ) (f : ℕ → M) (k : ℕ) :
    listZeroOrderProd P (a :: L) (f k) +
        ∑ i ∈ Finset.range k, P a (i + 1) (listZeroOrderProd P L (f (k - (i + 1)))) =
      listZeroOrderProd P L (∑ i ∈ Finset.range (k + 1), P a i (f (k - i))) := by
  rw [Finset.sum_range_succ', map_add, map_sum, Nat.sub_zero]
  rw [add_comm (listZeroOrderProd P (a :: L) (f k))]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hc := (commute_listZeroOrderProd P hcomm a (i + 1) L).eq
    change (P a (i + 1) * listZeroOrderProd P L) (f (k - (i + 1))) =
      (listZeroOrderProd P L * P a (i + 1)) (f (k - (i + 1)))
    rw [hc]
  · have hc := (commute_listZeroOrderProd P hcomm a 0 L).eq
    change (P a 0 * listZeroOrderProd P L) (f k) = listZeroOrderProd P L (P a 0 (f k))
    rw [hc, mul_apply_eq_comp]

/-- List version of the strong induction: any list `L` of length `k + 1` of parameters has
`listZeroOrderProd P L (f k) ∈ D`. -/
theorem listZeroOrderProd_mem (P : Λ → ℕ → Module.End R M)
    (hcomm : ∀ (a b : Λ) (i j : ℕ), Commute (P a i) (P b j))
    (D : Submodule R M) (hD : ∀ (a : Λ) (i : ℕ), ∀ x ∈ D, P a i x ∈ D)
    (f : ℕ → M)
    (hrec : ∀ (a : Λ) (k : ℕ), (∑ i ∈ Finset.range (k + 1), P a i (f (k - i))) ∈ D) :
    ∀ (k : ℕ) (L : List Λ), L.length = k + 1 → listZeroOrderProd P L (f k) ∈ D := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro L hlen
    cases L with
    | nil => simp at hlen
    | cons a L' =>
      have hlen' : L'.length = k := by simpa using hlen
      have hdecomp := listZeroOrderProd_cauchy_decomp P hcomm L' a f k
      have hsum : listZeroOrderProd P L' (∑ i ∈ Finset.range (k + 1), P a i (f (k - i))) ∈ D :=
        listZeroOrderProd_mem_submodule P D hD L' (hrec a k)
      have htail :
          (∑ i ∈ Finset.range k, P a (i + 1) (listZeroOrderProd P L' (f (k - (i + 1))))) ∈ D := by
        refine Submodule.sum_mem D fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hlt : k - (i + 1) < k := by omega
        apply hD a (i + 1)
        let m : ℕ := L'.length - (k - (i + 1) + 1)
        have hsplit : L' = L'.take m ++ L'.drop m := (List.take_append_drop m L').symm
        have hdrop_len : (L'.drop m).length = (k - (i + 1)) + 1 := by
          rw [List.length_drop]
          omega
        have hdrop_mem : listZeroOrderProd P (L'.drop m) (f (k - (i + 1))) ∈ D :=
          ih (k - (i + 1)) hlt (L'.drop m) hdrop_len
        have hprod_append :
            listZeroOrderProd P L' =
              listZeroOrderProd P (L'.take m) * listZeroOrderProd P (L'.drop m) := by
          conv_lhs => rw [hsplit]
          simp [listZeroOrderProd]
        rw [hprod_append, mul_apply_eq_comp]
        exact listZeroOrderProd_mem_submodule P D hD (L'.take m) hdrop_mem
      have hdiff := D.sub_mem hsum htail
      rw [← hdecomp] at hdiff
      simpa using hdiff

/-- Main Theorem 1: for every `k : ℕ` and every `(k + 1)`-tuple `a : Fin (k + 1) → Λ`,
the ordered product `zeroOrderProd P k a` maps `f k` into the invariant submodule `D`. -/
theorem zeroOrderProd_mem (P : Λ → ℕ → Module.End R M)
    (hcomm : ∀ (a b : Λ) (i j : ℕ), Commute (P a i) (P b j))
    (D : Submodule R M) (hD : ∀ (a : Λ) (i : ℕ), ∀ x ∈ D, P a i x ∈ D)
    (f : ℕ → M)
    (hrec : ∀ (a : Λ) (k : ℕ), (∑ i ∈ Finset.range (k + 1), P a i (f (k - i))) ∈ D)
    (k : ℕ) (a : Fin (k + 1) → Λ) :
    zeroOrderProd P k a (f k) ∈ D := by
  rw [zeroOrderProd_eq_listZeroOrderProd]
  exact listZeroOrderProd_mem P hcomm D hD f hrec k (List.ofFn a) (List.length_ofFn)

/-- Main Theorem 2 (quotient / `D = ⊥` form): when `∑_{i=0}^k P a i (f (k - i)) = 0` for all
`a` and `k`, every product of `k + 1` zero-order operators annihilates `f k`. -/
theorem zeroOrderProd_eq_zero (P : Λ → ℕ → Module.End R M)
    (hcomm : ∀ (a b : Λ) (i j : ℕ), Commute (P a i) (P b j))
    (f : ℕ → M)
    (hrec : ∀ (a : Λ) (k : ℕ), (∑ i ∈ Finset.range (k + 1), P a i (f (k - i))) = 0)
    (k : ℕ) (a : Fin (k + 1) → Λ) :
    zeroOrderProd P k a (f k) = 0 := by
  have hmem := zeroOrderProd_mem P hcomm (⊥ : Submodule R M)
    (fun a i x hx => by
      have hx0 : x = 0 := (Submodule.mem_bot R).mp hx
      rw [hx0, map_zero]
      exact Submodule.zero_mem ⊥)
    f (fun a n => by rw [hrec a n]; exact Submodule.zero_mem ⊥) k a
  exact (Submodule.mem_bot R).mp hmem

/-- Main Theorem 3 (Bernstein–Lapid Lemma 9.1 repeated character list corollary):
if each zero-order operator `P a 0` is the difference-operator product
`∏_{j : Fin m} (T (a j) - χ j (a j) • 1)`, then repeating the character list `k + 1` times
with arbitrary independent shift tuples `a : Fin (k + 1) → Fin m → A` maps `f k` into `D`.
Covers empty lists `m = 0` and repeated characters without extra hypotheses. -/
theorem repeated_difference_list_mem {A : Type*}
    (T : A → Module.End R M) (m : ℕ) (χ : Fin m → A → R)
    (P : (Fin m → A) → ℕ → Module.End R M)
    (hP0 : ∀ a : Fin m → A,
      P a 0 = (List.ofFn (fun j : Fin m => T (a j) - χ j (a j) • (1 : Module.End R M))).prod)
    (hcomm : ∀ (a b : Fin m → A) (i j : ℕ), Commute (P a i) (P b j))
    (D : Submodule R M) (hD : ∀ (a : Fin m → A) (i : ℕ), ∀ x ∈ D, P a i x ∈ D)
    (f : ℕ → M)
    (hrec : ∀ (a : Fin m → A) (k : ℕ), (∑ i ∈ Finset.range (k + 1), P a i (f (k - i))) ∈ D)
    (k : ℕ) (a : Fin (k + 1) → Fin m → A) :
    ((List.ofFn (fun r : Fin (k + 1) =>
        List.ofFn (fun j : Fin m => T (a r j) - χ j (a r j) • (1 : Module.End R M)))).flatten).prod
      (f k) ∈ D := by
  have hmem := zeroOrderProd_mem P hcomm D hD f hrec k a
  have hflat :
      ((List.ofFn (fun r : Fin (k + 1) =>
          List.ofFn (fun j : Fin m => T (a r j) - χ j (a r j) • (1 : Module.End R M)))).flatten).prod =
        zeroOrderProd P k a := by
    rw [List.prod_flatten, List.map_ofFn]
    simp only [zeroOrderProd, Function.comp_def, hP0]
  rw [hflat]
  exact hmem

end GeneralInduction

section SharpnessExample

/-!
### Non-emptiness and `k = 1` sharpness witness

Take `R = ℚ`, `M = ℕ → ℚ`, `Λ = Unit`, `D = ⊥`, with the formal Taylor operator
`P () t = shiftOp - t • 1` (where `(shiftOp v) n = v (n + 1)`) and standard basis sequence
`f k = e_k`. This satisfies `hcomm`, `hD`, and `hrec` for every `k : ℕ`, while at `k = 1`
we have `P () 0 (f 1) = e_0 ≠ 0` and `(P a₀ 0 * P a₁ 0) (f 1) = 0`, showing that `k + 1`
repetitions cannot be reduced to `k`.
-/

/-- Left shift operator on `ℕ → ℚ`: `(shiftOp v) n = v (n + 1)`. -/
def shiftOp : Module.End ℚ (ℕ → ℚ) where
  toFun v n := v (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Taylor operator family `P () t = shiftOp - t • 1` on `ℕ → ℚ`. -/
def sharpnessOp : Unit → ℕ → Module.End ℚ (ℕ → ℚ)
  | (), 0 => shiftOp
  | (), 1 => -(1 : Module.End ℚ (ℕ → ℚ))
  | (), _ + 2 => 0

/-- Standard basis sequence `f k = e_k` in `ℕ → ℚ`. -/
def sharpnessSeq (k : ℕ) : ℕ → ℚ := fun n => if n = k then 1 else 0

theorem sharpnessOp_comm (a b : Unit) (i j : ℕ) :
    Commute (sharpnessOp a i) (sharpnessOp b j) := by
  cases a; cases b
  cases i with
  | zero =>
    cases j with
    | zero => exact Commute.refl _
    | succ j =>
      cases j with
      | zero => simp [sharpnessOp, Commute, SemiconjBy]
      | succ j => simp [sharpnessOp, Commute, SemiconjBy]
  | succ i =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [sharpnessOp, Commute, SemiconjBy]
      | succ j =>
        cases j with
        | zero => simp [sharpnessOp, Commute, SemiconjBy]
        | succ j => simp [sharpnessOp, Commute, SemiconjBy]
    | succ i => simp [sharpnessOp, Commute, SemiconjBy]

theorem sharpnessOp_mem_bot (a : Unit) (i : ℕ) (x : ℕ → ℚ) (hx : x ∈ (⊥ : Submodule ℚ (ℕ → ℚ))) :
    sharpnessOp a i x ∈ (⊥ : Submodule ℚ (ℕ → ℚ)) := by
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

theorem sharpnessSeq_rec (a : Unit) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), sharpnessOp a i (sharpnessSeq (k - i))) = 0 := by
  cases a
  cases k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, sharpnessOp]
    funext n
    simp [shiftOp, sharpnessSeq]
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest :
        (∑ x ∈ Finset.range k, sharpnessOp () (x + 1 + 1) (sharpnessSeq (k + 1 - (x + 1 + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [sharpnessOp]
    rw [hrest, zero_add]
    simp only [Nat.sub_zero, Nat.add_sub_cancel, sharpnessOp, LinearMap.neg_apply,
      one_apply_eq_self]
    funext n
    simp [shiftOp, sharpnessSeq]

theorem sharpness_k1_first_ne_zero :
    sharpnessOp () 0 (sharpnessSeq 1) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [sharpnessOp, shiftOp, sharpnessSeq] at h0

theorem sharpness_k1_second_eq_zero (a₀ a₁ : Unit) :
    (sharpnessOp a₀ 0 * sharpnessOp a₁ 0) (sharpnessSeq 1) = 0 := by
  have h := zeroOrderProd_eq_zero sharpnessOp sharpnessOp_comm sharpnessSeq sharpnessSeq_rec
    1 (fun r : Fin 2 => if r.1 = 0 then a₀ else a₁)
  simpa [zeroOrderProd, List.ofFn_succ] using h

end SharpnessExample

end Liuxiv.TaylorDifferenceInduction
