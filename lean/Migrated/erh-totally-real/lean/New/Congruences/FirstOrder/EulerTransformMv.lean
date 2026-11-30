import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Complex.LocallyUniformLimit
import New.Congruences.FirstOrder.EulerTransform

/-!
# Euler's transformation in several variables

Prerequisite DR-2 (several variables, abstract part) of the Shintani–Cassou-Noguès route to
`ERH.DeligneRibetInput`. A cone sum is `∑_{m ∈ ℕ^ι} ξ^m f(m)`, `ξ^m = ∏ᵢ ξᵢ ^ mᵢ`. Its Euler
transform of order `k` is the family of coefficients of `(∑ f(m) X^m) · ∏ᵢ (1 - Xᵢ) ^ k`. Here it
is built from first-order operators, with no power series:

* `diffAt i b`: the backward difference of `b : (ι → ℕ) → ℂ` in the variable `i`, with `b`
  extended by zero (`b m - b (m - eᵢ)`, the second term absent when `mᵢ = 0`); the operators
  `diffAt i` commute (`diffAt_comm`);
* `iterate_diffAt_apply`: the `k`-th iterate of `diffAt i` is the one-variable `eulerSeq` of order
  `k` along the variable `i`;
* `eulerList L k a`: for a list `L` of variables, apply `(diffAt i)^[k]` for every `i ∈ L`;
  `eulerList_succ`: `eulerList L (k + 1) a = diffList L (eulerList L k a)`;
* `tsum_diffList_mul_mono`, `tsum_eulerList_mul_mono`: summation by parts. For `‖ξᵢ‖ ≤ 1` and
  `∑ ‖b m‖ < ∞`: `∑ (diffList L b) m · ξ^m = ∏_{i ∈ L} (1 - ξᵢ) · ∑ b m · ξ^m`;
* `differentiableOn_eulerList`, `eulerList_mem`, `eulerList_sub`, `eulerList_smul`: the transform
  preserves holomorphic dependence on a parameter, membership of the values in an additive subgroup
  of `ℂ` (integrality and divisibility of the transformed coefficients), and is linear;
* `eulerList_eq_zero`: if `a` is, in each variable `i ∈ L` separately, a polynomial of degree `< K`,
  then `eulerList L K a` vanishes outside the box `[0, K)^L`; hence
  `tsum_eq_sum_box`: the transformed sum is a finite sum;
* `summable_prod_apply`: `m ↦ ∏ᵢ f(mᵢ)` is summable over `ι → ℕ` if `f ≥ 0` is summable.

Next consumer: `ConeSum.lean` (the analytic continuation of the cone sums and their values at the
non-positive integers).
-/

open Polynomial

namespace New.OddPart.CassouNogues

variable {ι : Type*} [DecidableEq ι]

/-- The backward difference in the variable `i` of a family indexed by `ι → ℕ`, the family being
extended by zero outside `ι → ℕ`. -/
noncomputable def diffAt (i : ι) (b : (ι → ℕ) → ℂ) : (ι → ℕ) → ℂ :=
  fun m ↦ b m - if m i = 0 then 0 else b (Function.update m i (m i - 1))

lemma diffAt_comm (i j : ι) : Function.Commute (diffAt i) (diffAt j) := by
  intro b
  rcases eq_or_ne i j with rfl | hij
  · rfl
  funext m
  have h1 : Function.update m i (m i - 1) j = m j := Function.update_of_ne hij.symm _ _
  have h2 : Function.update m j (m j - 1) i = m i := Function.update_of_ne hij _ _
  have h3 : Function.update (Function.update m i (m i - 1)) j (m j - 1) =
      Function.update (Function.update m j (m j - 1)) i (m i - 1) :=
    Function.update_comm hij (m i - 1) (m j - 1) m
  simp only [diffAt, h1, h2, h3]
  split_ifs <;> ring

/-- The `k`-th iterate of `diffAt i` is the one-variable Euler transform along the variable `i`. -/
lemma iterate_diffAt_apply (i : ι) (k : ℕ) (a : (ι → ℕ) → ℂ) (m : ι → ℕ) :
    (diffAt i)^[k] a m = eulerSeq (fun j ↦ a (Function.update m i j)) k (m i) := by
  induction k generalizing m with
  | zero => simp [eulerSeq_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (diffAt i)^[k] a m -
      (if m i = 0 then 0 else (diffAt i)^[k] a (Function.update m i (m i - 1))) = _
    rcases Nat.eq_zero_or_pos (m i) with h0 | hpos
    · rw [ih]
      simp only [h0, ↓reduceIte, sub_zero]
      rw [eulerSeq_succ_zero]
    · obtain ⟨n, hn⟩ : ∃ n, m i = n + 1 := ⟨m i - 1, by omega⟩
      have hne : m i ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [ih, ih, hn, eulerSeq_succ_succ]
      simp only [Nat.add_sub_cancel, Function.update_self, Function.update_idem]

/-- The first-order differences in all the variables of a list. -/
noncomputable def diffList (L : List ι) (b : (ι → ℕ) → ℂ) : (ι → ℕ) → ℂ :=
  L.foldr diffAt b

/-- The Euler transform of order `k` in all the variables of a list. -/
noncomputable def eulerList (L : List ι) (k : ℕ) (a : (ι → ℕ) → ℂ) : (ι → ℕ) → ℂ :=
  L.foldr (fun i b ↦ (diffAt i)^[k] b) a

lemma diffList_nil (b : (ι → ℕ) → ℂ) : diffList [] b = b := rfl

lemma diffList_cons (i : ι) (L : List ι) (b : (ι → ℕ) → ℂ) :
    diffList (i :: L) b = diffAt i (diffList L b) := rfl

lemma eulerList_nil (k : ℕ) (a : (ι → ℕ) → ℂ) : eulerList [] k a = a := rfl

lemma eulerList_cons (i : ι) (L : List ι) (k : ℕ) (a : (ι → ℕ) → ℂ) :
    eulerList (i :: L) k a = (diffAt i)^[k] (eulerList L k a) := rfl

lemma eulerList_zero (L : List ι) (a : (ι → ℕ) → ℂ) : eulerList L 0 a = a := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [eulerList_cons, ih, Function.iterate_zero, id]

lemma iterate_diffAt_diffList (i : ι) (k : ℕ) (L : List ι) (b : (ι → ℕ) → ℂ) :
    (diffAt i)^[k] (diffList L b) = diffList L ((diffAt i)^[k] b) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [diffList_cons, diffList_cons, ← ih]
    exact (((diffAt_comm j i).iterate_right k) (diffList L b)).symm

/-- Raising the order by one is one more first-order difference in every variable. -/
lemma eulerList_succ (L : List ι) (k : ℕ) (a : (ι → ℕ) → ℂ) :
    eulerList L (k + 1) a = diffList L (eulerList L k a) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [eulerList_cons, ih, Function.iterate_succ_apply', iterate_diffAt_diffList, eulerList_cons,
      diffList_cons]

/-! ### Linearity, subgroups, holomorphic dependence on a parameter -/

lemma diffAt_sub (i : ι) (a a' : (ι → ℕ) → ℂ) : diffAt i (a - a') = diffAt i a - diffAt i a' := by
  funext m
  simp only [diffAt, Pi.sub_apply]
  split_ifs <;> ring

lemma diffAt_smul (i : ι) (c : ℂ) (a : (ι → ℕ) → ℂ) : diffAt i (c • a) = c • diffAt i a := by
  funext m
  simp only [diffAt, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma iterate_diffAt_sub (i : ι) (k : ℕ) (a a' : (ι → ℕ) → ℂ) :
    (diffAt i)^[k] (a - a') = (diffAt i)^[k] a - (diffAt i)^[k] a' := by
  induction k generalizing a a' with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, diffAt_sub, ih]

lemma iterate_diffAt_smul (i : ι) (k : ℕ) (c : ℂ) (a : (ι → ℕ) → ℂ) :
    (diffAt i)^[k] (c • a) = c • (diffAt i)^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, diffAt_smul, ih]

lemma eulerList_sub (L : List ι) (k : ℕ) (a a' : (ι → ℕ) → ℂ) :
    eulerList L k (a - a') = eulerList L k a - eulerList L k a' := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [eulerList_cons, ih, iterate_diffAt_sub, eulerList_cons, eulerList_cons]

lemma eulerList_smul (L : List ι) (k : ℕ) (c : ℂ) (a : (ι → ℕ) → ℂ) :
    eulerList L k (c • a) = c • eulerList L k a := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [eulerList_cons, ih, iterate_diffAt_smul, eulerList_cons]

lemma diffAt_mem (A : AddSubgroup ℂ) (i : ι) {b : (ι → ℕ) → ℂ} (h : ∀ m, b m ∈ A) (m : ι → ℕ) :
    diffAt i b m ∈ A := by
  unfold diffAt
  split_ifs
  · exact A.sub_mem (h m) A.zero_mem
  · exact A.sub_mem (h m) (h _)

lemma iterate_diffAt_mem (A : AddSubgroup ℂ) (i : ι) (k : ℕ) {b : (ι → ℕ) → ℂ}
    (h : ∀ m, b m ∈ A) (m : ι → ℕ) : (diffAt i)^[k] b m ∈ A := by
  induction k generalizing b with
  | zero => exact h m
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (diffAt_mem A i h)

/-- The transformed coefficients lie in every additive subgroup of `ℂ` that contains the values:
they are integers if the values are, and divisible by `d` if the values are. -/
lemma eulerList_mem (A : AddSubgroup ℂ) (L : List ι) (k : ℕ) {a : (ι → ℕ) → ℂ}
    (h : ∀ m, a m ∈ A) (m : ι → ℕ) : eulerList L k a m ∈ A := by
  induction L generalizing m with
  | nil => exact h m
  | cons i L ih =>
    rw [eulerList_cons]
    exact iterate_diffAt_mem A i k ih m

lemma differentiableOn_diffAt {U : Set ℂ} (i : ι) {a : ℂ → (ι → ℕ) → ℂ}
    (ha : ∀ m, DifferentiableOn ℂ (fun s ↦ a s m) U) (m : ι → ℕ) :
    DifferentiableOn ℂ (fun s ↦ diffAt i (a s) m) U := by
  by_cases h : m i = 0
  · simp only [diffAt, h, ite_true, sub_zero]
    exact ha m
  · simp only [diffAt, h, ite_false]
    exact (ha m).sub (ha _)

lemma differentiableOn_iterate_diffAt {U : Set ℂ} (i : ι) (k : ℕ) {a : ℂ → (ι → ℕ) → ℂ}
    (ha : ∀ m, DifferentiableOn ℂ (fun s ↦ a s m) U) (m : ι → ℕ) :
    DifferentiableOn ℂ (fun s ↦ (diffAt i)^[k] (a s) m) U := by
  induction k generalizing a with
  | zero => exact ha m
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (differentiableOn_diffAt i ha)

lemma differentiableOn_eulerList {U : Set ℂ} (L : List ι) (k : ℕ) {a : ℂ → (ι → ℕ) → ℂ}
    (ha : ∀ m, DifferentiableOn ℂ (fun s ↦ a s m) U) (m : ι → ℕ) :
    DifferentiableOn ℂ (fun s ↦ eulerList L k (a s) m) U := by
  induction L generalizing m with
  | nil => exact ha m
  | cons i L ih =>
    simp only [eulerList_cons]
    exact differentiableOn_iterate_diffAt i k ih m

/-! ### Polynomial points: the transform has finite support -/

/-- For a function on the complex line, the Euler-transformed sequence is a forward difference. -/
lemma eulerSeq_eq_fwdDiff_complex (g : ℂ → ℂ) (k m : ℕ) (hm : k ≤ m) :
    eulerSeq (fun j : ℕ ↦ g (j : ℂ)) k m = ((fwdDiff (1 : ℂ))^[k] g) ((m : ℂ) - (k : ℂ)) := by
  induction k generalizing m with
  | zero => simp [eulerSeq_zero]
  | succ k ih =>
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h1 : (((j + 1 : ℕ) : ℂ) - (k : ℂ)) = (((j + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) + 1 := by
      push_cast; ring
    have h2 : ((j : ℂ) - (k : ℂ)) = (((j + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) := by
      push_cast; ring
    rw [eulerSeq_succ_succ, ih (j + 1) (by omega), ih j (by omega),
      Function.iterate_succ_apply', h1, h2]
    rfl

lemma eulerSeq_eval_eq_zero (p : ℂ[X]) {K n : ℕ} (hp : p.natDegree < K) (hn : K ≤ n) :
    eulerSeq (fun j : ℕ ↦ p.eval (j : ℂ)) K n = 0 := by
  rw [eulerSeq_eq_fwdDiff_complex (fun x ↦ p.eval x) K n hn]
  exact congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp) _

/-- `a` is, in the variable `i` and for every value of the other variables, a polynomial of
degree `< K`. -/
def PolyIn (i : ι) (K : ℕ) (a : (ι → ℕ) → ℂ) : Prop :=
  ∀ m : ι → ℕ, ∃ p : ℂ[X], p.natDegree < K ∧
    ∀ j : ℕ, a (Function.update m i j) = p.eval (j : ℂ)

lemma polyIn_diffAt {i j : ι} (hij : i ≠ j) {K : ℕ} {a : (ι → ℕ) → ℂ} (h : PolyIn i K a) :
    PolyIn i K (diffAt j a) := by
  intro m
  obtain ⟨p, hp, hpe⟩ := h m
  have h1 : ∀ t : ℕ, Function.update m i t j = m j := fun t ↦ Function.update_of_ne hij.symm _ _
  by_cases h0 : m j = 0
  · refine ⟨p, hp, fun t ↦ ?_⟩
    simp only [diffAt, h1, h0, ite_true, sub_zero]
    exact hpe t
  · obtain ⟨q, hq, hqe⟩ := h (Function.update m j (m j - 1))
    refine ⟨p - q, (natDegree_sub_le p q).trans_lt (max_lt hp hq), fun t ↦ ?_⟩
    have h2 : Function.update (Function.update m i t) j (m j - 1) =
        Function.update (Function.update m j (m j - 1)) i t :=
      Function.update_comm hij t (m j - 1) m
    simp only [diffAt, h1, h0, ite_false, h2, eval_sub, hpe, hqe]

lemma polyIn_iterate_diffAt {i j : ι} (hij : i ≠ j) {K : ℕ} (k : ℕ) {a : (ι → ℕ) → ℂ}
    (h : PolyIn i K a) : PolyIn i K ((diffAt j)^[k] a) := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (polyIn_diffAt hij h)

lemma polyIn_eulerList {i : ι} {L : List ι} (hi : i ∉ L) {K : ℕ} (k : ℕ) {a : (ι → ℕ) → ℂ}
    (h : PolyIn i K a) : PolyIn i K (eulerList L k a) := by
  induction L with
  | nil => exact h
  | cons j L ih =>
    rw [List.mem_cons, not_or] at hi
    rw [eulerList_cons]
    exact polyIn_iterate_diffAt hi.1 k (ih hi.2)

lemma iterate_diffAt_eq_zero_of_polyIn {i : ι} {K : ℕ} {a : (ι → ℕ) → ℂ} (h : PolyIn i K a)
    {m : ι → ℕ} (hm : K ≤ m i) : (diffAt i)^[K] a m = 0 := by
  obtain ⟨p, hp, hpe⟩ := h m
  rw [iterate_diffAt_apply]
  simp only [hpe]
  exact eulerSeq_eval_eq_zero p hp hm

lemma diffAt_eq_zero_of_forall {i j : ι} (hij : i ≠ j) {K : ℕ} {b : (ι → ℕ) → ℂ}
    (h : ∀ m : ι → ℕ, K ≤ m i → b m = 0) (m : ι → ℕ) (hm : K ≤ m i) : diffAt j b m = 0 := by
  have h1 : Function.update m j (m j - 1) i = m i := Function.update_of_ne hij _ _
  unfold diffAt
  rw [h m hm, h _ (h1.symm ▸ hm)]
  simp

lemma iterate_diffAt_eq_zero_of_forall {i j : ι} (hij : i ≠ j) {K : ℕ} (k : ℕ)
    {b : (ι → ℕ) → ℂ} (h : ∀ m : ι → ℕ, K ≤ m i → b m = 0) (m : ι → ℕ) (hm : K ≤ m i) :
    (diffAt j)^[k] b m = 0 := by
  induction k generalizing b with
  | zero => exact h m hm
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (diffAt_eq_zero_of_forall hij h)

/-- **Finite support at a polynomial point.** If `a` is a polynomial of degree `< K` in each
variable of the list `L` separately, its Euler transform of order `K` vanishes as soon as one
coordinate in `L` is `≥ K`. -/
theorem eulerList_eq_zero {L : List ι} (hL : L.Nodup) {K : ℕ} {a : (ι → ℕ) → ℂ}
    (h : ∀ i ∈ L, PolyIn i K a) {i : ι} (hi : i ∈ L) (m : ι → ℕ) (hm : K ≤ m i) :
    eulerList L K a m = 0 := by
  induction L generalizing m with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.nodup_cons] at hL
    rw [eulerList_cons]
    rcases List.mem_cons.1 hi with rfl | hiL
    · exact iterate_diffAt_eq_zero_of_polyIn
        (polyIn_eulerList hL.1 K (h i List.mem_cons_self)) hm
    · have hij : i ≠ j := fun hij ↦ hL.1 (hij ▸ hiL)
      exact iterate_diffAt_eq_zero_of_forall hij K
        (fun m' hm' ↦ ih hL.2 (fun i' hi' ↦ h i' (List.mem_cons_of_mem j hi')) hiL m' hm') m hm

/-! ### Summation by parts -/

section Summation

variable [Fintype ι]

/-- The monomial `ξ^m = ∏ᵢ ξᵢ ^ mᵢ`. -/
noncomputable def mono (ξ : ι → ℂ) (m : ι → ℕ) : ℂ := ∏ i, ξ i ^ m i

omit [DecidableEq ι] in
lemma norm_mono_le {ξ : ι → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) (m : ι → ℕ) : ‖mono ξ m‖ ≤ 1 := by
  unfold mono
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hξ i)

lemma mono_update_succ (ξ : ι → ℂ) (n : ι → ℕ) (i : ι) :
    mono ξ (Function.update n i (n i + 1)) = ξ i * mono ξ n := by
  unfold mono
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ξ j ^ n j) (Finset.mem_univ i),
    Function.update_self, pow_succ]
  have h : ∏ x ∈ Finset.univ.erase i, ξ x ^ Function.update n i (n i + 1) x =
      ∏ x ∈ Finset.univ.erase i, ξ x ^ n x :=
    Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h]
  ring

omit [DecidableEq ι] in
lemma summable_mul_mono {b : (ι → ℕ) → ℂ} {ξ : ι → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    (h : Summable fun m ↦ ‖b m‖) : Summable fun m ↦ b m * mono ξ m :=
  Summable.of_norm_bounded h fun m ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_mono_le hξ m)

omit [Fintype ι] in
lemma update_succ_injective (i : ι) :
    Function.Injective fun n : ι → ℕ ↦ Function.update n i (n i + 1) := by
  intro n n' h
  funext j
  have hj := congrFun h j
  rcases eq_or_ne j i with rfl | hji
  · simpa using hj
  · simpa [Function.update_of_ne hji] using hj

omit [Fintype ι] in
lemma shift_update_succ (i : ι) (b : (ι → ℕ) → ℂ) (n : ι → ℕ) :
    (if Function.update n i (n i + 1) i = 0 then 0
      else b (Function.update (Function.update n i (n i + 1)) i
        (Function.update n i (n i + 1) i - 1))) = b n := by
  simp

omit [Fintype ι] in
lemma shift_eq_zero_of_notMem_range (i : ι) (b : (ι → ℕ) → ℂ) (m : ι → ℕ)
    (hm : m ∉ Set.range fun n : ι → ℕ ↦ Function.update n i (n i + 1)) :
    (if m i = 0 then 0 else b (Function.update m i (m i - 1))) = 0 := by
  by_contra hne
  have h0 : m i ≠ 0 := fun h0 ↦ hne (by simp [h0])
  refine hm ⟨Function.update m i (m i - 1), ?_⟩
  have h1 : m i - 1 + 1 = m i := by omega
  simp [h1]

omit [Fintype ι] in
lemma summable_norm_shift (i : ι) {b : (ι → ℕ) → ℂ} (h : Summable fun m ↦ ‖b m‖) :
    Summable fun m : ι → ℕ ↦ ‖if m i = 0 then 0 else b (Function.update m i (m i - 1))‖ := by
  refine (Function.Injective.summable_iff (update_succ_injective i) fun m hm ↦ ?_).1 ?_
  · rw [shift_eq_zero_of_notMem_range i b m hm, norm_zero]
  · refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [shift_update_succ]

omit [Fintype ι] in
lemma summable_norm_diffAt (i : ι) {b : (ι → ℕ) → ℂ} (h : Summable fun m ↦ ‖b m‖) :
    Summable fun m ↦ ‖diffAt i b m‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
    (h.add (summable_norm_shift i h))

/-- **Summation by parts in one variable of a multiple series.** -/
theorem tsum_diffAt_mul_mono (i : ι) {b : (ι → ℕ) → ℂ} {ξ : ι → ℂ} (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (h : Summable fun m ↦ ‖b m‖) :
    ∑' m, diffAt i b m * mono ξ m = (1 - ξ i) * ∑' m, b m * mono ξ m := by
  have hb := summable_mul_mono hξ h
  have hs := summable_mul_mono (b := fun m : ι → ℕ ↦
    if m i = 0 then 0 else b (Function.update m i (m i - 1))) hξ (summable_norm_shift i h)
  have e1 : ∑' m : ι → ℕ, (if m i = 0 then 0 else b (Function.update m i (m i - 1))) * mono ξ m =
      ξ i * ∑' m, b m * mono ξ m := by
    rw [← (update_succ_injective i).tsum_eq (f := fun m : ι → ℕ ↦
      (if m i = 0 then 0 else b (Function.update m i (m i - 1))) * mono ξ m), ← tsum_mul_left]
    · refine tsum_congr fun n ↦ ?_
      rw [shift_update_succ, mono_update_succ]
      ring
    · intro m hm
      by_contra hr
      exact hm (by simp only []; rw [shift_eq_zero_of_notMem_range i b m hr, zero_mul])
  have e2 : ∀ m, diffAt i b m * mono ξ m = b m * mono ξ m -
      (if m i = 0 then 0 else b (Function.update m i (m i - 1))) * mono ξ m := fun m ↦ by
    simp only [diffAt, sub_mul]
  rw [tsum_congr e2, hb.tsum_sub hs, e1]
  ring

theorem tsum_diffList_mul_mono (L : List ι) {b : (ι → ℕ) → ℂ} {ξ : ι → ℂ}
    (hξ : ∀ j, ‖ξ j‖ ≤ 1) (h : Summable fun m ↦ ‖b m‖) :
    (Summable fun m ↦ ‖diffList L b m‖) ∧
      ∑' m, diffList L b m * mono ξ m =
        (L.map fun i ↦ 1 - ξ i).prod * ∑' m, b m * mono ξ m := by
  induction L with
  | nil => exact ⟨h, by simp [diffList_nil]⟩
  | cons i L ih =>
    refine ⟨summable_norm_diffAt i ih.1, ?_⟩
    rw [diffList_cons, tsum_diffAt_mul_mono i hξ ih.1, ih.2, List.map_cons, List.prod_cons,
      mul_assoc]

/-- **Euler's transformation of an absolutely convergent multiple series.** -/
theorem tsum_eulerList_mul_mono (L : List ι) {a : (ι → ℕ) → ℂ} {ξ : ι → ℂ}
    (hξ : ∀ j, ‖ξ j‖ ≤ 1) (h : Summable fun m ↦ ‖a m‖) (k : ℕ) :
    (Summable fun m ↦ ‖eulerList L k a m‖) ∧
      ∑' m, eulerList L k a m * mono ξ m =
        (L.map fun i ↦ 1 - ξ i).prod ^ k * ∑' m, a m * mono ξ m := by
  induction k with
  | zero => exact ⟨by simpa [eulerList_zero] using h, by simp [eulerList_zero]⟩
  | succ k ih =>
    have h2 := tsum_diffList_mul_mono L hξ ih.1
    rw [eulerList_succ]
    refine ⟨h2.1, ?_⟩
    rw [h2.2, ih.2, pow_succ]
    ring

/-- A family that vanishes outside the box `[0, K)^ι` has a finite sum. -/
lemma tsum_eq_sum_box {K : ℕ} {b : (ι → ℕ) → ℂ} (h : ∀ m : ι → ℕ, (∃ i, K ≤ m i) → b m = 0)
    (ξ : ι → ℂ) :
    ∑' m, b m * mono ξ m =
      ∑ m ∈ Fintype.piFinset fun _ : ι ↦ Finset.range K, b m * mono ξ m := by
  refine tsum_eq_sum fun m hm ↦ ?_
  rw [Fintype.mem_piFinset, not_forall] at hm
  obtain ⟨i, hi⟩ := hm
  rw [h m ⟨i, by simpa using hi⟩, zero_mul]

/-- A product of summable non-negative functions of the coordinates is summable. -/
lemma summable_prod_apply {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable fun m : ι → ℕ ↦ ∏ i, f (m i) := by
  refine summable_of_sum_le (c := (∑' n, f n) ^ Fintype.card ι)
    (fun m ↦ Finset.prod_nonneg fun i _ ↦ hf0 _) fun s ↦ ?_
  obtain ⟨N, hN⟩ : ∃ N, ∀ m ∈ s, ∀ i, m i < N := by
    refine ⟨s.sup (fun m ↦ Finset.univ.sup m) + 1, fun m hm i ↦ ?_⟩
    have h1 : m i ≤ Finset.univ.sup m := Finset.le_sup (f := m) (Finset.mem_univ i)
    have h2 : Finset.univ.sup m ≤ s.sup (fun m ↦ Finset.univ.sup m) :=
      Finset.le_sup (f := fun m : ι → ℕ ↦ Finset.univ.sup m) hm
    omega
  calc ∑ m ∈ s, ∏ i, f (m i)
      ≤ ∑ m ∈ Fintype.piFinset fun _ : ι ↦ Finset.range N, ∏ i, f (m i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (hN m hm i))
          (fun m _ _ ↦ Finset.prod_nonneg fun i _ ↦ hf0 _)
    _ = ∏ _i : ι, ∑ n ∈ Finset.range N, f n :=
        (Finset.prod_univ_sum (fun _ : ι ↦ Finset.range N) (fun _ n ↦ f n)).symm
    _ = (∑ n ∈ Finset.range N, f n) ^ Fintype.card ι := by
        rw [Finset.prod_const, Finset.card_univ]
    _ ≤ (∑' n, f n) ^ Fintype.card ι :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun n _ ↦ hf0 n)
          (hf.sum_le_tsum _ fun n _ ↦ hf0 n) _

end Summation

end New.OddPart.CassouNogues
