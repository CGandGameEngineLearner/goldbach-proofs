import Conjectures.Bsd.ClosureDotPort02.HwGeoQPriceBasic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Actual View expansion/push and QPrice Push 2eb0107c. -/
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

/-- Push an array of coefficients along a map by summing along fibers.
Intended for finite types. -/
def push [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ᶠ x : {x // f x = y}, T x

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]

theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

end
section
variable [CommSemiring K]

theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X Y I : Type} {L : Layout S X} {M : Layout S Y}

lemma local_extend [Nonempty Y] (P : I → Prop) (f : I → X) (g : I → Y)
    (h : ∀ s i j, P i → P j → L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    ∃ k : X → Y, L.Local M k ∧ ∀ i, P i → k (f i) = g i := by
  classical
  let y := Classical.arbitrary Y
  have hh (s) (l : L.Leg s) :
      ∃ z, ∀ i, P i → L.coord s (f i) = l → M.rel s z (g i) := by
    by_cases hex : ∃ i, P i ∧ L.coord s (f i) = l
    · obtain ⟨i,hi,e⟩ := hex
      exact ⟨g i, fun j hj e' => h s i j hi hj ((L.coord_eq_iff ..).mp (e.trans e'.symm))⟩
    · exact ⟨y, fun i hi e => (hex ⟨i,hi,e⟩).elim⟩
  choose z hz using hh
  choose k hk using fun x => M.glue y (fun s => z s (L.coord s x))
  refine ⟨k, fun s a b h => ?_, fun i hi => ?_⟩
  · refine M.trans (hk a s) ?_
    rw [(L.coord_eq_iff ..).mpr h]
    exact M.symm (hk b s)
  · exact M.separate fun s => M.trans (hk _ s) (hz s _ i hi rfl)

lemma push_shared {I J : Type} [Nonempty J] (K : Type) [Field K] :
    push (fun i (_ : J) => i) (fun _ => 1) = shared J I K := by
  classical
  let j := Classical.arbitrary J
  funext x
  unfold shared
  split
  · rename_i h
    have hef : Function.Injective (fun i : I => fun _ : J => i) :=
      fun _ _ e => congrFun e j
    have e : x = fun _ => x j := funext fun _ => h _ _
    rw [e]
    exact View.push_injective _ hef _ _
  · rename_i h
    apply View.push_of_notMem
    rintro ⟨i,rfl⟩
    exact h (fun _ _ => rfl)

variable [Finite X] [Finite Y] [Finite I]

lemma val_push_le {f : X → Y} (hf : L.Local M f) (T : X → K) :
    p.val M (push f T) ≤ p.val L T := by
  classical
  let := Fintype.ofFinite X
  exact p.val_le_of_push hf (View.push_apply _ _)

/-- A comparison principle for sparse presentations. If, on nonzero-weight
records, site information in the first labeling determines that in the second,
the price can only decrease in passing to the second. -/
lemma val_push_le_push (t : I → K) (f : I → X) (g : I → Y)
    (h : ∀ s i j, t i ≠ 0 → t j ≠ 0 →
      L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    p.val M (push g t) ≤ p.val L (push f t) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [show push g t = 0 from funext fun y => isEmptyElim y, p.val_zero]
    exact bot_le
  obtain ⟨k,hk,e⟩ := local_extend _ f g h
  have eq : push g t = push k (push f t) := by
    let := Fintype.ofFinite I
    rw [View.push_push]
    funext y
    rw [View.push_apply, View.push_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t i = 0
    · simp [h]
    · rw [Function.comp_apply, e i h]
  rw [eq]
  exact p.val_push_le hk _

lemma val_push_eq_push (t : I → K) (f : I → X) (g : I → Y)
    (h : ∀ s i j, t i ≠ 0 → t j ≠ 0 →
      (L.rel s (f i) (f j) ↔ M.rel s (g i) (g j))) :
    p.val L (push f t) = p.val M (push g t) :=
  le_antisymm
    (p.val_push_le_push _ _ _ fun s i j hi hj => (h s i j hi hj).mpr)
    (p.val_push_le_push _ _ _ fun s i j hi hj => (h s i j hi hj).mp)

end OAI.NumberTheory.RankCircuits.QPrice
