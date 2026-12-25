import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

/-!
SPDX-License-Identifier: Apache-2.0
Ported from github.com/openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2
Source file: OAI/NumberTheory/BSD/RADCOM/Cat/Length/Build.lean
-/

/-! # Building charges and lengths from the fibers -/

noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
variable {C : Sheet} {X : C.Ob} {U V : C.Cut}

namespace Cut
variable (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)

/-- Extending from fibers by sums. -/
def fiberSum (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, e X (U ⊓ X.full)

@[simp] theorem fiberSum_bot : fiberSum e ⊥ = 0 := by
  unfold fiberSum
  have h : (⊥ : C.Cut).support = ∅ := by
    ext X; simp [Cut.mem_support]
  simp [h]

include hz

theorem fiberSum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    fiberSum e U = ∑ X ∈ s, e X (U ⊓ X.full) := by
  unfold fiberSum
  exact Finset.sum_subset h (fun X _ hx => by rw [not_mem_support.mp hx, hz])

theorem fiberSum_single (h : U ≤ X.full) :
    fiberSum e U = e X U := by
  rw [fiberSum_subset e hz (support_singleton h), Finset.sum_singleton, inf_of_le_left h]

theorem fiberSum_val (U V : C.Cut)
    (h : ∀ X, let A := U ⊓ X.full; let B := V ⊓ X.full
              e X (A ⊓ B) + e X (A ⊔ B) = e X A + e X B) :
    fiberSum e (U ⊓ V) + fiberSum e (U ⊔ V) = fiberSum e U + fiberSum e V := by
  have expand {A : C.Cut} (ha : A ≤ U ⊔ V) := fiberSum_subset e hz (support_mono ha)
  rw [expand (inf_le_left.trans le_sup_left), expand le_rfl, expand le_sup_left,
    expand le_sup_right, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sup_inf_full_distrib, inf_inf_distrib_right]
  exact h X

theorem fiberSum_mono (h : U ≤ V)
    (he : ∀ X, e X (U ⊓ X.full) ≤ e X (V ⊓ X.full)) :
    fiberSum e U ≤ fiberSum e V := by
  rw [fiberSum_subset e hz (support_mono h), fiberSum]
  exact Finset.sum_le_sum (fun _ _ => he _)

end Cut

namespace Charge
open Cut

section
variable (e : C.Ob → C.Cut → ℝ)
  (hv : ∀ X U V, U ≤ X.full → V ≤ X.full →
    e X (U ⊓ V) + e X (U ⊔ V) = e X U + e X V)
  (hm : ∀ (f : C.Arr) U, U ≤ f.src.full →
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)

include hm in
theorem zero_of_map (X : C.Ob) : e X ⊥ = 0 := by
  have h := hm X.id ⊥ bot_le
  simp only [Arr.map_bot, bot_inf_eq] at h
  change e X ⊥ + e X ⊥ = e X ⊥ at h
  linarith

/-- Build a charge from evaluations on cuts on objects satisfying valuation
and rank-nullity. -/
def ofFiber : C.Charge where
  eval := fiberSum e
  zero := fiberSum_bot _
  val U V := fiberSum_val e (zero_of_map e hm) U V fun X =>
    hv X _ _ inf_le_right inf_le_right
  map f U h := by
    have hz := zero_of_map e hm
    rw [fiberSum_single e hz (f.map_le_full U),
      fiberSum_single e hz (inf_le_left.trans h), fiberSum_single e hz h, hm f U h]

variable {e hv hm}

theorem ofFiber_eval (hu : U ≤ X.full) : ofFiber e hv hm U = e X U :=
  fiberSum_single e (zero_of_map e hm) hu

@[simp] theorem ofFiber_obj (X : C.Ob) : (ofFiber e hv hm).obj X = e X X.full :=
  ofFiber_eval le_rfl

end

variable (q : C.Charge)

theorem finset_sup_fiber (s : Finset C.Ob) (A : C.Ob → C.Cut)
    (h : ∀ X, A X ≤ X.full) :
    q (s.sup A) = ∑ X ∈ s, q (A X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact q.zero
  | insert X s hx ih =>
    have hd : Disjoint (A X) (s.sup A) := by
      refine Disjoint.mono_left (h X) (Disjoint.symm ?_)
      rw [disjoint_iff, finset_sup_inf_full_distrib]
      refine bot_unique (Finset.sup_le fun Y hy => ?_)
      exact (inf_full_ne (h Y) (ne_of_mem_of_not_mem hy hx)).le
    rw [Finset.sup_insert, q.sup hd, ih, Finset.sum_insert hx]

theorem eq_sum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    q U = ∑ X ∈ s, q (U ⊓ X.full) :=
  (congrArg q (sup_inf_full_of_subset h)).symm.trans
    (q.finset_sup_fiber _ _ fun _ => inf_le_right)

theorem eq_sum (U : C.Cut) : q U = ∑ X ∈ U.support, q (U ⊓ X.full) :=
  q.eq_sum_subset (Finset.Subset.refl _)

private theorem charge_ext {q r : C.Charge} (h : q.eval = r.eval) : q = r := by
  cases q; cases r; cases h; rfl

theorem ext_fiber {q r : C.Charge}
    (h : ∀ (X : C.Ob) U, U ≤ X.full → q U = r U) : q = r := by
  apply charge_ext
  funext U
  rw [q.eq_sum, r.eq_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _ inf_le_right



theorem mono_of_fiber
    (h : ∀ (X : C.Ob) U V, U ≤ V → V ≤ X.full → q U ≤ q V) : Monotone q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv), q.eq_sum V]
  exact Finset.sum_le_sum (fun _ _ => h _ _ _ (inf_le_inf_right _ huv) inf_le_right)

theorem strict_of_fiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → q U < q V) : StrictMono q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv.le), q.eq_sum V]
  have hl (X : C.Ob) : U ⊓ X.full ≤ V ⊓ X.full := inf_le_inf_right _ huv.le
  apply Finset.sum_lt_sum
  · intro X _
    rcases (hl X).eq_or_lt with e | e
    · exact (congrArg q e).le
    · exact (h X _ _ e inf_le_right).le
  · obtain ⟨X, hx⟩ := not_forall.mp (mt eq_of_inf_full_eq huv.ne)
    have lt := lt_of_le_of_ne (hl X) hx
    exact ⟨X, mem_support.mpr ((bot_le.trans_lt lt).ne'), h X _ _ lt inf_le_right⟩


abbrev toLength (h : Monotone q) : C.Length := ⟨q, h⟩

end Charge

variable [C.Length]

theorem Ranked.ofFiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → len U < len V) : C.Ranked :=
  ⟨(Length.charge C).strict_of_fiber h⟩

theorem Cut.len_eq_sum (U : C.Cut) :
    len U = ∑ X ∈ U.support, len (U ⊓ X.full) :=
  (Length.charge C).eq_sum U

end Conjectures.Bsd.SeedC03.Sheet
