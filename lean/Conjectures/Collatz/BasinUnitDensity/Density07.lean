import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Basic
import Conjectures.Collatz.BasinUnitDensity.Density06

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Section6.Cor63HeadPrefix
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

private theorem taoCor63_two_pow_mul_inv_eq_pow_sub
    (n l w : ℕ) (hw : w ≤ l) :
    (2 : ZMod (3 ^ n)) ^ l *
        (((2 : ZMod (3 ^ n)) ^ w)⁻¹) =
      (2 : ZMod (3 ^ n)) ^ (l - w) := by
  have hunit :
      taoCor63TwoPowUnit n l =
        taoCor63TwoPowUnit n (l - w) * taoCor63TwoPowUnit n w := by
    apply Units.ext
    simp only [Units.val_mul, taoCor63TwoPowUnit_coe]
    rw [← pow_add, Nat.sub_add_cancel hw]
  calc
    (2 : ZMod (3 ^ n)) ^ l *
        (((2 : ZMod (3 ^ n)) ^ w)⁻¹) =
      (taoCor63TwoPowUnit n l : ZMod (3 ^ n)) *
        (((taoCor63TwoPowUnit n w)⁻¹ :
          (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) := by
            rw [← ZMod.inv_coe_unit]
            simp only [taoCor63TwoPowUnit_coe]
    _ = (taoCor63TwoPowUnit n (l - w) : ZMod (3 ^ n)) := by
          rw [hunit, Units.val_mul]
          simp
    _ = (2 : ZMod (3 ^ n)) ^ (l - w) :=
      taoCor63TwoPowUnit_coe n (l - w)

theorem taoCor63ClearedOffsetZMod_eq_twoPow_mul_offsetPrefix
    (n q l : ℕ) (head : List ℕ+)
    (hhead : head.length = q)
    (hweight : taoTupleWeight head = l) :
    taoCor63ClearedOffsetZMod n l head =
      (taoCor63TwoPowUnit n l : ZMod (3 ^ n)) *
        taoSection7OffsetPrefix n q head := by
  unfold taoCor63ClearedOffsetZMod
  rw [taoCor63ClearedOffsetSum_eq_range_sum]
  rw [Nat.cast_sum]
  unfold taoSection7OffsetPrefix
  rw [Finset.mul_sum]
  rw [← hhead]
  apply Finset.sum_congr rfl
  intro i _hi
  unfold taoCor63ClearedSummand taoSection7OffsetSummand
  rw [taoSection6IntervalWeight_zero_eq_tupleWeight_take]
  push_cast
  rw [taoCor63TwoPowUnit_coe]
  have hw : taoTupleWeight (head.take (i + 1)) ≤ l := by
    exact (taoTupleWeight_take_le head (i + 1)).trans_eq hweight
  calc
    (3 : ZMod (3 ^ n)) ^ i *
        (2 : ZMod (3 ^ n)) ^
          (l - taoTupleWeight (head.take (i + 1))) =
      (3 : ZMod (3 ^ n)) ^ i *
        ((2 : ZMod (3 ^ n)) ^ l *
          (((2 : ZMod (3 ^ n)) ^
            taoTupleWeight (head.take (i + 1)))⁻¹)) := by
              rw [taoCor63_two_pow_mul_inv_eq_pow_sub n l
                (taoTupleWeight (head.take (i + 1))) hw]
    _ = (2 : ZMod (3 ^ n)) ^ l *
        ((3 : ZMod (3 ^ n)) ^ i *
          (((2 : ZMod (3 ^ n)) ^
            taoTupleWeight (head.take (i + 1)))⁻¹)) := by ring

theorem taoSection7OffsetPrefix_eq_taoCor63SourceOffsetZMod
    (n q l : ℕ) (head : List ℕ+)
    (hhead : head.length = q)
    (hweight : taoTupleWeight head = l) :
    taoSection7OffsetPrefix n q head =
      taoCor63SourceOffsetZMod n l head := by
  unfold taoCor63SourceOffsetZMod
  rw [taoCor63ClearedOffsetZMod_eq_twoPow_mul_offsetPrefix
    n q l head hhead hweight]
  simp

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.GatedSubmass
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable def taoGatedOptionKey
    {α β : Type*} (G : α → Prop) (f : α → β) : α → Option β := by
  classical
  exact fun a => if G a then some (f a) else none

noncomputable def taoGatedOptionPMF
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β) :
    PMF (Option β) :=
  p.map (taoGatedOptionKey G f)

noncomputable def taoGatedSubmass
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β)
    (y : β) : ℝ :=
  (taoGatedOptionPMF p G f (some y)).toReal

@[simp]
theorem taoGatedOptionKey_eq_some_iff
    {α β : Type*} (G : α → Prop) (f : α → β) (a : α) (y : β) :
    taoGatedOptionKey G f a = some y ↔ G a ∧ f a = y := by
  classical
  by_cases hG : G a <;> simp [taoGatedOptionKey, hG]

theorem taoGatedSubmass_nonneg
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β)
    (y : β) :
    0 ≤ taoGatedSubmass p G f y :=
  ENNReal.toReal_nonneg

theorem taoGatedSubmass_sum_le_one
    {α β : Type*} [Fintype β]
    (p : PMF α) (G : α → Prop) (f : α → β) :
    (∑ y, taoGatedSubmass p G f y) ≤ 1 := by
  classical
  have hsum := pmf_sum_toReal (taoGatedOptionPMF p G f)
  rw [Fintype.sum_option] at hsum
  have hnone :
      0 ≤ (taoGatedOptionPMF p G f none).toReal :=
    ENNReal.toReal_nonneg
  unfold taoGatedSubmass
  linarith

theorem taoGatedSubmass_le_of_injOn
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β)
    {w : ℝ} (hw : 0 ≤ w)
    (hinj : Set.InjOn f {a | G a})
    (hatom : ∀ a, G a → (p a).toReal ≤ w)
    (y : β) :
    taoGatedSubmass p G f y ≤ w := by
  classical
  by_cases hfiber : ∃ a, taoGatedOptionKey G f a = some y
  · obtain ⟨a, ha⟩ := hfiber
    have ha_data := (taoGatedOptionKey_eq_some_iff G f a y).mp ha
    have hmap : taoGatedOptionPMF p G f (some y) = p a := by
      unfold taoGatedOptionPMF
      rw [PMF.map_apply]
      rw [tsum_eq_single a]
      · rw [ite_eq_left ha.symm]
      · intro a' ha_ne
        by_cases ha' : some y = taoGatedOptionKey G f a'
        · have ha'_data :=
            (taoGatedOptionKey_eq_some_iff G f a' y).mp ha'.symm
          have haa : a' = a :=
            hinj ha'_data.1 ha_data.1
              (ha'_data.2.trans ha_data.2.symm)
          exact (ha_ne haa).elim
        · simp [ha']
    unfold taoGatedSubmass
    rw [hmap]
    exact hatom a ha_data.1
  · have hzero : taoGatedOptionPMF p G f (some y) = 0 := by
      unfold taoGatedOptionPMF
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro a
      have hne : ¬ some y = taoGatedOptionKey G f a := by
        intro ha
        exact hfiber ⟨a, ha.symm⟩
      simp [hne]
    unfold taoGatedSubmass
    rw [hzero]
    simpa using hw

theorem taoGatedSubmass_sum_sq_le
    {α β : Type*} [Fintype β]
    (p : PMF α) (G : α → Prop) (f : α → β)
    {w : ℝ} (hw : 0 ≤ w)
    (hinj : Set.InjOn f {a | G a})
    (hatom : ∀ a, G a → (p a).toReal ≤ w) :
    (∑ y, (taoGatedSubmass p G f y) ^ 2) ≤ w := by
  classical
  calc
    (∑ y, (taoGatedSubmass p G f y) ^ 2) ≤
        ∑ y, w * taoGatedSubmass p G f y := by
      apply Finset.sum_le_sum
      intro y _hy
      simpa [pow_two] using
        mul_le_mul_of_nonneg_right
          (taoGatedSubmass_le_of_injOn p G f hw hinj hatom y)
          (taoGatedSubmass_nonneg p G f y)
    _ = w * ∑ y, taoGatedSubmass p G f y := by
      rw [Finset.mul_sum]
    _ ≤ w * 1 :=
      mul_le_mul_of_nonneg_left (taoGatedSubmass_sum_le_one p G f) hw
    _ = w := by ring

theorem taoGatedSubmass_false_eq_zero
    {α β : Type*} (p : PMF α) (f : α → β) (y : β) :
    taoGatedSubmass p (fun _ => False) f y = 0 := by
  classical
  unfold taoGatedSubmass taoGatedOptionPMF
  rw [PMF.map_apply]
  simp [taoGatedOptionKey]

theorem taoGatedSubmass_eq_zero_of_not_exists_gate
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β)
    (hG : ¬ ∃ a, G a) (y : β) :
    taoGatedSubmass p G f y = 0 := by
  have hfalse : G = fun _ => False := by
    funext a
    apply propext
    constructor
    · intro ha
      exact (hG ⟨a, ha⟩).elim
    · intro ha
      exact ha.elim
  rw [hfalse]
  exact taoGatedSubmass_false_eq_zero p f y

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.HeadGate
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection6HeadGate
    (CA : ℝ) (n k l : ℕ) (head : List ℕ+) : Prop :=
  head.length = k + 1 ∧
    taoCor63StarInclusiveTypical CA n head ∧
    ((taoTupleWeight (head.take k) : ℕ) : ℝ) ≤ taoCor63StarQ CA n ∧
    taoCor63StarQ CA n < ((taoTupleWeight head : ℕ) : ℝ) ∧
    taoTupleWeight head = l

theorem taoSection6HeadGate_length
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (h : taoSection6HeadGate CA n k l head) :
    head.length = k + 1 :=
  h.1

theorem taoSection6HeadGate_typical
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (h : taoSection6HeadGate CA n k l head) :
    taoCor63StarInclusiveTypical CA n head :=
  h.2.1

theorem taoSection6HeadGate_crossing
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (h : taoSection6HeadGate CA n k l head) :
    ((taoTupleWeight (head.take k) : ℕ) : ℝ) ≤ taoCor63StarQ CA n ∧
      taoCor63StarQ CA n < ((taoTupleWeight head : ℕ) : ℝ) :=
  ⟨h.2.2.1, h.2.2.2.1⟩

theorem taoSection6HeadGate_weight
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (h : taoSection6HeadGate CA n k l head) :
    taoTupleWeight head = l :=
  h.2.2.2.2

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.HeadGateLocalization
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection6IntervalWeight_zero_add_adjacent
    (head : List ℕ+) (k : ℕ) :
    taoSection6IntervalWeight head 0 k +
        taoSection6IntervalWeight head k (k + 1) =
      taoSection6IntervalWeight head 0 (k + 1) := by
  unfold taoSection6IntervalWeight
  simp only [List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel_left]
  rw [← List.sum_append, ← List.map_append]
  rw [List.take_add]

theorem taoTupleWeight_eq_take_add_lastInterval
    (head : List ℕ+) {k : ℕ} (hhead : head.length = k + 1) :
    taoTupleWeight head =
      taoTupleWeight (head.take k) +
        taoSection6IntervalWeight head k (k + 1) := by
  calc
    taoTupleWeight head = taoSection6IntervalWeight head 0 (k + 1) := by
      rw [taoSection6IntervalWeight_zero_eq_tupleWeight_take]
      simp [← hhead]
    _ = taoSection6IntervalWeight head 0 k +
        taoSection6IntervalWeight head k (k + 1) := by
      exact (taoSection6IntervalWeight_zero_add_adjacent head k).symm
    _ = taoTupleWeight (head.take k) +
        taoSection6IntervalWeight head k (k + 1) := by
      rw [taoSection6IntervalWeight_zero_eq_tupleWeight_take]

theorem taoCor63_singleton_error_le_window
    {CA x : ℝ} (hCA : 17 ≤ CA) (hx : 4 ≤ x) :
    2 + CA * (Real.sqrt x + x) ≤ 2 * CA * x := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hsqrt0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsqrt_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
  have hsqrt : Real.sqrt x ≤ x / 2 := by
    nlinarith
  have hCA0 : 0 ≤ CA := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsqrt hCA0
  nlinarith

theorem taoSection6HeadGate_starLRange_of_log_ge_four
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (hCA : 17 ≤ CA) (hlog : 4 ≤ Real.log (n : ℝ))
    (hgate : taoSection6HeadGate CA n k l head) :
    taoCor63StarLRange CA n l := by
  have hhead := taoSection6HeadGate_length hgate
  have htyp := taoSection6HeadGate_typical hgate
  have hcross := taoSection6HeadGate_crossing hgate
  have hweight := taoSection6HeadGate_weight hgate
  have hsingle := htyp k (k + 1) (by omega) (by omega)
  have hsingle' :
      |((taoSection6IntervalWeight head k (k + 1) : ℕ) : ℝ) - 2| ≤
        CA * (Real.sqrt (Real.log (n : ℝ)) + Real.log (n : ℝ)) := by
    simpa using hsingle
  have hsingle_upper :
      ((taoSection6IntervalWeight head k (k + 1) : ℕ) : ℝ) ≤
        2 + CA *
          (Real.sqrt (Real.log (n : ℝ)) + Real.log (n : ℝ)) := by
    have := (abs_le.mp hsingle').2
    linarith
  have hsplit := taoTupleWeight_eq_take_add_lastInterval head hhead
  have hsplit_real :
      ((taoTupleWeight head : ℕ) : ℝ) =
        ((taoTupleWeight (head.take k) : ℕ) : ℝ) +
          ((taoSection6IntervalWeight head k (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hsplit
  have hscalar := taoCor63_singleton_error_le_window hCA hlog
  unfold taoCor63StarLRange
  constructor
  · simpa [hweight] using hcross.2
  · rw [hweight] at hsplit_real
    linarith

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.HeadSubmass
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection6HeadOptionPMF
    (CA : ℝ) (n k l : ℕ) : PMF (Option (ZMod (3 ^ n))) :=
  taoGatedOptionPMF
    (geom2PNatListPMF (k + 1))
    (taoSection6HeadGate CA n k l)
    (taoCor63SourceOffsetZMod n l)

noncomputable def taoSection6HeadSubmass
    (CA : ℝ) (n k l : ℕ) (y : ZMod (3 ^ n)) : ℝ :=
  taoGatedSubmass
    (geom2PNatListPMF (k + 1))
    (taoSection6HeadGate CA n k l)
    (taoCor63SourceOffsetZMod n l)
    y

theorem geom2PNatListPMF_apply_toReal_eq_headGate_weight
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (hgate : taoSection6HeadGate CA n k l head) :
    (geom2PNatListPMF (k + 1) head).toReal = (1 / 2 : ℝ) ^ l := by
  rw [← taoSection6HeadGate_length hgate]
  rw [geom2PNatListPMF_apply_length_toReal_eq_weight]
  rw [taoSection6HeadGate_weight hgate]

theorem taoSection6HeadSubmass_eq_zero_of_headGate_empty
    {CA : ℝ} {n k l : ℕ}
    (hempty : ¬ ∃ head : List ℕ+,
      taoSection6HeadGate CA n k l head)
    (y : ZMod (3 ^ n)) :
    taoSection6HeadSubmass CA n k l y = 0 := by
  unfold taoSection6HeadSubmass
  exact taoGatedSubmass_eq_zero_of_not_exists_gate
    (geom2PNatListPMF (k + 1))
    (taoSection6HeadGate CA n k l)
    (taoCor63SourceOffsetZMod n l)
    hempty y

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.OptionHeadTailConvolution
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoOptionHeadTailKernel
    {N : ℕ} [NeZero N] (tau : PMF (ZMod N)) :
    Option (ZMod N) → PMF (Option (ZMod N))
  | none => PMF.pure none
  | some y => tau.map (fun z => some (y + z))

noncomputable def taoOptionHeadTailPMF
    {N : ℕ} [NeZero N]
    (h : PMF (Option (ZMod N))) (tau : PMF (ZMod N)) :
    PMF (Option (ZMod N)) :=
  h.bind (taoOptionHeadTailKernel tau)

theorem taoOptionHeadTailKernel_apply_some
    {N : ℕ} [NeZero N] (tau : PMF (ZMod N)) (x y : ZMod N) :
    taoOptionHeadTailKernel tau (some y) (some x) = tau (x - y) := by
  unfold taoOptionHeadTailKernel
  rw [PMF.map_apply]
  rw [tsum_eq_single (x - y)]
  · simp
  · intro z hz
    have hne : some x ≠ some (y + z) := by
      intro h
      apply hz
      simpa [eq_sub_iff_add_eq, add_comm] using (Option.some.inj h).symm
    simp [hne]

theorem taoOptionHeadTailPMF_apply_some
    {N : ℕ} [NeZero N]
    (h : PMF (Option (ZMod N))) (tau : PMF (ZMod N)) (x : ZMod N) :
    taoOptionHeadTailPMF h tau (some x) =
      ∑ y : ZMod N, h (some y) * tau (x - y) := by
  unfold taoOptionHeadTailPMF
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_option]
  have hnone :
      (PMF.pure none : PMF (Option (ZMod N))) (some x) = 0 := by
    simp
  rw [show taoOptionHeadTailKernel tau none = PMF.pure none by rfl]
  rw [hnone, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro y _hy
  rw [taoOptionHeadTailKernel_apply_some]

theorem taoOptionHeadTailPMF_apply_some_toReal
    {N : ℕ} [NeZero N]
    (h : PMF (Option (ZMod N))) (tau : PMF (ZMod N)) (x : ZMod N) :
    (taoOptionHeadTailPMF h tau (some x)).toReal =
      ∑ y : ZMod N, (h (some y)).toReal * (tau (x - y)).toReal := by
  rw [taoOptionHeadTailPMF_apply_some]
  rw [ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro y _hy
    exact ENNReal.mul_ne_top (h.apply_ne_top (some y))
      (tau.apply_ne_top (x - y))

theorem taoOptionHeadTailPMF_apply_some_toReal_eq_rawConvolution
    {N : ℕ} [NeZero N]
    (h : PMF (Option (ZMod N))) (tau : PMF (ZMod N)) (x : ZMod N) :
    (taoOptionHeadTailPMF h tau (some x)).toReal =
      taoZModRawConvolution
        (fun y => (h (some y)).toReal)
        (fun z => (tau z).toReal) x := by
  rw [taoOptionHeadTailPMF_apply_some_toReal]
  rfl

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.GatedSourceConvolution
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection6GatedSourceKey
    (CA : ℝ) (T k l : ℕ) (full : List ℕ+) :
    Option (ZMod (3 ^ (T + (k + 1)))) :=
  taoGatedOptionKey
    (fun source =>
      taoSection6HeadGate CA (T + (k + 1)) k l
        (source.take (k + 1)))
    (taoSection7OffsetZMod (T + (k + 1)))
    full

noncomputable def taoSection6GatedSourcePMF
    (CA : ℝ) (T k l : ℕ) :
    PMF (Option (ZMod (3 ^ (T + (k + 1))))) :=
  taoGatedOptionPMF
    (geom2PNatListPMF (T + (k + 1)))
    (fun full =>
      taoSection6HeadGate CA (T + (k + 1)) k l
        (full.take (k + 1)))
    (taoSection7OffsetZMod (T + (k + 1)))

noncomputable def taoSection6GatedHeadTailPairKey
    (CA : ℝ) (T k l : ℕ) (pair : List ℕ+ × List ℕ+) :
    Option (ZMod (3 ^ (T + (k + 1)))) := by
  classical
  exact
    if taoSection6HeadGate CA (T + (k + 1)) k l pair.1 then
      some
        (taoCor63SourceOffsetZMod (T + (k + 1)) l pair.1 +
          taoSection6AmbientTailEmbed (k + 1) T l
            (taoSection7OffsetZMod T pair.2))
    else
      none

theorem taoSection6GatedSourceKey_eq_pairKey
    (CA : ℝ) (T k l : ℕ) (full : List ℕ+) :
    taoSection6GatedSourceKey CA T k l full =
      taoSection6GatedHeadTailPairKey CA T k l
        (full.take (k + 1), full.drop (k + 1)) := by
  unfold taoSection6GatedSourceKey taoGatedOptionKey
  unfold taoSection6GatedHeadTailPairKey
  by_cases hgate :
      taoSection6HeadGate CA (T + (k + 1)) k l
        (full.take (k + 1))
  · rw [ite_eq_left hgate, ite_eq_left hgate]
    congr 1
    have hheadLength := taoSection6HeadGate_length hgate
    have hweight := taoSection6HeadGate_weight hgate
    calc
      taoSection7OffsetZMod (T + (k + 1)) full =
          taoSection7OffsetZMod (T + (k + 1))
            (full.take (k + 1) ++ full.drop (k + 1)) := by
              rw [List.take_append_drop]
      _ = taoSection7OffsetPrefix (T + (k + 1)) (k + 1)
            (full.take (k + 1)) +
          taoSection6AmbientTailEmbed (k + 1) T l
            (taoSection7OffsetZMod T (full.drop (k + 1))) := by
              exact taoSection6OffsetZMod_append_eq_head_add_ambientTail
                (k + 1) T l (full.take (k + 1)) (full.drop (k + 1))
                  hheadLength hweight
      _ = taoCor63SourceOffsetZMod (T + (k + 1)) l
            (full.take (k + 1)) +
          taoSection6AmbientTailEmbed (k + 1) T l
            (taoSection7OffsetZMod T (full.drop (k + 1))) := by
              rw [taoSection7OffsetPrefix_eq_taoCor63SourceOffsetZMod
                (T + (k + 1)) (k + 1) l (full.take (k + 1))
                  hheadLength hweight]
  · rw [ite_eq_right hgate, ite_eq_right hgate]

theorem taoSection6GatedSourcePMF_eq_splitPairMap
    (CA : ℝ) (T k l : ℕ) :
    taoSection6GatedSourcePMF CA T k l =
      ((geom2PNatListPMF (k + 1)).bind fun head =>
        (geom2PNatListPMF T).map fun tail => (head, tail)).map
          (taoSection6GatedHeadTailPairKey CA T k l) := by
  unfold taoSection6GatedSourcePMF taoGatedOptionPMF
  change (geom2PNatListPMF (T + (k + 1))).map
      (taoSection6GatedSourceKey CA T k l) = _
  calc
    (geom2PNatListPMF (T + (k + 1))).map
        (taoSection6GatedSourceKey CA T k l) =
      (geom2PNatListPMF (T + (k + 1))).map
        (taoSection6GatedHeadTailPairKey CA T k l ∘
          fun full => (full.take (k + 1), full.drop (k + 1))) := by
            apply congrArg
              (fun f => (geom2PNatListPMF (T + (k + 1))).map f)
            funext full
            exact taoSection6GatedSourceKey_eq_pairKey CA T k l full
    _ = ((geom2PNatListPMF (T + (k + 1))).map
          (fun full => (full.take (k + 1), full.drop (k + 1)))).map
          (taoSection6GatedHeadTailPairKey CA T k l) := by
            rw [PMF.map_comp]
    _ = ((geom2PNatListPMF (k + 1)).bind fun head =>
        (geom2PNatListPMF T).map fun tail => (head, tail)).map
          (taoSection6GatedHeadTailPairKey CA T k l) := by
            have hsplit :
                (geom2PNatListPMF (T + (k + 1))).map
                    (fun full =>
                      (full.take (k + 1), full.drop (k + 1))) =
                  (geom2PNatListPMF (k + 1)).bind fun head =>
                    (geom2PNatListPMF T).map fun tail =>
                      (head, tail) := by
              simpa [Nat.add_comm] using
                geom2PNatListPMF_map_take_drop_eq (k + 1) T
            rw [hsplit]

theorem geom2PNatListPMF_map_gatedHeadTailPairKey_eq_kernel
    (CA : ℝ) (T k l : ℕ) (head : List ℕ+) :
    (geom2PNatListPMF T).map
        (fun tail =>
          taoSection6GatedHeadTailPairKey CA T k l (head, tail)) =
      taoOptionHeadTailKernel
        (taoSection6AmbientTailPMF (k + 1) T l)
        (taoGatedOptionKey
          (taoSection6HeadGate CA (T + (k + 1)) k l)
          (taoCor63SourceOffsetZMod (T + (k + 1)) l)
          head) := by
  classical
  by_cases hgate :
      taoSection6HeadGate CA (T + (k + 1)) k l head
  · unfold taoSection6GatedHeadTailPairKey taoGatedOptionKey
    simp only [ite_eq_left hgate]
    change
      (geom2PNatListPMF T).map
          (fun tail =>
            some
              (taoCor63SourceOffsetZMod (T + (k + 1)) l head +
                taoSection6AmbientTailEmbed (k + 1) T l
                  (taoSection7OffsetZMod T tail))) =
        (taoSection6AmbientTailPMF (k + 1) T l).map
          (fun z =>
            some
              (taoCor63SourceOffsetZMod (T + (k + 1)) l head + z))
    unfold taoSection6AmbientTailPMF
    rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod]
    rw [PMF.map_comp]
    rw [PMF.map_comp]
    rfl
  · unfold taoSection6GatedHeadTailPairKey taoGatedOptionKey
    simp only [ite_eq_right hgate]
    unfold taoOptionHeadTailKernel
    exact PMF.map_const (geom2PNatListPMF T) none

theorem taoSection6GatedSourcePMF_eq_headTail
    (CA : ℝ) (T k l : ℕ) :
    taoSection6GatedSourcePMF CA T k l =
      taoOptionHeadTailPMF
        (taoSection6HeadOptionPMF CA (T + (k + 1)) k l)
        (taoSection6AmbientTailPMF (k + 1) T l) := by
  rw [taoSection6GatedSourcePMF_eq_splitPairMap]
  rw [PMF.map_bind]
  unfold taoOptionHeadTailPMF taoSection6HeadOptionPMF
  unfold taoGatedOptionPMF
  rw [PMF.bind_map]
  apply congrArg (PMF.bind (geom2PNatListPMF (k + 1)))
  funext head
  rw [PMF.map_comp]
  exact geom2PNatListPMF_map_gatedHeadTailPairKey_eq_kernel
    CA T k l head

noncomputable def taoSection6GatedSourceSubmass
    (CA : ℝ) (T k l : ℕ)
    (x : ZMod (3 ^ (T + (k + 1)))) : ℝ :=
  (taoSection6GatedSourcePMF CA T k l (some x)).toReal

theorem taoSection6GatedSourceSubmass_eq_rawConvolution
    (CA : ℝ) (T k l : ℕ)
    (x : ZMod (3 ^ (T + (k + 1)))) :
    taoSection6GatedSourceSubmass CA T k l x =
      taoZModRawConvolution
        (taoSection6HeadSubmass CA (T + (k + 1)) k l)
        (fun z =>
          (taoSection6AmbientTailPMF (k + 1) T l z).toReal)
        x := by
  unfold taoSection6GatedSourceSubmass
  rw [taoSection6GatedSourcePMF_eq_headTail]
  rw [taoOptionHeadTailPMF_apply_some_toReal_eq_rawConvolution]
  rfl

theorem taoSection6GatedSourceSubmass_eq_zero_of_headGate_empty
    {CA : ℝ} {T k l : ℕ}
    (hempty : ¬ ∃ head : List ℕ+,
      taoSection6HeadGate CA (T + (k + 1)) k l head)
    (x : ZMod (3 ^ (T + (k + 1)))) :
    taoSection6GatedSourceSubmass CA T k l x = 0 := by
  rw [taoSection6GatedSourceSubmass_eq_rawConvolution]
  apply taoZModRawConvolution_eq_zero_of_left
  intro y
  exact taoSection6HeadSubmass_eq_zero_of_headGate_empty hempty y

theorem taoSection6FixedSliceOscillation_eq_zero_of_headGate_empty
    {CA : ℝ} {T k l m : ℕ}
    (hempty : ¬ ∃ head : List ℕ+,
      taoSection6HeadGate CA (T + (k + 1)) k l head) :
    taoZModPowOscillation m (T + (k + 1))
      (taoSection6GatedSourceSubmass CA T k l) = 0 := by
  have hsource :
      taoSection6GatedSourceSubmass CA T k l = fun _ => 0 := by
    funext x
    exact taoSection6GatedSourceSubmass_eq_zero_of_headGate_empty hempty x
  rw [hsource]
  exact taoZModPowOscillation_zero m (T + (k + 1))

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.AffineTrajectory
section
namespace Erdos1135

namespace Tao

theorem syracuse_iterate_odd_trajectory
    (n N : ℕ) (hN : Odd N) : Odd ((syracuse^[n]) N) := by
  induction n generalizing N with
  | zero => simpa using hN
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (syracuse N) (syracuse_odd N)

theorem syracuseValuationPNatList_add
    (m n N : ℕ) (hN : Odd N) :
    syracuseValuationPNatList (m + n) N hN =
      syracuseValuationPNatList m N hN ++
        syracuseValuationPNatList n ((syracuse^[m]) N)
          (syracuse_iterate_odd_trajectory m N hN) := by
  induction m generalizing N with
  | zero =>
      simp [syracuseValuationPNatList]
  | succ m ih =>
      rw [Nat.succ_add]
      simp only [syracuseValuationPNatList]
      rw [ih (syracuse N) (syracuse_odd N)]
      congr 2

theorem taoTupleWeight_append_trajectory (xs ys : List ℕ+) :
    taoTupleWeight (xs ++ ys) = taoTupleWeight xs + taoTupleWeight ys := by
  simp [taoTupleWeight]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Terras.Density.NaturalDensity
section
namespace Erdos1135

namespace Terras

open Filter

open scoped Topology

theorem nat_count_eq_count_classical (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    @Nat.count p (fun n => Classical.propDecidable (p n)) N = Nat.count p N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases h : p N <;> simp [h]

noncomputable def natCount (s : Set ℕ) (N : ℕ) : ℕ :=
  @Nat.count (fun n => n ∈ s) (fun n => Classical.propDecidable (n ∈ s)) N

theorem natCount_eq_count (s : Set ℕ) (N : ℕ) [DecidablePred (fun n => n ∈ s)] :
    natCount s N = N.count (fun n => n ∈ s) := by
  exact nat_count_eq_count_classical (fun n => n ∈ s) N

theorem natCount_mono {s t : Set ℕ} (hsub : s ⊆ t) (N : ℕ) :
    natCount s N ≤ natCount t N := by
  unfold natCount
  exact @Nat.count_mono_left (fun n => n ∈ s) (fun n => Classical.propDecidable (n ∈ s))
    (fun n => n ∈ t) (fun n => Classical.propDecidable (n ∈ t)) N
    (fun _k _hk hks => hsub hks)

end Terras

end Erdos1135
end

-- Upstream module Erdos1135.ND.Fourier.FixedTotalReferenceRatio
section
namespace Erdos1135

namespace ND

open scoped BigOperators

open Tao

noncomputable section

noncomputable def ndPMFWeightedExpectation
    {alpha : Type*} (p : PMF alpha) (phi : alpha → ℝ) : ℝ :=
  ∑' u, (p u).toReal * phi u

end

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZReverseGenerator
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

structure NDCommonZReverseEdge where
  source : ℕ
  target : ℕ
  exponent : ℕ
  source_pos : 0 < source
  target_pos : 0 < target
  affine : 2 ^ exponent * target = 3 * source + 1

def ndCommonZEdgeSourceWeight (q : ℕ) (e : NDCommonZReverseEdge) : ℝ :=
  (3 : ℝ) ^ q / (e.source : ℝ)

def ndCommonZEdgeTransportedWeight (q : ℕ)
    (e : NDCommonZReverseEdge) : ℝ :=
  (3 : ℝ) ^ (q + 1) /
    ((2 : ℝ) ^ e.exponent * (e.target : ℝ))

def ndCommonZEdgeDefect (q : ℕ) (e : NDCommonZReverseEdge) : ℝ :=
  (3 : ℝ) ^ q /
    ((e.source : ℝ) * (3 * (e.source : ℝ) + 1))

theorem ndCommonZEdgeDefect_nonneg
    (q : ℕ) (e : NDCommonZReverseEdge) :
    0 ≤ ndCommonZEdgeDefect q e := by
  unfold ndCommonZEdgeDefect
  positivity

theorem ndCommonZEdge_source_eq_transport_add_defect
    (q : ℕ) (e : NDCommonZReverseEdge) :
    ndCommonZEdgeSourceWeight q e =
      ndCommonZEdgeTransportedWeight q e +
        ndCommonZEdgeDefect q e := by
  have haffine :
      (2 : ℝ) ^ e.exponent * (e.target : ℝ) =
        3 * (e.source : ℝ) + 1 := by
    exact_mod_cast e.affine
  unfold ndCommonZEdgeSourceWeight ndCommonZEdgeTransportedWeight
    ndCommonZEdgeDefect
  rw [haffine]
  have hsv : (e.source : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt e.source_pos)
  have hden : 3 * (e.source : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hsv, hden]
  ring

def ndCommonZActualReverseEdge (v : ℕ) (hv : 0 < v) :
    NDCommonZReverseEdge where
  source := v
  target := Tao.syracuse v
  exponent := Tao.syracuseExponent v
  source_pos := hv
  target_pos := Tao.syracuse_pos v
  affine := Tao.two_pow_syracuseExponent_mul_syracuse v

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.FirstPassageInterval
section
namespace Erdos1135

namespace Tao

noncomputable section

def syracuseTerminalExponentPNat
    (r M : ℕ) (hM : Odd M) : ℕ+ :=
  ⟨syracuseExponent ((syracuse^[r]) M),
    syracuseExponent_pos_of_odd
      (syracuse_iterate_odd_trajectory r M hM)⟩

theorem syracuseValuationPNatList_succ_eq_append_terminal
    (r M : ℕ) (hM : Odd M) :
    syracuseValuationPNatList (r + 1) M hM =
      syracuseValuationPNatList r M hM ++
        [syracuseTerminalExponentPNat r M hM] := by
  rw [syracuseValuationPNatList_add r 1 M hM]
  simp [syracuseValuationPNatList, syracuseTerminalExponentPNat]

theorem taoTupleWeight_syracuseValuationPNatList_succ
    (r M : ℕ) (hM : Odd M) :
    taoTupleWeight (syracuseValuationPNatList (r + 1) M hM) =
      taoTupleWeight (syracuseValuationPNatList r M hM) +
        (syracuseTerminalExponentPNat r M hM : ℕ) := by
  rw [syracuseValuationPNatList_succ_eq_append_terminal,
    taoTupleWeight_append_trajectory]
  simp [taoTupleWeight]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.LogTimeCollatzBridge
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem collatz_iterate_syracuseValuationTime
    (n M : ℕ) (hM : Odd M) :
    (collatzStep^[n +
      taoTupleWeight (syracuseValuationPNatList n M hM)]) M =
        (syracuse^[n]) M := by
  induction n generalizing M with
  | zero =>
      simp [syracuseValuationPNatList, taoTupleWeight]
  | succ n ih =>
      let a : ℕ := syracuseExponent M
      let W : ℕ := taoTupleWeight
        (syracuseValuationPNatList n (syracuse M) (syracuse_odd M))
      have htime :
          n + 1 + (a + W) = (n + W) + (a + 1) := by omega
      simp only [syracuseValuationPNatList, taoTupleWeight,
        Function.iterate_succ_apply]
      change (collatzStep^[n + 1 + (a + W)]) M =
        (syracuse^[n]) (syracuse M)
      rw [htime, Function.iterate_add_apply]
      rw [collatz_iterate_syracuse_block hM]
      exact ih (syracuse M) (syracuse_odd M)

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZPathTelescoping
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

def ndCommonZOrbitEdge (N : ℕ) (hN : Odd N) (k : ℕ) :
    NDCommonZReverseEdge :=
  ndCommonZActualReverseEdge ((Tao.syracuse^[k]) N)
    (Odd.pos (Tao.syracuse_iterate_odd_trajectory k N hN))

@[simp] theorem ndCommonZOrbitEdge_source
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    (ndCommonZOrbitEdge N hN k).source = (Tao.syracuse^[k]) N :=
  rfl

@[simp] theorem ndCommonZOrbitEdge_target
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    (ndCommonZOrbitEdge N hN k).target =
      (Tao.syracuse^[k + 1]) N := by
  unfold ndCommonZOrbitEdge ndCommonZActualReverseEdge
  simp only
  rw [Function.iterate_succ_apply']

@[simp] theorem ndCommonZOrbitEdge_exponent
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    (ndCommonZOrbitEdge N hN k).exponent =
      Tao.syracuseExponent ((Tao.syracuse^[k]) N) :=
  rfl

noncomputable def ndCommonZOrbitPrefixGeomMass
    (N : ℕ) (hN : Odd N) (k : ℕ) : ℝ :=
  Tao.geom2PNatListMass (Tao.syracuseValuationPNatList k N hN)

noncomputable def ndCommonZOrbitPrefixMass
    (N : ℕ) (hN : Odd N) (k : ℕ) : ℝ :=
  ndCommonZOrbitPrefixGeomMass N hN k *
    ndCommonZEdgeSourceWeight k (ndCommonZOrbitEdge N hN k)

noncomputable def ndCommonZOrbitStepDefect
    (N : ℕ) (hN : Odd N) (k : ℕ) : ℝ :=
  ndCommonZOrbitPrefixGeomMass N hN k *
    ndCommonZEdgeDefect k (ndCommonZOrbitEdge N hN k)

theorem ndCommonZOrbitPrefixGeomMass_nonneg
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    0 ≤ ndCommonZOrbitPrefixGeomMass N hN k := by
  unfold ndCommonZOrbitPrefixGeomMass
  rw [Tao.geom2PNatListMass_eq_inv_pow]
  positivity

theorem ndCommonZOrbitStepDefect_nonneg
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    0 ≤ ndCommonZOrbitStepDefect N hN k := by
  exact mul_nonneg (ndCommonZOrbitPrefixGeomMass_nonneg N hN k)
    (ndCommonZEdgeDefect_nonneg k (ndCommonZOrbitEdge N hN k))

theorem ndCommonZOrbitPrefixGeomMass_succ
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    ndCommonZOrbitPrefixGeomMass N hN (k + 1) =
      ndCommonZOrbitPrefixGeomMass N hN k /
        (2 : ℝ) ^ Tao.syracuseExponent ((Tao.syracuse^[k]) N) := by
  unfold ndCommonZOrbitPrefixGeomMass
  rw [Tao.geom2PNatListMass_eq_inv_pow,
    Tao.geom2PNatListMass_eq_inv_pow,
    Tao.taoTupleWeight_syracuseValuationPNatList_succ]
  rw [pow_add]
  simp [Tao.syracuseTerminalExponentPNat]
  rw [div_eq_mul_inv]
  ring

theorem ndCommonZOrbit_transport_eq_nextMass
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    ndCommonZOrbitPrefixGeomMass N hN k *
        ndCommonZEdgeTransportedWeight k (ndCommonZOrbitEdge N hN k) =
      ndCommonZOrbitPrefixMass N hN (k + 1) := by
  unfold ndCommonZOrbitPrefixMass
  rw [ndCommonZOrbitPrefixGeomMass_succ]
  unfold ndCommonZEdgeTransportedWeight
    ndCommonZEdgeSourceWeight
  simp only [ndCommonZOrbitEdge_exponent, ndCommonZOrbitEdge_target,
    ndCommonZOrbitEdge_source]
  rw [pow_succ]
  ring

theorem ndCommonZOrbitPrefixMass_eq_next_add_defect
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    ndCommonZOrbitPrefixMass N hN k =
      ndCommonZOrbitPrefixMass N hN (k + 1) +
        ndCommonZOrbitStepDefect N hN k := by
  change
    ndCommonZOrbitPrefixGeomMass N hN k *
        ndCommonZEdgeSourceWeight k (ndCommonZOrbitEdge N hN k) =
      ndCommonZOrbitPrefixMass N hN (k + 1) +
        ndCommonZOrbitPrefixGeomMass N hN k *
          ndCommonZEdgeDefect k (ndCommonZOrbitEdge N hN k)
  rw [ndCommonZEdge_source_eq_transport_add_defect]
  rw [mul_add, ndCommonZOrbit_transport_eq_nextMass]

@[simp] theorem ndCommonZOrbitPrefixMass_zero
    (N : ℕ) (hN : Odd N) :
    ndCommonZOrbitPrefixMass N hN 0 = 1 / (N : ℝ) := by
  change
    Tao.geom2PNatListMass [] * ((3 : ℝ) ^ 0 / (N : ℝ)) =
      1 / (N : ℝ)
  simp [Tao.geom2PNatListMass]

theorem ndCommonZOrbitPrefixMass_antitone_step
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    ndCommonZOrbitPrefixMass N hN (k + 1) ≤
      ndCommonZOrbitPrefixMass N hN k := by
  rw [ndCommonZOrbitPrefixMass_eq_next_add_defect N hN k]
  exact le_add_of_nonneg_right (ndCommonZOrbitStepDefect_nonneg N hN k)

theorem ndCommonZOrbitPrefixMass_le_zero
    (N : ℕ) (hN : Odd N) (k : ℕ) :
    ndCommonZOrbitPrefixMass N hN k ≤
      ndCommonZOrbitPrefixMass N hN 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      exact (ndCommonZOrbitPrefixMass_antitone_step N hN k).trans ih

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Statement
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open Filter

def rawCollatzLogTimeOneSet (Ctime : ℝ) : Set ℕ :=
  {N : ℕ | 0 < N ∧ ∃ m : ℕ,
    (m : ℝ) ≤ Ctime * Real.log (N : ℝ) ∧
      (collatzStep^[m]) N = 1}

theorem rawCollatzLogTimeOneSet_mono {Ctime Dtime : ℝ}
    (hCD : Ctime ≤ Dtime) :
    rawCollatzLogTimeOneSet Ctime ⊆ rawCollatzLogTimeOneSet Dtime := by
  intro N hN
  rcases hN with ⟨hNpos, m, hm, hreach⟩
  refine ⟨hNpos, m, ?_, hreach⟩
  have hNOne : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.2 hNpos.ne')
  exact hm.trans (mul_le_mul_of_nonneg_right hCD (Real.log_nonneg hNOne))

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.CountableMarkov
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoPMFENNExpectation
    {α : Type*} (p : PMF α) (F : α → ENNReal) : ENNReal :=
  ∑' a, p a * F a

theorem taoPMFENNExpectation_map
    {α β : Type*} (p : PMF α) (f : α → β) (G : β → ENNReal) :
    taoPMFENNExpectation (p.map f) G =
      taoPMFENNExpectation p (G ∘ f) := by
  classical
  unfold taoPMFENNExpectation
  calc
    (∑' b, (p.map f) b * G b) =
        ∑' b, (∑' a, if b = f a then p a else 0) * G b := by
      apply tsum_congr
      intro b
      rw [PMF.map_apply]
    _ = ∑' b, ∑' a, (if b = f a then p a else 0) * G b := by
      apply tsum_congr
      intro b
      rw [ENNReal.tsum_mul_right]
    _ = ∑' a, ∑' b, (if b = f a then p a else 0) * G b := by
      rw [tsum_comm]
    _ = ∑' a, p a * G (f a) := by
      apply tsum_congr
      intro a
      rw [tsum_eq_single (f a)]
      · simp
      · intro b hba
        simp [hba]
    _ = ∑' a, p a * (G ∘ f) a := by rfl

theorem taoPMFENNExpectation_bind
    {α β : Type*} (p : PMF α) (q : α → PMF β) (G : β → ENNReal) :
    taoPMFENNExpectation (p.bind q) G =
      ∑' a, p a * taoPMFENNExpectation (q a) G := by
  classical
  unfold taoPMFENNExpectation
  calc
    (∑' b, (p.bind q) b * G b) =
        ∑' b, (∑' a, p a * q a b) * G b := by
      apply tsum_congr
      intro b
      rw [PMF.bind_apply]
    _ = ∑' b, ∑' a, (p a * q a b) * G b := by
      apply tsum_congr
      intro b
      rw [ENNReal.tsum_mul_right]
    _ = ∑' a, ∑' b, (p a * q a b) * G b := by
      rw [tsum_comm]
    _ = ∑' a, p a * ∑' b, q a b * G b := by
      apply tsum_congr
      intro a
      calc
        (∑' b, (p a * q a b) * G b) =
            ∑' b, p a * (q a b * G b) := by
          apply tsum_congr
          intro b
          ac_rfl
        _ = p a * ∑' b, q a b * G b := ENNReal.tsum_mul_left

theorem taoPMFENNExpectation_mul_const
    {α : Type*} (p : PMF α) (F : α → ENNReal) (C : ENNReal) :
    taoPMFENNExpectation p (fun a => F a * C) =
      taoPMFENNExpectation p F * C := by
  unfold taoPMFENNExpectation
  calc
    (∑' a, p a * (F a * C)) = ∑' a, (p a * F a) * C := by
      apply tsum_congr
      intro a
      ac_rfl
    _ = (∑' a, p a * F a) * C := ENNReal.tsum_mul_right

theorem taoPMFENNExpectation_indicator_one_eq_toOuterMeasure
    {α : Type*} (p : PMF α) (E : Set α) :
    taoPMFENNExpectation p (E.indicator fun _ => 1) =
      p.toOuterMeasure E := by
  classical
  unfold taoPMFENNExpectation
  rw [PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ E <;> simp [Set.indicator, ha]

theorem tao_pmfToOuterMeasure_gt_mul_le_expectation
    {α : Type*} (p : PMF α) (F : α → ENNReal) (cutoff : ENNReal) :
    p.toOuterMeasure {a | cutoff < F a} * cutoff ≤
      taoPMFENNExpectation p F := by
  let E : Set α := {a | cutoff < F a}
  rw [← taoPMFENNExpectation_indicator_one_eq_toOuterMeasure]
  rw [← taoPMFENNExpectation_mul_const]
  unfold taoPMFENNExpectation
  apply tsum_le_tsum
  intro a
  by_cases ha : a ∈ E
  · have hcut : cutoff ≤ F a := le_of_lt ha
    have hmem : cutoff < F a := by simpa [E] using ha
    simp only [Set.indicator, Set.mem_ofPred_eq, hmem, ite_true, one_mul]
    exact mul_le_mul_of_nonneg_left hcut zero_le
  · have hnot : ¬ cutoff < F a := by simpa [E] using ha
    simp [Set.indicator, hnot]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.Geom2CenteredMoment
section
open scoped BigOperators Topology

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoGeom2CenteredExpMoment (t : ℝ) : ℝ :=
  ∑' a : ℕ+, (geom2PNat a).toReal *
    Real.exp (t * (((a : ℕ) : ℝ) - 2))

theorem taoGeom2CenteredExpMoment_eq
    {t : ℝ} (ht : Real.exp t < 2) :
    taoGeom2CenteredExpMoment t =
      Real.exp (-t) / (2 - Real.exp t) := by
  have hratio0 : 0 ≤ Real.exp t / 2 := by positivity
  have hratio1 : Real.exp t / 2 < 1 := by linarith
  unfold taoGeom2CenteredExpMoment
  calc
    (∑' a : ℕ+, (geom2PNat a).toReal *
        Real.exp (t * (((a : ℕ) : ℝ) - 2))) =
      ∑' n : ℕ, (geom2PNat (Equiv.pnatEquivNat.symm n)).toReal *
        Real.exp (t *
          ((((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) : ℝ) - 2)) := by
            exact (Equiv.pnatEquivNat.symm.tsum_eq _).symm
    _ = ∑' n : ℕ, (Real.exp (-t) / 2) * (Real.exp t / 2) ^ n := by
      apply tsum_congr
      intro n
      rw [Equiv.pnatEquivNat_symm_apply]
      have hmass :
          (geom2PNat n.succPNat).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
        simpa using geom2PNat_apply_toReal n.succPNat
      have hcoe : ((n.succPNat : ℕ+) : ℕ) = n + 1 := by rfl
      rw [hmass, hcoe]
      rw [show t * (((n + 1 : ℕ) : ℝ) - 2) =
          -t + (n : ℝ) * t by
            push_cast
            ring,
        Real.exp_add, Real.exp_nat_mul]
      ring
    _ = (Real.exp (-t) / 2) * ∑' n : ℕ, (Real.exp t / 2) ^ n := by
      rw [tsum_mul_left]
    _ = (Real.exp (-t) / 2) * (1 - Real.exp t / 2)⁻¹ := by
      rw [tsum_geometric_of_lt_one hratio0 hratio1]
    _ = Real.exp (-t) / (2 - Real.exp t) := by
      have hden : 2 - Real.exp t ≠ 0 := by linarith
      field_simp

theorem summable_geom2PNat_mul_centeredExp
    {t : ℝ} (ht : Real.exp t < 2) :
    Summable fun a : ℕ+ =>
      (geom2PNat a).toReal * Real.exp (t * (((a : ℕ) : ℝ) - 2)) := by
  have hratio0 : 0 ≤ Real.exp t / 2 := by positivity
  have hratio1 : Real.exp t / 2 < 1 := by linarith
  apply (Equiv.pnatEquivNat.symm.summable_iff).mp
  have hs : Summable fun n : ℕ =>
      (Real.exp (-t) / 2) * (Real.exp t / 2) ^ n :=
    (summable_geometric_of_norm_lt_one
      (show ‖Real.exp t / 2‖ < 1 by
        rw [Real.norm_of_nonneg hratio0]
        exact hratio1)).mul_left _
  apply hs.congr
  intro n
  rw [Function.comp_apply, Equiv.pnatEquivNat_symm_apply]
  have hmass :
      (geom2PNat n.succPNat).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
    simpa using geom2PNat_apply_toReal n.succPNat
  have hcoe : ((n.succPNat : ℕ+) : ℕ) = n + 1 := by rfl
  rw [hmass, hcoe]
  rw [show t * (((n + 1 : ℕ) : ℝ) - 2) =
      -t + (n : ℝ) * t by
        push_cast
        ring,
    Real.exp_add, Real.exp_nat_mul]
  ring

theorem taoGeom2CenteredExpMoment_nonneg (t : ℝ) :
    0 ≤ taoGeom2CenteredExpMoment t := by
  unfold taoGeom2CenteredExpMoment
  exact tsum_nonneg fun a =>
    mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

private theorem one_sub_sq_inv_le_exp_two_mul
    {x : ℝ} (hx : 0 ≤ x) (hxhalf : 2 * x ≤ 1) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hden : 0 < 1 - x := by linarith
  calc
    (1 - x)⁻¹ ≤ 1 + 2 * x := (inv_le_iff_one_le_mul₀ hden).2 (by
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ 1 - 2 * x)])
    _ = 2 * x + 1 := by ring
    _ ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)

private theorem exp_lt_two_of_abs_le_quarter
    {t : ℝ} (ht : |t| ≤ 1 / 4) : Real.exp t < 2 := by
  by_cases ht0 : 0 ≤ t
  · have ht1 : t < 1 := by
      have := (le_trans (le_abs_self t) ht)
      norm_num at this ⊢
      linarith
    have hexp : Real.exp t ≤ (1 - t)⁻¹ := by
      simpa [one_div] using
        Real.exp_bound_div_one_sub_of_interval ht0 ht1
    have hden : 0 < 1 - t := by linarith
    have hinv : (1 - t)⁻¹ ≤ (4 / 3 : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hden]
      have htq : t ≤ 1 / 4 := (le_abs_self t).trans ht
      nlinarith
    exact lt_of_le_of_lt (hexp.trans hinv) (by norm_num)
  · have htneg : t < 0 := lt_of_not_ge ht0
    exact (Real.exp_lt_one_iff.mpr htneg).trans (by norm_num)

theorem taoGeom2CenteredExpMoment_eq_one_sub_sq_inv
    {t : ℝ} (ht : Real.exp t < 2) :
    taoGeom2CenteredExpMoment t =
      (1 - (Real.exp t - 1) ^ 2)⁻¹ := by
  rw [taoGeom2CenteredExpMoment_eq ht]
  rw [Real.exp_neg]
  rw [show 1 - (Real.exp t - 1) ^ 2 =
      Real.exp t * (2 - Real.exp t) by ring]
  rw [mul_inv, div_eq_mul_inv]

theorem taoGeom2CenteredExpMoment_le_exp_eight_mul_sq
    {t : ℝ} (ht : |t| ≤ 1 / 4) :
    taoGeom2CenteredExpMoment t ≤ Real.exp (8 * t ^ 2) := by
  have hadm : Real.exp t < 2 := exp_lt_two_of_abs_le_quarter ht
  let u : ℝ := Real.exp t - 1
  have huabs : |u| ≤ 2 * |t| := by
    exact Real.abs_exp_sub_one_le (by linarith)
  have htquarter : |t| ≤ 1 / 4 := ht
  have hu2 : u ^ 2 ≤ 4 * t ^ 2 := by
    nlinarith [sq_nonneg (|u|), sq_nonneg (|t|),
      pow_le_pow_left₀ (abs_nonneg u) huabs 2,
      sq_abs u, sq_abs t]
  have huHalf : 2 * u ^ 2 ≤ 1 := by
    have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) htquarter 2
    nlinarith
  calc
    taoGeom2CenteredExpMoment t = (1 - u ^ 2)⁻¹ := by
      simpa [u] using taoGeom2CenteredExpMoment_eq_one_sub_sq_inv hadm
    _ ≤ Real.exp (2 * u ^ 2) :=
      one_sub_sq_inv_le_exp_two_mul (sq_nonneg u) huHalf
    _ ≤ Real.exp (8 * t ^ 2) := by
      exact Real.exp_le_exp.mpr (by nlinarith)

noncomputable def taoGeom2CenteredListWeight (as : List ℕ+) : ℝ :=
  ((taoTupleWeight as : ℕ) : ℝ) - 2 * (as.length : ℝ)

theorem taoGeom2CenteredListWeight_cons (a : ℕ+) (as : List ℕ+) :
    taoGeom2CenteredListWeight (a :: as) =
      (((a : ℕ) : ℝ) - 2) + taoGeom2CenteredListWeight as := by
  unfold taoGeom2CenteredListWeight taoTupleWeight
  simp
  ring

theorem taoGeom2CenteredExpMoment_ennreal
    {t : ℝ} (ht : Real.exp t < 2) :
    taoPMFENNExpectation geom2PNat
        (fun a => ENNReal.ofReal
          (Real.exp (t * (((a : ℕ) : ℝ) - 2)))) =
      ENNReal.ofReal (taoGeom2CenteredExpMoment t) := by
  unfold taoPMFENNExpectation taoGeom2CenteredExpMoment
  rw [ENNReal.ofReal_tsum_of_nonneg]
  · apply tsum_congr
    intro a
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top geom2PNat a)]
  · intro a
    exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  · exact summable_geom2PNat_mul_centeredExp ht

private theorem geom2CenteredExpWeight_cons
    (t : ℝ) (a : ℕ+) (as : List ℕ+) :
    ENNReal.ofReal
        (Real.exp (t * taoGeom2CenteredListWeight (a :: as))) =
      ENNReal.ofReal (Real.exp (t * (((a : ℕ) : ℝ) - 2))) *
        ENNReal.ofReal
          (Real.exp (t * taoGeom2CenteredListWeight as)) := by
  rw [taoGeom2CenteredListWeight_cons, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

set_option maxHeartbeats 800000 in
theorem geom2PNatListPMF_centeredExpMoment_ennreal
    (N : ℕ) {t : ℝ} (ht : Real.exp t < 2) :
    taoPMFENNExpectation (geom2PNatListPMF N)
        (fun as => ENNReal.ofReal
          (Real.exp (t * taoGeom2CenteredListWeight as))) =
      ENNReal.ofReal (taoGeom2CenteredExpMoment t) ^ N := by
  induction N with
  | zero =>
      unfold taoPMFENNExpectation
      rw [tsum_eq_single []]
      · simp [geom2PNatListPMF, taoGeom2CenteredListWeight]
      · intro as hne
        simp [geom2PNatListPMF, hne]
  | succ N ih =>
      let W : List ℕ+ → ENNReal := fun as =>
        ENNReal.ofReal
          (Real.exp (t * taoGeom2CenteredListWeight as))
      let WT : List ℕ+ → ENNReal := fun as =>
        ENNReal.ofReal
          (Real.exp (t * taoGeom2CenteredListWeight as))
      calc
        taoPMFENNExpectation (geom2PNatListPMF (N + 1)) W =
            taoPMFENNExpectation
              (geom2PNat.bind fun a =>
                (geom2PNatListPMF N).map fun as => a :: as) W := by rfl
        _ = ∑' a, geom2PNat a *
            taoPMFENNExpectation
              ((geom2PNatListPMF N).map fun as => a :: as) W :=
          taoPMFENNExpectation_bind _ _ _
        _ = ∑' a, geom2PNat a *
            taoPMFENNExpectation (geom2PNatListPMF N)
              (W ∘ fun as => a :: as) := by
          apply tsum_congr
          intro a
          rw [taoPMFENNExpectation_map]
        _ = ∑' a, geom2PNat a *
            (ENNReal.ofReal
                (Real.exp (t * (((a : ℕ) : ℝ) - 2))) *
              taoPMFENNExpectation (geom2PNatListPMF N) WT) := by
          apply tsum_congr
          intro a
          apply congrArg (fun z : ENNReal => geom2PNat a * z)
          unfold taoPMFENNExpectation
          calc
            (∑' as, geom2PNatListPMF N as *
                (W ∘ fun as => a :: as) as) =
                ∑' as, geom2PNatListPMF N as *
                  (ENNReal.ofReal
                      (Real.exp (t * (((a : ℕ) : ℝ) - 2))) * WT as) := by
              apply tsum_congr
              intro as
              dsimp only [Function.comp_apply, W, WT]
              rw [geom2CenteredExpWeight_cons]
            _ = ENNReal.ofReal
                  (Real.exp (t * (((a : ℕ) : ℝ) - 2))) *
                ∑' as, geom2PNatListPMF N as * WT as := by
              calc
                (∑' as, geom2PNatListPMF N as *
                    (ENNReal.ofReal
                        (Real.exp (t * (((a : ℕ) : ℝ) - 2))) * WT as)) =
                    ∑' as, ENNReal.ofReal
                        (Real.exp (t * (((a : ℕ) : ℝ) - 2))) *
                      (geom2PNatListPMF N as * WT as) := by
                  apply tsum_congr
                  intro as
                  ac_rfl
                _ = ENNReal.ofReal
                    (Real.exp (t * (((a : ℕ) : ℝ) - 2))) *
                    ∑' as, geom2PNatListPMF N as * WT as :=
                  ENNReal.tsum_mul_left
        _ = (∑' a, geom2PNat a * ENNReal.ofReal
              (Real.exp (t * (((a : ℕ) : ℝ) - 2)))) *
            taoPMFENNExpectation (geom2PNatListPMF N) WT := by
          calc
            (∑' a, geom2PNat a *
                (ENNReal.ofReal
                    (Real.exp (t * (((a : ℕ) : ℝ) - 2))) *
                  taoPMFENNExpectation (geom2PNatListPMF N) WT)) =
                ∑' a, (geom2PNat a * ENNReal.ofReal
                    (Real.exp (t * (((a : ℕ) : ℝ) - 2)))) *
                  taoPMFENNExpectation (geom2PNatListPMF N) WT := by
              apply tsum_congr
              intro a
              ac_rfl
            _ = (∑' a, geom2PNat a * ENNReal.ofReal
                  (Real.exp (t * (((a : ℕ) : ℝ) - 2)))) *
                taoPMFENNExpectation (geom2PNatListPMF N) WT :=
              ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (taoGeom2CenteredExpMoment t) *
            (ENNReal.ofReal (taoGeom2CenteredExpMoment t) ^ N) := by
          rw [show (∑' a, geom2PNat a * ENNReal.ofReal
              (Real.exp (t * (((a : ℕ) : ℝ) - 2)))) =
                ENNReal.ofReal (taoGeom2CenteredExpMoment t) by
              simpa [taoPMFENNExpectation] using
                taoGeom2CenteredExpMoment_ennreal ht]
          rw [show taoPMFENNExpectation (geom2PNatListPMF N) WT =
              ENNReal.ofReal (taoGeom2CenteredExpMoment t) ^ N by
                simpa [WT] using ih]
        _ = ENNReal.ofReal (taoGeom2CenteredExpMoment t) ^ (N + 1) := by
          rw [pow_succ']

theorem geom2PNatListPMF_centeredWeight_upperTail_le
    (N : ℕ) {t lambda : ℝ} (ht : 0 < t) (htsmall : t ≤ 1 / 4) :
    ((geom2PNatListPMF N).toOuterMeasure
        {as | lambda < taoGeom2CenteredListWeight as}).toReal ≤
      Real.exp (-t * lambda + 8 * t ^ 2 * N) := by
  let F : List ℕ+ → ENNReal := fun as =>
    ENNReal.ofReal
      (Real.exp (t * taoGeom2CenteredListWeight as))
  let cutoff : ENNReal := ENNReal.ofReal (Real.exp (t * lambda))
  have htAbs : |t| ≤ 1 / 4 := by
    rw [abs_of_pos ht]
    exact htsmall
  have hadm : Real.exp t < 2 := exp_lt_two_of_abs_le_quarter htAbs
  have hevent :
      {as | cutoff < F as} =
        {as | lambda < taoGeom2CenteredListWeight as} := by
    ext as
    simp only [Set.mem_ofPred_eq, F, cutoff]
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    rw [Real.exp_lt_exp]
    constructor <;> intro h <;> nlinarith
  have hmarkov :=
    tao_pmfToOuterMeasure_gt_mul_le_expectation
      (geom2PNatListPMF N) F cutoff
  rw [hevent] at hmarkov
  have hexpect :
      taoPMFENNExpectation (geom2PNatListPMF N) F =
        ENNReal.ofReal (taoGeom2CenteredExpMoment t) ^ N := by
    simpa [F] using geom2PNatListPMF_centeredExpMoment_ennreal N hadm
  rw [hexpect] at hmarkov
  have hreal := ENNReal.toReal_mono
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hmarkov
  have hmul :
      ((geom2PNatListPMF N).toOuterMeasure
          {as | lambda < taoGeom2CenteredListWeight as}).toReal *
          Real.exp (t * lambda) ≤
        taoGeom2CenteredExpMoment t ^ N := by
    simpa [cutoff, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (taoGeom2CenteredExpMoment_nonneg t)] using hreal
  have hpow : taoGeom2CenteredExpMoment t ^ N ≤
      Real.exp (8 * t ^ 2 * N) := by
    calc
      taoGeom2CenteredExpMoment t ^ N ≤ Real.exp (8 * t ^ 2) ^ N :=
        pow_le_pow_left₀ (taoGeom2CenteredExpMoment_nonneg t)
          (taoGeom2CenteredExpMoment_le_exp_eight_mul_sq htAbs) N
      _ = Real.exp (8 * t ^ 2 * N) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  calc
    ((geom2PNatListPMF N).toOuterMeasure
        {as | lambda < taoGeom2CenteredListWeight as}).toReal ≤
        Real.exp (8 * t ^ 2 * N) / Real.exp (t * lambda) := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      exact hmul.trans hpow
    _ = Real.exp (-t * lambda + 8 * t ^ 2 * N) := by
      rw [← Real.exp_sub]
      congr 1
      ring

theorem geom2PNatListPMF_centeredWeight_lowerTail_le
    (N : ℕ) {t lambda : ℝ} (ht : 0 < t) (htsmall : t ≤ 1 / 4) :
    ((geom2PNatListPMF N).toOuterMeasure
        {as | taoGeom2CenteredListWeight as < -lambda}).toReal ≤
      Real.exp (-t * lambda + 8 * t ^ 2 * N) := by
  let F : List ℕ+ → ENNReal := fun as =>
    ENNReal.ofReal
      (Real.exp ((-t) * taoGeom2CenteredListWeight as))
  let cutoff : ENNReal := ENNReal.ofReal (Real.exp (t * lambda))
  have htAbs : |-t| ≤ 1 / 4 := by
    rw [abs_neg, abs_of_pos ht]
    exact htsmall
  have hadm : Real.exp (-t) < 2 := exp_lt_two_of_abs_le_quarter htAbs
  have hevent :
      {as | cutoff < F as} =
        {as | taoGeom2CenteredListWeight as < -lambda} := by
    ext as
    simp only [Set.mem_ofPred_eq, F, cutoff]
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    rw [Real.exp_lt_exp]
    constructor <;> intro h <;> nlinarith
  have hmarkov :=
    tao_pmfToOuterMeasure_gt_mul_le_expectation
      (geom2PNatListPMF N) F cutoff
  rw [hevent] at hmarkov
  have hexpect :
      taoPMFENNExpectation (geom2PNatListPMF N) F =
        ENNReal.ofReal (taoGeom2CenteredExpMoment (-t)) ^ N := by
    simpa [F] using geom2PNatListPMF_centeredExpMoment_ennreal N hadm
  rw [hexpect] at hmarkov
  have hreal := ENNReal.toReal_mono
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hmarkov
  have hmul :
      ((geom2PNatListPMF N).toOuterMeasure
          {as | taoGeom2CenteredListWeight as < -lambda}).toReal *
          Real.exp (t * lambda) ≤
        taoGeom2CenteredExpMoment (-t) ^ N := by
    simpa [cutoff, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (taoGeom2CenteredExpMoment_nonneg (-t))] using hreal
  have hpow : taoGeom2CenteredExpMoment (-t) ^ N ≤
      Real.exp (8 * t ^ 2 * N) := by
    calc
      taoGeom2CenteredExpMoment (-t) ^ N ≤ Real.exp (8 * (-t) ^ 2) ^ N :=
        pow_le_pow_left₀ (taoGeom2CenteredExpMoment_nonneg (-t))
          (taoGeom2CenteredExpMoment_le_exp_eight_mul_sq htAbs) N
      _ = Real.exp (8 * t ^ 2 * N) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  calc
    ((geom2PNatListPMF N).toOuterMeasure
        {as | taoGeom2CenteredListWeight as < -lambda}).toReal ≤
        Real.exp (8 * t ^ 2 * N) / Real.exp (t * lambda) := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      exact hmul.trans hpow
    _ = Real.exp (-t * lambda + 8 * t ^ 2 * N) := by
      rw [← Real.exp_sub]
      congr 1
      ring

theorem geom2PNatListPMF_centeredWeight_absTail_le
    (N : ℕ) {t lambda : ℝ} (ht : 0 < t) (htsmall : t ≤ 1 / 4)
    (hlambda : 0 ≤ lambda) :
    ((geom2PNatListPMF N).toOuterMeasure
        {as | lambda < |taoGeom2CenteredListWeight as|}).toReal ≤
      2 * Real.exp (-t * lambda + 8 * t ^ 2 * N) := by
  let Epos : Set (List ℕ+) :=
    {as | lambda < taoGeom2CenteredListWeight as}
  let Eneg : Set (List ℕ+) :=
    {as | taoGeom2CenteredListWeight as < -lambda}
  have hevent :
      {as | lambda < |taoGeom2CenteredListWeight as|} = Epos ∪ Eneg := by
    ext as
    simp only [Set.mem_ofPred_eq, Set.mem_union, Epos, Eneg]
    by_cases hweight : 0 ≤ taoGeom2CenteredListWeight as
    · rw [abs_of_nonneg hweight]
      constructor
      · intro h
        exact Or.inl h
      · rintro (h | h)
        · exact h
        · linarith
    · have hweightNeg : taoGeom2CenteredListWeight as < 0 := lt_of_not_ge hweight
      rw [abs_of_neg hweightNeg]
      constructor
      · intro h
        exact Or.inr (by linarith)
      · rintro (h | h)
        · linarith
        · linarith
  have hunion := MeasureTheory.measure_union_le
    (μ := (geom2PNatListPMF N).toOuterMeasure) Epos Eneg
  rw [← hevent] at hunion
  have hfinite (E : Set (List ℕ+)) :
      (geom2PNatListPMF N).toOuterMeasure E ≠ ⊤ := by
    apply ne_of_lt
    calc
      (geom2PNatListPMF N).toOuterMeasure E ≤
          (geom2PNatListPMF N).toOuterMeasure Set.univ :=
        (geom2PNatListPMF N).toOuterMeasure.mono (Set.subset_univ E)
      _ = 1 := ((geom2PNatListPMF N).toOuterMeasure_apply_eq_one_iff
        Set.univ).2 (Set.subset_univ _)
      _ < ⊤ := ENNReal.one_lt_top
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hfinite Epos, hfinite Eneg⟩)
    hunion
  rw [ENNReal.toReal_add (hfinite Epos) (hfinite Eneg)] at hreal
  have hpos := geom2PNatListPMF_centeredWeight_upperTail_le
    N (t := t) (lambda := lambda) ht htsmall
  have hneg := geom2PNatListPMF_centeredWeight_lowerTail_le
    N (t := t) (lambda := lambda) ht htsmall
  calc
    ((geom2PNatListPMF N).toOuterMeasure
        {as | lambda < |taoGeom2CenteredListWeight as|}).toReal ≤
        ((geom2PNatListPMF N).toOuterMeasure Epos).toReal +
          ((geom2PNatListPMF N).toOuterMeasure Eneg).toReal := hreal
    _ ≤ Real.exp (-t * lambda + 8 * t ^ 2 * N) +
        Real.exp (-t * lambda + 8 * t ^ 2 * N) := by
      exact add_le_add (by simpa [Epos] using hpos) (by simpa [Eneg] using hneg)
    _ = 2 * Real.exp (-t * lambda + 8 * t ^ 2 * N) := by ring

noncomputable def taoGeom2ChernoffRate (N : ℕ) (lambda : ℝ) : ℝ :=
  min (lambda / (16 * (N : ℝ))) (1 / 4)

theorem taoGeom2ChernoffRate_pos
    {N : ℕ} {lambda : ℝ} (hN : 0 < N) (hlambda : 0 < lambda) :
    0 < taoGeom2ChernoffRate N lambda := by
  unfold taoGeom2ChernoffRate
  apply lt_min
  · positivity
  · norm_num

theorem taoGeom2ChernoffRate_le_quarter (N : ℕ) (lambda : ℝ) :
    taoGeom2ChernoffRate N lambda ≤ 1 / 4 := by
  exact min_le_right _ _

private theorem taoGeom2ChernoffRate_exponent_le
    {N : ℕ} {lambda : ℝ} (hN : 0 < N) (hlambda : 0 < lambda) :
    -taoGeom2ChernoffRate N lambda * lambda +
        8 * taoGeom2ChernoffRate N lambda ^ 2 * N ≤
      -min (lambda ^ 2 / (32 * (N : ℝ))) (lambda / 8) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hsmall : lambda ≤ 4 * (N : ℝ)
  · have hrate : taoGeom2ChernoffRate N lambda =
        lambda / (16 * (N : ℝ)) := by
      unfold taoGeom2ChernoffRate
      rw [min_eq_left]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * N)]
      nlinarith
    have hmin : min (lambda ^ 2 / (32 * (N : ℝ))) (lambda / 8) =
        lambda ^ 2 / (32 * (N : ℝ)) := by
      rw [min_eq_left]
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 32 * N)
        (by norm_num : (0 : ℝ) < 8)]
      nlinarith [mul_pos hlambda hNR]
    rw [hrate, hmin]
    field_simp [hNR.ne']
    ring_nf
    norm_num
  · have hlarge : 4 * (N : ℝ) < lambda := lt_of_not_ge hsmall
    have hrate : taoGeom2ChernoffRate N lambda = 1 / 4 := by
      unfold taoGeom2ChernoffRate
      rw [min_eq_right]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * N)]
      nlinarith
    have hmin : min (lambda ^ 2 / (32 * (N : ℝ))) (lambda / 8) =
        lambda / 8 := by
      rw [min_eq_right]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8)
        (by positivity : (0 : ℝ) < 32 * N)]
      nlinarith [mul_pos hlambda hNR]
    rw [hrate, hmin]
    norm_num
    nlinarith

theorem geom2PNatListPMF_centeredWeight_absTail_le_min
    {N : ℕ} (hN : 0 < N) {lambda : ℝ} (hlambda : 0 < lambda) :
    ((geom2PNatListPMF N).toOuterMeasure
        {as | lambda < |taoGeom2CenteredListWeight as|}).toReal ≤
      2 * Real.exp
        (-min (lambda ^ 2 / (32 * (N : ℝ))) (lambda / 8)) := by
  let t := taoGeom2ChernoffRate N lambda
  have ht : 0 < t := taoGeom2ChernoffRate_pos hN hlambda
  have htsmall : t ≤ 1 / 4 := taoGeom2ChernoffRate_le_quarter N lambda
  have htail := geom2PNatListPMF_centeredWeight_absTail_le
    N ht htsmall hlambda.le
  calc
    ((geom2PNatListPMF N).toOuterMeasure
        {as | lambda < |taoGeom2CenteredListWeight as|}).toReal ≤
      2 * Real.exp (-t * lambda + 8 * t ^ 2 * N) := htail
    _ ≤ 2 * Real.exp
        (-min (lambda ^ 2 / (32 * (N : ℝ))) (lambda / 8)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      exact taoGeom2ChernoffRate_exponent_le hN hlambda

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.ND.Probability.Geom2FiniteTwoEventTail
section
namespace Erdos1135

namespace ND

open scoped BigOperators

noncomputable section

theorem geom2PNatListPMF_take_event_outerMeasure_toReal
    {r m : ℕ} (hrm : r ≤ m) (A : Set (List ℕ+)) :
    ((Tao.geom2PNatListPMF m).toOuterMeasure
      ((fun bs => bs.take r) ⁻¹' A)).toReal =
    ((Tao.geom2PNatListPMF r).toOuterMeasure A).toReal := by
  rw [← Tao.geom2PNatListPMF_map_take_low_eq_of_le hrm]
  rw [PMF.toOuterMeasure_map_apply]

end

end ND

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.GatedSubmassPartition
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem taoPMFToOuterMeasure_biUnion_finset_eq_sum
    {ι α : Type*} [DecidableEq ι]
    (p : PMF α) (I : Finset ι) (F : ι → Set α)
    (hdisjoint : Set.PairwiseDisjoint (I : Set ι) F) :
    p.toOuterMeasure (⋃ i ∈ I, F i) =
      ∑ i ∈ I, p.toOuterMeasure (F i) := by
  classical
  let : MeasurableSpace α := ⊤
  have hmeasure :
      p.toMeasure (⋃ i ∈ I, F i) = ∑ i ∈ I, p.toMeasure (F i) :=
    MeasureTheory.measure_biUnion_finset hdisjoint (by simp)
  calc
    p.toOuterMeasure (⋃ i ∈ I, F i) =
        p.toMeasure (⋃ i ∈ I, F i) := by
      symm
      exact p.toMeasure_apply_eq_toOuterMeasure_apply (by simp)
    _ = ∑ i ∈ I, p.toMeasure (F i) := hmeasure
    _ = ∑ i ∈ I, p.toOuterMeasure (F i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact p.toMeasure_apply_eq_toOuterMeasure_apply (by simp)

theorem taoGatedOptionPMF_apply_some_eq_toOuterMeasure
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β) (y : β) :
    taoGatedOptionPMF p G f (some y) =
      p.toOuterMeasure {a | G a ∧ f a = y} := by
  classical
  unfold taoGatedOptionPMF
  rw [← PMF.toOuterMeasure_apply_singleton]
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp [taoGatedOptionKey_eq_some_iff]

theorem taoGatedOptionPMF_finset_union_apply_some
    {ι α β : Type*} [DecidableEq ι]
    (p : PMF α) (I : Finset ι) (G : ι → α → Prop) (f : α → β)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ a, G i a → G j a → False)
    (y : β) :
    taoGatedOptionPMF p (fun a => ∃ i ∈ I, G i a) f (some y) =
      ∑ i ∈ I, taoGatedOptionPMF p (G i) f (some y) := by
  classical
  let F : ι → Set α := fun i => {a | G i a ∧ f a = y}
  have hpair : Set.PairwiseDisjoint (I : Set ι) F := by
    intro i hi j hj hij
    change Disjoint (F i) (F j)
    rw [Set.disjoint_left]
    intro a hai haj
    exact hdisjoint i hi j hj hij a hai.1 haj.1
  have hunion :
      {a | (∃ i ∈ I, G i a) ∧ f a = y} = ⋃ i ∈ I, F i := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F]
    aesop
  have houter :
      p.toOuterMeasure (⋃ i ∈ I, F i) =
        ∑ i ∈ I, p.toOuterMeasure (F i) :=
    taoPMFToOuterMeasure_biUnion_finset_eq_sum p I F hpair
  rw [taoGatedOptionPMF_apply_some_eq_toOuterMeasure]
  simp_rw [taoGatedOptionPMF_apply_some_eq_toOuterMeasure]
  rw [hunion, houter]

theorem taoGatedSubmass_finset_union_eq_sum
    {ι α β : Type*} [DecidableEq ι]
    (p : PMF α) (I : Finset ι) (G : ι → α → Prop) (f : α → β)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ a, G i a → G j a → False)
    (y : β) :
    taoGatedSubmass p (fun a => ∃ i ∈ I, G i a) f y =
      ∑ i ∈ I, taoGatedSubmass p (G i) f y := by
  unfold taoGatedSubmass
  rw [taoGatedOptionPMF_finset_union_apply_some p I G f hdisjoint y]
  rw [ENNReal.toReal_sum]
  intro i hi
  exact (taoGatedOptionPMF p (G i) f).apply_ne_top (some y)

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.GatedSubmassComplement
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoGatedRejectedMass
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β) : ℝ :=
  (taoGatedOptionPMF p G f none).toReal

theorem taoGatedOptionPMF_apply_none_eq_toOuterMeasure
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β) :
    taoGatedOptionPMF p G f none =
      p.toOuterMeasure {a | ¬ G a} := by
  classical
  unfold taoGatedOptionPMF
  rw [← PMF.toOuterMeasure_apply_singleton]
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp [taoGatedOptionKey]

theorem taoGatedRejectedMass_eq_toOuterMeasure
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β) :
    taoGatedRejectedMass p G f =
      (p.toOuterMeasure {a | ¬ G a}).toReal := by
  unfold taoGatedRejectedMass
  rw [taoGatedOptionPMF_apply_none_eq_toOuterMeasure]

theorem taoGatedRejectedMass_nonneg
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β) :
    0 ≤ taoGatedRejectedMass p G f :=
  ENNReal.toReal_nonneg

theorem taoGatedRejectedMass_mono
    {α β : Type*} (p : PMF α) {E G : α → Prop} (f : α → β)
    (hEG : ∀ a, E a → G a) :
    taoGatedRejectedMass p G f ≤ taoGatedRejectedMass p E f := by
  unfold taoGatedRejectedMass
  apply ENNReal.toReal_mono
    ((taoGatedOptionPMF p E f).apply_ne_top none)
  rw [taoGatedOptionPMF_apply_none_eq_toOuterMeasure]
  rw [taoGatedOptionPMF_apply_none_eq_toOuterMeasure]
  apply p.toOuterMeasure.mono
  intro a ha hEa
  exact ha (hEG a hEa)

theorem taoGatedSubmass_true_eq_map_apply_toReal
    {α β : Type*} (p : PMF α) (f : α → β) (y : β) :
    taoGatedSubmass p (fun _ => True) f y = ((p.map f) y).toReal := by
  unfold taoGatedSubmass
  congr 1
  rw [taoGatedOptionPMF_apply_some_eq_toOuterMeasure]
  rw [← PMF.toOuterMeasure_apply_singleton]
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp

theorem taoGatedSubmass_map_apply_split
    {α β : Type*} (p : PMF α) (G : α → Prop) (f : α → β) (y : β) :
    ((p.map f) y).toReal =
      taoGatedSubmass p G f y +
        taoGatedSubmass p (fun a => ¬ G a) f y := by
  classical
  let H : Bool → α → Prop := fun b a => if b then G a else ¬ G a
  have hdisjoint :
      ∀ i ∈ (Finset.univ : Finset Bool),
        ∀ j ∈ (Finset.univ : Finset Bool), i ≠ j →
          ∀ a, H i a → H j a → False := by
    intro i hi j hj hij a hia hja
    cases i <;> cases j
    · exact hij rfl
    · exact hia hja
    · exact hja hia
    · exact hij rfl
  have hunion :
      (fun a => ∃ i ∈ (Finset.univ : Finset Bool), H i a) =
        fun _ => True := by
    funext a
    apply propext
    constructor
    · intro _ha
      trivial
    · intro _ha
      by_cases hGa : G a
      · exact ⟨true, by simp [H, hGa]⟩
      · exact ⟨false, by simp [H, hGa]⟩
  have hpartition :=
    taoGatedSubmass_finset_union_eq_sum
      p (Finset.univ : Finset Bool) H f hdisjoint y
  rw [hunion, taoGatedSubmass_true_eq_map_apply_toReal] at hpartition
  simpa [H, add_comm] using hpartition

theorem taoGatedSubmass_sum_add_rejected_eq_one
    {α β : Type*} [Fintype β]
    (p : PMF α) (G : α → Prop) (f : α → β) :
    (∑ y, taoGatedSubmass p G f y) + taoGatedRejectedMass p G f = 1 := by
  have hsum := pmf_sum_toReal (taoGatedOptionPMF p G f)
  rw [Fintype.sum_option] at hsum
  simpa [taoGatedSubmass, taoGatedRejectedMass, add_comm] using hsum

theorem taoGatedSubmass_complement_sum_eq_rejectedMass
    {α β : Type*} [Fintype β]
    (p : PMF α) (G : α → Prop) (f : α → β) :
    (∑ y, taoGatedSubmass p (fun a => ¬ G a) f y) =
      taoGatedRejectedMass p G f := by
  have hmap : (∑ y, ((p.map f) y).toReal) = 1 := pmf_sum_toReal (p.map f)
  have hsplit :
      (∑ y, ((p.map f) y).toReal) =
        (∑ y, taoGatedSubmass p G f y) +
          ∑ y, taoGatedSubmass p (fun a => ¬ G a) f y := by
    calc
      (∑ y, ((p.map f) y).toReal) =
          ∑ y, (taoGatedSubmass p G f y +
            taoGatedSubmass p (fun a => ¬ G a) f y) := by
              apply Finset.sum_congr rfl
              intro y hy
              exact taoGatedSubmass_map_apply_split p G f y
      _ = (∑ y, taoGatedSubmass p G f y) +
          ∑ y, taoGatedSubmass p (fun a => ¬ G a) f y := by
            rw [Finset.sum_add_distrib]
  have htotal := taoGatedSubmass_sum_add_rejected_eq_one p G f
  linarith

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.OscillationAlgebra
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def zmodPowFiberAverage (m n : ℕ)
    (c : ZMod (3 ^ n) → ℝ) (y : ZMod (3 ^ n)) : ℝ :=
  zmodPowFiberAverageScale m n * zmodPowFiberSum m n c y

theorem zmodPowFiberSum_add (m n : ℕ)
    (c d : ZMod (3 ^ n) → ℝ) (y : ZMod (3 ^ n)) :
    zmodPowFiberSum m n (fun x => c x + d x) y =
      zmodPowFiberSum m n c y + zmodPowFiberSum m n d y := by
  classical
  unfold zmodPowFiberSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxy : zmodSameResidueModPow m n x y <;> simp [hxy]

theorem zmodPowFiberSum_sum
    {ι : Type*} [Fintype ι] (m n : ℕ)
    (c : ι → ZMod (3 ^ n) → ℝ) (y : ZMod (3 ^ n)) :
    zmodPowFiberSum m n (fun x => ∑ i, c i x) y =
      ∑ i, zmodPowFiberSum m n (c i) y := by
  classical
  unfold zmodPowFiberSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxy : zmodSameResidueModPow m n x y <;> simp [hxy]

theorem zmodPowFiberAverage_sum_abs_le
    {m n : ℕ} (hmn : m ≤ n) (c : ZMod (3 ^ n) → ℝ) :
    (∑ y : ZMod (3 ^ n), |zmodPowFiberAverage m n c y|) ≤
      ∑ y : ZMod (3 ^ n), |c y| := by
  classical
  let K := (taoZModThreeProjection hmn).toAddMonoidHom.ker
  have hscale : 0 ≤ zmodPowFiberAverageScale m n := by
    unfold zmodPowFiberAverageScale
    positivity
  have hcard : Fintype.card K = 3 ^ (n - m) := by
    rw [← Nat.card_eq_fintype_card]
    exact zmodPowProjectionKer_card hmn
  have hcancel :
      zmodPowFiberAverageScale m n * (Fintype.card K : ℝ) = 1 := by
    rw [hcard]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      zmodPowFiberAverageScale_mul_card hmn
  simp_rw [zmodPowFiberAverage, zmodPowFiberSum_eq_sum_projection_ker hmn]
  calc
    (∑ y : ZMod (3 ^ n),
        |zmodPowFiberAverageScale m n *
          ∑ h : K, c (y + h.1)|) ≤
      ∑ y : ZMod (3 ^ n),
        zmodPowFiberAverageScale m n *
          ∑ h : K, |c (y + h.1)| := by
            apply Finset.sum_le_sum
            intro y hy
            rw [abs_mul, abs_of_nonneg hscale]
            exact mul_le_mul_of_nonneg_left
              (Finset.abs_sum_le_sum_abs _ _) hscale
    _ = zmodPowFiberAverageScale m n *
        ∑ y : ZMod (3 ^ n), ∑ h : K, |c (y + h.1)| := by
          rw [Finset.mul_sum]
    _ = zmodPowFiberAverageScale m n *
        ∑ h : K, ∑ y : ZMod (3 ^ n), |c (y + h.1)| := by
          rw [Finset.sum_comm]
    _ = zmodPowFiberAverageScale m n *
        ∑ h : K, ∑ y : ZMod (3 ^ n), |c y| := by
          congr 1
          apply Finset.sum_congr rfl
          intro h hh
          apply Fintype.sum_equiv (Equiv.addRight h.1)
          intro y
          simp
    _ = zmodPowFiberAverageScale m n *
        (Fintype.card K : ℝ) * ∑ y : ZMod (3 ^ n), |c y| := by
          simp
          ring
    _ = ∑ y : ZMod (3 ^ n), |c y| := by
          rw [hcancel, one_mul]

theorem taoZModPowOscillation_add_le
    (m n : ℕ) (c d : ZMod (3 ^ n) → ℝ) :
    taoZModPowOscillation m n (fun y => c y + d y) ≤
      taoZModPowOscillation m n c + taoZModPowOscillation m n d := by
  classical
  unfold taoZModPowOscillation
  calc
    (∑ y : ZMod (3 ^ n),
        |c y + d y - zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n (fun x => c x + d x) y|) =
      ∑ y : ZMod (3 ^ n),
        |(c y - zmodPowFiberAverageScale m n * zmodPowFiberSum m n c y) +
          (d y - zmodPowFiberAverageScale m n * zmodPowFiberSum m n d y)| := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [zmodPowFiberSum_add]
            ring
    _ ≤ ∑ y : ZMod (3 ^ n),
        (|c y - zmodPowFiberAverageScale m n * zmodPowFiberSum m n c y| +
          |d y - zmodPowFiberAverageScale m n * zmodPowFiberSum m n d y|) := by
            apply Finset.sum_le_sum
            intro y hy
            exact abs_add_le _ _
    _ = (∑ y : ZMod (3 ^ n),
          |c y - zmodPowFiberAverageScale m n * zmodPowFiberSum m n c y|) +
        ∑ y : ZMod (3 ^ n),
          |d y - zmodPowFiberAverageScale m n * zmodPowFiberSum m n d y| := by
            rw [Finset.sum_add_distrib]

theorem taoZModPowOscillation_sum_le_sum
    {ι : Type*} [Fintype ι] (m n : ℕ)
    (c : ι → ZMod (3 ^ n) → ℝ) :
    taoZModPowOscillation m n (fun y => ∑ i, c i y) ≤
      ∑ i, taoZModPowOscillation m n (c i) := by
  classical
  unfold taoZModPowOscillation
  calc
    (∑ y : ZMod (3 ^ n),
        |(∑ i, c i y) - zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n (fun x => ∑ i, c i x) y|) =
      ∑ y : ZMod (3 ^ n),
        |∑ i, (c i y - zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n (c i) y)| := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [zmodPowFiberSum_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
    _ ≤ ∑ y : ZMod (3 ^ n),
        ∑ i, |c i y - zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n (c i) y| := by
            apply Finset.sum_le_sum
            intro y hy
            exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ y : ZMod (3 ^ n),
        |c i y - zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n (c i) y| := by
            rw [Finset.sum_comm]

theorem taoZModPowOscillation_le_two_mul_sum_abs
    {m n : ℕ} (hmn : m ≤ n) (c : ZMod (3 ^ n) → ℝ) :
    taoZModPowOscillation m n c ≤ 2 * ∑ y, |c y| := by
  classical
  unfold taoZModPowOscillation
  calc
    (∑ y : ZMod (3 ^ n),
        |c y - zmodPowFiberAverage m n c y|) ≤
      ∑ y : ZMod (3 ^ n), (|c y| + |zmodPowFiberAverage m n c y|) := by
        apply Finset.sum_le_sum
        intro y hy
        exact abs_sub _ _
    _ = (∑ y : ZMod (3 ^ n), |c y|) +
        ∑ y : ZMod (3 ^ n), |zmodPowFiberAverage m n c y| := by
          rw [Finset.sum_add_distrib]
    _ ≤ (∑ y : ZMod (3 ^ n), |c y|) +
        ∑ y : ZMod (3 ^ n), |c y| := by
          exact add_le_add (le_refl _) (zmodPowFiberAverage_sum_abs_le hmn c)
    _ = 2 * ∑ y : ZMod (3 ^ n), |c y| := by ring

theorem taoZModPowOscillation_le_add_two_mul_sum_abs_sub
    {m n : ℕ} (hmn : m ≤ n)
    (c d : ZMod (3 ^ n) → ℝ) :
    taoZModPowOscillation m n c ≤
      taoZModPowOscillation m n d + 2 * ∑ y, |c y - d y| := by
  calc
    taoZModPowOscillation m n c =
        taoZModPowOscillation m n (fun y => d y + (c y - d y)) := by
          congr 1
          funext y
          ring
    _ ≤ taoZModPowOscillation m n d +
        taoZModPowOscillation m n (fun y => c y - d y) :=
      taoZModPowOscillation_add_le m n d (fun y => c y - d y)
    _ ≤ taoZModPowOscillation m n d + 2 * ∑ y, |c y - d y| := by
      exact add_le_add (le_refl _)
        (taoZModPowOscillation_le_two_mul_sum_abs hmn
          (fun y => c y - d y))

theorem taoZModPowOscillation_map_le_gated_add_two_rejected
    {α : Type*} (p : PMF α) (G : α → Prop)
    {m n : ℕ} (hmn : m ≤ n) (f : α → ZMod (3 ^ n)) :
    taoZModPowOscillation m n (fun y => ((p.map f) y).toReal) ≤
      taoZModPowOscillation m n (taoGatedSubmass p G f) +
        2 * taoGatedRejectedMass p G f := by
  have hdiff :
      (∑ y : ZMod (3 ^ n),
          |((p.map f) y).toReal - taoGatedSubmass p G f y|) =
        taoGatedRejectedMass p G f := by
    calc
      (∑ y : ZMod (3 ^ n),
          |((p.map f) y).toReal - taoGatedSubmass p G f y|) =
        ∑ y : ZMod (3 ^ n),
          taoGatedSubmass p (fun a => ¬ G a) f y := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [taoGatedSubmass_map_apply_split]
            rw [add_sub_cancel_left]
            exact abs_of_nonneg
              (taoGatedSubmass_nonneg p (fun a => ¬ G a) f y)
      _ = taoGatedRejectedMass p G f :=
        taoGatedSubmass_complement_sum_eq_rejectedMass p G f
  calc
    taoZModPowOscillation m n (fun y => ((p.map f) y).toReal) ≤
        taoZModPowOscillation m n (taoGatedSubmass p G f) +
          2 * ∑ y, |((p.map f) y).toReal - taoGatedSubmass p G f y| :=
      taoZModPowOscillation_le_add_two_mul_sum_abs_sub hmn _ _
    _ = taoZModPowOscillation m n (taoGatedSubmass p G f) +
        2 * taoGatedRejectedMass p G f := by rw [hdiff]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.Geom2TerminalMoment
section
namespace Erdos1135

namespace Tao

noncomputable section

def geom2PNatListTerminalValue (as : List ℕ+) : ℕ :=
  match as.getLast? with
  | none => 0
  | some a => (a : ℕ)

theorem geom2PNatListTerminalValue_eq_getLast
    {as : List ℕ+} (has : as ≠ []) :
    geom2PNatListTerminalValue as = (as.getLast has : ℕ) := by
  simp [geom2PNatListTerminalValue,
    List.getLast?_eq_getLast_of_ne_nil has]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.RenewalPathBasic
section
namespace Erdos1135

namespace Tao

def taoSection7RenewalPathPoint
    (p : TaoSection7RenewalPoint) : List TaoSection7RenewalPoint → ℕ →
      TaoSection7RenewalPoint
  | _holds, 0 => p
  | [], _n + 1 => p
  | h :: hs, n + 1 => taoSection7RenewalPathPoint (p + h) hs n

@[simp] theorem taoSection7RenewalPathPoint_zero
    (p : TaoSection7RenewalPoint) (holds : List TaoSection7RenewalPoint) :
    taoSection7RenewalPathPoint p holds 0 = p := by
  cases holds <;> rfl

@[simp] theorem taoSection7RenewalPathPoint_nil
    (p : TaoSection7RenewalPoint) (n : ℕ) :
    taoSection7RenewalPathPoint p [] n = p := by
  cases n <;> rfl

@[simp] theorem taoSection7RenewalPathPoint_cons_succ
    (p h : TaoSection7RenewalPoint) (hs : List TaoSection7RenewalPoint)
    (n : ℕ) :
    taoSection7RenewalPathPoint p (h :: hs) (n + 1) =
      taoSection7RenewalPathPoint (p + h) hs n := by
  rfl

theorem taoSection7RenewalPathPoint_drop_add
    (p : TaoSection7RenewalPoint) :
    ∀ (holds : List TaoSection7RenewalPoint) (q n : ℕ),
      taoSection7RenewalPathPoint
          (taoSection7RenewalPathPoint p holds q)
          (holds.drop q) n =
        taoSection7RenewalPathPoint p holds (q + n) := by
  intro holds q
  induction q generalizing p holds with
  | zero =>
      intro n
      simp
  | succ q ih =>
      intro n
      cases holds with
      | nil =>
          simp
      | cons h hs =>
          rw [show q + 1 + n = q + n + 1 by omega]
          simpa [taoSection7RenewalPathPoint] using
            ih (p + h) hs n

theorem taoSection7RenewalPathPoint_drop_candidate_sub
    {p : TaoSection7RenewalPoint}
    {holds : List TaoSection7RenewalPoint} {q candidate : ℕ}
    (hq : q ≤ candidate) :
    taoSection7RenewalPathPoint
        (taoSection7RenewalPathPoint p holds q)
        (holds.drop q) (candidate - q) =
      taoSection7RenewalPathPoint p holds candidate := by
  have h :=
    taoSection7RenewalPathPoint_drop_add p holds q (candidate - q)
  have hsum : q + (candidate - q) = candidate := Nat.add_sub_of_le hq
  simpa [hsum] using h

theorem taoSection7RenewalPathPoint_take_eq_of_le
    (start : TaoSection7RenewalPoint) :
    ∀ (holds : List TaoSection7RenewalPoint) (n m : ℕ),
      n ≤ m →
        taoSection7RenewalPathPoint start (holds.take m) n =
          taoSection7RenewalPathPoint start holds n
  | holds, 0, m, _hm => by simp
  | [], n + 1, m, _hm => by simp
  | h :: hs, n + 1, 0, hm => by omega
  | h :: hs, n + 1, m + 1, hm => by
      have hn : n ≤ m := Nat.succ_le_succ_iff.mp hm
      simpa [taoSection7RenewalPathPoint] using
        taoSection7RenewalPathPoint_take_eq_of_le (start + h) hs n m hn

end Tao

end Erdos1135
end
