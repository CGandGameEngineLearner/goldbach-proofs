import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part013
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Complex.Basic

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.SieveWindowNorm in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveWindowNorm

set_option maxHeartbeats 600000 in
private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hxp : 0 < x + 1 := by positivity
  have he : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos hx hxp)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hxp.le

set_option maxHeartbeats 600000 in
private theorem reciprocal_tail (z k : ℕ) (hz : 0 < z) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((z : ℝ) + i + 1) ^ 2) ≤
      1 / (z : ℝ) - 1 / ((z : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hPos : 0 < (z : ℝ) + k := by
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hz) (Nat.cast_nonneg _)
    linarith only [ih, reciprocal_step hPos]

set_option maxHeartbeats 600000 in
theorem bound (T : Finset ℕ) (w : ℕ → ℝ) (Y : ℕ) (hY : 0 < Y) (L : ℝ)
    (h : ∀ a ∈ T, w a ≠ 0 → Y < a ∧ |w a| ≤ L / (a : ℝ)) :
    (∑ a ∈ T, (w a)^2) ≤ L^2 / (Y : ℝ) := by
  let U := T.filter fun a => w a ≠ 0
  let k := T.sup id - Y
  let f (i : ℕ) := Y + i + 1
  have hf : Function.Injective f := by
    intro i j he
    change Y + i + 1 = Y + j + 1 at he
    omega
  have hsub : U ⊆ (Finset.range k).image f := by
    intro a ha
    obtain ⟨haT, hn⟩ := Finset.mem_filter.mp ha
    have haY := (h a haT hn).1
    have haMax : a ≤ T.sup id := Finset.le_sup (f := id) haT
    refine Finset.mem_image.mpr ⟨a - Y - 1, Finset.mem_range.mpr ?_, ?_⟩
    · dsimp [k]
      omega
    · dsimp [f]
      omega
  calc
    _ = ∑ a ∈ U, (w a)^2 := by
      dsimp only [U]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hw : w a = 0 <;> simp [hw]
    _ ≤ ∑ a ∈ U, L^2 * (1 / (a : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨haT, hn⟩ := Finset.mem_filter.mp ha
      have hh := pow_le_pow_left₀ (abs_nonneg (w a)) (h a haT hn).2 2
      rw [sq_abs, div_pow] at hh
      simpa only [mul_one_div] using hh
    _ ≤ ∑ a ∈ (Finset.range k).image f, L^2 * (1 / (a : ℝ)^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = L^2 * ∑ i ∈ Finset.range k, 1 / ((Y : ℝ) + i + 1)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ he => hf he), Finset.mul_sum]
      simp only [f, Nat.cast_add, Nat.cast_one]
    _ ≤ L^2 * (1 / (Y : ℝ)) := by
      have ht := (reciprocal_tail Y k hY).trans
        (sub_le_self _ (by positivity : 0 ≤ (1 : ℝ) / ((Y : ℝ) + k)))
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := mul_one_div _ _

end BPSW.SieveWindowNorm
end

/- Adapted from BPSW.SieveWindow in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveSpectral BPSW.SieveAverage BPSW.SievePrimitive BPSW.SieveHigh
open BPSW.MasterCrt

namespace BPSW.SieveWindow

set_option maxHeartbeats 600000 in
noncomputable def bad (T : Finset ℕ) (w : ℕ → ℝ) (D F N : ℕ) (e : ℝ) :=
  (Finset.Ioc F N).filter fun n => feasible D n ∧
    ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ e < ‖SievePrimitive.sum T w ⟨n,χ⟩‖

variable {T S : Finset ℕ} {w : ℕ → ℝ} {D F N x Y Q R : ℕ} {L e : ℝ}

set_option maxHeartbeats 600000 in
theorem feasible_bad {n : ℕ} (h : n ∈ bad T w D F N e) : feasible D n :=
  (Finset.mem_filter.mp h).2.1

set_option maxHeartbeats 600000 in
noncomputable def cap (D Z Y x j R : ℕ) (L e : ℝ) :=
  ((L^2 / (Y:ℝ))^j * j.factorial * (3*(x:ℝ)^j) / (e^j)^2) *
    (((D:ℝ)/R)^(1/8:ℝ) * Z)

set_option maxHeartbeats 600000 in
theorem slice (hp : Primes T) (hx : ∀ a ∈ T, a ≤ x) (hX : 0 < x)
    (hY : 0 < Y) (hw : ∀ a ∈ T, w a ≠ 0 → Y < a ∧ |w a| ≤ L/(a:ℝ))
    (he : 0 < e) (j Z : ℕ) (hj : Q^3 ≤ x^j)
    (hb : S ⊆ bad T w D F N e) (hr : 0 < R)
    (hs : ∀ n ∈ S, R ≤ n ∧ n ≤ Q) :
    budget D S id (fun _ => (Z : ℝ)) ≤ cap D Z Y x j R L e := by
  have hh := band hp hx hX (S := S)
    (fun n hn => ⟨(feasible_bad (hb hn)).1,(hs n hn).2⟩) he
    (w := w) (fun _ hn => (Finset.mem_filter.mp (hb hn)).2.2) j hj
  have hn := SieveWindowNorm.bound T w Y hY L hw
  have hc : (S.card:ℝ) ≤ (L^2 / (Y:ℝ))^j * j.factorial * (3*(x:ℝ)^j) / (e^j)^2 := by
    refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => sq_nonneg _) hn j)
        (by positivity)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ ((D:ℝ)/R)^(1/8:ℝ) * Z))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun n hn' => ?_
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    (Nat.cast_nonneg Z)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hr)
    (Nat.cast_le.mpr (hs n hn').1)

end BPSW.SieveWindow
end

/- Adapted from BPSW.SieveBands in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveSpectral BPSW.SieveAverage BPSW.SievePrimitive BPSW.SieveWindow
open BPSW.MasterCrt

namespace BPSW.SieveBands

set_option maxHeartbeats 600000 in
theorem bad_iff {n D F N : ℕ} {e : ℝ} {w : ℕ → ℝ} {T : Finset ℕ} :
    n ∈ bad T w D F N e ↔ (F < n ∧ n ≤ N) ∧ feasible D n ∧
      ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ e < ‖SievePrimitive.sum T w ⟨n,χ⟩‖ := by
  simp only [bad,Finset.mem_filter,Finset.mem_Ioc]

set_option maxHeartbeats 600000 in
structure Cover (x F N : ℕ) where
  J : Finset ℕ
  R : ℕ → ℕ
  Q : ℕ → ℕ
  pos : ∀ j ∈ J, 0 < R j
  size : ∀ j ∈ J, Q j ^ 3 ≤ x^j
  covers : ∀ n : ℕ, F < n → n ≤ N → ∃ j ∈ J, R j ≤ n ∧ n ≤ Q j

variable {T : Finset ℕ} {w : ℕ → ℝ} {D F N x Y : ℕ} {L e : ℝ}

set_option maxHeartbeats 600000 in
noncomputable def high (s : Cover x F N) (D Z Y : ℕ) (L e : ℝ) :=
  ∑ j ∈ s.J, cap D Z Y x j (s.R j) L e

set_option maxHeartbeats 600000 in
theorem upper (s : Cover x F N) (hp : Primes T) (hx : ∀ a ∈ T, a ≤ x) (hX : 0 < x)
    (hY : 0 < Y) (hw : ∀ a ∈ T, w a ≠ 0 → Y < a ∧ |w a| ≤ L/(a:ℝ))
    (he : 0 < e) (D Z : ℕ) :
    budget D (bad T w D F N e) id (fun _ => (Z : ℝ)) ≤ high s D Z Y L e := by
  let B := bad T w D F N e
  let f (n : ℕ) := ((D:ℝ)/n)^(1/8:ℝ) * Z
  let test (j n : ℕ) := s.R j ≤ n ∧ n ≤ s.Q j
  calc
    _ ≤ ∑ n ∈ B, ∑ j ∈ s.J, if test j n then f n else 0 := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := (bad_iff.mp hn).1
      obtain ⟨j,hj,hh⟩ := s.covers n hl hu
      have hn' (k) (_ : k ∈ s.J) : 0 ≤ if test k n then f n else 0 := by
        unfold f
        split <;> positivity
      have h := Finset.single_le_sum hn' hj
      rw [if_pos (show test j n from hh)] at h
      exact h
    _ ≤ high s D Z Y L e := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Finset.sum_filter]
      exact slice hp hx hX hY hw he j Z (s.size j hj) (Finset.filter_subset _ _)
        (s.pos j hj) (fun _ hn => (Finset.mem_filter.mp hn).2)

set_option maxHeartbeats 600000 in
noncomputable def packets (D F : ℕ) (except : Packet → Prop) : Finset Packet :=
  ((Finset.Ioc 1 F).sigma fun n => (Finset.univ : Finset (DirichletCharacter ℂ n))).filter
    fun i => feasible D i.1 ∧ i.2.IsPrimitive ∧ ¬except i

set_option maxHeartbeats 600000 in
theorem mem {i : Packet} {except : Packet → Prop} :
    i ∈ packets D F except ↔
      (1 < i.1 ∧ i.1 ≤ F) ∧ feasible D i.1 ∧ i.2.IsPrimitive ∧ ¬except i := by
  simp [packets]

set_option maxHeartbeats 600000 in
noncomputable def value (T : Finset ℕ) (w : ℕ → ℝ) (i : Packet) :=
  ‖SievePrimitive.sum T w i‖

set_option maxHeartbeats 600000 in
theorem raw (T : Finset ℕ) (w : ℕ → ℝ) (D F N : ℕ) (he : 0 ≤ e)
    (except : Packet → Prop) :
    RawBound T w D N (packets D F except) (value T w) (bad T w D F N e) e except := by
  intro i hi hf hn hp hex hb
  by_cases h : i.fst ≤ F
  · rw [SieveBound.charge,if_pos (mem.mpr ⟨⟨hi,h⟩,hf,hp,hex⟩)]
    exact le_add_of_nonneg_right he
  rw [SieveBound.charge,if_neg (fun hm => h (mem.mp hm).1.2),zero_add]
  exact le_of_not_gt fun hh => hb (bad_iff.mpr
    ⟨⟨lt_of_not_ge h,hn⟩,hf,i.snd,hp,hh⟩)

end BPSW.SieveBands
end

/- Adapted from BPSW.BoxSplit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError BPSW.BoxPrice BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.BoxSplit

set_option maxHeartbeats 650000 in
noncomputable abbrev allPackets (Q : ℕ) := packets Q Q (fun _ => False)

set_option maxHeartbeats 650000 in
noncomputable def norm (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) (i : Packet) :=
  ‖SievePrimitive.sum (F.filter fun u => u.Coprime d) w i‖

set_option maxHeartbeats 650000 in
noncomputable def error (F : Finset ℕ) (w : ℕ → ℝ) (Q d : ℕ) :=
  (∑ i ∈ allPackets Q with i.1 ∣ d, norm F w d i) / (d.totient:ℝ)

variable {S V : Finset ℕ} {Q d f : ℕ}

set_option maxHeartbeats 650000 in
theorem nonneg (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) (i : Packet) :
    0 ≤ norm F w d i := norm_nonneg _

set_option maxHeartbeats 650000 in
theorem control (F : Finset ℕ) (w : ℕ → ℝ) (hp : Primes S) (hs : ∀ q ∈ S, 5 ≤ q)
    (Q : ℕ) : Control F w S Q (error F w Q) := by
  refine ⟨hp,hs,fun V _ => div_nonneg
    (Finset.sum_nonneg fun i _ => nonneg F w _ i) (Nat.cast_nonneg _),?_⟩
  intro V hv
  obtain ⟨hi,hq⟩ := mem_box.mp hv
  have hd : 0 < modulus V := Finset.prod_pos fun q h => (hp q (hi h)).pos
  refine ScoreFourier.dist F w hd ((allPackets Q).filter fun i => i.1 ∣ modulus V) ?_
  intro i hl hm hu
  have ha := (Nat.le_of_dvd hd hm).trans hq
  have hr : 0 < modulus (SieveRadical.required Q i.1) :=
    Finset.prod_pos fun p h => (SieveRadical.prime Q i.1 p h).pos
  exact Finset.mem_filter.mpr ⟨SieveBands.mem.mpr ⟨⟨hl,ha⟩,
    ⟨by omega,ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hr 2))⟩,hu,id⟩,hm⟩

set_option maxHeartbeats 650000 in
theorem split (hp : Primes V) (hf : f ∣ modulus V) :
    f.primeFactors ⊆ V ∧ modulus V / f = modulus (V \ f.primeFactors) ∧
    (2:ℝ)^V.card / (modulus V).totient ≤ fee 4 (V \ f.primeFactors) * (C / Real.sqrt f) := by
  let A := f.primeFactors
  have hh := MasterLaw.squarefree hp
  have hA : A ⊆ V := by
    simpa only [show (modulus V).primeFactors = V from Nat.primeFactors_prod hp] using
      Nat.primeFactors_mono hf hh.ne_zero
  have he : modulus A = f := Nat.prod_primeFactors_of_squarefree (hh.squarefree_of_dvd hf)
  have hd : modulus (V \ A) * f = modulus V := by
    rw [← he]
    exact Finset.prod_sdiff hA
  have hpos : 0 < f := Nat.pos_of_dvd_of_pos hf
    (Finset.prod_pos fun p h => (hp p h).pos)
  refine ⟨hA,?_,(weight hp).trans ?_⟩
  · rw [← hd,Nat.mul_div_cancel _ hpos]
  have hg : fee 4 (V \ A) * fee 4 A = fee 4 V := Finset.prod_sdiff hA
  have hu := root (V := A) (fun p h => hp p (hA h))
  rw [he] at hu
  rw [← hg]
  exact mul_le_mul_of_nonneg_left hu (pos _ _)

set_option maxHeartbeats 650000 in
theorem column (F : Finset ℕ) (w : ℕ → ℝ) (Q : ℕ) (hp : Primes S) (i : Packet) :
    (∑ V ∈ boxes S Q with i.1 ∣ modulus V,
      (2:ℝ)^V.card / (modulus V).totient * norm F w (modulus V) i) ≤
    ∑ U ∈ S.powerset, fee 4 U * (C / Real.sqrt i.1 * norm F w (modulus U) i) := by
  let P := (boxes S Q).filter fun V => i.1 ∣ modulus V
  let g (V : Finset ℕ) := V \ i.1.primeFactors
  have hh (V) (hv : V ∈ P) := split (V := V)
    (fun p h => hp p ((mem_box.mp (Finset.mem_filter.mp hv).1).1 h)) (Finset.mem_filter.mp hv).2
  have hi : P.image g ⊆ S.powerset := by
    intro U hU
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset.trans
      (mem_box.mp (Finset.mem_filter.mp hv).1).1)
  have hj : Set.InjOn g (P : Set (Finset ℕ)) := by
    intro V hv W hw he
    have hu := congrArg (fun A => A ∪ i.1.primeFactors) he
    dsimp [g] at hu
    rwa [Finset.sdiff_union_of_subset (hh _ hv).1,
      Finset.sdiff_union_of_subset (hh _ hw).1] at hu
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hi (fun V _ _ =>
    mul_nonneg (pos _ _) (mul_nonneg (by unfold C; positivity) (nonneg _ _ _ _))))
  rw [Finset.sum_image hj]
  refine Finset.sum_le_sum fun V hv => ?_
  obtain ⟨_,he,hu⟩ := hh V hv
  refine (mul_le_mul_of_nonneg_right hu (nonneg _ _ _ _)).trans_eq ?_
  rw [mul_assoc,norm,ScoreFourier.reduce F w i (Finset.mem_filter.mp hv).2,he]
  rfl

set_option maxHeartbeats 650000 in
theorem bound (F : Finset ℕ) (w : ℕ → ℝ) (Q : ℕ) (hp : Primes S) :
    budget S Q (error F w Q) ≤
      ∑ U ∈ S.powerset, fee 4 U *
        ∑ i ∈ allPackets Q, C / Real.sqrt i.1 * norm F w (modulus U) i := by
  have he (V : Finset ℕ) :
      (2:ℝ)^V.card * error F w Q (modulus V) =
        ∑ i ∈ allPackets Q, if i.1 ∣ modulus V then
          (2:ℝ)^V.card / (modulus V).totient * norm F w (modulus V) i else 0 := by
    rw [← Finset.sum_filter,error,Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [budget,he,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := S.powerset)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter]
  exact column F w Q hp i

end BPSW.BoxSplit
end

/- Adapted from BPSW.SieveSmall in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveSpectral BPSW.SieveAverage BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.SieveSmall

variable {T : Finset ℕ} {w : ℕ → ℝ} {D F R : ℕ} {except : Packet → Prop}

set_option maxHeartbeats 600000 in
theorem count (R D : ℕ) (except : Packet → Prop) :
    (packets D R except).card ≤ R^2 := by
  let A := Finset.Ioc 1 R
  let f (n : ℕ) := (Finset.univ : Finset (DirichletCharacter ℂ n))
  have hh (n) (hn : n ∈ A) : (f n).card ≤ R := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    letI : NeZero n := ⟨by omega⟩
    let g (χ : DirichletCharacter ℂ n) : AddChar (Additive (ZMod n)ˣ) ℂ := {
      toFun := fun x => χ x.toMul
      map_zero_eq_one' := by change χ (↑(1 : (ZMod n)ˣ)) = 1; simp
      map_add_eq_mul' := fun x y => by
        change χ (↑(x.toMul * y.toMul)) = _
        rw [Units.val_mul,map_mul]
    }
    have hi : Function.Injective g := by
      intro χ ψ h
      rw [MulChar.ext_iff]
      exact fun x => DFunLike.congr_fun h (Additive.ofMul x)
    refine le_trans (Fintype.card_le_of_injective g hi) ?_
    rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : (ZMod n)ˣ ≃ Additive (ZMod n)ˣ).symm,
      ZMod.card_units_eq_totient]
    exact (Nat.totient_le _).trans hu
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_sigma, pow_two]
  exact (Finset.sum_le_sum hh).trans (by
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simp [A,Nat.card_Ioc]))

set_option maxHeartbeats 600000 in
noncomputable def cap (D R : ℕ) (b c a : ℝ) :=
  (R:ℝ)^2 * ((D:ℝ)^(1/8:ℝ) * (a * b)) +
    ((D:ℝ)/R)^(1/8:ℝ) * a * c

set_option maxHeartbeats 600000 in
theorem bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < R)
    (hsmall : ∀ i ∈ packets D R except, value T w i ≤ b)
    (hmean : (∑ i ∈ packets D F except, value T w i) ≤ c) :
    budget D (packets D F except) Sigma.fst (fun i => a * value T w i) ≤ cap D R b c a := by
  let L := (D:ℝ)^(1/8:ℝ) * (a*b)
  let H := ((D:ℝ)/R)^(1/8:ℝ) * a
  let I := packets D F except
  have hh (i : Packet) (hi : i ∈ I) :
      ((D:ℝ)/i.1)^(1/8:ℝ) * (a * value T w i) ≤
        (if i.1 ≤ R then L else 0) + H * value T w i := by
    have hv : 0 ≤ value T w i := norm_nonneg _
    obtain ⟨⟨hl,_⟩,hu⟩ := mem.mp hi
    have hp : (1:ℝ) ≤ i.1 := by exact_mod_cast hl.le
    split
    · next h =>
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by unfold H; positivity) hv)
      exact mul_le_mul (Real.rpow_le_rpow (by positivity)
        (div_le_self (Nat.cast_nonneg _) hp) (by norm_num))
        (mul_le_mul_of_nonneg_left (hsmall i (mem.mpr ⟨⟨hl,h⟩,hu⟩)) ha)
        (mul_nonneg ha hv) (by positivity)
    · next h =>
      rw [zero_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hr)
            (Nat.cast_le.mpr (le_of_not_ge h))) (by norm_num)) ha) hv
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have hs : I.filter (fun i => i.1 ≤ R) ⊆ packets D R except := by
    intro i hi
    obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hi
    exact mem.mpr ⟨⟨(mem.mp hx).1.1,hy⟩,(mem.mp hx).2⟩
  have hc := (Finset.card_le_card hs).trans (count R D except)
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (show 0 ≤ L by unfold L; positivity)) (mul_le_mul_of_nonneg_left hmean
    (show 0 ≤ H by unfold H; positivity))

end BPSW.SieveSmall
end

/- Adapted from BPSW.SievePairs in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators ComplexConjugate Classical
open BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.SievePairs

set_option maxHeartbeats 600000 in
private theorem inv_eq_conj {m : ℕ} (f : DirichletCharacter ℂ m) (x : ZMod m) :
    f⁻¹ x = conj (f x) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · apply Complex.inv_eq_conj
    rw [← hx.unit_spec]
    exact f.unit_norm_eq_one hx.unit
  · rw [f.map_nonunit hx, inv_zero, map_zero]

set_option maxHeartbeats 600000 in
private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

set_option maxHeartbeats 600000 in
private theorem partial_of_nontrivial {m : ℕ} [NeZero m]
    (f : DirichletCharacter ℂ m) (hf : f ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, f (n : ZMod m)‖ ≤ (m : ℝ) := by
  refine PeriodRemainder.partial_le (fun n => f (n : ZMod m)) m (NeZero.pos m) ?_ ?_
    (fun n => f.norm_le_one _) N
  · intro n
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [sum_range_eq_sum_zmod f]
    exact MulChar.sum_eq_zero_of_ne_one hf

set_option maxHeartbeats 600000 in
theorem pair {D F : ℕ} {except : Packet → Prop} {i j : Packet}
    (hi : i ∈ packets D F except) (hj : j ∈ packets D F except)
    (hne : i ≠ j) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, i.2 (n : ZMod i.1) * conj (j.2 (n : ZMod j.1))‖ ≤ (F : ℝ)^2 := by
  rcases i with ⟨m, f⟩
  rcases j with ⟨n, g⟩
  obtain ⟨⟨hm, hmF⟩, _, hf, _⟩ := SieveBands.mem.mp hi
  obtain ⟨⟨hn, hnF⟩, _, hg, _⟩ := SieveBands.mem.mp hj
  change 1 < m at hm
  change 1 < n at hn
  change m ≤ F at hmF
  change n ≤ F at hnF
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  by_cases he : m = n
  · subst n
    have hfg : f ≠ g := fun h => hne (by rw [h])
    have h := partial_of_nontrivial (f * g⁻¹)
      (fun h => hfg (mul_inv_eq_one.mp h)) N
    have hs : (∑ k ∈ Finset.range N, (f * g⁻¹) (k : ZMod m)) =
        ∑ k ∈ Finset.range N, f (k : ZMod m) * conj (g (k : ZMod m)) := by
      exact Finset.sum_congr rfl fun k _ => by rw [MulChar.mul_apply, inv_eq_conj]
    rw [hs] at h
    have hF : (1 : ℝ) ≤ F := by exact_mod_cast (show 1 ≤ F by omega)
    exact h.trans ((Nat.cast_le.mpr hmF).trans (le_self_pow₀ hF (by decide)))
  · refine (PrimitivePair.partial_le f g hf hg he N).trans ?_
    exact_mod_cast (show m * n ≤ F ^ 2 by
      rw [pow_two]
      exact Nat.mul_le_mul hmF hnF)

set_option maxHeartbeats 600000 in
theorem single {D F : ℕ} {except : Packet → Prop} {i : Packet}
    (hi : i ∈ packets D F except) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, i.2 (n : ZMod i.1)‖ ≤ (F : ℝ) := by
  obtain ⟨⟨hm, hmF⟩, _, hp, _⟩ := SieveBands.mem.mp hi
  letI : NeZero i.1 := ⟨by omega⟩
  have hn : i.2 ≠ 1 := by
    intro he
    have h := DirichletCharacter.eq_one_iff_conductor_eq_one.mp he
    exact hm.ne' (hp.symm.trans h)
  exact (partial_of_nontrivial i.2 hn N).trans (Nat.cast_le.mpr hmF)

end BPSW.SievePairs
end

/- Adapted from BPSW.SieveLayer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveLayer

set_option maxHeartbeats 600000 in
theorem bound {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℂ) (g : β → ℝ)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hg : ∀ i ∈ T, 0 ≤ g i ∧ g i ≤ L)
    (h : ∀ t : ℝ, 0 < t → (∑ a ∈ S, ‖∑ i ∈ T with t ≤ g i, f a i‖) ≤ B) :
    (∑ a ∈ S, ‖∑ i ∈ T, (g i : ℂ) * f a i‖) ≤ L * B := by
  generalize hn : (T.filter fun i => 0 < g i).card = n
  induction n using Nat.strong_induction_on generalizing g L with
  | ind n ih =>
    let U := T.filter fun i => 0 < g i
    by_cases hU : U.Nonempty
    · let V := U.image g
      have hV : V.Nonempty := hU.image g
      let m := V.min' hV
      obtain ⟨i₀, hi₀, hi₀m⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
      change g i₀ = m at hi₀m
      obtain ⟨hi₀T, hi₀pos⟩ := Finset.mem_filter.mp hi₀
      have hm : 0 < m := hi₀m ▸ hi₀pos
      have hmL : m ≤ L := hi₀m ▸ (hg i₀ hi₀T).2
      have hm_le (i : β) (hi : i ∈ T) (hgi : 0 < g i) : m ≤ g i :=
        Finset.min'_le V (g i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩, rfl⟩)
      let g' (i : β) := if 0 < g i then g i - m else 0
      have hg' (i : β) (hi : i ∈ T) : 0 ≤ g' i ∧ g' i ≤ L - m := by
        dsimp only [g']
        split
        · rename_i hgi
          exact ⟨sub_nonneg.mpr (hm_le i hi hgi), sub_le_sub_right (hg i hi).2 m⟩
        · exact ⟨le_rfl, sub_nonneg.mpr hmL⟩
      have hsmall : (T.filter fun i => 0 < g' i).card < n := by
        have hsub : (T.filter fun i => 0 < g' i) ⊆ U.erase i₀ := by
          intro i hi
          obtain ⟨hiT, hgi⟩ := Finset.mem_filter.mp hi
          have hPos : 0 < g i := by
            by_contra hn
            have hz : g' i = 0 := if_neg hn
            exact lt_irrefl 0 (hz ▸ hgi)
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hiT, hPos⟩⟩
          rintro rfl
          have hz : g' i = 0 := by
            dsimp only [g']
            rw [if_pos hPos, hi₀m, sub_self]
          exact lt_irrefl 0 (hz ▸ hgi)
        exact (Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem hi₀).trans_le hn.le)
      have hlevel (t : ℝ) (ht : 0 < t) :
          (T.filter fun i => t ≤ g' i) = T.filter fun i => t + m ≤ g i := by
        ext i
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        dsimp only [g']
        by_cases hgi : 0 < g i
        · rw [if_pos hgi]
          exact le_sub_iff_add_le
        · rw [if_neg hgi]
          exact iff_of_false (not_le_of_gt ht) (by linarith)
      have hrec : (∑ a ∈ S, ‖∑ i ∈ T, (g' i : ℂ) * f a i‖) ≤ (L - m) * B := by
        apply ih _ hsmall g' (sub_nonneg.mpr hmL) hg' _ rfl
        intro t ht
        rw [hlevel t ht]
        exact h (t + m) (add_pos ht hm)
      have hsum (a : α) : (∑ i ∈ T, (g i : ℂ) * f a i) =
          (m : ℂ) * (∑ i ∈ T with m ≤ g i, f a i) + (∑ i ∈ T, (g' i : ℂ) * f a i) := by
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hgi : 0 < g i
        · have he : (g i : ℂ) = (m : ℂ) + (g' i : ℂ) := by
            rw [← Complex.ofReal_add]
            congr 1
            dsimp only [g']
            rw [if_pos hgi]
            linarith
          rw [if_pos (hm_le i hi hgi), he, add_mul]
        · have hz : g i = 0 := le_antisymm (le_of_not_gt hgi) (hg i hi).1
          have hh : ¬m ≤ g i := by linarith
          rw [if_neg hh]
          simp [g', hz]
      calc
        _ ≤ ∑ a ∈ S, (m * ‖∑ i ∈ T with m ≤ g i, f a i‖ + ‖∑ i ∈ T, (g' i : ℂ) * f a i‖) := by
          apply Finset.sum_le_sum
          intro a _
          rw [hsum]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
        _ = m * (∑ a ∈ S, ‖∑ i ∈ T with m ≤ g i, f a i‖) +
            (∑ a ∈ S, ‖∑ i ∈ T, (g' i : ℂ) * f a i‖) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ m * B + (L - m) * B := add_le_add (mul_le_mul_of_nonneg_left (h m hm) hm.le) hrec
        _ = L * B := by rw [← add_mul, show m + (L - m) = L by linarith]
    · have hzero (i : β) (hi : i ∈ T) : g i = 0 := by
        apply le_antisymm _ (hg i hi).1
        exact le_of_not_gt fun hgi => hU ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
      have hs (a : α) : (∑ i ∈ T, (g i : ℂ) * f a i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, Complex.ofReal_zero, zero_mul]
      simp only [hs, norm_zero, Finset.sum_const_zero]
      exact mul_nonneg hL hB

end BPSW.SieveLayer
end

/- Adapted from BPSW.SieveInterval in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveInterval

variable {α : Type*} {U Y : ℕ} {B L : ℝ}

def Peak (U Y : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ a b c, U < a → a ≤ b → b ≤ c → c ≤ Y → min (g a) (g c) ≤ g b

theorem mean (S : Finset α) (f : α → ℕ → ℂ) (g : ℕ → ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : ∀ i ∈ Finset.Ioc U Y, 0 ≤ g i ∧ g i ≤ L) (hp : Peak U Y g)
    (h : ∀ a b, U ≤ a → a < b → b ≤ Y →
      (∑ j ∈ S, ‖∑ i ∈ Finset.Ioc a b, f j i‖) ≤ B) :
    (∑ j ∈ S, ‖∑ i ∈ Finset.Ioc U Y, (g i : ℂ) * f j i‖) ≤ L*B := by
  refine SieveLayer.bound S _ f g hB hL hg ?_
  intro t _
  let M := (Finset.Ioc U Y).filter fun i => t ≤ g i
  change (∑ j ∈ S, ‖∑ i ∈ M, f j i‖) ≤ B
  by_cases hm : M.Nonempty
  · let a := M.min' hm
    let b := M.max' hm
    obtain ⟨hl,ha⟩ := Finset.mem_filter.mp (show a ∈ M from M.min'_mem hm)
    obtain ⟨hu,hb⟩ := Finset.mem_filter.mp (show b ∈ M from M.max'_mem hm)
    have h1 := (Finset.mem_Ioc.mp hl).1
    have h2 := (Finset.mem_Ioc.mp hu).2
    have hab : a ≤ b := M.min'_le b (M.max'_mem hm)
    have he : M = Finset.Ioc (a-1) b := by
      ext i
      rw [Finset.mem_Ioc]
      constructor
      · intro hi
        have hia : a ≤ i := M.min'_le _ hi
        exact ⟨by omega,M.le_max' _ hi⟩
      · rintro ⟨hia,hib⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hib.trans h2⟩,
          (le_min ha hb).trans (hp a i b h1 (by omega) hib h2)⟩
    rw [he]
    exact h _ _ (by omega) (by omega) h2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hm]
    simpa using hB

theorem single (f : ℕ → ℂ) (g : ℕ → ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : ∀ i ∈ Finset.Ioc U Y, 0 ≤ g i ∧ g i ≤ L) (hp : Peak U Y g)
    (h : ∀ a b, U ≤ a → a < b → b ≤ Y → ‖∑ i ∈ Finset.Ioc a b, f i‖ ≤ B) :
    ‖∑ i ∈ Finset.Ioc U Y, (g i : ℂ) * f i‖ ≤ L*B := by
  simpa using mean ({()} : Finset Unit) (fun _ => f) g hB hL hg hp
    (fun a b ha hab hb => by simpa using h a b ha hab hb)

theorem shift (f : ℕ → ℂ) (h : ∀ N, ‖∑ i ∈ Finset.range N, f i‖ ≤ B)
    {a b : ℕ} (hab : a ≤ b) : ‖∑ i ∈ Finset.Ioc a b, f i‖ ≤ 2*B := by
  have he : Finset.Ioc a b = Finset.Ico (a+1) (b+1) := by
    ext i
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  rw [he, Finset.sum_Ico_eq_sub f (Nat.succ_le_succ hab), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))

theorem reciprocal (f : ℕ → ℂ) (h : ∀ N, ‖∑ i ∈ Finset.range N, f i‖ ≤ B)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : ∀ i ∈ Finset.Ioc U Y, (i:ℝ)⁻¹ ≤ L) :
    ‖∑ i ∈ Finset.Ioc U Y, (↑((i:ℝ)⁻¹) : ℂ) * f i‖ ≤ L*(2*B) := by
  refine single f (fun i => (i:ℝ)⁻¹) (by positivity) hL
    (fun i hi => ⟨by positivity, hg i hi⟩) ?_ (fun _ _ _ hab _ => shift f h hab.le)
  intro a b c ha hab hbc _
  refine (min_le_right _ _).trans ?_
  simp only [← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < b by omega))
    (Nat.cast_le.mpr hbc)

end BPSW.SieveInterval
end

/- Adapted from BPSW.BoxSmall in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError BPSW.BoxPrice BPSW.SievePrimitive BPSW.SieveBands
open BPSW.BoxSplit BPSW.BoxWeight

namespace BPSW.BoxSmall

variable {V A : Finset ℕ} {i : Packet} {Q x d k : ℕ}

set_option maxHeartbeats 650000 in
noncomputable def piece (i : Packet) (V : Finset ℕ) (u : ℕ) :=
  if u.Coprime (modulus V) then i.2 (u : ZMod i.1) else 0

set_option maxHeartbeats 650000 in
theorem mul (i : Packet) (V : Finset ℕ) (d v : ℕ) :
    piece i V (d*v) = piece i V d * piece i V v := by
  simp only [piece,Nat.coprime_mul_iff_left,Nat.cast_mul,map_mul]
  split_ifs <;> first | rfl | simp_all

set_option maxHeartbeats 650000 in
theorem piece_le (i : Packet) (V : Finset ℕ) (u : ℕ) :
    ‖piece i V u‖ ≤ 1 := by
  rw [piece]
  split
  · exact i.2.norm_le_one _
  simp

set_option maxHeartbeats 650000 in
theorem periodic (hi : i ∈ allPackets Q) (hp : Primes V) (x : ℕ) :
    ‖∑ u ∈ Finset.Icc 1 x, piece i V u‖ ≤ (2:ℝ)^V.card * (2*i.1) := by
  induction V using Finset.induction_on generalizing x with
  | empty =>
    obtain ⟨⟨hl,_⟩,hh⟩ := SieveBands.mem.mp hi
    have hu : i ∈ packets Q i.1 (fun _ => False) :=
      SieveBands.mem.mpr ⟨⟨hl,le_rfl⟩,hh⟩
    have he : Finset.Icc 1 x = Finset.Ioc 0 x := by ext; rw [Finset.mem_Icc,Finset.mem_Ioc]; omega
    simpa [piece,modulus,he] using SieveInterval.shift (fun n => i.2 (n : ZMod i.1))
      (SievePairs.single hu) (Nat.zero_le x)
  | @insert p V hn ih =>
    have hv : Primes V := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have h := hp p (Finset.mem_insert_self _ _)
    have ha (u : ℕ) : piece i (insert p V) u =
        piece i V u - (if p ∣ u then piece i V u else 0) := by
      have hm : modulus (insert p V) = p * modulus V := Finset.prod_insert hn
      simp only [piece,hm,Nat.coprime_mul_iff_right,
        show u.Coprime p ↔ ¬p ∣ u from Nat.coprime_comm.trans h.coprime_iff_not_dvd]
      by_cases hh : p ∣ u <;> simp [hh]
    simp_rw [ha]
    rw [Finset.sum_sub_distrib,← Finset.sum_filter,BoxBulk.multiples h.pos]
    simp_rw [mul i V p]
    rw [← Finset.mul_sum,Finset.card_insert_of_notMem hn,pow_succ',mul_assoc,two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (ih hv x) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (piece_le i V p)).trans (ih hv _)

set_option maxHeartbeats 650000 in
theorem row (hi : i ∈ allPackets Q) (hp : Primes V) (hd : 0 < d) (x : ℕ) :
    ‖∑ u ∈ Finset.Icc 1 x with d ∣ u, piece i V u‖ ≤ (2:ℝ)^V.card * (2*i.1) := by
  rw [BoxBulk.multiples hd]
  simp_rw [mul i V d]
  rw [← Finset.mul_sum,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (piece_le i V d)).trans (periodic hi hp _)

set_option maxHeartbeats 650000 in
theorem identity (i : Packet) (V A : Finset ℕ) (x k : ℕ) :
    SievePrimitive.sum ((Finset.Icc 1 x).filter fun u => u.Coprime (modulus V))
      (BoxWeight.weight A k) i =
        ∑ a : Slots A k, ∑ u ∈ Finset.Icc 1 x with base a ∣ u, piece i V u := by
  simp only [SievePrimitive.sum,Finset.sum_filter,formula,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u.Coprime (modulus V)
  · rw [if_pos hu]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [piece,if_pos hu]
    split <;> simp
  rw [if_neg hu]
  exact (Finset.sum_eq_zero fun _ _ => by rw [piece,if_neg hu]; simp).symm

set_option maxHeartbeats 650000 in
theorem bound (hi : i ∈ allPackets Q) (hp : Primes V) (ha : Primes A)
    {D : ℕ} (hD : ∀ a : Slots A k, base a ≤ D) (x : ℕ) :
    BoxSplit.norm (Finset.Icc 1 x) (BoxWeight.weight A k) (modulus V) i ≤
      (2:ℝ)^V.card * (2*i.1) * (D * mass A k) := by
  rw [BoxSplit.norm,identity,mass,Finset.mul_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hd : 0 < base a := Finset.prod_pos fun j _ => (ha _ (a j).property).pos
  refine (row hi hp hd x).trans (le_mul_of_one_le_right (by positivity) ?_)
  rw [← mul_div_assoc,mul_one,one_le_div (Nat.cast_pos.mpr hd)]
  exact_mod_cast hD a

end BPSW.BoxSmall
end

/- Adapted from BPSW.BoxCharge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError BPSW.BoxPrice BPSW.SievePrimitive BPSW.SieveBands
open BPSW.BoxSplit

namespace BPSW.BoxCharge

variable {Q R : ℕ} {a b : ℝ} {g : Packet → ℝ}

set_option maxHeartbeats 650000 in
theorem count (Q R : ℕ) :
    ((allPackets Q).filter fun i => i.1 ≤ R^2).card ≤ R^4 := by
  refine le_trans (Finset.card_le_card ?_) ((SieveSmall.count (R^2) Q
    (fun _ => False)).trans_eq (by ring))
  intro i hi
  obtain ⟨hi,hR⟩ := Finset.mem_filter.mp hi
  obtain ⟨⟨hl,_⟩,hh⟩ := SieveBands.mem.mp hi
  exact SieveBands.mem.mpr ⟨⟨hl,hR⟩,hh⟩

set_option maxHeartbeats 650000 in
theorem point (hR : 0 < R) (ha : 0 ≤ a) (i : Packet) (hi : i ∈ allPackets Q)
    (hg : 0 ≤ g i) (hs : g i ≤ (i.1:ℝ) * a) :
    C / Real.sqrt i.1 * g i ≤
      (if i.1 ≤ R^2 then C * R * a else 0) + C / (R:ℝ) * g i := by
  have hc : 0 < C := by unfold C; positivity
  have hf : 0 < (i.1:ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one
    (SieveBands.mem.mp hi).1.1)
  have he : 0 < Real.sqrt i.1 := Real.sqrt_pos.mpr hf
  split
  · rename_i h
    have hu : Real.sqrt i.1 ≤ R := (Real.sqrt_le_iff).mpr
      ⟨Nat.cast_nonneg _,by exact_mod_cast h⟩
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) hg)
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    have ht : C / Real.sqrt i.1 * (i.1:ℝ) = C * Real.sqrt i.1 := by
      rw [div_mul_eq_mul_div,div_eq_iff he.ne',mul_assoc,← pow_two,Real.sq_sqrt hf.le]
    rw [← mul_assoc,ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) ha
  rename_i h
  have hl : (R:ℝ) ≤ Real.sqrt i.1 :=
    (Real.le_sqrt (Nat.cast_nonneg _) hf.le).mpr
      (by exact_mod_cast (le_of_not_ge h))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le (by positivity) hl) hg

set_option maxHeartbeats 650000 in
theorem row (hR : 0 < R) (ha : 0 ≤ a)
    (hg : ∀ i ∈ allPackets Q, 0 ≤ g i) (hs : ∀ i ∈ allPackets Q, g i ≤ (i.1:ℝ) * a)
    (hb : (∑ i ∈ allPackets Q, g i) ≤ b) :
    (∑ i ∈ allPackets Q, C / Real.sqrt i.1 * g i) ≤
      C * R^5 * a + C / (R:ℝ) * b := by
  have hc : 0 < C := by unfold C; positivity
  refine (Finset.sum_le_sum (fun i hi => point hR ha i hi (hg _ hi) (hs _ hi))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  have hh : (((allPackets Q).filter fun i => i.1 ≤ R^2).card:ℝ) ≤ (R:ℝ)^4 := by
    exact_mod_cast count Q R
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ C*R*a)).trans_eq (by ring)

variable {S F : Finset ℕ} {w : ℕ → ℝ} {z : ℕ}

set_option maxHeartbeats 650000 in
theorem budget_bound (hp : Primes S) (hz : 1 < z) (hu : ∀ p ∈ S, p ≤ z)
    (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ V, Primes V → ∀ i ∈ allPackets Q,
      BoxSplit.norm F w (modulus V) i ≤ (i.1:ℝ) * (2^V.card * a))
    (hl : ∀ V, Primes V → (∑ i ∈ allPackets Q, BoxSplit.norm F w (modulus V) i) ≤ b) :
    budget S Q (error F w Q) ≤ C*R^5*a*(top z)^8 + C/R*b*(top z)^4 := by
  have hc : 0 < C := by unfold C; positivity
  refine (BoxSplit.bound F w Q hp).trans ?_
  refine le_trans (b := ∑ V ∈ S.powerset, (C*R^5*a * fee 8 V + C/R*b * fee 4 V)) ?_ ?_
  · refine Finset.sum_le_sum fun V hV => ?_
    have hv : Primes V := fun p h => hp p (Finset.mem_powerset.mp hV h)
    have hh := row hR (by positivity) (fun i _ => BoxSplit.nonneg F w (modulus V) i)
      (hs V hv) (hl V hv)
    refine (mul_le_mul_of_nonneg_left hh (pos 4 V)).trans_eq ?_
    rw [← shift]
    ring
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (total hp hz hu 8) (by positivity))
    (mul_le_mul_of_nonneg_left (total hp hz hu 4) (by positivity))

end BPSW.BoxCharge
end

/- Adapted from BPSW.SieveGram in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.SieveGram

variable {α β : Type*}

set_option maxHeartbeats 600000 in
private theorem gram (S : Finset α) (T : Finset β) (f : α → β → ℂ) (w : β → ℝ) (c : α → ℂ) :
    (↑(∑ i ∈ T, w i * ‖∑ a ∈ S, c a * f a i‖ ^ 2) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, c a * conj (c b) * ∑ i ∈ T, (w i : ℂ) * (f a i * conj (f b i)) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {S : Finset α} {T A : Finset β} {f : α → β → ℂ}
  {w : β → ℝ} {D H : ℝ}

set_option maxHeartbeats 600000 in
theorem energy (hw : ∀ i ∈ T, 0 ≤ w i) (hD : 0 ≤ D)
    (hf : ∀ a ∈ S, ∀ i ∈ T, ‖f a i‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ‖∑ i ∈ T, (w i : ℂ) * (f a i * conj (f b i))‖ ≤ D) (c : α → ℂ) :
    (∑ i ∈ T, w i * ‖∑ a ∈ S, c a * f a i‖ ^ 2) ≤
      ((∑ i ∈ T, w i) + S.card * D) * ∑ a ∈ S, ‖c a‖^2 := by
  let W := ∑ i ∈ T, w i
  have hn : 0 ≤ ∑ i ∈ T, w i * ‖∑ a ∈ S, c a * f a i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, gram]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((if b = a then W * ‖c a‖^2 else 0) +
        D * ‖c a‖ * ‖c b‖) := by
      refine Finset.sum_le_sum fun a ha => (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun b hb => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      by_cases h : a = b
      · subst b
        rw [if_pos rfl]
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        rw [pow_two, mul_comm W]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi), norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_right (hw i hi)
          (mul_le_one₀ (hf a ha i hi) (norm_nonneg _) (hf a ha i hi))
      · rw [if_neg (Ne.symm h), zero_add, mul_assoc D, mul_comm D]
        exact mul_le_mul_of_nonneg_left (hpair a ha b hb h) (by positivity)
    _ = W * (∑ a ∈ S, ‖c a‖^2) + D * (∑ a ∈ S, ‖c a‖)^2 := by
      have hh (a) (ha : a ∈ S) :
          (∑ b ∈ S, ((if b = a then W * ‖c a‖^2 else 0) + D * ‖c a‖ * ‖c b‖)) =
          W * ‖c a‖^2 + D * ‖c a‖ * ∑ b ∈ S, ‖c b‖ := by
        simp [Finset.sum_add_distrib, ha, Finset.mul_sum]
      rw [Finset.sum_congr rfl hh, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [add_mul, mul_comm (S.card : ℝ) D, mul_assoc D]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq hD)

set_option maxHeartbeats 600000 in
theorem dual (hw : ∀ i ∈ T, 0 ≤ w i) (hD : 0 ≤ D)
    (hf : ∀ a ∈ S, ∀ i ∈ T, ‖f a i‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ‖∑ i ∈ T, (w i : ℂ) * (f a i * conj (f b i))‖ ≤ D)
    (hH : 0 < H) (h : (∑ i ∈ T, w i) + S.card * D ≤ H)
    (hA : A ⊆ T) (x : β → ℂ) :
    (∑ a ∈ S, ‖∑ i ∈ A, (w i : ℂ) * x i * f a i‖ ^ 2) ≤
      H * ∑ i ∈ A, w i * ‖x i‖ ^ 2 := by
  let z (a : α) := ∑ i ∈ A, (w i : ℂ) * x i * f a i
  let c (a : α) := conj (z a)
  let y (i : β) := ∑ a ∈ S, c a * f a i
  let B := ∑ a ∈ S, ‖z a‖^2
  have hn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : (∑ i ∈ A, w i * ‖y i‖ ^ 2) ≤ H * B := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hA (fun i hi _ =>
      mul_nonneg (hw i hi) (sq_nonneg _))).trans ((energy hw hD hf hpair c).trans ?_)
    simpa only [c, Complex.norm_conj] using mul_le_mul_of_nonneg_right h hn
  have hz : (B : ℂ) = ∑ i ∈ A, (w i : ℂ) * x i * y i := by
    unfold B
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj']
    change (∑ a ∈ S, z a * c a) = _
    simp only [y, Finset.mul_sum]
    rw [Finset.sum_comm (s := A)]
    apply Finset.sum_congr rfl
    intro a _
    unfold z
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have he : B ≤ ∑ i ∈ A, w i * ‖x i‖ * ‖y i‖ := by
    rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, hz]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i (hA hi))]
  have hh : 2*H*B ≤ H^2 * (∑ i ∈ A, w i * ‖x i‖^2) + H*B := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*H)).trans
      (le_trans ?_ (add_le_add le_rfl hy))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    nlinarith only [mul_nonneg (hw i (hA hi)) (sq_nonneg (H * ‖x i‖ - ‖y i‖))]
  change B ≤ _
  apply le_of_mul_le_mul_left _ hH
  linarith only [hh]

end BPSW.SieveGram
end

/- Adapted from BPSW.SieveCut in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveCut

variable {α : Type*} {S : Finset α} {A B I J : Finset ℕ}
    {x y : α → ℕ → ℂ} {e g : ℕ → ℝ}

set_option maxHeartbeats 650000 in
def Charge (S : Finset α) (I : Finset ℕ) (x : α → ℕ → ℂ) (e : ℕ → ℝ) : Prop :=
  (∀ n ∈ I, 0 ≤ e n) ∧ ∀ A ⊆ I, (∑ i ∈ S, ‖∑ m ∈ A, x i m‖^2) ≤ ∑ m ∈ A, e m

set_option maxHeartbeats 650000 in
private theorem rectangle (hx : Charge S I x e) (hy : Charge S J y g)
    (hA : A ⊆ I) (hB : B ⊆ J) :
    2 * ∑ i ∈ S, ‖(∑ m ∈ A, x i m) * ∑ n ∈ B, y i n‖ ≤
      (∑ m ∈ A, e m) + ∑ n ∈ B, g n := by
  refine le_trans ?_ (add_le_add (hx.2 A hA) (hy.2 B hB))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  nlinarith only [sq_nonneg (‖∑ m ∈ A, x i m‖ - ‖∑ n ∈ B, y i n‖)]

set_option maxHeartbeats 650000 in
noncomputable def cut (u v : ℕ → ℂ) (A B : Finset ℕ) (t : ℕ) : ℂ :=
  ∑ m ∈ A, ∑ n ∈ B, if m*n ≤ t then u m * v n else 0

set_option maxHeartbeats 650000 in
private theorem split_cut (u v : ℕ → ℂ) (A B : Finset ℕ) (t c : ℕ) :
    cut u v A B t =
      ((∑ m ∈ A with m ≤ c, u m) * ∑ n ∈ B with c*n ≤ t, v n) +
      cut u v (A.filter fun m => c < m) (B.filter fun n => c*n ≤ t) t +
      cut u v (A.filter fun m => m ≤ c) (B.filter fun n => t < c*n) t := by
  have ha (m : ℕ) :
      (∑ n ∈ B, if m*n ≤ t then u m * v n else 0) =
      (if m ≤ c then u m * ∑ n ∈ B with c*n ≤ t, v n else 0) +
      (if c < m then ∑ n ∈ B with c*n ≤ t, if m*n ≤ t then u m * v n else 0 else 0) +
      (if m ≤ c then ∑ n ∈ B with t < c*n, if m*n ≤ t then u m * v n else 0 else 0) := by
    rcases le_or_gt m c with h|h
    · rw [if_pos h, if_neg (not_lt.mpr h), if_pos h, add_zero, Finset.mul_sum,
        Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases le_or_gt (c*n) t with l|l
      · rw [if_pos ((Nat.mul_le_mul_right n h).trans l), if_pos l, if_neg (not_lt.mpr l), add_zero]
      · rw [if_neg (not_le.mpr l), if_pos l, zero_add]
    · rw [if_neg (not_le.mpr h), if_pos h, if_neg (not_le.mpr h), zero_add, add_zero,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases l : c*n ≤ t
      · rw [if_pos l]
      · rw [if_neg l, if_neg (fun h' => l ((Nat.mul_le_mul_right n h.le).trans h'))]
  unfold cut
  rw [Finset.sum_congr rfl (fun m _ => ha m), Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_mul]

set_option maxHeartbeats 650000 in
theorem hyperbola (hx : Charge S I x e) (hy : Charge S J y g) (t k a : ℕ)
    (hA : A ⊆ I) (hB : B ⊆ J) (hlen : ∀ m ∈ A, a < m ∧ m ≤ a + 2^k) :
    2 * ∑ i ∈ S, ‖cut (x i) (y i) A B t‖ ≤
      ((k:ℝ)+1) * ((∑ m ∈ A, e m) + ∑ n ∈ B, g n) := by
  induction k generalizing A B a with
  | zero =>
    let C := B.filter (fun n => (a+1)*n ≤ t)
    have hC : C ⊆ B := Finset.filter_subset _ _
    have h (i : α) : cut (x i) (y i) A B t =
        (∑ m ∈ A, x i m) * ∑ n ∈ C, y i n := by
      unfold cut
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hl,hu⟩ := hlen m hm
      rw [pow_zero] at hu
      rw [show m = a+1 by omega, Finset.mul_sum]
      unfold C
      rw [Finset.sum_filter]
    simp only [h, Nat.cast_zero, zero_add, one_mul]
    exact (rectangle hx hy hA (hC.trans hB)).trans (add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg hC (fun n hn _ => hy.1 n (hB hn))))
  | succ k ih =>
    let c := a + 2^k
    let L := A.filter fun m => m ≤ c
    let R := A.filter fun m => c < m
    let C := B.filter fun n => c*n ≤ t
    let D := B.filter fun n => t < c*n
    have hL : L ⊆ A := Finset.filter_subset _ _
    have hR : R ⊆ A := Finset.filter_subset _ _
    have hC : C ⊆ B := Finset.filter_subset _ _
    have hD : D ⊆ B := Finset.filter_subset _ _
    have h1 := ih c (hR.trans hA) (hC.trans hB) (by
      intro m hm
      refine ⟨(Finset.mem_filter.mp hm).2, ?_⟩
      have hh := (hlen m (hR hm)).2
      rw [pow_succ] at hh
      unfold c
      omega)
    have h2 := ih a (hL.trans hA) (hD.trans hB)
      (fun m hm => ⟨(hlen m (hL hm)).1,(Finset.mem_filter.mp hm).2⟩)
    have h0 := (rectangle hx hy (hL.trans hA) (hC.trans hB)).trans (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg hL (fun m hm _ => hx.1 m (hA hm)))
      (Finset.sum_le_sum_of_subset_of_nonneg hC (fun n hn _ => hy.1 n (hB hn))))
    have h3 : (∑ m ∈ L, e m) + (∑ m ∈ R, e m) = ∑ m ∈ A, e m := by
      simpa only [L,R,not_le] using Finset.sum_filter_add_sum_filter_not A (fun m => m ≤ c) e
    have h4 : (∑ n ∈ C, g n) + (∑ n ∈ D, g n) = ∑ n ∈ B, g n := by
      simpa only [C,D,not_le] using Finset.sum_filter_add_sum_filter_not B (fun n => c*n ≤ t) g
    have hh (i : α) : ‖cut (x i) (y i) A B t‖ ≤
        ‖(∑ m ∈ L, x i m) * ∑ n ∈ C, y i n‖ +
        ‖cut (x i) (y i) R C t‖ + ‖cut (x i) (y i) L D t‖ := by
      rw [split_cut _ _ A B t c]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := S) (fun i _ => hh i))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Nat.cast_succ]
    rw [← h3, ← h4] at h0 ⊢
    linarith only [h0,h1,h2]

end BPSW.SieveCut
end

/- Adapted from BPSW.SieveBilinear in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate
open BPSW.SievePrimitive BPSW.SieveBands BPSW.SieveCut

namespace BPSW.SieveBilinear

variable {U Y F D k : ℕ} {except : Packet → Prop}

set_option maxHeartbeats 600000 in
noncomputable def H (U Y F : ℕ) : ℝ :=
  1 + Real.log Y + (F:ℝ)^2 * ((U:ℝ)⁻¹ * (2*(F:ℝ)^2))

set_option maxHeartbeats 600000 in
noncomputable def weight (x : ℕ → ℂ) (i : Packet) (n : ℕ) : ℂ :=
  (↑((n:ℝ)⁻¹) : ℂ) * x n * i.2 (n : ZMod i.1)

set_option maxHeartbeats 600000 in
noncomputable def energy (U Y : ℕ) (x : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Finset.Ioc U Y, (n:ℝ)⁻¹ * ‖x n‖^2

set_option maxHeartbeats 600000 in
theorem harmonic (U Y : ℕ) :
    (∑ i ∈ Finset.Ioc U Y, (i:ℝ)⁻¹) ≤ 1 + Real.log Y := by
  have hh := harmonic_le_one_add_log Y
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hh
  intro i hi
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
  exact Finset.mem_Icc.mpr ⟨by omega,hu⟩

set_option maxHeartbeats 600000 in
theorem pos (U F : ℕ) (hY : 0 < Y) : 0 < H U Y F := by
  have ht := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hY)
  unfold H
  positivity

set_option maxHeartbeats 600000 in
theorem charge (hU : 0 < U) (hY : 0 < Y) (D F : ℕ) (except : Packet → Prop)
    (x : ℕ → ℂ) :
    Charge (packets D F except) (Finset.Ioc U Y) (weight x)
      (fun i => H U Y F * ((i:ℝ)⁻¹ * ‖x i‖^2)) := by
  have hp := pos U F hY
  let f (i : Packet) (n : ℕ) := i.2 (n : ZMod i.1)
  have hc : ((packets D F except).card:ℝ) ≤ (F:ℝ)^2 := by
    exact_mod_cast SieveSmall.count F D except
  constructor
  · intro i _
    positivity
  intro A hA
  rw [← Finset.mul_sum]
  refine SieveGram.dual (w := fun n : ℕ => (n:ℝ)⁻¹)
    (D := (U:ℝ)⁻¹ * (2*(F:ℝ)^2)) (f := f)
    (fun i _ => by positivity) (by positivity) ?_ ?_ hp ?_ hA x
  · exact fun a _ i _ => a.2.norm_le_one _
  · intro a ha b hb hn
    refine SieveInterval.reciprocal
      (fun n => f a n * conj (f b n)) (SievePairs.pair ha hb hn)
      (by positivity) (by positivity) ?_
    intro i hi
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast hU)
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hi).1.le)
  · exact add_le_add (harmonic U Y) (mul_le_mul_of_nonneg_right hc (by positivity))

set_option maxHeartbeats 600000 in
noncomputable def window (x y : ℕ → ℂ) (U Y a b : ℕ) (i : Packet) : ℂ :=
  ∑ m ∈ Finset.Ioc U Y, ∑ n ∈ Finset.Ioc U Y,
    if m*n ∈ Finset.Ioc a b then weight x i m * weight y i n else 0

set_option maxHeartbeats 600000 in
theorem bound (hU : 0 < U) (hY : 0 < Y) (hk : Y ≤ 2^k)
    (D F : ℕ) (except : Packet → Prop) (x y : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ packets D F except, ‖window x y U Y a b i‖) ≤
      ((k:ℝ)+1) * (H U Y F * (energy U Y x + energy U Y y)) := by
  let I := Finset.Ioc U Y
  let S := packets D F except
  let z (t : ℕ) (i : Packet) := cut (weight x i) (weight y i) I I t
  let C := ((k:ℝ)+1) * (H U Y F * (energy U Y x + energy U Y y))
  have hz (t : ℕ) : 2 * ∑ i ∈ S, ‖z t i‖ ≤ C := by
    have hh := hyperbola (charge hU hY D F except x) (charge hU hY D F except y)
      t k 0 (Finset.Subset.refl I) (Finset.Subset.refl I) (by
        intro m hm
        obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
        omega)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at hh
    exact hh
  have hw (i : Packet) : window x y U Y a b i = z b i - z a i := by
    unfold window z cut I
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Finset.mem_Ioc]
    by_cases h : m*n ≤ a
    · simp [h, h.trans hab, not_lt.mpr h]
    · simp [h, not_le.mp h]
  refine (Finset.sum_le_sum (s := S) (fun i _ =>
    show ‖window x y U Y a b i‖ ≤ ‖z b i‖ + ‖z a i‖ by
      rw [hw]; exact norm_sub_le _ _)).trans ?_
  rw [Finset.sum_add_distrib]
  change _ ≤ C
  linarith only [hz a,hz b]

end BPSW.SieveBilinear
end

/- Adapted from BPSW.BoxGram in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.BoxGram

set_option maxHeartbeats 600000 in
private noncomputable def reciprocal (w : ℕ → ℝ) (i : Packet) (u : ℕ) : ℂ :=
  (↑((u : ℝ)⁻¹) : ℂ) * (w u : ℂ) * i.2 (u : ZMod i.1)

set_option maxHeartbeats 600000 in
private theorem regroup {U x A B : ℕ} (hB : B ≤ x) (w a b : ℕ → ℝ)
    (hw : ∀ u ∈ Finset.Icc 1 x, w u =
      ∑ m ∈ Finset.Ioc U x, ∑ n ∈ Finset.Ioc U x, if m*n = u then a m*b n else 0)
    (i : Packet) :
    (∑ u ∈ Finset.Ioc A B, reciprocal w i u) =
      SieveBilinear.window (fun n => (a n : ℂ)) (fun n => (b n : ℂ)) U x A B i := by
  calc
    _ = ∑ u ∈ Finset.Ioc A B, ∑ m ∈ Finset.Ioc U x, ∑ n ∈ Finset.Ioc U x,
        if m*n = u then SieveBilinear.weight (fun n => (a n : ℂ)) i m *
          SieveBilinear.weight (fun n => (b n : ℂ)) i n else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp hu
      rw [reciprocal, hw u (Finset.mem_Icc.mpr ⟨by omega, hh.trans hB⟩),
        Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : m*n = u
      · subst u
        rw [if_pos rfl, if_pos rfl, SieveBilinear.weight, SieveBilinear.weight,
          Complex.ofReal_mul, Nat.cast_mul, mul_inv, Complex.ofReal_mul, Nat.cast_mul, map_mul]
        ring
      · simp [h]
    _ = _ := by
      rw [SieveBilinear.window, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_ite_eq]

set_option maxHeartbeats 600000 in
private theorem log_le {x l : ℕ} (hx : 0 < x) (hl : x ≤ 2^l) :
    Real.log (x : ℝ) ≤ (l : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  calc
    _ ≤ Real.log ((2 : ℝ)^l) := Real.log_le_log (Nat.cast_pos.mpr hx) (by exact_mod_cast hl)
    _ = (l : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (l : ℝ) * 1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := mul_one _

set_option maxHeartbeats 600000 in
private theorem energy_le {U x l : ℕ} {H : ℝ} (hlog : Real.log (x : ℝ) ≤ l)
    (a : ℕ → ℝ) (ha : ∀ n ∈ Finset.Ioc U x, |a n| ≤ H) :
    SieveBilinear.energy U x (fun n => (a n : ℂ)) ≤ H^2 * ((l : ℝ) + 1) := by
  unfold SieveBilinear.energy
  calc
    _ ≤ ∑ n ∈ Finset.Ioc U x, (n : ℝ)⁻¹ * H^2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ha n hn) _) (by positivity)
    _ = H^2 * ∑ n ∈ Finset.Ioc U x, (n : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((SieveBilinear.harmonic U x).trans (by linarith)) (sq_nonneg _)

set_option maxHeartbeats 600000 in
theorem bound {x Q l : ℕ} (hx : 0 < x) (hQ : 0 < Q) (hl : x ≤ 2^l)
    {H : ℝ} (hH : 0 ≤ H) (w a b : ℕ → ℝ)
    (ha : ∀ n ∈ Finset.Ioc (Q^4) x, |a n| ≤ H ∧ |b n| ≤ H)
    (hw : ∀ u ∈ Finset.Icc 1 x, w u =
      ∑ m ∈ Finset.Ioc (Q^4) x, ∑ n ∈ Finset.Ioc (Q^4) x, if m*n = u then a m*b n else 0) :
    (∑ i ∈ packets Q Q (fun _ => False), ‖SievePrimitive.sum (Finset.Icc 1 x) w i‖) ≤
      6 * H^2 * (x : ℝ) * ((l : ℝ) + 1)^3 := by
  let L : ℝ := (l : ℝ) + 1
  let P := packets Q Q (fun _ => False)
  let B : ℝ := 6 * H^2 * L^3
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hBudget : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hH _)) (pow_nonneg hL _)
  have hLog := log_le hx hl
  have hGram : SieveBilinear.H (Q^4) x Q ≤ 3 * L := by
    have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    unfold SieveBilinear.H
    rw [Nat.cast_pow, show (Q : ℝ)^2 * (((Q : ℝ)^4)⁻¹ * (2*(Q : ℝ)^2)) = 2 by
      field_simp [hQ'.ne']]
    dsimp [L]
    have hn : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    linarith
  have hsum (A B' : ℕ) (hAB : A ≤ B') (hBx : B' ≤ x) :
      (∑ i ∈ P, ‖∑ u ∈ Finset.Ioc A B', reciprocal w i u‖) ≤ B := by
    simp_rw [regroup hBx w a b hw]
    refine (SieveBilinear.bound (pow_pos hQ _) hx hl Q Q (fun _ => False)
      (fun n => (a n : ℂ)) (fun n => (b n : ℂ)) hAB).trans ?_
    have henergy := add_le_add (energy_le hLog a (fun n hn => (ha n hn).1))
      (energy_le hLog b (fun n hn => (ha n hn).2))
    have hnonneg : 0 ≤ SieveBilinear.energy (Q^4) x (fun n => (a n : ℂ)) +
        SieveBilinear.energy (Q^4) x (fun n => (b n : ℂ)) := by
      unfold SieveBilinear.energy
      positivity
    change L * _ ≤ B
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hGram henergy hnonneg (by positivity)) hL).trans_eq ?_
    dsimp [B]
    ring
  have hI : Finset.Icc 1 x = Finset.Ioc 0 x := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  have hclear (i : Packet) :
      SievePrimitive.sum (Finset.Icc 1 x) w i =
        ∑ u ∈ Finset.Ioc 0 x, ((u : ℝ) : ℂ) * reciprocal w i u := by
    rw [SievePrimitive.sum, hI]
    apply Finset.sum_congr rfl
    intro u hu
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hu).1
    have hcancel : ((u : ℝ) : ℂ) * (↑((u : ℝ)⁻¹) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hu0.ne', Complex.ofReal_one]
    rw [reciprocal, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  simp_rw [hclear]
  refine (SieveInterval.mean P (reciprocal w) (fun u => (u : ℝ)) hBudget
    (Nat.cast_nonneg x) (fun u hu => ⟨Nat.cast_nonneg u, Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2⟩)
    ?_ (fun A B' _ hAB hBx => hsum A B' hAB.le hBx)).trans_eq ?_
  · intro u v _ _ huv _ _
    exact (min_le_left _ _).trans (Nat.cast_le.mpr huv)
  · dsimp [B, L]
    ring

end BPSW.BoxGram
end

/- Adapted from BPSW.BoxTensor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxWeight BPSW.SievePrimitive BPSW.SieveBands

namespace BPSW.BoxTensor

set_option maxHeartbeats 650000 in
private noncomputable def exactWeight (A : Finset ℕ) (k m : ℕ) : ℝ :=
  ∑ t : Slots A k, if base t = m then 1 else 0

set_option maxHeartbeats 650000 in
private theorem exact_nonneg (A : Finset ℕ) (k m : ℕ) : 0 ≤ exactWeight A k m := by
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

set_option maxHeartbeats 650000 in
private theorem exact_le (A : Finset ℕ) (k m : ℕ) : exactWeight A k m ≤ weight A k m := by
  rw [exactWeight, formula]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : base t = m
  · simp [h]
  · rw [if_neg h]
    split <;> norm_num

set_option maxHeartbeats 650000 in
private theorem base_lower {A : Finset ℕ} {k L : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (t : Slots A k) : L^k ≤ base t := by
  simpa [base] using (Finset.prod_le_prod' (s := Finset.univ) (f := fun _ : Fin k => L)
    (g := fun i => (t i).val) fun i _ => hL _ (t i).property)

set_option maxHeartbeats 650000 in
private theorem paired {A : Finset ℕ} (k j u : ℕ) :
    weight A (k+j) u = ∑ t : Slots A k, ∑ s : Slots A j,
      if base t * base s ∣ u then (1 : ℝ) else 0 := by
  let f (z : Slots A k × Slots A j) : ℝ := if base z.1 * base z.2 ∣ u then 1 else 0
  rw [formula, ← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv (Fin.appendEquiv k j).symm
  intro z
  have he : base z = base (fun i : Fin k => z (Fin.castAdd j i)) *
      base (fun i : Fin j => z (Fin.natAdd k i)) := Fin.prod_univ_add _
  change (if base z ∣ u then (1 : ℝ) else 0) = f ((Fin.appendEquiv k j).symm z)
  rw [he]
  rfl

set_option maxHeartbeats 650000 in
private theorem pair_count {A : Finset ℕ} {Q x L k j u : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hu : 0 < u) (hux : u ≤ x)
    (t : Slots A k) (s : Slots A j) :
    (∑ m ∈ Finset.Ioc (Q^4) x, ∑ n ∈ Finset.Ioc (Q^4) x,
      if base t = m ∧ base s ∣ n ∧ m*n = u then (1 : ℝ) else 0) =
      if base t * base s ∣ u then 1 else 0 := by
  let I := Finset.Ioc (Q^4) x
  by_cases hd : base t * base s ∣ u
  · let n₀ := u / base t
    have ht := hQk.trans_le (base_lower hL t)
    have hs := hQj.trans_le (base_lower hL s)
    have hm : base t ∣ u := (dvd_mul_right _ _).trans hd
    have he : base t * n₀ = u := Nat.mul_div_cancel' hm
    have hd' : base s ∣ n₀ := (Nat.dvd_div_iff_mul_dvd hm).mpr
      (by simpa only [mul_comm (base s) (base t)] using hd)
    have hn0 : 0 < n₀ := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
      omega
    have htm : base t ∈ I := Finset.mem_Ioc.mpr ⟨ht, (Nat.le_of_dvd hu hm).trans hux⟩
    have htn : n₀ ∈ I := Finset.mem_Ioc.mpr
      ⟨hs.trans_le (Nat.le_of_dvd hn0 hd'), (Nat.div_le_self _ _).trans hux⟩
    rw [if_pos hd, Finset.sum_eq_single (base t)]
    · rw [Finset.sum_eq_single n₀]
      · simp [hd', he]
      · intro n _ hn
        have hn' : base t*n ≠ u := fun h =>
          hn (Nat.eq_of_mul_eq_mul_left (by omega) (h.trans he.symm))
        simp [hn']
      · exact fun h => (h htn).elim
    · intro m _ hm'
      simp [Ne.symm hm']
    · exact fun h => (h htm).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro n _
    apply if_neg
    rintro ⟨rfl, hs, rfl⟩
    exact hd (Nat.mul_dvd_mul_left _ hs)

set_option maxHeartbeats 650000 in
private theorem convolution {A : Finset ℕ} {Q x L k j u : ℕ} (hL : ∀ q ∈ A, L ≤ q)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hu : 0 < u) (hux : u ≤ x) :
    (∑ m ∈ Finset.Ioc (Q^4) x, ∑ n ∈ Finset.Ioc (Q^4) x,
      if m*n = u then exactWeight A k m * weight A j n else 0) = weight A (k+j) u := by
  let I := Finset.Ioc (Q^4) x
  let f (m n : ℕ) (t : Slots A k) (s : Slots A j) : ℝ :=
    if base t = m ∧ base s ∣ n ∧ m*n = u then 1 else 0
  have hexpand (m n : ℕ) :
      (if m*n = u then exactWeight A k m * weight A j n else 0) =
        ∑ t : Slots A k, ∑ s : Slots A j, f m n t s := by
    by_cases hmn : m*n = u
    · rw [if_pos hmn, exactWeight, formula, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ht : base t = m <;> by_cases hs : base s ∣ n <;> simp [f, hmn, ht, hs]
    · simp [f, hmn]
  change (∑ m ∈ I, ∑ n ∈ I, _) = _
  simp_rw [hexpand]
  calc
    _ = ∑ m ∈ I, ∑ t : Slots A k, ∑ s : Slots A j, ∑ n ∈ I, f m n t s := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
    _ = ∑ t : Slots A k, ∑ s : Slots A j, ∑ m ∈ I, ∑ n ∈ I, f m n t s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [paired]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      exact pair_count hL hQk hQj hu hux t s

set_option maxHeartbeats 650000 in
theorem bound {A : Finset ℕ} (ha : Primes A) {k j x L C Q l : ℕ}
    (hL : ∀ q ∈ A, L ≤ q) (hL' : 1 < L) (hxC : x < L^(C+1)) (hC : 0 < C)
    (hQk : Q^4 < L^k) (hQj : Q^4 < L^j) (hx : 0 < x) (hQ : 0 < Q) (hl : x ≤ 2^l)
    (e : ℕ) :
    (∑ i ∈ packets Q Q (fun _ => False),
      ‖SievePrimitive.sum ((Finset.Icc 1 x).filter fun u => u.Coprime e)
        (weight A (k+j)) i‖) ≤ 6 * ((C : ℝ)^(k+j))^2 * (x : ℝ) * ((l : ℝ)+1)^3 := by
  let mask (f : ℕ → ℝ) (u : ℕ) := if u.Coprime e then f u else 0
  let a := mask (exactWeight A k)
  let b := mask (weight A j)
  let w := mask (weight A (k+j))
  let I := Finset.Ioc (Q^4) x
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hab (n : ℕ) (hn : n ∈ I) : |a n| ≤ (C : ℝ)^(k+j) ∧ |b n| ≤ (C : ℝ)^(k+j) := by
    obtain ⟨hn0, hnx⟩ := Finset.mem_Ioc.mp hn
    by_cases he : n.Coprime e
    · have hb₀ : 0 ≤ weight A j n := by unfold weight; positivity
      simp only [a, b, mask, if_pos he, abs_of_nonneg (exact_nonneg A k n), abs_of_nonneg hb₀]
      exact ⟨(exact_le A k n).trans ((cap ha hL hL' hxC (by omega) hnx k).trans
          (pow_le_pow_right₀ hC1 (show k ≤ k+j by omega))),
        (cap ha hL hL' hxC (by omega) hnx j).trans
          (pow_le_pow_right₀ hC1 (show j ≤ k+j by omega))⟩
    · simp only [a, b, mask, if_neg he, abs_zero]
      exact ⟨by positivity, by positivity⟩
  have hw (u : ℕ) (hu : u ∈ Finset.Icc 1 x) : w u =
      ∑ m ∈ I, ∑ n ∈ I, if m*n = u then a m*b n else 0 := by
    have hpoint (m n : ℕ) :
        (if m*n = u then a m*b n else 0) =
          if u.Coprime e then (if m*n = u then exactWeight A k m * weight A j n else 0) else 0 := by
      by_cases hmn : m*n = u
      · rw [if_pos hmn, if_pos hmn, ← hmn]
        have he : (m*n).Coprime e ↔ m.Coprime e ∧ n.Coprime e := Nat.coprime_mul_iff_left
        by_cases hm : m.Coprime e
        · by_cases hn : n.Coprime e
          · simp only [a, b, mask, if_pos hm, if_pos hn, if_pos (he.mpr ⟨hm, hn⟩)]
          · simp only [a, b, mask, if_pos hm, if_neg hn, if_neg (fun h => hn (he.mp h).2), mul_zero]
        · simp only [a, mask, if_neg hm, if_neg (fun h => hm (he.mp h).1), zero_mul]
      · simp [hmn]
    simp_rw [hpoint]
    by_cases he : u.Coprime e
    · simp only [w, mask, if_pos he]
      exact (convolution hL hQk hQj (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2).symm
    · simp only [w, mask, if_neg he, Finset.sum_const_zero]
  have hsum (i : Packet) :
      SievePrimitive.sum ((Finset.Icc 1 x).filter fun u => u.Coprime e) (weight A (k+j)) i =
        SievePrimitive.sum (Finset.Icc 1 x) w i := by
    simp only [SievePrimitive.sum, Finset.sum_filter, w, mask]
    apply Finset.sum_congr rfl
    intro u _
    by_cases he : u.Coprime e
    · rw [if_pos he, if_pos he]
    · rw [if_neg he, if_neg he, Complex.ofReal_zero, zero_mul]
  simp_rw [hsum]
  exact BoxGram.bound hx hQ hl (by positivity) w a b hab hw

end BPSW.BoxTensor
end

/- Adapted from BPSW.BoxEstimate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.ScoreError BPSW.BoxPrice BPSW.SievePrimitive BPSW.SieveBands
open BPSW.BoxSplit BPSW.BoxRange BPSW.PrimeInput

namespace BPSW.BoxEstimate

variable {x T Y Z z B H K : ℕ} (b : Data x T Y Z z B H K)

set_option maxHeartbeats 650000 in
noncomputable def low (D : ℕ) := 2 * (D * BoxWeight.mass b.A b.k)
set_option maxHeartbeats 650000 in
noncomputable def high (l : ℕ) := 6 * ((b.C:ℝ)^b.k)^2 * (x:ℝ) * ((l:ℝ)+1)^3
set_option maxHeartbeats 650000 in
noncomputable def loss (D R l : ℕ) :=
  C*R^5*low b D*(top z)^8 + C/R*high b l*(top z)^4

set_option maxHeartbeats 650000 in
structure Scale (D R l Q : ℕ) : Prop where
  room : 6*b.k ≤ b.L
  small : ∀ a : BoxWeight.Slots b.A b.k, BoxWeight.base a ≤ D
  cut : ∃ k j : ℕ, b.k = k+j ∧ Q^4 < b.L^k ∧ Q^4 < b.L^j
  pos : 0 < R
  power : x ≤ 2^l
  level : Z*z^440 ≤ Q

variable {D R l Q : ℕ}

set_option maxHeartbeats 650000 in
theorem level_pos (h : Scale b D R l Q) : 0 < Q := by
  have ht := b.ht
  have hy := b.hy
  have hz := b.hz
  have hs := b.hs
  exact lt_of_lt_of_le (Nat.mul_pos (by omega) (pow_pos (by omega) _)) h.level

set_option maxHeartbeats 650000 in
theorem distribution (h : Scale b D R l Q) :
    budget (mid 3 z) Q (error (Finset.Icc 1 x) (BoxWeight.weight b.A b.k) Q) ≤ loss b D R l := by
  have hx : 0 < x := by have := b.room; omega
  have hz : 1 < z := by have := b.ht; have := b.hy; have := b.hz; have := b.hs; omega
  have ha : 0 ≤ low b D := by
    unfold low BoxWeight.mass
    positivity
  have hb : 0 ≤ high b l := by unfold high; positivity
  refine BoxCharge.budget_bound (ScoreBand.start z).1 hz
    (fun q hq => ((ScoreBand.band le_rfl).mp hq).2.2) h.pos ha hb ?_ ?_
  · intro V hv i hi
    refine (BoxSmall.bound hi hv b.hp h.small x).trans_eq ?_
    unfold low
    ring
  intro V _
  obtain ⟨k,j,hk,hk',hj⟩ := h.cut
  have hu := BoxTensor.bound b.hp b.lo b.hl b.cap b.hc hk' hj hx (level_pos b h) h.power (modulus V)
  unfold high
  rw [hk]
  exact hu

set_option maxHeartbeats 650000 in
theorem supply (h : Scale b D R l Q) {j : ℕ} (hj : Z ≤ 2^j)
    {N : ℝ} (hc :
      (2^K + Real.log Q / Real.log B) * loss b D R l +
      2 * BoxCount.bulk b * ScoreBand.fee T Y z B K j + N*(b.C:ℝ)^b.k ≤ BoxCount.lower b) :
    ∃ c : CleanSupply.Raw (x+1) T Z B H, N ≤ (c.I.card:ℝ) := by
  obtain ⟨hp,hs⟩ := ScoreBand.start z
  have hq := Real.log_nonneg (by exact_mod_cast level_pos b h : 1 ≤ (Q:ℝ))
  have hb := Real.log_nonneg (by exact_mod_cast b.hb.le : 1 ≤ (B:ℝ))
  exact BoxCount.supply b h.room hj (control _ _ hp hs Q) h.level
    (le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (distribution b h)
      (by positivity)) le_rfl) le_rfl) hc)

end BPSW.BoxEstimate
end

/- Adapted from BPSW.BoxDyadic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxRange BPSW.BoxEstimate

namespace BPSW.BoxDyadic

set_option maxHeartbeats 850000 in
def bits (s m : ℕ) := 24*s*s*m
set_option maxHeartbeats 850000 in
def smooth (s m : ℕ) := 24*s*m
set_option maxHeartbeats 850000 in
def left (s m : ℕ) := (12*s-9)*m
set_option maxHeartbeats 850000 in
def right (s m : ℕ) := m*(12*s-3)
set_option maxHeartbeats 850000 in
def choices (s m : ℕ) := BoxMass.band (2^left s m) (2^right s m)
set_option maxHeartbeats 850000 in
def X (s m : ℕ) := 2^bits s m
set_option maxHeartbeats 850000 in
def T (s m : ℕ) := 2^smooth s m
set_option maxHeartbeats 850000 in
def Y (s d m : ℕ) := 2^(bits s m/(2*d))
set_option maxHeartbeats 850000 in
def Z (s d m : ℕ) := 2^(bits s m/d)
set_option maxHeartbeats 850000 in
def z (s m : ℕ) := 2^(bits s m/40000)
set_option maxHeartbeats 850000 in
def B (s m : ℕ) := 2^(bits s m/20)
set_option maxHeartbeats 850000 in
def Q (s m : ℕ) := 2^(bits s m/50)
set_option maxHeartbeats 850000 in
def D (s m : ℕ) := 2^(right s m * (2*s))

set_option maxHeartbeats 850000 in
structure Parameters (s d : ℕ) : Prop where
  big : 100000 ≤ d
  wide : 2*d ≤ s
  grid : 40000 ∣ s
  exactD : d ∣ s

variable {s d m : ℕ} (p : Parameters s d)

include p

set_option maxHeartbeats 850000 in
theorem lengths (m : ℕ) :
    smooth s m * s = bits s m ∧ bits s m/(2*d)*(2*d) = bits s m ∧
    bits s m/d*d = bits s m ∧ bits s m/40000*40000 = bits s m ∧
    bits s m/20*20 = bits s m ∧ bits s m/50*50 = bits s m := by
  have hh : 40000 ∣ bits s m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right p.grid _) _
  have hd : 2*d ∣ bits s m := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (mul_dvd_mul (by decide : 2 ∣ 24) p.exactD) _) _
  exact ⟨by unfold smooth bits; ring,Nat.div_mul_cancel hd,
    Nat.div_mul_cancel ((dvd_mul_left _ _).trans hd),Nat.div_mul_cancel hh,
    Nat.div_mul_cancel (dvd_trans (by decide : 20 ∣ 40000) hh),
    Nat.div_mul_cancel (dvd_trans (by decide : 50 ∣ 40000) hh)⟩

set_option maxHeartbeats 850000 in
theorem widths (hm : 0 < m) :
    100 ≤ s ∧ 24 ≤ smooth s m ∧ s ≤ bits s m ∧
    left s m * (2*s) + smooth s m ≥ bits s m ∧
    bits s m < left s m * (4*s+1) ∧ bits s m/50 * 4 < left s m*s ∧
    right s m * (2*s)+m ≤ bits s m ∧ 3*m + left s m ≤ right s m ∧
    right s m ≤ smooth s m ∧ m ≤ left s m := by
  have hs : 100 ≤ s := by have := p.big; have := p.wide; omega
  have hh : m ≤ s*m := Nat.le_mul_of_pos_left _ (by omega)
  have he : left s m + 9*m = 12*s*m := by
    unfold left; rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have hu : right s m + 3*m = 12*s*m := by
    unfold right; rw [mul_comm m,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have ha := congrArg (fun t => t*s) he
  have hb := congrArg (fun t => t*s) hu
  have hl : 100 * (s*m) ≤ s*s*m := by
    rw [mul_assoc s]; exact Nat.mul_le_mul_right _ hs
  have hk : s ≤ s*m := Nat.le_mul_of_pos_right _ hm
  have hf : bits s m / 50 * 50 ≤ bits s m := Nat.div_mul_le_self _ _
  unfold bits at hf
  unfold bits smooth
  refine ⟨hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 850000 in
theorem scale (hm : 0 < m) :
    smooth s m ≤ bits s m/(2*d) ∧ bits s m/(2*d) ≤ bits s m/d ∧
    bits s m/d ≤ bits s m/40000 ∧ bits s m/40000 < bits s m ∧
    bits s m/d + bits s m/40000 * 440 ≤ bits s m / 50 ∧
    bits s m/50 ≤ bits s m/20 := by
  obtain ⟨hl,_,_,_,_,_⟩ := lengths p m
  have hd := p.big
  have hs := p.wide
  have hb := (widths p hm).2.2.1
  have he : bits s m/d ≤ bits s m/100000 :=
    Nat.div_le_div_left hd (by omega)
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).mpr
    ((Nat.mul_le_mul_left _ hs).trans hl.le),
    Nat.div_le_div_left (by omega) (by omega),?_,?_,?_,?_⟩ <;> omega

end BPSW.BoxDyadic
end

/- Adapted from BPSW.BoxPlace in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.BoxRange BPSW.BoxEstimate BPSW.BoxDyadic

namespace BPSW.BoxPlace

variable {s d m K H : ℕ}

set_option maxHeartbeats 850000 in
def data (p : Parameters s d) (hm : 0 < m) (hk : X s m+1 ≤ H * T s m^K) :
    Data (X s m) (T s m) (Y s d m) (Z s d m) (z s m) (B s m) H K := by
  have hs := (widths p hm).1
  have ht := (widths p hm).2.1
  have hb := (widths p hm).2.2.1
  have hx := (widths p hm).2.2.2.1
  have hc := (widths p hm).2.2.2.2.1
  have hr := (widths p hm).2.2.2.2.2.2.2.2.1
  have hl := (widths p hm).2.2.2.2.2.2.2.2.2
  have hy := (scale p hm).1
  have hz := (scale p hm).2.1
  have hz' := (scale p hm).2.2.1
  have hsmall := (scale p hm).2.2.2.1
  have hroom : 2^5 ≤ X s m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  refine {
    A := choices s m
    k := 2*s
    C := 4*s
    L := 2^left s m
    hp := fun _ h => (Finset.mem_filter.mp h).2
    lo := fun _ h => (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1.le
    hi := fun _ h => (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2.trans
      (Nat.pow_le_pow_right (by decide) hr)
    hl := one_lt_pow₀ (by decide) (by omega)
    cap := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) hc
    hc := by omega
    hx := by rw [T,← pow_mul,← pow_add]; exact Nat.pow_le_pow_right (by decide) hx
    ht := le_trans (by decide : 3 ≤ 2^24) (Nat.pow_le_pow_right (by decide) ht)
    hy := Nat.pow_le_pow_right (by decide) hy
    hz := Nat.pow_le_pow_right (by decide) hz
    hs := Nat.pow_le_pow_right (by decide) hz'
    hb := one_lt_pow₀ (by decide) (by omega)
    hk := hk
    room := by omega
    small := ?_ }
  rw [Nat.le_div_iff_mul_le (by decide),z,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hsmall

set_option maxHeartbeats 850000 in
theorem ready (p : Parameters s d) (hm : 0 < m) (hk : X s m+1 ≤ H * T s m^K)
    (hu : 6*(2*s) ≤ 2^m) :
    Scale (data p hm hk) (D s m) ((bits s m+1)^9) (bits s m) (Q s m) := by
  obtain ⟨_,_,_,_,_,hc,_,_,_,hl⟩ := widths p hm
  obtain ⟨_,_,_,_,he,_⟩ := scale p hm
  have hc' : Q s m ^ 4 < (2^left s m)^s := by
    rw [Q,← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) hc
  refine ⟨hu.trans (Nat.pow_le_pow_right (by decide) hl),?_,⟨s,s,by change 2*s = _; ring,
    hc',hc'⟩,by positivity,le_rfl,?_⟩
  · intro a
    change (∏ i : Fin (2*s), (a i).val) ≤ 2^(right s m * (2*s))
    rw [pow_mul]
    have hi (i : Fin (2*s)) : (a i).val ≤ 2^right s m :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (a i).property).1).2
    simpa using! (Finset.prod_le_prod' (s := Finset.univ) (f := fun i => (a i).val)
      (g := fun _ => 2^right s m) (fun i _ => hi i))
  rw [Z,z,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

end BPSW.BoxPlace
end

/- Adapted from BPSW.SievePeak in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.SievePeak

set_option maxHeartbeats 600000 in
noncomputable def kernel (b : ℝ) (j n : ℕ) :=
  (Real.log n)^j / Real.exp (b * Real.log n)

set_option maxHeartbeats 600000 in
private noncomputable def profile (b : ℝ) (j : ℕ) (x : ℝ) :=
  x^j * Real.exp (-(b*x))

set_option maxHeartbeats 600000 in
private theorem kernel_eq_profile (b : ℝ) (j n : ℕ) :
    kernel b j n = profile b j (Real.log n) := by
  rw [kernel, profile, Real.exp_neg, div_eq_mul_inv]

set_option maxHeartbeats 600000 in
private theorem derivative (b x : ℝ) (j : ℕ) :
    HasDerivAt (profile b (j+1))
      (x^j * Real.exp (-(b*x)) * ((j:ℝ)+1-b*x)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(b*y))) (Real.exp (-(b*x)) * (-b)) x :=
    (hasDerivAt_const_mul (x := x) b).neg.exp
  have h := (hasDerivAt_pow (j+1) x).mul he
  change HasDerivAt (profile b (j+1)) _ x at h
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

set_option maxHeartbeats 600000 in
theorem peak {b : ℝ} (hb : 0 < b) (j U Y : ℕ) :
    BPSW.SieveInterval.Peak U Y (kernel b j) := by
  intro a n c ha han hnc _
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hAn := (Real.log_le_log_iff ha0 hn0).mpr (Nat.cast_le.mpr han)
  have hNc := (Real.log_le_log_iff hn0 hc0).mpr (Nat.cast_le.mpr hnc)
  rw [kernel_eq_profile, kernel_eq_profile, kernel_eq_profile]
  cases j with
  | zero =>
    apply (min_le_right _ _).trans
    simp only [profile, pow_zero, one_mul, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hNc hb.le
  | succ j =>
    let m := ((j : ℝ) + 1) / b
    have hm : 0 ≤ m := div_nonneg (by positivity) hb.le
    have haLog : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
    have hd : Differentiable ℝ (profile b (j+1)) := fun x =>
      (derivative b x j).differentiableAt
    have hInc : MonotoneOn (profile b (j+1)) (Set.Icc 0 m) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 m) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      obtain ⟨hx0, hxm⟩ := Set.mem_Icc.mp (interior_subset hx)
      have hxb := (le_div_iff₀ hb).mp hxm
      rw [(derivative b x j).deriv]
      exact mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_pos _).le)
        (sub_nonneg.mpr (by simpa only [mul_comm b x] using hxb))
    have hDec : AntitoneOn (profile b (j+1)) (Set.Ici m) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici m) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      have hmx : m ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have hbx := (div_le_iff₀ hb).mp hmx
      rw [(derivative b x j).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg (hm.trans hmx) _) (Real.exp_pos _).le)
        (sub_nonpos.mpr (by simpa only [mul_comm b x] using hbx))
    by_cases hnm : Real.log n ≤ m
    · exact (min_le_left _ _).trans (hInc ⟨haLog,hAn.trans hnm⟩ ⟨haLog.trans hAn,hnm⟩ hAn)
    · have hmn := le_of_lt (lt_of_not_ge hnm)
      exact (min_le_right _ _).trans (hDec hmn (hmn.trans hNc) hNc)

set_option maxHeartbeats 600000 in
theorem bound {b : ℝ} (hb : 0 < b) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ kernel b j n ∧ kernel b j n ≤ (j.factorial : ℝ) / b^j := by
  have hLog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hFactorial : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  unfold kernel
  refine ⟨div_nonneg (pow_nonneg hLog _) (Real.exp_pos _).le, ?_⟩
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hb _)).2
  have hs := Real.pow_div_factorial_le_exp (b * Real.log n) (mul_nonneg hb.le hLog) j
  rw [mul_pow, div_le_iff₀ hFactorial] at hs
  simpa only [mul_comm] using hs

end BPSW.SievePeak
end

/- Adapted from BPSW.SieveTaylor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open LSeries DirichletCharacter BPSW.SievePeak Filter

namespace BPSW.SieveTaylor

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

set_option maxHeartbeats 600000 in
theorem log_term (f : ℕ → ℂ) (b : ℝ) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    term (logMul^[j] f) (b : ℂ) n = (kernel b j n : ℂ) * f n := by
  have he : logMul^[j] f n = (Complex.log n)^j * f n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', logMul, ih, pow_succ']
      ring
  rw [term_of_ne_zero hn.ne',he,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    ← Complex.natCast_log]
  unfold kernel
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_exp,Complex.ofReal_mul,mul_comm (b:ℂ)]
  ring

set_option maxHeartbeats 600000 in
theorem derivative (hχ : ∀ a b : ℕ, a < b →
    ‖∑ n ∈ Finset.Ioc a b, χ (n : ZMod q)‖ ≤ 2*q) (j : ℕ) :
    ‖iteratedDeriv j (LFunction χ) 2‖ ≤ ((j.factorial:ℝ) / 2^j) * (2*q) := by
  have he : LFunction χ =ᶠ[nhds (2:ℂ)] LSeries (fun n : ℕ => (χ n : ℂ)) := by
    have h : {z : ℂ | 1 < z.re} ∈ nhds (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h] with z hz
    exact LFunction_eq_LSeries χ hz
  have hab : abscissaOfAbsConv (fun n : ℕ => (χ n : ℂ)) < (2:ℂ).re := by
    rw [absicssaOfAbsConv_eq_one (NeZero.ne q),← EReal.coe_one,EReal.coe_lt_coe_iff]
    norm_num
  rw [he.iteratedDeriv_eq j,LSeries_iteratedDeriv j hab,norm_mul,norm_pow,norm_neg,
    norm_one,one_pow,one_mul]
  let f := term (logMul^[j] (fun n : ℕ => (χ n : ℂ))) 2
  have hs : Summable f := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (by rw [absicssaOfAbsConv_logPowMul]; exact hab)
  have ht := hs.hasSum.tendsto_sum_nat.norm
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hi : Finset.Ioc 0 (N-1) = Finset.Ico 1 N := by
    ext i
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  have hw : (∑ n ∈ Finset.range N, f n) =
      ∑ n ∈ Finset.Ioc 0 (N-1), (kernel 2 j n : ℂ) * χ (n : ZMod q) := by
    have hh : (∑ n ∈ Finset.Ioc 0 (N-1), f n) = ∑ n ∈ Finset.range N, f n := by
      rw [hi,Finset.sum_Ico_eq_sub f hN]
      simp [f]
    rw [← hh]
    refine Finset.sum_congr rfl fun n hn => ?_
    simpa only [Complex.ofReal_ofNat] using log_term (fun n : ℕ => (χ n : ℂ)) 2 j (Finset.mem_Ioc.mp hn).1
  rw [hw]
  exact SieveInterval.single _ _ (by positivity) (by positivity)
    (fun n hn => bound (by norm_num) j (Finset.mem_Ioc.mp hn).1)
    (peak (by norm_num) j _ _) (fun a b _ hab _ => hχ a b hab)

set_option maxHeartbeats 600000 in
theorem upper (hn : χ ≠ 1) (hχ : ∀ a b : ℕ, a < b →
    ‖∑ n ∈ Finset.Ioc a b, χ (n : ZMod q)‖ ≤ 2*q)
    {z : ℂ} (hz : ‖z-2‖ ≤ 3/2) : ‖LFunction χ z‖ ≤ 8*q := by
  have hg : HasSum (fun j : ℕ => (3/4:ℝ)^j * (2*q)) (8*q) := by
    rw [show 8*(q:ℝ) = (1-3/4)⁻¹ * (2*(q:ℝ)) by ring]
    exact (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).mul_right (2*(q:ℝ))
  refine (Complex.hasSum_taylorSeries_of_entire (differentiable_LFunction hn) 2 z
    ).norm_le_of_bounded hg ?_
  intro j
  simp only [smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ (j.factorial:ℝ)⁻¹ * ((3/2:ℝ)^j * ((j.factorial:ℝ)/2^j * (2*q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
        (derivative hχ j) (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      have hh := Nat.factorial_pos j
      rw [div_pow,div_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow]
      field_simp

end BPSW.SieveTaylor
end

/- Adapted from BPSW.SieveInverse in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical  ArithmeticFunction.Moebius
open LSeries DirichletCharacter

namespace BPSW.SieveInverse

variable {q : ℕ} [NeZero q] {a : ℝ}

set_option maxHeartbeats 600000 in
theorem absolute (ha : 1 < a) :
    HasSum (fun n => ‖term 1 (a : ℂ) n‖) ‖riemannZeta a‖ := by
  have hs : 1 < (a:ℂ).re := by simpa using ha
  have h := (LSeriesSummable_one_iff.mpr hs).hasSum
  change HasSum _ (LSeries 1 (a : ℂ)) at h
  rw [LSeries_one_eq_riemannZeta hs] at h
  open scoped ComplexOrder in
    have he (n : ℕ) : (↑‖term 1 (a:ℂ) n‖ : ℂ) = term 1 (a:ℂ) n :=
      Complex.norm_of_nonneg' (term_nonneg (a := 1) (n := n) (by simp) a)
    apply Complex.hasSum_ofReal.mp
    simp only [he,Complex.norm_of_nonneg' (riemannZeta_pos_of_one_lt ha).le]
    exact h

set_option maxHeartbeats 600000 in
theorem lower (χ : DirichletCharacter ℂ q) (ha : 1 < a) :
    1 ≤ ‖LFunction χ a‖ * ‖riemannZeta a‖ := by
  have hs : 1 < (a:ℂ).re := by simpa using ha
  have hh := LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have he := LSeries.mul_mu_eq_one χ hs
  rw [LFunction_eq_LSeries χ hs]
  calc
    (1:ℝ) = ‖LSeries (fun n : ℕ => (χ n : ℂ)) a‖ * ‖LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (μ n : ℂ))) a‖ := by rw [← norm_mul,he,norm_one]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hh.hasSum.norm_le_of_bounded (absolute ha) ?_)
        (norm_nonneg _)
      intro n
      refine norm_term_le _ ?_
      rw [Pi.mul_apply,Pi.one_apply,norm_one,norm_mul]
      refine mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) ?_
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

end BPSW.SieveInverse
end

/- Adapted from BPSW.SieveLog in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Topology
open Metric

namespace BPSW.SieveLog

variable {f : ℂ → ℂ} {c : ℂ} {r K : ℝ}

set_option maxHeartbeats 600000 in
private theorem normalized (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ G : ℂ → ℂ, G c = 0 ∧ (∀ z ∈ ball c r, HasDerivAt G (logDeriv f z) z) ∧
      ∀ z ∈ ball c r, f z = f c * Complex.exp (G z) := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c r) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨G,h0,hG⟩ := hd.isExactOn_ball.with_val_at c 0
  refine ⟨G,h0,hG,?_⟩
  let g := fun z => Complex.exp (G z)
  have hg (z) (hz : z ∈ ball c r) : HasDerivAt g (g z * logDeriv f z) z :=
    (hG z hz).cexp
  have hgn (z) (_ : z ∈ ball c r) : g z ≠ 0 := Complex.exp_ne_zero _
  have he : Set.EqOn (logDeriv f) (logDeriv g) (ball c r) := by
    intro z hz
    rw [logDeriv_apply g, (hg z hz).deriv, mul_div_cancel_left₀ _ (hgn z hz)]
  obtain ⟨a,_,ha⟩ := (logDeriv_eqOn_iff hf
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    isOpen_ball (convex_ball c r).isPreconnected hgn hne).mp he
  have hac : f c = a := by
    simpa [g,h0] using ha (mem_ball_self hr)
  intro z hz
  rw [hac]
  exact ha hz

set_option maxHeartbeats 600000 in
theorem cauchy (hr : 0 < r) (hk : 0 < K) (hf : DifferentiableOn ℂ f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0)
    (hb : ∀ z ∈ ball c r, ‖f z‖ ≤ Real.exp K * ‖f c‖) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv f) c‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) := by
  obtain ⟨G,h0,hG,he⟩ := normalized hr hf hne
  have hd : DifferentiableOn ℂ G (ball c r) :=
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  have ht (z) (hz : z ∈ ball 0 r) : z + c ∈ ball c r := by
    simpa [mem_ball,dist_eq_norm] using hz
  have hp (z) (hz : z ∈ ball 0 r) : (G (z+c)).re ≤ K := by
    have hh := hb _ (ht z hz)
    rw [he _ (ht z hz),norm_mul,Complex.norm_exp,mul_comm] at hh
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right hh
      (norm_pos_iff.mpr (hne c (mem_ball_self hr))))
  have heq : logDeriv f =ᶠ[nhds c] deriv G := by
    filter_upwards [ball_mem_nhds c hr] with z hz
    exact (hG z hz).deriv.symm
  rw [heq.iteratedDeriv_eq m, ← iteratedDeriv_succ']
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (by positivity)
    (hd.diffContOnCl_ball (closedBall_subset_ball (by linarith))) ?_
  intro z hz
  have hz0 : ‖z-c‖ = r/2 := mem_sphere_iff_norm.mp hz
  have hd' : DifferentiableOn ℂ (fun u => G (u+c)) (ball 0 r) :=
    hd.comp (differentiableOn_id.add_const c) (fun u hu => ht u hu)
  have hh := Complex.borelCaratheodory_zero hk hd' (fun {u} hu => hp u hu) hr
    (mem_ball_zero_iff.mpr (show ‖z-c‖ < r by linarith)) (by simp [h0])
  rw [sub_add_cancel,hz0] at hh
  refine hh.trans_eq ?_
  field_simp
  ring

end BPSW.SieveLog
end

/- Adapted from BPSW.SieveDivide in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Metric

namespace BPSW.SieveDivide

set_option maxHeartbeats 600000 in
structure Disk (f : ℂ → ℂ) (c : ℂ) (r M : ℝ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ f (ball c (4*r))
  bounded : ∀ z ∈ closedBall c (3*r), ‖f z‖ ≤ M
  center : f c ≠ 0
  side : ∀ z ∈ ball c r, f z = 0 → z.re ≤ c.re

variable {f : ℂ → ℂ} {c ρ : ℂ} {r M K : ℝ}

set_option maxHeartbeats 600000 in
theorem divide (h : Disk f c r M) (hρ : ρ ∈ ball c r) (hz : f ρ = 0) :
    ∃ g : ℂ → ℂ, Disk g c r M ∧ 2 * ‖f c‖ ≤ ‖g c‖ ∧
      logDeriv f c = (c-ρ)⁻¹ + logDeriv g c := by
  have hr := h.pos
  let d := dslope f ρ
  let g (z : ℂ) := (↑(2*r) : ℂ) * d z
  have hd : DifferentiableOn ℂ d (ball c (4*r)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds
      (ball_subset_ball (show r ≤ 4*r by linarith) hρ))).mpr h.diff
  have hg : DifferentiableOn ℂ g (ball c (4*r)) := hd.const_mul _
  have he (z : ℂ) : (z-ρ) * d z = f z := by
    simpa [d,smul_eq_mul,hz] using sub_smul_dslope f ρ z
  have hn (z : ℂ) : ‖g z‖ = 2*r*‖d z‖ := by
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he' (z : ℂ) : ‖z-ρ‖ * ‖d z‖ = ‖f z‖ := by rw [← norm_mul,he]
  have hc : 2 * ‖f c‖ ≤ ‖g c‖ := by
    rw [hn,← he' c,← mul_assoc]
    have ht : ‖c-ρ‖ < r := by rw [← dist_eq_norm,dist_comm]; exact hρ
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hc' : g c ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr h.center)) hc)
  refine ⟨g,⟨hr,hg,?_,hc',?_⟩,hc,?_⟩
  · intro z hz'
    have hcl := hg.diffContOnCl_ball (closedBall_subset_ball (show 3*r < 4*r by linarith))
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl ?_
      (by rw [closure_ball c (by positivity : 3*r ≠ 0)]; exact hz')
    intro w hw
    rw [frontier_ball c (by positivity : 3*r ≠ 0)] at hw
    have hu := h.bounded w (sphere_subset_closedBall hw)
    have ht := dist_triangle w ρ c
    rw [mem_sphere] at hw
    have hdist : dist ρ c < r := hρ
    rw [hn]
    refine le_trans ?_ ((he' w).le.trans hu)
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro z hm h0
    apply h.side z hm
    have ht : d z = 0 := (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast
      (show 2*r ≠ 0 by positivity))
    rw [← he,ht,mul_zero]
  · have hne : c - ρ ≠ 0 := (mul_ne_zero_iff.mp ((he c).symm ▸ h.center : (c-ρ)*d c ≠ 0)).1
    have hd0 : d c ≠ 0 := fun hh => h.center (by rw [← he,hh,mul_zero])
    have hfun : f = fun z => (z-ρ) * d z := funext fun z => (he z).symm
    have hg' : logDeriv g c = logDeriv d c :=
      logDeriv_const_mul c _ (by exact_mod_cast (show 2*r ≠ 0 by positivity))
    rw [hg', hfun]
    change logDeriv ((fun z : ℂ => z - ρ) * d) c = _
    rw [logDeriv_mul c hne hd0 (by fun_prop)
      (hd.differentiableAt (ball_mem_nhds c (by positivity)))]
    simp [logDeriv_apply,one_div]

set_option maxHeartbeats 600000 in
private theorem lower_aux (hK : 0 < K) (n : ℕ) (h : Disk f c r M)
    (hk : M ≤ Real.exp K * ‖f c‖) (hn : M < 2^n * ‖f c‖) :
    -(4*K/r) ≤ (logDeriv f c).re := by
  have hr := h.pos
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact False.elim (hn.not_ge (h.bounded c (mem_closedBall_self (by positivity))))
  | succ n ih =>
    by_cases hz : ∀ z ∈ ball c r, f z ≠ 0
    · have h0 := SieveLog.cauchy hr hK
        (h.diff.mono (ball_subset_ball (show r ≤ 4*r by linarith))) hz
        (fun z hz' => (h.bounded z (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith)) hz')).trans hk) 0
      rw [iteratedDeriv_zero] at h0
      norm_num at h0
      have hh := (Complex.abs_re_le_norm (logDeriv f c)).trans h0
      refine le_trans ?_ (abs_le.mp hh).1
      apply le_of_eq
      field_simp
      ring
    · push Not at hz
      obtain ⟨ρ,hρ,hzero⟩ := hz
      obtain ⟨g,hg,hc,he⟩ := divide h hρ hzero
      have hfg : ‖f c‖ ≤ ‖g c‖ := by linarith [norm_nonneg (f c)]
      have hn' : M < 2^n * ‖g c‖ := by
        rw [pow_succ,mul_assoc] at hn
        exact hn.trans_le (mul_le_mul_of_nonneg_left hc (by positivity))
      rw [he,Complex.add_re]
      refine le_add_of_nonneg_of_le ?_ (ih hg
        (hk.trans (mul_le_mul_of_nonneg_left hfg (Real.exp_pos K).le)) hn')
      rw [Complex.inv_re,Complex.sub_re]
      exact div_nonneg (sub_nonneg.mpr (h.side ρ hρ hzero)) (Complex.normSq_nonneg _)

set_option maxHeartbeats 600000 in
theorem lower (h : Disk f c r M) (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f c‖) :
    -(4*K/r) ≤ (logDeriv f c).re := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M / ‖f c‖) (by norm_num : (1:ℝ) < 2)
  exact lower_aux hK n h hk ((div_lt_iff₀ (norm_pos_iff.mpr h.center)).mp hn)

set_option maxHeartbeats 600000 in
theorem at_zero (h : Disk f c r M) (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f c‖)
    (hρ : ρ ∈ ball c r) (hz : f ρ = 0) :
    ((c-ρ)⁻¹).re - 4*K/r ≤ (logDeriv f c).re := by
  obtain ⟨g,hg,hc,he⟩ := divide h hρ hz
  have hfg : ‖f c‖ ≤ ‖g c‖ := by linarith [norm_nonneg (f c)]
  rw [he,Complex.add_re,sub_eq_add_neg]
  exact add_le_add le_rfl (lower hg hK
    (hk.trans (mul_le_mul_of_nonneg_left hfg (Real.exp_pos K).le)))

end BPSW.SieveDivide
end

/- Adapted from BPSW.SieveZero in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Metric BPSW.SieveDivide

namespace BPSW.SieveZero

set_option maxHeartbeats 600000 in
noncomputable def center (a : ℝ) : ℂ := 1 + ↑a

set_option maxHeartbeats 600000 in
noncomputable def score (f : ℂ → ℂ) (a : ℝ) := a * (logDeriv f (center a)).re

set_option maxHeartbeats 600000 in
def Near (f : ℂ → ℂ) (a : ℝ) := ∃ z ∈ closedBall (1:ℂ) (a/100), f z = 0

set_option maxHeartbeats 600000 in
structure Test (f : ℂ → ℂ) (a : ℝ) : Prop where
  lower : -(1/100) ≤ score f a
  zero : Near f a → 95/100 ≤ score f a

variable {a r M K : ℝ} {f : ℂ → ℂ} {ρ : ℂ}

set_option maxHeartbeats 600000 in
theorem dist_one (ha : 0 < a) : dist (center a) 1 = a := by
  simp [center,dist_eq_norm,abs_of_pos ha]

set_option maxHeartbeats 600000 in
private theorem near_bound (ha : 0 < a) (hρ : ρ ∈ closedBall (1:ℂ) (a/100)) :
    96/100 ≤ a * ((center a-ρ)⁻¹).re := by
  have ht := mem_closedBall.mp hρ
  have hu : ‖center a-ρ‖ ≤ a + a/100 := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans (add_le_add (dist_one ha).le ht)
  have hl : 99/100 * a ≤ (center a-ρ).re := by
    rw [dist_eq_norm] at ht
    have hh := (Complex.re_le_norm (ρ-1)).trans ht
    simp only [center,Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re] at hh ⊢
    linarith
  have hp : 0 < ‖center a-ρ‖ :=
    lt_of_lt_of_le (by positivity : 0 < 99/100*a)
      (hl.trans (Complex.re_le_norm _))
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ hp.le hu 2
  nlinarith only [he,mul_le_mul_of_nonneg_left hl ha.le,sq_nonneg a]

set_option maxHeartbeats 600000 in
theorem test (h : Disk f (center a) r M) (ha : 0 < a) (har : a+a/100 < r)
    (hK : 0 < K) (hk : M ≤ Real.exp K * ‖f (center a)‖)
    (hsize : a * (4*K/r) ≤ 1/100) : Test f a := by
  constructor
  · have hh := mul_le_mul_of_nonneg_left (lower h hK hk) ha.le
    unfold score
    linarith
  · rintro ⟨z,hz,h0⟩
    have hz' : z ∈ ball (center a) r := by
      rw [mem_ball,dist_comm]
      exact lt_of_le_of_lt ((dist_triangle_right _ _ _).trans
        (add_le_add (dist_one ha).le (mem_closedBall.mp hz))) har
    have hh := mul_le_mul_of_nonneg_left (at_zero h hK hk hz' h0) ha.le
    unfold score
    linarith only [hh,hsize,near_bound ha hz]

set_option maxHeartbeats 600000 in
theorem nonreal {g : ℂ → ℂ} {p : ℝ} (hf : Test f a) (hg : Test g a)
    (hp : -(11/10) ≤ p) (h : 3*p + 4*score f a + score g a ≤ 0) : ¬Near f a := by
  intro hn
  linarith only [hf.zero hn,hg.lower,hp,h]

set_option maxHeartbeats 600000 in
theorem unique {g j : ℂ → ℂ} {p : ℝ} (hf : Test f a) (hg : Test g a) (hj : Test j a)
    (hp : -(11/10) ≤ p) (h : p + score f a + score g a + score j a ≤ 0) :
    Near f a → ¬Near g a := by
  intro hn hm
  linarith only [hf.zero hn,hg.zero hm,hj.lower,hp,h]

set_option maxHeartbeats 600000 in
theorem moment (hn : ¬Near f a) {δ : ℝ} (hd : 0 < δ) (hr : 0 < r)
    (hδ : r + δ ≤ a/100) (hK : 0 < K)
    (hf : DifferentiableOn ℂ f (ball (center δ) r))
    (hb : ∀ z ∈ ball (center δ) r, ‖f z‖ ≤ Real.exp K * ‖f (center δ)‖) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv f) (center δ)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) := by
  refine SieveLog.cauchy hr hK hf ?_ hb m
  intro z hz h0
  apply hn
  refine ⟨z,mem_closedBall.mpr ?_,h0⟩
  exact (dist_triangle z (center δ) 1).trans
    ((add_le_add (mem_ball.mp hz).le (dist_one hd).le).trans hδ)

end BPSW.SieveZero
end

/- Adapted from BPSW.SieveLocal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Metric DirichletCharacter BPSW.SieveZero BPSW.SieveDivide

namespace BPSW.SieveLocal

set_option maxHeartbeats 600000 in
private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

set_option maxHeartbeats 600000 in
private theorem partial_of_nontrivial {m : ℕ} [NeZero m]
    (f : DirichletCharacter ℂ m) (hf : f ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, f (n : ZMod m)‖ ≤ (m : ℝ) := by
  refine PeriodRemainder.partial_le (fun n => f (n : ZMod m)) m (NeZero.pos m) ?_ ?_
    (fun n => f.norm_le_one _) N
  · intro n
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [sum_range_eq_sum_zmod f]
    exact MulChar.sum_eq_zero_of_ne_one hf

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {a K r : ℝ}

set_option maxHeartbeats 600000 in
theorem upper (hn : χ ≠ 1) (ha : 0 < a) (ha' : a ≤ 1) {z : ℂ}
    (hz : z ∈ closedBall (center a) (3/10)) : ‖LFunction χ z‖ ≤ 8*q := by
  refine SieveTaylor.upper hn (fun u v huv => SieveInterval.shift
    (fun n => χ (n : ZMod q)) (partial_of_nontrivial χ hn) huv.le) ?_
  have h : ‖center a-2‖ ≤ 1 := by
    have hh : center a - 2 = ↑(a-1:ℝ) := by unfold center; push_cast; ring
    rw [hh,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht := dist_triangle z (center a) 2
  simp only [dist_eq_norm] at ht
  linarith only [ht,h,mem_closedBall_iff_norm.mp hz]

set_option maxHeartbeats 600000 in
theorem ratio (χ : DirichletCharacter ℂ q) (ha : 0 < a)
    (hk : 8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K) :
    8*q ≤ Real.exp K * ‖LFunction χ (center a)‖ := by
  have hl := SieveInverse.lower χ (show 1 < 1+a by linarith)
  rw [Complex.ofReal_add,Complex.ofReal_one] at hl
  calc
    (8:ℝ)*q ≤ (8*q) * (‖LFunction χ (center a)‖ * ‖riemannZeta (center a)‖) :=
      le_mul_of_one_le_right (by positivity) hl
    _ = (8*q * ‖riemannZeta (center a)‖) * ‖LFunction χ (center a)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

set_option maxHeartbeats 600000 in
theorem test (hn : χ ≠ 1) (ha : 0 < a) (ha' : a ≤ 1/100) (hK : 0 < K)
    (hk : 8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K) (hsize : 4000*a*K ≤ 1) :
    Test (LFunction χ) a := by
  have hnz (z : ℂ) (hz : 1 < z.re) : LFunction χ z ≠ 0 := by
    rw [LFunction_eq_LSeries χ hz]
    exact LSeries_ne_zero_of_one_lt_re χ hz
  have hc : 1 < (center a).re := by simp [center,ha]
  refine SieveZero.test (r := 1/10) ?_ ha (by linarith) hK (ratio χ ha hk) (by linarith)
  refine ⟨by norm_num,(differentiable_LFunction hn).differentiableOn,
    fun z hz => upper hn ha (by linarith) ?_, hnz _ hc,?_⟩
  · norm_num at hz ⊢
    exact hz
  · intro z _ h
    exact (le_of_not_gt fun h' => hnz z h' h).trans hc.le

set_option maxHeartbeats 600000 in
theorem moment (hn : χ ≠ 1) (hzero : ¬Near (LFunction χ) a)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 < r) (hr' : r ≤ 3/10)
    (hda : r + d ≤ a/100) (hK : 0 < K)
    (hk : 8*q * ‖riemannZeta (center d)‖ ≤ Real.exp K) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (r/2)^(m+1) :=
  SieveZero.moment hzero hd hr hda hK (differentiable_LFunction hn).differentiableOn
    (fun _ hz => (upper hn hd hd' (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hr') hz)).trans (ratio χ hd hk)) m

end BPSW.SieveLocal
end

/- Adapted from BPSW.SieveTwist in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical  ArithmeticFunction
open LSeries DirichletCharacter BPSW.SievePeak BPSW.SieveZero

namespace BPSW.SieveTwist

variable {a : ℝ} {q m n : ℕ} [NeZero q] [NeZero m] [NeZero n]

set_option maxHeartbeats 600000 in
noncomputable def mass (a : ℝ) (n : ℕ) := a * (kernel (1+a) 0 n * Λ n)

set_option maxHeartbeats 600000 in
theorem nonneg (ha : 0 < a) (n : ℕ) : 0 ≤ mass a n := by
  unfold mass kernel
  positivity

set_option maxHeartbeats 600000 in
theorem series (χ : DirichletCharacter ℂ q) (ha : 0 < a) :
    HasSum (fun n : ℕ => mass a n * (χ (n : ZMod q)).re) (-score (LFunction χ) a) := by
  have hs : 1 < (center a).re := by simp [center,ha]
  have h := (LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  change HasSum _ (LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (center a)) at h
  rw [LSeries_twist_vonMangoldt_eq χ hs, ← deriv_LFunction_eq_deriv_LSeries χ hs,
    ← LFunction_eq_LSeries χ hs,neg_div,← logDeriv_apply] at h
  have hh := (Complex.hasSum_re h).mul_left a
  rw [Complex.neg_re,mul_neg] at hh
  refine hh.congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,mass]
  have he := BPSW.SieveTaylor.log_term ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (1+a) 0 (Nat.pos_of_ne_zero hn)
  rw [Function.iterate_zero_apply, Complex.ofReal_add, Complex.ofReal_one] at he
  unfold center mass
  rw [he,Pi.mul_apply]
  simp only [Complex.re_ofReal_mul,Complex.re_mul_ofReal]
  ring

set_option maxHeartbeats 600000 in
theorem principal (ha : 0 < a) : HasSum (mass a) (-score riemannZeta a) := by
  have h := series (1 : DirichletCharacter ℂ 1) ha
  rw [LFunction_modOne_eq] at h
  refine h.congr_fun ?_
  intro n
  simp [Subsingleton.eq_one (n : ZMod 1)]

set_option maxHeartbeats 600000 in
private theorem trig (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4*z.re + (z^2).re := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply] at ht
  rw [pow_two,Complex.mul_re]
  nlinarith only [ht,sq_nonneg (1+z.re)]

set_option maxHeartbeats 600000 in
theorem three (χ : DirichletCharacter ℂ q) (ha : 0 < a) :
    3 * score riemannZeta a + 4 * score (LFunction χ) a + score (LFunction (χ^2)) a ≤ 0 := by
  have hh := (((principal ha).mul_left (3:ℝ)).add
    ((series χ ha).mul_left (4:ℝ))).add (series (χ^2) ha)
  have he (n : ℕ) :
      0 ≤ 3 * mass a n + 4 * (mass a n * (χ (n : ZMod q)).re) +
        mass a n * ((χ^2) (n : ZMod q)).re := by
    rw [MulChar.pow_apply' _ two_ne_zero]
    linarith only [mul_nonneg (nonneg ha n) (trig _ (χ.norm_le_one (n : ZMod q)))]
  linarith only [hh.nonneg he]

set_option maxHeartbeats 600000 in
theorem four (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (ξ : DirichletCharacter ℂ q) (ha : 0 < a) (hχ : χ^2 = 1)
    (he : ∀ k : ℕ, ξ (k : ZMod q) = χ (k : ZMod m) * ψ (k : ZMod n)) :
    score riemannZeta a + score (LFunction χ) a + score (LFunction ψ) a +
      score (LFunction ξ) a ≤ 0 := by
  have hh := (((principal ha).add (series χ ha)).add (series ψ ha)).add (series ξ ha)
  have hu (k : ℕ) : 0 ≤ 1 + (χ (k : ZMod m)).re + (ψ (k : ZMod n)).re +
      (ξ (k : ZMod q)).re := by
    rw [he k]
    have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans (ψ.norm_le_one (k : ZMod n)))).1
    rcases (MulChar.isQuadratic_iff_sq_eq_one.mpr hχ) (k : ZMod m) with h|h|h <;>
      simp only [h,zero_mul,one_mul,neg_mul,Complex.neg_re,Complex.one_re,Complex.zero_re] <;>
      linarith
  have hw (k : ℕ) :
      0 ≤ mass a k + mass a k * (χ (k : ZMod m)).re + mass a k * (ψ (k : ZMod n)).re +
        mass a k * (ξ (k : ZMod q)).re := by
    linarith only [mul_nonneg (nonneg ha k) (hu k)]
  linarith only [hh.nonneg hw]

end BPSW.SieveTwist
end

/- Adapted from BPSW.SievePole in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Topology
open Metric DirichletCharacter BPSW.SieveZero

namespace BPSW.SievePole

set_option maxHeartbeats 600000 in
private noncomputable abbrev G := LFunctionTrivChar₁ 1

set_option maxHeartbeats 600000 in
private theorem g_one : G 1 = 1 := by simp [G,LFunctionTrivChar₁]

set_option maxHeartbeats 600000 in
private theorem pole {a : ℝ} (ha : 0 < a) :
    G (center a) = ↑a * riemannZeta (center a) ∧
    logDeriv G (center a) = logDeriv riemannZeta (center a) + (a:ℂ)⁻¹ := by
  have hn : center a ≠ 1 := by
    intro he
    have := dist_one ha
    rw [he,dist_self] at this
    exact ha.ne this
  have hz : riemannZeta (center a) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp [center,ha])
  have he : G (center a) = ↑a * riemannZeta (center a) := by
    unfold G LFunctionTrivChar₁
    rw [Function.update_of_ne hn,LFunctionTrivChar,LFunction_modOne_eq]
    simp [center]
  refine ⟨he,?_⟩
  rw [logDeriv_apply, logDeriv_apply, he, deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hn,
    LFunctionTrivChar,LFunction_modOne_eq,show center a - 1 = (a:ℂ) by simp [center]]
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

set_option maxHeartbeats 600000 in
theorem radius : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a < ε →
    a * ‖riemannZeta (center a)‖ ≤ 2 ∧ -(11/10) ≤ score riemannZeta a := by
  have hd : Differentiable ℂ G := differentiable_LFunctionTrivChar₁ 1
  have hc : ContinuousAt (logDeriv G) 1 :=
    (hd.contDiff.continuous_deriv le_rfl).continuousAt.div hd.continuous.continuousAt
      (by rw [g_one]; exact one_ne_zero)
  have hc0 : ContinuousAt center 0 := by unfold center; fun_prop
  have he : center 0 = 1 := by simp [center]
  have hc' : ContinuousAt (fun a => (logDeriv G (center a)).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((he.symm ▸ hc : ContinuousAt
      (logDeriv G) (center 0)).comp hc0)
  have hp : ContinuousAt (score G) 0 := continuousAt_id.mul hc'
  have hl : ∀ᶠ a : ℝ in nhds 0, -(1/10) < score G a :=
    hp.eventually (lt_mem_nhds (by norm_num [score]))
  have hhi : ∀ᶠ a : ℝ in nhds 0, ‖G (center a)‖ < 2 := by
    have h : ContinuousAt (fun a => ‖G (center a)‖) 0 :=
      (hd.continuous.continuousAt.comp hc0).norm
    exact h.eventually (gt_mem_nhds (by norm_num [he,g_one]))
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hl.and hhi)
  refine ⟨ε,hε,?_⟩
  intro a ha hεa
  obtain ⟨h1,h2⟩ := hb a (show a ∈ ball (0:ℝ) ε by simpa [abs_of_pos ha] using hεa)
  rw [(pole ha).1,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le] at h2
  refine ⟨h2.le,?_⟩
  unfold score at h1 ⊢
  rw [(pole ha).2,Complex.add_re,← Complex.ofReal_inv,Complex.ofReal_re,mul_add,
    mul_inv_cancel₀ ha.ne'] at h1
  linarith

end BPSW.SievePole
end

/- Adapted from BPSW.SieveCross in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.SieveCross

set_option maxHeartbeats 600000 in
theorem cross {m n : ℕ} [NeZero m] [NeZero n]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (h2 : χ^2 = 1)
    (hne : (⟨m,χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨n,ψ⟩) :
    ∃ ξ : DirichletCharacter ℂ (m*n), ξ ≠ 1 ∧
      ∀ k : ℕ, ξ (k : ZMod (m*n)) = χ (k : ZMod m) * ψ (k : ZMod n) := by
  letI : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let dm : m ∣ m*n := dvd_mul_right m n
  let dn : n ∣ m*n := dvd_mul_left n m
  let F : DirichletCharacter ℂ (m*n) := DirichletCharacter.changeLevel dm χ
  let G : DirichletCharacter ℂ (m*n) := DirichletCharacter.changeLevel dn ψ
  refine ⟨F * G, ?_, ?_⟩
  · intro h
    have hF2 : F * F = 1 := by
      change DirichletCharacter.changeLevel dm χ * DirichletCharacter.changeLevel dm χ = 1
      rw [← map_mul, ← pow_two, h2, map_one]
    have hFG : F = G := mul_left_cancel (hF2.trans h.symm)
    have hF : F.conductor = m := (χ.conductor_changeLevel dm).trans hχ
    have hG : G.conductor = n := (ψ.conductor_changeLevel dn).trans hψ
    have hm : m = n := hF.symm.trans ((congrArg DirichletCharacter.conductor hFG).trans hG)
    subst n
    have hEq : DirichletCharacter.changeLevel (dvd_mul_right m m) χ =
        DirichletCharacter.changeLevel (dvd_mul_right m m) ψ := hFG
    have hsame := DirichletCharacter.changeLevel_injective (dvd_mul_right m m) hEq
    exact hne (congrArg (fun ω : DirichletCharacter ℂ m =>
      (⟨m,ω⟩ : Σ r : ℕ, DirichletCharacter ℂ r)) hsame)
  · intro k
    by_cases hk : IsUnit (k : ZMod (m*n))
    · have hCoprime : IsCoprime (k : ℤ) ((m*n : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ _).mp hk)
      have hFk : F (k : ZMod (m*n)) = χ (k : ZMod m) := by
        simpa only [Int.cast_natCast] using χ.changeLevel_eq_cast_of_dvd' dm hCoprime
      have hGk : G (k : ZMod (m*n)) = ψ (k : ZMod n) := by
        simpa only [Int.cast_natCast] using ψ.changeLevel_eq_cast_of_dvd' dn hCoprime
      rw [MulChar.mul_apply, hFk, hGk]
    · rw [(F * G).map_nonunit hk]
      by_cases hkm : k.Coprime m
      · have hkn : ¬k.Coprime n := fun h =>
          hk ((ZMod.isUnit_iff_coprime _ _).mpr (hkm.mul_right h))
        rw [ψ.map_nonunit (fun h => hkn ((ZMod.isUnit_iff_coprime _ _).mp h)), mul_zero]
      · rw [χ.map_nonunit (fun h => hkm ((ZMod.isUnit_iff_coprime _ _).mp h)), zero_mul]

end BPSW.SieveCross
end

/- Adapted from BPSW.SievePage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical
open DirichletCharacter BPSW.SieveZero

namespace BPSW.SievePage

set_option maxHeartbeats 600000 in
abbrev Family := Σ n : ℕ, DirichletCharacter ℂ n

set_option maxHeartbeats 600000 in
def Exceptional (R : ℕ) (a : ℝ) (i : Family) : Prop :=
  1 < i.1 ∧ i.1 ≤ R ∧ i.2.IsPrimitive ∧
    ∃ _ : NeZero i.1, Near (LFunction i.2) a

set_option maxHeartbeats 600000 in
structure Single (R : ℕ) (a : ℝ) : Prop where
  quadratic : ∀ i, Exceptional R a i → i.2 ^ 2 = 1
  unique : ∀ i j, Exceptional R a i → Exceptional R a j → i = j

set_option maxHeartbeats 600000 in
structure Small (a : ℝ) : Prop where
  pos : 0 < a
  size : a ≤ 1/100
  zeta : a * ‖riemannZeta (center a)‖ ≤ 2
  score_le : -(11/10) ≤ score riemannZeta a

set_option maxHeartbeats 600000 in
theorem small : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a < ε → Small a := by
  obtain ⟨ε,hε,h⟩ := SievePole.radius
  refine ⟨min ε (1/100),by positivity,?_⟩
  intro a ha hl
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  exact ⟨ha,h2.le,h a ha h1 |>.1,h a ha h1 |>.2⟩

variable {a K d : ℝ} {R q : ℕ}

set_option maxHeartbeats 600000 in
private theorem sufficient (ha : Small a) (h : 16*q ≤ a * Real.exp K) :
    8*q * ‖riemannZeta (center a)‖ ≤ Real.exp K := by
  apply le_of_mul_le_mul_left _ ha.pos
  have hh := mul_le_mul_of_nonneg_left ha.zeta (by positivity : 0 ≤ (8:ℝ)*q)
  linarith only [hh,h]

set_option maxHeartbeats 600000 in
private theorem uniform [NeZero q] (ha : Small a) (hK : 0 < K) (hsize : 4000*a*K ≤ 1)
    (h : 16*(R:ℝ)^2 ≤ a * Real.exp K) (hq : q ≤ R^2)
    {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) : Test (LFunction χ) a := by
  refine SieveLocal.test hn ha.pos ha.size hK (sufficient ha (le_trans ?_ h)) hsize
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by norm_num)

set_option maxHeartbeats 600000 in
private theorem nonprincipal [NeZero q] {χ : DirichletCharacter ℂ q}
    (hi : χ.IsPrimitive) (hq : 1 < q) : χ ≠ 1 :=
  fun h => hq.ne' (hi.symm.trans (eq_one_iff_conductor_eq_one.mp h))

set_option maxHeartbeats 600000 in
theorem single (ha : Small a) (hK : 0 < K) (hsize : 4000*a*K ≤ 1)
    (h : 16*(R:ℝ)^2 ≤ a * Real.exp K) : Single R a := by
  have hr : R ≤ R^2 := by rw [pow_two]; nlinarith
  have hc : ∀ i, Exceptional R a i → i.2^2 = 1 := by
    rintro ⟨q,χ⟩ ⟨hq,hR,hi,hne,hz⟩
    change χ^2 = 1
    by_contra ht
    exact SieveZero.nonreal (uniform ha hK hsize h (hR.trans hr) (nonprincipal hi hq))
      (uniform ha hK hsize h (hR.trans hr) ht) ha.score_le (SieveTwist.three χ ha.pos) hz
  refine ⟨hc,?_⟩
  rintro ⟨m,χ⟩ ⟨n,ψ⟩ hχ hψ
  have h2 := hc _ hχ
  obtain ⟨hm,hmR,hmi,hme,hmz⟩ := hχ
  obtain ⟨hn,hnR,hni,hne,hnz⟩ := hψ
  change NeZero m at hme
  change NeZero n at hne
  change m ≤ R at hmR
  change n ≤ R at hnR
  have hmn : m*n ≤ R^2 := by rw [pow_two]; exact Nat.mul_le_mul hmR hnR
  by_contra hdiff
  obtain ⟨ξ,ht,he⟩ := SieveCross.cross χ ψ hmi hni h2 hdiff
  exact SieveZero.unique (uniform ha hK hsize h (hmR.trans hr) (nonprincipal hmi hm))
    (uniform ha hK hsize h (hnR.trans hr) (nonprincipal hni hn))
    (uniform ha hK hsize h hmn ht) ha.score_le (SieveTwist.four χ ψ ξ ha.pos h2 he) hmz hnz

set_option maxHeartbeats 600000 in
theorem moment (ha : Small a) (hd : Small d) (hd' : d ≤ a/200)
    (hK : 0 < K) (h : 16*(R:ℝ) ≤ d * Real.exp K)
    [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hR : q ≤ R) (hi : χ.IsPrimitive)
    (hgood : ¬Exceptional R a ⟨q,χ⟩) (m : ℕ) :
    ‖iteratedDeriv m (logDeriv (LFunction χ)) (center d)‖ ≤
      ((m+1).factorial : ℝ) * (2*K) / (a/400)^(m+1) := by
  have hp := ha.pos
  have hs := ha.size
  have hd0 := hd.size
  rw [show a/400 = a/200/2 by ring]
  exact SieveLocal.moment (nonprincipal hi hq)
    (fun hz => hgood ⟨hq,hR,hi,inferInstance,hz⟩)
    hd.pos (by linarith) (by positivity) (by linarith) (by linarith) hK
    (sufficient hd ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hR) (by norm_num : (0:ℝ) ≤ 16)).trans h)) m

end BPSW.SievePage
end

