import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band13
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
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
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


/- Upstream section SieveWindowNorm. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveWindowNorm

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

end FiveCycle.SieveWindowNorm
end

/- Upstream section SieveWindow. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveSpectral FiveCycle.SieveAverage FiveCycle.SievePrimitive FiveCycle.SieveHigh
open FiveCycle.MasterCrt

namespace FiveCycle.SieveWindow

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

end FiveCycle.SieveWindow
end

/- Upstream section SieveBands. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveSpectral FiveCycle.SieveAverage FiveCycle.SievePrimitive FiveCycle.SieveWindow
open FiveCycle.MasterCrt

namespace FiveCycle.SieveBands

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

end FiveCycle.SieveBands
end

/- Upstream section BoxSplit. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreError FiveCycle.BoxPrice FiveCycle.SievePrimitive FiveCycle.SieveBands

namespace FiveCycle.BoxSplit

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

end FiveCycle.BoxSplit
end

/- Upstream section SieveSmall. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveSpectral FiveCycle.SieveAverage FiveCycle.SievePrimitive FiveCycle.SieveBands

namespace FiveCycle.SieveSmall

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

end FiveCycle.SieveSmall
end

/- Upstream section SievePairs. -/
section
open scoped BigOperators ComplexConjugate Classical
open FiveCycle.SievePrimitive FiveCycle.SieveBands

namespace FiveCycle.SievePairs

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

end FiveCycle.SievePairs
end

/- Upstream section SieveLayer. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveLayer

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

end FiveCycle.SieveLayer
end

/- Upstream section SieveInterval. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveInterval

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

end FiveCycle.SieveInterval
end

/- Upstream section BoxSmall. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreError FiveCycle.BoxPrice FiveCycle.SievePrimitive FiveCycle.SieveBands
open FiveCycle.BoxSplit FiveCycle.BoxWeight

namespace FiveCycle.BoxSmall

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

end FiveCycle.BoxSmall
end

/- Upstream section BoxCharge. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreError FiveCycle.BoxPrice FiveCycle.SievePrimitive FiveCycle.SieveBands
open FiveCycle.BoxSplit

namespace FiveCycle.BoxCharge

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

end FiveCycle.BoxCharge
end

/- Upstream section SieveGram. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.SieveGram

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

end FiveCycle.SieveGram
end

/- Upstream section SieveCut. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveCut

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

end FiveCycle.SieveCut
end

/- Upstream section SieveBilinear. -/
section
open scoped BigOperators Classical ComplexConjugate
open FiveCycle.SievePrimitive FiveCycle.SieveBands FiveCycle.SieveCut

namespace FiveCycle.SieveBilinear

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

end FiveCycle.SieveBilinear
end

/- Upstream section BoxGram. -/
section
open scoped BigOperators Classical
open FiveCycle.SievePrimitive FiveCycle.SieveBands

namespace FiveCycle.BoxGram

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

end FiveCycle.BoxGram
end
