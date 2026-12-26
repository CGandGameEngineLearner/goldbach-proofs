import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band29
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field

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


/- Upstream section MinorRepresentative. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRepresentative

open FiveCycle.MinorAgreement FiveCycle.MinorEnvironment FiveCycle.MinorVisitedPrimes
open FiveCycle.MinorFrame FiveCycle.MinorLine FiveCycle.MinorPlace FiveCycle.MinorProjective
open FiveCycle.BandFamily
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b : ℕ}
variable {W : Finset (Place I P m)} {w : Env I P}

set_option maxHeartbeats 850000 in
def represents (W : Finset (Place I P m)) (w : Env I P) (z : ℕ → Vec) :=
  ∀ p ∈ support W, primitive (z p) ∧ ∀ h : p ∈ pool I P, w ⟨p,h⟩ = code p (z p)

set_option maxHeartbeats 850000 in
theorem choose (hw : agree W w) (hp : ∀ a ∈ W, primitive a.2) :
    ∃ z, represents W w z := by
  have h : ∀ p, ∃ v, p ∈ support W →
      primitive v ∧ ∀ h : p ∈ pool I P, w ⟨p,h⟩ = code p v := by
    intro p
    by_cases ht : p ∈ support W
    · obtain ⟨a,ha,i,j,rfl⟩ := mem_support.mp ht
      exact ⟨a.2,fun _ => ⟨hp _ ha,fun _ => hw a ha i j⟩⟩
    exact ⟨(0,0),fun h => (ht h).elim⟩
  exact ⟨fun p => (h p).choose,fun p => (h p).choose_spec⟩

set_option maxHeartbeats 850000 in
def lines (T : Finset ℕ) (z : ℕ → Vec) (u c : ℤ) :=
  ∀ p ∈ T, (p:ℤ) ∣ dot u c (z p)

set_option maxHeartbeats 850000 in
theorem lines_iff (hf : Family J b I P) (hw : agree W w)
    {z : ℕ → Vec} (hz : represents W w z) {u c : ℤ} (hc : primitive (u,c)) :
    agree W (actual I P u c) ↔ lines (support W) z u c := by
  rw [agree_iff hw]
  constructor
  · intro h p hp
    have ht := MinorAgreement.sub W hp
    rw [MinorProjective.line (MinorVisitedPrimes.prime hf hp) (hz p hp).1 hc,
      ← (hz p hp).2 ht]
    exact (h ⟨p,ht⟩ hp).symm
  intro p hp ht
  exact ((hz hp.val ht).2 hp.property |>.trans
    ((MinorProjective.line (MinorVisitedPrimes.prime hf ht) (hz hp.val ht).1 hc).mp
      (p hp.val ht))).symm

end FiveCycle.MinorRepresentative
end

/- Upstream section MinorLocalLine. -/
section
open scoped Classical

namespace FiveCycle.MinorLocalLine

set_option maxHeartbeats 850000 in
private def zeros {p : ℕ} [NeZero p] (α β : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun z => z.1*α + z.2*β = 0

set_option maxHeartbeats 850000 in
private theorem zero_card_left {p : ℕ} [NeZero p] [Fact p.Prime]
    (α β : ZMod p) (hα : α ≠ 0) : (zeros α β).card = p := by
  let f (d : ZMod p) := (-(d*β)/α, d)
  have hf : Function.Injective f := fun _ _ he => congrArg (fun z : ZMod p × ZMod p => z.2) he
  have he : zeros α β = Finset.univ.image f := by
    ext w
    simp only [zeros, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hw
      refine ⟨w.2, Prod.ext ?_ rfl⟩
      apply (div_eq_iff hα).mpr
      linear_combination -hw
    · rintro ⟨d, rfl⟩
      change (-(d*β)/α)*α+d*β = 0
      rw [div_mul_cancel₀ _ hα, neg_add_cancel]
  rw [he, Finset.card_image_of_injective _ hf, Finset.card_univ, ZMod.card]

set_option maxHeartbeats 850000 in
private theorem zero_card {p : ℕ} [NeZero p] [Fact p.Prime] (α β : ZMod p)
    (h : α ≠ 0 ∨ β ≠ 0) : (zeros α β).card = p := by
  rcases h with hα | hβ
  · exact zero_card_left α β hα
  · have he : (zeros α β).card = (zeros β α).card := by
      apply Finset.card_bijective Prod.swap Prod.swap_bijective
      intro x
      simp [zeros, add_comm]
    exact he.trans (zero_card_left β α hβ)

set_option maxHeartbeats 850000 in
theorem card {p : ℕ} (hp : p.Prime) (α β : ZMod p) (h : α ≠ 0 ∨ β ≠ 0) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1*α + z.2*β ≠ 0)).card =
      p*(p-1) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hh : p + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun z => z.1*α + z.2*β ≠ 0)).card = p*p := by
    have he := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (fun z => z.1*α + z.2*β = 0)
    change (zeros α β).card + _ = _ at he
    simpa only [zero_card α β h, Finset.card_univ, Fintype.card_prod, ZMod.card] using he
  rw [Nat.mul_sub, mul_one, ← hh, Nat.add_sub_cancel_left]

set_option maxHeartbeats 850000 in
private theorem solution {p : ℕ} [Fact p.Prime] (α β u c s d : ZMod p) (h : s*α+d*β ≠ 0) :
    ∃! t : ZMod p, (u+t*s)*α+(c+t*d)*β = 0 := by
  let A := u*α+c*β
  let B := s*α+d*β
  have hB : B ≠ 0 := h
  have he (t : ZMod p) : (u+t*s)*α+(c+t*d)*β = A+t*B := by unfold A B; ring
  refine ⟨-A/B, ?_, ?_⟩
  · simp only [he, div_mul_cancel₀ _ hB, add_neg_cancel]
  · intro t ht
    have ht' : A+t*B = 0 := by simpa only [he] using ht
    apply (eq_div_iff hB).mpr
    linear_combination ht'

set_option maxHeartbeats 850000 in
theorem exists_iff {p : ℕ} (hp : p.Prime) {α β u c s d : ZMod p}
    (h : α ≠ 0 ∨ β ≠ 0) (hd : u*d-s*c = 1) :
    (∃ t : ZMod p, (u+t*s)*α+(c+t*d)*β = 0) ↔ s*α+d*β ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨t, ht⟩ hb
    have ha : u*α+c*β = 0 := by
      linear_combination ht - t*hb
    have hα : α = 0 := by linear_combination d*ha - c*hb - α*hd
    have hβ : β = 0 := by linear_combination u*hb - s*ha - β*hd
    exact h.elim (fun hn => hn hα) (fun hn => hn hβ)
  · intro hne
    exact (solution α β u c s d hne).exists

set_option maxHeartbeats 850000 in
theorem exists_unique_iff {p : ℕ} (hp : p.Prime) {α β u c s d : ZMod p}
    (h : α ≠ 0 ∨ β ≠ 0) (hd : u*d-s*c = 1) :
    (∃! t : ZMod p, (u+t*s)*α+(c+t*d)*β = 0) ↔ s*α+d*β ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨fun he => (exists_iff hp h hd).mp he.exists, solution α β u c s d⟩

end FiveCycle.MinorLocalLine
end

/- Upstream section MinorResidues. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorResidues

set_option maxHeartbeats 850000 in
theorem dvd_iff (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) (x y : ℤ) :
    ((↑(∏ p ∈ T, p):ℤ) ∣ x-y) ↔ ∀ p ∈ T, (x:ZMod p) = (y:ZMod p) := by
  constructor
  · intro hd p hp
    have hp' : (p:ℤ) ∣ x-y :=
      (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun q => q) hp)).trans hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) p).mpr hp'
    simpa only [Int.cast_sub, sub_eq_zero] using hz
  · intro hz
    apply Int.natCast_dvd.mpr
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ht p hp) (ht q hq)).mpr hne)
    · intro p hp
      apply Int.natCast_dvd.mp
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      rw [Int.cast_sub, hz p hp, sub_self]

set_option maxHeartbeats 850000 in
private def reduce (T : Finset ℕ) : Fin (∏ p ∈ T, p) → ((p : ↥T) → ZMod p.val) :=
  fun i p => (i.val : ZMod p.val)

set_option maxHeartbeats 850000 in
private theorem reduce_injective (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    Function.Injective (reduce T) := by
  intro i j he
  have hd : (↑(∏ p ∈ T, p):ℤ) ∣ (i.val:ℤ)-j.val := by
    apply (dvd_iff T ht _ _).mpr
    intro p hp
    simpa only [reduce, Int.cast_natCast] using congrFun he ⟨p,hp⟩
  by_contra hn
  have hnZ : (i.val:ℤ)-j.val ≠ 0 := by
    intro hz
    apply hn
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp hz)
  have ha := Nat.le_of_dvd (Int.natAbs_pos.mpr hnZ) (Int.natCast_dvd.mp hd)
  have hi := i.isLt
  have hj := j.isLt
  have hb : |(i.val:ℤ)-j.val| < (↑(∏ p ∈ T, p):ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  apply (not_lt_of_ge ha)
  apply Int.ofNat_lt.mp
  rwa [Int.natCast_natAbs]

set_option maxHeartbeats 850000 in
private theorem reduce_bijective (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    Function.Bijective (reduce T) := by
  letI : ∀ p : ↥T, NeZero p.val := fun p => ⟨(ht p.val p.property).ne_zero⟩
  apply (Fintype.bijective_iff_injective_and_card (reduce T)).mpr
  refine ⟨reduce_injective T ht, ?_⟩
  rw [Fintype.card_fin, Fintype.card_pi]
  simp only [ZMod.card]
  exact (Finset.prod_coe_sort T (fun p : ℕ => p)).symm

set_option maxHeartbeats 850000 in
noncomputable def e (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    Fin (∏ p ∈ T, p) ≃ ((p : ↥T) → ZMod p.val) :=
  Equiv.ofBijective (reduce T) (reduce_bijective T ht)

set_option maxHeartbeats 850000 in
@[simp] theorem e_apply (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime)
    (i : Fin (∏ p ∈ T, p)) (p : ↥T) : e T ht i p = (i.val : ZMod p.val) :=
  rfl

set_option maxHeartbeats 850000 in
theorem surjective (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    Function.Surjective (fun (x : ℤ) (p : ↥T) => (x : ZMod p.val)) := by
  intro a
  obtain ⟨i, hi⟩ := (e T ht).surjective a
  refine ⟨(i.val:ℤ), ?_⟩
  funext p
  simpa only [e_apply, Int.cast_natCast] using congrFun hi p

end FiveCycle.MinorResidues
end

/- Upstream section MinorShift. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorShift

open FiveCycle.MinorLine FiveCycle.MinorRepresentative FiveCycle.MinorFrame
variable {T : Finset ℕ} {z : ℕ → Vec} {u c s d : ℤ}

set_option maxHeartbeats 850000 in
def allowed (T : Finset ℕ) (z : ℕ → Vec) (s d : ℤ) :=
  ∀ p ∈ T, ¬(p:ℤ) ∣ dot s d (z p)

set_option maxHeartbeats 850000 in
theorem nonzero {p : ℕ} (hp : p.Prime) {v : Vec} (hv : primitive v) :
    (v.1:ZMod p) ≠ 0 ∨ (v.2:ZMod p) ≠ 0 := by
  by_contra! he
  have hd := Nat.dvd_gcd
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he.1))
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he.2))
  rw [show v.1.natAbs.gcd v.2.natAbs = 1 from hv] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

set_option maxHeartbeats 850000 in
private theorem completion (p : ℕ) (h : u*d-s*c=1) :
    (u:ZMod p)*d-(s:ZMod p)*c = 1 := by
  exact_mod_cast congrArg (fun x : ℤ => (x:ZMod p)) h

set_option maxHeartbeats 850000 in
private theorem at_prime {p : ℕ} {t : ℤ} (v : Vec) :
    (p:ℤ) ∣ dot (u+t*s) (c+t*d) v ↔
    ((u:ZMod p)+(t:ZMod p)*s)*v.1+((c:ZMod p)+(t:ZMod p)*d)*v.2 = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [dot,Int.cast_add,Int.cast_mul]

set_option maxHeartbeats 850000 in
private theorem lower {p : ℕ} (v : Vec) :
    (¬(p:ℤ) ∣ dot s d v) ↔ (s:ZMod p)*v.1+(d:ZMod p)*v.2 ≠ 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [dot,Int.cast_add,Int.cast_mul,ne_eq]

set_option maxHeartbeats 850000 in
theorem exists_iff (ht : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, primitive (z p))
    (h : u*d-s*c=1) :
    (∃ t : ℤ, lines T z (u+t*s) (c+t*d)) ↔ allowed T z s d := by
  constructor
  · rintro ⟨t,he⟩ p hp
    rw [lower]
    exact (MinorLocalLine.exists_iff (ht p hp) (nonzero (ht p hp) (hz p hp))
      (completion p h)).mp ⟨t,(at_prime _).mp (he p hp)⟩
  intro ha
  have sol (p : ↥T) := (MinorLocalLine.exists_iff (ht _ p.property)
    (nonzero (ht _ p.property) (hz _ p.property)) (completion p.val h)).mpr
    ((lower _).mp (ha _ p.property))
  obtain ⟨t,he⟩ := MinorResidues.surjective T ht (fun p => (sol p).choose)
  refine ⟨t,fun p hp => (at_prime _).mpr ?_⟩
  rw [show (t:ZMod p) = (sol ⟨p,hp⟩).choose from congrFun he ⟨p,hp⟩]
  exact (sol ⟨p,hp⟩).choose_spec

set_option maxHeartbeats 850000 in
theorem period (ht : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, primitive (z p))
    (h : u*d-s*c=1) {r : ℤ} (hr : lines T z (u+r*s) (c+r*d)) (t : ℤ) :
    lines T z (u+t*s) (c+t*d) ↔ (↑(∏ p ∈ T,p):ℤ) ∣ t-r := by
  rw [MinorResidues.dvd_iff T ht]
  constructor
  · intro he p hp
    have hs := (exists_iff ht hz h).mp ⟨r,hr⟩
    have hu := (MinorLocalLine.exists_unique_iff (ht p hp) (nonzero (ht p hp) (hz p hp))
      (completion p h)).mpr ((lower _).mp (hs p hp))
    exact hu.unique ((at_prime _).mp (he p hp)) ((at_prime _).mp (hr p hp))
  intro he p hp
  rw [at_prime,he p hp]
  exact (at_prime _).mp (hr p hp)

end FiveCycle.MinorShift
end

/- Upstream section MinorResiduePairs. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorResiduePairs

set_option maxHeartbeats 850000 in
theorem card (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime)
    (α β : (p : ℕ) → ZMod p) (h : ∀ p ∈ T, α p ≠ 0 ∨ β p ≠ 0) :
    ((Finset.univ : Finset (Fin (∏ p ∈ T, p) × Fin (∏ p ∈ T, p))).filter
      (fun z => ∀ p ∈ T, (z.1.val : ZMod p)*α p+(z.2.val : ZMod p)*β p ≠ 0)).card =
      ∏ p ∈ T, p*(p-1) := by
  letI : ∀ p : ↥T, NeZero p.val := fun p => ⟨(ht p.val p.property).ne_zero⟩
  let M := ∏ p ∈ T, p
  let crt := MinorResidues.e T ht
  let f : Fin M × Fin M ≃ ((p : ↥T) → ZMod p.val × ZMod p.val) :=
    { toFun := fun z p => (crt z.1 p, crt z.2 p)
      invFun := fun X => (crt.symm (fun p => (X p).1), crt.symm (fun p => (X p).2))
      left_inv := fun z => Prod.ext (crt.symm_apply_apply z.1) (crt.symm_apply_apply z.2)
      right_inv := by
        intro X
        funext p
        exact Prod.ext (congrFun (crt.apply_symm_apply (fun q => (X q).1)) p)
          (congrFun (crt.apply_symm_apply (fun q => (X q).2)) p) }
  let choices (p : ↥T) : Finset (ZMod p.val × ZMod p.val) :=
    Finset.univ.filter (fun w => w.1*α p.val+w.2*β p.val ≠ 0)
  calc
    _ = (Fintype.piFinset choices).card := by
      apply Finset.card_equiv f
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, choices]
      constructor
      · intro hz p
        change crt z.1 p * α p.val + crt z.2 p * β p.val ≠ 0
        simpa only [crt, MinorResidues.e_apply] using hz p.val p.property
      · intro hz p hp
        have hh := hz ⟨p,hp⟩
        change crt z.1 ⟨p,hp⟩ * α p + crt z.2 ⟨p,hp⟩ * β p ≠ 0 at hh
        simpa only [crt, MinorResidues.e_apply] using hh
    _ = ∏ p : ↥T, (choices p).card := Fintype.card_piFinset _
    _ = ∏ p : ↥T, p.val*(p.val-1) := Finset.prod_congr rfl fun p _ =>
      MinorLocalLine.card (ht p.val p.property) (α p.val) (β p.val) (h p.val p.property)
    _ = _ := Finset.prod_coe_sort T (fun p => p*(p-1))

end FiveCycle.MinorResiduePairs
end

/- Upstream section MinorRowMean. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRowMean

open FiveCycle.MinorShift FiveCycle.MinorLine FiveCycle.MinorFrame

set_option maxHeartbeats 850000 in
def modN (T : Finset ℕ) := ∏ p ∈ T, p
set_option maxHeartbeats 850000 in
noncomputable def sigma (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1-1/(p:ℝ)^2)
set_option maxHeartbeats 850000 in
noncomputable def row (T : Finset ℕ) (z : ℕ → Vec) (s d : ℕ) : ℝ :=
  if allowed T z s d then 1/(modN T:ℝ) else 0
set_option maxHeartbeats 850000 in
noncomputable def avg (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i : Fin m, f i.val) / m

variable {T : Finset ℕ} {z : ℕ → Vec}

set_option maxHeartbeats 850000 in
theorem bounds (T : Finset ℕ) (z : ℕ → Vec) (s d : ℕ) :
    0 ≤ row T z s d ∧ row T z s d ≤ 1/(modN T:ℝ) := by
  unfold row
  split <;> constructor <;> first | exact le_rfl | positivity

set_option maxHeartbeats 850000 in
theorem count (ht : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, primitive (z p)) :
    ((Finset.univ : Finset (Fin (modN T) × Fin (modN T))).filter
      (fun x => allowed T z x.1.val x.2.val)).card = ∏ p ∈ T, p*(p-1) := by
  have hh := MinorResiduePairs.card T ht (fun p => (z p).1) (fun p => (z p).2)
    (fun p hp => MinorShift.nonzero (ht p hp) (hz p hp))
  unfold modN
  refine Eq.trans ?_ hh
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter,allowed,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    dot,Int.cast_add,Int.cast_mul,Int.cast_natCast,ne_eq]

set_option maxHeartbeats 850000 in
private theorem local_calc {p : ℕ} (hp : p.Prime) :
    ↑(p*(p-1):ℕ) * (1/(p:ℝ)) / p / p =
      (1-1/(p:ℝ)^2)*(1/((p:ℝ)+1)) := by
  have hn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
  field_simp
  ring

set_option maxHeartbeats 850000 in
theorem value (ht : ∀ p ∈ T, p.Prime) (hz : ∀ p ∈ T, primitive (z p)) :
    avg (modN T) (fun s => avg (modN T) (row T z s)) =
      sigma T * ∏ p ∈ T, (1/((p:ℝ)+1)) := by
  have e : (∑ s : Fin (modN T), ∑ d : Fin (modN T), row T z s.val d.val) =
      ↑(∏ p ∈ T, p*(p-1):ℕ) * (1/(modN T:ℝ)) := by
    rw [← Fintype.sum_prod_type' (fun s d : Fin (modN T) => row T z s.val d.val)]
    simp only [row,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count ht hz]
  unfold avg
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,e]
  simp only [sigma,modN,Nat.cast_prod,div_eq_mul_inv,← Finset.prod_inv_distrib,one_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  simpa only [div_eq_mul_inv,one_mul] using local_calc (ht p hp)

end FiveCycle.MinorRowMean
end

/- Upstream section MinorRowLaw. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRowLaw

open FiveCycle.MinorLine FiveCycle.MinorShift FiveCycle.MinorRowMean
variable {T : Finset ℕ} {z : ℕ → Vec} {e s d : ℕ}

set_option maxHeartbeats 850000 in
theorem pos (ht : ∀ p ∈ T, p.Prime) : 0 < modN T :=
  Finset.prod_pos fun p hp => (ht p hp).pos

set_option maxHeartbeats 850000 in
private theorem equal {r k : ℕ}
    (hs : ∀ p ∈ T, (s:ZMod p) = r) (hd : ∀ p ∈ T, (d:ZMod p) = k) :
    row T z s d = row T z r k := by
  have h : allowed T z s d ↔ allowed T z r k := by
    unfold allowed
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,dot,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,hs p hp,hd p hp]
  simp only [row,h]

set_option maxHeartbeats 850000 in
private theorem per (T : Finset ℕ) (s : ℕ) (p : ℕ) (hp : p ∈ T) :
    ((s+modN T:ℕ):ZMod p) = s := by
  rw [modN,Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr
    (Finset.dvd_prod_of_mem (fun x => x) hp : p ∣ modN T),add_zero]

set_option maxHeartbeats 850000 in
theorem left (T : Finset ℕ) (z : ℕ → Vec) (s d : ℕ) :
    row T z (s+modN T) d = row T z s d :=
  equal (per T s) (fun _ _ => rfl)

set_option maxHeartbeats 850000 in
theorem right (T : Finset ℕ) (z : ℕ → Vec) (s d : ℕ) :
    row T z s (d+modN T) = row T z s d :=
  equal (fun _ _ => rfl) (per T d)

set_option maxHeartbeats 850000 in
theorem scale (ht : ∀ p ∈ T, p.Prime) (he : ∀ p ∈ T, ¬p ∣ e)
    (z : ℕ → Vec) (s d : ℕ) : row T z (e*s) (e*d) = row T z s d := by
  have h : allowed T z ↑(e*s) ↑(e*d) ↔ allowed T z s d := by
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    have hh : dot ↑(e*s) ↑(e*d) (z p) = (e:ℤ)*dot s d (z p) := by
      unfold dot
      push_cast
      ring
    rw [hh,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,(ht p hp).dvd_mul,
      or_iff_right (he p hp),Int.natCast_dvd]
  simp only [row,h]

set_option maxHeartbeats 850000 in
theorem zero {p : ℕ} (hp : p ∈ T) (hs : p ∣ s) (hd : p ∣ d) (z : ℕ → Vec) :
    row T z s d = 0 := by
  refine if_neg fun h => h p hp ?_
  exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hs) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)

end FiveCycle.MinorRowLaw
end

/- Upstream section MinorPrimitiveRows. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPrimitiveRows

open FiveCycle.MinorLine FiveCycle.MinorFrame FiveCycle.MinorRowMean FiveCycle.MinorScaledRows
open FiveCycle.MinorSieveError FiveCycle.MinorSieveSum FiveCycle.MinorRowsBound

set_option maxHeartbeats 850000 in
def allP (V : ℕ) := (Finset.Icc 1 (2*V)).filter Nat.Prime
set_option maxHeartbeats 850000 in
noncomputable def kappa (V : ℕ) := sigma (allP V)
set_option maxHeartbeats 850000 in
noncomputable def rho (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1/((p:ℝ)+1))
set_option maxHeartbeats 850000 in
noncomputable def prim (V : ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∑ x ∈ rows V 1, if x.1.Coprime x.2 then term V 1 B F x else 0

variable {V R : ℕ} {T : Finset ℕ} {z : ℕ → Vec} {F : ℝ → ℝ → ℝ}

set_option maxHeartbeats 850000 in
private theorem prime {p : ℕ} (hp : p ∈ allP V) : p.Prime := (Finset.mem_filter.mp hp).2

set_option maxHeartbeats 850000 in
private theorem sigma_bounds (ht : ∀ p ∈ T, p.Prime) : 0 ≤ sigma T ∧ sigma T ≤ 1 := by
  have h (p) (hp : p ∈ T) : 0 ≤ 1-1/(p:ℝ)^2 := by
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (ht p hp).one_le
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h1) |>.trans
      (by simp))
  exact ⟨Finset.prod_nonneg h,Finset.prod_le_one₀ h (fun _ _ => sub_le_self _ (by positivity))⟩

set_option maxHeartbeats 850000 in
theorem kappa_bounds (V : ℕ) : 0 ≤ kappa V ∧ kappa V ≤ 1 :=
  sigma_bounds fun _ hp => prime hp

set_option maxHeartbeats 850000 in
theorem coprime_sum (T : Finset ℕ) (z : ℕ → Vec) (F : ℝ → ℝ → ℝ) (V : ℕ) :
    prim V (row T z) F = clean V (allP V \ T) (row T z) F := by
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hc : x.1.Coprime x.2
  · have h : clear (allP V \ T) (x.1.gcd x.2) := by
      intro p hp hd
      rw [show x.1.gcd x.2 = 1 from hc] at hd
      exact (prime (Finset.mem_sdiff.mp hp).1).ne_one (Nat.dvd_one.mp hd)
    rw [if_pos hc,if_pos h]
  rw [if_neg hc]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hc
  obtain ⟨hs,hd⟩ := Nat.dvd_gcd_iff.mp hd
  by_cases ht : p ∈ T
  · simp only [term,MinorRowLaw.zero ht hs hd,mul_zero,zero_mul,ite_self]
  have hh := (MinorScaledRows.mem (by decide : 0 < 1) x).mp hx
  simp only [one_mul] at hh
  have ha : p ∈ allP V := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,
    (Nat.le_of_dvd (Nat.zero_lt_of_lt hh.1) hs).trans hh.2.1⟩,hp⟩
  rw [if_neg (show ¬clear (allP V \ T) (x.1.gcd x.2) from fun h =>
    h p (Finset.mem_sdiff.mpr ⟨ha,ht⟩) (Nat.dvd_gcd hs hd))]

set_option maxHeartbeats 850000 in
theorem estimate (hV : 0 < V) (hR : 0 < R) (ht : T ⊆ allP V)
    (hz : ∀ p ∈ T, primitive (z p)) (hf : ∀ a r, |F a r| ≤ 15)
    {I E : ℝ} (hi : |I| ≤ 15) (he : 0 ≤ E)
    (h : ∀ e, 0 < e → e ≤ R →
      |mass V e (row T z) F - avg (modN T) (fun s => avg (modN T) (row T z s))*I| ≤ E) :
    |prim V (row T z) F - kappa V*(I*rho T)| ≤ 2*E + 1/(R:ℝ)*60 := by
  have hp : ∀ p ∈ T, p.Prime := fun p h => prime (ht h)
  have hq : ∀ p ∈ allP V \ T, p.Prime := fun _ h => prime (Finset.mem_sdiff.mp h).1
  have hscale (U) (hu : U ∈ (allP V \ T).powerset) :
      ∀ s d, row T z (val U*s) (val U*d) = row T z s d := by
    refine MinorRowLaw.scale hp (fun p hpt hd => ?_) z
    have hpu : ∀ i ∈ U, i.Prime := fun i hi => hq i (Finset.mem_powerset.mp hu hi)
    have hv : 0 < val U := Finset.prod_pos fun i hi => (hpu i hi).pos
    have hh : p ∈ (val U).primeFactors := Nat.mem_primeFactors.mpr ⟨hp p hpt,hd,hv.ne'⟩
    rw [show (val U).primeFactors = U from Nat.primeFactors_prod hpu] at hh
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hu hh)).2 hpt
  have hb (s d) : |row T z s d| ≤ 1 := by
    obtain ⟨hl,hu⟩ := bounds T z s d
    rw [abs_of_nonneg hl]
    exact hu.trans (one_div_le_one_div_of_le zero_lt_one
      (by exact_mod_cast (show 1 ≤ modN T from MinorRowLaw.pos hp)) |>.trans (by simp))
  let a := avg (modN T) (fun s => avg (modN T) (row T z s))*I
  have ha : a = sigma T*rho T*I := by unfold a; rw [value hp hz]; rfl
  have hlo : 0 ≤ rho T := Finset.prod_nonneg fun _ _ => by positivity
  have hhi : rho T ≤ 1 := Finset.prod_le_one₀ (fun _ _ => by positivity)
    (fun p _ => by rw [div_le_iff₀ (by positivity)]; simp)
  have ha' : |a| ≤ 30 := by
    rw [ha,abs_mul,abs_of_nonneg (mul_nonneg (sigma_bounds hp).1 hlo)]
    exact (mul_le_mul (mul_le_mul (sigma_bounds hp).2 hhi hlo zero_le_one) hi
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hg := sieve hq hV hb hf hscale hR ha' he h
  have hh : sigma (allP V \ T) * a = kappa V*(I*rho T) := by
    rw [ha,kappa,show sigma (allP V) = sigma (allP V \ T)*sigma T from
      (Finset.prod_sdiff ht).symm]
    ring
  rw [coprime_sum,← hh]
  exact hg

end FiveCycle.MinorPrimitiveRows
end

/- Upstream section MinorRes. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRes

open FiveCycle.MinorMidpoint FiveCycle.MinorCase FiveCycle.MinorPower FiveCycle.MinorTarget
open FiveCycle.MinorPrimitiveRows FiveCycle.MinorVisitedPrimes
variable (d : Data)

set_option maxHeartbeats 850000 in
theorem threshold : 2^n d.b < res d := by
  have hn := (MinorBudget.base d.hb).1
  unfold res
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

set_option maxHeartbeats 850000 in
theorem square : (res d)^2 ≤ d.V := by
  refine le_trans ?_ d.box.short
  rw [res,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := d.sep; omega)

set_option maxHeartbeats 850000 in
theorem long : res d*d.V ≤ U d := by
  have h : res d ≤ 2^(2*d.k) :=
    Nat.pow_le_pow_right (by decide) (by have := d.sep; omega)
  have hh := (Nat.mul_le_mul_right _ h).trans d.box.long
  exact hh.trans (Nat.le_mul_of_pos_left _ (by positivity))

set_option maxHeartbeats 850000 in
theorem box : Z d ≤ res d := by
  have hn := (MinorBudget.base d.hb).1
  have hq := (MinorCase.len d).2
  have h : d.i + d.y ≤ n d.b := by
    have hi := d.dyad
    have hy := MinorMenu.band_size d.hf d.hy
    have hs := d.short
    rw [← MinorCase.size,mul_assoc,add_mul,one_mul] at hs
    omega
  have hh : H d ≤ 2^n d.b := by
    rw [H,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  have hq' : l d+1 ≤ 2^n d.b :=
    le_trans (by omega : l d+1 ≤ n d.b) (Nat.lt_two_pow_self).le
  change 8*(l d+1)*H d+2 ≤ _
  have hu := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hq') hh
  have he : 8*2^n d.b*2^n d.b = 2^(3+n d.b+n d.b) := by
    rw [pow_add,pow_add]; rfl
  rw [he] at hu
  have ht : 2 ≤ (2:ℕ)^(3+n d.b+n d.b) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ 3+n d.b+n d.b by omega)
  refine le_trans (Nat.add_le_add hu ht) ?_
  rw [← two_mul,← pow_succ',res]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

set_option maxHeartbeats 850000 in
theorem support_sub {W : Finset (Site d)}
    (hp : (∏ p ∈ support W,p) ≤ 2^((n d.b)^2)) : support W ⊆ allP d.V := by
  intro p h
  have ht (q) (hq : q ∈ support W) := MinorVisitedPrimes.prime d.hf hq
  have h1 := Nat.le_of_dvd (Finset.prod_pos fun q hq => (ht q hq).pos)
    (Finset.dvd_prod_of_mem (fun q => q) h)
  have h2 : 2^((n d.b)^2) ≤ d.V :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by have := d.sep; omega)).trans d.box.short
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(ht p h).one_le,(h1.trans (hp.trans h2)).trans (by omega)⟩,ht p h⟩

end FiveCycle.MinorRes
end

/- Upstream section MinorBezout. -/
section
namespace FiveCycle.MinorBezout

theorem exists_completion {s d : ℤ} (h : IsCoprime s d) :
    ∃ u c : ℤ, u*d-s*c = 1 := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, -a, by linear_combination hab⟩

theorem shift_eq {u c v b s d : ℤ}
    (hu : u*d-s*c = 1) (hv : v*d-s*b = 1) :
    v = u+(u*b-v*c)*s ∧ b = c+(u*b-v*c)*d := by
  constructor
  · linear_combination u*hv-v*hu
  · linear_combination c*hv-b*hu

theorem shift {u c v b s d : ℤ}
    (hu : u*d-s*c = 1) (hv : v*d-s*b = 1) :
    ∃ t : ℤ, v = u+t*s ∧ b = c+t*d :=
  ⟨u*b-v*c, shift_eq hu hv⟩

theorem coprime_iff (s d : ℕ) :
    s.Coprime d ↔ ∃ u c : ℤ, u*(d:ℤ)-(s:ℤ)*c = 1 := by
  constructor
  · intro h
    exact exists_completion h.isCoprime
  · rintro ⟨u, c, h⟩
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨-c, u, by linear_combination h⟩

theorem modEq_iff (s d v : ℕ) :
    v*d ≡ 1 [MOD s] ↔ ∃ c : ℤ, (v:ℤ)*d-(s:ℤ)*c = 1 := by
  rw [← Int.natCast_modEq_iff, Nat.cast_mul, Nat.cast_one,
    Int.modEq_comm, Int.modEq_iff_add_fac]
  simp only [sub_eq_iff_eq_add]

end FiveCycle.MinorBezout
end

/- Upstream section MinorCenter. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorCenter

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorAngleTest
open FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorPower
open FiveCycle.MinorSpatialScore FiveCycle.MinorAxis FiveCycle.MinorRes FiveCycle.MinorLine

set_option maxHeartbeats 850000 in
theorem pos (d : Data) : 0 < res d := by unfold res; positivity
set_option maxHeartbeats 850000 in
theorem center_eq {R : ℕ} (hr : 0 < R) (i : ℕ) : center R i = mid R i := by
  unfold center mid MinorHull.node
  push_cast
  field_simp

set_option maxHeartbeats 850000 in
theorem dot_eq (z : Vec) {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (dot s k z:ℝ) = s*tau z ((k:ℝ)/s) := by
  unfold dot tau
  push_cast
  field_simp

set_option maxHeartbeats 850000 in
theorem lower {y t : ℝ} (hy : 0 ≤ y) (hh : y ≤ 2) (hl : 1 < y*t) : 1/2 ≤ t := by
  by_contra! h
  nlinarith only [hh,hl,mul_le_mul_of_nonneg_left h.le hy]

variable {d : Data} {a : Site d}

set_option maxHeartbeats 850000 in
theorem check (ha : primitive a.2) {s k : ℕ} (hc : s.Coprime k) (hu : k ≤ s)
    (hs : 2*res d ≤ s) (ht : 1/2 ≤ tau a.2 ((k:ℝ)/s)) :
    MinorAngular.check 8000 d.b d.y s k a.1 a.2 ↔ testAt d a ((k:ℝ)/s) := by
  have hs' := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 2) (pos d)) hs
  obtain ⟨u,c,he⟩ := (MinorBezout.coprime_iff s k).mp hc
  have hbig : (↑(2^n d.b:ℕ):ℤ) < dot s k a.2 := by
    have hl : ((2^n d.b:ℕ):ℝ) < (dot s k a.2:ℝ) := by
      rw [dot_eq _ hs']
      have h1 : ((2^n d.b:ℕ):ℝ) < res d := by exact_mod_cast threshold d
      have h2 : 2*(res d:ℝ) ≤ s := by exact_mod_cast hs
      linarith only [h1,h2,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s)]
    exact_mod_cast hl
  have ht' : 1/2 ≤ MinorCompanion.tau a.2 (((k:ℤ):ℝ)/((s:ℤ):ℝ)) := by
    simp only [Int.cast_natCast]
    exact ht
  simpa only [Int.cast_natCast] using MinorAngleTest.test d a ha he
    (by exact_mod_cast hs') (Int.natCast_nonneg k) (by exact_mod_cast hu) ht' hbig

set_option maxHeartbeats 850000 in
theorem on_grid {t : Point} (hg : t ∈ grid (res d))
    {W : Finset (Site d)} (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    W ⊆ space d t ↔ allTests d W (mid (res d) t.1) (mid (res d) t.2.1) (mid (res d) t.2.2) := by
  obtain ⟨hy,hr⟩ := Finset.mem_product.mp (Finset.mem_product.mp hg).2
  obtain ⟨hy1,hy2⟩ := (edge (pos d) _).mp hy
  have hk := Finset.mem_range.mp hr
  have hc : (2*res d).Coprime (2*t.2.2+1) :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr ⟨_,rfl⟩,
      (Nat.coprime_two_left.mpr (show Odd (2*t.2.2+1) from ⟨_,rfl⟩)).pow_left _⟩
  have hmid : mid (res d) t.2.2 = (↑(2*t.2.2+1:ℕ):ℝ)/↑(2*res d:ℕ) :=
    (center_eq (pos d) _).symm
  rw [Finset.subset_iff]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  simp only [MinorMidpoint.space,Finset.mem_filter,hw ha,true_and,pass,center_eq (pos d)]
  apply and_congr_right
  intro hp
  have hl := lower (zero_lt_one.trans hy1).le hy2 hp.2.2.1
  rw [hmid] at hl ⊢
  exact check (Finset.mem_filter.mp (hw ha)).2.2 hc (by omega) le_rfl hl

end FiveCycle.MinorCenter
end

/- Upstream section MinorIdealSum. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorIdealSum

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open FiveCycle.MinorWord FiveCycle.MinorPath FiveCycle.MinorPaired FiveCycle.MinorPinned

set_option maxHeartbeats 850000 in
noncomputable def startVec (G : α → Prop) (x : α) : ℂ := if G x then 1 else 0

set_option maxHeartbeats 850000 in
noncomputable def power (E : Finset α) (R : Finset β) (s t : β → α)
    (G : α → Prop) (k : β → ℂ) (w : ℝ) (q : ℕ) :=
  energy E w ((act E (kernel R s t k))^[q] (startVec G))

set_option maxHeartbeats 850000 in
theorem expand (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (k : β → ℂ) (w : ℝ) (n : ℕ) :
    (power E R s t G k w (n+1):ℂ) =
      ∑ z ∈ pinned E R s t G n, amplitude w k z := by
  let out (p : Word β n) := coeff k p * startVec G (stop t p)
  have hh := sum_square E (paths E R s t n) w out (start s) (fun _ hp => start_mem hp)
  refine Eq.trans ?_ (hh.trans ?_)
  · simp only [power,energy,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MinorPath.iterate k _ n hx]
  rw [pinned,Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : G (stop t z.1) <;> by_cases h' : G (stop t z.2) <;>
    simp [amplitude,out,startVec,h,h']

end FiveCycle.MinorIdealSum
end

/- Upstream section MinorIdealMean. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorIdealMean

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open FiveCycle.MinorWord FiveCycle.MinorPaired FiveCycle.MinorPinned FiveCycle.MinorVisits FiveCycle.MinorIdealSum

set_option maxHeartbeats 850000 in
theorem average {γ : Type} (G : Finset γ) (D : γ → Finset α)
    (hd : ∀ g ∈ G, D g ⊆ E) (R : Finset β) (s t : β → α) (f : α → Prop)
    (n : ℕ) (k : β → ℂ) (w m : ℝ) :
    (∑ z ∈ pinned E R s t f n,
      (((((G.filter fun g => visits s t z ⊆ D g).card : ℝ) / m) : ℝ) : ℂ) * amplitude w k z) =
    (((∑ g ∈ G, power (D g) R s t f k w (n+1)) / m : ℝ) : ℂ) := by
  rw [Complex.ofReal_div,Complex.ofReal_sum]
  simp_rw [MinorIdealSum.expand]
  rw [MinorSwitch.swap G D hd,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_div,Complex.ofReal_natCast,div_eq_mul_inv,mul_right_comm]

set_option maxHeartbeats 850000 in
theorem small {γ δ : Type} (G : Finset γ) (O : Finset δ) (F : γ × δ → ℝ)
    {x y : ℝ} (hx : 0 < x) (ho : O.Nonempty) (hg : (G.card:ℝ) = 15*x)
    (hf : ∀ g ∈ G ×ˢ O, 0 ≤ F g)
    (h : ∀ a ∈ G, (∑ b ∈ O, F (a,b))*y ≤ O.card) :
    ‖(((∑ g ∈ G ×ˢ O, F g) / (x*O.card) : ℝ) : ℂ)‖*y ≤ 15 := by
  have hp : 0 < (O.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ho
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg hf)
    (mul_pos hx hp).le),div_mul_eq_mul_div,div_le_iff₀ (mul_pos hx hp),Finset.sum_product,
    Finset.sum_mul,← mul_assoc,← hg,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum h

end FiveCycle.MinorIdealMean
end

/- Upstream section MinorModel. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorModel

open FiveCycle.MinorCase FiveCycle.MinorTarget FiveCycle.MinorPlace FiveCycle.MinorEnvironment
open FiveCycle.MinorTemplate FiveCycle.MinorArray FiveCycle.MinorPower FiveCycle.MinorMidpoint
open FiveCycle.MinorNormal FiveCycle.MinorLabel FiveCycle.MinorIdealSum FiveCycle.PairTags

set_option maxHeartbeats 850000 in
noncomputable def omegaSet (d : Data) : Finset (Choice d) := Finset.univ

set_option maxHeartbeats 850000 in
noncomputable def den (d : Data) : ℝ := (res d:ℝ)^3*(omegaSet d).card

set_option maxHeartbeats 850000 in
noncomputable def freq (d : Data) (z : Sample d) : ℝ :=
  (jointCount (grid (res d) ×ˢ omegaSet d) (active d) (visitsOf d.r z) : ℝ) / den d

set_option maxHeartbeats 850000 in
noncomputable def edges (d : Data) : Finset (Arrow d.I d.P (width d.b)) :=
  arrows d.r (tags d.I d.P d.y) (2^d.y) d.i (clip (Z d))

set_option maxHeartbeats 850000 in
noncomputable def output (d : Data) (g : Point × Choice d) : ℝ :=
  power (active d g) (edges d) (source d.r) (target d.r) finish
    (factor d.b (2^d.y) d.i) (MinorFactor.mass d.I d.P (width d.b+1)) (l d+1)

set_option maxHeartbeats 850000 in
def Energy (d : Data) :=
  ∀ t ∈ grid (res d), (∑ w ∈ omegaSet d, output d (t,w)) * (d.b:ℝ)^(26*n d.b) ≤
    (omegaSet d).card

set_option maxHeartbeats 850000 in
def Accuracy (d : Data) := ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ Close d κ (freq d)

set_option maxHeartbeats 850000 in
theorem mean (d : Data) :
    (∑ z ∈ samples d, (freq d z:ℂ)*amp d.b d.y d.i z) =
      (((∑ g ∈ grid (res d) ×ˢ omegaSet d, output d g) / den d : ℝ) : ℂ) := by
  exact MinorIdealMean.average (grid (res d) ×ˢ omegaSet d) (active d)
    (fun g _ => MinorMidpoint.sub d g) (edges d) (source d.r) (target d.r) finish
    (l d) (factor d.b (2^d.y) d.i) (MinorFactor.mass d.I d.P (width d.b+1)) (den d)

set_option maxHeartbeats 850000 in
theorem small (d : Data) (he : Energy d) : Small d (freq d) := by
  have hw : 0 ≤ MinorFactor.mass d.I d.P (width d.b+1) :=
    div_nonneg zero_le_one (pow_nonneg (zero_le_one.trans (MinorVertex.one_le d.hf)) _)
  have hf (g : Point × Choice d) : 0 ≤ output d g := MinorAction.nonneg hw _ _
  unfold MinorCase.Small
  rw [mean]
  exact MinorIdealMean.small _ (omegaSet d) (output d)
    (by unfold res; positivity : 0 < (res d:ℝ)^3)
    ⟨fun _ => 0,Finset.mem_univ _⟩ (MinorMidpoint.card _) (fun g _ => hf g) he

end FiveCycle.MinorModel
end

/- Upstream section MinorFrequency. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFrequency

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorModel
open FiveCycle.MinorAgreement
variable (d : Data)

set_option maxHeartbeats 850000 in
noncomputable def grids (W : Finset (Site d)) :=
  (grid (res d)).filter fun t => W ⊆ space d t

set_option maxHeartbeats 850000 in
noncomputable def volume (W : Finset (Site d)) : ℝ :=
  ((grids d W).card:ℝ) / (res d:ℝ)^3

set_option maxHeartbeats 850000 in
theorem split (z : Sample d) :
    freq d z = volume d (visitsOf d.r z) *
      ((((omegaSet d).filter (agree (visitsOf d.r z))).card:ℝ) / (omegaSet d).card) := by
  let W := visitsOf d.r z
  have e : jointCount (grid (res d) ×ˢ omegaSet d) (active d) W =
      (grids d W ×ˢ (omegaSet d).filter (agree W)).card := by
    unfold jointCount
    apply congrArg Finset.card
    ext g
    simp only [grids,Finset.mem_product,Finset.mem_filter,Finset.subset_iff,active,
      agree,forall_and]
    tauto
  unfold freq den volume
  rw [e,Finset.card_product,Nat.cast_mul,div_mul_div_comm]

set_option maxHeartbeats 850000 in
theorem with_choice {z : Sample d} {w : Choice d} (hw : agree (visitsOf d.r z) w) :
    freq d z = volume d (visitsOf d.r z) * density (visitsOf d.r z) := by
  rw [split]
  exact congrArg (_ * ·) (MinorAgreement.fraction hw)

set_option maxHeartbeats 850000 in
theorem without_choice {z : Sample d} (hw : ¬∃ w, agree (visitsOf d.r z) w) :
    freq d z = 0 := by
  have h : (omegaSet d).filter (agree (visitsOf d.r z)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun w ha => hw ⟨w,(Finset.mem_filter.mp ha).2⟩
  rw [split,h,Finset.card_empty,Nat.cast_zero,zero_div,mul_zero]

end FiveCycle.MinorFrequency
end

/- Upstream section MinorInitialSupport. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorInitialSupport

open MinorArray (Arr Unique total)
open MinorPlace (Place)
open BandFamily (Family)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b : ℕ}

def slot (X : Arr I P m) (z : Fin m × ↥I) : ℕ := (X z.1 z.2).val

def slots (X : Arr I P m) : Finset ℕ := Finset.univ.image (slot X)

theorem support_singleton (x : Place I P m) :
    MinorVisitedPrimes.support {x} = slots x.1 := by
  exact Finset.singleton_biUnion

theorem slot_injective (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : Unique X) : Function.Injective (slot X) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ he
  change (X j i).val = (X k l).val at he
  have hil : i = l := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (BandFamily.disjoint hf hg i.property l.property hne)
      (X j i).property (he.symm ▸ (X k l).property)
  subst l
  exact Prod.ext (hu i (Subtype.ext he)) rfl

theorem card (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : Unique X) : (slots X).card = m*I.card := by
  rw [slots, Finset.card_image_of_injective _ (slot_injective hf hg X hu),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

theorem prod (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : Unique X) : (∏ p ∈ slots X, p) = total X := by
  rw [slots, Finset.prod_image (slot_injective hf hg X hu).injOn]
  exact Fintype.prod_prod_type (slot X)

theorem weight (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : Unique X) :
    (∏ p ∈ slots X, 1/((p:ℝ)+1)) ≤ 1/(total X:ℝ) := by
  calc
    _ ≤ ∏ p ∈ slots X, 1/(p:ℝ) := by
      refine Finset.prod_le_prod₀ (fun p _ => div_nonneg zero_le_one (by positivity)) ?_
      intro p hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      have hk : Nat.Prime (slot X k) := MinorTag.is_prime hf (X k.1) k.2
      exact one_div_le_one_div_of_le (by exact_mod_cast hk.pos)
        (le_add_of_nonneg_right zero_le_one)
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, prod hf hg X hu]

end FiveCycle.MinorInitialSupport
end

/- Upstream section MinorInitial. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorInitial

open MinorAction (energy)
open MinorIdealSum (startVec)
open MinorMidpoint (Point Site Choice space active)
open MinorModel (omegaSet)
open MinorEnvironment (observed)
open MinorNormal (finish)
open MinorTarget (width)
open MinorArray (Arr total)

theorem bound (d : MinorCase.Data) (t : Point) :
    (∑ ω ∈ omegaSet d, energy (active d (t,ω))
      (MinorFactor.mass d.I d.P (width d.b+1)) (startVec finish)) ≤
      ((omegaSet d).card:ℝ) := by
  let X := (space d t).filter finish
  let O := omegaSet d
  let w := MinorFactor.mass d.I d.P (width d.b+1)
  have hV : 0 ≤ MinorProb.V d.I d.P := zero_le_one.trans (MinorVertex.one_le d.hf)
  have hw : 0 ≤ w := div_nonneg zero_le_one (pow_nonneg hV _)
  have hO : 0 < (O.card:ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr
      (show O.Nonempty from ⟨fun _ => 0, Finset.mem_univ _⟩))
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  have huniq (a : Site d) (ha : a ∈ X) : MinorArray.Unique a.1 := by
    have hspace : a ∈ space d t := (Finset.mem_filter.mp ha).1
    have hbase : a ∈ MinorTemplate.base d.I d.P (width d.b+1) (MinorCase.Z d) :=
      (Finset.mem_filter.mp hspace).1
    exact (Finset.mem_filter.mp hbase).2.1
  have occurrence (a : Site d) (ha : a ∈ X) :
      ((O.filter (observed a)).card:ℝ) ≤ (O.card:ℝ)*(1/(total a.1:ℝ)) := by
    by_cases h : ∃ ω : Choice d, observed a ω
    · obtain ⟨ω, hω⟩ := h
      have hag : MinorAgreement.agree {a} ω := by
        intro x hx
        have he := Finset.mem_singleton.mp hx
        subst x
        exact hω
      have hset : O.filter (observed a) = O.filter (MinorAgreement.agree {a}) := by
        ext η
        simp only [Finset.mem_filter, MinorAgreement.agree, Finset.mem_singleton, forall_eq]
      have hfrac : ((O.filter (MinorAgreement.agree {a})).card:ℝ)/O.card =
          MinorAgreement.density {a} := MinorAgreement.fraction hag
      rw [← hset, MinorAgreement.density, MinorInitialSupport.support_singleton] at hfrac
      have hb := MinorInitialSupport.weight d.hf hg a.1 (huniq a ha)
      exact ((div_le_iff₀ hO).mp (hfrac.trans_le hb)).trans_eq (mul_comm _ _)
    · have hset : O.filter (observed a) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr
          (fun ω hω => h ⟨ω, (Finset.mem_filter.mp hω).2⟩)
      rw [hset, Finset.card_empty, Nat.cast_zero]
      positivity
  have occ_weighted (a : Site d) (ha : a ∈ X) :
      w*((O.filter (observed a)).card:ℝ) ≤ (O.card:ℝ)*MinorProb.prob a.1 := by
    refine (mul_le_mul_of_nonneg_left (occurrence a ha) hw).trans_eq ?_
    simp only [w, MinorFactor.mass, MinorProb.prob, ← div_div]
    ring
  have hprob : (∑ a ∈ X, MinorProb.prob a.1) ≤ 1 := by
    have hinj : Set.InjOn Prod.fst (X : Set (Site d)) := by
      intro a ha b hb he
      have hfa : a.2 = (1,0) := (Finset.mem_filter.mp ha).2
      have hfb : b.2 = (1,0) := (Finset.mem_filter.mp hb).2
      exact Prod.ext he (hfa.trans hfb.symm)
    calc
      _ = ∑ A ∈ X.image Prod.fst, MinorProb.prob A := by rw [Finset.sum_image hinj]
      _ ≤ ∑ A : Arr d.I d.P (width d.b+1), MinorProb.prob A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun A _ _ => div_nonneg zero_le_one
            (mul_nonneg (pow_nonneg hV _) (Nat.cast_nonneg (total A))))
      _ = 1 := MinorProb.mass d.hf _
  have henergy (ω : Choice d) : energy (active d (t,ω)) w (startVec finish) =
      w*∑ a ∈ X, if observed a ω then (1:ℝ) else 0 := by
    rw [MinorAction.energy]
    apply congrArg (w * ·)
    simp only [MinorMidpoint.active, X, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ho : observed a ω <;> by_cases hf : finish a <;>
      simp [startVec, ho, hf]
  calc
    _ = ∑ ω ∈ O, w*∑ a ∈ X, if observed a ω then (1:ℝ) else 0 :=
      Finset.sum_congr rfl fun ω _ => henergy ω
    _ = ∑ a ∈ X, w*((O.filter (observed a)).card:ℝ) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      apply congrArg (w * ·)
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ X, (O.card:ℝ)*MinorProb.prob a.1 := Finset.sum_le_sum occ_weighted
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hprob hO.le

end FiveCycle.MinorInitial
end

/- Upstream section MinorRealEvent. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRealEvent

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorModel
open FiveCycle.MinorAgreement FiveCycle.MinorEnvironment FiveCycle.MinorVisitedPrimes
open FiveCycle.MinorRoot FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorNormal
open FiveCycle.MinorPlace FiveCycle.MinorPower

set_option maxHeartbeats 850000 in
def zone (d : Data) (g : Root) (a : Site d) :=
  let x := (act g a.2).1
  let v := (act g a.2).2
  (U d:ℤ) ≤ x ∧ x ≤ ↑(16*U d:ℕ) ∧
  (d.V:ℤ) < v ∧ v ≤ ↑(2*d.V:ℕ) ∧
  ↑(total a.1 * d.L:ℕ) < x ∧ x ≤ ↑(total a.1 * (2*d.L):ℕ) ∧
  MinorAngular.check 8000 d.b d.y g.2.1 g.2.2 a.1 a.2

set_option maxHeartbeats 850000 in
noncomputable def realSet (d : Data) (g : Root) :=
  nodes 8000 d.b d.y d.L d.V (Z d) (U d) g d.I d.P (width d.b)

set_option maxHeartbeats 850000 in
noncomputable def complete (d : Data) (g : Root) := actual d.I d.P g.1 (c g)

set_option maxHeartbeats 850000 in
theorem limits (d : Data) : 0 < U d ∧ 0 < d.V := by
  obtain ⟨_,_,hl,hv⟩ := MinorCount.limits d.box
  have hp : 0 < d.L := lt_of_lt_of_le (by positivity) hl
  exact ⟨by unfold U; positivity,hv⟩

variable {d : Data} {g : Root}
set_option maxHeartbeats 850000 in
theorem mem (hg : g ∈ roots (U d) d.V) {a : Site d}
    (ha : a ∈ base d.I d.P (width d.b+1) (Z d)) :
    a ∈ realSet d g ↔ zone d g a ∧ observed a (complete d g) := by
  obtain ⟨hb,hu,hz⟩ := Finset.mem_filter.mp ha
  have hc := row_primitive (limits d).1 (limits d).2 hg
  unfold complete
  rw [observed_iff d.hf (le_trans (by decide : 1 ≤ 244) d.hg) hu hz hc]
  unfold realSet nodes
  rw [Finset.mem_filter]
  unfold places
  rw [Finset.mem_filter]
  simp only [hb, hu, hz, true_and, zone, act]
  tauto

set_option maxHeartbeats 850000 in
private theorem subset {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α}
    {f : α → Prop} {k : ℕ} {z : MinorWord.Word β k × MinorWord.Word β k}
    (h : z ∈ MinorPinned.pinned E R s t f k) : MinorVisits.visits s t z ⊆ E := by
  rw [MinorVisits.restrict (Finset.Subset.refl E)] at h
  exact (Finset.mem_filter.mp h).2

set_option maxHeartbeats 850000 in
theorem points {z : Sample d} (hz : z ∈ samples d) :
    visitsOf d.r z ⊆ base d.I d.P (width d.b+1) (Z d) :=
  subset (E:=base d.I d.P (width d.b+1) (Z d)) (R:=edges d)
    (s:=MinorLabel.source d.r) (t:=MinorLabel.target d.r) (f:=finish) (z:=z) hz

set_option maxHeartbeats 850000 in
theorem both (hg : g ∈ roots (U d) d.V) {W : Finset (Site d)}
    (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    W ⊆ realSet d g ↔ (∀ a ∈ W, zone d g a) ∧ agree W (complete d g) := by
  constructor
  · intro h
    exact ⟨fun a ha => ((mem hg (hw ha)).mp (h ha)).1,
      fun a ha => ((mem hg (hw ha)).mp (h ha)).2⟩
  rintro ⟨h,k⟩ a ha
  exact (mem hg (hw ha)).mpr ⟨h a ha,k a ha⟩

end FiveCycle.MinorRealEvent
end

/- Upstream section MinorDiscrepancy. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorDiscrepancy

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorModel
open FiveCycle.MinorAgreement FiveCycle.MinorEnvironment FiveCycle.MinorVisitedPrimes
open FiveCycle.MinorRoot FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorNormal
open FiveCycle.MinorPlace FiveCycle.MinorPower

open FiveCycle.MinorRealEvent FiveCycle.MinorRepresentative FiveCycle.MinorFrequency

set_option maxHeartbeats 850000 in
noncomputable def count (d : Data) (W : Finset (Site d)) (f : ℕ → MinorLine.Vec) :=
  ((roots (U d) d.V).filter fun g =>
    (∀ a ∈ W, zone d g a) ∧ lines (support W) f g.1 (c g)).card

variable {d : Data} {z : Sample d}

set_option maxHeartbeats 850000 in
private theorem joint {α γ : Type} (G : Finset γ) (D : γ → Finset α)
    (W : Finset α) (F : γ → Prop) [DecidablePred F]
    (h : ∀ g ∈ G, W ⊆ D g ↔ F g) :
    jointCount G D W = (G.filter F).card := by
  unfold jointCount
  exact congrArg Finset.card (Finset.filter_congr h)

set_option maxHeartbeats 850000 in
theorem tally_eq (hz : z ∈ samples d) {w : Choice d}
    (hw : agree (visitsOf d.r z) w) {f : ℕ → MinorLine.Vec}
    (hf : represents (visitsOf d.r z) w f) :
    tally 8000 d.b d.y d.i d.L d.V d.r z = count d (visitsOf d.r z) f := by
  refine joint (roots (U d) d.V) (realSet d) (visitsOf d.r z)
    (fun g => (∀ a ∈ visitsOf d.r z, zone d g a) ∧ lines (support (visitsOf d.r z)) f g.1 (c g)) ?_
  intro g hg
  rw [both hg (points hz),complete,lines_iff d.hf hw hf
    (row_primitive (limits d).1 (limits d).2 hg)]

set_option maxHeartbeats 850000 in
theorem empty (hz : z ∈ samples d) (hw : ¬∃ w, agree (visitsOf d.r z) w) :
    tally 8000 d.b d.y d.i d.L d.V d.r z = 0 := by
  have hh := joint (roots (U d) d.V) (realSet d) (visitsOf d.r z) (fun _ => False)
    (fun g hg => iff_false_intro fun hs => hw ⟨_,((both hg (points hz)).mp hs).2⟩)
  simp only [Finset.filter_false,Finset.card_empty] at hh
  exact hh

set_option maxHeartbeats 850000 in
def Estimate (d : Data) (κ : ℝ) :=
  ∀ W : Finset (Site d), W ⊆ base d.I d.P (width d.b+1) (Z d) →
    W.card ≤ 2*n d.b → (∏ p ∈ support W, p) ≤ 2^((n d.b)^2) →
    ∀ f : ℕ → MinorLine.Vec, (∀ p ∈ support W, primitive (f p)) →
    |(count d W f:ℝ) - ((U d:ℝ)*d.V)*κ*(volume d W*density W)| ≤ ((U d:ℝ)*d.V)*cost d

set_option maxHeartbeats 850000 in
theorem accuracy {κ : ℝ} (h : Estimate d κ) : Close d κ (freq d) := by
  intro z hz
  by_cases hw : ∃ w, agree (visitsOf d.r z) w
  · obtain ⟨w,hw⟩ := hw
    have hs := points hz
    obtain ⟨f,hf⟩ := MinorRepresentative.choose hw fun _ ha =>
      (Finset.mem_filter.mp (hs ha)).2.2
    have hc : (visitsOf d.r z).card ≤ 2*n d.b := by
      apply le_trans (MinorVisits.count _ _ _)
      have := (MinorCase.len d).2
      omega
    have hp := MinorVisitedPrimes.bound d.hf (visitsOf d.r z)
      (by rw [MinorCase.size]; exact d.short : 2*(width d.b+1)*MinorBand.R 8000 d.b d.I ≤ n d.b) hc
    rw [tally_eq hz hw hf,with_choice d hw]
    exact h _ hs hc hp f (fun p h => (hf p h).1)
  rw [empty hz hw,without_choice d hw,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
  unfold cost
  positivity

end FiveCycle.MinorDiscrepancy
end

/- Upstream section MinorAllowedProgression. -/
section
namespace FiveCycle.MinorAllowedProgression

open MinorLine (Vec)
open MinorFrame (primitive)
open MinorRepresentative (lines)

def H (T : Finset ℕ) (z : ℕ → Vec) (s d i : ℕ) : Prop :=
  ∃ c : ℤ, (i:ℤ)*d-(s:ℤ)*c = 1 ∧ lines T z i c

theorem allowed {T : Finset ℕ} {z : ℕ → Vec} {s d : ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) (hz : ∀ p ∈ T, primitive (z p))
    (hc : s.Coprime d) (ha : MinorShift.allowed T z s d) :
    ∃ r : ℤ, ∀ i : ℕ, H T z s d i ↔ (↑(s*MinorRowMean.modN T:ℕ):ℤ) ∣ (i:ℤ)-r := by
  obtain ⟨u, c, hu⟩ := (MinorBezout.coprime_iff s d).mp hc
  obtain ⟨a, ha'⟩ := (MinorShift.exists_iff ht hz hu).mpr ha
  let v := u+a*(s:ℤ)
  let b := c+a*(d:ℤ)
  have hv : v*(d:ℤ)-(s:ℤ)*b = 1 := by
    dsimp only [v, b]
    linear_combination hu
  have hvline : lines T z (v+0*(s:ℤ)) (b+0*(d:ℤ)) := by
    simpa only [zero_mul, add_zero] using (show lines T z v b from ha')
  have hperiod (t : ℤ) :
      lines T z (v+t*(s:ℤ)) (b+t*(d:ℤ)) ↔ (MinorRowMean.modN T:ℤ) ∣ t := by
    simpa only [sub_zero, MinorRowMean.modN] using MinorShift.period ht hz hv (r := 0) hvline t
  refine ⟨v, fun i => ?_⟩
  constructor
  · rintro ⟨c', hdet, hline⟩
    obtain ⟨t, hti, htc⟩ := MinorBezout.shift hv hdet
    have hdvd := (hperiod t).mp (by rwa [← hti, ← htc])
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    rw [Nat.cast_mul]
    linear_combination hti + (s:ℤ)*hk
  · rintro ⟨k, hk⟩
    let t := (MinorRowMean.modN T:ℤ)*k
    have hti : (i:ℤ) = v+t*(s:ℤ) := by
      rw [Nat.cast_mul] at hk
      dsimp only [t]
      linear_combination hk
    refine ⟨b+t*(d:ℤ), ?_, ?_⟩
    · rw [hti]
      linear_combination hv
    · rw [hti]
      exact (hperiod t).mpr ⟨k, rfl⟩

theorem not_allowed {T : Finset ℕ} {z : ℕ → Vec} {s d : ℕ}
    (ht : ∀ p ∈ T, Nat.Prime p) (hz : ∀ p ∈ T, primitive (z p))
    (hn : ¬ MinorShift.allowed T z s d) (i : ℕ) : ¬ H T z s d i := by
  rintro ⟨c, hdet, hline⟩
  apply hn
  exact (MinorShift.exists_iff ht hz hdet).mp
    ⟨0, by simpa only [zero_mul, add_zero] using hline⟩

end FiveCycle.MinorAllowedProgression
end

/- Upstream section MinorLongGrid. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorLongGrid

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorAngleTest
open FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorPower
open FiveCycle.MinorSpatialScore FiveCycle.MinorAxis FiveCycle.MinorRes FiveCycle.MinorLine

open FiveCycle.MinorCenter FiveCycle.MinorFrequency FiveCycle.MinorAxes

set_option maxHeartbeats 850000 in
def indices (R : ℕ) := Finset.Ico R (16*R)
set_option maxHeartbeats 850000 in
noncomputable def average (R : ℕ) (f : ℕ → ℝ) := 1/(R:ℝ)*∑ i ∈ indices R, f i

set_option maxHeartbeats 850000 in
theorem size (R : ℕ) : ((indices R).card:ℝ) = 15*R := by
  rw [indices,Nat.card_Ico,show 16*R-R=15*R by omega]
  push_cast
  rfl

set_option maxHeartbeats 850000 in
theorem approx {R : ℕ} (hr : 0 < R) {f g : ℕ → ℝ} {b e : ℝ}
    (h : ∀ i, |f i - b*g i| ≤ e) :
    |average R f - b*average R g| ≤ 15*e := by
  unfold average
  rw [mul_left_comm b,Finset.mul_sum _ _ b,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/R)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h i)) (by positivity : (0:ℝ) ≤ 1/R)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,size]
  field_simp

variable (d : Data) (W : Finset (Site d))

set_option maxHeartbeats 850000 in
noncomputable def sliced (y r : ℝ) :=
  average (res d) fun i => bit (allTests d W (mid (res d) i) y r)

set_option maxHeartbeats 850000 in
theorem bounded (y r : ℝ) : |sliced d W y r| ≤ 15 := by
  have h := approx (pos d) (f:=fun i => bit (allTests d W (mid (res d) i) y r))
    (g:=fun _ => 0) (b:=0) (e:=1) (fun i => by unfold bit; split <;> norm_num)
  simpa only [sliced,zero_mul,sub_zero,mul_one] using h

set_option maxHeartbeats 850000 in
theorem grid_sum (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    volume d W = average (res d) (fun i => vol (res d) (allTests d W (mid (res d) i))) := by
  have h : ((grids d W).card:ℝ) = ∑ t ∈ grid (res d),
      bit (allTests d W (mid (res d) t.1) (mid (res d) t.2.1) (mid (res d) t.2.2)) := by
    rw [grids,← Finset.sum_boole]
    exact Finset.sum_congr rfl fun t ht => by simp only [on_grid ht hw,bit]
  rw [volume,h,grid,Finset.sum_product]
  simp only [Finset.sum_product,average,indices,vol,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring

set_option maxHeartbeats 850000 in
theorem volume_bound : |volume d W| ≤ 15 := by
  have hr := pos d
  rw [volume,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),← MinorMidpoint.card]
  exact_mod_cast Finset.card_filter_le _ _

end FiveCycle.MinorLongGrid
end
