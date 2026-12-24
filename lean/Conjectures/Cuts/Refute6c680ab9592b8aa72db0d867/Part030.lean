import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part029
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

/- Adapted from BPSW.MinorRepresentative in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRepresentative

open BPSW.MinorAgreement BPSW.MinorEnvironment BPSW.MinorVisitedPrimes
open BPSW.MinorFrame BPSW.MinorLine BPSW.MinorPlace BPSW.MinorProjective
open BPSW.BandFamily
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

end BPSW.MinorRepresentative
end

/- Adapted from BPSW.MinorLocalLine in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.MinorLocalLine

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

end BPSW.MinorLocalLine
end

/- Adapted from BPSW.MinorResidues in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorResidues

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

end BPSW.MinorResidues
end

/- Adapted from BPSW.MinorShift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorShift

open BPSW.MinorLine BPSW.MinorRepresentative BPSW.MinorFrame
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

end BPSW.MinorShift
end

/- Adapted from BPSW.MinorResiduePairs in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorResiduePairs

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

end BPSW.MinorResiduePairs
end

/- Adapted from BPSW.MinorRowMean in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRowMean

open BPSW.MinorShift BPSW.MinorLine BPSW.MinorFrame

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

end BPSW.MinorRowMean
end

/- Adapted from BPSW.MinorRowLaw in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRowLaw

open BPSW.MinorLine BPSW.MinorShift BPSW.MinorRowMean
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

end BPSW.MinorRowLaw
end

/- Adapted from BPSW.MinorPrimitiveRows in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPrimitiveRows

open BPSW.MinorLine BPSW.MinorFrame BPSW.MinorRowMean BPSW.MinorScaledRows
open BPSW.MinorSieveError BPSW.MinorSieveSum BPSW.MinorRowsBound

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

end BPSW.MinorPrimitiveRows
end

/- Adapted from BPSW.MinorRes in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRes

open BPSW.MinorMidpoint BPSW.MinorCase BPSW.MinorPower BPSW.MinorTarget
open BPSW.MinorPrimitiveRows BPSW.MinorVisitedPrimes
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

end BPSW.MinorRes
end

/- Adapted from BPSW.MinorBezout in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorBezout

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

end BPSW.MinorBezout
end

/- Adapted from BPSW.MinorCenter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorCenter

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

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

end BPSW.MinorCenter
end

/- Adapted from BPSW.MinorIdealSum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorIdealSum

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPath BPSW.MinorPaired BPSW.MinorPinned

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

end BPSW.MinorIdealSum
end

/- Adapted from BPSW.MinorIdealMean in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorIdealMean

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPaired BPSW.MinorPinned BPSW.MinorVisits BPSW.MinorIdealSum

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

end BPSW.MinorIdealMean
end

/- Adapted from BPSW.MinorModel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorModel

open BPSW.MinorCase BPSW.MinorTarget BPSW.MinorPlace BPSW.MinorEnvironment
open BPSW.MinorTemplate BPSW.MinorArray BPSW.MinorPower BPSW.MinorMidpoint
open BPSW.MinorNormal BPSW.MinorLabel BPSW.MinorIdealSum BPSW.PairTags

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (ha : ∀ d, Accuracy d) (he : ∀ d, Energy d) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  apply MinorCase.not_correct_ss
  intro d
  obtain ⟨κ,h0,h1,hc⟩ := ha d
  exact ⟨κ,h0,h1,freq d,hc,small d (he d)⟩

end BPSW.MinorModel
end

/- Adapted from BPSW.MinorFrequency in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorFrequency

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorModel
open BPSW.MinorAgreement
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

end BPSW.MinorFrequency
end

/- Adapted from BPSW.MinorInitialSupport in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorInitialSupport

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

end BPSW.MinorInitialSupport
end

/- Adapted from BPSW.MinorInitial in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorInitial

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

end BPSW.MinorInitial
end

/- Adapted from BPSW.MinorRealEvent in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRealEvent

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorModel
open BPSW.MinorAgreement BPSW.MinorEnvironment BPSW.MinorVisitedPrimes
open BPSW.MinorRoot BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorNormal
open BPSW.MinorPlace BPSW.MinorPower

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

end BPSW.MinorRealEvent
end

/- Adapted from BPSW.MinorDiscrepancy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDiscrepancy

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorModel
open BPSW.MinorAgreement BPSW.MinorEnvironment BPSW.MinorVisitedPrimes
open BPSW.MinorRoot BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorNormal
open BPSW.MinorPlace BPSW.MinorPower

open BPSW.MinorRealEvent BPSW.MinorRepresentative BPSW.MinorFrequency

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (ha : ∀ d, ∃ κ, 0 ≤ κ ∧ κ ≤ 1 ∧ Estimate d κ)
    (he : ∀ d, Energy d) : ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  refine MinorModel.not_correct_ss (fun d => ?_) he
  obtain ⟨κ,h0,h1,h⟩ := ha d
  exact ⟨κ,h0,h1,accuracy h⟩

end BPSW.MinorDiscrepancy
end

/- Adapted from BPSW.MinorAllowedProgression in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorAllowedProgression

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

end BPSW.MinorAllowedProgression
end

/- Adapted from BPSW.MinorLongGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorLongGrid

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorCenter BPSW.MinorFrequency BPSW.MinorAxes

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

end BPSW.MinorLongGrid
end

/- Adapted from BPSW.MinorLowerSum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorLowerSum

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorCenter BPSW.MinorFrequency BPSW.MinorAxes BPSW.MinorLongGrid
open BPSW.MinorRowMean BPSW.MinorScaledRows BPSW.MinorPrimitiveRows
open BPSW.MinorVisitedPrimes

variable (d : Data) (W : Finset (Site d))
set_option maxHeartbeats 850000 in
theorem exchange (e : ℕ) (B : ℕ → ℕ → ℝ) :
    mass d.V e B (sliced d W) = average (res d) (fun i =>
      mass d.V e B (fun y r => bit (allTests d W (mid (res d) i) y r))) := by
  simp only [mass,term,sliced,average,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 850000 in
noncomputable def err (d : Data) : ℝ := 270*((K d:ℝ)+1)/res d

set_option maxHeartbeats 850000 in
theorem bound (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) (hc : W.card ≤ 2*n d.b)
    {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime) (f : ℕ → Vec)
    (e : ℕ) (he : 0 < e) (hl : e ≤ res d) :
    |mass d.V e (row T f) (sliced d W) -
     avg (modN T) (fun s => avg (modN T) (row T f s)) * volume d W| ≤ err d := by
  have h : res d*e ≤ d.V := by
    refine (Nat.mul_le_mul_left (res d) hl).trans ?_
    rw [← sq]
    exact square d
  rw [exchange,grid_sum d W hw]
  have heq : err d = 15*(18*((K d:ℝ)+1)/res d) := by unfold err; ring
  rw [heq]
  apply approx (pos d)
  intro i
  exact MinorAxes.bound (pos d) (MinorRealEvent.limits d).2 he h (MinorRowLaw.pos ht)
    (bounds T f) (MinorRowLaw.right T f) (MinorRowLaw.left T f)
    (fun y _ _ => MinorSpatialScore.cuts d W hc (mid (res d) i) y)
    (fun r _ _ => MinorSpatialScore.short d W (mid (res d) i) r)

set_option maxHeartbeats 850000 in
theorem estimate (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) (hc : W.card ≤ 2*n d.b)
    (hp : (∏ p ∈ support W,p) ≤ 2^((n d.b)^2))
    (f : ℕ → Vec) (hf : ∀ p ∈ support W, primitive (f p)) :
    |prim d.V (row (support W) f) (sliced d W) -
      kappa d.V*(volume d W*MinorAgreement.density W)| ≤ 2*err d+1/(res d:ℝ)*60 := by
  exact MinorPrimitiveRows.estimate (MinorRealEvent.limits d).2 (pos d) (support_sub d hp)
    hf (bounded d W) (volume_bound d W) (by unfold err; positivity)
    (bound d W hw hc (fun _ h => MinorVisitedPrimes.prime d.hf h) f)

end BPSW.MinorLowerSum
end

/- Adapted from BPSW.MinorSlices in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSlices

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative

set_option maxHeartbeats 850000 in
theorem at_row {V : ℕ} {x : ℕ × ℕ} (hx : x ∈ rows V 1) :
    V < x.1 ∧ x.1 ≤ 2*V ∧ 0 < x.2 ∧ x.2 < x.1 := by
  simpa only [one_mul] using (MinorScaledRows.mem (by decide : 0 < 1) x).mp hx

set_option maxHeartbeats 850000 in
private theorem factor (u v : ℕ) : roots u v =
    (Finset.Icc u (16*u) ×ˢ rows v 1).filter fun g => g.1*g.2.2 ≡ 1 [MOD g.2.1] := by
  ext g
  simp only [roots,rows,denoms,Nat.div_one,Finset.mem_filter,Finset.mem_product,and_assoc]

variable {d : Data} {x : ℕ × ℕ} {W : Finset (Site d)} {f : ℕ → Vec} {u : ℕ}

set_option maxHeartbeats 850000 in
theorem is_root (hx : x ∈ rows d.V 1) (hu : u ∈ Finset.Icc (U d) (16*U d))
    (hh : MinorAllowedProgression.H (support W) f x.1 x.2 u) :
    (u,x) ∈ roots (U d) d.V ∧ x.1.Coprime x.2 ∧ lines (support W) f u (c (u,x)) := by
  obtain ⟨a,he,hl⟩ := hh
  have hg : (u,x) ∈ roots (U d) d.V := by
    rw [factor]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hx⟩,
      (MinorBezout.modEq_iff _ _ _).mpr ⟨a,he⟩⟩
  refine ⟨hg,(MinorBezout.coprime_iff _ _).mpr ⟨u,a,he⟩,?_⟩
  have hdet := MinorRoot.det (limits d).1 (limits d).2 hg
  have hs : 0 < x.1 := Nat.zero_lt_of_lt (at_row hx).1
  have eq : c (u,x) = a := by
    apply mul_left_cancel₀ (by positivity : (x.1:ℤ) ≠ 0)
    dsimp only at hdet
    omega
  rwa [eq]

set_option maxHeartbeats 850000 in
noncomputable def hits (d : Data) (W : Finset (Site d)) (f : ℕ → Vec) (x : ℕ × ℕ) : ℝ :=
  ((Finset.Icc (U d) (16*U d)).filter fun i =>
    MinorAllowedProgression.H (support W) f x.1 x.2 i ∧ ∀ a ∈ W, zone d (i,x) a).card

set_option maxHeartbeats 850000 in
theorem grouped (d : Data) (W : Finset (Site d)) (f : ℕ → Vec) :
    (count d W f:ℝ) = ∑ x ∈ rows d.V 1, hits d W f x := by
  have eq : ((roots (U d) d.V).filter fun g =>
      (∀ a ∈ W, zone d g a) ∧ lines (support W) f g.1 (c g)) =
      (Finset.Icc (U d) (16*U d) ×ˢ rows d.V 1).filter fun g =>
      MinorAllowedProgression.H (support W) f g.2.1 g.2.2 g.1 ∧ ∀ a ∈ W, zone d g a := by
    ext ⟨i,x⟩
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨hg,hz,hl⟩
      have he := MinorRoot.det (limits d).1 (limits d).2 hg
      rw [factor] at hg
      exact ⟨Finset.mem_product.mp (Finset.mem_filter.mp hg).1,⟨_,he,hl⟩,hz⟩
    · rintro ⟨⟨hi,hx⟩,hh,hz⟩
      have hr := is_root hx hi hh
      exact ⟨hr.1,hz,hr.2.2⟩
  rw [count,eq,← Finset.sum_boole,Finset.sum_product,Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [hits,← Finset.sum_boole]

end BPSW.MinorSlices
end

/- Adapted from BPSW.MinorStrip in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.MinorStrip

open MinorAxis (mid)
open MinorHull (node)

private theorem distance {R i j : ℕ} (hR : 0 < R) {a c : ℝ} (ha : 1/2 ≤ a)
    (hi : |mid R i*a-c| ≤ 1/(R:ℝ))
    (hj : |mid R j*a-c| ≤ 1/(R:ℝ)) :
    |(i:ℝ)-j| ≤ 4 := by
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have he : mid R i*a-mid R j*a = ((i:ℝ)-j)*a/(R:ℝ) := by
    simp only [mid, node]
    ring
  have hd := (abs_sub (mid R i*a-c) (mid R j*a-c)).trans (add_le_add hi hj)
  rw [sub_sub_sub_cancel_right, he, abs_div, abs_mul, abs_of_pos hR', abs_of_nonneg ha₀] at hd
  have hprod : |(i:ℝ)-j| * a ≤ 2 := calc
    _ ≤ (1/(R:ℝ)+1/(R:ℝ))*R := (div_le_iff₀ hR').mp hd
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hR'.ne']; norm_num
  have ha' := mul_le_mul_of_nonneg_left ha (abs_nonneg ((i:ℝ)-j))
  linarith only [hprod, ha']

theorem count (R : ℕ) (hR : 0 < R) (a c : ℝ) (ha : 1/2 ≤ a) :
    ((Finset.Ico R (16*R)).filter (fun i : ℕ => |mid R i*a-c| ≤ 1/(R:ℝ))).card ≤ 6 := by
  let S := (Finset.Ico R (16*R)).filter (fun i : ℕ => |mid R i*a-c| ≤ 1/(R:ℝ))
  change S.card ≤ 6
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hsub : S ⊆ Finset.Icc j (j+4) := by
      intro i hi
      have hd := distance hR ha (Finset.mem_filter.mp hi).2 hj
      have hi' : (i:ℝ) ≤ (j:ℝ)+4 := by linarith only [(abs_le.mp hd).2]
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S i hi, by exact_mod_cast hi'⟩
    apply (Finset.card_le_card hsub).trans
    rw [Nat.card_Icc]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

theorem le_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (y ≤ c ↔ y-δ ≤ c)) :
    |y-c| ≤ e := by
  have he := (abs_nonneg δ).trans hδ
  obtain ⟨hδl, hδr⟩ := abs_le.mp hδ
  by_cases h₁ : y ≤ c
  · by_cases h₂ : y-δ ≤ c
    · exact False.elim (h (iff_of_true h₁ h₂))
    · exact abs_le.mpr ⟨by linarith only [not_le.mp h₂, hδl],
        by linarith only [h₁, he]⟩
  · by_cases h₂ : y-δ ≤ c
    · exact abs_le.mpr ⟨by linarith only [not_le.mp h₁, he],
        by linarith only [h₂, hδr]⟩
    · exact False.elim (h (iff_of_false h₁ h₂))

theorem lt_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (c < y ↔ c < y-δ)) :
    |y-c| ≤ e := by
  apply le_change hδ
  intro he
  apply h
  simpa only [not_le] using not_congr he

theorem ge_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (c ≤ y ↔ c ≤ y-δ)) :
    |y-c| ≤ e := by
  have hneg : |-δ| ≤ e := by simpa only [abs_neg] using hδ
  have hh : ¬ (c ≤ y ↔ c - -δ ≤ y) := by
    intro he
    apply h
    exact he.trans ⟨fun h' => by linarith only [h'], fun h' => by linarith only [h']⟩
  simpa only [abs_sub_comm c y] using le_change hneg hh

end BPSW.MinorStrip
end

/- Adapted from BPSW.MinorLongStrip in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorLongStrip

open MinorAxis (mid)

def mask {α : Type*} (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop) (x : ℝ) : Prop :=
  ∀ a ∈ W, 1 ≤ x*τ a+ε a ∧ x*τ a+ε a ≤ 16 ∧
    b a < x*τ a+ε a ∧ x*τ a+ε a ≤ c a ∧ G a

theorem interval {α : Type*} (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) :
    MinorHull.interval (mask W τ ε b c G) := by
  intro x y z hxy hyz hx hz a ha
  obtain ⟨hx₁, _, hxb, _, hg⟩ := hx a ha
  obtain ⟨_, hz₁, _, hzc, _⟩ := hz a ha
  have hτ' : 0 ≤ τ a := (by norm_num : (0:ℝ) ≤ 1/2).trans (hτ a ha hg)
  have hmon : Monotone (fun x : ℝ => x*τ a+ε a) := by
    intro u v huv
    exact add_le_add_left (mul_le_mul_of_nonneg_right huv hτ') _
  exact ⟨hx₁.trans (hmon hxy), (hmon hyz).trans hz₁,
    hxb.trans_le (hmon hxy), (hmon hyz).trans hzc, hg⟩

theorem bound {α : Type*} (R : ℕ) (hR : 0 < R) (W : Finset α)
    (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) (hε : ∀ a ∈ W, |ε a| ≤ 1/(R:ℝ)) :
    |(((Finset.Ico R (16*R)).filter (fun i => mask W τ ε b c G (mid R i))).card:ℝ) -
      (((Finset.Ico R (16*R)).filter (fun i => mask W τ (fun _ => 0) b c G (mid R i))).card:ℝ)| ≤
      24*(W.card:ℝ) := by
  let I := Finset.Ico R (16*R)
  let A := I.filter (fun i => mask W τ ε b c G (mid R i))
  let B := I.filter (fun i => mask W τ (fun _ => 0) b c G (mid R i))
  let strip (a : α) (t : ℝ) :=
    I.filter (fun i : ℕ => G a ∧ |mid R i*τ a-t| ≤ 1/(R:ℝ))
  let fee (a : α) := strip a 1 ∪ strip a 16 ∪ strip a (b a) ∪ strip a (c a)
  let D := W.biUnion fee
  have hstrip (a : α) (ha : a ∈ W) (t : ℝ) : (strip a t).card ≤ 6 := by
    by_cases hg : G a
    · simpa only [strip, I, hg, true_and] using MinorStrip.count R hR (τ a) t (hτ a ha hg)
    · simp [strip, hg]
  have hfee (a : α) (ha : a ∈ W) : (fee a).card ≤ 24 := by
    dsimp only [fee]
    have h₁ := Finset.card_union_le (strip a 1) (strip a 16)
    have h₂ := Finset.card_union_le (strip a 1 ∪ strip a 16) (strip a (b a))
    have h₃ := Finset.card_union_le (strip a 1 ∪ strip a 16 ∪ strip a (b a)) (strip a (c a))
    have hb₁ := hstrip a ha 1
    have hb₂ := hstrip a ha 16
    have hb₃ := hstrip a ha (b a)
    have hb₄ := hstrip a ha (c a)
    omega
  have hD : D.card ≤ 24*W.card := calc
    _ ≤ ∑ a ∈ W, (fee a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ W, 24 := Finset.sum_le_sum hfee
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_comm _ _
  have stable (i : ℕ) (hi : i ∈ I) (hiD : i ∉ D) (hg : ∀ a ∈ W, G a) :
      mask W τ (fun _ => 0) b c G (mid R i) ↔ mask W τ ε b c G (mid R i) := by
    simp only [mask, add_zero]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    let y := mid R i*τ a
    have hδ : |-ε a| ≤ 1/(R:ℝ) := by simpa only [abs_neg] using hε a ha
    have noStrip (t : ℝ) (ht : strip a t ⊆ fee a) : ¬ |y-t| ≤ 1/(R:ℝ) := by
      intro hh
      exact hiD (Finset.mem_biUnion.mpr ⟨a, ha, ht (Finset.mem_filter.mpr ⟨hi, hg a ha, hh⟩)⟩)
    have h1 : (1 ≤ y ↔ 1 ≤ y+ε a) := by
      by_contra hn
      exact noStrip 1 (fun _ hi' => Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hi')))
        (MinorStrip.ge_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have hb : (b a < y ↔ b a < y+ε a) := by
      by_contra hn
      exact noStrip (b a) (fun _ hi' => Finset.mem_union_left _ (Finset.mem_union_right _ hi'))
        (MinorStrip.lt_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have upper (t : ℝ) (ht : strip a t ⊆ fee a) : (y ≤ t ↔ y+ε a ≤ t) := by
      by_contra hn
      exact noStrip t ht (MinorStrip.le_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have h16 := upper 16 (fun _ hi' => Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hi')))
    have hc := upper (c a) (fun _ hi' => Finset.mem_union_right _ hi')
    exact and_congr h1 (and_congr h16 (and_congr hb (and_congr hc Iff.rfl)))
  have hab : A ⊆ B ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · obtain ⟨hiI, hiA⟩ := Finset.mem_filter.mp hi
      have hiB := (stable i hiI hiD (fun a ha => (hiA a ha).2.2.2.2)).mpr hiA
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hiB⟩)
  have hba : B ⊆ A ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · obtain ⟨hiI, hiB⟩ := Finset.mem_filter.mp hi
      have hiA := (stable i hiI hiD (fun a ha => (hiB a ha).2.2.2.2)).mp hiB
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hiA⟩)
  have hab' : (A.card:ℝ) ≤ (B.card:ℝ)+D.card := by
    exact_mod_cast (Finset.card_le_card hab).trans (Finset.card_union_le B D)
  have hba' : (B.card:ℝ) ≤ (A.card:ℝ)+D.card := by
    exact_mod_cast (Finset.card_le_card hba).trans (Finset.card_union_le A D)
  have hD' : (D.card:ℝ) ≤ 24*(W.card:ℝ) := by exact_mod_cast hD
  change |(A.card:ℝ)-(B.card:ℝ)| ≤ 24*(W.card:ℝ)
  exact abs_le.mpr ⟨by linarith only [hba', hD'], by linarith only [hab', hD']⟩

end BPSW.MinorLongStrip
end

/- Adapted from BPSW.MinorPhysical in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPhysical

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative
open BPSW.MinorSlices BPSW.MinorCenter BPSW.MinorLongStrip

set_option maxHeartbeats 850000 in
noncomputable def slope (d : Data) (x : ℕ × ℕ) (a : Site d) := tau a.2 ((x.2:ℝ)/x.1)
set_option maxHeartbeats 850000 in
noncomputable def offset (d : Data) (x : ℕ × ℕ) (a : Site d) :=
  -(a.2.2:ℝ)/((U d:ℝ)*x.1)
set_option maxHeartbeats 850000 in
noncomputable def lo (d : Data) (a : Site d) := (total a.1:ℝ)/H d
set_option maxHeartbeats 850000 in
noncomputable def hi (d : Data) (a : Site d) := 2*(total a.1:ℝ)/H d
set_option maxHeartbeats 850000 in
def gate (d : Data) (x : ℕ × ℕ) (a : Site d) :=
  1 < (x.1:ℝ)/d.V*slope d x a ∧ (x.1:ℝ)/d.V*slope d x a ≤ 2 ∧ testAt d a ((x.2:ℝ)/x.1)

variable {d : Data} {x : ℕ × ℕ} {u : ℕ} {a : Site d}

set_option maxHeartbeats 850000 in
theorem big (hx : x ∈ rows d.V 1) : 2*res d ≤ x.1 := by
  have hh := threshold d
  have hl : 0 < 2^n d.b := by positivity
  have h := square d
  have hv := (at_row hx).1
  nlinarith only [hh,hl,h,hv]

set_option maxHeartbeats 850000 in
theorem slope_bound (hx : x ∈ rows d.V 1) (h : 1 < (x.1:ℝ)/d.V*slope d x a) :
    1/2 ≤ slope d x a := by
  have hv := (limits d).2
  refine MinorCenter.lower (by positivity) ?_ h
  rw [div_le_iff₀ (by positivity : 0 < (d.V:ℝ))]
  exact_mod_cast (at_row hx).2.1

set_option maxHeartbeats 850000 in
theorem offset_bound (hx : x ∈ rows d.V 1)
    (ha : a ∈ base d.I d.P (width d.b+1) (Z d)) :
    |offset d x a| ≤ 1/(res d:ℝ) := by
  obtain ⟨hu,hv⟩ := limits d
  have hs := hv.trans (at_row hx).1
  have hr := pos d
  have hz : |a.2.2| ≤ (Z d:ℤ) := abs_le.mpr
    (Finset.mem_Icc.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2).2)
  have hb : |(a.2.2:ℝ)| ≤ res d := by
    exact_mod_cast hz.trans (by exact_mod_cast MinorRes.box d : (Z d:ℤ) ≤ res d)
  rw [offset,abs_div,abs_neg,abs_of_pos (by positivity : 0 < (U d:ℝ)*x.1),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← sq]
  exact_mod_cast (square d).trans ((at_row hx).1.le.trans (Nat.le_mul_of_pos_left _ hu))

set_option maxHeartbeats 850000 in
theorem upper_eq (hx : x ∈ rows d.V 1) (hg : (u,x) ∈ roots (U d) d.V) (a : Site d) :
    (u:ℝ)/U d*slope d x a + offset d x a = ((act (u,x) a.2).1:ℝ)/U d := by
  obtain ⟨hu,hv⟩ := limits d
  have hs := hv.trans (at_row hx).1
  have hh : (u:ℝ)*x.2-(x.1:ℝ)*c (u,x) = 1 := by
    exact_mod_cast MinorRoot.det hu hv hg
  simp only [act,dot,slope,tau,offset,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  field_simp
  linear_combination (a.2.2:ℝ)*hh

set_option maxHeartbeats 850000 in
theorem lower_eq (hx : x ∈ rows d.V 1) (u : ℕ) (a : Site d) :
    (x.1:ℝ)/d.V*slope d x a = ((act (u,x) a.2).2:ℝ)/d.V := by
  simp only [act,dot_eq _ (Nat.zero_lt_of_lt (at_row hx).1),slope]
  ring

end BPSW.MinorPhysical
end

/- Adapted from BPSW.MinorZoneMask in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorZoneMask

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative
open BPSW.MinorSlices BPSW.MinorCenter BPSW.MinorLongStrip

open BPSW.MinorPhysical

variable {d : Data} {x : ℕ × ℕ} {u : ℕ} {W : Finset (Site d)}

set_option maxHeartbeats 850000 in
theorem unshifted (d : Data) (x : ℕ × ℕ) (W : Finset (Site d)) (t : ℝ) :
    mask W (slope d x) (fun _ => 0) (lo d) (hi d) (gate d x) t ↔
      allTests d W t ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) := by
  have hh : 0 < (H d:ℝ) := by unfold H; positivity
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  simp only [add_zero,lo,hi,div_lt_iff₀ hh,le_div_iff₀ hh,
    gate,MinorPhysical.slope,spatial]
  rw [mul_comm (t*tau _ _) (H d:ℝ)]
  tauto

set_option maxHeartbeats 850000 in
private theorem normalized (d : Data) (w v : ℤ) (a : Site d) :
    (1 ≤ (w:ℝ)/U d ∧ (w:ℝ)/U d ≤ 16 ∧ lo d a < (w:ℝ)/U d ∧ (w:ℝ)/U d ≤ hi d a ∧
      1 < (v:ℝ)/d.V ∧ (v:ℝ)/d.V ≤ 2) ↔
    ((U d:ℤ) ≤ w ∧ w ≤ ↑(16*U d:ℕ) ∧ ↑(total a.1*d.L:ℕ) < w ∧
      w ≤ ↑(total a.1*(2*d.L):ℕ) ∧ (d.V:ℤ) < v ∧ v ≤ ↑(2*d.V:ℕ)) := by
  obtain ⟨hu,hv⟩ := limits d
  have hU : 0 < (U d:ℝ) := by positivity
  have hV : 0 < (d.V:ℝ) := by positivity
  have hh : 0 < (H d:ℝ) := by unfold H; positivity
  have hL : 0 < d.L := by
    by_contra! h
    rw [U,show d.L = 0 by omega,mul_zero] at hu
    omega
  have he : (U d:ℝ) = (H d:ℝ)*d.L := Nat.cast_mul _ _
  have e1 : lo d a = (total a.1:ℝ)*d.L/U d := by rw [lo,he]; field_simp
  have e2 : hi d a = (total a.1:ℝ)*(2*d.L)/U d := by rw [hi,he]; field_simp
  rw [e1,e2,le_div_iff₀ hU,one_mul,div_le_iff₀ hU,div_lt_div_iff_of_pos_right hU,
    div_le_div_iff_of_pos_right hU,lt_div_iff₀ hV,one_mul,div_le_iff₀ hV]
  norm_cast

set_option maxHeartbeats 850000 in
theorem shifted (hx : x ∈ rows d.V 1) (hg : (u,x) ∈ roots (U d) d.V)
    (hc : x.1.Coprime x.2) (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    mask W (slope d x) (offset d x) (lo d) (hi d) (gate d x) ((u:ℝ)/U d) ↔
    ∀ a ∈ W, zone d (u,x) a := by
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have he := upper_eq hx hg a
  have hf := lower_eq hx u a
  have ht (h : 1 < ((act (u,x) a.2).2:ℝ)/d.V) :=
    MinorCenter.check (d:=d) (a:=a) (Finset.mem_filter.mp (hw ha)).2.2 hc
      (at_row hx).2.2.2.le (big hx) (slope_bound hx (a:=a) (hf.symm ▸ h))
  simp only [he,gate,hf,zone]
  have heq := normalized d (act (u,x) a.2).1 (act (u,x) a.2).2 a
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := heq.mp ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨a1,a2,a5,a6,a3,a4,(ht h5).mpr h7⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := heq.mpr ⟨h1,h2,h5,h6,h3,h4⟩
    exact ⟨a1,a2,a3,a4,a5,a6,(ht a5).mp h7⟩

end BPSW.MinorZoneMask
end

/- Adapted from BPSW.MinorProgression in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorProgression

open MinorHull (interval node)
open MinorAxis (mid)

theorem bound (H : ℕ → Prop) {U m R : ℕ} (hU : 0 < U) (hm : 0 < m) (hR : 0 < R)
    (r : ℤ) (hH : ∀ i : ℕ, H i ↔ (m:ℤ) ∣ (i:ℤ)-r)
    (L : ℝ → Prop) (hL : interval L) (hL' : ∀ a, L a → 1 ≤ a ∧ a ≤ 16) :
    |(((Finset.Icc U (16*U)).filter (fun i : ℕ => H i ∧ L ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter (fun j => L (mid R j))).card:ℝ)| ≤
      4+2*((U:ℝ)/m/R) := by
  let rem := (r % (m:ℤ)).toNat
  let index (k : ℕ) := m*k+rem
  let x : ℝ := (U:ℝ)/m
  let y : ℝ := (rem:ℝ)/m
  let A := (Finset.Icc U (16*U)).filter (fun i : ℕ => H i ∧ L ((i:ℝ)/U))
  let K := (Finset.range (16*U+1)).filter (fun k => L (node x y k))
  let B := (Finset.Ico R (16*R)).filter (fun j => L (mid R j))
  have hmZ : 0 < (m:ℤ) := by exact_mod_cast hm
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hx : 0 < x := div_pos hU' hm'
  have hremZ : (rem:ℤ) = r % (m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hremZlt : (rem:ℤ) < m := by
    rw [hremZ]
    exact Int.emod_lt_of_pos r hmZ
  have hoff : (m:ℤ) ∣ r-(rem:ℤ) := by
    refine ⟨r/(m:ℤ), ?_⟩
    rw [hremZ]
    linear_combination -(Int.emod_add_ediv_mul r (m:ℤ))
  have hshift (i : ℕ) : H i ↔ (m:ℤ) ∣ (i:ℤ)-(rem:ℤ) := by
    rw [hH]
    constructor
    · intro hi
      rw [show (i:ℤ)-(rem:ℤ) = ((i:ℤ)-r)+(r-(rem:ℤ)) by ring]
      exact dvd_add hi hoff
    · intro hi
      rw [show (i:ℤ)-r = ((i:ℤ)-(rem:ℤ))-(r-(rem:ℤ)) by ring]
      exact dvd_sub hi hoff
  have hindex_H (k : ℕ) : H (index k) := by
    apply (hshift (index k)).mpr
    refine ⟨k, ?_⟩
    simp only [index, Nat.cast_add, Nat.cast_mul, add_sub_cancel_right]
  have hindex_surj (i : ℕ) (hi : H i) : ∃ k : ℕ, index k = i := by
    obtain ⟨q, hq⟩ := (hshift i).mp hi
    have hq₀ : 0 ≤ q := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hmZ.le
      linarith only [hq, hmul, hremZlt, Int.natCast_nonneg i]
    refine ⟨q.toNat, ?_⟩
    have he : (index q.toNat:ℤ) = i := by
      simp only [index, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hq₀]
      linarith only [hq]
    exact_mod_cast he
  have hinj : Function.Injective index := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hij)
  have hnode (k : ℕ) : node x y k = (index k:ℝ)/U := by
    simp only [node, x, y, index, Nat.cast_add, Nat.cast_mul]
    rw [div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm (k:ℝ)]
  have hlegal (k : ℕ) (hk : L (node x y k)) : index k ∈ Finset.Icc U (16*U) := by
    obtain ⟨hl, hh⟩ := hL' _ hk
    rw [hnode, le_div_iff₀ hU', one_mul] at hl
    rw [hnode, div_le_iff₀ hU'] at hh
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
  have hk_mem (k : ℕ) : k ∈ K ↔ L (node x y k) := by
    refine ⟨fun hk => (Finset.mem_filter.mp hk).2, fun hk => ?_⟩
    have hupper := (Finset.mem_Icc.mp (hlegal k hk)).2
    have he : k ≤ index k :=
      (Nat.le_mul_of_pos_left k hm).trans (by unfold index; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
  have hb_mem (j : ℕ) : j ∈ B ↔ L (node R (1/2) j) := by
    refine ⟨fun hj => (Finset.mem_filter.mp hj).2, fun hj => ?_⟩
    obtain ⟨hl, hh⟩ := hL' _ hj
    rw [node, le_div_iff₀ hR', one_mul] at hl
    rw [node, div_le_iff₀ hR'] at hh
    have hlo : R < j+1 := by
      exact_mod_cast (show (R:ℝ) < (j:ℝ)+1 by linarith only [hl])
    have hup : j < 16*R := by
      exact_mod_cast (show (j:ℝ) < 16*(R:ℝ) by linarith only [hh])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hup⟩, hj⟩
  have himage : K.image index = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      have hkn := (hk_mem k).mp hk
      exact Finset.mem_filter.mpr ⟨hlegal k hkn, hindex_H k, by rwa [hnode] at hkn⟩
    · intro hi
      obtain ⟨_, hHi, hLi⟩ := Finset.mem_filter.mp hi
      obtain ⟨k, rfl⟩ := hindex_surj i hHi
      exact Finset.mem_image.mpr ⟨k, (hk_mem k).mpr (by rwa [hnode]), rfl⟩
  have hcard : K.card = A.card := by
    rw [← himage, Finset.card_image_of_injective _ hinj]
  have hy : y < 1 := (div_lt_iff₀ hm').mpr (by
    rw [one_mul]
    exact_mod_cast hremZlt)
  have hleft (a : ℝ) (ha : L a) : -1 ≤ x*a-y ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have ha₀ := zero_le_one.trans (hL' _ ha).1
    have hx₀ := mul_nonneg hx.le ha₀
    have hR₀ := mul_nonneg hR'.le ha₀
    exact ⟨by linarith only [hx₀, hy], by linarith only [hR₀]⟩
  have he := MinorHull.bound hL hx hR' hleft K B hk_mem hb_mem
    (fun _ => (1:ℝ)) 1 (by decide) (by intro i; norm_num) (by intro i; rfl)
  change |(A.card:ℝ)-x/R*(B.card:ℝ)| ≤ 4+2*(x/R)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, Nat.cast_one, div_one, hcard] using he

end BPSW.MinorProgression
end

/- Adapted from BPSW.MinorCompareLong in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorCompareLong

open BPSW.MinorAxis BPSW.MinorLongStrip

set_option maxHeartbeats 850000 in
theorem range_mid {R i : ℕ} (hr : 0 < R) (hi : i ∈ Finset.Ico R (16*R)) :
    1 ≤ mid R i ∧ mid R i ≤ 16 := by
  have hp : 0 < (R:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  rw [mid,MinorHull.node,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [show (R:ℝ) ≤ i by exact_mod_cast hl]
  · linarith only [show (i:ℝ)+1 ≤ 16*R by exact_mod_cast hu]

set_option maxHeartbeats 850000 in
theorem bound {α : Type*} {U m R : ℕ} (hU : 0 < U) (hm : 0 < m) (hR : 0 < R)
    (D : ℕ → Prop) (hd : ∃ r : ℤ, ∀ i : ℕ, D i ↔ (m:ℤ) ∣ (i:ℤ)-r)
    (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) (hε : ∀ a ∈ W, |ε a| ≤ 1/(R:ℝ)) :
    |(((Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter
        (fun i => mask W τ (fun _ => 0) b c G (mid R i))).card:ℝ)| ≤
        4+(2+24*(W.card:ℝ))*((U:ℝ)/m/R) := by
  obtain ⟨r,hr⟩ := hd
  let L (x : ℝ) := (1 ≤ x ∧ x ≤ 16) ∧ mask W τ ε b c G x
  have hL : MinorHull.interval L := by
    intro x y z hxy hyz hx hz
    exact ⟨⟨hx.1.1.trans hxy,hyz.trans hz.1.2⟩,
      MinorLongStrip.interval W τ ε b c G hτ x y z hxy hyz hx.2 hz.2⟩
  have h := MinorProgression.bound D hU hm hR r hr L hL (fun _ hx => hx.1)
  have f : (Finset.Icc U (16*U)).filter (fun i => D i ∧ L ((i:ℝ)/U)) =
      (Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U)) := by
    refine Finset.filter_congr fun i hi => ?_
    have hh : 1 ≤ (i:ℝ)/U ∧ (i:ℝ)/U ≤ 16 := by
      rw [le_div_iff₀ (by positivity : 0 < (U:ℝ)),one_mul,div_le_iff₀ (by positivity)]
      exact_mod_cast Finset.mem_Icc.mp hi
    simp only [L,hh,true_and]
  have g : (Finset.Ico R (16*R)).filter (fun j => L (mid R j)) =
      (Finset.Ico R (16*R)).filter (fun j => mask W τ ε b c G (mid R j)) := by
    refine Finset.filter_congr fun i hi => ?_
    simp only [L,range_mid hR hi,true_and]
  have h' : |(((Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter (fun i => mask W τ ε b c G (mid R i))).card:ℝ)| ≤ 4+2*((U:ℝ)/m/R) := by
    rw [← f,← g]
    convert h using 1
    congr! 7
  refine (abs_sub_le _ _ _).trans (add_le_add h' ?_ |>.trans_eq
    (show 4+2*((U:ℝ)/m/R)+((U:ℝ)/m/R)*(24*(W.card:ℝ)) = _ by ring))
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ U/(m:ℝ)/R)]
  exact mul_le_mul_of_nonneg_left (MinorLongStrip.bound R hR W τ ε b c G hτ hε) (by positivity)

end BPSW.MinorCompareLong
end

/- Adapted from BPSW.MinorRowSum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.MinorRowSum

open MinorScaledRows (rows rows_sum denoms)

theorem bound {V U R : ℕ} (hV : 0 < V) (hU : 0 < U) (hR : 0 < R) (h : R*V ≤ U)
    {C : ℝ} (hC : 0 ≤ C) (f g : ℕ × ℕ → ℝ)
    (hfg : ∀ x ∈ rows V 1, |f x-(U:ℝ)*V*g x| ≤ 4+C*((U:ℝ)/x.1/R)) :
    |(∑ x ∈ rows V 1, f x) - (U:ℝ)*V*(∑ x ∈ rows V 1, g x)| ≤
      (U:ℝ)*V*((8+C)/R) := by
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hnorm : (V:ℝ) ≤ (U:ℝ)/R := (le_div_iff₀ hR').mpr (by
    rw [mul_comm (V:ℝ)]
    exact_mod_cast h)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ rows V 1, |f x-(U:ℝ)*V*g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ rows V 1, (4+C*((U:ℝ)/x.1/R)) := Finset.sum_le_sum hfg
    _ = ∑ s ∈ Finset.Ioc V (2*V), ∑ _ ∈ Finset.Ico 1 s, (4+C*((U:ℝ)/s/R)) := by
      rw [rows_sum]
      simp only [denoms, Nat.div_one]
    _ ≤ ∑ _ ∈ Finset.Ioc V (2*V), (8*(V:ℝ)+C*((U:ℝ)/R)) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hVs, hsV⟩ := Finset.mem_Ioc.mp hs
      have hs' : 0 < (s:ℝ) := by exact_mod_cast hV.trans hVs
      have hsV' : (s:ℝ) ≤ 2*(V:ℝ) := by exact_mod_cast hsV
      have hcost : 0 ≤ 4+C*((U:ℝ)/s/R) := add_nonneg (by norm_num) (mul_nonneg hC (div_nonneg (div_nonneg hU'.le hs'.le) hR'.le))
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      calc
        _ ≤ (s:ℝ)*(4+C*((U:ℝ)/s/R)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le s 1) hcost
        _ = (s:ℝ)*4+C*(((U:ℝ)/s)*s/R) := by ring
        _ = 4*(s:ℝ)+C*((U:ℝ)/R) := by rw [div_mul_cancel₀ _ hs'.ne', mul_comm (s:ℝ) 4]
        _ ≤ _ := by linarith only [hsV']
    _ = (V:ℝ)*(8*(V:ℝ)+C*((U:ℝ)/R)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*V-V = V by omega]
    _ ≤ (V:ℝ)*(8*((U:ℝ)/R)+C*((U:ℝ)/R)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnorm]) (Nat.cast_nonneg V)
    _ = _ := by ring

end BPSW.MinorRowSum
end

/- Adapted from BPSW.MinorHitBound in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorHitBound

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative
open BPSW.MinorSlices BPSW.MinorCenter BPSW.MinorLongStrip

open BPSW.MinorPhysical BPSW.MinorZoneMask BPSW.MinorLongGrid
open BPSW.MinorPrimitiveRows BPSW.MinorRowMean

variable {d : Data} {x : ℕ × ℕ} {W : Finset (Site d)} {f : ℕ → Vec}

set_option maxHeartbeats 850000 in
theorem progression (hx : x ∈ rows d.V 1) (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) (hc : x.1.Coprime x.2)
    (ha : MinorShift.allowed (support W) f x.1 x.2) :
    |hits d W f x - (U d:ℝ)/(x.1*modN (support W):ℕ)*
      sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1)| ≤
      4+(2+24*(W.card:ℝ))*((U d:ℝ)/(x.1*modN (support W):ℕ)/res d) := by
  let D := MinorAllowedProgression.H (support W) f x.1 x.2
  have ht (p) (h : p ∈ support W) := MinorVisitedPrimes.prime d.hf h
  have hm := Nat.mul_pos (Nat.zero_lt_of_lt (at_row hx).1) (MinorRowLaw.pos ht)
  have h := MinorCompareLong.bound (limits d).1 hm (pos d) D
    (MinorAllowedProgression.allowed ht hf hc ha)
    W (MinorPhysical.slope d x) (offset d x) (lo d) (hi d) (gate d x)
    (fun _ _ h => slope_bound hx h.1) (fun _ h => offset_bound hx (hw h))

  have eq : hits d W f x = (((Finset.Icc (U d) (16*U d)).filter (fun i => D i ∧
      mask W (MinorPhysical.slope d x) (offset d x) (lo d) (hi d) (gate d x) ((i:ℝ)/U d))).card:ℝ) := by
    unfold hits
    apply congrArg Nat.cast
    apply congrArg Finset.card
    refine Finset.filter_congr fun i hi => and_congr_right fun hh => ?_
    exact (shifted hx (is_root hx hi hh).1 hc hw).symm
  have eq' : sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) =
      1/(res d:ℝ) * (((Finset.Ico (res d) (16*res d)).filter (fun i =>
        mask W (MinorPhysical.slope d x) (fun _ => 0) (lo d) (hi d) (gate d x)
          (mid (res d) i))).card:ℝ) := by
    rw [sliced,average,← Finset.sum_boole]
    refine congrArg (fun v : ℝ => 1/(res d:ℝ)*v) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [unshifted,bit]
  rw [eq,eq',← mul_assoc, mul_one_div]
  exact h

set_option maxHeartbeats 850000 in
theorem per_row (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) (x : ℕ × ℕ) (hx : x ∈ rows d.V 1) :
    |hits d W f x - (U d:ℝ)*d.V*(if x.1.Coprime x.2 then
      term d.V 1 (row (support W) f) (sliced d W) x else 0)| ≤
      4+(2+24*(W.card:ℝ))*((U d:ℝ)/x.1/res d) := by
  have ht (p) (h : p ∈ support W) := MinorVisitedPrimes.prime d.hf h
  have zero (h : ∀ i, ¬ MinorAllowedProgression.H (support W) f x.1 x.2 i) :
      hits d W f x = 0 := by simp [hits,h]
  by_cases hc : x.1.Coprime x.2
  · rw [if_pos hc]
    by_cases ha : MinorShift.allowed (support W) f x.1 x.2
    · have hs := Nat.zero_lt_of_lt (at_row hx).1
      have hv := (limits d).2
      have hp := MinorRowLaw.pos ht
      have he : (U d:ℝ)*d.V*term d.V 1 (row (support W) f) (sliced d W) x =
          (U d:ℝ)/(x.1*modN (support W):ℕ)*sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) := by
        rw [term,row,if_pos ha,Nat.cast_one,one_mul,Nat.cast_mul]
        field_simp
      rw [he]
      refine (progression hx hw hf hc ha).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.le_mul_of_pos_right x.1 hp)
    rw [zero (MinorAllowedProgression.not_allowed ht hf ha),term,row,if_neg ha,
      mul_zero,zero_mul,mul_zero,sub_zero,abs_zero]
    positivity
  · rw [zero (fun i h => hc ((MinorBezout.coprime_iff _ _).mpr
        ⟨i,h.choose,h.choose_spec.1⟩)),if_neg hc,mul_zero,sub_zero,abs_zero]
    positivity

set_option maxHeartbeats 850000 in
theorem upper (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) :
    |(count d W f:ℝ) - (U d:ℝ)*d.V*prim d.V (row (support W) f) (sliced d W)| ≤
      (U d:ℝ)*d.V*((8+(2+24*(W.card:ℝ)))/res d) := by
  rw [grouped,prim]
  exact MinorRowSum.bound (limits d).2 (limits d).1 (pos d) (MinorRes.long d)
    (by positivity) _ _ (per_row hw hf)

end BPSW.MinorHitBound
end

/- Adapted from BPSW.MinorAccuracy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAccuracy

open BPSW.MinorCase BPSW.MinorTemplate BPSW.MinorMidpoint BPSW.MinorAngleTest
open BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorPower
open BPSW.MinorSpatialScore BPSW.MinorAxis BPSW.MinorRes BPSW.MinorLine

open BPSW.MinorRoot BPSW.MinorRealEvent BPSW.MinorVisitedPrimes
open BPSW.MinorScaledRows BPSW.MinorDiscrepancy BPSW.MinorRepresentative
open BPSW.MinorSlices BPSW.MinorCenter BPSW.MinorLongStrip

open BPSW.MinorPhysical BPSW.MinorZoneMask BPSW.MinorLongGrid
open BPSW.MinorPrimitiveRows BPSW.MinorRowMean

open BPSW.MinorLowerSum BPSW.MinorFrequency BPSW.MinorAgreement

set_option maxHeartbeats 850000 in
theorem price (d : Data) {m : ℕ} (hm : m ≤ 2*n d.b) :
    (8+(2+24*(m:ℝ)))/res d + (2*err d+1/(res d:ℝ)*60) ≤ cost d := by
  have hK : 1 ≤ K d := Nat.one_le_iff_ne_zero.mpr (by unfold K; positivity)
  have hN : n d.b ≤ K d := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : 2048*K d ≤ 2^(5*n d.b+21) := by
    change 2^11 * 2^(4*n d.b+5) ≤ (2:ℕ)^_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (8+(2+24*(m:ℝ))) + (2*(270*((K d:ℝ)+1))+60) ≤ (2:ℝ)^(5*n d.b+21) := by
    exact_mod_cast (show (8+(2+24*m)) + (2*(270*(K d+1))+60) ≤ 2^(5*n d.b+21) by omega)
  unfold cost
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h2
    (Nat.cast_nonneg (res d))).trans_eq ?_)
  · unfold err
    ring
  · rw [res,Nat.cast_pow,Nat.cast_ofNat]

set_option maxHeartbeats 850000 in
theorem estimate (d : Data) : Estimate d (kappa d.V) := by
  intro W hw hc hp f hf
  have hu := MinorHitBound.upper hw hf
  have hl := MinorLowerSum.estimate d W hw hc hp f hf
  rw [mul_assoc ((U d:ℝ)*d.V)]
  refine (abs_sub_le _ ((U d:ℝ)*d.V*prim d.V (row (support W) f) (sliced d W)) _).trans ?_
  rw [← mul_sub ((U d:ℝ)*d.V),abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ U d*(d.V:ℝ))]
  refine (add_le_add hu (mul_le_mul_of_nonneg_left hl (by positivity))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (price d hc) (by positivity)

set_option maxHeartbeats 850000 in
theorem accuracy (d : Data) : MinorModel.Accuracy d :=
  ⟨kappa d.V,(kappa_bounds d.V).1,(kappa_bounds d.V).2,
    MinorDiscrepancy.accuracy (estimate d)⟩

set_option maxHeartbeats 850000 in
theorem not_correct_ss (he : ∀ d, MinorModel.Energy d) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MinorModel.not_correct_ss accuracy he

end BPSW.MinorAccuracy
end

/- Adapted from BPSW.MinorOrbit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorOrbit

open BPSW.MinorWord BPSW.MinorIdealSum BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β Ω : Type}

set_option maxHeartbeats 850000 in
structure Network (α β Ω : Type) where
  X : Finset α
  R : Finset β
  s : β → α
  t : β → α
  k : β → ℂ
  finish : α → Prop
  live : α → Ω → Prop

variable (A : Network α β Ω)
set_option maxHeartbeats 850000 in
noncomputable def selected (w : Ω) := A.X.filter (fun x => A.live x w)
set_option maxHeartbeats 850000 in
noncomputable def arrows := usable A.X A.R A.s A.t
set_option maxHeartbeats 850000 in
noncomputable def vec (j : ℕ) (x : α) (w : Ω) : ℂ :=
  if A.live x w then ((act (selected A w) (kernel A.R A.s A.t A.k))^[j]
    (startVec A.finish)) x else 0

set_option maxHeartbeats 850000 in
theorem accept (w : Ω) {x : α} : x ∈ selected A w ↔ x ∈ A.X ∧ A.live x w :=
  Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem inactive {x : α} {w : Ω} (h : ¬A.live x w) (j : ℕ) : vec A j x w = 0 :=
  if_neg h

set_option maxHeartbeats 850000 in
theorem first (x : α) (w : Ω) :
    vec A 0 x w = if A.live x w then startVec A.finish x else 0 := rfl

set_option maxHeartbeats 850000 in
private theorem mem {E : Finset α} {e : β} :
    e ∈ usable E A.R A.s A.t ↔ e ∈ A.R ∧ A.s e ∈ E ∧ A.t e ∈ E := Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem step (j : ℕ) {x : α} (hx : x ∈ A.X) (w : Ω) :
    vec A (j+1) x w = if A.live x w then
      ∑ e ∈ arrows A, if A.s e = x then A.k e * vec A j (A.t e) w else 0
      else 0 := by
  by_cases hp : A.live x w
  · have hs := (accept A w).mpr ⟨hx,hp⟩
    rw [vec,if_pos hp,if_pos hp,Function.iterate_succ_apply',MinorWord.row _ _ hs]
    have sub : usable (selected A w) A.R A.s A.t ⊆ arrows A := by
      intro e he
      obtain ⟨hr,ha,hb⟩ := (mem A).mp he
      exact (mem A).mpr ⟨hr,((accept A w).mp ha).1,((accept A w).mp hb).1⟩
    refine Eq.trans ?_ (Finset.sum_subset sub ?_)
    · refine Finset.sum_congr rfl fun e he => ?_
      have h := ((accept A w).mp ((mem A).mp he).2.2).2
      rw [vec,if_pos h]
    · intro e he hn
      obtain ⟨hr,_,hb⟩ := (mem A).mp he
      by_cases h : A.s e = x
      · have hh : ¬A.live (A.t e) w := fun hl => hn ((mem A).mpr
          ⟨hr,h.symm ▸ hs,(accept A w).mpr ⟨hb,hl⟩⟩)
        rw [if_pos h,inactive A hh,mul_zero]
      · rw [if_neg h]
  rw [inactive A hp,if_neg hp]

variable [Fintype Ω]
set_option maxHeartbeats 850000 in
noncomputable def sqNorm (f : Ω → ℂ) : ℝ := ∑ w, ‖f w‖^2
set_option maxHeartbeats 850000 in
noncomputable def size (f : α → Ω → ℂ) : ℝ := ∑ x ∈ A.X, sqNorm (f x)
set_option maxHeartbeats 850000 in
noncomputable def pair (f g : Ω → ℂ) : ℂ := ∑ w, conj (f w) * g w
set_option maxHeartbeats 850000 in
noncomputable def bilinear (f g : α → Ω → ℂ) : ℂ :=
  ∑ e ∈ arrows A, A.k e * pair (f (A.s e)) (g (A.t e))

set_option maxHeartbeats 850000 in
theorem norm (j : ℕ) (v : ℝ) :
    (∑ w, power (selected A w) A.R A.s A.t A.finish A.k v j) =
      v * size A (vec A j) := by
  simp only [power,energy,size,sqNorm,← Finset.mul_sum]
  rw [Finset.sum_comm (s:=A.X)]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold selected
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by
    by_cases h : A.live x w <;> simp [vec,selected,h]

set_option maxHeartbeats 850000 in
theorem identity (j : ℕ) :
    bilinear A (vec A (j+1)) (vec A j) = (size A (vec A (j+1)):ℂ) := by
  let F := vec A (j+1)
  let G := vec A j
  let rowF (x : α) (w : Ω) :=
    ∑ e ∈ arrows A, if A.s e = x then A.k e * G (A.t e) w else 0
  have h (x) (hx : x ∈ A.X) (w : Ω) :
      (‖F x w‖:ℂ)^2 = conj (F x w)*rowF x w := by
    rw [← Complex.conj_mul']
    by_cases hl : A.live x w
    · have he : F x w = rowF x w := (step A j hx w).trans (if_pos hl)
      rw [he]
    · rw [show F x w = 0 from inactive A hl _,map_zero,zero_mul,zero_mul]
  have hi : (size A F:ℂ) = ∑ x ∈ A.X, ∑ w, conj (F x w)*rowF x w := by
    simp only [size,sqNorm,Complex.ofReal_sum,Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun w _ => h x hx w
  rw [hi]
  simp only [bilinear,pair,rowF,Finset.mul_sum]
  rw [Finset.sum_comm (s:=A.X)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm (s:=A.X)]
  refine Finset.sum_congr rfl fun e he => ?_
  have ha := ((mem A).mp he).2.1
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,if_pos ha,F,G]
  ring

end BPSW.MinorOrbit
end

/- Adapted from BPSW.MinorDecay in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDecay

open BPSW.MinorOrbit
variable {α β Ω : Type} [Fintype Ω] (A : Network α β Ω)
variable {b q : ℕ}

set_option maxHeartbeats 850000 in
theorem nonneg (f : α → Ω → ℂ) : 0 ≤ size A f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 850000 in
def Split (b : ℕ) (f g : α → Ω → ℂ) := ∃ u v : ℂ,
    bilinear A f g = u+v ∧
    ‖u‖^2*(b:ℝ)^56 ≤ size A f * size A g ∧
    ‖v‖^2*(b:ℝ)^56 ≤ size A f * size A g

set_option maxHeartbeats 850000 in
theorem combine {f g : α → Ω → ℂ} (hb : 2 ≤ b) (h : Split A b f g) :
    ‖bilinear A f g‖^2*(b:ℝ)^52 ≤ size A f * size A g := by
  obtain ⟨u,v,e,hu,hv⟩ := h
  have hs : ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
    nlinarith only [sq_nonneg (‖u‖-‖v‖)]
  have hh : 4*(b:ℝ)^52 ≤ (b:ℝ)^56 := by
    rw [show 56 = 4+52 by decide,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (le_trans (by decide : 4 ≤ 2^4) (Nat.pow_le_pow_left hb _))
  rw [e]
  have he := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖u+v‖)
  have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ (b:ℝ)^56 by positivity)
  linarith only [he,ht,hu,hv]

set_option maxHeartbeats 850000 in
theorem one (hb : 2 ≤ b) {j : ℕ} (h : Split A b (vec A (j+1)) (vec A j)) :
    size A (vec A (j+1)) * (b:ℝ)^52 ≤ size A (vec A j) := by
  have he := combine A hb h
  rw [identity,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg A _),sq,mul_assoc] at he
  rcases (nonneg A (vec A (j+1))).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact nonneg A _
  exact le_of_mul_le_mul_left he hz

set_option maxHeartbeats 850000 in
theorem iterate (hb : 2 ≤ b)
    (h : ∀ j < q, Split A b (vec A (j+1)) (vec A j)) :
    size A (vec A q) * (b:ℝ)^(52*q) ≤ size A (vec A 0) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,pow_add,mul_comm ((b:ℝ)^(52*q)),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (one A hb (h q (by omega))) (by positivity)).trans
      (ih fun j hj => h j (by omega))

end BPSW.MinorDecay
end

/- Adapted from BPSW.MinorNetwork in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorNetwork

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit

set_option maxHeartbeats 850000 in
abbrev Edge (d : Data) := Arrow d.I d.P (width d.b)
set_option maxHeartbeats 850000 in
noncomputable def graph (d : Data) (t : Point) : Network (Site d) (Edge d) (Choice d) :=
  ⟨space d t,edges d,source d.r,target d.r,factor d.b (2^d.y) d.i,finish,observed⟩
set_option maxHeartbeats 850000 in
noncomputable def wt (d : Data) := MinorFactor.mass d.I d.P (width d.b+1)

set_option maxHeartbeats 850000 in
def Step (d : Data) :=
  ∀ t ∈ grid (res d), ∀ j < l d+1, MinorDecay.Split (graph d t) d.b
    (vec (graph d t) (j+1)) (vec (graph d t) j)

set_option maxHeartbeats 850000 in
theorem output_eq (d : Data) (t : Point) :
    (∑ w ∈ omegaSet d, output d (t,w)) =
      wt d * MinorOrbit.size (graph d t) (vec (graph d t) (l d+1)) :=
  MinorOrbit.norm (graph d t) (l d+1) (wt d)

set_option maxHeartbeats 850000 in
theorem initial_eq (d : Data) (t : Point) :
    wt d * MinorOrbit.size (graph d t) (vec (graph d t) 0) ≤ ((omegaSet d).card:ℝ) := by
  rw [← MinorOrbit.norm]
  exact MinorInitial.bound d t

set_option maxHeartbeats 850000 in
theorem energy {d : Data} (h : Step d) : Energy d := by
  intro t ht
  have hb : 2 ≤ d.b := le_trans (by decide) d.hb
  have he := MinorDecay.iterate (graph d t) hb (h t ht)
  have hw : 0 ≤ wt d := by
    have hh := (MinorVertex.one_le d.hf)
    have hpos := zero_lt_one.trans_le hh
    unfold wt MinorFactor.mass
    positivity
  rw [output_eq,(len d).2,← mul_assoc 26 2,mul_assoc (wt d)]
  exact (mul_le_mul_of_nonneg_left he hw).trans (initial_eq d t)

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : ∀ d, Step d) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MinorAccuracy.not_correct_ss fun d => energy (h d)

end BPSW.MinorNetwork
end

/- Adapted from BPSW.MinorSwapMean in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSwapMean

open scoped ComplexConjugate
open BPSW.MinorOrbit

set_option maxHeartbeats 850000 in
abbrev World (P : Finset ℕ) := (p : ↥P) → Fin (p.val+1)
variable {P : Finset ℕ}

set_option maxHeartbeats 850000 in
private theorem nz (P : Finset ℕ) : (Fintype.card (World P):ℂ) ≠ 0 := by
  haveI : Nonempty (World P) := ⟨fun _ => 0⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

set_option maxHeartbeats 850000 in
def splice (S : Finset ℕ) (w v : World P) : World P :=
  fun p => if p.val ∈ S then v p else w p

set_option maxHeartbeats 850000 in
theorem twice (S : Finset ℕ) (w v : World P) :
    splice S (splice S w v) (splice S v w) = w := by
  funext p
  by_cases hp : p.val ∈ S <;> simp [splice,hp]

set_option maxHeartbeats 850000 in
def flip (P S : Finset ℕ) : World P × World P ≃ World P × World P :=
  let f (x : World P × World P) := (splice S x.1 x.2,splice S x.2 x.1)
  have h : Function.Involutive f := fun _ => Prod.ext (twice _ _ _) (twice _ _ _)
  ⟨f,f,h,h⟩

set_option maxHeartbeats 850000 in
theorem exchange (S : Finset ℕ) (f : World P → World P → ℂ) :
    (∑ w, ∑ v, f (splice S w v) w) = ∑ w, ∑ v, f w (splice S w v) := by
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (flip P S) _ _ fun x => by simp only [flip,Equiv.coe_fn_mk,twice]

set_option maxHeartbeats 850000 in
theorem preserve (S : Finset ℕ) (f : World P → ℂ) :
    (∑ w, ∑ v, f (splice S w v)) = (∑ w, f w)*(Fintype.card (World P):ℂ) := by
  rw [exchange S (fun w _ => f w)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm]

set_option maxHeartbeats 850000 in
noncomputable def ave (S : Finset ℕ) (f : World P → ℂ) (w : World P) :=
  (∑ v, f (splice S w v))/(Fintype.card (World P):ℂ)

set_option maxHeartbeats 850000 in
theorem compose (S T : Finset ℕ) (f : World P → ℂ) :
    ave S (ave T f) = ave (S ∪ T) f := by
  have h (w u v : World P) : splice T (splice S w u) v = splice (S ∪ T) w (splice T u v) := by
    funext p
    by_cases ht : p.val ∈ T <;> by_cases hs : p.val ∈ S <;> simp [splice,ht,hs]
  funext w
  unfold ave
  simp only [h,← Finset.sum_div]
  rw [preserve T (fun u => f (splice (S ∪ T) w u)),mul_div_cancel_right₀ _ (nz P)]

set_option maxHeartbeats 850000 in
theorem self (S : Finset ℕ) (f g : World P → ℂ) :
    pair (ave S f) g = pair f (ave S g) := by
  simp only [pair,ave,map_div₀,map_sum,map_natCast,div_mul_eq_mul_div,
    mul_div_assoc',Finset.sum_mul,Finset.mul_sum,← Finset.sum_div]
  rw [exchange S (fun w u => conj (f w)*g u)]

set_option maxHeartbeats 850000 in
theorem swap (S T : Finset ℕ) (f g : World P → ℂ) :
    pair (ave S f) (ave T g) = pair (ave T f) (ave S g) := by
  rw [self,self,compose,compose,Finset.union_comm]

set_option maxHeartbeats 850000 in
theorem empty (f : World P → ℂ) : ave ∅ f = f := by
  funext w
  have he (v : World P) : splice ∅ w v = w := by funext p; simp [splice]
  simp only [ave,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (nz P)

set_option maxHeartbeats 850000 in
theorem constant (S : Finset ℕ) (c : ℂ) : ave (P:=P) S (fun _ => c) = fun _ => c := by
  funext w
  simp only [ave,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (nz P)

set_option maxHeartbeats 850000 in
theorem sub (S : Finset ℕ) (f g : World P → ℂ) : ave S (f-g) = ave S f - ave S g := by
  funext w
  simp only [ave,Pi.sub_apply,Finset.sum_sub_distrib,sub_div]

set_option maxHeartbeats 850000 in
theorem mul (S : Finset ℕ) (c : ℂ) (f : World P → ℂ) :
    ave S (fun w => c*f w) = fun w => c*ave S f w := by
  funext w
  simp only [ave,← Finset.mul_sum,mul_div_assoc]

set_option maxHeartbeats 850000 in
theorem sum {ι : Type} (S : Finset ℕ) (I : Finset ι) (f : ι → World P → ℂ) :
    ave S (∑ i ∈ I, f i) = ∑ i ∈ I, ave S (f i) := by
  funext w
  simp only [ave,Finset.sum_apply,← Finset.sum_div]
  rw [Finset.sum_comm]

end BPSW.MinorSwapMean
end

/- Adapted from BPSW.MinorDifference in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDifference

open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

set_option maxHeartbeats 850000 in
noncomputable def Q (p : ℕ) (f : World P → ℂ) := f - ave {p} f

set_option maxHeartbeats 850000 in
theorem commute (p q : ℕ) (f : World P → ℂ) : Q p (Q q f) = Q q (Q p f) := by
  rw [Q,Q,Q,Q,MinorSwapMean.sub,MinorSwapMean.sub,compose,compose,Finset.union_comm]
  abel

set_option maxHeartbeats 850000 in
theorem adjoint (p : ℕ) (f g : World P → ℂ) : pair (Q p f) g = pair f (Q p g) := by
  have he := MinorSwapMean.self {p} f g
  simp only [pair,Q,Pi.sub_apply,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib] at he ⊢
  rw [he]

set_option maxHeartbeats 850000 in
theorem projection (p : ℕ) (f : World P → ℂ) : Q p (Q p f) = Q p f := by
  rw [Q,Q,MinorSwapMean.sub,compose,Finset.union_idempotent,sub_self,sub_zero]

set_option maxHeartbeats 850000 in
theorem pair_self (f : World P → ℂ) : pair f f = (sqNorm f:ℂ) := by
  simp only [pair,sqNorm,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']

set_option maxHeartbeats 850000 in
theorem pair_sum (S : Finset ℕ) (f : World P → ℂ) (g : ℕ → World P → ℂ) :
    pair f (∑ p ∈ S, g p) = ∑ p ∈ S, pair f (g p) := by
  simp only [pair,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
theorem sum_pair (S : Finset ℕ) (f : ℕ → World P → ℂ) (g : World P → ℂ) :
    pair (∑ p ∈ S, f p) g = ∑ p ∈ S, pair (f p) g := by
  simp only [pair,Finset.sum_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
theorem squared (f : World P → ℂ) : 0 ≤ sqNorm f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 850000 in
theorem cs (f g : World P → ℂ) : ‖pair f g‖^2 ≤ sqNorm f * sqNorm g := by
  simpa only [MinorAction.form,MinorAction.energy,Complex.ofReal_one,one_mul,pair,sqNorm] using
    MinorAction.cs (show (0:ℝ) ≤ 1 from zero_le_one) Finset.univ f g

set_option maxHeartbeats 850000 in
theorem diagonal (p : ℕ) (f : World P → ℂ) : pair f (Q p f) = (sqNorm (Q p f):ℂ) := by
  rw [← pair_self,adjoint,projection]

set_option maxHeartbeats 850000 in
theorem cross (p q : ℕ) (f : World P → ℂ) :
    pair (Q p f) (Q q f) = (sqNorm (Q q (Q p f)):ℂ) := by
  rw [← diagonal,adjoint,adjoint,commute q p,projection]

end BPSW.MinorDifference
end

/- Adapted from BPSW.MinorInfluence in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorInfluence

open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

open BPSW.MinorDifference

set_option maxHeartbeats 850000 in
def Degree : ℕ → Finset ℕ → (World P → ℂ) → Prop
  | 0, S, f => ∀ p ∈ S, Q p f = 0
  | D+1, S, f => ∀ p ∈ S, Degree D (S.erase p) (Q p f)

set_option maxHeartbeats 850000 in
noncomputable def total (S : Finset ℕ) (f : World P → ℂ) := ∑ p ∈ S, Q p f
set_option maxHeartbeats 850000 in
noncomputable def cost (S : Finset ℕ) (f : World P → ℂ) := ∑ p ∈ S, sqNorm (Q p f)

set_option maxHeartbeats 850000 in
theorem first (S : Finset ℕ) (f : World P → ℂ) :
    pair f (total S f) = (cost S f:ℂ) := by
  simp only [total,cost,pair_sum,MinorDifference.diagonal,Complex.ofReal_sum]

set_option maxHeartbeats 850000 in
theorem second (S : Finset ℕ) (f : World P → ℂ) :
    sqNorm (total S f) = cost S f + ∑ p ∈ S, cost (S.erase p) (Q p f) := by
  apply Complex.ofReal_injective
  rw [← pair_self,total,sum_pair,Complex.ofReal_add,cost,Complex.ofReal_sum,
    Complex.ofReal_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [pair_sum,← Finset.add_sum_erase _ _ hp]
  simp only [cross,projection,cost,Complex.ofReal_sum]

set_option maxHeartbeats 850000 in
theorem bound {D : ℕ} {S : Finset ℕ} {f : World P → ℂ} (h : Degree D S f) :
    cost S f ≤ (D:ℝ)*sqNorm f := by
  induction D generalizing S f with
  | zero =>
    rw [Nat.cast_zero,zero_mul,cost]
    apply le_of_eq
    exact Finset.sum_eq_zero fun p hp => by simp [h p hp,sqNorm]
  | succ D ih =>
    have hn : sqNorm (total S f) ≤ (D+1:ℕ)* (cost S f:ℝ) := by
      rw [second,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((D:ℝ)*_)]
      refine add_le_add le_rfl ?_
      rw [cost,Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => ih (h p hp)
    have hp : 0 ≤ cost S f := Finset.sum_nonneg fun _ _ => squared _
    rcases hp.eq_or_lt with hz | hz
    · rw [← hz]
      exact mul_nonneg (by positivity) (squared _)
    have hc := (MinorDifference.cs f (total S f)).trans (mul_le_mul_of_nonneg_left hn (squared f))
    rw [first,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,sq,← mul_assoc,
      mul_comm (sqNorm f)] at hc
    exact le_of_mul_le_mul_right hc hz

end BPSW.MinorInfluence
end

