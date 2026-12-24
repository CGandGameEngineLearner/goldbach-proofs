import Conjectures.ArxivProblems.HoweOrderTwo.Part031
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.GroupTheory.OrderOfElement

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

/- Adapted from BPSW.GramPhysicalSpan in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.GramPhysicalSpan

open MinorCase (Data l)
open MinorMidpoint (Point grid res)
open MinorEdgeSpacing (height scaleY)
open MinorLine (Vec det)
open GramBasis (num)
open GramStrip (Base)

theorem span (d : Data) : MinorCase.Z d ≤ 10*d.b*2^d.i*2^d.y := by
  let A : ℕ := 2^d.i*2^d.y
  have hA : 0 < A := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hb : 0 < d.b := (by decide : 0 < (2:ℕ)^28).trans_le d.hb
  have hq := (GramGridSize.parameters d).1
  have h₂ : 2 ≤ 2*d.b*A := calc
    _ = 2*1 := rfl
    _ ≤ 2*(d.b*A) := Nat.mul_le_mul_left _ (Nat.mul_pos hb hA)
    _ = _ := (mul_assoc _ _ _).symm
  change 8*(l d+1)*A+2 ≤ _
  calc
    _ ≤ 8*d.b*A+2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)) _
    _ ≤ 8*d.b*A+2*d.b*A := Nat.add_le_add_left h₂ _
    _ = _ := by unfold A; ring

private theorem scale_gt_one {d : Data} {t : Point} (ht : t ∈ grid (res d)) :
    1 < scaleY d t := by
  have hy := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
  change 1 < MinorMidpoint.center (res d) t.2.1
  rw [MinorCenter.center_eq (MinorCenter.pos d)]
  exact ((MinorAxis.edge (MinorCenter.pos d) t.2.1).mp hy).1

theorem bound {d : Data} {t : Point} (ht : t ∈ grid (res d)) (b : Base)
    (hΔ : 2^d.i ≤ b.Δ) (hY : b.Y = 2^d.y) (hZ : b.Z = MinorCase.Z d)
    (hH : b.H = height d t) {x z : Vec} (hx : x ∈ b.E) (hz : z ∈ b.E) :
    |(num b.Δ x z:ℝ)| ≤ 40*(d.b:ℝ)*b.Y := by
  have hid : scaleY d t*(det x z:ℝ) = b.H x*(z.2:ℝ)-b.H z*(x.2:ℝ) := by
    rw [hH]
    simp only [height, MinorDirection.L, MinorCompanion.tau, det, Int.cast_sub, Int.cast_mul]
    ring
  have hclip (u : Vec) (hu : u ∈ b.E) : |(u.2:ℝ)| ≤ (b.Z:ℝ) := by
    have hab : |u.2| ≤ (b.Z:ℤ) :=
      abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp (b.clip u hu)).2)
    exact_mod_cast hab
  have hprod (u v : Vec) (hu : u ∈ b.E) (hv : v ∈ b.E) :
      |b.H u*(v.2:ℝ)| ≤ 2*(b.Z:ℝ) := by
    rw [abs_mul, abs_of_pos (zero_lt_one.trans (b.short u hu).1)]
    exact mul_le_mul (b.short u hu).2 (hclip v hv) (abs_nonneg _) (by norm_num)
  have hσ := scale_gt_one ht
  have hdet : |(det x z:ℝ)| ≤ 4*(b.Z:ℝ) := calc
    _ = 1*|(det x z:ℝ)| := (one_mul _).symm
    _ ≤ scaleY d t*|(det x z:ℝ)| := mul_le_mul_of_nonneg_right hσ.le (abs_nonneg _)
    _ = |scaleY d t*(det x z:ℝ)| := by rw [abs_mul, abs_of_pos (zero_lt_one.trans hσ)]
    _ = |b.H x*(z.2:ℝ)-b.H z*(x.2:ℝ)| := by rw [hid]
    _ ≤ |b.H x*(z.2:ℝ)| + |b.H z*(x.2:ℝ)| := abs_sub _ _
    _ ≤ 2*(b.Z:ℝ)+2*(b.Z:ℝ) := add_le_add (hprod x z hx hz) (hprod z x hz hx)
    _ = _ := by ring
  have hmul : (b.Δ:ℝ)*(num b.Δ x z:ℝ) = (det x z:ℝ) := by
    exact_mod_cast GramBasis.mul_num (b.dvd x hx z hz)
  have hΔ' : 0 < (b.Δ:ℝ) := by exact_mod_cast b.hΔ
  have hΔ'' : (↑(2^d.i:ℕ):ℝ) ≤ b.Δ := by exact_mod_cast hΔ
  have hspan : (b.Z:ℝ) ≤ 10*(d.b:ℝ)*(↑(2^d.i:ℕ):ℝ)*b.Y := by
    rw [hZ, hY]
    exact_mod_cast span d
  apply le_of_mul_le_mul_right _ hΔ'
  calc
    _ = |(det x z:ℝ)| := by rw [← hmul, abs_mul, abs_of_pos hΔ', mul_comm]
    _ ≤ 4*(b.Z:ℝ) := hdet
    _ ≤ 4*(10*(d.b:ℝ)*(↑(2^d.i:ℕ):ℝ)*b.Y) := mul_le_mul_of_nonneg_left hspan (by norm_num)
    _ = (40*(d.b:ℝ)*b.Y)*(↑(2^d.i:ℕ):ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hΔ'' (by positivity)

end BPSW.GramPhysicalSpan
end

/- Adapted from BPSW.GramPhysical in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramPhysical

open MinorLine GramBasis GramStrip MinorMidpoint MinorCase MinorTarget
open MinorEdgeSpacing (height)
open scoped ComplexConjugate
variable {d : Data} {t : Point} {E : Finset Vec} {Δ : ℕ}

set_option maxHeartbeats 850000 in
structure Valid (d : Data) (t : Point) (E : Finset Vec) (Δ : ℕ) : Prop where
  big : 2^d.i ≤ Δ
  dvd : ∀ x ∈ E, ∀ z ∈ E, (Δ:ℤ) ∣ det x z
  actual : ∀ x ∈ E, ∃ (X : MinorArray.Arr d.I d.P (width d.b+1))
    (q : MinorArray.Pick d.I (width d.b+1)),
    (X,x) ∈ space d t ∧ Δ = MinorArray.total (MinorMenu.drop X q)

set_option maxHeartbeats 850000 in
private theorem setup_short (h : Valid d t E Δ) :
    ∀ x ∈ E, 1 < height d t x ∧ height d t x ≤ 2 := by
  intro x hx
  obtain ⟨X, _, hX, _⟩ := h.actual x hx
  exact MinorEdgeSpacing.short (d := d) (t := t) (x := (X, x)) hX

set_option maxHeartbeats 850000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
noncomputable def setup (h : Valid d t E Δ) : Base where
  E := E
  Δ := Δ
  Y := 2^d.y
  Z := Z d
  H := height d t
  hΔ := (by positivity : 0 < (2:ℕ)^d.i).trans_le h.big
  linear := by
    intro u v i j
    simp only [height,MinorDirection.L,MinorCompanion.tau,point]
    push_cast
    ring
  clip := by
    intro x hx
    obtain ⟨X,q,hx',_⟩ := h.actual x hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).1).2
  short := setup_short (d := d) (t := t) (E := E) (Δ := Δ) h
  dvd := h.dvd

set_option maxHeartbeats 850000 in
noncomputable def rate (d : Data) := 2^15*(↑(2^d.y:ℕ):ℝ)^2/(d.b:ℝ)^63

set_option maxHeartbeats 850000 in
noncomputable def wave {G : ℕ} [NeZero G] (Δ Y : ℕ) (ξ : ZMod G) (x z : Vec) :=
  if |num Δ x z| ≤ (Y:ℤ) then GramProgression.phase ξ (num Δ x z) else 0

set_option maxHeartbeats 850000 in
theorem row (ht : t ∈ grid (res d)) (h : Valid d t E Δ)
    (ξ : ZMod (ArcTask.modulus d.b)) (hξ : ξ ∉ MinorKernel.U d.b (2^d.y))
    (x : Vec) (hx : x ∈ E) :
    (∑ y ∈ E, ‖GramSlicePhase.corr (setup h) ξ x y‖) ≤ rate d := by
  obtain ⟨m,hm,hm',hs⟩ := GramGridSize.minor_arc d ξ hξ
  obtain ⟨X,q,hx',hΔ⟩ := h.actual x hx
  obtain ⟨a,α,ha,hu,hlo,hhi,hw,ht'⟩ :=
    GramPhysicalAxis.exists_axis ht hx' q (setup h) hΔ rfl rfl hx
  have hb : 1 ≤ d.b := (by decide : 1 ≤ 2^28).trans d.hb
  have h1 : 1 ≤ d.b^64 := one_le_pow₀ hb
  have h2 : (d.b:ℝ)^64 ≤ m := by exact_mod_cast hm.le
  have h3 : (m:ℝ)*(d.b:ℝ)^64 ≤ (↑(2^d.y:ℕ):ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < d.b^64)).mp hm'
  exact GramStripRow.row (ξ:=ξ) (m:=m) (N:=(d.b:ℝ)) a (x:=x) hx ha hu (by exact_mod_cast hb) hlo hhi hw ht'
    (fun _ hz => GramPhysicalSpan.bound ht (setup h) h.big rfl rfl rfl hx hz)
    hs (show 2 ≤ m by omega) h2 h3 (GramGridSize.log_bound d hm hm')

set_option maxHeartbeats 850000 in
theorem bound (ht : t ∈ grid (res d)) (h : Valid d t E Δ)
    (ξ : ZMod (ArcTask.modulus d.b)) (hξ : ξ ∉ MinorKernel.U d.b (2^d.y))
    (u v : Vec → ℂ) :
    ‖∑ x ∈ E, ∑ y ∈ E, conj (u x)*wave Δ (2^d.y) ξ x y*v y‖^2 ≤
      rate d*(∑ x ∈ E, ‖u x‖^2)*(∑ y ∈ E, ‖v y‖^2) := by
  have he : wave Δ (2^d.y) ξ = GramSlicePhase.K (setup h) ξ := by
    funext x z
    unfold wave GramSlicePhase.K
    by_cases hz : |num Δ x z| ≤ (↑(2^d.y:ℕ):ℤ)
    · rw [if_pos hz,if_pos (show GramCuts.close (setup h) x z from hz)]; rfl
    · rw [if_neg hz,if_neg (show ¬GramCuts.close (setup h) x z from hz)]
  rw [he]
  exact GramScalar.bound E (cols (setup h)) (extend (setup h))
    (GramSlicePhase.K (setup h) ξ) (row ht h ξ hξ) u v

end BPSW.GramPhysical
end

/- Adapted from BPSW.GramTransform in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.GramTransform

open GramProgression (phase)

variable {G : ℕ} [NeZero G]

noncomputable def ft (T : Finset ℕ) (u : ℕ → ℂ) (ξ : ZMod G) : ℂ :=
  ∑ c ∈ T, u c * phase ξ (c:ℤ)

private theorem phase_sub (ξ : ZMod G) (c e : ℤ) :
    phase ξ c * conj (phase ξ e) = phase ξ (c-e) := by
  unfold phase
  rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
    Int.cast_sub, mul_sub, sub_eq_add_neg]

private theorem char_sum {c e : ℕ} (hc : c < G) (he : e < G) :
    (∑ ξ : ZMod G, phase ξ ((c:ℤ)-e)) = if c = e then (G:ℂ) else 0 := by
  let p : ZMod G := (↑((c:ℤ)-(e:ℤ)) : ZMod G)
  have hz : p = 0 ↔ c = e := by
    dsimp only [p]
    simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    constructor
    · intro h
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt he] using
        congrArg ZMod.val h
    · exact congrArg (fun n : ℕ => (n:ZMod G))
  have hfull := ArcOrtho.full p
  change (∑ ξ : ZMod G, phase ξ ((c:ℤ)-e))/(G:ℂ) = _ at hfull
  have hG : (G:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne G
  calc
    _ = ((∑ ξ : ZMod G, phase ξ ((c:ℤ)-e))/(G:ℂ))*(G:ℂ) := (div_mul_cancel₀ _ hG).symm
    _ = _ := by
      by_cases h : c = e
      · rw [hfull, if_pos (hz.mpr h), if_pos h, one_mul]
      · rw [hfull, if_neg (fun hp => h (hz.mp hp)), if_neg h, zero_mul]

private theorem expand (T : Finset ℕ) (u : ℕ → ℂ) (ξ : ZMod G) :
    (↑(‖ft T u ξ‖^2):ℂ) =
      ∑ c ∈ T, ∑ e ∈ T, (u c*conj (u e))*phase ξ ((c:ℤ)-e) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ft]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  rw [← phase_sub]
  ring

theorem parseval (T : Finset ℕ) (hT : ∀ c ∈ T, c < G) (u : ℕ → ℂ) :
    (∑ ξ : ZMod G, ‖ft T u ξ‖^2) = (G:ℝ)*∑ c ∈ T, ‖u c‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  calc
    _ = ∑ c ∈ T, ∑ e ∈ T, ∑ ξ : ZMod G, (u c*conj (u e))*phase ξ ((c:ℤ)-e) := by
      simp_rw [expand]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c ∈ T, (G:ℂ)*(↑(‖u c‖^2):ℂ) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.sum_eq_single_of_mem c hc]
      · rw [← Finset.mul_sum, char_sum (hT c hc) (hT c hc), if_pos rfl,
          Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
      · intro e he hne
        rw [← Finset.mul_sum, char_sum (hT c hc) (hT e he), if_neg hne.symm, mul_zero]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem bound {α : Type} (E : Finset α) (T : Finset ℕ) (hT : ∀ c ∈ T, c < G)
    (U : Finset (ZMod G)) (u : α → ℕ → ℂ) :
    (∑ ξ ∈ U, ∑ x ∈ E, ‖ft T (u x) ξ‖^2) ≤ (G:ℝ)*∑ x ∈ E, ∑ c ∈ T, ‖u x c‖^2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← parseval T hT (u x)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _ => sq_nonneg _)

end BPSW.GramTransform
end

/- Adapted from BPSW.GramTagLift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramTagLift

open MinorLine GramBasis GramPhysical GramProgression GramTransform
open MinorMidpoint MinorCase
open scoped ComplexConjugate
variable {d : Data} {t : Point} {E : Finset Vec} {Δ : ℕ}
set_option maxHeartbeats 850000 in
abbrev Index := Vec × ℕ

set_option maxHeartbeats 850000 in
noncomputable def raw (d : Data) (Δ : ℕ) (x y : Index) : ℂ :=
  if |num Δ x.1 y.1| ≤ (↑(2^d.y:ℕ):ℤ)
  then MinorKernel.κ d.b (2^d.y) (num Δ x.1 y.1-x.2+y.2) else 0

set_option maxHeartbeats 850000 in
noncomputable def minor (d : Data) := Finset.univ \ MinorKernel.U d.b (2^d.y)

set_option maxHeartbeats 850000 in
noncomputable def mode (d : Data) (Δ : ℕ) (ξ : ZMod (ArcTask.modulus d.b)) (x y : Index) :=
  conj (phase ξ x.2) * wave Δ (2^d.y) ξ x.1 y.1 * phase ξ y.2

set_option maxHeartbeats 850000 in
theorem entry (d : Data) (Δ : ℕ) (x y : Index) :
    raw d Δ x y = (∑ ξ ∈ minor d, mode d Δ ξ x y)/(ArcTask.modulus d.b:ℂ) := by
  by_cases h : |num Δ x.1 y.1| ≤ (↑(2^d.y:ℕ):ℤ)
  · rw [raw,if_pos h,MinorKernel.κ,ArcOrtho.kernel]
    refine congrArg (· /(ArcTask.modulus d.b:ℂ)) (Finset.sum_congr rfl fun ξ _ => ?_)
    unfold mode wave
    rw [if_pos h]
    unfold phase
    rw [← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    apply congrArg ZMod.stdAddChar
    push_cast
    ring
  · simp only [mode,raw,wave,if_neg h,mul_zero,zero_mul,Finset.sum_const_zero,zero_div]

set_option maxHeartbeats 850000 in
noncomputable def one (d : Data) (Δ : ℕ) (E : Finset Vec) (T : Finset ℕ)
    (u v : Index → ℂ) (ξ : ZMod (ArcTask.modulus d.b)) :=
  ∑ x ∈ E, ∑ y ∈ E, conj (ft T (fun c => u (x,c)) ξ) *
    wave Δ (2^d.y) ξ x y * ft T (fun a => v (y,a)) ξ

set_option maxHeartbeats 850000 in
private theorem expand (d : Data) (Δ : ℕ) (E : Finset Vec) (T : Finset ℕ)
    (u v : Index → ℂ) (ξ : ZMod (ArcTask.modulus d.b)) :
    one d Δ E T u v ξ =
      ∑ x ∈ E ×ˢ T, ∑ y ∈ E ×ˢ T, conj (u x) * mode d Δ ξ x y * v y := by
  simp only [one,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ft,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mode]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

set_option maxHeartbeats 850000 in
theorem identity (d : Data) (Δ : ℕ) (E : Finset Vec) (T : Finset ℕ)
    (u v : Index → ℂ) :
    (∑ x ∈ E ×ˢ T, ∑ y ∈ E ×ˢ T, conj (u x) * raw d Δ x y * v y) =
      (∑ ξ ∈ minor d, one d Δ E T u v ξ)/(ArcTask.modulus d.b:ℂ) := by
  simp_rw [expand]
  conv_rhs => rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [entry,← mul_div_assoc,div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul]

end BPSW.GramTagLift
end

/- Adapted from BPSW.GramEnds in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramEnds

open MinorCase MinorMidpoint MinorTarget MinorArray MinorEnvironment
open MinorLine (Vec det)
open GramTagLift (Index)
open PairTags (tags)
open MinorEdgeSpacing (prim)
variable {d : Data} {t : Point}

set_option maxHeartbeats 850000 in
abbrev Draw (d : Data) := MinorPad.Draw d.I d.P (width d.b)
set_option maxHeartbeats 850000 in
abbrev Filler (d : Data) := Arr d.I d.P (width d.b)
set_option maxHeartbeats 850000 in
abbrev Selection (d : Data) := Pick d.I (width d.b+1)

set_option maxHeartbeats 850000 in
def site (d : Data) (r : Draw d) (x : Index) : Site d :=
  (fill r.1 r.2 (d.r x.2),x.1)

set_option maxHeartbeats 850000 in
def Allowed (d : Data) (r : Draw d) :=
  Nat.log 2 (total r.2) = d.i ∧ MinorArray.Unique r.2

set_option maxHeartbeats 850000 in
noncomputable def ends (d : Data) (t : Point) (r : Draw d) :=
  (MinorPlace.clip (Z d) ×ˢ tags d.I d.P d.y).filter fun x =>
    site d r x ∈ space d t ∧ ∀ i j, r.2 j i ≠ d.r x.2 i

set_option maxHeartbeats 850000 in
noncomputable def seen (d : Data) (t : Point) (r : Draw d) (w : Choice d) :=
  (ends d t r).filter fun x => observed (r.2,x.1) w

variable {r : Draw d} {x y : Index} {w : Choice d}

set_option maxHeartbeats 850000 in
theorem mem : x ∈ ends d t r ↔ (x.1 ∈ MinorPlace.clip (Z d) ∧ x.2 ∈ tags d.I d.P d.y) ∧
    site d r x ∈ space d t ∧ ∀ i j, r.2 j i ≠ d.r x.2 i := by
  simp only [ends,Finset.mem_filter,Finset.mem_product]

set_option maxHeartbeats 850000 in
theorem holds : x ∈ seen d t r w ↔ x ∈ ends d t r ∧ observed (r.2,x.1) w :=
  Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem recover (hx : x ∈ ends d t r) :
    TagChoice.product (fun i => (site d r x).1 (r.1 i) i) = x.2 := by
  simp only [site,fill_apply_same]
  exact d.sec _ (mem.mp hx).1.2

set_option maxHeartbeats 850000 in
theorem delete (d : Data) (r : Draw d) (x : Index) :
    MinorMenu.drop (site d r x).1 r.1 = r.2 := by
  funext j i
  exact fill_apply_succAbove _ _ _ i j

set_option maxHeartbeats 850000 in
theorem inject {q : Selection d} {D D' : Filler d}
    (hx : x ∈ ends d t (q,D)) (hy : y ∈ ends d t (q,D'))
    (he : site d (q,D) x = site d (q,D') y) : D = D' ∧ x = y := by
  have hd := congrArg (fun z : Site d => MinorMenu.drop z.1 q) he
  change MinorMenu.drop (site d (q,D) x).1 (q,D).1 =
      MinorMenu.drop (site d (q,D') y).1 (q,D').1 at hd
  rw [delete,delete] at hd
  refine ⟨hd,Prod.ext (congrArg Prod.snd he) ?_⟩
  rw [← recover hx,← recover hy,he]

set_option maxHeartbeats 850000 in
theorem common (hr : Allowed d r) (hx : x ∈ seen d t r w) (hy : y ∈ seen d t r w) :
    (total r.2:ℤ) ∣ det x.1 y.1 := by
  obtain ⟨hx,h1⟩ := holds.mp hx
  obtain ⟨hy,h2⟩ := holds.mp hy
  rw [Int.natCast_dvd,MinorSlotDvd.dvd_iff d.hf (le_trans (by decide) d.hg) _ hr.2]
  intro i j
  rw [← Int.natCast_dvd]
  exact (MinorProjective.eq_iff (MinorTag.is_prime d.hf (r.2 j) i)
    (prim (mem.mp hx).2.1) (prim (mem.mp hy).2.1)).mp ((h1 i j).symm.trans (h2 i j))

set_option maxHeartbeats 850000 in
theorem valid (hr : Allowed d r) (t : Point) (w : Choice d) :
    GramPhysical.Valid d t ((seen d t r w).image Prod.fst) (total r.2) := by
  refine ⟨?_,?_,?_⟩
  · rw [← hr.1]
    exact Nat.pow_log_le_self _ (MinorPieces.size d.hf r.2).1.ne'
  · intro z hz u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact common hr hx hy
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(site d r x).1,r.1,(mem.mp (holds.mp hx).1).2.1,by rw [delete]⟩

end BPSW.GramEnds
end

/- Adapted from BPSW.GramOwn in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramOwn

open MinorCase MinorMidpoint MinorTarget MinorArray MinorEnvironment
open MinorLine (Vec det)
open GramTagLift (Index)
open PairTags (tags)
open MinorEdgeSpacing (prim)
variable {d : Data} {t : Point}

open GramEnds MinorActualDegree MinorNetwork
open MinorFreshSlotsCore (fresh)
open MinorSwapMean (ave splice)
open MinorOneCode (slots_sub code_on)
open MinorOrbit (sqNorm)
variable {r : Draw d} {x y : Index} {w : Choice d} {f : Family d}

set_option maxHeartbeats 850000 in
noncomputable def value (d : Data) (r : Draw d) (f : Family d) (x : Index) :=
  ave (fresh (d.r x.2)) (f (site d r x))

set_option maxHeartbeats 850000 in
theorem retained (hx : x ∈ ends d t r) (v : Choice d)
    (ho : observed (site d r x) (splice (fresh (d.r x.2)) w v)) :
    observed (r.2,x.1) w := by
  intro i j
  have hn : (r.2 j i).val ∉ fresh (d.r x.2) := by
    intro h
    obtain ⟨k,hk⟩ := MinorFreshSlotsCore.mem_fresh.mp h
    have hi : i = k := by
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
        i.property k.property hne) (r.2 j i).property
        (show (r.2 j i).val ∈ d.P k.val by rw [hk]; exact (d.r x.2 k).property)
    subst k
    exact (GramEnds.mem.mp hx).2.2 i j (Subtype.ext hk)
  have hs : (index r.2 i j).val ∈ MinorInitialSupport.slots (site d r x).1 := by
    simp only [site,MinorFreshSlotsCore.fill]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩)
  have h := code_on ho (index r.2 i j) hs
  have hh : splice (fresh (d.r x.2)) w v (index r.2 i j) = w (index r.2 i j) :=
    if_neg hn
  exact hh.symm.trans h

set_option maxHeartbeats 850000 in
theorem support (hf : Good d t f) (hx : x ∈ ends d t r)
    (hne : value d r f x w ≠ 0) : x ∈ seen d t r w := by
  refine holds.mpr ⟨hx,?_⟩
  by_contra h
  apply hne
  unfold value ave
  rw [Finset.sum_eq_zero,zero_div]
  intro v _
  by_contra hn
  exact h (retained hx v (hf.1 _ (GramEnds.mem.mp hx).2.1 _ hn))

set_option maxHeartbeats 850000 in
theorem bound (hf : Good d t f) (hx : x ∈ ends d t r) :
    sqNorm (value d r f x) ≤ (1/(↑(2^d.y:ℕ):ℝ))*sqNorm (f (site d r x)) := by
  have hsub : fresh (d.r x.2) ⊆ MinorInitialSupport.slots (site d r x).1 := by
    simp only [site,MinorFreshSlotsCore.fill]
    exact Finset.subset_union_right
  have htag := (GramEnds.mem.mp hx).1.2
  have hw := MinorFreshSlotsCore.weight d.hf (le_trans (by decide) d.hg) (d.r x.2)
  rw [d.sec _ htag] at hw
  have hy : 2^d.y ≤ x.2 := (PairTags.bounds d.hf d.hg _ _ htag).2.1
  have hw' := hw.trans (one_div_le_one_div_of_le
    (by positivity : 0 < (↑(2^d.y:ℕ):ℝ)) (by exact_mod_cast hy))
  refine (MinorOwnMean.bound (hsub.trans (slots_sub d _))
    (MinorOneCode.patternAt d (site d r x)) _ ?_).trans
      (mul_le_mul_of_nonneg_right hw' (MinorDifference.squared _))
  exact fun w hw p hp => code_on (hf.1 _ (GramEnds.mem.mp hx).2.1 w hw) p (hsub hp)

end BPSW.GramOwn
end

/- Adapted from BPSW.GramCauchy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramCauchy

variable {α : Type} {R : ℝ}

set_option maxHeartbeats 850000 in
theorem sum (E : Finset α) (z : α → ℂ) (u v : α → ℝ)
    (hr : 0 ≤ R) (hu : ∀ i ∈ E, 0 ≤ u i) (hv : ∀ i ∈ E, 0 ≤ v i)
    (h : ∀ i ∈ E, ‖z i‖^2 ≤ R*u i*v i) :
    ‖∑ i ∈ E, z i‖^2 ≤ R*(∑ i ∈ E, u i)*(∑ i ∈ E, v i) := by
  let X (i : α) := Real.sqrt (R*u i)
  let Y (i : α) := Real.sqrt (v i)
  have he : ‖∑ i ∈ E, z i‖ ≤ ∑ i ∈ E, X i*Y i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    unfold X Y
    rw [← Real.sqrt_mul (mul_nonneg hr (hu i hi))]
    exact Real.le_sqrt_of_sq_le (h i hi)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq E X Y).trans_eq ?_)
  rw [Finset.mul_sum E u R]
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun i hi =>
    Real.sq_sqrt (mul_nonneg hr (hu i hi))) (Finset.sum_congr rfl fun i hi =>
    Real.sq_sqrt (hv i hi))

set_option maxHeartbeats 850000 in
theorem weighted (E : Finset α) (w : α → ℝ) (z : α → ℂ) (u v : α → ℝ)
    (hr : 0 ≤ R) (hw : ∀ i ∈ E, 0 ≤ w i)
    (hu : ∀ i ∈ E, 0 ≤ u i) (hv : ∀ i ∈ E, 0 ≤ v i)
    (h : ∀ i ∈ E, ‖z i‖^2 ≤ R*u i*v i) :
    ‖∑ i ∈ E, (w i:ℂ)*z i‖^2 ≤ R*(∑ i ∈ E, w i*u i)*(∑ i ∈ E, w i*v i) := by
  refine sum E _ (fun i => w i*u i) (fun i => w i*v i) hr
    (fun i hi => mul_nonneg (hw i hi) (hu i hi))
    (fun i hi => mul_nonneg (hw i hi) (hv i hi)) ?_
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi),mul_pow]
  exact (mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)).trans_eq (by ring)

end BPSW.GramCauchy
end

/- Adapted from BPSW.GramDiagonal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.GramDiagonal

def Bound {α : Type} (E : Finset α) (A : α → α → ℂ) (R : ℝ) : Prop :=
  ∀ u v : α → ℂ, ‖∑ x ∈ E, ∑ y ∈ E, conj (u x)*A x y*v y‖^2 ≤
    R*(∑ x ∈ E, ‖u x‖^2)*(∑ y ∈ E, ‖v y‖^2)

variable {α : Type} {E : Finset α} {A : α → α → ℂ} {R : ℝ}

private noncomputable def form (E : Finset α) (A : α → α → ℂ) (u v : α → ℂ) : ℂ :=
  ∑ x ∈ E, ∑ y ∈ E, conj (u x)*A x y*v y

private noncomputable def gate (r : α → ℕ) (p : ℕ) (u : α → ℂ) (x : α) : ℂ :=
  if r x = p then u x else 0

private theorem gate_energy (E : Finset α) (r : α → ℕ) (u : α → ℂ) :
    (∑ p ∈ E.image r, ∑ x ∈ E, ‖gate r p u x‖^2) = ∑ x ∈ E, ‖u x‖^2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single_of_mem (r x) (Finset.mem_image_of_mem r hx)]
  · simp [gate]
  · intro p _ hp
    simp [gate, hp.symm]

private theorem block_eq (E : Finset α) (A : α → α → ℂ) (r : α → ℕ) (u v : α → ℂ) :
    form E (fun x y => if r x = r y then A x y else 0) u v =
      ∑ p ∈ E.image r, form E A (gate r p u) (gate r p v) := by
  unfold form
  rw [Finset.sum_comm (s:=E.image r) (t:=E)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm (s:=E.image r) (t:=E)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single_of_mem (r x) (Finset.mem_image_of_mem r hx)]
  · by_cases he : r x = r y
    · simp [gate, he]
    · have hn : r y ≠ r x := fun hh => he hh.symm
      simp [gate, he, hn]
  · intro p _ hp
    simp only [gate, if_neg hp.symm, map_zero, zero_mul]

private theorem keep_one (hR : 0 ≤ R) (h : Bound E A R) (r : α → ℕ) :
    Bound E (fun x y => if r x = r y then A x y else 0) R := by
  intro u v
  change ‖form E (fun x y => if r x = r y then A x y else 0) u v‖^2 ≤ _
  rw [block_eq]
  have hh := GramCauchy.sum (E.image r) (fun p => form E A (gate r p u) (gate r p v))
    (fun p => ∑ x ∈ E, ‖gate r p u x‖^2) (fun p => ∑ x ∈ E, ‖gate r p v x‖^2)
    hR (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun p _ => h (gate r p u) (gate r p v))
  rw [gate_energy, gate_energy] at hh
  exact hh

private theorem remove_one (hR : 0 ≤ R) (h : Bound E A R) (r : α → ℕ) :
    Bound E (fun x y => if r x ≠ r y then A x y else 0) (4*R) := by
  intro u v
  let D (x y : α) := if r x = r y then A x y else 0
  change ‖form E (fun x y => if r x ≠ r y then A x y else 0) u v‖^2 ≤ _
  have hd : form E (fun x y => if r x ≠ r y then A x y else 0) u v =
      form E A u v - form E D u v := by
    unfold form
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases he : r x = r y <;> simp [D, he]
  rw [hd]
  have hA := h u v
  have hD := keep_one hR h r u v
  change ‖form E A u v‖^2 ≤ _ at hA
  change ‖form E D u v‖^2 ≤ _ at hD
  calc
    _ ≤ (‖form E A u v‖ + ‖form E D u v‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ _ := by nlinarith only [hA, hD, sq_nonneg (‖form E A u v‖-‖form E D u v‖)]

theorem remove {ι : Type} (hR : 0 ≤ R) (h : Bound E A R) (I : Finset ι) (r : ι → α → ℕ) :
    Bound E (fun x y => if ∀ i ∈ I, r i x ≠ r i y then A x y else 0) (4^I.card*R) := by
  induction I using Finset.induction_on with
  | empty => simpa using h
  | insert i I hi ih =>
      have hstep := remove_one (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) _) hR) ih (r i)
      have heq : (fun x y => if r i x ≠ r i y then
          (if ∀ j ∈ I, r j x ≠ r j y then A x y else 0) else 0) =
          (fun x y => if ∀ j ∈ insert i I, r j x ≠ r j y then A x y else 0) := by
        funext x y
        simp only [Finset.forall_mem_insert]
        by_cases he : r i x = r i y <;> simp [he]
      rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      rwa [heq] at hstep

end BPSW.GramDiagonal
end

/- Adapted from BPSW.GramRaw in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramRaw

open MinorLine GramBasis GramPhysical GramProgression GramTransform
open MinorMidpoint MinorCase
open scoped ComplexConjugate
variable {d : Data} {t : Point} {E : Finset Vec} {Δ : ℕ}

open GramTagLift

set_option maxHeartbeats 850000 in
theorem bound (ht : t ∈ grid (res d)) (h : Valid d t E Δ) (T : Finset ℕ)
    (hT : ∀ c ∈ T, c < ArcTask.modulus d.b) (u v : Index → ℂ) :
    ‖∑ x ∈ E ×ˢ T, ∑ y ∈ E ×ˢ T, conj (u x)*raw d Δ x y*v y‖^2 ≤
      rate d*(∑ x ∈ E ×ˢ T, ‖u x‖^2)*(∑ y ∈ E ×ˢ T, ‖v y‖^2) := by
  let G := ArcTask.modulus d.b
  let M (w : Index → ℂ) (ξ : ZMod G) := ∑ z ∈ E, ‖ft T (fun c => w (z,c)) ξ‖^2
  let P (w : Index → ℂ) := ∑ x ∈ E ×ˢ T, ‖w x‖^2
  have hn (w) (ξ) : 0 ≤ M w ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (w) : (∑ ξ ∈ minor d, M w ξ) ≤ (G:ℝ)*P w := by
    unfold P
    rw [Finset.sum_product]
    exact GramTransform.bound E T hT (minor d) (fun x c => w (x,c))
  have hr : 0 ≤ rate d := by unfold rate; positivity
  have hh := GramCauchy.sum (minor d) (one d Δ E T u v) (M u) (M v) hr
    (fun ξ _ => hn u ξ) (fun ξ _ => hn v ξ) (fun ξ hξ =>
      GramPhysical.bound ht h ξ (Finset.mem_sdiff.mp hξ).2
        (fun x => ft T (fun c => u (x,c)) ξ) (fun x => ft T (fun c => v (x,c)) ξ))
  have hp : 0 ≤ (G:ℝ)*P u :=
    le_trans (Finset.sum_nonneg fun i _ => hn u i) (hb u)
  have hG : 0 < (G:ℝ) := by exact_mod_cast (NeZero.pos G)
  rw [GramTagLift.identity,norm_div,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (pow_pos hG 2)).mpr
  refine hh.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb u) hr) (hb v)
    (Finset.sum_nonneg fun i _ => hn v i) (mul_nonneg hr hp)).trans_eq ?_
  change rate d*((G:ℝ)*P u)*((G:ℝ)*P v) = rate d*P u*P v*(G:ℝ)^2
  ring

end BPSW.GramRaw
end

/- Adapted from BPSW.GramCoprime in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.GramCoprime

open MinorCase (Data)
open MinorMidpoint (Point Choice grid res)
open MinorArray (total)
open GramTagLift (Index raw)
open GramDiagonal (Bound)
open GramEnds (Draw Allowed seen)

set_option maxHeartbeats 850000 in
noncomputable def kernel (d : Data) (Δ : ℕ) (x y : Index) : ℂ :=
  if y.2.Coprime x.2 then raw d Δ x y else 0

set_option maxHeartbeats 850000 in
theorem restrict {α : Type} {S T : Finset α} {A : α → α → ℂ} {R : ℝ}
    (hST : S ⊆ T) (h : Bound T A R) : Bound S A R := by
  intro u v
  let extend (f : α → ℂ) (x : α) := if x ∈ S then f x else 0
  have henergy (f : α → ℂ) :
      (∑ x ∈ T, ‖extend f x‖^2) = ∑ x ∈ S, ‖f x‖^2 := calc
    _ = ∑ x ∈ S, ‖extend f x‖^2 :=
      (Finset.sum_subset hST (fun x _ hx => by simp [extend, hx])).symm
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [extend, if_pos hx]
  have hform : (∑ x ∈ T, ∑ y ∈ T, conj (extend u x)*A x y*extend v y) =
      ∑ x ∈ S, ∑ y ∈ S, conj (u x)*A x y*v y := calc
    _ = ∑ x ∈ S, ∑ y ∈ T, conj (extend u x)*A x y*extend v y :=
      (Finset.sum_subset hST (fun x _ hx => by simp [extend, hx])).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [show extend u x = u x from if_pos hx]
      calc
        _ = ∑ y ∈ S, conj (u x)*A x y*extend v y :=
          (Finset.sum_subset hST (fun y _ hy => by simp [extend, hy])).symm
        _ = _ := Finset.sum_congr rfl fun y hy => by simp only [extend, if_pos hy]
  have hh := h (extend u) (extend v)
  rw [hform, henergy, henergy] at hh
  exact hh

set_option maxHeartbeats 850000 in
theorem bound {d : Data} {t : Point} {r : Draw d}
    (ht : t ∈ grid (res d)) (hr : Allowed d r) (w : Choice d) :
    Bound (seen d t r w) (kernel d (total r.2)) (4^8000*GramPhysical.rate d) := by
  let S := seen d t r w
  let E := S.image Prod.fst
  let T := PairTags.tags d.I d.P d.y
  have htag {x : Index} (hx : x ∈ S) : x.2 ∈ T :=
    (GramEnds.mem.mp (GramEnds.holds.mp hx).1).1.2
  have hsub : S ⊆ E ×ˢ T := fun x hx =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, htag hx⟩
  have hT : ∀ c ∈ T, c < ArcTask.modulus d.b := fun c hc =>
    (PairTags.bounds d.hf d.hg _ c hc).2.2.1.trans (MinorKernel.modulus d.box)
  have hraw : Bound (E ×ˢ T) (raw d (total r.2)) (GramPhysical.rate d) :=
    GramRaw.bound ht (GramEnds.valid hr t w) T hT
  have hR : 0 ≤ GramPhysical.rate d := by unfold GramPhysical.rate; positivity
  let label (i : ℕ) (x : Index) := TagChoice.extend (d.r x.2) i
  have hmask := GramDiagonal.remove hR (restrict hsub hraw) d.I label
  rw [d.hf.card] at hmask
  have hiff (x y : Index) (hx : x ∈ S) (hy : y ∈ S) :
      (∀ i ∈ d.I, label i x ≠ label i y) ↔ y.2.Coprime x.2 := by
    have hcop : (TagChoice.product (d.r x.2)).Coprime (TagChoice.product (d.r y.2)) ↔
        y.2.Coprime x.2 := by
      rw [d.sec _ (htag hx), d.sec _ (htag hy), Nat.coprime_comm]
    have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
    rw [← hcop, MinorTag.coprime_iff d.hf hg]
    constructor
    · intro h i he
      exact (h i.val i.property) (by
        simpa only [label, TagChoice.extend, dif_pos i.property] using congrArg Subtype.val he)
    · intro h i hi he
      apply h ⟨i,hi⟩
      apply Subtype.ext
      simpa only [label, TagChoice.extend, dif_pos hi] using he
  intro u v
  have heq : (∑ x ∈ S, ∑ y ∈ S, conj (u x)*kernel d (total r.2) x y*v y) =
      ∑ x ∈ S, ∑ y ∈ S,
        conj (u x)*(if ∀ i ∈ d.I, label i x ≠ label i y then raw d (total r.2) x y else 0)*v y := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    by_cases hc : y.2.Coprime x.2
    · simp only [kernel, if_pos hc, if_pos ((hiff x y hx hy).mpr hc)]
    · have hn : ¬ ∀ i ∈ d.I, label i x ≠ label i y := fun hh => hc ((hiff x y hx hy).mp hh)
      simp only [kernel, if_neg hc, if_neg hn]
  change ‖∑ x ∈ S, ∑ y ∈ S, conj (u x)*kernel d (total r.2) x y*v y‖^2 ≤ _
  rw [heq]
  exact hmask u v

end BPSW.GramCoprime
end

/- Adapted from BPSW.GramJoin in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramJoin

open MinorCase MinorMidpoint MinorTarget MinorArray MinorEnvironment
open MinorLine (Vec det)
open GramTagLift (Index)
open PairTags (tags)
open MinorEdgeSpacing (prim)
variable {d : Data} {t : Point}

open GramEnds MinorActualDegree MinorNetwork
open MinorFreshSlotsCore (fresh)
open MinorSwapMean (ave splice)
open MinorOneCode (slots_sub code_on)
open MinorOrbit (sqNorm)
variable {r : Draw d} {x y : Index} {w : Choice d} {f : Family d}

open MinorEdgeWeights (links)
open MinorEdgeSplit (own clean)
open MinorArrowReverse (rev)
open GramBasis (num)
open GramOwn (value)
open scoped ComplexConjugate
variable {e : Edge d} {g : Family d}

set_option maxHeartbeats 850000 in
def src (e : Edge d) : Index := (e.2.1,e.1.1.2)
set_option maxHeartbeats 850000 in
def dst (e : Edge d) : Index := (e.2.2,e.1.1.1)
set_option maxHeartbeats 850000 in
def OK (r : Draw d) (x y : Index) :=
  y.2.Coprime x.2 ∧ (total r.2:ℤ) ∣ det x.1 y.1 ∧
    |num (total r.2) x.1 y.1| ≤ (↑(2^d.y:ℕ):ℤ)
set_option maxHeartbeats 850000 in
def arrow (r : Draw d) (x y : Index) : Edge d :=
  (((y.2,x.2),r,num (total r.2) x.1 y.1),x.1,y.1)
set_option maxHeartbeats 850000 in
noncomputable def group (d : Data) (t : Point) (r : Draw d) :=
  (links d t).filter fun e => e.1.2.1 = r

set_option maxHeartbeats 850000 in
theorem allowed (he : e ∈ links d t) : Allowed d e.1.2.1 := by
  have h := (Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1).2
  exact ⟨h.1,h.2.1.1⟩

set_option maxHeartbeats 850000 in
theorem data (he : e ∈ links d t) :
    src e ∈ ends d t e.1.2.1 ∧ dst e ∈ ends d t e.1.2.1 ∧
    OK e.1.2.1 (src e) (dst e) ∧ arrow e.1.2.1 (src e) (dst e) = e := by
  obtain ⟨ha,hs,ht⟩ := MinorEdgeWeights.mem.mp he
  obtain ⟨hmem,_,hacc,hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨hpair,hclip⟩ := Finset.mem_product.mp hmem
  obtain ⟨hgood,hw⟩ := Finset.mem_product.mp hpair
  obtain ⟨htags,hcop⟩ := Finset.mem_filter.mp hgood
  obtain ⟨hy,hx⟩ := Finset.mem_product.mp htags
  obtain ⟨hc,hc'⟩ := Finset.mem_product.mp hclip
  have hn : num (total e.1.2.1.2) e.2.1 e.2.2 = e.1.2.2 := by
    have hp := (MinorPieces.size d.hf e.1.2.1.2).1
    rw [num,hd,Int.mul_ediv_cancel_left _ (by positivity : (total e.1.2.1.2:ℤ) ≠ 0)]
  refine ⟨GramEnds.mem.mpr ⟨⟨hc,hx⟩,hs,hacc.2.2⟩,
    GramEnds.mem.mpr ⟨⟨hc',hy⟩,ht,hacc.2.1⟩,⟨hcop,⟨_,hd⟩,?_⟩,?_⟩
  · change |num (total e.1.2.1.2) e.2.1 e.2.2| ≤ _
    rw [hn]
    exact abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp hw).2)
  · simp only [arrow,src,dst,hn]

set_option maxHeartbeats 850000 in
theorem back (hr : Allowed d r) (hx : x ∈ ends d t r) (hy : y ∈ ends d t r)
    (h : OK r x y) : arrow r x y ∈ group d t r := by
  obtain ⟨⟨hc,ht⟩,hs,ha⟩ := GramEnds.mem.mp hx
  obtain ⟨⟨hc',ht'⟩,hs',ha'⟩ := GramEnds.mem.mp hy
  refine Finset.mem_filter.mpr ⟨MinorEdgeWeights.mem.mpr ⟨?_,hs,hs'⟩,rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,
    Finset.mem_product.mpr ⟨hc,hc'⟩⟩,hr.1,⟨hr.2,ha',ha⟩,(GramBasis.mul_num h.2.1).symm⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht',ht⟩,h.1⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr (abs_le.mp h.2.2)⟩

set_option maxHeartbeats 850000 in
noncomputable def pairs (d : Data) (t : Point) (r : Draw d) :=
  (ends d t r ×ˢ ends d t r).filter fun z => OK r z.1 z.2

set_option maxHeartbeats 850000 in
theorem into (he : e ∈ group d t r) :
    (src e,dst e) ∈ pairs d t r ∧ arrow r (src e) (dst e) = e := by
  obtain ⟨h,rfl⟩ := Finset.mem_filter.mp he
  obtain ⟨hx,hy,hp,hb⟩ := data h
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hp⟩,hb⟩

set_option maxHeartbeats 850000 in
theorem bij (hr : Allowed d r) (F : Edge d → ℂ) :
    ∑ e ∈ group d t r, F e = ∑ z ∈ pairs d t r, F (arrow r z.1 z.2) := by
  refine Finset.sum_bij' (fun e _ => (src e,dst e)) (fun z _ => arrow r z.1 z.2)
    (fun _ he => (into he).1) ?_ (fun _ he => (into he).2) (fun _ _ => rfl) ?_
  · intro z hz
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hz
    exact back hr (Finset.mem_product.mp hm).1 (Finset.mem_product.mp hm).2 hp
  · exact fun _ he => congrArg F (into he).2.symm

end BPSW.GramJoin
end

/- Adapted from BPSW.GramBlock in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramBlock

open MinorCase MinorMidpoint MinorTarget MinorArray MinorEnvironment
open MinorLine (Vec det)
open GramTagLift (Index)
open PairTags (tags)
open MinorEdgeSpacing (prim)
variable {d : Data} {t : Point}

open GramEnds MinorActualDegree MinorNetwork
open MinorFreshSlotsCore (fresh)
open MinorSwapMean (ave splice)
open MinorOneCode (slots_sub code_on)
open MinorOrbit (sqNorm)
variable {r : Draw d} {x y : Index} {w : Choice d} {f : Family d}

open MinorEdgeWeights (links)
open MinorEdgeSplit (own clean)
open MinorArrowReverse (rev)
open GramBasis (num)
open GramOwn (value)
open scoped ComplexConjugate
variable {e : Edge d} {g : Family d}

open GramJoin (src dst arrow group pairs OK)
open GramCoprime (kernel)

set_option maxHeartbeats 850000 in
noncomputable def term (d : Data) (t : Point) (f g : Family d) (e : Edge d) :=
  (graph d t).k e * MinorOrbit.pair (own d f e) (own d g (rev e))

set_option maxHeartbeats 850000 in
noncomputable def atWorld (d : Data) (r : Draw d) (f g : Family d) (w : Choice d)
    (z : Index × Index) :=
  conj (value d r f z.1 w) *
    MinorKernel.κ d.b (2^d.y) (num (total r.2) z.1.1 z.2.1-z.1.2+z.2.2) *
      value d r g z.2 w

set_option maxHeartbeats 850000 in
noncomputable def block (d : Data) (t : Point) (r : Draw d) (f g : Family d) (w : Choice d) :=
  ∑ x ∈ seen d t r w, ∑ y ∈ seen d t r w,
    conj (value d r f x w)*kernel d (total r.2) x y*value d r g y w

set_option maxHeartbeats 850000 in
theorem fixed (d : Data) (t : Point) (r : Draw d) (f g : Family d) (z : Index × Index) :
    term d t f g (arrow r z.1 z.2) =
      (MinorGraph.rate d.i r:ℂ) * ∑ w, atWorld d r f g w z := by
  change ((MinorGraph.rate d.i r:ℂ) *
    MinorKernel.κ d.b (2^d.y) (num (total r.2) z.1.1 z.2.1-z.1.2+z.2.2)) *
      (∑ w, conj (value d r f z.1 w) * value d r g z.2 w) = _
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by unfold atWorld; ring

set_option maxHeartbeats 850000 in
theorem worlds (hr : Allowed d r) (hf : Good d t f) (hg : Good d t g) (w : Choice d) :
    (∑ z ∈ pairs d t r, atWorld d r f g w z) = block d t r f g w := by
  let S := seen d t r w ×ˢ seen d t r w
  have hsub : S ⊆ ends d t r ×ˢ ends d t r :=
    Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [pairs,Finset.sum_filter]
  refine Eq.trans (Finset.sum_subset hsub ?_).symm ?_
  · intro z hz hn
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    split
    · by_cases h : value d r f z.1 w = 0
      · simp [atWorld,h]
      by_cases h' : value d r g z.2 w = 0
      · simp [atWorld,h']
      exact (hn (Finset.mem_product.mpr ⟨GramOwn.support hf hx h,GramOwn.support hg hy h'⟩)).elim
    · rfl
  · unfold S block
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hd := common hr hx hy
    simp only [OK,hd,true_and,atWorld,kernel,GramTagLift.raw]
    by_cases hc : y.2.Coprime x.2
    · rw [if_pos hc]
      by_cases hw : |num (total r.2) x.1 y.1| ≤ (↑(2^d.y:ℕ):ℤ)
      · rw [if_pos hw,if_pos (And.intro hc hw)]
      · rw [if_neg hw,if_neg (fun h => hw h.2),mul_zero,zero_mul]
    · rw [if_neg hc,if_neg (fun h => hc h.1),mul_zero,zero_mul]

set_option maxHeartbeats 850000 in
theorem identity (hr : Allowed d r) (hf : Good d t f) (hg : Good d t g) :
    (∑ e ∈ group d t r, term d t f g e) =
      (MinorGraph.rate d.i r:ℂ) * ∑ w, block d t r f g w := by
  rw [GramJoin.bij hr]
  simp_rw [fixed]
  rw [← Finset.mul_sum,Finset.sum_comm]
  exact congrArg ((MinorGraph.rate d.i r:ℂ) * ·) (Finset.sum_congr rfl
    fun w _ => worlds hr hf hg w)

end BPSW.GramBlock
end

/- Adapted from BPSW.GramBudget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramBudget

open MinorCase (Data)
open MinorMidpoint (Point Site space)
open MinorActualDegree (Family Good)
open MinorArray (Pick total)
open MinorTarget (width)
open MinorOrbit (sqNorm size)
open MinorNetwork (graph)
open GramEnds (Draw Filler Selection Allowed ends site)
open GramTagLift (Index)

set_option maxHeartbeats 850000 in
noncomputable def draws (d : Data) : Finset (Draw d) :=
  (Finset.univ : Finset (Draw d)).filter (Allowed d)

set_option maxHeartbeats 850000 in
noncomputable def mass (d : Data) (t : Point) (r : Draw d) (f : Family d) : ℝ :=
  ∑ x ∈ ends d t r, sqNorm (GramOwn.value d r f x)

set_option maxHeartbeats 850000 in
theorem rate_nonneg (d : Data) (r : Draw d) : 0 ≤ MinorGraph.rate d.i r := by
  have hv : 0 ≤ MinorProb.V d.I d.P := zero_le_one.trans (MinorVertex.one_le d.hf)
  exact div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hv)

set_option maxHeartbeats 850000 in
theorem mass_nonneg (d : Data) (t : Point) (r : Draw d) (f : Family d) :
    0 ≤ mass d t r f := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 850000 in
private noncomputable def invSelection (d : Data) : ℝ :=
  1/(↑(width d.b+1:ℕ):ℝ)^8000

set_option maxHeartbeats 850000 in
private theorem invSelection_nonneg (d : Data) : 0 ≤ invSelection d :=
  div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)

set_option maxHeartbeats 850000 in
private theorem rate_le {d : Data} {r : Draw d} (hr : Allowed d r) :
    MinorGraph.rate d.i r ≤ invSelection d := by
  have hΔ := (MinorPieces.size d.hf r.2).1
  have hlo : 2^d.i ≤ total r.2 := by
    rw [← hr.1]
    exact Nat.pow_log_le_self _ hΔ.ne'
  have hh : (↑(2^d.i:ℕ):ℝ)/(total r.2:ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast hΔ)).mpr (by exact_mod_cast hlo)
  have hv := MinorVertex.one_le d.hf
  calc
    _ = ((↑(2^d.i:ℕ):ℝ)/(total r.2:ℝ)) * (invSelection d/MinorProb.V d.I d.P) := by
      rw [MinorGraph.rate, d.hf.card, invSelection, div_div, div_mul_div_comm, mul_one, mul_assoc]
    _ ≤ 1*(invSelection d/MinorProb.V d.I d.P) := mul_le_mul_of_nonneg_right hh
      (div_nonneg (invSelection_nonneg d) (zero_le_one.trans hv))
    _ = invSelection d/MinorProb.V d.I d.P := one_mul _
    _ ≤ _ := div_le_self (invSelection_nonneg d) hv

set_option maxHeartbeats 850000 in
private theorem sum_injective_family {α β γ : Type} [Fintype α]
    (E : α → Finset β) (T : Finset γ) (g : α → β → γ) (F : γ → ℝ)
    (hmap : ∀ a x, x ∈ E a → g a x ∈ T)
    (hinj : ∀ a x, x ∈ E a → ∀ b y, y ∈ E b → g a x = g b y → a = b ∧ x = y)
    (hn : ∀ z ∈ T, 0 ≤ F z) :
    (∑ a : α, ∑ x ∈ E a, F (g a x)) ≤ ∑ z ∈ T, F z := by
  let S := (Finset.univ : Finset α).sigma E
  let G (a : Sigma (fun _ : α => β)) := g a.1 a.2
  have hsub : S.image G ⊆ T := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hmap a.1 a.2 (Finset.mem_sigma.mp ha).2
  have hI : Set.InjOn G S := by
    intro a ha b hb he
    obtain ⟨h₁,h₂⟩ := hinj a.1 a.2 (Finset.mem_sigma.mp ha).2 b.1 b.2 (Finset.mem_sigma.mp hb).2 he
    exact Sigma.ext h₁ (heq_of_eq h₂)
  calc
    _ = ∑ a ∈ S, F (G a) := by simp only [S, G, Finset.sum_sigma]
    _ = ∑ z ∈ S.image G, F z := (Finset.sum_image hI).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hn z hz)

set_option maxHeartbeats 850000 in
private theorem sum_sites {d : Data} {t : Point} (q : Selection d) (f : Family d) :
    (∑ X : Filler d, ∑ x ∈ ends d t (q,X), sqNorm (f (site d (q,X) x))) ≤
      size (graph d t) f := by
  change _ ≤ ∑ z ∈ space d t, sqNorm (f z)
  exact sum_injective_family (fun X : Filler d => ends d t (q,X)) (space d t)
    (fun X x => site d (q,X) x) (fun z => sqNorm (f z))
    (fun _ _ hx => (GramEnds.mem.mp hx).2.1)
    (fun _ _ hx _ _ hy he => GramEnds.inject (q:=q) hx hy he)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 850000 in
private theorem by_selection {d : Data} {t : Point} {f : Family d} (hf : Good d t f)
    (q : Selection d) :
    (∑ X : Filler d, mass d t (q,X) f) ≤
      (1/(↑(2^d.y:ℕ):ℝ))*size (graph d t) f := by
  let C := 1/(↑(2^d.y:ℕ):ℝ)
  calc
    _ ≤ ∑ X : Filler d, ∑ x ∈ ends d t (q,X), C*sqNorm (f (site d (q,X) x)) :=
      Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun x hx => GramOwn.bound hf hx
    _ = C*(∑ X : Filler d, ∑ x ∈ ends d t (q,X), sqNorm (f (site d (q,X) x))) := by
      simp only [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sites q f) (div_nonneg zero_le_one (Nat.cast_nonneg _))

set_option maxHeartbeats 850000 in
theorem bound {d : Data} {t : Point} {f : Family d} (hf : Good d t f) :
    (∑ r ∈ draws d, MinorGraph.rate d.i r * mass d t r f) ≤
      (1/(↑(2^d.y:ℕ):ℝ))*size (graph d t) f := by
  let C := 1/(↑(2^d.y:ℕ):ℝ)
  have hcard : Fintype.card (Selection d) = (width d.b+1)^8000 := by
    simp only [Selection, Pick, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, d.hf.card]
  calc
    _ ≤ ∑ r ∈ draws d, invSelection d * mass d t r f :=
      Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right
        (rate_le (Finset.mem_filter.mp hr).2) (mass_nonneg d t r f)
    _ ≤ ∑ r : Draw d, invSelection d * mass d t r f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun r _ _ => mul_nonneg (invSelection_nonneg d) (mass_nonneg d t r f))
    _ = invSelection d * (∑ q : Selection d, ∑ X : Filler d, mass d t (q,X) f) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ invSelection d * (∑ _q : Selection d, C*size (graph d t) f) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => by_selection hf q) (invSelection_nonneg d)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_pow, invSelection,
        ← mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))), one_mul]

end BPSW.GramBudget
end

/- Adapted from BPSW.GramAssembly in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramAssembly

open MinorCase MinorMidpoint MinorTarget MinorArray MinorEnvironment
open MinorLine (Vec det)
open GramTagLift (Index)
open PairTags (tags)
open MinorEdgeSpacing (prim)
variable {d : Data} {t : Point}

open GramEnds MinorActualDegree MinorNetwork
open MinorFreshSlotsCore (fresh)
open MinorSwapMean (ave splice)
open MinorOneCode (slots_sub code_on)
open MinorOrbit (sqNorm)
variable {r : Draw d} {x y : Index} {w : Choice d} {f : Family d}

open MinorEdgeWeights (links)
open MinorEdgeSplit (own clean)
open MinorArrowReverse (rev)
open GramBasis (num)
open GramOwn (value)
open scoped ComplexConjugate
variable {e : Edge d} {g : Family d}

open GramJoin (src dst arrow group pairs OK)
open GramCoprime (kernel)

open GramBlock (term block)
open GramBudget (draws mass mass_nonneg rate_nonneg)
open MinorOrbit (size)

set_option maxHeartbeats 850000 in
noncomputable def price (d : Data) := 4^8000*GramPhysical.rate d

set_option maxHeartbeats 850000 in
theorem price_nonneg (d : Data) : 0 ≤ price d :=
  mul_nonneg (pow_nonneg (by norm_num) _) (by unfold GramPhysical.rate; positivity)

set_option maxHeartbeats 850000 in
noncomputable def cost (d : Data) (t : Point) (r : Draw d) (f : Family d) (w : Choice d) :=
  ∑ x ∈ seen d t r w, ‖value d r f x w‖^2

set_option maxHeartbeats 850000 in
theorem cost_nonneg (d : Data) (t : Point) (r : Draw d) (f : Family d) (w : Choice d) :
    0 ≤ cost d t r f w := Finset.sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 850000 in
theorem cost_le (d : Data) (t : Point) (r : Draw d) (f : Family d) :
    (∑ w, cost d t r f w) ≤ mass d t r f := by
  unfold cost mass sqNorm
  rw [Finset.sum_comm (s:=ends d t r)]
  exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

set_option maxHeartbeats 850000 in
theorem sum_worlds (ht : t ∈ grid (res d)) (hr : Allowed d r) (f g : Family d) :
    ‖∑ w, block d t r f g w‖^2 ≤ price d * mass d t r f * mass d t r g := by
  refine (GramCauchy.sum Finset.univ _ (cost d t r f) (cost d t r g) (price_nonneg d)
    (fun w _ => cost_nonneg _ _ _ _ w) (fun w _ => cost_nonneg _ _ _ _ w)
    (fun w _ => GramCoprime.bound ht hr w (fun x => value d r f x w)
      (fun x => value d r g x w))).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (cost_le _ _ _ _) (price_nonneg _))
    (cost_le _ _ _ _) (Finset.sum_nonneg fun _ _ => cost_nonneg _ _ _ _ _)
    (mul_nonneg (price_nonneg _) (mass_nonneg _ _ _ _))

set_option maxHeartbeats 850000 in
theorem clean_identity (hf : Good d t f) (hg : Good d t g) :
    clean d t f g = ∑ r ∈ draws d, (MinorGraph.rate d.i r:ℂ) * ∑ w, block d t r f g w := by
  have hm : Set.MapsTo (fun e : Edge d => e.1.2.1) (links d t) (draws d) :=
    fun _ he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,GramJoin.allowed he⟩
  change (∑ e ∈ links d t, term d t f g e) = _
  rw [← Finset.sum_fiberwise_of_maps_to hm (term d t f g)]
  exact Finset.sum_congr rfl fun _ hr => GramBlock.identity (Finset.mem_filter.mp hr).2 hf hg

set_option maxHeartbeats 850000 in
theorem clean_bound (ht : t ∈ grid (res d)) (hf : Good d t f) (hg : Good d t g) :
    ‖clean d t f g‖^2 ≤ price d *
      ((1/(↑(2^d.y:ℕ):ℝ))*size (graph d t) f) *
      ((1/(↑(2^d.y:ℕ):ℝ))*size (graph d t) g) := by
  have nn (p : Family d) :
      0 ≤ ∑ r ∈ draws d, MinorGraph.rate d.i r * mass d t r p :=
    Finset.sum_nonneg fun r _ => mul_nonneg (rate_nonneg d r) (mass_nonneg d t r p)
  rw [clean_identity hf hg]
  refine (GramCauchy.weighted (draws d) (MinorGraph.rate d.i)
    (fun r => ∑ w, block d t r f g w) (fun r => mass d t r f) (fun r => mass d t r g)
    (price_nonneg d) (fun r _ => rate_nonneg d r)
    (fun r _ => mass_nonneg _ _ _ _) (fun r _ => mass_nonneg _ _ _ _)
    (fun _ hr => sum_worlds ht (Finset.mem_filter.mp hr).2 f g)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (GramBudget.bound hf) (price_nonneg d))
    (GramBudget.bound hg) (nn g) (mul_nonneg (price_nonneg d) ((nn f).trans (GramBudget.bound hf)))

end BPSW.GramAssembly
end

/- Adapted from BPSW.MinorFixedCode in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorFixedCode

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

set_option maxHeartbeats 850000 in
noncomputable def hits (d : Data) (t : Point) (x : Site d) (i : ↥d.I) (p : ℕ)
    (w : Choice d) :=
  (links d t).filter fun e => source d.r e = x ∧ primeAt d e i = p ∧ showAt d e i w

variable {d : Data} {t : Point} {e e' : Edge d} {x : Site d} {i : ↥d.I}
    {p : ℕ} {w : Choice d}

set_option maxHeartbeats 850000 in
theorem mem : e ∈ hits d t x i p w ↔
    e ∈ links d t ∧ source d.r e = x ∧ primeAt d e i = p ∧ showAt d e i w := Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem same_index {j : ↥d.I} (h : primeAt d e i = primeAt d e' j) : i = j := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
    i.property j.property hn) (d.r e.1.1.1 i).property
    (show primeAt d e i ∈ d.P j.val from h.symm ▸ (d.r e'.1.1.1 j).property)

set_option maxHeartbeats 850000 in
theorem separate (h : e ∈ hits d t x i p w) (h' : e' ∈ hits d t x i p w)
    (hq : e.1.2.1.1 = e'.1.2.1.1) (ha : e.1.1.1 = e'.1.1.1) (hne : e ≠ e') :
    (p:ℝ) ≤ 4*|dir d t e - dir d t e'| := by
  obtain ⟨he,hx,hp,hs⟩ := mem.mp h
  obtain ⟨he',hx',hp',hs'⟩ := mem.mp h'
  exact space_bound he he' hp hs hp' hs' (hx.trans hx'.symm) hq ha hne

set_option maxHeartbeats 850000 in
theorem card (hp : 0 < p) (E : Finset (Edge d)) (hE : E ⊆ hits d t x i p w)
    (q : MinorArray.Pick d.I (width d.b+1)) (a : ℕ)
    (hf : ∀ e ∈ E, e.1.2.1.1 = q ∧ e.1.1.1 = a) :
    (E.card:ℝ) ≤ 8*(↑(2^d.y:ℕ):ℝ)/p+1 := by
  refine MinorSeparated.bound E (dir d t) _ _ (by positivity) (by positivity) ?_ ?_
  · intro e he
    have hl := (mem.mp (hE he)).1
    have hm := (MinorEdgeWeights.mem.mp hl).1
    have ht := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1
    have hw := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
    have h : |e.1.2.2| ≤ (↑(2^d.y:ℕ):ℤ) := abs_le.mpr (Finset.mem_Icc.mp hw)
    have hh : 1 < height d t e.2.2 := (short (MinorEdgeWeights.mem.mp hl).2.2).1
    rw [dir,abs_div,abs_of_pos (zero_lt_one.trans hh)]
    exact (div_le_self (abs_nonneg _) hh.le).trans (by exact_mod_cast h)
  · intro e he e' he' hn
    exact separate (hE he) (hE he') ((hf _ he).1.trans (hf _ he').1.symm)
      ((hf _ he).2.trans (hf _ he').2.symm) hn

end BPSW.MinorFixedCode
end

/- Adapted from BPSW.MinorHigherWeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorHigherWeight

open MinorCase (Data)
open MinorMidpoint (Point)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorTarget (width)
open MinorOneCode (higher primeAt prob)

theorem primeAt_injective (d : Data) (e : Edge d) : Function.Injective (primeAt d e) := by
  intro i j he
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
    i.property j.property hn) (d.r e.1.1.1 i).property
    (show primeAt d e i ∈ d.P j.val from he.symm ▸ (d.r e.1.1.1 j).property)

theorem prob_higher (d : Data) (e : Edge d) (i : ↥d.I) :
    prob (higher d e i) =
      ∏ j ∈ (Finset.univ : Finset ↥d.I).filter (fun j => i < j), 1/((primeAt d e j:ℝ)+1) := by
  rw [prob, higher, Finset.prod_image (primeAt_injective d e).injOn]

theorem bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) (i : ↥d.I) :
    MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)*
        ∏ j ∈ (Finset.univ : Finset ↥d.I).filter (fun j => i < j),
          (1/((d.r e.1.1.1 j).val:ℝ))/MarkHarmonic.mass (d.P j.val) := by
  let R : ℝ := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let V := MinorProb.V d.I d.P
  let T := (Finset.univ : Finset ↥d.I).filter (fun j => i < j)
  let a (j : ↥d.I) : ℝ := 1/(primeAt d e j:ℝ)
  let v (j : ↥d.I) : ℝ := MarkHarmonic.mass (d.P j.val)
  have ha (j : ↥d.I) : 0 ≤ a j := by dsimp only [a]; positivity
  have hv (j : ↥d.I) : 1 ≤ v j := (d.hf.size j.val j.property).1
  have hV : 0 ≤ V := zero_le_one.trans (MinorVertex.one_le d.hf)
  have hVprod : (∏ j ∈ T, v j) ≤ V := by
    dsimp only [V, MinorProb.V]
    rw [← Finset.prod_coe_sort d.I (fun j : ℕ => MarkHarmonic.mass (d.P j))]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ T)
      (fun j _ => zero_le_one.trans (hv j)) (fun j _ _ => hv j)
  have hR : 0 ≤ R := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  have hp : 0 ≤ prob (higher d e i) := Finset.prod_nonneg fun _ _ => by positivity
  have hprob : prob (higher d e i) ≤ ∏ j ∈ T, a j := by
    rw [prob_higher]
    apply Finset.prod_le_prod₀
    · intro j _
      positivity
    · intro j _
      exact one_div_le_one_div_of_le (by exact_mod_cast (MinorTag.is_prime d.hf (d.r e.1.1.1) j).pos)
        (le_add_of_nonneg_right zero_le_one)
  change MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) ≤ R*(∏ j ∈ T, a j/v j)
  calc
    _ ≤ (R/V)*prob (higher d e i) :=
      mul_le_mul_of_nonneg_right (MinorIncomingWeight.rate_bound he) hp
    _ = R*(prob (higher d e i)/V) := by rw [div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ R*((∏ j ∈ T, a j)/V) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprob hV) hR
    _ ≤ R*((∏ j ∈ T, a j)/(∏ j ∈ T, v j)) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ?_ ?_ hVprod) hR
      · exact Finset.prod_nonneg fun j _ => ha j
      · exact Finset.prod_pos fun j _ => zero_lt_one.trans_le (hv j)
    _ = _ := congrArg (R * ·) (Finset.prod_div_distrib (s:=T) a v).symm

end BPSW.MinorHigherWeight
end

/- Adapted from BPSW.MinorFixIndex in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorFixIndex

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

open BPSW.MinorFixedCode

set_option maxHeartbeats 850000 in
def Cost (d : Data) (t : Point) (k : Edge d → ℝ) (R : ℝ) :=
  ∀ x ∈ space d t, ∀ (i : ↥d.I) (p : ℕ) (w : Choice d), (hits d t x i p w).Nonempty →
    (∑ e ∈ hits d t x i p w, k e*prob (higher d e i)) ≤ R

set_option maxHeartbeats 850000 in
theorem marked {d : Data} {t : Point} {k : Edge d → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hc : Cost d t k R) : Marked d t k R := by
  rintro ⟨x,p⟩ hx w
  let S := ((marks d t).filter (fun z => key d z = (x,p))).filter fun z => showAt d z.1 z.2 w
  rw [← Finset.sum_filter]
  change (∑ z ∈ S, feeAt d k z) ≤ R
  have hm (z : Mark d) : z ∈ S ↔ z.1 ∈ hits d t x z.2 p w := by
    simp only [S,marks,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,key,
      Prod.mk.injEq,MinorFixedCode.mem,and_assoc]
  by_cases hs : S.Nonempty
  · obtain ⟨⟨a,i⟩,ha⟩ := hs
    have ha' : a ∈ hits d t x i p w := (hm _).mp ha
    have hi (z) (hz : z ∈ S) : z.2 = i :=
      same_index (((MinorFixedCode.mem.mp ((hm z).mp hz)).2.2.1).trans
        (MinorFixedCode.mem.mp ha').2.2.1.symm)
    have h1 : x ∈ space d t := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    refine le_trans (le_of_eq ?_) (hc x h1 i p w ⟨_,ha'⟩)
    refine Finset.sum_bij' (fun z _ => z.1) (fun e _ => (e,i)) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact hi z hz ▸ (hm z).mp hz
    · exact fun e he => (hm (e,i)).mpr he
    · exact fun z hz => Prod.ext rfl (hi z hz).symm
    · exact fun _ _ => rfl
    · intro z hz
      rw [feeAt,hi z hz]
  rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty]
  exact hR

end BPSW.MinorFixIndex
end

/- Adapted from BPSW.MinorTagSplit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorTagSplit

open TagChoice (Tags product)
open MinorMenu (high)
open MinorTrial (low lowerSet)
open PairTags (tags)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

theorem product_split (f : Tags I P) (i : ↥I) :
    product f = (f i).val * high i f * low i f := by
  let S := (Finset.univ : Finset ↥I).erase i
  have hh : S.filter (fun j => i.val < j.val) =
      (Finset.univ : Finset ↥I).filter (fun j => i.val < j.val) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun hj => hj.2, fun hj => ⟨fun he => hj.ne (congrArg Subtype.val he.symm), hj⟩⟩
  have hl : S.filter (fun j => ¬ i.val < j.val) =
      (Finset.univ : Finset ↥I).filter (fun j => j.val < i.val) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hne, hnot⟩
      have hne' : j.val ≠ i.val := fun he => hne (Subtype.ext he)
      omega
    · intro hj
      exact ⟨fun he => hj.ne (congrArg Subtype.val he), not_lt_of_ge hj.le⟩
  calc
    _ = (f i).val * (∏ j ∈ S, (f j).val) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    _ = (f i).val * (high i f * low i f) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => i.val < j.val)
        (fun j => (f j).val), hh, hl, high, low]
    _ = _ := (mul_assoc _ _ _).symm

theorem high_eq (i : ↥I) (f g : Tags I P) (h : ∀ j : ↥I, i < j → f j = g j) :
    high i f = high i g := by
  exact Finset.prod_congr rfl fun j hj =>
    congrArg Subtype.val (h j (Finset.mem_filter.mp hj).2)

theorem tag_eq {y a p : ℕ} (r : ℕ → Tags I P) (i : ↥I) (f : Tags I P)
    (hr : ∀ b ∈ tags I P y, product (r b) = b)
    (ha : a ∈ tags I P y) (hp : (r a i).val = p)
    (hf : ∀ j : ↥I, i < j → r a j = f j) :
    a = p * high i f * low i (r a) := calc
    _ = product (r a) := (hr a ha).symm
    _ = _ := by rw [product_split (r a) i, hp, high_eq i (r a) f hf]

theorem card_le {y : ℕ} (r : ℕ → Tags I P) (i : ↥I) (p : ℕ) (f : Tags I P)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) :
    ((tags I P y).filter (fun a => (r a i).val = p ∧
      ∀ j : ↥I, i < j → r a j = f j)).card ≤ (lowerSet I P i).card := by
  refine Finset.card_le_card_of_injOn (fun a => low i (r a)) ?_ ?_
  · intro a _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (r a))
  · intro a ha b hb h
    obtain ⟨ha, hpa, hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hpb, hfb⟩ := Finset.mem_filter.mp hb
    calc
      a = p * high i f * low i (r a) := tag_eq r i f hr ha hpa hfa
      _ = p * high i f * low i (r b) := congrArg (fun n => p * high i f * n) h
      _ = b := (tag_eq r i f hr hb hpb hfb).symm

end BPSW.MinorTagSplit
end

/- Adapted from BPSW.MinorSpacingPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorSpacingPrice

theorem bound {b p Y C : ℕ} (hb : 2^28 ≤ b) (hp : b^900 < p) (hY : p < 2*Y)
    (hC : C^20 ≤ p) :
    (5*(b:ℝ)^192/Y)*(C:ℝ)*(8*(Y:ℝ)/p+1) ≤ 210/(b:ℝ)^258 := by
  have hb₁ : 1 ≤ b := (by decide : 1 ≤ 2^28).trans hb
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hb₁)
  have hp₀ : 0 < p := (Nat.zero_le _).trans_lt hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp₀
  have hY' : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hCP : C*b^450 ≤ p := by
    by_cases h : C ≤ b^450
    · calc
        _ ≤ b^450*b^450 := Nat.mul_le_mul_right _ h
        _ = b^900 := (pow_add b 450 450).symm
        _ ≤ p := hp.le
    · have hbC : b^450 ≤ C := le_of_not_ge h
      have hC₁ : 1 ≤ C := (one_le_pow₀ hb₁).trans hbC
      calc
        _ ≤ C*C := Nat.mul_le_mul_left _ hbC
        _ = C^2 := (pow_two C).symm
        _ ≤ C^20 := pow_le_pow_right₀ hC₁ (by decide)
        _ ≤ p := hC
  have hratio : (C:ℝ)/p ≤ 1/(b:ℝ)^450 := by
    apply (div_le_div_iff₀ hp' (pow_pos hb' _)).mpr
    rw [one_mul]
    exact_mod_cast hCP
  have hone : (1:ℝ) ≤ 2*(Y:ℝ)/p := by
    apply (le_div_iff₀ hp').mpr
    rw [one_mul]
    exact_mod_cast hY.le
  have hcount : 8*(Y:ℝ)/p+1 ≤ 10*(Y:ℝ)/p := calc
    _ ≤ 8*(Y:ℝ)/p+2*(Y:ℝ)/p := add_le_add_right hone _
    _ = _ := by ring
  have hcancel : (b:ℝ)^192*(1/(b:ℝ)^450) = 1/(b:ℝ)^258 := by
    rw [show (b:ℝ)^450 = (b:ℝ)^192*(b:ℝ)^258 from pow_add _ 192 258,
      ← mul_div_assoc, mul_div_mul_left _ _ (pow_pos hb' _).ne']
  calc
    _ ≤ (5*(b:ℝ)^192/Y)*(C:ℝ)*(10*(Y:ℝ)/p) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = ((5*(b:ℝ)^192/Y)*(Y:ℝ))*(10*((C:ℝ)/p)) := by ring
    _ = 50*(b:ℝ)^192*((C:ℝ)/p) := by rw [div_mul_cancel₀ _ hY'.ne']; ring
    _ ≤ 50*(b:ℝ)^192*(1/(b:ℝ)^450) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 50/(b:ℝ)^258 := by rw [mul_assoc, hcancel, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end BPSW.MinorSpacingPrice
end

/- Adapted from BPSW.MinorHigherMarginal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorHigherMarginal

open TagChoice (Tags)
open MinorArray (Arr)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

def matchAbove (i : ↥I) (g : Tags I P) (X : Arr I P 1) : Prop :=
  ∀ j : ↥I, i < j → g j = X 0 j

theorem marginal {J b : ℕ} (hf : BandFamily.Family J b I P) (i : ↥I) (g : Tags I P) :
    (∏ j ∈ (Finset.univ : Finset ↥I).filter (fun j => i < j),
      (1/((g j).val:ℝ))/MarkHarmonic.mass (P j.val)) =
    ∑ X : Arr I P 1, if matchAbove i g X then MinorProb.prob X else 0 := by
  let w (j : ↥I) (p : ↥(P j.val)) : ℝ :=
    (1/(p.val:ℝ))/MarkHarmonic.mass (P j.val)
  let S (j : ↥I) : Finset ↥(P j.val) := if i < j then {g j} else Finset.univ
  have hw (j : ↥I) : (∑ p : ↥(P j.val), w j p) = 1 := by
    have hm := (hf.size j.val j.property).1
    dsimp only [w]
    rw [← Finset.sum_div, Finset.sum_coe_sort (P j.val) (fun p : ℕ => 1/(p:ℝ))]
    exact div_self (ne_of_gt (zero_lt_one.trans_le hm))
  have hS (f : Tags I P) :
      f ∈ Fintype.piFinset S ↔ matchAbove i g (fun _ => f) := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h j hj
      exact (by simpa only [S, if_pos hj, Finset.mem_singleton] using h j : f j = g j).symm
    · intro h j
      by_cases hj : i < j
      · simp only [S, if_pos hj, Finset.mem_singleton]
        exact (h j hj).symm
      · simp only [S, if_neg hj, Finset.mem_univ]
  change (∏ j ∈ Finset.univ.filter (fun j : ↥I => i < j), w j (g j)) = _
  calc
    _ = ∏ j : ↥I, (∑ p ∈ S j, w j p) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : i < j
      · simp only [S, if_pos hj, Finset.sum_singleton]
      · simp only [S, if_neg hj, hw]
    _ = ∑ f ∈ Fintype.piFinset S, ∏ j, w j (f j) := Finset.prod_univ_sum _ _
    _ = ∑ f ∈ Fintype.piFinset S, MinorProb.prob (m:=1) (fun _ => f) := by
      apply Finset.sum_congr rfl
      intro f _
      exact MinorIncomingWeight.prob_one_product f
    _ = ∑ X : Arr I P 1, if matchAbove i g X then MinorProb.prob X else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun f _ => (fun _ => f : Arr I P 1)) ?_ ?_ ?_ ?_
      · intro f h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS f).mp h⟩
      · intro f _ f' _ he
        exact congrFun he 0
      · intro X hX
        have he : (fun _ => X 0 : Arr I P 1) = X := by
          funext j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj]
        refine ⟨X 0, (hS _).mpr ?_, he⟩
        rw [he]
        exact (Finset.mem_filter.mp hX).2
      · intro f _
        rfl

end BPSW.MinorHigherMarginal
end

/- Adapted from BPSW.MinorRoughFill in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRoughFill

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

open BPSW.MinorFixedCode

open BPSW.MinorHigherMarginal
open BPSW.MinorArray (Arr Pick)
open BPSW.PairTags (tags)
open BPSW.MinorTrial (lowerSet)
open BPSW.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

set_option maxHeartbeats 850000 in
theorem by_fibers {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β) (f : α → β)
    (R : ℝ) (h : ∀ a ∈ A, f a ∈ B)
    (hg : ∀ b ∈ B, ((A.filter fun a => f a = b).card:ℝ) ≤ R) :
    (A.card:ℝ) ≤ B.card * R := by
  have hmap : Set.MapsTo f A B := fun a ha => h a ha
  calc
    _ = ∑ _a ∈ A, (1:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = _ := (Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))).symm
    _ ≤ ∑ _b ∈ B, R := by
      apply Finset.sum_le_sum
      intro b hb
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact hg b hb
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

set_option maxHeartbeats 850000 in
noncomputable def fill (E : Finset (Edge d)) (i : ↥d.I) (X : Arr d.I d.P 1) :=
  E.filter fun e => matchAbove i (d.r e.1.1.1) X

set_option maxHeartbeats 850000 in
theorem count (hp : 0 < p) (X : Arr d.I d.P 1) :
    ((fill (hits d t x i p w) i X).card:ℝ) ≤
    ((↑(width d.b+1:ℕ):ℝ)^8000*(lowerSet d.I d.P i).card)*(8*(↑(2^d.y:ℕ):ℝ)/p+1) := by
  let A := fill (hits d t x i p w) i X
  let T := (tags d.I d.P d.y).filter (fun a => (d.r a i).val = p ∧
    ∀ j : ↥d.I, i < j → d.r a j = X 0 j)
  let B := (Finset.univ : Finset (Pick d.I (width d.b+1))) ×ˢ T
  let f := fun e : Edge d => (e.1.2.1.1,e.1.1.1)
  refine le_trans (by_fibers A B f (8*(↑(2^d.y:ℕ):ℝ)/p+1) ?_ ?_) ?_
  · intro e he
    obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
    obtain ⟨hl,_,heq,_⟩ := MinorFixedCode.mem.mp he
    have hm := (MinorEdgeWeights.mem.mp hl).1
    have hg := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1).1
    have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨ha,heq,hh⟩⟩
  · rintro ⟨q,a⟩ _
    apply MinorFixedCode.card (t:=t) (x:=x) (i:=i) (w:=w) hp _ _ q a
    · intro e he
      exact Prod.mk.inj (Finset.mem_filter.mp he).2
    · exact fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold B Pick
    rw [Finset.card_product,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,d.hf.card,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (MinorTagSplit.card_le d.r i p (X 0) d.sec))
      (pow_nonneg (Nat.cast_nonneg _) _)

set_option maxHeartbeats 850000 in
theorem bound (h : (hits d t x i p w).Nonempty) (X : Arr d.I d.P 1) :
    (5*(d.b:ℝ)^192/↑(2^d.y:ℕ))*(1/(↑(width d.b+1:ℕ):ℝ)^8000)*
      ((fill (hits d t x i p w) i X).card:ℝ) ≤ 210/(d.b:ℝ)^258 := by
  obtain ⟨e,he⟩ := h
  obtain ⟨hl,_,hp,_⟩ := MinorFixedCode.mem.mp he
  obtain ⟨hpr,hb,hy⟩ := new_prime hl hp
  have hm : p ∈ d.P i.val := hp ▸ (d.r e.1.1.1 i).property
  have hb' : 0 < d.b := lt_of_lt_of_le (by decide) d.hb
  have hc : (lowerSet d.I d.P i).card^20 ≤ p :=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (pow_pos hb' 8000)) 20).trans (d.trial i p hm)
  refine le_trans (mul_le_mul_of_nonneg_left (count (t:=t) (x:=x) (w:=w) (i:=i) hpr.pos X)
    (mul_nonneg (by positivity) (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)))) ?_
  rw [← mul_assoc,← mul_assoc, mul_assoc (5*(d.b:ℝ)^192/↑(2^d.y:ℕ)) _ ((↑(width d.b+1:ℕ):ℝ)^8000),
    div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))),mul_one]
  exact MinorSpacingPrice.bound d.hb hb hy hc

end BPSW.MinorRoughFill
end

/- Adapted from BPSW.MinorMarkedProbe in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorMarkedProbe

open MinorCase (Data)
open MinorMidpoint (Point Site)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorLabel (source)
open MinorArray (Arr fill total)
open MinorMenu (high trial)
open MinorTrial (low lowerSet)
open TagChoice (Tags product)
open PairTags (tags)

variable {d : Data} {t : Point} {e e' : Edge d}

def probe (d : Data) (e : Edge d) (i : ↥d.I) : ℕ :=
  total e.1.2.1.2 * low i (d.r e.1.1.1)

private theorem edge_data (he : e ∈ links d t) :
    e.1.1.1 ∈ tags d.I d.P d.y ∧ e.1.1.2 ∈ tags d.I d.P d.y ∧
      e.1.1.1.Coprime e.1.1.2 ∧ MinorPad.accept (d.r e.1.1.1) (d.r e.1.1.2) e.1.2.1 := by
  obtain ⟨hmem, hshape⟩ := Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1
  have hgood := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
  obtain ⟨hpair, hc⟩ := Finset.mem_filter.mp hgood
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpair
  exact ⟨ha, hb, hc, hshape.2.1⟩

theorem mem_trial (e : Edge d) (i : ↥d.I) :
    probe d e i ∈ trial (source d.r e).1 i := by
  refine Finset.mem_image.mpr ⟨(e.1.2.1.1, low i (d.r e.1.1.1)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · have hdrop : MinorMenu.drop (source d.r e).1 e.1.2.1.1 = e.1.2.1.2 := by
      funext j k
      exact MinorArray.fill_apply_succAbove _ _ _ k j
    change total (MinorMenu.drop (source d.r e).1 e.1.2.1.1) * low i (d.r e.1.1.1) = _
    rw [hdrop, probe]

theorem source_total (he : e ∈ links d t) :
    total (source d.r e).1 = total e.1.2.1.2 * e.1.1.2 := by
  change total (fill e.1.2.1.1 e.1.2.1.2 (d.r e.1.1.2)) = _
  rw [MinorArray.total_fill, d.sec _ (edge_data he).2.1]

private theorem coprime_filler {J b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hf : BandFamily.Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (f : Tags I P) (hn : ∀ i j, X j i ≠ f i) :
    (product f).Coprime (total X) := by
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro j
  exact (MinorTag.coprime_iff hf hg f (X j)).mpr (fun i => (hn i j).symm)

theorem coprime_source (he : e ∈ links d t) :
    (product (d.r e.1.1.1)).Coprime (total (source d.r e).1) := by
  obtain ⟨ha, hc, hcop, hacc⟩ := edge_data he
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  rw [source_total he, Nat.coprime_mul_iff_right]
  exact ⟨coprime_filler d.hf hg _ _ hacc.2.1, by rwa [d.sec _ ha]⟩

theorem p_not_dvd (he : e ∈ links d t) (i : ↥d.I) :
    ¬ (d.r e.1.1.1 i).val ∣ total (source d.r e).1 := by
  intro h
  have hp := MinorTag.is_prime d.hf (d.r e.1.1.1) i
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, hp,
    Finset.dvd_prod_of_mem (fun j => (d.r e.1.1.1 j).val) (Finset.mem_univ i), h⟩)
    (coprime_source he)

theorem gcd_probe (he : e ∈ links d t) (i : ↥d.I) :
    (probe d e i).gcd (total (source d.r e).1) = total e.1.2.1.2 := by
  have hlow : low i (d.r e.1.1.1) ∣ product (d.r e.1.1.1) :=
    Finset.prod_dvd_prod_of_subset _ _ (fun j => (d.r e.1.1.1 j).val) (Finset.filter_subset _ _)
  have hc : (low i (d.r e.1.1.1)).Coprime e.1.1.2 := by
    have h := (edge_data he)
    have hc' : (product (d.r e.1.1.1)).Coprime e.1.1.2 := by
      rw [d.sec _ h.1]
      exact h.2.2.1
    exact hc'.coprime_dvd_left hlow
  rw [probe, source_total he, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

theorem same_filler_total (he : e ∈ links d t) (he' : e' ∈ links d t)
    {i : ↥d.I} (hs : source d.r e = source d.r e') (hp : probe d e i = probe d e' i) :
    total e.1.2.1.2 = total e'.1.2.1.2 := by
  rw [← gcd_probe he i, ← gcd_probe he' i, hp, hs]

theorem same_pick (he : e ∈ links d t) (he' : e' ∈ links d t)
    {i : ↥d.I} (hs : source d.r e = source d.r e')
    (hp : probe d e i = probe d e' i) :
    e.1.2.1.1 = e'.1.2.1.1 := by
  have ht := same_filler_total he he' hs hp
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  have hc := coprime_filler d.hf hg e.1.2.1.2 (d.r e.1.1.2) (edge_data he).2.2.2.2.2
  funext k
  by_contra hne
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
  have hslot : d.r e.1.1.2 k = e'.1.2.1.2 j k := by
    have h := congrArg (fun x : Site d => x.1 (e.1.2.1.1 k) k) hs
    change fill e.1.2.1.1 e.1.2.1.2 (d.r e.1.1.2) (e.1.2.1.1 k) k =
      fill e'.1.2.1.1 e'.1.2.1.2 (d.r e'.1.1.2) (e.1.2.1.1 k) k at h
    rwa [MinorArray.fill_apply_same, ← hj, MinorArray.fill_apply_succAbove] at h
  have hd : (d.r e.1.1.2 k).val ∣ total e.1.2.1.2 := by
    rw [ht, hslot]
    exact (Finset.dvd_prod_of_mem (fun l => (e'.1.2.1.2 j l).val) (Finset.mem_univ k)).trans
      (Finset.dvd_prod_of_mem (fun x => product (e'.1.2.1.2 x)) (Finset.mem_univ j))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, MinorTag.is_prime d.hf (d.r e.1.1.2) k,
    Finset.dvd_prod_of_mem (fun l => (d.r e.1.1.2 l).val) (Finset.mem_univ k), hd⟩) hc

theorem same_tag (he : e ∈ links d t) (he' : e' ∈ links d t) {i : ↥d.I}
    (hs : source d.r e = source d.r e') (hprobe : probe d e i = probe d e' i)
    (hp : (d.r e.1.1.1 i).val = (d.r e'.1.1.1 i).val)
    (hhigh : ∀ j : ↥d.I, i < j → d.r e.1.1.1 j = d.r e'.1.1.1 j) :
    e.1.1.1 = e'.1.1.1 := by
  have ht := same_filler_total he he' hs hprobe
  have hlow : low i (d.r e.1.1.1) = low i (d.r e'.1.1.1) := by
    apply Nat.eq_of_mul_eq_mul_left (MinorPieces.size d.hf e.1.2.1.2).1
    unfold probe at hprobe
    rwa [← ht] at hprobe
  rw [← d.sec _ (edge_data he).1, ← d.sec _ (edge_data he').1,
    MinorTagSplit.product_split _ i, MinorTagSplit.product_split _ i,
    hp, hlow, MinorTagSplit.high_eq i _ _ hhigh]

theorem det_eq (he : e ∈ links d t) (i : ↥d.I)
    (ht : e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1) :
    MinorLine.det e.2.1 e.2.2 = (total (source d.r e).1:ℤ) -
      ((d.r e.1.1.1 i).val:ℤ) * high i (d.r e.1.1.1) * probe d e i := by
  have hd := (Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1).2.2.2
  have hf : (total (source d.r e).1:ℤ) = (total e.1.2.1.2:ℤ) * e.1.1.2 := by
    exact_mod_cast source_total he
  have ha : (e.1.1.1:ℤ) =
      ((d.r e.1.1.1 i).val:ℤ) * high i (d.r e.1.1.1) * low i (d.r e.1.1.1) := by
    exact_mod_cast (d.sec _ (edge_data he).1).symm.trans (MinorTagSplit.product_split _ i)
  rw [hd, ht, hf, probe, Nat.cast_mul, ha]
  ring

theorem sharp_injective (he : e ∈ links d t) (he' : e' ∈ links d t) {i : ↥d.I}
    (hs : source d.r e = source d.r e') (hprobe : probe d e i = probe d e' i)
    (hp : (d.r e.1.1.1 i).val = (d.r e'.1.1.1 i).val)
    (hhigh : ∀ j : ↥d.I, i < j → d.r e.1.1.1 j = d.r e'.1.1.1 j)
    (ht : e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1)
    (ht' : e'.1.2.2 = (e'.1.1.2:ℤ) - e'.1.1.1) : e = e' := by
  have hq := same_pick he he' hs hprobe
  have ha := same_tag he he' hs hprobe hp hhigh
  have hc := (MinorUniqueEdge.recover he he' hs hq).2
  exact MinorUniqueEdge.unique he he' hs hq ha (by rw [ht, ht', ha, hc])

end BPSW.MinorMarkedProbe
end

/- Adapted from BPSW.MinorExactCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorExactCount

open MinorCase (Data)
open MinorMidpoint (Point Site Choice)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorFixedCode (hits)
open MinorLabel (source)
open MinorArray (Arr)
open MinorHigherMarginal (matchAbove)
open MinorMarkedProbe (probe)
open MinorMenu (high trial)
open MinorRoughFill (fill)

noncomputable def exactHits (d : Data) (t : Point) (x : Site d) (i : ↥d.I) (p : ℕ)
    (w : Choice d) : Finset (Edge d) :=
  (hits d t x i p w).filter fun e => e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1

variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

theorem mem {X : Arr d.I d.P 1} {e : Edge d}
    (he : e ∈ fill (exactHits d t x i p w) i X) :
    e ∈ links d t ∧ source d.r e = x ∧ (d.r e.1.1.1 i).val = p ∧
      matchAbove i (d.r e.1.1.1) X ∧ e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1 := by
  obtain ⟨he, hf⟩ := Finset.mem_filter.mp he
  obtain ⟨hh, ht⟩ := Finset.mem_filter.mp he
  obtain ⟨hl, hx, hp, _⟩ := MinorFixedCode.mem.mp hh
  exact ⟨hl, hx, hp, hf, ht⟩

theorem probe_inj (X : Arr d.I d.P 1) :
    Set.InjOn (fun e => probe d e i) (fill (exactHits d t x i p w) i X) := by
  intro e he e' he' h
  obtain ⟨hl, hx, hp, hf, ht⟩ := mem he
  obtain ⟨hl', hx', hp', hf', ht'⟩ := mem he'
  exact MinorMarkedProbe.sharp_injective hl hl' (hx.trans hx'.symm) h (hp.trans hp'.symm)
    (fun j hj => (hf j hj).trans (hf' j hj).symm) ht ht'

theorem count (X : Arr d.I d.P 1) (f : MinorFilter.Probe)
    (h : ∀ e ∈ fill (exactHits d t x i p w) i X,
      ∀ e' ∈ fill (exactHits d t x i p w) i X,
      probe d e i < probe d e' i →
      f ((probe d e' i - probe d e i) * high i (X 0)) (2^BandGrid.lo 8000 d.b i.val)) :
    ((fill (exactHits d t x i p w) i X).card:ℝ) ≤
      1 + ∑ a ∈ (MinorMenu.data 8000 d.b d.y x.1).pairs i,
        if f (MinorFilter.shift (MinorMenu.data 8000 d.b d.y x.1) i X a)
          ((MinorMenu.data 8000 d.b d.y x.1).scale i) then (1:ℝ) else 0 := by
  let E := fill (exactHits d t x i p w) i X
  let A := MinorMenu.data 8000 d.b d.y x.1
  let G := (A.pairs i).filter fun a => f (MinorFilter.shift A i X a) (A.scale i)
  change (E.card:ℝ) ≤ 1 + ∑ a ∈ A.pairs i,
    if f (MinorFilter.shift A i X a) (A.scale i) then (1:ℝ) else 0
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (E.card:ℝ) ≤ 1 + (G.card:ℝ)
  have hinj : Set.InjOn (fun e => probe d e i) E := probe_inj X
  have hnat : E.card ≤ 1 + G.card := by
    by_cases hE : E.Nonempty
    · let B := E.image fun e => probe d e i
      have hB : B.Nonempty := hE.image _
      obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image B id hB
      obtain ⟨e₀, he₀, h₀⟩ := Finset.mem_image.mp hr
      have hcard : (E.erase e₀).card ≤ G.card := by
        refine Finset.card_le_card_of_injOn (fun e => (probe d e₀ i, probe d e i)) ?_ ?_
        · intro e he
          obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
          have hle : probe d e₀ i ≤ probe d e i := by
            rw [h₀]
            exact hmin _ (Finset.mem_image_of_mem _ he)
          have hlt := lt_of_le_of_ne hle (fun hq => hne (hinj he₀ he hq).symm)
          have htrial₀ : probe d e₀ i ∈ trial x.1 i := by
            rw [← (mem he₀).2.1]
            exact MinorMarkedProbe.mem_trial e₀ i
          have htrial : probe d e i ∈ trial x.1 i := by
            rw [← (mem he).2.1]
            exact MinorMarkedProbe.mem_trial e i
          refine Finset.mem_filter.mpr ⟨?_, h e₀ he₀ e he hlt⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htrial₀, htrial⟩, hlt⟩
        · intro e he e' he' hpair
          exact hinj (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he').2
            (congrArg Prod.snd hpair)
      rw [← Finset.card_erase_add_one he₀]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty]
      omega
  exact_mod_cast hnat

end BPSW.MinorExactCount
end

/- Adapted from BPSW.MinorProbeDifference in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorProbeDifference

open BPSW.MinorLine
variable {z v w : Vec} {p F : ℕ} {a b : ℤ}

set_option maxHeartbeats 850000 in
theorem quotient (hp : p.Prime) (hf : ¬ p ∣ F) (hd : (p:ℤ) ∣ det v w)
    (hv : det z v = (F:ℤ)-p*a) (hw : det z w = (F:ℤ)-p*b) :
    ∃ u : Vec, det z u = b-a ∧ v.1-w.1 = (p:ℤ)*u.1 ∧ v.2-w.2 = (p:ℤ)*u.2 := by
  have step (f : Vec → ℤ) (h : f z * det v w = f v * det z w - f w * det z v) :
      (p:ℤ) ∣ f v - f w := by
    have h1 : (p:ℤ) ∣ (F:ℤ)*(f v-f w) := by
      obtain ⟨m,hm⟩ := hd
      rw [hm,hv,hw] at h
      refine ⟨f z*m + f v*b - f w*a,?_⟩
      linear_combination -h
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h1
    rw [Int.natCast_dvd]
    exact (hp.dvd_mul.mp h1).resolve_left hf
  obtain ⟨l,hl⟩ := step Prod.fst (by unfold det; ring)
  obtain ⟨r,hr⟩ := step Prod.snd (by unfold det; ring)
  refine ⟨(l,r),?_,hl,hr⟩
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  simp only [det] at hv hw ⊢
  linear_combination hv - hw - z.1*hr + z.2*hl

set_option maxHeartbeats 850000 in
theorem witness {s k : ℤ} {j B : ℕ} {u c : ℤ} (he : u*k-s*c = 1)
    (hj : 0 < j) (hs : (j:ℤ) < dot s k z) (hB : B ≤ p) (hp : p.Prime) (hf : ¬ p ∣ F)
    (hd : (p:ℤ) ∣ det v w) (hv : det z v = (F:ℤ)-p*a) (hw : det z w = (F:ℤ)-p*b)
    (hsub : b-a = (j:ℤ)) (hsmall : |dot s k v-dot s k w| ≤ dot s k z) :
    Bad z s k j 1 B := by
  obtain ⟨q,hq,hx,hy⟩ := quotient hp hf hd hv hw
  rw [hsub] at hq
  refine ⟨dot s k q,?_,?_,?_,?_⟩
  · intro hn
    have hdvd : dot s k z ∣ (j:ℤ) := by
      refine ⟨-dot u c q,?_⟩
      unfold dot at *
      unfold det at hq
      linear_combination -hq + (z.1*q.2-z.2*q.1)*(-he) + (u*z.1+c*z.2)*hn
    exact hs.not_ge (Int.le_of_dvd (by exact_mod_cast hj) hdvd)
  · have hh : dot s k v-dot s k w = p*dot s k q := by
      unfold dot
      linear_combination s*hx+k*hy
    rw [hh,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hsmall
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hB) (abs_nonneg _)).trans hsmall
  · use q.1
    rw [← hq]
    unfold det dot
    ring
  · use q.2
    rw [← hq]
    unfold det dot
    ring

end BPSW.MinorProbeDifference
end

/- Adapted from BPSW.MinorExactPair in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorExactPair

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

open BPSW.MinorFixedCode

open BPSW.MinorHigherMarginal
open BPSW.MinorArray (Arr Pick)
open BPSW.PairTags (tags)
open BPSW.MinorTrial (lowerSet)
open BPSW.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

open BPSW.MinorMarkedProbe (probe mem_trial)
open BPSW.MinorExactCount (exactHits)
open BPSW.MinorRoughFill (fill)
open BPSW.MinorMenu (high)
open BPSW.MinorMarkedGrid (s k)

set_option maxHeartbeats 850000 in
def filterAt (d : Data) (t : Point) (x : Site d) : MinorFilter.Probe :=
  fun j B => MinorLine.Bad x.2 (s d) (k t) j 1 B

set_option maxHeartbeats 850000 in
private theorem formula {X : Arr d.I d.P 1} {e : Edge d}
    (he : e ∈ fill (exactHits d t x i p w) i X) :
    det x.2 e.2.2 = (MinorArray.total x.1:ℤ)-p*((high i (X 0):ℤ)*probe d e i) := by
  obtain ⟨hl,hx,hp,hh,ht⟩ := MinorExactCount.mem he
  have hz : e.2.1 = x.2 := congrArg Prod.snd hx
  have h := MinorMarkedProbe.det_eq hl i ht
  rw [hz,hx,hp,MinorTagSplit.high_eq i _ (X 0) hh,mul_assoc] at h
  exact h

set_option maxHeartbeats 850000 in
theorem test (ht : t ∈ grid (res d)) (hx : x ∈ space d t) (X : Arr d.I d.P 1)
    (e : Edge d) (he : e ∈ fill (exactHits d t x i p w) i X)
    (e' : Edge d) (he' : e' ∈ fill (exactHits d t x i p w) i X)
    (hlt : probe d e i < probe d e' i) :
    filterAt d t x ((probe d e' i - probe d e i) * high i (X 0)) (2^BandGrid.lo 8000 d.b i.val) := by
  obtain ⟨hl,hxe,hp,hs⟩ := MinorFixedCode.mem.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  obtain ⟨hl',hxe',hp',hs'⟩ := MinorFixedCode.mem.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).1
  have hpr := (new_prime hl hp).1
  have hv := (MinorEdgeWeights.mem.mp hl).2.2
  have hw := (MinorEdgeWeights.mem.mp hl').2.2
  have hd := (MinorProjective.eq_iff hpr (prim hv) (prim hw)).mp (code_eq hl hp hs hp' hs')
  have hf := no_dvd hl hp
  rw [hxe] at hf
  have hB : 2^BandGrid.lo 8000 d.b i.val ≤ p := by
    rw [← hp]
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp
      (d.hf.band _ i.property (d.r e.1.1.1 i).property)).1).1.le
  have hb := mem_trial e i
  have hb' := mem_trial e' i
  rw [hxe] at hb
  rw [hxe'] at hb'
  have hj := (MinorAngleTest.legal d x).snd i X (probe d e i,probe d e' i)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,hb'⟩,hlt⟩)
  obtain ⟨u,c,hu⟩ := MinorMarkedGrid.completion d t
  refine MinorProbeDifference.witness hu hj.1
    (lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) (MinorMarkedGrid.lower ht hx)) hB hpr hf hd
      (formula he) (formula he') ?_ (MinorMarkedGrid.small hx hv hw)
  rw [Nat.cast_mul,Nat.cast_sub hlt.le]
  ring

end BPSW.MinorExactPair
end

/- Adapted from BPSW.MinorSharpFill in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSharpFill

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

open BPSW.MinorFixedCode

open BPSW.MinorHigherMarginal
open BPSW.MinorArray (Arr Pick)
open BPSW.PairTags (tags)
open BPSW.MinorTrial (lowerSet)
open BPSW.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

open BPSW.MinorMarkedProbe (probe mem_trial)
open BPSW.MinorExactCount (exactHits)
open BPSW.MinorRoughFill (fill)
open BPSW.MinorMenu (high)
open BPSW.MinorMarkedGrid (s k)

open BPSW.MinorExactPair (filterAt)

set_option maxHeartbeats 850000 in
theorem average (E : Finset (Edge d)) (hE : E ⊆ links d t) (i : ↥d.I) :
    (∑ e ∈ E, MinorGraph.rate d.i e.1.2.1*prob (higher d e i)) ≤
    (1/(↑(width d.b+1:ℕ):ℝ)^8000)*∑ X : Arr d.I d.P 1,
      MinorProb.prob X*((fill E i X).card:ℝ) := by
  let r := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let g (e : Edge d) (X : Arr d.I d.P 1) :=
    if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0
  have hpoint (e) (he : e ∈ E) :
      MinorGraph.rate d.i e.1.2.1*prob (higher d e i) ≤
      r*∑ X : Arr d.I d.P 1, g e X := by
    unfold g
    rw [← marginal d.hf i (d.r e.1.1.1)]
    exact MinorHigherWeight.bound (hE he) i
  refine (Finset.sum_le_sum hpoint).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply congrArg (r * ·)
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold g
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

set_option maxHeartbeats 850000 in
theorem mass (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (i : ↥d.I) (p : ℕ) (w : Choice d) :
    (∑ X : Arr d.I d.P 1, MinorProb.prob X*
      ((fill (exactHits d t x i p w) i X).card:ℝ)) ≤ 2 := by
  let A := MinorMenu.data 8000 d.b d.y x.1
  let f := filterAt d t x
  let g (X : Arr d.I d.P 1) := ∑ a ∈ A.pairs i,
    if f (MinorFilter.shift A i X a) (A.scale i) then (1:ℝ) else 0
  have hpass : pass d t x := (Finset.mem_filter.mp hx).2
  have hu : MinorFilter.OK A f := hpass.2
  calc
    _ ≤ ∑ X : Arr d.I d.P 1, MinorProb.prob X * (1+g X) := by
      refine Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ?_
      · exact MinorExactCount.count X f (MinorExactPair.test ht hx X)
      · have hh := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
        unfold MinorProb.prob
        positivity
    _ = 1 + MinorFilter.omegaSum A i f := by
      simp only [mul_add,mul_one,Finset.sum_add_distrib,MinorProb.mass d.hf 1]
      rfl
    _ ≤ 2 := by linarith only [hu.2 i]

set_option maxHeartbeats 850000 in
theorem sharp_bound (ht : t ∈ grid (res d)) :
    Marked d t (sharp d) (2/(↑(width d.b+1:ℕ):ℝ)^8000) := by
  have hr : 0 ≤ (1/(↑(width d.b+1:ℕ):ℝ)^8000) :=
    div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  refine marked (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  intro x hx i p w _
  have heq : (∑ e ∈ hits d t x i p w, sharp d e * prob (higher d e i)) =
      ∑ e ∈ exactHits d t x i p w, MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) := by
    unfold exactHits
    conv_rhs => rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by
      unfold sharp
      by_cases h : e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 <;> simp [h]
  rw [heq]
  refine (average (t:=t) _ (fun _ he =>
    (MinorFixedCode.mem.mp (Finset.mem_filter.mp he).1).1) i).trans ?_
  refine (mul_le_mul_of_nonneg_left (mass ht hx i p w) hr).trans_eq ?_
  rw [div_mul_eq_mul_div,one_mul]

end BPSW.MinorSharpFill
end

/- Adapted from BPSW.MinorAverageFill in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAverageFill

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

open BPSW.MinorFixedCode

open BPSW.MinorHigherMarginal
open BPSW.MinorArray (Arr Pick)
open BPSW.PairTags (tags)
open BPSW.MinorTrial (lowerSet)
open BPSW.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

open BPSW.MinorRoughFill

set_option maxHeartbeats 850000 in
theorem average {c R : ℝ} (hc : 0 ≤ c) (E : Finset (Edge d)) (hE : E ⊆ links d t)
    (i : ↥d.I) (h : ∀ X : Arr d.I d.P 1, c*(1/(↑(width d.b+1:ℕ):ℝ)^8000)*
      ((fill E i X).card:ℝ) ≤ R) :
    (∑ e ∈ E, MinorGraph.rate d.i e.1.2.1*c*prob (higher d e i)) ≤ R := by
  let r := c*(1/(↑(width d.b+1:ℕ):ℝ)^8000)
  let g (e : Edge d) (X : Arr d.I d.P 1) :=
    if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0
  have hpoint (e) (he : e ∈ E) :
      MinorGraph.rate d.i e.1.2.1*c*prob (higher d e i) ≤
      ∑ X : Arr d.I d.P 1, r*g e X := by
    rw [← Finset.mul_sum]
    unfold r g
    rw [← marginal d.hf i (d.r e.1.1.1),mul_comm _ c,mul_assoc c,mul_assoc c]
    exact mul_le_mul_of_nonneg_left (MinorHigherWeight.bound (hE he) i) hc
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ X : Arr d.I d.P 1, R*MinorProb.prob X := by
      refine Finset.sum_le_sum fun X _ => ?_
      have hn : 0 ≤ MinorProb.prob X := by
        have hh := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
        unfold MinorProb.prob
        positivity
      have heq : (∑ e ∈ E, g e X) = ((fill E i X).card:ℝ)*MinorProb.prob X := by
        change (∑ e ∈ E, if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0) = _
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        rfl
      rw [← Finset.mul_sum,heq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h X) hn
    _ = _ := by rw [← Finset.mul_sum,MinorProb.mass d.hf 1,mul_one]

set_option maxHeartbeats 850000 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem rough_bound (d : Data) (t : Point) :
    Marked d t (rough d) (210/(d.b:ℝ)^258) := by
  refine marked (d := d) (t := t) (k := rough d) (R := 210/(d.b:ℝ)^258) (by positivity) ?_
  intro x _ i p w h
  unfold rough
  exact average (d := d) (t := t) (c := 5*(d.b:ℝ)^192/↑(2^d.y:ℕ))
    (R := 210/(d.b:ℝ)^258) (by positivity) (hits d t x i p w)
    (fun _ he => (MinorFixedCode.mem.mp he).1) i
    (fun X => MinorRoughFill.bound (d := d) (t := t) (x := x) (i := i) (p := p) (w := w) h X)

end BPSW.MinorAverageFill
end

/- Adapted from BPSW.MinorRowsClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRowsClosure

open MinorCase MinorMidpoint MinorPositiveClosure MinorTwoForms

set_option maxHeartbeats 850000 in
theorem counts {d : Data} {t : Point} (ht : t ∈ grid (res d)) : Counts d t :=
  ⟨MinorPlain.sharp_bound d t,MinorPlain.rough_bound d t,
    MinorSharpFill.sharp_bound ht,MinorAverageFill.rough_bound d t⟩

set_option maxHeartbeats 850000 in
theorem rows (d : Data) : Rows d :=
  MinorPositiveClosure.rows fun _ ht => counts ht

set_option maxHeartbeats 850000 in
theorem not_correct_ss (hg : ∀ d, Gram d) : ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorTwoForms.not_correct_ss rows hg

end BPSW.MinorRowsClosure
end

/- Adapted from BPSW.GramFinish in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramFinish

open MinorCase MinorMidpoint MinorNetwork MinorOrbit GramAssembly

set_option maxHeartbeats 850000 in
theorem constant (d : Data) : (4:ℝ)^8000*2^15 ≤ (d.b:ℝ)^7 := by
  have h := d.hg
  unfold BandGrid.g at h
  have hl : 16015 ≤ Nat.log 2 d.b := by omega
  have hb : 1 ≤ d.b := le_trans (by decide) d.hb
  have hp : 2^16015 ≤ d.b :=
    (Nat.pow_le_pow_right (by decide) hl).trans (Nat.pow_log_le_self _ (by omega))
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
  exact_mod_cast hp.trans (Nat.le_self_pow (by decide : 7 ≠ 0) d.b)

set_option maxHeartbeats 850000 in
theorem cancel {X Y C F G : ℝ} (hx : 0 < X) (hy : 0 < Y) (hf : 0 ≤ F) (hg : 0 ≤ G)
    (hc : C * 2^15 ≤ X^7) :
    C*(2^15*Y^2/X^63)*(1/Y*F)*(1/Y*G)*X^56 ≤ F*G := by
  calc
    _ = (C*2^15/X^7)*(F*G) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hf hg) ((div_le_one (pow_pos hx _)).mpr hc)

set_option maxHeartbeats 850000 in
theorem gram (d : Data) : MinorTwoForms.Gram d := by
  intro t ht f g hf hg
  have hn (u : MinorActualDegree.Family d) : 0 ≤ size (graph d t) u :=
    Finset.sum_nonneg fun _ _ => MinorDifference.squared _
  have hb : 0 < (d.b:ℝ) := by
    exact_mod_cast (show 0 < d.b from (by decide : 0 < 2^28).trans_le d.hb)
  exact (mul_le_mul_of_nonneg_right (clean_bound ht hf hg) (pow_nonneg hb.le 56)).trans
    (cancel hb (by positivity : 0 < (↑(2^d.y:ℕ):ℝ)) (hn f) (hn g) (constant d))

end BPSW.GramFinish
end

/- Adapted from BPSW.LogicalRelations in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem prime_acceptsSS_iff_WW {p : ℕ} (hp : Nat.Prime p) :
    AcceptsSS p ↔ AcceptsWW p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  · exact (prime_acceptsSS_iff_selected_ordinaryLucas hp hp2).trans
      (prime_acceptsWW_iff_selected_ordinaryLucas hp hp2).symm

theorem correctSS_of_correctWW (h : Correct AcceptsWW) : Correct AcceptsSS := by
  intro n
  constructor
  · intro hn
    exact (h n).mp (acceptsSS_implies_WW hn)
  · intro hn
    exact (prime_acceptsSS_iff_WW hn).mpr ((h n).mpr hn)

theorem correctSW_of_correctWW (h : Correct AcceptsWW) : Correct AcceptsSW := by
  intro n
  exact ⟨fun hn => (h n).mp (acceptsSW_implies_WW hn),
    fun hn => acceptsSS_implies_SW ((correctSS_of_correctWW h n).mpr hn)⟩

theorem correctWS_of_correctWW (h : Correct AcceptsWW) : Correct AcceptsWS := by
  intro n
  exact ⟨fun hn => (h n).mp (acceptsWS_implies_WW hn),
    fun hn => acceptsSS_implies_WS ((correctSS_of_correctWW h n).mpr hn)⟩

theorem counterexampleSW_of_counterexampleSS (h : HasCounterexample AcceptsSS) :
    HasCounterexample AcceptsSW := by
  obtain ⟨n, hn, hnp⟩ := h
  exact ⟨n, acceptsSS_implies_SW hn, hnp⟩

theorem counterexampleWS_of_counterexampleSS (h : HasCounterexample AcceptsSS) :
    HasCounterexample AcceptsWS := by
  obtain ⟨n, hn, hnp⟩ := h
  exact ⟨n, acceptsSS_implies_WS hn, hnp⟩

end BPSW
end

/- Adapted from BPSW.Restrictions in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem weak_primePower_lift {n p E : ℕ} (h : AcceptsWW n) (hne : n ≠ 2)
    (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n) :
    (2 : ZMod (p ^ E)) ^ (p - 1) = 1 := by
  have hn3 := guardedAccepts_three_le_of_ne_two h hne
  exact ProofBranch.fermat2_primePower_lift (by omega) hp hE hdiv
    (acceptsWW_fermat2_of_ne_two h hne)

theorem weak_not_dvd_nine {n : ℕ} (h : AcceptsWW n) : ¬ 9 ∣ n := by
  by_cases hn2 : n = 2
  · subst n
    decide
  · have hn3 := guardedAccepts_three_le_of_ne_two h hn2
    exact ProofBranch.fermat2_not_dvd_nine (by omega)
      (acceptsWW_fermat2_of_ne_two h hn2)

theorem weak_not_dvd_fortynine {n : ℕ} (h : AcceptsWW n) : ¬ 49 ∣ n := by
  by_cases hn2 : n = 2
  · subst n
    decide
  · have hn3 := guardedAccepts_three_le_of_ne_two h hn2
    exact ProofBranch.fermat2_not_dvd_fortynine (by omega)
      (acceptsWW_fermat2_of_ne_two h hn2)

theorem strong_not_dvd_nine {n : ℕ} (h : AcceptsSS n) : ¬ 9 ∣ n :=
  weak_not_dvd_nine (acceptsSS_implies_WW h)

theorem strong_not_dvd_fortynine {n : ℕ} (h : AcceptsSS n) : ¬ 49 ∣ n :=
  weak_not_dvd_fortynine (acceptsSS_implies_WW h)

theorem weak_counterexample_restrictions {n : ℕ} (h : AcceptsWW n) :
    ¬ 9 ∣ n ∧ ¬ 49 ∣ n ∧ (5 ∣ n → n ≤ 5) := by
  refine ⟨weak_not_dvd_nine h, weak_not_dvd_fortynine h, ?_⟩
  intro hfive
  by_contra hgt
  exact no_weak_of_five_dvd hfive (by omega) h

end BPSW
end

/- Adapted from BPSW.D5Conflict in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem selectedD5_not_one_mod_five {n : ℕ} (hodd : Odd n)
    (hsel : SelectedCore n 0) : n % 5 ≠ 1 := by
  intro hmod
  have hJ : jacobiSym (5 : ℤ) n = -1 := by simpa [selfridgeD] using hsel.1
  have hrec : jacobiSym (5 : ℤ) n = jacobiSym (n : ℤ) 5 := by
    simpa using jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) hodd
  rw [hrec, jacobiSym.mod_left] at hJ
  have hmodInt : (n : ℤ) % (5 : ℕ) = 1 := by exact_mod_cast hmod
  rw [hmodInt, jacobiSym.one_left] at hJ
  norm_num at hJ

theorem d5_fermat_order_conflict {n p : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hsel : SelectedCore n 0) (hF : Fermat2 n) (hdiv : p ∣ n)
    (horder : 5 ∣ orderOf (2 : ZMod p)) : False := by
  have hlocal : (2 : ZMod p) ^ (n - 1) = 1 := by
    have h := congrArg (ZMod.castHom hdiv (ZMod p)) hF
    simpa only [map_pow, map_ofNat, map_one] using h
  have hd : orderOf (2 : ZMod p) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hlocal
  have hfive : 5 ∣ n - 1 := horder.trans hd
  have hnmod : n % 5 = 1 := by omega
  exact selectedD5_not_one_mod_five hodd hsel hnmod

theorem five_dvd_order_61681 : 5 ∣ orderOf (2 : ZMod 61681) := by
  have h40 : orderOf (2 : ZMod 61681) ∣ 40 :=
    orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 61681) ^ 40 = 1)
  by_contra hnot
  have hcop : (orderOf (2 : ZMod 61681)).Coprime 5 :=
    ((Nat.prime_five.coprime_iff_not_dvd).mpr hnot).symm
  have h8 : orderOf (2 : ZMod 61681) ∣ 8 := (hcop.dvd_mul_left).mp h40
  have hpow : (2 : ZMod 61681) ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp h8
  exact (by decide : (2 : ZMod 61681) ^ 8 ≠ 1) hpow

theorem no_weak_D5_multiple_61681 {n : ℕ} (hguards : InputGuards n 0)
    (hF : Fermat2 n) : ¬ 61681 ∣ n := by
  intro hdiv
  exact d5_fermat_order_conflict hguards.1 hguards.2.1 hguards.2.2.2.1.1
    hF hdiv five_dvd_order_61681

end BPSW
end

/- Adapted from BPSW.Main in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem bpswSS_accepts_prime {p : ℕ} (hp : Nat.Prime p) : bpswSS p = true :=
  (bpswSS_spec p).mpr (completeSS p hp)

theorem bpswSW_accepts_prime {p : ℕ} (hp : Nat.Prime p) : bpswSW p = true :=
  (bpswSW_spec p).mpr (completeSW p hp)

theorem bpswWS_accepts_prime {p : ℕ} (hp : Nat.Prime p) : bpswWS p = true :=
  (bpswWS_spec p).mpr (completeWS p hp)

theorem bpswWW_accepts_prime {p : ℕ} (hp : Nat.Prime p) : bpswWW p = true :=
  (bpswWW_spec p).mpr (completeWW p hp)

theorem bpswSS_implies_WW {n : ℕ} (h : bpswSS n = true) : bpswWW n = true :=
  (bpswWW_spec n).mpr (acceptsSS_implies_WW ((bpswSS_spec n).mp h))

theorem bpswSS_correct_of_bpswWW_correct
    (h : ∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n) :
    ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  intro n
  exact ⟨fun hn => (h n).mp (bpswSS_implies_WW hn), bpswSS_accepts_prime⟩

theorem bpswWW_counterexample_of_bpswSS_counterexample
    (h : ∃ n : ℕ, bpswSS n = true ∧ ¬ Nat.Prime n) :
    ∃ n : ℕ, bpswWW n = true ∧ ¬ Nat.Prime n := by
  obtain ⟨n, hn, hnp⟩ := h
  exact ⟨n, bpswSS_implies_WW hn, hnp⟩

theorem bpswWW_correct_iff_sound :
    (∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n) ↔
      (∀ n : ℕ, bpswWW n = true → Nat.Prime n) := by
  exact ⟨fun h n => (h n).mp, fun h n => ⟨h n, bpswWW_accepts_prime⟩⟩

theorem bpswSS_correct_iff_sound :
    (∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n) ↔
      (∀ n : ℕ, bpswSS n = true → Nat.Prime n) := by
  exact ⟨fun h n => (h n).mp, fun h n => ⟨h n, bpswSS_accepts_prime⟩⟩

theorem bpswWW_incorrect_iff_counterexample :
    (¬ ∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n) ↔
      ∃ n : ℕ, bpswWW n = true ∧ ¬ Nat.Prime n := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro n
    refine ⟨?_, bpswWW_accepts_prime⟩
    intro ha
    by_contra hnp
    exact hnone ⟨n, ha, hnp⟩
  · rintro ⟨n, ha, hnp⟩ h
    exact hnp ((h n).mp ha)

theorem bpswSS_incorrect_iff_counterexample :
    (¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n) ↔
      ∃ n : ℕ, bpswSS n = true ∧ ¬ Nat.Prime n := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro n
    refine ⟨?_, bpswSS_accepts_prime⟩
    intro ha
    by_contra hnp
    exact hnone ⟨n, ha, hnp⟩
  · rintro ⟨n, ha, hnp⟩ h
    exact hnp ((h n).mp ha)

theorem bpswWW_factor_restrictions {n : ℕ} (h : bpswWW n = true) :
    ¬ 9 ∣ n ∧ ¬ 49 ∣ n ∧ (5 ∣ n → n ≤ 5) :=
  weak_counterexample_restrictions ((bpswWW_spec n).mp h)

end BPSW
end

/- Adapted from BPSW.Resolution in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.Resolution

set_option maxHeartbeats 850000 in
theorem not_correct_ss : ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n :=
  MinorRowsClosure.not_correct_ss GramFinish.gram

set_option maxHeartbeats 850000 in
theorem common_composite :
    ∃ n m : ℕ, 1 < m ∧ m < n ∧ m ∣ n ∧ ¬ Nat.Prime n ∧
      bpswSS n = true ∧ bpswWW n = true ∧ bpswSW n = true ∧ bpswWS n = true := by
  obtain ⟨n,hn,hp⟩ := bpswSS_incorrect_iff_counterexample.mp not_correct_ss
  have hs := (bpswSS_spec n).mp hn
  have h2 : 2 ≤ n := by
    rcases hs with h | ⟨_,hg,_⟩
    · exact h.ge
    · exact (by decide : 2 ≤ 3).trans hg.1
  obtain ⟨m,hd,hm,hl⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
  exact ⟨n,m,hm,hl,hd,hp,hn,bpswSS_implies_WW hn,
    (bpswSW_spec n).mpr (acceptsSS_implies_SW hs),
    (bpswWS_spec n).mpr (acceptsSS_implies_WS hs)⟩

set_option maxHeartbeats 850000 in
theorem not_correct_ww : ¬ ∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n :=
  fun h => not_correct_ss (bpswSS_correct_of_bpswWW_correct h)

set_option maxHeartbeats 850000 in
theorem not_correct_sw : ¬ ∀ n : ℕ, bpswSW n = true ↔ Nat.Prime n := by
  obtain ⟨n,_,_,_,_,hp,_,_,hs,_⟩ := common_composite
  exact fun h => hp ((h n).mp hs)

set_option maxHeartbeats 850000 in
theorem not_correct_ws : ¬ ∀ n : ℕ, bpswWS n = true ↔ Nat.Prime n := by
  obtain ⟨n,_,_,_,_,hp,_,_,_,hs⟩ := common_composite
  exact fun h => hp ((h n).mp hs)

end BPSW.Resolution
end

