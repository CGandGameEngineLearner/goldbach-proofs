import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band31
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.GroupTheory.OrderOfElement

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


/- Upstream section GramPhysicalSpan. -/
section
open scoped Classical

namespace FiveCycle.GramPhysicalSpan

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

end FiveCycle.GramPhysicalSpan
end

/- Upstream section GramPhysical. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramPhysical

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

end FiveCycle.GramPhysical
end

/- Upstream section GramTransform. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.GramTransform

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

end FiveCycle.GramTransform
end

/- Upstream section GramTagLift. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramTagLift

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

end FiveCycle.GramTagLift
end

/- Upstream section GramEnds. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramEnds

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

end FiveCycle.GramEnds
end

/- Upstream section GramOwn. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramOwn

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

end FiveCycle.GramOwn
end

/- Upstream section GramCauchy. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramCauchy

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

end FiveCycle.GramCauchy
end

/- Upstream section GramDiagonal. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.GramDiagonal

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

end FiveCycle.GramDiagonal
end

/- Upstream section GramRaw. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramRaw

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

end FiveCycle.GramRaw
end

/- Upstream section GramCoprime. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.GramCoprime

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

end FiveCycle.GramCoprime
end

/- Upstream section GramJoin. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramJoin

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

end FiveCycle.GramJoin
end

/- Upstream section GramBlock. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramBlock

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

end FiveCycle.GramBlock
end

/- Upstream section GramBudget. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramBudget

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

end FiveCycle.GramBudget
end

/- Upstream section GramAssembly. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramAssembly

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

end FiveCycle.GramAssembly
end
