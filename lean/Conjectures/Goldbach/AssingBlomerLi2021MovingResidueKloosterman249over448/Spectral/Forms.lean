import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Chart
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageForm -/

/-! Positive forms on the test space before Hilbert space completion. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {E J : Type} [AddCommGroup E] [Module ℂ E]

/-- A positive form, linear in its first argument. -/
structure Form (E : Type) [AddCommGroup E] [Module ℂ E] where
  val : E → E → ℂ
  add (x y z : E) : val (x+y) z = val x z + val y z
  smul (c : ℂ) (x y : E) : val (c • x) y = c * val x y
  star (x y : E) : conj (val x y) = val y x
  nn (x : E) : 0 ≤ (val x x).re

namespace Form
variable (B : Form E)

def mass (x : E) := (B.val x x).re

lemma nonneg (x : E) : 0 ≤ B.mass x := B.nn x

lemma self (x : E) : (B.mass x : ℂ) = B.val x x := Complex.conj_eq_iff_re.mp (B.star x x)

lemma zero (x : E) : B.val 0 x = 0 := by simpa using B.smul 0 0 x

lemma neg (x y : E) : B.val (-x) y = -B.val x y := by simpa using B.smul (-1) x y

lemma sub (x y z : E) : B.val (x-y) z = B.val x z - B.val y z := by
  rw [sub_eq_add_neg,B.add,B.neg,sub_eq_add_neg]

lemma radd (x y z : E) : B.val x (y+z) = B.val x y + B.val x z := by
  rw [←B.star,B.add,map_add,B.star,B.star]

lemma rsub (x y z : E) : B.val x (y-z) = B.val x y - B.val x z := by
  rw [←B.star,B.sub,map_sub,B.star,B.star]

lemma rsmul (c : ℂ) (x y : E) : B.val x (c • y) = conj c * B.val x y := by
  rw [←B.star,B.smul,map_mul,B.star]

lemma sum {ι : Type} (s : Finset ι) (f : ι → E) (x : E) :
    B.val (∑ j ∈ s, f j) x = ∑ j ∈ s, B.val (f j) x := by
  induction s using Finset.induction_on with
  | empty => simp [B.zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,B.add,ih]

lemma cauchy (x y : E) : ‖B.val x y‖^2 ≤ B.mass x * B.mass y := by
  letI c : PreInnerProductSpace.Core ℂ E :=
    { inner := fun a b => B.val b a
      conj_inner_symm := fun a b => B.star a b
      re_inner_nonneg := B.nn, add_left := fun a b c => B.radd c a b
      smul_left := fun a b c => B.rsmul c b a }
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜:=ℂ) y x
  change ‖B.val x y‖ * ‖B.val y x‖ ≤ B.mass y * B.mass x at h
  rwa [←B.star x y,Complex.norm_conj,←sq,mul_comm (B.mass y)] at h

lemma null_iff (x : E) : B.mass x = 0 ↔ ∀ y, B.val x y = 0 := by
  refine ⟨fun h y => ?_,fun h => by rw [mass,h]; rfl⟩
  have e := B.cauchy x y
  rw [h,zero_mul] at e
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))

lemma parallelogram (x y : E) :
    B.mass (x-y) = B.mass x + B.mass y - 2*(B.val x y).re := by
  simp only [mass,B.sub,B.rsub,←B.star x y,Complex.sub_re,Complex.conj_re]
  ring

lemma cross (x y : E) : 2*‖B.val x y‖ ≤ B.mass x + B.mass y := by
  have h := B.cauchy x y
  nlinarith [B.nonneg x,B.nonneg y,sq_nonneg (B.mass x - B.mass y)]

end Form

end MovingPlane.Hecke.Stage
end

/-! ### StageOperator -/

/-! Log-convexity is unnecessary here. Convexity of squared norms and bounded powers suffice. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {E J : Type} [AddCommGroup E] [Module ℂ E]

/-- A scale is absorbed into each operator so that bounded powers on each
test separately are enough to give a contraction. The commutation identity
only needs to hold after taking the Gram form. -/
structure Operators (J E : Type) [AddCommGroup E] [Module ℂ E] where
  base : Form E
  act : J → E →ₗ[ℂ] E
  symm (i : J) (x y : E) : base.val (act i x) y = base.val x (act i y)
  commute (i j : J) (x y : E) :
    base.val (act i (act j x)) y = base.val (act j (act i x)) y
  bounded (i : J) (x : E) : ∃ C : ℝ, ∀ n : ℕ, base.mass (((act i)^n) x) ≤ C

structure State (S : Operators J E) where
  form : Form E
  symm (i : J) (x y : E) : form.val (S.act i x) y = form.val x (S.act i y)
  dom : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, form.mass x ≤ C * S.base.mass x

def Operators.initial (S : Operators J E) : State S :=
  ⟨S.base,S.symm,1,zero_le_one,fun _ => by simp⟩

namespace State
variable {S : Operators J E} (D : State S)

lemma commute (i j : J) (x y : E) :
    D.form.val (S.act i (S.act j x)) y = D.form.val (S.act j (S.act i x)) y := by
  rw [←sub_eq_zero,←D.form.sub]
  refine (D.form.null_iff _).mp ?_ y
  obtain ⟨C,_,hC⟩ := D.dom
  apply le_antisymm ((hC _).trans ?_) (D.form.nonneg _)
  rw [(S.base.null_iff _).mpr (fun z => by rw [S.base.sub,S.commute,sub_self]),mul_zero]

lemma contraction (i : J) (x : E) : D.form.mass (S.act i x) ≤ D.form.mass x := by
  let v (n : ℕ) := ((S.act i)^n) x
  let b (n : ℕ) := D.form.mass (v n)
  have step (n : ℕ) : v (n+1) = S.act i (v n) := by simp [v,pow_succ']
  have hz : v 0 = x := by simp [v]
  have convex (n : ℕ) : b (n+1) - b n ≤ b (n+2) - b (n+1) := by
    have h := D.form.nonneg (v (n+2)-v n)
    rw [D.form.parallelogram,step (n+1),D.symm,←step,←step] at h
    change 0 ≤ b (n+2) + b n - 2*b (n+1) at h
    linarith
  have h : Monotone (fun n => b (n+1) - b n) := monotone_nat_of_le_succ convex
  have hb (n : ℕ) : n * (b 1 - b 0) ≤ b n := by
    induction n with
    | zero => simp only [Nat.cast_zero,zero_mul]; exact D.form.nonneg _
    | succ n ih =>
      have hd : b 1 - b 0 ≤ b (n+1) - b n := h (Nat.zero_le n)
      rw [Nat.cast_succ]
      linarith
  obtain ⟨c,hc⟩ := S.bounded i x
  obtain ⟨C,hC,hb'⟩ := D.dom
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (C*c/(b 1-b 0))
  rw [div_lt_iff₀ (show 0 < b 1 - b 0 by simpa [b,v] using sub_pos.mpr hlt)] at hn
  exact hn.not_ge ((hb n).trans ((hb' _).trans (mul_le_mul_of_nonneg_left (hc n) hC)))

lemma mixed (i : J) (x : E) :
    |(D.form.val (S.act i x) x).re| ≤ D.form.mass x := by
  have h := D.form.cross (S.act i x) x
  have h' := D.contraction i x
  exact (Complex.abs_re_le_norm _).trans (by linarith)

end State

end MovingPlane.Hecke.Stage
end

/-! ### StageBisect -/

/-! Bisect the positive form using an arbitrary symmetric contraction. Both parts retain the whole commuting family. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {E J : Type} [AddCommGroup E] [Module ℂ E]

def dir (b : Bool) : ℝ := if b then 1 else -1

lemma dir_true : dir true = 1 := rfl
lemma dir_false : dir false = -1 := rfl

namespace State
variable {S : Operators J E} (D : State S) (i : J) (b : Bool)

def half (x y : E) := (D.form.val x y + dir b * D.form.val (S.act i x) y) / 2

lemma half_re (x : E) :
    (D.half i b x x).re = (D.form.mass x + dir b * (D.form.val (S.act i x) x).re) / 2 := by
  simp [half,Form.mass]

lemma half_le (x : E) : 0 ≤ (D.half i b x x).re ∧
    (D.half i b x x).re ≤ D.form.mass x := by
  have hh := abs_le.mp (D.mixed i x)
  rw [D.half_re]
  cases b <;> simp only [dir_true,dir_false,neg_one_mul,one_mul] <;> constructor <;> linarith

def splitForm : Form E where
  val := D.half i b
  add x y z := by simp only [half,map_add,D.form.add]; ring
  smul c x y := by simp only [half,map_smul,D.form.smul]; ring
  star x y := by
    simp only [half,map_div₀,map_add,map_mul,Complex.conj_ofReal,D.form.star,D.symm]
    rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  nn x := (D.half_le i b x).1

def split : State S where
  form := D.splitForm i b
  symm j x y := by
    change D.half i b (S.act j x) y = D.half i b x (S.act j y)
    rw [half,half,D.commute i j,D.symm j,D.symm j]
  dom := by
    obtain ⟨C,hC,h⟩ := D.dom
    exact ⟨C,hC,fun x => (D.half_le i b x).2.trans (h _)⟩

lemma split_val (x y : E) :
    (D.split i b).form.val x y =
      (D.form.val x y + dir b * D.form.val (S.act i x) y) / 2 := rfl

lemma split_mass (x : E) :
    (D.split i true).form.mass x + (D.split i false).form.mass x = D.form.mass x := by
  change (D.half i true x x).re + (D.half i false x x).re = _
  rw [D.half_re,D.half_re,dir_true,dir_false]
  ring

lemma split_dominated (x : E) :
    (D.split i b).form.mass x ≤ D.form.mass x :=
  (D.half_le i b x).2

end State

end MovingPlane.Hecke.Stage
end

/-! ### StageCharge -/

/-! A single additive functional controlling countably many positive estimates. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {E J : Type} [AddCommGroup E] [Module ℂ E]

variable {S : Operators J E}

/-- An additive nonnegative functional, compatible with domination. -/
structure Charge (S : Operators J E) where
  val : State S → ℝ
  nn (D) : 0 ≤ val D
  add (D : State S) (j : J) : val (D.split j true) + val (D.split j false) = val D
  dom (D : State S) (C : ℝ) : 0 ≤ C → (∀ x, D.form.mass x ≤ C * S.base.mass x) →
    val D ≤ C * val S.initial

namespace Charge
variable {ι : Type}

def times (b : Charge S) (c : ℝ) (hc : 0 ≤ c) : Charge S where
  val D := c * b.val D
  nn D := mul_nonneg hc (b.nn _)
  add D j := by rw [←mul_add,b.add]
  dom D C hC h := by rw [mul_left_comm C]; exact mul_le_mul_of_nonneg_left (b.dom D C hC h) hc

lemma sums (b : ι → Charge S) (h : Summable (fun i => (b i).val S.initial)) (D : State S) :
    Summable fun i => (b i).val D := by
  obtain ⟨C,hC,hc⟩ := D.dom
  exact Summable.of_nonneg_of_le (fun _ => (b _).nn _) (fun _ => (b _).dom D C hC hc)
    (h.mul_left C)

def series (b : ι → Charge S) (h : Summable (fun i => (b i).val S.initial)) :
    Charge S where
  val D := ∑' i, (b i).val D
  nn D := tsum_nonneg (fun i => (b i).nn D)
  add D j := by
    rw [←(sums b h _).tsum_add (sums b h _)]
    simp only [Charge.add]
  dom D C hC hc := by
    rw [←tsum_mul_left]
    exact (sums b h _).tsum_le_tsum (fun i => (b i).dom D C hC hc) (h.mul_left _)

lemma le_series (b : ι → Charge S) (h : Summable (fun i => (b i).val S.initial))
    (i : ι) (D : State S) : (b i).val D ≤ (series b h).val D :=
  (sums b h D).le_tsum i (fun j _ => (b j).nn _)

theorem majorant [Countable ι] (b : ι → Charge S) :
    ∃ T : Charge S, ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ D, (b i).val D ≤ T.val D * C := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let d (i : ι) := (1/2:ℝ) ^ f i
  have hd (i) : 0 < d i := by unfold d; positivity
  have hs : Summable d := (summable_geometric_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).comp_injective hf
  let c i := d i / (1+(b i).val S.initial)
  have hc (i) : 0 < c i := div_pos (hd i) (add_pos_of_pos_of_nonneg one_pos ((b i).nn _))
  let a i := (b i).times (c i) (hc i).le
  have ha : Summable (fun i => (a i).val S.initial) := by
    refine Summable.of_nonneg_of_le (fun i => (a i).nn _) (fun i => ?_) hs
    change c i * (b i).val S.initial ≤ _
    have h := (b i).nn S.initial
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [hd i]
  refine ⟨series a ha,fun i => ⟨(c i)⁻¹,inv_pos.mpr (hc i),fun D => ?_⟩⟩
  rw [←div_eq_mul_inv,le_div_iff₀ (hc i),mul_comm]
  exact le_series a ha i D

end Charge

end MovingPlane.Hecke.Stage
end

/-! ### StageCompact -/

/-! The space of bounded tests and its representation by left translation. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups

/-- All the test functions used below are supported on bounded frames
whose determinant is at least one. The support bound may vary. -/
def fits (f : Chart → ℂ) (B : ℝ) := ∀ x, f x ≠ 0 → x ∈ slab B

lemma fits.mono {f : Chart → ℂ} {B C : ℝ} (h : fits f B) (hB : B ≤ C) :
    fits f C := fun x hx => ⟨(h x hx).1.trans hB,(h x hx).2⟩

def space : Submodule ℂ (Chart → ℂ) := {
  carrier := {f | Regular f ∧ ∃ B : ℝ, 1 ≤ B ∧ fits f B},
  zero_mem' := ⟨⟨measurable_const,0,le_rfl,fun _ => (norm_zero).le⟩,
    1,le_rfl,fun x hx => (hx rfl).elim⟩, add_mem' := by
    rintro f h ⟨hf,B,b,hb⟩ ⟨hh,C,c,hc⟩
    obtain ⟨F,hF,e⟩ := hf.bound
    obtain ⟨H,hH,d⟩ := hh.bound
    refine ⟨⟨hf.meas.add hh.meas,F+H,add_nonneg hF hH,
      fun x => (norm_add_le _ _).trans (add_le_add (e x) (d x))⟩,
      max B C,le_max_of_le_left b,fun x hx => ?_⟩
    by_cases hfx : f x = 0
    · exact hc.mono (le_max_right _ _) x (by simpa [hfx] using hx)
    exact hb.mono (le_max_left _ _) x hfx
  smul_mem' := by
    rintro z f ⟨hf,B,b,hb⟩
    obtain ⟨F,hF,e⟩ := hf.bound
    refine ⟨⟨measurable_const.mul hf.meas,‖z‖*F,by positivity,fun x => ?_⟩,B,b,
      fun x hx => hb x (fun h => hx (by simp [h]))⟩
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (e x) (norm_nonneg _) }

abbrev Test := ↥space

def test (f : Chart → ℂ) (hr : Regular f) {B : ℝ} (hb : fits f B) : Test :=
  ⟨f,hr,max B 1,le_max_right ..,hb.mono (le_max_left ..)⟩

lemma reg (f : Test) : Regular f.val := f.property.1
lemma window (f : Test) : ∃ B, 1 ≤ B ∧ fits f.val B := f.property.2

lemma asPacket {f : Test} {B : ℝ} (h : fits f.val B) (L : Level) :
    Packet (Average.flat L B) f.val := ⟨reg f,fun x hx => by
      by_contra he
      exact hx (h _ he)⟩

lemma integ (f : Test) : Integrable f.val := by
  obtain ⟨B,_,h⟩ := window f
  exact (asPacket (f:=f) h ⟨1,1,1,by decide,by decide,by decide,dvd_refl _⟩).int

def size (g : Motion) := 1 + |g.a| + |g.b| + |g.c| + |g.d|

lemma size_ge (g : Motion) : 1 ≤ size g := by
  unfold size
  linarith [abs_nonneg g.a,abs_nonneg g.b,abs_nonneg g.c,abs_nonneg g.d]

lemma size_inv (g : Motion) : size g⁻¹ = size g := by
  simp only [size,inv_a,inv_b,inv_c,inv_d,abs_neg]; ring

lemma size_apply (g : Motion) (x : Chart) :
    ‖g.move x‖ ≤ size g * ‖x‖ := by
  have h (a b : ℝ) (he : |a|+|b| ≤ size g) :
      ‖a • x.1 + b • x.2‖ ≤ size g * ‖x‖ := by
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg _))
  rw [Prod.norm_def,max_le_iff]
  exact ⟨h _ _ (by unfold size; linarith [abs_nonneg g.c,abs_nonneg g.d]),
    h _ _ (by unfold size; linarith [abs_nonneg g.a,abs_nonneg g.b])⟩

lemma slab_move {x : Chart} {B : ℝ} (g : Motion) (hx : x ∈ slab B) :
    g.move x ∈ slab (size g * B) :=
  ⟨(size_apply g x).trans (mul_le_mul_of_nonneg_left hx.1 (zero_le_one.trans (size_ge g))),
    by rw [disc_move]; exact hx.2⟩

lemma shifted_fits {f : Chart → ℂ} {B : ℝ} (g : Motion) (hf : fits f B) :
    fits (fun x => f (g⁻¹.move x)) (size g * B) := by
  intro x hx
  simpa using slab_move g (hf _ hx)

def shift (g : Motion) : Test →ₗ[ℂ] Test where
  toFun f := ⟨fun x => f.val (g⁻¹.move x), (reg f).comp g⁻¹,by
    obtain ⟨B,b,h⟩ := window f
    exact ⟨size g * B,one_le_mul_of_one_le_of_one_le (size_ge g) b,shifted_fits g h⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_val (g : Motion) (f : Test) (x : Chart) :
    (shift g f).val x = f.val (g⁻¹.move x) := rfl

@[simp] lemma shift_one (f : Test) : shift 1 f = f := by
  apply Subtype.ext; funext x; simp [shift_val]

lemma shift_mul (g h : Motion) (f : Test) : shift (g*h) f = shift g (shift h f) := by
  apply Subtype.ext; funext x; simp only [shift_val,mul_inv_rev,move_mul]

end MovingPlane.Hecke.Stage
end

/-! ### StageCross -/

/-! Finite overlaps of translated tests and the lifted modular action. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups

/-- One summand in the unfolded inner product. -/
def link (f h : Test) (g : Motion) := ∫ x, f.val x * conj (h.val (g.move x))

lemma pair_int (f h : Test) (g : Motion) :
    Integrable (fun x => f.val x * conj (h.val (g.move x))) := by
  obtain ⟨B,_,hb⟩ := window f
  exact ((asPacket (f:=f) hb ⟨1,1,1,by decide,by decide,by decide,dvd_refl _⟩).mul
    ((reg h).comp g).star).int

lemma link_add (f k h : Test) (g : Motion) : link (f+k) h g = link f h g + link k h g := by
  unfold link
  simp only [Submodule.coe_add,Pi.add_apply,add_mul]
  exact integral_add (pair_int ..) (pair_int ..)

lemma link_smul (z : ℂ) (f h : Test) (g : Motion) : link (z • f) h g = z * link f h g := by
  unfold link
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

lemma link_star (f h : Test) (g : Motion) : conj (link f h g) = link h f g⁻¹ := by
  unfold link
  rw [← integral_conj,←g.invariant (fun x => h.val x * conj (f.val (g⁻¹.move x)))]
  simp only [inv_move,map_mul,starRingEnd_self_apply,mul_comm]

lemma link_shift (f h : Test) (g t : Motion) :
    link (shift t f) h g = link f h (g*t) := by
  unfold link
  rw [←t.invariant (fun x => (shift t f).val x * conj (h.val (g.move x)))]
  simp only [shift_val,inv_move,move_mul]

lemma link_rshift (f h : Test) (g t : Motion) :
    link f (shift t h) g = link f h (t⁻¹*g) := by
  simp only [link,shift_val,move_mul]

lemma link_hit {f h : Test} {g : Motion} (e : link f h g ≠ 0) :
    ∃ x, f.val x ≠ 0 ∧ h.val (g.move x) ≠ 0 := by
  by_contra! he
  refine e ?_
  unfold link
  have H : (fun x => f.val x * conj (h.val (g.move x))) = 0 := by
    funext x
    by_cases t : f.val x = 0
    · simp [t]
    simp [he x t]
  rw [H]
  exact integral_zero Chart ℂ

lemma link_size {f h : Test} {B : ℝ} (hf : fits f.val B) (hh : fits h.val B)
    {g : Motion} (e : link f h g ≠ 0) : size g ≤ 1 + 8*B^2 := by
  obtain ⟨x,he,ht⟩ := link_hit e
  obtain ⟨a,b,c,d⟩ := small_motion (hf _ he) (hh _ ht)
  unfold size
  linarith

lemma link_norm {f h : Test} {C : ℝ} (hc : ∀ x, ‖h.val x‖ ≤ C) (g : Motion) :
    ‖link f h g‖ ≤ (∫ x, ‖f.val x‖) * C := by
  unfold link
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (pair_int ..).norm ((integ _).norm.mul_const _) fun x => ?_)
  dsimp only
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)

def unpack (γ : SL(2,ℤ)) : Motion :=
  ⟨γ 0 0,γ 0 1,γ 1 0,γ 1 1,by exact_mod_cast (Matrix.det_fin_two γ.val).symm.trans γ.property⟩

def deck : SL(2,ℤ) →* Motion where
  toFun := unpack
  map_one' := by apply Motion.ext <;> simp [unpack,one_a,one_b,one_c,one_d]
  map_mul' γ δ := by
    apply Motion.ext <;> simp [unpack,mul_a,mul_b,mul_c,mul_d,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply,Fin.sum_univ_two]

lemma deck_inj : Function.Injective deck := by
  intro γ δ h
  have a := congrArg Motion.a h
  have b := congrArg Motion.b h
  have c := congrArg Motion.c h
  have d := congrArg Motion.d h
  simp only [deck,MonoidHom.coe_mk,OneHom.coe_mk,unpack,Int.cast_inj] at a b c d
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma deck_integral (γ : SL(2,ℤ)) :
    ∃ a b c d : ℤ, Level.coord 1 (deck γ) a b c d :=
  ⟨γ 0 0,γ 0 1,γ 1 0,γ 1 1,(Level.straight_coord ..).mpr ⟨rfl,rfl,rfl,rfl⟩⟩

open CongruenceSubgroup
variable {N : ℕ}

def turn (γ : Gamma0 N) := deck γ.val
lemma turn_mul (γ δ : Gamma0 N) : turn (γ*δ) = turn γ * turn δ := map_mul deck _ _
lemma turn_inv (γ : Gamma0 N) : turn γ⁻¹ = (turn γ)⁻¹ := map_inv deck _
lemma turn_inj : Function.Injective (turn (N:=N)) := fun _ _ h => Subtype.ext (deck_inj h)

lemma finite_link (f h : Test) : Function.HasFiniteSupport (fun γ : Gamma0 N => link f h (turn γ)) := by
  obtain ⟨B,_,b⟩ := window f
  obtain ⟨C,_,c⟩ := window h
  refine ((finite_coords one_pos (max B C)).preimage turn_inj.injOn).subset ?_
  intro γ hγ
  obtain ⟨x,hx,hy⟩ := link_hit (f:=f) (h:=h) (g:=turn γ) hγ
  exact ⟨deck_integral _,x,b.mono (le_max_left ..) _ hx,c.mono (le_max_right ..) _ hy⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageColor -/

/-! The twisted Gram form transforms by the lower-right character. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

def shade (w : Gamma0 N → ℂ) (f h : Test) :=
  ∑ᶠ γ, w γ * link f h (turn γ)

lemma finite_shade (w : Gamma0 N → ℂ) (f h : Test) :
    Function.HasFiniteSupport (fun γ => w γ * link f h (turn γ)) := by
  refine (finite_link (N:=N) f h).subset ?_
  exact fun _ h => (mul_ne_zero_iff.mp h).2

lemma shade_add (w : Gamma0 N → ℂ) (f h z : Test) :
    shade w (f+h) z = shade w f z + shade w h z := by
  simp only [shade,link_add,mul_add]
  exact finsum_add_distrib (finite_shade ..) (finite_shade ..)

lemma shade_smul (w : Gamma0 N → ℂ) (a : ℂ) (f h : Test) :
    shade w (a • f) h = a * shade w f h := by
  rw [shade,shade,mul_finsum]
  exact finsum_congr fun γ => by rw [link_smul,mul_left_comm]

lemma shade_flip (w : Gamma0 N → ℂ) (f h : Test) :
    conj (shade w f h) = shade (fun γ => conj (w γ⁻¹)) h f := by
  unfold shade
  refine ((starRingEnd ℂ).toAddMonoidHom.map_finsum (finite_shade w f h)).trans ?_
  rw [←finsum_comp_equiv (Equiv.inv (Gamma0 N))]
  refine finsum_congr fun γ => ?_
  change conj (w γ⁻¹ * link f h (turn γ⁻¹)) = _
  rw [map_mul,link_star,turn_inv,inv_inv]

lemma shade_shift (w : Gamma0 N → ℂ) (δ : Gamma0 N) (f h : Test) :
    shade w (shift (turn δ) f) h = shade (fun γ => w (γ*δ⁻¹)) f h := by
  unfold shade
  rw [←finsum_comp_equiv (Equiv.mulRight δ⁻¹)]
  exact finsum_congr fun γ => by simp [link_shift,←turn_mul]

lemma shade_sum {ι : Type} (w : Gamma0 N → ℂ) (s : Finset ι) (a : ι → Test) (h : Test) :
    shade w (∑ i ∈ s, a i) h = ∑ i ∈ s, shade w (a i) h := by
  induction s using Finset.induction_on with
  | empty => simpa using shade_smul w 0 0 h
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,shade_add,ih]

lemma shade_left {ι : Type} (w : ι → Gamma0 N → ℂ) (s : Finset ι)
    (a : ι → ℂ) (f h : Test) :
    (∑ i ∈ s, a i * shade (w i) f h) =
    shade (fun γ => ∑ i ∈ s, a i * w i γ) f h := by
  unfold shade
  simp only [sum_mul,mul_finsum,mul_assoc]
  refine (finsum_sum_comm _ _ ?_).symm
  intro i hi
  simpa only [mul_assoc] using finite_shade (fun γ => a i * w i γ) f h

def hue (χ : DirichletCharacter ℂ N) : Gamma0 N →* ℂ :=
  χ.toMonoidHom.comp (Gamma0Map N)

lemma hue_eq (χ : DirichletCharacter ℂ N) (γ : Gamma0 N) : hue χ γ = χ (γ.val 1 1) := rfl

lemma hue_norm (χ : DirichletCharacter ℂ N) (γ : Gamma0 N) : ‖hue χ γ‖ = 1 :=
  χ.unit_norm_eq_one (Units.map (Gamma0Map N) (toUnits γ))

lemma hue_conj (χ : DirichletCharacter ℂ N) (γ : Gamma0 N) :
    conj (hue χ γ) = hue χ γ⁻¹ := by
  rw [← Complex.inv_eq_conj (hue_norm χ γ)]
  exact inv_eq_of_mul_eq_one_right (by rw [← map_mul,mul_inv_cancel,map_one])

lemma hue_swap (χ : DirichletCharacter ℂ N) (γ : Gamma0 N) :
    conj (hue χ γ) = χ (γ.val 0 0) := by
  have h := γ.val.property
  rw [Matrix.det_fin_two] at h
  have h' := congrArg (fun a : ℤ => (a : ZMod N)) h
  simp only [Int.cast_sub,Int.cast_mul,Gamma0_mem.mp γ.property,mul_zero,sub_zero,Int.cast_one] at h'
  rw [←Complex.inv_eq_conj (hue_norm ..),hue_eq]
  exact inv_eq_of_mul_eq_one_left (by rw [←map_mul,h',map_one])

def ink (χ : DirichletCharacter ℂ N) (γ : Gamma0 N) := conj (hue χ γ)

def tone (χ : DirichletCharacter ℂ N) := shade (ink χ)

lemma tone_flip (χ : DirichletCharacter ℂ N) (f h : Test) :
    conj (tone χ f h) = tone χ h f := by
  unfold tone
  rw [shade_flip]
  unfold ink
  simp only [starRingEnd_self_apply,hue_conj,inv_inv]

lemma tone_shift (χ : DirichletCharacter ℂ N) (δ : Gamma0 N) (f h : Test) :
    tone χ (shift (turn δ) f) h = hue χ δ * tone χ f h := by
  unfold tone
  rw [shade_shift,shade,shade,mul_finsum]
  refine finsum_congr fun γ => ?_
  simp only [ink,map_mul,hue_conj,inv_inv]
  ring

end MovingPlane.Hecke.Stage
end

/-! ### StageProject -/

/-! Projection of the congruence-level form to a single Dirichlet character. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

variable [NeZero N]
def white (γ : Gamma0 N) : ℂ := if Gamma0Map N γ = 1 then 1 else 0

lemma lift_unit (u : (ZMod N)ˣ) : ∃ δ : Gamma0 N, Gamma0Map N δ = u.val := by
  let a : ℤ := (u⁻¹.val.val:ℕ)
  let d : ℤ := (u.val.val:ℕ)
  have ha : (a : ZMod N) = u⁻¹.val := by simp [a]
  have hd : (d : ZMod N) = u.val := by simp [d]
  have ht : (N:ℤ) ∣ a*d-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [ha,hd]
  obtain ⟨b,hb⟩ := ht
  let γ : SL(2,ℤ) := ⟨!![a,b;(N:ℤ),d],by
    simp [Matrix.det_fin_two]
    linarith⟩
  have hγ : γ ∈ Gamma0 N := Gamma0_mem.mpr (by change ((N:ℤ) : ZMod N) = 0; simp)
  exact ⟨⟨γ,hγ⟩,hd⟩

def lift (u : (ZMod N)ˣ) := (lift_unit u).choose
lemma lift_rule (u : (ZMod N)ˣ) : Gamma0Map N (lift u) = u.val := (lift_unit u).choose_spec

lemma filter_lift (γ : Gamma0 N) (u : (ZMod N)ˣ) :
    white (γ * (lift u)⁻¹) = if Gamma0Map N γ = u.val then 1 else 0 := by
  unfold white
  congr 1
  apply propext
  constructor
  · intro h
    have e := congrArg (· * Gamma0Map N (lift u)) h
    rw [←map_mul,mul_assoc,inv_mul_cancel,mul_one,one_mul,lift_rule] at e
    exact e
  intro h
  rw [map_mul,h,←lift_rule,←map_mul,mul_inv_cancel,map_one]

def project (χ : DirichletCharacter ℂ N) (f : Test) :=
  ∑ u : (ZMod N)ˣ, conj (χ u) • shift (turn (lift u)) f

lemma project_left (χ : DirichletCharacter ℂ N) (f h : Test) :
    shade (white (N:=N)) (project χ f) h = tone χ f h := by
  unfold project tone
  rw [shade_sum]
  simp_rw [shade_smul,shade_shift]
  rw [shade_left]
  refine congrArg (fun w => shade w f h) (funext fun γ => ?_)
  change ∑ u : (ZMod N)ˣ, conj (χ u) * white (γ * (lift u)⁻¹) = ink χ γ
  let t := Units.map (Gamma0Map N) (toUnits γ)
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · rw [filter_lift,if_pos (show Gamma0Map N γ = t.val from rfl),mul_one]; rfl
  intro u _ hu
  rw [filter_lift,if_neg (fun e => hu (Units.ext e.symm)),mul_zero]

lemma project_both (χ : DirichletCharacter ℂ N) (f : Test) :
    shade (white (N:=N)) (project χ f) (project χ f) = (N.totient : ℂ) * tone χ f f := by
  rw [project_left,←tone_flip]
  have h : tone χ (project χ f) f = (N.totient : ℂ) * tone χ f f := by
    unfold project
    change shade (ink χ) _ f = _
    rw [shade_sum]
    refine Eq.trans (sum_congr rfl (g:=fun _ => tone χ f f) fun u _ => ?_) ?_
    · rw [shade_smul]
      change conj (χ u) * tone χ (shift (turn (lift u)) f) f = _
      rw [tone_shift]
      have e : hue χ (lift u) = χ u := congrArg χ (lift_rule u)
      rw [e,←mul_assoc,←Complex.inv_eq_conj (χ.unit_norm_eq_one u),
        inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [χ.unit_norm_eq_one]; norm_num)),one_mul]
    rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  rw [h,map_mul,map_natCast,tone_flip]

lemma project_total (f h : Test) :
    (∑ χ : DirichletCharacter ℂ N, tone χ f h) =
      (N.totient:ℂ) * shade (white (N:=N)) f h := by
  unfold tone shade
  rw [sum_finsum_comm _ _ (fun _ _ => finite_shade ..),mul_finsum]
  refine finsum_congr fun γ => ?_
  rw [←sum_mul,←mul_assoc]
  unfold ink hue white
  simp only [MonoidHom.coe_comp,Function.comp_apply,MulChar.coe_toMonoidHom,←map_sum,
    DirichletCharacter.sum_characters_eq]
  split <;> simp

end MovingPlane.Hecke.Stage
end

/-! ### StageWhite -/

/-! The periodized norm and the sum of its positive character components. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

open Average

def ground (N : ℕ) [NeZero N] : Level := ⟨N,N,1,NeZero.pos _,NeZero.pos _,one_pos,dvd_refl _⟩

variable [NeZero N]
lemma straight_turn {γ : Gamma0 N} (h : Gamma0Map N γ = 1) :
    turn γ ∈ (ground N).straight := by
  have h₁ := (Gamma1_to_Gamma0_mem γ).mp (Gamma1_mem'.mpr h)
  refine ⟨γ.val 0 0,γ.val 0 1,γ.val 1 0,γ.val 1 1,
    (Level.straight_coord ..).mpr ⟨rfl,rfl,rfl,rfl⟩,?_,h₁.1,h₁.2.1⟩
  simpa [ground,Level.q] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h₁.2.2

lemma straight_deck {g : Motion} (h : g ∈ (ground N).straight) :
    ∃ γ : Gamma0 N, Gamma0Map N γ = 1 ∧ turn γ = g := by
  obtain ⟨a,b,c,d,h,hd,_,ht⟩ := h
  obtain ⟨ha,hb,hc,hd'⟩ := (Level.straight_coord ..).mp h
  have e := g.det
  rw [ha,hb,hc,hd'] at e
  have he : a*d-b*c = 1 := by exact_mod_cast e
  let γ : SL(2,ℤ) := ⟨!![a,b;c,d],by simpa [Matrix.det_fin_two] using he⟩
  have hγ : γ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    change (c : ZMod N) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    simpa [ground,Level.q] using hd
  exact ⟨⟨γ,hγ⟩,ht,Motion.ext ha.symm hb.symm hc.symm hd'.symm⟩

lemma white_eq (N : ℕ) [NeZero N] (i : Bool) {f h : Test} {B : ℝ}
    (hf : fits f.val B) (hh : fits h.val B) :
    shade (white (N:=N)) f h = (flat (ground N) B).corr i i f.val h.val := by
  let s := (flat (ground N) B).active i i
  let t := (s.preimage turn (turn_inj (N:=N)).injOn).filter (fun γ => Gamma0Map N γ = 1)
  have mem (γ : Gamma0 N) : γ ∈ t ↔ turn γ ∈ s ∧ Gamma0Map N γ = 1 := by
    simp [t]
  rw [Room.corr_eq (asPacket (f:=f) hf _) (reg h),shade]
  rw [finsum_eq_sum_of_support_subset _ (s:=t)]
  · refine sum_bij (fun γ _ => turn γ) (fun γ hγ => ((mem γ).mp hγ).1)
      (fun _ _ _ _ e => turn_inj e) ?_ ?_
    · intro g hg
      obtain ⟨γ,hγ,rfl⟩ := straight_deck (N:=N) ((flat (ground N) B).mem_active.mp hg).1
      exact ⟨γ,(mem γ).mpr ⟨hg,hγ⟩,rfl⟩
    intro γ hγ
    rw [white,if_pos ((mem γ).mp hγ).2,one_mul]; rfl
  intro γ hγ
  obtain ⟨hw,he⟩ := mul_ne_zero_iff.mp hγ
  have e : Gamma0Map N γ = 1 := by
    by_contra ne
    exact hw (if_neg ne)
  obtain ⟨x,hx,hy⟩ := link_hit he
  exact (mem γ).mpr ⟨(flat (ground N) B).mem_active.mpr ⟨straight_turn e,x,hf _ hx,hh _ hy⟩,e⟩

lemma white_real (N : ℕ) [NeZero N] (f : Test) :
    ((‖shade (white (N:=N)) f f‖ : ℝ) : ℂ) = shade (white (N:=N)) f f := by
  obtain ⟨B,_,hf⟩ := window f
  let E := flat (ground N) B
  have h : Packet E f.val := asPacket (f:=f) hf _
  rw [white_eq N false hf hf,Room.diagonal h,Room.gram h h]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [Room.energy,E.pair_norm,Room.share,Complex.mul_conj',Complex.ofReal_mul,sq]

lemma tone_nn (χ : DirichletCharacter ℂ N) (f : Test) : 0 ≤ (tone χ f f).re := by
  have h := white_real N (project χ f)
  rw [project_both] at h
  have e := congrArg Complex.re h
  rw [Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero] at e
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans_eq e)
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N))

def gramForm (χ : DirichletCharacter ℂ N) : Form Test :=
  ⟨tone χ,shade_add _,shade_smul _,tone_flip χ,tone_nn χ⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageGrid -/

/-! Counting possible integer translates in an anisotropic box. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

def bar (A : ℝ) : Finset ℤ := Icc (-⌊A⌋) ⌊A⌋

lemma mem_bar {n : ℤ} {A : ℝ} (h : |(n:ℝ)| ≤ A) : n ∈ bar A := by
  have he : (↑|n| : ℝ) ≤ A := by simpa
  exact mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr he))

lemma card_bar {A : ℝ} (ha : 0 ≤ A) : ((bar A).card : ℝ) ≤ 1+2*A := by
  have hn := Int.floor_nonneg.mpr ha
  rw [bar,Int.card_Icc,←Int.cast_natCast (R:=ℝ) (_-_:ℤ).toNat,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [Int.floor_le A]

def tag (γ : SL(2,ℤ)) := (γ 0 0,γ 0 1,γ 1 0,γ 1 1)

lemma tag_inj : Function.Injective tag := by
  intro γ δ h
  simp only [tag,Prod.mk.injEq] at h
  obtain ⟨a,b,c,d⟩ := h
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

def box (A B C D : ℝ) := (1+2*A) * ((1+2*B)*((1+2*C)*(1+2*D)))

def inside (g : Motion) (A B C D : ℝ) := |g.a| ≤ A ∧ |g.b| ≤ B ∧ |g.c| ≤ C ∧ |g.d| ≤ D

lemma count_box {ι : Type} {A B C D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (s : Finset ι) {e : ι → SL(2,ℤ)}
    (he : Function.Injective e) (hs : ∀ i ∈ s, inside (deck (e i)) A B C D) :
    (s.card:ℝ) ≤ box A B C D := by
  let t := bar A ×ˢ (bar B ×ˢ (bar C ×ˢ bar D))
  have h : s.card ≤ t.card := by
    apply card_le_card_of_injOn (tag ∘ e) _ (tag_inj.comp he).injOn
    intro i hi
    obtain ⟨a,b,c,d⟩ := hs i hi
    exact mem_product.mpr ⟨mem_bar a,mem_product.mpr ⟨mem_bar b,mem_product.mpr
      ⟨mem_bar c,mem_bar d⟩⟩⟩
  refine (Nat.cast_le.mpr h).trans ?_
  simp only [t,card_product,Nat.cast_mul,box]
  gcongr
  · exact card_bar ha
  · exact card_bar hb
  · exact card_bar hc
  · exact card_bar hd

lemma size_nonneg (g : Motion) : 0 ≤ size g := zero_le_one.trans (size_ge g)

lemma inside_size (g : Motion) : inside g (size g) (size g) (size g) (size g) := by
  unfold inside size
  exact ⟨by linarith [abs_nonneg g.b,abs_nonneg g.c,abs_nonneg g.d],
    by linarith [abs_nonneg g.a,abs_nonneg g.c,abs_nonneg g.d],
    by linarith [abs_nonneg g.a,abs_nonneg g.b,abs_nonneg g.d],
    by linarith [abs_nonneg g.a,abs_nonneg g.b,abs_nonneg g.c]⟩

lemma size_submul (g h : Motion) : size (g*h) ≤ size g * size h := by
  have hi (x y u v : ℝ) : |x*u+y*v| ≤ |x| * |u|+|y| * |v| := by
    simpa only [abs_mul] using abs_add_le (x*u) (y*v)
  have h₁ : |h.a|+|h.b| ≤ size h := by unfold size; linarith [abs_nonneg h.c,abs_nonneg h.d]
  have h₂ : |h.c|+|h.d| ≤ size h := by unfold size; linarith [abs_nonneg h.a,abs_nonneg h.b]
  rw [show size (g*h) = 1 + |g.a*h.a+g.b*h.c| + |g.a*h.b+g.b*h.d| +
      |g.c*h.a+g.d*h.c| + |g.c*h.b+g.d*h.d| by rfl,
    show size g = 1+|g.a|+|g.b|+|g.c|+|g.d| by rfl]
  linarith only [hi g.a g.b h.a h.c,hi g.a g.b h.b h.d,hi g.c g.d h.a h.c,
    hi g.c g.d h.b h.d,size_ge h,
    mul_le_mul_of_nonneg_left h₁ (abs_nonneg g.a),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg g.b),
    mul_le_mul_of_nonneg_left h₁ (abs_nonneg g.c),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg g.d)]

lemma box_eq (x : ℝ) : box x x x x = (1+2*x)^4 := by unfold box; ring

lemma inside.mono {g : Motion} {a b c d u v w z : ℝ} (h : inside g a b c d)
    (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w) (hd : d ≤ z) : inside g u v w z :=
  ⟨h.1.trans ha,h.2.1.trans hb,h.2.2.1.trans hc,h.2.2.2.trans hd⟩

lemma inside_of_size {g : Motion} {L : ℝ} (h : size g ≤ L) : inside g L L L L :=
  (inside_size g).mono h h h h

end MovingPlane.Hecke.Stage
end

/-! ### StageNorm -/

/-! Uniform polynomial bounds for translates, with an anisotropic version for high cusps. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

variable [NeZero N]
def portion (χ : DirichletCharacter ℂ N) (f : Test) (g h : Motion) (γ : Gamma0 N) :=
  ink χ γ * link f f (h⁻¹ * (turn γ * g))

lemma portion_eq (χ : DirichletCharacter ℂ N) (f : Test) (g h : Motion) (γ : Gamma0 N) :
    portion χ f g h γ = ink χ γ * link (shift g f) (shift h f) (turn γ) := by
  rw [portion,link_shift,link_rshift]

lemma portion_finite (χ : DirichletCharacter ℂ N) (f : Test) (g h : Motion) :
    Function.HasFiniteSupport (portion χ f g h) := by
  rw [show portion χ f g h = _ from funext (portion_eq χ f g h)]
  exact finite_shade ..

lemma unfold_shifts (χ : DirichletCharacter ℂ N) (f : Test) (g h : Motion) :
    (gramForm χ).val (shift g f) (shift h f) = ∑ᶠ γ, portion χ f g h γ := by
  simp only [portion_eq]
  rfl

lemma charge_bound (χ : DirichletCharacter ℂ N) (f : Test) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g h γ, ‖portion χ f g h γ‖ ≤ K := by
  obtain ⟨C,hC,he⟩ := (reg f).bound
  refine ⟨(∫ x, ‖f.val x‖) * C,mul_nonneg
    (integral_nonneg fun _ => norm_nonneg _) hC,fun g h γ => ?_⟩
  rw [portion,norm_mul,ink,Complex.norm_conj,hue_norm,one_mul]
  exact link_norm (h:=f) he _

lemma mass_box (χ : DirichletCharacter ℂ N) (f : Test) :
    ∃ L K : ℝ, 1 ≤ L ∧ 0 ≤ K ∧
      ∀ (g h : Motion) (e : Gamma0 N → SL(2,ℤ)), Function.Injective e →
      ∀ {A B C D : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D →
      (∀ γ, size (h⁻¹ * (turn γ * g)) ≤ L → inside (deck (e γ)) A B C D) →
      ‖(gramForm χ).val (shift g f) (shift h f)‖ ≤ box A B C D * K := by
  obtain ⟨R,_,hr⟩ := window f
  obtain ⟨K,hK,hk⟩ := charge_bound χ f
  refine ⟨1+8*R^2,K,by nlinarith,hK,?_⟩
  intro g h e he A B C D ha hb hc hd hbox
  let hf := portion_finite χ f g h
  rw [unfold_shifts,finsum_eq_sum _ hf]
  have hh (γ) (hγ : γ ∈ hf.toFinset) : inside (deck (e γ)) A B C D := by
    have hn : portion χ f g h γ ≠ 0 := hf.mem_toFinset.mp hγ
    exact hbox γ (link_size (f:=f) (h:=f) hr hr (mul_ne_zero_iff.mp hn).2)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun γ _ => hk g h γ)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_box ha hb hc hd _ he hh) hK

lemma orbit_bound (χ : DirichletCharacter ℂ N) (f : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖(gramForm χ).val (shift g f) f‖ ≤ C * size g ^ 4 := by
  obtain ⟨L,K,hL,hK,H⟩ := mass_box χ f
  have hl := zero_le_one.trans hL
  refine ⟨(1+2*L)^4 * K,by positivity,fun g => ?_⟩
  have hg := size_ge g
  have ht := mul_nonneg hl (size_nonneg g)
  have h := H g 1 Subtype.val Subtype.val_injective ht ht ht ht (by
    intro γ hγ
    simp only [inv_one,one_mul] at hγ
    apply inside_of_size
    change size (turn γ) ≤ _
    calc
      _ = size ((turn γ * g)*g⁻¹) := by rw [mul_inv_cancel_right]
      _ ≤ size (turn γ * g) * size g⁻¹ := size_submul .. 
      _ ≤ L * size g := by rw [size_inv]; exact mul_le_mul_of_nonneg_right hγ (size_nonneg _))
  rw [shift_one,box_eq] at h
  refine h.trans ?_
  rw [mul_right_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) _) hK

end MovingPlane.Hecke.Stage
end
