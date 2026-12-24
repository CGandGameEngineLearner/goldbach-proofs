import Mathlib
import Conjectures.Bsd.ClosureExportShaPackC
import Conjectures.Bsd.ClosureShaEdgeCollision
import Conjectures.Bsd.ClosureShaTerminalSwitching

/-!
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Upstream modules marked below are under lean/OAI/NumberTheory/ShaFiniteness.
SPDX-License-Identifier: Apache-2.0. See lean/LICENSE in the upstream repository.
The assembly below uses the verified edge and switching modules together
and proves its numerical comparisons directly.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaPackA Conjectures.Bsd.ShaPackB
local instance : EdgeCollision := edgeCollision

namespace Conjectures.Bsd.ShaPackA.Param
theorem D_eq (u : Param) : u.D = u.r ^ (100 * B) := u.natural_level u.D_dyadic

theorem P_pos (u : Param) : 0 < u.P := by
  unfold P
  with_reducible exact pow_pos u.X_pos 100

theorem L_pos (u : Param) : 0 < u.L := mul_pos u.h_pos (by norm_num)
end Conjectures.Bsd.ShaPackA.Param

namespace Conjectures.Bsd.ShaPackC.Assembly
open Real

theorem multiplier_pos (u : Param) : 0 < multiplier u := by
  have good (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      0 < a * b / √c := div_pos (mul_pos ha hb) (sqrt_pos.mpr hc)
  unfold multiplier
  with_reducible exact good u.P u.L u.h u.P_pos u.L_pos u.h_pos

lemma extract_gain {x y v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (1e64:ℝ) ≤ x * (y * 100) / √y * (√(40000000000 * y))⁻¹ *
       ((1e100:ℝ) * 4e10) * v) : 1 / (1e50 * x) ≤ v := by
  have hs : √(40000000000:ℝ) = 200000 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 40000000000), hs] at h
  have hy' := Real.sqrt_pos.mpr hy
  field_simp at h
  rw [Real.sq_sqrt hy.le] at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hy
  linarith only [h, hy]

lemma strict_gap {x : ℝ} (hx : (1e100:ℝ) < x) :
    1 / x ^ 4 < 1 / (1e50 * x) := by
  have h : 1 < x := lt_trans (by norm_num) hx
  have hp : 0 < x := zero_lt_one.trans h
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [show 4 = 3 + 1 from rfl, pow_succ]
  exact mul_lt_mul_of_pos_right ((lt_trans (by norm_num) hx).trans_le
    (le_self_pow₀ h.le (by decide))) hp

end Conjectures.Bsd.ShaPackC.Assembly

/- Flags/GaussianClip -/
namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {X : Type u} [Flags X]
private lemma clip_point {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (max (min t a) (-a) - t) ^ 2 ≤ t ^ 8 / a ^ 6 := by
  rcases le_total t (-a) with ht|ht
  · rw [max_eq_right (le_trans (min_le_left ..) ht)]
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (-t)^2 * (-t)^6 := by gcongr <;> linarith
      _ = _ := by ring
  rw [max_eq_left (le_min ht (by linarith))]
  rcases le_total t a with h|h
  · rw [min_eq_left h, sub_self]
    norm_num
    positivity
  · rw [min_eq_right h, show (a-t)^2 = (t-a)^2 by ring, le_div_iff₀ (by positivity)]
    calc
      _ ≤ t^2 * t^6 := by gcongr; linarith
      _ = _ := by ring

private lemma tail_point (x : ℝ) :
    x ^ 8 ≤ 40320 * (Real.exp x + Real.exp (-x)) := by
  have h (x : ℝ) (hx : 0 ≤ x) : x ^ 8 ≤ 40320 * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp x hx 8
    norm_num [Nat.factorial] at h
    linarith
  rcases le_total 0 x with hx|hx
  · linarith [h x hx, Real.exp_pos (-x)]
  · linarith [h (-x) (by linarith), Real.exp_pos x]

private lemma clip_bound (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    ∫ t, (max (min t a) (-a) - t)^2 ∂gaussianReal 0 v ≤
      1e6 * (v : ℝ)^4 / a^6 := by
  rcases eq_or_ne v 0 with rfl|hv
  · simp [min_eq_left ha.le, max_eq_left (neg_nonpos.mpr ha.le)]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  let r := (Real.sqrt v)⁻¹
  have hr : (v : ℝ) * r^2 = 1 := by rw [inv_pow, Real.sq_sqrt hv'.le, mul_inv_cancel₀ hv'.ne']
  have hm (x : ℝ) : (∫ t, Real.exp (x*t) ∂gaussianReal 0 v) =
      Real.exp (0*x + v*x^2/2) := congrFun mgf_fun_id_gaussianReal x
  refine le_trans (b := ∫ t, (v : ℝ)^4 *
      (40320 * (Real.exp (r*t) + Real.exp (-r*t))) / a^6 ∂gaussianReal 0 v) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · exact ((((integrable_exp_mul_gaussianReal r).add
        (integrable_exp_mul_gaussianReal (-r))).const_mul _).const_mul _).div_const _
    · exact .of_forall fun t ↦ (clip_point ha t).trans
        (div_le_div_of_nonneg_right (by
          rw [neg_mul]
          refine le_trans (b := (v : ℝ)^4 * (r*t)^8) ?_
            (mul_le_mul_of_nonneg_left (tail_point _) (by positivity))
          rw [mul_pow, ← mul_assoc, show 8 = 2*4 from rfl, pow_mul r, ← mul_pow,
            hr, one_pow, one_mul]) (by positivity))
  · rw [integral_div, integral_const_mul, integral_const_mul,
      integral_add (integrable_exp_mul_gaussianReal r) (integrable_exp_mul_gaussianReal (-r)),
      hm, hm, neg_sq, hr, zero_mul, zero_mul, zero_add]
    have h : Real.exp (1/2) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      simpa [show (1 : ℝ)-2⁻¹ = 1/2 by norm_num] using
        Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    rw [mul_comm (1e6:ℝ)]
    gcongr
    linarith

lemma gaussian_clip {x : X} {a : ℝ} {v : ℝ≥0}
    (h : displ 0 x = gaussianReal 0 v) (ha : 0 < a) :
    dist x (clip x (-a) a) ^ 2 ≤ 1e6 * (v : ℝ)^4 / a^6 := by
  rw [dist_sq_clip, h]
  exact clip_bound _ ha

end Conjectures.Bsd.SeedC03.ShaFiniteness

/- Flags/Reg -/
namespace OAI.NumberTheory.ShaFiniteness.Reg
variable {α β : Type*} (r : Reg α)
@[simp] theorem put_self (w : TapeBits) : r.put w (r w) = w :=
  r.eq_of_eq_and_out (r.put_apply ..) (fun _ h => r.put_out _ _ h)

@[simp] theorem put_put (w : TapeBits) (a b : α) :
    r.put (r.put w a) b = r.put w b := by
  apply r.eq_of_eq_and_out (by simp)
  intro i hi
  simp [put_out, hi]
variable (s : Reg β)
theorem prod_put (h : Disjoint r.bits s.bits) (w : TapeBits) (a : α × β) :
    (r.prod s h).put w a = r.put (s.put w a.2) a.1 := by
  apply (r.prod s h).eq_of_eq_and_out
  · rw [put_apply, prod_apply, put_apply, s.put_disjoint h.symm, put_apply]
  · intro i hi; rw [put_out _ _ _ hi]
    simp only [prod_bits, Finset.mem_union, not_or] at hi
    rw [put_out _ _ _ hi.1, put_out _ _ _ hi.2]


end OAI.NumberTheory.ShaFiniteness.Reg

/- HeckeWeil/AR/ClipMetric -/
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Filter Set
open scoped Topology

variable {X : Type*} [WBT X]

lemma projects_Icc (x : X) {a b : X} (h : a ≤ b) :
    Projects (Icc a b) x (x ⊓ b ⊔ a) := by
  refine ⟨⟨le_sup_right, sup_le inf_le_right h⟩, ?_⟩
  intro z hz
  have hi := (projects_inf x b).sq_le hz.2
  have hj := (projects_sup (x ⊓ b) a).sq_le hz.1
  have hc := cross_nonneg (show x ⊓ b ≤ x from inf_le_left)
    (show x ⊓ b ≤ x ⊓ b ⊔ a from le_sup_left)
  rw [cross, dist_self] at hc
  linarith

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

/- Layout -/
namespace Conjectures.Bsd.ShaPackC
namespace Layout

variable {u : Param} {M : Type} (l : Layout u M)

def bits : Finset ℕ := l.y.bits ∪ l.mark.bits
def perm : Equiv.Perm u.Γ →* Gate := l.y.gate

theorem shift_on (f : M → u.Γ) : (l.shift f).On l.bits :=
  Reg.gate_on (l.y.prod l.mark l.disj) _

theorem shift_eq (f : M → u.Γ) (w : TapeBits) :
    l.shift f w = l.y.put w (l.y w - f (l.mark w)) := by
  rw [shift, Reg.gate_eq, Reg.prod_put, Reg.prod_apply]
  simp

theorem shift_out (f : M → u.Γ) (w : TapeBits) {i : ℕ} (hi : i ∉ l.y.bits) :
    l.shift f w i = w i := by rw [shift_eq, Reg.put_out _ _ _ hi]

@[simp] theorem y_shift (f : M → u.Γ) (w : TapeBits) :
    l.y (l.shift f w) = l.y w - f (l.mark w) := by rw [shift_eq, Reg.put_apply]

@[simp] theorem mark_shift (f : M → u.Γ) (w : TapeBits) :
    l.mark (l.shift f w) = l.mark w := by rw [shift_eq, Reg.put_disjoint _ l.disj.symm]

@[simp] theorem shift_zero : l.shift 0 = 1 :=
  Gate.ext fun _ => by simp [shift_eq]

theorem shift_add (f g : M → u.Γ) : l.shift (f + g) = l.shift f * l.shift g :=
  Gate.ext fun w => by
    rw [Gate.mul_apply, shift_eq, shift_eq, y_shift, mark_shift, shift_eq, Reg.put_put,
        sub_sub, Pi.add_apply, add_comm]

theorem shift_neg (f : M → u.Γ) : l.shift (-f) = (l.shift f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shift_add, neg_add_cancel, shift_zero])

@[simp] theorem y_inv_shift (f : M → u.Γ) (w : TapeBits) :
    l.y ((l.shift f)⁻¹ w) = l.y w + f (l.mark w) := by
  rw [← shift_neg, y_shift, Pi.neg_apply, sub_neg_eq_add]

@[simp] theorem mark_inv_shift (f : M → u.Γ) (w : TapeBits) :
    l.mark ((l.shift f)⁻¹ w) = l.mark w := by rw [← shift_neg, mark_shift]

theorem perm_on (g : Equiv.Perm u.Γ) : (l.perm g).On l.y.bits := l.y.gate_on g

@[simp] theorem y_perm (g : Equiv.Perm u.Γ) (w : TapeBits) :
    l.y (l.perm g w) = g (l.y w) := Reg.gate_apply ..

@[simp] theorem mark_perm (g : Equiv.Perm u.Γ) (w : TapeBits) :
    l.mark (l.perm g w) = l.mark w := l.mark.put_disjoint l.disj.symm _ _

@[simp] theorem y_inv_perm (g : Equiv.Perm u.Γ) (w : TapeBits) :
    l.y ((l.perm g)⁻¹ w) = g⁻¹ (l.y w) := Reg.gate_inv_apply ..

@[simp] theorem mark_inv_perm (g : Equiv.Perm u.Γ) (w : TapeBits) :
    l.mark ((l.perm g)⁻¹ w) = l.mark w := l.mark.put_disjoint l.disj.symm _ _

theorem perm_mul_shift (e : u.Γ ≃+ u.Γ) (f : M → u.Γ) :
    l.perm e.toEquiv * l.shift f = l.shift (e ∘ f) * l.perm e.toEquiv :=
  Gate.ext fun w => by
    rw [Gate.mul_apply, Gate.mul_apply]
    apply l.y.eq_of_eq_and_out
    · rw [y_perm, y_shift, y_shift, y_perm, mark_perm]
      exact map_sub e _ _
    · intro i hi
      rw [(l.perm_on _).out _ hi, l.shift_out _ _ hi, l.shift_out _ _ hi, (l.perm_on _).out _ hi]

end Layout
end Conjectures.Bsd.ShaPackC

/- Assembly/Code -/
namespace Conjectures.Bsd.ShaPackC

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
variable {u : Param} {n k : ℕ}

private theorem place_values (u : Param) {m : ℕ} (h : u.D = u.r ^ m) :
    Nonempty (Code u (m+m)) := by
  let p (i : Fin m) : ZMod u.D := (u.r : ZMod u.D) ^ i.val
  let e₀ : Fin u.D ≃ ZMod u.D :=
    ⟨fun i => (i.val : ZMod u.D), fun z => ⟨z.val, z.val_lt⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), ZMod.natCast_zmod_val⟩
  let e : (Fin m → Fin u.r) ≃ ZMod u.D :=
    finFunctionFinEquiv.trans ((finCongr h.symm).trans e₀)
  have e_apply (b) : e b = ∑ i, ((b i : Fin u.r) : ℕ) • p i := by
    change ((finFunctionFinEquiv b).val : ZMod u.D) = _
    rw [finFunctionFinEquiv_apply]
    simp [p, nsmul_eq_mul]

  refine ⟨⟨Fin.addCases (fun i => (p i, 0)) (fun i => (0, p i)),
    (Fin.appendEquiv m m).symm.trans (Equiv.prodCongr e e), fun b => ?_⟩⟩
  rw [Fin.sum_univ_add, Equiv.trans_apply, Fin.appendEquiv_symm_apply]
  simp_rw [Fin.addCases_left, Fin.addCases_right]
  apply Prod.ext <;> simp [e_apply, Prod.fst_sum, Prod.snd_sum]

theorem exists_dimensions_code (u : Param) :
    ∃ n k, Dimensions n k ∧ Nonempty (Code u k) :=
  ⟨10 ^ 100, _, ⟨by norm_num, by norm_num [Param.B]⟩, place_values u u.D_eq⟩

namespace Code
variable (c : Code u k)
@[simp] theorem partialSum_zero (b) : c.partialSum 0 b = 0 := by
  simp [partialSum]

@[simp] theorem partialSum_last (b) : c.partialSum (Fin.last k) b = c.encode b := by
  simp [partialSum, c.eq]

theorem partialSum_succ (j : Fin k) (b) :
    c.partialSum j.succ b = c.partialSum j.castSucc b + (b j).val • c.τ j := by
  rw [← sub_eq_iff_eq_add', partialSum, partialSum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single j]
  · simp
  · intro i h
    have hj : i.castSucc < j.succ ↔ i.castSucc < j.castSucc := by
      have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
      change i.val < j.val+1 ↔ i.val < j.val
      omega
    simp only [hj, sub_self]

end Code
end Assembly
end Conjectures.Bsd.ShaPackC

/- Assembly/Rounds -/
namespace Conjectures.Bsd.ShaPackC

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}

def locs (m : Word u n k) (step : Step n k) : u.Box × u.Γ := (m step).1

def digits (m : Word u n k) (j : Fin n) (i : Fin k) := (m (j,i)).2

namespace Code
variable (c : Code u k) (l : Layout u (Word u n k))

abbrev Pref (u : Param) (n k : ℕ) (j : Fin (n+1)) :=
  (Step n k → u.Box × u.Γ) × (Fin j.val → u.Γ)

def pref (j : Fin (n+1)) (m : Word u n k) : Pref u n k j :=
  (locs m, fun a => c.encode (digits m (a.castLE (Nat.le_of_lt_succ j.isLt))))

def fullEquiv : Word u n k ≃ Pref u n k (Fin.last n) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).trans <|
  Equiv.prodCongr (Equiv.refl _) <|
  (Equiv.curry ..).trans (Equiv.piCongrRight fun _ => c.encode)

theorem pref_last (m : Word u n k) : c.pref (Fin.last n) m = c.fullEquiv m := rfl

def split (u : Param) (k : ℕ) (j : Fin n) :
    Pref u n k j.succ ≃ Pref u n k j.castSucc × u.Γ :=
  (Equiv.prodCongr (Equiv.refl _) <|
    (Fin.snocEquiv (fun _ : Fin (j.val+1) => u.Γ)).symm.trans (Equiv.prodComm ..)).trans
    (Equiv.prodAssoc ..).symm

theorem split_pref (j : Fin n) (m : Word u n k) :
    split u k j (c.pref j.succ m) = (c.pref j.castSucc m, c.encode (digits m j)) := rfl

theorem pref_zero_iff (m m' : Word u n k) :
    c.pref 0 m = c.pref 0 m' ↔ locs m = locs m' :=
  ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (show (_ : Fin 0 → _) = _
    from funext fun i => Fin.elim0 i)⟩

def r (j : Fin (n+1)) := c.pref j ∘ l.mark

theorem dep_r (j) : DependsOn (c.r l j) l.mark.bits := l.mark.dep.map (c.pref j)

theorem balanced_r (j) : Balanced (c.r l j) := by
  induction j using Fin.reverseInduction with
  | last => exact l.mark.balanced.equiv c.fullEquiv
  | cast j ih => exact (ih.equiv (split u k j)).fst

def tRead (j) (w : TapeBits) := (c.r l j w, l.y w)

theorem balanced_t (j) : Balanced (c.tRead l j) :=
  (c.balanced_r l j).prod l.y.balanced (c.dep_r l j) l.y.dep
    (Finset.disjoint_coe.mpr l.disj.symm)

def minus (j : Fin n) (i : Fin (k+1)) (w : TapeBits) :=
  l.y w - c.partialSum i (digits (l.mark w) j)

def midRead (j : Fin n) (i) (w : TapeBits) := (c.r l j.castSucc w, c.minus l j i w)

theorem mid_zero (j) : c.midRead l j 0 = c.tRead l j.castSucc := by
  funext w
  simp [midRead, minus, tRead]

theorem balanced_mid (j i) : Balanced (c.midRead l j i) := by
  let g := l.shift (fun m => c.partialSum i (digits m j))
  have e : c.midRead l j i = fun w => c.tRead l j.castSucc (g w) := by
    funext w
    simp [midRead, minus, tRead, g, r]
  rw [e]
  exact (c.balanced_t l _).gate g

theorem balanced_minus (j i) : Balanced (c.minus l j i) :=
  (c.balanced_mid l j i).snd

private def redistribute (u : Param) (k : ℕ) (j : Fin n) :
    (Pref u n k j.succ × u.Γ) ≃ (Pref u n k j.castSucc × u.Γ) × u.Γ :=
  (Equiv.prodCongr (split u k j) (Equiv.refl _)).trans {
    toFun := fun ((p,b),y) => ((p,y-b),y)
    invFun := fun ((p,z),y) => ((p,y-z),y)
    left_inv := by simp [Function.LeftInverse]
    right_inv := by simp [Function.RightInverse, Function.LeftInverse]
  }

theorem renewal (j : Fin n) :
    ∃ e : (Pref u n k j.succ × u.Γ) ≃ (Pref u n k j.castSucc × u.Γ) × u.Γ,
    ∀ w, e (c.tRead l j.succ w) = (c.midRead l j (Fin.last k) w, l.y w) := by
  refine ⟨redistribute u k j, fun w => ?_⟩
  rw [midRead, minus, partialSum_last]
  rfl

theorem fixed_r (j i b g) (hg : g ∈ moves l c.τ (j,i) b) (w) :
    c.r l j.castSucc (g w) = c.r l j.castSucc w := by
  obtain ⟨f,rfl⟩ := hg
  simp [r]

theorem step_mid (j i b g) (hg : g ∈ moves l c.τ (j,i) b) (x y) :
    c.midRead l j (side i b) x = c.midRead l j (side i b) y ↔
      c.midRead l j i.castSucc (g x) = c.midRead l j i.castSucc (g y) := by
  simp_rw [midRead, c.fixed_r l j i b g hg, Prod.mk.injEq]
  apply and_congr_right
  intro h
  have e : locs (l.mark x) = locs (l.mark y) := congrArg Prod.fst h
  obtain ⟨f, rfl⟩ := hg

  have shift (w) :
      c.minus l j i.castSucc (l.shift (offset c.τ (j,i) b f) w) =
        c.minus l j (side i b) w - f (locs (l.mark w) (j,i)).1 := by
    cases b <;>
      simp [minus, offset, locs, partialSum_succ, digits] <;> abel
  rw [shift, shift, e, sub_left_inj]

end Code
end Assembly
end Conjectures.Bsd.ShaPackC

/- Assembly/Batch -/
namespace Conjectures.Bsd.ShaPackC

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}

structure Batch (u : Param) (n k : ℕ) where
  packet : Step n k → Packet u
  disj : Pairwise (fun i j => Disjoint (packet i).bits (packet j).bits)
  l : Layout u (Word u n k)
  mark (x) : l.mark x = fun i => (packet i).full x

lemma Batch.exists_batch (u : Param) (n k : ℕ) : Nonempty (Batch u n k) := by
  obtain ⟨p,h,-⟩ := Packet.exists_family u (Step n k) infinite_univ
  let r : Reg (Word u n k) := Reg.pi (fun i => (p i).full) h
  have : ∃ a : ℕ, Nat.card u.Γ = 2 ^ a := by
    rw [u.card_Γ, u.D_dyadic, ← pow_mul]; exact ⟨_,rfl⟩
  obtain ⟨y,d⟩ := Reg.exists_disjoint this.choose_spec r.bits
  exact ⟨p, h, ⟨y,r,d⟩, fun _ => rfl⟩

namespace Batch
variable (b : Batch u n k)

abbrev bits (i : Step n k) : Set ℕ := (b.packet i).bits

lemma disjoint : Pairwise (fun i j => Disjoint (b.bits i) (b.bits j)) :=
  fun _ _ h => Finset.disjoint_coe.mpr (b.disj h)

lemma tag_eq (q e) :
    tags q e ∘ b.l.mark = fun x i => (b.packet i).tag q e x := by
  funext x i
  rw [Function.comp_apply, b.mark]
  rfl

lemma balanced (q e) : Balanced (tags q e ∘ b.l.mark) := by
  rw [b.tag_eq]
  exact Balanced.pi (fun _ => Packet.balanced_tag ..) (fun _ => Packet.tag_dep ..) b.disjoint

lemma locs_eq (x) : locs (b.l.mark x) = fun i => (b.packet i).m x := by
  rw [b.mark]; rfl

lemma m_dep (i) : DependsOn (b.packet i).m (b.bits i) :=
  fun _ _ h => (b.packet i).m.dep (fun _ hj => h _ ((b.packet i).m_subset hj))

lemma m_bal : Balanced (fun x i => (b.packet i).m x) :=
  Balanced.pi (fun _ => Reg.balanced _) b.m_dep b.disjoint

lemma full_bal : Balanced (fun x i => (b.packet i).full x) :=
  Balanced.pi (fun _ => Reg.balanced _) (fun _ => Reg.dep _) b.disjoint

end Batch
end Assembly
end Conjectures.Bsd.ShaPackC

/- Assembly/Joint -/
namespace Conjectures.Bsd.ShaPackA

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops
open Set hiding pair_comm
namespace TensorModel

variable {ι : Type} (I : ι → Set ℕ)

private def mask (J : Finset ι) : Set ℕ := ⋃ i ∈ J, I i

variable (hd : Pairwise (fun i j => Disjoint (I i) (I j)))

include hd in
private lemma disj {J : Finset ι} {i} (hi : i ∉ J) : Disjoint (I i) (mask I J) := by
  simp only [mask, disjoint_iUnion_right]
  exact fun _ hj => hd (ne_of_mem_of_not_mem hj hi).symm

section
variable {A : ι → Type} (r : ∀ i, TapeBits → A i)

private def joint (J : Finset ι) (x : TapeBits) (i : J) := r i x

private structure LocalFamily : Prop where
  bal : ∀ i, Balanced (r i)
  dep : ∀ i, DependsOn (r i) (I i)

namespace LocalFamily
variable {I r}

private lemma js (h : LocalFamily I r) (J) :
    DependsOn (joint r J) (mask I J) :=
  fun _ _ a => funext fun i => h.dep i (fun _ hk =>
    a _ (mem_iUnion₂.mpr ⟨i,i.prop,hk⟩))

include hd

private lemma jb (h : LocalFamily I r) (J) : Balanced (joint r J) :=
  Balanced.pi (fun i => h.bal i.val) (fun i => h.dep i.val)
    (fun _ _ ne => hd (fun e => ne (Subtype.ext e)))

variable {L : Type 1} [RankLat L] (m : Meter (F L))

private lemma add [DecidableEq ι] (h : LocalFamily I r)
    {i} {J : Finset ι} (hi : i ∉ J) :
    m.read (joint r (insert i J)) = cadd (m.read (r i)) (m.read (joint r J)) := by
  have both := (h.bal i).prod (h.jb hd J) (h.dep i) (h.js _) (disj I hd hi)
  rw [← m.read_prod both]
  apply m.read_congr (h.jb hd _) both
  intro x y
  simp only [funext_iff, Subtype.forall, joint, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · intro e
    exact ⟨e _ (.inl rfl), fun _ hj => e _ (.inr hj)⟩
  · rintro ⟨a,b⟩ j (rfl|hj)
    · exact a
    · exact b _ hj

private lemma all [Fintype ι] (h : LocalFamily I r) :
    m.read (fun x i => r i x) = m.read (joint r Finset.univ) := by
  apply m.read_congr (Balanced.pi h.bal h.dep hd) (h.jb hd _)
  intro x y
  simp [funext_iff, joint, Subtype.forall]

end LocalFamily
end

variable {V B : Type} [Fintype V] {w : V → ℝ} {s : Site w B}
  (T : TensorModel s)

include hd

theorem pair_phi_joint [Fintype ι] {A C : ι → Type}
    (r : V → ∀ i, TapeBits → A i) (q : ∀ i, TapeBits → C i)
    (rb : ∀ v i, Balanced (r v i)) (rd : ∀ v i, DependsOn (r v i) (I i))
    (qb : ∀ i, Balanced (q i)) (qd : ∀ i, DependsOn (q i) (I i)) :
    pair (T.phi (fun v => s.meter.read (fun x i => r v i x)))
        (s.meter.read (fun x i => q i x)) =
      ∑ i, pair (T.phi (fun v => s.meter.read (r v i))) (s.meter.read (q i)) := by
  classical
  have hr (v) : LocalFamily I (r v) := ⟨rb v, rd v⟩
  have hq : LocalFamily I q := ⟨qb,qd⟩
  simp_rw [fun v => (hr v).all hd s.meter, hq.all hd s.meter]
  generalize (Finset.univ : Finset ι) = J
  induction J using Finset.induction_on with
  | empty => rw [s.meter.read_subsingleton (joint q ∅), pair_zero_right, Finset.sum_empty]
  | @insert i J hi ih =>
    simp_rw [fun v => (hr v).add hd s.meter hi, hq.add hd s.meter hi]

    have h := disj I hd hi
    have f v := s.meter.ch_read (rb v i) (rd v i)
    have g v := s.meter.ch_read ((hr v).jb hd J) ((hr v).js _)
    have a := T.ch_on (s.meter.ch_read (qb i) (qd i))
    have b := T.ch_on (s.meter.ch_read (hq.jb hd J) (hq.js _))
    rw [T.phi_add h f g, T.block.pair_rect h (T.phi_on f) (T.phi_on g) a b, ih, Finset.sum_insert hi]
    simp

end TensorModel
end Conjectures.Bsd.ShaPackA

/- Assembly/MeterAux -/
namespace Conjectures.Bsd.ShaPackC

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}
variable {V B : Type} [Fintype V] {w : V → ℝ}

variable (s : Site w B)

theorem ch_signal {M} (l : Layout u M) : s.meter.Ch l.y.bits (signal s l) :=
  (s.meter.ch_read l.y.balanced l.y.dep).dil _

theorem len_signal {M} (l : Layout u M) : len (signal s l) = 0 := by
  simp [signal, len_dil (by positivity : 0 ≤ (√u.g)⁻¹)]

theorem unit_read {r : TapeBits → u.Γ} (hr : Balanced r) :
    size (dil (√u.g)⁻¹ (s.meter.read r)) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [size_dil (by positivity), mul_pow, s.meter.size_read_sq hr, s.normalized, one_mul,
    inv_pow, Real.sq_sqrt u.g_pos.le, ← Param.g, inv_mul_cancel₀ u.g_pos.ne', one_pow]

theorem size_signal {M} (l : Layout u M) : size (signal s l) = 1 :=
  unit_read s l.y.balanced

theorem law_unit_chamber {I x} (hx : s.meter.Ch I x) (h : size x = 1) :
    displ 0 x = ProbabilityTheory.gaussianReal 0 1 := by
  obtain ⟨z,-,rfl⟩ := hx
  have v := s.meter.size_eval_sq z
  rw [s.normalized, one_mul, h, one_pow] at v
  rw [s.meter.law_eval, s.normalized, ← v]
  simp

theorem dist_trim_le (a : s.X) {x I} (hx : s.meter.Ch I x) (h : size x = 1) :
    dist (cadd a x) (trim a (cadd a x)) ≤ tail := by
  have hcut : -cutoff ≤ cutoff := by linarith [cutoff_pos]
  let y := clip x (-cutoff) cutoff
  have test : cadd a y ∈ Icc (shift a (-cutoff)) (shift a cutoff) := by
    have hc := inCap_clip x hcut
    rw [← cadd_anchor, ← cadd_anchor]
    exact ⟨cadd_mono le_rfl hc.1, cadd_mono le_rfl hc.2⟩
  apply ((projects_Icc (cadd a x) (monotone_shift a hcut)).dist_le test).trans
  apply (dist_cadd_le ..).trans
  rw [dist_self, zero_add]
  apply (sq_le_sq₀ dist_nonneg tail_pos.le).mp
  exact (gaussian_clip (law_unit_chamber s hx h) cutoff_pos).trans (by norm_num [cutoff,tail])

end Assembly
end Conjectures.Bsd.ShaPackC

/- Assembly/Geometry -/
namespace Conjectures.Bsd.ShaPackC

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}
variable {V B : Type} [Fintype V] {w : V → ℝ}

variable (s : Site w B)
variable {q : V → Fin u.d → u.Γ} {l : Layout u (Word u n k)} {e : Fin u.d → ℤ}
variable (hb : ∀ v, Balanced (tags (q v) e ∘ l.mark))
include hb

lemma ch_testR (v) : s.meter.Ch l.mark.bits (testR s q l e v) :=
  (s.meter.ch_read (hb v) (l.mark.dep.map _)).dil _

lemma shift_testR (f : Word u n k → u.Γ) (v) :
    s.meter.act (l.shift f) (testR s q l e v) = testR s q l e v := by
  unfold testR
  rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read _ (hb v) (hb v) (by simp)]

lemma invariant_leaf (τ a) :
    Invariant s.meter (moves l τ) (Conjectures.Bsd.ShaPackB.Ops.Site.leaf s (testR s q l e) a) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [Site.leaf, Meter.act, gateAct_dil, ← Meter.act, ← s.law.act]
  refine congrArg (fun Q => dil _ (s.price Q)) (funext fun v => ?_)
  rw [Meter.act, gateAct_dil, ← Meter.act, shift_testR s hb]

variable {s} (T : TensorModel s)

include T in
lemma orthogonal_testR (v) :
    pair (testR s q l e v) (signal s l) = 0 := by
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    (T.ch_on (ch_testR s hb v)) (T.ch_on (ch_signal ..)), len_signal, mul_zero]

include T in
lemma orthogonal_leaf (a) :
    pair (Conjectures.Bsd.ShaPackB.Ops.Site.leaf s (testR s q l e) a) (signal s l) = 0 := by
  have h : T.block.On l.mark.bits (Conjectures.Bsd.ShaPackB.Ops.Site.leaf s (testR s q l e) a) :=
    (T.price_on (fun v => (ch_testR s hb v).dil _)).dil _
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    h (T.ch_on (ch_signal ..)), len_signal, mul_zero]

lemma invariant_phi (τ) :
    Invariant s.meter (moves l τ) (T.phi (testR s q l e)) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [← T.law.act]
  simp_rw [shift_testR s hb]

end Assembly
end Conjectures.Bsd.ShaPackC

/- Assembly/Schedule -/
namespace Conjectures.Bsd.ShaPackC

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}
variable {V B : Type} [Fintype V] {w : V → ℝ}

namespace Code
variable (c : Code u k) (s : Site w B) (l : Layout u (Word u n k))

def endpoint (j : Fin (n+1)) : s.X :=
  dil (√u.g)⁻¹ (s.meter.read (c.tRead l j))

def moving (j : Fin n) (i : Fin (k+1)) : s.X :=
  dil (√u.g)⁻¹ (s.meter.read (c.midRead l j i))

def base (j : Fin (n+1)) : s.X :=
  dil (√u.g)⁻¹ (s.meter.read (c.r l j))

lemma endpoint_add (j) :
    c.endpoint s l j = cadd (c.base s l j) (signal s l) := by
  unfold endpoint base signal
  rw [← dil_cadd]
  exact congrArg _ (s.meter.read_prod (c.balanced_t l j))

lemma moving_tail (j i) :
    dist (c.moving s l j i) (trim (c.base s l j.castSucc) (c.moving s l j i)) ≤ tail := by
  have joint : s.meter.read (c.midRead l j i) =
      cadd (s.meter.read (c.r l j.castSucc)) (s.meter.read (c.minus l j i)) :=
    s.meter.read_prod (c.balanced_mid l j i)
  unfold moving base
  rw [joint, dil_cadd]
  exact dist_trim_le s _
    ((s.meter.ch_read (c.balanced_minus l j i) (dependsOn_univ _)).dil _)
    (unit_read s (c.balanced_minus l j i))

lemma span : dist (c.endpoint s l (Fin.last n)) (c.endpoint s l 0) = √n := by
  have refines (x y) (h : c.tRead l (Fin.last n) x = c.tRead l (Fin.last n) y) :
      c.tRead l 0 x = c.tRead l 0 y := by
    simp only [tRead, r, Function.comp_apply, pref_last, Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h ⊢
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩
  have card :
      (Nat.card (Pref u n k (Fin.last n) × u.Γ) : ℝ) =
        (Nat.card (Pref u n k 0 × u.Γ) : ℝ) * (Nat.card u.Γ : ℝ)^n := by
    unfold Pref
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Fin.val_last, Fin.val_zero,
      pow_zero, mul_one, Nat.cast_mul, Nat.cast_pow]
    ring
  have h₁ : (Nat.card (Pref u n k 0 × u.Γ) : ℝ) ≠ 0 := by
    exact_mod_cast (c.balanced_t l 0).card_pos.ne'
  have h₂ : (Nat.card u.Γ : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold endpoint
  rw [dist_dil (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, s.meter.dist_read_sq (c.balanced_t l _) (c.balanced_t l _) refines,
    card, Real.log_mul h₁ (pow_ne_zero _ h₂), Real.log_pow, add_sub_cancel_left, s.normalized,
    inv_pow, Real.sq_sqrt u.g_pos.le, ← Param.g, Real.sq_sqrt (by positivity)]
  rw [one_mul, mul_left_comm, inv_mul_cancel₀ u.g_pos.ne', mul_one]

lemma reset (j) :
    cadd (c.moving s l j (Fin.last k)) (signal s l) = c.endpoint s l j.succ := by
  obtain ⟨e,he⟩ := c.renewal l j
  have joint := (c.balanced_t l j.succ).equiv e
  simp_rw [he] at joint
  have read := s.meter.read_equiv (c.balanced_t l j.succ) e
  simp_rw [he] at read
  rw [s.meter.read_prod joint] at read
  unfold moving signal endpoint
  rw [← dil_cadd, read]

def schedule : Schedule s.meter (moves l c.τ) (signal s l) where
  T := c.endpoint s l
  D := c.moving s l
  A j := c.base s l j.castSucc
  ch_S := (ch_signal s l).mono (subset_univ _)
  ch_D j i := (s.meter.ch_read (c.balanced_mid l j i) (dependsOn_univ _)).dil _
  start j := by rw [moving, mid_zero, endpoint]
  renew := c.reset s l
  span := (c.span s l).le
  tail_le := c.moving_tail s l
  exists_move _ _ _ := range_nonempty _
  step_D j i b g hg := by
    unfold moving
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g (c.balanced_mid l _ _) (c.balanced_mid l _ _)
      (c.step_mid l j i b g hg)]
  step_A j i b g hg := by
    unfold base
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g (c.balanced_r l _)
      (c.balanced_r l j.castSucc) (by simp [c.fixed_r l j i b g hg])]

end Code
end Assembly
end Conjectures.Bsd.ShaPackC

/- Assembly/Identity -/
namespace Conjectures.Bsd.ShaPackC

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}
variable {V B : Type} [Fintype V] {w : V → ℝ}

namespace Code
variable {s : Site w B} (c : Code u k) (T : TensorModel s)
  (q : V → Fin u.d → u.Γ) (e : Fin u.d → ℤ)

lemma endpoint_pair (l : Layout u (Word u n k))
    (hb : ∀ v, Balanced (tags (q v) e ∘ l.mark)) (j) :
    pair (T.phi (testR s q l e)) (c.endpoint s l j) =
      (multiplier u * (√u.g)⁻¹) *
        pair (T.phi (fun v => s.meter.read (tags (q v) e ∘ l.mark)))
          (s.meter.read (c.r l j)) := by
  have hD := Finset.disjoint_coe.mpr l.disj.symm
  have hA : T.block.On l.mark.bits (c.base s l j) :=
    T.ch_on ((s.meter.ch_read (c.balanced_r l j) (c.dep_r l j)).dil _)

  have split := T.block.pair_rect hD (T.phi_on (ch_testR s hb)) (T.block.on_zero _)
    hA (T.ch_on (ch_signal ..))
  rw [len_signal, len_zero, pair_zero_left, cadd_zero, mul_zero, zero_mul, add_zero, add_zero, add_zero] at split
  rw [endpoint_add, split]
  unfold testR base
  have pos : 0 ≤ multiplier u := by
    with_reducible exact (multiplier_pos u).le
  rw [T.dilate, pair_dil_left pos, pair_dil_right (by positivity),
    mul_assoc]

variable (b : Batch u n k)

lemma start_read :
    s.meter.read (c.r b.l 0) = s.meter.read (fun x i => (b.packet i).m x) :=
  s.meter.read_congr (c.balanced_r _ _) b.m_bal fun x y => by
    simp [r, pref_zero_iff, b.locs_eq]

lemma stop_read :
    s.meter.read (c.r b.l (Fin.last n)) = s.meter.read (fun x i => (b.packet i).full x) :=
  s.meter.read_congr (c.balanced_r _ _) b.full_bal fun x y => by
    simp [r, pref_last, b.mark]

theorem identity (p : Packet u) :
    pair (T.phi (testR s q b.l e)) (c.endpoint s b.l (Fin.last n)) -
      pair (T.phi (testR s q b.l e)) (c.endpoint s b.l 0) =
    (multiplier u * (√u.g)⁻¹) * (n * k * T.digit q p e) := by
  have ep := c.endpoint_pair T q e b.l (fun _ => b.balanced ..)
  rw [ep, ep, ← mul_sub, stop_read, start_read]
  congr 1
  simp_rw [b.tag_eq]
  rw [T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _ => Packet.balanced_tag ..)
        (fun _ _ => Packet.tag_dep ..) (fun _ => Reg.balanced _) (fun _ => Reg.dep _),
    T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _ => Packet.balanced_tag ..)
        (fun _ _ => Packet.tag_dep ..) (fun _ => Reg.balanced _) b.m_dep,
    ← Finset.sum_sub_distrib]
  change ∑ i, T.digit q (b.packet i) e = _
  simp_rw [fun i => EdgeCollision.digit_eq T q (b.packet i) p e]
  simp [Step]

end Code
end Assembly
end Conjectures.Bsd.ShaPackC

/- Assembly/Detection -/
namespace Conjectures.Bsd.ShaPackC

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}
variable {V B : Type} [Fintype V] {w : V → ℝ}

namespace Code
variable {s : Site w B} (c : Code u k) (T : TensorModel s)
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem gain_bound (approx : Conjectures.Bsd.ShaPackB.TensorModel.Approx T bill)
    (ready : Ready s q bill) (b : Batch u n k) (dim : Dimensions n k)
    {e} (he : IsEdge e) :
    1e64 ≤ (c.schedule s b.l).gain (T.phi (testR s q b.l e)) := by
  obtain ⟨tree,close,many⟩ := approx (testR s q b.l e) 1 one_pos
  have hb := fun v => b.balanced (q v) e
  have sw := (c.schedule s b.l).switching _ _
    (invariant_leaf s hb c.τ) (orthogonal_leaf hb T) (invariant_phi hb T c.τ)
    tree close many (show 0 < target by norm_num [target]) (ready _ _ dim _ _ _ he hb)
  have sqrt_n : √(n : ℝ) = 1e50 :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by rw [dim.blocks]; norm_num)
  rw [sqrt_n, dim.blocks, dim.digits, target, tail] at sw
  linarith only [sw]

end Code

variable {s : Site w B} {T : TensorModel s}
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem detection (approx : Conjectures.Bsd.ShaPackB.TensorModel.Approx T bill) (ready : Ready s q bill)
    (p : Packet u) {e} (he : IsEdge e) :
    1 / (1e50 * u.P) ≤ T.digit q p e := by
  obtain ⟨n,k,dim,⟨c⟩⟩ := exists_dimensions_code u
  obtain ⟨b⟩ := Batch.exists_batch u n k
  have g := c.gain_bound T approx ready b dim he
  have low : 1e64 ≤ (multiplier u * (√u.g)⁻¹ * (n * k)) * T.digit q p e := by
    rw [mul_assoc, ← c.identity T q e b p]
    exact g
  rw [multiplier, dim.blocks, dim.digits] at low
  rw [u.g_eq, Param.L] at low
  with_reducible exact extract_gain u.P_pos u.h_pos low

lemma packet_gap (u : Param) : 1 / u.P ^ 4 < 1 / (1e50 * u.P) := by
  with_reducible exact strict_gap u.P_large

lemma digit_clash {x y z : ℝ} (h : y < x) (hl : x ≤ z) (hu : |z| ≤ y) : False :=
  h.not_ge (hl.trans ((le_abs_self _).trans hu))

theorem contradiction (approx : Conjectures.Bsd.ShaPackB.TensorModel.Approx T bill) (ready : Ready s q bill) : False := by
  let p := Classical.ofNonempty (α := Packet u)
  with_reducible
    exact (EdgeCollision.collision T q p).elim fun e h =>
      digit_clash (packet_gap u) (detection approx ready p h.1) h.2

end Assembly
end Conjectures.Bsd.ShaPackC

end

theorem Conjectures.Bsd.ClosureShaAssemblyDetection : (Conjectures.Bsd.ShaPackC.Assembly.Detection) := by
  constructor
  · intro _ _ V B _ w s T u bill q ha hr p e he
    exact Conjectures.Bsd.ShaPackC.Assembly.detection ha hr p he
  · intro _ _ V B _ w s T u bill q ha hr
    exact Conjectures.Bsd.ShaPackC.Assembly.contradiction ha hr
