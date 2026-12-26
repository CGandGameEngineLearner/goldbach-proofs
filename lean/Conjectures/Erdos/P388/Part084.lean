import Conjectures.Erdos.P388.Part009
import Conjectures.Erdos.P388.Part076
import Conjectures.Erdos.P388.Part077
import Conjectures.Erdos.P388.Part079
import Conjectures.Erdos.P388.Part083

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.ElimSeparation
section FileElimSeparation
section
namespace Consecutive.Elim.Direction
open Real Filter Consecutive.Detect

variable {A k l x y : ℕ} {c : ℝ}

def Separation (A : ℕ) (c : ℝ) (x y : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a ≤ A → b ≤ A →
    c * max (x:ℝ) (y:ℝ) ≤ |(a:ℝ) * x - (b:ℝ)*y|

lemma finite_separation {ι : Type*} {f : Filter ι} {x y : ι → ℕ}
    (s : Finset (ℕ × ℕ))
    (hs : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in f,
      c * max (x t:ℝ) (y t:ℝ) ≤ |(i.1:ℝ) * x t - (i.2:ℝ)*y t|) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ t in f, ∀ i ∈ s,
      c * max (x t:ℝ) (y t:ℝ) ≤ |(i.1:ℝ) * x t - (i.2:ℝ)*y t| := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,Eventually.of_forall fun _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,he⟩ := hs i (by simp)
    obtain ⟨v,hv,hv1,hv'⟩ := ih (fun j hj => hs j (by simp [hj]))
    refine ⟨min u v,lt_min hu hv,(min_le_right _ _).trans hv1,?_⟩
    filter_upwards [he,hv'] with t ht ht'
    intro j hj
    have hnn : 0 ≤ max (x t:ℝ) (y t:ℝ) := (Nat.cast_nonneg _).trans (le_max_left _ _)
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn).trans ht
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hnn).trans (ht' j hj)

theorem eventual_separation {ι : Type*} {f : Filter ι} {x y : ι → ℕ} (A : ℕ)
    (h : ∀ a b : ℕ, 0 < a → 0 < b → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in f,
      c * max (x i:ℝ) (y i:ℝ) ≤ |(a:ℝ) * x i - (b:ℝ)*y i|) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in f, Separation A c (x i) (y i) := by
  let s := Finset.Icc 1 A ×ˢ Finset.Icc 1 A
  obtain ⟨c,hc,hc1,h'⟩ := finite_separation (x:=x) (y:=y) (f:=f) s
    (fun j hj => h j.1 j.2 (Finset.mem_Icc.mp (Finset.mem_product.mp hj).1).1
      (Finset.mem_Icc.mp (Finset.mem_product.mp hj).2).1)
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [h'] with i hi
  intro a b ha hb hA hB
  exact hi (a,b) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha,hA⟩,
    Finset.mem_Icc.mpr ⟨hb,hB⟩⟩)

def point (x y : ℕ) (i : Bool) : ℤ := if i then y else x

@[simp] lemma value_point (x y : ℕ) (ν : Direction A k l) :
    directionValue (point x y) ν = ν.val.1 * x + ν.val.2 * y := by simp [point,directionValue]

noncomputable def scale (ν : Direction A k l) (x y : ℕ) : ℝ :=
  if ν.val.1 = 0 then y else if ν.val.2 = 0 then x else max (x:ℝ) (y:ℝ)

lemma min_le_scale (ν : Direction A k l) (x y : ℕ) :
    min (x:ℝ) (y:ℝ) ≤ ν.scale x y := by
  unfold scale
  split
  · exact min_le_right _ _
  · split
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (le_max_left _ _)

lemma scale_pos (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y) : 0 < ν.scale x y :=
  (lt_min (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)).trans_le (min_le_scale _ _ _)

lemma value_upper (ν : Direction A k l) (x y : ℕ) :
    |(directionValue (point x y) ν : ℝ)| ≤ (2*A+1)*ν.scale x y := by
  have ha : |(ν.val.1:ℝ)| ≤ (A:ℝ) := by
    simpa using (Nat.cast_le (α:=ℝ)).mpr ν.property.1
  have hb : |(ν.val.2:ℝ)| ≤ (A:ℝ) := by
    simpa using (Nat.cast_le (α:=ℝ)).mpr ν.property.2.1
  rw [value_point, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  have px : (0:ℝ) ≤ x := by positivity
  have py : (0:ℝ) ≤ y := by positivity
  have pA : (0:ℝ) ≤ A := by positivity
  unfold scale
  split
  · next h =>
    rw [h,Int.cast_zero,abs_zero,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) py
  · split
    · next h =>
      rw [h,Int.cast_zero,abs_zero,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_right (by linarith) px
    · have h1 := mul_le_mul ha (le_max_left (x:ℝ) (y:ℝ)) px pA
      have h2 := mul_le_mul hb (le_max_right (x:ℝ) (y:ℝ)) py pA
      linarith [le_max_left (x:ℝ) (y:ℝ)]

lemma value_lower (ν : Direction A k l) (hc : c ≤ 1) (h : Separation A c x y) :
    c*ν.scale x y ≤ |(directionValue (point x y) ν : ℝ)| := by
  rw [value_point, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  have hsign := ν.property.2.2.2.1
  have px : (0:ℝ) ≤ x := by positivity
  have py : (0:ℝ) ≤ y := by positivity
  unfold scale
  by_cases ha : ν.val.1 = 0
  · have hb : ν.val.2 = 1 := by omega
    simpa [ha,hb] using mul_le_mul_of_nonneg_right hc py
  rw [ite_eq_right ha]
  have hpa : (1:ℝ) ≤ (ν.val.1:ℝ) := by exact_mod_cast (show 1 ≤ ν.val.1 by omega)
  have hx := le_mul_of_one_le_left px hpa
  by_cases hb : ν.val.2 = 0
  · rw [ite_eq_left hb,hb,Int.cast_zero,zero_mul,add_zero]
    exact (mul_le_mul_of_nonneg_right (hc.trans hpa) px).trans (le_abs_self _)
  rw [ite_eq_right hb]
  rcases lt_or_gt_of_ne hb with hneg|hpos
  · have eh := h ν.val.1.natAbs ν.val.2.natAbs (by omega) (by omega)
      ν.property.1 ν.property.2.1
    have ea : (ν.val.1.natAbs:ℝ) = (ν.val.1:ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (show (ν.val.1.natAbs:ℤ) = ν.val.1 by omega)
    have eb : (ν.val.2.natAbs:ℝ) = -(ν.val.2:ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (show (ν.val.2.natAbs:ℤ) = -ν.val.2 by omega)
    rw [ea,eb,neg_mul,sub_neg_eq_add] at eh
    exact eh
  · have hpb : (1:ℝ) ≤ (ν.val.2:ℝ) := by exact_mod_cast (show 1 ≤ ν.val.2 by omega)
    have hy := le_mul_of_one_le_left py hpb
    have hle := mul_le_mul_of_nonneg_right hc (px.trans (le_max_left _ (y:ℝ)))
    rw [one_mul] at hle
    apply hle.trans
    apply le_trans _ (le_abs_self _)
    exact max_le (by linarith) (by linarith)

lemma value_ne_zero (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hc1 : c ≤ 1) (h : Separation A c x y) :
    directionValue (point x y) ν ≠ 0 :=
  Int.cast_ne_zero.mp (abs_pos.mp ((mul_pos hc (scale_pos ν hx hy)).trans_le (value_lower ν hc1 h)))

end Consecutive.Elim.Direction
end
end FileElimSeparation

-- Runs.ElimLog
section FileElimLog
section
namespace Consecutive.Elim.Direction
open Real Filter Consecutive.Detect

variable {A k l x y : ℕ} {c M : ℝ}

noncomputable def logError (A : ℕ) (c : ℝ) : ℝ := max (-log c) (log (2*A+1))

lemma logError_nonneg (A : ℕ) (c : ℝ) : 0 ≤ logError A c := by
  apply le_max_of_le_right
  exact log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) A; linarith)

lemma log_scale (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y) (hM : 0 < M) :
    log (ν.scale x y) = ν.cost (log x/M) (log y/M) * M := by
  unfold scale cost
  split
  · rw [div_mul_cancel₀ _ hM.ne']
  · split
    · rw [div_mul_cancel₀ _ hM.ne']
    · rw [max_mul_of_nonneg _ _ hM.le, div_mul_cancel₀ _ hM.ne',div_mul_cancel₀ _ hM.ne']
      rcases le_total x y with h|h
      · rw [max_eq_right (Nat.cast_le.mpr h),
          max_eq_right (log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr h))]
      · rw [max_eq_left (Nat.cast_le.mpr h),
          max_eq_left (log_le_log (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr h))]

theorem log_error (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y) (hM : 0 < M)
    (hc : 0 < c) (hc1 : c ≤ 1) (h : Separation A c x y) :
    |log (directionValue (point x y) ν) - ν.cost (log x/M) (log y/M) * M| ≤ logError A c := by
  have hs := scale_pos ν hx hy
  have hp := mul_pos hc hs
  have hbot := value_lower ν hc1 h
  have htop := value_upper ν x y
  have hb := log_le_log hp hbot
  have ht := log_le_log (hp.trans_le hbot) htop
  rw [log_mul hc.ne' hs.ne', log_abs] at hb
  rw [log_mul (by positivity) hs.ne', log_abs] at ht
  rw [← log_scale ν hx hy hM,abs_le]
  exact ⟨by unfold logError; linarith only [hb,le_max_left (-log c) (log (2*A+1))],
    by unfold logError; linarith only [ht,le_max_right (-log c) (log (2*A+1))]⟩

end Consecutive.Elim.Direction
end
end FileElimLog

-- Runs.ElimRadius
section FileElimRadius
section
namespace Consecutive.Elim.Direction
open Real Consecutive.Detect

variable {A k l hx hy H U x y : ℕ} {c : ℝ}

def radius (ν : Direction A k l) (hx hy : ℕ) : ℕ :=
  ν.val.1.natAbs * hx + ν.val.2.natAbs * hy

lemma value_displacement (ν : Direction A k l) (u : Bool → ℤ)
    (hx' : |u false| ≤ hx) (hy' : |u true| ≤ hy) :
    |directionValue u ν| ≤ ν.radius hx hy := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,radius,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  simp only [Int.natCast_natAbs]
  exact add_le_add (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))

lemma coeff_length_X (ν : Direction A k l) :
    ν.val.1.natAbs * k ≤ A*A*ν.length := by
  have ha := ν.property.1
  have h := ν.property.2.2.2.2
  by_cases h0 : ν.val.1 = 0
  · simp [h0]
  have hA : 1 ≤ A := by omega
  rw [mul_assoc]
  apply Nat.mul_le_mul ha
  unfold length
  rw [ite_eq_right h0]
  split
  · exact Nat.le_mul_of_pos_left _ hA
  · omega

lemma coeff_length_Y (ν : Direction A k l) :
    ν.val.2.natAbs * l ≤ A*A*ν.length := by
  have ha := ν.property.2.1
  have h := ν.property.2.2.2.2
  by_cases h0 : ν.val.2 = 0
  · simp [h0]
  have hA : 1 ≤ A := by omega
  rw [mul_assoc]
  apply Nat.mul_le_mul ha
  unfold length
  rw [ite_eq_right h0]
  split
  · exact Nat.le_mul_of_pos_left _ hA
  · omega

lemma radius_bound (ν : Direction A k l) (hx' : H*hx ≤ k) (hy' : H*hy ≤ l) :
    H * ν.radius hx hy ≤ 2*A*A*ν.length := by
  rw [radius,mul_add,mul_left_comm H,mul_left_comm H]
  apply (Nat.add_le_add ((Nat.mul_le_mul_left _ hx').trans ν.coeff_length_X)
    ((Nat.mul_le_mul_left _ hy').trans ν.coeff_length_Y)).trans
  exact le_of_eq (by ring)

lemma radius_small (ν : Direction A k l) (hH : 0 < H) (hU : 4*A*A ≤ H*U)
    (hx' : H*hx ≤ k) (hy' : H*hy ≤ l) :
    2*ν.radius hx hy ≤ U*ν.length := by
  apply Nat.le_of_mul_le_mul_left _ hH
  rw [mul_left_comm H, ← mul_assoc H U]
  apply (Nat.mul_le_mul_left 2 (ν.radius_bound hx' hy')).trans
  apply le_trans _ (Nat.mul_le_mul_right ν.length hU)
  exact le_of_eq (by ring)

lemma length_le_max (ν : Direction A k l) : ν.length ≤ max k l := by
  unfold length
  split_ifs <;> omega

lemma value_large (ν : Direction A k l)
    (hr : 2*ν.radius hx hy ≤ U*ν.length)
    (hc : 0 < c) (hc1 : c ≤ 1) (hsep : Separation A c x y)
    (hbig : 4*(U:ℝ)*(max k l:ℕ) ≤ c * min (x:ℝ) (y:ℝ)) :
    2 * (ν.radius hx hy + (↑(U*ν.length : ℕ):ℤ)) ≤ |directionValue (point x y) ν| := by
  have h : 4*(U:ℝ)*(max k l:ℕ) ≤ |(directionValue (point x y) ν : ℝ)| :=
    (hbig.trans (mul_le_mul_of_nonneg_left (min_le_scale ν x y) hc.le)).trans
      (value_lower ν hc1 hsep)
  have he : 4*(U:ℤ)*(max k l:ℕ) ≤ |directionValue (point x y) ν| := by
    exact_mod_cast h
  have hm := Nat.mul_le_mul_left U ν.length_le_max
  rw [mul_assoc] at he
  rw [← Nat.cast_mul] at he
  omega

end Consecutive.Elim.Direction
end
end FileElimRadius

-- Runs.ElimBudget
section FileElimBudget
section
namespace Consecutive.Elim.Direction
open Real Consecutive.Detect

variable {A k l hx hy H U : ℕ} {g M C R : ℝ} {a : Direction A k l → ℝ}

def cap (A : ℕ) : ℕ := (2*A+1)*(2*A+1)

lemma sum_le_cap (f : Direction A k l → ℝ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ ν, f ν ≤ b) :
    (∑ ν, f ν) ≤ cap A * b := by
  apply (Finset.sum_le_sum (fun ν (_ : ν ∈ Finset.univ) => h ν)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_le) hb

lemma mass_upper (U : ℕ) (hC : 0 ≤ C) (ha : ∀ ν, ν.length * a ν ≤ C) :
    (∑ ν, ↑(U*ν.length : ℕ) * a ν) ≤ cap A * (U:ℝ) * C := by
  rw [mul_assoc]
  apply sum_le_cap _ (by positivity)
  intro ν
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha ν) (Nat.cast_nonneg _)

lemma width_upper (A k l U : ℕ) :
    (∑ ν : Direction A k l, (↑(U*ν.length : ℕ) : ℝ)) ≤ cap A * (U:ℝ) * (max k l:ℕ) := by
  rw [mul_assoc]
  apply sum_le_cap _ (by positivity)
  intro ν
  exact_mod_cast Nat.mul_le_mul_left U ν.length_le_max

lemma total_error (A k l U : ℕ) (hR : 0 ≤ R)
    (herr : (R+log 2) * (cap A * (U:ℝ) * (max k l:ℕ)) ≤ g*M/2) :
    (R+log 2) * (∑ ν : Direction A k l, (↑(U*ν.length : ℕ) : ℝ)) ≤ g*M/2 :=
  (mul_le_mul_of_nonneg_left (width_upper A k l U)
    (add_nonneg hR (log_nonneg (by norm_num)))).trans herr

lemma loss_upper (hC : 0 ≤ C) (ha : ∀ ν, 0 ≤ a ν) (hc : ∀ ν, ν.length * a ν ≤ C)
    (hH : 0 < H) (hx' : H*hx ≤ k) (hy' : H*hy ≤ l)
    (hs : 8 * cap A * (A:ℝ)*A*C ≤ g*H) :
    2 * ∑ ν, ν.radius hx hy * a ν ≤ g/2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hH : (0:ℝ) < H)
  rw [mul_left_comm,Finset.mul_sum]
  have hb (ν : Direction A k l) :
      (H:ℝ) * (ν.radius hx hy * a ν) ≤ 2*A*A*C := by
    have he : (H:ℝ) * ν.radius hx hy ≤ 2*A*A*ν.length := by
      exact_mod_cast ν.radius_bound hx' hy'
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right he (ha ν)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc ν) (by positivity)
  have h := sum_le_cap _ (by positivity) hb
  linarith

end Consecutive.Elim.Direction
end
end FileElimBudget

-- Runs.ElimCore
section FileElimCore
section
namespace Consecutive.Elim.Direction
open Real Consecutive.Detect

variable {A k l hx hy H U x y b : ℕ} {g M C c Δ : ℝ} {D : ℤ}

noncomputable def mass (A k l U x y : ℕ) (M : ℝ) : ℝ :=
  ∑ ν : Direction A k l, (↑(U * ν.length : ℕ) : ℝ) * ν.cost (log x/M) (log y/M)

noncomputable def common (A k l U x y hx hy : ℕ) : ℤ :=
  ∏ ν : Direction A k l,
    core (directionValue (point x y) ν) (U*ν.length) (ν.radius hx hy)

noncomputable def target (A k l U x y : ℕ) (u : Bool → ℤ) : ℤ :=
  MvPolynomial.eval (point x y + u)
    (formProduct (fun ν : Direction A k l => U * ν.length))

lemma coord_nonneg (hx : 0 < x) (hM : 0 < M) : 0 ≤ log x / M :=
  div_nonneg (log_nonneg (Nat.one_le_cast.mpr hx)) hM.le

lemma coord_cap (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y) (hM : 0 < M)
    (hX : k * log x ≤ C * M) (hY : l * log y ≤ C * M) :
    ν.length * ν.cost (log x/M) (log y/M) ≤ C := by
  have h1 : 0 ≤ (k : ℝ) * (log x/M) :=
    mul_nonneg (Nat.cast_nonneg _) (coord_nonneg hx hM)
  have h2 : 0 ≤ (l : ℝ) * (log y/M) :=
    mul_nonneg (Nat.cast_nonneg _) (coord_nonneg hy hM)
  exact (length_cost ν (coord_nonneg hx hM) (coord_nonneg hy hM) h1
    (by rw [← mul_div_assoc]; exact (div_le_iff₀ hM).mpr hX) h2
    (by rw [← mul_div_assoc]; exact (div_le_iff₀ hM).mpr hY)).2

lemma mass_range (A U : ℕ) (hx : 0 < x) (hy : 0 < y) (hM : 0 < M)
    (hC : 0 ≤ C) (hX : k * log x ≤ C * M) (hY : l * log y ≤ C * M) :
    0 ≤ mass A k l U x y M ∧ mass A k l U x y M ≤ cap A * (U:ℝ) * C :=
  ⟨Finset.sum_nonneg (fun ν _ => mul_nonneg (Nat.cast_nonneg _)
    (cost_nonneg ν (coord_nonneg hx hM) (coord_nonneg hy hM))),
    mass_upper U hC (fun ν => coord_cap ν hx hy hM hX hY)⟩

theorem high_core
    (hx0 : 0 < x) (hy0 : 0 < y) (hM : 0 < M) (hC : 0 ≤ C)
    (hX : k * log x ≤ C * M) (hY : l * log y ≤ C * M)
    (hc : 0 < c) (hc1 : c ≤ 1) (hsep : Separation A c x y)
    (hH : 0 < H) (hU : 4*A*A ≤ H*U)
    (hx' : H*hx ≤ k) (hy' : H*hy ≤ l)
    (hs : 8 * cap A * (A:ℝ)*A*C ≤ g*H)
    (hbig : 4*(U:ℝ)*(max k l:ℕ) ≤ c * min (x:ℝ) (y:ℝ))
    (herr : (logError A c+log 2) * (cap A * (U:ℝ) * (max k l:ℕ)) ≤ g*M/2)
    (hD : D ≠ 0) (hΔ : b * log D = Δ * M)
    (u : Bool → ℤ) (hu : |u false| ≤ hx) (hv : |u true| ≤ hy) :
    let τ := mass A k l U x y M
    let T := target A k l U x y u
    let W := common A k l U x y hx hy
    D^b * W ∣ D^b * T ∧ D^b * T ≠ 0 ∧ D^b * W ≠ 0 ∧
      log T ≤ τ*M + g*M/2 ∧ (Δ + τ - g)*M ≤ log (D^b * W : ℤ) := by
  let I := Direction A k l
  let n := fun ν : I => U * ν.length
  let e := fun ν : I => ν.radius hx hy
  let a := fun ν : I => ν.cost (log x/M) (log y/M)
  have he (ν : I) := radius_small ν hH hU hx' hy'
  have hs' := loss_upper (a:=a) hC
    (fun ν => cost_nonneg ν (coord_nonneg hx0 hM) (coord_nonneg hy0 hM))
    (fun ν => coord_cap ν hx0 hy0 hM hX hY) hH hx' hy' hs
  have herr' := total_error A k l U (logError_nonneg A c) herr
  obtain ⟨hdiv,hne,hne',ht,hcore⟩ := moving_core (directionValue (point x y)) (directionValue u)
    n e a D b hD hΔ hM.le (fun ν => value_ne_zero ν hx0 hy0 hc hc1 hsep)
    (fun ν => value_large ν (he ν) hc hc1 hsep hbig) he
    (fun ν => value_displacement ν u hu hv) (logError_nonneg A c)
    (fun ν => log_error ν hx0 hy0 hM hc hc1 hsep) (τ:=mass A k l U x y M) rfl hs' herr'
  simp only [target,eval_formProduct_shift]
  exact ⟨hdiv,hne,hne',ht.trans (add_le_add le_rfl herr'),hcore⟩

end Consecutive.Elim.Direction
end
end FileElimCore

-- Runs.ElimScale
section FileElimScale
section
namespace Consecutive.Final.PairShape
open Real Filter Ratio

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ}

private lemma large_of_logs {x k t : ℕ} {m U c : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hk : k ≤ t)
    (hU : 0 < U) (hc : 0 < c)
    (h : m ≤ U*(k*log x))
    (hsmall : (t:ℝ)*log t < 1/(2*U)*m)
    (hsmall' : (t:ℝ)*log c < 1/(2*U)*m) :
    c*t < x := by
  have he : (t:ℝ)*(log c + log t) < 1/(2*U)*m + 1/(2*U)*m := by
    rw [mul_add]
    exact add_lt_add hsmall' hsmall
  have hu : 1/(2*U)*m + 1/(2*U)*m = U⁻¹*m := by field_simp; ring
  rw [hu, lt_inv_mul_iff₀ hU] at he
  have hm := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (log_nat_nonneg x)) hU.le)
  have hlt := lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_left (he.trans_le hm) hU.le) (Nat.cast_nonneg t)
  rw [← log_mul hc.ne' (Nat.cast_ne_zero.mpr ht.ne')] at hlt
  exact (log_lt_log_iff (by positivity) (by positivity)).mp hlt

theorem large_const (h : PairShape x k y l M) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop, c * (max (k n) (l n) : ℕ) < min (x n:ℝ) (y n:ℝ) := by
  obtain ⟨U,hU,hsize⟩ := h.size
  have hu : 0 < U := one_pos.trans_le hU
  filter_upwards [hsize, h.pos, h.max_tendsto.eventually (eventually_gt_atTop 0),
    h.small (1/(2*U)) (by positivity), h.small_const (log c) (1/(2*U)) (by positivity)]
    with n hs hp ht he he'
  exact lt_min (large_of_logs ht hp.1 (le_max_left ..) hu hc hs.1 he he')
    (large_of_logs ht hp.2 (le_max_right ..) hu hc hs.2.2.1 he he')

end Consecutive.Final.PairShape
end
end FileElimScale

-- Runs.ElimFrameData
section FileElimFrameData
section
namespace Consecutive.Elim.Direction
open Real Filter Consecutive.Ratio Consecutive.Detect

variable {x k y l A U H b : ℕ} {M C γ c g : ℝ}

noncomputable def divisor (x k y l : ℕ) : ℤ := Nat.gcd (P x k) (P y l)

noncomputable def delta (x k y l b : ℕ) (M : ℝ) : ℝ := b * log (divisor x k y l) / M

lemma divisor_pos (x k y l : ℕ) : 0 < divisor x k y l := by
  unfold divisor
  exact_mod_cast Nat.gcd_pos_of_pos_left (P y l) (P_pos x k)

lemma delta_eq (x k y l b : ℕ) (hM : 0 < M) :
    b * log (divisor x k y l) = delta x k y l b M * M :=
  (div_mul_cancel₀ _ hM.ne').symm

lemma divisor_upper (y l : ℕ) (hk : 0 < k) (hkx : k ≤ x)
    (hX : k * log x ≤ C * M) (he : k * log 2 ≤ M) :
    log (divisor x k y l) ≤ (C+1)*M := by
  have e := log_add_le_max x k hk
  rw [max_eq_left (log_mono_nat hkx)] at e
  have hd := log_mono_nat (Nat.le_of_dvd (P_pos x k) (Nat.gcd_dvd_left _ (P y l)))
  rw [divisor,Int.cast_natCast]
  apply (hd.trans (log_P_le x k)).trans
  apply (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)).trans
  rw [mul_add,add_mul,one_mul]
  exact add_le_add hX he

lemma delta_range (b : ℕ) (hM : 0 < M)
    (hlo : γ*M ≤ log (divisor x k y l)) (hhi : log (divisor x k y l) ≤ (C+1)*M) :
    b*γ ≤ delta x k y l b M ∧ delta x k y l b M ≤ b*(C+1) := by
  unfold delta
  rw [le_div_iff₀ hM,div_le_iff₀ hM,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)⟩

lemma weight_range (hM : 0 < M) (hC : 0 < C)
    (hlo : M ≤ C*(k*log x)) (hhi : k*log x ≤ C*M) :
    C⁻¹ ≤ k*(log x/M) ∧ k*(log x/M) ≤ C := by
  rw [← mul_div_assoc,le_div_iff₀ hM,div_le_iff₀ hM,inv_mul_le_iff₀ hC]
  exact ⟨hlo,hhi⟩

end Consecutive.Elim.Direction
end
end FileElimFrameData

-- Runs.ElimPrecise
section FileElimPrecise
section
namespace Consecutive.Elim.Direction
open Real Consecutive.Detect

variable {A k l hx hy H U x y b : ℕ} {g M C c Δ : ℝ} {D : ℤ}

theorem high_precise {ω : ℝ} (hω : ω ≤ g/2)
    (hx0 : 0 < x) (hy0 : 0 < y) (hM : 0 < M) (hC : 0 ≤ C)
    (hX : k * log x ≤ C * M) (hY : l * log y ≤ C * M)
    (hc : 0 < c) (hc1 : c ≤ 1) (hsep : Separation A c x y)
    (hH : 0 < H) (hU : 4*A*A ≤ H*U)
    (hx' : H*hx ≤ k) (hy' : H*hy ≤ l)
    (hs : 8 * cap A * (A:ℝ)*A*C ≤ g*H)
    (hbig : 4*(U:ℝ)*(max k l:ℕ) ≤ c * min (x:ℝ) (y:ℝ))
    (herr : (logError A c+log 2) * (cap A * (U:ℝ) * (max k l:ℕ)) ≤ ω*M)
    (hD : D ≠ 0) (hΔ : b * log D = Δ * M)
    (u : Bool → ℤ) (hu : |u false| ≤ hx) (hv : |u true| ≤ hy) :
    let τ := mass A k l U x y M
    let T := target A k l U x y u
    let W := common A k l U x y hx hy
    D^b * W ∣ D^b * T ∧ D^b * T ≠ 0 ∧ D^b * W ≠ 0 ∧
      T ≠ 0 ∧ |(T:ℝ)| ≤ exp ((τ+ω)*M) ∧ (Δ + τ - g)*M ≤ log (D^b * W : ℤ) := by
  let I := Direction A k l
  let n := fun ν : I => U * ν.length
  let e := fun ν : I => ν.radius hx hy
  let a := fun ν : I => ν.cost (log x/M) (log y/M)
  have he (ν : I) := radius_small ν hH hU hx' hy'
  have hs' := loss_upper (a:=a) hC
    (fun ν => cost_nonneg ν (coord_nonneg hx0 hM) (coord_nonneg hy0 hM))
    (fun ν => coord_cap ν hx0 hy0 hM hX hY) hH hx' hy' hs
  have herr' := (mul_le_mul_of_nonneg_left (width_upper A k l U)
    (add_nonneg (logError_nonneg A c) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans herr
  have herr'' := herr'.trans (show ω*M ≤ g*M/2 by
    linarith only [mul_le_mul_of_nonneg_right hω hM.le])
  obtain ⟨hdiv,hne,hne',ht,hcore⟩ := moving_core (directionValue (point x y)) (directionValue u)
    n e a D b hD hΔ hM.le (fun ν => value_ne_zero ν hx0 hy0 hc hc1 hsep)
    (fun ν => value_large ν (he ν) hc hc1 hsep hbig) he
    (fun ν => value_displacement ν u hu hv) (logError_nonneg A c)
    (fun ν => log_error ν hx0 hy0 hM hc hc1 hsep) (τ:=mass A k l U x y M) rfl hs' herr''
  simp only [target,eval_formProduct_shift]
  have htne := right_ne_zero_of_mul hne
  refine ⟨hdiv,hne,hne',htne,?_,hcore⟩
  rw [← log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr htne)),log_abs,add_mul]
  exact ht.trans (add_le_add le_rfl herr')

lemma raw_axis {ε E : ℝ} (hM : 0 < M) (hk : k < x)
    (htilt : ε * M ≤ E) (hlog : log 2 ≤ ε * log x)
    (u : ℤ) (hu : |u| ≤ k) :
    |((x + u : ℤ):ℝ)| + 1 ≤ exp ((log x / M)*(M+E)) := by
  have hx : 0 < x := by omega
  have h1 : |((x + u : ℤ):ℝ)| + 1 ≤ 2*x := by
    exact_mod_cast (show |(x:ℤ) + u| + 1 ≤ 2*x by
      rw [abs_le] at hu
      rw [abs_of_nonneg (show 0 ≤ (x:ℤ)+u by omega)]
      omega)
  have h2 := mul_le_mul_of_nonneg_left htilt (coord_nonneg hx hM)
  have h3 : log x / M * (ε*M) = ε*log x := by field_simp
  apply h1.trans
  rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),
    mul_add, div_mul_cancel₀ _ hM.ne']
  linarith only [h2,h3,hlog]

end Consecutive.Elim.Direction
end
end FileElimPrecise

-- Runs.ElimPlan
section FileElimPlan
section
namespace Consecutive.Elim
open Real HighLabels Detect Final

structure Plan (U γ : ℝ) where
  δ : ℝ
  g : ℝ
  m : ℕ
  A : ℕ
  b : ℕ
  C₀ : ℕ
  W₀ : ℕ
  e : ℕ
  k₀ : ℕ
  N : ℕ
  D : ℕ
  H : ℕ
  L : ℕ
  J : ℕ
  size : 1 ≤ U
  gain : 0 < γ
  degree : 0 < δ
  tiny : 8*δ*U ≤ γ
  saving : 0 < g
  small : g ≤ 1
  scale : 32*g ≤ γ
  drop : 16*g ≤ U⁻¹
  slots : 10^6 ≤ m
  supply : Supply δ m A b C₀ W₀ e k₀
  length : 2*e*e+e+1 ≤ N
  table_pos : 0 < D
  table_cost : U ≤ D*g
  table_x : 2*D*coeffX e N ≤ L
  table_y : 2*D*coeffY e N ≤ J
  grid_pos : 0 < H
  grid_width : 4*e*e ≤ H*N
  grid_loss : 8 * Direction.cap e * (e:ℝ)*e*U ≤ g*H

namespace Plan

variable {U γ : ℝ} (P : Plan U γ)

theorem exists_plan (hU : 1 ≤ U) (hγ : 0 < γ) : Nonempty (Plan U γ) := by
  have hu := zero_lt_one.trans_le hU
  obtain ⟨δ,hδ,hδ'⟩ := exists_moving_degree hU hγ
  obtain ⟨m,A,b,C₀,W₀,e,k₀,hm,hs⟩ := HighLabels.supply_large hδ
  let g := min 1 (min (γ/32) (U⁻¹/16))
  have hg : 0 < g := by dsimp [g]; positivity
  have hg1 : g ≤ 1 := min_le_left ..
  have hg2 : 32*g ≤ γ := by
    have : g ≤ γ/32 := (min_le_right ..).trans (min_le_left ..)
    linarith
  have hg3 : 16*g ≤ U⁻¹ := by
    have : g ≤ U⁻¹/16 := (min_le_right ..).trans (min_le_right ..)
    linarith
  let N := 2*e*e+e+1
  obtain ⟨D,hD⟩ := exists_nat_gt (U/g)
  have hd : 0 < D := Nat.cast_pos.mp ((div_pos hu hg).trans hD)
  obtain ⟨H,hH⟩ := exists_nat_gt (8 * Direction.cap e * (e:ℝ)*e*U/g)
  let H' := H + 4*e*e + 1
  have hh : H ≤ H' := by unfold H'; omega
  refine ⟨⟨δ,g,m,A,b,C₀,W₀,e,k₀,N,D,H',2*D*coeffX e N,2*D*coeffY e N,
    hU,hγ,hδ,hδ',hg,hg1,hg2,hg3,hm,hs,le_rfl,hd,(div_lt_iff₀ hg).mp hD |>.le,
    le_rfl,le_rfl,by unfold H'; omega,?_,?_⟩⟩
  · exact le_trans (show 4*e*e ≤ H' by unfold H'; omega)
      (Nat.le_mul_of_pos_right _ (by unfold N; omega))
  · rw [mul_comm g]
    exact ((div_lt_iff₀ hg).mp (hH.trans_le (Nat.cast_le.mpr hh))).le

include P in
lemma U_pos : 0 < U := zero_lt_one.trans_le P.size

lemma b_pos : 0 < P.b := by
  have := P.supply.power
  have := P.supply.large
  omega

lemma N_pos : 0 < P.N := by have := P.length; omega

noncomputable def precision : ℝ := P.g / (6 * P.b)

lemma precision_pos : 0 < P.precision := by
  unfold precision
  have := P.saving
  have := P.b_pos
  positivity

lemma precision_budget {ω : ℝ} (hw : ω ≤ P.precision) : 6*P.b*ω ≤ P.g := by
  unfold precision at hw
  rw [mul_comm]
  exact (le_div_iff₀ (by have := P.b_pos; positivity)).mp hw

lemma precision_small {ω : ℝ} (hω : 0 ≤ ω) (hw : ω ≤ P.precision) :
    3*ω ≤ P.g ∧ ω ≤ P.g/2 ∧ ω ≤ 1 := by
  have hb := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr P.b_pos) hω
  have hp := P.precision_budget hw
  have hs := P.small
  constructor
  · linarith
  · constructor <;> linarith

end Plan
end Consecutive.Elim
end
end FileElimPlan

-- Runs.ElimSlots
section FileElimSlots
section
noncomputable section
namespace Consecutive.Elim.Plan
open HighLabels Detect Final Real

variable {U γ d τ ω : ℝ} (P : Plan U γ)

def G := P.b*(U+1) + Direction.cap P.e * (P.N:ℝ) * U

def R₀ := P.G + 10*U + 2*((P.L:ℝ)+P.J)*P.g

def R := P.R₀ + 3

def slotHeight (d τ : ℝ) : Entry (Index P.L P.J) → ℝ
  | none => d
  | some (.inl _) => P.R₀
  | some (.inr (false,_)) => τ
  | some (.inr (true,_)) => P.R₀

def len (d τ ω : ℝ) (i : Entry (Index P.L P.J)) : ℕ :=
  HighLabels.length ω (P.slotHeight d τ i)

def v (d τ ω : ℝ) (i : Entry (Index P.L P.J)) : ℝ := P.slotHeight d τ i + 3*ω

def lenCap (ω : ℝ) : ℕ := HighLabels.length ω P.R₀

lemma G_nonneg : 0 ≤ P.G := by
  have := P.U_pos
  unfold G
  positivity

lemma G_div : P.b*(U+1) ≤ P.G := by
  have := P.U_pos
  unfold G
  exact le_add_of_nonneg_right (by positivity)

lemma G_rem : Direction.cap P.e * (P.N:ℝ) * U ≤ P.G := by
  have := P.U_pos
  unfold G
  exact le_add_of_nonneg_left (by positivity)

lemma R₀_aux : 10*U ≤ P.R₀ := by
  have := P.saving
  unfold R₀
  exact le_trans (le_add_of_nonneg_left P.G_nonneg) (le_add_of_nonneg_right (by positivity))

lemma R₀_quo (hd : d ≤ U+1) :
    P.b*d + 2*((P.L:ℝ)+P.J)*P.g ≤ P.R₀ := by
  apply add_le_add_left
  exact ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans P.G_div).trans
    (le_add_of_nonneg_right (by have := P.U_pos; positivity))

lemma R₀_G : P.G ≤ P.R₀ := by
  have := P.saving
  have := P.U_pos
  unfold R₀
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma R₀_nonneg : 0 ≤ P.R₀ := P.G_nonneg.trans P.R₀_G

lemma R_nonneg : 0 ≤ P.R := add_nonneg P.R₀_nonneg (by norm_num)

lemma slot_nonneg (hd : 0 ≤ d) (hτ : 0 ≤ τ) (i : Entry (Index P.L P.J)) :
    0 ≤ P.slotHeight d τ i := by
  rcases i with _|i|⟨_ | _, j⟩
  · exact hd
  · exact P.R₀_nonneg
  · exact hτ
  · exact P.R₀_nonneg

lemma slot_upper (hd : d ≤ U+1) (hτ : τ ≤ P.G) (i : Entry (Index P.L P.J)) :
    P.slotHeight d τ i ≤ P.R₀ := by
  rcases i with _|i|⟨_ | _, j⟩
  · change d ≤ P.R₀
    linarith [P.R₀_aux,P.size]
  · exact le_rfl
  · exact hτ.trans P.R₀_G
  · exact le_rfl

lemma len_upper (hd : d ≤ U+1) (hτ : τ ≤ P.G) (hω : 0 ≤ ω)
    (i : Entry (Index P.L P.J)) : P.len d τ ω i ≤ P.lenCap ω := by
  unfold len lenCap HighLabels.length
  exact Nat.add_le_add_right (Nat.ceil_mono (div_le_div_of_nonneg_right (P.slot_upper hd hτ i) hω)) _

lemma len_pos (d τ ω : ℝ) (i : Entry (Index P.L P.J)) : 0 < P.len d τ ω i :=
  HighLabels.length_pos ..

lemma encoded (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hω : 0 < ω) (i : Entry (Index P.L P.J)) :
    P.len d τ ω i * ω ≤ P.v d τ ω i :=
  (HighLabels.length_cost hω (P.slot_nonneg hd hτ i)).2.le

lemma v_nonneg (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hω : 0 ≤ ω)
    (i : Entry (Index P.L P.J)) : 0 ≤ P.v d τ ω i := add_nonneg (P.slot_nonneg hd hτ i) (by positivity)

lemma v_upper (hd : d ≤ U+1) (hτ : τ ≤ P.G) (hw : ω ≤ 1)
    (i : Entry (Index P.L P.J)) : P.v d τ ω i ≤ P.R := add_le_add (P.slot_upper hd hτ i) (by linarith)

@[simp] lemma v_div (d τ ω : ℝ) : P.v d τ ω divSlot = d+3*ω := rfl
@[simp] lemma v_aux (d τ ω : ℝ) (i : Bool) : P.v d τ ω (auxSlot i) = P.R₀+3*ω := rfl
@[simp] lemma v_rem (d τ ω : ℝ) (i) : P.v d τ ω (remSlot i) = τ+3*ω := rfl
@[simp] lemma v_quo (d τ ω : ℝ) (i) : P.v d τ ω (quoSlot i) = P.R₀+3*ω := rfl

end Consecutive.Elim.Plan
end
end
end FileElimSlots

-- Runs.ElimFrameDef
section FileElimFrameDef
section
noncomputable section
namespace Consecutive.Elim.Plan
open HighLabels Detect Real Ratio

variable {U γ : ℝ} (P : Plan U γ)

def endpoints (x y : ℕ) (i : Bool) : ℕ := if i then y else x

def widths (k l : ℕ) (i : Bool) : ℕ := if i then l/P.H else k/P.H

def axisCost (x y : ℕ) (M : ℝ) (i : Bool) : ℝ := log (endpoints x y i) / M

def gcdNat (x k y l : ℕ) := Nat.gcd (Ratio.P x k) (Ratio.P y l)

def dNorm (x k y l : ℕ) (M : ℝ) : ℝ := log (gcdNat x k y l) / M

def Δ (x k y l : ℕ) (M : ℝ) : ℝ := P.b * dNorm x k y l M

def τ (x k y l : ℕ) (M : ℝ) : ℝ :=
  movingLeadingCost P.e k l P.N (axisCost x y M false) (axisCost x y M true)

def shared (x k y l : ℕ) : ℤ :=
  (gcdNat x k y l : ℤ)^P.b * Direction.common P.e k l P.N x y (k/P.H) (l/P.H)

def shifted (x k y l : ℕ) (u : Bool → ℤ) : ℤ :=
  MvPolynomial.eval (Direction.point x y + u) (movingLeading P.e k l P.N)

def table (k l : ℕ) := grid P.L P.J k l P.b (k/P.D) (l/P.D) (movingLeading P.e k l P.N)

lemma gcdNat_pos (x k y l : ℕ) : 0 < gcdNat x k y l := Nat.gcd_pos_of_pos_left _ (P_pos ..)

lemma gcdNat_dvd (x k y l : ℕ) (i : Bool) :
    gcdNat x k y l ∣ Ratio.P (endpoints x y i) ((P.table k l).k i) := by
  cases i
  · exact Nat.gcd_dvd_left ..
  · exact Nat.gcd_dvd_right ..

lemma delta_eq (x k y l : ℕ) (M : ℝ) :
    P.Δ x k y l M = Direction.delta x k y l P.b M := by
  simp only [Δ,dNorm,gcdNat,Direction.delta,Direction.divisor,Int.cast_natCast,mul_div_assoc]

lemma mass_eq (x k y l : ℕ) (M : ℝ) :
    P.τ x k y l M = Direction.mass P.e k l P.N x y M := rfl

lemma shifted_eq (x k y l : ℕ) (u : Bool → ℤ) :
    P.shifted x k y l u = Direction.target P.e k l P.N x y u := rfl

structure Frame (P : Plan U γ) (x k y l : ℕ) (M ω E : ℝ) : Prop where
  mass : 0 < M
  digits : 0 < ω
  precise : ω ≤ P.precision
  tilt : 0 ≤ E
  tilt_le : E ≤ M
  tilt_log : log 3 ≤ ω*E
  sizeX : 3*k+1 ≤ x
  sizeY : 3*l+1 ≤ y
  startX : P.k₀ ≤ k
  startY : P.k₀ ≤ l
  lengthX : P.e < k
  lengthY : P.e < l
  tableX : P.D ≤ k
  tableY : P.D ≤ l
  upperX : k * log x ≤ U*M
  upperY : l * log y ≤ U*M
  lowerX : U⁻¹ ≤ k * axisCost x y M false
  lowerY : U⁻¹ ≤ l * axisCost x y M true
  axis : ∀ i, 0 < axisCost x y M i ∧ axisCost x y M i ≤ 1
  residual : P.e * max (axisCost x y M false) (axisCost x y M true) ≤ P.g
  div_low : γ ≤ dNorm x k y l M
  div_high : dNorm x k y l M ≤ U+1
  leading : 0 ≤ P.τ x k y l M ∧ P.τ x k y l M ≤ Direction.cap P.e * (P.N:ℝ) * U
  axes : ∀ u : Bool → ℤ, (∀ i, |u i| ≤ P.widths k l i) → ∀ i,
    |((endpoints x y i : ℤ) + u i : ℝ)| + 1 ≤ exp (axisCost x y M i * (M+E))
  targets : ∀ u : Bool → ℤ, (∀ i, |u i| ≤ P.widths k l i) →
    let T := P.shifted x k y l u
    let W := P.shared x k y l
    W ∣ (gcdNat x k y l : ℤ)^P.b * T ∧ W ≠ 0 ∧ T ≠ 0 ∧
      |(T:ℝ)| ≤ exp ((P.τ x k y l M + ω)*M) ∧
      (P.Δ x k y l M + P.τ x k y l M - P.g)*M ≤ log W

end Consecutive.Elim.Plan
end
end
end FileElimFrameDef

-- Runs.ElimFrameTools
section FileElimFrameTools
section
namespace Consecutive.Elim.Plan
open Real HighLabels Detect Final

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

lemma table_size {c z : ℕ} (hD : P.D ≤ k) (hc : 2*P.D*c ≤ z) :
    c*k < (z+1)*(k/P.D) := by
  have hd := P.table_pos
  have ht' : k < (k/P.D+1)*P.D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hh : k < 2*P.D*(k/P.D) := by
    have h1 : 1 ≤ k/P.D := Nat.div_pos hD hd
    have h2 := Nat.mul_le_mul_left P.D h1
    rw [mul_one] at h2
    rw [add_mul,one_mul,mul_comm (k/P.D)] at ht'
    rw [mul_assoc, two_mul]
    omega
  have hn : 0 < k/P.D := Nat.div_pos hD hd
  calc
    _ ≤ c*(2*P.D*(k/P.D)) := Nat.mul_le_mul_left c hh.le
    _ = 2*P.D*c*(k/P.D) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hc) hn

lemma table_weight (hx : 0 < x) (hM : 0 < M) (hX : k*log x ≤ U*M) :
    (↑(k/P.D : ℕ):ℝ) * log x ≤ P.g*M := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr P.table_pos : (0:ℝ) < P.D)
  rw [← mul_assoc, ← mul_assoc]
  exact ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le k P.D)
    (log_nonneg (Nat.one_le_cast.mpr hx))).trans hX).trans
    (mul_le_mul_of_nonneg_right P.table_cost hM.le)

lemma widths_le (P : Plan U γ) (k l : ℕ) (i : Bool) : P.widths k l i ≤ (P.table k l).k i := by
  cases i <;> exact Nat.div_le_self _ _

namespace Frame

variable (h : Frame P x k y l M ω E)
include h

lemma kpos : 0 < k := P.table_pos.trans_le h.tableX
lemma lpos : 0 < l := P.table_pos.trans_le h.tableY

lemma xb : (↑(k/P.D : ℕ):ℝ) * log x ≤ P.g*M :=
  table_weight (by have := h.sizeX; omega) h.mass h.upperX

lemma yb : (↑(l/P.D : ℕ):ℝ) * log y ≤ P.g*M :=
  table_weight (by have := h.sizeY; omega) h.mass h.upperY

lemma upperX' : k * axisCost x y M false ≤ U := by
  change k * (log x / M) ≤ U
  rw [← mul_div_assoc]
  exact (div_le_iff₀ h.mass).mpr h.upperX

lemma upperY' : l * axisCost x y M true ≤ U := by
  change l * (log y / M) ≤ U
  rw [← mul_div_assoc]
  exact (div_le_iff₀ h.mass).mpr h.upperY

end Frame

end Consecutive.Elim.Plan
end
end FileElimFrameTools

-- Runs.ElimAdmissible
section FileElimAdmissible
section
namespace Consecutive.Elim.Plan.Frame
open Real HighLabels Detect Final

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}
variable (h : Frame P x k y l M ω E)
include h

lemma d_nonneg : 0 ≤ dNorm x k y l M := P.gain.le.trans h.div_low
lemma τ_nonneg : 0 ≤ P.τ x k y l M := h.leading.1
lemma τ_upper : P.τ x k y l M ≤ P.G := h.leading.2.trans P.G_rem

lemma Γ_upper : P.Δ x k y l M + P.τ x k y l M ≤ P.G := add_le_add (mul_le_mul_of_nonneg_left h.div_high (Nat.cast_nonneg P.b)) h.leading.2

lemma width_cost : 3*ω ≤ P.g ∧ ω ≤ P.g/2 ∧ ω ≤ 1 :=
  P.precision_small h.digits.le h.precise

lemma len_bound (i) : P.len (dNorm x k y l M) (P.τ x k y l M) ω i ≤ P.lenCap ω :=
  P.len_upper h.div_high h.τ_upper h.digits.le i

lemma budget :
    MovingBudget P.A P.b k l P.e P.W₀ (k/P.D) (l/P.D)
      (fiveCosts (axisCost x y M) (P.v (dNorm x k y l M) (P.τ x k y l M) ω))
      (axisCost x y M false) (axisCost x y M true)
      P.δ U γ (P.Δ x k y l M) (P.τ x k y l M) P.g U⁻¹ ω
      (P.τ x k y l M + P.g) P.R P.R P.G := by
  refine ⟨P.supply.power,P.b_pos,h.kpos,h.lpos,P.saving,P.small,P.scale,
    P.precision_budget h.precise,P.degree,P.tiny,P.drop,rfl,rfl,h.upperX',h.upperY',
    ?_,mul_le_mul_of_nonneg_left h.div_low (Nat.cast_nonneg _),le_rfl,h.residual,?_,?_,?_,
    h.Γ_upper,P.G_nonneg,P.U_pos.le,P.R_nonneg,?_,?_,?_,le_rfl⟩
  · change (P.b:ℝ) * (dNorm x k y l M + 3*ω) ≤ P.b * dNorm x k y l M + 3*P.b*ω
    exact le_of_eq (by ring)
  · change (↑(k/P.D : ℕ):ℝ) * (log x / M) ≤ P.g
    rw [← mul_div_assoc]
    exact (div_le_iff₀ h.mass).mpr h.xb
  · change (↑(l/P.D : ℕ):ℝ) * (log y / M) ≤ P.g
    rw [← mul_div_assoc]
    exact (div_le_iff₀ h.mass).mpr h.yb
  · rintro (i|_|i)
    · exact (h.axis i).1.le
    · exact P.v_nonneg h.d_nonneg h.τ_nonneg h.digits.le divSlot
    · exact P.v_nonneg h.d_nonneg h.τ_nonneg h.digits.le (auxSlot i)
  · exact P.v_upper h.div_high h.τ_upper h.width_cost.2.2 divSlot
  · exact P.v_upper h.div_high h.τ_upper h.width_cost.2.2 (auxSlot false)
  · exact P.v_upper h.div_high h.τ_upper h.width_cost.2.2 (auxSlot true)

theorem admissible :
    HighLabels.Admissible P.δ U γ (P.Δ x k y l M) P.g U⁻¹ ω (P.τ x k y l M + P.g)
      P.R P.R P.G P.A P.b P.W₀ P.e P.k₀ k l P.N (k/P.D) (l/P.D)
      (P.len (dNorm x k y l M) (P.τ x k y l M) ω) (axisCost x y M)
      (P.v (dNorm x k y l M) (P.τ x k y l M) ω) := by
  refine ⟨h.startX,h.startY,h.lengthX,h.lengthY,P.length,table_size h.tableX P.table_x,
    table_size h.tableY P.table_y,h.digits.le,P.encoded h.d_nonneg h.τ_nonneg h.digits,
    fun i => ?_,fun i => ?_,h.lowerX,h.lowerY,h.budget⟩
  · rw [v_rem]
    exact add_le_add le_rfl h.width_cost.1
  · exact P.v_upper h.div_high h.τ_upper h.width_cost.2.2 (quoSlot i)

end Consecutive.Elim.Plan.Frame
end
end FileElimAdmissible

-- Runs.ElimPrepare
section FileElimPrepare
section
namespace Consecutive.Final.PairShape
open Real Filter Ratio Elim

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {ε c U γ ω : ℝ}

lemma endpoints_large (h : PairShape x k y l M) :
    ∀ᶠ n in atTop, 3*k n + 1 ≤ x n ∧ 3*l n + 1 ≤ y n := by
  filter_upwards [h.large_const 3 (by norm_num)] with n hn
  have a : 3 * max (k n) (l n) < min (x n) (y n) := by exact_mod_cast hn
  constructor <;> omega

lemma endpoint_logs (h : PairShape x k y l M) (hε : 0 < ε) :
    ∀ᶠ n in atTop, log 2 ≤ ε*log (x n) ∧ log 2 ≤ ε*log (y n) := by
  filter_upwards [h.endpoints_large,
    (log_k_tendsto.comp h.fst).eventually (eventually_ge_atTop (log 2/ε)),
    (log_k_tendsto.comp h.snd).eventually (eventually_ge_atTop (log 2/ε))]
    with n hs hx hy
  rw [mul_comm ε,mul_comm ε,← div_le_iff₀ hε,← div_le_iff₀ hε]
  exact ⟨hx.trans (log_mono_nat (by omega : k n ≤ x n)),
    hy.trans (log_mono_nat (by omega : l n ≤ y n))⟩

lemma endpoints_constant (h : PairShape x k y l M) (P : Plan U γ) (hc : 0 < c) :
    ∀ᶠ n in atTop, 4*(P.N:ℝ)*(max (k n) (l n) : ℕ) ≤ c*min (x n:ℝ) (y n:ℝ) := by
  have hp := P.N_pos
  filter_upwards [h.large_const (4*(P.N:ℝ)/c) (by positivity)] with n hn
  rw [← mul_div_right_comm] at hn
  exact ((div_lt_iff₀ hc).mp hn).le.trans_eq (mul_comm ..)

lemma error_small (h : PairShape x k y l M) (P : Plan U γ) (c : ℝ) (hω : 0 < ω) :
    ∀ᶠ n in atTop,
      (Direction.logError P.e c+log 2) *
        (Direction.cap P.e * (P.N:ℝ) * (max (k n) (l n) : ℕ)) ≤ ω*M n := by
  filter_upwards [h.small_const
    ((Direction.logError P.e c+log 2) * (Direction.cap P.e * (P.N:ℝ))) ω hω] with n hn
  rw [mul_comm (↑(max (k n) (l n) : ℕ):ℝ),mul_assoc] at hn
  exact hn.le

lemma log_room (h : PairShape x k y l M) (hω : 0 < ω) (hε : 0 < ε) :
    ∀ᶠ n in atTop, log 3 ≤ ω * (ε * M n) := by
  filter_upwards [h.max_tendsto.eventually (eventually_ge_atTop 1),
    h.small_const (log 3) (ω*ε) (by positivity)] with n hk he
  rw [← mul_assoc]
  exact (le_mul_of_one_le_left (log_nonneg (by norm_num))
    (Nat.one_le_cast.mpr hk)).trans he.le

lemma axis_small {u : ℕ → ℕ} (P : Plan U γ) (ht : Tendsto u atTop atTop) :
    ∀ᶠ n in atTop, P.e < u n ∧ P.k₀ ≤ u n ∧ P.D ≤ u n ∧
      ∀ w : ℝ, 0 ≤ w → u n * w ≤ U → w ≤ 1 ∧ P.e*w ≤ P.g := by
  have hg := P.saving
  filter_upwards [ht.eventually (eventually_gt_atTop P.e),
    ht.eventually (eventually_ge_atTop P.k₀),ht.eventually (eventually_ge_atTop P.D),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop U),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop (P.e*U/P.g))]
    with n hn hk hd hU hh
  refine ⟨hn,hk,hd,fun w _ hw => ?_⟩
  change U ≤ (u n:ℝ) at hU
  change (P.e:ℝ)*U/P.g ≤ (u n:ℝ) at hh
  have hu : 0 < (u n:ℝ) := P.U_pos.trans_le hU
  refine ⟨le_of_mul_le_mul_left (by rw [mul_one]; exact hw.trans hU) hu, ?_⟩
  apply le_of_mul_le_mul_left _ hu
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg P.e)).trans ((div_le_iff₀ hg).mp hh)

end Consecutive.Final.PairShape
end
end FileElimPrepare

-- Runs.ElimFrame
section FileElimFrame
section
namespace Consecutive.Final.PairShape
open Real Filter Ratio Elim

variable {x k y l : ℕ → ℕ} {M E : ℕ → ℝ} {U γ ε ω : ℝ}

theorem eventual_frame (h : PairShape x k y l M) (hnc : NoCancellation x y)
    (hbig : BigGCD x k y l M γ) (P : Plan U γ)
    (hsize : ∀ᶠ n in atTop, M n ≤ U*(k n * log (x n)) ∧
      k n * log (x n) ≤ U*M n ∧ M n ≤ U*(l n * log (y n)) ∧
      l n * log (y n) ≤ U*M n)
    (hω : 0 < ω) (hω' : ω ≤ P.precision) (hε : 0 < ε)
    (htilt : ∀ᶠ n in atTop, ε*M n ≤ E n ∧ E n ≤ M n) :
    ∀ᶠ n in atTop, Plan.Frame P (x n) (k n) (y n) (l n) (M n) ω (E n) := by
  obtain ⟨c,hc,hc1,hsep⟩ := Direction.eventual_separation (x:=x) (y:=y) P.e hnc
  filter_upwards [hsize,hbig,hsep,h.pos,h.mass_pos,h.endpoints_large,h.endpoint_logs hε,
    h.endpoints_constant P hc,h.error_small P c hω,htilt,h.log_room hω hε,
    axis_small P h.fst,axis_small P h.snd,h.small_const (log 2) 1 one_pos]
    with n hsz hd hs hp hm hlarge hlog he herr hE h3 hk hl h2
  obtain ⟨h1x,h2x,h1y,h2y⟩ := hsz
  obtain ⟨hx,hy⟩ := hp
  obtain ⟨hx',hy'⟩ := hlarge
  obtain ⟨hke,hk0,hkD,hk'⟩ := hk
  obtain ⟨hle,hl0,hlD,hl'⟩ := hl
  have hu := P.U_pos
  have hkw := Direction.weight_range hm hu h1x h2x
  have hlw := Direction.weight_range hm hu h1y h2y
  have wx := hk' _ (Direction.coord_nonneg hx hm) hkw.2
  have wy := hl' _ (Direction.coord_nonneg hy hm) hlw.2
  have hlt : (k n:ℝ)*log 2 ≤ M n := by
    rw [one_mul] at h2
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..))
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans h2.le
  have hd' := Direction.divisor_upper (y n) (l n) (by omega) (by omega) h2x hlt
  have htilt0 := (mul_pos hε hm).le.trans hE.1
  have htilt3 := h3.trans (mul_le_mul_of_nonneg_left hE.1 hω.le)
  have hg : γ ≤ Plan.dNorm (x n) (k n) (y n) (l n) (M n) := (le_div_iff₀ hm).mpr hd
  have hg' : Plan.dNorm (x n) (k n) (y n) (l n) (M n) ≤ U+1 := by
    apply (div_le_iff₀ hm).mpr
    simpa [Direction.divisor, Plan.gcdNat] using hd'
  refine ⟨hm,hω,hω',htilt0,hE.2,htilt3,hx',hy',hk0,hl0,hke,hle,hkD,hlD,h2x,h2y,
    hkw.1,hlw.1,?_,?_,hg,hg',Direction.mass_range P.e P.N hx hy hm hu.le h2x h2y,?_,?_⟩
  · intro i
    cases i
    · have hnx : (1:ℝ) < x n := Nat.one_lt_cast.mpr (by omega)
      exact ⟨div_pos (log_pos hnx) hm,wx.1⟩
    · have hny : (1:ℝ) < y n := Nat.one_lt_cast.mpr (by omega)
      exact ⟨div_pos (log_pos hny) hm,wy.1⟩
  · rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg P.e)]
    exact max_le wx.2 wy.2
  · intro u hu i
    have hshift (j : Bool) := (hu j).trans (Nat.cast_le.mpr (P.widths_le (k n) (l n) j))
    cases i
    · simpa [Plan.axisCost,Plan.endpoints] using
        Direction.raw_axis hm (by omega : k n < x n) hE.1 hlog.1 (u false) (hshift false)
    · simpa [Plan.axisCost,Plan.endpoints] using
        Direction.raw_axis hm (by omega : l n < y n) hE.1 hlog.2 (u true) (hshift true)
  · intro u hu
    obtain ⟨hdiv,_,hne,ht,ht',hcore⟩ := Direction.high_precise
      (P.precision_small hω.le hω').2.1 hx hy hm P.U_pos.le h2x h2y hc hc1 hs P.grid_pos
      P.grid_width (Nat.mul_div_le (k n) P.H) (Nat.mul_div_le (l n) P.H) P.grid_loss he herr
      (Direction.divisor_pos (x n) (k n) (y n) (l n)).ne'
      (Direction.delta_eq _ _ _ _ P.b hm) u (hu false) (hu true)
    rw [← P.delta_eq] at hcore
    exact ⟨hdiv,hne,ht,ht',hcore⟩

end Consecutive.Final.PairShape
end
end FileElimFrame
