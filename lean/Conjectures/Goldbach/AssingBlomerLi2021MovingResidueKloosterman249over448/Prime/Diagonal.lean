import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Geometry
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
-- SPDX-License-Identifier: Apache-2.0

/-! ### Completion -/

/- Adapted from the fleet's MovingKloosterman development for the ABL task
   (gb_gwx_bfi_kloosterman_acct1). The larger support and the closed integer
   bands here include the lower endpoints of the Watt sum. -/

/-! ### Phase -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee

def osc (A : ℤ) (m r d : ℕ) :=
  eC (((A * (invVal (r*d) m : ℤ) : ℤ) : ℝ) / m)

lemma osc_exp (A : ℤ) (m r d : ℕ) :
    osc A m r d =
    Complex.exp (2 * (Real.pi:ℂ)*Complex.I *
      (((A * (ZMod.val (((r*d:ℕ) : ZMod m)⁻¹) : ℤ) : ℤ) : ℂ) / (m:ℂ))) := by
  unfold osc eC invVal
  push_cast
  rfl

lemma num_swap (hm : 1 ≤ m) (hr : r.Coprime m) (hd : d.Coprime m) (A : ℤ) :
    osc A m r d =
      eC ((((A * (invVal r m:ℤ)) * (invVal d m:ℤ) : ℤ):ℝ) / m) := by
  have hh := Int.natCast_modEq_iff.mpr (invVal_mul_mod hm hr hd)
  rw [Nat.cast_mul] at hh
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hh.symm
  unfold osc
  apply eC_eq_of_int_sub (k:=A*u)
  have ht : (invVal (r*d) m:ℝ) - invVal r m * invVal d m = (m:ℝ)*u := by exact_mod_cast hu
  push_cast
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  linarith only [congrArg (fun x : ℝ => (A:ℝ)*x) ht]

lemma inv_coprime (hm : 1 ≤ m) (hr : r.Coprime m) : (invVal r m).Coprime m := by
  have he := (invVal_mul_modEq hm hr).gcd_eq
  rw [hr.gcd_mul_left_cancel,Nat.gcd_one_left] at he
  exact he

abbrev tau (m : ℕ) : ℝ := m.divisors.card
def layer (m k v U : ℕ) :=
  (Icc 1 U).filter (fun d : ℕ => d % k = v % k ∧ d.Coprime m)

def basic (m : ℕ) (A : ℤ) (Y : ℝ) :=
  tau m * Nat.gcd A.natAbs m * (Y / m) + 3 * tau m ^ 2 * (Real.log (m:ℝ)+1) * Real.sqrt m

end
end WattEnergy

/-! ### GcdCost -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

abbrev gfac (h d : ℕ) : ℝ := Nat.gcd h d

lemma gcd_nn (h d : ℕ) : 0 ≤ gfac h d := Nat.cast_nonneg _

lemma gcd_prod (hh : 1 ≤ h) (s c : ℕ) :
    gfac h (s*c) ≤ gfac h s * gfac h c := by
  have hpos := Nat.gcd_pos_of_pos_left s hh
  have hpos' := Nat.gcd_pos_of_pos_left c hh
  have hd := Nat.gcd_dvd_left h (s*c)
  have h1 := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right h (s*c))
  have h2 := Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left s hd)
    (Nat.gcd_dvd_gcd_of_dvd_left c hd)
  unfold gfac
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hpos hpos') (h1.trans h2)

lemma gcd_sum (hh : 1 ≤ h) (ht : tau h ≤ T) (hc : 0 ≤ C)
    {F : Finset ℕ} (hf : F ⊆ Icc 1 ⌊2*C⌋₊) :
    ∑ d ∈ F, gfac h d ≤ T * (2*C) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => gcd_nn ..)) ?_
  unfold gfac
  simp_rw [Nat.gcd_comm h]
  have ht0 := (Nat.cast_nonneg _).trans ht
  exact (BettinChandee.sum_gcd_Icc_le h hh _).trans
    (mul_le_mul ht (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) ht0)

lemma gcd_sq_sum (hh : 1 ≤ h) (ht : tau h ≤ T) (hs : 0 ≤ S)
    {F : Finset ℕ} (hf : F ⊆ Icc 1 ⌊2*S⌋₊) :
    ∑ d ∈ F, (gfac h d)^2 ≤ 4 * S^2 * T := by
  have hu : ∀ d ∈ F, gfac h d ≤ 2*S := by
    intro d hd
    obtain ⟨hd',hd''⟩ := mem_Icc.mp (hf hd)
    exact (Nat.cast_le.mpr ((Nat.gcd_le_right h hd').trans hd'')).trans (Nat.floor_le (by positivity))
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (gcd_sum hh ht hs hf)
     (by positivity : 0 ≤ 2*S)) (le_of_eq (by ring)))
  rw [mul_sum]
  exact sum_le_sum fun d hd => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu d hd) (gcd_nn ..)

end
end WattEnergy

/-! ### Allowance -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

structure Allowance (X T : ℝ) : Prop where
  one : 1 ≤ T
  divisors : ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ X → tau m ≤ T
  logarithms : ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ X → Real.log (m:ℝ) + 1 ≤ T

lemma Allowance.pos (h : Allowance X T) : 0 < T := lt_of_lt_of_le one_pos h.one

lemma allowance_exists (he : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ Z : ℝ, 1 ≤ Z → ∃ T : ℝ, Allowance (4*Z) T ∧ T^4 = K * Z ^ ε := by
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk,hb⟩ := BettinChandee.divisor_bound _ hd
  let H := k + 1/δ + 1
  have hH : 1 ≤ H := le_add_of_nonneg_left (by positivity)
  refine ⟨H^4 * 4^ε,by have := lt_of_lt_of_le one_pos hH; positivity,fun Z hZ => ?_⟩
  have hZ' : 1 ≤ 4*Z := by linarith
  have h0 := Real.one_le_rpow hZ' hd.le
  have h1 : 1 ≤ H * (4*Z)^δ := one_le_mul_of_one_le_of_one_le hH h0
  refine ⟨H * (4*Z)^δ,⟨h1,?_,?_⟩,?_⟩
  · intro m hm hm'
    exact (hb m hm).trans (mul_le_mul (by unfold H; linarith [one_div_pos.mpr hd] : k ≤ H)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hm' hd.le) (by positivity) (by linarith))
  · intro m hm hm'
    have h := (Real.log_le_rpow_div (Nat.cast_nonneg m) hd).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hm' hd.le) hd.le)
    refine (add_le_add h h0).trans ?_
    rw [div_eq_inv_mul]
    unfold H
    rw [one_div,add_mul,add_mul,one_mul]
    linarith [mul_nonneg hk.le (by linarith : 0 ≤ (4*Z)^δ)]
  · rw [mul_pow,←Real.rpow_mul_natCast (by linarith : 0 ≤ 4*Z),show δ * (↑(4:ℕ):ℝ) = ε by
      unfold δ; norm_num, Real.mul_rpow (by norm_num) (by linarith : 0 ≤ Z),mul_assoc]

end
end WattEnergy

/-! ### Prefix -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee

lemma basic_nonneg (hm : 1 ≤ m) (A : ℤ) (hy : 0 ≤ Y) :
    0 ≤ basic m A Y := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  unfold basic tau
  positivity

theorem unweighted (hm : 1 ≤ m) (hk : 1 ≤ k) (hk' : k.Coprime m)
    (hr : r.Coprime m) (hU : (U:ℝ) ≤ Y) (v : ℕ) (A : ℤ) :
    ‖∑ d ∈ layer m k v U, osc A m r d‖ ≤ basic m A Y := by
  have he : layer m k v U = (Icc 1 U).filter (fun x : ℕ =>
        (x:ℤ) ≡ (v:ℤ) [ZMOD (k:ℤ)] ∧ Nat.Coprime x m) := by
    ext x
    simp only [layer,mem_filter,Int.natCast_modEq_iff]
    rfl
  have hq := incomplete_kloosterman_ap 1 U k m 1 hk hm le_rfl v (A*(invVal r m:ℤ))
  simp only [gcdInfty_eq_one_of_coprime hm hk',hk'.gcd_eq_one,Nat.div_one,
    Int.natAbs_mul,Int.natAbs_natCast,(inv_coprime hm hr).gcd_mul_right_cancel,
    Nat.divisors_one,card_singleton,Nat.cast_one,mul_one,one_mul,div_one,Nat.add_sub_cancel] at hq
  refine le_trans (le_of_eq (congrArg norm (sum_congr he (fun d hd =>
    num_swap hm hr (mem_filter.mp hd).2.2 A)))) (hq.trans ?_)
  unfold basic tau
  refine add_le_add ?_ le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div₀ ((Nat.cast_nonneg U).trans hU) hU (by positivity)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hk))

end
end WattEnergy

/-! ### BasicBound -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

lemma basic_le (ht : Allowance X T) (hc : 0 < C) (hs : 0 < S) (hd : 0 < D)
    (ha : A ≠ 0) (hsc : S*C/12 ≤ (↑(s*c):ℝ)) (hsc' : (↑(s*c):ℝ) ≤ 4*(S*C)) (hu : 4*(S*C) ≤ X) :
    basic (s*c) A (2*D) ≤ (T * gfac A.natAbs s * (24*D/(S*C))) * gfac A.natAbs c +
      6 * T^3 * Real.sqrt (S*C) := by
  let m := s*c
  have hm' : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hsc
  have hm : 1 ≤ m := Nat.cast_pos.mp hm'
  have ht' := ht.divisors _ hm (hsc'.trans hu)
  have ht'' := ht.logarithms _ hm (hsc'.trans hu)
  have ht0 := ht.pos
  refine add_le_add ?_ ?_
  · have h1 := gcd_prod (show 1 ≤ A.natAbs from Int.natAbs_pos.mpr ha) s c
    have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*D) (by positivity) hsc
    refine (mul_le_mul (mul_le_mul ht' h1 (gcd_nn ..) ht0.le) h2 (by positivity)
      (mul_nonneg ht0.le (mul_nonneg (gcd_nn ..) (gcd_nn ..)))).trans_eq ?_
    ring
  · have hln := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
    have hroot : Real.sqrt (m:ℝ) ≤ 2 * Real.sqrt (S*C) := by
      refine (Real.sqrt_le_sqrt hsc').trans_eq ?_
      rw [Real.sqrt_mul (by norm_num)]
      norm_num
    have ht3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 2) (by norm_num : (0:ℝ) ≤ 3)
    refine (mul_le_mul (mul_le_mul ht3 ht'' (by linarith) (by positivity)) hroot
      (by positivity) (by positivity)).trans_eq ?_
    ring

end
end WattEnergy

/-! ### Abel -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

lemma sum_shift (f : ℕ → ℂ) (U : ℕ) :
    ∑ i ∈ range U, f (i+1) = ∑ d ∈ Icc 1 U, f d := by
  induction U with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega : 1 ≤ k+1)]

lemma abel {f : ℝ → ℂ} {z : ℕ → ℂ} {B₀ B₁ : ℝ} (hd : 0 < D)
    (h₁ : 0 ≤ B₁) (ht : 0 ≤ T) (hu : (U:ℝ) ≤ 2 * D)
    (hp : ∀ l ≤ U, ‖∑ i ∈ range l, z i‖ ≤ T)
    (hf : Differentiable ℝ f) (hb : ∀ x, ‖f x‖ ≤ B₀) (hv : ∀ x, ‖deriv f x‖ ≤ B₁ / D) :
    ‖∑ i ∈ range U, f ↑(i+1) * z i‖ ≤ (B₀ + 2 * B₁) * T := by
  have hf' := sum_range_by_parts (fun i : ℕ => f ↑(i+1)) z U
  simp only [smul_eq_mul] at hf'
  rw [hf',add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hb _) (hp U le_rfl) (norm_nonneg _) ((norm_nonneg _).trans (hb 0))
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range (U-1), B₁/D * T := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        refine mul_le_mul ?_ (hp (i+1) (by have := mem_range.mp hi; omega)) (norm_nonneg _) (by positivity)
        have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x) (fun x _ => hv x)
          (convex_univ (𝕜:=ℝ) (E:=ℝ)) (Set.mem_univ (↑(i+1):ℝ)) (Set.mem_univ (↑(i+1+1):ℝ))
        simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left, norm_one,mul_one] using hh
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul,card_range]
        have hc : ((U-1:ℕ):ℝ) ≤ 2*D := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hu
        refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ B₁ / D * T)).trans_eq ?_
        field_simp

end
end WattEnergy

/-! ### Weighted -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def residue (k v : ℕ) (D : ℝ) := (Icc 1 ⌊2*D⌋₊).filter (fun d => d % k = v % k)

def lineSum (m k v r : ℕ) (A : ℤ) (D : ℝ) (f : ℝ → ℂ) :=
  ∑ d ∈ residue k v D, if Nat.Coprime (k*r*d) m then f d * osc A m r d else 0

lemma shift_filter (m k v : ℕ) (f : ℕ → ℂ) (l : ℕ) :
    ∑ i ∈ range l, (if (i+1) % k = v % k ∧ Nat.Coprime (i+1) m then f (i+1) else 0)
      = ∑ d ∈ layer m k v l, f d := by
  rw [layer,sum_filter]
  exact sum_shift (fun d => if d % k = v % k ∧ Nat.Coprime d m then f d else 0) l

theorem weighted (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : 0 < D)
    {f : ℝ → ℂ} {B₀ B₁ : ℝ} (h₀ : 0 ≤ B₀) (h₁ : 0 ≤ B₁)
    (hf : Differentiable ℝ f) (hb : ∀ x, ‖f x‖ ≤ B₀) (hv : ∀ x, ‖deriv f x‖ ≤ B₁ / D)
    (v r : ℕ) (A : ℤ) :
    ‖lineSum m k v r A D f‖ ≤ (B₀ + 2 * B₁) * basic m A (2*D) := by
  have ht := basic_nonneg hm A (by positivity : 0 ≤ 2*D)
  by_cases hh : k.Coprime m ∧ r.Coprime m
  · let z (i : ℕ) := if (i+1) % k = v % k ∧ Nat.Coprime (i+1) m then osc A m r (i+1) else 0
    have hu := Nat.floor_le (show (0:ℝ) ≤ 2*D by positivity)
    have hp : ∀ l ≤ ⌊2*D⌋₊, ‖∑ i ∈ range l, z i‖ ≤ basic m A (2*D) := by
      intro l hl
      unfold z
      rw [shift_filter m k v (osc A m r)]
      exact unweighted hm hk hh.1 hh.2 ((Nat.cast_le.mpr hl).trans hu) v A
    refine le_trans (le_of_eq (congrArg norm ?_)) (abel hd h₁ ht hu hp hf hb hv)
    simp only [z,mul_ite,mul_zero]
    rw [shift_filter m k v (fun d => f d * osc A m r d)]
    simp only [lineSum,residue,layer,sum_filter,Nat.coprime_mul_iff_left,ite_and]
    refine sum_congr rfl (fun d _ => ?_)
    rw [ite_eq_left hh.1,ite_eq_left hh.2]
  · simp only [lineSum,Nat.coprime_mul_iff_left,hh,false_and,ite_false,sum_const_zero,norm_zero]
    positivity

end
end WattEnergy

/-! ### Smooth -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

abbrev Weight := ℝ → ℝ → ℝ → ℝ → ℝ → ℂ
abbrev Coef := ℕ → ℕ → ℕ → ℂ

structure Smooth (C D N R S : ℝ) (B : ℕ → ℝ) (g : Weight) : Prop where
  control : ∀ c n r s : ℝ,
    Differentiable ℝ (fun d => g c d n r s) ∧
    (∀ d, ‖g c d n r s‖ ≤ B 0) ∧
    (∀ d, ‖deriv (fun d => g c d n r s) d‖ ≤ B 1 / D)
  controlN : ∀ c d r s : ℝ,
    Differentiable ℝ (fun n => g c d n r s) ∧
    ∀ n, ‖deriv (fun n => g c d n r s) n‖ ≤ B 1 / N

def OnBox (C D N _R _S : ℝ) (g : Weight) : Prop :=
  ∀ c d n r s : ℝ, (c ≤ C/4 ∨ 2*C < c ∨ d ≤ D/4 ∨ 2*D < d ∨
    n < 1/2 ∨ 3*N < n) → g c d n r s = 0

variable {g : Weight} {W : ℕ → ℝ}

def lineCost (W : ℕ → ℝ) := W 0 + 2 * W 1

theorem Smooth.line (hg : Smooth C D N R S W g) (hw : ∀ j, 0 < W j)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : 0 < D) (c v r n s : ℕ) (A : ℤ) :
    ‖lineSum m k v r A D (fun d => g c d n r s)‖ ≤ lineCost W * basic m A (2*D) := by
  obtain ⟨hf,hb,hv⟩ := hg.control c n r s
  exact weighted hm hk hd (hw 0).le (hw 1).le hf hb hv v r A

end
end WattEnergy

/-! ### Boxes -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def active (k u : ℕ) (C : ℝ) := (residue k u C).filter (fun c : ℕ => C/4 < (c:ℝ))
def band (R : ℝ) := Icc (max 1 ⌊R⌋₊) ⌊2*R⌋₊
def small (N : ℝ) := Icc 1 ⌊N⌋₊

lemma active_sub (k u : ℕ) (C : ℝ) : active k u C ⊆ Icc 1 ⌊2*C⌋₊ :=
  (filter_subset _ _).trans (filter_subset _ _)
lemma band_sub (R : ℝ) : band R ⊆ Icc 1 ⌊2*R⌋₊ := by
  intro r hr
  obtain ⟨hr,hu⟩ := mem_Icc.mp hr
  exact mem_Icc.mpr ⟨by omega,hu⟩

lemma range_card (hc : 0 ≤ C) {F : Finset ℕ} (hf : F ⊆ Icc 1 ⌊C⌋₊) :
    (F.card:ℝ) ≤ C := by
  refine (Nat.cast_le.mpr (card_le_card hf)).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le hc

lemma band_range (hS : 0 < S) (hs : s ∈ band S) : S/3 < s ∧ (s:ℝ) ≤ 2*S := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  have h1 : (1:ℝ) ≤ s := by exact_mod_cast (le_trans (le_max_left 1 ⌊S⌋₊) hl)
  have h2 := (Nat.cast_le (α:=ℝ)).mpr (le_trans (le_max_right 1 ⌊S⌋₊) hl)
  exact ⟨by linarith [Nat.lt_floor_add_one S],(Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

lemma sc_range {u : ℕ} (hC : 0 < C) (hS : 0 < S) (hs : s ∈ band S)
    (hc : c ∈ active k u C) :
    S*C/12 ≤ (↑(s*c):ℝ) ∧ (↑(s*c):ℝ) ≤ 4*(S*C) := by
  obtain ⟨hl,hh⟩ := band_range hS hs
  have hc₁ := (mem_filter.mp hc).2
  have hc₂ : (c:ℝ) ≤ 2*C :=
    (Nat.cast_le.mpr (mem_Icc.mp (active_sub k u C hc)).2).trans (Nat.floor_le (by positivity))
  rw [Nat.cast_mul]
  exact ⟨(le_of_eq (by ring)).trans (mul_le_mul hl.le hc₁.le (by positivity) (Nat.cast_nonneg _)),
    (mul_le_mul hh hc₂ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)⟩

end
end WattEnergy

/-! ### CSum -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def cost (C D S : ℝ) (h s : ℕ) := D/S * gfac h s + C * Real.sqrt (S*C)

lemma cost_nn (hc : 0 < C) (hd : 0 < D) (hs : 0 < S) (h s : ℕ) :
    0 ≤ cost C D S h s := by
  unfold cost gfac
  positivity

lemma basic_sum_le (ht : Allowance X T) (hc : 0 < C) (hs : 0 < S) (hd : 0 < D)
    (ha : A ≠ 0) (hA : (A.natAbs:ℝ) ≤ X) (hsc : 4*(S*C) ≤ X) (hsm : s ∈ band S)
    (k u : ℕ) :
    ∑ c ∈ active k u C, basic (s*c) A (2*D) ≤ 48 * T^3 * cost C D S A.natAbs s := by
  have ha' : 1 ≤ A.natAbs := Int.natAbs_pos.mpr ha
  have ht0 := ht.pos
  have hcard := range_card (by positivity : 0 ≤ 2*C) (active_sub k u C)
  have hg := gcd_sum ha' (ht.divisors _ ha' hA) hc.le (active_sub k u C)
  have h1 := gcd_nn A.natAbs s
  calc
    _ ≤ ∑ c ∈ active k u C, ((T * gfac A.natAbs s * (24*D/(S*C))) * gfac A.natAbs c +
      6 * T^3 * Real.sqrt (S*C)) := by
        refine sum_le_sum fun c h => ?_
        obtain ⟨hl,hu⟩ := sc_range hc hs hsm h
        exact basic_le ht hc hs hd ha hl hu hsc
    _ ≤ T * gfac A.natAbs s * (24*D/(S*C)) * (T*(2*C)) + 2*C * (6*T^3 * Real.sqrt (S*C)) := by
        rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
          (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = 48*T^2 * (D/S * gfac A.natAbs s) + 12*T^3 * (C*Real.sqrt (S*C)) := by
        field_simp
        ring
    _ ≤ _ := by
        rw [cost,mul_add]
        have ht2 := pow_le_pow_right₀ ht.one (by decide : 2 ≤ 3)
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg T] : 48*T^2 ≤ 48*T^3)
          (by positivity)) (mul_le_mul_of_nonneg_right (by linarith [show 0 < T^3 by positivity]) (by positivity))

end
end WattEnergy

/-! ### CostSquare -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

lemma cost_sq_sum (ht : Allowance X T) (hc : 0 < C) (hs : 0 < S) (hd : 0 < D)
    (ha : 1 ≤ h) (hA : (h:ℝ) ≤ X) :
    ∑ s ∈ band S, cost C D S h s ^ 2 ≤ 8 * T * (D^2 + C^3 * S^2) := by
  have hg := gcd_sq_sum ha (ht.divisors _ ha hA) hs.le (band_sub S)
  have hcard := range_card (by positivity : 0 ≤ 2*S) (band_sub S)
  calc
    _ ≤ ∑ s ∈ band S, (2*(D/S)^2 * gfac h s ^2 + 2*C^2*(S*C)) := by
      refine sum_le_sum fun s _ => ?_
      rw [cost]
      have hroot := Real.sq_sqrt (show 0 ≤ S*C by positivity)
      nlinarith only [sq_nonneg (D/S * gfac h s - C * Real.sqrt (S*C)),
        congrArg (fun x => C^2*x) hroot]
    _ ≤ 2*(D/S)^2 * (4*S^2*T) + 2*S*(2*C^2*(S*C)) := by
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
        (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = 8*T*D^2 + 4*(C^3*S^2) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [ht.one]) (by positivity))

end
end WattEnergy

/-! ### Kernel -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def kernel (C D : ℝ) (a : ℤ) (k u v : ℕ) (g : Weight) (n r s : ℕ) :=
  ∑ c ∈ residue k u C, lineSum (s*c) k v r (a*n) D (fun d => g c d n r s)

variable {W : ℕ → ℝ} {g : Weight}

lemma lineCost_pos (hw : ∀ j, 0 < W j) : 0 < lineCost W := add_pos (hw 0) (mul_pos (by norm_num) (hw 1))

lemma kernel_active (hbox : OnBox C D N R S g) (a : ℤ) (k u v n r s : ℕ) :
    kernel C D a k u v g n r s =
    ∑ c ∈ active k u C, lineSum (s*c) k v r (a*n) D (fun d => g c d n r s) := by
  unfold kernel active
  symm
  refine sum_subset (filter_subset _ _) (fun c hc h => ?_)
  have hl : (c:ℝ) ≤ C/4 := le_of_not_gt (fun he => h (mem_filter.mpr ⟨hc,he⟩))
  simp only [lineSum,hbox c _ n r s (.inl hl),zero_mul,ite_self,sum_const_zero]

lemma kernel_le (ht : Allowance X T) (hc : 0 < C) (hs : 0 < S) (hd : 0 < D)
    (ha : a*n ≠ 0) (hA : ((a*n:ℤ).natAbs:ℝ) ≤ X) (hsc : 4*(S*C) ≤ X)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hsm : s ∈ band S) (hk : 1 ≤ k) (u v r : ℕ) :
    ‖kernel C D a k u v g n r s‖ ≤
      (lineCost W * (48 * T^3)) * cost C D S (a*n:ℤ).natAbs s := by
  rw [kernel_active hbox,mul_assoc (lineCost W)]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (basic_sum_le ht hc hs hd ha hA hsc hsm k u) (lineCost_pos hw).le))
  rw [mul_sum]
  refine sum_le_sum fun c h => ?_
  have hm : 1 ≤ s*c := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (sc_range hc hs hsm h).1)
  exact hg.line hw hm hk hd c v r n s (a*n)

end
end WattEnergy

/-! ### Cauchy -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def energy (N R S : ℝ) (b : Coef) :=
  ∑ n ∈ small N, ∑ r ∈ band R, ∑ s ∈ band S, ‖b n r s‖ ^ 2

lemma energy_nn (N R S : ℝ) (b : Coef) : 0 ≤ energy N R S b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma norm_sq_le {ι : Type} (F : Finset ι) (b z : ι → ℂ) :
    ‖∑ i ∈ F, b i * z i‖ ^ 2 ≤ (∑ i ∈ F, ‖b i‖ ^ 2) * ∑ i ∈ F, ‖z i‖ ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq F (fun i => ‖b i‖) (fun i => ‖z i‖)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact hc

lemma scalar_le (N R S : ℝ) (b z : Coef) :
    ‖∑ n ∈ small N, ∑ r ∈ band R, ∑ s ∈ band S, b n r s * z n r s‖ ^ 2 ≤
      energy N R S b * energy N R S z := by
  have h := norm_sq_le ((small N) ×ˢ (band R) ×ˢ (band S))
    (fun i => b i.1 i.2.1 i.2.2) (fun i => z i.1 i.2.1 i.2.2)
  simpa only [sum_product,energy] using h

end
end WattEnergy

/-! ### Scale -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def scale (C D N R S : ℝ) (a : ℤ) (k : ℕ) := (a.natAbs:ℝ)*k*C*D*N*R*S

structure Params (C D N R S : ℝ) (a : ℤ) (k : ℕ) : Prop where
  hc : 1 ≤ C
  hd : 1 ≤ D
  hn : 1 ≤ N
  hr : 1 ≤ R
  hs : 1 ≤ S
  ha : a ≠ 0
  hk : 1 ≤ k

variable (e : Params C D N R S a k)
include e

lemma Params.basic :
    0 < C ∧ 0 < D ∧ 0 < N ∧ 0 < R ∧ 0 < S ∧ 1 ≤ (a.natAbs:ℝ) ∧ 1 ≤ (k:ℝ) := by
  refine ⟨one_pos.trans_le e.hc, one_pos.trans_le e.hd,one_pos.trans_le e.hn,
    one_pos.trans_le e.hr,one_pos.trans_le e.hs,?_,by exact_mod_cast e.hk⟩
  exact_mod_cast (show 1 ≤ a.natAbs from Int.natAbs_pos.mpr e.ha)

lemma Params.scale_lower :
    1 ≤ scale C D N R S a k ∧
    4*(S*C) ≤ 4*scale C D N R S a k ∧ (a.natAbs:ℝ)*N ≤ 4*scale C D N R S a k := by
  obtain ⟨_,_,_,_,_,ha,hk⟩ := e.basic
  have hc := e.hc
  have hd := e.hd
  have hn := e.hn
  have hr := e.hr
  have hs := e.hs
  unfold scale
  refine ⟨?_,?_,?_⟩
  · repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le
  · rw [show (a.natAbs:ℝ)*k*C*D*N*R*S = S*C*((a.natAbs:ℝ)*k*D*N*R) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
    refine le_mul_of_one_le_right (by positivity) ?_
    repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le
  · rw [show 4*((a.natAbs:ℝ)*k*C*D*N*R*S) = (a.natAbs:ℝ)*N*(4*k*C*D*R*S) by ring]
    refine le_mul_of_one_le_right (by positivity) ?_
    repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le
    norm_num

lemma Params.numerator (hn : n ∈ small N) :
    (a*n:ℤ) ≠ 0 ∧ ((a*n:ℤ).natAbs:ℝ) ≤ 4*scale C D N R S a k := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hn' := (Nat.cast_le.mpr hu).trans (Nat.floor_le (zero_le_one.trans e.hn))
  refine ⟨mul_ne_zero e.ha (by exact_mod_cast (by omega : n ≠ 0)),?_⟩
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg _)).trans e.scale_lower.2.2

end
end WattEnergy

/-! ### KernelSquare -/

namespace WattEnergy
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {W : ℕ → ℝ} {g : Weight} {u : ℕ}

lemma kernel_sq_sum (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hn : n ∈ small N) (u v r : ℕ) :
    ∑ s ∈ band S, ‖kernel C D a k u v g n r s‖^2 ≤
      (lineCost W * (48 * T^3))^2 * (8 * T * (D^2 + C^3 * S^2)) := by
  obtain ⟨hc,hd,_,_,hs,_⟩ := e.basic
  obtain ⟨ha,hA⟩ := e.numerator hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (cost_sq_sum ht hc hs hd (Int.natAbs_pos.mpr ha) hA) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun s h => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (kernel_le ht hc hs hd ha hA
    e.scale_lower.2.1 hg hbox hw h e.hk u v r) 2

lemma upper_sum {F : Finset ℕ} {f : ℕ → ℝ} (hF : (F.card:ℝ) ≤ X)
    (hY : 0 ≤ Y) (h : ∀ i ∈ F, f i ≤ Y) :
    ∑ i ∈ F, f i ≤ X * Y := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hF hY

def expense (C D N R S : ℝ) := N * R * (D^2 + C^3*S^2)

theorem kernel_energy (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (u v : ℕ) :
    energy N R S (kernel C D a k u v g) ≤
      (192 * lineCost W * T^4)^2 * expense C D N R S := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht0 := ht.pos
  have ht1 := ht.one
  have h := range_card hn.le (Subset.rfl : small N ⊆ Icc 1 ⌊N⌋₊)
  have h' := range_card (by positivity : 0 ≤ 2*R) (band_sub R)
  have hp : 0 ≤ (lineCost W * (48 * T^3))^2 * (8 * T * (D^2 + C^3*S^2)) := by positivity
  refine (upper_sum h (mul_nonneg (by positivity : 0 ≤ 2*R) hp)
    (fun n hnn => upper_sum h' hp (fun r _ => kernel_sq_sum e ht hg hbox hw hnn u v r))).trans ?_
  unfold expense
  refine (le_mul_of_one_le_right (by positivity) ht1).trans_eq ?_
  ring

end
end WattEnergy

/-! ### RowSparse -/

/-! The gcd in a bilinear estimate with sparse frequencies. -/

noncomputable section
namespace MovingPlane
open WattEnergy Finset

lemma gcd_symm (x y : ℕ) : gfac x y = gfac y x := by rw [gfac,gfac,Nat.gcd_comm]

lemma root_gcd (x y : ℕ) (hx : 0 < x) : 1 ≤ Real.sqrt (gfac x y) := by
  apply Real.one_le_sqrt.mpr
  unfold gfac
  exact_mod_cast Nat.gcd_pos_of_pos_left y hx

namespace Batch
variable {U : Strip} {i : Bool} (a : Batch U i)

def Sparse (A : ℕ) (M : ℝ) := ∀ m ∈ a.S,
  1 ≤ m ∧ (m:ℝ) ≤ M ∧ (a.ν m).natAbs = A*m

def total := ∑ m ∈ a.S, a.K m
def weighted (n : ℕ) := ∑ m ∈ a.S, a.K m * Real.sqrt (gfac n (a.ν m).natAbs)

lemma total_nn : 0 ≤ a.total := sum_nonneg fun m hm => (a.good m hm).nn
lemma weighted_nn (n : ℕ) : 0 ≤ a.weighted n := sum_nonneg fun m hm =>
  mul_nonneg (a.good m hm).nn (Real.sqrt_nonneg _)

variable {a} {M T : ℝ} {A n : ℕ}

lemma Sparse.subset (hs : a.Sparse A M) : a.S ⊆ Icc 1 ⌊M⌋₊ :=
  fun m hm => mem_Icc.mpr ⟨(hs m hm).1,Nat.le_floor (hs m hm).2.1⟩

lemma Sparse.ordinary (hs : a.Sparse A M) (hM : 0 ≤ M) :
    a.total ^ 2 ≤ a.power * M := by
  have hc : (a.S.card:ℝ) ≤ M :=
    (Nat.cast_le.mpr ((card_le_card hs.subset).trans (by simp))).trans
      (Nat.floor_le hM)
  rw [mul_comm a.power]
  exact (sq_sum_le_card_mul_sum_sq (s:=a.S) (f:=a.K)).trans
    (mul_le_mul_of_nonneg_right hc a.nn)

lemma Sparse.gcd (hs : a.Sparse A M) (hM : 0 ≤ M)
    (hn : 0 < n) (ht : tau n ≤ T) :
    ∑ m ∈ a.S, gfac n (a.ν m).natAbs ≤ gfac n A * (T*M) := by
  have hg : ∑ m ∈ a.S, gfac n m ≤ T*M := by
    simpa only [mul_div_cancel₀ M (two_ne_zero : (2:ℝ) ≠ 0),mul_div_cancel₀]
      using gcd_sum hn ht (show 0 ≤ M/2 by positivity)
        (F:=a.S) (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hs.subset)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (gcd_nn ..))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [(hs m hm).2.2]
  exact gcd_prod hn ..

lemma Sparse.bilinear (hs : a.Sparse A M) (hM : 0 ≤ M) (hn : 0 < n)
    (ht : tau n ≤ T) (ht' : 1 ≤ T) :
    a.total * a.weighted n ≤ T * Real.sqrt (gfac n A) * M * a.power := by
  have ha := a.nn
  have hp : 0 < T := one_pos.trans_le ht'
  have hc := sum_mul_sq_le_sq_mul_sq a.S a.K (fun m => Real.sqrt (gfac n (a.ν m).natAbs))
  simp only [Real.sq_sqrt (gcd_nn _ _)] at hc
  have h₁ : a.weighted n ^ 2 ≤ a.power * (gfac n A * (T*M)) :=
    hc.trans (mul_le_mul_of_nonneg_left (hs.gcd hM hn ht) ha)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ a.power * M * (a.power * (gfac n A * (T*M))) :=
      mul_le_mul (hs.ordinary hM) h₁ (sq_nonneg _) (mul_nonneg ha hM)
    _ ≤ a.power * M * (a.power * (gfac n A * (T^2*M))) := by
      have := gcd_nn n A
      gcongr
      exact le_self_pow₀ ht' (by decide)
    _ = _ := by
      simp only [mul_pow,Real.sq_sqrt (gcd_nn _ _)]
      ring

end Batch
end MovingPlane
end

/-! ### RowDivisors -/

/-! Average the gcd with the sparse multiplier over the allowed denominators. -/

noncomputable section
namespace MovingPlane
open WattEnergy Finset

variable {A : ℕ} {X T D : ℝ}

lemma root_average (ht : Allowance X T) (hD : 0 ≤ D) (hx : D ≤ X)
    (ha : 0 < A) (hA : (A:ℝ) ≤ X) :
    (∑ v ∈ Icc 1 ⌊D⌋₊, Real.sqrt (gfac A v) / Real.sqrt v) ≤ T * Real.sqrt D := by
  have hh : (∑ v ∈ Icc 1 ⌊D⌋₊, ((v:ℝ)⁻¹)) ≤ T := by
    by_cases hd : 1 ≤ ⌊D⌋₊
    · have he := harmonic_le_one_add_log ⌊D⌋₊
      rw [harmonic_eq_sum_Icc,Rat.cast_sum,add_comm] at he
      simp only [Rat.cast_inv,Rat.cast_natCast] at he
      exact he.trans (ht.logarithms _ hd ((Nat.floor_le hD).trans hx))
    rw [Icc_eq_empty_of_lt (not_le.mp hd),sum_empty]
    exact ht.pos.le
  have hg : ∑ v ∈ Icc 1 ⌊D⌋₊, gfac A v ≤ T*D := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
      using gcd_sum ha (ht.divisors _ ha hA) (show 0 ≤ D/2 by positivity)
        (F:=Icc 1 ⌊D⌋₊) (by rw [mul_div_cancel₀ _ two_ne_zero])
  have hp := ht.pos
  apply le_of_sq_le_sq _ (by positivity)
  have hc := sum_mul_sq_le_sq_mul_sq (Icc 1 ⌊D⌋₊) (fun v => Real.sqrt (gfac A v))
    (fun v => (Real.sqrt v)⁻¹)
  simp only [Real.sq_sqrt (gcd_nn _ _),inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),←div_eq_mul_inv] at hc
  exact hc.trans ((mul_le_mul hg hh (sum_nonneg (fun _ _ => by positivity))
    (mul_nonneg hp.le hD)).trans_eq (by rw [mul_pow,Real.sq_sqrt hD]; ring))

namespace Level
variable (L : Level) (U : Strip)

lemma depth_le : L.depth U ≤ 4*U.area :=
  div_le_self (by have := U.area_pos; positivity) (by exact_mod_cast L.qp)

lemma denom_average (ht : Allowance X T) (hx : 4*U.area ≤ X)
    (ha : 0 < A) (hA : (A:ℝ) ≤ X) :
    (∑ v ∈ L.rows U, Real.sqrt (gfac (L.q*v) A) / Real.sqrt (L.size v)) ≤
      2*T * Real.sqrt (gfac L.q A) * Real.sqrt U.area / L.q := by
  have hq : 0 < (L.q:ℝ) := by exact_mod_cast L.qp
  have he := root_average ht (L.depth_pos U).le ((L.depth_le U).trans hx) ha hA
  calc
    _ ≤ (Real.sqrt (gfac L.q A)/Real.sqrt L.q) * (∑ v ∈ L.rows U,
        Real.sqrt (gfac A v)/Real.sqrt v) := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [size,Nat.cast_mul,Real.sqrt_mul hq.le,div_mul_div_comm,gcd_symm (L.q*v),gcd_symm L.q,
        ←Real.sqrt_mul (gcd_nn A L.q)]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (gcd_prod ha L.q v)) (by positivity)
    _ ≤ (Real.sqrt (gfac L.q A)/Real.sqrt L.q) * (T * Real.sqrt (L.depth U)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [depth,Real.sqrt_div (by have := U.area_pos; positivity),Real.sqrt_mul (by norm_num),
        show Real.sqrt 4=2 by norm_num,←mul_div_assoc,div_mul_div_comm]
      have h : Real.sqrt L.q * Real.sqrt L.q = L.q := Real.mul_self_sqrt hq.le
      rw [h]
      ring

end Level
end MovingPlane
end

/-! ### RowWeilMass -/

/-! Product of the coefficient masses after the sharp determinant cut. -/

noncomputable section
namespace MovingPlane
open WattEnergy Finset MeasureTheory

namespace Column

variable {U : Strip} {i : Bool} {F H : Amplitude} {K L : ℝ} {J : Column}

theorem weighted_mass (hr : J.R=1) (hf : U.Good i F K) (hh : U.Good i H L) (m d : ℤ) :
    ‖(((J.c^2)⁻¹:ℝ):ℂ) * (J.kloosterman m d * ∫ y, J.smooth i i m d F H y)‖ ≤
    60*U.area*tau J.n/Real.sqrt J.n * (K * (L*Real.sqrt (gfac J.n d.natAbs))) := by
  have hw := weil hr m d
  have ha := J.smooth_mass hf hh m d
  have hp := J.cp
  have he : J.c = J.n := by simp [c,T,hr]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hw ha (norm_nonneg _) (by positivity))
    (by positivity)).trans_eq ?_
  have hn : 0 < (J.n:ℝ) := by exact_mod_cast J.hn
  rw [he,tau,gfac]
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

end Column

namespace Batch

variable {U : Strip} {i : Bool} (a : Batch U i)
variable (L : Level) (t : ZMod L.k) {B : ℝ} {n : ℕ}

theorem slice_weighted (hB : U.cover ≤ B) (hn : 0 < n) (hd : L.q ∣ n) :
    ‖(L.window t B).slice i i n a.signal a.signal‖ ≤
    60*U.area*tau n/Real.sqrt n * (a.total * a.weighted n) := by
  conv_lhs => rw [←Level.diagonal_c hn hd,a.formula a L t hB hB (Level.diagonal_id t i hn hd)]
  refine (norm_sum_le ..).trans ?_
  rw [total,sum_mul,mul_sum]
  refine sum_le_sum fun m hm => (norm_sum_le ..).trans ?_
  rw [weighted,mul_sum,mul_sum]
  refine sum_le_sum fun d hd' => ?_
  exact Column.weighted_mass (J:=L.diagonal hn hd) rfl (a.good m hm) (a.good d hd') _ _

variable {a} {X M T : ℝ} {A : ℕ}

theorem Sparse.slice (hs : a.Sparse A M) (hM : 0 ≤ M) (hB : U.cover ≤ B)
    (ht : Allowance X T) (hn : 0 < n) (hd : L.q ∣ n) (hx : (n:ℝ) ≤ X) :
    ‖(L.window t B).slice i i n a.signal a.signal‖ ≤
    60*U.area*T^2*M*a.power * (Real.sqrt (gfac n A) / Real.sqrt n) := by
  have hτ := ht.divisors _ hn hx
  have hU := U.area_pos
  have hp := ht.pos
  refine (a.slice_weighted L t hB hn hd).trans ?_
  refine (mul_le_mul (show 60*U.area*tau n/Real.sqrt n ≤ 60*U.area*T/Real.sqrt n by gcongr)
    (hs.bilinear hM hn hτ ht.one) (mul_nonneg a.total_nn (a.weighted_nn n))
    (by positivity)).trans_eq ?_
  ring

end Batch
end MovingPlane
end

/-! ### RowSieve -/

/-! Direct frame sieve at a congruence level, with a second option for sparse indices. -/

noncomputable section
namespace MovingPlane
open WattEnergy Finset MeasureTheory

namespace Strip
def cost (U : Strip) (L : Level) (A : ℕ) (M : ℝ) :=
  1 + min (U.area/L.q) (M*Real.sqrt (gfac L.q A)*Real.sqrt U.area/L.q)

lemma cost_one (U : Strip) (L : Level) (A : ℕ) {M : ℝ} (hm : 0 ≤ M) : 1 ≤ U.cost L A M := by
  have := U.area_pos
  unfold cost
  exact le_add_of_nonneg_right (le_min (by positivity) (by positivity))

end Strip

namespace Batch
variable {U V : Strip} {i j : Bool} {a : Batch U i} {b : Batch V j}
variable (L : Level) (t : ZMod L.k) {B X T M N : ℝ} {A D : ℕ}

theorem Sparse.off (hs : a.Sparse A M) (hM : 0 ≤ M) (hB : U.cover ≤ B)
    (ht : Allowance X T) (ha : 0 < A) (hA : (A:ℝ) ≤ X) (hx : 4*U.area ≤ X) :
    (∑ v ∈ L.rows U, ‖(L.window t B).slice i i (L.size v) a.signal a.signal‖) ≤
    120*U.area*T^3*a.power*(M*Real.sqrt (gfac L.q A)*Real.sqrt U.area/L.q) := by
  have hp := ht.pos
  have hn := a.nn
  have hu := U.area_pos
  have he := mul_le_mul_of_nonneg_left (L.denom_average U ht hx ha hA)
    (show 0 ≤ 60*U.area*T^2*M*a.power by positivity)
  refine le_trans ?_ (he.trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun v hv => hs.slice L t hM hB ht
    (Nat.mul_pos L.qp (mem_Icc.mp hv).1) (dvd_mul_right ..) ((L.row_small U hv).trans hx)

theorem Sparse.sieve (hs : a.Sparse A M) (hM : 0 ≤ M) (hB : U.cover ≤ B)
    (ht : Allowance X T) (ha : 0 < A) (hA : (A:ℝ) ≤ X) (hx : 4*U.area ≤ X) :
    ‖(L.window t B).corr i i a.signal a.signal‖ ≤
      720*U.area*T^3*a.power*U.cost L A M := by
  have hp := ht.pos
  have hn := a.nn
  have hu := U.area_pos
  have he : 1 ≤ T^3 := one_le_pow₀ ht.one
  rw [Strip.cost,←min_add_add_left, mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · refine (a.trivial L t hB).trans ?_
    have hw := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 720*U.area*(1+U.area/L.q)*a.power by positivity)
    linarith only [hw]
  refine (a.positive L t hB).trans ?_
  have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ U.area*a.power by positivity)
  have hv := hs.off L t hM hB ht ha hA hx
  have hh : 0 ≤ U.area * T^3 * a.power * (M * Real.sqrt (gfac L.q A) * Real.sqrt U.area / L.q) :=
    by positivity
  linarith only [hw,hv,hh,mul_nonneg hu.le hn]

theorem sparse_pair (hs : a.Sparse A M) (hv : b.Sparse D N)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : U.cover ≤ B) (hC : V.cover ≤ B)
    (ht : Allowance X T) (ha : 0 < A) (hA : (A:ℝ) ≤ X) (hx : 4*U.area ≤ X)
    (hd : 0 < D) (hD : (D:ℝ) ≤ X) (hy : 4*V.area ≤ X) :
    ‖(L.window t B).corr i j a.signal b.signal‖^2 ≤
      (720*T^3)^2*(U.area*V.area)*(a.power*b.power)*(U.cost L A M*V.cost L D N) := by
  have h₁ := hs.sieve L t hM hB ht ha hA hx
  have h₂ := hv.sieve L t hN hC ht hd hD hy
  exact (Room.cauchy_sq (a.packet hB L t) (b.packet hC L t) i j).trans
    ((mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq (by ring))

end Batch
end MovingPlane
end
