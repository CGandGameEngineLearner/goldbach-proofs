import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Trace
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

/-! ### Statement -/

/-! The scales and test functions of the multiplicative sum. -/

noncomputable section
namespace WattSum
open Finset
open scoped Classical

structure Box where
  R : ℝ
  S : ℝ
  U : ℝ
  V : ℝ
  C : ℝ
  D : ℝ
  hr : 1 ≤ R
  hs : 1 ≤ S
  hu : 1 ≤ U
  hv : 1 ≤ V
  hc : 1 ≤ C
  hd : 1 ≤ D

abbrev Table := ℕ → ℕ → ℂ
abbrev Test := ℕ → ℕ → ℝ → ℝ → ℝ → ℂ

def Supported (ψ : ℝ → ℂ) : Prop :=
  (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ t = 0)

def Regular (B : ℕ → ℝ) (ψ : ℝ → ℂ) : Prop :=
  (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ) ∧
  ∀ t : ℝ, ‖iteratedDeriv j ψ t‖ ≤ B j)

def InBox (Φ : Test) : Prop :=
  (∀ r s : ℕ, ∀ x y z : ℝ,
  (x < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < x ∨
   y < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < y ∨
   z < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < z) → Φ r s x y z = 0)

def Mixed (B : ℕ → ℝ) (Φ : Test) : Prop :=
  (let Φ₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
   fun r s j₃ x y z => iteratedDeriv j₃ (fun z' => Φ r s x y z') z;
 let Φ₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
   fun r s j₂ j₃ x y z => iteratedDeriv j₂ (fun y' => Φ₃ r s j₃ x y' z) y;
 let Φ₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
   fun r s j₁ j₂ j₃ x y z => iteratedDeriv j₁ (fun x' => Φ₂ r s j₂ j₃ x' y z) x;
 (∀ r s j₃ x y, Differentiable ℝ (fun z => Φ₃ r s j₃ x y z)) ∧
 (∀ r s j₂ j₃ x z, Differentiable ℝ (fun y => Φ₂ r s j₂ j₃ x y z)) ∧
 (∀ r s j₁ j₂ j₃ y z, Differentiable ℝ (fun x => Φ₁ r s j₁ j₂ j₃ x y z)) ∧
 (∀ r s j₁ j₂ j₃,
   Continuous (fun p : ℝ × ℝ × ℝ => Φ₁ r s j₁ j₂ j₃ p.1 p.2.1 p.2.2) ∧
   ∀ x y z : ℝ, ‖Φ₁ r s j₁ j₂ j₃ x y z‖ ≤ B (j₁ + j₂ + j₃)))

structure Data (B : ℕ → ℝ) where
  sign : ℤ
  hs : sign = 1 ∨ sign = -1
  left : ℝ → ℂ
  right : ℝ → ℂ
  test : Test
  hl : Supported left
  hr : Supported right
  rl : Regular B left
  rr : Regular B right
  ht : InBox test
  mixedBound : Mixed B test

variable {B : ℕ → ℝ}

namespace Box
variable (p : Box)

def N := p.U * p.V
def X := p.R * p.S * p.U * p.V * p.C * p.D

lemma hN : 1 ≤ p.N := one_le_mul_of_one_le_of_one_le p.hu p.hv
lemma hX : 1 ≤ p.X := by
  unfold X
  repeat' first | exact p.hr | exact p.hs | exact p.hu | exact p.hv | exact p.hc | exact p.hd | apply one_le_mul_of_one_le_of_one_le

lemma rp : 0 < p.R := one_pos.trans_le p.hr
lemma sp : 0 < p.S := one_pos.trans_le p.hs
lemma up : 0 < p.U := one_pos.trans_le p.hu
lemma vp : 0 < p.V := one_pos.trans_le p.hv
lemma cp : 0 < p.C := one_pos.trans_le p.hc
lemma dp : 0 < p.D := one_pos.trans_le p.hd
lemma np : 0 < p.N := one_pos.trans_le p.hN
lemma xp : 0 < p.X := one_pos.trans_le p.hX

def Y := max (1:ℝ) ((p.R * p.S)^2 / (p.N^((3:ℝ)/2)))
def penalty := (1 + p.C^2 / (p.R^2 * p.S * p.Y)) ^ ((7:ℝ)/32)
def budget :=
  p.D ^ 2 * p.N * p.R + p.penalty * p.C * p.S * (p.C + p.D * p.R) * (p.R * p.S + p.N)

lemma oneY : 1 ≤ p.Y := le_max_left ..
lemma onePenalty : 1 ≤ p.penalty := by
  have := p.sp
  have hy := one_pos.trans_le p.oneY
  exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)

lemma budget_pos : 0 < p.budget := by
  have := p.cp
  have h₁ := p.dp
  have h₂ := p.sp
  have h₃ := p.rp
  have h₄ := p.np
  have h₅ := one_pos.trans_le p.onePenalty
  unfold budget
  positivity

def rows := Icc ⌊p.R⌋₊ ⌊2*p.R⌋₊
def cols (r : ℕ) := (Icc ⌊p.S⌋₊ ⌊2*p.S⌋₊).filter (fun s : ℕ => Nat.Coprime r s)

def mass (w : Table) := ∑ r ∈ p.rows, ∑ s ∈ p.cols r, ‖w r s‖^2
lemma mass_nn (w : Table) : 0 ≤ p.mass w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

def gamma (a : Data B) (n : ℕ) :=
  ∑ u ∈ n.divisors, a.left ((u:ℝ) / p.U) * a.right (((n/u:ℕ):ℝ) / p.V)

def inner (a : Data B) (n r s : ℕ) :=
  ∑ c ∈ Icc 1 ⌊3*p.C⌋₊,
    ∑ d ∈ (Icc 1 ⌊3*p.D⌋₊).filter (fun d : ℕ => Nat.Coprime (r*d) (s*c)),
      a.test r s ((n:ℝ)/p.N) ((d:ℝ)/p.D) ((c:ℝ)/p.C) *
        WattEnergy.osc (a.sign*n) (s*c) r d

def entry (a : Data B) (r s : ℕ) :=
  ∑ n ∈ Icc 1 ⌊3*p.U*p.V⌋₊, p.gamma a n * p.inner a n r s

def form (a : Data B) (w : Table) :=
  ∑ r ∈ p.rows, ∑ s ∈ p.cols r, w r s * p.entry a r s

def bound (K ε : ℝ) (a : Data B) (w : Table) : Prop :=
  ‖p.form a w‖ ≤ K * p.X^ε * Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt p.budget

end Box

def Estimate (P : Box → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ → ℝ, (∀ j, 0 < B j) →
  ∃ K : ℝ, 0 < K ∧ ∀ p : Box, P p → ∀ a : Data B, ∀ w : Table, p.bound K ε a w

def Issued : Prop :=
  letI := Classical.propDecidable;
  ∀ (ε : ℝ), 0 < ε →
    ∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 < B j) →
    ∃ C_bound : ℝ, 0 < C_bound ∧
      ∀ (R S N₁ N₂ C D : ℝ),
        1 ≤ R → 1 ≤ S → 1 ≤ N₁ → 1 ≤ N₂ → 1 ≤ C → 1 ≤ D →
        ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
        ∀ (w : ℕ → ℕ → ℂ) (ψ₁ ψ₂ : ℝ → ℂ) (Φ : ℕ → ℕ → ℝ → ℝ → ℝ → ℂ),
          (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ₁ t = 0) →
          (∀ t : ℝ, (t < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < t) → ψ₂ t = 0) →
          (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ₁) ∧
            ∀ t : ℝ, ‖iteratedDeriv j ψ₁ t‖ ≤ B j) →
          (∀ j : ℕ, Differentiable ℝ (iteratedDeriv j ψ₂) ∧
            ∀ t : ℝ, ‖iteratedDeriv j ψ₂ t‖ ≤ B j) →
          (∀ r s : ℕ, ∀ x y z : ℝ,
            (x < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < x ∨
             y < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < y ∨
             z < (1 : ℝ) / 2 ∨ (5 : ℝ) / 2 < z) → Φ r s x y z = 0) →
          (let Φ₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
             fun r s j₃ x y z => iteratedDeriv j₃ (fun z' => Φ r s x y z') z;
           let Φ₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
             fun r s j₂ j₃ x y z => iteratedDeriv j₂ (fun y' => Φ₃ r s j₃ x y' z) y;
           let Φ₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ :=
             fun r s j₁ j₂ j₃ x y z => iteratedDeriv j₁ (fun x' => Φ₂ r s j₂ j₃ x' y z) x;
           (∀ r s j₃ x y, Differentiable ℝ (fun z => Φ₃ r s j₃ x y z)) ∧
           (∀ r s j₂ j₃ x z, Differentiable ℝ (fun y => Φ₂ r s j₂ j₃ x y z)) ∧
           (∀ r s j₁ j₂ j₃ y z, Differentiable ℝ (fun x => Φ₁ r s j₁ j₂ j₃ x y z)) ∧
           (∀ r s j₁ j₂ j₃,
             Continuous (fun p : ℝ × ℝ × ℝ => Φ₁ r s j₁ j₂ j₃ p.1 p.2.1 p.2.2) ∧
             ∀ x y z : ℝ, ‖Φ₁ r s j₁ j₂ j₃ x y z‖ ≤ B (j₁ + j₂ + j₃))) →
          (let γ : ℕ → ℂ := fun n =>
             ∑ u ∈ n.divisors, ψ₁ ((u : ℝ) / N₁) * ψ₂ (((n / u : ℕ) : ℝ) / N₂);
           ‖∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
             ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
               w r s *
                 ∑ n ∈ Finset.Icc 1 ⌊3 * N₁ * N₂⌋₊,
                   γ n *
                     ∑ c ∈ Finset.Icc 1 ⌊3 * C⌋₊,
                       ∑ d ∈ (Finset.Icc 1 ⌊3 * D⌋₊).filter
                         (fun d : ℕ => Nat.Coprime (r * d) (s * c)),
                         (let m_sc : ℕ := s * c;
                          let rd_val : ℕ := r * d;
                          Φ r s ((n : ℝ) / (N₁ * N₂)) ((d : ℝ) / D) ((c : ℝ) / C) *
                            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                              (((sgn * (n : ℤ) * ((ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ) : ℤ) : ℤ) : ℂ) /
                                (m_sc : ℂ))))‖ ≤
           C_bound * ((R * S * N₁ * N₂ * C * D) ^ ε) *
             Real.sqrt (∑ r ∈ Finset.Icc ⌊R⌋₊ ⌊2 * R⌋₊,
               ∑ s ∈ (Finset.Icc ⌊S⌋₊ ⌊2 * S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
                 ‖w r s‖ ^ 2) *
             Real.sqrt (N₁ * N₂) *
             Real.sqrt (D ^ 2 * (N₁ * N₂) * R +
               ((1 + (C ^ 2) / (R ^ 2 * S *
                 max (1 : ℝ) (((R * S) ^ 2) / ((N₁ * N₂) ^ ((3 : ℝ) / 2))))) ^ ((7 : ℝ) / 32)) *
                 C * S * (C + D * R) * (R * S + N₁ * N₂)))


namespace Box
variable (p : Box)

def printed (a : Data B) (w : Table) :=
  letI := Classical.propDecidable
  ∑ r ∈ p.rows, ∑ s ∈ (Icc ⌊p.S⌋₊ ⌊2*p.S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
    w r s * ∑ n ∈ Icc 1 ⌊3*p.U*p.V⌋₊, p.gamma a n *
      ∑ c ∈ Icc 1 ⌊3*p.C⌋₊,
        ∑ d ∈ (Icc 1 ⌊3*p.D⌋₊).filter (fun d : ℕ => Nat.Coprime (r*d) (s*c)),
          a.test r s ((n:ℝ)/p.N) ((d:ℝ)/p.D) ((c:ℝ)/p.C) *
            Complex.exp (2 * (Real.pi:ℂ)*Complex.I *
              (((a.sign * n * (ZMod.val (((r*d:ℕ) : ZMod (s*c))⁻¹) : ℤ) : ℤ) : ℂ) / ((s*c:ℕ):ℂ)))

def printedMass (w : Table) :=
  letI := Classical.propDecidable
  ∑ r ∈ p.rows, ∑ s ∈ (Icc ⌊p.S⌋₊ ⌊2*p.S⌋₊).filter (fun s : ℕ => Nat.Coprime r s),
    ‖w r s‖ ^ 2

lemma print_form (a : Data B) (w : Table) : p.printed a w = p.form a w := by
  unfold printed form cols entry inner
  refine sum_congr rfl fun r _ => sum_congr (filter_congr_decidable _ _ _) fun s _ => ?_
  refine congrArg (w r s * ·) (sum_congr rfl fun n _ => congrArg (p.gamma a n * ·) ?_)
  refine sum_congr rfl fun c _ => sum_congr (filter_congr_decidable _ _ _) fun d _ => ?_
  rw [WattEnergy.osc_exp]

lemma print_mass (w : Table) : p.printedMass w = p.mass w := by
  unfold printedMass mass cols
  exact sum_congr rfl fun r _ => sum_congr (filter_congr_decidable _ _ _) fun _ _ => rfl

lemma print_bound (K ε : ℝ) (a : Data B) (w : Table) :
    (‖p.printed a w‖ ≤ K * p.X^ε * Real.sqrt (p.printedMass w) * Real.sqrt p.N * Real.sqrt p.budget) ↔
    p.bound K ε a w := by
  rw [print_form,print_mass,bound]

end Box

set_option maxHeartbeats 600000 in
theorem restate : Issued ↔ Estimate (fun _ => True) := by
  constructor
  · intro H ε he B hb
    obtain ⟨K,hk,h⟩ := H ε he B hb
    refine ⟨K,hk,fun p _ a w => (p.print_bound K ε a w).mp ?_⟩
    exact h p.R p.S p.U p.V p.C p.D p.hr p.hs p.hu p.hv p.hc p.hd
      a.sign a.hs w a.left a.right a.test a.hl a.hr a.rl a.rr a.ht a.mixedBound
  · intro H ε he B hb
    obtain ⟨K,hk,h⟩ := H ε he B hb
    refine ⟨K,hk,?_⟩
    intro R S U V C D hr hs hu hv hc hd t ht w f g Φ hf hg rf rg hh hΦ
    let p : Box := ⟨R,S,U,V,C,D,hr,hs,hu,hv,hc,hd⟩
    let a : Data B := ⟨t,ht,f,g,Φ,hf,hg,rf,rg,hh,hΦ⟩
    exact (p.print_bound K ε a w).mpr (h p trivial a w)

end WattSum
end

/-! ### Test -/

noncomputable section
namespace WattSum
open Finset WattEnergy
open scoped Classical

variable {B : ℕ → ℝ}

lemma rescale {f : ℝ → ℂ} {u L : ℝ} (hu : 0 < u) (hf : Differentiable ℝ f)
    (h : ∀ x, ‖deriv f x‖ ≤ L) :
    Differentiable ℝ (fun t => f (t/u)) ∧
    ∀ t, ‖deriv (fun t => f (t/u)) t‖ ≤ L / u := by
  have H (t : ℝ) : HasDerivAt (fun t => f (t/u)) ((1/u) • deriv f (t/u)) t :=
    (hf (t/u)).hasDerivAt.scomp t ((hasDerivAt_id' t).div_const u)
  refine ⟨fun t => (H t).differentiableAt, fun t => ?_⟩
  rw [(H t).deriv,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1:ℝ)/u)]
  simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_left (h (t/u)) (inv_nonneg.mpr hu.le)

lemma Data.bound_test (a : Data B) (r s : ℕ) (x y z : ℝ) :
    ‖a.test r s x y z‖ ≤ B 0 := by
  simpa using (a.mixedBound.2.2.2 r s 0 0 0).2 x y z

lemma Data.DY (a : Data B) (r s : ℕ) (x z : ℝ) :
    Differentiable ℝ (fun y => a.test r s x y z) ∧
      ∀ y, ‖deriv (fun y => a.test r s x y z) y‖ ≤ B 1 := by
  refine ⟨?_,fun y => ?_⟩
  · simpa using a.mixedBound.2.1 r s 0 0 x z
  · simpa using (a.mixedBound.2.2.2 r s 0 1 0).2 x y z

lemma Data.DX (a : Data B) (r s : ℕ) (y z : ℝ) :
    Differentiable ℝ (fun x => a.test r s x y z) ∧
      ∀ x, ‖deriv (fun x => a.test r s x y z) x‖ ≤ B 1 := by
  refine ⟨?_,fun x => ?_⟩
  · simpa using a.mixedBound.2.2.1 r s 0 0 0 y z
  · simpa using (a.mixedBound.2.2.2 r s 1 0 0).2 x y z

lemma Data.DZ (a : Data B) (r s : ℕ) (x y : ℝ) :
    Differentiable ℝ (fun z => a.test r s x y z) ∧
      ∀ z, ‖deriv (fun z => a.test r s x y z) z‖ ≤ B 1 := by
  refine ⟨?_,fun z => ?_⟩
  · simpa using a.mixedBound.1 r s 0 x y
  · simpa using (a.mixedBound.2.2.2 r s 0 0 1).2 x y z

lemma Data.abs (a : Data B) : a.sign.natAbs = 1 := by
  rcases a.hs with h|h <;> rw [h] <;> decide

def ctrl (B : ℕ → ℝ) : ℕ → ℝ := fun j => 3 * B j
lemma ctrl_pos (hB : ∀ j, 0 < B j) (j : ℕ) : 0 < ctrl B j := mul_pos (by norm_num) (hB j)

namespace Box
variable (p : Box)

def cLen := 3*p.C/2
def dLen := 3*p.D/2
def nLen := 3*p.U*p.V

lemma nLen_eq : p.nLen = 3*p.N := mul_assoc _ _ _

lemma param (a : Data B) : Params p.cLen p.dLen p.nLen p.R p.S a.sign 1 := by
  have h := a.abs
  refine ⟨?_,?_,?_,p.hr,p.hs,fun hh => ?_,le_rfl⟩
  · unfold cLen; linarith [p.hc]
  · unfold dLen; linarith [p.hd]
  · rw [nLen_eq]; linarith [p.hN]
  · simp [hh] at h

def testFn (a : Data B) : Weight :=
  fun c d n r s => a.test ⌊r⌋₊ ⌊s⌋₊ (n/p.N) (d/p.D) (c/p.C)

lemma smooth (a : Data B) (hB : ∀ j, 0 < B j) :
    Smooth p.cLen p.dLen p.nLen p.R p.S (ctrl B) (p.testFn a) := by
  constructor
  · intro c n r s
    obtain ⟨hd,hb⟩ := a.DY ⌊r⌋₊ ⌊s⌋₊ (n/p.N) (c/p.C)
    obtain ⟨hd',hb'⟩ := rescale p.dp hd hb
    refine ⟨hd',fun d => (a.bound_test ..).trans ?_,fun d => (hb' d).trans ?_⟩
    · unfold ctrl; linarith [hB 0]
    · unfold ctrl dLen
      have := p.dp
      field_simp
      linarith [hB 1]
  · intro c d r s
    obtain ⟨hd,hb⟩ := a.DX ⌊r⌋₊ ⌊s⌋₊ (d/p.D) (c/p.C)
    obtain ⟨hd',hb'⟩ := rescale p.np hd hb
    refine ⟨hd',fun n => (hb' n).trans_eq ?_⟩
    rw [nLen_eq,ctrl,mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]

lemma support (a : Data B) :
    OnBox p.cLen p.dLen p.nLen p.R p.S (p.testFn a) := by
  intro c d n r s h
  apply a.ht
  rw [cLen,dLen,nLen_eq] at h
  rw [div_lt_iff₀ p.np,lt_div_iff₀ p.np,div_lt_iff₀ p.dp,lt_div_iff₀ p.dp,
    div_lt_iff₀ p.cp,lt_div_iff₀ p.cp]
  rcases h with h|h|h|h|h|h
  · right; right; right; right; left; linarith [p.cp]
  · right; right; right; right; right; linarith [p.cp]
  · right; right; left; linarith [p.dp]
  · right; right; right; left; linarith [p.dp]
  · left; linarith [p.hN]
  · right; left; linarith [p.np]

lemma rows_band : p.rows = band p.R := by
  have h : 1 ≤ ⌊p.R⌋₊ := Nat.le_floor (by simpa using p.hr)
  rw [rows,band,max_eq_right h]

lemma cols_band (r : ℕ) : p.cols r = (band p.S).filter (Nat.Coprime r) := by
  have h : 1 ≤ ⌊p.S⌋₊ := Nat.le_floor (by simpa using p.hs)
  rw [cols,band,max_eq_right h]

lemma inner_eq (a : Data B) : p.inner a = kernel p.cLen p.dLen a.sign 1 0 0 (p.testFn a) := by
  funext n r s
  simp only [inner,kernel,lineSum,residue,one_mul,Nat.mod_one,filter_true,testFn,Nat.floor_natCast,
    cLen,dLen,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_filter]

lemma scale_eq (a : Data B) :
    scale p.cLen p.dLen p.nLen p.R p.S a.sign 1 = 27/4 * p.X := by
  unfold scale cLen dLen nLen X
  rw [a.abs]
  push_cast
  ring

end Box
end WattSum
end

/-! ### LogPhi -/

/-! Bounds for Mellin inversion on the c-variable of the original tests. -/

noncomputable section
namespace WattSum
open WattSpec Finset
open scoped ContDiff

lemma log_support {u : ℝ} (hu : 1/2 ≤ Real.exp u) (hv : Real.exp u ≤ 5/2) : |u| ≤ 2 := by
  have h : Real.exp (-u) ≤ 2 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos u) (by norm_num)).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-u)],by linarith [Real.add_one_le_exp u]⟩

namespace Data
variable {B : ℕ → ℝ} (a : Data B) (r s : ℕ) (x y : ℝ)

def zLog (u : ℝ) := a.test r s x y (Real.exp u)
lemma zLog_active {u : ℝ} (h : a.zLog r s x y u ≠ 0) : |u| ≤ 2 := by
  apply log_support
  · exact le_of_not_gt fun hh => h (a.ht _ _ _ _ _ (by tauto))
  · exact le_of_not_gt fun hh => h (a.ht _ _ _ _ _ (by tauto))

lemma z_smooth (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j (fun z => a.test r s x y z)) := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact contDiff_of_differentiable_iteratedDeriv fun j _ => a.mixedBound.1 r s j x y
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem zLog_envelope (hB : ∀ j, 0 < B j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Data B) (r s : ℕ) (x y : ℝ), Envelope (a.zLog r s x y) K := by
  let M := ∑ j ∈ range 7, B j
  have hM : 0 < M := sum_pos (fun i _ => hB i) (by simp)
  obtain ⟨C,hC,hc⟩ := jet_chain (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp) 6
  refine ⟨C * M * (1+‖(1:ℂ)‖)^6,by positivity,fun a r s x y => ?_⟩
  let f := fun j => iteratedDeriv j (fun z => a.test r s x y z)
  let g := fun (j : ℕ) u => f j (Real.exp u)
  have hd (j : ℕ) : deriv (g j) = fun u => 1 * ((Real.exp u:ℂ) * g (j+1) u) := by
    funext u
    have h : HasDerivAt (f j) (f (j+1) (Real.exp u)) (Real.exp u) := by
      unfold f
      rw [iteratedDeriv_succ]
      exact (a.mixedBound.1 r s j x y _).hasDerivAt
    have hh := (h.scomp u (Real.hasDerivAt_exp u)).deriv
    simpa only [g,Function.comp_def,one_mul,Complex.real_smul] using hh
  have hv (j : ℕ) (hj : j ≤ 6) (u : ℝ) (_ : u ∈ Set.Icc (-8:ℝ) 8) : ‖g j u‖ ≤ M := by
    refine le_trans (b:=B j) ?_ (single_le_sum (f:=B) (fun i _ => (hB i).le)
      (mem_range.mpr (by omega)))
    simpa [g,f] using (a.mixedBound.2.2.2 r s 0 0 j).2 x y (Real.exp u)
  have hj := hc g 1 M hM.le (fun j => (a.z_smooth r s x y j).comp Real.contDiff_exp) hd hv
  have h0 : g 0 = a.zLog r s x y := by funext u; simp [g,f,zLog]
  rw [h0] at hj
  refine ⟨hj.nn,hj.smooth,fun u hu => ?_,hj.bound⟩
  by_contra hh
  have hv' := abs_le.mp (a.zLog_active r s x y hh)
  exact hu ⟨by linarith [hv'.1],by linarith [hv'.2]⟩

end Data
end WattSum
end
