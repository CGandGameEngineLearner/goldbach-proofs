import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS2Prep
-- SPDX-License-Identifier: Apache-2.0

/-! ### Original01 -/

/- Adapted and regrouped from the MovingKloosterman proofs in the shared
   Goldbach development gb_gwx_bfi_kloosterman_acct1. -/

/-! ### Phase -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### GcdCost -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### Allowance -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### Prefix -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### BasicBound -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

lemma basic_le (ht : Allowance X T) (hc : 0 < C) (hs : 0 < S) (hd : 0 < D)
    (ha : A ≠ 0) (hsc : S*C ≤ (↑(s*c):ℝ)) (hsc' : (↑(s*c):ℝ) ≤ 4*(S*C)) (hu : 4*(S*C) ≤ X) :
    basic (s*c) A (2*D) ≤ (T * gfac A.natAbs s * (2*D/(S*C))) * gfac A.natAbs c +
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
end MovingKloosterman

/-! ### Abel -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### Weighted -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### Smooth -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

abbrev Weight := ℝ → ℝ → ℝ → ℝ → ℝ → ℂ
abbrev Coef := ℕ → ℕ → ℕ → ℂ

def Smooth (C D N R S : ℝ) (B : ℕ → ℝ) (g : Weight) :=
  (let g₅ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₅ c d n r s => iteratedDeriv j₅ (fun s' => g c d n r s') s;
         let g₄ : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₄ j₅ c d n r s => iteratedDeriv j₄ (fun r' => g₅ j₅ c d n r' s) r;
         let g₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₃ j₄ j₅ c d n r s => iteratedDeriv j₃ (fun n' => g₄ j₄ j₅ c d n' r s) n;
         let g₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₂ (fun d' => g₃ j₃ j₄ j₅ c d' n r s) d;
         let g₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₁ j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₁ (fun c' => g₂ j₂ j₃ j₄ j₅ c' d n r s) c;
         (∀ j₅ c d n r, Differentiable ℝ (fun s => g₅ j₅ c d n r s)) ∧
         (∀ j₄ j₅ c d n s, Differentiable ℝ (fun r => g₄ j₄ j₅ c d n r s)) ∧
         (∀ j₃ j₄ j₅ c d r s, Differentiable ℝ (fun n => g₃ j₃ j₄ j₅ c d n r s)) ∧
         (∀ j₂ j₃ j₄ j₅ c n r s, Differentiable ℝ (fun d => g₂ j₂ j₃ j₄ j₅ c d n r s)) ∧
         (∀ j₁ j₂ j₃ j₄ j₅ d n r s, Differentiable ℝ (fun c => g₁ j₁ j₂ j₃ j₄ j₅ c d n r s)) ∧
         (∀ j₁ j₂ j₃ j₄ j₅,
           Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
             g₁ j₁ j₂ j₃ j₄ j₅ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
           ∀ c d n r s : ℝ,
             ‖g₁ j₁ j₂ j₃ j₄ j₅ c d n r s‖ ≤
               B (j₁ + j₂ + j₃ + j₄ + j₅) *
                 (C ^ (-(j₁ : ℝ))) * (D ^ (-(j₂ : ℝ))) *
                 (N ^ (-(j₃ : ℝ))) * (R ^ (-(j₄ : ℝ))) * (S ^ (-(j₅ : ℝ)))))

def OnBox (C D N R S : ℝ) (g : Weight) : Prop :=
  (∀ c d n r s : ℝ,
          (c ≤ C ∨ 2 * C < c ∨ d ≤ D ∨ 2 * D < d ∨
           n < (1 : ℝ) / 2 ∨ 2 * N + 1 < n ∨
           r < R / 2 ∨ 3 * R < r ∨ s < S / 2 ∨ 3 * S < s) → g c d n r s = 0)

variable {g : Weight} {W : ℕ → ℝ}

theorem Smooth.control (hg : Smooth C D N R S W g) (c n r s : ℝ) :
    Differentiable ℝ (fun d => g c d n r s) ∧
    (∀ d, ‖g c d n r s‖ ≤ W 0) ∧
    (∀ d, ‖deriv (fun d => g c d n r s) d‖ ≤ W 1 / D) := by
  obtain ⟨_,_,_,hd,_,hb⟩ := hg
  refine ⟨?_,fun d => ?_,fun d => ?_⟩
  · simpa using hd 0 0 0 0 c n r s
  · simpa using (hb 0 0 0 0 0).2 c d n r s
  · simpa [Real.rpow_neg_one, div_eq_mul_inv] using (hb 0 1 0 0 0).2 c d n r s

def lineCost (W : ℕ → ℝ) := W 0 + 2 * W 1

theorem Smooth.line (hg : Smooth C D N R S W g) (hw : ∀ j, 0 < W j)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : 0 < D) (c v r n s : ℕ) (A : ℤ) :
    ‖lineSum m k v r A D (fun d => g c d n r s)‖ ≤ lineCost W * basic m A (2*D) := by
  obtain ⟨hf,hb,hv⟩ := hg.control c n r s
  exact weighted hm hk hd (hw 0).le (hw 1).le hf hb hv v r A

end
end MovingKloosterman

/-! ### Boxes -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def active (k u : ℕ) (C : ℝ) := (residue k u C).filter (fun c : ℕ => C < (c:ℝ))
def band (R : ℝ) := Ioc ⌊R⌋₊ ⌊2*R⌋₊
def small (N : ℝ) := Icc 1 ⌊N⌋₊

lemma active_sub (k u : ℕ) (C : ℝ) : active k u C ⊆ Icc 1 ⌊2*C⌋₊ :=
  (filter_subset _ _).trans (filter_subset _ _)
lemma band_sub (R : ℝ) : band R ⊆ Icc 1 ⌊2*R⌋₊ := by
  intro r hr
  obtain ⟨hr,hu⟩ := mem_Ioc.mp hr
  exact mem_Icc.mpr ⟨by omega,hu⟩

lemma range_card (hc : 0 ≤ C) {F : Finset ℕ} (hf : F ⊆ Icc 1 ⌊C⌋₊) :
    (F.card:ℝ) ≤ C := by
  refine (Nat.cast_le.mpr (card_le_card hf)).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le hc

lemma band_range (hS : 0 < S) (hs : s ∈ band S) : S < s ∧ (s:ℝ) ≤ 2*S := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hs
  exact ⟨Nat.lt_of_floor_lt hl,(Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

lemma sc_range {u : ℕ} (hC : 0 < C) (hS : 0 < S) (hs : s ∈ band S)
    (hc : c ∈ active k u C) :
    S*C ≤ (↑(s*c):ℝ) ∧ (↑(s*c):ℝ) ≤ 4*(S*C) := by
  obtain ⟨hl,hh⟩ := band_range hS hs
  have hc₁ := (mem_filter.mp hc).2
  have hc₂ : (c:ℝ) ≤ 2*C :=
    (Nat.cast_le.mpr (mem_Icc.mp (active_sub k u C hc)).2).trans (Nat.floor_le (by positivity))
  rw [Nat.cast_mul]
  exact ⟨mul_le_mul hl.le hc₁.le hC.le (Nat.cast_nonneg _),
    (mul_le_mul hh hc₂ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)⟩

end
end MovingKloosterman

/-! ### Scale -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### MoveSplit -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def supported (h d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ∣ h

lemma split_factor (hn : 1 ≤ n) (h : ℕ) :
    ∃ m d : ℕ, m*d = n ∧ m.Coprime h ∧ supported h d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hc : n.Coprime h
    · exact ⟨n,1,mul_one _,hc,fun p hp hp' => (hp.not_dvd_one hp').elim⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n.gcd h ≠ 1 from hc)
    have hph := hpd.trans (Nat.gcd_dvd_right n h)
    obtain ⟨l,hl⟩ := hpd.trans (Nat.gcd_dvd_left n h)
    have hl' : 1 ≤ l := by
      by_contra! he
      have : l = 0 := by omega
      simp [this] at hl
      omega
    have hln : l < n := by rw [hl]; nlinarith [hp.one_lt]
    obtain ⟨m,d,he,hm,hd⟩ := ih l hln hl'
    refine ⟨m,d*p, by rw [←mul_assoc,he,mul_comm,←hl],hm,?_⟩
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with hq'|hq'
    · exact hd q hq hq'
    · rwa [← (hp.dvd_iff_eq hq.ne_one).mp hq']

def partA (N : ℝ) (h : ℕ) := (small N).filter (supported h)
def partB (N : ℝ) (h d : ℕ) := (small (N/d)).filter (fun m : ℕ => m.Coprime h)

lemma split_cover (hn : 0 < N) (h : ℕ) :
    small N ⊆ ((partA N h).sigma (partB N h)).image (fun i => i.2 * i.1) := by
  intro n hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  obtain ⟨m,d,he,hm,hd⟩ := split_factor hl h
  have hp := Nat.pos_of_mul_pos_right (show 0 < m*d by omega)
  have hp' := Nat.pos_of_mul_pos_left (show 0 < m*d by omega)
  have hd' := (Nat.le_of_dvd hl (show d ∣ n from he ▸ (dvd_mul_left d m))).trans hu
  refine mem_image.mpr ⟨⟨d,m⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp',hd'⟩,hd⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩,hm⟩⟩,he⟩
  refine Nat.le_floor ((le_div_iff₀ (show 0 < (d:ℝ) by positivity)).mpr ?_)
  rw [←Nat.cast_mul,he]
  exact (Nat.cast_le.mpr hu).trans (Nat.floor_le hn.le)

end
end MovingKloosterman

/-! ### SupportRoots -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

lemma high_power (hn : 0 < n) (hh : 0 < h) (hs : supported h n) (m : ℕ)
    (hnd : ¬ n ∣ h^m) : ∃ p : ℕ, p.Prime ∧ p^m ∣ n := by
  by_contra! he
  apply hnd
  apply (Nat.factorization_le_iff_dvd hn.ne' (pow_ne_zero _ hh.ne')).mp
  rw [Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases hpd : n.factorization p = 0
  · rw [hpd];omega
  have hp : p.Prime := by
    by_contra hf
    exact hpd (Nat.factorization_eq_zero_of_not_prime _ hf)
  have hph := hs p hp (Nat.dvd_of_factorization_pos hpd)
  have hhp : 1 ≤ h.factorization p :=
    (hp.pow_dvd_iff_le_factorization hh.ne').mp (by rwa [pow_one])
  exact (lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hn.ne').mpr (he p hp))).le.trans
    (Nat.le_mul_of_pos_right m hhp)

lemma root_split (hn : 0 < n) (hh : 0 < h) (hs : supported h n) (hm : 0 < m) :
    ∃ d l : ℕ, d ∣ h^m ∧ d*l^m = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : n ∣ h^m
    · exact ⟨n,1,hd,by simp⟩
    obtain ⟨p,hp,k,hk⟩ := high_power hn hh hs m hd
    have hk' : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hn : 0 < p^m*k)
    have hkn : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left hk' (one_lt_pow₀ hp.one_lt hm.ne')
    have hsk : supported h k := fun q hq hqd => hs q hq
      (hqd.trans (hk ▸ dvd_mul_left k (p^m)))
    obtain ⟨d,l,he,hE⟩ := ih k hkn hk' hsk
    refine ⟨d,p*l,he,?_⟩
    rw [hk,←hE,mul_pow]
    ring


end
end MovingKloosterman

/-! ### SupportCount -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

lemma root_bound (hn : 0 < N) (hm : 0 < m)
    (hpos : 0 < d) (hmem : d*l^m ∈ small N) :
    l ∈ small (N^((m:ℝ)⁻¹)) := by
  obtain ⟨h,h'⟩ := mem_Icc.mp hmem
  have hl : 0 < l := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he,zero_pow hm.ne'] at h
  refine mem_Icc.mpr ⟨hl,Nat.le_floor ?_⟩
  have he : (l:ℝ)^m ≤ N := by
    rw [←Nat.cast_pow]
    exact (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left (l^m) hpos).trans h')).trans (Nat.floor_le hn.le)
  have hml : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have ht := Real.rpow_le_rpow (by positivity) he (inv_pos.mpr hml).le
  rwa [←Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hml.ne',Real.rpow_one] at ht

lemma part_card (hn : 0 < N) (hm : 0 < m) (hh : 0 < h) :
    ((partA N h).card:ℝ) ≤ tau (h^m) * N^((m:ℝ)⁻¹) := by
  let F := (h^m).divisors ×ˢ (small (N^((m:ℝ)⁻¹)))
  have hs : partA N h ⊆ F.image (fun i => i.1*i.2^m) := by
    intro n hd
    obtain ⟨hn',hs⟩ := mem_filter.mp hd
    obtain ⟨d,l,hd,he⟩ := root_split (mem_Icc.mp hn').1 hh hs hm
    have hd' := Nat.pos_of_dvd_of_pos hd (pow_pos hh _)
    exact mem_image.mpr ⟨(d,l),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,(pow_pos hh _).ne'⟩,
       root_bound hn hm hd' (by rwa [he])⟩,he⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
  rw [show F = _ from rfl,card_product,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (range_card (by positivity) (Subset.rfl)) (Nat.cast_nonneg _)


end
end MovingKloosterman

/-! ### SupportTiny -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

lemma rpow_choice (he : 0 < ε) : ∃ m : ℕ, 0 < m ∧ ((m:ℝ)⁻¹) ≤ ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (ε⁻¹)
  have hm' : 0 < (m:ℝ) := (inv_pos.mpr he).trans hm
  exact ⟨m,Nat.cast_pos.mp hm',by rw [inv_le_comm₀ hm' he];exact hm.le⟩

lemma charged_tau (hm : 0 < m) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 0 < h → tau (h^m) ≤ K*(h:ℝ)^ε := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨K,hK,hb⟩ := BettinChandee.divisor_bound _ (div_pos he hm')
  refine ⟨K,hK,fun h hh => ?_⟩
  have h := hb (h^m) (pow_pos hh _)
  rwa [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ hm'.ne'] at h

lemma part_tiny (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 0 < h → ∀ N : ℝ, 1 ≤ N →
    ((partA N h).card:ℝ) ≤ K * ((h:ℝ)*N)^ε := by
  obtain ⟨m,hm,hε⟩ := rpow_choice he
  obtain ⟨L,hL,hb⟩ := charged_tau hm he
  refine ⟨L,hL,fun h hh N hn => ?_⟩
  have hn' := one_pos.trans_le hn
  rw [Real.mul_rpow (Nat.cast_nonneg _) hn'.le,←mul_assoc]
  exact (part_card hn' hm hh).trans (mul_le_mul (hb _ hh)
    (Real.rpow_le_rpow_of_exponent_le hn hε) (by positivity) (by positivity))


end
end MovingKloosterman

/-! ### CSum -/

namespace MovingKloosterman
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
    ∑ c ∈ active k u C, basic (s*c) A (2*D) ≤ 12 * T^3 * cost C D S A.natAbs s := by
  have ha' : 1 ≤ A.natAbs := Int.natAbs_pos.mpr ha
  have ht0 := ht.pos
  have hcard := range_card (by positivity : 0 ≤ 2*C) (active_sub k u C)
  have hg := gcd_sum ha' (ht.divisors _ ha' hA) hc.le (active_sub k u C)
  have h1 := gcd_nn A.natAbs s
  calc
    _ ≤ ∑ c ∈ active k u C, ((T * gfac A.natAbs s * (2*D/(S*C))) * gfac A.natAbs c +
      6 * T^3 * Real.sqrt (S*C)) := by
        refine sum_le_sum fun c h => ?_
        obtain ⟨hl,hu⟩ := sc_range hc hs hsm h
        exact basic_le ht hc hs hd ha hl hu hsc
    _ ≤ T * gfac A.natAbs s * (2*D/(S*C)) * (T*(2*C)) + 2*C * (6*T^3 * Real.sqrt (S*C)) := by
        rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
          (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = 4*T^2 * (D/S * gfac A.natAbs s) + 12*T^3 * (C*Real.sqrt (S*C)) := by
        field_simp
        ring
    _ ≤ _ := by
        rw [cost,mul_add]
        have ht2 := pow_le_pow_right₀ ht.one (by decide : 2 ≤ 3)
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg T] : 4*T^2 ≤ 12*T^3)
          (by positivity)) le_rfl

end
end MovingKloosterman

/-! ### CostSquare -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### Original02 -/

/- Adapted and regrouped from the MovingKloosterman proofs in the shared
   Goldbach development gb_gwx_bfi_kloosterman_acct1. -/

/-! ### Kernel -/

namespace MovingKloosterman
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
  have hl : (c:ℝ) ≤ C := le_of_not_gt (fun he => h (mem_filter.mpr ⟨hc,he⟩))
  simp only [lineSum,hbox c _ n r s (.inl hl),zero_mul,ite_self,sum_const_zero]

lemma kernel_le (ht : Allowance X T) (hc : 0 < C) (hs : 0 < S) (hd : 0 < D)
    (ha : a*n ≠ 0) (hA : ((a*n:ℤ).natAbs:ℝ) ≤ X) (hsc : 4*(S*C) ≤ X)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (hsm : s ∈ band S) (hk : 1 ≤ k) (u v r : ℕ) :
    ‖kernel C D a k u v g n r s‖ ≤
      (lineCost W * (12 * T^3)) * cost C D S (a*n:ℤ).natAbs s := by
  rw [kernel_active hbox,mul_assoc (lineCost W)]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (basic_sum_le ht hc hs hd ha hA hsc hsm k u) (lineCost_pos hw).le))
  rw [mul_sum]
  refine sum_le_sum fun c h => ?_
  have hm : 1 ≤ s*c := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (sc_range hc hs hsm h).1)
  exact hg.line hw hm hk hd c v r n s (a*n)

end
end MovingKloosterman

/-! ### Order -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def raw (C D N R S : ℝ) (a : ℤ) (q₀ c₀ d₀ : ℕ) (b : Coef) (g : Weight) :=
  ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => c % q₀ = c₀ % q₀),
          ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => d % q₀ = d₀ % q₀),
            ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
              ∑ s ∈ (Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊).filter
                (fun s : ℕ => Nat.Coprime (q₀ * r * d) (s * c)),
                (let m_sc : ℕ := s * c;
                 let rd_val : ℕ := r * d;
                 let inv_rd : ℤ := (ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ);
                 ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                   b n r s * g (c : ℝ) (d : ℝ) (n : ℝ) (r : ℝ) (s : ℝ) *
                     Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                       (((a * (n : ℤ) * inv_rd : ℤ) : ℂ) / (m_sc : ℂ))))

lemma shuffle (U V M P Q : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ c ∈ U, ∑ d ∈ V, ∑ r ∈ P, ∑ s ∈ Q, ∑ n ∈ M, f c d n r s =
    ∑ n ∈ M, ∑ r ∈ P, ∑ s ∈ Q, ∑ c ∈ U, ∑ d ∈ V, f c d n r s := by
  simp_rw [sum_comm (s:=Q) (t:=M), sum_comm (s:=P) (t:=M), sum_comm (s:=V) (t:=M),
    sum_comm (s:=U) (t:=M), sum_comm (s:=V) (t:=P), sum_comm (s:=U) (t:=P),
    sum_comm (s:=V) (t:=Q), sum_comm (s:=U) (t:=Q)]

lemma raw_eq (C D N R S : ℝ) (a : ℤ) (k u v : ℕ) (b : Coef) (g : Weight) :
    raw C D N R S a k u v b g =
    ∑ n ∈ small N, ∑ r ∈ band R, ∑ s ∈ band S, b n r s * kernel C D a k u v g n r s := by
  simp only [kernel,lineSum,mul_sum]
  rw [←shuffle (residue k u C) (residue k v D) (small N) (band R) (band S)
    (fun c d n r s => b n r s * (if Nat.Coprime (k*r*d) (s*c) then
      g c d n r s * osc (a*n) (s*c) r d else 0))]
  unfold raw residue band small
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun r _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : (k*r*d).Coprime (s*c)
  · simp only [osc_exp,mul_assoc (b _ r s)]
    rw [ite_eq_left h]
    exact sum_congr rfl (fun _ _ => by rw [ite_eq_left h])
  · simp only [h,ite_false,mul_zero,sum_const_zero]

end
end MovingKloosterman

/-! ### Cauchy -/

namespace MovingKloosterman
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
end MovingKloosterman

/-! ### KernelSquare -/

namespace MovingKloosterman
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
      (lineCost W * (12 * T^3))^2 * (8 * T * (D^2 + C^3 * S^2)) := by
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
      (48 * lineCost W * T^4)^2 * expense C D N R S := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have ht0 := ht.pos
  have ht1 := ht.one
  have h := range_card hn.le (Subset.rfl : small N ⊆ Icc 1 ⌊N⌋₊)
  have h' := range_card (by positivity : 0 ≤ 2*R) (band_sub R)
  have hp : 0 ≤ (lineCost W * (12 * T^3))^2 * (8 * T * (D^2 + C^3*S^2)) := by positivity
  refine (upper_sum h (mul_nonneg (by positivity : 0 ≤ 2*R) hp)
    (fun n hnn => upper_sum h' hp (fun r _ => kernel_sq_sum e ht hg hbox hw hnn u v r))).trans ?_
  unfold expense
  refine (le_mul_of_one_le_right (by positivity) ht1).trans_eq ?_
  ring

end
end MovingKloosterman

/-! ### Trivial -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {W : ℕ → ℝ} {g : Weight} {u : ℕ}

def width (C : ℝ) (k : ℕ) := 2*C/k + 1

lemma width_nn (hc : 0 < C) (k : ℕ) : 0 ≤ width C k := by unfold width; positivity

lemma residue_card (hc : 0 < C) (hk : 1 ≤ k) (u : ℕ) :
    ((residue k u C).card:ℝ) ≤ width C k := by
  have hf : (residue k u C).card ≤ ⌊2*C⌋₊ / k + 1 := by
    refine card_le_card_of_injOn (fun n => n/k) ?_ ?_ |>.trans (card_range (⌊2*C⌋₊/k+1)).le
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro m hm n hn hmn
      change m/k = n/k at hmn
      have h := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
      rw [←Nat.mod_add_div m k,h,hmn,Nat.mod_add_div]
  refine (Nat.cast_le.mpr hf).trans ?_
  rw [Nat.cast_add,Nat.cast_one,width]
  apply add_le_add_left
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk),←Nat.cast_mul]
  exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (Nat.floor_le (by positivity))

lemma kernel_trivial (e : Params C D N R S a k)
    (hg : Smooth C D N R S W g) (hw : ∀ j, 0 < W j) (u v n r s : ℕ) :
    ‖kernel C D a k u v g n r s‖ ≤ width C k * (width D k * W 0) := by
  obtain ⟨hc,hd,_⟩ := e.basic
  refine (norm_sum_le ..).trans (upper_sum (residue_card hc e.hk u)
    (mul_nonneg (width_nn hd k) (hw 0).le) (fun c _ => ?_))
  unfold lineSum
  refine (norm_sum_le ..).trans (upper_sum (residue_card hd e.hk v) (hw 0).le (fun d _ => ?_))
  split
  · rw [norm_mul,osc,BettinChandee.norm_eC,mul_one]
    exact (hg.control c n r s).2.1 d
  · rw [norm_zero]; exact (hw 0).le

end
end MovingKloosterman

/-! ### TargetSize -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {W : ℕ → ℝ} {g : Weight} {u : ℕ}

def exceptional (C D N R S : ℝ) (a : ℤ) (q₀ : ℕ) (b : Coef) :=
  (((Int.natAbs a : ℝ) ^ ((7 : ℝ) / 32)) * ((q₀ : ℝ) ^ 2) *
              ∑ npp ∈ (Finset.Icc 1 ⌊N⌋₊).filter
                (fun npp : ℕ => ∀ p : ℕ, p.Prime → p ∣ npp → p ∣ Int.natAbs a),
                ((npp : ℝ) ^ ((7 : ℝ) / 32)) *
                  (C * S * (R * S + N / (npp : ℝ)) * (C + R * D) +
                    (Int.natAbs a : ℝ) * S * N * R) *
                  ∑ np ∈ (Finset.Icc 1 ⌊N / (npp : ℝ)⌋₊).filter
                    (fun np : ℕ => Nat.Coprime np (Int.natAbs a)),
                    ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                      ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                        ‖b (np * npp) r s‖ ^ 2)

def diagonal (C D N R S : ℝ) :=
  C ^ 2 * D * S * Real.sqrt (R * (R * S + N)) + D ^ 2 * N * R

def size (C D N R S : ℝ) (a : ℤ) (k : ℕ) (b : Coef) :=
  exceptional C D N R S a k b + k * diagonal C D N R S * energy N R S b

lemma exceptional_nn (e : Params C D N R S a k) (b : Coef) :
    0 ≤ exceptional C D N R S a k b := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold exceptional
  positivity

lemma diagonal_lower (e : Params C D N R S a k) :
    D^2*N*R ≤ diagonal C D N R S ∧ 0 ≤ diagonal C D N R S := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold diagonal
  exact ⟨le_add_of_nonneg_left (by positivity),by positivity⟩

lemma size_nn (e : Params C D N R S a k) (b : Coef) :
    0 ≤ size C D N R S a k b := add_nonneg (exceptional_nn e b)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (diagonal_lower e).2) (energy_nn ..))

lemma size_lower (e : Params C D N R S a k) (b : Coef) :
    (k:ℝ)^4 * diagonal C D N R S * energy N R S b ≤
    ((k:ℝ) ^ ((3:ℝ)/2) * Real.sqrt (size C D N R S a k b))^2 := by
  rw [mul_pow, Real.sq_sqrt (size_nn e b),←Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show (3:ℝ)/2 * (↑(2:ℕ):ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (a:= (k:ℝ)*diagonal C D N R S*energy N R S b)
      (exceptional_nn e b)) (by positivity : 0 ≤ (k:ℝ)^3))
  ring

end
end MovingKloosterman

/-! ### Minimum -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {W : ℕ → ℝ} {g : Weight} {u : ℕ}

def sparseCost (C D N R S : ℝ) (k : ℕ) :=
  N*R*S * (width C k * width D k)^2

lemma sparse_energy (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hw : ∀ j, 0 < W j) (u v : ℕ) :
    energy N R S (kernel C D a k u v g) ≤
      (48 * lineCost W * T^4)^2 * sparseCost C D N R S k := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have h1 := range_card hn.le (Subset.rfl : small N ⊆ Icc 1 ⌊N⌋₊)
  have h2 := range_card (by positivity : 0 ≤ 2*R) (band_sub R)
  have h3 := range_card (by positivity : 0 ≤ 2*S) (band_sub S)
  have h4 : 0 ≤ (width C k * (width D k * W 0))^2 := sq_nonneg _
  refine (upper_sum h1 (mul_nonneg (by positivity : 0 ≤ 2*R) (mul_nonneg (by positivity :
    0 ≤ 2*S) h4)) (fun n _ => upper_sum h2 (mul_nonneg (by positivity) h4)
      fun r _ => upper_sum h3 h4 (fun s _ => pow_le_pow_left₀ (norm_nonneg _)
        (kernel_trivial e hg hw u v n r s) 2))).trans ?_
  have hw' : 2*W 0 ≤ 48 * lineCost W * T^4 := by
    refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg (by norm_num) (lineCost_pos hw).le)
      (one_le_pow₀ ht.one))
    unfold lineCost
    linarith [hw 0,hw 1]
  have h0 := hw 0
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hw' 2) (by unfold sparseCost; positivity))
  unfold sparseCost
  ring

def envelope (C D N R S : ℝ) (k : ℕ) :=
  min (expense C D N R S) (sparseCost C D N R S k)

theorem minimum_energy (e : Params C D N R S a k)
    (ht : Allowance (4*scale C D N R S a k) T)
    (hg : Smooth C D N R S W g) (hbox : OnBox C D N R S g) (hw : ∀ j, 0 < W j)
    (u v : ℕ) :
    energy N R S (kernel C D a k u v g) ≤
      (48 * lineCost W * T^4)^2 * envelope C D N R S k := by
  rw [envelope,mul_min_of_nonneg _ _ (sq_nonneg _)]
  exact le_min (kernel_energy e ht hg hbox hw u v) (sparse_energy e ht hg hw u v)

end
end MovingKloosterman

/-! ### Interpolate -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

abbrev theta : ℝ := 7/32

def level (R S N : ℝ) := R*S * (1 + N/(R*S))^theta

lemma level_le (hr : 0 < R) (hs : 0 < S) (hn : 0 < N) (hd : (1:ℝ) ≤ d) :
    level R S N ≤ (d:ℝ)^theta * (R*S + N/d) := by
  have hd' : 0 < (d:ℝ) := lt_of_lt_of_le one_pos hd
  let L := 1 + N/d/(R*S)
  have h1 : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have h2 : 1+N/(R*S) ≤ (d:ℝ)*L := by
    unfold L
    rw [mul_add,mul_one,←mul_div_assoc,mul_div_cancel₀ _ hd'.ne']
    exact add_le_add hd le_rfl
  unfold level
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h2 (by norm_num [theta] : 0 ≤ theta)) (by positivity :
      0 ≤ R*S)).trans ?_
  rw [Real.mul_rpow hd'.le (zero_le_one.trans h1)]
  have h3 : L^theta ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [theta] : theta ≤ 1)).trans_eq (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
    (by positivity : 0 ≤ (d:ℝ)^theta)) (by positivity : 0 ≤ R*S)).trans_eq ?_
  unfold L
  field_simp

def floorTerm (C D N R S : ℝ) (h : ℕ) :=
  C*S*level R S N*(C+R*D) + h*S*N*R

def partTerm (C D N R S : ℝ) (h d : ℕ) :=
  (d:ℝ)^theta * (C*S*(R*S+N/d)*(C+R*D) + h*S*N*R)

lemma floor_nn (e : Params C D N R S a k) : 0 ≤ floorTerm C D N R S a.natAbs := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  unfold floorTerm level
  positivity

lemma floor_le_part (e : Params C D N R S a k) (hd' : d ∈ partA N a.natAbs) :
    floorTerm C D N R S a.natAbs ≤ partTerm C D N R S a.natAbs d := by
  obtain ⟨hc,hd,hn,hr,hs,_⟩ := e.basic
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd').1).1
  rw [floorTerm,partTerm,mul_add ((d:ℝ)^theta)]
  refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hd1
    (by norm_num [theta])))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (level_le hr hs hn hd1) (by positivity : 0 ≤ C*S)) (by positivity : 0 ≤ C+R*D)).trans_eq ?_
  ring

end
end MovingKloosterman

/-! ### Transfer -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

def slice (R S : ℝ) (b : Coef) (n : ℕ) :=
  ∑ r ∈ band R, ∑ s ∈ band S, ‖b n r s‖^2

lemma slice_nn (R S : ℝ) (b : Coef) (n : ℕ) : 0 ≤ slice R S b n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma transfer_energy (hn : 0 < N) (h : ℕ) (R S : ℝ) (b : Coef) :
    energy N R S b ≤ ∑ d ∈ partA N h, ∑ m ∈ partB N h d, slice R S b (m*d) := by
  have h0 := split_cover hn h
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=slice R S b) h0 (fun n _ _ => slice_nn ..)
  refine (h1.trans (sum_image_le_of_nonneg (fun n _ => slice_nn ..))).trans_eq ?_
  rw [sum_sigma]

lemma transfer_exceptional (e : Params C D N R S a k) (b : Coef) :
    (a.natAbs:ℝ)^theta * (k:ℝ)^2 * (floorTerm C D N R S a.natAbs * energy N R S b) ≤
    exceptional C D N R S a k b := by
  have hn : 0 < N := zero_lt_one.trans_le e.hn
  change _ ≤ (a.natAbs:ℝ)^theta * (k:ℝ)^2 *
    ∑ d ∈ partA N a.natAbs, partTerm C D N R S a.natAbs d *
      ∑ m ∈ partB N a.natAbs d, slice R S b (m*d)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (transfer_energy hn a.natAbs R S b) (floor_nn e)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (floor_le_part e hd)
    (sum_nonneg fun _ _ => slice_nn ..)

def budget (C D N R S : ℝ) (a : ℤ) (k : ℕ) :=
   (k:ℝ)^5 * (a.natAbs:ℝ)^theta * floorTerm C D N R S a.natAbs +
   (k:ℝ)^4 * diagonal C D N R S

lemma budget_le (e : Params C D N R S a k) (b : Coef) :
    budget C D N R S a k * energy N R S b ≤
    ((k:ℝ) ^ ((3:ℝ)/2) * Real.sqrt (size C D N R S a k b))^2 := by
  rw [mul_pow, Real.sq_sqrt (size_nn e b),←Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show (3:ℝ)/2 * (↑(2:ℕ):ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,size]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add (transfer_exceptional e b) le_rfl) (by positivity : 0 ≤ (k:ℝ)^3))
  unfold budget
  ring

end
end MovingKloosterman

/-! ### PartUnique -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {b z : Coef} {δ : ℝ}

lemma supported.coprime (hd : supported h d) (hm : m.Coprime h) : d.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpm
  exact hp.not_dvd_one (hm.gcd_eq_one ▸ Nat.dvd_gcd hpm (hd p hp hpd))

lemma part_unique (hd : d ∈ partA N h) (hm : m ∈ partB N h d)
    (hl : l ∈ partA N h) (hi : i ∈ partB N h l) (he : m*d=i*l) :
    d=l ∧ m=i := by
  have h₁ : d ∣ l := ((show supported h d from (mem_filter.mp hd).2).coprime
    (mem_filter.mp hi).2).dvd_of_dvd_mul_left (he ▸ dvd_mul_left d m)
  have h₂ : l ∣ d := ((show supported h l from (mem_filter.mp hl).2).coprime
    (mem_filter.mp hm).2).dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left l i)
  obtain rfl := Nat.dvd_antisymm h₁ h₂
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (mem_Icc.mp (mem_filter.mp hd).1).1 he⟩

lemma part_product (hn : 0 < N) (hd : d ∈ partA N h) (hm : m ∈ partB N h d) :
    m*d ∈ small N := by
  have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hm).1
  refine mem_Icc.mpr ⟨Nat.mul_pos h₁ hd',Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hd')).mp
    ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity)))

lemma sum_parts {α : Type} [AddCommMonoid α] (hn : 0 < N) (h : ℕ) (F : ℕ → α) :
    ∑ n ∈ small N, F n = ∑ d ∈ partA N h, ∑ m ∈ partB N h d, F (m*d) := by
  have he := Subset.antisymm (split_cover hn h) (by
    intro n hmem
    obtain ⟨⟨d,m⟩,hx,rfl⟩ := mem_image.mp hmem
    exact part_product hn (mem_sigma.mp hx).1 (mem_sigma.mp hx).2)
  rw [he, sum_image, sum_sigma]
  rintro ⟨d,m⟩ hx ⟨l,i⟩ hy he
  obtain ⟨a,b⟩ := part_unique (mem_sigma.mp hx).1 (mem_sigma.mp hx).2 (mem_sigma.mp hy).1
    (mem_sigma.mp hy).2 he
  change d = l at a
  change m = i at b
  rw [a,b]


end
end MovingKloosterman

/-! ### Column -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

def crowd (I : Finset ι) (z : ι → ℝ) (x : ℝ) := I.filter (fun i => z i = x)

def load (I : Finset ι) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ I, ((crowd I z (z i)).card:ℝ)

def extWeight (I : Finset ι) (z : ι → ℝ) (f : ι → ℂ) (x : ℝ) :=
  ∑ i ∈ crowd I z x, f i

def separated (I : Finset ι) (z : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, z i ≠ z j → ∀ m : ℤ, δ ≤ |z i-z j-m|

lemma crowd_eq (I : Finset ι) (z : ι → ℝ) (F : ι → ℂ) :
    (∑ x ∈ I.image z, extWeight I z F x) = ∑ i ∈ I, F i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem z hi) F

lemma load_eq (I : Finset ι) (z : ι → ℝ) :
    (∑ x ∈ I.image z, ((crowd I z x).card:ℝ)^2) = load I z := by
  have h := sum_fiberwise_of_maps_to' (s:=I) (t:=I.image z)
    (fun i hi => mem_image_of_mem z hi) (fun x => ((crowd I z x).card:ℝ))
  simp only [sum_const,nsmul_eq_mul] at h
  simp only [sq,crowd] at h ⊢
  exact h

lemma ext_bound (hf : ∀ i ∈ I, ‖f i‖ ≤ B) :
    (∑ x ∈ I.image z, ‖extWeight I z f x‖^2) ≤ B^2 * load I z := by
  rw [←load_eq,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [←mul_pow,mul_comm B]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le ..).trans ?_) 2
  exact (sum_le_sum (fun i hi => hf i (mem_filter.mp hi).1)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,crowd])

lemma ext_phase (I : Finset ι) (z : ι → ℝ) (f : ι → ℂ) (n : ℕ) :
    (∑ x ∈ I.image z, extWeight I z f x * eC (n*x)) =
      ∑ i ∈ I, f i * eC (n*z i) := by
  rw [← crowd_eq I z (fun i => f i*eC (n*z i))]
  refine sum_congr rfl fun x _ => ?_
  rw [extWeight,sum_mul]
  exact sum_congr rfl fun i hi => by dsimp only;rw [(mem_filter.mp hi).2]

end
end MovingKloosterman

/-! ### ColumnDual -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

lemma phase_zero (x : ℝ) (n : ℕ) :
    sieveHalfPhase (2*(0+(n:ℝ))*x) = eC (n*x) := by
  unfold sieveHalfPhase eC
  push_cast
  congr 1
  ring

lemma from_dual (hδ : 0 < δ) {S : Finset ℝ}
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ m : ℤ, δ ≤ |x-y-m|)
    (F : ℝ → ℂ) (U : ℕ) :
    (∑ n ∈ range U, ‖∑ x ∈ S, F x * eC (n*x)‖ ^ 2) ≤
      ((U:ℝ)+1/δ) * ∑ x ∈ S, ‖F x‖^2 := by
  have hh : CircleSeparated (fun x : S => x.val) δ := by
    intro x y hn m
    exact hs x x.property y y.property (fun h => hn (Subtype.ext h)) m
  have h := sieve_dual_energy_bound _ _ hδ hh (fun x : S => F x) U 0
  simp only [phase_zero] at h
  have ht (n : ℕ) := sum_attach S (fun x => F x * eC (n*x))
  simpa only [← Finset.attach_eq_univ,ht,sum_attach S (fun x => ‖F x‖^2)] using h

theorem column_fixed (hδ : 0 < δ) (hs : separated I z δ)
    (hf : ∀ i ∈ I, ‖f i‖ ≤ B) (U : ℕ) :
    (∑ n ∈ range U, ‖∑ i ∈ I, f i * eC (n*z i)‖ ^ 2) ≤
      ((U:ℝ)+1/δ) * (B^2 * load I z) := by
  have hh : ∀ x ∈ I.image z, ∀ y ∈ I.image z, x ≠ y → ∀ m : ℤ, δ ≤ |x-y-m| := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hs i hi j hj
  simp_rw [←ext_phase I z f]
  exact (from_dual hδ hh _ _).trans (mul_le_mul_of_nonneg_left (ext_bound hf) (by positivity))

end
end MovingKloosterman

/-! ### ColumnMove -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

variable {F : ℕ → ι → ℂ}

lemma column_telescope (hf : ∀ i ∈ I, F 0 i = 0) (z : ι → ℝ) (n : ℕ) :
    (∑ i ∈ I, F n i * eC (n*z i)) =
    ∑ u ∈ range n, ∑ i ∈ I, (F (u+1) i - F u i) * eC (n*z i) := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_mul,sum_range_sub (fun j => F j i),hf i hi,sub_zero]

lemma partial_sq (f : ℕ → ℂ) {n U : ℕ} (hn : n ≤ U) :
    ‖∑ i ∈ range n, f i‖^2 ≤ (U:ℝ) * ∑ i ∈ range U, ‖f i‖^2 := by
  have h := norm_sq_le (range n) (fun i => (1:ℂ)) f
  simp only [norm_one, one_pow,sum_const,nsmul_eq_mul,card_range,one_mul,mul_one] at h
  exact h.trans (mul_le_mul (Nat.cast_le.mpr hn)
    (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

lemma column_telescope_sq (hf : ∀ i ∈ I, F 0 i = 0) (z : ι → ℝ) (U : ℕ) :
    (∑ n ∈ Icc 1 U, ‖∑ i ∈ I, F n i * eC (n*z i)‖^2) ≤
    (U:ℝ) * ∑ u ∈ range U, ∑ n ∈ range (U+1),
      ‖∑ i ∈ I, (F (u+1) i - F u i) * eC (n*z i)‖^2 := by
  rw [sum_comm (s:=range U),mul_sum]
  have hs : Icc 1 U ⊆ range (U+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  refine (sum_le_sum_of_subset_of_nonneg (f:=fun n =>
    ‖∑ i ∈ I, F n i * eC (n*z i)‖^2) hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine sum_le_sum fun n hn => ?_
  rw [column_telescope hf]
  exact partial_sq _ (Nat.le_of_lt_succ (mem_range.mp hn))

theorem column_move (hδ : 0 < δ) (hs : separated I z δ)
    (hf : ∀ i ∈ I, F 0 i = 0)
    (hb : ∀ u i, i ∈ I → ‖F (u+1) i - F u i‖ ≤ B/N) (hn : 0 < N) :
    (∑ n ∈ small N, ‖∑ i ∈ I, F n i * eC (n*z i)‖^2) ≤
      (N+1+1/δ) * (B^2 * load I z) := by
  let U := ⌊N⌋₊
  have hu : (U:ℝ) ≤ N := Nat.floor_le hn.le
  have hl : 0 ≤ load I z := sum_nonneg fun i _ => Nat.cast_nonneg _
  refine (column_telescope_sq hf z U).trans ?_
  have h (u : ℕ) := column_fixed hδ hs (f:=fun i => F (u+1) i - F u i) (hb u) (U+1)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => h u)) (Nat.cast_nonneg _)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul hu (mul_le_mul hu (mul_le_mul_of_nonneg_right
    (add_le_add_left (add_le_add_left hu _) _) (by positivity)) (by positivity) hn.le)
    (by positivity) hn.le).trans_eq ?_
  field_simp


end
end MovingKloosterman

/-! ### ColumnOsc -/

namespace MovingKloosterman
open Finset Filter
open scoped Classical
noncomputable section

variable {a A : ℤ} {m n r s c d h l p k q v J U : ℕ} {C D N R S X T ε Y K B : ℝ}

open BettinChandee
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

variable {u v t i j : ℕ} {W : ℕ → ℝ} {g : Weight} {δ J₀ : ℝ} {ι : Type} {I : Finset ι} {z : ι → ℝ} {f : ι → ℂ}

lemma Smooth.controlN (hg : Smooth C D N R S W g) (c d r s : ℝ) :
    Differentiable ℝ (fun n => g c d n r s) ∧
    ∀ n, ‖deriv (fun n => g c d n r s) n‖ ≤ W 1 / N := by
  obtain ⟨_,_,hd,_,_,hb⟩ := hg
  refine ⟨?_,fun n => ?_⟩
  · simpa using hd 0 0 0 c d r s
  · simpa [Real.rpow_neg_one, div_eq_mul_inv] using (hb 0 0 1 0 0).2 c d n r s

lemma Smooth.stepN (hg : Smooth C D N R S W g) (c d r s n l : ℕ) :
    ‖g c d (↑((n+1)*l)) r s - g c d (↑(n*l)) r s‖ ≤ W 1 / (N/l) := by
  obtain ⟨hf,hv⟩ := hg.controlN c d r s
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x) (fun x _ => hv x)
    (convex_univ (𝕜:=ℝ) (E:=ℝ)) (Set.mem_univ (↑(n*l):ℝ)) (Set.mem_univ (↑((n+1)*l):ℝ))
  refine hh.trans_eq ?_
  rw [add_mul,one_mul,Nat.cast_add,add_sub_cancel_left,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

def pairs (C D : ℝ) (k u v r s : ℕ) :=
  ((active k u C) ×ˢ (residue k v D)).filter (fun i => (k*r*i.2).Coprime (s*i.1))

def argument (a : ℤ) (r s : ℕ) (i : ℕ × ℕ) :=
  (a:ℝ)*invVal (r*i.2) (s*i.1)/(↑(s*i.1):ℝ)

def freq (a : ℤ) (r s : ℕ) (i : ℕ × ℕ) := Int.fract (argument a r s i)

lemma osc_freq (a : ℤ) (r s n l : ℕ) (i : ℕ × ℕ) :
    osc (a * ↑(n*l)) (s*i.1) r i.2 = eC (n * freq (a*l) r s i) := by
  unfold osc freq
  apply eC_eq_of_int_sub (k:=n * ⌊argument (a*l) r s i⌋)
  rw [Int.fract]
  unfold argument
  push_cast
  ring

def entry (g : Weight) (r s l n : ℕ) (i : ℕ × ℕ) := g i.1 i.2 (↑(n*l)) r s

lemma kernel_pairs (hbox : OnBox C D N R S g) (a : ℤ) (k u v n r s l : ℕ) :
    kernel C D a k u v g (n*l) r s =
    ∑ i ∈ pairs C D k u v r s, entry g r s l n i * eC (n * freq (a*l) r s i) := by
  rw [kernel_active hbox,pairs,sum_filter,sum_product]
  simp only [entry,lineSum,osc_freq a r s n l (_, _)]


end
end MovingKloosterman
