import Conjectures.Goldbach.AtgShortSignedDivisors.Support
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B d e k t z : ℕ} {D : Finset ℕ}

def loc (D : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) :=
  ∑ d ∈ D.filter (t ∣ ·), a d/(d:ℝ)
def mu (d : ℕ) : ℝ := ArithmeticFunction.moebius d
def M (d : ℕ) : ℝ := mu d/d

theorem mu_le (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

theorem loc_square (D : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) :
    (t.totient:ℝ) * loc D a t ^ 2 =
      ∑ p ∈ D ×ˢ D, if t ∣ p.1.gcd p.2 then
        (t.totient:ℝ)*(a p.1/(p.1:ℝ) * (a p.2/(p.2:ℝ))) else 0 := by
  rw [loc,sum_filter,sq,sum_mul_sum,sum_product]
  simp only [mul_sum,Nat.dvd_gcd_iff,ite_and]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : t ∣ i <;> by_cases hj : t ∣ j <;> simp [hi,hj]

theorem gcd_totient (hd : 1 ≤ d) (hz : d ≤ z) (e : ℕ) :
    ∑ t ∈ (Icc 1 z).filter (· ∣ d.gcd e), (t.totient:ℝ) = (d.gcd e:ℝ) := by
  have hg := Nat.gcd_pos_of_pos_left e hd
  have heq : (Icc 1 z).filter (· ∣ d.gcd e) = (d.gcd e).divisors := by
    ext t
    rw [mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hg.ne'⟩,fun h => ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hg,
      (Nat.le_of_dvd hd (h.1.trans (Nat.gcd_dvd_left _ _))).trans hz⟩,h.1⟩⟩
  rw [heq,← Nat.cast_sum,Nat.sum_totient]

theorem energy_eq (hD : D ⊆ Icc 1 z) (a : ℕ → ℝ) :
    energy D a = ∑ t ∈ Icc 1 z, (t.totient:ℝ) * loc D a t ^ 2 := by
  simp_rw [loc_square]
  rw [sum_comm,sum_product,energy]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp (hD hd)
  have hg := Nat.gcd_pos_of_pos_left e hd1
  rw [← sum_filter,← sum_mul,gcd_totient hd1 hd2 e,div_mul_div_comm,← Nat.cast_mul,
    ← Nat.gcd_mul_lcm,Nat.cast_mul]
  have hg' : 0 < (d.gcd e:ℝ) := Nat.cast_pos.mpr hg
  field_simp

theorem energy_nn (hD : D ⊆ Icc 1 z) (a : ℕ → ℝ) : 0 ≤ energy D a := by
  rw [energy_eq hD]; exact sum_nonneg fun t _ => by positivity

theorem loc_mu (z t : ℕ) :
    loc (Icc 1 z) mu t = Vmult.R z t (fun _ => 1) := by
  simp only [Vmult.R,loc,mul_one,Vmult.M,mu]

theorem loc_split (t B n : ℕ) :
    loc (zone B n) mu t = loc (Icc 1 (cut n)) mu t - loc (Icc 1 (V B n)) mu t := by
  have he : (zone B n).filter (t ∣ ·) =
      (Icc 1 (cut n)).filter (t ∣ ·) \ (Icc 1 (V B n)).filter (t ∣ ·) := by
    ext d
    simp only [zone,mem_filter,mem_Ioc,mem_sdiff,mem_Icc]
    by_cases h : t ∣ d <;> simp [h] <;> omega
  rw [loc,he,sum_sdiff_eq_sub (filter_subset_filter _ (Icc_subset_Icc le_rfl (V_le B n)))]
  rfl

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B z t : ℕ}

def scaleErr (n z t : ℕ) := L n * τ t^2 / t * Vmult.wt z t
def Approx (n : ℕ) := ∀ z t : ℕ, 1 ≤ t → t ≤ z →
    |loc (Icc 1 z) mu t| ≤ scaleErr n z t ∧
    |Vmult.R z t id - mu t / (t.totient:ℝ)| ≤ scaleErr n z t

theorem approx_ev : ∀ᶠ n : ℕ in atTop, Approx n := by
  obtain ⟨C,hc,h0,h1⟩ := Vmult.both
  filter_upwards [L_top.eventually_ge_atTop C] with n hn z t ht hz
  have hu : C * Vmult.τ t^2 / (t:ℝ) * Vmult.wt z t ≤ scaleErr n z t := by
    unfold scaleErr Vmult.wt Vmult.τ τ
    gcongr
  constructor
  · rw [loc_mu]
    have hh := Vmult.extract (fun _ => 1) 0 C hc (by norm_num) h0 z t ht hz
    rw [zero_mul,sub_zero] at hh
    exact hh.trans hu
  · have hh := Vmult.extract id 1 C hc (by norm_num) h1 z t ht hz
    rw [one_mul] at hh
    exact hh.trans hu

theorem wt_le {x : ℝ} (hz : 1 ≤ z) (hx : 1 ≤ x) (ht : (t:ℝ)*x^100 ≤ z) :
    Vmult.wt z t ≤ (1/x)^47 := by
  have hz' : 0 < (z:ℝ) := Nat.cast_pos.mpr hz
  have hx' := zero_lt_one.trans_le hx
  have h1 : (t:ℝ)/z ≤ (1/x)^100 := by
    rw [div_pow,one_pow,div_le_div_iff₀ hz' (by positivity),one_mul]
    exact ht
  unfold Vmult.wt Vmult.α
  refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0:ℝ) ≤ 47/100)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity),show (↑(100:ℕ):ℝ)*(47/100) = (↑(47:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

theorem loc_deep (h : Approx n) (ht : 1 ≤ t) (hz : t ≤ z)
    (hle : (t:ℝ)*L n^100 ≤ z) :
    |loc (Icc 1 z) mu t| ≤ τ t^2 / t / L n^46 := by
  have hl := L_pos n
  refine ((h z t ht hz).1.trans (mul_le_mul_of_nonneg_left
    (wt_le (ht.trans hz) (L_one n) hle)
    (by unfold τ; positivity : 0 ≤ L n * τ t^2 / (t:ℝ)))).trans_eq ?_
  rw [div_pow,one_pow,show 47 = 46+1 by decide,pow_succ (L n) 46]
  field_simp

theorem loc_harm {D : Finset ℕ} (hD : D ⊆ Icc 1 z) (ht : 1 ≤ t) :
    |loc D mu t| ≤ harm ((Icc 1 z).filter fun k => t*k ∈ D) / t := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [harm,sum_div]
  refine sum_le_sum_of_injOn (fun d => d/t) ?_ ?_ ?_ (fun k _ _ => by positivity)
  · intro i hi j hj he
    have h1 := Nat.div_mul_cancel (mem_filter.mp hi).2
    have h2 := Nat.div_mul_cancel (mem_filter.mp hj).2
    exact h1.symm.trans ((congrArg (· * t) he).trans h2)
  · intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    have h3 := mem_Icc.mp (hD h1)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h3.1 h2) ht,
      (Nat.div_le_self d t).trans h3.2⟩,by rwa [Nat.mul_div_cancel' h2]⟩
  · intro d hd
    have h1 := Nat.div_mul_cancel (mem_filter.mp hd).2
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),div_div,
      ← Nat.cast_mul,h1]
    exact div_le_div_of_nonneg_right (mu_le d) (by positivity)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B t d k e : ℕ}

def late (n B t : ℕ) := (V B n:ℝ) < (t:ℝ)*L n^100
instance late_dec (n B t : ℕ) : Decidable (late n B t) := by unfold late; infer_instance

set_option maxRecDepth 4096 in
theorem late_band (h : Ready B n) :
    Band n (B+100) ((Icc 1 (cut n)).filter (late n B)) := by
  have hl := L_pos n
  have hv : 0 < (V B n:ℝ) := Nat.cast_pos.mpr h.V_one
  refine ⟨V B n / L n^100,by positivity,fun t ht => ?_⟩
  refine ⟨(div_lt_iff₀ (by positivity)).mpr (mem_filter.mp ht).2,
    ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp ht).1).2).trans h.ratio).trans ?_⟩
  rw [pow_add]
  field_simp
  norm_num

theorem loc_small (ha : Approx n) (ht : 1 ≤ t) (hh : ¬ late n B t) :
    |loc (zone B n) mu t| ≤ 2*(τ t^2/t/L n^46) := by
  have hv : (t:ℝ)*L n^100 ≤ V B n := le_of_not_gt hh
  have hz : t ≤ V B n := Nat.cast_le.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg t) (one_le_pow₀ (L_one n))).trans hv)
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (V_le B n)
  rw [loc_split,two_mul]
  exact (abs_sub _ _).trans (add_le_add (loc_deep ha ht (hz.trans (V_le B n)) (hv.trans hd))
    (loc_deep ha ht hz hv))

theorem loc_large (h : Ready B n) (ht : 1 ≤ t) :
    |loc (zone B n) mu t| ≤ s n/t :=
  (loc_harm (zone_sub B n) ht).trans (div_le_div_of_nonneg_right
    (band_harm h (band_shift (zone_narrow h).band ht (cut n))) (by positivity))

set_option maxRecDepth 4096 in
theorem loc_pt (h : Ready B n) (ha : Approx n) (ht : 1 ≤ t) :
    (t.totient:ℝ)*loc (zone B n) mu t ^ 2 ≤
      4 * (τ t^4 / t) / L n^92 + if late n B t then s n^2 * (1/(t:ℝ)) else 0 := by
  have hl := L_pos n
  have ht1 : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le t)
  rw [← sq_abs (loc _ _ _)]
  by_cases hh : late n B t
  · rw [ite_eq_left hh]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) (loc_large h ht) 2)
      (sq_nonneg _) ht1.le).trans_eq ?_
    field_simp
  · rw [ite_eq_right hh,add_zero]
    refine (mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) (loc_small ha ht hh) 2)
      (sq_nonneg _) ht1.le).trans_eq ?_
    field_simp
    <;> ring

theorem energy_small (h : Ready B n) (h' : Ready (B+100) n) (ha : Approx n) :
    energy (zone B n) mu ≤ s n^4 := by
  have hl := L_pos n
  have hs := s_pos n
  rw [energy_eq (zone_sub B n)]
  refine (sum_le_sum (fun t ht => loc_pt h ha (mem_Icc.mp ht).1)).trans ?_
  rw [sum_add_distrib,← sum_div,← mul_sum,← sum_filter,← mul_sum]
  have ht : ∑ t ∈ Icc 1 (cut n), τ t^4 / t ≤ L n^16 := τ_harmonic 4 h.pos h.cut_n
  have hh := band_harm h' (late_band h)
  have h1 : 4 * (∑ t ∈ Icc 1 (cut n), τ t^4 / t) / L n^92 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (ht.trans (pow_le_pow_right₀ (L_one n) (by decide))) (by norm_num)
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left hh (sq_nonneg _))).trans ?_
  have h3 : 1 ≤ s n^3 := one_le_pow₀ (s_one _)
  linarith only [h3,mul_le_mul_of_nonneg_left (show 5 ≤ s n by linarith only [h.more])
    (pow_nonneg hs.le 3)]

theorem moment (h : Sparse B n) (h' : Ready (B+100) n) (ha : Approx n) (he : e ∈ zone B n) :
    ∑ y ∈ row n e, divSum (zone B n) mu y ^ 2 ≤ Y n e / L n * s n^6 := by
  have hl := L_pos n
  have hs := s_pos n
  have hy := h.Y_pos (zone_pos he)
  have hh := sieve_double h.toSize h.den (zone_pos he) (mem_Ioc.mp he).2 (zone_sub B n)
    (fun d _ => mu_le d) (energy_nn (zone_sub B n) mu)
  refine hh.trans ?_
  have h1 := energy_small h.toReady h' ha
  have h2 : 3 * Y n e / L n^2 ≤ 3 * Y n e / L n := by
    exact div_le_div_of_nonneg_left (by positivity) hl
      (le_self_pow₀ (L_one n) (by decide))
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ 2*Y n e)) (by positivity : 0 ≤ s n/L n)) h2).trans ?_
  have h3 : 2*s n^5+3 ≤ s n^6 := by
    linarith only [one_le_pow₀ (s_one n) (n:=5),mul_le_mul_of_nonneg_left
      (show 5 ≤ s n by linarith only [h.more]) (pow_nonneg hs.le 5)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Y n e / L n))
  exact le_of_eq (by ring)

theorem first_bound (h : Sparse B n) (h' : Ready (B+100) n) (ha : Approx n) (he : e ∈ zone B n) :
    (∑ y ∈ row n e, |divSum (zone B n) mu y|) * s n^2 ≤ Y n e / L n := by
  have hl := L_pos n
  have hs := s_pos n
  have hy := h.Y_pos (zone_pos he)
  have h1 := (first_cauchy h he mu).trans (mul_le_mul_of_nonneg_left
    (moment h h' ha he) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hs 26)
  rw [mul_pow,← pow_mul,mul_assoc,← pow_add]
  refine h1.trans ?_
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (s_one n) (by decide)) (sq_nonneg _)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open scoped ArithmeticFunction.vonMangoldt
variable {n B x d e y : ℕ}

def corner (B n x : ℕ) :=
  ∑ e ∈ zone B n, if e ∣ x then Λ e * divSum (zone B n) mu (x/e) else 0

theorem W_info (hx : x ∈ W n) : 1 ≤ x ∧ x < n ∧ n < 3*x ∧ 3*x < 2*n := by
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hx
  exact ⟨by omega,mem_range.mp h1,h2,h3⟩

theorem R_pos (hx : x ∈ R n) : 1 ≤ x := (W_info (mem_filter.mp hx).1).1

theorem row_change (he : 1 ≤ e) (n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ (R n).filter (e ∣ ·), f (x/e)) = ∑ y ∈ row n e, f y := by
  refine sum_bij' (fun x _ => x/e) (fun y _ => e*y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact row_mem he (by rwa [Nat.mul_div_cancel' h2])
  · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,dvd_mul_right _ _⟩
  · exact fun x hx => Nat.mul_div_cancel' (mem_filter.mp hx).2
  · exact fun y _ => Nat.mul_div_cancel_left _ he

theorem corner_abs (B n : ℕ) :
    (∑ x ∈ R n, |corner B n x|) ≤
      ∑ e ∈ zone B n, Λ e * (∑ y ∈ row n e, |divSum (zone B n) mu y|) := by
  unfold corner
  refine (sum_le_sum (fun x _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [← row_change (zone_pos he) n (fun y => |divSum (zone B n) mu y|),mul_sum,sum_filter]
  refine sum_le_sum fun x hx => ?_
  by_cases hd : e ∣ x
  · rw [ite_eq_left hd,ite_eq_left hd,abs_mul,abs_of_nonneg
      (ArithmeticFunction.vonMangoldt_nonneg (n:=e))]
  · rw [ite_eq_right hd,ite_eq_right hd,abs_zero]

theorem corner_bound (h : Sparse B n) (h' : Ready (B+100) n) (ha : Approx n) :
    (∑ x ∈ R n, |corner B n x|) * s n ≤ (n:ℝ)/L n := by
  have hs := s_pos n
  have hl := L_pos n
  have hh := band_mangoldt h.toReady (zone_narrow h.toReady).band
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right (corner_abs B n) (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)/L n))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (first_bound h h' ha he)
    ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by unfold Y; ring)

end ShortSigned
end
