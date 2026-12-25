import Conjectures.Goldbach.AtgShortSignedDivisors.Selberg
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {T n e r m b u v y : ℕ}

def progression (T n e r m : ℕ) : ℝ :=
  (((range T).filter (fun y => r ∣ y ∧ e*y ≡ n [MOD m])).card : ℝ)

theorem repr (n : ℕ) (he : m.Coprime e) (hr : r.Coprime m) :
    ∃ a, ∀ y, (r ∣ y ∧ e*y ≡ n [MOD m]) ↔ y ≡ a [MOD r*m] := by
  obtain ⟨z,h0,h1⟩ := Nat.chineseRemainder (Nat.coprime_mul_iff_left.mpr ⟨he.symm,hr⟩) 0 n
  obtain ⟨w,rfl⟩ := Nat.modEq_zero_iff_dvd.mp h0
  rw [mul_assoc] at h1
  refine ⟨r*w,fun y => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hr]
  have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r w)
  exact ⟨fun ⟨hd,h⟩ => ⟨(Nat.modEq_zero_iff_dvd.mpr hd).trans h0.symm,
    Nat.ModEq.cancel_left_of_coprime he (h.trans h1.symm)⟩,
    fun ⟨h,h'⟩ => ⟨Nat.modEq_zero_iff_dvd.mp (h.trans h0),(h'.mul_left e).trans h1⟩⟩

theorem progression_coprime (T n : ℕ) (he : m.Coprime e) (hr : r.Coprime m)
    (hr0 : 0 < r) (hm : 0 < m) :
    |progression T n e r m - (T:ℝ)/((r:ℝ)*m)| ≤ 1 := by
  obtain ⟨a,ha⟩ := repr n he hr
  have eq : (range T).filter (fun y => r ∣ y ∧ e*y ≡ n [MOD m]) =
      (range T).filter (fun y => y ≡ a [MOD r*m]) :=
    filter_congr fun y _ => ha y
  have hq := Nat.mul_pos hr0 hm
  have hu : (T:ℝ)/↑(r*m) < (↑(T/(r*m):ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ T hq
  have hl := Nat.cast_div_le (α := ℝ) (m := T) (n := r*m)
  rw [progression,eq,← Nat.count_eq_card_filter_range,Nat.count_modEq_card T hq,← Nat.cast_mul]
  split_ifs <;> push_cast only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] <;>
    rw [abs_le] <;> constructor <;> linarith only [hu,hl]

theorem progression_zero (T : ℕ) (hn : m.Coprime n) (hr : ¬r.Coprime m) :
    progression T n e r m = 0 := by
  have hz : (range T).filter (fun y => r ∣ y ∧ e*y ≡ n [MOD m]) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hd,hc⟩ := (mem_filter.mp hy).2
    have hg := Nat.gcd_dvd_right r m
    have hgn := (hc.dvd_iff hg).mp (((Nat.gcd_dvd_left r m).trans hd).trans (dvd_mul_left _ e))
    exact hr ((hn.of_dvd_left hg).eq_one_of_dvd hgn)
  simp [progression,hz]

theorem progression_err (T : ℕ) (hb : 1 ≤ b) (hu : u ∈ good n b) (hv : v ∈ good n b)
    (hne : n*e ∣ b) (hr : 0 < r) :
    |progression T n e r (u.lcm v) - (T:ℝ)/((r:ℝ)*(u.lcm v:ℝ))| ≤
      1 + ((T:ℝ)/P n) * (1/(r.lcm (u.lcm v):ℝ)) := by
  have hc := (good_cop hb hu hv).of_dvd_right hne
  obtain ⟨hn,he⟩ := Nat.coprime_mul_iff_right.mp hc
  have hm := Nat.lcm_pos (good_pos hu) (good_pos hv)
  have hl := L_pos n
  have hP : 0 < P n := by unfold P; positivity
  by_cases h : r.Coprime (u.lcm v)
  · exact (progression_coprime T n he h hr hm).trans (le_add_of_nonneg_right (by positivity))
  rw [progression_zero T hn h,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  apply le_add_of_nonneg_of_le zero_le_one
  have hg := Nat.gcd_pos_of_pos_left (u.lcm v) hr
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show r.gcd (u.lcm v) ≠ 1 from h)
  have hpg : P n ≤ ↑(r.gcd (u.lcm v)) := (good_lcm hb hu hv hp
    (hd.trans (Nat.gcd_dvd_right _ _))).1.le.trans (Nat.cast_le.mpr (Nat.le_of_dvd hg hd))
  rw [div_mul_div_comm,mul_one,← Nat.cast_mul,← Nat.gcd_mul_lcm,Nat.cast_mul]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hP
    (Nat.cast_pos.mpr (Nat.lcm_pos hr hm))) (mul_le_mul_of_nonneg_right hpg (by positivity))

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {T n e r m b u v y : ℕ}

def row (n e : ℕ) := (range (n/e+1)).filter fun y => e*y ∈ R n
def divSum (D : Finset ℕ) (a : ℕ → ℝ) (y : ℕ) := ∑ d ∈ D, if d ∣ y then a d else 0
def sqSum (n e : ℕ) (H : Finset ℕ) (a : ℕ → ℝ) (y : ℕ) :=
  ∑ u ∈ H, if e*y ≡ n [MOD u] then a u else 0

theorem row_info (hy : y ∈ row n e) : y ≤ n/e ∧ n < 3*(e*y) ∧ 3*(e*y) < 2*n ∧
    e*y < n ∧ 1 < n-e*y ∧ n < (n-e*y).minFac^5 := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  obtain ⟨h3,h4⟩ := mem_filter.mp h2
  obtain ⟨h5,h6,h7⟩ := mem_filter.mp h3
  exact ⟨Nat.le_of_lt_succ (mem_range.mp h1),h6,h7,mem_range.mp h5,h4⟩

theorem row_mem {n e y : ℕ} (he : 1 ≤ e) (hy : e*y ∈ R n) : y ∈ row n e := by
  have h1 := mem_range.mp (mem_filter.mp (mem_filter.mp hy).1).1
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le he).mpr ((mul_comm _ _).le.trans h1.le))),hy⟩

theorem sq_exact (h : Size n) (hy : y ∈ row n e) (b : ℕ) {a : ℕ → ℝ} (ha : a 1 = 1) :
    sqSum n e (good n b) a y = 1 := by
  obtain ⟨_,_,_,hle,_,hl⟩ := row_info hy
  unfold sqSum
  rw [sum_eq_single_of_mem 1 (good_one h b)]
  · simpa [Nat.modEq_one] using ha
  intro u hu hn
  refine ite_eq_right fun hh => ?_
  have hd := (Nat.modEq_iff_dvd' hle.le).mp hh
  have hm := Nat.minFac_le_of_dvd (show 2 ≤ u by have := good_pos hu; omega) hd
  exact hl.not_ge ((Nat.pow_le_pow_left (hm.trans (mem_Icc.mp (good_sub _ _ hu)).2) 5).trans h.Z_limit)

abbrev Pair := ℕ × ℕ
abbrev Quad := Pair × Pair
def QD (D H : Finset ℕ) := (D ×ˢ D) ×ˢ (H ×ˢ H)
def denom (p : Pair) := p.1.lcm p.2
def den (p : Quad) := (denom p.1).lcm (denom p.2)
def cp (a : ℕ → ℝ) (p : Pair) := a p.1 * a p.2
def cq (a f : ℕ → ℝ) (p : Quad) := cp a p.1 * cp f p.2

variable {D H : Finset ℕ} {a f : ℕ → ℝ} {p : Quad}

theorem quad_mem (hp : p ∈ QD D H) :
    (p.1.1 ∈ D ∧ p.1.2 ∈ D) ∧ (p.2.1 ∈ H ∧ p.2.2 ∈ H) := by
  simpa only [QD,mem_product] using hp

theorem quad_unit (ha : ∀ d ∈ D, |a d| ≤ 1) (hf : ∀ u ∈ H, |f u| ≤ 1)
    (hp : p ∈ QD D H) : |cq a f p| ≤ 1 := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := quad_mem hp
  simp only [cq,cp,abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (ha _ h1) (abs_nonneg _) (ha _ h2))
    (by positivity) (mul_le_one₀ (hf _ h3) (abs_nonneg _) (hf _ h4))

theorem four_prod (D H : Finset ℕ) (a f : ℕ → ℕ → ℝ) :
    (∑ i ∈ D, ∑ j ∈ D, a i j) * (∑ k ∈ H, ∑ l ∈ H, f k l) =
    ∑ i ∈ D, ∑ j ∈ D, ∑ k ∈ H, ∑ l ∈ H, a i j * f k l := by
  simp only [sum_mul]
  simp only [mul_sum]

theorem open_sq (D H : Finset ℕ) (a f : ℕ → ℝ) (n e y : ℕ) :
    divSum D a y ^ 2 * sqSum n e H f y ^ 2 =
    ∑ p ∈ QD D H, if denom p.1 ∣ y ∧ e*y ≡ n [MOD denom p.2] then cq a f p else 0 := by
  simp only [divSum,sqSum,sq,QD,sum_product,denom,cq,cp,Nat.lcm_dvd_iff,
    ← Nat.modEq_and_modEq_iff_modEq_lcm]
  rw [sum_mul_sum D D,sum_mul_sum H H,four_prod]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [ite_mul,zero_mul,mul_ite,mul_zero,ite_and]
  split_ifs <;> rfl

theorem weighted_bound (h : Size n) (D : Finset ℕ) (a : ℕ → ℝ)
    (hf : f 1 = 1) (e b : ℕ) :
    ∑ y ∈ row n e, divSum D a y ^ 2 ≤
    ∑ p ∈ QD D (good n b), cq a f p * progression (n/e+1) n e (denom p.1) (denom p.2) := by
  calc
    _ = ∑ y ∈ row n e, divSum D a y ^ 2 * sqSum n e (good n b) f y ^ 2 := by
      refine sum_congr rfl fun y hy => ?_
      rw [sq_exact h hy b hf,one_pow,mul_one]
    _ ≤ ∑ y ∈ range (n/e+1), divSum D a y ^ 2 * sqSum n e (good n b) f y ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by
      simp_rw [open_sq]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem main_sq (D H : Finset ℕ) (a f : ℕ → ℝ) (T : ℕ) :
    (∑ p ∈ QD D H, cq a f p * ((T:ℝ)/((denom p.1:ℝ)*denom p.2))) =
      T * energy D a * energy H f := by
  simp only [QD,sum_product,cq,cp,denom,energy]
  rw [mul_assoc (T:ℝ),four_prod]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {T n e r m b u v j : ℕ}
variable {D H : Finset ℕ} {p : Quad}

theorem quad_card (D H : Finset ℕ) : ((QD D H).card : ℝ) = (D.card:ℝ)^2 * (H.card:ℝ)^2 := by
  simp only [QD,card_product,Nat.cast_mul,sq]

theorem quad_tau (D H : Finset ℕ) (hj : 1 ≤ j) :
    (((QD D H).filter (fun p => den p ∣ j)).card:ℝ) ≤ τ j^4 := by
  have h : (QD D H).filter (fun p => den p ∣ j) ⊆ QD j.divisors j.divisors := by
    intro p hp
    have hd := (mem_filter.mp hp).2
    simp only [den,denom,Nat.lcm_dvd_iff] at hd
    have hj0 : j ≠ 0 := by omega
    simpa [QD,Nat.mem_divisors,hj0] using hd
  refine (Nat.cast_le.mpr (card_le_card h)).trans ?_
  rw [quad_card,τ]; exact le_of_eq (by ring)

theorem quad_harm (hn : 1 ≤ n) (hd : ∀ p ∈ QD D H, den p ∈ Icc 1 n) :
    ∑ p ∈ QD D H, 1/(den p:ℝ) ≤ L n^16 := by
  calc
    _ ≤ ∑ p ∈ QD D H, ∑ j ∈ Icc 1 n, if den p ∣ j then 1/(j:ℝ) else 0 := by
      refine sum_le_sum fun p hp => ?_
      rw [← sum_filter]
      exact single_le_sum (f := fun j : ℕ => 1/(j:ℝ)) (fun _ _ => by positivity) (mem_filter.mpr ⟨hd p hp,dvd_rfl⟩)
    _ ≤ ∑ j ∈ Icc 1 n, τ j^4/(j:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (quad_tau D H (mem_Icc.mp hj).1) (by positivity)
    _ ≤ _ := τ_harmonic 4 hn le_rfl

theorem card_Icc_bound {a : ℕ} (hD : D ⊆ Icc 1 a) : (D.card:ℝ) ≤ a := by
  exact_mod_cast (card_le_card hD).trans (by simp [Nat.card_Icc])

theorem quad_size (h : Size n) (hD : D ⊆ Icc 1 (cut n)) (b : ℕ) :
    ((QD D (good n b)).card:ℝ) ≤ X n^600 := by
  rw [quad_card]
  have h1 := (card_Icc_bound hD).trans (cut_up n)
  have h2 := (card_Icc_bound (good_sub n b)).trans h.Z_up
  calc
    _ ≤ (X n^250)^2*(X n^50)^2 := by gcongr
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]

theorem inside (h : Size n) (hD : D ⊆ Icc 1 (cut n)) (hp : p ∈ QD D (good n b)) :
    den p ∈ Icc 1 n := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := quad_mem hp
  obtain ⟨ha,hA⟩ := mem_Icc.mp (hD h1)
  obtain ⟨hb,hB⟩ := mem_Icc.mp (hD h2)
  obtain ⟨hc,hC⟩ := mem_Icc.mp (good_sub _ _ h3)
  obtain ⟨hd,hD⟩ := mem_Icc.mp (good_sub _ _ h4)
  apply mem_Icc.mpr
  refine ⟨Nat.lcm_pos (Nat.lcm_pos ha hb) (Nat.lcm_pos hc hd),?_⟩
  refine (Nat.lcm_le_mul (Nat.lcm_pos ha hb) (Nat.lcm_pos hc hd)).trans ?_
  refine (Nat.mul_le_mul ((Nat.lcm_le_mul ha hb).trans (Nat.mul_le_mul hA hB))
    ((Nat.lcm_le_mul hc hd).trans (Nat.mul_le_mul hC hD))).trans ?_
  have hv : (cut n:ℝ)*cut n*((Z n:ℝ)*Z n) ≤ (n:ℝ) := by
    calc
      _ ≤ X n^250*X n^250*(X n^50*X n^50) := by
        have := cut_up n; have := h.Z_up; gcongr
      _ ≤ _ := by rw [← pow_add,← pow_add,← pow_add]; exact h.xpow (by decide)
  exact_mod_cast hv

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {T n e r m b u v j : ℕ}
variable {D H : Finset ℕ} {p : Quad} {a f : ℕ → ℝ}

def Y (n e : ℕ) := (n:ℝ)/e

theorem Size.Y_low (h : Size n) (he : 1 ≤ e) (he' : e ≤ cut n) : X n^750 ≤ Y n e := by
  have hv := (Nat.cast_le (α := ℝ)).mpr he' |>.trans (cut_up n)
  rw [Y,le_div_iff₀ (Nat.cast_pos.mpr he)]
  exact (mul_le_mul_of_nonneg_left hv (pow_nonneg h.xp.le _)).trans
    (by rw [← pow_add]; exact h.xpow (by decide))

theorem Size.Y_pos (h : Size n) (he : 1 ≤ e) : 0 < Y n e :=
  div_pos h.nr (Nat.cast_pos.mpr he)

theorem Size.T_le (h : Size n) (he : 1 ≤ e) (he' : e ≤ cut n) :
    ((n/e+1:ℕ):ℝ) ≤ 2 * Y n e := by
  have ht := Nat.cast_div_le (m := n) (n := e) (α := ℝ)
  have ht' : 1 ≤ Y n e := (one_le_pow₀ h.x1).trans (h.Y_low he he')
  rw [Nat.cast_add,Nat.cast_one,two_mul]
  exact add_le_add ht ht'

theorem sieve_raw (h : Size n) (hd : Denom n) (hb : 1 ≤ b) (hb' : b ≤ n^3)
    (ha : ∀ d ∈ D, |a d| ≤ 1) (ha' : 0 ≤ energy D a)
    (E : Quad → ℝ) (herr : ∀ p ∈ QD D (good n b),
      |progression (n/e+1) n e (denom p.1) (denom p.2) -
        ((n/e+1:ℕ):ℝ)/((denom p.1:ℝ)*denom p.2)| ≤ E p) :
    ∑ y ∈ row n e, divSum D a y ^ 2 ≤
      ((n/e+1:ℕ):ℝ) * energy D a * (s n / L n) + ∑ p ∈ QD D (good n b), E p := by
  obtain ⟨f,hf,hf1,hf2⟩ := optimal h hd hb hb'
  refine (weighted_bound h D a hf e b).trans ?_
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hf2
    (mul_nonneg (Nat.cast_nonneg (n/e+1)) ha')) _)
  rw [← main_sq,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [add_comm _ (E p),← sub_le_iff_le_add,← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (quad_unit ha hf1 hp)).trans (herr p hp)

theorem sieve_double (h : Size n) (hd : Denom n) (he : 1 ≤ e) (he' : e ≤ cut n)
    (hD : D ⊆ Icc 1 (cut n)) (ha : ∀ d ∈ D, |a d| ≤ 1) (ha' : 0 ≤ energy D a) :
    ∑ y ∈ row n e, divSum D a y ^ 2 ≤
      2 * Y n e * energy D a * (s n / L n) + 3 * Y n e / L n^2 := by
  have hen := he'.trans h.cut_n
  have hb : 1 ≤ n*e := Nat.mul_pos h.pos he
  have hb' : n*e ≤ n^3 := by
    rw [pow_succ,sq]; exact Nat.mul_le_mul (Nat.le_mul_of_pos_right n h.pos) hen
  have hl := L_pos n
  have hy := h.Y_pos he
  have hs := s_pos n
  let T := n/e+1
  refine (sieve_raw h hd hb hb' ha ha'
    (fun p => 1 + (T:ℝ)/P n*(1/(den p:ℝ))) ?_).trans ?_
  · intro p hp
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := quad_mem hp
    exact progression_err T hb h3 h4 dvd_rfl (Nat.lcm_pos
      (mem_Icc.mp (hD h1)).1 (mem_Icc.mp (hD h2)).1)
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.T_le he he') ha')
        (div_nonneg hs.le hl.le)
    · rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
      have h1 : X n^600 ≤ Y n e / L n^2 := by
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact (h.xstep (h.lpow (by decide : 2 ≤ 1000)) 600).trans
          ((pow_le_pow_right₀ h.x1 (by decide)).trans (h.Y_low he he'))
      have h2 := quad_harm h.pos (fun _ hp => inside h hD (b := n*e) hp)
      have h3 : (T:ℝ)/P n*L n^16 ≤ 2*Y n e / L n^2 := by
        rw [P,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,
          ← pow_add]
        exact mul_le_mul (h.T_le he he') (pow_le_pow_right₀ (L_one n) (by decide))
          (by positivity) (by positivity)
      have hp : 0 < P n := by unfold P; positivity
      refine (add_le_add ((quad_size h hD _).trans h1)
        ((mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (T:ℝ)/P n)).trans h3)).trans ?_
      exact le_of_eq (by ring)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {T n e r m b u v j : ℕ}

def multi (n e r : ℕ) := ((row n e).filter fun y => r ∣ y).card

theorem sieve_single (h : Size n) (hd : Denom n) (he : 1 ≤ e) (he' : e ≤ cut n)
    (hr : 1 ≤ r) (hr' : (r:ℝ) ≤ X n^600) :
    (multi n e r:ℝ) ≤ Y n e * s n^2 / L n * (1/(r:ℝ)) := by
  have hen := he'.trans h.cut_n
  have hrn : r ≤ n := by exact_mod_cast hr'.trans (h.xpow (by decide))
  let b := n*e*r
  have hb : 1 ≤ b := Nat.mul_pos (Nat.mul_pos h.pos he) hr
  have hb' : b ≤ n^3 := by
    rw [pow_succ,sq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hen) hrn
  have hl := L_pos n
  have hy := h.Y_pos he
  have hs := s_pos n
  have hrr : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h1 : ∀ d ∈ ({r}:Finset ℕ), |(fun _ => (1:ℝ)) d| ≤ 1 := by simp
  have h2 : energy {r} (fun _ => 1) = 1/(r:ℝ) := by simp [energy]
  have h3 : (multi n e r:ℝ) = ∑ y ∈ row n e, divSum {r} (fun _ => 1) y ^ 2 := by
    simp only [multi,divSum,sum_singleton,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)]
    rw [sum_boole]
  rw [h3]
  refine (sieve_raw h hd hb hb' h1 (by rw [h2]; positivity) (fun _ => 1) ?_).trans ?_
  · intro p hp
    obtain ⟨⟨hd1,hd2⟩,h3,h4⟩ := quad_mem hp
    have hc := good_cop hb h3 h4
    obtain ⟨he1,hr1⟩ := Nat.coprime_mul_iff_right.mp hc
    have hh : denom p.1 = r := by
      rw [denom,mem_singleton.mp hd1,mem_singleton.mp hd2,Nat.lcm_self]
    rw [hh]
    exact progression_coprime _ _ (Nat.coprime_mul_iff_right.mp he1).2 hr1.symm hr
      (Nat.lcm_pos (good_pos h3) (good_pos h4))
  · rw [h2,sum_const,nsmul_eq_mul,mul_one,quad_card,card_singleton,Nat.cast_one,one_pow,one_mul]
    have hH : ((good n b).card:ℝ)^2 ≤ X n^100 := by
      refine (pow_le_pow_left₀ (by positivity)
        ((card_Icc_bound (good_sub n b)).trans h.Z_up) 2).trans ?_
      rw [← pow_mul]
    have hX : X n^100 ≤ Y n e / L n * (1/(r:ℝ)) := by
      rw [div_mul_div_comm,mul_one,le_div_iff₀ (by positivity),← mul_assoc,mul_comm _ (L n)]
      refine (mul_le_mul (h.xstep h.xL 100) hr' hrr.le (pow_nonneg h.xp.le _)).trans ?_
      rw [← pow_add]
      exact (pow_le_pow_right₀ h.x1 (by decide)).trans (h.Y_low he he')
    have hs2 : 2*s n+1 ≤ s n^2 := by nlinarith only [h.more]
    refine (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.T_le he he') (by positivity : 0 ≤ 1/(r:ℝ)))
        (by positivity : 0 ≤ s n/L n)) (hH.trans hX)).trans ?_
    calc
      _ = Y n e * (2*s n+1) / L n * (1/(r:ℝ)) := by ring
      _ ≤ _ := by gcongr

end ShortSigned
end
