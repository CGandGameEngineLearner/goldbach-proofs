import Conjectures.Goldbach.AtgShortSignedDivisors.Series
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n m k p q x y r : ℕ}

def F (n m : ℕ) : ℝ := if 1 < m ∧ n < m.minFac^5 then lam m else 0
def primeBox (n : ℕ) := (Icc 2 n).filter Nat.Prime
def up (n k p : ℕ) := p*k ≤ n ∧ (k = 1 ∨ p ≤ k.minFac)
instance up_dec (n k p : ℕ) : Decidable (up n k p) := by unfold up; infer_instance
def wgt (n p k : ℕ) : ℂ := if n < p^5 ∧ up n k p then -(lam k:ℂ) else 0

theorem om_factor (hp : p.Prime) (hk : 1 ≤ k) : om (p*k) = 1+om k := by
  rw [om,om,← ArithmeticFunction.cardFactors_apply,← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_mul hp.ne_zero (Nat.ne_of_gt hk),
    ArithmeticFunction.cardFactors_apply_prime hp]

theorem lam_factor (hp : p.Prime) (hk : 1 ≤ k) : lam (p*k) = -lam k := by
  rw [lam,om_factor hp hk,pow_add,pow_one,lam,neg_one_mul]

theorem lam_abs (m : ℕ) : |lam m| = 1 := by simp [lam,abs_pow]
theorem lam_norm (m : ℕ) : ‖(lam m:ℂ)‖ = 1 := by rw [Complex.norm_real,Real.norm_eq_abs,lam_abs]

theorem F_abs (n m : ℕ) : |F n m| ≤ 1 := by
  unfold F
  split <;> simp [lam_abs]
theorem F_ok (hm : F n m ≠ 0) : 1 < m ∧ n < m.minFac^5 := by
  by_contra hh
  exact hm (ite_eq_right hh)

theorem fac_eq (hm : 1 < m) (hp : p.Prime) (hd : p ∣ m) :
    (m/p = 1 ∨ p ≤ (m/p).minFac) ↔ p = m.minFac := by
  rw [Nat.le_minFac]
  constructor
  · intro hh
    apply Nat.le_antisymm _ (Nat.minFac_le_of_dvd hp.two_le hd)
    have hf := Nat.minFac_prime hm.ne'
    have hm' : m.minFac ∣ p*(m/p) := by rw [Nat.mul_div_cancel' hd]; exact Nat.minFac_dvd m
    rcases hf.dvd_or_dvd hm' with h|h
    · exact (hp.eq_one_or_self_of_dvd _ h).resolve_left hf.ne_one |>.symm.le
    · exact hh _ hf h
  · rintro rfl r hr h
    exact Nat.minFac_le_of_dvd hr.two_le (h.trans (Nat.div_dvd_of_dvd hd))

theorem rough_repr (hm : 1 < m) (hmn : m ≤ n) :
    (∑ p ∈ primeBox n, if p ∣ m then wgt n p (m/p) else 0) = (F n m:ℂ) := by
  have hf := Nat.minFac_prime hm.ne'
  have hd := Nat.minFac_dvd m
  have hl := Nat.minFac_le (by omega : 0 < m)
  have hp : m.minFac ∈ primeBox n :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hf.two_le,hl.trans hmn⟩,hf⟩
  rw [sum_eq_single_of_mem _ hp,ite_eq_left hd]
  · have hu : up n (m/m.minFac) m.minFac :=
      ⟨(Nat.mul_div_cancel' hd).le.trans hmn,(fac_eq hm hf hd).mpr rfl⟩
    have he := lam_factor hf (Nat.div_pos hl hf.pos)
    rw [Nat.mul_div_cancel' hd] at he
    by_cases ht : n < m.minFac^5 <;> simp [wgt,F,hu,hm,he,ht]
  · intro p hp hn
    by_cases hv : p ∣ m
    · have hu : ¬ up n (m/p) p := fun hh => hn ((fac_eq hm (mem_filter.mp hp).2 hv).mp hh.2)
      simp [wgt,hu]
    · simp [hv]

set_option maxRecDepth 8192 in
theorem X_rough (h : Size n) (hp : n < p^5) : X n^200 < (p:ℝ) := by
  apply (pow_lt_pow_iff_left₀ (pow_nonneg h.xp.le _) (Nat.cast_nonneg _) (by decide : 5 ≠ 0)).mp
  rw [← pow_mul,show 200*5=1000 by decide,X_pow]
  exact_mod_cast hp

set_option maxRecDepth 8192 in
theorem rough_factor (h : Size n) (hm : F n m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    X n^200 < (p:ℝ) :=
  (X_rough h (F_ok hm).2).trans_le (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp.two_le hd))

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B m k p q x y r : ℕ}

def turn (n k p : ℕ) : ℝ := (if n < p^5 then 1 else 0) + (if up n k p then 0 else 1)
def core (B n : ℕ) := (Icc 1 (Q B n)).filter (fun q => q.Coprime n)
def disc (n : ℕ) (D : Finset ℕ) (q : ℕ) :=
  (∑ m ∈ D.filter (fun m => m ≡ n [MOD q]), F n m) -
  (∑ m ∈ D.filter (fun m => m.Coprime q), F n m) / (q.totient:ℝ)
def Level (B n : ℕ) := ∀ x y : ℕ, 1 < x → x ≤ y → y ≤ n →
  ∑ q ∈ core B n, τ q * |disc n (Icc x y) q| ≤ (n:ℝ)/L n^8

theorem up_down (h : p ≤ r) (hu : up n k r) : up n k p :=
  ⟨(Nat.mul_le_mul_right k h).trans hu.1,hu.2.imp_right (h.trans ·)⟩

theorem turn_range (n k p : ℕ) :
    ‖wgt n p k‖ ≤ 4 ∧ turn n k p ∈ Set.Icc (0:ℝ) (32 * L n) := by
  constructor
  · unfold wgt
    split <;> simp [lam_abs] <;> norm_num
  · unfold turn
    split_ifs <;> constructor <;> linarith only [L_one n]

theorem turn_diff (n k : ℕ) (h : p ≤ r) :
    ‖wgt n p k - wgt n r k‖ ≤ turn n k r - turn n k p := by
  have hl : n < p^5 → n < r^5 := fun h1 => h1.trans_le (Nat.pow_le_pow_left h 5)
  have hu : up n k r → up n k p := up_down h
  by_cases hp : n < p^5 <;> by_cases hr : n < r^5 <;>
    by_cases ha : up n k p <;> by_cases hb : up n k r
  all_goals first | exact (hr (hl hp)).elim | exact (ha (hu hb)).elim |
    norm_num [turn,wgt,hp,hr,ha,hb,lam_abs]

set_option maxRecDepth 8192 in
theorem wgt_support (h : Ready B n) (hw : wgt n p k ≠ 0) :
    L n^B ≤ p ∧ p*k ≤ n := by
  have ht : n < p^5 ∧ up n k p := by
    by_contra hh
    exact hw (ite_eq_right hh)
  refine ⟨h.powers.trans ?_,ht.2.1⟩
  exact (le_self_pow₀ h.x1 (by decide : 200 ≠ 0)).trans (X_rough h.toSize ht.1).le

def prog (n q : ℕ) := if q.Coprime n then n else 1
def realD (n x y q : ℕ) := (∑ m ∈ (Icc x y).filter (fun m => m ≡ prog n q [MOD q]), F n m) -
  (∑ m ∈ (Icc x y).filter (fun m => m.Coprime q), F n m) / (q.totient:ℝ)

theorem prog_cop (n q : ℕ) : (prog n q).Coprime q := by
  unfold prog
  split
  · exact Nat.Coprime.symm (by assumption)
  · exact Nat.coprime_one_left _

theorem level_ev : ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, Level B n := by
  obtain ⟨B,K,_,hb⟩ := Conjectures.Goldbach.RoughMaximalConvolutionLevelForVaryingPrimeRows 8 1
  refine ⟨B,?_⟩
  filter_upwards [ready_ev B,eventually_ge_atTop K] with n h hk x y hx hxy hyn
  let f := fun m : ℕ => ∑ p ∈ primeBox n, if p ∣ m then wgt n p (m/p) else 0
  let Δ := fun q => (∑ m ∈ (Icc x y).filter (fun m => m ≡ prog n q [MOD q]), f m) -
    (∑ m ∈ (Icc x y).filter (fun m => m.Coprime q), f m) / (q.totient:ℂ)
  have hf (g : ℕ → Prop) [DecidablePred g] :
      (∑ m ∈ (Icc x y).filter g, f m) = (↑(∑ m ∈ (Icc x y).filter g, F n m):ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hm).1
    exact rough_repr (hx.trans_le h1) (h2.trans hyn)
  have he (q : ℕ) (hq : q ∈ core B n) : ‖Δ q‖ = |disc n (Icc x y) q| := by
    unfold Δ
    rw [hf,hf,← Complex.ofReal_natCast (q.totient),← Complex.ofReal_div,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,prog,ite_eq_left (mem_filter.mp hq).2]
    rfl
  have hh := hb n (Q B n) hk (by have := h.big; omega) (Q_pos h) (Q_sqrt h.toSize B)
    (wgt n) (fun _ _ _ _ hw => wgt_support h hw)
    (fun k _ => ⟨turn n k,fun p _ => turn_range n k p,fun _ _ _ _ hp => turn_diff n k hp⟩)
    (prog n) (fun _ => x) (fun _ => y)
    (fun q _ => ⟨prog_cop n q,by omega,hxy,hyn⟩)
  change ∑ q ∈ Icc 1 (Q B n), τ q^1 * ‖Δ q‖ ≤ (n:ℝ)/L n^8 at hh
  simp only [pow_one] at hh
  refine le_trans ?_ hh
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show core B n ⊆ Icc 1 (Q B n)
    from filter_subset _ _) fun q _ _ => mul_nonneg (τ_nn q) (norm_nonneg _))
  exact sum_le_sum fun q hq => by rw [he q hq]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B m k p q x y r : ℕ} {D : Finset ℕ}

def bad (n k : ℕ) (D : Finset ℕ) :=
  D.filter fun m => ¬m.Coprime k ∧ F n m ≠ 0

set_option maxRecDepth 8192 in
theorem bad_factor (h : Size n) (hk : 1 ≤ k) (hm : m ∈ bad n k D) :
    ∃ p ∈ k.divisors, X n^30 ≤ (p:ℝ) ∧ p ∣ m := by
  obtain ⟨_,hc,hf⟩ := mem_filter.mp hm
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m.gcd k ≠ 1 from hc)
  obtain ⟨hm,hk'⟩ := Nat.dvd_gcd_iff.mp hd
  refine ⟨p,Nat.mem_divisors.mpr ⟨hk',Nat.ne_of_gt hk⟩,?_,hm⟩
  exact (pow_le_pow_right₀ h.x1 (by decide : 30 ≤ 200)).trans (rough_factor h hf hp hm).le

theorem W_sub (h : Size n) : W n ⊆ Icc 1 n :=
  fun _ hm => mem_Icc.mpr ⟨(W_info hm).1,(W_info hm).2.1.le⟩

theorem bad_count (h : Size n) (hk : 1 ≤ k) (hkn : k ≤ n) (hD : D ⊆ W n) :
    ((bad n k D).card:ℝ) ≤ (n:ℝ)/X n^29 := by
  let A := k.divisors.filter fun p : ℕ => X n^30 ≤ p
  have hh : bad n k D ⊆ A.biUnion (fun p => D.filter (p ∣ ·)) := by
    intro m hm
    obtain ⟨p,hp,hu,hd⟩ := bad_factor h hk hm
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hu⟩,mem_filter.mpr ⟨(mem_filter.mp hm).1,hd⟩⟩
  have hp := h.xp
  refine (Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ A, (n:ℝ)/X n^30 := by
      refine sum_le_sum fun p hp' => ?_
      exact ((Nat.cast_le.mpr (count_dvd (hD.trans (W_sub h)) p)).trans Nat.cast_div_le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (mem_filter.mp hp').2)
    _ ≤ X n * ((n:ℝ)/X n^30) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_filter_le _ _)).trans (h.τX hk hkn)) (by positivity)
    _ = _ := by field_simp

theorem omit_bad (h : Size n) (hk : 1 ≤ k) (hkn : k ≤ n) (hD : D ⊆ W n)
    (g : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hg : ∀ m ∈ D, |g m| ≤ C) (hz : ∀ m ∈ D, m.Coprime k → g m = 0) :
    |∑ m ∈ D, F n m * g m| ≤ ((n:ℝ)/X n^29)*C := by
  have he : (∑ m ∈ D, F n m*g m) = ∑ m ∈ bad n k D, F n m*g m := by
    symm
    refine sum_subset (filter_subset _ _) fun m hm hnm => ?_
    by_cases hh : F n m = 0
    · rw [hh,zero_mul]
    have hmk : m.Coprime k := Classical.byContradiction fun hv => hnm (mem_filter.mpr ⟨hm,hv,hh⟩)
    rw [hz m hm hmk,mul_zero]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bad_count h hk hkn hD) hc)
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun m hm => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (F_abs _ _)).trans (hg m (mem_filter.mp hm).1)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B k q m x y : ℕ} {D : Finset ℕ}

def init (n k : ℕ) := (W n).filter fun m => k < n-m
def spread (n : ℕ) (D : Finset ℕ) (q : ℕ) :=
  (∑ m ∈ D.filter (fun m => m ≡ n [MOD q]), F n m) -
  (∑ m ∈ D, F n m) / (q.totient:ℝ)

theorem W_gt (h : Size n) (hm : m ∈ W n) : 1 < m := by
  have := (W_info hm).2.2.1
  have := h.big
  omega

theorem init_zero (n : ℕ) : init n 0 = W n := filter_eq_self.mpr
  (fun m hm => Nat.sub_pos_of_lt (W_info hm).2.1)

theorem init_level (h : Size n) (hl : Level B n) (k : ℕ) :
    ∑ q ∈ core B n, τ q * |disc n (init n k) q| ≤ (n:ℝ)/L n^8 := by
  rcases (init n k).eq_empty_or_nonempty with hz|hh
  · rw [hz]; simp [disc]; positivity
  let x := (init n k).min' hh
  let y := (init n k).max' hh
  have hx : x ∈ init n k := min'_mem _ _
  have hy : y ∈ init n k := max'_mem _ _
  have hx' := (mem_filter.mp hx).1
  have hy' := (mem_filter.mp hy).1
  have he : init n k = Icc x y := by
    ext m
    rw [mem_Icc]
    refine ⟨fun hm => ⟨min'_le _ _ hm,le_max' _ _ hm⟩,?_⟩
    obtain ⟨ha,hb,hc,hd⟩ := W_info hx'
    obtain ⟨he,hf,hg,hi⟩ := W_info hy'
    have hk := (mem_filter.mp hy).2
    simp only [init,mem_filter,W,mem_range]
    omega
  rw [he]
  exact hl x y (W_gt h hx') (min'_le _ _ hy) (W_info hy').2.1.le

theorem omit_cop (h : Size n) (hq : 1 ≤ q) (hqn : q ≤ n) (hD : D ⊆ W n) :
    |(∑ m ∈ D, F n m) - ∑ m ∈ D.filter (fun m => m.Coprime q), F n m| ≤
      (n:ℝ) / X n^29 := by
  have he (m : ℕ) : F n m - (if m.Coprime q then F n m else 0) =
      F n m * (if m.Coprime q then 0 else 1) := by split <;> ring
  rw [sum_filter,← sum_sub_distrib]
  simp_rw [he]
  simpa only [mul_one] using omit_bad h hq hqn hD (fun m => if m.Coprime q then 0 else 1)
    1 zero_le_one (by intro m _; split <;> norm_num) (fun m _ hm => ite_eq_left hm)

theorem spread_le (h : Size n) (hq : 1 ≤ q) (hqn : q ≤ n) (hD : D ⊆ W n) :
    |spread n D q| ≤ |disc n D q| + (n:ℝ) / X n^29 * (τ q / q) := by
  have hp := h.xp
  rw [spread,disc]
  refine (abs_sub_le _ ((∑ m ∈ D.filter (fun m => m.Coprime q), F n m) /
    (q.totient:ℝ)) _).trans ?_
  apply add_le_add le_rfl
  rw [abs_sub_comm,← sub_div,abs_div,abs_of_nonneg (phi_pos hq).le]
  rw [div_eq_mul_one_div]
  exact mul_le_mul (omit_cop h hq hqn hD) (phi_inv hq) (by positivity) (by positivity)

theorem core_sub (B n : ℕ) : core B n ⊆ Icc 1 (Q B n) := filter_subset _ _

theorem spread_level (h : Size n) (hl : Level B n) (k : ℕ) :
    ∑ q ∈ core B n, τ q * |spread n (init n k) q| ≤ 2 * ((n:ℝ)/L n^8) := by
  have hp := h.xp
  have hv := L_pos n
  refine (sum_le_sum (g := fun q => τ q * |disc n (init n k) q| +
    (n:ℝ)/X n^29 * (τ q^2/q)) ?_).trans ?_
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_Icc.mp (core_sub _ _ hq)
    refine (mul_le_mul_of_nonneg_left (spread_le h h1 (h2.trans (Q_n h B))
      (show init n k ⊆ W n from filter_subset _ _)) (τ_nn q)).trans_eq ?_
    ring
  rw [sum_add_distrib,← mul_sum,two_mul]
  refine add_le_add (init_level h hl k) ?_
  have ht : (∑ q ∈ core B n, τ q^2 / q) ≤ L n^4 :=
    (sum_le_sum_of_subset_of_nonneg (core_sub B n) (fun _ _ _ => by positivity)).trans
      (τ_harmonic 2 h.pos (Q_n h B))
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ) / X n^29)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left ((h.lpow (by decide)).trans
    (le_self_pow₀ h.x1 (by decide))) (Nat.cast_nonneg n)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B k q m x y : ℕ} {D : Finset ℕ}

def step (k : ℕ) := l (k+1) - l k

theorem step_nn (k : ℕ) : 0 ≤ step k := by
  rcases k with _|k
  · norm_num [step,l]
  · exact sub_nonneg.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ _)))

theorem steps (n : ℕ) : ∑ k ∈ range n, step k = l n := by
  unfold step; rw [sum_range_sub]; simp [l]

theorem log_kernel (n m : ℕ) :
    l (n-m) = ∑ k ∈ range n, if k < n-m then step k else 0 := by
  rw [← sum_filter,← steps (n-m),show (range n).filter (· < n-m) = range (n-m) by
    ext k; simp; omega]

theorem log_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ W n, l (n-m) * f m) =
      ∑ k ∈ range n, step k * (∑ m ∈ init n k, f m) := by
  simp_rw [log_kernel,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [init,sum_filter,mul_sum]
  exact sum_congr rfl fun m _ => by split <;> simp

theorem log_bound (n : ℕ) (f : ℕ → ℝ) {C : ℝ}
    (hc : ∀ k, |∑ m ∈ init n k, f m| ≤ C) :
    |∑ m ∈ W n, l (n-m) * f m| ≤ l n * C := by
  rw [log_sum,← steps n,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_nonneg (step_nn k)]
  exact mul_le_mul_of_nonneg_left (hc k) (step_nn k)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B k q m x y : ℕ} {D : Finset ℕ} {g : ℕ → ℝ}

def kernel (n q m : ℕ) : ℝ := (if q ∣ n-m then 1 else 0) - 1/(q.totient:ℝ)
def err (B n : ℕ) (g : ℕ → ℝ) (m : ℕ) :=
  F n m * (∑ q ∈ core B n, g q * kernel n q m)

theorem kernel_sum (hD : D ⊆ W n) (q : ℕ) :
    (∑ m ∈ D, F n m * kernel n q m) = spread n D q := by
  rw [spread,sum_filter,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hu := (W_info (hD hm)).2.1.le
  simp only [kernel,mul_sub,mul_ite,mul_one,mul_zero,Nat.modEq_iff_dvd' hu,← mul_div_assoc]

theorem err_sum (B : ℕ) (hD : D ⊆ W n) (g : ℕ → ℝ) :
    (∑ m ∈ D, err B n g m) = ∑ q ∈ core B n, g q * spread n D q := by
  simp only [err,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← kernel_sum hD,mul_sum]
  exact sum_congr rfl fun m _ => mul_left_comm _ _ _

theorem err_init (h : Size n) (hl : Level B n) (k : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ q ∈ core B n, |g q| ≤ C * τ q) :
    |∑ m ∈ init n k, err B n g m| ≤ C * (2 * ((n:ℝ)/L n^8)) := by
  rw [err_sum B (show init n k ⊆ W n from filter_subset _ _)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (spread_level h hl k) hc)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg q hq) (abs_nonneg _)

theorem err_const (h : Size n) (hl : Level B n) :
    |∑ m ∈ W n, err B n (b B n 0) m| ≤ (3*L n) * (2 * ((n:ℝ)/L n^8)) := by
  have hv := L_pos n
  rw [← init_zero n]
  refine err_init h hl 0 (by positivity) fun q hq => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp (core_sub _ _ hq)
  exact b_le B (by rw [abs_zero]; exact hv.le) h1 (h2.trans (Q_n h B))

theorem err_lead (h : Size n) (hl : Level B n) (k : ℕ) :
    |∑ m ∈ init n k, err B n (lead n) m| ≤ 2 * ((n:ℝ)/L n^8) := by
  refine le_trans (err_init h hl k zero_le_one ?_) (one_mul _).le
  intro q hq
  rw [one_mul]
  exact (lead_le _ _).trans (τ_one (mem_Icc.mp (core_sub _ _ hq)).1)

theorem err_affine (B n m : ℕ) (w : ℝ) :
    err B n (b B n w) m = err B n (b B n 0) m + w * err B n (lead n) m := by
  simp only [err,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun q _ => by rw [b_affine B n q w]; ring

def coreTerm (B n m : ℕ) := divSum (core B n) (b B n (l (n-m))) (n-m)

theorem core_id (B n m : ℕ) :
    F n m * coreTerm B n m - F n m * mean B n (l (n-m)) =
      err B n (b B n (l (n-m))) m := by
  rw [← mul_sub,err,coreTerm,divSum,mean,core,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  simp only [kernel,mul_sub,mul_ite,mul_one,mul_zero,← mul_div_assoc]

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B k q m x y : ℕ} {D : Finset ℕ} {g : ℕ → ℝ}

theorem core_error (h : Size n) (hl : Level B n) :
    |(∑ m ∈ W n, F n m * coreTerm B n m) -
      ∑ m ∈ W n, F n m * mean B n (l (n-m))| ≤ (n:ℝ)/L n^5 := by
  rw [← sum_sub_distrib]
  simp_rw [core_id,err_affine B n _ (l _)]
  rw [sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (err_const h hl)
    (log_bound n _ (err_lead h hl))).trans ?_)
  have hv := L_pos n
  have hn := h.nr
  have h1 := l_le h.pos le_rfl
  have h2 : 8 ≤ L n^2 := by nlinarith only [h.large]
  field_simp
  nlinarith only [h2,h1,mul_le_mul_of_nonneg_left h2 hv.le]

theorem divSum_bound (h : Size n) (hD : D ⊆ Icc 1 n) (hx : 1 ≤ x) (hxn : x ≤ n) (B : ℕ) :
    |divSum D (b B n (l x)) x| ≤ X n^3 := by
  have hp := h.xp
  rw [divSum,← sum_filter]
  have hs : D.filter (· ∣ x) ⊆ x.divisors := fun _ hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,Nat.ne_of_gt hx⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (X n^2) ?_).trans ?_
  · intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp (hD (mem_filter.mp hd).1)
    exact b_X h B (l_abs hx hxn) hd1 hd2
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans
    (h.τX hx hxn)) (sq_nonneg _)).trans_eq (pow_succ' _ 2).symm

theorem core_full (B : ℕ) (hm : m ∈ W n) (hc : m.Coprime n) :
    short B n (n-m) = coreTerm B n m := by
  rw [short,coreTerm,divSum,divSum,← sum_filter,← sum_filter,core,filter_filter]
  congr 1
  refine filter_congr fun q _ => ?_
  have hh := (Nat.coprime_sub_self_left (W_info hm).2.1.le).mpr hc.symm
  have hn : (n-m).Coprime n := by
    have h2 := (Nat.coprime_sub_self_right (Nat.sub_le n m))
    rw [Nat.sub_sub_self (W_info hm).2.1.le] at h2
    exact h2.mp hh
  exact ⟨fun hq => ⟨hn.of_dvd_left hq,hq⟩,And.right⟩

theorem miss_bound (h : Size n) (B : ℕ) :
    |(∑ m ∈ W n, F n m * short B n (n-m)) - ∑ m ∈ W n, F n m * coreTerm B n m| ≤
      (n:ℝ)/L n^5 := by
  have hp := h.xp
  have hv := L_pos n
  simp only [← sum_sub_distrib,← mul_sub]
  refine (omit_bad h h.pos le_rfl (Subset.refl _) (fun m => short B n (n-m) - coreTerm B n m)
    (2*X n^3) (by positivity) ?_ ?_).trans ?_
  · intro m hm
    have hx := Nat.sub_pos_of_lt (W_info hm).2.1
    have hh := Nat.sub_le n m
    have h1 := Icc_subset_Icc (le_refl 1) (Q_n h B)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (divSum_bound h h1 hx hh B)
      (divSum_bound h ((core_sub B n).trans h1) hx hh B))
  · exact fun m hm hc => sub_eq_zero.mpr (core_full B hm hc)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := h.xstep (by linarith only [h.xbig] : 2 ≤ X n) 3
  refine (mul_le_mul h1 (h.lpow (by decide : 5 ≤ 1000)) (by positivity) (by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ h.x1 (by decide)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B k q m x y : ℕ} {D : Finset ℕ}

def S (n : ℕ) := ∑ m ∈ W n, F n m
def I (n : ℕ) := ∑ x ∈ R n, v n x * lam (n-x)
def J (B n : ℕ) := ∑ m ∈ W n, F n m * short B n (n-m)

theorem reflect_W (hx : x ∈ W n) : n-x ∈ W n := by
  simp only [W,mem_filter,mem_range] at hx ⊢
  omega

theorem reflect_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ R n, f x * lam (n-x)) = ∑ m ∈ W n, F n m * f (n-m) := by
  rw [R,sum_filter]
  refine sum_bij' (fun x _ => n-x) (fun x _ => n-x) (fun _ hx => reflect_W hx)
    (fun _ hx => reflect_W hx) (fun _ hx => Nat.sub_sub_self (W_info hx).2.1.le)
    (fun _ hx => Nat.sub_sub_self (W_info hx).2.1.le) ?_
  intro x hx
  rw [F,Nat.sub_sub_self (W_info hx).2.1.le,ite_mul,zero_mul,mul_comm (lam _)]

theorem J_corner (h : Sparse B n) (hb : Ready (B+100) n) (ha : Approx n) :
    |I n - J B n| ≤ (n:ℝ)/L n / s n := by
  rw [I,J,← reflect_sum n (short B n),← sum_sub_distrib,le_div_iff₀ (s_pos n)]
  refine le_trans ?_ (corner_bound h hb ha)
  apply mul_le_mul_of_nonneg_right _ (s_pos n).le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← sub_mul,abs_mul,lam_abs,mul_one,v_eq h.toReady (R_pos hx),sub_right_comm,sub_self,
    zero_sub,abs_neg]

theorem density_error (h : Ready B n) (ha : Approx n) (ht : Tail n) (hn : Even n) :
    |(∑ m ∈ W n, F n m * mean B n (l (n-m))) - Sigma n * S n| ≤ (n:ℝ)/L n^5 := by
  rw [S,mul_sum,← sum_sub_distrib]
  have hp := h.xp
  have hl := L_pos n
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ W n, 1/X n^2 := by
      refine sum_le_sum fun m hm => ?_
      rw [mul_comm (Sigma n),← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (F_abs n m)).trans
        (mean_close h ha ht hn (l_abs (Nat.sub_pos_of_lt (W_info hm).2.1) (Nat.sub_le n m)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      have hw : (W n).card ≤ n := (card_filter_le _ _).trans_eq (card_range _)
      refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hw)
        (sq_nonneg (X n))).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((h.lpow (by decide : 5 ≤ 1000)).trans (le_self_pow₀ h.x1 (by decide : 2 ≠ 0)))

theorem evaluation (h : Sparse B n) (hb : Ready (B+100) n) (ha : Approx n)
    (ht : Tail n) (hl : Level B n) (hn : Even n) :
    I n ≤ Sigma n * S n + 4*((n:ℝ)/L n/s n) := by
  have h1 := (abs_le.mp (J_corner h hb ha)).2
  have h2 := (abs_le.mp (miss_bound h.toSize B)).2
  have h3 := (abs_le.mp (core_error h.toSize hl)).2
  have h4 := (abs_le.mp (density_error h.toReady ha ht hn)).2
  have hv := L_pos n
  have hs := s_pos n
  have h5 : (n:ℝ)/L n^5 ≤ (n:ℝ)/L n/s n := by
    rw [div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left (s_le n) hv.le).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ (L_one n) (by decide)))
  unfold J at h1
  linarith only [h1,h2,h3,h4,h5]

end ShortSigned
end
