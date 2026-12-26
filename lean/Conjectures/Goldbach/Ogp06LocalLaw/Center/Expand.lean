import Conjectures.Goldbach.Ogp06LocalLaw.Grid.Frame

section
/-! Complex truncated products. Insertion gives a remainder bounded
by the next elementary symmetric polynomial whenever the factors
are contractions and the increment has norm at most one. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift MS789.Bon
open scoped Classical
namespace OGP.Gain.Pairs

def mult (P : Finset ℕ) (x : ℕ → ℝ) (u : ℂ) := ∏ p ∈ P, (1+u*x p)
def short (P : Finset ℕ) (x : ℕ → ℝ) (u : ℂ) (m : ℕ) :=
  ∑ j ∈ range m, u^j * (MS789.Bon.E P x j : ℂ)

variable {P : Finset ℕ} {u : ℂ} {x : ℕ → ℝ} {a : ℕ}

lemma short_succ (P : Finset ℕ) (x : ℕ → ℝ) (u : ℂ) (m : ℕ) :
    short P x u (m+1) = short P x u m + u^m*(MS789.Bon.E P x m:ℂ) := sum_range_succ _ _

lemma short_insert (ha : a ∉ P) (x : ℕ → ℝ) (u : ℂ) (m : ℕ) :
    short (insert a P) x u (m+1) = short P x u (m+1) + u*x a*short P x u m := by
  induction m with
  | zero => simp [short,E_zero]
  | succ m ih =>
    rw [short_succ,ih,short_succ P _ _ (m+1),short_succ P _ _ m,E_insert x ha,
      Complex.ofReal_add,Complex.ofReal_mul,pow_succ]
    ring

lemma contract (hu : ‖1+u‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖1+u*t‖ ≤ 1 := by
  rw [show 1+u*(t:ℂ) = ((1-t:ℝ):ℂ) + (1+u)*t by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht'),
    Real.norm_of_nonneg ht]
  linarith only [mul_le_mul_of_nonneg_right hu ht]

lemma mult_bound (hu : ‖1+u‖ ≤ 1) (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) :
    ‖mult P x u‖ ≤ 1 := by
  rw [mult,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => contract hu (hx p hp).1 (hx p hp).2

theorem short_error (hu : ‖1+u‖ ≤ 1) (hu' : ‖u‖ ≤ 1)
    (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) (m : ℕ) :
    ‖mult P x u - short P x u m‖ ≤ MS789.Bon.E P x m := by
  induction P using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp [mult,short,E_zero]
    | succ m =>
      have h (j : ℕ) : MS789.Bon.E ∅ x (j+1) = 0 := by
        simp [MS789.Bon.E,powersetCard_eq_empty.mpr (by simp : (∅:Finset ℕ).card < j+1)]
      simp [mult,short,sum_range_succ',h,E_zero]
  | @insert a P ha ih =>
    have hx' (p) (hp : p ∈ P) := hx p (mem_insert_of_mem hp)
    have ht := (hx a (mem_insert_self _ _)).1
    cases m with
    | zero =>
      simpa only [short,range_zero,sum_empty,sub_zero,E_zero] using mult_bound hu hx
    | succ m =>
      have he : mult (insert a P) x u - short (insert a P) x u (m+1) =
          (mult P x u - short P x u (m+1)) + u*x a*(mult P x u - short P x u m) := by
        rw [short_insert ha,mult,prod_insert ha,mult]
        ring
      rw [he,E_insert x ha]
      refine (norm_add_le _ _).trans (add_le_add (ih hx' _) ?_)
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
      exact mul_le_mul (mul_le_of_le_one_left ht hu') (ih hx' _) (norm_nonneg _) ht

end OGP.Gain.Pairs
end
end

section
/-! Compare the layers of two truncated products using reduced residues. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical
namespace OGP.Gain.Pairs

namespace Sample

def valC (A : Sample) (g : ℕ → ℂ) := ∑ n ∈ A.s, (A.w n:ℂ) * g n

variable (A : Sample)

lemma valC_real (g : ℕ → ℝ) : A.valC (fun n => (g n:ℂ)) = (A.eval g:ℂ) := by
  simp only [valC,eval,Complex.ofReal_sum,Complex.ofReal_mul]

lemma valC_const (z : ℂ) : A.valC (fun _ => z) = A.total * z := by
  rw [valC,total,Complex.ofReal_sum,sum_mul]

lemma valC_mul (z : ℂ) (g : ℕ → ℂ) :
    A.valC (fun n => z*g n) = z*A.valC g := by
  rw [valC,valC,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma valC_sum {ι : Type} (s : Finset ι) (g : ι → ℕ → ℂ) :
    A.valC (fun n => ∑ i ∈ s, g i n) = ∑ i ∈ s, A.valC (g i) := by
  simp only [valC,mul_sum]
  rw [sum_comm]

lemma valC_le {f g : ℕ → ℂ} {b : ℕ → ℝ} (h : ∀ n ∈ A.s, ‖f n - g n‖ ≤ b n) :
    ‖A.valC f - A.valC g‖ ≤ A.eval b := by
  rw [valC,valC,← sum_sub_distrib,eval]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (A.nn n hn)]
  exact mul_le_mul_of_nonneg_left (h n hn) (A.nn n hn)

lemma valC_bound {f g : ℕ → ℂ} {b : ℝ} (h : ∀ n ∈ A.s, ‖f n - g n‖ ≤ b) :
    ‖A.valC f - A.valC g‖ ≤ A.total * b :=
  (A.valC_le (b := fun _ => b) h).trans_eq (A.const b)

end Sample

def layer (P : Finset ℕ) (x : ℕ → ℕ → ℝ) (m n : ℕ) :=
  MS789.Bon.E P (x n) m

variable {N m j : ℕ} {Y : ℝ} {A : Sample} {P : Finset ℕ} {u : ℂ} {h : ℤ}

structure Truncates (N : ℕ) (h : ℤ) (Y : ℝ) (P : Finset ℕ) (m : ℕ) : Prop where
  primes : ∀ p ∈ P, Admissible N h p
  modulus : ∀ J ⊆ P, J.card ≤ m → ((∏ p ∈ J, p:ℕ):ℝ) ≤ Y

def fee (P : Finset ℕ) (Y : ℝ) (j : ℕ) := (P.card.choose j : ℝ)*(1/Y^4)

lemma layer_eval (A : Sample) (P : Finset ℕ) (x : ℕ → ℕ → ℝ) (j : ℕ) :
    A.eval (layer P x j) =
      ∑ J ∈ P.powersetCard j, A.eval (fun n => ∏ p ∈ J, x n p) :=
  A.sum _ (fun J n => ∏ p ∈ J, x n p)

lemma AP.layer (ha : AP N Y A) (hp : Truncates N h Y P m) (hj : j ≤ m) :
    |A.eval (layer P (hit h) j) - A.eval (layer P rho j)| ≤ fee P Y j := by
  rw [layer_eval,layer_eval,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1/Y^4) ?_).trans_eq ?_)
  · intro J hJ
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hJ
    exact ha.compare (fun p h => hp.primes _ (hs h)) (hp.modulus J hs (he.trans_le hj))
  rw [nsmul_eq_mul,card_powersetCard]
  rfl

lemma short_eval (A : Sample) (P : Finset ℕ) (x : ℕ → ℕ → ℝ) (u : ℂ) (m : ℕ) :
    A.valC (fun n => short P (x n) u m) =
      ∑ j ∈ range m, u^j * (A.eval (layer P x j):ℂ) := by
  rw [show (fun n => short P (x n) u m) =
    (fun n => ∑ j ∈ range m, u^j*(layer P x j n:ℂ)) from rfl,
    A.valC_sum _ (fun j n => u^j*(layer P x j n:ℂ))]
  exact sum_congr rfl fun j _ => by rw [A.valC_mul,A.valC_real]

lemma AP.short (ha : AP N Y A) (hp : Truncates N h Y P m) (hu : ‖u‖ ≤ 1) :
    ‖A.valC (fun n => short P (hit h n) u m) - A.valC (fun n => short P (rho n) u m)‖ ≤
      ∑ j ∈ range m, fee P Y j := by
  rw [short_eval A P (hit h),short_eval A P rho,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
    (ha.layer hp (mem_range.mp hj).le)

end OGP.Gain.Pairs
end
end

section
/-! The last factorial moment bounds both remainders. The cost of
transferring every lower moment is summed over the same layers. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical
namespace OGP.Gain.Pairs

variable {N m : ℕ} {Y y : ℝ} {A : Sample} {P : Finset ℕ} {u : ℂ} {h : ℤ}

lemma product_comparison (A : Sample) (P : Finset ℕ) (x : ℕ → ℕ → ℝ) (m : ℕ)
    (hu : ‖1+u‖ ≤ 1) (hu' : ‖u‖ ≤ 1) (hx : ∀ n ∈ A.s, ∀ p ∈ P, 0 ≤ x n p ∧ x n p ≤ 1) :
    ‖A.valC (fun n => mult P (x n) u) - A.valC (fun n => short P (x n) u m)‖ ≤
      A.eval (layer P x m) :=
  A.valC_le (fun n hn => short_error hu hu' (hx n hn) m)

lemma remainder (hp : ∀ p ∈ P, Nat.Prime p) (hy : 1 ≤ y) (hm : 32*y ≤ (m:ℝ))
    (he : ∀ n ∈ A.s, expected P n ≤ 2*y) :
    A.eval (layer P rho m) ≤ A.total * Real.exp (-y) := by
  refine A.bound fun n hn => ?_
  have hr (p) (hb : p ∈ P) := rho_bounds n p (hp p hb)
  exact (MS789.Bon.E_le P (rho n) m hr).trans
    (sieve_factorial hy (sum_nonneg fun p h => (hr p h).1) (he n hn) hm)

lemma AP.products (ha : AP N Y A) (hp : Truncates N h Y P m)
    (hu : ‖1+u‖ ≤ 1) (hu' : ‖u‖ ≤ 1) (hy : 1 ≤ y) (hm : 32*y ≤ (m:ℝ))
    (he : ∀ n ∈ A.s, expected P n ≤ 2*y) :
    ‖A.valC (fun n => mult P (hit h n) u) - A.valC (fun n => mult P (rho n) u)‖ ≤
      2*A.total * Real.exp (-y) + ∑ j ∈ range (m+1), fee P Y j := by
  have h₁ := product_comparison A P (hit h) m hu hu' (fun n _ p _ => hit_range h n p)
  have h₂ := ha.short hp hu'
  have h₃ := product_comparison A P rho m hu hu' (fun n _ p hb => rho_bounds n p (hp.primes _ hb).1)
  rw [norm_sub_rev] at h₃
  have hc := remainder (fun _ hb => (hp.primes _ hb).1) hy hm he
  have hv := (abs_le.mp (ha.layer hp le_rfl)).2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ h₃))).trans ?_)
  rw [sum_range_succ]
  linarith only [hc,hv]

lemma layer_cost {Z : ℝ} (hz : 1 ≤ Z) (hY : 1 ≤ Y) (hm : (m:ℝ)+1 ≤ Y)
    (hp : (P.card:ℝ) ≤ Z) (hu : Z^m ≤ Y) :
    ∑ j ∈ range (m+1), fee P Y j ≤ 1/Y := by
  have hy := zero_lt_one.trans_le hY
  refine (sum_le_card_nsmul _ _ (Y*(1/Y^4)) ?_).trans ?_
  · intro j hj
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 1/Y^4)
    refine (Nat.cast_le.mpr (Nat.choose_le_pow P.card j)).trans ?_
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hp j).trans
      ((pow_le_pow_right₀ hz (Nat.le_of_lt_succ (mem_range.mp hj))).trans hu)
  rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ Y*(1/Y^4))).trans ?_
  field_simp
  exact hY

lemma mult_hit (P : Finset ℕ) (h : ℤ) (n : ℕ) (z : ℂ) :
    mult P (hit h n) (z-1) = z^(hits P (index h n)).card := by
  rw [mult,← prod_const,hits,prod_filter]
  refine prod_congr rfl fun p _ => ?_
  rw [hit_index]
  split <;> simp

end OGP.Gain.Pairs
end
end

section
/-! A uniform exponential approximation for the model conditional on n. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical
namespace OGP.Gain.Pairs

variable {y b L : ℝ} {P : Finset ℕ} {u : ℂ} {n p : ℕ}

lemma exp_contract (hu : ‖1+u‖ ≤ 1) (hb : 0 ≤ b) :
    ‖Complex.exp (u*b)‖ ≤ 1 := by
  have hh := (Complex.re_le_norm (1+u)).trans hu
  rw [Complex.add_re,Complex.one_re] at hh
  rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hb

lemma poisson_factor (hu : ‖u‖ ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ‖1+u*b - Complex.exp (u*b)‖ ≤ b^2 := by
  have hz : ‖u*b‖ ≤ b := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left hb hu
  rw [norm_sub_rev,← sub_sub]
  exact (Complex.norm_exp_sub_one_sub_id_le (hz.trans hb')).trans
    (pow_le_pow_left₀ (norm_nonneg _) hz _)

lemma poisson_model (hu : ‖1+u‖ ≤ 1) (hu' : ‖u‖ ≤ 1) (hp : ∀ p ∈ P, Nat.Prime p)
    (n : ℕ) :
    ‖mult P (rho n) u - Complex.exp (u * expected P n)‖ ≤ ∑ p ∈ P, rho n p ^ 2 := by
  induction P using Finset.induction_on with
  | empty => simp [mult,expected]
  | @insert a P ha ih =>
    have hp' (p) (h : p ∈ P) := hp p (mem_insert_of_mem h)
    obtain ⟨h₁,h₂⟩ := rho_bounds n a (hp a (mem_insert_self _ _))
    have hm := mult_bound hu (x := rho n) (P := P) (fun p h => rho_bounds _ _ (hp' p h))
    rw [show mult (insert a P) (rho n) u = (1+u*rho n a) * mult P (rho n) u from prod_insert ha,
      show expected (insert a P) n = rho n a + expected P n from sum_insert ha,
      Complex.ofReal_add,mul_add u,Complex.exp_add,sum_insert ha]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (u*rho n a)*mult P (rho n) u) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hm).trans (poisson_factor hu' h₁ h₂))
      ((mul_le_of_le_one_left (norm_nonneg _) (exp_contract hu h₁)).trans (ih hp'))

lemma exp_compare (hu : ‖1+u‖ ≤ 1) (hy : 0 ≤ y) (hb : ‖u‖ * |b-y| ≤ 1) :
    ‖Complex.exp (u*b) - Complex.exp (u*y)‖ ≤ 2*(‖u‖ * |b-y|) := by
  have hh : ‖u*((b-y:ℝ):ℂ)‖ = ‖u‖ * |b-y| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have he : Complex.exp (u*b) - Complex.exp (u*y) =
      Complex.exp (u*y) * (Complex.exp (u*((b-y:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_sub]
    ring_nf
  rw [he,norm_mul,← hh]
  exact (mul_le_of_le_one_left (norm_nonneg _) (exp_contract hu hy)).trans
    (Complex.norm_exp_sub_one_le (hh.le.trans hb))

lemma rho_small (hp : p.Prime) (hL : 0 < L) (hl : L ≤ p) (n : ℕ) : rho n p ≤ 2/L := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [rho]
  split
  · positivity
  rw [div_le_div_iff₀ (by linarith) hL]
  linarith

lemma poisson_bound (hu : ‖1+u‖ ≤ 1) (hu' : ‖u‖ ≤ 1)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ L ≤ p) (hL : 0 < L) (hy : 0 ≤ y)
    (he : expected P n ≤ 2*y) (hc : ‖u‖ * |expected P n - y| ≤ b) (hb : b ≤ 1) :
    ‖mult P (rho n) u - Complex.exp (u*y)‖ ≤ 4*y/L + 2*b := by
  have hq := poisson_model hu hu' (fun p h => (hp p h).1) n
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hq.trans ?_) ((exp_compare hu hy (hc.trans hb)).trans
      (mul_le_mul_of_nonneg_left hc (by norm_num))))
  calc
    _ ≤ ∑ p ∈ P, 2/L * rho n p := sum_le_sum fun p h => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (rho_small (hp p h).1 hL (hp p h).2 n)
        (rho_bounds _ _ (hp p h).1).1
    _ = 2/L * expected P n := (mul_sum _ _ _).symm
    _ ≤ 4*y/L := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2/L)).trans_eq (by ring)

end OGP.Gain.Pairs
end
end

section
/-! Explicit prime interval and order of truncation for real X.
Only a logarithm of the central parameter is lost from the harmonic mass. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical Real Topology
namespace OGP.Gain.Pairs

def levelAt (X : ℝ) := X^(1/1000:ℝ)

lemma center_top : Tendsto center atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma level_top : Tendsto levelAt atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)

lemma log_power_small {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, Real.log X ^ k ≤ X^r := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop (k:ℝ) hr).eventuallyLE] with X hx h
  simpa only [Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg hx) k),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) r)] using h

lemma log_over_power {s : ℝ} (hs : 0 < s) :
    Tendsto (fun X : ℝ => Real.log X / X^s) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop 1 hs).tendsto_div_nhds_zero

lemma slow_log : ∀ᶠ y : ℝ in atTop, 20*Real.log y ≤ y := by
  filter_upwards [(log_over_power (by norm_num : (0:ℝ)<1)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/20)),eventually_gt_atTop 0] with y h hy
  change Real.log y/y^(1:ℝ) < 1/20 at h
  rw [Real.rpow_one,div_lt_iff₀ hy] at h
  linarith

lemma pool_eq (X : ℝ) : pool X = band (floorW X) (ceilingZ X) := by
  ext p
  rw [mem_band (a := floorW X) (b := ceilingZ X) (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ⟨pool_mem,fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.pos,Nat.le_floor h.2.2⟩,h.1,h.2.1⟩

variable {N p : ℕ} {X : ℝ} {h : ℤ}

lemma pool_centers (hx : 1 < X) (hy : 1 ≤ center X) :
    center (floorW X) = 2*Real.log (center X) ∧
    center (ceilingZ X) = center X - 2*Real.log (center X) := by
  have h₁ := Real.log_pos hx
  have h₂ := zero_lt_one.trans_le hy
  unfold center at h₂
  unfold center floorW ceilingZ
  rw [Real.log_exp,Real.log_exp,
    Real.log_div h₁.ne' (pow_ne_zero _ h₂.ne'),Real.log_pow,Nat.cast_ofNat]
  exact ⟨rfl,rfl⟩

lemma pool_sizes (hx : 1 < X) (hy : 1 ≤ center X) (hv : center X ^ 4 ≤ Real.log X) :
    Real.log X ≤ floorW X ∧ floorW X ≤ ceilingZ X := by
  have h := Real.log_pos hx
  have h' := zero_lt_one.trans_le hy
  constructor
  · exact (Real.exp_log h).symm.le.trans (Real.exp_le_exp.mpr
      (le_self_pow₀ hy (by decide : 2 ≠ 0)))
  unfold floorW ceilingZ
  rw [Real.exp_le_exp,le_div_iff₀ (by exact pow_pos h' 2),← pow_add]
  exact hv

lemma pool_harmonic :
    ∀ᶠ X : ℝ in atTop, |mass (pool X) - center X| ≤ 5*Real.log (center X) := by
  obtain ⟨C,_,hc⟩ := harmonic
  have h4 := Real.tendsto_log_atTop.eventually (log_power_small zero_lt_one 4)
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 2,
    center_top.eventually_ge_atTop 1,center_top.eventually_ge_atTop C,h4,
    (Real.tendsto_log_atTop.comp center_top).eventually_ge_atTop 1]
    with X hx hL hy hC h4 hl
  rw [Real.rpow_one] at h4
  obtain ⟨hw,hz⟩ := pool_sizes hx hy h4
  have hb := hc _ _ (hL.trans hw) hz
  have h : C ≤ Real.log (floorW X) := hC.trans (Real.log_le_log (Real.log_pos hx) hw)
  obtain ⟨he,he'⟩ := pool_centers hx hy
  have hu := hb.trans (div_le_one_of_le₀ h ((zero_le_one.trans hy).trans
    (Real.log_le_log (Real.log_pos hx) hw)))
  rw [he,he',← pool_eq,abs_le] at hu
  change 1 ≤ Real.log (center X) at hl
  rw [abs_le]
  constructor <;> linarith only [hu.1,hu.2,hl]

lemma all_harmonic : ∀ᶠ X : ℝ in atTop, mass (band 0 X) ≤ center X + Real.log (center X) := by
  obtain ⟨C,_,hc⟩ := harmonic
  filter_upwards [eventually_ge_atTop 2,(Real.tendsto_log_atTop.comp center_top).eventually_ge_atTop
    (mass (band 0 2)-center 2+C/Real.log 2)] with X hx h
  have hb := (abs_le.mp (hc _ _ le_rfl hx)).2
  have he : mass (band 0 X) = mass (band 0 2) + mass (band 2 X) := by
    rw [mass_band (by linarith : 0 ≤ X),mass_band (by norm_num : (0:ℝ) ≤ 2),mass_band hx]
    ring
  change mass (band 0 2)-center 2+C/Real.log 2 ≤ Real.log (center X) at h
  linarith only [he,h,hb]

end OGP.Gain.Pairs
end
end

section
/-! The parameters for the central limit theorem hold simultaneously
for every sufficiently large real X, with the level and shift fixed. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical Real Topology
namespace OGP.Gain.Pairs

structure Setup (N : ℕ) (h : ℤ) (X : ℝ) : Prop where
  level : 0 < N
  shift : h ≠ 0
  big : 2 ≤ X
  log_big : 2 ≤ Real.log X
  central : 1000000 ≤ center X
  level_small : (N:ℝ) ≤ Real.log X
  shift_small : (h.natAbs:ℝ) ≤ Real.log X
  square : center X ^ 4 ≤ Real.log X
  room : (Real.log X)^2 ≤ levelAt X
  slow : 20*Real.log (center X) ≤ center X
  positive : 1 ≤ Real.log (center X)
  primes : |mass (pool X) - center X| ≤ 5*Real.log (center X)
  all : mass (band 0 X) ≤ center X + Real.log (center X)

variable {N n p : ℕ} {h : ℤ} {X : ℝ}

lemma setup (hN : 0 < N) (hh : h ≠ 0) : ∀ᶠ X : ℝ in atTop, Setup N h X := by
  filter_upwards [eventually_ge_atTop 2,Real.tendsto_log_atTop.eventually_ge_atTop 2,
    center_top.eventually_ge_atTop 1000000,Real.tendsto_log_atTop.eventually_ge_atTop (N:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (h.natAbs:ℝ),
    Real.tendsto_log_atTop.eventually (log_power_small zero_lt_one 4),
    log_power_small (by norm_num : (0:ℝ) < 1/1000) 2,center_top.eventually slow_log,
    (Real.tendsto_log_atTop.comp center_top).eventually_ge_atTop 1,pool_harmonic,all_harmonic]
    with X h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ ha hb
  rw [Real.rpow_one] at h₆
  exact ⟨hN,hh,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,ha,hb⟩

namespace Setup

lemma one (s : Setup N h X) : 1 < X := lt_of_lt_of_le (by norm_num) s.big
lemma y (s : Setup N h X) : 1 ≤ center X := le_trans (by norm_num) s.central
lemma log_pos (s : Setup N h X) : 0 < Real.log X := Real.log_pos s.one
lemma level_one (s : Setup N h X) : 1 ≤ levelAt X :=
  Real.one_le_rpow s.one.le (by norm_num : (0:ℝ) ≤ 1/1000)
lemma level_le (s : Setup N h X) : levelAt X ≤ X := by
  simpa only [levelAt,Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le s.one.le (by norm_num : (1:ℝ)/1000 ≤ 1)
lemma bottom (s : Setup N h X) : Real.log X ≤ floorW X := (pool_sizes s.one s.y s.square).1
lemma z_one (s : Setup N h X) : 1 ≤ ceilingZ X := Real.one_le_exp
  (div_nonneg s.log_pos.le (sq_nonneg _))

lemma m_lower (X : ℝ) : 32*center X ≤ ((2*sieveOrder X:ℕ):ℝ) := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  unfold sieveOrder center
  linarith only [Nat.le_ceil (16*Real.log (Real.log X))]

lemma mod_bound (s : Setup N h X) :
    ceilingZ X^(2*sieveOrder X) ≤ levelAt X ∧ ((2*sieveOrder X:ℕ):ℝ)+1 ≤ levelAt X := by
  obtain ⟨h₁,h₂⟩ := moduli s.one s.central
  change ((2*sieveOrder X:ℕ):ℝ) ≤ 34*center X at h₂
  have h₃ := pow_le_pow_right₀ s.y (by decide : 2 ≤ 4)
  have h₄ : 34*center X+1 ≤ center X^2 := by nlinarith only [s.central]
  have h₅ : Real.log X ≤ Real.log X ^ 2 :=
    le_self_pow₀ (le_trans (by norm_num) s.log_big) (by decide)
  exact ⟨h₁.trans (Real.rpow_le_rpow_of_exponent_le s.one.le (by norm_num : (1:ℝ)/10000 ≤ 1/1000)),
    (add_le_add_left h₂ 1).trans (h₄.trans (h₃.trans (s.square.trans (h₅.trans s.room))))⟩

lemma z_le (s : Setup N h X) : ceilingZ X ≤ levelAt X := by
  have hu : 0 < ((2*sieveOrder X:ℕ):ℝ) :=
    lt_of_lt_of_le (by linarith only [s.y]) (m_lower X)
  exact (le_self_pow₀ s.z_one (Nat.cast_pos.mp hu).ne').trans s.mod_bound.1

lemma admissible (s : Setup N h X) (hp : p ∈ pool X) : Admissible N h p := by
  obtain ⟨hp,hl,_⟩ := pool_mem hp
  have hm := s.bottom.trans_lt hl
  exact ⟨hp,prime_large hp (Nat.cast_lt.mp (s.level_small.trans_lt hm)) s.level,
    prime_large hp (Nat.cast_lt.mp (s.shift_small.trans_lt hm)) (Int.natAbs_pos.mpr s.shift)⟩

lemma truncates (s : Setup N h X) : Truncates N h (levelAt X) (pool X) (2*sieveOrder X) := by
  refine ⟨fun _ hp => s.admissible hp,fun J hj he => ?_⟩
  rw [Nat.cast_prod]
  exact (sieve_modulus s.one hj he).trans s.mod_bound.1

lemma costs (s : Setup N h X) :
    ∑ j ∈ range (2*sieveOrder X+1), fee (pool X) (levelAt X) j ≤ 1/levelAt X :=
  layer_cost s.z_one s.level_one s.mod_bound.2
    (card_limit (zero_le_one.trans s.z_one) (fun _ hp => (pool_mem hp).1)
      (fun _ hp => (pool_mem hp).2.2)) s.mod_bound.1

end Setup
end OGP.Gain.Pairs
end
end

section
/-! On the central scale, the truncated count behaves like a Poisson
variable of mean log log X, with an explicit characteristic function error. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical Real
namespace OGP.Gain.Pairs

def Fits (X : ℝ) (A : Sample) := ∀ n ∈ A.s, 0 < n ∧ (n:ℝ) ≤ X^2

def shortCount (X : ℝ) (h : ℤ) (n : ℕ) := (hits (pool X) (index h n)).card

variable {N p n : ℕ} {h : ℤ} {X b : ℝ} {A : Sample} {z : ℂ}

lemma grid_fits (k : ℕ) (a : ℕ → ℂ) (hx : 1 ≤ X) : Fits X (Grid.dataAt k a X) := by
  intro n hn
  obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
  exact ⟨hn,(Nat.cast_le.mpr hn').trans (Grid.cut_bounds hx).2⟩

namespace Setup

lemma pool_lower (s : Setup N h X) (hp : p ∈ pool X) :
    p.Prime ∧ Real.log X ≤ p :=
  ⟨(pool_mem hp).1,(s.bottom.trans_lt (pool_mem hp).2.1).le⟩

lemma mass_le_log (s : Setup N h X) : mass (pool X) ≤ Real.log X := by
  have hs := (pow_le_pow_right₀ s.y (by decide : 2 ≤ 4)).trans s.square
  have hh : 2*center X ≤ center X^2 := by nlinarith only [s.central]
  linarith only [hs,hh,(abs_le.mp s.primes).2,s.slow,s.positive]

lemma count_limit (s : Setup N h X) (hn : 0 < n) (hu : (n:ℝ) ≤ X^2) :
    count (pool X) n ≤ 4*Real.log X := by
  have ht : count (pool X) n * (1/2) ≤ Real.log n := by
    refine count_log hn fun p h => ⟨(pool_mem h).1,?_⟩
    exact le_trans (by linarith only [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (s.log_big.trans (s.pool_lower h).2))
  have hb := Real.log_le_log (Nat.cast_pos.mpr hn) hu
  rw [Real.log_pow,Nat.cast_ofNat] at hb
  linarith only [ht,hb]

lemma density_error (s : Setup N h X) (hn : 0 < n) (hu : (n:ℝ) ≤ X^2) :
    |expected (pool X) n - center X| ≤ 11*Real.log (center X) := by
  have hp := s.log_pos
  have he : |expected (pool X) n - mass (pool X)| ≤ 6 := by
    refine (rho_total hp (P := pool X) (fun _ h => s.pool_lower h) n).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left s.mass_le_log
      (by positivity : 0 ≤ 2/Real.log X))
      (mul_le_mul_of_nonneg_right (s.count_limit hn hu) (by positivity))).trans_eq ?_
    field_simp
    ring
  refine (abs_sub_le _ (mass (pool X)) _).trans ((add_le_add he s.primes).trans ?_)
  linarith only [s.positive]

lemma density_le (s : Setup N h X) (hn : 0 < n) (hu : (n:ℝ) ≤ X^2) :
    expected (pool X) n ≤ 2*center X := by
  linarith only [(abs_le.mp (s.density_error hn hu)).2,s.slow,s.positive]

theorem estimate (s : Setup N h X) (ha : AP N (levelAt X) A) (hf : Fits X A)
    (hz : ‖z‖ = 1) (hu : ‖z-1‖ ≤ 1)
    (hc : ‖z-1‖ * (11*Real.log (center X)) ≤ b) (hb : b ≤ 1) :
    ‖A.valC (fun n => z^shortCount X h n) - A.total * Complex.exp ((z-1)*center X)‖ ≤
      2*A.total*Real.exp (-(center X)) + 1/levelAt X + A.total*(4*center X/Real.log X + 2*b) := by
  have hz' : ‖1+(z-1)‖ ≤ 1 := by rw [add_sub_cancel,hz]
  have hd (n) (hn : n ∈ A.s) := s.density_le (hf n hn).1 (hf n hn).2
  have ht := ha.products s.truncates hz' hu s.y (m_lower X) hd
  have he (n : ℕ) (hn : n ∈ A.s) :=
    poisson_bound hz' hu (P := pool X) (fun _ h => s.pool_lower h) s.log_pos
      (zero_le_one.trans s.y) (hd n hn)
      ((mul_le_mul_of_nonneg_left (s.density_error (hf n hn).1 (hf n hn).2)
        (norm_nonneg _)).trans hc) hb
  simp_rw [mult_hit] at ht
  rw [← A.valC_const]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (ht.trans (add_le_add le_rfl s.costs)) (A.valC_bound he))

end Setup
end OGP.Gain.Pairs
end
end
