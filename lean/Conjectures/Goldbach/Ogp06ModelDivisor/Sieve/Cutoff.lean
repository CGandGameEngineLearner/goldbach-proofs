import Conjectures.Goldbach.Ogp06ModelDivisor.Majorant.Ratio

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

def horizon (H : ℕ) := exp (log H / center H ^ 2)
def tenth (H : ℕ) := (H:ℝ)^(1/10:ℝ)
def baseSet (H : ℕ) := primes (horizon H)
def outer (H : ℕ) := band (horizon H) H

lemma tenth_zoom : Zoom tenth := by
  refine ⟨(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    tendsto_natCast_atTop_atTop,?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  exact Real.rpow_le_self_of_one_le (by exact_mod_cast hH) (by norm_num)

lemma horizon_pos (H : ℕ) : 0 < horizon H := Real.exp_pos _

lemma size_le_horizon (h : α < 1) :
    ∀ᶠ H : ℕ in atTop, sizeAt α H ≤ horizon H := by
  filter_upwards [slow (show 0 < 1-α by linarith) 2,centers.eventually_gt_atTop 0,
    logs.eventually_gt_atTop 0] with H h₁ hy hl
  rw [Real.rpow_two] at h₁
  rw [horizon,sizeAt,Real.exp_le_exp,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ log H ^ α)).trans_eq (by
    rw [← Real.rpow_add hl,add_sub_cancel,Real.rpow_one])

lemma horizon_zoom : Zoom horizon := by
  refine ⟨tendsto_atTop_mono' atTop (size_le_horizon (by norm_num : (1:ℝ)/2<1))
    (size_grow (by norm_num)),?_⟩
  filter_upwards [centers.eventually_ge_atTop 1,eventually_gt_atTop 0] with H hy hH
  rw [horizon,← Real.le_log_iff_exp_le (Nat.cast_pos.mpr hH)]
  exact div_le_self (log_nn H) (one_le_pow₀ hy)

lemma horizon_fit : Fits horizon tenth := by
  intro E
  filter_upwards [centers.eventually_ge_atTop (10*E),centers.eventually_gt_atTop 0,
    logs.eventually_gt_atTop 0,eventually_gt_atTop 0] with H he hy hl hH
  rw [tenth,horizon,Real.log_exp,Real.log_rpow (Nat.cast_pos.mpr hH)]
  field_simp
  linarith

lemma head_primes (H : ℕ) : PrimeSet (baseSet H) := primeSet_primes _
lemma outer_primes (H : ℕ) : PrimeSet (outer H) := prime_band _ _

lemma horizon_log (hl : 0 < log H) (hy : 0 < center H) :
    center (horizon H) = center H - 2 * log (center H) := by
  rw [center,horizon,Real.log_exp,Real.log_div hl.ne' (by positivity),Real.log_pow]
  simp only [Nat.cast_ofNat,center]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

lemma outer_high (h : ∀ᶠ p : ℕ in atTop, P p) :
    ∀ᶠ H : ℕ in atTop, ∀ p ∈ outer H, P p := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  filter_upwards [horizon_zoom.grow.eventually_ge_atTop (m:ℝ)] with H hH p hp
  exact hm _ ((Nat.cast_le (α:=ℝ)).mp (hH.trans (((mem_band (horizon_pos H).le
    (Nat.cast_nonneg H)).mp hp).2.1.le)))

lemma center_beats (K C : ℝ) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, K*log (center H)+C ≤ δ*center H := by
  have ht := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ)<1/2 by norm_num)).eventuallyLE
  have hu := (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp centers
  filter_upwards [centers.eventually ht,centers.eventually_ge_atTop 1,
    hu.eventually_ge_atTop ((|K|+|C|)/δ)] with H h₁ hy h₂
  have hy' := zero_lt_one.trans_le hy
  have h₃ : 1 ≤ center H ^ (1/2:ℝ) := Real.one_le_rpow hy (by norm_num)
  change ‖log (center H) ^ (1:ℝ)‖ ≤ ‖center H ^ (1/2:ℝ)‖ at h₁
  simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg (Real.log_nonneg hy),
    abs_of_nonneg (Real.rpow_nonneg hy'.le _)] at h₁
  have h₄ : |K|+|C| ≤ δ*center H^(1/2:ℝ) := by rw [mul_comm];exact (div_le_iff₀ hd).mp h₂
  calc
    _ ≤ |K| * center H ^ (1/2:ℝ) + |C| * center H ^ (1/2:ℝ) := add_le_add (mul_le_mul (le_abs_self _) h₁ (Real.log_nonneg hy) (abs_nonneg _))
        ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h₃))
    _ ≤ δ*center H^(1/2:ℝ) * center H^(1/2:ℝ) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hy',show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]

lemma outer_mass (K : ℝ) (hK : 0 ≤ K) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, K * Gain.Pairs.mass (outer H) ≤ δ*center H := by
  obtain ⟨C,hC,h⟩ := plain_mertens
  filter_upwards [horizon_zoom.grow.eventually h,tendsto_natCast_atTop_atTop.eventually h,
    horizon_zoom.cap,logs.eventually_gt_atTop 0,centers.eventually_gt_atTop 0,
    center_beats (2*K) (2*K*C) hd] with H h₁ h₂ h₃ hl hy hh
  rw [horizon_log hl hy] at h₁
  rw [← plain_mass,outer,unionMass_band _ h₃]
  refine le_trans ?_ hh
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hK
  have h₅ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hK
  linarith only [h₄,h₅]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

def atCost (A : ℕ → ℕ → ℝ) (p j : ℕ) := A p j / (p:ℝ)^j

lemma profile_atCost (hn : smooth S n) (A : ℕ → ℕ → ℝ) :
    profile S (atCost A) n = profile S A n / n := by
  simp only [atCost,profile,prod_div_distrib]
  rw [show (∏ p ∈ S, (p:ℝ)^(n.factorization p)) = n by exact_mod_cast small_eq hn]

lemma bounded_aggregate (hs : PrimeSet S) (ht : ∀ d ∈ T, smooth S d)
    (hk : 1 ≤ K) (hg : ∀ p ∈ S, 2*K ≤ p) (ha : ∀ p ∈ S, ∀ j, 0 ≤ A p j)
    (hb : ∀ p ∈ S, ∀ j, A p j ≤ K^j) :
    ∑ d ∈ T, profile S A d/d ≤ exp (2*K*Gain.Pairs.mass S) := by
  have hl := zero_lt_one.trans_le hk
  have hlocal (p : ℕ) (hp : p ∈ S) (m : ℕ) :
      ∑ j ∈ range m, atCost A p j ≤ exp (2*K/p) := by
    have hp' := (hs _ hp).pos
    have hu : K/p ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
      exact hg p hp
    rw [mul_div_assoc]
    refine le_trans (sum_le_sum fun j _ => ?_) (geom_le_exp (by positivity) hu m)
    rw [atCost,div_pow]
    exact div_le_div_of_nonneg_right (hb p hp j) (by positivity)
  have he := euler_bound hs ht
    (fun p hp j => show 0 ≤ atCost A p j from div_nonneg (ha p hp j) (by positivity)) hlocal
  rw [← sum_congr rfl (fun d hd => profile_atCost (ht d hd) A)]
  refine he.trans_eq ?_
  rw [Gain.Pairs.mass,mul_sum,Real.exp_sum]
  simp [div_eq_mul_inv]

lemma outer_euler (ha : Rising A) (J : ℕ) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ T : Finset ℕ, (∀ n ∈ T, smooth (outer H) n) →
    ∑ d ∈ T, profile (outer H) (fun p j => A p j ^ J) d/d ≤ log H ^ δ := by
  obtain ⟨K,hk,h⟩ := ha.growth
  have hK := one_le_pow₀ hk (n:=J)
  have ht : ∀ᶠ p : ℕ in atTop, 2*K^J ≤ p := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [outer_high h,outer_high ht,outer_mass (2*K^J) (by linarith) hd,
    logs.eventually_gt_atTop 0] with H h₁ h₂ h₃ hl T hT
  have hs := outer_primes H
  refine le_trans (bounded_aggregate hs hT hK h₂
    (fun p hp j => pow_nonneg (ha.pos (hs _ hp) j).le J) ?_) ?_
  · intro p hp j
    have h₄ := (le_abs_self _).trans (h₁ p hp (hs _ hp) j)
    rw [← pow_mul,mul_comm J,pow_mul]
    exact pow_le_pow_left₀ (ha.pos (hs p hp) _).le h₄ _
  rw [Real.rpow_def_of_pos hl,Real.exp_le_exp,mul_comm _ δ]
  exact h₃

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

lemma small_make (S : Finset ℕ) (n : ℕ) : small S n = make S (fun p _ => n.factorization p) :=
  (prod_attach S (fun p => p^(n.factorization p))).symm

lemma small_smooth (hs : PrimeSet S) (n : ℕ) : smooth S (small S n) := by
  rw [small_make]
  exact make_smooth hs _

lemma val_small (hs : PrimeSet S) (hp : p ∈ S) (n : ℕ) :
    (small S n).factorization p = n.factorization p := by
  rw [small_make,val_make hs _ hp]

lemma small_dvd (hs : PrimeSet S) (hn : 0 < n) : small S n ∣ n :=
  ((small_smooth hs n).le hn).mpr (fun _ hp => (val_small hs hp n).le)

lemma small_profile (hs : PrimeSet S) (A : ℕ → ℕ → ℝ) (n : ℕ) :
    profile S A (small S n) = profile S A n :=
  prod_congr rfl fun p hp => congrArg (A p) (val_small hs hp _)

lemma small_full (hs : PrimeSet S) (hn : 0 < n) (hd : d ∈ divisors S n) :
    d ∣ small S n := by
  obtain ⟨hd,hf⟩ := mem_filter.mp hd
  exact (hf.le (small_pos hs n)).mpr fun p hp => by
    rw [val_small hs hp]
    exact (hf.le hn).mp (Nat.mem_divisors.mp hd).1 _ hp

lemma small_short (hs : PrimeSet S) (hn : n ∈ Icc 1 H) :
    small S n ∈ short S H := by
  obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
  exact (short_mem (Nat.cast_nonneg H)).mpr ⟨small_smooth hs n,
    Nat.cast_le.mpr ((Nat.le_of_dvd hn (small_dvd hs hn)).trans hn')⟩

lemma multiples_card (hd : 0 < d) (H : ℕ) :
    (((Icc 1 H).filter (fun n => d ∣ n)).card:ℝ) ≤ H*(1/(d:ℝ)) := by
  rcases H.eq_zero_or_pos with rfl|hH
  · simp
  have hx := Nat.cast_pos (α:=ℝ) |>.mpr hH
  have hc := (div_le_iff₀ hx).mp (plain_density hd hx)
  rw [mul_comm,Nat.floor_natCast] at hc
  rw [← one_mul (((Icc 1 H).filter (fun n => d ∣ n)).card:ℝ),mul_comm,← nsmul_eq_mul,
    ← sum_const,sum_filter]
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) hc
  by_cases h : d ∣ n <;> simp [mask,plain,h]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

lemma sum_by_small {P₀ : Finset ℕ} (hs : PrimeSet S) (hw : ∀ d, 0 ≤ W d)
    (ht : T ⊆ Icc 1 H) (hd : ∀ n ∈ T, small S n ∈ P₀) :
    ∑ n ∈ T, W (small S n) ≤ (H:ℝ) * ∑ d ∈ P₀, W d / d := by
  have hi (n : ℕ) (hn : n ∈ T) :
      W (small S n) ≤ ∑ d ∈ P₀, (if d ∣ n then W d else 0) := by
    refine le_trans ?_ (single_le_sum (s:=P₀) (f:=fun d => if d ∣ n then W d else 0)
      (fun d _ => by split;exact hw d;exact le_rfl) (hd n hn))
    rw [ite_eq_left (small_dvd hs (mem_Icc.mp (ht hn)).1)]
  refine (sum_le_sum hi).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d _ => ?_
  rcases d.eq_zero_or_pos with rfl|h
  · rw [sum_eq_zero]
    · simp
    intro n hn
    exact ite_eq_right fun e => (show 0 < n from (mem_Icc.mp (ht hn)).1).ne'
      (zero_dvd_iff.mp e)
  have hc : ((T.filter fun n => d ∣ n).card:ℝ) ≤ H*(1/(d:ℝ)) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ht))).trans (multiples_card h _)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (hw d)).trans_eq (by ring)

lemma mean_by_price (hs : PrimeSet S) (ha : ∀ p ∈ S, ∀ j, 0 ≤ A p j) (H : ℕ) :
    ∑ n ∈ Icc 1 H, profile S A n ≤ (H:ℝ) * ∑ d ∈ short S H, profile S A d / d := by
  have hh := sum_by_small hs (fun d => show 0 ≤ profile S A d from
    prod_nonneg fun p hp => ha _ hp _) (Subset.refl (Icc 1 H)) (fun _ hn => small_short hs hn)
  simpa only [small_profile hs] using hh

def oversized (z r : ℕ → ℝ) (H : ℕ) :=
  (Icc 1 H).filter fun n => r H < (small (primes (z H)) n:ℝ)

lemma sparse_over (h : Fits z r) (hz : Zoom z) (hr : Zoom r) : Sparse (oversized z r) := by
  intro E
  have hh := h.rankin_tail hz hr (poly_tame 0).free zero_le_one E
  filter_upwards [hh] with H hH
  let S := primes (z H)
  let T := (short S H).filter fun d : ℕ => r H < (d:ℝ)
  have ht (d : ℕ) (hd : d ∈ T) : smooth S d :=
    ((short_mem (Nat.cast_nonneg H)).mp (mem_filter.mp hd).1).1
  have he (d : ℕ) (hd : d ∈ T) :
      |profile S (poly 0) d| * price 1 S d = 1/(d:ℝ) := by
    rw [price_one (ht d hd)]
    simp [profile,poly]
  have hg := hH S (Subset.refl _) T ht (fun _ hd => (mem_filter.mp hd).2.le)
  rw [sum_congr rfl he] at hg
  have hc := sum_by_small (primeSet_primes (z H)) (fun _ => zero_le_one (α:=ℝ))
    (show oversized z r H ⊆ Icc 1 H from filter_subset _ _)
    (fun n hn => show small S n ∈ T from mem_filter.mpr
      ⟨small_short (primeSet_primes _) (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  rw [sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

lemma outer_moment (ha : Rising A) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∑ n ∈ Icc 1 H, profile (outer H) A n ^ J ≤ rate H 1 := by
  filter_upwards [outer_euler ha J one_pos] with H hh
  have hs := outer_primes H
  have hm := mean_by_price hs (A:=fun p j => A p j ^ J)
    (fun p hp j => pow_nonneg (ha.pos (hs _ hp) _).le _) H
  have hv := hh (short (outer H) H)
    (fun _ hn => ((short_mem (Nat.cast_nonneg _)).mp hn).1)
  refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg H)))
  simp only [profile,prod_pow,le_refl]

def oversizedOuter (A : ℕ → ℕ → ℝ) (δ : ℝ) (H : ℕ) :=
  (Icc 1 H).filter fun n => log H ^ δ < profile (outer H) A n

lemma sparse_outer (ha : Rising A) (hd : 0 < δ) : Sparse (oversizedOuter A δ) := by
  intro E
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1-E)/δ)
  have hg := (div_lt_iff₀ hd).mp hJ
  filter_upwards [outer_moment ha J,logs.eventually_ge_atTop 1] with H hh hl
  have hl' := zero_lt_one.trans_le hl
  have hu (n : ℕ) := zero_le_one.trans (ha.profile_ge (outer_primes H) n)
  have ht : ((oversizedOuter A δ H).card:ℝ) * (log H ^ δ)^J ≤ rate H 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
      (show oversizedOuter A δ H ⊆ Icc 1 H from filter_subset _ _)
      (fun n _ _ => pow_nonneg (hu n) J)).trans hh)
    exact sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le _
  apply le_of_mul_le_mul_right _ (show 0 < (log H ^ δ)^J by positivity)
  rw [rate_mul_nat hl']
  exact ht.trans (rate_mono hl (by linarith))

lemma split_profile (hn : n ≤ H) (ha : ∀ p, p.Prime → A p 0 = 1)
    (hz : horizon H ≤ H) :
    prodAt A n = profile (baseSet H) A n * profile (outer H) A n := by
  rw [prodAt_large ha hn,outer,band_sub,baseSet,profile,profile,profile,mul_comm]
  exact (prod_sdiff (primes_mono hz)).symm

lemma Under.drop_outer (ha : Under A U) (hn : n ∈ Icc 1 H)
    (hz : horizon H ≤ H) (he : n ∉ oversizedOuter U δ H) :
    prodAt A n ≤ profile (baseSet H) A n * log H ^ δ := by
  have hh : profile (outer H) U n ≤ log H ^ δ :=
    le_of_not_gt fun h => he (mem_filter.mpr ⟨hn,h⟩)
  rw [split_profile (mem_Icc.mp hn).2 ha.one hz]
  exact mul_le_mul_of_nonneg_left ((ha.bound (outer_primes H) n).trans hh)
    (ha.pos (head_primes H) n)

end OGP.Model
end
end
