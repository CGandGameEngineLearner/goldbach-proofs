import Mathlib

open Finset
namespace CondProd
noncomputable section
open scoped Classical

private lemma expand (n : ℕ) (hn : 0 < n) (x : ℝ) (f : ℕ → ℝ)
    (hf : ∀ s : Finset ℕ, s ⊆ n.primeFactors → f (∏ p ∈ s, p) = ∏ _p ∈ s, x) :
    (1+x)^n.primeFactors.card = ∑ d ∈ n.divisors.filter Squarefree, f d := by
  rw [← prod_const, prod_one_add]
  have hp (s : Finset ℕ) (h : s ∈ n.primeFactors.powerset) :
      (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp h hp))
  refine sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    have h := prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp hs)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.trans (Nat.prod_primeFactors_dvd n), hn.ne'⟩,
      (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd h⟩
  · intro a ha b hb he
    exact (hp a ha).symm.trans ((congrArg Nat.primeFactors he).trans (hp b hb))
  · intro d hd
    obtain ⟨hd,hs⟩ := mem_filter.mp hd
    exact ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn.ne'),
      Nat.prod_primeFactors_of_squarefree hs⟩
  · exact fun s hs => (hf s (mem_powerset.mp hs)).symm

private lemma omegaId (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (1+x)^n.primeFactors.card =
      ∑ d ∈ n.divisors.filter Squarefree, x^d.primeFactors.card := by
  apply expand n hn x
  intro s hs
  rw [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hs hp)), prod_const]

private lemma cardId (D : ℕ) (hD : 1 ≤ D) (hs : Squarefree D) :
    ((D.divisors ×ˢ D.divisors).filter (fun p => p.1 * p.2 ∣ D)).card =
        3 ^ D.primeFactors.card := by
  let S := (D.divisors ×ˢ D.divisors).filter (fun p => p.1 * p.2 ∣ D)
  have hm : ∀ i ∈ S, Prod.fst i ∈ D.divisors :=
    fun i hi => (mem_product.mp (mem_filter.mp hi).1).1
  have he (d) (hd : d ∈ D.divisors) :
      (S.filter (fun i => i.1 = d)).card = (D/d).divisors.card := by
    have hv := (Nat.mem_divisors.mp hd).1
    have hp := Nat.div_pos (Nat.le_of_dvd hD hv) (Nat.pos_of_mem_divisors hd)
    refine card_bij (fun i _ => i.2) ?_ ?_ ?_
    · rintro ⟨a,b⟩ hi
      obtain ⟨h,rfl⟩ := mem_filter.mp hi
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hv).mpr (mem_filter.mp h).2,hp.ne'⟩
    · intro a ha b hb h
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
    · intro b hb
      have h := (Nat.mem_divisors.mp hb).1
      exact ⟨(d,b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hd,Nat.mem_divisors.mpr
        ⟨h.trans (Nat.div_dvd_of_dvd hv),Nat.ne_of_gt hD⟩⟩, (Nat.dvd_div_iff_mul_dvd hv).mp h⟩,rfl⟩,rfl⟩
  have hid (e) (h : e ∈ D.divisors) : e.divisors.filter Squarefree = e.divisors :=
    filter_true_of_mem fun d hd => hs.squarefree_of_dvd
      ((Nat.mem_divisors.mp hd).1.trans (Nat.mem_divisors.mp h).1)
  have eq : (S.card:ℝ) = (3:ℝ)^D.primeFactors.card := by
    calc
      _ = ∑ d ∈ D.divisors, ((D/d).divisors.card:ℝ) := by
        have hf := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
        simp only [sum_const,nsmul_eq_mul,mul_one] at hf
        exact hf.symm.trans (sum_congr rfl fun d hd => by rw [he d hd])
      _ = ∑ d ∈ D.divisors, (d.divisors.card:ℝ) := Nat.sum_div_divisors D (fun d => (d.divisors.card:ℝ))
      _ = ∑ d ∈ D.divisors.filter Squarefree, (2:ℝ)^d.primeFactors.card := by
        rw [hid D (Nat.mem_divisors.mpr ⟨dvd_refl _,Nat.ne_of_gt hD⟩)]
        refine sum_congr rfl fun d hd => ?_
        rw [show (2:ℝ) = 1+1 by norm_num, omegaId d (Nat.pos_of_mem_divisors hd),hid d hd]
        simp
      _ = _ := by rw [← omegaId D hD]; norm_num
  exact_mod_cast eq

private lemma convolution (N : ℕ) (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * g (n/d)) ≤
      (∑ d ∈ Icc 1 N, f d) * ∑ d ∈ Icc 1 N, g d := by
  let s := (Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 * p.2 ≤ N
  have hm : ∀ p ∈ s, p.1 * p.2 ∈ Icc 1 N := by
    intro p hp
    obtain ⟨h, hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,hn⟩
  have eq (n) (hn : n ∈ Icc 1 N) :
      (s.filter (fun p => p.1 * p.2 = n)) = n.divisorsAntidiagonal := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    ext ⟨a,b⟩
    rw [mem_filter,Nat.mem_divisorsAntidiagonal]
    refine ⟨fun h => ⟨h.2,Nat.ne_of_gt h1⟩, fun h => ⟨?_,h.1⟩⟩
    have he : a * b = n := h.1
    subst n
    have ha : 0 < a := Nat.pos_of_mul_pos_right h1
    have hb : 0 < b := Nat.pos_of_mul_pos_left h1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right _ hb).trans h2⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_left _ ha).trans h2⟩⟩,h2⟩
  let F := fun p : ℕ × ℕ => f p.1 * g p.2
  have edge := sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) hm F
  calc
    _ = ∑ p ∈ s, F p := by
      rw [← edge]
      refine sum_congr rfl fun n hn => ?_
      rw [eq n hn]
      exact (Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)).symm
    _ ≤ ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, F p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => mul_nonneg (hf _) (hg _))
    _ = _ := by rw [sum_product];simp only [F,← mul_sum,← sum_mul]

private lemma omegaBound (N m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ a b, 0 < a → 0 < b → f (a*b) ≤ f a * f b) :
    ∑ n ∈ Icc 1 N, (m:ℝ)^n.primeFactors.card * f n ≤ (∑ n ∈ Icc 1 N, f n)^m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sum_nonneg fun i _ => hf i))
    refine le_trans ?_ (convolution N (fun i => (m:ℝ)^i.primeFactors.card * f i) f
      (fun i => mul_nonneg (by positivity) (hf i)) hf)
    refine sum_le_sum fun n hn => ?_
    have h1 := (mem_Icc.mp hn).1
    rw [Nat.cast_add,Nat.cast_one,add_comm,omegaId n h1, sum_mul]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (by positivity) (hf _))) ?_
    refine sum_le_sum fun d hd => ?_
    have hv := (Nat.mem_divisors.mp hd).1
    rw [mul_assoc]
    have h := hg d (n/d) (Nat.pos_of_mem_divisors hd)
      (Nat.div_pos (Nat.le_of_dvd h1 hv) (Nat.pos_of_mem_divisors hd))
    rw [Nat.mul_div_cancel' hv] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)

def R (n : ℕ) : ℝ := (n:ℝ) / n.totient
def F (n : ℕ) : ℝ := R n ^ 5 / n
def Z (n : ℕ) : ℝ := 1 / (n:ℝ)^2
def C : ℝ := (∑' n, Z n) ^ 62

private lemma rp (n : ℕ) : 0 ≤ R n := by unfold R; positivity
private lemma fp (n : ℕ) : 0 ≤ F n := div_nonneg (pow_nonneg (rp _) _) (by positivity)
private lemma zp (n : ℕ) : 0 ≤ Z n := by unfold Z; positivity
private lemma cp : 0 ≤ C := by unfold C; positivity
private lemma tp {n : ℕ} (h : 0 < n) : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr h

private lemma r1 {n : ℕ} (h : 0 < n) : 1 ≤ R n := by
  rw [R,le_div_iff₀ (tp h),one_mul]
  exact_mod_cast Nat.totient_le n

private lemma fm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : F (a*b) ≤ F a * F b := by
  have hr : R (a*b) ≤ R a * R b := by
    unfold R
    rw [Nat.cast_mul, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (tp ha) (tp hb))
      (by exact_mod_cast Nat.totient_super_multiplicative _ _)
  unfold F
  rw [div_mul_div_comm, ← mul_pow,Nat.cast_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (rp _) hr _) (by positivity)

private lemma formula {n : ℕ} (hn : 0 < n) :
    R n = ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹)⁻¹ := by
  have he := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at he
  rw [R, he, prod_inv_distrib, div_mul_eq_div_div, div_self (by positivity),one_div]

private lemma rmono {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) : R a ≤ R b := by
  rw [formula (Nat.pos_of_dvd_of_pos hab hb),formula hb]
  refine prod_le_prod_of_subset_of_one_le₀ (Nat.primeFactors_mono hab hb.ne') ?_ ?_
  all_goals
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h0 : (0:ℝ) < p := by linarith
    have h1 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    first | exact inv_nonneg.mpr (by linarith)
          | exact fun _ => (one_le_inv₀ (by linarith : 0 < 1 - (p:ℝ)⁻¹)).mpr (sub_le_self _ (by positivity))

private lemma primeBound (p : ℕ) (hp : Nat.Prime p) :
    0 ≤ (1 - (p:ℝ)⁻¹)⁻¹ ^ 5 ∧ (1 - (p:ℝ)⁻¹)⁻¹ ^ 5 ≤ 1 + 62 / (p:ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  let t := ((p:ℝ)-1)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr h1.le
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ht2 : t ≤ 2 / p := by
    unfold t
    rw [← one_div,div_le_div_iff₀ h1 h0]
    linarith
  have he : (1 - (p:ℝ)⁻¹)⁻¹ = 1 + t := by unfold t;field_simp;ring
  rw [he]
  have hi (i : ℕ) (h : 1 ≤ i) : t^i ≤ t := pow_le_of_le_one ht ht1 (by omega)
  exact ⟨by positivity, by rw [show (62:ℝ)/p = 31 * (2/(p:ℝ)) by ring];linarith only [ht2, hi 2 (by decide),hi 3 (by decide),hi 4 (by decide),hi 5 (by decide)]⟩

private lemma rb {n : ℕ} (hn : 0 < n) :
    R n ^ 5 ≤ ∑ d ∈ n.divisors, (62:ℝ)^d.primeFactors.card / d := by
  rw [formula hn,← prod_pow]
  refine (prod_le_prod₀ (fun p hp => (primeBound p (Nat.prime_of_mem_primeFactors hp)).1)
    (fun p hp => (primeBound p (Nat.prime_of_mem_primeFactors hp)).2)).trans ?_
  rw [prod_one_add]
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have he (s) (hs : s ∈ n.primeFactors.powerset) : (f s).primeFactors = s :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp))
  have hi : Set.InjOn f ↑n.primeFactors.powerset :=
    fun s hs t ht h => (he _ hs).symm.trans ((congrArg Nat.primeFactors h).trans (he _ ht))
  trans ∑ d ∈ n.primeFactors.powerset.image f, (62:ℝ)^d.primeFactors.card / d
  · rw [sum_image hi]
    refine sum_le_sum fun s hs => ?_
    rw [he s hs,prod_div_distrib,prod_const]
    simp [f]
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p => p)
      (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd n), hn.ne'⟩

private lemma zsum (N : ℕ) : ∑ d ∈ Icc 1 N, (62:ℝ)^d.primeFactors.card * Z d ≤ C := by
  have hs : Summable Z := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hh := omegaBound N 62 (by decide) Z zp (by intro a b _ _; simp [Z,mul_pow,mul_comm])
  norm_num only [Nat.cast_ofNat] at hh
  exact hh.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => zp _)
    (hs.sum_le_tsum _ (fun i _ => zp _)) _)

private lemma fsum (N : ℕ) :
    ∑ n ∈ Icc 1 N, F n ≤ C * (1 + Real.log N) := by
  let g := fun d : ℕ => (62:ℝ)^d.primeFactors.card * Z d
  let f := fun d : ℕ => (d:ℝ)⁻¹
  have hp : ∀ d, 0 ≤ g d := fun d => mul_nonneg (by positivity) (zp _)
  have hq : ∀ d, 0 ≤ f d := fun d => by unfold f;positivity
  have ht := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ht
  refine le_trans ?_ (mul_le_mul (zsum N) ht (sum_nonneg fun i _ => hq i) cp)
  refine le_trans ?_ (convolution N g f hp hq)
  refine sum_le_sum fun n hn => ?_
  have h := (mem_Icc.mp hn).1
  refine (div_le_div_of_nonneg_right (rb h) (by positivity : 0 ≤ (n:ℝ))).trans ?_
  rw [sum_div]
  refine sum_le_sum fun d hd => ?_
  have hv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_mem_divisors hd
  unfold g f Z
  rw [Nat.cast_div hv (by positivity)]
  apply le_of_eq
  field_simp

private lemma algebra (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hs : Squarefree (a*b*c*d)) :
    (c.totient:ℝ) * d.totient * (((a*c*d:ℕ):ℝ)/((a*c*d).totient:ℝ)^2) *
       (((b*c*d:ℕ):ℝ)/((b*c*d).totient:ℝ)^2) =
       (((a*b*c:ℕ):ℝ)/((a*b*c).totient:ℝ)^2) * ((c:ℝ)/c.totient) *
       ((d:ℝ)^2/(d.totient:ℝ)^3) := by
  have h1 := Nat.coprime_of_squarefree_mul hs
  have h2 := Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd (dvd_mul_right _ d))
  have h3 := Nat.coprime_of_squarefree_mul ((hs.squarefree_of_dvd (dvd_mul_right _ d)).squarefree_of_dvd (dvd_mul_right _ c))
  obtain ⟨h4,h5⟩ := Nat.coprime_mul_iff_left.mp h1
  obtain ⟨h6,h7⟩ := Nat.coprime_mul_iff_left.mp h4
  obtain ⟨h8,h9⟩ := Nat.coprime_mul_iff_left.mp h2
  rw [Nat.totient_mul (h6.mul_left h5), Nat.totient_mul (h7.mul_left h5),Nat.totient_mul h2,
    Nat.totient_mul h3, Nat.totient_mul h8, Nat.totient_mul h9]
  push_cast
  have pa := tp ha
  have pb := tp hb
  have pc := tp hc
  have pd := tp hd
  field_simp

private lemma start : ∃ K : ℝ, 0 < K ∧ ∀ Q : ℕ, 1 ≤ Q →
    ∑ n ∈ Icc 1 Q, (n:ℝ)^((3:ℝ)/2)/(n.totient:ℝ)^3 ≤ K := by
  let f := fun n : ℕ => 1 / (n:ℝ)^((3:ℝ)/2)
  have pos : ∀ n, 0 ≤ f n := fun n => by unfold f; positivity
  have summ : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨(∑' n, f n)^32+1, by positivity,fun Q hQ => ?_⟩
  have hh := omegaBound Q 32 (by norm_num) f pos (by
    intro a b ha hb
    unfold f
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),div_mul_div_comm,one_mul])
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (hh.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => pos _)
    (summ.sum_le_tsum _ (fun _ _ => pos _)) _))
  refine sum_le_sum fun n hn => ?_
  have h := (mem_Icc.mp hn).1
  have hp : (0:ℝ) < n := by exact_mod_cast h
  have hr : R n ^ 5 ≤ (32:ℝ)^n.primeFactors.card := by
    rw [formula h, ← prod_pow, ← prod_const]
    refine prod_le_prod₀ (fun p h => (primeBound p (Nat.prime_of_mem_primeFactors h)).1) ?_
    intro p h
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
    apply (primeBound p (Nat.prime_of_mem_primeFactors h)).2.trans
    have hu : (62:ℝ)/p ≤ 31 := by rw [div_le_iff₀ (by linarith : (0:ℝ)<p)];linarith
    linarith
  have ha : R n ^ 3 ≤ ((32:ℕ):ℝ)^n.primeFactors.card := by
    push_cast
    exact (pow_le_pow_right₀ (r1 h) (by decide : 3 ≤ 5)).trans hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (pos n))
  have hq : ((n:ℝ)^((3:ℝ)/2))^2 = (n:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have htp := tp h
  unfold R f
  apply le_of_eq
  field_simp
  exact hq

def G (n : ℕ) : ℝ := (n:ℝ)^2/(n.totient:ℝ)^3
def A (n : ℕ) : ℝ :=
  (∑ p ∈ (n.divisors ×ˢ n.divisors).filter (fun p => p.1 * p.2 ∣ n),
    R (n / (p.1 * p.2))) * ((n:ℝ)/(n.totient:ℝ)^2)

private lemma major (n : ℕ) (hn : 1 ≤ n) (hs : Squarefree n) :
    (n.totient:ℝ) * A n ^ 2 ≤ ((9:ℕ):ℝ)^n.primeFactors.card * F n := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp := tp hn
  have h : A n ≤ ((3:ℝ)^n.primeFactors.card * R n) * ((n:ℝ)/(n.totient:ℝ)^2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have ht := sum_le_card_nsmul ((n.divisors ×ˢ n.divisors).filter (fun p => p.1 * p.2 ∣ n))
        (fun p => R (n / (p.1 * p.2))) (R n) (fun i hi => rmono
          (Nat.div_dvd_of_dvd (mem_filter.mp hi).2) hn)
    rw [cardId n hn hs,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
    exact ht
  have hA : 0 ≤ A n := mul_nonneg (sum_nonneg fun i _ => rp _) (by positivity)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA h 2) hp.le).trans
  unfold F R
  rw [Nat.cast_ofNat,show (9:ℝ) = 3^2 by norm_num,← pow_mul,mul_comm 2 n.primeFactors.card,pow_mul]
  apply le_of_eq
  field_simp

private lemma finalBound (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ n ∈ (Icc 1 (Q^2)).filter Squarefree,
      (n.totient:ℝ) * (A n * ∑ i ∈ Icc 1 Q, G i)^2 ≤
      ((4*C)^11+1) * Real.log ((Q:ℝ)+2)^11 := by
  let L := Real.log ((Q:ℝ)+2)
  have h1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have h2 : (0:ℝ) < Q := by linarith
  have hL : 1 ≤ L := (show (1:ℝ) ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have hL0 : 0 ≤ L := by linarith
  have hqL : Real.log Q ≤ L := Real.log_le_log h2 (by linarith)
  have hc := cp
  have hG : (∑ i ∈ Icc 1 Q, G i) ≤ 4*C*L := by
    refine le_trans ?_ ((fsum Q).trans ?_)
    · refine sum_le_sum fun i hi => ?_
      have hv := (mem_Icc.mp hi).1
      have ht := tp hv
      have hu : (0:ℝ) < i := by exact_mod_cast hv
      unfold G F
      refine le_trans ?_ (div_le_div_of_nonneg_right (pow_le_pow_right₀ (r1 hv) (by decide : 3 ≤ 5)) hu.le)
      unfold R
      apply le_of_eq
      field_simp
    · rw [show 4*C*L = C*(4*L) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hc
  have hF : (∑ n ∈ Icc 1 (Q^2), F n) ≤ 4*C*L := by
    refine (fsum _).trans ?_
    rw [Nat.cast_pow,Real.log_pow, show 4*C*L = C*(4*L) by ring]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  have hb : (∑ n ∈ (Icc 1 (Q^2)).filter Squarefree, (n.totient:ℝ) * A n^2) ≤ (4*C*L)^9 := by
    refine le_trans ?_ ((omegaBound (Q^2) 9 (by decide) F fp fm).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => fp _) hF _))
    refine le_trans (sum_le_sum (fun i hi => major i (mem_Icc.mp (mem_filter.mp hi).1).1
      (mem_filter.mp hi).2)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => mul_nonneg (by positivity) (fp _))
  simp only [mul_pow (A _),← mul_assoc,← sum_mul]
  have hG0 : 0 ≤ ∑ i ∈ Icc 1 Q, G i := sum_nonneg fun i _ => by unfold G; positivity
  apply (mul_le_mul hb (pow_le_pow_left₀ hG0 hG 2) (sq_nonneg _) (by positivity)).trans
  rw [← pow_add,show 9+2 = 11 by decide,mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end
end CondProd
open CondProd

theorem Conjectures.Goldbach.RoughCharacterProductConductorConvolutionL2 : (by
  classical
  exact
    (∃ C_f : ℝ, 0 < C_f ∧
      ∀ Q : ℕ, 1 ≤ Q →
        ∑ f ∈ Finset.Icc 1 Q,
          ((f : ℝ) ^ ((3 : ℝ) / 2) / ((Nat.totient f : ℝ) ^ 3)) ≤ C_f) ∧
    (∀ D : ℕ, 1 ≤ D → Squarefree D →
      ((D.divisors ×ˢ D.divisors).filter (fun p => p.1 * p.2 ∣ D)).card =
        3 ^ D.primeFactors.card) ∧
    (∀ a₁ a₂ g₁ g₀ : ℕ, 1 ≤ a₁ → 1 ≤ a₂ → 1 ≤ g₁ → 1 ≤ g₀ →
      Squarefree (a₁ * a₂ * g₁ * g₀) →
      let D := a₁ * a₂ * g₁
      let d₁ := a₁ * g₁ * g₀
      let d₂ := a₂ * g₁ * g₀
      (Nat.totient g₁ : ℝ) * (Nat.totient g₀ : ℝ) *
          ((d₁ : ℝ) / ((Nat.totient d₁ : ℝ) ^ 2)) *
          ((d₂ : ℝ) / ((Nat.totient d₂ : ℝ) ^ 2)) =
        ((D : ℝ) / ((Nat.totient D : ℝ) ^ 2)) *
          ((g₁ : ℝ) / (Nat.totient g₁ : ℝ)) *
          (((g₀ : ℝ) ^ 2) / ((Nat.totient g₀ : ℝ) ^ 3))) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ Q : ℕ, 1 ≤ Q →
        let g0Sum : ℝ :=
          ∑ g₀ ∈ Finset.Icc 1 Q, (((g₀ : ℝ) ^ 2) / ((Nat.totient g₀ : ℝ) ^ 3))
        let W : ℕ → ℝ := fun D =>
          (∑ p ∈ (D.divisors ×ˢ D.divisors).filter (fun p => p.1 * p.2 ∣ D),
              ((D / (p.1 * p.2) : ℕ) : ℝ) / (Nat.totient (D / (p.1 * p.2)) : ℝ)) *
            ((D : ℝ) / ((Nat.totient D : ℝ) ^ 2)) * g0Sum
        ∑ D ∈ (Finset.Icc 1 (Q ^ 2)).filter Squarefree,
          (Nat.totient D : ℝ) * (W D) ^ 2 ≤
          C * (Real.log ((Q : ℝ) + 2)) ^ 11)) := by
  classical
  exact ⟨start,cardId,algebra,(4*C)^11+1,by have := cp;positivity,finalBound⟩
