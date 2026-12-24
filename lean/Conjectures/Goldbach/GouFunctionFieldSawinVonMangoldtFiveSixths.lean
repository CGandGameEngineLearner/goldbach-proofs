import Conjectures.Goldbach.DswStepGammaProgression
import Mathlib

/-!
Sesame7, 2026-12-24. Apache-2.0.
Sawin, Proposition 8.16, at theta = 5/6. See Gou, Wang and Xu, section 7.2.
Uses the verified DswStepGammaProgression of whymustihaveaname (89f874ab8),
including arithmetic by susuqqim. Adapted from my short divisor reduction.
The weight on i = 0 vanishes. For i at least the modulus degree, all unit
classes have the same sum. The remaining binomials cost at most 913 per
unit of degree difference, strictly less than 352 exp(1).
-/
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace Sesame7.Gou

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {f g a N : K[X]} {m n d j : ℕ}

/-- Monic divisors, including both endpoints. -/
def divisors (f : K[X]) : Finset K[X] :=
  (range (f.natDegree + 1)).biUnion fun i => (mon i).filter (· ∣ f)

lemma mem_D (hf : f.Monic) : g ∈ divisors f ↔ g.Monic ∧ g ∣ f := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp h
    exact ⟨(mem_mon_iff.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  · rintro ⟨hg,h⟩
    exact mem_biUnion.mpr ⟨g.natDegree, mem_range.mpr
      (Nat.lt_succ_of_le (natDegree_le_of_dvd h hf.ne_zero)),
      mem_filter.mpr ⟨mem_mon_iff.mpr ⟨hg,rfl⟩,h⟩⟩

lemma sum_D (f : K[X]) (w : K[X] → ℝ) :
    ∑ y ∈ divisors f, w y =
      ∑ j ∈ range (f.natDegree + 1), ∑ y ∈ (mon j).filter (· ∣ f), w y := by
  apply sum_biUnion
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro y hi hj
  exact hij ((mem_mon_iff.mp (mem_filter.mp hi).1).2.symm.trans
    (mem_mon_iff.mp (mem_filter.mp hj).1).2)

lemma sum_D_L (hf : f.Monic) : (∑ y ∈ divisors f, Λ y) = (f.natDegree : ℝ) := by
  rw [sum_D, ← sum_lambda_monic_divisors hf]
  have he : range (f.natDegree + 1) = insert 0 (Icc 1 f.natDegree) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [he, sum_insert (by simp)]
  have hz : ∑ y ∈ (mon 0).filter (· ∣ f), Λ y = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hd := (mem_mon_iff.mp (mem_filter.mp hy).1).2
    simp [Λ, primes, hd, sel]
  rw [hz,zero_add]
  rfl

lemma mul_flip (hf : f.Monic) (hg : g ∈ divisors f) :
    g * (f / g) = f := by
  have h := (mem_D hf).mp hg
  exact EuclideanDomain.mul_div_cancel' h.1.ne_zero h.2

lemma flip_D (hf : f.Monic) (hg : g ∈ divisors f) : f / g ∈ divisors f := by
  rw [mem_D hf]
  have hm := mul_flip hf hg
  exact ⟨((mem_D hf).mp hg).1.of_mul_monic_left (hm.symm ▸ hf),
    ⟨g, by rw [mul_comm,hm]⟩⟩

lemma flip_twice (hf : f.Monic) (hg : g ∈ divisors f) : f / (f / g) = g := by
  apply Eq.symm
  exact EuclideanDomain.eq_div_of_mul_eq_left
    ((mem_D hf).mp (flip_D hf hg)).1.ne_zero (mul_flip hf hg)

lemma D_order (hf : f.Monic) (hg : g ∈ divisors f) :
    divisors (f / g) = (divisors f).filter (fun x => g * x ∣ f) := by
  have hc := (mem_D hf).mp hg
  have hc' := (mem_D hf).mp (flip_D hf hg)
  ext x
  rw [mem_filter,mem_D hf,mem_D hc'.1]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx, dvd_trans h hc'.2⟩, (mul_flip hf hg) ▸ mul_dvd_mul_left g h⟩
  · rintro ⟨⟨hx,-⟩, h⟩
    refine ⟨hx, ?_⟩
    exact (mul_dvd_mul_iff_left hc.1.ne_zero).mp (by rwa [mul_flip hf hg])

lemma D_involution (hf : f.Monic) (w : K[X] → ℝ) :
    ∑ y ∈ divisors f, w (f / y) = ∑ y ∈ divisors f, w y := by
  refine sum_bij' (fun y _ => f / y) (fun y _ => f / y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ => flip_D hf
  · exact fun _ => flip_D hf
  · exact fun _ => flip_twice hf
  · exact fun _ => flip_twice hf

/-- A form of Möbius inversion that keeps the monic representatives. -/
lemma invert_L (μ : K[X] → ℝ)
    (hd : ∀ y : K[X], y.Monic → (∑ t ∈ divisors y, μ t) = if y = 1 then 1 else 0)
    (hf : f.Monic) :
    (∑ c ∈ divisors f, μ c * ((f/c).natDegree : ℝ)) = Λ f := by
  calc
    _ = ∑ c ∈ divisors f, ∑ y ∈ (divisors f).filter (fun y => c * y ∣ f),
            μ c * Λ y := by
      refine sum_congr rfl fun c hc => ?_
      rw [← D_order hf hc, ← mul_sum, sum_D_L ((mem_D hf).mp (flip_D hf hc)).1]
    _ = ∑ y ∈ divisors f, (∑ c ∈ divisors (f/y), μ c) * Λ y := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      rw [D_order hf hy, sum_mul, sum_filter]
      exact sum_congr rfl fun c _ => by rw [mul_comm c y]
    _ = Λ f := by
      have hm : f ∈ divisors f := (mem_D hf).mpr ⟨hf,dvd_refl f⟩
      rw [sum_eq_single_of_mem f hm]
      · rw [hd _ ((mem_D hf).mp (flip_D hf hm)).1, EuclideanDomain.div_self hf.ne_zero,
          ite_eq_left rfl, one_mul]
      intro y hy hne
      rw [hd _ ((mem_D hf).mp (flip_D hf hy)).1, ite_eq_right, zero_mul]
      intro e
      exact hne (by simpa only [e, mul_one] using mul_flip hf hy)

def Canceled (μ : K[X] → ℝ) : Prop :=
  ∀ y : K[X], y.Monic → (∑ t ∈ divisors y, μ t) = if y = 1 then 1 else 0

lemma conv_L (μ : K[X] → ℝ) (hd : Canceled μ) (hf : f.Monic) :
    Λ f = ∑ j ∈ range (f.natDegree + 1), (j:ℝ) *
      ∑ t ∈ (mon j).filter (· ∣ f), μ (f / t) := by
  rw [← invert_L μ hd hf, ← D_involution hf, sum_D]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have h := mem_mon_iff.mp (mem_filter.mp ht).1
  rw [flip_twice hf ((mem_D hf).mpr ⟨h.1,(mem_filter.mp ht).2⟩),h.2,mul_comm]

def weight (f : K[X]) : ℝ :=
  if h : ∃ (p : K[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
    ((Classical.choose h).natDegree : ℝ) else 0

lemma weight_eq (f : K[X]) : weight f = Λ f := by
  unfold weight
  split
  · next h =>
    obtain ⟨k,h1,h2,h3,h4⟩ := Classical.choose_spec h
    exact (congrArg Λ h4 |>.trans (lambda_pow h1 h2 h3)).symm
  · next h =>
    symm
    unfold Λ
    refine sum_eq_zero fun p hp => ?_
    split
    · next he =>
      obtain ⟨k,hk,rfl⟩ := he
      obtain ⟨-,hi,-⟩ := mem_sel.mp hp
      obtain ⟨j,-,hj⟩ := mem_biUnion.mp (mem_sel.mp hp).1
      exact False.elim (h ⟨p,k,(mem_mon_iff.mp hj).1,hi,hk,rfl⟩)
    · rfl

/-- Coprimality costs at most the degree of the fixed polynomial. -/
lemma coprime_cost (hn : 1 ≤ n) (hg : g.Monic) :
    |(∑ y ∈ (mon n).filter (fun y => IsCoprime y g), Λ y) - (Fintype.card K : ℝ)^n| ≤
      g.natDegree := by
  obtain ⟨_,hE,hle⟩ := progression_avg hn hg
  -- Unfold the sum over residue fibres, as in GammaBezoutAux.progression_avg.
  have hdouble :
      ((sel (low (F := K) g.natDegree) (fun b => IsCoprime b g)).sum fun b =>
        (sel (mon (F := K) n) (fun f => g ∣ f - b)).sum Λ) =
      (sel (mon (F := K) n) (fun f => IsCoprime f g)).sum Λ := by
    have hfib : ∀ b ∈ sel (low (F := K) g.natDegree) (fun b => IsCoprime b g),
        sel (mon (F := K) n) (fun f => g ∣ f - b) =
          (sel (mon (F := K) n) (fun f => IsCoprime f g)).filter (fun f => f % g = b) := by
      intro b hb
      rw [mem_sel] at hb
      ext f
      simp only [mem_sel, Finset.mem_filter]
      constructor
      · rintro ⟨hf, hdvd⟩
        have hmod : f % g = b := (dvd_sub_iff_mod_eq hg hb.1).mp hdvd
        exact ⟨⟨hf, isCoprime_mod_iff.mp (hmod ▸ hb.2)⟩, hmod⟩
      · rintro ⟨⟨hf, _⟩, hmod⟩
        exact ⟨hf, (dvd_sub_iff_mod_eq hg hb.1).mpr hmod⟩
    rw [Finset.sum_congr rfl (fun b hb => congr_arg (fun s => s.sum Λ) (hfib b hb))]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.sum_ite_eq]
    have hmem : f % g ∈ sel (low (F := K) g.natDegree) (fun b => IsCoprime b g) := by
      rw [mem_sel] at hf ⊢
      exact ⟨mod_mem_low hg f, isCoprime_mod_iff.mpr hf.2⟩
    simp [hmem]
  rw [hdouble] at hE
  unfold sel at hE hle
  rw [hE, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle

/-- Weighted binomial-theorem estimate, with the weight chosen at the
worst endpoint m = 5 n / 6. -/
lemma choose_exponential {l h : ℕ} (hh : h ≤ l) :
    (l.choose h : ℝ) ≤ (11/10:ℝ)^l * 10^(l-h) := by
  let j := l - h
  have hj : j ∈ range (l+1) := mem_range.mpr (by dsimp [j]; omega)
  have hu := single_le_sum (f := fun i : ℕ => (1/10:ℝ)^i * 1^(l-i) * l.choose i)
    (fun i _ => by positivity) hj
  rw [← add_pow, one_pow, mul_one, show (1/10:ℝ)+1 = 11/10 by norm_num] at hu
  change ((1/10:ℝ) ^ (l-h) * l.choose (l-h)) ≤ _ at hu
  rw [Nat.choose_symm hh,one_div,inv_pow,mul_comm,← div_eq_mul_inv] at hu
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 10^(l-h))).mp hu

lemma choose_product {r i : ℕ} (hm : 2 ≤ m) (hs : 6*m ≤ 5*n)
    (hr : r ≤ m) (hi : 2*m-3 ≤ i) (hu : i ≤ n+m-2) (j : ℕ) :
    (r.choose j : ℝ) * (n+m-2).choose i ≤ 10 * (913:ℝ)^(n-m) := by
  have ha : (r.choose j : ℝ) ≤ 2^(5*(n-m)) := by
    exact_mod_cast (GammaBezoutAux.choose_le_two_pow r j).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 5*(n-m)))
  calc
    _ ≤ (2:ℝ)^(5*(n-m)) * ((11/10:ℝ)^(11*(n-m)) * 10^(n-m+1)) := by
      refine mul_le_mul ha ((choose_exponential hu).trans ?_) (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    _ = 10 * ((2:ℝ)^5 * (11/10)^11 * 10)^(n-m) := by
      rw [pow_mul, pow_mul, pow_succ (10:ℝ), mul_pow, mul_pow]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

def price (q : ℝ) (n m j : ℕ) :=
  2 * ((m.choose j : ℝ) * (n+m-2).choose (2*m-2) +
    Real.sqrt q * (m-1).choose j * (n+m-2).choose (2*m-3)) * Real.sqrt (q ^ (n-m))

def loss (q : ℝ) (n m : ℕ) :=
  20 * (1 + Real.sqrt q) * 913^(n-m) * Real.sqrt (q^(n-m))

lemma price_le {q : ℝ} (hm : 2 ≤ m) (hs : 6*m ≤ 5*n) (j : ℕ) :
    price q n m j ≤ loss q n m := by
  have h₁ := choose_product (i:=2*m-2) hm hs (le_refl m) (by omega) (by omega) j
  have h₂ := choose_product (i:=2*m-3) hm hs (Nat.sub_le m 1) (by omega) (by omega) j
  unfold price loss
  rw [mul_assoc (Real.sqrt q)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg q)]

def count (n : ℕ) (g a : K[X]) :=
  ∑ y ∈ (mon n).filter (fun y => g ∣ y - a), Λ y

def totalL (n : ℕ) (g : K[X]) :=
  ∑ y ∈ (mon n).filter (fun y => IsCoprime y g), Λ y

def φ (g : K[X]) : ℕ := ((mon g.natDegree).filter (fun y => IsCoprime y g)).card

def mark (μ : K[X] → ℝ) (i : ℕ) (y : K[X]) :=
  ∑ t ∈ (mon i).filter (· ∣ y), μ (y / t)

def localSum (μ : K[X] → ℝ) (n i : ℕ) (g a : K[X]) :=
  ∑ y ∈ (mon n).filter (fun y => g ∣ y-a), mark μ i y

def avg (μ : K[X] → ℝ) (n i : ℕ) (g : K[X]) :=
  (∑ y ∈ (mon n).filter (fun y => IsCoprime y g), mark μ i y) / (φ g : ℝ)

lemma L_sum (μ : K[X] → ℝ) (hd : Canceled μ) (P : K[X] → Prop) :
    (∑ y ∈ (mon n).filter P, Λ y) =
      ∑ i ∈ range (n+1), (i:ℝ) * ∑ y ∈ (mon n).filter P, mark μ i y := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h1,h2⟩ := mem_mon_iff.mp (mem_filter.mp hy).1
  rw [conv_L μ hd h1,h2]
  rfl

lemma AP_eq (μ : K[X] → ℝ) (hd : Canceled μ) :
    count n g a - totalL n g / (φ g : ℝ) =
      ∑ i ∈ range (n+1), (i:ℝ) * (localSum μ n i g a - avg μ n i g) := by
  unfold count totalL
  rw [L_sum μ hd, L_sum μ hd, Finset.sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [mul_sub, mul_div_assoc]; rfl

structure Progression (μ : K[X] → ℝ) : Prop where
  cancel : Canceled μ
  phi : ∀ g : K[X], g.Monic → 0 < φ g
  low : ∀ {g a : K[X]} {n i : ℕ}, g.Monic → Squarefree g → IsCoprime a g →
    2 ≤ g.natDegree → g.natDegree ≤ n → i < g.natDegree →
      |localSum μ n i g a - avg μ n i g| ≤ price (Fintype.card K) n g.natDegree i
  high : ∀ {g a : K[X]} {n i : ℕ}, g.Monic → IsCoprime a g →
    g.natDegree ≤ i → i ≤ n → localSum μ n i g a = avg μ n i g

theorem AP_centered (μ : K[X] → ℝ) (hp : Progression μ)
    (hg : g.Monic) (hsq : Squarefree g) (ha : IsCoprime a g)
    (hs : 6*g.natDegree ≤ 5*n) :
    |count n g a - totalL n g / (φ g : ℝ)| ≤
      ((n:ℝ)+1) * n * loss (Fintype.card K) n g.natDegree := by
  have h0 : 0 ≤ loss (Fintype.card K) n g.natDegree := by unfold loss; positivity
  rw [AP_eq μ hp.cancel]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n+1), (n:ℝ) * loss (Fintype.card K) n g.natDegree := by
      refine sum_le_sum fun i hi => ?_
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      by_cases hlarge : g.natDegree ≤ i
      · rw [hp.high hg ha hlarge hin,sub_self,mul_zero,abs_zero]
        positivity
      by_cases he : i = 0
      · simp only [he,Nat.cast_zero,zero_mul,abs_zero]
        positivity
      have hm : 2 ≤ g.natDegree := by omega
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (Nat.cast_le.mpr hin)
        ((hp.low hg hsq ha hm (by omega) (by omega)).trans (price_le hm hs _))
        (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

lemma absorb_poly : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ((n:ℝ)+1)^4 * (99/100:ℝ)^n ≤ C := by
  obtain ⟨B,hB⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).bddAbove_range
  refine ⟨2 * (|B|+1),by positivity,fun n => ?_⟩
  have h := hB (Set.mem_range_self (f := fun k : ℕ => (k:ℝ)^4 * (99/100:ℝ)^k) (n+1))
  rw [Nat.cast_add, Nat.cast_one, pow_succ (99/100:ℝ) n] at h
  linarith only [h, le_abs_self B, abs_nonneg B]

def mobius (g : K[X]) : ℝ :=
  if Squarefree g then (-1:ℝ)^(UniqueFactorizationMonoid.normalizedFactors g).card else 0

omit [Fintype K] in
lemma mu_eq : (mobius (K:=K)) = GammaProg.mu := by
  exact congrArg (@mobius K _) (Subsingleton.elim _ (Classical.typeDecidableEq K))

lemma progression : Progression (mobius (K:=K)) := by
  rw [mu_eq]
  constructor
  · intro y hy
    rw [sum_D]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    have he := GammaProg.cancel_mu hy
    by_cases ht : y = 1
    · rw [ite_eq_left ht,Complex.ofReal_one]
      rw [ite_eq_left ht] at he
      exact he
    · rw [ite_eq_right ht,Complex.ofReal_zero]
      rw [ite_eq_right ht] at he
      exact he
  · intro g hg
    exact GammaProg.phi_pos hg
  · intro g a n i hg hsq ha hm hn hi
    exact GammaProg.complete_except GammaProg.Small.remaining hm hn hi
      (mem_mon_iff.mpr ⟨hg,rfl⟩) hsq ha
  · intro g a n i hg ha hd hn
    change GammaProg.prog n i g a =
      GammaProg.total n i g / (GammaProg.phi g : ℝ)
    have hpos : (0:ℝ) < GammaProg.phi g := by exact_mod_cast GammaProg.phi_pos hg
    apply (eq_div_iff hpos.ne').mpr
    rw [← GammaProg.sum_prog hg]
    calc
      _ = ∑ _b ∈ GammaProg.unitsAt g, GammaProg.prog n i g a := by
        rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
      _ = _ := by
        refine sum_congr rfl fun b hb => ?_
        have hc : IsCoprime b g := (mem_filter.mp hb).2
        apply Complex.ofReal_injective
        rw [GammaProg.Principal.large_prog hg ha hd hn,GammaProg.Principal.large_prog hg hc hd hn]

def power (q : ℝ) (r : ℕ) :=
  q ^ ((r:ℝ) * (1 - ((1:ℝ) / 2 - Real.logb q (352 * Real.exp 1))))

lemma compare_power {q : ℝ} (hq : 1 < q) (r : ℕ) :
    (913:ℝ)^r * Real.sqrt (q^r) ≤ (99/100:ℝ)^r * power q r := by
  have hq0 : 0 < q := by linarith
  have h : (913:ℝ) ≤ (99/100)*(352 * Real.exp 1) := by linarith [Real.exp_one_gt_d9]
  unfold power
  rw [show 1 - ((1:ℝ) / 2 - Real.logb q (352 * Real.exp 1)) =
      Real.logb q (352 * Real.exp 1) + 1/2 by ring,
    mul_add,Real.rpow_add hq0, Real.rpow_natCast_mul hq0.le r (1/2),
    mul_comm (r:ℝ), Real.rpow_mul_natCast hq0.le,
    Real.rpow_logb hq0 hq.ne' (by positivity), ← Real.sqrt_eq_rpow, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h r) (by positivity)

lemma saw_bound {q : ℝ} (hq : 1 < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ n j : ℕ, 6*j ≤ 5*n →
      ((n:ℝ)+1)*n*loss q n j + j ≤ B * power q (n-j) := by
  obtain ⟨A,hA,ha⟩ := absorb_poly
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨(20*(1+Real.sqrt q)+1)*36*A,by positivity,fun n j hs => ?_⟩
  let r := n-j
  let D := 20*(1+Real.sqrt q)
  let U := (913:ℝ)^r * Real.sqrt (q^r)
  have hn : (n:ℝ)+1 ≤ 6*((r:ℝ)+1) := by
    exact_mod_cast (show n+1 ≤ 6*(r+1) by dsimp [r]; omega)
  have hj : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_sqrt.mpr (one_le_pow₀ hq.le))
  have hu' : 0 < U := by linarith
  have hv : ((n:ℝ)+1)^2 ≤ 36*((r:ℝ)+1)^4 := by
    calc
      _ ≤ (6*((r:ℝ)+1))^2 := by gcongr
      _ = 36*((r:ℝ)+1)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide)) (by norm_num)
  have hp : 0 ≤ power q r := by unfold power; positivity
  have hD : 0 < D := by unfold D; positivity
  have hj' : (j:ℝ) ≤ ((n:ℝ)+1)^2 * U :=
    le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n] : (j:ℝ) ≤ ((n:ℝ)+1)^2)
      (le_mul_of_one_le_right (by positivity) hu)
  calc
    _ = D * (((n:ℝ)+1)*n) * U + j := by unfold loss D U r; ring
    _ ≤ D * ((n:ℝ)+1)^2 * U + ((n:ℝ)+1)^2 * U := by
      apply add_le_add _ hj'
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by rw [sq]; gcongr; linarith) hD.le) hu'.le
    _ = (D+1)*((n:ℝ)+1)^2 * U := by ring
    _ ≤ (D+1)*(36*((r:ℝ)+1)^4) * ((99/100:ℝ)^r * power q r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) (compare_power hq r)
        hu'.le (by positivity)
    _ = (D+1)*36*(((r:ℝ)+1)^4*(99/100:ℝ)^r) * power q r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha r) (by positivity)) hp

lemma low_phi (hg : g.Monic) :
    ((low g.natDegree).filter (fun b => IsCoprime b g)).card = φ g := by
  unfold φ
  refine card_bij (fun b _ => b+g) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hl,x,y,h⟩ := mem_filter.mp hb
    have ht := mem_low_iff_degree_lt.mp hl
    rw [← degree_eq_natDegree hg.ne_zero] at ht
    refine mem_filter.mpr ⟨mem_mon_iff.mpr ⟨hg.add_of_right ht,?_⟩, x,y-x,
      by linear_combination h⟩
    rw [natDegree,degree_add_eq_right_of_degree_lt ht]
    rfl
  · intro a _ b _ hh
    exact add_right_cancel hh
  · intro b hb
    obtain ⟨hb,x,y,h⟩ := mem_filter.mp hb
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hb
    have hd : b.degree = g.degree := by
      rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree hg.ne_zero,he]
    refine ⟨b-g,mem_filter.mpr ⟨mem_low_iff_degree_lt.mpr ?_,x,y+x,
      by linear_combination h⟩,sub_add_cancel b g⟩
    have hh := degree_sub_lt_left hd hm.ne_zero (hm.trans hg.symm)
    rwa [hd,degree_eq_natDegree hg.ne_zero] at hh

def vector (n : ℕ) (c : Fin n → K) := ∑ i : Fin n, monomial i.val (c i)
def headMon (n : ℕ) (c : Fin n → K) := (X:K[X])^n + vector n c

omit [Fintype K] [DecidableEq K] in
lemma vector_inj (n : ℕ) : Function.Injective (vector (K:=K) n) :=
  Subtype.val_injective.comp (degreeLTEquiv K n).symm.injective

lemma vector_phi (hg : g.Monic) (hj : g.natDegree = j) :
    ((univ : Finset (Fin j → K)).filter (fun c => IsCoprime (vector j c) g)).card = φ g := by
  rw [← low_phi hg, hj]
  have h : (low j : Finset K[X]) = univ.image (vector j) := by
    unfold low vector
    simp only [C_mul_X_pow_eq_monomial]
  rw [h,filter_image,card_image_of_injective _ (vector_inj j)]

lemma vector_sum (n : ℕ) (g a : K[X]) :
    (∑ c : Fin n → K, if g ∣ headMon n c - a then weight (headMon n c) else 0) =
      count n g a := by
  have hm : (mon n : Finset K[X]) = univ.image (headMon n) := by
    rw [GammaProg.mon_eq K]
    simp only [C_mul_X_pow_eq_monomial]
    rfl
  have hi : Function.Injective (headMon (K:=K) n) :=
    fun _ _ h => vector_inj n (add_left_cancel h)
  unfold count
  rw [sum_filter, hm, sum_image hi.injOn]
  simp_rw [weight_eq]

lemma ap_bound (hq : 1 < (Fintype.card K:ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n j : ℕ) (g a : K[X]), 2 ≤ j → j ≤ 5*n/6 →
      g.Monic → g.natDegree = j → Squarefree g → IsCoprime a g →
      |count n g a - (Fintype.card K:ℝ)^n / φ g| ≤ B * power (Fintype.card K) (n-j) := by
  obtain ⟨B,hB,h⟩ := saw_bound hq
  refine ⟨B,hB,fun n j g a hj hs hg hd hsq ha => ?_⟩
  have hr : |totalL n g / (φ g:ℝ) - (Fintype.card K:ℝ)^n / φ g| ≤ g.natDegree := by
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (φ g) : (0:ℝ) ≤ (φ g:ℝ))]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast progression.phi g hg :
      (1:ℝ) ≤ φ g)).trans (coprime_cost (by omega : 1 ≤ n) hg)
  have ht := AP_centered mobius progression hg hsq ha (n:=n) (by omega)
  refine (abs_sub_le _ _ _).trans ((add_le_add ht hr).trans ?_)
  rw [hd]
  exact h n j (by omega)

end Sesame7.Gou

open Sesame7.Gou

theorem Conjectures.Goldbach.GouFunctionFieldSawinVonMangoldtFiveSixths : (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F],
      let q : ℝ := Fintype.card F
      Odd (Fintype.card F) → 10 ^ 200 < Fintype.card F →
      let low := fun (k : ℕ) (c : Fin k → F) =>
        ∑ i : Fin k, Polynomial.monomial i.val (c i)
      let mon := fun (k : ℕ) (c : Fin k → F) =>
        (Polynomial.X : Polynomial F) ^ k + low k c
      let lam := fun f : Polynomial F =>
        if h : ∃ (p : Polynomial F) (e : ℕ),
            p.Monic ∧ Irreducible p ∧ 0 < e ∧ f = p ^ e
        then ((Classical.choose h).natDegree : ℝ) else 0
      let δ := (1 : ℝ) / 2 - Real.logb q (352 * Real.exp 1)
      ∃ B : ℝ, 0 < B ∧
        ∀ (n j : ℕ) (g a : Polynomial F), 2 ≤ j → j ≤ 5 * n / 6 →
          g.Monic → g.natDegree = j → Squarefree g → IsCoprime a g →
          let φ : ℝ := ((Finset.univ : Finset (Fin j → F)).filter
            (fun c => IsCoprime (low j c) g)).card
          |(∑ c : Fin n → F, if g ∣ mon n c - a then lam (mon n c) else 0) -
            q ^ n / φ| ≤ B * q ^ (((n - j : ℕ) : ℝ) * (1 - δ))) := by
  classical
  intro F _ _ q _ho hq low₀ mon₀ lam δ
  have hq1 : 1 < (Fintype.card F:ℝ) := by
    exact_mod_cast (lt_trans (by decide : (1:ℕ) < 10^200) hq)
  obtain ⟨B,hB,h⟩ := ap_bound hq1
  refine ⟨B,hB,fun n j g a hj hs hg hd hsq ha => ?_⟩
  intro φ₀
  change |(∑ c : Fin n → F, if g ∣ headMon n c - a then weight (headMon n c) else 0) -
    q^n / ((((Finset.univ : Finset (Fin j → F)).filter
      (fun c => IsCoprime (vector j c) g)).card : ℝ))| ≤ _
  rw [vector_sum,vector_phi hg hd]
  exact h n j g a hj hs hg hd hsq ha
