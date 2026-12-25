import Mathlib

namespace QRF
open Finset Real
open ArithmeticFunction hiding log
noncomputable section

-- A complete period has exactly the number of roots in the residue ring.
def roots (d : ℕ) : ℝ := Nat.card {a : ZMod d // a ^ 2 = -1}

def hit (d n : ℕ) : ℝ := if d ∣ n ^ 2 + 1 then 1 else 0

lemma roots_eq {d : ℕ} (hd : 0 < d) :
    roots d = ∑ n ∈ range d, hit d n := by
  have : NeZero d := ⟨hd.ne'⟩
  unfold roots hit
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one]
  congr 1
  symm
  apply card_bij (fun (n : ℕ) _ => (n : ZMod d))
  · intro n hn
    have h := (mem_filter.mp hn).2
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at he
    simpa [eq_neg_iff_add_eq_zero] using he
  · intro a ha b hb e
    have t := congrArg ZMod.val e
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] using t
  · intro a ha
    refine ⟨a.val, mem_filter.mpr ⟨mem_range.mpr a.val_lt, ?_⟩, ZMod.natCast_zmod_val _⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp [(mem_filter.mp ha).2]

lemma roots_mul {a b : ℕ} (h : a.Coprime b) :
    roots (a*b) = roots a * roots b := by
  let e := ZMod.chineseRemainder h
  let f : {x : ZMod (a*b) // x ^ 2 = -1} ≃
      {x : ZMod a // x ^ 2 = -1} × {x : ZMod b // x ^ 2 = -1} :=
    { toFun := fun x =>
        (⟨(e x.val).1, by simpa using congrArg Prod.fst (show (e x.val)^2 = -1 by
          rw [← map_pow, x.property, map_neg, map_one])⟩,
         ⟨(e x.val).2, by simpa using congrArg Prod.snd (show (e x.val)^2 = -1 by
          rw [← map_pow, x.property, map_neg, map_one])⟩)
      invFun := fun y => ⟨e.symm (y.1.val,y.2.val), by
        apply e.injective
        rw [map_pow, e.apply_symm_apply, map_neg, map_one]
        exact Prod.ext y.1.property y.2.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y => by simp }
  unfold roots
  rw [Nat.card_congr f, Nat.card_prod, Nat.cast_mul]

lemma block {d : ℕ} (hd : 0 < d) (x : ℕ) :
    ∑ n ∈ Ico x (x+d), hit d n = roots d := by
  have hr : ∀ n, hit d (n+d) = hit d n := by
    intro n
    have h : n + d ≡ n [MOD d] := Nat.add_mod_right n d
    unfold hit
    simp only [((h.pow 2).add_right 1).dvd_iff (dvd_refl d)]
  induction x with
  | zero => simp [roots_eq hd, Nat.Ico_zero_eq_range]
  | succ x ih =>
    have t := sum_Ico_consecutive (hit d) (show x ≤ x+d by omega) (Nat.le_succ _)
    have s := sum_Ico_consecutive (hit d) (Nat.le_succ x) (show x+1 ≤ x+d+1 by omega)
    rw [Nat.Ico_succ_singleton, sum_singleton, ih, hr] at t
    rw [Nat.Ico_succ_singleton, sum_singleton] at s
    rw [show x.succ + d = x+d+1 by omega]
    linarith

lemma count_err {d : ℕ} (hd : 0 < d) (x : ℕ) :
    |(∑ n ∈ Ico x (2*x), hit d n) - (x : ℝ) / d * roots d| ≤ roots d := by
  have hm : Monotone (fun a => ∑ n ∈ Ico x (x+a), hit d n) := by
    intro a b hab
    apply sum_le_sum_of_subset_of_nonneg
    · exact Ico_subset_Ico_right (Nat.add_le_add_left hab _)
    · intros; unfold hit; split <;> norm_num
  have hb (k : ℕ) : ∑ n ∈ Ico x (x+k*d), hit d n = (k:ℝ) * roots d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, ← sum_Ico_consecutive (hit d)
        (show x ≤ x+k*d by omega) (show x+k*d ≤ x+k*d+d by omega), ih, block hd]
      push_cast
      ring
  let q := x / d
  have l : q*d ≤ x := Nat.div_mul_le_self _ _
  have u : x ≤ (q+1)*d := by
    rw [Nat.succ_mul]
    have e : x % d + q*d = x := Nat.mod_add_div' x d
    have := Nat.mod_lt x hd
    omega
  have a := hm l
  have b := hm u
  simp only [hb, ← two_mul, Nat.cast_add, Nat.cast_one] at a b
  have dd : (0:ℝ) < d := by exact_mod_cast hd
  have r : 0 ≤ roots d := by unfold roots; positivity
  have l' : (q:ℝ) ≤ x/(d:ℝ) := (le_div_iff₀ dd).mpr (by exact_mod_cast l)
  have u' : (x:ℝ)/d ≤ q+1 := (div_le_iff₀ dd).mpr (by exact_mod_cast u)
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right l' r, mul_le_mul_of_nonneg_right u' r]
def chi : ArithmeticFunction ℝ :=
  ⟨fun n => (ZMod.χ₄ n : ℝ), by simp⟩

def coef : ArithmeticFunction ℝ :=
  ⟨fun n => (moebius n : ℝ) * roots n, by simp⟩

lemma cm : chi.IsMultiplicative := by
  constructor
  · change (ZMod.χ₄ (1 : ℕ) : ℝ) = 1
    simp
  intro a b h
  change (ZMod.χ₄ ((a*b : ℕ) : ZMod 4) : ℝ) = (ZMod.χ₄ a : ℝ) * (ZMod.χ₄ b : ℝ)
  rw [Nat.cast_mul, map_mul, Int.cast_mul]

lemma bm : coef.IsMultiplicative := by
  constructor
  · change (moebius 1 : ℝ) * roots 1 = 1
    simp [roots_eq (show 0 < 1 by decide), hit]
  intro a b h
  change (moebius (a*b) : ℝ) * roots (a*b) = (moebius a : ℝ) * roots a *
    ((moebius b : ℝ) * roots b)
  rw [isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul, roots_mul h]
  ring

lemma root_prime {p : ℕ} (hp : p.Prime) : roots p = chi p + 1 := by
  by_cases h : p = 2
  · subst p
    rw [roots_eq (by decide)]
    change _ = (ZMod.χ₄ (2:ℕ) : ℝ) + 1
    rw [sum_range_succ, sum_range_succ]
    norm_num [hit, ZMod.χ₄_nat_eq_if_mod_four]
  have : Fact p.Prime := ⟨hp⟩
  have e := legendreSym.card_sqrts p h (-1)
  rw [legendreSym.at_neg_one h] at e
  unfold roots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change _ = (ZMod.χ₄ p : ℝ) + 1
  simp at e
  exact_mod_cast e

-- The divisor sum of the quadratic character majorizes the absolute coefficients.
-- Their convolution can be negative only after a split prime occurs at least twice.
def rep : ArithmeticFunction ℝ := chi * (zeta : ArithmeticFunction ℝ)
def remn := coef * rep

lemma am : rep.IsMultiplicative := cm.mul isMultiplicative_zeta.natCast
lemma gm : remn.IsMultiplicative := bm.mul am

lemma chip (p k : ℕ) : chi (p^k) = (chi p)^k := by
  change (ZMod.χ₄ ((p^k : ℕ) : ZMod 4) : ℝ) = (ZMod.χ₄ p : ℝ)^k
  rw [Nat.cast_pow, map_pow, Int.cast_pow]

lemma rep_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rep (p^(k+1)) = rep (p^k) + chi p ^ (k+1) := by
  unfold rep
  rw [coe_mul_zeta_apply, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp, sum_range_succ, chip]

lemma bp {p : ℕ} (hp : p.Prime) : coef p = -(chi p + 1) := by
  change (moebius p : ℝ) * roots p = _
  rw [moebius_apply_prime hp, root_prime hp]
  simp

lemma bp2 {p : ℕ} (hp : p.Prime) (k : ℕ) : coef (p^(k+2)) = 0 := by
  change (moebius (p^(k+2)) : ℝ) * roots _ = _
  rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (show k+2 ≠ 1 by omega)]
  simp

lemma gp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    remn (p^(k+1)) = rep (p^(k+1)) - (chi p + 1)*rep (p^k) := by
  unfold remn
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => coef x * rep y),
    Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have e : ∑ i ∈ range k, coef (p ^ (i+1+1)) * rep (p^(k+1) / p^(i+1+1)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [bp2 hp, zero_mul]
  rw [e, zero_add, pow_zero, bm.map_one, one_mul, Nat.div_one,
    Nat.pow_div (by omega) hp.pos, pow_one, bp hp, Nat.add_sub_cancel]
  ring

lemma chi_cases (p : ℕ) : chi p = 0 ∨ chi p = -1 ∨ (chi p = 1 ∧ p % 4 = 1) := by
  change (ZMod.χ₄ p : ℝ) = 0 ∨ (ZMod.χ₄ p : ℝ) = -1 ∨ ((ZMod.χ₄ p : ℝ) = 1 ∧ _)
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp_all

lemma rep_split {p : ℕ} (hp : p.Prime) (h : chi p = 1) (k : ℕ) :
    rep (p^k) = k+1 := by
  induction k with
  | zero => simp [am.map_one]
  | succ k ih => rw [rep_pow hp, h, one_pow, ih]; push_cast; ring

lemma rep_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 ≤ rep (p^k) := by
  rcases chi_cases p with h|h|⟨h,_⟩
  · cases k with
    | zero => simp [am.map_one]
    | succ k =>
      unfold rep
      rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
      simp [chip, h, cm.map_one]
  · induction k using Nat.twoStepInduction with
    | zero => simp [am.map_one]
    | one => rw [rep_pow hp, h]; simp [am.map_one]
    | more k ih _ =>
      rw [rep_pow hp, rep_pow hp, pow_succ _ (k+1), h]
      linarith
  · rw [rep_split hp h]; positivity

lemma coef_bound (n : ℕ) : |coef n| ≤ rep n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [am.map_one, bm.map_one]
  | coprime a b _ _ h ha hb =>
    rw [am.map_mul_of_coprime h, bm.map_mul_of_coprime h, abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  | prime_pow p k hp hk =>
    match k with
    | 1 =>
      have e := rep_pow hp 0
      simp [am.map_one] at e
      rw [pow_one, bp hp, abs_neg, add_comm, ← e, abs_of_nonneg (by simpa using rep_pos hp 1)]
    | k+2 => rw [bp2 hp, abs_zero]; exact rep_pos hp _

def strip (n : ℕ) := ∃ j k m : ℕ, 1 ≤ j ∧
    n = (4*j+1)^(k+2)*m ∧ remn n = -((k:ℝ)+1)*remn m

lemma strip_mul {a b : ℕ} (h : a.Coprime b) (ha : strip a) : strip (a*b) := by
  obtain ⟨j,k,m,hj,rfl,e⟩ := ha
  refine ⟨j,k,m*b,hj,mul_assoc _ _ _,?_⟩
  rw [gm.map_mul_of_coprime h, gm.map_mul_of_coprime (Nat.coprime_mul_iff_left.mp h).2, e,
    mul_assoc]

lemma strip_neg (n : ℕ) : remn n < 0 → strip n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [gm.map_one]
  | coprime a b _ _ h ha hb =>
    rw [gm.map_mul_of_coprime h]
    intro hn
    by_cases e : remn a < 0
    · exact strip_mul h (ha e)
    rw [mul_comm a]
    exact strip_mul h.symm (hb (lt_of_not_ge fun h' => hn.not_ge (mul_nonneg (not_lt.mp e) h')))
  | prime_pow p k hp hk =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    intro hn
    rw [gp hp] at hn
    rcases chi_cases p with h|h|⟨h,ht⟩
    · rw [rep_pow hp, h, zero_pow (by omega : k+1 ≠ 0)] at hn
      linarith
    · rw [h] at hn
      linarith [rep_pos hp (k+1)]
    · have e : p = 4*(p/4)+1 := by omega
      have hh := hp.two_le
      rw [rep_split hp h, rep_split hp h, h] at hn
      cases k with
      | zero => norm_num at hn
      | succ k =>
        refine ⟨p/4,k,1,by omega,by rw [← e, mul_one],?_⟩
        rw [gp hp, rep_split hp h, rep_split hp h, h, gm.map_one]
        push_cast
        ring

lemma conv_sum (f g : ArithmeticFunction ℝ) (N : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, (f*g) n * w n =
    ∑ i ∈ Icc 1 N, f i * ∑ j ∈ Icc 1 (N/i), g j * w (i*j) := by
  let s := (Icc 1 N).sigma fun i => Icc 1 (N/i)
  let u := fun t : (Σ _ : ℕ, ℕ) => t.1 * t.2
  have hu : ∀ t ∈ s, u t ∈ Icc 1 N := by
    rintro ⟨i,j⟩ h
    simp only [s, mem_sigma, mem_Icc] at h
    exact mem_Icc.mpr ⟨Nat.mul_pos h.1.1 h.2.1,
      by simpa [u, mul_comm] using (Nat.le_div_iff_mul_le h.1.1).mp h.2.2⟩
  let v := fun t : (Σ _ : ℕ, ℕ) => f t.1 * (g t.2 * w (u t))
  have he : ∑ i ∈ Icc 1 N, f i * ∑ j ∈ Icc 1 (N/i), g j * w (i*j) =
      ∑ t ∈ s, v t := by simp only [s, sum_sigma, v, u, mul_sum]
  rw [he, ← sum_fiberwise_of_maps_to hu v]
  apply sum_congr rfl
  intro n hn
  have h0 := (mem_Icc.mp hn).1
  have hN := (mem_Icc.mp hn).2
  rw [ArithmeticFunction.mul_apply, sum_mul]
  symm
  apply sum_bij (fun t _ => (t.1,t.2))
  · intro t ht
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp ht).2, by omega⟩
  · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
    simp at h
    simp [h]
  · rintro ⟨i,j⟩ h
    obtain ⟨e,ne⟩ := Nat.mem_divisorsAntidiagonal.mp h
    change i*j = n at e
    have hi : 0 < i := Nat.pos_of_mul_pos_right (e.symm ▸ h0 : 0 < i*j)
    have hj : 0 < j := Nat.pos_of_mul_pos_left (e.symm ▸ h0 : 0 < i*j)
    refine ⟨⟨i,j⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨hi,?_⟩,
      mem_Icc.mpr ⟨hj,?_⟩⟩,e⟩,rfl⟩
    · exact (Nat.le_mul_of_pos_right i hj).trans (e.le.trans hN)
    · exact (Nat.le_div_iff_mul_le hi).mpr (by rw [mul_comm,e]; exact hN)
  · intro t ht
    simp only [v, (mem_filter.mp ht).2, mul_assoc]

lemma chi_sum (N : ℕ) : ∑ i ∈ Icc 1 N, chi i =
    if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, show chi (n+1) =
      (ZMod.χ₄ ((n+1:ℕ) : ZMod 4) : ℝ) by rfl, ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> first | omega | norm_num

lemma mass (N : ℕ) : ∑ i ∈ Icc 1 N, |coef i| ≤ (N:ℝ) := by
  refine (sum_le_sum (fun i _ => coef_bound i)).trans ?_
  unfold rep
  rw [mul_comm]
  have e := conv_sum (zeta : ArithmeticFunction ℝ) chi N (fun _ => 1)
  simp only [mul_one] at e
  rw [e]
  calc
    _ ≤ ∑ _i ∈ Icc 1 N, (1:ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [natCoe_apply, zeta_apply, ite_eq_right (by have := (mem_Icc.mp hi).1; omega), chi_sum]
      split <;> norm_num
    _ = _ := by simp [Nat.card_Icc]

-- Quadratic smoothing vanishes at the upper endpoint. The total loss from
-- stripping one split prime power is bounded by the sum of the rates below.
def cut (b t : ℝ) := (1-t)*(1+b*t)

lemma cut_mono {b x y : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (h : x ≤ y) : cut b y ≤ cut b x := by
  unfold cut
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-b+b*(y+x) by
    have := sub_nonneg.mpr hb'
    have hy := hx.trans h
    positivity)]

lemma cut_pos {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (h : x ≤ 1) :
    0 ≤ cut b x := mul_nonneg (sub_nonneg.mpr h) (by positivity)

def rate (j k : ℕ) : ℝ := ((k:ℝ)+1)/(4*(j:ℝ)+1)^(k+2)

lemma rate_bound {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    ∑ k ∈ range N, rate j k ≤ 1/(16*(j:ℝ)^2) := by
  let p := 4*(j:ℝ)+1
  have hp : 0 < p := by unfold p; positivity
  have ht : 0 < p-1 := by
    unfold p
    have : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  let t := fun k : ℕ => ((k:ℝ)*(p-1)+p)/(p^(k+1)*(p-1)^2)
  have e (k : ℕ) : rate j k = t k - t (k+1) := by
    change ((k:ℝ)+1)/p^(k+2) = _
    unfold t
    push_cast
    rw [pow_succ p (k+1)]
    field_simp
    ring
  have a : t 0 = 1/(16*(j:ℝ)^2) := by
    simp only [t, Nat.cast_zero, zero_mul, zero_add, pow_one]
    field_simp
    unfold p
    ring
  simp_rw [e]
  rw [sum_range_sub', a]
  have : 0 ≤ t N := by unfold t; positivity
  linarith

lemma rates (N : ℕ) :
    ∑ j ∈ Icc 1 N, ∑ k ∈ range N, rate j k ≤ (1:ℝ)/8 := by
  refine (sum_le_sum (fun j hj => rate_bound (mem_Icc.mp hj).1 N)).trans ?_
  suffices ∑ j ∈ Icc 1 N, 1/(16*(j:ℝ)^2) ≤ 1/8 - 1/(16*(N:ℝ)) by
    exact this.trans (sub_le_self _ (by positivity))
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    cases n with
    | zero => norm_num
    | succ n =>
      push_cast at ih ⊢
      have h : 1 / (16 * ((n:ℝ) + 1 + 1)^2) ≤
          1/(16*(n+1)) - 1/(16*((n:ℝ)+1+1)) := by
        field_simp
        nlinarith
      linarith

def wt (b y : ℝ) (n : ℕ) := cut b (n/y) / n

set_option maxHeartbeats 550000 in
lemma residual {b y : ℝ} (hb : 0.30 ≤ b) (hb' : b ≤ 0.4) (hy : 5 ≤ y)
    {N : ℕ} (hn : (N:ℝ) ≤ y) (hn' : 1 ≤ N) :
    0.845 ≤ ∑ n ∈ Icc 1 N, remn n * wt b y n := by
  have hy0 : 0 < y := by linarith
  have hb0 : 0 ≤ b := by linarith
  let s := Icc 1 N
  let P := fun n => max (remn n) 0 * wt b y n
  let Q := fun n => max (-remn n) 0 * wt b y n
  have wp (n) (h : n ∈ s) : 0 ≤ wt b y n := by
    have hny : (n:ℝ) ≤ y := le_trans (by exact_mod_cast (mem_Icc.mp h).2 : (n:ℝ) ≤ N) hn
    exact div_nonneg (cut_pos hb0 (by positivity) ((div_le_one hy0).mpr hny)) (by positivity)
  have pp (n) (h : n ∈ s) : 0 ≤ P n := mul_nonneg (le_max_right _ _) (wp n h)
  have pe : cut b (1/y) ≤ ∑ n ∈ s, P n := by
    have h := single_le_sum pp (show 1 ∈ s from mem_Icc.mpr ⟨le_rfl,hn'⟩)
    simpa only [P, gm.map_one, max_eq_left (zero_le_one' ℝ), one_mul, wt, Nat.cast_one,
      div_one] using h
  have re : ∑ n ∈ Icc 1 N, remn n * wt b y n = ∑ n ∈ s, P n - ∑ n ∈ s, Q n := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    unfold P Q
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [re]
  have hl (n) (h : n ∈ s) (hneg : remn n < 0) :
      ∃ j ∈ s, ∃ k ∈ range N, ∃ m ∈ s, n = (4*j+1)^(k+2)*m ∧
        Q n ≤ rate j k * P m := by
    obtain ⟨j,k,m,hj,e,eq⟩ := strip_neg n hneg
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have hm : 0 < m := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at e; omega
    have hp : 1 < 4*j+1 := by omega
    have hpn : (4*j+1)^(k+2) ≤ n := e ▸ Nat.le_mul_of_pos_right _ hm
    have hmn : m ≤ n := e ▸ Nat.le_mul_of_pos_left _ (by positivity)
    have hu := (Nat.le_self_pow (by omega : k+2 ≠ 0) (4*j+1)).trans hpn
    have hk := (Nat.lt_pow_self (n := k+2) hp).trans_le hpn
    refine ⟨j,mem_Icc.mpr ⟨hj,by omega⟩,k,mem_range.mpr (by omega),m,
      mem_Icc.mpr ⟨hm,hmn.trans h2⟩,e,?_⟩
    have hr : 0 ≤ remn m := by
      by_contra! ht
      exact hneg.not_ge (eq.symm ▸ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity : 0 ≤ (k:ℝ)+1)) ht.le)
    have hc := cut_mono hb0 (by linarith : b ≤ 1) (by positivity : 0 ≤ (m:ℝ)/y)
      (div_le_div_of_nonneg_right (by exact_mod_cast hmn : (m:ℝ) ≤ n) hy0.le)
    unfold Q P wt rate
    rw [max_eq_left (neg_nonneg.mpr hneg.le), max_eq_left hr, eq, neg_mul ((k:ℝ)+1), neg_neg]
    conv_lhs => rhs; rhs; rw [e]
    push_cast
    field_simp
    gcongr
  by_cases hy' : y < 25
  · have hz : ∑ n ∈ s, Q n = 0 := by
      apply sum_eq_zero
      intro n h
      by_cases he : 0 ≤ remn n
      · simp [Q, max_eq_right (neg_nonpos.mpr he)]
      obtain ⟨j,hj,k,_,m,hm,e,_⟩ := hl n h (lt_of_not_ge he)
      have a := (mem_Icc.mp hj).1
      have d := (mem_Icc.mp hm).1
      have l : 25 ≤ n := calc
        25 = 5^2 := by norm_num
        _ ≤ (4*j+1)^2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (4*j+1)^(k+2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ n := e ▸ Nat.le_mul_of_pos_right _ d
      have : 25 ≤ (N:ℝ) := by exact_mod_cast l.trans (mem_Icc.mp h).2
      linarith
    have hc := cut_mono hb0 (by linarith : b ≤ 1) (by positivity : 0 ≤ 1/y)
      (show 1/y ≤ 1/5 by gcongr)
    unfold cut at hc pe
    linarith
  let t := s ×ˢ (range N ×ˢ s)
  let u := fun a : ℕ × ℕ × ℕ => (4*a.1+1)^(a.2.1+2)*a.2.2
  let v := fun a : ℕ × ℕ × ℕ => rate a.1 a.2.1 * P a.2.2
  have vp (a) (ha : a ∈ t) : 0 ≤ v a := by
    have hh := (mem_product.mp (mem_product.mp ha).2).2
    exact mul_nonneg (by unfold rate; positivity) (pp _ hh)
  have hq : ∑ n ∈ s, Q n ≤ ∑ a ∈ t, v a := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun a => u a ∈ s) t)
      (fun a ha _ => vp a ha))
    rw [← sum_fiberwise_eq_sum_filter]
    apply sum_le_sum
    intro n h
    by_cases he : 0 ≤ remn n
    · have eq : Q n = 0 := by simp [Q, max_eq_right (neg_nonpos.mpr he)]
      rw [eq]
      exact sum_nonneg fun a ha => vp a (mem_filter.mp ha).1
    obtain ⟨j,hj,k,hk,m,hm,e,le⟩ := hl n h (lt_of_not_ge he)
    have hx : (j,k,m) ∈ t.filter (fun a => u a = n) := mem_filter.mpr
      ⟨mem_product.mpr ⟨hj,mem_product.mpr ⟨hk,hm⟩⟩,e.symm⟩
    have hsum := single_le_sum (s := t.filter (fun a => u a = n)) (f := v)
      (fun a ha => vp a (mem_filter.mp ha).1) hx
    change Q n ≤ v (j,k,m) at le
    exact le.trans hsum
  have hv : ∑ a ∈ t, v a = (∑ j ∈ s, ∑ k ∈ range N, rate j k) * ∑ m ∈ s, P m := by
    simp only [t, sum_product, v, sum_mul]
    simp only [mul_sum]
  rw [hv] at hq
  have hh := hq.trans (mul_le_mul_of_nonneg_right (rates N) (sum_nonneg pp))
  have hc := cut_mono hb0 (by linarith : b ≤ 1) (by positivity : 0 ≤ 1/y)
    (show 1/y ≤ 1/25 by have : 25 ≤ y := le_of_not_gt hy'; gcongr)
  unfold cut at hc pe
  linarith

-- Two sided logarithm bounds give a common finite harmonic correction.
lemma rising (f : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x ∈ Set.Icc 0 a, ∃ v, HasDerivAt f v x ∧ 0 ≤ v) :
    f 0 ≤ f a := by
  have m : MonotoneOn f (Set.Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨v,d,hv⟩ := h x (interior_subset hx)
      rw [d.deriv]
      exact hv
  exact m ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha

set_option maxHeartbeats 800000 in
lemma log_sandwich {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    2*t + 2*t^3/3 ≤ log (1+t) - log (1-t) ∧
    log (1+t) - log (1-t) ≤ 2*t + 2*t^3/(3*(1-t^2)) := by
  have h (x : ℝ) (hx : x ∈ Set.Icc 0 t) :
      HasDerivAt (fun z : ℝ => log (1+z) - log (1-z)) (2/(1-x^2)) x := by
    have hp : 0 < 1+x := by linarith [hx.1]
    have hn : 0 < 1-x := by linarith [hx.2]
    convert (((hasDerivAt_id' x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id' x).const_sub 1).log hn.ne') using 1
    rw [show 1-x^2 = (1+x)*(1-x) by ring]
    field_simp
    ring
  constructor
  · have e := rising (fun z => log (1+z) - log (1-z) - (2*z + 2*z^3/3)) t ht (by
      intro x hx
      have d := hasDerivAt_id' x
      refine ⟨_, (h x hx).sub ((d.const_mul 2).add (((d.pow 3).const_mul 2).div_const 3)), ?_⟩
      have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
      norm_num
      field_simp
      nlinarith [sq_nonneg (x^2)])
    simpa using e
  · have e := rising (fun z => 2*z + 2*z^3/(3*(1-z^2)) - (log (1+z) - log (1-z))) t ht (by
      intro x hx
      have d := hasDerivAt_id' x
      have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
      refine ⟨_, ((d.const_mul 2).add (((d.pow 3).const_mul 2).div
        (((d.pow 2).const_sub 1).const_mul 3) (by dsimp; positivity))).sub (h x hx), ?_⟩
      norm_num
      field_simp
      nlinarith [sq_nonneg (x^2)])
    simpa using e

lemma log_gap {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    let t := (y-x)/(y+x)
    2*t + 2*t^3/3 ≤ log y - log x ∧
    log y - log x ≤ 2*t + 2*t^3/(3*(1-t^2)) := by
  have hy' := hx.trans_le hy
  let t := (y-x)/(y+x)
  have h : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have u : t < 1 := (div_lt_one (by positivity : 0 < y+x)).mpr (by linarith)
  have he : log (1+t) - log (1-t) = log y - log x := by
    rw [← log_div (by linarith) (by linarith), ← log_div hy'.ne' hx.ne']
    congr 1
    have hn : 0 < 1-t := by linarith
    rw [div_eq_div_iff hn.ne' hx.ne']
    unfold t
    field_simp
    ring
  rw [← he]
  exact log_sandwich h u

lemma log_simple {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    2*(y-x)/(y+x) ≤ log y - log x ∧
    log y - log x ≤ (y-x)*(y+x)/(2*x*y) := by
  have hy' := hx.trans_le hy
  obtain ⟨a,b⟩ := log_gap hx hy
  have h : 0 ≤ (y-x)/(y+x) := div_nonneg (by linarith) (by positivity)
  have e : 1 - ((y-x)/(y+x))^2 = 4*x*y/(y+x)^2 := by field_simp; ring
  rw [e] at b
  constructor
  · rw [mul_div_assoc]
    linarith [pow_nonneg h 3]
  · refine b.trans ?_
    field_simp
    nlinarith [pow_nonneg (sub_nonneg.mpr hy) 3]

set_option maxHeartbeats 600000 in
lemma log_step (x : ℝ) (hx : 1 ≤ x) :
    0.074*(1/x^2 - 1/(x+1)^2) ≤ 1/(2*x) + 1/(2*(x+1)) - (log (x+1) - log x) ∧
    1/(2*x) + 1/(2*(x+1)) - (log (x+1) - log x) ≤ 0.084*(1/x^2 - 1/(x+1)^2) := by
  have hp : 0 < x := by linarith
  obtain ⟨a,b⟩ := log_gap hp (show x ≤ x+1 by linarith)
  rw [add_sub_cancel_left] at a b
  rw [show 1-(1/(x+1+x))^2 = 4*x*(x+1)/(x+1+x)^2 by field_simp; ring] at b
  constructor
  · refine le_trans ?_ (sub_le_sub_left b _)
    field_simp
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hx
    rw [← sub_nonneg]
    ring_nf
    positivity
  · refine (sub_le_sub_left a _).trans ?_
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

def harm (n : ℕ) := ∑ i ∈ Icc 1 n, 1/(i:ℝ)

def centre (n : ℕ) := harm n - log n - 1/(2*(n:ℝ))

lemma centre_step {n : ℕ} (hn : 1 ≤ n) :
    centre n + 0.074/(n:ℝ)^2 ≤ centre (n+1) + 0.074/((n:ℝ)+1)^2 ∧
    centre (n+1) + 0.084/((n:ℝ)+1)^2 ≤ centre n + 0.084/(n:ℝ)^2 := by
  obtain ⟨a,b⟩ := log_step n (by exact_mod_cast hn)
  unfold centre harm
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  have e : 1/((n:ℝ)+1) = 2*(1/(2*(n+1:ℝ))) := by field_simp
  simp only [div_eq_mul_inv] at a b e ⊢
  constructor <;> linarith

lemma gamma_exists (L : ℕ) : ∃ g : ℝ, 0.574 ≤ g ∧ g ≤ 0.584 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ L →
      0.074/(n:ℝ)^2 ≤ g - centre n ∧ g - centre n ≤ 0.084/(n:ℝ)^2 := by
  induction L with
  | zero => exact ⟨0.58, by norm_num, by norm_num, fun n hn he => by omega⟩
  | succ L ih =>
    refine ⟨centre (L+1) + 0.08/((L+1:ℕ):ℝ)^2, ?_⟩
    generalize eq : centre (L+1) + 0.08/((L+1:ℕ):ℝ)^2 = g
    have aux (n : ℕ) (hn : 1 ≤ n) (he : n ≤ L+1) :
        0.074/(n:ℝ)^2 ≤ g - centre n ∧ g - centre n ≤ 0.084/(n:ℝ)^2 := by
      induction he using Nat.decreasingInduction with
      | self =>
        rw [← eq, add_sub_cancel_left]
        constructor <;> gcongr <;> norm_num
      | of_succ n h ih =>
        have hh := ih (by omega)
        push_cast at hh
        obtain ⟨a,b⟩ := centre_step hn
        constructor <;> linarith [hh.1,hh.2]
    have e := aux 1 le_rfl (by omega)
    norm_num [centre, harm] at e
    exact ⟨by linarith [e.1],by linarith [e.2],aux⟩

lemma quad_top {v d : ℝ} (hv : 1 ≤ v) (hu : v ≤ 2) :
    v*d/2 - v*d^2/(v+1) - 0.074*v^2 ≤ 0.079 := by
  have he : v*d/2 - v*d^2/(v+1) ≤ v*(v+1)/16 := by
    have hp : 0 < v+1 := by linarith
    field_simp
    nlinarith [mul_nonneg (by linarith : 0 ≤ v) (sq_nonneg (4*d-v-1))]
  nlinarith [sq_nonneg (v-2)]

lemma quad_low {v d : ℝ} (hv : 1 ≤ v) (hu : v ≤ 1+d) (hd : d ≤ 1/2) :
    -0.084 ≤ v*d/2 - v*d^2/2 - 0.084*v^2 := by
  have he : v*d/4 ≤ v*d/2 - v*d^2/2 := by
    have hd0 : 0 ≤ d := by linarith
    have hv0 : 0 ≤ v := by linarith
    nlinarith [mul_nonneg (mul_nonneg hv0 hd0) (sub_nonneg.mpr hd)]
  nlinarith

set_option maxHeartbeats 800000 in
lemma harm_real {n t H g : ℝ} (hn : 1 ≤ n) (ht : n ≤ t) (hu : t < n+1)
    (lo : 0.074/n^2 ≤ g - (H - log n - 1/(2*n)))
    (hi : g - (H - log n - 1/(2*n)) ≤ 0.084/n^2)
    (hi' : g - (H + 1/(n+1) - log (n+1) - 1/(2*(n+1))) ≤ 0.084/(n+1)^2) :
    -0.084 ≤ t^2*(H-log t-g) + t*(t-n-1/2) ∧
    t^2*(H-log t-g) + t*(t-n-1/2) ≤ 0.079 := by
  have hn0 : 0 < n := by linarith
  have ht0 := hn0.trans_le ht
  have hv : 1 ≤ t/n := (one_le_div hn0).mpr ht
  have hv' : t/n ≤ 1+(t-n) := (div_le_iff₀ hn0).mpr (by nlinarith)
  obtain ⟨a,b⟩ := log_simple hn0 ht
  constructor
  · by_cases he : t-n ≤ 1/2
    · refine (quad_low hv hv' he).trans ?_
      have hh : -(0.084/n^2) + 1/(2*n) - (t-n)*(t+n)/(2*n*t) ≤ H-log t-g := by linarith
      refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hh (sq_nonneg t)) _)
      exact le_of_eq (by field_simp; ring)
    · have hh : -(0.084/(n+1)^2) - 1/(2*(n+1)) + 2*(n+1-t)/(n+1+t) ≤ H-log t-g := by
        have e : 1/(n+1) = 2*(1/(2*(n+1))) := by field_simp
        linarith [(log_simple ht0 hu.le).1]
      refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hh (sq_nonneg t)) _)
      have h1 : -0.084 ≤ t^2 * (-(0.084/(n+1)^2)) := by
        field_simp
        nlinarith
      have h2 : 0 ≤ t^2*(-(1/(2*(n+1))) + 2*(n+1-t)/(n+1+t)) + t*(t-n-1/2) := by
        field_simp
        nlinarith [mul_nonneg (show 0 ≤ n+1-t by linarith)
          (show 0 ≤ n+1+t-2*(n+1)*(n+1-t) by nlinarith)]
      linarith
  · refine le_trans ?_ (quad_top (d := t-n) hv (by linarith))
    have hh : H-log t-g ≤ -(0.074/n^2) + 1/(2*n) - 2*(t-n)/(t+n) := by linarith
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hh (sq_nonneg t)) _) ?_
    exact le_of_eq (by field_simp; ring)

def inner (b t : ℝ) := ∑ i ∈ Icc 1 ⌊t⌋₊, wt b t i

lemma inner_eq (b t : ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, wt b t i =
    harm n - (1-b)*n/t - b*n*(n+1)/(2*t^2) := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    unfold harm at *
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega)]
    unfold wt cut
    push_cast
    by_cases h : t = 0
    · subst t; simp
    field_simp
    ring

def Good (g : ℝ) (L : ℕ) := ∀ n : ℕ, 1 ≤ n → n ≤ L →
    0.074/(n:ℝ)^2 ≤ g - centre n ∧ g - centre n ≤ 0.084/(n:ℝ)^2

set_option maxHeartbeats 650000 in
lemma inner_err {b t g c : ℝ} {L : ℕ} (hg : Good g (L+1))
    (hb : 0.32 ≤ b) (hb' : b ≤ 0.4) (hc : c = 1-b/2-g)
    (ht : 1 ≤ t) (hu : ⌊t⌋₊ ≤ L) :
    |t^2*(inner b t - (log t - c)) - t*((1-b)/2)| ≤ 0.129 := by
  let n := ⌊t⌋₊
  have h1 : 1 ≤ n := Nat.le_floor (by simpa using ht)
  have h2 : (n:ℝ) ≤ t := Nat.floor_le (by linarith)
  have h3 : t < (n:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨hl,hr⟩ := hg n h1 (by omega)
  have hr' := (hg (n+1) (by omega) (by omega)).2
  unfold centre at hr'
  rw [show harm (n+1) = harm n + 1/((n+1:ℕ):ℝ) from sum_Icc_succ_top (by omega) _] at hr'
  push_cast at hr'
  obtain ⟨a,d⟩ := harm_real (by exact_mod_cast h1 : (1:ℝ) ≤ n) h2 h3 hl hr hr'
  have e : t^2*(inner b t - (log t - c)) - t*((1-b)/2) =
      t^2*(harm n-log t-g) + t*(t-n-1/2) + b/2*((t-n)*(1-(t-n))) := by
    unfold inner
    rw [inner_eq, hc]
    dsimp only [n]
    have hp : 0 < t := by linarith
    field_simp
    ring
  rw [e, abs_le]
  have h4 : 0 ≤ (t-n)*(1-(t-n)) := mul_nonneg (by linarith) (by linarith)
  have h5 : (t-n)*(1-(t-n)) ≤ 1/4 := by nlinarith [sq_nonneg (t-n-1/2)]
  constructor
  · linarith [mul_nonneg (by linarith : 0 ≤ b) h4]
  · linarith [mul_le_mul hb' h5 h4 (by norm_num)]

-- Finite alternating tails on odd indices. The first two terms of the
-- expansion supply terminal data beyond the largest argument needed.
def rBase (x : ℝ) := (x+1)/(2*x^2)
def uBase (x : ℝ) := 1/(2*x^2)

def bounds (x r u : ℝ) :=
  rBase x - 1/(3*x^3) ≤ r ∧ r ≤ rBase x + 1/(3*x^3) ∧
  uBase x - 1/x^3 ≤ u ∧ u ≤ uBase x + 1/x^3

set_option maxHeartbeats 1500000 in
lemma iterate {x r u : ℝ} (hx : 7 ≤ x) (h : bounds (x+2) r u) :
    bounds x (1/x-r) ((log (x+2)-log x)*r-u) := by
  obtain ⟨a,b,c,d⟩ := h
  have hp : 0 < x := by linarith
  obtain ⟨l,h⟩ := log_simple hp (show x ≤ x+2 by linarith)
  rw [add_sub_cancel_left] at l h
  have hl : 0 ≤ 2*2/(x+2+x) := by positivity
  have hr : 0 ≤ r := by
    apply le_trans _ a
    unfold rBase
    field_simp
    nlinarith
  have ll := sub_le_sub (mul_le_mul l a (by
    unfold rBase; field_simp; nlinarith) (hl.trans l)) d
  have hh := sub_le_sub (mul_le_mul h b hr (by positivity)) c
  unfold bounds
  refine ⟨le_trans ?_ (sub_le_sub_left b _), (sub_le_sub_left a _).trans ?_,
    le_trans ?_ ll, hh.trans ?_⟩ <;>
    simp only [rBase, uBase] <;> field_simp <;>
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hx <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

def tails (m : ℕ) : ℕ → ℝ × ℝ
  | 0 => (rBase m, uBase m)
  | k+1 =>
    let a := tails (m+2) k
    (1/(m:ℝ)-a.1, (log ((m:ℝ)+2) - log m)*a.1 - a.2)

lemma tail_bounds (k m : ℕ) (hm : 7 ≤ m) :
    bounds m (tails m k).1 (tails m k).2 := by
  induction k generalizing m with
  | zero =>
    simp only [tails, bounds]
    exact ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity),
      sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  | succ k ih =>
    have h := ih (m+2) (by omega)
    rw [Nat.cast_add,Nat.cast_ofNat] at h
    exact iterate (by exact_mod_cast hm : (7:ℝ) ≤ m) h

def oddAt (j : ℕ) : ℝ := 2*j+1

def R (L j : ℕ) := (tails (2*j+1) (L+3-j)).1
def U (L j : ℕ) := (tails (2*j+1) (L+3-j)).2

lemma link (L j : ℕ) (hj : j ≤ L+2) :
    R L j = 1/oddAt j - R L (j+1) ∧
    U L j = (log (oddAt (j+1)) - log (oddAt j))*R L (j+1) - U L (j+1) := by
  unfold R U
  rw [show L+3-j = (L+3-(j+1))+1 by omega, tails,
    show 2*(j+1)+1 = 2*j+1+2 by omega]
  unfold oddAt
  push_cast
  constructor
  · rfl
  · rw [show 2*((j:ℝ)+1)+1 = 2*j+1+2 by ring]

lemma tail_box (L j : ℕ) (hj : 3 ≤ j) : bounds (oddAt j) (R L j) (U L j) := by
  have h := tail_bounds (L+3-j) (2*j+1) (by omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

def shift (L : ℕ) := U L 0 / R L 0

lemma box5 (L : ℕ) :
    0.11739 ≤ R L 2 ∧ R L 2 ≤ 0.11934 ∧ 0.014 ≤ U L 2 ∧ U L 2 ≤ 0.02051 := by
  obtain ⟨a,b,c,d⟩ := tail_box L 3 le_rfl
  obtain ⟨e,f⟩ := link L 2 (by omega)
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 5) (show (5:ℝ) ≤ 7 by norm_num)
  norm_num [rBase,uBase,oddAt] at a b c d e f l h
  have lo := mul_le_mul l a (by norm_num) (by linarith)
  rw [← sub_le_iff_le_add] at h
  have hi := mul_le_mul h b (by linarith) (by norm_num)
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma box3 (L : ℕ) :
    0.21399 ≤ R L 1 ∧ R L 1 ≤ 0.21595 ∧ 0.0394 ≤ U L 1 ∧ U L 1 ≤ 0.04701 := by
  obtain ⟨a,b,c,d⟩ := box5 L
  obtain ⟨e,f⟩ := link L 1 (by omega)
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 3) (show (3:ℝ) ≤ 5 by norm_num)
  norm_num [oddAt] at e f l h
  have lo := mul_le_mul l a (by norm_num) (by linarith)
  rw [← sub_le_iff_le_add] at h
  have hi := mul_le_mul h b (by linarith) (by norm_num)
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma box1 (L : ℕ) :
    0.78 ≤ R L 0 ∧ R L 0 ≤ 0.79 ∧ 0.239 ≤ shift L ∧ shift L ≤ 0.256 := by
  obtain ⟨a,b,c,d⟩ := box3 L
  obtain ⟨e,f⟩ := link L 0 (by omega)
  norm_num [oddAt] at e f
  have lo := mul_le_mul log_three_gt_d9.le a (by norm_num) (by linarith [log_three_gt_d9])
  have hi := mul_le_mul log_three_lt_d9.le b (by linarith) (by norm_num)
  have hr : 0 < R L 0 := by linarith
  exact ⟨by linarith,by linarith,(le_div_iff₀ hr).mpr (by linarith),
    (div_le_iff₀ hr).mpr (by linarith)⟩

lemma box_odd (L j : ℕ) (hj : 1 ≤ j) :
    0.5 ≤ oddAt j*R L j ∧ oddAt j*R L j ≤ 0.65 ∧
    0 ≤ U L j ∧ U L j ≤ shift L * R L j := by
  have hc := (box1 L).2.2.1
  by_cases hj1 : j = 1
  · subst j
    obtain ⟨a,b,c,d⟩ := box3 L
    norm_num [oddAt]
    refine ⟨by linarith,by linarith,by linarith,?_⟩
    linarith [mul_le_mul hc a (by norm_num) (by linarith)]
  by_cases hj2 : j = 2
  · subst j
    obtain ⟨a,b,c,d⟩ := box5 L
    norm_num [oddAt]
    refine ⟨by linarith,by linarith,by linarith,?_⟩
    linarith [mul_le_mul hc a (by norm_num) (by linarith)]
  have hm : 7 ≤ oddAt j := by unfold oddAt; exact_mod_cast (show 7 ≤ 2*j+1 by omega)
  obtain ⟨a,b,c,d⟩ := tail_box L j (by omega)
  generalize oddAt j = x at *
  have hp : 0 < x := by linarith
  have he : 0.5 ≤ x * R L j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a hp.le)
    unfold rBase
    field_simp
    nlinarith
  refine ⟨he, (mul_le_mul_of_nonneg_left b hp.le).trans ?_, le_trans ?_ c,d.trans ?_⟩
  · unfold rBase; field_simp; nlinarith
  · unfold uBase; field_simp; nlinarith
  · have hr : 0 ≤ R L j := nonneg_of_mul_nonneg_right (by linarith) hp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hr)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by norm_num))
    unfold uBase rBase
    field_simp
    nlinarith

def tail (L : ℕ) (y : ℝ) (j : ℕ) :=
  (shift L + log (oddAt j) - log y)*R L j - U L j

lemma tail_zero (L : ℕ) (y : ℝ) : tail L y 0 = -(R L 0 * log y) := by
  have hp : 0 < R L 0 := by linarith [(box1 L).1]
  unfold tail shift
  norm_num [oddAt]
  field_simp
  ring

lemma tail_step {L j : ℕ} (hj : j ≤ L+2) (y : ℝ) :
    tail L y j + tail L y (j+1) = (shift L + log (oddAt j) - log y)/oddAt j := by
  obtain ⟨e,f⟩ := link L j hj
  unfold tail
  rw [e,f]
  ring

lemma tail_small {L j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) (hu : y ≤ oddAt j) :
    0 ≤ y * tail L y j ∧ y * tail L y j ≤ 0.325 := by
  have ho : 0 < oddAt j := by unfold oddAt; positivity
  obtain ⟨a,b,c,d⟩ := box_odd L j hj
  have hr : 0 ≤ R L j := nonneg_of_mul_nonneg_right (by linarith) ho
  have he := log_le_sub_one_of_pos (by positivity : 0 < oddAt j/(2*y))
  rw [log_div ho.ne' (by positivity), log_mul (by norm_num) hy.ne'] at he
  have h : y * (shift L + log (oddAt j) - log y) ≤ oddAt j / 2 := by
    have e : y*(oddAt j/(2*y)) = oddAt j/2 := by field_simp
    have g : shift L + log (oddAt j) - log y ≤ oddAt j/(2*y) := by
      linarith [log_two_lt_d9,(box1 L).2.2.2]
    exact (mul_le_mul_of_nonneg_left g hy.le).trans_eq e
  unfold tail
  constructor
  · apply mul_nonneg hy.le
    linarith [mul_le_mul_of_nonneg_right (Real.log_le_log hy hu) hr]
  · linarith [mul_le_mul_of_nonneg_right h hr, mul_nonneg hy.le c]

def baseTerm (L : ℕ) (y A : ℝ) (n : ℕ) :=
  (log y - log n - shift L) / n + A/y

lemma prefix_sum {L N : ℕ} (hN : N ≤ L) (y A : ℝ) :
    let j := (N+1)/2
    (∑ i ∈ Icc 1 N, chi i * baseTerm L y A i) =
      R L 0 * log y + (if j % 2 = 0 then tail L y j else A/y - tail L y j) ∧
    (∑ i ∈ Icc 1 N, |chi i| * i) = (j:ℝ)^2 := by
  induction N with
  | zero =>
    norm_num [tail_zero]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    dsimp only
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), a, b]
    have hc : chi (n+1) =
        if (n+1) % 2 = 0 then 0 else if (n+1) % 4 = 1 then 1 else -1 := by
      change (ZMod.χ₄ ((n+1:ℕ) : ZMod 4) : ℝ) = _
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      push_cast
      rfl
    rw [hc]
    by_cases he : (n+1) % 2 = 0
    · rw [ite_eq_left he, show (n+1+1)/2 = (n+1)/2 by omega]
      simp
    rw [ite_eq_right he]
    let j := (n+1)/2
    have eo : ((n+1:ℕ):ℝ) = oddAt j := by
      unfold oddAt
      exact_mod_cast (show n+1 = 2*j+1 by omega)
    rw [show (n+1+1)/2 = (n+1)/2+1 by omega]
    unfold baseTerm
    rw [eo]
    have t := tail_step (L := L) (j := j) (by omega) y
    by_cases h : (n+1) % 4 = 1
    · rw [ite_eq_left h, ite_eq_left (show (n+1)/2 % 2 = 0 by omega),
        ite_eq_right (show ((n+1)/2+1) % 2 ≠ 0 by omega)]
      constructor
      · dsimp only [j] at *
        simp only [div_eq_mul_inv] at t ⊢
        linarith
      · rw [abs_one, Nat.cast_add, Nat.cast_one]
        unfold oddAt j
        ring
    · rw [ite_eq_right h, ite_eq_right (show (n+1)/2 % 2 ≠ 0 by omega),
        ite_eq_left (show ((n+1)/2+1) % 2 = 0 by omega)]
      constructor
      · dsimp only [j] at *
        simp only [div_eq_mul_inv] at t ⊢
        linarith
      · rw [abs_neg, abs_one, Nat.cast_add, Nat.cast_one]
        unfold oddAt j
        ring

lemma prefix_err {L N : ℕ} (hN : N ≤ L) (h1 : 1 ≤ N) {y A : ℝ} (hy : 0 < y)
    (hu : y < (N:ℝ)+1) (ha : 0 ≤ A) (ha' : A ≤ 0.34) :
    |y*((∑ i ∈ Icc 1 N, chi i * baseTerm L y A i) - R L 0 * log y)| ≤ 0.34 := by
  rw [(prefix_sum hN y A).1, add_sub_cancel_left]
  let j := (N+1)/2
  have hj : 1 ≤ j := by omega
  have ht : y ≤ oddAt j := by
    unfold oddAt
    have h : (N:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast (show N ≤ 2*j by omega)
    linarith
  obtain ⟨a,b⟩ := tail_small (L := L) hj hy ht
  dsimp only [j] at a b
  split
  · rw [abs_of_nonneg a]
    linarith
  · rw [mul_sub, mul_div_cancel₀ _ hy.ne', abs_le]
    constructor <;> linarith

-- Bound variation of the scaled remainder on each unit interval and
-- join the intervals. Centered character sums have absolute value one half.
def err (b c t : ℝ) := t*(inner b t - (log t - c)) - (1-b)/2

lemma err_bound {L : ℕ} {g b c t : ℝ} (hg : Good g (L+1))
    (hb : 0.32 ≤ b) (hb' : b ≤ 0.4) (hc : c = 1-b/2-g)
    (ht : 1 ≤ t) (hu : ⌊t⌋₊ ≤ L) : |err b c t| ≤ 0.129/t := by
  have hp : 0 < t := by linarith
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul]
  simp only [abs_of_pos hp]
  convert inner_err hg hb hb' hc ht hu using 2
  unfold err
  ring

def piece (n : ℕ) (b c t : ℝ) :=
  t*(harm n - log t + c) - (1-b)*n - b*n*(n+1)/(2*t) - (1-b)/2

lemma piece_eq {n : ℕ} {t : ℝ} (b c : ℝ) (hp : 0 < t) (hl : (n:ℝ) ≤ t)
    (hu : t ≤ n+1) : piece n b c t = err b c t := by
  have e : inner b t = ∑ i ∈ Icc 1 n, wt b t i := by
    unfold inner
    rcases hu.eq_or_lt with rfl|h
    · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.floor_natCast, sum_Icc_succ_top (by omega)]
      have hz : wt b ((n+1:ℕ):ℝ) (n+1) = 0 := by simp [wt, cut, div_self hp.ne']
      rw [hz, add_zero]
    · rw [(Nat.floor_eq_iff hp.le).mpr ⟨hl,h⟩]
  unfold err piece
  rw [e, inner_eq]
  field_simp
  ring

lemma piece_deriv (n : ℕ) (b c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (piece n b c)
      ((piece n b c t + (1-b)/2 + n - t + b*n*((n+1)-t)/t)/t) t := by
  have h := hasDerivAt_id' t
  convert (((h.mul ((((h.log ht.ne').const_sub (harm n))).add_const c)).sub_const
    ((1-b)*n)).sub ((hasDerivAt_const t (b*(n:ℝ)*(n+1))).div (h.const_mul 2)
      (by dsimp; positivity))).sub_const ((1-b)/2) using 1
  · funext z; rfl
  unfold piece
  field_simp
  ring

lemma piece_slope {L n : ℕ} {g b c t : ℝ} (hg : Good g (L+1))
    (hb : 0.32 ≤ b) (hb' : b ≤ 0.4) (hc : c = 1-b/2-g)
    (hn : 1 ≤ n) (hL : n ≤ L) (hl : (n:ℝ) < t) (hu : t < n+1) :
    |piece n b c t + (1-b)/2 + n - t + b*n*((n+1)-t)/t| ≤ 0.9 := by
  have ht : 1 ≤ t := le_trans (by exact_mod_cast hn : (1:ℝ) ≤ n) hl.le
  have hp : 0 < t := by linarith
  have he := err_bound hg hb hb' hc ht (by
    rw [(Nat.floor_eq_iff hp.le).mpr ⟨hl.le,hu⟩]; exact hL)
  have hh := abs_le.mp (he.trans (show 0.129/t ≤ 0.129 by rw [div_le_iff₀ hp]; linarith))
  have ha : 0 ≤ b*n*((n+1)-t)/t := by
    have hb0 : 0 ≤ b := by linarith
    have hn0 : 0 ≤ (n:ℝ)+1-t := by linarith
    positivity
  have hd : b*n*((n+1)-t)/t ≤ b := by
    rw [div_le_iff₀ hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  rw [piece_eq b c hp hl.le hu.le, abs_le]
  constructor <;> linarith [hh.1,hh.2]

lemma slopes {a d : ℝ} {f f' : ℝ → ℝ} (ha : 0 < a)
    (hd : ∀ t ∈ Set.Icc a d, HasDerivAt f (f' t / t) t)
    (hb : ∀ t ∈ Set.Ioo a d, |f' t| ≤ 0.9)
    {x y : ℝ} (hx : a ≤ x) (h : x ≤ y) (hy : y ≤ d) :
    |f y - f x| ≤ 0.9 * (log y - log x) := by
  have hm (s : ℝ) (hs : s = 1 ∨ s = -1) :
      MonotoneOn (fun t => 0.9 * log t + s * f t) (Set.Icc a d) := by
    have he (t) (ht : t ∈ Set.Icc a d) :=
      ((Real.hasDerivAt_log (ha.trans_le ht.1).ne').const_mul 0.9).add ((hd t ht).const_mul s)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (he t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (he t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      erw [(he t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      have hp := ha.trans ht.1
      obtain ⟨l,r⟩ := abs_le.mp (hb t ht)
      field_simp
      rcases hs with rfl|rfl <;> linarith
  have he : x ∈ Set.Icc a d := ⟨hx,h.trans hy⟩
  have hf : y ∈ Set.Icc a d := ⟨hx.trans h, hy⟩
  rw [abs_le]
  constructor <;> linarith [hm 1 (Or.inl rfl) he hf h, hm (-1) (Or.inr rfl) he hf h]

lemma err_range {L : ℕ} {g b c : ℝ} (hg : Good g (L+1))
    (hb : 0.32 ≤ b) (hb' : b ≤ 0.4) (hc : c = 1-b/2-g)
    {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (hL : ⌊y⌋₊ ≤ L) :
    |err b c y - err b c x| ≤ 0.9 * (log y - log x) := by
  have step (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ L)
      (s t : ℝ) (hs : (n:ℝ) ≤ s) (ht : s ≤ t) (hd : t ≤ (n:ℝ)+1) :
      |err b c t - err b c s| ≤ 0.9 * (log t - log s) := by
    have hp : (0:ℝ) < n := by positivity
    rw [← piece_eq b c (hp.trans_le (hs.trans ht)) (hs.trans ht) hd,
      ← piece_eq b c (hp.trans_le hs) hs (ht.trans hd)]
    exact slopes hp (fun z hz => piece_deriv n b c (hp.trans_le hz.1))
      (fun z hz => piece_slope hg hb hb' hc hn hu hz.1 hz.2) hs ht hd
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have hi : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by linarith)
  suffices ∀ n : ℕ, ⌊x⌋₊ ≤ n → n ≤ L →
      ∀ t : ℝ, x ≤ t → t ≤ (n:ℝ)+1 →
        |err b c t - err b c x| ≤ 0.9 * (log t - log x) from
    this _ (Nat.floor_mono hy) hL y hy (Nat.lt_floor_add_one _).le
  intro n h
  induction h with
  | refl =>
    intro hu t ht hd
    exact step _ hn hu x t hi ht hd
  | @step n h ih =>
    intro hu t ht hd
    push_cast at hd
    by_cases hs : t ≤ (n:ℝ)+1
    · exact ih (by omega) t ht hs
    have hxn : x ≤ (n:ℝ)+1 := le_trans (Nat.lt_floor_add_one x).le (by gcongr; exact h)
    have h1 := ih (by omega) _ hxn le_rfl
    have h2 := step (n+1) (by omega) hu ((n:ℝ)+1) t (by simp) (by linarith) (by simpa)
    exact (abs_sub_le _ (err b c ((n:ℝ)+1)) _).trans (by linarith)

lemma centered (n : ℕ) : |(∑ i ∈ Icc 1 n, chi i) - 1/2| = 1/2 := by
  rw [chi_sum]
  split <;> norm_num

lemma abel (F : ℕ → ℝ) (N : ℕ) (hn : 9 ≤ N)
    (hf : ∀ n : ℕ, 9 ≤ n → n ≤ N → |F n| ≤ 0.129)
    (hd : ∀ n : ℕ, 9 ≤ n → n < N → |F (n+1) - F n| ≤
      0.9 * (log ((n+1:ℕ):ℝ) - log n)) :
    |∑ i ∈ Icc 9 N, chi i * F i| ≤ 0.129 + 0.45*(log N - log 9) := by
  let C := fun n => (∑ i ∈ Icc 1 n, chi i) - 1/2
  have aux (n : ℕ) (h : 9 ≤ n) (hu : n ≤ N) :
      |(∑ i ∈ Icc 9 n, chi i * F i) - C n * F n| ≤
      0.129/2 + 0.45*(log n - log 9) := by
    induction h with
    | refl =>
      rw [Icc_self, sum_singleton, ← sub_mul, abs_mul]
      have e : chi 9 - C 9 = -(C 8) := by
        unfold C
        rw [show 9 = 8+1 by rfl, sum_Icc_succ_top (show 1 ≤ 8+1 by decide)]
        ring
      rw [e, abs_neg, show |C 8| = 1/2 from centered 8]
      norm_num
      linarith [hf 9 le_rfl hu]
    | @step n h ih =>
      have hc : C (n+1) = C n + chi (n+1) := by
        unfold C
        rw [sum_Icc_succ_top (by omega)]
        ring
      rw [sum_Icc_succ_top (Nat.le.step h), hc]
      have e (s : ℝ) : s + chi (n+1)*F (n+1) - (C n+chi (n+1))*F (n+1) =
          (s - C n*F n) - C n*(F (n+1)-F n) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, show |C n| = 1/2 from centered n]
      linarith [ih (by omega),hd n h hu]
  have hh := abs_sub_le (∑ i ∈ Icc 9 N, chi i * F i) (C N * F N) 0
  rw [sub_zero, sub_zero, abs_mul, show |C N| = 1/2 from centered N] at hh
  linarith [aux N hn le_rfl, hf N hn le_rfl]

def kernel (b y : ℝ) :=
  ∑ i ∈ Icc 1 ⌊y⌋₊, chi i * (inner b (y/i)/i)

lemma wt_mul (b y : ℝ) (i j : ℕ) : wt b y (i*j) = wt b (y/i) j / i := by
  unfold wt
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring_nf

lemma kernel_rep (b y : ℝ) :
    ∑ i ∈ Icc 1 ⌊y⌋₊, rep i * wt b y i = kernel b y := by
  unfold rep kernel
  rw [conv_sum]
  refine sum_congr rfl fun i hi => ?_
  unfold inner
  rw [Nat.floor_div_natCast, sum_div]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
  rw [natCoe_apply,zeta_apply,ite_eq_right h,Nat.cast_one,one_mul,wt_mul]

lemma coef_conv (b y : ℝ) :
    ∑ i ∈ Icc 1 ⌊y⌋₊, remn i * wt b y i =
    ∑ i ∈ Icc 1 ⌊y⌋₊, coef i * (kernel b (y/i)/i) := by
  unfold remn
  rw [conv_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← kernel_rep, Nat.floor_div_natCast, sum_div]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [wt_mul, mul_div_assoc]

lemma big_err {L : ℕ} {g b y : ℝ} (hg : Good g (L+1))
    (hb : 0.32 ≤ b) (hb' : b ≤ 0.4) (hc : shift L = 1-b/2-g)
    (hy : 9 ≤ y) (hL : ⌊y⌋₊ ≤ L) :
    |y*(kernel b y - R L 0 * log y)| ≤ 0.71 + 0.45*(log y - log 9) := by
  have hp : 0 < y := by linarith
  let N := ⌊y⌋₊
  have hn : 9 ≤ N := Nat.le_floor (by simpa)
  have hn' : (N:ℝ) ≤ y := Nat.floor_le hp.le
  let F := fun i : ℕ => err b (shift L) (y/i)
  have ht (i : ℕ) (ha : 1 ≤ i) (hd : i ≤ N) : 1 ≤ y/i :=
    (one_le_div (by positivity : (0:ℝ) < i)).mpr ((Nat.le_floor_iff hp.le).mp hd)
  have hu (i : ℕ) : ⌊y/i⌋₊ ≤ L := by
    rw [Nat.floor_div_natCast]
    exact (Nat.div_le_self _ _).trans hL
  have he (i : ℕ) (ha : 1 ≤ i) (hd : i ≤ N) : |F i| ≤ 0.129 / (y/i) :=
    err_bound hg hb hb' hc (ht i ha hd) (hu i)
  have hs : |∑ i ∈ Icc 1 8, chi i * F i| ≤ 0.24 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Icc 1 8, (0.129/y) * (|chi i| * i) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨ha,hd⟩ := mem_Icc.mp hi
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (he i ha (by omega)) (abs_nonneg _)).trans_eq ?_
        field_simp
      _ ≤ _ := by
        rw [← mul_sum, (prefix_sum (show 8 ≤ L by omega) y 0).2]
        norm_num
        field_simp
        linarith
  have hl : |∑ i ∈ Icc 9 N, chi i * F i| ≤ 0.129 + 0.45*(log y - log 9) := by
    refine le_trans (abel F N hn ?_ ?_) ?_
    · intro i ha hd
      exact (he i (by omega) hd).trans (div_le_self (by norm_num) (ht i (by omega) hd))
    · intro i ha hd
      have hi : 0 < (i:ℝ) := by positivity
      have h := err_range hg hb hb' hc (ht (i+1) (by omega) hd)
        (show y/((i+1:ℕ):ℝ) ≤ y/i by gcongr; omega) (hu i)
      rw [log_div hp.ne' hi.ne',log_div hp.ne' (by positivity),
        show log y - log i - (log y - log ((i+1:ℕ):ℝ)) =
          log ((i+1:ℕ):ℝ) - log i by ring,abs_sub_comm] at h
      exact h
    · have hv : 0 < (N:ℝ) := by positivity
      linarith [Real.log_le_log hv hn']
  let S := ∑ i ∈ Icc 1 N, chi i * baseTerm L y ((1-b)/2) i
  have hv : |y*(S-R L 0*log y)| ≤ 0.34 :=
    prefix_err hL (by omega) hp (Nat.lt_floor_add_one _) (by linarith) (by linarith)
  have eq : y*(kernel b y - R L 0 * log y) = y*(S-R L 0*log y) +
      ((∑ i ∈ Icc 1 8, chi i * F i) + ∑ i ∈ Icc 9 N, chi i * F i) := by
    have hd : Disjoint (Icc 1 8) (Icc 9 N) := by
      rw [disjoint_left]
      simp only [mem_Icc]
      omega
    have hs' : Icc 1 8 ∪ Icc 9 N = Icc 1 N := by
      ext
      simp only [mem_union,mem_Icc]
      omega
    rw [← sum_union hd, hs']
    suffices y*(kernel b y - S) = ∑ i ∈ Icc 1 N, chi i * F i by linarith
    unfold kernel S
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi0 : 0 < (i:ℝ) := by have := (mem_Icc.mp hi).1; positivity
    unfold F err baseTerm
    rw [log_div hp.ne' hi0.ne']
    field_simp
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  linarith [abs_add_le (∑ i ∈ Icc 1 8, chi i*F i) (∑ i ∈ Icc 9 N, chi i*F i)]

-- The first eight intervals use rational bounds at both endpoints.
def low (C a w z h x : ℝ) :=
  x*C - a + 0.32*(a-w/x) - 0.787*x*(h+x/z-1)
def high (C a w z l x : ℝ) :=
  x*C - a + 0.375*(a-w*(2/z-x/z^2)) - 0.784*(x*(l+1)-z)

set_option maxHeartbeats 900000 in
lemma envelope {C a w z l h n B y r b : ℝ}
    (hz : 0 < z) (hl : l ≤ log z) (hh : log z ≤ h)
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hw : 0 ≤ w) (hwa : w ≤ n*a)
    (hy : n ≤ y) (hu : y ≤ n+1) (hr : 0.784 ≤ r) (hr' : r ≤ 0.787)
    (hb : 0.32 ≤ b) (hb' : b ≤ 0.375)
    (h1 : -B ≤ low C a w z h n) (h2 : -B ≤ low C a w z h (n+1))
    (h3 : high C a w z l n ≤ B) (h4 : high C a w z l (n+1) ≤ B) :
    |y*C - a + b*(a-w/y) - r*y*log y| ≤ B := by
  have hn0 : 0 < n := by linarith
  have hp := hn0.trans_le hy
  have hd : 0 ≤ a-w/y := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by nlinarith))
  have ht := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hu)
  have hv := Real.log_nonneg (hn.trans hy)
  have q := mul_nonneg hp.le hv
  have hm := sub_nonneg.mpr hu
  have hk := sub_nonneg.mpr hy
  rw [abs_le]
  constructor
  · have hx : -B ≤ low C a w z h y := by
      have t : (n+1-y)*low C a w z h n + (y-n)*low C a w z h (n+1) ≤ low C a w z h y := by
        have eq : low C a w z h y -
            ((n+1-y)*low C a w z h n + (y-n)*low C a w z h (n+1)) =
            (y-n)*(n+1-y)*(0.787/z + 0.32*w/(n*(n+1)*y)) := by
          unfold low
          field_simp
          ring
        rw [← sub_nonneg,eq]
        exact mul_nonneg ht (by positivity)
      linarith [mul_le_mul_of_nonneg_left h1 hm,mul_le_mul_of_nonneg_left h2 hk]
    have e := log_le_sub_one_of_pos (div_pos hp hz)
    rw [log_div hp.ne' hz.ne'] at e
    have he : log y ≤ h+y/z-1 := by linarith
    unfold low at hx
    linarith [mul_le_mul_of_nonneg_right hb hd, mul_le_mul_of_nonneg_right hr' q,
      mul_le_mul_of_nonneg_left he hp.le]
  · have hx : high C a w z l y ≤ B := by
      have e : high C a w z l y =
          (n+1-y)*high C a w z l n + (y-n)*high C a w z l (n+1) := by
        unfold high
        simp only [div_eq_mul_inv]
        ring
      linarith [mul_le_mul_of_nonneg_left h3 hm,mul_le_mul_of_nonneg_left h4 hk]
    have e := log_le_sub_one_of_pos (div_pos hz hp)
    rw [log_div hz.ne' hp.ne'] at e
    have hly : y*(l+1)-z ≤ y*log y := by
      have t := mul_le_mul_of_nonneg_left e hp.le
      rw [mul_sub y (z/y), mul_div_cancel₀ _ hp.ne'] at t
      linarith [mul_le_mul_of_nonneg_left hl hp.le]
    have he : w*(2/z-y/z^2) ≤ w/y := by
      rw [div_eq_mul_one_div w y]
      apply mul_le_mul_of_nonneg_left _ hw
      field_simp
      nlinarith [sq_nonneg (z-y)]
    unfold high at hx
    linarith [mul_le_mul_of_nonneg_right hb' hd, mul_le_mul_of_nonneg_right hr q]

lemma chi_val (n : ℕ) : chi n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  change (ZMod.χ₄ n : ℝ) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  push_cast
  rfl

lemma rep1 : rep 1 = 1 := by
  unfold rep
  rw [coe_mul_zeta_apply, show Nat.divisors 1 = {1} by decide]
  norm_num [chi_val]

lemma model1 {b y : ℝ} (hy : 0 < y) :
    y * (∑ i ∈ Icc 1 1, rep i * wt b y i) = y*1 - 1 + b*(1-1/y) := by
  rw [show Icc 1 1 = ({1} : Finset ℕ) by decide]
  norm_num [rep1,wt,cut]
  field_simp

lemma rep2 : rep 2 = 1 := by
  unfold rep
  rw [coe_mul_zeta_apply, show Nat.divisors 2 = {1,2} by decide]
  norm_num [chi_val]

lemma model2 {b y : ℝ} (hy : 0 < y) :
    y * (∑ i ∈ Icc 1 2, rep i * wt b y i) = y*1.5 - 2 + b*(2-3/y) := by
  rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
  norm_num [rep1,rep2,wt,cut]
  field_simp
  ring

lemma rep3 : rep 3 = 0 := by
  unfold rep
  rw [coe_mul_zeta_apply, show Nat.divisors 3 = {1,3} by decide]
  norm_num [chi_val]

lemma model3 {b y : ℝ} (hy : 0 < y) :
    y * (∑ i ∈ Icc 1 3, rep i * wt b y i) = y*1.5 - 2 + b*(2-3/y) := by
  rw [show Icc 1 3 = ({1,2,3} : Finset ℕ) by decide]
  norm_num [rep1,rep2,rep3,wt,cut]
  field_simp
  ring

lemma rep4 : rep 4 = 1 := by
  unfold rep
  rw [coe_mul_zeta_apply, show Nat.divisors 4 = {1,2,4} by decide]
  norm_num [chi_val]

lemma model4 {b y : ℝ} (hy : 0 < y) :
    y * (∑ i ∈ Icc 1 4, rep i * wt b y i) = y*1.75 - 3 + b*(3-7/y) := by
  rw [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
  norm_num [rep1,rep2,rep3,rep4,wt,cut]
  field_simp
  ring

lemma rep5 : rep 5 = 2 := by
  unfold rep
  rw [coe_mul_zeta_apply, show Nat.divisors 5 = {1,5} by decide]
  norm_num [chi_val]

lemma model5 {b y : ℝ} (hy : 0 < y) :
    y * (∑ i ∈ Icc 1 5, rep i * wt b y i) = y*2.15 - 5 + b*(5-17/y) := by
  rw [show Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide]
  norm_num [rep1,rep2,rep3,rep4,rep5,wt,cut]
  field_simp
  ring

lemma rep6 : rep 6 = 0 := by
  unfold rep
  rw [coe_mul_zeta_apply, show Nat.divisors 6 = {1,2,3,6} by decide]
  norm_num [chi_val]

lemma model6 {b y : ℝ} (hy : 0 < y) :
    y * (∑ i ∈ Icc 1 6, rep i * wt b y i) = y*2.15 - 5 + b*(5-17/y) := by
  rw [show Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
  norm_num [rep1,rep2,rep3,rep4,rep5,rep6,wt,cut]
  field_simp
  ring

lemma rep7 : rep 7 = 0 := by
  unfold rep
  rw [coe_mul_zeta_apply, show Nat.divisors 7 = {1,7} by decide]
  norm_num [chi_val]

lemma model7 {b y : ℝ} (hy : 0 < y) :
    y * (∑ i ∈ Icc 1 7, rep i * wt b y i) = y*2.15 - 5 + b*(5-17/y) := by
  rw [show Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
  norm_num [rep1,rep2,rep3,rep4,rep5,rep6,rep7,wt,cut]
  field_simp
  ring

lemma rep8 : rep 8 = 1 := by
  unfold rep
  rw [coe_mul_zeta_apply, show Nat.divisors 8 = {1,2,4,8} by decide]
  norm_num [chi_val]

lemma model8 {b y : ℝ} (hy : 0 < y) :
    y * (∑ i ∈ Icc 1 8, rep i * wt b y i) = y*2.275 - 6 + b*(6-25/y) := by
  rw [show Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
  norm_num [rep1,rep2,rep3,rep4,rep5,rep6,rep7,rep8,wt,cut]
  field_simp
  ring

lemma band1 {b y r : ℝ} (hy : 1 ≤ y) (hu : y ≤ 1+1)
    (hr : 0.784 ≤ r) (hr' : r ≤ 0.787) (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) :
    |y*1 - 1 + b*(1-1/y) - r*y*log y| ≤ 0.2 := by
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 1) (show (1:ℝ) ≤ 1.5 by norm_num)
  norm_num at l h
  have hl : 0.40533 ≤ log 1.5 := by linarith [log_two_gt_d9]
  have hh : log 1.5 ≤ 0.40556 := by linarith [log_two_lt_d9]
  exact envelope (by norm_num) hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy hu hr hr' hb hb' (by norm_num [low]) (by norm_num [low])
    (by norm_num [high]) (by norm_num [high])

lemma band2 {b y r : ℝ} (hy : 2 ≤ y) (hu : y ≤ 2+1)
    (hr : 0.784 ≤ r) (hr' : r ≤ 0.787) (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) :
    |y*1.5 - 2 + b*(2-3/y) - r*y*log y| ≤ 0.39 := by
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2.5 by norm_num)
  norm_num at l h
  have hl : 0.91628 ≤ log 2.5 := by linarith [log_two_gt_d9]
  have hh : log 2.5 ≤ 0.9163 := by linarith [log_two_lt_d9]
  exact envelope (by norm_num) hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy hu hr hr' hb hb' (by norm_num [low]) (by norm_num [low])
    (by norm_num [high]) (by norm_num [high])

lemma band3 {b y r : ℝ} (hy : 3 ≤ y) (hu : y ≤ 3+1)
    (hr : 0.784 ≤ r) (hr' : r ≤ 0.787) (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) :
    |y*1.5 - 2 + b*(2-3/y) - r*y*log y| ≤ 0.39 := by
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 3.5 by norm_num)
  norm_num at l h
  have hl : 1.25212 ≤ log 3.5 := by linarith [log_two_gt_d9]
  have hh : log 3.5 ≤ 1.25322 := by linarith [log_two_lt_d9]
  exact envelope (by norm_num) hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy hu hr hr' hb hb' (by norm_num [low]) (by norm_num [low])
    (by norm_num [high]) (by norm_num [high])

lemma band4 {b y r : ℝ} (hy : 4 ≤ y) (hu : y ≤ 4+1)
    (hr : 0.784 ≤ r) (hr' : r ≤ 0.787) (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) :
    |y*1.75 - 3 + b*(3-7/y) - r*y*log y| ≤ 0.39 := by
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 4) (show (4:ℝ) ≤ 4.5 by norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at l h
  norm_num at l h
  have hl : 1.50407 ≤ log 4.5 := by linarith [log_two_gt_d9]
  have hh : log 4.5 ≤ 1.50408 := by linarith [log_two_lt_d9]
  exact envelope (by norm_num) hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy hu hr hr' hb hb' (by norm_num [low]) (by norm_num [low])
    (by norm_num [high]) (by norm_num [high])

lemma band5 {b y r : ℝ} (hy : 5 ≤ y) (hu : y ≤ 5+1)
    (hr : 0.784 ≤ r) (hr' : r ≤ 0.787) (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) :
    |y*2.15 - 5 + b*(5-17/y) - r*y*log y| ≤ 0.39 := by
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 4) (show (4:ℝ) ≤ 5.5 by norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at l h
  norm_num at l h
  have hl : 1.7047 ≤ log 5.5 := by linarith [log_two_gt_d9]
  have hh : log 5.5 ≤ 1.70478 := by linarith [log_two_lt_d9]
  exact envelope (by norm_num) hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy hu hr hr' hb hb' (by norm_num [low]) (by norm_num [low])
    (by norm_num [high]) (by norm_num [high])

lemma band6 {b y r : ℝ} (hy : 6 ≤ y) (hu : y ≤ 6+1)
    (hr : 0.784 ≤ r) (hr' : r ≤ 0.787) (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) :
    |y*2.15 - 5 + b*(5-17/y) - r*y*log y| ≤ 0.39 := by
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 4) (show (4:ℝ) ≤ 6.5 by norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at l h
  norm_num at l h
  have hl : 1.87148 ≤ log 6.5 := by linarith [log_two_gt_d9]
  have hh : log 6.5 ≤ 1.87203 := by linarith [log_two_lt_d9]
  exact envelope (by norm_num) hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy hu hr hr' hb hb' (by norm_num [low]) (by norm_num [low])
    (by norm_num [high]) (by norm_num [high])

lemma band7 {b y r : ℝ} (hy : 7 ≤ y) (hu : y ≤ 7+1)
    (hr : 0.784 ≤ r) (hr' : r ≤ 0.787) (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) :
    |y*2.15 - 5 + b*(5-17/y) - r*y*log y| ≤ 0.39 := by
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 4) (show (4:ℝ) ≤ 7.5 by norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at l h
  norm_num at l h
  have hl : 2.01378 ≤ log 7.5 := by linarith [log_two_gt_d9]
  have hh : log 7.5 ≤ 2.01571 := by linarith [log_two_lt_d9]
  exact envelope (by norm_num) hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy hu hr hr' hb hb' (by norm_num [low]) (by norm_num [low])
    (by norm_num [high]) (by norm_num [high])

lemma band8 {b y r : ℝ} (hy : 8 ≤ y) (hu : y ≤ 8+1)
    (hr : 0.784 ≤ r) (hr' : r ≤ 0.787) (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) :
    |y*2.275 - 6 + b*(6-25/y) - r*y*log y| ≤ 0.39 := by
  obtain ⟨l,h⟩ := log_gap (by norm_num : (0:ℝ) < 8) (show (8:ℝ) ≤ 8.5 by norm_num)
  rw [show (8:ℝ) = 2^3 by norm_num,log_pow] at l h
  norm_num at l h
  have hl : 2.14006 ≤ log 8.5 := by linarith [log_two_gt_d9]
  have hh : log 8.5 ≤ 2.14007 := by linarith [log_two_lt_d9]
  exact envelope (by norm_num) hl hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy hu hr hr' hb hb' (by norm_num [low]) (by norm_num [low])
    (by norm_num [high]) (by norm_num [high])

-- Sum the pointwise errors against the coefficient majorant.
def fee (y : ℝ) :=
  0.2 + (if 2 ≤ y then 0.19 else 0) +
    (if 9 ≤ y then 0.32 + 0.45 * (log y - log 9) else 0)

lemma err_fee {L : ℕ} {g b y : ℝ} (hg : Good g (L+1))
    (hb : 0.32 ≤ b) (hb' : b ≤ 0.375) (hc : shift L = 1-b/2-g)
    (hy : 1 ≤ y) (hL : ⌊y⌋₊ ≤ L) :
    |y*(kernel b y - R L 0 * log y)| ≤ fee y := by
  have hp : 0 < y := by linarith
  have hr : 0.784 ≤ R L 0 := by
    have e := (link L 0 (by omega)).1
    norm_num [oddAt] at e
    linarith [(box3 L).2.1]
  have hr' : R L 0 ≤ 0.787 := by
    have e := (link L 0 (by omega)).1
    norm_num [oddAt] at e
    linarith [(box3 L).1]
  unfold fee
  by_cases he : 9 ≤ y
  · rw [ite_eq_left he, ite_eq_left (show 2 ≤ y by linarith)]
    linarith [big_err hg hb (by linarith) hc he hL]
  rw [ite_eq_right he, add_zero, ← kernel_rep, mul_sub, mul_left_comm y (R L 0), ← mul_assoc (R L 0)]
  have hn : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa)
  have h9 : ⌊y⌋₊ < 9 := Nat.floor_lt hp.le |>.mpr (by simpa using lt_of_not_ge he)
  have hy' := Nat.floor_le hp.le
  have hu := (Nat.lt_floor_add_one y).le
  by_cases h2 : 2 ≤ y
  · rw [ite_eq_left h2,show (0.2:ℝ)+0.19 = 0.39 by norm_num]
    have h : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa)
    generalize ⌊y⌋₊ = n at *
    interval_cases n <;> push_cast at hy' hu
    · rw [model2 hp]
      exact band2 hy' hu hr hr' hb hb'
    · rw [model3 hp]
      exact band3 hy' hu hr hr' hb hb'
    · rw [model4 hp]
      exact band4 hy' hu hr hr' hb hb'
    · rw [model5 hp]
      exact band5 hy' hu hr hr' hb hb'
    · rw [model6 hp]
      exact band6 hy' hu hr hr' hb hb'
    · rw [model7 hp]
      exact band7 hy' hu hr hr' hb hb'
    · rw [model8 hp]
      exact band8 hy' hu hr hr' hb hb'
  · rw [ite_eq_right h2, add_zero, (Nat.floor_eq_iff hp.le).mpr
      (show ((1:ℕ):ℝ) ≤ y ∧ y < ((1:ℕ):ℝ)+1 by push_cast; constructor <;> linarith),
      model1 hp]
    exact band1 hy (by linarith) hr hr' hb hb'

lemma log_growth {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    x*(log y - log x) ≤ y-x := by
  have e := log_le_sub_one_of_pos (div_pos (hx.trans_le hy) hx)
  rw [log_div (hx.trans_le hy).ne' hx.ne'] at e
  refine (mul_le_mul_of_nonneg_left e hx.le).trans_eq ?_
  field_simp

def cost (N : ℕ) (y : ℝ) := ∑ i ∈ Icc 1 N, |coef i| * (log y - log i)

lemma cost_incr {N : ℕ} (hn : 1 ≤ N) {y : ℝ} (hy : (N:ℝ) ≤ y) :
    cost N y ≤ cost N N + (y-N) := by
  have hp : 0 < (N:ℝ) := by positivity
  have he := (mul_le_mul_of_nonneg_right (mass N)
    (sub_nonneg.mpr (Real.log_le_log hp hy))).trans (log_growth hp hy)
  refine le_trans (le_of_eq ?_) (add_le_add_right he (cost N N))
  unfold cost
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma cost_self (N : ℕ) : cost N N ≤ N := by
  induction N with
  | zero => simp [cost]
  | succ n ih =>
    have he : cost (n+1) (n+1) = cost n (n+1) := by
      unfold cost
      rw [sum_Icc_succ_top (by omega)]
      simp
    push_cast
    rw [he]
    by_cases h : n = 0
    · subst n; simp [cost]
    have hx := cost_incr (show 1 ≤ n by omega) (show (n:ℝ) ≤ n+1 by linarith)
    linarith

lemma cost_bound {y : ℝ} (hy : 0 ≤ y) : cost ⌊y⌋₊ y ≤ y := by
  by_cases h : ⌊y⌋₊ = 0
  · simpa [h,cost]
  exact (cost_incr (by omega) (Nat.floor_le hy)).trans (by linarith [cost_self ⌊y⌋₊])

lemma window_sum {y z : ℝ} (hy : 0 < y) (hz : 1 ≤ z) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 ⌊y⌋₊, (if z ≤ y/i then f i else 0) = ∑ i ∈ Icc 1 ⌊y/z⌋₊, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_Icc]
  have hp : 0 < z := by linarith
  have he : ⌊y/z⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono (div_le_self hy.le hz)
  by_cases hi : 1 ≤ i
  · have hi' : 0 < (i:ℝ) := by positivity
    rw [show z ≤ y/i ↔ i ≤ ⌊y/z⌋₊ by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hi',le_div_iff₀ hp,mul_comm z]]
    omega
  · simp [hi]

lemma fee_sum {y : ℝ} (hy : 0 < y) :
    ∑ i ∈ Icc 1 ⌊y⌋₊, |coef i| * fee (y/i) ≤ 0.39*y := by
  have aux (i : ℕ) (hi : i ∈ Icc 1 ⌊y⌋₊) :
      |coef i| * fee (y/i) = 0.2 * |coef i| +
        (if 2 ≤ y/i then 0.19 * |coef i| else 0) +
        (if 9 ≤ y/i then 0.32 * |coef i| + 0.45*(|coef i| * (log (y/9)-log i)) else 0) := by
    have hi' : 0 < (i:ℝ) := by have := (mem_Icc.mp hi).1; positivity
    unfold fee
    rw [log_div hy.ne' hi'.ne',log_div hy.ne' (by norm_num)]
    split_ifs <;> ring
  rw [sum_congr rfl aux, sum_add_distrib, sum_add_distrib,
    window_sum hy (by norm_num : (1:ℝ) ≤ 2) (fun i => 0.19* |coef i|),
    window_sum hy (by norm_num : (1:ℝ) ≤ 9)
      (fun i => 0.32 * |coef i| + 0.45*(|coef i| * (log (y/9)-log i))),
    sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  have m (t : ℝ) (ht : 0 ≤ t) := (mass ⌊t⌋₊).trans (Nat.floor_le ht)
  have h := cost_bound (by positivity : 0 ≤ y/9)
  unfold cost at h
  linarith [m y hy.le, m (y/2) (by positivity),m (y/9) (by positivity)]

def mainSum (y : ℝ) :=
  ∑ i ∈ Icc 1 ⌊y⌋₊, coef i * ((log y - log i)/i)

lemma main_bound {y : ℝ} (hy : 5 ≤ y) : 0.55 ≤ mainSum y := by
  have hp : 0 < y := by linarith
  let L := ⌊y⌋₊
  obtain ⟨g,hg1,hg2,hg⟩ := gamma_exists (L+1)
  obtain ⟨hr,hr',h1,h2⟩ := box1 L
  let b := 2*(1-g-shift L)
  have hb : 0.32 ≤ b := by unfold b; linarith
  have hb' : b ≤ 0.375 := by unfold b; linarith
  have hc : shift L = 1-b/2-g := by unfold b; ring
  have hl : 1 ≤ L := Nat.le_floor (by push_cast; linarith)
  have hm := residual (N := L) (by linarith : 0.30 ≤ b) (by linarith) hy (Nat.floor_le hp.le) hl
  dsimp only [L] at hm
  rw [coef_conv] at hm
  have aux (i : ℕ) (hi : i ∈ Icc 1 ⌊y⌋₊) :
      coef i * (kernel b (y/i)/i) ≤
      R L 0 * (coef i * ((log y - log i)/i)) + |coef i| * fee (y/i)/y := by
    obtain ⟨ha,hd⟩ := mem_Icc.mp hi
    have hi' : 0 < (i:ℝ) := by positivity
    have ht : 1 ≤ y/i := (one_le_div hi').mpr ((Nat.le_floor_iff hp.le).mp hd)
    have hu : ⌊y/i⌋₊ ≤ L := by rw [Nat.floor_div_natCast]; exact Nat.div_le_self _ _
    have he := err_fee hg hb hb' hc ht hu
    rw [log_div hp.ne' hi'.ne'] at he
    have hv := mul_le_mul_of_nonneg_left he (abs_nonneg (coef i))
    rw [← abs_mul] at hv
    rw [← sub_le_iff_le_add', le_div_iff₀ hp]
    apply le_trans _ ((le_abs_self _).trans hv)
    exact le_of_eq (by field_simp)
  have h := hm.trans (sum_le_sum aux)
  rw [sum_add_distrib, ← mul_sum, ← sum_div] at h
  have hf := (div_le_iff₀ hp).mpr (fee_sum hp)
  change 0.845 ≤ R L 0 * mainSum y + _ at h
  by_contra! hh
  nlinarith [mul_le_mul_of_nonneg_left hh.le (by linarith : 0 ≤ R L 0)]

-- Transfer the main estimate back to the original half-open interval.
def weight (y : ℝ) (i : ℕ) := (moebius i : ℝ) * (log y - log i)

lemma estimate_term (X : ℕ) {y : ℝ} (hy : 0 < y)
    {i : ℕ} (hi : i ∈ Icc 1 ⌊y⌋₊) :
    X * (coef i * ((log y-log i)/i)) - |coef i| * (log y-log i) ≤
      ∑ n ∈ Ico X (2*X), weight y i * hit i n := by
  obtain ⟨ha,hd⟩ := mem_Icc.mp hi
  have hp : 0 < (i:ℝ) := by positivity
  have hl := sub_nonneg.mpr (Real.log_le_log hp ((Nat.le_floor_iff hy.le).mp hd))
  have e := mul_le_mul_of_nonneg_left (count_err ha X) (abs_nonneg (weight y i))
  rw [← abs_mul] at e
  have he := (abs_le.mp e).1
  have hr : 0 ≤ roots i := by unfold roots; positivity
  rw [← mul_sum, show coef i = (moebius i : ℝ) * roots i by rfl,
    abs_mul, abs_of_nonneg hr]
  unfold weight at *
  rw [abs_mul, abs_of_nonneg hl] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith

lemma total (X : ℕ) {y : ℝ} (hy : 5 ≤ y) (he : y^3 = X) :
    (1/2:ℝ)*X ≤ ∑ n ∈ Ico X (2*X), ∑ i ∈ Icc 1 ⌊y⌋₊, weight y i * hit i n := by
  have hp : 0 < y := by linarith
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum (fun i hi => estimate_term X hp hi))
  rw [sum_sub_distrib, ← mul_sum]
  change _ ≤ (X:ℝ)*mainSum y - cost ⌊y⌋₊ y
  have hx : 25*y ≤ (X:ℝ) := by
    rw [← he, pow_succ]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp.le
  have hm := mul_le_mul_of_nonneg_left (main_bound hy) (Nat.cast_nonneg (α := ℝ) X)
  linarith [cost_bound hp.le]

lemma swap_inner {X : ℕ} {y : ℝ} (hy : 0 < y) (he : y^3 = X) (n : ℕ) :
    ∑ i ∈ (n^2+1).divisors.filter (fun i => i^3 ≤ X), weight y i =
    ∑ i ∈ Icc 1 ⌊y⌋₊, weight y i * hit i n := by
  have e : (n^2+1).divisors.filter (fun i => i^3 ≤ X) =
      (Icc 1 ⌊y⌋₊).filter (fun i => i ∣ n^2+1) := by
    ext i
    simp only [mem_filter, Nat.mem_divisors, mem_Icc, Nat.le_floor_iff hy.le]
    have h : i^3 ≤ X ↔ (i:ℝ) ≤ y := by
      rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hy.le (by decide : (3:ℕ) ≠ 0), he]
      exact_mod_cast Iff.rfl
    rw [h]
    constructor
    · rintro ⟨⟨hd,_⟩,hl⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hl⟩,hd⟩
    · rintro ⟨⟨_,hl⟩,hd⟩
      exact ⟨⟨hd,by omega⟩,hl⟩
  rw [e, sum_filter]
  apply sum_congr rfl
  intro i _
  unfold hit
  split <;> simp

end
end QRF

theorem Conjectures.QuadraticPrimes.LiLiuRampFloor : (by
  classical
  exact ∀ X : ℕ, 128 ≤ X →
    let W : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) *
      (Real.log X / 3 - Real.log d)
    let H := fun n : ℕ => ∑ d ∈ n.divisors.filter (fun d => d ^ 3 ≤ X), W d
    (1 / 2 : ℝ) * X ≤ ∑ n ∈ Finset.Ico X (2 * X), H (n ^ 2 + 1)) := by
  intro X hX
  let y := Real.exp (Real.log X / 3)
  have hp : 0 < y := Real.exp_pos _
  have hl : Real.log y = Real.log X / 3 := Real.log_exp _
  have he : y^3 = X := by
    unfold y
    rw [← Real.exp_nat_mul, show (↑(3:ℕ):ℝ) * (Real.log X / 3) = Real.log X by push_cast; ring]
    exact Real.exp_log (by positivity)
  have hy : 5 ≤ y := by
    rw [← pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 5) hp.le (by decide : (3:ℕ) ≠ 0), he]
    exact_mod_cast (show 5^3 ≤ X by omega)
  refine (QRF.total X hy he).trans_eq ?_
  apply Finset.sum_congr rfl
  intro n _
  rw [← QRF.swap_inner hp he]
  simp only [QRF.weight, hl]
