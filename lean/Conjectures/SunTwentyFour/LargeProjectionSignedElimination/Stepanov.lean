import Mathlib

/-!
# Stepanov bound for the quartic congruence a^4 + (t * (a + 6 * t))^2 = N mod p

An elementary polynomial-method proof of |rho(p, N) - p| <= 1000 * sqrt(p)
for every prime p coprime to 6 * 577 * N.
-/

noncomputable section

open Finset Polynomial

namespace SunLargeProj

def F0Nat (a t : ℕ) : ℕ := a ^ 4 + (t * (a + 6 * t)) ^ 2

def rhoCount (d N : ℕ) : ℕ :=
  ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0Nat z.1 z.2 % d = N % d)).card

/-- The dehomogenized quartic polynomial 36 * X^4 + 12 * X^3 + X^2 + 1 over ZMod p. -/
def fPoly (p : ℕ) : Polynomial (ZMod p) :=
  C 36 * X ^ 4 + C 12 * X ^ 3 + X ^ 2 + 1

lemma eval_fPoly (p : ℕ) (u : ZMod p) :
    (fPoly p).eval u = 1 + (u * (1 + 6 * u)) ^ 2 := by
  simp only [fPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  ring

lemma derivative_fPoly (p : ℕ) :
    derivative (fPoly p) = C 144 * X ^ 3 + C 36 * X ^ 2 + C 2 * X := by
  simp only [fPoly, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_one, add_zero, Nat.cast_ofNat]
  rw [show (4 - 1 : ℕ) = 3 by rfl, show (3 - 1 : ℕ) = 2 by rfl,
    show (2 - 1 : ℕ) = 1 by rfl, pow_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  norm_num

lemma bezout_fPoly (p : ℕ) :
    (C 288 * X ^ 2 + C 48 * X + C 1154) * fPoly p +
      (C (-72 : ZMod p) * X ^ 3 + C (-18 : ZMod p) * X ^ 2 + C (-289 : ZMod p) * X +
        C (-24 : ZMod p)) * derivative (fPoly p) = C 1154 := by
  rw [derivative_fPoly]
  unfold fPoly
  simp only [map_neg, map_ofNat]
  ring

lemma natDegree_fPoly {p : ℕ} [Fact p.Prime] (hc : Nat.Coprime p (6 * 577)) :
    (fPoly p).natDegree = 4 := by
  have h36 : (36 : ZMod p) ≠ 0 := by
    change ((36 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have h6 : p ∣ 6 * 6 := by simpa using hdvd
    have hp6 : p ∣ 6 := ((Fact.out : p.Prime).dvd_mul.mp h6).elim id id
    exact (Fact.out : p.Prime).not_dvd_one
      (hc.symm ▸ Nat.dvd_gcd (hp6.trans (dvd_mul_right 6 577)) (dvd_refl p))
  have hlt : (C 12 * X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod p)).natDegree < 4 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    refine max_lt (lt_of_le_of_lt (natDegree_add_le _ _) ?_) (by rw [natDegree_one]; omega)
    refine max_lt ?_ ((natDegree_X_pow_le 2).trans_lt (by omega))
    exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_X_pow_le 3).trans_lt (by omega))
  have h4 : (C 36 * X ^ 4 : Polynomial (ZMod p)).natDegree = 4 := by
    rw [natDegree_C_mul h36, natDegree_X_pow]
  have hlt' : (C 12 * X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod p)).natDegree <
      (C 36 * X ^ 4 : Polynomial (ZMod p)).natDegree := by
    rw [h4]; exact hlt
  have heq : fPoly p = C 36 * X ^ 4 + (C 12 * X ^ 3 + X ^ 2 + 1) := by
    unfold fPoly; ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt hlt', h4]

lemma natDegree_derivative_fPoly_le (p : ℕ) :
    (derivative (fPoly p)).natDegree ≤ 3 := by
  rw [derivative_fPoly]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 3)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 2).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))

lemma fPoly_ne_zero {p : ℕ} [Fact p.Prime] (hc : Nat.Coprime p (6 * 577)) :
    fPoly p ≠ 0 := by
  intro h
  have hd := natDegree_fPoly hc
  rw [h, natDegree_zero] at hd
  omega

lemma not_dvd_derivative_fPoly {p : ℕ} [Fact p.Prime] (hc : Nat.Coprime p (6 * 577))
    {q : Polynomial (ZMod p)} (hq : Irreducible q) (hf : q ∣ fPoly p) :
    ¬ q ∣ derivative (fPoly p) := by
  intro hfd
  have h1154 : (1154 : ZMod p) ≠ 0 := by
    change ((1154 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have h2 : 1154 = 2 * 577 := by norm_num
    rw [h2] at hdvd
    have hmul : p ∣ 6 * 577 := by
      rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h2' | h577'
      · exact (h2'.trans (by decide : 2 ∣ 6)).trans (dvd_mul_right 6 577)
      · exact h577'.trans (dvd_mul_left 577 6)
    exact (Fact.out : p.Prime).not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl p) hmul)
  have hcdvd : q ∣ C (1154 : ZMod p) := by
    rw [← bezout_fPoly p]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hfd _)
  have hu : IsUnit (C (1154 : ZMod p)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr h1154)
  exact hq.not_isUnit (isUnit_of_dvd_unit hcdvd hu)

/-- Elementary upper bound rho(p, N) <= 4 * p for any prime p. -/
lemma rhoCount_le_four_mul {p : ℕ} (hp : p.Prime) (N : ℕ) :
    rhoCount p N ≤ 4 * p := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold rhoCount
  suffices ((range p ×ˢ range p).filter (fun z => F0Nat z.1 z.2 % p = N % p)).card ≤
      4 * (range p).card by simpa using this
  refine card_le_mul_card_image_of_maps_to (f := Prod.snd)
    (fun z hz => (mem_product.mp (mem_filter.mp hz).1).2) _ ?_
  intro t _
  let B : Polynomial (ZMod p) :=
    (C (t : ZMod p) * (X + C (6 * (t : ZMod p)))) ^ 2 + C (-(N : ZMod p))
  let Q : Polynomial (ZMod p) := X ^ 4 + B
  have hB : B.natDegree < 4 := by
    unfold B
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    rw [natDegree_C]
    refine max_lt ?_ (by omega)
    refine (natDegree_pow_le).trans_lt ?_
    have hdeg := natDegree_C_mul_le (t : ZMod p) (X + C (6 * (t : ZMod p)))
    have hdeg2 : (X + C (6 * (t : ZMod p))).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le (by rw [natDegree_C]; omega))
    omega
  have hd : Q.natDegree = 4 := by
    have h4 : (X ^ 4 : Polynomial (ZMod p)).natDegree = 4 := natDegree_X_pow 4
    have hB' : B.natDegree < (X ^ 4 : Polynomial (ZMod p)).natDegree := by rw [h4]; exact hB
    exact (natDegree_add_eq_left_of_natDegree_lt hB').trans h4
  have hn : Q ≠ 0 := by intro h; simp [h] at hd
  refine le_trans (b := Q.roots.toFinset.card) ?_
    (Q.roots.toFinset_card_le.trans ((card_roots' Q).trans hd.le))
  refine card_le_card_of_injOn (fun z => (z.1 : ZMod p)) ?_ ?_
  · intro z hz
    obtain ⟨hz, hzt⟩ := mem_filter.mp hz
    obtain ⟨_, hmod⟩ := mem_filter.mp hz
    have hh : ((F0Nat z.1 z.2 : ℕ) : ZMod p) = (N : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rw [hzt] at hh
    unfold F0Nat at hh
    push_cast at hh
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hn, IsRoot]
    simp only [Q, B, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [← add_assoc, hh, add_neg_cancel]
  · intro z hz w hw he
    obtain ⟨hz, hzt⟩ := mem_filter.mp hz
    obtain ⟨hw, hwt⟩ := mem_filter.mp hw
    have h1 := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1
    have h2 := mem_range.mp (mem_product.mp (mem_filter.mp hw).1).1
    have hv := congrArg ZMod.val he
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    exact Prod.ext hv (hzt.trans hwt.symm)

/-! ### Part 1: Small-block polynomials and linear independence -/

lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (lcoeff R n) f s

def HasSmallBlocks (p D : ℕ) (B : Polynomial (ZMod p)) : Prop :=
  ∀ n : ℕ, B.coeff n ≠ 0 → n % p < D

lemma hasSmallBlocks_zero (p D : ℕ) : HasSmallBlocks p D 0 := by
  intro n h; simp at h

lemma hasSmallBlocks_add {p D : ℕ} {B₁ B₂ : Polynomial (ZMod p)}
    (h₁ : HasSmallBlocks p D B₁) (h₂ : HasSmallBlocks p D B₂) :
    HasSmallBlocks p D (B₁ + B₂) := by
  intro n hn
  rw [coeff_add] at hn
  by_cases hc : B₁.coeff n = 0
  · exact h₂ n (by simpa [hc] using hn)
  · exact h₁ n hc

lemma hasSmallBlocks_sub {p D : ℕ} {B₁ B₂ : Polynomial (ZMod p)}
    (h₁ : HasSmallBlocks p D B₁) (h₂ : HasSmallBlocks p D B₂) :
    HasSmallBlocks p D (B₁ - B₂) := by
  intro n hn
  rw [coeff_sub] at hn
  by_cases hc : B₁.coeff n = 0
  · exact h₂ n (by simpa [hc] using hn)
  · exact h₁ n hc

lemma hasSmallBlocks_mono {p D₁ D₂ : ℕ} (hle : D₁ ≤ D₂) {B : Polynomial (ZMod p)}
    (h : HasSmallBlocks p D₁ B) : HasSmallBlocks p D₂ B :=
  fun n hn => (h n hn).trans_le hle

lemma hasSmallBlocks_of_natDegree_lt {p D : ℕ} {P : Polynomial (ZMod p)}
    (hdeg : P.natDegree < D) (hDp : D ≤ p) : HasSmallBlocks p D P := by
  intro n hn
  have hle : n ≤ P.natDegree := le_natDegree_of_ne_zero hn
  have hlt : n < D := lt_of_le_of_lt hle hdeg
  rw [Nat.mod_eq_of_lt (hlt.trans_le hDp)]
  exact hlt

lemma hasSmallBlocks_mul {p D₁ D₂ : ℕ} (hsum : D₁ + D₂ ≤ p)
    {B₁ B₂ : Polynomial (ZMod p)}
    (h₁ : HasSmallBlocks p D₁ B₁) (h₂ : HasSmallBlocks p D₂ B₂) :
    HasSmallBlocks p (D₁ + D₂) (B₁ * B₂) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have ha := h₁ a (left_ne_zero_of_mul hne)
  have hb := h₂ b (right_ne_zero_of_mul hne)
  have hsum' : a + b = n := HasAntidiagonal.mem_antidiagonal.mp hab
  rw [← hsum']
  have hmod : (a + b) % p = a % p + b % p := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

lemma hasSmallBlocks_derivative {p D : ℕ} [Fact p.Prime] (_hD : D < p)
    {B : Polynomial (ZMod p)} (h : HasSmallBlocks p D B) :
    HasSmallBlocks p D (derivative B) := by
  intro n hn
  rw [coeff_derivative, ← Nat.cast_succ] at hn
  have hc1 : B.coeff (n + 1) ≠ 0 := left_ne_zero_of_mul hn
  have hc2 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := right_ne_zero_of_mul hn
  have hndvd : ¬ p ∣ (n + 1) := by
    rwa [← ZMod.natCast_eq_zero_iff]
  have hmod1 : (n + 1) % p < D := h (n + 1) hc1
  have hmod_ne : (n + 1) % p ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
  have hrel : (n + 1) % p = n % p + 1 := by
    have hlt : n % p < p := Nat.mod_lt n (Fact.out : p.Prime).pos
    by_cases htop : n % p + 1 = p
    · exfalso
      apply hmod_ne
      rw [Nat.add_mod, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt, htop, Nat.mod_self]
    · rw [Nat.add_mod, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt, Nat.mod_eq_of_lt (by omega)]
  omega

lemma hasSmallBlocks_sum_X_pow {p D L : ℕ} (hD : D ≤ p)
    (a : Fin L → Polynomial (ZMod p)) (ha : ∀ i, ∀ n, D ≤ n → (a i).coeff n = 0) :
    HasSmallBlocks p D (∑ i : Fin L, a i * X ^ (p * i.val)) := by
  intro n hn
  rw [coeff_finset_sum] at hn
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_mul_X_pow'] at hi
  split_ifs at hi with hle
  · have hlt : n - p * i.val < D := by
      by_contra hge
      push Not at hge
      exact hi (ha i _ hge)
    have heq : n = (n - p * i.val) + p * i.val := (Nat.sub_add_cancel hle).symm
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt.trans_le hD)]
    exact hlt
  · exact absurd rfl hi

/-- Extract the q-th block of length D starting at degree p * q. -/
def blockOf (p D q : ℕ) (B : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range D, C (B.coeff (p * q + r)) * X ^ r

lemma coeff_blockOf {p D q : ℕ} (B : Polynomial (ZMod p)) (r : ℕ) :
    (blockOf p D q B).coeff r = if r < D then B.coeff (p * q + r) else 0 := by
  unfold blockOf
  rw [coeff_finset_sum]
  simp only [coeff_C_mul_X_pow]
  by_cases hr : r < D
  · rw [if_pos hr, Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : r ≠ b := by
      have := Finset.mem_range.mp hb
      omega
    simp [hne]

lemma blockOf_add (p D q : ℕ) (B₁ B₂ : Polynomial (ZMod p)) :
    blockOf p D q (B₁ + B₂) = blockOf p D q B₁ + blockOf p D q B₂ := by
  ext r; simp only [coeff_blockOf, coeff_add]; split_ifs <;> simp

lemma blockOf_sub (p D q : ℕ) (B₁ B₂ : Polynomial (ZMod p)) :
    blockOf p D q (B₁ - B₂) = blockOf p D q B₁ - blockOf p D q B₂ := by
  ext r; simp only [coeff_blockOf, coeff_sub]; split_ifs <;> simp

lemma blockOf_zero (p D q : ℕ) : blockOf p D q 0 = 0 := by
  ext r; simp [coeff_blockOf]

lemma blockOf_of_natDegree_lt {p D : ℕ} {P : Polynomial (ZMod p)}
    (hdeg : P.natDegree < D) : blockOf p D 0 P = P := by
  ext r
  rw [coeff_blockOf, mul_zero, zero_add]
  split_ifs with hr
  · rfl
  · symm
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma natDegree_blockOf_lt {p D q : ℕ} (hD : 0 < D) (B : Polynomial (ZMod p)) :
    (blockOf p D q B).natDegree < D := by
  by_cases h0 : blockOf p D q B = 0
  · rw [h0, natDegree_zero]; exact hD
  · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro r hr
    rw [coeff_blockOf, if_neg (by omega)]

lemma blockOf_top_ne_zero {p D : ℕ} [Fact p.Prime]
    {B : Polynomial (ZMod p)} (hB : HasSmallBlocks p D B) (hne : B ≠ 0) :
    blockOf p D (B.natDegree / p) B ≠ 0 := by
  intro hz
  have hlc : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hmod : B.natDegree % p < D := hB B.natDegree hlc
  have hc := congrArg (fun P => P.coeff (B.natDegree % p)) hz
  rw [coeff_zero, coeff_blockOf, if_pos hmod, Nat.div_add_mod] at hc
  exact hlc hc

lemma coeff_eq_zero_of_div_gt {p : ℕ} [Fact p.Prime] {B : Polynomial (ZMod p)}
    (n : ℕ) (hn : p * (B.natDegree / p + 1) ≤ n) : B.coeff n = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have hdiv := Nat.div_add_mod B.natDegree p
  have hlt : B.natDegree % p < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
  nlinarith

lemma coeff_derivative_eq_zero_of_ge {p : ℕ} {B : Polynomial (ZMod p)} {M : ℕ}
    (hM : ∀ n, M ≤ n → B.coeff n = 0) (n : ℕ) (hn : M ≤ n) :
    (derivative B).coeff n = 0 := by
  rw [coeff_derivative, hM (n + 1) (by omega), zero_mul]

lemma blockOf_derivative {p D q : ℕ} [Fact p.Prime] (hDp : D < p)
    {B : Polynomial (ZMod p)} (hB : HasSmallBlocks p D B) :
    blockOf p D q (derivative B) = derivative (blockOf p D q B) := by
  ext r
  rw [coeff_blockOf, coeff_derivative, coeff_derivative, coeff_blockOf]
  by_cases hr : r < D
  · simp only [hr, ↓reduceIte]
    by_cases hr1 : r + 1 < D
    · simp only [hr1, ↓reduceIte]
      have hcast : ((p * q + r : ℕ) : ZMod p) + 1 = (r : ZMod p) + 1 := by
        push_cast
        simp [ZMod.natCast_self]
      rw [show p * q + r + 1 = p * q + (r + 1) by omega, hcast]
    · simp only [hr1, ↓reduceIte, zero_mul]
      have hzero : B.coeff (p * q + (r + 1)) = 0 := by
        by_contra hne
        have hlt := hB (p * q + (r + 1)) hne
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r + 1 < p)] at hlt
        omega
      rw [show p * q + r + 1 = p * q + (r + 1) by omega, hzero, zero_mul]
  · simp only [hr, ↓reduceIte, show ¬ r + 1 < D by omega, zero_mul]

lemma blockOf_mul_top {p D₁ D₂ q₁ q₂ : ℕ} [Fact p.Prime]
    (hsum : D₁ + D₂ ≤ p)
    {B₁ B₂ : Polynomial (ZMod p)}
    (hB₁ : HasSmallBlocks p D₁ B₁) (hB₂ : HasSmallBlocks p D₂ B₂)
    (hq₁ : ∀ n, p * (q₁ + 1) ≤ n → B₁.coeff n = 0)
    (hq₂ : ∀ n, p * (q₂ + 1) ≤ n → B₂.coeff n = 0) :
    blockOf p (D₁ + D₂) (q₁ + q₂) (B₁ * B₂) =
      blockOf p D₁ q₁ B₁ * blockOf p D₂ q₂ B₂ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  ext r
  rw [coeff_blockOf]
  by_cases hr : r < D₁ + D₂
  · simp only [hr, ↓reduceIte]
    rw [coeff_mul, coeff_mul]
    let S₁ := (HasAntidiagonal.antidiagonal (p * (q₁ + q₂) + r)).filter
      (fun x => x.1 / p = q₁ ∧ x.2 / p = q₂ ∧ x.1 % p < D₁ ∧ x.2 % p < D₂)
    let S₂ := (HasAntidiagonal.antidiagonal r).filter (fun y => y.1 < D₁ ∧ y.2 < D₂)
    have hL1 :
        ∑ x ∈ HasAntidiagonal.antidiagonal (p * (q₁ + q₂) + r), B₁.coeff x.1 * B₂.coeff x.2 =
        ∑ x ∈ S₁, B₁.coeff x.1 * B₂.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx hnot
      by_contra hne
      have hc1 : B₁.coeff x.1 ≠ 0 := left_ne_zero_of_mul hne
      have hc2 : B₂.coeff x.2 ≠ 0 := right_ne_zero_of_mul hne
      have hm1 : x.1 % p < D₁ := hB₁ x.1 hc1
      have hm2 : x.2 % p < D₂ := hB₂ x.2 hc2
      have hlt1 : x.1 < p * (q₁ + 1) := by
        by_contra hge; push Not at hge; exact hc1 (hq₁ x.1 hge)
      have hlt2 : x.2 < p * (q₂ + 1) := by
        by_contra hge; push Not at hge; exact hc2 (hq₂ x.2 hge)
      have hd1 : x.1 / p ≤ q₁ := by
        have := Nat.div_lt_of_lt_mul hlt1; omega
      have hd2 : x.2 / p ≤ q₂ := by
        have := Nat.div_lt_of_lt_mul hlt2; omega
      have hsumx : x.1 + x.2 = p * (q₁ + q₂) + r := HasAntidiagonal.mem_antidiagonal.mp hx
      have hdiv1 := Nat.div_add_mod x.1 p
      have hdiv2 := Nat.div_add_mod x.2 p
      have htot : p * (x.1 / p + x.2 / p) + (x.1 % p + x.2 % p) = p * (q₁ + q₂) + r := by
        linarith
      have heqdiv : x.1 / p + x.2 / p = q₁ + q₂ := by
        have h1 : x.1 % p + x.2 % p < p := by omega
        have h2 : r < p := by omega
        nlinarith
      have hq1e : x.1 / p = q₁ := by omega
      have hq2e : x.2 / p = q₂ := by omega
      exact hnot (Finset.mem_filter.mpr ⟨hx, hq1e, hq2e, hm1, hm2⟩)
    have hR1 :
        ∑ y ∈ HasAntidiagonal.antidiagonal r,
          (blockOf p D₁ q₁ B₁).coeff y.1 * (blockOf p D₂ q₂ B₂).coeff y.2 =
        ∑ y ∈ S₂, B₁.coeff (p * q₁ + y.1) * B₂.coeff (p * q₂ + y.2) := by
      have hsub :
          ∑ y ∈ HasAntidiagonal.antidiagonal r,
            (blockOf p D₁ q₁ B₁).coeff y.1 * (blockOf p D₂ q₂ B₂).coeff y.2 =
          ∑ y ∈ S₂, (blockOf p D₁ q₁ B₁).coeff y.1 * (blockOf p D₂ q₂ B₂).coeff y.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro y hy hnot
        rw [coeff_blockOf, coeff_blockOf]
        by_cases h1 : y.1 < D₁
        · by_cases h2 : y.2 < D₂
          · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hy, h1, h2⟩))
          · simp [h1, h2]
        · simp [h1]
      rw [hsub]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hy
      simp [coeff_blockOf, h1, h2]
    rw [hL1, hR1]
    refine Finset.sum_nbij'
      (fun x => (x.1 % p, x.2 % p))
      (fun y => (p * q₁ + y.1, p * q₂ + y.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxad, hd1, hd2, hm1, hm2⟩ := Finset.mem_filter.mp hx
      have hsumx : x.1 + x.2 = p * (q₁ + q₂) + r := HasAntidiagonal.mem_antidiagonal.mp hxad
      have hdiv1 := Nat.div_add_mod x.1 p
      have hdiv2 := Nat.div_add_mod x.2 p
      rw [hd1] at hdiv1; rw [hd2] at hdiv2
      refine Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (by linarith), hm1, hm2⟩
    · intro y hy
      obtain ⟨hyad, h1, h2⟩ := Finset.mem_filter.mp hy
      have hsumy : y.1 + y.2 = r := HasAntidiagonal.mem_antidiagonal.mp hyad
      refine Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (by linarith), ?_, ?_, ?_, ?_⟩
      · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : y.1 < p), add_zero]
      · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : y.2 < p), add_zero]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : y.1 < p)]; exact h1
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : y.2 < p)]; exact h2
    · intro x hx
      obtain ⟨_, hd1, hd2, _, _⟩ := Finset.mem_filter.mp hx
      exact Prod.ext (by rw [← hd1, Nat.div_add_mod]) (by rw [← hd2, Nat.div_add_mod])
    · intro y hy
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hy
      exact Prod.ext
        (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : y.1 < p)])
        (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : y.2 < p)])
    · intro x hx
      obtain ⟨_, hd1, hd2, _, _⟩ := Finset.mem_filter.mp hx
      congr 1
      · rw [← hd1, Nat.div_add_mod]
      · rw [← hd2, Nat.div_add_mod]
  · simp only [hr, ↓reduceIte]
    rw [coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_blockOf, coeff_blockOf]
    have hsumx : x.1 + x.2 = r := HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < D₁
    · simp only [h1, ↓reduceIte, show ¬ x.2 < D₂ by omega, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

lemma blockOf_mul_left_small {p D₁ D₂ q : ℕ} [Fact p.Prime]
    (hsum : D₁ + D₂ ≤ p) {P B : Polynomial (ZMod p)}
    (hP : P.natDegree < D₁) (hB : HasSmallBlocks p D₂ B)
    (hq : ∀ n, p * (q + 1) ≤ n → B.coeff n = 0) :
    blockOf p (D₁ + D₂) q (P * B) = P * blockOf p D₂ q B := by
  have h1 := blockOf_mul_top (p := p) (D₁ := D₁) (D₂ := D₂) (q₁ := 0) (q₂ := q)
    hsum (hasSmallBlocks_of_natDegree_lt hP (by omega)) hB
    (fun n hn => coeff_eq_zero_of_natDegree_lt (by omega)) hq
  rw [zero_add, blockOf_of_natDegree_lt hP] at h1
  exact h1

lemma exists_max_pow_dvd {p : ℕ} [Fact p.Prime] {q u : Polynomial (ZMod p)}
    (hq : Irreducible q) (hu : u ≠ 0) :
    ∃ e : ℕ, ∃ w : Polynomial (ZMod p), u = q ^ e * w ∧ ¬ q ∣ w := by
  have hqdeg : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : q.coeff 0 ≠ 0 := by
      intro hz; rw [hz, map_zero] at hqC; exact hq.ne_zero hqC
    exact hq.not_isUnit (hqC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  generalize hn : u.natDegree = n
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases hdvd : q ∣ u
    · obtain ⟨u', rfl⟩ := hdvd
      have hu' : u' ≠ 0 := right_ne_zero_of_mul hu
      have hlt : u'.natDegree < n := by
        rw [← hn, natDegree_mul hq.ne_zero hu']
        omega
      obtain ⟨e, w, hw, hnd⟩ := ih u'.natDegree hlt hu' rfl
      refine ⟨e + 1, w, ?_, hnd⟩
      rw [hw, pow_succ']; ring
    · exact ⟨0, u, by simp, hdvd⟩

lemma not_dvd_derivative_of_irreducible_small {p : ℕ} [Fact p.Prime]
    {q : Polynomial (ZMod p)} (hq : Irreducible q) (hdeg : q.natDegree < p) :
    ¬ q ∣ derivative q := by
  intro hdvd
  have hqpos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : q.coeff 0 ≠ 0 := by
      intro hz; rw [hz, map_zero] at hqC; exact hq.ne_zero hqC
    exact hq.not_isUnit (hqC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hne : derivative q ≠ 0 := by
    intro hz
    have hcoeff := congrArg (fun P => P.coeff (q.natDegree - 1)) hz
    have hcast_eq : ((q.natDegree - 1 : ℕ) : ZMod p) + 1 = (q.natDegree : ZMod p) := by
      have h := congrArg (Nat.cast (R := ZMod p)) (Nat.sub_add_cancel hqpos)
      simpa [Nat.cast_add] using h
    rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel hqpos, hcast_eq] at hcoeff
    have hlc : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hq.ne_zero
    have hcast : ((q.natDegree : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hqpos hdeg
    exact mul_ne_zero hlc hcast hcoeff
  have hle := natDegree_le_of_dvd hdvd hne
  have hlt := natDegree_derivative_lt (p := q) (by omega)
  omega

/-- Key Wronskian nonvanishing lemma on ordinary low-degree polynomials u, v. -/
lemma not_wronskian_zero {p D m : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hc : Nat.Coprime p (6 * 577))
    (hD : D ≤ (p - 1) / 4) (hm1 : (p - 1) / 4 ≤ m) (hm2 : m ≤ p - 1 - (p - 1) / 4)
    {u v : Polynomial (ZMod p)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hdu : u.natDegree < D) (hdv : v.natDegree < D) :
    fPoly p * (u * derivative v - v * derivative u) +
      C (m : ZMod p) * derivative (fPoly p) * u * v ≠ 0 := by
  have hfne : fPoly p ≠ 0 := fPoly_ne_zero hc
  have hfdeg : (fPoly p).natDegree = 4 := natDegree_fPoly hc
  have hnotu : ¬ IsUnit (fPoly p) := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hfne
  have hq_prime : Prime q := hq_irr.prime
  have hq_deg_le : q.natDegree ≤ 4 := (natDegree_le_of_dvd hq_dvd hfne).trans hfdeg.le
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : q.coeff 0 ≠ 0 := by
      intro hz; rw [hz, map_zero] at hqC; exact hq_irr.ne_zero hqC
    exact hq_irr.not_isUnit (hqC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hq_ndvd_fp : ¬ q ∣ derivative (fPoly p) := not_dvd_derivative_fPoly hc hq_irr hq_dvd
  have hq_ndvd_qp : ¬ q ∣ derivative q := not_dvd_derivative_of_irreducible_small hq_irr (by omega)
  obtain ⟨f₁, hf₁⟩ := hq_dvd
  have hq_ndvd_f₁ : ¬ q ∣ f₁ := by
    intro hq1
    apply hq_ndvd_fp
    rw [hf₁, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right hq1 _) (dvd_mul_right q _)
  have hm_ne : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hm_unit : IsUnit (C (m : ZMod p)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm_ne)
  generalize htot : u.natDegree + v.natDegree = N
  induction N using Nat.strong_induction_on generalizing u v with
  | ind N ih =>
    intro heq
    by_cases hboth : q ∣ u ∧ q ∣ v
    · obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := hboth
      have hu' : u' ≠ 0 := right_ne_zero_of_mul hu
      have hv' : v' ≠ 0 := right_ne_zero_of_mul hv
      have hstep :
          fPoly p * (q * u' * derivative (q * v') - q * v' * derivative (q * u')) +
            C (m : ZMod p) * derivative (fPoly p) * (q * u') * (q * v') =
          q ^ 2 * (fPoly p * (u' * derivative v' - v' * derivative u') +
            C (m : ZMod p) * derivative (fPoly p) * u' * v') := by
        rw [derivative_mul, derivative_mul]; ring
      rw [hstep] at heq
      have hzero' := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 2 hq_irr.ne_zero)
      have hdu' : u'.natDegree < (q * u').natDegree := by
        rw [natDegree_mul hq_irr.ne_zero hu']; omega
      have hdv' : v'.natDegree < (q * v').natDegree := by
        rw [natDegree_mul hq_irr.ne_zero hv']; omega
      exact ih (u'.natDegree + v'.natDegree) (by omega) hu' hv'
        (hdu'.trans hdu) (hdv'.trans hdv) rfl hzero'
    · have hq_dvd_prod : q ∣ C (m : ZMod p) * derivative (fPoly p) * u * v := by
        have h1 : C (m : ZMod p) * derivative (fPoly p) * u * v =
            -(fPoly p * (u * derivative v - v * derivative u)) :=
          eq_neg_of_add_eq_zero_right heq
        rw [h1, hf₁]
        exact ⟨-(f₁ * (u * derivative v - v * derivative u)), by ring⟩
      have hq_or : q ∣ u ∨ q ∣ v := by
        rcases hq_prime.dvd_mul.mp hq_dvd_prod with h1 | hv_dvd
        · rcases hq_prime.dvd_mul.mp h1 with h2 | hu_dvd
          · rcases hq_prime.dvd_mul.mp h2 with hm_dvd | hfp_dvd
            · exact False.elim (hq_irr.not_isUnit (isUnit_of_dvd_unit hm_dvd hm_unit))
            · exact False.elim (hq_ndvd_fp hfp_dvd)
          · exact Or.inl hu_dvd
        · exact Or.inr hv_dvd
      rcases hq_or with hqu | hqv
      · have hqnv : ¬ q ∣ v := fun h => hboth ⟨hqu, h⟩
        obtain ⟨e, w, rfl, hqnw⟩ := exists_max_pow_dvd hq_irr hu
        have he_pos : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          subst he0
          simp only [pow_zero, one_mul] at hqu
          exact hqnw hqu
        have hw_ne : w ≠ 0 := right_ne_zero_of_mul hu
        have he_lt : e < D := by
          have hmul : (q ^ e * w).natDegree = e * q.natDegree + w.natDegree := by
            rw [natDegree_mul (pow_ne_zero e hq_irr.ne_zero) hw_ne, natDegree_pow]
          have : e * 1 ≤ e * q.natDegree := Nat.mul_le_mul_left e hq_deg_pos
          omega
        have hident :
            fPoly p * (q ^ e * w * derivative v - v * derivative (q ^ e * w)) +
              C (m : ZMod p) * derivative (fPoly p) * (q ^ e * w) * v =
            q ^ e * (C ((m : ZMod p) - (e : ZMod p)) * f₁ * v * derivative q * w +
              q * (f₁ * w * derivative v - f₁ * v * derivative w +
                C (m : ZMod p) * derivative f₁ * w * v)) := by
          rw [hf₁, derivative_mul, derivative_mul, derivative_pow]
          have hpow : q ^ e = q * q ^ (e - 1) := by
            cases e with
            | zero => omega
            | succ e' => simp [pow_succ']
          have hce : (C (e : ZMod p) : Polynomial (ZMod p)) = (e : Polynomial (ZMod p)) := by simp
          rw [map_sub, hce]
          calc
            q * f₁ * (q ^ e * w * derivative v -
                v * (↑e * q ^ (e - 1) * derivative q * w + q ^ e * derivative w)) +
              C (m : ZMod p) * (derivative q * f₁ + q * derivative f₁) * (q ^ e * w) * v
              = q ^ e * (C (m : ZMod p) * f₁ * v * derivative q * w +
                  q * (f₁ * w * derivative v - f₁ * v * derivative w +
                    C (m : ZMod p) * derivative f₁ * w * v)) -
                (q * q ^ (e - 1)) * (↑e * f₁ * v * derivative q * w) := by ring
            _ = q ^ e * ((C (m : ZMod p) - ↑e) * f₁ * v * derivative q * w +
                  q * (f₁ * w * derivative v - f₁ * v * derivative w +
                    C (m : ZMod p) * derivative f₁ * w * v)) := by rw [← hpow]; ring
        rw [hident] at heq
        have hinner := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero e hq_irr.ne_zero)
        have hqdvd_c : q ∣ C ((m : ZMod p) - (e : ZMod p)) * f₁ * v * derivative q * w := by
          have hneg : C ((m : ZMod p) - (e : ZMod p)) * f₁ * v * derivative q * w =
              -(q * (f₁ * w * derivative v - f₁ * v * derivative w +
                C (m : ZMod p) * derivative f₁ * w * v)) :=
            eq_neg_of_add_eq_zero_left hinner
          rw [hneg]
          exact ⟨-(f₁ * w * derivative v - f₁ * v * derivative w +
            C (m : ZMod p) * derivative f₁ * w * v), by ring⟩
        have hqdvd_scalar : q ∣ C ((m : ZMod p) - (e : ZMod p)) := by
          rcases hq_prime.dvd_mul.mp hqdvd_c with h1 | h2
          · rcases hq_prime.dvd_mul.mp h1 with h3 | h4
            · rcases hq_prime.dvd_mul.mp h3 with h5 | h6
              · rcases hq_prime.dvd_mul.mp h5 with h7 | h8
                · exact h7
                · exact False.elim (hq_ndvd_f₁ h8)
              · exact False.elim (hqnv h6)
            · exact False.elim (hq_ndvd_qp h4)
          · exact False.elim (hqnw h2)
        have hme : (m : ZMod p) = (e : ZMod p) := by
          by_contra hne
          exact hq_irr.not_isUnit (isUnit_of_dvd_unit hqdvd_scalar
            (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))))
        have hval := congrArg ZMod.val hme
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : m < p), Nat.mod_eq_of_lt (by omega : e < p)] at hval
        omega
      · have hqnu : ¬ q ∣ u := fun h => hboth ⟨h, hqv⟩
        obtain ⟨e, w, rfl, hqnw⟩ := exists_max_pow_dvd hq_irr hv
        have he_pos : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          subst he0
          simp only [pow_zero, one_mul] at hqv
          exact hqnw hqv
        have hw_ne : w ≠ 0 := right_ne_zero_of_mul hv
        have he_lt : e < D := by
          have hmul : (q ^ e * w).natDegree = e * q.natDegree + w.natDegree := by
            rw [natDegree_mul (pow_ne_zero e hq_irr.ne_zero) hw_ne, natDegree_pow]
          have : e * 1 ≤ e * q.natDegree := Nat.mul_le_mul_left e hq_deg_pos
          omega
        have hident :
            fPoly p * (u * derivative (q ^ e * w) - q ^ e * w * derivative u) +
              C (m : ZMod p) * derivative (fPoly p) * u * (q ^ e * w) =
            q ^ e * (C ((m : ZMod p) + (e : ZMod p)) * f₁ * u * derivative q * w +
              q * (f₁ * u * derivative w - f₁ * w * derivative u +
                C (m : ZMod p) * derivative f₁ * u * w)) := by
          rw [hf₁, derivative_mul, derivative_mul, derivative_pow]
          have hpow : q ^ e = q * q ^ (e - 1) := by
            cases e with
            | zero => omega
            | succ e' => simp [pow_succ']
          have hce : (C (e : ZMod p) : Polynomial (ZMod p)) = (e : Polynomial (ZMod p)) := by simp
          rw [map_add, hce]
          calc
            q * f₁ * (u * (↑e * q ^ (e - 1) * derivative q * w + q ^ e * derivative w) -
                q ^ e * w * derivative u) +
              C (m : ZMod p) * (derivative q * f₁ + q * derivative f₁) * u * (q ^ e * w)
              = q ^ e * (C (m : ZMod p) * f₁ * u * derivative q * w +
                  q * (f₁ * u * derivative w - f₁ * w * derivative u +
                    C (m : ZMod p) * derivative f₁ * u * w)) +
                (q * q ^ (e - 1)) * (↑e * f₁ * u * derivative q * w) := by ring
            _ = q ^ e * ((C (m : ZMod p) + ↑e) * f₁ * u * derivative q * w +
                  q * (f₁ * u * derivative w - f₁ * w * derivative u +
                    C (m : ZMod p) * derivative f₁ * u * w)) := by rw [← hpow]; ring
        rw [hident] at heq
        have hinner := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero e hq_irr.ne_zero)
        have hqdvd_c : q ∣ C ((m : ZMod p) + (e : ZMod p)) * f₁ * u * derivative q * w := by
          have hneg : C ((m : ZMod p) + (e : ZMod p)) * f₁ * u * derivative q * w =
              -(q * (f₁ * u * derivative w - f₁ * w * derivative u +
                C (m : ZMod p) * derivative f₁ * u * w)) :=
            eq_neg_of_add_eq_zero_left hinner
          rw [hneg]
          exact ⟨-(f₁ * u * derivative w - f₁ * w * derivative u +
            C (m : ZMod p) * derivative f₁ * u * w), by ring⟩
        have hqdvd_scalar : q ∣ C ((m : ZMod p) + (e : ZMod p)) := by
          rcases hq_prime.dvd_mul.mp hqdvd_c with h1 | h2
          · rcases hq_prime.dvd_mul.mp h1 with h3 | h4
            · rcases hq_prime.dvd_mul.mp h3 with h5 | h6
              · rcases hq_prime.dvd_mul.mp h5 with h7 | h8
                · exact h7
                · exact False.elim (hq_ndvd_f₁ h8)
              · exact False.elim (hqnu h6)
            · exact False.elim (hq_ndvd_qp h4)
          · exact False.elim (hqnw h2)
        have hme : (m : ZMod p) + (e : ZMod p) = 0 := by
          by_contra hne
          exact hq_irr.not_isUnit (isUnit_of_dvd_unit hqdvd_scalar
            (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)))
        have hdvd_p : p ∣ m + e := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          exact hme
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd_p

/-- Top-block Wronskian nonvanishing for small-block polynomials. -/
lemma wronskian_blocks_ne_zero {p D m : ℕ} [Fact p.Prime]
    (hp11 : 11 ≤ p) (hc : Nat.Coprime p (6 * 577))
    (hD : D ≤ (p - 1) / 4) (hDpos : 0 < D)
    (hm1 : (p - 1) / 4 ≤ m) (hm2 : m ≤ p - 1 - (p - 1) / 4)
    {B₁ B₂ : Polynomial (ZMod p)}
    (hB₁ : HasSmallBlocks p D B₁) (hB₂ : HasSmallBlocks p D B₂)
    (hne₁ : B₁ ≠ 0) (hne₂ : B₂ ≠ 0) :
    fPoly p * (B₁ * derivative B₂ - B₂ * derivative B₁) +
      C (m : ZMod p) * derivative (fPoly p) * B₁ * B₂ ≠ 0 := by
  intro hz
  let q₁ := B₁.natDegree / p
  let q₂ := B₂.natDegree / p
  have h5 : 5 + (D + D) ≤ p := by omega
  have h4 : (fPoly p).natDegree < 5 := by rw [natDegree_fPoly hc]; omega
  have h4' : (C (m : ZMod p) * derivative (fPoly p)).natDegree < 5 := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    exact (natDegree_derivative_fPoly_le p).trans_lt (by omega)
  have hq1 : ∀ n, p * (q₁ + 1) ≤ n → B₁.coeff n = 0 := coeff_eq_zero_of_div_gt
  have hq2 : ∀ n, p * (q₂ + 1) ≤ n → B₂.coeff n = 0 := coeff_eq_zero_of_div_gt
  have hqd1 : ∀ n, p * (q₁ + 1) ≤ n → (derivative B₁).coeff n = 0 :=
    coeff_derivative_eq_zero_of_ge hq1
  have hqd2 : ∀ n, p * (q₂ + 1) ≤ n → (derivative B₂).coeff n = 0 :=
    coeff_derivative_eq_zero_of_ge hq2
  have hmul_zero (q₁' q₂' : ℕ) (A₁ A₂ : Polynomial (ZMod p))
      (hA₁ : ∀ n, p * (q₁' + 1) ≤ n → A₁.coeff n = 0)
      (hA₂ : ∀ n, p * (q₂' + 1) ≤ n → A₂.coeff n = 0)
      (hS₁ : HasSmallBlocks p D A₁) (hS₂ : HasSmallBlocks p D A₂) :
      ∀ n, p * (q₁' + q₂' + 1) ≤ n → (A₁ * A₂).coeff n = 0 := by
    intro n hn
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_contra hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    have hlt1 : x.1 < p * (q₁' + 1) := by by_contra h; push Not at h; exact h1 (hA₁ _ h)
    have hlt2 : x.2 < p * (q₂' + 1) := by by_contra h; push Not at h; exact h2 (hA₂ _ h)
    have hm1' := hS₁ x.1 h1
    have hm2' := hS₂ x.2 h2
    have hsumx : x.1 + x.2 = n := HasAntidiagonal.mem_antidiagonal.mp hx
    have hdiv1 := Nat.div_add_mod x.1 p
    have hdiv2 := Nat.div_add_mod x.2 p
    have hd1 : x.1 / p ≤ q₁' := by
      have := Nat.div_lt_of_lt_mul hlt1; omega
    have hd2 : x.2 / p ≤ q₂' := by
      have := Nat.div_lt_of_lt_mul hlt2; omega
    nlinarith
  have hdB₁ := hasSmallBlocks_derivative (by omega : D < p) hB₁
  have hdB₂ := hasSmallBlocks_derivative (by omega : D < p) hB₂
  have h12_s := hasSmallBlocks_mul (by omega : D + D ≤ p) hB₁ hdB₂
  have h21_s := hasSmallBlocks_mul (by omega : D + D ≤ p) hB₂ hdB₁
  have h11_s := hasSmallBlocks_mul (by omega : D + D ≤ p) hB₁ hB₂
  have hsub_s := hasSmallBlocks_sub h12_s h21_s
  have hsub_q : ∀ n, p * (q₁ + q₂ + 1) ≤ n → (B₁ * derivative B₂ - B₂ * derivative B₁).coeff n = 0 := by
    intro n hn
    rw [coeff_sub, hmul_zero q₁ q₂ B₁ (derivative B₂) hq1 hqd2 hB₁ hdB₂ n hn,
      hmul_zero q₂ q₁ B₂ (derivative B₁) hq2 hqd1 hB₂ hdB₁ n (by rwa [add_comm q₂ q₁]), sub_self]
  have hblk21 : blockOf p (D + D) (q₁ + q₂) (B₂ * derivative B₁) =
      blockOf p D q₂ B₂ * blockOf p D q₁ (derivative B₁) := by
    rw [add_comm q₁ q₂]
    exact blockOf_mul_top (by omega : D + D ≤ p) hB₂ hdB₁ hq2 hqd1
  have hblk := congrArg (blockOf p (5 + (D + D)) (q₁ + q₂)) hz
  rw [blockOf_zero, blockOf_add,
    blockOf_mul_left_small h5 h4 hsub_s hsub_q,
    show C (m : ZMod p) * derivative (fPoly p) * B₁ * B₂ =
      (C (m : ZMod p) * derivative (fPoly p)) * (B₁ * B₂) by ring,
    blockOf_mul_left_small h5 h4' h11_s (hmul_zero q₁ q₂ B₁ B₂ hq1 hq2 hB₁ hB₂),
    blockOf_sub,
    blockOf_mul_top (by omega : D + D ≤ p) hB₁ hdB₂ hq1 hqd2,
    hblk21,
    blockOf_mul_top (by omega : D + D ≤ p) hB₁ hB₂ hq1 hq2,
    blockOf_derivative (by omega : D < p) hB₁,
    blockOf_derivative (by omega : D < p) hB₂] at hblk
  rw [mul_comm (blockOf p D q₂ B₂) (derivative (blockOf p D q₁ B₁)), ← mul_assoc] at hblk
  have heq' :
      fPoly p * (blockOf p D q₁ B₁ * derivative (blockOf p D q₂ B₂) -
        blockOf p D q₂ B₂ * derivative (blockOf p D q₁ B₁)) +
        C (m : ZMod p) * derivative (fPoly p) * blockOf p D q₁ B₁ * blockOf p D q₂ B₂ = 0 := by
    simpa only [mul_comm (derivative (blockOf p D q₁ B₁)) (blockOf p D q₂ B₂), mul_assoc] using hblk
  exact not_wronskian_zero (by omega : 5 ≤ p) hc hD hm1 hm2
    (blockOf_top_ne_zero hB₁ hne₁) (blockOf_top_ne_zero hB₂ hne₂)
    (natDegree_blockOf_lt hDpos B₁) (natDegree_blockOf_lt hDpos B₂) heq'

def stepD : ℕ → ℕ → ℕ
  | 0, D => D
  | n + 1, D => stepD n (2 * D + 5)

lemma stepD_le_right (n D : ℕ) : D ≤ stepD n D := by
  induction n generalizing D with
  | zero => exact le_rfl
  | succ n ih => exact (by omega : D ≤ 2 * D + 5).trans (ih (2 * D + 5))

lemma fPoly_mul_deriv_pow {p : ℕ} (c : ZMod p) (e : ℕ) :
    fPoly p * derivative ((C c * fPoly p) ^ e) =
      C (e : ZMod p) * derivative (fPoly p) * (C c * fPoly p) ^ e := by
  cases e with
  | zero => simp
  | succ e' =>
    rw [derivative_pow, derivative_mul, derivative_C, zero_mul, zero_add]
    have h1 : (C ((e' + 1 : ℕ) : ZMod p) : Polynomial (ZMod p)) = ((e' + 1 : ℕ) : Polynomial (ZMod p)) := by simp
    rw [h1, pow_succ, Nat.add_sub_cancel]
    ring

/-- Linear independence of (C c * fPoly p)^(k * j) over small-block polynomials. -/
lemma lin_indep_fPoly_pow {p d k : ℕ} [Fact p.Prime]
    (hp11 : 11 ≤ p) (hc : Nat.Coprime p (6 * 577))
    (hd : d = 2 ∨ d = 4) (hdk : d * k = p - 1)
    (c : ZMod p) (hc0 : c ≠ 0) :
    ∀ (m : ℕ) (S : Finset (Fin d)) (D : ℕ),
      S.card = m → 0 < D → stepD (m - 2) D ≤ (p - 1) / 4 →
      ∀ B : Fin d → Polynomial (ZMod p),
        (∀ j ∈ S, HasSmallBlocks p D (B j)) →
        (∀ j ∈ S, B j ≠ 0) →
        (∑ j ∈ S, B j * (C c * fPoly p) ^ (k * j.val)) = 0 →
        S = ∅ := by
  intro m
  induction m with
  | zero =>
    intro S _ hcard _ _ _ _ _ _
    exact Finset.card_eq_zero.mp hcard
  | succ m ih =>
    intro S D hcard hDpos hstep B hB hne hsum
    rcases eq_or_ne m 0 with rfl | hm0
    · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.sum_singleton] at hsum
      have hcf : C c * fPoly p ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr hc0) (fPoly_ne_zero hc)
      exact False.elim (hne j₀ (mem_singleton_self j₀)
        ((mul_eq_zero.mp hsum).resolve_right (pow_ne_zero _ hcf)))
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₁, hj₁⟩ := hSne
      have hDle : D ≤ (p - 1) / 4 := (stepD_le_right (m + 1 - 2) D).trans hstep
      let Y : Fin d → Polynomial (ZMod p) := fun j => (C c * fPoly p) ^ (k * j.val)
      let W : Fin d → Polynomial (ZMod p) := fun j =>
        fPoly p * derivative (B j) + C ((k * j.val : ℕ) : ZMod p) * derivative (fPoly p) * B j
      have hderiv : ∑ j ∈ S, W j * Y j = 0 := by
        have h0 := congrArg (fun P => fPoly p * derivative P) hsum
        rw [derivative_zero, mul_zero, map_sum, Finset.mul_sum] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [derivative_mul]
        dsimp only [W, Y]
        calc
          (fPoly p * derivative (B j) +
              C ((k * j.val : ℕ) : ZMod p) * derivative (fPoly p) * B j) *
            (C c * fPoly p) ^ (k * j.val)
            = fPoly p * (derivative (B j) * (C c * fPoly p) ^ (k * j.val)) +
              B j * (C ((k * j.val : ℕ) : ZMod p) * derivative (fPoly p) *
                (C c * fPoly p) ^ (k * j.val)) := by ring
          _ = fPoly p * (derivative (B j) * (C c * fPoly p) ^ (k * j.val)) +
              B j * (fPoly p * derivative ((C c * fPoly p) ^ (k * j.val))) := by
                rw [fPoly_mul_deriv_pow]
          _ = fPoly p * (derivative (B j) * (C c * fPoly p) ^ (k * j.val) +
              B j * derivative ((C c * fPoly p) ^ (k * j.val))) := by ring
      let B' : Fin d → Polynomial (ZMod p) := fun j => B j₁ * W j - W j₁ * B j
      have hB'sum : ∑ j ∈ S.erase j₁, B' j * Y j = 0 := by
        have hall : ∑ j ∈ S, B' j * Y j = 0 := by
          have h1 : ∑ j ∈ S, B j₁ * (W j * Y j) = 0 := by
            rw [← Finset.mul_sum, hderiv, mul_zero]
          have h2 : ∑ j ∈ S, W j₁ * (B j * Y j) = 0 := by
            rw [← Finset.mul_sum, hsum, mul_zero]
          have hsub : ∑ j ∈ S, (B j₁ * (W j * Y j) - W j₁ * (B j * Y j)) = 0 := by
            rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
          rw [← hsub]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [B']; ring
        rw [← Finset.add_sum_erase _ _ hj₁] at hall
        have hself : B' j₁ = 0 := by dsimp only [B']; ring
        rw [hself, zero_mul, zero_add] at hall
        exact hall
      have hB'_eq (j : Fin d) :
          B' j = fPoly p * (B j₁ * derivative (B j) - B j * derivative (B j₁)) +
            C (((k * j.val : ℕ) : ZMod p) - ((k * j₁.val : ℕ) : ZMod p)) *
              derivative (fPoly p) * B j₁ * B j := by
        dsimp only [B', W]
        rw [map_sub]
        ring
      have hB'_sb (j : Fin d) (hj : j ∈ S.erase j₁) : HasSmallBlocks p (2 * D + 5) (B' j) := by
        have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
        rw [hB'_eq j]
        have h4f : (fPoly p).natDegree < 5 := by rw [natDegree_fPoly hc]; omega
        have h4d : (C (((k * j.val : ℕ) : ZMod p) - ((k * j₁.val : ℕ) : ZMod p)) *
            derivative (fPoly p)).natDegree < 5 := by
          refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
          exact (natDegree_derivative_fPoly_le p).trans_lt (by omega)
        have hdB1 := hasSmallBlocks_derivative (by omega : D < p) (hB j₁ hj₁)
        have hdBj := hasSmallBlocks_derivative (by omega : D < p) (hB j hjS)
        have hsub := hasSmallBlocks_sub
          (hasSmallBlocks_mul (by omega : D + D ≤ p) (hB j₁ hj₁) hdBj)
          (hasSmallBlocks_mul (by omega : D + D ≤ p) (hB j hjS) hdB1)
        have hmul1 := hasSmallBlocks_mul (by omega : 5 + (D + D) ≤ p)
          (hasSmallBlocks_of_natDegree_lt h4f (by omega)) hsub
        have hmul2 := hasSmallBlocks_mul (by omega : 5 + (D + D) ≤ p)
          (hasSmallBlocks_of_natDegree_lt h4d (by omega))
          (hasSmallBlocks_mul (by omega : D + D ≤ p) (hB j₁ hj₁) (hB j hjS))
        rw [show C (((k * j.val : ℕ) : ZMod p) - ((k * j₁.val : ℕ) : ZMod p)) *
            derivative (fPoly p) * B j₁ * B j =
            (C (((k * j.val : ℕ) : ZMod p) - ((k * j₁.val : ℕ) : ZMod p)) *
              derivative (fPoly p)) * (B j₁ * B j) by ring]
        exact hasSmallBlocks_mono (by omega) (hasSmallBlocks_add hmul1 hmul2)
      have hB'_ne (j : Fin d) (hj : j ∈ S.erase j₁) : B' j ≠ 0 := by
        obtain ⟨hjne, hjS⟩ := Finset.mem_erase.mp hj
        have hval_ne : j.val ≠ j₁.val := fun h => hjne (Fin.ext h)
        have hk_ge : (p - 1) / 4 ≤ k := by rcases hd with rfl | rfl <;> omega
        rw [hB'_eq j]
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · let δ := k * (j₁.val - j.val)
          have hδ1 : (p - 1) / 4 ≤ δ := by
            have : 1 ≤ j₁.val - j.val := by omega
            have : k * 1 ≤ k * (j₁.val - j.val) := Nat.mul_le_mul_left k this
            dsimp [δ]; omega
          have hδ2 : δ ≤ p - 1 - (p - 1) / 4 := by
            have : j₁.val - j.val ≤ d - 1 := by omega
            have : k * (j₁.val - j.val) ≤ k * (d - 1) := Nat.mul_le_mul_left k this
            have hkd : k * (d - 1) + k = d * k := by
              cases d with | zero => omega | succ d' => simp; ring
            dsimp [δ]; omega
          have hcast : ((k * j.val : ℕ) : ZMod p) - ((k * j₁.val : ℕ) : ZMod p) = -(δ : ZMod p) := by
            have hadd : k * j.val + δ = k * j₁.val := by
              dsimp [δ]; rw [← Nat.mul_add, Nat.add_sub_of_le hlt.le]
            have hc' : ((k * j.val : ℕ) : ZMod p) + (δ : ZMod p) = ((k * j₁.val : ℕ) : ZMod p) := by
              simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod p)) hadd
            linear_combination hc'
          rw [hcast, map_neg]
          intro hz
          have hz' : fPoly p * (B j * derivative (B j₁) - B j₁ * derivative (B j)) +
              C (δ : ZMod p) * derivative (fPoly p) * B j * B j₁ = 0 := by
            linear_combination -hz
          exact wronskian_blocks_ne_zero hp11 hc hDle hDpos hδ1 hδ2
            (hB j hjS) (hB j₁ hj₁) (hne j hjS) (hne j₁ hj₁) hz'
        · let δ := k * (j.val - j₁.val)
          have hδ1 : (p - 1) / 4 ≤ δ := by
            have : 1 ≤ j.val - j₁.val := by omega
            have : k * 1 ≤ k * (j.val - j₁.val) := Nat.mul_le_mul_left k this
            dsimp [δ]; omega
          have hδ2 : δ ≤ p - 1 - (p - 1) / 4 := by
            have : j.val - j₁.val ≤ d - 1 := by omega
            have : k * (j.val - j₁.val) ≤ k * (d - 1) := Nat.mul_le_mul_left k this
            have hkd : k * (d - 1) + k = d * k := by
              cases d with | zero => omega | succ d' => simp; ring
            dsimp [δ]; omega
          have hcast : ((k * j.val : ℕ) : ZMod p) - ((k * j₁.val : ℕ) : ZMod p) = (δ : ZMod p) := by
            have hadd : k * j₁.val + δ = k * j.val := by
              dsimp [δ]; rw [← Nat.mul_add, Nat.add_sub_of_le hgt.le]
            have hc' : ((k * j₁.val : ℕ) : ZMod p) + (δ : ZMod p) = ((k * j.val : ℕ) : ZMod p) := by
              simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod p)) hadd
            linear_combination -hc'
          rw [hcast]
          exact wronskian_blocks_ne_zero hp11 hc hDle hDpos hδ1 hδ2
            (hB j₁ hj₁) (hB j hjS) (hne j₁ hj₁) (hne j hjS)
      rcases eq_or_ne m 1 with rfl | hm1
      · have hcard1 : (S.erase j₁).card = 1 := by
          rw [Finset.card_erase_of_mem hj₁, hcard]
        obtain ⟨j₂, hj₂⟩ := Finset.card_eq_one.mp hcard1
        rw [hj₂, Finset.sum_singleton] at hB'sum
        have hcf : C c * fPoly p ≠ 0 :=
          mul_ne_zero (C_ne_zero.mpr hc0) (fPoly_ne_zero hc)
        have hj2mem : j₂ ∈ S.erase j₁ := by rw [hj₂]; exact mem_singleton_self j₂
        exact False.elim (hB'_ne j₂ hj2mem
          ((mul_eq_zero.mp hB'sum).resolve_right (pow_ne_zero _ hcf)))
      · have hstep' : stepD (m - 2) (2 * D + 5) ≤ (p - 1) / 4 := by
          have heq : m + 1 - 2 = (m - 2) + 1 := by omega
          rw [heq] at hstep
          simpa [stepD] using hstep
        have hemp := ih (S.erase j₁) (2 * D + 5)
          (by rw [Finset.card_erase_of_mem hj₁, hcard]; omega)
          (by omega) hstep' B' hB'_sb hB'_ne hB'sum
        have hcard0 := congrArg Finset.card hemp
        rw [Finset.card_erase_of_mem hj₁, hcard, Finset.card_empty] at hcard0
        omega

/-! ### Part 2: Hasse derivatives of (c * f)^e and X^(p * i) -/

lemma hasseDeriv_f_pow {R : Type*} [CommRing R] (f : R[X]) (hdeg : f.natDegree ≤ 4) :
    ∀ e r : ℕ, ∃ P : R[X], P.natDegree ≤ 3 * r ∧ f ^ r * hasseDeriv r (f ^ e) = P * f ^ e := by
  intro e
  induction e with
  | zero =>
    intro r
    cases r with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ r =>
      refine ⟨0, by simp, ?_⟩
      rw [pow_zero, hasseDeriv_eq_zero_of_lt_natDegree (1 : R[X]) (r + 1) (by rw [natDegree_one]; omega),
        mul_zero, zero_mul]
  | succ e ih =>
    intro r
    choose P hPdeg hPeq using ih
    let term : ℕ × ℕ → R[X] := fun ab =>
      if ab.1 = 0 then P ab.2 else f ^ (ab.1 - 1) * hasseDeriv ab.1 f * P ab.2
    refine ⟨∑ ab ∈ HasAntidiagonal.antidiagonal r, term ab, ?_, ?_⟩
    · refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun ab hab => ?_⟩
      have hsum : ab.1 + ab.2 = r := HasAntidiagonal.mem_antidiagonal.mp hab
      dsimp only [Function.comp_apply, term]
      split_ifs with ha0
      · exact (hPdeg ab.2).trans (by omega)
      · by_cases ha4 : ab.1 ≤ 4
        · refine (natDegree_mul_le).trans ?_
          refine le_trans (Nat.add_le_add (natDegree_mul_le) (hPdeg ab.2)) ?_
          have h1 : (f ^ (ab.1 - 1)).natDegree ≤ (ab.1 - 1) * 4 :=
            natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdeg)
          have h2 : (hasseDeriv ab.1 f).natDegree ≤ 4 - ab.1 :=
            (natDegree_hasseDeriv_le f ab.1).trans (Nat.sub_le_sub_right hdeg ab.1)
          omega
        · have hz : hasseDeriv ab.1 f = 0 :=
            hasseDeriv_eq_zero_of_lt_natDegree f ab.1 (by omega)
          rw [hz, mul_zero, zero_mul, natDegree_zero]
          omega
    · rw [pow_succ', hasseDeriv_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hsum : ab.1 + ab.2 = r := HasAntidiagonal.mem_antidiagonal.mp hab
      dsimp only [term]
      split_ifs with ha0
      · have hb : ab.2 = r := by omega
        rw [ha0, hb, hasseDeriv_zero']
        calc
          f ^ r * (f * hasseDeriv r (f ^ e)) = f * (f ^ r * hasseDeriv r (f ^ e)) := by ring
          _ = f * (P r * f ^ e) := by rw [hPeq r]
          _ = P r * (f * f ^ e) := by ring
      · have hfr : f ^ r = f ^ (ab.1 - 1) * f * f ^ ab.2 := by
          rw [← hsum, pow_add]
          have : f ^ ab.1 = f ^ (ab.1 - 1) * f := by
            cases h : ab.1 with
            | zero => exact absurd h ha0
            | succ a' => simp [pow_succ]
          rw [this]
        rw [hfr]
        calc
          f ^ (ab.1 - 1) * f * f ^ ab.2 * (hasseDeriv ab.1 f * hasseDeriv ab.2 (f ^ e))
            = f ^ (ab.1 - 1) * f * hasseDeriv ab.1 f * (f ^ ab.2 * hasseDeriv ab.2 (f ^ e)) := by ring
          _ = f ^ (ab.1 - 1) * f * hasseDeriv ab.1 f * (P ab.2 * f ^ e) := by rw [hPeq ab.2]
          _ = f ^ (ab.1 - 1) * hasseDeriv ab.1 f * P ab.2 * (f * f ^ e) := by ring

lemma hasseDeriv_X_pow_mul_p_eq_zero {p : ℕ} [Fact p.Prime] {m : ℕ}
    (hm0 : 0 < m) (hmp : m < p) (i : ℕ) :
    hasseDeriv m (X ^ (p * i) : Polynomial (ZMod p)) = 0 := by
  rw [show (X ^ (p * i) : Polynomial (ZMod p)) = monomial (p * i) 1 by
      rw [← C_mul_X_pow_eq_monomial, map_one, one_mul],
    hasseDeriv_monomial, mul_one]
  have hdvd : p ∣ Nat.choose (p * i) m := by
    cases i with
    | zero =>
      rw [mul_zero, Nat.choose_eq_zero_of_lt hm0]
      exact dvd_zero p
    | succ i' =>
      have hpos : 0 < p * (i' + 1) := Nat.mul_pos (Fact.out : p.Prime).pos (Nat.succ_pos i')
      have hid := Nat.add_one_mul_choose_eq (p * (i' + 1) - 1) (m - 1)
      rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hm0] at hid
      have hp_dvd_prod : p ∣ m * Nat.choose (p * (i' + 1)) m := by
        rw [mul_comm, ← hid]
        exact dvd_mul_of_dvd_left (dvd_mul_right p (i' + 1)) _
      have hcop : Nat.Coprime p m :=
        (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm0 hmp)
      exact hcop.dvd_of_dvd_mul_left hp_dvd_prod
  have hz : ((Nat.choose (p * i) m : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [hz, monomial_zero_right]

lemma hasseDeriv_mul_X_pow_p {p : ℕ} [Fact p.Prime] {m : ℕ} (hmp : m < p)
    (g : Polynomial (ZMod p)) (i : ℕ) :
    hasseDeriv m (g * X ^ (p * i)) = hasseDeriv m g * X ^ (p * i) := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (m, 0)]
  · simp
  · intro ab hab hne
    have hsum : ab.1 + ab.2 = m := HasAntidiagonal.mem_antidiagonal.mp hab
    have hbpos : 0 < ab.2 := by
      by_contra h0
      have hb0 : ab.2 = 0 := by omega
      have ha : ab.1 = m := by omega
      exact hne (Prod.ext ha hb0)
    rw [hasseDeriv_X_pow_mul_p_eq_zero hbpos (by omega) i, mul_zero]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)) h

lemma dvd_pow_of_hasseDeriv_eval_zero {R : Type*} [CommRing R] (R_poly : R[X]) (u : R) (M : ℕ)
    (h : ∀ m < M, (hasseDeriv m R_poly).eval u = 0) :
    (X - C u) ^ M ∣ R_poly := by
  have hXdvd : X ^ M ∣ taylor u R_poly := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [taylor_coeff]
    exact h m hm
  obtain ⟨Q, hQ⟩ := hXdvd
  refine ⟨taylor (-u) Q, ?_⟩
  have h1 := congrArg (taylor (-u)) hQ
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X] at h1
  simpa [map_neg, sub_eq_add_neg] using h1

lemma card_mul_le_natDegree_of_pow_dvd {p : ℕ} [Fact p.Prime]
    {R_poly : Polynomial (ZMod p)} (hne : R_poly ≠ 0) {S : Finset (ZMod p)} {M : ℕ}
    (hdvd : ∀ u ∈ S, (X - C u) ^ M ∣ R_poly) :
    M * S.card ≤ R_poly.natDegree := by
  have hprod : (∏ u ∈ S, (X - C u) ^ M) ∣ R_poly := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd
    intro u _ v _ huv
    refine IsCoprime.pow ?_
    refine ⟨C (v - u)⁻¹, -C (v - u)⁻¹, ?_⟩
    have hne' : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    calc
      C (v - u)⁻¹ * (X - C u) + -C (v - u)⁻¹ * (X - C v)
        = C (v - u)⁻¹ * C (v - u) := by rw [map_sub]; ring
      _ = C ((v - u)⁻¹ * (v - u)) := by rw [← map_mul]
      _ = C 1 := by rw [inv_mul_cancel₀ hne']
      _ = 1 := by simp
  have hdeg := natDegree_le_of_dvd hprod hne
  have hdeg_prod : (∏ u ∈ S, (X - C u) ^ M).natDegree = M * S.card := by
    rw [natDegree_prod _ _ (fun u _ => pow_ne_zero M (X_sub_C_ne_zero u))]
    simp [natDegree_pow, mul_comm]
  linarith

/-! ### Part 3: Stepanov coset upper bound and final point-count bound -/

lemma natDegree_sum_C_mul_X_pow_lt {R : Type*} [Semiring R] {D : ℕ} (hD : 0 < D)
    (v : Fin D → R) :
    (∑ s : Fin D, C (v s) * X ^ s.val).natDegree < D := by
  refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨hD, fun s _ => ?_⟩
  exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_X_pow_le s.val).trans_lt s.isLt)

lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] {D : ℕ} (v : Fin D → R) (n : ℕ) :
    (∑ s : Fin D, C (v s) * X ^ s.val).coeff n =
      if h : n < D then v ⟨n, h⟩ else 0 := by
  rw [coeff_finset_sum]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      have hne : n ≠ b.val := fun heq => hb (Fin.ext heq.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : n ≠ b.val := by omega
    simp [hne]

lemma stepanov_param_ineq {p d : ℕ} (hp : 1600 ≤ p) (hd : d = 2 ∨ d = 4) :
    let D_A := p / 20
    let L := Nat.sqrt p / 20
    let M := d * L - 2
    0 < D_A ∧ 2 ≤ L ∧ 2 ≤ M ∧ M < p ∧
    stepD 2 D_A ≤ (p - 1) / 4 ∧
    (∑ m : Fin M, (D_A + 3 * m.val + L)) < L * d * D_A ∧
    (D_A - 1) + 4 * ((p - 1) / d) * (d - 1) + p * (L - 1) ≤ p * (L + 3) := by
  dsimp only
  set D_A := p / 20
  set L := Nat.sqrt p / 20
  set M := d * L - 2
  have hsq_ge : 40 ≤ Nat.sqrt p := by
    rw [Nat.le_sqrt]
    omega
  have hL2 : 2 ≤ L := by dsimp [L]; omega
  have hLsq : 400 * L ^ 2 ≤ p := by
    have h1 : 20 * L ≤ Nat.sqrt p := Nat.mul_div_le (Nat.sqrt p) 20
    have h2 : (20 * L) ^ 2 ≤ Nat.sqrt p * Nat.sqrt p := by nlinarith
    have h3 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    nlinarith
  have hDA : 0 < D_A := by dsimp [D_A]; omega
  have hM2 : 2 ≤ M := by rcases hd with rfl | rfl <;> omega
  have hM_def : M + 2 = d * L := by dsimp [M]; rcases hd with rfl | rfl <;> omega
  have hM_sub : M - 1 + 1 = M := by omega
  have hL_sub : L - 1 + 1 = L := by omega
  have hDA_sub : D_A - 1 + 1 = D_A := by omega
  have hp_sub : p - 1 + 1 = p := by omega
  have hDA_ub : 20 * D_A ≤ p := by dsimp [D_A]; omega
  have hMp : M < p := by rcases hd with rfl | rfl <;> nlinarith
  have hstep : stepD 2 D_A ≤ (p - 1) / 4 := by
    simp only [stepD]
    dsimp [D_A]
    omega
  have hsum_eq : ∑ m : Fin M, (D_A + 3 * m.val + L) =
      M * (D_A + L) + 3 * (M * (M - 1) / 2) := by
    have hlin : ∑ m : Fin M, (D_A + 3 * m.val + L) =
        ∑ m ∈ Finset.range M, ((D_A + L) + 3 * m) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_range.mp hm, ↓reduceDIte]
      ring
    rw [hlin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_range_id]
  have heqs : ∑ m : Fin M, (D_A + 3 * m.val + L) < L * d * D_A := by
    rw [hsum_eq]
    have hhalf : 2 * (M * (M - 1) / 2) ≤ M * (M - 1) := Nat.mul_div_le _ 2
    have hDA_lb : p ≤ 20 * D_A + 19 := by dsimp [D_A]; omega
    rcases hd with rfl | rfl <;> nlinarith
  have hdeg : (D_A - 1) + 4 * ((p - 1) / d) * (d - 1) + p * (L - 1) ≤ p * (L + 3) := by
    have hdk : d * ((p - 1) / d) ≤ p - 1 := Nat.mul_div_le (p - 1) d
    rcases hd with rfl | rfl <;> nlinarith
  exact ⟨hDA, hL2, hM2, hMp, hstep, heqs, hdeg⟩

private lemma stepanov_coset_real_bound {p d c_card : ℕ}
    (hp : 1600 ≤ p) (hd : d = 2 ∨ d = 4)
    (hcard_bound : (d * (Nat.sqrt p / 20) - 2) * c_card ≤ p * (Nat.sqrt p / 20 + 3)) :
    (c_card : ℝ) ≤ (p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ) := by
  let L := Nat.sqrt p / 20
  let M := d * L - 2
  have hsq_ge : 40 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
  have hL2 : 2 ≤ L := by dsimp [L]; omega
  have hM2 : 2 ≤ M := by dsimp [M]; rcases hd with rfl | rfl <;> omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by rcases hd with rfl | rfl <;> omega : 0 < d)
  have hL_lb : Real.sqrt (p : ℝ) ≤ 20 * (L : ℝ) + 20 := by
    have h1 : (Nat.sqrt p : ℝ) ≤ 20 * (L : ℝ) + 19 := by
      have : Nat.sqrt p ≤ 20 * L + 19 := by dsimp [L]; omega
      exact_mod_cast this
    have h2 : Real.sqrt (p : ℝ) ≤ (Nat.sqrt p : ℝ) + 1 := by
      have hlt_nat : p < (Nat.sqrt p + 1) ^ 2 := by
        simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt p
      have hlt : (p : ℝ) < ((Nat.sqrt p + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt_nat
      have hsq : Real.sqrt (p : ℝ) < ((Nat.sqrt p + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((Nat.sqrt p + 1 : ℕ) : ℝ))]
        exact Real.sqrt_lt_sqrt (by positivity) hlt
      push_cast at hsq
      linarith
    linarith
  have hM_eq : (M : ℝ) = (d : ℝ) * (L : ℝ) - 2 := by
    dsimp [M]
    rw [Nat.cast_sub (by rcases hd with rfl | rfl <;> omega), Nat.cast_mul, Nat.cast_ofNat]
  have hM_lb : (d : ℝ) * (Real.sqrt (p : ℝ) / 60) ≤ (M : ℝ) := by
    have hL2R : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    rcases hd with rfl | rfl
    · push_cast at hM_eq ⊢
      by_cases hL3 : 3 ≤ L
      · have hL3R : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
        linarith
      · have hL_eq2 : L = 2 := by omega
        have hsq_le : Nat.sqrt p ≤ 59 := by dsimp [L] at hL_eq2; omega
        have hp_lt : p < 3600 := by
          have := Nat.lt_succ_sqrt p
          nlinarith
        have hsqrt_le : Real.sqrt (p : ℝ) ≤ 60 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
          exact_mod_cast hp_lt.le
        have hLR : (L : ℝ) = 2 := by exact_mod_cast hL_eq2
        linarith
    · push_cast at hM_eq ⊢
      linarith
  have hreal : (M : ℝ) * (c_card : ℝ) ≤ (p : ℝ) * ((L : ℝ) + 3) := by exact_mod_cast hcard_bound
  have hdiv : (c_card : ℝ) ≤ (p : ℝ) * ((L : ℝ) + 3) / (M : ℝ) :=
    (le_div_iff₀' hM_pos).mpr hreal
  have hdiff : (p : ℝ) * ((L : ℝ) + 3) / (M : ℝ) - (p : ℝ) / (d : ℝ) =
      (p : ℝ) * (3 * (d : ℝ) + 2) / ((d : ℝ) * (M : ℝ)) := by
    have h1 : ((p : ℝ) * ((L : ℝ) + 3) / (M : ℝ) - (p : ℝ) / (d : ℝ)) * ((d : ℝ) * (M : ℝ)) =
        (p : ℝ) * (3 * (d : ℝ) + 2) := by
      field_simp [hM_pos.ne', hd_pos.ne']
      rw [hM_eq]
      ring
    exact (eq_div_iff (mul_ne_zero hd_pos.ne' hM_pos.ne')).mpr h1
  have hp_sq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
    (Real.mul_self_sqrt (by positivity)).symm
  have htail : (p : ℝ) * (3 * (d : ℝ) + 2) / ((d : ℝ) * (M : ℝ)) ≤
      (240 / (d : ℝ)) * Real.sqrt (p : ℝ) := by
    rw [show (p : ℝ) * (3 * (d : ℝ) + 2) / ((d : ℝ) * (M : ℝ)) =
        ((3 * (d : ℝ) + 2) / (d : ℝ)) * ((p : ℝ) / (M : ℝ)) by ring]
    have hpm : (p : ℝ) / (M : ℝ) ≤ (60 / (d : ℝ)) * Real.sqrt (p : ℝ) := by
      rw [div_le_iff₀ hM_pos]
      have h1 : (p : ℝ) = ((60 / (d : ℝ)) * Real.sqrt (p : ℝ)) *
          ((d : ℝ) * (Real.sqrt (p : ℝ) / 60)) := by
        field_simp [hd_pos.ne']
        nlinarith [hp_sq]
      calc
        (p : ℝ) = ((60 / (d : ℝ)) * Real.sqrt (p : ℝ)) *
            ((d : ℝ) * (Real.sqrt (p : ℝ) / 60)) := h1
        _ ≤ ((60 / (d : ℝ)) * Real.sqrt (p : ℝ)) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_lb (by positivity)
    have hcoef : ((3 * (d : ℝ) + 2) / (d : ℝ)) * (60 / (d : ℝ)) ≤ 240 / (d : ℝ) := by
      rcases hd with rfl | rfl <;> norm_num
    calc
      ((3 * (d : ℝ) + 2) / (d : ℝ)) * ((p : ℝ) / (M : ℝ))
        ≤ ((3 * (d : ℝ) + 2) / (d : ℝ)) * ((60 / (d : ℝ)) * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hpm (by positivity)
      _ = (((3 * (d : ℝ) + 2) / (d : ℝ)) * (60 / (d : ℝ))) * Real.sqrt (p : ℝ) := by ring
      _ ≤ (240 / (d : ℝ)) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
  linarith

lemma stepanov_coset_upper {p d k : ℕ} [Fact p.Prime]
    (hp : 1600 ≤ p) (hc : Nat.Coprime p (6 * 577))
    (hd : d = 2 ∨ d = 4) (hdk : d * k = p - 1)
    (c : ZMod p) (hc0 : c ≠ 0) :
    ((Finset.univ.filter (fun u : ZMod p =>
        (fPoly p).eval u ≠ 0 ∧ (c * (fPoly p).eval u) ^ k = 1)).card : ℝ) ≤
      (p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ) := by
  let D_A := p / 20
  let L := Nat.sqrt p / 20
  let M := d * L - 2
  obtain ⟨hDA, hL2, hM2, hMp, hstep, heqs, hdeg_max⟩ := stepanov_param_ineq hp hd
  have hp11 : 11 ≤ p := by omega
  have hcf_deg : (C c * fPoly p).natDegree ≤ 4 :=
    (natDegree_C_mul_le _ _).trans (natDegree_fPoly hc).le
  have hP_exists := fun (j : Fin d) (r : ℕ) =>
    hasseDeriv_f_pow (C c * fPoly p) hcf_deg (k * j.val) r
  choose P hPdeg hPeq using hP_exists
  let V_in := Fin L × Fin d × Fin D_A → ZMod p
  let V_out := (m : Fin M) → Fin (D_A + 3 * m.val + L) → ZMod p
  let aPoly : V_in → Fin L → Fin d → Polynomial (ZMod p) :=
    fun v i j => ∑ s : Fin D_A, C (v (i, j, s)) * X ^ s.val
  let QPoly : V_in → Fin M → Polynomial (ZMod p) :=
    fun v m =>
      ∑ j : Fin d, ∑ i : Fin L, ∑ r ∈ HasAntidiagonal.antidiagonal m.val,
        hasseDeriv r.1 (aPoly v i j) * P j r.2 * (C c * fPoly p) ^ r.1 * X ^ i.val
  have haPoly_add (v w : V_in) (i : Fin L) (j : Fin d) :
      aPoly (v + w) i j = aPoly v i j + aPoly w i j := by
    dsimp only [aPoly, V_in]
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have haPoly_smul (α : ZMod p) (v : V_in) (i : Fin L) (j : Fin d) :
      aPoly (α • v) i j = C α * aPoly v i j := by
    dsimp only [aPoly, V_in]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hQ_add (v w : V_in) (m : Fin M) : QPoly (v + w) m = QPoly v m + QPoly w m := by
    simp only [QPoly, haPoly_add, map_add, add_mul, Finset.sum_add_distrib]
  have hQ_smul (α : ZMod p) (v : V_in) (m : Fin M) : QPoly (α • v) m = C α * QPoly v m := by
    simp only [QPoly, haPoly_smul, ← smul_eq_C_mul, map_smul, smul_mul_assoc, Finset.smul_sum]
  let Φ : V_in →ₗ[ZMod p] V_out :=
    { toFun := fun v m t => (QPoly v m).coeff t.val
      map_add' := fun v w => by
        funext m t
        show (QPoly (v + w) m).coeff t.val = (QPoly v m).coeff t.val + (QPoly w m).coeff t.val
        rw [hQ_add, coeff_add]
      map_smul' := fun α v => by
        funext m t
        show (QPoly (α • v) m).coeff t.val = α * (QPoly v m).coeff t.val
        rw [hQ_smul, coeff_C_mul] }
  have hfin_in : Module.finrank (ZMod p) V_in = L * d * D_A := by
    simp only [V_in, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  have hfin_out : Module.finrank (ZMod p) V_out = ∑ m : Fin M, (D_A + 3 * m.val + L) := by
    dsimp only [V_out]
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin]
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hfin_in, hfin_out] at hle
    dsimp only [L, D_A, M] at hle
    omega
  have hex_ker : ∃ v : V_in, v ≠ 0 ∧ Φ v = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact hall v hv0 hv
  obtain ⟨v, hv0, hΦv⟩ := hex_ker
  have hQ_deg (m : Fin M) : (QPoly v m).natDegree < D_A + 3 * m.val + L := by
    dsimp only [QPoly]
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j _ => ?_⟩
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun i _ => ?_⟩
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun r hr => ?_⟩
    have hsum : r.1 + r.2 = m.val := HasAntidiagonal.mem_antidiagonal.mp hr
    dsimp only [Function.comp_apply]
    by_cases hbig : D_A ≤ r.1
    · have ha_lt : (aPoly v i j).natDegree < r.1 :=
        (natDegree_sum_C_mul_X_pow_lt hDA _).trans_le hbig
      rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ ha_lt, zero_mul, zero_mul, zero_mul, natDegree_zero]
      omega
    · have h1 : (hasseDeriv r.1 (aPoly v i j)).natDegree ≤ (D_A - 1) - r.1 :=
        (natDegree_hasseDeriv_le _ _).trans
          (Nat.sub_le_sub_right (Nat.le_pred_of_lt (natDegree_sum_C_mul_X_pow_lt hDA _)) r.1)
      have h2 : (P j r.2).natDegree ≤ 3 * r.2 := hPdeg j r.2
      have h3 : ((C c * fPoly p) ^ r.1).natDegree ≤ 4 * r.1 := by
        rw [mul_comm 4 r.1]
        exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hcf_deg)
      have h4 : (X ^ i.val : Polynomial (ZMod p)).natDegree ≤ L - 1 :=
        (natDegree_X_pow_le i.val).trans (by omega)
      have hmul := (natDegree_mul_le).trans
        (Nat.add_le_add ((natDegree_mul_le).trans
          (Nat.add_le_add ((natDegree_mul_le).trans (Nat.add_le_add h1 h2)) h3)) h4)
      omega
  have hQ_zero (m : Fin M) : QPoly v m = 0 := by
    ext t
    rw [coeff_zero]
    by_cases ht : t < D_A + 3 * m.val + L
    · have h := congrArg (fun f : V_out => f m ⟨t, ht⟩) hΦv
      exact h
    · exact coeff_eq_zero_of_natDegree_lt ((hQ_deg m).trans_le (by omega))
  let B : Fin d → Polynomial (ZMod p) :=
    fun j => ∑ i : Fin L, aPoly v i j * X ^ (p * i.val)
  let R_poly : Polynomial (ZMod p) :=
    ∑ j : Fin d, B j * (C c * fPoly p) ^ (k * j.val)
  have hB_sb (j : Fin d) : HasSmallBlocks p D_A (B j) := by
    refine hasSmallBlocks_sum_X_pow (by dsimp [D_A]; omega) (fun i => aPoly v i j) ?_
    intro i n hn
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_sum_C_mul_X_pow_lt hDA _).trans_le hn)
  have hB_coeff (j : Fin d) (i : Fin L) (s : Fin D_A) :
      (B j).coeff (p * i.val + s.val) = v (i, j, s) := by
    dsimp only [B]
    rw [coeff_finset_sum, Finset.sum_eq_single i]
    · rw [coeff_mul_X_pow', if_pos (by omega : p * i.val ≤ p * i.val + s.val),
        Nat.add_sub_cancel_left]
      dsimp only [aPoly]
      rw [coeff_sum_C_mul_X_pow]
      simp [s.isLt]
    · intro i' _ hi'
      rw [coeff_mul_X_pow']
      split_ifs with hle
      · have hne : i.val ≠ i'.val := fun h => hi' (Fin.ext h.symm)
        have hlt : i'.val < i.val := by
          by_contra hge
          have h1 : i.val + 1 ≤ i'.val := by omega
          have hs : s.val < p := s.isLt.trans (by dsimp [D_A]; omega)
          nlinarith
        have hge : D_A ≤ p * i.val + s.val - p * i'.val := by
          have h1 : p * (i'.val + 1) ≤ p * i.val := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_add, mul_one] at h1
          have h2 : D_A ≤ p := by dsimp [D_A]; omega
          omega
        dsimp only [aPoly]
        rw [coeff_sum_C_mul_X_pow]
        simp only [show ¬ (p * i.val + s.val - p * i'.val < D_A) by omega, ↓reduceDIte]
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR_ne : R_poly ≠ 0 := by
    intro hR0
    have hex : ∃ x : Fin L × Fin d × Fin D_A, v x ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    obtain ⟨⟨i₀, j₀, s₀⟩, hne0⟩ := hex
    let S := (Finset.univ : Finset (Fin d)).filter (fun j => B j ≠ 0)
    have hj0_mem : j₀ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hB0 => hne0 ?_⟩
      rw [← hB_coeff j₀ i₀ s₀, hB0, coeff_zero]
    have hsumS : ∑ j ∈ S, B j * (C c * fPoly p) ^ (k * j.val) = 0 := by
      rw [← hR0]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j _ hnot
      have hB0 : B j = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hB0, zero_mul]
    have hScard_le : S.card ≤ 4 := by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this
      rcases hd with rfl | rfl <;> omega
    have hstepS : stepD (S.card - 2) D_A ≤ (p - 1) / 4 := by
      have hmono : ∀ a b, a ≤ b → stepD a D_A ≤ stepD b D_A := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; exact le_rfl
        | succ b ih =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · refine (ih (by omega)).trans ?_
            have hstep_mono : ∀ n D₁ D₂, D₁ ≤ D₂ → stepD n D₁ ≤ stepD n D₂ := by
              intro n; induction n with
              | zero => intro _ _ h; exact h
              | succ n ih' => intro _ _ h; exact ih' _ _ (by omega)
            have h1 : stepD b D_A ≤ stepD b (2 * D_A + 5) := hstep_mono b _ _ (by omega)
            exact h1
      exact (hmono (S.card - 2) 2 (by omega)).trans hstep
    have hemp := lin_indep_fPoly_pow hp11 hc hd hdk c hc0 S.card S D_A rfl hDA hstepS B
      (fun j _ => hB_sb j) (fun j hj => (Finset.mem_filter.mp hj).2) hsumS
    rw [hemp] at hj0_mem
    exact Finset.notMem_empty _ hj0_mem
  have hR_deg : R_poly.natDegree ≤ p * (L + 3) := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    refine (natDegree_mul_le).trans ?_
    have hBj : (B j).natDegree ≤ (D_A - 1) + p * (L - 1) := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      refine (natDegree_mul_le).trans ?_
      have ha : (aPoly v i j).natDegree ≤ D_A - 1 :=
        Nat.le_pred_of_lt (natDegree_sum_C_mul_X_pow_lt hDA _)
      have hx : (X ^ (p * i.val) : Polynomial (ZMod p)).natDegree ≤ p * (L - 1) :=
        (natDegree_X_pow_le _).trans (Nat.mul_le_mul_left p (by omega))
      omega
    have hfj : ((C c * fPoly p) ^ (k * j.val)).natDegree ≤ 4 * ((p - 1) / d) * (d - 1) := by
      have hk_eq : k = (p - 1) / d := by
        rw [← hdk, Nat.mul_div_cancel_left k (by rcases hd with rfl | rfl <;> omega)]
      refine natDegree_pow_le.trans ?_
      have h1 : k * j.val * (C c * fPoly p).natDegree ≤ k * j.val * 4 :=
        Nat.mul_le_mul_left _ hcf_deg
      have h2 : j.val ≤ d - 1 := by omega
      rw [hk_eq] at h1 ⊢
      nlinarith
    dsimp only [D_A, L] at hBj hfj ⊢
    omega
  let Sc := Finset.univ.filter (fun u : ZMod p =>
    (fPoly p).eval u ≠ 0 ∧ (c * (fPoly p).eval u) ^ k = 1)
  have hSc_dvd : ∀ u ∈ Sc, (X - C u) ^ M ∣ R_poly := by
    intro u hu
    obtain ⟨_, hfu, hck⟩ := Finset.mem_filter.mp hu
    refine dvd_pow_of_hasseDeriv_eval_zero R_poly u M fun m hm => ?_
    have hmp : m < p := hm.trans hMp
    have hR_expand :
        (C c * fPoly p) ^ m * hasseDeriv m R_poly =
          ∑ j : Fin d, ∑ i : Fin L, ∑ r ∈ HasAntidiagonal.antidiagonal m,
            hasseDeriv r.1 (aPoly v i j) * P j r.2 * (C c * fPoly p) ^ r.1 *
              (C c * fPoly p) ^ (k * j.val) * X ^ (p * i.val) := by
      dsimp only [R_poly, B]
      simp_rw [Finset.sum_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [show aPoly v i j * X ^ (p * i.val) * (C c * fPoly p) ^ (k * j.val) =
          (aPoly v i j * (C c * fPoly p) ^ (k * j.val)) * X ^ (p * i.val) by ring,
        hasseDeriv_mul_X_pow_p hmp, hasseDeriv_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsum : r.1 + r.2 = m := HasAntidiagonal.mem_antidiagonal.mp hr
      rw [← hsum, pow_add]
      calc
        (C c * fPoly p) ^ r.1 * (C c * fPoly p) ^ r.2 *
            (hasseDeriv r.1 (aPoly v i j) * hasseDeriv r.2 ((C c * fPoly p) ^ (k * j.val)) *
              X ^ (p * i.val))
          = hasseDeriv r.1 (aPoly v i j) *
              ((C c * fPoly p) ^ r.2 * hasseDeriv r.2 ((C c * fPoly p) ^ (k * j.val))) *
              (C c * fPoly p) ^ r.1 * X ^ (p * i.val) := by ring
        _ = hasseDeriv r.1 (aPoly v i j) * (P j r.2 * (C c * fPoly p) ^ (k * j.val)) *
              (C c * fPoly p) ^ r.1 * X ^ (p * i.val) := by rw [hPeq j r.2]
        _ = hasseDeriv r.1 (aPoly v i j) * P j r.2 * (C c * fPoly p) ^ r.1 *
              (C c * fPoly p) ^ (k * j.val) * X ^ (p * i.val) := by ring
    have heval := congrArg (eval u) hR_expand
    have hpow_cf (j : Fin d) : ((C c * fPoly p) ^ (k * j.val)).eval u = 1 := by
      rw [eval_pow, eval_mul, eval_C, pow_mul, hck, one_pow]
    have hpow_u (i : Fin L) : (X ^ (p * i.val) : Polynomial (ZMod p)).eval u = u ^ i.val := by
      rw [eval_pow, eval_X, pow_mul, ZMod.pow_card u]
    have hQ_eq : ((C c * fPoly p) ^ m * hasseDeriv m R_poly).eval u =
        (QPoly v ⟨m, hm⟩).eval u := by
      rw [heval]
      dsimp only [QPoly]
      change evalRingHom u _ = evalRingHom u _
      simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun r _ => ?_
      change eval u (hasseDeriv r.1 (aPoly v i j)) * eval u (P j r.2) *
          eval u ((C c * fPoly p) ^ r.1) * eval u ((C c * fPoly p) ^ (k * j.val)) *
          eval u (X ^ (p * i.val)) =
        eval u (hasseDeriv r.1 (aPoly v i j)) * eval u (P j r.2) *
          eval u ((C c * fPoly p) ^ r.1) * eval u (X ^ i.val)
      rw [hpow_cf j, hpow_u i, mul_one]
      simp only [eval_pow, eval_X]
    rw [hQ_zero ⟨m, hm⟩, eval_zero, eval_mul, eval_pow, eval_mul, eval_C] at hQ_eq
    exact (mul_eq_zero.mp hQ_eq).resolve_left (pow_ne_zero m (mul_ne_zero hc0 hfu))
  have hcard_bound : M * Sc.card ≤ p * (L + 3) :=
    (card_mul_le_natDegree_of_pow_dvd hR_ne hSc_dvd).trans hR_deg
  exact stepanov_coset_real_bound hp hd hcard_bound

lemma gcd_four_prime_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let d := Nat.gcd 4 (p - 1)
    let k := (p - 1) / d
    (d = 2 ∨ d = 4) ∧ d * k = p - 1 ∧ (d = 2 → Nat.Coprime 2 k) := by
  dsimp only
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have h2dvd : 2 ∣ p - 1 := by omega
  by_cases h4dvd : 4 ∣ p - 1
  · have hd : Nat.gcd 4 (p - 1) = 4 := Nat.gcd_eq_left h4dvd
    rw [hd]
    exact ⟨Or.inr rfl, Nat.mul_div_cancel' h4dvd, fun h => by omega⟩
  · have hd : Nat.gcd 4 (p - 1) = 2 := by
      have hle : Nat.gcd 4 (p - 1) ∣ 4 := Nat.gcd_dvd_left _ _
      have hge : 2 ∣ Nat.gcd 4 (p - 1) := Nat.dvd_gcd (by decide) h2dvd
      have hne4 : Nat.gcd 4 (p - 1) ≠ 4 := fun h => h4dvd (h ▸ Nat.gcd_dvd_right 4 (p - 1))
      have hpos : 0 < Nat.gcd 4 (p - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
      have hle4 : Nat.gcd 4 (p - 1) ≤ 4 := Nat.le_of_dvd (by decide) hle
      omega
    rw [hd]
    refine ⟨Or.inl rfl, Nat.mul_div_cancel' h2dvd, fun _ => ?_⟩
    have hkodd : ¬ 2 ∣ (p - 1) / 2 := by
      intro h
      apply h4dvd
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by omega⟩
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hkodd

lemma units_pow_four_card {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (w : (ZMod p)ˣ) :
    let d := Nat.gcd 4 (p - 1)
    let k := (p - 1) / d
    ((Finset.univ : Finset (ZMod p)ˣ).filter (fun a => a ^ 4 = w)).card =
      if w ^ k = 1 then d else 0 := by
  dsimp only
  set d := Nat.gcd 4 (p - 1)
  set k := (p - 1) / d
  obtain ⟨hd, hdk, hcop2⟩ := gcd_four_prime_sub_one (Fact.out : p.Prime) hp5
  have hcardU : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  have hbij : ∀ x : (ZMod p)ˣ, ∃! m : Fin (p - 1), g ^ m.val = x := by
    intro x
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
    have hp1_ne : ((p - 1 : ℕ) : ℤ) ≠ 0 := hp1_pos.ne'
    let m : Fin (p - 1) := ⟨(n % ((p - 1 : ℕ) : ℤ)).toNat, by
      have hnn := Int.emod_nonneg n hp1_ne
      have hlt := Int.emod_lt_of_pos n hp1_pos
      omega⟩
    refine ⟨m, ?_, ?_⟩
    · dsimp only
      have hmod : (m.val : ℤ) = n % ((p - 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg n hp1_ne)
      rw [← hn, ← zpow_natCast, hmod, ← hord, zpow_mod_orderOf]
    · intro m' hm'
      have heq : g ^ m'.val = g ^ m.val := by
        rw [hm']
        have hmod : (m.val : ℤ) = n % ((p - 1 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg n hp1_ne)
        rw [← hn, ← zpow_natCast, hmod, ← hord, zpow_mod_orderOf]
      have hcong := (pow_eq_pow_iff_modEq (x := g)).mp heq
      rw [hord] at hcong
      exact Fin.ext (hcong.eq_of_lt_of_lt m'.isLt m.isLt)
  obtain ⟨y, hy, _⟩ := hbij w
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    have hdk' : d * k = p - 1 := hdk
    rw [hk0, mul_zero] at hdk'
    omega
  have hwk_iff : w ^ k = 1 ↔ d ∣ y.val := by
    rw [← hy, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord]
    have hmul_iff : p - 1 ∣ y.val * k ↔ d * k ∣ y.val * k := by rw [hdk]
    rw [hmul_iff]
    exact ⟨fun h => (Nat.mul_dvd_mul_iff_right hkpos).mp h,
      fun h => Nat.mul_dvd_mul_right h k⟩
  have hcard_fin :
      ((Finset.univ : Finset (ZMod p)ˣ).filter (fun a => a ^ 4 = w)).card =
      ((Finset.univ : Finset (Fin (p - 1))).filter
        (fun x => (4 * x.val) % (p - 1) = y.val)).card := by
    refine Finset.card_bij (fun a _ => (hbij a).choose) ?_ ?_ ?_
    · intro a ha
      have ha4 : a ^ 4 = w := (Finset.mem_filter.mp ha).2
      have hga : g ^ (hbij a).choose.val = a := (hbij a).choose_spec.1
      rw [← hga, ← pow_mul, ← hy, mul_comm _ 4] at ha4
      have hcong := (pow_eq_pow_iff_modEq (x := g)).mp ha4
      rw [hord] at hcong
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (4 * (hbij a).choose.val) % (p - 1) = y.val % (p - 1) at hcong
      rwa [Nat.mod_eq_of_lt y.isLt] at hcong
    · intro a₁ _ a₂ _ heq
      rw [← (hbij a₁).choose_spec.1, ← (hbij a₂).choose_spec.1, heq]
    · intro x hx
      refine ⟨g ^ x.val, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← pow_mul, mul_comm x.val 4, ← hy, pow_eq_pow_iff_modEq, hord]
        change (4 * x.val) % (p - 1) = y.val % (p - 1)
        rw [Nat.mod_eq_of_lt y.isLt]
        exact (Finset.mem_filter.mp hx).2
      · exact ((hbij (g ^ x.val)).choose_spec.2 x rfl).symm
  rw [hcard_fin]
  simp only [hwk_iff]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    rcases hd with hd2 | hd4
    · -- d = 2, k odd
      have hd_eq : d = 2 := hd2
      have h2k : p - 1 = 2 * k := by
        have hdk' : d * k = p - 1 := hdk
        rw [hd_eq] at hdk'
        exact hdk'.symm
      have hq_lt : q < k := by
        have hy_lt : y.val < p - 1 := y.isLt
        rw [hq, hd_eq, h2k] at hy_lt
        omega
      have hcop := hcop2 hd2
      have : NeZero k := ⟨hkpos.ne'⟩
      have h2unit : IsUnit (2 : ZMod k) := (ZMod.isUnit_iff_coprime 2 k).mpr hcop
      have h2inv : (2 : ZMod k) * (h2unit.unit⁻¹ : (ZMod k)ˣ) = 1 := by
        have h1 : ((h2unit.unit : (ZMod k)ˣ) : ZMod k) * ((h2unit.unit⁻¹ : (ZMod k)ˣ) : ZMod k) = 1 := by
          exact_mod_cast h2unit.unit.mul_inv
        rwa [IsUnit.unit_spec] at h1
      have h2inv' : ((h2unit.unit⁻¹ : (ZMod k)ˣ) : ZMod k) * (2 : ZMod k) = 1 := by
        rwa [mul_comm]
      let x₀ : ℕ := ((h2unit.unit⁻¹ : (ZMod k)ˣ) * (q : ZMod k)).val
      have hx0_lt : x₀ < k := ZMod.val_lt _
      have hx0_eq : (2 * x₀) % k = q % k := by
        have hz : ((2 * x₀ : ℕ) : ZMod k) = (q : ZMod k) := by
          push_cast
          simp only [x₀, ZMod.natCast_zmod_val]
          rw [← mul_assoc, h2inv, one_mul]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
      rw [hd_eq]
      have hset : (Finset.univ : Finset (Fin (p - 1))).filter
          (fun x => (4 * x.val) % (p - 1) = y.val) =
          (Finset.univ : Finset (Fin 2)).image (fun t => ⟨x₀ + t.val * k, by
            have ht : t.val ≤ 1 := by omega
            have : t.val * k ≤ 1 * k := Nat.mul_le_mul_right k ht
            omega⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hmod
          have hkx : (2 * x.val) % k = q % k := by
            have h1 : (4 * x.val) % (2 * k) = 2 * q := by
              rw [← h2k, hmod, hq, hd_eq]
            have h2 : 2 * ((2 * x.val) % k) = 2 * q := by
              rw [← Nat.mul_mod_mul_left, show 2 * (2 * x.val) = 4 * x.val by ring]
              exact h1
            have h3 : (2 * x.val) % k = q := by omega
            rw [h3, Nat.mod_eq_of_lt hq_lt]
          have hxk : x.val % k = x₀ := by
            have hz : ((2 * x.val : ℕ) : ZMod k) = ((2 * x₀ : ℕ) : ZMod k) :=
              (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hkx.trans hx0_eq.symm)
            push_cast at hz
            have hz' : (x.val : ZMod k) = (x₀ : ZMod k) := by
              have := congrArg (fun z : ZMod k => (h2unit.unit⁻¹ : (ZMod k)ˣ) * z) hz
              simpa only [← mul_assoc, h2inv', one_mul] using this
            have hval := congrArg ZMod.val hz'
            simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hx0_lt] using hval
          refine ⟨⟨x.val / k, by
            have hlt : x.val < 2 * k := by have := x.isLt; omega
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)⟩, ?_⟩
          apply Fin.ext
          dsimp
          have := Nat.div_add_mod x.val k
          rw [hxk] at this
          linarith
        · rintro ⟨t, rfl⟩
          dsimp
          rw [hq, hd_eq, h2k, show 4 * (x₀ + t.val * k) = 2 * (2 * x₀ + 2 * t.val * k) by ring,
            Nat.mul_mod_mul_left]
          have hm : (2 * x₀ + 2 * t.val * k) % k = q := by
            rw [Nat.add_mul_mod_self_right, hx0_eq, Nat.mod_eq_of_lt hq_lt]
          rw [hm]
      rw [hset, Finset.card_image_of_injective]
      · simp
      · intro t₁ t₂ heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        have : t₁.val = t₂.val := by nlinarith
        exact Fin.ext this
    · -- d = 4
      have hd_eq : d = 4 := hd4
      have h4k : p - 1 = 4 * k := by
        have hdk' : d * k = p - 1 := hdk
        rw [hd_eq] at hdk'
        exact hdk'.symm
      have hq_lt : q < k := by
        have hy_lt : y.val < p - 1 := y.isLt
        rw [hq, hd_eq, h4k] at hy_lt
        omega
      rw [hd_eq]
      have hset : (Finset.univ : Finset (Fin (p - 1))).filter
          (fun x => (4 * x.val) % (p - 1) = y.val) =
          (Finset.univ : Finset (Fin 4)).image (fun t => ⟨q + t.val * k, by
            have ht : t.val ≤ 3 := by omega
            have : t.val * k ≤ 3 * k := Nat.mul_le_mul_right k ht
            omega⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hmod
          have h1 : 4 * (x.val % k) = 4 * q := by
            rw [← Nat.mul_mod_mul_left, ← h4k, hmod, hq, hd_eq]
          have hxk : x.val % k = q := by omega
          refine ⟨⟨x.val / k, by
            have hlt : x.val < 4 * k := by have := x.isLt; omega
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)⟩, ?_⟩
          apply Fin.ext
          dsimp
          have := Nat.div_add_mod x.val k
          rw [hxk] at this
          linarith
        · rintro ⟨t, rfl⟩
          dsimp
          rw [hq, hd_eq, h4k, Nat.mul_mod_mul_left, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq_lt]
      rw [hset, Finset.card_image_of_injective]
      · simp
      · intro t₁ t₂ heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        have : t₁.val = t₂.val := by nlinarith
        exact Fin.ext this
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hmod
    apply hdvd
    have h1 : d ∣ p - 1 := Nat.gcd_dvd_right 4 (p - 1)
    have h2 : d ∣ 4 := Nat.gcd_dvd_left 4 (p - 1)
    have hdiv := Nat.div_add_mod (4 * x.val) (p - 1)
    rw [hmod] at hdiv
    have h3 : d ∣ (p - 1) * (4 * x.val / (p - 1)) := dvd_mul_of_dvd_left h1 _
    have h4 : d ∣ 4 * x.val := dvd_mul_of_dvd_left h2 _
    have h4' : d ∣ (p - 1) * (4 * x.val / (p - 1)) + y.val := by rw [hdiv]; exact h4
    exact (Nat.dvd_add_right h3).mp h4'

/-- Main Stepanov Weil-type bound for rho(p, N) = #{F0(a,t) = N mod p}. -/
theorem stepanov_rho_bound {p N : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (6 * 577 * N)) :
    |(rhoCount p N : ℝ) - (p : ℝ)| ≤ 1000 * Real.sqrt (p : ℝ) := by
  by_cases hsmall : p < 1600
  · have hle : rhoCount p N ≤ 4 * p := rhoCount_le_four_mul hp N
    have hleR : (rhoCount p N : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast hle
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
    have hsqrt_le : (p : ℝ) ≤ 40 * Real.sqrt (p : ℝ) := by
      have hp_lt : (p : ℝ) ≤ 40 ^ 2 := by
        have : p ≤ 1600 := hsmall.le
        norm_num
        exact_mod_cast this
      have h1 : Real.sqrt (p : ℝ) ≤ 40 := by
        rw [Real.sqrt_le_left (by norm_num)]
        exact hp_lt
      nlinarith [Real.mul_self_sqrt hp_nn, Real.sqrt_nonneg (p : ℝ)]
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ (rhoCount p N : ℝ) by positivity]
  · push Not at hsmall
    haveI : Fact p.Prime := ⟨hp⟩
    have hp5 : 5 ≤ p := by omega
    have hc6577 : Nat.Coprime p (6 * 577) := hcop.coprime_mul_right_right
    have hNcop : Nat.Coprime p N := hcop.coprime_mul_left_right
    have hN0 : (N : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hp.coprime_iff_not_dvd.mp hNcop
    have h36 : (36 : ZMod p) ≠ 0 := by
      change ((36 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have h6 : p ∣ 6 * 6 := by simpa using hdvd
      have hp6 : p ∣ 6 := (hp.dvd_mul.mp h6).elim id id
      exact hp.not_dvd_one (hc6577.symm ▸ Nat.dvd_gcd (hp6.trans (dvd_mul_right 6 577)) (dvd_refl p))
    set d := Nat.gcd 4 (p - 1)
    set k := (p - 1) / d
    obtain ⟨hd, hdk, _⟩ := gcd_four_prime_sub_one hp hp5
    -- Identify rhoCount p N with ZMod p solutions
    let SolZ : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter (fun z => z.1 ^ 4 + (z.2 * (z.1 + 6 * z.2)) ^ 2 = (N : ZMod p))
    have hrho_eq : rhoCount p N = SolZ.card := by
      unfold rhoCount
      refine Finset.card_bij (fun z _ => ((z.1 : ZMod p), (z.2 : ZMod p))) ?_ ?_ ?_
      · intro z hz
        obtain ⟨_, hmod⟩ := Finset.mem_filter.mp hz
        have hcast : ((F0Nat z.1 z.2 : ℕ) : ZMod p) = (N : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold F0Nat at hcast
        simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hcast
      · intro z hz w hw heq
        have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
        have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
        have h1a := Finset.mem_range.mp h1.1
        have h1b := Finset.mem_range.mp h1.2
        have h2a := Finset.mem_range.mp h2.1
        have h2b := Finset.mem_range.mp h2.2
        have e1 := congrArg (fun x : ZMod p × ZMod p => x.1.val) heq
        have e2 := congrArg (fun x : ZMod p × ZMod p => x.2.val) heq
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h2a,
          Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2b] at e1 e2
        exact Prod.ext e1 e2
      · intro z hz
        have heq := (Finset.mem_filter.mp hz).2
        refine ⟨(z.1.val, z.2.val), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (ZMod.val_lt _), Finset.mem_range.mpr (ZMod.val_lt _)⟩, ?_⟩
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
          unfold F0Nat
          simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
            ZMod.natCast_zmod_val] using heq
        · exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
    -- Split SolZ into z.1 = 0 and z.1 != 0
    let Sol0 := SolZ.filter (fun z => z.1 = 0)
    let Sol1 := SolZ.filter (fun z => z.1 ≠ 0)
    have hsplit : SolZ.card = Sol0.card + Sol1.card := by
      simp only [Sol0, Sol1, Finset.card_filter, ← Finset.sum_add_distrib]
      symm
      calc
        ∑ z ∈ SolZ, ((if z.1 = 0 then 1 else 0) + (if z.1 ≠ 0 then 1 else 0))
          = ∑ _z ∈ SolZ, 1 := Finset.sum_congr rfl fun z _ => by by_cases h : z.1 = 0 <;> simp [h]
        _ = SolZ.card := by simp
    have hSol0_le : Sol0.card ≤ 4 := by
      let Q : Polynomial (ZMod p) := C 36 * X ^ 4 - C (N : ZMod p)
      have hQdeg : Q.natDegree = 4 := by
        have h4 : (C 36 * X ^ 4 : Polynomial (ZMod p)).natDegree = 4 := by
          rw [natDegree_C_mul h36, natDegree_X_pow]
        have hlt : (C (-(N : ZMod p)) : Polynomial (ZMod p)).natDegree < 4 := by
          rw [natDegree_C]; omega
        have hlt' : (C (-(N : ZMod p)) : Polynomial (ZMod p)).natDegree <
            (C 36 * X ^ 4 : Polynomial (ZMod p)).natDegree := by
          rw [h4]; exact hlt
        rw [show Q = C 36 * X ^ 4 + C (-(N : ZMod p)) by simp [Q, sub_eq_add_neg]]
        rw [natDegree_add_eq_left_of_natDegree_lt hlt', h4]
      have hQne : Q ≠ 0 := by intro h; simp [h] at hQdeg
      refine le_trans (b := Q.roots.toFinset.card) ?_
        (Q.roots.toFinset_card_le.trans ((card_roots' Q).trans hQdeg.le))
      refine Finset.card_le_card_of_injOn (fun z => z.2) ?_ ?_
      · intro z hz
        obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz
        have heq := (Finset.mem_filter.mp hzS).2
        rw [hz0] at heq
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQne, IsRoot]
        simp only [Q, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        have : 36 * z.2 ^ 4 = (N : ZMod p) := by linear_combination heq
        rw [this, sub_self]
      · intro z hz w hw h
        exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm) h
    -- Express Sol1.card as d * (Sc N⁻¹).card
    let Sc (c : ZMod p) : Finset (ZMod p) :=
      Finset.univ.filter (fun u : ZMod p => (fPoly p).eval u ≠ 0 ∧ (c * (fPoly p).eval u) ^ k = 1)
    have hSol1_eq : Sol1.card = d * (Sc (N : ZMod p)⁻¹).card := by
      let Pairs := ((Finset.univ : Finset (ZMod p)ˣ) ×ˢ (Finset.univ : Finset (ZMod p))).filter
        (fun au => (au.1 : ZMod p) ^ 4 * (fPoly p).eval au.2 = (N : ZMod p))
      have hbij1 : Sol1.card = Pairs.card := by
        refine Finset.card_bij
          (fun z hz => (Units.mk0 z.1 (Finset.mem_filter.mp hz).2, z.2 * z.1⁻¹))
          ?_ ?_ ?_
        · intro z hz
          obtain ⟨hzS, hne⟩ := Finset.mem_filter.mp hz
          have heq := (Finset.mem_filter.mp hzS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
          dsimp
          rw [eval_fPoly]
          have : z.1 ^ 4 * (1 + (z.2 * z.1⁻¹ * (1 + 6 * (z.2 * z.1⁻¹))) ^ 2) =
              z.1 ^ 4 + (z.2 * (z.1 + 6 * z.2)) ^ 2 := by
            field_simp [hne]
          rw [this, heq]
        · intro z hz w hw heq
          have h1 : z.1 = w.1 := congrArg (fun x : (ZMod p)ˣ × ZMod p => (x.1 : ZMod p)) heq
          have h2 : z.2 * z.1⁻¹ = w.2 * w.1⁻¹ := congrArg Prod.snd heq
          have hne := (Finset.mem_filter.mp hz).2
          rw [h1] at h2 hne
          have hz2 : z.2 = w.2 := mul_right_cancel₀ (inv_ne_zero hne) h2
          exact Prod.ext h1 hz2
        · intro au hau
          have heq := (Finset.mem_filter.mp hau).2
          refine ⟨((au.1 : ZMod p), (au.1 : ZMod p) * au.2), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, au.1.ne_zero⟩
            rw [← heq, eval_fPoly]
            ring
          · refine Prod.ext (Units.ext rfl) ?_
            dsimp
            rw [mul_comm (au.1 : ZMod p) au.2, mul_assoc, mul_inv_cancel₀ au.1.ne_zero, mul_one]
      rw [hbij1]
      have hfib_sum : Pairs.card = ∑ u : ZMod p, (Pairs.filter (fun au => au.2 = u)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hfib_sum]
      have hfib (u : ZMod p) :
          (Pairs.filter (fun au => au.2 = u)).card = if u ∈ Sc (N : ZMod p)⁻¹ then d else 0 := by
        by_cases hfu : (fPoly p).eval u = 0
        · have hnot : u ∉ Sc (N : ZMod p)⁻¹ := by simp [Sc, hfu]
          rw [if_neg hnot, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro au hau heq
          have hp := (Finset.mem_filter.mp hau).2
          rw [heq, hfu, mul_zero] at hp
          exact hN0 hp.symm
        · let w : (ZMod p)ˣ := Units.mk0 ((N : ZMod p) * ((fPoly p).eval u)⁻¹)
            (mul_ne_zero hN0 (inv_ne_zero hfu))
          have hcard_u : (Pairs.filter (fun au => au.2 = u)).card =
              ((Finset.univ : Finset (ZMod p)ˣ).filter (fun a => a ^ 4 = w)).card := by
            refine Finset.card_bij (fun au _ => au.1) ?_ ?_ ?_
            · intro au hau
              obtain ⟨hauP, hau2⟩ := Finset.mem_filter.mp hau
              have heq := (Finset.mem_filter.mp hauP).2
              rw [hau2] at heq
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              apply Units.ext
              simp only [Units.val_pow_eq_pow_val, w, Units.val_mk0]
              rw [← heq, mul_assoc, mul_inv_cancel₀ hfu, mul_one]
            · intro au₁ hau₁ au₂ hau₂ heq
              exact Prod.ext heq ((Finset.mem_filter.mp hau₁).2.trans (Finset.mem_filter.mp hau₂).2.symm)
            · intro a ha
              refine ⟨(a, u), ?_, rfl⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩, rfl⟩
              have ha4 := congrArg Units.val (Finset.mem_filter.mp ha).2
              simp only [Units.val_pow_eq_pow_val, w, Units.val_mk0] at ha4
              rw [ha4, mul_assoc, inv_mul_cancel₀ hfu, mul_one]
          rw [hcard_u, units_pow_four_card hp5 w]
          have hiff : w ^ k = 1 ↔ u ∈ Sc (N : ZMod p)⁻¹ := by
            simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and,
              ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one, w, Units.val_mk0]
            have hinv : ((N : ZMod p)⁻¹ * (fPoly p).eval u) =
                ((N : ZMod p) * ((fPoly p).eval u)⁻¹)⁻¹ := by
              rw [mul_inv, inv_inv, mul_comm]
            rw [hinv, inv_pow, inv_eq_one]
            exact ⟨fun h => ⟨hfu, h⟩, fun h => h.2⟩
          change (if w ^ k = 1 then d else 0) = if u ∈ Sc (N : ZMod p)⁻¹ then d else 0
          simp only [hiff]
      simp_rw [hfib]
      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
      congr 1
      have hfilt : Finset.univ.filter (fun u : ZMod p => u ∈ Sc (N : ZMod p)⁻¹) =
          Sc (N : ZMod p)⁻¹ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt]
    -- Partition {fPoly.eval u != 0} into d cosets using a generator g of (ZMod p)ˣ
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hcardU : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
    have hSc_upper (c : ZMod p) (hc0 : c ≠ 0) :
        ((Sc c).card : ℝ) ≤ (p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ) :=
      stepanov_coset_upper hsmall hc6577 hd hdk c hc0
    have hdpos : 0 < d := by rcases hd with hd2 | hd4 <;> dsimp [d] <;> omega
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      have hdk' : d * k = p - 1 := hdk
      rw [hk0, mul_zero] at hdk'
      omega
    -- Identify Sc (N⁻¹) with Sc (g ^ j₀) for some j₀ : Fin d
    let NinvU : (ZMod p)ˣ := Units.mk0 (N : ZMod p)⁻¹ (inv_ne_zero hN0)
    obtain ⟨nN, hnN⟩ := Subgroup.mem_zpowers_iff.mp (hg NinvU)
    let j₀ : Fin d := ⟨(nN % (d : ℤ)).toNat, by
      have hnn := Int.emod_nonneg nN (by omega : (d : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos nN (by omega : (0 : ℤ) < (d : ℤ))
      omega⟩
    have hSc_N_eq : Sc (N : ZMod p)⁻¹ = Sc ((g ^ j₀.val : (ZMod p)ˣ) : ZMod p) := by
      ext u
      simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hfu => ?_
      have hdiff : ((N : ZMod p)⁻¹) ^ k = (((g ^ j₀.val : (ZMod p)ˣ) : ZMod p)) ^ k := by
        have h1 : NinvU ^ k = (g ^ j₀.val) ^ k := by
          rw [← hnN, ← zpow_natCast, ← zpow_mul, ← zpow_natCast (g ^ j₀.val),
            ← zpow_natCast g, ← zpow_mul]
          have hdiv : (d : ℤ) ∣ nN - (j₀.val : ℤ) := by
            have hj : (j₀.val : ℤ) = nN % (d : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg nN (by omega : (d : ℤ) ≠ 0))
            rw [hj]
            exact ⟨nN / (d : ℤ), by linarith [Int.mul_ediv_add_emod nN (d : ℤ)]⟩
          obtain ⟨q, hq⟩ := hdiv
          have heq : nN * (k : ℤ) = (j₀.val : ℤ) * (k : ℤ) + ((p - 1 : ℕ) : ℤ) * q := by
            have hdkZ : (d : ℤ) * (k : ℤ) = ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hdk
            calc
              nN * (k : ℤ) = ((j₀.val : ℤ) + (d : ℤ) * q) * (k : ℤ) := by
                congr 1; linarith
              _ = (j₀.val : ℤ) * (k : ℤ) + ((d : ℤ) * (k : ℤ)) * q := by ring
              _ = (j₀.val : ℤ) * (k : ℤ) + ((p - 1 : ℕ) : ℤ) * q := by rw [hdkZ]
          have hgq : g ^ (((p - 1 : ℕ) : ℤ) * q) = 1 := by
            rw [← hord, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
          rw [heq, zpow_add, hgq, mul_one]
        simpa [NinvU] using congrArg Units.val h1
      rw [mul_pow, mul_pow, hdiff]
    -- Count union of the d cosets Sc (g^j)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)) : Set (Fin d))
        (fun j => Sc ((g ^ j.val : (ZMod p)ˣ) : ZMod p)) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨_, hfu, h1⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hu₂
      have h1' : (((g ^ j₁.val : (ZMod p)ˣ) : ZMod p) ^ k) * ((fPoly p).eval u) ^ k = 1 := by
        rwa [mul_pow] at h1
      have h2' : (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) ^ k) * ((fPoly p).eval u) ^ k = 1 := by
        rwa [mul_pow] at h2
      have hfk : ((fPoly p).eval u) ^ k ≠ 0 := pow_ne_zero k hfu
      have heq_g : (((g ^ j₁.val : (ZMod p)ˣ) : ZMod p) ^ k) =
          (((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) ^ k) :=
        mul_right_cancel₀ hfk (h1'.trans h2'.symm)
      have heq_U : g ^ (j₁.val * k) = g ^ (j₂.val * k) := by
        apply Units.ext
        simpa [pow_mul] using heq_g
      have hcong := (pow_eq_pow_iff_modEq (x := g)).mp heq_U
      rw [hord, ← hdk] at hcong
      have hcong' : j₁.val % d = j₂.val % d := by
        change (j₁.val * k) % (d * k) = (j₂.val * k) % (d * k) at hcong
        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hcong
        exact Nat.eq_of_mul_eq_mul_right hkpos hcong
      rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hcong'
      exact hne (Fin.ext hcong')
    have hunion : (Finset.univ : Finset (Fin d)).biUnion
        (fun j => Sc ((g ^ j.val : (ZMod p)ˣ) : ZMod p)) =
        Finset.univ.filter (fun u : ZMod p => (fPoly p).eval u ≠ 0) := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sc, Finset.mem_filter]
      constructor
      · rintro ⟨_, hfu, _⟩; exact hfu
      · intro hfu
        let fuU : (ZMod p)ˣ := Units.mk0 ((fPoly p).eval u) hfu
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg fuU)
        let j : Fin d := ⟨((-n) % (d : ℤ)).toNat, by
          have hnn := Int.emod_nonneg (-n) (by omega : (d : ℤ) ≠ 0)
          have hlt := Int.emod_lt_of_pos (-n) (by omega : (0 : ℤ) < (d : ℤ))
          omega⟩
        refine ⟨j, hfu, ?_⟩
        have hj : (j.val : ℤ) = (-n) % (d : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (-n) (by omega : (d : ℤ) ≠ 0))
        have hdvd_d : (d : ℤ) ∣ (j.val : ℤ) + n := by
          rw [hj]
          refine ⟨-((-n) / (d : ℤ)), ?_⟩
          linarith [Int.mul_ediv_add_emod (-n) (d : ℤ)]
        obtain ⟨q, hq⟩ := hdvd_d
        have hU1 : ((g ^ j.val) * fuU) ^ k = 1 := by
          have hmul_g : (g ^ j.val) * fuU = g ^ ((j.val : ℤ) + n) := by
            rw [← hn, ← zpow_natCast g, ← zpow_add]
          rw [hmul_g, ← zpow_natCast, ← zpow_mul, hq]
          have hdkZ : (d : ℤ) * (k : ℤ) = ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hdk
          rw [show (d : ℤ) * q * (k : ℤ) = ((p - 1 : ℕ) : ℤ) * q by
                calc (d : ℤ) * q * (k : ℤ) = ((d : ℤ) * (k : ℤ)) * q := by ring
                  _ = ((p - 1 : ℕ) : ℤ) * q := by rw [hdkZ],
            ← hord, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
        simpa [fuU] using congrArg Units.val hU1
    have hsum_cosets :
        (∑ j : Fin d, (Sc ((g ^ j.val : (ZMod p)ˣ) : ZMod p)).card) =
        (Finset.univ.filter (fun u : ZMod p => (fPoly p).eval u ≠ 0)).card := by
      rw [← Finset.card_biUnion hdisj, hunion]
    have hzeros_le : (Finset.univ.filter (fun u : ZMod p => (fPoly p).eval u = 0)).card ≤ 4 := by
      refine le_trans (b := (fPoly p).roots.toFinset.card) ?_
        ((fPoly p).roots.toFinset_card_le.trans
          ((card_roots' (fPoly p)).trans (natDegree_fPoly hc6577).le))
      refine Finset.card_le_card fun u hu => ?_
      rw [Multiset.mem_toFinset, mem_roots (fPoly_ne_zero hc6577), IsRoot]
      exact (Finset.mem_filter.mp hu).2
    have hnonzeros_ge : p - 4 ≤
        (Finset.univ.filter (fun u : ZMod p => (fPoly p).eval u ≠ 0)).card := by
      have htot : (Finset.univ.filter (fun u : ZMod p => (fPoly p).eval u = 0)).card +
          (Finset.univ.filter (fun u : ZMod p => (fPoly p).eval u ≠ 0)).card = p := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        calc
          ∑ u : ZMod p, ((if (fPoly p).eval u = 0 then 1 else 0) +
              (if (fPoly p).eval u ≠ 0 then 1 else 0))
            = ∑ _u : ZMod p, 1 := Finset.sum_congr rfl fun u _ => by
                by_cases h : (fPoly p).eval u = 0 <;> simp [h]
          _ = p := by simp [ZMod.card]
      omega
    -- Combine upper and lower bounds in ℝ
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hd_le4 : (d : ℝ) ≤ 4 := by
      have : d ≤ 4 := by rcases hd with hd2 | hd4 <;> dsimp [d] <;> omega
      exact_mod_cast this
    have hsqrt_ge : (40 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hsmall
    have hupper_N : ((Sc (N : ZMod p)⁻¹).card : ℝ) ≤
        (p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ) :=
      hSc_upper (N : ZMod p)⁻¹ (inv_ne_zero hN0)
    have hsum_other :
        (∑ j ∈ (Finset.univ : Finset (Fin d)).erase j₀,
          ((Sc ((g ^ j.val : (ZMod p)ˣ) : ZMod p)).card : ℝ)) ≤
        ((d : ℝ) - 1) * ((p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ)) := by
      calc
        _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin d)).erase j₀,
              ((p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ)) :=
          Finset.sum_le_sum fun j _ => hSc_upper _ (g ^ j.val).ne_zero
        _ = (((Finset.univ : Finset (Fin d)).erase j₀).card : ℝ) *
              ((p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((d : ℝ) - 1) * ((p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ)) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hsum_R :
        ((Sc (N : ZMod p)⁻¹).card : ℝ) +
          (∑ j ∈ (Finset.univ : Finset (Fin d)).erase j₀,
            ((Sc ((g ^ j.val : (ZMod p)ˣ) : ZMod p)).card : ℝ)) ≥ (p : ℝ) - 4 := by
      rw [hSc_N_eq]
      have hsplit_j := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun j => ((Sc ((g ^ j.val : (ZMod p)ˣ) : ZMod p)).card : ℝ)) (Finset.mem_univ j₀)
      rw [hsplit_j, ← Nat.cast_sum, hsum_cosets]
      have hge : (p : ℝ) - 4 ≤ ((p - 4 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      exact hge.trans (by exact_mod_cast hnonzeros_ge)
    have hlower_N : (p : ℝ) / (d : ℝ) - 4 - ((d : ℝ) - 1) * (240 / (d : ℝ)) * Real.sqrt (p : ℝ) ≤
        ((Sc (N : ZMod p)⁻¹).card : ℝ) := by
      have h1 : ((d : ℝ) - 1) * ((p : ℝ) / (d : ℝ)) = (p : ℝ) - (p : ℝ) / (d : ℝ) := by
        field_simp [hd_pos.ne']
      nlinarith
    have hrho_real : (rhoCount p N : ℝ) = (Sol0.card : ℝ) + (d : ℝ) * ((Sc (N : ZMod p)⁻¹).card : ℝ) := by
      rw [hrho_eq, hsplit, hSol1_eq]
      push_cast
      ring
    have hSol0_R : (Sol0.card : ℝ) ≤ 4 := by exact_mod_cast hSol0_le
    have hSol0_nn : (0 : ℝ) ≤ (Sol0.card : ℝ) := by positivity
    have hd_mul_div : (d : ℝ) * ((p : ℝ) / (d : ℝ)) = (p : ℝ) := mul_div_cancel₀ _ hd_pos.ne'
    have hd_mul_240 : (d : ℝ) * (240 / (d : ℝ)) = 240 := mul_div_cancel₀ _ hd_pos.ne'
    rw [abs_le]
    constructor
    · have hmul_lo := mul_le_mul_of_nonneg_left hlower_N hd_pos.le
      have hmul_lo' : (p : ℝ) - 4 * (d : ℝ) - 240 * ((d : ℝ) - 1) * Real.sqrt (p : ℝ) ≤
          (d : ℝ) * ((Sc (N : ZMod p)⁻¹).card : ℝ) := by
        have hlhs : (d : ℝ) * ((p : ℝ) / (d : ℝ) - 4 - ((d : ℝ) - 1) * (240 / (d : ℝ)) * Real.sqrt (p : ℝ)) =
            (p : ℝ) - 4 * (d : ℝ) - 240 * ((d : ℝ) - 1) * Real.sqrt (p : ℝ) := by
          field_simp [hd_pos.ne']
        linarith
      nlinarith [hd_le4, hsqrt_ge, hSol0_nn, hrho_real]
    · have hmul_hi := mul_le_mul_of_nonneg_left hupper_N hd_pos.le
      have hmul_hi' : (d : ℝ) * ((Sc (N : ZMod p)⁻¹).card : ℝ) ≤
          (p : ℝ) + 240 * Real.sqrt (p : ℝ) := by
        have hrhs : (d : ℝ) * ((p : ℝ) / (d : ℝ) + (240 / (d : ℝ)) * Real.sqrt (p : ℝ)) =
            (p : ℝ) + 240 * Real.sqrt (p : ℝ) := by
          field_simp [hd_pos.ne']
        linarith
      nlinarith [hd_le4, hsqrt_ge, hSol0_R, hrho_real]

end SunLargeProj

