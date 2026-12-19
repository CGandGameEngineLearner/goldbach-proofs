import Conjectures.Goldbach.EisensteinInertPrime
import Conjectures.Goldbach.EisensteinPrimeNormCriterion
import Conjectures.Goldbach.EisensteinBinaryCounterexample3Part109
import Conjectures.Goldbach.EisensteinBinaryCounterexample3Part121

/-!
# The boundary of binary and ternary Eisenstein Goldbach

Oliver Knill, *Goldbach for Gaussian, Hurwitz, Octavian and Eisenstein primes*,
arXiv:1606.05958, §5, states the binary conjecture and the odd height-four split.
The positive-coordinate ternary statement is the project's analogue.

The imported inert-prime, norm-criterion and ghost theorems are credited to
parabox11, shiji-zuo and laoshucike in the project archives (PRs #8489, #8503,
#8504 and #8505). The first ghost uses wwwllz's norm dichotomy (PR #8498).
-/

namespace EisensteinSector

abbrev E := QuadraticAlgebra ℤ (-1) 1

def Q (k x : ℕ) : ℕ := x * x + k * x + k * k

def column (k : ℕ) : Set ℕ := {x | 0 < x ∧ (Q k x).Prime}

def vec (k x : ℕ) : E := ⟨(k : ℤ), (x : ℤ)⟩

theorem prime_iff_norm_prime {z : E} (hre : 0 < z.re) (him : 0 < z.im) :
    Prime z ↔ z.norm.natAbs.Prime := by
  rw [Conjectures.Goldbach.EisensteinPrimeNormCriterion]
  refine or_iff_left ?_
  rintro ⟨p, hp, hmod, hnorm⟩
  have hpE := Conjectures.Goldbach.EisensteinInertPrime p hp hmod
  have hdiv : (p : E) ∣ z * star z := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_pow, map_natCast]
    exact ⟨(p : E), by ring⟩
  have hdz : (p : E) ∣ z := by
    rcases hpE.dvd_or_dvd hdiv with h | ⟨w, hw⟩
    · exact h
    · exact ⟨star w, by simpa [mul_comm] using congrArg star hw⟩
  obtain ⟨w, hw⟩ := hdz
  have hpr : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hwr : 0 < w.re := by
    have h := congrArg QuadraticAlgebra.re hw
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      zero_mul, mul_zero, add_zero] at h
    by_contra! hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos hpr.le hneg]
  have hwi : 0 < w.im := by
    have h := congrArg QuadraticAlgebra.im hw
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      zero_mul, mul_zero, add_zero] at h
    by_contra! hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos hpr.le hneg]
  have hnw : 1 < w.norm := by
    rw [QuadraticAlgebra.norm_def]
    nlinarith [mul_pos hwr hwr, mul_pos hwi hwi, mul_pos hwr hwi]
  have hn := congrArg QuadraticAlgebra.norm hw
  rw [hnorm, map_mul, QuadraticAlgebra.norm_natCast] at hn
  nlinarith only [hn, mul_pos (sq_pos_of_pos hpr) (show 0 < w.norm - 1 by linarith)]

theorem norm_vec (k x : ℕ) : (vec k x).norm = (Q k x : ℤ) := by
  simp [Q, vec, QuadraticAlgebra.norm_def]
  ring

theorem prime_vec {k x : ℕ} (hk : 0 < k) (hx : 0 < x) : Prime (vec k x) ↔ (Q k x).Prime := by
  have hr : (0 : ℤ) < k := by exact_mod_cast hk
  have hi : (0 : ℤ) < x := by exact_mod_cast hx
  rw [prime_iff_norm_prime (z := vec k x) hr hi, norm_vec, Int.natAbs_natCast]

theorem as_vec {z : E} (hp : Prime z) (hre : 0 < z.re) (him : 0 < z.im) :
    ∃ k x : ℕ, 0 < k ∧ x ∈ column k ∧ z = vec k x := by
  have ek : ((z.re.toNat : ℕ) : ℤ) = z.re := Int.toNat_of_nonneg hre.le
  have ex : ((z.im.toNat : ℕ) : ℤ) = z.im := Int.toNat_of_nonneg him.le
  have hr : 0 < z.re.toNat := by omega
  have hi : 0 < z.im.toNat := by omega
  have he : z = vec z.re.toNat z.im.toNat := by ext <;> simp [vec, ek, ex]
  exact ⟨_, _, hr, ⟨hi, (prime_vec hr hi).mp (he ▸ hp)⟩, he⟩

theorem vec_add (k x j y : ℕ) : vec k x + vec j y = vec (k + j) (x + y) := by
  ext <;> simp [vec]

def two (a b : ℤ) : Prop := ∃ p q : E, Prime p ∧ Prime q ∧
  0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ p + q = ⟨a, b⟩

def three (a b : ℤ) : Prop := ∃ p q r : E, Prime p ∧ Prime q ∧ Prime r ∧
  0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ 0 < r.re ∧ 0 < r.im ∧ p + q + r = ⟨a, b⟩

theorem two_iff_columns (a b : ℕ) : two a b ↔
    ∃ i j x y : ℕ, 0 < i ∧ 0 < j ∧ x ∈ column i ∧ y ∈ column j ∧ i + j = a ∧ x + y = b := by
  constructor
  · rintro ⟨p, q, hp, hq, hpr, hpi, hqr, hqi, he⟩
    obtain ⟨i, x, hi, hx, rfl⟩ := as_vec hp hpr hpi
    obtain ⟨j, y, hj, hy, rfl⟩ := as_vec hq hqr hqi
    rw [vec_add] at he
    have hr : ((i + j : ℕ) : ℤ) = (a : ℤ) := congrArg QuadraticAlgebra.re he
    have him : ((x + y : ℕ) : ℤ) = (b : ℤ) := congrArg QuadraticAlgebra.im he
    exact ⟨i, j, x, y, hi, hj, hx, hy, by exact_mod_cast hr, by exact_mod_cast him⟩
  · rintro ⟨i, j, x, y, hi, hj, hx, hy, rfl, rfl⟩
    exact ⟨vec i x, vec j y, (prime_vec hi hx.1).mpr hx.2, (prime_vec hj hy.1).mpr hy.2,
      by dsimp [vec]; exact_mod_cast hi, by dsimp [vec]; exact_mod_cast hx.1, by dsimp [vec]; exact_mod_cast hj, by dsimp [vec]; exact_mod_cast hy.1, vec_add ..⟩

theorem three_iff_columns (a b : ℕ) : three a b ↔
    ∃ i j k x y z : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ x ∈ column i ∧ y ∈ column j ∧ z ∈ column k ∧
      i + j + k = a ∧ x + y + z = b := by
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, hpr, hpi, hqr, hqi, hrr, hri, he⟩
    obtain ⟨i, x, hi, hx, rfl⟩ := as_vec hp hpr hpi
    obtain ⟨j, y, hj, hy, rfl⟩ := as_vec hq hqr hqi
    obtain ⟨k, z, hk, hz, rfl⟩ := as_vec hr hrr hri
    rw [vec_add, vec_add] at he
    have h₁ : ((i + j + k : ℕ) : ℤ) = (a : ℤ) := congrArg QuadraticAlgebra.re he
    have h₂ : ((x + y + z : ℕ) : ℤ) = (b : ℤ) := congrArg QuadraticAlgebra.im he
    exact ⟨i,j,k,x,y,z,hi,hj,hk,hx,hy,hz,by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  · rintro ⟨i,j,k,x,y,z,hi,hj,hk,hx,hy,hz,rfl,rfl⟩
    exact ⟨vec i x, vec j y, vec k z, (prime_vec hi hx.1).mpr hx.2, (prime_vec hj hy.1).mpr hy.2,
      (prime_vec hk hz.1).mpr hz.2, by dsimp [vec]; exact_mod_cast hi, by dsimp [vec]; exact_mod_cast hx.1,
      by dsimp [vec]; exact_mod_cast hj, by dsimp [vec]; exact_mod_cast hy.1, by dsimp [vec]; exact_mod_cast hk, by dsimp [vec]; exact_mod_cast hz.1,
      by rw [vec_add, vec_add]; rfl⟩

theorem coprime_coordinates {k x : ℕ} (hk : 0 < k) (hx : x ∈ column k) : k.Coprime x := by
  by_contra h
  obtain ⟨p,hp,hk',hx'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hd : p ∣ Q k x := dvd_add (dvd_add (dvd_mul_of_dvd_left hx' _) (dvd_mul_of_dvd_left hk' _))
    (dvd_mul_of_dvd_left hk' _)
  have he := (Nat.prime_dvd_prime_iff_eq hp hx.2).mp hd
  have hpk := Nat.le_of_dvd hk hk'
  have hpos := Nat.mul_pos hx.1 hx.1
  have hkk := Nat.le_mul_self k
  unfold Q at he
  omega

theorem ramified_iff_equal_mod_three {k x : ℕ} (hk : 0 < k) (hx : x ∈ column k) :
    k % 3 = x % 3 ↔ k = 1 ∧ x = 1 := by
  constructor
  · intro h
    have hmod := (ZMod.natCast_eq_natCast_iff' k x 3).mpr h
    have hz : (Q k x : ZMod 3) = 0 := by
      push_cast [Q]
      rw [hmod]
      have h₃ : (3 : ZMod 3) = 0 := by decide
      linear_combination ((x : ZMod 3)^2)*h₃
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx.2).mp
      ((ZMod.natCast_eq_zero_iff ..).mp hz)
    unfold Q at he
    have hsmall (v : ℕ) (hv : v*v ≤ 3) : v ≤ 1 := by
      by_contra! hlarge
      have htwo : 2 ≤ v := by omega
      have := Nat.mul_le_mul htwo htwo
      omega
    have hxpos := hx.1
    have hks := hsmall k (by omega)
    have hxs := hsmall x (by omega)
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

/-! The project boundary rows. -/

def Binary : Prop := ∀ a b : ℤ, 4 ≤ a → 4 ≤ b → two a b

def Ternary : Prop := ∀ a b : ℤ, 3 ≤ a → 3 ≤ b → three a b

def sum2 (i j b : ℕ) : Prop := ∃ x y : ℕ, x ∈ column i ∧ y ∈ column j ∧ x + y = b

def sum3 (i j k b : ℕ) : Prop := ∃ x y z : ℕ,
  x ∈ column i ∧ y ∈ column j ∧ z ∈ column k ∧ x + y + z = b

theorem binary_four (b : ℕ) : two 4 b ↔ sum2 1 3 b ∨ sum2 2 2 b := by
  constructor
  · intro h
    obtain ⟨i,j,x,y,hi,hj,hx,hy,hr,hs⟩ := (two_iff_columns 4 b).mp h
    have hc : (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 1) := by omega
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨x, y, hx, hy, hs⟩
    · exact Or.inr ⟨x, y, hx, hy, hs⟩
    · exact Or.inl ⟨y, x, hy, hx, by omega⟩
  · rintro (⟨x,y,hx,hy,hs⟩ | ⟨x,y,hx,hy,hs⟩)
    · exact (two_iff_columns 4 b).mpr ⟨1,3,x,y,by decide,by decide,hx,hy,rfl,hs⟩
    · exact (two_iff_columns 4 b).mpr ⟨2,2,x,y,by decide,by decide,hx,hy,rfl,hs⟩

theorem ternary_three (b : ℕ) : three 3 b ↔ sum3 1 1 1 b := by
  constructor
  · intro h
    obtain ⟨i,j,k,x,y,z,hi,hj,hk,hx,hy,hz,hr,hs⟩ := (three_iff_columns 3 b).mp h
    have : i = 1 := by omega
    have : j = 1 := by omega
    have : k = 1 := by omega
    subst_vars
    exact ⟨x,y,z,hx,hy,hz,rfl⟩
  · rintro ⟨x,y,z,hx,hy,hz,hs⟩
    exact (three_iff_columns 3 b).mpr ⟨1,1,1,x,y,z,by decide,by decide,by decide,hx,hy,hz,rfl,hs⟩

theorem ternary_four (b : ℕ) : three 4 b ↔ sum3 1 1 2 b := by
  constructor
  · intro h
    obtain ⟨i,j,k,x,y,z,hi,hj,hk,hx,hy,hz,hr,hs⟩ := (three_iff_columns 4 b).mp h
    have hc : (i = 1 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 1) := by omega
    rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨x,y,z,hx,hy,hz,hs⟩
    · exact ⟨x,z,y,hx,hz,hy,by omega⟩
    · exact ⟨z,y,x,hz,hy,hx,by omega⟩
  · rintro ⟨x,y,z,hx,hy,hz,hs⟩
    exact (three_iff_columns 4 b).mpr ⟨1,1,2,x,y,z,by decide,by decide,by decide,hx,hy,hz,rfl,hs⟩

theorem column_two_mod {x : ℕ} (hx : x ∈ column 2) : x % 2 = 1 := by
  by_contra hh
  have he : 2 ∣ x := by omega
  obtain ⟨j, rfl⟩ := he
  have hd : 2 ∣ Q 2 (2 * j) := ⟨2*j*j + 2*j + 2, by simp [Q]; ring⟩
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hx.2).mp hd
  simp [Q] at heq

theorem binary_four_odd (b : ℕ) (hb : b % 2 = 1) : two 4 b ↔ sum2 1 3 b := by
  rw [binary_four]
  apply or_iff_left
  rintro ⟨x,y,hx,hy,hxy⟩
  have h₁ := column_two_mod hx
  have h₂ := column_two_mod hy
  omega

theorem mixed_basis_of_binary (h : Binary) (b : ℕ) (hb : 4 ≤ b) (ho : b % 2 = 1) : sum2 1 3 b :=
  (binary_four_odd b ho).mp (h 4 b (by decide) (by exact_mod_cast hb))

theorem triple_basis_of_ternary (h : Ternary) (b : ℕ) (hb : 3 ≤ b) : sum3 1 1 1 b :=
  (ternary_three b).mp (h 3 b (by decide) (by exact_mod_cast hb))

/-- Translation by the ramified prime supplies the strictly interior ternary region. -/
theorem translate_ramified {a b : ℤ} (h : two a b) : three (a + 1) (b + 1) := by
  obtain ⟨p,q,hp,hq,hpr,hpi,hqr,hqi,he⟩ := h
  have hram : Prime (vec 1 1) := (prime_vec (by decide) (by decide)).mpr (by decide)
  exact ⟨p,q,vec 1 1,hp,hq,hram,hpr,hpi,hqr,hqi,by decide,by decide,
    by rw [he]; ext <;> simp [vec]⟩

theorem interior_ternary_of_binary (h : Binary) (a b : ℤ) (ha : 5 ≤ a) (hb : 5 ≤ b) : three a b := by
  simpa only [sub_add_cancel] using translate_ramified (h (a-1) (b-1) (by omega) (by omega))

/-- Deleting the ramified prime from these targets leads to the two binary exceptions,
each one coordinate below the binary cutoff. -/
theorem translated_ghosts : (three 4 110 ∧ ¬ two 3 109) ∧ (three 4 122 ∧ ¬ two 3 121) := by
  have h₂ : 2 ∈ column 1 := ⟨by decide, by decide⟩
  have h₃ : 3 ∈ column 1 := ⟨by decide, by decide⟩
  have h₁₅ : 15 ∈ column 1 := ⟨by decide, by norm_num [Q]⟩
  have h₁₀₅ : 105 ∈ column 2 := ⟨by decide, by norm_num [Q]⟩
  exact ⟨⟨(ternary_four 110).mpr ⟨2,3,105,h₂,h₃,h₁₀₅,rfl⟩,
      Conjectures.Goldbach.EisensteinBinaryCounterexample3Part109⟩,
    ⟨(ternary_four 122).mpr ⟨2,15,105,h₂,h₁₅,h₁₀₅,rfl⟩,
      Conjectures.Goldbach.EisensteinBinaryCounterexample3Part121⟩⟩

theorem q_comm (i u : ℕ) : Q i u = Q u i := by unfold Q; ring

private theorem column_flip {i u : ℕ} (hi : 0 < i) (hu : u ∈ column i) : i ∈ column u :=
  ⟨hi, (q_comm i u) ▸ hu.2⟩

theorem three_swap {a b : ℕ} (h : three a b) : three b a := by
  obtain ⟨i,j,k,x,y,z,hi,hj,hk,hx,hy,hz,h₁,h₂⟩ := (three_iff_columns a b).mp h
  exact (three_iff_columns b a).mpr ⟨x,y,z,i,j,k,hx.1,hy.1,hz.1,
    column_flip hi hx,column_flip hj hy,column_flip hk hz,h₂,h₁⟩

/-- A witness inside the full ternary region can use only unramified primes. -/
theorem interior_triple_without_ramified :
    ∃ p q r : E, Prime p ∧ Prime q ∧ Prime r ∧ 0 < p.re ∧ 0 < p.im ∧
      0 < q.re ∧ 0 < q.im ∧ 0 < r.re ∧ 0 < r.im ∧
      p ≠ vec 1 1 ∧ q ≠ vec 1 1 ∧ r ≠ vec 1 1 ∧ p + q + r = vec 6 9 := by
  have hp : Prime (vec 2 3) := (prime_vec (by decide) (by decide)).mpr (by decide)
  have hne : vec 2 3 ≠ vec 1 1 := by
    intro h
    have := congrArg QuadraticAlgebra.re h
    norm_num [vec] at this
  exact ⟨vec 2 3,vec 2 3,vec 2 3,hp,hp,hp,by decide,by decide,by decide,by decide,by decide,
    by decide,hne,hne,hne,by rw [vec_add,vec_add]⟩

/-! The exact frozen propositions. -/

/-- Frozen L-goldbach-eisenstein-binary-goldbach. SHA-256: c36d35754f4b7fce81652e412ab981ff2dec454ae12dd9d84cd51e9d4849600b. -/
def frozenBinary : Prop := by
    classical
    exact ∀ a b : ℤ, 4 ≤ a → 4 ≤ b →
      ∃ p q : QuadraticAlgebra ℤ (-1) 1, Prime p ∧ Prime q ∧
        0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ p + q = ⟨a, b⟩

/-- Frozen L-goldbach-eisenstein-ternary-goldbach. SHA-256: 798de7f4943e189fed87deeabd213001e4a5940957eaf8bc167ab8ed98b79954. -/
def frozenTernary : Prop := by
    classical
    exact ∀ a b : ℤ, 3 ≤ a → 3 ≤ b →
      ∃ p q r : QuadraticAlgebra ℤ (-1) 1, Prime p ∧ Prime q ∧ Prime r ∧
        0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ 0 < r.re ∧ 0 < r.im ∧
        p + q + r = ⟨a, b⟩

theorem two_swap {a b : ℕ} (h : two a b) : two b a := by
  obtain ⟨i,j,x,y,hi,hj,hx,hy,h₁,h₂⟩ := (two_iff_columns a b).mp h
  exact (two_iff_columns b a).mpr ⟨x,y,i,j,hx.1,hy.1,column_flip hi hx,column_flip hj hy,h₂,h₁⟩

/-- The project statements in the definitions above have exactly this interpretation. -/
theorem frozenBinary_iff : frozenBinary ↔ Binary := Iff.rfl
theorem frozenTernary_iff : frozenTernary ↔ Ternary := Iff.rfl

/-- The frozen binary problem separates into its interior and one symmetric boundary row. -/
theorem frozen_binary_iff_interior_and_strip : frozenBinary ↔
    (∀ a b : ℤ, 5 ≤ a → 5 ≤ b → two a b) ∧
      (∀ b : ℕ, 4 ≤ b → sum2 1 3 b ∨ sum2 2 2 b) := by
  rw [frozenBinary_iff]
  constructor
  · intro h
    exact ⟨fun a b ha hb => h a b (by omega) (by omega),
      fun b hb => (binary_four b).mp (h 4 b (by decide) (by exact_mod_cast hb))⟩
  · rintro ⟨hi,hs⟩ a b ha hb
    obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
    obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
    by_cases hA : A = 4
    · subst A
      exact (binary_four B).mpr (hs B (by omega))
    by_cases hB : B = 4
    · subst B
      exact two_swap ((binary_four A).mpr (hs A (by omega)))
    exact hi _ _ (by omega) (by omega)

/-- The frozen ternary problem separates into its interior and two symmetric boundary rows. -/
theorem frozen_ternary_iff_interior_and_strips : frozenTernary ↔
    (∀ a b : ℤ, 5 ≤ a → 5 ≤ b → three a b) ∧
      (∀ b : ℕ, 3 ≤ b → sum3 1 1 1 b) ∧ (∀ b : ℕ, 3 ≤ b → sum3 1 1 2 b) := by
  rw [frozenTernary_iff]
  constructor
  · intro h
    exact ⟨fun a b ha hb => h a b (by omega) (by omega),triple_basis_of_ternary h,
      fun b hb => (ternary_four b).mp (h 4 b (by decide) (by exact_mod_cast hb))⟩
  · rintro ⟨hi,h3,h4⟩ a b ha hb
    obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
    obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
    have hA : 3 ≤ A := by omega
    have hB : 3 ≤ B := by omega
    by_cases hA₃ : A = 3
    · subst A
      exact (ternary_three B).mpr (h3 B hB)
    by_cases hA₄ : A = 4
    · subst A
      exact (ternary_four B).mpr (h4 B hB)
    by_cases hB₃ : B = 3
    · subst B
      exact three_swap ((ternary_three A).mpr (h3 A hA))
    by_cases hB₄ : B = 4
    · subst B
      exact three_swap ((ternary_four A).mpr (h4 A hA))
    exact hi _ _ (by omega) (by omega)

/-- Translation by the ramified prime discharges the interior under the frozen binary hypothesis. -/
theorem frozen_ternary_iff_two_strips (h : frozenBinary) : frozenTernary ↔
    (∀ b : ℕ, 3 ≤ b → sum3 1 1 1 b) ∧ (∀ b : ℕ, 3 ≤ b → sum3 1 1 2 b) := by
  rw [frozen_ternary_iff_interior_and_strips]
  exact ⟨fun ht => ht.2,fun hs => ⟨interior_ternary_of_binary (frozenBinary_iff.mp h),hs⟩⟩

/-- The four exceptional targets in Knill's enhanced binary conjecture, §5. -/
def knillGhost (a b : ℤ) : Prop :=
  (a = 3 ∧ (b = 109 ∨ b = 121)) ∨ ((a = 109 ∨ a = 121) ∧ b = 3)

/-- Knill's enhanced binary conjecture, with both coordinates at least two
and its four exceptional targets omitted, implies the full frozen ternary statement. -/
theorem frozen_ternary_of_knill_enhanced
    (h : ∀ a b : ℤ, 2 ≤ a → 2 ≤ b → ¬ knillGhost a b → two a b) : frozenTernary := by
  apply frozenTernary_iff.mpr
  intro a b ha hb
  by_cases he : knillGhost (a-1) (b-1)
  · have h₁ : three (4 : ℤ) (110 : ℤ) := translated_ghosts.1.1
    have h₂ : three (4 : ℤ) (122 : ℤ) := translated_ghosts.2.1
    rcases he with ⟨ha', h | h⟩ | ⟨h | h, hb'⟩
    · simpa only [show a = 4 by omega, show b = 110 by omega] using h₁
    · simpa only [show a = 4 by omega, show b = 122 by omega] using h₂
    · simpa only [Nat.cast_ofNat, show a = 110 by omega, show b = 4 by omega] using
        three_swap (a := 4) (b := 110) h₁
    · simpa only [Nat.cast_ofNat, show a = 122 by omega, show b = 4 by omega] using
        three_swap (a := 4) (b := 122) h₂
  · simpa only [sub_add_cancel] using
      translate_ramified (h (a-1) (b-1) (by omega) (by omega) he)

end EisensteinSector
