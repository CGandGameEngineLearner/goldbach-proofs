import Lib.Analytic.QuadRayChar
import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.General.NumberTheory.CMFields
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.General.NumberTheory.TotallyRealBase

/-!
# Intrinsic CM host `F = k(√−δ)` and its cyclotomic tower `E_s = F(ζ_{q₁})`

Fix a totally real number field `k`, a multiple `q₀` of `18480 · rad(d_k) · f(k^ab)`, a totally
positive integer `δ : 𝓞 k` whose principal ideal `(δ)` has prime norm `d = Nm(δ)` and satisfies
`q₀ ∣ 2 (δ + 1)` and `¬ q₀ ∣ (δ + 1)` in `𝓞 k`, and a chosen real place `ς₀ = P.basePlace` of `k`.
This file defines the single authoritative `New.Parameters k` (`ERH-DESIGN.md` §2, Steer `#1239`
Section A; with the rational case `k = ℚ, δ = d` as an instance), the intrinsic CM
host `P.F = k(√−δ) ⊆ ℂ` with `P.rF ^ 2 = -δ` and `P.j₀ = -(P.rF)⁻¹`, the cyclotomic tower
`P.E s = CyclotomicField (P.q₁ s) P.F`, the per-place CM type `CMType (P.E s)` with
`Φ v (algebraMap P.F (P.E s) P.j₀) = i / √(ς_v(δ))`, the row/coordinate decomposition
`(P.placeRow, P.placeCoord)`, the Galois subgroup `P.galSubgroup s ≤ (ℤ/q₁)ˣ`, the exact place
counts and torsion structure (`numInfPlaces_E`, `card_row_placeClass_eq_one_eq_towerDeg`,
`exists_zeta_pow_eq`, `norm_zeta_eq_one`), and the Frobenius partner permutation `P.partner`.
-/

noncomputable section

section Parameters

open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative Ideal

/-- The single authoritative parameters over a totally real number field `k` (`ERH-DESIGN.md` §2.1,
Steer `#1239` Section A): a multiple `q₀` of `18480 · rad(d_k) · f(k^ab)`, a totally positive
integer `δ : 𝓞 k` of prime ideal norm `P.d` satisfying `q₀ ∣ 2 (δ + 1)` and `¬ q₀ ∣ (δ + 1)` in
`𝓞 k`, and a chosen real place `basePlace` (`ς₀`) of `k`. The rational case `(k = ℚ, δ = d)` is
an instance of this structure. -/
@[local grind]
structure New.Parameters (k : Type) [Field k] [NumberField k] [IsTotallyReal k] where
  /-- The base cyclotomic modulus `q₀`. -/
  q₀ : ℕ
  /-- The totally positive integer `δ : 𝓞 k` generating the intrinsic CM host `F = k(√−δ)`. -/
  δ : 𝓞 k
  /-- The chosen real place `ς₀` of `k`. -/
  basePlace : InfinitePlace k := Classical.choice inferInstance
  /-- `q₀` is a multiple of `18480 · rad(d_k) · f(k^ab)`. -/
  dvd_q₀ : 18480 * New.discrRad k * New.abelianConductor k ∣ q₀
  /-- `δ` is totally positive in `k`. -/
  δ_totPos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re
  /-- The ideal `(δ)` of `𝓞 k` has prime absolute norm `P.d`. -/
  norm_δ_prime : (Ideal.span {δ}).absNorm.Prime
  /-- Intrinsic congruence: `q₀ ∣ 2 (δ + 1)` in `𝓞 k` and `q₀ ∤ N(δ) + 1` in `ℕ`
  (at `k = ℚ`: `q₀ ∣ 2 (d + 1) ∧ ¬q₀ ∣ d + 1`; automatic for even `[k : ℚ]`; ensures
  `(P.d : ZMod P.q₀) ^ n ≠ -1` for every `n : ℕ` and every totally real `k`). -/
  q₀_dvd_and_not_dvd : (q₀ : 𝓞 k) ∣ 2 * (δ + 1) ∧ ¬q₀ ∣ (Ideal.span {δ}).absNorm + 1

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

/-- The rational prime `d = Nm(δ) = (Ideal.span {P.δ}).absNorm`. -/
def d : ℕ := (Ideal.span {P.δ}).absNorm

lemma d_prime : P.d.Prime := P.norm_δ_prime

instance : Fact P.d.Prime := ⟨P.d_prime⟩

instance : NeZero P.d := ⟨P.d_prime.ne_zero⟩

lemma dvd_18480 : 18480 ∣ P.q₀ :=
  (dvd_mul_right 18480 (discrRad k)).trans ((dvd_mul_right _ (abelianConductor k)).trans P.dvd_q₀)

lemma discrRad_dvd_q₀ : discrRad k ∣ P.q₀ :=
  ((dvd_mul_left (discrRad k) 18480).trans (dvd_mul_right _ (abelianConductor k))).trans P.dvd_q₀

lemma abelianConductor_dvd_q₀ : abelianConductor k ∣ P.q₀ :=
  (dvd_mul_left (abelianConductor k) _).trans P.dvd_q₀

instance : NeZero P.q₀ := ⟨fun h ↦ by
  obtain ⟨c, hc⟩ := P.q₀_dvd_and_not_dvd.1
  rw [h, Nat.cast_zero, zero_mul] at hc
  have h0 : P.δ + 1 = 0 := (mul_eq_zero.1 hc).resolve_left (by norm_num)
  have h1 := congrArg (fun x : 𝓞 k ↦ (P.basePlace.embedding (x : k)).re) h0
  simp only [map_add, map_one, map_zero, Complex.add_re, Complex.one_re, Complex.zero_re] at h1
  linarith [P.δ_totPos P.basePlace.embedding]⟩

/-- The number `l₀`: for `s ≥ 1`, the least power of `3` above `27 s`. -/
def _root_.New.l₀ (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 4)

lemma _root_.New.mul_lt_l₀ (s : ℕ) : 27 * s < l₀ s := by
  have h_log : s < 3 ^ (Nat.log 3 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  rw [l₀, pow_add] at *
  omega

lemma _root_.New.l₀_le_mul {s : ℕ} (hs : s ≠ 0) : l₀ s ≤ 81 * s := by
  have h_log : 3 ^ Nat.log 3 s ≤ s := Nat.pow_log_le_self 3 hs
  rw [l₀, pow_add]
  omega

/-- The ratio `q₁ / q₀ = 3 l₀ 2 ^ s`; see `towerDeg_eq`. -/
def _root_.New.towerDeg : ℕ := 3 ^ (Nat.log 3 s + 5) * 2 ^ s
  deriving NeZero

lemma _root_.New.towerDeg_eq (s : ℕ) : towerDeg s = 3 * l₀ s * 2 ^ s := by
  rw [towerDeg, l₀, ← pow_succ']

/-- The order `q₁ = q₀ * towerDeg s` of the root of unity `ζ` generating `E_s = F(ζ)` over `F`. -/
abbrev q₁ : ℕ := P.q₀ * towerDeg s

lemma two_dvd_q₀ : 2 ∣ P.q₀ := (by norm_num : 2 ∣ 18480).trans P.dvd_18480

lemma three_dvd_q₀ : 3 ∣ P.q₀ := (by norm_num : 3 ∣ 18480).trans P.dvd_18480

/-- In `𝓞 k`, `8` divides `P.δ + 1` (hence `4 ∣ 1 + P.δ`). -/
lemma eight_dvd_δ_add_one : (8 : 𝓞 k) ∣ P.δ + 1 := by
  have h16 : (16 : 𝓞 k) ∣ 2 * (P.δ + 1) :=
    (Nat.cast_dvd_cast ((by norm_num : 16 ∣ 18480).trans P.dvd_18480)).trans P.q₀_dvd_and_not_dvd.1
  obtain ⟨c, hc⟩ := h16
  refine ⟨c, ?_⟩
  have h2 : (2 : 𝓞 k) * (P.δ + 1) = (2 : 𝓞 k) * (8 * c) := by
    calc (2 : 𝓞 k) * (P.δ + 1) = 16 * c := hc
      _ = 2 * (8 * c) := by ring
  exact mul_left_cancel₀ (by norm_num : (2 : 𝓞 k) ≠ 0) h2

lemma four_dvd_one_add_δ : (4 : 𝓞 k) ∣ 1 + P.δ := by
  rw [add_comm]
  exact (show (4 : 𝓞 k) ∣ 8 from ⟨2, by norm_num⟩).trans P.eight_dvd_δ_add_one

/-- For every prime `p ∣ P.q₁ s`, `(p : 𝓞 k)` divides `P.δ + 1`. -/
lemma dvd_δ_add_one_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) :
    (p : 𝓞 k) ∣ P.δ + 1 := by
  have h_dvd_q₀ : p ∣ P.q₀ := by
    obtain h_left | h_three | h_two := (hp.dvd_mul.1 hp_dvd).imp_right hp.dvd_mul.1
    · exact h_left
    · exact (hp.dvd_of_dvd_pow h_three).trans P.three_dvd_q₀
    · exact (hp.dvd_of_dvd_pow h_two).trans P.two_dvd_q₀
  rcases hp.eq_two_or_odd' with rfl | h_odd
  · exact (show (2 : 𝓞 k) ∣ 8 from ⟨4, by norm_num⟩).trans P.eight_dvd_δ_add_one
  · have h_dvd : (p : 𝓞 k) ∣ 2 * (P.δ + 1) :=
      (Nat.cast_dvd_cast h_dvd_q₀).trans P.q₀_dvd_and_not_dvd.1
    have hp_ne_two : p ≠ 2 := by
      have := Nat.odd_iff.1 h_odd; omega
    obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) 2 :=
      Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 fun h2 ↦
        hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2))
    obtain ⟨c, hc⟩ := h_dvd
    refine ⟨(u : 𝓞 k) * (P.δ + 1) + (v : 𝓞 k) * c, ?_⟩
    have huv' : (u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 2 = 1 := by exact_mod_cast huv
    calc P.δ + 1 = ((u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 2) * (P.δ + 1) := by rw [huv', one_mul]
      _ = (u : 𝓞 k) * (p : 𝓞 k) * (P.δ + 1) + (v : 𝓞 k) * (2 * (P.δ + 1)) := by ring
      _ = (u : 𝓞 k) * (p : 𝓞 k) * (P.δ + 1) + (v : 𝓞 k) * ((p : 𝓞 k) * c) := by rw [hc]
      _ = (p : 𝓞 k) * ((u : 𝓞 k) * (P.δ + 1) + (v : 𝓞 k) * c) := by ring

/-- No prime dividing `P.q₁ s` divides `P.d = Nm(δ)`. -/
lemma not_dvd_d_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) : ¬p ∣ P.d := by
  intro hpd
  have hp_eq : p = P.d := (Nat.prime_dvd_prime_iff_eq hp P.d_prime).1 hpd
  have h_prime_span : (Ideal.span {P.δ}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (Nat.prime_iff.1 P.d_prime).irreducible
  have hp_mem : (p : 𝓞 k) ∈ Ideal.span {P.δ} := by
    rw [hp_eq]
    exact Ideal.absNorm_mem (Ideal.span {P.δ})
  have h_succ_mem : P.δ + 1 ∈ Ideal.span {P.δ} := by
    obtain ⟨c, hc⟩ := P.dvd_δ_add_one_of_dvd_q₁ hp hp_dvd
    rw [hc]
    exact Ideal.mul_mem_right _ _ hp_mem
  have h_one : (1 : 𝓞 k) ∈ Ideal.span {P.δ} := by
    have := Ideal.sub_mem _ h_succ_mem (Ideal.mem_span_singleton_self P.δ)
    simpa using this
  exact h_prime_span.ne_top ((Ideal.eq_top_iff_one _).2 h_one)

lemma coprime_q₁_d : (P.q₁ s).Coprime P.d :=
  (P.d_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ P.not_dvd_d_of_dvd_q₁ P.d_prime h_dvd dvd_rfl).symm

/-- Every prime `< 13` divides `18480 ∣ P.q₀`, hence `13 ≤ P.d`. -/
lemma thirteen_le_d : 13 ≤ P.d := by
  by_contra h_lt
  have h_dvd : P.d ∣ 18480 := by
    have hp := P.d_prime
    interval_cases h : P.d
    all_goals first | decide | exact absurd hp (by decide)
  exact P.not_dvd_d_of_dvd_q₁ P.d_prime (h_dvd.trans (P.dvd_18480.mul_right (towerDeg 0))) dvd_rfl

/-- Since `9240 ∣ P.q₀ / 2 ∣ P.δ + 1` in `𝓞 k`, `P.d = N(δ) ≡ ±1 [MOD 9240]`; since `P.d` is
prime, `P.d ≥ 9239 > 64` for every totally real `k`. -/
lemma sixty_four_lt_d : 64 < P.d := by
  obtain ⟨m, hm⟩ := P.dvd_18480
  obtain ⟨c, hc⟩ := P.q₀_dvd_and_not_dvd.1
  have h9240 : (9240 : 𝓞 k) ∣ P.δ + 1 := by
    refine ⟨(m : 𝓞 k) * c, ?_⟩
    have h2 : (2 : 𝓞 k) * (P.δ + 1) = (2 : 𝓞 k) * (9240 * ((m : 𝓞 k) * c)) := by
      have hm' : (P.q₀ : 𝓞 k) = 18480 * (m : 𝓞 k) := by exact_mod_cast hm
      calc (2 : 𝓞 k) * (P.δ + 1) = (P.q₀ : 𝓞 k) * c := hc
        _ = 18480 * (m : 𝓞 k) * c := by rw [hm']
        _ = 2 * (9240 * ((m : 𝓞 k) * c)) := by ring
    exact mul_left_cancel₀ (by norm_num : (2 : 𝓞 k) ≠ 0) h2
  obtain ⟨t, ht⟩ := h9240
  have hδ_eq : P.δ = 9240 * t - 1 := eq_sub_of_add_eq ht
  let b := NumberField.RingOfIntegers.basis k
  let f : ℤ →+* ZMod 9240 := Int.castRingHom (ZMod 9240)
  have hf9240 : f 9240 = 0 := by
    change ((9240 : ℤ) : ZMod 9240) = 0
    exact_mod_cast ZMod.natCast_self 9240
  have h_mat : (Algebra.leftMulMatrix b P.δ).map f =
      (-1 : ZMod 9240) • (1 : Matrix _ _ (ZMod 9240)) := by
    ext i j
    rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hδ_eq, sub_mul, one_mul, mul_assoc,
      map_sub, Finsupp.coe_sub, Pi.sub_apply, map_sub, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have h_mul : (b.repr (9240 * (t * b j))) i = 9240 * (b.repr (t * b j)) i := by
      have : (9240 : 𝓞 k) * (t * b j) = (9240 : ℤ) • (t * b j) := by simp [zsmul_eq_mul]
      rw [this, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [h_mul, map_mul, hf9240, zero_mul, zero_sub, b.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp [f]
    · simp [hij, Ne.symm hij, f]
  have h_det : ∃ n : ℕ, f (Algebra.norm ℤ P.δ) = (-1 : ZMod 9240) ^ n := by
    have h1 := congrArg Matrix.det h_mat
    rw [Matrix.det_smul, Matrix.det_one, mul_one] at h1
    exact ⟨_, by rw [Algebra.norm_eq_matrix_det b, f.map_det]; exact h1⟩
  have h_norm_eq : (P.d : ZMod 9240) = 1 ∨ (P.d : ZMod 9240) = -1 := by
    obtain ⟨n, h_det⟩ := h_det
    have h_abs : (P.d : ℕ) = (Algebra.norm ℤ P.δ).natAbs := by
      simp [d, Ideal.absNorm_span_singleton]
    have h_pm : Algebra.norm ℤ P.δ = (P.d : ℤ) ∨ Algebra.norm ℤ P.δ = -(P.d : ℤ) := by
      rw [h_abs]
      exact Int.natAbs_eq (Algebra.norm ℤ P.δ)
    have h_pow : (-1 : ZMod 9240) ^ n = 1 ∨ (-1 : ZMod 9240) ^ n = -1 :=
      neg_one_pow_eq_or (ZMod 9240) n
    rcases h_pm with h1 | h1
    · have hf : (P.d : ZMod 9240) = f (Algebra.norm ℤ P.δ) := by
        rw [h1]; simp [f]
      rw [hf, h_det]; exact h_pow
    · have hf : (P.d : ZMod 9240) = -f (Algebra.norm ℤ P.δ) := by
        rw [h1, map_neg, neg_neg]; simp [f]
      rw [hf, h_det]
      rcases h_pow with hp | hp
      · exact Or.inr (by rw [hp])
      · exact Or.inl (by rw [hp, neg_neg])
  by_contra h_le
  push Not at h_le
  have h_lt : P.d < 9240 := by omega
  have h_val : (P.d : ZMod 9240).val = P.d := ZMod.val_natCast_of_lt h_lt
  rcases h_norm_eq with h1 | h1
  · have h2 := congrArg ZMod.val h1
    rw [h_val] at h2
    have h1_val : (1 : ZMod 9240).val = 1 := by decide
    have := P.d_prime.two_le
    omega
  · have h2 := congrArg ZMod.val h1
    rw [h_val] at h2
    have hm1_val : (-1 : ZMod 9240).val = 9239 := by decide
    omega

/-- For every totally real `k` and every `n : ℕ`, `(P.d : ZMod P.q₀) ^ n ≠ -1`. -/
lemma d_pow_ne_neg_one (n : ℕ) : (P.d : ZMod P.q₀) ^ n ≠ -1 := by
  let M : ℕ := P.q₀ / 2
  have h2M : 2 * M = P.q₀ := Nat.mul_div_cancel' P.two_dvd_q₀
  have h4M : 4 ∣ M := by
    obtain ⟨a, ha⟩ := (by norm_num : 8 ∣ 18480).trans P.dvd_18480
    refine ⟨a, ?_⟩
    omega
  have h4q₀ : 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_18480
  have hM_dvd : (M : 𝓞 k) ∣ P.δ + 1 := by
    obtain ⟨c, hc⟩ := P.q₀_dvd_and_not_dvd.1
    refine ⟨c, ?_⟩
    have h2 : (2 : 𝓞 k) * (P.δ + 1) = (2 : 𝓞 k) * ((M : 𝓞 k) * c) := by
      have h2M' : (P.q₀ : 𝓞 k) = 2 * (M : 𝓞 k) := by exact_mod_cast h2M.symm
      calc (2 : 𝓞 k) * (P.δ + 1) = (P.q₀ : 𝓞 k) * c := hc
        _ = 2 * (M : 𝓞 k) * c := by rw [h2M']
        _ = 2 * ((M : 𝓞 k) * c) := by ring
    exact mul_left_cancel₀ (by norm_num : (2 : 𝓞 k) ≠ 0) h2
  obtain ⟨t, ht⟩ := hM_dvd
  have hδ_eq : P.δ = (M : 𝓞 k) * t - 1 := eq_sub_of_add_eq ht
  let b := NumberField.RingOfIntegers.basis k
  let f : ℤ →+* ZMod M := Int.castRingHom (ZMod M)
  have hfM : f M = 0 := by
    change ((M : ℤ) : ZMod M) = 0
    exact_mod_cast ZMod.natCast_self M
  have h_mat : (Algebra.leftMulMatrix b P.δ).map f =
      (-1 : ZMod M) • (1 : Matrix _ _ (ZMod M)) := by
    ext i j
    rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hδ_eq, sub_mul, one_mul, mul_assoc,
      map_sub, Finsupp.coe_sub, Pi.sub_apply, map_sub, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have h_mul : (b.repr ((M : 𝓞 k) * (t * b j))) i = (M : ℤ) * (b.repr (t * b j)) i := by
      have : (M : 𝓞 k) * (t * b j) = (M : ℤ) • (t * b j) := by simp [zsmul_eq_mul]
      rw [this, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [h_mul, map_mul, hfM, zero_mul, zero_sub, b.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp [f]
    · simp [hij, Ne.symm hij, f]
  have h_det : ∃ m : ℕ, f (Algebra.norm ℤ P.δ) = (-1 : ZMod M) ^ m := by
    have h1 := congrArg Matrix.det h_mat
    rw [Matrix.det_smul, Matrix.det_one, mul_one] at h1
    exact ⟨_, by rw [Algebra.norm_eq_matrix_det b, f.map_det]; exact h1⟩
  have h_modM : (P.d : ZMod M) = 1 ∨ (P.d : ZMod M) = -1 := by
    obtain ⟨m, h_det⟩ := h_det
    have h_abs : (P.d : ℕ) = (Algebra.norm ℤ P.δ).natAbs := by
      simp [d, Ideal.absNorm_span_singleton]
    have h_pm : Algebra.norm ℤ P.δ = (P.d : ℤ) ∨ Algebra.norm ℤ P.δ = -(P.d : ℤ) := by
      rw [h_abs]; exact Int.natAbs_eq (Algebra.norm ℤ P.δ)
    have h_pow : (-1 : ZMod M) ^ m = 1 ∨ (-1 : ZMod M) ^ m = -1 := neg_one_pow_eq_or (ZMod M) m
    rcases h_pm with h1 | h1
    · have hf : (P.d : ZMod M) = f (Algebra.norm ℤ P.δ) := by rw [h1]; simp [f]
      rw [hf, h_det]; exact h_pow
    · have hf : (P.d : ZMod M) = -f (Algebra.norm ℤ P.δ) := by
        rw [h1, map_neg, neg_neg]; simp [f]
      rw [hf, h_det]
      rcases h_pow with hp | hp
      · exact Or.inr (by rw [hp])
      · exact Or.inl (by rw [hp, neg_neg])
  intro h_eq
  rcases h_modM with h1 | hm1
  · have h_mod4 : (P.d : ZMod 4) = 1 := by
      have := congrArg (ZMod.castHom h4M (ZMod 4)) h1
      simpa only [map_natCast, map_one] using this
    have h_pow4 : (P.d : ZMod 4) ^ n = -1 := by
      have := congrArg (ZMod.castHom h4q₀ (ZMod 4)) h_eq
      simpa only [map_pow, map_natCast, map_neg, map_one] using this
    rw [h_mod4, one_pow] at h_pow4
    exact absurd h_pow4 (by decide)
  · have hM_dvd_d : M ∣ P.d + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hm1, neg_add_cancel]
    have h_sq_dvd : P.q₀ ∣ (P.d + 1) * (P.d - 1) := by
      obtain ⟨r, hr⟩ := hM_dvd_d
      have h_odd : Odd P.d := P.d_prime.odd_of_ne_two (by have := P.thirteen_le_d; omega)
      have h2_dvd_sub : 2 ∣ P.d - 1 := by obtain ⟨u, hu⟩ := h_odd; exact ⟨u, by omega⟩
      obtain ⟨u, hu⟩ := h2_dvd_sub
      refine ⟨r * u, ?_⟩
      rw [hr, hu, ← h2M]; ring
    have h_d_sq : (P.d : ZMod P.q₀) ^ 2 = 1 := by
      have h0 : (((P.d + 1) * (P.d - 1) : ℕ) : ZMod P.q₀) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 h_sq_dvd
      have h1_le : 1 ≤ P.d := P.d_prime.one_le
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1_le, Nat.cast_one] at h0
      linear_combination h0
    have h_d_ne_neg1 : (P.d : ZMod P.q₀) ≠ -1 := by
      intro h_neg
      apply P.q₀_dvd_and_not_dvd.2
      change P.q₀ ∣ P.d + 1
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, h_neg, neg_add_cancel]
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, pow_mul, h_d_sq, one_pow] at h_eq
      have h4 := congrArg (ZMod.castHom h4q₀ (ZMod 4)) h_eq
      simp only [map_one, map_neg] at h4
      exact absurd h4 (by decide)
    · rw [pow_succ, pow_mul, h_d_sq, one_pow, one_mul] at h_eq
      exact h_d_ne_neg1 h_eq

/-- The prime `P.d = Nm(δ)` does not divide `NumberField.discr k`. -/
lemma d_not_dvd_discr : ¬(P.d : ℤ) ∣ NumberField.discr k := by
  intro h_dvd
  have h_rad : P.d ∣ discrRad k := (prime_dvd_discrRad_iff k P.d_prime).2 h_dvd
  exact P.not_dvd_d_of_dvd_q₁ P.d_prime ((h_rad.trans P.discrRad_dvd_q₀).mul_right (towerDeg 0))
    dvd_rfl

/-- The principal ideal `(δ)` is a nonzero prime ideal of `𝓞 k` with `δ ∉ (δ)²` and
`P.d ∈ (δ) \ (δ)²` (`QuadraticTwistHost.isPrime_span_of_absNorm_eq_prime`). -/
lemma isPrime_span_δ :
    (Ideal.span {P.δ}).IsPrime ∧ Ideal.span {P.δ} ≠ ⊥ ∧ P.δ ∉ Ideal.span {P.δ} ^ 2 ∧
      (P.d : 𝓞 k) ∈ Ideal.span {P.δ} ∧ (P.d : 𝓞 k) ∉ Ideal.span {P.δ} ^ 2 := by
  have h_prime : (Ideal.span {P.δ}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (Nat.prime_iff.1 P.d_prime).irreducible
  have hδ0 : P.δ ≠ 0 := by
    rintro h0
    have hd0 : P.d = 0 := by simp [d, h0]
    exact P.d_prime.ne_zero hd0
  have h_ne_bot : Ideal.span {P.δ} ≠ ⊥ := fun h ↦ hδ0 (Ideal.span_singleton_eq_bot.1 h)
  refine ⟨h_prime, h_ne_bot, fun h ↦ ?_, Ideal.absNorm_mem (Ideal.span {P.δ}),
    natCast_notMem_sq_of_not_dvd_discr P.d_not_dvd_discr ⟨Ideal.span {P.δ}, h_prime, h_ne_bot⟩⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have h1 : P.δ * c = 1 := mul_left_cancel₀ hδ0 (by linear_combination -hc)
  exact h_prime.ne_top (Ideal.span_singleton_eq_top.2 (isUnit_iff_exists_inv.2 ⟨c, h1⟩))

lemma q₁_notMem_span_δ : (P.q₁ s : 𝓞 k) ∉ Ideal.span {P.δ} := by
  intro hmem
  obtain ⟨h_prime, -, -, hd_mem, -⟩ := P.isPrime_span_δ
  obtain ⟨u, v, huv⟩ : IsCoprime (P.q₁ s : ℤ) (P.d : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (P.coprime_q₁_d s)
  have h1 : (1 : 𝓞 k) ∈ Ideal.span {P.δ} := by
    have huv' : (u : 𝓞 k) * (P.q₁ s : 𝓞 k) + (v : 𝓞 k) * (P.d : 𝓞 k) = 1 := by exact_mod_cast huv
    rw [← huv']
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hd_mem)
  exact h_prime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- The number `q₂ = (q₀ d) ^ (s + 6)`, a multiple of `q₁ d`. -/
def q₂ : ℕ := (P.q₀ * P.d) ^ (s + 6)
  deriving NeZero

lemma q₁_mul_d_dvd_q₂ {P : Parameters k} {s : ℕ} : q₁ P s * P.d ∣ P.q₂ s := by
  have h_six : 3 * 2 ∣ P.q₀ * P.d := ((by norm_num : 3 * 2 ∣ 18480).trans P.dvd_18480).mul_right _
  calc P.q₁ s * P.d = P.q₀ * P.d * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := mul_right_comm ..
    _ ∣ P.q₀ * P.d * (3 ^ (s + 5) * 2 ^ (s + 5)) := by grw [Nat.log_le_self, ← s.le_add_right 5]
    _ ∣ P.q₀ * P.d * (P.q₀ * P.d) ^ (s + 5) := by grw [← mul_pow, h_six]
    _ = P.q₂ s := (pow_succ' ..).symm

lemma two_pow_dvd_q₁ {P : Parameters k} {s : ℕ} : 2 ^ (s + 1) ∣ P.q₁ s :=
  (dvd_of_eq (pow_succ' 2 s)).trans (mul_dvd_mul P.two_dvd_q₀ (dvd_mul_left _ _))

lemma expand_pow_cyclotomic {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (m : ℕ) (R : Type*)
    [CommRing R] : expand R (p ^ m) (cyclotomic N R) = cyclotomic (N * p ^ m) R := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', expand_mul, ih, cyclotomic_expand_eq_cyclotomic hp (hpN.mul_right _)]
    ring_nf

lemma expand_towerDeg_cyclotomic {P : Parameters k} {s : ℕ} :
    expand ℂ (towerDeg s) (cyclotomic P.q₀ ℂ) = cyclotomic (P.q₁ s) ℂ := by
  rw [q₁, towerDeg, expand_mul, expand_pow_cyclotomic Nat.prime_two P.two_dvd_q₀,
    expand_pow_cyclotomic Nat.prime_three (P.three_dvd_q₀.mul_right _), mul_right_comm, mul_assoc]

lemma totient_q₁_eq {P : Parameters k} {s : ℕ} : (P.q₁ s).totient = P.q₀.totient * towerDeg s := by
  simp [← natDegree_cyclotomic _ ℂ, ← expand_towerDeg_cyclotomic (P := P) (s := s), natDegree_expand]

/-! ### Rational specialisation arithmetic (`k = ℚ`) -/

/-- Special to `ℚ`: at `k = ℚ`, `𝓞 ℚ ≃ ℤ`, so `P.δ` is the natural number `P.d = (span {δ}).absNorm`. -/
lemma δ_eq_d_rat (P : Parameters ℚ) : P.δ = (P.d : 𝓞 ℚ) := by
  have h_coe (x : 𝓞 ℚ) : (x : ℚ) = (Rat.ringOfIntegersEquiv x : ℚ) := by
    have h1 : (Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv x) : ℚ) = (x : ℚ) :=
      congrArg ((↑) : 𝓞 ℚ → ℚ) (Rat.ringOfIntegersEquiv.symm_apply_apply x)
    rw [← h1]
    simp [Rat.ringOfIntegersEquiv]
  have hpos : 0 < Rat.ringOfIntegersEquiv P.δ := by
    have h := P.δ_totPos (algebraMap ℚ ℂ)
    rw [h_coe P.δ] at h
    have hre : (algebraMap ℚ ℂ (Rat.ringOfIntegersEquiv P.δ : ℚ)).re =
        (Rat.ringOfIntegersEquiv P.δ : ℝ) := by
      rw [map_intCast, Complex.intCast_re]
    rw [hre] at h
    exact_mod_cast h
  have hnorm : P.d = (Rat.ringOfIntegersEquiv P.δ).natAbs := by
    rw [d, Ideal.absNorm_span_singleton]
    have h1 : ((Algebra.norm ℤ P.δ : ℤ) : ℚ) = Algebra.norm ℚ (P.δ : ℚ) :=
      Algebra.coe_norm_int P.δ
    rw [Algebra.norm_self, MonoidHom.id_apply, h_coe P.δ] at h1
    have h2 : Algebra.norm ℤ P.δ = Rat.ringOfIntegersEquiv P.δ := Int.cast_injective h1
    rw [h2]
  apply Rat.ringOfIntegersEquiv.injective
  rw [map_natCast, hnorm, Int.natAbs_of_nonneg hpos.le]

/-- Special to `ℚ`: at `k = ℚ`, `P.q₀ ∣ 2 * (P.d + 1)` and `¬P.q₀ ∣ P.d + 1` in `ℕ`
(fails for even `[k : ℚ]`, where `P.d % 8 = 1` by `ERH.Assembly.hostCong_and_parity_of_target1`). -/
lemma q₀_dvd_and_not_dvd_rat (P : Parameters ℚ) : P.q₀ ∣ 2 * (P.d + 1) ∧ ¬P.q₀ ∣ P.d + 1 := by
  have hδ := P.δ_eq_d_rat
  obtain ⟨h1, h2⟩ := P.q₀_dvd_and_not_dvd
  rw [hδ] at h1
  refine ⟨?_, h2⟩
  obtain ⟨m, hm⟩ := h1
  have hZ : ((2 * (P.d + 1) : ℕ) : ℤ) = (P.q₀ : ℤ) * Rat.ringOfIntegersEquiv m := by
    have h3 := congrArg Rat.ringOfIntegersEquiv hm
    simpa only [map_mul, map_add, map_one, map_ofNat, map_natCast, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one] using h3
  refine ⟨(Rat.ringOfIntegersEquiv m).natAbs, ?_⟩
  have h4 := congrArg Int.natAbs hZ
  simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h4

/-- Special to `ℚ`: `P.d ≡ 7 (mod 8)` holds at `k = ℚ` (fails for even `[k : ℚ]`, where
`P.d % 8 = 1`). -/
instance instPrimeSevenModEightRat (P : Parameters ℚ) : PrimeSevenModEight P.d where
  out := P.d_prime
  mod_eight := by
    have h16 : 16 ∣ P.q₀ := (by norm_num : 16 ∣ 18480).trans P.dvd_18480
    obtain ⟨h1, h2⟩ := P.q₀_dvd_and_not_dvd_rat
    obtain ⟨m, hm⟩ := h1
    have hm_odd : m % 2 = 1 := by
      by_contra h_even
      obtain ⟨u, rfl⟩ : ∃ u, m = 2 * u := ⟨m / 2, by omega⟩
      apply h2
      refine ⟨u, ?_⟩
      have hmul : 2 * (P.d + 1) = 2 * (P.q₀ * u) := by rw [hm]; ring
      exact mul_left_cancel₀ two_ne_zero hmul
    obtain ⟨t, ht⟩ := h16
    obtain ⟨u, rfl⟩ : ∃ u, m = 2 * u + 1 := ⟨m / 2, by omega⟩
    have h_eq : 2 * (P.d + 1) = 2 * (8 * (t * (2 * u + 1))) := by rw [hm, ht]; ring
    have h_div : P.d + 1 = 8 * (t * (2 * u + 1)) := mul_left_cancel₀ two_ne_zero h_eq
    omega

/-! ### The intrinsic CM host `P.F = k(√−δ)` and its cyclotomic tower `P.E s = F(ζ_{q₁})` -/

/-- The chosen real embedding `ς₀ : k →+* ℂ` of the base field `k`. -/
abbrev baseEmb : k →+* ℂ := P.basePlace.embedding

/-- The purely imaginary complex square root `i √(ς₀(δ))` in the upper half-plane. -/
def sqrtNegDeltaC : ℂ := Complex.I * (Real.sqrt (P.baseEmb (P.δ : k)).re : ℂ)

lemma baseEmb_δ_im : (P.baseEmb (P.δ : k)).im = 0 :=
  Complex.conj_eq_iff_im.1 (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal P.baseEmb) _)

lemma sqrtNegDeltaC_sq : P.sqrtNegDeltaC ^ 2 = -P.baseEmb (P.δ : k) := by
  have hpos : 0 ≤ (P.baseEmb (P.δ : k)).re := (P.δ_totPos P.baseEmb).le
  have hreal : ((P.baseEmb (P.δ : k)).re : ℂ) = P.baseEmb (P.δ : k) :=
    Complex.ext rfl (by simp [P.baseEmb_δ_im])
  rw [sqrtNegDeltaC, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hpos, hreal,
    neg_one_mul]

/-- The intrinsic quadratic CM host field `F = ς₀(k)(√(−ς₀(δ)))` as an intermediate field of `ℂ/ℚ`.
At `k = ℚ`, `P.F = ℚ(i√d)` identically. -/
def F : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range P.baseEmb ∪ {P.sqrtNegDeltaC})

/-- The embedding `k →ₐ[ℚ] P.F` given by `ς₀ = P.baseEmb`. -/
def baseToF : k →ₐ[ℚ] P.F :=
  P.baseEmb.toRatAlgHom.codRestrict P.F.toSubalgebra fun a ↦
    IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨a, rfl⟩)

instance instAlgebrakF : Algebra k P.F := P.baseToF.toAlgebra

instance : IsScalarTower ℚ k P.F :=
  IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (by
    change (q : ℂ) = P.baseEmb (q : k)
    simp)

/-- The canonical generator `r_F = √(−δ)` of `P.F = k(√−δ)` over `k`. -/
def rF : P.F := ⟨P.sqrtNegDeltaC, IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)⟩

lemma rF_sq : P.rF ^ 2 = -algebraMap k P.F (P.δ : k) := Subtype.ext P.sqrtNegDeltaC_sq

lemma isIntegral_rF : IsIntegral k P.rF :=
  IsIntegral.of_pow two_pos (by rw [P.rF_sq]; exact isIntegral_algebraMap.neg)

lemma adjoin_rF_eq_top : Algebra.adjoin k ({P.rF} : Set P.F) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let S : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ a b : k, z = P.baseEmb a + P.baseEmb b * P.sqrtNegDeltaC}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂ * (P.δ : k), a₁ * b₂ + b₁ * a₂, ?_⟩
        simp only [map_sub, map_add, map_mul]
        linear_combination P.baseEmb b₁ * P.baseEmb b₂ * P.sqrtNegDeltaC_sq
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun q ↦ ⟨(q : k), 0, by simp⟩
      inv_mem' := by
        rintro z ⟨a, b, rfl⟩
        rcases eq_or_ne (P.baseEmb a + P.baseEmb b * P.sqrtNegDeltaC) 0 with h0 | hne
        · exact ⟨0, 0, by simp [h0]⟩
        · have hdenom_ne : a ^ 2 + b ^ 2 * (P.δ : k) ≠ 0 := by
            intro h0'
            have h1 := congrArg (fun t : k ↦ (P.baseEmb t).re) h0'
            have ha_im : (P.baseEmb a).im = 0 :=
              Complex.conj_eq_iff_im.1 (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal P.baseEmb) a)
            have hb_im : (P.baseEmb b).im = 0 :=
              Complex.conj_eq_iff_im.1 (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal P.baseEmb) b)
            have hδ_pos := P.δ_totPos P.baseEmb
            have h_re : (P.baseEmb (a ^ 2 + b ^ 2 * (P.δ : k))).re =
                (P.baseEmb a).re ^ 2 + (P.baseEmb b).re ^ 2 * (P.baseEmb (P.δ : k)).re := by
              simp [map_add, map_mul, sq, Complex.mul_re, ha_im, hb_im, P.baseEmb_δ_im]
            rw [map_zero, Complex.zero_re, h_re] at h1
            have h_nonneg2 : 0 ≤ (P.baseEmb b).re ^ 2 * (P.baseEmb (P.δ : k)).re :=
              mul_nonneg (sq_nonneg _) hδ_pos.le
            have ha0 : (P.baseEmb a).re = 0 := by nlinarith [sq_nonneg (P.baseEmb a).re]
            have hb0 : (P.baseEmb b).re = 0 := by
              have hprod : (P.baseEmb b).re ^ 2 * (P.baseEmb (P.δ : k)).re = 0 := by
                nlinarith [sq_nonneg (P.baseEmb a).re]
              have hbsq : (P.baseEmb b).re ^ 2 = 0 := (mul_eq_zero.1 hprod).resolve_right hδ_pos.ne'
              exact sq_eq_zero_iff.1 hbsq
            have ha' : P.baseEmb a = 0 := Complex.ext ha0 ha_im
            have hb' : P.baseEmb b = 0 := Complex.ext hb0 hb_im
            exact hne (by simp [ha', hb'])
          let d' : k := a ^ 2 + b ^ 2 * (P.δ : k)
          refine ⟨a / d', -b / d', ?_⟩
          apply mul_left_cancel₀ hne
          rw [mul_inv_cancel₀ hne]
          have hd' : P.baseEmb d' ≠ 0 := (map_ne_zero_iff P.baseEmb P.baseEmb.injective).2 hdenom_ne
          simp only [map_div₀, map_neg]
          have h_eq : P.baseEmb d' = P.baseEmb a ^ 2 + P.baseEmb b ^ 2 * P.baseEmb (P.δ : k) := by
            simp [d', map_add, map_mul, map_pow]
          field_simp [hd']
          rw [h_eq]
          linear_combination P.baseEmb b ^ 2 * P.sqrtNegDeltaC_sq }
  have hle : P.F ≤ S := by
    rw [F, IntermediateField.adjoin_le_iff]
    rintro z (⟨a, rfl⟩ | rfl)
    · exact ⟨a, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  obtain ⟨a, b, hab⟩ := hle x.2
  have hx_eq : x = algebraMap k P.F a + algebraMap k P.F b * P.rF := Subtype.ext hab
  rw [hx_eq]
  exact add_mem (Subalgebra.algebraMap_mem _ a)
    (mul_mem (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin (Set.mem_singleton P.rF)))

instance : FiniteDimensional k P.F := by
  have h1 : Module.Finite k (Algebra.adjoin k ({P.rF} : Set P.F)) :=
    Algebra.finite_adjoin_simple_of_isIntegral P.isIntegral_rF
  have e : (Algebra.adjoin k ({P.rF} : Set P.F)) ≃ₗ[k] P.F :=
    (Subalgebra.equivOfEq _ _ P.adjoin_rF_eq_top).trans Subalgebra.topEquiv |>.toLinearEquiv
  exact Module.Finite.equiv e

instance : FiniteDimensional ℚ P.F := Module.Finite.trans k P.F

instance : NumberField P.F where

/-- Under every complex embedding `φ : P.F →+* ℂ`, `φ P.rF` is nonzero and purely imaginary. -/
lemma conj_map_rF_eq_neg (φ : P.F →+* ℂ) :
    starRingEnd ℂ (φ P.rF) = -φ P.rF ∧ (φ P.rF).im ≠ 0 := by
  have hreal : starRingEnd ℂ (φ (algebraMap k P.F (P.δ : k))) = φ (algebraMap k P.F (P.δ : k)) :=
    RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k P.F))) (P.δ : k)
  have him : (φ (algebraMap k P.F (P.δ : k))).im = 0 := Complex.conj_eq_iff_im.1 hreal
  have hpos : 0 < (φ (algebraMap k P.F (P.δ : k))).re := P.δ_totPos (φ.comp (algebraMap k P.F))
  have hz : φ P.rF * φ P.rF = -φ (algebraMap k P.F (P.δ : k)) := by
    rw [← map_mul, ← sq, P.rF_sq, map_neg]
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  rw [Complex.mul_re, Complex.neg_re] at h1
  rw [Complex.mul_im, Complex.neg_im, him, neg_zero] at h2
  have hre : (φ P.rF).re = 0 := by
    rcases mul_eq_zero.1 (by linarith : (φ P.rF).re * (φ P.rF).im = 0) with h | h
    · exact h
    · rw [h] at h1; nlinarith [mul_self_nonneg (φ P.rF).re]
  refine ⟨Complex.ext (by simp [hre]) (by simp), fun h ↦ ?_⟩
  rw [h, hre] at h1
  linarith

instance : IsTotallyComplex P.F := ⟨fun v ↦ by
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  have h1 := (P.conj_map_rF_eq_neg v.embedding).1
  have h2 : starRingEnd ℂ (v.embedding P.rF) = v.embedding P.rF :=
    RingHom.congr_fun (InfinitePlace.isReal_iff.1 hv) P.rF
  have h3 : (v.embedding P.rF).im = 0 := Complex.conj_eq_iff_im.1 h2
  exact (P.conj_map_rF_eq_neg v.embedding).2 h3⟩

instance : IsCMField P.F := by
  refine isCMField_of_forall_exists_conj P.F fun x ↦ ?_
  have hx : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro _ rfl
    exact ⟨-P.rF, fun φ ↦ by rw [map_neg]; exact (P.conj_map_rF_eq_neg φ).1.symm⟩
  · intro a
    exact ⟨algebraMap k P.F a, fun φ ↦
      (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k P.F))) a).symm⟩
  · rintro _ _ _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
    exact ⟨ya + yb, fun φ ↦ by simp [map_add, hya φ, hyb φ]⟩
  · rintro _ _ _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
    exact ⟨ya * yb, fun φ ↦ by simp [map_mul, hya φ, hyb φ]⟩

lemma star_rF : star P.rF = -P.rF := by
  obtain ⟨φ⟩ : Nonempty (P.F →+* ℂ) := inferInstance
  refine φ.injective ?_
  rw [map_star_complex, map_neg]
  exact (P.conj_map_rF_eq_neg φ).1

lemma rF_ne_zero : P.rF ≠ 0 := by
  intro h
  obtain ⟨φ⟩ : Nonempty (P.F →+* ℂ) := inferInstance
  exact (P.conj_map_rF_eq_neg φ).2 (by simp [h])

/-- The intrinsic Weil coordinate `j₀ = -(r_F)⁻¹ ∈ P.F` (at `k = ℚ`, `j₀ = -1 / √−d = i / √d`). -/
def j₀ : P.F := -(P.rF)⁻¹

lemma star_j₀ : star P.j₀ = -P.j₀ := by
  simp [j₀, star_rF]

lemma j₀_ne_zero : P.j₀ ≠ 0 := neg_ne_zero.2 (inv_ne_zero P.rF_ne_zero)

lemma isIntegral_one_add_rF_div_two : IsIntegral ℤ ((1 + P.rF) / 2) := by
  obtain ⟨c, hc⟩ := P.four_dvd_one_add_δ
  have h_int_ok : IsIntegral (𝓞 k) ((1 + P.rF) / 2) := by
    refine ⟨X ^ 2 - X + C c, by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    have hcF : algebraMap (𝓞 k) P.F c = (1 + algebraMap k P.F (P.δ : k)) / 4 := by
      have h1 : (4 : P.F) * algebraMap (𝓞 k) P.F c = 1 + algebraMap k P.F (P.δ : k) := by
        have h2 := congrArg (algebraMap (𝓞 k) P.F) hc
        simp only [map_add, map_one, map_mul, map_ofNat] at h2
        exact h2.symm
      rw [eq_div_iff (by norm_num : (4 : P.F) ≠ 0), mul_comm]
      exact h1
    rw [hcF]
    calc ((1 + P.rF) / 2) ^ 2 - (1 + P.rF) / 2 + (1 + algebraMap k P.F (P.δ : k)) / 4
        = (P.rF ^ 2 + algebraMap k P.F (P.δ : k)) / 4 := by ring
      _ = 0 := by rw [P.rF_sq, neg_add_cancel, zero_div]
  exact isIntegral_trans _ h_int_ok

/-- The algebraic integer `β_F = (1 + r_F) / 2 ∈ 𝓞 P.F` with `β_F + β̄_F = 1` and
`4 β_F β̄_F = 1 + δ` (`erh-32` C1). -/
def betaF : 𝓞 P.F := ⟨(1 + P.rF) / 2, P.isIntegral_one_add_rF_div_two⟩

lemma betaF_add_star : P.betaF + star P.betaF = 1 := by
  apply RingOfIntegers.ext
  change (1 + P.rF) / 2 + star ((1 + P.rF) / 2) = 1
  simp only [star_div₀, star_add, star_one, star_ofNat, P.star_rF]
  ring

lemma four_mul_betaF_mul_star :
    (4 : 𝓞 P.F) * (P.betaF * star P.betaF) = 1 + algebraMap (𝓞 k) (𝓞 P.F) P.δ := by
  apply RingOfIntegers.ext
  change (4 : P.F) * (((1 + P.rF) / 2) * star ((1 + P.rF) / 2)) = 1 + algebraMap k P.F (P.δ : k)
  simp only [star_div₀, star_add, star_one, star_ofNat, P.star_rF]
  have hsq : P.rF ^ 2 = -algebraMap k P.F (P.δ : k) := P.rF_sq
  linear_combination -hsq

lemma finrank_k_F : Module.finrank k P.F = 2 := by
  have h_top : IntermediateField.adjoin k ({P.rF} : Set P.F) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hx
  have h_deg : Module.finrank k P.F = (minpoly k P.rF).natDegree := by
    have h1 := IntermediateField.adjoin.finrank (K := k) (L := P.F) P.isIntegral_rF
    rw [← IntermediateField.finrank_top' (F := k) (E := P.F), ← h_top]
    exact h1
  rw [h_deg]
  have h_irred : Irreducible (X ^ 2 - C (-(P.δ : k)) : k[X]) := by
    refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
    have hpos := P.δ_totPos P.baseEmb
    have hreal : (P.baseEmb b).im = 0 :=
      Complex.conj_eq_iff_im.1 (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal P.baseEmb) b)
    have hsq := congrArg (fun z : k ↦ (P.baseEmb z).re) hb
    have hb_sq : (P.baseEmb (b ^ 2)).re = (P.baseEmb b).re ^ 2 := by
      rw [map_pow, sq, Complex.mul_re, hreal]; ring
    rw [hb_sq, map_neg, Complex.neg_re] at hsq
    nlinarith [sq_nonneg (P.baseEmb b).re]
  have h_min : minpoly k P.rF = X ^ 2 - C (-(P.δ : k)) :=
    (minpoly.eq_of_irreducible_of_monic h_irred
      (by simp [P.rF_sq]) (by monicity!)).symm
  rw [h_min]
  compute_degree!

/-! ### Intrinsic quadratic character `P.quadChar`, Colmez constant, and local weights of `F = k(√−δ) / k` -/

/-- The intrinsic quadratic narrow ray-class character `η_δ` of the CM extension `P.F = k(√−δ)`
over `k` (of modulus `(P.δ)`). At `k = ℚ`, this coincides with the Legendre symbol `chiK P.d`
(`P.quadChar_rat`); for `[k : ℚ] > 1`, it is strictly totally odd and captures the actual prime
splitting in `P.F / k` (never substituting `Nm(δ)` into the rational character `chiK`). -/
def quadChar : DedekindZetaZeroFree.RayClassCharacter k (Ideal.span {P.δ}) :=
  New.quadRayClassChar k P.δ_totPos P.four_dvd_one_add_δ

@[simp]
lemma quadChar_apply_prime (q : FinPlace k) :
    P.quadChar q.asIdeal = New.quadCharPrime k P.δ q :=
  New.quadRayClassChar_apply_prime k P.δ_totPos P.four_dvd_one_add_δ q

lemma quadChar_prime_values (q : FinPlace k) :
    P.quadChar q.asIdeal = 0 ∨ P.quadChar q.asIdeal = 1 ∨ P.quadChar q.asIdeal = -1 := by
  rw [P.quadChar_apply_prime]
  exact New.quadCharPrime_values P.four_dvd_one_add_δ q

lemma quadChar_prime_im (q : FinPlace k) : (P.quadChar q.asIdeal).im = 0 := by
  rw [P.quadChar_apply_prime]
  exact New.quadCharPrime_im P.four_dvd_one_add_δ q

lemma norm_quadChar_le_one (I : Ideal (𝓞 k)) : ‖P.quadChar I‖ ≤ 1 :=
  New.norm_rayClassChar_le_one k P.isPrime_span_δ.2.1 P.quadChar I

lemma quadChar_prime_eq_zero_iff (q : FinPlace k) :
    P.quadChar q.asIdeal = 0 ↔ q.asIdeal = Ideal.span {P.δ} := by
  rw [P.quadChar_apply_prime, New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ]
  constructor
  · intro hδ
    have hle : Ideal.span {P.δ} ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hδ
    have hmax : (Ideal.span {P.δ}).IsMaximal :=
      P.isPrime_span_δ.1.isMaximal P.isPrime_span_δ.2.1
    exact (hmax.eq_of_le q.isPrime.ne_top hle).symm
  · intro hEq
    rw [hEq]
    exact Ideal.subset_span rfl

/-- For every prime `p ∣ P.q₁ s` and every prime ideal `q` of `k` above `p`, `q` splits in the
intrinsic CM host `P.F = k(√−δ)`, i.e. `P.quadChar q.asIdeal = 1`. (Strictly supersedes the retired
0-caller rational-character lemma `chiK_eq_one_of_dvd`.) -/
lemma quadChar_eq_one_of_dvd {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s)
    {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) :
    P.quadChar q.asIdeal = 1 := by
  have hp_mem : (p : 𝓞 k) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp).1 hq
  rw [P.quadChar_apply_prime]
  rcases hp.eq_two_or_odd' with rfl | h_odd
  · exact New.quadCharPrime_eq_one_of_eight_dvd_and_two_mem
      (by simpa [add_comm] using P.eight_dvd_δ_add_one) (by simpa using hp_mem)
  · have hp_ne_two : p ≠ 2 := by have := Nat.odd_iff.1 h_odd; omega
    have h2_not : (2 : 𝓞 k) ∉ q.asIdeal := fun h2 ↦ by
      obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) 2 :=
        Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 fun hd ↦
          hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd))
      have h1 : (1 : 𝓞 k) ∈ q.asIdeal := by
        have huv' : (u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 2 = 1 := by exact_mod_cast huv
        rw [← huv']
        exact q.asIdeal.add_mem (q.asIdeal.mul_mem_left _ hp_mem) (q.asIdeal.mul_mem_left _ h2)
      exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have h1_mem : 1 + P.δ ∈ q.asIdeal := by
      obtain ⟨c, hc⟩ := P.dvd_δ_add_one_of_dvd_q₁ hp hp_dvd
      rw [add_comm, hc]
      exact q.asIdeal.mul_mem_right c hp_mem
    exact New.quadCharPrime_eq_one_of_dvd_one_add P.four_dvd_one_add_δ h2_not h1_mem

lemma not_dvd_q₁_of_quadChar_ne_one {p s : ℕ} (hp : p.Prime)
    {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) (h_ne : P.quadChar q.asIdeal ≠ 1) :
    ¬p ∣ P.q₁ s := fun h_dvd ↦
  h_ne (P.quadChar_eq_one_of_dvd hp h_dvd hq)

lemma thirteen_le_of_quadChar_ne_one {p : ℕ} (hp : p.Prime)
    {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) (h_ne : P.quadChar q.asIdeal ≠ 1) :
    13 ≤ p := by
  by_contra h_lt
  push Not at h_lt
  have h_dvd : p ∣ 18480 := by
    have := hp.two_le
    interval_cases p <;> first | (norm_num; done) | exact absurd hp (by norm_num)
  exact h_ne (P.quadChar_eq_one_of_dvd hp (h_dvd.trans (P.dvd_18480.mul_right (towerDeg 0))) hq)

lemma not_dvd_discr_of_quadChar_ne_one {p : ℕ} (hp : p.Prime)
    {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) (h_ne : P.quadChar q.asIdeal ≠ 1) :
    ¬(p : ℤ) ∣ NumberField.discr k := fun hdvd ↦
  h_ne (P.quadChar_eq_one_of_dvd (s := 0) hp
    (((prime_dvd_discrRad_iff k hp).2 hdvd).trans P.discrRad_dvd_q₀ |>.mul_right (towerDeg 0)) hq)

/-- Special to `ℚ`: on `P : Parameters ℚ`, `P.quadChar q.asIdeal` coincides with `New.chiK P.d q.q`. -/
lemma quadChar_rat (P : Parameters ℚ) (q : FinPlace ℚ) :
    P.quadChar q.asIdeal = ((chiK P.d q.q : ℤ) : ℂ) := by
  rw [P.quadChar_apply_prime, P.δ_eq_d_rat]
  exact New.quadCharPrime_rat P.instPrimeSevenModEightRat.mod_eight q

/-- The intrinsic averaged Colmez constant `γ - (1 / [k : ℚ]) Re (L'_k / L_k)(1, P.quadChar)` of
the CM host `P.F = k(√−δ)`. At `[k : ℚ] = 1` (in particular `k = ℚ`), this equals
`chowlaSelbergConst P.d`. -/
def colmezConst : ℝ :=
  Real.eulerMascheroniConstant -
    (logDeriv (entireRayHeckeL k P.quadChar) 1).re / Module.finrank ℚ k

/-- When `[k : ℚ] = 1` (in particular `k = ℚ`), `P.colmezConst` coincides identically with
`chowlaSelbergConst P.d`. -/
lemma colmezConst_eq_chowlaSelbergConst_of_finrank_eq_one (hk : Module.finrank ℚ k = 1) :
    P.colmezConst = chowlaSelbergConst P.d := by
  classical
  have hd2 : P.d ≠ 2 := by have := P.thirteen_le_d; omega
  have hbij : Function.Bijective (algebraMap ℚ k) :=
    ⟨(algebraMap ℚ k).injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℚ) (V := ℚ) (V₂ := k)
        (f := Algebra.linearMap ℚ k) (by rw [Module.finrank_self, hk])).1
        (algebraMap ℚ k).injective⟩
  let e : ℚ ≃ₐ[ℚ] k := AlgEquiv.ofBijective (Algebra.ofId ℚ k) hbij
  let eO : 𝓞 ℚ ≃+* 𝓞 k := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let eInt : ℤ ≃+* 𝓞 k := Rat.ringOfIntegersEquiv.symm.trans eO
  have h_eInt_eq (z : ℤ) : eInt z = (z : 𝓞 k) := by
    have h1 : Rat.ringOfIntegersEquiv.symm z = (z : 𝓞 ℚ) :=
      Rat.ringOfIntegersEquiv.injective (by simp)
    change eO (Rat.ringOfIntegersEquiv.symm z) = (z : 𝓞 k)
    rw [h1, map_intCast]
  have h_absNorm_span (n : ℕ) : (Ideal.span {(n : 𝓞 k)}).absNorm = n := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hk, pow_one]
  have h_δ_eq : P.δ = (P.d : 𝓞 k) := by
    let z : ℤ := eInt.symm P.δ
    have hz : (z : 𝓞 k) = P.δ := by simpa [z, h_eInt_eq] using eInt.apply_symm_apply P.δ
    have hz_pos : 0 < z := by
      have hre := P.δ_totPos P.basePlace.embedding
      rw [← hz] at hre
      have hcast : P.basePlace.embedding ((z : 𝓞 k) : k) = (z : ℂ) := by simp
      rw [hcast, Complex.intCast_re] at hre
      exact_mod_cast hre
    have hzn : (z : 𝓞 k) = ((z.natAbs : ℕ) : 𝓞 k) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz_pos.le]
    have h_abs : (Ideal.span {P.δ}).absNorm = z.natAbs := by
      rw [← hz, hzn, h_absNorm_span]
    have hd_eq : P.d = z.natAbs := h_abs
    rw [← hz, hd_eq, hzn]
  have h_mod8 : P.d % 8 = 7 := by
    obtain ⟨c, hc⟩ := P.eight_dvd_δ_add_one
    rw [h_δ_eq] at hc
    let m : ℤ := eInt.symm c
    have hm : (m : 𝓞 k) = c := by simpa [m, h_eInt_eq] using eInt.apply_symm_apply c
    rw [← hm] at hc
    have h_int : (P.d : ℤ) + 1 = 8 * m := eInt.injective (by simpa [h_eInt_eq] using hc)
    omega
  let ε : DirichletCharacter ℂ P.d := (quadraticChar (ZMod P.d)).ringHomComp (algebraMap ℤ ℂ)
  have hε_ne : ε ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod P.d) (by rwa [ZMod.ringChar_zmod_n])
    have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at ha
    have h_eq := congrArg (fun ξ : DirichletCharacter ℂ P.d ↦ ξ a) h1
    simp [ε, MulChar.one_apply (IsUnit.mk0 a ha_ne), ha] at h_eq
    norm_num at h_eq
  have h_ideal_eq (I : Ideal (𝓞 k)) : I = Ideal.span {(I.absNorm : 𝓞 k)} := by
    let J : Ideal ℤ := I.comap (algebraMap ℤ (𝓞 k))
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
    set n : ℕ := a.natAbs
    have hJ : J = Ideal.span {(n : ℤ)} := by
      rw [ha, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs a
    have hI : I = Ideal.span {(n : 𝓞 k)} := by
      apply le_antisymm
      · intro x hx
        have hmem : eInt.symm x ∈ J := by
          change (algebraMap ℤ (𝓞 k)) (eInt.symm x) ∈ I
          have : (algebraMap ℤ (𝓞 k)) (eInt.symm x) = x := by
            simpa [h_eInt_eq] using eInt.apply_symm_apply x
          rwa [this]
        rw [hJ, Ideal.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        rw [Ideal.mem_span_singleton]
        refine ⟨(c : 𝓞 k), ?_⟩
        have hx' := congrArg eInt hc
        rw [eInt.apply_symm_apply] at hx'
        simpa [h_eInt_eq] using hx'
      · rw [Ideal.span_singleton_le_iff_mem]
        have hn : (n : ℤ) ∈ J := by rw [hJ]; exact Ideal.subset_span rfl
        simpa [J, Ideal.mem_comap] using hn
    rw [hI, h_absNorm_span]
  have h_quad_prime (v : FinPlace k) :
      P.quadChar v.asIdeal = ((chiK P.d v.q : ℤ) : ℂ) := by
    let q : FinPlace ℚ :=
      ⟨v.asIdeal.comap eO.toRingHom, Ideal.IsPrime.comap eO.toRingHom, fun hbot ↦ v.ne_bot <| by
        have h1 : v.asIdeal = (v.asIdeal.comap eO.toRingHom).map eO.toRingHom :=
          (Ideal.map_comap_of_surjective eO.toRingHom eO.surjective v.asIdeal).symm
        rw [h1, hbot, Ideal.map_bot]⟩
    have hq_norm : q.q = v.q := by
      change (v.asIdeal.comap eO.toRingHom).absNorm = v.asIdeal.absNorm
      have h1 : v.asIdeal = Ideal.span {(v.q : 𝓞 k)} := h_ideal_eq v.asIdeal
      have h2 : v.asIdeal.comap eO.toRingHom = Ideal.span {(v.q : 𝓞 ℚ)} := by
        ext x
        rw [Ideal.mem_comap, h1, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨eO.symm c, eO.injective ?_⟩
          simpa using hc
        · rintro ⟨c, rfl⟩
          exact ⟨eO c, by simp⟩
      rw [h2, New.absNorm_span_natCast_rat]
    have h_eq_p : New.quadCharPrime k P.δ v = New.quadCharPrime ℚ (P.d : 𝓞 ℚ) q := by
      rw [New.quadCharPrime, New.quadCharPrime]
      have hδ_iff : P.δ ∈ v.asIdeal ↔ (P.d : 𝓞 ℚ) ∈ q.asIdeal := by
        change P.δ ∈ v.asIdeal ↔ eO (P.d : 𝓞 ℚ) ∈ v.asIdeal
        rw [map_natCast, h_δ_eq]
      have h4k : (4 : 𝓞 k) ∣ 1 + P.δ := P.four_dvd_one_add_δ
      have h4q : (4 : 𝓞 ℚ) ∣ 1 + (P.d : 𝓞 ℚ) :=
        ⟨(((P.d + 1) / 4 : ℕ) : 𝓞 ℚ), by exact_mod_cast (show 1 + P.d = 4 * ((P.d + 1) / 4) by omega)⟩
      by_cases hmem : P.δ ∈ v.asIdeal
      · simp [hmem, hδ_iff.1 hmem]
      · simp only [hmem, hδ_iff.not.1 hmem, ↓reduceIte, dite_eq_left h4k, dite_eq_left h4q]
        have hch : eO h4q.choose = h4k.choose := by
          have h1 : (4 : 𝓞 k) * eO h4q.choose = (4 : 𝓞 k) * h4k.choose := by
            have hq := congrArg eO h4q.choose_spec
            rw [map_add, map_one, map_natCast, ← h_δ_eq, map_mul, map_ofNat] at hq
            exact hq.symm.trans h4k.choose_spec
          exact mul_left_cancel₀ (by norm_num) h1
        have hex : (∃ x : 𝓞 k, x ^ 2 - x + h4k.choose ∈ v.asIdeal) ↔
            (∃ x : 𝓞 ℚ, x ^ 2 - x + h4q.choose ∈ q.asIdeal) := by
          constructor
          · rintro ⟨x, hx⟩
            refine ⟨eO.symm x, ?_⟩
            change eO ((eO.symm x) ^ 2 - eO.symm x + h4q.choose) ∈ v.asIdeal
            simpa [hch] using hx
          · rintro ⟨x, hx⟩
            refine ⟨eO x, ?_⟩
            have hx' : eO (x ^ 2 - x + h4q.choose) ∈ v.asIdeal := hx
            simpa [hch] using hx'
        simp [hex]
    rw [P.quadChar_apply_prime, h_eq_p, New.quadCharPrime_rat h_mod8 q, hq_norm]
  have h_apply (I : Ideal (𝓞 k)) (hI : I ≠ ⊥) : P.quadChar I = ε I.absNorm := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ u hu =>
      have hu1 : u = 1 := (Ideal.isUnit_iff.1 hu).trans Ideal.one_eq_top.symm
      subst hu1
      rw [Ideal.one_eq_top, P.quadChar.map_top', Ideal.absNorm_top]
      simp
    | h₃ J Q hJ_ne hQ ih =>
      let v : FinPlace k := ⟨Q, Ideal.isPrime_of_prime hQ, hQ.ne_zero⟩
      rw [P.quadChar.map_mul' Q J, show Q = v.asIdeal from rfl, h_quad_prime v, ih hJ_ne,
        map_mul Ideal.absNorm v.asIdeal J, Nat.cast_mul, map_mul]
      simp [ε, chiK]
  have h_not_prin : ¬P.quadChar.IsPrincipal := by
    intro hprin
    apply hε_ne
    ext u
    set n : ℕ := u.val.val + P.d
    have hn_pos : 0 < n := Nat.add_pos_right _ P.d_prime.pos
    have hn_eq : (n : ZMod P.d) = (u : ZMod P.d) := by simp [n, ZMod.natCast_self]
    have hcop : P.d.Coprime n :=
      ((ZMod.isUnit_iff_coprime n P.d).1 (by rw [hn_eq]; exact u.isUnit)).symm
    have hI_ne : Ideal.span {(n : 𝓞 k)} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 hn_pos.ne')
    have hsup : Ideal.span {(n : 𝓞 k)} ⊔ Ideal.span {P.δ} = ⊤ := by
      rw [h_δ_eq]
      exact (New.sup_span_natCast_eq_top_iff_coprime hI_ne).2 (by rwa [h_absNorm_span])
    have h1 := hprin (Ideal.span {(n : 𝓞 k)}) hI_ne hsup
    rw [h_apply _ hI_ne, h_absNorm_span, hn_eq] at h1
    simpa [MulChar.one_apply u.isUnit] using h1
  have h_isEnt : New.IsEntireRayHeckeL k P.quadChar ε.LFunction := by
    refine ⟨DirichletCharacter.differentiable_LFunction hε_ne, fun s hs ↦ ?_⟩
    rw [ite_eq_right h_not_prin, one_mul, DirichletCharacter.LFunction_eq_LSeries ε hs, LSeries]
    let f : ℕ+ → {I : Ideal (𝓞 k) // I ≠ ⊥} := fun n ↦
      ⟨Ideal.span {(n.1 : 𝓞 k)}, Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 n.2.ne')⟩
    let eId : {I : Ideal (𝓞 k) // I ≠ ⊥} ≃ ℕ+ :=
      { toFun := fun I ↦ ⟨I.1.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 I.2)⟩
        invFun := f
        left_inv := fun I ↦ Subtype.ext (by dsimp [f]; exact (h_ideal_eq I.1).symm)
        right_inv := fun n ↦ Subtype.ext (h_absNorm_span n.1) }
    have h_tsum_ne : ∑' I : Ideal (𝓞 k), P.quadChar I * (I.absNorm : ℂ) ^ (-s) =
        ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, P.quadChar I.1 * (I.1.absNorm : ℂ) ^ (-s) := by
      symm
      exact tsum_subtype_eq_of_support_subset
        (f := fun I : Ideal (𝓞 k) ↦ P.quadChar I * (I.absNorm : ℂ) ^ (-s))
        (s := {I : Ideal (𝓞 k) | I ≠ ⊥}) fun I hI hbot ↦ by
        subst hbot
        apply hI
        have h0 : P.quadChar ⊥ = 0 := (P.quadChar.eq_zero_iff' ⊥).2 (Or.inl rfl)
        change P.quadChar ⊥ * ((⊥ : Ideal (𝓞 k)).absNorm : ℂ) ^ (-s) = 0
        rw [h0, zero_mul]
    rw [h_tsum_ne, ← eId.symm.tsum_eq]
    have h_pnat : ∑' n : ℕ, LSeries.term (fun m : ℕ ↦ ε m) s n =
        ∑' n : ℕ+, LSeries.term (fun m : ℕ ↦ ε m) s n.1 := by
      have h1 : ∑' n : {n : ℕ // 0 < n}, LSeries.term (fun m : ℕ ↦ ε m) s n.1 =
          ∑' n : ℕ, LSeries.term (fun m : ℕ ↦ ε m) s n :=
        tsum_subtype_eq_of_support_subset (s := {n : ℕ | 0 < n}) fun n hn ↦
          Nat.pos_of_ne_zero fun h0 ↦ hn (by simp [LSeries.term, h0])
      rw [← h1]
      exact ((Equiv.ofBijective (fun n : ℕ+ ↦ (⟨n.1, n.2⟩ : {n : ℕ // 0 < n}))
        ⟨fun a b h ↦ Subtype.ext (congrArg Subtype.val h), fun ⟨n, hn⟩ ↦ ⟨⟨n, hn⟩, rfl⟩⟩).tsum_eq
        (fun x : {n : ℕ // 0 < n} ↦ LSeries.term (fun m : ℕ ↦ ε m) s x.1)).symm
    rw [h_pnat]
    refine tsum_congr fun n ↦ ?_
    change LSeries.term (fun m : ℕ ↦ ε m) s n.1 =
      P.quadChar (f n).1 * ((f n).1.absNorm : ℂ) ^ (-s)
    rw [h_apply (f n).1 (f n).2, h_absNorm_span, LSeries.term_of_ne_zero n.2.ne',
      div_eq_mul_inv, Complex.cpow_neg]
  have h_eqL : entireRayHeckeL k P.quadChar = ε.LFunction :=
    New.entireRayHeckeL_eq_of_isEntireRayHeckeL h_isEnt
  rw [Parameters.colmezConst, h_eqL, hk, Nat.cast_one, div_one, chowlaSelbergConst]

/-- Exact intrinsic local prime-power weight at a finite place `q : FinPlace k` and exponent `e`:
`(1 - (if f(q) ∣ e then (P.quadChar q ^ (e / f(q))).re / e(q) else 0)) / 2` for `e ≥ 1`, and `0`
for `e = 0`.
* At `k = ℚ`, this equals `(1 - chiK P.d (p ^ e)) / 2` (`P.localWeight_rat`).
* Whenever `SplitsCompletely P.F p`, this vanishes for every `q ∣ p` and `e`
  (`P.localWeight_eq_zero_of_splitsCompletely`).
* Averaging `2 * P.localWeight q e * log p` over `q ∣ p` gives `lambdaMixed k P.quadChar (p ^ e)`,
  and restricting to `f(q) ∣ e` at `p ^ e ≡ 1 [MOD P.q₀]` gives
  `lambdaRayResidueClass k P.quadChar P.q₀ (p ^ e) / [k : ℚ]`. -/
def localWeight (q : FinPlace k) (e : ℕ) : ℝ :=
  if e = 0 then 0 else
    (1 - if q.asIdeal.inertiaDeg ℤ ∣ e then
      (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re /
        (q.asIdeal.ramificationIdx ℤ : ℝ)
    else 0) / 2

@[simp]
lemma localWeight_zero (q : FinPlace k) : P.localWeight q 0 = 0 := by
  simp [localWeight]

lemma localWeight_nonneg (q : FinPlace k) (e : ℕ) : 0 ≤ P.localWeight q e := by
  rw [localWeight]
  split_ifs with he hdvd
  · exact le_rfl
  · have hnorm : ‖P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (P.norm_quadChar_le_one q.asIdeal)
    have hre : (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re ≤ 1 :=
      (Complex.re_le_norm _).trans hnorm
    have he_pos : (1 : ℝ) ≤ (q.asIdeal.ramificationIdx ℤ : ℝ) := by
      exact_mod_cast q.asIdeal.ramificationIdx_pos ℤ
    have hdiv : (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re /
        (q.asIdeal.ramificationIdx ℤ : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  · norm_num

lemma localWeight_le_one (q : FinPlace k) (e : ℕ) : P.localWeight q e ≤ 1 := by
  rw [localWeight]
  split_ifs with he hdvd
  · exact zero_le_one
  · have hnorm : ‖P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (P.norm_quadChar_le_one q.asIdeal)
    have hre : -1 ≤ (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re :=
      (abs_le.1 ((Complex.abs_re_le_norm _).trans hnorm)).1
    have he_pos : (1 : ℝ) ≤ (q.asIdeal.ramificationIdx ℤ : ℝ) := by
      exact_mod_cast q.asIdeal.ramificationIdx_pos ℤ
    have hdiv : -1 ≤ (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re /
        (q.asIdeal.ramificationIdx ℤ : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  · norm_num

/-- Special to `ℚ`: `P.localWeight q e` coincides with `(1 - chiK P.d (q.q ^ e)) / 2` for `e ≠ 0`. -/
lemma localWeight_rat (P : Parameters ℚ) (q : FinPlace ℚ) {e : ℕ} (he : e ≠ 0) :
    P.localWeight q e = (1 - (chiK P.d (q.q ^ e) : ℝ)) / 2 := by
  have hp : q.q.Prime := by
    have h_up := Nat.absNorm_under_prime q.asIdeal
    have h_pow := (q.asIdeal.under ℤ).absNorm_pow_inertiaDeg q.asIdeal
    have h_mem : (q.q : 𝓞 ℚ) ∈ q.asIdeal := Ideal.absNorm_mem q.asIdeal
    have h_dvd : (q.asIdeal.under ℤ).absNorm ∣ q.q := by
      change (q.asIdeal.under ℤ).absNorm ∣ q.asIdeal.absNorm
      rw [← h_pow]
      exact dvd_pow_self _ (q.asIdeal.inertiaDeg_pos ℤ).ne'
    have h_eq : (q.asIdeal.under ℤ).absNorm = q.q := by
      have h_le : Ideal.span {((q.asIdeal.under ℤ).absNorm : 𝓞 ℚ)} ≤ q.asIdeal := by
        rw [Ideal.span_singleton_le_iff_mem]
        have hu := Ideal.absNorm_mem (q.asIdeal.under ℤ)
        exact (Ideal.mem_comap (f := algebraMap ℤ (𝓞 ℚ))).1 (by simpa using hu)
      have h_norm : q.q ∣ (q.asIdeal.under ℤ).absNorm := by
        have := Ideal.absNorm_dvd_absNorm_of_le h_le
        rwa [New.absNorm_span_natCast_rat] at this
      exact Nat.dvd_antisymm h_dvd h_norm
    rwa [← h_eq]
  have : Fact q.q.Prime := ⟨hp⟩
  have hmem : (q.q : 𝓞 ℚ) ∈ q.asIdeal := Ideal.absNorm_mem q.asIdeal
  have hf1 : q.asIdeal.inertiaDeg ℤ = 1 := by
    have hpow := q.q_eq_pow_inertiaDeg hmem
    exact Nat.pow_right_injective hp.two_le (by simpa [pow_one] using hpow.symm)
  have he1 : q.asIdeal.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr
      (by rw [NumberField.discr_rat]; exact_mod_cast (by simp [hp.ne_one] : ¬q.q ∣ 1)) hmem
  rw [localWeight, ite_eq_right he, hf1, he1, ite_eq_left (one_dvd e), Nat.div_one, Nat.cast_one,
    div_one, P.quadChar_rat q]
  rw [← Int.cast_pow, Complex.intCast_re, map_pow, Int.cast_pow]

/-- If a rational prime `p` splits completely in the intrinsic CM host `P.F = k(√−δ)`, then every
prime `q ∣ p` of `k` has `e(q) = 1`, `f(q) = 1`, and `P.quadChar q.asIdeal = 1`, so
`P.localWeight q e = 0` for every `e`. -/
lemma localWeight_eq_zero_of_splitsCompletely {p : ℕ} (hp : p.Prime)
    (h_spl : SplitsCompletely P.F p) {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) (e : ℕ) :
    P.localWeight q e = 0 := by
  by_cases he : e = 0
  · subst he; simp
  have : Fact p.Prime := ⟨hp⟩
  have hp_mem_q : (p : 𝓞 k) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp).1 hq
  -- Pick a prime ideal `W` of `𝓞 P.F` lying over `q.asIdeal`.
  have h_inj_kF : Function.Injective (algebraMap (𝓞 k) (𝓞 P.F)) := by
    intro a b hab
    apply RingOfIntegers.ext
    have h1 := congrArg ((↑) : 𝓞 P.F → P.F) hab
    exact (algebraMap k P.F).injective h1
  obtain ⟨W, -, hW_prime, hW_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := 𝓞 k) (S := 𝓞 P.F)
      q.asIdeal ⊥ (by simp)
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    apply q.ne_bot
    rw [← hW_over, hbot]
    exact Ideal.comap_bot_of_injective (algebraMap (𝓞 k) (𝓞 P.F)) h_inj_kF
  let w : FinPlace P.F := ⟨W, hW_prime, hW_ne_bot⟩
  have hW_comap : w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := hW_over
  have hp_mem_w : (p : 𝓞 P.F) ∈ w.asIdeal := by
    have h1 : algebraMap (𝓞 k) (𝓞 P.F) (p : 𝓞 k) ∈ w.asIdeal := by
      rwa [← Ideal.mem_comap, hW_comap]
    simpa only [map_natCast] using h1
  have hw_q : w.q = p := h_spl.q_eq hp_mem_w
  have hw_nsq : (p : 𝓞 P.F) ∉ w.asIdeal ^ 2 := h_spl.notMem_sq hp_mem_w
  -- The residue map `𝓞 k / q →+* 𝓞 P.F / w` is injective, forcing `q.q = p`, `f(q) = 1`, and surjectivity.
  let resMap : (𝓞 k ⧸ q.asIdeal) →+* (𝓞 P.F ⧸ w.asIdeal) :=
    Ideal.Quotient.lift q.asIdeal ((Ideal.Quotient.mk w.asIdeal).comp (algebraMap (𝓞 k) (𝓞 P.F)))
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2 (by rwa [← Ideal.mem_comap, hW_comap])
  have h_res_inj : Function.Injective resMap := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 k) (𝓞 P.F) x) = 0 ↔ x ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hW_comap]
  have hfin_w : Finite (𝓞 P.F ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  have hfin_q : Finite (𝓞 k ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
  have hq_le_w : q.q ≤ w.q := by
    change q.asIdeal.absNorm ≤ w.asIdeal.absNorm
    have : Finite (𝓞 P.F ⧸ w.asIdeal.toAddSubgroup) := hfin_w
    have : Finite (𝓞 k ⧸ q.asIdeal.toAddSubgroup) := hfin_q
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
      AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
    exact Nat.card_le_card_of_injective resMap h_res_inj
  have hq_pow : q.q = p ^ q.asIdeal.inertiaDeg ℤ := q.q_eq_pow_inertiaDeg hp_mem_q
  have hf_pos : 0 < q.asIdeal.inertiaDeg ℤ := q.asIdeal.inertiaDeg_pos ℤ
  have hf_eq : q.asIdeal.inertiaDeg ℤ = 1 := by
    by_contra hne
    have hge2 : 2 ≤ q.asIdeal.inertiaDeg ℤ := by omega
    have hlt : p < p ^ q.asIdeal.inertiaDeg ℤ :=
      lt_of_lt_of_le (by nlinarith [hp.two_le] : p < p ^ 2)
        (Nat.pow_le_pow_right hp.pos hge2)
    omega
  have hq_eq_p : q.q = p := by rw [hq_pow, hf_eq, pow_one]
  -- Ramification index `e(q) = 1`, else `(p) ∈ q^2` gives `(p) ∈ w^2`.
  have he_pos : 0 < q.asIdeal.ramificationIdx ℤ := q.asIdeal.ramificationIdx_pos ℤ
  have he_eq : q.asIdeal.ramificationIdx ℤ = 1 := by
    by_contra hne
    have hge2 : 2 ≤ q.asIdeal.ramificationIdx ℤ := by omega
    have hmult := ramificationIdx_eq_multiplicity_natCast hp_mem_q
    have hpow_dvd : q.asIdeal ^ 2 ∣ Ideal.span {(p : 𝓞 k)} := by
      have h1 : q.asIdeal ^ q.asIdeal.ramificationIdx ℤ ∣ Ideal.span {(p : 𝓞 k)} := by
        rw [hmult]
        exact pow_multiplicity_dvd q.asIdeal (Ideal.span {(p : 𝓞 k)})
      exact (pow_dvd_pow q.asIdeal hge2).trans h1
    have hp_in_q2 : (p : 𝓞 k) ∈ q.asIdeal ^ 2 :=
      (Ideal.dvd_iff_le.1 hpow_dvd) (Ideal.subset_span rfl)
    have hle_w : q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) ≤ w.asIdeal := by
      rw [Ideal.map_le_iff_le_comap, hW_comap]
    have hp_in_w2 : (p : 𝓞 P.F) ∈ w.asIdeal ^ 2 := by
      have h1 : algebraMap (𝓞 k) (𝓞 P.F) (p : 𝓞 k) ∈ (q.asIdeal ^ 2).map (algebraMap (𝓞 k) (𝓞 P.F)) :=
        Ideal.mem_map_of_mem _ hp_in_q2
      rw [Ideal.map_pow, sq] at h1
      have hle2 : q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) *
          q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) ≤ w.asIdeal ^ 2 := by
        rw [sq]; exact Ideal.mul_mono hle_w hle_w
      simpa only [map_natCast] using hle2 h1
    exact hw_nsq hp_in_w2
  -- Show `P.δ ∉ q.asIdeal` (else `p = P.d` and `P.d = δ * c ∈ w^2` since `(β_F - star β_F)^2 = -δ`).
  have hδ_not_mem : P.δ ∉ q.asIdeal := by
    intro hδ_mem
    have hq_span : q.asIdeal = Ideal.span {P.δ} := by
      have hle : Ideal.span {P.δ} ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hδ_mem
      have hmax : (Ideal.span {P.δ}).IsMaximal :=
        P.isPrime_span_δ.1.isMaximal P.isPrime_span_δ.2.1
      exact (hmax.eq_of_le q.isPrime.ne_top hle).symm
    have hp_eq_d : p = P.d := by
      rw [← hq_eq_p, FinPlace.q, hq_span, d]
    have hr_sq : (P.betaF - star P.betaF) ^ 2 = -algebraMap (𝓞 k) (𝓞 P.F) P.δ := by
      apply RingOfIntegers.ext
      change (((1 + P.rF) / 2 - star ((1 + P.rF) / 2)) ^ 2 : P.F) = -algebraMap k P.F (P.δ : k)
      simp only [star_div₀, star_add, star_one, star_ofNat, P.star_rF]
      have hsq : P.rF ^ 2 = -algebraMap k P.F (P.δ : k) := P.rF_sq
      linear_combination hsq
    have hδ_in_w : algebraMap (𝓞 k) (𝓞 P.F) P.δ ∈ w.asIdeal := by
      rwa [← Ideal.mem_comap, hW_comap]
    have hr_in_w : P.betaF - star P.betaF ∈ w.asIdeal := by
      have hsq_in : (P.betaF - star P.betaF) ^ 2 ∈ w.asIdeal := by
        rw [hr_sq]; exact w.asIdeal.neg_mem hδ_in_w
      exact w.isPrime.mem_of_pow_mem 2 hsq_in
    have hδ_in_w2 : algebraMap (𝓞 k) (𝓞 P.F) P.δ ∈ w.asIdeal ^ 2 := by
      have h1 : (P.betaF - star P.betaF) ^ 2 ∈ w.asIdeal ^ 2 := by
        rw [sq, sq]; exact Ideal.mul_mem_mul hr_in_w hr_in_w
      rw [hr_sq] at h1
      simpa using (w.asIdeal ^ 2).neg_mem h1
    have hd_in_span : (P.d : 𝓞 k) ∈ Ideal.span {P.δ} := by
      rw [d]; exact Ideal.absNorm_mem (Ideal.span {P.δ})
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hd_in_span
    have hp_in_w2 : (p : 𝓞 P.F) ∈ w.asIdeal ^ 2 := by
      rw [hp_eq_d, show (P.d : 𝓞 P.F) = algebraMap (𝓞 k) (𝓞 P.F) (P.d : 𝓞 k) by simp, hc, map_mul]
      exact (w.asIdeal ^ 2).mul_mem_right _ hδ_in_w2
    exact hw_nsq hp_in_w2
  -- Since `resMap` is an injective map between finite types of the same cardinality `p`, it is surjective.
  have h_res_surj : Function.Surjective resMap := by
    have : Fintype (𝓞 k ⧸ q.asIdeal) := Fintype.ofFinite _
    have : Fintype (𝓞 P.F ⧸ w.asIdeal) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 k ⧸ q.asIdeal) = Fintype.card (𝓞 P.F ⧸ w.asIdeal) := by
      have h1 : q.asIdeal.absNorm = w.asIdeal.absNorm := hq_eq_p.trans hw_q.symm
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
        AddSubgroup.index_eq_card, AddSubgroup.index_eq_card] at h1
      change Nat.card (𝓞 k ⧸ q.asIdeal) = Nat.card (𝓞 P.F ⧸ w.asIdeal) at h1
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    exact ((Fintype.bijective_iff_injective_and_card resMap).2 ⟨h_res_inj, hcard⟩).2
  obtain ⟨y, hy⟩ := h_res_surj (Ideal.Quotient.mk w.asIdeal P.betaF)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx_sub : algebraMap (𝓞 k) (𝓞 P.F) x - P.betaF ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact sub_eq_zero.2 hy
  have h_root : x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal := by
    rw [← hW_comap, Ideal.mem_comap, map_add, map_sub, map_pow]
    have hβ_zero : P.betaF ^ 2 - P.betaF +
        algebraMap (𝓞 k) (𝓞 P.F) P.four_dvd_one_add_δ.choose = 0 := by
      have h4eq : (4 : 𝓞 P.F) * (P.betaF ^ 2 - P.betaF +
          algebraMap (𝓞 k) (𝓞 P.F) P.four_dvd_one_add_δ.choose) = 0 := by
        have hchoose : (4 : 𝓞 P.F) * algebraMap (𝓞 k) (𝓞 P.F) P.four_dvd_one_add_δ.choose =
            1 + algebraMap (𝓞 k) (𝓞 P.F) P.δ := by
          have := congrArg (algebraMap (𝓞 k) (𝓞 P.F)) P.four_dvd_one_add_δ.choose_spec
          simpa only [map_add, map_one, map_mul, map_ofNat] using this.symm
        have hst : star P.betaF = 1 - P.betaF := eq_sub_of_add_eq' P.betaF_add_star
        have hprod := P.four_mul_betaF_mul_star
        rw [hst] at hprod
        linear_combination hchoose - hprod
      exact mul_left_cancel₀ (by norm_num : (4 : 𝓞 P.F) ≠ 0) (by simpa using h4eq)
    have hdiff : algebraMap (𝓞 k) (𝓞 P.F) x ^ 2 - algebraMap (𝓞 k) (𝓞 P.F) x +
        algebraMap (𝓞 k) (𝓞 P.F) P.four_dvd_one_add_δ.choose =
        (algebraMap (𝓞 k) (𝓞 P.F) x - P.betaF) * (algebraMap (𝓞 k) (𝓞 P.F) x + P.betaF - 1) := by
      linear_combination hβ_zero
    rw [hdiff]
    exact w.asIdeal.mul_mem_right _ hx_sub
  have hq_one : P.quadChar q.asIdeal = 1 := by
    rw [P.quadChar_apply_prime, New.quadCharPrime, ite_eq_right hδ_not_mem,
      dite_eq_left P.four_dvd_one_add_δ, ite_eq_left ⟨x, h_root⟩]
  rw [localWeight, ite_eq_right he, hf_eq, he_eq, ite_eq_left (one_dvd e), hq_one]
  simp

/-! ### The cyclotomic tower `E_s = F(ζ_{q₁})`, per-place CM type, rows and coordinates -/

/-- The cyclotomic extension `E_s = F(ζ_{q₁})` over the intrinsic CM host `F = k(√−δ)`. -/
def E : Type := CyclotomicField (P.q₁ s) P.F
  deriving Field, Algebra P.F, NumberField

/-- The infinite places of `E_s = F(ζ_{q₁})` at level `s`. -/
protected abbrev Φ : Type := InfinitePlace (P.E s)

instance : IsCyclotomicExtension {P.q₁ s} P.F (P.E s) := CyclotomicField.isCyclotomicExtension ..

instance instAlgebrakE : Algebra k (P.E s) :=
  ((algebraMap P.F (P.E s)).comp (algebraMap k P.F)).toAlgebra

instance : IsScalarTower k P.F (P.E s) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : IsScalarTower ℚ k (P.E s) :=
  IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ (P.E s) q = algebraMap P.F (P.E s) (algebraMap k P.F (algebraMap ℚ k q))
    rw [← IsScalarTower.algebraMap_apply ℚ k P.F, ← IsScalarTower.algebraMap_apply ℚ P.F (P.E s)]

/-- A chosen primitive `q₁`-th root of unity `ζ` in `E_s`. -/
def ζ : P.E s := zeta (P.q₁ s) P.F (P.E s)

lemma isPrimitiveRoot_zeta {P : Parameters k} {s : ℕ} : IsPrimitiveRoot (P.ζ s) (P.q₁ s) :=
  zeta_spec ..

instance : IsTotallyComplex (P.E s) := isTotallyComplex_of_algebra P.F _

instance : IsAbelianGalois P.F (P.E s) := isAbelianGalois {P.q₁ s} P.F (P.E s)

instance instAlgebraEOmega : Algebra (P.E s) Ω :=
  (IsAlgClosed.lift : P.E s →ₐ[ℚ] Ω).toRingHom.toAlgebra

instance : EmbeddedNumberField (P.E s) where

instance : IsCMField (P.E s) := by
  refine isCMField_of_forall_exists_conj P.F fun x ↦ ?_
  have hx : x ∈ Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (isPrimitiveRoot_zeta (P := P) (s := s))]
    trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro _ rfl
    refine ⟨(P.ζ s)⁻¹, fun φ ↦ ?_⟩
    have hnorm : ‖φ (P.ζ s)‖ = 1 :=
      ((isPrimitiveRoot_zeta (P := P) (s := s)).map_of_injective φ.injective).norm'_eq_one
        (NeZero.ne _)
    rw [map_inv₀, Complex.inv_eq_conj hnorm]
    rfl
  · intro a
    exact ⟨algebraMap P.F (P.E s) (star a), fun φ ↦
      map_star_complex (φ.comp (algebraMap P.F (P.E s))) a⟩
  · rintro _ _ _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
    exact ⟨ya + yb, fun φ ↦ by simp [map_add, hya φ, hyb φ]⟩
  · rintro _ _ _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
    exact ⟨ya * yb, fun φ ↦ by simp [map_mul, hya φ, hyb φ]⟩

/-- The image of `r_F = √−δ` in `E_s = F(ζ_{q₁})`. -/
abbrev rE : P.E s := algebraMap P.F (P.E s) P.rF

/-- Every infinite place `v` of `E_s` is induced by a unique embedding `φ : E_s →+* ℂ` with
`0 < (φ r_E).im` (equivalently `0 < (φ j₀).im`, per-place CM type without assuming `Φ_v(j) = i/√d`). -/
lemma existsUnique_embOfPlace (v : P.Φ s) :
    ∃! φ : P.E s →+* ℂ, InfinitePlace.mk φ = v ∧ 0 < (φ (P.rE s)).im := by
  have h_im_ne (φ : P.E s →+* ℂ) : (φ (P.rE s)).im ≠ 0 :=
    (P.conj_map_rF_eq_neg (φ.comp (algebraMap P.F (P.E s)))).2
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases lt_or_gt_of_ne (h_im_ne v.embedding) with hneg | hpos
    · refine ⟨(starRingEnd ℂ).comp v.embedding, ?_, ?_⟩
      · have h_conj : (starRingEnd ℂ).comp v.embedding = ComplexEmbedding.conjugate v.embedding :=
          RingHom.ext fun _ ↦ rfl
        rw [h_conj, mk_conjugate_eq, mk_embedding]
      · simp only [RingHom.comp_apply, Complex.conj_im]; linarith
    · exact ⟨v.embedding, mk_embedding v, hpos⟩
  · rintro φ ψ ⟨hφ, hφ_pos⟩ ⟨hψ, hψ_pos⟩
    obtain h_eq | h_conj := mk_eq_iff.1 (hφ.trans hψ.symm)
    · exact h_eq
    · have him : -(φ (P.rE s)).im = (ψ (P.rE s)).im := by
        have h1 := congrArg Complex.im (RingHom.congr_fun h_conj (P.rE s))
        simpa [ComplexEmbedding.conjugate, Complex.conj_im] using h1
      linarith

/-- The unique complex embedding of `E_s` inducing `v` with `0 < (Φ v r_F).im`. -/
def embOfPlace (v : P.Φ s) : P.E s →+* ℂ :=
  (P.existsUnique_embOfPlace s v).choose

lemma mk_embOfPlace (v : P.Φ s) : InfinitePlace.mk (P.embOfPlace s v) = v :=
  (P.existsUnique_embOfPlace s v).choose_spec.1.1

lemma embOfPlace_rE_im_pos (v : P.Φ s) : 0 < (P.embOfPlace s v (P.rE s)).im :=
  (P.existsUnique_embOfPlace s v).choose_spec.1.2

lemma embOfPlace_eq_of_mk_eq {v : P.Φ s} {φ : P.E s →+* ℂ}
    (hmk : InfinitePlace.mk φ = v) (him : 0 < (φ (P.rE s)).im) : φ = P.embOfPlace s v :=
  (P.existsUnique_embOfPlace s v).choose_spec.2 φ ⟨hmk, him⟩

/-- The intrinsic CM type of `E_s = F(ζ_{q₁})`: at every place `v`, the unique embedding inducing
`v` with `0 < (Φ v r_F).im` (equivalently `0 < (Φ v j₀).im`). -/
instance : CMType (P.E s) where
  Φ v := P.embOfPlace s v
  mk_Φ := P.mk_embOfPlace s

lemma phi_rE_im_pos (v : P.Φ s) : 0 < (Φ v (P.rE s)).im :=
  P.embOfPlace_rE_im_pos s v

/-- The involution `star` of `E_s` inverts `ζ`. -/
@[simp]
lemma star_zeta {P : Parameters k} {s : ℕ} : star (P.ζ s) = (P.ζ s)⁻¹ := by
  let v₀ : P.Φ s := Classical.choice inferInstance
  have h_norm : ‖Φ v₀ (P.ζ s)‖ = 1 :=
    (isPrimitiveRoot_zeta.map_of_injective (Φ v₀).injective).norm'_eq_one (NeZero.ne _)
  exact (Φ v₀).injective (by simp [Complex.inv_eq_conj h_norm])

/-- The base place `(ς₀, 1)` of `E_s`, induced by a fixed `F`-embedding `E_s →ₐ[F] ℂ`. -/
def basePlaceE : P.Φ s :=
  InfinitePlace.mk (lift : P.E s →ₐ[P.F] ℂ).toRingHom

lemma embOfPlace_basePlaceE :
    Φ (P.basePlaceE s) = (lift : P.E s →ₐ[P.F] ℂ).toRingHom := by
  refine (P.embOfPlace_eq_of_mk_eq s (v := P.basePlaceE s) rfl ?_).symm
  have h1 : (lift : P.E s →ₐ[P.F] ℂ) (P.rE s) = P.sqrtNegDeltaC :=
    (lift : P.E s →ₐ[P.F] ℂ).commutes P.rF
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, sqrtNegDeltaC]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add]
  exact Real.sqrt_pos.2 (P.δ_totPos P.baseEmb)

/-- The row `ς = τ|_k : InfinitePlace k` of an infinite place `τ` of `E_s`. -/
def placeRow (v : P.Φ s) : InfinitePlace k :=
  v.comap (algebraMap k (P.E s))

lemma placeRow_embedding (v : P.Φ s) :
    (P.placeRow s v).embedding = (Φ v).comp (algebraMap k (P.E s)) := by
  have hmk : InfinitePlace.mk ((Φ v).comp (algebraMap k (P.E s))) = P.placeRow s v := by
    conv_rhs => rw [placeRow, ← mk_Φ v, comap_mk]
  rw [← hmk]
  exact InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)

@[simp]
lemma placeRow_basePlaceE : P.placeRow s (P.basePlaceE s) = P.basePlace := by
  have h : (Φ (P.basePlaceE s)).comp (algebraMap k (P.E s)) = P.baseEmb := by
    ext a
    rw [RingHom.comp_apply, P.embOfPlace_basePlaceE s]
    change (lift : P.E s →ₐ[P.F] ℂ) (algebraMap P.F (P.E s) (P.baseToF a)) = P.baseEmb a
    rw [(lift : P.E s →ₐ[P.F] ℂ).commutes]
    rfl
  rw [← InfinitePlace.mk_embedding (P.placeRow s (P.basePlaceE s)), P.placeRow_embedding s, h,
    baseEmb, InfinitePlace.mk_embedding]

/-- **Per-place `r_F` identity (Steer `#1239` Section A):**
`Φ v (r_F) = i · √(ς_v(δ))`, depending explicitly on the row `ς_v = P.placeRow s v`. -/
lemma phi_rE (v : P.Φ s) :
    Φ v (P.rE s) = Complex.I * (Real.sqrt ((P.placeRow s v).embedding (P.δ : k)).re : ℂ) := by
  have hconj := P.conj_map_rF_eq_neg ((Φ v).comp (algebraMap P.F (P.E s)))
  have hre : (Φ v (P.rE s)).re = 0 := by
    have h1 := congrArg Complex.re hconj.1
    change (Φ v (P.rE s)).re = -(Φ v (P.rE s)).re at h1
    linarith
  have hpos : 0 < (Φ v (P.rE s)).im := P.phi_rE_im_pos s v
  have hsq : (Φ v (P.rE s)) ^ 2 = -(P.placeRow s v).embedding (P.δ : k) := by
    rw [← map_pow, rE, ← map_pow, P.rF_sq, map_neg, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
    exact congrArg Neg.neg (RingHom.congr_fun (P.placeRow_embedding s v).symm (P.δ : k))
  have him_sq : (Φ v (P.rE s)).im ^ 2 = ((P.placeRow s v).embedding (P.δ : k)).re := by
    have h1 := congrArg Complex.re hsq
    rw [sq, Complex.mul_re, hre, Complex.neg_re] at h1
    nlinarith
  have him_eq : (Φ v (P.rE s)).im = Real.sqrt ((P.placeRow s v).embedding (P.δ : k)).re := by
    rw [← him_sq, Real.sqrt_sq hpos.le]
  apply Complex.ext
  · simp [hre]
  · simp [him_eq]

/-- **Per-place Weil coordinate `j₀` identity (Steer `#1239` Section A):**
`Φ v (j₀) = i / √(ς_v(δ))` (specialises to `i / √d` at `k = ℚ`). -/
lemma phi_j₀ (v : P.Φ s) :
    Φ v (algebraMap P.F (P.E s) P.j₀) =
      Complex.I / (Real.sqrt ((P.placeRow s v).embedding (P.δ : k)).re : ℂ) := by
  have hpos : 0 < Real.sqrt ((P.placeRow s v).embedding (P.δ : k)).re :=
    Real.sqrt_pos.2 (P.δ_totPos (P.placeRow s v).embedding)
  have hne : (Real.sqrt ((P.placeRow s v).embedding (P.δ : k)).re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hpos.ne'
  rw [j₀, map_neg, map_inv₀, map_neg, map_inv₀]
  change -(Φ v (P.rE s))⁻¹ = _
  rw [P.phi_rE s v]
  field_simp [hne]
  rw [Complex.I_sq]

/-- The complex `q₁`-th root of unity `Φ basePlaceE ζ`. -/
def zetaC : ℂ := Φ (P.basePlaceE s) (P.ζ s)

lemma isPrimitiveRoot_zetaC : IsPrimitiveRoot (P.zetaC s) (P.q₁ s) :=
  isPrimitiveRoot_zeta.map_of_injective (Φ (P.basePlaceE s)).injective

lemma existsUnique_placeCoord (v : P.Φ s) :
    ∃! c : (ZMod (P.q₁ s))ˣ, Φ v (P.ζ s) = P.zetaC s ^ (c : ZMod (P.q₁ s)).val := by
  have h0 : IsPrimitiveRoot (P.zetaC s) (P.q₁ s) := P.isPrimitiveRoot_zetaC s
  have hv : IsPrimitiveRoot (Φ v (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective (Φ v).injective
  obtain ⟨m, hm_lt, hm_eq⟩ := h0.eq_pow_of_pow_eq_one hv.pow_eq_one
  have hm_cop : m.Coprime (P.q₁ s) :=
    (h0.pow_iff_coprime (NeZero.pos _) m).1 (hm_eq.symm ▸ hv)
  let c : (ZMod (P.q₁ s))ˣ := ZMod.unitOfCoprime m hm_cop
  refine ⟨c, ?_, ?_⟩
  · dsimp only
    have hc_val : (c : ZMod (P.q₁ s)).val = m := by
      change (m : ZMod (P.q₁ s)).val = m
      exact ZMod.val_natCast_of_lt hm_lt
    rw [hc_val, hm_eq]
  · intro c' hc'
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime]
    have hpow : P.zetaC s ^ (c' : ZMod (P.q₁ s)).val = P.zetaC s ^ m := hc'.symm.trans hm_eq.symm
    have heq : (c' : ZMod (P.q₁ s)).val = m := h0.pow_inj (ZMod.val_lt _) hm_lt hpow
    rw [← heq, ZMod.natCast_zmod_val]

/-- The cyclotomic coordinate `c ∈ (ℤ/q₁)ˣ` of an infinite place `v` of `E_s`. -/
def placeCoord (v : P.Φ s) : (ZMod (P.q₁ s))ˣ :=
  (P.existsUnique_placeCoord s v).choose

lemma phi_zeta_eq_zetaC_pow (v : P.Φ s) :
    Φ v (P.ζ s) = P.zetaC s ^ (P.placeCoord s v : ZMod (P.q₁ s)).val :=
  (P.existsUnique_placeCoord s v).choose_spec.1

lemma placeCoord_eq_iff (v : P.Φ s) (c : (ZMod (P.q₁ s))ˣ) :
    P.placeCoord s v = c ↔ Φ v (P.ζ s) = P.zetaC s ^ (c : ZMod (P.q₁ s)).val :=
  ⟨fun h ↦ h ▸ P.phi_zeta_eq_zetaC_pow s v,
    fun h ↦ ((P.existsUnique_placeCoord s v).choose_spec.2 c h).symm⟩

@[simp]
lemma placeCoord_basePlaceE : P.placeCoord s (P.basePlaceE s) = 1 := by
  rw [P.placeCoord_eq_iff s]
  have hgt : 1 < P.q₁ s :=
    lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _))
  have h1 : ((1 : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val = 1 := by
    simpa using ZMod.val_natCast_of_lt hgt
  rw [h1, pow_one]
  rfl

/-- For a divisor `m` of `q₁`, the reduction modulo `m` of `P.placeCoord s v`. -/
def placeClass {s m : ℕ} (h_dvd : m ∣ P.q₁ s) (v : P.Φ s) : (ZMod m)ˣ :=
  ZMod.unitsMap h_dvd (P.placeCoord s v)

/-- The pair `(placeRow, placeCoord)` uniquely determines an infinite place of `E_s = F(ζ_{q₁})`. -/
lemma placeRow_placeCoord_injective :
    Function.Injective fun v : P.Φ s ↦ (P.placeRow s v, P.placeCoord s v) := by
  intro v w h
  have hrow : P.placeRow s v = P.placeRow s w := congrArg Prod.fst h
  have hcoord : P.placeCoord s v = P.placeCoord s w := congrArg Prod.snd h
  have h_on_F : ∀ c : P.F, Φ v (algebraMap P.F (P.E s) c) = Φ w (algebraMap P.F (P.E s) c) := by
    intro c
    have hc : c ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc
    · rintro _ rfl
      change Φ v (P.rE s) = Φ w (P.rE s)
      rw [P.phi_rE s v, P.phi_rE s w, hrow]
    · intro a
      rw [← IsScalarTower.algebraMap_apply k P.F (P.E s)]
      have hv := RingHom.congr_fun (P.placeRow_embedding s v) a
      have hw := RingHom.congr_fun (P.placeRow_embedding s w) a
      rw [hrow] at hv
      exact hv.symm.trans hw
    · intro a b _ _ ha hb; simp [map_add, ha, hb]
    · intro a b _ _ ha hb; simp [map_mul, ha, hb]
  have h_eq_Φ : Φ v = Φ w := by
    ext x
    have hx : x ∈ Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (isPrimitiveRoot_zeta (P := P) (s := s))]
      trivial
    refine Algebra.adjoin_induction ?_ h_on_F ?_ ?_ hx
    · rintro _ rfl
      rw [P.phi_zeta_eq_zetaC_pow s v, P.phi_zeta_eq_zetaC_pow s w, hcoord]
    · intro a b _ _ ha hb; simp [map_add, ha, hb]
    · intro a b _ _ ha hb; simp [map_mul, ha, hb]
  rw [← mk_Φ v, ← mk_Φ w, h_eq_Φ]

/-! ### Galois subgroup `P.galSubgroup s ≤ (ℤ/q₁)ˣ` and row-wise `MulAction` -/

lemma pow_eq_pow_of_modEq {M : Type*} [CommMonoid M] {ζ : M} {n a b : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (h : a ≡ b [MOD n]) : ζ ^ a = ζ ^ b := by
  have h1 (m : ℕ) : ζ ^ m = ζ ^ (m % n) := by
    conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [h1 a, h1 b, h]

lemma exists_galToUnits (g : Gal(P.E s / P.F)) :
    ∃ c : (ZMod (P.q₁ s))ˣ, g (P.ζ s) = P.ζ s ^ (c : ZMod (P.q₁ s)).val := by
  have hg : IsPrimitiveRoot (g (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective g.injective
  obtain ⟨m, hm_lt, hm_eq⟩ := isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one hg.pow_eq_one
  have hcop : m.Coprime (P.q₁ s) :=
    (isPrimitiveRoot_zeta.pow_iff_coprime (NeZero.pos _) m).1 (hm_eq.symm ▸ hg)
  let u : (ZMod (P.q₁ s))ˣ := ZMod.unitOfCoprime m hcop
  refine ⟨u, ?_⟩
  have hval : (u : ZMod (P.q₁ s)).val = m := by
    change (m : ZMod (P.q₁ s)).val = m
    exact ZMod.val_natCast_of_lt hm_lt
  rw [hval, hm_eq]

/-- The injective homomorphism `Gal(E_s / F) →* (ℤ/q₁)ˣ` reading off the action on `ζ`. -/
def galToUnits : Gal(P.E s / P.F) →* (ZMod (P.q₁ s))ˣ where
  toFun g := (P.exists_galToUnits s g).choose
  map_one' := by
    have h0 := (P.exists_galToUnits s 1).choose_spec
    have h1 : (1 : ZMod (P.q₁ s)).val = 1 := by
      have hlt : 1 < P.q₁ s := by
        have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
        omega
      simpa using ZMod.val_natCast_of_lt hlt
    have heq : P.ζ s ^ ((P.exists_galToUnits s 1).choose : ZMod (P.q₁ s)).val =
        P.ζ s ^ (1 : ZMod (P.q₁ s)).val := by
      simpa [h1] using h0.symm
    have hmod := isPrimitiveRoot_zeta.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) heq
    exact Units.ext ((ZMod.val_injective (P.q₁ s)) hmod)
  map_mul' g₁ g₂ := by
    have h1 := (P.exists_galToUnits s g₁).choose_spec
    have h2 := (P.exists_galToUnits s g₂).choose_spec
    have h12 := (P.exists_galToUnits s (g₁ * g₂)).choose_spec
    set u₁ := (P.exists_galToUnits s g₁).choose
    set u₂ := (P.exists_galToUnits s g₂).choose
    set u₁₂ := (P.exists_galToUnits s (g₁ * g₂)).choose
    have heq : P.ζ s ^ (u₁₂ : ZMod (P.q₁ s)).val =
        P.ζ s ^ ((u₁ * u₂ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val := by
      have hstep : P.ζ s ^ (u₁₂ : ZMod (P.q₁ s)).val =
          P.ζ s ^ ((u₁ : ZMod (P.q₁ s)).val * (u₂ : ZMod (P.q₁ s)).val) := by
        rw [← h12, AlgEquiv.mul_apply, h2, map_pow, h1, ← pow_mul]
      rw [hstep]
      have hmod : ((u₁ : ZMod (P.q₁ s)).val * (u₂ : ZMod (P.q₁ s)).val) ≡
          ((u₁ * u₂ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val [MOD P.q₁ s] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp
      exact pow_eq_pow_of_modEq isPrimitiveRoot_zeta hmod
    have hmod := isPrimitiveRoot_zeta.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) heq
    exact Units.ext ((ZMod.val_injective (P.q₁ s)) hmod)

lemma galToUnits_spec (g : Gal(P.E s / P.F)) :
    g (P.ζ s) = P.ζ s ^ (P.galToUnits s g : ZMod (P.q₁ s)).val :=
  (P.exists_galToUnits s g).choose_spec

lemma galToUnits_injective : Function.Injective (P.galToUnits s) := by
  intro g₁ g₂ h
  have hζ : g₁ (P.ζ s) = g₂ (P.ζ s) := by
    rw [P.galToUnits_spec s g₁, P.galToUnits_spec s g₂, h]
  have h_adjoin : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top isPrimitiveRoot_zeta
  have h_alg : g₁.toAlgHom = g₂.toAlgHom := by
    refine AlgHom.ext fun x ↦ ?_
    let eqE : Subalgebra P.F (P.E s) := AlgHom.equalizer g₁.toAlgHom g₂.toAlgHom
    have hle : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) ≤ eqE := by
      rw [Algebra.adjoin_le_iff]; rintro z rfl; exact hζ
    exact hle (h_adjoin.symm ▸ Algebra.mem_top)
  exact AlgEquiv.ext fun x ↦ AlgHom.congr_fun h_alg x

/-- The subgroup `H ≤ (ℤ/q₁)ˣ` corresponding to `Gal(E_s / F)`. -/
def galSubgroup : Subgroup (ZMod (P.q₁ s))ˣ := (P.galToUnits s).range

/-- The isomorphism `P.galSubgroup s ≃* Gal(E_s / F)`. -/
def galOfSubgroup : P.galSubgroup s ≃* Gal(P.E s / P.F) :=
  (MulEquiv.ofBijective (P.galToUnits s).rangeRestrict
    ⟨fun _ _ h ↦ P.galToUnits_injective s (congrArg Subtype.val h),
      (P.galToUnits s).rangeRestrict_surjective⟩).symm

lemma galOfSubgroup_zeta (u : P.galSubgroup s) :
    P.galOfSubgroup s u (P.ζ s) = P.ζ s ^ (u.1 : ZMod (P.q₁ s)).val := by
  have h1 := P.galToUnits_spec s (P.galOfSubgroup s u)
  have h2 : P.galToUnits s (P.galOfSubgroup s u) = u.1 :=
    congrArg Subtype.val ((P.galOfSubgroup s).symm_apply_apply u)
  rw [h1, h2]

/-- Row-wise action of `P.galSubgroup s` on `P.Φ s`. -/
instance instMulActionGalSubgroup : MulAction (P.galSubgroup s) (P.Φ s) where
  smul u v := InfinitePlace.mk ((Φ v).comp (P.galOfSubgroup s u).toRingHom)
  one_smul v := by
    change InfinitePlace.mk ((Φ v).comp (P.galOfSubgroup s 1).toRingHom) = v
    rw [map_one]
    exact mk_Φ v
  mul_smul u₁ u₂ v := by
    have h_emb (u : P.galSubgroup s) (w : P.Φ s) :
        Φ (InfinitePlace.mk ((Φ w).comp (P.galOfSubgroup s u).toRingHom)) =
          (Φ w).comp (P.galOfSubgroup s u).toRingHom := by
      refine (P.embOfPlace_eq_of_mk_eq s rfl ?_).symm
      change 0 < (Φ w (P.galOfSubgroup s u (P.rE s))).im
      rw [rE, (P.galOfSubgroup s u).commutes]
      exact P.phi_rE_im_pos s w
    change InfinitePlace.mk ((Φ v).comp (P.galOfSubgroup s (u₁ * u₂)).toRingHom) =
      InfinitePlace.mk ((Φ (InfinitePlace.mk ((Φ v).comp (P.galOfSubgroup s u₂).toRingHom))).comp
        (P.galOfSubgroup s u₁).toRingHom)
    rw [h_emb u₂ v, map_mul, RingHom.comp_assoc]
    congr 1
    ext x
    have hcomm : P.galOfSubgroup s u₁ * P.galOfSubgroup s u₂ =
        P.galOfSubgroup s u₂ * P.galOfSubgroup s u₁ := mul_comm _ _
    exact congrArg (Φ v) (AlgEquiv.congr_fun hcomm x)

lemma galOfSubgroup_algebraMap_k (u : P.galSubgroup s) (a : k) :
    P.galOfSubgroup s u (algebraMap k (P.E s) a) = algebraMap k (P.E s) a := by
  rw [IsScalarTower.algebraMap_apply k P.F (P.E s)]
  exact (P.galOfSubgroup s u).commutes _

lemma star_algebraMap_k (a : k) :
    star (algebraMap k (P.E s) a) = algebraMap k (P.E s) a := by
  have h_emb : Φ (P.basePlaceE s) (star (algebraMap k (P.E s) a)) =
      Φ (P.basePlaceE s) (algebraMap k (P.E s) a) := by
    rw [map_star_complex]
    have h_real := NumberField.IsTotallyReal.complexEmbedding_isReal
      ((Φ (P.basePlaceE s)).comp (algebraMap k (P.E s)))
    exact congrArg (fun f : k →+* ℂ ↦ f a) (NumberField.ComplexEmbedding.isReal_iff.1 h_real)
  exact (Φ (P.basePlaceE s)).injective h_emb

/-- Given `P.q₁ s * P.d ∣ N` and `u : (ZMod N)ˣ` reducing to `1` modulo `P.q₁ s * P.d`, there exists
`g ∈ Gal(Ω / P.E s)` with `cyclotomicCharMod Ω N g = u` (holds unconditionally for every totally
real `k` on the intrinsic CM host `F = k(√−δ)`). -/
private lemma exists_mem_cycloField_sq_eq_neg_d {d : ℕ} [Fact d.Prime] [Fact (d % 4 = 3)] :
    ∃ g : Ω, g ∈ cycloField d ∧ g ^ 2 = -(d : Ω) := by
  have hζd : IsPrimitiveRoot (zeta d ℚ (cycloField d)) d := zeta_spec ..
  let g0 : cycloField d := gaussSum ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom _))
    (AddChar.zmodChar d hζd.pow_eq_one)
  have h_neg_one : quadraticChar (ZMod d) (-1) = -1 := by
    simp [quadraticCharFun, ZMod.exists_sq_eq_neg_one_iff, (Fact.out : d % 4 = 3)]
  have h_ne_one : (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom (cycloField d)) ≠ 1 :=
    MulChar.ne_one_iff.2 ⟨-1, by simp [h_neg_one, neg_eq_self]⟩
  have hg0_sq : g0 ^ 2 = -(d : cycloField d) := by
    dsimp only [g0]
    rw [gaussSum_sq h_ne_one ((quadraticChar_isQuadratic (ZMod d)).comp (Int.castRingHom (cycloField d)))
      (AddChar.zmodChar_primitive_of_primitive_root d hζd)]
    simp [h_neg_one]
  refine ⟨g0.val, g0.2, ?_⟩
  simpa [map_neg, map_natCast] using congrArg (cycloField d).val hg0_sq

lemma exists_gal_cyclotomicCharMod_eq_of_unitsMap_eq_one (P : Parameters k) (s N : ℕ) [NeZero N]
    (hN : P.q₁ s * P.d ∣ N) (u : (ZMod N)ˣ) (hu : ZMod.unitsMap hN u = 1) :
    ∃ g : Gal(Ω / P.E s), cyclotomicCharMod Ω N g = u := by
  by_cases hk : 1 < Module.finrank ℚ k
  · have hq_dvd : P.q₁ s ∣ N := (dvd_mul_right (P.q₁ s) P.d).trans hN
    have hu_q : ZMod.unitsMap hq_dvd u = 1 := by
      rw [← ZMod.unitsMap_comp (dvd_mul_right (P.q₁ s) P.d) hN, MonoidHom.comp_apply, hu, map_one]
    have h_norm : (Algebra.norm ℤ (-P.δ)).natAbs = P.d := by
      have h_ideal : Ideal.span {(-P.δ : 𝓞 k)} = Ideal.span {P.δ} := by
        simp [Ideal.span_singleton_neg]
      rw [← Ideal.absNorm_span_singleton, h_ideal]
      rfl
    exact exists_gal_cyclotomicCharMod_eq_of_sq_eq_primeNorm hk P.finrank_k_F P.d_prime
      (by have := P.thirteen_le_d; omega) P.d_not_dvd_discr h_norm
      (by simpa [map_neg] using P.rF_sq) (P.abelianConductor_dvd_q₀.mul_right _)
      isPrimitiveRoot_zeta
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top isPrimitiveRoot_zeta) hq_dvd u hu_q
  · have hk1 : Module.finrank ℚ k = 1 := le_antisymm (not_lt.1 hk) Module.finrank_pos
    have h_surj : Function.Surjective (algebraMap ℚ k) := by
      have h_eq : (Algebra.linearMap ℚ k).range = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj (algebraMap ℚ k).injective, Module.finrank_self, hk1])
      intro x
      exact (Submodule.eq_top_iff'.1 h_eq) x
    have h_int_of_ok (x : 𝓞 k) : ∃ m : ℤ, x = (m : 𝓞 k) := by
      obtain ⟨q, hq⟩ := h_surj (x : k)
      have hq_int : IsIntegral ℤ q := by
        obtain ⟨p, hp_mon, hp_eval⟩ := x.2
        refine ⟨p, hp_mon, (algebraMap ℚ k).injective ?_⟩
        rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq ℤ ℚ k, hq]
        exact hp_eval
      obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq_int
      exact ⟨m, RingOfIntegers.ext (by simpa [map_intCast] using hq.symm)⟩
    obtain ⟨m, hm⟩ := h_int_of_ok P.δ
    have hm_pos : 0 < m := by
      have h := P.δ_totPos P.baseEmb
      rw [hm] at h
      exact_mod_cast (show 0 < (m : ℝ) by simpa using h)
    have hm_eq : m = (P.d : ℤ) := by
      have h_norm : (Algebra.norm ℤ P.δ).natAbs = P.d := by
        rw [← Ideal.absNorm_span_singleton]; rfl
      have h_mnorm : Algebra.norm ℤ (m : 𝓞 k) = m ^ Module.finrank ℚ k := by
        have h1 : Algebra.norm ℚ (m : k) = (m : ℚ) ^ Module.finrank ℚ k := by
          simpa using Algebra.norm_algebraMap (R := ℚ) (S := k) (m : ℚ)
        have h2 : algebraMap ℤ ℚ (Algebra.norm ℤ (m : 𝓞 k)) = Algebra.norm ℚ (m : k) := by
          simpa using Algebra.coe_norm_int (m : 𝓞 k)
        have h3 : (Algebra.norm ℤ (m : 𝓞 k) : ℚ) = (m ^ Module.finrank ℚ k : ℚ) := by
          simpa using h2.trans h1
        exact_mod_cast h3
      rw [hm, h_mnorm, hk1, pow_one] at h_norm
      omega
    obtain ⟨c, hc⟩ := P.eight_dvd_δ_add_one
    obtain ⟨t, rfl⟩ := h_int_of_ok c
    have hd_mod8 : P.d % 8 = 7 := by
      have h_eq : (P.d : ℤ) + 1 = 8 * t := by
        have h1 := congrArg (fun x : 𝓞 k ↦ (x : k)) hc
        rw [hm, hm_eq] at h1
        exact Int.cast_injective (α := k) (by simpa [map_add, map_mul, map_ofNat] using h1)
      omega
    have : PrimeSevenModEight P.d := ⟨hd_mod8⟩
    obtain ⟨g₀, hg₀⟩ := cyclotomicCharMod_surjective N u
    have h_unitsMap {M : ℕ} [NeZero M] (h_dvd : M ∣ N) (g : Gal(Ω / ℚ)) :
        ZMod.unitsMap h_dvd (cyclotomicCharMod Ω N g) = cyclotomicCharMod Ω M g := by
      ext
      change ZMod.castHom h_dvd (ZMod M) (cyclotomicCharMod Ω N g).val =
        (cyclotomicCharMod Ω M g).val
      let a : ℕ := (cyclotomicCharMod Ω N g).val.val
      have ha : (cyclotomicCharMod Ω N g).val = (a : ZMod N) := by simp [a]
      have hM : (cyclotomicCharMod Ω M g).val = (a : ZMod M) :=
        cyclotomicCharMod_eq_of_dvd h_dvd ha
      rw [ha, hM, map_natCast]
    have hg₀_q : cyclotomicCharMod Ω (P.q₁ s * P.d) g₀ = 1 := by
      rw [← h_unitsMap hN g₀, hg₀, hu]
    have hg₀_d : cyclotomicCharMod Ω P.d g₀ = 1 :=
      cyclotomicCharMod_eq_one_of_dvd (dvd_mul_left P.d (P.q₁ s)) hg₀_q
    have hg₀_q₁ : cyclotomicCharMod Ω (P.q₁ s) g₀ = 1 :=
      cyclotomicCharMod_eq_one_of_dvd (dvd_mul_right (P.q₁ s) P.d) hg₀_q
    have hg₀_rF : g₀ (algebraMap (P.E s) Ω (P.rE s)) = algebraMap (P.E s) Ω (P.rE s) := by
      obtain ⟨g, h_mem, h_sq1⟩ := exists_mem_cycloField_sq_eq_neg_d (d := P.d)
      have h_sq2 : (algebraMap (P.E s) Ω (P.rE s)) ^ 2 = -(P.d : Ω) := by
        rw [← map_pow, rE, ← map_pow, P.rF_sq, hm, hm_eq]
        simp
      have h_fix : g₀ g = g := h_mem ⟨g₀, hg₀_d⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h_sq2.trans h_sq1.symm) with h | h
      · rw [h, h_fix]
      · rw [h, map_neg, h_fix]
    have hg₀_F (c : P.F) :
        g₀ (algebraMap (P.E s) Ω (algebraMap P.F (P.E s) c)) =
          algebraMap (P.E s) Ω (algebraMap P.F (P.E s) c) := by
      let T : Subalgebra k P.F :=
        { carrier := {x : P.F | g₀ (algebraMap (P.E s) Ω (algebraMap P.F (P.E s) x)) =
            algebraMap (P.E s) Ω (algebraMap P.F (P.E s) x)}
          mul_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
          one_mem' := by simp
          add_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
          zero_mem' := by simp
          algebraMap_mem' := fun a ↦ by
            obtain ⟨q, rfl⟩ := h_surj a
            simp only [Set.mem_ofPred_eq, ← IsScalarTower.algebraMap_apply ℚ k P.F,
              ← IsScalarTower.algebraMap_apply ℚ P.F (P.E s),
              ← IsScalarTower.algebraMap_apply ℚ (P.E s) Ω]
            exact g₀.commutes q }
      have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ T := by
        rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hg₀_rF
      exact hle (P.adjoin_rF_eq_top.symm ▸ Algebra.mem_top)
    have hg₀_E : ∀ x : P.E s, g₀ (algebraMap (P.E s) Ω x) = algebraMap (P.E s) Ω x := by
      let S : Subalgebra P.F (P.E s) :=
        { carrier := {x : P.E s | g₀ (algebraMap (P.E s) Ω x) = algebraMap (P.E s) Ω x}
          mul_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
          one_mem' := by simp
          add_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
          zero_mem' := by simp
          algebraMap_mem' := hg₀_F }
      have hζ_mem : P.ζ s ∈ S := by
        have hpow : (algebraMap (P.E s) Ω (P.ζ s)) ^ P.q₁ s = 1 := by
          rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
        have h1 : (cyclotomicCharMod Ω (P.q₁ s) g₀).val = (1 : ℕ) := by simp [hg₀_q₁]
        change g₀ (algebraMap (P.E s) Ω (P.ζ s)) = algebraMap (P.E s) Ω (P.ζ s)
        simpa [AlgEquiv.smul_def] using cyclotomicCharMod_eq_iff.1 h1 _ hpow
      have hle : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) ≤ S := by
        rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hζ_mem
      have htop : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top (isPrimitiveRoot_zeta (P := P) (s := s))
      exact fun x ↦ hle (htop.symm ▸ Algebra.mem_top)
    exact ⟨{ g₀ with commutes' := hg₀_E }, hg₀⟩

lemma phi_smul (u : P.galSubgroup s) (v : P.Φ s) (x : P.E s) :
    Φ (u • v) x = Φ v (P.galOfSubgroup s u x) := by
  have h : Φ (u • v) = (Φ v).comp (P.galOfSubgroup s u).toRingHom := by
    refine (P.embOfPlace_eq_of_mk_eq s rfl ?_).symm
    change 0 < (Φ v (P.galOfSubgroup s u (P.rE s))).im
    rw [rE, (P.galOfSubgroup s u).commutes]
    exact P.phi_rE_im_pos s v
  exact RingHom.congr_fun h x

@[simp]
lemma placeRow_smul (u : P.galSubgroup s) (v : P.Φ s) :
    P.placeRow s (u • v) = P.placeRow s v := by
  have h : (P.placeRow s (u • v)).embedding = (P.placeRow s v).embedding := by
    rw [P.placeRow_embedding s, P.placeRow_embedding s]
    ext a
    change Φ (u • v) (algebraMap P.F (P.E s) (algebraMap k P.F a)) =
      Φ v (algebraMap P.F (P.E s) (algebraMap k P.F a))
    rw [P.phi_smul s, (P.galOfSubgroup s u).commutes]
  rw [← InfinitePlace.mk_embedding (P.placeRow s (u • v)), h, InfinitePlace.mk_embedding]

@[simp]
lemma placeCoord_smul (u : P.galSubgroup s) (v : P.Φ s) :
    P.placeCoord s (u • v) = u.1 * P.placeCoord s v := by
  rw [P.placeCoord_eq_iff s, P.phi_smul s, P.galOfSubgroup_zeta s, map_pow,
    P.phi_zeta_eq_zetaC_pow s, ← pow_mul, mul_comm]
  refine pow_eq_pow_of_modEq (P.isPrimitiveRoot_zetaC s) ?_
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

/-! ### Intrinsic cyclotomic-quadratic linear disjointness, place counts, and torsion (`prop:field`) -/

section FieldStructure

open scoped Classical IntermediateField Pointwise

private lemma le_ramificationIdx_of_algebraMap_mem_pow {A B : Type*} [CommRing A]
    [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B] (𝔡 : Ideal A)
    [𝔡.IsPrime] (h𝔡 : 𝔡 ≠ ⊥) (𝔇 : Ideal B) [𝔇.IsPrime] [𝔇.LiesOver 𝔡]
    (h_map : 𝔡.map (algebraMap A B) ≠ ⊥) {x : A} (hx : x ∈ 𝔡) (hx2 : x ∉ 𝔡 ^ 2) {n : ℕ}
    (hn : algebraMap A B x ∈ 𝔇 ^ n) : n ≤ 𝔇.ramificationIdx A := by
  have h_sup : Ideal.span {x} ⊔ 𝔡 ^ 2 = 𝔡 := by
    have h_le : Ideal.span {x} ⊔ 𝔡 ^ 2 ≤ 𝔡 :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hx) (Ideal.pow_le_self two_ne_zero)
    have h_dvd : Ideal.span {x} ⊔ 𝔡 ^ 2 ∣ 𝔡 ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
    obtain ⟨i, hi, h_assoc⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime h𝔡 inferInstance) 2).1 h_dvd
    rw [associated_iff_eq] at h_assoc
    have hx_mem : x ∈ 𝔡 ^ i := h_assoc ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
    interval_cases i
    · rw [pow_zero, Ideal.one_eq_top] at h_assoc
      exact absurd (top_le_iff.1 (h_assoc ▸ h_le)) (Ideal.IsPrime.ne_top inferInstance)
    · rw [h_assoc, pow_one]
    · exact absurd hx_mem hx2
  have h_le𝔇 : 𝔡.map (algebraMap A B) ≤ 𝔇 :=
    Ideal.map_le_iff_le_comap.2 (Ideal.LiesOver.over (p := 𝔡) (P := 𝔇)).le
  have h_ind : ∀ j, j ≤ n → 𝔡.map (algebraMap A B) ≤ 𝔇 ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (Nat.le_of_succ_le hj)
      calc 𝔡.map (algebraMap A B)
          = (Ideal.span {x} ⊔ 𝔡 ^ 2).map (algebraMap A B) := by rw [h_sup]
        _ = Ideal.span {algebraMap A B x} ⊔ 𝔡.map (algebraMap A B) * 𝔡.map (algebraMap A B) := by
            rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow, sq]
        _ ≤ 𝔇 ^ (j + 1) := by
            refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_le_pow_right hj hn)) ?_
            rw [pow_succ]
            exact Ideal.mul_mono ih' h_le𝔇
  have h_fin : FiniteMultiplicity 𝔇 (𝔡.map (algebraMap A B)) :=
    FiniteMultiplicity.of_not_isUnit
      (fun h ↦ Ideal.IsPrime.ne_top inferInstance (Ideal.isUnit_iff.1 h)) h_map
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity 𝔡 𝔇 h_map]
  exact h_fin.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 (h_ind n le_rfl))

private lemma natCast_mem_differentIdeal_of_pow_eq_one (E K : Type*) [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] {M : ℕ} (ζ : 𝓞 K) (hζ : ζ ^ M = 1)
    (hgen : Algebra.adjoin E {(ζ : K)} = ⊤) :
    (M : 𝓞 K) ∈ differentIdeal (𝓞 E) (𝓞 K) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h_mem := aeval_derivative_mem_differentIdeal (𝓞 E) E K ζ hgen
  have hint : IsIntegral (𝓞 E) ζ := Algebra.IsIntegral.isIntegral ζ
  have h_root : aeval ζ (X ^ M - 1 : (𝓞 E)[X]) = 0 := by simp [hζ]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hint h_root
  have hder := congrArg (fun p : (𝓞 E)[X] ↦ aeval ζ (derivative p)) hh
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero, map_natCast, map_pow, aeval_X] at hder
  have h_one : ζ ^ (M - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hM, hζ]
  have h_eq : (M : 𝓞 K) = aeval ζ (derivative (minpoly (𝓞 E) ζ)) * (aeval ζ h * ζ) := by
    calc (M : 𝓞 K) = (M : 𝓞 K) * ζ ^ (M - 1) * ζ := by rw [mul_assoc, h_one, mul_one]
      _ = aeval ζ (derivative (minpoly (𝓞 E) ζ)) * aeval ζ h * ζ := by rw [hder]
      _ = _ := by ring
  rw [h_eq]
  exact Ideal.mul_mem_right _ _ h_mem

private lemma ramificationIdx_eq_one_of_adjoin_root_of_unity {k F : Type*} [Field k] [NumberField k]
    [Field F] [NumberField F] [Algebra k F] {M : ℕ} {ζ : F} (hζ : ζ ^ M = 1)
    (h_gen : Algebra.adjoin k {ζ} = ⊤) (𝔇 : Ideal (𝓞 F)) [𝔇.IsPrime] (hM : (M : 𝓞 F) ∉ 𝔇) :
    𝔇.ramificationIdx (𝓞 k) = 1 := by
  have hM0 : M ≠ 0 := by rintro rfl; exact hM (by simp)
  have hζ_int : IsIntegral ℤ ζ := IsIntegral.of_pow hM0.bot_lt (hζ ▸ isIntegral_one)
  have h_mem := natCast_mem_differentIdeal_of_pow_eq_one k F (M := M) ⟨ζ, hζ_int⟩
    (RingOfIntegers.ext hζ) h_gen
  have h_unram : Algebra.IsUnramifiedAt (𝓞 k) 𝔇 :=
    not_dvd_differentIdeal_iff.1 fun h ↦ hM (Ideal.dvd_iff_le.1 h h_mem)
  exact Ideal.ramificationIdx_eq_one 𝔇 (𝓞 k)

private lemma not_sq_eq_neg_of_adjoin_root_of_unity {k F : Type*} [Field k] [NumberField k]
    [Field F] [NumberField F] [Algebra k F] (𝔡 : Ideal (𝓞 k)) [𝔡.IsPrime] (h𝔡 : 𝔡 ≠ ⊥) {δ : 𝓞 k}
    (hδ : δ ∈ 𝔡) (hδ2 : δ ∉ 𝔡 ^ 2) {M : ℕ} {ζ : F} (hζ : ζ ^ M = 1)
    (h_gen : Algebra.adjoin k {ζ} = ⊤) (hM : (M : 𝓞 k) ∉ 𝔡) (x : F) :
    x ^ 2 ≠ -algebraMap k F δ := by
  intro hx
  obtain ⟨𝔇, -, h𝔇_prime, h𝔇_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral 𝔡 (⊥ : Ideal (𝓞 F)) (by simp)
  have : 𝔇.LiesOver 𝔡 := ⟨h𝔇_under.symm⟩
  have h_mem_iff : ∀ a : 𝓞 k, algebraMap (𝓞 k) (𝓞 F) a ∈ 𝔇 ↔ a ∈ 𝔡 := fun a ↦ by
    rw [← h𝔇_under, Ideal.under_def, Ideal.mem_comap]
  have hM𝔇 : (M : 𝓞 F) ∉ 𝔇 := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 F)), h_mem_iff]; exact hM
  have h_e := ramificationIdx_eq_one_of_adjoin_root_of_unity hζ h_gen 𝔇 hM𝔇
  have h_map : 𝔡.map (algebraMap (𝓞 k) (𝓞 F)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h𝔡
  have hx_int : IsIntegral ℤ x := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hx]; exact ((algebraMap (𝓞 k) (𝓞 F) δ).2).neg
  have hx' : (⟨x, hx_int⟩ : 𝓞 F) ^ 2 = -algebraMap (𝓞 k) (𝓞 F) δ := RingOfIntegers.ext hx
  have hδ𝔇 : algebraMap (𝓞 k) (𝓞 F) δ ∈ 𝔇 := (h_mem_iff δ).2 hδ
  have hx𝔇 : (⟨x, hx_int⟩ : 𝓞 F) ∈ 𝔇 :=
    h𝔇_prime.mem_of_pow_mem 2 (hx' ▸ 𝔇.neg_mem hδ𝔇)
  have h_sq : algebraMap (𝓞 k) (𝓞 F) δ ∈ 𝔇 ^ 2 := by
    rw [← neg_neg (algebraMap (𝓞 k) (𝓞 F) δ), ← hx']
    exact (𝔇 ^ 2).neg_mem (Ideal.pow_mem_pow hx𝔇 2)
  have := le_ramificationIdx_of_algebraMap_mem_pow 𝔡 h𝔡 𝔇 h_map hδ hδ2 h_sq
  omega

private lemma algebra_adjoin_gen_eq_top {k L : Type*} [Field k] [Field L] [Algebra k L] {ζ : L}
    (hζ : IsIntegral k ζ) :
    Algebra.adjoin k {(⟨ζ, IntermediateField.mem_adjoin_simple_self k ζ⟩ :
      IntermediateField.adjoin k {ζ})} = ⊤ := by
  refine Subalgebra.map_injective (f := (IntermediateField.adjoin k {ζ}).val)
    (IntermediateField.adjoin k {ζ}).val.injective ?_
  rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, IntermediateField.range_val,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ.isAlgebraic]
  rfl

private lemma not_mem_adjoin_root_of_unity_of_sq_eq_neg {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] (𝔡 : Ideal (𝓞 k)) [𝔡.IsPrime] (h𝔡 : 𝔡 ≠ ⊥) {δ : 𝓞 k}
    (hδ : δ ∈ 𝔡) (hδ2 : δ ∉ 𝔡 ^ 2) {r ζ : L} (hr : r ^ 2 = -algebraMap k L δ) {N : ℕ}
    (hζ : ζ ^ N = 1) (hN : (N : 𝓞 k) ∉ 𝔡) :
    r ∉ IntermediateField.adjoin k {ζ} := by
  intro hr_mem
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (by simp)
  have hζ_int : IsIntegral k ζ := IsIntegral.of_pow hN0.bot_lt (hζ ▸ isIntegral_one)
  have : NumberField (IntermediateField.adjoin k {ζ}) :=
    NumberField.of_tower (K := k) (L := L) _
  refine not_sq_eq_neg_of_adjoin_root_of_unity (F := IntermediateField.adjoin k {ζ}) 𝔡 h𝔡 hδ
    hδ2 (ζ := ⟨ζ, IntermediateField.mem_adjoin_simple_self k ζ⟩) (Subtype.ext (by simpa using hζ))
    (algebra_adjoin_gen_eq_top hζ_int) hN ⟨r, hr_mem⟩ (Subtype.ext ?_)
  simpa using hr

private lemma ramificationIdx_le_two_of_adjoin_root_of_unity {k F L : Type*} [Field k]
    [NumberField k] [Field F] [NumberField F] [Field L] [NumberField L] [Algebra k F] [Algebra F L]
    [Algebra k L] [IsScalarTower k F L] {N : ℕ} {ζ : F} (hζ : ζ ^ N = 1)
    (h_gen : Algebra.adjoin k {ζ} = ⊤) (h_deg : Module.finrank F L ≤ 2) (𝔇 : Ideal (𝓞 L))
    [𝔇.IsPrime] (hN : (N : 𝓞 L) ∉ 𝔇) : 𝔇.ramificationIdx (𝓞 k) ≤ 2 := by
  have h_one : (𝔇.under (𝓞 F)).ramificationIdx (𝓞 k) = 1 := by
    refine ramificationIdx_eq_one_of_adjoin_root_of_unity hζ h_gen _ fun h ↦ hN ?_
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at h; exact h
  have h_le : 𝔇.ramificationIdx (𝓞 F) ≤ Module.finrank (𝓞 F) (𝓞 L) := by
    have : Fintype ((𝔇.under (𝓞 F)).primesOver (𝓞 L)) :=
      (Algebra.QuasiFinite.finite_primesOver _).fintype
    rw [← Ideal.sum_ramification_inertia_eq_finrank (𝔇.under (𝓞 F)) (𝓞 L)]
    refine le_trans (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos 𝔇 (𝓞 F))) ?_
    exact Finset.single_le_sum
      (f := fun q : (𝔇.under (𝓞 F)).primesOver (𝓞 L) ↦
        q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨𝔇, inferInstance, inferInstance⟩)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at h_le
  rw [Ideal.ramificationIdx_tower (R := 𝓞 k) (𝔇.under (𝓞 F)) 𝔇, h_one, one_mul]
  exact h_le.trans h_deg

private lemma natCast_mem_pow_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (hd : d.Prime) {ξ : R} (hξ : IsPrimitiveRoot ξ d) (𝔇 : Ideal R) [𝔇.IsPrime]
    (h : (d : R) ∈ 𝔇) : (d : R) ∈ 𝔇 ^ (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := hd.pos; omega⟩
  have h_prod := hξ.prod_one_sub_pow_eq_order
  have h_in : ∏ i ∈ Finset.range n, (1 - ξ ^ (i + 1)) ∈ 𝔇 := by
    rw [h_prod]; exact_mod_cast h
  obtain ⟨i, hi, hi𝔇⟩ := Ideal.IsPrime.prod_mem_iff.1 h_in
  have h1 : Ideal.Quotient.mk 𝔇 ξ ^ (i + 1) = 1 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hi𝔇
    rw [map_sub, map_one, map_pow, sub_eq_zero] at this
    exact this.symm
  have h2 : Ideal.Quotient.mk 𝔇 ξ ^ (n + 1) = 1 := by rw [← map_pow, hξ.pow_eq_one, map_one]
  have h3 : Ideal.Quotient.mk 𝔇 ξ = 1 := by
    have ho : orderOf (Ideal.Quotient.mk 𝔇 ξ) ∣ Nat.gcd (n + 1) (i + 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h1)
    have hc : Nat.gcd (n + 1) (i + 1) = 1 := (Nat.Prime.coprime_iff_not_dvd hd).2
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by simpa using Finset.mem_range.1 hi))
    rw [hc, Nat.dvd_one] at ho
    exact orderOf_eq_one_iff.1 ho
  have h_all : ∀ j ∈ Finset.range n, 1 - ξ ^ (j + 1) ∈ 𝔇 := fun j _ ↦
    Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_sub, map_one, map_pow, h3, one_pow, sub_self])
  have h_mem := Ideal.prod_mem_prod h_all
  rw [Finset.prod_const, Finset.card_range, h_prod] at h_mem
  exact_mod_cast h_mem

private lemma not_isPrimitiveRoot_of_adjoin_root_of_unity_of_finrank_le_two {k F L : Type*}
    [Field k] [NumberField k] [Field F] [NumberField F] [Field L] [NumberField L] [Algebra k F]
    [Algebra F L] [Algebra k L] [IsScalarTower k F L] (𝔡 : Ideal (𝓞 k)) [𝔡.IsPrime] (h𝔡 : 𝔡 ≠ ⊥)
    {d : ℕ} (hd : d.Prime) (hd5 : 5 ≤ d) (hd𝔡 : (d : 𝓞 k) ∈ 𝔡) (hd𝔡2 : (d : 𝓞 k) ∉ 𝔡 ^ 2)
    {N : ℕ} {ζ : F} (hζ : ζ ^ N = 1) (h_gen : Algebra.adjoin k {ζ} = ⊤) (hN : (N : 𝓞 k) ∉ 𝔡)
    (h_deg : Module.finrank F L ≤ 2) (ξ : L) : ¬IsPrimitiveRoot ξ d := by
  intro hξ
  obtain ⟨𝔇, -, h𝔇_prime, h𝔇_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral 𝔡 (⊥ : Ideal (𝓞 L)) (by simp)
  have : 𝔇.LiesOver 𝔡 := ⟨h𝔇_under.symm⟩
  have h_mem_iff : ∀ a : 𝓞 k, algebraMap (𝓞 k) (𝓞 L) a ∈ 𝔇 ↔ a ∈ 𝔡 := fun a ↦ by
    rw [← h𝔇_under, Ideal.under_def, Ideal.mem_comap]
  have hN𝔇 : (N : 𝓞 L) ∉ 𝔇 := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 L)), h_mem_iff]; exact hN
  have h_e := ramificationIdx_le_two_of_adjoin_root_of_unity hζ h_gen h_deg 𝔇 hN𝔇
  have h_map : 𝔡.map (algebraMap (𝓞 k) (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h𝔡
  have hξ_int : IsIntegral ℤ ξ := IsIntegral.of_pow hd.pos (hξ.pow_eq_one ▸ isIntegral_one)
  have hξ' : IsPrimitiveRoot (⟨ξ, hξ_int⟩ : 𝓞 L) d :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) hξ
      (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  have hd𝔇 : (d : 𝓞 L) ∈ 𝔇 := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 L)), h_mem_iff]; exact hd𝔡
  have h_pow := natCast_mem_pow_of_isPrimitiveRoot (R := 𝓞 L) hd hξ' 𝔇 hd𝔇
  have h_cube : algebraMap (𝓞 k) (𝓞 L) (d : 𝓞 k) ∈ 𝔇 ^ 3 := by
    rw [map_natCast]; exact Ideal.pow_le_pow_right (by omega) h_pow
  have := le_ramificationIdx_of_algebraMap_mem_pow 𝔡 h𝔡 𝔇 h_map hd𝔡 hd𝔡2 h_cube
  omega

private lemma isOfFinOrder_mem_adjoin_of_sq_eq_neg {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] (𝔡 : Ideal (𝓞 k)) [𝔡.IsPrime] (h𝔡 : 𝔡 ≠ ⊥) {δ : 𝓞 k}
    (hδ : δ ∈ 𝔡) (hδ2 : δ ∉ 𝔡 ^ 2) {d : ℕ} (hd : d.Prime) (hd5 : 5 ≤ d) (hd𝔡 : (d : 𝓞 k) ∈ 𝔡)
    (hd𝔡2 : (d : 𝓞 k) ∉ 𝔡 ^ 2) {r ζ : L} (hr : r ^ 2 = -algebraMap k L δ) {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (hN : (N : 𝓞 k) ∉ 𝔡)
    (h_top : IntermediateField.adjoin k {r, ζ} = ⊤) (y : L) (hy : IsOfFinOrder y) :
    y ∈ IntermediateField.adjoin k {ζ} := by
  by_contra hy_mem
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (by simp)
  have hζ_int : IsIntegral k ζ := IsIntegral.of_pow hN0.bot_lt (hζ.pow_eq_one ▸ isIntegral_one)
  have : NumberField (IntermediateField.adjoin k {ζ}) :=
    NumberField.of_tower (K := k) (L := L) _
  have hr_top : IntermediateField.adjoin k⟮ζ⟯ {r} = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← h_top,
      Set.union_singleton]
  have h_deg : Module.finrank k⟮ζ⟯ L ≤ 2 := by
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq k⟮ζ⟯ r).1 hr_top]
    have h_root : aeval r (X ^ 2 + C (algebraMap k k⟮ζ⟯ δ) : k⟮ζ⟯[X]) = 0 := by
      rw [map_add, map_pow, aeval_X, aeval_C, ← IsScalarTower.algebraMap_apply, hr, neg_add_cancel]
    exact (natDegree_le_of_dvd (minpoly.dvd k⟮ζ⟯ r h_root) (X_pow_add_C_ne_zero two_pos _)).trans
      natDegree_X_pow_add_C.le
  have hy_prim := IsPrimitiveRoot.orderOf y
  have hm0 : orderOf y ≠ 0 := (orderOf_pos_iff.2 hy).ne'
  have hdm : ¬d ∣ orderOf y := by
    rintro ⟨c, hc⟩
    have hξ : IsPrimitiveRoot (y ^ c) d :=
      IsPrimitiveRoot.pow (orderOf_pos_iff.2 hy) hy_prim (by rw [hc, mul_comm])
    exact not_isPrimitiveRoot_of_adjoin_root_of_unity_of_finrank_le_two (F := k⟮ζ⟯) 𝔡 h𝔡 hd hd5
      hd𝔡 hd𝔡2 (ζ := ⟨ζ, IntermediateField.mem_adjoin_simple_self k ζ⟩)
      (Subtype.ext hζ.pow_eq_one) (algebra_adjoin_gen_eq_top hζ_int) hN h_deg _ hξ
  have hdN : ¬d ∣ N := by
    rintro ⟨c, rfl⟩
    exact hN (by push_cast; exact 𝔡.mul_mem_right _ hd𝔡)
  have hd_lcm : ¬d ∣ Nat.lcm N (orderOf y) := fun h ↦
    (hd.dvd_mul.1 (h.trans (Nat.lcm_dvd_mul _ _))).elim hdN hdm
  have h_lcm : ((Nat.lcm N (orderOf y) : ℕ) : 𝓞 k) ∉ 𝔡 := by
    intro h
    obtain ⟨a, b, hab⟩ : IsCoprime (d : ℤ) (Nat.lcm N (orderOf y) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hd).2 hd_lcm)
    have h_one : (1 : 𝓞 k) ∈ 𝔡 := by
      have h1 := congrArg (Int.cast : ℤ → 𝓞 k) hab
      push_cast at h1; rw [← h1]
      exact 𝔡.add_mem (𝔡.mul_mem_left _ hd𝔡) (𝔡.mul_mem_left _ h)
    exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one _).2 h_one)
  have hζ' := hζ.pow_mul_pow_lcm hy_prim hN0 hm0
  generalize ζ ^ (N / Nat.factorizationLCMLeft N (orderOf y)) *
    y ^ (orderOf y / Nat.factorizationLCMRight N (orderOf y)) = ζ' at hζ'
  have : NeZero (Nat.lcm N (orderOf y)) := ⟨Nat.lcm_ne_zero hN0 hm0⟩
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one (ξ := ζ) (by
    obtain ⟨c, hc⟩ := Nat.dvd_lcm_left N (orderOf y)
    rw [hc, pow_mul, hζ.pow_eq_one, one_pow])
  obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one (ξ := y) (by
    obtain ⟨c, hc⟩ := Nat.dvd_lcm_right N (orderOf y)
    rw [hc, pow_mul, pow_orderOf_eq_one, one_pow])
  have hζ_mem : ζ ∈ k⟮ζ'⟯ := hi ▸ pow_mem (IntermediateField.mem_adjoin_simple_self k ζ') i
  have hy_mem' : y ∈ k⟮ζ'⟯ := hj ▸ pow_mem (IntermediateField.mem_adjoin_simple_self k ζ') j
  have hy_top : IntermediateField.adjoin k⟮ζ⟯ {y} = ⊤ := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq]
    refine le_antisymm (minpoly.natDegree_le y) (h_deg.trans ?_)
    rw [minpoly.two_le_natDegree_iff (IsIntegral.of_finite k⟮ζ⟯ y)]
    rintro ⟨a, ha⟩
    exact hy_mem (ha ▸ a.2)
  have hr_mem : r ∈ k⟮ζ'⟯ := by
    have h1 : r ∈ (IntermediateField.adjoin k⟮ζ⟯ {y}).restrictScalars k := by
      rw [hy_top]; exact IntermediateField.mem_top
    rw [IntermediateField.adjoin_adjoin_left] at h1
    refine (IntermediateField.adjoin_le_iff.2 ?_) h1
    rintro x (rfl | rfl)
    exacts [hζ_mem, hy_mem']
  exact not_mem_adjoin_root_of_unity_of_sq_eq_neg 𝔡 h𝔡 hδ hδ2 hr hζ'.pow_eq_one h_lcm hr_mem

private lemma val_neg_one_of_pos {n : ℕ} (hn : 1 < n) : (-1 : ZMod n).val = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  cases n with
  | zero => omega
  | succ m => simp

private lemma cyclotomicCharMod_castHom_of_dvd {M N : ℕ} [NeZero M] [NeZero N]
    (h_dvd : M ∣ N) (g : Gal(Ω/ℚ)) :
    ZMod.castHom h_dvd (ZMod M) (cyclotomicCharMod Ω N g).val = (cyclotomicCharMod Ω M g).val := by
  let a : ℕ := (cyclotomicCharMod Ω N g).val.val
  have ha : (cyclotomicCharMod Ω N g).val = (a : ZMod N) := by simp [a]
  have hM : (cyclotomicCharMod Ω M g).val = (a : ZMod M) :=
    cyclotomicCharMod_eq_of_dvd h_dvd ha
  rw [ha, hM, map_natCast]

/-- The image of `k` in `Ω` via `P.E s ↪ Ω`. -/
private def kInΩ : IntermediateField ℚ Ω :=
  ((algebraMap (P.E s) Ω).comp (algebraMap k (P.E s))).toRatAlgHom.fieldRange

private instance : FiniteDimensional ℚ (P.kInΩ s) :=
  (AlgEquiv.ofInjectiveField ((algebraMap (P.E s) Ω).comp
    (algebraMap k (P.E s))).toRatAlgHom).toLinearEquiv.finiteDimensional

/-- The image of `P.F = k(√−δ)` in `Ω` via `P.E s ↪ Ω`. -/
private def FInΩ : IntermediateField ℚ Ω :=
  ((algebraMap (P.E s) Ω).comp (algebraMap P.F (P.E s))).toRatAlgHom.fieldRange

private instance : FiniteDimensional ℚ (P.FInΩ s) :=
  (AlgEquiv.ofInjectiveField ((algebraMap (P.E s) Ω).comp
    (algebraMap P.F (P.E s))).toRatAlgHom).toLinearEquiv.finiteDimensional

/-- For any multiple `N` of `abelianConductor k`, `kInΩ ⊓ cycloField N` equals the image of
`abelianSubfield k` in `Ω`. -/
private lemma kInΩ_inf_cycloField_eq (N : ℕ) [NeZero N] (hN : abelianConductor k ∣ N) :
    (P.kInΩ s ⊓ cycloField N : IntermediateField ℚ Ω) =
      (abelianSubfield k).map ((algebraMap (P.E s) Ω).comp (algebraMap k (P.E s))).toRatAlgHom := by
  let φ : k →+* Ω := (algebraMap (P.E s) Ω).comp (algebraMap k (P.E s))
  ext x
  constructor
  · rintro ⟨⟨a, rfl⟩, hxN⟩
    exact ⟨a, (mem_abelianSubfield_iff φ a).2 ⟨N, inferInstance, hxN⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, map_mem_cycloField_of_abelianConductor_dvd hN φ ha⟩

/-- `P.FInΩ s ⊓ cycloField (P.q₁ s) = P.kInΩ s ⊓ cycloField (P.q₁ s)` (intrinsic linear
disjointness of `F = k(√−δ)` from `ℚ(ζ_{q₁})` over `k^ab`!). -/
private lemma FInΩ_inf_cycloField_eq :
    (P.FInΩ s ⊓ cycloField (P.q₁ s) : IntermediateField ℚ Ω) =
      (abelianSubfield k).map ((algebraMap (P.E s) Ω).comp (algebraMap k (P.E s))).toRatAlgHom := by
  rw [← P.kInΩ_inf_cycloField_eq s (P.q₁ s) (P.abelianConductor_dvd_q₀.trans (P.q₀.dvd_mul_right _))]
  refine le_antisymm ?_ (inf_le_inf_right _ ?_)
  · -- Any `x ∈ FInΩ ⊓ cycloField q₁` lies in `P.F ⊓ k(ζ_{q₁})`, which equals `k` since `rF ∉ k(ζ_{q₁})`.
    rintro _ ⟨⟨c, rfl⟩, hx_cyc⟩
    refine ⟨?_, hx_cyc⟩
    let j : P.E s →ₐ[ℚ] Ω := IsScalarTower.toAlgHom ℚ (P.E s) Ω
    have hc_adjoin : algebraMap P.F (P.E s) c ∈ IntermediateField.adjoin k ({P.ζ s} : Set (P.E s)) := by
      -- Since `j (algebraMap P.F (P.E s) c) ∈ cycloField q₁ = ℚ(j ζ)`, it is a polynomial in `j ζ` over `ℚ`.
      have hζ_spec : IsPrimitiveRoot (j (P.ζ s)) (P.q₁ s) :=
        isPrimitiveRoot_zeta.map_of_injective j.injective
      have h_eq_cyc : cycloField (P.q₁ s) = IntermediateField.adjoin ℚ ({j (P.ζ s)} : Set Ω) := by
        apply le_antisymm
        · intro y hy
          have h_top : Algebra.adjoin ℚ ({zeta (P.q₁ s) ℚ (cycloField (P.q₁ s))} :
              Set (cycloField (P.q₁ s))) = ⊤ :=
            IsCyclotomicExtension.adjoin_primitive_root_eq_top (zeta_spec _ _ _)
          have hζ_mem : j (P.ζ s) ∈ cycloField (P.q₁ s) := fun g ↦ by
            have hpow : (j (P.ζ s)) ^ P.q₁ s = 1 := by
              rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
            have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := P.q₁ s) g.1 hpow
            have h1 : (cyclotomicCharMod Ω (P.q₁ s) g.1 : ZMod (P.q₁ s)) = 1 := by
              simpa [cycloGalGroup] using congrArg Units.val g.2
            have hlt : 1 < P.q₁ s := by
              have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
              omega
            change g.1 (j (P.ζ s)) = j (P.ζ s)
            simpa [h1, ZMod.val_one'' hlt.ne'] using hact
          have h_prim_cyc : IsPrimitiveRoot (⟨j (P.ζ s), hζ_mem⟩ : cycloField (P.q₁ s)) (P.q₁ s) :=
            IsPrimitiveRoot.of_map_of_injective (f := (cycloField (P.q₁ s)).val) hζ_spec
              (cycloField (P.q₁ s)).val.injective
          have h_gen := IsCyclotomicExtension.adjoin_primitive_root_eq_top
            (A := ℚ) (B := cycloField (P.q₁ s)) h_prim_cyc
          have hy_mem : (⟨y, hy⟩ : cycloField (P.q₁ s)) ∈
              Algebra.adjoin ℚ ({(⟨j (P.ζ s), hζ_mem⟩ : cycloField (P.q₁ s))} :
                Set (cycloField (P.q₁ s))) := h_gen ▸ Algebra.mem_top
          change ((⟨y, hy⟩ : cycloField (P.q₁ s)) : Ω) ∈
            IntermediateField.adjoin ℚ ({j (P.ζ s)} : Set Ω)
          refine Algebra.adjoin_induction
            (p := fun (z : cycloField (P.q₁ s)) _ ↦
              (z : Ω) ∈ IntermediateField.adjoin ℚ ({j (P.ζ s)} : Set Ω))
            ?_ ?_ ?_ ?_ hy_mem
          · intro z hz
            rw [Set.mem_singleton_iff.1 hz]
            exact IntermediateField.mem_adjoin_simple_self ℚ (j (P.ζ s))
          · intro q; exact (IntermediateField.adjoin ℚ {j (P.ζ s)}).algebraMap_mem q
          · intro _ _ _ _ ha hb; exact add_mem ha hb
          · intro _ _ _ _ ha hb; exact mul_mem ha hb
        · rw [IntermediateField.adjoin_le_iff]
          rintro _ rfl g
          have hpow : (j (P.ζ s)) ^ P.q₁ s = 1 := by
            rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
          have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := P.q₁ s) g.1 hpow
          have h1 : (cyclotomicCharMod Ω (P.q₁ s) g.1 : ZMod (P.q₁ s)) = 1 := by
            simpa [cycloGalGroup] using congrArg Units.val g.2
          have hlt : 1 < P.q₁ s := by
            have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
            omega
          change g.1 (j (P.ζ s)) = j (P.ζ s)
          simpa [h1, ZMod.val_one'' hlt.ne'] using hact
      rw [h_eq_cyc] at hx_cyc
      have h_alg_mem : j (algebraMap P.F (P.E s) c) ∈ Algebra.adjoin ℚ ({j (P.ζ s)} : Set Ω) := by
        have hζ_int : IsIntegral ℚ (j (P.ζ s)) :=
          IsIntegral.of_pow (NeZero.pos (P.q₁ s)) (by rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]; exact isIntegral_one)
        have h1 : j (algebraMap P.F (P.E s) c) ∈ (IntermediateField.adjoin ℚ ({j (P.ζ s)} : Set Ω)).toSubalgebra := hx_cyc
        rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic] at h1
      have h_img : j (algebraMap P.F (P.E s) c) ∈
          (Algebra.adjoin ℚ ({P.ζ s} : Set (P.E s))).map j := by
        rw [AlgHom.map_adjoin, Set.image_singleton]
        exact h_alg_mem
      obtain ⟨y, hy, hy_eq⟩ := h_img
      have hy_eq' : y = algebraMap P.F (P.E s) c := j.injective hy_eq
      rw [← hy_eq']
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · rintro _ rfl; exact IntermediateField.mem_adjoin_simple_self k (P.ζ s)
      · intro q
        have : algebraMap ℚ (P.E s) q = algebraMap k (P.E s) (q : k) :=
          IsScalarTower.algebraMap_apply ℚ k (P.E s) q
        rw [this]; exact (IntermediateField.adjoin k {P.ζ s}).algebraMap_mem _
      · intro _ _ _ _ ha hb; exact add_mem ha hb
      · intro _ _ _ _ ha hb; exact mul_mem ha hb
    -- Write `c = a + b * rF` with `a, b : k`; if `b ≠ 0`, then `rE ∈ k(ζ)`, contradicting `not_mem_adjoin_root_of_unity_of_sq_eq_neg`.
    have hc_top : c ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
    have hc_ab : ∃ a b : k, c = algebraMap k P.F a + algebraMap k P.F b * P.rF := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc_top
      · rintro _ rfl; exact ⟨0, 1, by simp⟩
      · intro a; exact ⟨a, 0, by simp⟩
      · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
      · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂ * (P.δ : k), a₁ * b₂ + b₁ * a₂, ?_⟩
        simp only [map_sub, map_add, map_mul]
        linear_combination algebraMap k P.F b₁ * algebraMap k P.F b₂ * P.rF_sq
    obtain ⟨a, b, rfl⟩ := hc_ab
    rcases eq_or_ne b 0 with rfl | hb_ne
    · refine ⟨a, ?_⟩
      simp only [map_zero, zero_mul, add_zero]
      rfl
    · exfalso
      have hrE_mem : P.rE s ∈ IntermediateField.adjoin k ({P.ζ s} : Set (P.E s)) := by
        have hsub : algebraMap k (P.E s) b * P.rE s ∈ IntermediateField.adjoin k ({P.ζ s} : Set (P.E s)) := by
          have h1 : algebraMap P.F (P.E s) (algebraMap k P.F a + algebraMap k P.F b * P.rF) -
              algebraMap k (P.E s) a = algebraMap k (P.E s) b * P.rE s := by
            simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply k P.F (P.E s), rE]
            ring
          rw [← h1]
          exact sub_mem hc_adjoin ((IntermediateField.adjoin k {P.ζ s}).algebraMap_mem a)
        have hinv : (algebraMap k (P.E s) b)⁻¹ ∈ IntermediateField.adjoin k ({P.ζ s} : Set (P.E s)) :=
          inv_mem ((IntermediateField.adjoin k {P.ζ s}).algebraMap_mem b)
        have hne : algebraMap k (P.E s) b ≠ 0 :=
          (map_ne_zero_iff (algebraMap k (P.E s)) (algebraMap k (P.E s)).injective).2 hb_ne
        have h2 := mul_mem hinv hsub
        rwa [inv_mul_cancel_left₀ hne] at h2
      obtain ⟨h_prime, h_ne_bot, hδ2, -, -⟩ := P.isPrime_span_δ
      have hrE_sq : (P.rE s) ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
        rw [rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
      exact not_mem_adjoin_root_of_unity_of_sq_eq_neg (Ideal.span {P.δ}) h_ne_bot
        (Ideal.mem_span_singleton_self P.δ) hδ2 hrE_sq
        (isPrimitiveRoot_zeta (P := P) (s := s)).pow_eq_one (P.q₁_notMem_span_δ s) hrE_mem
  · rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap k P.F a, rfl⟩

/-- Lifting `hF ∈ Gal(Ω/ℚ)` fixing `FInΩ` to `Gal(E_s / F)` gives `cyclotomicCharMod Ω q₁ hF ∈ galSubgroup`. -/
private lemma mem_galSubgroup_of_exists_gal (u : (ZMod (P.q₁ s))ˣ)
    (h : ∃ hF : Gal(Ω/ℚ),
      (∀ x : Ω, x ∈ P.FInΩ s → hF x = x) ∧
      cyclotomicCharMod Ω (P.q₁ s) hF = u) :
    u ∈ P.galSubgroup s := by
  obtain ⟨hF, hhF_fix, hhF_char⟩ := h
  let j : P.E s →ₐ[ℚ] Ω := IsScalarTower.toAlgHom ℚ (P.E s) Ω
  have hj_mem : ∀ x : P.E s, hF (j x) ∈ j.fieldRange := by
    have h_adjoin : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top isPrimitiveRoot_zeta
    let S : Subalgebra P.F (P.E s) :=
      { carrier := {x : P.E s | hF (j x) ∈ j.fieldRange}
        mul_mem' := fun {a b} ha hb ↦ by
          change hF (j (a * b)) ∈ j.fieldRange; rw [map_mul, map_mul]; exact mul_mem ha hb
        one_mem' := by change hF (j 1) ∈ j.fieldRange; simp
        add_mem' := fun {a b} ha hb ↦ by
          change hF (j (a + b)) ∈ j.fieldRange; rw [map_add, map_add]; exact add_mem ha hb
        zero_mem' := by change hF (j 0) ∈ j.fieldRange; simp
        algebraMap_mem' := fun c ↦ by
          change hF (j (algebraMap P.F (P.E s) c)) ∈ j.fieldRange
          have hfix : hF (j (algebraMap P.F (P.E s) c)) = j (algebraMap P.F (P.E s) c) :=
            hhF_fix _ ⟨c, rfl⟩
          rw [hfix]
          exact ⟨algebraMap P.F (P.E s) c, rfl⟩ }
    have hζ_mem : P.ζ s ∈ S := by
      change hF (j (P.ζ s)) ∈ j.fieldRange
      have hpow : (j (P.ζ s)) ^ P.q₁ s = 1 := by
        rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
      have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := P.q₁ s) hF hpow
      change hF (j (P.ζ s)) = (j (P.ζ s)) ^ (cyclotomicCharMod Ω (P.q₁ s) hF : ZMod (P.q₁ s)).val
        at hact
      rw [hact, ← map_pow]
      exact ⟨P.ζ s ^ (cyclotomicCharMod Ω (P.q₁ s) hF : ZMod (P.q₁ s)).val, rfl⟩
    have hle : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) ≤ S := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hζ_mem
    exact fun x ↦ hle (h_adjoin.symm ▸ Algebra.mem_top)
  let σf : P.E s → P.E s := fun x ↦ (AlgEquiv.ofInjectiveField j).symm ⟨hF (j x), hj_mem x⟩
  have hjσ (x : P.E s) : j (σf x) = hF (j x) :=
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply ⟨hF (j x), hj_mem x⟩)
  let σ₀ : P.E s →ₐ[P.F] P.E s :=
    { toFun := σf
      map_one' := j.injective (by change j (σf 1) = j 1; rw [hjσ, map_one, map_one])
      map_mul' := fun x y ↦ j.injective (by
        change j (σf (x * y)) = j (σf x * σf y)
        rw [hjσ, map_mul, map_mul, map_mul, ← hjσ, ← hjσ])
      map_zero' := j.injective (by change j (σf 0) = j 0; rw [hjσ, map_zero, map_zero])
      map_add' := fun x y ↦ j.injective (by
        change j (σf (x + y)) = j (σf x + σf y)
        rw [hjσ, map_add, map_add, map_add, ← hjσ, ← hjσ])
      commutes' := fun c ↦ j.injective (by
        change j (σf (algebraMap P.F (P.E s) c)) = j (algebraMap P.F (P.E s) c)
        rw [hjσ]; exact hhF_fix _ ⟨c, rfl⟩) }
  let σ : Gal(P.E s / P.F) :=
    AlgEquiv.ofBijective σ₀
      ⟨σ₀.injective, LinearMap.surjective_of_injective (f := σ₀.toLinearMap) σ₀.injective⟩
  refine ⟨σ, ?_⟩
  have hσζ : σ (P.ζ s) = P.ζ s ^ (u.1 : ZMod (P.q₁ s)).val := by
    apply j.injective
    have hjσζ : j (σ (P.ζ s)) = hF (j (P.ζ s)) := hjσ (P.ζ s)
    change j (σ (P.ζ s)) = j (P.ζ s ^ (u.1 : ZMod (P.q₁ s)).val)
    rw [hjσζ, map_pow]
    have hpow : (j (P.ζ s)) ^ P.q₁ s = 1 := by
      rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
    have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := P.q₁ s) hF hpow
    rw [hhF_char] at hact
    exact hact
  have heq : P.ζ s ^ (P.galToUnits s σ : ZMod (P.q₁ s)).val = P.ζ s ^ (u.1 : ZMod (P.q₁ s)).val :=
    (P.galToUnits_spec s σ).symm.trans hσζ
  exact Units.ext ((ZMod.val_injective (P.q₁ s))
    (isPrimitiveRoot_zeta.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) heq))

/-- Any unit `u ∈ (ℤ/q₁)ˣ` with `u ≡ 1 mod q₀` lies in `P.galSubgroup s` (`prop:field`(a)). -/
lemma mem_galSubgroup_of_modEq_one {u : (ZMod (P.q₁ s))ˣ}
    (hu : ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) u = 1) :
    u ∈ P.galSubgroup s := by
  obtain ⟨g₀, hg₀⟩ := cyclotomicCharMod_surjective (N := P.q₁ s) u
  have hg₀_q₀ : cyclotomicCharMod Ω P.q₀ g₀ = 1 := by
    ext
    rw [← cyclotomicCharMod_castHom_of_dvd (P.q₀.dvd_mul_right (towerDeg s)) g₀, hg₀]
    simpa [ZMod.unitsMap_val] using congrArg Units.val hu
  have h_fix_inf : ∀ x : Ω, x ∈ (P.FInΩ s ⊓ cycloField (P.q₁ s) : IntermediateField ℚ Ω) →
      g₀ x = x := by
    intro x hx
    rw [P.FInΩ_inf_cycloField_eq s] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact (map_mem_cycloField_of_abelianConductor_dvd P.abelianConductor_dvd_q₀ _ ha) ⟨g₀, hg₀_q₀⟩
  obtain ⟨hF, hhF, hchar⟩ := exists_fixing_of_fixing_inf_cycloField (P.FInΩ s) (P.q₁ s) h_fix_inf
  exact P.mem_galSubgroup_of_exists_gal s u ⟨hF, hhF, hchar.trans hg₀⟩

/-- Since `k` is totally real, `-1 ∈ (ℤ/q₁)ˣ` lies in `P.galSubgroup s` (`prop:field`(a)). -/
lemma neg_one_mem_galSubgroup : (-1 : (ZMod (P.q₁ s))ˣ) ∈ P.galSubgroup s := by
  obtain ⟨g₀, hg₀⟩ := cyclotomicCharMod_surjective (N := P.q₁ s) (-1)
  have hg₀_q₀ : (cyclotomicCharMod Ω P.q₀ g₀ : ZMod P.q₀) = -1 := by
    rw [← cyclotomicCharMod_castHom_of_dvd (P.q₀.dvd_mul_right (towerDeg s)) g₀, hg₀]
    simp
  have h_fix_inf : ∀ x : Ω, x ∈ (P.FInΩ s ⊓ cycloField (P.q₁ s) : IntermediateField ℚ Ω) →
      g₀ x = x := by
    intro x hx
    rw [P.FInΩ_inf_cycloField_eq s] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    let φ : k →+* Ω := (algebraMap (P.E s) Ω).comp (algebraMap k (P.E s))
    have hmem_q₀ : φ a ∈ cycloField P.q₀ :=
      map_mem_cycloField_of_abelianConductor_dvd P.abelianConductor_dvd_q₀ φ ha
    let embC : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
    have hconj_on_q₀ : ∀ y : Ω, y ∈ cycloField P.q₀ → embC (g₀ y) = starRingEnd ℂ (embC y) := by
      let S : Subalgebra ℚ (cycloField P.q₀) :=
        { carrier := {y : cycloField P.q₀ | embC (g₀ y.1) = starRingEnd ℂ (embC y.1)}
          mul_mem' := fun {u v} hu hv ↦ by
            change embC (g₀ (u.1 * v.1)) = starRingEnd ℂ (embC (u.1 * v.1))
            simp only [map_mul]; rw [hu, hv]
          one_mem' := by change embC (g₀ 1) = starRingEnd ℂ (embC 1); simp
          add_mem' := fun {u v} hu hv ↦ by
            change embC (g₀ (u.1 + v.1)) = starRingEnd ℂ (embC (u.1 + v.1))
            simp only [map_add]; rw [hu, hv]
          zero_mem' := by change embC (g₀ 0) = starRingEnd ℂ (embC 0); simp
          algebraMap_mem' := fun q ↦ by
            change embC (g₀ (algebraMap ℚ Ω q)) = starRingEnd ℂ (embC (algebraMap ℚ Ω q)); simp }
      have hζ_spec : IsPrimitiveRoot (zeta P.q₀ ℚ (cycloField P.q₀)) P.q₀ :=
        zeta_spec P.q₀ ℚ (cycloField P.q₀)
      have hζ_mem : zeta P.q₀ ℚ (cycloField P.q₀) ∈ S := by
        change embC (g₀ (zeta P.q₀ ℚ (cycloField P.q₀) : Ω)) =
          starRingEnd ℂ (embC (zeta P.q₀ ℚ (cycloField P.q₀) : Ω))
        have hpow : ((zeta P.q₀ ℚ (cycloField P.q₀) : Ω)) ^ P.q₀ = 1 := by
          simpa using congrArg (cycloField P.q₀).val hζ_spec.pow_eq_one
        have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := P.q₀) g₀ hpow
        have hq₀_gt : 1 < P.q₀ := by
          have h18 : 18480 ≤ P.q₀ := Nat.le_of_dvd (NeZero.pos _) P.dvd_18480; omega
        have hact' : g₀ (zeta P.q₀ ℚ (cycloField P.q₀) : Ω) =
            ((zeta P.q₀ ℚ (cycloField P.q₀) : Ω))⁻¹ := by
          have h1 : (cyclotomicCharMod Ω P.q₀ g₀ : ZMod P.q₀).val = P.q₀ - 1 := by
            rw [hg₀_q₀]; exact val_neg_one_of_pos hq₀_gt
          have h_eq : g₀ (zeta P.q₀ ℚ (cycloField P.q₀) : Ω) =
              (zeta P.q₀ ℚ (cycloField P.q₀) : Ω) ^ (P.q₀ - 1) := by simpa [h1] using hact
          rw [h_eq]
          have hmul : (zeta P.q₀ ℚ (cycloField P.q₀) : Ω) ^ (P.q₀ - 1) *
              (zeta P.q₀ ℚ (cycloField P.q₀) : Ω) = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow]
          exact eq_inv_of_mul_eq_one_left hmul
        rw [hact', map_inv₀]
        have hnorm : ‖embC (zeta P.q₀ ℚ (cycloField P.q₀) : Ω)‖ = 1 :=
          (hζ_spec.map_of_injective (embC.comp (cycloField P.q₀).val.toRingHom).injective).norm'_eq_one
            (NeZero.ne _)
        exact Complex.inv_eq_conj hnorm
      have h_adjoin : Algebra.adjoin ℚ ({zeta P.q₀ ℚ (cycloField P.q₀)} : Set (cycloField P.q₀)) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ_spec
      have hle : Algebra.adjoin ℚ ({zeta P.q₀ ℚ (cycloField P.q₀)} : Set (cycloField P.q₀)) ≤ S := by
        rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hζ_mem
      exact fun y hy ↦ hle (h_adjoin.symm ▸ Algebra.mem_top : (⟨y, hy⟩ : cycloField P.q₀) ∈ _)
    apply embC.injective
    change embC (g₀ (φ a)) = embC (φ a)
    rw [hconj_on_q₀ (φ a) hmem_q₀]
    have hreal : ComplexEmbedding.IsReal (embC.comp φ) := IsTotallyReal.complexEmbedding_isReal _
    simpa [RingHom.comp_apply] using RingHom.congr_fun hreal a
  obtain ⟨hF, hhF, hchar⟩ := exists_fixing_of_fixing_inf_cycloField (P.FInΩ s) (P.q₁ s) h_fix_inf
  exact P.mem_galSubgroup_of_exists_gal s (-1) ⟨hF, hhF, hchar.trans hg₀⟩

/-- Exact cardinality of `P.galSubgroup s`: `|H| * [k^ab : ℚ] = φ(q₁)` (`erh-6` commutator count
/ `prop:field`(a),(c), now for the intrinsic CM host `F = k(√−δ)`!). -/
lemma card_galSubgroup_mul_finrank :
    Fintype.card (P.galSubgroup s) * Module.finrank ℚ (abelianSubfield k) = (P.q₁ s).totient := by
  let φk : k →+* Ω := (algebraMap (P.E s) Ω).comp (algebraMap k (P.E s))
  let kAb : IntermediateField ℚ Ω := (abelianSubfield k).map φk.toRatAlgHom
  have hkAb_le : kAb ≤ cycloField (P.q₁ s) := by
    rintro _ ⟨a, ha, rfl⟩
    exact map_mem_cycloField_of_abelianConductor_dvd
      (P.abelianConductor_dvd_q₀.trans (P.q₀.dvd_mul_right (towerDeg s))) φk ha
  let H_ab : Subgroup Gal(Ω/ℚ) := _root_.fixingSubgroup Gal(Ω/ℚ) (kAb : Set Ω)
  have hker_le : cycloGalGroup (P.q₁ s) ≤ H_ab := fun g hg ↦
    (mem_fixingSubgroup_iff Gal(Ω/ℚ)).2 fun x hx ↦ hkAb_le hx ⟨g, hg⟩
  have hHab_open : H_ab.IsOpen :=
    Subgroup.isOpen_mono hker_le (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/ℚ)) (N := P.q₁ s)).out
  have : IsClosed (H_ab : Set Gal(Ω/ℚ)) := H_ab.isClosed_of_isOpen hHab_open
  have h_img : H_ab.map (cyclotomicCharMod Ω (P.q₁ s)) = P.galSubgroup s := by
    ext u
    constructor
    · rintro ⟨g₀, hg₀_fix, rfl⟩
      have h_fix_inf : ∀ x : Ω,
          x ∈ (P.FInΩ s ⊓ cycloField (P.q₁ s) : IntermediateField ℚ Ω) → g₀ x = x := by
        intro x hx
        rw [P.FInΩ_inf_cycloField_eq s] at hx
        exact (mem_fixingSubgroup_iff Gal(Ω/ℚ)).1 hg₀_fix x hx
      obtain ⟨hF, hhF, hchar⟩ :=
        exists_fixing_of_fixing_inf_cycloField (P.FInΩ s) (P.q₁ s) h_fix_inf
      exact P.mem_galSubgroup_of_exists_gal s _ ⟨hF, hhF, hchar⟩
    · rintro ⟨σ, rfl⟩
      let j : P.E s →ₐ[ℚ] Ω := IsScalarTower.toAlgHom ℚ (P.E s) Ω
      let e : j.fieldRange ≃ₐ[ℚ] j.fieldRange :=
        (AlgEquiv.ofInjectiveField j).symm.trans
          ((σ.restrictScalars ℚ).trans (AlgEquiv.ofInjectiveField j))
      let g : Gal(Ω/ℚ) := e.liftNormal Ω
      have hgj (x : P.E s) : g (j x) = j (σ x) := by
        have hx := e.liftNormal_commutes Ω ⟨j x, ⟨x, rfl⟩⟩
        have he : (e ⟨j x, ⟨x, rfl⟩⟩ : Ω) = j (σ x) := by
          have h1 : (AlgEquiv.ofInjectiveField j) x = ⟨j x, ⟨x, rfl⟩⟩ := rfl
          have h2 : (AlgEquiv.ofInjectiveField j).symm ⟨j x, ⟨x, rfl⟩⟩ = x := by
            rw [← h1, AlgEquiv.symm_apply_apply]
          change ((AlgEquiv.ofInjectiveField j)
            (σ ((AlgEquiv.ofInjectiveField j).symm ⟨j x, ⟨x, rfl⟩⟩)) : Ω) = j (σ x)
          rw [h2]; rfl
        exact hx.trans he
      refine ⟨g, (mem_fixingSubgroup_iff Gal(Ω/ℚ)).2 fun x hx ↦ ?_, ?_⟩
      · obtain ⟨a, -, rfl⟩ := hx
        change g (j (algebraMap P.F (P.E s) (algebraMap k P.F a))) =
          j (algebraMap P.F (P.E s) (algebraMap k P.F a))
        rw [hgj, σ.commutes]
      · have hζ : g (j (P.ζ s)) = j (P.ζ s) ^ (P.galToUnits s σ : ZMod (P.q₁ s)).val := by
          rw [hgj, P.galToUnits_spec s σ, map_pow]
        have hprim : IsPrimitiveRoot (j (P.ζ s)) (P.q₁ s) :=
          isPrimitiveRoot_zeta.map_of_injective j.injective
        have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := P.q₁ s) g hprim.pow_eq_one
        have heq : j (P.ζ s) ^ (cyclotomicCharMod Ω (P.q₁ s) g : ZMod (P.q₁ s)).val =
            j (P.ζ s) ^ (P.galToUnits s σ : ZMod (P.q₁ s)).val := hact.symm.trans hζ
        exact Units.ext ((ZMod.val_injective (P.q₁ s))
          (hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) heq))
  have h_index_eq : (P.galSubgroup s).index = H_ab.index := by
    rw [← h_img]
    have hcomap : (H_ab.map (cyclotomicCharMod Ω (P.q₁ s))).comap (cyclotomicCharMod Ω (P.q₁ s)) =
        H_ab := by
      ext g
      simp only [Subgroup.mem_comap, Subgroup.mem_map]
      constructor
      · rintro ⟨g₀, hg₀, h_eq⟩
        have hdiff : g₀⁻¹ * g ∈ (cyclotomicCharMod Ω (P.q₁ s)).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, h_eq, inv_mul_cancel]
        have h1 : g₀⁻¹ * g ∈ H_ab := hker_le hdiff
        simpa using mul_mem hg₀ h1
      · intro hg
        exact ⟨g, hg, rfl⟩
    have hidx := Subgroup.index_comap_of_surjective (H_ab.map (cyclotomicCharMod Ω (P.q₁ s)))
      (cyclotomicCharMod_surjective (N := P.q₁ s))
    rw [hcomap] at hidx
    exact hidx.symm
  have h_idx_hab : H_ab.index = Module.finrank ℚ (abelianSubfield k) := by
    have : Fact H_ab.IsOpen := ⟨hHab_open⟩
    have h1 : Module.finrank ℚ kAb = H_ab.index := by
      have hfix : fixedFieldOf H_ab = kAb := fixedFieldOf_fixingSubgroup kAb
      rw [← hfix, finrank_fixedFieldOf]
    rw [← h1]
    let f : abelianSubfield k →ₐ[ℚ] kAb :=
      { toFun := fun x ↦ ⟨φk x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one φk)
        map_mul' := fun x y ↦ Subtype.ext (map_mul φk x.1 y.1)
        map_zero' := Subtype.ext (map_zero φk)
        map_add' := fun x y ↦ Subtype.ext (map_add φk x.1 y.1)
        commutes' := fun q ↦ Subtype.ext (map_ratCast φk q) }
    have hbij : Function.Bijective f :=
      ⟨fun x y h ↦ Subtype.ext (φk.injective (congrArg Subtype.val h)),
       fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
    exact (AlgEquiv.ofBijective f hbij).toLinearEquiv.finrank_eq.symm
  have hmul := (P.galSubgroup s).card_mul_index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    h_index_eq, h_idx_hab] at hmul
  exact hmul

/-- The number of infinite places of `E_s = F(ζ_{q₁})` is
`[k : k^ab] * (towerDeg s * φ(q₀))` (`prop:field`(c), `erh-6` intrinsic count). -/
lemma numInfPlaces_E (s : ℕ) :
    Core.numInfPlaces (P.E s) =
      Module.finrank (abelianSubfield k) k * (towerDeg s * P.q₀.totient) := by
  have h_ab_pos : 0 < Module.finrank ℚ (abelianSubfield k) := Module.finrank_pos
  have h_fin_E : Module.finrank ℚ (P.E s) = 2 * Core.numInfPlaces (P.E s) := by
    simp [finrank_eq_two_mul_card_infinitePlace, Core.numInfPlaces]
  have h_gal_E : Module.finrank P.F (P.E s) = Fintype.card (P.galSubgroup s) := by
    rw [← IsGalois.card_aut_eq_finrank P.F (P.E s), Nat.card_eq_fintype_card]
    exact Fintype.card_congr (P.galOfSubgroup s).symm.toEquiv
  have h_mul : 2 * Core.numInfPlaces (P.E s) * Module.finrank ℚ (abelianSubfield k) =
      2 * (Module.finrank (abelianSubfield k) k * (towerDeg s * P.q₀.totient)) *
        Module.finrank ℚ (abelianSubfield k) := by
    calc 2 * Core.numInfPlaces (P.E s) * Module.finrank ℚ (abelianSubfield k)
        = Module.finrank ℚ (P.E s) * Module.finrank ℚ (abelianSubfield k) := by rw [h_fin_E]
      _ = Module.finrank ℚ k * Module.finrank k P.F * Module.finrank P.F (P.E s) *
            Module.finrank ℚ (abelianSubfield k) := by
          rw [Module.finrank_mul_finrank ℚ k P.F, Module.finrank_mul_finrank ℚ P.F (P.E s)]
      _ = (Module.finrank ℚ (abelianSubfield k) * Module.finrank (abelianSubfield k) k) *
            2 * Fintype.card (P.galSubgroup s) * Module.finrank ℚ (abelianSubfield k) := by
          rw [Module.finrank_mul_finrank ℚ (abelianSubfield k) k, P.finrank_k_F, h_gal_E]
      _ = 2 * (Module.finrank (abelianSubfield k) k *
            (Fintype.card (P.galSubgroup s) * Module.finrank ℚ (abelianSubfield k))) *
            Module.finrank ℚ (abelianSubfield k) := by ring
      _ = 2 * (Module.finrank (abelianSubfield k) k * (towerDeg s * P.q₀.totient)) *
            Module.finrank ℚ (abelianSubfield k) := by
          rw [P.card_galSubgroup_mul_finrank s, totient_q₁_eq]; ring
  exact Nat.eq_of_mul_eq_mul_left two_pos (Nat.eq_of_mul_eq_mul_right h_ab_pos h_mul)

/-- In the row of `P.basePlace`, the places are precisely the orbit of `P.basePlaceE s` under
`P.galSubgroup s`. -/
lemma placeRow_eq_basePlace_iff (v : P.Φ s) :
    P.placeRow s v = P.basePlace ↔ ∃ u : P.galSubgroup s, u • P.basePlaceE s = v := by
  constructor
  · intro hv
    have h_on_k : ∀ a : k, Φ v (algebraMap k (P.E s) a) = P.baseEmb a := fun a ↦ by
      have := RingHom.congr_fun (P.placeRow_embedding s v) a
      rw [hv] at this
      exact this.symm
    have h_on_F : ∀ c : P.F, Φ v (algebraMap P.F (P.E s) c) = (c : ℂ) := by
      intro c
      have hc : c ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc
      · rintro _ rfl
        change Φ v (P.rE s) = P.sqrtNegDeltaC
        rw [P.phi_rE s v, hv, sqrtNegDeltaC]
      · intro a
        rw [← IsScalarTower.algebraMap_apply k P.F (P.E s), h_on_k a]
        rfl
      · intro a b _ _ ha hb; simp [map_add, ha, hb]
      · intro a b _ _ ha hb; simp [map_mul, ha, hb]
    let φv : P.E s →ₐ[P.F] ℂ := { toRingHom := Φ v, commutes' := h_on_F }
    let φ₀ : P.E s →ₐ[P.F] ℂ := IsAlgClosed.lift
    have hφ₀_eq : φ₀.toRingHom = Φ (P.basePlaceE s) := (P.embOfPlace_basePlaceE s).symm
    have h_mem (x : P.E s) : φv x ∈ φ₀.fieldRange := by
      let fP : Polynomial P.F := minpoly P.F x
      have hmon : fP.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
      have hspl : (fP.map (algebraMap P.F (P.E s))).Splits :=
        Normal.splits (F := P.F) (K := P.E s) inferInstance x
      have hev : ((fP.map (algebraMap P.F (P.E s))).map φ₀.toRingHom).eval (φv x) = 0 := by
        rw [Polynomial.map_map, show φ₀.toRingHom.comp (algebraMap P.F (P.E s)) =
            algebraMap P.F ℂ from RingHom.ext fun c ↦ φ₀.commutes c,
          Polynomial.eval_map, ← Polynomial.aeval_def]
        have h0 : Polynomial.aeval x fP = 0 := minpoly.aeval P.F x
        simpa [Polynomial.aeval_algHom_apply] using congrArg φv h0
      obtain ⟨y, hy⟩ := exists_map_eq_of_splits φ₀.toRingHom (hmon.map _) hspl hev
      exact ⟨y, hy⟩
    let σ₀ : P.E s →ₐ[P.F] P.E s := (AlgEquiv.ofInjectiveField φ₀).symm.toAlgHom.comp
      (φv.codRestrict φ₀.fieldRange.toSubalgebra h_mem)
    let σ : Gal(P.E s / P.F) :=
      AlgEquiv.ofBijective σ₀
        ⟨σ₀.injective, LinearMap.surjective_of_injective (f := σ₀.toLinearMap) σ₀.injective⟩
    refine ⟨(P.galOfSubgroup s).symm σ, ?_⟩
    apply P.placeRow_placeCoord_injective s
    refine Prod.ext ?_ ?_
    · change P.placeRow s ((P.galOfSubgroup s).symm σ • P.basePlaceE s) = P.placeRow s v
      rw [P.placeRow_smul s, P.placeRow_basePlaceE s, hv]
    · change P.placeCoord s ((P.galOfSubgroup s).symm σ • P.basePlaceE s) = P.placeCoord s v
      have hσ_phi (x : P.E s) : Φ (P.basePlaceE s) (σ x) = Φ v x := by
        rw [← hφ₀_eq]
        change φ₀ ((AlgEquiv.ofInjectiveField φ₀).symm ⟨φv x, h_mem x⟩) = φv x
        exact congrArg Subtype.val (AlgEquiv.apply_symm_apply (AlgEquiv.ofInjectiveField φ₀) _)
      rw [P.placeCoord_smul s, P.placeCoord_basePlaceE s, mul_one, eq_comm, P.placeCoord_eq_iff s,
        ← hσ_phi (P.ζ s), show ((P.galOfSubgroup s).symm σ).1 = P.galToUnits s σ from rfl,
        P.galToUnits_spec s σ, map_pow]
      rfl
  · rintro ⟨u, rfl⟩
    rw [P.placeRow_smul s, P.placeRow_basePlaceE s]

/-- Exactly `towerDeg s = q₁ / q₀` infinite places of `E_s` lie in `row(ς₀)` and have class `1`
modulo `q₀`. -/
lemma card_row_placeClass_eq_one_eq_towerDeg {P : Parameters k} {s : ℕ} (h_dvd : P.q₀ ∣ P.q₁ s) :
    Finset.card (Finset.univ.filter fun v : P.Φ s ↦
      P.placeRow s v = P.basePlace ∧ P.placeClass h_dvd v = 1) = towerDeg s := by
  let kerQ₀ : Subgroup (ZMod (P.q₁ s))ˣ := (ZMod.unitsMap h_dvd).ker
  have hker_le : kerQ₀ ≤ P.galSubgroup s := fun u hu ↦
    P.mem_galSubgroup_of_modEq_one s (by simpa [kerQ₀, MonoidHom.mem_ker] using hu)
  have hcard_ker : Fintype.card kerQ₀ = towerDeg s := by
    have h_index : kerQ₀.index = P.q₀.totient := by
      simp [kerQ₀, Subgroup.index_ker, ZMod.unitsMap_surjective]
    have hmul := kerQ₀.card_mul_index
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      h_index, totient_q₁_eq, mul_comm P.q₀.totient] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.2 (NeZero.pos P.q₀)) hmul
  rw [← hcard_ker]
  refine Finset.card_bij (fun (v : P.Φ s) hv ↦
      ⟨P.placeCoord s v, (Finset.mem_filter.1 hv).2.2⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u hu v hv h_eq
    exact P.placeRow_placeCoord_injective s
      (Prod.ext ((Finset.mem_filter.1 hu).2.1.trans (Finset.mem_filter.1 hv).2.1.symm)
        (congrArg Subtype.val h_eq))
  · intro ⟨u, hu⟩ _
    refine ⟨(⟨u, hker_le hu⟩ : P.galSubgroup s) • P.basePlaceE s, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [P.placeRow_smul s, P.placeRow_basePlaceE s]
      · simp [placeClass, P.placeCoord_smul s, P.placeCoord_basePlaceE s,
          show ZMod.unitsMap h_dvd u = 1 from hu]
    · ext
      simp [P.placeCoord_smul s, P.placeCoord_basePlaceE s]

/-- Every root of unity of `E_s = F(ζ_{q₁})` is a power of `ζ` (`prop:field`(b), via
`QuadraticCyclotomicTorsion.isOfFinOrder_mem_adjoin_of_sq_eq_neg`!). -/
lemma exists_zeta_pow_eq {P : Parameters k} {s : ℕ} {y : P.E s} (hy : IsOfFinOrder y) :
    ∃ m < P.q₁ s, P.ζ s ^ m = y := by
  refine isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one ?_
  -- Step 1: `y ∈ k(ζ)` by `isOfFinOrder_mem_adjoin_of_sq_eq_neg`.
  obtain ⟨h_prime, h_ne_bot, hδ2, hd_mem, hd_not_sq⟩ := P.isPrime_span_δ
  have h_top_E : IntermediateField.adjoin k ({P.rE s, P.ζ s} : Set (P.E s)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (isPrimitiveRoot_zeta (P := P) (s := s))]
      trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ rfl
      exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
    · intro c
      have hc : c ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc
      · rintro _ rfl
        exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
      · intro a
        rw [← IsScalarTower.algebraMap_apply k P.F (P.E s)]
        exact (IntermediateField.adjoin k {P.rE s, P.ζ s}).algebraMap_mem a
      · intro _ _ _ _ ha hb; simp [map_add]; exact add_mem ha hb
      · intro _ _ _ _ ha hb; simp [map_mul]; exact mul_mem ha hb
    · intro _ _ _ _ ha hb; exact add_mem ha hb
    · intro _ _ _ _ ha hb; exact mul_mem ha hb
  have hrE_sq : (P.rE s) ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
    rw [rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
  have hy_kζ : y ∈ IntermediateField.adjoin k ({P.ζ s} : Set (P.E s)) :=
    isOfFinOrder_mem_adjoin_of_sq_eq_neg (Ideal.span {P.δ}) h_ne_bot
      (Ideal.mem_span_singleton_self P.δ) hδ2 P.d_prime (by linarith [P.thirteen_le_d])
      hd_mem hd_not_sq hrE_sq isPrimitiveRoot_zeta (P.q₁_notMem_span_δ s) h_top_E y hy
  -- Step 2: `j y ∈ (kInΩ ⊔ cycloField q₁) ⊓ cycloField (q₁ * orderOf y) = cycloField q₁`,
  -- so `orderOf y ∣ q₁` since `2 ∣ q₁`.
  let j : P.E s →ₐ[ℚ] Ω := IsScalarTower.toAlgHom ℚ (P.E s) Ω
  have hord_pos : 0 < orderOf y := orderOf_pos_iff.2 hy
  have : NeZero (orderOf y) := ⟨hord_pos.ne'⟩
  set M : ℕ := P.q₁ s * orderOf y
  have hM_dvd : P.q₁ s ∣ M := dvd_mul_right _ _
  have h_jy_mem_kζ : j y ∈ (P.kInΩ s ⊔ cycloField (P.q₁ s) : IntermediateField ℚ Ω) := by
    have hζ_int : IsIntegral k (P.ζ s) :=
      IsIntegral.of_pow (NeZero.pos (P.q₁ s)) (by rw [isPrimitiveRoot_zeta.pow_eq_one]; exact isIntegral_one)
    have hy_alg : y ∈ Algebra.adjoin k ({P.ζ s} : Set (P.E s)) := by
      have h1 : y ∈ (IntermediateField.adjoin k ({P.ζ s} : Set (P.E s))).toSubalgebra := hy_kζ
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic] at h1
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy_alg
    · rintro _ rfl
      refine le_sup_right (b := cycloField (P.q₁ s)) fun g ↦ ?_
      have hpow : (j (P.ζ s)) ^ P.q₁ s = 1 := by
        rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
      have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := P.q₁ s) g.1 hpow
      have h1 : (cyclotomicCharMod Ω (P.q₁ s) g.1 : ZMod (P.q₁ s)) = 1 := by
        simpa [cycloGalGroup] using congrArg Units.val g.2
      have hlt : 1 < P.q₁ s := by
        have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
        omega
      change g.1 (j (P.ζ s)) = j (P.ζ s)
      simpa [h1, ZMod.val_one'' hlt.ne'] using hact
    · intro a
      exact le_sup_left (a := P.kInΩ s) ⟨a, rfl⟩
    · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro _ _ _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
  have h_jy_mem_M : j y ∈ cycloField M := fun g ↦ by
    have hpow : (j y) ^ M = 1 := by
      rw [← map_pow, show M = orderOf y * P.q₁ s from mul_comm _ _, pow_mul,
        pow_orderOf_eq_one, one_pow, map_one]
    have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := M) g.1 hpow
    have h1 : (cyclotomicCharMod Ω M g.1 : ZMod M) = 1 := by
      simpa [cycloGalGroup] using congrArg Units.val g.2
    have hlt : 1 < M := by
      have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
      have : P.q₁ s ≤ M := Nat.le_mul_of_pos_right _ hord_pos
      omega
    change g.1 (j y) = j y
    simpa [h1, ZMod.val_one'' hlt.ne'] using hact
  have h_jy_cyc : j y ∈ cycloField (P.q₁ s) := fun ⟨g, hg⟩ ↦ by
    have h_fix_inf : ∀ x : Ω, x ∈ (P.kInΩ s ⊓ cycloField M : IntermediateField ℚ Ω) → g x = x := by
      intro x hx
      rw [P.kInΩ_inf_cycloField_eq s M (P.abelianConductor_dvd_q₀.trans
        ((P.q₀.dvd_mul_right _).trans hM_dvd))] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact (map_mem_cycloField_of_abelianConductor_dvd
        (P.abelianConductor_dvd_q₀.trans (P.q₀.dvd_mul_right _)) _ ha) ⟨g, hg⟩
    obtain ⟨hA, hhA_fix, hhA_char⟩ := exists_fixing_of_fixing_inf_cycloField (P.kInΩ s) M h_fix_inf
    have hhA_q₁ : hA ∈ cycloGalGroup (P.q₁ s) := by
      change cyclotomicCharMod Ω (P.q₁ s) hA = 1
      ext
      rw [← cyclotomicCharMod_castHom_of_dvd hM_dvd hA, hhA_char,
        cyclotomicCharMod_castHom_of_dvd hM_dvd g]
      simpa [cycloGalGroup] using congrArg Units.val hg
    have hhA_sup : ∀ z ∈ (P.kInΩ s ⊔ cycloField (P.q₁ s) : IntermediateField ℚ Ω), hA z = z := by
      let S : IntermediateField ℚ Ω :=
        { carrier := {z : Ω | hA z = z}
          mul_mem' := fun {a b} ha hb ↦ by change hA (a * b) = a * b; rw [map_mul, ha, hb]
          one_mem' := by change hA 1 = 1; simp
          add_mem' := fun {a b} ha hb ↦ by change hA (a + b) = a + b; rw [map_add, ha, hb]
          zero_mem' := by change hA 0 = 0; simp
          inv_mem' := fun {a} ha ↦ by change hA a⁻¹ = a⁻¹; rw [map_inv₀, ha]
          algebraMap_mem' := fun q ↦ by change hA (algebraMap ℚ Ω q) = algebraMap ℚ Ω q; simp }
      have hle : P.kInΩ s ⊔ cycloField (P.q₁ s) ≤ S := sup_le hhA_fix fun z hz ↦ hz ⟨hA, hhA_q₁⟩
      exact fun z hz ↦ hle hz
    have hdiff : g⁻¹ * hA ∈ cycloGalGroup M := by
      change cyclotomicCharMod Ω M (g⁻¹ * hA) = 1
      rw [map_mul, map_inv, hhA_char, inv_mul_cancel]
    have h1 : (g⁻¹ * hA) (j y) = j y := h_jy_mem_M ⟨g⁻¹ * hA, hdiff⟩
    have h2 : hA (j y) = j y := hhA_sup (j y) h_jy_mem_kζ
    change g (j y) = j y
    have h3 : g ((g⁻¹ * hA) (j y)) = hA (j y) := by simp [AlgEquiv.mul_apply]
    rw [h1, h2] at h3
    exact h3
  have h_dvd : orderOf y ∣ P.q₁ s := by
    have h_prim : IsPrimitiveRoot (⟨j y, h_jy_cyc⟩ : cycloField (P.q₁ s)) (orderOf y) :=
      IsPrimitiveRoot.of_map_of_injective (f := (cycloField (P.q₁ s)).val)
        ((IsPrimitiveRoot.orderOf y).map_of_injective j.injective) (cycloField (P.q₁ s)).val.injective
    simpa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := P.q₁ s), parity_simps,
      even_iff_two_dvd.2 (P.two_dvd_q₀.mul_right _)] using
      NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot h_prim
  exact orderOf_dvd_iff_pow_eq_one.1 h_dvd

/-- The norm of `ζ` from `E_s = F(ζ_{q₁})` to `F = k(√−δ)` is `1` for every totally real `k`,
since `-1 ∈ P.galSubgroup s` pairs every `σ(ζ)` with its distinct inverse `σ(ζ)⁻¹`. -/
lemma norm_zeta_eq_one {P : Parameters k} {s : ℕ} : Algebra.norm P.F (P.ζ s) = 1 := by
  classical
  apply (algebraMap P.F (P.E s)).injective
  rw [map_one, Algebra.norm_eq_prod_automorphisms]
  let τ : Gal(P.E s / P.F) := P.galOfSubgroup s ⟨-1, P.neg_one_mem_galSubgroup s⟩
  have hτ_sq : τ * τ = 1 := by
    have hsq : (⟨-1, P.neg_one_mem_galSubgroup s⟩ : P.galSubgroup s) *
        ⟨-1, P.neg_one_mem_galSubgroup s⟩ = 1 := Subtype.ext (by simp)
    rw [← map_mul, hsq, map_one]
  have hτ_ne : τ ≠ 1 := by
    intro h1
    have := congrArg (P.galToUnits s) h1
    have hneg : P.galToUnits s τ = -1 :=
      congrArg Subtype.val ((P.galOfSubgroup s).symm_apply_apply ⟨-1, P.neg_one_mem_galSubgroup s⟩)
    rw [hneg, map_one] at this
    have hgt : 2 < P.q₁ s := by
      have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _); omega
    have hval := congrArg (fun u : (ZMod (P.q₁ s))ˣ ↦ (u : ZMod (P.q₁ s)).val) this
    rw [Units.val_neg, Units.val_one, val_neg_one_of_pos (by omega)] at hval
    have h1val : (1 : ZMod (P.q₁ s)).val = 1 := by
      have hlt1 : 1 < P.q₁ s := by omega
      simpa using ZMod.val_natCast_of_lt hlt1
    rw [h1val] at hval; omega
  have hτ_zeta : τ (P.ζ s) = (P.ζ s)⁻¹ := by
    have h := P.galOfSubgroup_zeta s ⟨-1, P.neg_one_mem_galSubgroup s⟩
    have hgt : 1 < P.q₁ s := by
      have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _); omega
    rw [Units.val_neg, Units.val_one, val_neg_one_of_pos hgt] at h
    rw [h]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega), isPrimitiveRoot_zeta.pow_eq_one]
  -- Partition `Gal(E_s / F)` into pairs `{σ, σ * τ}`, each contributing `σ(ζ) * σ(ζ)⁻¹ = 1`.
  have h_inv_act (σ : Gal(P.E s / P.F)) : (σ * τ) * τ = σ := by rw [mul_assoc, hτ_sq, mul_one]
  have h_ne_act (σ : Gal(P.E s / P.F)) : σ * τ ≠ σ := fun h ↦ hτ_ne (by simpa using h)
  have h_half : ∀ A : Finset Gal(P.E s / P.F), (∀ σ ∈ A, σ * τ ∈ A) →
      ∏ σ ∈ A, σ (P.ζ s) = 1 := by
    intro A
    induction hn : A.card using Nat.strong_induction_on generalizing A with
    | _ n ih =>
      intro hA
      rcases A.eq_empty_or_nonempty with rfl | ⟨σ, hσ⟩
      · simp
      · set A' : Finset Gal(P.E s / P.F) := (A.erase σ).erase (σ * τ)
        have hστ : σ * τ ∈ A := hA σ hσ
        have hστ_er : σ * τ ∈ A.erase σ := Finset.mem_erase.2 ⟨h_ne_act σ, hστ⟩
        have hcard' : A'.card < n := by
          rw [← hn, Finset.card_erase_of_mem hστ_er, Finset.card_erase_of_mem hσ]
          have : 2 ≤ A.card := Finset.one_lt_card.2 ⟨σ, hσ, σ * τ, hστ, (h_ne_act σ).symm⟩
          omega
        have hA'_inv : ∀ g ∈ A', g * τ ∈ A' := fun g hg ↦ by
          have hgA : g ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)
          have h1 : g ≠ σ * τ := (Finset.mem_erase.1 hg).1
          have h2 : g ≠ σ := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hg)).1
          refine Finset.mem_erase.2 ⟨fun h ↦ h2 ?_, Finset.mem_erase.2 ⟨fun h ↦ h1 ?_, hA g hgA⟩⟩
          · exact mul_right_cancel h
          · rw [← h, h_inv_act]
        have h_eq : A = insert σ (insert (σ * τ) A') := by
          ext g
          by_cases hg1 : g = σ
          · subst hg1; simp [hσ]
          · by_cases hg2 : g = σ * τ
            · subst hg2; simp [hστ]
            · simp [A', hg1, hg2]
        have h_not1 : σ * τ ∉ A' := fun h ↦ (Finset.mem_erase.1 h).1 rfl
        have h_not2 : σ ∉ insert (σ * τ) A' := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨(h_ne_act σ).symm, fun h ↦ (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl⟩
        rw [h_eq, Finset.prod_insert h_not2, Finset.prod_insert h_not1,
          ih A'.card hcard' A' rfl hA'_inv, mul_one, AlgEquiv.mul_apply, hτ_zeta, map_inv₀,
          mul_inv_cancel₀ (map_ne_zero_iff σ σ.injective |>.2 (isPrimitiveRoot_zeta.ne_zero (NeZero.ne _)))]
  exact h_half Finset.univ (fun _ _ ↦ Finset.mem_univ _)

/-- The product of `Φ v (P.ζ s)` over all infinite places `v` of `E_s = F(ζ_{q₁})` is `1`,
via pairing `v ↔ ⟨-1, neg_one_mem_galSubgroup⟩ • v`. -/
lemma prod_phi_zeta_eq_one {P : Parameters k} {s : ℕ} :
    ∏ v : P.Φ s, Φ v (P.ζ s) = 1 := by
  classical
  let neg1 : P.galSubgroup s := ⟨-1, P.neg_one_mem_galSubgroup s⟩
  have hq₁_gt : 2 < P.q₁ s := by
    have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _); omega
  have h_inv_act (w : P.Φ s) : neg1 • (neg1 • w) = w := by
    rw [← mul_smul]
    have h1 : neg1 * neg1 = 1 := Subtype.ext (by simp [neg1])
    rw [h1, one_smul]
  have h_phi_neg1_zeta (w : P.Φ s) : Φ (neg1 • w) (P.ζ s) = (Φ w (P.ζ s))⁻¹ := by
    rw [P.phi_smul s neg1 w, P.galOfSubgroup_zeta s neg1, map_pow]
    change (Φ w (P.ζ s)) ^ (-1 : ZMod (P.q₁ s)).val = (Φ w (P.ζ s))⁻¹
    rw [val_neg_one_of_pos (by omega)]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← map_pow, isPrimitiveRoot_zeta.pow_eq_one,
      map_one]
  have h_half_lt (u : (ZMod (P.q₁ s))ˣ) :
      (((-u : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val < P.q₁ s / 2) ↔
        ¬((u : ZMod (P.q₁ s)).val < P.q₁ s / 2) := by
    have hu_lt : (u : ZMod (P.q₁ s)).val < P.q₁ s := ZMod.val_lt _
    have hu_ne0 : (u : ZMod (P.q₁ s)).val ≠ 0 := by
      intro h0
      have hu0 : (u : ZMod (P.q₁ s)) = 0 := by
        rw [← ZMod.natCast_zmod_val (u : ZMod (P.q₁ s)), h0, Nat.cast_zero]
      have h1 : (1 : ZMod (P.q₁ s)) = 0 := by
        calc (1 : ZMod (P.q₁ s)) = (u : ZMod (P.q₁ s)) * (u⁻¹ : ZMod (P.q₁ s)) := by simp
          _ = 0 := by rw [hu0, zero_mul]
      exact absurd (congrArg ZMod.val h1) (by simp [ZMod.val_one'' (by omega : P.q₁ s ≠ 1)])
    have h_even : 2 ∣ P.q₁ s := P.two_dvd_q₀.mul_right _
    have hu_ne_half : (u : ZMod (P.q₁ s)).val ≠ P.q₁ s / 2 := by
      intro hhalf
      have h2u : (2 : ZMod (P.q₁ s)) * (u : ZMod (P.q₁ s)) = 0 := by
        rw [← ZMod.natCast_zmod_val (u : ZMod (P.q₁ s)), hhalf, ← Nat.cast_ofNat, ← Nat.cast_mul,
          Nat.mul_div_cancel' h_even, ZMod.natCast_self]
      have h2_zero : (2 : ZMod (P.q₁ s)) = 0 := by
        calc (2 : ZMod (P.q₁ s))
            = (2 * (u : ZMod (P.q₁ s))) * ((u⁻¹ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)) := by
              rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ = 0 := by rw [h2u, zero_mul]
      have h_dvd2 : P.q₁ s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (P.q₁ s)).1 h2_zero
      exact absurd (Nat.le_of_dvd (by norm_num) h_dvd2) (by omega)
    have hneg_val : (((-u : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val) =
        P.q₁ s - (u : ZMod (P.q₁ s)).val := by
      change (-(u : ZMod (P.q₁ s))).val = P.q₁ s - (u : ZMod (P.q₁ s)).val
      rw [ZMod.neg_val]
      simp [show (u : ZMod (P.q₁ s)) ≠ 0 from fun h ↦ hu_ne0 (by simp [h])]
    rw [hneg_val]
    omega
  let S : Finset (P.Φ s) := Finset.univ.filter fun w ↦
    (P.placeCoord s w : ZMod (P.q₁ s)).val < P.q₁ s / 2
  have h_mem_neg1 (w : P.Φ s) : neg1 • w ∈ S ↔ w ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P.placeCoord_smul s neg1 w]
    change (((-1 : (ZMod (P.q₁ s))ˣ) * P.placeCoord s w : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val <
        P.q₁ s / 2 ↔ _
    rw [neg_one_mul]
    exact h_half_lt (P.placeCoord s w)
  have h_disj : Disjoint S (S.image fun w ↦ neg1 • w) := by
    rw [Finset.disjoint_left]
    intro w hw himg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 himg
    exact ((h_mem_neg1 v).1 hw) hv
  have h_union : S ∪ S.image (fun w ↦ neg1 • w) = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hw : w ∈ S
    · exact Or.inl hw
    · exact Or.inr ⟨neg1 • w, (h_mem_neg1 w).2 hw, h_inv_act w⟩
  have h_inj : Function.Injective (fun w : P.Φ s ↦ neg1 • w) :=
    Function.LeftInverse.injective h_inv_act
  rw [← h_union, Finset.prod_union h_disj, Finset.prod_image (fun _ _ _ _ h ↦ h_inj h),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  rw [h_phi_neg1_zeta, mul_inv_cancel₀ (map_ne_zero_iff (Φ w) (Φ w).injective |>.2
    (isPrimitiveRoot_zeta.ne_zero (NeZero.ne _)))]

/-- The auxiliary norm prime `P.d = Nm(δ)` never splits completely in the intrinsic CM host
`P.F = k(√−δ)` (the prime ideal `(P.δ)` above `P.d` is ramified in `P.F / k`). -/
lemma not_splitsCompletely_F_d : ¬SplitsCompletely P.F P.d := by
  intro hspl
  obtain ⟨hpr, hne, -, hd_mem, -⟩ := P.isPrime_span_δ
  let qδ : FinPlace k := ⟨Ideal.span {P.δ}, hpr, hne⟩
  have hqδ_mem : qδ ∈ finPlacesAbove k P.d := (mem_finPlacesAbove_iff P.d_prime).2 hd_mem
  have h0 : P.localWeight qδ 1 = 0 :=
    P.localWeight_eq_zero_of_splitsCompletely P.d_prime hspl hqδ_mem 1
  have hqc : P.quadChar qδ.asIdeal = 0 := (P.quadChar_prime_eq_zero_iff qδ).2 rfl
  rw [Parameters.localWeight, ite_eq_right one_ne_zero] at h0
  split_ifs at h0 with hdvd
  · have hpow : 1 / qδ.asIdeal.inertiaDeg ℤ ≠ 0 := by
      have hf1 : qδ.asIdeal.inertiaDeg ℤ = 1 := Nat.eq_one_of_dvd_one hdvd
      rw [hf1]; decide
    rw [hqc, zero_pow hpow] at h0
    norm_num at h0
  · norm_num at h0

/-- The archimedean normalisation constant `exp P.colmezConst * (2 π / rootDiscr (P.E s))`
(using the intrinsic averaged Colmez constant `P.colmezConst`; equals
`exp (chowlaSelbergConst P.d) * (2 π / rootDiscr (P.E s))` at `[k : ℚ] = 1`). -/
def bigOmega : ℝ := Real.exp P.colmezConst * (2 * Real.pi / rootDiscr (P.E s))

/-- Integer witness `|d_k| * q₁ * d` lying in `differentIdeal ℤ (𝓞 (P.E s))`. -/
def diffBound : ℕ := (NumberField.discr k).natAbs * (P.q₁ s * P.d)

instance : NeZero (P.diffBound s) := by
  have h1 : (NumberField.discr k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
  exact ⟨mul_ne_zero h1 (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero)⟩

/-- Special to `ℚ`: for `k = ℚ`, the canonical embedding `P.E s →ₐ[ℚ] cycloField (P.q₁ s * P.d)`
(fails for every `[k : ℚ] > 1`, since `(δ)` is a single degree-one prime of `k` so `P.F = k(√-δ)`
is non-abelian over `ℚ` and embeds in no cyclotomic field). -/
def toCycloFieldRat (P : Parameters ℚ) (s : ℕ) : P.E s →ₐ[ℚ] cycloField (P.q₁ s * P.d) := by
  let j : P.E s →ₐ[ℚ] Ω := IsScalarTower.toAlgHom ℚ (P.E s) Ω
  have hmem : ∀ x : P.E s, j x ∈ cycloField (P.q₁ s * P.d) := by
    obtain ⟨g, hg_mem, hg_sq⟩ := exists_mem_cycloField_sq_eq_neg_d (d := P.d)
    have hrF_sq : (j (algebraMap P.F (P.E s) P.rF)) ^ 2 = -(P.d : Ω) := by
      rw [← map_pow, ← map_pow, P.rF_sq, P.δ_eq_d_rat]; simp
    have hrF_mem : j (algebraMap P.F (P.E s) P.rF) ∈ cycloField (P.q₁ s * P.d) := by
      refine cycloField_mono_of_dvd (dvd_mul_left P.d (P.q₁ s)) ?_
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hrF_sq.trans hg_sq.symm) with h | h
      · exact h.symm ▸ hg_mem
      · exact h.symm ▸ neg_mem hg_mem
    have hF_mem : ∀ c : P.F, j (algebraMap P.F (P.E s) c) ∈ cycloField (P.q₁ s * P.d) := by
      let : Algebra ℚ P.F := P.instAlgebrakF
      let SF : Subalgebra ℚ P.F :=
        { carrier := {c : P.F | j (algebraMap P.F (P.E s) c) ∈ cycloField (P.q₁ s * P.d)}
          mul_mem' := fun {a b} ha hb ↦ by
            show j (algebraMap P.F (P.E s) (a * b)) ∈ cycloField (P.q₁ s * P.d)
            rw [map_mul, map_mul]; exact mul_mem ha hb
          one_mem' := by
            show j (algebraMap P.F (P.E s) 1) ∈ cycloField (P.q₁ s * P.d); simp
          add_mem' := fun {a b} ha hb ↦ by
            show j (algebraMap P.F (P.E s) (a + b)) ∈ cycloField (P.q₁ s * P.d)
            rw [map_add, map_add]; exact add_mem ha hb
          zero_mem' := by
            show j (algebraMap P.F (P.E s) 0) ∈ cycloField (P.q₁ s * P.d); simp
          algebraMap_mem' := fun q ↦ by
            show j (algebraMap P.F (P.E s) (algebraMap ℚ P.F q)) ∈ cycloField (P.q₁ s * P.d)
            have hq : algebraMap ℚ P.F q = (q : P.F) := map_ratCast (algebraMap ℚ P.F) q
            rw [hq, map_ratCast, map_ratCast]
            exact (cycloField (P.q₁ s * P.d)).algebraMap_mem q }
      have hle : Algebra.adjoin ℚ ({P.rF} : Set P.F) ≤ SF := by
        rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hrF_mem
      exact fun c ↦ hle (P.adjoin_rF_eq_top.symm ▸ Algebra.mem_top)
    let S : Subalgebra P.F (P.E s) :=
      { carrier := {x : P.E s | j x ∈ cycloField (P.q₁ s * P.d)}
        mul_mem' := fun {a b} ha hb ↦ by
          show j (a * b) ∈ cycloField (P.q₁ s * P.d); rw [map_mul]; exact mul_mem ha hb
        one_mem' := by show j 1 ∈ cycloField (P.q₁ s * P.d); simp
        add_mem' := fun {a b} ha hb ↦ by
          show j (a + b) ∈ cycloField (P.q₁ s * P.d); rw [map_add]; exact add_mem ha hb
        zero_mem' := by show j 0 ∈ cycloField (P.q₁ s * P.d); simp
        algebraMap_mem' := hF_mem }
    have hζ_mem : P.ζ s ∈ S := by
      refine cycloField_mono_of_dvd (dvd_mul_right (P.q₁ s) P.d) fun g ↦ ?_
      have hpow : (j (P.ζ s)) ^ P.q₁ s = 1 := by
        rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
      have hact := smul_eq_pow_cyclotomicCharMod (Ω := Ω) (N := P.q₁ s) g.1 hpow
      have h1 : (cyclotomicCharMod Ω (P.q₁ s) g.1 : ZMod (P.q₁ s)) = 1 := by
        simpa [cycloGalGroup] using congrArg Units.val g.2
      have hlt : 1 < P.q₁ s := by
        have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _); omega
      change g.1 (j (P.ζ s)) = j (P.ζ s)
      simpa [h1, ZMod.val_one'' hlt.ne'] using hact
    have hle : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) ≤ S := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hζ_mem
    have h_adjoin : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top isPrimitiveRoot_zeta
    exact fun x ↦ hle (h_adjoin.symm ▸ Algebra.mem_top)
  exact j.codRestrict (cycloField (P.q₁ s * P.d)).toSubalgebra hmem

end FieldStructure

/-! ### The intrinsic Frobenius partner permutation `ptn_{ι,e}(ς, c) = (Frob_ι^e ∘ ς, -p^e c)` -/

section Partner

open scoped Classical

private lemma eq_of_pow_eq_one_of_norm_sub_lt_one {p N : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hcop : p.Coprime N) {z₁ z₂ : ℂ} (hz₁ : z₁ ^ N = 1) (hz₂ : z₂ ^ N = 1)
    (hlt : ‖ιₚ (z₁ - z₂)‖ < 1) : z₁ = z₂ := by
  have hz₂_ne : z₂ ≠ 0 := by
    intro h0; rw [h0] at hz₂
    rcases eq_or_ne N 0 with rfl | hN
    · exact absurd hcop (by simp [hp.out.ne_one])
    · simp [zero_pow hN] at hz₂
  set w := z₁ / z₂
  have hw_pow : w ^ N = 1 := by rw [div_pow, hz₁, hz₂, div_one]
  by_contra hne
  have hw_ne : w ≠ 1 := fun h ↦ hne (eq_of_div_eq_one h)
  have hgeom : ∑ i ∈ Finset.range N, w ^ i = 0 := by
    have hmul : (∑ i ∈ Finset.range N, w ^ i) * (w - 1) = 0 := by
      rw [geom_sum_mul, hw_pow, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.2 hw_ne)
  have hN_eq : (N : ℂ) = ∑ i ∈ Finset.range N, (1 - w ^ i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hgeom, sub_zero]
  have hw_norm_one : ‖ιₚ z₂‖ = 1 := by
    have hpow : ‖ιₚ z₂‖ ^ N = 1 := by
      rw [← norm_pow, ← map_pow, hz₂, map_one, norm_one]
    have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hcop; exact hp.out.ne_one (by simpa using hcop)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN_pos.ne').1 hpow
  have hw_lt : ‖ιₚ (1 - w)‖ < 1 := by
    have hsub : 1 - w = -(z₁ - z₂) / z₂ := by
      rw [show w = z₁ / z₂ from rfl]
      field_simp [hz₂_ne]; ring
    rw [hsub, map_div₀, map_neg, norm_div, norm_neg, hw_norm_one, div_one]
    exact hlt
  have hw_le_one : ‖ιₚ w‖ ≤ 1 := by
    have h1 : ‖ιₚ w‖ = 1 := by
      have hpow : ‖ιₚ w‖ ^ N = 1 := by
        rw [← norm_pow, ← map_pow, hw_pow, map_one, norm_one]
      have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hcop; exact hp.out.ne_one (by simpa using hcop)
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN_pos.ne').1 hpow
    exact h1.le
  have hterm_lt : ∀ i ∈ Finset.range N, ‖ιₚ (1 - w ^ i)‖ < 1 := by
    intro i _
    have hfac : 1 - w ^ i = (1 - w) * ∑ j ∈ Finset.range i, w ^ j := by
      have h := geom_sum_mul w i
      calc 1 - w ^ i = -(w ^ i - 1) := by ring
        _ = -((∑ j ∈ Finset.range i, w ^ j) * (w - 1)) := by rw [← h]
        _ = (1 - w) * ∑ j ∈ Finset.range i, w ^ j := by ring
    rw [hfac, map_mul, norm_mul]
    have hsum_le : ‖ιₚ (∑ j ∈ Finset.range i, w ^ j)‖ ≤ 1 := by
      rw [map_sum]
      exact Finset.induction_on (Finset.range i) (by simp) fun a s _ ih ↦ by
        rw [Finset.sum_insert ‹_›]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          (by rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw_le_one) ih)
    calc ‖ιₚ (1 - w)‖ * ‖ιₚ (∑ j ∈ Finset.range i, w ^ j)‖
        ≤ ‖ιₚ (1 - w)‖ * 1 := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ < 1 := by simpa using hw_lt
  have hN_lt : ‖ιₚ (N : ℂ)‖ < 1 := by
    rw [hN_eq, map_sum]
    have hrec : ∀ S : Finset ℕ, (∀ i ∈ S, ‖ιₚ (1 - w ^ i)‖ < 1) →
        ‖∑ i ∈ S, ιₚ (1 - w ^ i)‖ < 1 := fun S ↦
      Finset.induction_on S (by simp) fun a s ha ih hS ↦ by
        rw [Finset.sum_insert ha]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (hS a (Finset.mem_insert_self a s))
            (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)))
    exact hrec (Finset.range N) hterm_lt
  have hN_eq_one : ‖ιₚ (N : ℂ)‖ = 1 := by
    have hcast : ιₚ (N : ℂ) = algebraMap ℚ_[p] ℂ_[p] (N : ℚ_[p]) := by simp
    rw [hcast, norm_algebraMap' ℂ_[p] (N : ℚ_[p])]
    exact Padic.norm_natCast_eq_one_iff.2 hcop
  linarith

/-- The intrinsic partner map `ptn_{ι,e}(ς, c) = (Frob_ι^e ∘ ς, -p^e c)` on `P.Φ s` for a prime `p`
and `[PadicPlace p]` (`sec:places`, `prop:frob-row`). Returns the identity when `p ∣ q₁`. -/
def partner (p : ℕ) [Fact p.Prime] [PadicPlace p] (e : ℕ) (v : P.Φ s) : P.Φ s :=
  if _ : p.Coprime (P.q₁ s) then
    let L := galoisClosureC (P.E s)
    let φ : Gal(L / ℚ) := frobAtGal L ^ e
    let emb : P.E s →+* ℂ :=
      L.val.toRingHom.comp (φ.toRingHom.comp (toGaloisClosureC (P.E s) (Φ v)).toRingHom)
    let w₁ : P.Φ s := InfinitePlace.mk emb
    if 0 < (emb (P.rE s)).im then
      (⟨-1, P.neg_one_mem_galSubgroup s⟩ : P.galSubgroup s) • w₁
    else w₁
  else v

/-- Single-step Frobenius-partner permutation `ptn_{ι,1}` on `P.Φ s`. -/
abbrev frobStep (p : ℕ) [Fact p.Prime] [PadicPlace p] (v : P.Φ s) : P.Φ s :=
  P.partner s p 1 v

/-- Row formula of `partner` (`prop:frob-row`): `placeRow (partner p e v) = frobPlace k e (placeRow v)`. -/
lemma placeRow_partner {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) (e : ℕ) (v : P.Φ s) :
    P.placeRow s (P.partner s p e v) = frobPlace k e (P.placeRow s v) := by
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr k := by
    intro hdvd
    have hrad : p ∣ discrRad k := (prime_dvd_discrRad_iff k hp.out).2 hdvd
    have hq₁ : p ∣ P.q₁ s := (hrad.trans P.discrRad_dvd_q₀).mul_right (towerDeg s)
    exact hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq₁)
  let L := galoisClosureC (P.E s)
  let φ : Gal(L / ℚ) := frobAtGal L ^ e
  let emb : P.E s →+* ℂ :=
    L.val.toRingHom.comp (φ.toRingHom.comp (toGaloisClosureC (P.E s) (Φ v)).toRingHom)
  let w₁ : P.Φ s := InfinitePlace.mk emb
  have hrow_eq : P.placeRow s (P.partner s p e v) = P.placeRow s w₁ := by
    unfold partner
    rw [dite_eq_left hcop]
    dsimp only
    split_ifs
    · exact P.placeRow_smul s _ w₁
    · rfl
  rw [hrow_eq]
  have hw₁_row : P.placeRow s w₁ = InfinitePlace.mk (emb.comp (algebraMap k (P.E s))) := by
    rw [placeRow, comap_mk]
  rw [hw₁_row]
  have h_emb_k : (Φ v).comp (algebraMap k (P.E s)) = (P.placeRow s v).embedding :=
    (P.placeRow_embedding s v).symm
  let F := galoisClosureC k
  let e₁ : k →+* PadicAlgCl p :=
    (padicEmbOfPlace L).toRingHom.comp
      ((φ.toAlgHom.comp (toGaloisClosureC (P.E s) (Φ v))).toRingHom.comp (algebraMap k (P.E s)))
  let e₂ : k →+* PadicAlgCl p :=
    (padicEmbOfPlace F).toRingHom.comp
      (toGaloisClosureC k (frobPlace k e (P.placeRow s v)).embedding).toRingHom
  have h_cong (x : 𝓞 k) : (intQpBar p).valuation (e₁ x - e₂ x) < 1 := by
    have h_norm_lt : ‖e₁ x - e₂ x‖ < 1 := by
      rw [← norm_algebraMap' ℂ_[p] (e₁ x - e₂ x), map_sub]
      have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) = ιₚ (emb (algebraMap k (P.E s) x)) :=
        algebraMap_padicEmbOfPlace L _
      have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) =
          ιₚ ((frobPlace k e (P.placeRow s v)).embedding (x : k)) :=
        algebraMap_padicEmbOfPlace F _
      rw [hm1, hm2, ← map_sub]
      let xL : 𝓞 L := ⟨toGaloisClosureC (P.E s) (Φ v) (algebraMap k (P.E s) x),
        x.2.map ((toGaloisClosureC (P.E s) (Φ v)).toRingHom.comp (algebraMap k (P.E s))).toIntAlgHom⟩
      have hL_frob : ‖ιₚ (emb (algebraMap k (P.E s) x) -
          ((P.placeRow s v).embedding (x : k)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec L e xL
        have hval : (xL : ℂ) = (P.placeRow s v).embedding (x : k) := by
          change Φ v (algebraMap k (P.E s) x) = _
          rw [← RingHom.comp_apply, h_emb_k]
        rw [hval] at h
        exact h
      let xF : 𝓞 F := ⟨toGaloisClosureC k (P.placeRow s v).embedding (x : k),
        x.2.map (toGaloisClosureC k (P.placeRow s v).embedding).toRingHom.toIntAlgHom⟩
      have hF_frob : ‖ιₚ ((frobPlace k e (P.placeRow s v)).embedding (x : k) -
          ((P.placeRow s v).embedding (x : k)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec F e xF
        rw [frobPlace_embedding]
        exact h
      have hsub : emb (algebraMap k (P.E s) x) - (frobPlace k e (P.placeRow s v)).embedding (x : k) =
          (emb (algebraMap k (P.E s) x) - ((P.placeRow s v).embedding (x : k)) ^ (p ^ e)) +
          -(((frobPlace k e (P.placeRow s v)).embedding (x : k) -
            ((P.placeRow s v).embedding (x : k)) ^ (p ^ e))) := by ring
      rw [hsub, map_add, map_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hL_frob (by rw [norm_neg]; exact hF_frob))
    by_cases hz : e₁ x - e₂ x = 0
    · simp [hz]
    · have h_not_inv : (e₁ x - e₂ x)⁻¹ ∉ intQpBar p := by
        intro hmem
        have hle : ‖(e₁ x - e₂ x)⁻¹‖ ≤ 1 := hmem
        rw [_root_.norm_inv] at hle
        exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hz)).1 hle) h_norm_lt
      exact lt_of_not_ge fun hge ↦ h_not_inv <| by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
  have h_e_eq : e₁ = e₂ :=
    ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := intQpBar p)
      (by simp [intQpBar, norm_p_lt_one]) hp_discr h_cong
  have h_emb_eq : emb.comp (algebraMap k (P.E s)) = (frobPlace k e (P.placeRow s v)).embedding := by
    ext x
    have hx := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (RingHom.congr_fun h_e_eq x)
    have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) = ιₚ (emb (algebraMap k (P.E s) x)) :=
      algebraMap_padicEmbOfPlace L _
    have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) =
        ιₚ ((frobPlace k e (P.placeRow s v)).embedding x) :=
      algebraMap_padicEmbOfPlace F _
    rw [hm1, hm2] at hx
    exact ιₚ.injective hx
  rw [h_emb_eq, InfinitePlace.mk_embedding]

/-- Cyclotomic coordinate formula of `partner` (`prop:frob-row`):
`placeCoord (partner p e v) = (-p ^ e) * placeCoord v` in `ZMod q₁`. -/
lemma placeCoord_partner {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) (e : ℕ) (v : P.Φ s) :
    (P.placeCoord s (P.partner s p e v) : ZMod (P.q₁ s)) =
      -(p : ZMod (P.q₁ s)) ^ e * (P.placeCoord s v : ZMod (P.q₁ s)) := by
  let L := galoisClosureC (P.E s)
  let φ : Gal(L / ℚ) := frobAtGal L ^ e
  let emb : P.E s →+* ℂ :=
    L.val.toRingHom.comp (φ.toRingHom.comp (toGaloisClosureC (P.E s) (Φ v)).toRingHom)
  let w₁ : P.Φ s := InfinitePlace.mk emb
  have hemb_zeta : emb (P.ζ s) = (Φ v (P.ζ s)) ^ (p ^ e) := by
    have hz1 : (emb (P.ζ s)) ^ P.q₁ s = 1 := by
      rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
    have hz2 : ((Φ v (P.ζ s)) ^ (p ^ e)) ^ P.q₁ s = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one, one_pow]
    let zL : 𝓞 L := ⟨toGaloisClosureC (P.E s) (Φ v) (P.ζ s), by
      refine ⟨Polynomial.X ^ P.q₁ s - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne _), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
      rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one, sub_self]⟩
    exact eq_of_pow_eq_one_of_norm_sub_lt_one hcop hz1 hz2 (frobAtGal_pow_spec L e zL)
  have h_phi_partner_zeta : Φ (P.partner s p e v) (P.ζ s) = ((Φ v (P.ζ s)) ^ (p ^ e))⁻¹ := by
    unfold partner
    rw [dite_eq_left hcop]
    dsimp only
    split_ifs with hpos
    · have hw₁_eq : Φ w₁ = emb := (P.embOfPlace_eq_of_mk_eq s rfl hpos).symm
      have hq₁_gt : 1 < P.q₁ s := by
        have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _); omega
      let neg1 : P.galSubgroup s := ⟨-1, P.neg_one_mem_galSubgroup s⟩
      rw [P.phi_smul s neg1 w₁, P.galOfSubgroup_zeta s neg1, map_pow, hw₁_eq, hemb_zeta]
      change ((Φ v (P.ζ s)) ^ (p ^ e)) ^ ((-1 : ZMod (P.q₁ s)).val) = _
      rw [val_neg_one_of_pos hq₁_gt]
      have hpow : ((Φ v (P.ζ s)) ^ (p ^ e)) ^ P.q₁ s = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, ← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one, one_pow]
      have hmul : ((Φ v (P.ζ s)) ^ (p ^ e)) ^ (P.q₁ s - 1) * ((Φ v (P.ζ s)) ^ (p ^ e)) = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow]
      exact eq_inv_of_mul_eq_one_left hmul
    · have him_ne : (emb (P.rE s)).im ≠ 0 :=
        (P.conj_map_rF_eq_neg (emb.comp (algebraMap P.F (P.E s)))).2
      have hconj_pos : 0 < (((starRingEnd ℂ).comp emb) (P.rE s)).im := by
        simp only [RingHom.comp_apply, Complex.conj_im]
        rcases lt_or_gt_of_ne him_ne with hneg | hpos'
        · linarith
        · exact absurd hpos' hpos
      have hmk : InfinitePlace.mk ((starRingEnd ℂ).comp emb) = w₁ := by
        have h_eq : (starRingEnd ℂ).comp emb = ComplexEmbedding.conjugate emb := RingHom.ext fun _ ↦ rfl
        rw [h_eq, mk_conjugate_eq]
      have hw₁_eq : Φ w₁ = (starRingEnd ℂ).comp emb :=
        (P.embOfPlace_eq_of_mk_eq s hmk hconj_pos).symm
      rw [hw₁_eq, RingHom.comp_apply, hemb_zeta]
      have hnorm : ‖(Φ v (P.ζ s)) ^ (p ^ e)‖ = 1 := by
        rw [norm_pow]
        have h1 : ‖Φ v (P.ζ s)‖ = 1 :=
          (isPrimitiveRoot_zeta.map_of_injective (Φ v).injective).norm'_eq_one (NeZero.ne _)
        rw [h1, one_pow]
      exact (Complex.inv_eq_conj hnorm).symm
  have h_unit : IsUnit (-(p : ZMod (P.q₁ s)) ^ e) := by
    have hp_unit : IsUnit (p : ZMod (P.q₁ s)) := (ZMod.isUnit_iff_coprime p (P.q₁ s)).2 hcop
    exact (hp_unit.pow e).neg
  let u : (ZMod (P.q₁ s))ˣ := h_unit.unit * P.placeCoord s v
  suffices h_eq : P.placeCoord s (P.partner s p e v) = u by
    simpa [u, h_unit] using congrArg Units.val h_eq
  rw [P.placeCoord_eq_iff s, h_phi_partner_zeta, P.phi_zeta_eq_zetaC_pow s v, ← pow_mul]
  have hq₁_gt : 1 < P.q₁ s := by
    have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _); omega
  have h_inv : (P.zetaC s ^ ((P.placeCoord s v : ZMod (P.q₁ s)).val * p ^ e))⁻¹ =
      P.zetaC s ^ ((P.q₁ s - 1) * ((P.placeCoord s v : ZMod (P.q₁ s)).val * p ^ e)) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← add_one_mul, Nat.sub_add_cancel (by omega), pow_mul,
      (P.isPrimitiveRoot_zetaC s).pow_eq_one, one_pow]
  rw [h_inv]
  have h_mod : (P.q₁ s - 1) * ((P.placeCoord s v : ZMod (P.q₁ s)).val * p ^ e) ≡
      (u : ZMod (P.q₁ s)).val [MOD P.q₁ s] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hsub : ((P.q₁ s - 1 : ℕ) : ZMod (P.q₁ s)) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ P.q₁ s), ZMod.natCast_self, zero_sub, Nat.cast_one]
    simp only [Nat.cast_mul, Nat.cast_pow, hsub, ZMod.natCast_zmod_val, u, Units.val_mul,
      IsUnit.unit_spec]
    ring
  exact pow_eq_pow_of_modEq (P.isPrimitiveRoot_zetaC s) h_mod

/-- **Roadmap Proposition `prop:frob-row`(a):** for `p.Coprime (P.q₁ s)` and `v` in `row(ς₀)`,
`P.partner s p e v` returns to `row(ς₀)` iff `f(𝔮_ι) ∣ e`. -/
lemma placeRow_partner_eq_basePlace_iff {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) (e : ℕ) {v : P.Φ s}
    (hv : P.placeRow s v = P.basePlace) :
    P.placeRow s (P.partner s p e v) = P.basePlace ↔
      (primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg ℤ ∣ e := by
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr k := by
    intro hdvd
    have hrad : p ∣ discrRad k := (prime_dvd_discrRad_iff k hp.out).2 hdvd
    have hq₁ : p ∣ P.q₁ s := (hrad.trans P.discrRad_dvd_q₀).mul_right (towerDeg s)
    exact hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq₁)
  rw [P.placeRow_partner s hcop e v, hv]
  exact frobPlace_eq_self_iff P.basePlace hp_discr e

/-- The partner map `P.partner s p e` is a bijection on `P.Φ s`. -/
lemma partner_bijective (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (e : ℕ) :
    Function.Bijective (P.partner s p e) := by
  by_cases hcop : p.Coprime (P.q₁ s)
  · have h_inj : Function.Injective (P.partner s p e) := by
      intro u v huv
      apply P.placeRow_placeCoord_injective s
      have hrow := congrArg (P.placeRow s) huv
      rw [P.placeRow_partner s hcop e u, P.placeRow_partner s hcop e v] at hrow
      have hrow' : P.placeRow s u = P.placeRow s v := (frobPlace_bijective (k := k) (p := p) e).1 hrow
      have hcoord := congrArg (fun w ↦ (P.placeCoord s w : ZMod (P.q₁ s))) huv
      rw [P.placeCoord_partner s hcop e u, P.placeCoord_partner s hcop e v] at hcoord
      have hu : IsUnit (-(p : ZMod (P.q₁ s)) ^ e) :=
        (((ZMod.isUnit_iff_coprime p (P.q₁ s)).2 hcop).pow e).neg
      have hcoord' : P.placeCoord s u = P.placeCoord s v :=
        Units.ext (hu.mul_left_cancel hcoord)
      exact Prod.ext hrow' hcoord'
    exact ⟨h_inj, Finite.injective_iff_surjective.1 h_inj⟩
  · have h_id : P.partner s p e = id := funext fun v ↦ by simp [partner, hcop]
    rw [h_id]
    exact Function.bijective_id

/-- For odd `e`, `P.partner s p e` equals the `e`-th iterate of `P.frobStep s p`. -/
lemma partner_eq_iterate_frobStep_of_odd {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) {e : ℕ} (he : Odd e) (v : P.Φ s) :
    P.partner s p e v = (P.frobStep s p)^[e] v := by
  have hiter (n : ℕ) (w : P.Φ s) :
      P.placeRow s ((P.frobStep s p)^[n] w) = frobPlace k n (P.placeRow s w) ∧
      (P.placeCoord s ((P.frobStep s p)^[n] w) : ZMod (P.q₁ s)) =
        (-(p : ZMod (P.q₁ s))) ^ n * (P.placeCoord s w : ZMod (P.q₁ s)) := by
    induction n with
    | zero => simp [frobPlace_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', frobStep, P.placeRow_partner s hcop 1,
        P.placeCoord_partner s hcop 1, ih.1, ih.2, ← frobPlace_add, add_comm 1 n, pow_one,
        pow_succ', mul_assoc]
      exact ⟨rfl, rfl⟩
  apply P.placeRow_placeCoord_injective s
  refine Prod.ext ?_ ?_
  · change P.placeRow s (P.partner s p e v) = P.placeRow s ((P.frobStep s p)^[e] v)
    rw [P.placeRow_partner s hcop e v, (hiter e v).1]
  · change P.placeCoord s (P.partner s p e v) = P.placeCoord s ((P.frobStep s p)^[e] v)
    apply Units.ext
    rw [P.placeCoord_partner s hcop e v, (hiter e v).2, he.neg_pow]

end Partner

end New.Parameters

end Parameters

end
