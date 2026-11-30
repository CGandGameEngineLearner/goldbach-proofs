import New.Derivatives.Vacuum.IntegralVacuum
import New.Derivatives.Vacuum.RelativeThetaUpper

/-!
# Primitive integral vacuum along the cyclotomic tower from a host theta section

Generalises the `k = ℚ` CM-curve vacuum construction (`New.Parameters.hasIntegralVacuum_rat`) to
**every** totally real number field `k` using the relative tight-frame machinery
(`New.Parameters.IsRelativeTightFrame`, `TightFrames.lean`) and the bottom host theta section
`ERH.HostSection P b₀` (`RelativeThetaUpper.lean`), requiring **no** Faltings height, **no**
Bost–Moret-Bailly key formula, **no** averaged Colmez theorem, and **no** stage-uniformity
hypothesis on the host:

* `ERH.HostSection.reading S y`: the reading at `0` of the translate of `S.Θ` by `y : P.F`.
* `New.Parameters.exists_frameVector_of_relativeTightFrame`: for any `S : ERH.HostSection P b₀`
  (`b₀ ≠ 0`) and any integral relative tight frame `w : I → P.E s` of length `b * b` (`b ≠ 0`),
  produces `F ∈ V.finitePart` with `entireTheta F = frameProduct S w b`, `V.θ F = 1`, and
  period lattice `(b * |d_k| * b₀) • idealLattice (P.E s) n`.
* `New.Parameters.exists_frameVector_apply_eq_prod_reading`: every finite value `F (finVec x)` is
  an exact product of `#I` host readings `S.reading (y_i)`.
* `New.Parameters.exists_integral_vacuum_house_of_hostSection`: from ONE `S : ERH.HostSection P b₀`
  with `p`-integral host readings and a single conjugate cap `M` (independent of stage `s`),
  produces a uniform `C₀ : ℕ` and at every stage `s` a nonzero `p`-integral rank-one vacuum scalar
  `c` with `‖σ (c * vacElem (finVec x))‖ ≤ rexp (C₀ * P.q₁ s ^ 2)`.
* `New.Parameters.exists_finset_integral_vacuum_of_hostSection_and_relativeTightFrame`: produces a
  finite set of globally `p`-integral rank-one vacuum scalars attaining `p`-adic unit norm `1` at
  every prime `p` coprime to `b * |d_k| * b₀`.
* `New.Parameters.hasIntegralVacuum_of_hostSection_and_badPrimes`: combines the uniform house bound,
  the away-from-`q₁ * |d_k| * b₀` unit-content finset, and `exists_primitive_vacuumScale_of_finset`
  to discharge **full primitive `P.HasIntegralVacuum`** for every totally real `k`, needing only
  primitivity at the finitely many primes dividing `P.q₁ s * |d_k| * b₀`.
-/

open NumberField Complex Real

noncomputable section

namespace New.Parameters

open Finset Space WeilData ThetaTori Fintype
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- The reading at `0` of the translate of the host theta section `S : ERH.HostSection P b₀`
by the point `y : P.F`. -/
def _root_.ERH.HostSection.reading {b₀ : ℕ} (S : ERH.HostSection P b₀) (y : P.F) : ℂ :=
  (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0

/-- For any `S : ERH.HostSection P b₀` (`b₀ ≠ 0`) and any integral relative tight frame `w : I → P.E s`
of length `b * b` (`b ≠ 0`), there is a vector `F ∈ V.finitePart` whose theta function is
`frameProduct S w b`, with `V.θ F = 1` and period lattice `(b * |d_k| * b₀) • idealLattice`. -/
theorem exists_frameVector_of_relativeTightFrame {s b₀ b : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0) (hb : b ≠ 0) {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]
    {w : I → P.E s} (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ))
    (hw_int : ∀ j : I, finiteImage id (w j) ∈ Ô (P.E s))
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd] :
    ∃ F ∈ V.finitePart, entireTheta F = frameProduct S w b ∧
      IsThetaFunction
        (star (((b * (NumberField.discr k).natAbs * b₀ : ℕ) : P.E s)) • idealLattice (P.E s) n)
        (entireTheta F) ∧ V.θ F = 1 := by
  have hθ := isThetaFunction_frameProduct (n := n) S hb hw hw_int
  have hN : b * (NumberField.discr k).natAbs * b₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k))) hb₀
  obtain ⟨F, hF, hΘ⟩ : ∃ F ∈ V.finitePart, entireTheta F = frameProduct S w b := by
    generalize b * (NumberField.discr k).natAbs * b₀ = N at hθ hN
    exact V.exists_entireTheta_eq_of_isThetaFunction (δ := (N : P.E s)) (N := N * N)
      (by simp) (mul_ne_zero hN hN) (by simp) hθ
  refine ⟨F, hF, hΘ, hΘ ▸ hθ, ?_⟩
  rw [← entireTheta_zero, hΘ]
  simp [frameProduct, S.apply_zero]

/-- The theta function of a rational translate of a general relative-tight-frame vector is the
product of the host translates by the relative traces. -/
theorem entireTheta_translate_frameVector_of_relativeTightFrame {s b₀ b : ℕ}
    (S : ERH.HostSection P b₀) (hb : b ≠ 0) {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]
    {w : I → P.E s} (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ))
    {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd] {F : 𝒮 V}
    (hF : entireTheta F = frameProduct S w b) (γ : n → P.E s)
    (z : InfinitePlace (P.E s) × n → ℂ) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) F) z =
      ∏ i : I × n,
        (fockForm (InfinitePlace k)).thetaShift
          (P.hostImage (-(P.relTraceMap s (w i.1) (γ i.2)) / (b : P.F))) S.Θ
          (frameMap w b i z) := by
  rw [entireTheta_translate_finiteImage γ V (B := fockForm _) (fun l z ↦ fockForm_apply l z), hF,
    thetaShift_frameProduct S hb hw]
  simp only [Finset.prod_apply, Function.comp_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [map_neg, frameMap_realImage, ← hostImage_neg, neg_div]

/-- Every finite value `F (finVec x)` of a rank-one relative-tight-frame vector is an exact
product of `#I` readings `S.reading (y_i)` of the host theta section `S`. -/
theorem exists_frameVector_apply_eq_prod_reading {s b₀ b : ℕ} (S : ERH.HostSection P b₀)
    (hb : b ≠ 0) {I : Type} [Fintype I] {w : I → P.E s}
    (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ))
    {F : 𝒮 (stdSpace (P.E s) Unit)} (hF_mem : F ∈ (stdSpace (P.E s) Unit).finitePart)
    (hF : entireTheta F = frameProduct S w b) (x : Unit → 𝔸f (P.E s)) :
    ∃ γ : Unit → P.E s,
      F (finVec x) = ∏ i : I, S.reading (P.relTraceMap s (w i) (γ ()) / (b : P.F)) := by
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ (entireTheta F) 0 = F (finVec x) :=
    (V.range_apply_finVec_eq_range_ratShift_entireTheta hF_mem).le ⟨x, rfl⟩
  have h_theta : F (finVec x) = entireTheta (V.ϱ (finVec (finiteImage (-γ))) F) 0 := by
    rw [V.entireTheta_rho, neg_neg, hγ]
  refine ⟨γ, ?_⟩
  rw [h_theta, entireTheta_translate_frameVector_of_relativeTightFrame S hb hw hF (-γ) 0]
  have hprod : (∏ i : I × Unit,
      (fockForm (InfinitePlace k)).thetaShift
        (P.hostImage (-(P.relTraceMap s (w i.1) ((-γ) i.2)) / (b : P.F))) S.Θ
        (frameMap w b i 0)) =
      ∏ i : I, S.reading (P.relTraceMap s (w i) (γ ()) / (b : P.F)) := by
    rw [Fintype.prod_prod_type_right, Fintype.prod_unique]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [map_zero, Pi.neg_apply, relTraceMap, mul_neg, map_neg, neg_neg,
      ERH.HostSection.reading]
  exact hprod

/-- **Uniform house bound along the entire cyclotomic tower from ONE host theta section with
arbitrary global clearing scalar `lam ≠ 0`** (`erh-30` `#1867`, unconditional for every totally
real field `k`, zero Faltings height, zero Bost key formula, zero averaged Colmez): multiplying
`S.reading y` by any fixed nonzero `lam : ℂ` clears any denominator coming from the origin
normalization `S.Θ 0 = 1` in dimension `> 1`, while still giving a uniform `C₀ : ℕ` across all
stages `s`. -/
theorem exists_integral_vacuum_house_of_scaled_hostSection {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0) {lam : ℂ} (hlam : lam ≠ 0)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (lam * S.reading y)‖ ≤ 1)
    {M : ℝ} (h_arch : ∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (lam * S.reading y)‖ ≤ M) :
    ∃ C₀ : ℕ, ∀ s : ℕ, ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (C₀ * P.q₁ s ^ 2) := by
  let L : ℕ := (NumberField.discr k).natAbs * b₀
  have hL : 0 < L := Nat.mul_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)) (Nat.pos_of_ne_zero hb₀)
  let M' : ℝ := max M 1
  have hM'_ge : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hM'_ge
  let C_F : ℝ := Real.log M'
  refine ⟨⌈C_F⌉₊ + 2 * L * Module.finrank ℚ k, fun s ↦ ?_⟩
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  obtain ⟨F, hF_mem, hF_eq, hF_per, hF_val⟩ :=
    exists_frameVector (P := P) (s := s) S hb₀ V
  let F_lam : 𝒮 V := (lam ^ (P.q₁ s * P.q₁ s)) • F
  have hF_ne : F ≠ 0 := fun h0 ↦ by simp [h0] at hF_val
  have hFlam_ne : F_lam ≠ 0 := smul_ne_zero (pow_ne_zero _ hlam) hF_ne
  have hFlam_apply (x : Unit → 𝔸f (P.E s)) :
      ∃ γ : Unit → P.E s,
        F_lam (finVec x) =
          ∏ i : Fin (P.q₁ s) × Fin (P.q₁ s),
            (lam * S.reading (P.relTraceMap s (P.zetaFrame s i) (γ ()) / (P.q₁ s : P.F))) := by
    obtain ⟨γ, hγ⟩ := exists_frameVector_apply_eq_prod_reading S (NeZero.ne (P.q₁ s))
      (isRelativeTightFrame_zetaFrame (P := P) (s := s)) hF_mem hF_eq x
    refine ⟨γ, ?_⟩
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_prod, Fintype.card_fin]
    dsimp only [F_lam]
    rw [V.smul_apply, hγ]
  have hF_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (F_lam (finVec x))‖ ≤ 1 := by
    intro p _ _ x
    obtain ⟨γ, hγ⟩ := hFlam_apply x
    rw [hγ, map_prod, norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ h_int p _
  have hF_arch : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (F_lam (finVec x))‖ ≤ rexp (C_F * (P.q₁ s : ℝ) ^ 2) := by
    intro σ x
    obtain ⟨γ, hγ⟩ := hFlam_apply x
    rw [hγ, map_prod, norm_prod]
    calc ∏ i : Fin (P.q₁ s) × Fin (P.q₁ s),
            ‖σ (lam * S.reading (P.relTraceMap s (P.zetaFrame s i) (γ ()) / (P.q₁ s : P.F)))‖
        ≤ ∏ _i : Fin (P.q₁ s) × Fin (P.q₁ s), M' := by
          gcongr
          exact (h_arch σ _).trans (le_max_left M 1)
      _ = M' ^ (P.q₁ s * P.q₁ s) := by simp [Finset.prod_const, card_prod]
      _ = rexp (C_F * (P.q₁ s : ℝ) ^ 2) := by
          rw [← Real.exp_log hM'_pos, ← Real.exp_nat_mul]
          congr 1
          push_cast [C_F]
          ring
  have hLq_ne : L * P.q₁ s ≠ 0 := mul_ne_zero hL.ne' (NeZero.ne (P.q₁ s))
  have hFlam_per : IsThetaFunction (star ((L * P.q₁ s : ℕ) : P.E s) • idealLattice (P.E s) Unit)
      (entireTheta F_lam) := by
    have hmul : P.q₁ s * (NumberField.discr k).natAbs * b₀ = L * P.q₁ s := by
      dsimp only [L]; ring
    have hF_per' : IsThetaFunction (star ((L * P.q₁ s : ℕ) : P.E s) • idealLattice (P.E s) Unit)
        (entireTheta F) := by rwa [← hmul]
    have h_eth : entireTheta F_lam = (lam ^ (P.q₁ s * P.q₁ s)) • entireTheta F := by
      ext z; simp [F_lam, entireTheta, mul_div_assoc]
    rw [h_eth]
    exact ⟨hF_per'.1.const_smul _, fun v hv ↦ by
      rw [map_smul, hF_per'.2 v hv]⟩
  obtain ⟨c, hc_ne, hc_int, hc_arch⟩ :=
    exists_smul_vacElem_integral_and_bounded
      (δ := ((L * P.q₁ s : ℕ) : P.E s)) (N := (L * P.q₁ s) ^ 2)
      (by rw [map_natCast]; exact natCast_mem (Ô (P.E s)) _) (pow_ne_zero 2 hLq_ne) (by simp [sq])
      hFlam_ne hFlam_per hF_int hF_arch
  refine ⟨c, hc_ne, hc_int, fun σ x ↦ ?_⟩
  have h_ceil : C_F * (P.q₁ s : ℝ) ^ 2 ≤ (⌈C_F⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil C_F) (sq_nonneg _)
  calc ‖σ (c * V.vacElem (finVec x))‖
      ≤ ((((L * P.q₁ s) ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) *
          rexp (C_F * P.q₁ s ^ 2) := hc_arch σ x
    _ ≤ rexp (L * P.q₁ s) ^ (2 * Module.finrank ℚ k * P.q₁ s) *
          rexp ((⌈C_F⌉₊ : ℝ) * P.q₁ s ^ 2) := by
        grw [sq_mul_q₁_pow_card_infinitePlace_le P s L hL, h_ceil]
    _ = rexp (((⌈C_F⌉₊ + 2 * L * Module.finrank ℚ k : ℕ) : ℝ) * P.q₁ s ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring

/-- **Uniform house bound along the entire cyclotomic tower from ONE host theta section**
(specialisation of `exists_integral_vacuum_house_of_scaled_hostSection` at `lam = 1`). -/
theorem exists_integral_vacuum_house_of_hostSection {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (S.reading y)‖ ≤ 1)
    {M : ℝ} (h_arch : ∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (S.reading y)‖ ≤ M) :
    ∃ C₀ : ℕ, ∀ s : ℕ, ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (C₀ * P.q₁ s ^ 2) :=
  exists_integral_vacuum_house_of_scaled_hostSection S hb₀ one_ne_zero
    (fun p _ _ y ↦ by simpa using h_int p y) (fun σ y ↦ by simpa using h_arch σ y)

/-- **Away-from-`(b * |d_k| * b₀)` unit-content vacuum finset for every totally real `k`:**
from any `S : ERH.HostSection P b₀` (`b₀ ≠ 0`) with `p`-integral host readings and any integral
relative tight frame `w : I → P.E s` of length `b * b` (`b ≠ 0`), Fourier extraction yields a
finite set `T` of globally `p`-integral rank-one vacuum scalars such that for every prime `p`
coprime to `b * |d_k| * b₀` and every `[PadicPlace p]`, some `a ∈ T` attains `p`-adic norm `1`. -/
theorem exists_finset_integral_vacuum_of_hostSection_and_relativeTightFrame
    {s b₀ b : ℕ} (S : ERH.HostSection P b₀) (hb₀ : b₀ ≠ 0) (hb : b ≠ 0)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (S.reading y)‖ ≤ 1)
    {I : Type} [Fintype I] {w : I → P.E s}
    (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ))
    (hw_int : ∀ j : I, finiteImage id (w j) ∈ Ô (P.E s)) :
    ∃ T : Finset ℂ,
      (∀ a ∈ T, ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        p.Coprime (b * (NumberField.discr k).natAbs * b₀) →
        ∃ a ∈ T, ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1 := by
  classical
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  obtain ⟨F, hF_mem, hF_eq, hF_per, hF_val⟩ :=
    exists_frameVector_of_relativeTightFrame S hb₀ hb hw hw_int V
  have hF_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (F (finVec x))‖ ≤ 1 := by
    intro p _ _ x
    obtain ⟨γ, hγ⟩ := exists_frameVector_apply_eq_prod_reading S hb hw hF_mem hF_eq x
    rw [hγ, map_prod, norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ h_int p _
  let L : ℕ := b * (NumberField.discr k).natAbs * b₀
  have hL_ne : L ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k))) hb₀
  have hLL_ne : L * L ≠ 0 := mul_self_ne_zero.2 hL_ne
  obtain ⟨Y, Γ, _, _, pt, period, coeff, -, -, -, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients (δ := (L : P.E s)) (by simp) hLL_ne (by simp)
      (by simpa [L] using hF_per)
  refine ⟨Finset.univ.image coeff, ?_, ?_⟩
  · intro a ha p _ _ x
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact V.norm_mul_vacElem_le_one_of_eq_sum (hF_int p) (h_average i) x
  · intro p _ _ hcop
    set M_pow : ℕ := (L * L) ^ card (NumberField.InfinitePlace (P.E s) × Unit)
    have hM_cop : p.Coprime M_pow := (hcop.mul_right hcop).pow_right _
    have h_values : ∑ i : Y, coeff i * V.vacElem (finVec (finiteImage (pt i))) = (M_pow : ℂ) := by
      simpa only [map_sum, map_smul, theta_rho, hF_val, smul_eq_mul, mul_one, M_pow,
        Nat.cast_pow] using congrArg V.θ h_inversion
    have h_sum_norm : ‖ιₚ (∑ i : Y, coeff i * V.vacElem (finVec (finiteImage (pt i))))‖ = 1 := by
      rw [h_values, map_natCast]
      exact hM_cop.norm_natCast_eq_one ℂ_[p]
    have hY_ne : (Finset.univ : Finset Y).Nonempty := by
      by_contra h_em
      rw [Finset.not_nonempty_iff_eq_empty] at h_em
      rw [h_em, Finset.sum_empty, map_zero, norm_zero] at h_sum_norm
      exact zero_ne_one h_sum_norm
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset Y)
      (fun i ↦ ‖ιₚ (coeff i * V.vacElem (finVec (finiteImage (pt i))))‖) hY_ne
    have h_le_max : 1 ≤ ‖ιₚ (coeff i₀ * V.vacElem (finVec (finiteImage (pt i₀))))‖ := by
      rw [← h_sum_norm, map_sum]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hi₀_max
    have h_max_le : ‖ιₚ (coeff i₀ * V.vacElem (finVec (finiteImage (pt i₀))))‖ ≤ 1 :=
      V.norm_mul_vacElem_le_one_of_eq_sum (hF_int p) (h_average i₀) _
    exact ⟨coeff i₀, Finset.mem_image.2 ⟨i₀, Finset.mem_univ _, rfl⟩,
      finiteImage (pt i₀), le_antisymm h_max_le h_le_max⟩

/-- **Full primitive `P.HasIntegralVacuum` for every totally real `k` from a host theta section +
primitivity at the finitely many primes `p ∣ P.q₁ s * |d_k| * b₀`:**
requires **no** Faltings height, **no** Bost–Moret-Bailly key formula, and **no** averaged Colmez
theorem. At every stage `s`, the `zetaFrame` product supplies both the uniform `exp (C₀ * q₁^2)`
conjugate bound and unit content at all primes `p ∤ P.q₁ s * |d_k| * b₀`, while
`exists_primitive_vacuumScale_of_finset` principalizes and balances the union with a finite
unit-content family `T_p` for each of the finitely many bad primes (e.g. a singleton `{a_p}` from
a local integral section or the Fourier finset of a `p`-coprime relative tight frame). -/
theorem hasIntegralVacuum_of_hostSection_and_badPrimes {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (S.reading y)‖ ≤ 1)
    {M : ℝ} (h_arch : ∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (S.reading y)‖ ≤ M)
    (h_bad : ∀ (s p : ℕ) [Fact p.Prime],
      p ∣ P.q₁ s * (NumberField.discr k).natAbs * b₀ →
      ∃ T_p : Finset ℂ,
        (∀ a ∈ T_p, ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (x : Unit → 𝔸f (P.E s)),
          ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
        ∀ [PadicPlace p], ∃ a ∈ T_p, ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) :
    P.HasIntegralVacuum := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_integral_vacuum_house_of_hostSection S hb₀ h_int h_arch
  refine ⟨C₀ + 1, fun s ↦ ?_⟩
  obtain ⟨c₀, hc₀_ne, hc₀_int, hc₀_arch⟩ := hC₀ s
  obtain ⟨T_main, hT_int, hT_unit⟩ :=
    exists_finset_integral_vacuum_of_hostSection_and_relativeTightFrame S hb₀ (NeZero.ne (P.q₁ s))
      h_int (isRelativeTightFrame_zetaFrame (P := P) (s := s))
      (finiteImage_zetaFrame_mem (P := P) (s := s))
  let badN : ℕ := P.q₁ s * (NumberField.discr k).natAbs * b₀
  have hbadN_ne : badN ≠ 0 :=
    mul_ne_zero (mul_ne_zero (NeZero.ne (P.q₁ s)) (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k))) hb₀
  let badPrimes : Finset ℕ := badN.primeFactors
  let T_bad (p : ℕ) : Finset ℂ :=
    if h : p ∈ badPrimes then
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
      (h_bad s p (Nat.dvd_of_mem_primeFactors h)).choose
    else ∅
  let T_all : Finset ℂ := T_main ∪ badPrimes.biUnion T_bad
  refine exists_primitive_vacuumScale_of_finset hc₀_ne hc₀_int hc₀_arch T_all ?_ ?_
  · intro a ha q _ _ x
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact hT_int a h1 q x
    · obtain ⟨p, hp_mem, ha_p⟩ := Finset.mem_biUnion.1 h2
      dsimp only [T_bad] at ha_p
      rw [dite_eq_left hp_mem] at ha_p
      let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp_mem⟩
      exact (h_bad s p (Nat.dvd_of_mem_primeFactors hp_mem)).choose_spec.1 a ha_p q x
  · intro p hp _
    by_cases hdvd : p ∣ badN
    · have hp_mem : p ∈ badPrimes := Nat.mem_primeFactors.2 ⟨hp.out, hdvd, hbadN_ne⟩
      obtain ⟨a, ha_p, x, hx⟩ :=
        (h_bad s p hdvd).choose_spec.2
      have ha_all : a ∈ T_all := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp_mem, ?_⟩)
        dsimp only [T_bad]
        rw [dite_eq_left hp_mem]
        exact ha_p
      exact ⟨a, ha_all, x, hx⟩
    · have hcop : p.Coprime badN := hp.out.coprime_iff_not_dvd.2 hdvd
      obtain ⟨a, ha_main, x, hx⟩ := hT_unit p hcop
      exact ⟨a, Finset.mem_union_left _ ha_main, x, hx⟩

/-- **Specialisation for a single host section with `|d_k| * b₀ = 1` and a coprime relative tight
frame pair:** discharges **full primitive `P.HasIntegralVacuum`** with ZERO bad-prime hypothesis
(in particular reproducing `P.HasIntegralVacuum` at `k = ℚ` from `P.ratHostSection`). -/
theorem hasIntegralVacuum_of_hostSection_and_coprime_frames {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hdk_b0 : (NumberField.discr k).natAbs * b₀ = 1)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (S.reading y)‖ ≤ 1)
    {M : ℝ} (h_arch : ∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (S.reading y)‖ ≤ M)
    (h_cop_frame : ∀ s : ℕ, ∃ (b : ℕ) (I : Type) (_ : Fintype I) (w : I → P.E s),
      b ≠ 0 ∧ b.Coprime (P.q₁ s) ∧
      P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ) ∧
      ∀ j : I, finiteImage id (w j) ∈ Ô (P.E s)) :
    P.HasIntegralVacuum := by
  have hb₀ : b₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdk_b0
    omega
  refine hasIntegralVacuum_of_hostSection_and_badPrimes S hb₀ h_int h_arch fun s p hp hdvd ↦ ?_
  have hdvd_q1 : p ∣ P.q₁ s := by
    simpa only [mul_assoc, hdk_b0, mul_one] using hdvd
  obtain ⟨b, I, _, w, hb, hcop_b, hw, hw_int⟩ := h_cop_frame s
  obtain ⟨T_b, hT_int, hT_unit⟩ :=
    exists_finset_integral_vacuum_of_hostSection_and_relativeTightFrame S hb₀ hb h_int hw hw_int
  have hp_not_dvd_b : ¬ p ∣ b := fun hb_dvd ↦
    hp.out.not_dvd_one (hcop_b.gcd_eq_one ▸ Nat.dvd_gcd hb_dvd hdvd_q1)
  have hp_cop : p.Coprime (b * (NumberField.discr k).natAbs * b₀) := by
    rw [mul_assoc, hdk_b0, mul_one]
    exact hp.out.coprime_iff_not_dvd.2 hp_not_dvd_b
  exact ⟨T_b, hT_int, hT_unit p hp_cop⟩

/-- **Full primitive `P.HasIntegralVacuum` for every totally real `k` from ONE host theta section
`S : ERH.HostSection P b₀` (`h_int`, `h_arch`) + one locally primitive scalar `a_s` per stage `s`**
(NO Faltings height, NO Bost key formula, NO `YuanZhangAveraged`, NO archimedean bound on `a_s`):
`S` supplies both the uniform `exp (C₀ * q₁^2)` house bound and unit content away from
`P.q₁ s * |d_k| * b₀`, while `a_s` supplies unit content at the finitely many bad primes. -/
theorem hasIntegralVacuum_of_hostSection_and_localPrimitive {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (S.reading y)‖ ≤ 1)
    {M : ℝ} (h_arch : ∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (S.reading y)‖ ≤ M)
    (h_loc : ∀ s : ℕ, ∃ a : ℂ,
      (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        p ∣ P.q₁ s * (NumberField.discr k).natAbs * b₀ →
        ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) :
    P.HasIntegralVacuum := by
  refine hasIntegralVacuum_of_hostSection_and_badPrimes S hb₀ h_int h_arch fun s p _ hdvd ↦ ?_
  obtain ⟨a, ha_int, ha_unit⟩ := h_loc s
  refine ⟨{a}, fun b hb q _ _ x ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.1 hb]
    exact ha_int q x
  · intro _
    obtain ⟨x, hx⟩ := ha_unit p hdvd
    exact ⟨a, Finset.mem_singleton_self a, x, hx⟩

/-- **Direct elimination of `ERH.VacuumMeanBound`, Bost's key formula, and `YuanZhangAveraged`
from the vacuum input of `ERH.main_of_thetaModel` (with arbitrary global clearing scalar `lam ≠ 0`,
`erh-30` `#1867`):**
given ANY primitive `ERH.ThetaModel` family `TM` (`h_prim`) and ONE host theta section
`S : ERH.HostSection P b₀` (`b₀ ≠ 0`) with a nonzero clearing scalar `lam : ℂ` such that
`lam * S.reading y` is `p`-integral at every prime and uniformly conjugate-bounded on `P.F` alone,
discharges **full primitive `P.HasIntegralVacuum`** for every totally real `k`. -/
theorem hasIntegralVacuum_of_thetaModel_and_scaled_hostSection {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0) {lam : ℂ} (hlam : lam ≠ 0)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (lam * S.reading y)‖ ≤ 1)
    {M : ℝ} (h_arch : ∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (lam * S.reading y)‖ ≤ M)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (TM s).F_vac 0)‖ = 1) :
    P.HasIntegralVacuum := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_integral_vacuum_house_of_scaled_hostSection S hb₀ hlam h_int h_arch
  refine ⟨C₀ + 1, fun s ↦ ?_⟩
  obtain ⟨c₀, hc₀_ne, hc₀_int, hc₀_arch⟩ := hC₀ s
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have h_mem : (TM s).a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem (TM s).a V₁.vacElem_mem_finitePart
  have h_eth : entireTheta ((TM s).a • V₁.vacElem) = (TM s).F_vac := by
    ext z; simp [V₁, entireTheta, ERH.ThetaModel.F_vac, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ ((TM s).a • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ (TM s).F_vac 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  refine exists_primitive_vacuumScale_of_finset hc₀_ne hc₀_int hc₀_arch {(TM s).a} ?_ ?_
  · intro a ha p _ _ x
    rw [Finset.mem_singleton.1 ha]
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s,
        ratShift γ (TM s).F_vac 0 = ((TM s).a • V₁.vacElem) (finVec x) :=
      h_range.subset ⟨x, rfl⟩
    rw [← V₁.smul_apply, ← hγ]
    exact (TM s).torsion_readings p γ
  · intro p _ _
    obtain ⟨γ, hγ⟩ := h_prim s p
    obtain ⟨x, hx⟩ : ∃ x : Unit → 𝔸f (P.E s),
        ((TM s).a • V₁.vacElem) (finVec x) = ratShift γ (TM s).F_vac 0 :=
      h_range.symm.subset ⟨γ, rfl⟩
    exact ⟨(TM s).a, Finset.mem_singleton_self _, x, by rw [← V₁.smul_apply, hx]; exact hγ⟩

/-- Specialisation of `hasIntegralVacuum_of_thetaModel_and_scaled_hostSection` at `lam = 1`. -/
theorem hasIntegralVacuum_of_thetaModel_and_hostSection {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (S.reading y)‖ ≤ 1)
    {M : ℝ} (h_arch : ∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (S.reading y)‖ ≤ M)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (TM s).F_vac 0)‖ = 1) :
    P.HasIntegralVacuum :=
  hasIntegralVacuum_of_thetaModel_and_scaled_hostSection S hb₀ one_ne_zero
    (fun p _ _ y ↦ by simpa using h_int p y) (fun σ y ↦ by simpa using h_arch σ y) TM h_prim

end New.Parameters

end
