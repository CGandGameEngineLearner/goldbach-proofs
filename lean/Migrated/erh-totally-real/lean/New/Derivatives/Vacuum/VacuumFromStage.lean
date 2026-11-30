import New.Derivatives.Vacuum.CubicalHeightDivisor
import New.Derivatives.Vacuum.HostSectionOfStage

/-!
# The integral vacuum of every stage from bounded conjugates at one stage

`New.Parameters.HasIntegralVacuum P` asks, at every stage `s` of the tower, for a primitive integral
multiple of the rank-one vacuum of `P.E s` all of whose conjugate readings are at most
`exp (C q₁²)`. For `k = ℚ` it is `hasIntegralVacuum_rat`, through the elliptic curve with complex
multiplication by `P.F`. Here it is proved for every totally real `k` from a family of theta models
with primitive readings and ONE archimedean hypothesis at ONE stage `s₀`: the conjugates of the
readings of the vacuum of `P.E s₀` are bounded
(`New.Parameters.hasIntegralVacuum_of_stage_bound`).

The proof is that of `k = ℚ` with the curve replaced by the host section of the stage `s₀`
(`ERH.HostSection.ofStage`):

* `fourSquareFrame`: for `q₁ = u₀² + u₁² + u₂² + u₃²` the vectors `u_a ζ ^ j` are a relative tight
  frame of length `q₁²` with `4 q₁` vectors (`isRelativeTightFrame_fourSquareFrame`);
* `exists_frameVector_of_frame`, `entireTheta_translate_of_frame`: the vector of a frame and its
  rational translates, for any relative tight frame (the forms of `exists_frameVector` and
  `entireTheta_translate_frameVector` for a general frame);
* `exists_integral_bounded_vacuum_of_hostSection`: a host section whose torsion values, times a
  scalar `ρ`, are integral with conjugates at most `B₀` gives at every stage a multiple of the
  vacuum with integral readings and conjugates at most `((D b₀ q₁)²) ^ g_s * B₀ ^ (4 q₁)`;
* `exists_hostSection_of_thetaModel`: the host section of a theta model of the stage `s₀`; its
  torsion values times `ρ` are `r`-th powers of readings, up to roots of unity.
-/

open NumberField ComplexConjugate

noncomputable section

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

section FourSquareFrame

open Complex Finset Space WeilData ThetaTori Fintype
open scoped Pointwise

variable {P : Parameters k} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {b₀ : ℕ}

/-- The frame of the vectors `u a * ζ ^ j`, `a < 4`, `j < q₁`. -/
def fourSquareFrame (P : Parameters k) (s : ℕ) (u : Fin 4 → ℕ) (i : Fin 4 × Fin (P.q₁ s)) : P.E s :=
  (u i.1 : P.E s) * P.ζ s ^ i.2.val

omit [Fintype n] [DecidableEq n] in
/-- If `q₁ = ∑ u a ^ 2`, the vectors `u a * ζ ^ j` are a relative tight frame of length `q₁²`. -/
lemma isRelativeTightFrame_fourSquareFrame {u : Fin 4 → ℕ} (hu : ∑ a, u a ^ 2 = P.q₁ s) :
    P.IsRelativeTightFrame s (P.fourSquareFrame s u) (fun _ ↦ 1)
      ((P.q₁ s * P.q₁ s : ℕ) : ℤ) := by
  intro σ τ h_row
  have h1 := row_orthogonality_pow (isPrimitiveRoot_zeta (P := P) (s := s)) h_row
  have h2 (a : Fin 4) : ∑ j : Fin (P.q₁ s), ((1 : ℤ) : ℂ) * Φ σ (P.fourSquareFrame s u (a, j)) *
      conj (Φ τ (P.fourSquareFrame s u (a, j))) =
      (u a : ℂ) ^ 2 * (if σ = τ then (P.q₁ s : ℂ) else 0) := by
    rw [← h1, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [fourSquareFrame, Int.cast_one, one_mul, map_mul, map_natCast]
    ring
  rw [Fintype.sum_prod_type]
  simp only [h2]
  rw [← sum_mul]
  have h3 : (∑ a : Fin 4, (u a : ℂ) ^ 2) = (P.q₁ s : ℂ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) hu
  rw [h3]
  split_ifs <;> simp

omit [Fintype n] [DecidableEq n] in
lemma finiteImage_fourSquareFrame_mem (u : Fin 4 → ℕ) (i : Fin 4 × Fin (P.q₁ s)) :
    finiteImage id (P.fourSquareFrame s u i) ∈ Ô (P.E s) := by
  have h_nat : IsIntegral ℤ ((u i.1 : ℕ) : P.E s) := by
    have h := isIntegral_algebraMap (R := ℤ) (A := P.E s) (x := (u i.1 : ℤ))
    simpa using h
  have h_int : IsIntegral ℤ ((u i.1 : P.E s) * P.ζ s ^ i.2.val) :=
    h_nat.mul (((isPrimitiveRoot_zeta (P := P) (s := s)).isIntegral (NeZero.pos _)).pow _)
  exact finiteImage_coe_mem (⟨_, h_int⟩ : 𝓞 (P.E s))

/-- The vector of a relative tight frame `w` of length `b²` in the lattice `𝔞₀`: a vector of the
finite part whose theta function is the product of copies of a theta function of the host along
`w`; it is a theta function for the lattice `b D b₀ 𝔞₀ⁿ`, `D = |disc k|`, with theta value `1`. -/
lemma exists_frameVector_of_frame (S : ERH.HostSection P b₀) (hb₀ : b₀ ≠ 0) {I : Type} [Fintype I]
    {w : I → P.E s} {b : ℕ} (hb : b ≠ 0)
    (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ))
    (hw_int : ∀ j : I, finiteImage id (w j) ∈ Ô (P.E s)) {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) [V.IsStd] :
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

/-- The theta function of a rational translate of the vector of a frame is the product of the
translates of the theta function of the host by the relative traces. -/
lemma entireTheta_translate_of_frame (S : ERH.HostSection P b₀) {I : Type} [Fintype I]
    {w : I → P.E s} {b : ℕ} (hb : b ≠ 0)
    (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ)) {ε : n → ℤˣ}
    {V : Space (P.E s) n ε} [V.IsStd] {F : 𝒮 V}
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

end FourSquareFrame

section Assembly

open Complex Finset Space WeilData ThetaTori Fintype stdLattice
open scoped Pointwise

variable {P : Parameters k}

/-- **A bounded integral multiple of the vacuum at every stage from a host section.** Let `S` be a
theta function of the host field for `b₀ 𝓞 P.F` and `ρ ≠ 0` a scalar such that the values at the
origin of the twisted translates of `S.Θ` by the points of `P.F`, times `ρ`, are integral at every
prime and have all their conjugates bounded by `B₀`. Then at every stage `s` a nonzero multiple of
the rank-one vacuum has integral readings, with conjugates at most
`((D b₀ q₁)²) ^ g_s * B₀ ^ (4 q₁)`, `D = |disc k|`. -/
theorem exists_integral_bounded_vacuum_of_hostSection {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (hb₀ : b₀ ≠ 0) (ρ : ℂ) (hρ : ρ ≠ 0) {B₀ : ℝ}
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F),
      ‖ιₚ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0)‖ ≤ 1)
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (y : P.F),
      ‖σ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0)‖ ≤ B₀) (s : ℕ) :
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          (((((NumberField.discr k).natAbs * b₀ * P.q₁ s) ^ 2) ^
            card (InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) * B₀ ^ (4 * P.q₁ s) := by
  classical
  obtain ⟨a₀, a₁, a₂, a₃, h4⟩ := Nat.sum_four_squares (P.q₁ s)
  let u : Fin 4 → ℕ := ![a₀, a₁, a₂, a₃]
  have hu : ∑ a, u a ^ 2 = P.q₁ s := by
    simp only [Fin.sum_univ_four, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact h4
  have hq : P.q₁ s ≠ 0 := NeZero.ne _
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  let w := P.fourSquareFrame s u
  have hw := isRelativeTightFrame_fourSquareFrame (P := P) (s := s) hu
  obtain ⟨F, hF_mem, hΘ, hF_theta, hF_one⟩ :=
    exists_frameVector_of_frame S hb₀ hq hw (finiteImage_fourSquareFrame_mem u) V
  set m : ℕ := card ((Fin 4 × Fin (P.q₁ s)) × Unit) with hm
  have hm_eq : m = 4 * P.q₁ s := by simp [hm]
  -- The values of `F` at finite points are products of torsion values of the host section.
  have h_val (x : Unit → 𝔸f (P.E s)) : ∃ y : (Fin 4 × Fin (P.q₁ s)) × Unit → P.F,
      (ρ ^ m • F) (finVec x) =
        ∏ i, ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage (y i)) S.Θ 0 := by
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ (entireTheta F) 0 = F (finVec x) :=
      (V.range_apply_finVec_eq_range_ratShift_entireTheta hF_mem).le ⟨x, rfl⟩
    have h_theta : F (finVec x) = V.θ (V.ϱ (finVec (finiteImage (-γ))) F) := by
      rw [← entireTheta_zero, V.entireTheta_rho, neg_neg, hγ]
    refine ⟨fun i ↦ -(P.relTraceMap s (w i.1) ((-γ) i.2)) / (P.q₁ s : P.F), ?_⟩
    rw [V.smul_apply, h_theta, ← entireTheta_zero, entireTheta_translate_of_frame S hq hw hΘ,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    simp only [map_zero]
    rfl
  have hF'_ne : ρ ^ m • F ≠ 0 := by
    intro h0
    have h1 : V.θ (ρ ^ m • F) = 0 := by rw [h0, map_zero]
    rw [map_smul, hF_one, smul_eq_mul, mul_one] at h1
    exact pow_ne_zero m hρ h1
  have hF'_theta : IsThetaFunction
      (star (((P.q₁ s * (NumberField.discr k).natAbs * b₀ : ℕ) : P.E s)) •
        idealLattice (P.E s) Unit) (entireTheta (ρ ^ m • F)) := by
    have h_eq : entireTheta (ρ ^ m • F) = ρ ^ m • entireTheta F := by
      rw [← entireThetaHom_apply, map_smul, entireThetaHom_apply]
    rw [h_eq]
    exact ⟨hF_theta.differentiable.const_smul _, fun γ hγ ↦ by
      rw [map_smul, hF_theta.signedShift_eq γ hγ]⟩
  have hF'_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)) :
      ‖ιₚ ((ρ ^ m • F) (finVec x))‖ ≤ 1 := by
    obtain ⟨y, hy⟩ := h_val x
    rw [hy, map_prod, norm_prod]
    calc ∏ i, ‖ιₚ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage (y i)) S.Θ 0)‖
        ≤ ∏ _i : (Fin 4 × Fin (P.q₁ s)) × Unit, (1 : ℝ) := by
          gcongr with i _
          exact h_int p (y i)
      _ = 1 := by simp
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (h_arch (RingEquiv.refl ℂ) 0)
  have hF'_arch (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)) :
      ‖σ ((ρ ^ m • F) (finVec x))‖ ≤ B₀ ^ (4 * P.q₁ s) := by
    obtain ⟨y, hy⟩ := h_val x
    rw [hy, map_prod, norm_prod, ← hm_eq, hm, ← Finset.card_univ, ← Finset.prod_const]
    gcongr with i _
    exact h_arch σ (y i)
  have hN_eq : P.q₁ s * (NumberField.discr k).natAbs * b₀ =
      (NumberField.discr k).natAbs * b₀ * P.q₁ s := by ring
  rw [hN_eq] at hF'_theta
  have hN : (NumberField.discr k).natAbs * b₀ * P.q₁ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)) hb₀) hq
  exact exists_smul_vacElem_integral_and_bounded
    (δ := (((NumberField.discr k).natAbs * b₀ * P.q₁ s : ℕ) : P.E s))
    (N := ((NumberField.discr k).natAbs * b₀ * P.q₁ s) ^ 2)
    (by rw [map_natCast]; exact natCast_mem (Ô (P.E s)) _) (pow_ne_zero 2 hN) (by simp [sq])
    hF'_ne hF'_theta hF'_int hF'_arch

/-- **The host section of a theta model of one stage.** Let `M` be a theta model of the stage `s₀`
all of whose conjugate readings are bounded by `M₀`. There are a theta function `S` of the host
field for `2 r 𝓞 P.F`, `r = [P.E s₀ : P.F]`, and a scalar `ρ ≠ 0` such that the torsion values of
`S`, times `ρ`, are integral at every prime and have all conjugates at most `M₀ ^ r`. -/
theorem exists_hostSection_of_thetaModel {s₀ : ℕ} (M : ERH.ThetaModel P s₀) {M₀ : ℝ}
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s₀), ‖σ (ratShift γ M.F_vac 0)‖ ≤ M₀) :
    ∃ (S : ERH.HostSection P (2 * Module.finrank P.F (P.E s₀))) (ρ : ℂ), ρ ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F),
        ‖ιₚ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0)‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (y : P.F),
        ‖σ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0)‖ ≤
          M₀ ^ Module.finrank P.F (P.E s₀) := by
  have hθ : IsThetaFunction (idealLattice (P.E s₀) Unit) M.F_vac :=
    (stdSpace (P.E s₀) Unit).isThetaFunction_iff.2 ⟨M.a, rfl⟩
  obtain ⟨t, ht, hρ⟩ := ERH.VacuumDescent.exists_twoTorsion_smul_vacElem_ne_zero
    (E := P.E s₀) (n := Unit) M.ha_ne
  change ratShift t M.F_vac 0 ≠ 0 at hρ
  set G : (InfinitePlace (P.E s₀) × Unit → ℂ) → ℂ := ratShift t M.F_vac with hG_def
  have hG : Differentiable ℂ G := differentiable_thetaShift _ _ hθ.differentiable
  have h_shift : ∀ x : 𝓞 P.F,
      signedShift (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (((2 : ℕ) : P.F) * (x : P.F))) G = G := by
    intro x
    have hγ₀ : (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (x : P.F)) ∈ idealLattice (P.E s₀) Unit := by
      rw [mem_idealLattice, mem_stdLattice]
      intro i
      have h_int : IsIntegral ℤ (algebraMap P.F (P.E s₀) (x : P.F)) :=
        x.isIntegral_coe.algebraMap
      exact finiteImage_coe_mem (⟨_, h_int⟩ : 𝓞 (P.E s₀))
    have h_eq : (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (((2 : ℕ) : P.F) * (x : P.F))) =
        (2 : P.E s₀) • fun _ : Unit ↦ algebraMap P.F (P.E s₀) (x : P.F) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Nat.cast_ofNat, map_ofNat]
    rw [h_eq]
    exact signedShift_two_smul_ratShift hθ ht hγ₀
  refine ⟨ERH.HostSection.ofStage G hG hρ 2 h_shift, G 0 ^ Module.finrank P.F (P.E s₀),
    pow_ne_zero _ hρ, ?_, ?_⟩
  all_goals
    have h_val (y : P.F) : ∃ (ζ : ℂ) (γ : Unit → P.E s₀), IsOfFinOrder ζ ∧
        G 0 ^ Module.finrank P.F (P.E s₀) *
          (fockForm (InfinitePlace k)).thetaShift (P.hostImage y)
            (ERH.HostSection.ofStage G hG hρ 2 h_shift).Θ 0 =
        (ζ * ratShift γ M.F_vac 0) ^ Module.finrank P.F (P.E s₀) := by
      set γ : Unit → P.E s₀ :=
        fun _ ↦ algebraMap P.F (P.E s₀) (y / (Module.finrank P.F (P.E s₀) : P.F))
      refine ⟨exp (Real.pi * I * ratRiemannForm γ t), γ + t, ?_, ?_⟩
      · rw [exp_ratRiemannForm]
        exact isOfFinOrder_ψf _
      · rw [ERH.HostSection.thetaShift_ofStage_zero, div_pow,
          mul_div_cancel₀ _ (pow_ne_zero _ hρ), hG_def, ratShift_ratShift]
        rfl
  · intro p _ _ y
    obtain ⟨ζ, γ, hζ, h⟩ := h_val y
    have h1 : ‖ιₚ ζ‖ = 1 := ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder hζ).norm_eq_one
    rw [h, map_pow, norm_pow, map_mul, norm_mul, h1, one_mul]
    exact pow_le_one₀ (norm_nonneg _) (M.torsion_readings p γ)
  · intro σ y
    obtain ⟨ζ, γ, hζ, h⟩ := h_val y
    have h1 : ‖σ ζ‖ = 1 := ((σ : ℂ →* ℂ).isOfFinOrder hζ).norm_eq_one
    rw [h, map_pow, norm_pow, map_mul, norm_mul, h1, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (h_arch σ γ) _

/-- **The integral vacuum of every stage from bounded conjugates at one stage.** Let `M` be a
family of theta models with primitive readings. If at one stage `s₀` all conjugates of all
rational readings of the vacuum are bounded by one number `M₀`, then `P.HasIntegralVacuum`. -/
theorem hasIntegralVacuum_of_stage_bound (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (s₀ : ℕ) {M₀ : ℝ}
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s₀), ‖σ (ratShift γ (M s₀).F_vac 0)‖ ≤ M₀) :
    P.HasIntegralVacuum := by
  classical
  obtain ⟨S, ρ, hρ, h_int, h_arch'⟩ := exists_hostSection_of_thetaModel (M s₀) h_arch
  have hb₀ : 2 * Module.finrank P.F (P.E s₀) ≠ 0 := mul_ne_zero two_ne_zero Module.finrank_pos.ne'
  set B₀ : ℝ := max (M₀ ^ Module.finrank P.F (P.E s₀)) 1 with hB₀_def
  have hB₀ : 1 ≤ B₀ := le_max_right _ _
  set L : ℕ := (NumberField.discr k).natAbs * (2 * Module.finrank P.F (P.E s₀)) with hL_def
  have hL : 0 < L :=
    Nat.pos_of_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)) hb₀)
  set C₀ : ℕ := ⌈4 * Real.log B₀⌉₊ + 2 * L * Module.finrank ℚ k with hC₀_def
  refine ⟨C₀ + 1, fun s ↦ ?_⟩
  obtain ⟨c₀, hc₀_ne, hc₀_int, hc₀_arch⟩ := exists_integral_bounded_vacuum_of_hostSection S hb₀ ρ hρ
    h_int (fun σ y ↦ (h_arch' σ y).trans (le_max_left _ _)) s
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have hq1 : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
  have hlog : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀
  have hc₀_arch' : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c₀ * V₁.vacElem (finVec x))‖ ≤ Real.exp (C₀ * P.q₁ s ^ 2) := by
    intro σ x
    have h_pow : B₀ ^ (4 * P.q₁ s) ≤ Real.exp ((⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
      have h1 : B₀ ^ (4 * P.q₁ s) = Real.exp (((4 * P.q₁ s : ℕ) : ℝ) * Real.log B₀) := by
        rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le one_pos hB₀)]
      rw [h1]
      refine Real.exp_le_exp.2 ?_
      have h2 : 4 * Real.log B₀ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (0 : ℝ) ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) := Nat.cast_nonneg _
      have hq2 : (P.q₁ s : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by nlinarith
      rw [Nat.cast_mul, Nat.cast_ofNat]
      calc 4 * (P.q₁ s : ℝ) * Real.log B₀ = 4 * Real.log B₀ * (P.q₁ s : ℝ) := by ring
        _ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one hq1)
        _ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq2 h3
    calc ‖σ (c₀ * V₁.vacElem (finVec x))‖
        ≤ ((((L * P.q₁ s) ^ 2) ^ card (InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) *
            B₀ ^ (4 * P.q₁ s) := hc₀_arch σ x
      _ ≤ Real.exp (L * P.q₁ s) ^ (2 * Module.finrank ℚ k * P.q₁ s) *
            Real.exp ((⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2) :=
          mul_le_mul (sq_mul_q₁_pow_card_infinitePlace_le P s L hL) h_pow
            (pow_nonneg (le_trans zero_le_one hB₀) _) (pow_nonneg (Real.exp_pos _).le _)
      _ = Real.exp (C₀ * P.q₁ s ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast [hC₀_def]
          ring
  have h_mem : (M s).a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem (M s).a V₁.vacElem_mem_finitePart
  have h_eth : entireTheta ((M s).a • V₁.vacElem) = (M s).F_vac := by
    ext z; simp [V₁, entireTheta, ERH.ThetaModel.F_vac, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ ((M s).a • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ (M s).F_vac 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  refine exists_primitive_vacuumScale_of_finset hc₀_ne hc₀_int hc₀_arch' {(M s).a} ?_ ?_
  · intro a ha p _ _ x
    rw [Finset.mem_singleton.1 ha]
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s,
        ratShift γ (M s).F_vac 0 = ((M s).a • V₁.vacElem) (finVec x) := h_range.subset ⟨x, rfl⟩
    rw [← V₁.smul_apply, ← hγ]
    exact (M s).torsion_readings p γ
  · intro p _ _
    obtain ⟨γ, hγ⟩ := h_prim s p
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Unit → 𝔸f (P.E s),
        ((M s).a • V₁.vacElem) (finVec x₀) = ratShift γ (M s).F_vac 0 :=
      h_range.symm.subset ⟨γ, rfl⟩
    exact ⟨(M s).a, Finset.mem_singleton_self _, x₀, by rw [← V₁.smul_apply, hx₀]; exact hγ⟩

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel in
/-- **Uniform conjugate bound at a SINGLE stage `s₀` from `ActualClassChart` alone**
(no Bost degree formula, no Faltings height, no averaged Colmez): since `InfinitePlace (M s₀).K`
is finite and nonempty, the maximum of `(vacuumMetric ...).logNorm` over `InfinitePlace (M s₀).K`
gives a uniform archimedean cap `M₀` for all `σ : ℂ ≃+* ℂ` and all rational translates `γ`. -/
theorem exists_ratShift_norm_le_of_actualClassChart {P : Parameters k} {s₀ : ℕ}
    (M : ERH.ThetaModel P s₀)
    (D : PrincipalThetaModel M.K)
    (par : D.line.picClass.ParallelogramLaw)
    (chart : SignedCharts M.K.val.toRingHom (D.model par) (P.E s₀))
    (hvac : chart.sectionFunction D.section = M.F_vac)
    (fibres : ∀ w : InfinitePlace M.K,
      ActualClassChart P s₀ M.K.val.toRingHom w.embedding (D.model par)
        (BottomCMTransport.canonical P _)) :
    ∃ M₀ : ℝ, ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s₀),
      ‖σ (ratShift γ M.F_vac 0)‖ ≤ M₀ := by
  let metric := vacuumMetric (M := D.model par) D.basis
    (fun w ↦ actualClassUniformization (fibres w))
  have hne : (Finset.univ : Finset (InfinitePlace M.K)).Nonempty :=
    Finset.univ_nonempty_iff.2 inferInstance
  let B₀ : ℝ := Finset.univ.sup' hne (fun w : InfinitePlace M.K ↦ metric.logNorm D.isSection w)
  let C_gauss : ℝ := ((Core.numInfPlaces (P.E s₀) : ℝ) + 1 / 2) *
    Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
  refine ⟨Real.exp (B₀ + C_gauss), fun σ γ ↦ ?_⟩
  rw [← hvac]
  refine (norm_conjugate_ratShift_le_actualClassMetric chart D.basis D.isSection fibres σ γ).trans
    (Real.exp_le_exp.2 ?_)
  have hle : metric.logNorm D.isSection (InfinitePlace.mk (σ.toRingHom.comp M.K.val.toRingHom)) ≤ B₀ :=
    Finset.le_sup' (f := fun w : InfinitePlace M.K ↦ metric.logNorm D.isSection w) (Finset.mem_univ _)
  exact add_le_add hle le_rfl

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel in
/-- **Full primitive `P.HasIntegralVacuum` for EVERY totally real `k` from `ActualClassChart` at
ONE single stage `s₀` (ZERO `YuanZhangAveraged`, ZERO Bost key formula, ZERO `SerreTensorHeight`,
ZERO `BottomCMTransport`, ZERO `M₀`!):**
combines `exists_ratShift_norm_le_of_actualClassChart` with `hasIntegralVacuum_of_stage_bound`. -/
theorem hasIntegralVacuum_of_oneStage_actualClassChart {P : Parameters k}
    (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (s₀ : ℕ)
    (D : PrincipalThetaModel (M s₀).K)
    (par : D.line.picClass.ParallelogramLaw)
    (chart : SignedCharts (M s₀).K.val.toRingHom (D.model par) (P.E s₀))
    (hvac : chart.sectionFunction D.section = (M s₀).F_vac)
    (fibres : ∀ w : InfinitePlace (M s₀).K,
      ActualClassChart P s₀ (M s₀).K.val.toRingHom w.embedding (D.model par)
        (BottomCMTransport.canonical P _)) :
    P.HasIntegralVacuum := by
  obtain ⟨M₀, hM₀⟩ := exists_ratShift_norm_le_of_actualClassChart (M s₀) D par chart hvac fibres
  exact hasIntegralVacuum_of_stage_bound M h_prim s₀ hM₀

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel in
/-- **Full primitive `P.HasIntegralVacuum` for EVERY totally real `k` from `ActualClassDivisor` at
ONE single stage `s₀` (ZERO `YuanZhangAveraged`, ZERO Bost key formula, ZERO `SerreTensorHeight`,
ZERO `BottomCMTransport`, ZERO `M₀`!).** -/
theorem hasIntegralVacuum_of_oneStage_actualClassDivisor {P : Parameters k}
    (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (s₀ : ℕ)
    (D : PrincipalThetaModel (M s₀).K)
    (par : D.line.picClass.ParallelogramLaw)
    (chart : SignedCharts (M s₀).K.val.toRingHom (D.model par) (P.E s₀))
    (hvac : chart.sectionFunction D.section = (M s₀).F_vac)
    (fibres : ∀ w : InfinitePlace (M s₀).K,
      ActualClassDivisor P s₀ (M s₀).K.val.toRingHom w.embedding (D.model par) D.section
        (BottomCMTransport.canonical P _)) :
    P.HasIntegralVacuum :=
  hasIntegralVacuum_of_oneStage_actualClassChart M h_prim s₀ D par chart hvac
    (fun w ↦ (fibres w).toFibreChart D.isSection)

end Assembly

end New.Parameters

end
