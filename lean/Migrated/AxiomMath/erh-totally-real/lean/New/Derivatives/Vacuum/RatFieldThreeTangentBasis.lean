import Lib.Shimura.ThetaNormality.NormalGeneration
import New.Derivatives.Vacuum.StandardDataProducts

/-!
# Cubic tangent basis for `k = ℚ` Field 3 (`h_primeToP_surj`)

Supplies the two self-contained theorems closing the Jacobian-unit `s_τ ∈ H(3)` step of
`New.Parameters.ratThetaModel_of_primeToP_level_surj`:

1. **Theorem A (`exists_cubic_tangent_basis_of_degreeN_unit_jacobian`):** on ANY principally
   polarized complex torus `(L, H₁, χ₁)` with multiplicative `p`-adic theta norm (`HasGoodReduction`
   at `v = ‖ιₚ ·‖₊`), given degree-`N` sections `G₀, G_τ` (`p.Coprime N`) + a derivative-unit
   section `P_deriv` + a degree-`q₁` section `H_θ` with `H_θ 0 = 1` (`p.Coprime q₁`), constructs
   `s₀, s_τ ∈ H(3)` (`thetaNorm ≤ 1`, `‖ιₚ (s₀ 0)‖ = 1`, `s_τ 0 = 0`) whose scaled Jacobian
   `(s_unit · ∂_σ (s_τ / s₀)(0))` has `p`-adic unit determinant — via a prime-to-`p` torsion point
   `b₀ ∈ (1/K') L` and `NormalGeneration.mem_of_mem_normBall` (zero schemes, zero cohomology).
2. **Theorem B (`exists_degreeThreeQ1_sections_unit_jacobian_of_primeIdeal`):** for `P : Parameters ℚ`
   and any prime ideal `𝔮 ⊆ 𝓞 P.F` with `𝔮 * starIdeal 𝔮 = (q)` (`q ≠ p`), constructs
   `C' : CMLattice P.d` with `C'.Λ = u • 𝔮` and `‖ιₚ (u / P.cmPeriod)‖ = 1`, together with the
   explicit sections `H_θ`, `G₀`, `G_τ`, `P_deriv` satisfying every hypothesis of Theorem A.
3. **Combined Theorem AB (`exists_cubic_tangent_basis_of_ratPrimeIdeal`):** feeds Theorem B into
   Theorem A to produce the cubic tangent basis `s₀, s_dir τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3)` with
   `p`-adic unit scaled Jacobian on `(L_q, H₁, χ₁)`.

**Next consumer:** `New.Parameters.ratThetaModel_of_primeToP_level_surj` in
`New/Derivatives/Vacuum/StandardDataProducts.lean` (owner `carbon-24`, combined with `carbon-14`'s
`RatLevelSurj.lean` to construct unconditional `ERH.thetaModel_rat` for `ERH.main_of_thetaModel_rat`).
-/

noncomputable section

namespace New

section PadicValuationAndThetaNorm

open Complex NNReal ThetaTori ThetaTori.LatticeForm Submodule

/-- The rank-one valuation `v(z) = ‖ιₚ z‖₊` on `ℂ` induced by a `p`-adic place `ιₚ : ℂ →+* ℂ_[p]`. -/
def padicPlaceValuation (p : ℕ) [Fact p.Prime] [PadicPlace p] : Valuation ℂ ℝ≥0 where
  toFun z := ‖ιₚ z‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp [map_mul]
  map_add_le_max' x y := by
    change (‖ιₚ (x + y)‖₊ : ℝ) ≤ max (‖ιₚ x‖₊ : ℝ) (‖ιₚ y‖₊ : ℝ)
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max (ιₚ x) (ιₚ y)

lemma padicPlaceValuation_apply {p : ℕ} [Fact p.Prime] [PadicPlace p] (z : ℂ) :
    (padicPlaceValuation p z : ℝ) = ‖ιₚ z‖ := rfl

lemma padicPlaceValuation_le_one_iff {p : ℕ} [Fact p.Prime] [PadicPlace p] {z : ℂ} :
    padicPlaceValuation p z ≤ 1 ↔ ‖ιₚ z‖ ≤ 1 := by
  exact_mod_cast Iff.rfl

lemma padicPlaceValuation_eq_one_iff {p : ℕ} [Fact p.Prime] [PadicPlace p] {z : ℂ} :
    padicPlaceValuation p z = 1 ↔ ‖ιₚ z‖ = 1 := by
  rw [← NNReal.coe_inj, padicPlaceValuation_apply, NNReal.coe_one]

lemma padicPlaceValuation_natCast_eq_one {p : ℕ} [Fact p.Prime] [PadicPlace p] {m : ℕ}
    (hm : p.Coprime m) : padicPlaceValuation p (m : ℂ) = 1 := by
  rw [padicPlaceValuation_eq_one_iff, map_natCast]
  exact hm.norm_natCast_eq_one ℂ_[p]

lemma padicPlaceValuation_valRing_mem {p : ℕ} [Fact p.Prime] [PadicPlace p] (z : ℂ) :
    z ∈ (padicPlaceValuation p).valuationSubring ↔ ‖ιₚ z‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, padicPlaceValuation_le_one_iff]

section TorusHelpers

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
  {H₁ : LatticeForm L} {χ₁ : V → ℂ} {v : Valuation ℂ ℝ≥0}

private lemma latticeForm_neg_two_smul (H₁ : LatticeForm L) (x y : V) :
    H₁ ((-2 : ℤ) • x) ((-2 : ℤ) • y) = 4 * H₁ x y := by
  have hx : (-2 : ℤ) • x = -(x + x) := by rw [neg_smul, show (2 : ℤ) • x = x + x from two_zsmul x]
  have hy : (-2 : ℤ) • y = -(y + y) := by rw [neg_smul, show (2 : ℤ) • y = y + y from two_zsmul y]
  rw [hx, hy, map_neg, map_neg, neg_apply, neg_neg, map_add, map_add, add_apply]
  ring

private lemma latticeForm_nsmul_apply (H₁ : LatticeForm L) (n : ℕ) (x y : V) :
    (n • H₁) x y = (n : ℂ) * H₁ x y := by
  change (n • H₁ x) y = (n : ℂ) * H₁ x y
  rw [smul_apply, nsmul_eq_mul]

/-- If `f ∈ H₁.thetaSpace χ₁` and `χ₁` is symmetric (`χ₁ l ^ 2 = 1` on `L`), then
`z ↦ H₁.thetaShift u f (-2 • z) * H₁.thetaShift (-u) f (-2 • z)` lies in `(8 • H₁).thetaSpace (χ₁ ^ 8)`
with `(8 • H₁).sizeAt v _ x = H₁.sizeAt v f (-2 • x + u) * H₁.sizeAt v f (-2 • x - u)`. -/
lemma comp_neg_two_smul_mul_mem_thetaSpace (hAH : IsAppellHumbert H₁ χ₁)
    (h_symm : ∀ l ∈ L, χ₁ l ^ 2 = 1) {f : V → ℂ} (hf : f ∈ H₁.thetaSpace χ₁) (u : V) :
    (fun z : V ↦ H₁.thetaShift u f ((-2 : ℤ) • z) * H₁.thetaShift (-u) f ((-2 : ℤ) • z)) ∈
      (8 • H₁).thetaSpace (χ₁ ^ 8) := by
  have h1 : H₁.thetaShift u f ∈ H₁.thetaSpace (fun l ↦ χ₁ l * H₁.riemannPhase l u) :=
    hAH.thetaShift_mem hf u
  have h2 : H₁.thetaShift (-u) f ∈ H₁.thetaSpace (fun l ↦ χ₁ l * H₁.riemannPhase l (-u)) :=
    hAH.thetaShift_mem hf (-u)
  have h_diff1 : Differentiable ℂ (fun z : V ↦ H₁.thetaShift u f ((-2 : ℤ) • z)) :=
    (differentiable_of_mem_thetaSpace h1).comp (by fun_prop)
  have h_diff2 : Differentiable ℂ (fun z : V ↦ H₁.thetaShift (-u) f ((-2 : ℤ) • z)) :=
    (differentiable_of_mem_thetaSpace h2).comp (by fun_prop)
  refine ⟨h_diff1.mul h_diff2, fun l hl z ↦ ?_⟩
  have h_neg2l : (-2 : ℤ) • l ∈ L := L.smul_mem (-2 : ℤ) hl
  have h_add : (-2 : ℤ) • (z + l) = (-2 : ℤ) • z + (-2 : ℤ) • l := smul_add (-2 : ℤ) z l
  dsimp only
  rw [h_add, apply_add_of_mem_thetaSpace h1 h_neg2l, apply_add_of_mem_thetaSpace h2 h_neg2l]
  have h_phase : H₁.riemannPhase ((-2 : ℤ) • l) u * H₁.riemannPhase ((-2 : ℤ) • l) (-u) = 1 := by
    simp [RealComplexForm.riemannPhase, ← exp_add]
  have h_chi_neg2 : χ₁ ((-2 : ℤ) • l) * χ₁ ((-2 : ℤ) • l) = 1 := by
    rw [← sq]; exact h_symm _ h_neg2l
  have h_chi_8 : (χ₁ ^ 8) l = 1 := by
    change χ₁ l ^ 8 = 1
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, h_symm l hl, one_pow]
  have h_exp : exp (H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • z) + H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • l) / 2) *
      exp (H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • z) + H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • l) / 2) =
      exp ((8 • H₁) l z + (8 • H₁) l l / 2) := by
    rw [← exp_add, latticeForm_neg_two_smul, latticeForm_neg_two_smul,
      latticeForm_nsmul_apply, latticeForm_nsmul_apply]
    congr 1; push_cast; ring
  rw [h_chi_8, one_mul]
  calc
    χ₁ ((-2 : ℤ) • l) * H₁.riemannPhase ((-2 : ℤ) • l) u *
        exp (H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • z) + H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • l) / 2) *
        H₁.thetaShift u f ((-2 : ℤ) • z) *
      (χ₁ ((-2 : ℤ) • l) * H₁.riemannPhase ((-2 : ℤ) • l) (-u) *
        exp (H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • z) + H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • l) / 2) *
        H₁.thetaShift (-u) f ((-2 : ℤ) • z))
      = (χ₁ ((-2 : ℤ) • l) * χ₁ ((-2 : ℤ) • l)) *
        (H₁.riemannPhase ((-2 : ℤ) • l) u * H₁.riemannPhase ((-2 : ℤ) • l) (-u)) *
        (exp (H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • z) + H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • l) / 2) *
         exp (H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • z) + H₁ ((-2 : ℤ) • l) ((-2 : ℤ) • l) / 2)) *
        (H₁.thetaShift u f ((-2 : ℤ) • z) * H₁.thetaShift (-u) f ((-2 : ℤ) • z)) := by ring
    _ = exp ((8 • H₁) l z + (8 • H₁) l l / 2) *
        (H₁.thetaShift u f ((-2 : ℤ) • z) * H₁.thetaShift (-u) f ((-2 : ℤ) • z)) := by
        rw [h_chi_neg2, h_phase, h_exp, one_mul, one_mul]

/-- Size of `z ↦ f ((-2 : ℤ) • z)` in degree `4 • H₁` at a torsion point `x`. -/
lemma sizeAt_comp_neg_two_smul (f : V → ℂ) (x : torsionPoints L) :
    (4 • H₁).sizeAt v (fun z : V ↦ f ((-2 : ℤ) • z)) x = H₁.sizeAt v f ((-2 : ℤ) • x) := by
  simp only [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, zero_add, map_zero]
  have h_form : (4 • H₁) (x : V) (x : V) = H₁ ((-2 : ℤ) • (x : V)) ((-2 : ℤ) • (x : V)) := by
    rw [latticeForm_nsmul_apply, latticeForm_neg_two_smul]; norm_num
  have h_coe : (((-2 : ℤ) • x : torsionPoints L) : V) = (-2 : ℤ) • (x : V) := rfl
  rw [h_coe, h_form]

/-- Theta norm of `z ↦ f ((-2 : ℤ) • z)` in degree `4 • H₁` equals `H₁.thetaNorm v f` because
`x ↦ (-2 : ℤ) • x` is surjective on `torsionPoints L`. -/
lemma thetaNorm_comp_neg_two_smul (f : V → ℂ) :
    (4 • H₁).thetaNorm v (fun z : V ↦ f ((-2 : ℤ) • z)) = H₁.thetaNorm v f := by
  have h_surj : Function.Surjective (fun x : torsionPoints L ↦ (-2 : ℤ) • x) := by
    intro ⟨y, n, hn, hy⟩
    refine ⟨⟨(-(2 : ℝ)⁻¹) • y, 2 * n, mul_ne_zero two_ne_zero hn, ?_⟩, ?_⟩
    · have h_eq : (2 * n) • ((-(2 : ℝ)⁻¹) • y) = -(n • y) := by
        rw [mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul,
          show ((2 : ℕ) : ℝ) * -(2 : ℝ)⁻¹ = -1 by norm_num, neg_one_smul, smul_neg]
      rw [h_eq]
      exact neg_mem hy
    · apply Subtype.ext
      change (-2 : ℤ) • ((-(2 : ℝ)⁻¹) • y) = y
      rw [← Int.cast_smul_eq_zsmul ℝ (-2 : ℤ), smul_smul]
      norm_num
  rw [LatticeForm.thetaNorm, LatticeForm.thetaNorm,
    show (4 • H₁).sizeAt v (fun z : V ↦ f ((-2 : ℤ) • z)) =
      fun x ↦ H₁.sizeAt v f ((-2 : ℤ) • x) from funext (sizeAt_comp_neg_two_smul f)]
  exact h_surj.iSup_comp (H₁.sizeAt v f)

/-- `z ↦ f ((-2 : ℤ) • z)` lies in `(4 • H₁).thetaSpace (χ_neg2)` whenever `f ∈ H₁.thetaSpace χ`. -/
lemma comp_neg_two_smul_mem_thetaSpace {χ : V → ℂ} {f : V → ℂ} (hf : f ∈ H₁.thetaSpace χ) :
    (fun z : V ↦ f ((-2 : ℤ) • z)) ∈
      (4 • H₁).thetaSpace (fun l ↦ χ ((-2 : ℤ) • l)) := by
  refine ⟨(differentiable_of_mem_thetaSpace hf).comp (by fun_prop), fun l hl z ↦ ?_⟩
  have h_neg2l : (-2 : ℤ) • l ∈ L := L.smul_mem (-2 : ℤ) hl
  dsimp only
  rw [smul_add, apply_add_of_mem_thetaSpace hf h_neg2l, latticeForm_neg_two_smul,
    latticeForm_neg_two_smul, latticeForm_nsmul_apply, latticeForm_nsmul_apply]
  norm_num

/-- If `H₁` is unimodular (`H₁.dualLattice = L`), `p ∤ K'`, `K' ≥ 1`, `𝒫' ∈ (K' • H₁).thetaSpace (χ₁ ^ K')`
has `thetaNorm = 1`, and `g_unit ∈ (K' • H₁).thetaSpace (χ₁ ^ K')` has `thetaNorm ≤ 1` and
`v (g_unit 0) = 1`, then `𝒫'` attains `sizeAt = 1` at a prime-to-`p` torsion point `b₀` with
`K' • b₀ ∈ L`. -/
lemma exists_dualLattice_sizeAt_eq_one_of_unit_at_zero [IsFullRankLattice L]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (h_unim : H₁.dualLattice = L) (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L)
    {K' : ℕ} (hK'_pos : 0 < K') (hK'_cop : p.Coprime K')
    {𝒫' g_unit : V → ℂ}
    (hP_mem : 𝒫' ∈ (K' • H₁).thetaSpace (χ₁ ^ K'))
    (hP_norm : (K' • H₁).thetaNorm (padicPlaceValuation p) 𝒫' = 1)
    (hg_mem : g_unit ∈ (K' • H₁).thetaSpace (χ₁ ^ K'))
    (hg_norm : (K' • H₁).thetaNorm (padicPlaceValuation p) g_unit ≤ 1)
    (hg_zero : padicPlaceValuation p (g_unit 0) = 1) :
    ∃ b₀ : torsionPoints L, K' • (b₀ : V) ∈ L ∧
      (K' • H₁).sizeAt (padicPlaceValuation p) 𝒫' b₀ = 1 := by
  let v := padicPlaceValuation p
  -- Pick a level `r > 1` with `v r = 1` (e.g. `r = p + 1` or `2` if `p ≠ 2`, use `p + 1`!).
  let r : ℕ := p + 1
  have hr_gt : 1 < r := by have := hp.out.two_le; omega
  have hr_cop : p.Coprime r := by simp [r]
  have hr_val : v (r : ℂ) = 1 := padicPlaceValuation_natCast_eq_one hr_cop
  have hK'_ne : K' ≠ 0 := hK'_pos.ne'
  have hG : HasGoodReduction (K' • H₁) (χ₁ ^ K') v r :=
    { toIsAmpleType := h_amp.nsmul hK'_ne
      dual_torsion := ⟨K', padicPlaceValuation_natCast_eq_one hK'_cop, fun a ha ↦ by
        rw [← h_unim]
        exact mem_dualLattice_nsmul.mp ha⟩
      val_eq_one := hr_val
      one_lt := hr_gt
      hasMultiplicativeNorm := h_mult }
  let M : Submodule v.valuationSubring (V → ℂ) :=
    Submodule.span v.valuationSubring
      (Set.range fun u : (K' • H₁).dualLattice ↦ (K' • H₁).thetaShift (u : V) 𝒫')
  have hg_in_M : g_unit ∈ M := by
    refine hG.mem_of_mem_normBall hP_mem le_rfl hG.isAppellHumbert hP_mem hg_mem
      (fun u hu ↦ Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩) ?_
    rw [hG.mem_normBall, hP_norm]
    exact ⟨hg_mem, hg_norm⟩
  -- If every `u ∈ (K' • H₁).dualLattice` had `v (thetaShift u 𝒫' 0) < 1`, then every element of `M`
  -- would have `v (f 0) < 1`, contradicting `v (g_unit 0) = 1`.
  by_contra h_none
  push Not at h_none
  have h_lt (u : (K' • H₁).dualLattice) :
      v ((K' • H₁).thetaShift (u : V) 𝒫' 0) < 1 := by
    have hu_mem : K' • (u : V) ∈ L := by
      have h1 : K' • (u : V) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp u.2
      rwa [h_unim] at h1
    let u_tor : torsionPoints L := ⟨(u : V), K', hK'_ne, hu_mem⟩
    have h_le : (K' • H₁).sizeAt v 𝒫' u_tor ≤ 1 := by
      have h_bdd := bddAbove_of_mem_sizes (v := v) (B := K' • H₁) ⟨hG.toIsAmpleType, hP_mem⟩
      exact (le_ciSup h_bdd u_tor).trans hP_norm.le
    have h_ne : (K' • H₁).sizeAt v 𝒫' u_tor ≠ 1 := h_none u_tor hu_mem
    exact lt_of_le_of_ne h_le h_ne
  have hM_lt : ∀ f ∈ M, v (f 0) < 1 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, rfl⟩ := h
      exact h_lt u
    | zero => simp
    | add x y _ _ hx hy =>
      exact (v.map_add (x 0) (y 0)).trans_lt (max_lt hx hy)
    | smul c x _ hx =>
      change v ((c : ℂ) * x 0) < 1
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right c.2 (zero_le)).trans_lt (by simpa using hx)
  exact (hM_lt g_unit hg_in_M).ne hg_zero

end TorusHelpers

end PadicValuationAndThetaNorm

/-! ### Theorem A: Cubic tangent basis on a principally polarized torus with good reduction -/

section TheoremA

open Complex NNReal ThetaTori ThetaTori.LatticeForm Submodule Matrix

/-- **Step 1–3 helper (`exists_primeToP_basepoint_unit_all`):**
finds a prime-to-`p` torsion point `b₀` (`K' • b₀ ∈ L`, `p.Coprime K'`) where `G₀`, `P_deriv`,
and EVERY `H₁.thetaShift (b₀ + u) Θ₁ 0` and `H₁.thetaShift (-2 • b₀ - u) Θ₁ 0` (`u ∈ (N • H₁).dualLattice`)
simultaneously attain `p`-adic valuation `1`. -/
private lemma exists_primeToP_basepoint_unit_all
    {X : Type} [Fintype X] [DecidableEq X]
    {L : Submodule ℤ (X → ℂ)} [IsFullRankLattice L]
    {H₁ : LatticeForm L} {χ₁ : (X → ℂ) → ℂ}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (h_unim : H₁.dualLattice = L)
    (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L)
    (h_symm : ∀ l ∈ L, χ₁ l ^ 2 = 1)
    {Θ₁ : (X → ℂ) → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁)
    (hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1)
    {N M_d q₁ : ℕ} (hN_pos : 0 < N) (hMd_pos : 0 < M_d) (hq₁_pos : 0 < q₁) (hq₁_cop : p.Coprime q₁)
    {G₀ : (X → ℂ) → ℂ} (hG₀_mem : G₀ ∈ (N • H₁).thetaSpace (χ₁ ^ N))
    (hG₀_norm : (N • H₁).thetaNorm (padicPlaceValuation p) G₀ = 1)
    {P_deriv : (X → ℂ) → ℂ} (hPd_mem : P_deriv ∈ (M_d • H₁).thetaSpace (χ₁ ^ M_d))
    (hPd_norm : (M_d • H₁).thetaNorm (padicPlaceValuation p) P_deriv = 1)
    {H_θ : (X → ℂ) → ℂ} (hHθ_mem : H_θ ∈ (q₁ • H₁).thetaSpace (χ₁ ^ q₁))
    (hHθ_norm : (q₁ • H₁).thetaNorm (padicPlaceValuation p) H_θ ≤ 1)
    (hHθ_zero : padicPlaceValuation p (H_θ 0) = 1) :
    ∃ (K' : ℕ) (b₀ : torsionPoints L),
      0 < K' ∧ p.Coprime K' ∧ K' • (b₀ : X → ℂ) ∈ L ∧
      (N • H₁).sizeAt (padicPlaceValuation p) G₀ b₀ = 1 ∧
      (M_d • H₁).sizeAt (padicPlaceValuation p) P_deriv b₀ = 1 ∧
      (∀ u : (N • H₁).dualLattice,
        padicPlaceValuation p (H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁ 0) = 1) ∧
      (∀ u : (N • H₁).dualLattice,
        padicPlaceValuation p (H₁.thetaShift ((-2 : ℤ) • (b₀ : X → ℂ) - (u : X → ℂ)) Θ₁ 0) = 1) := by
  classical
  let v := padicPlaceValuation p
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hMd_ne : M_d ≠ 0 := hMd_pos.ne'
  have h_ampN : IsAmpleType (N • H₁) (χ₁ ^ N) := h_amp.nsmul hN_ne
  have : IsPosRiemann (N • H₁) := h_ampN.isPosRiemann
  let L_sub : AddSubgroup (N • H₁).dualLattice := (L.submoduleOf (N • H₁).dualLattice).toAddSubgroup
  let T_N := (N • H₁).dualLattice ⧸ L_sub
  have : Finite T_N := h_ampN.isAppellHumbert.finite_dualLattice_quotient
  let _ : Fintype T_N := Fintype.ofFinite T_N
  let uRep : T_N → (X → ℂ) := fun q ↦ (Quotient.out q : (N • H₁).dualLattice).1
  have huRep_dual (q : T_N) : uRep q ∈ (N • H₁).dualLattice := (Quotient.out q).2
  have huRep_N (q : T_N) : N • uRep q ∈ L := h_unim ▸ mem_dualLattice_nsmul.mp (huRep_dual q)
  let uTor (q : T_N) : torsionPoints L := ⟨uRep q, N, hN_ne, huRep_N q⟩
  have h_amp_shift (a : X → ℂ) {d : ℕ} (hd : d ≠ 0) (haL : d • a ∈ L) :
      IsAmpleType H₁ (fun l ↦ χ₁ l * H₁.riemannPhase l a) := by
    obtain ⟨m, hm, hχm⟩ := h_amp.finite_order
    refine ⟨h_amp.isAppellHumbert.mul_riemannPhase a, h_amp.isPosRiemann, m * d,
      mul_ne_zero hm hd, fun l hl ↦ ?_⟩
    simpa [mul_pow, pow_mul, pow_right_comm _ m, ← exp_nsmul, hχm l hl, mul_assoc] using
      h_amp.isAppellHumbert.exp_riemannForm_pow_eq_one (L.nsmul_mem hl m) haL
  let fPair (q : T_N) : (X → ℂ) → ℂ := H₁.thetaShift (uRep q) Θ₁ * H₁.thetaShift (-uRep q) Θ₁
  have hfPair_mem (q : T_N) : fPair q ∈ (2 • H₁).thetaSpace (χ₁ ^ 2) := by
    have h1 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem (uRep q)
    have h2 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem (-uRep q)
    have h_mul := thetaSpace.mul h1 h2
    have h_form : H₁ + H₁ = 2 • H₁ := by rw [two_smul]
    have h_chi : (fun l ↦ χ₁ l * H₁.riemannPhase l (uRep q)) *
        (fun l ↦ χ₁ l * H₁.riemannPhase l (-uRep q)) = χ₁ ^ 2 := by
      ext l
      simp only [Pi.mul_apply, Pi.pow_apply, sq]
      have hp : H₁.riemannPhase l (uRep q) * H₁.riemannPhase l (-uRep q) = 1 := by
        simp [RealComplexForm.riemannPhase, ← exp_add]
      calc χ₁ l * H₁.riemannPhase l (uRep q) * (χ₁ l * H₁.riemannPhase l (-uRep q))
          = (χ₁ l * χ₁ l) * (H₁.riemannPhase l (uRep q) * H₁.riemannPhase l (-uRep q)) := by ring
        _ = χ₁ l * χ₁ l := by rw [hp, mul_one]
    rwa [h_form, h_chi] at h_mul
  have hfPair_norm (q : T_N) : (2 • H₁).thetaNorm v (fPair q) = 1 := by
    have h1 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem (uRep q)
    have h2 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem (-uRep q)
    have h_amp1 := h_amp_shift (uRep q) hN_ne (huRep_N q)
    have h_amp2 := h_amp_shift (-uRep q) hN_ne (by rw [smul_neg]; exact neg_mem (huRep_N q))
    have h_sz1 : H₁.thetaNorm v (H₁.thetaShift (uRep q) Θ₁) = 1 := by
      have h_surj : Function.Surjective (fun x : torsionPoints L ↦ x + uTor q) :=
        fun y ↦ ⟨y - uTor q, sub_add_cancel y (uTor q)⟩
      rw [LatticeForm.thetaNorm,
        show H₁.sizeAt v (H₁.thetaShift (uRep q) Θ₁) = fun x ↦ H₁.sizeAt v Θ₁ (x + uTor q) from
          funext fun x ↦ h_amp.isAppellHumbert.sizeAt_thetaShift (uTor q) x]
      rw [h_surj.iSup_comp (H₁.sizeAt v Θ₁)]
      exact hΘ₁_norm
    have h_sz2 : H₁.thetaNorm v (H₁.thetaShift (-uRep q) Θ₁) = 1 := by
      have h_surj : Function.Surjective (fun x : torsionPoints L ↦ x + (-uTor q)) :=
        fun y ↦ ⟨y - (-uTor q), sub_add_cancel y (-uTor q)⟩
      rw [LatticeForm.thetaNorm,
        show H₁.sizeAt v (H₁.thetaShift (-uRep q) Θ₁) = fun x ↦ H₁.sizeAt v Θ₁ (x + (-uTor q)) from
          funext fun x ↦ h_amp.isAppellHumbert.sizeAt_thetaShift (-uTor q) x]
      rw [h_surj.iSup_comp (H₁.sizeAt v Θ₁)]
      exact hΘ₁_norm
    have h_mul_eq : (H₁ + H₁).thetaNorm v (fPair q) =
        H₁.thetaNorm v (H₁.thetaShift (uRep q) Θ₁) * H₁.thetaNorm v (H₁.thetaShift (-uRep q) Θ₁) := by
      rw [LatticeForm.thetaNorm, sizeAt_mul]
      exact h_mult (sizes.of_mem_thetaSpace h_amp1 h1) (sizes.of_mem_thetaSpace h_amp2 h2)
    rw [show 2 • H₁ = H₁ + H₁ from two_smul _ _, h_mul_eq, h_sz1, h_sz2, mul_one]
  let gPair (q : T_N) : (X → ℂ) → ℂ :=
    fun z ↦ H₁.thetaShift (uRep q) Θ₁ ((-2 : ℤ) • z) * H₁.thetaShift (-uRep q) Θ₁ ((-2 : ℤ) • z)
  have hgPair_mem (q : T_N) : gPair q ∈ (8 • H₁).thetaSpace (χ₁ ^ 8) :=
    comp_neg_two_smul_mul_mem_thetaSpace h_amp.isAppellHumbert h_symm hΘ₁_mem (uRep q)
  have hgPair_norm (q : T_N) : (8 • H₁).thetaNorm v (gPair q) = 1 := by
    have h_eq : gPair q = fun z ↦ fPair q ((-2 : ℤ) • z) := rfl
    rw [h_eq, show (8 : ℕ) • H₁ = 4 • (2 • H₁) by rw [show (8 : ℕ) = 4 * 2 by rfl, mul_smul]]
    rw [thetaNorm_comp_neg_two_smul, hfPair_norm q]
  have h_prod_theta : ∀ (k : ℕ) (hk : k ≠ 0) (F : T_N → (X → ℂ) → ℂ),
      (∀ q, F q ∈ (k • H₁).thetaSpace (χ₁ ^ k)) →
      (∀ q, (k • H₁).thetaNorm v (F q) = 1) →
      (∏ q : T_N, F q) ∈ ((Fintype.card T_N * k) • H₁).thetaSpace (χ₁ ^ (Fintype.card T_N * k)) ∧
      ((Fintype.card T_N * k) • H₁).thetaNorm v (∏ q : T_N, F q) = 1 := by
    intro k hk F hF_mem hF_norm
    suffices ∀ (S : Finset T_N),
        (∏ q ∈ S, F q) ∈ ((S.card * k) • H₁).thetaSpace (χ₁ ^ (S.card * k)) ∧
        (S.Nonempty → ((S.card * k) • H₁).thetaNorm v (∏ q ∈ S, F q) = 1) by
      have h_ne : (Finset.univ : Finset T_N).Nonempty := ⟨0, Finset.mem_univ 0⟩
      have ⟨hm, hn⟩ := this Finset.univ
      exact ⟨hm, hn h_ne⟩
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun h ↦ absurd h Finset.not_nonempty_empty⟩
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, zero_smul, pow_zero]
      exact ⟨differentiable_const 1, fun l _ z ↦ by simp⟩
    | insert a S ha ih =>
      obtain ⟨hS_mem, hS_norm⟩ := ih
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
      have h_mem_ins : F a * ∏ q ∈ S, F q ∈ ((k + S.card * k) • H₁).thetaSpace (χ₁ ^ (k + S.card * k)) := by
        rw [add_smul, pow_add]
        exact thetaSpace.mul (hF_mem a) hS_mem
      refine ⟨h_mem_ins, fun _ ↦ ?_⟩
      by_cases hS_emp : S = ∅
      · subst hS_emp
        simpa using hF_norm a
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS_emp
        have hSk_ne : S.card * k ≠ 0 := mul_ne_zero hS_ne.card_pos.ne' hk
        rw [add_smul, LatticeForm.thetaNorm, sizeAt_mul,
          h_mult (sizes.of_mem_thetaSpace (h_amp.nsmul hk) (hF_mem a))
            (sizes.of_mem_thetaSpace (h_amp.nsmul hSk_ne) hS_mem)]
        change (k • H₁).thetaNorm v (F a) * ((S.card * k) • H₁).thetaNorm v (∏ q ∈ S, F q) = 1
        rw [hF_norm a, hS_norm hS_ne, mul_one]
  obtain ⟨hP1_mem, hP1_norm⟩ := h_prod_theta 2 two_ne_zero fPair hfPair_mem hfPair_norm
  obtain ⟨hP2_mem, hP2_norm⟩ := h_prod_theta 8 (by norm_num) gPair hgPair_mem hgPair_norm
  let K : ℕ := N + M_d + Fintype.card T_N * 2 + Fintype.card T_N * 8
  let m0 : ℕ := K / q₁ + 1
  let m_K : ℕ := if p ∣ m0 then m0 + 1 else m0
  have hm_K_cop : p.Coprime m_K := by
    rw [hp.out.coprime_iff_not_dvd]
    dsimp only [m_K]
    split_ifs with hd
    · intro hd1
      have h1 : p ∣ 1 := (Nat.dvd_add_right hd).1 hd1
      exact hp.out.not_dvd_one h1
    · exact hd
  have hm_K_pos : 0 < m_K := by
    dsimp only [m_K, m0]; split_ifs <;> positivity
  let K' : ℕ := q₁ * m_K
  have hK_le : K ≤ K' := by
    have h1 : K < q₁ * m0 := by
      dsimp only [m0]
      have := Nat.lt_mul_div_succ K hq₁_pos
      linarith
    have h2 : m0 ≤ m_K := by dsimp only [m_K]; split_ifs <;> omega
    exact le_trans h1.le (Nat.mul_le_mul_left q₁ h2)
  have hK'_pos : 0 < K' := mul_pos hq₁_pos hm_K_pos
  have hK'_cop : p.Coprime K' := hq₁_cop.mul_right hm_K_cop
  let rem : ℕ := K' - K
  let 𝒫' : (X → ℂ) → ℂ := G₀ * P_deriv * (∏ q : T_N, fPair q) * (∏ q : T_N, gPair q) * Θ₁ ^ rem
  have hP'_mem : 𝒫' ∈ (K' • H₁).thetaSpace (χ₁ ^ K') := by
    have h_eq : K' = N + M_d + Fintype.card T_N * 2 + Fintype.card T_N * 8 + rem := by
      dsimp only [K, rem]; omega
    rw [h_eq]
    simp only [add_smul, pow_add]
    exact thetaSpace.mul (thetaSpace.mul (thetaSpace.mul (thetaSpace.mul hG₀_mem hPd_mem) hP1_mem) hP2_mem)
      (thetaSpace.pow hΘ₁_mem rem)
  have hP'_norm : (K' • H₁).thetaNorm v 𝒫' = 1 := by
    have h_mul_norm : ∀ {a b : ℕ} {f g : (X → ℂ) → ℂ}, a ≠ 0 → b ≠ 0 →
        f ∈ (a • H₁).thetaSpace (χ₁ ^ a) → g ∈ (b • H₁).thetaSpace (χ₁ ^ b) →
        (a • H₁).thetaNorm v f = 1 → (b • H₁).thetaNorm v g = 1 →
        ((a + b) • H₁).thetaNorm v (f * g) = 1 := by
      intro a b f g ha hb hf hg hfn hgn
      rw [add_smul, LatticeForm.thetaNorm, sizeAt_mul,
        h_mult (sizes.of_mem_thetaSpace (h_amp.nsmul ha) hf)
          (sizes.of_mem_thetaSpace (h_amp.nsmul hb) hg)]
      change (a • H₁).thetaNorm v f * (b • H₁).thetaNorm v g = 1
      rw [hfn, hgn, mul_one]
    have h12_mem : G₀ * P_deriv ∈ ((N + M_d) • H₁).thetaSpace (χ₁ ^ (N + M_d)) := by
      rw [add_smul, pow_add]; exact thetaSpace.mul hG₀_mem hPd_mem
    have h12_norm : ((N + M_d) • H₁).thetaNorm v (G₀ * P_deriv) = 1 :=
      h_mul_norm hN_ne hMd_ne hG₀_mem hPd_mem hG₀_norm hPd_norm
    have hT_pos : 0 < Fintype.card T_N := Fintype.card_pos_iff.2 ⟨0⟩
    have h123_mem : G₀ * P_deriv * ∏ q : T_N, fPair q ∈
        ((N + M_d + Fintype.card T_N * 2) • H₁).thetaSpace (χ₁ ^ (N + M_d + Fintype.card T_N * 2)) := by
      rw [add_smul, pow_add]; exact thetaSpace.mul h12_mem hP1_mem
    have h123_norm : ((N + M_d + Fintype.card T_N * 2) • H₁).thetaNorm v
        (G₀ * P_deriv * ∏ q : T_N, fPair q) = 1 :=
      h_mul_norm (by omega) (by omega) h12_mem hP1_mem h12_norm hP1_norm
    have h1234_mem : G₀ * P_deriv * (∏ q : T_N, fPair q) * (∏ q : T_N, gPair q) ∈
        (K • H₁).thetaSpace (χ₁ ^ K) := by
      dsimp only [K]; rw [add_smul, pow_add]; exact thetaSpace.mul h123_mem hP2_mem
    have h1234_norm : (K • H₁).thetaNorm v
        (G₀ * P_deriv * (∏ q : T_N, fPair q) * (∏ q : T_N, gPair q)) = 1 :=
      h_mul_norm (by omega) (by omega) h123_mem hP2_mem h123_norm hP2_norm
    have hK_eq : K' = K + rem := by dsimp only [rem]; omega
    rw [hK_eq]
    by_cases hrem : rem = 0
    · simp only [𝒫', hrem, pow_zero, mul_one, add_zero]
      exact h1234_norm
    · exact h_mul_norm (by omega) hrem h1234_mem (thetaSpace.pow hΘ₁_mem rem) h1234_norm
        (by rw [thetaNorm_pow, hΘ₁_norm, one_pow])
  have hg_unit_mem : H_θ ^ m_K ∈ (K' • H₁).thetaSpace (χ₁ ^ K') := by
    dsimp only [K']
    rw [pow_mul, mul_comm q₁ m_K, mul_smul]
    exact thetaSpace.pow hHθ_mem m_K
  have hg_unit_norm : (K' • H₁).thetaNorm v (H_θ ^ m_K) ≤ 1 := by
    dsimp only [K']
    rw [mul_comm, mul_smul, thetaNorm_pow]
    exact pow_le_one' hHθ_norm m_K
  have hg_unit_zero : v ((H_θ ^ m_K) 0) = 1 := by
    change v (H_θ 0 ^ m_K) = 1
    rw [map_pow, hHθ_zero, one_pow]
  obtain ⟨b₀, hb₀_K', hb₀_size⟩ := exists_dualLattice_sizeAt_eq_one_of_unit_at_zero
    h_unim h_amp h_mult hK'_pos hK'_cop hP'_mem hP'_norm hg_unit_mem hg_unit_norm hg_unit_zero
  have h_size_le_one : ∀ {k : ℕ} {f : (X → ℂ) → ℂ}, k ≠ 0 →
      f ∈ (k • H₁).thetaSpace (χ₁ ^ k) → (k • H₁).thetaNorm v f ≤ 1 →
      (k • H₁).sizeAt v f b₀ ≤ 1 := by
    intro k f hk hf hfn
    exact (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := k • H₁)
      ⟨h_amp.nsmul hk, hf⟩) b₀).trans hfn
  have h_prod_sizeAt :
      (N • H₁).sizeAt v G₀ b₀ *
      (M_d • H₁).sizeAt v P_deriv b₀ *
      (∏ q : T_N, (2 • H₁).sizeAt v (fPair q) b₀) *
      (∏ q : T_N, (8 • H₁).sizeAt v (gPair q) b₀) *
      (H₁.sizeAt v Θ₁ b₀) ^ rem = 1 := by
    have h_eq_size : (K' • H₁).sizeAt v 𝒫' b₀ =
        (N • H₁).sizeAt v G₀ b₀ *
        (M_d • H₁).sizeAt v P_deriv b₀ *
        (∏ q : T_N, (2 • H₁).sizeAt v (fPair q) b₀) *
        (∏ q : T_N, (8 • H₁).sizeAt v (gPair q) b₀) *
        (H₁.sizeAt v Θ₁ b₀) ^ rem := by
      have hK_eq : K' = N + M_d + Fintype.card T_N * 2 + Fintype.card T_N * 8 + rem := by
        dsimp only [K, rem]; omega
      have h_prod_sz : ∀ (k : ℕ) (F : T_N → (X → ℂ) → ℂ),
          ((Fintype.card T_N * k) • H₁).sizeAt v (∏ q : T_N, F q) b₀ =
            ∏ q : T_N, (k • H₁).sizeAt v (F q) b₀ := by
        intro k F
        suffices ∀ (S : Finset T_N),
            ((S.card * k) • H₁).sizeAt v (∏ q ∈ S, F q) b₀ =
              ∏ q ∈ S, (k • H₁).sizeAt v (F q) b₀ from this Finset.univ
        intro S
        induction S using Finset.induction_on with
        | empty => simp [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
            Nat.succ_mul, add_comm, add_smul, sizeAt_mul, Pi.mul_apply, ih]
      have h_sz_eq : (K' • H₁).sizeAt v 𝒫' b₀ =
          ((N + M_d + Fintype.card T_N * 2 + Fintype.card T_N * 8 + rem) • H₁).sizeAt v 𝒫' b₀ := by
        rw [← hK_eq]
      rw [h_sz_eq]
      dsimp only [𝒫']
      simp only [add_smul, sizeAt_mul, Pi.mul_apply, h_prod_sz, sizeAt_pow, Pi.pow_apply]
    rwa [← h_eq_size]
  have hG₀_b₀_le : (N • H₁).sizeAt v G₀ b₀ ≤ 1 := h_size_le_one hN_ne hG₀_mem hG₀_norm.le
  have hPd_b₀_le : (M_d • H₁).sizeAt v P_deriv b₀ ≤ 1 := h_size_le_one hMd_ne hPd_mem hPd_norm.le
  have hfPair_b₀_le (q : T_N) : (2 • H₁).sizeAt v (fPair q) b₀ ≤ 1 :=
    h_size_le_one two_ne_zero (hfPair_mem q) (hfPair_norm q).le
  have hgPair_b₀_le (q : T_N) : (8 • H₁).sizeAt v (gPair q) b₀ ≤ 1 :=
    h_size_le_one (by norm_num) (hgPair_mem q) (hgPair_norm q).le
  have hΘ₁_b₀_le : H₁.sizeAt v Θ₁ b₀ ≤ 1 :=
    (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := H₁) ⟨h_amp, hΘ₁_mem⟩) b₀).trans hΘ₁_norm.le
  have h_eq_one_of_mul_le {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (hab : a * b = 1) :
      a = 1 ∧ b = 1 :=
    ⟨le_antisymm ha (by
        calc (1 : ℝ≥0) = a * b := hab.symm
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb (zero_le)
          _ = a := mul_one a),
     le_antisymm hb (by
        calc (1 : ℝ≥0) = a * b := hab.symm
          _ ≤ 1 * b := mul_le_mul_of_nonneg_right ha (zero_le)
          _ = b := one_mul b)⟩
  have h_prod1_le : (∏ q : T_N, (2 • H₁).sizeAt v (fPair q) b₀) ≤ 1 :=
    Finset.prod_le_one fun q _ ↦ hfPair_b₀_le q
  have h_prod2_le : (∏ q : T_N, (8 • H₁).sizeAt v (gPair q) b₀) ≤ 1 :=
    Finset.prod_le_one fun q _ ↦ hgPair_b₀_le q
  have h_rem_le : H₁.sizeAt v Θ₁ b₀ ^ rem ≤ 1 := pow_le_one' hΘ₁_b₀_le rem
  have ⟨h1234_eq, _⟩ := h_eq_one_of_mul_le
    (mul_le_one' (mul_le_one' (mul_le_one' hG₀_b₀_le hPd_b₀_le) h_prod1_le) h_prod2_le)
    h_rem_le h_prod_sizeAt
  have ⟨h123_eq, h_prod2_eq⟩ := h_eq_one_of_mul_le
    (mul_le_one' (mul_le_one' hG₀_b₀_le hPd_b₀_le) h_prod1_le) h_prod2_le h1234_eq
  have ⟨h12_eq, h_prod1_eq⟩ := h_eq_one_of_mul_le
    (mul_le_one' hG₀_b₀_le hPd_b₀_le) h_prod1_le h123_eq
  have ⟨hG₀_b₀_eq, hPd_b₀_eq⟩ := h_eq_one_of_mul_le hG₀_b₀_le hPd_b₀_le h12_eq
  have hfPair_b₀_eq (q : T_N) : (2 • H₁).sizeAt v (fPair q) b₀ = 1 := by
    by_contra hne
    have hlt : (2 • H₁).sizeAt v (fPair q) b₀ < 1 := lt_of_le_of_ne (hfPair_b₀_le q) hne
    have h_lt_prod : (∏ q' : T_N, (2 • H₁).sizeAt v (fPair q') b₀) < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      exact (mul_le_mul_of_nonneg_left
        (Finset.prod_le_one fun q' _ ↦ hfPair_b₀_le q')
        zero_le).trans_lt (by simpa using hlt)
    exact h_lt_prod.ne h_prod1_eq
  have hgPair_b₀_eq (q : T_N) : (8 • H₁).sizeAt v (gPair q) b₀ = 1 := by
    by_contra hne
    have hlt : (8 • H₁).sizeAt v (gPair q) b₀ < 1 := lt_of_le_of_ne (hgPair_b₀_le q) hne
    have h_lt_prod : (∏ q' : T_N, (8 • H₁).sizeAt v (gPair q') b₀) < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      exact (mul_le_mul_of_nonneg_left
        (Finset.prod_le_one fun q' _ ↦ hgPair_b₀_le q')
        zero_le).trans_lt (by simpa using hlt)
    exact h_lt_prod.ne h_prod2_eq
  have h_pos_unit (q : T_N) : H₁.sizeAt v Θ₁ (b₀ + uTor q) = 1 := by
    have h_neg_coe : ((-uTor q : torsionPoints L) : X → ℂ) = -uRep q := rfl
    have h_eq : (2 • H₁).sizeAt v (fPair q) b₀ =
        H₁.sizeAt v Θ₁ (b₀ + uTor q) * H₁.sizeAt v Θ₁ (b₀ + (-uTor q)) := by
      dsimp only [fPair]
      rw [show 2 • H₁ = H₁ + H₁ from two_smul _ _, sizeAt_mul, Pi.mul_apply, ← h_neg_coe,
        h_amp.isAppellHumbert.sizeAt_thetaShift (uTor q) b₀,
        h_amp.isAppellHumbert.sizeAt_thetaShift (-uTor q) b₀]
    have h_le1 : H₁.sizeAt v Θ₁ (b₀ + uTor q) ≤ 1 :=
      (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := H₁) ⟨h_amp, hΘ₁_mem⟩) _).trans hΘ₁_norm.le
    have h_le2 : H₁.sizeAt v Θ₁ (b₀ + (-uTor q)) ≤ 1 :=
      (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := H₁) ⟨h_amp, hΘ₁_mem⟩) _).trans hΘ₁_norm.le
    exact (h_eq_one_of_mul_le h_le1 h_le2 (h_eq.symm.trans (hfPair_b₀_eq q))).1
  have h_neg2_unit (q : T_N) : H₁.sizeAt v Θ₁ ((-2 : ℤ) • b₀ - uTor q) = 1 := by
    have h_neg_coe : ((-uTor q : torsionPoints L) : X → ℂ) = -uRep q := rfl
    have h_eq : (8 • H₁).sizeAt v (gPair q) b₀ =
        H₁.sizeAt v Θ₁ ((-2 : ℤ) • b₀ + uTor q) * H₁.sizeAt v Θ₁ ((-2 : ℤ) • b₀ - uTor q) := by
      have h_gp : gPair q = fun z ↦ fPair q ((-2 : ℤ) • z) := rfl
      rw [h_gp, show (8 : ℕ) • H₁ = 4 • (2 • H₁) by rw [show (8 : ℕ) = 4 * 2 by rfl, mul_smul],
        sizeAt_comp_neg_two_smul]
      dsimp only [fPair]
      rw [show 2 • H₁ = H₁ + H₁ from two_smul _ _, sizeAt_mul, Pi.mul_apply, ← h_neg_coe,
        h_amp.isAppellHumbert.sizeAt_thetaShift (uTor q) ((-2 : ℤ) • b₀),
        h_amp.isAppellHumbert.sizeAt_thetaShift (-uTor q) ((-2 : ℤ) • b₀), sub_eq_add_neg]
    have h_le1 : H₁.sizeAt v Θ₁ ((-2 : ℤ) • b₀ + uTor q) ≤ 1 :=
      (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := H₁) ⟨h_amp, hΘ₁_mem⟩) _).trans hΘ₁_norm.le
    have h_le2 : H₁.sizeAt v Θ₁ ((-2 : ℤ) • b₀ - uTor q) ≤ 1 :=
      (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := H₁) ⟨h_amp, hΘ₁_mem⟩) _).trans hΘ₁_norm.le
    exact (h_eq_one_of_mul_le h_le1 h_le2 (h_eq.symm.trans (hgPair_b₀_eq q))).2
  refine ⟨K', b₀, hK'_pos, hK'_cop, hb₀_K', hG₀_b₀_eq, hPd_b₀_eq, ?_, ?_⟩
  · intro u
    let q : T_N := QuotientAddGroup.mk u
    have h_diff : (u : X → ℂ) - uRep q ∈ L := by
      have h_in : (-(Quotient.out q : (N • H₁).dualLattice) + u : (N • H₁).dualLattice) ∈ L_sub :=
        QuotientAddGroup.eq.1 (Quotient.out_eq q)
      have h_inL : (-(Quotient.out q : (N • H₁).dualLattice).1 + (u : X → ℂ)) ∈ L := h_in
      simpa [uRep, sub_eq_add_neg, add_comm] using h_inL
    have huL : N • (u : X → ℂ) ∈ L := by
      have h1 : N • (u : X → ℂ) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp u.2
      rwa [h_unim] at h1
    let u_t : torsionPoints L := ⟨(u : X → ℂ), N, hN_ne, huL⟩
    have h_mod : L.mkQ ((b₀ + u_t : torsionPoints L) : X → ℂ) =
        L.mkQ ((b₀ + uTor q : torsionPoints L) : X → ℂ) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change ((b₀ : X → ℂ) + (u : X → ℂ)) - ((b₀ : X → ℂ) + uRep q) ∈ L
      simpa [add_sub_add_left_eq_sub] using h_diff
    have h_sz := factorsThrough_mkQ_of_mem_sizes (v := v) (B := H₁)
      (sizes.of_mem_thetaSpace h_amp hΘ₁_mem) h_mod
    exact h_sz.trans (h_pos_unit q)
  · intro u
    let q : T_N := QuotientAddGroup.mk u
    have h_diff : (u : X → ℂ) - uRep q ∈ L := by
      have h_in : (-(Quotient.out q : (N • H₁).dualLattice) + u : (N • H₁).dualLattice) ∈ L_sub :=
        QuotientAddGroup.eq.1 (Quotient.out_eq q)
      have h_inL : (-(Quotient.out q : (N • H₁).dualLattice).1 + (u : X → ℂ)) ∈ L := h_in
      simpa [uRep, sub_eq_add_neg, add_comm] using h_inL
    have huL : N • (u : X → ℂ) ∈ L := by
      have h1 : N • (u : X → ℂ) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp u.2
      rwa [h_unim] at h1
    let u_t : torsionPoints L := ⟨(u : X → ℂ), N, hN_ne, huL⟩
    have h_mod : L.mkQ (((-2 : ℤ) • b₀ - u_t : torsionPoints L) : X → ℂ) =
        L.mkQ (((-2 : ℤ) • b₀ - uTor q : torsionPoints L) : X → ℂ) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change ((-2 : ℤ) • (b₀ : X → ℂ) - (u : X → ℂ)) - ((-2 : ℤ) • (b₀ : X → ℂ) - uRep q) ∈ L
      have h_eq : ((-2 : ℤ) • (b₀ : X → ℂ) - (u : X → ℂ)) - ((-2 : ℤ) • (b₀ : X → ℂ) - uRep q) =
          -((u : X → ℂ) - uRep q) := by abel
      rw [h_eq]
      exact neg_mem h_diff
    have h_sz := factorsThrough_mkQ_of_mem_sizes (v := v) (B := H₁)
      (sizes.of_mem_thetaSpace h_amp hΘ₁_mem) h_mod
    exact h_sz.trans (h_neg2_unit q)

/-- Column basis extraction over any field `κ`: if the columns of `M : Matrix X J κ` span `X → κ`,
there exists a square column selection `col : X → J` with `(M.submatrix id col).det ≠ 0`. -/
private lemma exists_col_det_ne_zero_of_span_top {X J κ : Type*} [Fintype X] [DecidableEq X]
    [Field κ] (M : Matrix X J κ)
    (hspan : Submodule.span κ (Set.range fun j : J ↦ fun σ : X ↦ M σ j) = ⊤) :
    ∃ col : X → J, (M.submatrix id col).det ≠ 0 := by
  classical
  let v_col : J → (X → κ) := fun j σ ↦ M σ j
  obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent κ (Set.range v_col)
  have ht_eq_top : Submodule.span κ (Set.range ((↑) : t → X → κ)) = ⊤ := by
    rw [Subtype.range_coe, ht_span, hspan]
  let b : Module.Basis t κ (X → κ) := Module.Basis.mk ht_ind ht_eq_top.ge
  let _ : Fintype t := FiniteDimensional.fintypeBasisIndex b
  have h_fcard : Fintype.card t = Fintype.card X := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let e_t : X ≃ t := (Fintype.equivOfCardEq h_fcard).symm
  choose col hcol using fun τ : X ↦ ht_sub (e_t τ).2
  refine ⟨col, ?_⟩
  have h_ind_cols : LinearIndependent κ (fun τ : X ↦ fun σ : X ↦ (M.submatrix id col).transpose τ σ) := by
    have h_eq : (fun τ : X ↦ fun σ : X ↦ (M.submatrix id col).transpose τ σ) =
        (fun τ : X ↦ (e_t τ : X → κ)) := funext fun τ ↦ hcol τ
    rw [h_eq]
    exact ht_ind.comp e_t e_t.injective
  have h_unit_det : IsUnit (M.submatrix id col).transpose.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 h_ind_cols)
  rw [Matrix.det_transpose] at h_unit_det
  exact h_unit_det.ne_zero

/-- **Step 7 helper (`false_of_const_logDeriv_on_dualLattice`):**
if a nonzero tangent vector `v_dir : X → κ` gives the SAME reduced logarithmic derivative `φ₀` on
every `H₁.thetaShift (b₀ + u) Θ₁` (`u ∈ (N • H₁).dualLattice`), then `v_dir` kills the reduced
Jacobian of `T_{b₀}^{(N)} G_τ / T_{b₀}^{(N)} G₀`, contradicting `h_jac`. -/
private lemma false_of_const_logDeriv_on_dualLattice
    {X : Type} [Fintype X] [DecidableEq X]
    {L : Submodule ℤ (X → ℂ)} [IsFullRankLattice L]
    {H₁ : LatticeForm L} {χ₁ : (X → ℂ) → ℂ}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (h_unim : H₁.dualLattice = L)
    (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L)
    {Θ₁ : (X → ℂ) → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁)
    (hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1)
    (s_unit : ℂ)
    {N K' : ℕ} (hN_pos : 0 < N) (hN_cop : p.Coprime N) (hK'_pos : 0 < K')
    {b₀ : torsionPoints L} (hb₀_K' : K' • (b₀ : X → ℂ) ∈ L)
    {G₀ : (X → ℂ) → ℂ} (hG₀_mem : G₀ ∈ (N • H₁).thetaSpace (χ₁ ^ N))
    (hG₀_norm : (N • H₁).thetaNorm (padicPlaceValuation p) G₀ = 1)
    (hG₀_b₀_eq : (N • H₁).sizeAt (padicPlaceValuation p) G₀ b₀ = 1)
    {G : X → (X → ℂ) → ℂ} (hG_mem : ∀ τ, G τ ∈ (N • H₁).thetaSpace (χ₁ ^ N))
    (hG_norm : ∀ τ, (N • H₁).thetaNorm (padicPlaceValuation p) (G τ) ≤ 1)
    (h_pos_unit_all : ∀ u : (N • H₁).dualLattice,
      padicPlaceValuation p (H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁ 0) = 1)
    (h_ldPos_le : ∀ (u : (N • H₁).dualLattice) (σ : X),
      ‖ιₚ (s_unit * deriv (fun t : ℂ ↦ H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁ (Pi.single σ t)) 0 /
        H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁ 0)‖ ≤ 1)
    (h_jac_b₀ : ‖ιₚ (Matrix.of fun τ σ : X ↦
      s_unit * deriv (fun t : ℂ ↦
        (N • H₁).thetaShift (b₀ : X → ℂ) (G τ) (Pi.single σ t) /
          (N • H₁).thetaShift (b₀ : X → ℂ) G₀ (Pi.single σ t)) 0).det‖ = 1)
    (v_dir : X → IsLocalRing.ResidueField (valRingCp p)) (hv_ne : v_dir ≠ 0)
    (φ₀ : IsLocalRing.ResidueField (valRingCp p))
    (hφ_const : ∀ u : (N • H₁).dualLattice,
      ∑ σ : X, v_dir σ * IsLocalRing.residue (valRingCp p)
        ⟨ιₚ (s_unit * deriv (fun t : ℂ ↦ H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁ (Pi.single σ t)) 0 /
          H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁ 0), h_ldPos_le u σ⟩ = φ₀) :
    False := by
  classical
  let v := padicPlaceValuation p
  let κ := IsLocalRing.ResidueField (valRingCp p)
  let res : valRingCp p →+* κ := IsLocalRing.residue (valRingCp p)
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have h_ampN : IsAmpleType (N • H₁) (χ₁ ^ N) := h_amp.nsmul hN_ne
  let dLine (f : (X → ℂ) → ℂ) (σ : X) : ℂ := s_unit * deriv (fun t : ℂ ↦ f (Pi.single σ t)) 0
  have h_diff_line {k : ℕ} {χ : (X → ℂ) → ℂ} {f : (X → ℂ) → ℂ}
      (hf : f ∈ (k • H₁).thetaSpace χ) (σ : X) :
      Differentiable ℂ (fun t : ℂ ↦ f (Pi.single σ t)) :=
    (differentiable_of_mem_thetaSpace hf).comp
      (differentiable_pi.2 fun τ ↦ by
        by_cases h : τ = σ
        · subst h; simp
        · simp [h])
  have h_diff_line1 {χ : (X → ℂ) → ℂ} {f : (X → ℂ) → ℂ}
      (hf : f ∈ H₁.thetaSpace χ) (σ : X) :
      Differentiable ℂ (fun t : ℂ ↦ f (Pi.single σ t)) := by
    simpa [one_smul] using h_diff_line (k := 1) (by simpa [one_smul] using hf) σ
  let f_b₀ : (X → ℂ) → ℂ := H₁.thetaShift (b₀ : X → ℂ) Θ₁
  let χ_b₀ : (X → ℂ) → ℂ := fun l ↦ χ₁ l * H₁.riemannPhase l (b₀ : X → ℂ)
  have hf_b₀_mem : f_b₀ ∈ H₁.thetaSpace χ_b₀ := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem (b₀ : X → ℂ)
  have h_amp_b₀ : IsAmpleType H₁ χ_b₀ := by
    obtain ⟨m, hm, hχm⟩ := h_amp.finite_order
    refine ⟨h_amp.isAppellHumbert.mul_riemannPhase (b₀ : X → ℂ), h_amp.isPosRiemann, m * K',
      mul_ne_zero hm hK'_pos.ne', fun l hl ↦ ?_⟩
    simpa [χ_b₀, mul_pow, pow_mul, pow_right_comm _ m, ← exp_nsmul, hχm l hl, mul_assoc] using
      h_amp.isAppellHumbert.exp_riemannForm_pow_eq_one (L.nsmul_mem hl m) hb₀_K'
  have hG_b₀N : HasGoodReduction (N • H₁) (χ_b₀ ^ N) v (p + 1) :=
    { toIsAmpleType := h_amp_b₀.nsmul hN_ne
      dual_torsion := ⟨N, padicPlaceValuation_natCast_eq_one hN_cop, fun a ha ↦ by
        have h1 : N • a ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp ha; rwa [h_unim] at h1⟩
      val_eq_one := padicPlaceValuation_natCast_eq_one (by simp)
      one_lt := by have := hp.out.two_le; omega
      hasMultiplicativeNorm := h_mult }
  have hf_b₀_norm : H₁.thetaNorm v f_b₀ = 1 := by
    have h_surj : Function.Surjective (fun x : torsionPoints L ↦ x + b₀) :=
      fun y ↦ ⟨y - b₀, sub_add_cancel y b₀⟩
    rw [LatticeForm.thetaNorm,
      show H₁.sizeAt v f_b₀ = fun x ↦ H₁.sizeAt v Θ₁ (x + b₀) from
        funext fun x ↦ h_amp.isAppellHumbert.sizeAt_thetaShift b₀ x]
    rw [h_surj.iSup_comp (H₁.sizeAt v Θ₁)]
    exact hΘ₁_norm
  have hfN_mem : f_b₀ ^ N ∈ (N • H₁).thetaSpace (χ_b₀ ^ N) := thetaSpace.pow hf_b₀_mem N
  have hfN_norm : (N • H₁).thetaNorm v (f_b₀ ^ N) = 1 := by
    rw [thetaNorm_pow, hf_b₀_norm, one_pow]
  let M_N : Submodule v.valuationSubring ((X → ℂ) → ℂ) :=
    Submodule.span v.valuationSubring
      (Set.range fun u : (N • H₁).dualLattice ↦ (N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N))
  have hMN_le_space : M_N ≤ ((N • H₁).thetaSpace (χ_b₀ ^ N)).restrictScalars v.valuationSubring := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact hG_b₀N.thetaShift_mem_of_mem_dualLattice u.2 hfN_mem
  have h_shift_in_MN {F : (X → ℂ) → ℂ} (hF_mem : F ∈ (N • H₁).thetaSpace (χ₁ ^ N))
      (hF_norm : (N • H₁).thetaNorm v F ≤ 1) :
      (N • H₁).thetaShift (b₀ : X → ℂ) F ∈ M_N := by
    have h_chi_eq : (fun l ↦ (χ₁ ^ N) l * (N • H₁).riemannPhase l (b₀ : X → ℂ)) = χ_b₀ ^ N := by
      ext l
      simp only [χ_b₀, Pi.pow_apply, mul_pow, RealComplexForm.riemannPhase]
      congr 1
      have h_rf : (N • H₁).riemannForm l (b₀ : X → ℂ) = N • H₁.riemannForm l (b₀ : X → ℂ) := by
        simp [RealComplexForm.riemannForm, Complex.mul_im, nsmul_eq_mul]
        ring
      rw [h_rf, AddChar.map_nsmul_eq_pow, Circle.coe_pow]
    have h_mem_sh : (N • H₁).thetaShift (b₀ : X → ℂ) F ∈ (N • H₁).thetaSpace (χ_b₀ ^ N) := by
      rw [← h_chi_eq]
      exact h_ampN.isAppellHumbert.thetaShift_mem hF_mem (b₀ : X → ℂ)
    have h_norm_sh : (N • H₁).thetaNorm v ((N • H₁).thetaShift (b₀ : X → ℂ) F) ≤ 1 := by
      have h_surj : Function.Surjective (fun x : torsionPoints L ↦ x + b₀) :=
        fun y ↦ ⟨y - b₀, sub_add_cancel y b₀⟩
      rw [LatticeForm.thetaNorm,
        show (N • H₁).sizeAt v ((N • H₁).thetaShift (b₀ : X → ℂ) F) =
          fun x ↦ (N • H₁).sizeAt v F (x + b₀) from
          funext fun x ↦ h_ampN.isAppellHumbert.sizeAt_thetaShift b₀ x]
      rw [h_surj.iSup_comp ((N • H₁).sizeAt v F)]
      exact hF_norm
    refine hG_b₀N.mem_of_mem_normBall hfN_mem le_rfl hG_b₀N.isAppellHumbert hfN_mem h_mem_sh
      (fun u hu ↦ Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩) ?_
    rw [hG_b₀N.mem_normBall, hfN_norm]
    exact ⟨h_mem_sh, h_norm_sh⟩
  -- Define the `v.valuationSubring`-submodule `S_good` of theta functions satisfying the linear relation,
  -- and prove `M_N ≤ S_good` directly via `Submodule.span_le`!
  let S_good : Submodule v.valuationSubring ((X → ℂ) → ℂ) :=
    { carrier := {F | F ∈ (N • H₁).thetaSpace (χ_b₀ ^ N) ∧
        ∃ (h0 : ‖ιₚ (F 0)‖ ≤ 1) (hd : ∀ σ : X, ‖ιₚ (dLine F σ)‖ ≤ 1),
          ∑ σ : X, v_dir σ * res ⟨ιₚ (dLine F σ), hd σ⟩ = (N : κ) * φ₀ * res ⟨ιₚ (F 0), h0⟩}
      zero_mem' := by
        refine ⟨zero_mem _, ?_⟩
        have h0z : ‖ιₚ ((0 : (X → ℂ) → ℂ) 0)‖ ≤ 1 := by simp
        have hdz : ∀ σ : X, ‖ιₚ (dLine 0 σ)‖ ≤ 1 := fun σ ↦ by
          change ‖ιₚ (s_unit * deriv (fun _ : ℂ ↦ (0 : ℂ)) 0)‖ ≤ 1; simp
        refine ⟨h0z, hdz, ?_⟩
        have hz_val (σ : X) : (⟨ιₚ (dLine 0 σ), hdz σ⟩ : valRingCp p) = 0 := by
          apply Subtype.ext; change ιₚ (s_unit * deriv (fun _ : ℂ ↦ (0 : ℂ)) 0) = 0; simp
        have h0_val : (⟨ιₚ ((0 : (X → ℂ) → ℂ) 0), h0z⟩ : valRingCp p) = 0 := by
          apply Subtype.ext; simp
        simp only [hz_val, h0_val, map_zero, mul_zero, Finset.sum_const_zero]
      add_mem' := by
        rintro F₁ F₂ ⟨hF₁_sp, h10, h1d, h1eq⟩ ⟨hF₂_sp, h20, h2d, h2eq⟩
        refine ⟨add_mem hF₁_sp hF₂_sp, ?_⟩
        have h0 : ‖ιₚ ((F₁ + F₂) 0)‖ ≤ 1 := by
          change ‖ιₚ (F₁ 0 + F₂ 0)‖ ≤ 1
          rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h10 h20)
        have hd_add (σ : X) : dLine (F₁ + F₂) σ = dLine F₁ σ + dLine F₂ σ := by
          dsimp only [dLine]
          change s_unit * deriv (fun t : ℂ ↦ F₁ (Pi.single σ t) + F₂ (Pi.single σ t)) 0 = _
          rw [deriv_fun_add (h_diff_line hF₁_sp σ 0) (h_diff_line hF₂_sp σ 0), mul_add]
        have hd (σ : X) : ‖ιₚ (dLine (F₁ + F₂) σ)‖ ≤ 1 := by
          rw [hd_add σ, map_add]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1d σ) (h2d σ))
        refine ⟨h0, hd, ?_⟩
        have h_lhs : ∑ σ : X, v_dir σ * res ⟨ιₚ (dLine (F₁ + F₂) σ), hd σ⟩ =
            (∑ σ : X, v_dir σ * res ⟨ιₚ (dLine F₁ σ), h1d σ⟩) +
            (∑ σ : X, v_dir σ * res ⟨ιₚ (dLine F₂ σ), h2d σ⟩) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← mul_add, ← map_add res]
          congr 2; apply Subtype.ext; change ιₚ (dLine (F₁ + F₂) σ) = _
          rw [hd_add σ, map_add]; rfl
        have h_rhs : res ⟨ιₚ ((F₁ + F₂) 0), h0⟩ = res ⟨ιₚ (F₁ 0), h10⟩ + res ⟨ιₚ (F₂ 0), h20⟩ := by
          rw [← map_add res]; congr 1; apply Subtype.ext; simp
        rw [h_lhs, h1eq, h2eq, h_rhs, mul_add]
      smul_mem' := by
        rintro c F₁ ⟨hF₁_sp, h10, h1d, h1eq⟩
        refine ⟨Submodule.smul_mem _ (c : ℂ) hF₁_sp, ?_⟩
        have hc_le : ‖ιₚ (c : ℂ)‖ ≤ 1 := (padicPlaceValuation_valRing_mem (c : ℂ)).1 c.2
        have h0 : ‖ιₚ ((c • F₁) 0)‖ ≤ 1 := by
          change ‖ιₚ ((c : ℂ) * F₁ 0)‖ ≤ 1
          rw [map_mul, norm_mul]
          exact (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)).trans (by simpa using h10)
        have hd_smul (σ : X) : dLine (c • F₁) σ = (c : ℂ) * dLine F₁ σ := by
          dsimp only [dLine]
          change s_unit * deriv (fun t : ℂ ↦ (c : ℂ) * F₁ (Pi.single σ t)) 0 = _
          rw [deriv_const_mul _ (h_diff_line hF₁_sp σ 0)]; ring
        have hd (σ : X) : ‖ιₚ (dLine (c • F₁) σ)‖ ≤ 1 := by
          rw [hd_smul σ, map_mul, norm_mul]
          exact (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)).trans (by simpa using h1d σ)
        refine ⟨h0, hd, ?_⟩
        have h_lhs : ∑ σ : X, v_dir σ * res ⟨ιₚ (dLine (c • F₁) σ), hd σ⟩ =
            res ⟨ιₚ (c : ℂ), hc_le⟩ * ∑ σ : X, v_dir σ * res ⟨ιₚ (dLine F₁ σ), h1d σ⟩ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have h1 : res ⟨ιₚ (dLine (c • F₁) σ), hd σ⟩ =
              res ⟨ιₚ (c : ℂ), hc_le⟩ * res ⟨ιₚ (dLine F₁ σ), h1d σ⟩ := by
            rw [← map_mul res]; congr 1; apply Subtype.ext
            change ιₚ (dLine (c • F₁) σ) = _; rw [hd_smul σ, map_mul]; rfl
          rw [h1]; ring
        have h_rhs : res ⟨ιₚ ((c • F₁) 0), h0⟩ =
            res ⟨ιₚ (c : ℂ), hc_le⟩ * res ⟨ιₚ (F₁ 0), h10⟩ := by
          rw [← map_mul res]; congr 1; apply Subtype.ext
          change ιₚ ((c : ℂ) * F₁ 0) = ιₚ (c : ℂ) * ιₚ (F₁ 0)
          exact map_mul ιₚ _ _
        rw [h_lhs, h1eq, h_rhs]; ring }
  have hMN_le_good : M_N ≤ S_good := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    refine ⟨hG_b₀N.thetaShift_mem_of_mem_dualLattice u.2 hfN_mem, ?_⟩
    let g_u : (X → ℂ) → ℂ := H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁
    let ζ_u : ℂ := exp (Real.pi * I * H₁.riemannForm (u : X → ℂ) (b₀ : X → ℂ)) ^ N
    have h_eq_fn : (N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N) = ζ_u • (g_u ^ N) := by
      have h1 : (N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N) = (H₁.thetaShift (u : X → ℂ) f_b₀) ^ N := by
        ext z
        simp only [RealComplexForm.thetaShift_apply, Pi.pow_apply, mul_pow, ← exp_nat_mul,
          latticeForm_nsmul_apply]
        congr 2; ring
      have h2 : H₁.thetaShift (u : X → ℂ) f_b₀ =
          exp (Real.pi * I * H₁.riemannForm (u : X → ℂ) (b₀ : X → ℂ)) • g_u := by
        dsimp only [f_b₀, g_u]
        rw [h_amp.isAppellHumbert.thetaShift_thetaShift (u : X → ℂ) (b₀ : X → ℂ), add_comm]
      rw [h1, h2, smul_pow]
    have hζ_norm : ‖ιₚ ζ_u‖ = 1 := by
      have huL : N • (u : X → ℂ) ∈ L := by
        have h1 : N • (u : X → ℂ) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp u.2
        rwa [h_unim] at h1
      let u_t : torsionPoints L := ⟨(u : X → ℂ), N, hN_ne, huL⟩
      have h1 := h_amp.isAppellHumbert.valuation_exp_riemannForm (v := v) u_t b₀
      change ‖ιₚ (exp (Real.pi * I * H₁.riemannForm (u : X → ℂ) (b₀ : X → ℂ)) ^ N)‖ = 1
      rw [map_pow, norm_pow, padicPlaceValuation_eq_one_iff.1 h1, one_pow]
    have hg_u_0 : ‖ιₚ (g_u 0)‖ = 1 := padicPlaceValuation_eq_one_iff.1 (h_pos_unit_all u)
    have h0 : ‖ιₚ (((N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N)) 0)‖ ≤ 1 := by
      rw [h_eq_fn]
      change ‖ιₚ (ζ_u * g_u 0 ^ N)‖ ≤ 1
      rw [map_mul, norm_mul, hζ_norm, map_pow, norm_pow, hg_u_0, one_pow, mul_one]
    have h_d_eq (σ : X) :
        dLine ((N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N)) σ =
          (N : ℂ) * (dLine g_u σ / g_u 0) * (((N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N)) 0) := by
      have hg_d : DifferentiableAt ℂ (fun t : ℂ ↦ g_u (Pi.single σ t)) 0 :=
        h_diff_line1 (h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem _) σ 0
      have hg_ne : g_u 0 ≠ 0 := fun h0 ↦ by simp [h0] at hg_u_0
      dsimp only [dLine]
      rw [h_eq_fn]
      change s_unit * deriv (fun t : ℂ ↦ ζ_u * g_u (Pi.single σ t) ^ N) 0 =
        (N : ℂ) * (s_unit * deriv (fun t ↦ g_u (Pi.single σ t)) 0 / g_u 0) * (ζ_u * g_u 0 ^ N)
      rw [deriv_const_mul _ (hg_d.fun_pow N), deriv_fun_pow hg_d]
      simp only [Pi.single_zero]
      have h_pow : g_u 0 ^ N = g_u 0 * g_u 0 ^ (N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN_pos, pow_succ, mul_comm]
      rw [h_pow]
      have h_alg (a b c d : ℂ) (ha : a ≠ 0) :
          s_unit * (c * ((N : ℂ) * d * b)) = (N : ℂ) * (s_unit * b / a) * (c * (a * d)) := by
        field_simp [ha]
      exact h_alg (g_u 0) (deriv (fun t ↦ g_u (Pi.single σ t)) 0) ζ_u (g_u 0 ^ (N - 1)) hg_ne
    have h_ld_le (σ : X) : ‖ιₚ (dLine g_u σ / g_u 0)‖ ≤ 1 := h_ldPos_le u σ
    have hd (σ : X) : ‖ιₚ (dLine ((N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N)) σ)‖ ≤ 1 := by
      rw [h_d_eq σ, map_mul, map_mul, norm_mul, norm_mul, map_natCast]
      have h1 : ‖(N : ℂ_[p])‖ * ‖ιₚ (dLine g_u σ / g_u 0)‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one ℂ_[p] N)
          (norm_nonneg _)).trans (by simpa using h_ld_le σ)
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using h0)
    refine ⟨h0, hd, ?_⟩
    have hφ_u : ∑ σ : X, v_dir σ * res ⟨ιₚ (dLine g_u σ / g_u 0), h_ld_le σ⟩ = φ₀ := hφ_const u
    rw [← hφ_u, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h_elt : (⟨ιₚ (dLine ((N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N)) σ), hd σ⟩ : valRingCp p) =
        (N : valRingCp p) * ⟨ιₚ (dLine g_u σ / g_u 0), h_ld_le σ⟩ *
          ⟨ιₚ (((N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N)) 0), h0⟩ := by
      apply Subtype.ext
      change ιₚ (dLine ((N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N)) σ) =
        (N : ℂ_[p]) * ιₚ (dLine g_u σ / g_u 0) * ιₚ (((N • H₁).thetaShift (u : X → ℂ) (f_b₀ ^ N)) 0)
      rw [h_d_eq σ, map_mul, map_mul, map_natCast]
    rw [h_elt, map_mul, map_mul, map_natCast]
    ring
  have hMN_prop : ∀ F ∈ M_N,
      ∃ (h0 : ‖ιₚ (F 0)‖ ≤ 1) (hd : ∀ σ : X, ‖ιₚ (dLine F σ)‖ ≤ 1),
        ∑ σ : X, v_dir σ * res ⟨ιₚ (dLine F σ), hd σ⟩ =
          (N : κ) * φ₀ * res ⟨ιₚ (F 0), h0⟩ :=
    fun F hF ↦ (hMN_le_good hF).2
  let F₀ : (X → ℂ) → ℂ := (N • H₁).thetaShift (b₀ : X → ℂ) G₀
  let F_G (τ : X) : (X → ℂ) → ℂ := (N • H₁).thetaShift (b₀ : X → ℂ) (G τ)
  obtain ⟨hF₀_0, hF₀_d, hF₀_eq⟩ := hMN_prop F₀ (h_shift_in_MN hG₀_mem hG₀_norm.le)
  have hF₀_unit : ‖ιₚ (F₀ 0)‖ = 1 := padicPlaceValuation_eq_one_iff.1 hG₀_b₀_eq
  have hF₀_ne : F₀ 0 ≠ 0 := fun h0 ↦ by simp [h0] at hF₀_unit
  have hF₀_res_ne : res ⟨ιₚ (F₀ 0), hF₀_0⟩ ≠ 0 :=
    ((isUnit_integer_iff_norm_eq_one.2 hF₀_unit).map res).ne_zero
  have hFG_prop (τ : X) := hMN_prop (F_G τ) (h_shift_in_MN (hG_mem τ) (hG_norm τ))
  have h_jac_entry_le (τ σ : X) : ‖ιₚ (dLine (fun z ↦ F_G τ z / F₀ z) σ)‖ ≤ 1 := by
    obtain ⟨hτ0, hτd, -⟩ := hFG_prop τ
    have hFτ_diff := h_diff_line (h_ampN.isAppellHumbert.thetaShift_mem (hG_mem τ) (b₀ : X → ℂ)) σ 0
    have hF₀_diff := h_diff_line (h_ampN.isAppellHumbert.thetaShift_mem hG₀_mem (b₀ : X → ℂ)) σ 0
    have h_eq : dLine (fun z ↦ F_G τ z / F₀ z) σ =
        (dLine (F_G τ) σ * F₀ 0 - F_G τ 0 * dLine F₀ σ) / F₀ 0 ^ 2 := by
      dsimp only [dLine]
      rw [deriv_fun_div hFτ_diff hF₀_diff (by simpa [Pi.single_zero] using hF₀_ne)]
      simp only [Pi.single_zero]; ring
    rw [h_eq, map_div₀, norm_div, map_pow, norm_pow, hF₀_unit, one_pow, div_one, map_sub,
      sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [map_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hτd σ) (norm_nonneg _)).trans (by simpa using hF₀_0)
    · rw [norm_neg, map_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right hτ0 (norm_nonneg _)).trans (by simpa using hF₀_d σ)
  let J_int : Matrix X X (valRingCp p) :=
    Matrix.of fun τ σ ↦ ⟨ιₚ (dLine (fun z ↦ F_G τ z / F₀ z) σ), h_jac_entry_le τ σ⟩
  let J_κ : Matrix X X κ := J_int.map res
  have hJ_kill : J_κ *ᵥ v_dir = 0 := by
    ext τ
    obtain ⟨hτ0, hτd, hτeq⟩ := hFG_prop τ
    have h_eq_mul : res ⟨ιₚ (F₀ 0), hF₀_0⟩ ^ 2 * (J_κ *ᵥ v_dir) τ = 0 := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      have h_term (σ : X) :
          res ⟨ιₚ (F₀ 0), hF₀_0⟩ ^ 2 * (J_κ τ σ * v_dir σ) =
            v_dir σ * res ⟨ιₚ (dLine (F_G τ) σ), hτd σ⟩ * res ⟨ιₚ (F₀ 0), hF₀_0⟩ -
            v_dir σ * res ⟨ιₚ (dLine F₀ σ), hF₀_d σ⟩ * res ⟨ιₚ (F_G τ 0), hτ0⟩ := by
        have hFτ_diff := h_diff_line (h_ampN.isAppellHumbert.thetaShift_mem (hG_mem τ) (b₀ : X → ℂ)) σ 0
        have hF₀_diff := h_diff_line (h_ampN.isAppellHumbert.thetaShift_mem hG₀_mem (b₀ : X → ℂ)) σ 0
        have h_id : dLine (fun z ↦ F_G τ z / F₀ z) σ * F₀ 0 ^ 2 =
            dLine (F_G τ) σ * F₀ 0 - F_G τ 0 * dLine F₀ σ := by
          dsimp only [dLine]
          rw [deriv_fun_div hFτ_diff hF₀_diff (by simpa [Pi.single_zero] using hF₀_ne)]
          simp only [Pi.single_zero]
          have h1 : (deriv (fun t ↦ F_G τ (Pi.single σ t)) 0 * F₀ 0 -
              F_G τ 0 * deriv (fun t ↦ F₀ (Pi.single σ t)) 0) / F₀ 0 ^ 2 * F₀ 0 ^ 2 =
              deriv (fun t ↦ F_G τ (Pi.single σ t)) 0 * F₀ 0 -
              F_G τ 0 * deriv (fun t ↦ F₀ (Pi.single σ t)) 0 :=
            div_mul_cancel₀ _ (pow_ne_zero 2 hF₀_ne)
          linear_combination s_unit * h1
        have h_res_id : res ⟨ιₚ (F₀ 0), hF₀_0⟩ ^ 2 * J_κ τ σ =
            res ⟨ιₚ (dLine (F_G τ) σ), hτd σ⟩ * res ⟨ιₚ (F₀ 0), hF₀_0⟩ -
            res ⟨ιₚ (F_G τ 0), hτ0⟩ * res ⟨ιₚ (dLine F₀ σ), hF₀_d σ⟩ := by
          change res ⟨ιₚ (F₀ 0), hF₀_0⟩ ^ 2 * res (J_int τ σ) = _
          rw [← map_pow res, ← map_mul res, ← map_mul res, ← map_mul res, ← map_sub res]
          congr 1; apply Subtype.ext
          change ιₚ (F₀ 0) ^ 2 * ιₚ (dLine (fun z ↦ F_G τ z / F₀ z) σ) = _
          rw [mul_comm, ← map_pow, ← map_mul, h_id]; simp
        calc res ⟨ιₚ (F₀ 0), hF₀_0⟩ ^ 2 * (J_κ τ σ * v_dir σ)
            = (res ⟨ιₚ (F₀ 0), hF₀_0⟩ ^ 2 * J_κ τ σ) * v_dir σ := by ring
          _ = _ := by rw [h_res_id]; ring
      simp_rw [h_term]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hτeq, hF₀_eq]
      ring
    exact (mul_eq_zero.1 h_eq_mul).resolve_left (pow_ne_zero 2 hF₀_res_ne)
  have hJ_det_unit : IsUnit J_int.det := by
    rw [isUnit_integer_iff_norm_eq_one]
    have h_val : (J_int.det : ℂ_[p]) = ιₚ (Matrix.of fun τ σ : X ↦
        s_unit * deriv (fun t : ℂ ↦ F_G τ (Pi.single σ t) / F₀ (Pi.single σ t)) 0).det := by
      change (valRingCp p).subtype J_int.det = _
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
    rw [h_val]
    exact h_jac_b₀
  have hJ_κ_det : J_κ.det ≠ 0 := by
    rw [show J_κ.det = res J_int.det from (RingHom.map_det res J_int).symm]
    exact (hJ_det_unit.map res).ne_zero
  have hv_zero : v_dir = 0 := by
    have h_mul := congrArg (fun w ↦ J_κ.adjugate *ᵥ w) hJ_kill
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h_mul
    exact (smul_eq_zero.1 h_mul).resolve_left hJ_κ_det
  exact hv_ne hv_zero

private lemma logDeriv_mul_three {a b c a' b' c' s : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    s * (a' * b * c + a * b' * c + a * b * c') / (a * b * c) =
      s * a' / a + s * b' / b + s * c' / c := by
  field_simp [ha, hb, hc]

private lemma logDeriv_sub_ratio {r r' g g' s : ℂ} (hr : r ≠ 0) (hg : g ≠ 0) :
    s * ((r' - r / g * g') * g / g ^ 2) = (r / g) * (s * r' / r - s * g' / g) := by
  field_simp [hr, hg]

private lemma logDeriv_thetaShift_congr
    {X : Type} [Fintype X] [DecidableEq X]
    {L : Submodule ℤ (X → ℂ)} {H₁ : LatticeForm L} {χ₁ : (X → ℂ) → ℂ}
    (hAH : IsAppellHumbert H₁ χ₁) (h_symm : ∀ l ∈ L, χ₁ l ^ 2 = 1)
    {Θ₁ : (X → ℂ) → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁) (s_unit : ℂ)
    {a a' : X → ℂ} (hsub : a - a' ∈ L) (ha'_ne : H₁.thetaShift a' Θ₁ 0 ≠ 0) (σ : X) :
    s_unit * deriv (fun t : ℂ ↦ H₁.thetaShift a Θ₁ (Pi.single σ t)) 0 / H₁.thetaShift a Θ₁ 0 =
      s_unit * deriv (fun t : ℂ ↦ H₁.thetaShift a' Θ₁ (Pi.single σ t)) 0 / H₁.thetaShift a' Θ₁ 0 := by
  let l : X → ℂ := a - a'
  have h_eq_add : a = a' + l := by dsimp only [l]; abel
  have h1 := hAH.thetaShift_thetaShift a' l (f := Θ₁)
  rw [thetaShift_of_mem hΘ₁_mem hsub, map_smul] at h1
  set c_ph : ℂ := (exp (Real.pi * I * H₁.riemannForm a' l))⁻¹ * χ₁ l
  have hc_ne : c_ph ≠ 0 := mul_ne_zero (inv_ne_zero (exp_ne_zero _))
    (fun h0 ↦ by have := h_symm l hsub; simp [h0] at this)
  have h_sh : H₁.thetaShift a Θ₁ = c_ph • H₁.thetaShift a' Θ₁ := by
    rw [h_eq_add]
    have hne_exp := exp_ne_zero (Real.pi * I * H₁.riemannForm a' l)
    calc H₁.thetaShift (a' + l) Θ₁
        = (exp (Real.pi * I * H₁.riemannForm a' l))⁻¹ •
            (exp (Real.pi * I * H₁.riemannForm a' l) • H₁.thetaShift (a' + l) Θ₁) := by
            rw [inv_smul_smul₀ hne_exp]
      _ = _ := by rw [← h1, smul_smul]
  have h_diff : DifferentiableAt ℂ (fun t : ℂ ↦ H₁.thetaShift a' Θ₁ (Pi.single σ t)) 0 :=
    ((differentiable_of_mem_thetaSpace (hAH.thetaShift_mem hΘ₁_mem a')).comp
      (differentiable_pi.2 fun τ ↦ by
        by_cases h : τ = σ
        · subst h; simp
        · simp [h])) 0
  rw [h_sh]
  change s_unit * deriv (fun t : ℂ ↦ c_ph * H₁.thetaShift a' Θ₁ (Pi.single σ t)) 0 /
      (c_ph * H₁.thetaShift a' Θ₁ 0) = _
  rw [deriv_const_mul _ h_diff]
  field_simp [hc_ne, ha'_ne]

private lemma span_cubic_tangent_cols_eq_top
    {X : Type} [Fintype X] [DecidableEq X]
    {A : Type*} [AddCommGroup A] {L_sub : AddSubgroup A}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {N : ℕ} (hN_cop : p.Coprime N) (hN_mem : ∀ u : A, N • u ∈ L_sub)
    (ldPos ldNeg2 : A → X → valRingCp p)
    (h_ldPos_congr : ∀ {u u' : A}, -u' + u ∈ L_sub → ∀ σ : X, ldPos u σ = ldPos u' σ)
    (h_ldNeg2_congr : ∀ {u u' : A}, -u' + u ∈ L_sub → ∀ σ : X, ldNeg2 u σ = ldNeg2 u' σ)
    (M_int : Matrix X ((A ⧸ L_sub) × (A ⧸ L_sub)) (valRingCp p))
    (hM_rel : ∀ qx qy : A ⧸ L_sub, ∃ r_elt : valRingCp p, IsUnit r_elt ∧
      ∀ σ : X, M_int σ (qx, qy) = r_elt *
        (ldPos (Quotient.out qx) σ + ldPos (Quotient.out qy) σ +
          ldNeg2 (Quotient.out qx + Quotient.out qy) σ -
          (2 * ldPos 0 σ + ldNeg2 0 σ)))
    (h_false : ∀ (v_dir : X → IsLocalRing.ResidueField (valRingCp p)), v_dir ≠ 0 →
      ∀ φ₀ : IsLocalRing.ResidueField (valRingCp p),
        (∀ u : A, ∑ σ : X, v_dir σ * IsLocalRing.residue (valRingCp p) (ldPos u σ) = φ₀) →
        False) :
    Submodule.span (IsLocalRing.ResidueField (valRingCp p))
      (Set.range fun xy : (A ⧸ L_sub) × (A ⧸ L_sub) ↦ fun σ : X ↦
        (M_int.map (IsLocalRing.residue (valRingCp p))) σ xy) = ⊤ := by
  let κ := IsLocalRing.ResidueField (valRingCp p)
  let res : valRingCp p →+* κ := IsLocalRing.residue (valRingCp p)
  let M_κ : Matrix X ((A ⧸ L_sub) × (A ⧸ L_sub)) κ := M_int.map res
  by_contra h_ne_top
  obtain ⟨φ_lin, hφ_ne, hφ_zero⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h_ne_top)
  let v_dir : X → κ := fun σ ↦ φ_lin (Pi.single σ 1)
  have hv_ne : v_dir ≠ 0 := by
    intro h0
    apply hφ_ne
    apply LinearMap.ext
    intro w
    have hw : w = ∑ σ : X, w σ • Pi.single σ (1 : κ) := by
      ext τ; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [map_smul, show φ_lin (Pi.single σ 1) = 0 from congrFun h0 σ, smul_zero]
  have hv_kill (xy : (A ⧸ L_sub) × (A ⧸ L_sub)) : ∑ σ : X, v_dir σ * M_κ σ xy = 0 := by
    have h_mem : (fun σ : X ↦ M_κ σ xy) ∈ LinearMap.ker φ_lin :=
      hφ_zero (Submodule.subset_span ⟨xy, rfl⟩)
    rw [LinearMap.mem_ker] at h_mem
    have h_eq : (fun σ : X ↦ M_κ σ xy) = ∑ σ : X, M_κ σ xy • Pi.single σ (1 : κ) := by
      ext τ; simp [Finset.sum_apply, Pi.single_apply]
    rw [h_eq, map_sum] at h_mem
    simp only [map_smul, smul_eq_mul] at h_mem
    rw [← h_mem]
    exact Finset.sum_congr rfl fun σ _ ↦ mul_comm (v_dir σ) (M_κ σ xy)
  let φ_pos (u : A) : κ := ∑ σ : X, v_dir σ * res (ldPos u σ)
  let φ_neg2 (u : A) : κ := ∑ σ : X, v_dir σ * res (ldNeg2 u σ)
  have hφ_pos_congr {u u' : A} (hsub : -u' + u ∈ L_sub) : φ_pos u = φ_pos u' :=
    Finset.sum_congr rfl fun σ _ ↦ by rw [h_ldPos_congr hsub σ]
  have hφ_neg2_congr {u u' : A} (hsub : -u' + u ∈ L_sub) : φ_neg2 u = φ_neg2 u' :=
    Finset.sum_congr rfl fun σ _ ↦ by rw [h_ldNeg2_congr hsub σ]
  have h_rel (x y : A) : φ_pos x + φ_pos y + φ_neg2 (x + y) = 2 * φ_pos 0 + φ_neg2 0 := by
    let qx : A ⧸ L_sub := QuotientAddGroup.mk x
    let qy : A ⧸ L_sub := QuotientAddGroup.mk y
    let x' : A := Quotient.out qx
    let y' : A := Quotient.out qy
    have hx_sub : -x' + x ∈ L_sub := QuotientAddGroup.eq.1 (Quotient.out_eq qx)
    have hy_sub : -y' + y ∈ L_sub := QuotientAddGroup.eq.1 (Quotient.out_eq qy)
    have hxy_sub : -(x' + y') + (x + y) ∈ L_sub := by
      have h_eq : -(x' + y') + (x + y) = (-x' + x) + (-y' + y) := by abel
      rw [h_eq]; exact L_sub.add_mem hx_sub hy_sub
    rw [hφ_pos_congr hx_sub, hφ_pos_congr hy_sub, hφ_neg2_congr hxy_sub]
    obtain ⟨r_elt, hr_unit, hr_eq⟩ := hM_rel qx qy
    have h_kill := hv_kill (qx, qy)
    have h_res_ne : res r_elt ≠ 0 := (hr_unit.map res).ne_zero
    have h_sum_eq : ∑ σ : X, v_dir σ * M_κ σ (qx, qy) =
        res r_elt * (φ_pos x' + φ_pos y' + φ_neg2 (x' + y') - (2 * φ_pos 0 + φ_neg2 0)) := by
      have h_rhs : φ_pos x' + φ_pos y' + φ_neg2 (x' + y') - (2 * φ_pos 0 + φ_neg2 0) =
          ∑ σ : X, v_dir σ * (res (ldPos x' σ) + res (ldPos y' σ) +
            res (ldNeg2 (x' + y') σ) - (2 * res (ldPos 0 σ) + res (ldNeg2 0 σ))) := by
        dsimp only [φ_pos, φ_neg2]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ by ring
      rw [h_rhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have h_m : M_κ σ (qx, qy) =
          res r_elt * (res (ldPos x' σ) + res (ldPos y' σ) +
            res (ldNeg2 (x' + y') σ) - (2 * res (ldPos 0 σ) + res (ldNeg2 0 σ))) := by
        change res (M_int σ (qx, qy)) = _
        rw [hr_eq σ, map_mul, map_sub, map_add, map_add, map_add, map_mul, map_ofNat]
      rw [h_m]; ring
    rw [h_sum_eq] at h_kill
    exact sub_eq_zero.1 ((mul_eq_zero.1 h_kill).resolve_left h_res_ne)
  let ψ (u : A) : κ := φ_pos u - φ_pos 0
  have hψ_eq (u : A) : ψ u = φ_neg2 0 - φ_neg2 u := by
    have h1 := h_rel u 0; rw [add_zero] at h1; dsimp only [ψ]; linear_combination h1
  have hψ_add (x y : A) : ψ (x + y) = ψ x + ψ y := by
    have h1 := h_rel x y; rw [hψ_eq (x + y), hψ_eq x, hψ_eq y]
    have h2 := h_rel x 0; rw [add_zero] at h2
    have h3 := h_rel y 0; rw [add_zero] at h3
    linear_combination -h1 + h2 + h3
  have hψ_nsmul (n : ℕ) (u : A) : ψ (n • u) = (n : κ) * ψ u := by
    induction n with
    | zero => simp [ψ]
    | succ n ih => rw [succ_nsmul, hψ_add, ih, Nat.cast_succ]; ring
  have hφ_const (u : A) : φ_pos u = φ_pos 0 := by
    have hNu : -(0 : A) + N • u ∈ L_sub := by simpa using hN_mem u
    have h_zero : ψ (N • u) = 0 := by dsimp only [ψ]; rw [hφ_pos_congr hNu, sub_self]
    rw [hψ_nsmul] at h_zero
    have hN_unit : IsUnit ((N : valRingCp p)) := by
      rw [isUnit_integer_iff_norm_eq_one]
      exact hN_cop.norm_natCast_eq_one ℂ_[p]
    have hN_ne_κ : (N : κ) ≠ 0 := by
      rw [← map_natCast res N]; exact (hN_unit.map res).ne_zero
    exact sub_eq_zero.1 ((mul_eq_zero.1 h_zero).resolve_left hN_ne_κ)
  exact h_false v_dir hv_ne (φ_pos 0) hφ_const

/-- **Theorem A (Cubic tangent basis from degree-`N` sections with unit Jacobian):**
on ANY principally polarized complex torus `(V / L, H₁, χ₁)` (`V = X → ℂ`) with symmetric multiplier
`χ₁^2 = 1` and multiplicative `p`-adic theta norm at `v = padicPlaceValuation p`, given:
- `Θ₁ ∈ H₁.thetaSpace χ₁` with `H₁.thetaNorm v Θ₁ = 1` and `p`-integral prime-to-`p` 1-jets at scale `s_unit`,
- `N > 0` (`p.Coprime N`) and sections `G₀, G_τ ∈ (N • H₁).thetaSpace (χ₁ ^ N)` with `thetaNorm G₀ = 1`, `thetaNorm (G τ) ≤ 1`,
- `M_d > 0` and `P_deriv ∈ (M_d • H₁).thetaSpace (χ₁ ^ M_d)` with `thetaNorm P_deriv = 1`,
- `q₁ > 0` (`p.Coprime q₁`) and `H_θ ∈ (q₁ • H₁).thetaSpace (χ₁ ^ q₁)` with `thetaNorm H_θ ≤ 1` and `v (H_θ 0) = 1`,
- unit Jacobian of `T_{b₀} G_τ / T_{b₀} G₀` at any prime-to-`p` torsion point `b₀` where `sizeAt G₀ b₀ = 1` and `sizeAt P_deriv b₀ = 1`,

there exist cubic sections `s₀, s_τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3)` (`thetaNorm ≤ 1`,
`‖ιₚ (s₀ 0)‖ = 1`, `s_τ 0 = 0`) whose scaled Jacobian `(s_unit · ∂_σ (s_τ / s₀)(0))` has
`p`-adic unit determinant. -/
theorem exists_cubic_tangent_basis_of_degreeN_unit_jacobian
    {X : Type} [Fintype X] [DecidableEq X]
    {L : Submodule ℤ (X → ℂ)} [IsFullRankLattice L]
    {H₁ : LatticeForm L} {χ₁ : (X → ℂ) → ℂ}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (h_unim : H₁.dualLattice = L)
    (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L)
    (h_symm : ∀ l ∈ L, χ₁ l ^ 2 = 1)
    {Θ₁ : (X → ℂ) → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁)
    (hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1)
    (s_unit : ℂ)
    (h_grad_int : ∀ (a : torsionPoints L) (m : ℕ), p.Coprime m → m • (a : X → ℂ) ∈ L →
      ∀ σ : X, ‖ιₚ (s_unit * deriv (fun t : ℂ ↦ H₁.thetaShift (a : X → ℂ) Θ₁ (Pi.single σ t)) 0)‖ ≤ 1)
    {N M_d q₁ : ℕ} (hN_pos : 0 < N) (hN_cop : p.Coprime N)
    (hMd_pos : 0 < M_d) (hq₁_pos : 0 < q₁) (hq₁_cop : p.Coprime q₁)
    {G₀ : (X → ℂ) → ℂ} (hG₀_mem : G₀ ∈ (N • H₁).thetaSpace (χ₁ ^ N))
    (hG₀_norm : (N • H₁).thetaNorm (padicPlaceValuation p) G₀ = 1)
    {G : X → (X → ℂ) → ℂ} (hG_mem : ∀ τ, G τ ∈ (N • H₁).thetaSpace (χ₁ ^ N))
    (hG_norm : ∀ τ, (N • H₁).thetaNorm (padicPlaceValuation p) (G τ) ≤ 1)
    {P_deriv : (X → ℂ) → ℂ} (hPd_mem : P_deriv ∈ (M_d • H₁).thetaSpace (χ₁ ^ M_d))
    (hPd_norm : (M_d • H₁).thetaNorm (padicPlaceValuation p) P_deriv = 1)
    {H_θ : (X → ℂ) → ℂ} (hHθ_mem : H_θ ∈ (q₁ • H₁).thetaSpace (χ₁ ^ q₁))
    (hHθ_norm : (q₁ • H₁).thetaNorm (padicPlaceValuation p) H_θ ≤ 1)
    (hHθ_zero : padicPlaceValuation p (H_θ 0) = 1)
    (h_jac : ∀ (b₀ : torsionPoints L) (m : ℕ), p.Coprime m → m • (b₀ : X → ℂ) ∈ L →
      (N • H₁).sizeAt (padicPlaceValuation p) G₀ b₀ = 1 →
      (M_d • H₁).sizeAt (padicPlaceValuation p) P_deriv b₀ = 1 →
      ‖ιₚ (Matrix.of fun τ σ : X ↦
        s_unit * deriv (fun t : ℂ ↦
          (N • H₁).thetaShift (b₀ : X → ℂ) (G τ) (Pi.single σ t) /
            (N • H₁).thetaShift (b₀ : X → ℂ) G₀ (Pi.single σ t)) 0).det‖ = 1) :
    ∃ (s₀ : (X → ℂ) → ℂ) (s : X → (X → ℂ) → ℂ),
      s₀ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) ∧
      (3 • H₁).thetaNorm (padicPlaceValuation p) s₀ ≤ 1 ∧
      ‖ιₚ (s₀ 0)‖ = 1 ∧
      (∀ τ : X, s τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) ∧
        (3 • H₁).thetaNorm (padicPlaceValuation p) (s τ) ≤ 1 ∧
        s τ 0 = 0) ∧
      ‖ιₚ (Matrix.of fun τ σ : X ↦
        s_unit * deriv (fun t : ℂ ↦ s τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0).det‖ = 1 := by
  classical
  let v := padicPlaceValuation p
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have h_ampN : IsAmpleType (N • H₁) (χ₁ ^ N) := h_amp.nsmul hN_ne
  have : IsPosRiemann (N • H₁) := h_ampN.isPosRiemann
  let L_sub : AddSubgroup (N • H₁).dualLattice := (L.submoduleOf (N • H₁).dualLattice).toAddSubgroup
  let T_N := (N • H₁).dualLattice ⧸ L_sub
  have : Finite T_N := h_ampN.isAppellHumbert.finite_dualLattice_quotient
  let _ : Fintype T_N := Fintype.ofFinite T_N
  obtain ⟨K', b₀, hK'_pos, hK'_cop, hb₀_K', hG₀_b₀_eq, hPd_b₀_eq, h_pos_unit_all, h_neg2_unit_all⟩ :=
    exists_primeToP_basepoint_unit_all h_unim h_amp h_mult h_symm hΘ₁_mem hΘ₁_norm
      hN_pos hMd_pos hq₁_pos hq₁_cop hG₀_mem hG₀_norm hPd_mem hPd_norm hHθ_mem hHθ_norm hHθ_zero
  -- Step 4: Construct the candidate cubic family `sRaw x y ∈ H(3)` and base `s₀ := sRaw 0 0`.
  let sRaw (x y : (N • H₁).dualLattice) : (X → ℂ) → ℂ :=
    H₁.thetaShift ((b₀ : X → ℂ) + (x : X → ℂ)) Θ₁ *
    H₁.thetaShift ((b₀ : X → ℂ) + (y : X → ℂ)) Θ₁ *
    H₁.thetaShift ((-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ)) Θ₁
  have hsRaw_mem (x y : (N • H₁).dualLattice) : sRaw x y ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) := by
    have h1 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem ((b₀ : X → ℂ) + (x : X → ℂ))
    have h2 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem ((b₀ : X → ℂ) + (y : X → ℂ))
    have h3 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem
      ((-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ))
    have h123 := thetaSpace.mul (thetaSpace.mul h1 h2) h3
    have h_form : H₁ + H₁ + H₁ = 3 • H₁ := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_smul, two_smul, one_smul]
    have h_chi : ((fun l ↦ χ₁ l * H₁.riemannPhase l ((b₀ : X → ℂ) + (x : X → ℂ))) *
        (fun l ↦ χ₁ l * H₁.riemannPhase l ((b₀ : X → ℂ) + (y : X → ℂ)))) *
        (fun l ↦ χ₁ l * H₁.riemannPhase l ((-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ))) =
        χ₁ ^ 3 := by
      ext l
      simp only [Pi.mul_apply, Pi.pow_apply]
      have h_sum_zero : ((b₀ : X → ℂ) + (x : X → ℂ)) + ((b₀ : X → ℂ) + (y : X → ℂ)) +
          ((-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ)) = 0 := by
        rw [neg_smul, two_zsmul]; abel
      have h_ph : H₁.riemannPhase l ((b₀ : X → ℂ) + (x : X → ℂ)) *
          H₁.riemannPhase l ((b₀ : X → ℂ) + (y : X → ℂ)) *
          H₁.riemannPhase l ((-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ)) = 1 := by
        simp only [RealComplexForm.riemannPhase, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
          ← map_add, h_sum_zero, map_zero, AddChar.map_zero_eq_one, Circle.coe_one]
      calc χ₁ l * H₁.riemannPhase l ((b₀ : X → ℂ) + (x : X → ℂ)) *
            (χ₁ l * H₁.riemannPhase l ((b₀ : X → ℂ) + (y : X → ℂ))) *
            (χ₁ l * H₁.riemannPhase l ((-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ)))
          = χ₁ l ^ 3 * (H₁.riemannPhase l ((b₀ : X → ℂ) + (x : X → ℂ)) *
              H₁.riemannPhase l ((b₀ : X → ℂ) + (y : X → ℂ)) *
              H₁.riemannPhase l ((-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ))) := by ring
        _ = χ₁ l ^ 3 := by rw [h_ph, mul_one]
    rwa [h_form, h_chi] at h123
  have hsRaw_norm (x y : (N • H₁).dualLattice) : (3 • H₁).thetaNorm v (sRaw x y) ≤ 1 := by
    rw [LatticeForm.thetaNorm]
    refine ciSup_le fun w ↦ ?_
    have h_form : 3 • H₁ = H₁ + H₁ + H₁ := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_smul, two_smul, one_smul]
    rw [h_form]
    dsimp only [sRaw]
    rw [sizeAt_mul, Pi.mul_apply, sizeAt_mul, Pi.mul_apply]
    have hxL : N • (x : X → ℂ) ∈ L := by
      have h1 : N • (x : X → ℂ) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp x.2; rwa [h_unim] at h1
    have hyL : N • (y : X → ℂ) ∈ L := by
      have h1 : N • (y : X → ℂ) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp y.2; rwa [h_unim] at h1
    let hx_t : torsionPoints L := ⟨(x : X → ℂ), N, hN_ne, hxL⟩
    let hy_t : torsionPoints L := ⟨(y : X → ℂ), N, hN_ne, hyL⟩
    have h_le (a : torsionPoints L) : H₁.sizeAt v (H₁.thetaShift (a : X → ℂ) Θ₁) w ≤ 1 := by
      rw [h_amp.isAppellHumbert.sizeAt_thetaShift a w]
      exact (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := H₁) ⟨h_amp, hΘ₁_mem⟩) _).trans hΘ₁_norm.le
    exact mul_le_one' (mul_le_one' (h_le (b₀ + hx_t)) (h_le (b₀ + hy_t)))
      (h_le ((-2 : ℤ) • b₀ - hx_t - hy_t))
  have hsRaw_zero_unit (x y : (N • H₁).dualLattice) : v (sRaw x y 0) = 1 := by
    change v (H₁.thetaShift ((b₀ : X → ℂ) + (x : X → ℂ)) Θ₁ 0 *
      H₁.thetaShift ((b₀ : X → ℂ) + (y : X → ℂ)) Θ₁ 0 *
      H₁.thetaShift ((-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ)) Θ₁ 0) = 1
    rw [map_mul, map_mul, h_pos_unit_all x, h_pos_unit_all y,
      show (-2 : ℤ) • (b₀ : X → ℂ) - (x : X → ℂ) - (y : X → ℂ) =
        (-2 : ℤ) • (b₀ : X → ℂ) - ((x + y : (N • H₁).dualLattice) : X → ℂ) by
        simp [sub_sub], h_neg2_unit_all (x + y), one_mul, one_mul]
  let s₀ : (X → ℂ) → ℂ := sRaw 0 0
  have hs₀_mem : s₀ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) := hsRaw_mem 0 0
  have hs₀_norm : (3 • H₁).thetaNorm v s₀ ≤ 1 := hsRaw_norm 0 0
  have hs₀_zero : ‖ιₚ (s₀ 0)‖ = 1 := padicPlaceValuation_eq_one_iff.1 (hsRaw_zero_unit 0 0)
  have hs₀_zero_ne : s₀ 0 ≠ 0 := fun h0 ↦ by simp [h0] at hs₀_zero
  let sCand (xy : T_N × T_N) : (X → ℂ) → ℂ :=
    fun z ↦ sRaw (Quotient.out xy.1) (Quotient.out xy.2) z -
      (sRaw (Quotient.out xy.1) (Quotient.out xy.2) 0 / s₀ 0) * s₀ z
  have hsCand_mem (xy : T_N × T_N) : sCand xy ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) :=
    Submodule.sub_mem _ (hsRaw_mem _ _) (Submodule.smul_mem _ _ hs₀_mem)
  have hsCand_norm (xy : T_N × T_N) : (3 • H₁).thetaNorm v (sCand xy) ≤ 1 := by
    have h_ratio_le : v (sRaw (Quotient.out xy.1) (Quotient.out xy.2) 0 / s₀ 0) ≤ 1 := by
      rw [map_div₀, hsRaw_zero_unit, hsRaw_zero_unit, div_one]
    rw [LatticeForm.thetaNorm]
    refine ciSup_le fun w ↦ ?_
    have h_sub : (3 • H₁).sizeAt v (sCand xy) w =
        v ((3 • H₁).thetaShift (w : X → ℂ) (sRaw (Quotient.out xy.1) (Quotient.out xy.2)) 0 -
          (sRaw (Quotient.out xy.1) (Quotient.out xy.2) 0 / s₀ 0) *
            (3 • H₁).thetaShift (w : X → ℂ) s₀ 0) := by
      have h_fun : sCand xy = sRaw (Quotient.out xy.1) (Quotient.out xy.2) -
          (sRaw (Quotient.out xy.1) (Quotient.out xy.2) 0 / s₀ 0) • s₀ := rfl
      simp only [LatticeForm.sizeAt, h_fun, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [h_sub]
    refine (v.map_sub _ _).trans (max_le ?_ ?_)
    · exact (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := 3 • H₁)
        ⟨h_amp.nsmul (by norm_num), hsRaw_mem _ _⟩) w).trans (hsRaw_norm _ _)
    · rw [map_mul]
      exact mul_le_one' h_ratio_le
        ((le_ciSup (bddAbove_of_mem_sizes (v := v) (B := 3 • H₁)
          ⟨h_amp.nsmul (by norm_num), hs₀_mem⟩) w).trans hs₀_norm)
  have hsCand_zero (xy : T_N × T_N) : sCand xy 0 = 0 := by
    dsimp only [sCand]
    rw [div_mul_cancel₀ _ hs₀_zero_ne, sub_self]
  -- Step 5: `p`-integrality of 1-jets of `H₁.thetaShift a Θ₁` at all `a = b₀ + u` and `-2b₀ - u`.
  have hKN_cop : p.Coprime (K' * N) := hK'_cop.mul_right hN_cop
  have hKN_ne : K' * N ≠ 0 := mul_ne_zero hK'_pos.ne' hN_ne
  have h_a_pos_order (u : (N • H₁).dualLattice) :
      (K' * N) • ((b₀ : X → ℂ) + (u : X → ℂ)) ∈ L := by
    have huL : N • (u : X → ℂ) ∈ L := by
      have h1 : N • (u : X → ℂ) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp u.2; rwa [h_unim] at h1
    have h1 : (K' * N) • (b₀ : X → ℂ) = N • (K' • (b₀ : X → ℂ)) := by rw [mul_comm, mul_smul]
    have h2 : (K' * N) • (u : X → ℂ) = K' • (N • (u : X → ℂ)) := by rw [mul_smul]
    rw [smul_add, h1, h2]
    exact add_mem (L.nsmul_mem hb₀_K' N) (L.nsmul_mem huL K')
  have h_a_neg2_order (u : (N • H₁).dualLattice) :
      (K' * N) • ((-2 : ℤ) • (b₀ : X → ℂ) - (u : X → ℂ)) ∈ L := by
    have huL : N • (u : X → ℂ) ∈ L := by
      have h1 : N • (u : X → ℂ) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp u.2; rwa [h_unim] at h1
    have h1 : (K' * N) • ((-2 : ℤ) • (b₀ : X → ℂ)) = (-2 : ℤ) • (N • (K' • (b₀ : X → ℂ))) := by
      rw [smul_comm, mul_comm K' N, mul_smul]
    have h2 : (K' * N) • (u : X → ℂ) = K' • (N • (u : X → ℂ)) := by rw [mul_smul]
    rw [smul_sub, h1, h2]
    exact sub_mem (L.smul_mem (-2 : ℤ) (L.nsmul_mem hb₀_K' N)) (L.nsmul_mem huL K')
  let dLine (f : (X → ℂ) → ℂ) (σ : X) : ℂ := s_unit * deriv (fun t : ℂ ↦ f (Pi.single σ t)) 0
  have h_diff_line {k : ℕ} {χ : (X → ℂ) → ℂ} {f : (X → ℂ) → ℂ}
      (hf : f ∈ (k • H₁).thetaSpace χ) (σ : X) :
      Differentiable ℂ (fun t : ℂ ↦ f (Pi.single σ t)) :=
    (differentiable_of_mem_thetaSpace hf).comp
      (differentiable_pi.2 fun τ ↦ by
        by_cases h : τ = σ
        · subst h; simp
        · simp [h])
  have h_diff_line1 {χ : (X → ℂ) → ℂ} {f : (X → ℂ) → ℂ}
      (hf : f ∈ H₁.thetaSpace χ) (σ : X) :
      Differentiable ℂ (fun t : ℂ ↦ f (Pi.single σ t)) := by
    simpa [one_smul] using h_diff_line (k := 1) (by simpa [one_smul] using hf) σ
  let ldPos (u : (N • H₁).dualLattice) (σ : X) : ℂ :=
    dLine (H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁) σ /
      H₁.thetaShift ((b₀ : X → ℂ) + (u : X → ℂ)) Θ₁ 0
  let ldNeg2 (u : (N • H₁).dualLattice) (σ : X) : ℂ :=
    dLine (H₁.thetaShift ((-2 : ℤ) • (b₀ : X → ℂ) - (u : X → ℂ)) Θ₁) σ /
      H₁.thetaShift ((-2 : ℤ) • (b₀ : X → ℂ) - (u : X → ℂ)) Θ₁ 0
  have h_ldPos_le (u : (N • H₁).dualLattice) (σ : X) : ‖ιₚ (ldPos u σ)‖ ≤ 1 := by
    dsimp only [ldPos]
    rw [map_div₀, norm_div, padicPlaceValuation_eq_one_iff.1 (h_pos_unit_all u), div_one]
    exact h_grad_int ⟨_, K' * N, hKN_ne, h_a_pos_order u⟩ (K' * N) hKN_cop (h_a_pos_order u) σ
  have h_ldNeg2_le (u : (N • H₁).dualLattice) (σ : X) : ‖ιₚ (ldNeg2 u σ)‖ ≤ 1 := by
    dsimp only [ldNeg2]
    rw [map_div₀, norm_div, padicPlaceValuation_eq_one_iff.1 (h_neg2_unit_all u), div_one]
    exact h_grad_int ⟨_, K' * N, hKN_ne, h_a_neg2_order u⟩ (K' * N) hKN_cop (h_a_neg2_order u) σ
  have h_ld_congr {a a' : X → ℂ} (hsub : a - a' ∈ L) (ha'_ne : H₁.thetaShift a' Θ₁ 0 ≠ 0) (σ : X) :
      dLine (H₁.thetaShift a Θ₁) σ / H₁.thetaShift a Θ₁ 0 =
        dLine (H₁.thetaShift a' Θ₁) σ / H₁.thetaShift a' Θ₁ 0 :=
    logDeriv_thetaShift_congr h_amp.isAppellHumbert h_symm hΘ₁_mem s_unit hsub ha'_ne σ
  have h_sCand_deriv (xy : T_N × T_N) (σ : X) :
      dLine (fun z ↦ sCand xy z / s₀ z) σ =
        (sRaw (Quotient.out xy.1) (Quotient.out xy.2) 0 / s₀ 0) *
          (ldPos (Quotient.out xy.1) σ + ldPos (Quotient.out xy.2) σ +
            ldNeg2 (Quotient.out xy.1 + Quotient.out xy.2) σ -
            (2 * ldPos 0 σ + ldNeg2 0 σ)) := by
    let x := Quotient.out xy.1
    let y := Quotient.out xy.2
    have h_d_raw (a b : (N • H₁).dualLattice) :
        dLine (sRaw a b) σ / sRaw a b 0 = ldPos a σ + ldPos b σ + ldNeg2 (a + b) σ := by
      let f1 := H₁.thetaShift ((b₀ : X → ℂ) + (a : X → ℂ)) Θ₁
      let f2 := H₁.thetaShift ((b₀ : X → ℂ) + (b : X → ℂ)) Θ₁
      let f3 := H₁.thetaShift ((-2 : ℤ) • (b₀ : X → ℂ) - ((a + b : (N • H₁).dualLattice) : X → ℂ)) Θ₁
      have hf1_d : DifferentiableAt ℂ (fun t : ℂ ↦ f1 (Pi.single σ t)) 0 :=
        h_diff_line1 (h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem _) σ 0
      have hf2_d : DifferentiableAt ℂ (fun t : ℂ ↦ f2 (Pi.single σ t)) 0 :=
        h_diff_line1 (h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem _) σ 0
      have hf3_d : DifferentiableAt ℂ (fun t : ℂ ↦ f3 (Pi.single σ t)) 0 :=
        h_diff_line1 (h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem _) σ 0
      have hf1_ne : f1 0 ≠ 0 := fun h0 ↦ by
        have := padicPlaceValuation_eq_one_iff.1 (h_pos_unit_all a)
        rw [show H₁.thetaShift ((b₀ : X → ℂ) + (a : X → ℂ)) Θ₁ 0 = f1 0 from rfl, h0, map_zero,
          norm_zero] at this
        exact zero_ne_one this
      have hf2_ne : f2 0 ≠ 0 := fun h0 ↦ by
        have := padicPlaceValuation_eq_one_iff.1 (h_pos_unit_all b)
        rw [show H₁.thetaShift ((b₀ : X → ℂ) + (b : X → ℂ)) Θ₁ 0 = f2 0 from rfl, h0, map_zero,
          norm_zero] at this
        exact zero_ne_one this
      have hf3_ne : f3 0 ≠ 0 := fun h0 ↦ by
        have := padicPlaceValuation_eq_one_iff.1 (h_neg2_unit_all (a + b))
        rw [show H₁.thetaShift ((-2 : ℤ) • (b₀ : X → ℂ) - ((a + b : (N • H₁).dualLattice) : X → ℂ)) Θ₁ 0 =
          f3 0 from rfl, h0, map_zero, norm_zero] at this
        exact zero_ne_one this
      have h_eq_fn : (fun t : ℂ ↦ sRaw a b (Pi.single σ t)) =
          fun t : ℂ ↦ f1 (Pi.single σ t) * f2 (Pi.single σ t) * f3 (Pi.single σ t) := by
        funext t
        change H₁.thetaShift ((b₀ : X → ℂ) + (a : X → ℂ)) Θ₁ (Pi.single σ t) *
            H₁.thetaShift ((b₀ : X → ℂ) + (b : X → ℂ)) Θ₁ (Pi.single σ t) *
            H₁.thetaShift ((-2 : ℤ) • (b₀ : X → ℂ) - (a : X → ℂ) - (b : X → ℂ)) Θ₁ (Pi.single σ t) = _
        have h_sub : (-2 : ℤ) • (b₀ : X → ℂ) - (a : X → ℂ) - (b : X → ℂ) =
            (-2 : ℤ) • (b₀ : X → ℂ) - ((a + b : (N • H₁).dualLattice) : X → ℂ) := by
          simp [sub_sub]
        rw [h_sub]
      have h_val0 : sRaw a b 0 = f1 0 * f2 0 * f3 0 := by
        simpa [Pi.single_zero] using congrFun h_eq_fn 0
      have h_der : deriv (fun t : ℂ ↦ sRaw a b (Pi.single σ t)) 0 =
          deriv (fun t : ℂ ↦ f1 (Pi.single σ t)) 0 * f2 0 * f3 0 +
          f1 0 * deriv (fun t : ℂ ↦ f2 (Pi.single σ t)) 0 * f3 0 +
          f1 0 * f2 0 * deriv (fun t : ℂ ↦ f3 (Pi.single σ t)) 0 := by
        rw [h_eq_fn]
        have h12 := deriv_fun_mul (hf1_d.fun_mul hf2_d) hf3_d
        have h1 := deriv_fun_mul hf1_d hf2_d
        simp only [Pi.single_zero] at h12 h1
        rw [h12, h1]; ring
      dsimp only [dLine, ldPos, ldNeg2]
      rw [h_der, h_val0]
      exact logDeriv_mul_three hf1_ne hf2_ne hf3_ne
    have hsRaw_d : DifferentiableAt ℂ (fun t : ℂ ↦ sRaw x y (Pi.single σ t)) 0 :=
      h_diff_line (hsRaw_mem x y) σ 0
    have hs₀_d : DifferentiableAt ℂ (fun t : ℂ ↦ s₀ (Pi.single σ t)) 0 :=
      h_diff_line hs₀_mem σ 0
    have hsCand_d : DifferentiableAt ℂ (fun t : ℂ ↦ sCand xy (Pi.single σ t)) 0 :=
      h_diff_line (hsCand_mem xy) σ 0
    have hsRaw_ne : sRaw x y 0 ≠ 0 := fun h0 ↦ by
      have := padicPlaceValuation_eq_one_iff.1 (hsRaw_zero_unit x y); simp [h0] at this
    dsimp only [dLine]
    rw [deriv_fun_div hsCand_d hs₀_d (by simpa [Pi.single_zero] using hs₀_zero_ne)]
    simp only [Pi.single_zero, hsCand_zero xy, zero_mul, sub_zero]
    have h_d_cand : deriv (fun t : ℂ ↦ sCand xy (Pi.single σ t)) 0 =
        deriv (fun t : ℂ ↦ sRaw x y (Pi.single σ t)) 0 -
        (sRaw x y 0 / s₀ 0) * deriv (fun t : ℂ ↦ s₀ (Pi.single σ t)) 0 := by
      change deriv (fun t : ℂ ↦ sRaw x y (Pi.single σ t) - (sRaw x y 0 / s₀ 0) * s₀ (Pi.single σ t)) 0 = _
      rw [deriv_fun_sub hsRaw_d (hs₀_d.const_mul _), deriv_const_mul _ hs₀_d]
    rw [h_d_cand]
    have h_eq1 := h_d_raw x y
    have h_eq0 := h_d_raw 0 0
    dsimp only [dLine] at h_eq1 h_eq0
    rw [logDeriv_sub_ratio hsRaw_ne hs₀_zero_ne, h_eq1, show s₀ = sRaw 0 0 from rfl, h_eq0, add_zero]
    ring
  have h_sCand_deriv_le (xy : T_N × T_N) (σ : X) :
      ‖ιₚ (dLine (fun z ↦ sCand xy z / s₀ z) σ)‖ ≤ 1 := by
    rw [h_sCand_deriv, map_mul, norm_mul]
    have h_r : ‖ιₚ (sRaw (Quotient.out xy.1) (Quotient.out xy.2) 0 / s₀ 0)‖ = 1 := by
      rw [map_div₀, norm_div, padicPlaceValuation_eq_one_iff.1 (hsRaw_zero_unit _ _), hs₀_zero, div_one]
    rw [h_r, one_mul]
    have h_mem : ιₚ (ldPos (Quotient.out xy.1) σ + ldPos (Quotient.out xy.2) σ +
        ldNeg2 (Quotient.out xy.1 + Quotient.out xy.2) σ -
        (2 * ldPos 0 σ + ldNeg2 0 σ)) ∈ valRingCp p := by
      simp only [map_sub, map_add, map_mul, map_ofNat]
      exact sub_mem (add_mem (add_mem (h_ldPos_le _ σ) (h_ldPos_le _ σ)) (h_ldNeg2_le _ σ))
        (add_mem (mul_mem (natCast_mem (valRingCp p) 2) (h_ldPos_le 0 σ)) (h_ldNeg2_le 0 σ))
    exact h_mem
  -- Step 6: Reduced matrix `M_κ` over `κ = ResidueField (valRingCp p)` has full column span `⊤`.
  let κ := IsLocalRing.ResidueField (valRingCp p)
  let res : valRingCp p →+* κ := IsLocalRing.residue (valRingCp p)
  let M_int : Matrix X (T_N × T_N) (valRingCp p) :=
    Matrix.of fun σ xy ↦ ⟨ιₚ (dLine (fun z ↦ sCand xy z / s₀ z) σ), h_sCand_deriv_le xy σ⟩
  let M_κ : Matrix X (T_N × T_N) κ := M_int.map res
  have h_span_top : Submodule.span κ (Set.range fun xy : T_N × T_N ↦ fun σ : X ↦ M_κ σ xy) = ⊤ := by
    refine span_cubic_tangent_cols_eq_top (L_sub := L_sub) hN_cop
      (fun u ↦ by
        change ((N • u : (N • H₁).dualLattice) : X → ℂ) ∈ L
        rw [AddSubgroupClass.coe_nsmul]
        have h1 : N • (u : X → ℂ) ∈ H₁.dualLattice := mem_dualLattice_nsmul.mp u.2
        rwa [h_unim] at h1)
      (fun u σ ↦ ⟨ιₚ (ldPos u σ), h_ldPos_le u σ⟩)
      (fun u σ ↦ ⟨ιₚ (ldNeg2 u σ), h_ldNeg2_le u σ⟩)
      (fun {u u'} hsub σ ↦ Subtype.ext (congrArg ιₚ (h_ld_congr (by
        have hsubL : -(u' : X → ℂ) + (u : X → ℂ) ∈ L := hsub
        have h_eq : ((b₀ : X → ℂ) + (u : X → ℂ)) - ((b₀ : X → ℂ) + (u' : X → ℂ)) =
            -(u' : X → ℂ) + (u : X → ℂ) := by abel
        rw [h_eq]; exact hsubL)
        (fun h0 ↦ by
          have := padicPlaceValuation_eq_one_iff.1 (h_pos_unit_all u')
          rw [h0] at this; simp at this) σ)))
      (fun {u u'} hsub σ ↦ Subtype.ext (congrArg ιₚ (h_ld_congr (by
        have hsubL : -(u' : X → ℂ) + (u : X → ℂ) ∈ L := hsub
        have h_eq : ((-2 : ℤ) • (b₀ : X → ℂ) - (u : X → ℂ)) - ((-2 : ℤ) • (b₀ : X → ℂ) - (u' : X → ℂ)) =
            -(-(u' : X → ℂ) + (u : X → ℂ)) := by abel
        rw [h_eq]; exact neg_mem hsubL)
        (fun h0 ↦ by
          have := padicPlaceValuation_eq_one_iff.1 (h_neg2_unit_all u')
          rw [h0] at this; simp at this) σ)))
      M_int
      (fun qx qy ↦ by
        let x' := Quotient.out qx
        let y' := Quotient.out qy
        have hr_norm : ‖ιₚ (sRaw x' y' 0 / s₀ 0)‖ = 1 := by
          rw [map_div₀, norm_div, padicPlaceValuation_eq_one_iff.1 (hsRaw_zero_unit x' y'), hs₀_zero, div_one]
        refine ⟨⟨ιₚ (sRaw x' y' 0 / s₀ 0), hr_norm.le⟩, isUnit_integer_iff_norm_eq_one.2 hr_norm, fun σ ↦ ?_⟩
        apply Subtype.ext
        change ιₚ (dLine (fun z ↦ sCand (qx, qy) z / s₀ z) σ) =
          ιₚ (sRaw x' y' 0 / s₀ 0) * (ιₚ (ldPos x' σ) + ιₚ (ldPos y' σ) +
            ιₚ (ldNeg2 (x' + y') σ) - (2 * ιₚ (ldPos 0 σ) + ιₚ (ldNeg2 0 σ)))
        rw [h_sCand_deriv (qx, qy) σ]
        simp only [map_mul, map_sub, map_add, map_ofNat]
        rfl)
      (fun v_dir hv_ne φ₀ hφ_const ↦
        false_of_const_logDeriv_on_dualLattice h_unim h_amp h_mult hΘ₁_mem hΘ₁_norm s_unit
          hN_pos hN_cop hK'_pos hb₀_K' hG₀_mem hG₀_norm hG₀_b₀_eq hG_mem hG_norm h_pos_unit_all
          h_ldPos_le (h_jac b₀ K' hK'_cop hb₀_K' hG₀_b₀_eq hPd_b₀_eq) v_dir hv_ne φ₀ hφ_const)
  obtain ⟨col, hcol_det⟩ := exists_col_det_ne_zero_of_span_top M_κ h_span_top
  refine ⟨s₀, fun τ ↦ sCand (col τ), hs₀_mem, hs₀_norm, hs₀_zero,
    fun τ ↦ ⟨hsCand_mem (col τ), hsCand_norm (col τ), hsCand_zero (col τ)⟩, ?_⟩
  let A_int : Matrix X X (valRingCp p) := (M_int.submatrix id col).transpose
  have hA_res : res A_int.det ≠ 0 := by
    rw [RingHom.map_det]
    have h_map : res.mapMatrix A_int = (M_κ.submatrix id col).transpose := by
      ext τ σ; rfl
    rw [h_map, Matrix.det_transpose]
    exact hcol_det
  have hA_unit : IsUnit A_int.det :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (R := valRingCp p) A_int.det).1 hA_res
  rw [isUnit_integer_iff_norm_eq_one] at hA_unit
  have hA_val : (A_int.det : ℂ_[p]) = ιₚ (Matrix.of fun τ σ : X ↦
      s_unit * deriv (fun t : ℂ ↦ sCand (col τ) (Pi.single σ t) / s₀ (Pi.single σ t)) 0).det := by
    change (valRingCp p).subtype A_int.det = _
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
  rwa [← hA_val]

end TheoremA

/-! ### Theorem B: Degree-`3 * q₁` sections with unit Jacobian for `k = ℚ` prime ideals `𝔮` -/

section TheoremB

open Complex ComplexConjugate NNReal ThetaTori ThetaTori.LatticeForm Submodule Matrix
open scoped NumberField nonZeroDivisors

private lemma phi_zeta_injective_rat' (P : Parameters ℚ) (s : ℕ) :
    Function.Injective fun σ : P.Φ s ↦ Φ σ (P.ζ s) := fun _ _ h_eq ↦
  P.eq_of_phi_eq_of_isPrimitiveRoot (s := s) (P.isPrimitiveRoot_zeta (s := s))
    (Subsingleton.elim _ _) h_eq

private lemma card_phi_le_q₁ (P : Parameters ℚ) (s : ℕ) :
    Fintype.card (P.Φ s) ≤ P.q₁ s := by
  classical
  let poly : Polynomial ℂ := Polynomial.X ^ P.q₁ s - 1
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval 0) h0
    simp [poly, zero_pow (NeZero.ne (P.q₁ s))] at h1
  have hmem (σ : P.Φ s) : Φ σ (P.ζ s) ∈ poly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simp [poly, ← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one]
  have h1 : Fintype.card (P.Φ s) ≤ poly.roots.toFinset.card := by
    have h_card := Finset.card_image_of_injective (Finset.univ : Finset (P.Φ s))
      (phi_zeta_injective_rat' P s)
    rw [Finset.card_univ] at h_card
    rw [← h_card]
    refine Finset.card_le_card ?_
    intro z hz
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hz
    exact hmem σ
  have h2 : poly.roots.toFinset.card ≤ poly.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' poly)
  have hdeg : poly.natDegree = P.q₁ s := by
    simpa [poly] using Polynomial.natDegree_X_pow_sub_C (R := ℂ) (n := P.q₁ s) (a := 1)
  exact h1.trans (h2.trans_eq hdeg)

private lemma norm_det_vandermonde_zeta_eq_one (P : Parameters ℚ) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p] (hp_q₁ : ¬ p ∣ P.q₁ s) :
    ‖ιₚ (Matrix.of fun τ σ : P.Φ s ↦
      P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))).det‖ = 1 := by
  let e : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  let v : Fin (Fintype.card (P.Φ s)) → ℂ := fun j ↦ conj (Φ (e.symm j) (P.ζ s))
  have hv_inj : Function.Injective v := fun i j hij ↦ e.symm.injective <|
    phi_zeta_injective_rat' P s ((starRingEnd ℂ).injective hij)
  let J : Matrix (P.Φ s) (P.Φ s) ℂ := Matrix.of fun τ σ : P.Φ s ↦
    P.periodFactor s * conj (Φ σ (P.ζ s ^ (e τ).val))
  have hJ_det : J.det = P.periodFactor s ^ Fintype.card (P.Φ s) * (Matrix.vandermonde v).det := by
    have h_sub : J.submatrix e.symm e.symm = P.periodFactor s • (Matrix.vandermonde v).transpose := by
      ext i j
      simp [J, Matrix.vandermonde, v, map_pow]
    rw [← Matrix.det_submatrix_equiv_self e.symm J, h_sub, Matrix.det_smul, Matrix.det_transpose,
      Fintype.card_fin]
  have h_van : (Matrix.vandermonde v).det =
      ∏ i : Fin (Fintype.card (P.Φ s)), ∏ j ∈ Finset.Ioi i, (v j - v i) :=
    Matrix.det_vandermonde v
  change ‖ιₚ J.det‖ = 1
  rw [hJ_det, h_van, map_mul, map_pow, map_prod, norm_mul, norm_pow,
    P.norm_iota_periodFactor_eq_one s hp_q₁, one_pow, one_mul, norm_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [map_prod, norm_prod]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hij : v j ≠ v i := fun heq ↦ (Finset.mem_Ioi.1 hj).ne' (hv_inj heq)
  have hv_pow (k : Fin (Fintype.card (P.Φ s))) : v k ^ P.q₁ s = 1 := by
    simp only [v, ← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one, map_one]
  have hvi_ne : v i ≠ 0 := fun h0 ↦ by
    have := hv_pow i; rw [h0, zero_pow (NeZero.ne _)] at this; exact zero_ne_one this
  let ζ' : ℂ := v j * (v i)⁻¹
  have hζ'_ne : ζ' ≠ 1 := fun h1 ↦ hij (by
    have := congrArg (· * v i) h1
    simpa [ζ', inv_mul_cancel_right₀ hvi_ne] using this)
  have hζ'_pow : ζ' ^ P.q₁ s = 1 := by simp [ζ', mul_pow, inv_pow, hv_pow j, hv_pow i]
  have h_norm_int (z : ℂ) (hz : z ^ P.q₁ s = 1) : ‖ιₚ z‖ = 1 := by
    have h1 : ‖ιₚ z‖ ^ P.q₁ s = 1 := by rw [← norm_pow, ← map_pow, hz, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 h1
  have h_sub_le : ‖ιₚ (1 - ζ')‖ ≤ 1 := by
    rw [map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by
      rw [map_one, norm_one, norm_neg, h_norm_int ζ' hζ'_pow]; exact max_le le_rfl le_rfl)
  have h_geom_sum : ∑ r ∈ Finset.range (P.q₁ s), ζ' ^ r = 0 := by
    have h1 := geom_sum_mul ζ' (P.q₁ s)
    rw [hζ'_pow, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hζ'_ne)
  have h_q₁_fac : (P.q₁ s : ℂ) =
      (1 - ζ') * ∑ r ∈ Finset.range (P.q₁ s), ∑ t ∈ Finset.range r, ζ' ^ t := by
    have h1 : (P.q₁ s : ℂ) = ∑ r ∈ Finset.range (P.q₁ s), (1 - ζ' ^ r) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        h_geom_sum, sub_zero]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h2 := mul_geom_sum ζ' r
    linear_combination h2
  have h_sum_le : ‖ιₚ (∑ r ∈ Finset.range (P.q₁ s), ∑ t ∈ Finset.range r, ζ' ^ t)‖ ≤ 1 := by
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun r _ ↦ ?_
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ ↦ ?_
    rw [map_pow, norm_pow, h_norm_int ζ' hζ'_pow, one_pow]
  have h_q₁_norm : ‖ιₚ (P.q₁ s : ℂ)‖ = 1 := by
    rw [map_natCast]
    exact (hp.out.coprime_iff_not_dvd.2 hp_q₁).norm_natCast_eq_one ℂ_[p]
  have h_1_sub_norm : ‖ιₚ (1 - ζ')‖ = 1 := by
    have h_eq := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) h_q₁_fac
    rw [h_q₁_norm, map_mul, norm_mul] at h_eq
    refine le_antisymm h_sub_le ?_
    by_contra hlt
    push Not at hlt
    have h_prod_lt : ‖ιₚ (1 - ζ')‖ * ‖ιₚ (∑ r ∈ Finset.range (P.q₁ s), ∑ t ∈ Finset.range r, ζ' ^ t)‖ < 1 :=
      (mul_le_mul_of_nonneg_left h_sum_le (norm_nonneg _)).trans_lt (by simpa using hlt)
    exact h_prod_lt.ne h_eq.symm
  have h_diff : v j - v i = -(v i * (1 - ζ')) := by
    dsimp only [ζ']; field_simp [hvi_ne]; ring
  rw [h_diff, map_neg, norm_neg, map_mul, norm_mul, h_norm_int (v i) (hv_pow i), h_1_sub_norm, mul_one]

/-- Degree-4 entire section `D_{C'} = θ⁴ + 3 σ⁴ - a₁ θ G` on a CM elliptic curve `C'`.
Off `t + Λ`, `D_{C'}(w) = C'.translatedY'(w) · C'.θ(w)^4`, and `D_{C'}(0) = 1`. -/
def cmDerivSection {d : ℕ} (C' : CMLattice d) : ℂ → ℂ :=
  fun w ↦ C'.θ w ^ 4 + 3 * C'.σ w ^ 4 - C'.a₁ * C'.θ w * C'.translatedYThetaCube w

private lemma cmDerivSection_eq_monomials {d : ℕ} (C' : CMLattice d) :
    cmDerivSection C' =
      C'.monomialSection (4, 0, 0) + (3 : ℂ) • C'.monomialSection (0, 2, 0) -
        C'.a₁ • C'.monomialSection (1, 0, 1) := by
  ext w
  simp only [cmDerivSection, CMLattice.monomialSection, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Pi.mul_apply, Pi.pow_apply, smul_eq_mul, pow_zero, pow_one, one_mul, mul_one]
  ring

private lemma cmDerivSection_mem {d : ℕ} (C' : CMLattice d) :
    cmDerivSection C' ∈ C'.sections 4 := by
  rw [cmDerivSection_eq_monomials]
  have h1 : C'.monomialSection (4, 0, 0) ∈ C'.sections 4 := C'.monomialSection_mem (4, 0, 0)
  have h2 : C'.monomialSection (0, 2, 0) ∈ C'.sections 4 := C'.monomialSection_mem (0, 2, 0)
  have h3 : C'.monomialSection (1, 0, 1) ∈ C'.sections 4 := C'.monomialSection_mem (1, 0, 1)
  exact Submodule.sub_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
    (Submodule.smul_mem _ _ h3)

private lemma cmDerivSection_zero {d : ℕ} (C' : CMLattice d) : cmDerivSection C' 0 = 1 := by
  have hY : C'.translatedYThetaCube 0 = 0 := by
    rw [C'.translatedYThetaCube_eq_translatedY_mul_theta_cube (by simpa using C'.t_notMem)]
    simp [CMLattice.translatedY_zero]
  simp [cmDerivSection, hY]

private lemma hasIntegralValues_cmDerivSection {d p : ℕ} [PrimeSevenModEight d]
    [Fact p.Prime] [PadicPlace p] (C' : CMLattice d) :
    C'.HasIntegralValues (p := p) 4 (cmDerivSection C') := by
  intro u hu
  have h1 := C'.hasIntegralValues_monomialSection (p := p) (4, 0, 0) u hu
  have h2 := C'.hasIntegralValues_monomialSection (p := p) (0, 2, 0) u hu
  have h3 := C'.hasIntegralValues_monomialSection (p := p) (1, 0, 1) u hu
  have h_eq : C'.torsionValue 4 (cmDerivSection C') u =
      C'.torsionValue 4 (C'.monomialSection (4, 0, 0)) u +
        3 * C'.torsionValue 4 (C'.monomialSection (0, 2, 0)) u -
        C'.a₁ * C'.torsionValue 4 (C'.monomialSection (1, 0, 1)) u := by
    simp only [CMLattice.torsionValue, CMLattice.twistedTranslate, cmDerivSection_eq_monomials,
      map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h_eq, map_sub, map_add, map_mul, map_mul, map_ofNat, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (by simpa using IsUltrametricDist.norm_natCast_le_one ℂ_[p] 3)
      (norm_nonneg _)).trans (by simpa using h2)
  · rw [norm_neg, norm_mul]
    exact (mul_le_mul_of_nonneg_right (C'.norm_a₁_le_one (p := p)) (norm_nonneg _)).trans
      (by simpa using h3)

private lemma cmDerivSection_eq_deriv_translatedY_mul {d : ℕ} (C' : CMLattice d)
    {w : ℂ} (hw : w + C'.t ∉ C'.Λ) :
    cmDerivSection C' w = deriv C'.translatedY w * C'.θ w ^ 4 := by
  have h_sig4 : C'.σ w ^ 4 = C'.translatedX w ^ 2 * C'.θ w ^ 4 := by
    rw [show C'.σ w ^ 4 = (C'.σ w ^ 2) ^ 2 by ring,
      C'.sigma_sq_eq_translatedX_mul_theta_sq hw]
    ring
  rw [cmDerivSection, h_sig4, C'.translatedYThetaCube_eq_translatedY_mul_theta_cube hw,
    C'.deriv_translatedY_eq hw]
  ring

/-- Constructs the CM elliptic curve `C' : CMLattice P.d` and scale `u : ℂˣ` corresponding to a
prime ideal `𝔮 ⊆ 𝓞 P.F` with `𝔮 * starIdeal 𝔮 = (q)`, proving:
1. `C'.Λ = u • 𝔮`,
2. `C'.area = ‖u‖² · q · √d / 2`,
3. `‖ιₚ (u / P.cmPeriod)‖ = 1` for every prime `p ≠ q`,
4. `u * ∑ τ, Φ τ x * conj (Φ τ y) ∈ C'.Λ` whenever `finiteImage id x ∈ I_q · Ô` and
   `finiteImage id y ∈ Ô`. -/
private lemma exists_cmLattice_for_primeIdeal (P : Parameters ℚ) (s q : ℕ) (hq : q.Prime)
    (𝔮 : Ideal (𝓞 P.F)) (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {((q : 𝓞 P.F))}) :
    ∃ (C' : CMLattice P.d) (u : ℂˣ),
      (∀ z : ℂ, z ∈ C'.Λ ↔ ∃ c ∈ 𝔮, z = (u : ℂ) * ((c : P.F) : ℂ)) ∧
      C'.area = ‖(u : ℂ)‖ ^ 2 * (q : ℝ) * Real.sqrt P.d / 2 ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p ≠ q →
        ‖ιₚ ((u : ℂ) / (P.cmPeriod : ℂ))‖ = 1) ∧
      (∀ x y : P.E s,
        (∃ a : Ô (P.E s),
          a ∈ (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) ∧
          (a : 𝔸f (P.E s)) = finiteImage id x) →
        finiteImage id y ∈ Ô (P.E s) →
        (u : ℂ) * ∑ τ : P.Φ s, Φ τ x * conj (Φ τ y) ∈ C'.Λ) := by
  have h_quad_eq : P.F = QuadField P.d := by
    have hle : QuadField P.d ≤ P.F := by
      rw [QuadField, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact P.I_mul_sqrt_d_mem_F_rat
    exact (IntermediateField.eq_of_le_of_finrank_eq hle
      ((QuadField.finrank_eq_two P.d).trans P.finrank_rat_F.symm)).symm
  let eF : P.F ≃ₐ[ℚ] QuadField P.d := IntermediateField.equivOfEq h_quad_eq
  have heF_coe (x : P.F) : ((eF x : QuadField P.d) : ℂ) = (x : ℂ) := rfl
  let eO : 𝓞 P.F ≃+* 𝓞 (QuadField P.d) := NumberField.RingOfIntegers.mapRingEquiv eF.toRingEquiv
  have heO_coe (c : 𝓞 P.F) : ((eO c : QuadField P.d) : ℂ) = ((c : P.F) : ℂ) := rfl
  have hq_ne_O : (q : 𝓞 P.F) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun a : 𝓞 P.F ↦ ((a : P.F) : ℂ)) h0
    simp [hq.ne_zero] at h1
  have h𝔮_ne : 𝔮 ≠ ⊥ := by
    intro h0
    rw [h0, Submodule.bot_mul] at h𝔮
    exact hq_ne_O (Ideal.span_singleton_eq_bot.1 h𝔮.symm)
  have hstar_ne : starIdeal 𝔮 ≠ ⊥ := by
    intro h0
    rw [h0, Submodule.mul_bot] at h𝔮
    exact hq_ne_O (Ideal.span_singleton_eq_bot.1 h𝔮.symm)
  let 𝔮_Q : Ideal (𝓞 (QuadField P.d)) := 𝔮.map eO.toRingHom
  have h𝔮Q_ne : 𝔮_Q ≠ ⊥ := by
    intro h0
    apply h𝔮_ne
    rw [eq_bot_iff]
    intro c hc
    have h1 : eO c ∈ (⊥ : Ideal (𝓞 (QuadField P.d))) := h0 ▸ Ideal.mem_map_of_mem eO.toRingHom hc
    rw [Ideal.mem_bot] at h1 ⊢
    exact eO.injective (h1.trans (map_zero eO).symm)
  -- Compute `Ideal.absNorm 𝔮_Q = q` from `𝔮_Q * (starIdeal 𝔮).map eO = Ideal.span {q}`.
  have h_absNorm_q : Ideal.absNorm 𝔮_Q = q := by
    let 𝔮_Q' : Ideal (𝓞 (QuadField P.d)) := (starIdeal 𝔮).map eO.toRingHom
    have h_mul_Q : 𝔮_Q * 𝔮_Q' = Ideal.span {((q : 𝓞 (QuadField P.d)))} := by
      rw [← Ideal.map_mul, h𝔮, Ideal.map_span, Set.image_singleton, map_natCast]
    have h_norm_eq : Ideal.absNorm 𝔮_Q' = Ideal.absNorm 𝔮_Q := by
      let σ_Q : 𝓞 (QuadField P.d) ≃+* 𝓞 (QuadField P.d) :=
        { toFun := fun x ↦ eO (star (eO.symm x))
          invFun := fun x ↦ eO (star (eO.symm x))
          left_inv := fun x ↦ by simp
          right_inv := fun x ↦ by simp
          map_mul' := fun x y ↦ by simp
          map_add' := fun x y ↦ by simp }
      have h_map : 𝔮_Q.map σ_Q.toRingHom = 𝔮_Q' := by
        ext x
        change x ∈ (𝔮.map eO.toRingHom).map σ_Q.toRingHom ↔ x ∈ (starIdeal 𝔮).map eO.toRingHom
        rw [Ideal.mem_map_iff_of_surjective σ_Q.toRingHom σ_Q.surjective,
          Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at hy
          obtain ⟨c, hc, rfl⟩ := hy
          refine ⟨star c, mem_starIdeal_iff.2 (by simpa using hc), by simp [σ_Q]⟩
        · rintro ⟨c, hc, rfl⟩
          refine ⟨eO (star c), ?_, by simp [σ_Q]⟩
          rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
          exact ⟨star c, mem_starIdeal_iff.1 hc, rfl⟩
      have h_quot : (𝓞 (QuadField P.d) ⧸ 𝔮_Q) ≃+* (𝓞 (QuadField P.d) ⧸ 𝔮_Q') :=
        Ideal.quotientEquiv 𝔮_Q 𝔮_Q' σ_Q h_map.symm
      simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact (Nat.card_congr h_quot.toEquiv).symm
    have h_prod_norm : Ideal.absNorm 𝔮_Q * Ideal.absNorm 𝔮_Q' = q ^ 2 := by
      rw [← map_mul, h_mul_Q, Ideal.absNorm_span_singleton]
      have h_norm_q : Algebra.norm ℤ (q : 𝓞 (QuadField P.d)) = (q : ℤ) ^ 2 := by
        rw [show (q : 𝓞 (QuadField P.d)) = algebraMap ℤ (𝓞 (QuadField P.d)) (q : ℤ) by simp,
          Algebra.norm_algebraMap, Module.finrank_eq_nat_card_basis
            (Module.Free.chooseBasis ℤ (𝓞 (QuadField P.d)))]
        have h_rk : Module.finrank ℤ (𝓞 (QuadField P.d)) = 2 := by
          rw [NumberField.RingOfIntegers.rank, QuadField.finrank_eq_two]
        rw [← Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis ℤ (𝓞 (QuadField P.d))), h_rk]
      rw [h_norm_q]
      simp [Int.natAbs_pow]
    rw [h_norm_eq, ← sq] at h_prod_norm
    exact Nat.pow_left_injective two_ne_zero h_prod_norm
  let 𝔠_val : FractionalIdeal (𝓞 (QuadField P.d))⁰ (QuadField P.d) := 𝔮_Q
  have h𝔠_ne : 𝔠_val ≠ 0 := by
    intro h0
    exact h𝔮Q_ne ((FractionalIdeal.coeIdeal_eq_zero (K := QuadField P.d)).1 h0)
  let 𝔠 : (FractionalIdeal (𝓞 (QuadField P.d))⁰ (QuadField P.d))ˣ := Units.mk0 𝔠_val h𝔠_ne
  obtain ⟨C', u, hC'⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 𝔠
  have h_mem_C' (z : ℂ) : z ∈ C'.Λ ↔ ∃ c ∈ 𝔮, z = (u : ℂ) * ((c : P.F) : ℂ) := by
    have h1 : z ∈ C'.Λ ↔ z ∈ C'.latticeModule := Iff.rfl
    rw [h1, hC', QuadField.mem_scaledIdeal]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨cQ, hcQ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
      obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ eO.surjective).1 hcQ
      exact ⟨c, hc, by rw [heO_coe]⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(eO c : QuadField P.d), ?_, by rw [heO_coe]⟩
      exact (FractionalIdeal.mem_coeIdeal _).2 ⟨eO c, Ideal.mem_map_of_mem _ hc, rfl⟩
  have h_area : C'.area = ‖(u : ℂ)‖ ^ 2 * (q : ℝ) * Real.sqrt P.d / 2 := by
    have h1 := QuadField.area_eq_of_eq_scaledIdeal (x := (u, 𝔠)) hC'
    have h2 : FractionalIdeal.absNorm 𝔠.1 = (q : ℚ) := by
      change FractionalIdeal.absNorm (𝔮_Q : FractionalIdeal (𝓞 (QuadField P.d))⁰ (QuadField P.d)) = _
      rw [FractionalIdeal.coeIdeal_absNorm, h_absNorm_q]
    rw [h1, h2]
    norm_cast
  have h_mem_cmCurve (z : ℂ) : z ∈ P.cmCurve.Λ ↔ ∃ a : 𝓞 P.F, z = (P.cmPeriod : ℂ) * ((a : P.F) : ℂ) := by
    have h1 : z ∈ P.cmCurve.Λ ↔ z ∈ P.cmCurve.latticeModule := Iff.rfl
    rw [h1, P.latticeModule_cmCurve, QuadField.mem_scaledIdeal]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨aQ, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hy
      exact ⟨eO.symm aQ, by rw [← heO_coe, eO.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(eO a : QuadField P.d), (FractionalIdeal.mem_one_iff _).2 ⟨eO a, rfl⟩, by rw [heO_coe]⟩
  have h_unit_ratio (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (hpq : p ≠ q) :
      ‖ιₚ ((u : ℂ) / (P.cmPeriod : ℂ))‖ = 1 := by
    have h_le_inv : ‖ιₚ ((P.cmPeriod : ℂ) / (u : ℂ))‖ ≤ 1 := by
      refine C'.norm_le_one_of_mapsTo_lattice (C' := P.cmCurve) (a := (P.cmPeriod : ℂ) / (u : ℂ))
        fun x hx ↦ ?_
      obtain ⟨c, -, rfl⟩ := (h_mem_C' x).1 hx
      rw [h_mem_cmCurve]
      refine ⟨c, ?_⟩
      field_simp [u.ne_zero]
    have h_le_q : ‖ιₚ ((q : ℂ) * (u : ℂ) / (P.cmPeriod : ℂ))‖ ≤ 1 := by
      refine P.cmCurve.norm_le_one_of_mapsTo_lattice (C' := C') (a := (q : ℂ) * (u : ℂ) / (P.cmPeriod : ℂ))
        fun x hx ↦ ?_
      obtain ⟨a, rfl⟩ := (h_mem_cmCurve x).1 hx
      rw [h_mem_C']
      have hq_mem : (q : 𝓞 P.F) ∈ 𝔮 := by
        have h1 : (q : 𝓞 P.F) ∈ 𝔮 * starIdeal 𝔮 := h𝔮 ▸ Ideal.subset_span (Set.mem_singleton _)
        exact Ideal.mul_le_right (by rwa [mul_comm] at h1)
      refine ⟨(q : 𝓞 P.F) * a, Ideal.mul_mem_right a 𝔮 hq_mem, ?_⟩
      have h_coe : ((((q : 𝓞 P.F) * a : 𝓞 P.F) : P.F) : ℂ) = (q : ℂ) * ((a : P.F) : ℂ) := by
        push_cast; rfl
      rw [h_coe]
      field_simp [P.cmPeriod.ne_zero]
    have h_cop : p.Coprime q := (Nat.coprime_primes hp.out hq).2 hpq
    have hq_norm : ‖ιₚ (q : ℂ)‖ = 1 := by
      rw [map_natCast]; exact h_cop.norm_natCast_eq_one ℂ_[p]
    have h_le : ‖ιₚ ((u : ℂ) / (P.cmPeriod : ℂ))‖ ≤ 1 := by
      rw [mul_div_assoc, map_mul, norm_mul, hq_norm, one_mul] at h_le_q
      exact h_le_q
    have h_ge : 1 ≤ ‖ιₚ ((u : ℂ) / (P.cmPeriod : ℂ))‖ := by
      have h_inv_eq : (P.cmPeriod : ℂ) / (u : ℂ) = ((u : ℂ) / (P.cmPeriod : ℂ))⁻¹ := by
        field_simp [u.ne_zero, P.cmPeriod.ne_zero]
      rw [h_inv_eq, map_inv₀, norm_inv] at h_le_inv
      have h_pos : 0 < ‖ιₚ ((u : ℂ) / (P.cmPeriod : ℂ))‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact div_ne_zero u.ne_zero P.cmPeriod.ne_zero
      rw [inv_le_one_iff₀] at h_le_inv
      exact h_le_inv.resolve_left h_pos.not_ge
    exact le_antisymm h_le h_ge
  have h_trace (x y : P.E s)
      (hx : ∃ a : Ô (P.E s),
        a ∈ (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) ∧
        (a : 𝔸f (P.E s)) = finiteImage id x)
      (hy : finiteImage id y ∈ Ô (P.E s)) :
      (u : ℂ) * ∑ τ : P.Φ s, Φ τ x * conj (Φ τ y) ∈ C'.Λ := by
    obtain ⟨a, ha_mem, ha_eq⟩ := hx
    have hx_O : finiteImage id x ∈ Ô (P.E s) := ha_eq ▸ a.2
    obtain ⟨c, hc⟩ := P.exists_integers_eq_discr_mul_trace_mul_star hx_O hy
    rw [NumberField.discr_rat] at hc
    have hc_tr : (c : P.F) = Algebra.trace P.F (P.E s) (x * star y) := by simpa using hc
    have hc_val : ((c : P.F) : ℂ) = ∑ τ : P.Φ s, Φ τ x * conj (Φ τ y) := by
      rw [hc_tr]
      simpa [map_star_complex] using P.coe_trace_eq_sum (x * star y)
    -- Prove `c ∈ 𝔮` by showing `Ideal.span {c} * starIdeal 𝔮 ≤ 𝔮 * starIdeal 𝔮` and cancelling `starIdeal 𝔮 ≠ ⊥`.
    have hc_mem : c ∈ 𝔮 := by
      have h_mul_le : Ideal.span {c} * starIdeal 𝔮 ≤ 𝔮 * starIdeal 𝔮 := by
        rw [Ideal.mul_le]
        intro r hr b hb
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨k, rfl⟩ := hr
        rw [h𝔮, Ideal.mem_span_singleton]
        -- Show `(q : 𝓞 P.F) ∣ c * b`.
        let bE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) b
        have hba_mem : algebraMap (𝓞 (P.E s)) (Ô (P.E s)) bE * a ∈
            Ideal.span {(algebraMap (𝓞 (P.E s)) (Ô (P.E s)) (q : 𝓞 (P.E s)))} := by
          have h1 : algebraMap (𝓞 (P.E s)) (Ô (P.E s)) bE ∈
              ((starIdeal 𝔮).map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))).map
                (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) :=
            Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hb)
          have h2 := Ideal.mul_mem_mul h1 ha_mem
          rw [← Ideal.map_mul, ← Ideal.map_mul, mul_comm (starIdeal 𝔮) 𝔮, h𝔮,
            Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
            map_natCast] at h2
          exact h2
        rw [Ideal.mem_span_singleton] at hba_mem
        obtain ⟨a', ha'⟩ := hba_mem
        have hqE_ne : (q : P.E s) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
        have h_bx_O : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * x)) ∈ Ô (P.E s) := by
          have hb_coe : ((bE : 𝓞 (P.E s)) : P.E s) = algebraMap P.F (P.E s) (b : P.F) := rfl
          have h_fin_eq : finiteImage id (algebraMap P.F (P.E s) (b : P.F) * x) =
              algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) * (a' : 𝔸f (P.E s)) := by
            have h1 : finiteImage id (algebraMap P.F (P.E s) (b : P.F) * x) =
                algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (b : P.F)) * finiteImage id x := by
              rw [P.finiteImage_id_eq_inv_alpha_mul, P.finiteImage_id_eq_inv_alpha_mul, map_mul]
              ring
            rw [h1, ← ha_eq, ← hb_coe]
            have h2 := congrArg Subtype.val ha'
            simpa [map_natCast] using h2
          have h_inv : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * x)) =
              (a' : 𝔸f (P.E s)) := by
            have h1 : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * x)) =
                algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
                  finiteImage id (algebraMap P.F (P.E s) (b : P.F) * x) := by
              rw [P.finiteImage_id_eq_inv_alpha_mul, P.finiteImage_id_eq_inv_alpha_mul, map_mul]
              ring
            rw [h1, h_fin_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hqE_ne, map_one, one_mul]
          rw [h_inv]
          exact a'.2
        obtain ⟨d, hd⟩ := P.exists_integers_eq_discr_mul_trace_mul_star h_bx_O hy
        rw [NumberField.discr_rat] at hd
        have hd_tr : (d : P.F) = Algebra.trace P.F (P.E s)
            (((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * x)) * star y) := by
          simpa using hd
        have h_qd : (q : P.F) * (d : P.F) = (b : P.F) * (c : P.F) := by
          have hqF_ne : (q : P.F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
          have h_alg : ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * x)) * star y =
              algebraMap P.F (P.E s) ((q : P.F)⁻¹ * (b : P.F)) * (x * star y) := by
            simp only [map_mul, map_inv₀, map_natCast]; ring
          rw [hd_tr, h_alg, ← Algebra.smul_def, map_smul, smul_eq_mul, ← hc_tr]
          field_simp [hqF_ne]
        have h_qd_O : (q : 𝓞 P.F) * d = b * c := Subtype.ext h_qd
        exact ⟨k * d, by linear_combination k * h_qd_O.symm⟩
      have h_dvd : 𝔮 * starIdeal 𝔮 ∣ Ideal.span {c} * starIdeal 𝔮 :=
        Ideal.dvd_iff_le.2 h_mul_le
      have h_dvd' : 𝔮 ∣ Ideal.span {c} := (mul_dvd_mul_iff_right hstar_ne).1 h_dvd
      exact (Ideal.dvd_iff_le.1 h_dvd') (Ideal.subset_span (Set.mem_singleton c))
    rw [h_mem_C']
    exact ⟨c, hc_mem, by rw [hc_val]⟩
  exact ⟨C', u, h_mem_C', h_area, h_unit_ratio, h_trace⟩

private lemma prod_eq_one_of_le_one_nnreal {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ≥0}
    (hle : ∀ i, f i ≤ 1) (hprod : ∏ i, f i = 1) (i : ι) : f i = 1 := by
  by_contra hne
  have hlt : f i < 1 := lt_of_le_of_ne (hle i) hne
  have h_lt : (∏ j, f j) < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one fun j _ ↦ hle j) zero_le).trans_lt
      (by simpa using hlt)
  exact h_lt.ne hprod

private lemma pullForm_ratTightFrame_eq (P : Parameters ℚ) (s q : ℕ) (hq : q.Prime)
    {C' : CMLattice P.d} {u : ℂˣ} (h_area : C'.area = ‖(u : ℂ)‖ ^ 2 * (q : ℝ) * Real.sqrt P.d / 2)
    {L_q : Submodule ℤ (P.Φ s → ℂ)} {H₁ : LatticeForm L_q}
    (hH₁_eq : ∀ x y : P.Φ s → ℂ, H₁ x y = (q : ℂ)⁻¹ * (star x ⬝ᵥ y))
    (k : ℕ) :
    let w : Fin (P.q₁ s) → P.E s := fun j ↦ P.ζ s ^ j.val
    let A : Fin (P.q₁ s) → (P.Φ s → ℂ) →L[ℂ] ℂ := fun j ↦
      ∑ τ : P.Φ s, ((u : ℂ) / (P.areaScale : ℂ) * conj (Φ τ (w j))) • ContinuousLinearMap.proj τ
    ∑ j : Fin (P.q₁ s), pullForm (A j) (k • C'.hermitianForm) = (k * P.q₁ s) • H₁ := by
  intro w A
  have hw : IsTightFrame w 1 (P.q₁ s) := P.isTightFrame_pow (P.isPrimitiveRoot_zeta (s := s))
  have hA_apply (j : Fin (P.q₁ s)) (z : P.Φ s → ℂ) :
      A j z = ((u : ℂ) / (P.areaScale : ℂ)) * ∑ τ : P.Φ s, conj (Φ τ (w j)) * z τ := by
    simp [A, Finset.mul_sum, mul_assoc]
  have h_scale : (Real.pi : ℂ) / (C'.area : ℂ) *
      (((u : ℂ) / (P.areaScale : ℂ)) * conj ((u : ℂ) / (P.areaScale : ℂ))) = (q : ℂ)⁻¹ := by
    have hu_norm_ne : (‖(u : ℂ)‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 u.ne_zero
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
    have hd_pos : (0 : ℝ) < Real.sqrt P.d := Real.sqrt_pos.2 (Nat.cast_pos.2 P.d_prime.pos)
    have h_areaScale_sq : ((P.areaScale : ℂ) : ℂ) * conj (P.areaScale : ℂ) =
        ((2 * Real.pi / Real.sqrt P.d : ℝ) : ℂ) := by
      have h_nonneg : 0 ≤ 2 * Real.pi / Real.sqrt P.d := by positivity
      change (Real.sqrt (2 * Real.pi / Real.sqrt P.d) : ℂ) *
          conj (Real.sqrt (2 * Real.pi / Real.sqrt P.d) : ℂ) = _
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h_nonneg]
    have h_u_sq : (u : ℂ) * conj (u : ℂ) = ((‖(u : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']; push_cast; rfl
    have h_mul : ((u : ℂ) / (P.areaScale : ℂ)) * conj ((u : ℂ) / (P.areaScale : ℂ)) =
        ((‖(u : ℂ)‖ ^ 2 / (2 * Real.pi / Real.sqrt P.d) : ℝ) : ℂ) := by
      rw [map_div₀, div_mul_div_comm, h_u_sq, h_areaScale_sq]; push_cast; rfl
    rw [h_mul, h_area, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv]
    congr 1
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hu_norm_ne, hq_ne, hd_pos.ne', hpi_ne]
  ext x y
  simp only [sum_apply, smul_apply, nsmul_eq_mul]
  rw [hH₁_eq]
  have h_term (j : Fin (P.q₁ s)) :
      pullForm (A j) (k • C'.hermitianForm) x y =
        (k : ℂ) * (q : ℂ)⁻¹ * ∑ σ : P.Φ s, ∑ τ : P.Φ s,
          conj (x τ) * y σ * (Φ τ (w j) * conj (Φ σ (w j))) := by
    rw [pullForm_apply_apply, smul_apply, smul_apply, nsmul_eq_mul,
      show C'.hermitianForm (A j x) (A j y) = (Real.pi : ℂ) / (C'.area : ℂ) * (A j y * conj (A j x)) from
        hermitianForm_apply _ _ _,
      hA_apply, hA_apply, map_mul, map_sum, ← h_scale]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_mul, conj_conj]
    ring
  simp_rw [h_term, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h_swap : ∑ σ : P.Φ s, ∑ j : Fin (P.q₁ s), ∑ τ : P.Φ s,
        conj (x τ) * y σ * (Φ τ (w j) * conj (Φ σ (w j))) =
      ∑ σ : P.Φ s, ∑ τ : P.Φ s, conj (x τ) * y σ *
        ∑ j : Fin (P.q₁ s), (1 : ℕ) * (Φ τ (w j) * conj (Φ σ (w j))) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [Finset.mul_sum]
  rw [h_swap]
  have h_frame : ∑ σ : P.Φ s, ∑ τ : P.Φ s, conj (x τ) * y σ *
        ∑ j : Fin (P.q₁ s), (1 : ℕ) * (Φ τ (w j) * conj (Φ σ (w j))) =
      (P.q₁ s : ℂ) * (star x ⬝ᵥ y) := by
    have h_inner (σ τ : P.Φ s) :
        ∑ j : Fin (P.q₁ s), ((1 : ℕ) : ℂ) * (Φ τ (w j) * conj (Φ σ (w j))) =
          if τ = σ then (P.q₁ s : ℂ) else 0 := by
      simpa using hw.sum_mul_conj τ σ
    simp only [h_inner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      dotProduct, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [h_frame]
  push_cast; ring

private lemma prod_pullback_mem_thetaSpace
    {d N : ℕ} [PrimeSevenModEight d] {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} {H₁ : LatticeForm L} {χ₁ : V → ℂ}
    {C' : CMLattice d} {ι : Type} [Fintype ι] (A : ι → V →L[ℂ] ℂ) (k : ℕ)
    (hA_mem : ∀ j : ι, ∀ l ∈ L, A j l ∈ C'.Λ)
    (h_form : ∑ j : ι, pullForm (A j) (k • C'.hermitianForm) = N • H₁)
    (hχ₁_eq : ∀ l ∈ L, χ₁ l = ThetaTori.canonicalMultiplier H₁ (conj (quadGen d) • 1) l)
    (f : ι → ℂ → ℂ) (hf : ∀ j : ι, f j ∈ C'.sections k) :
    (∏ j : ι, f j ∘ A j) ∈ (N • H₁).thetaSpace (χ₁ ^ N) := by
  have h_diff : Differentiable ℂ (∏ j : ι, f j ∘ A j) := by
    have h_eq : (∏ j : ι, f j ∘ A j) = fun z ↦ ∏ j : ι, f j (A j z) := by ext z; simp
    have hf_diff (j : ι) : Differentiable ℂ (f j) := differentiable_of_mem_thetaSpace (hf j)
    rw [h_eq]; fun_prop
  refine ⟨h_diff, fun l hl z ↦ ?_⟩
  have h_shift : (N • H₁).thetaShift l (∏ j : ι, f j ∘ A j) = (χ₁ ^ N) l • ∏ j : ι, f j ∘ A j := by
    have h_tp := thetaShift_prod (B := fun _ : ι ↦ k • C'.hermitianForm) (A := A) (f := f) l
    rw [h_form] at h_tp
    rw [h_tp]
    have h_fac (j : ι) : (k • C'.hermitianForm).thetaShift (A j l) (f j) =
        C'.multiplier (A j l) ^ k • f j :=
      thetaShift_of_mem (hf j) (hA_mem j l hl)
    have h_prod_eq : (∏ j : ι, (k • C'.hermitianForm).thetaShift (A j l) (f j) ∘ A j) =
        (∏ j : ι, C'.multiplier (A j l) ^ k) • ∏ j : ι, f j ∘ A j := by
      ext z'
      simp [h_fac, Finset.prod_mul_distrib]
    rw [h_prod_eq]
    congr 1
    let T_conj : V →L[ℂ] V := conj (quadGen d) • (1 : V →L[ℂ] V)
    have h_mult_prod : ∏ j : ι, C'.multiplier (A j l) ^ k =
        ThetaTori.canonicalMultiplier (N • H₁) T_conj l := by
      rw [← h_form]
      have h_each (j : ι) : C'.multiplier (A j l) ^ k =
          exp (Real.pi * I * (((k : ℝ) *
            C'.hermitianForm.riemannForm (conj (quadGen d) * A j l) (A j l) : ℝ) : ℂ)) := by
        rw [C'.multiplier_eq_canonicalMultiplier (hA_mem j l hl), ThetaTori.canonicalMultiplier,
          ← exp_nat_mul]
        congr 1; simp; ring
      simp_rw [h_each, ← exp_sum]
      rw [ThetaTori.canonicalMultiplier]
      congr 1
      have h_rf : RealComplexForm.riemannForm (∑ j : ι, pullForm (A j) (k • C'.hermitianForm))
            (T_conj l) l =
          ∑ j : ι, (k : ℝ) * C'.hermitianForm.riemannForm
            (conj (quadGen d) * A j l) (A j l) := by
        rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h_T : A j (T_conj l) = conj (quadGen d) * A j l := by
          simp [T_conj, map_smul]
        rw [riemannForm_pullForm, h_T, map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply,
          nsmul_eq_mul]
      rw [h_rf, Complex.ofReal_sum, Finset.mul_sum]
    rw [h_mult_prod]
    change ThetaTori.canonicalMultiplier (N • H₁) T_conj l = χ₁ l ^ N
    rw [hχ₁_eq l hl]
    simp only [ThetaTori.canonicalMultiplier, ← exp_nat_mul]
    congr 1
    have h_rf : (N • H₁).riemannForm (T_conj l) l = (N : ℝ) * H₁.riemannForm (T_conj l) l := by
      rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul]
    have h_Tl : T_conj l = (conj (quadGen d) • (1 : V →L[ℂ] V)) l := rfl
    rw [h_rf, ← h_Tl]; push_cast; ring
  have h_ev := congrFun h_shift z
  simp only [RealComplexForm.thetaShift_apply, Pi.smul_apply, smul_eq_mul] at h_ev
  have h_neg : -((N • H₁) l l / 2) + -((N • H₁) l z) = -((N • H₁) l z + (N • H₁) l l / 2) := by ring
  rw [h_neg] at h_ev
  calc (∏ j : ι, f j ∘ A j) (z + l)
      = exp ((N • H₁) l z + (N • H₁) l l / 2) *
          (exp (-((N • H₁) l z + (N • H₁) l l / 2)) * (∏ j : ι, f j ∘ A j) (z + l)) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = _ := by rw [h_ev]; ring

private lemma prod_pullback_sizeAt
    {d N : ℕ} {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} {H₁ : LatticeForm L}
    {C' : CMLattice d} {ι : Type} [Fintype ι] (A : ι → V →L[ℂ] ℂ) (k : ℕ)
    (h_form : ∑ j : ι, pullForm (A j) (k • C'.hermitianForm) = N • H₁)
    (v : Valuation ℂ ℝ≥0) (f : ι → ℂ → ℂ) (b : torsionPoints L) :
    (N • H₁).sizeAt v (∏ j : ι, f j ∘ A j) b =
      ∏ j : ι, v (C'.torsionValue k (f j) (A j (b : V))) := by
  have h_prod := thetaShift_prod (B := fun _ : ι ↦ k • C'.hermitianForm) (A := A) (f := f) (b : V)
  rw [h_form] at h_prod
  have h_ev := congrFun h_prod 0
  have h_eq : (N • H₁).thetaShift (b : V) (∏ j : ι, f j ∘ A j) 0 =
      ∏ j : ι, C'.torsionValue k (f j) (A j (b : V)) := by
    simpa [CMLattice.torsionValue, CMLattice.twistedTranslate, map_zero] using h_ev
  change v ((N • H₁).thetaShift (b : V) (∏ j : ι, f j ∘ A j) 0) = _
  rw [h_eq, map_prod]

private lemma deriv_comp_affine_zero {f : ℂ → ℂ} {a c : ℂ} (hf : DifferentiableAt ℂ f a) :
    deriv (fun t : ℂ ↦ f (a + c * t)) 0 = deriv f a * c := by
  have h1 : HasDerivAt (fun t : ℂ ↦ a + c * t) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c).const_add a
  have h2 : HasDerivAt f (deriv f a) (a + c * 0) := by simpa using hf.hasDerivAt
  exact (h2.comp 0 h1).deriv

private lemma differentiableAt_translatedY_of_notMem {d : ℕ} (C' : CMLattice d) {w : ℂ}
    (hw : w + C'.t ∉ C'.Λ) : DifferentiableAt ℂ C'.translatedY w := by
  fun_prop (disch := exact hw) [CMLattice.translatedY, CMLattice.translatedX]

/-- **Theorem B (`exists_degreeThreeQ1_sections_unit_jacobian_of_primeIdeal`):**
for `P : Parameters ℚ`, primes `p ≠ q` with `¬ p ∣ P.q₁ s`, and a prime ideal `𝔮 ⊆ 𝓞 P.F` with
`𝔮 * starIdeal 𝔮 = (q)`, on ANY polarized torus `(L_q, H₁, χ₁)` in `P.Φ s → ℂ` with
- `L_q ⊆ realImage (idealMulLattice (P.E s) Unit I_q)`,
- `H₁ u v = q⁻¹ * (star u ⬝ᵥ v)` (so `q • H₁ = fockForm (P.Φ s)`),
- `χ₁ l = canonicalMultiplier H₁ (conj (quadGen P.d) • 1) l` on `L_q`,

constructs explicit sections
- `H_θ ∈ (P.q₁ s • H₁).thetaSpace (χ₁ ^ P.q₁ s)` with `thetaNorm ≤ 1` and `v (H_θ 0) = 1`,
- `G₀, G_τ ∈ ((3 * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (3 * P.q₁ s))` with `thetaNorm G₀ = 1`, `thetaNorm (G τ) ≤ 1`,
- `P_deriv ∈ ((4 * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (4 * P.q₁ s))` with `thetaNorm P_deriv = 1`,

such that at EVERY torsion point `b₀ : torsionPoints L_q` where `sizeAt G₀ b₀ = 1` and
`sizeAt P_deriv b₀ = 1`, the scaled Jacobian
`(P.jetScale s * ∂_σ (T_{b₀} G_τ / T_{b₀} G₀)(0))` has `p`-adic unit determinant! -/
theorem exists_degreeThreeQ1_sections_unit_jacobian_of_primeIdeal
    (P : Parameters ℚ) (s p q : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hpq : p ≠ q) (hp_q₁ : ¬ p ∣ P.q₁ s)
    (𝔮 : Ideal (𝓞 P.F)) (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {((q : 𝓞 P.F))})
    {L_q : Submodule ℤ (P.Φ s → ℂ)} {H₁ : LatticeForm L_q} {χ₁ : (P.Φ s → ℂ) → ℂ}
    (hL_q : ∀ l ∈ L_q, ∃ γ : P.E s,
      (∃ a : Ô (P.E s),
        a ∈ (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) ∧
        (a : 𝔸f (P.E s)) = finiteImage id γ) ∧
      l = fun τ : P.Φ s ↦ (P.areaScale : ℂ) * Φ τ γ)
    (hH₁_eq : ∀ u v : P.Φ s → ℂ, H₁ u v = (q : ℂ)⁻¹ * (star u ⬝ᵥ v))
    (hχ₁_eq : ∀ l ∈ L_q,
      χ₁ l = ThetaTori.canonicalMultiplier H₁ (conj (quadGen P.d) • 1) l) :
    ∃ (H_θ G₀ : (P.Φ s → ℂ) → ℂ) (G : P.Φ s → (P.Φ s → ℂ) → ℂ) (P_deriv : (P.Φ s → ℂ) → ℂ),
      H_θ ∈ (P.q₁ s • H₁).thetaSpace (χ₁ ^ P.q₁ s) ∧
      (P.q₁ s • H₁).thetaNorm (padicPlaceValuation p) H_θ ≤ 1 ∧
      padicPlaceValuation p (H_θ 0) = 1 ∧
      G₀ ∈ ((3 * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (3 * P.q₁ s)) ∧
      ((3 * P.q₁ s) • H₁).thetaNorm (padicPlaceValuation p) G₀ = 1 ∧
      (∀ τ : P.Φ s, G τ ∈ ((3 * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (3 * P.q₁ s)) ∧
        ((3 * P.q₁ s) • H₁).thetaNorm (padicPlaceValuation p) (G τ) ≤ 1) ∧
      P_deriv ∈ ((4 * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (4 * P.q₁ s)) ∧
      ((4 * P.q₁ s) • H₁).thetaNorm (padicPlaceValuation p) P_deriv = 1 ∧
      (∀ b₀ : torsionPoints L_q,
        ((3 * P.q₁ s) • H₁).sizeAt (padicPlaceValuation p) G₀ b₀ = 1 →
        ((4 * P.q₁ s) • H₁).sizeAt (padicPlaceValuation p) P_deriv b₀ = 1 →
        ‖ιₚ (Matrix.of fun τ σ : P.Φ s ↦
          P.jetScale s * deriv (fun t : ℂ ↦
            ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ) (Pi.single σ t) /
              ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ t)) 0).det‖ = 1) := by
  classical
  let v := padicPlaceValuation p
  obtain ⟨C', u, h_mem_C', h_area, h_unit_ratio, h_trace⟩ :=
    exists_cmLattice_for_primeIdeal P s q hq 𝔮 h𝔮
  let w : Fin (P.q₁ s) → P.E s := fun j ↦ P.ζ s ^ j.val
  have hw : IsTightFrame w 1 (P.q₁ s) := P.isTightFrame_pow (P.isPrimitiveRoot_zeta (s := s))
  let A (j : Fin (P.q₁ s)) : (P.Φ s → ℂ) →L[ℂ] ℂ :=
    ∑ τ : P.Φ s, ((u : ℂ) / (P.areaScale : ℂ) * conj (Φ τ (w j))) • ContinuousLinearMap.proj τ
  have hA_apply (j : Fin (P.q₁ s)) (z : P.Φ s → ℂ) :
      A j z = ((u : ℂ) / (P.areaScale : ℂ)) * ∑ τ : P.Φ s, conj (Φ τ (w j)) * z τ := by
    simp [A, Finset.mul_sum, mul_assoc]
  have hA_single (j : Fin (P.q₁ s)) (σ : P.Φ s) (t : ℂ) :
      A j (Pi.single σ t) = ((u : ℂ) / (P.areaScale : ℂ) * conj (Φ σ (w j))) * t := by
    rw [hA_apply, Finset.sum_eq_single σ]
    · simp [mul_assoc]
    · intro τ _ hτ; simp [hτ]
    · intro h; exact absurd (Finset.mem_univ σ) h
  have hA_mem (j : Fin (P.q₁ s)) (l : P.Φ s → ℂ) (hl : l ∈ L_q) : A j l ∈ C'.Λ := by
    obtain ⟨γ, hγ, rfl⟩ := hL_q l hl
    have h_eq : A j (fun τ : P.Φ s ↦ (P.areaScale : ℂ) * Φ τ γ) =
        (u : ℂ) * ∑ τ : P.Φ s, Φ τ γ * conj (Φ τ (w j)) := by
      rw [hA_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have ha_ne : (P.areaScale : ℂ) ≠ 0 := P.areaScale.ne_zero
      field_simp [ha_ne]
    rw [h_eq]
    exact h_trace γ (w j) hγ (hw.finiteImage_mem j)
  have hA_torsion (j : Fin (P.q₁ s)) (b : torsionPoints L_q) : C'.IsTorsion (A j (b : P.Φ s → ℂ)) := by
    obtain ⟨n, hn, hnb⟩ := b.2
    refine ⟨n, hn, ?_⟩
    have h_eq : (n : ℂ) * A j (b : P.Φ s → ℂ) = A j (n • (b : P.Φ s → ℂ)) := by
      rw [map_nsmul, nsmul_eq_mul]
    rw [h_eq]
    exact hA_mem j _ hnb
  have h_pullForm (k : ℕ) :
      ∑ j : Fin (P.q₁ s), pullForm (A j) (k • C'.hermitianForm) = (k * P.q₁ s) • H₁ :=
    pullForm_ratTightFrame_eq P s q hq h_area hH₁_eq k
  have h_pull_mem (k : ℕ) (f : Fin (P.q₁ s) → ℂ → ℂ) (hf : ∀ j, f j ∈ C'.sections k) :
      (∏ j : Fin (P.q₁ s), f j ∘ A j) ∈ ((k * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (k * P.q₁ s)) :=
    prod_pullback_mem_thetaSpace A k hA_mem (h_pullForm k) hχ₁_eq f hf
  have h_pull_sizeAt (k : ℕ) (f : Fin (P.q₁ s) → ℂ → ℂ) (b : torsionPoints L_q) :
      ((k * P.q₁ s) • H₁).sizeAt v (∏ j : Fin (P.q₁ s), f j ∘ A j) b =
        ∏ j : Fin (P.q₁ s), v (C'.torsionValue k (f j) (A j (b : P.Φ s → ℂ))) :=
    prod_pullback_sizeAt A k (h_pullForm k) v f b
  have h_pull_thetaNorm_le (k : ℕ) (f : Fin (P.q₁ s) → ℂ → ℂ)
      (hf_int : ∀ j, C'.HasIntegralValues (p := p) k (f j)) :
      ((k * P.q₁ s) • H₁).thetaNorm v (∏ j : Fin (P.q₁ s), f j ∘ A j) ≤ 1 := by
    rw [LatticeForm.thetaNorm]
    refine ciSup_le fun b ↦ ?_
    rw [h_pull_sizeAt]
    exact Finset.prod_le_one fun j _ ↦ padicPlaceValuation_le_one_iff.2 (hf_int j _ (hA_torsion j b))
  have h_pull_thetaNorm_eq_one (k : ℕ) (f : Fin (P.q₁ s) → ℂ → ℂ)
      (hf_int : ∀ j, C'.HasIntegralValues (p := p) k (f j))
      (hf0 : ∀ j, f j 0 = 1) :
      ((k * P.q₁ s) • H₁).thetaNorm v (∏ j : Fin (P.q₁ s), f j ∘ A j) = 1 := by
    refine le_antisymm (h_pull_thetaNorm_le k f hf_int) ?_
    have h_bdd : BddAbove (Set.range fun b : torsionPoints L_q ↦
        ((k * P.q₁ s) • H₁).sizeAt v (∏ j : Fin (P.q₁ s), f j ∘ A j) b) :=
      ⟨1, by rintro _ ⟨b, rfl⟩; dsimp only; rw [h_pull_sizeAt]; exact Finset.prod_le_one fun j _ ↦
        padicPlaceValuation_le_one_iff.2 (hf_int j _ (hA_torsion j b))⟩
    have h0 : ((k * P.q₁ s) • H₁).sizeAt v (∏ j : Fin (P.q₁ s), f j ∘ A j) 0 = 1 := by
      simp [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, hf0]
    exact h0 ▸ le_ciSup h_bdd 0
  -- Define the four explicit pullback sections `H_θ`, `G₀`, `G τ`, `P_deriv`.
  let H_θ : (P.Φ s → ℂ) → ℂ := ∏ j : Fin (P.q₁ s), C'.θ ∘ A j
  let G₀ : (P.Φ s → ℂ) → ℂ := ∏ j : Fin (P.q₁ s), (C'.θ ^ 3) ∘ A j
  let jOf (τ : P.Φ s) : Fin (P.q₁ s) :=
    ⟨(Fintype.equivFin (P.Φ s) τ).val,
      lt_of_lt_of_le (Fintype.equivFin (P.Φ s) τ).isLt (card_phi_le_q₁ P s)⟩
  let G (τ : P.Φ s) : (P.Φ s → ℂ) → ℂ :=
    ∏ j : Fin (P.q₁ s), (if j = jOf τ then C'.translatedYThetaCube else C'.θ ^ 3) ∘ A j
  let P_deriv : (P.Φ s → ℂ) → ℂ := ∏ j : Fin (P.q₁ s), (cmDerivSection C') ∘ A j
  have hθ_mem1 : C'.θ ∈ C'.sections 1 := by
    simpa [CMLattice.monomialSection] using C'.monomialSection_mem (1, 0, 0)
  have hθ3_mem : C'.θ ^ 3 ∈ C'.sections 3 := by
    simpa [CMLattice.monomialSection] using C'.monomialSection_mem (3, 0, 0)
  have hY3_mem : C'.translatedYThetaCube ∈ C'.sections 3 := by
    simpa [CMLattice.monomialSection] using C'.monomialSection_mem (0, 0, 1)
  have hθ3_int : C'.HasIntegralValues (p := p) 3 (C'.θ ^ 3) := by
    simpa [CMLattice.monomialSection] using C'.hasIntegralValues_monomialSection (p := p) (3, 0, 0)
  have hHθ_mem : H_θ ∈ (P.q₁ s • H₁).thetaSpace (χ₁ ^ P.q₁ s) := by
    simpa [one_mul] using h_pull_mem 1 (fun _ ↦ C'.θ) (fun _ ↦ hθ_mem1)
  have hHθ_norm : (P.q₁ s • H₁).thetaNorm v H_θ ≤ 1 := by
    simpa [one_mul] using h_pull_thetaNorm_le 1 (fun _ ↦ C'.θ) (fun _ ↦ C'.hasIntegralValues_theta)
  have hHθ_zero : v (H_θ 0) = 1 := by simp [H_θ]
  have hG₀_mem : G₀ ∈ ((3 * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (3 * P.q₁ s)) :=
    h_pull_mem 3 (fun _ ↦ C'.θ ^ 3) (fun _ ↦ hθ3_mem)
  have hG₀_norm : ((3 * P.q₁ s) • H₁).thetaNorm v G₀ = 1 :=
    h_pull_thetaNorm_eq_one 3 (fun _ ↦ C'.θ ^ 3) (fun _ ↦ hθ3_int) (fun _ ↦ by simp)
  have hG_mem (τ : P.Φ s) : G τ ∈ ((3 * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (3 * P.q₁ s)) :=
    h_pull_mem 3 _ (fun j ↦ by split_ifs; exacts [hY3_mem, hθ3_mem])
  have hG_norm (τ : P.Φ s) : ((3 * P.q₁ s) • H₁).thetaNorm v (G τ) ≤ 1 :=
    h_pull_thetaNorm_le 3 _ (fun j ↦ by
      split_ifs; exacts [C'.hasIntegralValues_translatedYThetaCube, hθ3_int])
  have hPd_mem : P_deriv ∈ ((4 * P.q₁ s) • H₁).thetaSpace (χ₁ ^ (4 * P.q₁ s)) :=
    h_pull_mem 4 (fun _ ↦ cmDerivSection C') (fun _ ↦ cmDerivSection_mem C')
  have hPd_norm : ((4 * P.q₁ s) • H₁).thetaNorm v P_deriv = 1 :=
    h_pull_thetaNorm_eq_one 4 (fun _ ↦ cmDerivSection C')
      (fun _ ↦ hasIntegralValues_cmDerivSection C') (fun _ ↦ cmDerivSection_zero C')
  refine ⟨H_θ, G₀, G, P_deriv, hHθ_mem, hHθ_norm, hHθ_zero, hG₀_mem, hG₀_norm,
    fun τ ↦ ⟨hG_mem τ, hG_norm τ⟩, hPd_mem, hPd_norm, ?_⟩
  -- Jacobian unit determinant at any torsion point `b₀` where `sizeAt G₀ b₀ = 1` and `sizeAt P_deriv b₀ = 1`.
  intro b₀ hG₀_b₀ hPd_b₀
  have hθ_unit (j : Fin (P.q₁ s)) : ‖ιₚ (C'.torsionValue 1 C'.θ (A j (b₀ : P.Φ s → ℂ)))‖ = 1 := by
    have hG₀_prod : (∏ j' : Fin (P.q₁ s), v (C'.torsionValue 3 (C'.θ ^ 3) (A j' (b₀ : P.Φ s → ℂ)))) = 1 := by
      rw [← h_pull_sizeAt 3 (fun _ ↦ C'.θ ^ 3) b₀]
      exact hG₀_b₀
    have h_le (j' : Fin (P.q₁ s)) : v (C'.torsionValue 3 (C'.θ ^ 3) (A j' (b₀ : P.Φ s → ℂ))) ≤ 1 :=
      padicPlaceValuation_le_one_iff.2 (hθ3_int (A j' (b₀ : P.Φ s → ℂ)) (hA_torsion j' b₀))
    have h3 : v (C'.torsionValue 3 (C'.θ ^ 3) (A j (b₀ : P.Φ s → ℂ))) = 1 :=
      prod_eq_one_of_le_one_nnreal h_le hG₀_prod j
    have h3' : ‖ιₚ (C'.torsionValue 3 (C'.θ ^ 3) (A j (b₀ : P.Φ s → ℂ)))‖ = 1 :=
      padicPlaceValuation_eq_one_iff.1 h3
    have h_pow : C'.torsionValue 3 (C'.θ ^ 3) (A j (b₀ : P.Φ s → ℂ)) =
        C'.torsionValue 1 C'.θ (A j (b₀ : P.Φ s → ℂ)) ^ 3 := by
      simp [CMLattice.torsionValue_eq, mul_pow]
    rw [h_pow, map_pow, norm_pow] at h3'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 h3'
  have h_notMem (j : Fin (P.q₁ s)) : A j (b₀ : P.Φ s → ℂ) + C'.t ∉ C'.Λ :=
    C'.add_t_notMem_of_norm_eq_one (hθ_unit j)
  have h_derivY_unit (j : Fin (P.q₁ s)) :
      ‖ιₚ (deriv C'.translatedY (A j (b₀ : P.Φ s → ℂ)))‖ = 1 := by
    have hPd_prod : (∏ j' : Fin (P.q₁ s), v (C'.torsionValue 4 (cmDerivSection C') (A j' (b₀ : P.Φ s → ℂ)))) = 1 := by
      rw [← h_pull_sizeAt 4 (fun _ ↦ cmDerivSection C') b₀]
      exact hPd_b₀
    have h_le (j' : Fin (P.q₁ s)) :
        v (C'.torsionValue 4 (cmDerivSection C') (A j' (b₀ : P.Φ s → ℂ))) ≤ 1 :=
      padicPlaceValuation_le_one_iff.2
        (hasIntegralValues_cmDerivSection C' (A j' (b₀ : P.Φ s → ℂ)) (hA_torsion j' b₀))
    have h4 : v (C'.torsionValue 4 (cmDerivSection C') (A j (b₀ : P.Φ s → ℂ))) = 1 :=
      prod_eq_one_of_le_one_nnreal h_le hPd_prod j
    have h4' : ‖ιₚ (C'.torsionValue 4 (cmDerivSection C') (A j (b₀ : P.Φ s → ℂ)))‖ = 1 :=
      padicPlaceValuation_eq_one_iff.1 h4
    have h_fac : C'.torsionValue 4 (cmDerivSection C') (A j (b₀ : P.Φ s → ℂ)) =
        deriv C'.translatedY (A j (b₀ : P.Φ s → ℂ)) *
          C'.torsionValue 1 C'.θ (A j (b₀ : P.Φ s → ℂ)) ^ 4 := by
      rw [CMLattice.torsionValue_eq, CMLattice.torsionValue_eq,
        cmDerivSection_eq_deriv_translatedY_mul C' (h_notMem j)]
      ring
    rw [h_fac, map_mul, map_pow, norm_mul, norm_pow, hθ_unit j, one_pow, mul_one] at h4'
    exact h4'
  -- Compute each Jacobian entry via `Filter.EventuallyEq.deriv_eq` near `t = 0`.
  have h_entry (τ σ : P.Φ s) :
      P.jetScale s * deriv (fun t : ℂ ↦
        ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ) (Pi.single σ t) /
          ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ t)) 0 =
        (deriv C'.translatedY (A (jOf τ) (b₀ : P.Φ s → ℂ)) * ((u : ℂ) / (P.cmPeriod : ℂ))) *
          (P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))) := by
    have h_ev : (fun t : ℂ ↦
        ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ) (Pi.single σ t) /
          ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ t)) =ᶠ[nhds 0]
        fun t : ℂ ↦ C'.translatedY (A (jOf τ) (b₀ : P.Φ s → ℂ) + A (jOf τ) (Pi.single σ t)) := by
      have h_open : ∀ j : Fin (P.q₁ s),
          ∀ᶠ t : ℂ in nhds 0, A j (b₀ : P.Φ s → ℂ) + A j (Pi.single σ t) + C'.t ∉ C'.Λ := by
        intro j
        have h_cont : Continuous (fun t : ℂ ↦ A j (b₀ : P.Φ s → ℂ) + A j (Pi.single σ t)) := by
          simp_rw [hA_single]; fun_prop
        have h_mem0 : A j (b₀ : P.Φ s → ℂ) + A j (Pi.single σ 0) ∈ {w : ℂ | w + C'.t ∉ C'.Λ} := by
          simpa [Pi.single_zero] using h_notMem j
        exact (C'.isOpen_setOf_add_t_notMem.preimage h_cont).mem_nhds h_mem0
      filter_upwards [Filter.eventually_all.2 h_open] with t ht
      have h_cancel_exp :
          ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ) (Pi.single σ t) /
            ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ t) =
          G τ (Pi.single σ t + (b₀ : P.Φ s → ℂ)) / G₀ (Pi.single σ t + (b₀ : P.Φ s → ℂ)) := by
        simp only [RealComplexForm.thetaShift_apply]
        exact mul_div_mul_left _ _ (exp_ne_zero _)
      rw [h_cancel_exp]
      have h_add_A (j : Fin (P.q₁ s)) :
          A j (Pi.single σ t + (b₀ : P.Φ s → ℂ)) = A j (b₀ : P.Φ s → ℂ) + A j (Pi.single σ t) := by
        rw [map_add, add_comm]
      have h_θ_ne (j : Fin (P.q₁ s)) : C'.θ (A j (b₀ : P.Φ s → ℂ) + A j (Pi.single σ t)) ≠ 0 :=
        mt C'.theta_eq_zero_iff.1 (ht j)
      have h_prod_eq : G τ (Pi.single σ t + (b₀ : P.Φ s → ℂ)) =
          C'.translatedY (A (jOf τ) (b₀ : P.Φ s → ℂ) + A (jOf τ) (Pi.single σ t)) *
            G₀ (Pi.single σ t + (b₀ : P.Φ s → ℂ)) := by
        simp only [G, G₀, Finset.prod_apply, Function.comp_apply, h_add_A]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (jOf τ)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (jOf τ))]
        simp only [↓reduceIte, Pi.pow_apply,
          C'.translatedYThetaCube_eq_translatedY_mul_theta_cube (ht (jOf τ))]
        have h_rest : ∏ j ∈ Finset.univ.erase (jOf τ),
              (if j = jOf τ then C'.translatedYThetaCube else C'.θ ^ 3)
                (A j (b₀ : P.Φ s → ℂ) + A j (Pi.single σ t)) =
            ∏ j ∈ Finset.univ.erase (jOf τ),
              C'.θ (A j (b₀ : P.Φ s → ℂ) + A j (Pi.single σ t)) ^ 3 := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp [(Finset.mem_erase.1 hj).1]
        rw [h_rest]; ring
      have hG₀_ne : G₀ (Pi.single σ t + (b₀ : P.Φ s → ℂ)) ≠ 0 := by
        simp only [G₀, Finset.prod_apply, Function.comp_apply, Pi.pow_apply, h_add_A]
        exact Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero 3 (h_θ_ne j)
      rw [h_prod_eq, mul_div_cancel_right₀ _ hG₀_ne]
    rw [h_ev.deriv_eq]
    have h_fn : (fun t : ℂ ↦ C'.translatedY (A (jOf τ) (b₀ : P.Φ s → ℂ) + A (jOf τ) (Pi.single σ t))) =
        fun t : ℂ ↦ C'.translatedY (A (jOf τ) (b₀ : P.Φ s → ℂ) +
          ((u : ℂ) / (P.areaScale : ℂ) * conj (Φ σ (w (jOf τ)))) * t) := by
      funext t; rw [hA_single]
    rw [h_fn, deriv_comp_affine_zero (differentiableAt_translatedY_of_notMem C' (h_notMem (jOf τ))),
      P.jetScale_eq_div s (Module.finrank_self ℚ)]
    have ha_ne : (P.areaScale : ℂ) ≠ 0 := P.areaScale.ne_zero
    have hcm_ne : (P.cmPeriod : ℂ) ≠ 0 := P.cmPeriod.ne_zero
    change P.periodFactor s * (P.areaScale : ℂ) / (P.cmPeriod : ℂ) *
        (deriv C'.translatedY (A (jOf τ) (b₀ : P.Φ s → ℂ)) *
          ((u : ℂ) / (P.areaScale : ℂ) * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))) = _
    field_simp [ha_ne, hcm_ne]
  have h_mat : (Matrix.of fun τ σ : P.Φ s ↦
        P.jetScale s * deriv (fun t : ℂ ↦
          ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ) (Pi.single σ t) /
            ((3 * P.q₁ s) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ t)) 0) =
      Matrix.diagonal (fun τ : P.Φ s ↦
        deriv C'.translatedY (A (jOf τ) (b₀ : P.Φ s → ℂ)) * ((u : ℂ) / (P.cmPeriod : ℂ))) *
      Matrix.of fun τ σ : P.Φ s ↦
        P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)) := by
    ext τ σ
    simp [Matrix.diagonal_mul, h_entry τ σ]
  rw [h_mat, Matrix.det_mul, Matrix.det_diagonal, map_mul, norm_mul,
    norm_det_vandermonde_zeta_eq_one P s p hp_q₁, mul_one, map_prod, norm_prod]
  refine Finset.prod_eq_one fun τ _ ↦ ?_
  rw [map_mul, norm_mul, h_derivY_unit (jOf τ), h_unit_ratio p hpq, one_mul]

/-- **Combined Theorem A + Theorem B (`exists_cubic_tangent_basis_of_ratPrimeIdeal`):**
for `P : Parameters ℚ`, primes `p ≠ q` with `¬ p ∣ P.q₁ s`, and a prime ideal `𝔮 ⊆ 𝓞 P.F` with
`𝔮 * starIdeal 𝔮 = (q)`, on ANY principally polarized torus `(L_q, H₁, χ₁)` in `P.Φ s → ℂ` with
- `L_q ⊆ realImage (idealMulLattice (P.E s) Unit I_q)`, `H₁ u v = q⁻¹ * (star u ⬝ᵥ v)`,
  `χ₁ l = canonicalMultiplier H₁ (conj (quadGen P.d) • 1) l`,
- `H₁.dualLattice = L_q`, `IsAmpleType H₁ χ₁`, `HasMultiplicativeNorm (padicPlaceValuation p) L_q`,
  `∀ l ∈ L_q, χ₁ l ^ 2 = 1`,
- `Θ₁ ∈ H₁.thetaSpace χ₁` with `H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1` and `p`-integral
  prime-to-`p` 1-jets at scale `P.jetScale s`,

produces cubic sections `s₀, s_τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3)` (`thetaNorm ≤ 1`,
`‖ιₚ (s₀ 0)‖ = 1`, `s_τ 0 = 0`) whose scaled Jacobian `(P.jetScale s · ∂_σ (s_τ / s₀)(0))` has
`p`-adic unit determinant! -/
theorem exists_cubic_tangent_basis_of_ratPrimeIdeal
    (P : Parameters ℚ) (s p q : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hpq : p ≠ q) (hp_q₁ : ¬ p ∣ P.q₁ s)
    (𝔮 : Ideal (𝓞 P.F)) (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {((q : 𝓞 P.F))})
    {L_q : Submodule ℤ (P.Φ s → ℂ)} [IsFullRankLattice L_q]
    {H₁ : LatticeForm L_q} {χ₁ : (P.Φ s → ℂ) → ℂ}
    (hL_q : ∀ l ∈ L_q, ∃ γ : P.E s,
      (∃ a : Ô (P.E s),
        a ∈ (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) ∧
        (a : 𝔸f (P.E s)) = finiteImage id γ) ∧
      l = fun τ : P.Φ s ↦ (P.areaScale : ℂ) * Φ τ γ)
    (hH₁_eq : ∀ u v : P.Φ s → ℂ, H₁ u v = (q : ℂ)⁻¹ * (star u ⬝ᵥ v))
    (hχ₁_eq : ∀ l ∈ L_q,
      χ₁ l = ThetaTori.canonicalMultiplier H₁ (conj (quadGen P.d) • 1) l)
    (h_unim : H₁.dualLattice = L_q)
    (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L_q)
    (h_symm : ∀ l ∈ L_q, χ₁ l ^ 2 = 1)
    {Θ₁ : (P.Φ s → ℂ) → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁)
    (hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1)
    (h_grad_int : ∀ (a : torsionPoints L_q) (m : ℕ), p.Coprime m → m • (a : P.Φ s → ℂ) ∈ L_q →
      ∀ σ : P.Φ s,
        ‖ιₚ (P.jetScale s * deriv (fun t : ℂ ↦ H₁.thetaShift (a : P.Φ s → ℂ) Θ₁ (Pi.single σ t)) 0)‖ ≤ 1) :
    ∃ (s₀ : (P.Φ s → ℂ) → ℂ) (s_dir : P.Φ s → (P.Φ s → ℂ) → ℂ),
      s₀ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) ∧
      (3 • H₁).thetaNorm (padicPlaceValuation p) s₀ ≤ 1 ∧
      ‖ιₚ (s₀ 0)‖ = 1 ∧
      (∀ τ : P.Φ s, s_dir τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) ∧
        (3 • H₁).thetaNorm (padicPlaceValuation p) (s_dir τ) ≤ 1 ∧
        s_dir τ 0 = 0) ∧
      ‖ιₚ (Matrix.of fun τ σ : P.Φ s ↦
        P.jetScale s * deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0).det‖ = 1 := by
  obtain ⟨H_θ, G₀, G, P_deriv, hHθ_mem, hHθ_norm, hHθ_zero, hG₀_mem, hG₀_norm, hG_spec,
    hPd_mem, hPd_norm, h_jac⟩ :=
    exists_degreeThreeQ1_sections_unit_jacobian_of_primeIdeal P s p q hq hpq hp_q₁ 𝔮 h𝔮
      hL_q hH₁_eq hχ₁_eq
  have hq₁_pos : 0 < P.q₁ s := NeZero.pos _
  have hq₁_cop : p.Coprime (P.q₁ s) := hp.out.coprime_iff_not_dvd.2 hp_q₁
  have h3_cop : p.Coprime 3 := hp.out.coprime_iff_not_dvd.2 fun h3 ↦
    hp_q₁ ((h3.trans (show 3 ∣ 12 by norm_num)).trans P.twelve_dvd_q₁)
  exact exists_cubic_tangent_basis_of_degreeN_unit_jacobian h_unim h_amp h_mult h_symm
    hΘ₁_mem hΘ₁_norm (P.jetScale s) h_grad_int (by positivity) (h3_cop.mul_right hq₁_cop)
    (by positivity) hq₁_pos hq₁_cop hG₀_mem hG₀_norm
    (fun τ ↦ (hG_spec τ).1) (fun τ ↦ (hG_spec τ).2)
    hPd_mem hPd_norm hHθ_mem hHθ_norm hHθ_zero
    (fun b₀ _ _ _ h1 h2 ↦ h_jac b₀ h1 h2)

end TheoremB

end New
