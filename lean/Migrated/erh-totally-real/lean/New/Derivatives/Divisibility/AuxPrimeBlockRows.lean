import New.Derivatives.Divisibility.AuxPrimePhysicalLine
import New.Derivatives.Divisibility.AuxPrimeUnramifiedRows

/-! # The source-labelled expansion in the row variables of each auxiliary-prime block -/

noncomputable section

open New MvPowerSeries WithPiTopology Finset NumberField
open scoped Classical

namespace ERH.AuxPrimeMarked

section Rows

variable {p : ℕ} [Fact p.Prime] {Φ B : Type} [Fintype Φ]

abbrev Row (block : Φ → B) (b : B) := {τ : Φ // block τ = b}

/-- Embed a local row variable as the corresponding variable of the single physical line. -/
def rowVar {block : Φ → B} {b : B} (r : Row block b) : Φ × Unit := (r.val, ())

/-- Relabelling the local Frobenius sum extends its source coefficients by zero outside the
block. Only nonzero coefficients require an exit and a matching partner. -/
theorem rename_varietySum (block : Φ → B) (b : B) (S : Φ → Set ℕ) (pr : ℕ → Φ → Φ)
    (ptn : Row block b → ℕ → Row block b) (l : Φ → ℕ → ℕ → valRingCp p)
    (hsupp : ∀ r : Row block b, ∀ e j, l r.val e j ≠ 0 →
      e ∈ S r.val ∧ (ptn r e).val = pr e r.val) :
    rename rowVar (varietySum ptn (fun r ↦ l r.val)) =
      ((CouplingPattern.ofSourceExits S pr).couplingSum
        (fun τ e j ↦ if block τ = b then l τ e j else 0) :
          MvPowerSeries (Φ × Unit) (valRingCp p)) := by
  let Q := CouplingPattern.ofSourceExits S pr
  let lb (τ : Φ) (e j : ℕ) := if block τ = b then l τ e j else 0
  change _ = Q.couplingSum lb
  rw [varietySum, map_sum, CouplingPattern.couplingSum]
  have hrow (r : Row block b) :
      rename rowVar (varietyLabelSum ptn (fun y ↦ l y.val) r) =
        (Q.labelSum lb r.val : MvPowerSeries (Φ × Unit) (valRingCp p)) := by
    let Z (y : Row block b) := (X (rowVar y) : MvPowerSeries (Φ × Unit) (valRingCp p))
    have hZ : ∀ y, constantCoeff (Z y) = 0 := fun _ ↦ constantCoeff_X _
    have hsubst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
    have h := (hasSum_varietyLabelSum ptn (fun y ↦ l y.val) r).map (substAlgHom hsubst)
      (by simpa only [coe_substAlgHom] using continuous_subst_of_constantCoeff_eq_zero hZ)
    simp only [Function.comp_def, coe_substAlgHom, subst_smul hsubst, subst_pow hsubst,
      subst_mul hsubst, subst_X hsubst] at h
    rw [rename_eq_subst]
    refine h.unique ((CouplingPattern.hasSum_labelSum (𝔓 := Q) (l := lb) (c := Unit) r.val).congr_fun ?_)
    rintro ⟨e, j⟩
    by_cases hz : l r.val e j = 0
    · simp [lb, r.property, hz]
    · obtain ⟨he, hp⟩ := hsupp r e j hz
      simp [Q, lb, CouplingPattern.coupling, CouplingPattern.ofSourceExits,
        Z, rowVar, he, hp, r.property]
  simp_rw [hrow]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset Φ)) (p := fun τ ↦ block τ = b)]
  have hzero : ∀ τ ∈ (univ : Finset Φ).filter (fun τ ↦ ¬block τ = b),
      (Q.labelSum lb τ : MvPowerSeries (Φ × Unit) (valRingCp p)) = 0 := by
    intro τ hτ
    simp [CouplingPattern.labelSum, lb, (mem_filter.mp hτ).2]
  rw [Finset.sum_eq_zero hzero, add_zero]
  exact Finset.sum_bij (fun r _ ↦ r.val) (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, r.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun τ h ↦ ⟨⟨τ, (mem_filter.mp h).2⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

omit [Fintype Φ] in
/-- The native row exponential factors remain exponential factors on the global marked line. -/
private theorem rename_block_factor {R : Type} [Fintype R] (i : R → Φ × Unit)
    (t : Φ → ℂ_[p]) (c : ℂ_[p]) (F : MvPowerSeries R ℂ_[p])
    (W Ξ : MvPowerSeries R (valRingCp p)) (h0 : constantCoeff Ξ = 0)
    (hf : F.rescale (fun r ↦ t (i r).1) = seriesToCp W * expSubst (c • seriesToCp Ξ)) :
    (rename i F).rescale (fun z ↦ t z.1) =
      seriesToCp (rename i W) * expSubst (c • seriesToCp (rename i Ξ)) := by
  have hres : (rename i F).rescale (fun z ↦ t z.1) = rename i (F.rescale (fun r ↦ t (i r).1)) := by
    simp only [rescale_eq_subst, rename_eq_subst]
    rw [subst_comp_subst_apply (.X_comp _) (.smul_X _), subst_comp_subst_apply (.smul_X _) (.X_comp _)]
    congr 1
    funext r
    simp only [Function.comp_apply]
    rw [subst_X (.smul_X _)]
    simp [smul_eq_C_mul, subst_mul (.X_comp _), subst_C, subst_X (.X_comp _)]
  have hmap (G : MvPowerSeries R (valRingCp p)) : seriesToCp (rename i G) = rename i (seriesToCp G) := by
    change (rename i G).map _ = rename i (G.map _)
    rw [rename_eq_subst, map_subst (.X_comp _), rename_eq_subst]
    simp [Function.comp_def]
  rw [hres, hf, map_mul, hmap, hmap]
  congr 1
  have hconst : constantCoeff (c • seriesToCp Ξ) = 0 := by simp [h0]
  simp only [rename_eq_subst]
  rw [subst_expSubst hconst (.X_comp i), subst_smul (.X_comp i)]

end Rows

section NumberField

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- Three signed partner maps compose to a signed partner map. The base place sees the sum
of the exponents and the cyclotomic coordinate acquires three minus signs. -/
private theorem partner_triple (a b c : ℕ) (τ : P.Φ s) :
    P.partner s P.d a (P.partner s P.d b (P.partner s P.d c τ)) =
      P.partner s P.d (a + b + c) τ := by
  have hcop := (P.coprime_q₁_d s).symm
  apply P.placeRow_placeCoord_injective s
  refine Prod.ext ?_ (Units.ext ?_)
  · change P.placeRow s _ = P.placeRow s _
    simp only [P.placeRow_partner s hcop, frobPlace_add]
  · change (P.placeCoord s _ : ZMod (P.q₁ s)) = (P.placeCoord s _ : ZMod (P.q₁ s))
    simp only [P.placeCoord_partner s hcop, pow_add]
    ring

private theorem partner_zero_twice (τ : P.Φ s) :
    P.partner s P.d 0 (P.partner s P.d 0 τ) = τ := by
  have hcop := (P.coprime_q₁_d s).symm
  apply P.placeRow_placeCoord_injective s
  refine Prod.ext ?_ (Units.ext ?_)
  · change P.placeRow s _ = P.placeRow s _
    simp [P.placeRow_partner s hcop, frobPlace_zero]
  · change (P.placeCoord s _ : ZMod (P.q₁ s)) = (P.placeCoord s _ : ZMod (P.q₁ s))
    simp [P.placeCoord_partner s hcop]

/-- Two finite row comparisons determine all exponents in a ramified Hessian. They also
force the conjugation to be an involution commuting with Frobenius. -/
theorem ramifiedRowActions {R : Type} (i : R ↪ P.Φ s) (g m : Equiv.Perm R)
    (hzero : ∀ r, i (m r) = P.partner s P.d 0 (i r))
    (hone : ∀ r, i (m (g r)) = P.partner s P.d 1 (i r)) :
    (∀ r, m (m r) = r) ∧ (∀ r, m (g r) = g (m r)) ∧
      ∀ r e, i (m (g^[e] r)) = P.partner s P.d e (i r) := by
  have hm (r) : m (m r) = r := i.injective (by rw [hzero, hzero, partner_zero_twice])
  have hg (r) : i (g r) = P.partner s P.d 0 (P.partner s P.d 1 (i r)) := by
    rw [← hone, ← hzero, hm]
  refine ⟨hm, fun r ↦ i.injective ?_, fun r e ↦ ?_⟩
  · rw [hone, hg, hzero, partner_triple]
  · induction e generalizing r with
    | zero => exact hzero r
    | succ e ih =>
      rw [Function.iterate_succ_apply, ih, hg, partner_triple, Nat.add_zero]

/-- Block expansions in the local row variables of the unshifted basis. The identity with the
physical series is allowed an integral factor on the marked disk. Ramified blocks use the Appell–Humbert Hessian. Unramified
blocks use a marked Frobenius recurrence in their own coordinates. -/
structure BlockFactors (t : P.Φ s → ℂ_[P.d]) (u : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]) where
  Block : Type
  [finiteBlock : Fintype Block]
  block : P.Φ s → Block
  ram : Block → Bool
  class_eq : ∀ τ, ram (block τ) = decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)
  θ : ∀ b, MvPowerSeries (Row block b) ℂ_[P.d]
  W : ∀ b, MvPowerSeries (Row block b) (valRingCp P.d)
  Ξ : ∀ b, MvPowerSeries (Row block b) (valRingCp P.d)
  zero_exp : ∀ b, constantCoeff (Ξ b) = 0
  factor : ∀ b, (θ b).rescale (fun r ↦ t r.val) = seriesToCp (W b) *
    expSubst (((auxPrimeClassScale P.d (ram b) : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp (Ξ b))
  ramified : ∀ b, ram b = true →
    ∃ (g m : Equiv.Perm (Row block b)) (c d : Row block b → valRingCp P.d),
      (∀ r, (m r).val = P.partner s P.d 0 r.val) ∧
      (∀ r, (m (g r)).val = P.partner s P.d 1 r.val) ∧
      C (auxPrimePiRam P.d) ∣ Ξ b - (∑ r : Row block b, c r •
        (2 • (frobeniusArtinSeries g r * frobeniusArtinSeries g (m r)) - X r * X (m r)) +
        ∑ r : Row block b, d r •
          (frobeniusArtinSeries g r * frobeniusArtinSeries g (g.symm (m r)) ^ P.d))
  unramified : ∀ b, ram b = false →
    Nonempty (UnramifiedRowChart P s (fun r : Row block b ↦ r.val) (Ξ b))
  residual : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]
  integral_residual : residual.rescale (fun z ↦ t z.1) ∈ seriesToCp.range
  physical : u = (∏ b, rename rowVar (θ b)) * residual

attribute [instance] BlockFactors.finiteBlock

variable {P s} {t : P.Φ s → ℂ_[P.d]} {u : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]}

/-- Extract the local source coefficients. Every exponent is a conjugate exit at a ramified
mark, including exponent zero. -/
private theorem BlockFactors.localCoefficients (G : BlockFactors P s t u) (b : G.Block) :
    ∃ (ptn : Row G.block b → ℕ → Row G.block b) (l : Row G.block b → ℕ → ℕ → valRingCp P.d),
      (∀ r e j, l r e j ≠ 0 → e ∈ P.frobExitSet s P.d r.val ∧ (ptn r e).val = P.partner s P.d e r.val) ∧
      C (auxPrimeLocalMod P.d (G.ram b)) ∣ G.Ξ b - varietySum ptn l := by
  cases hr : G.ram b with
  | false =>
    obtain ⟨A⟩ := G.unramified b hr
    apply A.localCoefficients
    intro r
    have hram := G.class_eq r.val
    rw [r.property, hr] at hram
    exact (P.norm_phi_rE_eq_one_iff_quadChar_ne_zero r.val).2 fun hq ↦
      (of_decide_eq_false hram.symm) ((P.norm_phi_rE_lt_one_iff_quadChar_eq_zero r.val).2 hq)
  | true =>
    obtain ⟨g, m, c, d, hzero, hone, hΞ⟩ := G.ramified b hr
    obtain ⟨hm, hmg, hp⟩ := ramifiedRowActions P s (Function.Embedding.subtype _) g m hzero hone
    have hd_ne2 : P.d ≠ 2 := by
      intro h2
      have hcop := P.coprime_q₁_d s
      have h2_q1 : 2 ∣ P.q₁ s := dvd_trans (by decide : 2 ∣ 18480) (P.dvd_18480.mul_right _)
      have h2_gcd : 2 ∣ Nat.gcd (P.q₁ s) P.d := Nat.dvd_gcd h2_q1 (h2 ▸ dvd_rfl)
      rw [hcop.gcd_eq_one] at h2_gcd
      exact absurd (Nat.le_of_dvd one_pos h2_gcd) (by decide)
    have h2_unit : IsUnit ((2 : ℕ) : valRingCp P.d) :=
      isUnit_integer_iff_norm_eq_one.2 (((Nat.coprime_primes P.d_prime Nat.prime_two).2 hd_ne2).norm_natCast_eq_one ℂ_[P.d])
    obtain ⟨half, hhalf⟩ := h2_unit.exists_right_inv
    refine ⟨fun r e ↦ m (g^[e] r),
      fun u e j ↦ weightedRamifiedHessianCoeff g m c u e j + weightedRamifiedFrobCoeff g m half d u e j, ?_,
      dvd_sub_varietySum_of_weightedRamifiedHessian_and_frob (auxPrimePiRam_dvd P.d)
        (by simpa using hhalf) c d g m hm hmg hΞ⟩
    intro r e j _
    have hram := G.class_eq r.val
    rw [r.property, hr] at hram
    have hlt : ‖ιₚ (Φ r.val (P.rE s))‖ < 1 := of_decide_eq_true hram.symm
    exact ⟨P.isConjugatePartner_of_quadChar_eq_zero ((P.norm_phi_rE_lt_one_iff_quadChar_eq_zero r.val).1 hlt), hp r e⟩

/-- The intrinsic mixed-weight normal form of the physical basis follows by extending each
local expansion by zero and then multiplying its factors on the common marked disk. -/
theorem BlockFactors.patternForm (G : BlockFactors P s t u) :
    ∃ l : P.Φ s → ℕ → ℕ → valRingCp P.d,
      HasPatternForm (CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d))
        t (auxPrimeCommonKappa P.d) (fun τ e j ↦
          auxPrimeClassScale P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)) * l τ e j) u := by
  choose ptn lb hs hd using G.localCoefficients
  let l (τ : P.Φ s) := lb (G.block τ) ⟨τ, rfl⟩
  have hl (b : G.Block) (r : Row G.block b) : l r.val = lb b r := by
    obtain ⟨τ, rfl⟩ := r
    rfl
  refine ⟨l, G.physical ▸ HasPatternForm.mul_of_mem_range ?_ G.integral_residual⟩
  apply physicalLine_hasPatternForm_of_blocks P s t G.block G.ram G.class_eq
    (fun b ↦ rename rowVar (G.θ b)) (fun b ↦ rename rowVar (G.W b)) (fun b ↦ rename rowVar (G.Ξ b)) l
  · intro b
    rw [constantCoeff_rename, G.zero_exp]
  · intro b
    exact rename_block_factor rowVar t _ (G.θ b) _ _ (G.zero_exp b) (G.factor b)
  · intro b
    have h := rename_varietySum G.block b (P.frobExitSet s P.d) (P.partner s P.d) (ptn b) l
      (by simpa only [hl] using hs b)
    simp only [hl] at h
    rw [← h]
    obtain ⟨Z, hZ⟩ := hd b
    exact ⟨rename rowVar Z, by simpa only [map_sub, map_mul, rename_C] using congrArg (rename rowVar) hZ⟩

end NumberField

end ERH.AuxPrimeMarked
