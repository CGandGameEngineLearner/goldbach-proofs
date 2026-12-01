import New.Derivatives.Vacuum.CubicalSteinitz
import New.Derivatives.Vacuum.CubicalVacuumMean

/-!
# Yuan–Zhang Averaged Heights: `k = ℚ` Proof and General-`k` Corollary 2.6

Implements the in-tree-provable prerequisites for the Yuan–Zhang averaged Colmez input
`ERH.YuanZhangAveraged` (`HeckeThetaFold.lean:5255`) and Corollary 2.6 (`YuanZhangDiscriminant.lean`):

1. **§1 — Bottom CM-type sign bijection:** constructs the bijection
   `New.Parameters.signToBottomCMTypeEquiv : ((k →ₐ[ℚ] ℂ) → ℤˣ) ≃ P.BottomCMType`.
2. **§2 — Unconditional `k = ℚ` discharge (`P2`):** defines the geometric CM curve Faltings height
   `ERH.ratFaltingsHeight P` directly from `P.cmCurve` and `P.chowlaSelbergUnit`
   (`Lib/CM/ChowlaSelberg.lean`) and proves `ERH.yuanZhangAveraged_rat`, `ERH.serreTensorHeight_rat`,
   and `ERH.yuanZhangAveraged_serreTensorHeight_rat` unconditionally for every `P : Parameters ℚ`.
3. **§3 — Unconditional general-`k` Yuan–Zhang Corollary 2.6 (`P3`):** for EVERY totally real field
   `k` and EVERY `P : Parameters k`, proves that at every prime `p ≠ P.d` (including `p = 2` and
   every `p ∣ discr k`), `P.betaF = (1 + P.rF)/2` separates opposite CM branches mod `p`
   (`New.Parameters.existsUnique_sign_norm_betaF_sub_lt_one`), so averaging the branch-separated
   local discriminant index over all `2^[k : ℚ]` bottom CM types yields `(1/4) log |discr k|`
   identically (`ERH.avg_cmTypeLocalDiscContribution_eq_quarter_log_discr`, specialized to
   `PowerBasis` in §3b and proved unconditionally without monogenicity in `YuanZhangDiscriminant.lean`).
-/

noncomputable section

open New NumberField InfinitePlace Finset
open scoped Classical ComplexConjugate

/-! ## §1. Canonical Unification of `P.BottomCMType` and Sign Profiles `((k →ₐ[ℚ] ℂ) → ℤˣ)` -/

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The unique `ℚ`-algebra embedding `P.F →ₐ[ℚ] ℂ` extending `ψ : k →ₐ[ℚ] ℂ` with
`τ P.rF = (s : ℤ) * (I * √(ψ δ).re)`. -/
def embOfSign (P : Parameters k) (ψ : k →ₐ[ℚ] ℂ) (s : ℤˣ) : P.F →ₐ[ℚ] ℂ :=
  let τ0 := (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType
    (InfinitePlace.mk ψ.toRingHom)).choose
  if s = 1 then τ0 else P.conjEmb τ0

lemma embOfSign_pos_spec (P : Parameters k) (ψ : k →ₐ[ℚ] ℂ) :
    P.embOfSign ψ 1 ∈ P.vacuumBottomCMType.1 ∧
      P.embRow (P.embOfSign ψ 1) = InfinitePlace.mk ψ.toRingHom := by
  simpa [embOfSign] using
    (P.existsUnique_mem_bottomCMType_of_embRow P.vacuumBottomCMType
      (InfinitePlace.mk ψ.toRingHom)).choose_spec.1

lemma embOfSign_neg_one (P : Parameters k) (ψ : k →ₐ[ℚ] ℂ) :
    P.embOfSign ψ (-1) = P.conjEmb (P.embOfSign ψ 1) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp [embOfSign, hne]

lemma embOfSign_neg (P : Parameters k) (ψ : k →ₐ[ℚ] ℂ) (s : ℤˣ) :
    P.embOfSign ψ (-s) = P.conjEmb (P.embOfSign ψ s) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact P.embOfSign_neg_one ψ
  · rw [neg_neg, P.embOfSign_neg_one, P.conjEmb_conjEmb]

lemma embOfSign_algebraMap (P : Parameters k) (ψ : k →ₐ[ℚ] ℂ) (s : ℤˣ) (a : k) :
    P.embOfSign ψ s (algebraMap k P.F a) = ψ a := by
  have hrow : P.embRow (P.embOfSign ψ s) = InfinitePlace.mk ψ.toRingHom := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (P.embOfSign_pos_spec ψ).2
    · rw [P.embOfSign_neg_one, P.embRow_conjEmb]
      exact (P.embOfSign_pos_spec ψ).2
  have hreal : ComplexEmbedding.IsReal ψ.toRingHom := IsTotallyReal.complexEmbedding_isReal _
  rw [← P.embRow_embedding, hrow]
  exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal hreal) a

lemma embOfSign_rF_pos (P : Parameters k) (ψ : k →ₐ[ℚ] ℂ) :
    P.embOfSign ψ 1 P.rF = Complex.I * Real.sqrt (ψ (P.δ : k)).re := by
  set z : ℂ := P.embOfSign ψ 1 P.rF
  have him_pos : 0 < z.im := by
    have hmem := (P.embOfSign_pos_spec ψ).1
    simp only [vacuumBottomCMType, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hre_pos : 0 < (ψ (P.δ : k)).re := P.δ_totPos ψ.toRingHom
  have hψ_real : (ψ (P.δ : k)).im = 0 := by
    have hr := IsTotallyReal.complexEmbedding_isReal ψ.toRingHom
    have hst : star (ψ (P.δ : k)) = ψ (P.δ : k) :=
      RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hr) (P.δ : k)
    have him : -(ψ (P.δ : k)).im = (ψ (P.δ : k)).im := by
      simpa using congrArg Complex.im hst
    linarith
  have hψ_eq : ψ (P.δ : k) = ((ψ (P.δ : k)).re : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm (hψ_real.trans (Complex.ofReal_im _).symm)
  have hz_sq : z ^ 2 = -((ψ (P.δ : k)).re : ℂ) := by
    dsimp only [z]
    rw [← map_pow, P.rF_sq, map_neg, P.embOfSign_algebraMap]
    exact congrArg Neg.neg hψ_eq
  have htarget_sq : (Complex.I * Real.sqrt (ψ (P.δ : k)).re) ^ 2 = -((ψ (P.δ : k)).re : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hre_pos.le]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hz_sq.trans htarget_sq.symm) with h | h
  · exact h
  · exfalso
    have him := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, one_mul, mul_zero] at him
    have hsq_pos : 0 < Real.sqrt (ψ (P.δ : k)).re := Real.sqrt_pos.2 hre_pos
    linarith

lemma embOfSign_rF (P : Parameters k) (ψ : k →ₐ[ℚ] ℂ) (s : ℤˣ) :
    P.embOfSign ψ s P.rF = ((s : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [P.embOfSign_rF_pos ψ]
  · rw [P.embOfSign_neg_one]
    change star (P.embOfSign ψ 1 P.rF) = _
    rw [P.embOfSign_rF_pos ψ]
    simp

lemma embOfSign_eq_of_algebraMap_and_rF (P : Parameters k) {τ : P.F →ₐ[ℚ] ℂ}
    {ψ : k →ₐ[ℚ] ℂ} {s : ℤˣ}
    (hk : ∀ a : k, τ (algebraMap k P.F a) = ψ a)
    (hr : τ P.rF = ((s : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re)) :
    τ = P.embOfSign ψ s := by
  have heq : ∀ a : k, τ (algebraMap k P.F a) = P.embOfSign ψ s (algebraMap k P.F a) := fun a ↦
    (hk a).trans (P.embOfSign_algebraMap ψ s a).symm
  have hr' : τ P.rF = P.embOfSign ψ s P.rF := hr.trans (P.embOfSign_rF ψ s).symm
  let S : Subalgebra k P.F :=
    { carrier := {x : P.F | τ x = P.embOfSign ψ s x}
      mul_mem' := fun {x y} hx hy ↦ by change τ (x * y) = _; rw [map_mul, map_mul, hx, hy]
      one_mem' := by change τ 1 = _; simp
      add_mem' := fun {x y} hx hy ↦ by change τ (x + y) = _; rw [map_add, map_add, hx, hy]
      zero_mem' := by change τ 0 = _; simp
      algebraMap_mem' := heq }
  have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ S := by
    rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hr'
  ext x
  exact hle (P.adjoin_rF_eq_top ▸ Algebra.mem_top)

/-- The underlying real embedding `k →ₐ[ℚ] ℂ` of `τ : P.F →ₐ[ℚ] ℂ`. -/
def embResK (P : Parameters k) (τ : P.F →ₐ[ℚ] ℂ) : k →ₐ[ℚ] ℂ :=
  τ.comp (IsScalarTower.toAlgHom ℚ k P.F)

lemma embResK_embOfSign (P : Parameters k) (ψ : k →ₐ[ℚ] ℂ) (s : ℤˣ) :
    P.embResK (P.embOfSign ψ s) = ψ := by
  ext a; exact P.embOfSign_algebraMap ψ s a

lemma embOfSign_injective (P : Parameters k) :
    Function.Injective (fun p : (k →ₐ[ℚ] ℂ) × ℤˣ ↦ P.embOfSign p.1 p.2) := by
  rintro ⟨ψ₁, s₁⟩ ⟨ψ₂, s₂⟩ h
  have hψ : ψ₁ = ψ₂ := by
    have := congrArg P.embResK h
    simpa only [embResK_embOfSign] using this
  subst hψ
  have hr := congrArg (fun τ : P.F →ₐ[ℚ] ℂ ↦ τ P.rF) h
  rw [P.embOfSign_rF, P.embOfSign_rF] at hr
  have hne : Complex.I * Real.sqrt (ψ₁ (P.δ : k)).re ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (P.δ_totPos _)).ne')
  have hs : ((s₁ : ℤ) : ℂ) = ((s₂ : ℤ) : ℂ) := mul_right_cancel₀ hne hr
  have hs' : s₁ = s₂ := Units.ext (Int.cast_injective hs)
  rw [hs']

lemma exists_embOfSign_eq (P : Parameters k) (τ : P.F →ₐ[ℚ] ℂ) :
    ∃ s : ℤˣ, P.embOfSign (P.embResK τ) s = τ := by
  have hrow : P.embRow τ = P.embRow (P.embOfSign (P.embResK τ) 1) := by
    rw [(P.embOfSign_pos_spec (P.embResK τ)).2]
    change InfinitePlace.mk (τ.toRingHom.comp (algebraMap k P.F)) =
      InfinitePlace.mk (P.embResK τ).toRingHom
    congr 1
  rcases P.eq_or_eq_conjEmb_of_embRow_eq hrow with h | h
  · exact ⟨1, h.symm⟩
  · exact ⟨-1, by rw [P.embOfSign_neg_one]; exact h.symm⟩

/-- Canonical bijection between sign profiles `ε : (k →ₐ[ℚ] ℂ) → ℤˣ` and `P.BottomCMType`. -/
def signToBottomCMTypeEquiv (P : Parameters k) :
    ((k →ₐ[ℚ] ℂ) → ℤˣ) ≃ P.BottomCMType where
  toFun ε :=
    ⟨Finset.univ.image (fun ψ : k →ₐ[ℚ] ℂ ↦ P.embOfSign ψ (ε ψ)), fun τ ↦ by
      obtain ⟨s, hs⟩ := P.exists_embOfSign_eq τ
      set ψ := P.embResK τ
      have hmem (t : ℤˣ) : P.embOfSign ψ t ∈ Finset.univ.image (fun ψ' ↦ P.embOfSign ψ' (ε ψ')) ↔
          t = ε ψ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ψ', hEq⟩
          have hpair := P.embOfSign_injective (a₁ := (ψ', ε ψ')) (a₂ := (ψ, t)) hEq
          exact (Prod.mk.inj hpair).2.symm.trans (congrArg ε (Prod.mk.inj hpair).1)
        · rintro rfl; exact ⟨ψ, rfl⟩
      rw [← hs, ← P.embOfSign_neg, hmem s, hmem (-s)]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or (ε ψ) with hε | hε <;> simp [hε]⟩
  invFun Φ ψ := if P.embOfSign ψ 1 ∈ Φ.1 then 1 else -1
  left_inv ε := by
    funext ψ
    have hmem : P.embOfSign ψ 1 ∈ Finset.univ.image (fun ψ' ↦ P.embOfSign ψ' (ε ψ')) ↔
        1 = ε ψ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ψ', hEq⟩
        have hpair := P.embOfSign_injective (a₁ := (ψ', ε ψ')) (a₂ := (ψ, 1)) hEq
        exact (Prod.mk.inj hpair).2.symm.trans (congrArg ε (Prod.mk.inj hpair).1)
      · intro h; exact ⟨ψ, by rw [← h]⟩
    change (if P.embOfSign ψ 1 ∈ Finset.univ.image (fun ψ' ↦ P.embOfSign ψ' (ε ψ')) then (1 : ℤˣ) else -1) = ε ψ
    rcases Int.units_eq_one_or (ε ψ) with hε | hε
    · rw [ite_eq_left (hmem.2 hε.symm), hε]
    · have hnot : P.embOfSign ψ 1 ∉ Finset.univ.image (fun ψ' ↦ P.embOfSign ψ' (ε ψ')) := by
        rw [hmem, hε]; decide
      rw [ite_eq_right hnot, hε]
  right_inv Φ := by
    apply Subtype.ext
    ext τ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ψ, rfl⟩
      by_cases h1 : P.embOfSign ψ 1 ∈ Φ.1
      · simp [h1]
      · rw [ite_eq_right h1, P.embOfSign_neg_one]
        exact (Φ.2 (P.conjEmb (P.embOfSign ψ 1))).2 (by rwa [P.conjEmb_conjEmb])
    · intro hτ
      obtain ⟨s, hs⟩ := P.exists_embOfSign_eq τ
      refine ⟨P.embResK τ, ?_⟩
      rcases Int.units_eq_one_or s with rfl | rfl
      · rw [← hs] at hτ
        simpa [hτ] using hs
      · have hnot : P.embOfSign (P.embResK τ) 1 ∉ Φ.1 := by
          intro h1
          have h2 := (Φ.2 _).1 h1
          rw [← P.embOfSign_neg_one, hs] at h2
          exact h2 hτ
        rw [ite_eq_right hnot, hs]

lemma card_bottomCMType (P : Parameters k) :
    Fintype.card P.BottomCMType = 2 ^ Module.finrank ℚ k := by
  rw [← Fintype.card_congr P.signToBottomCMTypeEquiv, Fintype.card_fun, AlgHom.card ℚ k ℂ]
  have h2 : Fintype.card ℤˣ = 2 := by decide
  rw [h2]

lemma mem_signToBottomCMTypeEquiv (P : Parameters k) (ε : (k →ₐ[ℚ] ℂ) → ℤˣ) (ψ : k →ₐ[ℚ] ℂ) :
    P.embOfSign ψ (ε ψ) ∈ (P.signToBottomCMTypeEquiv ε).1 :=
  Finset.mem_image.2 ⟨ψ, Finset.mem_univ ψ, rfl⟩

end New.Parameters

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §2. Unconditional `k = ℚ` Yuan–Zhang Proof from `Lib/CM/ChowlaSelberg.lean` -/

/-- **Geometric CM-curve Faltings height at `k = ℚ`:** defined directly from `P.cmCurve` and its
Chowla–Selberg unit (`Lib/CM/ChowlaSelberg.lean`) as
`-(1/2) log (area(C) · ‖u‖² / π)` (in Yuan–Zhang's `(2π)^{-1}` normalization). -/
def ratFaltingsHeight (P : New.Parameters ℚ) : ℝ :=
  -(1 / 2 : ℝ) *
    Real.log ((P.cmCurve.galConjugateOfFix (.refl ℂ) rfl).area * ‖P.chowlaSelbergUnit‖ ^ 2 / Real.pi)

/-- Galois invariance across all complex conjugations fixing `I * √P.d` (`CMLattice.chowla_selberg`). -/
theorem ratFaltingsHeight_eq_galConjugate (P : New.Parameters ℚ) (σ : ℂ ≃+* ℂ)
    (hσ : σ (Complex.I * Real.sqrt P.d) = Complex.I * Real.sqrt P.d) :
    ratFaltingsHeight P =
      -(1 / 2 : ℝ) *
        Real.log ((P.cmCurve.galConjugateOfFix σ hσ).area * ‖σ P.chowlaSelbergUnit‖ ^ 2 / Real.pi) := by
  have h1 := P.area_mul_norm_chowlaSelbergUnit_sq (.refl ℂ) rfl
  have h2 := P.area_mul_norm_chowlaSelbergUnit_sq σ hσ
  simp only [RingEquiv.refl_apply] at h1
  rw [ratFaltingsHeight, h1, ← h2]

/-- **Exact Colmez formula at `k = ℚ` proved unconditionally from `Lib/CM/ChowlaSelberg.lean` and
`P.averagedColmez_reflection_quadChar`:**
`ratFaltingsHeight P = -(1/2) Re (L'/L)(0, P.quadChar) - (1/4) log(|d_{P.F}| / |d_ℚ|)`. -/
theorem ratFaltingsHeight_eq_colmez (P : New.Parameters ℚ) :
    ratFaltingsHeight P =
      -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL ℚ P.quadChar) 0).re -
        (1 / 4 : ℝ) * Real.log (((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr ℚ).natAbs : ℝ)) := by
  have hcs := P.area_mul_norm_chowlaSelbergUnit_sq (.refl ℂ) rfl
  simp only [RingEquiv.refl_apply] at hcs
  have hd_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hsq_pos : 0 < Real.sqrt P.d := Real.sqrt_pos.2 hd_pos
  have h_log_val :
      Real.log ((P.cmCurve.galConjugateOfFix (.refl ℂ) rfl).area * ‖P.chowlaSelbergUnit‖ ^ 2 / Real.pi) =
        chowlaSelbergConst P.d + Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log P.d := by
    rw [hcs, mul_assoc, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      Real.log_mul (Real.exp_pos _).ne' (div_pos (by positivity) hsq_pos).ne',
      Real.log_exp, Real.log_div (by positivity) hsq_pos.ne', Real.log_sqrt hd_pos.le]
    ring
  have h_refl := P.averagedColmez_reflection_quadChar
  have h_col : P.colmezConst = chowlaSelbergConst P.d :=
    P.colmezConst_eq_chowlaSelbergConst_of_finrank_eq_one (Module.finrank_self ℚ)
  have h_dq : (NumberField.discr ℚ).natAbs = 1 := by simp
  have h_dF : (NumberField.discr P.F).natAbs = P.d := by
    rw [P.natAbs_discr_F_eq, h_dq]; ring
  have h_abs_dq : ((|NumberField.discr ℚ| : ℤ) : ℝ) = 1 := by
    rw [Int.abs_eq_natAbs, h_dq]; simp
  rw [h_abs_dq, one_mul, Module.finrank_self, Nat.cast_one, h_col] at h_refl
  rw [ratFaltingsHeight, h_log_val, h_dF, h_dq, Nat.cast_one, div_one]
  linarith

/-- **P2a — Unconditional `k = ℚ` `ERH.YuanZhangAveraged` proved directly from `ChowlaSelberg`.** -/
theorem yuanZhangAveraged_rat (P : New.Parameters ℚ) :
    ERH.YuanZhangAveraged P (fun _ ↦ ratFaltingsHeight P) where
  gal_invariant _ _ := rfl
  avg_eq := by
    have : Nonempty P.BottomCMType := P.nonempty_bottomCMType
    have hcard : (Fintype.card P.BottomCMType : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
    exact ratFaltingsHeight_eq_colmez P

private lemma isTorsionFree_int_of_ringOfIntegers {F : Type} [Field F] [NumberField F]
    (U : Type) [AddCommGroup U] [Module (𝓞 F) U] [Module.IsTorsionFree (𝓞 F) U] :
    Module.IsTorsionFree ℤ U := by
  refine Module.isTorsionFree_iff_smul_eq_zero.2 fun {n u} hnu ↦ ?_
  have h1 : (n : 𝓞 F) • u = 0 := by rwa [Int.cast_smul_eq_zsmul]
  rcases smul_eq_zero.1 h1 with hn | hu
  · exact Or.inl (Int.cast_eq_zero.1 hn)
  · exact Or.inr hu

open CategoryTheory in
/-- **P2c — Unconditional `k = ℚ` `SerreTensorHeight P.F`** (`(finrank ℤ U / 2) * ratFaltingsHeight P`). -/
def serreTensorHeight_rat (P : New.Parameters ℚ) : ERH.VacuumDescent.SerreTensorHeight P.F where
  height U := ((Module.finrank ℤ U : ℝ) / 2) * ratFaltingsHeight P
  equiv U V _ _ _ _ e := by
    rw [LinearEquiv.finrank_eq (e.restrictScalars ℤ)]
  power U _ _ n := by
    have : Module.Finite ℤ U := Module.Finite.trans (𝓞 P.F) U
    have : Module.IsTorsionFree ℤ U := isTorsionFree_int_of_ringOfIntegers (F := P.F) U
    have : Module.Free ℤ U := Module.free_of_finite_type_torsion_free'
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.cast_mul]
    ring

open CategoryTheory in
open scoped nonZeroDivisors in
/-- **P2d — Unconditional `k = ℚ` discharge of the exact `YuanZhangAveraged` argument of
`EndpointInputs.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:519`):** for ANY nonzero
fractional ideal `J` of `P.F`, `Module.finrank ℤ J = 2` so `serreTensorHeight_rat P` satisfies
`ERH.YuanZhangAveraged P` directly from `Lib/CM/ChowlaSelberg.lean`. -/
theorem yuanZhangAveraged_serreTensorHeight_rat (P : New.Parameters ℚ)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0) :
    ERH.YuanZhangAveraged P (fun _ ↦
      (serreTensorHeight_rat P).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))) := by
  have hfin : Module.finrank ℤ ↥(J : Submodule (𝓞 P.F) P.F) = 2 := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (FractionalIdeal.coeToSubmodule_eq_bot.not.mpr hJ)
    obtain ⟨x, hx_mem, hx_le⟩ := J.isFractional
    have hx_ne : (x : P.F) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero hx_mem (RingOfIntegers.ext h0)
    have hfg : (J : Submodule (𝓞 P.F) P.F).FG := J.fg_of_isNoetherianRing le_rfl
    have : Module.Finite (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F) := Module.Finite.of_fg hfg
    have : Module.Finite ℤ ↥(J : Submodule (𝓞 P.F) P.F) := Module.Finite.trans (𝓞 P.F) _
    have : Module.IsTorsionFree ℤ ↥(J : Submodule (𝓞 P.F) P.F) :=
      isTorsionFree_int_of_ringOfIntegers (F := P.F) _
    have : Module.Free ℤ ↥(J : Submodule (𝓞 P.F) P.F) := Module.free_of_finite_type_torsion_free'
    -- Injection `𝓞 P.F →ₗ[ℤ] J` via `r ↦ r • a`.
    let f1 : 𝓞 P.F →ₗ[ℤ] ↥(J : Submodule (𝓞 P.F) P.F) :=
      { toFun := fun r ↦ ⟨r • a, (J : Submodule (𝓞 P.F) P.F).smul_mem r ha_mem⟩
        map_add' := fun r₁ r₂ ↦ Subtype.ext (add_smul r₁ r₂ a)
        map_smul' := fun n r ↦ Subtype.ext (smul_assoc n r a) }
    have hf1_inj : Function.Injective f1 := by
      intro r₁ r₂ h
      have h' : (r₁ : P.F) * a = (r₂ : P.F) * a := congrArg Subtype.val h
      exact RingOfIntegers.ext (mul_right_cancel₀ ha_ne h')
    -- Injection `J →ₗ[ℤ] 𝓞 P.F` via `y ↦ x * y`.
    let f2 : ↥(J : Submodule (𝓞 P.F) P.F) →ₗ[ℤ] 𝓞 P.F :=
      { toFun := fun y ↦ ⟨(x : P.F) * y.1, by
          obtain ⟨r, hr⟩ := hx_le y.1 y.2
          have hr' : (r : P.F) = (x : P.F) * y.1 := hr
          rw [← hr']
          exact r.2⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add (x : P.F) y₁.1 y₂.1)
        map_smul' := fun n y ↦ Subtype.ext (by
          change (x : P.F) * (n • y.1) = n • ((x : P.F) * y.1)
          exact mul_smul_comm n (x : P.F) y.1) }
    have hf2_inj : Function.Injective f2 := by
      intro y₁ y₂ h
      have h' : (x : P.F) * y₁.1 = (x : P.F) * y₂.1 := congrArg ((↑) : 𝓞 P.F → P.F) h
      exact Subtype.ext (mul_left_cancel₀ hx_ne h')
    have h_OF : Module.finrank ℤ (𝓞 P.F) = 2 := by
      rw [RingOfIntegers.rank]
      convert P.finrank_k_F
      exact Subsingleton.elim _ _
    have h_le1 : Module.finrank ℤ (𝓞 P.F) ≤ Module.finrank ℤ ↥(J : Submodule (𝓞 P.F) P.F) :=
      LinearMap.finrank_le_finrank_of_injective hf1_inj
    have h_le2 : Module.finrank ℤ ↥(J : Submodule (𝓞 P.F) P.F) ≤ Module.finrank ℤ (𝓞 P.F) :=
      LinearMap.finrank_le_finrank_of_injective hf2_inj
    omega
  have h_eq : (fun _ : P.BottomCMType ↦
      (serreTensorHeight_rat P).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))) =
      fun _ ↦ ratFaltingsHeight P := by
    ext _
    simp [serreTensorHeight_rat, hfin]
  rw [h_eq]
  exact yuanZhangAveraged_rat P

end ERH

/-! ## §3. Unconditional General-`k` Proof of Yuan–Zhang Corollary 2.6 (`(1/4) log |discr k|`) -/

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- For EVERY totally real `k`, EVERY `P : Parameters k`, EVERY prime `p ≠ P.d` (including `p = 2`
and EVERY `p ∣ discr k`), and EVERY embedding `τ : P.F →ₐ[ℚ] ℂ`, `τ P.rF` is a `p`-adic unit! -/
theorem norm_iota_rF_eq_one_of_ne_d (P : Parameters k) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hpd : p ≠ P.d) (τ : P.F →ₐ[ℚ] ℂ) :
    ‖(ιₚ (τ P.rF) : ℂ_[p])‖ = 1 := by
  have h_le (ψ : k →ₐ[ℚ] ℂ) : ‖(ιₚ (ψ (P.δ : k)) : ℂ_[p])‖ ≤ 1 := by
    have h_int : IsIntegral ℤ (ψ (P.δ : k)) := P.δ.2.map ψ.toRingHom.toIntAlgHom
    exact norm_le_one_of_isIntegral ιₚ h_int
  have h_prod_eq : ∏ ψ : k →ₐ[ℚ] ℂ, ψ (P.δ : k) = (Algebra.norm ℤ P.δ : ℂ) := by
    have h1 := Algebra.norm_eq_prod_embeddings (E := ℂ) (K := ℚ) (L := k) (P.δ : k)
    have h2 : Algebra.norm ℚ (P.δ : k) = (Algebra.norm ℤ P.δ : ℚ) :=
      (Algebra.coe_norm_int P.δ).symm
    have h3 : (algebraMap ℚ ℂ) (Algebra.norm ℚ (P.δ : k)) = (Algebra.norm ℤ P.δ : ℂ) := by
      rw [h2]; simp
    exact h1.symm.trans h3
  have h_norm_d : ‖(ιₚ (Algebra.norm ℤ P.δ : ℂ) : ℂ_[p])‖ = 1 := by
    have h_abs : (Algebra.norm ℤ P.δ).natAbs = P.d := by
      rw [Parameters.d, Ideal.absNorm_span_singleton]
    have h_eq_pm : (Algebra.norm ℤ P.δ : ℂ) = (P.d : ℂ) ∨ (Algebra.norm ℤ P.δ : ℂ) = -(P.d : ℂ) := by
      rcases Int.natAbs_eq (Algebra.norm ℤ P.δ) with h | h
      · left; exact_mod_cast h.trans (by rw [h_abs])
      · right; exact_mod_cast h.trans (by rw [h_abs])
    have hcop : p.Coprime P.d := (Nat.coprime_primes hp.out P.d_prime).2 hpd
    rcases h_eq_pm with h | h
    · rw [h, map_natCast]; exact hcop.norm_natCast_eq_one ℂ_[p]
    · rw [h, map_neg, norm_neg, map_natCast]; exact hcop.norm_natCast_eq_one ℂ_[p]
  have h_prod_one : ∏ ψ : k →ₐ[ℚ] ℂ, ‖(ιₚ (ψ (P.δ : k)) : ℂ_[p])‖ = 1 := by
    rw [← norm_prod, ← map_prod, h_prod_eq, h_norm_d]
  have h_δ_one : ‖(ιₚ (P.embResK τ (P.δ : k)) : ℂ_[p])‖ = 1 := by
    by_contra hne
    have hlt : ‖(ιₚ (P.embResK τ (P.δ : k)) : ℂ_[p])‖ < 1 :=
      lt_of_le_of_ne (h_le (P.embResK τ)) hne
    have h_prod_lt : ∏ ψ : k →ₐ[ℚ] ℂ, ‖(ιₚ (ψ (P.δ : k)) : ℂ_[p])‖ < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (P.embResK τ))]
      have h_rest : ∏ ψ ∈ Finset.univ.erase (P.embResK τ), ‖(ιₚ (ψ (P.δ : k)) : ℂ_[p])‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun ψ _ ↦ norm_nonneg _) (fun ψ _ ↦ h_le ψ)
      have h_rest_nn : 0 ≤ ∏ ψ ∈ Finset.univ.erase (P.embResK τ), ‖(ιₚ (ψ (P.δ : k)) : ℂ_[p])‖ :=
        Finset.prod_nonneg fun ψ _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (ιₚ (P.embResK τ (P.δ : k)) : ℂ_[p])]
    linarith
  have h_sq : ‖(ιₚ (τ P.rF) : ℂ_[p])‖ ^ 2 = 1 := by
    rw [← norm_pow, ← map_pow, ← map_pow, P.rF_sq, map_neg, map_neg, norm_neg]
    exact h_δ_one
  have h_nn : 0 ≤ ‖(ιₚ (τ P.rF) : ℂ_[p])‖ := norm_nonneg _
  nlinarith

/-- **Ultrametric CM-branch separation for EVERY totally real `k` and EVERY prime `p ≠ P.d`
(including `p = 2` and EVERY `p ∣ discr k`!):**
if `ψ₁, ψ₂ : k →ₐ[ℚ] ℂ` agree modulo `p` on `𝓞 k`, then there is a UNIQUE sign `χ ∈ ℤˣ` such
that `‖ιₚ (τ₁ P.betaF - τ₂ P.betaF)‖ < 1 ↔ s₁ * s₂ = χ`, and for the opposite branch
`‖ιₚ (τ₁ P.betaF - τ₂ P.betaF)‖ = 1`! -/
theorem existsUnique_sign_norm_betaF_sub_lt_one (P : Parameters k)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hpd : p ≠ P.d)
    {ψ₁ ψ₂ : k →ₐ[ℚ] ℂ}
    (hagree : ∀ x : 𝓞 k, ‖(ιₚ (ψ₁ (x : k) - ψ₂ (x : k)) : ℂ_[p])‖ < 1) :
    ∃! χ : ℤˣ, ∀ s₁ s₂ : ℤˣ,
      (‖(ιₚ (P.embOfSign ψ₁ s₁ (P.betaF : P.F) - P.embOfSign ψ₂ s₂ (P.betaF : P.F)) : ℂ_[p])‖ < 1 ↔
        s₁ * s₂ = χ) ∧
      (s₁ * s₂ ≠ χ →
        ‖(ιₚ (P.embOfSign ψ₁ s₁ (P.betaF : P.F) - P.embOfSign ψ₂ s₂ (P.betaF : P.F)) : ℂ_[p])‖ = 1) := by
  let c : 𝓞 k := P.four_dvd_one_add_δ.choose
  have hc_spec : 1 + P.δ = 4 * c := P.four_dvd_one_add_δ.choose_spec
  have hbeta_eq : (P.betaF : P.F) ^ 2 - (P.betaF : P.F) + algebraMap k P.F (c : k) = 0 := by
    have hcF : (4 : P.F) * algebraMap k P.F (c : k) = 1 + algebraMap k P.F (P.δ : k) := by
      have h1 := congrArg (fun x : 𝓞 k ↦ algebraMap k P.F (x : k)) hc_spec
      simp only [map_add, map_one, map_mul, map_ofNat] at h1
      exact h1.symm
    have h4 : (4 : P.F) ≠ 0 := by norm_num
    have h_mul : (4 : P.F) * ((P.betaF : P.F) ^ 2 - (P.betaF : P.F) + algebraMap k P.F (c : k)) = 0 := by
      have h_coe : (P.betaF : P.F) = (1 + P.rF) / 2 := rfl
      rw [h_coe]
      calc (4 : P.F) * (((1 + P.rF) / 2) ^ 2 - (1 + P.rF) / 2 + algebraMap k P.F (c : k))
          = (4 : P.F) * (((1 + P.rF) / 2) ^ 2 - (1 + P.rF) / 2) + (4 : P.F) * algebraMap k P.F (c : k) := by
              ring
        _ = (P.rF ^ 2 - 1) + (1 + algebraMap k P.F (P.δ : k)) := by rw [hcF]; ring
        _ = 0 := by rw [P.rF_sq]; ring
    exact (mul_eq_zero.1 h_mul).resolve_left h4
  have hbeta_star (τ : P.F →ₐ[ℚ] ℂ) :
      τ (P.betaF : P.F) + P.conjEmb τ (P.betaF : P.F) = 1 := by
    have h1 : P.conjEmb τ (P.betaF : P.F) = τ (star (P.betaF : P.F)) := by
      change star (τ.toRingHom (P.betaF : P.F)) = _
      exact (map_star_complex τ.toRingHom _).symm
    rw [h1, ← map_add]
    have hsum : (P.betaF : P.F) + star (P.betaF : P.F) = 1 := by
      have h2 := congrArg ((↑) : 𝓞 P.F → P.F) P.betaF_add_star
      simpa [New.coe_star_ringOfIntegers] using h2
    rw [hsum, map_one]
  have hbeta_sub_star (τ : P.F →ₐ[ℚ] ℂ) :
      τ (P.betaF : P.F) - P.conjEmb τ (P.betaF : P.F) = τ P.rF := by
    have h1 : P.conjEmb τ (P.betaF : P.F) = τ (star (P.betaF : P.F)) := by
      change star (τ.toRingHom (P.betaF : P.F)) = _
      exact (map_star_complex τ.toRingHom _).symm
    rw [h1, ← map_sub]
    congr 1
    have h_coe : (P.betaF : P.F) = (1 + P.rF) / 2 := rfl
    rw [h_coe, star_div₀, star_add, star_one, P.star_rF,
      show star (2 : P.F) = 2 from map_ofNat (starRingEnd P.F) 2]
    ring
  have hbeta_mul_star (τ : P.F →ₐ[ℚ] ℂ) :
      τ (P.betaF : P.F) * P.conjEmb τ (P.betaF : P.F) = P.embResK τ (c : k) := by
    have h1 : P.conjEmb τ (P.betaF : P.F) = 1 - τ (P.betaF : P.F) := by
      linear_combination hbeta_star τ
    rw [h1]
    have h2 := congrArg τ hbeta_eq
    simp only [map_add, map_sub, map_pow, map_zero] at h2
    change τ (P.betaF : P.F) * (1 - τ (P.betaF : P.F)) = τ (algebraMap k P.F (c : k))
    linear_combination -h2
  -- Key symmetry: flipping both signs preserves `‖u₁ - u₂‖`.
  have h_flip_norm (s₁ s₂ : ℤˣ) :
      ‖(ιₚ (P.embOfSign ψ₁ (-s₁) (P.betaF : P.F) - P.embOfSign ψ₂ (-s₂) (P.betaF : P.F)) : ℂ_[p])‖ =
        ‖(ιₚ (P.embOfSign ψ₁ s₁ (P.betaF : P.F) - P.embOfSign ψ₂ s₂ (P.betaF : P.F)) : ℂ_[p])‖ := by
    rw [P.embOfSign_neg, P.embOfSign_neg]
    have h1 := hbeta_star (P.embOfSign ψ₁ s₁)
    have h2 := hbeta_star (P.embOfSign ψ₂ s₂)
    have h_eq :
        P.conjEmb (P.embOfSign ψ₁ s₁) (P.betaF : P.F) - P.conjEmb (P.embOfSign ψ₂ s₂) (P.betaF : P.F) =
          -(P.embOfSign ψ₁ s₁ (P.betaF : P.F) - P.embOfSign ψ₂ s₂ (P.betaF : P.F)) := by
      linear_combination h1 - h2
    rw [h_eq, map_neg, norm_neg]
  -- Dichotomy for `(1, 1)` vs `(1, -1)`.
  have hbeta_norm (τ : P.F →ₐ[ℚ] ℂ) : ‖(ιₚ (τ (P.betaF : P.F)) : ℂ_[p])‖ ≤ 1 :=
    norm_le_one_of_isIntegral ιₚ (P.betaF.2.map τ.toRingHom.toIntAlgHom)
  set d₁ : ℂ_[p] := ιₚ (P.embOfSign ψ₁ 1 (P.betaF : P.F) - P.embOfSign ψ₂ 1 (P.betaF : P.F))
  set d₂ : ℂ_[p] := ιₚ (P.embOfSign ψ₁ 1 (P.betaF : P.F) - P.embOfSign ψ₂ (-1) (P.betaF : P.F))
  have hd₁_le : ‖d₁‖ ≤ 1 := by
    dsimp only [d₁]
    rw [map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hbeta_norm _) (by rw [norm_neg]; exact hbeta_norm _))
  have hd₂_le : ‖d₂‖ ≤ 1 := by
    dsimp only [d₂]
    rw [map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hbeta_norm _) (by rw [norm_neg]; exact hbeta_norm _))
  have h_diff_one : ‖d₂ - d₁‖ = 1 := by
    have h_eq : d₂ - d₁ = ιₚ (P.embOfSign ψ₂ 1 P.rF) := by
      dsimp only [d₁, d₂]
      rw [← map_sub, P.embOfSign_neg_one]
      congr 1
      linear_combination hbeta_sub_star (P.embOfSign ψ₂ 1)
    rw [h_eq]
    exact P.norm_iota_rF_eq_one_of_ne_d hpd _
  have h_prod_lt : ‖d₁‖ * ‖d₂‖ < 1 := by
    have h_prod_eq : d₁ * d₂ = ιₚ (ψ₂ (c : k) - ψ₁ (c : k)) := by
      dsimp only [d₁, d₂]
      rw [← map_mul, P.embOfSign_neg_one]
      congr 1
      have h1 := congrArg (P.embOfSign ψ₁ 1) hbeta_eq
      simp only [map_add, map_sub, map_pow, map_zero, P.embOfSign_algebraMap] at h1
      have h2 := hbeta_star (P.embOfSign ψ₂ 1)
      have h3 := hbeta_mul_star (P.embOfSign ψ₂ 1)
      rw [P.embResK_embOfSign] at h3
      linear_combination h1 + h3 - P.embOfSign ψ₁ 1 (P.betaF : P.F) * h2
    rw [← norm_mul, h_prod_eq]
    have h_neg : ψ₂ (c : k) - ψ₁ (c : k) = -(ψ₁ (c : k) - ψ₂ (c : k)) := by ring
    rw [h_neg, map_neg, norm_neg]
    exact hagree c
  have h_max_one : max ‖d₁‖ ‖d₂‖ = 1 := by
    apply le_antisymm (max_le hd₁_le hd₂_le)
    rw [← h_diff_one, sub_eq_add_neg]
    calc ‖d₂ + -d₁‖ ≤ max ‖d₂‖ ‖-d₁‖ := IsUltrametricDist.norm_add_le_max d₂ (-d₁)
      _ = max ‖d₁‖ ‖d₂‖ := by rw [norm_neg, max_comm]
  have h_dich : (‖d₁‖ < 1 ∧ ‖d₂‖ = 1) ∨ (‖d₂‖ < 1 ∧ ‖d₁‖ = 1) := by
    rcases max_cases ‖d₁‖ ‖d₂‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · have h1 : ‖d₁‖ = 1 := hmax.symm.trans h_max_one
      rw [h1, one_mul] at h_prod_lt
      exact Or.inr ⟨h_prod_lt, h1⟩
    · have h2 : ‖d₂‖ = 1 := hmax.symm.trans h_max_one
      rw [h2, mul_one] at h_prod_lt
      exact Or.inl ⟨h_prod_lt, h2⟩
  -- Helper evaluating norm on arbitrary `(s₁, s₂)` in terms of `d₁` and `d₂`.
  have h_eval (s₁ s₂ : ℤˣ) :
      ‖(ιₚ (P.embOfSign ψ₁ s₁ (P.betaF : P.F) - P.embOfSign ψ₂ s₂ (P.betaF : P.F)) : ℂ_[p])‖ =
        if s₁ * s₂ = 1 then ‖d₁‖ else ‖d₂‖ := by
    rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or s₂ with rfl | rfl
    · simp [d₁]
    · simp [d₂]
    · have hfl := h_flip_norm 1 (-1)
      simp only [neg_neg] at hfl
      rw [hfl]; simp [d₂]
    · have heq : (-1 : ℤˣ) * (-1) = 1 := by decide
      have hfl := h_flip_norm 1 1
      rw [hfl]; simp [d₁, heq]
  rcases h_dich with ⟨h1lt, h2eq⟩ | ⟨h2lt, h1eq⟩
  · refine ⟨1, fun s₁ s₂ ↦ ?_, fun χ' hχ' ↦ ?_⟩
    · rw [h_eval s₁ s₂]
      by_cases h : s₁ * s₂ = 1
      · simp [h, h1lt]
      · simp [h, h2eq]
    · exact ((hχ' 1 1).1.mp (by simpa [d₁] using h1lt)).symm
  · refine ⟨-1, fun s₁ s₂ ↦ ?_, fun χ' hχ' ↦ ?_⟩
    · rw [h_eval s₁ s₂]
      rcases Int.units_eq_one_or (s₁ * s₂) with h | h
      · have hne : (1 : ℤˣ) ≠ -1 := by decide
        simp [h, h1eq, hne]
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp [h, h2lt, hne]
    · exact ((hχ' 1 (-1)).1.mp (by simpa [d₂] using h2lt)).symm

end New.Parameters

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Combinatorial sign-partition pair average:** for any finite type `ι`, diagonal-zero weight
`w`, and target sign `χ i j ∈ ℤˣ`, averaging `∑_{i, j, ε i * ε j = χ i j} w i j` over all
`2 ^ |ι|` sign assignments `ε : ι → ℤˣ` yields `(1/2) * ∑_{i, j} w i j`. -/
theorem avg_signPartition_pairSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (hdiag : ∀ i, w i i = 0) (χ : ι → ι → ℤˣ) :
    (∑ ε : ι → ℤˣ, ∑ i : ι, ∑ j : ι, if ε i * ε j = χ i j then w i j else 0) /
        (2 : ℝ) ^ Fintype.card ι =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i j := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have h_swap :
      (∑ ε : ι → ℤˣ, ∑ i : ι, ∑ j : ι, if ε i * ε j = χ i j then w i j else 0) =
        ∑ i : ι, ∑ j : ι,
          ∑ ε : ι → ℤˣ, if ε i * ε j = χ i j then w i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_comm
  have h_pair (i j : ι) :
      (∑ ε : ι → ℤˣ, if ε i * ε j = χ i j then w i j else 0) =
        ((2 : ℝ) ^ Fintype.card ι / 2) * w i j := by
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · let flip : (ι → ℤˣ) ≃ (ι → ℤˣ) :=
        { toFun := fun ε t ↦ if t = i then -ε t else ε t
          invFun := fun ε t ↦ if t = i then -ε t else ε t
          left_inv := fun ε ↦ by ext t; by_cases h : t = i <;> simp [h]
          right_inv := fun ε ↦ by ext t; by_cases h : t = i <;> simp [h] }
      have h_flip_eq (ε : ι → ℤˣ) :
          (flip ε i * flip ε j = χ i j) ↔ ¬(ε i * ε j = χ i j) := by
        have hne : j ≠ i := Ne.symm hij
        simp only [flip, Equiv.coe_fn_mk, ite_true, ite_eq_right hne, neg_mul]
        rcases Int.units_eq_one_or (ε i * ε j) with h1 | h1 <;>
          rcases Int.units_eq_one_or (χ i j) with h2 | h2 <;> simp [h1, h2]
      let S : ℝ := ∑ ε : ι → ℤˣ, if ε i * ε j = χ i j then w i j else 0
      have h_compl : S = ∑ ε : ι → ℤˣ, if ¬(ε i * ε j = χ i j) then w i j else 0 := by
        dsimp only [S]
        exact (Fintype.sum_equiv flip
          (fun ε ↦ if ¬(ε i * ε j = χ i j) then w i j else 0)
          (fun ε ↦ if ε i * ε j = χ i j then w i j else 0)
          (fun ε ↦ by simp only [h_flip_eq ε])).symm
      have h_add : S + S = (2 : ℝ) ^ Fintype.card ι * w i j := by
        calc S + S = (∑ ε : ι → ℤˣ, if ε i * ε j = χ i j then w i j else 0) +
              (∑ ε : ι → ℤˣ, if ¬(ε i * ε j = χ i j) then w i j else 0) := by rw [← h_compl]
          _ = ∑ ε : ι → ℤˣ, ((if ε i * ε j = χ i j then w i j else 0) +
                (if ¬(ε i * ε j = χ i j) then w i j else 0)) := (Finset.sum_add_distrib).symm
          _ = ∑ _ε : ι → ℤˣ, w i j := Finset.sum_congr rfl fun ε _ ↦ by
                by_cases h : ε i * ε j = χ i j <;> simp [h]
          _ = (Fintype.card (ι → ℤˣ) : ℝ) * w i j := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (2 : ℝ) ^ Fintype.card ι * w i j := by
                rw [Fintype.card_fun]
                have h2 : Fintype.card ℤˣ = 2 := by decide
                rw [h2, Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [S] at h_add
      linarith
  rw [h_swap]
  simp_rw [h_pair, ← Finset.mul_sum]
  field_simp [h2_pos.ne']

/-- Single-prime branch-separated CM-type discriminant sum at a fixed `(p, ιₚ)`. -/
def cmTypeLocalDiscAtPrime (P : New.Parameters k) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (w : (k →ₐ[ℚ] ℂ) → (k →ₐ[ℚ] ℂ) → ℝ) (Φ : P.BottomCMType) : ℝ :=
  ∑ τ₁ : Φ.1, ∑ τ₂ : Φ.1,
    if ‖(New.ιₚ (τ₁.1 (P.betaF : P.F) - τ₂.1 (P.betaF : P.F)) : ℂ_[p])‖ < 1 then
      w (P.embResK τ₁.1) (P.embResK τ₂.1)
    else 0

/-- Exact single-prime average over all `2^[k : ℚ]` bottom CM types at any prime `p ≠ P.d`:
`(1 / 2^[k : ℚ]) ∑_Φ cmTypeLocalDiscAtPrime P p w Φ = (1/2) * ∑ ψ₁, ∑ ψ₂, w ψ₁ ψ₂`. -/
theorem avg_cmTypeLocalDiscAtPrime (P : New.Parameters k) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hpd : p ≠ P.d) (w : (k →ₐ[ℚ] ℂ) → (k →ₐ[ℚ] ℂ) → ℝ)
    (hdiag : ∀ ψ, w ψ ψ = 0)
    (hsupp : ∀ ψ₁ ψ₂, w ψ₁ ψ₂ ≠ 0 → ∀ x : 𝓞 k, ‖(New.ιₚ (ψ₁ (x : k) - ψ₂ (x : k)) : ℂ_[p])‖ < 1) :
    (∑ Φ : P.BottomCMType, cmTypeLocalDiscAtPrime P p w Φ) / (2 : ℝ) ^ Module.finrank ℚ k =
      (1 / 2 : ℝ) * ∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ, w ψ₁ ψ₂ := by
  have h_each (ε : (k →ₐ[ℚ] ℂ) → ℤˣ) :
      cmTypeLocalDiscAtPrime P p w (P.signToBottomCMTypeEquiv ε) =
        ∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ,
          if ‖(New.ιₚ (P.embOfSign ψ₁ (ε ψ₁) (P.betaF : P.F) -
              P.embOfSign ψ₂ (ε ψ₂) (P.betaF : P.F)) : ℂ_[p])‖ < 1 then
            w ψ₁ ψ₂
          else 0 := by
    let e : (k →ₐ[ℚ] ℂ) ≃ (P.signToBottomCMTypeEquiv ε).1 :=
      Equiv.ofBijective
        (fun ψ ↦ ⟨P.embOfSign ψ (ε ψ), P.mem_signToBottomCMTypeEquiv ε ψ⟩)
        ⟨fun ψ₁ ψ₂ h ↦ (Prod.mk.inj (P.embOfSign_injective (congrArg Subtype.val h))).1,
          fun ⟨τ, hτ⟩ ↦ by
            obtain ⟨ψ, -, hψ⟩ := Finset.mem_image.1 hτ
            exact ⟨ψ, Subtype.ext hψ⟩⟩
    unfold cmTypeLocalDiscAtPrime
    symm
    refine Fintype.sum_equiv e _ _ fun ψ₁ ↦ ?_
    refine Fintype.sum_equiv e _ _ fun ψ₂ ↦ ?_
    change (if ‖(New.ιₚ (P.embOfSign ψ₁ (ε ψ₁) (P.betaF : P.F) -
          P.embOfSign ψ₂ (ε ψ₂) (P.betaF : P.F)) : ℂ_[p])‖ < 1 then w ψ₁ ψ₂ else 0) =
      if ‖(New.ιₚ (P.embOfSign ψ₁ (ε ψ₁) (P.betaF : P.F) -
          P.embOfSign ψ₂ (ε ψ₂) (P.betaF : P.F)) : ℂ_[p])‖ < 1 then
        w (P.embResK (P.embOfSign ψ₁ (ε ψ₁))) (P.embResK (P.embOfSign ψ₂ (ε ψ₂)))
      else 0
    rw [New.Parameters.embResK_embOfSign, New.Parameters.embResK_embOfSign]
  have h_sum_eq :
      (∑ Φ : P.BottomCMType, cmTypeLocalDiscAtPrime P p w Φ) =
        ∑ ε : (k →ₐ[ℚ] ℂ) → ℤˣ, ∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ,
          if ‖(New.ιₚ (P.embOfSign ψ₁ (ε ψ₁) (P.betaF : P.F) -
              P.embOfSign ψ₂ (ε ψ₂) (P.betaF : P.F)) : ℂ_[p])‖ < 1 then
            w ψ₁ ψ₂
          else 0 := by
    calc (∑ Φ : P.BottomCMType, cmTypeLocalDiscAtPrime P p w Φ)
        = ∑ ε : (k →ₐ[ℚ] ℂ) → ℤˣ, cmTypeLocalDiscAtPrime P p w (P.signToBottomCMTypeEquiv ε) :=
            (Fintype.sum_equiv P.signToBottomCMTypeEquiv _ _ (fun _ ↦ rfl)).symm
      _ = _ := Finset.sum_congr rfl fun ε _ ↦ h_each ε
  let χ : (k →ₐ[ℚ] ℂ) → (k →ₐ[ℚ] ℂ) → ℤˣ := fun ψ₁ ψ₂ ↦
    if h : ∀ x : 𝓞 k, ‖(New.ιₚ (ψ₁ (x : k) - ψ₂ (x : k)) : ℂ_[p])‖ < 1 then
      (P.existsUnique_sign_norm_betaF_sub_lt_one hpd h).choose
    else 1
  have h_term (ε : (k →ₐ[ℚ] ℂ) → ℤˣ) (ψ₁ ψ₂ : k →ₐ[ℚ] ℂ) :
      (if ‖(New.ιₚ (P.embOfSign ψ₁ (ε ψ₁) (P.betaF : P.F) -
          P.embOfSign ψ₂ (ε ψ₂) (P.betaF : P.F)) : ℂ_[p])‖ < 1 then
        w ψ₁ ψ₂ else 0) =
        (if ε ψ₁ * ε ψ₂ = χ ψ₁ ψ₂ then w ψ₁ ψ₂ else 0) := by
    by_cases hw : w ψ₁ ψ₂ = 0
    · simp [hw]
    · have hagree := hsupp ψ₁ ψ₂ hw
      have hspec := ((P.existsUnique_sign_norm_betaF_sub_lt_one hpd hagree).choose_spec.1
        (ε ψ₁) (ε ψ₂)).1
      have hχ_eq : χ ψ₁ ψ₂ = (P.existsUnique_sign_norm_betaF_sub_lt_one hpd hagree).choose :=
        dite_eq_left hagree
      rw [hχ_eq]
      simp only [hspec]
  rw [h_sum_eq]
  simp_rw [h_term]
  have h_avg := avg_signPartition_pairSum w hdiag χ
  rwa [AlgHom.card ℚ k ℂ] at h_avg

/-- **Local branch-separated CM-type discriminant contribution** for `Φ : P.BottomCMType`:
sums `(1/2) * cmTypeLocalDiscAtPrime P p (w p) Φ` over all primes `p ∣ |discr k|`. -/
def cmTypeLocalDiscContribution (P : New.Parameters k)
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (w : ℕ → (k →ₐ[ℚ] ℂ) → (k →ₐ[ℚ] ℂ) → ℝ)
    (Φ : P.BottomCMType) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ p ∈ (NumberField.discr k).natAbs.primeFactors,
      if hp : p.Prime then
        let : Fact p.Prime := ⟨hp⟩
        let : New.PadicPlace p := pl p
        cmTypeLocalDiscAtPrime P p (w p) Φ
      else 0

/-- **P3 — Unconditional General Totally Real `k` Proof of Yuan–Zhang Corollary 2.6
(`(1 / 2^[k : ℚ]) ∑_{Φ} cmTypeLocalDiscContribution P pl w Φ = (1 / 4) log |discr k|`):**
holds for EVERY totally real number field `k` and EVERY `P : New.Parameters k`, given any
prime-wise local discriminant pair-weights `w p` supported on pairs agreeing mod `p` whose total
sum at each `p ∣ |discr k|` equals `v_p(|discr k|) * log p`! -/
theorem avg_cmTypeLocalDiscContribution_eq_quarter_log_discr (P : New.Parameters k)
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (w : ℕ → (k →ₐ[ℚ] ℂ) → (k →ₐ[ℚ] ℂ) → ℝ)
    (hdiag : ∀ p ψ, w p ψ ψ = 0)
    (hsupp : ∀ (p : ℕ) [Fact p.Prime] (ψ₁ ψ₂ : k →ₐ[ℚ] ℂ),
      letI : New.PadicPlace p := pl p
      w p ψ₁ ψ₂ ≠ 0 → ∀ x : 𝓞 k, ‖(New.ιₚ (ψ₁ (x : k) - ψ₂ (x : k)) : ℂ_[p])‖ < 1)
    (hsum : ∀ p ∈ (NumberField.discr k).natAbs.primeFactors,
      ∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ, w p ψ₁ ψ₂ =
        (padicValNat p (NumberField.discr k).natAbs : ℝ) * Real.log (p : ℝ)) :
    (∑ Φ : P.BottomCMType, cmTypeLocalDiscContribution P pl w Φ) /
        (Fintype.card P.BottomCMType : ℝ) =
      (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have h_prime (p : ℕ) (hp_mem : p ∈ (NumberField.discr k).natAbs.primeFactors) :
      (∑ Φ : P.BottomCMType,
        if hp : p.Prime then
          let : Fact p.Prime := ⟨hp⟩
          let : New.PadicPlace p := pl p
          cmTypeLocalDiscAtPrime P p (w p) Φ
        else 0) / (2 : ℝ) ^ Module.finrank ℚ k =
        (1 / 2 : ℝ) * ((padicValNat p (NumberField.discr k).natAbs : ℝ) * Real.log (p : ℝ)) := by
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ≠ P.d := by
      rintro rfl
      exact P.d_not_dvd_discr (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp_mem))
    let : Fact p.Prime := ⟨hp⟩
    let : New.PadicPlace p := pl p
    simp_rw [dite_eq_left hp]
    rw [avg_cmTypeLocalDiscAtPrime P p hpd (w p) (hdiag p) (hsupp p), hsum p hp_mem]
  have h_log_fact :
      ∑ p ∈ (NumberField.discr k).natAbs.primeFactors,
          (padicValNat p (NumberField.discr k).natAbs : ℝ) * Real.log (p : ℝ) =
        Real.log ((NumberField.discr k).natAbs : ℝ) := by
    have hne : (NumberField.discr k).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
    have hprod : ∏ p ∈ (NumberField.discr k).natAbs.primeFactors,
        p ^ padicValNat p (NumberField.discr k).natAbs = (NumberField.discr k).natAbs := by
      have hf := Nat.prod_factorization_pow_eq_self hne
      rw [Finsupp.prod, Nat.support_factorization] at hf
      refine (Finset.prod_congr rfl fun p hp ↦ ?_).trans hf
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
    have hprod_real :
        ((NumberField.discr k).natAbs : ℝ) =
          ∏ p ∈ (NumberField.discr k).natAbs.primeFactors,
            ((p : ℝ) ^ padicValNat p (NumberField.discr k).natAbs) := by
      exact_mod_cast hprod.symm
    rw [hprod_real, Real.log_prod fun p hp ↦ pow_ne_zero _
        (Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    exact Finset.sum_congr rfl fun p _ ↦ (Real.log_pow (p : ℝ) _).symm
  simp only [cmTypeLocalDiscContribution, ← Finset.mul_sum]
  rw [Finset.sum_comm, P.card_bottomCMType, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc,
    Finset.sum_div, Finset.sum_congr rfl h_prime, ← Finset.mul_sum, h_log_fact]
  ring

/-! ### §3b. Concrete Unconditional Monogenic `PowerBasis ℤ (𝓞 k)` Instance of Corollary 2.6 -/

/-- Literal Vandermonde pair-weight `w_pb p ψ₁ ψ₂ = -log ‖ιₚ (ψ₁ α - ψ₂ α)‖` (for `ψ₁ ≠ ψ₂`)
attached to any integral power basis `pb : PowerBasis ℤ (𝓞 k)` (covering `ℚ`, EVERY real
quadratic field `ℚ(√D)`, and EVERY monogenic totally real field `k`). -/
def monogenicDiscWeight (pb : PowerBasis ℤ (𝓞 k))
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (p : ℕ) (ψ₁ ψ₂ : k →ₐ[ℚ] ℂ) : ℝ :=
  if hp : p.Prime then
    let : Fact p.Prime := ⟨hp⟩
    let : New.PadicPlace p := pl p
    if ψ₁ = ψ₂ then 0
    else -Real.log ‖(New.ιₚ (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) : ℂ_[p])‖
  else 0

omit [NumberField.IsTotallyReal k] in
lemma monogenicDiscWeight_diag (pb : PowerBasis ℤ (𝓞 k))
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p) (p : ℕ) (ψ : k →ₐ[ℚ] ℂ) :
    monogenicDiscWeight pb pl p ψ ψ = 0 := by
  unfold monogenicDiscWeight
  by_cases hp : p.Prime <;> simp [hp]

omit [NumberField.IsTotallyReal k] in
lemma monogenicDiscWeight_supp (pb : PowerBasis ℤ (𝓞 k))
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (p : ℕ) [hp : Fact p.Prime] (ψ₁ ψ₂ : k →ₐ[ℚ] ℂ) :
    letI : New.PadicPlace p := pl p
    monogenicDiscWeight pb pl p ψ₁ ψ₂ ≠ 0 →
      ∀ x : 𝓞 k, ‖(New.ιₚ (ψ₁ (x : k) - ψ₂ (x : k)) : ℂ_[p])‖ < 1 := by
  let : New.PadicPlace p := pl p
  intro hne x
  have h12 : ψ₁ ≠ ψ₂ := by
    rintro rfl
    exact hne (monogenicDiscWeight_diag pb pl p ψ₁)
  have h_w : monogenicDiscWeight pb pl p ψ₁ ψ₂ =
      -Real.log ‖(New.ιₚ (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) : ℂ_[p])‖ := by
    unfold monogenicDiscWeight
    rw [dite_eq_left hp.out, ite_eq_right h12]
  have h_int_gen (ψ : k →ₐ[ℚ] ℂ) : ‖(New.ιₚ (ψ (pb.gen : k)) : ℂ_[p])‖ ≤ 1 :=
    New.norm_le_one_of_isIntegral New.ιₚ (pb.gen.2.map ψ.toRingHom.toIntAlgHom)
  have h_gen_le : ‖(New.ιₚ (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) : ℂ_[p])‖ ≤ 1 := by
    rw [map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h_int_gen ψ₁) (by rw [norm_neg]; exact h_int_gen ψ₂))
  have h_gen_lt : ‖(New.ιₚ (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) : ℂ_[p])‖ < 1 := by
    refine lt_of_le_of_ne h_gen_le fun heq ↦ hne ?_
    rw [h_w, heq, Real.log_one, neg_zero]
  -- By induction on `j`, `‖ιₚ (ψ₁ α^j - ψ₂ α^j)‖ < 1`.
  have h_pow_lt : ∀ j : ℕ, ‖(New.ιₚ (ψ₁ (pb.gen : k) ^ j - ψ₂ (pb.gen : k) ^ j) : ℂ_[p])‖ < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ n ih =>
      have h_id : ψ₁ (pb.gen : k) ^ (n + 1) - ψ₂ (pb.gen : k) ^ (n + 1) =
          (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) * ψ₁ (pb.gen : k) ^ n +
            ψ₂ (pb.gen : k) * (ψ₁ (pb.gen : k) ^ n - ψ₂ (pb.gen : k) ^ n) := by ring
      rw [h_id, map_add, map_mul, map_mul]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul, map_pow, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (h_int_gen ψ₁))).trans_lt h_gen_lt
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h_int_gen ψ₂)).trans_lt ih
  -- Express `x : 𝓞 k` in `pb.basis` (`∑ j, c j • pb.gen ^ j`) and apply ultrametric sum bound.
  have hx_repr : x = ∑ j : Fin pb.dim, (pb.basis.repr x j) • pb.gen ^ (j : ℕ) := by
    have h1 := (pb.basis.sum_repr x).symm
    refine h1.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [pb.basis_eq_pow]
  have hx_sub :
      New.ιₚ (ψ₁ (x : k) - ψ₂ (x : k)) =
        ∑ j : Fin pb.dim,
          ((pb.basis.repr x j : ℤ) : ℂ_[p]) *
            New.ιₚ (ψ₁ (pb.gen : k) ^ (j : ℕ) - ψ₂ (pb.gen : k) ^ (j : ℕ)) := by
    have hx_coe (ψ : k →ₐ[ℚ] ℂ) :
        ψ (x : k) = ∑ j : Fin pb.dim, ((pb.basis.repr x j : ℤ) : ℂ) * ψ (pb.gen : k) ^ (j : ℕ) := by
      change ψ (algebraMap (𝓞 k) k x) = _
      conv_lhs => rw [hx_repr]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, map_zsmul, zsmul_eq_mul, map_pow, map_pow]
    rw [hx_coe ψ₁, hx_coe ψ₂, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, map_mul, map_intCast]
  rw [hx_sub]
  have hlt_all : ∀ s : Finset (Fin pb.dim),
      ‖∑ j ∈ s, ((pb.basis.repr x j : ℤ) : ℂ_[p]) *
        New.ιₚ (ψ₁ (pb.gen : k) ^ (j : ℕ) - ψ₂ (pb.gen : k) ^ (j : ℕ))‖ < 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
      rw [norm_mul]
      have hc : ‖((pb.basis.repr x a : ℤ) : ℂ_[p])‖ ≤ 1 :=
        IsUltrametricDist.norm_intCast_le_one ℂ_[p] _
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt (h_pow_lt a)
  exact hlt_all Finset.univ

omit [NumberField.IsTotallyReal k] in
lemma monogenicDiscWeight_sum (pb : PowerBasis ℤ (𝓞 k))
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    {p : ℕ} (hp_mem : p ∈ (NumberField.discr k).natAbs.primeFactors) :
    ∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ, monogenicDiscWeight pb pl p ψ₁ ψ₂ =
      (padicValNat p (NumberField.discr k).natAbs : ℝ) * Real.log (p : ℝ) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  let : Fact p.Prime := ⟨hp⟩
  let : New.PadicPlace p := pl p
  -- Step 1 & 2: Lift `pb.basis` to a `ℚ`-basis of `k` and evaluate `NumberField.discr k` via Vandermonde.
  let bQ : Module.Basis (Fin pb.dim) ℚ k :=
    pb.basis.localizationLocalization ℚ (nonZeroDivisors ℤ) k
  have h_dim_card : Fintype.card (Fin pb.dim) = Fintype.card (k →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card ℚ k ℂ, ← RingOfIntegers.rank k,
      Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
  let e : Fin pb.dim ≃ (k →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq h_dim_card
  have h_discr_pb : Algebra.discr ℤ pb.basis = NumberField.discr k := by
    let b₀ := RingOfIntegers.basis k
    have h_card : Fintype.card (Fin pb.dim) = Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) := by
      rw [← Module.finrank_eq_card_basis pb.basis, ← Module.finrank_eq_card_basis b₀]
    let e₀ := Fintype.equivOfCardEq h_card
    let b₀' : Module.Basis (Fin pb.dim) ℤ (𝓞 k) := b₀.reindex e₀.symm
    let b₀'Q : Module.Basis (Fin pb.dim) ℚ k :=
      b₀'.localizationLocalization ℚ (nonZeroDivisors ℤ) k
    have h_eq1 : Algebra.discr ℤ b₀' = NumberField.discr k := by
      dsimp only [b₀', NumberField.discr, b₀]
      rw [Module.Basis.coe_reindex]
      exact Algebra.discr_reindex ℤ (RingOfIntegers.basis k) e₀.symm
    -- Compare via `embeddingsMatrixReindex` over `ℂ`: change-of-basis matrix in `GL_n(ℤ)` has `det² = 1`.
    have h_eq2_C : (Algebra.discr ℤ pb.basis : ℂ) = (Algebra.discr ℤ b₀' : ℂ) := by
      have h1 : (Algebra.discr ℤ pb.basis : ℚ) = Algebra.discr ℚ bQ :=
        (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) k pb.basis).symm
      have h2 : (Algebra.discr ℤ b₀' : ℚ) = Algebra.discr ℚ b₀'Q :=
        (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) k b₀').symm
      have h1c : (Algebra.discr ℤ pb.basis : ℂ) = (Algebra.embeddingsMatrixReindex ℚ ℂ bQ e).det ^ 2 := by
        have := congrArg (algebraMap ℚ ℂ) h1
        simpa only [map_intCast] using
          this.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e)
      have h2c : (Algebra.discr ℤ b₀' : ℂ) = (Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e).det ^ 2 := by
        have := congrArg (algebraMap ℚ ℂ) h2
        simpa only [map_intCast] using
          this.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b₀'Q e)
      let M : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := Matrix.transpose (b₀'.toMatrix pb.basis)
      have h_mul :
          Algebra.embeddingsMatrixReindex ℚ ℂ bQ e =
            M.map (Int.castRingHom ℂ) * Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e := by
        ext i j
        simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
          Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, M, bQ, b₀'Q,
          Module.Basis.localizationLocalization_apply, Int.coe_castRingHom]
        have hrepr := (Module.Basis.sum_repr b₀' (pb.basis i)).symm
        change (e j) (algebraMap (𝓞 k) k (pb.basis i)) = _
        conv_lhs => rw [hrepr]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_zsmul, map_zsmul, zsmul_eq_mul, Module.Basis.toMatrix_apply]
      have h_unit : IsUnit M.det := by
        dsimp only [M]
        rw [Matrix.det_transpose]
        exact isUnit_iff_exists_inv.2 ⟨(pb.basis.toMatrix b₀').det, by
          rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]⟩
      have h_sq : M.det ^ 2 = 1 := by
        rcases Int.isUnit_iff.1 h_unit with h | h <;> simp [h]
      have h_det_map : (M.map (Int.castRingHom ℂ)).det = (M.det : ℂ) :=
        ((Int.castRingHom ℂ).map_det M).symm
      rw [h1c, h2c, h_mul, Matrix.det_mul, mul_pow, h_det_map, ← Int.cast_pow, h_sq,
        Int.cast_one, one_mul]
    exact (Int.cast_injective h_eq2_C).trans h_eq1
  have h_discr_eq :
      (NumberField.discr k : ℂ) =
        (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (e j (pb.gen : k) - e i (pb.gen : k))) ^ 2 := by
    have h1 : (NumberField.discr k : ℚ) = Algebra.discr ℚ bQ := by
      rw [← h_discr_pb]
      exact (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) k pb.basis).symm
    have h2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    have h3 : (NumberField.discr k : ℂ) = (Algebra.embeddingsMatrixReindex ℚ ℂ bQ e).det ^ 2 := by
      have h1c := congrArg (algebraMap ℚ ℂ) h1
      simpa only [map_intCast] using h1c.trans h2
    have h_mat : Matrix.transpose (Algebra.embeddingsMatrixReindex ℚ ℂ bQ e) =
        Matrix.vandermonde (fun j : Fin pb.dim ↦ e j (pb.gen : k)) := by
      ext j i
      simp only [Matrix.transpose_apply, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm,
        Algebra.embeddingsMatrix_apply, Matrix.vandermonde_apply, bQ,
        Module.Basis.localizationLocalization_apply, pb.basis_eq_pow, map_pow]
    rw [h3, ← Matrix.det_transpose, h_mat, Matrix.det_vandermonde]
  -- Step 3: Take `p`-adic norm via `ιₚ` and match the double product over `ψ₁ ≠ ψ₂`.
  have h_norm_prod :
      ∏ ψ₁ : k →ₐ[ℚ] ℂ, ∏ ψ₂ ∈ Finset.univ.erase ψ₁,
          ‖(New.ιₚ (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) : ℂ_[p])‖ =
        ‖(NumberField.discr k : ℂ_[p])‖ := by
    have h_lhs_reindex :
        (∏ ψ₁ : k →ₐ[ℚ] ℂ, ∏ ψ₂ ∈ Finset.univ.erase ψ₁,
            ‖(New.ιₚ (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) : ℂ_[p])‖) =
          ∏ i : Fin pb.dim, ∏ j ∈ Finset.univ.erase i,
            ‖(New.ιₚ (e i (pb.gen : k) - e j (pb.gen : k)) : ℂ_[p])‖ := by
      rw [← Fintype.prod_equiv e _ _ (fun i ↦ ?_)]
      refine Finset.prod_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ e.injective h)
        (fun ψ₂ hψ₂ ↦ ⟨e.symm ψ₂, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hψ₂).1
          (by simpa [h] using (e.apply_symm_apply ψ₂).symm), Finset.mem_univ _⟩,
          e.apply_symm_apply ψ₂⟩) (fun _ _ ↦ rfl)
      exact Finset.mem_erase.2 ⟨e.injective.ne (Finset.mem_erase.1 hj).1, Finset.mem_univ _⟩
    have h_split :
        (∏ i : Fin pb.dim, ∏ j ∈ Finset.univ.erase i,
            ‖(New.ιₚ (e i (pb.gen : k) - e j (pb.gen : k)) : ℂ_[p])‖) =
          (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i,
            ‖(New.ιₚ (e j (pb.gen : k) - e i (pb.gen : k)) : ℂ_[p])‖) ^ 2 := by
      have h_each (i : Fin pb.dim) :
          Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio, ne_iff_lt_or_gt, or_comm]
      have h_disj (i : Fin pb.dim) : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact lt_asymm (Finset.mem_Ioi.1 hj1) (Finset.mem_Iio.1 hj2)
      have h_sym (i j : Fin pb.dim) :
          ‖(New.ιₚ (e i (pb.gen : k) - e j (pb.gen : k)) : ℂ_[p])‖ =
            ‖(New.ιₚ (e j (pb.gen : k) - e i (pb.gen : k)) : ℂ_[p])‖ := by
        rw [← norm_neg, ← map_neg, neg_sub]
      simp_rw [h_each, Finset.prod_union (h_disj _), Finset.prod_mul_distrib, sq]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ h_sym i j
      · -- Swap `(i, j)` with `j < i` to `(j, i)` with `j < i`.
        have h_sigma1 :
            (∏ i : Fin pb.dim, ∏ j ∈ Finset.Iio i,
                ‖(New.ιₚ (e i (pb.gen : k) - e j (pb.gen : k)) : ℂ_[p])‖) =
              ∏ x ∈ (Finset.univ : Finset (Fin pb.dim × Fin pb.dim)).filter (fun x ↦ x.2 < x.1),
                ‖(New.ιₚ (e x.1 (pb.gen : k) - e x.2 (pb.gen : k)) : ℂ_[p])‖ := by
          rw [Finset.prod_filter, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp [Finset.mem_Iio]
        have h_sigma2 :
            (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i,
                ‖(New.ιₚ (e j (pb.gen : k) - e i (pb.gen : k)) : ℂ_[p])‖) =
              ∏ x ∈ (Finset.univ : Finset (Fin pb.dim × Fin pb.dim)).filter (fun x ↦ x.1 < x.2),
                ‖(New.ιₚ (e x.2 (pb.gen : k) - e x.1 (pb.gen : k)) : ℂ_[p])‖ := by
          rw [Finset.prod_filter, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp [Finset.mem_Ioi]
        rw [h_sigma1, h_sigma2]
        refine Finset.prod_bij (fun x _ ↦ (x.2, x.1)) (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun y hy ↦ ⟨(y.2, y.1), by simpa using hy, rfl⟩) (fun _ _ ↦ rfl)
        simpa using hx
    have h_rhs :
        (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i,
            ‖(New.ιₚ (e j (pb.gen : k) - e i (pb.gen : k)) : ℂ_[p])‖) ^ 2 =
          ‖(NumberField.discr k : ℂ_[p])‖ := by
      have h_map := congrArg (fun z : ℂ ↦ ‖(New.ιₚ z : ℂ_[p])‖) h_discr_eq
      simpa only [map_intCast, map_pow, map_prod, norm_pow, norm_prod] using h_map.symm
    rw [h_lhs_reindex, h_split, h_rhs]
  -- Step 4: Take `-Real.log` of `h_norm_prod` and equate with `padicValNat p |discr k| * log p`.
  have h_discr_ne : (NumberField.discr k : ℂ_[p]) ≠ 0 :=
    Int.cast_ne_zero.2 (NumberField.discr_ne_zero k)
  have h_each_ne (ψ₁ : k →ₐ[ℚ] ℂ) (ψ₂ : k →ₐ[ℚ] ℂ) (h : ψ₂ ≠ ψ₁) :
      ‖(New.ιₚ (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) : ℂ_[p])‖ ≠ 0 := by
    intro h0
    have h_zero : ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k) = 0 :=
      New.ιₚ.injective ((norm_eq_zero.1 h0).trans (map_zero New.ιₚ).symm)
    have h_eq_gen : ψ₁ (pb.gen : k) = ψ₂ (pb.gen : k) := sub_eq_zero.1 h_zero
    apply h
    have h_int_eq (r : 𝓞 k) : ψ₁ (r : k) = ψ₂ (r : k) := by
      have hr_repr : r = ∑ j : Fin pb.dim, (pb.basis.repr r j) • pb.gen ^ (j : ℕ) := by
        have h1 := (pb.basis.sum_repr r).symm
        refine h1.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [pb.basis_eq_pow]
      have h_eval (ψ : k →ₐ[ℚ] ℂ) :
          ψ (r : k) = ∑ j : Fin pb.dim, ((pb.basis.repr r j : ℤ) : ℂ) * ψ (pb.gen : k) ^ (j : ℕ) := by
        change ψ (algebraMap (𝓞 k) k r) = _
        conv_lhs => rw [hr_repr]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul, map_zsmul, zsmul_eq_mul, map_pow, map_pow]
      rw [h_eval ψ₁, h_eval ψ₂, h_eq_gen]
    ext a
    obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) a
    rw [map_div₀, map_div₀]
    exact congrArg₂ (· / ·) (h_int_eq r).symm (h_int_eq s).symm
  have h_sum_log :
      ∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ, monogenicDiscWeight pb pl p ψ₁ ψ₂ =
        -Real.log ‖(NumberField.discr k : ℂ_[p])‖ := by
    have h_inner (ψ₁ : k →ₐ[ℚ] ℂ) :
        ∑ ψ₂ : k →ₐ[ℚ] ℂ, monogenicDiscWeight pb pl p ψ₁ ψ₂ =
          -∑ ψ₂ ∈ Finset.univ.erase ψ₁,
            Real.log ‖(New.ιₚ (ψ₁ (pb.gen : k) - ψ₂ (pb.gen : k)) : ℂ_[p])‖ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ψ₁),
        monogenicDiscWeight_diag, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ψ₂ hψ₂ ↦ ?_
      have hne : ψ₁ ≠ ψ₂ := Ne.symm (Finset.mem_erase.1 hψ₂).1
      unfold monogenicDiscWeight
      rw [dite_eq_left hp, ite_eq_right hne]
    simp_rw [h_inner, Finset.sum_neg_distrib]
    rw [← h_norm_prod, Real.log_prod fun ψ₁ _ ↦
      Finset.prod_ne_zero_iff.2 fun ψ₂ hψ₂ ↦ h_each_ne ψ₁ ψ₂ (Finset.mem_erase.1 hψ₂).1]
    congr 1
    refine Finset.sum_congr rfl fun ψ₁ _ ↦ ?_
    exact (Real.log_prod fun ψ₂ hψ₂ ↦ h_each_ne ψ₁ ψ₂ (Finset.mem_erase.1 hψ₂).1).symm
  have h_norm_int :
      ‖(NumberField.discr k : ℂ_[p])‖ =
        ((p : ℝ)⁻¹) ^ padicValNat p (NumberField.discr k).natAbs := by
    have h_nat : ‖(NumberField.discr k : ℂ_[p])‖ = ‖((NumberField.discr k).natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr k) with h | h
      · conv_lhs => rw [h]
        rw [Int.cast_natCast]
      · conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [h_nat]
    have hne : (NumberField.discr k).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
    have h_val_eq : padicValNat p (NumberField.discr k).natAbs =
        (NumberField.discr k).natAbs.factorization p := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    rw [h_val_eq]
    have h_fac : (NumberField.discr k).natAbs =
        p ^ (NumberField.discr k).natAbs.factorization p *
          ((NumberField.discr k).natAbs / p ^ (NumberField.discr k).natAbs.factorization p) :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)).symm
    have h_cop : p.Coprime
        ((NumberField.discr k).natAbs / p ^ (NumberField.discr k).natAbs.factorization p) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have h_pow_dvd : p ^ ((NumberField.discr k).natAbs.factorization p + 1) ∣
          (NumberField.discr k).natAbs := by
        rw [pow_succ]
        conv_rhs => rw [h_fac]
        exact mul_dvd_mul_left _ hdvd
      have h_le := (hp.pow_dvd_iff_le_factorization hne).1 h_pow_dvd
      omega
    conv_lhs => rw [h_fac]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, h_cop.norm_natCast_eq_one ℂ_[p],
      mul_one, New.norm_p_eq_inv]
  rw [h_sum_log, h_norm_int, Real.log_pow, Real.log_inv]
  ring

/-- **P3b — Concrete Unconditional Yuan–Zhang Corollary 2.6 for EVERY monogenic totally real
field `k` (`pb : PowerBasis ℤ (𝓞 k)`, covering `ℚ` and EVERY real quadratic field `ℚ(√D)`):**
ZERO abstract pair-weights `w` — proves directly that the branch-separated Vandermonde discriminant
average over all `2^[k : ℚ]` bottom CM types equals `(1 / 4) * log |discr k|`! -/
theorem avg_cmTypeLocalDiscContribution_of_powerBasis_eq_quarter_log_discr
    (P : New.Parameters k) (pb : PowerBasis ℤ (𝓞 k))
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p) :
    (∑ Φ : P.BottomCMType,
        cmTypeLocalDiscContribution P pl (monogenicDiscWeight pb pl) Φ) /
        (Fintype.card P.BottomCMType : ℝ) =
      (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) :=
  avg_cmTypeLocalDiscContribution_eq_quarter_log_discr P pl (monogenicDiscWeight pb pl)
    (monogenicDiscWeight_diag pb pl)
    (fun p _ ψ₁ ψ₂ ↦ monogenicDiscWeight_supp pb pl p ψ₁ ψ₂)
    (fun _ hp ↦ monogenicDiscWeight_sum pb pl hp)

end ERH

end
