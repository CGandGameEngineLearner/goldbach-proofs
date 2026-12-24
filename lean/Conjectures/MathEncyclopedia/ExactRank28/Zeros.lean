import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Foundations
import Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct
import Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- RankBridge.Nonzero
section
noncomputable section
open NumberField DedekindZetaZeroFree OAI.NumberTheory.Transcendence
open Arith Arith.CFT
open scoped NumberField Classical
namespace Bach
variable {K : Type} [Field K] [NumberField K]
variable (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ)

def algebraicClassValue (a : ClassGroup (𝓞 K) →* ℂˣ) : ClassGroup (𝓞 K) →* qbar where
  toFun x := ⟨(a x : ℂ), by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (orderOf_pos x)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
    exact isAlgebraic_one⟩
  map_one' := Subtype.ext (by dsimp; rw [map_one]; rfl)
  map_mul' x y := Subtype.ext (by dsimp; rw [map_mul]; rfl)

def ideleClassChar (a : ClassGroup (𝓞 K) →* ℂˣ) : Hecke K where
  toMonoidHom := (algebraicClassValue a).comp Idele.classMap
  isOpen_ker := by
    exact (Idele.isLocallyConstant_classMap.comp (algebraicClassValue a)) {1}
  principal x := by
    change algebraicClassValue a (Idele.classMap (Idele.diag x)) = 1
    rw [Idele.classMap_diag, map_one]

lemma ideleClassChar_one_iff (a : ClassGroup (𝓞 K) →* ℂˣ) :
    ideleClassChar a = 1 ↔ a = 1 := by
  constructor
  · intro h
    ext c
    obtain ⟨x, rfl⟩ := Idele.classMap_surjective c
    have hu := congrArg (fun f : Hecke K => (f x : ℂ)) h
    exact hu
  · rintro rfl
    exact Hecke.ext (fun _ => Subtype.ext rfl)

lemma ideleClassChar_unramified (a : ClassGroup (𝓞 K) →* ℂˣ) (v : FinPlace K) :
    (ideleClassChar a).Unramified v := by
  apply Hecke.unramified_iff.mpr
  intro x hx
  change algebraicClassValue a (Idele.classMap (Idele.single (.fin v) x)) = 1
  rw [Idele.classMap_single, hx, zpow_zero, map_one]

lemma ideleClassChar_euler (v : FinPlace K) :
    ((ideleClassChar (classChar χ hχ)).euler v : ℂ) = χ v.asIdeal := by
  rw [Hecke.euler, ite_eq_left (ideleClassChar_unramified _ v)]
  change ((classChar χ hχ (Idele.classMap (Idele.single (.fin v) v.uniformizer)) : ℂˣ) : ℂ) = _
  rw [Idele.classMap_single, v.ord_uniformizer, zpow_one]
  exact classChar_mk0' hχ v.ne_bot

def rayIdealHom : Ideal (𝓞 K) →*₀ ℂ where
  toFun := χ.toFun
  map_one' := by rw [Ideal.one_eq_top]; exact char_top χ
  map_zero' := char_bot χ
  map_mul' := char_mul χ

lemma ideleClassChar_L {s : ℂ} (hs : 1 < s.re) :
    (ideleClassChar (classChar χ hχ)).L ∅ s =
      ∑' I : Ideal (𝓞 K), χ I * (I.absNorm : ℂ) ^ (-s) := by
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  apply ((ideleClassChar (classChar χ hχ)).L_empty_hasProd hs).unique
  simp_rw [Hecke.eulerDen, ideleClassChar_euler χ hχ]
  exact (Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct K
    (rayIdealHom χ) (evenChar_norm_le_one χ hχ) s hs).2.1

theorem ray_entire_ne (hχ : ERH.IsEvenRayChar χ) :
    ∃ L, New.IsEntireRayHeckeL K χ L ∧ ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0 := by
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  let ψ := ideleClassChar (classChar χ hχ)
  have he : ψ = 1 ↔ χ.IsPrincipal :=
    (ideleClassChar_one_iff _).trans (isPrincipal_iff_classChar_eq_one hχ).symm
  by_cases hp : χ.IsPrincipal
  · obtain ⟨Z, ha, hb, hc⟩ := Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis K
    refine ⟨Z, ⟨ha, fun s hs => ?_⟩, fun s hs hz => hs.ne' (hc s (by linarith) hz)⟩
    rw [ite_eq_left hp, hb s hs, ← ideleClassChar_L χ hχ hs, show ideleClassChar (classChar χ hχ) = 1 from he.mpr hp,
      OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K hs]
  · have hn : ψ ≠ 1 := he.not.mpr hp
    refine ⟨ψ.L ∅, ⟨fun s => (ψ.L_analyticAt ∅ (fun hh => (hn hh).elim)).differentiableAt,
      fun s hs => ?_⟩, fun s hs => ?_⟩
    · rw [ite_eq_right hp, one_mul, ideleClassChar_L χ hχ hs]
    · exact Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
        Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing
        K ψ ∅ s hs (.inr hn)

theorem evenRayNonzero (hχ : ERH.IsEvenRayChar χ) {s : ℂ} (hs : 1 / 2 < s.re) :
    New.entireRayHeckeL K χ s ≠ 0 := by
  obtain ⟨L, hL, hn⟩ := ray_entire_ne χ hχ
  have hex : ∃ F, New.IsEntireRayHeckeL K χ F := ⟨L, hL⟩
  have hF : New.IsEntireRayHeckeL K χ (New.entireRayHeckeL K χ) := by
    rw [New.entireRayHeckeL, dif_pos hex]
    exact hex.choose_spec
  have he : New.entireRayHeckeL K χ = L := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ))
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF.1)
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hL.1)
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact (hF.2 z hz).trans (hL.2 z hz).symm
  rw [he]
  exact hn s hs
end Bach
end
end

-- BachClassGroup.Zeros
section
noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate Classical

namespace Bach

lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl h2π)

lemma differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  have he : Complex.Gammaℝ = (fun s : ℂ => (Complex.Gammaℝ s)⁻¹)⁻¹ := by
    funext z; simp
  rw [he]; exact h

lemma differentiableAt_Gammaℂ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℂ s := by
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hG : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s fun m hm => ?_
    have : s.re = -(m : ℝ) := by rw [hm]; simp
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hc : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl h2π)
  have he : Complex.Gammaℂ = fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z := by
    funext z; exact Complex.Gammaℂ_def z
  rw [he]
  exact ((differentiableAt_const _).mul hc).mul hG

section

variable (K : Type) [Field K] [NumberField K]

lemma absDiscr_cast_ne_zero : (((|NumberField.discr K| : ℤ)) : ℂ) ≠ 0 :=
  Int.cast_ne_zero.mpr (abs_ne_zero.mpr (NumberField.discr_ne_zero K))

lemma zetaGammaFactor_ne_zero {s : ℂ} (hs : 0 < s.re) :
    AbelianQuotient.zetaGammaFactor K s ≠ 0 := by
  unfold AbelianQuotient.zetaGammaFactor
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)))
    (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos hs))
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (absDiscr_cast_ne_zero K))

lemma differentiableAt_zetaGammaFactor {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (AbelianQuotient.zetaGammaFactor K) s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (((|NumberField.discr K| : ℤ)) : ℂ) ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl (absDiscr_cast_ne_zero K))
  have he : AbelianQuotient.zetaGammaFactor K = fun z : ℂ =>
      (((|NumberField.discr K| : ℤ)) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ NumberField.InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ z ^ NumberField.InfinitePlace.nrComplexPlaces K := by
    funext z; rfl
  rw [he]
  exact (h1.mul ((differentiableAt_Gammaℝ_of_re_pos hs).pow _)).mul
    ((differentiableAt_Gammaℂ_of_re_pos hs).pow _)

lemma isEntireRayHeckeL_entireRayHeckeL [NumberField.IsTotallyReal K]
    (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ) :
    New.IsEntireRayHeckeL K χ (New.entireRayHeckeL K χ) := by
  by_cases h : ∃ L : ℂ → ℂ, New.IsEntireRayHeckeL K χ L
  · have he : New.entireRayHeckeL K χ = h.choose := by
      simp only [New.entireRayHeckeL, h, ↓reduceDIte]
    rw [he]; exact h.choose_spec
  · exfalso
    have he : New.entireRayHeckeL K χ = 0 := by
      simp only [New.entireRayHeckeL, h, ↓reduceDIte]
    have h1 := evenRayNonzero χ hχ
      (s := 1) (by norm_num)
    rw [he] at h1
    exact h1 rfl

theorem completedLZeros : CompletedLZeros K := by
  intro _ χ hχ Λ hΛ
  have hL := isEntireRayHeckeL_entireRayHeckeL K χ hχ
  have hnz : ∀ ρ : ℂ, 1 / 2 < ρ.re → New.entireRayHeckeL K χ ρ ≠ 0 := fun ρ hρ =>
    evenRayNonzero χ hχ hρ
  have hEq : ∀ s : ℂ, 0 < s.re → Λ s = (if χ.IsPrincipal then s else 1) *
      AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s := by
    have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hf : AnalyticOnNhd ℂ Λ {s : ℂ | 0 < s.re} :=
      hΛ.differentiable.differentiableOn.analyticOnNhd hU
    have hg : AnalyticOnNhd ℂ (fun s : ℂ => (if χ.IsPrincipal then s else 1) *
        AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s) {s : ℂ | 0 < s.re} := by
      refine DifferentiableOn.analyticOnNhd ?_ hU
      intro s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      have hp : DifferentiableAt ℂ (fun s : ℂ => if χ.IsPrincipal then s else 1) s := by
        by_cases hpr : χ.IsPrincipal
        · simp only [hpr, ↓reduceIte]; exact differentiableAt_id
        · simp only [hpr, ↓reduceIte]; exact differentiableAt_const _
      exact (hp.mul (differentiableAt_zetaGammaFactor K hs)).mul (hL.1 s)
    have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
    have hev : Λ =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ => (if χ.IsPrincipal then s else 1) *
        AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s := by
      have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with s hs
      rw [hΛ.eq_series s hs, hL.2 s hs]
      split_ifs <;> ring
    exact fun s hs => hf.eqOn_of_preconnected_of_eventuallyEq hg
      (convex_halfSpace_re_gt 0).isPreconnected h2 hev hs
  have hpos : ∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0 := by
    intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [hEq s hs0]
    refine mul_ne_zero (mul_ne_zero ?_ (zetaGammaFactor_ne_zero K hs0)) (hnz s hs)
    split_ifs
    · intro h0; rw [h0] at hs0; simp at hs0
    · exact one_ne_zero
  refine ⟨hL, hEq, ?_⟩
  intro s hs
  rcases lt_or_gt_of_ne hs with h | h
  · obtain ⟨W, -, hfe⟩ := hΛ.functional_equation
    have h1 : Λ (1 - conj s) ≠ 0 := hpos _ (by simp; linarith)
    intro h0
    have h2 := hfe s
    rw [h0, mul_zero] at h2
    exact h1 ((map_eq_zero _).mp h2)
  · exact hpos s h

end

end Bach
end
end

-- BachClassGroup.PositivityA.Divide
section
open Filter Topology
open scoped ComplexConjugate

namespace Bach.PositivityA

theorem exists_eq_pow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ analyticOrderAt f a) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z - a) ^ n * g z := by
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt (hf.analyticAt a)).1 hn
  refine ⟨Function.update (fun z => f z / (z - a) ^ n) a (g a), ?_, ?_⟩
  · intro z
    by_cases hz : z = a
    · rw [hz]
      have : Function.update (fun z => f z / (z - a) ^ n) a (g a) =ᶠ[𝓝 a] g := by
        filter_upwards [hfg] with w hw
        by_cases hwa : w = a
        · rw [hwa, Function.update_self]
        · rw [Function.update_of_ne hwa, hw, smul_eq_mul]
          exact mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.2 hwa))
      exact this.differentiableAt_iff.2 hg.differentiableAt
    · have : Function.update (fun w => f w / (w - a) ^ n) a (g a) =ᶠ[𝓝 z]
          fun w => f w / (w - a) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact Function.update_of_ne hw _ _
      refine this.differentiableAt_iff.2 ?_
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - a) ^ n) z := by fun_prop
      exact (hf z).div h1 (pow_ne_zero _ (sub_ne_zero.2 hz))
  · intro z
    by_cases hz : z = a
    · rw [hz, Function.update_self]
      simpa using hfg.self_of_nhds
    · rw [Function.update_of_ne hz]
      exact (mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.2 hz))).symm

def zeroProd (F : Finset ℂ) (n : ℂ → ℕ) (z : ℂ) : ℂ := ∏ ρ ∈ F, (z - ρ) ^ n ρ

theorem exists_eq_zeroProd_mul (F : Finset ℂ) (n : ℂ → ℕ) :
    ∀ {f : ℂ → ℂ}, Differentiable ℂ f → (∀ ρ ∈ F, (n ρ : ℕ∞) ≤ analyticOrderAt f ρ) →
      ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, f z = zeroProd F n z * q z := by
  induction F using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, fun z => by simp [zeroProd]⟩
  | insert a F ha ih =>
    intro f hf hord
    obtain ⟨g, hg, hfg⟩ := exists_eq_pow_mul hf a (hord a (Finset.mem_insert_self a F))
    have hpow : Differentiable ℂ (fun z : ℂ => (z - a) ^ n a) := by fun_prop
    have hg_ord : ∀ ρ ∈ F, (n ρ : ℕ∞) ≤ analyticOrderAt g ρ := by
      intro ρ hρ
      have hne : ρ ≠ a := fun h => ha (h ▸ hρ)
      have h1 : f = (fun z : ℂ => (z - a) ^ n a) * g := funext hfg
      have h2 : analyticOrderAt (fun z : ℂ => (z - a) ^ n a) ρ = 0 := by
        rw [(hpow.analyticAt ρ).analyticOrderAt_eq_zero]
        exact pow_ne_zero _ (sub_ne_zero.2 hne)
      have h3 := analyticOrderAt_mul (hpow.analyticAt ρ) (hg.analyticAt ρ)
      rw [← h1, h2, zero_add] at h3
      rw [← h3]
      exact hord ρ (Finset.mem_insert_of_mem hρ)
    obtain ⟨q, hq, hgq⟩ := ih hg hg_ord
    refine ⟨q, hq, fun z => ?_⟩
    rw [zeroProd, Finset.prod_insert ha, hfg z, hgq z, zeroProd, mul_assoc]

theorem norm_zeroProd_symm {F : Finset ℂ} {n : ℂ → ℕ} (hn : ∀ ρ ∈ F, n ρ ≠ 0 → ρ.re = 1 / 2)
    (z : ℂ) : ‖zeroProd F n (1 - conj z)‖ = ‖zeroProd F n z‖ := by
  simp only [zeroProd, norm_prod, norm_pow]
  refine Finset.prod_congr rfl fun ρ hρ => ?_
  by_cases h0 : n ρ = 0
  · simp [h0]
  · have hρ' := hn ρ hρ h0
    have e : 1 - conj z - ρ = -conj (z - ρ) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.neg_re]
        linarith
      · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.neg_im]
        ring
    rw [e, norm_neg, Complex.norm_conj]

theorem one_le_norm_sub {s d ρ : ℂ} (hd : ‖d‖ ≤ 1) (hs : 2 + ‖ρ‖ ≤ ‖s‖) : 1 ≤ ‖s - d - ρ‖ := by
  have h : s = (s - d - ρ) + d + ρ := by ring
  have h2 := norm_add₃_le (a := s - d - ρ) (b := d) (c := ρ)
  rw [← h] at h2
  linarith

theorem norm_ofReal_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) : ‖(δ : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]; linarith

theorem zeroProd_bounds (F : Finset ℂ) (n : ℂ → ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) {s : ℂ}
    (hs : 2 + ∑ ρ ∈ F, ‖ρ‖ ≤ ‖s‖) :
    zeroProd F n (s - δ) ≠ 0 ∧ zeroProd F n (s + δ) ≠ 0 ∧
      ‖zeroProd F n (s + δ)‖ ≤ (∏ ρ ∈ F, (2 : ℝ) ^ n ρ) * ‖zeroProd F n (s - δ)‖ := by
  have hδ2 : ‖(δ : ℂ)‖ ≤ 1 / 2 := norm_ofReal_le_one hδ0 hδ
  have hδ1 : ‖(δ : ℂ)‖ ≤ 1 := by linarith
  have hρs : ∀ ρ ∈ F, 2 + ‖ρ‖ ≤ ‖s‖ := fun ρ hρ => by
    have := Finset.single_le_sum (f := fun ρ : ℂ => ‖ρ‖) (fun _ _ => norm_nonneg _) hρ
    linarith
  have hm : ∀ ρ ∈ F, 1 ≤ ‖s - δ - ρ‖ := fun ρ hρ => one_le_norm_sub hδ1 (hρs ρ hρ)
  have hp : ∀ ρ ∈ F, 1 ≤ ‖s + δ - ρ‖ := fun ρ hρ => by
    have := one_le_norm_sub (d := -(δ : ℂ)) (by rwa [norm_neg]) (hρs ρ hρ)
    rwa [sub_neg_eq_add] at this
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun ρ hρ => pow_ne_zero _ (norm_pos_iff.1 ?_)
    linarith [hm ρ hρ]
  · refine Finset.prod_ne_zero_iff.2 fun ρ hρ => pow_ne_zero _ (norm_pos_iff.1 ?_)
    linarith [hp ρ hρ]
  · simp only [zeroProd, norm_prod, norm_pow]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have e : s + δ - ρ = (s - δ - ρ) + ((δ : ℂ) + δ) := by ring
    have h1 := norm_add_le (s - δ - ρ) ((δ : ℂ) + δ)
    have h2 := norm_add_le (δ : ℂ) (δ : ℂ)
    rw [← e] at h1
    linarith [hm ρ hρ]

theorem ratio_le {ξ q : ℂ → ℂ} (F : Finset ℂ) (n : ℂ → ℕ) (hq : ∀ z, ξ z = zeroProd F n z * q z)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) {s : ℂ} (hs : 2 + ∑ ρ ∈ F, ‖ρ‖ ≤ ‖s‖) :
    ‖q (s - δ) / q (s + δ)‖ ≤ (∏ ρ ∈ F, (2 : ℝ) ^ n ρ) * ‖ξ (s - δ) / ξ (s + δ)‖ := by
  obtain ⟨hm, hp, hb⟩ := zeroProd_bounds F n hδ0 hδ hs
  have e : q (s - δ) / q (s + δ) =
      ξ (s - δ) / ξ (s + δ) * (zeroProd F n (s + δ) / zeroProd F n (s - δ)) := by
    rw [hq (s - δ), hq (s + δ)]
    by_cases h0 : q (s + δ) = 0
    · simp [h0]
    · field_simp
  rw [e, norm_mul, norm_div (zeroProd F n (s + δ)), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_iff₀ (norm_pos_iff.2 hm)]
  exact hb

theorem norm_symm {ξ q : ℂ → ℂ} (hξ : CriticalLineClass ξ) {F : Finset ℂ} {n : ℂ → ℕ}
    (hq : ∀ z, ξ z = zeroProd F n z * q z) (hn : ∀ ρ ∈ F, n ρ ≠ 0 → ρ.re = 1 / 2)
    (z : ℂ) (hz : z.re ≠ 1 / 2) : ‖q (1 - conj z)‖ = ‖q z‖ := by
  obtain ⟨W, hW, hfe⟩ := hξ.functional_equation
  have h1 : ‖ξ (1 - conj z)‖ = ‖ξ z‖ := by
    rw [← Complex.norm_conj, hfe z, norm_mul, hW, one_mul]
  have hP : zeroProd F n z ≠ 0 := by
    intro h
    exact hξ.ne_zero z hz (by rw [hq z, h, zero_mul])
  rw [hq (1 - conj z), hq z, norm_mul, norm_mul, norm_zeroProd_symm hn z] at h1
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 hP) h1

end Bach.PositivityA
end

-- BachClassGroup.PositivityA
section
open Filter Topology Bornology Asymptotics
open scoped ComplexConjugate

namespace Bach.PositivityA

theorem pl_shift {f : ℂ → ℂ} {C : ℝ} (hd : DiffContOnCl ℂ f {s : ℂ | 1 / 2 < s.re})
    (hexp : ∃ c < (2 : ℝ), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}] fun s => Real.exp (B * ‖s‖ ^ c))
    (hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f x‖)
    (him : ∀ s : ℂ, s.re = 1 / 2 → ‖f s‖ ≤ C) {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖f s‖ ≤ C := by
  have hh : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hshift : Differentiable ℂ (fun z : ℂ => z + ((1 / 2 : ℝ) : ℂ)) := by fun_prop
  have h1 : DiffContOnCl ℂ (fun z : ℂ => f (z + ((1 / 2 : ℝ) : ℂ))) {z : ℂ | 0 < z.re} := by
    refine ⟨hd.differentiableOn.comp hshift.differentiableOn ?_,
      hd.continuousOn.comp hshift.continuous.continuousOn ?_⟩
    · intro z hz
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hz ⊢
      linarith
    · intro z hz
      rw [Complex.closure_setOfPred_lt_re] at hz ⊢
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hz ⊢
      linarith
  have h2 : ∃ c < (2 : ℝ), ∃ B : ℝ, (fun z : ℂ => f (z + ((1 / 2 : ℝ) : ℂ)))
      =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ c) := by
    obtain ⟨c, hc, B, hB⟩ := hexp
    refine ⟨max c 1, max_lt hc one_lt_two, max B 0 * 2 ^ max c 1, ?_⟩
    have ht : Tendsto (fun z : ℂ => z + ((1 / 2 : ℝ) : ℂ))
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}) (cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}) := by
      refine Tendsto.inf (tendsto_add_const_cobounded _) (tendsto_principal_principal.2 ?_)
      intro z hz
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hz ⊢
      linarith
    refine (hB.comp_tendsto ht).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [(eventually_cobounded_le_norm (3 / 2 : ℝ)).filter_mono inf_le_left] with z hz
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp, one_mul]
    apply Real.exp_le_exp.2
    have hw1 : 1 ≤ ‖z + ((1 / 2 : ℝ) : ℂ)‖ := by
      have := norm_sub_le (z + ((1 / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)
      rw [add_sub_cancel_right] at this
      linarith
    have hw2 : ‖z + ((1 / 2 : ℝ) : ℂ)‖ ≤ 2 * ‖z‖ := by
      have := norm_add_le z ((1 / 2 : ℝ) : ℂ)
      linarith
    have hc0 : (0 : ℝ) ≤ max c 1 := le_max_of_le_right zero_le_one
    have hB0 : (0 : ℝ) ≤ max B 0 := le_max_right _ _
    calc B * ‖z + ((1 / 2 : ℝ) : ℂ)‖ ^ c
        ≤ max B 0 * ‖z + ((1 / 2 : ℝ) : ℂ)‖ ^ c :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ max B 0 * ‖z + ((1 / 2 : ℝ) : ℂ)‖ ^ max c 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw1 (le_max_left _ _)) hB0
      _ ≤ max B 0 * (2 * ‖z‖) ^ max c 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hw2 hc0) hB0
      _ = max B 0 * 2 ^ max c 1 * ‖z‖ ^ max c 1 := by
          rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]; ring
  have h3 : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f ((x : ℂ) + ((1 / 2 : ℝ) : ℂ))‖ := by
    obtain ⟨M, hM⟩ := hre
    rw [eventually_map] at hM
    refine ⟨M, ?_⟩
    rw [eventually_map]
    have ht : Tendsto (fun x : ℝ => x + 1 / 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 / 2 : ℝ) tendsto_id
    filter_upwards [ht.eventually hM] with x hx
    rw [← Complex.ofReal_add]
    exact hx
  have h4 : ∀ x : ℝ, ‖f ((x : ℂ) * Complex.I + ((1 / 2 : ℝ) : ℂ))‖ ≤ C := fun x =>
    him _ (by simp)
  have h5 := PhragmenLindelof.right_half_plane_of_bounded_on_real
    (f := fun z : ℂ => f (z + ((1 / 2 : ℝ) : ℂ))) (z := s - ((1 / 2 : ℝ) : ℂ)) h1 h2 h3 h4
    (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith)
  simpa only [sub_add_cancel] using h5

theorem norm_le_shift {q : ℂ → ℂ} (hq : Differentiable ℂ q)
    (hne : ∀ z : ℂ, z.re ≠ 1 / 2 → q z ≠ 0)
    (hsym : ∀ z : ℂ, z.re ≠ 1 / 2 → ‖q (1 - conj z)‖ = ‖q z‖) {δ : ℝ} (hδ0 : 0 < δ)
    (hexp : ∃ c < (2 : ℝ), ∃ B : ℝ, (fun s : ℂ => q (s - δ) / q (s + δ))
      =O[cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}] fun s => Real.exp (B * ‖s‖ ^ c))
    (hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖q ((x : ℂ) - δ) / q ((x : ℂ) + δ)‖)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖q (s - δ)‖ ≤ ‖q (s + δ)‖ := by
  have hden : ∀ z : ℂ, 1 / 2 ≤ z.re → q (z + δ) ≠ 0 := fun z hz => hne _ (by
    have : (z + (δ : ℂ)).re = z.re + δ := by simp
    rw [this]
    exact (lt_of_le_of_lt hz (by linarith)).ne')
  have hd1 : Differentiable ℂ (fun s : ℂ => q (s - δ)) := by fun_prop
  have hd2 : Differentiable ℂ (fun s : ℂ => q (s + δ)) := by fun_prop
  have hd : DiffContOnCl ℂ (fun s : ℂ => q (s - δ) / q (s + δ)) {s : ℂ | 1 / 2 < s.re} := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    intro z hz
    exact ((hd1 z).div (hd2 z) (hden z hz)).differentiableWithinAt
  have him : ∀ z : ℂ, z.re = 1 / 2 → ‖q (z - δ) / q (z + δ)‖ ≤ 1 := by
    intro z hz
    have e : 1 - conj (z - (δ : ℂ)) = z + δ := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.add_re,
          Complex.ofReal_re]
        linarith
      · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.add_im,
          Complex.ofReal_im]
        ring
    have h := hsym (z - δ) (by
      have : (z - (δ : ℂ)).re = z.re - δ := by simp
      rw [this]
      exact (by linarith : z.re - δ < 1 / 2).ne)
    rw [e] at h
    rw [norm_div, ← h, div_self (norm_ne_zero_iff.2 (hden z hz.ge))]
  have h := pl_shift hd hexp hre him hs
  rwa [norm_div, div_le_one (norm_pos_iff.2 (hden s hs))] at h

theorem re_logDeriv_nonneg {q : ℂ → ℂ} (hq : Differentiable ℂ q) {s : ℂ}
    (hmono : ∀ t : ℝ, 0 < t → t < 1 → ‖q s‖ ≤ ‖q (s + t)‖) : 0 ≤ (logDeriv q s).re := by
  have h0 : HasDerivAt q (deriv q s) (s + ((0 : ℝ) : ℂ)) := by
    simpa using (hq s).hasDerivAt
  have h1 : HasDerivAt (fun z : ℂ => q (s + z)) (deriv q s) ((0 : ℝ) : ℂ) :=
    HasDerivAt.comp_const_add s _ h0
  have hd : HasDerivAt (fun t : ℝ => q (s + t)) (deriv q s) 0 := h1.comp_ofReal
  have hlim := hd.norm_sq.tendsto_slope_zero_right
  have hnn : 0 ≤ 2 * inner ℝ (q (s + ((0 : ℝ) : ℂ))) (deriv q s) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h := hmono t ht.1 ht.2
    simp only [zero_add, Complex.ofReal_zero, add_zero, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 ht.1.le) ?_
    have : ‖q s‖ ^ 2 ≤ ‖q (s + t)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  rw [Complex.inner, Complex.ofReal_zero, add_zero] at hnn
  have h' : 0 ≤ (deriv q s).re * (q s).re + (deriv q s).im * (q s).im := by
    have e : (deriv q s * conj (q s)).re =
        (deriv q s).re * (q s).re + (deriv q s).im * (q s).im := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [e] at hnn
    linarith
  rw [logDeriv_apply, Complex.div_re, ← add_div]
  exact div_nonneg h' (Complex.normSq_nonneg _)

theorem zeroSum_le {ξ : ℂ → ℂ} (hξ : CriticalLineClass ξ) (F : Finset ℂ) (n : ℂ → ℕ)
    (hn : ∀ ρ ∈ F, (n ρ : ℕ∞) ≤ analyticOrderAt ξ ρ) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∑ ρ ∈ F, (n ρ : ℝ) * (1 / (s - ρ)).re ≤ (logDeriv ξ s).re := by
  have hnline : ∀ ρ ∈ F, n ρ ≠ 0 → ρ.re = 1 / 2 := by
    intro ρ hρ h
    by_contra hre
    have h0 := (hξ.differentiable.analyticAt ρ).analyticOrderAt_eq_zero.2 (hξ.ne_zero ρ hre)
    have h1 := hn ρ hρ
    rw [h0] at h1
    exact h (by simpa using h1)
  obtain ⟨q, hq, hfac⟩ := exists_eq_zeroProd_mul F n hξ.differentiable hn
  have hqne : ∀ z : ℂ, z.re ≠ 1 / 2 → q z ≠ 0 := fun z hz h =>
    hξ.ne_zero z hz (by rw [hfac z, h, mul_zero])
  have hsym : ∀ z : ℂ, z.re ≠ 1 / 2 → ‖q (1 - conj z)‖ = ‖q z‖ :=
    fun z hz => norm_symm hξ hfac hnline z hz
  have hexp : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ c < (2 : ℝ), ∃ B : ℝ,
      (fun s : ℂ => q (s - δ) / q (s + δ))
        =O[cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}] fun s => Real.exp (B * ‖s‖ ^ c) := by
    intro δ h0 h1
    obtain ⟨c, hc, B, hB⟩ := hξ.ratio_growth δ h0 h1
    refine ⟨c, hc, B, IsBigO.trans (IsBigO.of_bound (∏ ρ ∈ F, (2 : ℝ) ^ n ρ) ?_) hB⟩
    filter_upwards [(eventually_cobounded_le_norm (2 + ∑ ρ ∈ F, ‖ρ‖)).filter_mono inf_le_left]
      with z hz
    exact ratio_le F n hfac h0 h1 hz
  have hreal : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖q ((x : ℂ) - δ) / q ((x : ℂ) + δ)‖ := by
    intro δ h0 h1
    obtain ⟨M, hM⟩ := hξ.ratio_real δ h0 h1
    rw [eventually_map] at hM
    refine ⟨(∏ ρ ∈ F, (2 : ℝ) ^ n ρ) * M, ?_⟩
    rw [eventually_map]
    filter_upwards [hM, eventually_ge_atTop (2 + ∑ ρ ∈ F, ‖ρ‖)] with x hx hx2
    have hx3 : 2 + ∑ ρ ∈ F, ‖ρ‖ ≤ ‖(x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hx2.trans (le_abs_self x)
    exact (ratio_le F n hfac h0 h1 hx3).trans
      (mul_le_mul_of_nonneg_left hx (Finset.prod_nonneg fun _ _ => by positivity))
  have hmono : ∀ t : ℝ, 0 < t → t < 1 → ‖q s‖ ≤ ‖q (s + t)‖ := by
    intro t ht0 ht1
    have h := norm_le_shift hq hqne hsym (δ := t / 2) (by linarith)
      (hexp (t / 2) (by linarith) (by linarith)) (hreal (t / 2) (by linarith) (by linarith))
      (s := s + ((t / 2 : ℝ) : ℂ))
      (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
    have e1 : s + ((t / 2 : ℝ) : ℂ) - ((t / 2 : ℝ) : ℂ) = s := by ring
    have e2 : s + ((t / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) = s + t := by push_cast; ring
    rwa [e1, e2] at h
  have hpos : 0 ≤ (logDeriv q s).re := re_logDeriv_nonneg hq hmono
  have hP : ∀ ρ ∈ F, (fun z : ℂ => (z - ρ) ^ n ρ) s ≠ 0 := by
    intro ρ hρ
    by_cases h0 : n ρ = 0
    · simp [h0]
    · have hsρ : s ≠ ρ := fun h => by
        rw [h, hnline ρ hρ h0] at hs
        exact lt_irrefl _ hs
      exact pow_ne_zero _ (sub_ne_zero.2 hsρ)
  have hξeq : ξ = (∏ ρ ∈ F, fun z : ℂ => (z - ρ) ^ n ρ) * q := by
    funext z
    rw [Pi.mul_apply, Finset.prod_apply]
    exact hfac z
  have hlog : logDeriv ξ s = ∑ ρ ∈ F, (n ρ : ℂ) * (1 / (s - ρ)) + logDeriv q s := by
    have hPd : DifferentiableAt ℂ (∏ ρ ∈ F, fun z : ℂ => (z - ρ) ^ n ρ) s :=
      DifferentiableAt.finsetProd fun ρ _ => by fun_prop
    have hPne : (∏ ρ ∈ F, fun z : ℂ => (z - ρ) ^ n ρ) s ≠ 0 := by
      rw [Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.2 hP
    rw [hξeq, logDeriv_mul s hPne (hqne s hs.ne') hPd (hq s),
      logDeriv_prod hP (fun ρ _ => by fun_prop)]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [logDeriv_fun_pow (f := fun z : ℂ => z - ρ) (by fun_prop), logDeriv_apply]
    simp
  rw [hlog, Complex.add_re, Complex.re_sum]
  have hterm : ∀ ρ ∈ F, ((n ρ : ℂ) * (1 / (s - ρ))).re = (n ρ : ℝ) * (1 / (s - ρ)).re := by
    intro ρ _
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl hterm]
  linarith

end Bach.PositivityA

namespace Bach

theorem positivityThmA : PositivityThm := fun ξ hξ F _ hs =>
  PositivityA.zeroSum_le hξ F (fun ρ => analyticOrderNatAt ξ ρ)
    (fun _ _ => ENat.natCast_toNat_le_self _) hs

end Bach
end

-- BachClassGroup.Affine
section
noncomputable section

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Bach

namespace Affine

lemma cayley_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ((1 + z) / (1 - z)).re := by
  have h1 : (1 - z) ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1] at hz
    simp at hz
  have hn : 0 < normSq (1 - z) := normSq_pos.2 h1
  have hz2 : z.re * z.re + z.im * z.im < 1 := by
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rwa [Complex.sq_norm, normSq_apply] at h2
  rw [Complex.div_re]
  simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, zero_add, zero_sub]
  rw [← add_div]
  apply div_pos _ hn
  nlinarith

theorem norm_mul_re_le_of_re_nonneg {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.re})
    (hre : ∀ w : ℂ, 0 < w.re → 0 ≤ (F w).re) (w : ℂ) (hw : 0 < w.re) :
    ‖F w‖ * w.re ≤ (‖F 1 + 1‖ + 1) * (‖w‖ + 1) ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = F 1 + 1 := ⟨_, rfl⟩
  rw [← ha]
  have hare : 1 ≤ a.re := by
    have h := hre 1 (by simp)
    rw [ha, add_re, one_re]
    linarith
  have hden : ∀ v : ℂ, 0 < v.re → F v + 1 + conj a ≠ 0 := by
    intro v hv h
    have h' := congrArg Complex.re h
    simp only [add_re, one_re, conj_re, zero_re] at h'
    linarith [hre v hv]
  have hφd : DifferentiableOn ℂ (fun v : ℂ => (F v + 1 - a) / (F v + 1 + conj a))
      {v : ℂ | 0 < v.re} :=
    ((hF.add_const 1).sub_const a).div ((hF.add_const 1).add_const (conj a)) hden
  have hφle : ∀ v : ℂ, 0 < v.re → ‖(F v + 1 - a) / (F v + 1 + conj a)‖ ≤ 1 := by
    intro v hv
    have hpos : 0 < ‖F v + 1 + conj a‖ := norm_pos_iff.2 (hden v hv)
    rw [norm_div, div_le_one hpos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, conj_re, conj_im, add_zero]
    have h0 : 0 ≤ a.re * ((F v).re + 1) := mul_nonneg (by linarith) (by linarith [hre v hv])
    nlinarith
  have hmaps : MapsTo (fun z : ℂ => (1 + z) / (1 - z)) (ball (0 : ℂ) 1) {v : ℂ | 0 < v.re} := by
    intro z hz
    exact cayley_re_pos (by simpa using hz)
  have hcd : DifferentiableOn ℂ (fun z : ℂ => (1 + z) / (1 - z)) (ball (0 : ℂ) 1) := by
    intro z hz
    have hne : (1 - z) ≠ 0 := by
      intro h
      have hz' : ‖z‖ < 1 := by simpa using hz
      have hz1 : z = 1 := by linear_combination -h
      rw [hz1] at hz'
      simp at hz'
    have hnum : DifferentiableAt ℂ (fun z : ℂ => 1 + z) z := by fun_prop
    have hdn : DifferentiableAt ℂ (fun z : ℂ => 1 - z) z := by fun_prop
    exact (hnum.div hdn hne).differentiableWithinAt
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℂ, ψ = fun z : ℂ =>
      (F ((1 + z) / (1 - z)) + 1 - a) / (F ((1 + z) / (1 - z)) + 1 + conj a) := ⟨_, rfl⟩
  have hψd : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    rw [hψ]
    exact hφd.comp hcd hmaps
  have hψ0 : ψ 0 = 0 := by
    rw [hψ]
    simp [ha]
  have hψmaps : MapsTo ψ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, hψ]
    exact hφle _ (hmaps hz)

  have hw1 : w + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at h'
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (w - 1) / (w + 1) := ⟨_, rfl⟩
  have hzw : (1 + z) / (1 - z) = w := by
    have e1 : 1 + z = 2 * w / (w + 1) := by
      rw [hz]; field_simp; ring
    have e2 : 1 - z = 2 / (w + 1) := by
      rw [hz]; field_simp; ring
    rw [e1, e2]
    field_simp
  have hwp : 0 < ‖w + 1‖ := norm_pos_iff.2 hw1
  have hsq : ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, add_zero, sub_zero]
    ring
  have hr : ‖z‖ = ‖w - 1‖ / ‖w + 1‖ := by rw [hz, norm_div]
  have hzlt : ‖z‖ < 1 := by
    rw [hr, div_lt_one hwp]
    have h2 : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  have hschwarz : ‖ψ z‖ ≤ ‖z‖ := Complex.norm_le_norm_of_mapsTo_ball hψd hψmaps hψ0 hzlt
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (F w + 1 - a) / (F w + 1 + conj a) := ⟨_, rfl⟩
  have hψz : ψ z = p := by
    rw [hψ, hp]
    show (F ((1 + z) / (1 - z)) + 1 - a) / (F ((1 + z) / (1 - z)) + 1 + conj a) = _
    rw [hzw]
  rw [hψz] at hschwarz
  have hrel : (F w + 1) * (1 - p) = a + conj a * p := by
    have hd := hden w hw
    rw [hp]
    field_simp
    ring
  have h1 : ‖F w + 1‖ * (1 - ‖z‖) ≤ 2 * ‖a‖ := by
    have h1p : 1 - ‖z‖ ≤ ‖1 - p‖ := by
      have h := norm_sub_norm_le (1 : ℂ) p
      rw [norm_one] at h
      linarith
    calc ‖F w + 1‖ * (1 - ‖z‖) ≤ ‖F w + 1‖ * ‖1 - p‖ := by gcongr
      _ = ‖a + conj a * p‖ := by rw [← norm_mul, hrel]
      _ ≤ ‖a‖ + ‖conj a * p‖ := norm_add_le _ _
      _ = ‖a‖ + ‖a‖ * ‖p‖ := by rw [norm_mul, RCLike.norm_conj]
      _ ≤ ‖a‖ + ‖a‖ * 1 := by
          gcongr
          linarith
      _ = 2 * ‖a‖ := by ring
  have h3 : ‖F w + 1‖ * (1 - ‖z‖ ^ 2) ≤ 4 * ‖a‖ := by
    have h : ‖F w + 1‖ * (1 - ‖z‖) * (1 + ‖z‖) ≤ 2 * ‖a‖ * 2 :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    calc ‖F w + 1‖ * (1 - ‖z‖ ^ 2) = ‖F w + 1‖ * (1 - ‖z‖) * (1 + ‖z‖) := by ring
      _ ≤ 2 * ‖a‖ * 2 := h
      _ = 4 * ‖a‖ := by ring
  have h2 : ‖F w + 1‖ * (4 * w.re) ≤ 4 * ‖a‖ * ‖w + 1‖ ^ 2 := by
    have hz2 : ‖z‖ ^ 2 * ‖w + 1‖ ^ 2 = ‖w - 1‖ ^ 2 := by
      rw [hr]; field_simp
    calc ‖F w + 1‖ * (4 * w.re) = ‖F w + 1‖ * (1 - ‖z‖ ^ 2) * ‖w + 1‖ ^ 2 := by
          rw [← hsq, ← hz2]; ring
      _ ≤ 4 * ‖a‖ * ‖w + 1‖ ^ 2 := by gcongr
  have hw1' : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
  have hFw : ‖F w‖ ≤ ‖F w + 1‖ + 1 := by
    have h := norm_sub_le (F w + 1) 1
    rw [add_sub_cancel_right, norm_one] at h
    exact h
  have hrew : w.re ≤ (‖w‖ + 1) ^ 2 := by
    have h := Complex.re_le_norm w
    nlinarith [norm_nonneg w]
  have h4 : ‖F w + 1‖ * w.re ≤ ‖a‖ * (‖w‖ + 1) ^ 2 := by
    have h5 : ‖w + 1‖ ^ 2 ≤ (‖w‖ + 1) ^ 2 := by gcongr
    have h6 : 4 * ‖a‖ * ‖w + 1‖ ^ 2 ≤ 4 * ‖a‖ * (‖w‖ + 1) ^ 2 := by gcongr
    linarith
  calc ‖F w‖ * w.re ≤ (‖F w + 1‖ + 1) * w.re := by gcongr
    _ = ‖F w + 1‖ * w.re + w.re := by ring
    _ ≤ ‖a‖ * (‖w‖ + 1) ^ 2 + (‖w‖ + 1) ^ 2 := by linarith
    _ = (‖a‖ + 1) * (‖w‖ + 1) ^ 2 := by ring

theorem norm_le_linear {H : ℂ → ℂ} (hH : Differentiable ℂ H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w : ℂ, ‖H w‖ * |w.re| ≤ C * (‖w‖ + 1) ^ 2) (w : ℂ) :
    ‖H w‖ ≤ 12 * C * (‖w‖ + 1) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖w‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg w
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * t + 2 := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hR]; positivity
  have hKd : Differentiable ℂ (fun v : ℂ => H v * (v ^ 2 + (R : ℂ) ^ 2)) :=
    hH.mul ((differentiable_id.pow 2).add_const _)
  have hsphere : ∀ v ∈ frontier (ball (0 : ℂ) R),
      ‖H v * (v ^ 2 + (R : ℂ) ^ 2)‖ ≤ 2 * R * (C * (R + 1) ^ 2) := by
    intro v hv
    rw [frontier_ball _ hRpos.ne', mem_sphere_zero_iff_norm] at hv
    have e : v ^ 2 + (R : ℂ) ^ 2 = v * ((2 * v.re : ℝ) : ℂ) := by
      have h : (R : ℂ) ^ 2 = v * conj v := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
        push_cast
        ring
      rw [h, ← Complex.add_conj]
      ring
    rw [e, norm_mul, norm_mul, hv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    have h := hb v
    rw [hv] at h
    calc ‖H v‖ * (R * (2 * |v.re|)) = 2 * R * (‖H v‖ * |v.re|) := by ring
      _ ≤ 2 * R * (C * (R + 1) ^ 2) := by gcongr
  have hwcl : w ∈ closure (ball (0 : ℂ) R) := by
    rw [closure_ball _ hRpos.ne', mem_closedBall_zero_iff, ← ht, hR]
    linarith
  have hKw : ‖H w * (w ^ 2 + (R : ℂ) ^ 2)‖ ≤ 2 * R * (C * (R + 1) ^ 2) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hKd.diffContOnCl hsphere hwcl
  have hlow : R ^ 2 - t ^ 2 ≤ ‖w ^ 2 + (R : ℂ) ^ 2‖ := by
    have h := norm_sub_le (w ^ 2 + (R : ℂ) ^ 2) (w ^ 2)
    have e1 : w ^ 2 + (R : ℂ) ^ 2 - w ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_pow,
      ← ht] at h
    linarith
  have hD : 0 < R ^ 2 - t ^ 2 := by
    rw [hR]
    nlinarith
  have hmain : ‖H w‖ * (R ^ 2 - t ^ 2) ≤ 12 * C * (t + 1) * (R ^ 2 - t ^ 2) := by
    calc ‖H w‖ * (R ^ 2 - t ^ 2) ≤ ‖H w‖ * ‖w ^ 2 + (R : ℂ) ^ 2‖ := by gcongr
      _ = ‖H w * (w ^ 2 + (R : ℂ) ^ 2)‖ := (norm_mul _ _).symm
      _ ≤ 2 * R * (C * (R + 1) ^ 2) := hKw
      _ ≤ 12 * C * (t + 1) * (R ^ 2 - t ^ 2) := by
          rw [hR]
          have h : 0 ≤ C * (t + 1) * (5 * t ^ 2 + 12 * t + 3) := by positivity
          nlinarith
  rw [← ht]
  exact le_of_mul_le_mul_right hmain hD

theorem exists_affine {H : ℂ → ℂ} (hH : Differentiable ℂ H) {C : ℝ}
    (hb : ∀ w : ℂ, ‖H w‖ ≤ C * (‖w‖ + 1)) : ∃ c α : ℂ, ∀ w : ℂ, H w = c + α * w := by
  have hC : 0 ≤ C := by
    have h := hb 0
    rw [norm_zero, zero_add, mul_one] at h
    exact (norm_nonneg _).trans h
  have hO : H =O[Bornology.cobounded ℂ] (fun w : ℂ => w ^ 1) := by
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with w hw
    rw [pow_one]
    calc ‖H w‖ ≤ C * (‖w‖ + 1) := hb w
      _ ≤ C * (‖w‖ + ‖w‖) := by gcongr
      _ = 2 * C * ‖w‖ := by ring
  obtain ⟨p, hp, hHp⟩ := hH.exists_eq_polynomial_eval_of_isBigO_pow hO
  refine ⟨p.coeff 0, p.coeff 1, fun w => ?_⟩
  rw [hHp]
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

lemma real_aux {p q : ℝ} (h1 : ∀ x : ℝ, 0 < x → 0 ≤ p + q * x)
    (h2 : ∀ x : ℝ, 0 < x → p - q * x ≤ 0) : p = 0 ∧ 0 ≤ q := by
  have hq : 0 ≤ q := by linarith [h1 1 one_pos, h2 1 one_pos]
  refine ⟨?_, hq⟩
  rcases hq.eq_or_lt with hq0 | hq0
  · have a := h1 1 one_pos
    have b := h2 1 one_pos
    rw [← hq0] at a b
    linarith
  · by_contra hp
    rcases lt_or_gt_of_ne hp with hp | hp
    · have h := h1 (-p / (2 * q)) (div_pos (by linarith) (by linarith))
      have e : q * (-p / (2 * q)) = -p / 2 := by field_simp
      rw [e] at h
      linarith
    · have h := h2 (p / (2 * q)) (div_pos hp (by linarith))
      have e : q * (p / (2 * q)) = p / 2 := by field_simp
      rw [e] at h
      linarith

lemma half_re : ((1 : ℂ) / 2).re = 1 / 2 := by simp

end Affine

open Bach.Affine in

theorem affineLemma : AffineLemma := by
  intro G hG hpos hneg
  obtain ⟨H, hHdef⟩ : ∃ H : ℂ → ℂ, H = fun w : ℂ => G (w + 1 / 2) := ⟨_, rfl⟩
  have hHapp : ∀ w : ℂ, H w = G (w + 1 / 2) := fun w => by rw [hHdef]
  have hH : Differentiable ℂ H := by
    rw [hHdef]
    exact hG.comp (differentiable_id.add_const _)
  have hHpos : ∀ w : ℂ, 0 < w.re → 0 ≤ (H w).re := fun w hw => by
    rw [hHapp]
    exact hpos _ (by rw [add_re, half_re]; linarith)
  have hHneg : ∀ w : ℂ, w.re < 0 → (H w).re ≤ 0 := fun w hw => by
    rw [hHapp]
    exact hneg _ (by rw [add_re, half_re]; linarith)
  have hR := norm_mul_re_le_of_re_nonneg (F := H) hH.differentiableOn hHpos
  have hL : ∀ w : ℂ, 0 < w.re →
      ‖H (-w)‖ * w.re ≤ (‖-H (-1) + 1‖ + 1) * (‖w‖ + 1) ^ 2 := by
    intro w hw
    have h := norm_mul_re_le_of_re_nonneg (F := fun w : ℂ => -H (-w))
      ((hH.comp differentiable_neg).neg.differentiableOn) (fun v hv => by
        have h' := hHneg (-v) (by rw [neg_re]; linarith)
        show 0 ≤ (-H (-v)).re
        rw [neg_re]
        linarith) w hw
    simpa only [norm_neg] using h
  have hb : ∀ w : ℂ, ‖H w‖ * |w.re| ≤
      ((‖H 1 + 1‖ + 1) + (‖-H (-1) + 1‖ + 1)) * (‖w‖ + 1) ^ 2 := by
    intro w
    have hsq : 0 ≤ (‖w‖ + 1) ^ 2 := by positivity
    have hC₁ : 0 ≤ ‖H 1 + 1‖ + 1 := by positivity
    have hC₂ : 0 ≤ ‖-H (-1) + 1‖ + 1 := by positivity
    rcases lt_trichotomy w.re 0 with h | h | h
    · have h' := hL (-w) (by rw [neg_re]; linarith)
      rw [neg_neg, norm_neg, neg_re] at h'
      rw [abs_of_neg h]
      nlinarith [mul_nonneg hC₁ hsq]
    · rw [h, abs_zero, mul_zero]
      positivity
    · rw [abs_of_pos h]
      nlinarith [mul_nonneg hC₂ hsq, hR w h]
  have hlin := fun w : ℂ => norm_le_linear hH (by positivity) hb w
  obtain ⟨c, α, hcα⟩ := exists_affine hH hlin
  have key : ∀ t : ℝ, c.re - α.im * t = 0 ∧ 0 ≤ α.re := by
    intro t
    apply real_aux
    · intro x hx
      have h := hHpos ⟨x, t⟩ hx
      rw [hcα, add_re, mul_re] at h
      linarith
    · intro x hx
      have h := hHneg ⟨-x, t⟩ (by show -x < 0; linarith)
      rw [hcα, add_re, mul_re] at h
      linarith
  have hc : c.re = 0 := by
    have h := (key 0).1
    rw [mul_zero, sub_zero] at h
    exact h
  have hα : α.im = 0 := by
    have h := (key 1).1
    rw [hc, mul_one, zero_sub, neg_eq_zero] at h
    exact h
  refine ⟨α.re, c.im, (key 0).2, fun s => ?_⟩
  have hGs : G s = H (s - 1 / 2) := by
    rw [hHapp, sub_add_cancel]
  rw [hGs, hcα]
  apply Complex.ext
  · simp [hc, hα]
  · simp [hα]
    ring

end Bach
end
end

-- BachClassGroup.PartialFractionsA.Local
section
noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Bach.PFA

def rr (ρ : ℂ) : ℂ := ((1 / (1 - ρ)).im : ℂ) * I

def term (ξ : ℂ → ℂ) (z ρ : ℂ) : ℂ := (analyticOrderNatAt ξ ρ : ℂ) * (1 / (z - ρ) - rr ρ)

def Phi (ξ : ℂ → ℂ) (z : ℂ) : ℂ := ∑' ρ : ℂ, term ξ z ρ

def wt (ξ : ℂ → ℂ) (ρ : ℂ) : ℝ := (analyticOrderNatAt ξ ρ : ℝ) * (1 / (1 - ρ)).re

def HH (ξ : ℂ → ℂ) (z : ℂ) : ℂ := logDeriv ξ z - Phi ξ z

def GG (ξ : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) (HH ξ)

def tailTerm (ξ : ℂ → ℂ) (z₀ z ρ : ℂ) : ℂ := if ρ = z₀ then 0 else term ξ z ρ

lemma re_one_div_nonneg {s ρ : ℂ} (hs : 1 / 2 < s.re) (hρ : ρ.re = 1 / 2) :
    0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  simp only [Complex.sub_re]
  linarith

lemma re_one_div_one_sub {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    (1 / (1 - ρ)).re = 1 / (2 * ‖1 - ρ‖ ^ 2) := by
  have hre : (1 - ρ).re = 1 / 2 := by simp [hρ]; norm_num
  have h0 : (1 - ρ) ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hn : ‖1 - ρ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
  field_simp

lemma term_bound {ρ z : ℂ} {d R : ℝ} (hρ : ρ.re = 1 / 2) (hd : 0 < d) (hdz : d ≤ ‖z - ρ‖)
    (hR : ‖z - 1‖ ≤ R) :
    ‖1 / (z - ρ) - rr ρ‖ ≤ (2 * R * (1 + R / d) + 1) * (1 / (1 - ρ)).re := by
  have hc : (1 / (1 - ρ)).re = 1 / (2 * ‖1 - ρ‖ ^ 2) := re_one_div_one_sub hρ
  have hure : (1 - ρ).re = 1 / 2 := by simp [hρ]; norm_num
  have hu0 : (1 - ρ) ≠ 0 := by
    intro h
    rw [h] at hure
    norm_num at hure
  have hv0 : z - ρ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdz
    linarith
  have hun : 0 < ‖1 - ρ‖ := norm_pos_iff.2 hu0
  have hvn : 0 < ‖z - ρ‖ := norm_pos_iff.2 hv0
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  have hdecomp : 1 / (z - ρ) - rr ρ =
      ((1 - ρ) - (z - ρ)) / ((z - ρ) * (1 - ρ)) + ((1 / (1 - ρ)).re : ℂ) := by
    have h1 : (1 / (1 - ρ) : ℂ) = ((1 / (1 - ρ)).re : ℂ) + rr ρ := by
      simp only [rr]
      exact (Complex.re_add_im (1 / (1 - ρ))).symm
    have h2 : rr ρ = 1 / (1 - ρ) - ((1 / (1 - ρ)).re : ℂ) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact h1.symm
    rw [h2]
    field_simp
    ring
  have huv : ‖(1 - ρ) - (z - ρ)‖ ≤ R := by
    have h : (1 - ρ) - (z - ρ) = -(z - 1) := by ring
    rw [h, norm_neg]
    exact hR
  have hule : ‖1 - ρ‖ ≤ (1 + R / d) * ‖z - ρ‖ := by
    have h1 : ‖1 - ρ‖ ≤ ‖(1 - ρ) - (z - ρ)‖ + ‖z - ρ‖ := by
      have h : (1 - ρ) = ((1 - ρ) - (z - ρ)) + (z - ρ) := by ring
      calc ‖1 - ρ‖ = ‖((1 - ρ) - (z - ρ)) + (z - ρ)‖ := by rw [← h]
        _ ≤ _ := norm_add_le _ _
    have h2 : R ≤ R / d * ‖z - ρ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left hdz hR0
    linarith
  have hM : 0 ≤ 1 + R / d := by positivity
  rw [hdecomp]
  calc ‖((1 - ρ) - (z - ρ)) / ((z - ρ) * (1 - ρ)) + ((1 / (1 - ρ)).re : ℂ)‖
      ≤ ‖((1 - ρ) - (z - ρ)) / ((z - ρ) * (1 - ρ))‖ + ‖((1 / (1 - ρ)).re : ℂ)‖ := norm_add_le _ _
    _ = ‖(1 - ρ) - (z - ρ)‖ / (‖z - ρ‖ * ‖1 - ρ‖) + 1 / (2 * ‖1 - ρ‖ ^ 2) := by
        rw [norm_div, norm_mul, Complex.norm_real, hc, Real.norm_of_nonneg (by positivity)]
    _ ≤ R * (1 + R / d) / ‖1 - ρ‖ ^ 2 + 1 / (2 * ‖1 - ρ‖ ^ 2) := by
        gcongr ?_ + _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : ‖(1 - ρ) - (z - ρ)‖ * ‖1 - ρ‖ ≤ R * ((1 + R / d) * ‖z - ρ‖) :=
          mul_le_mul huv hule (norm_nonneg _) hR0
        calc ‖(1 - ρ) - (z - ρ)‖ * ‖1 - ρ‖ ^ 2
            = (‖(1 - ρ) - (z - ρ)‖ * ‖1 - ρ‖) * ‖1 - ρ‖ := by ring
          _ ≤ (R * ((1 + R / d) * ‖z - ρ‖)) * ‖1 - ρ‖ :=
              mul_le_mul_of_nonneg_right h3 hun.le
          _ = R * (1 + R / d) * (‖z - ρ‖ * ‖1 - ρ‖) := by ring
    _ = (2 * R * (1 + R / d) + 1) * (1 / (1 - ρ)).re := by
        rw [hc]
        field_simp

section Zeros

variable {ξ : ℂ → ℂ}

lemma analyticAt (hξ : CriticalLineClass ξ) (z : ℂ) : AnalyticAt ℂ ξ z :=
  hξ.differentiable.analyticAt z

lemma order_ne_top (hξ : CriticalLineClass ξ) (z₀ : ℂ) : analyticOrderAt ξ z₀ ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  by_cases hz : z₀.re = 1 / 2
  · have hmem : z₀ + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    refine hξ.ne_zero _ ?_ (hball _ hmem)
    rw [Complex.add_re, Complex.ofReal_re, hz]
    intro h'
    linarith
  · exact hξ.ne_zero _ hz (hball _ (Metric.mem_ball_self hε))

lemma eq_zero_of_order_ne_zero {ρ : ℂ} (h : analyticOrderNatAt ξ ρ ≠ 0) : ξ ρ = 0 := by
  by_contra h0
  apply h
  have h1 : analyticOrderAt ξ ρ = 0 := analyticOrderAt_eq_zero.2 (Or.inr h0)
  simp [analyticOrderNatAt, h1]

lemma re_of_order_ne_zero (hξ : CriticalLineClass ξ) {ρ : ℂ}
    (h : analyticOrderNatAt ξ ρ ≠ 0) : ρ.re = 1 / 2 := by
  by_contra h1
  exact hξ.ne_zero ρ h1 (eq_zero_of_order_ne_zero h)

lemma local_factor (hξ : CriticalLineClass ξ) (z₀ : ℂ) : ∃ ε : ℝ, 0 < ε ∧ ∃ q : ℂ → ℂ,
    DifferentiableOn ℂ q (Metric.ball z₀ ε) ∧ (∀ z ∈ Metric.ball z₀ ε, q z ≠ 0) ∧
    ∀ z ∈ Metric.ball z₀ ε, ξ z = (z - z₀) ^ analyticOrderNatAt ξ z₀ * q z := by
  obtain ⟨q, hq, hq0, hfq⟩ :=
    ((analyticAt hξ z₀).analyticOrderAt_ne_top).1 (order_ne_top hξ z₀)
  have h1 : ∀ᶠ z in 𝓝 z₀, q z ≠ 0 := hq.continuousAt.eventually_ne hq0
  have h2 := hq.eventually_analyticAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hfq.and (h1.and h2))
  refine ⟨ε, hε, q, fun z hz => (hball z hz).2.2.differentiableAt.differentiableWithinAt,
    fun z hz => (hball z hz).2.1, fun z hz => ?_⟩
  simpa [smul_eq_mul] using (hball z hz).1

lemma logDeriv_local {z₀ : ℂ} {ε : ℝ} {q : ℂ → ℂ} {m : ℕ} {f : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball z₀ ε))
    (hq0 : ∀ z ∈ Metric.ball z₀ ε, q z ≠ 0)
    (hf : ∀ z ∈ Metric.ball z₀ ε, f z = (z - z₀) ^ m * q z)
    {z : ℂ} (hz : z ∈ Metric.ball z₀ ε) (hfz : f z ≠ 0) :
    logDeriv f z = m / (z - z₀) + logDeriv q z := by
  have hev : f =ᶠ[𝓝 z] ((fun w => (w - z₀) ^ m) * q) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    simpa using hf w hw
  have hpz : (z - z₀) ^ m ≠ 0 := by
    intro h
    apply hfz
    rw [hf z hz, h, zero_mul]
  have hqd : DifferentiableAt ℂ q z := (hq z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hsub : DifferentiableAt ℂ (fun w : ℂ => w - z₀) z := by fun_prop
  have hpd : DifferentiableAt ℂ (fun w : ℂ => (w - z₀) ^ m) z := by fun_prop
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_mul (f := fun w : ℂ => (w - z₀) ^ m) z hpz (hq0 z hz) hpd hqd,
    logDeriv_fun_pow hsub m]
  congr 1
  rw [logDeriv_apply, deriv_sub_const, deriv_id'', mul_one_div]

end Zeros

section Local

variable {ξ : ℂ → ℂ}

lemma wt_nonneg (hξ : CriticalLineClass ξ) (ρ : ℂ) : 0 ≤ wt ξ ρ := by
  unfold wt
  by_cases h : analyticOrderNatAt ξ ρ = 0
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg _)
      (re_one_div_nonneg (by rw [Complex.one_re]; norm_num) (re_of_order_ne_zero hξ h))

lemma wt_summable (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) : Summable (wt ξ) :=
  summable_of_sum_le (fun ρ => wt_nonneg hξ ρ)
    (fun F => hpos F 1 (by rw [Complex.one_re]; norm_num))

lemma tail (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hfar : ∀ ρ, analyticOrderNatAt ξ ρ ≠ 0 → ρ ≠ z₀ → ε ≤ ‖ρ - z₀‖) :
    DifferentiableOn ℂ (fun z => ∑' ρ, tailTerm ξ z₀ z ρ) (Metric.ball z₀ (ε / 2)) ∧
    ∀ z ∈ Metric.ball z₀ (ε / 2),
      HasSum (term ξ z) (term ξ z z₀ + ∑' ρ, tailTerm ξ z₀ z ρ) := by
  set R : ℝ := ‖z₀ - 1‖ + ε / 2 with hRdef
  set K : ℝ := 2 * R * (1 + R / (ε / 2)) + 1 with hKdef
  have hR0 : 0 ≤ R := by positivity
  have hK : 0 ≤ K := by positivity
  have hsum : Summable (fun ρ => K * wt ξ ρ) := (wt_summable hξ hpos).mul_left K
  have hdist : ∀ ρ z, z ∈ Metric.ball z₀ (ε / 2) → analyticOrderNatAt ξ ρ ≠ 0 → ρ ≠ z₀ →
      ε / 2 ≤ ‖z - ρ‖ := by
    intro ρ z hz' h2 h1
    have h3 := hfar ρ h2 h1
    have h4 : ‖z - z₀‖ < ε / 2 := by simpa [dist_eq_norm] using hz'
    have h5 : ‖ρ - z₀‖ ≤ ‖z - z₀‖ + ‖z - ρ‖ := by
      have h : ρ - z₀ = (z - z₀) - (z - ρ) := by ring
      rw [h]
      exact norm_sub_le _ _
    linarith
  have hbound : ∀ ρ z, z ∈ Metric.ball z₀ (ε / 2) → ‖tailTerm ξ z₀ z ρ‖ ≤ K * wt ξ ρ := by
    intro ρ z hz'
    unfold tailTerm
    split_ifs with h1
    · simpa using mul_nonneg hK (wt_nonneg hξ ρ)
    · by_cases h2 : analyticOrderNatAt ξ ρ = 0
      · simp [term, wt, h2]
      · have hρ := re_of_order_ne_zero hξ h2
        have hd := hdist ρ z hz' h2 h1
        have hR : ‖z - 1‖ ≤ R := by
          have h4 : ‖z - z₀‖ < ε / 2 := by simpa [dist_eq_norm] using hz'
          have h : z - 1 = (z - z₀) + (z₀ - 1) := by ring
          calc ‖z - 1‖ = ‖(z - z₀) + (z₀ - 1)‖ := by rw [← h]
            _ ≤ ‖z - z₀‖ + ‖z₀ - 1‖ := norm_add_le _ _
            _ ≤ R := by rw [hRdef]; linarith
        have hb := term_bound hρ (by positivity : (0 : ℝ) < ε / 2) hd hR
        calc ‖term ξ z ρ‖ = (analyticOrderNatAt ξ ρ : ℝ) * ‖1 / (z - ρ) - rr ρ‖ := by
              rw [term, norm_mul, Complex.norm_natCast]
          _ ≤ (analyticOrderNatAt ξ ρ : ℝ) * (K * (1 / (1 - ρ)).re) :=
              mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
          _ = K * wt ξ ρ := by simp only [wt]; ring
  have hdiff : ∀ ρ, DifferentiableOn ℂ (fun z => tailTerm ξ z₀ z ρ) (Metric.ball z₀ (ε / 2)) := by
    intro ρ
    unfold tailTerm
    split_ifs with h1
    · exact differentiableOn_const _
    · by_cases h2 : analyticOrderNatAt ξ ρ = 0
      · simp only [term, h2, Nat.cast_zero, zero_mul]
        exact differentiableOn_const _
      · intro z hz'
        have hd := hdist ρ z hz' h2 h1
        have hne : z - ρ ≠ 0 := by
          intro h
          rw [h, norm_zero] at hd
          linarith
        unfold term
        exact (((DifferentiableAt.div (differentiableAt_const 1)
          (differentiableAt_id.sub_const ρ) hne).sub_const _).const_mul _).differentiableWithinAt
  refine ⟨differentiableOn_tsum_of_summable_norm hsum hdiff Metric.isOpen_ball hbound,
    fun z hz' => ?_⟩
  have hs : Summable (fun ρ => tailTerm ξ z₀ z ρ) :=
    Summable.of_norm_bounded hsum (fun ρ => hbound ρ z hz')
  have h1 := (hasSum_ite_eq z₀ (term ξ z z₀)).add hs.hasSum
  convert h1 using 1
  ext ρ
  unfold tailTerm
  split_ifs with h <;> simp [h]

lemma local_main (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) (z₀ : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball z₀ δ) ∧
      (∀ z ∈ Metric.ball z₀ δ, z ≠ z₀ → ξ z ≠ 0) ∧
      (∀ z ∈ Metric.ball z₀ δ, Summable (term ξ z)) ∧
      (∀ z ∈ Metric.ball z₀ δ, ξ z ≠ 0 → HH ξ z = g z) := by
  obtain ⟨ε, hε, q, hq, hq0, hfac⟩ := local_factor hξ z₀
  have hnz : ∀ z ∈ Metric.ball z₀ ε, z ≠ z₀ → ξ z ≠ 0 := by
    intro z hz hne
    rw [hfac z hz]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hne)) (hq0 z hz)
  have hfar : ∀ ρ, analyticOrderNatAt ξ ρ ≠ 0 → ρ ≠ z₀ → ε ≤ ‖ρ - z₀‖ := by
    intro ρ hm hne
    by_contra hlt
    have hlt' : ‖ρ - z₀‖ < ε := not_le.1 hlt
    exact hnz ρ (by simpa [dist_eq_norm] using hlt') hne (eq_zero_of_order_ne_zero hm)
  obtain ⟨hT, hsumT⟩ := tail hξ hpos hε hfar
  have hsub : Metric.ball z₀ (ε / 2) ⊆ Metric.ball z₀ ε :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨ε / 2, by positivity,
    fun z => logDeriv q z + analyticOrderNatAt ξ z₀ * rr z₀ - ∑' ρ, tailTerm ξ z₀ z ρ,
    ?_, fun z hz => hnz z (hsub hz), fun z hz => (hsumT z hz).summable, ?_⟩
  · refine DifferentiableOn.sub (DifferentiableOn.add ?_ (differentiableOn_const _)) hT
    have hq' : DifferentiableOn ℂ q (Metric.ball z₀ (ε / 2)) := hq.mono hsub
    have hdq : DifferentiableOn ℂ (deriv q) (Metric.ball z₀ (ε / 2)) :=
      hq'.deriv Metric.isOpen_ball
    exact hdq.div hq' (fun z hz => hq0 z (hsub hz))
  · intro z hz hξz
    have h1 := logDeriv_local hq hq0 hfac (hsub hz) hξz
    have h2 : Phi ξ z = term ξ z z₀ + ∑' ρ, tailTerm ξ z₀ z ρ := (hsumT z hz).tsum_eq
    simp only [HH, h1, h2, term]
    ring

lemma GG_eq_local {z₀ : ℂ} {δ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball z₀ δ))
    (hnz : ∀ z ∈ Metric.ball z₀ δ, z ≠ z₀ → ξ z ≠ 0)
    (hH : ∀ z ∈ Metric.ball z₀ δ, ξ z ≠ 0 → HH ξ z = g z)
    {z : ℂ} (hz : z ∈ Metric.ball z₀ δ) : GG ξ z = g z := by
  have hev : ∀ᶠ w in 𝓝[≠] z, HH ξ w = g w := by
    have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball z₀ δ :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)
    have h2 : ∀ᶠ w in 𝓝[≠] z, w ≠ z₀ := by
      by_cases h : z = z₀
      · subst h
        exact eventually_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
    filter_upwards [h1, h2] with w hw1 hw2 using hH w hw1 (hnz w hw1 hw2)
  have hcont : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
    ((hg z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (hcont.congr' (hev.mono fun w hw => hw.symm)).limUnder_eq

lemma GG_differentiable (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) :
    Differentiable ℂ (GG ξ) := by
  intro z₀
  obtain ⟨δ, hδ, g, hg, hnz, -, hH⟩ := local_main hξ hpos z₀
  have hball := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := z₀) hδ)
  have h : GG ξ =ᶠ[𝓝 z₀] g := by
    filter_upwards [hball] with z hz using GG_eq_local hg hnz hH hz
  exact ((hg z₀ (Metric.mem_ball_self hδ)).differentiableAt hball).congr_of_eventuallyEq h

lemma GG_eq (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ} (hz : ξ z ≠ 0) :
    GG ξ z = HH ξ z := by
  obtain ⟨δ, hδ, g, hg, hnz, -, hH⟩ := local_main hξ hpos z
  rw [GG_eq_local hg hnz hH (Metric.mem_ball_self hδ), hH z (Metric.mem_ball_self hδ) hz]

lemma term_summable (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) (z : ℂ) :
    Summable (term ξ z) := by
  obtain ⟨δ, hδ, g, -, -, hs, -⟩ := local_main hξ hpos z
  exact hs z (Metric.mem_ball_self hδ)

end Local

end Bach.PFA
end
end

-- BachClassGroup.PartialFractionsA.Global
section
noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Bach.PFA

variable {ξ : ℂ → ℂ}

lemma rr_re (ρ : ℂ) : (rr ρ).re = 0 := by simp [rr]

lemma conj_rr (ρ : ℂ) : conj (rr ρ) = -rr ρ := by simp [rr]

lemma term_re (z ρ : ℂ) :
    (term ξ z ρ).re = (analyticOrderNatAt ξ ρ : ℝ) * (1 / (z - ρ)).re := by
  rw [term, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re, rr_re, sub_zero]

lemma hasSum_re_Phi (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) (z : ℂ) :
    HasSum (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (1 / (z - ρ)).re) (Phi ξ z).re := by
  have h := Complex.hasSum_re (term_summable hξ hpos z).hasSum
  have e : (fun ρ => (term ξ z ρ).re) =
      fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (1 / (z - ρ)).re := by
    ext ρ
    exact term_re z ρ
  rw [e] at h
  exact h

lemma term_re_nonneg (hξ : CriticalLineClass ξ) {z : ℂ} (hz : 1 / 2 < z.re) (ρ : ℂ) :
    0 ≤ (analyticOrderNatAt ξ ρ : ℝ) * (1 / (z - ρ)).re := by
  by_cases h : analyticOrderNatAt ξ ρ = 0
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg _) (re_one_div_nonneg hz (re_of_order_ne_zero hξ h))

lemma conj_term (hξ : CriticalLineClass ξ) (z ρ : ℂ) :
    conj (term ξ (1 - conj z) ρ) = -term ξ z ρ := by
  by_cases h : analyticOrderNatAt ξ ρ = 0
  · simp [term, h]
  · have hρ := re_of_order_ne_zero hξ h
    have hc : conj ρ = 1 - ρ := by
      apply Complex.ext
      · simp [hρ]; norm_num
      · simp
    have h1 : conj (1 / (1 - conj z - ρ)) = -(1 / (z - ρ)) := by
      rw [map_div₀, map_one, map_sub, map_sub, map_one, Complex.conj_conj, hc]
      have h2 : (1 - z - (1 - ρ)) = -(z - ρ) := by ring
      rw [h2, div_neg]
    rw [term, term, map_mul, map_sub, h1, conj_rr, Complex.conj_natCast]
    ring

lemma conj_Phi (hξ : CriticalLineClass ξ) (z : ℂ) : conj (Phi ξ (1 - conj z)) = -Phi ξ z := by
  unfold Phi
  rw [Complex.conj_tsum, ← tsum_neg]
  exact tsum_congr (fun ρ => conj_term hξ z ρ)

lemma conj_logDeriv (hξ : CriticalLineClass ξ) (z : ℂ) :
    conj (logDeriv ξ (1 - conj z)) = -logDeriv ξ z := by
  obtain ⟨W, hW, hfe⟩ := hξ.functional_equation
  have hW0 : W ≠ 0 := by
    intro h
    rw [h, norm_zero] at hW
    exact zero_ne_one hW
  have h1 : HasDerivAt (fun s : ℂ => ξ (1 - s)) (-(deriv ξ (1 - conj z))) (conj z) :=
    HasDerivAt.comp_const_sub 1 (conj z) (hξ.differentiable (1 - conj z)).hasDerivAt
  have h2 := h1.conj_conj
  rw [Complex.conj_conj] at h2
  have h3 : HasDerivAt (fun s => W * ξ s) (W * deriv ξ z) z :=
    (hξ.differentiable z).hasDerivAt.const_mul W
  have h4 : (conj ∘ (fun s : ℂ => ξ (1 - s)) ∘ conj) = fun s => W * ξ s := by
    ext s
    simp only [Function.comp_apply]
    exact hfe s
  rw [h4] at h2
  have h5 : conj (-(deriv ξ (1 - conj z))) = W * deriv ξ z := h2.unique h3
  have h6 : conj (deriv ξ (1 - conj z)) = -(W * deriv ξ z) := by
    rw [← h5, map_neg, neg_neg]
  rw [logDeriv_apply, logDeriv_apply, map_div₀, hfe z, h6, neg_div, mul_div_mul_left _ _ hW0]

lemma HH_symm (hξ : CriticalLineClass ξ) (z : ℂ) : conj (HH ξ (1 - conj z)) = -HH ξ z := by
  simp only [HH, map_sub, conj_logDeriv hξ, conj_Phi hξ]
  ring

lemma re_HH_nonneg (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ}
    (hz : 1 / 2 < z.re) : 0 ≤ (HH ξ z).re := by
  have h1 := hasSum_re_Phi hξ hpos z
  have h2 : (Phi ξ z).re ≤ (logDeriv ξ z).re := hasSum_le_of_sum_le h1 (fun F => hpos F z hz)
  simp only [HH, Complex.sub_re]
  linarith

lemma re_HH_nonpos (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ}
    (hz : z.re < 1 / 2) : (HH ξ z).re ≤ 0 := by
  have h1 : 1 / 2 < (1 - conj z).re := by
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  have h2 := re_HH_nonneg hξ hpos h1
  have h3 := congrArg Complex.re (HH_symm hξ z)
  rw [Complex.conj_re, Complex.neg_re] at h3
  linarith

lemma re_GG_nonneg (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ}
    (hz : 1 / 2 < z.re) : 0 ≤ (GG ξ z).re := by
  rw [GG_eq hξ hpos (hξ.ne_zero z hz.ne')]
  exact re_HH_nonneg hξ hpos hz

lemma re_GG_nonpos (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {z : ℂ}
    (hz : z.re < 1 / 2) : (GG ξ z).re ≤ 0 := by
  rw [GG_eq hξ hpos (hξ.ne_zero z hz.ne)]
  exact re_HH_nonpos hξ hpos hz

lemma re_mul_conj (z w : ℂ) (hw : w ≠ 0) : (z * conj w).re = ‖w‖ ^ 2 * (z / w).re := by
  have h : z * conj w = (z / w) * ((Complex.normSq w : ℝ) : ℂ) := by
    rw [← Complex.mul_conj]
    field_simp
  rw [h, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
  ring

def auxf (ξ : ℂ → ℂ) (α : ℝ) (t : ℝ) : ℝ :=
  ‖ξ (t : ℂ)‖ ^ 2 * Real.exp (-(α * (t - 1 / 2) ^ 2))

lemma auxf_hasDerivAt (hξ : CriticalLineClass ξ) (α t : ℝ) : HasDerivAt (auxf ξ α)
    (2 * (deriv ξ t * conj (ξ t)).re * Real.exp (-(α * (t - 1 / 2) ^ 2)) +
      ‖ξ (t : ℂ)‖ ^ 2 * (Real.exp (-(α * (t - 1 / 2) ^ 2)) * (-(α * (2 * (t - 1 / 2)))))) t := by
  have h1 : HasDerivAt (fun y : ℝ => ξ (y : ℂ)) (deriv ξ t) t :=
    (hξ.differentiable (t : ℂ)).hasDerivAt.comp_ofReal
  have h2 := h1.norm_sq
  rw [Complex.inner] at h2
  have h : HasDerivAt (fun y : ℝ => -(α * ((y - 1 / 2) * (y - 1 / 2))))
      (-(α * (1 * (t - 1 / 2) + (t - 1 / 2) * 1))) t :=
    ((((hasDerivAt_id' t).sub_const (1 / 2)).mul ((hasDerivAt_id' t).sub_const (1 / 2))).const_mul
      α).neg
  have e1 : (fun y : ℝ => -(α * (y - 1 / 2) ^ 2)) =
      fun y : ℝ => -(α * ((y - 1 / 2) * (y - 1 / 2))) := by
    ext y
    ring
  have e2 : -(α * (2 * (t - 1 / 2))) = -(α * (1 * (t - 1 / 2) + (t - 1 / 2) * 1)) := by ring
  have h3 : HasDerivAt (fun y : ℝ => -(α * (y - 1 / 2) ^ 2)) (-(α * (2 * (t - 1 / 2)))) t := by
    rw [e1, e2]
    exact h
  show HasDerivAt (fun t : ℝ => ‖ξ (t : ℂ)‖ ^ 2 * Real.exp (-(α * (t - 1 / 2) ^ 2))) _ t
  exact h2.mul h3.exp

lemma alpha_zero (hξ : CriticalLineClass ξ) (hpos : ZeroSumPositivity ξ) {α β : ℝ} (hα : 0 ≤ α)
    (hG : ∀ s : ℂ, GG ξ s = α * (s - 1 / 2) + β * I) : α = 0 := by
  by_contra hne
  have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hne)
  obtain ⟨C, k, hgrow⟩ := hξ.growth_real
  have hlog : ∀ t : ℝ, 1 / 2 < t → α * (t - 1 / 2) ≤ (logDeriv ξ (t : ℂ)).re := by
    intro t ht
    have hz : 1 / 2 < ((t : ℂ)).re := by rw [Complex.ofReal_re]; exact ht
    have hξt : ξ t ≠ 0 := hξ.ne_zero _ hz.ne'
    have h1 : GG ξ t = HH ξ t := GG_eq hξ hpos hξt
    have h2 : 0 ≤ (Phi ξ t).re :=
      HasSum.nonneg (fun ρ => term_re_nonneg hξ hz ρ) (hasSum_re_Phi hξ hpos t)
    have hcast : ((t : ℂ) - 1 / 2) = ((t - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : logDeriv ξ t = (α : ℂ) * ((t - 1 / 2 : ℝ) : ℂ) + β * I + Phi ξ t := by
      rw [← hcast, ← hG, h1, HH]
      ring
    have h4 : (logDeriv ξ t).re = α * (t - 1 / 2) + (Phi ξ t).re := by
      rw [h3, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
    linarith
  have hmono : MonotoneOn (auxf ξ α) (Set.Ioi (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t _ => (auxf_hasDerivAt hξ α t).continuousAt.continuousWithinAt)
      (fun t _ => (auxf_hasDerivAt hξ α t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ioi] at ht
    rw [(auxf_hasDerivAt hξ α t).deriv]
    have hz : (1 / 2 : ℝ) < ((t : ℂ)).re := by rw [Complex.ofReal_re]; exact ht
    have hξt : ξ t ≠ 0 := hξ.ne_zero _ hz.ne'
    have hX : (deriv ξ t * conj (ξ t)).re = ‖ξ t‖ ^ 2 * (logDeriv ξ t).re := by
      rw [logDeriv_apply]
      exact re_mul_conj _ _ hξt
    rw [hX]
    have hl := hlog t ht
    have hN : 0 ≤ ‖ξ (t : ℂ)‖ ^ 2 := by positivity
    have he := Real.exp_pos (-(α * (t - 1 / 2) ^ 2))
    have hrw : 2 * (‖ξ t‖ ^ 2 * (logDeriv ξ t).re) * Real.exp (-(α * (t - 1 / 2) ^ 2)) +
        ‖ξ t‖ ^ 2 * (Real.exp (-(α * (t - 1 / 2) ^ 2)) * (-(α * (2 * (t - 1 / 2))))) =
        2 * Real.exp (-(α * (t - 1 / 2) ^ 2)) *
          (‖ξ t‖ ^ 2 * ((logDeriv ξ t).re - α * (t - 1 / 2))) := by ring
    rw [hrw]
    exact mul_nonneg (by positivity) (mul_nonneg hN (by linarith))
  have hineq : ∀ σ : ℝ, 2 ≤ σ → 1 ≤ C ^ 2 * σ ^ (2 * k) * Real.exp (-(4 * α * σ)) := by
    intro σ hσ
    have hm := hmono (show σ ∈ Set.Ioi (1 / 2 : ℝ) from by simp only [Set.mem_Ioi]; linarith)
      (show σ + 2 ∈ Set.Ioi (1 / 2 : ℝ) from by simp only [Set.mem_Ioi]; linarith) (by linarith)
    have hg := hgrow σ hσ
    have hz : (1 / 2 : ℝ) < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; linarith
    have hξσ : ξ σ ≠ 0 := hξ.ne_zero _ hz.ne'
    have hN : 0 < ‖ξ (σ : ℂ)‖ := norm_pos_iff.2 hξσ
    have hcast : ((σ + 2 : ℝ) : ℂ) = (σ : ℂ) + 2 := by push_cast; ring
    unfold auxf at hm
    rw [hcast] at hm
    have hsq : ‖ξ ((σ : ℂ) + 2)‖ ^ 2 ≤ (C * σ ^ k * ‖ξ σ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hexp : Real.exp (-(α * (σ + 2 - 1 / 2) ^ 2)) =
        Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ)) * Real.exp (-(2 * α)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have he2 : Real.exp (-(2 * α)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hE : 0 < Real.exp (-(α * (σ - 1 / 2) ^ 2)) := Real.exp_pos _
    have hE4 : 0 < Real.exp (-(4 * α * σ)) := Real.exp_pos _
    have h1 : ‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2)) ≤
        (C * σ ^ k * ‖ξ σ‖) ^ 2 *
          (Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ))) := by
      calc ‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2))
          ≤ ‖ξ ((σ : ℂ) + 2)‖ ^ 2 * Real.exp (-(α * (σ + 2 - 1 / 2) ^ 2)) := hm
        _ ≤ (C * σ ^ k * ‖ξ σ‖) ^ 2 * Real.exp (-(α * (σ + 2 - 1 / 2) ^ 2)) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = (C * σ ^ k * ‖ξ σ‖) ^ 2 *
              (Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ))) *
              Real.exp (-(2 * α)) := by rw [hexp]; ring
        _ ≤ (C * σ ^ k * ‖ξ σ‖) ^ 2 *
              (Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ))) * 1 :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
        _ = _ := mul_one _
    have hpos' : 0 < ‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2)) := by positivity
    have h2 : (C * σ ^ k * ‖ξ σ‖) ^ 2 *
          (Real.exp (-(α * (σ - 1 / 2) ^ 2)) * Real.exp (-(4 * α * σ))) =
        (C ^ 2 * σ ^ (2 * k) * Real.exp (-(4 * α * σ))) *
          (‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2))) := by ring
    rw [h2] at h1
    by_contra hlt
    have hlt' := not_le.1 hlt
    have h3 : (C ^ 2 * σ ^ (2 * k) * Real.exp (-(4 * α * σ))) *
          (‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2))) <
        1 * (‖ξ σ‖ ^ 2 * Real.exp (-(α * (σ - 1 / 2) ^ 2))) :=
      mul_lt_mul_of_pos_right hlt' hpos'
    linarith
  have htend : Tendsto (fun σ : ℝ => C ^ 2 / (4 * α) ^ (2 * k) *
      ((4 * α * σ) ^ (2 * k) * Real.exp (-(4 * α * σ)))) atTop
      (𝓝 (C ^ 2 / (4 * α) ^ (2 * k) * 0)) := by
    refine Tendsto.const_mul _ ?_
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp
      (tendsto_id.const_mul_atTop (by positivity))
  rw [mul_zero] at htend
  have hev : ∀ᶠ σ : ℝ in atTop, C ^ 2 / (4 * α) ^ (2 * k) *
      ((4 * α * σ) ^ (2 * k) * Real.exp (-(4 * α * σ))) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨σ, hσ1, hσ2⟩ := (hev.and (eventually_ge_atTop 2)).exists
  have h := hineq σ hσ2
  have h4 : (4 * α) ^ (2 * k) ≠ 0 := by positivity
  have heq : C ^ 2 / (4 * α) ^ (2 * k) * ((4 * α * σ) ^ (2 * k) * Real.exp (-(4 * α * σ))) =
      C ^ 2 * σ ^ (2 * k) * Real.exp (-(4 * α * σ)) := by
    rw [mul_pow (4 * α) σ]
    field_simp
  linarith

end Bach.PFA
end
end

-- BachClassGroup.PartialFractionsA
section
noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Bach

theorem partialFractionsThmA (hA : AffineLemma) : PartialFractionsThm := by
  intro ξ hξ hpos
  obtain ⟨α, β, hα, hG⟩ := hA (PFA.GG ξ) (PFA.GG_differentiable hξ hpos)
    (fun s hs => PFA.re_GG_nonneg hξ hpos hs) (fun s hs => PFA.re_GG_nonpos hξ hpos hs)
  have hα0 : α = 0 := PFA.alpha_zero hξ hpos hα hG
  have key : ∀ s : ℂ, 1 / 2 < s.re → logDeriv ξ s = β * I + PFA.Phi ξ s := by
    intro s hs
    have h1 := PFA.GG_eq hξ hpos (hξ.ne_zero s hs.ne')
    rw [hG s, hα0, PFA.HH, Complex.ofReal_zero, zero_mul, zero_add] at h1
    rw [h1]
    ring
  refine ⟨fun s hs => ?_, fun s s₁ hs hs₁ => ?_⟩
  · have h := PFA.hasSum_re_Phi hξ hpos s
    have e : (logDeriv ξ s).re = (PFA.Phi ξ s).re := by
      rw [key s hs, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add]
    rw [e]
    exact h
  · have h1 := (PFA.term_summable hξ hpos s).hasSum
    have h2 := (PFA.term_summable hξ hpos s₁).hasSum
    have h3 := h1.sub h2
    have e1 : (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℂ) * (1 / (s - ρ) - 1 / (s₁ - ρ))) =
        fun ρ => PFA.term ξ s ρ - PFA.term ξ s₁ ρ := by
      ext ρ
      simp only [PFA.term]
      ring
    have e2 : logDeriv ξ s - logDeriv ξ s₁ =
        (∑' ρ, PFA.term ξ s ρ) - ∑' ρ, PFA.term ξ s₁ ρ := by
      rw [key s hs, key s₁ hs₁, PFA.Phi, PFA.Phi]
      ring
    rw [e1, e2]
    exact h3

end Bach
end
end

-- BachClassGroup.GammaRatio
section
open Complex MeasureTheory Set

namespace Bach

lemma norm_betaIntegral_le {x₀ δ : ℝ} (hx₀ : 0 < x₀) (hδ : 0 < δ) {u : ℂ} (hu : x₀ ≤ u.re) :
    ‖Complex.betaIntegral u δ‖ ≤
      ∫ t in (0 : ℝ)..1, ‖(t : ℂ) ^ ((x₀ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1)‖ := by
  have hgint : IntervalIntegrable
      (fun t : ℝ => ‖(t : ℂ) ^ ((x₀ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1)‖) volume 0 1 :=
    (Complex.betaIntegral_convergent (u := (x₀ : ℂ)) (v := (δ : ℂ))
      (by simpa using hx₀) (by simpa using hδ)).norm
  unfold Complex.betaIntegral
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hgint
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
  refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 ?_
  simp only [sub_re, ofReal_re, one_re]
  linarith

lemma Gamma_div_Gamma_add {u : ℂ} {δ : ℝ} (hu : 0 < u.re) (hδ : 0 < δ) :
    Complex.Gamma u / Complex.Gamma (u + δ) =
      Complex.betaIntegral u δ / Complex.Gamma δ := by
  have hδre : 0 < (δ : ℂ).re := by simpa using hδ
  have hmul := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hδre
  have hne : Complex.Gamma (u + δ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re, ofReal_re]; linarith)
  have hneδ : Complex.Gamma (δ : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hδre
  rw [div_eq_div_iff hne hneδ, hmul]
  ring

lemma Gammaℝ_ratio (s : ℂ) (δ : ℝ) :
    Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ) =
      (Real.pi : ℂ) ^ (δ : ℂ) *
        (Complex.Gamma ((s - δ) / 2) / Complex.Gamma ((s - δ) / 2 + δ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : (s + δ) / 2 = (s - δ) / 2 + δ := by ring
  have e3 : (Real.pi : ℂ) ^ (-(s - δ) / 2) =
      (Real.pi : ℂ) ^ (δ : ℂ) * (Real.pi : ℂ) ^ (-(s + δ) / 2) := by
    rw [← Complex.cpow_add _ _ hpi]
    congr 1
    ring
  have hne : (Real.pi : ℂ) ^ (-(s + δ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi]
    exact Complex.exp_ne_zero _
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, e3, e1, mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ hne]

theorem gammaRatioBound : GammaRatioBound := by
  intro δ hδ hδ2
  have hx₀ : 0 < (1 / 2 - δ) / 2 := by linarith
  refine ⟨Real.pi ^ δ * ((∫ t in (0 : ℝ)..1,
      ‖(t : ℂ) ^ ((((1 / 2 - δ) / 2 : ℝ) : ℂ) - 1) * (1 - (t : ℂ)) ^ ((δ : ℂ) - 1)‖) /
        ‖Complex.Gamma δ‖), fun s hs => ?_⟩
  have hure : (1 / 2 - δ) / 2 ≤ ((s - δ) / 2).re := by
    have h : ((s - δ) / 2).re = (s.re - δ) / 2 := by simp
    rw [h]
    linarith
  rw [Gammaℝ_ratio, Gamma_div_Gamma_add (lt_of_lt_of_le hx₀ hure) hδ, norm_mul, norm_div,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.ofReal_re]
  gcongr
  exact norm_betaIntegral_le hx₀ hδ hure

end Bach
end

-- RankBridge.Strip
section
noncomputable section
open Filter Set
open scoped Topology
namespace Bach.FiniteOrder

lemma shift_large {z : ℂ} (hz : -1 / 2 ≤ z.re) : 1 ≤ ‖z + 2‖ := by
  refine le_trans ?_ (Complex.re_le_norm (z + 2))
  rw [Complex.add_re, Complex.re_ofNat]
  linarith

lemma shift_square {z : ℂ} (hz : -1 / 2 ≤ z.re) (n : ℕ) :
    (‖z‖ + 1)^2 ≤ 16 * ‖z + 2‖^(n+2) := by
  have hm := shift_large hz
  have h0 : ‖z‖ ≤ ‖z + 2‖ + 2 := by
    simpa using norm_sub_le (z + 2) (2 : ℂ)
  calc
    _ ≤ (4 * ‖z + 2‖)^2 := by gcongr; linarith
    _ = 16 * ‖z + 2‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by omega)) (by norm_num)

theorem strip_power_bound (F : ℂ → ℂ) (hF : Differentiable ℂ F) (n : ℕ)
    (hg : ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖F z‖ ≤ C * (‖z‖ + 1)^2 * Real.exp (B * |z.im|))
    {M : ℝ} (ha : ∀ z : ℂ, z.re = -1 / 2 → ‖F z‖ ≤ M * ‖z+2‖^(n+2))
    (hb : ∀ z : ℂ, z.re = 3 / 2 → ‖F z‖ ≤ M * ‖z+2‖^(n+2))
    {z : ℂ} (hz : -1 / 2 ≤ z.re) (hz' : z.re ≤ 3 / 2) :
    ‖F z‖ ≤ M * ‖z+2‖^(n+2) := by
  let G (w : ℂ) := F w / (w+2)^(n+2)
  have hq (w : ℂ) (hw : -1 / 2 ≤ w.re) (c : ℝ) :
      ‖G w‖ ≤ c ↔ ‖F w‖ ≤ c * ‖w+2‖^(n+2) := by
    dsimp only [G]; rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (zero_lt_one.trans_le (shift_large hw)) _)]
  apply (hq z hz M).mp
  refine PhragmenLindelof.vertical_strip (a := -1/2) (b := 3/2) ?_ ?_
    (fun w hw => (hq w hw.ge _).mpr (ha w hw))
    (fun w hw => (hq w (by linarith) _).mpr (hb w hw)) hz hz'
  · apply DifferentiableOn.diffContOnCl
    have incl : closure (Complex.re ⁻¹' Ioo (-1/2) (3/2)) ⊆ {w : ℂ | -1/2 ≤ w.re} :=
      closure_minimal (fun _ hw => hw.1.le) (isClosed_le continuous_const Complex.continuous_re)
    intro w hw
    exact ((hF w).div ((differentiableAt_id.add_const (2 : ℂ)).pow (n+2))
       (pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le (shift_large (incl hw)))))).differentiableWithinAt
  · obtain ⟨C, B, hC, hB, hg⟩ := hg
    refine ⟨1, by linarith [Real.pi_gt_three], B, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨C*16, ?_⟩
    rw [Filter.eventually_inf_principal]
    refine Eventually.of_forall fun w hw => ?_
    have hw1 : -1 / 2 ≤ w.re := hw.1.le
    have hw2 : w.re ≤ 3 / 2 := hw.2.le
    rw [Real.norm_eq_abs, Real.abs_exp, one_mul]
    apply (hq w hw1 _).mpr
    have hle : |w.im| ≤ Real.exp |w.im| := by linarith [Real.add_one_le_exp |w.im|]
    calc
      _ ≤ _ := hg w hw1 hw2
      _ ≤ C * (16 * ‖w+2‖^(n+2)) * Real.exp (B * Real.exp |w.im|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (shift_square hw1 n) hC.le)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hB)) (by positivity) (by positivity)
      _ = _ := by ring
end Bach.FiniteOrder
end
end
