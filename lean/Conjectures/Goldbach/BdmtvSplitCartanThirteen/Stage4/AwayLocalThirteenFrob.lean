import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalThirteenTrans
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Basic

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4: `q = 13` Moving Lemma & Gauss-Norm Evaluation Unit Lemma

Proves the three main engines for the bad-reduction prime `q = 13`:
1. `mapPt_frob13_mem_redPts13` (Galois/Frobenius invariance of `redPts13 E` for `ℚ`-divisors) and
   `exists_orbit_separator_int` (uniform-degree `ℤ`-homogeneous forms separating `Frob_13`-orbits).
2. `exists_avoiding_form_eff_13` and `exists_moving_func_13`: moving any `SmoothAt13` divisor
   `D : Div0 ℚ` to a `SmoothAt13` divisor with `redPts13` disjoint from any `Frob_13`-invariant set.
3. `padicValRat_evalDiv_eq_zero_of_disjRed13`: if `DisjRed13 (divFuncRaw f) E.1` (for ANY
   `f : (QfFuncField ℚ)ˣ` and `E : Div0 ℚ`, with NO `SmoothAt13` hypothesis required!), then
   `padicValRat 13 (evalDiv f E.1) = 0`.
-/

namespace BdmtvSplitCartan13.Stage4

open BdmtvSplitCartan13.Stage2
open scoped Classical

theorem mapV_sum {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {ι : Type*} (s : Finset ι) (f : ι → V d R) :
    mapV d φ (∑ i ∈ s, f i) = ∑ i ∈ s, mapV d φ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mapV_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, mapV_add, ih, Finset.sum_insert ha]

theorem evalV_sum {d : ℕ} {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → V d R)
    (x y z : R) :
    evalV d (∑ i ∈ s, f i) x y z = ∑ i ∈ s, evalV d (f i) x y z := by
  induction s using Finset.induction_on with
  | empty => simp [evalV_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, evalV_add, ih, Finset.sum_insert ha]

/-! ## Section 1: `mulV` Non-Vanishing in `k13` & `Frob_13`-Invariance of `redPts13` -/

private lemma infinite_QfPoint_k13 : Infinite (QfPoint k13) := by
  have hlift : ∀ b : k13, ∃ a : k13, qfPoly a b 1 = 0 := by
    intro b
    obtain ⟨bO, hbO⟩ := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal O13) b
    have hbO' : ψ13 bO = b := hbO
    let f : Polynomial O13 := qfPoly Polynomial.X (Polynomial.C bO) 1
    have hf_monic : f.Monic := by
      have h1 : f = Polynomial.X ^ 3 + (Polynomial.C (-bO ^ 2 - 3) * Polynomial.X ^ 2 +
          (Polynomial.C (bO ^ 3 + 2 * bO + 1) * Polynomial.X + Polynomial.C (bO ^ 2 - 3 * bO + 1))) := by
        unfold f qfPoly; simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring
      rw [h1]
      have hdeg : (Polynomial.C (-bO ^ 2 - 3) * Polynomial.X ^ 2 +
          (Polynomial.C (bO ^ 3 + 2 * bO + 1) * Polynomial.X +
          Polynomial.C (bO ^ 2 - 3 * bO + 1)) : Polynomial O13).degree <
          (Polynomial.X ^ 3 : Polynomial O13).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · calc _ ≤ (Polynomial.C _ : Polynomial O13).degree + (Polynomial.X ^ 2 : Polynomial O13).degree :=
                  Polynomial.degree_mul_le _ _
            _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
            _ < 3 := by decide
        · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
          calc _ ≤ (Polynomial.C _ : Polynomial O13).degree + (Polynomial.X : Polynomial O13).degree :=
                Polynomial.degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
            _ < 3 := by decide
      exact (Polynomial.monic_X_pow 3).add_of_left hdeg
    let fK : Polynomial Qbar := f.map O13.subtype
    have hfK_monic : fK.Monic := hf_monic.map O13.subtype
    have hdeg_pos : 0 < fK.degree := by
      have h3 : f.natDegree = 3 := by
        have h1 : f = Polynomial.X ^ 3 + (Polynomial.C (-bO ^ 2 - 3) * Polynomial.X ^ 2 +
            (Polynomial.C (bO ^ 3 + 2 * bO + 1) * Polynomial.X + Polynomial.C (bO ^ 2 - 3 * bO + 1))) := by
          unfold f qfPoly; simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring
        rw [h1]
        have hdeg : (Polynomial.C (-bO ^ 2 - 3) * Polynomial.X ^ 2 +
            (Polynomial.C (bO ^ 3 + 2 * bO + 1) * Polynomial.X +
            Polynomial.C (bO ^ 2 - 3 * bO + 1)) : Polynomial O13).degree <
            (Polynomial.X ^ 3 : Polynomial O13).degree := by
          rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · calc _ ≤ (Polynomial.C _ : Polynomial O13).degree + (Polynomial.X ^ 2 : Polynomial O13).degree :=
                    Polynomial.degree_mul_le _ _
              _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
              _ < 3 := by decide
          · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
            calc _ ≤ (Polynomial.C _ : Polynomial O13).degree + (Polynomial.X : Polynomial O13).degree :=
                  Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
              _ < 3 := by decide
        have hdeq := Polynomial.degree_add_eq_left_of_degree_lt hdeg
        rw [Polynomial.degree_X_pow] at hdeq
        exact Polynomial.natDegree_eq_of_degree_eq_some hdeq
      rw [Polynomial.degree_eq_natDegree hfK_monic.ne_zero]
      have hnd : fK.natDegree = 3 := by
        rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, h3]
      rw [hnd]; decide
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root fK (ne_of_gt hdeg_pos)
    have hα_mem : α ∈ O13 := by
      have hint : IsIntegral O13 α := ⟨f, hf_monic, by rw [Polynomial.eval₂_eq_eval_map]; exact hα⟩
      exact (IsIntegrallyClosed.isIntegral_iff.mp hint).elim fun r hr => hr ▸ r.2
    have hfO : f.eval ⟨α, hα_mem⟩ = 0 := by
      apply Subtype.ext
      change O13.subtype (f.eval ⟨α, hα_mem⟩) = 0
      rw [← Polynomial.eval_map_apply O13.subtype ⟨α, hα_mem⟩]
      exact hα
    have hQ_O : qfPoly (⟨α, hα_mem⟩ : O13) bO 1 = 0 := by simpa [f, qfPoly] using hfO
    refine ⟨ψ13 ⟨α, hα_mem⟩, ?_⟩
    have hψ := congrArg ψ13 hQ_O
    simp only [qfPoly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] at hψ
    rwa [hbO'] at hψ
  choose aOf haOf using hlift
  let emb : k13 → QfPoint k13 := fun b => mkAffPt (aOf b) b (haOf b)
  have hemb_inj : Function.Injective emb := by
    intro b1 b2 h
    rcases mkPt_eq_iff.mp h with ⟨u, _, _, hy, hz⟩
    rw [mul_one] at hz; subst hz; simpa using hy
  exact Infinite.of_injective emb hemb_inj

theorem mulV_ne_zero_k13 {d1 d2 : ℕ} {A : V d1 k13} {B : V d2 k13}
    (hA : A ≠ 0) (hB : B ≠ 0) : mulV d1 d2 A B ≠ 0 := by
  have : Infinite (QfPoint k13) := infinite_QfPoint_k13
  let bad : Finset (QfPoint k13) :=
    (finite_zeros_evalV_k13 hA).toFinset ∪ (finite_zeros_evalV_k13 hB).toFinset
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset bad
  intro h0
  have h1 : evalVZero (mulV d1 d2 A B) P := by
    induction P using Quotient.inductionOn with
    | h t => change evalV (d1 + d2) (mulV d1 d2 A B) t.x t.y t.z = 0; rw [h0]; simp [evalV]
  induction P using Quotient.inductionOn with
  | h t =>
    have h1' : evalV (d1 + d2) (mulV d1 d2 A B) t.x t.y t.z = 0 := h1
    rw [evalV_mulV d1 d2 A B t.x t.y t.z t.hQ] at h1'
    rcases mul_eq_zero.mp h1' with hA0 | hB0
    · apply hP; rw [Finset.mem_union]; left
      exact (Set.Finite.mem_toFinset _).mpr hA0
    · apply hP; rw [Finset.mem_union]; right
      exact (Set.Finite.mem_toFinset _).mpr hB0

theorem mapPt_frob13_S13_pt : mapPt (frobenius k13 13) S13_pt = S13_pt := by
  change mkPt ((6 : k13) ^ 13) ((11 : k13) ^ 13) ((1 : k13) ^ 13) _ _ =
    mkPt (6 : k13) (11 : k13) (1 : k13) _ _
  have h6 : (6 : k13) ^ 13 = (6 : k13) := by
    have hz : ((6 : ZMod 13) ^ 13 : ZMod 13) = 6 := ZMod.pow_card 6
    have h1 := congrArg (ZMod.castHom (dvd_refl 13) k13) hz
    simp only [map_pow, map_ofNat] at h1; exact h1
  have h11 : (11 : k13) ^ 13 = (11 : k13) := by
    have hz : ((11 : ZMod 13) ^ 13 : ZMod 13) = 11 := ZMod.pow_card 11
    have h1 := congrArg (ZMod.castHom (dvd_refl 13) k13) hz
    simp only [map_pow, map_ofNat] at h1; exact h1
  apply mkPt_eq_iff.mpr
  refine ⟨1, one_ne_zero, by simp [h6], by simp [h11], by simp⟩

/-- Lifting `Frob_13` from a finite subset `{x, y, z} ⊆ O13` to a global automorphism
`σ : Qbar ≃ₐ[ℚ] Qbar` that preserves `O13` on `{x, y, z}` and acts as `a ↦ a ^ 13` modulo `𝔪_{O13}`. -/
private lemma exists_gal_frob13_on_triple (x y z : O13) :
    ∃ (σ : Qbar ≃ₐ[ℚ] Qbar) (x' y' z' : O13),
      (x' : Qbar) = σ (x : Qbar) ∧ (y' : Qbar) = σ (y : Qbar) ∧ (z' : Qbar) = σ (z : Qbar) ∧
      ψ13 x' = (ψ13 x) ^ 13 ∧ ψ13 y' = (ψ13 y) ^ 13 ∧ ψ13 z' = (ψ13 z) ^ 13 := by
  let S0 : Set Qbar := {(x : Qbar), (y : Qbar), (z : Qbar)}
  let L0 : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ S0
  have hfin0 : FiniteDimensional ℚ L0 :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  let K : IntermediateField ℚ Qbar := IntermediateField.normalClosure ℚ L0 Qbar
  have : FiniteDimensional ℚ K := normalClosure.is_finiteDimensional ℚ L0 Qbar
  have : Normal ℚ K := normalClosure.normal ℚ L0 Qbar
  have : IsGalois ℚ K := ⟨⟩
  have : NumberField K := ⟨⟩
  let B := NumberField.RingOfIntegers K
  -- Canonical ring hom `ιB : B →+* O13` since every algebraic integer is in `O13`.
  have hB_mem : ∀ b : B, ((b : K) : Qbar) ∈ O13 := fun b => by
    have hintZ : IsIntegral ℤ ((b : K) : Qbar) := by
      have h1 : IsIntegral ℤ (b : K) := b.2
      exact h1.map (IsScalarTower.toAlgHom ℤ K Qbar)
    have hintO : IsIntegral O13 ((b : K) : Qbar) := hintZ.tower_top
    exact (IsIntegrallyClosed.isIntegral_iff.mp hintO).elim fun r hr => hr ▸ r.2
  let ιB : B →+* O13 :=
    { toFun := fun b => ⟨((b : K) : Qbar), hB_mem b⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let 𝔮 : Ideal B := Ideal.comap ιB (IsLocalRing.maximalIdeal O13)
  have h𝔮_prime : 𝔮.IsPrime := Ideal.comap_isPrime ιB (IsLocalRing.maximalIdeal O13)
  have h13_𝔮 : (13 : B) ∈ 𝔮 := by
    change ιB (13 : B) ∈ IsLocalRing.maximalIdeal O13
    simpa [ιB, map_ofNat] using thirteen_mem_maximalIdeal_O13
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := fun h0 => by
    rw [h0, Ideal.mem_bot] at h13_𝔮
    exact (by norm_num : (13 : B) ≠ 0) h13_𝔮
  have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne_bot
  let pZ : Ideal ℤ := Ideal.span {(13 : ℤ)}
  have hpZ_max : pZ.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_iff_natAbs_prime.mpr (by decide)).irreducible
  have h𝔮_over : 𝔮.LiesOver pZ := by
    rw [Ideal.liesOver_iff]
    refine hpZ_max.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime (algebraMap ℤ B) 𝔮)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    change (13 : B) ∈ 𝔮; exact h13_𝔮
  -- `O13 ∩ K` equals `Localization.AtPrime 𝔮`: every `a ∈ K` with `(a : Qbar) ∈ O13` writes as `α / β` with `β ∉ 𝔮`.
  have hS_le : 𝔮.primeCompl ≤ nonZeroDivisors B := fun b hb =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hb (h0 ▸ 𝔮.zero_mem)
  let R := Localization.subalgebra K 𝔮.primeCompl hS_le
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B h𝔮_ne_bot R
  have hOK_rat : ∀ a : K, (a : Qbar) ∈ O13 →
      ∃ α β : B, β ∉ 𝔮 ∧ (a : Qbar) * (ιB β : Qbar) = (ιB α : Qbar) := by
    intro a haO
    have haR : a ∈ R := by
      by_contra hnot
      have ha_ne : a ≠ 0 := fun h0 => hnot (h0 ▸ R.zero_mem)
      rcases ValuationRing.isInteger_or_isInteger R a with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact hnot (hr ▸ r.2)
      · have hr_max : r ∈ IsLocalRing.maximalIdeal R := by
          by_contra hnotm
          have hru : IsUnit r := (IsLocalRing.notMem_maximalIdeal.mp hnotm)
          rcases isUnit_iff_exists_inv.mp hru with ⟨ri, hri⟩
          have hai : algebraMap R K ri = a := by
            have h1 : algebraMap R K r * algebraMap R K ri = 1 := by
              rw [← map_mul, hri, map_one]
            rw [hr] at h1
            exact mul_left_cancel₀ (inv_ne_zero ha_ne) (h1.trans (inv_mul_cancel₀ ha_ne).symm)
          exact hnot (hai ▸ ri.2)
        -- `r ∈ 𝔪_R` implies `ιR r ∈ 𝔪_{O13}`, contradicting `a * a⁻¹ = 1`!
        obtain ⟨⟨α, ⟨β, hβ_mem⟩⟩, hr_eq⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl r
        dsimp only at hr_eq
        have hα_𝔮 : α ∈ 𝔮 := by
          have h1 : algebraMap B R α ∈ IsLocalRing.maximalIdeal R := by
            have h2 := IsLocalization.mk'_spec' R α ⟨β, hβ_mem⟩
            rw [hr_eq] at h2
            rw [← h2]
            exact Ideal.mul_mem_left _ _ hr_max
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔮 α).mp h1
        have hrK : (r : K) * algebraMap B K β = algebraMap B K α := by
          have h1 := IsLocalization.mk'_spec' R α ⟨β, hβ_mem⟩
          rw [hr_eq] at h1
          have h2 := congrArg (algebraMap R K) h1
          simp only [map_mul, ← IsScalarTower.algebraMap_apply] at h2
          rw [mul_comm]; exact h2
        have hβ_O : (ιB β : O13) = ⟨a, haO⟩ * ιB α := by
          apply Subtype.ext
          have h1 : (a⁻¹ : Qbar) * (ιB β : Qbar) = (ιB α : Qbar) := by
            have h2 := congrArg (algebraMap K Qbar) hrK
            rw [map_mul] at h2
            have hr' : algebraMap K Qbar (r : K) = (a : Qbar)⁻¹ := by
              change algebraMap K Qbar (algebraMap R K r) = (algebraMap K Qbar a)⁻¹
              rw [hr, map_inv₀]
            rw [hr'] at h2
            exact h2
          have haK_ne : (a : Qbar) ≠ 0 := fun h0 => ha_ne (Subtype.ext h0)
          calc (ιB β : Qbar) = (a : Qbar) * ((a : Qbar)⁻¹ * (ιB β : Qbar)) := by
                rw [← mul_assoc, mul_inv_cancel₀ haK_ne, one_mul]
            _ = (a : Qbar) * (ιB α : Qbar) := by rw [h1]
        have hβ_𝔮 : β ∈ 𝔮 := by
          change ιB β ∈ IsLocalRing.maximalIdeal O13
          rw [hβ_O]
          exact Ideal.mul_mem_left _ _ hα_𝔮
        exact hβ_mem hβ_𝔮
    obtain ⟨⟨α, ⟨β, hβ_mem⟩⟩, hr_eq⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl (⟨a, haR⟩ : R)
    dsimp only at hr_eq
    refine ⟨α, β, hβ_mem, ?_⟩
    have h1 := IsLocalization.mk'_spec' R α ⟨β, hβ_mem⟩
    rw [hr_eq] at h1
    have h2 := congrArg (algebraMap R K) h1
    have h3 : a * algebraMap B K β = algebraMap B K α := by
      simp only [map_mul, ← IsScalarTower.algebraMap_apply] at h2
      rw [mul_comm]; exact h2
    have h4 := congrArg (algebraMap K Qbar) h3
    rw [map_mul] at h4
    exact h4
  -- Build `Frob_13 ∈ Aut((B ⧸ 𝔮)/(ℤ ⧸ pZ))` and lift via `Ideal.Quotient.stabilizerHom_surjective`!
  let := IsIntegralClosure.MulSemiringAction ℤ ℚ K B
  have : Algebra.IsInvariant ℤ B (K ≃ₐ[ℚ] K) := Algebra.isInvariant_of_isGalois ℤ ℚ K B
  let : Field (B ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  let : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
  have h13_pZ : (13 : ℤ ⧸ pZ) = 0 := by
    have h1 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (13 : ℤ)))
    simpa [pZ, map_ofNat] using h1
  have : CharP (ℤ ⧸ pZ) 13 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 13)).mpr h13_pZ
  have h13_BQ : (13 : B ⧸ 𝔮) = 0 := by
    have h1 := Ideal.Quotient.eq_zero_iff_mem.mpr h13_𝔮
    simpa [map_ofNat] using h1
  have : CharP (B ⧸ 𝔮) 13 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 13)).mpr h13_BQ
  have : Finite (ℤ ⧸ pZ) := Finite.of_equiv (ZMod 13) (Int.quotientSpanNatEquivZMod 13).symm.toEquiv
  have : Module.Finite ℤ (B ⧸ 𝔮) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ 𝔮).toLinearMap
    Ideal.Quotient.mk_surjective
  have : Module.Finite (ℤ ⧸ pZ) (B ⧸ 𝔮) := Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pZ) (B ⧸ 𝔮)
  have : Finite (B ⧸ 𝔮) := Module.finite_of_finite (ℤ ⧸ pZ)
  let frobRing : (B ⧸ 𝔮) →+* (B ⧸ 𝔮) := frobenius (B ⧸ 𝔮) 13
  have hfrob_comm : ∀ c : ℤ ⧸ pZ, frobRing (algebraMap (ℤ ⧸ pZ) (B ⧸ 𝔮) c) =
      algebraMap (ℤ ⧸ pZ) (B ⧸ 𝔮) c := by
    intro c
    obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective c
    change (algebraMap (ℤ ⧸ pZ) (B ⧸ 𝔮) (Ideal.Quotient.mk pZ n)) ^ 13 = _
    rw [← map_pow]
    congr 1
    have hz : ((n : ZMod 13) ^ 13 : ZMod 13) = (n : ZMod 13) := ZMod.pow_card (n : ZMod 13)
    have hmap := congrArg (ZMod.castHom (dvd_refl 13) (ℤ ⧸ pZ)) hz
    simp only [map_pow, map_intCast] at hmap
    exact hmap
  let frobAlg : (B ⧸ 𝔮) →ₐ[ℤ ⧸ pZ] (B ⧸ 𝔮) :=
    { toRingHom := frobRing, commutes' := hfrob_comm }
  let frobEquiv : (B ⧸ 𝔮) ≃ₐ[ℤ ⧸ pZ] (B ⧸ 𝔮) :=
    AlgEquiv.ofBijective frobAlg (Finite.injective_iff_bijective.mp frobRing.injective)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective (A := ℤ) (B := B) (K ≃ₐ[ℚ] K) pZ 𝔮 frobEquiv
  let σ : Qbar ≃ₐ[ℚ] Qbar := g.1.liftNormal Qbar
  -- Verify `ψ13(σ a) = (ψ13 a)^13` for EVERY `a ∈ O13` with `(a : Qbar) ∈ K`!
  have hact_B : ∀ b : B, ((g.1 • b : B) : K) = g.1 (b : K) := fun b =>
    algebraMap_galRestrictHom_apply ℤ ℚ K B g.1 b
  have hψ_B : ∀ b : B, ψ13 (ιB (g.1 • b)) = (ψ13 (ιB b)) ^ 13 := by
    intro b
    have hq := AlgEquiv.congr_fun hg (Ideal.Quotient.mk 𝔮 b)
    have h1 : Ideal.Quotient.mk 𝔮 (g.1 • b) = (Ideal.Quotient.mk 𝔮 b) ^ 13 := hq
    have hdiff : g.1 • b - b ^ 13 ∈ 𝔮 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h1, sub_self]
    have hdiffO : ιB (g.1 • b) - (ιB b) ^ 13 ∈ IsLocalRing.maximalIdeal O13 := by
      have h2 : ιB (g.1 • b - b ^ 13) ∈ IsLocalRing.maximalIdeal O13 := hdiff
      simpa [map_sub, map_pow] using h2
    exact sub_eq_zero.mp (by rw [← map_pow, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hdiffO)
  have hlift_K : ∀ a : O13, (a : Qbar) ∈ K →
      ∃ a' : O13, (a' : Qbar) = σ (a : Qbar) ∧ ψ13 a' = (ψ13 a) ^ 13 := by
    intro a haK
    obtain ⟨α, β, hβ_not, hmul⟩ := hOK_rat ⟨(a : Qbar), haK⟩ a.2
    have hβ_ne : ψ13 (ιB β) ≠ 0 := fun h0 => by
      have hmem : ιB β ∈ IsLocalRing.maximalIdeal O13 := Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact hβ_not hmem
    have hgβ_ne : ψ13 (ιB (g.1 • β)) ≠ 0 := by rw [hψ_B]; exact pow_ne_zero 13 hβ_ne
    rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero _).mpr hgβ_ne) with ⟨gβi, hgβi⟩
    let a' : O13 := ιB (g.1 • α) * gβi
    have hσ_mul : σ (a : Qbar) * (ιB (g.1 • β) : Qbar) = (ιB (g.1 • α) : Qbar) := by
      have h1 := congrArg σ hmul
      rw [map_mul] at h1
      have hσα : σ (ιB α : Qbar) = (ιB (g.1 • α) : Qbar) := by
        change σ (algebraMap K Qbar (α : K)) = algebraMap K Qbar ((g.1 • α : B) : K)
        rw [hact_B, AlgEquiv.liftNormal_commutes]
      have hσβ : σ (ιB β : Qbar) = (ιB (g.1 • β) : Qbar) := by
        change σ (algebraMap K Qbar (β : K)) = algebraMap K Qbar ((g.1 • β : B) : K)
        rw [hact_B, AlgEquiv.liftNormal_commutes]
      rwa [hσα, hσβ] at h1
    have ha'_eq : (a' : Qbar) = σ (a : Qbar) := by
      have hgβK : (ιB (g.1 • β) : Qbar) * (gβi : Qbar) = 1 := by
        simpa [map_mul] using congrArg O13.subtype hgβi
      calc (a' : Qbar) = (ιB (g.1 • α) : Qbar) * (gβi : Qbar) := rfl
        _ = σ (a : Qbar) * (ιB (g.1 • β) : Qbar) * (gβi : Qbar) := by rw [hσ_mul]
        _ = σ (a : Qbar) * ((ιB (g.1 • β) : Qbar) * (gβi : Qbar)) := by ring
        _ = σ (a : Qbar) := by rw [hgβK, mul_one]
    have hψa' : ψ13 a' = (ψ13 a) ^ 13 := by
      have h1 : ψ13 a' * ψ13 (ιB (g.1 • β)) = ψ13 (ιB (g.1 • α)) := by
        dsimp only [a']; rw [map_mul, mul_assoc, ← map_mul, mul_comm gβi, hgβi, map_one, mul_one]
      have h2 : ψ13 a * ψ13 (ιB β) = ψ13 (ιB α) := by
        have hO : a * ιB β = ιB α := Subtype.ext hmul
        simpa [map_mul] using congrArg ψ13 hO
      rw [hψ_B, hψ_B] at h1
      have h3 : (ψ13 a) ^ 13 * (ψ13 (ιB β)) ^ 13 = (ψ13 (ιB α)) ^ 13 := by
        rw [← mul_pow, h2]
      exact mul_right_cancel₀ (pow_ne_zero 13 hβ_ne) (h1.trans h3.symm)
    exact ⟨a', ha'_eq, hψa'⟩
  have hL0_le_K : L0 ≤ K := IntermediateField.le_normalClosure L0
  have hxK : (x : Qbar) ∈ K := hL0_le_K (IntermediateField.subset_adjoin ℚ S0 (by simp [S0]))
  have hyK : (y : Qbar) ∈ K := hL0_le_K (IntermediateField.subset_adjoin ℚ S0 (by simp [S0]))
  have hzK : (z : Qbar) ∈ K := hL0_le_K (IntermediateField.subset_adjoin ℚ S0 (by simp [S0]))
  obtain ⟨x', hx'K, hx'ψ⟩ := hlift_K x hxK
  obtain ⟨y', hy'K, hy'ψ⟩ := hlift_K y hyK
  obtain ⟨z', hz'K, hz'ψ⟩ := hlift_K z hzK
  exact ⟨σ, x', y', z', hx'K, hy'K, hz'K, hx'ψ, hy'ψ, hz'ψ⟩

/-- **`Frob_13`-Invariance of `redPts13 E`**: for every `ℚ`-divisor `E : Stage2.Div ℚ`, the finite
set `redPts13 E` is preserved by `mapPt (frobenius k13 13)`. -/
theorem mapPt_frob13_mem_redPts13 (E : Stage2.Div ℚ) {Q : QfPoint k13} (hQ : Q ∈ redPts13 E) :
    mapPt (frobenius k13 13) Q ∈ redPts13 E := by
  rw [redPts13, Finset.mem_image] at hQ ⊢
  rcases hQ with ⟨v, hv, rfl⟩
  set P := ptOfPlaceQbar v
  obtain ⟨p⟩ := exists_primPt13 P
  rcases p with ⟨x, y, z, hQO, hred, hne, hQK, hPeq⟩
  obtain ⟨σ, x', y', z', hx'K, hy'K, hz'K, hx'ψ, hy'ψ, hz'ψ⟩ := exists_gal_frob13_on_triple x y z
  have hQ'K : qfPoly (x' : Qbar) (y' : Qbar) (z' : Qbar) = 0 := by
    rw [hx'K, hy'K, hz'K]
    simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg σ hQK
  have hQ'O : qfPoly x' y' z' = 0 := Subtype.ext hQ'K
  have hred' : ψ13 x' ≠ 0 ∨ ψ13 y' ≠ 0 ∨ ψ13 z' ≠ 0 := by
    rw [hx'ψ, hy'ψ, hz'ψ]
    rcases hred with h | h | h
    · exact Or.inl (pow_ne_zero 13 h)
    · exact Or.inr (Or.inl (pow_ne_zero 13 h))
    · exact Or.inr (Or.inr (pow_ne_zero 13 h))
  have hne' : (x' : Qbar) ≠ 0 ∨ (y' : Qbar) ≠ 0 ∨ (z' : Qbar) ≠ 0 := by
    rcases hred' with h | h | h
    · exact Or.inl fun h0 => h (by rw [show x' = 0 from Subtype.ext h0, map_zero])
    · exact Or.inr (Or.inl fun h0 => h (by rw [show y' = 0 from Subtype.ext h0, map_zero]))
    · exact Or.inr (Or.inr fun h0 => h (by rw [show z' = 0 from Subtype.ext h0, map_zero]))
  let P' : QfPoint Qbar := mapPt σ.toRingHom P
  have hP'eq : P' = mkPt (x' : Qbar) (y' : Qbar) (z' : Qbar) hne' hQ'K := by
    dsimp only [P']; rw [hPeq]
    apply mkPt_eq_iff.mpr
    refine ⟨1, one_ne_zero, by simp [hx'K], by simp [hy'K], by simp [hz'K]⟩
  -- `ptPlace P' ∈ (mapDiv (Rat.castHom Qbar) (divPosPart E + divNegPart E)).support`!
  set Eabs := divPosPart E + divNegPart E
  have hfix : mapDiv σ.toRingHom (mapDiv (Rat.castHom Qbar) Eabs) = mapDiv (Rat.castHom Qbar) Eabs := by
    rw [← mapDiv_comp]
    have hcomp : σ.toRingHom.comp (Rat.castHom Qbar) = Rat.castHom Qbar := Subsingleton.elim _ _
    rw [hcomp]
  have hP'_supp : ptPlace P' ∈ (mapDiv (Rat.castHom Qbar) Eabs).support := by
    set D := mapDiv (Rat.castHom Qbar) Eabs
    have hD_sum : D = ∑ w ∈ D.support, D w • Finsupp.single (ptPlace (ptOfPlaceQbar w)) (1 : ℤ) := by
      ext u
      change D u = Finsupp.applyAddHom u (∑ w ∈ D.support, _)
      rw [map_sum]
      by_cases hu : u ∈ D.support
      · rw [Finset.sum_eq_single u]
        · simp [ptPlace_ptOfPlaceQbar]
        · intro w _ hwu
          have hne_p : ptPlace (ptOfPlaceQbar w) ≠ u := by rw [ptPlace_ptOfPlaceQbar]; exact hwu
          simp [hne_p]
        · intro hnot; exact absurd hu hnot
      · rw [Finsupp.notMem_support_iff.mp hu]
        symm; refine Finset.sum_eq_zero fun w hw => ?_
        have hne_p : ptPlace (ptOfPlaceQbar w) ≠ u := by
          rw [ptPlace_ptOfPlaceQbar]; intro heq; exact hu (heq ▸ hw)
        simp [hne_p]
    have hmap_sum : mapDiv σ.toRingHom D =
        ∑ w ∈ D.support, D w • Finsupp.single (ptPlace (mapPt σ.toRingHom (ptOfPlaceQbar w))) (1 : ℤ) := by
      conv_lhs => rw [hD_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_zsmul, mapDiv, specDiv_ptPlace (R := Qbar) σ.toRingHom, mapPt_eq_specPt]
    have hmap_inj : Function.Injective (fun Q0 : QfPoint Qbar => mapPt σ.toRingHom Q0) := by
      intro Q1 Q2 h12
      have h3 := congrArg (mapPt σ.symm.toRingHom) h12
      have hcomp_id : ∀ Q0 : QfPoint Qbar, mapPt σ.symm.toRingHom (mapPt σ.toRingHom Q0) = Q0 := fun Q0 => by
        induction Q0 using Quotient.inductionOn with
        | h t =>
          apply mkPt_eq_iff.mpr
          refine ⟨1, one_ne_zero, by simp, by simp, by simp⟩
      rwa [hcomp_id, hcomp_id] at h3
    have hval : D (ptPlace P') = D v := by
      conv_lhs => rw [← hfix, hmap_sum]
      change Finsupp.applyAddHom (ptPlace P') (∑ w ∈ D.support, _) = D v
      rw [map_sum, Finset.sum_eq_single v]
      · simp [P', P]
      · intro w _ hwv
        have hne_p : ptPlace (mapPt σ.toRingHom (ptOfPlaceQbar w)) ≠ ptPlace P' := fun heq =>
          hwv (by
            have hpt := hmap_inj (ptPlace_injective Qbar heq)
            have h1 := congrArg ptPlace hpt
            rwa [ptPlace_ptOfPlaceQbar, ptPlace_ptOfPlaceQbar] at h1)
        change (D w • Finsupp.single (ptPlace (mapPt σ.toRingHom (ptOfPlaceQbar w))) (1 : ℤ)) (ptPlace P') = 0
        rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq => absurd heq hne_p), smul_zero]
      · intro hnot; exact absurd hv hnot
    rw [Finsupp.mem_support_iff, hval]
    exact Finsupp.mem_support_iff.mp hv
  refine ⟨ptPlace P', hP'_supp, ?_⟩
  rw [ptOfPlaceQbar_ptPlace]
  have hQ'red : qfPoly (ψ13 x') (ψ13 y') (ψ13 z') = 0 := by
    simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ13 hQ'O
  have hQred : qfPoly (ψ13 x) (ψ13 y) (ψ13 z) = 0 := by
    simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ13 hQO
  have hredP' : redPt13 P' = mkPt (ψ13 x') (ψ13 y') (ψ13 z') hred' hQ'red := by
    rw [hP'eq]; exact redPt13_mkPt_primitive hQ'O hred'
  have hredP : redPt13 P = mkPt (ψ13 x) (ψ13 y) (ψ13 z) hred hQred := by
    rw [hPeq]; exact redPt13_mkPt_primitive hQO hred
  rw [hredP', hredP]
  change mkPt (ψ13 x') (ψ13 y') (ψ13 z') hred' hQ'red =
    mkPt (frobenius k13 13 (ψ13 x)) (frobenius k13 13 (ψ13 y)) (frobenius k13 13 (ψ13 z)) _ _
  apply mkPt_eq_iff.mpr
  refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
  · rw [one_mul, frobenius_def]; exact hx'ψ
  · rw [one_mul, frobenius_def]; exact hy'ψ
  · rw [one_mul, frobenius_def]; exact hz'ψ

/-! ## Section 2: `Frob_13`-Orbit Separation by Uniform-Degree `ℤ`-Homogeneous Forms -/

private noncomputable local instance : Algebra (ZMod 13) k13 :=
  RingHom.toAlgebra (ZMod.castHom (dvd_refl 13) k13)

private lemma isAlgebraic_ZMod13_k13 : Algebra.IsAlgebraic (ZMod 13) k13 := by
  refine ⟨fun a => ?_⟩
  obtain ⟨aO, haO⟩ := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal O13) a
  have haO' : ψ13 aO = a := haO
  have hint : IsIntegral ℚ (aO : Qbar) := Algebra.IsIntegral.isIntegral (aO : Qbar)
  obtain ⟨p, hp_monic, hp_ev⟩ := hint
  -- Scale `p ∈ ℚ[X]` to a primitive `ℤ[X]` polynomial mod 13!
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  -- Clear denominators of `p`:
  let N : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (p.coeff i).pos
  let qZ : Polynomial ℤ := ∑ i ∈ p.support,
    Polynomial.C ((p.coeff i * (N : ℚ)).num) * Polynomial.X ^ i
  have hqZ_map : qZ.map (algebraMap ℤ ℚ) = Polynomial.C (N : ℚ) * p := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hcoeff : qZ.coeff i = if i ∈ p.support then (p.coeff i * (N : ℚ)).num else 0 := by
      change Polynomial.lcoeff ℤ i qZ = _
      dsimp only [qZ]
      rw [map_sum]
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [hcoeff]
    by_cases hi : i ∈ p.support
    · simp only [hi, ↓reduceIte]
      have hdvd : ((p.coeff i).den : ℕ) ∣ N := Finset.dvd_prod_of_mem _ hi
      rcases hdvd with ⟨k, hk⟩
      have hrat : p.coeff i * (N : ℚ) = (((p.coeff i).num * (k : ℤ) : ℤ) : ℚ) := by
        rw [hk, Nat.cast_mul, ← mul_assoc]
        have h1 : p.coeff i * ((p.coeff i).den : ℚ) = ((p.coeff i).num : ℚ) := by
          exact_mod_cast Rat.mul_den_eq_num (p.coeff i)
        rw [h1]; push_cast; ring
      change (((p.coeff i * (N : ℚ)).num : ℤ) : ℚ) = (N : ℚ) * p.coeff i
      rw [hrat, Rat.num_intCast, ← hrat, mul_comm]
    · simp only [hi, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hqZ_ne : qZ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hqZ_map
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    have hC : Polynomial.C (N : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hN0
    exact (mul_ne_zero hC hp_ne) hqZ_map.symm
  -- Divide out the maximal power of `13` dividing all coefficients of `qZ`!
  let m : ℕ := qZ.support.inf' (Polynomial.support_nonempty.mpr hqZ_ne)
    (fun i => padicValInt 13 (qZ.coeff i))
  have hm_dvd : ∀ i, ((13 : ℤ) ^ m) ∣ qZ.coeff i := by
    intro i
    by_cases hi : i ∈ qZ.support
    · have hle : m ≤ padicValInt 13 (qZ.coeff i) := Finset.inf'_le _ hi
      have hne : qZ.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
      exact dvd_trans (pow_dvd_pow 13 hle) (padicValInt_dvd (qZ.coeff i))
    · rw [Polynomial.notMem_support_iff.mp hi]; exact dvd_zero _
  let rZ : Polynomial ℤ := ∑ i ∈ qZ.support, Polynomial.C (qZ.coeff i / (13 : ℤ) ^ m) * Polynomial.X ^ i
  have hrZ_mul : Polynomial.C ((13 : ℤ) ^ m) * rZ = qZ := by
    ext i
    rw [Polynomial.coeff_C_mul]
    have hcoeff : rZ.coeff i = if i ∈ qZ.support then qZ.coeff i / (13 : ℤ) ^ m else 0 := by
      change Polynomial.lcoeff ℤ i rZ = _
      dsimp only [rZ]
      rw [map_sum]
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [hcoeff]
    by_cases hi : i ∈ qZ.support
    · simp only [hi, ↓reduceIte]; exact Int.mul_ediv_cancel' (hm_dvd i)
    · simp only [hi, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hi]
  have hrZ_prim : rZ.map (Int.castRingHom (ZMod 13)) ≠ 0 := by
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_mem_eq_inf' (Polynomial.support_nonempty.mpr hqZ_ne)
      (fun i => padicValInt 13 (qZ.coeff i))
    have hne : qZ.coeff i0 ≠ 0 := Polynomial.mem_support_iff.mp hi0
    have hnot_dvd : ¬ ((13 : ℤ) ∣ rZ.coeff i0) := by
      intro hd
      have h1 : (13 : ℤ) ^ (m + 1) ∣ qZ.coeff i0 := by
        rw [← hrZ_mul, Polynomial.coeff_C_mul, pow_succ]
        exact mul_dvd_mul_left _ hd
      have hle : m + 1 ≤ padicValInt 13 (qZ.coeff i0) := by
        have : Fact (Nat.Prime 13) := ⟨by decide⟩
        have hnat : 13 ^ (m + 1) ∣ (qZ.coeff i0).natAbs := Int.natCast_dvd.mp h1
        rw [padicValInt]
        have : Nat.Prime 13 := by decide
        have hfin : FiniteMultiplicity 13 (qZ.coeff i0).natAbs :=
          FiniteMultiplicity.of_prime_left (by decide) (Int.natAbs_ne_zero.mpr hne)
        exact (hfin.pow_dvd_iff_le_multiplicity).mp hnat
      have hm_eq : m = padicValInt 13 (qZ.coeff i0) := hmin
      omega
    intro h0
    have hc := congrArg (fun f => f.coeff i0) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hnot_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hc)
  have hrZ_eval : (rZ.map (Int.castRingHom (ZMod 13))).aeval a = 0 := by
    have hq_ev : (qZ.map (algebraMap ℤ Qbar)).eval (aO : Qbar) = 0 := by
      have hcomp : algebraMap ℤ Qbar = (algebraMap ℚ Qbar).comp (algebraMap ℤ ℚ) :=
        Subsingleton.elim _ _
      rw [hcomp, ← Polynomial.map_map, hqZ_map, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_mul]
      have hp_ev' : (p.map (algebraMap ℚ Qbar)).eval (aO : Qbar) = 0 := by
        rwa [← Polynomial.eval₂_eq_eval_map]
      rw [hp_ev', mul_zero]
    have hr_ev_K : (rZ.map (algebraMap ℤ Qbar)).eval (aO : Qbar) = 0 := by
      have h1 := congrArg (fun f => (f.map (algebraMap ℤ Qbar)).eval (aO : Qbar)) hrZ_mul
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        map_pow, map_ofNat, hq_ev] at h1
      have h13ne : (13 : Qbar) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      exact (mul_eq_zero.mp h1).resolve_left h13ne
    have hr_ev_O : (rZ.map (Int.castRingHom O13)).eval aO = 0 := by
      apply Subtype.ext
      change O13.subtype ((rZ.map (Int.castRingHom O13)).eval aO) = 0
      rw [← Polynomial.eval_map_apply, Polynomial.map_map]
      have hcomp : O13.subtype.comp (Int.castRingHom O13) = algebraMap ℤ Qbar := Subsingleton.elim _ _
      rw [hcomp]; exact hr_ev_K
    have hψ := congrArg ψ13 hr_ev_O
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, haO'] at hψ
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
    have hcomp : (algebraMap (ZMod 13) k13).comp (Int.castRingHom (ZMod 13)) =
        ψ13.comp (Int.castRingHom O13) := Subsingleton.elim _ _
    rwa [hcomp]
  exact ⟨rZ.map (Int.castRingHom (ZMod 13)), hrZ_prim, hrZ_eval⟩

/-- **Finite-Field Frobenius Conjugacy**: for any finite subfield `E ⊆ k13` and algebraic elements
`α, β ∈ k13` with the same minimal polynomial over `E`, some iterate of `frobenius k13 13` fixes
every element of `E` and maps `α ↦ β`. -/
private lemma exists_frob_pow_eq_of_minpoly_eq (E : Subfield k13) [Fintype E]
    {α β : k13} (hα : IsIntegral E α) (hmin : minpoly E α = minpoly E β) :
    ∃ m : ℕ, (∀ e ∈ E, (frobenius k13 13)^[m] e = e) ∧ (frobenius k13 13)^[m] α = β := by
  have : CharP E 13 := (RingHom.charP_iff_charP E.subtype 13).mpr inferInstance
  obtain ⟨⟨d, hd_pos⟩, _, hcardE⟩ := FiniteField.card E 13
  -- `q := Fintype.card E = 13 ^ d`.
  let q : ℕ := Fintype.card E
  have hq_eq : q = 13 ^ d := hcardE
  have hfrob_iter : ∀ (n : ℕ) (x : k13), (frobenius k13 13)^[n] x = x ^ (13 ^ n) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, ← pow_succ]
  -- Every `c ∈ k13` with `c ^ q = c` lies in `E` (root count of `X^q - X`).
  have hfixed_mem : ∀ c : k13, c ^ q = c → c ∈ E := by
    intro c hc
    let P : Polynomial k13 := Polynomial.X ^ q - Polynomial.X
    have hq_ge2 : 2 ≤ q := by
      rw [hq_eq]
      have : 13 ^ 1 ≤ 13 ^ d := Nat.pow_le_pow_right (by norm_num) hd_pos
      omega
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc1 := congrArg (fun f => f.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero] at hc1
      simp [show (1 : ℕ) ≠ q by omega] at hc1
    have hP_deg : P.natDegree ≤ q :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; omega))
    let Eset : Finset k13 := Finset.univ.image (fun e : E => (e : k13))
    have hE_sub : Eset ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      have hpow : e ^ q = e := FiniteField.pow_card e
      simpa using congrArg E.subtype hpow
    have hcard_le : P.roots.toFinset.card ≤ Eset.card := by
      calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q := hP_deg
        _ = Eset.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    have heq_set : Eset = P.roots.toFinset := Finset.eq_of_subset_of_card_le hE_sub hcard_le
    have hc_mem : c ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp [P, hc]
    rw [← heq_set] at hc_mem
    rcases Finset.mem_image.mp hc_mem with ⟨e, _, rfl⟩
    exact e.2
  -- Adjoin `α` to `E`: `F := E(α)` is finite of degree `k` over `E`, so `α ^ (q ^ k) = α`.
  let F := IntermediateField.adjoin E ({α} : Set k13)
  have : FiniteDimensional E F := IntermediateField.finiteDimensional_adjoin (by
    intro x hx; rcases Set.mem_singleton_iff.mp hx with rfl; exact hα)
  have : Finite F := Module.finite_of_finite E
  let : Fintype F := Fintype.ofFinite F
  let k : ℕ := Module.finrank E F
  have hk_pos : 0 < k := Module.finrank_pos
  have hcardF : Fintype.card F = q ^ k := by
    have h := Module.card_eq_pow_finrank (K := E) (V := F)
    simpa [q, k] using h
  have hα_pow : α ^ (q ^ k) = α := by
    let αF : F := ⟨α, IntermediateField.subset_adjoin E _ (Set.mem_singleton α)⟩
    have h1 : αF ^ (Fintype.card F) = αF := FiniteField.pow_card αF
    rw [hcardF] at h1
    exact congrArg Subtype.val h1
  -- Form `Q(T) = ∏_{r < k} (T - α ^ (q ^ r)) ∈ k13[T]`; it is fixed by `x ↦ x ^ q`, hence lies in `E[T]`!
  let Q : Polynomial k13 := ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (α ^ (q ^ r)))
  let frobE : k13 →+* k13 := iterateFrobenius (R := k13) 13 d
  have hfrobE_apply : ∀ x : k13, frobE x = x ^ q := fun x => by
    rw [hq_eq]; exact iterateFrobenius_def (R := k13) 13 d x
  have hQ_fix : Q.map frobE = Q := by
    dsimp only [Q]
    rw [Polynomial.map_prod]
    have hmap_fac : ∀ r : ℕ, (Polynomial.X - Polynomial.C (α ^ (q ^ r))).map frobE =
        Polynomial.X - Polynomial.C (α ^ (q ^ (r + 1))) := fun r => by
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hfrobE_apply,
        ← pow_mul, ← pow_succ]
    simp_rw [hmap_fac]
    have hsplit : ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (α ^ (q ^ (r + 1)))) =
        (∏ r ∈ Finset.range (k - 1), (Polynomial.X - Polynomial.C (α ^ (q ^ (r + 1))))) *
        (Polynomial.X - Polynomial.C (α ^ (q ^ k))) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.prod_range_succ]
      rw [show k - 1 + 1 = k by omega]
    rw [hsplit, hα_pow]
    conv_rhs => rw [show k = (k - 1) + 1 by omega, Finset.prod_range_succ']
    simp [mul_comm]
  have hQ_coeff : ∀ i : ℕ, Q.coeff i ∈ E := fun i =>
    hfixed_mem (Q.coeff i) (by
      have h1 := congrArg (fun f => f.coeff i) hQ_fix
      rw [Polynomial.coeff_map, hfrobE_apply] at h1; exact h1)
  let QE : Polynomial E := ∑ i ∈ Q.support, Polynomial.C (⟨Q.coeff i, hQ_coeff i⟩ : E) * Polynomial.X ^ i
  have hQE_map : QE.map E.subtype = Q := by
    ext i
    rw [Polynomial.coeff_map]
    change E.subtype (Polynomial.lcoeff E i QE) = Q.coeff i
    dsimp only [QE]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ Q.support
    · simp [hi]
    · simp [hi, Polynomial.notMem_support_iff.mp hi]
  have hQE_α : Polynomial.aeval α QE = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change (QE.map E.subtype).eval α = 0
    rw [hQE_map]
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hk_pos) (by simp)
  have hQE_β : Polynomial.aeval β QE = 0 := by
    obtain ⟨g, hg⟩ := minpoly.dvd E α hQE_α
    rw [hg, map_mul, hmin, minpoly.aeval E β, zero_mul]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hQE_β
  change (QE.map E.subtype).eval β = 0 at hQE_β
  rw [hQE_map] at hQE_β
  dsimp only [Q] at hQE_β
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hQE_β
  rcases hQE_β with ⟨r, _, hr⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
  refine ⟨d * r, ?_, ?_⟩
  · intro e he
    rw [hfrob_iter, pow_mul, ← hq_eq]
    have h1 : (⟨e, he⟩ : E) ^ (q ^ r) = (⟨e, he⟩ : E) := FiniteField.pow_card_pow r (⟨e, he⟩ : E)
    exact congrArg Subtype.val h1
  · rw [hfrob_iter, pow_mul, ← hq_eq, hr]

/-- Separating a single `R : QfPoint k13` NOT in the `Frob_13`-orbit of `Q : QfPoint k13` by a
homogeneous `ℤ`-form `f ∈ V d ℤ` (`d ≥ 1`) vanishing at `R` and nonzero at `Q`. -/
private lemma exists_sep_form_int (Q R : QfPoint k13)
    (hnot : ∀ m : ℕ, (mapPt (frobenius k13 13))^[m] Q ≠ R) :
    ∃ (d : ℕ) (f : V d ℤ),
      evalVZero (mapV d (Int.castRingHom k13) f) R ∧
      ¬ evalVZero (mapV d (Int.castRingHom k13) f) Q := by
  have : Algebra.IsAlgebraic (ZMod 13) k13 := isAlgebraic_ZMod13_k13
  have hfrob_iter : ∀ (n : ℕ) (x : k13), (frobenius k13 13)^[n] x = x ^ (13 ^ n) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, ← pow_succ]
  -- Helper: homogenize a univariate polynomial `p ∈ (ZMod 13)[T]` in `(X, Z)` (or `(Y, Z)`).
  have hhomogXZ : ∀ (p : Polynomial (ZMod 13)),
      ∃ f : V p.natDegree ℤ,
        ∀ (x y z : k13), qfPoly x y z = 0 →
          evalV p.natDegree (mapV p.natDegree (Int.castRingHom k13) f) x y z =
            ∑ i ∈ Finset.range (p.natDegree + 1),
              (algebraMap (ZMod 13) k13 (p.coeff i)) * x ^ i * z ^ (p.natDegree - i) := by
    intro p
    let d := p.natDegree
    let f : V d ℤ := ∑ i ∈ Finset.range (d + 1),
      ((p.coeff i).val : ℤ) • monToV d i 0 (d - i)
    refine ⟨f, fun x y z hQ => ?_⟩
    have hmap : mapV d (Int.castRingHom k13) f =
        ∑ i ∈ Finset.range (d + 1),
          (algebraMap (ZMod 13) k13 (p.coeff i)) • monToV d i 0 (d - i) := by
      dsimp only [f]
      rw [mapV_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mapV_smul, mapV_monToV]
      refine congrArg (· • monToV d i 0 (d - i)) ?_
      change (((p.coeff i).val : ℤ) : k13) = ZMod.castHom (dvd_refl 13) k13 (p.coeff i)
      have h1 := congrArg (ZMod.castHom (dvd_refl 13) k13) (ZMod.natCast_zmod_val (p.coeff i))
      simp only [map_natCast] at h1
      exact (Int.cast_natCast _).trans h1.symm
    rw [hmap, evalV_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [evalV_smul, evalV_monToV (by omega : i + 0 + (d - i) = d) x y z hQ]
    simp [d, mul_assoc]
  have hhomogYZ : ∀ (p : Polynomial (ZMod 13)),
      ∃ f : V p.natDegree ℤ,
        ∀ (x y z : k13), qfPoly x y z = 0 →
          evalV p.natDegree (mapV p.natDegree (Int.castRingHom k13) f) x y z =
            ∑ i ∈ Finset.range (p.natDegree + 1),
              (algebraMap (ZMod 13) k13 (p.coeff i)) * y ^ i * z ^ (p.natDegree - i) := by
    intro p
    let d := p.natDegree
    let f : V d ℤ := ∑ i ∈ Finset.range (d + 1),
      ((p.coeff i).val : ℤ) • monToV d 0 i (d - i)
    refine ⟨f, fun x y z hQ => ?_⟩
    have hmap : mapV d (Int.castRingHom k13) f =
        ∑ i ∈ Finset.range (d + 1),
          (algebraMap (ZMod 13) k13 (p.coeff i)) • monToV d 0 i (d - i) := by
      dsimp only [f]
      rw [mapV_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mapV_smul, mapV_monToV]
      refine congrArg (· • monToV d 0 i (d - i)) ?_
      change (((p.coeff i).val : ℤ) : k13) = ZMod.castHom (dvd_refl 13) k13 (p.coeff i)
      have h1 := congrArg (ZMod.castHom (dvd_refl 13) k13) (ZMod.natCast_zmod_val (p.coeff i))
      simp only [map_natCast] at h1
      exact (Int.cast_natCast _).trans h1.symm
    rw [hmap, evalV_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [evalV_smul, evalV_monToV (by omega : 0 + i + (d - i) = d) x y z hQ]
    simp [d, mul_assoc]
  induction Q using Quotient.inductionOn with
  | h tQ =>
    induction R using Quotient.inductionOn with
    | h tR =>
      by_cases hzR : tR.z = 0
      · by_cases hzQ : tQ.z = 0
        · -- Both at infinity: `tR, tQ ∈ {P0, P1, P2}` and `tQ ≠ tR`.
          have hxyR : tR.x ≠ 0 ∨ tR.y ≠ 0 := by
            rcases tR.hne with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hzR h
          have hxyQ : tQ.x ≠ 0 ∨ tQ.y ≠ 0 := by
            rcases tQ.hne with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hzQ h
          have hne0 : mkPt tQ.x tQ.y tQ.z tQ.hne tQ.hQ ≠ mkPt tR.x tR.y tR.z tR.hne tR.hQ := hnot 0
          rcases (qfPoly_z_eq_zero_iff hxyR).mp (hzR ▸ tR.hQ) with
              ⟨cR, hcR, hxR, hyR, _⟩ | ⟨cR, hcR, hxR, hyR, _⟩ | ⟨cR, hcR, hxR, hyR, _⟩
          · -- `R = P0 = (1, 0, 0)`: `Y` vanishes at `R` and not at `Q` (`P1` or `P2`).
            refine ⟨1, linFormV1 0 1 0, ?_, ?_⟩
            · change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 0 1 0)) tR.x tR.y tR.z = 0
              rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ tR.hQ]; simp [hyR]
            · change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 0 1 0)) tQ.x tQ.y tQ.z ≠ 0
              rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ tQ.hQ]
              simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
              rcases (qfPoly_z_eq_zero_iff hxyQ).mp (hzQ ▸ tQ.hQ) with
                  ⟨cQ, hcQ, hxQ, hyQ, _⟩ | ⟨cQ, hcQ, _, hyQ, _⟩ | ⟨cQ, hcQ, _, hyQ, _⟩
              · exfalso; apply hne0
                refine mkPt_eq_iff.mpr ⟨cQ * cR⁻¹, mul_ne_zero hcQ (inv_ne_zero hcR),
                  by rw [hxQ, hxR]; field_simp [hcR], by simp [hyQ, hyR], by simp [hzQ, hzR]⟩
              · rw [hyQ, mul_one]; exact hcQ
              · rw [hyQ, mul_one]; exact hcQ
          · -- `R = P1 = (0, 1, 0)`: `X` vanishes at `R` and not at `Q` (`P0` or `P2`).
            refine ⟨1, linFormV1 1 0 0, ?_, ?_⟩
            · change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 1 0 0)) tR.x tR.y tR.z = 0
              rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ tR.hQ]; simp [hxR]
            · change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 1 0 0)) tQ.x tQ.y tQ.z ≠ 0
              rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ tQ.hQ]
              simp only [map_zero, map_one, one_mul, zero_mul, add_zero]
              rcases (qfPoly_z_eq_zero_iff hxyQ).mp (hzQ ▸ tQ.hQ) with
                  ⟨cQ, hcQ, hxQ, _, _⟩ | ⟨cQ, hcQ, hxQ, hyQ, _⟩ | ⟨cQ, hcQ, hxQ, _, _⟩
              · rw [hxQ, mul_one]; exact hcQ
              · exfalso; apply hne0
                refine mkPt_eq_iff.mpr ⟨cQ * cR⁻¹, mul_ne_zero hcQ (inv_ne_zero hcR),
                  by simp [hxQ, hxR], by rw [hyQ, hyR]; field_simp [hcR], by simp [hzQ, hzR]⟩
              · rw [hxQ, mul_one]; exact hcQ
          · -- `R = P2 = (1, 1, 0)`: `X - Y` vanishes at `R` and not at `Q` (`P0` or `P1`).
            refine ⟨1, linFormV1 1 (-1) 0, ?_, ?_⟩
            · change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 1 (-1) 0)) tR.x tR.y tR.z = 0
              rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ tR.hQ]; simp [hxR, hyR]
            · change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 1 (-1) 0)) tQ.x tQ.y tQ.z ≠ 0
              rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ tQ.hQ]
              simp only [map_one, map_neg, map_zero, one_mul, neg_mul, zero_mul, add_zero]
              rcases (qfPoly_z_eq_zero_iff hxyQ).mp (hzQ ▸ tQ.hQ) with
                  ⟨cQ, hcQ, hxQ, hyQ, _⟩ | ⟨cQ, hcQ, hxQ, hyQ, _⟩ | ⟨cQ, hcQ, hxQ, hyQ, _⟩
              · rw [hxQ, hyQ, mul_one, mul_zero, neg_zero, add_zero]; exact hcQ
              · rw [hxQ, hyQ, mul_zero, mul_one, zero_add]; exact neg_ne_zero.mpr hcQ
              · exfalso; apply hne0
                refine mkPt_eq_iff.mpr ⟨cQ * cR⁻¹, mul_ne_zero hcQ (inv_ne_zero hcR),
                  by rw [hxQ, hxR]; field_simp [hcR], by rw [hyQ, hyR]; field_simp [hcR], by simp [hzQ, hzR]⟩
        · -- `tR.z = 0`, `tQ.z ≠ 0`: `Z` vanishes at `R` and not at `Q`.
          refine ⟨1, linFormV1 0 0 1, ?_, ?_⟩
          · change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 0 0 1)) tR.x tR.y tR.z = 0
            rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ tR.hQ]; simp [hzR]
          · change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 0 0 1)) tQ.x tQ.y tQ.z ≠ 0
            rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ tQ.hQ]; simp [hzQ]
      · -- `tR.z ≠ 0`: normalize `R = (aR, bR, 1)`.
        set aR : k13 := tR.z⁻¹ * tR.x
        set bR : k13 := tR.z⁻¹ * tR.y
        have hQR : qfPoly aR bR 1 = 0 := by
          have h1 : tR.z⁻¹ * tR.z = 1 := inv_mul_cancel₀ hzR
          rw [← h1, qfPoly_homog, tR.hQ, mul_zero]
        have hReq : mkPt tR.x tR.y tR.z tR.hne tR.hQ = mkAffPt aR bR hQR :=
          mkPt_eq_iff.mpr ⟨tR.z, hzR, (mul_inv_cancel_left₀ hzR _).symm,
            (mul_inv_cancel_left₀ hzR _).symm, by ring⟩
        by_cases hzQ : tQ.z = 0
        · -- `tQ.z = 0`, `tR.z ≠ 0`: homogenize `minpoly (ZMod 13) aR` (or `bR` if `tQ.x = 0`).
          have hxyQ : tQ.x ≠ 0 ∨ tQ.y ≠ 0 := by
            rcases tQ.hne with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hzQ h
          rcases hxyQ with hxQ | hyQ
          · let p := minpoly (ZMod 13) aR
            have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral aR)
            obtain ⟨f, hf⟩ := hhomogXZ p
            refine ⟨p.natDegree, f, ?_, ?_⟩
            · rw [show (⟦tR⟧ : QfPoint k13) = mkAffPt aR bR hQR from hReq]
              change evalV p.natDegree (mapV p.natDegree (Int.castRingHom k13) f) aR bR 1 = 0
              rw [hf _ _ _ hQR]
              have hsum : ∑ i ∈ Finset.range (p.natDegree + 1),
                  algebraMap (ZMod 13) k13 (p.coeff i) * aR ^ i * 1 ^ (p.natDegree - i) =
                  Polynomial.aeval aR p := by
                rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
                exact Finset.sum_congr rfl fun i _ => by simp
              rw [hsum]; exact minpoly.aeval (ZMod 13) aR
            · change evalV p.natDegree (mapV p.natDegree (Int.castRingHom k13) f) tQ.x tQ.y tQ.z ≠ 0
              rw [hf _ _ _ tQ.hQ, hzQ]
              rw [Finset.sum_eq_single p.natDegree]
              · rw [Nat.sub_self, pow_zero, mul_one, hp_monic.coeff_natDegree, map_one, one_mul]
                exact pow_ne_zero _ hxQ
              · intro i hi hne
                have hpos : 0 < p.natDegree - i := by
                  have := Finset.mem_range.mp hi; omega
                rw [zero_pow (Nat.ne_of_gt hpos), mul_zero]
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
          · let p := minpoly (ZMod 13) bR
            have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral bR)
            obtain ⟨f, hf⟩ := hhomogYZ p
            refine ⟨p.natDegree, f, ?_, ?_⟩
            · rw [show (⟦tR⟧ : QfPoint k13) = mkAffPt aR bR hQR from hReq]
              change evalV p.natDegree (mapV p.natDegree (Int.castRingHom k13) f) aR bR 1 = 0
              rw [hf _ _ _ hQR]
              have hsum : ∑ i ∈ Finset.range (p.natDegree + 1),
                  algebraMap (ZMod 13) k13 (p.coeff i) * bR ^ i * 1 ^ (p.natDegree - i) =
                  Polynomial.aeval bR p := by
                rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
                exact Finset.sum_congr rfl fun i _ => by simp
              rw [hsum]; exact minpoly.aeval (ZMod 13) bR
            · change evalV p.natDegree (mapV p.natDegree (Int.castRingHom k13) f) tQ.x tQ.y tQ.z ≠ 0
              rw [hf _ _ _ tQ.hQ, hzQ]
              rw [Finset.sum_eq_single p.natDegree]
              · rw [Nat.sub_self, pow_zero, mul_one, hp_monic.coeff_natDegree, map_one, one_mul]
                exact pow_ne_zero _ hyQ
              · intro i hi hne
                have hpos : 0 < p.natDegree - i := by
                  have := Finset.mem_range.mp hi; omega
                rw [zero_pow (Nat.ne_of_gt hpos), mul_zero]
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
        · -- Both affine: `Q = (aQ, bQ, 1)` and `R = (aR, bR, 1)`.
          set aQ : k13 := tQ.z⁻¹ * tQ.x
          set bQ : k13 := tQ.z⁻¹ * tQ.y
          have hQQ : qfPoly aQ bQ 1 = 0 := by
            have h1 : tQ.z⁻¹ * tQ.z = 1 := inv_mul_cancel₀ hzQ
            rw [← h1, qfPoly_homog, tQ.hQ, mul_zero]
          have hQeq : mkPt tQ.x tQ.y tQ.z tQ.hne tQ.hQ = mkAffPt aQ bQ hQQ :=
            mkPt_eq_iff.mpr ⟨tQ.z, hzQ, (mul_inv_cancel_left₀ hzQ _).symm,
              (mul_inv_cancel_left₀ hzQ _).symm, by ring⟩
          let pA := minpoly (ZMod 13) aR
          by_cases hminA : Polynomial.aeval aQ pA ≠ 0
          · -- `aQ` is NOT a root of `minpoly (ZMod 13) aR`!
            obtain ⟨f, hf⟩ := hhomogXZ pA
            refine ⟨pA.natDegree, f, ?_, ?_⟩
            · rw [show (⟦tR⟧ : QfPoint k13) = mkAffPt aR bR hQR from hReq]
              change evalV pA.natDegree (mapV pA.natDegree (Int.castRingHom k13) f) aR bR 1 = 0
              rw [hf _ _ _ hQR]
              have hsum : ∑ i ∈ Finset.range (pA.natDegree + 1),
                  algebraMap (ZMod 13) k13 (pA.coeff i) * aR ^ i * 1 ^ (pA.natDegree - i) =
                  Polynomial.aeval aR pA := by
                rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
                exact Finset.sum_congr rfl fun i _ => by simp
              rw [hsum]; exact minpoly.aeval (ZMod 13) aR
            · rw [show (⟦tQ⟧ : QfPoint k13) = mkAffPt aQ bQ hQQ from hQeq]
              change evalV pA.natDegree (mapV pA.natDegree (Int.castRingHom k13) f) aQ bQ 1 ≠ 0
              rw [hf _ _ _ hQQ]
              have hsum : ∑ i ∈ Finset.range (pA.natDegree + 1),
                  algebraMap (ZMod 13) k13 (pA.coeff i) * aQ ^ i * 1 ^ (pA.natDegree - i) =
                  Polynomial.aeval aQ pA := by
                rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
                exact Finset.sum_congr rfl fun i _ => by simp
              rw [hsum]; exact hminA
          · -- `aQ` IS a root of `minpoly (ZMod 13) aR`, so `minpoly (ZMod 13) aQ = minpoly (ZMod 13) aR`!
            push Not at hminA
            -- Prime subfield `E0 = ⊥ : Subfield k13` is isomorphic to `ZMod 13`!
            let E0 : Subfield k13 := ⊥
            have hcast_eq : ∀ c : ZMod 13, algebraMap (ZMod 13) k13 c = (c.val : k13) := fun c => by
              have h1 := congrArg (ZMod.castHom (dvd_refl 13) k13) (ZMod.natCast_zmod_val c)
              simp only [map_natCast] at h1
              exact h1.symm
            have hmemE0 : ∀ c : ZMod 13, algebraMap (ZMod 13) k13 c ∈ E0 := fun c => by
              rw [hcast_eq c]; exact natCast_mem E0 c.val
            let e0Hom : ZMod 13 →+* E0 :=
              { toFun := fun c => ⟨algebraMap (ZMod 13) k13 c, hmemE0 c⟩
                map_one' := Subtype.ext (map_one _)
                map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
                map_zero' := Subtype.ext (map_zero _)
                map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
            have hbot : E0 = (ZMod.castHom (dvd_refl 13) k13).fieldRange := by
              refine le_antisymm bot_le ?_
              rintro _ ⟨c, rfl⟩; exact hmemE0 c
            let e0 : ZMod 13 ≃+* E0 := RingEquiv.ofBijective e0Hom
              ⟨fun c1 c2 h => (ZMod.castHom (dvd_refl 13) k13).injective (congrArg Subtype.val h), by
                rintro ⟨x, hx⟩
                rw [hbot] at hx; rcases hx with ⟨c, rfl⟩; exact ⟨c, rfl⟩⟩
            have hE0_fin : Finite E0 := Finite.of_surjective e0 e0.surjective
            let : Fintype E0 := Fintype.ofFinite E0
            have hminA_eq : minpoly (ZMod 13) aQ = minpoly (ZMod 13) aR := by
              have hdvd : minpoly (ZMod 13) aQ ∣ pA := minpoly.dvd (ZMod 13) aQ hminA
              have hirr : Irreducible pA := minpoly.irreducible (Algebra.IsIntegral.isIntegral aR)
              have hassoc : Associated (minpoly (ZMod 13) aQ) pA :=
                ((hirr.dvd_iff.mp hdvd).resolve_left
                  (minpoly.irreducible (Algebra.IsIntegral.isIntegral aQ)).not_isUnit).symm
              exact Polynomial.eq_of_monic_of_associated
                (minpoly.monic (Algebra.IsIntegral.isIntegral aQ))
                (minpoly.monic (Algebra.IsIntegral.isIntegral aR)) hassoc
            have hminE0_eq : minpoly E0 aQ = minpoly E0 aR := by
              have hmap_min : ∀ α : k13, minpoly E0 α = (minpoly (ZMod 13) α).map e0Hom := fun α => by
                symm
                apply minpoly.eq_of_irreducible_of_monic
                · have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ZMod 13) α)
                  let eqv := Polynomial.mapEquiv e0
                  have heqv_eq : ∀ p : Polynomial (ZMod 13), eqv p = p.map e0Hom := fun _ => rfl
                  refine ⟨fun hu => hirr.not_isUnit (by
                    have h : IsUnit (eqv.symm (eqv (minpoly (ZMod 13) α))) := hu.map eqv.symm.toRingHom
                    rwa [eqv.symm_apply_apply] at h), fun a b hab => ?_⟩
                  have hab' : minpoly (ZMod 13) α = eqv.symm a * eqv.symm b := by
                    have h1 := congrArg eqv.symm hab
                    rw [← heqv_eq, eqv.symm_apply_apply, map_mul] at h1; exact h1
                  rcases hirr.isUnit_or_isUnit hab' with hu | hu
                  · left; have h : IsUnit (eqv (eqv.symm a)) := hu.map eqv.toRingHom; rwa [eqv.apply_symm_apply] at h
                  · right; have h : IsUnit (eqv (eqv.symm b)) := hu.map eqv.toRingHom; rwa [eqv.apply_symm_apply] at h
                · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
                  exact minpoly.aeval (ZMod 13) α
                · exact (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _
              rw [hmap_min aQ, hmap_min aR, hminA_eq]
            have haQ_int_E0 : IsIntegral E0 aQ := by
              rcases Algebra.IsIntegral.isIntegral (R := ZMod 13) aQ with ⟨p, hpm, hpe⟩
              exact ⟨p.map e0Hom, hpm.map _, by rw [Polynomial.eval₂_map]; exact hpe⟩
            obtain ⟨m0, _, hm0_a⟩ := exists_frob_pow_eq_of_minpoly_eq E0 haQ_int_E0 hminE0_eq
            set bQ' : k13 := (frobenius k13 13)^[m0] bQ
            -- Now work over `E1 := (ZMod 13)(aR) ⊆ k13`!
            let L1 := IntermediateField.adjoin (ZMod 13) ({aR} : Set k13)
            have : FiniteDimensional (ZMod 13) L1 :=
              IntermediateField.finiteDimensional_adjoin (by
                intro x hx; rcases Set.mem_singleton_iff.mp hx with rfl; exact Algebra.IsIntegral.isIntegral aR)
            have : Finite L1 := Module.finite_of_finite (ZMod 13)
            let E1 : Subfield k13 := L1.toSubfield
            let : Fintype E1 := Fintype.ofFinite L1
            let e1Hom : ZMod 13 →+* E1 := (Subfield.inclusion (bot_le : E0 ≤ E1)).comp e0Hom
            have hbQ'_int : IsIntegral E1 bQ' := by
              rcases Algebra.IsIntegral.isIntegral (R := ZMod 13) bQ' with ⟨p, hpm, hpe⟩
              exact ⟨p.map e1Hom, hpm.map _, by rw [Polynomial.eval₂_map]; exact hpe⟩
            have hbR_int : IsIntegral E1 bR := by
              rcases Algebra.IsIntegral.isIntegral (R := ZMod 13) bR with ⟨p, hpm, hpe⟩
              exact ⟨p.map e1Hom, hpm.map _, by rw [Polynomial.eval₂_map]; exact hpe⟩
            let qB : Polynomial E1 := minpoly E1 bR
            have hqB_ne_bQ' : Polynomial.aeval bQ' qB ≠ 0 := by
              intro h0
              have hdvd : minpoly E1 bQ' ∣ qB := minpoly.dvd E1 bQ' h0
              have hassoc : Associated (minpoly E1 bQ') qB :=
                (((minpoly.irreducible hbR_int).dvd_iff.mp hdvd).resolve_left
                  (minpoly.irreducible hbQ'_int).not_isUnit).symm
              have hminB_eq : minpoly E1 bQ' = minpoly E1 bR :=
                Polynomial.eq_of_monic_of_associated (minpoly.monic hbQ'_int) (minpoly.monic hbR_int) hassoc
              obtain ⟨m1, hm1_fix, hm1_b⟩ := exists_frob_pow_eq_of_minpoly_eq E1 hbQ'_int hminB_eq
              have haR_mem : aR ∈ E1 := IntermediateField.subset_adjoin (ZMod 13) _ (Set.mem_singleton aR)
              have hfrob_pt : ∀ (n : ℕ), (mapPt (frobenius k13 13))^[n] (mkAffPt aQ bQ hQQ) =
                  mkPt ((frobenius k13 13)^[n] aQ) ((frobenius k13 13)^[n] bQ) 1
                    (Or.inr (Or.inr one_ne_zero))
                    (by
                        have hfhom : ∀ x : k13, (frobenius k13 13)^[n] x = iterateFrobenius (R := k13) 13 n x :=
                          fun x => by rw [hfrob_iter, iterateFrobenius_def (R := k13) 13 n]
                        simp_rw [hfhom]
                        have h1 := congrArg (iterateFrobenius (R := k13) 13 n) hQQ
                        simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using h1) := by
                intro n; induction n with
                | zero => rfl
                | succ n ih =>
                  rw [Function.iterate_succ_apply', ih]
                  apply mkPt_eq_iff.mpr
                  refine ⟨1, one_ne_zero, by simp [Function.iterate_succ_apply'],
                    by simp [Function.iterate_succ_apply'], by simp⟩
              apply hnot (m1 + m0)
              rw [show (⟦tQ⟧ : QfPoint k13) = mkAffPt aQ bQ hQQ from hQeq,
                show (⟦tR⟧ : QfPoint k13) = mkAffPt aR bR hQR from hReq, hfrob_pt]
              apply mkPt_eq_iff.mpr
              refine ⟨1, one_ne_zero, ?_, ?_, by simp⟩
              · rw [one_mul, Function.iterate_add_apply, hm0_a, hm1_fix aR haR_mem]
              · rw [one_mul, Function.iterate_add_apply]; exact hm1_b
            -- Express every coeff of `qB ∈ E1[Y]` as a polynomial in `aR` over `ZMod 13`!
            have hE1_poly : ∀ e : E1, ∃ g : Polynomial (ZMod 13), Polynomial.aeval aR g = (e : k13) := by
              intro e
              have he_mem : (e : k13) ∈ Algebra.adjoin (ZMod 13) ({aR} : Set k13) := by
                have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
                  (Algebra.IsAlgebraic.isAlgebraic (R := ZMod 13) aR)
                have h2 : (e : k13) ∈ L1.toSubalgebra := e.2
                rwa [h1] at h2
              rw [Algebra.adjoin_singleton_eq_range_aeval] at he_mem
              exact he_mem
            choose coeffPoly hcoeffPoly using fun j : ℕ => hE1_poly (qB.coeff j)
            let degY : ℕ := qB.natDegree
            let degX : ℕ := (Finset.range (degY + 1)).sup (fun j => (coeffPoly j).natDegree)
            let D : ℕ := degX + degY
            let f : V D ℤ := ∑ j ∈ Finset.range (degY + 1),
              ∑ i ∈ Finset.range (degX + 1),
                (((coeffPoly j).coeff i).val : ℤ) • monToV D i j (D - i - j)
            have hf_eval : ∀ (a b : k13) (hQab : qfPoly a b 1 = 0),
                evalV D (mapV D (Int.castRingHom k13) f) a b 1 =
                  ∑ j ∈ Finset.range (degY + 1), Polynomial.aeval a (coeffPoly j) * b ^ j := by
              intro a b hQab
              have hmap : mapV D (Int.castRingHom k13) f =
                  ∑ j ∈ Finset.range (degY + 1),
                    ∑ i ∈ Finset.range (degX + 1),
                      (algebraMap (ZMod 13) k13 ((coeffPoly j).coeff i)) • monToV D i j (D - i - j) := by
                dsimp only [f]
                rw [mapV_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [mapV_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [mapV_smul, mapV_monToV]
                refine congrArg (· • monToV D i j (D - i - j)) ?_
                change ((((coeffPoly j).coeff i).val : ℤ) : k13) =
                  ZMod.castHom (dvd_refl 13) k13 ((coeffPoly j).coeff i)
                have h1 := congrArg (ZMod.castHom (dvd_refl 13) k13)
                  (ZMod.natCast_zmod_val ((coeffPoly j).coeff i))
                simp only [map_natCast] at h1
                exact (Int.cast_natCast _).trans h1.symm
              rw [hmap, evalV_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_le : j ≤ degY := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [evalV_sum]
              have hinner : ∑ i ∈ Finset.range (degX + 1),
                  evalV D ((algebraMap (ZMod 13) k13 ((coeffPoly j).coeff i)) • monToV D i j (D - i - j)) a b 1 =
                  (∑ i ∈ Finset.range (degX + 1),
                    algebraMap (ZMod 13) k13 ((coeffPoly j).coeff i) * a ^ i) * b ^ j := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hi_le : i ≤ degX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [evalV_smul, evalV_monToV (by dsimp only [D]; omega : i + j + (D - i - j) = D) a b 1 hQab]
                simp [mul_assoc]
              rw [hinner]
              congr 1
              have hle_deg : (coeffPoly j).natDegree ≤ degX := Finset.le_sup (f := fun j => (coeffPoly j).natDegree) hj
              rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap (ZMod 13) k13) (Nat.lt_succ_of_le hle_deg)]
            refine ⟨D, f, ?_, ?_⟩
            · rw [show (⟦tR⟧ : QfPoint k13) = mkAffPt aR bR hQR from hReq]
              change evalV D (mapV D (Int.castRingHom k13) f) aR bR 1 = 0
              rw [hf_eval aR bR hQR]
              have h1 : ∑ j ∈ Finset.range (degY + 1), Polynomial.aeval aR (coeffPoly j) * bR ^ j =
                  Polynomial.aeval bR qB := by
                rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
                exact Finset.sum_congr rfl fun j _ => by rw [hcoeffPoly j]; rfl
              rw [h1]; exact minpoly.aeval E1 bR
            · rw [show (⟦tQ⟧ : QfPoint k13) = mkAffPt aQ bQ hQQ from hQeq]
              change evalV D (mapV D (Int.castRingHom k13) f) aQ bQ 1 ≠ 0
              rw [hf_eval aQ bQ hQQ]
              intro h0
              have hpow := congrArg (iterateFrobenius (R := k13) 13 m0) h0
              rw [map_zero] at hpow
              have heq_it : ∀ x : k13, (frobenius k13 13)^[m0] x = iterateFrobenius (R := k13) 13 m0 x :=
                fun x => by rw [hfrob_iter, iterateFrobenius_def (R := k13) 13 m0]
              have hfrob_sum : iterateFrobenius (R := k13) 13 m0
                  (∑ j ∈ Finset.range (degY + 1), Polynomial.aeval aQ (coeffPoly j) * bQ ^ j) =
                  ∑ j ∈ Finset.range (degY + 1), Polynomial.aeval aR (coeffPoly j) * bQ' ^ j := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [map_mul, map_pow]
                congr 1
                · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
                  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [map_mul, map_pow, ← heq_it aQ, hm0_a]
                  congr 1
                  have hz : ((coeffPoly j).coeff i) ^ (13 ^ m0) = (coeffPoly j).coeff i :=
                    ZMod.pow_card_pow ((coeffPoly j).coeff i)
                  change (algebraMap (ZMod 13) k13 ((coeffPoly j).coeff i)) ^ (13 ^ m0) = _
                  rw [← map_pow, hz]
                · congr 1; exact (heq_it bQ).symm
              rw [hfrob_sum] at hpow
              have h1 : ∑ j ∈ Finset.range (degY + 1), Polynomial.aeval aR (coeffPoly j) * bQ' ^ j =
                  Polynomial.aeval bQ' qB := by
                rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
                exact Finset.sum_congr rfl fun j _ => by rw [hcoeffPoly j]; rfl
              rw [h1] at hpow
              exact hqB_ne_bQ' hpow

theorem evalVZero_int_frob13 {d : ℕ} (g : V d ℤ) (P0 : QfPoint k13) (m : ℕ) :
    evalVZero (mapV d (Int.castRingHom k13) g) ((mapPt (frobenius k13 13))^[m] P0) ↔
    evalVZero (mapV d (Int.castRingHom k13) g) P0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    set P1 := (mapPt (frobenius k13 13))^[m] P0
    induction P1 using Quotient.inductionOn with
    | h t =>
      change evalV d (mapV d (Int.castRingHom k13) g) (frobenius k13 13 t.x)
          (frobenius k13 13 t.y) (frobenius k13 13 t.z) = 0 ↔
        evalV d (mapV d (Int.castRingHom k13) g) t.x t.y t.z = 0
      have h1 : evalV d (mapV d (Int.castRingHom k13) g) (frobenius k13 13 t.x)
            (frobenius k13 13 t.y) (frobenius k13 13 t.z) =
          frobenius k13 13 (evalV d (mapV d (Int.castRingHom k13) g) t.x t.y t.z) := by
        simp only [evalV, mapV, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun mon _ => ?_
        congr 3
        have hz : ((g mon : ZMod 13) ^ 13 : ZMod 13) = (g mon : ZMod 13) := ZMod.pow_card _
        have h2 := congrArg (ZMod.castHom (dvd_refl 13) k13) hz
        simp only [map_pow, map_intCast] at h2
        rw [frobenius_def]; exact h2.symm
      rw [h1, frobenius_def, pow_eq_zero_iff (by decide : 13 ≠ 0)]

/-- **Uniform-Degree `Frob_13`-Orbit Separators in `V d2 ℤ`**:
Given any finite `Frob_13`-invariant set `S : Finset (QfPoint k13)`, there exist orbit
representatives `reps ⊆ S`, a single degree `d2 : ℕ`, and integer forms `P : QfPoint k13 → V d2 ℤ`
such that every `Q ∈ S` lies in a unique orbit `R ∈ reps`, and `P R mod 13` is nonzero on the orbit
of `R` and vanishes on `S \ orb(R)`. -/
theorem exists_orbit_separator_int (S : Finset (QfPoint k13))
    (hS_frob : ∀ Q ∈ S, mapPt (frobenius k13 13) Q ∈ S) :
    ∃ (reps : Finset (QfPoint k13)) (d2 : ℕ) (P : QfPoint k13 → V d2 ℤ),
      reps ⊆ S ∧
      (∀ Q ∈ S, ∃! R ∈ reps, ∃ m : ℕ, (mapPt (frobenius k13 13))^[m] R = Q) ∧
      (∀ R ∈ reps, ∀ Q ∈ S,
        ((∃ m : ℕ, (mapPt (frobenius k13 13))^[m] R = Q) →
          ¬ evalVZero (mapV d2 (Int.castRingHom k13) (P R)) Q) ∧
        ((∀ m : ℕ, (mapPt (frobenius k13 13))^[m] R ≠ Q) →
          evalVZero (mapV d2 (Int.castRingHom k13) (P R)) Q)) := by
  let f : QfPoint k13 → QfPoint k13 := mapPt (frobenius k13 13)
  have hf_inj : Function.Injective f := by
    intro Q1 Q2 h
    induction Q1 using Quotient.inductionOn with
    | h t1 =>
      induction Q2 using Quotient.inductionOn with
      | h t2 =>
        rcases mkPt_eq_iff.mp h with ⟨u, hu, hx, hy, hz⟩
        have h1 : t1.x ^ 13 * t2.y ^ 13 = t1.y ^ 13 * t2.x ^ 13 := by
          have hx' : t1.x ^ 13 = u * t2.x ^ 13 := hx
          have hy' : t1.y ^ 13 = u * t2.y ^ 13 := hy
          rw [hx', hy']; ring
        have h2 : t1.x ^ 13 * t2.z ^ 13 = t1.z ^ 13 * t2.x ^ 13 := by
          have hx' : t1.x ^ 13 = u * t2.x ^ 13 := hx
          have hz' : t1.z ^ 13 = u * t2.z ^ 13 := hz
          rw [hx', hz']; ring
        have h3 : t1.y ^ 13 * t2.z ^ 13 = t1.z ^ 13 * t2.y ^ 13 := by
          have hy' : t1.y ^ 13 = u * t2.y ^ 13 := hy
          have hz' : t1.z ^ 13 = u * t2.z ^ 13 := hz
          rw [hy', hz']; ring
        have hfr : ∀ a b : k13, a ^ 13 = b ^ 13 → a = b := fun a b hab =>
          (frobenius k13 13).injective hab
        have hxy : t1.x * t2.y = t1.y * t2.x := hfr _ _ (by simpa [mul_pow] using h1)
        have hxz : t1.x * t2.z = t1.z * t2.x := hfr _ _ (by simpa [mul_pow] using h2)
        have hyz : t1.y * t2.z = t1.z * t2.y := hfr _ _ (by simpa [mul_pow] using h3)
        apply mkPt_eq_iff.mpr
        rcases t2.hne with h2x | h2y | h2z
        · have h1x : t1.x ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hxy hxz
            have h1y : t1.y = 0 := (mul_eq_zero.mp hxy.symm).resolve_right h2x
            have h1z : t1.z = 0 := (mul_eq_zero.mp hxz.symm).resolve_right h2x
            rcases t1.hne with h | h | h <;> contradiction
          exact ⟨t1.x * t2.x⁻¹, mul_ne_zero h1x (inv_ne_zero h2x), by field_simp [h2x],
            by field_simp [h2x]; linear_combination -hxy, by field_simp [h2x]; linear_combination -hxz⟩
        · have h1y : t1.y ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hxy hyz
            have h1x : t1.x = 0 := (mul_eq_zero.mp hxy).resolve_right h2y
            have h1z : t1.z = 0 := (mul_eq_zero.mp hyz.symm).resolve_right h2y
            rcases t1.hne with h | h | h <;> contradiction
          exact ⟨t1.y * t2.y⁻¹, mul_ne_zero h1y (inv_ne_zero h2y),
            by field_simp [h2y]; linear_combination hxy, by field_simp [h2y],
            by field_simp [h2y]; linear_combination -hyz⟩
        · have h1z : t1.z ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hxz hyz
            have h1x : t1.x = 0 := (mul_eq_zero.mp hxz).resolve_right h2z
            have h1y : t1.y = 0 := (mul_eq_zero.mp hyz).resolve_right h2z
            rcases t1.hne with h | h | h <;> contradiction
          exact ⟨t1.z * t2.z⁻¹, mul_ne_zero h1z (inv_ne_zero h2z),
            by field_simp [h2z]; linear_combination hxz, by field_simp [h2z]; linear_combination hyz,
            by field_simp [h2z]⟩
  -- Every `Q ∈ S` is periodic under `f` (pigeonhole on `S`).
  have hper : ∀ Q ∈ S, ∃ k : ℕ, 0 < k ∧ f^[k] Q = Q := by
    intro Q hQ
    have hmem : ∀ n : ℕ, f^[n] Q ∈ S := by
      intro n; induction n with
      | zero => exact hQ
      | succ n ih => rw [Function.iterate_succ_apply']; exact hS_frob _ ih
    have hnot_inj : ¬ Set.InjOn (fun n : ℕ => f^[n] Q) (Finset.range (S.card + 1) : Set ℕ) := by
      intro hinj
      have hcard := Finset.card_image_of_injOn hinj
      have hsub : (Finset.range (S.card + 1)).image (fun n => f^[n] Q) ⊆ S := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩; exact hmem n
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_range] at hle; omega
    simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall, exists_prop] at hnot_inj
    rcases hnot_inj with ⟨a, _, b, _, hab, hne⟩
    have hcancel : ∀ {i j : ℕ}, i < j → f^[i] Q = f^[j] Q → ∃ k, 0 < k ∧ f^[k] Q = Q := by
      intro i j hij heq
      refine ⟨j - i, by omega, ?_⟩
      have h1 : f^[i] (f^[j - i] Q) = f^[i] Q := by
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
      exact hf_inj.iterate i h1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcancel hlt hab
    · exact hcancel hgt hab.symm
  -- Equivalence relation `sameOrb Q R :↔ ∃ m, f^[m] Q = R` on `S`.
  have hsymm : ∀ Q ∈ S, ∀ R, (∃ m : ℕ, f^[m] Q = R) → ∃ n : ℕ, f^[n] R = Q := by
    intro Q hQ R ⟨m, hm⟩
    obtain ⟨k, hk_pos, hk⟩ := hper Q hQ
    have hmul : ∀ t : ℕ, f^[t * k] Q = Q := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hk]
    let t := m + 1
    refine ⟨t * k - m, ?_⟩
    rw [← hm, ← Function.iterate_add_apply]
    have hle : m ≤ t * k := by
      have : 1 ≤ k := hk_pos
      calc m ≤ m + 1 := Nat.le_succ m
        _ = t * 1 := by simp [t]
        _ ≤ t * k := Nat.mul_le_mul_left t this
    rw [Nat.sub_add_cancel hle]; exact hmul t
  let orb (Q : QfPoint k13) : Finset (QfPoint k13) :=
    S.filter fun R => ∃ m : ℕ, f^[m] Q = R
  have horb_eq : ∀ Q ∈ S, ∀ R ∈ S, (∃ m : ℕ, f^[m] Q = R) → orb Q = orb R := by
    intro Q hQ R hR ⟨m, hm⟩
    ext X; simp only [orb, Finset.mem_filter]
    constructor
    · rintro ⟨hXS, ⟨n, hn⟩⟩
      refine ⟨hXS, ?_⟩
      obtain ⟨r, hr⟩ := hsymm Q hQ R ⟨m, hm⟩
      exact ⟨n + r, by rw [Function.iterate_add_apply, hr, hn]⟩
    · rintro ⟨hXS, ⟨n, hn⟩⟩
      exact ⟨hXS, ⟨n + m, by rw [Function.iterate_add_apply, hm, hn]⟩⟩
  let orbs : Finset (Finset (QfPoint k13)) := S.image orb
  have horb_ne : ∀ O ∈ orbs, O.Nonempty := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨Q, hQS, rfl⟩
    exact ⟨Q, Finset.mem_filter.mpr ⟨hQS, ⟨0, rfl⟩⟩⟩
  let pickRep : Finset (QfPoint k13) → QfPoint k13 := fun O =>
    if h : O.Nonempty then Classical.choose h else S13_pt
  let reps : Finset (QfPoint k13) := orbs.image pickRep
  have hrep_mem : ∀ O ∈ orbs, pickRep O ∈ O := fun O hO => by
    dsimp only [pickRep]; simp only [horb_ne O hO, ↓reduceDIte]; exact Classical.choose_spec (horb_ne O hO)
  have hreps_sub : reps ⊆ S := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨O, hO, rfl⟩
    have h1 := hrep_mem O hO
    rcases Finset.mem_image.mp hO with ⟨Q, _, rfl⟩
    exact (Finset.mem_filter.mp h1).1
  have huniq : ∀ Q ∈ S, ∃! R ∈ reps, ∃ m : ℕ, f^[m] R = Q := by
    intro Q hQ
    let R0 := pickRep (orb Q)
    have hO_mem : orb Q ∈ orbs := Finset.mem_image.mpr ⟨Q, hQ, rfl⟩
    have hR0_orb : R0 ∈ orb Q := hrep_mem _ hO_mem
    have hR0_reps : R0 ∈ reps := Finset.mem_image.mpr ⟨orb Q, hO_mem, rfl⟩
    have hR0_Q : ∃ m : ℕ, f^[m] R0 = Q := hsymm Q hQ R0 (Finset.mem_filter.mp hR0_orb).2
    refine ⟨R0, ⟨hR0_reps, hR0_Q⟩, ?_⟩
    rintro R ⟨hR_reps, hR_Q⟩
    rcases Finset.mem_image.mp hR_reps with ⟨O, hO, rfl⟩
    have hRO : pickRep O ∈ O := hrep_mem O hO
    rcases Finset.mem_image.mp hO with ⟨Q1, hQ1S, rfl⟩
    have hQ1_R : ∃ m, f^[m] Q1 = pickRep (orb Q1) := (Finset.mem_filter.mp hRO).2
    have hQ1_Q : ∃ m, f^[m] Q1 = Q := by
      rcases hQ1_R with ⟨m1, hm1⟩; rcases hR_Q with ⟨m2, hm2⟩
      exact ⟨m2 + m1, by rw [Function.iterate_add_apply, hm1, hm2]⟩
    have heqO : orb Q1 = orb Q := horb_eq Q1 hQ1S Q hQ hQ1_Q
    rw [heqO]
  -- Helper: integer-form vanishing is `Frob_13`-invariant!
  have hev_frob : ∀ {d : ℕ} (g : V d ℤ) (P0 : QfPoint k13) (m : ℕ),
      evalVZero (mapV d (Int.castRingHom k13) g) (f^[m] P0) ↔
      evalVZero (mapV d (Int.castRingHom k13) g) P0 := fun g P0 m => evalVZero_int_frob13 g P0 m
  -- For each `R ∈ reps`, build a separator `g_R ∈ V d_R ℤ` by multiplying pairwise separators!
  have hsep_one : ∀ R : QfPoint k13, ∃ (dR : ℕ) (gR : V dR ℤ),
      ¬ evalVZero (mapV dR (Int.castRingHom k13) gR) R ∧
      ∀ Q ∈ S, (∀ m : ℕ, f^[m] R ≠ Q) → evalVZero (mapV dR (Int.castRingHom k13) gR) Q := by
    intro R
    let T : Finset (QfPoint k13) := S.filter fun Q => ∀ m : ℕ, f^[m] R ≠ Q
    suffices ∀ (U : Finset (QfPoint k13)), (∀ Q ∈ U, ∀ m : ℕ, f^[m] R ≠ Q) →
        ∃ (dU : ℕ) (gU : V dU ℤ),
          ¬ evalVZero (mapV dU (Int.castRingHom k13) gU) R ∧
          ∀ Q ∈ U, evalVZero (mapV dU (Int.castRingHom k13) gU) Q by
      obtain ⟨dR, gR, hRne, hT⟩ := this T fun Q hQ => (Finset.mem_filter.mp hQ).2
      exact ⟨dR, gR, hRne, fun Q hQS hnot => hT Q (Finset.mem_filter.mpr ⟨hQS, hnot⟩)⟩
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, monToV 0 0 0 0, ?_, by simp⟩
      induction R using Quotient.inductionOn with
      | h t =>
        change evalV 0 (mapV 0 (Int.castRingHom k13) (monToV 0 0 0 0)) t.x t.y t.z ≠ 0
        rw [mapV_monToV, evalV_monToV (by decide : 0 + 0 + 0 = 0) t.x t.y t.z t.hQ]; simp
    | @insert Q0 U' hQ0U' ih =>
      intro hall
      obtain ⟨d1, g1, h1R, h1U'⟩ := ih fun Q hQ => hall Q (Finset.mem_insert_of_mem hQ)
      obtain ⟨d2, g2, h2Q0, h2R⟩ := exists_sep_form_int R Q0 (hall Q0 (Finset.mem_insert_self _ _))
      refine ⟨d1 + d2, mulV d1 d2 g1 g2, ?_, ?_⟩
      · intro h0
        induction R using Quotient.inductionOn with
        | h t =>
          have h0' : evalV (d1 + d2) (mapV (d1 + d2) (Int.castRingHom k13) (mulV d1 d2 g1 g2)) t.x t.y t.z = 0 := h0
          rw [mapV_mulV, evalV_mulV d1 d2 _ _ t.x t.y t.z t.hQ] at h0'
          rcases mul_eq_zero.mp h0' with h | h
          · exact h1R h
          · exact h2R h
      · intro Q hQ
        induction Q using Quotient.inductionOn with
        | h t =>
          change evalV (d1 + d2) (mapV (d1 + d2) (Int.castRingHom k13) (mulV d1 d2 g1 g2)) t.x t.y t.z = 0
          rw [mapV_mulV, evalV_mulV d1 d2 _ _ t.x t.y t.z t.hQ]
          rcases Finset.mem_insert.mp hQ with rfl | hQU'
          · have : evalV d2 (mapV d2 (Int.castRingHom k13) g2) t.x t.y t.z = 0 := h2Q0
            rw [this, mul_zero]
          · have : evalV d1 (mapV d1 (Int.castRingHom k13) g1) t.x t.y t.z = 0 := h1U' _ hQU'
            rw [this, zero_mul]
  choose dR gR hgR_ne hgR_zero using hsep_one
  let d2 : ℕ := reps.sup dR
  -- Pad each `gR R` from degree `dR R` to `d2` by a coordinate power `X^k`, `Y^k`, or `Z^k` nonzero at `R`!
  have hpad : ∀ R ∈ reps, ∃ PR : V d2 ℤ,
      ¬ evalVZero (mapV d2 (Int.castRingHom k13) PR) R ∧
      ∀ Q ∈ S, (∀ m : ℕ, f^[m] R ≠ Q) → evalVZero (mapV d2 (Int.castRingHom k13) PR) Q := by
    intro R hR
    have hle : dR R ≤ d2 := Finset.le_sup (f := dR) hR
    have hcoord : ∃ L : V 1 ℤ, ¬ evalVZero (mapV 1 (Int.castRingHom k13) L) R := by
      induction R using Quotient.inductionOn with
      | h t =>
        rcases t.hne with hx | hy | hz
        · exact ⟨linFormV1 1 0 0, by
            change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 1 0 0)) t.x t.y t.z ≠ 0
            rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ t.hQ]; simpa using hx⟩
        · exact ⟨linFormV1 0 1 0, by
            change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 0 1 0)) t.x t.y t.z ≠ 0
            rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ t.hQ]; simpa using hy⟩
        · exact ⟨linFormV1 0 0 1, by
            change evalV 1 (mapV 1 (Int.castRingHom k13) (linFormV1 0 0 1)) t.x t.y t.z ≠ 0
            rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ t.hQ]; simpa using hz⟩
    obtain ⟨L, hL⟩ := hcoord
    let k := d2 - dR R
    have hk : dR R + k = d2 := Nat.add_sub_of_le hle
    have hcast_ev : ∀ {n1 n2 : ℕ} (h : n1 = n2) (g : V n1 ℤ) (P0 : QfPoint k13),
        evalVZero (mapV n2 (Int.castRingHom k13) (h ▸ g)) P0 ↔
        evalVZero (mapV n1 (Int.castRingHom k13) g) P0 := by
      rintro n1 _ rfl g P0; rfl
    let PR : V d2 ℤ := hk ▸ mulV (dR R) k (gR R) (powV k L)
    refine ⟨PR, ?_, ?_⟩
    · intro h0
      rw [show PR = hk ▸ mulV (dR R) k (gR R) (powV k L) from rfl, hcast_ev hk] at h0
      obtain ⟨t, ht⟩ := Quotient.exists_rep R
      have h0' : evalVZero (mapV (dR R + k) (Int.castRingHom k13) (mulV (dR R) k (gR R) (powV k L))) ⟦t⟧ := by
        simpa [ht] using h0
      have h1 : evalV (dR R + k) (mapV (dR R + k) (Int.castRingHom k13) (mulV (dR R) k (gR R) (powV k L))) t.x t.y t.z = 0 := h0'
      rw [mapV_mulV, mapV_powV, evalV_mulV (dR R) k _ _ t.x t.y t.z t.hQ, evalV_powV k _ t.hQ] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · have h' : evalVZero (mapV (dR R) (Int.castRingHom k13) (gR R)) ⟦t⟧ := h
        rw [ht] at h'; exact hgR_ne R h'
      · have hL0 : evalVZero (mapV 1 (Int.castRingHom k13) L) ⟦t⟧ := by
          change evalV 1 (mapV 1 (Int.castRingHom k13) L) t.x t.y t.z = 0
          by_contra hne; exact pow_ne_zero k hne h
        rw [ht] at hL0; exact hL hL0
    · intro Q hQS hnot
      rw [show PR = hk ▸ mulV (dR R) k (gR R) (powV k L) from rfl, hcast_ev hk]
      obtain ⟨t, ht⟩ := Quotient.exists_rep Q
      rw [← ht]
      change evalV (dR R + k) (mapV (dR R + k) (Int.castRingHom k13) (mulV (dR R) k (gR R) (powV k L))) t.x t.y t.z = 0
      rw [mapV_mulV, evalV_mulV (dR R) k _ _ t.x t.y t.z t.hQ]
      have h1 : evalV (dR R) (mapV (dR R) (Int.castRingHom k13) (gR R)) t.x t.y t.z = 0 := by
        have h2 := hgR_zero R Q hQS hnot; rwa [← ht] at h2
      rw [h1, zero_mul]
  let P : QfPoint k13 → V d2 ℤ := fun R =>
    if h : R ∈ reps then Classical.choose (hpad R h) else 0
  refine ⟨reps, d2, P, hreps_sub, huniq, fun R hR Q hQS => ?_⟩
  have hP_spec : ¬ evalVZero (mapV d2 (Int.castRingHom k13) (P R)) R ∧
      ∀ Q' ∈ S, (∀ m : ℕ, f^[m] R ≠ Q') → evalVZero (mapV d2 (Int.castRingHom k13) (P R)) Q' := by
    dsimp only [P]; simp only [hR, ↓reduceDIte]; exact Classical.choose_spec (hpad R hR)
  exact ⟨fun ⟨m, hm⟩ => by rw [← hm, hev_frob]; exact hP_spec.1,
    fun hnot => hP_spec.2 Q hQS hnot⟩

end BdmtvSplitCartan13.Stage4
