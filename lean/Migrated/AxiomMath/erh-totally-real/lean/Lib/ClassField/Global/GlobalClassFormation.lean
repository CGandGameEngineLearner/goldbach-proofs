import Lib.ClassField.Global.GlobalFundamentalClass
import Lib.ClassField.Global.Chebotarev
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Global class formation, Hasse reciprocity, and local-global compatibility

For every finite Galois extension `L / K` of number fields, this file proves the full global
class-formation package directly on `New.ideleClassModule K L` (`IdeleClassGroup (𝓞 L) L`) and the
local modules `New.finCompletionUnitsModule K w` / `New.infCompletionUnitsModule K w`:

* `New.exists_real_approx` / `New.exists_real_sign`: weak approximation at the real embeddings of a
  number field.
* `New.abelianLift_artinMap_principalIdele_eq_sign`: complete global Artin reciprocity sign law on
  principal finite ideles for arbitrary `χ : QZChar Gal(Ω/K)` and `x : Kˣ`.
* `New.fullIdeleSumInv_unitsToIdelesH2`: general Hasse reciprocity
  `fullIdeleSumInv K L (unitsToIdelesH2 K L α) = 0` for every finite Galois `L / K`.
* `New.globalInv K L : (ideleClassModule K L).H2 →+ QZ` and `New.globalFundamentalClass K L`:
  the canonical injective global invariant map with image `{r : QZ | [L : K] • r = 0}` and
  fundamental class `u_{L/K}` of exact invariant `1 / [L : K]`.
* `New.globalInv_idelesToClassesH2 K L`: compatibility with `fullIdeleSumInv K L`.
* `New.globalInv_res_tower`: restriction to intermediate fields multiplies `globalInv` by `[M : K]`,
  sending `u_{L/K}` to `u_{L/M}`.
* `New.localGlobal_fin_compatibility` and `New.localGlobal_inf_compatibility`: local-global
  compatibility of the finite and archimedean local fundamental classes with `u_{L/K}` under the
  single-place embeddings `finPlaceToClass` / `infPlaceToClass`.
-/

noncomputable section

namespace New

open NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding IsDedekindDomain Function
  Subgroup Cohomology DiscreteModule QZChar
open scoped NumberField.AdeleRing Pointwise Classical

/-! ## Section 1: Real weak approximation and archimedean norms -/

section RealApprox

/-- Weak approximation at the real embeddings of a number field `K`: given any target values
`c : (K →+* ℝ) → ℝ` and `δ > 0`, there is `y : K` with `|φ y - c φ| < δ` for every `φ : K →+* ℝ`. -/
theorem exists_real_approx (K : Type) [Field K] [NumberField K]
    (c : (K →+* ℝ) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : K, ∀ φ : K →+* ℝ, |φ y - c φ| < δ := by
  classical
  by_cases hne : IsEmpty (K →+* ℝ)
  · exact ⟨0, fun φ ↦ (hne.false φ).elim⟩
  rw [not_isEmpty_iff] at hne
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hfin : Finite (K →+* ℝ) :=
    Finite.of_injective (fun ψ : K →+* ℝ ↦ Complex.ofRealHom.comp ψ) fun ψ₁ ψ₂ h ↦
      RingHom.ext fun x ↦ Complex.ofReal_injective (RingHom.congr_fun h x)
  let : Fintype (K →+* ℝ) := Fintype.ofFinite (K →+* ℝ)
  have h_inj : Injective (fun ψ : K →+* ℝ ↦ ψ α) := by
    intro ψ₁ ψ₂ heq
    let E : IntermediateField ℚ K :=
      { RingHom.eqLocus ψ₁ ψ₂ with
        inv_mem' := fun x hx ↦ by
          change ψ₁ x⁻¹ = ψ₂ x⁻¹
          rw [map_inv₀, map_inv₀, hx]
        algebraMap_mem' := fun r ↦ by
          change ψ₁ (algebraMap ℚ K r) = ψ₂ (algebraMap ℚ K r)
          simp }
    have hE_top : E = ⊤ := eq_top_iff.2 (hα ▸ IntermediateField.adjoin_simple_le_iff.2 heq)
    exact RingHom.ext fun x ↦ show x ∈ E from hE_top ▸ trivial
  let P : Polynomial ℝ := ∑ ψ : K →+* ℝ,
    Polynomial.C (c ψ) * ∏ τ ∈ Finset.univ.erase ψ,
      Polynomial.C (ψ α - τ α)⁻¹ * (Polynomial.X - Polynomial.C (τ α))
  have hP_eval (σ : K →+* ℝ) : P.eval (σ α) = c σ := by
    change Polynomial.evalRingHom (σ α) P = c σ
    simp only [P, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.sum_eq_single σ]
    · suffices ∏ τ ∈ Finset.univ.erase σ, (σ α - τ α)⁻¹ * (σ α - τ α) = 1 by rw [this, mul_one]
      refine Finset.prod_eq_one fun τ hτ ↦ inv_mul_cancel₀ ?_
      exact sub_ne_zero.mpr (fun h ↦ (Finset.ne_of_mem_erase hτ) (h_inj h.symm))
    · intro ψ _ hψ
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hψ.symm, Finset.mem_univ σ⟩), mul_zero]
      simp
    · simp
  let d : ℕ := P.natDegree + 1
  have hd_pos : 0 < d := Nat.succ_pos _
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun σ : K →+* ℝ ↦ max (1 : ℝ) |σ α|
  have h1B : 1 ≤ B := by
    obtain ⟨σ₀⟩ := hne
    exact (le_max_left 1 |σ₀ α|).trans (Finset.le_sup' (fun σ : K →+* ℝ ↦ max 1 |σ α|)
      (Finset.mem_univ σ₀))
  let M : ℝ := B ^ d
  have hM_pos : 0 < M := by positivity
  have h_pow_le (σ : K →+* ℝ) (i : ℕ) (hi : i < d) : |σ α| ^ i ≤ M := by
    have hle : |σ α| ≤ B :=
      (le_max_right 1 |σ α|).trans (Finset.le_sup' (fun τ : K →+* ℝ ↦ max 1 |τ α|)
        (Finset.mem_univ σ))
    exact (pow_le_pow_left₀ (abs_nonneg _) hle i).trans (pow_le_pow_right₀ h1B hi.le)
  have h_eps : 0 < δ / (d * M) := by positivity
  have hex_q (i : Fin d) : ∃ q : ℚ, |((q : ℝ) - P.coeff i.1)| < δ / (d * M) := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (P.coeff i.1) h_eps)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hex_q
  let y : K := ∑ i : Fin d, algebraMap ℚ K (q i) * α ^ i.1
  refine ⟨y, fun σ ↦ ?_⟩
  have hσ_y : σ y = ∑ i : Fin d, (q i : ℝ) * (σ α) ^ i.1 := by
    simp [y, map_sum, map_mul, map_pow]
  have hP_sum : c σ = ∑ i : Fin d, P.coeff i.1 * (σ α) ^ i.1 := by
    rw [← hP_eval σ, Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  rw [hσ_y, hP_sum, ← Finset.sum_sub_distrib]
  have hterm (i : Fin d) :
      |(q i : ℝ) * (σ α) ^ i.1 - P.coeff i.1 * (σ α) ^ i.1| < δ / d := by
    rw [← sub_mul, abs_mul, abs_pow]
    calc |(q i : ℝ) - P.coeff i.1| * |σ α| ^ i.1
        ≤ |(q i : ℝ) - P.coeff i.1| * M :=
          mul_le_mul_of_nonneg_left (h_pow_le σ i.1 i.2) (abs_nonneg _)
      _ < (δ / (d * M)) * M := mul_lt_mul_of_pos_right (hq i) hM_pos
      _ = δ / d := by field_simp [hd_ne, hM_pos.ne']
  calc |∑ i : Fin d, ((q i : ℝ) * (σ α) ^ i.1 - P.coeff i.1 * (σ α) ^ i.1)|
      ≤ ∑ i : Fin d, |(q i : ℝ) * (σ α) ^ i.1 - P.coeff i.1 * (σ α) ^ i.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _i : Fin d, (δ / d) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
    _ = δ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd_ne]

/-- Prescribed signs at all real embeddings of a number field `K`. -/
theorem exists_real_sign (K : Type) [Field K] [NumberField K]
    (ε : (K →+* ℝ) → ℝ) (hε : ∀ φ : K →+* ℝ, ε φ = 1 ∨ ε φ = -1) :
    ∃ x : Kˣ, ∀ φ : K →+* ℝ, 0 < ε φ * φ x.val := by
  by_cases hne : IsEmpty (K →+* ℝ)
  · exact ⟨1, fun φ ↦ (hne.false φ).elim⟩
  rw [not_isEmpty_iff] at hne
  obtain ⟨y, hy⟩ := exists_real_approx K ε zero_lt_one
  have hsign (φ : K →+* ℝ) : 0 < ε φ * φ y := by
    have h := abs_lt.mp (hy φ)
    rcases hε φ with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith
  have hy0 : y ≠ 0 := by
    obtain ⟨φ₀⟩ := hne
    intro h0
    have := hsign φ₀
    simp [h0] at this
  exact ⟨Units.mk0 y hy0, hsign⟩

/-- Every archimedean idele `u : (InfiniteAdeleRing K)ˣ` that is positive at every real place of `K`
is a norm from `(InfiniteAdeleRing L)ˣ` under `infAdeleAut`. -/
theorem exists_infAdeleNorm_eq_of_pos (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (u : (InfiniteAdeleRing K)ˣ)
    (hpos : ∀ v : InfinitePlace K, v.IsReal →
      0 < (InfinitePlace.Completion.extensionEmbedding v (u.val v)).re) :
    ∃ y : (InfiniteAdeleRing L)ˣ,
      ∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom y =
        Units.map (infAdeleIncl K L).toMonoidHom u := by
  classical
  -- Choose one place `w₀ v` of `L` above each infinite place `v` of `K`.
  choose w₀ hw₀ using fun v : InfinitePlace K ↦ exists_infPlace_above K (L := L) v
  -- At each `v`, construct `y₀ v : (w₀ v).Completionˣ` whose `infDecompGal`-norm is `infCompletionIncl (u v)`.
  have hex_y0 (v : InfinitePlace K) :
      ∃ z : (w₀ v).Completionˣ,
        (∏ σ : infDecompGal K (w₀ v), infCompletionHom K σ z.val) =
          infCompletionIncl K (w₀ v) ((hw₀ v).symm ▸ u.val v) := by
    by_cases hram : (w₀ v).IsComplex ∧ v.IsReal
    · -- Real place ramified in `L`: `|infDecompGal K (w₀ v)| = 2`, and `u v` is positive real, so take its real square root!
      let r : ℝ := Real.sqrt (InfinitePlace.Completion.extensionEmbedding v (u.val v)).re
      have hu_re_pos : 0 < (InfinitePlace.Completion.extensionEmbedding v (u.val v)).re :=
        hpos v hram.2
      have hr_pos : 0 < r := Real.sqrt_pos.2 hu_re_pos
      have hu_im : (InfinitePlace.Completion.extensionEmbedding v (u.val v)).im = 0 := by
        have hconj : (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding v) =
            InfinitePlace.Completion.extensionEmbedding v := by
          apply DFunLike.ext'
          exact AbsoluteValue.Completion.ext
            (Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous)
            (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous fun t ↦ by
              rw [RingHom.comp_apply, InfinitePlace.Completion.extensionEmbedding_coe]
              exact RingHom.congr_fun
                (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hram.2)) t.ofAbs
        exact Complex.conj_eq_iff_im.1 (RingHom.congr_fun hconj (u.val v))
      -- `r` lies in the range of `extensionEmbedding v` since `v.Completion` is complete and contains `ℚ`.
      have hclosed : IsClosed (Set.range (InfinitePlace.Completion.extensionEmbedding v)) :=
        (InfinitePlace.Completion.isometry_extensionEmbedding v).isUniformInducing.isComplete_range.isClosed
      have hr_clos : (r : ℂ) ∈ closure (Set.range fun q : ℚ ↦ ((q : ℝ) : ℂ)) :=
        map_mem_closure Complex.continuous_ofReal (Rat.denseRange_cast r)
          (Set.mapsTo_range_iff.2 fun q ↦ ⟨q, rfl⟩)
      have hr_mem : (r : ℂ) ∈ Set.range (InfinitePlace.Completion.extensionEmbedding v) :=
        closure_minimal (by rintro _ ⟨q, rfl⟩; exact ⟨(q : v.Completion), by simp⟩) hclosed hr_clos
      obtain ⟨rv, hrv⟩ := hr_mem
      have hrv_sq : rv * rv = u.val v := by
        apply (InfinitePlace.Completion.isometry_extensionEmbedding v).injective
        rw [map_mul, hrv]
        apply Complex.ext
        · simp [r, Real.mul_self_sqrt hu_re_pos.le]
        · simp [hu_im]
      have hrv_ne : rv ≠ 0 := fun h0 ↦ by
        have := congrArg (InfinitePlace.Completion.extensionEmbedding v) h0
        rw [hrv, map_zero] at this
        exact hr_pos.ne' (Complex.ofReal_eq_zero.1 this)
      have hcast_sq : ∀ (v₁ : InfinitePlace K) (h : v₁ = v) (r₁ : v.Completion),
          (h.symm ▸ r₁ : v₁.Completion) * (h.symm ▸ r₁ : v₁.Completion) = h.symm ▸ (r₁ * r₁) := by
        rintro _ rfl _; rfl
      have hcast_ne : ∀ (v₁ : InfinitePlace K) (h : v₁ = v) (r₁ : v.Completion),
          r₁ ≠ 0 → (h.symm ▸ r₁ : v₁.Completion) ≠ 0 := by
        rintro _ rfl _ hr; exact hr
      have hu_v_ne : u.val v ≠ 0 := left_ne_zero_of_mul_eq_one (congrFun u.val_inv v)
      let z0 : (w₀ v).Completion := infCompletionIncl K (w₀ v) ((hw₀ v).symm ▸ rv)
      have hz0_sq : z0 * z0 = infCompletionIncl K (w₀ v) ((hw₀ v).symm ▸ u.val v) := by
        dsimp only [z0]
        rw [← map_mul, hcast_sq _ (hw₀ v) rv, hrv_sq]
      have hz0_ne : z0 ≠ 0 := by
        intro h0
        have h1 := congrArg (fun t ↦ t * t) h0
        simp only [zero_mul] at h1
        rw [hz0_sq] at h1
        exact hcast_ne _ (hw₀ v) (u.val v) hu_v_ne
          ((infCompletionIncl K (w₀ v)).injective (h1.trans (map_zero _).symm))
      refine ⟨Units.mk0 z0 hz0_ne, ?_⟩
      -- Every `σ ∈ infDecompGal K (w₀ v)` fixes `z0 = infCompletionIncl (rv)`!
      have hfix (σ : infDecompGal K (w₀ v)) : infCompletionHom K σ z0 = z0 := by
        have hEq : (infCompletionHom K σ).comp (infCompletionIncl K (w₀ v)) =
            infCompletionIncl K (w₀ v) := by
          apply DFunLike.ext'
          exact AbsoluteValue.Completion.ext
            ((continuous_infCompletionHom K σ).comp (continuous_infCompletionIncl K (w₀ v)))
            (continuous_infCompletionIncl K (w₀ v)) fun t ↦ by
              rw [RingHom.comp_apply, infCompletionIncl_coe, infCompletionHom_coe]
              congr 1; apply (WithAbs.equiv (w₀ v).1).injective
              exact σ.1.commutes t.ofAbs
        exact RingHom.congr_fun hEq _
      simp_rw [Units.val_mk0, hfix, Finset.prod_const, Finset.card_univ]
      have hcard2 : Fintype.card (infDecompGal K (w₀ v)) = 2 := by
        have h1 := card_infDecompGal_eq K (w₀ v)
        rw [ite_eq_left ⟨hram.1, (hw₀ v).symm ▸ hram.2⟩] at h1
        exact Fintype.card_eq_nat_card.trans h1
      rw [hcard2, sq]
      exact hz0_sq
    · -- Unramified: `infDecompGal K (w₀ v)` is a subsingleton (`{1}`)!
      have hnot : ¬((w₀ v).IsComplex ∧ ((w₀ v).comap (algebraMap K L)).IsReal) := by
        rwa [hw₀ v]
      have hsub : Subsingleton (infDecompGal K (w₀ v)) :=
        subsingleton_infDecompGal_of_not_ramified K hnot
      have hcast_ne : ∀ (v₁ : InfinitePlace K) (h : v₁ = v) (r₁ : v.Completion),
          r₁ ≠ 0 → (h.symm ▸ r₁ : v₁.Completion) ≠ 0 := by
        rintro _ rfl _ hr; exact hr
      have hu_v_ne : u.val v ≠ 0 := left_ne_zero_of_mul_eq_one (congrFun u.val_inv v)
      let z0 : (w₀ v).Completion := infCompletionIncl K (w₀ v) ((hw₀ v).symm ▸ u.val v)
      have hz0_ne : z0 ≠ 0 := fun h0 ↦
        hcast_ne _ (hw₀ v) (u.val v) hu_v_ne
          ((infCompletionIncl K (w₀ v)).injective (h0.trans (map_zero _).symm))
      refine ⟨Units.mk0 z0 hz0_ne, ?_⟩
      rw [Finset.prod_eq_single (1 : infDecompGal K (w₀ v))]
      · rw [Units.val_mk0, infCompletionHom_one, RingHom.id_apply]
      · intro σ _ hne; exact (hne (Subsingleton.elim σ 1)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  choose y₀ hy₀ using hex_y0
  -- Put `y₀ v` at `w₀ v` and `1` at all other infinite places `w` of `L`.
  let yFun (w : InfinitePlace L) : w.Completionˣ :=
    if h : w = w₀ (w.comap (algebraMap K L)) then h.symm ▸ y₀ (w.comap (algebraMap K L)) else 1
  let y : (InfiniteAdeleRing L)ˣ := MulEquiv.piUnits.symm yFun
  refine ⟨y, ?_⟩
  apply Units.ext
  funext w
  have hval_prod : (∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom y).val =
      ∏ σ : Gal(L/K), (Units.map (infAdeleAut K σ).toMonoidHom y).val :=
    map_prod (Units.coeHom (InfiniteAdeleRing L)) _ _
  rw [hval_prod]
  -- Evaluate the product at `w`: only those `σ` with `w.comap σ = w₀ v` contribute non-1!
  let v : InfinitePlace K := w.comap (algebraMap K L)
  have hprod_eval : (∏ σ : Gal(L/K), (Units.map (infAdeleAut K σ).toMonoidHom y).val) w =
      ∏ σ : Gal(L/K), infTransferHom K σ w (yFun (w.comap σ.toRingHom)).val := by
    rw [Finset.prod_apply]
    rfl
  rw [hprod_eval]
  -- Pick `τ₀ : Gal(L/K)` with `w.comap τ₀ = w₀ v`.
  obtain ⟨τ₀, hτ₀⟩ := exists_infPlace_comap_eq K (hw₀ v).symm
  -- Reindex `σ ↦ τ₀ * σ`: `w.comap (τ₀ * σ) = w₀ v ↔ σ ∈ infDecompGal K (w₀ v)`.
  rw [← Equiv.prod_comp (Equiv.mulLeft τ₀)]
  have hbelow_eq (σ : Gal(L/K)) :
      (w.comap (τ₀ * σ).toRingHom).comap (algebraMap K L) = v := by
    rw [← InfinitePlace.comap_comp]
    congr 1; ext x; exact (τ₀ * σ).commutes x
  have hmem_iff (σ : Gal(L/K)) :
      w.comap (τ₀ * σ).toRingHom = w₀ v ↔ σ ∈ infDecompGal K (w₀ v) := by
    change w.comap (τ₀ * σ).toRingHom = w₀ v ↔ (w₀ v).comap σ.toRingHom = w₀ v
    have hcomp : w.comap (τ₀ * σ).toRingHom = (w.comap τ₀.toRingHom).comap σ.toRingHom := by
      rw [← InfinitePlace.comap_comp]; rfl
    rw [hcomp, hτ₀]
  -- Split off terms with `σ ∉ infDecompGal K (w₀ v)`, which are `1`.
  have houtside (σ : Gal(L/K)) (hσ : σ ∉ infDecompGal K (w₀ v)) :
      infTransferHom K (τ₀ * σ) w (yFun (w.comap (τ₀ * σ).toRingHom)).val = 1 := by
    have hne : w.comap (τ₀ * σ).toRingHom ≠ w₀ ((w.comap (τ₀ * σ).toRingHom).comap (algebraMap K L)) := by
      rw [hbelow_eq σ]
      exact mt (hmem_iff σ).1 hσ
    change infTransferHom K (τ₀ * σ) w ((if h : _ then _ else 1 : _ˣ).val) = 1
    rw [dite_eq_right hne, Units.val_one, map_one]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.filter (· ∈ infDecompGal K (w₀ v))))]
  · -- Reindex the filter over `infDecompGal K (w₀ v)`.
    refine (Finset.prod_subtype (F := inferInstance) (Finset.univ.filter (· ∈ infDecompGal K (w₀ v)))
      (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
      (fun x ↦ infTransferHom K (τ₀ * x) w (yFun (w.comap (τ₀ * x).toRingHom)).val)).trans ?_
    have hterm (d : infDecompGal K (w₀ v)) :
        infTransferHom K (τ₀ * d.1) w (yFun (w.comap (τ₀ * d.1).toRingHom)).val =
          infTransferHom K τ₀ w (hτ₀.symm ▸ (infCompletionHom K d (y₀ v).val)) := by
      have hwd : w.comap (τ₀ * d.1).toRingHom = w₀ v := (hmem_iff d.1).2 d.2
      have hwd' : w.comap (τ₀ * d.1).toRingHom = w₀ ((w.comap (τ₀ * d.1).toRingHom).comap (algebraMap K L)) := by
        rw [hbelow_eq d.1]; exact hwd
      have hy_val : (yFun (w.comap (τ₀ * d.1).toRingHom)).val = hwd.symm ▸ (y₀ v).val := by
        change (if h : _ then _ else 1 : _ˣ).val = _
        rw [dite_eq_left hwd']
        generalize hbelow_eq d.1 = hb
        have : ∀ (v' : InfinitePlace K) (hv' : v' = v)
            (u' : InfinitePlace L) (hu1 : u' = w₀ v') (hu2 : u' = w₀ v),
            ((hu1.symm ▸ y₀ v' : u'.Completionˣ) : u'.Completion) = hu2.symm ▸ (y₀ v).val := by
          rintro _ rfl _ rfl _; rfl
        exact this _ hb _ hwd' hwd
      rw [hy_val]
      have hcomp_hom : ∀ (u₁ u₂ : InfinitePlace L) (h₁ : u₁ = w₀ v) (h₂ : u₂ = w₀ v)
          (f : u₁.Completion →+* w.Completion) (hf : Continuous f)
          (hc : ∀ t : WithAbs u₁.1, f t = ((WithAbs.map u₁.1 w.1 (τ₀ * d.1).toRingHom t : _) : w.Completion))
          (g : u₂.Completion →+* w.Completion) (hg : Continuous g)
          (hgc : ∀ t : WithAbs u₂.1, g t = ((WithAbs.map u₂.1 w.1 τ₀.toRingHom t : _) : w.Completion))
          (z : (w₀ v).Completion),
          f (h₁.symm ▸ z) = g (h₂.symm ▸ infCompletionHom K d z) := by
        rintro _ _ rfl rfl f hf hc g hg hgc z
        have hEq : f = g.comp (infCompletionHom K d) := by
          apply DFunLike.ext'
          exact AbsoluteValue.Completion.ext hf (hg.comp (continuous_infCompletionHom K d)) fun t ↦ by
            rw [hc t, RingHom.comp_apply, infCompletionHom_coe, hgc]
            congr 1
        exact RingHom.congr_fun hEq z
      exact hcomp_hom _ _ hwd hτ₀ (infTransferHom K (τ₀ * d.1) w)
        (continuous_infTransferHom K (τ₀ * d.1) w) (infTransferHom_coe K (τ₀ * d.1) w)
        (infTransferHom K τ₀ w) (continuous_infTransferHom K τ₀ w) (infTransferHom_coe K τ₀ w) (y₀ v).val
    simp_rw [hterm]
    -- Pull `infTransferHom K τ₀ w` out of the product.
    have hpull : ∀ (u : InfinitePlace L) (hu : u = w₀ v) (f : u.Completion →+* w.Completion),
        (∏ d : infDecompGal K (w₀ v), f (hu.symm ▸ infCompletionHom K d (y₀ v).val)) =
          f (hu.symm ▸ ∏ d : infDecompGal K (w₀ v), infCompletionHom K d (y₀ v).val) := by
      rintro _ rfl f; exact (map_prod f _ _).symm
    rw [hpull _ hτ₀ (infTransferHom K τ₀ w), hy₀ v]
    -- Finally: `infTransferHom K τ₀ w (hτ₀.symm ▸ infCompletionIncl K (w₀ v) ((hw₀ v).symm ▸ u v)) = infCompletionIncl K w (u v)`.
    have hfin : ∀ (u : InfinitePlace L) (hu : u = w₀ v) (huv : u.comap (algebraMap K L) = v)
        (f : u.Completion →+* w.Completion) (hf : Continuous f)
        (hc : ∀ t : WithAbs u.1, f t = ((WithAbs.map u.1 w.1 τ₀.toRingHom t : _) : w.Completion))
        (z : v.Completion),
        f (hu.symm ▸ infCompletionIncl K (w₀ v) ((hw₀ v).symm ▸ z)) =
          infCompletionIncl K w z := by
      rintro _ rfl huv f hf hc z
      have hcast : ∀ (v' : InfinitePlace K) (hv' : v' = v)
          (g : v'.Completion →+* (w₀ v).Completion) (hg : Continuous g)
          (hgc : ∀ t : WithAbs v'.1, g t = ((WithAbs.map v'.1 (w₀ v).1 (algebraMap K L) t : _) : (w₀ v).Completion)),
          f (g (hv'.symm ▸ z)) = infCompletionIncl K w z := by
        rintro _ rfl g hg hgc
        have hEq : f.comp g = infCompletionIncl K w := by
          apply DFunLike.ext'
          exact AbsoluteValue.Completion.ext (hf.comp hg) (continuous_infCompletionIncl K w) fun t ↦ by
            rw [RingHom.comp_apply, hgc t, hc, infCompletionIncl_coe]
            congr 1; apply (WithAbs.equiv w.1).injective
            exact τ₀.commutes t.ofAbs
        exact RingHom.congr_fun hEq z
      exact hcast ((w₀ v).comap (algebraMap K L)) (hw₀ v) (infCompletionIncl K (w₀ v))
        (continuous_infCompletionIncl K (w₀ v)) (infCompletionIncl_coe K (w₀ v))
    exact hfin _ hτ₀ (by rw [hτ₀]; exact hw₀ v) (infTransferHom K τ₀ w)
      (continuous_infTransferHom K τ₀ w) (infTransferHom_coe K τ₀ w) (u.val v)
  · intro σ _ hnot
    exact houtside σ (by simpa using hnot)

end RealApprox

/-! ## Section 2: Full-idele Artin reciprocity sign law and cyclic Hasse reciprocity -/

section CyclicHasseReciprocity

variable (K : Type) [Field K] [NumberField K]

/-- The quadratic character `Gal(Ω/K) → ℚ/ℤ` of `K(√a) / K` attached to `a : Kˣ`. -/
def quadChar [Algebra K Ω] (a : Kˣ) : QZChar Gal(Ω/K) := by
  classical
  let r : Ω := (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) zero_lt_two).choose
  have hr_sq : r ^ 2 = algebraMap K Ω a.val :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) zero_lt_two).choose_spec
  have hr_ne : r ≠ 0 := fun h0 ↦ by
    have h1 := hr_sq; rw [h0, zero_pow two_ne_zero] at h1
    exact a.ne_zero ((algebraMap K Ω).injective (h1.symm.trans (map_zero _).symm))
  have hact (g : Gal(Ω/K)) : g • r = r ∨ g • r = -r := by
    have hsq : (g • r) ^ 2 = r ^ 2 := by
      change (g r) ^ 2 = r ^ 2
      rw [← map_pow, hr_sq, g.commutes a.val]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  have h2 : QZ.ofZMod 2 1 + QZ.ofZMod 2 1 = 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← map_add, h11, map_zero]
  let f : Gal(Ω/K) → QZ := fun g ↦ if g • r = r then 0 else QZ.ofZMod 2 1
  have hcont : Continuous f := by
    rw [continuous_discrete_rng]
    intro v
    have hopen : IsOpen {g : Gal(Ω/K) | g • r = r} :=
      IsProGalois.isOpen_stabilizer (Γ := Gal(Ω/K)) (K := K) r
    have hcl : IsClosed {g : Gal(Ω/K) | g • r = r} :=
      Subgroup.isClosed_of_isOpen (MulAction.stabilizer Gal(Ω/K) r) hopen
    have hhalf_ne0 : QZ.ofZMod 2 1 ≠ 0 := fun h ↦
      absurd (QZ.ofZMod_injective (h.trans (map_zero _).symm)) (by decide)
    by_cases h0 : v = 0
    · have hpre : f ⁻¹' {v} = {g : Gal(Ω/K) | g • r = r} := by
        ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, f, h0]
        by_cases hg : g • r = r
        · simp [hg]
        · rw [ite_eq_right hg]; exact iff_of_false hhalf_ne0 hg
      exact hpre ▸ hopen
    · by_cases h1 : v = QZ.ofZMod 2 1
      · have hpre : f ⁻¹' {v} = {g : Gal(Ω/K) | g • r = r}ᶜ := by
          ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, f, h1]
          by_cases hg : g • r = r
          · rw [ite_eq_left hg]; exact iff_of_false hhalf_ne0.symm (not_not.2 hg)
          · rw [ite_eq_right hg]; exact iff_of_true rfl hg
        exact hpre ▸ hcl.isOpen_compl
      · have hpre : f ⁻¹' {v} = ∅ := by
          ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, f]
          split_ifs <;> [exact Ne.symm h0; exact Ne.symm h1]
        exact hpre ▸ isOpen_empty
  have hne : -r ≠ r := fun heq ↦ hr_ne (by
    have h2r : (2 : Ω) * r = 0 := by linear_combination -heq
    exact (mul_eq_zero.1 h2r).resolve_left two_ne_zero)
  refine ⟨f, hcont, fun g h ↦ ?_⟩
  change f (g * h) = f g + f h
  simp only [f, mul_smul]
  rcases hact g with hg | hg <;> rcases hact h with hh | hh
  · simp [hg, hh]
  · simp [hg, hh, hne]
  · simp [hg, hh, hne]
  · rw [hh, smul_neg, hg, neg_neg]
    simp [hne, h2]

lemma two_nsmul_quadChar [Algebra K Ω] (a : Kˣ) : 2 • quadChar K a = 0 := by
  rw [two_nsmul]
  ext g
  change (quadChar K a).1 g + (quadChar K a).1 g = 0
  dsimp only [quadChar]
  split_ifs
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← map_add, h11, map_zero]

lemma quadChar_apply_of_isComplexConj [Algebra K Ω] (a : Kˣ) {c : Gal(Ω/K)} {j : Ω →+* ℂ}
    (hj : ∀ x : Ω, j (c • x) = star (j x)) :
    (quadChar K a).1 c =
      if 0 < (Cohomology.isReal_comp_algebraMap (K := K) hj).embedding a.val then 0
      else QZ.ofZMod 2 1 := by
  classical
  dsimp only [quadChar]
  set r : Ω := (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) zero_lt_two).choose
  have hr_sq : r ^ 2 = algebraMap K Ω a.val :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) zero_lt_two).choose_spec
  let φ : K →+* ℝ := (Cohomology.isReal_comp_algebraMap (K := K) hj).embedding
  have hφ_eq : ((φ a.val : ℝ) : ℂ) = j (algebraMap K Ω a.val) :=
    ComplexEmbedding.IsReal.coe_embedding_apply (Cohomology.isReal_comp_algebraMap (K := K) hj) a.val
  have hsq_C : (j r) ^ 2 = (φ a.val : ℂ) := by rw [← map_pow, hr_sq, hφ_eq]
  have hcr : c • r = r ↔ 0 < φ a.val := by
    constructor
    · intro hfix
      have hstar : star (j r) = j r := (hj r).symm.trans (congrArg j hfix)
      have him : (j r).im = 0 := Complex.conj_eq_iff_im.1 hstar
      have hre_sq : (j r).re ^ 2 = φ a.val := by
        have := congrArg Complex.re hsq_C
        simpa [sq, Complex.mul_re, him] using this
      have hne : φ a.val ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ φ.injective
        (mem_nonZeroDivisors_of_ne_zero a.ne_zero)
      exact lt_of_le_of_ne (hre_sq ▸ sq_nonneg _) hne.symm
    · intro hpos
      have him : (j r).im = 0 := by
        have h1 : (j r).re ^ 2 - (j r).im ^ 2 = φ a.val := by
          have := congrArg Complex.re hsq_C; simpa [sq, Complex.mul_re] using this
        have h2 : (j r).re * (j r).im + (j r).im * (j r).re = 0 := by
          have := congrArg Complex.im hsq_C; simpa [sq, Complex.mul_im] using this
        have h2' : 2 * ((j r).re * (j r).im) = 0 := by linarith
        rcases mul_eq_zero.1 ((mul_eq_zero.1 h2').resolve_left two_ne_zero) with hre0 | him0
        · rw [hre0, zero_pow two_ne_zero, zero_sub] at h1
          have : 0 ≤ (j r).im ^ 2 := sq_nonneg _
          linarith
        · exact him0
      exact j.injective ((hj r).trans (Complex.conj_eq_iff_im.2 him))
  by_cases hpos : 0 < φ a.val
  · rw [ite_eq_left (hcr.2 hpos), ite_eq_left hpos]
  · rw [ite_eq_right (mt hcr.1 hpos), ite_eq_right hpos]

/-- **Key quadratic sign lemma:** if `a, y : Kˣ` are never simultaneously negative at any real
embedding of `K`, then `quadChar K a` kills `artinMap Gal(Ω/K) (principalIdele y)`. -/
lemma abelianLift_quadChar_artinMap_eq_one_of_not_both_neg [Algebra K Ω] (a y : Kˣ)
    (hnb : ∀ φ : K →+* ℝ, ¬(φ a.val < 0 ∧ φ y.val < 0)) :
    abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele y)) = 1 := by
  classical
  by_cases hne : IsEmpty (K →+* ℝ)
  · have hpos : IsTotallyPositive y.val := fun φ ↦ (hne.false φ).elim
    rw [artinMap_principalIdele_eq_one_of_isTotallyPositive hpos, map_one]
  rw [not_isEmpty_iff] at hne
  have hfin : Finite (K →+* ℝ) :=
    Finite.of_injective (fun ψ : K →+* ℝ ↦ Complex.ofRealHom.comp ψ) fun ψ₁ ψ₂ h ↦
      RingHom.ext fun x ↦ Complex.ofReal_injective (RingHom.congr_fun h x)
  let : Fintype (K →+* ℝ) := Fintype.ofFinite (K →+* ℝ)
  -- Pick `t ∈ Kˣ` by weak approximation so that `z := a + y * t ^ 2` is totally positive!
  have hex_c (φ : K →+* ℝ) : ∃ c : ℝ, 0 < c ∧ 0 < φ a.val + φ y.val * c ^ 2 := by
    have ha0 : φ a.val ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ φ.injective
      (mem_nonZeroDivisors_of_ne_zero a.ne_zero)
    have hy0 : φ y.val ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ φ.injective
      (mem_nonZeroDivisors_of_ne_zero y.ne_zero)
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · have hy_pos : 0 < φ y.val := lt_of_le_of_ne (not_lt.1 fun hy_neg ↦ hnb φ ⟨ha_neg, hy_neg⟩) hy0.symm
      let c := Real.sqrt (1 - φ a.val / φ y.val)
      have harg : 0 < 1 - φ a.val / φ y.val := by
        have : φ a.val / φ y.val < 0 := div_neg_of_neg_of_pos ha_neg hy_pos
        linarith
      refine ⟨c, Real.sqrt_pos.2 harg, ?_⟩
      rw [Real.sq_sqrt harg.le]
      have : φ a.val + φ y.val * (1 - φ a.val / φ y.val) = φ y.val := by field_simp [hy0]; ring
      rw [this]; exact hy_pos
    · rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
      · let c := Real.sqrt (φ a.val / (-2 * φ y.val))
        have harg : 0 < φ a.val / (-2 * φ y.val) := div_pos ha_pos (by linarith)
        refine ⟨c, Real.sqrt_pos.2 harg, ?_⟩
        rw [Real.sq_sqrt harg.le]
        have : φ a.val + φ y.val * (φ a.val / (-2 * φ y.val)) = φ a.val / 2 := by
          field_simp [hy0]; ring
        rw [this]; linarith
      · exact ⟨1, zero_lt_one, by nlinarith⟩
  choose c hc_pos hc_val using hex_c
  -- For each `φ`, choose `δ φ > 0` such that `|x - c φ| < δ φ` implies `0 < x` and `0 < φ a + φ y * x ^ 2`.
  have hex_δ (φ : K →+* ℝ) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, |x - c φ| < δ → 0 < x ∧ 0 < φ a.val + φ y.val * x ^ 2 := by
    have hcont : Continuous fun x : ℝ ↦ φ a.val + φ y.val * x ^ 2 := by fun_prop
    have hopen : IsOpen {x : ℝ | 0 < x ∧ 0 < φ a.val + φ y.val * x ^ 2} := by
      change IsOpen ({x : ℝ | (0 : ℝ) < id x} ∩ {x : ℝ | (0 : ℝ) < φ a.val + φ y.val * x ^ 2})
      exact (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_const hcont)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hopen (c φ) ⟨hc_pos φ, hc_val φ⟩
    exact ⟨δ, hδ_pos, fun x hx ↦ hball (by simpa [Real.dist_eq] using hx)⟩
  choose δ hδ_pos hδ_spec using hex_δ
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun φ _ ↦ hδ_pos φ
  obtain ⟨t, ht⟩ := exists_real_approx K c hδ₀_pos
  have ht_spec (φ : K →+* ℝ) : 0 < φ t ∧ 0 < φ a.val + φ y.val * (φ t) ^ 2 :=
    hδ_spec φ (φ t) ((ht φ).trans_le (Finset.inf'_le δ (Finset.mem_univ φ)))
  have ht_ne : t ≠ 0 := by
    obtain ⟨φ₀⟩ := hne
    intro h0; have := (ht_spec φ₀).1; simp [h0] at this
  let z : K := a.val + y.val * t ^ 2
  have hz_pos : IsTotallyPositive z := fun φ ↦ by
    have := (ht_spec φ).2; simpa [z, map_add, map_mul, map_pow] using this
  -- Pick `s : Ω` with `s ^ 2 = algebraMap K Ω z` and `U = stabilizer s`.
  obtain ⟨s, hs_sq⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω z) zero_lt_two
  let U : OpenSubgroup Gal(Ω/K) := ⟨_, IsProGalois.isOpen_stabilizer (Γ := Gal(Ω/K)) (K := K) s⟩
  have hU_conj (g : Gal(Ω/K)) (hg : IsComplexConj g) : g ∈ U := by
    obtain ⟨j, hj⟩ := hg
    let φ : K →+* ℝ := (Cohomology.isReal_comp_algebraMap (K := K) hj).embedding
    have hsq_C : (j s) ^ 2 = (φ z : ℂ) := by
      rw [← map_pow, hs_sq]
      exact (ComplexEmbedding.IsReal.coe_embedding_apply
        (Cohomology.isReal_comp_algebraMap (K := K) hj) z).symm
    have hpos_z : 0 < φ z := hz_pos φ
    have him : (j s).im = 0 := by
      have h1 : (j s).re ^ 2 - (j s).im ^ 2 = φ z := by
        have := congrArg Complex.re hsq_C; simpa [sq, Complex.mul_re] using this
      have h2 : (j s).re * (j s).im + (j s).im * (j s).re = 0 := by
        have := congrArg Complex.im hsq_C; simpa [sq, Complex.mul_im] using this
      have h2' : 2 * ((j s).re * (j s).im) = 0 := by linarith
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h2').resolve_left two_ne_zero) with hre0 | him0
      · rw [hre0, zero_pow two_ne_zero, zero_sub] at h1
        have : 0 ≤ (j s).im ^ 2 := sq_nonneg _
        linarith
      · exact him0
    exact j.injective ((hj s).trans (Complex.conj_eq_iff_im.2 him))
  -- Show `(quadChar K a, y)` restricts to `0` on `U`!
  have hU_res : (unitsModule Gal(Ω/K)).resH2 U
      (cyclicClass (unitsModule Gal(Ω/K)).ρ (quadChar K a)
        (DiscreteUnits.ofBase Gal(Ω/K) Ω (Additive.ofMul y))) = 0 := by
    set r : Ω := (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) zero_lt_two).choose
    have hr_sq : r ^ 2 = algebraMap K Ω a.val :=
      (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω a.val) zero_lt_two).choose_spec
    have hr_ne : r ≠ 0 := fun h0 ↦ by
      have h1 := hr_sq; rw [h0, zero_pow two_ne_zero] at h1
      exact a.ne_zero ((algebraMap K Ω).injective (h1.symm.trans (map_zero _).symm))
    have hact (g : Gal(Ω/K)) : g • r = r ∨ g • r = -r :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (by change (g r) ^ 2 = r ^ 2; rw [← map_pow, hr_sq, g.commutes a.val])
    have hne_neg : -r ≠ r := fun heq ↦ hr_ne (by
      have h2r : (2 : Ω) * r = 0 := by linear_combination -heq
      exact (mul_eq_zero.1 h2r).resolve_left two_ne_zero)
    have hfrac0 : (0 : QZ).fracRep = 0 := by
      rw [show (0 : QZ) = QZ.mk 0 from rfl, QZ.fracRep_mk]; norm_num
    have hfrac_bounds (q : QZ) : 0 ≤ q.fracRep ∧ q.fracRep < 1 := by
      obtain ⟨r, rfl⟩ := QZ.mk_surjective q
      rw [QZ.fracRep_mk]
      exact ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩
    have hcarry_0L (q : QZ) : QZ.carry 0 q = 0 := by
      rw [QZ.carry, hfrac0, zero_add]
      exact Int.floor_eq_zero_iff.2 (hfrac_bounds q)
    have hcarry_0R (q : QZ) : QZ.carry q 0 = 0 := by
      rw [QZ.carry, hfrac0, add_zero]
      exact Int.floor_eq_zero_iff.2 (hfrac_bounds q)
    by_cases hfix_all : ∀ g : U, g.1 • r = r
    · -- `quadChar K a` vanishes on `U`!
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨0, continuous_const, fun g₁ g₂ ↦ ?_⟩
      simp only [Pi.zero_apply, map_zero, sub_zero, add_zero]
      have hq1 : (quadChar K a).1 g₁.1 = 0 := by dsimp only [quadChar]; rw [ite_eq_left (hfix_all g₁)]
      have hq2 : (quadChar K a).1 g₂.1 = 0 := by dsimp only [quadChar]; rw [ite_eq_left (hfix_all g₂)]
      change QZ.carry ((quadChar K a).1 g₁.1) ((quadChar K a).1 g₂.1) •
        (DiscreteUnits.ofBase Gal(Ω/K) Ω (Additive.ofMul y)).1 = 0
      rw [hq1, hq2, hcarry_0L, zero_smul]
    · push Not at hfix_all
      obtain ⟨u₀, hu₀⟩ := hfix_all
      have hu₀_neg : u₀.1 • r = -r := (hact u₀.1).resolve_left hu₀
      have hsr_ne : s + r ≠ 0 := by
        intro h0
        have hsr : s = -r := eq_neg_of_add_eq_zero_left h0
        have h1 : u₀.1 • s = s := u₀.2
        rw [hsr, smul_neg, hu₀_neg, neg_neg] at h1
        exact hne_neg h1.symm
      have htΩ_ne : algebraMap K Ω t ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K Ω).injective
          (mem_nonZeroDivisors_of_ne_zero ht_ne)
      let w : Ωˣ := Units.mk0 ((s + r) / algebraMap K Ω t) (div_ne_zero hsr_ne htΩ_ne)
      let wV : ((unitsModule Gal(Ω/K)).restrictTo U.toSubgroup).V := Additive.ofMul w
      let coch : U → ((unitsModule Gal(Ω/K)).restrictTo U.toSubgroup).V :=
        fun g ↦ if g.1 • r = r then 0 else wV
      have hcont_coch : Continuous coch := by
        rw [continuous_discrete_rng]
        intro v
        have hopen_r : IsOpen {g : U | g.1 • r = r} :=
          (IsProGalois.isOpen_stabilizer (Γ := Gal(Ω/K)) (K := K) r).preimage continuous_subtype_val
        have hcl_r : IsClosed {g : U | g.1 • r = r} :=
          (Subgroup.isClosed_of_isOpen (MulAction.stabilizer Gal(Ω/K) r)
            (IsProGalois.isOpen_stabilizer (Γ := Gal(Ω/K)) (K := K) r)).preimage continuous_subtype_val
        by_cases h0 : v = 0
        · by_cases hw0 : wV = 0
          · have hpre : coch ⁻¹' {v} = Set.univ := by
              ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true, coch, h0]
              by_cases hg : g.1 • r = r
              · exact ite_eq_left hg
              · exact (ite_eq_right hg).trans hw0
            exact hpre ▸ isOpen_univ
          · have hpre : coch ⁻¹' {v} = {g : U | g.1 • r = r} := by
              ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, coch, h0]
              by_cases hg : g.1 • r = r
              · exact iff_of_true (ite_eq_left hg) hg
              · exact iff_of_false ((ite_eq_right hg).symm ▸ hw0) hg
            exact hpre ▸ hopen_r
        · by_cases hw0 : v = wV
          · have hpre : coch ⁻¹' {v} = {g : U | g.1 • r = r}ᶜ := by
              ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, coch, hw0]
              by_cases hg : g.1 • r = r
              · rw [ite_eq_left hg]; exact iff_of_false (fun h ↦ h0 (hw0.trans h.symm)) (not_not.2 hg)
              · rw [ite_eq_right hg]; exact iff_of_true rfl hg
            exact hpre ▸ hcl_r.isOpen_compl
          · have hpre : coch ⁻¹' {v} = ∅ := by
              ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, coch]
              by_cases hg : g.1 • r = r
              · rw [ite_eq_left hg]; exact Ne.symm h0
              · rw [ite_eq_right hg]; exact Ne.symm hw0
            exact hpre ▸ isOpen_empty
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨coch, hcont_coch, fun g₁ g₂ ↦ ?_⟩
      have hcarry_half : QZ.carry (QZ.ofZMod 2 1) (QZ.ofZMod 2 1) = 1 := by
        have hfrac : (QZ.ofZMod 2 (1 : ZMod 2)).fracRep = (1 : ℚ) / 2 := by
          have hmk : QZ.ofZMod 2 (1 : ZMod 2) = QZ.mk ((1 : ℚ) / 2) := by
            rw [QZ.ofZMod_apply, ZMod.val_one]; norm_num
          rw [hmk, QZ.fracRep_mk]
          exact Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
        rw [QZ.carry, hfrac]
        norm_num
      have hsmul_w_fix (g : U) (hg : g.1 • r = r) :
          ((unitsModule Gal(Ω/K)).restrictTo U.toSubgroup).ρ g wV = wV := by
        apply (Additive.toMul (α := Ωˣ)).injective; apply Units.ext
        change g.1 ((s + r) / algebraMap K Ω t) = (s + r) / algebraMap K Ω t
        rw [map_div₀, map_add, show g.1 s = s from g.2, show g.1 r = r from hg, g.1.commutes t]
      have hsmul_w_neg (g : U) (hg : g.1 • r = -r) :
          wV + ((unitsModule Gal(Ω/K)).restrictTo U.toSubgroup).ρ g wV =
            (DiscreteUnits.ofBase Gal(Ω/K) Ω (Additive.ofMul y)).1 := by
        apply (Additive.toMul (α := Ωˣ)).injective; apply Units.ext
        change ((s + r) / algebraMap K Ω t) * (g.1 ((s + r) / algebraMap K Ω t)) =
          algebraMap K Ω y.val
        rw [map_div₀, map_add, show g.1 s = s from g.2, show g.1 r = -r from hg, g.1.commutes t,
          div_mul_div_comm]
        have hnum : (s + r) * (s + -r) = algebraMap K Ω (y.val * t ^ 2) := by
          have : (s + r) * (s + -r) = s ^ 2 - r ^ 2 := by ring
          rw [this, hs_sq, hr_sq, ← map_sub]
          congr 1; dsimp only [z]; ring
        rw [hnum, map_mul, map_pow, sq]
        exact mul_div_cancel_right₀ _ (mul_ne_zero htΩ_ne htΩ_ne)
      change QZ.carry ((quadChar K a).1 g₁.1) ((quadChar K a).1 g₂.1) •
          (DiscreteUnits.ofBase Gal(Ω/K) Ω (Additive.ofMul y)).1 =
        ((unitsModule Gal(Ω/K)).restrictTo U.toSubgroup).ρ g₁ (coch g₂) - coch (g₁ * g₂) + coch g₁
      rcases hact g₁.1 with h1 | h1 <;> rcases hact g₂.1 with h2 | h2
      · have h12 : (g₁ * g₂).1 • r = r := by change g₁.1 • (g₂.1 • r) = r; rw [h2, h1]
        have hq1 : (quadChar K a).1 g₁.1 = 0 := by dsimp only [quadChar]; rw [ite_eq_left h1]
        have hq2 : (quadChar K a).1 g₂.1 = 0 := by dsimp only [quadChar]; rw [ite_eq_left h2]
        simp only [hq1, hq2, hcarry_0L, zero_smul, coch, h1, h2, h12, ↓reduceIte,
          map_zero, sub_self, add_zero]
      · have h12 : (g₁ * g₂).1 • r = -r := by change g₁.1 • (g₂.1 • r) = -r; rw [h2, smul_neg, h1]
        have hq1 : (quadChar K a).1 g₁.1 = 0 := by dsimp only [quadChar]; rw [ite_eq_left h1]
        simp only [hq1, hcarry_0L, zero_smul, coch, h1, h2, h12, hne_neg, ↓reduceIte,
          hsmul_w_fix g₁ h1, add_zero, sub_self]
      · have h12 : (g₁ * g₂).1 • r = -r := by change g₁.1 • (g₂.1 • r) = -r; rw [h2, h1]
        have hq2 : (quadChar K a).1 g₂.1 = 0 := by dsimp only [quadChar]; rw [ite_eq_left h2]
        simp only [hq2, hcarry_0R, zero_smul, coch, h1, h2, h12, hne_neg, ↓reduceIte,
          map_zero, zero_sub, neg_add_cancel]
      · have h12 : (g₁ * g₂).1 • r = r := by
          change g₁.1 • (g₂.1 • r) = r; rw [h2, smul_neg, h1, neg_neg]
        have hq1 : (quadChar K a).1 g₁.1 = QZ.ofZMod 2 1 := by
          dsimp only [quadChar]; rw [ite_eq_right (h1.symm ▸ hne_neg)]
        have hq2 : (quadChar K a).1 g₂.1 = QZ.ofZMod 2 1 := by
          dsimp only [quadChar]; rw [ite_eq_right (h2.symm ▸ hne_neg)]
        simp only [hq1, hq2, hcarry_half, one_smul, coch, h1, h2, h12, hne_neg, ↓reduceIte, sub_zero]
        exact (hsmul_w_neg g₁ h1).symm.trans (add_comm _ _)
  exact artin_reciprocity U hU_conj hU_res

/-- The real embedding `K →+* ℝ` of a real infinite place `v`. -/
private abbrev realEmbOf {K : Type} [Field K] {v : InfinitePlace K} (hv : v.IsReal) : K →+* ℝ :=
  (InfinitePlace.isReal_iff.1 hv).embedding

private lemma ofReal_comp_realEmbOf {K : Type} [Field K] {v : InfinitePlace K} (hv : v.IsReal) :
    Complex.ofRealHom.comp (realEmbOf hv) = v.embedding := by
  ext x
  exact ComplexEmbedding.IsReal.coe_embedding_apply (InfinitePlace.isReal_iff.1 hv) x

/-- **Complete full-idele Artin reciprocity sign law:** for every `χ : QZChar Gal(Ω/K)` and every
`x : Kˣ`, the finite-idele Artin symbol `abelianLift χ (artinMap Gal(Ω/K) (principalIdele x))`
equals `(-1)^m` (in `QZ`: `m • ofZMod 2 1`), where `m` is the number of real places `v` of `K`
where `x` is negative AND `χ` is nonzero on the complex conjugation at `v`. -/
theorem abelianLift_artinMap_principalIdele_eq_sign [Algebra K Ω] (χ : QZChar Gal(Ω/K)) (x : Kˣ) :
    (abelianLift χ (artinMap Gal(Ω/K) (principalIdele x))).toAdd =
      ∑ v : InfinitePlace K,
        if ∃ (hv : v.IsReal), (realEmbOf hv x.val < 0) ∧
            ∃ (c : Gal(Ω/K)) (j : Ω →+* ℂ),
              (∀ y : Ω, j (c • y) = star (j y)) ∧
              j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) ∧
              χ.1 c ≠ 0
        then QZ.ofZMod 2 1 else 0 := by
  classical
  -- First note that for every real embedding `φ : K →+* ℝ`, all complex conjugations inducing `φ`
  -- are conjugate in `Gal(Ω/K)`, hence give the SAME value of `χ`!
  have hex_conj (φ : K →+* ℝ) : ∃ (c : Gal(Ω/K)) (j : Ω →+* ℂ),
      (∀ y : Ω, j (c • y) = star (j y)) ∧
      j.comp (algebraMap K Ω) = Complex.ofRealHom.comp φ := by
    let j : Ω →+* ℂ := lift Ω (Complex.ofRealHom.comp φ)
    have hj_alg : j.comp (algebraMap K Ω) = Complex.ofRealHom.comp φ :=
      lift_comp_algebraMap Ω (Complex.ofRealHom.comp φ)
    have h_agree : j.comp (algebraMap K Ω) = (star j).comp (algebraMap K Ω) := by
      ext r
      have h1 : j (algebraMap K Ω r) = (φ r : ℂ) := RingHom.congr_fun hj_alg r
      change j (algebraMap K Ω r) = star (j (algebraMap K Ω r))
      rw [h1]; simp
    obtain ⟨c, hc⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Gal(Ω/K) (K := K) j (star j) h_agree
    exact ⟨c, j, hc, hj_alg⟩
  have hχ_conj_eq {φ : K →+* ℝ} {c₁ c₂ : Gal(Ω/K)} {j₁ j₂ : Ω →+* ℂ}
      (hj₁ : ∀ y : Ω, j₁ (c₁ • y) = star (j₁ y)) (hφ₁ : j₁.comp (algebraMap K Ω) = Complex.ofRealHom.comp φ)
      (hj₂ : ∀ y : Ω, j₂ (c₂ • y) = star (j₂ y)) (hφ₂ : j₂.comp (algebraMap K Ω) = Complex.ofRealHom.comp φ) :
      χ.1 c₁ = χ.1 c₂ := by
    obtain ⟨g, hg⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Gal(Ω/K) (K := K) j₁ j₂ (hφ₁.trans hφ₂.symm)
    have hconj_eq : g⁻¹ * c₁ * g = c₂ := by
      refine AlgEquiv.ext fun y : Ω ↦ j₂.injective ?_
      change j₂ ((g⁻¹ * c₁ * g) • y) = j₂ (c₂ • y)
      rw [← hg, mul_smul, mul_smul, smul_inv_smul, hj₁, hj₂, hg]
    rw [← hconj_eq]
    have h4 : (QZChar.toHom χ) (g⁻¹ * c₁ * g) = (QZChar.toHom χ) c₁ := by
      rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
    exact (congrArg Multiplicative.toAdd h4).symm
  -- Pick `a : Kˣ` with `φ a < 0` iff `χ` is nonzero at the complex conjugation of `φ`!
  let εa (φ : K →+* ℝ) : ℝ :=
    if (χ.1 (hex_conj φ).choose ≠ 0) then -1 else 1
  obtain ⟨a, ha⟩ := exists_real_sign K εa (fun φ ↦ by dsimp only [εa]; split_ifs <;> simp)
  have ha_neg_iff (φ : K →+* ℝ) : φ a.val < 0 ↔ χ.1 (hex_conj φ).choose ≠ 0 := by
    have h1 := ha φ
    dsimp only [εa] at h1
    split_ifs at h1 with hne
    · exact ⟨fun _ ↦ hne, fun _ ↦ by linarith⟩
    · exact ⟨fun hlt ↦ by linarith, fun h ↦ (hne h).elim⟩
  -- `χ - quadChar K a` kills EVERY complex conjugation!
  have hdiff_conj (c : Gal(Ω/K)) (hc : IsComplexConj c) : (χ - quadChar K a).1 c = 0 := by
    obtain ⟨j, hj⟩ := hc
    let φ : K →+* ℝ := (Cohomology.isReal_comp_algebraMap (K := K) hj).embedding
    have hφ_eq : j.comp (algebraMap K Ω) = Complex.ofRealHom.comp φ := by
      ext r
      exact (ComplexEmbedding.IsReal.coe_embedding_apply
        (Cohomology.isReal_comp_algebraMap (K := K) hj) r).symm
    have hχc : χ.1 c = χ.1 (hex_conj φ).choose :=
      hχ_conj_eq hj hφ_eq (hex_conj φ).choose_spec.choose_spec.1 (hex_conj φ).choose_spec.choose_spec.2
    have hqc := quadChar_apply_of_isComplexConj K a hj
    have hhalf (ψ : QZChar Gal(Ω/K)) (hψ : ψ.1 c ≠ 0) : ψ.1 c = QZ.ofZMod 2 1 := by
      have h2 : 2 • ψ.1 c = 0 := (two_nsmul _).trans
        (map_mul_eq_one (QZChar.toHom ψ) (IsComplexConj.mul_self (K := K) ⟨j, hj⟩))
      rcases Fin.exists_fin_two.mp (QZ.exists_ofZMod h2) with h0 | h1
      · exact absurd (h0.symm.trans (map_zero _)) hψ
      · exact h1.symm
    change χ.1 c - (quadChar K a).1 c = 0
    rw [hqc]
    by_cases hne : χ.1 (hex_conj φ).choose ≠ 0
    · have ha_neg : φ a.val < 0 := (ha_neg_iff φ).2 hne
      rw [ite_eq_right (not_lt_of_gt ha_neg), hhalf χ (hχc.symm ▸ hne), sub_self]
    · push Not at hne
      have ha_pos : 0 < φ a.val := lt_of_le_of_ne (not_lt.1 (mt (ha_neg_iff φ).1 (not_not.2 hne)))
        (map_ne_zero_of_mem_nonZeroDivisors φ φ.injective (mem_nonZeroDivisors_of_ne_zero a.ne_zero)).symm
      rw [ite_eq_left ha_pos, hχc, hne, sub_self]
  have hχ_eq_qa : abelianLift χ (artinMap Gal(Ω/K) (principalIdele x)) =
      abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele x)) := by
    have h1 := abelianLift_artinMap_principalIdele_eq_one (Γ := Gal(Ω/K)) (K := K)
      (χ - quadChar K a) x hdiff_conj
    rw [← sub_add_cancel χ (quadChar K a), abelianLift_add_eq_mul, MonoidHom.mul_apply, h1, one_mul]
  -- Pick `b : Kˣ` with `φ b < 0 ↔ (φ x < 0 ∧ φ a < 0)`!
  let εb (φ : K →+* ℝ) : ℝ := if (φ x.val < 0 ∧ φ a.val < 0) then -1 else 1
  obtain ⟨b, hb⟩ := exists_real_sign K εb (fun φ ↦ by dsimp only [εb]; split_ifs <;> simp)
  have hb_neg_iff (φ : K →+* ℝ) : φ b.val < 0 ↔ (φ x.val < 0 ∧ φ a.val < 0) := by
    have h1 := hb φ
    dsimp only [εb] at h1
    split_ifs at h1 with hboth
    · exact ⟨fun _ ↦ hboth, fun _ ↦ by linarith⟩
    · exact ⟨fun hlt ↦ by linarith, fun h ↦ (hboth h).elim⟩
  -- Write `x = (x * b⁻¹) * b`:
  have hx1_nb (φ : K →+* ℝ) : ¬(φ a.val < 0 ∧ φ (x * b⁻¹).val < 0) := by
    rintro ⟨ha_neg, hxb_neg⟩
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀] at hxb_neg
    have hx0 : φ x.val ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ φ.injective
      (mem_nonZeroDivisors_of_ne_zero x.ne_zero)
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hb_neg : φ b.val < 0 := (hb_neg_iff φ).2 ⟨hx_neg, ha_neg⟩
      have : 0 < φ x.val * (φ b.val)⁻¹ := mul_pos_of_neg_of_neg hx_neg (inv_lt_zero.2 hb_neg)
      linarith
    · have hb_pos : 0 < φ b.val := lt_of_le_of_ne
        (not_lt.1 fun h ↦ absurd ((hb_neg_iff φ).1 h).1 (not_lt.2 hx_pos.le))
        (map_ne_zero_of_mem_nonZeroDivisors φ φ.injective (mem_nonZeroDivisors_of_ne_zero b.ne_zero)).symm
      have : 0 < φ x.val * (φ b.val)⁻¹ := mul_pos hx_pos (inv_pos.2 hb_pos)
      linarith
  have h1_part : abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele (x * b⁻¹))) = 1 :=
    abelianLift_quadChar_artinMap_eq_one_of_not_both_neg K a (x * b⁻¹) hx1_nb
  -- For `b`: `quadChar K (-a)` kills `artinMap b`, while `quadChar K a + quadChar K (-a)` is nonzero
  -- on EVERY complex conjugation!
  have hb_nb_neg (φ : K →+* ℝ) : ¬(φ (-a).val < 0 ∧ φ b.val < 0) := by
    rintro ⟨hna_neg, hb_neg⟩
    have ha_neg : φ a.val < 0 := ((hb_neg_iff φ).1 hb_neg).2
    rw [Units.val_neg, map_neg] at hna_neg
    linarith
  have hneg_part : abelianLift (quadChar K (-a)) (artinMap Gal(Ω/K) (principalIdele b)) = 1 :=
    abelianLift_quadChar_artinMap_eq_one_of_not_both_neg K (-a) b hb_nb_neg
  have hhalf_ne0 : QZ.ofZMod 2 1 ≠ 0 := fun h ↦
    absurd (QZ.ofZMod_injective (h.trans (map_zero _).symm)) (by decide)
  have hsum_nz (c : Gal(Ω/K)) (hc : IsComplexConj c) : (quadChar K a + quadChar K (-a)).1 c ≠ 0 := by
    obtain ⟨j, hj⟩ := hc
    change (quadChar K a).1 c + (quadChar K (-a)).1 c ≠ 0
    rw [quadChar_apply_of_isComplexConj K a hj, quadChar_apply_of_isComplexConj K (-a) hj]
    let φ : K →+* ℝ := (Cohomology.isReal_comp_algebraMap (K := K) hj).embedding
    have ha0 : φ a.val ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ φ.injective
      (mem_nonZeroDivisors_of_ne_zero a.ne_zero)
    have hna : φ (-a).val = -(φ a.val) := by rw [Units.val_neg, map_neg]
    rw [hna]
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · rw [ite_eq_right (not_lt.2 ha_neg.le), ite_eq_left (by linarith), add_zero]
      exact hhalf_ne0
    · rw [ite_eq_left ha_pos, ite_eq_right (by linarith), zero_add]
      exact hhalf_ne0
  have hsign_iff : abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b)) = 1 ↔
      0 < Algebra.norm ℚ b.val := by
    have hsum_eq : abelianLift (quadChar K a + quadChar K (-a)) (artinMap Gal(Ω/K) (principalIdele b)) =
        abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b)) := by
      rw [abelianLift_add_eq_mul, MonoidHom.mul_apply, hneg_part, mul_one]
    rw [← hsum_eq]
    exact abelianLift_artinMap_principalIdele_eq_one_iff hsum_nz b
  -- Combine `x = (x * b⁻¹) * b`!
  have hx_eq_b : abelianLift χ (artinMap Gal(Ω/K) (principalIdele x)) =
      abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b)) := by
    rw [hχ_eq_qa, show x = (x * b⁻¹) * b by group, map_mul, map_mul, map_mul, h1_part, one_mul]
  rw [hx_eq_b]
  -- Compare both sides as elements of `2`-torsion in `QZ`!
  have h2_lhs : 2 • (abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b))).toAdd = 0 := by
    have hsq : abelianLift (quadChar K a + quadChar K a) (artinMap Gal(Ω/K) (principalIdele b)) =
        abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b)) *
          abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b)) := by
      rw [abelianLift_add_eq_mul, MonoidHom.mul_apply]
    have h0 : quadChar K a + quadChar K a = 0 := (two_nsmul _).symm.trans (two_nsmul_quadChar K a)
    rw [h0] at hsq
    have h0_lift : abelianLift (0 : QZChar Gal(Ω/K)) (artinMap Gal(Ω/K) (principalIdele b)) = 1 := by
      generalize artinMap Gal(Ω/K) (principalIdele b) = t
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
      rfl
    have h1 : abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b)) *
        abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b)) = 1 :=
      hsq.symm.trans h0_lift
    rw [two_nsmul, ← toAdd_mul, h1, toAdd_one]
  -- Count `S := {v : InfinitePlace K | ...}` and check `0 < Algebra.norm ℚ b ↔ Even S.card`!
  let P (v : InfinitePlace K) : Prop :=
    ∃ (hv : v.IsReal), (realEmbOf hv x.val < 0) ∧
      ∃ (c : Gal(Ω/K)) (j : Ω →+* ℂ),
        (∀ y : Ω, j (c • y) = star (j y)) ∧
        j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) ∧
        χ.1 c ≠ 0
  have hP_iff (v : InfinitePlace K) : P v ↔ ∃ (hv : v.IsReal), realEmbOf hv b.val < 0 := by
    constructor
    · rintro ⟨hv, hx_neg, c, j, hj, hφ_eq, hχc⟩
      refine ⟨hv, (hb_neg_iff (realEmbOf hv)).2 ⟨hx_neg, (ha_neg_iff (realEmbOf hv)).2 ?_⟩⟩
      rw [← hχ_conj_eq hj hφ_eq (hex_conj (realEmbOf hv)).choose_spec.choose_spec.1
        (hex_conj (realEmbOf hv)).choose_spec.choose_spec.2]
      exact hχc
    · rintro ⟨hv, hb_neg⟩
      obtain ⟨hx_neg, ha_neg⟩ := (hb_neg_iff (realEmbOf hv)).1 hb_neg
      exact ⟨hv, hx_neg, (hex_conj (realEmbOf hv)).choose, (hex_conj (realEmbOf hv)).choose_spec.choose,
        (hex_conj (realEmbOf hv)).choose_spec.choose_spec.1,
        (hex_conj (realEmbOf hv)).choose_spec.choose_spec.2, (ha_neg_iff (realEmbOf hv)).1 ha_neg⟩
  -- Compute `Algebra.norm ℚ b.val` as product over `InfinitePlace K`: complex places contribute `‖φ b‖² > 0`,
  -- real places contribute `realEmbOf hv b`!
  have hnorm_pos_iff : 0 < Algebra.norm ℚ b.val ↔
      Even (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card := by
    have hnorm_C : ((Algebra.norm ℚ b.val : ℚ) : ℂ) = ∏ σ : K →+* ℂ, σ b.val := by
      have h1 := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ) b.val
      change algebraMap ℚ ℂ (Algebra.norm ℚ b.val) = _
      rw [h1]
      exact Fintype.prod_equiv (RingHom.equivRatAlgHom (R := K) (S := ℂ)).symm _ _ fun _ ↦ rfl
    let toP : (K →+* ℂ) → InfinitePlace K := InfinitePlace.mk
    have hfiber (v : InfinitePlace K) :
        ∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ toP σ = v), σ b.val =
          if hv : v.IsReal then (realEmbOf hv b.val : ℂ)
          else ((‖v.embedding b.val‖ ^ 2 : ℝ) : ℂ) := by
      by_cases hv : v.IsReal
      · rw [dite_eq_left hv]
        have hset : Finset.univ.filter (fun σ : K →+* ℂ ↦ toP σ = v) = {Complex.ofRealHom.comp (realEmbOf hv)} := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, toP]
          constructor
          · intro hmk
            have h1 : InfinitePlace.mk σ = InfinitePlace.mk (Complex.ofRealHom.comp (realEmbOf hv)) := by
              rw [hmk, ofReal_comp_realEmbOf hv, InfinitePlace.mk_embedding]
            rcases InfinitePlace.mk_eq_iff.1 h1 with h | h
            · exact h
            · ext r; have hr := RingHom.congr_fun h r
              change star (σ r) = (realEmbOf hv r : ℂ) at hr
              have hr' := congrArg star hr
              rw [star_star, Complex.star_def, Complex.conj_ofReal] at hr'
              exact hr'
          · rintro rfl; rw [ofReal_comp_realEmbOf hv, InfinitePlace.mk_embedding]
        rw [hset, Finset.prod_singleton]; rfl
      · rw [dite_eq_right hv]
        have hne_conj : ComplexEmbedding.conjugate v.embedding ≠ v.embedding := fun heq ↦
          hv (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 heq))
        have hset : Finset.univ.filter (fun σ : K →+* ℂ ↦ toP σ = v) =
            {v.embedding, ComplexEmbedding.conjugate v.embedding} := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, toP]
          conv_lhs => rw [← InfinitePlace.mk_embedding v]
          rw [InfinitePlace.mk_eq_iff]
          constructor
          · rintro (h | h); · exact Or.inl h
            · exact Or.inr (by ext r; have := congrArg star (RingHom.congr_fun h r); simpa using this)
          · rintro (rfl | rfl); · exact Or.inl rfl
            · exact Or.inr (by ext r; simp)
        rw [hset, Finset.prod_pair hne_conj.symm]
        change v.embedding b.val * star (v.embedding b.val) = _
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_R : (Algebra.norm ℚ b.val : ℝ) =
        ∏ v : InfinitePlace K,
          if hv : v.IsReal then realEmbOf hv b.val else ‖v.embedding b.val‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_ratCast, hnorm_C, ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
        (g := toP) (fun _ _ ↦ Finset.mem_univ _), Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [hfiber v]; split_ifs <;> rfl
    have hfactor_ne (v : InfinitePlace K) :
        (if hv : v.IsReal then realEmbOf hv b.val else ‖v.embedding b.val‖ ^ 2) ≠ 0 := by
      split_ifs with hv
      · exact map_ne_zero_of_mem_nonZeroDivisors _ (realEmbOf hv).injective
          (mem_nonZeroDivisors_of_ne_zero b.ne_zero)
      · exact pow_ne_zero 2 (norm_ne_zero_iff.2 (map_ne_zero_of_mem_nonZeroDivisors _
          v.embedding.injective (mem_nonZeroDivisors_of_ne_zero b.ne_zero)))
    have hfactor_neg_iff (v : InfinitePlace K) :
        (if hv : v.IsReal then realEmbOf hv b.val else ‖v.embedding b.val‖ ^ 2) < 0 ↔ P v := by
      rw [hP_iff v]
      split_ifs with hv
      · exact ⟨fun h ↦ ⟨hv, h⟩, fun ⟨_, h⟩ ↦ h⟩
      · exact ⟨fun h ↦ absurd h (not_lt.2 (sq_nonneg _)), fun ⟨h, _⟩ ↦ (hv h).elim⟩
    have hprod_pos : (0 : ℝ) < ∏ v : InfinitePlace K,
        (if hv : v.IsReal then realEmbOf hv b.val else ‖v.embedding b.val‖ ^ 2) ↔
        Even (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card := by
      let f (v : InfinitePlace K) : ℝ :=
        if hv : v.IsReal then realEmbOf hv b.val else ‖v.embedding b.val‖ ^ 2
      have hsign_prod : ∏ v : InfinitePlace K, f v =
          (-1 : ℝ) ^ (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card *
            ∏ v : InfinitePlace K, |f v| := by
        have h1 : ∀ v : InfinitePlace K, f v = (if P v then (-1 : ℝ) else 1) * |f v| := fun v ↦ by
          by_cases hp : P v
          · have hlt : f v < 0 := (hfactor_neg_iff v).2 hp
            rw [ite_eq_left hp, abs_of_neg hlt]; ring
          · have hgt : 0 < f v := lt_of_le_of_ne (not_lt.1 (mt (hfactor_neg_iff v).1 hp)) (hfactor_ne v).symm
            rw [ite_eq_right hp, abs_of_pos hgt, one_mul]
        conv_lhs => rw [Finset.prod_congr rfl fun v _ ↦ h1 v]
        rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have habs_pos : 0 < ∏ v : InfinitePlace K, |f v| :=
        Finset.prod_pos fun v _ ↦ abs_pos.2 (hfactor_ne v)
      rw [hsign_prod, mul_pos_iff_of_pos_right habs_pos]
      rcases Nat.even_or_odd (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card with hev | hodd
      · simp [hev, hev.neg_one_pow]
      · simp [hodd.neg_one_pow, Nat.not_even_iff_odd.2 hodd]
    rw [← Rat.cast_pos (K := ℝ), hnorm_R]
    exact hprod_pos
  -- Now finish: both sides are `0` iff `Even card`, and otherwise both equal `QZ.ofZMod 2 1`!
  have hrhs_eq : (∑ v : InfinitePlace K, if P v then QZ.ofZMod 2 1 else 0) =
      (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card • QZ.ofZMod 2 1 := by
    rw [← Finset.sum_filter, Finset.sum_const]
  rw [hrhs_eq]
  have h2_rhs : (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card • QZ.ofZMod 2 1 = 0 ↔
      Even (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card := by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ← ZMod.natCast_eq_zero_iff_even]
    exact ⟨fun h ↦ QZ.ofZMod_injective (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
  rcases Fin.exists_fin_two.mp (QZ.exists_ofZMod h2_lhs) with h0 | h1
  · have hlhs0 : (abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b))).toAdd = 0 :=
      h0.symm.trans (map_zero _)
    have hev : Even (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card :=
      hnorm_pos_iff.1 (hsign_iff.1 (Multiplicative.toAdd.injective hlhs0))
    rw [hlhs0, h2_rhs.2 hev]
  · have hlhs1 : (abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b))).toAdd = QZ.ofZMod 2 1 :=
      h1.symm
    have hnev : ¬Even (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card := by
      intro hev
      have := hsign_iff.2 (hnorm_pos_iff.2 hev)
      have h0 : (abelianLift (quadChar K a) (artinMap Gal(Ω/K) (principalIdele b))).toAdd = 0 :=
        congrArg Multiplicative.toAdd this
      rw [hlhs1] at h0
      exact hhalf_ne0 h0
    have hodd : Odd (Finset.univ.filter (fun v : InfinitePlace K ↦ P v)).card :=
      Nat.not_even_iff_odd.1 hnev
    obtain ⟨m, hm⟩ := hodd
    rw [hlhs1, hm, add_smul, one_smul, mul_comm, mul_smul]
    have h2z : 2 • QZ.ofZMod 2 1 = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [two_nsmul, ← map_add, h11, map_zero]
    rw [h2z, smul_zero, zero_add]

/-- **Cyclic Hasse reciprocity law:** for every cyclic finite Galois extension `L / K` of number
fields, `fullIdeleSumInv K L` vanishes on the image of `unitsToIdelesH2 K L : H²(G, Lˣ) → H²(G, J_L)`. -/
theorem fullIdeleSumInv_unitsToIdelesH2_of_isCyclic {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [hcyc : IsCyclic Gal(L/K)]
    (α : (globalUnitsModule K L).H2) :
    fullIdeleSumInv K L (unitsToIdelesH2 K L α) = 0 := by
  classical
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  obtain ⟨σ₀, hσ₀⟩ := hcyc.exists_generator
  let χ : QZChar Gal(L/K) := DiscreteModule.generatorChar hσ₀
  obtain ⟨u, rfl⟩ := DiscreteModule.cyclicClass_surjective_of_isCyclic (globalUnitsModule K L).ρ hσ₀ α
  -- `u` comes from `xU : Kˣ`.
  obtain ⟨x, hx⟩ : (Additive.toMul (α := Lˣ) u.1).val ∈ Set.range (algebraMap K L) := by
    have hmem : (Additive.toMul (α := Lˣ) u.1).val ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) :=
      fun σ ↦ congrArg (fun z : (globalUnitsModule K L).V ↦ (Additive.toMul (α := Lˣ) z).val) (u.2 σ.1)
    rw [IsGalois.fixedField_top] at hmem
    exact hmem
  have hx0 : x ≠ 0 := fun h0 ↦ (Additive.toMul (α := Lˣ) u.1).ne_zero (hx.symm.trans (h0 ▸ map_zero _))
  let xU : Kˣ := Units.mk0 x hx0
  have hu_eq : u.1 = Additive.ofMul (Units.map (algebraMap K L).toMonoidHom xU) := by
    apply (Additive.toMul (α := Lˣ)).injective; apply Units.ext; exact hx.symm
  -- Embed `K ⊆ L ⊆ Ω`.
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  obtain ⟨res, hres⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(L/K),
      ∀ (g : Gal(Ω/K)) (y : L), algebraMap L Ω (φ g • y) = g • algebraMap L Ω y :=
    exists_galois_restrict _ _ (algebraMap L Ω) (by simp [← IsScalarTower.algebraMap_apply])
  let χΩ : QZChar Gal(Ω/K) := QZChar.comap res χ
  have hα_fin (v : FinPlace K) :
      baseFinInv K v (unitsToIdelesH2 K L (cyclicClass (globalUnitsModule K L).ρ χ u)) =
        -(abelianLift χΩ (artinAt Gal(Ω/K) v (ideleAt v (principalIdele xU)))).toAdd := by
    obtain ⟨w, hw, hw_below⟩ := (v.isPlaceOver_placeOver (K := K)).exists_above (L := L)
    rw [baseFinInv_eq_of_below K hw_below]
    let A : ValuationSubring Ω := placeOver v
    have hmem_resD (g : decompGroup Gal(Ω/K) A) : res g.1 ∈ finDecompGal K w := by
      change FinPlace.comap (res g.1).toRingHom w = w
      have hw_g : IsPlaceOver A (FinPlace.comap (res g.1).toRingHom w) := fun y ↦ by
        have h1 := hw (RingOfIntegers.mapRingHom (res g.1).toRingHom y)
        change A.valuation (algebraMap L Ω ((res g.1) (y : L))) < 1 ↔ _ at h1
        rw [show algebraMap L Ω ((res g.1) (y : L)) = g.1 • algebraMap L Ω (y : L) from hres g.1 y] at h1
        have hsmul := smul_apply_smul_lt_one_iff (A := A) g.1 (x := algebraMap L Ω (y : L))
        have hgA : g.1 • A = A := g.2
        rw [hgA] at hsmul
        exact hsmul.symm.trans h1
      exact (hw.unique hw_g).symm
    let resD : decompGroup Gal(Ω/K) A →ₜ* finDecompGal K w :=
      { toFun := fun g ↦ ⟨res g.1, hmem_resD g⟩
        map_one' := Subtype.ext (map_one res)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul res g₁.1 g₂.1)
        continuous_toFun := (res.continuous_toFun.comp continuous_subtype_val).subtype_mk hmem_resD }
    let xV : (LocField (w.below K))ˣ := hw_below.symm ▸ (ideleAt v (principalIdele xU))
    have hproj_eq : fullIdeleH2ProjFin K w (unitsToIdelesH2 K L
        (cyclicClass (globalUnitsModule K L).ρ χ u)) =
        cyclicClass (finCompletionUnitsModule K w).ρ (QZChar.comap (finDecompGalIncl K w) χ)
          ⟨Additive.ofMul (Units.map (locMap (algebraMap K L) rfl).toMonoidHom xV), fun σ ↦ by
            apply (Additive.toMul (α := (LocField w)ˣ)).injective
            apply Units.ext
            exact finCompletionHom_locMap K σ xV.val⟩ := by
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      change fullIdeleProjFin K w (globalUnitsToIdele K L (QZ.carry (χ.1 g₁.1) (χ.1 g₂.1) • u.1)) = _
      rw [map_zsmul, map_zsmul]
      congr 1
      apply (Additive.toMul (α := (LocField w)ˣ)).injective
      apply Units.ext
      rw [hu_eq]
      change algebraMap L (LocField w) (algebraMap K L xU.val) = locMap (algebraMap K L) rfl xV.val
      have hloc_xV : locMap (algebraMap K L) rfl xV.val =
          locMap (algebraMap K L) hw_below (algebraMap K (LocField v) xU.val) := by
        subst hw_below; rfl
      rw [hloc_xV, locMap_algebraMap]
    rw [hproj_eq, localFinInv_cyclicClass w hw resD (fun g y ↦ hres g.1 y)]
    congr 1
    have hchar_eq : QZChar.comap resD (QZChar.comap (finDecompGalIncl K w) χ) =
        QZChar.comap (subgroupIncl (decompGroup Gal(Ω/K) A)) χΩ := rfl
    rw [hchar_eq, ← (hw.isPlaceOver_below (K := K)).abelianLift_artinAt (Γ := Gal(Ω/K)) χΩ xV]
    subst hw_below; rfl
  have hα_inf (v : InfinitePlace K) :
      baseInfInv K v (unitsToIdelesH2 K L (cyclicClass (globalUnitsModule K L).ρ χ u)) =
        if ∃ (hv : v.IsReal), (realEmbOf hv xU.val < 0) ∧
            ∃ (c : Gal(Ω/K)) (j : Ω →+* ℂ),
              (∀ y : Ω, j (c • y) = star (j y)) ∧
              j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) ∧
              χΩ.1 c ≠ 0
        then QZ.ofZMod 2 1 else 0 := by
    obtain ⟨w, hw⟩ := exists_infPlace_above K (L := L) v
    rw [baseInfInv_eq_of_comap K hw]
    let uW : (infCompletionUnitsModule K w).H0 :=
      ⟨Additive.ofMul (Units.map ((algebraMap L w.Completion).comp (algebraMap K L)).toMonoidHom xU),
        fun σ ↦ by
          apply (Additive.toMul (α := w.Completionˣ)).injective
          apply Units.ext
          change infCompletionHom K σ ((WithAbs.toAbs w.1 (algebraMap K L xU.val) : WithAbs w.1) : w.Completion) =
            ((WithAbs.toAbs w.1 (algebraMap K L xU.val) : WithAbs w.1) : w.Completion)
          exact (infCompletionHom_coe K σ (WithAbs.toAbs w.1 (algebraMap K L xU.val))).trans
            (congrArg _ ((WithAbs.equiv w.1).injective (σ.1.commutes xU.val)))⟩
    have hproj_eq : fullIdeleH2ProjInf K w (unitsToIdelesH2 K L
        (cyclicClass (globalUnitsModule K L).ρ χ u)) =
        cyclicClass (infCompletionUnitsModule K w).ρ (QZChar.comap (infDecompGalIncl K w) χ) uW := by
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      change fullIdeleProjInf K w (globalUnitsToIdele K L (QZ.carry (χ.1 g₁.1) (χ.1 g₂.1) • u.1)) = _
      rw [map_zsmul, map_zsmul]
      congr 1
      apply (Additive.toMul (α := w.Completionˣ)).injective
      apply Units.ext
      rw [hu_eq]; rfl
    rw [hproj_eq, localInfInv_cyclicClass K w]
    -- Compare the two conditions!
    have hχ_inj : ∀ g : Gal(L/K), χ.1 g = 0 ↔ g = 1 := fun g ↦ by
      constructor
      · intro h0
        obtain ⟨k, hk⟩ := hσ₀ g
        have hord : orderOf σ₀ = Fintype.card Gal(L/K) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers,
            show Subgroup.zpowers σ₀ = ⊤ from eq_top_iff.2 fun y _ ↦ hσ₀ y]
          exact Nat.card_congr (Subgroup.topEquiv (G := Gal(L/K))).toEquiv
        let m : ℕ := (k % (Fintype.card Gal(L/K) : ℤ)).toNat
        have hm_eq : σ₀ ^ m = g := by
          have hnn : 0 ≤ k % (Fintype.card Gal(L/K) : ℤ) :=
            Int.emod_nonneg k (Int.natCast_ne_zero.2 Fintype.card_ne_zero)
          have h1 : σ₀ ^ (m : ℤ) = σ₀ ^ k := by
            rw [Int.toNat_of_nonneg hnn, ← hord, zpow_mod_orderOf]
          exact (zpow_natCast σ₀ m).symm.trans (h1.trans hk)
        rw [← hm_eq] at h0 ⊢
        have hpow := DiscreteModule.generatorChar_pow hσ₀ m
        change (DiscreteModule.generatorChar hσ₀).1 (σ₀ ^ m) = 0 at h0
        rw [hpow] at h0
        have hmod : (m : ZMod (Fintype.card Gal(L/K))) = 0 :=
          QZ.ofZMod_injective (h0.trans (map_zero _).symm)
        have hdvd : Fintype.card Gal(L/K) ∣ m := (ZMod.natCast_eq_zero_iff m _).1 hmod
        have hm_lt : m < Fintype.card Gal(L/K) := by
          have hpos : 0 < Fintype.card Gal(L/K) := Fintype.card_pos
          have := Int.emod_lt_of_pos k (Int.natCast_pos.2 hpos)
          omega
        rw [Nat.eq_zero_of_dvd_of_lt hdvd hm_lt, pow_zero]
      · rintro rfl; exact map_one (QZChar.toHom χ)
    -- Helper: for `hv : v.IsReal`, `w.IsComplex ↔ ∃ c j, ... ∧ χΩ c ≠ 0`!
    have hram_iff (hv : v.IsReal) :
        w.IsComplex ↔
          ∃ (c : Gal(Ω/K)) (j : Ω →+* ℂ),
            (∀ y : Ω, j (c • y) = star (j y)) ∧
            j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) ∧
            χΩ.1 c ≠ 0 := by
      constructor
      · intro hwc
        let j : Ω →+* ℂ := lift Ω w.embedding
        have hjL_comp : j.comp (algebraMap L Ω) = w.embedding := lift_comp_algebraMap Ω w.embedding
        have hjL (y : L) : j (algebraMap L Ω y) = w.embedding y := RingHom.congr_fun hjL_comp y
        have hjK : j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) := by
          have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) =
              InfinitePlace.mk (Complex.ofRealHom.comp (realEmbOf hv)) := by
            rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, hw, ofReal_comp_realEmbOf hv,
              InfinitePlace.mk_embedding]
          ext r
          change j (algebraMap L Ω (algebraMap K L r)) = (realEmbOf hv r : ℂ)
          rw [hjL]
          rcases InfinitePlace.mk_eq_iff.1 hmk with h1 | h1
          · exact RingHom.congr_fun h1 r
          · have hr : star (w.embedding (algebraMap K L r)) = (realEmbOf hv r : ℂ) := RingHom.congr_fun h1 r
            have hr' := congrArg star hr
            rw [star_star, Complex.star_def, Complex.conj_ofReal] at hr'
            exact hr'
        have h_agree : j.comp (algebraMap K Ω) = (star j).comp (algebraMap K Ω) := by
          ext r
          have h1 : j (algebraMap K Ω r) = (realEmbOf hv r : ℂ) := RingHom.congr_fun hjK r
          change j (algebraMap K Ω r) = star (j (algebraMap K Ω r))
          rw [h1, Complex.star_def, Complex.conj_ofReal]
        obtain ⟨c, hc⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Gal(Ω/K) (K := K) j (star j) h_agree
        refine ⟨c, j, hc, hjK, ?_⟩
        intro h0
        have hres1 : res c = 1 := (hχ_inj (res c)).1 h0
        have hw_real : w.IsReal := InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (by
          ext y
          change star (w.embedding y) = w.embedding y
          rw [← hjL y]
          have hhc : star (j (algebraMap L Ω y)) = j (c • algebraMap L Ω y) := (hc _).symm
          rw [hhc, ← hres c y, hres1, one_smul]))
        exact (InfinitePlace.not_isReal_iff_isComplex.2 hwc) hw_real
      · rintro ⟨c, j, hj, hjK, hχc⟩
        by_contra hnot
        have hw_real : w.IsReal := InfinitePlace.not_isComplex_iff_isReal.1 hnot
        let w' : InfinitePlace L := InfinitePlace.mk (j.comp (algebraMap L Ω))
        have hw'_v : w'.comap (algebraMap K L) = v := by
          rw [InfinitePlace.comap_mk]
          have hEq : (j.comp (algebraMap L Ω)).comp (algebraMap K L) =
              Complex.ofRealHom.comp (realEmbOf hv) := by
            ext r; exact RingHom.congr_fun hjK r
          rw [hEq, ofReal_comp_realEmbOf hv, InfinitePlace.mk_embedding]
        obtain ⟨τ, hτ⟩ := exists_infPlace_comap_eq K (hw'_v.trans hw.symm)
        have hw'_real : w'.IsReal := by
          rw [InfinitePlace.isReal_iff]
          have hmk : InfinitePlace.mk (w'.embedding.comp τ.toRingHom) = InfinitePlace.mk w.embedding := by
            rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, hτ, InfinitePlace.mk_embedding]
          rcases InfinitePlace.mk_eq_iff.1 hmk with h1 | h1
          · rw [ComplexEmbedding.isReal_iff]; ext y
            have hy := RingHom.congr_fun h1 (τ.symm y)
            have hreal_w := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw_real)) (τ.symm y)
            change star (w'.embedding y) = w'.embedding y
            have hy' : w'.embedding y = w.embedding (τ.symm y) := by
              change w'.embedding (τ (τ.symm y)) = w.embedding (τ.symm y) at hy
              simpa using hy
            rw [hy']
            exact hreal_w
          · rw [ComplexEmbedding.isReal_iff]; ext y
            have hy := RingHom.congr_fun h1 (τ.symm y)
            have hreal_w := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw_real)) (τ.symm y)
            change star (w'.embedding y) = w'.embedding y
            have hy' : star (w'.embedding y) = w.embedding (τ.symm y) := by
              change star (w'.embedding (τ (τ.symm y))) = w.embedding (τ.symm y) at hy
              simpa using hy
            have hrw' : star (w.embedding (τ.symm y)) = w.embedding (τ.symm y) := hreal_w
            rw [hy', ← hrw', ← hy', star_star]
        have hres1 : res c = 1 := by
          ext y
          apply (algebraMap L Ω).injective
          apply j.injective
          change j (algebraMap L Ω (res c • y)) = j (algebraMap L Ω y)
          rw [hres c y, hj]
          have hmk_w' : InfinitePlace.mk (j.comp (algebraMap L Ω)) = InfinitePlace.mk w'.embedding := by
            rw [InfinitePlace.mk_embedding]
          have hreal_j : ComplexEmbedding.IsReal (j.comp (algebraMap L Ω)) := by
            rcases InfinitePlace.mk_eq_iff.1 hmk_w' with h1 | h1
            · rw [h1]; exact InfinitePlace.isReal_iff.1 hw'_real
            · rw [ComplexEmbedding.isReal_iff]; ext z
              have hz : star (j (algebraMap L Ω z)) = w'.embedding z := RingHom.congr_fun h1 z
              have hrw : star (w'.embedding z) = w'.embedding z :=
                RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw'_real)) z
              change star (j (algebraMap L Ω z)) = j (algebraMap L Ω z)
              rw [hz, ← hrw, ← hz, star_star]
          exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal_j) y
        exact hχc ((hχ_inj (res c)).2 hres1)
    by_cases hwv : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal
    · rw [dite_eq_left hwv]
      have hv : v.IsReal := hw ▸ hwv.2
      have hre_eq : (InfinitePlace.Completion.extensionEmbedding w
          ((Additive.toMul (α := w.Completionˣ) uW.1).val)).re =
          realEmbOf hv xU.val := by
        change (InfinitePlace.Completion.extensionEmbedding w
          ((WithAbs.toAbs w.1 (algebraMap K L xU.val) : WithAbs w.1) : w.Completion)).re = realEmbOf hv xU.val
        rw [InfinitePlace.Completion.extensionEmbedding_coe]
        have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) =
            InfinitePlace.mk (Complex.ofRealHom.comp (realEmbOf hv)) := by
          rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, hw, ofReal_comp_realEmbOf hv,
            InfinitePlace.mk_embedding]
        rcases InfinitePlace.mk_eq_iff.1 hmk with h1 | h1
        · have hr : w.embedding (algebraMap K L xU.val) = (realEmbOf hv xU.val : ℂ) :=
            RingHom.congr_fun h1 xU.val
          change (w.embedding (algebraMap K L xU.val)).re = realEmbOf hv xU.val
          rw [hr, Complex.ofReal_re]
        · have hr : star (w.embedding (algebraMap K L xU.val)) = (realEmbOf hv xU.val : ℂ) :=
            RingHom.congr_fun h1 xU.val
          change (w.embedding (algebraMap K L xU.val)).re = realEmbOf hv xU.val
          have hr' := congrArg Complex.re hr
          rw [Complex.star_def, Complex.conj_re, Complex.ofReal_re] at hr'
          exact hr'
      set c₀ := Classical.choose (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwv.1 hwv.2)
      have hc₀_ne : c₀ ≠ 1 :=
        (Classical.choose_spec (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwv.1 hwv.2)).1
      have hχc₀_ne : (QZChar.comap (infDecompGalIncl K w) χ).1 c₀ ≠ 0 :=
        fun h0 ↦ hc₀_ne (Subtype.ext ((hχ_inj c₀.1).1 h0))
      rw [hre_eq, ite_eq_right hχc₀_ne]
      by_cases hx_neg : realEmbOf hv xU.val < 0
      · rw [ite_eq_right (not_lt_of_gt hx_neg), ite_eq_left ⟨hv, hx_neg, (hram_iff hv).1 hwv.1⟩]
      · have hx_pos : 0 < realEmbOf hv xU.val :=
          lt_of_le_of_ne (not_lt.1 hx_neg)
            (map_ne_zero_of_mem_nonZeroDivisors _ (realEmbOf hv).injective
              (mem_nonZeroDivisors_of_ne_zero xU.ne_zero)).symm
        rw [ite_eq_left hx_pos, ite_eq_right (fun ⟨_, h, _⟩ ↦ hx_neg h)]
    · rw [dite_eq_right hwv]
      symm
      rw [ite_eq_right]
      rintro ⟨hv, _, hconj⟩
      exact hwv ⟨(hram_iff hv).2 hconj, hw.symm ▸ hv⟩
  -- Finally, sum over all places (finite + infinite)!
  have hsum_fin : ∑ᶠ v : FinPlace K,
      baseFinInv K v (unitsToIdelesH2 K L (cyclicClass (globalUnitsModule K L).ρ χ u)) =
      -(abelianLift χΩ (artinMap Gal(Ω/K) (principalIdele xU))).toAdd := by
    simp_rw [hα_fin]
    have hfin_supp : (Function.mulSupport fun v : FinPlace K ↦
        abelianLift χΩ (artinAt Gal(Ω/K) v (ideleAt v (principalIdele xU)))).Finite :=
      finite_mulSupport_abelianLift_artinAt χΩ xU
    rw [abelianLift_artinMap_eq_finprod χΩ (principalIdele xU)]
    rw [show (∏ᶠ v : FinPlace K, abelianLift χΩ (artinAt Gal(Ω/K) v (ideleAt v (principalIdele xU)))).toAdd =
        ∑ᶠ v : FinPlace K, (abelianLift χΩ (artinAt Gal(Ω/K) v (ideleAt v (principalIdele xU)))).toAdd by
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_supp.toFinset)
          (fun v hv ↦ hfin_supp.mem_toFinset.2 hv),
        finsum_eq_sum_of_support_subset _ (s := hfin_supp.toFinset) (by
          intro v hv; exact hfin_supp.mem_toFinset.2 (fun h1 ↦ hv (congrArg Multiplicative.toAdd h1))),
        toAdd_prod]]
    rw [finsum_eq_sum_of_support_subset _ (s := hfin_supp.toFinset) (by
        intro v hv; exact hfin_supp.mem_toFinset.2 (fun h1 ↦ hv (by simp [h1]))),
      finsum_eq_sum_of_support_subset _ (s := hfin_supp.toFinset) (by
        intro v hv; exact hfin_supp.mem_toFinset.2 (fun h1 ↦ hv (congrArg Multiplicative.toAdd h1))),
      Finset.sum_neg_distrib]
  have hgoal : (∑ v : InfinitePlace K,
        baseInfInv K v (unitsToIdelesH2 K L (cyclicClass (globalUnitsModule K L).ρ χ u))) +
      (∑ᶠ v : FinPlace K,
        baseFinInv K v (unitsToIdelesH2 K L (cyclicClass (globalUnitsModule K L).ρ χ u))) = 0 := by
    rw [hsum_fin, abelianLift_artinMap_principalIdele_eq_sign K χΩ xU]
    simp_rw [hα_inf]
    exact add_neg_cancel _
  exact hgoal

end CyclicHasseReciprocity

/-! ## Section 3: Exact cyclic cardinality `#H²(G, C_L) = [L : K]` and general upper bound `≤ [L : K]` -/

section IdeleClassCard

set_option maxHeartbeats 300000

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The Galois norm product `∏ σ : Gal(L/K), adeleMap σ y` on finite adeles equals
`finAdeleIncl K L (adeleNorm K L y)`. -/
lemma prod_adeleMap_eq_finAdeleIncl_adeleNorm (y : 𝔸f L) :
    ∏ σ : Gal(L/K), adeleMap σ.toRingHom y = finAdeleIncl K L (adeleNorm K L y) := by
  have h_on_L (a : L) :
      ∏ σ : Gal(L/K), adeleMap σ.toRingHom (algebraMap L (𝔸f L) a) =
        finAdeleIncl K L (adeleNorm K L (algebraMap L (𝔸f L) a)) := by
    have hlhs : ∏ σ : Gal(L/K), adeleMap σ.toRingHom (algebraMap L (𝔸f L) a) =
        algebraMap L (𝔸f L) (∏ σ : Gal(L/K), σ a) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun σ _ ↦ adeleMap_algebraMap σ.toRingHom a
    have hnorm : (∏ σ : Gal(L/K), σ a) = algebraMap K L (Algebra.norm K a) := by
      convert (Algebra.norm_eq_prod_automorphisms K a).symm
    rw [hlhs, hnorm, adeleNorm_algebraMap, finAdeleIncl, adeleMap_algebraMap]
  exact denseRange_algebraMap_finAdele.eq
    (f := fun z ↦ ∏ σ : Gal(L/K), adeleMap σ.toRingHom z)
    (g := fun z ↦ finAdeleIncl K L (adeleNorm K L z)) h_on_L (x := y)

lemma prod_unitsMap_adeleMap_eq_finAdeleIncl_adeleNorm (y : (𝔸f L)ˣ) :
    ∏ σ : Gal(L/K), Units.map (adeleMap σ.toRingHom).toMonoidHom y =
      Units.map (finAdeleIncl K L).toMonoidHom (Units.map (adeleNorm K L) y) := by
  apply Units.ext
  have hval : (∏ σ : Gal(L/K), Units.map (adeleMap σ.toRingHom).toMonoidHom y).val =
      ∏ σ : Gal(L/K), adeleMap σ.toRingHom y.val :=
    map_prod (Units.coeHom (𝔸f L)) _ _
  rw [hval]
  exact prod_adeleMap_eq_finAdeleIncl_adeleNorm K y.val

/-- If `u : (InfiniteAdeleRing K)ˣ` is the Galois norm of some `y : (InfiniteAdeleRing L)ˣ`, then
`u` is strictly positive at every real infinite place of `K` that ramifies in `L`. -/
lemma pos_of_infAdeleNorm_eq (y : (InfiniteAdeleRing L)ˣ) (u : (InfiniteAdeleRing K)ˣ)
    (hnorm : ∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom y =
      Units.map (infAdeleIncl K L).toMonoidHom u)
    {v : InfinitePlace K} (hv : v.IsReal) {w : InfinitePlace L}
    (hw_below : w.comap (algebraMap K L) = v) (hw : w.IsComplex) :
    0 < (InfinitePlace.Completion.extensionEmbedding v (u.val v)).re := by
  classical
  have hwv : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal := ⟨hw, hw_below.symm ▸ hv⟩
  obtain ⟨c, hc_ne, hc_all⟩ :=
    exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwv.1 hwv.2
  have hc1_ne : c.1 ≠ 1 := fun h ↦ hc_ne (Subtype.ext h)
  have hcc : c.1 * c.1 = 1 := congrArg Subtype.val (infDecompGal_mul_self K c)
  let eW := InfinitePlace.Completion.extensionEmbedding w
  let f (σ : Gal(L/K)) : ℂ := eW (infTransferHom K σ w (y.val (w.comap σ.toRingHom)))
  have hf_ne (σ : Gal(L/K)) : f σ ≠ 0 := by
    have hy_ne : y.val (w.comap σ.toRingHom) ≠ 0 :=
      left_ne_zero_of_mul_eq_one (congrFun y.val_inv _)
    exact (map_ne_zero eW).2 ((map_ne_zero (infTransferHom K σ w)).2 hy_ne)
  have hf_conj (σ : Gal(L/K)) : f (c.1 * σ) = star (f σ) := by
    dsimp only [f]
    have hcomp : w.comap (c.1 * σ).toRingHom = w.comap σ.toRingHom := by
      change w.comap (c.1.toRingHom.comp σ.toRingHom) = _
      rw [InfinitePlace.comap_comp, c.2]
    have htr : infTransferHom K (c.1 * σ) w (y.val (w.comap (c.1 * σ).toRingHom)) =
        infCompletionHom K c (infTransferHom K σ w (y.val (w.comap σ.toRingHom))) := by
      have harg : y.val (w.comap (c.1 * σ).toRingHom) = hcomp.symm ▸ y.val (w.comap σ.toRingHom) := by
        have h1 : ∀ (u' : InfinitePlace L) (h : u' = w.comap σ.toRingHom),
            y.val u' = h.symm ▸ y.val (w.comap σ.toRingHom) := by rintro _ rfl; rfl
        exact h1 _ hcomp
      rw [harg]
      have haux : ∀ (u' : InfinitePlace L) (hu' : u' = w.comap σ.toRingHom)
          (g : u'.Completion →+* w.Completion) (hg : Continuous g)
          (hgc : ∀ t : WithAbs u'.1, g t = ((WithAbs.map u'.1 w.1 (c.1 * σ).toRingHom t : _) : w.Completion))
          (z : (w.comap σ.toRingHom).Completion),
          g (hu'.symm ▸ z) = infCompletionHom K c (infTransferHom K σ w z) := by
        rintro _ rfl g hg hgc z
        have hEq : g = (infCompletionHom K c).comp (infTransferHom K σ w) := by
          apply DFunLike.ext'
          exact AbsoluteValue.Completion.ext hg
            ((continuous_infCompletionHom K c).comp (continuous_infTransferHom K σ w)) fun t ↦ by
              rw [hgc t, RingHom.comp_apply, infTransferHom_coe, infCompletionHom_coe]
              congr 1
        exact RingHom.congr_fun hEq z
      exact haux _ hcomp (infTransferHom K (c.1 * σ) w) (continuous_infTransferHom K (c.1 * σ) w)
        (infTransferHom_coe K (c.1 * σ) w) _
    rw [htr]
    exact extensionEmbedding_infCompletionHom_of_ne_one K hc_ne _
  -- Group `∏ σ : Gal(L/K), f σ` into `{s⁻¹, c * s⁻¹}` pairs via `σ ↦ (σ⁻¹ : G ⧸ infDecompGal K w)`.
  let H := infDecompGal K w
  let q : Gal(L/K) → Gal(L/K) ⧸ H := fun σ ↦ ((σ⁻¹ : Gal(L/K)) : Gal(L/K) ⧸ H)
  have hfiber (x : Gal(L/K) ⧸ H) :
      Finset.univ.filter (fun σ : Gal(L/K) ↦ q σ = x) = {x.out⁻¹, c.1 * x.out⁻¹} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, q]
    have hq_iff : ((σ⁻¹ : Gal(L/K)) : Gal(L/K) ⧸ H) = x ↔ σ * x.out ∈ H := by
      conv_lhs => rw [← Quotient.out_eq x]
      rw [QuotientGroup.eq, inv_inv]
    rw [hq_iff]
    constructor
    · intro hmem
      rcases hc_all ⟨σ * x.out, hmem⟩ with h1 | hc'
      · left
        have h1' : σ * x.out = 1 := congrArg Subtype.val h1
        calc σ = (σ * x.out) * x.out⁻¹ := by group
          _ = x.out⁻¹ := by rw [h1', one_mul]
      · right
        have hc'' : σ * x.out = c.1 := congrArg Subtype.val hc'
        calc σ = (σ * x.out) * x.out⁻¹ := by group
          _ = c.1 * x.out⁻¹ := by rw [hc'']
    · rintro (rfl | rfl)
      · rw [inv_mul_cancel]; exact H.one_mem
      · rw [mul_assoc, inv_mul_cancel, mul_one]; exact c.2
  have hprod_C : (∏ σ : Gal(L/K), f σ) =
      ((∏ x : Gal(L/K) ⧸ H, ‖f x.out⁻¹‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := q) (fun _ _ ↦ Finset.mem_univ _),
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [hfiber x]
    have hne_pair : x.out⁻¹ ≠ c.1 * x.out⁻¹ := fun h ↦
      hc1_ne (by calc c.1 = (c.1 * x.out⁻¹) * x.out := by group
        _ = x.out⁻¹ * x.out := by rw [← h]
        _ = 1 := inv_mul_cancel _)
    rw [Finset.prod_pair hne_pair, hf_conj, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hprod_eq_u : eW (infCompletionIncl K w (hw_below.symm ▸ u.val v)) = ∏ σ : Gal(L/K), f σ := by
    have hval := congrFun (congrArg Units.val hnorm) w
    have hprod_val : (∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom y).val w =
        ∏ σ : Gal(L/K), infTransferHom K σ w (y.val (w.comap σ.toRingHom)) := by
      have h1 : (∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom y).val =
          ∏ σ : Gal(L/K), (Units.map (infAdeleAut K σ).toMonoidHom y).val :=
        map_prod (Units.coeHom (InfiniteAdeleRing L)) _ _
      rw [h1, Finset.prod_apply]; rfl
    have hrhs_val : (Units.map (infAdeleIncl K L).toMonoidHom u).val w =
        infCompletionIncl K w (hw_below.symm ▸ u.val v) := by
      change infCompletionIncl K w (u.val (w.comap (algebraMap K L))) = _
      congr 1
      have h1 : ∀ (v' : InfinitePlace K) (h : v' = v), u.val v' = h.symm ▸ u.val v := by
        rintro _ rfl; rfl
      exact h1 _ hw_below
    rw [hprod_val, hrhs_val] at hval
    rw [← hval, map_prod]
  have hre_u : (InfinitePlace.Completion.extensionEmbedding v (u.val v)).re =
      (eW (infCompletionIncl K w (hw_below.symm ▸ u.val v))).re := by
    have hcast : ∀ (v' : InfinitePlace K) (hv' : v' = v)
        (g : v'.Completion →+* w.Completion)
        (hcomp : eW.comp g = InfinitePlace.Completion.extensionEmbedding v' ∨
          eW.comp g = (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding v')),
        (InfinitePlace.Completion.extensionEmbedding v (u.val v)).re =
          (eW (g (hv'.symm ▸ u.val v))).re := by
      intro v' hv' g hcomp
      subst hv'
      rcases hcomp with hEq | hConj
      · exact (congrArg Complex.re (RingHom.congr_fun hEq (u.val v'))).symm
      · have h1 := congrArg Complex.re (RingHom.congr_fun hConj (u.val v'))
        simpa [Complex.conj_re] using h1.symm
    exact hcast (w.comap (algebraMap K L)) hw_below (infCompletionIncl K w)
      (extensionEmbedding_comp_infCompletionIncl K w)
  rw [hre_u, hprod_eq_u, hprod_C, Complex.ofReal_re]
  exact Finset.prod_pos fun x _ ↦ sq_pos_of_ne_zero (norm_ne_zero_iff.2 (hf_ne x.out⁻¹))

/-- **Exact cyclic cardinality of `H²(Gal(L / K), C_L)`:** for every cyclic finite Galois
extension `L / K` of number fields, `H²(Gal(L / K), C_L)` is finite of cardinality `[L : K]`. -/
theorem card_H2_ideleClassModule_eq_finrank_of_isCyclic [hcyc : IsCyclic Gal(L/K)] :
    Finite (ideleClassModule K L).H2 ∧
      Nat.card (ideleClassModule K L).H2 = Module.finrank K L := by
  classical
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  obtain ⟨χ, hχ⟩ := exists_isProGalois_ker_of_isCyclic (K := K) (L := L) hcyc
  obtain ⟨σ₀, hσ₀⟩ := hcyc.exists_generator
  -- Helper: real place `v` of `K` ramifies in `L` iff some complex conjugation at `v` is non-trivial under `χ`.
  have hram_iff (v : InfinitePlace K) (hv : v.IsReal) :
      (∃ w : InfinitePlace L, w.comap (algebraMap K L) = v ∧ w.IsComplex) ↔
        ∃ (c : Gal(Ω/K)) (j : Ω →+* ℂ),
          (∀ y : Ω, j (c • y) = star (j y)) ∧
          j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) ∧
          χ.1 c ≠ 0 := by
    constructor
    · rintro ⟨w, hw, hwc⟩
      let j : Ω →+* ℂ := lift Ω w.embedding
      have hjL_comp : j.comp (algebraMap L Ω) = w.embedding := lift_comp_algebraMap Ω w.embedding
      have hjL (y : L) : j (algebraMap L Ω y) = w.embedding y := RingHom.congr_fun hjL_comp y
      have hjK : j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) := by
        have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) =
            InfinitePlace.mk (Complex.ofRealHom.comp (realEmbOf hv)) := by
          rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, hw, ofReal_comp_realEmbOf hv,
            InfinitePlace.mk_embedding]
        ext r
        change j (algebraMap L Ω (algebraMap K L r)) = (realEmbOf hv r : ℂ)
        rw [hjL]
        rcases InfinitePlace.mk_eq_iff.1 hmk with h1 | h1
        · exact RingHom.congr_fun h1 r
        · have hr : star (w.embedding (algebraMap K L r)) = (realEmbOf hv r : ℂ) := RingHom.congr_fun h1 r
          have hr' := congrArg star hr
          rw [star_star, Complex.star_def, Complex.conj_ofReal] at hr'
          exact hr'
      have h_agree : j.comp (algebraMap K Ω) = (star j).comp (algebraMap K Ω) := by
        ext r
        have h1 : j (algebraMap K Ω r) = (realEmbOf hv r : ℂ) := RingHom.congr_fun hjK r
        change j (algebraMap K Ω r) = star (j (algebraMap K Ω r))
        rw [h1, Complex.star_def, Complex.conj_ofReal]
      obtain ⟨c, hc⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Gal(Ω/K) (K := K) j (star j) h_agree
      refine ⟨c, j, hc, hjK, ?_⟩
      intro h0
      have hc_ker : c ∈ QZChar.ker χ := h0
      have hfix_eq : QZChar.ker χ = fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) :=
        (eq_fixingSubgroup_of_isProGalois (Γ := Gal(Ω/K)) (L := L)).1
      have hc_fix (y : L) : c • algebraMap L Ω y = algebraMap L Ω y :=
        (hfix_eq ▸ hc_ker) ⟨algebraMap L Ω y, y, rfl⟩
      have hw_real : w.IsReal := InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (by
        ext y
        change star (w.embedding y) = w.embedding y
        rw [← hjL y]
        change (star j) (algebraMap L Ω y) = j (algebraMap L Ω y)
        rw [← hc, hc_fix y]))
      exact (InfinitePlace.not_isReal_iff_isComplex.2 hwc) hw_real
    · rintro ⟨c, j, hj, hjK, hχc⟩
      let w : InfinitePlace L := InfinitePlace.mk (j.comp (algebraMap L Ω))
      have hw_below : w.comap (algebraMap K L) = v := by
        rw [InfinitePlace.comap_mk]
        have hEq : (j.comp (algebraMap L Ω)).comp (algebraMap K L) =
            Complex.ofRealHom.comp (realEmbOf hv) := by
          ext r; exact RingHom.congr_fun hjK r
        rw [hEq, ofReal_comp_realEmbOf hv, InfinitePlace.mk_embedding]
      refine ⟨w, hw_below, ?_⟩
      rw [← InfinitePlace.not_isReal_iff_isComplex]
      intro hw_real
      have hreal_j : ComplexEmbedding.IsReal (j.comp (algebraMap L Ω)) := by
        have hmk : InfinitePlace.mk (j.comp (algebraMap L Ω)) = InfinitePlace.mk w.embedding :=
          (InfinitePlace.mk_embedding w).symm
        rcases InfinitePlace.mk_eq_iff.1 hmk with h1 | h1
        · rw [h1]; exact InfinitePlace.isReal_iff.1 hw_real
        · rw [ComplexEmbedding.isReal_iff]; ext y
          have hy : star (j (algebraMap L Ω y)) = w.embedding y := RingHom.congr_fun h1 y
          have hrw : star (w.embedding y) = w.embedding y :=
            RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw_real)) y
          change star (j (algebraMap L Ω y)) = j (algebraMap L Ω y)
          rw [hy, ← hrw, ← hy, star_star]
      have hc_fix : c ∈ fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) := by
        rintro ⟨_, y, rfl⟩
        exact j.injective ((hj (algebraMap L Ω y)).trans
          (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal_j) y))
      have hfix_eq : QZChar.ker χ = fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) :=
        (eq_fixingSubgroup_of_isProGalois (Γ := Gal(Ω/K)) (L := L)).1
      have hc_mem : c ∈ QZChar.ker χ := hfix_eq.symm ▸ hc_fix
      exact hχc hc_mem
  -- Sign homomorphism at each real ramified place of `K`.
  have h2_mul : Multiplicative.ofAdd (QZ.ofZMod 2 (1 : ZMod 2)) *
      Multiplicative.ofAdd (QZ.ofZMod 2 (1 : ZMod 2)) = 1 := by
    rw [← ofAdd_add, ← map_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_zero, ofAdd_zero]
  let realSignAt (v : InfinitePlace K) (hv : v.IsReal) :
      (InfiniteAdeleRing K)ˣ →* Multiplicative QZ :=
    { toFun := fun a ↦
        if 0 < (InfinitePlace.Completion.extensionEmbedding v (a.val v)).re then 1
        else Multiplicative.ofAdd (QZ.ofZMod 2 1)
      map_one' := by
        have h1 : (InfinitePlace.Completion.extensionEmbedding v ((1 : (InfiniteAdeleRing K)ˣ).val v)).re = 1 := by
          change (InfinitePlace.Completion.extensionEmbedding v 1).re = 1
          simp
        rw [h1, ite_eq_left zero_lt_one]
      map_mul' := fun a₁ a₂ ↦ by
        have him (a : (InfiniteAdeleRing K)ˣ) :
            (InfinitePlace.Completion.extensionEmbedding v (a.val v)).im = 0 := by
          have hconj : (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding v) =
              InfinitePlace.Completion.extensionEmbedding v := by
            apply DFunLike.ext'
            exact AbsoluteValue.Completion.ext
              (Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous)
              (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous fun t ↦ by
                rw [RingHom.comp_apply, InfinitePlace.Completion.extensionEmbedding_coe]
                exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)) t.ofAbs
          exact Complex.conj_eq_iff_im.1 (RingHom.congr_fun hconj (a.val v))
        have hne (a : (InfiniteAdeleRing K)ˣ) :
            (InfinitePlace.Completion.extensionEmbedding v (a.val v)).re ≠ 0 := fun h0 ↦
          (map_ne_zero (InfinitePlace.Completion.extensionEmbedding v)).2
            (left_ne_zero_of_mul_eq_one (congrFun a.val_inv v)) (Complex.ext h0 (him a))
        have hre : (InfinitePlace.Completion.extensionEmbedding v ((a₁ * a₂).val v)).re =
            (InfinitePlace.Completion.extensionEmbedding v (a₁.val v)).re *
            (InfinitePlace.Completion.extensionEmbedding v (a₂.val v)).re := by
          change (InfinitePlace.Completion.extensionEmbedding v (a₁.val v * a₂.val v)).re = _
          rw [map_mul, Complex.mul_re, him a₁, him a₂, mul_zero, sub_zero]
        rw [hre]
        rcases lt_or_gt_of_ne (hne a₁) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (hne a₂) with h2 | h2
        · rw [ite_eq_left (mul_pos_of_neg_of_neg h1 h2), ite_eq_right (not_lt_of_gt h1),
            ite_eq_right (not_lt_of_gt h2), h2_mul]
        · rw [ite_eq_right (not_lt_of_gt (mul_neg_of_neg_of_pos h1 h2)),
            ite_eq_right (not_lt_of_gt h1), ite_eq_left h2, mul_one]
        · rw [ite_eq_right (not_lt_of_gt (mul_neg_of_pos_of_neg h1 h2)),
            ite_eq_left h1, ite_eq_right (not_lt_of_gt h2), one_mul]
        · rw [ite_eq_left (mul_pos h1 h2), ite_eq_left h1, ite_eq_left h2, mul_one] }
  let isRamReal (v : InfinitePlace K) : Prop :=
    ∃ (hv : v.IsReal) (w : InfinitePlace L), w.comap (algebraMap K L) = v ∧ w.IsComplex
  let ψInf : (InfiniteAdeleRing K)ˣ →* Multiplicative QZ :=
    { toFun := fun a ↦ ∏ v : InfinitePlace K, if h : isRamReal v then realSignAt v h.choose a else 1
      map_one' := Finset.prod_eq_one fun v _ ↦ by split_ifs <;> simp
      map_mul' := fun a₁ a₂ ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        split_ifs
        · exact map_mul _ a₁ a₂
        · exact (mul_one 1).symm }
  let ψFull : IdeleGroup (𝓞 K) K →* Multiplicative QZ :=
    ((abelianLift χ).comp ((artinMap Gal(Ω/K)).comp
        (Units.map (MonoidHom.snd (InfiniteAdeleRing K) (𝔸f K))))) *
      (ψInf.comp (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (𝔸f K))))
  -- `ψFull` kills principal ideles by `abelianLift_artinMap_principalIdele_eq_sign`!
  have hψFull_princ (x : Kˣ) : ψFull (IdeleGroup.unitEmbedding (𝓞 K) K x) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    change (abelianLift χ (artinMap Gal(Ω/K) (principalIdele x))).toAdd +
        (ψInf (Units.map (MonoidHom.fst _ _) (IdeleGroup.unitEmbedding (𝓞 K) K x))).toAdd = 0
    rw [abelianLift_artinMap_principalIdele_eq_sign K χ x]
    have hinf_eq : (ψInf (Units.map (MonoidHom.fst _ _) (IdeleGroup.unitEmbedding (𝓞 K) K x))).toAdd =
        ∑ v : InfinitePlace K,
          if ∃ (hv : v.IsReal), (realEmbOf hv x.val < 0) ∧
              ∃ (c : Gal(Ω/K)) (j : Ω →+* ℂ),
                (∀ y : Ω, j (c • y) = star (j y)) ∧
                j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) ∧
                χ.1 c ≠ 0
          then QZ.ofZMod 2 1 else 0 := by
      dsimp only [ψInf, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [toAdd_prod]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hr : isRamReal v
      · rw [dite_eq_left hr]
        have hv : v.IsReal := hr.choose
        have hre : (InfinitePlace.Completion.extensionEmbedding v
            ((Units.map (MonoidHom.fst _ _) (IdeleGroup.unitEmbedding (𝓞 K) K x)).val v)).re =
            realEmbOf hv x.val := by
          change (InfinitePlace.Completion.extensionEmbedding v (algebraMap K v.Completion x.val)).re = _
          rw [show algebraMap K v.Completion x.val = (WithAbs.toAbs v.1 x.val : v.Completion) from rfl,
            InfinitePlace.Completion.extensionEmbedding_coe]
          change (v.embedding x.val).re = realEmbOf hv x.val
          have h1 := RingHom.congr_fun (ofReal_comp_realEmbOf hv) x.val
          change (realEmbOf hv x.val : ℂ) = v.embedding x.val at h1
          rw [← h1, Complex.ofReal_re]
        change (if 0 < (InfinitePlace.Completion.extensionEmbedding v _).re then (1 : Multiplicative QZ)
            else Multiplicative.ofAdd (QZ.ofZMod 2 1)).toAdd = _
        rw [hre]
        have hne : realEmbOf hv x.val ≠ 0 :=
          map_ne_zero_of_mem_nonZeroDivisors _ (realEmbOf hv).injective
            (mem_nonZeroDivisors_of_ne_zero x.ne_zero)
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · rw [ite_eq_right (not_lt_of_gt hneg),
            ite_eq_left ⟨hv, hneg, (hram_iff v hv).1 hr.choose_spec⟩]
          rfl
        · rw [ite_eq_left hpos, ite_eq_right (fun ⟨_, h, _⟩ ↦ not_lt_of_gt hpos h)]
          rfl
      · rw [dite_eq_right hr]
        have hnot : ¬∃ (hv : v.IsReal), (realEmbOf hv x.val < 0) ∧
            ∃ (c : Gal(Ω/K)) (j : Ω →+* ℂ),
              (∀ y : Ω, j (c • y) = star (j y)) ∧
              j.comp (algebraMap K Ω) = Complex.ofRealHom.comp (realEmbOf hv) ∧
              χ.1 c ≠ 0 := by
          rintro ⟨hv, _, hconj⟩
          exact hr ⟨hv, (hram_iff v hv).2 hconj⟩
        rw [ite_eq_right hnot]
        rfl
    rw [hinf_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← map_add, h11, map_zero]
    · exact add_zero 0
  let ψBar : IdeleClassGroup (𝓞 K) K →* Multiplicative QZ :=
    QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 K) K) ψFull fun _ ⟨x, hx⟩ ↦
      hx ▸ hψFull_princ x
  -- `ψBar.range = (abelianLift χ).range`, which has exact cardinality `[L : K]`!
  have hrange_eq : ψBar.range = (abelianLift χ).range := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ c
      change abelianLift χ (artinMap Gal(Ω/K) _) * ψInf _ ∈ (abelianLift χ).range
      refine Subgroup.mul_mem _ ⟨_, rfl⟩ ?_
      dsimp only [ψInf, MonoidHom.coe_mk, OneHom.coe_mk]
      refine Subgroup.prod_mem _ fun v _ ↦ ?_
      by_cases hr : isRamReal v
      · rw [dite_eq_left hr]
        dsimp only [realSignAt, MonoidHom.coe_mk, OneHom.coe_mk]
        split_ifs
        · exact Subgroup.one_mem _
        · obtain ⟨c₀, j₀, hj₀, _, hχc₀⟩ := (hram_iff v hr.choose).1 hr.choose_spec
          have h2 : 2 • χ.1 c₀ = 0 := (two_nsmul _).trans
            (map_mul_eq_one (QZChar.toHom χ) (IsComplexConj.mul_self (K := K) ⟨j₀, hj₀⟩))
          have hχ_half : χ.1 c₀ = QZ.ofZMod 2 1 := by
            rcases Fin.exists_fin_two.mp (QZ.exists_ofZMod h2) with h0 | h1
            · exact absurd (h0.symm.trans (map_zero _)) hχc₀
            · exact h1.symm
          exact ⟨QuotientGroup.mk c₀, by
            change Multiplicative.ofAdd (χ.1 c₀) = Multiplicative.ofAdd (QZ.ofZMod 2 1)
            rw [hχ_half]⟩
      · rw [dite_eq_right hr]; exact Subgroup.one_mem _
    · rintro _ ⟨t, rfl⟩
      obtain ⟨aFin, haFin⟩ := artinMap_surjective Gal(Ω/K) t
      refine ⟨QuotientGroup.mk (MulEquiv.prodUnits.symm (1, aFin)), ?_⟩
      change abelianLift χ (artinMap Gal(Ω/K) aFin) * ψInf 1 = abelianLift χ t
      rw [map_one, mul_one, haFin]
  have hcard_range : Finite ψBar.range ∧ Nat.card ψBar.range = Module.finrank K L := by
    let f := (abelianLift χ).comp (artinMap Gal(Ω/K))
    have hf_range : f.range = (abelianLift χ).range := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (artinMap_surjective Gal(Ω/K)), Subgroup.map_top]
    have hf_card : Nat.card f.range = Module.finrank K L := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
      exact index_ker_abelianLift_comp_artinMap χ
    have hcard_eq : Nat.card ψBar.range = Module.finrank K L := by
      rw [hrange_eq, ← hf_range, hf_card]
    have hfin : Finite ψBar.range :=
      Nat.finite_of_card_ne_zero (hcard_eq.symm ▸ Module.finrank_pos.ne')
    exact ⟨hfin, hcard_eq⟩
  -- Identify `ψBar.ker` with the Galois norm image inside `H⁰(Gal(L/K), C_L) ≃ C_K`!
  let ρC : Representation ℤ Gal(L/K) (DiscreteIdeleClassGroup L) := (ideleClassModule K L).ρ
  let inclH0 : Additive (IdeleClassGroup (𝓞 K) K) →+ ρC.invariants :=
    { toFun := fun x ↦ ⟨Additive.ofMul (ideleClassIncl K L (Additive.toMul x)), fun σ ↦
        (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
          (ideleClassAut_ideleClassIncl K σ (Additive.toMul x))⟩
      map_zero' := Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
        (map_one (ideleClassIncl K L)))
      map_add' := fun x y ↦ Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
        (map_mul (ideleClassIncl K L) (Additive.toMul x) (Additive.toMul y))) }
  have hinclH0_bij : Bijective inclH0 := by
    constructor
    · intro x y h
      exact (Additive.toMul (α := IdeleClassGroup (𝓞 K) K)).injective
        (ideleClassIncl_injective K (congrArg (fun z : ρC.invariants ↦
          Additive.toMul (α := IdeleClassGroup (𝓞 L) L) z.1) h))
    · intro c
      obtain ⟨c₀, hc₀⟩ := ideleClassIncl_surjective_H0 K c
      exact ⟨Additive.ofMul c₀, Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective hc₀)⟩
  let eH0 : Additive (IdeleClassGroup (𝓞 K) K) ≃+ ρC.invariants :=
    AddEquiv.ofBijective inclH0 hinclH0_bij
  -- Helper: norm on `C_L` lifts to product of `fullIdeleAut`.
  have hnorm_iff (c : IdeleClassGroup (𝓞 K) K) :
      ψBar c = 1 ↔ eH0 (Additive.ofMul c) ∈ (DiscreteModule.normHomRep ρC).range := by
    constructor
    · intro hc1
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ c
      -- Pick `x₁ : Kˣ` with the same signs at all real embeddings of `K` as `a.val.1`.
      let ε (φ : K →+* ℝ) : ℝ :=
        if 0 < (InfinitePlace.Completion.extensionEmbedding
            (InfinitePlace.mk (Complex.ofRealHom.comp φ))
            (a.val.1 (InfinitePlace.mk (Complex.ofRealHom.comp φ)))).re then 1 else -1
      obtain ⟨x₁, hx₁⟩ := exists_real_sign K ε (fun φ ↦ by dsimp only [ε]; split_ifs <;> simp)
      let a' : IdeleGroup (𝓞 K) K := a * (IdeleGroup.unitEmbedding (𝓞 K) K x₁)⁻¹
      have ha'_mk : QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 K) K) a' =
          QuotientGroup.mk a := by
        have hpr : QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 K) K)
            (IdeleGroup.unitEmbedding (𝓞 K) K x₁) = 1 :=
          (QuotientGroup.eq_one_iff _).2 (show IdeleGroup.unitEmbedding (𝓞 K) K x₁ ∈
            IdeleGroup.principalSubgroup (𝓞 K) K from ⟨x₁, rfl⟩)
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hpr, inv_one, mul_one]
      have ha'_pos (v : InfinitePlace K) (hv : v.IsReal) :
          0 < (InfinitePlace.Completion.extensionEmbedding v (a'.val.1 v)).re := by
        let φ : K →+* ℝ := realEmbOf hv
        have hv_eq : InfinitePlace.mk (Complex.ofRealHom.comp φ) = v := by
          rw [ofReal_comp_realEmbOf hv, InfinitePlace.mk_embedding]
        have him (z : v.Completion) : (InfinitePlace.Completion.extensionEmbedding v z).im = 0 := by
          have hconj : (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding v) =
              InfinitePlace.Completion.extensionEmbedding v := by
            apply DFunLike.ext'
            exact AbsoluteValue.Completion.ext
              (Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous)
              (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous fun t ↦ by
                rw [RingHom.comp_apply, InfinitePlace.Completion.extensionEmbedding_coe]
                exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)) t.ofAbs
          exact Complex.conj_eq_iff_im.1 (RingHom.congr_fun hconj z)
        have hre_x₁ : (InfinitePlace.Completion.extensionEmbedding v
            ((IdeleGroup.unitEmbedding (𝓞 K) K x₁).val.1 v)).re = φ x₁.val := by
          change (InfinitePlace.Completion.extensionEmbedding v (algebraMap K v.Completion x₁.val)).re = _
          rw [show algebraMap K v.Completion x₁.val = (WithAbs.toAbs v.1 x₁.val : v.Completion) from rfl,
            InfinitePlace.Completion.extensionEmbedding_coe]
          change (v.embedding x₁.val).re = φ x₁.val
          have h1 := RingHom.congr_fun (ofReal_comp_realEmbOf hv) x₁.val
          change (φ x₁.val : ℂ) = v.embedding x₁.val at h1
          rw [← h1, Complex.ofReal_re]
        have hre_a' : (InfinitePlace.Completion.extensionEmbedding v (a'.val.1 v)).re =
            (InfinitePlace.Completion.extensionEmbedding v (a.val.1 v)).re * (φ x₁.val)⁻¹ := by
          have hval : a'.val.1 v = a.val.1 v * ((IdeleGroup.unitEmbedding (𝓞 K) K x₁).val.1 v)⁻¹ := by
            change (a * (IdeleGroup.unitEmbedding (𝓞 K) K x₁)⁻¹).val.1 v = _
            rw [Units.val_mul, Prod.fst_mul, Pi.mul_apply]
            congr 1
            have hinv := congrFun (congrArg Prod.fst (IdeleGroup.unitEmbedding (𝓞 K) K x₁).val_inv) v
            exact eq_inv_of_mul_eq_one_right hinv
          have hφ0 : φ x₁.val ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ φ.injective
            (mem_nonZeroDivisors_of_ne_zero x₁.ne_zero)
          have hcx : InfinitePlace.Completion.extensionEmbedding v
              ((IdeleGroup.unitEmbedding (𝓞 K) K x₁).val.1 v) = (φ x₁.val : ℂ) :=
            Complex.ext hre_x₁ (him _)
          have hca : InfinitePlace.Completion.extensionEmbedding v (a.val.1 v) =
              ((InfinitePlace.Completion.extensionEmbedding v (a.val.1 v)).re : ℂ) :=
            Complex.ext rfl (him _)
          conv_lhs =>
            rw [hval, map_mul, map_inv₀, hcx, hca, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
              Complex.ofReal_re]
        rw [hre_a']
        have ha_ne : (InfinitePlace.Completion.extensionEmbedding v (a.val.1 v)).re ≠ 0 := fun h0 ↦
          (map_ne_zero (InfinitePlace.Completion.extensionEmbedding v)).2
            (left_ne_zero_of_mul_eq_one (congrFun (congrArg Prod.fst a.val_inv) v)) (Complex.ext h0 (him _))
        have hx₁_sign := hx₁ φ
        dsimp only [ε] at hx₁_sign
        have hcast : ∀ (u : InfinitePlace K), u = v →
            (InfinitePlace.Completion.extensionEmbedding u (a.val.1 u)).re =
              (InfinitePlace.Completion.extensionEmbedding v (a.val.1 v)).re := by
          rintro _ rfl; rfl
        rw [hcast _ hv_eq] at hx₁_sign
        rcases lt_or_gt_of_ne ha_ne with hneg | hpos
        · rw [ite_eq_right (not_lt_of_gt hneg)] at hx₁_sign
          exact mul_pos_of_neg_of_neg hneg (inv_lt_zero.2 (by linarith))
        · rw [ite_eq_left hpos] at hx₁_sign
          exact mul_pos hpos (inv_pos.2 (by linarith))
      -- Since `a'` is positive at all real places, `ψInf a'Inf = 1`, so `abelianLift χ (artinMap a'Fin) = 1`!
      have hψInf1 : ψInf (Units.map (MonoidHom.fst _ _) a') = 1 := by
        dsimp only [ψInf, MonoidHom.coe_mk, OneHom.coe_mk]
        refine Finset.prod_eq_one fun v _ ↦ ?_
        by_cases hr : isRamReal v
        · rw [dite_eq_left hr]
          exact ite_eq_left (ha'_pos v hr.choose)
        · rw [dite_eq_right hr]
      have hart1 : abelianLift χ (artinMap Gal(Ω/K) (Units.map (MonoidHom.snd _ _) a')) = 1 := by
        have h1 : ψFull a' = 1 := by
          change ψBar (QuotientGroup.mk a') = 1
          rw [ha'_mk]; exact hc1
        change abelianLift χ (artinMap Gal(Ω/K) (Units.map (MonoidHom.snd _ _) a')) *
            ψInf (Units.map (MonoidHom.fst _ _) a') = 1 at h1
        rwa [hψInf1, mul_one] at h1
      obtain ⟨x₂, yFin, hx₂_pos, ha'Fin⟩ := (abelianLift_artinMap_eq_one_iff χ _).1 hart1
      let a'' : IdeleGroup (𝓞 K) K := a' * (IdeleGroup.unitEmbedding (𝓞 K) K x₂)⁻¹
      have ha''_mk : QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 K) K) a'' =
          QuotientGroup.mk a := by
        have hpr : QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 K) K)
            (IdeleGroup.unitEmbedding (𝓞 K) K x₂) = 1 :=
          (QuotientGroup.eq_one_iff _).2 (show IdeleGroup.unitEmbedding (𝓞 K) K x₂ ∈
            IdeleGroup.principalSubgroup (𝓞 K) K from ⟨x₂, rfl⟩)
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hpr, inv_one, mul_one, ha'_mk]
      have ha''_pos (v : InfinitePlace K) (hv : v.IsReal) :
          0 < (InfinitePlace.Completion.extensionEmbedding v ((Units.map (MonoidHom.fst _ _) a'').val v)).re := by
        let φ : K →+* ℝ := realEmbOf hv
        have him (z : v.Completion) : (InfinitePlace.Completion.extensionEmbedding v z).im = 0 := by
          have hconj : (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding v) =
              InfinitePlace.Completion.extensionEmbedding v := by
            apply DFunLike.ext'
            exact AbsoluteValue.Completion.ext
              (Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous)
              (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous fun t ↦ by
                rw [RingHom.comp_apply, InfinitePlace.Completion.extensionEmbedding_coe]
                exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)) t.ofAbs
          exact Complex.conj_eq_iff_im.1 (RingHom.congr_fun hconj z)
        have hre_x₂ : (InfinitePlace.Completion.extensionEmbedding v
            ((IdeleGroup.unitEmbedding (𝓞 K) K x₂).val.1 v)).re = φ x₂.val := by
          change (InfinitePlace.Completion.extensionEmbedding v (algebraMap K v.Completion x₂.val)).re = _
          rw [show algebraMap K v.Completion x₂.val = (WithAbs.toAbs v.1 x₂.val : v.Completion) from rfl,
            InfinitePlace.Completion.extensionEmbedding_coe]
          change (v.embedding x₂.val).re = φ x₂.val
          have h1 := RingHom.congr_fun (ofReal_comp_realEmbOf hv) x₂.val
          change (φ x₂.val : ℂ) = v.embedding x₂.val at h1
          rw [← h1, Complex.ofReal_re]
        have hval : a''.val.1 v = a'.val.1 v * ((IdeleGroup.unitEmbedding (𝓞 K) K x₂).val.1 v)⁻¹ := by
          change (a' * (IdeleGroup.unitEmbedding (𝓞 K) K x₂)⁻¹).val.1 v = _
          rw [Units.val_mul, Prod.fst_mul, Pi.mul_apply]
          congr 1
          have hinv := congrFun (congrArg Prod.fst (IdeleGroup.unitEmbedding (𝓞 K) K x₂).val_inv) v
          exact eq_inv_of_mul_eq_one_right hinv
        have hcx : InfinitePlace.Completion.extensionEmbedding v
            ((IdeleGroup.unitEmbedding (𝓞 K) K x₂).val.1 v) = (φ x₂.val : ℂ) :=
          Complex.ext hre_x₂ (him _)
        have hca : InfinitePlace.Completion.extensionEmbedding v (a'.val.1 v) =
            ((InfinitePlace.Completion.extensionEmbedding v (a'.val.1 v)).re : ℂ) :=
          Complex.ext rfl (him _)
        change 0 < (InfinitePlace.Completion.extensionEmbedding v (a''.val.1 v)).re
        rw [hval, map_mul, map_inv₀, hcx, hca, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          Complex.ofReal_re]
        exact mul_pos (ha'_pos v hv) (inv_pos.2 (hx₂_pos φ))
      obtain ⟨yInf, hyInf⟩ := exists_infAdeleNorm_eq_of_pos K (L := L) (Units.map (MonoidHom.fst _ _) a'') ha''_pos
      let y : IdeleGroup (𝓞 L) L := MulEquiv.prodUnits.symm (yInf, yFin)
      refine ⟨Additive.ofMul (QuotientGroup.mk y), Subtype.ext ?_⟩
      apply (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
      have hsum_eq : Additive.toMul (α := IdeleClassGroup (𝓞 L) L)
          (DiscreteModule.normHomRep ρC (Additive.ofMul (QuotientGroup.mk y))).1 =
          QuotientGroup.mk (∏ σ : Gal(L/K), fullIdeleAut K σ y) := by
        change Additive.toMul (α := IdeleClassGroup (𝓞 L) L)
          (∑ σ : Gal(L/K), Additive.ofMul (ideleClassAut K σ (QuotientGroup.mk y))) = _
        rw [toMul_sum]
        exact (map_prod (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 L) L))
          (fun σ : Gal(L/K) ↦ fullIdeleAut K σ y) Finset.univ).symm
      rw [hsum_eq]
      change QuotientGroup.mk (∏ σ : Gal(L/K), fullIdeleAut K σ y) =
        ideleClassIncl K L (QuotientGroup.mk a)
      rw [← ha''_mk]
      apply congrArg QuotientGroup.mk
      apply Units.ext
      apply Prod.ext
      · have h1 := congrArg Units.val hyInf
        have h2 : (∏ σ : Gal(L/K), fullIdeleAut K σ y).val.1 =
            (∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom yInf).val := by
          have hL : (∏ σ : Gal(L/K), fullIdeleAut K σ y).val =
              ∏ σ : Gal(L/K), (fullIdeleAut K σ y).val :=
            map_prod (Units.coeHom (InfiniteAdeleRing L × 𝔸f L)) _ _
          have hR : (∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom yInf).val =
              ∏ σ : Gal(L/K), (Units.map (infAdeleAut K σ).toMonoidHom yInf).val :=
            map_prod (Units.coeHom (InfiniteAdeleRing L)) _ _
          rw [hL, hR, Prod.fst_prod]; rfl
        exact h2.trans h1
      · have hfin_eq : Units.map (MonoidHom.snd _ _) a'' = Units.map (adeleNorm K L) yFin := by
          change Units.map (MonoidHom.snd _ _) (a' * (IdeleGroup.unitEmbedding (𝓞 K) K x₂)⁻¹) = _
          rw [map_mul, map_inv, ha'Fin]
          change principalIdele x₂ * Units.map (adeleNorm K L) yFin * (principalIdele x₂)⁻¹ = _
          rw [mul_comm (principalIdele x₂), mul_assoc, mul_inv_cancel, mul_one]
        have h1 := congrArg Units.val (prod_unitsMap_adeleMap_eq_finAdeleIncl_adeleNorm K yFin)
        have h2 : (∏ σ : Gal(L/K), fullIdeleAut K σ y).val.2 =
            (∏ σ : Gal(L/K), Units.map (adeleMap σ.toRingHom).toMonoidHom yFin).val := by
          have hL : (∏ σ : Gal(L/K), fullIdeleAut K σ y).val =
              ∏ σ : Gal(L/K), (fullIdeleAut K σ y).val :=
            map_prod (Units.coeHom (InfiniteAdeleRing L × 𝔸f L)) _ _
          have hR : (∏ σ : Gal(L/K), Units.map (adeleMap σ.toRingHom).toMonoidHom yFin).val =
              ∏ σ : Gal(L/K), (Units.map (adeleMap σ.toRingHom).toMonoidHom yFin).val :=
            map_prod (Units.coeHom (𝔸f L)) _ _
          rw [hL, hR, Prod.snd_prod]; rfl
        rw [h2, h1, ← hfin_eq]
        rfl
    · rintro ⟨m, hm⟩
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup (𝓞 L) L)
        (Additive.toMul (α := IdeleClassGroup (𝓞 L) L) m)
      -- Let `aN := ∏ σ, fullIdeleAut K σ y`; it is `Gal(L/K)`-invariant, hence `fullIdeleIncl K L a₀`.
      let aN : IdeleGroup (𝓞 L) L := ∏ σ : Gal(L/K), fullIdeleAut K σ y
      have haN_inv : ∀ σ : Gal(L/K), (fullIdeleModule K L).ρ σ (Additive.ofMul aN) = Additive.ofMul aN := by
        intro σ
        apply (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective
        change fullIdeleAut K σ (∏ τ : Gal(L/K), fullIdeleAut K τ y) = ∏ τ : Gal(L/K), fullIdeleAut K τ y
        rw [map_prod]
        refine Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
        change fullIdeleAut K σ (fullIdeleAut K τ y) = fullIdeleAut K (σ * τ) y
        rw [fullIdeleAut_mul]; rfl
      obtain ⟨a₀, ha₀⟩ := fullIdeleIncl_surjective_H0 K ⟨Additive.ofMul aN, haN_inv⟩
      have hc_eq : c = QuotientGroup.mk a₀ := by
        apply ideleClassIncl_injective K (L := L)
        have h1 := congrArg (fun z : ρC.invariants ↦
          Additive.toMul (α := IdeleClassGroup (𝓞 L) L) z.1) hm
        have hsum_L : Additive.toMul (α := IdeleClassGroup (𝓞 L) L)
            (DiscreteModule.normHomRep ρC m).1 =
            ∏ σ : Gal(L/K), ideleClassAut K σ (Additive.toMul (α := IdeleClassGroup (𝓞 L) L) m) := by
          change Additive.toMul (α := IdeleClassGroup (𝓞 L) L)
            (∑ σ : Gal(L/K), (Additive.ofMul (ideleClassAut K σ
              (Additive.toMul (α := IdeleClassGroup (𝓞 L) L) m)) : Additive (IdeleClassGroup (𝓞 L) L))) = _
          rw [toMul_sum]; rfl
        have h2 : (∏ σ : Gal(L/K), ideleClassAut K σ
            (Additive.toMul (α := IdeleClassGroup (𝓞 L) L) m)) = QuotientGroup.mk aN := by
          symm
          change (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 L) L))
            (∏ σ : Gal(L/K), fullIdeleAut K σ y) = _
          rw [map_prod]
          refine Finset.prod_congr rfl fun σ _ ↦ ?_
          rw [← hy]; rfl
        have h3 : ideleClassIncl K L c = QuotientGroup.mk aN :=
          h1.symm.trans (hsum_L.trans h2)
        rw [h3]
        change QuotientGroup.mk aN = QuotientGroup.mk (fullIdeleIncl K L a₀)
        rw [ha₀]; rfl
      rw [hc_eq]
      change abelianLift χ (artinMap Gal(Ω/K) (Units.map (MonoidHom.snd _ _) a₀)) *
          ψInf (Units.map (MonoidHom.fst _ _) a₀) = 1
      have hfin_a₀ : Units.map (MonoidHom.snd _ _) a₀ =
          Units.map (adeleNorm K L) (Units.map (MonoidHom.snd _ _) y) := by
        apply Units.ext
        apply Subtype.ext; funext v
        obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
        change a₀.val.2 v = adeleNorm K L y.val.2 v
        apply (locMap (algebraMap K L) hw).injective
        rw [← adeleMap_apply (algebraMap K L) hw, ← adeleMap_apply (algebraMap K L) hw]
        have h2 := congrArg (fun z : IdeleGroup (𝓞 L) L ↦ z.val.2 w) ha₀
        change finAdeleIncl K L a₀.val.2 w = aN.val.2 w at h2
        change finAdeleIncl K L a₀.val.2 w = finAdeleIncl K L (adeleNorm K L y.val.2) w
        rw [h2]
        have hprod : aN.val.2 = ∏ σ : Gal(L/K), adeleMap σ.toRingHom y.val.2 := by
          have hL : aN.val = ∏ σ : Gal(L/K), (fullIdeleAut K σ y).val :=
            map_prod (Units.coeHom (InfiniteAdeleRing L × 𝔸f L)) _ _
          rw [hL, Prod.snd_prod]; rfl
        rw [hprod, prod_adeleMap_eq_finAdeleIncl_adeleNorm K y.val.2]
      have hinf_a₀ : ∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom
            (Units.map (MonoidHom.fst _ _) y) =
          Units.map (infAdeleIncl K L).toMonoidHom (Units.map (MonoidHom.fst _ _) a₀) := by
        apply Units.ext
        have h1 := congrArg (fun z : IdeleGroup (𝓞 L) L ↦ z.val.1) ha₀
        change infAdeleIncl K L a₀.val.1 = aN.val.1 at h1
        have hprod : (∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom
            (Units.map (MonoidHom.fst _ _) y)).val = aN.val.1 := by
          have hL : aN.val = ∏ σ : Gal(L/K), (fullIdeleAut K σ y).val :=
            map_prod (Units.coeHom (InfiniteAdeleRing L × 𝔸f L)) _ _
          have hR : (∏ σ : Gal(L/K), Units.map (infAdeleAut K σ).toMonoidHom
              (Units.map (MonoidHom.fst _ _) y)).val =
              ∏ σ : Gal(L/K), (Units.map (infAdeleAut K σ).toMonoidHom
                (Units.map (MonoidHom.fst _ _) y)).val :=
            map_prod (Units.coeHom (InfiniteAdeleRing L)) _ _
          rw [hL, hR, Prod.fst_prod]; rfl
        exact hprod.trans h1.symm
      rw [hfin_a₀, abelianLift_artinMap_adeleNorm, one_mul]
      dsimp only [ψInf, MonoidHom.coe_mk, OneHom.coe_mk]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      by_cases hr : isRamReal v
      · rw [dite_eq_left hr]
        obtain ⟨w, hw_below, hwc⟩ := hr.choose_spec
        exact ite_eq_left (pos_of_infAdeleNorm_eq K _ _ hinf_a₀ hr.choose hw_below hwc)
      · rw [dite_eq_right hr]
  -- Combine with `card_H2_eq_card_quotient_norm_of_isCyclic`!
  let ψLin : ρC.invariants →ₗ[ℤ] Additive (Multiplicative QZ) :=
    (ψBar.toAdditive.comp eH0.symm.toAddMonoidHom).toIntLinearMap
  have hker_eq : LinearMap.ker ψLin = (DiscreteModule.normHomRep ρC).range := by
    ext z
    obtain ⟨c, rfl⟩ := eH0.surjective z
    rw [LinearMap.mem_ker]
    change ψBar (Additive.toMul (eH0.symm (eH0 c))) = 1 ↔ _
    rw [eH0.symm_apply_apply]
    exact hnorm_iff (Additive.toMul c)
  have eQ : (ρC.invariants ⧸ (DiscreteModule.normHomRep ρC).range) ≃ₗ[ℤ]
      LinearMap.range ψLin :=
    (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans ψLin.quotKerEquivRange
  have eR : LinearMap.range ψLin ≃ ψBar.range :=
    { toFun := fun y ↦ ⟨Multiplicative.ofAdd (Additive.toMul y.1).toAdd, by
        obtain ⟨z, hz⟩ := y.2
        refine ⟨Additive.toMul (eH0.symm z), ?_⟩
        exact hz⟩
      invFun := fun y ↦ ⟨Additive.ofMul y.1, by
        obtain ⟨c, hc⟩ := y.2
        refine ⟨eH0 (Additive.ofMul c), ?_⟩
        change Additive.ofMul (ψBar (Additive.toMul (eH0.symm (eH0 (Additive.ofMul c))))) =
          Additive.ofMul y.1
        rw [eH0.symm_apply_apply]
        exact congrArg Additive.ofMul hc⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard_H2 : Nat.card (ideleClassModule K L).H2 = Module.finrank K L := by
    refine (DiscreteModule.card_H2_eq_card_quotient_norm_of_isCyclic ρC hσ₀).trans ?_
    rw [Nat.card_congr (eQ.toEquiv.trans eR)]
    exact hcard_range.2
  have hfin_H2 : Finite (ideleClassModule K L).H2 :=
    Nat.finite_of_card_ne_zero (hcard_H2.symm ▸ Module.finrank_pos.ne')
  exact ⟨hfin_H2, hcard_H2⟩

private def equivH2OfDiscreteModule {R G₁ G₂ : Type} [CommRing R]
    [Group G₁] [TopologicalSpace G₁] [DiscreteTopology G₁]
    [Group G₂] [TopologicalSpace G₂] [DiscreteTopology G₂]
    (M₁ : DiscreteModule R G₁) (M₂ : DiscreteModule R G₂)
    (eG : G₁ ≃* G₂) (f : M₁.V → M₂.V) (g : M₂.V → M₁.V)
    (hfg : LeftInverse g f) (hgf : RightInverse g f)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (r : R) x, f (r • x) = r • f x)
    (heq : ∀ γ x, f (M₁.ρ γ x) = M₂.ρ (eG γ) (f x)) : M₁.H2 ≃ M₂.H2 :=
  let eV : M₁.V ≃ₗ[R] M₂.V :=
    { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf,
      map_add' := hf_add, map_smul' := hf_smul }
  { toFun := pairMapH2 (ρ := M₁.ρ) (ρ' := M₂.ρ)
      ⟨eG.symm.toMonoidHom, continuous_of_discreteTopology⟩ eV.toLinearMap fun g₂ x ↦ by
        change f (M₁.ρ (eG.symm g₂) x) = M₂.ρ g₂ (f x)
        rw [heq, eG.apply_symm_apply]
    invFun := pairMapH2 (ρ := M₂.ρ) (ρ' := M₁.ρ)
      ⟨eG.toMonoidHom, continuous_of_discreteTopology⟩ eV.symm.toLinearMap fun g₁ y ↦ by
        apply hfg.injective
        change f (g (M₂.ρ (eG g₁) y)) = f (M₁.ρ g₁ (g y))
        rw [hgf, heq, hgf]
    left_inv := fun α ↦ by
      induction α using Submodule.Quotient.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨g₁, g₂⟩
      change g (f (z.1 (eG.symm (eG g₁), eG.symm (eG g₂)))) = z.1 (g₁, g₂)
      rw [hfg, eG.symm_apply_apply, eG.symm_apply_apply]
    right_inv := fun β ↦ by
      induction β using Submodule.Quotient.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨g₁, g₂⟩
      change f (g (z.1 (eG (eG.symm g₁), eG (eG.symm g₂)))) = z.1 (g₁, g₂)
      rw [hgf, eG.apply_symm_apply, eG.apply_symm_apply] }

set_option maxHeartbeats 600000 in
private lemma ideleClass_pStep_card (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {p : ℕ} [Fact p.Prime] (P : Sylow p Gal(L/K))
    (H : Subgroup P.toSubgroup) (N : Subgroup H) [hN_norm : N.Normal] (hN_idx : N.index = p) :
    IsTrivialH1 (((ideleClassModule K L).restrictTo P.toSubgroup).restrictTo H |>.restrictTo N).ρ ∧
      Finite (((ideleClassModule K L).restrictTo P.toSubgroup).restrictTo H |>.fixedModule
        ⟨⟨N, isOpen_discrete _⟩, inferInstance⟩).H2 ∧
      Nat.card (((ideleClassModule K L).restrictTo P.toSubgroup).restrictTo H |>.fixedModule
        ⟨⟨N, isOpen_discrete _⟩, inferInstance⟩).H2 ≤ p := by
  classical
  let H' : Subgroup Gal(L/K) := H.map P.toSubgroup.subtype
  let M : IntermediateField K L := IntermediateField.fixedField H'
  have hH_fix : M.fixingSubgroup = H' := IntermediateField.fixingSubgroup_fixedField H'
  let eH : Gal(L/M) ≃* H :=
    (M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hH_fix)).trans
      (Subgroup.equivMapOfInjective H P.toSubgroup.subtype P.toSubgroup.subtype_injective).symm
  let NM : Subgroup Gal(L/M) := N.map eH.symm.toMonoidHom
  have hNM_norm : NM.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    obtain ⟨n₀, hn₀, rfl⟩ := hn
    refine ⟨eH g * n₀ * (eH g)⁻¹, hN_norm.conj_mem n₀ hn₀ (eH g), ?_⟩
    simp [map_mul, map_inv]
  let E : IntermediateField M L := IntermediateField.fixedField NM
  let : Algebra K E := ((algebraMap M E).comp (algebraMap K M)).toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' rfl
  have hN_fix : E.fixingSubgroup = NM := IntermediateField.fixingSubgroup_fixedField NM
  let eN : Gal(L/E) ≃* N :=
    (E.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hN_fix)).trans
      (Subgroup.equivMapOfInjective N eH.symm.toMonoidHom eH.symm.injective).symm
  have heH_val (g : Gal(L/M)) : (eH g).1.1 = g.restrictScalars K := by
    have h1 : (Subgroup.equivMapOfInjective H P.toSubgroup.subtype P.toSubgroup.subtype_injective (eH g)).1 =
        g.restrictScalars K := by
      change ((Subgroup.equivMapOfInjective H P.toSubgroup.subtype P.toSubgroup.subtype_injective)
        ((Subgroup.equivMapOfInjective H P.toSubgroup.subtype P.toSubgroup.subtype_injective).symm _)).1 = _
      rw [MulEquiv.apply_symm_apply]; rfl
    exact h1
  have heN_val (g : Gal(L/E)) : (eN g).1.1.1 = g.restrictScalars K := by
    have h1 : eH.symm (eN g).1 = g.restrictScalars M := by
      change ((Subgroup.equivMapOfInjective N eH.symm.toMonoidHom eH.symm.injective)
        ((Subgroup.equivMapOfInjective N eH.symm.toMonoidHom eH.symm.injective).symm _)).1 = _
      rw [MulEquiv.apply_symm_apply]; rfl
    have h2 := heH_val (eH.symm (eN g).1)
    rw [eH.apply_symm_apply, h1] at h2
    exact h2
  have hH1_N : IsTrivialH1 (((ideleClassModule K L).restrictTo P.toSubgroup).restrictTo H |>.restrictTo N).ρ := by
    intro f
    let fFun : Gal(L/E) → (ideleClassModule E L).V := fun g ↦ f.1 (eN g)
    let fE : Z1 (ideleClassModule E L).ρ :=
      ⟨fFun, continuous_of_discreteTopology, fun g₁ g₂ ↦ by
        have hcoc : f.1 (eN (g₁ * g₂)) = f.1 (eN g₁) + (ideleClassModule K L).ρ (eN g₁).1.1.1 (f.1 (eN g₂)) := by
          rw [map_mul]; exact f.2.2 (eN g₁) (eN g₂)
        have hact : (ideleClassModule K L).ρ (eN g₁).1.1.1 (f.1 (eN g₂)) =
            (ideleClassModule E L).ρ g₁ (fFun g₂) := by
          rw [heN_val g₁]; rfl
        exact hcoc.trans (congrArg (f.1 (eN g₁) + ·) hact)⟩
    obtain ⟨m, hm⟩ := isTrivialH1_ideleClassModule E fE
    refine ⟨m, fun n ↦ ?_⟩
    have h1 : fFun (eN.symm n) = (ideleClassModule E L).ρ (eN.symm n) m - m := hm (eN.symm n)
    have hf_eq : fFun (eN.symm n) = f.1 n := by dsimp only [fFun]; rw [eN.apply_symm_apply]
    have hval : (eN (eN.symm n)).1.1.1 = (eN.symm n).restrictScalars K := heN_val (eN.symm n)
    rw [eN.apply_symm_apply] at hval
    have hact : (ideleClassModule E L).ρ (eN.symm n) m = (ideleClassModule K L).ρ n.1.1.1 m := by
      rw [hval]; rfl
    exact hf_eq.symm.trans (h1.trans (congrArg (· - m) hact))
  have hNormEM : Normal M E := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro σ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    intro ⟨g, hg⟩
    have hconj : σ⁻¹ * g * σ ∈ NM := by simpa [mul_assoc] using hNM_norm.conj_mem g hg σ⁻¹
    have hfix : (σ⁻¹ * g * σ) x = x := hx ⟨σ⁻¹ * g * σ, hconj⟩
    have h2 := congrArg σ hfix
    simpa [AlgEquiv.mul_apply] using h2
  have hGalEM : IsGalois M E := ⟨⟩
  let resEM : H →* Gal(E/M) := (AlgEquiv.restrictNormalHom E).comp eH.symm.toMonoidHom
  have hresEM_surj : Surjective resEM :=
    (AlgEquiv.restrictNormalHom_surjective L).comp eH.symm.surjective
  have hresEM_ker : resEM.ker = N := by
    ext h
    change (eH.symm h).restrictNormal E = 1 ↔ h ∈ N
    rw [AlgEquiv.ext_iff]
    constructor
    · intro h1
      have hfix : eH.symm h ∈ E.fixingSubgroup := fun x ↦
        (AlgEquiv.restrictNormal_commutes (eH.symm h) E x).symm.trans (congrArg Subtype.val (h1 x))
      rw [hN_fix] at hfix
      obtain ⟨n, hn, hnh⟩ := hfix
      rwa [eH.symm.injective hnh.symm]
    · intro hn x
      exact Subtype.ext ((AlgEquiv.restrictNormal_commutes (eH.symm h) E x).trans (x.2 ⟨_, h, hn, rfl⟩))
  let qEquiv : (H ⧸ N) ≃* Gal(E/M) :=
    (QuotientGroup.quotientMulEquivOfEq hresEM_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective resEM hresEM_surj)
  have hcard_EM : Nat.card Gal(E/M) = p := (Nat.card_congr qEquiv.toEquiv).symm.trans hN_idx
  have hfinrank_EM : Module.finrank M E = p := (IsGalois.card_aut_eq_finrank M E).symm.trans hcard_EM
  have hCycEM : IsCyclic Gal(E/M) := isCyclic_of_prime_card hcard_EM
  have hME := card_H2_ideleClassModule_eq_finrank_of_isCyclic M (L := E)
  let QMod := (((ideleClassModule K L).restrictTo P.toSubgroup).restrictTo H).fixedModule
    ⟨⟨N, isOpen_discrete _⟩, inferInstance⟩
  let inclQ : (ideleClassModule M E).V →+ QMod.V :=
    { toFun := fun x ↦ ⟨Additive.ofMul (ideleClassIncl E L (Additive.toMul x)), fun n ↦ by
        change (ideleClassModule K L).ρ n.1.1.1 (Additive.ofMul (ideleClassIncl E L (Additive.toMul x))) = _
        have hval : n.1.1.1 = (eN.symm n).restrictScalars K := by
          have := heN_val (eN.symm n); rwa [eN.apply_symm_apply] at this
        rw [hval]
        exact (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
          (ideleClassAut_ideleClassIncl E (eN.symm n) (Additive.toMul x))⟩
      map_zero' := Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
        (map_one (ideleClassIncl E L)))
      map_add' := fun x y ↦ Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
        (map_mul (ideleClassIncl E L) (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) x)
          (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) y))) }
  have hinclQ_bij : Bijective inclQ := by
    constructor
    · intro x y h
      exact (Additive.toMul (α := IdeleClassGroup (𝓞 E) E)).injective
        (ideleClassIncl_injective E (congrArg (fun z : QMod.V ↦
          Additive.toMul (α := IdeleClassGroup (𝓞 L) L) z.1) h))
    · rintro ⟨c, hc⟩
      obtain ⟨c₀, hc₀⟩ := ideleClassIncl_surjective_H0 E (L := L) ⟨c, fun σ ↦ by
        have h1 := hc (eN σ)
        change (ideleClassModule K L).ρ (eN σ).1.1.1 c = c at h1
        rw [heN_val σ] at h1
        exact h1⟩
      exact ⟨Additive.ofMul c₀, Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective hc₀)⟩
  let eV : (ideleClassModule M E).V ≃+ QMod.V := AddEquiv.ofBijective inclQ hinclQ_bij
  have heV_equiv (τ : Gal(E/M)) (x : (ideleClassModule M E).V) :
      eV ((ideleClassModule M E).ρ τ x) = QMod.ρ (qEquiv.symm τ) (eV x) := by
    obtain ⟨h, rfl⟩ := hresEM_surj τ
    have hq_eq : qEquiv.symm (resEM h) = (h : H ⧸ N) := by
      apply qEquiv.injective
      rw [qEquiv.apply_symm_apply]
      rfl
    refine Eq.trans ?_ (congrArg (fun q ↦ QMod.ρ q (eV x)) hq_eq.symm)
    apply Subtype.ext
    apply (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
    have hcomm (y : E) : algebraMap E L (resEM h y) = (eH.symm h) (algebraMap E L y) :=
      AlgEquiv.restrictNormal_commutes (eH.symm h) E y
    have hval : h.1.1 = (eH.symm h).restrictScalars K := by
      have := heH_val (eH.symm h); rwa [eH.apply_symm_apply] at this
    change ideleClassIncl E L (ideleClassAut M (resEM h) (Additive.toMul x)) =
      ideleClassAut K h.1.1 (ideleClassIncl E L (Additive.toMul x))
    rw [hval]
    exact ideleClassIncl_ideleClassAut M E L (resEM h) (eH.symm h) hcomm (Additive.toMul x)
  let : DiscreteTopology (H ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let eH2 : (ideleClassModule M E).H2 ≃ QMod.H2 :=
    equivH2OfDiscreteModule (ideleClassModule M E) QMod qEquiv.symm eV eV.symm
      eV.left_inv eV.right_inv (fun x y ↦ map_add eV x y) (fun r x ↦ map_zsmul eV r x) heV_equiv
  have : Finite (ideleClassModule M E).H2 := hME.1
  exact ⟨hH1_N, Finite.of_equiv _ eH2, (Nat.card_congr eH2).symm.trans_le (by rw [hME.2, hfinrank_EM])⟩

/-- **General cardinality upper bound for `H²(Gal(L / K), C_L)`:** for every finite Galois
extension `L / K` of number fields, `H²(Gal(L / K), C_L)` is finite of cardinality `≤ [L : K]`. -/
theorem finite_and_card_H2_ideleClassModule_le :
    Finite (ideleClassModule K L).H2 ∧
      Nat.card (ideleClassModule K L).H2 ≤ Module.finrank K L := by
  classical
  have hfin_gal : Fintype.card Gal(L/K) = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K L
  rw [← hfin_gal]
  refine DiscreteModule.finite_and_card_H2_le_of_sylow (ideleClassModule K L) fun p hp P ↦ ?_
  have hP_card : Fintype.card P = Nat.card P := Nat.card_eq_fintype_card.symm
  rw [← hP_card]
  exact DiscreteModule.finite_and_card_H2_le_of_pGroup
    ((ideleClassModule K L).restrictTo P.toSubgroup) P.isPGroup fun H N _ hN_idx ↦
      ideleClass_pStep_card K P H N hN_idx

end IdeleClassCard

/-! ## Section 4: General Hasse reciprocity for arbitrary finite Galois extensions -/

section GeneralHasseReciprocity

set_option maxHeartbeats 400000

section TowerInflation

variable (K M : Type) {L : Type} [Field K] [NumberField K] [Field M] [NumberField M]
  [Field L] [NumberField L] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
  [IsGalois K M] [IsGalois K L]

/-- Canonical restriction homomorphism `Gal(L / K) →ₜ* Gal(M / K)` for a Galois tower
`K ⊆ M ⊆ L`. -/
def galTowerSurj (L : Type) [Field L] [NumberField L] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] [IsGalois K L] :
    Gal(L/K) →ₜ* Gal(M/K) where
  toFun σ := σ.restrictNormal M
  map_one' := map_one (AlgEquiv.restrictNormalHom M)
  map_mul' _ _ := map_mul (AlgEquiv.restrictNormalHom M) _ _
  continuous_toFun := continuous_of_discreteTopology

/-- Canonical restriction `infDecompGal K w →ₜ* infDecompGal K (w.comap (algebraMap M L))` for a
Galois tower `K ⊆ M ⊆ L` and an infinite place `w` of `L`. -/
def infDecompGalTowerSurj (w : InfinitePlace L) :
    infDecompGal K w →ₜ* infDecompGal K (w.comap (algebraMap M L)) where
  toFun σ := ⟨σ.1.restrictNormal M, by
    change (w.comap (algebraMap M L)).comap (σ.1.restrictNormal M).toRingHom = w.comap (algebraMap M L)
    rw [← InfinitePlace.comap_comp]
    have hcomp : (algebraMap M L).comp (σ.1.restrictNormal M).toRingHom =
        σ.1.toRingHom.comp (algebraMap M L) := by
      ext x; exact AlgEquiv.restrictNormal_commutes σ.1 M x
    rw [hcomp, InfinitePlace.comap_comp, σ.2]⟩
  map_one' := Subtype.ext (map_one (AlgEquiv.restrictNormalHom M))
  map_mul' _ _ := Subtype.ext (map_mul (AlgEquiv.restrictNormalHom M) _ _)
  continuous_toFun := continuous_of_discreteTopology

omit [NumberField M] [IsGalois K L] in
lemma infCompletionIncl_equivariant (w : InfinitePlace L) (σ : infDecompGal K w)
    (x : (w.comap (algebraMap M L)).Completion) :
    infCompletionIncl M w (infCompletionHom K (infDecompGalTowerSurj K M w σ) x) =
      infCompletionHom K σ (infCompletionIncl M w x) := by
  have hEq : (infCompletionIncl M w).comp (infCompletionHom K (infDecompGalTowerSurj K M w σ)) =
      (infCompletionHom K σ).comp (infCompletionIncl M w) := by
    apply DFunLike.ext'
    exact AbsoluteValue.Completion.ext
      ((continuous_infCompletionIncl M w).comp (continuous_infCompletionHom K _))
      ((continuous_infCompletionHom K σ).comp (continuous_infCompletionIncl M w)) fun t ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, infCompletionHom_coe, infCompletionIncl_coe,
          infCompletionIncl_coe, infCompletionHom_coe]
        congr 1; apply (WithAbs.equiv w.1).injective
        exact AlgEquiv.restrictNormal_commutes σ.1 M t.ofAbs
  exact RingHom.congr_fun hEq x

/-- **Tower inflation compatibility for `localInfInv`:** for a Galois tower `K ⊆ M ⊆ L` and an
infinite place `w` of `L`, inflating a class from `w.comap (algebraMap M L)` to `w` preserves
`localInfInv`. -/
theorem localInfInv_inf_tower (w : InfinitePlace L)
    (α : (infCompletionUnitsModule K (w.comap (algebraMap M L))).H2) :
    localInfInv K w
        (pairMapH2 (ρ := (infCompletionUnitsModule K (w.comap (algebraMap M L))).ρ)
          (ρ' := (infCompletionUnitsModule K w).ρ)
          (infDecompGalTowerSurj K M w)
          (Units.map (infCompletionIncl M w).toMonoidHom).toAdditive.toIntLinearMap
          (fun σ x ↦ by
            apply (Additive.toMul (α := w.Completionˣ)).injective
            apply Units.ext
            exact infCompletionIncl_equivariant K M w σ (Additive.toMul x).val) α) =
      localInfInv K (w.comap (algebraMap M L)) α := by
  classical
  let u := w.comap (algebraMap M L)
  have hu_below : u.comap (algebraMap K M) = w.comap (algebraMap K L) := by
    rw [← InfinitePlace.comap_comp]
    congr 1; ext x; exact (IsScalarTower.algebraMap_apply K M L x).symm
  by_cases hu : u.IsComplex ∧ (u.comap (algebraMap K M)).IsReal
  · -- `u` is complex above real `v`, so `w` is also complex above real `v`!
    have hwc : w.IsComplex := by
      rw [← InfinitePlace.not_isReal_iff_isComplex]
      intro hwr
      have hur : u.IsReal := by
        have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap M L)) = u := by
          conv_rhs => change w.comap (algebraMap M L); rw [← InfinitePlace.mk_embedding w]
          exact (InfinitePlace.comap_mk _ _).symm
        rw [← hmk, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
        ext x
        exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hwr))
          (algebraMap M L x)
      exact InfinitePlace.not_isReal_iff_isComplex.2 hu.1 hur
    have hwv : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal := ⟨hwc, hu_below ▸ hu.2⟩
    obtain ⟨cU, hcU_ne, hcU_all⟩ := exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hu.1 hu.2
    obtain ⟨cW, hcW_ne, hcW_all⟩ := exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwv.1 hwv.2
    have hsurj_cW : infDecompGalTowerSurj K M w cW = cU := by
      apply infDecompGal_eq_of_ne_one K _ hcU_ne
      intro h1
      have hfix (y : M) : cW.1 (algebraMap M L y) = algebraMap M L y := by
        have h2 := AlgEquiv.restrictNormal_commutes cW.1 M y
        have h3 : cW.1.restrictNormal M = 1 := congrArg Subtype.val h1
        rw [h3] at h2; exact h2.symm
      have hur : u.IsReal := by
        have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap M L)) = u := by
          conv_rhs => change w.comap (algebraMap M L); rw [← InfinitePlace.mk_embedding w]
          exact (InfinitePlace.comap_mk _ _).symm
        rw [← hmk, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
        ext y
        change star (w.embedding (algebraMap M L y)) = w.embedding (algebraMap M L y)
        have hstar := RingHom.congr_fun (embedding_comp_eq_star_of_ne_one K hcW_ne) (algebraMap M L y)
        change w.embedding (cW.1 (algebraMap M L y)) = star (w.embedding (algebraMap M L y)) at hstar
        rw [← hstar, hfix y]
      exact InfinitePlace.not_isReal_iff_isComplex.2 hu.1 hur
    -- Write `α` as a cyclic class `(χ_u, x)` using `cyclicClass_surjective_of_isCyclic`.
    have hcU_zpow : ∀ g : infDecompGal K u, g ∈ Subgroup.zpowers cU := fun g ↦ by
      rcases hcU_all g with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    let : Fintype (infDecompGal K (w.comap (algebraMap M L))) := Fintype.ofFinite _
    obtain ⟨x, hx⟩ := DiscreteModule.cyclicClass_surjective_of_isCyclic
      (infCompletionUnitsModule K (w.comap (algebraMap M L))).ρ hcU_zpow α
    rw [← hx]
    set χU : QZChar (infDecompGal K (w.comap (algebraMap M L))) := DiscreteModule.generatorChar hcU_zpow
    let xW : (infCompletionUnitsModule K w).H0 :=
      ⟨Additive.ofMul (Units.map (infCompletionIncl M w).toMonoidHom
          (Additive.toMul (α := (w.comap (algebraMap M L)).Completionˣ) x.1)), fun σ ↦ by
        apply (Additive.toMul (α := w.Completionˣ)).injective; apply Units.ext
        change infCompletionHom K σ (infCompletionIncl M w
            (Additive.toMul (α := (w.comap (algebraMap M L)).Completionˣ) x.1).val) =
          infCompletionIncl M w (Additive.toMul (α := (w.comap (algebraMap M L)).Completionˣ) x.1).val
        rw [← infCompletionIncl_equivariant K M w σ]
        congr 1
        exact congrArg (fun z : (infCompletionUnitsModule K (w.comap (algebraMap M L))).V ↦
          (Additive.toMul (α := (w.comap (algebraMap M L)).Completionˣ) z).val)
          (x.2 (infDecompGalTowerSurj K M w σ))⟩
    have hmap : pairMapH2 (ρ := (infCompletionUnitsModule K (w.comap (algebraMap M L))).ρ)
        (ρ' := (infCompletionUnitsModule K w).ρ)
        (infDecompGalTowerSurj K M w)
        (Units.map (infCompletionIncl M w).toMonoidHom).toAdditive.toIntLinearMap
        (fun σ z ↦ by
          apply (Additive.toMul (α := w.Completionˣ)).injective; apply Units.ext
          exact infCompletionIncl_equivariant K M w σ (Additive.toMul z).val)
        (cyclicClass (infCompletionUnitsModule K (w.comap (algebraMap M L))).ρ χU x) =
        cyclicClass (infCompletionUnitsModule K w).ρ (QZChar.comap (infDecompGalTowerSurj K M w) χU) xW := by
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨g₁, g₂⟩
      let fMap : (infCompletionUnitsModule K (w.comap (algebraMap M L))).V →ₗ[ℤ]
          (infCompletionUnitsModule K w).V :=
        (Units.map (infCompletionIncl M w).toMonoidHom).toAdditive.toIntLinearMap
      change fMap (QZ.carry (χU.1 (infDecompGalTowerSurj K M w g₁)) (χU.1 (infDecompGalTowerSurj K M w g₂)) • x.1) =
        QZ.carry (χU.1 (infDecompGalTowerSurj K M w g₁)) (χU.1 (infDecompGalTowerSurj K M w g₂)) • xW.1
      rw [map_zsmul]; rfl
    refine (congrArg (localInfInv K w) hmap).trans ?_
    refine (localInfInv_cyclicClass K w _ xW).trans
      (Eq.trans ?_ (localInfInv_cyclicClass K (w.comap (algebraMap M L)) χU x).symm)
    rw [dite_eq_left hwv, dite_eq_left hu]
    set gW := Classical.choose (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwv.1 hwv.2)
    set gU := Classical.choose (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hu.1 hu.2)
    have hgW_eq : gW = cW := infDecompGal_eq_of_ne_one K
      (Classical.choose_spec (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwv.1 hwv.2)).1 hcW_ne
    have hgU_eq : gU = cU := infDecompGal_eq_of_ne_one K
      (Classical.choose_spec (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hu.1 hu.2)).1 hcU_ne
    have hχ_eq : (QZChar.comap (infDecompGalTowerSurj K M w) χU).1 gW = χU.1 gU := by
      change χU.1 (infDecompGalTowerSurj K M w gW) = χU.1 gU
      rw [hgW_eq, hgU_eq, hsurj_cW]
    rw [hχ_eq]
    have hre_eq : (InfinitePlace.Completion.extensionEmbedding w
        (Additive.toMul (α := w.Completionˣ) xW.1).val).re =
        (InfinitePlace.Completion.extensionEmbedding (w.comap (algebraMap M L))
          (Additive.toMul (α := (w.comap (algebraMap M L)).Completionˣ) x.1).val).re := by
      change (InfinitePlace.Completion.extensionEmbedding w
        (infCompletionIncl M w (Additive.toMul (α := (w.comap (algebraMap M L)).Completionˣ) x.1).val)).re = _
      rcases extensionEmbedding_comp_infCompletionIncl M w with hEq | hConj
      · exact congrArg Complex.re (RingHom.congr_fun hEq
          (Additive.toMul (α := (w.comap (algebraMap M L)).Completionˣ) x.1).val)
      · have h1 := congrArg Complex.re (RingHom.congr_fun hConj
          (Additive.toMul (α := (w.comap (algebraMap M L)).Completionˣ) x.1).val)
        simpa [Complex.conj_re] using h1
    rw [hre_eq]
  · have : Subsingleton (infDecompGal K (w.comap (algebraMap M L))) :=
      subsingleton_infDecompGal_of_not_ramified K hu
    have : Subsingleton (infCompletionUnitsModule K (w.comap (algebraMap M L))).H2 :=
      DiscreteModule.subsingleton_H2_of_subsingleton (infCompletionUnitsModule K (w.comap (algebraMap M L)))
    have hα0 : α = 0 := Subsingleton.elim α 0
    rw [hα0, map_zero, map_zero, map_zero]

lemma fullIdeleIncl_equivariant (σ : Gal(L/K)) (x : (fullIdeleModule K M).V) :
    (fullIdeleIncl M L).toAdditive.toIntLinearMap ((fullIdeleModule K M).ρ (galTowerSurj K M L σ) x) =
      (fullIdeleModule K L).ρ σ ((fullIdeleIncl M L).toAdditive.toIntLinearMap x) := by
  apply (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective
  apply Units.ext; apply Prod.ext
  · funext w
    have hbelow : (w.comap σ.toRingHom).comap (algebraMap M L) =
        (w.comap (algebraMap M L)).comap (σ.restrictNormal M).toRingHom := by
      rw [← InfinitePlace.comap_comp, ← InfinitePlace.comap_comp]
      congr 1; ext y; exact (AlgEquiv.restrictNormal_commutes σ M y).symm
    change infCompletionIncl M w (infTransferHom K (σ.restrictNormal M) (w.comap (algebraMap M L))
        ((Additive.toMul x).val.1 ((w.comap (algebraMap M L)).comap (σ.restrictNormal M).toRingHom))) =
      infTransferHom K σ w (infCompletionIncl M (w.comap σ.toRingHom)
        ((Additive.toMul x).val.1 ((w.comap σ.toRingHom).comap (algebraMap M L))))
    have haux : ∀ (u : InfinitePlace M) (hu : u = (w.comap (algebraMap M L)).comap (σ.restrictNormal M).toRingHom)
        (g : u.Completion →+* (w.comap σ.toRingHom).Completion) (hg : Continuous g)
        (hgc : ∀ y : WithAbs u.1, g y =
          ((WithAbs.map u.1 (w.comap σ.toRingHom).1 (algebraMap M L) y : _) :
            (w.comap σ.toRingHom).Completion))
        (z : u.Completion),
        infCompletionIncl M w (infTransferHom K (σ.restrictNormal M) (w.comap (algebraMap M L)) (hu ▸ z)) =
        infTransferHom K σ w (g z) := by
      rintro _ rfl g hg hgc z
      have hEq : (infCompletionIncl M w).comp (infTransferHom K (σ.restrictNormal M) (w.comap (algebraMap M L))) =
          (infTransferHom K σ w).comp g := by
        apply DFunLike.ext'
        refine AbsoluteValue.Completion.ext
          ((continuous_infCompletionIncl M w).comp (continuous_infTransferHom K _ _))
          ((continuous_infTransferHom K σ w).comp hg) fun y ↦ ?_
        rw [RingHom.comp_apply, RingHom.comp_apply, infTransferHom_coe,
          infCompletionIncl_coe, hgc, infTransferHom_coe]
        congr 1; apply (WithAbs.equiv w.1).injective
        exact AlgEquiv.restrictNormal_commutes σ M y.ofAbs
      exact RingHom.congr_fun hEq z
    have harg : (Additive.toMul x).val.1 ((w.comap (algebraMap M L)).comap (σ.restrictNormal M).toRingHom) =
        hbelow ▸ (Additive.toMul x).val.1 ((w.comap σ.toRingHom).comap (algebraMap M L)) := by
      have h' : ∀ (u : InfinitePlace M) (h : u = (w.comap (algebraMap M L)).comap (σ.restrictNormal M).toRingHom),
          (Additive.toMul x).val.1 ((w.comap (algebraMap M L)).comap (σ.restrictNormal M).toRingHom) =
            h ▸ (Additive.toMul x).val.1 u := by rintro _ rfl; rfl
      exact h' _ hbelow
    rw [harg]
    exact haux _ hbelow (infCompletionIncl M (w.comap σ.toRingHom))
      (continuous_infCompletionIncl M _) (infCompletionIncl_coe M _) _
  · apply Subtype.ext; funext (w : FinPlace L)
    change finAdeleIncl M L (adeleMap (σ.restrictNormal M).toRingHom (Additive.toMul x).val.2) w =
      adeleMap σ.toRingHom (finAdeleIncl M L (Additive.toMul x).val.2) w
    rw [adeleMap_apply (algebraMap M L) rfl, adeleMap_apply (σ.restrictNormal M).toRingHom rfl,
      adeleMap_apply σ.toRingHom rfl, adeleMap_apply (algebraMap M L) rfl]
    have hbelow : FinPlace.comap (algebraMap M L) (FinPlace.comap σ.toRingHom w) =
        FinPlace.comap (σ.restrictNormal M).toRingHom (FinPlace.comap (algebraMap M L) w) := by
      ext1
      change (w.asIdeal.comap (RingOfIntegers.mapRingHom σ.toRingHom)).comap _ =
        (w.asIdeal.comap _).comap (RingOfIntegers.mapRingHom (σ.restrictNormal M).toRingHom)
      rw [Ideal.comap_comap, Ideal.comap_comap]
      congr 1; ext y; exact (AlgEquiv.restrictNormal_commutes σ M y).symm
    have haux : ∀ (u' : FinPlace M) (hu' : u' = FinPlace.comap (σ.restrictNormal M).toRingHom (w.below M))
        (hl : FinPlace.comap (algebraMap M L) (FinPlace.comap σ.toRingHom w) = u'),
        locMap (algebraMap M L) rfl (locMap (σ.restrictNormal M).toRingHom rfl
          ((Additive.toMul x).val.2 (FinPlace.comap (σ.restrictNormal M).toRingHom (w.below M)))) =
          locMap σ.toRingHom rfl (locMap (algebraMap M L) hl ((Additive.toMul x).val.2 u')) := by
      rintro _ rfl hl
      have hEq : (locMap (algebraMap M L) rfl).comp (locMap (σ.restrictNormal M).toRingHom rfl) =
          (locMap σ.toRingHom rfl).comp (locMap (algebraMap M L) hl) :=
        RingHom.ext <| ((FinPlace.comap (σ.restrictNormal M).toRingHom (w.below M)).denseRange_algebraMap M).eq
          (fun r ↦ by
            change locMap (algebraMap M L) rfl (locMap (σ.restrictNormal M).toRingHom rfl (algebraMap M _ r)) =
              locMap σ.toRingHom rfl (locMap (algebraMap M L) hl (algebraMap M _ r))
            rw [locMap_algebraMap, locMap_algebraMap, locMap_algebraMap, locMap_algebraMap]
            congr 1; exact AlgEquiv.restrictNormal_commutes σ M r)
          ((continuous_locMap _ _).comp (continuous_locMap _ _))
          ((continuous_locMap _ _).comp (continuous_locMap _ _))
      exact RingHom.congr_fun hEq _
    exact haux _ hbelow rfl

/-- **Tower inflation compatibility for `fullIdeleSumInv`:** for any Galois tower `K ⊆ M ⊆ L`,
inflating a class from `H²(Gal(M / K), J_M)` to `H²(Gal(L / K), J_L)` preserves
`fullIdeleSumInv`. -/
theorem fullIdeleSumInv_inf_tower (α : (fullIdeleModule K M).H2) :
    fullIdeleSumInv K L
        (pairMapH2 (ρ := (fullIdeleModule K M).ρ) (ρ' := (fullIdeleModule K L).ρ)
          (galTowerSurj K M L) (fullIdeleIncl M L).toAdditive.toIntLinearMap
          (fullIdeleIncl_equivariant K M) α) =
      fullIdeleSumInv K M α := by
  set αL : (fullIdeleModule K L).H2 :=
    pairMapH2 (ρ := (fullIdeleModule K M).ρ) (ρ' := (fullIdeleModule K L).ρ)
      (galTowerSurj K M L) (fullIdeleIncl M L).toAdditive.toIntLinearMap
      (fullIdeleIncl_equivariant K M) α
  have hfin (v : FinPlace K) : baseFinInv K v αL = baseFinInv K v α := by
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    have hu : (w.below M).below K = v := by
      rw [← hw]
      ext1; change (w.asIdeal.comap _).comap _ = w.asIdeal.comap _
      rw [Ideal.comap_comap]; congr 1; ext x; exact (IsScalarTower.algebraMap_apply K M L x).symm
    rw [baseFinInv_eq_of_below K hw αL, baseFinInv_eq_of_below K hu α]
    have hproj : fullIdeleH2ProjFin K w αL =
        pairMapH2 (ρ := (finCompletionUnitsModule K (w.below M)).ρ)
          (ρ' := (finCompletionUnitsModule K w).ρ)
          (finDecompGalTowerSurj K M w)
          (Units.map (locMap (algebraMap M L) rfl).toMonoidHom).toAdditive.toIntLinearMap
          (fun σ x ↦ by
            apply (Additive.toMul (α := (LocField w)ˣ)).injective; apply Units.ext
            have hEq : (locMap (algebraMap M L) rfl).comp
                  (finCompletionHom K (finDecompGalTowerSurj K M w σ)) =
                (finCompletionHom K σ).comp (locMap (algebraMap M L) rfl) :=
              RingHom.ext <| ((w.below M).denseRange_algebraMap M).eq (fun y ↦ by
                rw [RingHom.comp_apply, RingHom.comp_apply, finCompletionHom_algebraMap,
                  locMap_algebraMap, locMap_algebraMap, finCompletionHom_algebraMap]
                congr 1; exact AlgEquiv.restrictNormal_commutes σ.1 M y)
                ((continuous_locMap _ _).comp (continuous_finCompletionHom K _))
                ((continuous_finCompletionHom K σ).comp (continuous_locMap _ _))
            exact RingHom.congr_fun hEq (Additive.toMul x).val)
          (fullIdeleH2ProjFin K (w.below M) α) := by
      induction α using QuotientAddGroup.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
      apply (Additive.toMul (α := (LocField w)ˣ)).injective; apply Units.ext
      change finAdeleIncl M L (Additive.toMul (z.1 _)).val.2 w = _
      exact adeleMap_apply (algebraMap M L) rfl _
    rw [hproj]
    exact localFinInv_inf_tower K M w (fullIdeleH2ProjFin K (w.below M) α)
  have hinf (v : InfinitePlace K) : baseInfInv K v αL = baseInfInv K v α := by
    obtain ⟨w, hw⟩ := exists_infPlace_above K (L := L) v
    have hu : (w.comap (algebraMap M L)).comap (algebraMap K M) = v := by
      rw [← hw, ← InfinitePlace.comap_comp]
      congr 1; ext x; exact (IsScalarTower.algebraMap_apply K M L x).symm
    rw [baseInfInv_eq_of_comap K hw αL, baseInfInv_eq_of_comap K hu α]
    have hproj : fullIdeleH2ProjInf K w αL =
        pairMapH2 (ρ := (infCompletionUnitsModule K (w.comap (algebraMap M L))).ρ)
          (ρ' := (infCompletionUnitsModule K w).ρ)
          (infDecompGalTowerSurj K M w)
          (Units.map (infCompletionIncl M w).toMonoidHom).toAdditive.toIntLinearMap
          (fun σ x ↦ by
            apply (Additive.toMul (α := w.Completionˣ)).injective; apply Units.ext
            exact infCompletionIncl_equivariant K M w σ (Additive.toMul x).val)
          (fullIdeleH2ProjInf K (w.comap (algebraMap M L)) α) := by
      induction α using QuotientAddGroup.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
      apply (Additive.toMul (α := w.Completionˣ)).injective; apply Units.ext
      rfl
    rw [hproj]
    exact localInfInv_inf_tower K M w (fullIdeleH2ProjInf K (w.comap (algebraMap M L)) α)
  change (∑ v : InfinitePlace K, baseInfInv K v αL) + ∑ᶠ v : FinPlace K, baseFinInv K v αL =
    (∑ v : InfinitePlace K, baseInfInv K v α) + ∑ᶠ v : FinPlace K, baseFinInv K v α
  simp_rw [hinf, hfin]

set_option maxHeartbeats 800000 in
/-- **Reduction of Hasse reciprocity to a cyclic splitting field:** if `α ∈ H²(Gal(L / K), Lˣ)` is
killed by `n > 0` and there exists a cyclic finite Galois extension `M / K` inside `Ω` whose local
degrees at every finite place in the support of `unitsToIdelesH2 K L α` are divisible by `n` (and
which is totally complex if `Even n`), then `fullIdeleSumInv K L (unitsToIdelesH2 K L α) = 0`. -/
lemma fullIdeleSumInv_unitsToIdelesH2_of_cyclic_splitting [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] (α : (globalUnitsModule K L).H2) {n : ℕ} (hn : n • α = 0)
    (M : IntermediateField K Ω) [FiniteDimensional K M] [NumberField M] [IsGalois K M]
    [IsCyclic Gal(M/K)]
    (hfin : ∀ v : FinPlace K, baseFinInv K v (unitsToIdelesH2 K L α) ≠ 0 →
      ∃ u : FinPlace M, u.below K = v ∧ n ∣ Nat.card (finDecompGal K u))
    (hinf : Even n → ∀ u : InfinitePlace M, u.IsComplex) :
    fullIdeleSumInv K L (unitsToIdelesH2 K L α) = 0 := by
  classical
  -- Transport `L` to its image `L₀ = (algebraMap L Ω).fieldRange : IntermediateField K Ω`,
  -- and take the compositum `L' = L₀ ⊔ M : IntermediateField K Ω`!
  let L₀ : IntermediateField K Ω := (IsScalarTower.toAlgHom K L Ω).fieldRange
  let eL : L ≃ₐ[K] L₀ := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L Ω)
  have : FiniteDimensional K L₀ := Module.Finite.equiv eL.toLinearEquiv
  have : IsGalois K L₀ := IsGalois.of_algEquiv eL
  let L' : IntermediateField K Ω := L₀ ⊔ M
  have : FiniteDimensional K L' := by
    obtain ⟨a, ha⟩ := Field.exists_primitive_element K L₀
    obtain ⟨b, hb⟩ := Field.exists_primitive_element K M
    have hL'_eq : L' = IntermediateField.adjoin K ({(a : Ω), (b : Ω)} : Set Ω) := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · intro x hx
          have hx' : (⟨x, hx⟩ : L₀) ∈ IntermediateField.adjoin K ({a} : Set L₀) := by rw [ha]; trivial
          have hle : IntermediateField.adjoin K ({a} : Set L₀) ≤
              (IntermediateField.adjoin K ({(a : Ω), (b : Ω)} : Set Ω)).comap L₀.val :=
            IntermediateField.adjoin_le_iff.2 (by
              rintro _ rfl; exact IntermediateField.subset_adjoin K _ (Set.mem_insert _ _))
          exact hle hx'
        · intro x hx
          have hx' : (⟨x, hx⟩ : M) ∈ IntermediateField.adjoin K ({b} : Set M) := by rw [hb]; trivial
          have hle : IntermediateField.adjoin K ({b} : Set M) ≤
              (IntermediateField.adjoin K ({(a : Ω), (b : Ω)} : Set Ω)).comap M.val :=
            IntermediateField.adjoin_le_iff.2 (by
              rintro _ rfl; exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl))
          exact hle hx'
      · refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (rfl | rfl)
        · exact le_sup_left (a := L₀) (b := M) a.2
        · exact le_sup_right (a := L₀) (b := M) b.2
    rw [hL'_eq]
    have : Finite ({(a : Ω), (b : Ω)} : Set Ω) := Set.toFinite _
    exact IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact Algebra.IsIntegral.isIntegral (R := K) (a : Ω)
      · exact Algebra.IsIntegral.isIntegral (R := K) (b : Ω)
  have : FiniteDimensional ℚ L₀ := Module.Finite.trans K L₀
  have : FiniteDimensional ℚ L' := Module.Finite.trans K L'
  have : NumberField L₀ := ⟨⟩
  have : NumberField L' := ⟨⟩
  have hNormL' : Normal K L' := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro σ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hle : (L₀ ⊔ M : IntermediateField K Ω) ≤ (L₀ ⊔ M : IntermediateField K Ω).comap σ.toAlgHom := by
      refine sup_le ?_ ?_
      · intro z hz
        have hz' : σ z ∈ L₀ :=
          IntermediateField.normal_iff_forall_map_le'.1 (inferInstance : Normal K L₀) σ ⟨z, hz, rfl⟩
        exact le_sup_left (a := L₀) (b := M) hz'
      · intro z hz
        have hz' : σ z ∈ M :=
          IntermediateField.normal_iff_forall_map_le'.1 (inferInstance : Normal K M) σ ⟨z, hz, rfl⟩
        exact le_sup_right (a := L₀) (b := M) hz'
    exact hle hx
  have : IsGalois K L' := ⟨⟩
  let : Algebra L₀ L' := (IntermediateField.inclusion (le_sup_left (a := L₀) (b := M))).toAlgebra
  let : Algebra M L' := (IntermediateField.inclusion (le_sup_right (a := L₀) (b := M))).toAlgebra
  have : IsScalarTower K L₀ L' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K M L' := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra L L' := ((algebraMap L₀ L').comp eL.toAlgHom.toRingHom).toAlgebra
  have : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap K L' r = algebraMap L₀ L' (eL (algebraMap K L r))
    rw [eL.commutes]; rfl
  have : IsGalois M L' := IsGalois.tower_top_of_isGalois K M L'
  -- Inflate `α` from `L` to `L'`!
  let infL_units : (globalUnitsModule K L).H2 →+ (globalUnitsModule K L').H2 :=
    pairMapH2 (ρ := (globalUnitsModule K L).ρ) (ρ' := (globalUnitsModule K L').ρ)
      (galTowerSurj K L L') (Units.map (algebraMap L L').toMonoidHom).toAdditive.toIntLinearMap
      fun σ x ↦ by
        apply (Additive.toMul (α := L'ˣ)).injective; apply Units.ext
        exact AlgEquiv.restrictNormal_commutes σ L (Additive.toMul x).val
  let α' : (globalUnitsModule K L').H2 := infL_units α
  have hα'_tors : n • α' = 0 := by rw [← map_nsmul, hn, map_zero]
  -- `unitsToIdelesH2 K L' α'` is the inflation of `unitsToIdelesH2 K L α`!
  let infL_idele : (fullIdeleModule K L).H2 →+ (fullIdeleModule K L').H2 :=
    pairMapH2 (ρ := (fullIdeleModule K L).ρ) (ρ' := (fullIdeleModule K L').ρ)
      (galTowerSurj K L L') (fullIdeleIncl L L').toAdditive.toIntLinearMap
      (fullIdeleIncl_equivariant K L)
  have hcomm_L : unitsToIdelesH2 K L' α' = infL_idele (unitsToIdelesH2 K L α) := by
    induction α using Submodule.Quotient.induction_on with | H z =>
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
    apply (Additive.toMul (α := IdeleGroup (𝓞 L') L')).injective
    exact (fullIdeleIncl_unitEmbedding L (Additive.toMul (z.1 _))).symm
  -- Step 1: restrict `α'` to `Gal(L' / M)` and show it vanishes in `H²(Gal(L' / M), (L')ˣ)`!
  let resM_units : (globalUnitsModule K L').H2 →+ (globalUnitsModule M L').H2 :=
    pairMapH2 (ρ := (globalUnitsModule K L').ρ) (ρ' := (globalUnitsModule M L').ρ)
      (galTowerIncl K M L') LinearMap.id (fun _ _ ↦ rfl)
  let resM_idele : (fullIdeleModule K L').H2 →+ (fullIdeleModule M L').H2 :=
    pairMapH2 (ρ := (fullIdeleModule K L').ρ) (ρ' := (fullIdeleModule M L').ρ)
      (galTowerIncl K M L') LinearMap.id (fun _ _ ↦ rfl)
  have hresM_zero : resM_units α' = 0 := by
    apply unitsToIdelesH2_injective M (L := L')
    rw [map_zero]
    have hcomm_res : unitsToIdelesH2 M L' (resM_units α') = resM_idele (unitsToIdelesH2 K L' α') := by
      induction α' using Submodule.Quotient.induction_on with | H z => rfl
    rw [hcomm_res]
    refine (fullIdeleH2_eq_zero_iff M _).2 ⟨fun w' ↦ ?_, fun w' ↦ ?_⟩
    · -- Infinite place `w'` of `L'` lying over `u = w'.comap (algebraMap M L')` and `v = u.comap (algebraMap K M)`.
      apply localInfInv_injective M w'
      rw [map_zero]
      have hproj : fullIdeleH2ProjInf M w' (resM_idele (unitsToIdelesH2 K L' α')) =
          pairMapH2 (ρ := (infCompletionUnitsModule K w').ρ) (ρ' := (infCompletionUnitsModule M w').ρ)
            (infDecompGalTowerIncl K M w') LinearMap.id (fun _ _ ↦ rfl)
            (fullIdeleH2ProjInf K w' (unitsToIdelesH2 K L' α')) := by
        induction α' using Submodule.Quotient.induction_on with | H z => rfl
      rw [hproj, localInfInv_res_tower K M w']
      let u := w'.comap (algebraMap M L')
      let v := u.comap (algebraMap K M)
      have hw'_K : w'.comap (algebraMap K L') = v := by
        symm
        change (w'.comap (algebraMap M L')).comap (algebraMap K M) = w'.comap (algebraMap K L')
        rw [← InfinitePlace.comap_comp]
        rfl
      have h2tors : 2 • localInfInv K w' (fullIdeleH2ProjInf K w' (unitsToIdelesH2 K L' α')) = 0 := by
        have hcard_dvd : Nat.card (infDecompGal K w') ∣ 2 := by
          have h1 := card_infDecompGal_eq K w'
          split_ifs at h1 <;> [exact h1 ▸ dvd_rfl; exact h1 ▸ one_dvd 2]
        obtain ⟨m, hm⟩ := hcard_dvd
        rw [hm, mul_comm, mul_smul, ← map_nsmul]
        have hkill : Nat.card (infDecompGal K w') •
            fullIdeleH2ProjInf K w' (unitsToIdelesH2 K L' α') = 0 := by
          let : Fintype (infDecompGal K w') := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          exact DiscreteModule.card_smul_eq_zero_H2 (infCompletionUnitsModule K w') _
        rw [hkill, map_zero, smul_zero]
      have hntors : n • localInfInv K w' (fullIdeleH2ProjInf K w' (unitsToIdelesH2 K L' α')) = 0 := by
        rw [← map_nsmul, ← map_nsmul, ← map_nsmul, hα'_tors, map_zero, map_zero, map_zero]
      by_cases hev : Even n
      · have huc : u.IsComplex := hinf hev u
        by_cases hvr : v.IsReal
        · rw [hw'_K, ite_eq_left ⟨huc, hvr⟩]
          exact h2tors
        · have hvc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hvr
          have : Subsingleton (infDecompGal K w') :=
            subsingleton_infDecompGal_of_below_isComplex K (hw'_K.symm ▸ hvc)
          have : Subsingleton (infCompletionUnitsModule K w').H2 :=
            DiscreteModule.subsingleton_H2_of_subsingleton (infCompletionUnitsModule K w')
          rw [Subsingleton.elim (fullIdeleH2ProjInf K w' _) 0, map_zero, smul_zero]
      · have hodd : Odd n := Nat.not_even_iff_odd.1 hev
        obtain ⟨m, hm⟩ := hodd
        have hzero : localInfInv K w' (fullIdeleH2ProjInf K w' (unitsToIdelesH2 K L' α')) = 0 := by
          have h1 := hntors
          rw [hm, add_smul, one_smul, mul_comm, mul_smul, h2tors, smul_zero, zero_add] at h1
          exact h1
        rw [hzero, smul_zero]
    · -- Finite place `w'` of `L'` lying over `u = w'.below M` and `v = u.below K`.
      apply localFinInv_injective M w'
      rw [map_zero]
      have hproj : fullIdeleH2ProjFin M w' (resM_idele (unitsToIdelesH2 K L' α')) =
          pairMapH2 (ρ := (finCompletionUnitsModule K w').ρ) (ρ' := (finCompletionUnitsModule M w').ρ)
            (finDecompGalTowerIncl K M w') LinearMap.id (fun _ _ ↦ rfl)
            (fullIdeleH2ProjFin K w' (unitsToIdelesH2 K L' α')) := by
        induction α' using Submodule.Quotient.induction_on with | H z => rfl
      rw [hproj, localFinInv_res_tower K M w']
      let u := w'.below M
      let v := u.below K
      have hw'_K : w'.below K = v := by
        ext1; change w'.asIdeal.comap _ = (w'.asIdeal.comap _).comap _
        rw [Ideal.comap_comap]
        rfl
      have hinv_eq : localFinInv K w' (fullIdeleH2ProjFin K w' (unitsToIdelesH2 K L' α')) =
          baseFinInv K v (unitsToIdelesH2 K L α) := by
        rw [← baseFinInv_eq_of_below K hw'_K (unitsToIdelesH2 K L' α'), hcomm_L]
        have hwL' : (w'.below L).below K = v := by
          rw [← hw'_K]
          ext1; change (w'.asIdeal.comap _).comap _ = w'.asIdeal.comap _
          rw [Ideal.comap_comap]
          congr 1; exact RingHom.ext fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply K L L' (x : K)).symm
        rw [baseFinInv_eq_of_below K hw'_K, baseFinInv_eq_of_below K hwL']
        have hprojL : fullIdeleH2ProjFin K w' (infL_idele (unitsToIdelesH2 K L α)) =
            pairMapH2 (ρ := (finCompletionUnitsModule K (w'.below L)).ρ)
              (ρ' := (finCompletionUnitsModule K w').ρ)
              (finDecompGalTowerSurj K L w')
              (Units.map (locMap (algebraMap L L') rfl).toMonoidHom).toAdditive.toIntLinearMap
              (fun σ x ↦ by
                apply (Additive.toMul (α := (LocField w')ˣ)).injective; apply Units.ext
                have hEq : (locMap (algebraMap L L') rfl).comp
                      (finCompletionHom K (finDecompGalTowerSurj K L w' σ)) =
                    (finCompletionHom K σ).comp (locMap (algebraMap L L') rfl) :=
                  RingHom.ext <| ((w'.below L).denseRange_algebraMap L).eq (fun y ↦ by
                    rw [RingHom.comp_apply, RingHom.comp_apply, finCompletionHom_algebraMap,
                      locMap_algebraMap, locMap_algebraMap, finCompletionHom_algebraMap]
                    congr 1; exact AlgEquiv.restrictNormal_commutes σ.1 L y)
                    ((continuous_locMap _ _).comp (continuous_finCompletionHom K _))
                    ((continuous_finCompletionHom K σ).comp (continuous_locMap _ _))
                exact RingHom.congr_fun hEq (Additive.toMul x).val)
              (fullIdeleH2ProjFin K (w'.below L) (unitsToIdelesH2 K L α)) := by
          induction α using QuotientAddGroup.induction_on with | H z =>
          apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
          apply (Additive.toMul (α := (LocField w')ˣ)).injective; apply Units.ext
          change finAdeleIncl L L' (Additive.toMul (α := IdeleGroup (𝓞 L) L)
            (globalUnitsToIdele K L (z.1 (σ₁.1.restrictNormal L, σ₂.1.restrictNormal L)))).val.2 w' = _
          exact adeleMap_apply (algebraMap L L') rfl _
        rw [hprojL]
        exact localFinInv_inf_tower K L w' _
      rw [hinv_eq]
      by_cases h0 : baseFinInv K v (unitsToIdelesH2 K L α) = 0
      · rw [h0, smul_zero]
      · obtain ⟨u₀, hu₀, hdvd⟩ := hfin v h0
        obtain ⟨τ, hτ⟩ := exists_finPlace_comap_eq K (hu₀.symm : u.below K = u₀.below K)
        have hcomap_comp : ∀ (f g : M →+* M) (w : FinPlace M),
            FinPlace.comap (f.comp g) w = FinPlace.comap g (FinPlace.comap f w) := fun f g w ↦ by
          ext1; change w.asIdeal.comap (RingOfIntegers.mapRingHom (f.comp g)) =
            (w.asIdeal.comap (RingOfIntegers.mapRingHom f)).comap (RingOfIntegers.mapRingHom g)
          rw [Ideal.comap_comap]; rfl
        have hcomap_id : ∀ (w : FinPlace M), FinPlace.comap (RingHom.id M) w = w := fun w ↦ by
          ext1; change w.asIdeal.comap (RingHom.id (𝓞 M)) = w.asIdeal; exact Ideal.comap_id _
        have hcard_eq : u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K) =
            Nat.card (finDecompGal K u₀) := by
          rw [← card_finDecompGal_eq K u]
          let conjG : finDecompGal K u ≃* finDecompGal K u₀ :=
            { toFun := fun σ ↦ ⟨τ⁻¹ * σ.1 * τ, by
                rw [← hτ]
                change FinPlace.comap (τ⁻¹.toRingHom.comp (σ.1.toRingHom.comp τ.toRingHom))
                  (FinPlace.comap τ.toRingHom u) = FinPlace.comap τ.toRingHom u
                rw [← hcomap_comp, ← RingHom.comp_assoc,
                  show τ.toRingHom.comp τ⁻¹.toRingHom = RingHom.id M by ext x; simp,
                  RingHom.id_comp, hcomap_comp, σ.2]⟩
              invFun := fun σ ↦ ⟨τ * σ.1 * τ⁻¹, by
                have hu_eq : u = FinPlace.comap τ⁻¹.toRingHom u₀ := by
                  rw [← hτ, ← hcomap_comp,
                    show τ.toRingHom.comp τ⁻¹.toRingHom = RingHom.id M by ext x; simp, hcomap_id]
                rw [hu_eq]
                change FinPlace.comap (τ.toRingHom.comp (σ.1.toRingHom.comp τ⁻¹.toRingHom))
                  (FinPlace.comap τ⁻¹.toRingHom u₀) = FinPlace.comap τ⁻¹.toRingHom u₀
                rw [← hcomap_comp, ← RingHom.comp_assoc,
                  show τ⁻¹.toRingHom.comp τ.toRingHom = RingHom.id M by ext x; simp,
                  RingHom.id_comp, hcomap_comp, σ.2]⟩
              left_inv := fun σ ↦ Subtype.ext (by group)
              right_inv := fun σ ↦ Subtype.ext (by group)
              map_mul' := fun σ₁ σ₂ ↦ Subtype.ext (by
                change τ⁻¹ * (σ₁.1 * σ₂.1) * τ = (τ⁻¹ * σ₁.1 * τ) * (τ⁻¹ * σ₂.1 * τ); group) }
          exact Nat.card_congr conjG.toEquiv
        rw [hcard_eq]
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, mul_comm, mul_smul]
        have hntors : n • baseFinInv K v (unitsToIdelesH2 K L α) = 0 := by
          dsimp only [baseFinInv]
          rw [← map_nsmul, ← map_nsmul, ← map_nsmul, hn, map_zero, map_zero, map_zero]
        rw [hntors, smul_zero]
  -- Step 2: by exactness of inflation-restriction (`H¹(Gal(L'/M), (L')ˣ) = 0`), `α'` comes from `γ ∈ H²(Gal(M/K), Mˣ)`!
  let N : OpenNormalSubgroup Gal(L'/K) :=
    ⟨⟨(galTowerSurj K M L').toMonoidHom.ker, isOpen_discrete _⟩,
      MonoidHom.normal_ker (galTowerSurj K M L').toMonoidHom⟩
  let eN : Gal(L'/M) ≃* N.toSubgroup :=
    { toFun := fun g ↦ ⟨g.restrictScalars K, by
        change (g.restrictScalars K).restrictNormal M = 1
        exact AlgEquiv.ext fun x ↦ (algebraMap M L').injective
          ((AlgEquiv.restrictNormal_commutes (g.restrictScalars K) M x).trans (g.commutes x))⟩
      invFun := fun g ↦
        { g.1.toRingEquiv with
          commutes' := fun x ↦ by
            have h1 : g.1.restrictNormal M = 1 := g.2
            have h2 := AlgEquiv.restrictNormal_commutes g.1 M x
            rw [h1] at h2; exact h2.symm }
      left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl) }
  have hH1_N : IsTrivialH1 ((globalUnitsModule K L').restrictTo N.toSubgroup).ρ := by
    intro f
    let fM : Z1 (globalUnitsModule M L').ρ :=
      ⟨fun g ↦ f.1 (eN g), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
        change f.1 (eN (g₁ * g₂)) = _; rw [map_mul, f.2.2]; rfl⟩
    obtain ⟨m, hm⟩ := isTrivialH1_globalUnitsModule M fM
    refine ⟨m, fun g ↦ ?_⟩
    have h1 := hm (eN.symm g)
    change f.1 (eN (eN.symm g)) = _ at h1
    rw [eN.apply_symm_apply] at h1
    exact h1
  have hresN_zero : (globalUnitsModule K L').resH2 N.toSubgroup α' = 0 := by
    have h1 : (globalUnitsModule K L').resH2 N.toSubgroup α' =
        pairMapH2 (ρ := (globalUnitsModule M L').ρ)
          (ρ' := ((globalUnitsModule K L').restrictTo N.toSubgroup).ρ)
          ⟨eN.symm.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id (fun _ _ ↦ rfl)
          (resM_units α') := by
      induction α' using Submodule.Quotient.induction_on with | H z => rfl
    rw [h1, hresM_zero, map_zero]
  obtain ⟨β, hβ⟩ := (DiscreteModule.exact_infH2_resH2_of_isTrivialH1 (globalUnitsModule K L') N hH1_N α').1
    hresN_zero
  -- Transport `β ∈ H²(Gal(L'/K)/N, ((L')ˣ)^N)` to `γ ∈ H²(Gal(M/K), Mˣ)`!
  let qEquiv : (Gal(L'/K) ⧸ N.toSubgroup) ≃* Gal(M/K) :=
    QuotientGroup.quotientKerEquivOfSurjective (galTowerSurj K M L').toMonoidHom
      (AlgEquiv.restrictNormalHom_surjective L')
  let inclM : (globalUnitsModule K M).V →+ ((globalUnitsModule K L').fixedModule N).V :=
    { toFun := fun x ↦ ⟨Additive.ofMul (Units.map (algebraMap M L').toMonoidHom (Additive.toMul x)), fun g ↦ by
        apply (Additive.toMul (α := L'ˣ)).injective; apply Units.ext
        have h1 : g.1.restrictNormal M = 1 := g.2
        have h2 := AlgEquiv.restrictNormal_commutes g.1 M (Additive.toMul x).val
        rw [h1] at h2; exact h2.symm⟩
      map_zero' := Subtype.ext ((Additive.toMul (α := L'ˣ)).injective
        (map_one (Units.map (algebraMap M L').toMonoidHom)))
      map_add' := fun x y ↦ Subtype.ext ((Additive.toMul (α := L'ˣ)).injective
        (map_mul (Units.map (algebraMap M L').toMonoidHom) (Additive.toMul (α := Mˣ) x)
          (Additive.toMul (α := Mˣ) y))) }
  have hinclM_bij : Bijective inclM := by
    constructor
    · intro x y h
      apply (Additive.toMul (α := Mˣ)).injective; apply Units.ext
      exact (algebraMap M L').injective (congrArg (fun z : ((globalUnitsModule K L').fixedModule N).V ↦
        (Additive.toMul (α := L'ˣ) z.1).val) h)
    · rintro ⟨u, hu⟩
      have hu_fix : ∀ g : Gal(L'/M), g (Additive.toMul (α := L'ˣ) u).val =
          (Additive.toMul (α := L'ˣ) u).val := fun g ↦
        congrArg (fun z : (globalUnitsModule K L').V ↦ (Additive.toMul (α := L'ˣ) z).val) (hu (eN g))
      have hmem : (Additive.toMul (α := L'ˣ) u).val ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L'/M)) :=
        fun g ↦ hu_fix g.1
      rw [IsGalois.fixedField_top] at hmem
      obtain ⟨x, hx⟩ := hmem
      have hx0 : x ≠ 0 := fun h0 ↦ (Additive.toMul (α := L'ˣ) u).ne_zero (hx.symm.trans (h0 ▸ map_zero _))
      refine ⟨Additive.ofMul (Units.mk0 x hx0), Subtype.ext ?_⟩
      apply (Additive.toMul (α := L'ˣ)).injective; apply Units.ext; exact hx
  let eVM : (globalUnitsModule K M).V ≃+ ((globalUnitsModule K L').fixedModule N).V :=
    AddEquiv.ofBijective inclM hinclM_bij
  let : DiscreteTopology (Gal(L'/K) ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  let eH2M : (globalUnitsModule K M).H2 ≃ ((globalUnitsModule K L').fixedModule N).H2 :=
    equivH2OfDiscreteModule (globalUnitsModule K M) ((globalUnitsModule K L').fixedModule N)
      qEquiv.symm eVM eVM.symm eVM.left_inv eVM.right_inv (fun x y ↦ map_add eVM x y)
      (fun r x ↦ map_zsmul eVM r x) fun τ x ↦ by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) L' τ
        have hq_eq : qEquiv.symm (σ.restrictNormal M) = (σ : Gal(L'/K) ⧸ N.toSubgroup) := by
          apply qEquiv.injective; rw [qEquiv.apply_symm_apply]; rfl
        refine Eq.trans ?_ (congrArg (fun q ↦ ((globalUnitsModule K L').fixedModule N).ρ q (eVM x)) hq_eq.symm)
        apply Subtype.ext; apply (Additive.toMul (α := L'ˣ)).injective; apply Units.ext
        exact AlgEquiv.restrictNormal_commutes σ M (Additive.toMul x).val
  let γ : (globalUnitsModule K M).H2 := eH2M.symm β
  -- `α'` equals the inflation of `γ` from `M` to `L'`!
  let infM_units : (globalUnitsModule K M).H2 →+ (globalUnitsModule K L').H2 :=
    pairMapH2 (ρ := (globalUnitsModule K M).ρ) (ρ' := (globalUnitsModule K L').ρ)
      (galTowerSurj K M L') (Units.map (algebraMap M L').toMonoidHom).toAdditive.toIntLinearMap
      fun σ x ↦ by
        apply (Additive.toMul (α := L'ˣ)).injective; apply Units.ext
        exact AlgEquiv.restrictNormal_commutes σ M (Additive.toMul x).val
  have hα'_eq_γ : α' = infM_units γ := by
    rw [← hβ, show β = eH2M γ from (eH2M.apply_symm_apply β).symm]
    induction γ using Submodule.Quotient.induction_on with | H z =>
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
    apply (Additive.toMul (α := L'ˣ)).injective; apply Units.ext
    rfl
  let infM_idele : (fullIdeleModule K M).H2 →+ (fullIdeleModule K L').H2 :=
    pairMapH2 (ρ := (fullIdeleModule K M).ρ) (ρ' := (fullIdeleModule K L').ρ)
      (galTowerSurj K M L') (fullIdeleIncl M L').toAdditive.toIntLinearMap
      (fullIdeleIncl_equivariant K M)
  have hcomm_M : unitsToIdelesH2 K L' (infM_units γ) = infM_idele (unitsToIdelesH2 K M γ) := by
    induction γ using Submodule.Quotient.induction_on with | H z =>
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
    apply (Additive.toMul (α := IdeleGroup (𝓞 L') L')).injective
    exact (fullIdeleIncl_unitEmbedding M (Additive.toMul (z.1 _))).symm
  calc fullIdeleSumInv K L (unitsToIdelesH2 K L α)
      = fullIdeleSumInv K L' (infL_idele (unitsToIdelesH2 K L α)) :=
          (fullIdeleSumInv_inf_tower K L (unitsToIdelesH2 K L α)).symm
    _ = fullIdeleSumInv K L' (unitsToIdelesH2 K L' α') := by rw [hcomm_L]
    _ = fullIdeleSumInv K L' (unitsToIdelesH2 K L' (infM_units γ)) := by rw [hα'_eq_γ]
    _ = fullIdeleSumInv K L' (infM_idele (unitsToIdelesH2 K M γ)) := by rw [hcomm_M]
    _ = fullIdeleSumInv K M (unitsToIdelesH2 K M γ) :=
          fullIdeleSumInv_inf_tower K M (unitsToIdelesH2 K M γ)
    _ = 0 := fullIdeleSumInv_unitsToIdelesH2_of_isCyclic K γ

end TowerInflation

/-! ### Cyclotomic splitting fields and general Hasse reciprocity -/

section CyclotomicSplitting

set_option maxHeartbeats 500000

/-- Elementary lifting-the-exponent upper bound for an odd prime `p`: if `p` is an odd prime and
`x ≥ 2` satisfies `p ∣ x - 1`, then `(x ^ d - 1).factorization p ≤ (x - 1).factorization p + d.factorization p`
for every `d ≥ 1`. -/
private lemma factorization_pow_sub_one_le_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x : ℕ} (hx : 2 ≤ x) (hpx : p ∣ x - 1) :
    ∀ {d : ℕ}, 0 < d →
      (x ^ d - 1).factorization p ≤ (x - 1).factorization p + d.factorization p := by
  have hgeom (y m : ℕ) (hy : 1 ≤ y) : y ^ m - 1 = (y - 1) * ∑ i ∈ Finset.range m, y ^ i := by
    have h1 := geom_sum_mul_add (y - 1) m
    have h2 : y - 1 + 1 = y := Nat.sub_add_cancel hy
    rw [h2] at h1
    have h3 : (y - 1) * (∑ i ∈ Finset.range m, y ^ i) + 1 = y ^ m := by
      simpa [Nat.add_comm, Nat.mul_comm] using h1
    omega
  have hsum_coprime (y m : ℕ) (hy : 2 ≤ y) (hpy : p ∣ y - 1) (hpm : ¬ p ∣ m) :
      ¬ p ∣ ∑ i ∈ Finset.range m, y ^ i := by
    intro hdvd
    apply hpm
    have hmod : (∑ i ∈ Finset.range m, y ^ i) ≡ m [MOD p] := by
      have hy1 : y ≡ 1 [MOD p] := by
        rw [Nat.ModEq]
        obtain ⟨t, ht⟩ := hpy
        have : y = p * t + 1 := by omega
        rw [this]; simp [Nat.add_mod]
      have hterm (i : ℕ) : y ^ i ≡ 1 [MOD p] := by simpa using hy1.pow i
      have hsum := Nat.ModEq.sum (s := Finset.range m) (f := fun i ↦ y ^ i) (g := fun _ ↦ 1)
        fun i _ ↦ hterm i
      simpa using hsum
    exact Nat.dvd_of_mod_eq_zero (Eq.trans hmod.symm (Nat.mod_eq_zero_of_dvd hdvd))
  have hstep_p (y : ℕ) (hy : 2 ≤ y) (hpy : p ∣ y - 1) :
      (y ^ p - 1).factorization p = (y - 1).factorization p + 1 := by
    obtain ⟨t, ht⟩ := hpy
    have hy_eq : y = 1 + p * t := by omega
    have hgeom_p : y ^ p - 1 = (y - 1) * ∑ i ∈ Finset.range p, y ^ i := hgeom y p (by omega)
    have hne1 : y - 1 ≠ 0 := by omega
    have hne2 : ∑ i ∈ Finset.range p, y ^ i ≠ 0 := by
      have : 0 < ∑ i ∈ Finset.range p, y ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos (by omega) i) (Finset.nonempty_range_iff.2 hp.ne_zero)
      omega
    rw [hgeom_p, Nat.factorization_mul hne1 hne2, Finsupp.coe_add, Pi.add_apply]
    congr 1
    -- Show `∑_{i < p} (1 + p * t)^i ≡ p (mod p^2)`, hence its `p`-adic valuation is `1`!
    have hmod_p2 : ∑ i ∈ Finset.range p, y ^ i ≡ p [MOD p ^ 2] := by
      have hpow (i : ℕ) : y ^ i ≡ 1 + i * (p * t) [MOD p ^ 2] := by
        induction i with
        | zero => simp [Nat.ModEq]
        | succ i ih =>
          rw [pow_succ]
          have h1 : y ^ i * y ≡ (1 + i * (p * t)) * (1 + p * t) [MOD p ^ 2] := by
            conv_lhs => arg 2; rw [hy_eq]
            exact ih.mul_right (1 + p * t)
          have h2 : (1 + i * (p * t)) * (1 + p * t) =
              (1 + (i + 1) * (p * t)) + p ^ 2 * (i * t ^ 2) := by ring
          rw [h2] at h1
          exact h1.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
      have hsum := Nat.ModEq.sum (s := Finset.range p) (f := fun i ↦ y ^ i)
        (g := fun i ↦ 1 + i * (p * t)) fun i _ ↦ hpow i
      refine hsum.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ← Finset.sum_mul]
      have hgauss : ∑ i ∈ Finset.range p, i = p * ((p - 1) / 2) := by
        have hodd : Odd p := hp.odd_of_ne_two hp2
        obtain ⟨k, hk⟩ := hodd
        have h1 := Finset.sum_range_id p
        have h2 : (p - 1) / 2 = k := by omega
        have h3 : p * (p - 1) / 2 = p * k := by
          rw [show p - 1 = 2 * k by omega, ← mul_assoc, mul_comm p 2, mul_assoc,
            Nat.mul_div_right _ zero_lt_two]
        rw [h1, h3, h2]
      rw [hgauss, show p * ((p - 1) / 2) * (p * t) = p ^ 2 * (((p - 1) / 2) * t) by ring]
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have hdvd_p : p ∣ ∑ i ∈ Finset.range p, y ^ i := by
      have h1 : (∑ i ∈ Finset.range p, y ^ i) % p = 0 := by
        have := hmod_p2.of_dvd (dvd_pow_self p two_ne_zero)
        simpa [Nat.ModEq] using this
      exact Nat.dvd_of_mod_eq_zero h1
    have hndvd_p2 : ¬ p ^ 2 ∣ ∑ i ∈ Finset.range p, y ^ i := by
      intro h2
      have hrem : p % p ^ 2 = 0 := Eq.trans hmod_p2.symm (Nat.mod_eq_zero_of_dvd h2)
      have hle : p < p ^ 2 := by nlinarith [hp.two_le]
      rw [Nat.mod_eq_of_lt hle] at hrem
      exact hp.ne_zero hrem
    have hge1 : 1 ≤ (∑ i ∈ Finset.range p, y ^ i).factorization p :=
      (hp.dvd_iff_one_le_factorization hne2).1 hdvd_p
    have hlt2 : (∑ i ∈ Finset.range p, y ^ i).factorization p < 2 := by
      by_contra hge2
      exact hndvd_p2 ((hp.pow_dvd_iff_le_factorization hne2).2 (by omega))
    omega
  -- Prove by strong induction on `d`!
  intro d hd
  induction d using Nat.strong_induction_on with | ind d ih =>
  by_cases hpd : p ∣ d
  · obtain ⟨m, rfl⟩ := hpd
    have hm_pos : 0 < m := by
      by_contra h0; simp [show m = 0 by omega] at hd
    have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
    have hxp_ge : 2 ≤ x ^ p := by
      calc 2 ≤ x := hx
        _ = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ p := Nat.pow_le_pow_right (by omega) hp.one_le
    have hpxp : p ∣ x ^ p - 1 := by
      rw [hgeom x p (by omega)]
      exact hpx.mul_right _
    have hrec := ih m hm_lt hm_pos
    have hfact_mul : (p * m).factorization p = 1 + m.factorization p := by
      rw [Nat.factorization_mul hp.ne_zero hm_pos.ne', Finsupp.coe_add, Pi.add_apply,
        hp.factorization_self]
    rw [hfact_mul]
    -- Apply `ih` with base `x ^ p`? Better: `x ^ (p * m) = (x ^ m) ^ p`!
    rw [mul_comm, pow_mul]
    have hxm_ge : 2 ≤ x ^ m := by
      calc 2 ≤ x := hx
        _ = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ m := Nat.pow_le_pow_right (by omega) hm_pos
    have hpxm : p ∣ x ^ m - 1 := by
      rw [hgeom x m (by omega)]
      exact hpx.mul_right _
    rw [hstep_p (x ^ m) hxm_ge hpxm]
    omega
  · have hgeom_d := hgeom x d (by omega)
    have hne1 : x - 1 ≠ 0 := by omega
    have hne2 : ∑ i ∈ Finset.range d, x ^ i ≠ 0 := by
      have : 0 < ∑ i ∈ Finset.range d, x ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos (by omega) i) (Finset.nonempty_range_iff.2 hd.ne')
      omega
    rw [hgeom_d, Nat.factorization_mul hne1 hne2, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hsum_coprime x d hx hpx hpd), add_zero]
    exact Nat.le_add_right _ _

/-- For an odd prime `p`, `a ≥ 2` with `p ∤ a`, and `d ≥ 1`:
`(a ^ d - 1).factorization p ≤ (a ^ (p - 1) - 1).factorization p + d.factorization p`. -/
private lemma factorization_pow_sub_one_le_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a : ℕ} (ha : 2 ≤ a) (hpa : ¬ p ∣ a) {d : ℕ} (hd : 0 < d) :
    (a ^ d - 1).factorization p ≤ (a ^ (p - 1) - 1).factorization p + d.factorization p := by
  have hx_ge : 2 ≤ a ^ (p - 1) := by
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by have := hp.two_le; omega)
  have hpx : p ∣ a ^ (p - 1) - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hcop : IsCoprime (a : ZMod p) (p : ZMod p) := by
      rw [ZMod.natCast_self]; exact isCoprime_zero_right.2 (by
        rw [isUnit_iff_ne_zero]
        intro h0
        exact hpa ((ZMod.natCast_eq_zero_iff a p).1 h0))
    have hne0 : (a : ZMod p) ≠ 0 := fun h0 ↦ hpa ((ZMod.natCast_eq_zero_iff a p).1 h0)
    have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow,
      Nat.cast_one, hflt, sub_self]
  have hdvd : a ^ d - 1 ∣ (a ^ (p - 1)) ^ d - 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have h1 := geom_sum_mul_add (a ^ d - 1) (p - 1)
    have h2 : a ^ d - 1 + 1 = a ^ d := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
    rw [h2] at h1
    have h3 : (a ^ d - 1) * (∑ i ∈ Finset.range (p - 1), (a ^ d) ^ i) + 1 = (a ^ d) ^ (p - 1) := by
      simpa [Nat.add_comm, Nat.mul_comm] using h1
    refine ⟨∑ i ∈ Finset.range (p - 1), (a ^ d) ^ i, ?_⟩
    omega
  have hne : (a ^ (p - 1)) ^ d - 1 ≠ 0 := by
    have : 2 ≤ (a ^ (p - 1)) ^ d := by
      calc 2 ≤ a ^ (p - 1) := hx_ge
        _ = (a ^ (p - 1)) ^ 1 := (pow_one _).symm
        _ ≤ (a ^ (p - 1)) ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  exact ((Nat.factorization_le_iff_dvd (by
      have : 2 ≤ a ^ d := by
        calc 2 ≤ a := ha
          _ = a ^ 1 := (pow_one _).symm
          _ ≤ a ^ d := Nat.pow_le_pow_right (by omega) hd
      omega) hne).2 hdvd p).trans (factorization_pow_sub_one_le_of_dvd hp hp2 hx_ge hpx hd)

/-- **Odd-prime cyclic splitting field:** given an odd prime `p`, exponent `k`, and finite set `S`
of finite places of `K ⊆ Ω`, there is a cyclic finite Galois extension `M / K` inside `Ω` whose
local degree at every `v ∈ S` is divisible by `p ^ k`. -/
private lemma exists_cyclic_splitting_odd (K : Type) [Field K] [NumberField K] [Algebra K Ω]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) (S : Finset (FinPlace K)) :
    ∃ (M : IntermediateField K Ω) (_ : FiniteDimensional K M) (_ : NumberField M)
      (_ : IsGalois K M) (_ : IsCyclic Gal(M/K)),
      ∀ v ∈ S, ∃ u : FinPlace M, u.below K = v ∧ p ^ k ∣ Nat.card (finDecompGal K u) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- Compute a uniform exponent `N ≥ k + 1` handling both `p ∣ v.q` and `p ∤ v.q` for all `v ∈ S`.
  let mAt (v : FinPlace K) : ℕ :=
    if p ∣ v.q then (-(Valued.v (algebraMap K (LocField v) (p : K))).log).toNat.factorization p + 1
    else (v.q ^ (p - 1) - 1).factorization p
  let N : ℕ := k + 1 + S.sup mAt
  have hN_pos : 0 < N := by omega
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  let U : Subgroup Gal(Ω/K) := (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω (p ^ N)).ker
  have hU_open : Fact U.IsOpen := inferInstance
  have hU_norm : U.Normal := MonoidHom.normal_ker _
  let M : IntermediateField K Ω := fixedFieldOf U
  have : FiniteDimensional K M := finiteDimensional_fixedFieldOf U
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hNormM : Normal K M := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro σ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    intro ⟨g, hg⟩
    have hconj : σ⁻¹ * g * σ ∈ U := by simpa [mul_assoc] using hU_norm.conj_mem g hg σ⁻¹
    have hfix : (σ⁻¹ * g * σ) • x = x := hx ⟨σ⁻¹ * g * σ, hconj⟩
    have h2 := congrArg (σ • ·) hfix
    simpa [mul_smul] using h2
  have : IsGalois K M := ⟨⟩
  -- `Gal(M / K)` embeds into `(ZMod (p ^ N))ˣ`, hence is cyclic!
  have hfixM : fixingSubgroup Gal(Ω/K) (Set.range (algebraMap M Ω)) = U := by
    rw [show Set.range (algebraMap M Ω) = (M : Set Ω) from Subtype.range_coe]
    exact fixingSubgroup_fixedFieldOf U
  have hU_closed : IsClosed (U : Set Gal(Ω/K)) := U.isClosed_of_isOpen hU_open.out
  obtain ⟨resM, hresM⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(M/K),
      ∀ (g : Gal(Ω/K)) (x : M), algebraMap M Ω (φ g • x) = g • algebraMap M Ω x :=
    exists_galois_restrict _ _ (algebraMap M Ω) (by simp [← IsScalarTower.algebraMap_apply])
  have hresM_surj : Surjective resM := fun τ ↦ by
    let g : Gal(Ω/K) := τ.liftNormal Ω
    refine ⟨g, AlgEquiv.ext fun x ↦ (algebraMap M Ω).injective ?_⟩
    exact (hresM g x).trans (AlgEquiv.liftNormal_commutes τ Ω x)
  have hresM_ker : resM.toMonoidHom.ker = U := by
    rw [← hfixM]
    ext g
    simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_fixingSubgroup_iff,
      Set.forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
    refine forall_congr' fun x ↦ ?_
    rw [← hresM g x, (algebraMap M Ω).injective.eq_iff]; rfl
  let embCyc : Gal(M/K) →* (ZMod (p ^ N))ˣ :=
    (QuotientGroup.lift U (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω (p ^ N)) fun _ hg ↦ hg).comp
      ((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).symm.toMonoidHom
  have hembCyc_inj : Injective embCyc := by
    dsimp only [embCyc]
    rw [MonoidHom.coe_comp]
    refine Injective.comp ?_ (MulEquiv.injective _)
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with | H g =>
    exact (QuotientGroup.eq_one_iff _).2 hq
  have : IsCyclic (ZMod (p ^ N))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 N
  have : IsCyclic Gal(M/K) := isCyclic_of_injective embCyc hembCyc_inj
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, fun v hv ↦ ?_⟩
  have hle_N : mAt v ≤ S.sup mAt := Finset.le_sup hv
  obtain ⟨u, hu_over, hu_below⟩ := (v.isPlaceOver_placeOver (K := K)).exists_above (L := M)
  refine ⟨u, hu_below, ?_⟩
  by_cases hpv : p ∣ v.q
  · -- Case `p ∣ v.q`: ramification index of `M / K` at `u` is divisible by `p ^ k`!
    rw [card_finDecompGal_eq K u]
    refine dvd_mul_of_dvd_left ?_ _
    obtain ⟨ζΩ, hζΩ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ (p ^ N) := HasEnoughRootsOfUnity.prim
    have hζ_mem : ζΩ ∈ M := fun g ↦ by
      have : Fact (1 < p ^ N) := ⟨one_lt_pow₀ hp.one_lt hN_pos.ne'⟩
      have h1 := smul_eq_pow_cyclotomicCharMod g.1 hζΩ.pow_eq_one
      have h2 : cyclotomicCharMod Ω (p ^ N) g.1 = 1 := g.2
      rw [h2, Units.val_one, ZMod.val_one, pow_one] at h1
      exact h1
    let ζ : M := ⟨ζΩ, hζ_mem⟩
    have hζ : IsPrimitiveRoot ζ (p ^ N) :=
      (IsPrimitiveRoot.map_iff_of_injective (algebraMap M Ω).injective).1 hζΩ
    -- `∏ t ∈ primitiveRoots (p ^ N) M, (1 - t) = (p : M)` via `Polynomial.cyclotomic`!
    have hprod_p : ∏ t ∈ primitiveRoots (p ^ N) M, ((1 : M) - t) = (p : M) := by
      have hcyc := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ
      have heval := congrArg (Polynomial.eval (1 : M)) hcyc
      have h1 : (Polynomial.cyclotomic (p ^ N) M).eval (1 : M) = (p : M) := by
        rw [← Polynomial.map_cyclotomic_int (p ^ N) M, ← map_one (Int.castRingHom M),
          Polynomial.eval_map_apply, show N = (N - 1) + 1 by omega,
          Polynomial.eval_one_cyclotomic_prime_pow]
        simp
      rw [h1, Polynomial.eval_prod] at heval
      simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using heval.symm
    -- Every `t ∈ primitiveRoots (p ^ N) M` has `Valued.v (1 - t) = Valued.v (1 - ζ)` at `u`!
    have hv_eq (t : M) (ht : t ∈ primitiveRoots (p ^ N) M) :
        Valued.v (algebraMap M (LocField u) (1 - t)) = Valued.v (algebraMap M (LocField u) (1 - ζ)) := by
      have ht_prim : IsPrimitiveRoot t (p ^ N) := (mem_primitiveRoots (NeZero.pos _)).1 ht
      have hdiv_le (a b : M) (ha : IsPrimitiveRoot a (p ^ N)) (hb : IsPrimitiveRoot b (p ^ N)) :
          Valued.v (algebraMap M (LocField u) (1 - b)) ≤ Valued.v (algebraMap M (LocField u) (1 - a)) := by
        obtain ⟨m, -, hm⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
        have hfac : (1 : M) - b = (1 - a) * ∑ j ∈ Finset.range m, a ^ j := by
          rw [← hm, mul_comm, geom_sum_mul_neg]
        have hint_a : Valued.v (algebraMap M (LocField u) a) ≤ 1 := by
          by_contra hgt
          have hpow := map_pow (Valued.v (R := LocField u)) (algebraMap M (LocField u) a) (p ^ N)
          rw [← map_pow, ha.pow_eq_one, map_one, map_one] at hpow
          have : (1 : WithZero (Multiplicative ℤ)) < Valued.v (algebraMap M (LocField u) a) ^ (p ^ N) :=
            one_lt_pow₀ (not_le.1 hgt) (NeZero.ne _)
          exact this.ne hpow
        have hint_sum : Valued.v (algebraMap M (LocField u) (∑ j ∈ Finset.range m, a ^ j)) ≤ 1 := by
          rw [map_sum]
          exact Valuation.map_sum_le Valued.v fun j _ ↦ by
            rw [map_pow, map_pow]; exact pow_le_one₀ zero_le hint_a
        rw [hfac, map_mul, map_mul]
        calc Valued.v (algebraMap M (LocField u) (1 - a)) *
              Valued.v (algebraMap M (LocField u) (∑ j ∈ Finset.range m, a ^ j))
            ≤ Valued.v (algebraMap M (LocField u) (1 - a)) * 1 := by gcongr
          _ = Valued.v (algebraMap M (LocField u) (1 - a)) := mul_one _
      exact le_antisymm (hdiv_le ζ t hζ ht_prim) (hdiv_le t ζ ht_prim hζ)
    have hval_p : Valued.v (algebraMap M (LocField u) (p : M)) =
        Valued.v (algebraMap M (LocField u) (1 - ζ)) ^ Nat.totient (p ^ N) := by
      rw [← hprod_p, map_prod, map_prod]
      have hcongr : ∏ t ∈ primitiveRoots (p ^ N) M, Valued.v (algebraMap M (LocField u) (1 - t)) =
          ∏ _t ∈ primitiveRoots (p ^ N) M, Valued.v (algebraMap M (LocField u) (1 - ζ)) :=
        Finset.prod_congr rfl fun t ht ↦ hv_eq t ht
      rw [hcongr, Finset.prod_const, hζ.card_primitiveRoots]
    -- Compare `Valued.v (p : LocField u)` with `Valued.v (p : LocField v) ^ e(u/v)`!
    have hval_u_v : Valued.v (algebraMap M (LocField u) (p : M)) =
        Valued.v (algebraMap K (LocField v) (p : K)) ^ u.asIdeal.ramificationIdx (𝓞 K) := by
      have h2 : Valued.v (algebraMap M (LocField u) (p : M)) = u.valuation M (p : M) :=
        v_algebraMap_eq_valuation (p : M)
      have h3 : Valued.v (algebraMap K (LocField v) (p : K)) = v.valuation K (p : K) :=
        v_algebraMap_eq_valuation (p : K)
      have hLies : u.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu_below.symm⟩
      rw [h2, h3]
      have h4 := HeightOneSpectrum.valuation_liesOver M v u (p : K)
      simpa using h4.symm
    -- Take `-WithZero.log` on both sides!
    have hp_ne_u : Valued.v (algebraMap M (LocField u) (p : M)) ≠ 0 := by
      rw [map_natCast]; exact (Valuation.ne_zero_iff Valued.v).2 (Nat.cast_ne_zero.2 hp.ne_zero)
    have hp_ne_v : Valued.v (algebraMap K (LocField v) (p : K)) ≠ 0 := by
      rw [map_natCast]; exact (Valuation.ne_zero_iff Valued.v).2 (Nat.cast_ne_zero.2 hp.ne_zero)
    have h1ζ_ne : Valued.v (algebraMap M (LocField u) (1 - ζ)) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.totient_pos.2 (NeZero.pos _)).ne'] at hval_p
      exact hp_ne_u hval_p
    have hlog_eq : (Nat.totient (p ^ N) : ℤ) * (-(Valued.v (algebraMap M (LocField u) (1 - ζ))).log) =
        (u.asIdeal.ramificationIdx (𝓞 K) : ℤ) * (-(Valued.v (algebraMap K (LocField v) (p : K))).log) := by
      have h1 : Valued.v (algebraMap M (LocField u) (1 - ζ)) ^ Nat.totient (p ^ N) =
          Valued.v (algebraMap K (LocField v) (p : K)) ^ u.asIdeal.ramificationIdx (𝓞 K) :=
        hval_p.symm.trans hval_u_v
      have h2 := congrArg WithZero.log h1
      rw [← WithZero.exp_log h1ζ_ne, ← WithZero.exp_log hp_ne_v, ← WithZero.exp_nsmul,
        ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp] at h2
      simp only [nsmul_eq_mul] at h2
      linarith
    have hp_lt_v : Valued.v (algebraMap K (LocField v) (p : K)) < 1 := by
      rw [v_algebraMap_eq_valuation]
      have hp_mem : (p : 𝓞 K) ∈ v.asIdeal := by
        have hq_mem : (v.q : 𝓞 K) ∈ v.asIdeal :=
          (v.isPlaceOver_placeOver).valuation_natCast_lt_one_iff.1
            (v.isPlaceOver_placeOver).valuation_q_lt_one
        let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
        have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
        let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
        obtain ⟨c, hc⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
        have : CharP (𝓞 K ⧸ v.asIdeal) c := hc
        obtain ⟨r, hc_prime, hr_pow⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) c
        have hcard_eq : Fintype.card (𝓞 K ⧸ v.asIdeal) = v.q := by
          rw [← Nat.card_eq_fintype_card]; exact (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply _).symm
        have hp_dvd_pow : p ∣ c ^ (r : ℕ) := by
          rw [← hr_pow, hcard_eq]; exact hpv
        have hp_eq_char : p = c :=
          (hc_prime.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp_dvd_pow)).resolve_left hp.ne_one
        have h0 : ((p : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := by
          rw [hp_eq_char]; exact CharP.cast_eq_zero (𝓞 K ⧸ v.asIdeal) c
        exact (Ideal.Quotient.eq_zero_iff_mem).1 (by simpa using h0)
      have h1 := (v.valuation_lt_one_iff_mem (K := K) (p : 𝓞 K)).2 hp_mem
      simpa using h1
    have hlog_v_pos : 0 < -(Valued.v (algebraMap K (LocField v) (p : K))).log := by
      have hlt : (Valued.v (algebraMap K (LocField v) (p : K))).log < 0 := by
        rw [← WithZero.exp_lt_exp, WithZero.exp_log hp_ne_v, WithZero.exp_zero]
        exact hp_lt_v
      omega
    have hlog_1ζ_nonneg : 0 ≤ -(Valued.v (algebraMap M (LocField u) (1 - ζ))).log := by
      have hle : Valued.v (algebraMap M (LocField u) (1 - ζ)) ≤ 1 := by
        have hpow : Valued.v (algebraMap M (LocField u) (1 - ζ)) ^ Nat.totient (p ^ N) ≤ 1 := by
          rw [← hval_p, hval_u_v]; exact pow_le_one₀ zero_le hp_lt_v.le
        by_contra hgt
        exact (not_lt.2 hpow) (one_lt_pow₀ (not_le.1 hgt) (Nat.totient_pos.2 (NeZero.pos _)).ne')
      have hlog_le : (Valued.v (algebraMap M (LocField u) (1 - ζ))).log ≤ 0 := by
        rw [← WithZero.exp_le_exp, WithZero.exp_log h1ζ_ne, WithZero.exp_zero]
        exact hle
      omega
    have hdvd_nat : Nat.totient (p ^ N) ∣
        u.asIdeal.ramificationIdx (𝓞 K) * (-(Valued.v (algebraMap K (LocField v) (p : K))).log).toNat := by
      refine ⟨(-(Valued.v (algebraMap M (LocField u) (1 - ζ))).log).toNat, ?_⟩
      apply Int.ofNat.inj
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_mul,
        Int.toNat_of_nonneg hlog_v_pos.le, Int.toNat_of_nonneg hlog_1ζ_nonneg]
      exact hlog_eq.symm
    have hpow_dvd : p ^ (N - 1) ∣
        u.asIdeal.ramificationIdx (𝓞 K) * (-(Valued.v (algebraMap K (LocField v) (p : K))).log).toNat := by
      refine dvd_trans ?_ hdvd_nat
      rw [Nat.totient_prime_pow hp hN_pos]
      exact dvd_mul_right _ _
    set mv := (-(Valued.v (algebraMap K (LocField v) (p : K))).log).toNat
    have hmv_pos : 0 < mv := by omega
    have hN_ge : k + mv.factorization p ≤ N - 1 := by
      have hm_eq : mAt v = mv.factorization p + 1 := ite_eq_left hpv
      omega
    have he_ne : u.asIdeal.ramificationIdx (𝓞 K) ≠ 0 := by
      have hpos : 0 < Nat.card (finDecompGal K u) := Nat.card_pos
      rw [card_finDecompGal_eq K u] at hpos
      exact left_ne_zero_of_mul hpos.ne'
    have hfact_le : N - 1 ≤ (u.asIdeal.ramificationIdx (𝓞 K) * mv).factorization p :=
      (hp.pow_dvd_iff_le_factorization (mul_ne_zero he_ne hmv_pos.ne')).1 hpow_dvd
    rw [Nat.factorization_mul he_ne hmv_pos.ne', Finsupp.coe_add, Pi.add_apply] at hfact_le
    exact (hp.pow_dvd_iff_le_factorization he_ne).2 (by omega)
  · -- Case `p ∤ v.q`: Frobenius at `v` has image `v.q ∈ (ZMod (p ^ N))ˣ`, whose order is divisible by `p ^ k`!
    let A : ClosurePlace := placeOver v
    have hq_card : Nat.card (𝓞 K ⧸ v.asIdeal) = v.q :=
      (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply _).symm
    have h2_le_q : 2 ≤ v.q := by
      have : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
      have h1lt : 1 < Nat.card (𝓞 K ⧸ v.asIdeal) := Finite.one_lt_card
      omega
    have hA_p : A.valuation (p : Ω) = 1 := by
      refine (v.isPlaceOver_placeOver).valuation_natCast_eq_one_iff.2 fun hmem ↦ ?_
      have : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
      have h0 : ((p : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 hmem
      have hord : addOrderOf (1 : 𝓞 K ⧸ v.asIdeal) ∣ p :=
        addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h0)
      have hord_ne1 : addOrderOf (1 : 𝓞 K ⧸ v.asIdeal) ≠ 1 := by
        intro h1'; have := addOrderOf_nsmul_eq_zero (1 : 𝓞 K ⧸ v.asIdeal); rw [h1', one_smul] at this
        exact one_ne_zero this
      have hord_eq : addOrderOf (1 : 𝓞 K ⧸ v.asIdeal) = p :=
        (hp.eq_one_or_self_of_dvd _ hord).resolve_left hord_ne1
      have h1 : p ∣ Nat.card (𝓞 K ⧸ v.asIdeal) := hord_eq ▸ addOrderOf_dvd_natCard _
      exact hpv (hq_card ▸ h1)
    have hA_pN : A.valuation ((p ^ N : ℕ) : Ω) = 1 := by
      rw [Nat.cast_pow, map_pow, hA_p, one_pow]
    obtain ⟨σ, hσ⟩ := (v.isPlaceOver_placeOver (K := K)).exists_isFrob (Γ := Gal(Ω/K))
    have hσ_cyc : (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω (p ^ N) σ).val = v.q :=
      hσ.cyclotomicCharMod_eq hA_pN
    have hσ_mem : resM σ ∈ finDecompGal K u := by
      change FinPlace.comap (resM σ).toRingHom u = u
      have hu_g : IsPlaceOver A (FinPlace.comap (resM σ).toRingHom u) := fun y ↦ by
        have h1 := hu_over (RingOfIntegers.mapRingHom (resM σ).toRingHom y)
        change A.valuation (algebraMap M Ω (resM σ (y : M))) < 1 ↔ _ at h1
        rw [show algebraMap M Ω (resM σ (y : M)) = σ • algebraMap M Ω (y : M) from hresM σ y] at h1
        have hsmul := smul_apply_smul_lt_one_iff (A := A) σ (x := algebraMap M Ω (y : M))
        have hσA : σ • A = A := hσ.mem_decompGroup
        rw [hσA] at hsmul
        exact hsmul.symm.trans h1
      exact (hu_over.unique hu_g).symm
    let d := Nat.card (finDecompGal K u)
    have hd_pos : 0 < d := Nat.card_pos
    have hpow1 : (⟨resM σ, hσ_mem⟩ : finDecompGal K u) ^ d = 1 := by
      let : Fintype (finDecompGal K u) := Fintype.ofFinite _
      rw [show d = Fintype.card (finDecompGal K u) from Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hres_pow1 : resM σ ^ d = 1 := congrArg Subtype.val hpow1
    have hemb_σ : embCyc (resM σ) = cyclotomicCharMod (Γ := Gal(Ω/K)) Ω (p ^ N) σ := by
      dsimp only [embCyc]
      change QuotientGroup.lift U (cyclotomicCharMod Ω (p ^ N)) (fun _ hg ↦ hg)
        (((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).symm (resM σ)) = _
      have hq : ((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).symm (resM σ) =
          (σ : Gal(Ω/K) ⧸ U) := by
        apply ((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).injective
        rw [MulEquiv.apply_symm_apply]; rfl
      rw [hq]; rfl
    have hvq_pow1 : ((v.q : ZMod (p ^ N))) ^ d = 1 := by
      have h1 : (embCyc (resM σ)) ^ d = 1 := by rw [← map_pow, hres_pow1, map_one]
      have h2 := congrArg Units.val h1
      rw [Units.val_pow_eq_pow_val, Units.val_one, hemb_σ, hσ_cyc] at h2
      exact h2
    have hdvd_pow : p ^ N ∣ v.q ^ d - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
        Nat.cast_pow, Nat.cast_one, hvq_pow1, sub_self]
    have hne0 : v.q ^ d - 1 ≠ 0 := by
      have : 2 ≤ v.q ^ d := by
        calc 2 ≤ v.q := h2_le_q
          _ = v.q ^ 1 := (pow_one _).symm
          _ ≤ v.q ^ d := Nat.pow_le_pow_right (by omega) hd_pos
      omega
    have hN_le : N ≤ (v.q ^ d - 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization hne0).1 hdvd_pow
    have hlte := factorization_pow_sub_one_le_of_odd_prime hp hp2 h2_le_q hpv hd_pos
    have hm_eq : mAt v = (v.q ^ (p - 1) - 1).factorization p := ite_eq_right hpv
    exact (hp.pow_dvd_iff_le_factorization hd_pos.ne').2 (by omega)

/-- `X ^ 4 - 2` is irreducible over `ℚ`. -/
private lemma irreducible_X_pow_four_sub_two :
    Irreducible (Polynomial.X ^ 4 - Polynomial.C (2 : ℚ)) := by
  have hno_sq : ∀ q : ℚ, q ^ 2 ≠ 2 := fun q hq ↦ by
    have hnum : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
      have h1 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
        have hq' := congrArg (fun x : ℚ ↦ x * (q.den : ℚ) ^ 2) hq
        rw [← mul_pow, Rat.mul_den_eq_num] at hq'
        exact hq'
      have h2 : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
      have h3 := congrArg Int.natAbs h2
      simpa [Int.natAbs_pow, Int.natAbs_mul] using h3
    have hd_ne : q.den ≠ 0 := q.den_nz
    have hn_ne : q.num.natAbs ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hnum
      exact (mul_ne_zero two_ne_zero (pow_ne_zero 2 hd_ne)) hnum.symm
    have hfac := congrArg (fun n : ℕ ↦ n.factorization 2) hnum
    rw [Nat.factorization_pow, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hd_ne),
      Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two] at hfac
    omega
  set P : Polynomial ℚ := Polynomial.X ^ 4 - Polynomial.C (2 : ℚ)
  have hP_deg : P.natDegree = 4 := by
    have h1 : (Polynomial.X ^ 4 : Polynomial ℚ).natDegree = 4 := Polynomial.natDegree_X_pow 4
    have h2 : (Polynomial.C (2 : ℚ)).natDegree = 0 := Polynomial.natDegree_C 2
    exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega) |>.trans h1
  have hP_monic : P.Monic := by
    refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 4) ?_
    rw [Polynomial.degree_C (by norm_num : (2 : ℚ) ≠ 0), Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.2 (by norm_num)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  refine ⟨fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hP_ne)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hP_ne)
  have hdeg_add : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
  by_cases ha_deg : a.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.2 ((Polynomial.degree_eq_natDegree ha0).trans (by rw [ha_deg]; rfl)))
  by_cases hb_deg : b.natDegree = 0
  · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.2 ((Polynomial.degree_eq_natDegree hb0).trans (by rw [hb_deg]; rfl)))
  exfalso
  -- Normalize `a` and `b` to monic factors `a'`, `b'` with `a' * b' = P`.
  let a' := Polynomial.C a.leadingCoeff⁻¹ * a
  let b' := Polynomial.C b.leadingCoeff⁻¹ * b
  have hlc_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab]; exact hP_monic
  have hab' : a' * b' = P := by
    dsimp only [a', b']
    calc Polynomial.C a.leadingCoeff⁻¹ * a * (Polynomial.C b.leadingCoeff⁻¹ * b)
        = Polynomial.C (a.leadingCoeff * b.leadingCoeff)⁻¹ * (a * b) := by
            rw [mul_inv, map_mul]; ring
      _ = P := by rw [hlc_mul, inv_one, map_one, one_mul, hab]
  have ha'_deg : a'.natDegree = a.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 ha0))
  have hb'_deg : b'.natDegree = b.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hb0))
  have ha'_monic : a'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 ha0)]
  have hb'_monic : b'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 hb0)]
  have hno_root : ∀ r : ℚ, P.eval r ≠ 0 := fun r hr ↦ by
    have h1 : r ^ 4 - 2 = 0 := by simpa [P] using hr
    exact hno_sq (r ^ 2) (by linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring])
  have hdeg_ne1 (f : Polynomial ℚ) (hf : f.Monic) (hfd : f.natDegree = 1) (hdvd : f ∣ P) : False := by
    have hf1 : f.coeff 1 = 1 := by rw [← hfd]; exact hf.coeff_natDegree
    have hf_eq : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp [hf1, Polynomial.coeff_X]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 2), Polynomial.coeff_X]
    obtain ⟨q, hq⟩ := hdvd
    set r₀ : ℚ := -f.coeff 0
    have hev := congrArg (Polynomial.eval r₀) hq
    rw [Polynomial.eval_mul, hf_eq] at hev
    simp only [r₀, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul] at hev
    exact hno_root r₀ hev
  have h22 : a'.natDegree = 2 ∧ b'.natDegree = 2 := by
    by_cases h1 : a'.natDegree = 1
    · exact (hdeg_ne1 a' ha'_monic h1 ⟨b', hab'.symm⟩).elim
    by_cases h3 : b'.natDegree = 1
    · exact (hdeg_ne1 b' hb'_monic h3 ⟨a', hab'.symm.trans (mul_comm a' b')⟩).elim
    omega
  -- Both `a'` and `b'` are monic quadratics: write `a' = X^2 + c₁ X + c₀`, `b' = X^2 + d₁ X + d₀`.
  have hquad (f : Polynomial ℚ) (hf : f.Monic) (hfd : f.natDegree = 2) :
      f = Polynomial.X ^ 2 + Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
    have hf2 : f.coeff 2 = 1 := by rw [← hfd]; exact hf.coeff_natDegree
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp [hf2]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 3)]
  set c₁ := a'.coeff 1; set c₀ := a'.coeff 0
  set d₁ := b'.coeff 1; set d₀ := b'.coeff 0
  have ha'_eq := hquad a' ha'_monic h22.1
  have hb'_eq := hquad b' hb'_monic h22.2
  have hexp : a' * b' =
      Polynomial.X ^ 4 + Polynomial.C (c₁ + d₁) * Polynomial.X ^ 3 +
      Polynomial.C (c₀ + d₀ + c₁ * d₁) * Polynomial.X ^ 2 +
      Polynomial.C (c₁ * d₀ + c₀ * d₁) * Polynomial.X + Polynomial.C (c₀ * d₀) := by
    rw [ha'_eq, hb'_eq]; simp only [map_add, map_mul]; ring
  rw [hexp] at hab'
  have h3 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 3) hab'
  have h2 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) hab'
  have h1 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 1) hab'
  have h0 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hab'
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  have hprod0 : c₁ * (d₀ - c₀) = 0 := by linear_combination h1 - c₀ * h3
  rcases mul_eq_zero.1 hprod0 with hc1 | hdb
  · have hd1 : d₁ = 0 := by linarith
    rw [hc1, hd1, mul_zero, add_zero] at h2
    have hd0 : d₀ = -c₀ := by linarith
    rw [hd0] at h0
    exact hno_sq c₀ (by linarith)
  · have : d₀ = c₀ := sub_eq_zero.1 hdb
    rw [this] at h0
    nlinarith [sq_nonneg c₀]

/-- **Chebotarev prime for `p = 2` cyclic splitting:** given `R ≥ 3` and a finite set `S_odd` of
odd primes, there is an odd prime `q ∉ S_odd` such that `2 ^ R ∣ q - 1`, every `ℓ ∈ S_odd` is a
quadratic nonresidue mod `q`, and `2` is a non-fourth-power mod `q`. -/
private lemma exists_prime_for_two_splitting {R : ℕ} (hR : 3 ≤ R)
    (S_odd : Finset ℕ) (hS_odd : ∀ ℓ ∈ S_odd, ℓ.Prime ∧ ℓ ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ (∀ ℓ ∈ S_odd, q ≠ ℓ) ∧ 2 ^ R ∣ q - 1 ∧
      (∀ ℓ ∈ S_odd, ((ℓ : ZMod q)) ^ ((q - 1) / 2) = -1) ∧
      ((2 : ZMod q)) ^ ((q - 1) / 4) = -1 := by
  classical
  have : NeZero (2 ^ R) := ⟨pow_ne_zero R two_ne_zero⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ (2 ^ R) := HasEnoughRootsOfUnity.prim
  let iΩ : Ω := ζ ^ (2 ^ (R - 2))
  have hiΩ_sq : iΩ ^ 2 = -1 := by
    have hord : IsPrimitiveRoot iΩ 4 := by
      have h1 : 2 ^ (R - 2) * 4 = 2 ^ R := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : 2 ^ R / 2 ^ (R - 2) = 4 :=
        Nat.div_eq_of_eq_mul_left (pow_pos two_pos (R - 2)) (by linarith [h1])
      have hprim := hζ.pow_of_dvd (pow_ne_zero (R - 2) two_ne_zero) ⟨4, h1.symm⟩
      rwa [hdiv] at hprim
    have h4 : iΩ ^ 4 = 1 := hord.pow_eq_one
    have h2_ne : iΩ ^ 2 ≠ 1 := fun h1 ↦ by
      have := hord.dvd_of_pow_eq_one 2 h1; norm_num at this
    exact (sq_eq_one_iff.1 (by linear_combination h4)).resolve_left h2_ne
  have hiΩ_ne : iΩ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hiΩ_sq; norm_num at hiΩ_sq
  let ζ₈ : Ω := ζ ^ (2 ^ (R - 3))
  have hζ₈_sq : ζ₈ ^ 2 = iΩ := by
    dsimp only [ζ₈, iΩ]
    rw [← pow_mul, ← pow_succ, show R - 3 + 1 = R - 2 by omega]
  have hζ₈_ne : ζ₈ ≠ 0 := fun h0 ↦ hiΩ_ne (by rw [← hζ₈_sq, h0, zero_pow two_ne_zero])
  have hsqrt2_sq : (ζ₈ + ζ₈⁻¹) ^ 2 = (2 : Ω) := by
    have h1 : (ζ₈ + ζ₈⁻¹) ^ 2 = ζ₈ ^ 2 + 2 + (ζ₈ ^ 2)⁻¹ := by
      field_simp [hζ₈_ne]; ring
    rw [h1, hζ₈_sq]
    have hinv : iΩ⁻¹ = -iΩ := inv_eq_of_mul_eq_one_right (by linear_combination -hiΩ_sq)
    rw [hinv]; ring
  obtain ⟨t, ht4⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ω) (by norm_num : 0 < 4)
  have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by norm_num)] at ht4; norm_num at ht4
  have ht2_eq : t ^ 2 = ζ₈ + ζ₈⁻¹ ∨ t ^ 2 = -(ζ₈ + ζ₈⁻¹) :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hsqrt2_sq]; linear_combination ht4)
  choose r hr using fun ℓ : ℕ ↦ IsAlgClosed.exists_pow_nat_eq (ℓ : Ω) zero_lt_two
  have hr_ne (ℓ : ℕ) (hℓ : ℓ.Prime) : r ℓ ≠ 0 := fun h0 ↦ by
    have h1 := hr ℓ; rw [h0, zero_pow two_ne_zero] at h1
    exact (Nat.cast_ne_zero.2 hℓ.ne_zero) h1.symm
  have hr_act (ℓ : ℕ) (σ : Gal(Ω/ℚ)) : σ • r ℓ = r ℓ ∨ σ • r ℓ = -r ℓ :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by
      change (σ (r ℓ)) ^ 2 = (r ℓ) ^ 2
      rw [← map_pow, hr ℓ, map_natCast])
  -- Step 1: for each `ℓ ∈ S_odd`, find `g_ℓ ∈ inertiaGroup Gal(Ω/ℚ) (placeOver (ratPlace hℓ))`
  -- fixing `ζ`, fixing every `r ℓ'` (`ℓ' ≠ ℓ`), and sending `r ℓ ↦ -r ℓ`!
  have hex_inertia (ℓ : ℕ) (hℓ : ℓ ∈ S_odd) :
      ∃ g : Gal(Ω/ℚ), g • ζ = ζ ∧ g • r ℓ = -r ℓ ∧
        ∀ ℓ' ∈ S_odd, ℓ' ≠ ℓ → g • r ℓ' = r ℓ' := by
    have hℓp : ℓ.Prime := (hS_odd ℓ hℓ).1
    have hℓ2 : ℓ ≠ 2 := (hS_odd ℓ hℓ).2
    let vℓ : FinPlace ℚ := ratPlace hℓp
    let Aℓ : ClosurePlace := placeOver vℓ
    have hvℓ_over : IsPlaceOver Aℓ vℓ := vℓ.isPlaceOver_placeOver
    have hA_unit (m : ℕ) (hm : ¬ ℓ ∣ m) : Aℓ.valuation (m : Ω) = 1 := by
      refine hvℓ_over.valuation_natCast_eq_one_iff.2 fun hmem ↦ hm ?_
      have h1 : (m : 𝓞 ℚ) ∈ Ideal.span {(ℓ : 𝓞 ℚ)} := hmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
      have hq : (m : ℚ) = (ℓ : ℚ) * (c : ℚ) := congrArg (algebraMap (𝓞 ℚ) ℚ) hc
      have hnum : (c : ℚ).den = 1 := by
        have hint : IsIntegral ℤ (c : ℚ) := c.2
        exact IsIntegrallyClosed.isIntegral_iff.1 hint |>.elim fun z hz ↦ by
          have : (c : ℚ) = z := hz.symm
          rw [this]; exact Rat.den_intCast z
      have hcz : ∃ z : ℤ, (c : ℚ) = z := ⟨(c : ℚ).num, by rw [← Rat.num_div_den (c : ℚ), hnum]; simp⟩
      obtain ⟨z, hz⟩ := hcz
      rw [hz] at hq
      have hmz : (m : ℤ) = (ℓ : ℤ) * z := by exact_mod_cast hq
      exact Int.natCast_dvd_natCast.1 ⟨z, hmz⟩
    have hI_fixes_ζ (g : Gal(Ω/ℚ)) (hg : g ∈ inertiaGroup Gal(Ω/ℚ) Aℓ) : g • ζ = ζ := by
      have hA_2R : Aℓ.valuation ((2 ^ R : ℕ) : Ω) = 1 :=
        hA_unit (2 ^ R) (fun hd ↦ hℓ2 ((Nat.prime_two.eq_one_or_self_of_dvd ℓ (hℓp.dvd_of_dvd_pow hd)).resolve_left hℓp.ne_one))
      have hcyc1 := cyclotomicCharMod_eq_one_of_mem_inertiaGroup (Γ := Gal(Ω/ℚ)) hg hA_2R
      have h1 := smul_eq_pow_cyclotomicCharMod g hζ.pow_eq_one
      have : Fact (1 < 2 ^ R) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
      rw [hcyc1, Units.val_one, ZMod.val_one, pow_one] at h1
      exact h1
    have hI_fixes_other (g : Gal(Ω/ℚ)) (hg : g ∈ inertiaGroup Gal(Ω/ℚ) Aℓ)
        (ℓ' : ℕ) (hℓ' : ℓ' ∈ S_odd) (hne : ℓ' ≠ ℓ) : g • r ℓ' = r ℓ' := by
      have hℓ'p : ℓ'.Prime := (hS_odd ℓ' hℓ').1
      have hA_ℓ' : Aℓ.valuation (ℓ' : Ω) = 1 :=
        hA_unit ℓ' (fun hd ↦ hne ((hℓ'p.eq_one_or_self_of_dvd ℓ hd).resolve_left hℓp.ne_one).symm)
      have hA_r : Aℓ.valuation (r ℓ') = 1 := by
        have hsq : Aℓ.valuation (r ℓ') ^ 2 = 1 := by rw [← map_pow, hr ℓ', hA_ℓ']
        exact pow_eq_one_iff_of_nonneg (zero_le) two_ne_zero |>.1 hsq
      have hA_2 : Aℓ.valuation (2 : Ω) = 1 :=
        hA_unit 2 (fun hd ↦ hℓ2 ((Nat.prime_two.eq_one_or_self_of_dvd ℓ hd).resolve_left hℓp.ne_one))
      rcases hr_act ℓ' g with hfix | hneg
      · exact hfix
      · exfalso
        have hlt : Aℓ.valuation (g • r ℓ' - r ℓ') < 1 := by
          simpa only [pow_one] using hg.valuation_sub_pow_lt_one (by rw [hA_r])
        rw [hneg, show -r ℓ' - r ℓ' = -((2 : Ω) * r ℓ') by ring, Valuation.map_neg, map_mul,
          hA_2, hA_r, mul_one] at hlt
        exact lt_irrefl 1 hlt
    -- Show NOT every `g ∈ inertiaGroup Gal(Ω/ℚ) Aℓ` fixes `r ℓ`!
    have hex_move : ∃ g ∈ inertiaGroup Gal(Ω/ℚ) Aℓ, g • r ℓ ≠ r ℓ := by
      by_contra hfix_all
      push Not at hfix_all
      let U : Subgroup Gal(Ω/ℚ) := MulAction.stabilizer Gal(Ω/ℚ) (r ℓ)
      have hU_open : Fact U.IsOpen := ⟨IsProGalois.isOpen_stabilizer (Γ := Gal(Ω/ℚ)) (K := ℚ) (r ℓ)⟩
      let F : IntermediateField ℚ Ω := fixedFieldOf U
      have : FiniteDimensional ℚ F := finiteDimensional_fixedFieldOf U
      have : NumberField F := ⟨⟩
      obtain ⟨w, hw_over, hw_below⟩ := hvℓ_over.exists_above (L := F)
      have hI_le : inertiaGroup Gal(Ω/ℚ) Aℓ ≤ U := fun g hg ↦ hfix_all g hg
      have he1 : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
        hvℓ_over.ramificationIdx_eq_one_of_inertiaGroup_le U hw_over hI_le
      have hr_mem : r ℓ ∈ F := fun g ↦ g.2
      let rF : F := ⟨r ℓ, hr_mem⟩
      have hrF_sq : rF ^ 2 = (ℓ : F) := Subtype.ext (hr ℓ)
      have hval_sq : Valued.v (algebraMap F (LocField w) rF) ^ 2 =
          Valued.v (algebraMap F (LocField w) (ℓ : F)) := by
        rw [← map_pow, ← map_pow, hrF_sq]
      have hval_ℓ : Valued.v (algebraMap F (LocField w) (ℓ : F)) =
          vℓ.valuation ℚ (ℓ : ℚ) ^ w.asIdeal.ramificationIdx (𝓞 ℚ) := by
        have h1 : Valued.v (algebraMap F (LocField w) (ℓ : F)) = w.valuation F (ℓ : F) :=
          v_algebraMap_eq_valuation (ℓ : F)
        have hLies : w.asIdeal.LiesOver vℓ.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_below.symm⟩
        rw [h1]
        simpa using (HeightOneSpectrum.valuation_liesOver F vℓ w (ℓ : ℚ)).symm
      rw [he1, pow_one] at hval_ℓ
      -- At `vℓ = ratPlace hℓp`, `vℓ.valuation ℚ ℓ = exp (-1)`!
      have hvℓ_val : vℓ.valuation ℚ (ℓ : ℚ) = WithZero.exp (-1 : ℤ) := by
        have h1 : vℓ.valuation ℚ (algebraMap (𝓞 ℚ) ℚ (ℓ : 𝓞 ℚ)) = vℓ.intValuation (ℓ : 𝓞 ℚ) :=
          vℓ.valuation_of_algebraMap (ℓ : 𝓞 ℚ)
        have hℓ_ne : (ℓ : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓp.ne_zero
        rw [vℓ.intValuation_if_neg hℓ_ne] at h1
        have hspan : Ideal.span {(ℓ : 𝓞 ℚ)} = vℓ.asIdeal := rfl
        have hcount : (Associates.mk vℓ.asIdeal).count (Associates.mk vℓ.asIdeal).factors = 1 :=
          Associates.count_self (Associates.irreducible_mk.2 vℓ.irreducible)
        rw [hspan, hcount] at h1
        simpa using h1
      rw [hvℓ_val] at hval_ℓ
      have h2eq : Valued.v (algebraMap F (LocField w) rF) ^ 2 = WithZero.exp (-1 : ℤ) :=
        hval_sq.trans hval_ℓ
      have hrF_ne : Valued.v (algebraMap F (LocField w) rF) ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at h2eq; exact WithZero.exp_ne_zero h2eq.symm
      have hlog := congrArg WithZero.log h2eq
      rw [← WithZero.exp_log hrF_ne, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp] at hlog
      simp only [nsmul_eq_mul] at hlog
      omega
    obtain ⟨g, hgI, hgn⟩ := hex_move
    exact ⟨g, hI_fixes_ζ g hgI, (hr_act ℓ g).resolve_left hgn,
      fun ℓ' hℓ' hne ↦ hI_fixes_other g hgI ℓ' hℓ' hne⟩
  choose gIn hgIn_ζ hgIn_self hgIn_other using hex_inertia
  -- Multiply the `gIn ℓ` along `S_odd.toList` to get `g₁` fixing `ζ` and flipping every `r ℓ`!
  have hex_g1 : ∃ g₁ : Gal(Ω/ℚ), g₁ • ζ = ζ ∧ ∀ ℓ ∈ S_odd, g₁ • r ℓ = -r ℓ := by
    suffices ∀ L : List ℕ, L.Nodup → (∀ ℓ ∈ L, ℓ ∈ S_odd) →
        ∃ g : Gal(Ω/ℚ), g • ζ = ζ ∧
          ∀ ℓ ∈ S_odd, g • r ℓ = if ℓ ∈ L then -r ℓ else r ℓ by
      obtain ⟨g₁, hg₁_ζ, hg₁_r⟩ := this S_odd.toList (Finset.nodup_toList S_odd)
        (fun ℓ hℓ ↦ (Finset.mem_toList).1 hℓ)
      refine ⟨g₁, hg₁_ζ, fun ℓ hℓ ↦ ?_⟩
      simpa [(Finset.mem_toList).2 hℓ] using hg₁_r ℓ hℓ
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨1, one_smul _ _, fun ℓ _ ↦ by simp⟩
    | cons a tl ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      have ha : a ∈ S_odd := hsub a (List.mem_cons_self ..)
      obtain ⟨g, hg_ζ, hg_r⟩ := ih hnd.2 (fun ℓ hℓ ↦ hsub ℓ (List.mem_cons_of_mem a hℓ))
      refine ⟨gIn a ha * g, by rw [mul_smul, hg_ζ, hgIn_ζ a ha], fun ℓ hℓ ↦ ?_⟩
      rw [mul_smul, hg_r ℓ hℓ]
      by_cases hℓa : ℓ = a
      · subst hℓa
        rw [ite_eq_right hnd.1, ite_eq_left (List.mem_cons_self ..), hgIn_self ℓ ha]
      · by_cases hℓt : ℓ ∈ tl
        · rw [ite_eq_left hℓt, ite_eq_left (List.mem_cons_of_mem a hℓt), smul_neg, hgIn_other a ha ℓ hℓ hℓa]
        · rw [ite_eq_right hℓt, ite_eq_right (by simp [hℓa, hℓt]), hgIn_other a ha ℓ hℓ hℓa]
  obtain ⟨g₁, hg₁_ζ, hg₁_r⟩ := hex_g1
  -- Step 2: construct a commutator `h = c * τ * c⁻¹ * τ⁻¹` fixing `ζ` and all `r ℓ` with `h • t = -t`!
  have hmin_t : minpoly ℚ t = Polynomial.X ^ 4 - Polynomial.C (2 : ℚ) := by
    have hmonic : (Polynomial.X ^ 4 - Polynomial.C (2 : ℚ)).Monic := by
      refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 4) ?_
      rw [Polynomial.degree_C (by norm_num : (2 : ℚ) ≠ 0), Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.2 (by norm_num)
    exact (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_four_sub_two
      (by simp [ht4]) hmonic).symm
  have hmin_it : minpoly ℚ (iΩ * t) = Polynomial.X ^ 4 - Polynomial.C (2 : ℚ) := by
    have hmonic : (Polynomial.X ^ 4 - Polynomial.C (2 : ℚ)).Monic := by
      refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 4) ?_
      rw [Polynomial.degree_C (by norm_num : (2 : ℚ) ≠ 0), Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.2 (by norm_num)
    have hroot : (iΩ * t) ^ 4 = (2 : Ω) := by
      rw [mul_pow, show iΩ ^ 4 = (iΩ ^ 2) ^ 2 by ring, hiΩ_sq, neg_one_sq, one_mul, ht4]
    exact (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_four_sub_two
      (by simp [hroot]) hmonic).symm
  have hmin_gen_t : minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ t) =
      Polynomial.X ^ 4 - Polynomial.C (2 : ℚ) := by
    rw [← minpoly.algHom_eq (IntermediateField.val (IntermediateField.adjoin ℚ ({t} : Set Ω)))
      (IntermediateField.val (IntermediateField.adjoin ℚ ({t} : Set Ω))).injective]
    exact hmin_t
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(Ω/ℚ), τ • t = iΩ * t := by
    have hmin_gen_it : minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ (iΩ * t)) =
        Polynomial.X ^ 4 - Polynomial.C (2 : ℚ) := by
      rw [← minpoly.algHom_eq (IntermediateField.val (IntermediateField.adjoin ℚ ({iΩ * t} : Set Ω)))
        (IntermediateField.val (IntermediateField.adjoin ℚ ({iΩ * t} : Set Ω))).injective]
      exact hmin_it
    let e : IntermediateField.adjoin ℚ ({t} : Set Ω) ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({iΩ * t} : Set Ω) :=
      (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral t)).equivOfMinpoly
        (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (iΩ * t)))
        (by rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
          hmin_gen_t, hmin_gen_it])
    let φ : IntermediateField.adjoin ℚ ({t} : Set Ω) →ₐ[ℚ] Ω :=
      (IntermediateField.val _).comp e.toAlgHom
    let τ_hom : Ω →ₐ[ℚ] Ω := φ.liftNormal Ω
    obtain ⟨τ', hτ'⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Gal(Ω/ℚ) (K := ℚ)
      (RingHom.id Ω) τ_hom.toRingHom (by ext q; simp)
    refine ⟨τ', ?_⟩
    have h0 : τ' • t = τ_hom t := hτ' t
    have h1 : τ_hom (algebraMap (IntermediateField.adjoin ℚ ({t} : Set Ω)) Ω
        ⟨t, IntermediateField.subset_adjoin ℚ _ rfl⟩) =
        φ ⟨t, IntermediateField.subset_adjoin ℚ _ rfl⟩ :=
      AlgHom.liftNormal_commutes φ Ω ⟨t, IntermediateField.subset_adjoin ℚ _ rfl⟩
    have h2 : φ ⟨t, IntermediateField.subset_adjoin ℚ _ rfl⟩ = iΩ * t := by
      change (e (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral t)).gen : Ω) = iΩ * t
      rw [PowerBasis.equivOfMinpoly_gen]; rfl
    exact h0.trans (h1.trans h2)
  -- Construct `j : Ω →+* ℂ` sending `t` to the positive real 4th root `Real.sqrt (Real.sqrt 2)`!
  obtain ⟨j, hj_t⟩ : ∃ j : Ω →+* ℂ, j t = ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ) := by
    let αR : ℝ := Real.sqrt (Real.sqrt 2)
    have hαR4 : (αR : ℂ) ^ 4 = 2 := by
      rw [← Complex.ofReal_pow, show αR ^ 4 = (αR ^ 2) ^ 2 by ring,
        Real.sq_sqrt (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) t)
    let φ : IntermediateField.adjoin ℚ ({t} : Set Ω) →ₐ[ℚ] ℂ :=
      pb.lift (αR : ℂ) (by
        rw [IntermediateField.adjoin.powerBasis_gen, hmin_gen_t]; simp [hαR4])
    let : Algebra (IntermediateField.adjoin ℚ ({t} : Set Ω)) ℂ := φ.toRingHom.toAlgebra
    let jAlg : Ω →ₐ[IntermediateField.adjoin ℚ ({t} : Set Ω)] ℂ := IsAlgClosed.lift
    refine ⟨jAlg.toRingHom, ?_⟩
    have h1 : jAlg (algebraMap (IntermediateField.adjoin ℚ ({t} : Set Ω)) Ω pb.gen) = φ pb.gen :=
      jAlg.commutes pb.gen
    have h2 : φ pb.gen = (αR : ℂ) := pb.lift_gen _ _
    exact h1.trans h2
  have h_agree_ℚ : j.comp (algebraMap ℚ Ω) = (star j).comp (algebraMap ℚ Ω) := by
    ext q; simp
  obtain ⟨c, hc⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Gal(Ω/ℚ) (K := ℚ) j (star j) h_agree_ℚ
  have hc_t : c • t = t := j.injective <| by
    rw [hc t]
    change star (j t) = j t
    rw [hj_t]; simp
  have hc_iΩ : c • iΩ = -iΩ := j.injective <| by
    rw [hc iΩ, map_neg]
    change star (j iΩ) = -j iΩ
    have hsq : (j iΩ) ^ 2 = -1 := by rw [← map_pow, hiΩ_sq, map_neg, map_one]
    have hcases : j iΩ = Complex.I ∨ j iΩ = -Complex.I := by
      have : (j iΩ) ^ 2 = Complex.I ^ 2 := by rw [hsq, Complex.I_sq]
      exact sq_eq_sq_iff_eq_or_eq_neg.1 this
    rcases hcases with hI | hI <;> rw [hI] <;> simp
  let h : Gal(Ω/ℚ) := c * τ * c⁻¹ * τ⁻¹
  have hh_ζ : h • ζ = ζ := by
    have h1 : cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω (2 ^ R) h = 1 := by
      dsimp only [h]; rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [mul_comm (cyclotomicCharMod Ω (2 ^ R) c)]; group
    have h2 := smul_eq_pow_cyclotomicCharMod h hζ.pow_eq_one
    have : Fact (1 < 2 ^ R) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
    rw [h1, Units.val_one, ZMod.val_one, pow_one] at h2
    exact h2
  have hh_iΩ : h • iΩ = iΩ := by
    change h • (ζ ^ (2 ^ (R - 2))) = ζ ^ (2 ^ (R - 2))
    rw [smul_pow', hh_ζ]
  have hh_r (ℓ : ℕ) (hℓ : ℓ ∈ S_odd) : h • r ℓ = r ℓ := by
    have hne_neg : -r ℓ ≠ r ℓ := fun heq ↦ hr_ne ℓ (hS_odd ℓ hℓ).1 (by
      have h2r : (2 : Ω) * r ℓ = 0 := by linear_combination -heq
      exact (mul_eq_zero.1 h2r).resolve_left two_ne_zero)
    let χr : Gal(Ω/ℚ) →* ℤˣ :=
      { toFun := fun σ ↦ if σ • r ℓ = r ℓ then 1 else -1
        map_one' := by simp
        map_mul' := fun σ₁ σ₂ ↦ by
          rw [mul_smul]
          rcases hr_act ℓ σ₁ with h1 | h1 <;> rcases hr_act ℓ σ₂ with h2 | h2
          · simp [h1, h2]
          · simp [h1, h2, hne_neg]
          · simp [h1, h2, hne_neg]
          · rw [h2, smul_neg, h1, neg_neg]; simp [hne_neg] }
    have hχ1 : χr h = 1 := by
      dsimp only [h]; rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [mul_comm (χr c)]; group
    dsimp only [χr, MonoidHom.coe_mk, OneHom.coe_mk] at hχ1
    by_contra hne
    rw [ite_eq_right hne] at hχ1
    exact absurd hχ1 (by decide)
  have hh_t : h • t = -t := by
    have hmul : iΩ * (h • t) = -(iΩ * t) := by
      calc iΩ * (h • t) = (h • iΩ) * (h • t) := by rw [hh_iΩ]
        _ = h • (iΩ * t) := (smul_mul' h iΩ t).symm
        _ = h • (τ • t) := by rw [← hτ]
        _ = (c * τ * c⁻¹ * τ⁻¹ * τ) • t := by rw [← mul_smul]
        _ = (c * τ * c⁻¹) • t := by congr 1; group
        _ = c • (τ • (c⁻¹ • t)) := by rw [mul_smul, mul_smul]
        _ = c • (τ • t) := by
              have hci : c⁻¹ • t = t := by
                have := congrArg (c⁻¹ • ·) hc_t; simpa using this.symm
              rw [hci]
        _ = c • (iΩ * t) := by rw [hτ]
        _ = (c • iΩ) * (c • t) := smul_mul' c iΩ t
        _ = (-iΩ) * t := by rw [hc_iΩ, hc_t]
        _ = -(iΩ * t) := by ring
    exact mul_left_cancel₀ hiΩ_ne (hmul.trans (by ring))
  -- Combine `g₁` and `h` to get `g` fixing `ζ`, flipping `t`, and flipping every `r ℓ`!
  have hg₁_t_cases : g₁ • t = t ∨ g₁ • t = -t := by
    have hζ₈_fix : g₁ • ζ₈ = ζ₈ := by dsimp only [ζ₈]; rw [smul_pow', hg₁_ζ]
    have ht2_fix : g₁ • (t ^ 2) = t ^ 2 := by
      rcases ht2_eq with hsq | hsq <;>
        rw [hsq] <;> simp [smul_neg, smul_add, hζ₈_fix]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← smul_pow', ht2_fix])
  let g : Gal(Ω/ℚ) := if g₁ • t = -t then g₁ else h * g₁
  have hg_ζ : g • ζ = ζ := by
    dsimp only [g]; split_ifs
    · exact hg₁_ζ
    · rw [mul_smul, hg₁_ζ, hh_ζ]
  have hg_t : g • t = -t := by
    dsimp only [g]; split_ifs with ht_neg
    · exact ht_neg
    · rw [mul_smul, hg₁_t_cases.resolve_right ht_neg, hh_t]
  have hg_r (ℓ : ℕ) (hℓ : ℓ ∈ S_odd) : g • r ℓ = -r ℓ := by
    dsimp only [g]; split_ifs
    · exact hg₁_r ℓ hℓ
    · rw [mul_smul, hg₁_r ℓ hℓ, smul_neg, hh_r ℓ hℓ]
  -- Step 3: apply `New.chebotarev` over `ℚ`!
  let W : Set Gal(Ω/ℚ) :=
    {σ : Gal(Ω/ℚ) | σ • ζ = ζ ∧ σ • t = -t ∧ ∀ ℓ ∈ S_odd, σ • r ℓ = -r ℓ}
  have hW_open : IsOpen W := by
    have hcoset (x : Ω) (g₀ : Gal(Ω/ℚ)) : IsOpen {σ : Gal(Ω/ℚ) | σ • x = g₀ • x} := by
      have heq : {σ : Gal(Ω/ℚ) | σ • x = g₀ • x} =
          (fun σ : Gal(Ω/ℚ) ↦ g₀⁻¹ * σ) ⁻¹' {τ : Gal(Ω/ℚ) | τ • x = x} := by
        ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_smul]
        exact ⟨fun h ↦ by rw [h, inv_smul_smul], fun h ↦ by
          have := congrArg (g₀ • ·) h; simpa using this⟩
      rw [heq]
      exact (IsProGalois.isOpen_stabilizer (Γ := Gal(Ω/ℚ)) (K := ℚ) x).preimage
        (continuous_const_mul g₀⁻¹)
    have hW_eq : W = {σ : Gal(Ω/ℚ) | σ • ζ = g • ζ} ∩ ({σ : Gal(Ω/ℚ) | σ • t = g • t} ∩
        ⋂ ℓ ∈ S_odd, {σ : Gal(Ω/ℚ) | σ • r ℓ = g • r ℓ}) := by
      ext σ
      simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hg_ζ, hg_t]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun ℓ hℓ ↦ (h3 ℓ hℓ).trans (hg_r ℓ hℓ).symm⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun ℓ hℓ ↦ (h3 ℓ hℓ).trans (hg_r ℓ hℓ)⟩⟩
    rw [hW_eq]
    exact (hcoset ζ g).inter ((hcoset t g).inter
      (isOpen_biInter_finset fun ℓ _ ↦ hcoset (r ℓ) g))
  let S_bad : Set (FinPlace ℚ) :=
    insert (ratPlace Nat.prime_two) ((S_odd.attach.image fun ℓ ↦ ratPlace (hS_odd ℓ.1 ℓ.2).1) : Set (FinPlace ℚ))
  have hS_bad_fin : S_bad.Finite := (Finset.finite_toSet _).insert _
  obtain ⟨v, hv_notMem, hq_prime, A, hAv, σ, hσW, hσ_frob, -⟩ :=
    chebotarev (K := ℚ) hW_open ⟨g, hg_ζ, hg_t, hg_r⟩ hS_bad_fin
  let q := v.q
  have hv_eq : v = ratPlace hq_prime := by
    by_contra hne
    have h1 : (ratPlace hq_prime).q = q := q_ratPlace hq_prime
    have hq_mem : (q : 𝓞 ℚ) ∈ v.asIdeal :=
      hAv.valuation_natCast_lt_one_iff.1 hAv.valuation_q_lt_one
    have hdvd : v.asIdeal ∣ Ideal.span {(q : 𝓞 ℚ)} := Ideal.dvd_span_singleton.2 hq_mem
    exact hne (v.ext ((prime_dvd_prime_iff_eq v.prime (ratPlace hq_prime).prime).1 hdvd))
  have hq2 : q ≠ 2 := fun h2 ↦ hv_notMem (Set.mem_insert_iff.2 (Or.inl (by
    rw [hv_eq]; congr 1)))
  have hq_odd (ℓ : ℕ) (hℓ : ℓ ∈ S_odd) : q ≠ ℓ := fun heq ↦ hv_notMem (Set.mem_insert_of_mem _ <| by
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨⟨ℓ, hℓ⟩, Finset.mem_attach _ _, ?_⟩
    rw [hv_eq]; congr 1; exact heq.symm)
  have hA_unit_nat (m : ℕ) (hm : ¬ q ∣ m) : A.valuation (m : Ω) = 1 := by
    refine hAv.valuation_natCast_eq_one_iff.2 fun hmem ↦ hm ?_
    rw [hv_eq] at hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hmem
    have hq' : (m : ℚ) = (q : ℚ) * (c : ℚ) := congrArg (algebraMap (𝓞 ℚ) ℚ) hc
    have hcz : ∃ z : ℤ, (c : ℚ) = z := by
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 c.2
      exact ⟨z, hz.symm⟩
    obtain ⟨z, hz⟩ := hcz
    rw [hz] at hq'
    exact Int.natCast_dvd_natCast.1 ⟨z, by exact_mod_cast hq'⟩
  -- (1) `2 ^ R ∣ q - 1` from `σ • ζ = ζ`!
  have h2R_dvd : 2 ^ R ∣ q - 1 := by
    have hA_2R : A.valuation ((2 ^ R : ℕ) : Ω) = 1 :=
      hA_unit_nat (2 ^ R) (fun hd ↦ hq2 ((Nat.prime_two.eq_one_or_self_of_dvd q (hq_prime.dvd_of_dvd_pow hd)).resolve_left hq_prime.ne_one))
    have hker : σ ∈ (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω (2 ^ R)).ker := by
      have h1 := cyclotomicCharMod_eq_of_isPrimitiveRoot (g := σ) (a := 1) hζ (by simpa using hσW.1)
      exact Units.ext (by simpa using h1)
    have hmod : q ≡ 1 [MOD 2 ^ R] := (hσ_frob.mem_ker_cyclotomicCharMod_iff hA_2R).1 hker
    have h1le : 1 ≤ q := hq_prime.one_le
    exact (Nat.modEq_iff_dvd' h1le).1 hmod.symm
  -- Helper: `A.valuation (n : Ω) < 1 → q ∣ n` for `n : ℕ`.
  have hA_lt_dvd (n : ℕ) (hn : A.valuation (n : Ω) < 1) : q ∣ n := by
    by_contra hndvd
    rw [hA_unit_nat n hndvd] at hn
    exact lt_irrefl 1 hn
  -- (2) For each `ℓ ∈ S_odd`, `(ℓ : ZMod q) ^ ((q - 1) / 2) = -1`!
  have hℓ_quad (ℓ : ℕ) (hℓ : ℓ ∈ S_odd) : ((ℓ : ZMod q)) ^ ((q - 1) / 2) = -1 := by
    have hA_ℓ : A.valuation (ℓ : Ω) = 1 :=
      hA_unit_nat ℓ (fun hd ↦ hq_odd ℓ hℓ ((hS_odd ℓ hℓ).1.eq_one_or_self_of_dvd q hd |>.resolve_left hq_prime.ne_one))
    have hA_r : A.valuation (r ℓ) = 1 :=
      (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 (by rw [← map_pow, hr ℓ, hA_ℓ])
    have hlt := hσ_frob.valuation_sub_pow_lt_one (x := r ℓ) (by rw [hA_r])
    rw [hσW.2.2 ℓ hℓ] at hlt
    have hq_odd_nat : 2 * ((q - 1) / 2) + 1 = q := by
      have h2_dvd : 2 ∣ q - 1 := dvd_trans (dvd_pow_self 2 (by omega : R ≠ 0)) h2R_dvd
      have := hq_prime.one_le; omega
    have hpow_r : (r ℓ) ^ q = ((ℓ ^ ((q - 1) / 2) : ℕ) : Ω) * r ℓ := by
      conv_lhs => rw [← hq_odd_nat]
      rw [pow_succ, pow_mul, hr ℓ, Nat.cast_pow]
    rw [hpow_r, show -r ℓ - ((ℓ ^ ((q - 1) / 2) : ℕ) : Ω) * r ℓ =
        -((((ℓ ^ ((q - 1) / 2) + 1 : ℕ) : Ω)) * r ℓ) by push_cast; ring,
      Valuation.map_neg, map_mul, hA_r, mul_one] at hlt
    have hdvd := hA_lt_dvd (ℓ ^ ((q - 1) / 2) + 1) hlt
    have hz : (((ℓ ^ ((q - 1) / 2) + 1 : ℕ) : ZMod q)) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  -- (3) `(2 : ZMod q) ^ ((q - 1) / 4) = -1`!
  have h2_biquad : ((2 : ZMod q)) ^ ((q - 1) / 4) = -1 := by
    have hA_2 : A.valuation (2 : Ω) = 1 :=
      hA_unit_nat 2 (fun hd ↦ hq2 ((Nat.prime_two.eq_one_or_self_of_dvd q hd).resolve_left hq_prime.ne_one))
    have hA_t : A.valuation t = 1 :=
      (pow_eq_one_iff_of_nonneg zero_le (by norm_num : 4 ≠ 0)).1 (by rw [← map_pow, ht4, hA_2])
    have hlt := hσ_frob.valuation_sub_pow_lt_one (x := t) (by rw [hA_t])
    rw [hσW.2.1] at hlt
    have h4_dvd : 4 ∣ q - 1 := dvd_trans (show 4 ∣ 2 ^ R by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) h2R_dvd
    have hq_4 : 4 * ((q - 1) / 4) + 1 = q := by have := hq_prime.one_le; omega
    have hpow_t : t ^ q = ((2 ^ ((q - 1) / 4) : ℕ) : Ω) * t := by
      conv_lhs => rw [← hq_4]
      rw [pow_succ, pow_mul, ht4, Nat.cast_pow]; norm_num
    rw [hpow_t, show -t - ((2 ^ ((q - 1) / 4) : ℕ) : Ω) * t =
        -((((2 ^ ((q - 1) / 4) + 1 : ℕ) : Ω)) * t) by push_cast; ring,
      Valuation.map_neg, map_mul, hA_t, mul_one] at hlt
    have hdvd := hA_lt_dvd (2 ^ ((q - 1) / 4) + 1) hlt
    have hz : (((2 ^ ((q - 1) / 4) + 1 : ℕ) : ZMod q)) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  exact ⟨q, hq_prime, hq2, hq_odd, h2R_dvd, hℓ_quad, h2_biquad⟩

/-- **Dyadic (`p = 2`) cyclic splitting field:** given `k : ℕ` and a finite set `S` of finite
places of `K ⊆ Ω`, there is a totally complex cyclic finite Galois extension `M / K` inside `Ω`
whose local degree at every `v ∈ S` is divisible by `2 ^ k`. -/
private lemma exists_cyclic_splitting_two (K : Type) [Field K] [NumberField K] [Algebra K Ω]
    (k : ℕ) (S : Finset (FinPlace K)) :
    ∃ (M : IntermediateField K Ω) (_ : FiniteDimensional K M) (_ : NumberField M)
      (_ : IsGalois K M) (_ : IsCyclic Gal(M/K)),
      (∀ u : InfinitePlace M, u.IsComplex) ∧
      ∀ v ∈ S, ∃ u : FinPlace M, u.below K = v ∧ 2 ^ k ∣ Nat.card (finDecompGal K u) := by
  classical
  -- Collect all odd prime residue characteristics of places in `S` and bound their inertia degrees!
  let S_odd : Finset ℕ := (S.biUnion fun v ↦ v.q.primeFactors).filter (· ≠ 2)
  have hS_odd : ∀ ℓ ∈ S_odd, ℓ.Prime ∧ ℓ ≠ 2 := fun ℓ hℓ ↦ by
    simp only [S_odd, Finset.mem_filter, Finset.mem_biUnion] at hℓ
    exact ⟨Nat.prime_of_mem_primeFactors hℓ.1.choose_spec.2, hℓ.2⟩
  let fMax : ℕ := S.sup fun v ↦ v.q.factorization v.q.minFac
  let R : ℕ := max 3 (k + 2 + fMax)
  obtain ⟨q, hq_prime, hq2, hq_odd, h2R_dvd, hℓ_quad, h2_biquad⟩ :=
    exists_prime_for_two_splitting (R := R) (le_max_left 3 _) S_odd hS_odd
  have : Fact q.Prime := ⟨hq_prime⟩
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  let U : Subgroup Gal(Ω/K) := (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q).ker
  have hU_open : Fact U.IsOpen := inferInstance
  have hU_norm : U.Normal := MonoidHom.normal_ker _
  let M : IntermediateField K Ω := fixedFieldOf U
  have : FiniteDimensional K M := finiteDimensional_fixedFieldOf U
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hNormM : Normal K M := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro σ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    intro ⟨g, hg⟩
    have hconj : σ⁻¹ * g * σ ∈ U := by simpa [mul_assoc] using hU_norm.conj_mem g hg σ⁻¹
    have hfix : (σ⁻¹ * g * σ) • x = x := hx ⟨σ⁻¹ * g * σ, hconj⟩
    have h2 := congrArg (σ • ·) hfix
    simpa [mul_smul] using h2
  have : IsGalois K M := ⟨⟩
  have hfixM : fixingSubgroup Gal(Ω/K) (Set.range (algebraMap M Ω)) = U := by
    rw [show Set.range (algebraMap M Ω) = (M : Set Ω) from Subtype.range_coe]
    exact fixingSubgroup_fixedFieldOf U
  obtain ⟨resM, hresM⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(M/K),
      ∀ (g : Gal(Ω/K)) (x : M), algebraMap M Ω (φ g • x) = g • algebraMap M Ω x :=
    exists_galois_restrict _ _ (algebraMap M Ω) (by simp [← IsScalarTower.algebraMap_apply])
  have hresM_surj : Surjective resM := fun τ ↦ by
    let g : Gal(Ω/K) := τ.liftNormal Ω
    refine ⟨g, AlgEquiv.ext fun x ↦ (algebraMap M Ω).injective ?_⟩
    exact (hresM g x).trans (AlgEquiv.liftNormal_commutes τ Ω x)
  have hresM_ker : resM.toMonoidHom.ker = U := by
    rw [← hfixM]
    ext g
    simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_fixingSubgroup_iff,
      Set.forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
    refine forall_congr' fun x ↦ ?_
    rw [← hresM g x, (algebraMap M Ω).injective.eq_iff]; rfl
  let embCyc : Gal(M/K) →* (ZMod q)ˣ :=
    (QuotientGroup.lift U (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q) fun _ hg ↦ hg).comp
      ((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).symm.toMonoidHom
  have hembCyc_inj : Injective embCyc := by
    dsimp only [embCyc]; rw [MonoidHom.coe_comp]
    refine Injective.comp ?_ (MulEquiv.injective _)
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with | H g =>
    exact (QuotientGroup.eq_one_iff _).2 hx
  have : IsCyclic Gal(M/K) := isCyclic_of_injective embCyc hembCyc_inj
  -- `M` is totally complex because `q` is an odd prime (`-1 ≠ 1` in `(ZMod q)ˣ`)!
  have hM_complex (u : InfinitePlace M) : u.IsComplex := by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hu_real
    obtain ⟨c, hc⟩ := exists_isComplexConj (Γ := Gal(Ω/M)) hu_real
    let cK : Gal(Ω/K) := c.restrictScalars K
    have hcK_conj : IsComplexConj cK := hc
    have hneg1 : cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q cK = -1 :=
      IsComplexConj.cyclotomicCharMod_eq_neg_one hcK_conj
    have hcK_mem : cK ∈ U := by
      rw [← hfixM]
      rintro ⟨_, y, rfl⟩
      exact c.commutes y
    have h1 : cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q cK = 1 := hcK_mem
    have h2 : (-1 : ZMod q) = 1 := congrArg Units.val (hneg1.symm.trans h1)
    have h20 : (2 : ZMod q) = 0 := by linear_combination -h2
    have hqdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h20)
    exact hq2 ((Nat.prime_two.eq_one_or_self_of_dvd q hqdvd2).resolve_left hq_prime.ne_one)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, hM_complex, fun v hv ↦ ?_⟩
  obtain ⟨u, hu_over, hu_below⟩ := (v.isPlaceOver_placeOver (K := K)).exists_above (L := M)
  refine ⟨u, hu_below, ?_⟩
  -- `v.q = ℓ ^ f` where `ℓ` is prime and `q ≠ ℓ`!
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  obtain ⟨ℓ, hℓc⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  have : CharP (𝓞 K ⧸ v.asIdeal) ℓ := hℓc
  obtain ⟨f, hℓ_prime, hf_pow⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) ℓ
  have hvq_eq : v.q = ℓ ^ (f : ℕ) := by
    have h1 : Fintype.card (𝓞 K ⧸ v.asIdeal) = v.q := by
      rw [← Nat.card_eq_fintype_card]; exact (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply _).symm
    exact h1.symm.trans hf_pow
  have hq_ne_ℓ : q ≠ ℓ := by
    by_cases hℓ2 : ℓ = 2
    · exact hℓ2 ▸ hq2
    · refine hq_odd ℓ ?_
      simp only [S_odd, Finset.mem_filter, Finset.mem_biUnion]
      refine ⟨⟨v, hv, Nat.mem_primeFactors.2 ⟨hℓ_prime, ?_, ?_⟩⟩, hℓ2⟩
      · rw [hvq_eq]; exact dvd_pow_self ℓ f.2.ne'
      · rw [hvq_eq]; exact pow_ne_zero _ hℓ_prime.ne_zero
  have hq_ndvd_vq : ¬ q ∣ v.q := by
    rw [hvq_eq]
    intro hd
    exact hq_ne_ℓ ((hℓ_prime.eq_one_or_self_of_dvd q (hq_prime.dvd_of_dvd_pow hd)).resolve_left hq_prime.ne_one)
  let A : ClosurePlace := placeOver v
  have hA_q : A.valuation (q : Ω) = 1 := by
    refine (v.isPlaceOver_placeOver).valuation_natCast_eq_one_iff.2 fun hmem ↦ ?_
    have h0 : ((q : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 hmem
    have hord : addOrderOf (1 : 𝓞 K ⧸ v.asIdeal) ∣ q :=
      addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h0)
    have hord_ne1 : addOrderOf (1 : 𝓞 K ⧸ v.asIdeal) ≠ 1 := by
      intro h1'; have := addOrderOf_nsmul_eq_zero (1 : 𝓞 K ⧸ v.asIdeal); rw [h1', one_smul] at this
      exact one_ne_zero this
    have hord_eq : addOrderOf (1 : 𝓞 K ⧸ v.asIdeal) = q :=
      (hq_prime.eq_one_or_self_of_dvd _ hord).resolve_left hord_ne1
    have h1 : q ∣ Nat.card (𝓞 K ⧸ v.asIdeal) := hord_eq ▸ addOrderOf_dvd_natCard _
    have hcard_eq : Nat.card (𝓞 K ⧸ v.asIdeal) = v.q :=
      (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply _).symm
    exact hq_ndvd_vq (hcard_eq ▸ h1)
  obtain ⟨σ, hσ⟩ := (v.isPlaceOver_placeOver (K := K)).exists_isFrob (Γ := Gal(Ω/K))
  have hσ_cyc : (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q σ).val = v.q := hσ.cyclotomicCharMod_eq hA_q
  have hσ_mem : resM σ ∈ finDecompGal K u := by
    change FinPlace.comap (resM σ).toRingHom u = u
    have hu_g : IsPlaceOver A (FinPlace.comap (resM σ).toRingHom u) := fun y ↦ by
      have h1 := hu_over (RingOfIntegers.mapRingHom (resM σ).toRingHom y)
      change A.valuation (algebraMap M Ω (resM σ (y : M))) < 1 ↔ _ at h1
      rw [show algebraMap M Ω (resM σ (y : M)) = σ • algebraMap M Ω (y : M) from hresM σ y] at h1
      have hsmul := smul_apply_smul_lt_one_iff (A := A) σ (x := algebraMap M Ω (y : M))
      have hσA : σ • A = A := hσ.mem_decompGroup
      rw [hσA] at hsmul
      exact hsmul.symm.trans h1
    exact (hu_over.unique hu_g).symm
  let d := Nat.card (finDecompGal K u)
  have hd_pos : 0 < d := Nat.card_pos
  have hpow1 : (⟨resM σ, hσ_mem⟩ : finDecompGal K u) ^ d = 1 := by
    let : Fintype (finDecompGal K u) := Fintype.ofFinite _
    rw [show d = Fintype.card (finDecompGal K u) from Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hres_pow1 : resM σ ^ d = 1 := congrArg Subtype.val hpow1
  have hemb_σ : embCyc (resM σ) = cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q σ := by
    dsimp only [embCyc]
    change QuotientGroup.lift U (cyclotomicCharMod Ω q) (fun _ hg ↦ hg)
      (((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).symm (resM σ)) = _
    have hq' : ((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).symm (resM σ) =
        (σ : Gal(Ω/K) ⧸ U) := by
      apply ((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).injective
      rw [MulEquiv.apply_symm_apply]; rfl
    rw [hq']; rfl
  have hℓ_pow1 : ((ℓ : ZMod q)) ^ ((f : ℕ) * d) = 1 := by
    have h1 : (embCyc (resM σ)) ^ d = 1 := by rw [← map_pow, hres_pow1, map_one]
    have h2 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, Units.val_one, hemb_σ, hσ_cyc, hvq_eq, Nat.cast_pow, ← pow_mul] at h2
    exact h2
  -- Show `2 ^ (R - 1) ∣ f * d`!
  have h2R1_dvd_fd : 2 ^ (R - 1) ∣ (f : ℕ) * d := by
    have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := fun h ↦ by
      have h20 : (2 : ZMod q) = 0 := by linear_combination -h
      exact hq2 ((Nat.prime_two.eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h20))).resolve_left hq_prime.ne_one)
    have hord_dvd_fd : orderOf (ℓ : ZMod q) ∣ (f : ℕ) * d := orderOf_dvd_of_pow_eq_one hℓ_pow1
    have h2R1_dvd_ord : 2 ^ (R - 1) ∣ orderOf (ℓ : ZMod q) := by
      by_cases hℓ2 : ℓ = 2
      · subst hℓ2
        have hord_dvd_q1 : orderOf (2 : ZMod q) ∣ q - 1 := by
          refine orderOf_dvd_of_pow_eq_one ?_
          exact ZMod.pow_card_sub_one_eq_one (by
            intro h0; exact hq2 ((Nat.prime_two.eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff 2 q).1 h0)).resolve_left hq_prime.ne_one))
        have hord_ndvd : ¬ orderOf (2 : ZMod q) ∣ (q - 1) / 4 := fun hdvd ↦ by
          have := orderOf_dvd_iff_pow_eq_one.1 hdvd
          exact hneg1_ne1 (h2_biquad.symm.trans this)
        -- Since `2^R ∣ q - 1` and `orderOf 2 ∣ q - 1` but `orderOf 2 ∤ (q - 1) / 4`, `v_2(orderOf 2) ≥ R - 1`!
        have hq1_ne : q - 1 ≠ 0 := by have := hq_prime.two_le; omega
        have hord_ne : orderOf (2 : ZMod q) ≠ 0 := ne_of_gt (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨(f : ℕ) * d, mul_pos f.2 hd_pos, hℓ_pow1⟩))
        have h4_dvd_q1 : 4 ∣ q - 1 := dvd_trans (show 4 ∣ 2 ^ R by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) h2R_dvd
        have hq1_div4_ne : (q - 1) / 4 ≠ 0 := Nat.div_ne_zero_iff.2 ⟨by norm_num, Nat.le_of_dvd (by omega) h4_dvd_q1⟩
        have hfact_q1 : R ≤ (q - 1).factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hq1_ne).1 h2R_dvd
        have hfact_div4 : ((q - 1) / 4).factorization 2 = (q - 1).factorization 2 - 2 := by
          have heq : 4 * ((q - 1) / 4) = q - 1 := Nat.mul_div_cancel' h4_dvd_q1
          have h1 := congrArg (fun n : ℕ ↦ n.factorization 2) heq
          rw [Nat.factorization_mul (by norm_num) hq1_div4_ne, Finsupp.coe_add, Pi.add_apply] at h1
          have h4f : (4 : ℕ).factorization 2 = 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.coe_smul,
              Pi.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one]
          rw [h4f] at h1
          omega
        -- If `v_2(orderOf 2) ≤ (q - 1).factorization 2 - 2`, then `orderOf 2 ∣ (q - 1) / 4`!
        have hfact_gt : ((q - 1) / 4).factorization 2 < (orderOf (2 : ZMod q)).factorization 2 := by
          by_contra hle
          apply hord_ndvd
          rw [← Nat.factorization_le_iff_dvd hord_ne hq1_div4_ne]
          intro r
          by_cases hr2 : r = 2
          · subst hr2; omega
          · have h1 := (Nat.factorization_le_iff_dvd hord_ne hq1_ne).2 hord_dvd_q1 r
            have heq : 4 * ((q - 1) / 4) = q - 1 := Nat.mul_div_cancel' h4_dvd_q1
            have h2 := congrArg (fun n : ℕ ↦ n.factorization r) heq
            rw [Nat.factorization_mul (by norm_num) hq1_div4_ne, Finsupp.coe_add, Pi.add_apply] at h2
            have h4r : (4 : ℕ).factorization r = 0 := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.coe_smul,
                Pi.smul_apply, smul_eq_mul, Nat.Prime.factorization Nat.prime_two,
                Finsupp.single_eq_of_ne hr2, mul_zero]
            rw [h4r, zero_add] at h2
            omega
        exact (Nat.prime_two.pow_dvd_iff_le_factorization hord_ne).2 (by omega)
      · have hℓS : ℓ ∈ S_odd := by
          simp only [S_odd, Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨⟨v, hv, Nat.mem_primeFactors.2 ⟨hℓ_prime, by rw [hvq_eq]; exact dvd_pow_self ℓ f.2.ne',
            by rw [hvq_eq]; exact pow_ne_zero _ hℓ_prime.ne_zero⟩⟩, hℓ2⟩
        have hord_dvd_q1 : orderOf (ℓ : ZMod q) ∣ q - 1 :=
          orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (by
            intro h0; exact hq_ne_ℓ ((hℓ_prime.eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff ℓ q).1 h0)).resolve_left hq_prime.ne_one)))
        have hord_ndvd : ¬ orderOf (ℓ : ZMod q) ∣ (q - 1) / 2 := fun hdvd ↦
          hneg1_ne1 ((hℓ_quad ℓ hℓS).symm.trans (orderOf_dvd_iff_pow_eq_one.1 hdvd))
        have hq1_ne : q - 1 ≠ 0 := by have := hq_prime.two_le; omega
        have hord_ne : orderOf (ℓ : ZMod q) ≠ 0 := ne_of_gt (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨(f : ℕ) * d, mul_pos f.2 hd_pos, hℓ_pow1⟩))
        have h2_dvd_q1 : 2 ∣ q - 1 := dvd_trans (dvd_pow_self 2 (by omega : R ≠ 0)) h2R_dvd
        have hq1_div2_ne : (q - 1) / 2 ≠ 0 := Nat.div_ne_zero_iff.2 ⟨by norm_num, Nat.le_of_dvd (by omega) h2_dvd_q1⟩
        have hfact_q1 : R ≤ (q - 1).factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hq1_ne).1 h2R_dvd
        have hfact_div2 : ((q - 1) / 2).factorization 2 = (q - 1).factorization 2 - 1 := by
          have heq : 2 * ((q - 1) / 2) = q - 1 := Nat.mul_div_cancel' h2_dvd_q1
          have h1 := congrArg (fun n : ℕ ↦ n.factorization 2) heq
          rw [Nat.factorization_mul two_ne_zero hq1_div2_ne, Finsupp.coe_add, Pi.add_apply,
            Nat.Prime.factorization_self Nat.prime_two] at h1
          omega
        have hfact_gt : ((q - 1) / 2).factorization 2 < (orderOf (ℓ : ZMod q)).factorization 2 := by
          by_contra hle
          apply hord_ndvd
          rw [← Nat.factorization_le_iff_dvd hord_ne hq1_div2_ne]
          intro r
          by_cases hr2 : r = 2
          · subst hr2; omega
          · have h1 := (Nat.factorization_le_iff_dvd hord_ne hq1_ne).2 hord_dvd_q1 r
            have heq : 2 * ((q - 1) / 2) = q - 1 := Nat.mul_div_cancel' h2_dvd_q1
            have h2 := congrArg (fun n : ℕ ↦ n.factorization r) heq
            rw [Nat.factorization_mul two_ne_zero hq1_div2_ne, Finsupp.coe_add, Pi.add_apply,
              Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add] at h2
            omega
        exact (Nat.prime_two.pow_dvd_iff_le_factorization hord_ne).2 (by omega)
    exact dvd_trans h2R1_dvd_ord hord_dvd_fd
  have hf_le : (f : ℕ) ≤ fMax := by
    have hmin : v.q.minFac = ℓ := by rw [hvq_eq]; exact hℓ_prime.pow_minFac f.2.ne'
    have hfeq : v.q.factorization v.q.minFac = (f : ℕ) := by
      rw [hmin, hvq_eq, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hℓ_prime.factorization_self, mul_one]
    rw [← hfeq]
    exact Finset.le_sup (f := fun v : FinPlace K ↦ v.q.factorization v.q.minFac) hv
  have hf_fact_le : (f : ℕ).factorization 2 ≤ (f : ℕ) := by
    have h1 : 2 ^ ((f : ℕ).factorization 2) ≤ (f : ℕ) :=
      Nat.le_of_dvd f.2 (Nat.ordProj_dvd (f : ℕ) 2)
    have h2 : (f : ℕ).factorization 2 < 2 ^ ((f : ℕ).factorization 2) := Nat.lt_two_pow_self
    omega
  have hfd_fact : R - 1 ≤ ((f : ℕ) * d).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero f.ne_zero hd_pos.ne')).1 h2R1_dvd_fd
  rw [Nat.factorization_mul f.ne_zero hd_pos.ne', Finsupp.coe_add, Pi.add_apply] at hfd_fact
  have hR_ge : k + 2 + fMax ≤ R := le_max_right 3 _
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').2 (by omega)

/-- **General Hasse reciprocity law:** for EVERY finite Galois extension `L / K` of number fields
(cyclic or non-cyclic!), the global sum of local invariants vanishes on the image of
`unitsToIdelesH2 K L : H²(Gal(L / K), Lˣ) →+ H²(Gal(L / K), J_L)`. -/
theorem fullIdeleSumInv_unitsToIdelesH2 (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (α : (globalUnitsModule K L).H2) :
    fullIdeleSumInv K L (unitsToIdelesH2 K L α) = 0 := by
  classical
  set r : QZ := fullIdeleSumInv K L (unitsToIdelesH2 K L α)
  have hr_kill : Fintype.card Gal(L/K) • r = 0 := by
    dsimp only [r]
    rw [← map_nsmul, ← map_nsmul, DiscreteModule.card_smul_eq_zero_H2 (globalUnitsModule K L) α,
      map_zero, map_zero]
  have hord_dvd : addOrderOf r ∣ Fintype.card Gal(L/K) := addOrderOf_dvd_of_nsmul_eq_zero hr_kill
  have hord_one : addOrderOf r = 1 := by
    refine (addOrderOf r).eq_one_iff_not_exists_prime_dvd.2 fun p hp hp_dvd ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p Gal(L/K) := Classical.arbitrary (Sylow p Gal(L/K))
    let E : IntermediateField K L := IntermediateField.fixedField P.toSubgroup
    have : FiniteDimensional ℚ E := Module.Finite.trans K E
    have : NumberField E := ⟨⟩
    have hE_fix : E.fixingSubgroup = P.toSubgroup :=
      IntermediateField.fixingSubgroup_fixedField P.toSubgroup
    let eP : Gal(L/E) ≃* P.toSubgroup :=
      E.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hE_fix)
    have hP_gal : IsPGroup p Gal(L/E) := P.isPGroup.of_injective eP.toMonoidHom eP.injective
    obtain ⟨k, hk⟩ := hP_gal.exists_card_eq
    have hfinrank_EK : Module.finrank K E = P.toSubgroup.index := by
      have hmul := Module.finrank_mul_finrank K E L
      have hLE : Module.finrank E L = Nat.card P.toSubgroup := by
        rw [← IsGalois.card_aut_eq_finrank E L, Nat.card_congr eP.toEquiv]
      have hLK : Module.finrank K L = Nat.card Gal(L/K) := (IsGalois.card_aut_eq_finrank K L).symm
      have hidx := P.toSubgroup.card_mul_index
      rw [hLE, hLK, ← hidx, mul_comm] at hmul
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
    -- Restrict `α` to `E`: `resE α` is killed by `p ^ k`!
    let resE_units : (globalUnitsModule K L).H2 →+ (globalUnitsModule E L).H2 :=
      pairMapH2 (ρ := (globalUnitsModule K L).ρ) (ρ' := (globalUnitsModule E L).ρ)
        (galTowerIncl K E L) LinearMap.id (fun _ _ ↦ rfl)
    let resE_idele : (fullIdeleModule K L).H2 →+ (fullIdeleModule E L).H2 :=
      pairMapH2 (ρ := (fullIdeleModule K L).ρ) (ρ' := (fullIdeleModule E L).ρ)
        (galTowerIncl K E L) LinearMap.id (fun _ _ ↦ rfl)
    have hres_kill : p ^ k • resE_units α = 0 := by
      rw [← hk, Nat.card_eq_fintype_card]
      exact DiscreteModule.card_smul_eq_zero_H2 (globalUnitsModule E L) (resE_units α)
    have hcomm : unitsToIdelesH2 E L (resE_units α) = resE_idele (unitsToIdelesH2 K L α) := by
      induction α using Submodule.Quotient.induction_on with | H z => rfl
    have hres_zero : fullIdeleSumInv E L (unitsToIdelesH2 E L (resE_units α)) = 0 := by
      algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap E L)]
      let S : Finset (FinPlace E) := (finite_support_baseFinInv E (unitsToIdelesH2 E L (resE_units α))).toFinset
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨M, _, _, _, _, hM_cpx, hM_fin⟩ := exists_cyclic_splitting_two E k S
        exact fullIdeleSumInv_unitsToIdelesH2_of_cyclic_splitting E (resE_units α) hres_kill M
          (fun v hv ↦ hM_fin v ((Set.Finite.mem_toFinset _).2 hv)) (fun _ ↦ hM_cpx)
      · obtain ⟨M, _, _, _, _, hM_fin⟩ := exists_cyclic_splitting_odd E hp hp2 k S
        exact fullIdeleSumInv_unitsToIdelesH2_of_cyclic_splitting E (resE_units α) hres_kill M
          (fun v hv ↦ hM_fin v ((Set.Finite.mem_toFinset _).2 hv))
          (fun hev ↦ absurd ((hp.eq_one_or_self_of_dvd 2
            (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.1 hev))).resolve_left
            Nat.prime_two.ne_one).symm hp2)
    have hEK_kill : Module.finrank K E • r = 0 := by
      rw [← fullIdeleSumInv_res_tower K E (unitsToIdelesH2 K L α)]
      exact (congrArg (fullIdeleSumInv E L) hcomm.symm).trans hres_zero
    have hp_dvd_idx : p ∣ P.toSubgroup.index := by
      rw [← hfinrank_EK]
      exact hp_dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero hEK_kill)
    exact P.not_dvd_index hp_dvd_idx
  have hr1 : addOrderOf r • r = 0 := addOrderOf_nsmul_eq_zero r
  rwa [hord_one, one_smul] at hr1

end CyclotomicSplitting

end GeneralHasseReciprocity

/-! ## Section 5: Global invariant map, global fundamental class, and local-global compatibility -/

section GlobalClassFormationMain

set_option maxHeartbeats 600000

/-- Helper: for any `n ≥ 1`, `QZ.ofZMod n 1` has exact additive order `n` in `QZ`. -/
private lemma addOrderOf_ofZMod_one {n : ℕ} (hn : 0 < n) :
    addOrderOf (QZ.ofZMod n (1 : ZMod n)) = n := by
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : n • QZ.ofZMod n (1 : ZMod n) = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero h1) ?_
  have h2 : addOrderOf (QZ.ofZMod n (1 : ZMod n)) • QZ.ofZMod n (1 : ZMod n) = 0 :=
    addOrderOf_nsmul_eq_zero _
  rw [← map_nsmul, nsmul_eq_mul, mul_one] at h2
  have h3 : (addOrderOf (QZ.ofZMod n (1 : ZMod n)) : ZMod n) = 0 :=
    QZ.ofZMod_injective (h2.trans (map_zero _).symm)
  exact (ZMod.natCast_eq_zero_iff _ n).1 h3

/-- Helper: for any `m, n ≥ 1`, `m • QZ.ofZMod (n * m) 1 = QZ.ofZMod n 1`. -/
private lemma nsmul_ofZMod_mul_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    m • QZ.ofZMod (n * m) (1 : ZMod (n * m)) = QZ.ofZMod n (1 : ZMod n) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n * m) := ⟨(mul_pos hn hm).ne'⟩
  rw [← map_nsmul, nsmul_eq_mul, mul_one, QZ.ofZMod_apply, QZ.ofZMod_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have h10 : (1 : ZMod 1) = 0 := Subsingleton.elim 1 0
    have hm0 : (m : ZMod (1 * m)) = 0 := by rw [one_mul, ZMod.natCast_self]
    rw [h10, hm0, ZMod.val_zero, ZMod.val_zero, Nat.cast_zero, zero_div, zero_div]
  · have h1lt : 1 < n := by omega
    have hmlt : m < n * m := lt_mul_of_one_lt_left hm h1lt
    rw [ZMod.val_natCast_of_lt hmlt, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt]
    congr 1
    push_cast
    field_simp [(Nat.cast_ne_zero.2 hn.ne'), (Nat.cast_ne_zero.2 hm.ne')]

/-- **Cyclic global invariant map:** for every cyclic finite Galois extension `M / K` of number
fields, `idelesToClassesH2 K M` is surjective onto `H²(Gal(M / K), C_M)`, and there is an
injective homomorphism `inv : H²(Gal(M / K), C_M) →+ QZ` with range `{r | [M : K] • r = 0}`
satisfying `inv (idelesToClassesH2 K M β) = fullIdeleSumInv K M β`. -/
private lemma exists_cyclic_globalInv (K : Type) {M : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] [hcyc : IsCyclic Gal(M/K)] :
    Surjective (idelesToClassesH2 K M) ∧
    ∃ inv : (ideleClassModule K M).H2 →+ QZ,
      Injective inv ∧
      (∀ r : QZ, r ∈ inv.range ↔ Module.finrank K M • r = 0) ∧
      (∀ β : (fullIdeleModule K M).H2, inv (idelesToClassesH2 K M β) = fullIdeleSumInv K M β) := by
  classical
  -- Step 1: by `New.chebotarev`, find an inert finite place `w` of `M` (`finDecompGal K w = ⊤`),
  -- giving `γ₀ ∈ H²(Gal(M/K), J_M)` with `fullIdeleSumInv K M γ₀ = QZ.ofZMod [M : K] 1`!
  have hex_gen : ∃ γ₀ : (fullIdeleModule K M).H2,
      fullIdeleSumInv K M γ₀ = QZ.ofZMod (Module.finrank K M) 1 := by
    algebraize [Ω.fieldEmb M, (Ω.fieldEmb M).comp (algebraMap K M)]
    obtain ⟨resM, hresM⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(M/K),
        ∀ (g : Gal(Ω/K)) (x : M), algebraMap M Ω (φ g • x) = g • algebraMap M Ω x :=
      exists_galois_restrict _ _ (algebraMap M Ω) (by simp [← IsScalarTower.algebraMap_apply])
    have hresM_surj : Surjective resM := fun τ ↦ by
      let g : Gal(Ω/K) := τ.liftNormal Ω
      refine ⟨g, AlgEquiv.ext fun x ↦ (algebraMap M Ω).injective ?_⟩
      exact (hresM g x).trans (AlgEquiv.liftNormal_commutes τ Ω x)
    obtain ⟨σ₀, hσ₀⟩ := hcyc.exists_generator
    obtain ⟨g₀, hg₀⟩ := hresM_surj σ₀
    let W : Set Gal(Ω/K) := resM ⁻¹' {σ₀}
    have hW_open : IsOpen W := (isOpen_discrete ({σ₀} : Set Gal(M/K))).preimage resM.continuous_toFun
    obtain ⟨v, -, -, A, hAv, σ, hσW, hσ_frob, -⟩ :=
      chebotarev (K := K) hW_open ⟨g₀, hg₀⟩ Set.finite_empty
    obtain ⟨w, hw_over, _⟩ := hAv.exists_above (L := M)
    have hσ_mem : σ₀ ∈ finDecompGal K w := by
      have hres_σ : resM σ = σ₀ := hσW
      rw [← hres_σ]
      change FinPlace.comap (resM σ).toRingHom w = w
      have hw_g : IsPlaceOver A (FinPlace.comap (resM σ).toRingHom w) := fun y ↦ by
        have h1 := hw_over (RingOfIntegers.mapRingHom (resM σ).toRingHom y)
        change A.valuation (algebraMap M Ω (resM σ (y : M))) < 1 ↔ _ at h1
        rw [show algebraMap M Ω (resM σ (y : M)) = σ • algebraMap M Ω (y : M) from hresM σ y] at h1
        have hsmul := smul_apply_smul_lt_one_iff (A := A) σ (x := algebraMap M Ω (y : M))
        have hσA : σ • A = A := hσ_frob.mem_decompGroup
        rw [hσA] at hsmul
        exact hsmul.symm.trans h1
      exact (hw_over.unique hw_g).symm
    have hfull : finDecompGal K w = ⊤ := eq_top_iff.2 fun τ _ ↦ by
      obtain ⟨m, rfl⟩ := hσ₀ τ
      exact (finDecompGal K w).zpow_mem hσ_mem m
    let eG : Gal(M/K) →ₜ* finDecompGal K w :=
      { toFun := fun g ↦ ⟨g, hfull.symm ▸ Subgroup.mem_top g⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_of_discreteTopology }
    refine ⟨pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ) (ρ' := (fullIdeleModule K M).ρ)
        eG (finPlaceToIdele K w)
        (fun g x ↦ finPlaceToIdele_equivariant K w ⟨g, hfull.symm ▸ Subgroup.mem_top g⟩ x)
        (localFinFundamentalClass K w), ?_⟩
    rw [fullIdeleSumInv_finPlaceToIdele K hfull (localFinFundamentalClass K w),
      localFinInv_localFinFundamentalClass K w]
    have hcard : Nat.card (finDecompGal K w) = Module.finrank K M := by
      rw [hfull, Nat.card_congr (Subgroup.topEquiv (G := Gal(M/K))).toEquiv]
      exact IsGalois.card_aut_eq_finrank K M
    rw [hcard]
  obtain ⟨γ₀, hγ₀⟩ := hex_gen
  -- Step 2: `ker (idelesToClassesH2 K M) ≤ ker (fullIdeleSumInv K M)`, so `fullIdeleSumInv`
  -- descends to `range (idelesToClassesH2 K M)`!
  have hker_le : (idelesToClassesH2 K M).ker ≤ (fullIdeleSumInv K M).ker := by
    intro β hβ
    obtain ⟨α, rfl⟩ := (exact_unitsToIdelesH2_idelesToClassesH2 K β).1 hβ
    exact fullIdeleSumInv_unitsToIdelesH2_of_isCyclic K α
  let invR : (idelesToClassesH2 K M).range →+ QZ :=
    (QuotientAddGroup.lift (idelesToClassesH2 K M).ker (fullIdeleSumInv K M) hker_le).comp
      (QuotientAddGroup.quotientKerEquivRange (idelesToClassesH2 K M)).symm.toAddMonoidHom
  have hinvR_apply (β : (fullIdeleModule K M).H2) :
      invR ⟨idelesToClassesH2 K M β, ⟨β, rfl⟩⟩ = fullIdeleSumInv K M β := by
    dsimp only [invR]
    have hsymm : (QuotientAddGroup.quotientKerEquivRange (idelesToClassesH2 K M)).symm
        ⟨idelesToClassesH2 K M β, ⟨β, rfl⟩⟩ = QuotientAddGroup.mk β := by
      apply (QuotientAddGroup.quotientKerEquivRange (idelesToClassesH2 K M)).injective
      rw [AddEquiv.apply_symm_apply]; rfl
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hsymm, QuotientAddGroup.lift_mk]
  -- `invR` maps `range (idelesToClassesH2 K M)` onto a subgroup containing `QZ.ofZMod [M : K] 1`
  -- (which has order `[M : K]`), while `#H²(Gal(M/K), C_M) = [M : K]`!
  have hcard_H2 := card_H2_ideleClassModule_eq_finrank_of_isCyclic K (L := M)
  have : Finite (ideleClassModule K M).H2 := hcard_H2.1
  have : NeZero (Module.finrank K M) := ⟨Module.finrank_pos.ne'⟩
  let eGen : ZMod (Module.finrank K M) →+ (idelesToClassesH2 K M).range :=
    ZMod.lift (Module.finrank K M) ⟨zmultiplesHom _ ⟨idelesToClassesH2 K M γ₀, ⟨γ₀, rfl⟩⟩, by
      apply Subtype.ext
      change (Module.finrank K M : ℤ) • idelesToClassesH2 K M γ₀ = 0
      rw [natCast_zsmul, ← IsGalois.card_aut_eq_finrank K M, Nat.card_eq_fintype_card]
      exact DiscreteModule.card_smul_eq_zero_H2 (ideleClassModule K M) _⟩
  have heGen_inj : Injective eGen := by
    have hcomp : ∀ a : ZMod (Module.finrank K M), invR (eGen a) = QZ.ofZMod (Module.finrank K M) a := by
      intro a
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      have h1 : eGen (k : ZMod (Module.finrank K M)) = k • ⟨idelesToClassesH2 K M γ₀, ⟨γ₀, rfl⟩⟩ := by
        simp [eGen]
      rw [h1, map_zsmul, hinvR_apply, hγ₀, ← map_zsmul, zsmul_eq_mul, mul_one]
    intro a₁ a₂ h
    exact QZ.ofZMod_injective ((hcomp a₁).symm.trans ((congrArg invR h).trans (hcomp a₂)))
  have hcard_ge : Module.finrank K M ≤ Nat.card (idelesToClassesH2 K M).range := by
    have : NeZero (Module.finrank K M) := ⟨Module.finrank_pos.ne'⟩
    calc Module.finrank K M = Nat.card (ZMod (Module.finrank K M)) := (Nat.card_zmod _).symm
      _ ≤ Nat.card (idelesToClassesH2 K M).range := Nat.card_le_card_of_injective eGen heGen_inj
  have hcard_le : Nat.card (idelesToClassesH2 K M).range ≤ Module.finrank K M :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hcard_H2.2
  have hsurj : Surjective (idelesToClassesH2 K M) := by
    have htop : (idelesToClassesH2 K M).range = ⊤ := by
      have : Fintype (ideleClassModule K M).H2 := Fintype.ofFinite _
      have : Fintype (idelesToClassesH2 K M).range := Fintype.ofFinite _
      have hEq : Fintype.card (idelesToClassesH2 K M).range = Fintype.card (ideleClassModule K M).H2 := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_H2.2]
        exact le_antisymm hcard_le hcard_ge
      rw [eq_top_iff]
      intro x _
      have hbij : Bijective (Subtype.val : (idelesToClassesH2 K M).range → (ideleClassModule K M).H2) :=
        (Fintype.bijective_iff_injective_and_card _).2 ⟨Subtype.val_injective, hEq⟩
      obtain ⟨y, hy⟩ := hbij.2 x
      exact hy ▸ y.2
    intro x
    exact (AddMonoidHom.mem_range.1 (htop.symm ▸ trivial))
  -- Define `inv` on all of `H²(Gal(M/K), C_M)`!
  let inv : (ideleClassModule K M).H2 →+ QZ :=
    { toFun := fun x ↦ invR ⟨x, hsurj x⟩
      map_zero' := map_zero invR
      map_add' := fun x y ↦ map_add invR ⟨x, hsurj x⟩ ⟨y, hsurj y⟩ }
  have hinv_comp (β : (fullIdeleModule K M).H2) : inv (idelesToClassesH2 K M β) = fullIdeleSumInv K M β :=
    hinvR_apply β
  -- `eGen'` is a bijection `ZMod [M : K] ≃+ H²(Gal(M/K), C_M)` with `inv (eGen' a) = QZ.ofZMod [M:K] a`!
  let eGen' : ZMod (Module.finrank K M) →+ (ideleClassModule K M).H2 :=
    (AddSubgroup.subtype _).comp eGen
  have : NeZero (Module.finrank K M) := ⟨Module.finrank_pos.ne'⟩
  have heGen'_bij : Bijective eGen' := by
    have : Fintype (ideleClassModule K M).H2 := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨Subtype.val_injective.comp heGen_inj, ?_⟩
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_H2.2]
  have hinv_eGen' (a : ZMod (Module.finrank K M)) :
      inv (eGen' a) = QZ.ofZMod (Module.finrank K M) a := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    have h1 : eGen' (k : ZMod (Module.finrank K M)) = k • idelesToClassesH2 K M γ₀ := by
      simp [eGen', eGen]
    rw [h1, map_zsmul, hinv_comp, hγ₀, ← map_zsmul, zsmul_eq_mul, mul_one]
  refine ⟨hsurj, inv, ?_, ?_, hinv_comp⟩
  · intro x₁ x₂ h
    obtain ⟨a₁, rfl⟩ := heGen'_bij.2 x₁
    obtain ⟨a₂, rfl⟩ := heGen'_bij.2 x₂
    rw [hinv_eGen', hinv_eGen'] at h
    exact congrArg eGen' (QZ.ofZMod_injective h)
  · intro r
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := heGen'_bij.2 x
      rw [hinv_eGen', ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
    · intro hr
      obtain ⟨a, ha⟩ := QZ.exists_ofZMod hr
      exact ⟨eGen' a, (hinv_eGen' a).trans ha⟩

/-- **Existence of a cyclic extension of degree divisible by `n`:** for any number field `K ⊆ Ω`
and any `n ≥ 1`, there is a cyclic finite Galois extension `M / K` inside `Ω` with
`n ∣ Module.finrank K M`. -/
private lemma exists_cyclic_extension_dvd_finrank (K : Type) [Field K] [NumberField K]
    [Algebra K Ω] {n : ℕ} (hn : 0 < n) :
    ∃ (M : IntermediateField K Ω) (_ : FiniteDimensional K M) (_ : NumberField M)
      (_ : IsGalois K M) (_ : IsCyclic Gal(M/K)),
      n ∣ Module.finrank K M := by
  classical
  let D : ℕ := n * Module.finrank ℚ K
  have hD_pos : 0 < D := mul_pos hn Module.finrank_pos
  have : NeZero D := ⟨hD_pos.ne'⟩
  -- By `New.chebotarev` over `ℚ`, find a prime `q ∤ D` with `q ≡ 1 [MOD D]`!
  let W : Set Gal(Ω/ℚ) := (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω D).ker
  have hW_open : IsOpen W := (Fact.out : (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω D).ker.IsOpen)
  let S_bad : Finset (FinPlace ℚ) :=
    D.primeFactors.attach.image fun p ↦ ratPlace (Nat.prime_of_mem_primeFactors p.2)
  obtain ⟨v, hv_notMem, hq_prime, A, hAv, σ, hσW, hσ_frob, -⟩ :=
    chebotarev (K := ℚ) hW_open ⟨1, Subgroup.one_mem _⟩ (Finset.finite_toSet S_bad)
  let q := v.q
  have hv_eq : v = ratPlace hq_prime := by
    by_contra hne
    have hq_mem : (q : 𝓞 ℚ) ∈ v.asIdeal :=
      hAv.valuation_natCast_lt_one_iff.1 hAv.valuation_q_lt_one
    exact hne (v.ext ((prime_dvd_prime_iff_eq v.prime (ratPlace hq_prime).prime).1
      (Ideal.dvd_span_singleton.2 hq_mem)))
  have hq_ndvd_D : ¬ q ∣ D := fun hd ↦ hv_notMem <| by
    have hmem : q ∈ D.primeFactors := Nat.mem_primeFactors.2 ⟨hq_prime, hd, hD_pos.ne'⟩
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨⟨q, hmem⟩, Finset.mem_attach _ _, hv_eq.symm⟩
  have hA_D : A.valuation (D : Ω) = 1 := by
    refine hAv.valuation_natCast_eq_one_iff.2 fun hmem ↦ hq_ndvd_D ?_
    rw [hv_eq] at hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hmem
    have hq' : (D : ℚ) = (q : ℚ) * (c : ℚ) := by
      simpa using congrArg (algebraMap (𝓞 ℚ) ℚ) hc
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 c.2
    have hcz : (c : ℚ) = (z : ℚ) := hz.symm
    rw [hcz] at hq'
    exact Int.natCast_dvd_natCast.1 ⟨z, by exact_mod_cast hq'⟩
  have hD_dvd_q1 : D ∣ q - 1 :=
    (Nat.modEq_iff_dvd' hq_prime.one_le).1 ((hσ_frob.mem_ker_cyclotomicCharMod_iff hA_D).1 hσW).symm
  -- Take `M := fixedFieldOf (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q).ker`!
  have : Fact q.Prime := ⟨hq_prime⟩
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  let U : Subgroup Gal(Ω/K) := (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q).ker
  have hU_open : Fact U.IsOpen := inferInstance
  have hU_norm : U.Normal := MonoidHom.normal_ker _
  let M : IntermediateField K Ω := fixedFieldOf U
  have : FiniteDimensional K M := finiteDimensional_fixedFieldOf U
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hNormM : Normal K M := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro τ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    intro ⟨g, hg⟩
    have hconj : τ⁻¹ * g * τ ∈ U := by simpa [mul_assoc] using hU_norm.conj_mem g hg τ⁻¹
    have hfix : (τ⁻¹ * g * τ) • x = x := hx ⟨τ⁻¹ * g * τ, hconj⟩
    have h2 := congrArg (τ • ·) hfix
    simpa [mul_smul] using h2
  have : IsGalois K M := ⟨⟩
  have hfixM : fixingSubgroup Gal(Ω/K) (Set.range (algebraMap M Ω)) = U := by
    rw [show Set.range (algebraMap M Ω) = (M : Set Ω) from Subtype.range_coe]
    exact fixingSubgroup_fixedFieldOf U
  obtain ⟨resM, hresM⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(M/K),
      ∀ (g : Gal(Ω/K)) (x : M), algebraMap M Ω (φ g • x) = g • algebraMap M Ω x :=
    exists_galois_restrict _ _ (algebraMap M Ω) (by simp [← IsScalarTower.algebraMap_apply])
  have hresM_surj : Surjective resM := fun τ ↦ by
    let g : Gal(Ω/K) := τ.liftNormal Ω
    refine ⟨g, AlgEquiv.ext fun x ↦ (algebraMap M Ω).injective ?_⟩
    exact (hresM g x).trans (AlgEquiv.liftNormal_commutes τ Ω x)
  have hresM_ker : resM.toMonoidHom.ker = U := by
    rw [← hfixM]
    ext g
    simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_fixingSubgroup_iff,
      Set.forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
    refine forall_congr' fun x ↦ ?_
    rw [← hresM g x, (algebraMap M Ω).injective.eq_iff]; rfl
  let embCyc : Gal(M/K) →* (ZMod q)ˣ :=
    (QuotientGroup.lift U (cyclotomicCharMod (Γ := Gal(Ω/K)) Ω q) fun _ hg ↦ hg).comp
      ((QuotientGroup.quotientMulEquivOfEq hresM_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective resM.toMonoidHom hresM_surj)).symm.toMonoidHom
  have hembCyc_inj : Injective embCyc := by
    dsimp only [embCyc]; rw [MonoidHom.coe_comp]
    refine Injective.comp ?_ (MulEquiv.injective _)
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with | H g =>
    exact (QuotientGroup.eq_one_iff _).2 hx
  have : IsCyclic Gal(M/K) := isCyclic_of_injective embCyc hembCyc_inj
  -- Since `cycloField q ≤ M.restrictScalars ℚ` and `[cycloField q : ℚ] = q - 1`,
  -- `q - 1 ∣ [M : ℚ] = [K : ℚ] * [M : K]`, hence `n ∣ [M : K]`!
  have hle_cyc : cycloField q ≤ M.restrictScalars ℚ := fun x hx g ↦
    hx ⟨g.1.restrictScalars ℚ, g.2⟩
  let : Algebra (cycloField q) M := (IntermediateField.inclusion hle_cyc).toAlgebra
  have : IsScalarTower ℚ (cycloField q) M := IsScalarTower.of_algebraMap_eq' rfl
  have hfin_cyc : Module.finrank ℚ (cycloField q) = q - 1 := by
    rw [finrank_fixedFieldOf (cycloGalGroup q)]
    have hsurj : Surjective (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω q) := cyclotomicCharMod_surjective q
    have hidx : (cycloGalGroup q).index = Nat.card (ZMod q)ˣ := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
        (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω q) hsurj).toEquiv]
      rfl
    rw [hidx, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq_prime]
  have hq1_dvd_M : q - 1 ∣ Module.finrank ℚ M := by
    rw [← hfin_cyc, ← Module.finrank_mul_finrank ℚ (cycloField q) M]
    exact dvd_mul_right _ _
  have hD_dvd_M : n * Module.finrank ℚ K ∣ Module.finrank ℚ K * Module.finrank K M := by
    rw [Module.finrank_mul_finrank ℚ K M]
    exact dvd_trans hD_dvd_q1 hq1_dvd_M
  have hn_dvd : n ∣ Module.finrank K M := by
    rw [mul_comm n] at hD_dvd_M
    exact (mul_dvd_mul_iff_left Module.finrank_pos.ne').1 hD_dvd_M
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, hn_dvd⟩

/-- If two full-idele 2-cohomology classes have the same image in `H²(Gal(L / K), C_L)`, then they
have the same sum of local invariants. -/
private lemma fullIdeleSumInv_eq_of_idelesToClassesH2_eq (K : Type) {L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (β₁ β₂ : (fullIdeleModule K L).H2)
    (h : idelesToClassesH2 K L β₁ = idelesToClassesH2 K L β₂) :
    fullIdeleSumInv K L β₁ = fullIdeleSumInv K L β₂ := by
  have h0 : idelesToClassesH2 K L (β₁ - β₂) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨α, hα⟩ := (exact_unitsToIdelesH2_idelesToClassesH2 K _).1 h0
  have hsum : fullIdeleSumInv K L (β₁ - β₂) = 0 := by
    rw [← hα]; exact fullIdeleSumInv_unitsToIdelesH2 K α
  rw [map_sub, sub_eq_zero] at hsum
  exact hsum

/-- Canonical inflation map `H²(Gal(L / K), C_L) →+ H²(Gal(L' / K), C_{L'})` for a Galois tower
`K ⊆ L ⊆ L'`. -/
def ideleClassInfH2 (K L L' : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] :
    (ideleClassModule K L).H2 →+ (ideleClassModule K L').H2 :=
  pairMapH2 (ρ := (ideleClassModule K L).ρ) (ρ' := (ideleClassModule K L').ρ)
    (galTowerSurj K L L') (ideleClassIncl L L').toAdditive.toIntLinearMap fun σ x ↦
      (Additive.toMul (α := IdeleClassGroup (𝓞 L') L')).injective
        (ideleClassIncl_ideleClassAut K L L' (σ.restrictNormal L) σ
          (fun y ↦ AlgEquiv.restrictNormal_commutes σ L y) (Additive.toMul x))

/-- Transitivity of `ideleClassInfH2` in a tower `K ⊆ A ⊆ B ⊆ C` of finite Galois extensions. -/
private lemma ideleClassInfH2_comp (K A B C : Type) [Field K] [NumberField K]
    [Field A] [NumberField A] [Field B] [NumberField B] [Field C] [NumberField C]
    [Algebra K A] [Algebra A B] [Algebra B C] [Algebra K B] [Algebra A C] [Algebra K C]
    [IsScalarTower K A B] [IsScalarTower K B C] [IsScalarTower K A C] [IsScalarTower A B C]
    [IsGalois K A] [IsGalois K B] [IsGalois K C] (x : (ideleClassModule K A).H2) :
    ideleClassInfH2 K B C (ideleClassInfH2 K A B x) = ideleClassInfH2 K A C x := by
  induction x using Submodule.Quotient.induction_on with | H z =>
  apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
  have hgal (σ : Gal(C/K)) : (σ.restrictNormal B).restrictNormal A = σ.restrictNormal A :=
    AlgEquiv.ext fun y ↦ (algebraMap A C).injective <| by
      rw [IsScalarTower.algebraMap_apply A B C, AlgEquiv.restrictNormal_commutes (σ.restrictNormal B) A,
        AlgEquiv.restrictNormal_commutes σ B, ← IsScalarTower.algebraMap_apply A B C,
        AlgEquiv.restrictNormal_commutes σ A]
  have hincl (c : IdeleClassGroup (𝓞 A) A) :
      ideleClassIncl B C (ideleClassIncl A B c) = ideleClassIncl A C c := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ c
    apply congrArg QuotientGroup.mk; apply Units.ext; apply Prod.ext
    · funext w
      have hbelow : (w.comap (algebraMap B C)).comap (algebraMap A B) = w.comap (algebraMap A C) := by
        rw [← InfinitePlace.comap_comp]; congr 1; exact (IsScalarTower.algebraMap_eq A B C).symm
      change infCompletionIncl B w (infCompletionIncl A (w.comap (algebraMap B C))
          (b.val.1 ((w.comap (algebraMap B C)).comap (algebraMap A B)))) =
        infCompletionIncl A w (b.val.1 (w.comap (algebraMap A C)))
      have haux : ∀ (v' : InfinitePlace A) (hv' : v' = w.comap (algebraMap A C))
          (f : v'.Completion →+* (w.comap (algebraMap B C)).Completion) (hf : Continuous f)
          (hc : ∀ t : WithAbs v'.1, f t = ((WithAbs.map v'.1 (w.comap (algebraMap B C)).1 (algebraMap A B) t : _) : _))
          (z : (w.comap (algebraMap A C)).Completion),
          infCompletionIncl B w (f (hv'.symm ▸ z)) = infCompletionIncl A w z := by
        rintro _ rfl f hf hc z
        have hEq : (infCompletionIncl B w).comp f = infCompletionIncl A w := by
          apply DFunLike.ext'
          exact AbsoluteValue.Completion.ext ((continuous_infCompletionIncl B w).comp hf)
            (continuous_infCompletionIncl A w) fun t ↦ by
              rw [RingHom.comp_apply, hc t, infCompletionIncl_coe, infCompletionIncl_coe]
              congr 1; apply (WithAbs.equiv w.1).injective
              exact (IsScalarTower.algebraMap_apply A B C t.ofAbs).symm
        exact RingHom.congr_fun hEq z
      have harg : b.val.1 ((w.comap (algebraMap B C)).comap (algebraMap A B)) =
          hbelow.symm ▸ b.val.1 (w.comap (algebraMap A C)) := by
        have h1 : ∀ (u' : InfinitePlace A) (h : u' = w.comap (algebraMap A C)),
            b.val.1 u' = h.symm ▸ b.val.1 (w.comap (algebraMap A C)) := by rintro _ rfl; rfl
        exact h1 _ hbelow
      rw [harg]
      exact haux _ hbelow (infCompletionIncl A _) (continuous_infCompletionIncl A _)
        (infCompletionIncl_coe A _) _
    · apply Subtype.ext; funext (w : FinPlace C)
      change finAdeleIncl B C (finAdeleIncl A B b.val.2) w = finAdeleIncl A C b.val.2 w
      rw [adeleMap_apply (algebraMap B C) rfl, adeleMap_apply (algebraMap A B) rfl,
        adeleMap_apply (algebraMap A C) rfl]
      have hbelow : FinPlace.comap (algebraMap A B) (FinPlace.below B w) = FinPlace.below A w := by
        ext1; change (w.asIdeal.comap _).comap _ = w.asIdeal.comap _
        rw [Ideal.comap_comap]
        congr 1
        exact RingHom.ext fun x ↦ (IsScalarTower.algebraMap_apply (𝓞 A) (𝓞 B) (𝓞 C) x).symm
      have haux : ∀ (v' : FinPlace A) (hv' : v' = FinPlace.below A w)
          (hl : FinPlace.comap (algebraMap A B) (FinPlace.below B w) = v'),
          locMap (algebraMap B C) rfl (locMap (algebraMap A B) hl (b.val.2 v')) =
            locMap (algebraMap A C) rfl (b.val.2 (FinPlace.below A w)) := by
        rintro _ rfl hl
        have hEq : (locMap (algebraMap B C) rfl).comp (locMap (algebraMap A B) hl) =
            locMap (algebraMap A C) rfl :=
          RingHom.ext <| ((FinPlace.below A w).denseRange_algebraMap A).eq (fun y ↦ by
            rw [RingHom.comp_apply, locMap_algebraMap, locMap_algebraMap, locMap_algebraMap,
              ← IsScalarTower.algebraMap_apply A B C])
            ((continuous_locMap _ _).comp (continuous_locMap _ _)) (continuous_locMap _ _)
        exact RingHom.congr_fun hEq _
      exact haux _ hbelow rfl
  change Additive.ofMul (ideleClassIncl B C (ideleClassIncl A B
    (Additive.toMul (z.1 ((σ₁.restrictNormal B).restrictNormal A, (σ₂.restrictNormal B).restrictNormal A))))) =
    Additive.ofMul (ideleClassIncl A C (Additive.toMul (z.1 (σ₁.restrictNormal A, σ₂.restrictNormal A))))
  rw [hgal σ₁, hgal σ₂, hincl]

/-- Canonical restriction map `H²(Gal(L / K), C_L) →+ H²(Gal(L / M), C_L)` for a tower
`K ⊆ M ⊆ L`. -/
def ideleClassResH2 (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K L] [IsGalois M L] :
    (ideleClassModule K L).H2 →+ (ideleClassModule M L).H2 :=
  pairMapH2 (ρ := (ideleClassModule K L).ρ) (ρ' := (ideleClassModule M L).ρ)
    (galTowerIncl K M L) LinearMap.id (fun _ _ ↦ rfl)

/-- Helper: compositum `A ⊔ B` of two finite Galois intermediate fields of `Ω / K` is finite
Galois over `K`. -/
private lemma finiteDimensional_and_normal_sup (K : Type) [Field K] [NumberField K] [Algebra K Ω]
    (A B : IntermediateField K Ω) [FiniteDimensional K A] [FiniteDimensional K B]
    [Normal K A] [Normal K B] :
    FiniteDimensional K (A ⊔ B : IntermediateField K Ω) ∧
      Normal K (A ⊔ B : IntermediateField K Ω) := by
  classical
  have hfin : FiniteDimensional K (A ⊔ B : IntermediateField K Ω) := by
    obtain ⟨a, ha⟩ := Field.exists_primitive_element K A
    obtain ⟨b, hb⟩ := Field.exists_primitive_element K B
    have hsup : (A ⊔ B : IntermediateField K Ω) = IntermediateField.adjoin K ({(a : Ω), (b : Ω)} : Set Ω) := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · intro x hx
          have hx' : (⟨x, hx⟩ : A) ∈ IntermediateField.adjoin K ({a} : Set A) := by rw [ha]; trivial
          have hle : IntermediateField.adjoin K ({a} : Set A) ≤
              (IntermediateField.adjoin K ({(a : Ω), (b : Ω)} : Set Ω)).comap A.val :=
            IntermediateField.adjoin_le_iff.2 (by
              rintro _ rfl; exact IntermediateField.subset_adjoin K _ (Set.mem_insert _ _))
          exact hle hx'
        · intro x hx
          have hx' : (⟨x, hx⟩ : B) ∈ IntermediateField.adjoin K ({b} : Set B) := by rw [hb]; trivial
          have hle : IntermediateField.adjoin K ({b} : Set B) ≤
              (IntermediateField.adjoin K ({(a : Ω), (b : Ω)} : Set Ω)).comap B.val :=
            IntermediateField.adjoin_le_iff.2 (by
              rintro _ rfl; exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl))
          exact hle hx'
      · refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (rfl | rfl)
        · exact le_sup_left (a := A) (b := B) a.2
        · exact le_sup_right (a := A) (b := B) b.2
    rw [hsup]
    have : Finite ({(a : Ω), (b : Ω)} : Set Ω) := Set.toFinite _
    exact IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact Algebra.IsIntegral.isIntegral (R := K) (a : Ω)
      · exact Algebra.IsIntegral.isIntegral (R := K) (b : Ω)
  have hnorm : Normal K (A ⊔ B : IntermediateField K Ω) := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro σ y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hle : (A ⊔ B : IntermediateField K Ω) ≤ (A ⊔ B : IntermediateField K Ω).comap σ.toAlgHom := by
      refine sup_le ?_ ?_
      · intro z hz
        exact le_sup_left (a := A) (b := B)
          (IntermediateField.normal_iff_forall_map_le'.1 (inferInstance : Normal K A) σ ⟨z, hz, rfl⟩)
      · intro z hz
        exact le_sup_right (a := A) (b := B)
          (IntermediateField.normal_iff_forall_map_le'.1 (inferInstance : Normal K B) σ ⟨z, hz, rfl⟩)
    exact hle hx
  exact ⟨hfin, hnorm⟩

set_option maxHeartbeats 800000 in
/-- **Canonical global invariant existence:** for EVERY finite Galois extension `L / K` of number
fields, there exists an injective homomorphism `inv : H²(Gal(L / K), C_L) →+ QZ` whose range is
`{r : QZ | [L : K] • r = 0}`, satisfying BOTH:
1. For EVERY finite Galois `L' / K` extending `L` and EVERY `α ∈ H²(Gal(L / K), C_L)` and
   `β' ∈ H²(Gal(L' / K), J_{L'})`, if `ideleClassInfH2 K L L' α = idelesToClassesH2 K L' β'`,
   then `inv α = fullIdeleSumInv K L' β'`;
2. There EXISTS a finite Galois extension `L' / K` (with `L' : Type`) extending `L` such that
   every `α ∈ H²(Gal(L / K), C_L)` inflates into the image of `idelesToClassesH2 K L'`. -/
private lemma exists_canonical_globalInv (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    ∃ inv : (ideleClassModule K L).H2 →+ QZ,
      Injective inv ∧
      (∀ r : QZ, r ∈ inv.range ↔ Module.finrank K L • r = 0) ∧
      (∀ (L' : Type) [Field L'] [NumberField L'] [Algebra K L'] [Algebra L L']
          [IsScalarTower K L L'] [IsGalois K L']
          (α : (ideleClassModule K L).H2) (β' : (fullIdeleModule K L').H2),
          ideleClassInfH2 K L L' α = idelesToClassesH2 K L' β' →
          inv α = fullIdeleSumInv K L' β') ∧
      (∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra K L') (_ : Algebra L L')
          (_ : IsScalarTower K L L') (_ : IsGalois K L'),
          ∀ α : (ideleClassModule K L).H2, ∃ β' : (fullIdeleModule K L').H2,
            ideleClassInfH2 K L L' α = idelesToClassesH2 K L' β') := by
  classical
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  obtain ⟨M, _, _, _, _, hM_dvd⟩ :=
    exists_cyclic_extension_dvd_finrank K (n := Module.finrank K L) Module.finrank_pos
  obtain ⟨m, hm⟩ := hM_dvd
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this, mul_zero] at hm; exact Module.finrank_pos.ne' hm
  let L₀ : IntermediateField K Ω := (IsScalarTower.toAlgHom K L Ω).fieldRange
  let eL : L ≃ₐ[K] L₀ := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L Ω)
  have : FiniteDimensional K L₀ := Module.Finite.equiv eL.toLinearEquiv
  have : IsGalois K L₀ := IsGalois.of_algEquiv eL
  let L₁ : IntermediateField K Ω := L₀ ⊔ M
  have hL₁ := finiteDimensional_and_normal_sup K L₀ M
  have : FiniteDimensional K L₁ := hL₁.1
  have : Normal K L₁ := hL₁.2
  have : FiniteDimensional ℚ L₀ := Module.Finite.trans K L₀
  have : FiniteDimensional ℚ L₁ := Module.Finite.trans K L₁
  have : NumberField L₀ := ⟨⟩
  have : NumberField L₁ := ⟨⟩
  have : IsGalois K L₁ := ⟨⟩
  let : Algebra L₀ L₁ := (IntermediateField.inclusion (le_sup_left (a := L₀) (b := M))).toAlgebra
  let : Algebra M L₁ := (IntermediateField.inclusion (le_sup_right (a := L₀) (b := M))).toAlgebra
  have : IsScalarTower K L₀ L₁ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K M L₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra L L₁ := ((algebraMap L₀ L₁).comp eL.toAlgHom.toRingHom).toAlgebra
  have : IsScalarTower K L L₁ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap K L₁ r = algebraMap L₀ L₁ (eL (algebraMap K L r))
    rw [eL.commutes]; rfl
  have : IsGalois L L₁ := IsGalois.tower_top_of_isGalois K L L₁
  have : IsGalois M L₁ := IsGalois.tower_top_of_isGalois K M L₁
  have : IsCyclic Gal(L₁/L) := by
    let resLM : Gal(L₁/L) →* Gal(M/K) := (AlgEquiv.restrictNormalHom M).comp
      { toFun := fun g ↦ g.restrictScalars K
        map_one' := AlgEquiv.ext fun _ ↦ rfl
        map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
    have hresLM_inj : Injective resLM := by
      rw [injective_iff_map_eq_one]
      intro g hg
      have hfixL₀ : ∀ x : L₀, (g.restrictScalars K) (algebraMap L₀ L₁ x) = algebraMap L₀ L₁ x := fun x ↦ by
        obtain ⟨y, rfl⟩ := eL.surjective x; exact g.commutes y
      have hfixM : ∀ x : M, (g.restrictScalars K) (algebraMap M L₁ x) = algebraMap M L₁ x := fun x ↦ by
        have h1 := AlgEquiv.restrictNormal_commutes (g.restrictScalars K) M x
        have h2 : (g.restrictScalars K).restrictNormal M = 1 := hg
        rw [h2] at h1; exact h1.symm
      let Ffix : IntermediateField K Ω :=
        { carrier := {z : Ω | ∃ hz : z ∈ L₁, g ⟨z, hz⟩ = ⟨z, hz⟩}
          mul_mem' := by rintro _ _ ⟨hx, hgx⟩ ⟨hy, hgy⟩; refine ⟨L₁.mul_mem hx hy, Subtype.ext ?_⟩
                         have := congrArg Subtype.val (map_mul g ⟨_, hx⟩ ⟨_, hy⟩)
                         rw [hgx, hgy] at this; exact this
          one_mem' := ⟨L₁.one_mem, map_one g⟩
          add_mem' := by rintro _ _ ⟨hx, hgx⟩ ⟨hy, hgy⟩; refine ⟨L₁.add_mem hx hy, Subtype.ext ?_⟩
                         have := congrArg Subtype.val (map_add g ⟨_, hx⟩ ⟨_, hy⟩)
                         rw [hgx, hgy] at this; exact this
          zero_mem' := ⟨L₁.zero_mem, map_zero g⟩
          algebraMap_mem' := fun r ↦ ⟨L₁.algebraMap_mem r, (g.restrictScalars K).commutes r⟩
          inv_mem' := by rintro _ ⟨hx, hgx⟩; refine ⟨L₁.inv_mem hx, Subtype.ext ?_⟩
                         have := congrArg Subtype.val (map_inv₀ g ⟨_, hx⟩)
                         rw [hgx] at this; exact this }
      have hle : L₁ ≤ Ffix := sup_le
        (fun z hz ↦ ⟨le_sup_left (a := L₀) (b := M) hz, hfixL₀ ⟨z, hz⟩⟩)
        (fun z hz ↦ ⟨le_sup_right (a := L₀) (b := M) hz, hfixM ⟨z, hz⟩⟩)
      exact AlgEquiv.ext fun x ↦ (hle x.2).choose_spec
    exact isCyclic_of_injective resLM hresLM_inj
  obtain ⟨hsurj_M, invM, -, hinvM_range, hinvM_comp⟩ := exists_cyclic_globalInv K (M := M)
  obtain ⟨-, invL₁L, hinvL₁L_inj, -, hinvL₁L_comp⟩ := exists_cyclic_globalInv L (M := L₁)
  obtain ⟨uM, huM⟩ := (hinvM_range (QZ.ofZMod (Module.finrank K M) 1)).2
    (by rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero])
  obtain ⟨γM, hγM⟩ := hsurj_M uM
  have hsum_γM : fullIdeleSumInv K M γM = QZ.ofZMod (Module.finrank K M) 1 := by
    rw [← hinvM_comp γM, hγM, huM]
  let infM_idele :=
    pairMapH2 (ρ := (fullIdeleModule K M).ρ) (ρ' := (fullIdeleModule K L₁).ρ)
      (galTowerSurj K M L₁) (fullIdeleIncl M L₁).toAdditive.toIntLinearMap (fullIdeleIncl_equivariant K M)
  let resL_idele :=
    pairMapH2 (ρ := (fullIdeleModule K L₁).ρ) (ρ' := (fullIdeleModule L L₁).ρ)
      (galTowerIncl K L L₁) LinearMap.id (fun _ _ ↦ rfl)
  have hcomm_M_class : ideleClassInfH2 K M L₁ (idelesToClassesH2 K M γM) =
      idelesToClassesH2 K L₁ (infM_idele γM) := by
    induction γM using Submodule.Quotient.induction_on with | H z => rfl
  have hcomm_resL (δ : (fullIdeleModule K L₁).H2) :
      ideleClassResH2 K L L₁ (idelesToClassesH2 K L₁ δ) = idelesToClassesH2 L L₁ (resL_idele δ) := by
    induction δ using Submodule.Quotient.induction_on with | H z => rfl
  have : NeZero (Module.finrank K M) := ⟨Module.finrank_pos.ne'⟩
  have hresL_zero : ideleClassResH2 K L L₁ (m • ideleClassInfH2 K M L₁ uM) = 0 := by
    apply hinvL₁L_inj
    rw [map_zero, map_nsmul, ← hγM, hcomm_M_class, hcomm_resL, map_nsmul, hinvL₁L_comp]
    dsimp only [resL_idele, infM_idele]
    rw [fullIdeleSumInv_res_tower K L, fullIdeleSumInv_inf_tower K M, hsum_γM,
      ← mul_smul, mul_comm m, ← hm, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
  -- Exact inflation-restriction on `F ⊆ L₁` for `F ∈ {L, M}`!
  have hinf_exact : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra F L₁]
      [IsScalarTower K F L₁] [IsGalois K F] [IsGalois F L₁],
      Injective (ideleClassInfH2 K F L₁) ∧ Exact (ideleClassInfH2 K F L₁) (ideleClassResH2 K F L₁) := by
    intro F _ _ _ _ _ _ _
    let NF : OpenNormalSubgroup Gal(L₁/K) :=
      ⟨⟨(galTowerSurj K F L₁).toMonoidHom.ker, isOpen_discrete _⟩,
        MonoidHom.normal_ker (galTowerSurj K F L₁).toMonoidHom⟩
    let eNF : Gal(L₁/F) ≃* NF.toSubgroup :=
      { toFun := fun g ↦ ⟨g.restrictScalars K, by
          change (g.restrictScalars K).restrictNormal F = 1
          exact AlgEquiv.ext fun x ↦ (algebraMap F L₁).injective
            ((AlgEquiv.restrictNormal_commutes (g.restrictScalars K) F x).trans (g.commutes x))⟩
        invFun := fun g ↦
          { g.1.toRingEquiv with
            commutes' := fun x ↦ by
              have h1 : g.1.restrictNormal F = 1 := g.2
              have h2 := AlgEquiv.restrictNormal_commutes g.1 F x
              rw [h1] at h2; exact h2.symm }
        left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl) }
    have hH1_NF : IsTrivialH1 ((ideleClassModule K L₁).restrictTo NF.toSubgroup).ρ := by
      intro f
      let fF : Z1 (ideleClassModule F L₁).ρ :=
        ⟨fun g ↦ f.1 (eNF g), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
          change f.1 (eNF (g₁ * g₂)) = _; rw [map_mul, f.2.2]; rfl⟩
      obtain ⟨m₀, hm₀⟩ := isTrivialH1_ideleClassModule F fF
      refine ⟨m₀, fun g ↦ ?_⟩
      have h1 := hm₀ (eNF.symm g)
      change f.1 (eNF (eNF.symm g)) = _ at h1
      rw [eNF.apply_symm_apply] at h1; exact h1
    let qEq : (Gal(L₁/K) ⧸ NF.toSubgroup) ≃* Gal(F/K) :=
      QuotientGroup.quotientKerEquivOfSurjective (galTowerSurj K F L₁).toMonoidHom
        (AlgEquiv.restrictNormalHom_surjective L₁)
    let inclF : (ideleClassModule K F).V →+ ((ideleClassModule K L₁).fixedModule NF).V :=
      { toFun := fun x ↦ ⟨Additive.ofMul (ideleClassIncl F L₁ (Additive.toMul x)), fun g ↦
          (Additive.toMul (α := IdeleClassGroup (𝓞 L₁) L₁)).injective
            (ideleClassAut_ideleClassIncl F (eNF.symm g) (Additive.toMul x))⟩
        map_zero' := Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L₁) L₁)).injective
          (map_one (ideleClassIncl F L₁)))
        map_add' := fun x y ↦ Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L₁) L₁)).injective
          (map_mul (ideleClassIncl F L₁) (Additive.toMul (α := IdeleClassGroup (𝓞 F) F) x)
            (Additive.toMul (α := IdeleClassGroup (𝓞 F) F) y))) }
    have hinclF_bij : Bijective inclF := by
      constructor
      · intro x y h
        exact (Additive.toMul (α := IdeleClassGroup (𝓞 F) F)).injective
          (ideleClassIncl_injective F (congrArg (fun z : ((ideleClassModule K L₁).fixedModule NF).V ↦
            Additive.toMul (α := IdeleClassGroup (𝓞 L₁) L₁) z.1) h))
      · rintro ⟨c, hc⟩
        obtain ⟨c₀, hc₀⟩ := ideleClassIncl_surjective_H0 F (L := L₁) ⟨c, fun σ ↦ hc (eNF σ)⟩
        exact ⟨Additive.ofMul c₀, Subtype.ext ((Additive.toMul (α := IdeleClassGroup (𝓞 L₁) L₁)).injective hc₀)⟩
    let eVF : (ideleClassModule K F).V ≃+ ((ideleClassModule K L₁).fixedModule NF).V :=
      AddEquiv.ofBijective inclF hinclF_bij
    let : DiscreteTopology (Gal(L₁/K) ⧸ NF.toSubgroup) := QuotientGroup.discreteTopology NF.isOpen
    let eH2F : (ideleClassModule K F).H2 ≃ ((ideleClassModule K L₁).fixedModule NF).H2 :=
      equivH2OfDiscreteModule (ideleClassModule K F) ((ideleClassModule K L₁).fixedModule NF)
        qEq.symm eVF eVF.symm eVF.left_inv eVF.right_inv (fun x y ↦ map_add eVF x y)
        (fun r x ↦ map_zsmul eVF r x) fun τ x ↦ by
          obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) L₁ τ
          have hq_eq : qEq.symm (σ.restrictNormal F) = (σ : Gal(L₁/K) ⧸ NF.toSubgroup) := by
            apply qEq.injective; rw [qEq.apply_symm_apply]; rfl
          refine Eq.trans ?_ (congrArg (fun q ↦ ((ideleClassModule K L₁).fixedModule NF).ρ q (eVF x)) hq_eq.symm)
          apply Subtype.ext; apply (Additive.toMul (α := IdeleClassGroup (𝓞 L₁) L₁)).injective
          exact ideleClassIncl_ideleClassAut K F L₁ (σ.restrictNormal F) σ
            (fun y ↦ AlgEquiv.restrictNormal_commutes σ F y) (Additive.toMul x)
    have hinf_eq (α : (ideleClassModule K F).H2) :
        ideleClassInfH2 K F L₁ α = DiscreteModule.infH2 (ideleClassModule K L₁) NF (eH2F α) := by
      induction α using Submodule.Quotient.induction_on with | H z => rfl
    have hres_zero_iff (δ : (ideleClassModule K L₁).H2) :
        ideleClassResH2 K F L₁ δ = 0 ↔ (ideleClassModule K L₁).resH2 NF.toSubgroup δ = 0 := by
      let eRes : (ideleClassModule F L₁).H2 ≃ ((ideleClassModule K L₁).restrictTo NF.toSubgroup).H2 :=
        equivH2OfDiscreteModule (ideleClassModule F L₁) ((ideleClassModule K L₁).restrictTo NF.toSubgroup)
          eNF id id (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have heRes_apply (δ : (ideleClassModule K L₁).H2) :
          eRes (ideleClassResH2 K F L₁ δ) = (ideleClassModule K L₁).resH2 NF.toSubgroup δ := by
        induction δ using Submodule.Quotient.induction_on with | H z => rfl
      have heRes_zero : eRes 0 = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨0, continuous_const, fun _ _ ↦ by simp⟩
      rw [← heRes_apply δ, ← heRes_zero]; exact eRes.injective.eq_iff.symm
    refine ⟨fun x₁ x₂ h ↦ ?_, fun δ ↦ ?_⟩
    · rw [hinf_eq, hinf_eq] at h
      exact eH2F.injective (DiscreteModule.infH2_injective_of_isTrivialH1 (ideleClassModule K L₁) NF hH1_NF h)
    · rw [hres_zero_iff δ]
      constructor
      · intro h0
        obtain ⟨β, rfl⟩ := (DiscreteModule.exact_infH2_resH2_of_isTrivialH1 (ideleClassModule K L₁) NF hH1_NF δ).1 h0
        exact ⟨eH2F.symm β, by rw [hinf_eq, eH2F.apply_symm_apply]⟩
      · rintro ⟨α, rfl⟩
        rw [hinf_eq]
        exact (DiscreteModule.exact_infH2_resH2_of_isTrivialH1 (ideleClassModule K L₁) NF hH1_NF _).2 ⟨eH2F α, rfl⟩
  obtain ⟨hinfL_inj, hinfL_exact⟩ := hinf_exact L
  obtain ⟨hinfM_inj, -⟩ := hinf_exact M
  obtain ⟨uL, huL⟩ := (hinfL_exact (m • ideleClassInfH2 K M L₁ uM)).1 hresL_zero
  have : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  let eLGen : ZMod (Module.finrank K L) →+ (ideleClassModule K L).H2 :=
    ZMod.lift (Module.finrank K L) ⟨zmultiplesHom _ uL, by
      change (Module.finrank K L : ℤ) • uL = 0
      rw [natCast_zsmul, ← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card]
      exact DiscreteModule.card_smul_eq_zero_H2 (ideleClassModule K L) uL⟩
  have heLGen_inj : Injective eLGen := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    have h1 : k • uL = 0 := by simpa [eLGen] using ha
    have h2 : ideleClassInfH2 K M L₁ ((k * (m : ℤ)) • uM) = 0 := by
      have h3 := congrArg (ideleClassInfH2 K L L₁) h1
      rw [map_zsmul, huL, map_zero, ← natCast_zsmul, ← map_zsmul, ← map_zsmul, smul_smul] at h3
      exact h3
    have h3 : (k * (m : ℤ)) • uM = 0 := hinfM_inj (h2.trans (map_zero _).symm)
    have h4 : (k * (m : ℤ)) • QZ.ofZMod (Module.finrank K M) 1 = 0 := by
      rw [← huM, ← map_zsmul, h3, map_zero]
    rw [← map_zsmul, zsmul_eq_mul, mul_one] at h4
    have hdvd : (Module.finrank K M : ℤ) ∣ k * (m : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (QZ.ofZMod_injective (h4.trans (map_zero _).symm))
    rw [hm, Nat.cast_mul, mul_comm (Module.finrank K L : ℤ), mul_comm k] at hdvd
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k _).2
      ((mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hm_pos.ne')).1 hdvd)
  have hcard_L := finite_and_card_H2_ideleClassModule_le K (L := L)
  have : Finite (ideleClassModule K L).H2 := hcard_L.1
  have heLGen_bij : Bijective eLGen := by
    have : Fintype (ideleClassModule K L).H2 := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨heLGen_inj, ?_⟩
    have hge : Module.finrank K L ≤ Fintype.card (ideleClassModule K L).H2 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_zmod (Module.finrank K L)]
      exact Nat.card_le_card_of_injective eLGen heLGen_inj
    have hle : Fintype.card (ideleClassModule K L).H2 ≤ Module.finrank K L := by
      rw [← Nat.card_eq_fintype_card]; exact hcard_L.2
    rw [ZMod.card]; exact le_antisymm hge hle
  let eEquiv : ZMod (Module.finrank K L) ≃+ (ideleClassModule K L).H2 :=
    AddEquiv.ofBijective eLGen heLGen_bij
  let inv : (ideleClassModule K L).H2 →+ QZ :=
    (QZ.ofZMod (Module.finrank K L)).comp eEquiv.symm.toAddMonoidHom
  refine ⟨inv, QZ.ofZMod_injective.comp eEquiv.symm.injective, fun r ↦ ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨x, rfl⟩
      change Module.finrank K L • QZ.ofZMod (Module.finrank K L) (eEquiv.symm x) = 0
      rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
    · intro hr
      obtain ⟨a, ha⟩ := QZ.exists_ofZMod hr
      refine ⟨eEquiv a, ?_⟩
      change QZ.ofZMod (Module.finrank K L) (eEquiv.symm (eEquiv a)) = r
      rw [eEquiv.symm_apply_apply]; exact ha
  · -- Universal inflation compatibility with ANY finite Galois `L' / K` extending `L`!
    intro L' _ _ _ _ _ _ α β' hαβ'
    -- Embed `L'` into `Ω` extending `L → Ω` (using `IsAlgClosed.lift`), then take `L₂ := L'₀ ⊔ L₁`!
    let : Algebra L Ω := (Ω.fieldEmb L).toAlgebra
    let jL' : L' →ₐ[L] Ω := IsAlgClosed.lift
    let jL'K : L' →ₐ[K] Ω := jL'.restrictScalars K
    let L'₀ : IntermediateField K Ω := jL'K.fieldRange
    let eL' : L' ≃ₐ[K] L'₀ := AlgEquiv.ofInjectiveField jL'K
    have : FiniteDimensional K L'₀ := Module.Finite.equiv eL'.toLinearEquiv
    have : IsGalois K L'₀ := IsGalois.of_algEquiv eL'
    let L₂ : IntermediateField K Ω := L'₀ ⊔ L₁
    have hL₂ := finiteDimensional_and_normal_sup K L'₀ L₁
    have : FiniteDimensional K L₂ := hL₂.1
    have : Normal K L₂ := hL₂.2
    have : FiniteDimensional ℚ L₂ := Module.Finite.trans K L₂
    have : NumberField L₂ := ⟨⟩
    have : IsGalois K L₂ := ⟨⟩
    let : Algebra L'₀ L₂ := (IntermediateField.inclusion (le_sup_left (a := L'₀) (b := L₁))).toAlgebra
    let : Algebra L₁ L₂ := (IntermediateField.inclusion (le_sup_right (a := L'₀) (b := L₁))).toAlgebra
    have : IsScalarTower K L'₀ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower K L₁ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra L' L₂ := ((algebraMap L'₀ L₂).comp eL'.toAlgHom.toRingHom).toAlgebra
    have : IsScalarTower K L' L₂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap K L₂ r = algebraMap L'₀ L₂ (eL' (algebraMap K L' r))
      rw [eL'.commutes]; rfl
    let : Algebra L L₂ := ((algebraMap L₁ L₂).comp (algebraMap L L₁)).toAlgebra
    have : IsScalarTower K L L₂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap K L₂ r = algebraMap L₁ L₂ (algebraMap L L₁ (algebraMap K L r))
      rw [← IsScalarTower.algebraMap_apply K L L₁]; rfl
    have : IsScalarTower L L₁ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower L L' L₂ := IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext <| by
      change Ω.fieldEmb L x = jL' (algebraMap L L' x)
      exact (jL'.commutes x).symm
    let : Algebra M L₂ := ((algebraMap L₁ L₂).comp (algebraMap M L₁)).toAlgebra
    have : IsScalarTower K M L₂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap K L₂ r = algebraMap L₁ L₂ (algebraMap M L₁ (algebraMap K M r))
      rw [← IsScalarTower.algebraMap_apply K M L₁]; rfl
    have : IsScalarTower M L₁ L₂ := IsScalarTower.of_algebraMap_eq' rfl
    -- Write `α = k • uL`.
    set a : ZMod (Module.finrank K L) := eEquiv.symm α
    let k : ℕ := a.val
    have hk : (k : ZMod (Module.finrank K L)) = a := ZMod.natCast_zmod_val a
    have hα_eq : α = k • uL := by
      have h1 : α = eEquiv a := (eEquiv.apply_symm_apply α).symm
      rw [h1, ← hk]
      change eLGen (k : ZMod (Module.finrank K L)) = k • uL
      rw [← nsmul_one k, map_nsmul]
      congr 1
      rw [← Int.cast_one (R := ZMod (Module.finrank K L))]
      dsimp only [eLGen]
      rw [ZMod.lift_coe]
      simp
    -- Inflate both `β'` (from `L'`) and `(k * m) • γM` (from `M`) to `L₂`!
    let infL'_idele :=
      pairMapH2 (ρ := (fullIdeleModule K L').ρ) (ρ' := (fullIdeleModule K L₂).ρ)
        (galTowerSurj K L' L₂) (fullIdeleIncl L' L₂).toAdditive.toIntLinearMap (fullIdeleIncl_equivariant K L')
    let infM2_idele :=
      pairMapH2 (ρ := (fullIdeleModule K M).ρ) (ρ' := (fullIdeleModule K L₂).ρ)
        (galTowerSurj K M L₂) (fullIdeleIncl M L₂).toAdditive.toIntLinearMap (fullIdeleIncl_equivariant K M)
    have hcomm_L'_class : ideleClassInfH2 K L' L₂ (idelesToClassesH2 K L' β') =
        idelesToClassesH2 K L₂ (infL'_idele β') := by
      induction β' using Submodule.Quotient.induction_on with | H z => rfl
    have hcomm_M2_class : ideleClassInfH2 K M L₂ (idelesToClassesH2 K M γM) =
        idelesToClassesH2 K L₂ (infM2_idele γM) := by
      induction γM using Submodule.Quotient.induction_on with | H z => rfl
    have heq_L₂ : idelesToClassesH2 K L₂ (infL'_idele β') =
        idelesToClassesH2 K L₂ ((k * m) • infM2_idele γM) := by
      rw [← hcomm_L'_class, ← hαβ', ideleClassInfH2_comp K L L' L₂ α,
        ← ideleClassInfH2_comp K L L₁ L₂ α, hα_eq, map_nsmul, huL, map_nsmul, map_nsmul,
        ideleClassInfH2_comp K M L₁ L₂ uM, ← hγM, hcomm_M2_class, ← mul_smul, map_nsmul]
    have hsum_eq := fullIdeleSumInv_eq_of_idelesToClassesH2_eq K _ _ heq_L₂
    dsimp only [infL'_idele, infM2_idele] at hsum_eq
    rw [fullIdeleSumInv_inf_tower K L' β', map_nsmul, fullIdeleSumInv_inf_tower K M γM, hsum_γM,
      mul_smul, hm, nsmul_ofZMod_mul_one Module.finrank_pos hm_pos] at hsum_eq
    rw [hsum_eq]
    change QZ.ofZMod (Module.finrank K L) a = k • QZ.ofZMod (Module.finrank K L) 1
    rw [← hk, ← map_nsmul, nsmul_eq_mul, mul_one]
  · -- Witness `L₁` where every `α` inflates into the image of `idelesToClassesH2 K L₁`!
    refine ⟨L₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun α ↦ ?_⟩
    set a : ZMod (Module.finrank K L) := eEquiv.symm α
    let k : ℕ := a.val
    have hk : (k : ZMod (Module.finrank K L)) = a := ZMod.natCast_zmod_val a
    have hα_eq : α = k • uL := by
      have h1 : α = eEquiv a := (eEquiv.apply_symm_apply α).symm
      rw [h1, ← hk]
      change eLGen (k : ZMod (Module.finrank K L)) = k • uL
      rw [← nsmul_one k, map_nsmul]
      congr 1
      rw [← Int.cast_one (R := ZMod (Module.finrank K L))]
      dsimp only [eLGen]
      rw [ZMod.lift_coe]
      simp
    refine ⟨(k * m) • infM_idele γM, ?_⟩
    rw [hα_eq, map_nsmul, huL, ← hγM, hcomm_M_class, mul_smul, map_nsmul, map_nsmul]

/-- **Canonical global invariant homomorphism** `globalInv K L : H²(Gal(L / K), C_L) →+ ℚ/ℤ` for
every finite Galois extension `L / K` of number fields. -/
def globalInv (K : Type) (L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : (ideleClassModule K L).H2 →+ QZ :=
  Classical.choose (exists_canonical_globalInv K (L := L))

theorem globalInv_injective (K : Type) (L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Injective (globalInv K L) :=
  (Classical.choose_spec (exists_canonical_globalInv K (L := L))).1

theorem mem_range_globalInv_iff (K : Type) (L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (r : QZ) :
    r ∈ (globalInv K L).range ↔ Module.finrank K L • r = 0 :=
  (Classical.choose_spec (exists_canonical_globalInv K (L := L))).2.1 r

/-- **Universal inflation-idelic characterization of `globalInv K L`:** for any finite Galois
extension `L' / K` containing `L`, if `α ∈ H²(Gal(L / K), C_L)` inflates to `idelesToClassesH2 K L' β'`,
then `globalInv K L α = fullIdeleSumInv K L' β'`. -/
theorem globalInv_eq_fullIdeleSumInv_of_inf (K : Type) {L L' : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K L] [Algebra L L']
    [Algebra K L'] [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L']
    (α : (ideleClassModule K L).H2) (β' : (fullIdeleModule K L').H2)
    (h : ideleClassInfH2 K L L' α = idelesToClassesH2 K L' β') :
    globalInv K L α = fullIdeleSumInv K L' β' :=
  (Classical.choose_spec (exists_canonical_globalInv K (L := L))).2.2.1 L' α β' h

/-- Every finite Galois extension `L / K` admits a finite Galois overextension `L' / K` in which
every class in `H²(Gal(L / K), C_L)` inflates into the image of `idelesToClassesH2 K L'`. -/
theorem exists_idele_lift_in_extension (K : Type) (L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra K L') (_ : Algebra L L')
      (_ : IsScalarTower K L L') (_ : IsGalois K L'),
      ∀ α : (ideleClassModule K L).H2, ∃ β' : (fullIdeleModule K L').H2,
        ideleClassInfH2 K L L' α = idelesToClassesH2 K L' β' :=
  (Classical.choose_spec (exists_canonical_globalInv K (L := L))).2.2.2

theorem globalInv_idelesToClassesH2 (K : Type) (L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (β : (fullIdeleModule K L).H2) :
    globalInv K L (idelesToClassesH2 K L β) = fullIdeleSumInv K L β := by
  refine globalInv_eq_fullIdeleSumInv_of_inf K (L' := L) (idelesToClassesH2 K L β) β ?_
  induction β using Submodule.Quotient.induction_on with | H z =>
  apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
  have hgal (σ : Gal(L/K)) : σ.restrictNormal L = σ := by
    ext x; exact AlgEquiv.restrictNormal_commutes σ L x
  have hincl (c : IdeleClassGroup (𝓞 L) L) : ideleClassIncl L L c = c := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ c
    apply congrArg QuotientGroup.mk; apply Units.ext; apply Prod.ext
    · funext w
      change infCompletionIncl L w (b.val.1 (w.comap (RingHom.id L))) = b.val.1 w
      have harg : b.val.1 (w.comap (RingHom.id L)) = (InfinitePlace.comap_id w).symm ▸ b.val.1 w := by
        have h1 : ∀ (u : InfinitePlace L) (h : u = w), b.val.1 u = h.symm ▸ b.val.1 w := by rintro _ rfl; rfl
        exact h1 _ (InfinitePlace.comap_id w)
      rw [harg]
      have haux : ∀ (u : InfinitePlace L) (hu : u = w)
          (f : u.Completion →+* w.Completion) (hf : Continuous f)
          (hc : ∀ t : WithAbs u.1, f t = ((WithAbs.map u.1 w.1 (RingHom.id L) t : _) : w.Completion))
          (z : w.Completion), f (hu.symm ▸ z) = z := by
        rintro _ rfl f hf hc z
        have hEq : f = RingHom.id _ := DFunLike.ext' <|
          AbsoluteValue.Completion.ext hf continuous_id fun t ↦ hc t
        exact RingHom.congr_fun hEq z
      exact haux _ (InfinitePlace.comap_id w) (infCompletionIncl L w)
        (continuous_infCompletionIncl L w) (infCompletionIncl_coe L w) _
    · apply Subtype.ext; funext w
      change adeleMap (algebraMap L L) b.val.2 w = b.val.2 w
      have hid : FinPlace.comap (algebraMap L L) w = w := by
        ext1; change w.asIdeal.comap (RingHom.id (𝓞 L)) = w.asIdeal; exact Ideal.comap_id _
      rw [adeleMap_apply (algebraMap L L) hid]
      have hloc : locMap (algebraMap L L) hid = RingHom.id (LocField w) :=
        RingHom.ext <| (w.denseRange_algebraMap L).eq (fun y ↦ by simp)
          (continuous_locMap _ _) continuous_id
      exact RingHom.congr_fun hloc (b.val.2 w)
  change Additive.ofMul (ideleClassIncl L L (Additive.toMul (fullIdeleToClass K L (z.1 (σ₁.restrictNormal L, σ₂.restrictNormal L))))) =
    fullIdeleToClass K L (z.1 (σ₁, σ₂))
  rw [hgal σ₁, hgal σ₂, hincl]; rfl

/-- **Canonical global fundamental class** `u_{L/K} ∈ H²(Gal(L / K), C_L)`, uniquely
characterized by `globalInv K L u_{L/K} = 1 / [L : K]`. -/
def globalFundamentalClass (K : Type) (L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] : (ideleClassModule K L).H2 :=
  Classical.choose ((mem_range_globalInv_iff K L (QZ.ofZMod (Module.finrank K L) 1)).2 (by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]))

theorem globalInv_globalFundamentalClass (K : Type) (L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    globalInv K L (globalFundamentalClass K L) = QZ.ofZMod (Module.finrank K L) 1 :=
  Classical.choose_spec ((mem_range_globalInv_iff K L (QZ.ofZMod (Module.finrank K L) 1)).2 (by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]))

/-- **Exact order of `globalFundamentalClass K L`:** `k • u_{L/K} = 0 ↔ [L : K] ∣ k`. -/
theorem zsmul_globalFundamentalClass_eq_zero_iff (K : Type) (L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (k : ℤ) :
    k • globalFundamentalClass K L = 0 ↔ (Module.finrank K L : ℤ) ∣ k := by
  have : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  have h1 : k • globalFundamentalClass K L = 0 ↔
      globalInv K L (k • globalFundamentalClass K L) = 0 :=
    ⟨fun h ↦ h ▸ map_zero _, fun h ↦ globalInv_injective K L (h.trans (map_zero _).symm)⟩
  rw [h1, map_zsmul, globalInv_globalFundamentalClass, ← map_zsmul, zsmul_eq_mul, mul_one]
  constructor
  · intro h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k _).1 (QZ.ofZMod_injective (h.trans (map_zero _).symm))
  · intro hdvd
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd k _).2 hdvd, map_zero]

/-- **Generation of `H²(Gal(L / K), C_L)` by `globalFundamentalClass K L`:** every class in
`H²(Gal(L / K), C_L)` is a `ℤ`-multiple of `u_{L/K}`. -/
theorem exists_zsmul_globalFundamentalClass_eq (K : Type) (L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (α : (ideleClassModule K L).H2) :
    ∃ k : ℤ, k • globalFundamentalClass K L = α := by
  have : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  have hr : Module.finrank K L • globalInv K L α = 0 :=
    (mem_range_globalInv_iff K L _).1 ⟨α, rfl⟩
  obtain ⟨a, ha⟩ := QZ.exists_ofZMod hr
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  refine ⟨k, globalInv_injective K L ?_⟩
  rw [map_zsmul, globalInv_globalFundamentalClass, ← map_zsmul, zsmul_eq_mul, mul_one, ha]

/-- **Tower restriction compatibility for `globalInv`:** for every tower `K ⊆ M ⊆ L` with `L / K`
and `L / M` Galois, restricting a class in `H²(Gal(L / K), C_L)` to `Gal(L / M)` multiplies its
global invariant by `[M : K]`. -/
theorem globalInv_res_tower (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K L] [IsGalois M L] (α : (ideleClassModule K L).H2) :
    globalInv M L (ideleClassResH2 K M L α) = Module.finrank K M • globalInv K L α := by
  obtain ⟨L', _, _, _, _, _, _, hlift⟩ := exists_idele_lift_in_extension K L
  let : Algebra M L' := ((algebraMap L L').comp (algebraMap M L)).toAlgebra
  have : IsScalarTower K M L' := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap K L' r = algebraMap L L' (algebraMap M L (algebraMap K M r))
    rw [← IsScalarTower.algebraMap_apply K M L, ← IsScalarTower.algebraMap_apply K L L']
  have : IsScalarTower M L L' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsGalois M L' := IsGalois.tower_top_of_isGalois K M L'
  obtain ⟨β', hβ'⟩ := hlift α
  let resM_idele :=
    pairMapH2 (ρ := (fullIdeleModule K L').ρ) (ρ' := (fullIdeleModule M L').ρ)
      (galTowerIncl K M L') LinearMap.id (fun _ _ ↦ rfl)
  have hcomm_res : ideleClassInfH2 M L L' (ideleClassResH2 K M L α) =
      idelesToClassesH2 M L' (resM_idele β') := by
    have h1 : ideleClassInfH2 M L L' (ideleClassResH2 K M L α) =
        ideleClassResH2 K M L' (ideleClassInfH2 K L L' α) := by
      induction α using Submodule.Quotient.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨σ₁, σ₂⟩
      have hgal (σ : Gal(L'/M)) : (σ.restrictNormal L).restrictScalars K =
          (σ.restrictScalars K).restrictNormal L := by
        ext x; apply (algebraMap L L').injective
        exact (AlgEquiv.restrictNormal_commutes σ L x).trans
          (AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L x).symm
      change (ideleClassIncl L L').toAdditive.toIntLinearMap
          (z.1 ((σ₁.restrictNormal L).restrictScalars K, (σ₂.restrictNormal L).restrictScalars K)) =
        (ideleClassIncl L L').toAdditive.toIntLinearMap
          (z.1 ((σ₁.restrictScalars K).restrictNormal L, (σ₂.restrictScalars K).restrictNormal L))
      rw [hgal σ₁, hgal σ₂]
    have h2 : ideleClassResH2 K M L' (idelesToClassesH2 K L' β') =
        idelesToClassesH2 M L' (resM_idele β') := by
      induction β' using Submodule.Quotient.induction_on with | H z => rfl
    rw [h1, hβ', h2]
  rw [globalInv_eq_fullIdeleSumInv_of_inf M (ideleClassResH2 K M L α) (resM_idele β') hcomm_res]
  dsimp only [resM_idele]
  rw [fullIdeleSumInv_res_tower K M β',
    ← globalInv_eq_fullIdeleSumInv_of_inf K α β' hβ']

/-- **Tower restriction sends global fundamental class to global fundamental class:**
`res_{L/M}(u_{L/K}) = u_{L/M}` for every intermediate field `K ⊆ M ⊆ L`. -/
theorem res_globalFundamentalClass_tower (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K L] [IsGalois M L] :
    ideleClassResH2 K M L (globalFundamentalClass K L) = globalFundamentalClass M L := by
  apply globalInv_injective M L
  rw [globalInv_res_tower K M, globalInv_globalFundamentalClass K L,
    globalInv_globalFundamentalClass M L]
  have hmul : Module.finrank K L = Module.finrank M L * Module.finrank K M := by
    rw [mul_comm]; exact (Module.finrank_mul_finrank K M L).symm
  rw [hmul]
  exact nsmul_ofZMod_mul_one Module.finrank_pos Module.finrank_pos

/-- **Tower inflation compatibility for `globalInv`:** for every tower `K ⊆ M ⊆ L` with `M / K`
and `L / K` finite Galois, inflating a class in `H²(Gal(M / K), C_M)` to `H²(Gal(L / K), C_L)`
preserves `globalInv`. -/
theorem globalInv_inf_tower (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K M] [IsGalois K L] (α : (ideleClassModule K M).H2) :
    globalInv K L (ideleClassInfH2 K M L α) = globalInv K M α := by
  obtain ⟨L', _, _, _, _, _, _, hlift⟩ := exists_idele_lift_in_extension K L
  let : Algebra M L' := ((algebraMap L L').comp (algebraMap M L)).toAlgebra
  have : IsScalarTower K M L' := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap K L' r = algebraMap L L' (algebraMap M L (algebraMap K M r))
    rw [← IsScalarTower.algebraMap_apply K M L, ← IsScalarTower.algebraMap_apply K L L']
  have : IsScalarTower M L L' := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨β', hβ'⟩ := hlift (ideleClassInfH2 K M L α)
  have hβ'M : ideleClassInfH2 K M L' α = idelesToClassesH2 K L' β' := by
    rw [← ideleClassInfH2_comp K M L L' α, hβ']
  rw [globalInv_eq_fullIdeleSumInv_of_inf K (ideleClassInfH2 K M L α) β' hβ',
    globalInv_eq_fullIdeleSumInv_of_inf K α β' hβ'M]

/-- **Tower inflation sends `u_{M/K}` to `[L : M] • u_{L/K}`** for every tower `K ⊆ M ⊆ L`
of finite Galois extensions. -/
theorem inf_globalFundamentalClass_tower (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K M] [IsGalois K L] :
    ideleClassInfH2 K M L (globalFundamentalClass K M) =
      Module.finrank M L • globalFundamentalClass K L := by
  apply globalInv_injective K L
  rw [globalInv_inf_tower K M, map_nsmul, globalInv_globalFundamentalClass K M,
    globalInv_globalFundamentalClass K L]
  have hmul : Module.finrank K L = Module.finrank K M * Module.finrank M L :=
    (Module.finrank_mul_finrank K M L).symm
  rw [hmul]
  exact (nsmul_ofZMod_mul_one Module.finrank_pos Module.finrank_pos).symm

/-- **Local-global compatibility at finite places:** for every finite Galois extension `L / K` of
number fields and every finite place `w` of `L`, restricting the global fundamental class `u_{L/K}`
to the decomposition group `finDecompGal K w` equals the pushforward of the local fundamental class
`localFinFundamentalClass K w` along `finPlaceToClass K w : (LocField w)ˣ → C_L`. -/
theorem localGlobal_fin_compatibility (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    pairMapH2 (ρ := (ideleClassModule K L).ρ)
        (ρ' := ((ideleClassModule K L).restrictTo (finDecompGal K w)).ρ)
        (finDecompGalIncl K w) LinearMap.id (fun _ _ ↦ rfl)
        (globalFundamentalClass K L) =
      pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ)
        (ρ' := ((ideleClassModule K L).restrictTo (finDecompGal K w)).ρ)
        (ContinuousMonoidHom.id _) (finPlaceToClass K w)
        (fun σ x ↦ finPlaceToClass_equivariant K w σ x)
        (localFinFundamentalClass K w) := by
  classical
  let D : IntermediateField K L := IntermediateField.fixedField (finDecompGal K w)
  have : FiniteDimensional ℚ D := Module.Finite.trans K D
  have : NumberField D := ⟨⟩
  have hD_fix : D.fixingSubgroup = finDecompGal K w :=
    IntermediateField.fixingSubgroup_fixedField (finDecompGal K w)
  let eD : Gal(L/D) ≃* finDecompGal K w :=
    D.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hD_fix)
  have heD_val (g : Gal(L/D)) : (eD g).1 = g.restrictScalars K := rfl
  have hfullD : finDecompGal D w = ⊤ := eq_top_iff.2 fun g _ ↦ (eD g).2
  let eFullD : Gal(L/D) →ₜ* finDecompGal D w :=
    { toFun := fun g ↦ ⟨g, hfullD.symm ▸ Subgroup.mem_top g⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_of_discreteTopology }
  -- Transport the equality from `finDecompGal K w` to `Gal(L / D)` via `eD`!
  let eH2 : (ideleClassModule D L).H2 ≃ ((ideleClassModule K L).restrictTo (finDecompGal K w)).H2 :=
    equivH2OfDiscreteModule (ideleClassModule D L) ((ideleClassModule K L).restrictTo (finDecompGal K w))
      eD id id (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  apply eH2.symm.injective
  apply globalInv_injective D L
  -- LHS under `eH2.symm` is `ideleClassResH2 K D L (globalFundamentalClass K L) = globalFundamentalClass D L`!
  have hLHS : eH2.symm (pairMapH2 (ρ := (ideleClassModule K L).ρ)
        (ρ' := ((ideleClassModule K L).restrictTo (finDecompGal K w)).ρ)
        (finDecompGalIncl K w) LinearMap.id (fun _ _ ↦ rfl)
        (globalFundamentalClass K L)) =
      ideleClassResH2 K D L (globalFundamentalClass K L) := by
    generalize globalFundamentalClass K L = α
    induction α using Submodule.Quotient.induction_on with | H z => rfl
  -- RHS under `eH2.symm` is `idelesToClassesH2 D L ((finPlaceToIdele D w)_*(u_D))`!
  let uD : (finCompletionUnitsModule D w).H2 :=
    pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ) (ρ' := (finCompletionUnitsModule D w).ρ)
      (finDecompGalTowerIncl K D w) LinearMap.id (fun _ _ ↦ rfl) (localFinFundamentalClass K w)
  have huD_inv : localFinInv D w uD = QZ.ofZMod (Module.finrank D L) 1 := by
    rw [localFinInv_res_tower K D w, localFinInv_localFinFundamentalClass K w]
    have heq_card : Nat.card (finDecompGal K w) = Module.finrank D L := by
      rw [← Nat.card_congr eD.toEquiv]; exact IsGalois.card_aut_eq_finrank D L
    have hmul : (w.below D).asIdeal.ramificationIdx (𝓞 K) * (w.below D).asIdeal.inertiaDeg (𝓞 K) = 1 := by
      have h1 := card_finDecompGal_eq K w
      have h2 := card_finDecompGal_eq D w
      have hcard_eq : Nat.card (finDecompGal D w) = Nat.card (finDecompGal K w) := by
        rw [hfullD, Nat.card_congr (Subgroup.topEquiv (G := Gal(L/D))).toEquiv, Nat.card_congr eD.toEquiv]
      have hLiesDK : (w.below D).asIdeal.LiesOver (w.below K).asIdeal :=
        ⟨Ideal.ext fun x ↦ by
          change x ∈ (w.asIdeal.comap _ : Ideal (𝓞 K)) ↔ x ∈ ((w.asIdeal.comap _).comap _ : Ideal (𝓞 K))
          simp [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 D) (𝓞 L)]⟩
      have hLiesLD : w.asIdeal.LiesOver (w.below D).asIdeal := ⟨rfl⟩
      have hLiesLK : w.asIdeal.LiesOver (w.below K).asIdeal := ⟨rfl⟩
      have hram : w.asIdeal.ramificationIdx (𝓞 K) =
          (w.below D).asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.ramificationIdx (𝓞 D) := by
        obtain ⟨a, ha⟩ := (w.below K).valuation_surjective K (WithZero.exp (-1))
        have h1 : w.valuation L (algebraMap K L a) =
            (WithZero.exp (-1 : ℤ)) ^ w.asIdeal.ramificationIdx (𝓞 K) := by
          rw [← HeightOneSpectrum.valuation_liesOver L (w.below K) w a, ha]
        have h2 : w.valuation L (algebraMap K L a) =
            (WithZero.exp (-1 : ℤ)) ^ ((w.below D).asIdeal.ramificationIdx (𝓞 K) *
              w.asIdeal.ramificationIdx (𝓞 D)) := by
          rw [IsScalarTower.algebraMap_apply K D L, ← HeightOneSpectrum.valuation_liesOver L (w.below D) w,
            ← HeightOneSpectrum.valuation_liesOver D (w.below K) (w.below D), ha, pow_mul]
        have hlog := congrArg WithZero.log (h1.symm.trans h2)
        rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp] at hlog
        have hmul_z : (w.asIdeal.ramificationIdx (𝓞 K) : ℤ) * (-1) =
            (((w.below D).asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.ramificationIdx (𝓞 D) : ℕ) : ℤ) * (-1) := by
          simpa [nsmul_eq_mul] using hlog
        omega
      have hinert : w.asIdeal.inertiaDeg (𝓞 K) =
          (w.below D).asIdeal.inertiaDeg (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 D) := by
        have h1 : (w.below K).q ^ w.asIdeal.inertiaDeg (𝓞 K) = w.q :=
          (w.below K).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
        have h2 : (w.below K).q ^ (w.below D).asIdeal.inertiaDeg (𝓞 K) = (w.below D).q :=
          (w.below K).asIdeal.absNorm_pow_inertiaDeg (w.below D).asIdeal
        have h3 : (w.below D).q ^ w.asIdeal.inertiaDeg (𝓞 D) = w.q :=
          (w.below D).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
        have hpow : (w.below K).q ^ w.asIdeal.inertiaDeg (𝓞 K) =
            (w.below K).q ^ ((w.below D).asIdeal.inertiaDeg (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 D)) := by
          rw [pow_mul, h2, h3, h1]
        exact Nat.pow_right_injective (w.below K).one_lt_q hpow
      have hprod : (w.below D).asIdeal.ramificationIdx (𝓞 K) * (w.below D).asIdeal.inertiaDeg (𝓞 K) *
          (w.asIdeal.ramificationIdx (𝓞 D) * w.asIdeal.inertiaDeg (𝓞 D)) =
          1 * (w.asIdeal.ramificationIdx (𝓞 D) * w.asIdeal.inertiaDeg (𝓞 D)) := by
        calc (w.below D).asIdeal.ramificationIdx (𝓞 K) * (w.below D).asIdeal.inertiaDeg (𝓞 K) *
              (w.asIdeal.ramificationIdx (𝓞 D) * w.asIdeal.inertiaDeg (𝓞 D))
            = ((w.below D).asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.ramificationIdx (𝓞 D)) *
              ((w.below D).asIdeal.inertiaDeg (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 D)) := by ring
          _ = w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) := by rw [hram, hinert]
          _ = Nat.card (finDecompGal K w) := h1.symm
          _ = Nat.card (finDecompGal D w) := hcard_eq.symm
          _ = 1 * (w.asIdeal.ramificationIdx (𝓞 D) * w.asIdeal.inertiaDeg (𝓞 D)) := by rw [one_mul, h2]
      have hpos : 0 < w.asIdeal.ramificationIdx (𝓞 D) * w.asIdeal.inertiaDeg (𝓞 D) := by
        rw [← h2]; exact Nat.card_pos
      exact Nat.eq_of_mul_eq_mul_right hpos hprod
    rw [hmul, one_smul, heq_card]
  have hRHS : eH2.symm (pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ)
        (ρ' := ((ideleClassModule K L).restrictTo (finDecompGal K w)).ρ)
        (ContinuousMonoidHom.id _) (finPlaceToClass K w)
        (fun σ x ↦ finPlaceToClass_equivariant K w σ x)
        (localFinFundamentalClass K w)) =
      idelesToClassesH2 D L
        (pairMapH2 (ρ := (finCompletionUnitsModule D w).ρ) (ρ' := (fullIdeleModule D L).ρ)
          eFullD (finPlaceToIdele D w)
          (fun g x ↦ finPlaceToIdele_equivariant D w ⟨g, hfullD.symm ▸ Subgroup.mem_top g⟩ x) uD) := by
    dsimp only [uD]
    generalize localFinFundamentalClass K w = γ
    induction γ using Submodule.Quotient.induction_on with | H z => rfl
  rw [hLHS, res_globalFundamentalClass_tower K D, globalInv_globalFundamentalClass D L,
    hRHS, globalInv_idelesToClassesH2 D L, fullIdeleSumInv_finPlaceToIdele D hfullD uD, huD_inv]

/-- **Local-global compatibility at infinite places:** for every finite Galois extension `L / K`
of number fields and every infinite place `w` of `L`, restricting the global fundamental class
`u_{L/K}` to the decomposition group `infDecompGal K w` equals the pushforward of the local
archimedean fundamental class `localInfFundamentalClass K w` along
`infPlaceToClass K w : w.Completionˣ → C_L`. -/
theorem localGlobal_inf_compatibility (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : InfinitePlace L) :
    pairMapH2 (ρ := (ideleClassModule K L).ρ)
        (ρ' := ((ideleClassModule K L).restrictTo (infDecompGal K w)).ρ)
        (infDecompGalIncl K w) LinearMap.id (fun _ _ ↦ rfl)
        (globalFundamentalClass K L) =
      pairMapH2 (ρ := (infCompletionUnitsModule K w).ρ)
        (ρ' := ((ideleClassModule K L).restrictTo (infDecompGal K w)).ρ)
        (ContinuousMonoidHom.id _) (infPlaceToClass K w)
        (fun σ x ↦ infPlaceToClass_equivariant K w σ x)
        (localInfFundamentalClass K w) := by
  classical
  let D : IntermediateField K L := IntermediateField.fixedField (infDecompGal K w)
  have : FiniteDimensional ℚ D := Module.Finite.trans K D
  have : NumberField D := ⟨⟩
  have hD_fix : D.fixingSubgroup = infDecompGal K w :=
    IntermediateField.fixingSubgroup_fixedField (infDecompGal K w)
  let eD : Gal(L/D) ≃* infDecompGal K w :=
    D.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hD_fix)
  have hfullD : infDecompGal D w = ⊤ := eq_top_iff.2 fun g _ ↦ (eD g).2
  let eFullD : Gal(L/D) →ₜ* infDecompGal D w :=
    { toFun := fun g ↦ ⟨g, hfullD.symm ▸ Subgroup.mem_top g⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_of_discreteTopology }
  let eH2 : (ideleClassModule D L).H2 ≃ ((ideleClassModule K L).restrictTo (infDecompGal K w)).H2 :=
    equivH2OfDiscreteModule (ideleClassModule D L) ((ideleClassModule K L).restrictTo (infDecompGal K w))
      eD id id (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  apply eH2.symm.injective
  apply globalInv_injective D L
  have hLHS : eH2.symm (pairMapH2 (ρ := (ideleClassModule K L).ρ)
        (ρ' := ((ideleClassModule K L).restrictTo (infDecompGal K w)).ρ)
        (infDecompGalIncl K w) LinearMap.id (fun _ _ ↦ rfl)
        (globalFundamentalClass K L)) =
      ideleClassResH2 K D L (globalFundamentalClass K L) := by
    generalize globalFundamentalClass K L = α
    induction α using Submodule.Quotient.induction_on with | H z => rfl
  let uD : (infCompletionUnitsModule D w).H2 :=
    pairMapH2 (ρ := (infCompletionUnitsModule K w).ρ) (ρ' := (infCompletionUnitsModule D w).ρ)
      (infDecompGalTowerIncl K D w) LinearMap.id (fun _ _ ↦ rfl) (localInfFundamentalClass K w)
  have huD_inv : localInfInv D w uD = QZ.ofZMod (Module.finrank D L) 1 := by
    rw [localInfInv_res_tower K D w, localInfInv_localInfFundamentalClass K w]
    have heq_card : Nat.card (infDecompGal K w) = Module.finrank D L := by
      rw [← Nat.card_congr eD.toEquiv]; exact IsGalois.card_aut_eq_finrank D L
    have hnot : ¬ ((w.comap (algebraMap D L)).IsComplex ∧ (w.comap (algebraMap K L)).IsReal) := by
      rintro ⟨hDc, hKr⟩
      have hcardD : Nat.card (infDecompGal D w) = 1 := by
        have h1 := card_infDecompGal_eq D w
        rw [ite_eq_right (fun h ↦ InfinitePlace.not_isReal_iff_isComplex.2 hDc h.2)] at h1
        exact h1
      have hcardK : Nat.card (infDecompGal K w) = 2 := by
        have hwc : w.IsComplex := by
          by_contra hnr
          have hwr : w.IsReal := InfinitePlace.not_isComplex_iff_isReal.1 hnr
          have hDr : (w.comap (algebraMap D L)).IsReal := by
            have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap D L)) = w.comap (algebraMap D L) := by
              conv_rhs => rw [← InfinitePlace.mk_embedding w]
              exact (InfinitePlace.comap_mk _ _).symm
            rw [← hmk, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
            ext x; exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hwr)) (algebraMap D L x)
          exact InfinitePlace.not_isReal_iff_isComplex.2 hDc hDr
        have h1 := card_infDecompGal_eq K w
        rw [ite_eq_left ⟨hwc, hKr⟩] at h1
        exact h1
      have hsame : Nat.card (infDecompGal D w) = Nat.card (infDecompGal K w) := by
        rw [hfullD, Nat.card_congr (Subgroup.topEquiv (G := Gal(L/D))).toEquiv, Nat.card_congr eD.toEquiv]
      omega
    rw [ite_eq_right hnot, one_smul, heq_card]
  have hRHS : eH2.symm (pairMapH2 (ρ := (infCompletionUnitsModule K w).ρ)
        (ρ' := ((ideleClassModule K L).restrictTo (infDecompGal K w)).ρ)
        (ContinuousMonoidHom.id _) (infPlaceToClass K w)
        (fun σ x ↦ infPlaceToClass_equivariant K w σ x)
        (localInfFundamentalClass K w)) =
      idelesToClassesH2 D L
        (pairMapH2 (ρ := (infCompletionUnitsModule D w).ρ) (ρ' := (fullIdeleModule D L).ρ)
          eFullD (infPlaceToIdele D w)
          (fun g x ↦ infPlaceToIdele_equivariant D w ⟨g, hfullD.symm ▸ Subgroup.mem_top g⟩ x) uD) := by
    dsimp only [uD]
    generalize localInfFundamentalClass K w = γ
    induction γ using Submodule.Quotient.induction_on with | H z => rfl
  rw [hLHS, res_globalFundamentalClass_tower K D, globalInv_globalFundamentalClass D L,
    hRHS, globalInv_idelesToClassesH2 D L, fullIdeleSumInv_infPlaceToIdele D hfullD uD, huD_inv]

end GlobalClassFormationMain

end New
