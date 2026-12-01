import Lib.ClassField.Global.ArtinReciprocity

/-!
# Surjectivity of the Artin map, Hasse's norm theorem and norm groups of cyclic extensions

Global class field theory for cyclic extensions of a number field `K`, deduced from the reciprocity
law, the second inequality `New.second_inequality` and `New.albert_brauer_hasse_noether`.

* `New.artinMap_surjective`: the Artin map from the finite ideles onto `Γ^ab` is surjective.
* `New.exists_isProGalois_ker_of_isCyclic`: a cyclic extension `L/K` is cut out by a character.
* `New.hasse_norm`: Hasse's norm theorem, for totally positive elements.
* `New.index_ker_abelianLift_comp_artinMap`, `New.abelianLift_artinMap_eq_one_iff`: if `χ` cuts out
  `L`, the kernel of `χ ∘ artinMap` has index `[L : K]` and consists of totally positive elements of
  `Kˣ` times norms from `L`.

Notions from other files:
* `New.Ω` is an algebraic closure of `ℚ`, and `New.EmbeddedNumberField K` is a number field `K`
  with an embedding in `Ω`. `New.IsProGalois Γ K Ω` says that `Γ` is the profinite Galois group of
  `Ω/K`.
* `New.artinMap Γ` is the global Artin map from the finite ideles `(𝔸f K)ˣ` of `K` to the
  topological abelianisation `Γ^ab` of `Γ`, chosen so that a character takes at `artinMap Γ a` the
  product of its values at the local Artin symbols of the components of `a`.
* A `χ : New.QZChar Γ` is a continuous character `Γ → ℚ/ℤ`; `New.QZChar.toHom χ` and
  `New.QZChar.abelianLift χ` are its multiplicative forms on `Γ` and `Γ^ab`. "`χ` cuts out `L`" is
  the instance `IsProGalois (ker χ) L Ω`, with `New.QZChar.ker`.
* `New.IsTotallyPositive x`: every ring homomorphism `K → ℝ` sends `x` to a positive number.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open Subgroup QZChar QuotientGroup Set Module Function IsScalarTower Algebra

variable (Γ : Type)
  {K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (χ : QZChar Γ) [Field L] [EmbeddedNumberField L] [Algebra K L]

open Pointwise in
/-- The image of the global Artin map from the finite ideles of `K` to `Γ^ab` is closed. -/
lemma isClosed_range_artinMap : IsClosed (artinMap (K := K) Γ).range.carrier := by
  -- `H` is open and contains the totally positive principal ideles, so it has finite index;
  -- thus the range is a finite union of translates of the compact image of the unit ideles.
  let H : Subgroup (𝔸f K)ˣ := idelesUnitOff ∅ ⊔ (artinMap Γ).ker
  have hH_fin : H.FiniteIndex :=
    finiteIndex_idele_subgroup_of_isOpen H (isOpen_mono le_sup_left (isOpen_idelesUnitOff _))
      fun x hx ↦ mem_sup_right (artinMap_principalIdele_eq_one_of_isTotallyPositive hx)
  let C : Set (TopologicalAbelianization Γ) := artinMap Γ '' idelesUnitOff (K := K) ∅
  have h_compact : IsCompact C := isCompact_idelesUnitOff_empty.image (by fun_prop)
  have h_range : (artinMap (K := K) Γ).range.carrier = ⋃ q : (𝔸f K)ˣ ⧸ H, artinMap Γ q.out • C := by
    show range (artinMap (K := K) Γ) = _
    simp [← image_univ, H, C, univ_eq_iUnion_smul H, image_iUnion, image_smul_distrib,
      ← coe_map, Subgroup.map_sup]
  rw [h_range]
  exact (isCompact_iUnion fun q : (𝔸f K)ˣ ⧸ H ↦ h_compact.smul (artinMap Γ q.out)).isClosed

/-- The global Artin map from the finite ideles of `K` to the topological abelianisation `Γ^ab` of
the absolute Galois group `Γ` of `K` is surjective.

A consequence of Artin's global reciprocity law. -/
lemma artinMap_surjective : Surjective (artinMap (K := K) Γ) := by
  -- The range of `artinMap` is closed, so by duality (`mem_of_forall_abelianLift`) it suffices to
  -- show that a character `ψ` killing it is trivial. In the fixed field of `ker ψ` every prime
  -- splits completely, and counting primes of degree one shows that this field is `K`.
  intro σ
  rw [← MonoidHom.mem_range]
  refine mem_of_forall_abelianLift (isClosed_range_artinMap Γ) σ fun ψ hψ ↦ ?_
  let U : Subgroup Γ := ker ψ
  let F : IntermediateField K Ω := fixedFieldOf U
  suffices h_index : U.index = 1 by
    have h_top : U = ⊤ := index_eq_one.mp h_index
    obtain ⟨g, rfl⟩ : ∃ g : Γ, (g : TopologicalAbelianization Γ) = σ :=
      QuotientGroup.mk_surjective σ
    rw [abelianLift_mk, ← QZChar.toHom_apply, ← MonoidHom.mem_ker]
    exact h_top.ge (mem_top g)
  -- `ψ` kills every local symbol, so all decomposition groups lie in `U` and every `v` splits.
  have h_count (v : FinPlace K) :
      {w : FinPlace F | w.below K = v ∧ w.q = v.q}.ncard = finrank K F := by
    have h_dec : decompGroup Γ (placeOver v) ≤ U :=
      (v.isPlaceOver_placeOver.artinAt_trivial_iff_decompGroup_le ψ).mp fun x ↦
        hψ (artinAt Γ v x) (MonoidHom.mem_range.mpr ⟨locIdele v x, artinMap_locIdele v x⟩)
    have h_card :
        {w : FinPlace F | w.below K = v}.ncard * U.relIndex (decompGroup Γ (placeOver v)) =
          finrank K F :=
      v.isPlaceOver_placeOver.ncard_above_mul_relIndex_eq_finrank (L := F) U
    have h_same_q (w : FinPlace F) (hw : w.below K = v) : w.q = v.q :=
      ((v.isPlaceOver_placeOver.decompGroup_le_iff_q_eq_and_comap_ne_self w hw).mp h_dec).1
    rw [← h_card, relIndex_eq_one.mpr h_dec, mul_one]
    congr! with w
    exact and_iff_left_of_imp (h_same_q w)
  -- The family `v ↦ #{places of F over v with the same norm}` has density `1`
  -- (`hasPrimeDensity_card_degree_one`); by `h_count` it is the constant `[F : K]`, so
  -- `[F : K] ≤ 1`.
  have h_re_le : (finrank K F : ℂ).re ≤ (1 : ℂ).re :=
    (hasPrimeDensity_const (K := K) (finrank K F : ℂ)).re_le_re
      (hasPrimeDensity_card_degree_one F 1) (.of_forall fun v _ ↦ by simp [h_count v])
  -- The degree `[F : K]` is the index of `U` (`finrank_fixedFieldOf`).
  have h_le : finrank K F ≤ 1 := by simpa using h_re_le
  exact (finrank_fixedFieldOf U).symm.trans (h_le.antisymm finrank_pos)

variable {Γ} [IsScalarTower K L Ω] [hχ : IsProGalois (ker χ) L Ω] [IsGalois K L]

/-- Let L/K be a cyclic extension of number fields inside an algebraic closure Ω of ℚ. There is
a continuous character χ : Gal(Ω/K) → ℚ/ℤ whose kernel acts on Ω as the Galois group of Ω/L. -/
lemma exists_isProGalois_ker_of_isCyclic (h_cyc : IsCyclic Gal(L/K)) :
    ∃ χ : QZChar Gal(Ω/K), IsProGalois (ker χ) L Ω := by
  -- Pull back a faithful character `ψ` of the cyclic group `Gal(L/K)` along restriction `φ`.
  obtain ⟨φ, hφ⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(L/K),
      ∀ (g : Gal(Ω/K)) (x : L), algebraMap L Ω (φ g • x) = g • algebraMap L Ω x :=
    exists_galois_restrict _ _ (algebraMap L Ω) (by simp [← algebraMap_apply])
  obtain ⟨ψ, hψ⟩ : ∃ ψ : QZChar Gal(L/K), ker ψ = ⊥ :=
    exists_ker_eq_of_isCyclic ⟨⊥, by simp⟩ (quotientBot.isCyclic.mpr h_cyc)
  refine ⟨comap φ ψ, .of_fixingSubgroup_eq (K := K) ?_⟩
  -- `g` fixes `L` pointwise iff `φ g = 1` iff `ψ (φ g)` is trivial.
  ext g
  have h_fix_iff : g ∈ fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) ↔ φ g = 1 := by
    simp only [mem_fixingSubgroup_iff, forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
    refine forall_congr' fun x ↦ ?_
    rw [← hφ, (algebraMap L Ω).injective.eq_iff, AlgEquiv.smul_def]
  rw [h_fix_iff, ← Subgroup.mem_bot, ← hψ]
  rfl

omit [EmbeddedNumberField K] [EmbeddedNumberField L] in
private lemma exists_real_sign [NumberField L] (ε : (L →+* ℝ) → ℝ)
    (hε : ∀ ψ : L →+* ℝ, ε ψ = 1 ∨ ε ψ = -1) :
    ∃ w : Lˣ, ∀ ψ : L →+* ℝ, 0 < ε ψ * ψ w.val := by
  classical
  by_cases hne : IsEmpty (L →+* ℝ)
  · exact ⟨1, fun ψ ↦ (hne.false ψ).elim⟩
  rw [not_isEmpty_iff] at hne
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
  have hfin : Finite (L →+* ℝ) :=
    Finite.of_injective (fun ψ : L →+* ℝ ↦ Complex.ofRealHom.comp ψ) fun ψ₁ ψ₂ h ↦
      RingHom.ext fun x ↦ Complex.ofReal_injective (RingHom.congr_fun h x)
  let : Fintype (L →+* ℝ) := Fintype.ofFinite (L →+* ℝ)
  have h_inj : Function.Injective (fun ψ : L →+* ℝ ↦ ψ α) := by
    intro ψ₁ ψ₂ heq
    let E : IntermediateField ℚ L :=
      { RingHom.eqLocus ψ₁ ψ₂ with
        inv_mem' := fun x hx ↦ by
          change ψ₁ x⁻¹ = ψ₂ x⁻¹
          rw [map_inv₀, map_inv₀, hx]
        algebraMap_mem' := fun r ↦ by
          change ψ₁ (algebraMap ℚ L r) = ψ₂ (algebraMap ℚ L r)
          simp }
    have hE_top : E = ⊤ := eq_top_iff.2 (hα ▸ IntermediateField.adjoin_simple_le_iff.2 heq)
    exact RingHom.ext fun x ↦ show x ∈ E from hE_top ▸ trivial
  let P : Polynomial ℝ := ∑ ψ : L →+* ℝ,
    Polynomial.C (ε ψ) * ∏ τ ∈ Finset.univ.erase ψ,
      Polynomial.C (ψ α - τ α)⁻¹ * (Polynomial.X - Polynomial.C (τ α))
  have hP_eval (σ : L →+* ℝ) : P.eval (σ α) = ε σ := by
    change Polynomial.evalRingHom (σ α) P = ε σ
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
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun σ : L →+* ℝ ↦ max (1 : ℝ) |σ α|
  have h1B : 1 ≤ B := by
    obtain ⟨σ₀⟩ := hne
    exact (le_max_left 1 |σ₀ α|).trans (Finset.le_sup' (fun σ : L →+* ℝ ↦ max 1 |σ α|)
      (Finset.mem_univ σ₀))
  let M : ℝ := B ^ d
  have hM_pos : 0 < M := by positivity
  have h_pow_le (σ : L →+* ℝ) {i : ℕ} (hi : i < d) : |σ α| ^ i ≤ M :=
    (pow_le_pow_left₀ (abs_nonneg _) ((le_max_right 1 |σ α|).trans
      (Finset.le_sup' (fun τ : L →+* ℝ ↦ max 1 |τ α|) (Finset.mem_univ σ))) i).trans
      (pow_le_pow_right₀ h1B hi.le)
  have h_rat (i : ℕ) : ∃ q : ℚ, |(q : ℝ) - P.coeff i| < 1 / (2 * (d : ℝ) * M) := by
    have hδ : (0 : ℝ) < 1 / (2 * (d : ℝ) * M) := by positivity
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
      (show P.coeff i - 1 / (2 * (d : ℝ) * M) < P.coeff i + 1 / (2 * (d : ℝ) * M) by linarith)
    refine ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using h_rat
  let y : L := ∑ i ∈ Finset.range d, (q i : L) * α ^ i
  have h_close (σ : L →+* ℝ) : |σ y - ε σ| < 1 / 2 := by
    rw [← hP_eval σ, Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
    have hy : σ y = ∑ i ∈ Finset.range d, (q i : ℝ) * (σ α) ^ i := by
      simp [y, map_sum, map_mul, map_pow, map_ratCast]
    rw [hy, ← Finset.sum_sub_distrib]
    calc
      |∑ i ∈ Finset.range d, ((q i : ℝ) * σ α ^ i - P.coeff i * σ α ^ i)|
          ≤ ∑ i ∈ Finset.range d, |(q i : ℝ) * σ α ^ i - P.coeff i * σ α ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range d, |(q i : ℝ) - P.coeff i| * |σ α| ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← sub_mul, abs_mul, abs_pow]
      _ < ∑ _i ∈ Finset.range d, (1 / (2 * (d : ℝ) * M)) * M := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
              fun i hi ↦ ?_
            exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hq i)
              (h_pow_le σ (Finset.mem_range.mp hi)) (abs_nonneg _) hM_pos
      _ = 1 / 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero P.natDegree)
            field_simp [hd_ne, hM_pos.ne']
  have h_sign (σ : L →+* ℝ) : 0 < ε σ * σ y := by
    have h := abs_lt.mp (h_close σ)
    rcases hε σ with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith
  have hy_ne : y ≠ 0 := by
    obtain ⟨σ₀⟩ := hne
    intro hy0
    have := h_sign σ₀
    simp [hy0] at this
  exact ⟨Units.mk0 y hy_ne, h_sign⟩

omit [EmbeddedNumberField K] [EmbeddedNumberField L] in
variable [NumberField K] [NumberField L] in
/-- Hasse's norm theorem. Let `L / K` be a cyclic extension of number fields. An element `x` in `Kˣ`
that is a local norm at every finite place `v` (a limit of norms from `L` in the completion
`LocField v` of `K` at `v`) and at every real place `φ : K →+* ℝ` (i.e. `0 < φ x` whenever `φ`
does not extend to a real embedding of `L`) is a norm from `Lˣ`. -/
lemma hasse_norm [IsCyclic Gal(L/K)] (x : Kˣ)
    (h_loc : ∀ v : FinPlace K,
      algebraMap K (LocField v) x ∈ closure
        (range fun y : L ↦ algebraMap K (LocField v) (Algebra.norm K y)))
    (h_real : ∀ φ : K →+* ℝ, (∀ ψ : L →+* ℝ, ψ.comp (algebraMap K L) ≠ φ) → 0 < φ x) :
    ∃ z : Lˣ, z.map (Algebra.norm K) = x := by
  classical
  -- First reduce to the case where `x` is totally positive by dividing out the norm of an element
  -- `w ∈ Lˣ` whose signs match `x` at the real places of `K` that split into real places of `L`.
  suffices h_pos : ∀ (x' : Kˣ),
      (∀ v : FinPlace K,
        algebraMap K (LocField v) x' ∈ closure
          (range fun y : L ↦ algebraMap K (LocField v) (Algebra.norm K y))) →
      IsTotallyPositive x'.val →
      ∃ z : Lˣ, z.map (Algebra.norm K) = x' by
    let ε : (L →+* ℝ) → ℝ := fun ψ ↦
      let φ : K →+* ℝ := ψ.comp (algebraMap K L)
      if h : ∃ ψ₀ : L →+* ℝ, ψ₀.comp (algebraMap K L) = φ then
        if ψ = h.choose ∧ φ x.val < 0 then -1 else 1
      else 1
    have hε (ψ : L →+* ℝ) : ε ψ = 1 ∨ ε ψ = -1 := by
      dsimp only [ε]
      split_ifs <;> simp
    obtain ⟨w, hw⟩ := exists_real_sign (L := L) ε hε
    let x' : Kˣ := x * (w.map (Algebra.norm K))⁻¹
    have hx'_loc (v : FinPlace K) :
        algebraMap K (LocField v) x' ∈ closure
          (range fun y : L ↦ algebraMap K (LocField v) (Algebra.norm K y)) := by
      have h_eq : algebraMap K (LocField v) x' =
          algebraMap K (LocField v) x *
            algebraMap K (LocField v) (Algebra.norm K (w⁻¹ : Lˣ).val) := by
        simp [x', map_mul, Units.coe_map, Units.val_inv_eq_inv_val, map_inv₀, Algebra.norm_inv]
      rw [h_eq]
      refine map_mem_closure
        (f := fun z ↦ z * algebraMap K (LocField v) (Algebra.norm K (w⁻¹ : Lˣ).val))
        (by fun_prop) (h_loc v) ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨y * (w⁻¹ : Lˣ).val, by simp [map_mul]⟩
    have hx'_pos : IsTotallyPositive x'.val := by
      intro φ
      have h_mul : φ x'.val = φ x.val * (φ (Algebra.norm K w.val))⁻¹ := by
        simp [x', map_mul, Units.coe_map, Units.val_inv_eq_inv_val]
      rw [h_mul]
      by_cases h_ext : ∃ ψ₀ : L →+* ℝ, ψ₀.comp (algebraMap K L) = φ
      · -- `φ` extends to a real embedding `ψ₀` of `L`, so `φ(N(w)) = ∏_τ (ψ₀ ∘ τ)(w)`.
        set ψ₀ : L →+* ℝ := h_ext.choose
        have hψ₀ : ψ₀.comp (algebraMap K L) = φ := h_ext.choose_spec
        have h_norm : φ (Algebra.norm K w.val) =
            ∏ τ : Gal(L/K), (ψ₀.comp τ.toRingHom) w.val := by
          rw [← hψ₀, RingHom.comp_apply, Algebra.norm_eq_prod_automorphisms, map_prod]
          rfl
        have h_other : ∀ τ : Gal(L/K), τ ≠ 1 → 0 < (ψ₀.comp τ.toRingHom) w.val := by
          intro τ hτ
          have h_comp : (ψ₀.comp τ.toRingHom).comp (algebraMap K L) = φ := by
            ext r
            simp [← hψ₀]
          have h_ne : ψ₀.comp τ.toRingHom ≠ ψ₀ := by
            intro h_eq
            apply hτ
            ext y
            exact ψ₀.injective (RingHom.congr_fun h_eq y)
          have hε_eq : ε (ψ₀.comp τ.toRingHom) = 1 := by
            simp only [ε, h_comp, h_ext, ↓reduceDIte, ψ₀, h_ne, false_and, ↓reduceIte]
          have h := hw (ψ₀.comp τ.toRingHom)
          rwa [hε_eq, one_mul] at h
        have h_one_sign : 0 < φ x.val * ψ₀ w.val := by
          have h_ne0 : φ x.val ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ φ.injective
            (mem_nonZeroDivisors_of_ne_zero x.ne_zero)
          have h1 := hw ψ₀
          have hε_eq : ε ψ₀ = if φ x.val < 0 then -1 else 1 := by
            simp only [ε, hψ₀, h_ext, ↓reduceDIte, ψ₀, true_and]
          rw [hε_eq] at h1
          split_ifs at h1 with hlt
          · exact mul_pos_of_neg_of_neg hlt (by linarith)
          · exact mul_pos (lt_of_le_of_ne (not_lt.mp hlt) h_ne0.symm) (by linarith)
        have h_rest_pos : 0 < ∏ τ ∈ Finset.univ.erase (1 : Gal(L/K)),
            (ψ₀.comp τ.toRingHom) w.val :=
          Finset.prod_pos fun τ hτ ↦ h_other τ (Finset.ne_of_mem_erase hτ)
        have h_prod : φ (Algebra.norm K w.val) =
            ψ₀ w.val * ∏ τ ∈ Finset.univ.erase (1 : Gal(L/K)), (ψ₀.comp τ.toRingHom) w.val := by
          rw [h_norm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Gal(L/K)))]
          rfl
        rw [h_prod, mul_inv, ← mul_assoc]
        have h_div_pos : 0 < φ x.val * (ψ₀ w.val)⁻¹ := by
          have hψ₀_ne : ψ₀ w.val ≠ 0 := fun h0 ↦ by simp [h0] at h_one_sign
          have : φ x.val * (ψ₀ w.val)⁻¹ = (φ x.val * ψ₀ w.val) / (ψ₀ w.val) ^ 2 := by
            field_simp [hψ₀_ne]
          rw [this]
          exact div_pos h_one_sign (sq_pos_of_ne_zero hψ₀_ne)
        exact mul_pos h_div_pos (inv_pos.mpr h_rest_pos)
      · -- `φ` has no real extension to `L`, so every embedding of `L` over `φ` is complex and
        -- `φ(N(w)) > 0`; meanwhile `φ(x) > 0` by `h_real`.
        have hx_pos : 0 < φ x.val := h_real φ (not_exists.mp h_ext)
        let : Algebra K ℂ := (Complex.ofRealHom.comp φ).toAlgebra
        have h_alg (r : K) : algebraMap K ℂ r = (φ r : ℂ) := rfl
        have h_norm_C : (φ (Algebra.norm K w.val) : ℂ) = ∏ σ : L →ₐ[K] ℂ, σ w.val := by
          simpa [h_alg] using Algebra.norm_eq_prod_embeddings K ℂ w.val
        let conj : (L →ₐ[K] ℂ) → (L →ₐ[K] ℂ) := fun σ ↦
          { (starRingEnd ℂ).comp σ.toRingHom with
            commutes' := fun r ↦ by
              change star (σ (algebraMap K L r)) = algebraMap K ℂ r
              rw [σ.commutes, h_alg, Complex.star_def, Complex.conj_ofReal] }
        have h_conj_ne (σ : L →ₐ[K] ℂ) : conj σ ≠ σ := by
          intro h_eq
          have h_im (y : L) : (σ y).im = 0 :=
            Complex.conj_eq_iff_im.mp (AlgHom.congr_fun h_eq y)
          let ψ : L →+* ℝ :=
            { toFun := fun y ↦ (σ y).re
              map_one' := by simp
              map_mul' := fun a b ↦ by simp [Complex.mul_re, h_im]
              map_zero' := by simp
              map_add' := fun a b ↦ by simp }
          refine h_ext ⟨ψ, RingHom.ext fun r ↦ ?_⟩
          change (σ (algebraMap K L r)).re = φ r
          rw [σ.commutes, h_alg, Complex.ofReal_re]
        let toPlace : (L →ₐ[K] ℂ) → NumberField.InfinitePlace L :=
          fun σ ↦ NumberField.InfinitePlace.mk σ.toRingHom
        have h_fiber (v : NumberField.InfinitePlace L) :
            ∏ σ ∈ Finset.univ.filter (fun σ : L →ₐ[K] ℂ ↦ toPlace σ = v), σ w.val =
              ((if h : ∃ σ : L →ₐ[K] ℂ, toPlace σ = v then ‖h.choose w.val‖ ^ 2 else 1 : ℝ) : ℂ) := by
          split_ifs with h
          · set σ := h.choose
            have hσ : toPlace σ = v := h.choose_spec
            have h_set : Finset.univ.filter (fun τ : L →ₐ[K] ℂ ↦ toPlace τ = v) = {σ, conj σ} := by
              ext τ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, ← hσ, toPlace, NumberField.InfinitePlace.mk_eq_iff]
              constructor
              · rintro (h1 | h1)
                · exact Or.inl (AlgHom.ext fun y ↦ RingHom.congr_fun h1 y)
                · refine Or.inr (AlgHom.ext fun y ↦ ?_)
                  have := congrArg (starRingEnd ℂ) (RingHom.congr_fun h1 y)
                  simpa [conj, NumberField.ComplexEmbedding.conjugate_coe_eq] using this
              · rintro (rfl | rfl)
                · exact Or.inl rfl
                · refine Or.inr (RingHom.ext fun y ↦ ?_)
                  simp [conj, NumberField.ComplexEmbedding.conjugate_coe_eq]
            rw [h_set, Finset.prod_pair (h_conj_ne σ).symm]
            change σ w.val * star (σ w.val) = ((‖σ w.val‖ ^ 2 : ℝ) : ℂ)
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · rw [Finset.prod_eq_one]
            · simp
            · intro σ hσ
              exact (h ⟨σ, (Finset.mem_filter.mp hσ).2⟩).elim
        have h_norm_R : φ (Algebra.norm K w.val) =
            ∏ v : NumberField.InfinitePlace L,
              if h : ∃ σ : L →ₐ[K] ℂ, toPlace σ = v then ‖h.choose w.val‖ ^ 2 else 1 := by
          apply Complex.ofReal_injective
          rw [h_norm_C, ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
            (g := toPlace) (fun _ _ ↦ Finset.mem_univ _), Complex.ofReal_prod]
          exact Finset.prod_congr rfl fun v _ ↦ h_fiber v
        have h_norm_pos : 0 < φ (Algebra.norm K w.val) := by
          rw [h_norm_R]
          refine Finset.prod_pos fun v _ ↦ ?_
          split_ifs with h
          · exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (map_ne_zero_of_mem_nonZeroDivisors
              h.choose h.choose.injective (mem_nonZeroDivisors_of_ne_zero w.ne_zero)))
          · exact zero_lt_one
        exact mul_pos hx_pos (inv_pos.mpr h_norm_pos)
    obtain ⟨z', hz'⟩ := h_pos x' hx'_loc hx'_pos
    refine ⟨z' * w, ?_⟩
    rw [map_mul, hz']
    simp [x']
  intro x h_loc hx_pos
  -- Embed `L` in `Ω` and let `χ` cut it out. Then `x` is a norm exactly when the symbol `(χ, x)`
  -- vanishes in the Brauer group, which by Albert–Brauer–Hasse–Noether
  -- (`albert_brauer_hasse_noether`) can be checked place by place; total positivity takes care of
  -- the real places.
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  obtain ⟨χ, hχ⟩ := exists_isProGalois_ker_of_isCyclic (K := K) (L := L) inferInstance
  -- `α` is the symbol `(χ, x)` in the Brauer group.
  set α : (unitsModule Gal(Ω/K)).H2 :=
    cyclicClass (unitsModule Gal(Ω/K)).ρ χ (DiscreteUnits.ofBase Gal(Ω/K) Ω (Additive.ofMul x))
  obtain ⟨U, hU_conj, hU_res⟩ : ∃ U : OpenSubgroup Gal(Ω/K),
      (∀ c : Gal(Ω/K), IsComplexConj c → c ∈ U) ∧ (unitsModule Gal(Ω/K)).resH2 U α = 0 :=
    hx_pos.exists_resH2_cyclicClass_eq_zero (χ := χ)
  -- At a finite place `v` the symbol vanishes since `x` is a limit of norms in `K_v`.
  have h_dec {A : ClosurePlace} {v : FinPlace K} (hv : IsPlaceOver A v) :
      (unitsModule Gal(Ω/K)).resH2 (decompGroup Gal(Ω/K) A) α = 0 :=
    hv.abelianLift_artinAt_eq_one_iff.mp (abelianLift_artinAt_eq_one_of_mem_closure (h_loc v))
  have hα_zero : α = 0 := albert_brauer_hasse_noether α h_dec U hU_conj hU_res
  exact (cyclicClass_eq_zero_iff_norm (J := hχ) x).mp hα_zero

omit [IsGalois K L] in
/-- If the kernel of `χ` is the Galois group of `Ω / L`, then the kernel of `χ ∘ artinMap` has index
`[L : K]` in the finite ideles of `K`. -/
lemma index_ker_abelianLift_comp_artinMap :
    ((abelianLift χ).comp (artinMap Γ)).ker.index = finrank K L := by
  -- The index of `(abelianLift χ).ker` is unchanged by pulling back along the surjection
  -- `artinMap Γ`, and along the quotient map from `Γ`, where the kernel becomes the group `ker χ`
  -- fixing `L`.
  calc
    _ = (abelianLift χ).ker.index := index_comap_of_surjective _ (artinMap_surjective _)
    _ = (ker χ).index := (index_comap_of_surjective _ (mk'_surjective _)).symm
    _ = finrank K L := (eq_fixingSubgroup_of_isProGalois (Γ := Γ) (L := L)).right

/-- The norm group of the extension `L / K` cut out by `χ`: a finite idele `a` of `K` is killed by
`χ ∘ artinMap` exactly when it is a totally positive element of `Kˣ` times the norm of a finite
idele of `L`. A case of the Artin reciprocity law. -/
lemma abelianLift_artinMap_eq_one_iff (a : (𝔸f K)ˣ) :
    abelianLift χ (artinMap Γ a) = 1 ↔
      ∃ (x : Kˣ) (y : (𝔸f L)ˣ),
        IsTotallyPositive x.val ∧ a = principalIdele x * Units.map (adeleNorm K L) y := by
  -- Let `W` be the group generated by the totally positive elements and the norms from `L`. It lies
  -- in the kernel of `χ ∘ artinMap`, which has index `[L : K]`, while the second inequality
  -- (`second_inequality`) bounds the index of `W` by `[L : K]`. Hence the two groups are equal.
  let P : Subgroup Kˣ := ⨅ φ : K →+* ℝ, (Units.posSubgroup ℝ).comap (Units.map φ)
  have h_mem_P (x : Kˣ) : x ∈ P ↔ IsTotallyPositive x.val := mem_iInf
  let W : Subgroup (𝔸f K)ˣ := P.map principalIdele ⊔ (Units.map (adeleNorm K L)).range
  -- `W` is open: an idele `b` near `1` is a unit everywhere and `χ` kills its local symbols,
  -- so it is a norm.
  have h_norms_closed :
      IsClosed ((idelesUnitOff ∅).map (Units.map (adeleNorm K L)) : Set (𝔸f K)ˣ) :=
    (isCompact_idelesUnitOff_empty.image (by fun_prop)).isClosed
  have hW_open : IsOpen (W : Set (𝔸f K)ˣ) := by
    refine isOpen_of_mem_nhds _
      ((eventually_artinAt_eq_one χ).mono fun b ⟨hb_unit, hb_loc⟩ ↦ mem_sup_right ?_)
    -- The norms of the unit ideles form a closed group, so it suffices to treat the ideles with a
    -- single component of `b` (`mem_of_locIdele_mem`). Such a component, killed by `χ`, is the
    -- local norm of some `y` (`exists_localNorm_of_abelianLift_artinAt`), and `y` is a unit
    -- because its norm is.
    apply map_le_range _ (idelesUnitOff ∅)
    apply mem_of_locIdele_mem h_norms_closed
    intro v
    obtain ⟨w, rfl⟩ : ∃ w : FinPlace L, w.below K = v :=
      FinPlace.comap_surjective (algebraMap K L) v
    obtain ⟨y, hy_norm⟩ : ∃ y : (LocField w)ˣ, localNorm K w y = ideleAt (w.below K) b :=
      exists_localNorm_of_abelianLift_artinAt (hb_loc (w.below K))
    -- The norm of `y` has absolute value one, as `b` is a unit at every place.
    have h_norm_one : ‖(localNorm K w y).val‖ = 1 ↔ ‖(ideleAt (w.below K) b).val‖ = 1 := by
      rw [hy_norm]
    have hy_unit : Valued.v y.val = 1 := by
      simpa [mem_idelesUnitOff.mp hb_unit, ideleAt, le_antisymm_iff] using h_norm_one
    refine ⟨locIdele w y, locIdele_mem_idelesUnitOff hy_unit, ?_⟩
    rw [← hy_norm]
    exact adeleNorm_locIdele w y
  have hW_pos (x : Kˣ) (hx : IsTotallyPositive x.val) : principalIdele x ∈ W :=
    mem_sup_left ⟨x, (h_mem_P x).mpr hx, rfl⟩
  have hW_norm (y : (𝔸f L)ˣ) : Units.map (adeleNorm K L) y ∈ W := mem_sup_right ⟨y, rfl⟩
  -- `hW_fin` is used below as an instance, by `index_strictAnti`.
  obtain ⟨(hW_fin : W.FiniteIndex), (hW_index : W.index ≤ finrank K L), -⟩ :=
    second_inequality L hW_open hW_pos hW_norm
  -- `N` is the kernel of `χ ∘ artinMap`. Reciprocity puts the totally positive elements in it,
  -- norm compatibility the norms.
  let N : Subgroup (𝔸f K)ˣ := ((abelianLift χ).comp (artinMap Γ)).ker
  have h_pos_le : P.map principalIdele ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    simp [N, artinMap_principalIdele_eq_one_of_isTotallyPositive ((h_mem_P x).mp hx)]
  have h_norm_le : (Units.map (adeleNorm K L)).range ≤ N := by
    rintro _ ⟨y, rfl⟩
    exact abelianLift_artinMap_adeleNorm y
  -- A strict inclusion `W < N` would make the index of `N` smaller than `[L : K]`.
  have hW_eq : W = N := by
    refine eq_of_le_of_not_lt (sup_le h_pos_le h_norm_le) fun hlt ↦ ?_
    have h_lt : N.index < W.index := index_strictAnti hlt
    have h_ker_index : N.index = finrank K L := index_ker_abelianLift_comp_artinMap χ
    omega
  -- Membership in `W`, written out, is the right side.
  show a ∈ N ↔ _
  rw [← hW_eq]
  simp [W, mem_sup, h_mem_P, eq_comm]

end New
