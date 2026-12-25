import Mathlib
import Conjectures.CenterManuscripts.ModelUnmarkedFamily.GenusAndDivisor

/- SPDX-License-Identifier: Apache-2.0
   Adapted from haor, ModelSectionProducts.DescentAndEval,
   goldbach-proofs d9a4ac908a49aa8f1637312de126c1ab962ec09a.
   This version shares MarkedCore with ModelProjectionEquation to avoid
   duplicate ModelPaddedExistenceCore declarations. The namespace is local
   to the unmarked family and the mathematics is unchanged. -/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelUnmarkedFamily.Sections

open Curve IntermediateField Module MvPolynomial WithZero
open Conjectures.CenterManuscripts.PlaneHighAux
open Conjectures.CenterManuscripts.PlaneHighAux.SimplePole
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore

private abbrev KF := AlgebraicClosure ℚ

section GaloisHelpers

variable {M : Type} [Field M] [Algebra KF M] [Algebra ℚ M]

private abbrev coords' (v : Fin 2 → M) : IntermediateField ℚ M :=
  IntermediateField.adjoin ℚ (Set.range v)

private def full' (v : Fin 2 → M) : Prop :=
  IntermediateField.adjoin KF (Set.range v) = ⊤

private abbrev GalGroup' (v : Fin 2 → M) := M ≃ₐ[coords' v] M

private lemma constant_image_general' (σ : M ≃+* M) (c : KF) :
    ∃ b : KF, σ (algebraMap KF M c) = algebraMap KF M b := by
  have hc : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic c
  have h1 : IsAlgebraic ℚ (σ (algebraMap KF M c)) :=
    hc.ringHom_of_comp_eq (RingHom.id ℚ) (σ.toRingHom.comp (algebraMap KF M))
      Function.injective_id (Subsingleton.elim _ _)
  have h2 : IsAlgebraic KF (σ (algebraMap KF M c)) := h1.tower_top KF
  obtain ⟨b, hb⟩ := isAlgebraic_K_eq_algebraMap h2
  exact ⟨b, hb.symm⟩

private def galK' {v : Fin 2 → M} (σ : GalGroup' v) : KF ≃ₐ[ℚ] KF := by
  have hmap : ∀ c : KF, ∃ b : KF, σ (algebraMap KF M c) = algebraMap KF M b :=
    constant_image_general' σ.toRingEquiv
  have hinv : ∀ c : KF, ∃ b : KF, σ.symm (algebraMap KF M c) = algebraMap KF M b :=
    constant_image_general' σ.symm.toRingEquiv
  let f : KF → KF := fun c => (hmap c).choose
  let g : KF → KF := fun c => (hinv c).choose
  have hf : ∀ c, algebraMap KF M (f c) = σ (algebraMap KF M c) := fun c => (hmap c).choose_spec.symm
  have hg : ∀ c, algebraMap KF M (g c) = σ.symm (algebraMap KF M c) := fun c => (hinv c).choose_spec.symm
  have hinj := (algebraMap KF M).injective
  refine
    { toFun := f
      invFun := g
      left_inv := fun c => hinj (by rw [hg, hf, σ.symm_apply_apply])
      right_inv := fun c => hinj (by rw [hf, hg, σ.apply_symm_apply])
      map_mul' := fun x y => hinj (by rw [map_mul, hf, hf, hf, map_mul, map_mul])
      map_add' := fun x y => hinj (by rw [map_add, hf, hf, hf, map_add, map_add])
      commutes' := fun r => hinj (by
        have hQK : algebraMap KF M (algebraMap ℚ KF r) = algebraMap ℚ M r :=
          RingHom.congr_fun (Subsingleton.elim ((algebraMap KF M).comp (algebraMap ℚ KF))
            (algebraMap ℚ M)) r
        rw [hf, hQK, IsScalarTower.algebraMap_apply ℚ (coords' v) M, AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply ℚ (coords' v) M, ← hQK]) }

private lemma galK'_spec {v : Fin 2 → M} (σ : GalGroup' v) (c : KF) :
    σ (algebraMap KF M c) = algebraMap KF M (galK' σ c) := by
  unfold galK'
  exact (constant_image_general' σ.toRingEquiv c).choose_spec

private lemma generated_general' {v : Fin 2 → M} (hv : full' v) :
    IntermediateField.adjoin (coords' v) (Set.range (algebraMap KF M)) = ⊤ := by
  apply top_unique
  intro z _
  have h : z ∈ IntermediateField.adjoin KF (Set.range v) := by rw [full'] at hv; rw [hv]; trivial
  refine ((IntermediateField.adjoin_subset_adjoin_iff KF).mpr ?_ :
    (IntermediateField.adjoin KF (Set.range v) : Set M) ⊆
      IntermediateField.adjoin (coords' v) (Set.range (algebraMap KF M))) h
  refine ⟨IntermediateField.subset_adjoin _ _, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.algebraMap_mem _ (⟨v i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : coords' v)

private lemma normal_constants_general' (F : IntermediateField ℚ M)
    (h : IntermediateField.adjoin F (Set.range (algebraMap KF M)) = ⊤) :
    Normal F M := by
  have split (y : M) (hy : y ∈ Set.range (algebraMap KF M)) :
      IsIntegral F y ∧ ((minpoly F y).map (algebraMap F M)).Splits := by
    obtain ⟨c, rfl⟩ := hy
    have hc := Algebra.IsIntegral.isIntegral (R := ℚ) c
    have hb : IsIntegral ℚ (algebraMap KF M c) := (hc.isAlgebraic.ringHom_of_comp_eq
      (RingHom.id ℚ) (algebraMap KF M) Function.injective_id (Subsingleton.elim _ _)).isIntegral
    have hm : ((minpoly ℚ (algebraMap KF M c)).map (algebraMap ℚ M)).Splits := by
      have hQK : algebraMap ℚ M = (algebraMap KF M).comp (algebraMap ℚ KF) := Subsingleton.elim _ _
      rw [hQK, ← Polynomial.map_map]
      exact IsAlgClosed.splits_domain _
    rw [IsScalarTower.algebraMap_eq ℚ F M, ← Polynomial.map_map] at hm
    exact ⟨hb.tower_top, hm.of_dvd (Polynomial.map_ne_zero
      (Polynomial.map_ne_zero (minpoly.ne_zero hb)))
      ((Polynomial.map_dvd_map' _).mpr (minpoly.dvd_map_of_isScalarTower ℚ F _))⟩
  have halg := IntermediateField.isAlgebraic_adjoin (K := F) (S := Set.range (algebraMap KF M))
    (fun x hx => (split x hx).1)
  rw [h] at halg
  apply normal_iff.mpr
  intro x
  have ha : IsAlgebraic F (⟨x, mem_top⟩ : (⊤ : IntermediateField F M)) :=
    Algebra.IsAlgebraic.isAlgebraic _
  refine ⟨(ha.algHom (⊤ : IntermediateField F M).val).isIntegral, ?_⟩
  exact IntermediateField.splits_of_mem_adjoin F M split (by rw [h]; trivial)

private lemma fixed_iff_general' {v : Fin 2 → M} (hv : full' v) (x : M) :
    x ∈ coords' v ↔ ∀ σ : GalGroup' v, σ x = x := by
  have hn := normal_constants_general' _ (generated_general' hv)
  have hg : IsGalois (coords' v) M := isGalois_iff.mpr ⟨inferInstance, hn⟩
  rw [← InfiniteGalois.mem_range_algebraMap_iff_fixed]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩

private lemma constants_eq_general' {l : L} {v : Fin 2 → M}
    (model : IsPlaneModel (extK l) (v 0) (v 1)) :
    ∀ c : KF, algebraMap KF M c ∈ coords' v → c ∈ Set.range (algebraMap ℚ KF) := by
  intro c hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr
  intro σ
  obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_range_iff ℚ v _).mp hc
  by_cases hs : MvPolynomial.aeval v s = 0
  · rw [hs, div_zero] at he
    have h0 := (algebraMap KF M).injective (he.trans (map_zero _).symm)
    rw [h0, map_zero]
  let P := extK l
  let f := MvPolynomial.map (σ := Fin 2) (algebraMap ℚ KF)
  have fixed (q0 : MvPolynomial (Fin 2) ℚ) : MvPolynomial.map σ.toRingEquiv.toRingHom (f q0) = f q0 := by
    unfold f
    rw [MvPolynomial.map_map, show σ.toRingEquiv.toRingHom.comp (algebraMap ℚ KF) = algebraMap ℚ KF
      from RingHom.ext (fun x => σ.commutes x)]
  have compat (q0 : MvPolynomial (Fin 2) ℚ) : MvPolynomial.aeval v (f q0) = MvPolynomial.aeval v q0 := by
    unfold f
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom,
      show (algebraMap KF M).comp (algebraMap ℚ KF) = algebraMap ℚ M from Subsingleton.elim _ _,
      MvPolynomial.aeval_eq_eval₂Hom]
  have hv_vec : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  have hd : P ∣ f r - MvPolynomial.C c * f s := by
    refine (model.aeval_eq_zero_iff_dvd _).mp ?_
    rw [hv_vec, map_sub, map_mul, MvPolynomial.aeval_C, compat, compat, ← (eq_div_iff hs).mp he, sub_self]
  have hd' := map_dvd (MvPolynomial.map (σ := Fin 2) σ.toRingEquiv.toRingHom) hd
  have ip : MvPolynomial.map σ.toRingEquiv.toRingHom P = P := by
    unfold P extK
    rw [MvPolynomial.map_map, show σ.toRingEquiv.toRingHom.comp (Int.castRingHom KF) =
      Int.castRingHom KF by ext; simp]
  rw [ip, map_sub, map_mul, MvPolynomial.map_C, fixed, fixed] at hd'
  obtain ⟨q0, hq0⟩ := hd'
  have hh := congrArg (MvPolynomial.aeval v) hq0
  have hP0 : MvPolynomial.aeval v P = 0 := by rw [← hv_vec]; exact model.aeval_eq_zero
  rw [map_sub, map_mul, MvPolynomial.aeval_C, compat, compat, map_mul,
    hP0, zero_mul, sub_eq_zero] at hh
  apply (algebraMap KF M).injective
  apply mul_right_cancel₀ hs
  exact hh.symm.trans ((eq_div_iff hs).mp he).symm

private lemma scalar_span_general' (F : IntermediateField ℚ M)
    (hg : IntermediateField.adjoin F (Set.range (algebraMap KF M)) = ⊤) (x : M) :
    x ∈ Submodule.span KF (F : Set M) := by
  let S := Set.range (algebraMap KF M)
  have halg_const : ∀ c : KF, IsAlgebraic ℚ (algebraMap KF M c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).ringHom_of_comp_eq
      (RingHom.id ℚ) (algebraMap KF M) Function.injective_id (Subsingleton.elim _ _)
  have eq : Algebra.adjoin F S = ⊤ := by
    apply (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (F := F) (S := S) ?_).mp
    · exact hg
    · rintro _ ⟨c, rfl⟩
      exact (halg_const c).tower_top F
  have hx : x ∈ (Algebra.adjoin F S).toSubmodule := by rw [eq]; trivial
  rw [Algebra.adjoin_eq_span] at hx
  have sub : (Submonoid.closure S : Set M) ⊆ S :=
    show Submonoid.closure S ≤ (algebraMap KF M).range.toSubmonoid from Submonoid.closure_le.mpr
      (fun _ h => h)
  let W := Submodule.span KF (F : Set M)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := sub hy
    simpa only [Algebra.smul_def, mul_one] using
      W.smul_mem c (Submodule.subset_span (show (1 : M) ∈ (F : Set M) from F.one_mem))
  | zero => exact W.zero_mem
  | add a b _ _ ha hb => exact W.add_mem ha hb
  | smul a b hmem hb =>
    clear hmem
    change (a : M) * b ∈ W
    induction hb using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (F.mul_mem a.property hy)
    | zero => rw [mul_zero]; exact W.zero_mem
    | add y z _ _ ih ik => rw [mul_add]; exact W.add_mem ih ik
    | smul c y _ ih => rw [mul_smul_comm]; exact W.smul_mem _ ih

private lemma finite_conjugates_general' {v : Fin 2 → M} (hv : full' v) (x : M) :
    (Set.range (fun σ : GalGroup' v => σ x)).Finite := by
  have hn := normal_constants_general' _ (generated_general' hv)
  apply (Polynomial.rootSet_finite (minpoly (coords' v) x) M).subset
  rintro _ ⟨σ, rfl⟩
  exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero (hn.isIntegral x), by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩

private def Stable' (v : Fin 2 → M) (W : Submodule KF M) : Prop :=
  ∀ σ : GalGroup' v, ∀ x ∈ W, σ x ∈ W

private lemma average_general' {v : Fin 2 → M} (hv : full' v) (W U : Submodule KF M)
    (hw : Stable' v W) (hu : ∀ z ∈ W, z ∈ coords' v → z ∈ U)
    (x : M) (hx : x ∈ W) (hd : ∀ σ : GalGroup' v, σ x - x ∈ U) : x ∈ U := by
  classical
  let s := (finite_conjugates_general' hv x).toFinset
  have mem (y : M) : y ∈ s ↔ ∃ σ : GalGroup' v, σ x = y :=
    (finite_conjugates_general' hv x).mem_toFinset
  have hsum : ∑ y ∈ s, y ∈ W := by
    refine W.sum_mem fun y hy => ?_
    obtain ⟨σ, rfl⟩ := (mem y).mp hy
    exact hw σ x hx
  have fix : ∑ y ∈ s, y ∈ coords' v := by
    apply (fixed_iff_general' hv _).mpr
    intro σ
    rw [map_sum]
    refine Finset.sum_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      (fun _ _ => rfl)
    · intro y hy
      obtain ⟨τ, rfl⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨τ.trans σ, rfl⟩
    · intro y hy
      obtain ⟨τ, rfl⟩ := (mem y).mp hy
      exact ⟨σ.symm (τ x), (mem _).mpr ⟨τ.trans σ.symm, rfl⟩, σ.apply_symm_apply _⟩
  have hdiff : ∑ y ∈ s, (y - x) ∈ U := by
    refine U.sum_mem fun y hy => ?_
    obtain ⟨σ, rfl⟩ := (mem y).mp hy
    exact hd σ
  rw [Finset.sum_sub_distrib, Finset.sum_const] at hdiff
  have hm : s.card • x ∈ U := by simpa using U.sub_mem (hu _ hsum fix) hdiff
  have hs : s.Nonempty := ⟨x, (mem x).mpr ⟨AlgEquiv.refl, rfl⟩⟩
  have hn : (s.card : KF) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [← Nat.cast_smul_eq_nsmul KF] at hm
  simpa [smul_smul, hn] using U.smul_mem (s.card : KF)⁻¹ hm

private theorem stable_span_general' {v : Fin 2 → M} (hv : full' v) {W U : Submodule KF M}
    (hw : Stable' v W) (hu : ∀ z ∈ W, z ∈ coords' v → z ∈ U) : W ≤ U := by
  classical
  have aux (s : Finset M) : (s : Set M) ⊆ coords' v →
      ∀ x ∈ Submodule.span KF (s : Set M), x ∈ W → x ∈ U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      simp only [Finset.coe_insert, Set.insert_subset_iff]
      rintro ⟨ha, hs⟩ x hx hW
      obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hx
      by_cases hc : c = 0
      · subst c
        simp only [zero_smul, zero_add] at hW ⊢
        exact ih hs z hz hW
      let y := c⁻¹ • z
      have hy : y ∈ Submodule.span KF (s : Set M) := Submodule.smul_mem _ _ hz
      have hwy : a + y ∈ W := by
        simpa only [smul_add, inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hW
      have hmem : a + y ∈ U := by
        apply average_general' hv W U hw hu _ hwy
        intro σ
        refine ih hs _ ?_ (W.sub_mem (hw σ _ hwy) hwy)
        rw [map_add, (fixed_iff_general' hv _).mp ha σ, add_sub_add_left_eq_sub]
        apply Submodule.sub_mem _ _ hy
        have hσ_mem : ∀ w ∈ Submodule.span KF (s : Set M), σ w ∈ Submodule.span KF (s : Set M) := by
          intro w hw'
          induction hw' using Submodule.span_induction with
          | mem b hb =>
            rw [(fixed_iff_general' hv _).mp (hs hb) σ]
            exact Submodule.subset_span hb
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add u1 u2 _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
          | smul d u _ ihu =>
            rw [Algebra.smul_def, map_mul, galK'_spec, ← Algebra.smul_def]
            exact Submodule.smul_mem _ _ ihu
        exact hσ_mem y hy
      simpa only [y, smul_add, smul_inv_smul₀ hc] using U.smul_mem c hmem
  intro x hxW
  have hxsp : x ∈ Submodule.span KF (coords' v : Set M) :=
    scalar_span_general' (coords' v) (generated_general' hv) x
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_span_finite_of_mem_span hxsp
  exact aux s hs x hxs hxW

end GaloisHelpers

private lemma rat_smul_eq_mul_any {R : Type*} [Field R] [CharZero R]
    (instM : Module ℚ R) (q0 : ℚ) (x : R) :
    @HSMul.hSMul ℚ R R (@instHSMul ℚ R instM.toSMul) q0 x = (q0 : R) * x := by
  let sm : ℚ → R → R := fun a b => @HSMul.hSMul ℚ R R (@instHSMul ℚ R instM.toSMul) a b
  change sm q0 x = (q0 : R) * x
  have h1s : ∀ y : R, sm 1 y = y := instM.one_smul
  have h0s : ∀ y : R, sm 0 y = 0 := instM.zero_smul
  have hads : ∀ (a b : ℚ) (y : R), sm (a + b) y = sm a y + sm b y := instM.add_smul
  have hmuls : ∀ (a b : ℚ) (y : R), sm (a * b) y = sm a (sm b y) := instM.mul_smul
  have hnegs : ∀ (a : ℚ) (y : R), sm (-a) y = -sm a y := fun a y => by
    apply eq_neg_of_add_eq_zero_left
    rw [← hads, neg_add_cancel, h0s]
  have hnat : ∀ (n : ℕ) (y : R), (n : R) * y = sm (n : ℚ) y := fun n y => by
    induction n with
    | zero => simp [h0s]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ih, Nat.cast_succ, hads, h1s]
  have hint : ∀ (z : ℤ) (y : R), (z : R) * y = sm (z : ℚ) y := fun z y => by
    cases z with
    | ofNat n => simpa using hnat n y
    | negSucc n =>
      rw [Int.cast_negSucc, Int.cast_negSucc, neg_mul, hnegs, ← hnat (n + 1) y]
  have hdnR : (q0.den : R) ≠ 0 := Nat.cast_ne_zero.mpr q0.den_nz
  apply mul_left_cancel₀ hdnR
  rw [hnat q0.den (sm q0 x), ← hmuls, show (q0.den : ℚ) * q0 = (q0.num : ℚ) by
    rw [mul_comm, Rat.mul_den_eq_num], ← hint q0.num x, ← mul_assoc]
  congr 1
  have hq : ((q0.den : ℚ) * q0 : R) = (q0.num : R) := by
    exact_mod_cast (mul_comm (q0.den : ℚ) q0).trans (Rat.mul_den_eq_num q0)
  simpa only [Rat.cast_mul, Rat.cast_natCast] using hq.symm

private lemma coe_rat_smul_coords {M : Type} [Field M] [Algebra KF M] [Algebra ℚ M]
    (v : Fin 2 → M) [instM : Module ℚ (coords' v)] (q0 : ℚ) (x : coords' v) :
    ((@HSMul.hSMul ℚ (coords' v) (coords' v) (@instHSMul ℚ (coords' v) instM.toSMul) q0 x :
      coords' v) : M) = algebraMap KF M (algebraMap ℚ KF q0) * (x : M) := by
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap KF M).injective
  have hsm := rat_smul_eq_mul_any instM q0 x
  have hsub : ∀ y : coords' v, (y : M) = (coords' v).toSubfield.subtype y := fun _ => rfl
  rw [hsm, hsub, map_mul, map_ratCast]
  congr 1
  exact RingHom.congr_fun
    (Subsingleton.elim (Rat.castHom M) ((algebraMap KF M).comp (algebraMap ℚ KF))) q0

private lemma linear_disjoint_coords {M : Type} [Field M] [Algebra KF M] [Algebra ℚ M]
    {v : Fin 2 → M} (hv : full' v)
    (hc : ∀ c : KF, algebraMap KF M c ∈ coords' v → c ∈ Set.range (algebraMap ℚ KF))
    {ι : Type*} (s : Finset ι) (a : ι → coords' v) (c : ι → KF)
    (ha : LinearIndependent ℚ (fun i : s => a i.1))
    (hsum : ∑ i ∈ s, algebraMap KF M (c i) * (a i : M) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  have haux : ∀ k : ℕ, ∀ c : ι → KF,
      (s.filter (fun i => c i ≠ 0)).card ≤ k →
      ∑ i ∈ s, algebraMap KF M (c i) * (a i : M) = 0 →
      ∀ i ∈ s, c i = 0 := by
    intro k
    induction k with
    | zero =>
      intro c hcard _ i hi
      by_contra hne
      have hpos : 0 < (s.filter (fun j => c j ≠ 0)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
      omega
    | succ k ih =>
      intro c hcard hs
      by_cases hall : ∀ i ∈ s, c i = 0
      · exact hall
      · push Not at hall
        obtain ⟨i₀, hi₀, hc₀⟩ := hall
        let d : ι → KF := fun i => (c i₀)⁻¹ * c i
        have hd₀ : d i₀ = 1 := inv_mul_cancel₀ hc₀
        have hsumd : ∑ i ∈ s, algebraMap KF M (d i) * (a i : M) = 0 := by
          have h1 : ∑ i ∈ s, algebraMap KF M (d i) * (a i : M) =
              algebraMap KF M (c i₀)⁻¹ * ∑ i ∈ s, algebraMap KF M (c i) * (a i : M) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [d, map_mul, mul_assoc]
          rw [h1, hs, mul_zero]
        have hd_fix : ∀ σ : GalGroup' v, ∀ i ∈ s, galK' σ (d i) = d i := by
          intro σ
          let e : ι → KF := fun i => galK' σ (d i) - d i
          have he₀ : e i₀ = 0 := by simp [e, hd₀]
          have hsub : s.filter (fun i => e i ≠ 0) ⊆ (s.filter (fun i => c i ≠ 0)).erase i₀ := by
            intro i hi
            rw [Finset.mem_filter] at hi
            rw [Finset.mem_erase, Finset.mem_filter]
            refine ⟨?_, hi.1, ?_⟩
            · rintro rfl; exact hi.2 he₀
            · intro hci0; apply hi.2; simp [e, d, hci0]
          have hcard_e : (s.filter (fun i => e i ≠ 0)).card ≤ k := by
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi₀, hc₀⟩)] at h1
            omega
          have hsume : ∑ i ∈ s, algebraMap KF M (e i) * (a i : M) = 0 := by
            have hσ := congrArg σ hsumd
            rw [map_sum, map_zero] at hσ
            have hσ' : ∑ i ∈ s, algebraMap KF M (galK' σ (d i)) * (a i : M) = 0 := by
              refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hσ
              rw [map_mul, (fixed_iff_general' hv (a i : M)).mp (a i).property σ, galK'_spec]
            have hdiff : ∑ i ∈ s, algebraMap KF M (e i) * (a i : M) =
                (∑ i ∈ s, algebraMap KF M (galK' σ (d i)) * (a i : M)) -
                (∑ i ∈ s, algebraMap KF M (d i) * (a i : M)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [e, map_sub]
              ring
            rw [hdiff, hσ', hsumd, sub_self]
          intro i hi
          exact sub_eq_zero.mp (ih e hcard_e hsume i hi)
        have hd_rat : ∀ i ∈ s, ∃ r : ℚ, algebraMap ℚ KF r = d i := by
          intro i hi
          apply hc (d i)
          apply (fixed_iff_general' hv _).mpr
          intro σ
          rw [galK'_spec, hd_fix σ i hi]
        let r : s → ℚ := fun i => (hd_rat i.1 i.2).choose
        have hr : ∀ i : s, algebraMap ℚ KF (r i) = d i.1 := fun i => (hd_rat i.1 i.2).choose_spec
        have hr0 : r ⟨i₀, hi₀⟩ = 0 := by
          refine (Fintype.linearIndependent_iff.mp ha r ?_) ⟨i₀, hi₀⟩
          apply Subtype.ext
          rw [IntermediateField.coe_zero]
          have hsub : ∀ y : coords' v, (y : M) = (coords' v).toSubfield.subtype y := fun _ => rfl
          rw [hsub, map_sum, ← hsumd, ← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hsub, coe_rat_smul_coords v, hr i]
        have h10 : (0 : KF) = 1 := by
          calc (0 : KF) = algebraMap ℚ KF (r ⟨i₀, hi₀⟩) := by rw [hr0, map_zero]
            _ = d i₀ := hr ⟨i₀, hi₀⟩
            _ = 1 := hd₀
        exact absurd h10 zero_ne_one
  exact haux (s.filter (fun i => c i ≠ 0)).card c le_rfl hsum

private lemma place_ord_eq_of_val_eq {M : Type} [Field M] [Algebra KF M]
    (P Q : Place KF M) (x : M) (h : Q.1 x = P.1 x) : Q.ord x = P.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hQ : Q.1 x = exp (-Q.ord x) := Q.valuation_eq_exp_neg_ord hx
    have hP : P.1 x = exp (-P.ord x) := P.valuation_eq_exp_neg_ord hx
    rw [hQ, hP] at h
    have hneg : -Q.ord x = -P.ord x := WithZero.exp_injective h
    omega

private lemma stable_hyperplaneDivisor {M : Type} [Field M] [Algebra KF M] [Algebra ℚ M]
    [IsFunctionField KF M] (v : Fin 2 → M) :
    Stable' v (hyperplaneDivisor v).sections := by
  intro σ f hf P
  let Qval : Valuation M ℤᵐ⁰ := P.1.comap σ.toRingEquiv.toRingHom
  have hQ_surj : Function.Surjective Qval := fun g => by
    obtain ⟨y, hy⟩ := P.2.1 g
    exact ⟨σ.symm y, by simpa [Qval] using hy⟩
  have hQ_triv : ∀ a : KF, a ≠ 0 → Qval (algebraMap KF M a) = 1 := fun a ha => by
    change P.1 (σ (algebraMap KF M a)) = 1
    rw [galK'_spec]
    exact P.2.2 (galK' σ a) (by intro h0; exact ha ((galK' σ).injective (h0.trans (map_zero _).symm)))
  let Q : Place KF M := ⟨Qval, hQ_surj, hQ_triv⟩
  have hQv : ∀ i : Fin 2, Q.1 (v i) = P.1 (v i) := fun i => by
    change P.1 (σ (v i)) = P.1 (v i)
    have hmem : v i ∈ coords' v := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have hfix : σ (v i) = v i := σ.commutes ⟨v i, hmem⟩
    rw [hfix]
  have hQord : ∀ i : Fin 2, Q.ord (v i) = P.ord (v i) := fun i =>
    place_ord_eq_of_val_eq P Q (v i) (hQv i)
  have hHD : hyperplaneDivisor v Q = hyperplaneDivisor v P := by
    simp only [hyperplaneDivisor, Finsupp.sup_apply, poles_apply, hQord 0, hQord 1]
  have hQf := hf Q
  rw [hHD] at hQf
  exact hQf

private lemma exists_rat_basis_hyperplane {M : Type} [Field M] [Algebra KF M] [Algebra ℚ M]
    {l : L} {v : Fin 2 → M} (hfull : full' v)
    (model : IsPlaneModel (extK l) (v 0) (v 1))
    (hg : letI : IsFunctionField KF M := model.isFunctionField; genus KF M = 1)
    (hn3 : 3 ≤ (poly l).totalDegree) :
    letI : IsFunctionField KF M := model.isFunctionField
    let n := (poly l).totalDegree
    ∃ b : Fin n → M,
      (∀ i, b i ∈ coords' v) ∧
      Submodule.span KF (Set.range b) = (hyperplaneDivisor v).sections ∧
      (∃ i : Fin n, b i = 1) ∧
      (∃ i : Fin n, b i = v 0) ∧
      (∃ i : Fin n, b i = v 1) := by
  classical
  have : IsFunctionField KF M := model.isFunctionField
  have : IsIntegrallyClosedIn KF M := isIntegrallyClosedIn_K
  let n := (poly l).totalDegree
  let D := hyperplaneDivisor v
  have hdeg : D.deg = (n : ℤ) := deg_hyperplaneDivisor model
  have hg' : genus KF M = 1 := hg
  have hD_ell : finrank KF D.sections = n := by
    have h1' : (D.ell : ℤ) = (n : ℤ) := by
      rw [Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (by rw [hdeg, hg']; omega), hdeg, hg']
      omega
    exact_mod_cast h1'
  have hconst : ∀ c : KF, algebraMap KF M c ∈ coords' v → c ∈ Set.range (algebraMap ℚ KF) :=
    constants_eq_general' model
  let WQ : Submodule ℚ (coords' v) :=
    { carrier := {z : coords' v | (z : M) ∈ D.sections}, add_mem' := fun hx hy => D.sections.add_mem hx hy
      zero_mem' := D.sections.zero_mem
      smul_mem' := fun q z hz => by
        change (_ : M) ∈ D.sections
        rw [coe_rat_smul_coords v q z, ← Algebra.smul_def]
        exact D.sections.smul_mem _ hz }
  have hWQ_li_lift : ∀ {ι : Type} (f : ι → WQ),
      LinearIndependent ℚ f →
      LinearIndependent KF (fun i => ((f i : coords' v) : M)) := by
    intro ι f hf
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hfa : LinearIndependent ℚ (fun j : s => (f j.1 : coords' v)) :=
      (hf.map' WQ.subtype (Submodule.ker_subtype WQ)).comp Subtype.val Subtype.val_injective
    apply linear_disjoint_coords hfull hconst s (fun j => (f j : coords' v)) c hfa _ i hi
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum
    rw [Algebra.smul_def]
  let B0 := Module.Basis.ofVectorSpace ℚ WQ
  let ι0 := Module.Basis.ofVectorSpaceIndex ℚ WQ
  have hB0_K_li : LinearIndependent KF (fun i : ι0 => (⟨((B0 i : coords' v) : M), (B0 i).2⟩ : D.sections)) := by
    have hli := hWQ_li_lift (fun i => B0 i) B0.linearIndependent
    exact LinearIndependent.of_comp D.sections.subtype hli
  have : Finite ι0 := not_infinite_iff_finite.mp fun hinf => by
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι0 (n + 1)
    have hli_s : LinearIndependent KF (fun i : s => (⟨((B0 i.1 : coords' v) : M), (B0 i.1).2⟩ : D.sections)) :=
      hB0_K_li.comp Subtype.val Subtype.val_injective
    have hle := hli_s.fintype_card_le_finrank
    rw [Fintype.card_coe, hs, hD_ell] at hle
    omega
  let _ : Fintype ι0 := Fintype.ofFinite ι0
  have : FiniteDimensional ℚ WQ := Module.Finite.of_basis B0
  have hcard_le : Fintype.card ι0 ≤ n := by
    have h1' := hB0_K_li.fintype_card_le_finrank
    rwa [hD_ell] at h1'
  have hspan_from_Q : ∀ {ι : Type} (f : ι → WQ),
      Submodule.span ℚ (Set.range f) = ⊤ →
      Submodule.span KF (Set.range (fun i => ((f i : coords' v) : M))) = D.sections := by
    intro ι f hf
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (f i).2
    · apply stable_span_general' hfull (stable_hyperplaneDivisor v)
      intro z hzD hzC
      suffices hmem : ∀ y : WQ, y ∈ Submodule.span ℚ (Set.range f) →
          ((y : coords' v) : M) ∈ Submodule.span KF (Set.range (fun i => ((f i : coords' v) : M))) by
        exact hmem ⟨⟨z, hzC⟩, hzD⟩ (by rw [hf]; trivial)
      intro y hy
      induction hy using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul q a _ ha =>
        rw [Submodule.coe_smul, coe_rat_smul_coords v q (a : coords' v), ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ ha
  have hB0_span : Submodule.span KF (Set.range (fun i : ι0 => ((B0 i : coords' v) : M))) = D.sections :=
    hspan_from_Q (fun i => B0 i) B0.span_eq
  have hcard_ge : n ≤ Fintype.card ι0 := by
    have h1' : finrank KF D.sections ≤ Fintype.card ι0 := by
      rw [← hB0_span]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    rwa [hD_ell] at h1'
  have hfinWQ : finrank ℚ WQ = n := by
    rw [Module.finrank_eq_card_basis B0]
    change Fintype.card ι0 = n
    omega
  let c1 : coords' v := ⟨1, IntermediateField.one_mem _⟩
  let cx : coords' v := ⟨v 0, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
  let cy : coords' v := ⟨v 1, IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩⟩
  let w1 : WQ := ⟨c1, one_mem_hyperplaneDivisor v⟩
  let wx : WQ := ⟨cx, coord0_mem_hyperplaneDivisor v⟩
  let wy : WQ := ⟨cy, coord1_mem_hyperplaneDivisor v⟩
  let u3 : Fin 3 → WQ := ![w1, wx, wy]
  have hu3_li : LinearIndependent ℚ u3 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgM : ∑ i : Fin 3, algebraMap KF M (algebraMap ℚ KF (g i)) * ((u3 i : coords' v) : M) = 0 := by
      have hsub := congrArg (fun z : WQ => (coords' v).toSubfield.subtype (z : coords' v)) hg
      rw [Submodule.coe_sum, map_sum, Submodule.coe_zero, map_zero] at hsub
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hsub
      change (coords' v).toSubfield.subtype ((g i • u3 i : WQ) : coords' v) = _
      rw [Submodule.coe_smul]
      exact coe_rat_smul_coords v (g i) (u3 i : coords' v)
    rw [Fin.sum_univ_three] at hgM
    simp only [u3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, w1, wx, wy, c1, cx, cy] at hgM
    let L : MvPolynomial (Fin 2) KF :=
      C (algebraMap ℚ KF (g 0)) + C (algebraMap ℚ KF (g 1)) * X 0 + C (algebraMap ℚ KF (g 2)) * X 1
    have hL0 : aeval ![v 0, v 1] L = 0 := by
      simp only [L, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination hgM
    have hdvd : extK l ∣ L := (model.aeval_eq_zero_iff_dvd L).mp hL0
    have hLzero : L = 0 := by
      by_contra hLne
      obtain ⟨q, hq⟩ := hdvd
      have hqne : q ≠ 0 := by rintro rfl; simp at hq; exact hLne hq
      have hdeg_le : (extK l).totalDegree ≤ L.totalDegree := by
        rw [hq, totalDegree_mul_of_isDomain model.irreducible.ne_zero hqne]
        omega
      have hLdeg : L.totalDegree ≤ 1 := by
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
          exact (totalDegree_mul _ _).trans (by simp)
        · exact (totalDegree_mul _ _).trans (by simp)
      rw [totalDegree_extK] at hdeg_le
      omega
    have hc0 : g 0 = 0 := by
      have h0 := congrArg (fun p : MvPolynomial (Fin 2) KF => p.coeff 0) hLzero
      have h10 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
        intro h; simpa using congrArg (fun d => d 0) h
      have h01 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
        intro h; simpa using congrArg (fun d => d 1) h
      simp [L, coeff_C, coeff_C_mul, coeff_X, h10, h01] at h0
      exact h0
    have hc1 : g 1 = 0 := by
      have h1' := congrArg (fun p : MvPolynomial (Fin 2) KF => p.coeff (Finsupp.single 0 1)) hLzero
      have h0_10 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; simpa using congrArg (fun d => d 0) h
      have h01_10 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; simpa using congrArg (fun d => d 0) h
      simp [L, coeff_C, coeff_C_mul, coeff_X, h0_10, h01_10] at h1'
      exact h1'
    have hc2 : g 2 = 0 := by
      have h2' := congrArg (fun p : MvPolynomial (Fin 2) KF => p.coeff (Finsupp.single 1 1)) hLzero
      have h0_01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; simpa using congrArg (fun d => d 1) h
      have h10_01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; simpa using congrArg (fun d => d 1) h
      simp [L, coeff_C, coeff_C_mul, coeff_X, h0_01, h10_01] at h2'
      exact h2'
    intro i
    fin_cases i <;> assumption
  let U3 : Submodule ℚ WQ := Submodule.span ℚ (Set.range u3)
  obtain ⟨C3, hC3⟩ := Submodule.exists_isCompl U3
  have hfinU3 : finrank ℚ U3 = 3 := by
    rw [finrank_span_eq_card hu3_li, Fintype.card_fin]
  have hsum_dim : finrank ℚ U3 + finrank ℚ C3 = n := by
    have h1' := Submodule.finrank_sup_add_finrank_inf_eq U3 C3
    rw [hC3.sup_eq_top, hC3.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinWQ] at h1'
    exact h1'.symm
  have : Module.Free ℚ C3 := Module.Free.of_divisionRing ℚ C3
  let BC := Module.finBasis ℚ C3
  let m := finrank ℚ C3
  have hm : 3 + m = n := by omega
  let eFin : Fin 3 ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hm)
  let bQ : Fin n → WQ := fun i =>
    match eFin.symm i with
    | Sum.inl j => u3 j
    | Sum.inr j => (BC j : WQ)
  have hbQ_span : Submodule.span ℚ (Set.range bQ) = ⊤ := by
    apply top_unique
    rw [← hC3.sup_eq_top, sup_le_iff]
    constructor
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨eFin (Sum.inl j), ?_⟩
      simp [bQ]
    · rw [← Submodule.map_subtype_top C3, ← BC.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨eFin (Sum.inr j), ?_⟩
      simp [bQ]
  let b : Fin n → M := fun i => ((bQ i : coords' v) : M)
  refine ⟨b, fun i => (bQ i).1.property, hspan_from_Q bQ hbQ_span, ?_, ?_, ?_⟩
  · refine ⟨eFin (Sum.inl 0), ?_⟩
    simp [b, bQ, u3, w1, c1]
  · refine ⟨eFin (Sum.inl 1), ?_⟩
    simp [b, bQ, u3, wx, cx]
  · refine ⟨eFin (Sum.inl 2), ?_⟩
    simp [b, bQ, u3, wy, cy]

private lemma clear_denominators_rat {M : Type} [Field M] [Algebra KF M] [Algebra ℚ M]
    {v : Fin 2 → M} {n : ℕ} (b : Fin n → M) (hb : ∀ i, b i ∈ coords' v) :
    ∃ (D : L) (r : Fin n → L),
      MvPolynomial.aeval v (poly D) ≠ 0 ∧
      ∀ i : Fin n, b i = MvPolynomial.aeval v (poly (r i)) / MvPolynomial.aeval v (poly D) := by
  classical
  have hrep : ∀ i : Fin n, ∃ p q : QP, MvPolynomial.aeval v q ≠ 0 ∧
      b i = MvPolynomial.aeval v p / MvPolynomial.aeval v q := fun i => by
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ v (b i)).mp (hb i)
    by_cases hq : MvPolynomial.aeval v q = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hq, div_zero] at hpq
      simp [hpq]
    · exact ⟨p, q, hq, hpq⟩
  let p : Fin n → QP := fun i => (hrep i).choose
  let q : Fin n → QP := fun i => (hrep i).choose_spec.choose
  have hq_ne : ∀ i, MvPolynomial.aeval v (q i) ≠ 0 := fun i => (hrep i).choose_spec.choose_spec.1
  have hpq : ∀ i, b i = MvPolynomial.aeval v (p i) / MvPolynomial.aeval v (q i) :=
    fun i => (hrep i).choose_spec.choose_spec.2
  let Qrat : QP := ∏ i : Fin n, q i
  let Prat : Fin n → QP := fun i => p i * ∏ j ∈ Finset.univ.erase i, q j
  have hQrat_ne : MvPolynomial.aeval v Qrat ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hq_ne i)
  have hratio_rat : ∀ i : Fin n, b i = MvPolynomial.aeval v (Prat i) / MvPolynomial.aeval v Qrat := by
    intro i
    rw [hpq i]
    have hsplit : Qrat = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    have hrest_ne : MvPolynomial.aeval v (∏ j ∈ Finset.univ.erase i, q j) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => hq_ne j)
    rw [hsplit, map_mul, map_mul]
    exact (mul_div_mul_right _ _ hrest_ne).symm
  obtain ⟨NQ, DZ, hNQ_pos, hDZ⟩ := clear_denom_mv Qrat
  have hR_ex : ∀ i : Fin n, ∃ (Ni : ℕ) (RZi : MvPolynomial (Fin 2) ℤ),
      0 < Ni ∧ MvPolynomial.map (Int.castRingHom ℚ) RZi = C (Ni : ℚ) * Prat i :=
    fun i => clear_denom_mv (Prat i)
  let Ni : Fin n → ℕ := fun i => (hR_ex i).choose
  let RZi : Fin n → MvPolynomial (Fin 2) ℤ := fun i => (hR_ex i).choose_spec.choose
  have hNi_pos : ∀ i, 0 < Ni i := fun i => (hR_ex i).choose_spec.choose_spec.1
  have hRZi : ∀ i, MvPolynomial.map (Int.castRingHom ℚ) (RZi i) = C ((Ni i : ℕ) : ℚ) * Prat i :=
    fun i => (hR_ex i).choose_spec.choose_spec.2
  let Nprod : ℕ := ∏ j : Fin n, Ni j
  have hNprod_pos : 0 < Nprod := Finset.prod_pos (fun j _ => hNi_pos j)
  let D_Z : MvPolynomial (Fin 2) ℤ := C (Nprod : ℤ) * DZ
  let R_Z : Fin n → MvPolynomial (Fin 2) ℤ :=
    fun i => C ((NQ * ∏ j ∈ Finset.univ.erase i, Ni j : ℕ) : ℤ) * RZi i
  let D : L := toList D_Z
  let r : Fin n → L := fun i => toList (R_Z i)
  have haeval_int_rat : ∀ f : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.aeval v f = MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom ℚ) f) := fun f => by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom,
      Subsingleton.elim ((algebraMap ℚ M).comp (Int.castRingHom ℚ)) (algebraMap ℤ M)]
  have hD_eval : MvPolynomial.aeval v (poly D) =
      algebraMap ℚ M ((Nprod : ℚ) * (NQ : ℚ)) * MvPolynomial.aeval v Qrat := by
    rw [poly_toList, haeval_int_rat]
    simp only [D_Z, map_mul, map_C, Int.coe_castRingHom, Int.cast_natCast, hDZ, aeval_C]
    ring
  have hR_eval : ∀ i : Fin n, MvPolynomial.aeval v (poly (r i)) =
      algebraMap ℚ M ((Nprod : ℚ) * (NQ : ℚ)) * MvPolynomial.aeval v (Prat i) := by
    intro i
    rw [poly_toList, haeval_int_rat]
    simp only [R_Z, map_mul, map_C, Int.coe_castRingHom, Int.cast_natCast, hRZi i, aeval_C]
    have hsplit : (Nprod : ℚ) = (Ni i : ℚ) * ((∏ j ∈ Finset.univ.erase i, Ni j : ℕ) : ℚ) := by
      exact_mod_cast (Finset.mul_prod_erase Finset.univ Ni (Finset.mem_univ i)).symm
    rw [hsplit]
    simp only [Nat.cast_mul, map_mul]
    ring
  have hscale_ne : algebraMap ℚ M ((Nprod : ℚ) * (NQ : ℚ)) ≠ 0 := by
    have hq_ne0 : ((Nprod : ℚ) * (NQ : ℚ)) ≠ 0 := by positivity
    exact (map_ne_zero _).mpr hq_ne0
  refine ⟨D, r, ?_, ?_⟩
  · rw [hD_eval]
    exact mul_ne_zero hscale_ne hQrat_ne
  · intro i
    rw [hratio_rat i, hR_eval i, hD_eval, mul_div_mul_left _ _ hscale_ne]

private lemma model_section_products_of_model {M : Type} [Field M] [Algebra KF M] [Algebra ℚ M]
    (l : L) (h1 : one l) (v : Fin 2 → M) (hfull : full' v)
    (model : IsPlaneModel (extK l) (v 0) (v 1))
    (hg1 : letI : IsFunctionField KF M := model.isFunctionField; genus KF M = 1)
    (hn3 : 3 ≤ (poly l).totalDegree) :
    let n := (poly l).totalDegree
    ∃ (D : L) (r : Fin n → L),
      let V := {u : KF × KF | ev l u = 0 ∧ ev D u ≠ 0}
      let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val
      V.Nonempty ∧
      (∃ i : Fin n, ∀ u : V, s i u = 1) ∧
      (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧
      (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧
      ∀ k : ℕ, 1 ≤ k →
        finrank KF (Submodule.span KF (Set.range (fun j : Fin k → Fin n =>
          fun u : V => ∏ i : Fin k, s (j i) u))) = k * n := by
  classical
  have : IsFunctionField KF M := model.isFunctionField
  have hg1' : genus KF M = 1 := hg1
  obtain ⟨b, hb_coords, hb_span, hb1, hbx, hby⟩ :=
    exists_rat_basis_hyperplane hfull model hg1' hn3
  obtain ⟨D, r, hD_ne, hb_rat⟩ := clear_denominators_rat b hb_coords
  let n := (poly l).totalDegree
  have hv_vec : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  have haeval_extK : ∀ w : L, MvPolynomial.aeval ![v 0, v 1] (extK w) = MvPolynomial.aeval v (poly w) :=
    fun w => by rw [hv_vec, aeval_map_int_eq']
  let dM : M := MvPolynomial.aeval ![v 0, v 1] (extK D)
  have hdM_ne : dM ≠ 0 := by
    dsimp only [dM]
    rw [haeval_extK D]
    exact hD_ne
  have hnd_D : ¬ extK l ∣ extK D := by
    intro hdvd
    apply hdM_ne
    exact (model.aeval_eq_zero_iff_dvd (extK D)).mpr hdvd
  let V := {u : KF × KF | ev l u = 0 ∧ ev D u ≠ 0}
  have hV_nonempty : V.Nonempty := by
    obtain ⟨x0, y0, hl0, hD0⟩ := exists_K_point_avoiding h1.1 hnd_D
    exact ⟨(x0, y0), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
  let AD : Subalgebra KF M :=
    { carrier := {g : M | ∃ (P : MvPolynomial (Fin 2) KF) (m : ℕ),
        g = MvPolynomial.aeval ![v 0, v 1] P / dM ^ m}
      mul_mem' := by
        rintro _ _ ⟨P1, m1, rfl⟩ ⟨P2, m2, rfl⟩
        refine ⟨P1 * P2, m1 + m2, ?_⟩
        rw [map_mul, pow_add, div_mul_div_comm]
      one_mem' := ⟨1, 0, by simp⟩, add_mem' := by
        rintro _ _ ⟨P1, m1, rfl⟩ ⟨P2, m2, rfl⟩
        refine ⟨P1 * extK D ^ m2 + P2 * extK D ^ m1, m1 + m2, ?_⟩
        have hd1 : dM ^ m1 ≠ 0 := pow_ne_zero m1 hdM_ne
        have hd2 : dM ^ m2 ≠ 0 := pow_ne_zero m2 hdM_ne
        simp only [map_add, map_mul, map_pow]
        rw [pow_add, div_add_div _ _ hd1 hd2]
        congr 1
        dsimp only [dM]
        ring
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun c => ⟨C c, 0, by simp⟩ }
  have heval_wd : ∀ (u : V) (P1 P2 : MvPolynomial (Fin 2) KF) (m1 m2 : ℕ),
      MvPolynomial.aeval ![v 0, v 1] P1 / dM ^ m1 =
        MvPolynomial.aeval ![v 0, v 1] P2 / dM ^ m2 →
      MvPolynomial.eval ![u.val.1, u.val.2] P1 / ev D u.val ^ m1 =
        MvPolynomial.eval ![u.val.1, u.val.2] P2 / ev D u.val ^ m2 := by
    intro u P1 P2 m1 m2 heq
    have hd1 : dM ^ m1 ≠ 0 := pow_ne_zero m1 hdM_ne
    have hd2 : dM ^ m2 ≠ 0 := pow_ne_zero m2 hdM_ne
    have hcross : MvPolynomial.aeval ![v 0, v 1] (P1 * extK D ^ m2 - P2 * extK D ^ m1) = 0 := by
      simp only [map_sub, map_mul, map_pow]
      have h1' := (div_eq_div_iff hd1 hd2).mp heq
      dsimp only [dM] at h1'
      linear_combination h1'
    have hdvd := (model.aeval_eq_zero_iff_dvd _).mp hcross
    obtain ⟨Q, hQ⟩ := hdvd
    have hev0 := congrArg (MvPolynomial.eval ![u.val.1, u.val.2]) hQ
    simp only [map_sub, map_mul, map_pow] at hev0
    have hl_u : MvPolynomial.eval ![u.val.1, u.val.2] (extK l) = 0 :=
      (ev_eq_eval_extK l u.val).symm.trans u.property.1
    have hD_u : MvPolynomial.eval ![u.val.1, u.val.2] (extK D) = ev D u.val :=
      (ev_eq_eval_extK D u.val).symm
    rw [hl_u, zero_mul, hD_u] at hev0
    have hu1 : ev D u.val ^ m1 ≠ 0 := pow_ne_zero m1 u.property.2
    have hu2 : ev D u.val ^ m2 ≠ 0 := pow_ne_zero m2 u.property.2
    exact (div_eq_div_iff hu1 hu2).mpr (sub_eq_zero.mp hev0)
  let evalPt (u : V) (g : AD) : KF :=
    MvPolynomial.eval ![u.val.1, u.val.2] g.property.choose /
      ev D u.val ^ g.property.choose_spec.choose
  have hevalPt_eq : ∀ (u : V) (g : AD) (P : MvPolynomial (Fin 2) KF) (m : ℕ),
      (g : M) = MvPolynomial.aeval ![v 0, v 1] P / dM ^ m →
      evalPt u g = MvPolynomial.eval ![u.val.1, u.val.2] P / ev D u.val ^ m := by
    intro u g P m hgm
    exact heval_wd u _ P _ m (g.property.choose_spec.choose_spec.symm.trans hgm)
  let Φ : AD →ₐ[KF] (V → KF) :=
    { toFun := fun g u => evalPt u g
      map_one' := by
        funext u
        rw [hevalPt_eq u 1 1 0 (by simp)]
        simp
      map_mul' := fun g1 g2 => by
        funext u
        obtain ⟨P1, m1, h1'⟩ := g1.property
        obtain ⟨P2, m2, h2'⟩ := g2.property
        have h12 : ((g1 * g2 : AD) : M) = MvPolynomial.aeval ![v 0, v 1] (P1 * P2) / dM ^ (m1 + m2) := by
          change (g1 : M) * (g2 : M) = _
          rw [h1', h2', map_mul, pow_add, div_mul_div_comm]
        simp only [Pi.mul_apply]
        rw [hevalPt_eq u (g1 * g2) (P1 * P2) (m1 + m2) h12,
          hevalPt_eq u g1 P1 m1 h1', hevalPt_eq u g2 P2 m2 h2']
        simp [map_mul, pow_add, div_mul_div_comm]
      map_zero' := by
        funext u
        rw [hevalPt_eq u 0 0 0 (by simp)]
        simp
      map_add' := fun g1 g2 => by
        funext u
        obtain ⟨P1, m1, h1'⟩ := g1.property
        obtain ⟨P2, m2, h2'⟩ := g2.property
        have h12 : ((g1 + g2 : AD) : M) =
            MvPolynomial.aeval ![v 0, v 1] (P1 * extK D ^ m2 + P2 * extK D ^ m1) / dM ^ (m1 + m2) := by
          change (g1 : M) + (g2 : M) = _
          rw [h1', h2']
          have hd1 : dM ^ m1 ≠ 0 := pow_ne_zero m1 hdM_ne
          have hd2 : dM ^ m2 ≠ 0 := pow_ne_zero m2 hdM_ne
          simp only [map_add, map_mul, map_pow]
          rw [pow_add, div_add_div _ _ hd1 hd2]
          congr 1; dsimp only [dM]; ring
        simp only [Pi.add_apply]
        rw [hevalPt_eq u (g1 + g2) _ (m1 + m2) h12,
          hevalPt_eq u g1 P1 m1 h1', hevalPt_eq u g2 P2 m2 h2']
        have hu1 : ev D u.val ^ m1 ≠ 0 := pow_ne_zero m1 u.property.2
        have hu2 : ev D u.val ^ m2 ≠ 0 := pow_ne_zero m2 u.property.2
        simp only [map_add, map_mul, map_pow, ← ev_eq_eval_extK D u.val]
        rw [pow_add, div_add_div _ _ hu1 hu2]
        congr 1; ring
      commutes' := fun c => by
        funext u
        rw [hevalPt_eq u (algebraMap KF AD c) (C c) 0 (by simp)]
        simp }
  have hΦ_inj : Function.Injective Φ := by
    intro g1 g2 hEq
    suffices h0 : g1 - g2 = 0 from sub_eq_zero.mp h0
    obtain ⟨P, m, hPm⟩ := (g1 - g2).property
    have hvan : ∀ a b : KF, MvPolynomial.eval ![a, b] (extK l) = 0 →
        MvPolynomial.eval ![a, b] (extK D) ≠ 0 → MvPolynomial.eval ![a, b] P = 0 := by
      intro a b hla hDa
      let u : V := ⟨(a, b), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
      have hΦ0 : Φ (g1 - g2) u = 0 := by
        rw [map_sub, hEq, sub_self]
        rfl
      change evalPt u (g1 - g2) = 0 at hΦ0
      rw [hevalPt_eq u (g1 - g2) P m hPm] at hΦ0
      exact (div_eq_zero_iff.mp hΦ0).resolve_right (pow_ne_zero m u.property.2)
    have hdvd : extK l ∣ P := dvd_of_vanish_on_open h1.1 hnd_D hvan
    apply Subtype.ext
    change ((g1 - g2 : AD) : M) = 0
    rw [hPm, (model.aeval_eq_zero_iff_dvd P).mpr hdvd, zero_div]
  have hb_AD : ∀ i : Fin n, b i ∈ AD := fun i =>
    ⟨extK (r i), 1, by dsimp only [dM]; rw [hb_rat i, haeval_extK (r i), haeval_extK D, pow_one]⟩
  let bAD : Fin n → AD := fun i => ⟨b i, hb_AD i⟩
  let s : Fin n → V → KF := fun i u => ev (r i) u.val / ev D u.val
  have hΦ_b : ∀ i : Fin n, Φ (bAD i) = s i := fun i => by
    funext u
    change evalPt u (bAD i) = ev (r i) u.val / ev D u.val
    rw [hevalPt_eq u (bAD i) (extK (r i)) 1 (by
      change b i = _; dsimp only [dM]; rw [hb_rat i, haeval_extK, haeval_extK, pow_one])]
    rw [ev_eq_eval_extK (r i) u.val, pow_one]
  refine ⟨D, r, hV_nonempty, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hb1
    refine ⟨i, fun u => ?_⟩
    change s i u = 1
    have hAD1 : bAD i = 1 := Subtype.ext hi
    have h1' := congrFun (hΦ_b i).symm u
    rw [h1', hAD1, map_one]
    rfl
  · obtain ⟨i, hi⟩ := hbx
    refine ⟨i, fun u => ?_⟩
    change s i u = u.val.1
    have hv0_AD : v 0 ∈ AD := ⟨X 0, 0, by simp⟩
    have hADx : bAD i = ⟨v 0, hv0_AD⟩ := Subtype.ext hi
    have h1' := congrFun (hΦ_b i).symm u
    rw [h1', hADx]
    change evalPt u ⟨v 0, hv0_AD⟩ = u.val.1
    rw [hevalPt_eq u ⟨v 0, hv0_AD⟩ (X 0) 0 (by simp)]
    simp
  · obtain ⟨i, hi⟩ := hby
    refine ⟨i, fun u => ?_⟩
    change s i u = u.val.2
    have hv1_AD : v 1 ∈ AD := ⟨X 1, 0, by simp⟩
    have hADy : bAD i = ⟨v 1, hv1_AD⟩ := Subtype.ext hi
    have h1' := congrFun (hΦ_b i).symm u
    rw [h1', hADy]
    change evalPt u ⟨v 1, hv1_AD⟩ = u.val.2
    rw [hevalPt_eq u ⟨v 1, hv1_AD⟩ (X 1) 0 (by simp)]
    simp
  · intro k hk
    let W_AD : Submodule KF AD :=
      Submodule.span KF (Set.range (fun j : Fin k → Fin n => ∏ i : Fin k, bAD (j i)))
    have hmapΦ : Submodule.span KF (Set.range (fun j : Fin k → Fin n =>
        fun u : V => ∏ i : Fin k, s (j i) u)) = W_AD.map Φ.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1
      ext f
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨j, ?_⟩
        funext u
        change (Φ (∏ i : Fin k, bAD (j i))) u = ∏ i : Fin k, s (j i) u
        rw [map_prod, Finset.prod_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact congrFun (hΦ_b (j i)) u
      · rintro ⟨j, rfl⟩
        refine ⟨j, ?_⟩
        funext u
        change ∏ i : Fin k, s (j i) u = (Φ (∏ i : Fin k, bAD (j i))) u
        rw [map_prod, Finset.prod_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact (congrFun (hΦ_b (j i)) u).symm
    have hmapVal : Submodule.span KF (Set.range (fun j : Fin k → Fin n => ∏ i : Fin k, b (j i))) =
        W_AD.map AD.val.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1
      ext x
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨j, ?_⟩
        change (AD.val (∏ i : Fin k, bAD (j i))) = _
        rw [map_prod]
        rfl
      · rintro ⟨j, rfl⟩
        refine ⟨j, ?_⟩
        change _ = (AD.val (∏ i : Fin k, bAD (j i)))
        rw [map_prod]
        rfl
    have hfin1 : finrank KF (W_AD.map Φ.toLinearMap) = finrank KF W_AD :=
      (Submodule.equivMapOfInjective Φ.toLinearMap hΦ_inj W_AD).finrank_eq.symm
    have hfin2 : finrank KF (W_AD.map AD.val.toLinearMap) = finrank KF W_AD :=
      (Submodule.equivMapOfInjective AD.val.toLinearMap Subtype.val_injective W_AD).finrank_eq.symm
    rw [hmapΦ, hfin1, ← hfin2, ← hmapVal]
    exact finrank_span_products hg1' (deg_hyperplaneDivisor model) hn3 b hb_span k hk

theorem model_section_products_main (l : L) (h1 : one l) :
    let n := (poly l).totalDegree
    ∃ (D : L) (r : Fin n → L),
      let V := {u : KF × KF | ev l u = 0 ∧ ev D u ≠ 0}
      let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val
      V.Nonempty ∧
      (∃ i : Fin n, ∀ u : V, s i u = 1) ∧
      (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧
      (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧
      ∀ k : ℕ, 1 ≤ k →
        finrank KF (Submodule.span KF (Set.range (fun j : Fin k → Fin n =>
          fun u : V => ∏ i : Fin k, s (j i) u))) = k * n := by
  obtain ⟨a₀, b₀, _, v, _, hfull, model, hg1, hn3⟩ := planeModel_of_one h1
  let _ : Algebra ℚ (shortCurve a₀ b₀).toAffine.FunctionField :=
    ((algebraMap KF (shortCurve a₀ b₀).toAffine.FunctionField).comp (algebraMap ℚ KF)).toAlgebra
  exact model_section_products_of_model l h1 v hfull model hg1 hn3

end Conjectures.CenterManuscripts.ModelUnmarkedFamily.Sections
