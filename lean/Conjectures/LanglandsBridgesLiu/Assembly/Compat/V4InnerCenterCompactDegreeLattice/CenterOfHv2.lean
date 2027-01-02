-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv2.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 61d6ceb3cc0644918ee33c3069df3da661a3e40166d23a5ca09e4f1168ca2b86.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section PivotAndSplitting

/-- Any `s × N` matrix over a field with linearly independent rows has an invertible `s × s`
column submatrix. -/
lemma exists_pivot_cols {F : Type*} [Field F] {s N : ℕ}
    (J : Matrix (Fin s) (Fin N) F)
    (hli : LinearIndependent F (fun i : Fin s => fun j : Fin N => J i j)) :
    ∃ (r : ℕ) (e : (Fin r ⊕ Fin s) ≃ Fin N),
      IsUnit (Matrix.of fun i j : Fin s => J i (e (Sum.inr j))).det := by
  classical
  let cols : Set (Fin s → F) := Set.range fun j : Fin N => fun i : Fin s => J i j
  have hspan : Submodule.span F cols = ⊤ := by
    apply eq_top_iff.mpr
    by_contra hne
    let W := Submodule.span F cols
    let bW := Module.Basis.ofVectorSpace F (W →ₗ[F] F)
    obtain ⟨v0, _, hv0⟩ := SetLike.exists_of_lt
      (lt_of_le_of_ne (le_top : W ≤ ⊤) (fun h => hne h.ge))
    let q := W.mkQ
    let bQ := Module.Basis.ofVectorSpace F ((Fin s → F) ⧸ W)
    have hex : ∃ idx, bQ.repr (q v0) idx ≠ 0 := by
      by_contra! hall
      have h0 : q v0 = 0 := by
        rw [← bQ.linearCombination_repr (q v0), show bQ.repr (q v0) = 0 from Finsupp.ext hall, map_zero]
      exact hv0 ((Submodule.Quotient.mk_eq_zero W).mp h0)
    obtain ⟨idx, hidx⟩ := hex
    let φ : (Fin s → F) →ₗ[F] F := (bQ.coord idx).comp q
    let c : Fin s → F := fun i => φ (Pi.single i 1)
    have hφ_eq : ∀ v : Fin s → F, φ v = ∑ i : Fin s, c i * v i := fun v => by
      have hv : v = ∑ i : Fin s, (v i) • Pi.single i (1 : F) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hrel : ∑ i : Fin s, c i • (fun j : Fin N => J i j) = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hφ_eq]
      change (bQ.coord idx) (q (fun i => J i j)) = 0
      rw [show q (fun i => J i j) = 0 from
        (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨j, rfl⟩), map_zero]
    have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp hli c hrel
    apply hidx
    change φ v0 = 0
    rw [hφ_eq]; simp [hc0]
  obtain ⟨B, hB_sub, hspanB, hliB⟩ := exists_linearIndependent F cols
  have hB_span : Submodule.span F B = ⊤ := hspanB.symm ▸ hspan
  let bB : Module.Basis B F (Fin s → F) := Module.Basis.mk hliB (by
    rw [show Set.range (Subtype.val : B → Fin s → F) = B from Subtype.range_coe, hB_span])
  haveI : Finite B := Set.finite_coe_iff.mpr ((Set.finite_range _).subset hB_sub)
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = s := by
    have := Module.finrank_eq_card_basis bB
    rw [Module.finrank_pi] at this
    simpa using this.symm
  let eB : Fin s ≃ B := Fintype.equivFinOfCardEq hcard |>.symm
  have hcol_of : ∀ a : Fin s, ∃ j : Fin N, (fun i => J i j) = (eB a).val :=
    fun a => hB_sub (eB a).property
  choose piv hpiv using hcol_of
  have hpiv_inj : Function.Injective piv := fun a1 a2 he => by
    have h1 : (eB a1).val = (eB a2).val := by rw [← hpiv a1, ← hpiv a2, he]
    exact eB.injective (Subtype.ext h1)
  let S_piv : Finset (Fin N) := Finset.univ.image piv
  let S_comp : Finset (Fin N) := S_pivᶜ
  have hcomp_card : S_comp.card = N - s := by
    have h1 : S_piv.card = s := by
      rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_fin]
    have h2 : S_comp.card = Fintype.card (Fin N) - S_piv.card := Finset.card_compl S_piv
    rw [Fintype.card_fin, h1] at h2; exact h2
  let eComp : Fin (N - s) ≃ S_comp :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hcomp_card)).symm
  let e : (Fin (N - s) ⊕ Fin s) ≃ Fin N :=
    { toFun := Sum.elim (fun i => (eComp i).val) piv
      invFun := fun j =>
        if h : j ∈ S_piv then Sum.inr (Classical.choose (Finset.mem_image.mp h))
        else Sum.inl (eComp.symm ⟨j, Finset.mem_compl.mpr h⟩)
      left_inv := fun x => by
        cases x with
        | inl i =>
          have hnm : (eComp i).val ∉ S_piv := Finset.mem_compl.mp (eComp i).property
          simp [hnm]
        | inr a =>
          have hm : piv a ∈ S_piv := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
          change (if h : piv a ∈ S_piv then Sum.inr (Classical.choose (Finset.mem_image.mp h))
            else Sum.inl (eComp.symm ⟨piv a, Finset.mem_compl.mpr h⟩)) = Sum.inr a
          rw [dif_pos hm]
          exact congrArg (Sum.inr : Fin s → Fin (N - s) ⊕ Fin s)
            (hpiv_inj (Classical.choose_spec (Finset.mem_image.mp hm)).2)
      right_inv := fun j => by
        by_cases h : j ∈ S_piv
        · simp only [dif_pos h, Sum.elim_inr]
          exact (Classical.choose_spec (Finset.mem_image.mp h)).2
        · simp [h] }
  refine ⟨N - s, e, ?_⟩
  let M : Matrix (Fin s) (Fin s) F := Matrix.of fun i j => J i (piv j)
  change IsUnit M.det
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hcol_li : LinearIndependent F (fun j : Fin s => fun i : Fin s => M i j) := by
    have : (fun j : Fin s => fun i : Fin s => M i j) = (fun j : Fin s => (eB j).val) :=
      funext fun j => hpiv j
    rw [this]
    exact hliB.comp (fun j => eB j) eB.injective
  let fM : (Fin s → F) →ₗ[F] (Fin s → F) := Matrix.mulVecLin M
  have hker : LinearMap.ker fM = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hsum : ∑ j : Fin s, (v j) • (fun i : Fin s => M i j) = 0 := by
      funext i
      have := congrFun hv i
      simpa [fM, Matrix.mulVec, dotProduct, mul_comm] using this
    exact funext fun j => Fintype.linearIndependent_iff.mp hcol_li v hsum j
  have hsurj : Function.Surjective fM :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  let eqv := LinearEquiv.ofBijective fM ⟨LinearMap.ker_eq_bot.mp hker, hsurj⟩
  let Minv : Matrix (Fin s) (Fin s) F := LinearMap.toMatrix' eqv.symm.toLinearMap
  have hMinv : Matrix.toLin' Minv = eqv.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  have hmul1 : M * Minv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, hMinv]
    exact LinearMap.ext fun v => eqv.apply_symm_apply v
  have hmul2 : Minv * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, hMinv]
    exact LinearMap.ext fun v => eqv.symm_apply_apply v
  exact ⟨⟨M, Minv, hmul1, hmul2⟩, rfl⟩

private lemma mem_L_of_fixingSubgroup (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [CharP F p]
    {L : IntermediateField F (AlgebraicClosure F)}
    [FiniteDimensional F L] [IsGalois F L]
    (hL_leS : L ≤ separableClosure F (AlgebraicClosure F))
    {x : AlgebraicClosure F} (hx : IsSeparable F x)
    (hfix : ∀ h ∈ L.fixingSubgroup, h x = x) : x ∈ L := by
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let Lx : IntermediateField F B := IntermediateField.adjoin F {x}
  haveI : FiniteDimensional F Lx :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]; exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let LxN : IntermediateField F B := IntermediateField.normalClosure F Lx B
  haveI : FiniteDimensional F LxN := inferInstance
  haveI : Normal F LxN := inferInstance
  have hLx_sep : Algebra.IsSeparable F Lx := by
    have hLx_le : Lx ≤ separableClosure F B :=
      IntermediateField.adjoin_le_iff.mpr fun y hy => by
        rw [Set.mem_singleton_iff.mp hy]; exact mem_separableClosure_iff.mpr hx
    exact ⟨fun y => by
      have := mem_separableClosure_iff.mp (hLx_le y.property)
      change (minpoly F y).Separable
      rwa [← minpoly.algHom_eq Lx.val Lx.val.injective y]⟩
  have hLxN_leS : LxN ≤ separableClosure F B := by
    dsimp only [LxN, IntermediateField.normalClosure]
    refine iSup_le fun f => ?_
    rintro _ ⟨y, rfl⟩
    have hy_sep : IsSeparable F y.val := by
      have := Algebra.IsSeparable.isSeparable F y
      change (minpoly F y).Separable at this
      rwa [← minpoly.algHom_eq Lx.val Lx.val.injective y] at this
    have hmp : minpoly F (f y) = minpoly F y.val :=
      (minpoly.algHom_eq f f.injective y).trans (minpoly.algHom_eq Lx.val Lx.val.injective y).symm
    exact mem_separableClosure_iff.mpr (by change (minpoly F (f y)).Separable; rwa [hmp])
  let L' : IntermediateField F B := L ⊔ LxN
  haveI : FiniteDimensional F L' := inferInstance
  haveI : Normal F L' := inferInstance
  have hL'_leS : L' ≤ separableClosure F B := sup_le hL_leS hLxN_leS
  haveI : Algebra.IsSeparable F L' := ⟨fun y => by
    have := mem_separableClosure_iff.mp (hL'_leS y.property)
    change (minpoly F y).Separable
    rwa [← minpoly.algHom_eq L'.val L'.val.injective y]⟩
  haveI : IsGalois F L' := IsGalois.mk
  let L_in_L' : IntermediateField F L' :=
    { carrier := {y | y.val ∈ L}
      mul_mem' := fun ha hb => L.mul_mem ha hb
      one_mem' := L.one_mem, add_mem' := fun ha hb => L.add_mem ha hb
      zero_mem' := L.zero_mem
      inv_mem' := fun _ ha => L.inv_mem ha
      algebraMap_mem' := fun c => L.algebraMap_mem c }
  have hx_L' : x ∈ L' := (le_sup_right : LxN ≤ L')
    ((IntermediateField.le_normalClosure Lx) (IntermediateField.subset_adjoin F {x} (Set.mem_singleton x)))
  have hmem_fix : (⟨x, hx_L'⟩ : L') ∈ IntermediateField.fixedField L_in_L'.fixingSubgroup := by
    intro ⟨h, hh⟩
    let h' : Γ := AlgEquiv.liftNormal h B
    have hL_m : h' ∈ L.fixingSubgroup := fun ⟨y, hy⟩ => by
      have hyL' : y ∈ L' := (le_sup_left : L ≤ L') hy
      have h1 : h ⟨y, hyL'⟩ = ⟨y, hyL'⟩ := hh ⟨⟨y, hyL'⟩, hy⟩
      have h2 : h' y = (h ⟨y, hyL'⟩).val := AlgEquiv.liftNormal_commutes h B ⟨y, hyL'⟩
      exact h2.trans (congrArg Subtype.val h1)
    have h3 := hfix h' hL_m
    have h4 : h' x = (h ⟨x, hx_L'⟩).val := AlgEquiv.liftNormal_commutes h B ⟨x, hx_L'⟩
    exact Subtype.ext (h4.symm.trans h3)
  rw [IsGalois.fixedField_fixingSubgroup L_in_L'] at hmem_fix
  exact hmem_fix

private lemma normal_finite_image (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [CharP F p] [CharP (AlgebraicClosure F) p]
    {K₁ : Type} [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁]
    (ιK1 : letI : Algebra (ZMod p) (AlgebraicClosure F) := ZMod.algebra (AlgebraicClosure F) p
      K₁ →ₐ[ZMod p] AlgebraicClosure F) :
    let B := AlgebraicClosure F
    let K1B : IntermediateField F B := IntermediateField.adjoin F (Set.range ιK1)
    FiniteDimensional F K1B ∧ Normal F K1B ∧ K1B ≤ separableClosure F B := by
  classical
  let B := AlgebraicClosure F
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let K1B : IntermediateField F B := IntermediateField.adjoin F (Set.range ιK1)
  haveI : FiniteDimensional F K1B :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  let q : ℕ := Fintype.card K₁
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hf_ne : (Polynomial.X ^ q - Polynomial.X : Polynomial F) ≠ 0 := fun h0 => by
    have := congrArg (fun r => r.coeff q) h0
    simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_of_ne_one (show q ≠ 1 by omega)] at this
  have hgen_sep : ∀ a : K₁, Polynomial.aeval (ιK1 a) (Polynomial.X ^ q - Polynomial.X : Polynomial F) = 0 := by
    intro a
    have ha : a ^ q = a := FiniteField.pow_card a
    have h := congrArg ιK1 ha; rw [map_pow] at h
    rw [map_sub, map_pow, Polynomial.aeval_X, h, sub_self]
  have hK1B_norm : Normal F K1B := by
    refine normal_iff.mpr fun x => ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, ?_⟩
    have hK1B_split : ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).Splits := by
      rw [Polynomial.splits_iff_card_roots]
      have hfK_ne : (Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (algebraMap F K1B).injective).mpr hf_ne
      let rset : Finset K1B := Finset.univ.image fun a : K₁ =>
        (⟨ιK1 a, IntermediateField.subset_adjoin F _ ⟨a, rfl⟩⟩ : K1B)
      have hsub : rset.val ≤
          ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).roots := by
        refine (Multiset.le_iff_subset (Finset.nodup rset)).mpr ?_
        intro y hy; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        rw [Polynomial.mem_roots hfK_ne, Polynomial.IsRoot.def, Polynomial.eval_map,
          Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
        apply Subtype.ext
        simpa [map_sub, map_pow, Polynomial.aeval_X] using hgen_sep a
      have hcard1 : rset.card = q := by
        rw [Finset.card_image_of_injective _ fun a1 a2 h =>
          ιK1.injective (congrArg Subtype.val h), Finset.card_univ]
      have hdeg : ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).natDegree = q := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K1B).injective,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simp; exact hq_gt
      have hle1 : ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).roots.card ≤ q :=
        (Polynomial.card_roots' _).trans hdeg.le
      have hle2 : q ≤ ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F K1B)).roots.card := by
        calc q = rset.card := hcard1.symm
          _ = rset.val.card := rfl
          _ ≤ _ := Multiset.card_le_card hsub
      rw [hdeg]; exact le_antisymm hle1 hle2
    have hsf : Polynomial.IsSplittingField F K1B (Polynomial.X ^ q - Polynomial.X) := by
      refine ⟨hK1B_split, ?_⟩
      let Ssub : Subalgebra F K1B := Algebra.adjoin F ((Polynomial.X ^ q - Polynomial.X : Polynomial F).rootSet K1B)
      have hgen_mem : ∀ a : K₁,
          (⟨ιK1 a, IntermediateField.subset_adjoin F _ ⟨a, rfl⟩⟩ : K1B) ∈ Ssub := fun a => by
        refine Algebra.subset_adjoin ?_; rw [Polynomial.mem_rootSet]
        refine ⟨hf_ne, Subtype.ext ?_⟩
        simpa [Polynomial.aeval_def, map_sub, map_pow, Polynomial.eval₂_sub,
          Polynomial.eval₂_X_pow, Polynomial.eval₂_X] using hgen_sep a
      have hS_inv : ∀ y : K1B, y ∈ Ssub → y⁻¹ ∈ Ssub := fun y hy => by
        by_cases hy0 : y = 0
        · simp [hy0, Ssub.zero_mem]
        · have hint : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
          let mp := minpoly F y
          have hmp0 : mp.coeff 0 ≠ 0 := by
            intro h0; have := minpoly.irreducible hint
            obtain ⟨q0, hq0_eq⟩ := Polynomial.X_dvd_iff.mpr h0
            rcases this.isUnit_or_isUnit hq0_eq with hu | hu
            · exact Polynomial.not_isUnit_X hu
            · have hq0_ne : q0 ≠ 0 := fun hc => by
                rw [hc, mul_zero] at hq0_eq; exact minpoly.ne_zero hint hq0_eq
              have hd : mp.natDegree = 1 := by
                rw [hq0_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hq0_ne,
                  Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hu, add_zero]
              have hy_eq : Polynomial.aeval y mp = 0 := minpoly.aeval F y
              have hlin : mp = Polynomial.X * Polynomial.C (mp.coeff 1) := by
                ext k; rcases k with _ | _ | k
                · simp [h0]
                · simp
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
              rw [hlin, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hy_eq
              have hc1 : mp.coeff 1 ≠ 0 := fun h1 =>
                minpoly.ne_zero hint (by change mp = 0; rw [hlin, h1, map_zero, mul_zero])
              exact hy0 ((mul_eq_zero.mp hy_eq).resolve_right ((map_ne_zero _).mpr hc1))
          have hy_sum : ∑ k ∈ Finset.range (mp.natDegree + 1), algebraMap F K1B (mp.coeff k) * y ^ k = 0 := by
            have := minpoly.aeval F y; rw [Polynomial.aeval_eq_sum_range] at this
            simpa [Algebra.smul_def] using this
          have hsplit : algebraMap F K1B (mp.coeff 0) +
              y * ∑ k ∈ Finset.range mp.natDegree, algebraMap F K1B (mp.coeff (k + 1)) * y ^ k = 0 := by
            rw [Finset.sum_range_succ'] at hy_sum
            simp only [pow_zero, mul_one, pow_succ', Finset.mul_sum] at hy_sum ⊢
            rw [add_comm]; convert hy_sum using 2
            exact Finset.sum_congr rfl fun k _ => by ring
          have hmul : y * (algebraMap F K1B (-(mp.coeff 0)⁻¹) *
              ∑ k ∈ Finset.range mp.natDegree, algebraMap F K1B (mp.coeff (k + 1)) * y ^ k) = 1 := by
            have hc_ne : algebraMap F K1B (mp.coeff 0) ≠ 0 := (map_ne_zero _).mpr hmp0
            have h2 := eq_neg_of_add_eq_zero_right hsplit
            calc y * (algebraMap F K1B (-(mp.coeff 0)⁻¹) *
                  ∑ k ∈ Finset.range mp.natDegree, algebraMap F K1B (mp.coeff (k + 1)) * y ^ k)
                = algebraMap F K1B (-(mp.coeff 0)⁻¹) *
                  (y * ∑ k ∈ Finset.range mp.natDegree, algebraMap F K1B (mp.coeff (k + 1)) * y ^ k) := by ring
              _ = algebraMap F K1B (-(mp.coeff 0)⁻¹) * (-algebraMap F K1B (mp.coeff 0)) := by rw [h2]
              _ = (algebraMap F K1B (mp.coeff 0))⁻¹ * algebraMap F K1B (mp.coeff 0) := by
                  rw [map_neg, map_inv₀, neg_mul_neg]
              _ = 1 := inv_mul_cancel₀ hc_ne
          rw [(eq_inv_of_mul_eq_one_right hmul).symm]
          exact Ssub.mul_mem (Ssub.algebraMap_mem _)
            (Ssub.sum_mem fun k _ => Ssub.mul_mem (Ssub.algebraMap_mem _) (Ssub.pow_mem hy k))
      let Sif : IntermediateField F B :=
        { carrier := {x | ∃ hx : x ∈ K1B, (⟨x, hx⟩ : K1B) ∈ Ssub}
          mul_mem' := fun ⟨hx, hxS⟩ ⟨hy, hyS⟩ => ⟨K1B.mul_mem hx hy, Ssub.mul_mem hxS hyS⟩
          one_mem' := ⟨K1B.one_mem, Ssub.one_mem⟩, add_mem' := fun ⟨hx, hxS⟩ ⟨hy, hyS⟩ => ⟨K1B.add_mem hx hy, Ssub.add_mem hxS hyS⟩
          zero_mem' := ⟨K1B.zero_mem, Ssub.zero_mem⟩
          inv_mem' := fun _ ⟨hx, hxS⟩ => ⟨K1B.inv_mem hx, hS_inv ⟨_, hx⟩ hxS⟩
          algebraMap_mem' := fun c => ⟨K1B.algebraMap_mem c, Ssub.algebraMap_mem c⟩ }
      have hle : K1B ≤ Sif := IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ => by
        subst ha; exact ⟨IntermediateField.subset_adjoin F _ ⟨a, rfl⟩, hgen_mem a⟩
      exact eq_top_iff.mpr fun y _ => (hle y.property).2
    exact (Normal.of_isSplittingField (Polynomial.X ^ q - Polynomial.X)).splits x
  have hK1B_le : K1B ≤ separableClosure F B := by
    have hsep_poly : (Polynomial.X ^ q - Polynomial.X : Polynomial F).Separable := by
      have hq_char : (q : F) = 0 := by
        have h1 : (q : ℕ) = p ^ Module.finrank (ZMod p) K₁ := by
          simpa [q] using Module.card_eq_pow_finrank (K := ZMod p) (V := K₁)
        rw [h1, Nat.cast_pow, CharP.cast_eq_zero F p]
        exact zero_pow (Module.finrank_pos (R := ZMod p) (M := K₁)).ne'
      have hderiv : Polynomial.derivative (Polynomial.X ^ q - Polynomial.X : Polynomial F) = -1 := by
        simp [Polynomial.derivative_X_pow, hq_char]
      exact ⟨0, -1, by rw [hderiv]; ring⟩
    exact IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ =>
      ha ▸ mem_separableClosure_iff.mpr (hsep_poly.of_dvd (minpoly.dvd F (ιK1 a) (hgen_sep a)))
  exact ⟨inferInstance, hK1B_norm, hK1B_le⟩

private lemma basis_change_mul {L V : Type*} [Field L] [AddCommGroup V] [Module L V] {m : ℕ}
    (b₁ b₂ : Module.Basis (Fin m) L V) :
    (Matrix.of fun k l => b₁.repr (b₂ k) l) * (Matrix.of fun k l => b₂.repr (b₁ k) l) = 1 := by
  ext i j
  have h1 : b₂ i = ∑ k : Fin m, b₁.repr (b₂ i) k • b₁ k := (b₁.sum_repr (b₂ i)).symm
  have h2 := congrArg (b₂.coord j) h1
  rw [map_sum] at h2
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self] at h2
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simpa [Finsupp.single_apply] using h2.symm
  · simpa [hij, Finsupp.single_apply] using h2.symm

private lemma mat_mul_smul_mul {R : Type*} [CommRing R] {n : ℕ}
    (A M C : Matrix (Fin n) (Fin n) R) (c : R) :
    A * (c • M) * C = c • (A * M * C) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma exists_splitting_galois_field (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hd_loc : IsLocallyConstant d)
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u w => h (x.val (σ h⁻¹ u) (σ h⁻¹ w))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (K₁ : Type) [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁] :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    letI : Algebra (ZMod p) B := ZMod.algebra B p
    ∃ (L : IntermediateField F B) (ιK1 : K₁ →ₐ[ZMod p] B),
      FiniteDimensional F L ∧ IsGalois F L ∧
      L ≤ separableClosure F B ∧
      (∀ c : K₁, ιK1 c ∈ L) ∧
      (∀ x ∈ G, (d 1).val.val * x.val * (d 1).val.inv = x.val) ∧
      (∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1) ∧
      (∀ g : Γ, ∀ z : B, z ∈ L → g z ∈ L) ∧
      (∀ x : B, IsSeparable F x → (∀ h ∈ L.fixingSubgroup, h x = x) → x ∈ L) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  letI : Algebra (ZMod p) F := (algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p))) |> RingHom.toAlgebra
  let tw : Γ → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun g x =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  have hd1_cent : ∀ x ∈ G, (d 1).val.val * x.val * (d 1).val.inv = x.val := fun x hx => by
    have hc := hcoc 1 1 x hx
    simp only [mul_one, inv_one, map_one, Equiv.Perm.coe_one, id_eq, AlgEquiv.one_apply] at hc
    have hof1 : (Matrix.of fun a b => x.val a b) = x.val := rfl
    have hof2 : (Matrix.of fun a b => ((d 1).val.val * x.val * (d 1).val.inv) a b) =
        (d 1).val.val * x.val * (d 1).val.inv := rfl
    rw [hof1, hof2] at hc
    have hconj : ∀ A : Matrix (Fin n) (Fin n) B,
        (d 1).val.inv * ((d 1).val.val * A * (d 1).val.inv) * (d 1).val.val = A := fun A => by
      calc (d 1).val.inv * ((d 1).val.val * A * (d 1).val.inv) * (d 1).val.val
          = ((d 1).val.inv * (d 1).val.val) * A * ((d 1).val.inv * (d 1).val.val) := by
              simp only [Matrix.mul_assoc]
        _ = A := by rw [(d 1).val.inv_val, Matrix.one_mul, Matrix.mul_one]
    calc (d 1).val.val * x.val * (d 1).val.inv
        = (d 1).val.inv * ((d 1).val.val * ((d 1).val.val * x.val * (d 1).val.inv) *
            (d 1).val.inv) * (d 1).val.val := (hconj _).symm
      _ = (d 1).val.inv * ((d 1).val.val * x.val * (d 1).val.inv) * (d 1).val.val := by rw [← hc]
      _ = x.val := hconj x.val
  have hU_open : IsOpen ((σ.ker : Set Γ) ∩ d ⁻¹' {d 1}) :=
    hσ_open.inter (hd_loc.isOpen_fiber (d 1))
  have hU_mem : ((σ.ker : Set Γ) ∩ d ⁻¹' {d 1}) ∈ nhds (1 : Γ) :=
    hU_open.mem_nhds ⟨σ.ker.one_mem, rfl⟩
  obtain ⟨L1, hL1_fin, hL1_norm, hL1_sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F B _).mp hU_mem
  haveI : FiniteDimensional F L1 := hL1_fin
  haveI : Normal F L1 := hL1_norm
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let ιK1 : K₁ →ₐ[ZMod p] B := IsAlgClosed.lift
  let K1B : IntermediateField F B := IntermediateField.adjoin F (Set.range ιK1)
  obtain ⟨hK1B_fin, hK1B_norm, hK1B_le⟩ := normal_finite_image p (F := F) ιK1
  haveI : FiniteDimensional F K1B := hK1B_fin
  haveI : Normal F K1B := hK1B_norm
  -- Replace L1 by L1s := L1 ⊓ separableClosure F B (same fixingSubgroup, now Galois!).
  let L1s : IntermediateField F B := L1 ⊓ separableClosure F B
  haveI : FiniteDimensional F L1s :=
    Module.Finite.of_injective (IntermediateField.inclusion inf_le_left).toLinearMap
      (fun x y h => (IntermediateField.inclusion inf_le_left).injective h)
  haveI : Normal F L1s := by
    refine normal_iff.mpr fun x => ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, ?_⟩
    have hmp : minpoly F x = minpoly F x.val :=
      (minpoly.algHom_eq L1s.val L1s.val.injective x).symm
    rw [hmp]
    have hsp1 : ((minpoly F x.val).map (algebraMap F L1)).Splits := by
      have h := (normal_iff.mp hL1_norm ⟨x.val, x.property.1⟩).2
      rwa [show minpoly F (⟨x.val, x.property.1⟩ : L1) = minpoly F x.val from
        (minpoly.algHom_eq L1.val L1.val.injective _).symm] at h
    have hx_sep : IsSeparable F x.val := mem_separableClosure_iff.mp x.property.2
    have hmem_L1s : ∀ α : B, Polynomial.aeval α (minpoly F x.val) = 0 → α ∈ L1s := fun α hα => by
      have hmem1 : α ∈ L1 := by
        have hsp_eq := (Polynomial.splits_iff_exists_multiset.mp hsp1).choose_spec
        set s := (Polynomial.splits_iff_exists_multiset.mp hsp1).choose
        have hmap : (minpoly F x.val).map (algebraMap F B) =
            Polynomial.C ((minpoly F x.val).leadingCoeff |> algebraMap F B) *
              (s.map fun r : L1 => Polynomial.X - Polynomial.C r.val).prod := by
          have := congrArg (Polynomial.map L1.val.toRingHom) hsp_eq
          simp only [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.map_sub,
            Polynomial.map_X] at this
          simpa [Function.comp_def, show L1.val.toRingHom.comp (algebraMap F L1) = algebraMap F B from
            RingHom.ext fun c => rfl] using this
        have hev : Polynomial.eval α ((minpoly F x.val).map (algebraMap F B)) = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using hα
        rw [hmap, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_multiset_prod] at hev
        have hlc : algebraMap F B (minpoly F x.val).leadingCoeff ≠ 0 :=
          (map_ne_zero _).mpr (Polynomial.leadingCoeff_ne_zero.mpr (minpoly.ne_zero
            (Algebra.IsAlgebraic.isAlgebraic x.val).isIntegral))
        have hprod0 := (mul_eq_zero.mp hev).resolve_left hlc
        have hmem0 := Multiset.prod_eq_zero_iff.mp hprod0
        obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp hmem0
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
        have hα_eq : α = r.val := sub_eq_zero.mp (by simpa using hy0)
        exact hα_eq ▸ r.property
      have hmem2 : α ∈ separableClosure F B :=
        mem_separableClosure_iff.mpr (hx_sep.of_dvd (minpoly.dvd F α hα))
      exact ⟨hmem1, hmem2⟩
    have hspB : ((minpoly F x.val).map (algebraMap F B)).Splits := IsAlgClosed.splits _
    obtain ⟨sB, hsB⟩ := Polynomial.splits_iff_exists_multiset.mp hspB
    have hs_mem : ∀ α ∈ sB, α ∈ L1s := fun α hα => by
      apply hmem_L1s α
      have hev : Polynomial.eval α ((minpoly F x.val).map (algebraMap F B)) = 0 := by
        rw [hsB, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
        apply mul_eq_zero_of_right
        apply Multiset.prod_eq_zero
        exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C α, Multiset.mem_map.mpr ⟨α, hα, rfl⟩, by simp⟩
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hev
    rw [Polynomial.splits_iff_exists_multiset]
    let sL : Multiset L1s := sB.pmap (fun α hα => ⟨α, hα⟩) hs_mem
    refine ⟨sL, ?_⟩
    apply Polynomial.map_injective L1s.val.toRingHom L1s.val.injective
    rw [Polynomial.map_map, show L1s.val.toRingHom.comp (algebraMap F L1s) = algebraMap F B from
      RingHom.ext fun _ => rfl, hsB]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Polynomial.map_sub, Polynomial.map_X, sL, Multiset.map_pmap]
    congr 1
    · rw [Polynomial.leadingCoeff_map_of_injective (algebraMap F L1s).injective]
      simp [RingHom.algebraMap_toAlgebra]
    · congr 1
      simpa [Function.comp_def] using
        (Multiset.pmap_eq_map (fun α => α ∈ L1s)
          (fun α => Polynomial.X - Polynomial.C α) sB hs_mem).symm
  haveI : Algebra.IsSeparable F L1s := ⟨fun x => by
    have := mem_separableClosure_iff.mp x.property.2
    change (minpoly F x).Separable
    rwa [← minpoly.algHom_eq L1s.val L1s.val.injective x]⟩
  have hL1s_sub : (L1s.fixingSubgroup : Set Γ) ⊆ (σ.ker : Set Γ) ∩ d ⁻¹' {d 1} := by
    intro g hg
    apply hL1_sub
    intro ⟨x, hx⟩
    haveI : IsPurelyInseparable (separableClosure F B) B :=
      separableClosure.isPurelyInseparable F B
    haveI : CharP (separableClosure F B) p :=
      charP_of_injective_algebraMap (algebraMap F (separableClosure F B)).injective p
    haveI : ExpChar (separableClosure F B) p := ExpChar.prime Fact.out
    have hpow_mem : ∃ e : ℕ, x ^ p ^ e ∈ separableClosure F B := by
      have h := (isPurelyInseparable_iff_pow_mem (F := separableClosure F B) (E := B) p).mp
        inferInstance x
      obtain ⟨e, y, hy⟩ := h
      exact ⟨e, hy ▸ y.property⟩
    obtain ⟨e, he⟩ := hpow_mem
    have hmem : x ^ p ^ e ∈ L1s := ⟨pow_mem hx (p ^ e), he⟩
    have hfix : g (x ^ p ^ e) = x ^ p ^ e := hg ⟨x ^ p ^ e, hmem⟩
    rw [map_pow] at hfix
    have h0 : (g x - x) ^ p ^ e = 0 := by rw [sub_pow_char_pow, hfix, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero e (Fact.out : p.Prime).ne_zero)).mp h0)
  let L : IntermediateField F B := L1s ⊔ K1B
  haveI : FiniteDimensional F L := inferInstance
  haveI : Normal F L := inferInstance
  haveI : Algebra.IsSeparable F L := by
    have hL_le : L ≤ separableClosure F B := sup_le inf_le_right hK1B_le
    exact ⟨fun x => by
      have := mem_separableClosure_iff.mp (hL_le x.property)
      change (minpoly F x).Separable
      rwa [← minpoly.algHom_eq L.val L.val.injective x]⟩
  haveI : IsGalois F L := IsGalois.mk
  have hL_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1 := fun g hg =>
    hL1s_sub fun ⟨x, hx⟩ => hg ⟨x, (le_sup_left : L1s ≤ L) hx⟩
  have hL_norm_mem : ∀ (g : Γ) (z : B), z ∈ L → g z ∈ L := fun g z hz => by
    have hsp : ((minpoly F z).map (algebraMap F L)).Splits := by
      have h := (normal_iff.mp (inferInstance : Normal F L) (⟨z, hz⟩ : L)).2
      rwa [show minpoly F (⟨z, hz⟩ : L) = minpoly F z from
        (minpoly.algHom_eq L.val L.val.injective _).symm] at h
    have hroot : Polynomial.aeval (g z) (minpoly F z) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    obtain ⟨sL, hsL⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
    have hmap : (minpoly F z).map (algebraMap F B) =
        Polynomial.C (algebraMap F B (minpoly F z).leadingCoeff) *
          (sL.map fun r : L => Polynomial.X - Polynomial.C r.val).prod := by
      have := congrArg (Polynomial.map L.val.toRingHom) hsL
      simp only [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.map_sub,
        Polynomial.map_X] at this
      simpa [Function.comp_def, show L.val.toRingHom.comp (algebraMap F L) = algebraMap F B from
        RingHom.ext fun _ => rfl] using this
    have hev : Polynomial.eval (g z) ((minpoly F z).map (algebraMap F B)) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hroot
    rw [hmap, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev
    have hlc : algebraMap F B (minpoly F z).leadingCoeff ≠ 0 :=
      (map_ne_zero _).mpr (Polynomial.leadingCoeff_ne_zero.mpr (minpoly.ne_zero
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral))
    obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hev).resolve_left hlc))
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
    exact (sub_eq_zero.mp (by simpa using hy0)) ▸ r.property
  exact ⟨L, ιK1, inferInstance, inferInstance, sup_le inf_le_right hK1B_le,
    fun c => (le_sup_right : K1B ≤ L) (IntermediateField.subset_adjoin F _ ⟨c, rfl⟩),
    hd1_cent, hL_fix, hL_norm_mem,
    fun x hx hfix => mem_L_of_fixingSubgroup p (sup_le inf_le_right hK1B_le) hx hfix⟩

/-- Given a finite Galois extension `L_F / F` inside `B = AlgebraicClosure F` splitting `σ`, `d`,
and a finite field `K₁`, construct an `F`-basis `e` of the `d`-twisted rational matrix subspace
inside `span_{L_F} b`, which stays a basis over `L_F`, `B`, and any char-`p` field `E` receiving `B`. -/
lemma exists_splitting_and_twisted_basis (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hd_loc : IsLocallyConstant d)
    (hsep_tw : ∀ g x, x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F
        (((d g).val.val * (Matrix.of fun a b => g (x.val (σ g⁻¹ a) (σ g⁻¹ b))) *
          (d g).val.inv) i j))
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u w => h (x.val (σ h⁻¹ u) (σ h⁻¹ w))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (m : ℕ) (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_li : LinearIndependent (ZMod p) b)
    (K₁ : Type) [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁]
    [Algebra.IsSeparable (ZMod p) K₁] [Normal (ZMod p) K₁]
    (hb_K1 : ∀ k, (b k).map (algebraMap (ZMod p) K₁) ∈
      Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
        ∃ g : (Matrix (Fin n) (Fin n) K₁)ˣ,
          (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat g.val g.inv) q = 0) ∧ g.val = M})
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E))) :
    let B := AlgebraicClosure F
    let tw := fun (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    ∃ (L : IntermediateField F B),
      FiniteDimensional F L ∧ IsGalois F L ∧
      (∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1) ∧
      (∃ e : Fin m → Matrix (Fin n) (Fin n) B,
        (∀ k i j, e k i j ∈ L) ∧
        (∀ k i j, IsSeparable F (e k i j)) ∧
        (∀ k g, tw g (e k) = e k) ∧
        (∀ k, e k ∈ Submodule.span B (Set.range fun l => (b l).map (ZMod.castHom (dvd_refl p) B))) ∧
        (∃ C : (Matrix (Fin m) (Fin m) L)ˣ,
          ∀ k, e k = ∑ l : Fin m, (C.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) B))) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  letI : Algebra (ZMod p) F := (algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p))) |> RingHom.toAlgebra
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let tw : Γ → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun g x =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  obtain ⟨L, ιK1, hL_fin, hL_gal, hL_leS, hιK1_L, hd1_cent, hL_fix, hL_norm_mem, hmem_L_of_fix⟩ :=
    exists_splitting_galois_field p n F G d σ hσ_open hd_loc hcoc K₁
  haveI : FiniteDimensional F L := hL_fin
  haveI : IsGalois F L := hL_gal
  have hmap_G : ∀ (g : Γ) (u : (Matrix (Fin n) (Fin n) B)ˣ), u ∈ G →
      ∃ ug : (Matrix (Fin n) (Fin n) B)ˣ, ug ∈ G ∧ ug.val = u.val.map g.toRingHom := fun g u hu => by
    let ug : (Matrix (Fin n) (Fin n) B)ˣ :=
      ⟨u.val.map g.toRingHom, u.inv.map g.toRingHom,
        by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => g (M i j)) u.val_inv
           simp only [Matrix.mul_apply, map_sum, map_mul] at h
           by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h,
        by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => g (M i j)) u.inv_val
           simp only [Matrix.mul_apply, map_sum, map_mul] at h
           by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h⟩
    refine ⟨ug, (hS ug).mpr fun q hq => ?_, rfl⟩
    have h0 : g.toRingHom (eval₂ (Int.castRingHom B) (cdMat u.val u.inv) q) = 0 := by
      change g _ = 0; rw [(hS u).mp hu q hq, map_zero]
    rw [hom_eval₂] at h0
    have hcomp : g.toRingHom.comp (Int.castRingHom B) = Int.castRingHom B := RingHom.ext_int _ _
    have hcd : (fun i => g.toRingHom (cdMat u.val u.inv i)) = cdMat ug.val ug.inv :=
      funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
    rw [hcomp, hcd] at h0; exact h0
  -- Step 4: define V_L = span_L (b_k) inside M_n(B) and semilinear action of Gal(L/F)!
  let bB : Fin m → Matrix (Fin n) (Fin n) B := fun k => (b k).map (ZMod.castHom (dvd_refl p) B)
  let VL : Submodule L (Matrix (Fin n) (Fin n) B) := Submodule.span L (Set.range bB)
  have hproj_eq : ∀ (k : Fin m), ∃ ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p,
      ∀ l : Fin m, ℓ (b l) = if l = k then 1 else 0 := fun k => by
    obtain ⟨W1, hcompl⟩ := Submodule.exists_isCompl (Submodule.span (ZMod p) (Set.range b))
    let p0 := Submodule.linearProjOfIsCompl (Submodule.span (ZMod p) (Set.range b)) W1 hcompl
    let b0 := Module.Basis.span hb_li
    refine ⟨(b0.coord k).comp p0, fun l => ?_⟩
    have hmem : b l ∈ Submodule.span (ZMod p) (Set.range b) := Submodule.subset_span ⟨l, rfl⟩
    have hp0_l : p0 (b l) = ⟨b l, hmem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hcompl ⟨b l, hmem⟩
    change (b0.coord k) (p0 (b l)) = _
    rw [hp0_l]
    have hEq : (⟨b l, hmem⟩ : _) = b0 l := Subtype.ext (by
      change b l = (Module.Basis.span hb_li l).val; rw [Module.Basis.span_apply])
    rw [hEq, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hlk : l = k <;> simp [hlk]
  have hdual_sum : ∀ (ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p) (c : Fin m → B) (k : Fin m),
      (∀ l : Fin m, ℓ (b l) = if l = k then 1 else 0) →
      ∑ i : Fin n, ∑ j : Fin n,
        ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) *
          (∑ l : Fin m, c l • bB l) i j = c k := fun ℓ c k hℓ => by
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin m,
          ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j)
        = ∑ i : Fin n, ∑ l : Fin m, ∑ j : Fin n,
          ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j) :=
          Finset.sum_comm
      _ = c k := by
        have hterm : ∀ l : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j) =
            c l * (if l = k then 1 else 0) := fun l => by
          have hbl : b l = ∑ i : Fin n, ∑ j : Fin n, (b l i j) • Matrix.single i j (1 : ZMod p) := by
            ext a d
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single d]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ d) h
            · intro i _ hi
              exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ a) h
          have h1 := congrArg (ZMod.castHom (dvd_refl p) B) (hℓ l)
          rw [hbl, map_sum] at h1
          simp only [map_sum, map_smul, smul_eq_mul, map_mul] at h1
          have h2 : ∑ i : Fin n, ∑ j : Fin n,
              ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * (c l * bB l i j) =
              c l * ∑ i : Fin n, ∑ j : Fin n,
                ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) * bB l i j := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [h2]; congr 1
          by_cases hlk : l = k <;> simpa [bB, hlk, mul_comm] using h1
        rw [Finset.sum_congr rfl fun l _ => hterm l]; simp [Finset.sum_ite_eq']
  have hbB_li : LinearIndependent B bB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    obtain ⟨ℓ, hℓ⟩ := hproj_eq k
    have h1 := hdual_sum ℓ c k hℓ
    rw [hc] at h1
    simpa using h1.symm
  have hbB_liL : LinearIndependent L bB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    apply Subtype.ext
    have hc' : ∑ l : Fin m, (c l).val • bB l = 0 := hc
    exact Fintype.linearIndependent_iff.mp hbB_li (fun l => (c l).val) hc' k
  -- Helper: any matrix in M_n(L) ∩ span_B bB lies in VL = span_L bB.
  have hmem_VL_of_L : ∀ M : Matrix (Fin n) (Fin n) B,
      (∀ i j, M i j ∈ L) → M ∈ Submodule.span B (Set.range bB) → M ∈ VL := by
    intro M hML hMB
    have hex : ∃ c : Fin m → B, M = ∑ l : Fin m, c l • bB l := by
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun a c _ _ ⟨ca, ha⟩ ⟨cc, hc⟩ => ⟨ca + cc, by simp [ha, hc, add_smul, Finset.sum_add_distrib]⟩)
        (fun r a _ ⟨ca, hc⟩ => ⟨fun l => r * ca l, by simp [hc, Finset.smul_sum, smul_smul]⟩) hMB
      rintro _ ⟨l, rfl⟩
      exact ⟨Pi.single l 1, by simp [Pi.single_apply]⟩
    obtain ⟨c, hc⟩ := hex
    have hcL : ∀ k : Fin m, c k ∈ L := fun k => by
      obtain ⟨ℓ, hℓ⟩ := hproj_eq k
      have h1 := hdual_sum ℓ c k hℓ
      rw [← hc] at h1
      rw [← h1]
      refine L.sum_mem fun i _ => L.sum_mem fun j _ => L.mul_mem ?_ (hML i j)
      have hz : ZMod.castHom (dvd_refl p) B (ℓ (Matrix.single i j 1)) =
          algebraMap F B (ZMod.castHom (dvd_refl p) F (ℓ (Matrix.single i j 1))) :=
        congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
          (ZMod.castHom (dvd_refl p) B)
          ((algebraMap F B).comp (ZMod.castHom (dvd_refl p) F)))) _
      rw [hz]; exact L.algebraMap_mem _
    rw [hc]
    exact VL.sum_mem fun l _ => VL.smul_mem ⟨c l, hcL l⟩ (Submodule.subset_span ⟨l, rfl⟩)
  have hmem_L_of_fix : ∀ x : B, IsSeparable F x → (∀ h ∈ L.fixingSubgroup, h x = x) → x ∈ L :=
    fun x hx hfix => mem_L_of_fixingSubgroup p (hL_leS) hx hfix
  have htw_zero : ∀ g, tw g 0 = 0 := fun g => by
    change (d g).val.val * (Matrix.of fun _ _ => g 0) * (d g).val.inv = 0
    have h0 : (Matrix.of fun _ _ => g 0 : Matrix (Fin n) (Fin n) B) = 0 := by
      ext i j; exact map_zero g
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have htw_add : ∀ g a c, tw g (a + c) = tw g a + tw g c := fun g a c => by
    have : (Matrix.of fun i j => g ((a + c) (σ g⁻¹ i) (σ g⁻¹ j))) =
        (Matrix.of fun i j => g (a (σ g⁻¹ i) (σ g⁻¹ j))) +
        (Matrix.of fun i j => g (c (σ g⁻¹ i) (σ g⁻¹ j))) := by
      ext i j; exact map_add g _ _
    simp only [tw, this, Matrix.mul_add, Matrix.add_mul]
  have htw_smul : ∀ g (c : B) a, tw g (c • a) = g c • tw g a := fun g c a => by
    have hm : (Matrix.of fun i j => g ((c • a) (σ g⁻¹ i) (σ g⁻¹ j))) =
        g c • (Matrix.of fun i j => g (a (σ g⁻¹ i) (σ g⁻¹ j))) := by
      ext i j; exact map_mul g c _
    change (d g).val.val * (Matrix.of fun i j => g ((c • a) (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv =
      g c • ((d g).val.val * (Matrix.of fun i j => g (a (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv)
    rw [hm]; exact mat_mul_smul_mul _ _ _ _
  have htw_fix_G_L : ∀ h ∈ L.fixingSubgroup, ∀ u ∈ G, (∀ i j, u.val i j ∈ L) → tw h u.val = u.val := by
    intro h hh u huG huL
    have ⟨hσ, hd⟩ := hL_fix h hh
    have hx_mat : (Matrix.of fun i j => h (u.val (σ h⁻¹ i) (σ h⁻¹ j))) = u.val := by
      ext i j
      have hfix_ij : h (u.val i j) = u.val i j := hh ⟨u.val i j, huL i j⟩
      simp [hσ, hfix_ij]
    change (d h).val.val * (Matrix.of fun i j => h (u.val (σ h⁻¹ i) (σ h⁻¹ j))) * (d h).val.inv = u.val
    rw [hd, hx_mat, hd1_cent u huG]
  have htw_G_in_VL : ∀ (g : Γ) (u : (Matrix (Fin n) (Fin n) B)ˣ),
      u ∈ G → (∀ i j, u.val i j ∈ L) → tw g u.val ∈ VL := by
    intro g u huG huL
    obtain ⟨ug, hugG, hug_val⟩ := hmap_G g u huG
    obtain ⟨y, hyG, hy_eq⟩ := hσ_G g ug hugG
    have htw_eq : tw g u.val = ((d g).val * y * (d g).val⁻¹).val := by
      have hy_val : y.val = Matrix.of fun i j => g (u.val (σ g⁻¹ i) (σ g⁻¹ j)) := by
        ext i j
        have := hy_eq (σ g⁻¹ i) (σ g⁻¹ j)
        simpa [hug_val, show σ g (σ g⁻¹ i) = i by simp, show σ g (σ g⁻¹ j) = j by simp] using this
      change (d g).val.val * (Matrix.of fun i j => g (u.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv =
        (d g).val.val * y.val * (d g).val.inv
      rw [hy_val]
    have hmemG : (d g).val * y * (d g).val⁻¹ ∈ G :=
      G.mul_mem (G.mul_mem (d g).property hyG) (G.inv_mem (d g).property)
    apply hmem_VL_of_L
    · intro i j
      apply hmem_L_of_fix
      · exact hsep_tw g u huG (fun a b =>
          mem_separableClosure_iff.mp ((hL_leS) (huL a b))) i j
      · intro h hh
        have hconj : g⁻¹ * h * g ∈ L.fixingSubgroup := fun ⟨z, hz⟩ => by
          have hgz : g z ∈ L := hL_norm_mem g z hz
          have h1 : h (g z) = g z := hh ⟨g z, hgz⟩
          change g⁻¹ (h (g z)) = z
          rw [h1]; exact g.symm_apply_apply z
        have hfix_tw : tw h (tw g u.val) = tw g u.val := by
          have h1 := hcoc h g u huG
          have h2 := hcoc g (g⁻¹ * h * g) u huG
          rw [show h * g = g * (g⁻¹ * h * g) by group] at h1
          have h3 : tw (g⁻¹ * h * g) u.val = u.val := htw_fix_G_L _ hconj u huG huL
          have h4 := h1.symm.trans h2
          change tw h (tw g u.val) = tw g (tw (g⁻¹ * h * g) u.val) at h4
          rwa [h3] at h4
        have ⟨hσh, hdh⟩ := hL_fix h hh
        obtain ⟨uh, huhG, huh_val⟩ := hmap_G h ((d g).val * y * (d g).val⁻¹) hmemG
        have heq_h : tw h (tw g u.val) = Matrix.of fun a b => h (tw g u.val a b) := by
          change (d h).val.val * (Matrix.of fun a b => h (tw g u.val (σ h⁻¹ a) (σ h⁻¹ b))) * (d h).val.inv = _
          have hm : (Matrix.of fun a b => h (tw g u.val (σ h⁻¹ a) (σ h⁻¹ b))) = uh.val := by
            ext a b; simp [hσh, huh_val, htw_eq]
          rw [hdh, hm, hd1_cent uh huhG, huh_val, htw_eq]; rfl
        exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) (heq_h.symm.trans hfix_tw)
    · rw [htw_eq]; exact hb_span_all B _ ((hS _).mp hmemG)
  -- Helper: induction principle from K₁-span of G(K₁) to bB k!
  have hbB_ind : ∀ (P : Matrix (Fin n) (Fin n) B → Prop),
      P 0 → (∀ a c, P a → P c → P (a + c)) →
      (∀ (c : B), c ∈ L → ∀ a, P a → P (c • a)) →
      (∀ u : (Matrix (Fin n) (Fin n) B)ˣ, u ∈ G → (∀ i j, u.val i j ∈ L) → P u.val) →
      ∀ k : Fin m, P (bB k) := fun P h0 hadd hsmul hG k => by
    have hmap_k : ∀ M ∈ Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
        ∃ u : (Matrix (Fin n) (Fin n) K₁)ˣ,
          (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat u.val u.inv) q = 0) ∧ u.val = M},
        P (M.map ιK1.toRingHom) := fun M hM => by
      refine Submodule.span_induction ?_ (by simpa using h0)
        (fun a c _ _ ha hc => by
          rw [show (a + c).map ιK1.toRingHom = a.map ιK1.toRingHom + c.map ιK1.toRingHom by ext i j; simp]
          exact hadd _ _ ha hc)
        (fun c a _ ha => by
          rw [show (c • a).map ιK1.toRingHom = ιK1 c • a.map ιK1.toRingHom by ext i j; simp]
          exact hsmul _ (hιK1_L c) _ ha) hM
      rintro _ ⟨u, hu, rfl⟩
      let uB : (Matrix (Fin n) (Fin n) B)ˣ :=
        ⟨u.val.map ιK1.toRingHom, u.inv.map ιK1.toRingHom,
          by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M i j)) u.val_inv
             simp only [Matrix.mul_apply, map_sum, map_mul] at h
             by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h,
          by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M i j)) u.inv_val
             simp only [Matrix.mul_apply, map_sum, map_mul] at h
             by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h⟩
      have huG : uB ∈ G := (hS uB).mpr fun q hq => by
        have := congrArg ιK1.toRingHom (hu q hq)
        rw [map_zero, hom_eval₂] at this
        have hcomp : ιK1.toRingHom.comp (Int.castRingHom K₁) = Int.castRingHom B := RingHom.ext_int _ _
        have hcd : (fun i => ιK1.toRingHom (cdMat u.val u.inv i)) = cdMat uB.val uB.inv :=
          funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
        rw [hcomp, hcd] at this; exact this
      exact hG uB huG fun i j => hιK1_L (u.val i j)
    have heq : ((b k).map (algebraMap (ZMod p) K₁)).map ιK1.toRingHom = bB k := by
      ext i j; simp only [Matrix.map_apply, bB]
      exact congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
        (ιK1.toRingHom.comp (algebraMap (ZMod p) K₁)) (ZMod.castHom (dvd_refl p) B))) _
    have := hmap_k _ (hb_K1 k)
    rwa [heq] at this
  have hVL_ind : ∀ (P : Matrix (Fin n) (Fin n) B → Prop),
      P 0 → (∀ a c, P a → P c → P (a + c)) →
      (∀ (c : B), c ∈ L → ∀ a, P a → P (c • a)) →
      (∀ u : (Matrix (Fin n) (Fin n) B)ˣ, u ∈ G → (∀ i j, u.val i j ∈ L) → P u.val) →
      ∀ x ∈ VL, P x := fun P h0 hadd hsmul hG x hx =>
    Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact hbB_ind P h0 hadd hsmul hG k)
      h0 (fun a c _ _ ha hc => hadd a c ha hc)
      (fun c a _ ha => hsmul c.val c.property a ha) hx
  -- Deduce tw g preserves VL, satisfies the cocycle law on VL, and factors through Gal(L/F)!
  have htw_pres : ∀ (g : Γ) (x : Matrix (Fin n) (Fin n) B), x ∈ VL → tw g x ∈ VL := fun g x hx =>
    hVL_ind (fun a => tw g a ∈ VL) (by rw [htw_zero]; exact VL.zero_mem)
      (fun a c ha hc => by rw [htw_add]; exact VL.add_mem ha hc)
      (fun c hc a ha => by rw [htw_smul]; exact VL.smul_mem ⟨g c, hL_norm_mem g c hc⟩ ha)
      (fun u huG huL => htw_G_in_VL g u huG huL) x hx
  have htw_coc_VL : ∀ (g1 g2 : Γ) (x : Matrix (Fin n) (Fin n) B), x ∈ VL →
      tw (g1 * g2) x = tw g1 (tw g2 x) := fun g1 g2 x hx =>
    hVL_ind (fun a => tw (g1 * g2) a = tw g1 (tw g2 a))
      (by simp [htw_zero])
      (fun a c ha hc => by simp [htw_add, ha, hc])
      (fun c _ a ha => by simp [htw_smul, ha]; rfl)
      (fun u huG _ => hcoc g1 g2 u huG) x hx
  have htw_fix_VL : ∀ (h : Γ), h ∈ L.fixingSubgroup → ∀ x ∈ VL, tw h x = x := fun h hh x hx =>
    hVL_ind (fun a => tw h a = a) (htw_zero h)
      (fun a c ha hc => by rw [htw_add, ha, hc])
      (fun c hc a ha => by
        have hfix_c : h c = c := hh ⟨c, hc⟩
        rw [htw_smul, hfix_c, ha])
      (fun u huG huL => htw_fix_G_L h hh u huG huL) x hx
  have htw_one_VL : ∀ x ∈ VL, tw 1 x = x := htw_fix_VL 1 L.fixingSubgroup.one_mem
  have htw_indep : ∀ (g1 g2 : Γ), (∀ z ∈ L, g1 z = g2 z) → ∀ x ∈ VL, tw g1 x = tw g2 x := by
    intro g1 g2 he x hx
    have hmem : g2⁻¹ * g1 ∈ L.fixingSubgroup := fun ⟨z, hz⟩ => by
      change g2⁻¹ (g1 z) = z; rw [he z hz]; exact g2.symm_apply_apply z
    calc tw g1 x = tw (g2 * (g2⁻¹ * g1)) x := by rw [show g2 * (g2⁻¹ * g1) = g1 by group]
      _ = tw g2 (tw (g2⁻¹ * g1) x) := htw_coc_VL g2 (g2⁻¹ * g1) x hx
      _ = tw g2 x := by rw [htw_fix_VL _ hmem x hx]
  -- Step 5: build ρ : (L ≃ₐ[F] L) →* (VL ≃ₗ[F] VL) and apply galois_descent_basis!
  let liftG : (L ≃ₐ[F] L) → Γ := fun gL => AlgEquiv.liftNormal gL B
  have hlift_eq : ∀ (gL : L ≃ₐ[F] L) (z : B) (hz : z ∈ L), liftG gL z = (gL ⟨z, hz⟩).val :=
    fun gL z hz => by
      have := AlgEquiv.liftNormal_commutes gL B ⟨z, hz⟩
      exact this
  let ρ : (L ≃ₐ[F] L) →* (VL ≃ₗ[F] VL) :=
    { toFun := fun gL =>
        { toFun := fun v => ⟨tw (liftG gL) v.val, htw_pres _ _ v.property⟩
          map_add' := fun a b => Subtype.ext (htw_add _ a.val b.val)
          map_smul' := fun c a => Subtype.ext (by
            have hsmulF : ∀ M : Matrix (Fin n) (Fin n) B, c • M = algebraMap F B c • M := fun M => by
              ext i j; exact Algebra.smul_def c (M i j)
            change tw (liftG gL) (c • a.val) = c • tw (liftG gL) a.val
            rw [hsmulF a.val, htw_smul, (liftG gL).commutes, ← hsmulF])
          invFun := fun v => ⟨tw (liftG gL⁻¹) v.val, htw_pres _ _ v.property⟩
          left_inv := fun v => Subtype.ext (by
            change tw (liftG gL⁻¹) (tw (liftG gL) v.val) = v.val
            rw [← htw_coc_VL _ _ _ v.property]
            have h1 := htw_indep (liftG gL⁻¹ * liftG gL) 1 (fun z hz => by
              change liftG gL⁻¹ (liftG gL z) = z
              rw [hlift_eq gL z hz, hlift_eq gL⁻¹ _ (gL ⟨z, hz⟩).property]
              change (gL⁻¹ (gL ⟨z, hz⟩)).val = z; simp) v.val v.property
            exact h1.trans (htw_one_VL v.val v.property))
          right_inv := fun v => Subtype.ext (by
            change tw (liftG gL) (tw (liftG gL⁻¹) v.val) = v.val
            rw [← htw_coc_VL _ _ _ v.property]
            have h1 := htw_indep (liftG gL * liftG gL⁻¹) 1 (fun z hz => by
              change liftG gL (liftG gL⁻¹ z) = z
              rw [hlift_eq gL⁻¹ z hz, hlift_eq gL _ (gL⁻¹ ⟨z, hz⟩).property]
              change (gL (gL⁻¹ ⟨z, hz⟩)).val = z; simp) v.val v.property
            exact h1.trans (htw_one_VL v.val v.property)) }
      map_one' := LinearEquiv.ext fun v => Subtype.ext (by
        change tw (liftG 1) v.val = v.val
        exact (htw_indep (liftG 1) 1 (fun z hz => by
          rw [hlift_eq 1 z hz]; rfl) v.val v.property).trans (htw_one_VL v.val v.property))
      map_mul' := fun g1 g2 => LinearEquiv.ext fun v => Subtype.ext (by
        change tw (liftG (g1 * g2)) v.val = tw (liftG g1) (tw (liftG g2) v.val)
        rw [← htw_coc_VL _ _ _ v.property]
        exact htw_indep (liftG (g1 * g2)) (liftG g1 * liftG g2) (fun z hz => by
          rw [hlift_eq (g1 * g2) z hz]
          change (g1 (g2 ⟨z, hz⟩)).val = liftG g1 (liftG g2 z)
          rw [hlift_eq g2 z hz, hlift_eq g1 _ (g2 ⟨z, hz⟩).property]) v.val v.property) }
  have hsemi : ∀ (gL : L ≃ₐ[F] L) (c : L) (v : VL), ρ gL (c • v) = (gL c) • ρ gL v :=
    fun gL c v => Subtype.ext (by
      change tw (liftG gL) (c.val • v.val) = (gL c).val • tw (liftG gL) v.val
      rw [htw_smul, hlift_eq gL c.val c.property])
  let bVL : Module.Basis (Fin m) L VL := Module.Basis.span hbB_liL
  haveI : FiniteDimensional L VL := Module.Finite.of_basis bVL
  have hfr : Module.finrank L VL = m := by
    rw [Module.finrank_eq_card_basis bVL, Fintype.card_fin]
  obtain ⟨m', eV, heV_fix, heV_li, heV_span, hm'⟩ := galois_descent_basis ρ hsemi
  have hm_eq : m' = m := hm'.trans hfr
  let e0 : Fin m → VL := fun k => eV (Fin.cast hm_eq.symm k)
  have he0_li : LinearIndependent L e0 := heV_li.comp (Fin.cast hm_eq.symm) (Fin.cast_injective _)
  have he0_span : ⊤ ≤ Submodule.span L (Set.range e0) := by
    rw [← heV_span]
    refine Submodule.span_mono fun x ⟨k, hk⟩ => ⟨Fin.cast hm_eq k, by simpa [e0] using hk⟩
  let eVL : Module.Basis (Fin m) L VL := Module.Basis.mk he0_li he0_span
  let Cval : Matrix (Fin m) (Fin m) L := Matrix.of fun k l => bVL.repr (eVL k) l
  let Cinv : Matrix (Fin m) (Fin m) L := Matrix.of fun k l => eVL.repr (bVL k) l
  have hmul1 : Cval * Cinv = 1 := basis_change_mul bVL eVL
  have hmul2 : Cinv * Cval = 1 := basis_change_mul eVL bVL
  let C : (Matrix (Fin m) (Fin m) L)ˣ := ⟨Cval, Cinv, hmul1, hmul2⟩
  let e : Fin m → Matrix (Fin n) (Fin n) B := fun k => (eVL k).val
  have he_eq : ∀ k, e k = ∑ l : Fin m, (C.val k l).val • bB l := fun k => by
    have h1 : eVL k = ∑ l : Fin m, bVL.repr (eVL k) l • bVL l := (bVL.sum_repr (eVL k)).symm
    have h2 := congrArg Subtype.val h1
    change (eVL k).val = _
    rw [h2]; simp only [Submodule.coe_sum, SetLike.val_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    change (bVL.repr (eVL k) l).val • (Module.Basis.span hbB_liL l).val =
      (bVL.repr (eVL k) l).val • bB l
    rw [Module.Basis.span_apply]
  have he_L : ∀ k i j, e k i j ∈ L := fun k i j => by
    rw [he_eq k]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine L.sum_mem fun l _ => L.mul_mem (C.val k l).property ?_
    have hz : bB l i j = algebraMap F B (ZMod.castHom (dvd_refl p) F (b l i j)) :=
      congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
        (ZMod.castHom (dvd_refl p) B)
        ((algebraMap F B).comp (ZMod.castHom (dvd_refl p) F)))) _
    rw [hz]; exact L.algebraMap_mem _
  have he_sep : ∀ k i j, IsSeparable F (e k i j) := fun k i j =>
    mem_separableClosure_iff.mp ((hL_leS) (he_L k i j))
  have he_fix : ∀ k g, tw g (e k) = e k := fun k g => by
    let gL : L ≃ₐ[F] L :=
      { toFun := fun x => ⟨g x.val, hL_norm_mem g x.val x.property⟩
        invFun := fun x => ⟨g⁻¹ x.val, hL_norm_mem g⁻¹ x.val x.property⟩
        left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (g.apply_symm_apply x.val)
        map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)
        map_add' := fun x y => Subtype.ext (map_add g x.val y.val)
        commutes' := fun c => Subtype.ext (g.commutes c) }
    have h1 := htw_indep g (liftG gL) (fun z hz => by
      rw [hlift_eq gL z hz]; rfl) (e k) (eVL k).property
    have h2 : tw (liftG gL) (e k) = e k := by
      have hf := heV_fix (Fin.cast hm_eq.symm k) gL
      have hek : eVL k = eV (Fin.cast hm_eq.symm k) := by simp [eVL, e0]
      change (ρ gL (eVL k)).val = (eVL k).val
      rw [hek]; exact congrArg Subtype.val hf
    exact h1.trans h2
  have he_spanB : ∀ k, e k ∈ Submodule.span B (Set.range bB) := fun k => by
    rw [he_eq k]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  exact ⟨L, inferInstance, inferInstance, hL_fix, e, he_L, he_sep, he_fix, he_spanB, C, he_eq⟩

end PivotAndSplitting

end ICCDL
