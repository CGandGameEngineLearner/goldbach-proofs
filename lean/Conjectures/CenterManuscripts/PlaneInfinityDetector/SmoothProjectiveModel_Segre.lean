import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel_SegreBase

noncomputable section

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open Conjectures.CenterManuscripts.PlaneCandidateTables
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

section SegrePatchesAndWitness

open Classical

private lemma aeval_smul_of_isHomogeneous {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} {g : MvPolynomial σ R} (hg : g.IsHomogeneous d) (t : S) (x : σ → S) :
    MvPolynomial.aeval (t • x) g = t ^ d * MvPolynomial.aeval x g := by
  have h1 := (hg.map (algebraMap R S)).eval_smul t x
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1

private lemma map_addLaw1_ringHom {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (hf : ∀ r : ℚ, f (algebraMap ℚ R r) = algebraMap ℚ S r)
    (A B : ℚ) (P Q : Fin 3 → R) (j : Fin 3) :
    f (AddLaw1 A B P Q j) = AddLaw1 A B (fun i => f (P i)) (fun i => f (Q i)) j := by
  fin_cases j <;>
    simp only [AddLaw1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      map_add, map_sub, map_mul, map_pow, map_ofNat, hf]

private lemma map_addLaw2_ringHom {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (hf : ∀ r : ℚ, f (algebraMap ℚ R r) = algebraMap ℚ S r)
    (A B : ℚ) (P Q : Fin 3 → R) (j : Fin 3) :
    f (AddLaw2 A B P Q j) = AddLaw2 A B (fun i => f (P i)) (fun i => f (Q i)) j := by
  fin_cases j <;>
    simp only [AddLaw2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hf]

private def castCurvePt {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {a₁ b₁ a₂ b₂ : F} (ha : a₁ = a₂) (hb : b₁ = b₂)
    [(JacobianDescent.shortCurve a₁ b₁).IsElliptic]
    [(JacobianDescent.shortCurve a₂ b₂).IsElliptic] :
    (JacobianDescent.shortCurve a₁ b₁).toAffine.Point →+
      (JacobianDescent.shortCurve a₂ b₂).toAffine.Point := by
  subst ha; subst hb; exact AddMonoidHom.id _

private lemma castCurvePt_zero {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {a₁ b₁ a₂ b₂ : F} (ha : a₁ = a₂) (hb : b₁ = b₂)
    [(JacobianDescent.shortCurve a₁ b₁).IsElliptic]
    [(JacobianDescent.shortCurve a₂ b₂).IsElliptic] :
    castCurvePt ha hb .zero = .zero := by
  subst ha; subst hb; rfl

private lemma castCurvePt_some {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {a₁ b₁ a₂ b₂ : F} (ha : a₁ = a₂) (hb : b₁ = b₂)
    [(JacobianDescent.shortCurve a₁ b₁).IsElliptic]
    [(JacobianDescent.shortCurve a₂ b₂).IsElliptic]
    {x y : F} (h : (JacobianDescent.shortCurve a₁ b₁).toAffine.Nonsingular x y)
    (h' : (JacobianDescent.shortCurve a₂ b₂).toAffine.Nonsingular x y) :
    castCurvePt ha hb (.some x y h) = .some x y h' := by
  subst ha; subst hb; rfl

set_option maxHeartbeats 600000 in
lemma SegreSetup.buildMapToC {l : T} (S : SegreSetup l) (h1 : one l)
    (eqs : List (MvPolynomial (Fin S.N) ℚ))
    (heqs_hom : ∀ g ∈ eqs, ∃ d : ℕ, 1 ≤ d ∧ g.IsHomogeneous d)
    (heqs_WAll : ∀ g ∈ eqs, MvPolynomial.map (algebraMap ℚ S.L) g ∈
      Submodule.span S.L {f : MvPolynomial (Fin S.N) S.L |
        ∃ (h : MvPolynomial S.Idx S.L) (τ : S.L ≃ₐ[ℚ] S.L),
          f = MvPolynomial.map τ.toRingHom (linSub S.M h) ∧
          ((∃ P α β, h = S.segreQuadPoly P α β) ∨
           (∃ P β, h = S.weierCubicPoly P β) ∨
           (∃ P P' β flag k, h = S.diffCubicPoly P P' β flag k))}) :
    ∃ mapToC : Fin S.N → MvPolynomial (Fin 2) ℚ,
      (∀ u : Fin 2 → K, MvPolynomial.aeval u (q l) = 0 →
        ∀ g ∈ eqs, MvPolynomial.aeval (fun i => MvPolynomial.aeval u (mapToC i)) g = 0) ∧
      (∃ u : Fin 2 → K, MvPolynomial.aeval u (q l) = 0 ∧
        ∃ i : Fin S.N, MvPolynomial.aeval u (mapToC i) ≠ 0) := by
  let _ : Field S.data.M := S.data.instField
  let _ : Algebra K S.data.M := S.data.instAlgK
  let _ : Algebra ℚ S.data.M := S.data.instAlgQ
  have : Normal ℚ S.L := S.hL_norm
  have hE_ell : (JacobianDescent.shortCurve S.data.A S.data.B).IsElliptic := S.data.isElliptic
  let AK := algebraMap ℚ K S.data.A
  let BK := algebraMap ℚ K S.data.B
  have hEK_ell : (JacobianDescent.shortCurve AK BK).IsElliptic := S.isEllipticK
  let EK := (JacobianDescent.shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  have _ : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
  have _ : (JacobianDescent.shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
    JacobianDescent.isElliptic_map_shortCurve (algebraMap K MK)
  let _ : Algebra S.L MK := RingHom.toAlgebra ((algebraMap K MK).comp (algebraMap S.L K))
  have hQK_MK : ∀ r : ℚ, algebraMap K MK (algebraMap ℚ K r) = algebraMap ℚ MK r :=
    RingHom.congr_fun (Subsingleton.elim ((algebraMap K MK).comp (algebraMap ℚ K)) (algebraMap ℚ MK))
  have hQL_MK : ∀ r : ℚ, algebraMap S.L MK (algebraMap ℚ S.L r) = algebraMap ℚ MK r :=
    RingHom.congr_fun (Subsingleton.elim ((algebraMap S.L MK).comp (algebraMap ℚ S.L)) (algebraMap ℚ MK))
  let genCoord (P : S.DSub) : Fin 3 → MK :=
    ![JacobianDescent.translateAut AK BK (-P.1) (U EK),
      JacobianDescent.translateAut AK BK (-P.1) (V EK), 1]
  let segreGen : S.Idx → MK := fun α => ∏ P : S.DSub, genCoord P (α P)
  let sMK : Fin S.N → MK := S.applyMinv segreGen
  let sM : Fin S.N → S.data.M := fun j => S.data.iso.symm (sMK j)
  have hsM_mem : ∀ j : Fin S.N, sM j ∈ JacobianDescent.coords S.data.v := by
    intro j
    apply (JacobianDescent.fixed_iff_general S.data.full_v (sM j)).mpr
    intro ρ
    let σ : K ≃ₐ[ℚ] K := JacobianDescent.galK ρ
    have hρ_eq : ρ = liftGal S.data σ := (liftGal_galK S.data ρ).symm
    let τ : S.L ≃ₐ[ℚ] S.L := σ.restrictNormal S.L
    let σK : MK ≃+* MK := S.data.iso.symm.toRingEquiv.trans (ρ.toRingEquiv.trans S.data.iso.toRingEquiv)
    have hσK_const (c : K) : σK (algebraMap K MK c) = algebraMap K MK (σ c) := by
      change S.data.iso (ρ (S.data.iso.symm (algebraMap K MK c))) = _
      rw [AlgEquiv.commutes, JacobianDescent.galK_spec, AlgEquiv.commutes]
    have hfixA : σK.toRingHom (algebraMap K MK AK) = algebraMap K MK AK := by
      change σK (algebraMap K MK (algebraMap ℚ K S.data.A)) = _
      rw [hσK_const, AlgEquiv.commutes]
    have hfixB : σK.toRingHom (algebraMap K MK BK) = algebraMap K MK BK := by
      change σK (algebraMap K MK (algebraMap ℚ K S.data.B)) = _
      rw [hσK_const, AlgEquiv.commutes]
    have hσK_genCoord (P : S.DSub) (k : Fin 3) :
        σK (genCoord P k) = genCoord (S.πD τ P) k := by
      have ht₁ : S.data.cocycle ρ + JacobianDescent.pointMapAlg σ.toAlgHom S.data.A S.data.B (-P.1) =
          -(S.πD τ P).1 := by
        rw [hρ_eq, S.hπD_spec σ P, map_neg]
        dsimp only [JacobianDescent.jacGalPoint]
        abel
      have hUV : σK (JacobianDescent.translateAut AK BK (-P.1) (U EK)) =
          JacobianDescent.translateAut AK BK (-(S.πD τ P).1) (U EK) ∧
          σK (JacobianDescent.translateAut AK BK (-P.1) (V EK)) =
          JacobianDescent.translateAut AK BK (-(S.πD τ P).1) (V EK) := by
        rw [← ht₁]
        have h1' : JacobianDescent.pointMapFix σK.toRingHom hfixA hfixB
            (JacobianDescent.pointMapAlg (JacobianDescent.translateAut AK BK (-P.1)).toAlgHom AK BK
              (JacobianDescent.genPoint AK BK)) =
            JacobianDescent.pointMapAlg
              (JacobianDescent.translateAut AK BK
                (S.data.cocycle ρ + JacobianDescent.pointMapAlg σ.toAlgHom S.data.A S.data.B (-P.1))).toAlgHom
              AK BK (JacobianDescent.genPoint AK BK) := by
          have hg_gen : JacobianDescent.pointMapFix σK.toRingHom hfixA hfixB
              (JacobianDescent.genPoint AK BK) =
              JacobianDescent.genPoint AK BK + JacobianDescent.constPoint AK BK (S.data.cocycle ρ) := by
            rw [← JacobianDescent.translateAut_gen AK BK (S.data.cocycle ρ)]
            unfold JacobianDescent.genPoint
            rw [JacobianDescent.pointMapFix_some, JacobianDescent.pointMapAlg_some]
            exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨S.data.gal_U ρ, S.data.gal_V ρ⟩
          have hg_const : JacobianDescent.pointMapFix σK.toRingHom hfixA hfixB
              (JacobianDescent.constPoint AK BK (-P.1)) =
              JacobianDescent.constPoint AK BK
                (JacobianDescent.pointMapAlg σ.toAlgHom S.data.A S.data.B (-P.1)) := by
            cases hP : -P.1 with
            | zero => rfl
            | some x y h =>
              dsimp only [JacobianDescent.constPoint]
              rw [JacobianDescent.pointMap_some, JacobianDescent.pointMapFix_some,
                JacobianDescent.pointMapAlg_some, JacobianDescent.pointMap_some]
              exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hσK_const x, hσK_const y⟩
          rw [JacobianDescent.translateAut_gen, map_add, hg_gen, hg_const,
            JacobianDescent.translateAut_gen, add_assoc, ← map_add]
        unfold JacobianDescent.genPoint at h1'
        rw [JacobianDescent.pointMapAlg_some, JacobianDescent.pointMapFix_some,
          JacobianDescent.pointMapAlg_some, WeierstrassCurve.Affine.Point.some.injEq] at h1'
        exact h1'
      fin_cases k
      · exact hUV.1
      · exact hUV.2
      · exact map_one σK
    have hσK_seg : ∀ α : S.Idx, σK (segreGen α) = segreGen (α ∘ S.πD τ.symm) := by
      intro α
      simp only [segreGen, map_prod]
      have h1' : ∏ P : S.DSub, σK (genCoord P (α P)) = ∏ P : S.DSub, genCoord (S.πD τ P) (α P) :=
        Finset.prod_congr rfl fun P _ => hσK_genCoord P (α P)
      rw [h1']
      exact Fintype.prod_equiv (S.πD τ) _ _ fun P => by simp [S.πD_symm_comp τ P]
    apply S.data.iso.injective
    have hLHS : S.data.iso (ρ (sM j)) = σK (sMK j) := rfl
    have hRHS : S.data.iso (sM j) = sMK j := S.data.iso.apply_symm_apply (sMK j)
    rw [hLHS, hRHS]
    simp only [sMK, SegreSetup.applyMinv, map_sum, map_mul]
    have h2 : ∑ α : S.Idx, σK (algebraMap S.L MK (S.Minv j α)) * σK (segreGen α) =
        ∑ α : S.Idx, algebraMap S.L MK (S.Minv j (α ∘ S.πD τ.symm)) *
          segreGen (α ∘ S.πD τ.symm) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hσK_seg α]
      congr 1
      change σK (algebraMap K MK (algebraMap S.L K (S.Minv j α))) = _
      rw [hσK_const, ← AlgEquiv.restrictNormal_commutes σ S.L (S.Minv j α)]
      exact congrArg (algebraMap S.L MK) (S.hMinv_gal τ j α)
    rw [h2]
    let eIdx : S.Idx ≃ S.Idx :=
      { toFun := fun α => α ∘ S.πD τ.symm
        invFun := fun α => α ∘ S.πD τ
        left_inv := fun α => funext fun P => by simp [S.πD_symm_comp τ P]
        right_inv := fun α => funext fun P => by simp [S.πD_comp_symm τ P] }
    exact Fintype.sum_equiv eIdx _ _ fun _ => rfl
  have hsMK_eqs : ∀ g ∈ eqs, MvPolynomial.aeval sMK g = 0 := by
    have hMK_ell : (shortEF MK S.data.A S.data.B).IsElliptic := isElliptic_shortEF S.data.A S.data.B S.hdisc
    have hMK_ell_sc : (JacobianDescent.shortCurve (algebraMap ℚ MK S.data.A)
        (algebraMap ℚ MK S.data.B)).IsElliptic := hMK_ell
    let castPt : (JacobianDescent.shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).toAffine.Point →+
        (shortEF MK S.data.A S.data.B).toAffine.Point :=
      castCurvePt (hQK_MK S.data.A) (hQK_MK S.data.B)
    have hgen_onE : ∀ P : S.DSub, OnE S.data.A S.data.B (genCoord P) := fun P => by
      refine ⟨Or.inr (Or.inr one_ne_zero), ?_⟩
      simp only [genCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
      have hsq := congrArg (JacobianDescent.translateAut AK BK (-P.1)) (JacobianDescent.shortCurve_V_sq AK BK)
      simp only [map_pow, map_add, map_mul, AlgEquiv.commutes] at hsq
      rwa [show algebraMap K MK AK = algebraMap ℚ MK S.data.A from hQK_MK S.data.A,
        show algebraMap K MK BK = algebraMap ℚ MK S.data.B from hQK_MK S.data.B] at hsq
    have hgen_ofProjE : ∀ P : S.DSub,
        ofProjE (F := MK) (A := S.data.A) (B := S.data.B) (genCoord P) (hgen_onE P) =
          castPt (JacobianDescent.genPoint AK BK - JacobianDescent.constPoint AK BK P.1) := fun P => by
      have htr := JacobianDescent.translateAut_gen AK BK (-P.1)
      rw [map_neg, ← sub_eq_add_neg] at htr
      rw [← htr]
      unfold ofProjE JacobianDescent.genPoint
      rw [JacobianDescent.pointMapAlg_some]
      simp only [genCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, one_ne_zero, ↓reduceDIte, div_one]
      exact (castCurvePt_some (hQK_MK S.data.A) (hQK_MK S.data.B) _ _).symm
    have hseg_eqs : ∀ (h : MvPolynomial S.Idx S.L),
        ((∃ P α β, h = S.segreQuadPoly P α β) ∨
         (∃ P β, h = S.weierCubicPoly P β) ∨
         (∃ P P' β flag k, h = S.diffCubicPoly P P' β flag k)) →
        MvPolynomial.aeval segreGen h = 0 := by
      intro h hcase
      have hw_eq : ∀ (P : S.DSub) (β : S.Idx) (j : Fin 3),
          segreGen (Function.update β P j) =
            (∏ R ∈ Finset.univ.erase P, genCoord R (β R)) * genCoord P j := by
        intro P β j
        dsimp only [segreGen]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P), Function.update_self]
        have he : ∏ R ∈ Finset.univ.erase P, genCoord R (Function.update β P j R) =
            ∏ R ∈ Finset.univ.erase P, genCoord R (β R) :=
          Finset.prod_congr rfl fun R hR => by rw [Function.update_of_ne (Finset.mem_erase.mp hR).1]
        rw [he, mul_comm]
      rcases hcase with ⟨P, α, β, rfl⟩ | ⟨P, β, rfl⟩ | ⟨P, P', β, flag, k, rfl⟩
      · simp only [SegreSetup.segreQuadPoly, map_sub, map_mul, MvPolynomial.aeval_X, sub_eq_zero]
        simpa only [one_mul] using segre_rank_one_of_prod genCoord 1 P α β
      · simp only [SegreSetup.weierCubicPoly, map_sub, map_add, map_mul, map_pow,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, hw_eq, sub_eq_zero]
        have hon := (hgen_onE P).2
        rw [hQL_MK S.data.A, hQL_MK S.data.B]
        linear_combination (∏ R ∈ Finset.univ.erase P, genCoord R (β R)) ^ 3 * hon
      · set tP := ∏ R ∈ Finset.univ.erase P, genCoord R (β R)
        set tP' := ∏ R ∈ Finset.univ.erase P', genCoord R (β R)
        let cMK : Fin 3 → MK := fun j =>
          algebraMap S.L MK (toProjE (F := S.L) (A := S.data.A) (B := S.data.B) (S.ptL P - S.ptL P') j)
        have hcMK_eq : cMK = fun j =>
            algebraMap K MK (toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.ptK P - S.ptK P') j) := by
          funext j
          dsimp only [cMK]
          rw [← S.toProjE_diff_L P P' j]
          rfl
        have hcMK_onE : OnE S.data.A S.data.B cMK := by
          rw [hcMK_eq]
          have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
          have hon := onE_toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.ptK P - S.ptK P')
          refine ⟨?_, ?_⟩
          · rcases hon.1 with h0 | h1 | h2
            · exact Or.inl ((map_ne_zero (algebraMap K MK)).mpr h0)
            · exact Or.inr (Or.inl ((map_ne_zero (algebraMap K MK)).mpr h1))
            · exact Or.inr (Or.inr ((map_ne_zero (algebraMap K MK)).mpr h2))
          · have h2 := congrArg (algebraMap K MK) hon.2
            simpa only [map_mul, map_pow, map_add, hQK_MK] using h2
        have hcMK_pt : ofProjE (F := MK) (A := S.data.A) (B := S.data.B) cMK hcMK_onE =
            castPt (JacobianDescent.constPoint AK BK (P.1 - P'.1)) := by
          have hdiff_eq : (S.ptK P - S.ptK P' : (shortEF K S.data.A S.data.B).toAffine.Point) =
              P.1 - P'.1 := rfl
          cases hD : S.ptK P - S.ptK P' with
          | zero =>
            have hD' : P.1 - P'.1 = .zero := hdiff_eq.symm.trans hD
            have hc0 : cMK = ![0, 1, 0] := by
              rw [hcMK_eq, hD]; ext j; fin_cases j <;> simp [toProjE]
            rw [ofProjE_congr hc0 hcMK_onE (hc0 ▸ hcMK_onE), hD']
            simp only [ofProjE, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              ↓reduceDIte, JacobianDescent.constPoint]
            exact (castCurvePt_zero (hQK_MK S.data.A) (hQK_MK S.data.B)).symm
          | some x y hns =>
            have hD' : P.1 - P'.1 = .some x y hns := hdiff_eq.symm.trans hD
            have hc1 : cMK = ![algebraMap K MK x, algebraMap K MK y, 1] := by
              rw [hcMK_eq, hD]; ext j; fin_cases j <;> simp [toProjE]
            rw [ofProjE_congr hc1 hcMK_onE (hc1 ▸ hcMK_onE), hD']
            simp only [ofProjE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, one_ne_zero, ↓reduceDIte, div_one,
              JacobianDescent.constPoint]
            exact (castCurvePt_some (hQK_MK S.data.A) (hQK_MK S.data.B) _ _).symm
        have heq_pt : ofProjE (F := MK) (genCoord P) (hgen_onE P) +
            ofProjE (F := MK) cMK hcMK_onE = ofProjE (F := MK) (genCoord P') (hgen_onE P') := by
          rw [hgen_ofProjE P, hcMK_pt, hgen_ofProjE P', ← map_add]
          congr 1
          rw [map_sub]
          abel
        obtain ⟨hsp1, hsp2⟩ := (addLaw_complete S.hdisc (hgen_onE P) hcMK_onE (hgen_onE P')).mpr heq_pt
        have heval : ∀ j : Fin 3,
            MvPolynomial.aeval segreGen
              ((if flag then
                AddLaw2 S.data.A S.data.B (fun i => MvPolynomial.X (Function.update β P i))
                  (fun i => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                    (S.ptL P - S.ptL P') i))
                else
                AddLaw1 S.data.A S.data.B (fun i => MvPolynomial.X (Function.update β P i))
                  (fun i => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                    (S.ptL P - S.ptL P') i))) j) =
              tP ^ 2 *
                ((if flag then AddLaw2 S.data.A S.data.B (genCoord P) cMK
                  else AddLaw1 S.data.A S.data.B (genCoord P) cMK) j) := by
          intro j
          have hev_rat : ∀ r : ℚ,
              (MvPolynomial.aeval (R := S.L) segreGen).toRingHom
                (algebraMap ℚ (MvPolynomial S.Idx S.L) r) = algebraMap ℚ MK r := fun r => by
            change MvPolynomial.aeval segreGen (MvPolynomial.C (algebraMap ℚ S.L r)) = _
            rw [MvPolynomial.aeval_C, hQL_MK]
          cases flag
          · simp only [Bool.false_eq_true, ↓reduceIte]
            change (MvPolynomial.aeval (R := S.L) segreGen).toRingHom (AddLaw1 _ _ _ _ j) = _
            rw [map_addLaw1_ringHom _ hev_rat]
            have harg1 : (fun i => (MvPolynomial.aeval (R := S.L) segreGen).toRingHom
                (MvPolynomial.X (Function.update β P i))) =
                tP • genCoord P := funext fun i => by
              change MvPolynomial.aeval segreGen (MvPolynomial.X (Function.update β P i)) = _
              rw [MvPolynomial.aeval_X, hw_eq]; rfl
            have harg2 : (fun i => (MvPolynomial.aeval (R := S.L) segreGen).toRingHom
                (MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                  (S.ptL P - S.ptL P') i))) = (1 : MK) • cMK := funext fun i => by
              change MvPolynomial.aeval segreGen (MvPolynomial.C _) = _
              simp [cMK]
            rw [harg1, harg2, addLaw1_smul]
            simp
          · simp only [↓reduceIte]
            change (MvPolynomial.aeval (R := S.L) segreGen).toRingHom (AddLaw2 _ _ _ _ j) = _
            rw [map_addLaw2_ringHom _ hev_rat]
            have harg1 : (fun i => (MvPolynomial.aeval (R := S.L) segreGen).toRingHom
                (MvPolynomial.X (Function.update β P i))) =
                tP • genCoord P := funext fun i => by
              change MvPolynomial.aeval segreGen (MvPolynomial.X (Function.update β P i)) = _
              rw [MvPolynomial.aeval_X, hw_eq]; rfl
            have harg2 : (fun i => (MvPolynomial.aeval (R := S.L) segreGen).toRingHom
                (MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                  (S.ptL P - S.ptL P') i))) = (1 : MK) • cMK := funext fun i => by
              change MvPolynomial.aeval segreGen (MvPolynomial.C _) = _
              simp [cMK]
            rw [harg1, harg2, addLaw2_smul]
            simp
        have hsp : SameProj3
            (if flag then AddLaw2 S.data.A S.data.B (genCoord P) cMK
              else AddLaw1 S.data.A S.data.B (genCoord P) cMK) (genCoord P') := by
          cases flag
          · exact hsp1
          · exact hsp2
        fin_cases k
        · simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
            heval, hw_eq, sub_eq_zero]
          linear_combination tP ^ 2 * tP' * hsp.1
        · simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
            heval, hw_eq, sub_eq_zero]
          linear_combination tP ^ 2 * tP' * hsp.2.1
        · simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
            heval, hw_eq, sub_eq_zero]
          linear_combination tP ^ 2 * tP' * hsp.2.2
    intro g hg
    have hmap : ∀ p : MvPolynomial (Fin S.N) ℚ,
        MvPolynomial.aeval sMK (MvPolynomial.map (algebraMap ℚ S.L) p) =
          MvPolynomial.aeval sMK p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C r => simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, hQL_MK]
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X p' i ih => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, ih]
    rw [← hmap g]
    have hW_zero : ∀ p ∈ Submodule.span S.L {f : MvPolynomial (Fin S.N) S.L |
        ∃ (h : MvPolynomial S.Idx S.L) (τ : S.L ≃ₐ[ℚ] S.L),
          f = MvPolynomial.map τ.toRingHom (linSub S.M h) ∧
          ((∃ P α β, h = S.segreQuadPoly P α β) ∨
           (∃ P β, h = S.weierCubicPoly P β) ∨
           (∃ P P' β flag k, h = S.diffCubicPoly P P' β flag k))},
        MvPolynomial.aeval sMK p = 0 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨h, τ, rfl, hcase⟩ := hf
        let σ : K ≃ₐ[ℚ] K := τ.liftNormal K
        let ρ := liftGal S.data σ
        let σK : MK ≃+* MK := S.data.iso.symm.toRingEquiv.trans (ρ.toRingEquiv.trans S.data.iso.toRingEquiv)
        have hσK_const (c : K) : σK (algebraMap K MK c) = algebraMap K MK (σ c) := by
          change S.data.iso (ρ (S.data.iso.symm (algebraMap K MK c))) = _
          rw [AlgEquiv.commutes, JacobianDescent.galK_spec, galK_liftGal, AlgEquiv.commutes]
        have hσK_sMK : ∀ j : Fin S.N, σK (sMK j) = sMK j := fun j => by
          have hfix := (JacobianDescent.fixed_iff_general S.data.full_v (sM j)).mp (hsM_mem j) ρ
          have h1' := congrArg S.data.iso hfix
          simpa only [sM, σK, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
            S.data.iso.apply_symm_apply] using h1'
        have hmap_σK : ∀ q0 : MvPolynomial (Fin S.N) S.L,
            MvPolynomial.aeval sMK (MvPolynomial.map τ.toRingHom q0) = σK (MvPolynomial.aeval sMK q0) := by
          intro q0
          induction q0 using MvPolynomial.induction_on with
          | C c =>
            simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
            change algebraMap K MK (algebraMap S.L K (τ c)) = σK (algebraMap K MK (algebraMap S.L K c))
            rw [hσK_const, AlgEquiv.liftNormal_commutes]
          | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul_X q0 j ih => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, ih, hσK_sMK]
        rw [hmap_σK, aeval_linSub]
        have hMs : (fun α => ∑ j : Fin S.N, algebraMap S.L MK (S.M α j) * sMK j) = segreGen :=
          S.applyM_applyMinv segreGen
        rw [hMs, hseg_eqs h hcase, map_zero]
      | zero => exact map_zero _
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [MvPolynomial.smul_eq_C_mul, map_mul, ha, mul_zero]
    exact hW_zero _ (heqs_WAll g hg)
  have hsM_ne : ∃ j : Fin S.N, sM j ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsMK0 : sMK = 0 := funext fun j => by
      have := congrArg S.data.iso (h0 j)
      change sMK j = 0
      simpa only [sM, S.data.iso.apply_symm_apply, map_zero] using this
    have hseg0 : segreGen = 0 := by
      rw [← S.applyM_applyMinv segreGen]
      change S.applyM sMK = 0
      rw [hsMK0]
      funext α; simp [SegreSetup.applyM]
    have h1 : segreGen (fun _ => 2) = 1 := by simp [segreGen, genCoord]
    exact one_ne_zero (h1.symm.trans (congrFun hseg0 (fun _ => 2)))
  have hrep : ∀ j : Fin S.N, ∃ a b : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.aeval (R := ℚ) S.data.v b ≠ 0 ∧
      sM j = MvPolynomial.aeval (R := ℚ) S.data.v a / MvPolynomial.aeval (R := ℚ) S.data.v b := by
    intro j
    obtain ⟨a', b', heq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ S.data.v (sM j)).mp (hsM_mem j)
    by_cases hb0 : MvPolynomial.aeval (R := ℚ) S.data.v b' = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [heq, hb0, div_zero, map_zero, zero_div]
    · exact ⟨a', b', hb0, heq⟩
  let aP : Fin S.N → MvPolynomial (Fin 2) ℚ := fun j => (hrep j).choose
  let bP : Fin S.N → MvPolynomial (Fin 2) ℚ := fun j => (hrep j).choose_spec.choose
  have hbP_ne : ∀ j : Fin S.N, MvPolynomial.aeval (R := ℚ) S.data.v (bP j) ≠ 0 :=
    fun j => (hrep j).choose_spec.choose_spec.1
  have hab_eq : ∀ j : Fin S.N,
      sM j = MvPolynomial.aeval (R := ℚ) S.data.v (aP j) / MvPolynomial.aeval (R := ℚ) S.data.v (bP j) :=
    fun j => (hrep j).choose_spec.choose_spec.2
  let mapToC : Fin S.N → MvPolynomial (Fin 2) ℚ :=
    fun j => aP j * ∏ k ∈ Finset.univ.erase j, bP k
  let Dden : MvPolynomial (Fin 2) ℚ := ∏ k : Fin S.N, bP k
  have hDden_ne : MvPolynomial.aeval (R := ℚ) S.data.v Dden ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hbP_ne k
  have hmap_v : ∀ j : Fin S.N,
      MvPolynomial.aeval (R := ℚ) S.data.v (mapToC j) =
        MvPolynomial.aeval (R := ℚ) S.data.v Dden * sM j := by
    intro j
    dsimp only [mapToC, Dden]
    rw [map_mul, map_prod, map_prod, hab_eq j,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    field_simp [hbP_ne j]
  have hlz : MvPolynomial.aeval (R := ℚ) S.data.v (q l) = 0 :=
    (JacobianDescent.aeval_q_eq S.data.v l).trans S.data.aeval_zero
  refine ⟨mapToC, ?_, ?_⟩
  · intro u huq g hg
    obtain ⟨d, _, hghom⟩ := heqs_hom g hg
    let compG : MvPolynomial (Fin 2) ℚ := MvPolynomial.aeval mapToC g
    have hcomp_v : MvPolynomial.aeval (R := ℚ) S.data.v compG = 0 := by
      dsimp only [compG]
      rw [MvPolynomial.comp_aeval_apply]
      have hfn : (fun i => MvPolynomial.aeval (R := ℚ) S.data.v (mapToC i)) =
          MvPolynomial.aeval (R := ℚ) S.data.v Dden • sM := funext hmap_v
      change MvPolynomial.aeval (fun i => MvPolynomial.aeval (R := ℚ) S.data.v (mapToC i)) g = 0
      rw [hfn]
      have hsm : MvPolynomial.aeval (MvPolynomial.aeval (R := ℚ) S.data.v Dden • sM) g =
          (MvPolynomial.aeval (R := ℚ) S.data.v Dden) ^ d * MvPolynomial.aeval sM g :=
        aeval_smul_of_isHomogeneous hghom (MvPolynomial.aeval (R := ℚ) S.data.v Dden) sM
      rw [hsm]
      have hg_sM : MvPolynomial.aeval sM g = 0 := by
        apply S.data.iso.injective
        rw [map_zero]
        have hcomp_iso : ∀ p : MvPolynomial (Fin S.N) ℚ,
            S.data.iso (MvPolynomial.aeval sM p) = MvPolynomial.aeval sMK p := fun p => by
          induction p using MvPolynomial.induction_on with
          | C r =>
            simp only [MvPolynomial.aeval_C]
            have h1' : algebraMap ℚ S.data.M r = algebraMap K S.data.M (algebraMap ℚ K r) :=
              RingHom.congr_fun
                (Subsingleton.elim (algebraMap ℚ S.data.M)
                  ((algebraMap K S.data.M).comp (algebraMap ℚ K))) r
            rw [h1', AlgEquiv.commutes, hQK_MK]
          | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul_X g' i ih =>
            simp only [map_mul, MvPolynomial.aeval_X, ih, sM, S.data.iso.apply_symm_apply]
        rw [hcomp_iso g]
        exact hsMK_eqs g hg
      rw [hg_sM, mul_zero]
    have hdvd : q l ∣ compG := by
      apply JacobianDescent.dvd_q_of_aeval_zero h1.1 S.data.v hlz S.data.exists_trans
      exact hcomp_v
    obtain ⟨w, hw⟩ := hdvd
    have hev := congrArg (MvPolynomial.aeval u) hw
    rw [map_mul, huq, zero_mul] at hev
    dsimp only [compG] at hev
    rwa [MvPolynomial.comp_aeval_apply] at hev
  · obtain ⟨j₀, hj₀⟩ := hsM_ne
    have hnd : ¬ q l ∣ mapToC j₀ := by
      rintro ⟨w, hw⟩
      have hev := congrArg (MvPolynomial.aeval (R := ℚ) S.data.v) hw
      rw [hmap_v j₀, map_mul, hlz, zero_mul] at hev
      exact mul_ne_zero hDden_ne hj₀ hev
    have hirrK : Irreducible (MvPolynomial.map (algebraMap ℚ K) (q l)) := by
      unfold q
      rw [MvPolynomial.map_map,
        show (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K by ext; simp]
      exact h1.1
    have hndK : ¬ MvPolynomial.map (algebraMap ℚ K) (q l) ∣
        MvPolynomial.map (algebraMap ℚ K) (mapToC j₀) := fun h => hnd (dvd_of_map_dvd h)
    obtain ⟨u₀, u₁, hq0, hm0⟩ := exists_point_on_irred_ne_zero hirrK hndK
    rw [MvPolynomial.aeval_map_algebraMap] at hq0 hm0
    exact ⟨![u₀, u₁], hq0, j₀, hm0⟩

lemma SegreSetup.buildPhiPatches {l : T} (S : SegreSetup l) :
    ∃ phiPatches : List (Fin 3 → MvPolynomial (Fin S.N) ℚ),
      ∀ (Q : (shortEF K S.data.A S.data.B).toAffine.Point) (c : K), c ≠ 0 →
        (∀ p ∈ phiPatches, ∃ lam : K,
          (fun j : Fin 3 => MvPolynomial.aeval (c • S.psiPt Q) (p j)) =
            lam • toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.phiD Q)) ∧
        (∃ p ∈ phiPatches, ∃ j : Fin 3, MvPolynomial.aeval (c • S.psiPt Q) (p j) ≠ 0) := by
  have : FiniteDimensional ℚ S.L := S.hL_fin
  have : Normal ℚ S.L := S.hL_norm
  have : IsGalois ℚ S.L := S.hL_gal
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  let DList : List S.DSub := (Finset.univ : Finset S.DSub).toList
  have hDList_len : 0 < DList.length := by
    have : DList.length = S.data.D.card := by simp [DList]
    have := S.data.D_card
    omega
  cases hDL : DList with
  | nil => simp [hDL] at hDList_len
  | cons P0 rest =>
    have hsum_phiD : ∀ Q : (shortEF K S.data.A S.data.B).toAffine.Point,
        (Q - S.ptK P0) + (rest.map fun P : S.DSub => Q - S.ptK P).sum = S.phiD Q := by
      intro Q
      have h1 : (Q - S.ptK P0) + (rest.map fun P : S.DSub => Q - S.ptK P).sum =
          (DList.map fun P : S.DSub => Q - S.ptK P).sum := by
        rw [hDL, List.map_cons, List.sum_cons]
      rw [h1]
      dsimp only [SegreSetup.phiD, DList]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    let mkGen (α : S.Idx) (flags : Fin rest.length → Bool) : Fin 3 → MvPolynomial (Fin S.N) S.L :=
      let acc0 : Fin 3 → MvPolynomial S.Idx S.L := fun j => MvPolynomial.X (Function.update α P0 j)
      let xs : List (Bool × (Fin 3 → MvPolynomial S.Idx S.L)) :=
        List.ofFn fun i : Fin rest.length =>
          (flags i, fun j => MvPolynomial.X (Function.update α (rest[i.1]) j))
      let res : Fin 3 → MvPolynomial S.Idx S.L := foldAddRec S.data.A S.data.B xs acc0
      fun j => linSub S.M (res j)
    have hmkGen_eval : ∀ (Q : (shortEF K S.data.A S.data.B).toAffine.Point) (c : K)
        (α : S.Idx) (flags : Fin rest.length → Bool),
        ∃ lam : K,
          (fun j : Fin 3 => MvPolynomial.aeval (c • S.psiPt Q) (mkGen α flags j)) =
            lam • toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.phiD Q) := by
      intro Q c α flags
      let cP : S.DSub → K := fun P =>
        c * ∏ R ∈ Finset.univ.erase P,
          toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (α R)
      have hw : ∀ (P : S.DSub) (j : Fin 3),
          (c • S.segrePt Q) (Function.update α P j) =
            cP P * toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P) j := by
        intro P j
        simp only [Pi.smul_apply, smul_eq_mul, SegreSetup.segrePt, cP]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P), Function.update_self]
        have he : ∏ R ∈ Finset.univ.erase P,
            toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (Function.update α P j R) =
            ∏ R ∈ Finset.univ.erase P,
              toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (α R) :=
          Finset.prod_congr rfl fun R hR => by rw [Function.update_of_ne (Finset.mem_erase.mp hR).1]
        rw [he]; ring
      have hev : (fun j : Fin 3 => MvPolynomial.aeval (c • S.psiPt Q) (mkGen α flags j)) =
          foldAddRec S.data.A S.data.B
            ((List.ofFn fun i : Fin rest.length => (flags i, (Q - S.ptK (rest[i.1]), cP (rest[i.1])))).map
              fun p => (p.1, p.2.2 • toProjE p.2.1))
            (cP P0 • toProjE (Q - S.ptK P0)) := by
        have hM : (fun γ => ∑ k : Fin S.N, algebraMap S.L K (S.M γ k) * (c • S.psiPt Q) k) =
            c • S.segrePt Q := by
          change S.applyM (c • S.psiPt Q) = _
          rw [S.applyM_smul, S.applyM_psiPt]
        have h1 : (fun j : Fin 3 => MvPolynomial.aeval (c • S.psiPt Q) (mkGen α flags j)) =
            fun j : Fin 3 => MvPolynomial.aeval (R := S.L) (c • S.segrePt Q)
              (foldAddRec S.data.A S.data.B
                (List.ofFn fun i : Fin rest.length =>
                  (flags i, fun j => MvPolynomial.X (Function.update α (rest[i.1]) j)))
                (fun j => MvPolynomial.X (Function.update α P0 j)) j) := by
          funext j
          dsimp only [mkGen]
          rw [aeval_linSub, hM]
        rw [h1, map_foldAddRec (MvPolynomial.aeval (R := S.L) (c • S.segrePt Q))]
        congr 1
        · rw [List.map_ofFn, List.map_ofFn]
          congr 1
          funext i
          refine Prod.ext rfl ?_
          funext j
          dsimp only [Function.comp_apply]
          rw [MvPolynomial.aeval_X]
          exact hw (rest[i.1]) j
        · funext j
          rw [MvPolynomial.aeval_X]
          exact hw P0 j
      rw [hev]
      obtain ⟨lam, hlam⟩ := foldAddRec_scalar_K S.hdisc
        (List.ofFn fun i : Fin rest.length => (flags i, (Q - S.ptK (rest[i.1]), cP (rest[i.1]))))
        (Q - S.ptK P0) (cP P0)
      refine ⟨lam, ?_⟩
      rw [hlam, ← hsum_phiD Q]
      congr 3
      rw [List.map_ofFn]
      congr 1
      apply List.ext_getElem <;> simp
    have hmkGen_nz : ∀ (Q : (shortEF K S.data.A S.data.B).toAffine.Point) (c : K), c ≠ 0 →
        ∃ (α : S.Idx) (flags : Fin rest.length → Bool) (j : Fin 3),
          MvPolynomial.aeval (c • S.psiPt Q) (mkGen α flags j) ≠ 0 := by
      intro Q c hc
      obtain ⟨α, hα⟩ := S.segrePt_ne_zero Q
      let cP : S.DSub → K := fun P =>
        c * ∏ R ∈ Finset.univ.erase P,
          toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (α R)
      have hcP_ne : ∀ P : S.DSub, cP P ≠ 0 := fun P =>
        mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun R _ => fun hz =>
          hα (Finset.prod_eq_zero (Finset.mem_univ R) hz))
      let ps : List ((shortEF K S.data.A S.data.B).toAffine.Point × K) :=
        rest.map fun P => (Q - S.ptK P, cP P)
      have hps : ∀ p ∈ ps, p.2 ≠ 0 := by
        intro p hp
        obtain ⟨P, _, rfl⟩ := List.mem_map.mp hp
        exact hcP_ne P
      obtain ⟨flags', lam, hlam_ne, hlam⟩ :=
        foldAddRec_exists_ne_zero_K S.hdisc ps hps (Q - S.ptK P0) (hcP_ne P0)
      have hlen : ps.length = rest.length := by simp [ps]
      let flags : Fin rest.length → Bool := fun i => flags' ⟨i.1, hlen.symm ▸ i.2⟩
      have hw : ∀ (P : S.DSub) (j : Fin 3),
          (c • S.segrePt Q) (Function.update α P j) =
            cP P * toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P) j := by
        intro P j
        simp only [Pi.smul_apply, smul_eq_mul, SegreSetup.segrePt, cP]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P), Function.update_self]
        have he : ∏ R ∈ Finset.univ.erase P,
            toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (Function.update α P j R) =
            ∏ R ∈ Finset.univ.erase P,
              toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (α R) :=
          Finset.prod_congr rfl fun R hR => by rw [Function.update_of_ne (Finset.mem_erase.mp hR).1]
        rw [he]; ring
      have hev : (fun j : Fin 3 => MvPolynomial.aeval (c • S.psiPt Q) (mkGen α flags j)) =
          lam • toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.phiD Q) := by
        have hM : (fun γ => ∑ k : Fin S.N, algebraMap S.L K (S.M γ k) * (c • S.psiPt Q) k) =
            c • S.segrePt Q := by
          change S.applyM (c • S.psiPt Q) = _
          rw [S.applyM_smul, S.applyM_psiPt]
        have h1 : (fun j : Fin 3 => MvPolynomial.aeval (c • S.psiPt Q) (mkGen α flags j)) =
            fun j : Fin 3 => MvPolynomial.aeval (R := S.L) (c • S.segrePt Q)
              (foldAddRec S.data.A S.data.B
                (List.ofFn fun i : Fin rest.length =>
                  (flags i, fun j => MvPolynomial.X (Function.update α (rest[i.1]) j)))
                (fun j => MvPolynomial.X (Function.update α P0 j)) j) := by
          funext j
          dsimp only [mkGen]
          rw [aeval_linSub, hM]
        rw [h1, map_foldAddRec (MvPolynomial.aeval (R := S.L) (c • S.segrePt Q))]
        have hlist_eq : (List.ofFn fun i : Fin rest.length =>
            (flags i, fun j => MvPolynomial.aeval (R := S.L) (c • S.segrePt Q)
              (MvPolynomial.X (Function.update α (rest[i.1]) j)))) =
            List.ofFn fun i : Fin ps.length => (flags' i, (ps[i.1]).2 • toProjE (ps[i.1]).1) := by
          apply List.ext_getElem
          · simp [ps]
          · intro n hn1 hn2
            simp only [List.getElem_ofFn, flags, ps, List.getElem_map]
            refine Prod.ext rfl ?_
            funext j
            dsimp only
            rw [MvPolynomial.aeval_X]
            exact hw (rest[n]'(by simpa using hn1)) j
        have hacc_eq : (fun j => MvPolynomial.aeval (R := S.L) (c • S.segrePt Q)
            (MvPolynomial.X (Function.update α P0 j))) = cP P0 • toProjE (Q - S.ptK P0) :=
          funext fun j => by rw [MvPolynomial.aeval_X]; exact hw P0 j
        rw [List.map_ofFn]
        change foldAddRec S.data.A S.data.B
            (List.ofFn fun i : Fin rest.length =>
              (flags i, fun j => MvPolynomial.aeval (R := S.L) (c • S.segrePt Q)
                (MvPolynomial.X (Function.update α (rest[i.1]) j)))) _ = _
        rw [hlist_eq, hacc_eq, hlam, ← hsum_phiD Q]
        congr 3
        simp [ps]
        rfl
      have hexj : ∃ j : Fin 3, toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.phiD Q) j ≠ 0 := by
        rcases (onE_toProjE (S.phiD Q)).1 with h0 | h1 | h2
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      obtain ⟨j, hj⟩ := hexj
      refine ⟨α, flags, j, ?_⟩
      rw [congrFun hev j]
      exact mul_ne_zero hlam_ne hj
    let SPhi : Finset (Fin 3 → MvPolynomial (Fin S.N) S.L) :=
      Finset.univ.image (fun t : S.Idx × (Fin rest.length → Bool) => mkGen t.1 t.2)
    obtain ⟨phiPatches, hphi_mem, hphi_span⟩ := mvpoly_tuple_descent SPhi
    refine ⟨phiPatches, fun Q c hc => ⟨?_, ?_⟩⟩
    · intro p hp
      have hW := hphi_mem p hp
      have hev_W : ∀ g ∈ Submodule.span S.L {g : Fin 3 → MvPolynomial (Fin S.N) S.L |
          ∃ f ∈ SPhi, ∃ τ : S.L ≃ₐ[ℚ] S.L, g = fun j => MvPolynomial.map τ.toRingHom (f j)},
          ∃ lam : K, (fun j : Fin 3 => MvPolynomial.aeval (c • S.psiPt Q) (g j)) =
            lam • toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.phiD Q) := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨f, hf, τ, rfl⟩ := hg
          obtain ⟨⟨α, flags⟩, _, rfl⟩ := Finset.mem_image.mp hf
          let σ : K ≃ₐ[ℚ] K := τ.liftNormal K
          have hστ : ∀ a : S.L, σ (a : K) = (τ a : K) := fun a =>
            AlgEquiv.liftNormal_commutes τ K a
          obtain ⟨lam', hlam'⟩ := hmkGen_eval (S.galActK σ.symm Q) (σ.symm c) α flags
          refine ⟨σ lam', ?_⟩
          funext j
          rw [aeval_map_gal_K τ σ hστ]
          have hy_conj : (fun i => σ.symm ((c • S.psiPt Q) i)) =
              σ.symm c • S.psiPt (S.galActK σ.symm Q) := by
            funext i
            simp only [Pi.smul_apply, smul_eq_mul, map_mul]
            congr 1
            exact congrFun (S.gal_psiPt σ.symm Q) i
          rw [hy_conj, congrFun hlam' j]
          simp only [Pi.smul_apply, smul_eq_mul, map_mul]
          rw [S.gal_toProjE σ, S.gal_phiD σ, S.galActK_trans, AlgEquiv.symm_trans_self, S.galActK_refl]
        | zero => exact ⟨0, by funext j; simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨la, hla⟩ := ha
          obtain ⟨lb, hlb⟩ := hb
          refine ⟨la + lb, ?_⟩
          funext j
          simp only [Pi.add_apply, map_add, congrFun hla j, congrFun hlb j, Pi.smul_apply,
            smul_eq_mul]
          ring
        | smul r a _ ha =>
          obtain ⟨la, hla⟩ := ha
          refine ⟨(r : K) * la, ?_⟩
          funext j
          simp only [Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C,
            congrFun hla j, smul_eq_mul]
          change (r : K) * (la * _) = _
          ring
      obtain ⟨lam, hlam⟩ := hev_W _ hW
      refine ⟨lam, ?_⟩
      funext j
      have hmap := MvPolynomial.aeval_map_algebraMap (R := ℚ) (A := S.L) (B := K) (c • S.psiPt Q) (p j)
      rw [← hmap]
      exact congrFun hlam j
    · by_contra hnone
      push Not at hnone
      obtain ⟨α, flags, j₀, hj₀⟩ := hmkGen_nz Q c hc
      have hsp := hphi_span (mkGen α flags)
        (Finset.mem_image.mpr ⟨(α, flags), Finset.mem_univ _, rfl⟩)
      have hzero : ∀ g ∈ Submodule.span S.L {g : Fin 3 → MvPolynomial (Fin S.N) S.L |
          ∃ p ∈ phiPatches, g = fun j => MvPolynomial.map (algebraMap ℚ S.L) (p j)},
          MvPolynomial.aeval (c • S.psiPt Q) (g j₀) = 0 := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨p, hp, rfl⟩ := hg
          rw [MvPolynomial.aeval_map_algebraMap]
          exact hnone p hp j₀
        | zero => simp
        | add a b _ _ ha hb => simp [ha, hb]
        | smul r a _ ha => simp [MvPolynomial.smul_eq_C_mul, ha]
      exact hj₀ (hzero _ hsp)

lemma SegreSetup.buildActPatches {l : T} (S : SegreSetup l)
    [(shortEF K S.data.A S.data.B).IsElliptic] :
    ∃ actPatches : List (Fin S.N → MvPolynomial (Fin (3 + S.N)) ℚ),
      ∀ (e : Fin 3 → K) (he : OnE S.data.A S.data.B e)
        (Q : (shortEF K S.data.A S.data.B).toAffine.Point) (c : K), c ≠ 0 →
        (∀ h ∈ actPatches, ∃ lam : K,
          (fun i : Fin S.N => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (h i)) =
            lam • S.psiPt (Q + ofProjE e he)) ∧
        (∃ h ∈ actPatches, ∃ i : Fin S.N,
          MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (h i) ≠ 0) := by
  have : FiniteDimensional ℚ S.L := S.hL_fin
  have : Normal ℚ S.L := S.hL_norm
  have : IsGalois ℚ S.L := S.hL_gal
  let eVar : Fin 3 → MvPolynomial (Fin (3 + S.N)) S.L := fun j => MvPolynomial.X (Fin.castAdd S.N j)
  let yVar : Fin S.N → MvPolynomial (Fin (3 + S.N)) S.L := fun k => MvPolynomial.X (Fin.natAdd 3 k)
  let zExpr : S.Idx → MvPolynomial (Fin (3 + S.N)) S.L :=
    fun γ => ∑ k : Fin S.N, MvPolynomial.C (S.M γ k) * yVar k
  let mkAct (α : S.Idx) (b : S.DSub → Bool) : Fin S.N → MvPolynomial (Fin (3 + S.N)) S.L :=
    let uP (P : S.DSub) : Fin 3 → MvPolynomial (Fin (3 + S.N)) S.L :=
      let wP : Fin 3 → MvPolynomial (Fin (3 + S.N)) S.L := fun j => zExpr (Function.update α P j)
      if b P then AddLaw2 S.data.A S.data.B wP eVar else AddLaw1 S.data.A S.data.B wP eVar
    let H : S.Idx → MvPolynomial (Fin (3 + S.N)) S.L := fun γ => ∏ P : S.DSub, uP P (γ P)
    fun k => ∑ γ : S.Idx, MvPolynomial.C (S.Minv k γ) * H γ
  have hmkAct_eval : ∀ (e : Fin 3 → K) (he : OnE S.data.A S.data.B e)
      (Q : (shortEF K S.data.A S.data.B).toAffine.Point) (c : K)
      (α : S.Idx) (b : S.DSub → Bool),
      ∃ lam : K,
        (fun i : Fin S.N => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (mkAct α b i)) =
          lam • S.psiPt (Q + ofProjE e he) := by
    intro e he Q c α b
    obtain ⟨ce, _, hce⟩ := exists_scale_toProjE e he
    let gPt := ofProjE e he
    let cP : S.DSub → K := fun P =>
      c * ∏ R ∈ Finset.univ.erase P,
        toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (α R)
    have hz_ev : ∀ γ : S.Idx,
        MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (zExpr γ) = (c • S.segrePt Q) γ := by
      intro γ
      simp only [zExpr, yVar, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Fin.append_right]
      exact congrFun ((S.applyM_smul c (S.psiPt Q)).trans (by rw [S.applyM_psiPt])) γ
    have hw_ev : ∀ (P : S.DSub) (j : Fin 3),
        MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (zExpr (Function.update α P j)) =
          cP P * toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P) j := by
      intro P j
      rw [hz_ev]
      simp only [Pi.smul_apply, smul_eq_mul, SegreSetup.segrePt, cP]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P), Function.update_self]
      have he' : ∏ R ∈ Finset.univ.erase P,
          toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (Function.update α P j R) =
          ∏ R ∈ Finset.univ.erase P,
            toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (α R) :=
        Finset.prod_congr rfl fun R hR => by rw [Function.update_of_ne (Finset.mem_erase.mp hR).1]
      rw [he']; ring
    have hu_ev : ∀ P : S.DSub, ∃ μ : K, ∀ j : Fin 3,
        MvPolynomial.aeval (Fin.append e (c • S.psiPt Q))
          ((if b P then AddLaw2 S.data.A S.data.B (fun i => zExpr (Function.update α P i)) eVar
            else AddLaw1 S.data.A S.data.B (fun i => zExpr (Function.update α P i)) eVar) j) =
          μ * toProjE (F := K) (A := S.data.A) (B := S.data.B) ((Q + gPt) - S.ptK P) j := by
      intro P
      obtain ⟨l₁, l₂, _, hL1, hL2⟩ := addLaw_toProjE_K S.hdisc (Q - S.ptK P) gPt
      have hQeq : (Q - S.ptK P) + gPt = (Q + gPt) - S.ptK P := by abel
      rw [hQeq] at hL1 hL2
      refine ⟨cP P ^ 2 * ce ^ 2 * (if b P then l₂ else l₁), fun j => ?_⟩
      cases hbP : b P
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [map_addLaw1 (MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)))]
        have harg1 : (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q))
            (zExpr (Function.update α P i))) = cP P • toProjE (Q - S.ptK P) := funext (hw_ev P)
        have harg2 : (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (eVar i)) =
            ce • toProjE gPt := funext fun i => by
          simp only [eVar, MvPolynomial.aeval_X, Fin.append_left]
          exact congrFun hce i
        rw [harg1, harg2, addLaw1_smul, hL1, smul_smul]
        rfl
      · simp only [↓reduceIte]
        rw [map_addLaw2 (MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)))]
        have harg1 : (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q))
            (zExpr (Function.update α P i))) = cP P • toProjE (Q - S.ptK P) := funext (hw_ev P)
        have harg2 : (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (eVar i)) =
            ce • toProjE gPt := funext fun i => by
          simp only [eVar, MvPolynomial.aeval_X, Fin.append_left]
          exact congrFun hce i
        rw [harg1, harg2, addLaw2_smul, hL2, smul_smul]
        rfl
    let μ : S.DSub → K := fun P => (hu_ev P).choose
    refine ⟨∏ P : S.DSub, μ P, ?_⟩
    funext i
    simp only [mkAct, map_sum, map_mul, map_prod, MvPolynomial.aeval_C, Pi.smul_apply, smul_eq_mul]
    change ∑ γ : S.Idx, algebraMap S.L K (S.Minv i γ) * _ =
      (∏ P : S.DSub, μ P) * ∑ γ : S.Idx, algebraMap S.L K (S.Minv i γ) *
        ∏ P : S.DSub, toProjE (F := K) (A := S.data.A) (B := S.data.B) ((Q + gPt) - S.ptK P) (γ P)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hprod : (∏ P : S.DSub, MvPolynomial.aeval (Fin.append e (c • S.psiPt Q))
        ((if b P then AddLaw2 S.data.A S.data.B (fun j => zExpr (Function.update α P j)) eVar
          else AddLaw1 S.data.A S.data.B (fun j => zExpr (Function.update α P j)) eVar) (γ P))) =
        (∏ P : S.DSub, μ P) *
          ∏ P : S.DSub, toProjE (F := K) (A := S.data.A) (B := S.data.B) ((Q + gPt) - S.ptK P) (γ P) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun P _ => (hu_ev P).choose_spec (γ P)
    rw [hprod]
    ring
  have hmkAct_nz : ∀ (e : Fin 3 → K) (he : OnE S.data.A S.data.B e)
      (Q : (shortEF K S.data.A S.data.B).toAffine.Point) (c : K), c ≠ 0 →
      ∃ (α : S.Idx) (b : S.DSub → Bool) (i : Fin S.N),
        MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (mkAct α b i) ≠ 0 := by
    intro e he Q c hc
    obtain ⟨ce, hce_ne, hce⟩ := exists_scale_toProjE e he
    let gPt := ofProjE e he
    obtain ⟨α, hα⟩ := S.segrePt_ne_zero Q
    let cP : S.DSub → K := fun P =>
      c * ∏ R ∈ Finset.univ.erase P,
        toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (α R)
    have hcP_ne : ∀ P : S.DSub, cP P ≠ 0 := fun P =>
      mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun R _ => fun hz =>
        hα (Finset.prod_eq_zero (Finset.mem_univ R) hz))
    have hz_ev : ∀ γ : S.Idx,
        MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (zExpr γ) = (c • S.segrePt Q) γ := by
      intro γ
      simp only [zExpr, yVar, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Fin.append_right]
      exact congrFun ((S.applyM_smul c (S.psiPt Q)).trans (by rw [S.applyM_psiPt])) γ
    have hw_ev : ∀ (P : S.DSub) (j : Fin 3),
        MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (zExpr (Function.update α P j)) =
          cP P * toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P) j := by
      intro P j
      rw [hz_ev]
      simp only [Pi.smul_apply, smul_eq_mul, SegreSetup.segrePt, cP]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P), Function.update_self]
      have he' : ∏ R ∈ Finset.univ.erase P,
          toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (Function.update α P j R) =
          ∏ R ∈ Finset.univ.erase P,
            toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK R) (α R) :=
        Finset.prod_congr rfl fun R hR => by rw [Function.update_of_ne (Finset.mem_erase.mp hR).1]
      rw [he']; ring
    have hex_b : ∀ P : S.DSub, ∃ (flag : Bool) (μ : K), μ ≠ 0 ∧ ∀ j : Fin 3,
        MvPolynomial.aeval (Fin.append e (c • S.psiPt Q))
          ((if flag then AddLaw2 S.data.A S.data.B (fun i => zExpr (Function.update α P i)) eVar
            else AddLaw1 S.data.A S.data.B (fun i => zExpr (Function.update α P i)) eVar) j) =
          μ * toProjE (F := K) (A := S.data.A) (B := S.data.B) ((Q + gPt) - S.ptK P) j := by
      intro P
      obtain ⟨l₁, l₂, hl12, hL1, hL2⟩ := addLaw_toProjE_K S.hdisc (Q - S.ptK P) gPt
      have hQeq : (Q - S.ptK P) + gPt = (Q + gPt) - S.ptK P := by abel
      rw [hQeq] at hL1 hL2
      rcases hl12 with h1 | h2
      · refine ⟨false, cP P ^ 2 * ce ^ 2 * l₁,
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hcP_ne P)) (pow_ne_zero 2 hce_ne)) h1, fun j => ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [map_addLaw1 (MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)))]
        have harg1 : (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q))
            (zExpr (Function.update α P i))) = cP P • toProjE (Q - S.ptK P) := funext (hw_ev P)
        have harg2 : (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (eVar i)) =
            ce • toProjE gPt := funext fun i => by
          simp only [eVar, MvPolynomial.aeval_X, Fin.append_left]; exact congrFun hce i
        rw [harg1, harg2, addLaw1_smul, hL1, smul_smul]; rfl
      · refine ⟨true, cP P ^ 2 * ce ^ 2 * l₂,
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hcP_ne P)) (pow_ne_zero 2 hce_ne)) h2, fun j => ?_⟩
        simp only [↓reduceIte]
        rw [map_addLaw2 (MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)))]
        have harg1 : (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q))
            (zExpr (Function.update α P i))) = cP P • toProjE (Q - S.ptK P) := funext (hw_ev P)
        have harg2 : (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (eVar i)) =
            ce • toProjE gPt := funext fun i => by
          simp only [eVar, MvPolynomial.aeval_X, Fin.append_left]; exact congrFun hce i
        rw [harg1, harg2, addLaw2_smul, hL2, smul_smul]; rfl
    let b : S.DSub → Bool := fun P => (hex_b P).choose
    let μ : S.DSub → K := fun P => (hex_b P).choose_spec.choose
    have hμ_ne : ∏ P : S.DSub, μ P ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun P _ => (hex_b P).choose_spec.choose_spec.1
    obtain ⟨i₀, hi₀⟩ := S.psiPt_ne_zero (Q + gPt)
    refine ⟨α, b, i₀, ?_⟩
    have hev : MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (mkAct α b i₀) =
        (∏ P : S.DSub, μ P) * S.psiPt (Q + gPt) i₀ := by
      simp only [mkAct, map_sum, map_mul, map_prod, MvPolynomial.aeval_C]
      change ∑ γ : S.Idx, algebraMap S.L K (S.Minv i₀ γ) * _ =
        (∏ P : S.DSub, μ P) * ∑ γ : S.Idx, algebraMap S.L K (S.Minv i₀ γ) *
          ∏ P : S.DSub, toProjE (F := K) (A := S.data.A) (B := S.data.B) ((Q + gPt) - S.ptK P) (γ P)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hprod : (∏ P : S.DSub, MvPolynomial.aeval (Fin.append e (c • S.psiPt Q))
          ((if b P then AddLaw2 S.data.A S.data.B (fun j => zExpr (Function.update α P j)) eVar
            else AddLaw1 S.data.A S.data.B (fun j => zExpr (Function.update α P j)) eVar) (γ P))) =
          (∏ P : S.DSub, μ P) *
            ∏ P : S.DSub, toProjE (F := K) (A := S.data.A) (B := S.data.B) ((Q + gPt) - S.ptK P) (γ P) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun P _ => (hex_b P).choose_spec.choose_spec.2 (γ P)
      rw [hprod]; ring
    rw [hev]
    exact mul_ne_zero hμ_ne hi₀
  let SAct : Finset (Fin S.N → MvPolynomial (Fin (3 + S.N)) S.L) :=
    Finset.univ.image (fun t : S.Idx × (S.DSub → Bool) => mkAct t.1 t.2)
  obtain ⟨actPatches, hact_mem, hact_span⟩ := mvpoly_tuple_descent SAct
  refine ⟨actPatches, fun e he Q c hc => ⟨?_, ?_⟩⟩
  · intro h hh
    have hW := hact_mem h hh
    have hev_W : ∀ g ∈ Submodule.span S.L {g : Fin S.N → MvPolynomial (Fin (3 + S.N)) S.L |
        ∃ f ∈ SAct, ∃ τ : S.L ≃ₐ[ℚ] S.L, g = fun i => MvPolynomial.map τ.toRingHom (f i)},
        ∃ lam : K, (fun i : Fin S.N => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (g i)) =
          lam • S.psiPt (Q + ofProjE e he) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨f, hf, τ, rfl⟩ := hg
        obtain ⟨⟨α, b⟩, _, rfl⟩ := Finset.mem_image.mp hf
        let σ : K ≃ₐ[ℚ] K := τ.liftNormal K
        have hστ : ∀ a : S.L, σ (a : K) = (τ a : K) := fun a =>
          AlgEquiv.liftNormal_commutes τ K a
        let e' : Fin 3 → K := fun j => σ.symm (e j)
        have he' : OnE S.data.A S.data.B e' := by
          refine ⟨?_, ?_⟩
          · rcases he.1 with h0 | h1 | h2
            · exact Or.inl ((map_ne_zero σ.symm).mpr h0)
            · exact Or.inr (Or.inl ((map_ne_zero σ.symm).mpr h1))
            · exact Or.inr (Or.inr ((map_ne_zero σ.symm).mpr h2))
          · have h2 := congrArg σ.symm he.2
            simpa only [e', map_mul, map_pow, map_add, AlgEquiv.commutes] using h2
        have hg'_eq : ofProjE (F := K) e' he' = S.galPtK σ.symm (ofProjE (F := K) e he) := by
          obtain ⟨ce, hce_ne, hce⟩ := exists_scale_toProjE e he
          have he'_sc : e' = σ.symm ce • toProjE (S.galPtK σ.symm (ofProjE (F := K) e he)) := by
            funext j
            simp only [e', Pi.smul_apply, smul_eq_mul]
            rw [congrFun hce j]
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, S.gal_toProjE]
          rw [ofProjE_congr he'_sc he' (he'_sc ▸ he'),
            ofProjE_smul ((map_ne_zero σ.symm).mpr hce_ne) (onE_toProjE _), ofProjE_toProjE]
        obtain ⟨lam', hlam'⟩ := hmkAct_eval e' he' (S.galActK σ.symm Q) (σ.symm c) α b
        refine ⟨σ lam', ?_⟩
        funext i
        rw [aeval_map_gal_K τ σ hστ]
        have happ : (fun k : Fin (3 + S.N) => σ.symm (Fin.append e (c • S.psiPt Q) k)) =
            Fin.append e' (σ.symm c • S.psiPt (S.galActK σ.symm Q)) := by
          funext k
          refine Fin.addCases (fun j => ?_) (fun j => ?_) k
          · simp [e', Fin.append_left]
          · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, map_mul]
            congr 1
            exact congrFun (S.gal_psiPt σ.symm Q) j
        rw [happ, congrFun hlam' i]
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        rw [hg'_eq, ← S.galActK_add σ.symm Q (ofProjE e he), congrFun (S.gal_psiPt σ _) i,
          S.galActK_trans, AlgEquiv.symm_trans_self, S.galActK_refl]
      | zero => exact ⟨0, by funext i; simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨la, hla⟩ := ha
        obtain ⟨lb, hlb⟩ := hb
        refine ⟨la + lb, ?_⟩
        funext i
        simp only [Pi.add_apply, map_add, congrFun hla i, congrFun hlb i, Pi.smul_apply, smul_eq_mul]
        ring
      | smul r a _ ha =>
        obtain ⟨la, hla⟩ := ha
        refine ⟨(r : K) * la, ?_⟩
        funext i
        simp only [Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C,
          congrFun hla i, smul_eq_mul]
        change (r : K) * (la * _) = _
        ring
    obtain ⟨lam, hlam⟩ := hev_W _ hW
    refine ⟨lam, ?_⟩
    funext i
    have hmap := MvPolynomial.aeval_map_algebraMap (R := ℚ) (A := S.L) (B := K)
      (Fin.append e (c • S.psiPt Q)) (h i)
    rw [← hmap]
    exact congrFun hlam i
  · by_contra hnone
    push Not at hnone
    obtain ⟨α, b, i₀, hi₀⟩ := hmkAct_nz e he Q c hc
    have hsp := hact_span (mkAct α b)
      (Finset.mem_image.mpr ⟨(α, b), Finset.mem_univ _, rfl⟩)
    have hzero : ∀ g ∈ Submodule.span S.L {g : Fin S.N → MvPolynomial (Fin (3 + S.N)) S.L |
        ∃ h ∈ actPatches, g = fun i => MvPolynomial.map (algebraMap ℚ S.L) (h i)},
        MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (g i₀) = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨h, hh, rfl⟩ := hg
        rw [MvPolynomial.aeval_map_algebraMap]
        exact hnone h hh i₀
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul r a _ ha => simp [MvPolynomial.smul_eq_C_mul, ha]
    exact hi₀ (hzero _ hsp)

theorem exists_noBSpec_of_pos_rank {l : T} (h1 : one l)
    (data : JacobianDescent.JacobianData l)
    (hfin : (Z l).Finite)
    (hpos : 0 < Module.finrank ℤ (shortE data.A data.B).toAffine.Point) :
    NoBSpec l := by
  obtain ⟨S, hSdata⟩ := exists_segreSetup data
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  obtain ⟨eqs, heqs_hom, heqs_iff, heqs_WAll⟩ := S.buildEqs
  obtain ⟨mapToC, hmap_lands, hmap_ne⟩ := S.buildMapToC h1 eqs heqs_hom heqs_WAll
  obtain ⟨phiPatches, hphi⟩ := S.buildPhiPatches
  obtain ⟨actPatches, hact⟩ := S.buildActPatches
  have hposS : 0 < Module.finrank ℤ (shortE S.data.A S.data.B).toAffine.Point := hSdata.symm ▸ hpos
  have hno_fix := no_galAct_fixed_of_finite_pos_rank S.data hfin hposS
  have hm_ge : 1 ≤ S.data.D.card := by have := S.data.D_card; omega
  refine ⟨{
    A := S.data.A
    B := S.data.B
    m := S.data.D.card
    N := S.N
    isElliptic := S.data.isElliptic
    hm := hm_ge
    hN := S.hN
    eqs := eqs
    mapToC := mapToC
    phiPatches := phiPatches
    actPatches := actPatches
    scale_eqs := fun t z _ _ hze g hg => by
      obtain ⟨d, _, hghom⟩ := heqs_hom g hg
      rw [aeval_smul_of_isHomogeneous hghom t z, hze g hg, mul_zero]
    map_lands := hmap_lands
    map_nonempty := hmap_ne
    phi_cover := fun z hnz hze => by
      obtain ⟨Q, c, hc, rfl⟩ := (heqs_iff z hnz).mp hze
      exact (hphi Q c hc).2
    phi_target := fun z hnz hze p hp => by
      obtain ⟨Q, c, hc, rfl⟩ := (heqs_iff z hnz).mp hze
      obtain ⟨lam, hlam⟩ := (hphi Q c hc).1 p hp
      have h0 := congrFun hlam 0
      have h1' := congrFun hlam 1
      have h2 := congrFun hlam 2
      simp only [Pi.smul_apply, smul_eq_mul] at h0 h1' h2
      rw [h0, h1', h2]
      have hon := (onE_toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.phiD Q)).2
      linear_combination lam ^ 3 * hon
    phi_compat := fun t z ht hnz hze p₁ hp₁ p₂ hp₂ => by
      obtain ⟨Q, c, hc, rfl⟩ := (heqs_iff z hnz).mp hze
      obtain ⟨l₁, hl₁⟩ := (hphi Q c hc).1 p₁ hp₁
      obtain ⟨l₂, hl₂⟩ := (hphi Q (t * c) (mul_ne_zero ht hc)).1 p₂ hp₂
      have htz : t • (c • S.psiPt Q) = (t * c) • S.psiPt Q := smul_smul t c _
      rw [hl₁, htz, hl₂]
      exact sameProj3_smul_left l₁ _ _ (sameProj3_symm (sameProj3_smul_left l₂ _ _ (sameProj3_refl _)))
    act_cover := fun e z he hnz hze => by
      obtain ⟨Q, c, hc, rfl⟩ := (heqs_iff z hnz).mp hze
      exact (hact e he Q c hc).2
    act_target := fun e z he hnz hze h hh g hg => by
      obtain ⟨Q, c, hc, rfl⟩ := (heqs_iff z hnz).mp hze
      obtain ⟨lam, hlam⟩ := (hact e he Q c hc).1 h hh
      rw [hlam]
      by_cases hl0 : lam = 0
      · subst hl0
        obtain ⟨d, hd, hghom⟩ := heqs_hom g hg
        rw [aeval_smul_of_isHomogeneous hghom (0 : K) (S.psiPt (Q + ofProjE e he)),
          zero_pow (by omega : d ≠ 0), zero_mul]
      · exact (heqs_iff _ (by
          obtain ⟨i, hi⟩ := S.psiPt_ne_zero (Q + ofProjE e he)
          exact ⟨i, mul_ne_zero hl0 hi⟩)).mpr ⟨Q + ofProjE e he, lam, hl0, rfl⟩ g hg
    act_equiv := fun {instDec} p₁ hp₁ h hh p₂ hp₂ e z he hnz hze hp₁_on hh_nz hp₂_on => by
      have hd : instDec = Classical.decEq K := Subsingleton.elim _ _
      subst hd
      obtain ⟨Q, c, hc, rfl⟩ := (heqs_iff z hnz).mp hze
      obtain ⟨l₁, hl₁⟩ := (hphi Q c hc).1 p₁ hp₁
      have hl₁_ne : l₁ ≠ 0 := by
        intro hl0
        rw [hl0, zero_smul] at hl₁
        rcases hp₁_on.1 with h0 | h1' | h2
        · exact h0 (congrFun hl₁ 0)
        · exact h1' (congrFun hl₁ 1)
        · exact h2 (congrFun hl₁ 2)
      obtain ⟨lh, hlh⟩ := (hact e he Q c hc).1 h hh
      have hlh_ne : lh ≠ 0 := by
        intro hl0
        rw [hl0, zero_smul] at hlh
        obtain ⟨i, hi⟩ := hh_nz
        exact hi (congrFun hlh i)
      obtain ⟨l₂, hl₂⟩ := (hphi (Q + ofProjE e he) lh hlh_ne).1 p₂ hp₂
      have hl₂_ne : l₂ ≠ 0 := by
        intro hl0
        rw [hl0, zero_smul] at hl₂
        have hl₂' : (fun j : Fin 3 => MvPolynomial.aeval
            (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (h i)) (p₂ j)) = 0 := by
          rw [hlh]; exact hl₂
        rcases hp₂_on.1 with h0 | h1' | h2
        · exact h0 (congrFun hl₂' 0)
        · exact h1' (congrFun hl₂' 1)
        · exact h2 (congrFun hl₂' 2)
      have hLHS : ofProjE (F := K)
          (fun j => MvPolynomial.aeval (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (h i)) (p₂ j))
          hp₂_on = S.phiD (Q + ofProjE e he) := by
        have hcomp : (fun j : Fin 3 => MvPolynomial.aeval
            (fun i => MvPolynomial.aeval (Fin.append e (c • S.psiPt Q)) (h i)) (p₂ j)) =
            l₂ • toProjE (S.phiD (Q + ofProjE e he)) := by
          rw [hlh]; exact hl₂
        rw [ofProjE_congr hcomp hp₂_on (hcomp ▸ hp₂_on),
          ofProjE_smul hl₂_ne (onE_toProjE _), ofProjE_toProjE]
      have hRHS1 : ofProjE (F := K) (fun j => MvPolynomial.aeval (c • S.psiPt Q) (p₁ j)) hp₁_on =
          S.phiD Q := by
        rw [ofProjE_congr hl₁ hp₁_on (hl₁ ▸ hp₁_on),
          ofProjE_smul hl₁_ne (onE_toProjE _), ofProjE_toProjE]
      rw [hLHS, hRHS1, S.phiD_add]
    fibers_finite := fun P k => by
      have : (shortE S.data.A S.data.B).IsElliptic := S.data.isElliptic
      let R₀ : (shortEF K S.data.A S.data.B).toAffine.Point :=
        mapPt P + ∑ R : S.DSub, S.ptK R
      have hQ_fin : {Q : (shortEF K S.data.A S.data.B).toAffine.Point | S.data.D.card • Q = R₀}.Finite :=
        finite_nsmul_fiber_K S.data.A S.data.B hm_ge R₀
      let scaleOf (Q : (shortEF K S.data.A S.data.B).toAffine.Point) : Fin S.N → K :=
        (S.psiPt Q k)⁻¹ • S.psiPt Q
      refine (hQ_fin.image scaleOf).subset ?_
      intro z ⟨hzk, hze, hzphi⟩
      have hnz : ∃ i : Fin S.N, z i ≠ 0 := ⟨k, by rw [hzk]; exact one_ne_zero⟩
      obtain ⟨Q, c, hc, hzeq⟩ := (heqs_iff z hnz).mp hze
      have hc_eq : c = (S.psiPt Q k)⁻¹ := by
        have h1' := congrFun hzeq k
        rw [hzk, Pi.smul_apply, smul_eq_mul] at h1'
        exact eq_inv_of_mul_eq_one_left h1'.symm
      obtain ⟨p, hp, j₀, hj₀⟩ := (hphi Q c hc).2
      obtain ⟨lam, hlam⟩ := (hphi Q c hc).1 p hp
      have hlam_ne : lam ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hlam
        exact hj₀ (congrFun hlam j₀)
      have hsp := hzphi p hp
      rw [hzeq, hlam] at hsp
      have hOn_p : OnE S.data.A S.data.B (lam • toProjE (S.phiD Q)) := by
        refine ⟨?_, ?_⟩
        · rcases (onE_toProjE (S.phiD Q)).1 with h0 | h1' | h2
          · exact Or.inl (mul_ne_zero hlam_ne h0)
          · exact Or.inr (Or.inl (mul_ne_zero hlam_ne h1'))
          · exact Or.inr (Or.inr (mul_ne_zero hlam_ne h2))
        · have hon := (onE_toProjE (S.phiD Q)).2
          simp only [Pi.smul_apply, smul_eq_mul]
          linear_combination lam ^ 3 * hon
      have hOn_P : OnE S.data.A S.data.B (optToProjK (toOpt P)) := by
        have : (shortEF ℚ S.data.A S.data.B).IsElliptic := S.data.isElliptic
        rw [optToProjK_toOpt]
        exact onE_map_K (onE_toProjE (F := ℚ) P)
      have hphi_eq : S.phiD Q = mapPt P := by
        have h1' := ofProjE_eq_of_sameProj3 hOn_p hOn_P hsp
        rw [ofProjE_smul hlam_ne (onE_toProjE _), ofProjE_toProjE] at h1'
        rw [h1']
        unfold mapPt
        exact ofProjE_congr (optToProjK_toOpt P) hOn_P _
      have hmQ : S.data.D.card • Q = R₀ := by
        dsimp only [R₀]
        rw [← hphi_eq]
        dsimp only [SegreSetup.phiD]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
        abel
      exact ⟨Q, hmQ, by rw [hzeq, hc_eq]⟩
    no_rat_points := fun z hnz hze => by
      let _ : Field S.data.M := S.data.instField
      let _ : Algebra K S.data.M := S.data.instAlgK
      let _ : Algebra ℚ S.data.M := S.data.instAlgQ
      let zK : Fin S.N → K := fun i => algebraMap ℚ K (z i)
      have hnzK : ∃ i, zK i ≠ 0 := by
        obtain ⟨i, hi⟩ := hnz
        exact ⟨i, (map_ne_zero (algebraMap ℚ K)).mpr hi⟩
      have hzeK : ∀ g ∈ eqs, MvPolynomial.aeval zK g = 0 := fun g hg => by
        rw [aeval_map_fin_K z g, hze g hg, map_zero]
      obtain ⟨Q, c, hc, hzeq⟩ := (heqs_iff zK hnzK).mp hzeK
      obtain ⟨ρ, hρ⟩ := hno_fix Q
      let σ : K ≃ₐ[ℚ] K := JacobianDescent.galK ρ
      have hρ_eq : ρ = liftGal S.data σ := (liftGal_galK S.data ρ).symm
      have hfix_z : (fun i => σ (zK i)) = zK := funext fun i => AlgEquiv.commutes σ (z i)
      have hconj : S.psiPt (S.galActK σ Q) = (c / σ c) • S.psiPt Q := by
        have h1' : σ c • S.psiPt (S.galActK σ Q) = c • S.psiPt Q := by
          have h2 : (fun i => σ ((c • S.psiPt Q) i)) = c • S.psiPt Q := by
            rw [← hzeq]; exact hfix_z
          rw [← h2]
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, map_mul]
          congr 1
          exact (congrFun (S.gal_psiPt σ Q) i).symm
        rw [div_eq_inv_mul, ← smul_smul, ← h1', smul_smul,
          inv_mul_cancel₀ ((map_ne_zero σ).mpr hc), one_smul]
      have hQ_eq : S.galActK σ Q = Q :=
        S.psiPt_inj_proj (div_ne_zero hc ((map_ne_zero σ).mpr hc)) hconj
      have hQ_eq' : JacobianDescent.jacGalPoint S.data.isElliptic (JacobianDescent.galK ρ) Q -
          S.data.cocycle ρ = Q := by
        rw [hρ_eq, galK_liftGal]
        exact hQ_eq
      exact hρ hQ_eq'
  }⟩

end SegrePatchesAndWitness

end Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel
