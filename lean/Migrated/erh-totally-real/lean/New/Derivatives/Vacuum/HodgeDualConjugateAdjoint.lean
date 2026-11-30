import New.Derivatives.Vacuum.HodgeDualConjugateExists
import New.Derivatives.Vacuum.RiemannFormTransfer
import New.Derivatives.Vacuum.FramePullHom
import New.Derivatives.Vacuum.ClosedSubgroupOfPoints

/-!
# Adjoint lifts at one complex embedding stay adjoint at every conjugate

Let `(A, A')` and `(B, B')` be dual pairs of complex abelian varieties (uniformised by `ℂ^ι` with
period lattices dual for the Hodge pairing `(Σ Im (w_i conj z_i)) / π`), and let `f : A ⟶ B`,
`f' : B' ⟶ A'` be homomorphisms whose complex linear lifts `T`, `T'` are adjoint for the Hodge
pairing (`f'` is the dual of `f`). Let all four varieties and both homomorphisms be conjugated by
an automorphism `σ` of `ℂ`, and let the conjugates carry dual pairs of uniformisations `(vA, wA')`,
`(vB, wB')` tied to the original pairs by polarisations (`ConjDualData`, produced by
`exists_conjDual`). Then the lifts `S`, `S'` of the conjugate homomorphisms are again adjoint for
the Hodge pairing (`hodgePeriodPairing_conj_lift_adjoint`).

The proof uses the polarisation `lam_B` of `B` and the homomorphism `lam₂ = f ≫ lam_B ≫ f'`, which
is the polarisation of the pulled-back line bundle `f^* N_B` on `A`. At the identity, `lam₂` is
compared with the polarisation `lam_A` of `A` through an endomorphism `ρ` of `A` with
`ρ ≫ lam_A = n • lam₂`. The identities between Riemann forms that express these two facts at the
identity pass to the conjugates by `riemannForm_transfer` (the forms are read from the algebraic
commutator pairings of the line bundles), and they give the adjointness there. The line bundle
of `B` needs only the parallelogram law (and to be the line bundle of the given conjugate dual
data); no compatibility of the polarisations with any endomorphisms is assumed. The homomorphism `f` is assumed to be an isogeny in the form `f ≫ g = m • 𝟙`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory ComplexConjugate

namespace ERH.VacuumDescent.CubicalFibreModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B A' B' DA DB DA' DB' : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  [IsAbelianScheme B] [IsAbelianScheme A'] [IsAbelianScheme B'] [AddObj DA] [AddObj DB]
  [AddObj DA'] [AddObj DB'] [ModuleObj ℤ A] [ModuleObj ℤ B] [ModuleObj ℤ A'] [ModuleObj ℤ B']
  [ModuleObj ℤ DA] [ModuleObj ℤ DB] [ModuleObj ℤ DA'] [ModuleObj ℤ DB']
  {JA JB JA' : Type} [Finite JA] [Finite JA'] {NA : LineBundle A.left JA}
  {NB : LineBundle B.left JB} {MA' : LineBundle A'.left JA'}

omit [DecidableEq ι] [ModuleObj ℤ B'] [ModuleObj ℤ DB'] [Finite JA] in
/-- **Adjoint lifts stay adjoint at the conjugates**, for base line bundles that need not be
embeddings: the projective embedding of `A` is by a separate line bundle `N₀`. -/
theorem hodgePeriodPairing_conj_lift_adjoint_of_embedding {J₀ : Type} [Finite J₀]
    {N₀ : LineBundle A.left J₀} (σ : ℂ ≃+* ℂ)
    {pA : (Over.map (specMap σ.toRingHom)).obj DA ⟶ A}
    (HA : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) pA)
    {pB : (Over.map (specMap σ.toRingHom)).obj DB ⟶ B}
    (HB : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) pB)
    {pA' : (Over.map (specMap σ.toRingHom)).obj DA' ⟶ A'}
    (HA' : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) pA')
    {pB' : (Over.map (specMap σ.toRingHom)).obj DB' ⟶ B'}
    {uA : Uniformisation A (ι → ℂ)} {uB : Uniformisation B (ι → ℂ)}
    {uA' : Uniformisation A' (ι → ℂ)} {uB' : Uniformisation B' (ι → ℂ)}
    {vA : Uniformisation DA (ι → ℂ)} {vB : Uniformisation DB (ι → ℂ)}
    {wA' : Uniformisation DA' (ι → ℂ)} {wB' : Uniformisation DB' (ι → ℂ)}
    (PA : ConjDualData σ NA pA pA' uA uA' vA wA') (PB : ConjDualData σ NB pB pB' uB uB' vB wB')
    (embA : N₀.IsProjEmbedding A.hom) (parA₀ : N₀.picClass.ParallelogramLaw)
    (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A ⟶ B) [IsAdditive f] (f' : B' ⟶ A') [IsAdditive f']
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B ⟶ A) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A)
    (fD : DA ⟶ DB) (hfD : fD.left ≫ pB.left = pA.left ≫ f.left)
    (fD' : DB' ⟶ DA') (hfD' : fD'.left ≫ pA'.left = pB'.left ≫ f'.left)
    (S S' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hS : ∀ a, vB.expMap (S a) = vA.expMap a ≫ fD)
    (hS' : ∀ w, wA'.expMap (S' w) = wB'.expMap w ≫ fD') (w z : ι → ℂ) :
    ERH.Colmez.hodgePeriodPairing ι (S' w) z = ERH.Colmez.hodgePeriodPairing ι w (S z) := by
  have := PA.lam_additive
  have := PB.lam_additive
  -- Step 1. At the identity: the pulled-back line bundle `f^* N_B`, its frame, and `lam₂`.
  obtain ⟨F2, data2, shift2⟩ := exists_frame_pull_hom f uA uB T hT PB.frame PB.data PB.shift
  obtain ⟨lam2, hlam2⟩ : ∃ l : A ⟶ A', l = f ≫ PB.lam ≫ f' := ⟨_, rfl⟩
  have : IsAdditive lam2 := hlam2 ▸ inferInstance
  let H2 : (ι → ℂ) →L[ℂ] (ι → ℂ) := T'.comp ((PB.rep : (ι → ℂ) →L[ℂ] (ι → ℂ)).comp T)
  have hH2 (a : ι → ℂ) : uA.expMap a ≫ lam2 = uA'.expMap (H2 a) := by
    change _ = uA'.expMap (T' (PB.rep (T a)))
    rw [hlam2, hT', ← PB.lam_lift, hT]
    simp only [Category.assoc]
  have hE2 (a z : ι → ℂ) : ERH.Colmez.hodgePeriodPairing ι (H2 a) z =
      RealComplexForm.riemannForm (PB.form.pullForm T) a z := by
    change ERH.Colmez.hodgePeriodPairing ι (T' (PB.rep (T a))) z = PB.form.riemannForm (T a) (T z)
    rw [hadj, PB.rep_pairing]
  -- Step 2. The endomorphism `ρ` of `A` with `ρ ≫ lam_A = n • lam₂`.
  have hn1 : (PA.exponent : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr PA.exponent_ne
  let R : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    (PA.exponent : ℂ) • ((PA.rep.symm : (ι → ℂ) →L[ℂ] (ι → ℂ)).comp H2)
  have hRapply (a : ι → ℂ) : PA.rep (R a) = (PA.exponent : ℂ) • H2 a := by
    change PA.rep ((PA.exponent : ℂ) • PA.rep.symm (H2 a)) = _
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hH2mem (l : ι → ℂ) (hl : l ∈ uA.lattice) : H2 l ∈ uA'.lattice := by
    rw [uA'.eq_zero_iff, ← hH2, (uA.eq_zero_iff l).mp hl, ← map_zero uA.expMap, hH2, map_zero,
      map_zero]
  have hRper (l : ι → ℂ) (hl : l ∈ uA.lattice) : R l ∈ uA.lattice := by
    have h1 : PA.rep.symm (H2 l) ∈ RealComplexForm.dualLattice (L := uA.lattice) PA.form :=
      (PA.rep_mem _).mp (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hH2mem l hl)
    have h2 := PA.exponent_mem _ h1
    rwa [← Nat.cast_smul_eq_nsmul ℂ] at h2
  obtain ⟨ρ, ⟨hρadd, hρ⟩, -⟩ := existsUnique_hom_of_periodMap uA uA R hRper embA parA₀ embA parA₀
  have := hρadd
  have : IsAdditive (PA.exponent • lam2) := by
    apply isAdditive_of_universal
    rw [comp_nsmul, comp_nsmul, comp_nsmul, add_comp, nsmul_add]
  have hcomp : ρ ≫ PA.lam = PA.exponent • lam2 := by
    have hper (l : ι → ℂ) (hl : l ∈ uA.lattice) :
        ((PA.exponent : ℂ) • H2) l ∈ uA'.lattice := by
      change (PA.exponent : ℂ) • H2 l ∈ uA'.lattice
      rw [Nat.cast_smul_eq_nsmul ℂ]
      exact uA'.lattice.nsmul_mem (hH2mem l hl) _
    obtain ⟨φ, -, huniq⟩ := existsUnique_hom_of_periodMap uA uA' ((PA.exponent : ℂ) • H2) hper
      embA parA₀ embA' parA'
    rw [huniq (ρ ≫ PA.lam) ⟨inferInstance, fun z ↦ ?_⟩,
      huniq (PA.exponent • lam2) ⟨inferInstance, fun z ↦ ?_⟩]
    · change _ = uA'.expMap ((PA.exponent : ℂ) • H2 z)
      rw [comp_nsmul, hH2, ← map_nsmul, Nat.cast_smul_eq_nsmul ℂ]
    · rw [← Category.assoc, hρ, PA.lam_lift, hRapply]
      rfl
  -- Step 3. The conjugates of `ρ`, of `lam₂`, and of the identity `ρ ≫ lam_A = n • lam₂`.
  obtain ⟨ρD, hρDadd, hρD⟩ := exists_baseChangeHom HA HA ρ
  have := hρDadd
  obtain ⟨lam2D, hlam2D⟩ : ∃ l : DA ⟶ DA', l = fD ≫ PB.lamD ≫ fD' := ⟨_, rfl⟩
  have hsq2 : lam2D.left ≫ pA'.left = pA.left ≫ lam2.left := by
    rw [hlam2D, hlam2]
    simp only [Over.comp_left, Category.assoc]
    rw [hfD', reassoc_of% PB.lamD_square, reassoc_of% hfD]
  have hcompD : ρD ≫ PA.lamD = PA.exponent • lam2D := by
    refine baseChangeHom_ext (p := pA) HA' (χ := ρ ≫ PA.lam) ?_ ?_
    · simp only [Over.comp_left, Category.assoc]
      rw [PA.lamD_square, reassoc_of% hρD]
    · rw [hcomp]
      exact baseChangeHom_nsmul HA' hsq2 _
  -- Step 4. Lifts and frames at the conjugates.
  obtain ⟨RD, hRD⟩ := exists_lift ρD vA vA
  have par2 : (NB.pull f.left).picClass.ParallelogramLaw := Pic.ParallelogramLaw.pull parB f
  have par2D : (conjLine (NB.pull f.left) pA).picClass.ParallelogramLaw :=
    HA.parallelogram_pull _ par2
  obtain ⟨B2D, χ2D, F2D, data2D, shift2D⟩ :=
    exists_frame_of_parallelogram vA (conjLine (NB.pull f.left) pA) par2D
  -- Step 5. The two identities between Riemann forms, carried to the conjugates.
  have t1 : ∀ a b, (PA.exponent : ℝ) * B2D.riemannForm a b = PA.formD.riemannForm (RD a) b := by
    have h := riemannForm_transfer parA par2 σ HA HA uA vA uA vA PA.frame PA.data
      (fun l hl z i _ ↦ PA.shift l hl z i) (rfl : conjLine NA pA = NA.pull pA.left) PA.frameD
      PA.dataD (fun l hl z i _ ↦ PA.shiftD l hl z i) F2 data2 (fun l hl z i _ ↦ shift2 l hl z i)
      (rfl : conjLine (NB.pull f.left) pA = (NB.pull f.left).pull pA.left) F2D data2D
      (fun l hl z i _ ↦ shift2D l hl z i) ρ (𝟙 A) ρD (𝟙 DA) hρD (by simp) R
      (ContinuousLinearMap.id ℂ _) (fun a ↦ (hρ a).symm) (fun a ↦ by simp) RD
      (ContinuousLinearMap.id ℂ _) (fun a ↦ hRD a) (fun a ↦ by simp) PA.exponent
      (fun a b ↦ by
        change _ = PA.form.riemannForm (R a) b
        rw [← PA.rep_pairing, hRapply, ← hE2, Nat.cast_smul_eq_nsmul ℂ,
          ← Nat.cast_smul_eq_nsmul ℝ, map_smul]
        rfl)
    exact h
  have t2 : ∀ a b, B2D.riemannForm a b = PB.formD.riemannForm (S a) (S b) := by
    have h := riemannForm_transfer parB par2 σ HB HA uB vB uA vA PB.frame PB.data
      (fun l hl z i _ ↦ PB.shift l hl z i) (rfl : conjLine NB pB = NB.pull pB.left) PB.frameD
      PB.dataD (fun l hl z i _ ↦ PB.shiftD l hl z i) F2 data2 (fun l hl z i _ ↦ shift2 l hl z i)
      (rfl : conjLine (NB.pull f.left) pA = (NB.pull f.left).pull pA.left) F2D data2D
      (fun l hl z i _ ↦ shift2D l hl z i) f f fD fD hfD hfD T T hT hT S S hS hS 1
      (fun a b ↦ by
        rw [Nat.cast_one, one_mul]
        rfl)
    intro a b
    have := h a b
    rwa [Nat.cast_one, one_mul] at this
  -- Step 6. The lift of the conjugate of `lam₂`, computed in two ways.
  let X : (ι → ℂ) →L[ℂ] (ι → ℂ) := S'.comp ((PB.repD : (ι → ℂ) →L[ℂ] (ι → ℂ)).comp S)
  have hX (a : ι → ℂ) : wA'.expMap (X a) = vA.expMap a ≫ lam2D := by
    change wA'.expMap (S' (PB.repD (S a))) = _
    rw [hlam2D, hS', ← PB.lamD_lift, hS]
    simp only [Category.assoc]
  have hX' : (PA.repD : (ι → ℂ) →L[ℂ] (ι → ℂ)).comp RD = (PA.exponent : ℂ) • X :=
    wA'.linear_ext fun a ↦ by
      change wA'.expMap (PA.repD (RD a)) = wA'.expMap ((PA.exponent : ℂ) • X a)
      rw [← PA.lamD_lift, hRD, Category.assoc, hcompD, comp_nsmul, ← hX, ← map_nsmul,
        Nat.cast_smul_eq_nsmul ℂ]
  have key (a z : ι → ℂ) : ERH.Colmez.hodgePeriodPairing ι (X a) z =
      ERH.Colmez.hodgePeriodPairing ι (PB.repD (S a)) (S z) := by
    have h1 : (PA.exponent : ℝ) * ERH.Colmez.hodgePeriodPairing ι (X a) z =
        (PA.exponent : ℝ) * ERH.Colmez.hodgePeriodPairing ι (PB.repD (S a)) (S z) := by
      have e1 : (PA.exponent : ℝ) * ERH.Colmez.hodgePeriodPairing ι (X a) z =
          ERH.Colmez.hodgePeriodPairing ι (PA.repD (RD a)) z := by
        have : PA.repD (RD a) = (PA.exponent : ℝ) • X a := by
          have h0 : PA.repD (RD a) = (PA.exponent : ℂ) • X a :=
            congrArg (fun L : (ι → ℂ) →L[ℂ] (ι → ℂ) ↦ L a) hX'
          rw [Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℂ]
          exact h0
        rw [this, map_smul]
        rfl
      rw [e1, PA.repD_pairing, ← t1, t2, PB.repD_pairing]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr PA.exponent_ne) h1
  -- Step 7. The lift `S` is surjective, because `f` is an isogeny.
  obtain ⟨gD, -, hgD⟩ := exists_baseChangeHom HB HA g
  have hfgD : fD ≫ gD = m • 𝟙 DA := by
    refine baseChangeHom_ext (p := pA) HA (χ := f ≫ g) ?_ ?_
    · simp only [Over.comp_left, Category.assoc]
      rw [hgD, reassoc_of% hfD]
    · rw [hfg]
      exact baseChangeHom_nsmul HA (ψ := 𝟙 DA) (χ := 𝟙 A) (by simp) m
  have : IsAdditive gD := by
    obtain ⟨ψ, hψ, hsq⟩ := exists_baseChangeHom HB HA g
    rwa [baseChangeHom_ext HA hgD hsq]
  obtain ⟨G, hG⟩ := exists_lift gD vB vA
  have hGS : G.comp S = (m : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ) :=
    vA.linear_ext fun a ↦ by
      change vA.expMap (G (S a)) = vA.expMap ((m : ℂ) • a)
      rw [hG, hS, Category.assoc, hfgD, comp_nsmul, Category.comp_id, ← map_nsmul,
        Nat.cast_smul_eq_nsmul ℂ]
  have hSinj : Function.Injective S := by
    intro a b hab
    have h0 : (G.comp S) a = (G.comp S) b := congrArg G hab
    rw [hGS] at h0
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr hm : (m : ℂ) ≠ 0) h0
  have hSsurj : Function.Surjective S :=
    (LinearMap.injective_iff_surjective (f := (S : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)))).mp hSinj
  obtain ⟨a, ha⟩ := hSsurj (PB.repD.symm w)
  have hw : w = PB.repD (S a) := by rw [ha, ContinuousLinearEquiv.apply_symm_apply]
  rw [hw]
  exact key a z

omit [DecidableEq ι] [ModuleObj ℤ B'] [ModuleObj ℤ DB'] in
/-- **Adjoint lifts stay adjoint at the conjugates.** -/
theorem hodgePeriodPairing_conj_lift_adjoint (σ : ℂ ≃+* ℂ)
    {pA : (Over.map (specMap σ.toRingHom)).obj DA ⟶ A}
    (HA : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) pA)
    {pB : (Over.map (specMap σ.toRingHom)).obj DB ⟶ B}
    (HB : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) pB)
    {pA' : (Over.map (specMap σ.toRingHom)).obj DA' ⟶ A'}
    (HA' : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) pA')
    {pB' : (Over.map (specMap σ.toRingHom)).obj DB' ⟶ B'}
    {uA : Uniformisation A (ι → ℂ)} {uB : Uniformisation B (ι → ℂ)}
    {uA' : Uniformisation A' (ι → ℂ)} {uB' : Uniformisation B' (ι → ℂ)}
    {vA : Uniformisation DA (ι → ℂ)} {vB : Uniformisation DB (ι → ℂ)}
    {wA' : Uniformisation DA' (ι → ℂ)} {wB' : Uniformisation DB' (ι → ℂ)}
    (PA : ConjDualData σ NA pA pA' uA uA' vA wA') (PB : ConjDualData σ NB pB pB' uB uB' vB wB')
    (embA : NA.IsProjEmbedding A.hom) (parA : NA.picClass.ParallelogramLaw)
    (embA' : MA'.IsProjEmbedding A'.hom) (parA' : MA'.picClass.ParallelogramLaw)
    (parB : NB.picClass.ParallelogramLaw)
    (f : A ⟶ B) [IsAdditive f] (f' : B' ⟶ A') [IsAdditive f']
    (T T' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hT : ∀ a, uB.expMap (T a) = uA.expMap a ≫ f)
    (hT' : ∀ w, uA'.expMap (T' w) = uB'.expMap w ≫ f')
    (hadj : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (T' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (T z))
    (g : B ⟶ A) [IsAdditive g] {m : ℕ} (hm : m ≠ 0) (hfg : f ≫ g = m • 𝟙 A)
    (fD : DA ⟶ DB) (hfD : fD.left ≫ pB.left = pA.left ≫ f.left)
    (fD' : DB' ⟶ DA') (hfD' : fD'.left ≫ pA'.left = pB'.left ≫ f'.left)
    (S S' : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hS : ∀ a, vB.expMap (S a) = vA.expMap a ≫ fD)
    (hS' : ∀ w, wA'.expMap (S' w) = wB'.expMap w ≫ fD') (w z : ι → ℂ) :
    ERH.Colmez.hodgePeriodPairing ι (S' w) z = ERH.Colmez.hodgePeriodPairing ι w (S z) :=
  hodgePeriodPairing_conj_lift_adjoint_of_embedding (MA' := MA') σ HA HB HA' PA PB embA parA parA
    embA' parA' parB f f' T T' hT hT' hadj g hm hfg fD hfD fD' hfD' S S' hS hS' w z


end ERH.VacuumDescent.CubicalFibreModel
