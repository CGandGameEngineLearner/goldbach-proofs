import New.Derivatives.Vacuum.MarkedFibreDimension
import New.Derivatives.Vacuum.ThetaTranslationDescent
import New.Derivatives.Vacuum.ShortVectors

/-! # Algebraic period symmetries on the physical theta fibre

The square of a symmetric projective theta line has trivial period character.
Every complex-linear period symmetry preserving its alternating Riemann form
therefore acts algebraically on the same marked fibre.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.ThetaTori New.Space NumberField
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {V : Type} [FinComplexSpace V] {A : Over (Spec (CommRingCat.of ℂ))}
    [IsAbelianScheme A] (u : Uniformisation A V) {I : Type} [Finite I]
    {N : LineBundle A.left I} {B : RealComplexForm V} {χ : V → ℂ} {θ : V → I → ℂ}

omit [Finite I] in
/-- Symmetry of the algebraic line forces the square of its character to be
one on every period of the marked exponential. -/
private theorem square_character (H : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ)
    (par : N.picClass.ParallelogramLaw) (l : V) (hl : l ∈ u.lattice) : χ l ^ 2 = 1 := by
  let minus := -ContinuousLinearMap.id ℂ V
  have base (z) : atGeneric u.expMap (minus z) = atGeneric u.expMap z ≫ (-𝟙 A).left := by
    simp [minus, atGeneric, ← Over.comp_left, AddGrpObj.comp_neg]
  have eq : (N.pull (-𝟙 A).left).picClass = N.picClass := by
    have h := par.isSymmetric (𝟙 A)
    rw [← Pic.pull_picClass]
    simpa only [Pic.atPoint, Over.id_left, Pic.pull_id] using h
  have G := H.pull minus base (fun l h ↦ u.lattice.neg_mem h)
  have he := (G.riemannForm_eq_of_isFrame H (LineBundle.picClass_eq_iff.mp eq).choose_spec
    u.holomorphicAt u.atGeneric_add_of_mem).2.1 l hl
  change χ (-l) = χ l at he
  have h0 := H.isAppellHumbert.semicharacter 0 (u.lattice.zero_mem) 0 u.lattice.zero_mem
  have hz : χ 0 = 1 := by
    simp at h0
    exact mul_left_cancel₀ (H.isAppellHumbert.ne_zero u.lattice.zero_mem)
      (h0.symm.trans (mul_one _).symm)
  have hi := H.isAppellHumbert.semicharacter l hl (-l) (u.lattice.neg_mem hl)
  simpa [hz, he, sq] using hi.symm

/-- A lattice map preserving the alternating polarization is algebraic.
The projective graph construction is applied to the square of the line. -/
theorem exists_period_endomorphism [IsPosRiemann B]
    (H : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (Q : V →L[ℂ] V) (lattice : ∀ l ∈ u.lattice, Q l ∈ u.lattice)
    (form : ∀ x y, B.riemannForm (Q x) (Q y) = B.riemannForm x y) :
    ∃ φ : A ⟶ A, IsAdditive φ ∧ ∀ z, u.expMap z ≫ φ = u.expMap (Q z) := by
  let S := N.pow 2
  have emb' := emb.pow (by decide : 2 ≠ 0)
  have par' : S.picClass.ParallelogramLaw := by
    intro T x y
    simpa only [S, LineBundle.picClass_pow, Pic.atPoint, map_nsmul, nsmul_add] using
      congrArg ((2 : ℕ) • ·) (par x y)
  have H' := H.pow 2
  let B' : RealComplexForm V := (2 : ℕ) • B
  let ξ := χ ^ 2
  let t := u.expMap.comp Q.toAddMonoidHom
  have base (z : V) : atGeneric u.expMap (Q z) = atGeneric t z ≫ (𝟙 A.left) := by simp [t]
  have pulled := H'.pull Q base lattice
  have form' : RealComplexForm.riemannForm (B'.pullForm Q) = B'.riemannForm := by
    apply LinearMap.ext₂
    intro x y
    simp [B', riemannForm_pullForm, form]
  have hchar (l : V) (hl : l ∈ u.lattice) : (ξ ∘ Q) l = ξ l := by
    simp only [ξ, Function.comp_apply, Pi.pow_apply, square_character u H par l hl,
      square_character u H par (Q l) (lattice l hl)]
  obtain ⟨θ', data⟩ : ∃ θ', HasThetaCoords u.lattice (atGeneric t) S (1 • B') (ξ ^ 1) θ' := by
    rw [one_smul,pow_one]
    exact ⟨_, pulled.isLinearSystem, H'.isAppellHumbert,
      fun i ↦ pulled.isAppellHumbert.exp_mul_mem_thetaSpace H'.isAppellHumbert form' hchar
        (pulled.mem_thetaSpace i),
      fun z ↦ (H'.hasFieldCoords (Q z)).smul (by simp)⟩
  let : IsPosRiemann B' := (inferInstance : IsPosRiemann B).nsmul (by decide : 2 ≠ 0)
  obtain ⟨n,hn,kill⟩ := H'.isAppellHumbert.exists_nsmul_mem_of_mem_dualLattice
  obtain ⟨φ,hφ,read,_⟩ := exists_hom_of_hasThetaCoords (s' := t) u H'
    (fun l hl ↦ (u.eq_zero_iff (Q l)).mp (lattice l hl)) (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn) : IsUnit (n : ℂ))
    (fun v hv ↦ ⟨kill v hv,exists_translationLift_of_thetaCoords u H' par' v hv⟩)
    emb' emb' par' par' data
  exact ⟨φ,hφ,read⟩


variable {k K : Type} [Field k] [NumberField k] [IsTotallyReal k] [Field K] [NumberField K]
    (P : Parameters k) (s : ℕ) {η : K →+* ℂ} {D : PrincipalThetaModel K}

/-- Every stage Galois automorphism acts algebraically on the source fibre.
Its holomorphic action permutes the chosen embeddings. The polarizer is from
the bottom field, so its real scale is fixed by the permutation. -/
theorem HasMarkedThetaPowers.exists_galois_endomorphism
    {v : Uniformisation ((Over.pullback (complexBase η)).obj D.group) (P.Φ s × Unit → ℂ)}
    (powers : HasMarkedThetaPowers (E := P.E s) D v) (lat : v.lattice = realLattice (P.E s) Unit)
    (par : D.line.picClass.ParallelogramLaw) (g : Gal(P.E s/P.F)) :
    ∃ φ : (Over.pullback (complexBase η)).obj D.group ⟶ (Over.pullback (complexBase η)).obj D.group,
      IsAdditive φ ∧ ∀ r : P.E s, v.expMap (realImage (fun _ : Unit ↦ r)) ≫ φ =
        v.expMap (realImage (fun _ : Unit ↦ g r)) := by
  obtain ⟨_,d,J,_,N,hN,emb,upper⟩ := powers
  let base := New.Variety.isGroupBaseChange_counit (complexBase η) (A := D.group) (O := ℤ)
  let π := ((Over.mapPullbackAdj (complexBase η)).counit.app D.group).left
  have fibrePar : Pic.ParallelogramLaw (A := (Over.pullback (complexBase η)).obj D.group)
      (D.line.pull π).picClass := by
    intro T x y
    have hpoint (z : T ⟶ (Over.pullback (complexBase η)).obj D.group) :
        Pic.atPoint (A := (Over.pullback (complexBase η)).obj D.group) (T := T) (D.line.pull π).picClass z =
          Pic.atPoint (A := D.group) (T := (Over.map (complexBase η)).obj T) D.line.picClass (base.pointEquiv z) :=
      base.atPoint_picClass_pull z
    simp only [hpoint, map_add, map_sub, map_zero]
    exact par (base.pointEquiv x) (base.pointEquiv y)
  have parN : Pic.ParallelogramLaw (A := (Over.pullback (complexBase η)).obj D.group) N.picClass := by
    intro T x y
    rw [hN]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d] using
      congrArg (d • ·) (fibrePar x y)
  obtain ⟨B,χ,θ,H,pos⟩ := v.appell_humbert emb parN
  let : IsPosRiemann B := pos
  obtain ⟨_,L,_,T,_,hL,⟨HL⟩,hRT⟩ := upper
  have comp : (N.pow (d+1)).picClass = (L.pow d).picClass := by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, hN, hL, smul_smul, smul_smul, Nat.mul_comm]
  have Hlat : HasThetaCoords (realLattice (P.E s) Unit) (atGeneric (O := ℂ) v.expMap) N B χ θ := lat ▸ H
  have periods := v.atGeneric_add_of_mem
  rw [lat] at periods
  have forms := ((Hlat.pow (d+1)).riemannForm_eq_of_isFrame (HL.pow d)
    (LineBundle.picClass_eq_iff.mp comp).choose_spec v.holomorphicAt periods).1
  have polarized : B.riemannForm = d • (fockForm (P.Φ s × Unit)).riemannForm := by
    have hm : (d+1) • B.riemannForm = (d+1) • (d • (fockForm (P.Φ s × Unit)).riemannForm) := by
      simpa only [map_nsmul, hRT, smul_smul, Nat.mul_comm d (d+1)] using forms
    apply LinearMap.ext₂
    intro x y
    have he := congrArg (fun R : LinearMap.BilinForm ℝ (P.Φ s × Unit → ℂ) ↦ R x y) hm
    simp only [LinearMap.smul_apply, nsmul_eq_mul] at he ⊢
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) he
  let a := (P.galOfSubgroup s).symm g
  have ha : P.galOfSubgroup s a = g := (P.galOfSubgroup s).apply_symm_apply g
  let perm : Equiv.Perm (P.Φ s × Unit) := (MulAction.toPerm a).prodCongr (Equiv.refl Unit)
  let Q : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    (LinearMap.pi (fun i ↦ LinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s × Unit ↦ ℂ) (perm i))).toContinuousLinearMap
  have image (r : Unit → P.E s) : Q (realImage r) = realImage (fun i ↦ g (r i)) := by
    funext i
    change realImage r (a • i.1,i.2) = realImage (fun i ↦ g (r i)) _
    simp only [realImage_apply, WeilData.val_scaleIdele_fst, P.phi_smul, ha,
      Parameters.weilData_j_eq, g.commutes]
  have lattice (l) (hl : l ∈ v.lattice) : Q l ∈ v.lattice := by
    rw [lat] at hl ⊢
    obtain ⟨r,hr,rfl⟩ := mem_realLattice.mp hl
    refine mem_realLattice.mpr ⟨_,?_,(image r).symm⟩
    intro i
    exact ha ▸ P.finiteImage_galOfSubgroup_mem (s := s) a (hr i)
  have iso (x y : P.Φ s × Unit → ℂ) : fockForm _ (Q x) (Q y) = fockForm _ x y :=
    Equiv.sum_comp perm (fun i ↦ star (x i) * y i)
  have form (x y) : B.riemannForm (Q x) (Q y) = B.riemannForm x y := by
    rw [polarized]
    simp only [LinearMap.smul_apply, riemannForm_def, iso]
  obtain ⟨φ,hφ,hQ⟩ := exists_period_endomorphism v H emb parN Q lattice form
  exact ⟨φ,hφ,fun r ↦ (hQ _).trans (congrArg v.expMap (image (fun _ ↦ r)))⟩

end ERH.VacuumDescent.CubicalFibreModel
