import New.Derivatives.Vacuum.IntegralCMStage
import New.Derivatives.Vacuum.CMPrimeTorsion

/-! # The detecting Raynaud character on the shared marked integral stage -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField New New.Space

namespace ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L] (G : IntegralCMStage P s L)

/-- The marked action already supplied on the shared stage determines the
action on the rational labels of its own complex fibre. -/
theorem expMap_rational_labels :
    letI := G.action
    ∀ (a : 𝓞 (P.E s)) (γ : Unit → P.E s), G.uniformisation.expMap (realImage (a.val • γ)) =
      a • G.uniformisation.expMap (realImage γ) := by
  let := G.action
  intro a γ
  let M := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  let b := complexBase L.val.toRingHom
  let h := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) b (A := M.group)
  apply h.pointEquiv.injective
  apply (cancel_epi (complexBaseIso L.val.toRingHom).hom).mp
  let v := G.uniformisation.expMap (realImage γ)
  let i := (complexBaseIso L.val.toRingHom).hom
  calc
    _ = a • (i ≫ h.pointEquiv v) := by
      rw [← cmActionFock_realImage]
      exact G.cm_marked a (realImage γ)
    _ = i ≫ h.pointEquiv (a • v) :=
      (ModuleObj.comp_smul i a (h.pointEquiv v)).symm.trans
        (congrArg (i ≫ ·) (h.pointEquiv.map_smul a v).symm)

/-- The given uniformisation determines the relative dimension of the
whole marked integral stage. -/
theorem relativeDimension :
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) G.principal.group.hom := by
  let b := complexBase L.val.toRingHom
  let A := G.principal.group
  let f := L.val.toRingHom.comp (algebraMap (𝓞 L) L)
  have inj : Function.Injective f := L.val.toRingHom.injective.comp (IsFractionRing.injective (𝓞 L) L)
  have dom : IsDominant b :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2
      (by rw [(RingHom.injective_iff_ker_eq_bot f).mp inj]; exact bot_le)⟩
  have base : IsDenseFamily (fun _ : Spec (CommRingCat.of ℂ) ↦ b) := by
    convert dom.denseRange
    exact congrArg _ (by subsingleton)
  let points := Over.mk b ⟶ A
  have dense : IsDenseFamily (fun y : points ↦ y.left) :=
    base.of_fibres A.hom fun _ y hy ↦ ⟨Over.homMk y hy,rfl⟩
  refine AddObj.smoothOfRelativeDimension_of_fibres (A := A) (y := fun y : points ↦ y) dense fun _ n hn ↦ ?_
  simpa using (G.uniformisation.finrank_eq_relativeDimension hn).symm

open PointFn Matrix in
/-- The marked integral chart can be chosen over the original coefficient
field with its actual complex exponential derivative. Its base change and
formal point use the same chart functions and the same primitive columns. -/
theorem exists_marked_exponential_chart (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    letI := G.action
    let R := embValRing (p := p)
    let A := G.principal.group
    let b := integralBase L.val.toRingHom p
    let i := (Over.mapPullbackAdj b).counit.app A
    let c := (Over.mapPullbackAdj (complexBase L.val.toRingHom)).counit.app A
    let d := Fintype.card (InfinitePlace (P.E s))
    ∃ (U : A.left.Opens) (z : Fin d → Γ(A.left,U))
      (m : 𝓞 (P.E s) → Matrix (Fin d) (Fin d) R)
      (B : (InfinitePlace (P.E s) × Unit → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)),
      IsLieChart A b U z m ∧
      (∀ w n, B w n = fderiv ℂ (fun t ↦ ofSection (z n) _
        (atGeneric G.uniformisation.expMap t ≫ c.left)) 0 w) ∧
      IsLieChart ((Over.pullback b).obj A) (𝟙 _) (i.left ⁻¹ᵁ U) (pullChart i z) m ∧
      (∃ Y, New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) (pullChart i z) Y) ∧
      ∀ l : InfinitePlace (P.E s), ∃ (n : Fin d) (v : Fin d → R) (q : ℂ),
        v n = 1 ∧ q ≠ 0 ∧ B (Pi.single (l,()) q) = (algebraMap R ℂ) ∘ v ∧
        Module.Dual.eval R _ v ∈
          (MarkedCotangent.quotientMap (chartCotangentAction m) (integralCMEmbedding p (Φ l))).dualMap.range ∧
        ∀ a, m a *ᵥ v = integralCMEmbedding p (Φ l) a • v := by
  let := G.action
  let R := embValRing (p := p)
  let b := integralBase L.val.toRingHom p
  let A := G.principal.group
  let C := complexBase L.val.toRingHom
  have comp : specMap (algebraMap R ℂ) ≫ b = C := by
    unfold b C integralBase complexBase specMap
    rw [← Spec.map_comp]
    rfl
  let geom := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) C
  obtain ⟨U,z,m,B,chart,der,columns⟩ := G.uniformisation.exists_primitive_marked_fock_chart
    (B := CommRingCat.of R) ℂ b comp (G.uniformisation.fockCMAction_of_rational_readings
      G.expMap_rational_labels) geom (by simp) G.relativeDimension
  have hc : IsLieChart A (𝟙 _ ≫ b) U z m := by simpa using chart
  have loc := IsLieChart.baseChange (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) b) hc
  refine ⟨U,z,m,B,chart,der,loc,New.Raynaud.exists_formalScalarChart loc,fun l ↦ ?_⟩
  obtain ⟨i,v,q,vi,nz,read,dual,eig⟩ := columns l (integralCMEmbedding p (Φ l)) (fun _ ↦ rfl)
  exact ⟨i,v,q,vi,nz,read,dual,(eig v).mpr (by simp [vi])⟩

/-- The detecting character and the marked quotient-dual tangents on the
same prime kernel of the shared stage. The stage supplies the dimension
and its abelian scheme supplies the finite flat scalar kernels. -/
theorem hasMarkedCartierTowerAt
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ₀ : P.E s →+* ℂ) :
    letI := G.action
    HasMarkedCartierTowerAt (P := P) (s := s) p τ₀
      ((Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group) := by
  let := G.action
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  exact exists_markedPrimeKernel_cartier_tower (M := G.principal.model G.parallelogram)
    G.uniformisation G.expMap_rational_labels G.relativeDimension p τ₀

open scoped Classical in
open Fin.NatCast in
/-- At the place read by a CM mark, the cycle is occupied by that mark.
One of the stage's actual marked charts supplies the integral character,
the primitive tangent column and exact tame eigenfunctions lifting the
fundamental coordinates, with their values under every order translate. -/
theorem exists_evaluatedKernelChart_at_mark (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : InfinitePlace (P.E s)) :
    letI := G.action
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let d := Fintype.card (InfinitePlace (P.E s))
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B))
      (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R) (x : Fin r → B) (δ : Fin r → R)
      (f : B →ₐ[R] ℂ) (Ψ : AddChar (specOver R ℂ ⟶ A) ℂ)
      (T : New.Raynaud.CartierTorsionTower (S := 𝓞 (P.E s)) R A p Ψ) (t : T.ring 1 →ₐ[R] B)
      (U : A.left.Opens) (z : Fin d → Γ(A.left,U)) (m : 𝓞 (P.E s) → Matrix (Fin d) (Fin d) R)
      (D : (InfinitePlace (P.E s) × Unit → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
      (Y : specOver R (MvPowerSeries (Fin d) R) ⟶ A),
      IsRaynaudPrimeKernel A w p (cmPrimeResidue p (Φ τ)) B j ∧
      IsFundamentalCoordinateSystem p χ x δ ∧ specOver.map t ≫ T.inclusion 1 = j ∧
      IsPrimitiveRoot (f (t (T.character 1))) p ∧
      -Real.logb p ‖ιₚ (f (t (T.character 1))) - 1‖ = 1 / ((p : ℝ) - 1) ∧
      (∀ i, f (x i) ≠ 0 ∧ -Real.logb p ‖ιₚ (f (x i))‖ = New.CarryWeight.radius p r (fun n ↦
        ((Finset.univ.filter fun l : InfinitePlace (P.E s) ↦ ∀ a : 𝓞 (P.E s),
          reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ (n : Fin r).val).card : ℚ) /
          (w.asIdeal.ramificationIdx ℤ : ℚ)) i.val) ∧
      IsLieChart A (𝟙 _) U z m ∧ ∃ hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y,
      IsGeometricKernelEvaluation T t j w.asIdeal f x Y z ∧
      ∃ (L : (𝓞 (P.E s) ⧸ w.asIdeal) →ₙ* (MvPowerSeries (Fin d) (valRingCp p) →ₐ[valRingCp p]
          MvPowerSeries (Fin d) (valRingCp p))) (H : Fin r → MvPowerSeries (Fin d) (valRingCp p)),
      IsTameKernelLiftFamily (Φ τ) χ x j hY L H ∧ ReadsTameKernelJets x j Y H ∧
      HasUniformizerTangentTests (Φ τ) χ m L H ∧
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      (∀ u, IsLocalRing.residue R (χ u) = cmPrimeResidue p (Φ τ) u) ∧
      ∃ v : InfinitePlace (P.E s) → Fin d → R, HasMarkedEigenbasis (Φ τ) χ m L v r ∧
        ∀ l : InfinitePlace (P.E s), ∃ (i : Fin d) (c : ℂ), v l i = 1 ∧ c ≠ 0 ∧
        D (Pi.single (l, ()) c) = (algebraMap R ℂ) ∘ v l ∧
        HasMarkedTameLinearPart r (Φ τ) (Φ l) χ (v l) L ∧
        (∀ k : Fin r, (∀ a, reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ k.val) →
          letI := geometricChartAlgebra p
          IsUnit (∑ i, MvPowerSeries.coeff (Finsupp.single i 1) (H k) * algebraMap R (valRingCp p) (v l i))) ∧
        New.Raynaud.IsMarkedKernelColumn w.asIdeal j (𝟙 _) z m (integralCMEmbedding p (Φ l))
          (v l) (Pi.single i 1) := by
  let := G.action
  obtain ⟨B,j,grp,act,kernel,columns,r,χ,x,δ,f,Ψ,T,t,card,lift,coords,_,_,square,prim,val,radii,occupied,_⟩ :=
    G.hasMarkedCartierTowerAt p (Φ τ)
  let := grp
  let := act
  obtain ⟨U,z,m,D,chart,⟨Y,hY,_⟩,basis⟩ := columns
  have read := occupied ⟨0,τ,fun a ↦ by simp⟩
  have dim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (.of_hasPullback G.principal.group.hom (integralBase L.val.toRingHom p)) G.relativeDimension
  obtain ⟨L,H,family,jets⟩ := kernel.exists_tameKernelLiftFamily coords hY dim
  have sep := jets.separates family.2.1 kernel.2.2.2.2.1 chart hY
  refine ⟨B,j,grp,act,r,χ,x,δ,f,Ψ,T,t,U,z,m,D,Y,kernel,coords,square,prim,val,radii,
    chart,hY,read _ U z chart.isEtaleChart Y hY,L,H,family,jets,
    sep.hasUniformizerTangentTests chart hY family card lift,card,lift,?_⟩
  choose i v c vi nz read eig column using basis
  have tame l := markedTameLinearPart chart hY L family.1 card lift (Φ l) (v l) (eig l)
  exact ⟨v,hasMarkedEigenbasis card lift D v c nz read eig tame,
    fun l ↦ ⟨i l,c l,vi l,nz l,read l,tame l,family.unit_marked_gradient sep card lift (Φ l) (v l) (vi l) (eig l) (tame l),column l⟩⟩

end ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage
