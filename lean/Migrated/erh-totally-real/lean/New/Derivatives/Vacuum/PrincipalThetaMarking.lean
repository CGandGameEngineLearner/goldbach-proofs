import New.Derivatives.Vacuum.SignedThetaPushforward

/-! # The signed divisor after principalizing the theta line -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New New.Variety New.Space
open scoped MonoidalCategory Classical Topology

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K T : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

private abbrev base (i : K ≤ T) := specMap (ringOfIntegersIncl i)
private abbrev proj (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (i : K ≤ T) :=
  pullback.fst M.group.hom (base i)

private theorem complex_comp (i : K ≤ T) :
    complexBase T.val.toRingHom ≫ base i = complexBase K.val.toRingHom := by
  rw [complexBase, base, specMap, specMap, ← Spec.map_comp]
  rfl

/-- The same geometric complex points before and after enlarging the marked coefficient field. -/
private def pointsOver (i : K ≤ T) :
    (Over.mk (complexBase T.val.toRingHom) ⟶ PrincipalThetaModel.groupOver M.group i) ≃+
      (Over.mk (complexBase K.val.toRingHom) ⟶ M.group) := by
  let h := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (base i)
  let e : Over.mk (complexBase K.val.toRingHom) ≅
      (Over.map (base i)).obj (Over.mk (complexBase T.val.toRingHom)) :=
    Over.isoMk (Iso.refl _) (by simpa using complex_comp i)
  let q := h.pointEquiv (T := Over.mk (complexBase T.val.toRingHom))
  exact { toFun := fun x ↦ e.hom ≫ q x
          invFun := fun y ↦ q.symm (e.inv ≫ y)
          left_inv := fun x ↦ (congrArg q.symm (e.inv_hom_id_assoc (q x))).trans (q.symm_apply_apply x)
          right_inv := fun y ↦ (congrArg (e.hom ≫ ·) (q.apply_symm_apply _)).trans (e.hom_inv_id_assoc y)
          map_add' := fun x y ↦ (congrArg (e.hom ≫ ·) (q.map_add x y)).trans (comp_add _ _ _) }

private theorem pointsOver_left (i : K ≤ T)
    (x : Over.mk (complexBase T.val.toRingHom) ⟶ PrincipalThetaModel.groupOver M.group i) :
    (pointsOver i x).left = x.left ≫ proj M i := by
  change 𝟙 _ ≫ (x.left ≫ _) = _
  rw [Category.id_comp]
  rfl

private abbrev expOver {V : Type} [FinComplexSpace V] (i : K ≤ T)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) V) :=
  (pointsOver (M := M) i).symm.toAddMonoidHom.comp (markedExpMap (M := M) u)

private theorem expOver_projection {V : Type} [FinComplexSpace V] (i : K ≤ T)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) V) (z : V) :
    (expOver i u z).left ≫ proj M i = (markedExpMap u z).left := by
  rw [← pointsOver_left]
  exact congrArg CommaMorphism.left ((pointsOver i).apply_symm_apply _)

/-- Equivariance for the CM integers survives the field extension used to
principalize the generator. The two exponentials need only agree after the
projection of their marked complex points to the original good model. -/
theorem cm_marked_of_projection {E : Type} [Field E] [CMType E] [WeilData E]
    [ModuleObj (𝓞 E) M.group] (i : K ≤ T)
    (e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ M.group))
    (e' : (InfinitePlace E × Unit → ℂ) →+
      (Over.mk (complexBase T.val.toRingHom) ⟶ PrincipalThetaModel.groupOver M.group i))
    (eq : ∀ z, (e' z).left ≫ pullback.fst M.group.hom (specMap (ringOfIntegersIncl i)) = (e z).left)
    (cm : ∀ (b : 𝓞 E) z, e (cmActionFock E Unit b z) = b • e z) :
    ∀ (b : 𝓞 E) z, e' (cmActionFock E Unit b z) = b • e' z := by
  have point (z) : pointsOver (M := M) i (e' z) = e z :=
    Over.OverMorphism.ext ((pointsOver_left i (e' z)).trans (eq z))
  intro b z
  apply (pointsOver (M := M) i).injective
  rw [point, cm, ← point z]
  let g := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := M.group) (base i)
  let a : Over.mk (complexBase K.val.toRingHom) ≅
      (Over.map (base i)).obj (Over.mk (complexBase T.val.toRingHom)) :=
    Over.isoMk (Iso.refl _) (by simpa using complex_comp i)
  change b • (a.hom ≫ g.pointEquiv (e' z)) = a.hom ≫ g.pointEquiv (b • e' z)
  rw [map_smul, ModuleObj.comp_smul]

/-- The complex base-change comparison of marked group points preserves
the whole CM action on the original integral group. -/
theorem markedExpMap_cm {E : Type} [Field E] [CMType E] [WeilData E] [ModuleObj (𝓞 E) M.group]
    (v : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (cm : ∀ (b : 𝓞 E) z, v.expMap (cmActionFock E Unit b z) = b • v.expMap z) (b : 𝓞 E) (z) :
    markedExpMap (M := M) v (cmActionFock E Unit b z) = b • markedExpMap (M := M) v z := by
  let g := Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase K.val.toRingHom) (A := M.group)
  change (complexBaseIso K.val.toRingHom).hom ≫ g.pointEquiv (v.expMap _) =
    b • ((complexBaseIso K.val.toRingHom).hom ≫ g.pointEquiv (v.expMap z))
  rw [cm, map_smul, ModuleObj.comp_smul]

private theorem parallelogramOver (i : K ≤ T) (par : M.line.picClass.ParallelogramLaw) :
    (PrincipalThetaModel.lineOver M.group M.line i).picClass.ParallelogramLaw := by
  let h := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (base i)
  intro U x y
  have eq (z : U ⟶ PrincipalThetaModel.groupOver M.group i) :
      (PrincipalThetaModel.lineOver M.group M.line i).picClass.atPoint z =
        M.line.picClass.atPoint (h.pointEquiv z) := h.atPoint_picClass_pull z
  simp only [eq, map_add, map_sub, map_zero]
  exact par (h.pointEquiv x) (h.pointEquiv y)

variable [NumberField K] [NumberField T]

omit [NumberField K] in
/-- Changing from a pulled-back Cartier section to the integral generator multiplies
its local analytic equations by one nonzero scalar at the marked place. -/
private theorem divisorOver {E : Type} [Field E] [CMType E] [WeilData E]
    (i : K ≤ T) (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace E × Unit → ℂ)) {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (divisor : HasVacuumThetaDivisor (M := M) (markedExpMap u) S)
    (par : M.line.picClass.ParallelogramLaw) (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    (b : Module.Basis Unit (𝓞 T) ((PrincipalThetaModel.lineOver M.group M.line i).H0 (𝓞 T))) :
    let D := PrincipalThetaModel.ofBaseChange M.group M.line i M.rigidification M.rigidified symm b
    HasVacuumThetaDivisor (M := D.model (parallelogramOver i par)) (expOver i u) D.section := by
  let v := pullSections (X := M.group) (X' := PrincipalThetaModel.groupOver M.group i)
    (f := proj M i) (ringOfIntegersIncl i) pullback.condition
    (rfl : PrincipalThetaModel.lineOver M.group M.line i = M.line.pull (proj M i)) (integralSection hS)
  let a := b.repr v ()
  have hv : a • b () = v := by simpa [a] using b.sum_repr v
  have values (w) (j : M.chart) (hit : LandsIn (markedExpMap u w).left (M.line.opens j)) :
      S j _ (markedExpMap u w).left = (a : ℂ) * (b ()).val j _ (expOver i u w).left := by
    have h := congrArg (fun s : (PrincipalThetaModel.lineOver M.group M.line i).H0 (𝓞 T) ↦
      s.val j (CommRingCat.of ℂ) (expOver i u w).left) hv
    change (Spec.preimage ((expOver i u w).left ≫ (PrincipalThetaModel.groupOver M.group i).hom)).hom a *
      (b ()).val j _ _ = (integralSection hS).val j _ ((expOver i u w).left ≫ proj M i) at h
    rw [Over.w (expOver i u w), expOver_projection] at h
    simp only [Over.mk_hom, complexBase, specMap, Spec.preimage_map, CommRingCat.hom_ofHom, RingHom.comp_apply,
      integralSection, ite_eq_left hit] at h
    exact h.symm
  have ha : (a : ℂ) ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.mp (stdSpace E Unit).entireTheta_vacElem_ne_zero
    obtain ⟨j, hj, c, _, _, _, he⟩ := divisor z
    intro eq
    exact hz (he.self_of_nhds.1.trans (by rw [values z j hj, eq, zero_mul, mul_zero]; rfl))
  have hol := (markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit
    (complexBase K.val.toRingHom) (A := M.group)) u).1
  dsimp only
  intro z
  obtain ⟨j, hj, c, d, hc, hd, he⟩ := divisor z
  refine ⟨j, ?_, fun w ↦ c w * a, fun w ↦ d w / a, hc.mul analyticAt_const,
    hd.div analyticAt_const ha, ?_⟩
  · change LandsIn ((expOver i u z).left ≫ proj M i) (M.line.opens j)
    rwa [expOver_projection]
  filter_upwards [he, (hol z (PointFn.isRegularOn_ofSection 0) hj).1] with w hw hit
  refine ⟨?_, ?_⟩
  · change _ = (c w * (a : ℂ)) * (b ()).val j _ (expOver i u w).left
    rw [mul_assoc, ← values w j hit]
    exact hw.1
  · change (b ()).val j _ (expOver i u w).left = (d w / (a : ℂ)) * _
    rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm _ (a : ℂ), ← values w j hit]
    exact hw.2

/-- Transport a uniformisation through an additive identification of complex points
induced in both directions by morphisms of the schemes. -/
private def transportUniformisation {V : Type} [FinComplexSpace V]
    {A B : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [AddObj B]
    (u : Uniformisation A V) (e : ComplexPoint A ≃+ ComplexPoint B)
    (f : A.left ⟶ B.left) (g : B.left ⟶ A.left)
    (hf : ∀ x, (e x).left = x.left ≫ f) (hg : ∀ y, (e.symm y).left = y.left ≫ g) :
    Uniformisation B V where
  expMap := e.toAddMonoidHom.comp u.expMap
  lattice := u.lattice
  surjective := e.surjective.comp u.surjective
  eq_zero_iff z := (u.eq_zero_iff z).trans (map_eq_zero_iff e e.injective).symm
  immersive z := by
    have front : atGeneric (e.toAddMonoidHom.comp u.expMap) = fun x ↦ (u.expMap x).left ≫ f :=
      funext fun x ↦ hf (u.expMap x)
    have back (x : V) : (e (u.expMap x)).left ≫ g = (u.expMap x).left :=
      (hg _).symm.trans (congrArg CommaMorphism.left (e.symm_apply_apply _))
    refine ⟨front ▸ (u.holomorphicAt z).comp_hom f, fun v hv ↦ (u.immersive z).2 v ?_⟩
    have hj := (show IsJet _ _ _ _ from hv).comp_hom g
    simpa only [atGeneric_eq, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Category.assoc, back] using hj
  universal γ hγ := by
    have eq : atGeneric (e.symm.toAddMonoidHom.comp γ) = fun x ↦ (γ x).left ≫ g :=
      funext fun x ↦ hg (γ x)
    obtain ⟨F, hF⟩ := u.universal (e.symm.toAddMonoidHom.comp γ) (eq ▸ hγ.comp_hom g)
    exact ⟨F, fun x ↦ (congrArg e (hF x)).trans (e.apply_symm_apply _)⟩

omit [NumberField K] in
private theorem uniformisationOver {V : Type} [FinComplexSpace V] (i : K ≤ T)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) V)
    (par : M.line.picClass.ParallelogramLaw) (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    (b : Module.Basis Unit (𝓞 T) ((PrincipalThetaModel.lineOver M.group M.line i).H0 (𝓞 T))) :
    let D := PrincipalThetaModel.ofBaseChange M.group M.line i M.rigidification M.rigidified symm b
    let N := D.model (parallelogramOver i par)
    ∃ u' : Uniformisation ((Over.pullback (complexBase T.val.toRingHom)).obj N.group) V,
      u'.lattice = u.lattice ∧ markedExpMap (M := N) u' = expOver i u := by
  let D := PrincipalThetaModel.ofBaseChange M.group M.line i M.rigidification M.rigidified symm b
  let Bmodel := D.model (parallelogramOver i par)
  let B := Bmodel.group
  let BC := (Over.pullback (complexBase T.val.toRingHom)).obj B
  let hA := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := M.group)
  let hB := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase T.val.toRingHom) (A := B)
  let q := pullback.fst B.hom (complexBase T.val.toRingHom)
  have sq : IsPullback (q ≫ proj M i) BC.hom M.group.hom (complexBase K.val.toRingHom) := by
    rw [← complex_comp i]
    exact (IsPullback.of_hasPullback B.hom (complexBase T.val.toRingHom)).paste_horiz
      (IsPullback.of_hasPullback M.group.hom (base i))
  let I := sq.isoPullback
  let e := (complexPointEquiv (M := M) hA).trans (pointsOver i).symm
  let t := complexPointEquiv (σ := T.val.toRingHom) (M := Bmodel) hB
  let E := e.trans t.symm
  have projEq (y : ComplexPoint BC) : (E.symm y).left ≫ pullback.fst M.group.hom (complexBase K.val.toRingHom) =
      y.left ≫ q ≫ proj M i := by
    calc
      _ = (complexPointEquiv (M := M) hA (E.symm y)).left :=
        (complexPointEquiv_left (M := M) (σ := K.val.toRingHom) hA _).symm
      _ = (pointsOver (M := M) i (t y)).left :=
        congrArg CommaMorphism.left ((complexPointEquiv (M := M) hA).apply_symm_apply _)
      _ = (t y).left ≫ proj M i := pointsOver_left i _
      _ = (y.left ≫ q) ≫ proj M i :=
        congrArg (· ≫ proj M i) (complexPointEquiv_left (M := Bmodel) (σ := T.val.toRingHom) hB y)
      _ = _ := Category.assoc _ _ _
  have invEq (y : ComplexPoint BC) : (E.symm y).left = y.left ≫ I.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, sq.isoPullback_hom_fst]
      exact projEq y
    · rw [Category.assoc, sq.isoPullback_hom_snd]
      exact (Over.w (E.symm y)).trans (Over.w y).symm
  have fwdEq (x) : (E x).left = x.left ≫ I.inv := by
    have h := (invEq (E x)).symm.trans (congrArg CommaMorphism.left (E.symm_apply_apply _))
    calc
      _ = ((E x).left ≫ I.hom) ≫ I.inv := by
        rw [Category.assoc, I.hom_inv_id]
        exact (Category.comp_id (E x).left).symm
      _ = _ := congrArg (· ≫ I.inv) h
  refine ⟨transportUniformisation u E I.inv I.hom fwdEq invEq, rfl, ?_⟩
  ext1 z
  exact t.apply_symm_apply _

/-- A principalizing extension carrying the original period lattice and signed divisor,
with a primitive degree-one section at every finite place of every further field. -/
def HasMarkedPrincipalization {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ))
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line) : Prop :=
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : L ≤ T),
        ∃ b : Module.Basis Unit (𝓞 T) ((PrincipalThetaModel.lineOver M.group M.line (h.trans j)).H0 (𝓞 T)),
          let D := PrincipalThetaModel.ofBaseChange M.group M.line (h.trans j) M.rigidification M.rigidified symm b
          ∃ (par' : D.line.picClass.ParallelogramLaw)
            (u' : Uniformisation ((Over.pullback (complexBase T.val.toRingHom)).obj D.group)
              (InfinitePlace (P.E n) × Unit → ℂ)),
            u'.lattice = realLattice (P.E n) Unit ∧
            (∀ z, (markedExpMap (M := D.model par') u' z).left ≫ pullback.fst M.group.hom
              (specMap (ringOfIntegersIncl (h.trans j))) = (markedExpMap u z).left) ∧
            HasSignedThetaDivisor (P := P) (n := n) (M := D.model par') (markedExpMap u') D.section ∧
            ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], reducedPowerSection (M := D.model par')
              (σ := T.val.toRingHom) (p := p) (N := 1) D.isSection ≠ 0

omit [NumberField K] in
/-- Transport the signed marking on the basis specified over the larger field. -/
theorem exists_marking_of_basisOver {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit) {S : M.chart → PointFn M.X}
    (hS : M.line.IsSection S) (hdiv : HasSignedThetaDivisor (P := P) (n := n) (M := M) (markedExpMap u) S)
    (par : M.line.picClass.ParallelogramLaw) (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    {T : IntermediateField ℚ ℂ} [NumberField T] (i : K ≤ T)
    (b : Module.Basis Unit (𝓞 T) ((PrincipalThetaModel.lineOver M.group M.line i).H0 (𝓞 T))) :
    let D := PrincipalThetaModel.ofBaseChange M.group M.line i M.rigidification M.rigidified symm b
    ∃ (law : D.line.picClass.ParallelogramLaw) (v : Uniformisation
        ((Over.pullback (complexBase T.val.toRingHom)).obj D.group) (P.Φ n × Unit → ℂ)),
      v.lattice = realLattice (P.E n) Unit ∧
      (∀ z, (markedExpMap (M := D.model law) v z).left ≫
        pullback.fst M.group.hom (specMap (ringOfIntegersIncl i)) = (markedExpMap u z).left) ∧
      HasSignedThetaDivisor (P := P) (n := n) (M := D.model law) (markedExpMap v) D.section ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], reducedPowerSection (M := D.model law)
        (σ := T.val.toRingHom) (p := p) (N := 1) D.isSection ≠ 0 := by
  let D := PrincipalThetaModel.ofBaseChange M.group M.line i M.rigidification M.rigidified symm b
  obtain ⟨u', lat', exp_eq⟩ := uniformisationOver i u par symm b
  refine ⟨parallelogramOver i par, u', lat'.trans lat, ?_, ?_,
    D.reduced_ne_zero T.val.toRingHom (parallelogramOver i par)⟩
  · intro z
    rw [exp_eq]
    exact expOver_projection i u z
  · rw [exp_eq]
    exact divisorOver i u hS hdiv par symm b

/-- Principalization on the marked complex half-ideal. The new generator has the signed
vacuum divisor on the lift of the original exponential and is primitive in degree one
on every finite fibre. The same principalizing extension works over every larger field. -/
theorem exists_marked_principalModel_of_signedThetaDivisor {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit) {S : M.chart → PointFn M.X}
    (hS : M.line.IsSection S) (hdiv : HasSignedThetaDivisor (P := P) (n := n) (M := M) (markedExpMap u) S)
    (par : M.line.picClass.ParallelogramLaw) (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line) :
    HasMarkedPrincipalization (P := P) (n := n) u symm := by
  obtain ⟨L, _, h, gen⟩ := exists_principalModel_of_signedThetaDivisor u lat hS hdiv symm
  refine ⟨L, inferInstance, h, ?_⟩
  intro T _ j
  obtain ⟨b, _⟩ := gen T j
  exact ⟨b, exists_marking_of_basisOver u lat hS hdiv par symm (h.trans j) b⟩

open ThetaPushforward

/-- Lift the very same marked complex point to the generic fibre over its field of definition. -/
def markedGenericPoint (x : Over.mk (complexBase K.val.toRingHom) ⟶ M.group) :
    Spec (CommRingCat.of ℂ) ⟶ (schemeOver (S := K) M.group).left :=
  pullback.lift x.left (specMap K.val.toRingHom) (by
    rw [Over.w, specMap, specMap, ← Spec.map_comp]
    rfl)

/-- The analytic signed divisor evaluated on a degree-one algebraic section over the
generic field. The chart and the complex point come from the same integral model. -/
def HasGenericSignedThetaDivisor {E : Type} [Field E] [CMType E] [WeilData E]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace E × Unit → ℂ)) (s : (lineOver (S := K) M.group M.line).H0 K) : Prop :=
  ∀ z, ∃ i, LandsIn (markedExpMap u z).left (M.line.opens i) ∧
    ∃ a b : (InfinitePlace E × Unit → ℂ) → ℂ, AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧
      ∀ᶠ w in 𝓝 z, entireTheta (stdSpace E Unit).vacElem w = a w * s.val i _ (markedGenericPoint (markedExpMap u w)) ∧
        s.val i _ (markedGenericPoint (markedExpMap u w)) = b w * entireTheta (stdSpace E Unit).vacElem w

/-- Clearing a single integral denominator preserves the signed divisor on the marked
exponential, including at all of its zeroes. -/
theorem exists_integral_section_of_generic_signedDivisor {E : Type} [Field E] [CMType E] [WeilData E]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace E × Unit → ℂ)) (s : (lineOver (S := K) M.group M.line).H0 K)
    (div : HasGenericSignedThetaDivisor u s) :
    ∃ v : M.line.H0 (𝓞 K), HasVacuumThetaDivisor (M := M) (markedExpMap u) v.val := by
  have : CompactSpace M.X := QuasiCompact.compactSpace_of_compactSpace M.group.hom
  obtain ⟨d, v, hv⟩ := exists_integral_multiple M.group M.line s
  let c : ℂ := K.val.toRingHom (algebraMap (𝓞 K) K d)
  have hc : c ≠ 0 := K.val.injective.ne (IsFractionRing.injective (𝓞 K) K |>.ne (nonZeroDivisors.ne_zero d.property))
  have reading (i : M.chart) (x : Over.mk (complexBase K.val.toRingHom) ⟶ M.group) :
      v.val i _ x.left = c * s.val i _ (markedGenericPoint x) := by
    let y := markedGenericPoint x
    have h := congrArg (fun w : (lineOver (S := K) M.group M.line).H0 K ↦ w.val i (CommRingCat.of ℂ) y) hv
    change (Spec.preimage (y ≫ (schemeOver M.group).hom)).hom 1 * v.val i _ (y ≫ projection M.group) =
      (Spec.preimage (y ≫ (schemeOver M.group).hom)).hom (algebraMap (𝓞 K) K d) * s.val i _ y at h
    have hfst : y ≫ projection M.group = x.left := pullback.lift_fst ..
    have hsnd : y ≫ (schemeOver M.group).hom = specMap K.val.toRingHom := pullback.lift_snd ..
    simpa only [hfst, hsnd, specMap, Spec.preimage_map, CommRingCat.hom_ofHom, map_one, one_mul] using h
  refine ⟨v, fun z ↦ ?_⟩
  obtain ⟨i, h, a, b, ha, hb, eq⟩ := div z
  refine ⟨i, h, fun w ↦ a w / c, fun w ↦ c * b w, ha.div analyticAt_const hc, analyticAt_const.mul hb, ?_⟩
  filter_upwards [eq] with w hw
  rw [reading, ← mul_assoc, div_mul_cancel₀ _ hc, mul_assoc, ← hw.2]
  exact ⟨hw.1, rfl⟩

/-- A signed algebraic section on the generic fibre suffices to produce a marked
primitive integral generator after one finite extension and all further extensions. -/
theorem exists_marked_principalModel_of_generic_signedDivisor {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit) (s : (lineOver (S := K) M.group M.line).H0 K)
    (div : HasGenericSignedThetaDivisor u s) (par : M.line.picClass.ParallelogramLaw)
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line) :
    HasMarkedPrincipalization (P := P) (n := n) u symm := by
  obtain ⟨v, hv⟩ := exists_integral_section_of_generic_signedDivisor u s div
  exact exists_marked_principalModel_of_signedThetaDivisor u lat v.property.1 hv par symm

/-- A single nonzero algebraic section on the complex fibre suffices on the
marked signed charts. A basis coefficient descends to the generic field and one
denominator extends it over the good model. Its signed theta function then
identifies its divisor and principalization produces the primitive generator. -/
theorem exists_marked_principalModel_of_geometric_section {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (C : SignedCharts K.val.toRingHom M (P.E n)) (marked : C.expMap = markedExpMap u)
    (s : (lineOver (S := ℂ) M.group M.line).H0 ℂ)
    (hs : s ≠ 0) (par : M.line.picClass.ParallelogramLaw)
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line) :
    HasMarkedPrincipalization (P := P) (n := n) u symm := by
  have : CompactSpace M.X := QuasiCompact.compactSpace_of_compactSpace M.group.hom
  obtain ⟨v, hv⟩ := exists_nonzero_of_geometric_section (F := K) M.group M.line s hs
  have surj := (markedExpMapOfBaseChange_spec (M := M) (Variety.isGroupBaseChange_counit
    (complexBase K.val.toRingHom) (A := M.group)) u).2.2
  have hdiv := C.hasSignedThetaDivisor_of_nonzeroSection (P := P) (n := n) (marked ▸ surj) v hv
  exact exists_marked_principalModel_of_signedThetaDivisor u lat v.property.1 (marked ▸ hdiv) par symm

end ERH.VacuumDescent.CubicalFibreModel
