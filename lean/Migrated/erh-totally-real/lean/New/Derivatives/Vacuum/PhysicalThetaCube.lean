import Lib.Shimura.Uniformisation.Square
import New.Derivatives.Vacuum.GeometricThetaCube

/-! # The theorem of the cube on the physical marked complex group -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.ThetaTori
open MonoidalCategory CartesianMonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {S : Scheme} {A : Over S} [IsAbelianScheme A] {K : Type} [Finite K]
  {H : LineBundle A.left K}

private abbrev segre (H : LineBundle A.left K) :=
  (H.pull (fst A A).left).mul (H.pull (snd A A).left)

omit [IsAbelianScheme A] [Finite K] in
private theorem square_embedding (emb : H.IsProjEmbedding A.hom) :
    (segre H).IsProjEmbedding (A ⊗ A).hom := by
  have p : IsPullback (fst A A).left (snd A A).left A.hom A.hom := IsPullback.of_hasPullback ..
  simpa only [Over.w] using (emb.of_isPullback p).mul emb

omit [Finite K] in
private theorem square_parallelogram (par : H.picClass.ParallelogramLaw) :
    Pic.ParallelogramLaw (A := A ⊗ A) (segre H).picClass := by
  intro T x y
  have left := par (x ≫ fst A A) (y ≫ fst A A)
  have right := par (x ≫ snd A A) (y ≫ snd A A)
  simp only [segre, LineBundle.picClass_mul, ← Pic.pull_picClass, Pic.atPoint, map_add,
    ← Pic.pull_comp, ← Over.comp_left, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
  dsimp only [Pic.atPoint] at left right
  linear_combination (norm := module) left + right

variable {Q : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Q] {Y J I : Type}
  [Fintype Y] [Finite J] [Finite I] {N : LineBundle Q.left J} {L : LineBundle Q.left I}

/-- Mumford's eight-term identity on all scheme-valued points of the actual
complex group, for every finite algebraic theta presentation with arbitrary
characteristic. The source of the universal equality is a product of two
squares; the fourth coordinate is set to zero on pullback. -/
theorem cubeLaw_of_thetaCoords (u : Uniformisation Q (Y → ℂ)) (emb : N.IsProjEmbedding Q.hom)
    (par : N.picClass.ParallelogramLaw) {B : RealComplexForm (Y → ℂ)} {χ : (Y → ℂ) → ℂ}
    {a : (Y → ℂ) → I → ℂ} (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) L B χ a) :
    L.picClass.CubeLaw := by
  let P := Q ⊗ Q
  let : IsAbelianScheme P := IsAbelianScheme.prod
  let U := P ⊗ P
  let : IsAbelianScheme U := IsAbelianScheme.prod
  let E := u.square emb
  have pEmb := square_embedding emb
  let v := E.square pEmb
  let x : U ⟶ Q := fst P P ≫ fst Q Q
  let y : U ⟶ Q := fst P P ≫ snd Q Q
  let z : U ⟶ Q := snd P P ≫ fst Q Q
  let j (a b : Fin 2) : (Fin 2 × (Fin 2 × Y) → ℂ) →L[ℂ] (Y → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (a,b,i)
  have hx (w) : u.expMap (j 0 0 w) = v.expMap w ≫ x := by
    dsimp only [x, v, j]
    rw [← Category.assoc, E.square_expMap_fst pEmb, u.square_expMap_fst emb]
    rfl
  have hy (w) : u.expMap (j 0 1 w) = v.expMap w ≫ y := by
    dsimp only [y, v, j]
    rw [← Category.assoc, E.square_expMap_fst pEmb, u.square_expMap_snd emb]
    rfl
  have hz (w) : u.expMap (j 1 0 w) = v.expMap w ≫ z := by
    dsimp only [z, v, j]
    rw [← Category.assoc, E.square_expMap_snd pEmb, u.square_expMap_fst emb]
    rfl
  have universal := theta_cube_at_linear_maps u v (square_embedding pEmb)
    (square_parallelogram (square_parallelogram par)) h x y z (j 0 0) (j 0 1) (j 1 0) hx hy hz
  intro T a b c
  let t : T ⟶ U := lift (lift a b) (lift c 0)
  have ev (f : U ⟶ Q) : L.picClass.atPoint (t ≫ f) = (L.picClass.atPoint f).pull t.left := by
    rw [Pic.atPoint, Pic.atPoint, Over.comp_left, Pic.pull_comp]
  have eqn := congrArg (Pic.pull t.left) universal
  simpa only [map_add, ← ev, comp_add, comp_zero, t, x, y, z, lift_fst_assoc, lift_snd_assoc,
    lift_fst, lift_snd] using eqn

omit [Finite I] in
/-- The primitive class inherits the cube from its cubic and quadratic systems. -/
theorem IsThetaQuotient.cubeLaw (u : Uniformisation Q (Y → ℂ)) (emb : N.IsProjEmbedding Q.hom)
    (par : N.picClass.ParallelogramLaw) {B : RealComplexForm (Y → ℂ)} {χ : (Y → ℂ) → ℂ}
    (quot : IsThetaQuotient u L B χ) : L.picClass.CubeLaw := by
  obtain ⟨J, K, _, _, U, D, a, b, ⟨up⟩, ⟨lo⟩, cls⟩ := quot
  intro T x y z
  have hi := cubeLaw_of_thetaCoords u emb par up x y z
  have low := cubeLaw_of_thetaCoords u emb par lo x y z
  simp only [cls, Pic.atPoint, map_sub] at hi low ⊢
  linear_combination (norm := module) hi - low

open NumberField New.Space ERH.VacuumDescent.AppellHumbertLine

/-- The specified holomorphic frame determines a rigidification of the
original algebraic line at the chosen complex point. The given frame and
the global Weil section keep their original normalization. -/
theorem exists_rigidification_of_coverFrame {V : Type} [FinComplexSpace V] {X : Scheme}
    {I : Type} {p : V → (Spec (CommRingCat.of ℂ) ⟶ X)} {L : LineBundle X I}
    (F : CoverFrame p L) (z : V) :
    ∃ r : I → PointFn (Spec (CommRingCat.of ℂ)), (L.pull (p z)).IsFrame r ∧
      ∀ j, LandsIn (p z) (L.opens j) → F.value z j * r j _ (𝟙 _) = 1 := by
  let N := L.pull (p z)
  obtain ⟨t, ht⟩ := N.exists_isFrame_of_picClass_eq_zero (Pic.eq_zero_of_isLocalRing _)
  obtain ⟨i, hi⟩ := L.exists_landsIn (p z)
  have lands {j} (hj : LandsIn (p z) (L.opens j)) : LandsIn (𝟙 _) (N.opens j) :=
    landsIn_preimage.mpr (by simpa using hj)
  let c := F.value z i * t i _ (𝟙 _)
  have hc : c ≠ 0 := mul_ne_zero (F.nonzero z i hi) (ht.2 i _ _ (lands hi)).ne_zero
  let r (j : I) (B : CommRingCat) (x : Spec B ⟶ Spec (CommRingCat.of ℂ)) :=
    (Spec.preimage x).hom c⁻¹ * t j B x
  refine ⟨r, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j B D f x hx
    simp [r, ht.1.1 j f x hx]
  · intro j k B x hj hk
    simp only [r, ht.1.2 j k B x hj hk]
    ring
  · intro j B x hj
    exact ((hc.isUnit.inv).map (Spec.preimage x).hom).mul (ht.2 j B x hj)
  · intro j hj
    have tr := ht.1.2 i j _ _ (lands hi) (lands hj)
    change t i _ (𝟙 _) = L.transition i j _ (𝟙 _ ≫ p z) * t j _ (𝟙 _) at tr
    rw [Category.id_comp] at tr
    have prod : c = F.value z j * t j _ (𝟙 _) := by
      rw [← F.transition z i j hi hj, mul_assoc, ← tr]
    simp only [r, Spec.preimage_id]
    change F.value z j * (c⁻¹ * t j _ (𝟙 _)) = 1
    rw [mul_left_comm, ← prod, inv_mul_cancel₀ hc]


omit [Finite I] in
/-- The Fock Hermitian adjunction is the Rosati identity in the Picard
group of the physical square. Pullback along a test pair gives the
identity on every test scheme. -/
theorem IsThetaQuotient.pairing_cm {E : Type} [Field E] [CMType E] [WeilData E] [ModuleObj (𝓞 E) Q]
    (u : Uniformisation Q (InfinitePlace E × Unit → ℂ))
    (cm : ∀ (a : 𝓞 E) z, u.expMap (cmActionFock E Unit a z) = a • u.expMap z)
    (emb : N.IsProjEmbedding Q.hom) (par : N.picClass.ParallelogramLaw)
    {χ : (InfinitePlace E × Unit → ℂ) → ℂ} (quot : IsThetaQuotient u L (fockForm _) χ)
    (b : 𝓞 E) {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ Q) :
    L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y) := by
  let : IsAbelianScheme (Q ⊗ Q) := IsAbelianScheme.prod
  let v := u.square emb
  let F (i : Fin 2) : (Fin 2 × (InfinitePlace E × Unit) → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (i,j)
  have hx (w) : u.expMap (F 0 w) = v.expMap w ≫ fst Q Q := (u.square_expMap_fst emb w).symm
  have hy (w) : u.expMap (F 1 w) = v.expMap w ≫ snd Q Q := (u.square_expMap_snd emb w).symm
  have act {f : (Fin 2 × (InfinitePlace E × Unit) → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ)}
      {p : Q ⊗ Q ⟶ Q} (a : 𝓞 E) (hf : ∀ w, u.expMap (f w) = v.expMap w ≫ p) (w) :
      u.expMap (((cmActionFock E Unit a).comp f) w) = v.expMap w ≫ (a • p) := by
    rw [ContinuousLinearMap.comp_apply, cm, hf, ModuleObj.comp_smul]
  have finitePair {K : Type} [Finite K] {M : LineBundle Q.left K} {m : ℕ}
      {ψ : (InfinitePlace E × Unit → ℂ) → ℂ} {a : (InfinitePlace E × Unit → ℂ) → K → ℂ}
      (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) M (m • fockForm _) ψ a) :
      M.picClass.pairing (b • fst Q Q) (snd Q Q) = M.picClass.pairing (fst Q Q) (star b • snd Q Q) := by
    apply theta_pairing_eq_of_adjoint_lifts u v (square_embedding emb) (square_parallelogram par)
      h (act b hx) hy hx (act (star b) hy)
    · intro s t
      change m • fockForm _ (cmActionFock E Unit b _) _ = m • fockForm _ _ (cmActionFock E Unit (star b) _)
      rw [(isHermitianAction_realLattice E Unit).adjoint]
      rfl
    · intro s t
      change m • fockForm _ _ (cmActionFock E Unit b _) = m • fockForm _ (cmActionFock E Unit (star b) _) _
      rw [(isHermitianAction_realLattice E Unit).adjoint, star_star]
      rfl
  obtain ⟨J, K, _, _, U, D, a, d, ⟨hi⟩, ⟨lo⟩, cls⟩ := quot
  have top := finitePair hi
  have bot := finitePair lo
  have pair : L.picClass.pairing (b • fst Q Q) (snd Q Q) = L.picClass.pairing (fst Q Q) (star b • snd Q Q) := by
    simp only [cls, Pic.pairing, Pic.atPoint, map_sub] at top bot ⊢
    linear_combination (norm := module) top - bot
  have nat (p q : Q ⊗ Q ⟶ Q) : (L.picClass.pairing p q).pull (lift x y).left =
      L.picClass.pairing (lift x y ≫ p) (lift x y ≫ q) := by
    simp only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp, ← Over.comp_left, comp_add, comp_zero]
  simpa only [nat, ModuleObj.comp_smul, lift_fst, lift_snd] using congrArg (Pic.pull (lift x y).left) pair

/-- On the signed half-ideal line the origin trivialization, CM adjunction,
cube, parallelogram and the exact Weil section are simultaneous. -/
theorem exists_rigidifiedCMVacuum_on_projective_halfIdeal {E : Type} [Field E] [CMType E] [WeilData E]
    [ModuleObj (𝓞 E) Q] (v : Uniformisation Q (InfinitePlace E × Unit → ℂ)) (lat : v.lattice = realLattice E Unit)
    (cm : ∀ (a : 𝓞 E) z, v.expMap (cmActionFock E Unit a z) = a • v.expMap z)
    {J : Type} [Finite J] {N : LineBundle Q.left J} (emb : N.IsProjEmbedding Q.hom)
    (par : N.picClass.ParallelogramLaw) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle Q.left I)
      (F : CoverFrame (atGeneric (O := ℂ) v.expMap) L) (s : L.H0 ℂ),
      (∃ r : I → PointFn (Spec (CommRingCat.of ℂ)), (L.pull (v.expMap 0).left).IsFrame r ∧
        ∀ j, LandsIn (v.expMap 0).left (L.opens j) → F.value 0 j * r j _ (𝟙 _) = 1) ∧
      (∀ (a : 𝓞 E) {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ Q),
        L.picClass.pairing (a • x) y = L.picClass.pairing x (star a • y)) ∧
      L.picClass.CubeLaw ∧ L.picClass.ParallelogramLaw ∧
      HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) v.expMap) 2 ∧
      (L.pull (-𝟙 Q).left).IsIsomorphic L ∧
      (∀ x : ComplexPoint Q, (L.pull (translation x).left).picClass = L.picClass ↔ x = 0) ∧
      s ≠ 0 ∧ (∀ l ∈ idealLattice E Unit, ∀ z i,
        F.value (z + realImage l) i = ahMultiplier l z * F.value z i) ∧ ∀ z i,
        LandsIn (v.expMap z).left (L.opens i) →
          F.value z i * s.val i (.of ℂ) (v.expMap z).left = entireTheta (stdSpace E Unit).vacElem z := by
  obtain ⟨I, fi, L, F, s, quot, power, symm, rest⟩ := exists_signedThetaQuotient_on_projective_halfIdeal v lat emb par
  have cube := quot.cubeLaw v emb par
  refine ⟨I, fi, L, F, s, ?_, fun a _ x y ↦ quot.pairing_cm v cm emb par a x y,
    cube, .of_cubeLaw_of_isSymmetric cube (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr symm)),
    power, symm, rest⟩
  simpa only [atGeneric_eq] using exists_rigidification_of_coverFrame F 0

/-- The signed primitive line on the physical complex torus, with its cube, parallelogram,
quadratic system, translation stabilizer and original Weil section on the same witnesses. -/
theorem exists_signedCubicalVacuum_on_projective_halfIdeal {E : Type} [Field E] [CMType E] [WeilData E]
    (v : Uniformisation Q (InfinitePlace E × Unit → ℂ)) (lat : v.lattice = realLattice E Unit)
    {J : Type} [Finite J] {N : LineBundle Q.left J} (emb : N.IsProjEmbedding Q.hom)
    (par : N.picClass.ParallelogramLaw) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle Q.left I)
      (F : CoverFrame (atGeneric (O := ℂ) v.expMap) L) (s : L.H0 ℂ),
      L.picClass.CubeLaw ∧ L.picClass.ParallelogramLaw ∧
      HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) v.expMap) 2 ∧
      (L.pull (-𝟙 Q).left).IsIsomorphic L ∧
      (∀ x : ComplexPoint Q, (L.pull (translation x).left).picClass = L.picClass ↔ x = 0) ∧
      s ≠ 0 ∧ (∀ l ∈ idealLattice E Unit, ∀ z i,
        F.value (z + realImage l) i = ahMultiplier l z * F.value z i) ∧ ∀ z i,
        LandsIn (v.expMap z).left (L.opens i) →
          F.value z i * s.val i (.of ℂ) (v.expMap z).left = entireTheta (stdSpace E Unit).vacElem z := by
  obtain ⟨I, fi, L, F, s, quot, power, symm, rest⟩ := exists_signedThetaQuotient_on_projective_halfIdeal v lat emb par
  have cube := quot.cubeLaw v emb par
  exact ⟨I, fi, L, F, s, cube, .of_cubeLaw_of_isSymmetric cube
    (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr symm)), power, symm, rest⟩

end ERH.VacuumDescent.CubicalFibreModel
