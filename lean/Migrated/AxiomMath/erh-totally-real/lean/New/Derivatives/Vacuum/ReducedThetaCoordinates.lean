import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Lib.General.LinearAlgebra.Eigenvalues
import New.Derivatives.Vacuum.SpecialFibreThetaAction

/-! # Coordinates of the prime-to-characteristic theta group on a reduced division fibre -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New Module
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-- Translated copies of a common eigenfunctional give the coordinates on sections.
The eigencharacter of the initial functional is absorbed into the modulation characters. -/
private theorem exists_thetaCoordinates {k V A B : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    [AddCommGroup A] [Fintype A] [CommGroup B]
    (X : Multiplicative A →* (V ≃ₗ[k] V)) (Y : B →* (V ≃ₗ[k] V))
    (χ : A → B →* k) (hχ : Function.Injective χ)
    (comm : ∀ a b v, X (Multiplicative.ofAdd a) (Y b v) =
      χ a b • Y b (X (Multiplicative.ofAdd a) v))
    (hdim : finrank k V ≤ Fintype.card A) :
    ∃ (C : V ≃ₗ[k] (A → k)) (c : A → B →* k), Function.Injective c ∧
      ∀ a b v x, C (Y b (X (Multiplicative.ofAdd a) v)) x = C v (x + a) * c x b := by
  classical
  have : Nontrivial (Dual k V) := Module.finrank_pos_iff.mp (by
    rw [Subspace.dual_finrank_eq]
    exact finrank_pos)
  have : Nontrivial (⊤ : Submodule k (Dual k V)) :=
    (Submodule.topEquiv (R := k) (M := Dual k V)).symm.injective.nontrivial
  let T (b : B) : End k (Dual k V) := (Y b).toLinearMap.dualMap
  obtain ⟨e, -, f, -, hf, he⟩ := New.exists_eigenvector_of_commute T
    (S := (⊤ : Submodule k (Dual k V))) (fun _ _ _ ↦ trivial) (fun b d g _ ↦ by
      ext v
      change g (Y d (Y b v)) = g (Y b (Y d v))
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm])
    (U := ⊥) bot_ne_top
  have eval (b : B) (v : V) : f (Y b v) = e b * f v :=
    LinearMap.congr_fun (he b) v
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have he0 (b : B) : e b ≠ 0 := by
    intro h
    have hab := eval b ((Y b).symm v)
    simp [h, hv] at hab
  let ψ : B →* k :=
    { toFun := e
      map_one' := by
        apply mul_right_cancel₀ hv
        simpa using (eval 1 v).symm
      map_mul' := fun a b ↦ by
        apply mul_right_cancel₀ hv
        rw [← eval, map_mul, mul_apply_eq_comp, eval, eval, mul_assoc] }
  let l (a : A) : Dual k V := f.comp (X (Multiplicative.ofAdd a)).toLinearMap
  let c (a : A) : B →* k := χ a * ψ
  have hc : Function.Injective c := by
    intro a a' h
    apply hχ
    ext b
    exact mul_right_cancel₀ (he0 b) (DFunLike.congr_fun h b)
  have eig (a : A) (b : B) : T b (l a) = c a b • l a := by
    ext w
    change f (X (Multiplicative.ofAdd a) (Y b w)) = (χ a b * e b) * f (X (Multiplicative.ofAdd a) w)
    rw [comm, map_smul, eval, smul_eq_mul, mul_assoc]
  have independent : iSupIndep fun d : B → k ↦ ⨅ b, (T b).eigenspace (d b) :=
    iSupIndep.iInf _ fun b ↦ (T b).eigenspaces_iSupIndep
  have hmem (a : A) : l a ∈ ⨅ b, (T b).eigenspace (c a b) :=
    (Submodule.mem_iInf _).mpr fun b ↦ End.mem_eigenspace_iff.mpr (eig a b)
  have hne (a : A) : l a ≠ 0 := by
    intro hz
    have h := LinearMap.congr_fun hz ((X (Multiplicative.ofAdd a)).symm v)
    simp [l, hv] at h
  have hli : LinearIndependent k l :=
    (independent.comp (show Function.Injective (fun a b ↦ c a b) from
      fun _ _ h ↦ hc (DFunLike.ext' h))).linearIndependent _ hmem hne
  have hdim' : Fintype.card A = finrank k V :=
    (by simpa using hli.fintype_card_le_finrank : Fintype.card A ≤ finrank k V).antisymm hdim
  have hspan : Submodule.span k (Set.range l) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simpa using hdim')
  let C : V →ₗ[k] (A → k) := LinearMap.pi l
  have hi : Function.Injective C := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro w hw
    by_contra hn
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k (show w ≠ 0 from hn)
    have hle : Submodule.span k (Set.range l) ≤ LinearMap.ker (Module.Dual.eval k V w) :=
      Submodule.span_le.mpr (Set.forall_mem_range.mpr fun a ↦ congrFun (LinearMap.mem_ker.mp hw) a)
    rw [hspan] at hle
    have hz : g w = 0 := hle (show g ∈ (⊤ : Submodule k (Dual k V)) from trivial)
    exact one_ne_zero (hg.symm.trans hz)
  have hs : Function.Surjective C :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hdim'.symm)).mp hi
  refine ⟨LinearEquiv.ofBijective C ⟨hi, hs⟩, c, hc, ?_⟩
  intro a b w x
  change f (X (Multiplicative.ofAdd x) (Y b (X (Multiplicative.ofAdd a) w))) =
    f (X (Multiplicative.ofAdd (x + a)) w) * (χ x b * e b)
  rw [comm, map_smul, eval, smul_eq_mul, ← mul_apply_eq_comp, ← map_mul]
  change χ x b * (e b * f (X (Multiplicative.ofAdd (x + a)) w)) = _
  ring

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} {p N : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "κ[" q "]" => IsLocalRing.ResidueField (embValRing (p := q))
local notation "κ" => IsLocalRing.ResidueField (embValRing (p := p))

/-- The integral division lift as a point over the chosen valuation ring. -/
def TorsionCharts.DivisionPoint.integralPoint
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} {D : M.TorsionCharts σ F S} (t : D.DivisionPoint p N) :
    Over.mk (integralBase σ p) ⟶ M.group := Over.homMk t.lift (by
  calc t.lift ≫ M.group.hom = t.lift ≫ M.multiple N ≫ M.group.hom := by rw [(N • 𝟙 M.group).w]
       _ = _ := by
         rw [← Category.assoc, t.killed, Category.assoc, (0 : Over.mk (𝟙 _) ⟶ M.group).w]
         exact Category.comp_id _)

/-- The reductions of the actual signed division labels add. Separatedness identifies
the integral lifts of the two generic points before reduction. -/
theorem SignedCharts.divisionReduction_add (C : SignedCharts σ M E) (hS : M.line.IsSection S)
    (x y : Unit → E) (hx : (N : E) • x ∈ idealLattice E Unit) (hy : (N : E) • y ∈ idealLattice E Unit) :
    let D := C.torsionCharts hS
    (D.divisionPoint p (x + y) (by rw [smul_add]; exact add_mem hx hy)).reduction =
      (D.divisionPoint p x hx).reduction + (D.divisionPoint p y hy).reduction := by
  intro D
  let t := D.divisionPoint p x hx
  let u := D.divisionPoint p y hy
  let w := D.divisionPoint p (x + y) (show (N : E) • (x + y) ∈ idealLattice E Unit by
    rw [smul_add]; exact add_mem hx hy)
  let g : Over.mk (complexBase σ) ⟶ Over.mk (integralBase σ p) :=
    Over.homMk (specMap embValRing.subtype) ((Spec.map_comp _ _).symm)
  have hg (z : D.DivisionPoint p N) : g ≫ z.integralPoint = C.expMap (realImage z.label) :=
    Over.OverMorphism.ext z.generic
  have : IsDominant (specMap (embValRing (p := p)).subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)⟩
  have hsum : w.integralPoint = t.integralPoint + u.integralPoint := by
    apply Over.OverMorphism.ext
    apply ext_of_isDominant_of_isSeparated M.group.hom (by simp) (specMap embValRing.subtype)
    change (g ≫ w.integralPoint).left = (g ≫ (t.integralPoint + u.integralPoint)).left
    rw [comp_add, hg, hg, hg]
    change (C.expMap (realImage (x + y))).left = _
    rw [realImage_add, map_add]
    rfl
  let H := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (residueBase σ p)
  let r : (Over.map (residueBase σ p)).obj (𝟙_ _) ⟶ Over.mk (integralBase σ p) :=
    Over.homMk (specMap (IsLocalRing.residue embValRing)) (by simp [residueBase])
  have hr (z : D.DivisionPoint p N) : H.pointEquiv z.reduction = r ≫ z.integralPoint :=
    Over.OverMorphism.ext z.reduction_fibreMap
  change w.reduction = t.reduction + u.reduction
  apply H.pointEquiv.injective
  rw [map_add, hr, hr, hr, hsum, comp_add]

private def dotCharacter {k ι : Type} [Field k] [Fintype ι] [NeZero N]
    {ζ : k} (hζ : IsPrimitiveRoot ζ N) (a : ι → ZMod N) :
    Multiplicative (ι → ZMod N) →* k where
  toFun b := AddChar.zmodChar N hζ.pow_eq_one (dotProduct a b.toAdd)
  map_one' := by simp
  map_mul' b d := by
    change (AddChar.zmodChar N _) (dotProduct a (b.toAdd + d.toAdd)) = _
    rw [dotProduct_add, AddChar.map_add_eq_mul]

private theorem dotCharacter_injective {k ι : Type} [Field k] [Fintype ι] [NeZero N]
    {ζ : k} (hζ : IsPrimitiveRoot ζ N) : Function.Injective (dotCharacter (ι := ι) hζ) := by
  classical
  intro a b heq
  funext i
  apply ZMod.val_injective N
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  simpa [dotCharacter, AddChar.zmodChar_apply] using
    DFunLike.congr_fun heq (Multiplicative.ofAdd (Pi.single i 1))

/-- The two split isotropic subgroups of the theta group of the actual powered line.
The indexing is the symplectic level of a principal polarization. The commutator is
given in a symplectic basis and the dimension bound is the principal Riemann–Roch
bound. This geometric input carries no choice of coordinates on global sections.
For the separable polarization of type (N,…,N), see Mumford, *On the equations
defining abelian varieties I*, §1, Corollary to Theorem 1 (pp. 294–295) and
Theorem 2 (p. 297). Identifying its torsion with the signed labels is an input. -/
structure SignedCharts.SplitDivisionThetaGroup (C : SignedCharts σ M E)
    (hS : M.line.IsSection S) (p N : ℕ) [Fact p.Prime] [PadicPlace p] where
  leftLabel : (InfinitePlace E × Unit → ZMod N) → Unit → E
  rightLabel : (InfinitePlace E × Unit → ZMod N) → Unit → E
  leftPeriod a : (N : E) • leftLabel a ∈ idealLattice E Unit
  rightPeriod b : (N : E) • rightLabel b ∈ idealLattice E Unit
  leftAction : Multiplicative (InfinitePlace E × Unit → ZMod N) →*
    ((fibrePower σ M p N).H0 κ[p] ≃ₗ[κ[p]] (fibrePower σ M p N).H0 κ[p])
  rightAction : Multiplicative (InfinitePlace E × Unit → ZMod N) →*
    ((fibrePower σ M p N).H0 κ[p] ≃ₗ[κ[p]] (fibrePower σ M p N).H0 κ[p])
  leftLift a : Variety.IsTranslationLift (fibrePower σ M p N)
    ((C.torsionCharts hS).divisionPoint p (leftLabel a) (leftPeriod a)).reduction
    (leftAction (Multiplicative.ofAdd a)).toLinearMap
  rightLift b : Variety.IsTranslationLift (fibrePower σ M p N)
    ((C.torsionCharts hS).divisionPoint p (rightLabel b) (rightPeriod b)).reduction
    (rightAction (Multiplicative.ofAdd b)).toLinearMap
  root : IsLocalRing.ResidueField (embValRing (p := p))
  primitive : IsPrimitiveRoot root N
  comm (a b : Multiplicative (InfinitePlace E × Unit → ZMod N)) v : leftAction a (rightAction b v) =
    root ^ (dotProduct a.toAdd b.toAdd).val • rightAction b (leftAction a v)
  finiteDimensional : FiniteDimensional κ[p] ((fibrePower σ M p N).H0 κ[p])
  dimension : finrank κ[p] ((fibrePower σ M p N).H0 κ[p]) ≤ N ^ Fintype.card (InfinitePlace E × Unit)

/-- The split theta group acts in Schrödinger coordinates on the sections of the signed
division fibre. The translation attached to each pair lifts the reduction of the sum
of its two original rational labels. -/
theorem TorsionCharts.reducedThetaStructure_of_splitThetaGroup (C : SignedCharts σ M E)
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass) (hN : 2 ≤ N)
    (hv : reducedPowerSection (σ := σ) (p := p) (N := 1) hS ≠ 0)
    (G : C.SplitDivisionThetaGroup hS p N) :
    Nonempty ((C.torsionCharts hS).ReducedThetaStructure p N) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : IsAlgClosed κ := ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed
  have := G.finiteDimensional
  obtain ⟨x, i, hi, hval⟩ := (fibre_tests_of_nonzero_reduction hS hc hN hv).1
  have : Nontrivial ((fibrePower σ M p N).H0 κ) :=
    ⟨⟨_, _, reducedPowerSection_ne_zero (N := N) hS hi hval⟩⟩
  obtain ⟨coords, chars, distinct, act⟩ := exists_thetaCoordinates G.leftAction G.rightAction
    (dotCharacter G.primitive) (dotCharacter_injective G.primitive)
    (fun a b ↦ G.comm (Multiplicative.ofAdd a) b) (by simpa using G.dimension)
  refine ⟨{ positions := InfinitePlace E × Unit → ZMod N
            modulations := Multiplicative (InfinitePlace E × Unit → ZMod N)
            character := chars
            distinct := distinct
            coordinates := coords
            label := fun a b ↦ G.rightLabel b.toAdd + G.leftLabel a
            period := fun a b ↦ by rw [smul_add]; exact add_mem (G.rightPeriod _) (G.leftPeriod _)
            translate := fun a b ↦ (G.rightAction b).toLinearMap * (G.leftAction (.ofAdd a)).toLinearMap
            lift := ?_
            action := act }⟩
  intro a b
  rw [C.divisionReduction_add hS (G.rightLabel b.toAdd) (G.leftLabel a) (G.rightPeriod _) (G.leftPeriod _)]
  exact (G.rightLift b.toAdd).mul (G.leftLift a)

end ERH.VacuumDescent.CubicalFibreModel
