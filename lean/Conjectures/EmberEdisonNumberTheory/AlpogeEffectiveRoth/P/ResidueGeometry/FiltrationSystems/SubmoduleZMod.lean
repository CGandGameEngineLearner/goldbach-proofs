module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.ChainClear
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.SubMemKerIffAddSubgroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.IsHomogeneousIffClosure

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev isHomogeneousIdentity (a : VectorModPow p m) : MixedSampleSpace → ZMod (p ^ (m + 1)) := linearForm _ ι a
def submoduleZMod_58 (N : subringInProof_5 p m) : MixedSampleSpace → N → ZMod (p ^ (m + 1)) := fun ω a => isHomogeneousIdentity ι a.1 ω

private def polynomialMvPolynomial_30 (ω : MixedSampleSpace) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := isHomogeneousIdentity ι a ω
  map_add' a b := congrFun (formEqSym ι a b) ω
  map_smul' c a := congrFun (mulEqMvPolynomial ι c a) ω

private def submoduleSubfieldZMod_3 {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def zMod_129 (N : subringInProof_5 p m) (d : ℕ) : (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => submoduleSubfieldZMod_3 x a.1) fun x y => funext fun a => by simp [submoduleSubfieldZMod_3, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : subringInProof_5 p m} {g : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ}

private theorem powBoundInProof_21 : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem submoduleZModIffEqLocus {ω ω' : MixedSampleSpace} : submoduleZMod_58 ι N ω = submoduleZMod_58 ι N ω' ↔ N ≤ (polynomialMvPolynomial_30 ι ω).eqLocus (polynomialMvPolynomial_30 ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩

private theorem submoduleSubfieldIdentity_11 (ψ : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : VectorModPow p m} (ha : a ∈ low p m d) :
    submoduleSubfieldZMod_3 (fun l : Fin d => ψ (basisVec l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l' : Fin d, (l' : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [submoduleSubfieldZMod_3, Finsupp.single_apply, Fin.val_inj]

private theorem zModIff_11 {x : Fin d → ZMod (p ^ (m + 1))} : x ∈ (zMod_129 N d).ker ↔ ∀ a ∈ N, submoduleSubfieldZMod_3 x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩

private theorem submoduleZModEqZMod_5 (h : N ≤ low p m d) :
    submoduleZMod_58 ι N = zMod_129 N d ∘ fun ω (l : Fin d) => coordVar (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  simp only [← finsuppEqCoord]
  exact (submoduleSubfieldIdentity_11 (polynomialMvPolynomial_30 ι ω) (h a.2)).symm

private theorem zModIdentity_160 (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (zMod_129 (N ⊓ N') d).ker = (zMod_129 N d).ker ⊔ (zMod_129 N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, hNatCastEqNatCastIff, hNatCastEqNatCastIff_2⟩ := ExtensionPropertyBaerTheory.isHomogeneousIffClosure (submoduleSubfieldZMod_3 x) (zModIff_11.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x - fun l : Fin d => ψ (basisVec l), ?_, fun l => ψ (basisVec l), ?_, sub_add_cancel _ _⟩
    · exact (zMod_129 N d).sub_mem_ker_iff.2 (funext fun a => ((submoduleSubfieldIdentity_11 ψ (h a.2)).trans (hNatCastEqNatCastIff a a.2)).symm)
    · exact zModIff_11.2 fun a ha => (submoduleSubfieldIdentity_11 ψ (h' ha)).trans (hNatCastEqNatCastIff_2 a ha)
  · exact zModIff_11.2 fun a ha => zModIff_11.1 hx a ha.1
  · exact zModIff_11.2 fun a ha => zModIff_11.1 hx a ha.2

private theorem zModIffPolynomialIdentity {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      lowDigits p i x = lowDigits p i y := by
  have split : p ^ (m + 1) = p ^ (m + 1 - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast : ∀ z : ZMod (p ^ (m + 1)),
      (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * z = (p ^ (m + 1 - i) * z.val : ℕ) := fun z => by simp
  rw [cast, cast, lowDigits, lowDigits, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

private theorem submoduleZModIffPolynomialIdentity (hj : ∀ l, j l ≤ m + 1) {ω ω' : MixedSampleSpace} : submoduleZMod_58 ι (wittVector_3 g j) ω = submoduleZMod_58 ι (wittVector_3 g j) ω' ↔
    ∀ l, lowDigits p (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l) ω) = lowDigits p (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l) ω') := by
  rw [submoduleZModIffEqLocus, wittVector_3, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [isHomogeneousMemAlgebraMap, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact zModIffPolynomialIdentity (hj l) _ _

theorem matrixZModZModGt (g : stableGLModPow p m) (d : ℕ) : IsUniformLocal fun ω (l : Fin d) => isHomogeneousIdentity ι (ResidueGeometry.column g l) ω := by
  convert (coordGt (powBoundInProof_21 (p := p) (m := m)) (Fin.valEmbedding.trans ι)).locInProof (stableGLToRenaming _ ι g) using 1
  funext ω l
  rw [isHomogeneousIdentity, ResidueGeometry.column, ← matrixZModIdentity_2 ι powBoundInProof_21, finsuppEqCoord]
  rfl
theorem lowDependsOn {a : VectorModPow p m} (h : SubgroupZModFinrankIdentityCondition a) : IsUniformLocal (isHomogeneousIdentity ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (iffCardSubmoduleIndep.1 (matrixZModZModGt g 1)).1 0
theorem dependsOnSubmoduleZMod (h : N ≤ low p m d) : DependsOn (submoduleZMod_58 ι N) (coordIndices (p ^ (m + 1)) ι d : Set MixedAlphabetIndex) :=
  fun _ _ agree => funext fun a => dependsOnRangeImage ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
theorem submoduleZMod_76 (h : N ≤ N') : IsDeterminedBy (submoduleZMod_58 ι N) (submoduleZMod_58 ι N') :=
  fun _ _ e => submoduleZModIffEqLocus.2 (h.trans (submoduleZModIffEqLocus.1 e))
theorem submoduleZModGtPolynomialIdentity (hj : ∀ l, j l ≤ m + 1) :
    IsDeterminedBy (submoduleZMod_58 ι (wittVector_3 g j)) (fun ω (l : Fin d) => lowDigits p (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l) ω)) ∧
    IsDeterminedBy (fun ω (l : Fin d) => lowDigits p (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l) ω)) (submoduleZMod_58 ι (wittVector_3 g j)) :=
  ⟨fun _ _ e => (submoduleZModIffPolynomialIdentity hj).2 (congrFun e), fun _ _ e => funext ((submoduleZModIffPolynomialIdentity hj).1 e)⟩
theorem locIdentity_17 (g : stableGLModPow p m) (a : VectorModPow p m) : moveVar (stableGLToRenaming _ ι g) (isHomogeneousIdentity ι a) = isHomogeneousIdentity ι (g.1 a) := matrixZModIdentity_2 ι powBoundInProof_21 g a
theorem submoduleZMod_82 (h : N.FG) (h' : N'.FG) : ConditionallyIndependent (submoduleZMod_58 ι N) (submoduleZMod_58 ι N') (submoduleZMod_58 ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := lowIff.1 (h.sup h')
  obtain ⟨hLowIdentity_4, hLowIdentity_5⟩ := sup_le_iff.1 hd
  rw [submoduleZModEqZMod_5 hLowIdentity_4, submoduleZModEqZMod_5 hLowIdentity_5, submoduleZModEqZMod_5 (inf_le_left.trans hLowIdentity_4)]
  exact ExtensionPropertyBaerTheory.subMemKerIffAddSubgroup (coordGt powBoundInProof_21 (Fin.valEmbedding.trans ι)) _ _ _ (zModIdentity_160 hLowIdentity_4 hLowIdentity_5)

end ArithmeticProofFramework.PrimePowerModules
