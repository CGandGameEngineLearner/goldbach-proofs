import Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions
import Conjectures.LanglandsBridges.V4SlFiniteInertiaExceptions

/- SPDX-License-Identifier: Apache-2.0
   Adapted from CGandGameEngineLearner/goldbach-proofs at 1afab96023d6a60b7079d34a9d438762916e1ce8.
   Extracted local dependencies of integral-model descent, omitting the conflicting
   global StandardLevi imports. Sources under Conjectures/LanglandsBridges/
   V4TwistedMatrixAdelicDiscreteness.lean and V4AdelicLevelRadicalAverages.lean -/

open ResearchSupport.Defs.Ramanujan
open Filter Topology
open UniformSpace hiding mem_nhds_iff
namespace TMA
noncomputable section
abbrev B (F : Type) [Field F] := AlgebraicClosure F
abbrev G (F : Type) [Field F] := B F ≃ₐ[F] B F
abbrev M (I R : Type) := Matrix I I R
abbrev U (I R : Type) [Fintype I] [DecidableEq I] [CommRing R] := (M I R)ˣ
abbrev E {F : Type} [Field F] (V : ValuationSubring F) := V.valuation.Completion
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
def coeV (V : ValuationSubring F) : F →+* E V :=
  Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
variable {R L : Type} [Field R] [Field L] {J : Type} [Fintype J]
def proj (d x : M I R) : R := ∑ i, ∑ j, x i j * d i j
def lin (b : J → M I R) (c : J → R) : M I R := ∑ t, c t • b t
def twist (g : G F) (σ : Equiv.Perm I) (a : U I (B F)) : M I (B F) →+* M I (B F) :=
  (MulSemiringAction.toRingHom (ConjAct (U I (B F))) (M I (B F)) (ConjAct.toConjAct a)).comp
    ((Matrix.reindexAlgEquiv (B F) (B F) σ).toRingEquiv.toRingHom.comp g.toRingEquiv.toRingHom.mapMatrix)
def fixM (d : G F → U I (B F)) (σ : G F → Equiv.Perm I) (x : M I (B F)) : Prop :=
  (∀ i j, IsSeparable F (x i j)) ∧ ∀ g, twist g (σ g) (d g) x = x

theorem sepcoeff {b : J → M I (B F)} {c : J → B F}
    (li : LinearIndependent (B F) b) (hb : ∀ t i j, IsSeparable F (b t i j))
    (hx : ∀ i j, IsSeparable F (lin b c i j)) (t : J) :
    IsSeparable F (c t) := by
  let K := separableClosure F (B F)
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K (B F))
    (LinearMap.ker_eq_bot.mpr (algebraMap K (B F)).injective)
  let l := (Algebra.linearMap K (B F)).comp q
  have hl (x : B F) (h : IsSeparable F x) : l x = x := by
    let u : K := ⟨x,mem_separableClosure_iff.mpr h⟩
    exact congrArg (Algebra.linearMap K (B F)) (LinearMap.congr_fun hq u)
  have me (a x : B F) (h : IsSeparable F a) : l (x*a)=l x*a := by
    let u : K := ⟨a,mem_separableClosure_iff.mpr h⟩
    rw [mul_comm, mul_comm _ a]
    exact l.map_smul u x
  have he : lin b (l ∘ c) = lin b c := by
    ext i j
    conv_rhs => rw [← hl _ (hx i j)]
    simp only [lin, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Function.comp_apply]
    exact Finset.sum_congr rfl (fun a _ => (me _ _ (hb a i j)).symm)
  have ht : l (c t) = c t := Fintype.linearIndependent_iffₛ.mp li _ _ he t
  rw [←ht]
  exact mem_separableClosure_iff.mp (q (c t)).property

theorem rational {x : B F} (hs : IsSeparable F x) (h : ∀ g : G F, g x = x) :
    ∃ a : F, algebraMap F (B F) a = x := by
  let K := separableClosure F (B F)
  let u : K := ⟨x,mem_separableClosure_iff.mpr hs⟩
  have hu : u ∈ Set.range (algebraMap F K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=F) u).mpr
    intro a
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (B F) a
    exact Subtype.ext ((AlgEquiv.restrictNormal_apply K g u).trans (h g))
  obtain ⟨v,hv⟩ := hu
  exact ⟨v,congrArg Subtype.val hv⟩

theorem twist_eq (a : U I (B F)) (g : G F) (s : Equiv.Perm I) (x : M I (B F)) :
    twist g s a x = a.val * (Matrix.of fun i j => g (x (s⁻¹ i) (s⁻¹ j))) * a.inv := rfl

theorem tw_smul (a : U I (B F)) (g : G F) (s : Equiv.Perm I) (x : M I (B F)) (c : B F) :
    twist g s a (c • x) = g c • twist g s a x := by
  rw [twist_eq, twist_eq, ←Matrix.smul_mul, ←Matrix.mul_smul]
  congr 2
  ext i j
  simp [Matrix.smul_apply]

theorem projs (L : M I R →ₗ[R] (J → R)) (x : M I R) (t : J) :
    proj (Matrix.of fun i j => L (Matrix.single i j 1) t) x = L x t := by
  have eq : x = ∑ i, ∑ j, x i j • Matrix.single i j 1 := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using x.matrix_eq_sum_single
  conv_rhs => rw [eq]
  simp only [proj,map_sum,Finset.sum_apply,Matrix.of_apply,map_smul,Pi.smul_apply,smul_eq_mul]
variable (d : G F → U I (B F)) (σ : G F → Equiv.Perm I)
variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [IsTopologicalDivisionRing R]
def source (e : B F →+* R) : Set (M I R) :=
  {x | ∃ y, fixM d σ y ∧ x = e.mapMatrix y}
section place
variable (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)
abbrev O {T : Type} [Field T] (W : ValuationSubring T) := (Valued.v (R := E W)).valuationSubring
theorem memO {T : Type} [Field T] (W : ValuationSubring T) (y : T) :
    coeV W y ∈ O W ↔ y ∈ W := by
  change Valued.v (↑(WithVal.toVal W.valuation y) : E W) ≤ 1 ↔ _
  rw [Valued.valuedCompletion_apply, WithVal.valued_toVal, W.valuation_le_one_iff]
def emb := (coeV V).comp (algebraMap F (B F))
include hv
theorem memV (a : F) : emb V a ∈ O V ↔ a ∈ v.val := by
  rw [emb,RingHom.comp_apply,memO,←ValuationSubring.mem_comap,hv]

theorem denom (z : B F) : ∃ a : v.val, a ≠ 0 ∧ algebraMap F (B F) a.val * z ∈ V := by
  let R : ValuationSubring F := v.val
  letI : Algebra R (B F) := Algebra.compHom (B F) (algebraMap R F)
  letI hin : IsScalarTower R F (B F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have alg : IsAlgebraic R z := (@IsFractionRing.isAlgebraic_iff R F (B F) _ _ _ _ _ _ _ _ hin z).mpr
    (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨a,ha,hi⟩ := alg.exists_integral_multiple
  let f : R →+* V := (algebraMap R (B F)).codRestrict V (by
    intro t
    change algebraMap F (B F) t.val ∈ V
    rw [←ValuationSubring.mem_comap,hv]
    exact t.property)
  letI := f.toAlgebra
  letI hout : IsScalarTower R V (B F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [Algebra.smul_def] at hi
  have ht : IsIntegral V (algebraMap R (B F) a * z) := @IsIntegral.tower_top R V (B F) _ _ _ _ _ _ hout _ hi
  refine ⟨a,ha,V.mem_of_valuation_le_one _ ?_⟩
  exact (ValuationRing.integers V (B F)).isIntegral_iff_v_le_one.mp ht

theorem clear (x : E V) : ∃ a : v.val, a ≠ 0 ∧ emb V a.val * x ∈ O V := by
  have hg : IsOpen {y : E V | x - y ∈ O V} := (Valued.isOpen_valuationSubring (E V)).preimage
    (f := fun y : E V => x - y) (continuous_const.sub continuous_id)
  obtain ⟨t,ht⟩ := Completion.denseRange_coe.exists_mem_open hg
    ⟨x,by change x-x ∈ O V;rw [sub_self];exact zero_mem _⟩
  obtain ⟨a,ha,hz⟩ := denom v V hv (WithVal.ofVal t)
  refine ⟨a,ha,?_⟩
  have h : emb V a.val * (t : E V) ∈ O V := by
    have e := (memO V _).mpr hz
    rw [map_mul] at e
    exact e
  have hu : x - (t : E V) ∈ O V := ht
  have hs := sub_mem (mul_mem ((memV v V hv _).mpr a.property) hu) (neg_mem h)
  simpa only [mul_sub,sub_neg_eq_add,sub_add_cancel] using hs


theorem cmp (x y : F) :
    Valued.v (emb V x) < Valued.v (emb V y) ↔ v.val.valuation x < v.val.valuation y := by
  by_cases h : x=0
  · subst x
    simp [pos_iff_ne_zero]
  have hp : 0 < Valued.v (emb V x) := by simp [pos_iff_ne_zero,h]
  have hp' : 0 < v.val.valuation x := by simp [pos_iff_ne_zero,h]
  rw [←not_le,←div_le_one₀ hp,←map_div₀,←map_div₀,not_congr
    (show Valued.v (emb V (y/x)) ≤ 1 ↔ _ from memV v V hv _),←v.val.valuation_le_one_iff,
    map_div₀,div_le_one₀ hp',not_le]
end place
omit [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [IsTopologicalDivisionRing R] in
theorem lin_mp (e : R →+* L) (b : J → M I R) (c : J → R) :
    e.mapMatrix (lin b c) = lin (e.mapMatrix ∘ b) (e ∘ c) := by
  ext i j
  simp [lin, Matrix.sum_apply, Matrix.smul_apply,map_sum]
omit [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [IsTopologicalDivisionRing R] in
theorem proj_mp (e : R →+* L) (d x : M I R) :
    e (proj d x) = proj (e.mapMatrix d) (e.mapMatrix x) := by
  simp [proj,map_sum]
theorem pc (l : M I R) : Continuous (proj l) := by
  unfold proj
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).mul continuous_const
end
end TMA

open ResearchSupport.Defs.Ramanujan Filter Topology
namespace RadA
noncomputable section
variable {F I k : Type} [Field F] [Field k] [Fintype I] [DecidableEq I]
open TMA
def sep (F : Type) [Field F] (z : M I (B F)) := ∀ i j, IsSeparable F (z i j)
def desc (σ : G F →* Equiv.Perm I) (z : M I (B F)) :=
  sep F z ∧ ∀ g : G F, ∀ i j, z (σ g i) (σ g j) = g (z i j)
def pl (l : M I k) : M I k →ₗ[k] k where
  toFun := proj l
  map_add' := by
    intro x y
    simp [proj,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp [proj,mul_assoc,Finset.mul_sum]
theorem pl_eq (l z : M I k) : pl l z = proj l z := rfl

variable {σ : G F →* Equiv.Perm I}
theorem finitePart (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) :
    ∃ L : IntermediateField F (B F), FiniteDimensional F L ∧
      (∀ z : L, IsSeparable F z.val) ∧ L.fixingSubgroup ≤ σ.ker := by
  obtain ⟨L,hL,hsub⟩ := (krullTopology_mem_nhds_one_iff F (B F) (σ.ker : Set (G F))).mp
    (ho.mem_nhds σ.ker.one_mem)
  let K := separableClosure F (B F)
  let T := L ⊓ K
  let a : T →ₐ[F] L := IntermediateField.inclusion inf_le_left
  refine ⟨T,FiniteDimensional.of_injective a.toLinearMap a.injective,
    fun z => mem_separableClosure_iff.mp z.property.2,?_⟩
  intro g hg
  apply hsub
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  obtain ⟨n,z,hz⟩ := IsPurelyInseparable.pow_mem K p x
  apply iterateFrobenius_inj (B F) p n
  rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow]
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg
  exact ⟨pow_mem hx _,hz ▸ z.property⟩

theorem lifts (L : IntermediateField F (B F)) (a : L →ₐ[F] B F) :
    ∃ g : G F, ∀ z : L, g z.val = a z := by
  let e := Normal.algHomEquivAut F (B F) (B F)
  refine ⟨e (a.liftNormal (B F)),?_⟩
  intro z
  have t := AlgHom.liftNormal_commutes a (B F) z
  have r := AlgHom.restrictNormal_commutes (a.liftNormal (B F)) (B F) z.val
  exact r.trans t
abbrev scF (F : Type) [Field F] := separableClosure F (B F)

theorem sreg (z : M I (B F)) : sep F z ↔ ∀ i j, z i j ∈ scF F :=
  forall_congr' fun _ => forall_congr' fun _ => mem_separableClosure_iff.symm

theorem sone : sep F (1 : M I (B F)) := by
  rw [sreg]
  intro i j
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
theorem sepHigh (p : ℕ) [Fact p.Prime] [CharP F p] (x : B F) :
    ∀ᶠ n in atTop, iterateFrobenius (B F) p n x ∈ scF F := by
  obtain ⟨n,z,hz⟩ := IsPurelyInseparable.pow_mem (scF F) p x
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [iterateFrobenius_def,pow_add,pow_mul,←hz]
  exact pow_mem z.property _
variable {J : Type} [Fintype J]
lemma frob_ind (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ)
    (b : J → M I (B F)) (hi : LinearIndependent (B F) b) :
    LinearIndependent (B F) ((iterateFrobenius (B F) p n).mapMatrix ∘ b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  let f := iterateFrobenius (B F) p n
  choose v hv using fun i => IsAlgClosed.exists_pow_nat_eq (u i)
    (show 0 < p ^ n from pow_pos (Fact.out : p.Prime).pos _)
  have e : f ∘ v = u := funext hv
  have h : lin b v = 0 := by
    have he : f.mapMatrix (lin b v) = 0 := by
      rw [lin_mp,e]
      exact hu
    ext i j
    apply f.injective
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun x : M I (B F) => x i j) he
  rw [←e]
  intro i
  rw [Function.comp_apply,Fintype.linearIndependent_iff.mp hi v h i,map_zero]
def equivM (σ : G F →* Equiv.Perm I) (g : G F) (x y : M I (B F)) :=
  ∀ i j, y (σ g i) (σ g j) = g (x i j)

theorem equivM.one (σ : G F →* Equiv.Perm I) (g : G F) : equivM σ g 1 1 := by
  intro i j
  simp [Matrix.one_apply,apply_ite g]
theorem fix_eq (x : M I (B F)) :
    fixM (fun _ => 1) σ x ↔ desc σ x := by
  simp only [fixM,desc,sep,twist_eq,Units.val_one,show (1 : U I (B F)).inv = 1 from rfl,one_mul,mul_one]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h g i j
    simpa using (congrArg (fun z : M I (B F) => z (σ g i) (σ g j)) (h g)).symm
  · intro h g
    ext i j
    simpa using (h g ((σ g)⁻¹ i) ((σ g)⁻¹ j)).symm
end
end RadA
