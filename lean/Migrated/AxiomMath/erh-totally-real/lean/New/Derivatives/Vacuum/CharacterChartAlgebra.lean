import New.Derivatives.Vacuum.MarkedCharacterProduct
import Lib.GroupScheme.Tate.CpCharacterValuation

/-! # The Cartier character differential of a finite-flat scalar chart -/

noncomputable section

set_option maxHeartbeats 480000


open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Raynaud Matrix MvPowerSeries
open New.Raynaud.CartierTorsionTower
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

namespace CharacterChartAlgebra

/-- Adic completeness in the coefficient-ring presentation of the character chart. -/
theorem valuationRingAdicComplete (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : valRingCp p)}) (valRingCp p) := by
  let : ThePrime p := ⟨⟩
  exact New.instIsAdicCompleteOCSpanSingletonSetCast (p := p)

section Transport

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]

local notation "D" => valRingCp p
local notation "F" => ℂ_[p]
local notation "P" => MvPowerSeries ι D

/-- Coordinates of an integral substitution after extension to the completed
algebraic closure. -/
def coordinates (T : P →ₐ[D] P) (i : ι) : MvPowerSeries ι F :=
  (T (MvPowerSeries.X i)).map (valRingCp p).subtype

theorem extended_subst (T : P →ₐ[D] P) (h : ∀ i, constantCoeff (T (MvPowerSeries.X i)) = 0)
    (σ : ∀ G, T G = G.subst (fun i ↦ T (MvPowerSeries.X i))) (G : P) :
    (G.map (valRingCp p).subtype).subst (coordinates T) = (T G).map (valRingCp p).subtype := by
  rw [σ G,map_subst (hasSubst_of_constantCoeff_zero h)]
  rfl

omit [Fintype ι] in
theorem subst_commuting (S T : P →ₐ[D] P)
    (s : ∀ G, S G = G.subst (fun i ↦ S (MvPowerSeries.X i)))
    (t : ∀ G, T G = G.subst (fun i ↦ T (MvPowerSeries.X i)))
    (h : Commute T S) (i : ι) :
    (S (MvPowerSeries.X i)).subst (fun j ↦ T (MvPowerSeries.X j)) =
      (T (MvPowerSeries.X i)).subst (fun j ↦ S (MvPowerSeries.X j)) := by
  rw [← t, ← s]
  exact DFunLike.congr_fun h.eq _

omit [Fintype ι] in
theorem integral_iter (T : P →ₐ[D] P)
    (s : ∀ G, T G = G.subst (fun i ↦ T (MvPowerSeries.X i))) (n : ℕ) (i : ι) :
    Tate.CpCharacterValuation.iterR (fun j ↦ T (MvPowerSeries.X j)) n i = (T ^ n) (MvPowerSeries.X i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tate.CpCharacterValuation.iterR_succ,ih,← s,pow_succ']
    rfl

theorem extended_iter (T : P →ₐ[D] P) (h : ∀ i, constantCoeff (T (MvPowerSeries.X i)) = 0)
    (σ : ∀ G, T G = G.subst (fun i ↦ T (MvPowerSeries.X i))) (n : ℕ) :
    Tate.LimitEndomorphism.iter (coordinates T) n = coordinates (T ^ n) := by
  induction n with
  | zero => funext i; simp [Tate.LimitEndomorphism.iter,coordinates]
  | succ n ih =>
    funext i
    change ((Tate.LimitEndomorphism.iter (coordinates T) n) i).subst _ = _
    rw [ih,coordinates,extended_subst T h σ,pow_succ']
    rfl

omit [Fintype ι] in
/-- Any evaluation into the unit ball is at a tuple in the open unit ball. -/
theorem eval_X_lt_one (e : P →ₐ[D] D) (i : ι) : ‖(e (MvPowerSeries.X i) : F)‖ < 1 :=
  lt_of_le_of_ne (e (MvPowerSeries.X i)).property
    (fun h ↦ not_isUnit_eval_X e i (New.isUnit_integer_iff_norm_eq_one.mpr h))

omit [Fintype ι] in
theorem cp_eval_eq (e : P →ₐ[D] D)
    (sums : ∀ G : P, HasSum (fun d : ι →₀ ℕ ↦ ((coeff d G : D) : F) *
      d.prod (fun j n ↦ (e (MvPowerSeries.X j) : F) ^ n)) (e G : F)) (G : P) :
    Tate.Evaluation.eval (fun j ↦ (e (MvPowerSeries.X j) : F)) (G.map (valRingCp p).subtype) = (e G : F) := by
  apply Tate.Evaluation.eval_eq_of_hasSum
  change HasSum (fun d ↦ coeff d (G.map (valRingCp p).subtype) * d.prod (fun j n ↦ (e (MvPowerSeries.X j) : F) ^ n)) _
  simp only [coeff_map]
  exact sums G

theorem cp_row_presentation {κ : Type} [Fintype κ] (H : κ → P) (M : Matrix ι ι D)
    (generation : ∀ ℓ : ι → D, ∃ (c : κ → D) (t : ι → D),
      ℓ = (∑ k, c k • fun i ↦ coeff (Finsupp.single i 1) (H k)) + t ᵥ* M)
    (ℓ : ι → F) (int : ∀ i, ‖ℓ i‖ ≤ 1) :
    ∃ (c : κ → F), (∀ k, ‖c k‖ ≤ 1) ∧
      ∃ (n : ℕ) (A : Fin n → Matrix ι ι F) (v : Fin n → ι → F),
        (∀ j, A j ∈ ({M.map (valRingCp p).subtype} : Set _)) ∧ (∀ j i, ‖v j i‖ ≤ 1) ∧
        ℓ = (∑ k, c k • Tate.ParamsJacobian.grad ((H k).map (valRingCp p).subtype)) +
          ∑ j, v j ᵥ* A j := by
  obtain ⟨c,t,eq⟩ := generation (fun i ↦ ⟨ℓ i,int i⟩)
  refine ⟨fun k ↦ c k,fun k ↦ (c k).property,1,fun _ ↦ M.map (valRingCp p).subtype,
    fun _ i ↦ t i,fun _ ↦ Set.mem_singleton _,fun _ i ↦ (t i).property,?_⟩
  funext i
  have out := congrArg (valRingCp p).subtype (congrFun eq i)
  simpa only [Fin.sum_univ_one,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    map_add,map_sum,map_mul,Matrix.vecMul,dotProduct,Matrix.map_apply,Tate.ParamsJacobian.grad,
    coeff_map,Subring.subtype_apply] using out

/-- Commuting integral scalar pullbacks give commuting substitutions on the
coefficient field of the marked chart. -/
theorem extended_commuting (S T : P →ₐ[D] P)
    (hS : ∀ i, constantCoeff (S (MvPowerSeries.X i)) = 0)
    (hT : ∀ i, constantCoeff (T (MvPowerSeries.X i)) = 0)
    (s : ∀ G, S G = G.subst (fun i ↦ S (MvPowerSeries.X i)))
    (t : ∀ G, T G = G.subst (fun i ↦ T (MvPowerSeries.X i)))
    (h : Commute T S) (i : ι) :
    (coordinates S i).subst (coordinates T) = (coordinates T i).subst (coordinates S) := by
  change (((S (MvPowerSeries.X i)).map _).subst _) = _
  rw [extended_subst T hT t]
  change _ = ((T (MvPowerSeries.X i)).map _).subst _
  rw [extended_subst S hS s]
  exact congrArg (MvPowerSeries.map (valRingCp p).subtype) (DFunLike.congr_fun h.eq _)

/-- The Jacobians of commuting centred substitutions commute after scalar extension. -/
theorem jac_commuting (S T : P →ₐ[D] P)
    (hS : ∀ i, constantCoeff (S (MvPowerSeries.X i)) = 0)
    (hT : ∀ i, constantCoeff (T (MvPowerSeries.X i)) = 0)
    (s : ∀ G, S G = G.subst (fun i ↦ S (MvPowerSeries.X i)))
    (t : ∀ G, T G = G.subst (fun i ↦ T (MvPowerSeries.X i)))
    (h : Commute S T) :
    Commute (Tate.FormalInverse.jac (coordinates S)) (Tate.FormalInverse.jac (coordinates T)) := by
  have cs i : constantCoeff (coordinates S i) = 0 := by simp [coordinates, hS]
  have ct i : constantCoeff (coordinates T i) = 0 := by simp [coordinates, hT]
  change _ * _ = _ * _
  rw [← Tate.FormalInverse.jac_subst cs ct, ← Tate.FormalInverse.jac_subst ct cs]
  exact congrArg Tate.FormalInverse.jac (funext (extended_commuting S T hS hT s t h.symm))

end Transport

open Tate.FormalInverse Tate.CarryWeightMinimum Tate.ParamsJacobian Tate.Evaluation Tate.LimitEndomorphism


/-- The Teichmüller lift of a generator is primitive in the fraction field. -/
theorem primitive_lift {K R B C : Type} [Field K] [CommRing R] [CommRing B] [CommRing C] [Nontrivial C]
    (χ : MulChar K R) (f : R →+* B) (inj : Function.Injective f) (g : R →+* C)
    (k : K →+* C) (lift : ∀ u, g (χ u) = k u) (u : Kˣ) {n : ℕ} (ord : orderOf (u : K) = n) :
    IsPrimitiveRoot (f (χ (u : K))) n := by
  let h := χ.toMonoidHom.comp (Units.coeHom K)
  have one : Function.Injective h := fun i j eq ↦ Units.ext (k.injective (by
    rw [← lift,← lift]; exact congrArg g eq))
  have root : IsPrimitiveRoot (h u) n := IsPrimitiveRoot.iff_orderOf.mpr
    ((orderOf_injective h one u).trans (orderOf_units.symm.trans ord))
  exact root.map_of_injective inj

section Pull
variable {I D F : Type} [Fintype I] [CommRing D] [CommRing F]
local notation "P" => MvPowerSeries I D

/-- Transport the differential along a centred integral substitution. -/
theorem differential_pull (T : P →ₐ[D] P) (center : ∀ j, constantCoeff (T (MvPowerSeries.X j)) = 0)
    (f : D →+* F) (v : I → D) (G : P) :
    markedDifferential f (f ∘ v) (T G) =
      f ((fun j ↦ coeff (Finsupp.single j 1) G) ⬝ᵥ
        ((fun i j ↦ coeff (Finsupp.single j 1) (T (MvPowerSeries.X i)) : Matrix I I D) *ᵥ v)) := by
  let grad (g : P) (j : I) := coeff (Finsupp.single j 1) g
  have read (g : P) : markedDifferential f (f ∘ v) g = f (grad g ⬝ᵥ v) := by
    simp [markedDifferential,grad,dotProduct,map_sum,map_mul]
  have eq : grad (T G) = grad G ᵥ* (fun i j ↦ coeff (Finsupp.single j 1) (T (MvPowerSeries.X i)) : Matrix I I D) :=
    funext fun j ↦ coeff_linear_pullback _ center G j
  rw [read,eq]
  exact congrArg f (dotProduct_mulVec (grad G) _ v).symm

theorem differential_eq_dot (f : D →+* F) (v : I → D) (G : P) :
    markedDifferential f (f ∘ v) G = f ((fun j ↦ coeff (Finsupp.single j 1) G) ⬝ᵥ v) := by
  simp [markedDifferential,dotProduct,map_sum,map_mul]

omit [Fintype I] in
theorem commuted_power (B T : P →ₐ[D] P) (h : Commute T B) {G : P} {n : ℕ}
    (pow : B G = G ^ n) : B (T G) = (T G) ^ n := by
  rw [← AlgHom.mul_apply, ← h.eq, AlgHom.mul_apply, pow, map_pow]

theorem pullback_normalized (T : P →ₐ[D] P)
    (center : ∀ j, constantCoeff (T (MvPowerSeries.X j)) = 0)
    (subst : ∀ g : P, T g = g.subst (fun i ↦ T (MvPowerSeries.X i)))
    {G : P} (one : constantCoeff G = 1) : constantCoeff (T G) = 1 := by
  have g0 : constantCoeff (G - 1) = 0 := by simp [one]
  have van := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero center) center g0
  rw [← subst, map_sub T, map_one T, map_sub constantCoeff, map_one constantCoeff] at van
  exact sub_eq_zero.mp van

theorem differential_pull_zero (T : P →ₐ[D] P)
    (center : ∀ j, constantCoeff (T (MvPowerSeries.X j)) = 0)
    (f : D →+* F) (v : I → D) (G : P)
    (hv : (fun i j ↦ coeff (Finsupp.single j 1) (T (MvPowerSeries.X i)) : Matrix I I D) *ᵥ v = 0) :
    markedDifferential f (f ∘ v) (T G) = 0 := by
  rw [differential_pull T center f v, hv, dotProduct_zero, map_zero]

theorem differential_pull_fixed (T : P →ₐ[D] P)
    (center : ∀ j, constantCoeff (T (MvPowerSeries.X j)) = 0)
    (f : D →+* F) (v : I → D) (G : P)
    (hv : (fun i j ↦ coeff (Finsupp.single j 1) (T (MvPowerSeries.X i)) : Matrix I I D) *ᵥ v = v) :
    markedDifferential f (f ∘ v) (T G) = markedDifferential f (f ∘ v) G := by
  rw [differential_pull T center f v, hv, differential_eq_dot]

end Pull

section Chart
variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I]
    {p : ℕ} [Fact p.Prime] [Algebra R (valRingCp p)]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj S A]
    {U : A.left.Opens} {z : I → Γ(A.left,U)} {Y : specOver R (MvPowerSeries I R) ⟶ A}
    {m : S → Matrix I I R}

omit [Fintype I] in
theorem jac_coordinates (T : MvPowerSeries I (valRingCp p) →ₐ[valRingCp p] MvPowerSeries I (valRingCp p)) :
    jac (coordinates T) = Matrix.of (fun i j ↦
      ((coeff (Finsupp.single j 1) (T (MvPowerSeries.X i)) : valRingCp p) : ℂ_[p])) := by
  ext i j
  simp [jac_apply,coordinates]

theorem scalar_jac_coordinates (chart : IsLieChart A (𝟙 _) U z m) (hY : IsFormalScalarChart (O := S) z Y)
    (a : S) :
    jac (coordinates (formalOrderPullback hY (valRingCp p) a)) =
      (m a).map ((valRingCp p).subtype.comp (algebraMap R (valRingCp p))) := by
  ext i j
  simp only [jac_apply,coordinates,formalOrderPullback_X,coeff_map,coeff_scalar_parameter chart hY]
  rfl

theorem nat_linear_entry {D : Type} [CommRing D] [Algebra R D] [DecidableEq I]
    (chart : IsLieChart A (𝟙 _) U z m) (hY : IsFormalScalarChart (O := S) z Y) (n : ℕ) (i j : I) :
    coeff (Finsupp.single j 1) (formalOrderPullback hY D (n : S) (MvPowerSeries.X i)) =
      if j = i then (n : D) else 0 := by
  have hm := congrFun (congrFun (scalar_nat_jacobian chart hY D n) i) j
  rw [hm, Matrix.natCast_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h,Ne.symm h]
end Chart

end CharacterChartAlgebra
end ERH.VacuumDescent.CubicalFibreModel
