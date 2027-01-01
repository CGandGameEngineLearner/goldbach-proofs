import Mathlib
import Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions
import Conjectures.LanglandsBridges.V4SlFiniteInertiaExceptions
import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor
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

theorem frame (d : G F → U I (B F)) (σ : G F → Equiv.Perm I) :
    ∃ (T : Type) (_ : Fintype T) (b l : T → M I (B F)),
    ∀ x, fixM d σ x →
      lin b (fun t => proj (l t) x) = x ∧
      ∀ t, ∃ a : F, algebraMap F (B F) a = proj (l t) x := by
  classical
  obtain ⟨T,hs,hsp,hi⟩ := exists_linearIndependent (B F) {x | fixM d σ x}
  let b : T → M I (B F) := Subtype.val
  letI := hi.finite
  letI : Fintype T := Fintype.ofFinite _
  let u := Fintype.linearCombination (B F) b
  have hui : Function.Injective u := linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  obtain ⟨L,hL⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hui)
  refine ⟨T, inferInstance,b,fun t => Matrix.of fun i j => L (Matrix.single i j 1) t,?_⟩
  intro x hx
  have xr : x ∈ LinearMap.range u := by
    rw [show LinearMap.range u = _ from Fintype.range_linearCombination (B F) b,
      show Set.range b = T from Subtype.range_val, hsp]
    exact Submodule.subset_span hx
  obtain ⟨c,hc⟩ := xr
  have ec : L x = c := by rw [←hc];exact LinearMap.congr_fun hL c
  simp only [projs,ec]
  refine ⟨hc, fun t => rational (sepcoeff hi (fun v => (hs v.property).1) ?_ t) ?_⟩
  · rw [show lin b c = x from hc]
    exact hx.1
  intro g
  have eq : u (g ∘ c) = u c := by
    calc
      _ = twist g (σ g) (d g) (u c) := by
        simp only [u, Fintype.linearCombination_apply, map_sum, tw_smul, Function.comp_apply]
        exact Finset.sum_congr rfl (fun v _ => congrArg (g (c v) • ·) ((hs v.property).2 g).symm)
      _ = _ := by rw [hc,hx.2]
  exact congrFun (hui eq) t


theorem minv (e : R →+* L) (x : M I R) (hx : (e.mapMatrix x).det ≠ 0) :
    x.det ≠ 0 ∧ (e.mapMatrix x)⁻¹=e.mapMatrix x⁻¹ := by
  rw [←e.map_det,map_ne_zero_iff _ e.injective] at hx
  refine ⟨hx, Matrix.inv_eq_right_inv ?_⟩
  rw [←map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx), map_one]

variable (d : G F → U I (B F)) (σ : G F → Equiv.Perm I)
theorem fmul {x y : M I (B F)} (hx : fixM d σ x) (hy : fixM d σ y) : fixM d σ (x*y) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply,←mem_separableClosure_iff]
    exact sum_mem fun t _ => mul_mem (mem_separableClosure_iff.mpr (hx.1 i t))
      (mem_separableClosure_iff.mpr (hy.1 t j))
  intro g
  rw [map_mul,hx.2,hy.2]

theorem finv {x : M I (B F)} (hx : fixM d σ x) (hu : x.det ≠ 0) : fixM d σ x⁻¹ := by
  constructor
  · let K := separableClosure F (B F)
    let y : M I K := Matrix.of fun i j => ⟨x i j,mem_separableClosure_iff.mpr (hx.1 i j)⟩
    let e := algebraMap K (B F)
    have he : x⁻¹ = e.mapMatrix y⁻¹ := (minv e y hu).2
    rw [he]
    exact fun i j => mem_separableClosure_iff.mp (y⁻¹ i j).property
  intro g
  symm
  apply Matrix.inv_eq_right_inv
  conv_lhs => lhs;rw [←hx.2 g]
  rw [←map_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),map_one]

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [IsTopologicalDivisionRing R]
def source (e : B F →+* R) : Set (M I R) :=
  {x | ∃ y, fixM d σ y ∧ x = e.mapMatrix y}

theorem smulM (e : B F →+* R) {x y : M I R}
    (hx : x ∈ closure (source d σ e)) (hy : y ∈ closure (source d σ e)) :
    x*y ∈ closure (source d σ e) := by
  have h : (x,y) ∈ closure (source d σ e ×ˢ source d σ e) := by
    rw [closure_prod_eq];exact ⟨hx,hy⟩
  refine map_mem_closure (f:=fun a : M I R × M I R => a.1 * a.2) (continuous_fst.mul continuous_snd) h ?_
  rintro ⟨u,v⟩ ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
  refine ⟨a*b,fmul d σ ha hb,?_⟩
  exact (congrArg₂ (·*·) ea eb).trans (map_mul _ _ _).symm

theorem sinvM (e : B F →+* R) (x : U I R)
    (hx : x.val ∈ closure (source d σ e)) : x.inv ∈ closure (source d σ e) := by
  have hu := ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero
  have ho : IsOpen {m : M I R | m.det ≠ 0} := isOpen_ne_fun continuous_id.matrix_det continuous_const
  have hc : ContinuousAt Inv.inv x.val := continuousAt_matrix_inv _ (by
    rw [show (Ring.inverse : R → R) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hu)
  rw [←Matrix.inv_eq_right_inv x.val_inv]
  refine hc.continuousWithinAt.mem_closure (ho.inter_closure ⟨hu,hx⟩) ?_
  rintro _ ⟨hu,y,hy,rfl⟩
  obtain ⟨hd,he⟩ := minv e y hu
  exact ⟨y⁻¹,finv d σ hy hd,he⟩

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

def inc₀ := (emb V).comp (WithVal.equiv v.val.valuation).toRingHom

theorem uc : UniformContinuous (inc₀ v V) := by
  apply uniformContinuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero,(Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨r,s,hr,hs,he⟩ := Valuation.restrict_exists_div_eq (Valued.v (R:=E V)) γ
  let z := r/s
  have hp : 0 < Valued.v z := by rw [show z = _ from rfl,map_div₀]; exact div_pos hr hs
  have ez : Valued.v.restrict z = γ.val := (map_div₀ _ r s).trans he
  obtain ⟨a,ha,he⟩ := clear v V hv z⁻¹
  have le : Valued.v (emb V a.val) ≤ Valued.v z := by
    change Valued.v (emb V a.val * z⁻¹) ≤ 1 at he
    rwa [map_mul,map_inv₀,←div_eq_mul_inv,div_le_one₀ hp] at he
  let t := WithVal.toVal v.val.valuation a.val
  have nt : t ≠ 0 := fun h => ha (Subtype.ext (congrArg (WithVal.ofVal) h))
  refine ⟨Units.mk0 (Valued.v.restrict t) (by simp [nt]),trivial,?_⟩
  intro x hx
  change Valued.v.restrict (inc₀ v V x) < γ.val
  rw [←ez,Valuation.restrict_lt_iff]
  refine lt_of_lt_of_le ((cmp v V hv (WithVal.ofVal x) a.val).mpr ?_) le
  exact (Valuation.restrict_lt_iff (Valued.v (R:=WithVal v.val.valuation))).mp hx

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include k in
theorem box :
    ∃ D : Set (E V), IsCompact D ∧ ∀ a : F, a ∈ v.val → emb V a ∈ D := by
  refine ⟨Completion.extension (inc₀ v V) '' (LocalIntegers v : Set (LocalField v)),
    (C3.GroupModel.compact_localIntegers k v).image Completion.continuous_extension,?_⟩
  intro a ha
  refine ⟨embedLocal v a,?_,Completion.extension_coe (uc v V hv) (WithVal.toVal _ a)⟩
  change Valued.v (embedLocal v a) ≤ 1
  rw [localValue,v.val.valuation_le_one_iff]
  exact ha
end place

def reg (W : ValuationSubring R) (x : M I R) := ∀ i j, x i j ∈ W
theorem rmul {W : ValuationSubring R} {x y : M I R} (hx : reg W x) (hy : reg W y) :
    reg W (x*y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun t _ => mul_mem (hx i t) (hy t j)
theorem rone (W : ValuationSubring R) : reg W (1 : M I R) := by
  intro i j
  simp only [Matrix.one_apply]
  split <;> simp
theorem rsub {W : ValuationSubring R} {x y : M I R} (hx : reg W x) (hy : reg W y) :
    reg W (x-y) := fun i j => sub_mem (hx i j) (hy i j)
theorem rproj {W : ValuationSubring R} {x y : M I R} (hx : reg W x) (hy : reg W y) :
    proj x y ∈ W := sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (hy _ _) (hx _ _)
theorem rOpen (W : ValuationSubring R) (ho : IsOpen (W : Set R)) :
    IsOpen {x : M I R | reg W x} := by
  simp only [reg,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    ho.preimage (continuous_id.matrix_elem i j)
theorem rClosed (W : ValuationSubring R) (hc : IsClosed (W : Set R)) :
    IsClosed {x : M I R | reg W x} := by
  simp only [reg,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    hc.preimage (continuous_id.matrix_elem i j)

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

section bounds
variable (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)
include hv
theorem clr (x : M I (E V)) : ∃ a : F, a ≠ 0 ∧ reg (O V) (emb V a • x) := by
  choose a ha hm using fun t : I × I => clear v V hv (x t.1 t.2)
  let u := fun t => (a t).val
  have hn (t) : u t ≠ 0 := fun h => ha t (Subtype.ext h)
  refine ⟨∏ t, u t,Finset.prod_ne_zero_iff.mpr fun i _ => hn i,?_⟩
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,← Finset.prod_erase_mul _ u (Finset.mem_univ (i,j)),
    map_mul,mul_assoc]
  exact mul_mem ((memV v V hv _).mpr (prod_mem (fun z _ => (a z).property))) (hm (i,j))

theorem clrP (j : U I (E V)) (l : M I (E V)) :
    ∃ a : F, a ≠ 0 ∧ ∀ x : M I (E V), reg (O V) x →
      emb V a * proj l (j.inv*x*j.val) ∈ O V := by
  obtain ⟨a,ha,h1⟩ := clr v V hv j.inv
  obtain ⟨b,hb,h2⟩ := clr v V hv j.val
  obtain ⟨c,hc,h3⟩ := clr v V hv l
  refine ⟨(a*b)*c,mul_ne_zero (mul_ne_zero ha hb) hc,?_⟩
  intro x hx
  have q := rproj h3 (rmul (rmul h1 hx) h2)
  rw [show (emb V a • j.inv * x * (emb V b • j.val)) =
    (emb V a * emb V b) • (j.inv*x*j.val) by
      rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,mul_smul]] at q
  unfold proj at q ⊢
  rw [map_mul,map_mul, Finset.mul_sum]
  convert q using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring
end bounds

theorem undo (j : U I R) (x : M I R) : j.val*(j.inv*x*j.val)*j.inv=x := by
  simp only [←mul_assoc,j.val_inv,one_mul]
  rw [mul_assoc,j.val_inv,mul_one]

def rev (j : U I R) (x : U I R) := j⁻¹*x*j

section
variable (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include hv k
set_option maxHeartbeats 1400000 in
theorem compactMatrices (j : U I (E V)) :
    ∃ T : Set (M I (E V)), IsCompact T ∧
      ∀ x ∈ closure (source d σ (coeV V)), reg (O V) (j.val*x*j.inv) → j.val*x*j.inv ∈ T := by
  classical
  let e := coeV V
  obtain ⟨T,ft,b,l,h⟩ := frame d σ
  choose a ha hc using fun t : T => clrP v V hv j (e.mapMatrix (l t))
  obtain ⟨D,hD,hi⟩ := box v V hv k
  let S : Set (T → E V) := {z | ∀ t, z t ∈ D}
  let f : (T → E V) → M I (E V) := fun z =>
    lin (e.mapMatrix ∘ b) (fun t => (emb V (a t))⁻¹ * z t)
  have cf : Continuous f := by
    unfold f lin
    exact continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_apply i)).smul continuous_const
  have cs : IsCompact S := isCompact_pi_infinite (s:=fun _ => D) (fun _ => hD)
  let g : M I (E V) → M I (E V) := fun x => j.val*x*j.inv
  have cg : Continuous g := (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨g '' (f '' S), (cs.image cf).image cg,?_⟩
  intro x hx hu
  refine ⟨x,?_,rfl⟩
  have op : IsOpen {y | reg (O V) (g y)} := (rOpen _ (Valued.isOpen_valuationSubring _)).preimage cg
  refine closure_minimal (s:={y | reg (O V) (g y)} ∩ source d σ e) ?_
    (cs.image cf).isClosed (op.inter_closure ⟨hu,hx⟩)
  rintro _ ⟨hu,y,hy,rfl⟩
  obtain ⟨hl,hh⟩ := h y hy
  choose c he using hh
  have he' (t : T) : emb V (c t) = proj (e.mapMatrix (l t)) (e.mapMatrix y) := by
    change e (algebraMap F (B F) (c t)) = _
    rw [he,proj_mp]
  refine ⟨fun t => emb V (a t*c t),fun t => hi _ ((memV v V hv _).mp ?_),?_⟩
  · rw [map_mul,he']
    have q := hc t _ hu
    change _ * proj _ (j.inv*(j.val*e.mapMatrix y*j.inv)*j.val) ∈ _ at q
    rw [show j.inv*(j.val*e.mapMatrix y*j.inv)*j.val = e.mapMatrix y from undo j⁻¹ _] at q
    exact q
  have eq : ∀ t, (emb V (a t))⁻¹ * emb V (a t * c t) = e (proj (l t) y) := by
    intro t
    rw [map_mul, inv_mul_cancel_left₀ (show emb V (a t) ≠ 0 by simp [ha t]),←he t]
    rfl
  change lin _ _ = _
  simp_rw [eq]
  exact (lin_mp e _ _).symm.trans (congrArg e.mapMatrix hl)
end

def iso (j : U I R) (x : M I R) := j.val*x*j.inv
theorem cd (j : U I R) : Continuous (iso j) := (continuous_const.mul continuous_id).mul continuous_const
theorem undo' (j : U I R) (x : M I R) : iso j (iso j⁻¹ x) = x := undo j x

def intPair (W : ValuationSubring R) (x : U I R) := reg W x.val ∧ reg W x.inv
def cut (H : Subgroup (U I R)) (W : ValuationSubring R) : Subgroup H :=
  ⟨⟨⟨{x | intPair W x.val},fun {_ _} a b => ⟨rmul a.1 b.1,rmul b.2 a.2⟩⟩,
    ⟨rone W,rone W⟩⟩,fun {_} a => ⟨a.2,a.1⟩⟩

theorem ccut (H : Subgroup (U I R)) (W : ValuationSubring R)
    (ch : IsClosed (H : Set (U I R))) (ho : IsOpen (W : Set R)) (hw : IsClosed (W : Set R))
    (T : Set (M I R)) (ct : IsCompact T)
    (h : ∀ x : H, x ∈ cut H W → x.val.val ∈ T) :
    IsOpen (cut H W : Set H) ∧ IsCompact (cut H W : Set H) := by
  let m := fun x : H => x.val
  have cv : Continuous (fun x : H => x.val.val) := Units.continuous_val.comp continuous_subtype_val
  have ci : Continuous (fun x : H => x.val.inv) := Units.continuous_coe_inv.comp continuous_subtype_val
  refine ⟨((rOpen W ho).preimage cv).inter ((rOpen W ho).preimage ci),?_⟩
  have cp : IsCompact (T ×ˢ (MulOpposite.unop ⁻¹' T)) :=
    ct.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr ct)
  have co := ch.isClosedEmbedding_subtypeVal.isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage cp)
  exact co.of_isClosed_subset (((rClosed W hw).preimage cv).inter ((rClosed W hw).preimage ci))
    (fun x hx => ⟨h x hx,h x⁻¹ ((cut H W).inv_mem hx)⟩)

theorem fone : fixM d σ 1 := by
  refine ⟨fun i j => ?_,fun g => map_one _⟩
  rw [←mem_separableClosure_iff, Matrix.one_apply]
  split <;> simp

def locG (e : B F →+* R) : Subgroup (U I R) :=
  ⟨⟨⟨{x | x.val ∈ closure (source d σ e)},fun {_ _} h k => smulM d σ e h k⟩,
    subset_closure ⟨1,fone d σ,(map_one _).symm⟩⟩,
    fun {x} hx => sinvM d σ e x hx⟩

def cfg (S : Set (MvPolynomial (ICv.Z I) ℤ)) (V : ValuationSubring (B F)) (j : U I (E V))
    (H : Subgroup (U I (E V))) :=
  ∀ x, x ∈ H ↔ ICv.good S x ∧ iso j⁻¹ x.val ∈ closure (source d σ (coeV V))

section
variable (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include hv k
set_option maxHeartbeats 1650000 in
theorem setup (j : U I (E V)) (S : Set (MvPolynomial (ICv.Z I) ℤ))
    (G₀ : Subgroup (U I (B F))) (hg : ∀ x, x∈G₀ ↔ ICv.good S x) :
    ∃ H : Subgroup (U I (E V)), cfg d σ S V j H ∧ IsClosed (H : Set (U I (E V))) ∧
    IsOpen (cut H (O V) : Set H) ∧ IsCompact (cut H (O V) : Set H) := by
  let e := coeV V
  letI := e.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE e S G₀ hg
  let H := Q ⊓ (locG d σ e).comap (MulAut.conj j⁻¹).toMonoidHom
  have hh : cfg d σ S V j H := by
    intro x
    change x∈Q ∧ (j⁻¹*x*(j⁻¹)⁻¹).val ∈ closure _ ↔ _
    rw [inv_inv,hQ]
    rfl
  have ch : IsClosed (H : Set (U I (E V))) := by
    rw [show (H : Set (U I (E V))) =
        {x | ICv.good S x} ∩ ((iso j⁻¹ ∘ Units.val) ⁻¹' closure (source d σ e)) from Set.ext hh]
    exact (ICv.cl S).inter (isClosed_closure.preimage ((cd _).comp Units.continuous_val))
  refine ⟨H,hh,ch,?_⟩
  obtain ⟨T,ct,ht⟩ := compactMatrices d σ v V hv k j
  apply ccut H (O V) ch (Valued.isOpen_valuationSubring _) (Valued.isClosed_valuationSubring _) T ct
  intro x hx
  have r := ht _ ((hh _).mp x.property).2
  change reg _ (iso j (iso j⁻¹ x.val.val)) → iso j (iso j⁻¹ x.val.val) ∈ T at r
  rw [undo'] at r
  exact r (show intPair _ _ from hx).1
end

theorem fsub {x y : M I (B F)} (hx : fixM d σ x) (hy : fixM d σ y) : fixM d σ (x-y) := by
  constructor
  · exact fun i j => mem_separableClosure_iff.mp (sub_mem
      (mem_separableClosure_iff.mpr (hx.1 i j)) (mem_separableClosure_iff.mpr (hy.1 i j)))
  intro g
  rw [map_sub,hx.2,hy.2]

section glob
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
variable (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
variable (j : ∀ v, U I (E (V v))) (hj : ∀ᶠ v in cofinite, intPair (O (V v)) (j v))
variable (H : ∀ v, Subgroup (U I (E (V v))))
abbrev A := RestrictedProduct (fun v => ↥(H v)) (fun v => (cut (H v) (O (V v)) : Set (H v))) cofinite
include k hv in
theorem eReg (m : M I (B F)) :
    ∀ᶠ v in cofinite, reg (O (V v)) ((coeV (V v)).mapMatrix m) := by
  have hf (a : F) : ∀ᶠ v : Place F in cofinite, a ∈ v.val := by
    filter_upwards [integralAlmostEverywhere k a] with v h
    change Valued.v (embedLocal v a) ≤ 1 at h
    rwa [localValue,ValuationSubring.valuation_le_one_iff] at h
  unfold reg
  refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
  filter_upwards [Exc4.almost hf (m i t)] with v h
  exact (memO (V v) _).mpr (h _ (hv v))

include hv k hj in
set_option maxHeartbeats 1400000 in
theorem point (S : Set (MvPolynomial (ICv.Z I) ℤ))
    (G₀ : Subgroup (U I (B F))) (hg : ∀ y, y ∈ G₀ ↔ ICv.good S y)
    (he : ∀ v, ICv.good S (j v)) (hh : ∀ v, cfg d σ S (V v) (j v) (H v))
    (y : U I (B F)) (hy : y ∈ G₀) (hf : fixM d σ y.val) :
    ∃! x : A V H, ∀ v, (x v).val.val=iso (j v) ((coeV (V v)).mapMatrix y.val) := by
  let u := fun v => j v * ICv.mp (coeV (V v)) y * (j v)⁻¹
  have hx (v) : u v ∈ H v := by
    apply (hh v _).mpr
    constructor
    · letI := (coeV (V v)).toAlgebra
      obtain ⟨Q,hQ⟩ := ICv.groupE (coeV (V v)) S G₀ hg
      have hq := (hQ _).mpr (he v)
      exact (hQ _).mp (Q.mul_mem (Q.mul_mem hq
        ((hQ _).mpr (ICv.go _ ((hg _).mp hy)))) (Q.inv_mem hq))
    · have ht : iso (j v)⁻¹ (u v).val = (coeV (V v)).mapMatrix y.val := undo (j v)⁻¹ _
      exact subset_closure ⟨y.val,hf,ht⟩
  let z := fun v => (⟨u v,hx v⟩ : H v)
  have hz : ∀ᶠ v in cofinite, z v ∈ cut (H v) (O (V v)) := by
    filter_upwards [hj,eReg k V hv y.val,eReg k V hv y.inv] with v hj' h₁ h₂
    exact ⟨rmul (rmul hj'.1 h₁) hj'.2,rmul hj'.1 (rmul h₂ hj'.2)⟩
  refine ⟨⟨z,hz⟩,fun _ => rfl,?_⟩
  intro x hx
  exact RestrictedProduct.ext _ _ (fun v => Subtype.ext (Units.ext (hx v)))


def scalar (l : M I (B F)) (v : Place F) (x : A V H) :=
  proj ((coeV (V v)).mapMatrix l)
    (iso (j v)⁻¹ (x v).val.val - 1)
theorem s1 (l : M I (B F)) (v : Place F) : scalar V j H l v 1 = 0 := by
  have e : iso (j v)⁻¹ ((1:A V H) v).val.val = 1 := by
    change (j v).inv*1*(j v).val = 1
    rw [mul_one, Units.inv_val]
  rw [scalar,e,sub_self]
  simp [proj]
theorem sc (l : M I (B F)) (v : Place F) : Continuous (scalar V j H l v)  := by
  have ce : Continuous (fun x : A V H => x v) := RestrictedProduct.continuous_eval v
  have ct : Continuous (fun x : A V H => (x v).val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp ce)
  exact (pc _).comp (((cd (j v)⁻¹).comp ct).sub continuous_const)

include hv k hj in
set_option maxHeartbeats 1150000 in
theorem near (ho : ∀ v, IsOpen (cut (H v) (O (V v)) : Set (H v)))
    (l : M I (B F)) (w : Place F) :
    ∀ᶠ x in 𝓝 (1:A V H), (∀ v, scalar V j H l v x ∈ O (V v)) ∧
      Valued.v.restrict (scalar V j H l w x) < 1 := by
  have ep : ∀ᶠ x in 𝓝 (1:A V H), ∀ v, x v ∈ cut (H v) (O (V v)) :=
    (RestrictedProduct.isOpen_forall_mem (R := fun v => ↥(H v))
      (A:=fun v => (cut (H v) (O (V v)) : Set (H v))) ho).mem_nhds
        (show ∀ v, (1:A V H) v ∈ cut (H v) (O (V v)) from fun _ => one_mem _)
  have ee : ∀ᶠ v in cofinite, intPair (O (V v)) (j v) ∧
      reg (O (V v)) ((coeV (V v)).mapMatrix l) := hj.and (eReg k V hv l)
  have es : ∀ᶠ x in 𝓝 (1:A V H), ∀ v ∈ {v | ¬ (intPair (O (V v)) (j v) ∧
      reg (O (V v)) ((coeV (V v)).mapMatrix l))}, scalar V j H l v x ∈ O (V v) := by
    refine (eventually_all_finite (eventually_cofinite.mp ee)).mpr fun v _ => ?_
    exact ((Valued.isOpen_valuationSubring _).preimage (sc V j H l v)).mem_nhds
      (show scalar V j H l v 1 ∈ O (V v) by rw [s1]; exact zero_mem _)
  have ez : ∀ᶠ x in 𝓝 (1:A V H), Valued.v.restrict (scalar V j H l w x) < 1 :=
    ((Valued.isOpen_ball _ 1).preimage (sc V j H l w)).mem_nhds (by
      change Valued.v.restrict (scalar V j H l w 1) < 1
      rw [s1,map_zero]
      exact zero_lt_one)
  filter_upwards [ep,es,ez] with x hx hs hc
  refine ⟨fun v => ?_,hc⟩
  by_cases h : intPair (O (V v)) (j v) ∧ reg (O (V v)) ((coeV (V v)).mapMatrix l)
  · have r : intPair (O (V v)) (x v).val := hx v
    exact rproj h.2 (rsub (rmul (rmul h.1.2 r.1) h.1.1) (rone _))
  exact hs v h

include hv k in
theorem zero (a : F) (w : Place F) (hr : ∀ v, emb (V v) a ∈ O (V v))
    (he : Valued.v.restrict (emb (V w) a) < 1) : a = 0 := by
  apply diagonalSmall w k a
  constructor
  · intro v
    change Valued.v (embedLocal v a) ≤ 1
    rw [localValue,ValuationSubring.valuation_le_one_iff]
    exact (memV v _ (hv v) _).mp (hr v)
  change Valued.v.restrict (embedLocal w a) < 1
  rw [Valuation.restrict_lt_one_iff,localValue,←w.val.valuation.map_one,
    ←cmp w _ (hv w),map_one,map_one]
  exact (Valuation.restrict_lt_one_iff _).mp he


include hv k hj in
set_option maxHeartbeats 2200000 in
theorem disc (ho : ∀ v, IsOpen (cut (H v) (O (V v)) : Set (H v))) :
    ∃ W : Set (A V H), IsOpen W ∧ 1∈W ∧ ∀ x∈W,
    (∃ y, fixM d σ y ∧ ∀ v, (x v).val.val=iso (j v) ((coeV (V v)).mapMatrix y)) → x=1 := by
  classical
  by_cases hp : Nonempty (Place F)
  · obtain ⟨w⟩ := hp
    obtain ⟨T,ft,b,l,h⟩ := frame d σ
    have hc := eventually_all.mpr (fun t => near k V hv j hj H ho (l t) w)
    obtain ⟨W,hs,op,hm⟩ := mem_nhds_iff.mp hc
    refine ⟨W,op,hm,?_⟩
    rintro x hx ⟨y,hy,he⟩
    obtain ⟨hb,ha⟩ := h _ (fsub d σ hy (fone d σ))
    have hz (t : T) : proj (l t) (y-1)=0 := by
      obtain ⟨a,hc⟩ := ha t
      have eq (v : Place F) : emb (V v) a = scalar V j H (l t) v x := by
        rw [emb,RingHom.comp_apply,hc,proj_mp,scalar,he,map_sub,map_one]
        rw [show iso (j v)⁻¹ (iso (j v) ((coeV (V v)).mapMatrix y)) =
          (coeV (V v)).mapMatrix y from undo (j v)⁻¹ _]
      have hh : a = 0 := TMA.zero k V hv a w (fun v => by rw [eq];exact (hs hx t).1 v)
        (by rw [eq]; exact (hs hx t).2)
      rw [←hc,hh,map_zero]
    have hy1 : y=1 := by
      apply sub_eq_zero.mp
      rw [←hb]
      simp only [lin,hz,zero_smul,Finset.sum_const_zero]
    refine RestrictedProduct.ext _ _ fun v => Subtype.ext (Units.ext ?_)
    change (x v).val.val = (1 : M I (E (V v)))
    rw [he,hy1,map_one]
    exact (congrArg (· * (j v).inv) (mul_one _)).trans (j v).val_inv
  exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun x _ _ =>
    RestrictedProduct.ext _ _ fun v => (hp ⟨v⟩).elim⟩
end glob

end
end TMA
open TMA

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness : (by
  classical
  exact
    ∀ (p n:ℕ) [Fact p.Prime]
      (F:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F],
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S:Set (MvPolynomial Z ℤ))
      (G:Subgroup (M B)ˣ) (d:Γ→ G)
      (V:P→ ValuationSubring B) (σ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val * (Matrix.of fun i j =>
      g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
    let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
    let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    (∀ g,g∈G↔eqs g) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (j:∀ v,(M (E v))ˣ), (∀ v,eqs (j v)) →
    (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v) →
    ∃ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let rat:=fun x:A=>∃ y,desc d y∧∀ v,
      (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
    (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈loc d v) ∧
    (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v) ∧
    (∀ v, IsClosed (H v:Set (M (E v))ˣ) ∧
      IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) ∧
    (∀ y∈G,desc d y.val → ∃! x:A,∀ v,
      (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y.val a b))*(j v).inv) ∧
    ∃ U:Set A,IsOpen U ∧ 1∈U ∧ ∀ x∈U,rat x → x=1) := by
  classical
  intro p n hp F _ _ _ I M Z coord B Γ P S G d V σ E O inc tw sep desc loc eqs hg hv j he hj
  let d' := fun g => (d g).val
  have hd (x : M B) : desc d x ↔ TMA.fixM d' σ x := by
    apply and_congr_right
    intro _
    apply forall_congr'
    intro g
    rw [TMA.twist_eq,←map_inv]
  have hl (v : P) : loc d v = closure (TMA.source d' σ (coeV (V v))) := by
    apply congrArg closure
    ext a
    apply exists_congr
    intro y
    rw [hd]
    exact and_congr_right fun _ => Matrix.ext_iff
  have hj' : ∀ᶠ v in Filter.cofinite, TMA.intPair (O v) (j v) :=
    hj.mono (fun v h => ⟨fun i k => (h i k).1,fun i k => (h i k).2⟩)
  choose H hH hc ho hk using fun v => TMA.setup d' σ v (V v) (hv v) (ZMod p) (j v) S G hg
  refine ⟨H,fun v => TMA.cut (H v) (O v),?_⟩
  intro A rat
  refine ⟨?_,?_,fun v => ⟨hc v,ho v,hk v⟩,?_,?_⟩
  · intro v x
    rw [hl]
    exact hH v x
  · intro v x
    exact ⟨fun h i t => ⟨h.1 i t,h.2 i t⟩,
      fun h => ⟨fun i t => (h i t).1,fun i t => (h i t).2⟩⟩
  · exact fun y hy h => TMA.point d' σ (ZMod p) V hv j hj' H S G hg he hH y hy ((hd _).mp h)
  obtain ⟨W,hw,hm,hx⟩ := TMA.disc d' σ (ZMod p) V hv j hj' H ho
  refine ⟨W,hw,hm,?_⟩
  rintro x hx' ⟨y,hy,he'⟩
  exact hx x hx' ⟨y,(hd y).mp hy,he'⟩
