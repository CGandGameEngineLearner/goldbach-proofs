import Mathlib
-- Adapted from Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness, @king-ty, f27fe09f80043359cefd1141511c3dad7ebb38f4, Apache-2.0.

private lemma scout_rat {F : Type} [Field F] (x : AlgebraicClosure F)
    (hx : IsSeparable F x) (h : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, x = g x) :
    ∃ y : F, algebraMap F _ y = x := by
  change x ∈ (⊥ : Subalgebra F (AlgebraicClosure F))
  by_contra hn
  obtain ⟨y, hne, hc⟩ := (notMem_iff_exists_ne_and_isConjRoot hx (IsAlgClosed.splits _)).mp hn
  obtain ⟨g, hg⟩ := hc.symm.exists_algEquiv
  exact hne ((h g).trans hg)

private lemma scout_loc {F E I : Type} [Field F] [TopologicalSpace E]
    (inc : AlgebraicClosure F → E) (m : Matrix I I E) :
    m ∈ closure {a : Matrix I I E | ∃ b : Matrix I I (AlgebraicClosure F),
      ((∀ i j, IsSeparable F (b i j)) ∧
        ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j, b i j = g (b i j)) ∧
      ∀ i j, a i j = inc (b i j)} ↔
      ∀ i j, m i j ∈ closure (Set.range fun x : F => inc (algebraMap F _ x)) := by
  let s := Set.range fun x : F => inc (algebraMap F _ x)
  let t := Set.pi (Set.univ : Set I) fun _ => Set.pi (Set.univ : Set I) fun _ => s
  have he : {a : Matrix I I E | ∃ b : Matrix I I (AlgebraicClosure F),
      ((∀ i j, IsSeparable F (b i j)) ∧
        ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j, b i j = g (b i j)) ∧
      ∀ i j, a i j = inc (b i j)} = t := by
    ext a
    constructor
    · rintro ⟨b, ⟨hs, hg⟩, h⟩ i _ j _
      obtain ⟨y, hy⟩ := scout_rat _ (hs i j) (fun g => hg g i j)
      exact ⟨y, (congrArg inc hy).trans (h i j).symm⟩
    · intro h
      have hh : ∀ i j, ∃ x : F, inc (algebraMap F _ x) = a i j :=
        fun i j => h i (Set.mem_univ i) j (Set.mem_univ j)
      choose x hx using hh
      exact ⟨Matrix.of fun i j => algebraMap F _ (x i j),
        ⟨fun i j => isSeparable_algebraMap (x i j), fun g i j => (g.commutes _).symm⟩,
        fun i j => (hx i j).symm⟩
  rw [he]
  change (m : I → I → E) ∈ closure t ↔ _
  exact (mem_closure_pi (x := fun i j => m i j) (I := Set.univ)
    (s := fun _ => Set.pi (Set.univ : Set I) fun _ => s)).trans
      ⟨fun h i j => mem_closure_pi.mp (h i (Set.mem_univ i)) j (Set.mem_univ j),
       fun h i _ => mem_closure_pi.mpr fun j _ => h i j⟩


private def scout_eqs {I T : Type} [Fintype I] [DecidableEq I] [Field T]
    (S : Set (MvPolynomial (Bool × I × I) ℤ)) (g : (Matrix I I T)ˣ) : Prop :=
  ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom T)
    (fun i => if i.1 then g.val i.2.1 i.2.2 else g.inv i.2.1 i.2.2) f = 0

private lemma scout_group {I A E : Type} [Fintype I] [DecidableEq I]
    [Field A] [Field E] [TopologicalSpace A] [TopologicalSpace E]
    (i : A →+* E) (hi : Topology.IsEmbedding i)
    (S : Set (MvPolynomial (Bool × I × I) ℤ)) (H : Subgroup (Matrix I I A)ˣ)
    (hh : ∀ g, g ∈ H ↔ scout_eqs S g) :
    ∃ (D : Subgroup (Matrix I I E)ˣ) (e : D ≃ₜ* H),
      (∀ g, g ∈ D ↔ scout_eqs S g ∧ ∀ a b, g.val a b ∈ Set.range i) ∧
      (∀ x : D, ∀ a b, x.val.val a b = i ((e x).val.val a b)) := by
  let m : Matrix I I A →+* Matrix I I E := i.mapMatrix
  let u := Units.map m.toMonoidHom
  have hm : Topology.IsEmbedding m.toMonoidHom := hi.matrix_map
  have hu : Topology.IsEmbedding u := hm.units_map
  have he : ∀ g, scout_eqs S (u g) ↔ scout_eqs S g := by
    intro g
    let c : Bool × I × I → A := fun j => if j.1 then g.val j.2.1 j.2.2 else g.inv j.2.1 j.2.2
    have hc : (fun j : Bool × I × I =>
        if j.1 then (u g).val j.2.1 j.2.2 else (u g).inv j.2.1 j.2.2) = i ∘ c := by
      funext j
      cases j with | mk b k => cases b <;> rfl
    unfold scout_eqs
    rw [hc]
    have hcast : Int.castRingHom E = i.comp (Int.castRingHom A) := Subsingleton.elim _ _
    rw [hcast]
    simp only [← MvPolynomial.eval₂_comp_left, map_eq_zero]
    rfl
  let D := H.map u
  let e := H.equivMapOfInjective u hu.injective
  have h1 : Continuous e := (hu.continuous.comp continuous_subtype_val).subtype_mk _
  have h2 : Continuous e.symm := by
    apply Continuous.subtype_mk
    apply hu.continuous_iff.mpr
    have eq : (u ∘ fun x : D => (e.symm x).val) = fun x => x.val := by
      funext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    exact eq.symm ▸ (show Continuous (fun x : D => x.val) from continuous_subtype_val)
  let fe : H ≃ₜ* D := { e with continuous_toFun := h1, continuous_invFun := h2 }
  refine ⟨D, fe.symm, ?_, ?_⟩
  · intro g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(he x).mpr ((hh x).mp hx), fun a b => ⟨x.val a b, rfl⟩⟩
    · rintro ⟨hg, h⟩
      choose f hf using h
      let B := Matrix.of f
      have hB : m B = g.val := Matrix.ext fun a b => hf a b
      have hb : IsUnit B := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        intro hd
        have hz : (m B).det = 0 := (i.map_det B).symm.trans ((congrArg i hd).trans (map_zero i))
        rw [hB] at hz
        exact (Matrix.isUnits_det_units g).ne_zero hz
      have heq : u hb.unit = g := Units.ext hB
      exact ⟨hb.unit, (hh _).mpr ((he _).mp (heq.symm ▸ hg)), heq⟩
  · intro x a b
    exact congrArg (fun y : D => y.val.val a b) (e.apply_symm_apply x).symm


open Filter Topology
open UniformSpace hiding mem_nhds_iff
namespace SplitValuation
noncomputable section
abbrev B (F : Type) [Field F] := AlgebraicClosure F
abbrev E {F : Type} [Field F] (V : ValuationSubring F) := V.valuation.Completion
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
def coeV (V : ValuationSubring F) : F →+* E V :=
  Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
variable (v : ValuationSubring F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v)
abbrev O {T : Type} [Field T] (W : ValuationSubring T) := (Valued.v (R := E W)).valuationSubring
theorem memO {T : Type} [Field T] (W : ValuationSubring T) (y : T) :
    coeV W y ∈ O W ↔ y ∈ W := by
  change Valued.v (↑(WithVal.toVal W.valuation y) : E W) ≤ 1 ↔ _
  rw [Valued.valuedCompletion_apply, WithVal.valued_toVal, W.valuation_le_one_iff]
def emb := (coeV V).comp (algebraMap F (B F))
include hv
theorem memV (a : F) : emb V a ∈ O V ↔ a ∈ v := by
  rw [emb,RingHom.comp_apply,memO,←ValuationSubring.mem_comap,hv]

theorem denom (z : B F) : ∃ a : v, a ≠ 0 ∧ algebraMap F (B F) a.val * z ∈ V := by
  let R : ValuationSubring F := v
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

theorem clear (x : E V) : ∃ a : v, a ≠ 0 ∧ emb V a.val * x ∈ O V := by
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
    Valued.v (emb V x) < Valued.v (emb V y) ↔ v.valuation x < v.valuation y := by
  by_cases h : x=0
  · subst x
    simp [pos_iff_ne_zero]
  have hp : 0 < Valued.v (emb V x) := by simp [pos_iff_ne_zero,h]
  have hp' : 0 < v.valuation x := by simp [pos_iff_ne_zero,h]
  rw [←not_le,←div_le_one₀ hp,←map_div₀,←map_div₀,not_congr
    (show Valued.v (emb V (y/x)) ≤ 1 ↔ _ from memV v V hv _),←v.valuation_le_one_iff,
    map_div₀,div_le_one₀ hp',not_le]

def inc₀ := (emb V).comp (WithVal.equiv v.valuation).toRingHom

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
  let t := WithVal.toVal v.valuation a.val
  have nt : t ≠ 0 := fun h => ha (Subtype.ext (congrArg (WithVal.ofVal) h))
  refine ⟨Units.mk0 (Valued.v.restrict t) (by simp [nt]),trivial,?_⟩
  intro x hx
  change Valued.v.restrict (inc₀ v V x) < γ.val
  rw [←ez,Valuation.restrict_lt_iff]
  refine lt_of_lt_of_le ((cmp v V hv (WithVal.ofVal x) a.val).mpr ?_) le
  exact (Valuation.restrict_lt_iff (Valued.v (R:=WithVal v.valuation))).mp hx

theorem induced : IsUniformInducing (inc₀ v V) := by
  apply AddMonoidHom.isUniformInducing_of_isInducing
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  apply le_antisymm
  · rw [← tendsto_iff_comap]
    simpa only [map_zero] using (uc v V hv).continuous.tendsto 0
  rw [((Valued.hasBasis_nhds_zero _ _).comap _).le_basis_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨r,s,hr,hs,he⟩ := Valuation.restrict_exists_div_eq (Valued.v (R:=WithVal v.valuation)) γ
  let z := r/s
  have hp : 0 < Valued.v z := by dsimp [z]; rw [map_div₀]; exact div_pos hr hs
  have ez : Valued.v.restrict z = γ.val := (map_div₀ _ r s).trans he
  have nz : z ≠ 0 := by intro e; simp [e] at hp
  refine ⟨Units.mk0 (Valued.v.restrict (inc₀ v V z)) (by simp [nz]),trivial,?_⟩
  intro x hx
  change Valued.v.restrict x < γ.val
  rw [← ez, Valuation.restrict_lt_iff]
  exact (cmp v V hv (WithVal.ofVal x) (WithVal.ofVal z)).mp
    ((Valuation.restrict_lt_iff (Valued.v (R:=E V))).mp hx)
end
end SplitValuation
open SplitValuation in
lemma scout_inc (F : Type) [Field F] (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (V : ValuationSubring (AlgebraicClosure F)) (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v) :
    ∃ i : E v →+* E V, Continuous i ∧ Topology.IsEmbedding i ∧
      (∀ x : F, i (coeV v x) = emb V x) ∧
      Set.range i = closure (Set.range (emb V)) ∧
      (∀ x, i x ∈ O V ↔ x ∈ O v) := by
  let i := Completion.extensionHom (inc₀ v V) (uc v V hv).continuous
  have hu : IsUniformInducing i := Completion.isUniformInducing_extension (induced v V hv)
  have hc := hu.uniformContinuous.continuous
  have he : ∀ x : F, i (coeV v x) = emb V x := fun x =>
    Completion.extensionHom_coe (inc₀ v V) (uc v V hv).continuous (WithVal.toVal v.valuation x)
  refine ⟨i,hc,⟨hu.isInducing,i.injective⟩,he,?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      refine Completion.induction_on (p:=fun t => i t ∈ closure (Set.range (emb V))) x
        (isClosed_closure.preimage hc) (fun t => subset_closure ⟨WithVal.ofVal t,(he _).symm⟩)
    · exact closure_minimal (by rintro _ ⟨x,rfl⟩; exact ⟨_, he x⟩) hu.isComplete_range.isClosed
  · intro x
    refine Completion.induction_on (p:=fun t => i t ∈ O V ↔ t ∈ O v) x ?_ ?_
    · have h := ((Valued.isClosed_valuationSubring (E V)).preimage hc).inter
        (Valued.isClosed_valuationSubring (E v))
      have k := ((Valued.isOpen_valuationSubring (E V)).preimage hc).isClosed_compl.inter
        (Valued.isOpen_valuationSubring (E v)).isClosed_compl
      convert h.union k using 1
      ext t
      change (_ ↔ _) ↔ (_ ∧ _ ∨ ¬_ ∧ ¬_)
      tauto
    · intro t
      change i (coeV v (WithVal.ofVal t)) ∈ O V ↔ coeV v (WithVal.ofVal t) ∈ O v
      rw [he,memV v V hv,memO]





theorem Conjectures.LanglandsBridges.V4SplitCompletionDescent : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F],
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := Bool × I × I
    let coord := fun {R : Type} [Field R] (a b : M R) (i : Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    ∀ (v : ValuationSubring F) [IsDiscreteValuationRing v] (V : ValuationSubring B),
    V.comap (algebraMap F B) = v →
    let E := V.valuation.Completion
    let A := v.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let R := (Valued.v (R := A)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let desc := fun a : M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g : Γ, ∀ i j, a i j=g (a i j)
    let loc := closure {a : M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let base := closure (Set.range fun x : F => inc (algebraMap F B x))
    ∀ (S : Set (MvPolynomial Z ℤ)) (H : Subgroup (M A)ˣ),
    let eqs := fun {T : Type} [Field T] (g : (M T)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom T) (coord g.val g.inv) f = 0
    (∀ g, g ∈ H ↔ eqs g) →
    ∃ (i : A →+* E) (D : Subgroup (M E)ˣ) (e : D ≃ₜ* H),
      (∀ x : F, i (↑(WithVal.toVal v.valuation x) : A) = inc (algebraMap F B x)) ∧
      Set.range i = base ∧
      (∀ x, i x ∈ O ↔ x ∈ R) ∧
      (∀ g, g ∈ D ↔ eqs g ∧ g.val ∈ loc) ∧
      (∀ x : D, ∀ a b, x.val.val a b = i ((e x).val.val a b))) := by
  classical
  intro p n hp F hf ha hfield I M Z coord B Γ v hv V hV E A O R inc desc loc base S H eqs hh
  obtain ⟨i, hc, hi, hinc, hiR, ho⟩ := scout_inc F v V hV
  obtain ⟨D, e, hD, he⟩ := scout_group (I := Fin n) i hi S H hh
  refine ⟨i, D, e, hinc, hiR, ho, ?_, he⟩
  intro g
  refine (hD g).trans (and_congr Iff.rfl ?_)
  rw [hiR]
  exact (scout_loc inc g.val).symm
