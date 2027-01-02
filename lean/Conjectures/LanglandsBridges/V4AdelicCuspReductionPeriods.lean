import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction
import Conjectures.LanglandsBridges.V2LatticeUntwistCusp
import Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume
open Central100
open LocalGeo100
open ResearchSupport.Defs.Ramanujan Filter Topology LocalGeo100.RadA
namespace PeriodVolume100
noncomputable section

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {Λ : Type} [CommGroup Λ] [IsMulTorsionFree Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]

lemma discr (Q : Subgroup A) (h : ∃ W : Set A, IsOpen W ∧ 1 ∈ W ∧
    ∀ x ∈ W, x ∈ Q → x = 1) : DiscreteTopology Q := by
  obtain ⟨W,ho,h1,hW⟩ := h
  apply discreteTopology_of_isOpen_singleton_one
  have e : ({1} : Set Q) = Subtype.val ⁻¹' W := by
    ext x
    constructor
    · rintro (rfl : x = 1)
      exact h1
    · intro hx
      exact Subtype.ext (hW _ hx x.property)
  rw [e]
  exact ho.preimage continuous_subtype_val

lemma alone (Q : Subgroup A) [DiscreteTopology Q] :
    ∃ W : Set A, IsOpen W ∧ 1 ∈ W ∧ ∀ x ∈ W, x ∈ Q → x = 1 := by
  have h : IsOpen ({1} : Set Q) := isOpen_discrete _
  obtain ⟨W,ho,e⟩ := isOpen_induced_iff.mp h
  refine ⟨W,ho,?_,?_⟩
  · change (1 : Q) ∈ Subtype.val ⁻¹' W
    rw [e]
    exact Set.mem_singleton _
  · intro x hx hq
    have a : (⟨x,hq⟩ : Q) ∈ Subtype.val ⁻¹' W := hx
    rw [e] at a
    exact congrArg Subtype.val (show (⟨x,hq⟩ : Q) = 1 from a)

lemma addon (d : A →* Λ) (Q Z : Subgroup A) [DiscreteTopology Q]
    (hZ : Z ≤ Subgroup.center A) (hd : Continuous d) (hq : Q ≤ d.ker)
    (hi : Set.InjOn d (Z : Set A)) : DiscreteTopology ↥(Q ⊔ Z) := by
  classical
  letI : Z.Normal := Subgroup.normal_of_le_center hZ
  obtain ⟨W,ho,h1,hW⟩ := alone Q
  apply discr
  refine ⟨W ∩ d ⁻¹' {1}, ho.inter ((isOpen_discrete _).preimage hd),
    ⟨h1,show d 1 = 1 from map_one _⟩,?_⟩
  intro x hx hx'
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  have a : d (y*z) = 1 := hx.2
  rw [map_mul,show d y = 1 from hq hy,one_mul] at a
  have e : z = 1 := hi hz Z.one_mem (a.trans (map_one _).symm)
  exact hW _ hx.1 (by simpa [e] using hy)

lemma extend (d : A →* Λ) (Q Z : Subgroup A)
    (hZ : Z ≤ Subgroup.center A) (hd : Continuous d) (hq : Q ≤ d.ker)
    (hi : Set.InjOn d (Z : Set A)) (χ : ↥(Q ⊔ Z) →* ℂˣ)
    (hχ : ∀ δ : ↥(Q ⊔ Z), δ.val ∈ Q → χ δ = 1) :
    ∃ ν : A →* ℂˣ, Continuous ν ∧ ∀ δ : ↥(Q ⊔ Z), ‖(χ δ : ℂ)‖ = ‖(ν δ.val : ℂ)‖ := by
  classical
  letI : Z.Normal := Subgroup.normal_of_le_center hZ
  let ω := χ.comp (Subgroup.inclusion (show Z ≤ Q ⊔ Z from le_sup_right))
  obtain ⟨η,he,_⟩ := Conjectures.LanglandsBridges.V2LatticeUntwistCusp A Λ Empty d Z ω
    (fun _ => ⊥) (fun _ => 0) (fun _ i => Fin.elim0 i)
    (fun _ _ => 0) hd hi (fun _ => bot_le)
  refine ⟨η.comp d, (continuous_of_discreteTopology (f := η)).comp hd,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  let u : ↥(Q ⊔ Z) := ⟨y, (show Q ≤ Q ⊔ Z from le_sup_left) hy⟩
  let v : ↥(Q ⊔ Z) := ⟨z, (show Z ≤ Q ⊔ Z from le_sup_right) hz⟩
  change ‖(χ (u*v) : ℂ)‖ = ‖(η (d (y*z)) : ℂ)‖
  rw [map_mul χ,hχ u hy,one_mul,map_mul d,show d y = 1 from hq hy,one_mul,
    show η (d z) = χ v from he ⟨z,hz⟩]

lemma volume [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
    (D : Subgroup A) [DiscreteTopology D] (haar :
      letI : MeasurableSpace A := borel A
      ∃ m : MeasureTheory.Measure A, m.IsHaarMeasure ∧ m.IsMulRightInvariant) :
    ∃ (Y : Type) (ty : TopologicalSpace Y) (meas : MeasurableSpace Y),
      letI := ty
      letI := meas
      ∃ (_ : T2Space Y) (_ : BorelSpace Y) (π : A → Y)
        (act : A → Y → Y) (μ : MeasureTheory.Measure Y),
          MeasureTheory.IsFiniteMeasureOnCompacts μ ∧ MeasureTheory.Measure.IsOpenPosMeasure μ ∧
          Topology.IsQuotientMap π ∧ (∀ x y, π x = π y ↔ x*y⁻¹∈D) ∧
          (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) ∧
          ∀ a x, act a (π x) = π (x*a) := by
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  obtain ⟨m,hm,rm⟩ := haar
  letI : m.IsHaarMeasure := hm
  letI : m.IsMulRightInvariant := rm
  letI : MeasurableSpace (A ⧸ D) := borel _
  obtain ⟨hp,hf,ha,μ,mc,mp,ma,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume A D m
  exact ⟨A ⧸ D,inferInstance,borel _,inferInstance,⟨rfl⟩,fun a => (↑(a⁻¹) : A ⧸ D),
    fun g y => g⁻¹ • y,μ,mc,mp,hp,hf,ma,ha⟩

lemma parts (Q Z : Subgroup A) (hZ : Z ≤ Subgroup.center A)
    (rat : A → Prop) (hr : ∀ x, x ∈ Q ↔ rat x) :
    ∀ a ∈ Q ⊔ Z, ∃ g, rat g ∧ g⁻¹*a ∈ Subgroup.center A := by
  letI : Z.Normal := Subgroup.normal_of_le_center hZ
  intro a ha
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
  exact ⟨y,(hr _).mp hy,by rw [inv_mul_cancel_left]; exact hZ hz⟩

end
end PeriodVolume100
open PeriodVolume100
/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/LanglandsBridges/V4OnePlaceSiegelCover/BoundedReduction.lean 93fc2cbbea367e063d96d2ab5c92e44ee09947aef8c7c87bcf309c5a20ae04a1
lean/Conjectures/LanglandsBridges/V4OnePlaceSiegelCover/AdelicCover.lean 09f7ef49359723b5ad0b30fea01949b8672c8646d56e077db7c2839f53946768
lean/Conjectures/LanglandsBridges/V4OnePlaceSiegelCover/Cocharacters.lean 58bf342d59746e59b4d507d45c30be68c0ab39e959afcbdc9209000510f81683
Modifications for this proof: specialized the reduction to a prescribed place. Retained the order-one
condition and the origin of central factors in the cocharacter lattice.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
open LocalGeo100

noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction PIIntegral100.CQ
open scoped Classical
namespace ULevel
set_option maxHeartbeats 1100000 in
theorem field_at100 (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}
    (H : GroupModel F n) (hr : GeomReductive H.geom) :
    ∀ w : ResearchSupport.Defs.Ramanujan.Place F, ∃ s : Fˣ, (s⁻¹).val ∉ w.val ∧
    (∀ x : F, x ≠ 0 → x⁻¹ ∉ w.val → x*s.val⁻¹ ∈ w.val) ∧ boundedCosets H w s := by
  intro w
  let i := (algebraMap F (AlgebraicClosure F)).comp
    ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k)))
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : CharP (AlgebraicClosure F) (ringChar k) :=
    charP_of_injective_ringHom i.injective _
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  obtain ⟨t,ht,hf,hs⟩ := Parameter.coordinate k F
  have := AlgebraicCurve.isCurveOver_of_transcendental ht hf hs
  have hg := genusFromParameter (Order.curve w k) t ht hf hs
  obtain ⟨s,hs',hs₀⟩ := uniform k w
  obtain ⟨m,I,fi,R,hR,sep,hsm⟩ := PIIntegral100.CQ.Seal.exact_rep (ringChar k) H hr
  refine ⟨s,hs₀,?_,from_family k R hR sep hsm hg (InnerFormsIntegral100.integers_compact k) w s hs'⟩
  intro x hx he
  have neg : ¬0 ≤ (Order.curve w k).ord x⁻¹ :=
    fun h => he ((Order.curve w k).mem_toValuationSubring_of_ord_nonneg h)
  apply (Order.curve w k).mem_toValuationSubring_of_ord_nonneg
  rw [AlgebraicCurve.Place.ord_inv] at neg
  rw [AlgebraicCurve.Place.ord_mul (Order.curve w k) hx (inv_ne_zero s.ne_zero),
    AlgebraicCurve.Place.ord_inv,hs']
  omega

end ULevel
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction SatakeData
open Matrix.GeneralLinearGroup
open scoped Classical Pointwise
namespace ULevel
variable {F : Type} [Field F] {n r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {H : GroupModel F n} {c : MatGroup n (TMA.B F)}
theorem diag_at100 (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hp : ∀ g : TMA.G F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hreg : ∃ h, (∀ g i, grade w h (σ g i) = grade w h i) ∧ ∀ d ∈ D, SatakeData.pairing d.1 h ≠ 0)
    (hs : ∀ i j, IsSeparable F (c.val i j))
    (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hcs : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i)
    (hH : ∀ x, x ∈ H.geom ↔ c * x * c⁻¹ ∈ G)
    (hr : GeomReductive H.geom) :
    ∀ v₀ : ResearchSupport.Defs.Ramanujan.Place F, ∃ s : Fˣ, (s⁻¹).val ∉ v₀.val ∧
    (∀ x : F, x ≠ 0 → x⁻¹ ∉ v₀.val → x*s.val⁻¹ ∈ v₀.val) ∧
      ∃ C : CompactLevel F n, diagBounds H σ w v₀ s C := by
  intro v₀
  obtain ⟨s,hs₀,hsu,C,B,hB,hC⟩ := field_at100 (ZMod p) F H hr v₀
  have : Finite ↥B := hB
  choose L hL hr' using fun U : B => rotations p hG hm ho hp hreg hs hc hcs hH U.val
  obtain ⟨C',hC'⟩ := shifted_tail (away p) C (⋃ U, L U) (Set.finite_iUnion hL)
  refine ⟨s,hs₀,hsu,C',fun b hb hb' => ?_⟩
  obtain ⟨U,hU,A,hA,e,he,hfit⟩ := hC b hb hb'
  obtain ⟨W,hW,a,ha,hg,heq⟩ := hr' ⟨U,hU⟩ e he
  refine ⟨A * (U * W⁻¹),Subgroup.mul_mem _ hA hg,a,ha,fun v => ?_⟩
  have hv := hC' v _ (hfit v) W (Set.mem_iUnion.mpr ⟨⟨U,hU⟩,hW⟩)
  rwa [move_step v v₀ s e _ U W A (heq s)] at hv

end ULevel
end
end
section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction SatakeData
open Matrix.GeneralLinearGroup
open scoped Classical Pointwise
namespace ULevel
variable {F : Type} [Field F] {n r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {H : GroupModel F n} {c : MatGroup n (TMA.B F)}

variable {V : ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring (TMA.B F)}
    {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}

set_option maxHeartbeats 1500000 in
theorem siegelRaw100 (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hp : ∀ g : TMA.G F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hreg : ∃ h, (∀ g i, grade w h (σ g i) = grade w h i) ∧ ∀ d ∈ D, SatakeData.pairing d.1 h ≠ 0)
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hl : USieg.Local S σ V L)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v))
    (hK : ∀ v, IsCompact (K v : Set (L v))) (Q : Subgroup (USieg.Ad K))
    (hQ : ∀ x, x ∈ Q ↔ ∃ y, RadA.desc σ y ∧
      ∀ v i j, (x v).val.val i j = TMA.coeV (V v) (y i j)) :
    ∀ v₀ : ResearchSupport.Defs.Ramanujan.Place F, ∃ s : Fˣ, (s⁻¹).val ∉ v₀.val ∧
    (∀ x : F, x ≠ 0 → x⁻¹ ∉ v₀.val → x*s.val⁻¹ ∈ v₀.val) ∧ ∃ C : Set (USieg.Ad K), IsCompact C ∧
    ∀ x : USieg.Ad K, ∃ q ∈ Q, ∃ a : Lattice r, (∀ g i, grade w a (σ g i) = grade w a i) ∧
      ∃ t : USieg.Ad K, USieg.step w v₀ s a t ∧ ∃ y ∈ C, x = q*t*y := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  obtain ⟨c,hs,hc,hcs⟩ := SieD.basis p σ ho
  obtain ⟨H,hr,he,hM⟩ := SieD.model p hG hm hp hs hc
  intro v₀
  obtain ⟨s,hs₀,hsu,C,hC⟩ := diag_at100 p hG hm ho hp hreg hs hc hcs he hr v₀
  obtain ⟨B,hB,hb⟩ := compact_inv p c hv hl hk hK C
  refine ⟨s,hs₀,hsu,B,hB,fun x => ?_⟩
  obtain ⟨b,hbl,hbi,hbe⟩ := lift_inv p hv hl hk hs hc hM x
  obtain ⟨q,hq,a,ha,hfits⟩ := hC b hbl hbi
  obtain ⟨u,hu,hu'⟩ := SieD.point_at p V hv hs hc hM hl hk Q hQ q hq
  have ha' : ∀ g i, grade w (-a) (σ g i) = grade w (-a) i := by
    intro g i
    rw [USieg.grade_neg',USieg.grade_neg',ha]
  obtain ⟨t,ht⟩ := USieg.step_exists hG hm hl K v₀ s (-a) ha'
  refine ⟨u,hu,-a,ha',t,ht,(u*t)⁻¹*x,hb _ ?_,by rw [mul_inv_cancel_left]⟩
  intro v
  refine ⟨_,hfits v,?_⟩
  rw [mul_inv_rev,inv_inv,map_mul,map_mul,hbe]
  change ((x⁻¹) v).val * ((u v).val * (t v).val) = _
  rw [hu' v,SieD.step_at V hv hcs ha ht v,mul_assoc]
  rfl
end ULevel
end
end
section
namespace USieg
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan RParIntegral100
open LiuWeyl.WN LiuWeyl.WY
variable {F : Type} [Field F] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {G : Subgroup (TMA.U (Fin n) (TMA.B F))}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ : TMA.G F →* Equiv.Perm (Fin n)}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)}
theorem shrinkAt100 (hg : ∀ g, g ∈ G ↔ ICv.good S g) (hm : model G w D)
    (hl : Local S σ V H) (K : ∀ v, Subgroup ↥(H v)) (Q : Subgroup (Ad K))
    (v₀ : Place F) (s : Fˣ) (Ξ : Subgroup (Ad K))
    (inXi : ∀ a t, (∀ g i, grade w a (σ g i) = grade w a i) →
      (∀ d ∈ D, pairing d.1 a = 0) → step w v₀ s a t → t ∈ Ξ)
    (hcover :
      ∃ C : Set (Ad K), IsCompact C ∧ ∀ x : Ad K,
        ∃ q ∈ Q, ∃ a : Lattice r, (∀ g i, grade w a (σ g i) = grade w a i) ∧
          ∃ t : Ad K, step w v₀ s a t ∧ ∃ y ∈ C, x = q*t*y) :
      ∃ R : Set (Lattice r), (∀ a ∈ R, ∀ g i, grade w a (σ g i) = grade w a i) ∧
        Set.InjOn (fun a : Lattice r => fun d : ↥D => pairing d.val.1 a) R ∧
        ∃ C : Set (Ad K), IsCompact C ∧ ∀ x : Ad K,
          ∃ q ∈ Q, ∃ z : Ξ, ∃ a ∈ R, ∃ t : Ad K,
            step w v₀ s a t ∧ ∃ y ∈ C, x = q*z.val*t*y := by
  obtain ⟨C,hC,hx⟩ := hcover
  let Z := {a : Lattice r | ∀ g i, grade w a (σ g i) = grade w a i}
  let f := fun (a : Lattice r) (d : ↥D) => pairing d.val.1 a
  obtain ⟨R,hR,hf⟩ := Set.exists_subset_bijOn Z f
  refine ⟨R,fun _ h => hR h,hf.injOn,C,hC,?_⟩
  intro x
  obtain ⟨q,hq,a,ha,t,ht,y,hy,eq⟩ := hx x
  obtain ⟨b,hb,e⟩ := hf.surjOn (show f a ∈ f '' Z from ⟨a,ha,rfl⟩)
  have hfix : ∀ g i, grade w (a-b) (σ g i) = grade w (a-b) i := by
    intro g i
    have he (j) : grade w (a-b) j = grade w a j - grade w b j := pair_right_sub _ _ _
    rw [he,he,ha,hR hb g i]
  have hz : ∀ d ∈ D, pairing d.1 (a-b) = 0 := by
    intro d hd
    rw [pair_right_sub]
    exact sub_eq_zero.mpr (congrFun e ⟨d,hd⟩).symm
  obtain ⟨z,hz'⟩ := step_exists hg hm hl K v₀ s (a-b) hfix
  obtain ⟨u,hu⟩ := step_exists hg hm hl K v₀ s b (hR hb)
  refine ⟨q,hq,⟨z,inXi (a-b) z hfix hz hz'⟩,b,hb,u,hu,y,hy,?_⟩
  change x = q*z*u*y
  rw [mul_assoc q z,step_prod hz' hu ht,eq]

end
end USieg
end
namespace Periods100
noncomputable section
open Filter Topology
open scoped Pointwise
section
variable {A B : Type} [Group A] (Q : Subgroup A) (N : B → A → Prop)

lemma sampled : (by
  exact
    let U := fun (b : B × ↥Q) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
    ∀ S₀ : B → Finset A → Finset A,
        (∀ b W, (S₀ b W).Nonempty ∧ ∀ a∈S₀ b W, N b a) →
        ∃ S₁ : (B × ↥Q) → Finset A → Finset A,
          (∀ b W, (S₁ b W).Nonempty ∧ ∀ a∈S₁ b W, U b a) ∧
          (∀ b W, S₁ (b,1) W = S₀ b W) ∧
          ∀ (L : Finset A) (P₀ : Finset (B × ↥Q)),
            ∃ (L' : Finset A) (P' : Finset B) (E' : Finset Q),
              L ⊆ L' ∧ ∀ (k : Type) [Field k] (f : A → k),
                (∀ γ∈E', ∀ x∈L', f (γ.val*x) = f x) →
                (∀ b∈P', ∀ W : Finset A, W ⊆ L' → ∀ x∈W, ∀ y∈L', N b y →
                  (∑ a∈S₀ b W, f (a*y*x)) = 0) →
                ∀ b∈P₀, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, U b y →
                  (∑ a∈S₁ b W, f (a*y*x)) = 0) := by
  classical
  intro U S₀ hS
  let move (q : Q) (W : Finset A) := W.image (fun x => q.val*x)
  let undo (q : Q) (a : A) := q.val⁻¹*a*q.val
  let S₁ := fun (b : B × ↥Q) W => (S₀ b.1 (move b.2 W)).image (undo b.2)
  refine ⟨S₁,?_,?_,?_⟩
  · intro b W
    refine ⟨(hS _ _).1.image _,?_⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    change N b.1 (b.2.val * undo b.2 x * b.2.val⁻¹)
    rw [show b.2.val * undo b.2 x * b.2.val⁻¹ = x by unfold undo;group]
    exact (hS _ _).2 x hx
  · intro b W
    simp [S₁,move,undo]
    congr 1
    ext
    simp
  intro L P
  let sets := P.biUnion fun b => L.powerset.biUnion fun W => S₁ b W
  let terms := (sets * L) * L
  let large := P.biUnion fun b => move b.2 L ∪ L.image (fun y => b.2.val*y*b.2.val⁻¹)
  let L' := L ∪ terms ∪ large
  refine ⟨L',P.image Prod.fst,P.image Prod.snd,?_,?_⟩
  · exact fun t ht => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl ht)))
  intro k _ f hleft hzero b hb W hw x hx y hy hny
  have sub : move b.2 W ⊆ L' := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨b,hb,
      Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ (hw hz)))⟩))
  have my : b.2.val*y*b.2.val⁻¹ ∈ L' :=
    Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨b,hb,
      Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hy))⟩))
  have z := hzero _ (Finset.mem_image_of_mem Prod.fst hb) (move b.2 W) sub _
    (Finset.mem_image_of_mem _ hx) _ my hny
  have iu : Function.Injective (undo b.2) := fun _ _ h => mul_left_cancel (mul_right_cancel h)
  unfold S₁
  rw [Finset.sum_image iu.injOn]
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro a ha
  have im : undo b.2 a ∈ sets := Finset.mem_biUnion.mpr ⟨b,hb,
    Finset.mem_biUnion.mpr ⟨W,Finset.mem_powerset.mpr hw,Finset.mem_image_of_mem _ ha⟩⟩
  have mc : undo b.2 a*y*x ∈ L' :=
    Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mul_mem_mul
      (Finset.mul_mem_mul im hy) (hw hx)))))
  rw [← hleft _ (Finset.mem_image_of_mem Prod.snd hb) _ mc]
  congr 1
  unfold undo
  group
end
section
variable {A : Type} [Group A] {m : ℕ}
lemma reps (Ξ Λ : Subgroup A) (d : A →* Multiplicative (Fin m → ℤ))
    (hi : Set.InjOn d (Ξ : Set A)) (cent : Ξ ≤ Subgroup.center A)
    (hm : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ Ξ, x^n ∈ Λ) :
    ∃ T : Set A, T.Finite ∧ ∀ z ∈ Ξ, ∃ l ∈ Λ, ∃ y ∈ T, z=l*y := by
  classical
  letI : CommGroup Ξ := { (inferInstance : Group Ξ) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (cent y.property) x.val) }
  let f := d.comp Ξ.subtype
  have hf : Function.Injective f := fun x y h => Subtype.ext (hi x.property y.property h)
  letI : Group.FG Ξ := by
    apply GroupFG.iff_add_fg.mpr
    apply Module.Finite.iff_addGroup_fg.mp
    let φ : Additive Ξ →+ Fin m → ℤ := f.toAdditive
    exact Module.Finite.of_injective φ.toIntLinearMap (fun x y h => hf h)
  let H := Λ.subgroupOf Ξ
  let π : Ξ →* (Ξ ⧸ H) := QuotientGroup.mk' H
  obtain ⟨n,hn,h⟩ := hm
  have hfq : Finite (Ξ ⧸ H) := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro u
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H u
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n,hn,?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (h x.val x.property)
  choose g hg using QuotientGroup.mk'_surjective H
  refine ⟨Set.range fun i => (g i).val,Set.finite_range _,?_⟩
  intro z hz
  let a : Ξ := ⟨z,hz⟩
  have e : a / g (π a) ∈ H := QuotientGroup.eq_iff_div_mem.mp (hg (π a)).symm
  refine ⟨z / (g (π a)).val,e,_,⟨π a,rfl⟩,?_⟩
  exact (div_mul_cancel _ _).symm
end
theorem finiteOutside {I X B : Type} [Finite I] (R : Set X)
    (weight : X → I → ℤ) (dir : B → I → ℤ)
    (sep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∃ b, ∀ i, dir b i = weight y i - weight x i)
    (ok : X → Prop)
    (large : ∀ b, ∃ m : ℕ, ∀ x ∈ R, (∀ i j, dir b j < dir b i →
      (m : ℤ) ≤ weight x i - weight x j) → ok x) : {x ∈ R | ¬ok x}.Finite := by
  classical
  let face (b : B) : Set (I × I) := {a | dir b a.2 < dir b a.1}
  choose k hk using large
  let l (s : Set.range face) := k s.property.choose
  obtain ⟨m,hm⟩ := (Set.finite_range l).bddAbove
  by_contra h
  let f := Set.Infinite.natEmbedding _ h
  let dist (n : ℕ) (a : I × I) := (weight (f n).val a.1 - weight (f n).val a.2).toNat
  let code := fun n a => (dist n a, m - dist n a)
  obtain ⟨n,t,hnt,hle⟩ := wellQuasiOrdered_le code
  obtain ⟨b,hb⟩ := sep _ (f n).property.1 _ (f t).property.1
    (fun e => hnt.ne (f.injective (Subtype.ext e)))
  let s : Set.range face := ⟨face b,b,rfl⟩
  let b' := s.property.choose
  have e : face b' = face b := s.property.choose_spec
  have bd : k b' ≤ m := hm (Set.mem_range_self s)
  apply (f t).property.2
  apply hk b' _ (f t).property.1
  intro i j ij
  have hg : (i,j) ∈ face b := e ▸ (show (i,j) ∈ face b' from ij)
  change dir b j < dir b i at hg
  rw [hb,hb] at hg
  have h1 : m - dist n (i,j) ≤ m - dist t (i,j) := (hle (i,j)).2
  have h2 : dist n (j,i) ≤ dist t (j,i) := (hle (j,i)).1
  dsimp only [dist] at h1 h2
  omega
theorem compactSieveAt {I X B A : Type} [Finite I] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (R : Set X)
    (weight : X → I → ℤ) (dir : B → I → ℤ)
    (sep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∃ b, ∀ i, dir b i = weight y i - weight x i)
    (step : X → A → Prop)
    (unique : ∀ x t u, step x t → step x u → t = u)
    (C : Set A) (hC : IsCompact C)
    (Q L Ξ : Subgroup A) (cent : Ξ ≤ Subgroup.center A) (N : B → A → Prop)
    (cover : ∀ x : A, ∃ q ∈ Q, ∃ z : Ξ, ∃ a ∈ R, ∃ t : A,
            step a t ∧ ∃ y ∈ C, x = q*z.val*t*y)
    (large : ∀ b, ∃ m : ℕ, ∀ a ∈ R, (∀ i j, dir b j < dir b i →
      (m : ℤ) ≤ weight a i - weight a j) → ∀ t, step a t →
        ∀ y ∈ C, ∀ u, N b u → ∃ δ ∈ Q, N b δ ∧ ∃ j ∈ L, u*(t*y) = δ*(t*y)*j) :
    let U := fun (b : B × ↥Q) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
    ∃ K : Set A, IsCompact K ∧ ∀ x : A,
      (∃ q∈Q, ∃ z : Ξ, ∃ y∈K, x=q*z.val*y) ∨
      ∃ b : B × ↥Q, ∀ u, U b u → ∃ δ∈Q, U b δ ∧ ∃ j∈L, u*x=δ*x*j := by
  classical
  intro U
  let ok (a : X) := ∃ b, ∀ t, step a t → ∀ y ∈ C, ∀ u, N b u →
    ∃ δ ∈ Q, N b δ ∧ ∃ j ∈ L, u*(t*y) = δ*(t*y)*j
  have fin := finiteOutside R weight dir sep ok (fun b => by
    obtain ⟨m,hm⟩ := large b
    exact ⟨m,fun a har ha => ⟨b,hm a har ha⟩⟩)
  have rep (a : X) : ∃ t, ∀ z, step a z → z = t := by
    by_cases h : ∃ t, step a t
    · exact ⟨h.choose,fun z hz => unique a z _ hz h.choose_spec⟩
    · exact ⟨1,fun z hz => (h ⟨z,hz⟩).elim⟩
  choose T hT using rep
  refine ⟨⋃ a ∈ {x ∈ R | ¬ok x}, (fun y => T a*y) '' C,
    fin.isCompact_biUnion (fun a _ => hC.image (continuous_const.mul continuous_id)),?_⟩
  intro x
  obtain ⟨q,hq,z,a,ha,t,ht,y,hy,rfl⟩ := cover x
  by_cases good : ok a
  · obtain ⟨b,hb⟩ := good
    refine Or.inr ⟨(b,⟨q⁻¹,Q.inv_mem hq⟩),fun u hu => ?_⟩
    change N b (q⁻¹*u*(q⁻¹)⁻¹) at hu
    rw [inv_inv] at hu
    obtain ⟨δ,hδ,hn,j,hj,he⟩ := hb t ht y hy _ hu
    refine ⟨q*δ*q⁻¹,Q.mul_mem (Q.mul_mem hq hδ) (Q.inv_mem hq),?_,j,hj,?_⟩
    · change N b (q⁻¹*(q*δ*q⁻¹)*(q⁻¹)⁻¹)
      rwa [show q⁻¹*(q*δ*q⁻¹)*(q⁻¹)⁻¹ = δ by group]
    · have cz := Subgroup.mem_center_iff.mp (cent z.property)
      rw [cz q, mul_assoc z.val, mul_assoc z.val, ←mul_assoc u z.val,cz u,mul_assoc z.val,
        ←mul_assoc (q*δ*q⁻¹) z.val,cz (q*δ*q⁻¹)]
      calc
        _ = z.val * (q*((q⁻¹*u*q)*(t*y))) := by group
        _ = _ := by rw [he];group
  · refine Or.inl ⟨q,hq,z,t*y,Set.mem_biUnion ⟨ha,good⟩ ⟨y,hy,?_⟩,by group⟩
    rw [hT a t ht]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
lemma shell (C : Set G) (hC : IsCompact C) (L : Subgroup G) (oL : IsOpen (L:Set G)) :
    ∃ s : Finset G, ∀ x ∈ C, ∃ y ∈ s, ∃ j ∈ L, x = y*j := by
  classical
  let O := fun y : G => {x | y⁻¹*x ∈ L}
  have ho : ∀ y, IsOpen (O y) := fun y => oL.preimage (continuous_const.mul continuous_id)
  have inc : C ⊆ ⋃ y, O y := fun x _ =>
    Set.mem_iUnion.mpr ⟨x,by show x⁻¹*x ∈ L;rw [inv_mul_cancel];exact L.one_mem⟩
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover O ho inc
  refine ⟨s,fun x hx => ?_⟩
  obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨y,hy,_,hy',(mul_inv_cancel_left y x).symm⟩

theorem enclose {m : ℕ} {B : Type} (Q Ξ Λ : Subgroup G) (N : B → G → Prop)
    (d : G →* Multiplicative (Fin m → ℤ))
    (hi : Set.InjOn d (Ξ : Set G)) (cent : Ξ ≤ Subgroup.center G)
    (hm : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ Ξ, x^n ∈ Λ)
    (L : Subgroup G) (oL : IsOpen (L : Set G))
    (cover : ∃ C : Set G, IsCompact C ∧ ∀ x : G,
      (∃ q ∈ Q, ∃ a : Ξ, ∃ y ∈ C, x = q*a.val*y) ∨
        ∃ b, ∀ u, N b u → ∃ δ ∈ Q, N b δ ∧ ∃ j ∈ L, u*x = δ*x*j) :
    let Δ := Q ⊔ Λ
    ∃ s : Finset G, ∀ x : G,
      (∃ δ : Δ, ∃ y ∈ s, ∃ j ∈ L, x = δ.val*y*j) ∨
        ∃ b, ∀ u, N b u → ∃ δ : Δ, δ.val ∈ Q ∧ N b δ.val ∧ ∃ j ∈ L, u*x = δ.val*x*j := by
  intro Δ
  obtain ⟨T,hT,hz⟩ := reps Ξ Λ d hi cent hm
  obtain ⟨C,hC,hx⟩ := cover
  obtain ⟨s,hs⟩ := shell (T * C) (hT.isCompact.mul hC) L oL
  have qd : Q ≤ Δ := le_sup_left
  have ld : Λ ≤ Δ := le_sup_right
  refine ⟨s,fun x => ?_⟩
  rcases hx x with ⟨q,hq,a,y,hy,rfl⟩ | ⟨b,hb⟩
  · obtain ⟨l,hl,u,hu,eq⟩ := hz _ a.property
    obtain ⟨w,hw,j,hj,he⟩ := hs (u*y) ⟨u,hu,y,hy,rfl⟩
    refine Or.inl ⟨⟨q*l,Δ.mul_mem (qd hq) (ld hl)⟩,w,hw,j,hj,?_⟩
    change q*a.val*y = q*l*w*j
    rw [eq,← mul_assoc q l u,mul_assoc (q*l),he,mul_assoc (q*l)]
  · refine Or.inr ⟨b,fun u hu => ?_⟩
    obtain ⟨δ,hδ,h⟩ := hb u hu
    exact ⟨⟨δ,qd hδ⟩,hδ,h⟩
end
lemma uniformizer {F E : Type} [Field F] [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    [ContinuousInv₀ E] (f : F →+* E) (O : ValuationSubring E) (ho : IsClosed (O : Set E))
    (s : F) (hs : s ≠ 0) (hn : (f s)⁻¹ ∉ O)
    (hu : ∀ x : F, x ≠ 0 → (f x)⁻¹ ∉ O → f (x*s⁻¹) ∈ O) :
    let base := closure (Set.range f)
    f s ∈ base ∧ f s ≠ 0 ∧ ∀ x ∈ base,
      (x ∈ O ∧ (x=0 ∨ x⁻¹ ∉ O) ↔ ∃ y ∈ base, y ∈ O ∧ x=f s*y) := by
  intro base
  have ns : f s ≠ 0 := (map_ne_zero_iff f f.injective).mpr hs
  have inn : f s ∈ O := (O.mem_or_inv_mem _).resolve_right hn
  refine ⟨subset_closure (Set.mem_range_self _),ns,fun x hx => ⟨?_,?_⟩⟩
  · rintro ⟨_,hx'⟩
    have multi : Set.MapsTo (fun a => a * (f s)⁻¹) (Set.range f) (Set.range f) := by
      rintro _ ⟨z,rfl⟩
      exact ⟨z*s⁻¹,by rw [map_mul,map_inv₀]⟩
    refine ⟨_,multi.closure (continuous_id.mul continuous_const) hx,?_,?_⟩
    · change x * (f s)⁻¹ ∈ O
      by_cases h0 : x = 0
      · rw [h0,zero_mul];exact O.zero_mem
      have ha : ∀ᶠ y in 𝓝 x, y⁻¹ ∉ O :=
        (continuousAt_inv₀ h0) (ho.isOpen_compl.mem_nhds (hx'.resolve_left h0))
      by_contra he
      have hb : ∀ᶠ y in 𝓝 x, y * (f s)⁻¹ ∉ O :=
        (continuous_id.mul (continuous_const (y := (f s)⁻¹))).continuousAt (ho.isOpen_compl.mem_nhds he)
      obtain ⟨_,⟨a,rfl⟩,ha',hb'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (ha.and hb)).exists
      have a0 : a ≠ 0 := by
        intro e
        apply ha'
        rw [e,map_zero,inv_zero];exact O.zero_mem
      exact hb' (by simpa only [map_mul,map_inv₀] using hu a a0 ha')
    · change x = f s * (x * (f s)⁻¹)
      field_simp
  · rintro ⟨y,_,hy,rfl⟩
    refine ⟨mul_mem inn hy,or_iff_not_imp_left.mpr fun h h' => hn ?_⟩
    have ny := right_ne_zero_of_mul h
    rw [show (f s)⁻¹ = (f s*y)⁻¹*y by field_simp]
    exact mul_mem h' hy

lemma diag_trivial {E Γ I : Type} [Field E] [LinearOrderedCommGroupWithZero Γ] [DecidableEq I]
    (v : Valuation E Γ) (t : E) (nt : t ≠ 0) (nh : v t ≠ 1) (u : I → ℤ)
    (cover : ∀ i, ∃ s : Finset I, i ∈ s ∧ (∀ j ∈ s, u j = u i) ∧
      v ((Matrix.diagonal fun j => t ^ u j).submatrix
        (Subtype.val : ↥s → I) Subtype.val).det = 1) :
    Matrix.diagonal (fun j => t ^ u j) = 1 := by
  suffices hs : ∀ i, u i = 0 by simp [hs]
  intro i
  obtain ⟨s,hi,hc,hv⟩ := cover i
  rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal] at hv
  have eq : (fun j => t ^ u j) ∘ (Subtype.val : ↥s → I) = fun _ => t ^ u i :=
    funext fun j => congrArg (fun a : ℤ => t ^ a) (hc _ j.property)
  rw [eq,Finset.prod_const,Finset.card_univ,Fintype.card_coe,map_pow,map_zpow₀,
    ← zpow_natCast,← zpow_mul] at hv
  have hpos : 0 < v t := (v.pos_iff.mpr nt)
  have heq : u i * (s.card : ℤ) = 0 :=
    zpow_right_injective₀ hpos nh (hv.trans (zpow_zero (v t)).symm)
  exact (mul_eq_zero.mp heq).resolve_right (by exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩).ne')

section
variable {A Z : Type} [Group A] [AddCommGroup Z]
theorem makePeriodGroup (c : Z → Prop) (T : Z → A → Prop)
    (c0 : c 0) (csub : ∀ a b, c a → c b → c (a-b)) (h0 : T 0 1)
    (tex : ∀ a, c a → ∃ x, T a x)
    (hm : ∀ a b x y z, T (a-b) x → T b y → T a z → x*y=z)
    (hz : ∀ a x, c a → T a x → x ∈ Subgroup.center A) :
    ∃ Ξ : Subgroup A, (∀ x, x ∈ Ξ ↔ ∃ a, c a ∧ T a x) ∧ Ξ ≤ Subgroup.center A := by
  let ok := fun x => ∃ a, c a ∧ T a x
  have one : ok 1 := ⟨0,c0,h0⟩
  have sub : ∀ x y, ok x → ok y → ok (x*y⁻¹) := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    have c' := csub a b ha hb
    obtain ⟨z,hz'⟩ := tex _ c'
    refine ⟨a-b,c',?_⟩
    rwa [← hm a b z y x hz' hy hx,mul_inv_cancel_right]
  have inv : ∀ y, ok y → ok y⁻¹ := fun y hy => by simpa using sub 1 y one hy
  let Ξ : Subgroup A :=
    { carrier := {x | ok x}
      one_mem' := one
      inv_mem' := fun {x} hx => inv x hx
      mul_mem' := fun {x y} hx hy => by simpa using sub x y⁻¹ hx (inv y hy) }
  refine ⟨Ξ,fun _ => Iff.rfl,?_⟩
  rintro x ⟨a,ha,hx⟩
  exact hz a x ha hx

lemma kernelTest {Y : Type} [Group Y] (Ξ Q : Subgroup A) (d : A →* Y)
    (hq : Q ≤ d.ker) (h : ∀ x ∈ Ξ, d x = 1 → x = 1) :
    Disjoint Q Ξ ∧ Set.InjOn d (Ξ : Set A) := by
  constructor
  · exact Subgroup.disjoint_def.mpr fun {x} q z => h x z (hq q)
  · intro x hx y hy e
    apply div_eq_one.mp
    exact h (x/y) (Ξ.div_mem hx hy) (by rw [map_div,e,div_self'])
end

end
end Periods100
namespace Periods100
lemma ann {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (a : Fin r → ℤ) (ha : ∀ d ∈ D, ∑ j,d.1 j * a j = 0)
    (y z : Fin r → ℤ) (h : y-z ∈ ICCDL.qSat D) :
    ∑ j, y j * a j = ∑ j, z j * a j := by
  let f : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun t => ∑ j, t j * a j
      map_zero' := by simp
      map_add' := by intro x y;simp [add_mul,Finset.sum_add_distrib] }
  have H : f (y-z) = 0 := h f ha
  rw [map_sub] at H
  exact sub_eq_zero.mp H
end Periods100
open ResearchSupport.Defs.Ramanujan Filter Topology
open LocalGeo100 LocalGeo100.RadA Central100 PeriodVolume100
open Periods100
open Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldPrincipalDegree
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4AdelicCuspReductionPeriods : (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let N := fun (b : B₁) (x : A) => rad b.val x
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    ∀ v₀ : P,
    let base := closure (Set.range fun x : F => inc v₀ (algebraMap F B x))
    let unif := fun t : E v₀ => t∈base ∧ t ≠ 0 ∧ ∀ x∈base,
      ((x∈O v₀ ∧ (x=0 ∨ x⁻¹∉O v₀)) ↔ ∃ y∈base, y∈O v₀ ∧ x=t*y)
    let cen := fun a : X => fix a ∧ ∀ d∈D, pair d.1 a = 0
    let period := fun (t : E v₀) (a : X) (x : A) =>
      (∀ v, v ≠ v₀ → x v = 1) ∧
      (x v₀).val.val = Matrix.diagonal (fun i => t ^ deg a i)
    ∃ (t : E v₀) (Q Ξ : Subgroup A),
      let B₂ := B₁ × ↥Q
      let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
      unif t ∧ (∀ x, x∈Q ↔ rat x) ∧
      (∀ a, cen a → ∃! x : A, period t a x) ∧
      (∀ x, x∈Ξ ↔ ∃ a, cen a ∧ period t a x) ∧
      Ξ ≤ Subgroup.center A ∧ Disjoint Q Ξ ∧
      (∀ Λ : Subgroup A, Λ ≤ Ξ → (∃ m : ℕ, 0 < m ∧ ∀ x∈Ξ, x^m∈Λ) →
        let Δ := Q ⊔ Λ
        DiscreteTopology ↥Δ ∧
        (∀ δ : Δ, ∃ γ∈Q, ∃ z∈Λ, δ.val=γ*z) ∧
        (∀ χ : Δ →* ℂˣ, (∀ δ : Δ, δ.val∈Q → χ δ=1) →
          ∃ ν : A →* ℂˣ, Continuous ν ∧ ∀ δ : Δ, ‖(χ δ : ℂ)‖ = ‖(ν δ.val : ℂ)‖) ∧
        (∃ (Y : Type) (ty : TopologicalSpace Y) (meas : MeasurableSpace Y),
          letI := ty
          letI := meas
          ∃ (_ : T2Space Y) (_ : BorelSpace Y) (π : A → Y)
            (act : A → Y → Y) (μ : MeasureTheory.Measure Y),
            MeasureTheory.IsFiniteMeasureOnCompacts μ ∧ MeasureTheory.Measure.IsOpenPosMeasure μ ∧
            Topology.IsQuotientMap π ∧ (∀ x y, π x = π y ↔ x*y⁻¹∈Δ) ∧
            (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) ∧
            ∀ a x, act a (π x) = π (x*a)) ∧
        ∀ L : Subgroup A, IsOpen (L : Set A) →
          ∃ shell : Finset A, ∀ x : A,
            (∃ δ : Δ, ∃ y∈shell, ∃ j∈L, x=δ.val*y*j) ∨
            ∃ b : B₂, ∀ u, U b u →
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j) ∧
      (∀ b : B₁, ∀ x : A, U (b,1) x ↔ N b x) ∧
      ∀ S₀ : B₁ → Finset A → Finset A,
        (∀ b W, (S₀ b W).Nonempty ∧ ∀ a∈S₀ b W, N b a) →
        ∃ S₁ : B₂ → Finset A → Finset A,
          (∀ b W, (S₁ b W).Nonempty ∧ ∀ a∈S₁ b W, U b a) ∧
          (∀ b W, S₁ (b,1) W = S₀ b W) ∧
          ∀ (L : Finset A) (P₀ : Finset B₂),
            ∃ (L' : Finset A) (P' : Finset B₁) (E' : Finset Q),
              L ⊆ L' ∧ ∀ (k : Type) [Field k] (f : A → k),
                (∀ γ∈E', ∀ x∈L', f (γ.val*x) = f x) →
                (∀ b∈P', ∀ W : Finset A, W ⊆ L' → ∀ x∈W, ∀ y∈L', N b y →
                  (∑ a∈S₀ b W, f (a*y*x)) = 0) →
                ∀ b∈P₀, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, U b y →
                  (∑ a∈S₁ b W, f (a*y*x)) = 0) := by
  classical
  intro p n r _ F _ _ _ I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc
    eqs deg fix hn hg hm ho hp hv H K A rat rad hl hk
  intro B₁ N reg hcut v₀ base unif cen period
  have h1 := fun v => (hcut v).1
  have h2 := fun v => (hcut v).2
  letI : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨h1⟩
  letI : IsTopologicalGroup A := inferInstance
  have nice : SecondCountableTopology A ∧ LocallyCompactSpace A ∧
      IsOpen {a : A | ∀ v, a v ∈ K v} ∧ ∃ Q : Subgroup A, (∀ x, x ∈ Q ↔ rat x) ∧ DiscreteTopology Q := by
    change Place F → ValuationSubring (TMA.B F) at V
    change ∀ v : Place F, Subgroup (TMA.U (Fin n) (TMA.E (V v))) at H
    have ek : K = Kloc V H := by
      funext v
      ext x
      rw [hk]
      exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
        fun h i j => ⟨h.1 i j,h.2 i j⟩⟩
    subst K
    have h1 := fun v => (hcut v).1
    have h2 := fun v => (hcut v).2
    letI : Fact (∀ v, IsOpen (Kloc V H v : Set (H v))) := ⟨h1⟩
    letI : IsTopologicalGroup (TMA.A V H) := inferInstance
    letI : Countable (Place F) := V4LRU.LocalAlgebra.countable_places p F
    letI : Countable F := V4LRU.LocalAlgebra.countable_functionField p F
    letI : Countable B := Set.countable_univ_iff.mp ((Algebraic.countable F B).mono
      fun a _ => Algebra.IsAlgebraic.isAlgebraic a)
    letI : ∀ v, SecondCountableTopology (TMA.E (V v)) := fun v => completeSC (V v)
    letI : ∀ v, SecondCountableTopology (H v) := fun v => unitSC (H v)
    letI : SecondCountableTopology (TMA.A V H) :=
      (V4LRU.LocalAlgebra.top_props_A (H := fun v => ↥(H v)) (Kloc V H) hcut).2.2
    letI : LocallyCompactSpace (TMA.A V H) :=
      (boxCp V H h2).locallyCompactSpace_of_mem_nhds_of_group
        ((boxOp V H h1).mem_nhds (boxSG V H).one_mem)
    let Q := ratSG V H σ
    have hQ (x : A) : x ∈ Q ↔ rat x := ratIff V H σ x
    have dq : DiscreteTopology Q := by
      have id₀ (v : Place F) : TMA.intPair (O v) (1 : (M (E v))ˣ) := by
        constructor <;> intro i j <;> change (1 : M (E v)) i j ∈ O v <;>
          rw [Matrix.one_apply] <;> split <;> simp
      obtain ⟨W,hw,hm',hx⟩ := TMA.disc (fun _ => 1) σ (ZMod p) V hv
        (fun _ => 1) (Filter.Eventually.of_forall id₀) H h1
      refine discr Q ⟨W,hw,hm',?_⟩
      rintro x h ⟨y,hy,ey⟩
      apply hx _ h
      exact ⟨y,hy,fun v => by rw [ey]; simp [TMA.iso]⟩
    exact ⟨inferInstanceAs (SecondCountableTopology (TMA.A V H)),
      inferInstanceAs (LocallyCompactSpace (TMA.A V H)),boxOp V H h1,Q,hQ,dq⟩
  obtain ⟨scA,lcA,bo,Q,hQ,dq⟩ := nice
  letI : SecondCountableTopology A := scA
  letI : LocallyCompactSpace A := lcA
  letI : DiscreteTopology Q := dq
  obtain ⟨haar,_⟩ :=
    Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction p n r F S w D G V σ hn hg hm ho hp hv H K
      hl hk reg hcut Q hQ dq
  obtain ⟨s,hs,hsu,raw⟩ := ULevel.siegelRaw100 p hg hm ho hp reg hv hl hk h2 Q hQ v₀
  let t := TMA.emb (V v₀) s.val
  have hnon : t⁻¹ ∉ O v₀ := by
    unfold t
    rw [← map_inv₀,TMA.memV v₀ _ (hv v₀)]
    simpa only [Units.val_inv_eq_inv_val] using hs
  have ht : unif t := by
    apply uniformizer (TMA.emb (V v₀)) (O v₀) (Valued.isClosed_valuationSubring _) s.val s.ne_zero hnon
    intro x hx he
    rw [← map_inv₀,TMA.memV v₀ _ (hv v₀)] at he
    exact (TMA.memV v₀ _ (hv v₀) _).mpr (hsu x hx he)
  have shift (a : X) (z : A) : USieg.step w v₀ s a z ↔ period t (-a) z := by
    have ep : ∀ i, deg (-a) i = -deg a i := fun i => USieg.grade_neg' w a i
    change (_ ∧ _ = _) ↔ (_ ∧ _ = _)
    refine and_congr_right (fun _ => ?_)
    have fe : (fun i => TMA.emb (V v₀) (s ^ (-(deg a i))).val) =
        fun i => t ^ deg (-a) i := by
      funext i
      rw [ep,Units.val_zpow_eq_zpow_val,map_zpow₀]
    exact iff_of_eq (congrArg (fun u => (z v₀).val.val = Matrix.diagonal u) fe)
  have sub (a b d : X) : pair d (a-b) = pair d a - pair d b := by
    have e (i : J) : (a-b) i = a i - b i := rfl
    simp only [pair,e,mul_sub,Finset.sum_sub_distrib]
  have cz : cen 0 := by simp [cen,fix,deg,pair,show (0 : X) = fun _ => 0 from rfl]
  have cs (a b : X) (ha : cen a) (hb : cen b) : cen (a-b) := by
    constructor
    · intro g i
      exact (sub a b _).trans ((congrArg₂ (· - ·) (ha.1 g i) (hb.1 g i)).trans (sub a b _).symm)
    · intro d hd
      rw [sub,ha.2 d hd,hb.2 d hd,sub_self]
  have cn (a : X) (ha : cen a) : cen (-a) := by simpa using cs _ _ cz ha
  have one : USieg.step w v₀ s (0 : X) (1 : A) := by
    refine ⟨fun v _ => rfl,?_⟩
    change (1 : M (E v₀)) = Matrix.diagonal (fun i => TMA.emb (V v₀) (s ^ (-(deg 0 i))).val)
    have e : ∀ i, deg 0 i = 0 := by simp [deg,pair,show (0 : X) = fun _ => 0 from rfl]
    simp [e]
  have ex (a : X) (h : cen a) := USieg.step_exists hg hm hl K v₀ s a h.1
  obtain ⟨Ξ,hXi,cent⟩ := makePeriodGroup cen (A:=A) (USieg.step w v₀ s)
    cz cs one ex (fun _ _ _ _ _ h1 h2 h3 => USieg.step_prod h1 h2 h3)
    (fun _ _ ha hz => USieg.step_center hg hm hl ha.2 hz)
  have unique (a : X) (z u : A) (hz : period t a z) (hu : period t a u) : z=u := by
    apply RestrictedProduct.ext
    intro v
    by_cases h : v=v₀
    · subst v;exact Subtype.ext (Units.ext (hz.2.trans hu.2.symm))
    exact (hz.1 v h).trans (hu.1 v h).symm
  have negAt (a : X) (z : A) : USieg.step w v₀ s (-a) z ↔ period t a z := by simpa using shift (-a) z
  let tw := fun (g:Γ) (x:M B) => Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))
  have i1 : (1 : G).val.val = 1 := rfl
  have i2 : (1 : G).val.inv = 1 := rfl
  have he : ∀ y : M B, desc y ↔ ((∀ i j,IsSeparable F (y i j)) ∧ ∀ g : Γ,
      (1:G).val.val * tw g y * (1:G).val.inv = y) := by
    intro y
    simp only [i1,i2,one_mul,mul_one]
    refine and_congr_right (fun _ => ⟨fun h g => ?_,fun h g i j => ?_⟩)
    · ext i j
      simpa [tw] using (h g (σ g⁻¹ i) (σ g⁻¹ j)).symm
    · simpa [tw] using (congrArg (fun z => z (σ g i) (σ g j)) (h g)).symm
  have a1 : ∀ v, eqs (1 : (M (E v))ˣ) :=
    fun v => ((hl v 1).mp (H v).one_mem).1
  have a3 : ∀ v g,g ∈ H v ↔ eqs g ∧ (1 : (M (E v))ˣ).inv*g.val*(1 : (M (E v))ˣ).val ∈
      closure {x : M (E v) | ∃ y : M B,
        ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : Γ,
          (1:G).val.val * tw g y * (1:G).val.inv = y) ∧ ∀ i j,x i j = inc v (y i j)} := by
    intro v g
    rw [hl]
    simp only [loc,←he,show (1 : (M (E v))ˣ).inv = 1 from rfl,Units.val_one,one_mul,mul_one]
  have heq (x : A) : x ∈ Q ↔ ∃ y : M B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : Γ,
        (1:G).val.val * tw g y * (1:G).val.inv = y) ∧
      ∀ v, (x v).val.val = (1 : (M (E v))ˣ).val *
        (Matrix.of fun a b => inc v (y a b)) * (1 : (M (E v))ˣ).inv := by
    refine (hQ x).trans ?_
    apply exists_congr
    intro y
    rw [he]
    simp only [show ∀ v, (1 : (M (E v))ˣ).inv = 1 from fun _ => rfl,Units.val_one,
      one_mul,mul_one]
    refine and_congr_right (fun _ => ⟨fun h v => Matrix.ext (h v),fun h v i j => ?_⟩)
    rw [h v];rfl
  have hloc : ∀ v g,g ∈ H v ↔ eqs g ∧ (1 : (M (E v))ˣ).inv*g.val*(1 : (M (E v))ˣ).val ∈
      closure {x : M (E v) | ∃ y : M B,
        (∀ i j, IsSeparable F (y i j)) ∧ (∀ g : Γ,
          (1:G).val.val * tw g y * (1:G).val.inv = y) ∧ ∀ i j,x i j = inc v (y i j)} := by
    intro v g
    rw [a3]
    simp only [and_assoc]
  obtain ⟨m,orb,χ,γ,d,om,full,_,_,bounds,_,det,expn,_,formula,zeroK,zeroQ⟩ :=
    ICCDL.orbit_degFull p n r F S w D G (fun _ => 1) σ V hg hm hp hv
      (fun v => (1 : (M (E v))ˣ)) H K a1 hloc hk
  have hker : Q ≤ d.ker := by
    intro x hx
    obtain ⟨y,⟨a,b⟩,z⟩ := (heq x).mp hx
    exact zeroQ x ⟨y,a,b,z⟩
  have hd : Continuous d := by
    apply IsLocallyConstant.continuous
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
    refine ⟨(fun y : A => y/x) ⁻¹' {a : A | ∀ v, a v ∈ K v},
      bo.preimage (continuous_id.mul (continuous_const (y:=x⁻¹))),?_,?_⟩
    · change ∀ v, (x/x) v ∈ K v
      rw [div_self']; exact fun v => (K v).one_mem
    · intro y hy
      have h := zeroK (y/x) hy
      rw [map_div] at h
      exact div_eq_one.mp h
  have hdet (x : A) (hxx : ∀ v, v ≠ v₀ → x v = 1) (he : d x = 1) (α : Fin m) :
      Valued.v (χ α v₀ (x v₀)).val = 1 := by
    letI : Algebra (ZMod p) F :=
      ((algebraMap (RatFunc (ZMod p)) F).comp
        (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
    letI : Algebra (RatFunc (ICCDL.constSubfield p F)) F := (ICCDL.constRatFuncHom p F).toAlgebra
    let hkF := ICCDL.isGlobalFunctionField_constSubfield p F
    let val (v : P) := ICCDL.valOrdAt (γ v) (χ α v (x v)).val
    let term (v : P) := ((ICCDL.placeEquiv hkF v).degree : ℤ) * val v
    have total : (∑ᶠ v, term v) = 0 :=
      (formula x α).symm.trans (by rw [he];rfl)
    have away (v : P) (h : v ≠ v₀) : term v = 0 := by
      apply mul_eq_zero.mpr
      right
      unfold val
      apply ICCDL.valOrdAt_eq_zero_of_one (bounds v).1 (bounds v).2
      rw [hxx v h,map_one,Units.val_one,map_one]
    rw [finsum_eq_single term v₀ away] at total
    have pos : 0 < (ICCDL.placeEquiv hkF v₀).degree :=
      Liuxiv.degree_pos _ hkF
    have val0 : val v₀ = 0 := (mul_eq_zero.mp total).resolve_left (by exact_mod_cast pos.ne')
    obtain ⟨l,hl⟩ := expn α v₀ (x v₀)
    have el : l = 0 := (ICCDL.valOrdAt_spec (bounds v₀).1 (bounds v₀).2 hl).symm.trans val0
    rwa [el,zpow_zero] at hl
  have kill : ∀ x ∈ Ξ, d x = 1 → x = 1 := by
    intro x hx heq'
    obtain ⟨a,ha,hx'⟩ := (hXi x).mp hx
    obtain ⟨away,at₀⟩ := (shift a x).mp hx'
    change (x v₀).val.val = Matrix.diagonal (fun i => t ^ deg (-a) i) at at₀
    apply RestrictedProduct.ext
    intro v
    by_cases e : v = v₀
    · subst v
      apply Subtype.ext
      apply Units.ext
      refine at₀.trans (diag_trivial (Valued.v (R:=E v₀)) t ht.2.1 ?_ (deg (-a)) ?_)
      · intro e
        apply hnon
        change Valued.v t⁻¹ ≤ 1
        rw [map_inv₀,e,inv_one]
      intro i
      let os := Finset.univ.filter fun j => ∃ g : Γ, w (σ g i)-w j ∈ ICCDL.qSat D
      obtain ⟨α,hα⟩ := full os (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      refine ⟨orb α,?_,?_,?_⟩
      · rw [hα]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,by simp⟩
      · intro j hj
        rw [hα] at hj
        obtain ⟨g,hg'⟩ := (Finset.mem_filter.mp hj).2
        exact (ann D _ (cn _ ha).2 _ _ hg').symm.trans ((cn _ ha).1 g i)
      · have hv' := hdet x away heq' α
        rw [det,at₀] at hv'
        exact hv'
    exact away v e
  obtain ⟨disj,hi⟩ := kernelTest Ξ Q d hker kill
  obtain ⟨R,hR,hinj,C,hC,cover⟩ :=
    USieg.shrinkAt100 hg hm hl K Q v₀ s Ξ (fun a z h h' hz => (hXi z).mpr ⟨a,⟨h,h'⟩,hz⟩) raw
  refine ⟨t,Q,Ξ,ht,hQ,?_,?_,cent,disj,?_,?_,sampled Q N⟩
  · intro a ha
    obtain ⟨x,hx⟩ := ex _ (cn a ha)
    have hper := (negAt a x).mp hx
    exact ⟨x,hper,fun y hy => unique a y x hy hper⟩
  · intro x
    refine (hXi x).trans ?_
    constructor
    · rintro ⟨a,ca,ha⟩
      exact ⟨-a,cn a ca,(shift a x).mp ha⟩
    · rintro ⟨a,ca,ha⟩
      exact ⟨-a,cn a ca,(negAt a x).mpr ha⟩
  · intro Λ hΛ hpw Δ
    have cc : Λ ≤ Subgroup.center A := hΛ.trans cent
    have ii : Set.InjOn d (Λ : Set A) := hi.mono hΛ
    letI : DiscreteTopology ↥Δ := addon d Q Λ cc hd hker ii
    refine ⟨inferInstance,?_,PeriodVolume100.extend d Q Λ cc hd hker ii,PeriodVolume100.volume Δ haar,?_⟩
    · intro δ
      letI : Λ.Normal := Subgroup.normal_of_le_center cc
      obtain ⟨x,hx,y,hy,e⟩ := Subgroup.mem_sup_of_normal_right.mp δ.property
      exact ⟨x,hx,y,hy,e.symm⟩
    intro L hL
    have contract := LocalGeo100.contractRadical100 p n r F S w D G V σ hn hg hm ho hp hv H K
      hl hk reg hcut Q hQ dq v₀ s hs L hL C hC
    apply enclose Q Ξ Λ (fun b : B₁ × ↥Q => fun x => N b.1 (b.2.val*x*b.2.val⁻¹)) d hi cent hpw L hL
    refine @compactSieveAt I X B₁ A inferInstance inferInstance inferInstance inferInstance R deg (fun b : B₁ => deg b.val) ?_ (USieg.step w v₀ s) ?_ C hC Q L Ξ cent N cover ?_
    · intro x hx y hy ne
      have fx : fix (y-x) := by
        intro g i
        exact (sub y x _).trans ((congrArg₂ (· - ·) (hR y hy g i) (hR x hx g i)).trans (sub y x _).symm)
      have nd : ∃ d ∈ D, pair d.1 (y-x) ≠ 0 := by
        by_contra! bad
        apply ne
        apply hinj hx hy
        funext d
        exact (sub_eq_zero.mp ((sub y x d.val.1).symm.trans (bad _ d.property))).symm
      exact ⟨⟨y-x,fx,nd⟩,fun i => sub y x (w i)⟩
    · exact fun a z u hz hu => unique (-a) z u ((shift _ _).mp hz) ((shift _ _).mp hu)
    · intro b
      obtain ⟨m,hm'⟩ := contract b
      exact ⟨m,fun a har => hm' a (hR a har)⟩
  · intro b x
    change N b ((1 : A)*x*(1 : A)⁻¹) ↔ N b x
    rw [inv_one,one_mul,mul_one]
