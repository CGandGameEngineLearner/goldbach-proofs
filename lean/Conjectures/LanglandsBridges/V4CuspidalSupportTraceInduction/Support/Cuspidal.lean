import Mathlib
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Satake
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.Specialization
import Conjectures.LanglandsBridges.BridgeV2SingleLevelCuspidalConstituent
import Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume
import Mathlib.MeasureTheory.Group.ModularCharacter

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
/-!
Cuspidal forms at a fixed level. Extraction of simultaneous eigenvectors.
-/

section
namespace DCentral

/-- A character of a subgroup of a discrete abelian group extends,
using divisibility of the group of nonzero complex numbers. -/
theorem extendCharacter {Λ : Type} [CommGroup Λ] (H : Subgroup Λ) (χ : H →* ℂˣ) :
    ∃ ψ : Λ →* ℂˣ, ∀ x : H, ψ x.val = χ x := by
  let _ : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn z
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul.val) (Nat.pos_of_ne_zero hn)
    have h0 : w ≠ 0 := by
      intro e
      exact z.toMul.ne_zero (hw.symm.trans (by rw [e, zero_pow hn]))
    refine ⟨Additive.ofMul (Units.mk0 w h0), ?_⟩
    change (Units.mk0 w h0)^n = z.toMul
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hw)
  let _ : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let _ : Module.Injective ℤ (Additive ℂˣ) := (Module.Baer.of_divisible _).injective
  obtain ⟨ψ,hψ⟩ := Module.Injective.out H.subtype.toAdditive.toIntLinearMap
    H.subtype_injective χ.toAdditive.toIntLinearMap
  exact ⟨MonoidHom.toAdditive.symm ψ.toAddMonoidHom, fun x => hψ (Additive.ofMul x)⟩

theorem liftCharacter {A Λ D : Type} [Group A] [CommGroup Λ] [Group D]
    [TopologicalSpace A] [TopologicalSpace Λ] [DiscreteTopology Λ]
    (ι : D →* A) (d : A →* Λ) (hd : Continuous d)
    (χ : D →* ℂˣ) (hχ : ∀ x, d (ι x) = 1 → χ x = 1) :
    ∃ ψ : A →* ℂˣ, Continuous ψ ∧ ∀ x, ψ (ι x) = χ x := by
  let f := d.comp ι
  obtain ⟨s,hs⟩ := f.rangeRestrict_surjective.hasRightInverse
  have hk : f.rangeRestrict.ker ≤ χ.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact fun x hx => hχ x hx
  let χ' := f.rangeRestrict.liftOfRightInverse s hs ⟨χ,hk⟩
  obtain ⟨ψ,hψ⟩ := extendCharacter f.range χ'
  refine ⟨ψ.comp d, (continuous_of_discreteTopology (f := ψ)).comp hd, fun x => ?_⟩
  exact (hψ (f.rangeRestrict x)).trans
    (f.rangeRestrict.liftOfRightInverse_comp_apply s hs ⟨χ,hk⟩ x)

theorem discreteSubgroup {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (Q : Subgroup A) (S : Set A) (hS : IsOpen S) (h1 : 1 ∈ S)
    (hQ : ∀ q ∈ Q, q ∈ S → q = 1) : DiscreteTopology Q := by
  apply discreteTopology_of_isOpen_singleton_one
  have he : ({1} : Set Q) = Subtype.val ⁻¹' S := by
    ext q
    constructor
    · rintro (rfl : q = 1)
      exact h1
    exact fun hs => Subtype.ext (hQ q.val q.property hs)
  rw [he]
  exact hS.preimage continuous_subtype_val

theorem degreeKernel {A Λ : Type} [Group A] [CommGroup Λ] (Q Ξ : Subgroup A)
    (d : A →* Λ) (hΞ : Ξ ≤ Subgroup.center A) (hQ : Q ≤ d.ker)
    (hinj : Set.InjOn d (Ξ : Set A)) :
    ∀ x ∈ Q ⊔ Ξ, d x = 1 → x ∈ Q := by
  let _ := Subgroup.normal_of_le_center hΞ
  intro x hx
  obtain ⟨q,hq,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  rw [map_mul, MonoidHom.mem_ker.mp (hQ hq), one_mul]
  intro he
  rw [hinj hz Ξ.one_mem (he.trans (map_one d).symm), mul_one]
  exact hq

theorem discreteSup {A Λ : Type} [Group A] [CommGroup Λ] [TopologicalSpace A]
    [IsTopologicalGroup A] [TopologicalSpace Λ] [DiscreteTopology Λ] (Q Ξ : Subgroup A)
    [DiscreteTopology Q] (d : A →* Λ) (hd : Continuous d)
    (hker : ∀ x ∈ Q ⊔ Ξ, d x = 1 → x ∈ Q) : DiscreteTopology ↥(Q ⊔ Ξ) := by
  obtain ⟨S,hS,h⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp
    (isOpen_discrete ({1} : Set Q))
  have h1 : (1 : Q) ∈ Subtype.val ⁻¹' S := by erw [h]; exact Set.mem_singleton _
  refine discreteSubgroup _ (S ∩ d ⁻¹' {1})
    (hS.inter ((isOpen_discrete _).preimage hd)) ⟨h1,map_one d⟩ ?_
  intro x hx hx'
  let q : Q := ⟨x, hker x hx hx'.2⟩
  have hq : q ∈ Subtype.val ⁻¹' S := hx'.1
  erw [h] at hq
  exact congrArg Subtype.val (show q = 1 from hq)

open MeasureTheory TopologicalSpace Set
open scoped Pointwise

theorem compactLift {A B : Type} [TopologicalSpace A] [WeaklyLocallyCompactSpace A]
    [TopologicalSpace B] (f : A → B) (ho : IsOpenMap f) (hs : Function.Surjective f)
    (K : Set B) (hK : IsCompact K) :
    ∃ C : Set A, IsCompact C ∧ K ⊆ f '' C := by
  choose C hC hC' using fun x : A => exists_compact_mem_nhds x
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun x => f '' interior (C x))
    (fun _ => ho _ isOpen_interior) (by
      intro y _
      obtain ⟨x,rfl⟩ := hs y
      exact mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hC' x),rfl⟩)
  refine ⟨⋃ x ∈ (S : Set A), C x,S.finite_toSet.isCompact_biUnion (fun i _ => hC i),?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_iUnion₂.mp (hS hy)
  exact ⟨z,mem_iUnion₂.mpr ⟨x,hx,interior_subset hz⟩,rfl⟩
theorem rightRepresentatives {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (S : Set A) (hc : IsCompact S) (L : Subgroup A) (ho : IsOpen (L : Set A)) :
    ∃ R : Finset A, ∀ x ∈ S, ∃ y ∈ R, ∃ a ∈ L, x = y*a := by
  classical
  let U := fun y : A => {x : A | y⁻¹*x ∈ L}
  have hu : ∀ y, IsOpen (U y) := fun y => ho.preimage (continuous_const_mul _)
  have hs : S ⊆ ⋃ y, U y := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change x⁻¹*x ∈ L
    rw [inv_mul_cancel]
    exact L.one_mem
  obtain ⟨R,hR⟩ := hc.elim_finite_subcover U hu hs
  refine ⟨R,fun x hx => ?_⟩
  obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (hR hx)
  exact ⟨y,hy,y⁻¹*x,h,(mul_inv_cancel_left _ _).symm⟩

end DCentral
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData Filter TopologicalSpace
open scoped Classical

variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

namespace Cusp
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem setup (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F]
    (A : Data F n r)
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (j : ∀ v, GM n (TMA.E (V v)))
    (hj : ∀ᶠ v in cofinite, ∀ i l, (j v).val i l ∈ TMA.O (V v) ∧ (j v).inv i l ∈ TMA.O (V v))
    (H : ∀ v, Subgroup (GM n (TMA.E (V v)))) (K : ∀ v, Subgroup (H v))
    (hk : ∀ v, ∀ g : H v, g ∈ K v ↔
      ∀ i l, g.val.val i l ∈ TMA.O (V v) ∧ g.val.inv i l ∈ TMA.O (V v))
    (hK : ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v)))
    (Q : Subgroup (USieg.Ad K))
    (hQ : ∀ x ∈ Q, ∃ y, A.ds y ∧ ∀ v, (x v).val.val =
      (j v).val * (TMA.coeV (V v)).mapMatrix y * (j v).inv) :
    SecondCountableTopology (USieg.Ad K) ∧ LocallyCompactSpace (USieg.Ad K) ∧
      DiscreteTopology Q ∧ ∃ B : Subgroup (USieg.Ad K),
        IsOpen (B : Set (USieg.Ad K)) ∧ IsCompact (B : Set (USieg.Ad K)) := by
  have eK : K = RadA.Kloc V H := by
    funext v
    ext x
    rw [hk]
    exact ⟨fun h => ⟨fun i l => (h i l).1,fun i l => (h i l).2⟩,
      fun h i l => ⟨h.1 i l,h.2 i l⟩⟩
  subst K
  have ho : ∀ v, IsOpen (RadA.Kloc V H v : Set (H v)) := fun v => (hK v).1
  let _ : Fact (∀ v, IsOpen (RadA.Kloc V H v : Set (H v))) := ⟨ho⟩
  let _ : IsTopologicalGroup (TMA.A V H) := inferInstance
  have hbo := RadA.boxOp V H ho
  have hbc := RadA.boxCp V H fun v => (hK v).2
  refine ⟨RadA.ctA (ZMod p) V hv H ho,
    hbc.locallyCompactSpace_of_mem_nhds_of_group (hbo.mem_nhds (RadA.boxSG V H).one_mem),
    ?_,RadA.boxSG V H,hbo,hbc⟩
  obtain ⟨W,hW,h1,h⟩ := TMA.disc (fun g => (A.d g).val) A.σ (ZMod p) V hv j
    (hj.mono fun _ h => ⟨fun i l => (h i l).1,fun i l => (h i l).2⟩) H ho
  refine DCentral.discreteSubgroup Q W hW h1 ?_
  intro x hx hxW
  obtain ⟨y,hy,e⟩ := hQ x hx
  exact h x hxW ⟨y,(A.ds_iff _).mp hy,e⟩

end Cusp

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Valid.cuspTopology (hc : Valid A C)
    (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hp : Pinned A u τ L) :
    SecondCountableTopology C.Ad ∧ LocallyCompactSpace C.Ad ∧ DiscreteTopology (C.rational A) ∧
      ∃ B : Subgroup C.Ad, IsOpen (B : Set C.Ad) ∧ IsCompact (B : Set C.Ad) :=
  Cusp.setup p A hc.comap C.j hc.integral C.H C.K hc.level
    (fun v => (hc.topology p hp v).2) (C.rational A) (fun _ h => h)

end
end DualSupport
end

section
namespace DualSupport.Cusp
noncomputable section
open scoped Classical
variable {G : Type} [Group G]

def act (f : G → ℂ) (a : G) : Module.End ℂ (cyc f) :=
  (EisRep.trLin a).restrict (fun _ h => EisRep.span_stable h a)

theorem act_mul (f : G → ℂ) (a b : G) (x : cyc f) :
    act f a (act f b x) = act f (a*b) x :=
  Subtype.ext (EisRep.tr_mul _ _ _)

theorem act_one (f : G → ℂ) (x : cyc f) : act f 1 x = x :=
  Subtype.ext (EisRep.tr_one _)

/-- An invariant complement to a maximal proper subrepresentation gives
an irreducible vector, preserving every linear relation among translates. -/
theorem fromComplement {f g : G → ℂ} {N : Submodule ℂ (G → ℂ)}
    (hn : f ∉ N) (hst : ∀ y ∈ N, ∀ a, tr a y ∈ N)
    (hmax : ∀ y ∈ cyc f, y ∉ N → cyc y ⊔ N = cyc f)
    (hg : g ∈ cyc f) (hd : f-g ∈ N)
    (hdisj : ∀ y ∈ cyc g, y ∈ N → y = 0) :
    g ≠ 0 ∧ (∀ y ∈ cyc g, y ≠ 0 → cyc y = cyc g) ∧
      ∃ T : Module.End ℂ (G → ℂ), ∀ x, T (tr x f) = tr x g := by
  refine ⟨fun h => hn (by simpa [h] using hd), ?_, ?_⟩
  · intro y hy hy0
    have hle : cyc y ≤ cyc g := EisRep.span_le_of_mem hy
    have h := hmax y (EisRep.span_le_of_mem hg hy) (fun h => hy0 (hdisj y hy h))
    refine le_antisymm hle ?_
    intro z hz
    have hz' : z ∈ cyc y ⊔ N := h.symm ▸ (EisRep.span_le_of_mem hg hz : z ∈ cyc f)
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz'
    have h0 := hdisj v (by simpa using (cyc g).sub_mem hz (hle hu)) hv
    simpa [h0] using hu
  · let W := cyc g
    let ι := N.mkQ.comp W.subtype
    have hi : LinearMap.ker ι = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro y hy
      exact Subtype.ext (hdisj _ y.property ((Submodule.Quotient.mk_eq_zero N).mp hy))
    obtain ⟨L,hL⟩ := ι.exists_leftInverse_of_injective hi
    refine ⟨W.subtype.comp (L.comp N.mkQ),fun x => ?_⟩
    have e : N.mkQ (tr x f) = N.mkQ (tr x g) := by
      rw [←sub_eq_zero,←map_sub]
      exact (Submodule.Quotient.mk_eq_zero N).mpr (hst _ hd x)
    simp only [LinearMap.comp_apply,e]
    exact congrArg Subtype.val (LinearMap.congr_fun hL (⟨tr x g,EisRep.tr_mem g x⟩ : W))

variable [TopologicalSpace G] [IsTopologicalGroup G]

set_option maxHeartbeats 1200000 in
theorem project {f : G → ℂ} (hf : f ≠ 0)
    (hs : IsLocallyConstant fun a => tr a f) (hadm : admissible (cyc f))
    (J : Subgroup G) (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G))
    (hfix : ∀ j ∈ J, tr j f = f)
    (P : cyc f →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (cyc f))
    (hpos : ∀ x, x ≠ 0 → 0 < (P x x).re)
    (hact : ∀ a, ∃ c : ℂ, ∀ x y, P (act f a x) (act f a y) = c * P x y) :
    ∃ g ∈ cyc f, g ≠ 0 ∧ (∀ y ∈ cyc g, y ≠ 0 → cyc y = cyc g) ∧
      ∃ T : Module.End ℂ (G → ℂ), ∀ x, T (tr x f) = tr x g := by
  let F : cyc f := ⟨f,EisRep.mem_span f⟩
  let U := (EisRep.fixed f J).comap (cyc f).subtype
  have hU (v : cyc f) : v ∈ U ↔ ∀ j ∈ J, act f j v = v :=
    ⟨fun h j hj => Subtype.ext (h.2 j hj),
      fun h => ⟨v.property,fun j hj => congrArg Subtype.val (h j hj)⟩⟩
  have hF : F ∈ U := (hU _).mpr fun j hj => Subtype.ext (hfix j hj)
  obtain ⟨Y,hy,hY⟩ := hadm J ho
  let e : U →ₗ[ℂ] Y := ((cyc f).subtype.comp U.subtype).codRestrict Y
    (fun v => hY _ v.val.property v.property.2)
  let _ : FiniteDimensional ℂ U :=
    FiniteDimensional.of_injective e (fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun w : Y => w.val) h)))
  obtain ⟨N,hN,hn,hst,hmax⟩ := EisRep.maximal_stable f hf
  let W := N.comap (cyc f).subtype
  have hw (a : G) : ∀ x ∈ W, act f a x ∈ W := fun x hx => hst _ hx a
  let _ : FiniteDimensional ℂ (W ⊓ U : Submodule ℂ (cyc f)) :=
    Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨k,hk,hproj⟩ := sl_proj P hpos (W ⊓ U) F
  let w := F-k
  have hwU : w ∈ U := U.sub_mem hF hk.2
  have hPj (j : J) (x y : cyc f) : P (act f j.val x) (act f j.val y) = P x y := by
    obtain ⟨c,hc⟩ := hact j.val
    have eq := hc F F
    rw [(hU _).mp hF _ j.property] at eq
    have hp : P F F ≠ 0 := fun h => by
      have := hpos F (fun e => hf (congrArg Subtype.val e))
      rw [h] at this
      exact lt_irrefl _ this
    have h1 : c = 1 := mul_right_cancel₀ hp (eq.symm.trans (one_mul _).symm)
    rw [hc,h1,one_mul]
  have horb (z : cyc f) : {o : cyc f | ∃ j ∈ (⊤ : Subgroup J), o = act f j.val z}.Finite := by
    have sm : IsLocallyConstant (fun a => tr a z.val) := EisRep.smooth_span hs z.property
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine (sl_fin J (EisRep.stabilizer z.val) hc (sm.isOpen_fiber _) _ (fun _ h => h)).subset ?_
    rintro _ ⟨o,⟨j,_,rfl⟩,rfl⟩
    exact ⟨j.val,j.property,rfl⟩
  have hp : ∀ z ∈ W, P z w = 0 := sl_avg (fun j : J => act f j.val)
    (fun a b x => act_mul f _ _ x) (act_one f) P hPj ⊤ U
    (fun v => (hU v).trans ⟨fun h j _ => h j.val j.property,fun h j hj => h ⟨j,hj⟩ trivial⟩)
    horb W (fun j => hw j.val) w hwU hproj
  have le : cyc w.val ≤ cyc f := EisRep.span_le_of_mem w.property
  have perp (y : G → ℂ) (hy : y ∈ cyc w.val) : ∀ z ∈ W, P z ⟨y,le hy⟩ = 0 := by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a,rfl⟩ := h
      intro z hz
      obtain ⟨c,he⟩ := hact a
      have eq := he (act f a⁻¹ z) w
      rw [act_mul,mul_inv_cancel,act_one,hp _ (hw _ _ hz),mul_zero] at eq
      exact eq
    | zero => exact fun z _ => map_zero (P z)
    | add y z hy hz h1 h2 =>
      intro t ht
      exact (map_add (P t) (⟨y,le hy⟩ : cyc f) ⟨z,le hz⟩).trans
        ((congrArg₂ (·+·) (h1 t ht) (h2 t ht)).trans (add_zero 0))
    | smul c y hy h =>
      intro t ht
      exact (map_smul (P t) c (⟨y,le hy⟩ : cyc f)).trans
        ((congrArg (c • ·) (h t ht)).trans (smul_zero c))
  refine ⟨w.val,w.property,fromComplement hn hst hmax w.property ?_ ?_⟩
  · change f - (f - k.val) ∈ N
    rw [sub_sub_cancel]
    exact hk.1
  intro y hy hyn
  by_contra hy0
  let t : cyc f := ⟨y,le hy⟩
  have h := hpos t (fun e => hy0 (congrArg Subtype.val e))
  have hh : P t t = 0 := perp y hy t hyn
  rw [hh] at h
  exact lt_irrefl _ h

end
end DualSupport.Cusp
end

section
namespace DualSupport.Cusp
noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped Pointwise Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- The measure induced on the space of left cosets scales under right
translation by the modular character.  No unimodularity is needed. -/
theorem volume (Δ : Subgroup G) [DiscreteTopology Δ] :
    letI : MeasurableSpace (G ⧸ Δ) := borel _
    let p := fun x : G => (↑(x⁻¹) : G ⧸ Δ)
    let R := fun a : G => fun y : G ⧸ Δ => a⁻¹ • y
    Topology.IsQuotientMap p ∧
    (∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) ∧
    (∀ a x, R a (p x) = p (x*a)) ∧
    ∃ μ : Measure (G ⧸ Δ), IsFiniteMeasureOnCompacts μ ∧ μ.IsOpenPosMeasure ∧
      ∀ a : G, μ.map (R a) = Measure.modularCharacterFun a • μ := by
  intro p R
  let _ : MeasurableSpace (G ⧸ Δ) := borel _
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : BorelSpace (G ⧸ Δ) := ⟨rfl⟩
  let _ : Countable Δ := countable_of_Lindelof_of_discrete
  let _ : IsClosed (Δ : Set G) := Subgroup.isClosed_of_discreteTopology
  let m := Measure.haar (G := G)
  have hq : Topology.IsQuotientMap p :=
    (QuotientGroup.isQuotientMap_mk Δ).comp (Homeomorph.inv G).isQuotientMap
  have ho : IsOpenMap p := QuotientGroup.isOpenMap_coe.comp (Homeomorph.inv G).isOpenMap
  have he (x y : G) : p x = p y ↔ x*y⁻¹ ∈ Δ := by
    dsimp only [p]
    rw [QuotientGroup.eq,inv_inv]
  have ha (a x : G) : R a (p x) = p (x*a) := by
    change QuotientGroup.mk (s := Δ) (a⁻¹*x⁻¹) = QuotientGroup.mk (x*a)⁻¹
    rw [mul_inv_rev]
  obtain ⟨T,hT,hcov,hinj⟩ := dq_dom Δ p hq.continuous ho he
  have ht := dq_fund Δ m p he T hT hcov hinj
  let μ := (m.restrict T).map p
  have cm : Measurable p := hq.continuous.measurable
  have hyp (U : Set (G ⧸ Δ)) (hU : MeasurableSet U) : μ U = m (p ⁻¹' U ∩ T) := by
    rw [show μ = (m.restrict T).map p from rfl,Measure.map_apply cm hU,
      Measure.restrict_apply (cm hU)]
  have inv (δ : Δ) (x : G) : p (δ.val*x) = p x :=
    (he _ _).mpr (by rw [mul_inv_cancel_right]; exact δ.property)
  refine ⟨hq,he,ha,μ,⟨?_⟩,⟨?_⟩,?_⟩
  · intro K hK
    obtain ⟨C,hC,hc⟩ := DCentral.compactLift p ho hq.surjective K hK
    rw [hyp K hK.measurableSet]
    refine lt_of_le_of_lt ?_ (hC.measure_lt_top (μ := m))
    rw [ht.measure_eq_tsum C]
    refine le_trans (measure_mono ?_) (measure_iUnion_le _)
    rintro x ⟨hx,hxT⟩
    obtain ⟨y,hy,e⟩ := hc hx
    let δ : Δ := ⟨x*y⁻¹,(he _ _).mp e.symm⟩
    exact mem_iUnion.mpr ⟨δ,mem_smul_set.mpr ⟨y,hy,inv_mul_cancel_right _ _⟩,hxT⟩
  · intro U hU hne
    rw [hyp U hU.measurableSet]
    intro hz
    apply (hU.preimage hq.continuous).measure_ne_zero m (hne.preimage hq.surjective)
    refine ht.measure_zero_of_invariant _ (fun δ => ?_) hz
    ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    change p ((δ⁻¹ : Δ).val * x) ∈ U ↔ p x ∈ U
    rw [inv]
  intro a
  have hm : Measurable (R a) := (continuous_const_smul a⁻¹).measurable
  let T' := (· * a) ⁻¹' T
  have ht' : IsFundamentalDomain Δ T' m := by
    refine dq_fund Δ m p he T' (measurable_mul_const a hT) ?_ ?_
    · intro x
      obtain ⟨t,ht,e⟩ := hcov (x*a)
      refine ⟨t*a⁻¹,show t*a⁻¹*a ∈ T by rwa [inv_mul_cancel_right],?_⟩
      rw [he] at e ⊢
      simpa only [mul_inv_rev,mul_assoc] using e
    · intro x hx y hy e
      exact mul_right_cancel (hinj hx hy (by rw [←ha,←ha,e]))
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hm hU,hyp _ (hm hU),smul_apply,hyp U hU]
  rw [ht.measure_set_eq ht' (cm (hm hU)) (fun δ => by
    ext x
    change R a (p (δ.val*x)) ∈ U ↔ R a (p x) ∈ U
    rw [inv])]
  have e : p ⁻¹' (R a ⁻¹' U) ∩ T' = (· * a) ⁻¹' (p ⁻¹' U ∩ T) := by
    ext x
    change R a (p x) ∈ U ∧ x*a ∈ T ↔ p (x*a) ∈ U ∧ x*a ∈ T
    rw [ha]
  rw [e,←Measure.map_apply (measurable_mul_const a) ((cm hU).inter hT),
    Measure.map_right_mul_eq_modularCharacterFun_smul m a, smul_apply]

end
end DualSupport.Cusp
end

section
namespace DualSupport.Cusp
noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/- Twist a family of functions by the inverse of their common character,
integrate on the quotient and retain the scalar change of the pairing under
right translations. -/
set_option maxHeartbeats 700000 in
theorem pairing {f : G → ℂ} (hs : IsLocallyConstant fun a => tr a f)
    (Δ : Subgroup G) [DiscreteTopology Δ] (χ : G →* ℂˣ) (hχ : Continuous χ)
    (hl : ∀ y ∈ cyc f, ∀ δ ∈ Δ, ∀ x, y (δ*x) = (χ δ).val * y x)
    (hc : ∀ y ∈ cyc f, ∃ C : Set G, IsCompact C ∧ ∀ x, y x ≠ 0 →
      ∃ δ ∈ Δ, ∃ u ∈ C, x = δ * u) :
    ∃ P : cyc f →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (cyc f),
      (∀ x, x ≠ 0 → 0 < (P x x).re) ∧
      ∀ a, ∃ c : ℂ, ∀ x y, P (act f a x) (act f a y) = c * P x y := by
  let _ : MeasurableSpace (G ⧸ Δ) := borel _
  let _ : BorelSpace (G ⧸ Δ) := ⟨rfl⟩
  let _ : IsClosed (Δ : Set G) := Subgroup.isClosed_of_discreteTopology
  let p := fun x : G => (↑(x⁻¹) : G ⧸ Δ)
  let R := fun a : G => fun y : G ⧸ Δ => a⁻¹ • y
  obtain ⟨hp,he,ha,μ,hμ,hpos,hscale⟩ := volume Δ
  obtain ⟨s,hs'⟩ := (show Function.Surjective p from hp.surjective).hasRightInverse
  let E (v : cyc f) (z : G ⧸ Δ) := v.val (s z) / (χ (s z)).val
  have eval (v : cyc f) (x : G) : E v (p x) = v.val x / (χ x).val := by
    let δ := s (p x) * x⁻¹
    have hd : δ ∈ Δ := (he _ _).mp (hs' _)
    have eq : s (p x) = δ*x := (inv_mul_cancel_right _ _).symm
    dsimp only [E]
    rw [eq,hl _ v.property _ hd,map_mul χ δ x,Units.val_mul]
    rw [mul_div_mul_left (v.val x) (χ x).val (χ δ).ne_zero]
  have ce (v : cyc f) : Continuous (E v) := by
    apply hp.continuous_iff.mpr
    have eq : E v ∘ p = fun x => tr x v.val 1 / (χ x).val := by
      funext x
      rw [Function.comp_apply, eval, tr, one_mul]
    rw [eq]
    exact ((EisRep.smooth_span hs v.property).comp (fun g => g 1)).continuous.div
      (Units.continuous_val.comp hχ) (fun x => (χ x).ne_zero)
  have cmp (v : cyc f) : HasCompactSupport (E v) := by
    obtain ⟨C,hC,hcov⟩ := hc _ v.property
    apply HasCompactSupport.of_support_subset_isCompact (hC.image (show Continuous p from hp.continuous))
    intro z hz
    obtain ⟨x,rfl⟩ := (show Function.Surjective p from hp.surjective) z
    obtain ⟨δ,hd,u,hu,e⟩ := hcov x (fun h => hz (by rw [eval,h,zero_div]))
    exact ⟨u,hu,((he x u).mpr (by rw [e,mul_inv_cancel_right]; exact hd)).symm⟩
  let φ (x y : cyc f) (z : G ⧸ Δ) := starRingEnd ℂ (E x z) * E y z
  have ct (x y : cyc f) : Continuous (φ x y) := (ce x).star.mul (ce y)
  have it (x y : cyc f) : Integrable (φ x y) μ :=
    (ct x y).integrable_of_hasCompactSupport (show HasCompactSupport ((fun z => starRingEnd ℂ (E x z)) * E y) from (cmp y).mul_left)
  let P : cyc f →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (cyc f) :=
    { toFun := fun x => {
        toFun := fun y => ∫ z, φ x y z ∂μ
        map_add' := by
          intro y t
          rw [← integral_add (it x y) (it x t)]
          simp [φ,E,add_div,mul_add]
        map_smul' := by
          intro c y
          change (∫ z, φ x (c • y) z ∂μ) = c * ∫ z, φ x y z ∂μ
          rw [←integral_const_mul]
          simp [φ,E,mul_div_assoc,mul_left_comm] }
      map_add' := by
        intro x y
        ext t
        change (∫ z, φ (x+y) t z ∂μ) = (∫ z, φ x t z ∂μ) + ∫ z, φ y t z ∂μ
        rw [←integral_add (it x t) (it y t)]
        simp [φ,E,add_div,add_mul]
      map_smul' := by
        intro c x
        ext y
        change (∫ z, φ (c • x) y z ∂μ) = starRingEnd ℂ c * ∫ z, φ x y z ∂μ
        rw [←integral_const_mul]
        simp [φ,E,mul_div_assoc,mul_assoc] }
  refine ⟨P, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun h => hx (Subtype.ext h))
    have hne : E x (p a) ≠ 0 := by rw [eval]; exact div_ne_zero ha (χ a).ne_zero
    change 0 < RCLike.re (∫ z, φ x x z ∂μ)
    rw [← integral_re (it x x)]
    apply integral_pos_of_integrable_nonneg_ne_zero (x := p a)
      (Complex.continuous_re.comp (ct x x)) (it x x).re
    · intro z
      simp [φ]
      exact Complex.normSq_nonneg (E x z)
    simp [φ]
    exact (Complex.normSq_pos.mpr hne).ne'
  intro a
  have rt (x : cyc f) (z : G ⧸ Δ) : E (act f a x) z = (χ a).val * E x (R a z) := by
    obtain ⟨g,rfl⟩ := (show Function.Surjective p from hp.surjective) z
    rw [show R a (p g) = p (g*a) from ha _ _,eval,eval,map_mul,Units.val_mul]
    change x.val (g*a) / (χ g).val = _
    rw [mul_comm (χ g).val,mul_div_assoc',mul_div_mul_left _ _ (χ a).ne_zero]
  let q := Measure.modularCharacterFun a
  let b := starRingEnd ℂ (χ a).val * (χ a).val
  refine ⟨b * ((q : ℝ) : ℂ),fun x y => ?_⟩
  have hmap := integral_map (show Measurable (R a) from
      (continuous_const_smul a⁻¹).measurable).aemeasurable
    ((ct x y).aestronglyMeasurable (μ := μ.map (R a)))
  rw [show μ.map (R a) = q • μ from hscale a, integral_smul_nnreal_measure] at hmap
  change (∫ z, φ (act f a x) (act f a y) z ∂μ) =
    b * ((q : ℝ) : ℂ) * (∫ z, φ x y z ∂μ)
  rw [mul_assoc, ←Complex.real_smul]
  change _ = b * (q • (∫ z, φ x y z ∂μ))
  rw [hmap, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [φ,b,rt,map_mul]
  ring

end
end DualSupport.Cusp
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection
open scoped Classical

namespace Cusp
variable {G : Type} [Group G]

def zeroAverage (U : Subgroup G) (f : G → ℂ) (x : G) : Prop :=
  ∃ R : Finset G, R.Nonempty ∧ (∀ y ∈ R, y ∈ U) ∧
    ∀ z ∈ U, (∑ y ∈ R, f (y*z*x)) = 0

theorem zeroAverage.lift {U : Subgroup G} {f : G → ℂ} {x : G} (h : zeroAverage U f x) :
    ∃ R : Finset U, R.Nonempty ∧ ∀ z : U, (∑ y ∈ R, f ((y*z).val*x)) = 0 := by
  obtain ⟨R,hR,hU,h⟩ := h
  let S := R.subtype (· ∈ U)
  have eq : S.map (Function.Embedding.subtype (· ∈ U)) = R := by
    ext y
    rw [Finset.mem_map]
    exact ⟨by rintro ⟨⟨y,hy⟩,h',rfl⟩; exact Finset.mem_subtype.mp h',
      fun hy => ⟨⟨y,hU y hy⟩,Finset.mem_subtype.mpr hy,rfl⟩⟩
  refine ⟨S, ?_, ?_⟩
  · rw [←eq,Finset.map_nonempty] at hR; exact hR
  · intro z
    have hz := h _ z.property
    rw [←eq,Finset.sum_map] at hz
    exact hz

theorem zeroAverage.add {U : Subgroup G}
    (hfin : ∀ S : Finset U, ∃ H : Subgroup U, Finite H ∧ ∀ t ∈ S, t ∈ H)
    {f g : G → ℂ} {x : G} (hf : zeroAverage U f x) (hg : zeroAverage U g x) :
    zeroAverage U (f+g) x := by
  obtain ⟨S,hS,hf⟩ := hf.lift
  obtain ⟨T,hT,hg⟩ := hg.lift
  obtain ⟨H,hH,h⟩ := hfin (S ∪ T)
  let := Fintype.ofFinite H
  let e := (Function.Embedding.subtype (· ∈ H)).trans (Function.Embedding.subtype (· ∈ U))
  refine ⟨Finset.univ.map e, Finset.map_nonempty.mpr Finset.univ_nonempty,?_,?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
    exact z.val.property
  intro z hz
  rw [Finset.sum_map]
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  have fe := average_larger S H hS (fun y hy => h y (Finset.mem_union_left T hy))
    (fun y => f (y.val*x)) 0 (fun t => by simpa using hf t) ⟨z,hz⟩
  have ge := average_larger T H hT (fun y hy => h y (Finset.mem_union_right S hy))
    (fun y => g (y.val*x)) 0 (fun t => by simpa using hg t) ⟨z,hz⟩
  rw [smul_zero] at fe ge
  exact (congrArg₂ (·+·) fe ge).trans (add_zero 0)

end Cusp

variable {F : Type} [Field F] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {C : Sites V n} {A : Data F n r} {f : C.Ad → ℂ}

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Sites.cusp.cyc (p : ℕ) [Fact p.Prime] [CharP F p]
    (hf : C.cusp A f) {g : C.Ad → ℂ} (hg : g ∈ DualSupport.cyc f) :
    C.cusp A g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨u,rfl⟩ := hg
    intro b hb a ha h x
    obtain ⟨R,hR,hr,he⟩ := hf b hb a ha h (x*u)
    refine ⟨R,hR,hr,fun z hz => ?_⟩
    simp only [tr, mul_assoc] at *
    exact he z hz
  | zero =>
    intro b _ a _ _ x
    exact ⟨{1}, Finset.singleton_nonempty _, fun y hy =>
      (Finset.mem_singleton.mp hy).symm ▸ (C.radical A b a).one_mem,
      fun _ _ => by simp⟩
  | add g h _ _ h₁ h₂ =>
    intro b hb a ha he x
    exact Cusp.zeroAverage.add (C.rad_finite A b a p) (f := g) (g := h) (x := x)
      (h₁ b hb a ha he x) (h₂ b hb a ha he x)
  | smul c g _ h =>
    intro b hb a ha he x
    obtain ⟨R,hR,hr,hg⟩ := h b hb a ha he x
    refine ⟨R,hR,hr,fun z hz => ?_⟩
    simp only [Pi.smul_apply, ← Finset.smul_sum,hg z hz,smul_zero]

end
end DualSupport
end

section
namespace DualSupport.Cusp
noncomputable section

open scoped Classical
open TopologicalSpace

variable {G : Type} [Group G] {s : ℕ}

theorem splitDegree (d : G →* Multiplicative (Fin s → ℤ))
    (Z : Subgroup G) (hc : Z ≤ Subgroup.center G) :
    ∃ Ξ : Subgroup G, Ξ ≤ Z ∧ Ξ.FG ∧ Set.InjOn d (Ξ : Set G) ∧
      ∀ z ∈ Z, ∃ ξ ∈ Ξ, d ξ = d z := by
  let _ : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hc b.2) a.val) }
  let f := d.comp Z.subtype
  let T := AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup f.range)
  let _ : Module.Free ℤ (Additive f.range) :=
    inferInstanceAs (Module.Free ℤ T)
  let _ : Module.Finite ℤ (Additive f.range) :=
    inferInstanceAs (Module.Finite ℤ T)
  let _ : Group.FG f.range := Group.fg_iff_monoid_fg.mpr
    (Monoid.fg_iff_add_fg.mpr (AddGroup.fg_iff_addMonoid_fg.mp
      (Module.Finite.iff_addGroup_fg.mp inferInstance)))
  obtain ⟨h,hh⟩ := Module.projective_lifting_property
    f.rangeRestrict.toAdditive.toIntLinearMap LinearMap.id f.rangeRestrict_surjective
  let ρ : f.range →* Z := MonoidHom.toAdditive.symm h.toAddMonoidHom
  have eq (x : f.range) : d (ρ x).val = x.val :=
    congrArg Subtype.val (show f.rangeRestrict (ρ x) = x from
      LinearMap.congr_fun hh (Additive.ofMul x))
  let ι := Z.subtype.comp ρ
  refine ⟨ι.range, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (ρ x).property
  · exact (Group.fg_iff_subgroup_fg _).mp
      (Group.fg_of_surjective ι.rangeRestrict_surjective)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact congrArg ι (Subtype.ext ((eq x).symm.trans (h.trans (eq y))))
  · intro z hz
    let x := f.rangeRestrict ⟨z,hz⟩
    exact ⟨ι x, ⟨x,rfl⟩, eq x⟩

end
end DualSupport.Cusp
end

section
namespace DualSupport.Cusp
noncomputable section
open scoped Classical
open DuSat

variable {G : Type} [Group G]

/-- Subspace generated by translating through the center. -/
def centralOrbit (f : G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun z : Subgroup.center G => tr z.val f)

theorem central_mem (f : G → ℂ) : f ∈ centralOrbit f := by
  apply Submodule.subset_span
  exact ⟨1,EisRep.tr_one f⟩

theorem central_le (f : G → ℂ) : centralOrbit f ≤ cyc f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact EisRep.tr_mem f z.val

theorem central_tr {f g : G → ℂ} (hg : g ∈ centralOrbit f) {x : G}
    (hx : x ∈ Subgroup.center G) : tr x g ∈ centralOrbit f := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨z,rfl⟩ := hg
    rw [right_mul]
    exact Submodule.subset_span ⟨⟨x*z.val,(Subgroup.center G).mul_mem hx z.property⟩,rfl⟩
  | zero => exact (centralOrbit f).zero_mem
  | add _ _ _ _ h₁ h₂ => exact (centralOrbit f).add_mem h₁ h₂
  | smul c _ _ h => exact (centralOrbit f).smul_mem c h

def scalar (f : G → ℂ) (x : G) := ∃ c : ℂˣ, tr x f = c.val • f

theorem scalar.of_eigen {x : G} {f : G → ℂ} {c : ℂ}
    (hf : f ≠ 0) (he : tr x f = c • f) : scalar f x := by
  have hc : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at he
    have h' := congrArg (tr x⁻¹) he
    rw [right_mul,inv_mul_cancel,show tr (1 : G) f = f from EisRep.tr_one f] at h'
    exact hf h'
  exact ⟨Units.mk0 _ hc,he⟩

theorem scalar.mul {f : G → ℂ} {x y : G} (hx : scalar f x) (hy : scalar f y) :
    scalar f (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨b*a,?_⟩
  rw [←right_mul,hb,Units.val_mul,mul_smul,←ha]
  rfl

theorem scalar.inv {f : G → ℂ} {x : G} (hx : scalar f x) : scalar f x⁻¹ := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨a⁻¹,?_⟩
  have h := congrArg (tr x⁻¹) ha
  rw [right_mul,inv_mul_cancel,show tr (1 : G) f = f from EisRep.tr_one f] at h
  change f = a.val • tr x⁻¹ f at h
  nth_rw 2 [h]
  rw [←mul_smul,←Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem scalar.hom {f : G → ℂ} (hf : f ≠ 0)
    (Ξ : Subgroup G) (h : ∀ x ∈ Ξ, scalar f x) :
    ∃ χ : Ξ →* ℂˣ, ∀ x : Ξ, tr x.val f = (χ x).val • f := by
  choose c hc using fun x : Ξ => h x.val x.property
  have he {a b : ℂˣ} (hab : a.val • f = b.val • f) : a = b :=
    Units.ext ((smul_left_injective ℂ hf) hab)
  refine ⟨⟨⟨c,?_⟩,?_⟩,hc⟩
  · apply he
    rw [←hc]
    exact (EisRep.tr_one f).trans (one_smul ℂ f).symm
  · intro x y
    apply he
    change (c (x*y)).val • f = (c x * c y).val • f
    rw [←hc,Subgroup.coe_mul,←right_mul,hc y,Units.val_mul,mul_comm,mul_smul,←hc x]
    rfl

theorem simultaneous {f : G → ℂ} (hf : f ≠ 0) (Ξ : Subgroup G)
    (hc : Ξ ≤ Subgroup.center G) (hfg : Ξ.FG)
    (hl : ∀ x ∈ Ξ, ∀ g ∈ centralOrbit f, ∃ Y : Submodule ℂ (G → ℂ),
      FiniteDimensional ℂ Y ∧ g ∈ Y ∧ ∀ y ∈ Y, tr x y ∈ Y) :
    ∃ g ∈ centralOrbit f, g ≠ 0 ∧ ∃ χ : Ξ →* ℂˣ, ∀ x : Ξ, tr x.val g = (χ x).val • g := by
  have main (S : Finset G) (hS : ∀ x ∈ S, x ∈ Ξ) :
      ∃ g ∈ centralOrbit f, g ≠ 0 ∧ ∀ x ∈ S, scalar g x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f,central_mem f,hf,by simp⟩
    | @insert z S _ ih =>
      obtain ⟨g,hg,hg0,he⟩ := ih (fun x h => hS x (Finset.mem_insert_of_mem h))
      have hz := hS z (Finset.mem_insert_self _ _)
      obtain ⟨Y,hfin,hy,hs⟩ := hl z hz g hg
      let W := Y ⊓ centralOrbit f ⊓ cyc g
      let _ : FiniteDimensional ℂ W :=
        Submodule.finiteDimensional_of_le (show W ≤ Y from inf_le_left.trans inf_le_left)
      have hgw : g ∈ W := ⟨⟨hy,hg⟩,EisRep.mem_span g⟩
      let _ : Nontrivial W := ⟨⟨⟨g,hgw⟩,0,fun h => hg0 (congrArg Subtype.val h)⟩⟩
      have ht : ∀ y ∈ W, right z y ∈ W := fun y h =>
        ⟨⟨hs y h.1.1,central_tr h.1.2 (hc hz)⟩,EisRep.span_stable h.2 z⟩
      obtain ⟨c,hc'⟩ := Module.End.exists_eigenvalue ((right z).restrict ht)
      obtain ⟨w,hw⟩ := hc'.exists_hasEigenvector
      have hw0 : w.val ≠ 0 := fun h => hw.2 (Subtype.ext h)
      have hw' : tr z w.val = c • w.val := congrArg Subtype.val hw.apply_eq_smul
      refine ⟨w.val,w.property.1.2,hw0,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact scalar.of_eigen hw0 hw'
      obtain ⟨a,ha⟩ := he x hx
      exact ⟨a,Module.End.mem_eigenspace_iff.mp
        (EisRep.eigen_span (hc (hS x (Finset.mem_insert_of_mem hx))) ha w.property.2)⟩
  obtain ⟨S,hS,hfin⟩ := (Subgroup.fg_iff Ξ).mp hfg
  let T := hfin.toFinset
  have hS : Subgroup.closure (T : Set G) = Ξ := by simpa [T] using hS
  obtain ⟨g,hg,hg0,he⟩ := main T (fun x hx => hS ▸ (Subgroup.subset_closure hx :
    x ∈ Subgroup.closure (T : Set G)))
  refine ⟨g,hg,hg0,scalar.hom hg0 Ξ ?_⟩
  intro x hx
  rw [←hS] at hx
  induction hx using Subgroup.closure_induction with
  | mem x h => exact he x h
  | one => exact ⟨1,(EisRep.tr_one g).trans (one_smul ℂ g).symm⟩
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv

end
end DualSupport.Cusp
end

section
namespace DualSupport.Cusp
noncomputable section
open scoped Classical Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f : G → ℂ} {s : ℕ}

/-- A common finite list of representatives controlling the support at
each fixed level, up to the specified left action. -/
def Cover (Δ : Subgroup G) (f : G → ℂ) :=
  ∀ J : Subgroup G, IsOpen (J : Set G) →
    ∃ T : Finset G, ∀ y ∈ cyc f, (∀ j ∈ J, tr j y = y) →
      ∀ x, y x ≠ 0 → ∃ δ ∈ Δ, ∃ t ∈ T, ∃ j ∈ J, x = δ*t*j

omit [IsTopologicalGroup G] in
theorem Cover.mono {Δ : Subgroup G} (h : Cover Δ f) {g : G → ℂ}
    (hg : g ∈ cyc f) : Cover Δ g := by
  intro J ho
  obtain ⟨T,hT⟩ := h J ho
  exact ⟨T,fun y hy => hT y (EisRep.span_le_of_mem hg hy)⟩

omit [IsTopologicalGroup G] in
theorem Cover.fixed_finite {Δ : Subgroup G} (h : Cover Δ f)
    (χ : G →* ℂˣ)
    (hl : ∀ y ∈ cyc f, ∀ δ ∈ Δ, ∀ x, y (δ*x) = (χ δ).val * y x) :
    admissible (cyc f) := by
  intro J ho
  obtain ⟨T,hT⟩ := h J ho
  let Y := EisRep.fixed f J
  let e : Y →ₗ[ℂ] (T → ℂ) := {
    toFun := fun y t => y.val t.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  refine ⟨Y,FiniteDimensional.of_injective e ?_,fun y hy h => ⟨hy,h⟩⟩
  apply (injective_iff_map_eq_zero e).mpr
  intro y hy
  apply Subtype.ext
  funext x
  change y.val x = 0
  by_contra hn
  obtain ⟨δ,hδ,t,ht,j,hj,rfl⟩ := hT _ y.property.1 y.property.2 x hn
  apply hn
  have h1 : y.val (δ*t*j) = y.val (δ*t) := congrFun (y.property.2 j hj) _
  have h2 : y.val t = 0 := congrFun hy ⟨t,ht⟩
  rw [h1,hl _ y.property.1 δ hδ,h2,mul_zero]

theorem getLevel (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hs : IsLocallyConstant fun x => tr x f) :
    ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ ∀ j ∈ J, tr j f = f := by
  let L := EisRep.stabilizer f
  have hL : IsOpen (L : Set G) := hs.isOpen_fiber f
  exact ⟨K ⊓ L,ho.inter hL,hc.inter_right (L.isClosed_of_isOpen hL),fun _ h => h.2⟩

theorem Cover.compact {Δ : Subgroup G} (h : Cover Δ f)
    (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (hs : IsLocallyConstant fun x => tr x f) :
    ∀ y ∈ cyc f, ∃ C : Set G, IsCompact C ∧ ∀ x, y x ≠ 0 →
      ∃ δ ∈ Δ, ∃ u ∈ C, x = δ * u := by
  intro y hy
  obtain ⟨J,hJ,hcJ,hfix⟩ := getLevel K ho hc (f:=y) (EisRep.smooth_span hs hy)
  obtain ⟨T,hT⟩ := h J hJ
  refine ⟨(T : Set G) * (J : Set G), T.finite_toSet.isCompact.mul hcJ,fun x hx => ?_⟩
  obtain ⟨δ,hδ,t,ht,j,hj,e⟩ := hT y hy hfix x hx
  exact ⟨δ,hδ,t*j,Set.mul_mem_mul ht hj,e.trans (mul_assoc _ _ _)⟩

theorem cover_of_degree (Q Z Ξ : Subgroup G) (d : G →* Multiplicative (Fin s → ℤ))
    (hc : Z ≤ Subgroup.center G) (hΞ : Ξ ≤ Z)
    (hd : ∀ z ∈ Z, ∃ ξ ∈ Ξ, d ξ = d z)
    (hker : ∃ D : Set G, IsCompact D ∧ ∀ z ∈ Subgroup.center G, d z = 1 →
      ∃ q ∈ Q, ∃ t ∈ D, z = q*t)
    (hsmall : ∀ J : Subgroup G, IsOpen (J : Set G) →
      ∃ T : Finset G, ∀ y ∈ cyc f, (∀ j ∈ J, tr j y = y) →
        ∀ x, y x ≠ 0 → ∃ q ∈ Q, ∃ z ∈ Z, ∃ t ∈ T, ∃ j ∈ J, x=q*z*t*j) :
    Cover (Q ⊔ Ξ) f := by
  obtain ⟨D,hD,hzero⟩ := hker
  intro J ho
  obtain ⟨T,hT⟩ := hsmall J ho
  obtain ⟨S,hS⟩ := DCentral.rightRepresentatives _
    (hD.mul T.finite_toSet.isCompact) J ho
  refine ⟨S,fun y hy hfix x hx => ?_⟩
  obtain ⟨q,hq,z,hz,t,ht,j,hj,rfl⟩ := hT y hy hfix x hx
  obtain ⟨ξ,hξ,e⟩ := hd z hz
  obtain ⟨b,hb,c,hc',he⟩ := hzero (z*ξ⁻¹)
    ((Subgroup.center G).mul_mem (hc hz) ((Subgroup.center G).inv_mem (hc (hΞ hξ))))
    (by rw [map_mul,map_inv,e,mul_inv_cancel])
  have he' : z = b*ξ*c := by
    rw [mul_inv_eq_iff_eq_mul.mp he,mul_assoc b c,
      Subgroup.mem_center_iff.mp (hc (hΞ hξ)) c,mul_assoc]
  obtain ⟨u,hu,j',hj',hu'⟩ := hS (c*t) (Set.mul_mem_mul hc' ht)
  have hδ := (Q ⊔ Ξ).mul_mem
    ((show Q ≤ Q ⊔ Ξ from le_sup_left) (Q.mul_mem hq hb))
    ((show Ξ ≤ Q ⊔ Ξ from le_sup_right) hξ)
  refine ⟨_,hδ,u,hu,j'*j,J.mul_mem hj' hj,?_⟩
  rw [he']
  simp only [mul_assoc]
  rw [← mul_assoc c t j,hu',mul_assoc]

omit [IsTopologicalGroup G] in
theorem twist (Q Ξ : Subgroup G) (d : G →* Multiplicative (Fin s → ℤ))
    (hc : Ξ ≤ Subgroup.center G) (hd : IsLocallyConstant d) (hq : Q ≤ d.ker)
    (hi : Set.InjOn d (Ξ : Set G)) (χ : Ξ →* ℂˣ)
    (he : ∀ x : Ξ, tr x.val f = (χ x).val • f)
    (hl : ∀ q ∈ Q, ∀ x, f (q*x) = f x) :
    ∃ ψ : G →* ℂˣ, Continuous ψ ∧
      ∀ y ∈ cyc f, ∀ δ ∈ Q ⊔ Ξ, ∀ x, y (δ*x) = (ψ δ).val * y x := by
  obtain ⟨ρ,_,hr⟩ := DCentral.liftCharacter (d.comp Ξ.subtype)
    (MonoidHom.id _) continuous_id χ (by
      intro x hx
      have h : x = 1 := Subtype.ext (hi x.property Ξ.one_mem (hx.trans (map_one d).symm))
      rw [h,map_one])
  let ψ := ρ.comp d
  have base (δ : G) (hδ : δ ∈ Q ⊔ Ξ) (x : G) : f (δ*x) = (ψ δ).val * f x := by
    let _ := Subgroup.normal_of_le_center hc
    obtain ⟨q,hq',z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hδ
    have hq1 : ψ q = 1 := by rw [show ψ q = ρ (d q) from rfl,
      MonoidHom.mem_ker.mp (hq hq'),map_one]
    have hz1 : ψ z = χ ⟨z,hz⟩ := hr ⟨z,hz⟩
    rw [map_mul,hq1,one_mul,hz1,mul_assoc,hl q hq',←Subgroup.mem_center_iff.mp (hc hz) x]
    exact congrFun (he ⟨z,hz⟩) x
  refine ⟨ψ,(hd.comp ρ).continuous,fun y hy δ hδ x => ?_⟩
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    exact (congrArg f (mul_assoc δ x a)).trans (base _ hδ _)
  | zero => simp
  | add _ _ _ _ h1 h2 => simp only [Pi.add_apply,h1,h2,mul_add]
  | smul c _ _ h => simp only [Pi.smul_apply,smul_eq_mul,h,mul_left_comm]

end
end DualSupport.Cusp
end

section
namespace DualSupport.Cusp
noncomputable section
open TopologicalSpace
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {f : G → ℂ} {s : ℕ}

set_option maxHeartbeats 800000 in
theorem extract (Q Z K : Subgroup G) [DiscreteTopology Q]
    (hZ : Z ≤ Subgroup.center G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (d : G →* Multiplicative (Fin s → ℤ)) (hd : IsLocallyConstant d) (hq : Q ≤ d.ker)
    (hker : ∃ D : Set G, IsCompact D ∧ ∀ z ∈ Subgroup.center G, d z = 1 →
      ∃ q ∈ Q, ∃ t ∈ D, z = q*t)
    (hf : f ≠ 0) (hs : IsLocallyConstant fun a => tr a f)
    (hl : ∀ y ∈ cyc f, ∀ q ∈ Q, ∀ x, y (q*x) = y x)
    (hfin : ∀ x ∈ Z, ∀ g ∈ centralOrbit f, ∃ Y : Submodule ℂ (G → ℂ),
      FiniteDimensional ℂ Y ∧ g ∈ Y ∧ ∀ y ∈ Y, tr x y ∈ Y)
    (hsmall : ∀ J : Subgroup G, IsOpen (J : Set G) →
      ∃ T : Finset G, ∀ y ∈ cyc f, (∀ j ∈ J, tr j y = y) →
        ∀ x, y x ≠ 0 → ∃ q ∈ Q, ∃ z ∈ Z, ∃ t ∈ T, ∃ j ∈ J, x=q*z*t*j) :
    ∃ g ∈ centralOrbit f, ∃ y ∈ cyc g, y ≠ 0 ∧
      (∀ w ∈ cyc y, w ≠ 0 → cyc w = cyc y) ∧
      (∃ T : Module.End ℂ (G → ℂ), ∀ x, T (tr x g) = tr x y) ∧ admissible (cyc y) := by
  obtain ⟨Ξ,hΞ,hfg,hi,hsurj⟩ := splitDegree d Z hZ
  have cen := hΞ.trans hZ
  obtain ⟨g,hg,hg0,χ,he⟩ := simultaneous hf Ξ cen hfg (fun x hx => hfin x (hΞ hx))
  have hg' := central_le f hg
  have cov := (cover_of_degree Q Z Ξ d hZ hΞ hsurj hker hsmall).mono hg'
  obtain ⟨ψ,hψ,hgψ⟩ := twist Q Ξ d cen hd hq hi χ he (hl _ hg')
  have sg : IsLocallyConstant fun a => tr a g := EisRep.smooth_span hs hg'
  have adm := cov.fixed_finite ψ hgψ
  let _ : DiscreteTopology ↥(Q ⊔ Ξ) :=
    DCentral.discreteSup Q Ξ d hd.continuous (DCentral.degreeKernel Q Ξ d cen hq hi)
  obtain ⟨P,hpos,hact⟩ := pairing sg (Q ⊔ Ξ) ψ hψ hgψ (cov.compact K ho hc sg)
  obtain ⟨J,hJ,hcJ,hfix⟩ := getLevel K ho hc sg
  obtain ⟨y,hy,hy0,hirr,hT⟩ := project hg0 sg adm J hJ hcJ hfix P hpos hact
  refine ⟨g,hg,y,hy,hy0,hirr,hT,fun L hL => ?_⟩
  obtain ⟨Y,hY,hinc⟩ := adm L hL
  exact ⟨Y,hY,fun w hw => hinc w (EisRep.span_le_of_mem hy hw)⟩

end
end DualSupport.Cusp
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData Filter TopologicalSpace
open DuSat Cusp DoubleCoset RestrictedProduct
open SatakeSection (Reps)
open scoped Classical

variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {C : Sites V n} {ι : k ≃+* ℂ} {v : Place F}
    {B : Subalgebra ℂ (Z k r → ℂ)} {z : Z k r} {f : C.Ad → ℂ}

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Cusp.reps_center {G : Type} [Group G] (K : Subgroup G) {t : G}
    (ht : t ∈ Subgroup.center G) : Reps K t {t} := by
  constructor
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact mem_doubleCoset.mpr ⟨1,K.one_mem,1,K.one_mem,by simp⟩
  intro a ha
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_doubleCoset.mp ha
  refine ⟨⟨t,Finset.mem_singleton_self _⟩,?_,fun u _ => Subtype.ext (Finset.mem_singleton.mp u.2)⟩
  change t⁻¹ * (x*t*y) ∈ K
  rw [Subgroup.mem_center_iff.mp ht x,mul_assoc t x y,inv_mul_cancel_left]
  exact K.mul_mem hx hy

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
def Sites.oneCenter (C : Sites V n) (v : Place F) : Subgroup C.Ad :=
  (Subgroup.center (C.H v)).map
    (show C.H v →* C.Ad from ⟨⟨mulSingle C.K v,mulSingle_one C.K v⟩,mulSingle_mul C.K v⟩)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Sites.oneCenter_le (C : Sites V n) (v : Place F) :
    C.oneCenter v ≤ Subgroup.center C.Ad := by
  rintro _ ⟨t,ht,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  change y * mulSingle C.K v t = mulSingle C.K v t * y
  apply RestrictedProduct.ext
  intro w
  change y w * mulSingle C.K v t w = mulSingle C.K v t w * y w
  by_cases hw : w = v
  · subst w
    rw [mulSingle_eq_same]
    exact Subgroup.mem_center_iff.mp ht _
  rw [mulSingle_eq_of_ne C.K _ hw,mul_one,one_mul]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem SphAt.central_orbit (h : SphAt A C ι v B z f)
    {g : C.Ad → ℂ} (hg : g ∈ centralOrbit f) : SphAt A C ι v B z g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x,rfl⟩ := hg
    refine h.map (right x.val) (fun b => ?_)
    change tr x.val (tr (mulSingle C.K v b) f) = tr (mulSingle C.K v b) (tr x.val f)
    rw [right_mul,right_mul,Subgroup.mem_center_iff.mp x.property]
  | zero => exact h.zero
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c _ _ h => exact h.smul c

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem SphAt.finite_center (h : SphAt A C ι v B z f) (ha : At A C ι v) :
    ∀ x ∈ C.oneCenter v, ∀ g ∈ centralOrbit f,
      ∃ Y : Submodule ℂ (C.Ad → ℂ), FiniteDimensional ℂ Y ∧
        g ∈ Y ∧ ∀ y ∈ Y, tr x y ∈ Y := by
  rintro _ ⟨t,ht,rfl⟩ g hg
  obtain ⟨Y,hY,hg',hs⟩ := (h.central_orbit hg).locally_finite ha (reps_center _ ht)
  refine ⟨Y,hY,hg',fun y hy => ?_⟩
  have he := (hs y hy).2
  rw [op,Finset.sum_singleton] at he
  exact he

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Sites.left_cyc (hl : ∀ q, C.rat A q → ∀ x, f (q*x) = f x)
    {g : C.Ad → ℂ} (hg : g ∈ cyc f) : ∀ q, C.rat A q → ∀ x, g (q*x) = g x := by
  intro q hq x
  induction hg using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y,rfl⟩ := h
    exact (congrArg f (mul_assoc q x y)).trans (hl _ hq _)
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => exact congrArg₂ (·+·) h₁ h₂
  | smul c _ _ h => exact congrArg (c * ·) h

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem SmallModCenter.local_cover (h : SmallModCenter A C) (v : Place F)
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hl : ∀ q, C.rat A q → ∀ x, f (q*x) = f x) (hf : C.cusp A f) :
    ∀ J : Subgroup C.Ad, IsOpen (J : Set C.Ad) →
      ∃ T : Finset C.Ad, ∀ y ∈ cyc f, (∀ j ∈ J, tr j y = y) →
        ∀ x, y x ≠ 0 → ∃ q ∈ C.rational A, ∃ z ∈ C.oneCenter v, ∃ t ∈ T, ∃ j ∈ J,
          x=q*z*t*j := by
  intro J ho
  obtain ⟨T,hT⟩ := h v J ho
  refine ⟨T,fun y hy hj x hx => ?_⟩
  obtain ⟨q,hq,z,hz,t,ht,j,hj,e⟩ := hT y (Sites.left_cyc hl hy) hj (hf.cyc p hy) x hx
  exact ⟨q,hq,mulSingle C.K v z,⟨z,hz,rfl⟩,t,ht,j,hj,e⟩

end
end DualSupport
end

section
namespace DualSupport.Cusp
noncomputable section
open DuSat
open scoped Classical

variable {G H I : Type} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [CompactSpace H]

theorem finite_orbit (e : H →* G) (he : Continuous e) (x : G → ℂ)
    (hs : IsLocallyConstant (fun a => tr a x)) [Finite I] (b : I → G) :
    (Set.range fun h : H => fun i : I => tr (e h) (tr (b i) x)).Finite := by
  let o := fun (i : I) (h : H) => tr (e h) (tr (b i) x)
  have hfin (i : I) : (Set.range (o i)).Finite := by
    have hs' : IsLocallyConstant (fun a => tr a (tr (b i) x)) :=
      EisRep.smooth_span hs (EisRep.tr_mem x (b i))
    exact (hs'.comp_continuous he).range_finite
  let _ : ∀ i : I, Finite (Set.range (o i)) := fun i => (hfin i).to_subtype
  let proj := fun t : ∀ i, Set.range (o i) => fun i => (t i).val
  exact (Set.finite_range proj).subset (by
    rintro _ ⟨h,rfl⟩
    exact ⟨fun i => ⟨o i h,Set.mem_range_self h⟩,rfl⟩)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [CompactSpace H] in
theorem orbit_avg (e : H →* G) (x : G → ℂ) (b : I → G)
    (T : Finset (I → G → ℂ))
    (he : ∀ t, t ∈ T ↔ ∃ h : H, t = fun i => tr (e h) (tr (b i) x)) (i : I) (h : H) :
    tr (e h) (∑ t ∈ T, t i) = ∑ t ∈ T, t i := by
  let P := fun (a : H) (t : I → G → ℂ) => fun j => tr (e a) (t j)
  have stable (a : H) (t) (ht : t ∈ T) : P a t ∈ T := by
    obtain ⟨u,rfl⟩ := (he t).mp ht
    apply (he _).mpr
    exact ⟨a*u,funext fun j => by simp only [P,right_mul,map_mul,mul_assoc]⟩
  change right (e h) (∑ t ∈ T, t i) = _
  rw [map_sum]
  refine Finset.sum_nbij' (P h) (P h⁻¹) (stable h) (stable _) ?_ ?_ (fun _ _ => rfl)
  · intro t _
    funext j
    simp only [P,right_mul,←map_mul,inv_mul_cancel,map_one]
    exact EisRep.tr_one _
  · intro t _
    funext j
    simp only [P,right_mul,←map_mul,mul_inv_cancel,map_one]
    exact EisRep.tr_one _

/-- A nonzero fixed class in a cyclic quotient can be detected by averaging
a single translated generator. Use the finite orbit of a whole tuple so
that each term receives exactly the same averaging weights. -/
theorem orbit_lift (e : H →* G) (he : Continuous e) (x : G → ℂ)
    (hs : IsLocallyConstant (fun a => tr a x)) (N : Submodule ℂ (G → ℂ))
    (u : G → ℂ) (hu : u ∈ cyc x) (h0 : u ∉ N) (hfix : ∀ h, tr (e h) u-u ∈ N) :
    ∃ b : G, ∃ y ∈ Submodule.span ℂ (Set.range fun h : H => tr (e h) (tr b x)),
      y ∉ N ∧ ∀ h : H, tr (e h) y = y := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  let I := ↥c.support
  let b : I → G := Subtype.val
  have hu' : ∑ i : I, c (b i) • tr (b i) x = u := by
    rw [Finsupp.sum,←Finset.sum_attach] at hc
    exact hc
  let T := (finite_orbit e he x hs b).toFinset
  have ht (t) : t ∈ T ↔ ∃ h : H, t = fun i => tr (e h) (tr (b i) x) := by
    rw [Set.Finite.mem_toFinset]
    exact exists_congr fun _ => eq_comm
  have ht0 : T.Nonempty := ⟨_,(ht _).mpr ⟨1,rfl⟩⟩
  let v := fun i : I => ∑ t ∈ T, t i
  have avg : (∑ i : I, c (b i) • v i) - T.card • u ∈ N := by
    simp only [v,Finset.smul_sum]
    rw [Finset.sum_comm,← Finset.sum_const,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro t h
    obtain ⟨a,rfl⟩ := (ht t).mp h
    have h' := hfix a
    change right (e a) u - u ∈ N at h'
    nth_rw 1 [←hu'] at h'
    rw [map_sum] at h'
    simp only [map_smul] at h'
    exact h'
  have ex : ∃ i, v i ∉ N := by
    by_contra! hv
    have hsum := N.sum_mem (t := Finset.univ) (fun i _ => N.smul_mem (c (b i)) (hv i))
    have hmul : T.card • u ∈ N := by simpa only [sub_sub_cancel] using N.sub_mem hsum avg
    have e' : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht0.card_ne_zero
    rw [←Nat.cast_smul_eq_nsmul ℂ] at hmul
    exact h0 ((N.smul_mem_iff e').mp hmul)
  obtain ⟨i,hi⟩ := ex
  refine ⟨b i,v i,Submodule.sum_mem _ ?_,hi,orbit_avg e x b T ht i⟩
  intro t h
  obtain ⟨a,rfl⟩ := (ht t).mp h
  exact Submodule.subset_span ⟨a,rfl⟩

end
end DualSupport.Cusp
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData Filter TopologicalSpace
open DuSat RestrictedProduct
open scoped Classical

variable {F : Type} [Field F] {n r : ℕ} {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {C : Sites V n} {v : Place F} {f x : C.Ad → ℂ}
    {N : Submodule ℂ (C.Ad → ℂ)} {U : Set (Place F)}

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
def Sites.Kfixed (C : Sites V n) (v : Place F) (f : C.Ad → ℂ) : Prop :=
  ∀ b ∈ C.K v, tr (mulSingle C.K v b) f = f

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Sites.single_comm {a : C.Ad} (h : a v = 1) (b : C.H v) :
    a * mulSingle C.K v b = mulSingle C.K v b * a := by
  apply RestrictedProduct.ext
  intro w
  change a w * mulSingle C.K v b w = mulSingle C.K v b w * a w
  by_cases hw : w = v
  · subst w
    rw [h,mul_one,one_mul]
  rw [mulSingle_eq_of_ne C.K _ hw,mul_one,one_mul]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Sites.Kfixed.translate (h : C.Kfixed v f) {a : C.Ad} (ha : a v = 1) :
    C.Kfixed v (tr a f) := by
  intro b hb
  rw [right_mul,←Sites.single_comm ha,←right_mul,h b hb]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Auto.liftOne [IsTopologicalGroup C.Ad] (h : Auto A C f N)
    (hK : IsCompact (C.K v : Set (C.H v))) (hv : v ∈ C.good A f N)
    (hx : x ∈ cyc f) (hx0 : x ∉ N) :
    ∃ y ∈ cyc f, y ∉ N ∧ C.Kfixed v y ∧
      ∀ w : Place F, C.Kfixed w x → C.Kfixed w y := by
  let e : C.K v →* C.Ad := (mulSingleMonoidHom C.K v).comp (C.K v).subtype
  let _ : CompactSpace (C.K v) := isCompact_iff_compactSpace.mp hK
  have he : Continuous e := EisRep.continuous_single_box C.K v
  obtain ⟨z,hz,hz0,hzv⟩ := hv.2.2
  rw [←(h.irred x hx).2 hx0] at hz
  obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp hz
  have hu0 : u ∉ N := fun hu => hz0 (N.add_mem hu ht)
  have hu' (a : C.K v) : tr (e a) u - u ∈ N := by
    have h1 : tr (e a) (u+t) - (u+t) ∈ N := hzv a.val a.property
    change (tr (e a) u + tr (e a) t) - (u+t) ∈ N at h1
    rw [add_sub_add_comm] at h1
    exact (N.add_mem_iff_left (N.sub_mem (h.stable t ht (e a)) ht)).mp h1
  obtain ⟨b,y,hy,hy0,hfix⟩ := Cusp.orbit_lift e he x (h.irred x hx).1 N u hu hu0 hu'
  let d := mulSingle C.K v (b v) * b⁻¹
  have hd : d v = 1 := by
    change mulSingle C.K v (b v) v * (b v)⁻¹ = 1
    rw [mulSingle_eq_same,mul_inv_cancel]
  have hy' : y ∈ cyc f := by
    apply (show Submodule.span ℂ (Set.range fun a => tr (e a) (tr b x)) ≤ cyc f from ?_) hy
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact EisRep.span_stable (EisRep.span_stable hx b) (e a)
  have hv' : C.Kfixed v (tr d y) :=
    Sites.Kfixed.translate (fun a ha => hfix ⟨a,ha⟩) hd
  refine ⟨tr d y,EisRep.span_stable hy' d,?_,hv',?_⟩
  · intro hdy
    have h1 := h.stable _ hdy d⁻¹
    rw [right_mul,inv_mul_cancel,show tr (1 : C.Ad) y = y from EisRep.tr_one y] at h1
    exact hy0 h1
  intro w hw
  by_cases hwv : w = v
  · subst w; exact hv'
  clear hy0 hfix hy' hv'
  induction hy using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨a,rfl⟩ := hm
    rw [right_mul,right_mul,mul_assoc d]
    apply hw.translate
    change (mulSingle C.K v (b v) w * (b w)⁻¹) * (mulSingle C.K v a.val w * b w) = 1
    rw [mulSingle_eq_of_ne C.K _ hwv,mulSingle_eq_of_ne C.K _ hwv,
      one_mul,one_mul,inv_mul_cancel]
  | zero => exact fun _ _ => rfl
  | add _ _ _ _ h1 h2 => exact fun c hc => congrArg₂ (·+·) (h1 c hc) (h2 c hc)
  | smul a _ _ h1 => exact fun c hc => congrArg (a • ·) (h1 c hc)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem Auto.commonLevel [IsTopologicalGroup C.Ad] (h : Auto A C f N)
    (hK : ∀ v, IsCompact (C.K v : Set (C.H v))) (hu : U ⊆ C.good A f N) :
    ∃ y ∈ cyc f, y ∉ N ∧ ∀ v ∈ U, C.Kfixed v y := by
  have hs : IsLocallyConstant (fun a => tr a f) := (h.irred f (EisRep.mem_span f)).1
  have he : ∀ᶠ v in cofinite, C.Kfixed v f :=
    EisRep.single_mem_eventually C.K (EisRep.stabilizer f) (hs.isOpen_fiber f)
  have fin : {v | v ∈ U ∧ ¬ C.Kfixed v f}.Finite :=
    (show {v | ¬ C.Kfixed v f}.Finite from he).subset (fun _ h => h.2)
  have main (S : Finset (Place F)) (hS : ∀ v ∈ S, v ∈ U) :
      ∃ y ∈ cyc f, y ∉ N ∧ ∀ v, v ∈ S ∨ C.Kfixed v f → C.Kfixed v y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f,EisRep.mem_span f,h.nonzero,fun v hv => by simpa using hv⟩
    | @insert v S _ ih =>
      obtain ⟨x,hx,hx0,hx'⟩ := ih (fun w hw => hS w (Finset.mem_insert_of_mem hw))
      obtain ⟨y,hy,hy0,hv,hy'⟩ := h.liftOne (hK v) (hu (hS v (Finset.mem_insert_self _ _))) hx hx0
      refine ⟨y,hy,hy0,fun w hw => ?_⟩
      rcases hw with hw|hw
      · rcases Finset.mem_insert.mp hw with rfl|hw
        · exact hv
        exact hy' _ (hx' _ (Or.inl hw))
      exact hy' _ (hx' _ (Or.inr hw))
  obtain ⟨y,hy,hy0,hf⟩ := main fin.toFinset
    (fun v hv => ((fin.mem_toFinset).mp hv).1)
  refine ⟨y,hy,hy0,fun v hv => hf v ?_⟩
  exact or_iff_not_imp_left.mpr fun h => by_contra fun p => h (fin.mem_toFinset.mpr ⟨hv,p⟩)

end
end DualSupport
end

section
namespace DualSupport.Cusp
noncomputable section
open scoped Classical

variable {I V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

set_option maxHeartbeats 950000 in
/-- A simultaneous eigencharacter of a nonzero quotient of a finite
dimensional commuting family also appears on a nonzero vector. -/
theorem joint_kernel (D : I → Module.End ℂ V)
    (hc : ∀ i j, Commute (D i) (D j)) (N : Submodule ℂ V)
    (hne : ∃ x : V, x ∉ N) (hN : ∀ i x, D i x ∈ N) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, D i x = 0 := by
  let A (i : I) := (D i).maxGenEigenspace 0
  let B (i : I) := ⨅ n : ℕ, LinearMap.range (D i ^ n)
  have fit (i : I) : IsCompl (A i) (B i) := by
    have he : A i = ⨆ n : ℕ, LinearMap.ker (D i ^ n) := by
      simp [A, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat]
    rw [he]
    exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow _
  have ha (i : I) (x : V) : x ∈ A i ↔ ∃ n : ℕ, (D i ^ n) x = 0 := by
    simp only [A,Module.End.mem_maxGenEigenspace,zero_smul,sub_zero]
  have cm (i j : I) (m n : ℕ) (x : V) :
      (D i ^ m) ((D j ^ n) x) = (D j ^ n) ((D i ^ m) x) :=
    LinearMap.congr_fun (((hc i j).pow_left m).pow_right n).eq x
  have step (S : Finset I) : ∃ x ∉ N, ∀ i ∈ S, x ∈ A i := by
    induction S using Finset.induction_on with
    | empty => obtain ⟨x,hx⟩ := hne; exact ⟨x,hx,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨x,hx,hs⟩ := ih
      obtain ⟨a,ha',b,hb,rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ A i ⊔ B i by rw [(fit i).sup_eq_top]; trivial)
      have hb' : b ∈ N := by
        have h := (Submodule.mem_iInf (fun n : ℕ => LinearMap.range (D i ^ n))).mp hb 1
        rw [pow_one] at h
        obtain ⟨y,rfl⟩ := h
        exact hN _ _
      refine ⟨a,fun h => hx (N.add_mem h hb'),fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ha'
      obtain ⟨n,hn⟩ := (ha j _).mp (hs j hj)
      refine (ha j a).mpr ⟨n,Submodule.disjoint_def.mp (fit i).disjoint _ ?_ ?_⟩
      · obtain ⟨m,hm⟩ := (ha i a).mp ha'
        exact (ha i _).mpr ⟨m,by rw [cm,hm,map_zero]⟩
      rw [map_add,add_eq_zero_iff_eq_neg] at hn
      rw [hn]
      apply Submodule.neg_mem
      apply (Submodule.mem_iInf _).mpr
      intro m
      obtain ⟨c,hc'⟩ := (Submodule.mem_iInf (fun n : ℕ => LinearMap.range (D i ^ n))).mp hb m
      exact ⟨(D j ^ n) c,by rw [cm,hc']⟩
  obtain ⟨S,hs⟩ := Finset.exists_inf_le (fun i => LinearMap.ker (D i))
  obtain ⟨x,hx,hA⟩ := step S
  have reduce (T : Finset I) (ht : T ⊆ S) :
      ∃ y : V, y ≠ 0 ∧ (∀ i ∈ S, y ∈ A i) ∧ ∀ i ∈ T, D i y = 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨x,fun e => hx (e.symm ▸ N.zero_mem),hA,by simp⟩
    | @insert i T _ ih =>
      obtain ⟨y,hy,hyA,hT⟩ := ih ((Finset.subset_insert _ _).trans ht)
      obtain ⟨n,hn⟩ := (ha i y).mp (hyA i (ht (Finset.mem_insert_self _ _)))
      let P := fun k : ℕ => (D i ^ k) y = 0
      have hp : ∃ k, P k := ⟨n,hn⟩
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (show Nat.find hp ≠ 0 from fun h => hy (by
          have he := Nat.find_spec hp
          simpa [P,h] using he))
      have hky : (D i ^ k) y ≠ 0 := Nat.find_min hp (by omega)
      refine ⟨_,hky,?_,?_⟩
      · intro j hj
        obtain ⟨m,hm⟩ := (ha j y).mp (hyA j hj)
        exact (ha j _).mpr ⟨m,by rw [cm,hm,map_zero]⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have he := Nat.find_spec hp
        simpa only [P,hk,pow_succ',mul_apply_eq_comp] using he
      exact (LinearMap.congr_fun ((hc j i).pow_right k).eq y).trans
        (by rw [mul_apply_eq_comp,hT _ hj,map_zero])
  obtain ⟨y,hy,_,h⟩ := reduce S (by rfl)
  exact ⟨y,hy,fun i => LinearMap.mem_ker.mp
    (hs i (Submodule.mem_finsetInf.mpr (fun j hj => LinearMap.mem_ker.mpr (h j hj))))⟩

end
end DualSupport.Cusp
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData Filter TopologicalSpace
open DuSat RestrictedProduct
open SatakeSection (Reps)
open scoped Classical

variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {C : Sites V n} {ι : k ≃+* ℂ} {v w : Place F}
    {f x : C.Ad → ℂ} {N : Submodule ℂ (C.Ad → ℂ)} {U : Set (Place F)}
    {b : C.H v} {R : Finset (C.H v)}

namespace Cusp

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma tr_op {a : C.Ad} (ha : a v = 1) (R : Finset (C.H v)) (g : C.Ad → ℂ) :
    tr a (op C v R g) = op C v R (tr a g) := by
  change right a (op C v R g) = _
  rw [op,map_sum,op]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change tr a (tr _ _) = _
  rw [right_mul,right_mul,Sites.single_comm ha]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma commute_same (h : At A C ι v) (hf : C.Kfixed v f)
    (hr : Reps (C.K v) b R) {c : C.H v} {S : Finset (C.H v)}
    (hs : Reps (C.K v) c S) :
    op C v R (op C v S f) = op C v S (op C v R f) := by
  obtain ⟨l,hl⟩ := h.family.interpolate (tr_stable hf)
  change ∀ b R, Reps (C.K v) b R → l (trans A C ι v b) = op C v R f at hl
  rw [←hl c S hs,←hl b R hr,←action h hf hl hr (trans_mem _ _ _ _ _),
    ←action h hf hl hs (trans_mem _ _ _ _ _),mul_comm]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma commute_diff (h : v ≠ w) (R : Finset (C.H v)) (S : Finset (C.H w)) (f : C.Ad → ℂ) :
    op C v R (op C w S f) = op C w S (op C v R f) := by
  let y (t : C.H v) := tr (mulSingle C.K v t) f
  calc
    _ = ∑ t ∈ R, opL C w S (y t) := by
      unfold op
      refine Finset.sum_congr rfl fun t _ => ?_
      exact (tr_op (C:=C) (v:=w) (a:=mulSingle C.K v t)
        (mulSingle_eq_of_ne C.K t h.symm) S f).trans (opL_apply C w S (y t)).symm
    _ = opL C w S (op C v R f) := (map_sum (opL C w S) y R).symm
    _ = _ := opL_apply _ _ _ _

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma op_preserves_J (hf : C.Kfixed v f) (hr : Reps (C.K v) b R)
    (a : C.Ad) (ha : a v ∈ C.K v) (hfix : tr a f = f) :
    tr a (op C v R f) = op C v R f := by
  let u := mulSingle C.K v (a v)
  let t := u⁻¹*a
  have ht : t v = 1 := by
    change (mulSingle C.K v (a v) v)⁻¹ * a v = 1
    rw [mulSingle_eq_same,inv_mul_cancel]
  have htf : tr t f = f := by
    rw [show t = u⁻¹*a from rfl,←right_mul,hfix]
    rw [show u⁻¹ = mulSingle C.K v (a v)⁻¹ from (mulSingle_inv C.K _ _).symm]
    exact hf _ ((C.K v).inv_mem ha)
  rw [show a = u*t from (mul_inv_cancel_left _ _).symm,←right_mul,tr_op ht,htf]
  exact op_fix hf hr _ ha

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
def Level (C : Sites V n) (U : Set (Place F)) (J : Subgroup C.Ad)
    (f : C.Ad → ℂ) : Submodule ℂ (C.Ad → ℂ) :=
  { carrier := {g | g ∈ cyc f ∧ (∀ j ∈ J, tr j g = g) ∧ ∀ v ∈ U, C.Kfixed v g}
    zero_mem' := ⟨(cyc f).zero_mem,fun _ _ => rfl,fun _ _ _ _ => rfl⟩, add_mem' {_ _} hx hy :=
    ⟨(cyc f).add_mem hx.1 hy.1,
      fun j hj => congrArg₂ (·+·) (hx.2.1 j hj) (hy.2.1 j hj),
      fun v hv t ht => congrArg₂ (·+·) (hx.2.2 v hv t ht) (hy.2.2 v hv t ht)⟩
    smul_mem' c _ hx :=
    ⟨(cyc f).smul_mem _ hx.1,fun j hj => congrArg (c • ·) (hx.2.1 j hj),
      fun v hv t ht => congrArg (c • ·) (hx.2.2 v hv t ht)⟩ }

structure Test (C : Sites V n) (U : Set (Place F)) where
  v : Place F
  good : v ∈ U
  b : C.H v
  R : Finset (C.H v)
  reps : Reps (C.K v) b R

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
def Test.run (s : Test C U) := opL C s.v s.R

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
def Test.atZ (s : Test C U) (A : Data F n r) (ι : k ≃+* ℂ) (z : Place F → Z k r) : ℂ :=
  trans A C ι s.v s.b (z s.v)

variable {J : Subgroup C.Ad}
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma Test.level (s : Test C U) (hJ : ∀ j ∈ J, ∀ v, j v ∈ C.K v)
    (hx : x ∈ Level C U J f) : s.run x ∈ Level C U J f := by
  rw [Test.run,opL_apply]
  have hf := hx.2.2 s.v s.good
  refine ⟨Submodule.sum_mem _ (fun g _ => EisRep.span_stable hx.1 _),
    fun j hj => op_preserves_J hf s.reps j (hJ j hj s.v) (hx.2.1 j hj),?_⟩
  intro w hw
  by_cases h : w = s.v
  · subst w; exact op_fix hf s.reps
  intro a ha
  rw [tr_op (C:=C) (v:=s.v) (a:=mulSingle C.K w a) (mulSingle_eq_of_ne C.K a (Ne.symm h)),hx.2.2 w hw a ha]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma Test.comm (h : ∀ v ∈ U, At A C ι v) (s t : Test C U)
    (hx : x ∈ Level C U J f) : s.run (t.run x) = t.run (s.run x) := by
  obtain ⟨v,hv,b,R,hr⟩ := s
  obtain ⟨w,hw,c,S,hs⟩ := t
  simp only [Test.run,opL_apply]
  by_cases e : v = w
  · subst w
    exact commute_same (h v hv) (hx.2.2 v hv) hr hs
  exact commute_diff e R S x

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma Test.quotient {z : Place F → Z k r} (h : ∀ v ∈ U, At A C ι v)
    (hs : ∀ v ∈ U, C.sat A ι f N v (z v)) (s : Test C U)
    (hx : x ∈ Level C U J f) : s.run x - s.atZ A ι z • x ∈ N := by
  have ha := h s.v s.good
  obtain ⟨_,φ,hφ,hb⟩ := (hs s.v s.good).2 _ ha.uniform
  have hf : C.fixed s.v N x := by
    intro a ha
    rw [hx.2.2 s.v s.good a ha,sub_self]
    exact N.zero_mem
  have e := (hb s.b).2 s.R s.reps x hx.1 hf
  rw [ha.congr (z:=z s.v) hφ s.b s.R s.reps] at e
  rw [Test.run,opL_apply]
  exact e

end Cusp
end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData Filter TopologicalSpace
open DuSat Cusp RestrictedProduct
open scoped Classical

variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {C : Sites V n} {ι : k ≃+* ℂ} {f x : C.Ad → ℂ}
    {N : Submodule ℂ (C.Ad → ℂ)} {U : Set (Place F)}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

namespace Cusp

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1500000 in
def nativeLevel (C : Sites V n) : Subgroup C.Ad where
  carrier := {x | ∀ v, x v ∈ C.K v}
  one_mem' := fun v => (C.K v).one_mem
  mul_mem' := fun hx hy v => (C.K v).mul_mem (hx v) (hy v)
  inv_mem' := fun hx v => (C.K v).inv_mem (hx v)

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1500000 in
theorem joint_at_level {J : Subgroup C.Ad} (hJ : ∀ j ∈ J, ∀ v, j v ∈ C.K v)
    (ha : ∀ v ∈ U, At A C ι v) {z : Place F → Z k r}
    (hs : ∀ v ∈ U, C.sat A ι f N v (z v))
    (hx : x ∈ Level C U J f) (hx0 : x ∉ N)
    (hfin : FiniteDimensional ℂ (Level C U J f)) :
    ∃ y ∈ Level C U J f, y ≠ 0 ∧
      ∀ s : Test C U, s.run y = s.atZ A ι z • y := by
  let W := Level C U J f
  let T : Test C U → Module.End ℂ W :=
    fun s => s.run.restrict (fun _ h => s.level hJ h)
  have comm (s t : Test C U) : Commute (T s) (T t) := by
    apply LinearMap.ext
    intro y
    exact Subtype.ext (s.comm ha t y.property)
  let D := fun s => T s - s.atZ A ι z • (1 : Module.End ℂ W)
  have hc (s t) : Commute (D s) (D t) := by
    apply LinearMap.ext
    intro y
    change D s (D t y) = D t (D s y)
    have e : T s (T t y) = T t (T s y) := LinearMap.congr_fun (comm s t).eq y
    simp only [D,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
      map_sub,map_smul,smul_sub,e]
    rw [smul_comm (s.atZ A ι z) (t.atZ A ι z) y]
    abel
  obtain ⟨y,hy,he⟩ := joint_kernel D hc (N.comap W.subtype)
    ⟨⟨x,hx⟩,hx0⟩ (fun s y => s.quotient ha hs y.property)
  refine ⟨y.val,y.property,fun h => hy (Subtype.ext h),fun s => ?_⟩
  exact sub_eq_zero.mp (congrArg Subtype.val (he s))

end Cusp

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1500000 in
theorem autoActive (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [IsAlgClosed k] (ι : k ≃+* ℂ)
    (hp : Pinned A u τ L) (hc : Valid A C) (h : Auto A C f N)
    {z : Place F → Z k r} (_hU : Uᶜ.Finite)
    (hs : ∀ v ∈ U, v ∈ C.good A f N ∧ C.sat A ι f N v (z v)) :
    ∃ g, Active A C ι U (alg A C ι) z g := by
  have ho : ∀ v, IsOpen (C.K v : Set (C.H v)) := fun v => (hc.topology p hp v).2.1
  let _ : Fact (∀ v, IsOpen (C.K v : Set (C.H v))) := ⟨ho⟩
  let _ : IsTopologicalGroup C.Ad := inferInstance
  obtain ⟨x,hx,hx0,hK⟩ := h.commonLevel (fun v => (hc.topology p hp v).2.2)
    (show U ⊆ C.good A f N from fun v hv => (hs v hv).1)
  let J := EisRep.stabilizer x ⊓ nativeLevel C
  have hJ : IsOpen (J : Set C.Ad) :=
    ((h.irred _ hx).1.isOpen_fiber x).inter (RestrictedProduct.isOpen_forall_mem ho)
  obtain ⟨Y,hfin,hY⟩ := h.adm J hJ
  have hfin' : FiniteDimensional ℂ (Level C U J f) :=
    Submodule.finiteDimensional_of_le (show Level C U J f ≤ Y from
      fun _ h => hY _ h.1 h.2.1)
  have ha (v) (hv : v ∈ U) : At A C ι v :=
    at_of p ι hp hc (hs v hv).1.1 (hs v hv).1.2.1
  obtain ⟨y,hy,hy0,he⟩ := joint_at_level (J:=J) (x:=x) (fun j hj => hj.2)
    ha (fun v hv => (hs v hv).2) ⟨hx,fun _ h => h.1,hK⟩ hx0 hfin'
  refine ⟨y,hy0,Sites.left_cyc h.left hy.1,(h.irred _ hy.1).1,fun v hv => ?_⟩
  refine SphAt.initial (ha v hv) (hs v hv).1.1 (hs v hv).1.2.1 (hy.2.2 v hv)
    fun b R hR => ?_
  rw [←opL_apply]
  exact he ⟨v,hv,b,R,hR⟩

end
end DualSupport
end
