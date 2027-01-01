import Conjectures.LanglandsBridges.BridgeV1SatakeConvolutionGenerators
import Conjectures.LanglandsBridges.Assembly.GeneratedInput
import Conjectures.LanglandsBridges.Assembly.BlockSatake
import Conjectures.LanglandsBridges.Assembly.SourceDetect
import Conjectures.LanglandsBridges.Assembly.SourceScalar
import Conjectures.LanglandsBridges.Assembly.Core.SourceClass
import Conjectures.LanglandsBridges.Assembly.Core.LeviPacket
import Conjectures.LanglandsBridges.Assembly.BruhatTransfer
open LiuSynthesis LiuAssembly Conjectures.LanglandsBridges
open V1Assembly LiuInput LiuJordan
open scoped Classical
open LiuJordan
open LiuInput
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
attribute [local instance] productTopology
set_option maxHeartbeats 9500000
set_option Elab.async false

open scoped Matrix.Norms.Operator

theorem generatorTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G H D : Type} [Group G] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [T2Space H] [TopologicalSpace D] [DiscreteTopology D]
    (d : W k F →* D) (hd : Continuous d)
    (α : D →* MulAut G) (β : D →* MulAut H)
    [TopologicalSpace β.range] [DiscreteTopology β.range]
    (r : SemidirectProduct G (W k F) (α.comp d) →* SemidirectProduct H (W k F) (β.comp d))
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    (R : Set (Point F k)) (h₂ : (Rᶜ).Finite)
    (G₁ : Point F k → Type) [∀ v, Group (G₁ v)] (K₁ : ∀ v, Subgroup (G₁ v))
    [∀ v, TopologicalSpace (G₁ v)] [∀ v, IsTopologicalGroup (G₁ v)]
    [Fact (∀ v, IsOpen (K₁ v : Set (G₁ v)))] [DecidableEq (Point F k)]
    (hk : ∀ v, IsCompact (K₁ v : Set (G₁ v)))
    {E₁ X₁ : Type} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup X₁] [Module ℂ X₁]
    (ρ₁ : Representation ℂ (Adeles G₁ K₁) E₁) (π₁ : Representation ℂ (Adeles G₁ K₁) X₁)
    (hocc : Occurs ρ₁ π₁) (hsim : CyclicSimple π₁) (x₁ : X₁) (hx₁ : x₁ ≠ 0)
    (D₁ : SourceExpansion ρ₁) :
    let S := sourcePlaces G₁ K₁ π₁ ∩ R
    let U := inputPlaces k F (α.comp d) (β.comp d) r S
    (Sᶜ).Finite ∧ ∃ (p₁ : Fin D₁.n) (i₁ : D₁.J p₁), Occurs (D₁.τ p₁ i₁) π₁ ∧
    (LocalPK G₁ K₁ (D₁.P p₁) U →
    ∃ (x : X₁) (u : D₁.C p₁ i₁), x ≠ 0 ∧ u ≠ 0 ∧
      (∀ a ∈ level G₁ K₁ U, π₁ a x = x) ∧
      (∀ r : D₁.P p₁, r.val ∈ level G₁ K₁ U → D₁.σ p₁ i₁ (D₁.m p₁ r) u = u) ∧
    ∀
    (packet : LeviPacket (α.comp d))
    (_unr : ∀ v ∈ U, ∀ i ∈ inertiaAt k F v, packet.res i = 1 ∧ (packet.j ⟨1,i⟩).left = 1),
    Nonempty packet.Label ∧ ∀ label : packet.Label, let B₁ := packet.data label
    ∀
    (X : LiuJordan.Realization (SemidirectProduct G D α))
    (Y : LiuJordan.Realization (ImageGroup β))
    (_hy : Continuous fun h : H => (Y.ι (SemidirectProduct.inl h)).val),
    let s := B₁.source (deg k F) (Fintype.card k : ℝ)
    let ss := fun z => (X.part (fromWeil α d z)).left
    let tt := Y.part
    let p := (projection β).comp (fromWeil β d)
    let ρ := (p.comp r).comp s
    let V := goodFor k F U ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    ((Continuous fun w => (r (s w)).left) ∨
      (Continuous packet.res ∧
       letI : TopologicalSpace packet.J := TopologicalSpace.induced packet.spectrum.r inferInstance
       Continuous fun z : W k F × packet.J =>
         (r (packet.localValue (deg k F) (Fintype.card k : ℝ) z.1 z.2)).left)) →
    (∃ P : Fin Y.n → Fin Y.n → Poly X.n, ∀ x : SemidirectProduct G D α, ∀ i j,
      (Y.ι (p (r ⟨x.left,1⟩))).val i j = eval (X.ι x) (P i j)) →
    (∀ w, Semi (Y.ι (p (r ⟨1,w⟩)))) →
    (∃ P : Poly Y.n, ∀ x : ImageGroup β, eval (Y.ι x) P = if x.right = 1 then 1 else 0) →
    ∀ (test : ∀ v : U, G₁ v.val → G → ℂ) (cl : U → G),
    let src := fun v : U => ss (s (standardLift k F v.val).geometric)
    (∀ v : U, SourceClass π₁ hk v.val (test v) (cl v)) →
    (∀ v : U, ∀ u : D₁.C p₁ i₁,
      (∀ r : D₁.P p₁, r.val ∈ level G₁ K₁ U → D₁.σ p₁ i₁ (D₁.m p₁ r) u = u) →
      (ExcursionSatakeInput packet (standardLift k F v.val).geometric (G₁ v.val) (D₁.C p₁ i₁)
        ((D₁.P p₁).comap (RestrictedProduct.mulSingleMonoidHom K₁ v.val))
        (K₁ v.val) u (fun y =>
          let z : D₁.P p₁ := ⟨RestrictedProduct.mulSingle K₁ v.val y.val,y.property⟩
          Complex.exp ((D₁.realization p₁ i₁).height z) • D₁.σ p₁ i₁ (D₁.m p₁ z) u)
        (fun a j => test v a (ss (packet.localValue (deg k F) (Fintype.card k : ℝ)
          (standardLift k F v.val).geometric j))) ∨
       (GeneratedInput packet (standardLift k F v.val).geometric (G₁ v.val) (D₁.C p₁ i₁)
        ((D₁.P p₁).comap (RestrictedProduct.mulSingleMonoidHom K₁ v.val))
        (K₁ v.val) u (fun y =>
          let z : D₁.P p₁ := ⟨RestrictedProduct.mulSingle K₁ v.val y.val,y.property⟩
          Complex.exp ((D₁.realization p₁ i₁).height z) • D₁.σ p₁ i₁ (D₁.m p₁ z) u)
        (fun a j => test v a (ss (packet.localValue (deg k F) (Fintype.card k : ℝ)
          (standardLift k F v.val).geometric j)))))) →
    (∀ v : U, ∃ (L W₀ : Type) (_ : AddCommGroup L) (_ : Group W₀) (_ : Fintype W₀)
      (C : SourceChart (G₁ v.val) L W₀ G ((α.comp d) (standardLift k F v.val).geometric)),
      C.Represents (test v) (cl v) ∧ ∀ j : packet.J,
        j.right = packet.δ (packet.res (standardLift k F v.val).geometric) →
        C.Represents (test v) (ss (packet.localValue (deg k F) (Fintype.card k : ℝ)
          (standardLift k F v.val).geometric j))) →
    (∀ v, V1Assembly.Twisted ((α.comp d) (standardLift k F v.val).geometric) (src v) (cl v)) ∧
    ∃ T : MinimalSupport (centralFamily Y) ρ,
      (∃ a : ℂˣ →* H, AlgebraicCochar Y (SemidirectProduct.inl.comp a) ∧
        T.M = coCentral (SemidirectProduct.inl.comp a)) ∧
      (∀ b : ℂˣ →* ImageGroup β, AlgebraicCochar Y b → (∀ u, b u ∈ T.M) →
        (∀ u w, b u * ρ w = ρ w * b u) → ∀ u, ∀ x ∈ T.M, b u * x = x * b u) ∧
      U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧ Continuous ρ ∧
      Continuous T.parameter ∧
      (∃! ψ : WeilOver k F (basePlace F k '' U) →* T.M, Continuous ψ ∧
        ψ.comp (project k F (basePlace F k '' U)) = T.parameter) ∧
      (∀ v ∈ U, inertiaAt k F v ≤ T.parameter.ker) ∧
      (∀ v ∈ U, ∀ z : LiftAt k F v, (T.ss z.geometric).val = t v) ∧
      (BruhatInput Y → Function.Surjective d →
      ∃ C : DominantChamber Y, ∃ P : StandardPosition T.M, P.b ∈ C.dom ∧
      ∃ τ : W k F →* P.Target,
      τ.ker = ρ.ker ∧
      (∀ w, (τ w).right = β.rangeRestrict (d w) ∧
        (τ w).left.val = P.g * (ρ w).left * (β (d w) P.g)⁻¹) ∧
      (∀ v ∈ U, inertiaAt k F v ≤ τ.ker) ∧
      let Rmap : WeilMap G H (W k F) := ⟨α.comp d,β.comp d,r,hr⟩
      let fr := fun i : U => (standardLift k F i.val).geometric
      ∀ (Groups : Point F k → Type) [∀ i, Group (Groups i)] [∀ i, TopologicalSpace (Groups i)]
        [∀ i, IsTopologicalGroup (Groups i)] [∀ i, T2Space (Groups i)]
        (K : ∀ i, Subgroup (Groups i))
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (model : ∀ i : U, PositionModel Y T.M P (d (fr i)) (Groups i.val) (Λ i) (Ω i)),
      ∃ places : ∀ i : U, UnramifiedChart Rmap (Groups i.val) (Λ i) (Ω i),
      (∀ i, (places i).inertia = inertiaAt k F i.val ∧ (places i).fr = fr i ∧
        (places i).source = ss (s (fr i)) ∧ (places i).z = (model i).label (P.iso (T.ss (fr i))) ∧
        (places i).torus = (model i).torus ∧ (places i).poly = (model i).poly ∧
        (places i).σ = (model i).σ) ∧
      (∀ i, ∀ w : W k F, (places i).fr⁻¹ * w ∈ (places i).inertia →
        V1Assembly.Twisted (Rmap.α w) (places i).chart.source (cl i)) ∧
      AdelicRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places)) := by
  intro S U
  have hS : (Sᶜ).Finite := by
    unfold S
    rw [Set.compl_inter]
    exact (sourceCofinite G₁ K₁ x₁ hx₁ (hocc.2.1 x₁)).union h₂
  obtain ⟨p₁,i₁,occ,first⟩ := D₁.oneSupport hocc hsim hx₁ hk
  refine ⟨hS,p₁,i₁,occ,?_⟩
  intro pk
  obtain ⟨x,u,hx,hu',fx,fu,hm⟩ := first U (fun _ h => h.1.1) pk
  refine ⟨x,u,hx,hu',fx,fu,?_⟩
  intro packet unr
  refine ⟨packet.exists_label,?_⟩
  intro label B₁ X Y hy s ss tt p ρ V t hcont reg semi hcomp test cl src hc₁ ht sep
  have hcont : Continuous fun w => (r (s w)).left := by
    rcases hcont with h | ⟨hres,hval⟩
    · exact h
    let : TopologicalSpace packet.J := TopologicalSpace.induced packet.spectrum.r inferInstance
    have he : Topology.IsEmbedding packet.spectrum.r := packet.spectrum.faithful.isEmbedding_induced
    have hσ : Continuous label.σ := he.continuous_iff.mpr label.law.2.2.1
    exact hval.comp (continuous_id.prodMk (hσ.comp hres))
  have hs : ∀ w, (s w).right = w := B₁.source_over _ _
  have hu (v) (hv : v ∈ U) (i) (hi : i ∈ inertiaAt k F v) : (s i).left = 1 :=
    B₁.source_inertia _ _ i hi.1 (packet.unramified label i (unr v hv i hi).1) (unr v hv i hi).2
  have cmp (v : U) : V1Assembly.Twisted ((α.comp d) (standardLift k F v.val).geometric)
      (src v) (cl v) := by
    obtain ⟨L,W₀,_,_,_,C,hcl,hsrc⟩ := sep v
    exact compareSourceTwisted (D₁.realization p₁ i₁) hk v hx fx hm (hc₁ v)
      (sourceScalar _ hk v (test v) (src v) pk
        (fun u hu => (ht v u hu).elim
          (fun h => excursionSatake packet _ _ _ _ _ _ _ _ h label)
          (fun h => fromGenerators packet _ _ _ _ _ _ _ _ Conjectures.LanglandsBridges.BridgeV1SatakeConvolutionGenerators h label))) C hcl
      (hsrc _ (label.law.1 _))
  refine ⟨cmp,?_⟩
  let π := (Units.coeHom _).comp (Y.ι.comp (SemidirectProduct.inl : H →* ImageGroup β))
  have hi : Function.Injective π := Units.val_injective.comp
    (Y.faithful.comp SemidirectProduct.inl_injective)
  have ha : IsOpen ((α.comp d).ker : Set (W k F)) :=
    (isOpen_discrete (α.ker : Set D)).preimage hd
  have hb : IsOpen ((β.comp d).ker : Set (W k F)) :=
    (isOpen_discrete (β.ker : Set D)).preimage hd
  obtain ⟨_,hfin,_,_⟩ := all_input_places k F (α.comp d) (β.comp d) r π hy hi hr hc ha hb S hS
  have he : inputPlaces k F (α.comp d) (β.comp d) r U = U :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h,h.2⟩⟩
  have main := bruhatTransfer k F full d hd α β r hr hc U hfin s hs hu hcont X Y hy reg semi hcomp
  rw [he] at main
  obtain ⟨T,a,b,c,d',e,f,g,h,j,l,finish⟩ := main
  refine ⟨T,a,b,c,d',e,f,g,h,j,l,?_⟩
  intro bru onto
  obtain ⟨C,P,hP,τ,hτ,hτ',hτ'',rest⟩ := finish bru onto
  refine ⟨C,P,hP,τ,hτ,hτ',hτ'',?_⟩
  intro Rmap fr Groups _ _ _ _ K Λ Ω _ _ _ model
  obtain ⟨places,hplaces,realize⟩ := rest Groups K Λ Ω model
  refine ⟨places,hplaces,?_,realize⟩
  intro i w hw
  rw [(hplaces i).1,(hplaces i).2.1] at hw
  have heq : (α.comp d) (fr i) = (α.comp d) w := by
    have hh := (i.property.2 _ hw).1
    rw [map_mul,map_inv,inv_mul_eq_one] at hh
    exact hh
  change V1Assembly.Twisted ((α.comp d) w) (places i).source (cl i)
  rw [← heq,(hplaces i).2.2.1]
  exact cmp i
#print axioms generatorTransfer
end DanusWeil.Places
#print axioms Conjectures.LanglandsBridges.BridgeV1SatakeConvolutionGenerators
