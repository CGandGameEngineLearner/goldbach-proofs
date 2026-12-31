import Conjectures.LanglandsBridges.Assembly.CentralTransfer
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

theorem standardTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G H D : Type} [Group G] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [T2Space H] [TopologicalSpace D] [DiscreteTopology D]
    (d : W k F →* D) (hd : Continuous d)
    (α : D →* MulAut G) (β : D →* MulAut H)
    [TopologicalSpace β.range] [DiscreteTopology β.range]
    (r : SemidirectProduct G (W k F) (α.comp d) →* SemidirectProduct H (W k F) (β.comp d))
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    (S : Set (Point F k)) (hS : (Sᶜ).Finite)
    (s : W k F →* SemidirectProduct G (W k F) (α.comp d))
    (hs : ∀ w, (s w).right = w)
    (hu : ∀ v ∈ S, ∀ i ∈ inertiaAt k F v, (s i).left = 1)
    (hcont : Continuous fun w => (r (s w)).left)
    (X : LiuJordan.Realization (SemidirectProduct G D α))
    (Y : LiuJordan.Realization (ImageGroup β))
    (hy : Continuous fun h : H => (Y.ι (SemidirectProduct.inl h)).val) :
    let ss := fun z => (X.part (fromWeil α d z)).left
    let tt := Y.part
    let p := (projection β).comp (fromWeil β d)
    let ρ := (p.comp r).comp s
    let U := inputPlaces k F (α.comp d) (β.comp d) r S
    let V := goodFor k F S ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    (∃ P : Fin Y.n → Fin Y.n → Poly X.n, ∀ x : SemidirectProduct G D α, ∀ i j,
      (Y.ι (p (r ⟨x.left,1⟩))).val i j = eval (X.ι x) (P i j)) →
    (∀ w, Semi (Y.ι (p (r ⟨1,w⟩)))) →
    (∃ P : Poly Y.n, ∀ x : ImageGroup β, eval (Y.ι x) P = if x.right = 1 then 1 else 0) →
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
      ∀ C : DominantChamber Y, Function.Surjective d →
      ∃ P : StandardPosition T.M, P.b ∈ C.dom ∧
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
      AdelicRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places := by
  classical
  intro ss tt p ρ U V t reg hsemi hcomp
  obtain ⟨T,ha,hb,hinf,hfin,hsub,hρ,hcontT,hdesc,hur,hss,hmain⟩ :=
    centralTransfer k F full d hd α β r hr hc S hS s hs hu hcont X Y hy reg hsemi hcomp
  refine ⟨T,ha,hb,hinf,hfin,hsub,hρ,hcontT,hdesc,hur,hss,?_⟩
  intro C hd'
  let _ : Finite β.range := Finite.of_surjective β.rangeRestrict (by
    rintro ⟨x,y,rfl⟩; exact ⟨y,rfl⟩)
  have hright (w) : (ρ w).right = β.rangeRestrict (d w) := by
    change β.rangeRestrict (d (r (s w)).right) = _
    rw [hr,hs]
  have hsur : ∀ δ : β.range, ∃ w, (ρ w).right = δ := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨w,rfl⟩ := hd' x
    exact ⟨w,hright w⟩
  obtain ⟨g,b,dom,fix,mem,_,stab⟩ := standardize T C hsur
  let P : StandardPosition T.M := ⟨g,b,fix,mem,stab⟩
  let τ := P.iso.toMonoidHom.comp T.parameter
  have hker : τ.ker = ρ.ker := by
    rw [← T.exactKernel]
    ext w
    change P.iso (T.parameter w) = 1 ↔ T.parameter w = 1
    rw [← map_one P.iso,P.iso.injective.eq_iff]
  refine ⟨P,dom,τ,hker,?_,?_,?_⟩
  · intro w
    refine ⟨hright w,?_⟩
    change P.g * (ρ w).left * ((ρ w).right.val P.g)⁻¹ = _
    rw [hright]; rfl
  · intro v hv
    rw [hker,← T.exactKernel]
    exact hur v hv
  · intro Rmap fr Groups _ _ _ _ K Λ Ω _ _ _ model
    exact hmain Groups K Λ Ω (fun i => (model i).toLevi)
#print axioms standardTransfer
end DanusWeil.Places
