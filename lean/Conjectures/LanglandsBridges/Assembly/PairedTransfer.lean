import Conjectures.LanglandsBridges.Assembly.CoalTransfer
import Conjectures.LanglandsBridges.Assembly.PairedParameter
import Conjectures.LanglandsBridges.Assembly.CanonicalRealization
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

theorem pairedGlobalTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
    ∀ family : LeviFamily Y, ∃ T : MinimalSupport family ρ,
      U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧ Continuous ρ ∧
      Continuous T.parameter ∧
      (∃! ψ : WeilOver k F (basePlace F k '' U) →* T.M, Continuous ψ ∧
        ψ.comp (project k F (basePlace F k '' U)) = T.parameter) ∧
      (∀ v ∈ U, inertiaAt k F v ≤ T.parameter.ker) ∧
      (∀ v ∈ U, ∀ z : LiftAt k F v, (T.ss z.geometric).val = t v) ∧
      let Rmap : WeilMap G H (W k F) := ⟨α.comp d,β.comp d,r,hr⟩
      let fr := fun i : U => (standardLift k F i.val).geometric
      ∀ (Groups : Point F k → Type) [∀ i, Group (Groups i)] [∀ i, TopologicalSpace (Groups i)]
        [∀ i, IsTopologicalGroup (Groups i)] [∀ i, T2Space (Groups i)]
        (K : ∀ i, Subgroup (Groups i))
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (model : ∀ i : U, LeviModel Y T.M (d (fr i)) (Groups i.val) (Λ i) (Ω i)),
      ∃ places : ∀ i : U, UnramifiedChart Rmap (Groups i.val) (Λ i) (Ω i),
      (∀ i, (places i).inertia = inertiaAt k F i.val ∧ (places i).fr = fr i ∧
        (places i).source = ss (s (fr i)) ∧ (places i).z = (model i).label (T.ss (fr i)) ∧
        (places i).torus = (model i).torus ∧ (places i).poly = (model i).poly ∧
        (places i).σ = (model i).σ) ∧
      CanonicalRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places := by
  classical
  intro ss tt p ρ U V t reg hsemi family
  obtain ⟨T,hinf,hfin,hsub,hρ,hur,hloc⟩ :=
    pairedParameter k F full d hd α β r hr hc S hS s hs hu hcont X Y hy reg hsemi family
  let _ : T2Space (ImageGroup β) := hausdorff β
  have cont : Continuous T.parameter := hρ.subtype_mk _
  have desc := (unramified_iff k F full (charts k F (Atlas.R (reciprocalChart k F))) (basePlace F k) U
    (restricts F k) T.M T.parameter cont).mp hur
  refine ⟨T,hinf,hfin,hsub,hρ,cont,desc,hur,fun v hv z => (hloc v hv z).1,?_⟩
  intro Rmap fr Groups _ _ _ _ K Λ Ω _ _ _ model
  let places : ∀ i : U, UnramifiedChart Rmap (Groups i.val) (Λ i) (Ω i) := fun i => {
    inertia := inertiaAt k F i.val
    fr := fr i
    srcUnram := fun x hx => (i.property.2 x hx).1
    tgtUnram := fun x hx => (i.property.2 x hx).2.1
    mapUnram := fun x hx => (i.property.2 x hx).2.2
    source := ss (s (fr i))
    σ := (model i).σ
    poly := (model i).poly
    ht := (model i).ht
    stable := (model i).stable
    inv := (model i).inv
    tri := (model i).tri
    torus := (model i).torus
    weyl := (model i).weyl
    z := (model i).label (T.ss (fr i))
    levi := by
      obtain ⟨_,hR,hL⟩ := hloc i.val i.property (standardLift k F i.val)
      exact ((model i).classify (T.ss (fr i)) (T.semi (fr i)) hR).join hL }
  refine ⟨places,fun i => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  exact V1Assembly.canonicalRealize (Point F k) Groups K U G H (W k F) Rmap Λ Ω places
#print axioms pairedGlobalTransfer
end DanusWeil.Places
end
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

theorem pairedCentralTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
      let Rmap : WeilMap G H (W k F) := ⟨α.comp d,β.comp d,r,hr⟩
      let fr := fun i : U => (standardLift k F i.val).geometric
      ∀ (Groups : Point F k → Type) [∀ i, Group (Groups i)] [∀ i, TopologicalSpace (Groups i)]
        [∀ i, IsTopologicalGroup (Groups i)] [∀ i, T2Space (Groups i)]
        (K : ∀ i, Subgroup (Groups i))
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (model : ∀ i : U, LeviModel Y T.M (d (fr i)) (Groups i.val) (Λ i) (Ω i)),
      ∃ places : ∀ i : U, UnramifiedChart Rmap (Groups i.val) (Λ i) (Ω i),
      (∀ i, (places i).inertia = inertiaAt k F i.val ∧ (places i).fr = fr i ∧
        (places i).source = ss (s (fr i)) ∧ (places i).z = (model i).label (T.ss (fr i)) ∧
        (places i).torus = (model i).torus ∧ (places i).poly = (model i).poly ∧
        (places i).σ = (model i).σ) ∧
      CanonicalRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places := by
  classical
  intro ss tt p ρ U V t reg hsemi
  obtain ⟨T,main⟩ := pairedGlobalTransfer k F full d hd α β r hr hc S hS s hs hu hcont X Y hy
    reg hsemi (centralFamily Y)
  let _ : Finite β.range := Finite.of_surjective β.rangeRestrict (by
    rintro ⟨x,y,rfl⟩; exact ⟨y,rfl⟩)
  obtain ⟨a,ha,he,_⟩ := geometricSupport T
  exact ⟨T,⟨a,ha,he⟩,centralRigidity T,main⟩
#print axioms pairedCentralTransfer
end DanusWeil.Places
end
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

theorem pairedStandardTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
      CanonicalRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places := by
  classical
  intro ss tt p ρ U V t reg hsemi
  obtain ⟨T,ha,hb,hinf,hfin,hsub,hρ,hcontT,hdesc,hur,hss,hmain⟩ :=
    pairedCentralTransfer k F full d hd α β r hr hc S hS s hs hu hcont X Y hy reg hsemi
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
#print axioms pairedStandardTransfer
end DanusWeil.Places
end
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

theorem pairedBruhatTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
      CanonicalRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places) := by
  classical
  intro ss tt p ρ U V t reg hsemi
  obtain ⟨T,ha,hb,hinf,hfin,hsub,hρ,hcontT,hdesc,hur,hss,hmain⟩ :=
    pairedStandardTransfer k F full d hd α β r hr hc S hS s hs hu hcont X Y hy reg hsemi
  refine ⟨T,ha,hb,hinf,hfin,hsub,hρ,hcontT,hdesc,hur,hss,?_⟩
  intro bru onto
  obtain ⟨C⟩ := chamberFromBruhat Y bru
  exact ⟨C,hmain C onto⟩
#print axioms pairedBruhatTransfer
end DanusWeil.Places
end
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

theorem pairedGeneratorTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
      CanonicalRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places)) := by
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
  intro label B₁ X Y hy s ss tt p ρ V t hcont reg semi test cl src hc₁ ht sep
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
  have main := pairedBruhatTransfer k F full d hd α β r hr hc U hfin s hs hu hcont X Y hy reg semi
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
#print axioms pairedGeneratorTransfer
end DanusWeil.Places
end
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

theorem pairedCoalTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
    ∀ (test : ∀ v : U, G₁ v.val → G → ℂ) (cl : U → G),
    let src := fun v : U => ss (s (standardLift k F v.val).geometric)
    (∀ v : U, SourceClass π₁ hk v.val (test v) (cl v)) →
    (∀ v : U, ∀ u : D₁.C p₁ i₁,
      (∀ r : D₁.P p₁, r.val ∈ level G₁ K₁ U → D₁.σ p₁ i₁ (D₁.m p₁ r) u = u) →
      ((CoalInput packet (standardLift k F v.val).geometric (G₁ v.val) (D₁.C p₁ i₁)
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
      CanonicalRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places)) := by
  intro S U
  obtain ⟨hS,p₁,i₁,occ,rest⟩ := pairedGeneratorTransfer k F full d hd α β r hr hc R h₂
    G₁ K₁ hk ρ₁ π₁ hocc hsim x₁ hx₁ D₁
  refine ⟨hS,p₁,i₁,occ,?_⟩
  intro pk
  obtain ⟨x,u,hx,hu,fx,fu,main⟩ := rest pk
  refine ⟨x,u,hx,hu,fx,fu,?_⟩
  intro packet unr
  obtain ⟨ne,useLabel⟩ := main packet unr
  refine ⟨ne,?_⟩
  intro label B₁ X Y hy s ss tt p ρ V t hcont reg semi test cl src hc₁ ht sep
  exact useLabel label X Y hy hcont reg semi test cl hc₁
    (fun v u hu => (Or.inr (cartanInput packet _ _ _ _ _ _ _ _ Conjectures.LanglandsBridges.BridgeV1CartanHeckeGeneration
      (weightCartan packet _ _ _ _ _ _ _ _ Conjectures.LanglandsBridges.BridgeV1WeightComplexSatakeCharacter
      (fixedWeight packet _ _ _ _ _ _ _ _
      (residueFixed packet _ _ _ _ _ _ _ _ Conjectures.LanglandsBridges.BridgeV1ResidueLangFiniteMap
      (matrixResidue packet _ _ _ _ _ _ _ _
      (pointMatrix packet _ _ _ _ _ _ _ _
      (coalPoint packet _ _ _ _ _ _ _ _ (ht v u hu)))))))))) sep
#print axioms pairedCoalTransfer
end DanusWeil.Places
end
