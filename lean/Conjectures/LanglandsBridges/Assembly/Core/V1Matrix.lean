import Conjectures.LanglandsBridges.Assembly.Core.V1Transfer
import Conjectures.LanglandsBridges.Assembly.Core.Jordan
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
set_option maxHeartbeats 2400000
set_option Elab.async false

/-- The action factors through d. On the closed graph of the source and
the twist, require regular coordinate maps and the multiplication law.
Only the twist is required to have semisimple values. -/
theorem v1_matrix (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G H D : Type} [Group G] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [T2Space H] [TopologicalSpace D] [DiscreteTopology D]
    (d : W k F →* D) (hd : Continuous d)
    (α : D →* MulAut G) (β : D →* MulAut H)
    [TopologicalSpace β.range] [DiscreteTopology β.range]
    (r : SemidirectProduct G (W k F) (α.comp d) →* SemidirectProduct H (W k F) (β.comp d))
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (π : H →* A) (hp : Continuous π) (hi : Function.Injective π)
    (S R : Set (Point F k)) (hS : (Sᶜ).Finite) (hR : S ⊆ R)
    (s : W k F →* SemidirectProduct G (W k F) (α.comp d))
    (hs : ∀ w, (s w).right = w)
    (hu : ∀ v ∈ S, ∀ i ∈ inertiaAt k F v, (s i).left = 1)
    (hcont : Continuous fun w => (r (s w)).left)
    (X : LiuJordan.Realization (SemidirectProduct G D α))
    (Y : LiuJordan.Realization (ImageGroup β))
    {m : ℕ} (L : Subgroup (MatUnits m)) (hL : Closed L)
    (a : L →* SemidirectProduct G D α) (b e : L →* ImageGroup β)
    (ra : Regular L (X.ι.comp a)) (rb : Regular L (Y.ι.comp b))
    (re : Regular L (Y.ι.comp e))
    (he : ∀ y, e y = ⟨(r ⟨(a y).left,1⟩).left * (b y).left, (b y).right⟩) :
    let ss := fun z => (X.part (fromWeil α d z)).left
    let tt := Y.part
    let p := (projection β).comp (fromWeil β d)
    let ρ := (p.comp r).comp s
    let U := inputPlaces k F (α.comp d) (β.comp d) r S
    let V := goodFor k F R ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    (∀ w, ∃ y : L, a y = fromWeil α d (s w) ∧ b y = p (r ⟨1,w⟩)) →
    (∀ w, Semi (Y.ι (p (r ⟨1,w⟩)))) →
    U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧ Continuous ρ ∧
    (∀ w, (ρ w).left = (r (s w)).left ∧ (ρ w).right = β.rangeRestrict (d w)) ∧
    (∀ u, Set.BijOn (projection β) {x | x.right = u} {y | y.right = β.rangeRestrict u}) ∧
    (∀ x y : SemidirectProduct H D β, x.right = y.right →
      ∀ h : H, (projection β y = projection β ⟨h,1⟩ * projection β x *
        (projection β ⟨h,1⟩)⁻¹ ↔ y = (⟨h,1⟩ : SemidirectProduct H D β) * x *
          (⟨h,1⟩ : SemidirectProduct H D β)⁻¹)) ∧
    (∀ v ∈ U, ∀ z : LiftAt k F v, ∀ x,
      Twisted ((α.comp d) (standardLift k F v).geometric)
        (ss (s (standardLift k F v).geometric)) x →
      Twisted ((β.comp d) (standardLift k F v).geometric)
        (t v).left (r ⟨x,z.geometric⟩).left) ∧
    (∃! τ : WeilOver k F (basePlace F k '' V) →* ImageGroup β, Continuous τ ∧
      τ.comp (project k F (basePlace F k '' V)) = ρ) ∧
    Matches k F V ρ tt t ∧ OrdinaryLocal k F V ρ tt t ∧ CuspidalLocal k F V ρ tt t := by
  intro ss tt p ρ U V t lift hsemi
  have ha : IsOpen ((α.comp d).ker : Set (W k F)) :=
    (isOpen_discrete (α.ker : Set D)).preimage hd
  refine v1_transfer k F full d hd (α.comp d) β r hr hc ha π hp hi S R hS hR s hs hu hcont ss tt ?_
  intro w
  let Fw (x : G) (z : ImageGroup β) : ImageGroup β :=
    ⟨(r ⟨x,1⟩).left * z.left,z.right⟩
  have hmul (x : G) : p (r ⟨x,w⟩) = Fw x (p (r ⟨1,w⟩)) := by
    have h : (⟨x,w⟩ : SemidirectProduct G (W k F) (α.comp d)) =
        ⟨x,1⟩ * ⟨1,w⟩ := by ext <;> simp
    rw [h,map_mul]
    apply SemidirectProduct.ext
    · change (r ⟨x,1⟩ * r ⟨1,w⟩).left = (r ⟨x,1⟩).left * (r ⟨1,w⟩).left
      rw [SemidirectProduct.mul_left,hr]
      simp
    · change β.rangeRestrict (d (r ⟨x,1⟩ * r ⟨1,w⟩).right) =
        β.rangeRestrict (d (r ⟨1,w⟩).right)
      simp [hr]
  obtain ⟨y,ay,by'⟩ := lift w
  have ey : ρ w = e y := by
    change p (r (s w)) = _
    have e₀ : s w = ⟨(s w).left,w⟩ := SemidirectProduct.ext rfl (hs w)
    rw [e₀,hmul,he,ay,by']
    rfl
  obtain ⟨z,u,c,eq,hz,hu'⟩ := LiuJordan.split L hL y
  have ea : X.part (fromWeil α d (s w)) = a z := by
    rw [← ay,eq,X.natural a ra c hz hu']
  have eb : b z = p (r ⟨1,w⟩) := by
    have hb' := Y.constant _ (hsemi w)
    rw [← by',eq,Y.natural b rb c hz hu'] at hb'
    exact hb'.trans ((congrArg b eq.symm).trans by')
  change Y.part (ρ w) = p (r ⟨(X.part (fromWeil α d (s w))).left,w⟩)
  rw [ey,eq,Y.natural e re c hz hu',he,eb,ea]
  exact (hmul (a z).left).symm
end DanusWeil.Places
#print axioms DanusWeil.Places.v1_matrix
