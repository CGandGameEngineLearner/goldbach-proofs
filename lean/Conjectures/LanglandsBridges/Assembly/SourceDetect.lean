import Conjectures.LanglandsBridges.Assembly.Detect
import Conjectures.LanglandsBridges.Assembly.Core.SourceClass

namespace V1Assembly
open Conjectures.LanglandsBridges

/-- A source chart does not presuppose a matching Levi parameter. -/
structure SourceChart (G Λ W H : Type) [AddCommGroup Λ] [Group W] [Fintype W] [Group H]
    (θ : MulAut H) where
  σ : W →* MulAut (Multiplicative Λ)
  poly : G → MonoidAlgebra ℂ (Multiplicative Λ)
  ht : Multiplicative Λ → ℕ
  stable : ∀ w m, ht (σ w m) = ht m
  inv : ∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (poly j) = poly j
  tri : ∀ m, ∃ j, (poly j).coeff m ≠ 0 ∧ ∀ x, (poly j).coeff x ≠ 0 →
        ht x < ht m ∨ ∃ w, x = σ w m
  torus : (Multiplicative Λ →* ℂˣ) → H
  weyl : ∀ s t, (∃ w, ∀ m, s m = t (σ w m)) → Twisted θ (torus s) (torus t)

variable {Λ W H : Type} [AddCommGroup Λ] [Group W] [Fintype W] [Group H] {θ : MulAut H}

section
variable {G : Type} (C : SourceChart G Λ W H θ)

noncomputable def SourceChart.eval (h : G) (t : Multiplicative Λ →* ℂˣ) : ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative Λ) ((Units.coeHom ℂ).comp t) (C.poly h)

def SourceChart.Represents (test : G → H → ℂ) (x : H) : Prop :=
  ∃ t, Twisted θ x (C.torus t) ∧ ∀ h, test h x = C.eval h t

theorem sourceDetect {test : G → H → ℂ} {cl src : H}
    (hc : C.Represents test cl) (hs : C.Represents test src)
    (he : ∀ h, test h cl = test h src) : Twisted θ src cl := by
  obtain ⟨t, ⟨u, hu⟩, ht⟩ := hc
  obtain ⟨s, hsrc, hs⟩ := hs
  have ho := (AssemblySatakeTriangularOrbits (Multiplicative Λ) W G C.σ C.poly C.ht
    C.stable C.inv C.tri s t).mp (fun h => (hs h).symm.trans ((he h).symm.trans (ht h)))
  refine hsrc.join ((C.weyl s t ho).join ⟨u⁻¹, ?_⟩)
  rw [hu, map_inv]
  simp [mul_assoc]
end

open LiuAssembly LiuSynthesis DanusWeil.Places
variable {I X A V M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup V] [Module ℂ V] [Group M]
  {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} [DecidableEq I]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  {τ : Representation ℂ (Adeles G K) A}
  {P : Subgroup (Adeles G K)} {m : P →* M} {σ : Representation ℂ M V}

theorem compareSourceTwisted (D : Inducing τ P m σ)
    (hk : ∀ i, IsCompact (K i : Set (G i))) {U : Set I} (v : U)
    {π : Representation ℂ (Adeles G K) X} {x : X} (hx : x ≠ 0)
    (fix : ∀ a ∈ level G K U, π a x = x) (matchπ : D.MatchesSource π U x)
    {test : G v.val → H → ℂ} {cl src : H} (hclass : SourceClass π hk v.val test cl)
    (tr : D.ConstantTransform hk v test src)
    (C : SourceChart (G v.val) Λ W H θ)
    (hc : C.Represents test cl) (hs : C.Represents test src) :
    Twisted θ src cl :=
  sourceDetect C hc hs (D.compareSource hk v hx fix matchπ hclass tr)

#print axioms sourceDetect
#print axioms compareSourceTwisted

end V1Assembly
