import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfAdelic
import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfMatching
namespace LiuGlobalTransfer.Hopf
open TMA EnvB Form MvPolynomial Filter
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
variable {F A : Type} [Field F] {m : ℕ} [CommRing A] [HopfAlgebra F A]

theorem automorphicPoints {H : Subgroup (U (Fin m) (B F))}
    (V : Place F → ValuationSubring (B F)) (cl : ClosedModel H) (h : DefinedOver F H)
    (u : (Matrix (Fin m) (Fin m) A)ˣ)
    (sur : Function.Surjective (aeval (coords u) : MvPolynomial (Index m) F →ₐ[F] A))
    (ker : ∀ p : MvPolynomial (Index m) F, aeval (coords u) p=0 ↔
      ∀ y ∈ H,eval₂ (algebraMap F (B F)) (coords y) p=0)
    (mul : ∀ (C:Type) [CommRing C] [Algebra F C], ∀ x y : WithConv (A →ₐ[F] C),
      (image u (x*y).ofConv).val = (image u x.ofConv).val * (image u y.ofConv).val)
    (E₀ : (WithConv (A →ₐ[F] B F))ˣ ≃* H)
    (ev : ∀ x i, coords (E₀ x).val i = x.val.ofConv (coords u i)) :
    let e := fun v => coeV (V v)
    let K := fun v => ground (e v)
    let : ∀ v, Algebra F (K v) := fun v => (incl (e v)).toAlgebra
    let X := fun v => WithConv (A →ₐ[F] K v)
    let : ∀ v, Group (X v) := fun v => groupOfIsUnit (HopfD.unitP (K v))
    let : ∀ v, TopologicalSpace (X v) := fun v => pointTopology F A (K v)
    let Y := Original V cl
    let D := fun v => cut (Y v) (O (V v))
    ∃ (j : ∀ v, X v ≃ₜ* Y v) (C : ∀ v, Subgroup (X v))
      (w : Restricted X C ≃ₜ* Restricted (fun v => ↥(Y v)) D),
      (∀ v x i, coords (j v x).val i = (K v).subtype (x.ofConv (coords u i))) ∧
      (∀ v x, x ∈ C v ↔ ∀ i, (K v).subtype (x.ofConv (coords u i)) ∈ O (V v)) ∧
      (∀ v x, x ∈ C v ↔ j v x ∈ D v) ∧
      (∀ x v, w x v = j v (x v)) ∧
      Carries _ _ _ C D j w ∧

      let rat := fun x : Restricted X C =>
        ∃ y : A →ₐ[F] F, ∀ v a, (K v).subtype ((x v).ofConv a) = e v (algebraMap F (B F) (y a))
      let diag := fun y : Restricted (fun v => ↥(Y v)) D =>
        ∃ z : H, (∀ i k, ∃ a : F, algebraMap F (B F) a = z.val.val i k) ∧
          ∀ v, (y v).val = ICv.mp (e v) z.val
      (∀ x, rat x ↔ diag (w x)) ∧ Matching C D j w rat diag := by
  classical
  intro e K alg X grp top Y D
  obtain ⟨j,C,w,hj,hC,levels,hw,car,diag⟩ := adelicPoints V cl h u sur ker mul E₀ ev
  exact ⟨j,C,w,hj,hC,levels,hw,car,diag,matching C D j w hw _ _ diag⟩
#print axioms automorphicPoints
end LiuGlobalTransfer.Hopf
