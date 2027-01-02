import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfDiagonal
namespace LiuGlobalTransfer.Hopf
open TMA EnvB Form MvPolynomial Filter
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
variable {F A : Type} [Field F] {m : ℕ} [CommRing A] [HopfAlgebra F A]

theorem adelicPoints {H : Subgroup (U (Fin m) (B F))}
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
      ∀ x : Restricted X C,
      ((∃ y : A →ₐ[F] F, ∀ v a, (K v).subtype ((x v).ofConv a) = e v (algebraMap F (B F) (y a))) ↔
        ∃ z : H, (∀ i k, ∃ a : F, algebraMap F (B F) a = z.val.val i k) ∧
        ∀ v, (w x v).val = ICv.mp (e v) z.val) := by
  classical
  intro e K alg X grp top Y D
  have ex : ∀ v, ∃ j : X v ≃ₜ* Y v, ∀ x i, coords (j x).val i =
      (K v).subtype (x.ofConv (coords u i)) :=
    fun v => completedHomeomorph (e v) cl h u sur ker mul
  choose j hj using ex
  let C := fun v => (D v).comap (j v).toMulEquiv.toMonoidHom
  have hc : ∀ v x, x ∈ C v ↔ j v x ∈ D v := fun _ _ => Iff.rfl
  obtain ⟨w,hw⟩ := productEquiv _ X (fun v => ↥(Y v)) C D j (Eventually.of_forall hc)
  refine ⟨j,C,w,hj,?_,hc,hw,carries _ _ _ C D j w hw,?_⟩
  · intro v x
    rw [hc]
    simp_rw [← hj]
    constructor
    · rintro ⟨a,b⟩ ⟨s,i,k⟩
      cases s
      · exact b i k
      · exact a i k
    · intro hx
      exact ⟨fun i k => hx (true,i,k),fun i k => hx (false,i,k)⟩
  · intro x
    let : ∀ v : Place F, Field (E (V v)) := fun v => inferInstance
    refine diagonal u sur E₀ ev (fun v => E (V v)) e (fun v => (w x v).val)
      (fun v => (K v).subtype.comp (x v).ofConv.toRingHom) ?_ ?_
    · intro v a
      change (K v).subtype ((x v).ofConv (algebraMap F A a)) = _
      rw [(x v).ofConv.commutes]
      rfl
    · intro v i
      rw [hw]
      exact hj v (x v) i
#print axioms adelicPoints
end LiuGlobalTransfer.Hopf
