import Conjectures.LanglandsBridges.Assembly.LiuV4.VerifyChamber
open scoped TensorProduct
namespace LiuGlobalTransfer
set_option maxHeartbeats 3000000
variable {D E : Type} [Field D] [Field E] (j : D →+* E)
  (O : ValuationSubring D) {n : ℕ} (H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
  (K : Subgroup H)

def GenericLevel (A : Type) [CommRing A] [HopfAlgebra (↥O) A] : Prop := by
  classical
  exact
    letI : Algebra (↥O) D := O.subtype.toAlgebra
    letI : Algebra (↥O) E := (j.comp O.subtype).toAlgebra
    let Z := Bool × Fin n × Fin n
    let pt := fun (x : H) (i : Z) =>
      if i.1 then x.val.val i.2.1 i.2.2 else x.val.inv i.2.1 i.2.2
    ∃ (e : H ≃* WithConv (A →ₐ[O] D))
      (π : MvPolynomial Z E →ₐ[E] (E ⊗[O] A)), Function.Surjective π ∧
      (∀ x : H, ∃ ev : (E ⊗[O] A) →ₐ[E] E,
        (∀ c a, ev (c ⊗ₜ[O] a) = c * j ((e x).ofConv a)) ∧
        ∀ i, ev (π (MvPolynomial.X i)) = pt x i) ∧
      (∀ x : H, x ∈ K ↔ ∀ a, (e x).ofConv a ∈ O)

theorem genericToHopf [dv : IsDiscreteValuationRing O]
    (A : Type) [ca : CommRing A] [ha : HopfAlgebra (↥O) A]
    (level : GenericLevel j O H K A) :
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    letI : Algebra (↥O) k := red.toAlgebra
    HenselianLocalRing O → Finite κ → Algebra.Smooth (↥O) A → IsDomain A →
    IsDomain (TensorProduct (↥O) k A) →
    (∀ N : Subgroup (WithConv (A →ₐ[O] k))ˣ, N.Normal →
      (∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar k ^ r) = 1) → N = ⊥) →
    HopfLevel j O H K := by
  classical
  intro κ k red hen fin sm dom fiber uni
  letI : Algebra (↥O) D := O.subtype.toAlgebra
  letI : Algebra (↥O) E := (j.comp O.subtype).toAlgebra
  let Z := Bool × Fin n × Fin n
  let pt := fun (x : H) (i : Z) =>
    if i.1 then x.val.val i.2.1 i.2.2 else x.val.inv i.2.1 i.2.2
  obtain ⟨e,π,sur,points,integ⟩ := level
  unfold HopfLevel
  refine ⟨dv,A,ca,ha,hen,fin,sm,dom,fiber,uni,e,?_,?_,?_⟩
  · intro a
    obtain ⟨f,hf⟩ := sur ((1 : E) ⊗ₜ[O] a)
    refine ⟨f,?_⟩
    intro x
    obtain ⟨ev,pure,gen⟩ := points x
    have eq : ev.comp π = MvPolynomial.aeval (pt x) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact gen i
    have t := DFunLike.congr_fun eq f
    rw [AlgHom.comp_apply,hf,pure,one_mul,MvPolynomial.aeval_eq_eval] at t
    exact t
  · intro i
    obtain ⟨S,hS⟩ := TensorProduct.exists_finset (π (MvPolynomial.X i))
    let g := S.equivFin.symm
    refine ⟨S.card,fun t => (g t).val.1,fun t => (g t).val.2,?_⟩
    intro x
    obtain ⟨ev,pure,gen⟩ := points x
    refine (gen i).symm.trans ?_
    rw [hS,map_sum]
    simp_rw [pure]
    rw [← Finset.sum_attach]
    exact (Equiv.sum_comp g (fun t => t.val.1 * j ((e x).ofConv t.val.2))).symm
  · intro x
    rw [integ]
    constructor
    · intro h
      let z := (e x).ofConv
      let y : A →ₐ[O] O :=
        { toFun := fun a => ⟨z a,h a⟩
          map_zero' := Subtype.ext (map_zero z)
          map_one' := Subtype.ext (map_one z)
          map_add' := fun a b => Subtype.ext (map_add z a b)
          map_mul' := fun a b => Subtype.ext (map_mul z a b)
          commutes' := fun a => Subtype.ext (z.commutes a) }
      exact ⟨y,fun _ => rfl⟩
    · rintro ⟨y,hy⟩ a
      exact (show (e x).ofConv a = O.subtype (y a) from hy a).symm ▸ (show O.subtype (y a) ∈ O from (y a).property)

#print axioms genericToHopf
end LiuGlobalTransfer
