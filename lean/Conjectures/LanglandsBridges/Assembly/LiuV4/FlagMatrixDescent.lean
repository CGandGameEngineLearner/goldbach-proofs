import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagGaloisDescent
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspPrimeEquations
namespace LiuGlobalTransfer.Parabolic
open ICv MvPolynomial
set_option maxHeartbeats 5000000
variable {I F B : Type} [Fintype I] [DecidableEq I] [Field F] [Field B] [Algebra F B] [Normal F B]
theorem matrixDescent (P : Subgroup (G I B))
    (closed : ∀ x : G I B, (∀ q, (∀ y ∈ P, eval (coord y) q = 0) → eval (coord x) q = 0) → x ∈ P) :
    let van := fun q : MvPolynomial (Z I) B => ∀ x ∈ P, eval (coord x) q = 0
    (∀ f, van f → f ∈ Ideal.span {q | van q ∧
      ∃ a : MvPolynomial (Z I) F, MvPolynomial.map (algebraMap F B) a = q}) ↔
    (∀ f, van f → f ∈ Ideal.span {q | van q ∧ ∀ i, IsSeparable F (q.coeff i)}) ∧
    ∀ g : B ≃ₐ[F] B, ∀ x ∈ P, mp g.toRingEquiv.toRingHom x ∈ P := by
  classical
  intro van
  have act (g : B ≃ₐ[F] B) (x : G I B) :
      coord (mp g.toRingEquiv.toRingHom x) = g ∘ coord x := by
    funext i
    rw [Function.comp_apply]
    unfold coord
    split <;> rfl
  constructor
  · intro rational
    constructor
    · intro f hf
      refine (Ideal.span_le.mpr ?_) (rational f hf)
      rintro _ ⟨hq,a,rfl⟩
      refine Ideal.subset_span ⟨hq,fun i => ?_⟩
      rw [coeff_map]
      exact isSeparable_algebraMap _
    · intro g x hx
      apply closed
      intro f hf
      change f ∈ RingHom.ker (eval _)
      refine (Ideal.span_le.mpr ?_) (rational f hf)
      rintro _ ⟨hq,a,rfl⟩
      apply RingHom.mem_ker.mpr
      rw [act]
      let u := g.toRingEquiv.toRingHom
      have e : u.comp (algebraMap F B) = algebraMap F B := RingHom.ext fun a => g.commutes a
      have z := MvPolynomial.map_eval u (coord x) (MvPolynomial.map (algebraMap F B) a)
      rw [hq x hx,map_zero,MvPolynomial.map_map,e] at z
      exact z.symm
  · rintro ⟨sep,stable⟩ f hf
    refine (Ideal.span_le.mpr ?_) (sep f hf)
    rintro q ⟨hq,sq⟩
    let T := coord '' (P : Set (G I B))
    have st : ∀ g : B ≃ₐ[F] B, ∀ x ∈ T, g ∘ x ∈ T := by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨_,stable g x hx,act g x⟩
    have vz (a : MvPolynomial (Z I) B) : (∀ x ∈ T, eval x a = 0) ↔ van a :=
      ⟨fun h x hx => h _ ⟨x,hx,rfl⟩,by rintro h _ ⟨x,hx,rfl⟩; exact h x hx⟩
    have key := flagDescent T st q ((vz q).mpr hq) sq
    simp_rw [vz] at key
    exact key
#print axioms matrixDescent
end LiuGlobalTransfer.Parabolic
