import Conjectures.LanglandsBridges.Assembly.V3Place
open LiuAssembly LiuSynthesis V1Assembly Conjectures.LanglandsBridges
namespace LiuEisenstein
set_option maxHeartbeats 4800000
variable {G P S : Type} [Group G] [TopologicalSpace G]
  {Γ J : Subgroup G}

theorem V3Place.algebra {ns : S → ℕ} {gs : ∀ j, Fin (ns j) → G}
    {d : P → RadicalData Γ} {Z : P → Subgroup G} (data : V3Place J d Z ns gs) (i : P) :
    ∃ M : Subgroup G, M ≤ Γ ∧ M ≤ Subgroup.normalizer ((d i).N : Set G) ∧
    let H := (d i).N ⊔ M
    let Y := DoubleCoset.Quotient (H : Set G) (J : Set G)
    let cl := DoubleCoset.mk H J
    ∃ (R T W : Type) (_ : CommRing R) (_ : Algebra ℂ R) (_ : Algebra (MvPolynomial S ℂ) R)
      (_ : IsScalarTower ℂ (MvPolynomial S ℂ) R)
      (_ : CommRing T) (_ : Algebra (MvPolynomial S ℂ) T) (_ : Group W) (_ : Finite W)
      (_ : MulSemiringAction W T) (_ : SMulCommClass W (MvPolynomial S ℂ) T)
      (_ : Algebra.IsInvariant (MvPolynomial S ℂ) T W)
      (inc : R →ₐ[MvPolynomial S ℂ] T) (_ : Function.Injective inc)
      (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) (r : ℕ) (L : Multiplicative (Fin r → ℤ) →* R)
      (z : Multiplicative (Fin r → ℤ) →* G),
    (∀ t : ↥(Z i), ∃ m ∈ H, ∃ a, t.val = m * z a) ∧
    (∀ a F x, ρ (L a) F (cl x) = F (cl (z a*x))) ∧
    (∀ j F x, ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) F (cl x) =
      ∑ l, F (cl (x * gs j l))) := by
  classical
  obtain ⟨T,X,W,_,_,_,_,K,B,loc,ev,p,σ,pol,ht,chart,eq,split,comm,kj,jk,stable,inv,tri,hp,par⟩ := data
  obtain ⟨M,r,z,U,hm,hn,hu,hz,sp,cover⟩ := par i
  refine ⟨M,hm,hn,?_⟩
  intro H Y cl
  have le : U.map loc ≤ H := hu.trans le_sup_left
  have iw := localIwasawa U K H J loc ev split comm kj jk le pol ns p z
    (parabolicData U K pol ns p z (standardParabolic U K B pol ns p chart z sp))
  have eq' : gs = fun j l => loc (p j l) := funext fun j => funext (eq j)
  rw [← eq'] at iw
  obtain ⟨L,kd⟩ := iwasawaData (U.map loc) H J pol ns gs (loc.comp z) hp iw
  have rel := kernelRelation BridgeV1SatakeOrbitKernelDescent
    (U.map loc) H J le pol L ns gs (loc.comp z) hp hz kd
  obtain ⟨R,hR,ρ,l,_,left,right⟩ := graphAction H J pol L gs (loc.comp z) hz hp rel
  obtain ⟨alg,act,_,sw,fixed,_,_,_,sub⟩ :=
    BridgeV1WeylSatakeInvariantAlgebra X W S σ pol ht stable inv tri
  obtain ⟨ab,tb,evX,_,inc,inj,_⟩ := sub R hR
  refine ⟨↥R,MonoidAlgebra ℂ X,W,inferInstance,inferInstance,ab,tb,inferInstance,alg,
    inferInstance,inferInstance,act,sw,fixed,inc,inj,ρ,r,l,loc.comp z,cover,left,?_⟩
  intro j F x
  have e : algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j) = ⟨pol j,hR j⟩ :=
    Subtype.ext (evX j)
  rw [e]
  exact right j F x

#print axioms V3Place.algebra
end LiuEisenstein
