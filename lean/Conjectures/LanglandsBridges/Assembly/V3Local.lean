import Conjectures.LanglandsBridges.Assembly.LeviPeriodLaw
import Conjectures.LanglandsBridges.Assembly.V3SingleFamily
import Conjectures.LanglandsBridges.Assembly.Core.Forms
open LiuAssembly LiuSynthesis V1Assembly
namespace LiuEisenstein
set_option maxHeartbeats 4000000
variable {G S : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ K : Subgroup G}

def V3Local (K : Subgroup G) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
    (d : RadicalData Γ) (Z : Subgroup G) : Prop := by
  classical
  exact ∃ M : Subgroup G, M ≤ Γ ∧ M ≤ Subgroup.normalizer (d.N : Set G) ∧
    let H := d.N ⊔ M
    let Y := DoubleCoset.Quotient (H : Set G) (K : Set G)
    let cl := DoubleCoset.mk H K
    ∃ (R T W : Type) (_ : CommRing R) (_ : Algebra ℂ R) (_ : Algebra (MvPolynomial S ℂ) R)
      (_ : IsScalarTower ℂ (MvPolynomial S ℂ) R)
      (_ : CommRing T) (_ : Algebra (MvPolynomial S ℂ) T) (_ : Group W) (_ : Finite W)
      (_ : MulSemiringAction W T) (_ : SMulCommClass W (MvPolynomial S ℂ) T)
      (_ : Algebra.IsInvariant (MvPolynomial S ℂ) T W)
      (inc : R →ₐ[MvPolynomial S ℂ] T) (_ : Function.Injective inc)
      (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) (r : ℕ) (L : Multiplicative (Fin r → ℤ) →* R)
      (z : Multiplicative (Fin r → ℤ) →* G),
    z.range = Z ∧
    (∀ a F x, ρ (L a) F (cl x) = F (cl (z a*x))) ∧
    (∀ j F x, ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) F (cl x) =
      ∑ l, F (cl (x * gs j l)))

theorem V3Local.finite {ns : S → ℕ} {gs : ∀ j, Fin (ns j) → G}
    {d : RadicalData Γ} {Z : Subgroup G} (data : V3Local K ns gs d Z)
    (ho : IsOpen (K : Set G)) {f : G → ℂ} {c : S → ℂ}
    (law : LeviPeriodLaw Γ K S ns gs f c) :
    ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ z : ↥Z, (fun x => d.period.term f (z.val*x)) ∈ D := by
  classical
  obtain ⟨M,hm,hn,R,T,W,_,_,_,_,_,_,_,_,_,_,_,inc,inj,ρ,r,L,z,range,trans,sat⟩ := data
  obtain ⟨_,_,_,_,_,applyLaw⟩ := law d ho M hm hn
  obtain ⟨D,fd,all⟩ := (applyLaw R T W inc inj ρ r L 1 (fun _ => by simp) z trans sat).1
  refine ⟨D,fd,fun a => ?_⟩
  obtain ⟨y,hy⟩ := show a.val ∈ z.range by rw [range];exact a.property
  rw [← hy]
  exact all y
#print axioms V3Local.finite
end LiuEisenstein
