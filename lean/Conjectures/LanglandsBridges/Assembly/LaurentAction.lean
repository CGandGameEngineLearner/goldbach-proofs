import Conjectures.LanglandsBridges.Assembly.LaurentShift
import Conjectures.LanglandsBridges.Assembly.LaurentOrbit
namespace LiuEisenstein
set_option maxHeartbeats 1800000

theorem actionFinite {S R T W Y : Type}
    [CommRing R] [Algebra ℂ R] [Algebra (MvPolynomial S ℂ) R]
    [IsScalarTower ℂ (MvPolynomial S ℂ) R]
    [CommRing T] [Algebra (MvPolynomial S ℂ) T] [Group W] [Finite W] [MulSemiringAction W T]
    [SMulCommClass W (MvPolynomial S ℂ) T] [Algebra.IsInvariant (MvPolynomial S ℂ) T W]
    (inc : R →ₐ[MvPolynomial S ℂ] T) (hi : Function.Injective inc)
    (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ))
    {A : Type} [CommGroup A] [Group.FG A] (L : A →* R)
    {B D : Type} [CommRing B] [Algebra ℂ B] [AddCommGroup D] [Module B D]
    (X : Type) (ev : X → B →ₐ[ℂ] ℂ) (val : D → X → ℂ) (inj : Function.Injective val)
    (add : ∀ d e x, val (d+e) x = val d x + val e x)
    (sm : ∀ (a : B) d x, val (a • d) x = ev x a * val d x)
    (q : S → B) (g : X → Y → ℂ)
    (eig : ∀ x j, ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) (g x) =
      ev x (q j) • g x)
    (f : A → D) (y : Y) (eq : ∀ a x, val (f a) x = ρ (L a) (g x) y) :
    (Submodule.span B (Set.range f)).FG := by
  apply finiteShiftOrbit
  intro a
  obtain ⟨n,p,hn,hrec⟩ := uniformShift (W := W) inc hi ρ (L a)
  refine ⟨n,fun i => MvPolynomial.aeval q (p i),hn,?_⟩
  intro b
  apply inj
  funext x
  let v : D →+ ℂ := AddMonoidHom.mk' (fun d => val d x) (fun d e => add d e x)
  have hc : (ev x).comp (MvPolynomial.aeval q) = MvPolynomial.aeval (fun j => ev x (q j)) := by
    ext j
    simp
  have hp (i : Fin n) : ev x (MvPolynomial.aeval q (p i)) =
      MvPolynomial.aeval (fun j => ev x (q j)) (p i) := DFunLike.congr_fun hc (p i)
  have term (k : ℕ) : val (f (a^k * b)) x = ρ (L b) (ρ (L a ^ k) (g x)) y := by
    rw [eq,map_mul,map_pow,mul_comm,map_mul,mul_apply_eq_comp]
  have hs (u : Fin n → D) : val (∑ i, u i) x = ∑ i, val (u i) x := map_sum v u _
  rw [term,hs,hrec (fun j => ev x (q j)) (g x) (eig x),map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sm,hp,term,map_smul,Pi.smul_apply,smul_eq_mul]

#print axioms actionFinite
end LiuEisenstein
