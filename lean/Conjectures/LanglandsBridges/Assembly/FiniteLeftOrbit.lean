import Conjectures.LanglandsBridges.Assembly.NormalizedLeft
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 3000000
variable {G Y : Type} [Group G]
theorem finiteLeftOrbit {S R T W : Type}
    [CommRing R] [Algebra ℂ R] [Algebra (MvPolynomial S ℂ) R]
    [IsScalarTower ℂ (MvPolynomial S ℂ) R]
    [CommRing T] [Algebra (MvPolynomial S ℂ) T] [Group W] [Finite W] [MulSemiringAction W T]
    [SMulCommClass W (MvPolynomial S ℂ) T] [Algebra.IsInvariant (MvPolynomial S ℂ) T W]
    (inc : R →ₐ[MvPolynomial S ℂ] T) (hi : Function.Injective inc)
    (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) {r : ℕ} (L : Multiplicative (Fin r → ℤ) →* R)
    (z : Multiplicative (Fin r → ℤ) →* G) (cl : G → Y)
    (ht : ∀ a F x, ρ (L a) F (cl x) = F (cl (z a*x)))
    (g : Y → ℂ) (c : S → ℂ)
    (he : ∀ j, ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) g = c j • g) :
    ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ a, (fun x => g (cl (z a * x))) ∈ D := by
  classical
  obtain ⟨R₀,fin,mem,_⟩ := Opf.lat (W:=W) inc hi L
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (MvPolynomial S ℂ) R₀).FG)
  let φ (u : R₀) : G → ℂ := fun x => ρ u.val g (cl x)
  let D := Submodule.span ℂ (φ '' (s : Set R₀))
  refine ⟨D,FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image φ),?_⟩
  have eval (p : MvPolynomial S ℂ) :
      ρ (algebraMap (MvPolynomial S ℂ) R p) g = MvPolynomial.aeval c p • g := by
    induction p using MvPolynomial.induction_on with
    | C t =>
      have eq : algebraMap (MvPolynomial S ℂ) R (MvPolynomial.C t) = algebraMap ℂ R t :=
        (IsScalarTower.algebraMap_apply ℂ (MvPolynomial S ℂ) R t).symm
      rw [eq,AlgHom.commutes,MvPolynomial.aeval_C]
      rfl
    | add p q hp hq => rw [map_add,map_add,map_add,LinearMap.add_apply,hp,hq,add_smul]
    | mul_X p j hp =>
      rw [map_mul,map_mul,map_mul,mul_apply_eq_comp,he,map_smul,hp,smul_smul,
        MvPolynomial.aeval_X,mul_comm (c j)]
  intro a
  let v : R₀ := ⟨L a,mem a⟩
  have hv : v ∈ Submodule.span (MvPolynomial S ℂ) (s : Set R₀) := by rw [hs]; trivial
  rw [show (fun x => g (cl (z a * x))) = φ v from funext fun x => (ht a g x).symm]
  clear_value v
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | zero =>
    have h : φ 0 = 0 := by funext x; change ρ 0 g (cl x) = 0; rw [map_zero]; rfl
    rw [h]; exact D.zero_mem
  | add x y _ _ hx hy =>
    have h : φ (x+y) = φ x + φ y := by
      funext t; change ρ (x.val+y.val) g (cl t) = _; rw [map_add]; rfl
    rw [h]; exact D.add_mem hx hy
  | smul p x _ hx =>
    have h : φ (p • x) = MvPolynomial.aeval c p • φ x := by
      funext t
      change ρ (p • x.val) g (cl t) = _
      rw [Algebra.smul_def,mul_comm,map_mul,mul_apply_eq_comp,eval,map_smul]
      rfl
    rw [h]; exact D.smul_mem _ hx
#print axioms finiteLeftOrbit
end V1Assembly
