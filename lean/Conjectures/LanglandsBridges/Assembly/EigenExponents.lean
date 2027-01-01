import Conjectures.LanglandsBridges.Assembly.SmoothQuotient
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 3600000

theorem eigenExponents {S Y R T W : Type}
    [CommRing R] [Algebra ℂ R] [Algebra (MvPolynomial S ℂ) R]
    [IsScalarTower ℂ (MvPolynomial S ℂ) R]
    [CommRing T] [Algebra (MvPolynomial S ℂ) T] [Group W] [Finite W] [MulSemiringAction W T]
    [SMulCommClass W (MvPolynomial S ℂ) T] [Algebra.IsInvariant (MvPolynomial S ℂ) T W]
    (inc : R →ₐ[MvPolynomial S ℂ] T) (hi : Function.Injective inc)
    (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) {r : ℕ} (L : Multiplicative (Fin r → ℤ) →* R)
    (g : Y → ℂ) (c : S → ℂ)
    (he : ∀ j, ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) g = c j • g) :
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ a : Fin b → Fin r → ℤ,
        (List.ofFn (fun i => ρ (L (Multiplicative.ofAdd (a i))) -
          (χ i (Multiplicative.ofAdd (a i)) : ℂ) • (1 : Module.End ℂ (Y → ℂ)))).prod g = 0 := by
  classical
  obtain ⟨R₀,fin,mem,_⟩ := Opf.lat (W:=W) inc hi L
  let E := Submodule.span ℂ ({g} : Set (Y → ℂ))
  have hg : g ∈ E := Submodule.subset_span (by simp)
  have stab (p : MvPolynomial S ℂ) : ∀ e ∈ E, ρ (algebraMap (MvPolynomial S ℂ) R p) e ∈ E := by
    induction p using MvPolynomial.induction_on with
    | C z =>
      intro e h
      have eq : algebraMap (MvPolynomial S ℂ) R (MvPolynomial.C z) = algebraMap ℂ R z :=
        (IsScalarTower.algebraMap_apply ℂ (MvPolynomial S ℂ) R z).symm
      rw [eq, AlgHom.commutes]
      exact E.smul_mem z h
    | add p q hp hq =>
      intro e h
      rw [map_add,map_add]
      exact E.add_mem (hp e h) (hq e h)
    | mul_X p j hp =>
      intro e h
      rw [map_mul,map_mul,mul_apply_eq_comp]
      apply hp
      obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp h
      rw [map_smul,he]
      exact E.smul_mem z (E.smul_mem _ hg)
  obtain ⟨b,χ,hχ⟩ := Opf.kill' ρ L R₀ mem E g hg stab
  exact ⟨b,χ,fun a => hχ (fun i => Multiplicative.ofAdd (a i))⟩
#print axioms eigenExponents
end V1Assembly
