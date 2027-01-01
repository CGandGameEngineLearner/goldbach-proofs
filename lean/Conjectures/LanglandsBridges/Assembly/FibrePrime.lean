import Conjectures.LanglandsBridges.Assembly.GraphPrime
import Conjectures.LanglandsBridges.Assembly.IntegralMatrices
namespace V1Assembly
open MvPolynomial
variable {k G : Type} [Field k] [IsAlgClosed k] [Group G] {m : ℕ}

noncomputable def fibreIdeal (P : Set (MvPolynomial (Fin m × Fin m) (PowerSeries k))) :=
  Ideal.span (MvPolynomial.map (PowerSeries.constantCoeff (R:=k)) '' P)

theorem fibrePrime (P : Set (MvPolynomial (Fin m × Fin m) (PowerSeries k)))
    (ρ : G →* Matrix (Fin m) (Fin m) (JetRing k 0))
    (hp : (fibreIdeal P).IsPrime)
    (im : ∀ A : Matrix (Fin m) (Fin m) (JetRing k 0),
      (∀ f ∈ P, eval (fun a : Fin m × Fin m => A a.1 a.2)
        (MvPolynomial.map (truncJet k 0) f) = 0) ↔ ∃ x, ρ x = A) :
    PrimeModel (matrixCoords (residualMatrix k ρ)) := by
  apply primeInverse
  refine ⟨fibreIdeal P,hp,?_⟩
  let c := jetConstant k
  have eq (A : Matrix (Fin m) (Fin m) (JetRing k 0)) :
      (fun a : Fin m × Fin m => c (A a.1 a.2)) ∈ zeroLocus k (fibreIdeal P) ↔ ∃ x, ρ x = A := by
    rw [← im]
    let y := fun a : Fin m × Fin m => c (A a.1 a.2)
    have ev (f : MvPolynomial (Fin m × Fin m) (PowerSeries k)) :
        aeval y (MvPolynomial.map PowerSeries.constantCoeff f) =
          c (eval (fun a : Fin m × Fin m => A a.1 a.2) (MvPolynomial.map (truncJet k 0) f)) := by
      rw [aeval_eq_eval,eval_map,eval_map,eval₂_comp_left]
      rfl
    constructor
    · intro h f hf
      apply jetConstant_inj k
      rw [map_zero]
      exact (ev f).symm.trans (h _ (Ideal.subset_span ⟨f,hf,rfl⟩))
    · intro h
      change fibreIdeal P ≤ RingHom.ker (aeval y)
      apply Ideal.span_le.mpr
      rintro _ ⟨f,hf,rfl⟩
      exact (ev f).trans ((congrArg c (h f hf)).trans (map_zero c))
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (eq (ρ x)).mpr ⟨x,rfl⟩
  · intro h
    let A := Matrix.of fun i j => truncJet k 0 (PowerSeries.C (y (i,j)))
    have hy : (fun a : Fin m × Fin m => c (A a.1 a.2)) = y := by
      funext i
      change PowerSeries.constantCoeff (PowerSeries.C (y i)) = _
      simp
    obtain ⟨x,hx⟩ := (eq A).mp (by rw [hy]; exact h)
    refine ⟨x,?_⟩
    change (fun a : Fin m × Fin m => c (ρ x a.1 a.2)) = y
    rw [hx]
    exact hy
#print axioms fibrePrime
end V1Assembly
