-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CompatiblePrimes
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.Support

noncomputable section
namespace SteinbergRankThree.Decomposition
open GaussianFoundations GaussianFoundations.Motives NumberField
open GaussianFoundations.Ideles (Place pnorm pos)

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime] {Z : Flow} {H : Subgroup Z} {c : Ideles.Class F}

variable {W : Weil Z} (h : ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar), Decomposes (W.artin i) p H)
include h

omit hp in
theorem prime_comp (i : F →+* Qbar) (f : K →+* F) : (h (i.comp f)).prime = primeUnder f (h i).prime := by
  obtain ⟨z, m, c, r, q⟩ := (h i).exists_gt 0
  refine (h _).prime_eq m (W.norm f r) (by simpa) ?_
  obtain ⟨x, rfl⟩ := (h i).mem_completion m r
  obtain ⟨y, e, -⟩ := ideleNorm_atFin f _ x
  exact ⟨y, ((classNorm_mk f _).trans (congrArg _ e)).symm⟩

omit hp in
theorem prime_conj (i : F →+* Qbar) (g : H) : (h ((W.gal g : Qbar →+* Qbar).comp i)).prime = (h i).prime :=
  let ⟨_, m, _, r, q⟩ := (h i).exists_gt 0
  (h _).prime_eq (mul_mem (mul_mem g.2 m) (inv_mem g.2)) (W.conj g.1 r) q ((h i).mem_completion m r)

end SteinbergRankThree.Decomposition
