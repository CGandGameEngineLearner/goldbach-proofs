import Conjugate119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ} (g : MatGroup n K)
  {U H : Subgroup (MatGroup n K)}

theorem borel (h : IsBorelOf U H) : IsBorelOf (pull g U) (pull g H) := by
  refine ⟨mono g h.1,closed g h.2.1,irr g h.2.2.1,solv g h.2.2.2.1,?_⟩
  intro C hu hc hz hi hs
  have eq := h.2.2.2.2 (pull g⁻¹ C) (by simpa only [cancel] using mono g⁻¹ hu)
    (by simpa only [cancel] using mono g⁻¹ hc) (closed _ hz) (irr _ hi) (solv _ hs)
  rw [← eq]
  simpa only [inv_inv] using (cancel (H := C) g⁻¹).symm

theorem radical (h : IsUnipotentRadicalOf U H) :
    IsUnipotentRadicalOf (pull g U) (pull g H) := by
  refine ⟨closed g h.1,irr g h.2.1,normal g h.2.2.1,unip g h.2.2.2.1,?_⟩
  intro C hz hi hn hu
  have he := h.2.2.2.2 (pull g⁻¹ C) (closed _ hz) (irr _ hi)
    (by simpa only [cancel] using normal g⁻¹ hn) (unip _ hu)
  have hi' := mono (g⁻¹)⁻¹ he
  rwa [cancel,inv_inv] at hi'

theorem fixed (hg : g ∈ H) : pull g H = H := by
  ext x
  rw [mem]
  constructor
  · intro hx
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hg) (H.mul_mem hx hg)
  · exact fun hx => H.mul_mem (H.mul_mem hg hx) (H.inv_mem hg)

theorem strict (h : U < H) : pull g U < pull g H :=
  ⟨mono g h.le,fun he => h.not_ge (by simpa only [cancel] using mono g⁻¹ he)⟩

#print axioms radical
