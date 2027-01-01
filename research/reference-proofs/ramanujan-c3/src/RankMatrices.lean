import WeylAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

abbrev SL (K : Type) [Field K] := SpecialLinearGroup (Fin 2) K

def up (x : K) : SL K := ⟨!![1,x;0,1],by simp [det_fin_two]⟩

def low (x : K) : SL K := ⟨!![1,0;x,1],by simp [det_fin_two]⟩

def flip (z : Kˣ) : SL K := ⟨!![0,(z : K);-((z⁻¹ : Kˣ) : K),0],by simp [det_fin_two]⟩

def scale (z : Kˣ) : SL K := ⟨!![(z : K),0;0,((z⁻¹ : Kˣ) : K)],by simp [det_fin_two]⟩

theorem flip_formula (z : Kˣ) :
    flip z = up (z : K) * low (-((z⁻¹ : Kˣ) : K)) * up (z : K) := by
  apply Subtype.ext
  change (flip z).val = ((up (z : K)).val * (low (-((z⁻¹ : Kˣ) : K))).val) * (up (z : K)).val
  simp [flip,up,low]

theorem scale_flip (z w : Kˣ) : scale z * flip w = flip (z*w) := by
  apply Subtype.ext
  change (scale z).val * (flip w).val = (flip (z*w)).val
  simp [flip,scale,mul_comm]

theorem scale_up (z : Kˣ) (x : K) :
    scale z * up x = up ((z : K) ^ 2 * x) * scale z := by
  apply Subtype.ext
  change (scale z).val * (up x).val = (up ((z : K) ^ 2 * x)).val * (scale z).val
  simp [scale,up,pow_two]
  field_simp
