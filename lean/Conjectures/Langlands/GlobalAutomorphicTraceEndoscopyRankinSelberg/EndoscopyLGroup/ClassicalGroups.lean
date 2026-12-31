
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.Functoriality

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

open Matrix
namespace ClassicalGroups

variable {I : Type} [Fintype I] [DecidableEq I]

def isometries (J : Matrix I I ℂ) : Subgroup (GLc I) where
  carrier := {g | g.valᵀ * J * g.val = J}
  one_mem' := by change (1 : Matrix I I ℂ)ᵀ * J * 1 = J; simp
  mul_mem' := by
    intro g h hg hh
    change g.valᵀ * J * g.val = J at hg
    change (g.val*h.val)ᵀ * J * (g.val*h.val) = J
    rw [transpose_mul, mul_assoc h.valᵀ, ← mul_assoc, mul_assoc h.valᵀ, hg]
    exact hh
  inv_mem' := by
    intro g hg
    change g.valᵀ * J * g.val = J at hg
    change (g⁻¹).valᵀ * J * (g⁻¹).val = J
    have e : g.val * (g⁻¹).val = 1 := g.val_inv
    conv_lhs => rw [← hg]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, e, transpose_one, one_mul,
      mul_assoc, e, mul_one]

def special (J : Matrix I I ℂ) : Subgroup (GLc I) :=
  isometries J ⊓ GeneralLinearGroup.det.ker

def orth : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,0,0,1; 0,0,-1,0; 0,-1,0,0; 1,0,0,0]

def alt : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,0,0,1; 0,0,1,0; 0,-1,0,0; -1,0,0,0]

abbrev Five := Unit ⊕ Fin 4
def oddForm : Matrix Five Five ℂ := fromBlocks 1 0 0 orth
abbrev SO₅ := special oddForm
abbrev SO₄ := special orth
abbrev Sp₄ := isometries alt

def four (t : Tor (Fin 2)) : Tor (Fin 4) := ![t 0,t 1,(t 1)⁻¹,(t 0)⁻¹]
def five (t : Tor (Fin 2)) : Tor Five := Sum.elim (fun _ => 1) (four t)

def switch (t : Tor (Fin 2)) : Tor (Fin 2) := ![t 1,t 0]
def invert (t : Tor (Fin 2)) : Tor (Fin 2) := ![t 0,(t 1)⁻¹]
def bc := spectra (Fin 2) {switch,invert}

theorem four_regular (i : Fin 4) : Regular (laurent (Fin 2)) (fun t => four t i) := by
  fin_cases i
  · exact coord 0
  · exact coord 1
  · exact (coord 1).inv
  · exact (coord 0).inv

theorem signed (w : Tor (Fin 2) → Tor (Fin 2)) (hw : w ∈ bc.moves) (t : Tor (Fin 2)) :
    ∃ p : Equiv.Perm (Fin 4), four (w t) = four t ∘ p := by
  rcases hw with rfl | h
  · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3),?_⟩
    funext i
    fin_cases i <;> rfl
  · change w = invert at h
    subst w
    refine ⟨Equiv.swap 1 2,?_⟩
    funext i
    fin_cases i <;> simp [four,invert,Equiv.swap_apply_def]

def spTransfer : SpectralMap bc (glSpec (Fin 4)) := toGL four four_regular signed

def soTransfer : SpectralMap bc (glSpec Five) :=
  toGL five (by
    rintro (i|i)
    · exact Regular.one _
    · exact four_regular i) (by
      intro w hw t
      obtain ⟨p,h⟩ := signed w hw t
      refine ⟨Equiv.sumCongr (Equiv.refl _) p,?_⟩
      funext i
      cases i with
      | inl => rfl
      | inr j => exact congrFun h j)

theorem four_form (t : Tor (Fin 2)) (J : Matrix (Fin 4) (Fin 4) ℂ)
    (h : J = orth ∨ J = alt) : diag (four t) ∈ isometries J := by
  change (diag (four t)).valᵀ * J * (diag (four t)).val = J
  rw [diag_val, diagonal_transpose]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  rcases h with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [four,orth,alt]

theorem four_det (t : Tor (Fin 2)) : (diag (four t)).val.det = 1 := by
  rw [diag_val,det_diagonal,Fin.prod_univ_four]
  simp [four]

theorem five_block (t : Tor (Fin 2)) :
    (diag (five t)).val = fromBlocks 1 0 0 (diag (four t)).val := by
  rw [diag_val, diag_val, ← diagonal_one, fromBlocks_diagonal]
  congr 1
  funext i
  cases i <;> rfl

def torSp (t : Tor (Fin 2)) : Sp₄ := ⟨_,four_form t alt (Or.inr rfl)⟩

def torSO (t : Tor (Fin 2)) : SO₅ := by
  refine ⟨diag (five t),?_,?_⟩
  · change (diag (five t)).valᵀ * oddForm * (diag (five t)).val = oddForm
    have e := four_form t orth (Or.inl rfl)
    change (diag (four t)).valᵀ * orth * (diag (four t)).val = orth at e
    simp [five_block, oddForm, fromBlocks_transpose, fromBlocks_multiply,e]
  · apply Units.ext
    rw [GeneralLinearGroup.val_det_apply, five_block, det_fromBlocks_zero₂₁, four_det, det_one, one_mul]
    rfl

variable {Γ : Type} [Group Γ]

def standardSp (σ : Γ) :
    Unramified (LHom.split Γ Sp₄.subtype) σ torSp diag bc (glSpec (Fin 4)) where
  toSpectralMap := spTransfer
  restrict _ := mul_one _

def standardSO (σ : Γ) :
    Unramified (LHom.split Γ SO₅.subtype) σ torSO diag bc (glSpec Five) where
  toSpectralMap := soTransfer
  restrict _ := mul_one _

theorem faithful (D : Subgroup (GLc I)) :
    Function.Injective (LHom.split Γ D.subtype).hom :=
  LHom.injective _ Subtype.val_injective

end ClassicalGroups

end LanglandsGroups.EndoscopyLGroup
