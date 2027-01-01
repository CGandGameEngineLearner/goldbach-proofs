
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.BlockEndoscopy
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.EllipticEmbedding

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

open Matrix ClassicalGroups
namespace D2
open Blocks

theorem mono : Function.Injective so4Inclusion := by
  intro x y h
  have e := injective (1 : Matrix Unit Unit ℂ) orth
    (show includePair _ _ (1,x) = includePair _ _ (1,y) from h)
  exact congrArg Prod.snd e

def tor (t : Tor (Fin 2)) : SO₄ :=
  ⟨diag (four t),four_form t orth (Or.inl rfl),Units.ext (four_det t)⟩

theorem torus (t : Tor (Fin 2)) : so4Inclusion (tor t) = torSO t := by
  apply Subtype.ext
  apply Units.ext
  exact (five_block t).symm

/-- Reflections in e₁-e₂ and e₁+e₂. -/
def longSpec := spectra (Fin 2) {switch, invert ∘ switch ∘ invert}

def pull : Satake bc →ₐ[ℂ] Satake longSpec :=
  (Satake bc).val.codRestrict _ (by
    intro p
    refine ⟨p.property.1,?_⟩
    intro w hw t
    have hs := p.property.2 switch (Or.inl rfl)
    have hi := p.property.2 invert (Or.inr rfl)
    rcases hw with rfl | h
    · exact hs t
    · change w = invert ∘ switch ∘ invert at h
      subst w
      exact (hi _).trans ((hs _).trans (hi _)))

def standard : SpectralMap longSpec (glSpec (Fin 4)) :=
  toGL four four_regular (by
    intro w hw t
    rcases hw with rfl | h
    · exact signed _ (Or.inl rfl) t
    · change w = invert ∘ switch ∘ invert at h
      subst w
      obtain ⟨a,ha⟩ := signed invert (Or.inr rfl) (switch (invert t))
      obtain ⟨b,hb⟩ := signed switch (Or.inl rfl) (invert t)
      obtain ⟨c,hc⟩ := signed invert (Or.inr rfl) t
      exact ⟨(a.trans b).trans c,by simp only [Function.comp_apply,ha,hb,hc];rfl⟩)

theorem compatibility : pull.comp spTransfer.pull = standard.pull := rfl

def xi (Γ : Type) [Group Γ] := LHom.split Γ so4Inclusion

theorem ellEmbedding (Γ : Type) [Group Γ] : Function.Injective (xi Γ).hom :=
  LHom.injective _ mono

theorem transfer_on_slice {Γ : Type} [Group Γ] (σ : Γ) (t : Tor (Fin 2)) (p : Satake bc) :
    (xi Γ).hom ⟨tor t,σ⟩ = ⟨torSO t,σ⟩ ∧ (pull p).val t = p.val t :=
  ⟨congrArg (fun g => (⟨g,σ⟩ : LGroup (1 : Γ →* MulAut SO₅))) (torus t),rfl⟩

/-- An orientation reversing symmetry of the four-dimensional block. -/
def swapMat : Spin.M := !![1,0,0,0;0,0,1,0;0,1,0,0;0,0,0,1]

theorem swap_sq : swapMat * swapMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem swap_det : swapMat.det = -1 := by
  rw [det_succ_column_zero,Fin.sum_univ_four]
  simp [swapMat,det_fin_three]

def swapUnit : GLc (Fin 4) := ⟨swapMat,swapMat,swap_sq,swap_sq⟩

theorem swap_iso : swapUnit ∈ isometries orth := by
  change swapMatᵀ * orth * swapMat = orth
  ext i j
  rw [Spin.pairing]
  fin_cases i <;> fin_cases j <;> simp [swapMat,orth]

def outer : SO₅ := by
  let A := (-1 : Matrix Unit Unit ℂ)
  let M := block A swapMat
  have h : M*M = 1 := by
    rw [show M = block A swapMat by rfl,block_mul,swap_sq]
    simp [A,block]
  let g : GLc Five := ⟨M,M,h,h⟩
  refine ⟨g,(block_iso 1 orth A swapMat).mpr ⟨by simp [A],swap_iso⟩,Units.ext ?_⟩
  change (↑(GeneralLinearGroup.det g) : ℂ) = 1
  rw [GeneralLinearGroup.val_det_apply]
  change M.det = 1
  simp [M,A,block,det_fromBlocks_zero₂₁,swap_det,det_unique]

theorem outer_square : outer * outer = 1 := Subtype.ext (Units.ext outer.val.val_inv)

def theta : MulAut SO₄ := by
  let f : SO₄ → SO₄ := fun x =>
    ⟨swapUnit*x.val*swapUnit,
     (isometries orth).mul_mem ((isometries orth).mul_mem swap_iso x.property.1) swap_iso,
     Units.ext (by
       change (swapMat * x.val.val * swapMat).det = 1
       rw [det_mul,det_mul,swap_det,Blocks.det_one]
       simp)⟩
  have sq : swapUnit*swapUnit = 1 := Units.ext swap_sq
  have inv : Function.Involutive f := by
    intro x
    apply Subtype.ext
    change swapUnit*(swapUnit*x.val*swapUnit)*swapUnit = x.val
    rw [← mul_assoc,← mul_assoc,sq,one_mul,mul_assoc,sq,mul_one]
  exact ⟨⟨f,f,inv,inv⟩,fun x y => Subtype.ext (by
    change swapUnit*(x.val*y.val)*swapUnit = swapUnit*x.val*swapUnit*(swapUnit*y.val*swapUnit)
    simp only [mul_assoc]
    rw [← mul_assoc swapUnit swapUnit,sq,one_mul])⟩

theorem outer_action (x : SO₄) : outer * so4Inclusion x = so4Inclusion (theta x) * outer := by
  apply Subtype.ext
  apply Units.ext
  change block (-1 : Matrix Unit Unit ℂ) swapMat * block 1 x.val.val =
    block (1 : Matrix Unit Unit ℂ) (swapMat*x.val.val*swapMat) * block (-1) swapMat
  rw [block_mul,block_mul, mul_one,one_mul,mul_assoc _ swapMat,swap_sq,mul_one]

theorem theta_torus (t : Tor (Fin 2)) : theta (tor t) = tor (invert t) := by
  apply Subtype.ext
  apply Units.ext
  change swapMat * (diag (four t)).val * swapMat = (diag (four (invert t))).val
  rw [diag_val,diag_val]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [swapMat,four,invert]

theorem theta_square : theta*theta = 1 := by
  apply MulEquiv.ext
  intro x
  apply mono
  have e (y : SO₄) : so4Inclusion (theta y) = outer * so4Inclusion y * outer := by
    rw [outer_action,mul_assoc,outer_square,mul_one]
  change so4Inclusion (theta (theta x)) = so4Inclusion x
  rw [e,e,← mul_assoc,← mul_assoc,outer_square,one_mul,mul_assoc,outer_square,mul_one]

def quadratic : ℤˣ →* MulAut SO₄ where
  toFun ε := if ε = 1 then 1 else theta
  map_one' := by simp
  map_mul' ε η := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [h,theta_square]

def sectionW : ℤˣ →* SO₅ where
  toFun ε := if ε = 1 then 1 else outer
  map_one' := by simp
  map_mul' ε η := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [h,outer_square]

theorem section_action (ε : ℤˣ) (x : SO₄) :
    sectionW ε * so4Inclusion x = so4Inclusion (quadratic ε x) * sectionW ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · exact outer_action x

def twistedXi : LHom quadratic (1 : ℤˣ →* MulAut SO₅) where
  hom :=
    { toFun := fun x => ⟨so4Inclusion x.left * sectionW x.right,x.right⟩
      map_one' := by ext <;> simp
      map_mul' := by
        intro x y
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
            MonoidHom.one_apply, MulAut.one_apply]
          rw [mul_assoc, mul_assoc, ← mul_assoc _ (so4Inclusion y.left), section_action]
          simp only [mul_assoc]
        · rfl }
  over _ := rfl
  dual := so4Inclusion
  fiber z := by ext <;> simp

theorem twistedEmbedding : Function.Injective twistedXi.hom := twistedXi.injective mono

theorem twisted_stability (ε : ℤˣ) : Commute (twistedXi.cocycle ε) s14 := by
  change Commute (so4Inclusion 1 * sectionW ε) s14
  rw [map_one,one_mul]
  rcases Int.units_eq_one_or ε with rfl|rfl
  · rw [map_one]; exact Commute.one_left _
  · change Commute outer s14
    apply Subtype.ext
    apply Units.ext
    change block (-1 : Matrix Unit Unit ℂ) swapMat * signMat Unit (Fin 4) =
      signMat Unit (Fin 4) * block (-1) swapMat
    exact (commutes_iff _).mpr rfl

end D2

end LanglandsGroups.EndoscopyLGroup
