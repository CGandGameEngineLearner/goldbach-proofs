import TraceAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem coord_null_point (hc : ZClosed J) (I : Ideal (Reg m ℂ)) (hi : matrixIdeal J ≤ I)
    (hp : I ≠ ⊤) : ∃ x : J, ∀ p ∈ I, eval (entriesInv x.val) p = 0 := by
  obtain ⟨M,hm,h⟩ := Ideal.exists_le_maximal I hp
  obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
  have he (p : Reg m ℂ) (h' : p ∈ I) : aeval y p = 0 := by
    have e : p ∈ vanishingIdeal ℂ {y} := hy ▸ h h'
    exact e y rfl
  let f := Ideal.Quotient.liftₐ (matrixIdeal J) (aeval y) (fun p h => he p (hi h))
  obtain ⟨x,hx⟩ := coord_points J hc f
  refine ⟨x,fun p h' => ?_⟩
  rw [← at_poly J x p,← hx]
  exact he p h'

def cosetIdeal (a : GLPoints m ℂ) : Ideal (Reg m ℂ) :=
  (matrixIdeal J).comap (bind₁ (leftSlots a)).toRingHom

theorem coset_mem (a : GLPoints m ℂ) (p : Reg m ℂ) :
    p ∈ cosetIdeal J a ↔ ∀ x ∈ J, eval (entriesInv (a*x)) p = 0 := by
  change (∀ x ∈ J, eval (entriesInv x) (bind₁ (leftSlots a) p) = 0) ↔ _
  simp only [eval_leftShift]

theorem separate_coset (hc : ZClosed J) (a : GLPoints m ℂ) (ha : a ∉ J) :
    ∃ p : Reg m ℂ, (∀ x ∈ J, eval (entriesInv x) p = 1) ∧
      ∀ x ∈ J, eval (entriesInv (a*x)) p = 0 := by
  have e : matrixIdeal J ⊔ cosetIdeal J a = ⊤ := by
    by_contra hn
    obtain ⟨x,hx⟩ := coord_null_point J hc _ le_sup_left hn
    have h : a⁻¹*x.val ∈ J := by
      apply hc
      intro p hp
      rw [← eval_leftShift]
      apply hx
      apply (show cosetIdeal J a ≤ matrixIdeal J ⊔ cosetIdeal J a from le_sup_right)
      rw [coset_mem]
      intro b hb
      rw [eval_leftShift,inv_mul_cancel_left]
      exact hp b hb
    exact ha (by simpa using J.mul_mem x.property (J.inv_mem h))
  have h1 : (1 : Reg m ℂ) ∈ matrixIdeal J ⊔ cosetIdeal J a := e.symm ▸ Submodule.mem_top
  obtain ⟨q,hq,p,hp,h⟩ := Submodule.mem_sup.mp h1
  refine ⟨p,fun x hx => ?_,(coset_mem J a p).mp hp⟩
  have t := congrArg (eval (entriesInv x)) h
  rwa [map_add,hq x hx,zero_add,map_one] at t
