import New.Derivatives.Vacuum.YuanZhangMarkedBridge

/-! # The inverse chart derivative in the marked coordinates of each conjugate

A complex fibre may have its own CM field, marking, lattice and Weil datum.
Its Fock scale in an algebraic chart is the inverse derivative in the
normalised coordinate. Expressed in the original CM coordinate its squared
norm is π times the polarisation coefficient times the squared inverse derivative.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov
open scoped Classical
namespace ERH.Colmez

variable {L : Type} [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {σ : L →+* ℂ}
  {B : Over (Spec (of ℂ))} [AddObj B] [ModuleObj O B]
  {p : (Over.map (complexBase σ)).obj B ⟶ A}
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {w : ι → Γ(A.left,V)}
  {m : O → Matrix ι ι (of L)}
  {E : Type} [Field E] [CMType E] [WeilData E]

/-- The actual chart derivative for a chosen uniformisation, indexed by the
marking of this fibre. Its value at the original CM coordinate includes the
Weil scale. -/
theorem periodDatum_of_conjugate_fock (hz : IsLieChart A (genericBase L) V w m)
    (hp : IsGroupBaseChange (complexBase σ) (R := O) p)
    (u : Uniformisation B (InfinitePlace E × Unit → ℂ)) (lat : u.lattice = realLattice E Unit)
    (mark : ι ≃ InfinitePlace E × Unit) (χ : O → InfinitePlace E × Unit → ℂ)
    (hm : ∀ a, ((m a).submatrix mark.symm mark.symm).map σ = Matrix.diagonal (χ a))
    (act : ∀ a v, u.expMap ((Matrix.diagonal (χ a)).mulVec v) = a • u.expMap v)
    (sep : ∀ i j, i ≠ j → ∃ a, χ a i ≠ χ a j) :
    let e := (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
    let J := fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w i) (of ℂ) (e v).left) 0
    let t := fun i ↦ (J i (Pi.single (mark i) 1))⁻¹
    (∀ i, t i ≠ 0) ∧ IsPeriodDatum A w σ (Matrix.diagonal t) 1 ∧
      ∀ i, ‖t i‖ ^ 2 = Real.pi * (2 * (Φ (mark i).1 (WeilData.j : E)).im) *
        ‖(J i (weilScale E () (mark i).1 • Pi.single (mark i) 1))⁻¹‖ ^ 2 := by
  intro e J t
  obtain ⟨hn, hper⟩ := isPeriodDatum_diagonal_one_of_realLattice (hz.reindex mark.symm) hp u lat χ hm act sep
  have ht (i) : t i ≠ 0 := by simpa [t, J, e, Function.comp_apply] using hn (mark i)
  refine ⟨ht, ?_, fun i ↦ ?_⟩
  · have h := hper.reindex mark
    have hw : (w ∘ mark.symm) ∘ mark = w := by ext i; simp
    rw [hw] at h
    convert h using 1
    ext i j
    by_cases hij : i = j
    · subst j
      simp [t, J, e, Matrix.submatrix_apply, Function.comp_apply]
    · simp [hij, Matrix.submatrix_apply, Matrix.diagonal, mark.injective.ne hij]
  · let b := weilScale E () (mark i).1
    have hs := norm_weilScale_sq (E := E) (mark i).1
    change ‖b‖ ^ 2 = _ at hs
    have hscale : Real.pi * (2 * (Φ (mark i).1 (WeilData.j : E)).im) = ‖b‖ ^ 2 := by linarith
    have pos : 0 < (Φ (mark i).1 (WeilData.j : E)).im := WeilData.im_pos _
    have hb : b ≠ 0 := by
      intro h
      rw [h, norm_zero, zero_pow (by decide)] at hs
      exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) pos).ne' hs.symm
    have cancel : ‖b‖ ^ 2 * ‖b⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, mul_inv_cancel₀ hb, norm_one, one_pow]
    change ‖(J i (Pi.single (mark i) 1))⁻¹‖ ^ 2 = _ * ‖(J i (b • Pi.single (mark i) 1))⁻¹‖ ^ 2
    rw [hscale, map_smul, smul_eq_mul, mul_inv_rev, norm_mul, mul_pow]
    rw [mul_left_comm, cancel, mul_one]

end ERH.Colmez
