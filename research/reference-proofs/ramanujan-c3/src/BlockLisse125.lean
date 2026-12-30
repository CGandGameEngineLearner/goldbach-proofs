import SimpleRestrict125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {L : Submodule ℂ (Fin m → ℂ)} (hl : SimpleBlock (labelAction s) L)
    (χ : absoluteGaloisGroup F →* ℂ)

open IsLocalRing
theorem all_inertia_constants (A : ValuationSubring (AlgebraicClosure F)) (g : A.inertiaSubgroup F) :
    FixesConstants g.val.val := by
  intro q n _ hn x hx
  let z : A := ⟨x,periodic_mem A x _ hn hx⟩
  let y := g.val • z
  have e : residue A y = residue A z := by
    have h : residueAction F A g.val = 1 := g.property
    exact DFunLike.congr_fun h (residue A z)
  apply sub_eq_zero.mp
  apply periodic_zero A (y-z) (q^n) hn
  · change (galAct g.val.val x - x)^(q^n) = _
    rw [sub_pow_expChar_pow,← map_pow,hx]
    rfl
  · rw [map_sub,e,sub_self]

theorem NormalizesBlock.ramification (h : NormalizesBlock s hl χ) :
    Set.Finite {v : Place F | ¬ UnramifiedAt (shiftedBlock s hl χ).toHomUnits v} := by
  apply s.ramification.subset
  intro v hv hu
  apply hv
  intro A hA g
  apply Units.ext
  change (χ g.val.val)⁻¹ • blockAction hl.1 g.val.val = 1
  rw [h.2.1 _ (all_inertia_constants A g),inv_one,one_smul]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (s.σ g.val.val).val.val x.val = x.val
  rw [hu A hA g];rfl

theorem NormalizesBlock.continuous (h : NormalizesBlock s hl χ)
    (x : L) (l : L →ₗ[ℂ] ℂ) :
    Continuous (fun g => ι.symm (l (shiftedBlock s hl χ g x))) := by
  obtain ⟨f,hf⟩ := l.exists_extend
  have hn (g) : ι.symm (χ g) ≠ 0 := (map_ne_zero _).mpr ((Group.isUnit g).map χ).ne_zero
  apply ((h.1.inv₀ hn).mul (s.continuous x.val f)).congr
  intro g
  change _ = ι.symm (l ((χ g)⁻¹ • (blockAction hl.1 g x)))
  rw [map_smul,smul_eq_mul,map_mul,map_inv₀,← LinearMap.congr_fun hf]
  rfl

#print axioms NormalizesBlock.ramification
#print axioms NormalizesBlock.continuous
