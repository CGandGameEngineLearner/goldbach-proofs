import RemoveChar125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {L : Submodule ℂ (Fin m → ℂ)} (hl : SimpleBlock (labelAction s) L)
    (χ : absoluteGaloisGroup F →* ℂ)

abbrev shiftedBlock := removeChar (blockAction hl.1) χ

def NormalizesBlock : Prop :=
  Continuous (fun g => ι.symm (χ g)) ∧
  (∀ g, FixesConstants g → χ g = 1) ∧
  Set.Finite (Set.range (fun g => LinearMap.det (shiftedBlock s hl χ g)))

theorem normalized_blocks (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w) :
    ∃ c, NormalizesBlock s hl c := by
  have hg := geometric_det_of_unramified s k Y
    Conjectures.GeneralizedRamanujan.UnramifiedGeometricImage L hl
  let _ : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hl.2.1
  obtain ⟨c,hc,hf,he⟩ := determinant_twist ι (blockCharacter s hl.1)
    (finrank ℂ L) Module.finrank_pos (block_continuous s hl.1) hg
  refine ⟨c,hc,hf,?_⟩
  simp only [shiftedBlock,remove_det]
  exact he

theorem NormalizesBlock.unit (h : NormalizesBlock s hl χ) (a : absoluteGaloisGroup F) :
    ‖ι.symm (χ a)‖ = 1 := by
  let _ : CompactSpace (absoluteGaloisGroup F) := KummerWork.compact_aut F
  exact compact_norm_unit (ι.symm.toMonoidHom.comp χ) h.1 a

theorem NormalizesBlock.inertia (h : NormalizesBlock s hl χ)
    {v : Ramanujan.Place F} (p : PlaceLift v) (a : p.frame.degree.ker) :
    shiftedBlock s hl χ (p.toGlobal a.val) = blockAction hl.1 (p.toGlobal a.val) := by
  change (χ (p.toGlobal a.val))⁻¹ • blockAction hl.1 (p.toGlobal a.val) = _
  rw [h.2.1 _ (inertia_fixes_constants p a),inv_one,one_smul]

#print axioms normalized_blocks
#print axioms NormalizesBlock.unit
#print axioms NormalizesBlock.inertia
