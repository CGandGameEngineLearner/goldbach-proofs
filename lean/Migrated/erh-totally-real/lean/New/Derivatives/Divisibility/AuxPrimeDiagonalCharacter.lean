import New.Derivatives.Divisibility.AuxPrimeDieudonne

/-! # The scalar subgroup of the auxiliary residue torus -/

noncomputable section

open New NumberField
open scoped Classical

namespace ERH.AuxPrimeDieudonne

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- The prime-field diagonal in the product of residue unit groups acts by the same
Teichmüller scalar at every complex embedding. -/
theorem auxFullTorus_diagonal (P : Parameters k) (s : ℕ) [PadicPlace P.d] (a : (ZMod P.d)ˣ) :
    ∃ η : auxFullTorus P s, ∀ σ : P.E s →+* ℂ, embAuxTorusWeight P s σ η = teichmullerZMod P.d a := by
  let scalar (w : AuxPlace P s) : ZMod P.d →+* 𝓞 (P.E s) ⧸ w.1.asIdeal := by
    letI := w.1.charP_quotient ((mem_finPlacesAbove_iff P.d_prime).1 w.2)
    exact ZMod.castHom dvd_rfl _
  let η : auxFullTorus P s := fun w ↦ Units.map (scalar w).toMonoidHom a
  refine ⟨η, fun σ ↦ ?_⟩
  let z := embAuxTorusWeight P s σ η
  have mem : (z : ℂ_[P.d]) ∈ valRingCp P.d := (embAuxTorusWeight_norm_eq_one P s σ η).le
  let n := a.val.val
  let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp P.d))
  have torsion : z ^ Fintype.card (auxFullTorus P s) = 1 := by
    exact ((embAuxTorusWeight P s σ).map_pow η _).symm.trans
      ((congrArg (embAuxTorusWeight P s σ) (show η ^ Fintype.card (auxFullTorus P s) = 1 from pow_card_eq_one)).trans (map_one _))
  change z = teichmullerLift φ a
  refine teichmullerLift_unique φ a (ζ := z) mem (coprime_card_auxFullTorus P s) torsion ?_
  have lift (w : AuxPlace P s) : Ideal.Quotient.mk w.1.asIdeal (n : 𝓞 (P.E s)) = (η w).val := by
    calc Ideal.Quotient.mk w.1.asIdeal (n : 𝓞 (P.E s)) = (n : 𝓞 (P.E s) ⧸ w.1.asIdeal) :=
           map_natCast (Ideal.Quotient.mk w.1.asIdeal) n
         _ = scalar w (n : ZMod P.d) := (map_natCast (scalar w) n).symm
         _ = (η w).val := congrArg (scalar w) (ZMod.natCast_zmod_val a.val)
  let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ),
    (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
  have close := embAuxTorusWeight_spec P s σ η (n : 𝓞 (P.E s)) (lift w)
  have nz : ‖(z : ℂ_[P.d]) - (n : ℂ_[P.d])‖ < 1 := by simpa [z] using close
  let z₀ : valRingCp P.d := ⟨(z : ℂ_[P.d]), mem⟩
  have equal : IsLocalRing.residue (valRingCp P.d) z₀ =
      IsLocalRing.residue (valRingCp P.d) (n : valRingCp P.d) := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
    exact nz.ne
  exact equal.trans ((map_natCast (IsLocalRing.residue _) n).trans
    ((map_natCast φ n).symm.trans (congrArg φ (ZMod.natCast_zmod_val a.val))))

end ERH.AuxPrimeDieudonne
