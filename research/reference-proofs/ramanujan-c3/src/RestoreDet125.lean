import BlockLisse125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {L : Submodule ℂ (Fin m → ℂ)} (hl : SimpleBlock (labelAction s) L)
    (χ : absoluteGaloisGroup F →* ℂ)

theorem NormalizesBlock.complex_unit (h : NormalizesBlock s hl χ)
    (g : absoluteGaloisGroup F) (hg : ‖blockCharacter s hl.1 g‖ = 1) : ‖χ g‖ = 1 := by
  let _ : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hl.2.1
  let δ : absoluteGaloisGroup F →* ℂ := LinearMap.det.comp (shiftedBlock s hl χ)
  let H := δ.toHomUnits.range
  have hfin : (Set.range fun z : H => (z.val : ℂ)).Finite := by
    apply h.2.2.subset
    rintro _ ⟨⟨z,a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  let _ : Finite (Set.range fun z : H => (z.val : ℂ)) := hfin
  let _ : Finite H := Finite.of_injective (Set.rangeFactorization (fun z : H => (z.val : ℂ)))
    (fun _ _ e => Subtype.ext (Units.ext (congrArg Subtype.val e)))
  let x : H := ⟨δ.toHomUnits g,g,rfl⟩
  have eq : δ g ^ Nat.card H = 1 :=
    (Units.val_pow_eq_pow_val (δ.toHomUnits g) (Nat.card H)).symm.trans
      (congrArg (fun z : H => (z.val : ℂ)) (show x ^ Nat.card H = 1 from pow_card_eq_one'))
  have e : ‖δ g‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one Nat.card_pos.ne').mp
    (by rw [← norm_pow,eq,norm_one,one_pow])
  change ‖LinearMap.det (removeChar (blockAction hl.1) χ g)‖ = 1 at e
  rw [remove_det,norm_div,norm_pow,show ‖LinearMap.det (blockAction hl.1 g)‖ = 1 from hg,
    one_div,inv_eq_one] at e
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (Module.finrank_pos (R := ℂ) (M := L)).ne').mp
    (e.trans (one_pow _).symm)

#print axioms NormalizesBlock.complex_unit
