import GeomExponent125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field DegreeRoot
noncomputable section
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (δ : absoluteGaloisGroup F →* ℂ)

theorem determinant_twist (d : ℕ) (hd : 0 < d)
    (hc : Continuous (fun x => ι.symm (δ x))) (hg : Set.Finite (δ '' {g | FixesConstants g})) :
    ∃ χ : absoluteGaloisGroup F →* ℂ, Continuous (fun x => ι.symm (χ x)) ∧
      (∀ g, FixesConstants g → χ g = 1) ∧
      Set.Finite (Set.range (fun g => δ g / (χ g)^d)) := by
  let _ : CompactSpace (absoluteGaloisGroup F) := KummerWork.compact_aut F
  obtain ⟨m,hm,he⟩ := geom_exponent δ hg
  let A := (ι.symm.toMonoidHom.comp (δ^m)).toHomUnits
  have ha (g) : (A g).val = ι.symm (δ g ^ m) := rfl
  have ht : Continuous (fun x => (A x).val) := by
    simp_rw [ha,map_pow]
    exact hc.pow m
  obtain ⟨f,hf⟩ := local_root (PadicAlgCl ℓ) (d*m) (Nat.mul_pos hd hm)
  let χ := ι.toMonoidHom.comp ((Units.coeHom _).comp (f.comp A))
  have eq (x) : χ x = ι (f (A x)).val := rfl
  refine ⟨χ,?_,?_,?_⟩
  · simp_rw [eq,RingEquiv.symm_apply_apply]
    exact continuous_pull A ht hf
  · intro g h
    have e : A g = 1 := Units.ext (by rw [ha,he g h,map_one];rfl)
    rw [eq,e,map_one,Units.val_one,map_one]
  rw [← Set.image_univ]
  apply finite_of_power _ _ m hm
  apply ((finite_error A ht hf).image (fun z => ι z.val)).subset
  rintro _ ⟨g,_,rfl⟩
  refine ⟨_,⟨g,rfl⟩,?_⟩
  dsimp only
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,ha,map_div₀,map_pow ι,
    RingEquiv.apply_symm_apply,div_pow,eq,pow_mul]

#print axioms determinant_twist
