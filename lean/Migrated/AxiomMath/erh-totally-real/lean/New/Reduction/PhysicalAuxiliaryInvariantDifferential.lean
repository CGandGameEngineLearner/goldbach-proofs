import New.Reduction.PhysicalAuxiliaryRamifiedMultiplication

/-! # Invariant differentials in the integral coordinates of the physical CM group -/

noncomputable section

open New MvPowerSeries Finset
open scoped Classical
namespace ERH.JointStageRealization

private def axis {I R : Type} [CommRing R] (v : Fin 2 × I) : MvPowerSeries I R :=
  if v.1 = 0 then X v.2 else 0

private theorem axis_zero {I R : Type} [CommRing R] (v : Fin 2 × I) :
    constantCoeff (axis (R := R) v) = 0 := by simp [axis,apply_ite constantCoeff]

private theorem axis_first {I R : Type} [CommRing R] [Fintype I] (f : MvPowerSeries I R) :
    (rename (Prod.mk (0 : Fin 2)) f).subst axis = f := by
  rw [Cubical.subst_rename _ (hasSubst_of_constantCoeff_zero axis_zero)]
  simp only [axis,ite_true,Function.comp_def,subst_self,id_eq]

private theorem axis_second {I R : Type} [CommRing R] [Fintype I] (f : MvPowerSeries I R) :
    (rename (Prod.mk (1 : Fin 2)) f).subst axis = C (constantCoeff f) := by
  rw [Cubical.subst_rename _ (hasSubst_of_constantCoeff_zero axis_zero)]
  simp only [axis,one_ne_zero,ite_false,Function.comp_def,← Pi.zero_def,subst_zero_eq_C_constantCoeff,map_C,Algebra.algebraMap_self_apply]

private theorem second_derivative {I R : Type} [CommRing R] [Fintype I]
    (f : MvPowerSeries I R) (j : I) :
    pderiv ((1 : Fin 2),j) (rename (Prod.mk (0 : Fin 2)) f + rename (Prod.mk (1 : Fin 2)) f) =
      rename (Prod.mk (1 : Fin 2)) (pderiv j f) := by
  rw [map_add]
  simp only [rename_eq_subst,New.pderiv_subst (.X_comp _),Function.comp_apply,pderiv_X,Pi.single_apply,
    Prod.ext_iff,zero_ne_one,false_and,true_and,ite_false,mul_zero,Finset.sum_const_zero,zero_add]
  simp

/-- All partial derivatives of the strict group logarithm are integral. The matrix used
to change invariant differentials to coordinate differentials is the derivative of the
integral addition law in its second argument, evaluated on the first axis. -/
theorem integral_formalLog_derivative {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    {Z T : I → MvPowerSeries I ℂ_[p]}
    (z₀ : ∀ i, constantCoeff (Z i) = 0)
    (tz : ∀ i, (T i).subst Z = X i)
    (z₁ : ∀ i j, constantCoeff (pderiv i (Z j)) = if j = i then 1 else 0)
    (add : CubicalMultiplication.HasIntegralAddition Z) (i j : I) :
    pderiv i (Z j) ∈ seriesToCp.range := by
  obtain ⟨A,a₀,law⟩ := add
  let V := valRingCp p
  let S := MvPowerSeries I V
  let Cₚ := MvPowerSeries I ℂ_[p]
  let A' (r : I) := seriesToCp (A r)
  have ha : HasSubst A' := (hasSubst_of_constantCoeff_zero a₀).map _
  have ax := hasSubst_of_constantCoeff_zero (axis_zero (I := I) (R := ℂ_[p]))
  have ay := hasSubst_of_constantCoeff_zero (axis_zero (I := I) (R := V))
  have az (r) : constantCoeff ((A' r).subst (axis (R := ℂ_[p]))) = 0 := by
    rw [Cubical.constantCoeff_subst_of_zero axis_zero]
    exact congrArg Subtype.val (a₀ r)
  have law' (r) : (Z r).subst A' = rename (Prod.mk (0 : Fin 2)) (Z r) + rename (Prod.mk (1 : Fin 2)) (Z r) := by
    simpa only [CubicalMultiplication.blockLog,Fin.sum_univ_two] using law r
  have unit (r : I) : (A' r).subst (axis (R := ℂ_[p])) = X r := by
    have hh (l) := congrArg (MvPowerSeries.subst (axis (I := I) (R := ℂ_[p]))) (law' l)
    simp only [subst_comp_subst_apply ha ax,subst_add ax,axis_first,axis_second,z₀,map_zero,add_zero] at hh
    have eqn := congrArg (MvPowerSeries.subst (fun k ↦ (A' k).subst (axis (R := ℂ_[p])))) (tz r)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero z₀)
      (hasSubst_of_constantCoeff_zero az),funext hh,tz,subst_X (hasSubst_of_constantCoeff_zero az)] at eqn
    exact eqn.symm
  let B : Matrix I I S := fun r l ↦ (pderiv ((1 : Fin 2),l) (A r)).subst (axis (R := V))
  let D : Matrix I I Cₚ := fun r l ↦ pderiv l (Z r)
  have Bval (r l) : (pderiv ((1 : Fin 2),l) (A' r)).subst (axis (R := ℂ_[p])) = seriesToCp (B r l) := by
    simp only [B,A',seriesToCp,← New.map_pderiv,map_subst ay]
    congr 1
    funext v
    simp [axis,apply_ite (MvPowerSeries.map _)]
  have right : D * seriesToCp.mapMatrix B = 1 := by
    apply Matrix.ext
    intro r l
    have h := congrArg (fun f ↦ (pderiv ((1 : Fin 2),l) f).subst (axis (R := ℂ_[p]))) (law' r)
    rw [New.pderiv_subst ha,second_derivative,axis_second,z₁, ← coe_substAlgHom ax,map_sum] at h
    simp only [map_mul,substAlgHom_apply,
      subst_comp_subst_apply ha ax,funext unit,subst_self,id_eq,Bval] at h
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ x, pderiv x (Z r) * seriesToCp (B x l)) = _
    simpa [apply_ite C] using h
  have constD : constantCoeff.mapMatrix D = 1 := by
    apply Matrix.ext
    intro r l
    change constantCoeff (pderiv l (Z r)) = _
    rw [z₁,Matrix.one_apply]
  have B₀ : constantCoeff.mapMatrix B = 1 := by
    have h := congrArg constantCoeff.mapMatrix right
    rw [map_mul,constD,one_mul,map_one] at h
    apply Matrix.ext
    intro r l
    apply Subtype.ext
    have he := congrFun (congrFun h r) l
    change constantCoeff (seriesToCp (B r l)) = _ at he
    rw [seriesToCp,constantCoeff_map,Matrix.one_apply] at he
    rw [Matrix.one_apply]
    change ((constantCoeff (B r l) : V) : ℂ_[p]) = _
    split_ifs at he ⊢ <;> exact he
  have det : IsUnit B.det :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [RingHom.map_det,B₀,Matrix.det_one]; exact isUnit_one)
  have left : D = seriesToCp.mapMatrix B⁻¹ := by
    calc D = D * seriesToCp.mapMatrix (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B det,map_one,mul_one]
         _ = _ := by rw [map_mul,← Matrix.mul_assoc,right,one_mul]
  exact ⟨B⁻¹ j i, (congrFun (congrFun left j) i).symm⟩

end ERH.JointStageRealization
