import Conjectures.LanglandsBridges.Assembly.LiuV4.DualJordan
namespace LiuGlobalTransfer.Dual
open PinEquivariant
set_option maxHeartbeats 4000000
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}
def Defined (K : Type) [Field K] [Algebra K k] (W : Set Γ) (ρ : Γ → G) :=
  ∃ A : Subalgebra K k, FiniteDimensional K A ∧ ∀ g ∈ W, ∀ i j, (ρ g).val.val i j ∈ A

-- Coefficient extension adapted from AC.coeffComp, allowing different dimensions.
theorem definedMap (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
    (W : Subgroup Γ) (e : G ≃* H) (he : Poly e) (ρ : Γ → G)
    (hc : Cocy W σ ρ) (hd : Defined K W ρ) : Defined K W (e ∘ ρ) := by
  classical
  obtain ⟨A,ha,hA⟩ := hd
  have hu : (ρ 1).val.val = 1 := by
    have h := hc 1 W.one_mem 1 W.one_mem
    rw [one_mul,map_one] at h
    have hh : ρ 1 = ρ 1 * ρ 1 := ext h
    have h1 : ρ 1 = 1 := mul_left_cancel (hh.symm.trans (mul_one _).symm)
    rw [h1];rfl
  have hi (g) (hg : g ∈ W) : (ρ g).val.inv = act (σ g) (ρ g⁻¹).val.val := by
    have h := hc g hg _ (W.inv_mem hg)
    rw [mul_inv_cancel,hu] at h
    have t := congrArg (fun y => (ρ g).val.inv * y) h
    rw [mul_one,←mul_assoc,Units.inv_val,one_mul] at t
    exact t
  choose b hb using he
  have hfg : A.FG := Subalgebra.fg_of_fg_toSubmodule
    (Module.Finite.iff_fg (N := A.toSubmodule) |>.mp ha)
  obtain ⟨s,hs⟩ := hfg
  let C : Set k := ⋃ i, ((b i).coeffs : Set k)
  have hC : C.Finite := Set.finite_iUnion fun i => (b i).coeffs.finite_toSet
  let R := Algebra.adjoin K ((s : Set k) ∪ C)
  have hAR : A ≤ R := by rw [←hs];exact Algebra.adjoin_mono Set.subset_union_left
  refine ⟨R,Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.union hC)
    (fun z _ => Algebra.IsIntegral.isIntegral z),?_⟩
  intro g hg i j
  change ICv.coord (e (ρ g)).val (true,i,j) ∈ R
  rw [hb]
  apply MvPolynomial.eval_mem
  · intro d hm
    exact Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr
      ⟨(true,i,j),MvPolynomial.mem_coeffs_iff.mpr ⟨d,hm,rfl⟩⟩))
  · rintro ⟨s,a,b⟩
    cases s
    · change (ρ g).val.inv a b ∈ R
      rw [hi g hg]
      exact hAR (hA _ (W.inv_mem hg) _ _)
    · exact hAR (hA g hg a b)

variable [TopologicalSpace Γ] [TopologicalSpace k] [IsTopologicalDivisionRing k]
def Geom (U : Set Γ) (ρ : Γ → G) := ∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) U

theorem geomMap (U : Set Γ) (e : G ≃* H) (he : Poly e) (ρ : Γ → G)
    (h : Geom U ρ) : Geom U (e ∘ ρ) := by
  have hv : ContinuousOn (fun g => (ρ g).val.val) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j => continuousOn_iff_continuous_domRestrict.mp (h i j)
  have hi : ContinuousOn (fun g => (ρ g).val.inv) U := by
    intro g hg
    have hh : ContinuousAt Inv.inv (ρ g).val.val := continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : k → k) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (ρ g).val.isUnit).ne_zero)
    have eq : (fun a => (ρ a).val.inv) = Inv.inv ∘ (fun a => (ρ a).val.val) :=
      funext fun a => (Matrix.inv_eq_right_inv (ρ a).val.val_inv).symm
    rw [eq]
    exact hh.comp_continuousWithinAt (f := fun a => (ρ a).val.val) (hv g hg)
  have hc : ContinuousOn (fun g => ICv.coord (ρ g).val) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_pi
    rintro ⟨s,i,j⟩
    cases s
    · exact (continuousOn_iff_continuous_domRestrict.mp hi).matrix_elem i j
    · exact (continuousOn_iff_continuous_domRestrict.mp hv).matrix_elem i j
  intro i j
  obtain ⟨P,hP⟩ := he (true,i,j)
  change ContinuousOn (fun g => ICv.coord (e (ρ g)).val (true,i,j)) U
  simp_rw [hP]
  exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
#print axioms definedMap
#print axioms geomMap
end LiuGlobalTransfer.Dual
