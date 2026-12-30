import Grade149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

open AmbientModels
theorem tri_eq : tri C = ⨆ w, component C w := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro X (⟨w,h⟩|⟨w,h⟩|a)
    · exact Submodule.mem_iSup_of_mem w (Submodule.subset_span (Or.inl h : tagged C w X))
    · exact Submodule.mem_iSup_of_mem (-w) (Submodule.subset_span
        (Or.inr (Or.inl (by rw [neg_neg];exact h)) : tagged C (-w) X))
    · exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span
        (Or.inr (Or.inr ⟨rfl,a⟩) : tagged C 0 X))
  · apply iSup_le
    intro w
    apply Submodule.span_mono
    rintro X (a|b|⟨_,h⟩)
    · exact Or.inl ⟨_,a⟩
    · exact Or.inr (Or.inl ⟨_,b⟩)
    · exact Or.inr (Or.inr h)

def turn (D : BasedDual G B r) (t : SplitPoints r ℂ) : DoubleMat m →ₗ[ℂ] DoubleMat m where
  toFun X := (coordChange (D.target.t t) X.1,
    (coordChange (D.target.t (barT t)⁻¹) X.2ᴴ)ᴴ)
  map_add' := by intros;simp
  map_smul' := by intros;simp

theorem turn_eigen {w X} (h : homogeneous D w X) (t : SplitPoints r ℂ) :
    turn D t X = (wtEval w t : ℂ) • X := by
  apply Prod.ext
  · exact h.1.2 t
  · change (actMatrix _ X.2ᴴ)ᴴ = (wtEval w t : ℂ) • X.2
    have e : wtEval (-w) (barT t)⁻¹ = wtEval w (barT t) := by
      simp [wtEval]
    rw [h.2.2,e,bar_weight,Matrix.conjTranspose_smul]
    change star (star (wtEval w t : ℂ)) • X.2ᴴᴴ = _
    simp

theorem different {x y : Weight r} (h : x ≠ y) :
    ∃ t : SplitPoints r ℂ, (wtEval x t : ℂ) ≠ (wtEval y t : ℂ) := by
  obtain ⟨t,ht⟩ := weight_onto (sub_ne_zero.mpr h) (Units.mk0 (2 : ℂ) (by norm_num))
  refine ⟨t,fun e => ?_⟩
  have k : wtEval (x-y) t = wtEval x t / wtEval y t := by
    simp [wtEval,_root_.zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  rw [k,Units.ext e,div_self'] at ht
  have eq := congrArg Units.val ht
  norm_num at eq

#print axioms different
#print axioms turn_eigen
#print axioms tri_eq
