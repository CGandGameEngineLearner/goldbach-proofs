import LaurentModes
namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n r : ℕ} {H : Subgroup (GLPoints n K)}

theorem expand_action (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    Matrix.toLin' M v = ∑ i, ∑ j, M i j • Pi.single i (v j) := by
  funext k
  simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.single_apply]

theorem torus_diagonal (T : TorusChart r H) (t : SplitPoints r K) :
    (⨆ z : K, End.eigenspace (Matrix.toLin' (T.t t).val) z) = ⊤ := by
  apply top_unique
  intro v _
  apply of_orbit
  have e : orbit (Matrix.toLin' (T.t t).val) v =
      ∑ i, ∑ j, fun m : ℕ => (T.t (t ^ m)).val i j • Pi.single i (v j) := by
    funext m
    simp only [orbit,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,map_pow,
      Units.val_pow_eq_pow_val,← Matrix.toLin'_pow]
    exact expand_action _ v
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    laurent_modes _ (T.regular i j) t _
