import Conjectures.LanglandsBridges.Assembly.LiuV4.ChartIso
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
variable {F E I J K N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm I} {τ : G F →* Equiv.Perm K}
  {S : Set (MvPolynomial (ICv.Z I) ℤ)} {T : Set (MvPolynomial (ICv.Z K) ℤ)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U K (B F))}
  {b : J → M I (B F)} {c : N → M K (B F)}
  (e : B F →+* E)


theorem chartExists (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (d : G F → U I (B F)) (σ : G F →* Equiv.Perm I) (j : U I E) :
    ∃ A, Chart e S d σ j A := by
  let := e.toAlgebra
  obtain ⟨P,hP⟩ := ICv.groupE e S H hH
  exact ⟨P ⊓ (locG d σ e).comap (MulAut.conj j⁻¹).toMonoidHom,fun x =>
    and_congr (hP x) (by
      change MulAut.conj j⁻¹ x ∈ locG d σ e ↔ _
      rw [MulAut.conj_apply,inv_inv]
      rfl)⟩

omit [T2Space E] in
theorem polyContinuous {A : Subgroup (U I E)} {D : Subgroup (U K E)}
    (f : Pol I K) (u : A → D) (hu : ∀ x, ICv.coord (u x).val = applyP f x.val) :
    Continuous u := by
  have h : Continuous (fun x : A => ICv.coord x.val) := by
    apply continuous_pi
    intro i
    unfold ICv.coord
    split
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
    · exact (Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)).matrix_elem _ _
  have hc (i : ICv.Z K) : Continuous (fun x : A => ICv.coord (u x).val i) := by
    simp_rw [hu,applyP,ICv.ev,MvPolynomial.eval₂_eq_eval_map]
    exact (MvPolynomial.continuous_eval _).comp h
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  exact ⟨continuous_matrix fun i j => hc (true,i,j),continuous_matrix fun i j => hc (false,i,j)⟩
#print axioms polyContinuous
end LiuGlobalTransfer.Extension
