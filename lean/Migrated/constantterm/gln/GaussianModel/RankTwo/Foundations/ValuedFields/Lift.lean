-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import GaussianModel.RankTwo.Foundations.ValuedFields.Support

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {A B : K.Sub ι} {Y Z : K.Mod ι} {F : K.Res.Sub ι} {S U : Set Site} {t : ℝ}

theorem exists_red_le (h : F ≤ red B) : ∃ X ≤ B, red X = F := by
  obtain ⟨C, -, c⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := red B))
  obtain ⟨C, rfl⟩ := red_surjective C
  obtain ⟨X, rfl⟩ := red_surjective F
  have e := red_sup_of_disjoint' (c.disjoint.mono_left h)
  refine ⟨(X ⊔ C) ⊓ B, inf_le_right, ?_⟩
  rw [red_inf_of_codisjoint' (e ▸ c.symm.codisjoint.mono_left le_sup_right), e, sup_inf_assoc_of_le _ h, c.symm.inf_eq_bot, sup_bot_eq]

theorem exists_lift_ge (l : lat A ≤ Y) (h : red A ≤ F) (h' : F ≤ fib Y) : ∃ X, A ≤ X ∧ lat X ≤ Y ∧ red X = F := by
  obtain ⟨C, -, c, d, e, -⟩ := rich_top.exists_compl_in (auxiliaryOperator_top (X := red A)) (N := F) trivial
  obtain ⟨B, b, r⟩ := exists_lat_le Y
  obtain ⟨C, m, rfl⟩ := exists_red_le (r ▸ c.trans h')
  have r := red_sup_of_disjoint' (disjoint_iff.2 d)
  exact ⟨A ⊔ C, le_sup_left, lat_sup r ▸ sup_le l ((lat_mono m).trans b), by rwa [inf_eq_left.2 h, ← r] at e⟩

theorem exists_lift (h : F ≤ fib Y) : ∃ X, lat X ≤ Y ∧ red X = F := by simpa using exists_lift_ge (A := ⊥) (by simp) (by simp) h

theorem exists_red_between (l : A ≤ B) (h : red A ≤ F) (h' : F ≤ red B) : ∃ X, A ≤ X ∧ X ≤ B ∧ red X = F := by
  simpa using exists_lift_ge (Y := sub B) (by simpa) h (by simpa)

theorem exists_lift_fresh (cS : S.Countable) (cU : U.Countable) (y : Lies S Y) (o : On S F) (h : F ≤ fib Y) :
    ∃ (X : K.Sub ι) (T : Set Site), T.Countable ∧ Disjoint S T ∧ Disjoint U T ∧ On (S ∪ T) X ∧ lat X ≤ Y ∧ red X = F := by
  obtain ⟨X, l, e⟩ := exists_lift h
  obtain ⟨g, T, f, c, d, d', x⟩ := exists_perm_fresh cS cU X
  exact ⟨_, T, c, d, d', x, by simpa [Lies.fixed y f] using (move g).mono l, by simp [e, On.fixed o f]⟩

end RankTwoForms.ValuedField
