import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

theorem Conjectures.Bsd.ClosureEctowerCountableCountableOfEntries : (∀ {ι κ C S : Type} [Countable ι] [Countable κ] [SetLike S (Quaternion ℝ)] {P : Conjectures.Bsd.SeedEcTower.QMat ι κ → Prop} (K : ι → κ → Set (Quaternion ℝ)) [∀ i j, Countable (K i j)] (h : ∀ A, P A → ∀ i j, A i j ∈ K i j), Countable {A // P A}) := by
  classical
  intro ι κ C S _ _ _ P K _ h
  let Code := Σ s : Finset ι, Σ t : Finset κ, ∀ i : s, ∀ j : t, K i j
  let read : Code → ι → κ → Quaternion ℝ := fun z i j =>
    if hi : i ∈ z.1 then
      if hj : j ∈ z.2.1 then (z.2.2 ⟨i,hi⟩ ⟨j,hj⟩).val else 0
    else 0
  have : Countable Code := by unfold Code; infer_instance
  have : Countable (Set.range read) := (Set.countable_range read).to_subtype
  have rep (A : {A // P A}) : (fun i j => A.val i j) ∈ Set.range read := by
    obtain ⟨s,t,hs⟩ := A.val.isFinite
    refine ⟨⟨s,t,fun i j => ⟨A.val i j,h _ A.prop i j⟩⟩,?_⟩
    funext i j
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ t
      · simp [read,hi,hj]
      · have hz : A.val i j = 0 := by
          by_contra ne
          exact hj (hs ne).2
        simp [read,hi,hj,hz]
    · have hz : A.val i j = 0 := by
        by_contra ne
        exact hi (hs ne).1
      simp [read,hi,hz]
  apply Function.Injective.countable (f := fun A : {A // P A} =>
    (⟨fun i j => A.val i j,rep A⟩ : Set.range read))
  intro A B e
  have h' : (fun i j => A.val i j) = fun i j => B.val i j := congrArg Subtype.val e
  exact Subtype.ext (Conjectures.Bsd.SeedEcTower.QMat.ext (fun i j =>
    congrFun (congrFun h' i) j))
