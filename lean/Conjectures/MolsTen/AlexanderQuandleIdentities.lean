import Mathlib



theorem Conjectures.MolsTen.AlexanderQuandleIdentities : (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (t : R), IsUnit (1 - t) → (∀ x : M, (1 - t) • x + t • x = x) ∧ (∀ y : M, Function.Bijective (fun x : M => (1 - t) • x + t • y)) ∧ (∀ x y z : M, (1 - t) • ((1 - t) • x + t • y) + t • z = (1 - t) • ((1 - t) • x + t • z) + t • ((1 - t) • y + t • z))) := by
  intro R M _ _ _ t ht
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [←add_smul,sub_add_cancel,one_smul]
  · intro y
    obtain ⟨u,hu⟩ := ht
    rw [←hu]
    exact ((Equiv.addRight (t • y)).bijective.comp (LinearEquiv.smulOfUnit (M:=M) u).bijective)
  · intro x y z
    simp only [smul_add,sub_smul,one_smul,smul_sub]
    abel
