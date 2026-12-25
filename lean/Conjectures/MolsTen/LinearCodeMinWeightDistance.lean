import Mathlib

theorem Conjectures.MolsTen.LinearCodeMinWeightDistance : ∀ (F : Type) [Field F] [DecidableEq F] (n d : ℕ) (C : AddSubgroup (Fin n → F)), (∀ c ∈ C, c ≠ 0 → d ≤ (Finset.univ.filter (fun i => c i ≠ 0)).card) ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card := by
  intro F _ _ n d C
  classical
  constructor
  · intro h x hx y hy hxy
    have hmem : x - y ∈ C := sub_mem hx hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hfilter : Finset.univ.filter (fun i => x i ≠ y i)
        = Finset.univ.filter (fun i => (x - y) i ≠ 0) := by
      apply Finset.filter_congr
      intro i _
      simp [Pi.sub_apply, sub_ne_zero]
    rw [hfilter]
    exact h (x - y) hmem hne
  · intro h c hc hc0
    have h0 : (0 : Fin n → F) ∈ C := zero_mem C
    have hfilter : Finset.univ.filter (fun i => c i ≠ 0)
        = Finset.univ.filter (fun i => c i ≠ (0 : Fin n → F) i) := by
      apply Finset.filter_congr
      intro i _
      simp
    rw [hfilter]
    exact h c hc 0 h0 hc0
