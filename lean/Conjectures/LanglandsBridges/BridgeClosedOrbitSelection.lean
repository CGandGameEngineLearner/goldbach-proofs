import Mathlib

theorem Conjectures.LanglandsBridges.BridgeClosedOrbitSelection : (by
  classical
  exact
    ∀ (k G X : Type) [Field k] [Group G] [MulAction G X]
      (A : Subalgebra k (X → k)),
      let orb := fun x : X => Set.range (fun g : G => g • x)
      let cl := fun x : X => {y : X | ∀ f : A, (∀ g : G, f.val (g • x) = 0) → f.val y = 0}
      let inv := fun f : A => ∀ (g : G) (x : X), f.val (g • x) = f.val x
      IsNoetherianRing A →
      (∀ f : A, ∀ g : G, (fun x => f.val (g • x)) ∈ A) →
      (∀ x, ∃ f : A, f.val x ≠ 0 ∧ ∀ y ∈ cl x, f.val y ≠ 0 → y ∈ orb x) →
      ∀ x, ∃ y ∈ cl x, cl y = orb y ∧ ∀ f : A, inv f → f.val y = f.val x) := by
  classical
  intro k G X _ _ _ A orb cl inv hN hA hO x
  let ev : X → A →+* k := fun y => (Pi.evalRingHom (fun _ : X => k) y).comp A.val.toRingHom
  let I : X → Ideal A := fun y => ⨅ g : G, RingHom.ker (ev (g • y))
  have hI : ∀ y (f : A), f ∈ I y ↔ ∀ g : G, f.val (g • y) = 0 := by
    intro y f
    refine Submodule.mem_iInf _ |>.trans ?_
    exact Iff.rfl
  have hcl : ∀ y z, z ∈ cl y ↔ ∀ f : A, f ∈ I y → f.val z = 0 := by
    intro y z
    exact ⟨fun h f hf => h f ((hI y f).1 hf), fun h f hf => h f ((hI y f).2 hf)⟩
  have hle : ∀ y z, z ∈ cl y → I y ≤ I z := by
    intro y z hz f hf
    refine (hI z f).2 fun g => ?_
    refine hz ⟨_, hA f g⟩ fun g' => ?_
    change f.val (g • g' • y) = 0
    rw [← mul_smul]
    exact (hI y f).1 hf _
  have hself : ∀ y, ∀ g : G, g • y ∈ cl y := fun y g f hf => hf g
  obtain ⟨M, ⟨y, hy, rfl⟩, hmax⟩ := WellFounded.has_min (wellFounded_gt : WellFounded ((· > ·) : Ideal A → Ideal A → Prop)) (I '' cl x)
    ⟨I x, x, by
      have h := hself x 1
      rwa [one_smul] at h, rfl⟩
  refine ⟨y, hy, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      have h1 : I y ≤ I z := hle y z hz
      have h2 : z ∈ cl x := (hcl x z).2 fun f hf => (hcl y z).1 hz f (hle x y hy hf)
      have h3 : I z = I y := by
        by_contra hne
        exact hmax _ ⟨z, h2, rfl⟩ (lt_of_le_of_ne h1 (Ne.symm hne))
      obtain ⟨f, hfy, hf⟩ := hO y
      have h4 : f ∉ I z := by
        rw [h3]
        intro h
        refine hfy ?_
        have h5 := (hI y f).1 h 1
        rwa [one_smul] at h5
      have h6 : ∃ g : G, f.val (g • z) ≠ 0 := by
        by_contra h
        refine h4 ((hI z f).2 fun g => ?_)
        by_contra h7
        exact h ⟨g, h7⟩
      obtain ⟨g, hg⟩ := h6
      have h7 : g • z ∈ cl y := (hcl y _).2 fun f hf => (hI z f).1 (h1 hf) g
      obtain ⟨g', hg'⟩ := hf _ h7 hg
      refine ⟨g⁻¹ * g', ?_⟩
      change (g⁻¹ * g') • y = z
      have h8 : g' • y = g • z := hg'
      rw [mul_smul, h8, inv_smul_smul]
    · rintro _ ⟨g, rfl⟩
      exact hself y g
  · intro f hf
    have h1 := hy (f - algebraMap k A (f.val x)) (fun g => by
      change f.val (g • x) - f.val x = 0
      rw [hf, sub_self])
    exact sub_eq_zero.1 h1
