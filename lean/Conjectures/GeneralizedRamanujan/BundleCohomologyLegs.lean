import Mathlib
import Conjectures.GeneralizedRamanujan.ExcursionMinimalQuotient.LegTransport

open ResearchSupport.Defs.Ramanujan.C3
set_option maxHeartbeats 2300000 in

theorem Conjectures.GeneralizedRamanujan.BundleCohomologyLegs : (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] (G J : Subgroup Aˣ)
    (U Γ : Type) [AddCommGroup U] [Module ℂ U] [Group Γ] (n : ℕ),
    let I := ResearchSupport.Defs.Ramanujan.C3.WordComparison.Coefficient G J n
    ∀ (Z : I → Type) [∀ c, AddCommGroup (Z c)] [∀ c, Module ℂ (Z c)]
      (B : ∀ c, Submodule ℂ (Z c)) (x : ∀ c, U →ₗ[ℂ] Z c)
      (r : ∀ c, (Fin n → Γ) → Module.End ℂ (Z c)) (y : ∀ c, Z c →ₗ[ℂ] U),
    (∀ c g z, z ∈ B c → r c g z ∈ B c) →
    (∀ c z, r c 1 z - z ∈ B c) →
    (∀ c g h z, r c (g*h) z - r c g (r c h z) ∈ B c) →
    (∀ c z, z ∈ B c → y c z = 0) →
    (∀ c d, ResearchSupport.Defs.Ramanujan.C3.WordComparison.Arrow c d → ∃ f : Z c →ₗ[ℂ] Z d,
      (∀ z, z ∈ B c → f z ∈ B d) ∧ (∀ a, f (x c a) - x d a ∈ B d) ∧
      (∀ g z, f (r c g z) - r d g (f z) ∈ B d) ∧ ∀ z, y d (f z) = y c z) →
    ∃ L : ResearchSupport.Defs.Ramanujan.C3.WordComparison.LegMaps U Γ G J n, ∀ c,
      letI : AddCommGroup (L.M c) := L.add c
      letI : Module ℂ (L.M c) := L.linear c
      ∃ q : Z c →ₗ[ℂ] L.M c, Function.Surjective q ∧ LinearMap.ker q = B c ∧
        (∀ a, q (x c a) = L.create c a) ∧
        (∀ g z, q (r c g z) = L.act c g (q z)) ∧
        ∀ z, L.annihilate c (q z) = y c z) := by
  classical
  intro A _ _ G J U Γ _ _ _ n I Z _ _ B x r y hs h1 hm hy hn
  let a (c : I) : (Fin n → Γ) →* Module.End ℂ (Z c ⧸ B c) :=
    { toFun := fun g => (B c).mapQ (B c) (r c g) (fun z hz => hs c g z hz)
      map_one' := by
        apply LinearMap.ext
        intro v
        obtain ⟨z,rfl⟩ := (B c).mkQ_surjective v
        exact (Submodule.Quotient.eq (B c)).mpr (h1 c z)
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        obtain ⟨z,rfl⟩ := (B c).mkQ_surjective v
        exact (Submodule.Quotient.eq (B c)).mpr (hm c g h z) }
  let L : WordComparison.LegMaps U Γ G J n :=
    { M := fun c => Z c ⧸ B c
      add := fun c => inferInstance
      linear := fun c => inferInstance
      create := fun c => (B c).mkQ.comp (x c)
      act := a
      annihilate := fun c => (B c).liftQ (y c) (fun z hz => hy c z hz)
      natural := by
        intro c d e
        obtain ⟨f,hb,hx,hr,hf⟩ := hn c d e
        refine ⟨(B c).mapQ (B d) f (fun z hz => hb z hz),?_,?_,?_⟩
        · intro u
          exact (Submodule.Quotient.eq (B d)).mpr (hx u)
        · intro g v
          obtain ⟨z,rfl⟩ := (B c).mkQ_surjective v
          exact (Submodule.Quotient.eq (B d)).mpr (hr g z)
        · intro v
          obtain ⟨z,rfl⟩ := (B c).mkQ_surjective v
          exact hf z }
  exact ⟨L,fun c => ⟨(B c).mkQ,(B c).mkQ_surjective,(B c).ker_mkQ,
    fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩⟩
