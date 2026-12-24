import Conjectures.Bsd.ClosureDotPort01.Dot1UnramNormGap
import Conjectures.Bsd.ClosureShaSeed01.GaloisAmbient

noncomputable section
namespace DOT1.GridUnramReceiver
open NumberField IntermediateField
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness

def gridField {P : Type*} (G : Set P) (cx cy : P → ℂ) : Amb :=
  adjoin ℚ {z : ℂ | ∃ a : P, a ∈ G ∧ (z = cx a ∨ z = cy a)}

def descentField {P : Type*} [Zero P] (G : Set P) (cx cy : P → ℂ)
    (u : AutC → P) : Amb :=
  invariants {g : AutC | Fixes g (gridField G cx cy) ∧ u g = 0}

theorem fixes_grid {P : Type*} (G : Set P) (cx cy : P → ℂ) (g : AutC)
    (h : ∀ a ∈ G, g (cx a) = cx a ∧ g (cy a) = cy a) :
    Fixes g (gridField G cx cy) := by
  have hle : gridField G cx cy ≤ invariants ({g} : Set AutC) := by
    unfold gridField
    apply adjoin_le_iff.mpr
    intro z hz
    obtain ⟨a,ha,he⟩ := hz
    change ∀ k ∈ ({g} : Set AutC), k z = z
    intro k hk
    have hk' : k = g := Set.mem_singleton_iff.mp hk
    subst k
    rcases he with rfl | rfl
    · exact (h a ha).1
    · exact (h a ha).2
  intro z hz
  have hz' : ∀ k ∈ ({g} : Set AutC), k z = z := hle hz
  exact hz' g (by simp)

theorem fixes_descent {P : Type*} [Zero P] (G : Set P) (cx cy : P → ℂ)
    (u : AutC → P) (g : AutC) (hK : Fixes g (gridField G cx cy)) (hu : u g = 0) :
    Fixes g (descentField G cx cy u) := by
  intro z hz
  have hz' : ∀ k ∈ {k : AutC | Fixes k (gridField G cx cy) ∧ u k = 0}, k z = z := hz
  exact hz' g ⟨hK,hu⟩

theorem unram_pair {P : Type*} [Zero P] (G : Set P) (cx cy : P → ℂ)
    (u : AutC → P) [NumberField (gridField G cx cy)] [IsGalois ℚ (gridField G cx cy)]
    [NumberField (descentField G cx cy u)] [IsGalois ℚ (descentField G cx cy u)]
    {p : Nat.Primes} (e : Pad p)
    (h : ∀ g : AutC,
      Fixes g (padQ e ⊔ adjoin ℚ (DOT1.TameCyclotomicCover.tameRoots p)) →
      (∀ a ∈ G, g (cx a) = cx a ∧ g (cy a) = cy a) ∧ u g = 0) :
    Unram (gridField G cx cy) p ∧ Unram (descentField G cx cy u) p := by
  constructor
  · apply DOT1.UnramNormGap.unram_of_tame_fixed _ e
    intro g hg
    exact fixes_grid G cx cy g (h g hg).1
  · apply DOT1.UnramNormGap.unram_of_tame_fixed _ e
    intro g hg
    exact fixes_descent G cx cy u g (fixes_grid G cx cy g (h g hg).1) (h g hg).2

end DOT1.GridUnramReceiver
