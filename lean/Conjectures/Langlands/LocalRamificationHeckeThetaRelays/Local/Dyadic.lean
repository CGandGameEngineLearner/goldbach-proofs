import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Factors

namespace LanglandsBCKit.LocalInterfaces

/-! Minimal-model interface for residue characteristic two. A family
can have repetitions and need not be closed under twisting. The wild
case ranges over all Weil actions with an even-order inertia element. -/

noncomputable section
namespace LanglandsBCLocal.GL2.Inputs

universe u v
variable {F W : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {R : Reciprocity F W} {q : ℕ} {I : Type v}

def Models (L : Inputs R q) (I : Type v) :=
  {m : (I → Parameters R q) × (I → Spectrum F) // ∀ i, L.Matches (m.1 i) (m.2 i)}

namespace Models

variable {L : Inputs R q} (M : L.Models I)

abbrev parameter : I → Parameters R q := M.1.1
abbrev representation : I → Spectrum F := M.1.2

theorem factors (i : I) : L.Matches (M.parameter i) (M.representation i) := M.2 i

end Models

def WDConverse (L : Inputs R q) : Prop :=
  Orbit.Converse (arithmeticTwists R q) L.galois Factors.conductor

def SmoothConverse (L : Inputs R q) : Prop :=
  Orbit.Converse (determinantTwists F 2) L.smooth Factors.conductor

structure SmoothExhaustion {L : Inputs R q} (M : L.Models I) : Prop where
  noncuspidal : ∀ y, L.MinimalRep y → ¬ Cuspidal y → y ∈ Set.range M.representation
  levelOne : ∀ y, L.MinimalRep y → Cuspidal y → HasLevelOne y → y ∈ Set.range M.representation
  deeper : ∀ y, L.MinimalRep y → Cuspidal y → ¬ HasLevelOne y → y ∈ Set.range M.representation

theorem smoothClassification {L : Inputs R q} {M : L.Models I} (h : SmoothExhaustion M)
    (y : Spectrum F) : ∃ i χ, y = determinantTwists F 2 χ (M.representation i) := by
  obtain ⟨χ, hχ⟩ := Orbit.minimum (determinantTwists F 2) L.smooth Factors.conductor y
  let z := determinantTwists F 2 χ y
  have hz : z ∈ Set.range M.representation := by
    by_cases hc : Cuspidal z
    · by_cases hl : HasLevelOne z
      · exact h.levelOne z hχ hc hl
      · exact h.deeper z hχ hc hl
    · exact h.noncuspidal z hχ hc
  obtain ⟨i, hi⟩ := hz
  refine ⟨i, χ⁻¹, ?_⟩
  rw [hi]
  dsimp only [z]
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]

theorem smoothCover {L : Inputs R q} {M : L.Models I} (h : SmoothExhaustion M) :
    Orbit.Covers (determinantTwists F 2) L.smooth Factors.conductor
      (arithmeticTwists R q) L.galois := by
  intro y _
  obtain ⟨i, χ, rfl⟩ := smoothClassification h y
  exact ⟨arithmeticTwists R q χ (M.parameter i), (Orbit.twistTests (M.factors i) χ).symm⟩

variable {n : ℕ} {L : Inputs R (2 ^ n)} {M : L.Models I}

def TameExhaustion (M : L.Models I) : Prop :=
  ∀ x, L.MinimalWD x → Weil.Tame x → x ∈ Set.range M.parameter

def WildExhaustion (M : L.Models I) : Prop :=
  ∀ x, L.MinimalWD x → (∃ i : R.degree.ker, Even (Weil.inertiaOrders x i)) →
    x ∈ Set.range M.parameter

theorem dyadicRelay (hn : 0 < n) (tame : TameExhaustion M) (wild : WildExhaustion M)
    (smooth : SmoothExhaustion M) (left : L.WDConverse) (right : L.SmoothConverse) :
    ∃! e : Parameters R (2 ^ n) ≃ Spectrum F, L.Compatible e := by
  refine Orbit.correspondence left right ?_ (smoothCover smooth)
  intro x hx
  have hm : x ∈ Set.range M.parameter := by
    by_cases ht : Weil.Tame x
    · exact tame x hx ht
    · exact wild x hx ((Weil.wildDyadic hn x).mp ht)
  obtain ⟨i, rfl⟩ := hm
  exact ⟨_, M.factors i⟩

theorem modelImage {e : Parameters R (2 ^ n) ≃ Spectrum F} (he : L.Compatible e)
    (right : L.SmoothConverse) (M : L.Models I) (i : I) :
    e (M.parameter i) = M.representation i :=
  Orbit.separates right ((Orbit.compatibleTests he _).symm.trans (M.factors i))

end LanglandsBCLocal.GL2.Inputs
end

end LanglandsBCKit.LocalInterfaces
