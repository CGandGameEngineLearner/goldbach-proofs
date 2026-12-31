import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.GL2Labels
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Dyadic

namespace LanglandsBCKit.LocalInterfaces

/-! A dyadic catalogue has a Weil parameter and a Hecke label for each
entry. Coverage on the smooth side involves only tests on those labels.
Converse tests may be confined to pairs of minimal catalogue entries. -/

noncomputable section
namespace LanglandsBCLocal.GL2.Inputs

open Coset.Hecke
universe u v
variable {F W : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {R : Reciprocity F W} {q : ℕ} {I : Type v}

def Catalogue (L : Inputs R q) (I : Type v) :=
  {m : (I → Parameters R q) × (I → Label F) //
    ∀ i, L.Matches (m.1 i) (realize (m.2 i))}

namespace Catalogue

variable {L : Inputs R q} (C : L.Catalogue I)

abbrev parameter : I → Parameters R q := C.val.1
abbrev label : I → Label F := C.val.2
def models : L.Models I := ⟨⟨C.parameter,realize ∘ C.label⟩,C.property⟩

def Covered (x : Label F) : Prop := ∃ i, Linked (C.label i) x

structure Coverage : Prop where
  noncuspidal : ∀ x, L.MinimalRep (realize x) → ¬ Kills x → C.Covered x
  levelOne : ∀ x, L.MinimalRep (realize x) → Kills x → AtVertex x → C.Covered x
  deeper : ∀ x, L.MinimalRep (realize x) → Kills x → ¬ AtVertex x → C.Covered x

def Separates : Prop :=
  ∀ i j, L.MinimalWD (C.parameter i) → L.MinimalWD (C.parameter j) →
    Orbit.tests (arithmeticTwists R q) L.galois (C.parameter i) =
      Orbit.tests (arithmeticTwists R q) L.galois (C.parameter j) →
    C.parameter i = C.parameter j ∧ Linked (C.label i) (C.label j)

theorem coveredIff (x : Label F) : C.Covered x ↔ realize x ∈ Set.range C.models.representation :=
  exists_congr (fun i => sameClass (C.label i) x)

theorem allMinimal (h : C.Coverage) (y : Spectrum F) (hy : L.MinimalRep y) :
    y ∈ Set.range C.models.representation := by
  obtain ⟨x,rfl⟩ := spectrumSurjective ⟨level F⟩ y
  apply (C.coveredIff x).mp
  by_cases hu : Kills x
  · by_cases hk : AtVertex x
    · exact h.levelOne x hy hu hk
    · exact h.deeper x hy hu hk
  · exact h.noncuspidal x hy hu

theorem coverageIff : C.Coverage ↔ SmoothExhaustion C.models := by
  refine ⟨fun h => ⟨fun y hy _ => C.allMinimal h y hy,fun y hy _ _ => C.allMinimal h y hy,
    fun y hy _ _ => C.allMinimal h y hy⟩, fun h => ?_⟩
  exact ⟨fun x hx hu => (C.coveredIff x).mpr
      (h.noncuspidal _ hx (mt (cuspIff x).mp hu)),
    fun x hx hu hk => (C.coveredIff x).mpr
      (h.levelOne _ hx ((cuspIff x).mpr hu) ((vertexIff x).mpr hk)),
    fun x hx hu hk => (C.coveredIff x).mpr
      (h.deeper _ hx ((cuspIff x).mpr hu) (mt (vertexIff x).mp hk))⟩

theorem smoothConverse (h : C.Coverage) (s : C.Separates) : L.SmoothConverse := by
  intro y z hy hz e
  obtain ⟨i,rfl⟩ := C.allMinimal h y hy
  obtain ⟨j,rfl⟩ := C.allMinimal h z hz
  have f := C.models.factors i
  have g := C.models.factors j
  exact (sameClass _ _).mp (s i j (Orbit.minimalTransport f.symm hy)
    (Orbit.minimalTransport g.symm hz) (f.trans (e.trans g.symm))).2

variable {n : ℕ} {D : Inputs R (2 ^ n)} (B : D.Catalogue I)

theorem allParameters (hn : 0 < n) (t : TameExhaustion B.models)
    (w : WildExhaustion B.models) (x : Parameters R (2 ^ n)) (hx : D.MinimalWD x) :
    x ∈ Set.range B.parameter := by
  by_cases ht : Weil.Tame x
  · exact t _ hx ht
  · exact w _ hx ((Weil.wildDyadic hn x).mp ht)

theorem separatesIff (hn : 0 < n) (t : TameExhaustion B.models)
    (w : WildExhaustion B.models) (h : B.Coverage) :
    B.Separates ↔ D.WDConverse ∧ D.SmoothConverse := by
  constructor
  · intro s
    refine ⟨?_,B.smoothConverse h s⟩
    intro x y hx hy e
    obtain ⟨i,rfl⟩ := B.allParameters hn t w x hx
    obtain ⟨j,rfl⟩ := B.allParameters hn t w y hy
    exact (s i j hx hy e).1
  · rintro ⟨l,r⟩ i j hi hj e
    have f := B.models.factors i
    have g := B.models.factors j
    exact ⟨l _ _ hi hj e,(sameClass _ _).mpr
      (r _ _ (Orbit.minimalTransport f hi) (Orbit.minimalTransport g hj)
        (f.symm.trans (e.trans g)))⟩

theorem relay (hn : 0 < n) (t : TameExhaustion B.models) (w : WildExhaustion B.models)
    (h : B.Coverage) (s : B.Separates) :
    ∃! e : Parameters R (2 ^ n) ≃ Spectrum F, D.Compatible e := by
  obtain ⟨l,r⟩ := (B.separatesIff hn t w h).mp s
  exact dyadicRelay hn t w (B.coverageIff.mp h) l r

end Catalogue
end LanglandsBCLocal.GL2.Inputs
end

end LanglandsBCKit.LocalInterfaces
