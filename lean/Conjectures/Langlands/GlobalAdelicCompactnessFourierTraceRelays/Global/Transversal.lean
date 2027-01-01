import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.QuotientHaar

namespace LanglandsBCKit.GlobalInterfaces

/-! Measurable charts for a pair of arithmetic subgroups. The group
may already be divided by the adelic center. The representatives for
the smaller subgroup are constructed from the larger ones. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MeasureTheory
variable {G C : Type*} [Group G] [MeasurableSpace G] {Γ Δ : Subgroup G}

def Section (Γ : Subgroup G) :=
  {r : Base Γ → G // (∀ x, project Γ (r x) = x) ∧ Measurable r ∧ MeasurableSet (Set.range r)}

namespace Section

variable (s : Section Γ)

abbrev rep : Base Γ → G := s.1

theorem proj (x : Base Γ) : project Γ (s.rep x) = x := s.2.1 x

theorem measurable : Measurable s.rep := s.2.2.1

theorem domain : MeasurableSet (Set.range s.rep) := s.2.2.2

theorem representative {g : G} (hg : g ∈ Set.range s.rep) :
    s.rep (project Γ g) = g := by
  obtain ⟨x, rfl⟩ := hg
  rw [s.proj]

theorem fundamental (μ : Measure G) : IsFundamentalDomain Γ (Set.range s.rep) μ := by
  apply IsFundamentalDomain.mk' s.domain.nullMeasurableSet
  intro g
  have h := (projectEq Γ g _).mp (s.proj (project Γ g)).symm
  refine ⟨⟨_, h⟩, ?_, ?_⟩
  · exact ⟨project Γ g, (inv_mul_cancel_right _ _).symm⟩
  · intro γ hγ
    change γ.val * g ∈ Set.range s.rep at hγ
    have he := s.representative hγ
    rw [projectLeft Γ γ.property] at he
    exact Subtype.ext (by change γ.val = s.rep (project Γ g) * g⁻¹; rw [he, mul_inv_cancel_right])

def volume (μ : Measure G) := quotientMeasure Γ μ (Set.range s.rep)

theorem volumeFormula (μ : Measure G) :
    s.volume μ = quotientMeasure Γ μ (Set.range s.rep) := rfl

theorem volumeEq [MeasurableMul G] [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (t : Section Γ) : s.volume μ = t.volume μ :=
  independent (s.fundamental μ) (t.fundamental μ)

end Section

def Transversal (Γ Δ : Subgroup G) (C : Type*) :=
  {r : C → G // Δ ≤ Γ ∧ (∀ c, r c ∈ Γ) ∧
    (∀ c d, r c * (r d)⁻¹ ∈ Δ → c = d) ∧ ∀ g ∈ Γ, ∃ c, g * (r c)⁻¹ ∈ Δ}

namespace Transversal

variable (p : Transversal Γ Δ C) (s : Section Γ)

abbrev gamma : C → G := p.1

omit [MeasurableSpace G] in
include p in
theorem incl : Δ ≤ Γ := p.2.1

omit [MeasurableSpace G] in
theorem mem (c : C) : p.gamma c ∈ Γ := p.2.2.1 c

omit [MeasurableSpace G] in
theorem distinct (c d : C) : p.gamma c * (p.gamma d)⁻¹ ∈ Δ → c = d := p.2.2.2.1 c d

omit [MeasurableSpace G] in
theorem cover : ∀ g ∈ Γ, ∃ c, g * (p.gamma c)⁻¹ ∈ Δ := p.2.2.2.2

def combine (z : Base Γ × C) : G := p.gamma z.2 * s.rep z.1

def param (z : Base Γ × C) : Base Δ := project Δ (p.combine s z)

theorem first (z : Base Γ × C) : project Γ (p.combine s z) = z.1 := by
  rw [combine, projectLeft _ (p.mem _), s.proj]

theorem related (x : Base Γ) (c : C) (g : G) : p.param s (x,c) = project Δ g ↔
    g * (s.rep x)⁻¹ * (p.gamma c)⁻¹ ∈ Δ := by
  rw [param, combine, projectEq, mul_inv_rev, ← mul_assoc]

theorem injective : Function.Injective (p.param s) := by
  rintro ⟨x, c⟩ ⟨y, b⟩ h
  have e := (projectEq Γ _ _).mpr (p.incl ((projectEq Δ _ _).mp h))
  rw [p.first, p.first] at e
  change x = y at e
  subst y
  have u := (p.related s x c _).mp h
  change p.gamma b * s.rep x * (s.rep x)⁻¹ * (p.gamma c)⁻¹ ∈ Δ at u
  rw [mul_inv_cancel_right] at u
  exact Prod.ext rfl (p.distinct b c u).symm

theorem surjective : Function.Surjective (p.param s) := by
  intro y
  obtain ⟨g, rfl⟩ := onto Δ y
  have hg := (projectEq Γ _ g).mp (s.proj (project Γ g))
  obtain ⟨c, hc⟩ := p.cover _ hg
  exact ⟨(project Γ g, c), (p.related s _ _ g).mpr hc⟩

def equiv : Base Γ × C ≃ Base Δ :=
  Equiv.ofBijective _ ⟨p.injective s, p.surjective s⟩

theorem inverseFirst (g : G) : ((p.equiv s).symm (project Δ g)).1 = project Γ g := by
  let z := (p.equiv s).symm (project Δ g)
  have h : p.param s z = project Δ g := (p.equiv s).apply_symm_apply _
  exact (p.first s z).symm.trans ((projectEq Γ _ _).mpr (p.incl ((projectEq Δ _ _).mp h)))

theorem inverseSecond (c : C) (g : G) : ((p.equiv s).symm (project Δ g)).2 = c ↔
    g * (s.rep (project Γ g))⁻¹ * (p.gamma c)⁻¹ ∈ Δ := by
  rw [← p.related]
  change _ ↔ p.equiv s (project Γ g, c) = project Δ g
  conv_rhs => rw [eq_comm, ← Equiv.symm_apply_eq, Prod.ext_iff, p.inverseFirst]
  exact (and_iff_right rfl).symm

end Transversal
end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
