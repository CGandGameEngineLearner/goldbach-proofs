import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.ProjectiveDiscrete
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.ProjectiveModulus
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AdelicPivot
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.OrbitMeasure
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.LocalMeasure

namespace LanglandsBCKit.GlobalInterfaces

/-! Right invariant measure on Z(𝔸) GL₂(K) ∖ GL₂(𝔸). Its scale is
specified by Haar measure on the group modulo its center. No finiteness
of the total mass is needed. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField Centered Automorphic MeasureTheory
open scoped NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K]

section
variable [MeasurableSpace (Adj (GroupOf K))] (ν : Measure (Adj (GroupOf K)))

structure IsQuotientHaar (m : Measure (Space K)) : Prop where
  sigma : SigmaFinite m
  positive : m ≠ 0
  locallyFinite : IsLocallyFiniteMeasure m
  support : m.IsOpenPosMeasure
  regular : m.Regular
  chart : ∀ A, MeasurableSet A → Set.InjOn (project (arithmetic K)) A →
    m (project (arithmetic K) '' A) = ν A
  domain : ∀ s : Set (Adj (GroupOf K)), IsFundamentalDomain (arithmetic K) s ν →
    m = quotientMeasure (arithmetic K) ν s
  orbit : QuotientMeasureEqMeasurePreimage (G := arithmetic K) ν
    (m.map (asOrbit (arithmetic K)))
  right : SMulInvariantMeasure (Adj (GroupOf K))ᵐᵒᵖ (Space K) m
  translate : ∀ g : GroupOf K,
    MeasurePreserving (fun x : Space K => MulOpposite.op (quotient g) • x) m m

set_option maxHeartbeats 800000 in
theorem quotientHaar [BorelSpace (Adj (GroupOf K))] [ν.IsHaarMeasure] :
    ∃! m, IsQuotientHaar K ν m := by
  let _ := adeleSecond K
  let _ := arithmeticDiscrete K
  let _ := adeleLocallyCompact K
  let _ := Adelic.countable K
  let _ := adjLocallyCompact K
  let _ := adjHausdorff K
  let _ := adjSecondCountable K
  let _ := Projective.rightHaar (R := 𝔸[K]) (pivot K) ν
  obtain ⟨s⟩ := sectionExists K
  have hs := s.fundamental ν
  have closed : IsClosed (arithmetic K : Set (Adj (GroupOf K))) :=
    Subgroup.isClosed_of_discreteTopology
  let _ := basePolish (arithmetic K) closed
  let _ := baseBorel (arithmetic K) closed
  let _ := s.locallyFinite ν
  refine ⟨s.volume ν, ⟨s.sigma ν, nonzero hs (NeZero.ne _),
    s.locallyFinite ν, s.fullSupport ν, inferInstance, fun _ => s.chart ν,
    fun _ ht => independent hs ht, s.orbitMeasure ν, Automorphic.invariant hs,
    fun g => rightInvariant hs (quotient g)⟩, fun _ hm => hm.domain _ hs⟩

end

theorem canonical :
    let _ := borel (Adj (GroupOf K))
    ∃ ν : Measure (Adj (GroupOf K)), ν.IsHaarMeasure ∧ ∃! m, IsQuotientHaar K ν m := by
  let _ := borel (Adj (GroupOf K))
  let _ : BorelSpace (Adj (GroupOf K)) := ⟨rfl⟩
  let _ := adeleLocallyCompact K
  let _ := adjLocallyCompact K
  exact ⟨Measure.haar, inferInstance, quotientHaar K _⟩

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
