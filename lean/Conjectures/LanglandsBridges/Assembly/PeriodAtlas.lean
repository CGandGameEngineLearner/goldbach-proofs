import Conjectures.LanglandsBridges.Assembly.CuspDomain
import Conjectures.LanglandsBridges.Assembly.HeightCharacter
import Conjectures.LanglandsBridges.BridgeV1DiscardedCellCuspidalPeriods
open MeasureTheory Conjectures.LanglandsBridges
namespace V1Assembly.TraceRoute
variable {G H M V : Type} [Group G] [Group H] [MeasurableSpace M] {N : ℕ}

def PeriodAtlas (P : Subgroup G) (q : ↥P →* H)
    (h : ↥P →* Multiplicative (Fin N → ℤ)) (W : V → H → ℂ)
    (B : Set M) (m : Measure M) (r : M → G) : Prop :=
  ∃ (I : Type) (_ : Countable I) (Y T : I → Type)
    (_ : ∀ i, MeasurableSpace (Y i)) (_ : ∀ i, MeasurableSpace (T i))
    (ν : ∀ i, Measure (Y i)) (κ : ∀ i, Measure (T i))
    (_ : ∀ i, IsProbabilityMeasure (ν i)) (_ : ∀ i, SigmaFinite (κ i))
    (w : ∀ i, Y i → H) (π : ∀ i, Y i × T i → M) (a : ∀ i, T i → G)
    (p : ∀ i, Y i × T i → ↥P),
    (∀ i v, ZeroPeriod (W v) (Y i) (ν i) (w i)) ∧
    (∀ i, Measurable (π i)) ∧
    m.restrict B = Measure.sum (fun i => Measure.map (π i) ((ν i).prod (κ i))) ∧
    ∀ i, ∀ᵐ t ∂((ν i).prod (κ i)),
      r (π i t) = (p i t).val * a i t.2 ∧ q (p i t) = w i t.1 ∧ h (p i t) = 1

theorem PeriodAtlas.zero {P : Subgroup G} {q : ↥P →* H}
    {h : ↥P →* Multiplicative (Fin N → ℤ)} {W : V → H → ℂ}
    {B : Set M} {m : Measure M} {r : M → G}
    (data : PeriodAtlas P q h W B m r) (mb : MeasurableSet B)
    (f : G → V) (b : ↥P →* ℂˣ)
    (unit : ∀ p, h p = 1 → b p = 1)
    (law : ∀ p : ↥P, ∀ g a, W (f (p.val*g)) a = (b p : ℂ) * W (f g) (a * q p))
    (g : G) (hi : Integrable (fun t => W (f (r t * g)) 1) m) :
    (∫ t, B.indicator (fun s => W (f (r s * g)) 1) t ∂m) = 0 := by
  classical
  obtain ⟨I,_,Y,T,_,_,ν,κ,_,_,w,π,a,p,per,meas,mass,factor⟩ := data
  have hz := (BridgeV1DiscardedCellCuspidalPeriods G H M I P q b
    (fun g => W (f g)) B m r Y T ν κ w π a p mb law (fun i g => per i (f g)) meas mass
    (by
      intro i
      filter_upwards [factor i] with t ht
      exact ⟨ht.1,ht.2.1,unit _ ht.2.2⟩) g hi).2
  exact hz
#print axioms PeriodAtlas.zero
end V1Assembly.TraceRoute
