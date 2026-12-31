import Conjectures.LanglandsBridges.Assembly.PeriodAtlas
open MeasureTheory
namespace V1Assembly.TraceRoute
variable {G H M V : Type} [Group G] [Group H] [MeasurableSpace M] {N : ℕ}
set_option maxHeartbeats 2000000
theorem PeriodAtlas.correctedZero {P : Subgroup G} {q : ↥P →* H}
    {h : ↥P →* Multiplicative (Fin N → ℤ)} {W : V → H → ℂ}
    {B : Set M} {m : Measure M} {r₀ : M → G}
    (data : PeriodAtlas P q h W B m r₀) (mb : MeasurableSet B)
    (r : M → G)
    (corr : ∀ t ∈ B, ∃ p : ↥P, r t = p.val * r₀ t ∧ h p = 1 ∧ ∀ v, W v (q p) = W v 1)
    (f : G → V) (b : ↥P →* ℂˣ)
    (unit : ∀ p, h p = 1 → b p = 1)
    (law : ∀ p : ↥P, ∀ g a, W (f (p.val*g)) a = (b p : ℂ) * W (f g) (a * q p))
    (g : G) (hi : Integrable (fun t => W (f (r t * g)) 1) m) :
    (∫ t, B.indicator (fun s => W (f (r s * g)) 1) t ∂m) = 0 := by
  classical
  let R := B.piecewise r₀ r
  have eq (t : M) : W (f (r t * g)) 1 = W (f (R t * g)) 1 := by
    by_cases ht : t ∈ B
    · obtain ⟨p,hp,h1,hq⟩ := corr t ht
      rw [show R t = r₀ t by simp [R,ht],hp,mul_assoc,law,unit _ h1,
        Units.val_one,one_mul,one_mul,hq]
    · simp [R,ht]
  have hre : PeriodAtlas P q h W B m R := by
    obtain ⟨I,ci,Y,T,my,mt,ν,κ,py,st,w,π,a,p,per,meas,mass,factor⟩ := data
    refine ⟨I,ci,Y,T,my,mt,ν,κ,py,st,w,π,a,p,per,meas,mass,?_⟩
    intro i
    have le : Measure.map (π i) ((ν i).prod (κ i)) ≤ m.restrict B := by
      rw [mass]
      exact Measure.le_sum (fun j => Measure.map (π j) ((ν j).prod (κ j))) i
    have ae : ∀ᵐ t ∂((ν i).prod (κ i)), π i t ∈ B :=
      ae_of_ae_map (meas i).aemeasurable (ae_mono le (ae_restrict_mem mb))
    filter_upwards [ae,factor i] with t ht ht'
    simpa only [R,Set.piecewise, ite_eq_left ht] using ht'
  have hh := funext eq
  rw [hh] at hi ⊢
  exact hre.zero mb f b unit law g hi
#print axioms PeriodAtlas.correctedZero
end V1Assembly.TraceRoute
