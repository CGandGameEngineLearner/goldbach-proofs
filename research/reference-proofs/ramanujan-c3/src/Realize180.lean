import Analytic180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]

variable [CompleteSpace K] (j : k →+* K) (u : K) (hu : ‖u‖ < 1) (hp : 0 < ‖u‖)

theorem subst_constants : constants (laurentHom j u hu hp) = j := by
  ext x
  change laurentHom j u hu hp (inc k (PowerSeries.C x)) = j x
  unfold inc
  rw [laurent_power,substValue,tsum_eq_single 0]
  · simp [term]
  intro n hn
  simp [term,PowerSeries.coeff_C,hn]

theorem subst_coord : laurentHom j u hu hp (coord k) = u := by
  unfold coord inc
  rw [show algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X =
    HahnSeries.single (1 : ℤ) 1 from PowerSeries.coe_X]
  exact parameter j u hu hp

theorem realize {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    (fun g : LaurentSeries k →+* K => g (coord k)) '' branch j a b = region K a b := by
  ext t
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg.1.2
  intro ht
  change ‖t‖ ∈ Set.Icc a b at ht
  have h := ht.2.trans_lt hb
  have h' := ha.trans_le ht.1
  refine ⟨laurentHom j t h h',⟨⟨?_,?_⟩,subst_constants j t h h'⟩,subst_coord j t h h'⟩
  · intro p
    unfold inc
    rw [laurent_power]
    by_cases hz : p = 0
    · simp [hz,substValue,term]
    rw [substitution_norm j p t hz h h']
    exact pow_le_one₀ h'.le h.le
  rw [subst_coord]
  exact ht
#print axioms realize
