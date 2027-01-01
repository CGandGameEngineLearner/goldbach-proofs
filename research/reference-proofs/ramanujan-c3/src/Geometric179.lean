import Recover179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]


variable {l : Type} [Field l] [IsUltrametricDist K]
  [Algebra (LaurentSeries k) (LaurentSeries l)]
local notation "σ" => algebraMap (LaurentSeries k) (LaurentSeries l)


variable [CompleteSpace K] [Finite k] [Finite l]
  [IsAlgClosed K] [FiniteDimensional (LaurentSeries k) (LaurentSeries l)]

theorem coordinate_lift (D : IntegralChart k l) (j : k →+* K)
    (t : K) (ht : ‖t‖ < 1) (ht' : 0 < ‖t‖)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    (hr : ‖t‖ ∈ Set.Icc (a ^ degreeIndex D) (b ^ degreeIndex D)) :
    ∃ (j' : l →+* K) (u : K) (hu : ‖u‖ < 1) (hu' : 0 < ‖u‖),
      ‖u‖ ∈ Set.Icc a b ∧ ∀ x, laurentHom j' u hu hu' (σ x) = laurentHom j t ht ht' x := by
  let g := laurentHom j t ht ht'
  have h : BoundedPoint g := by
    intro p
    rw [show g (inc k p) = substValue j p t from laurent_power j p t ht ht']
    by_cases hp : p = 0
    · simp [hp,substValue,term]
    rw [substitution_norm j p t hp ht ht']
    exact pow_le_one₀ ht'.le ht.le
  have hx : g (coord k) = t := by
    unfold coord inc
    rw [show algebraMap (PowerSeries k) (LaurentSeries k) X =
      HahnSeries.single (1 : ℤ) 1 from PowerSeries.coe_X]
    exact parameter j t ht ht'
  obtain ⟨G,hg,hG,hr'⟩ := lift_annulus D g h ha.le (ha.le.trans hab) (hx.symm ▸ hr)
  have hu := hr'.2.trans_lt hb
  have hu' := ha.trans_le hr'.1
  refine ⟨constants G,G (coord l),hu,hu',hr',?_⟩
  intro x
  rw [← hG.recover hu hu']
  exact DFunLike.congr_fun hg x
#print axioms coordinate_lift
