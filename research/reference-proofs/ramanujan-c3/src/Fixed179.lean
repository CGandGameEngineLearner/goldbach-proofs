import Branch179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]


variable {l : Type} [Field l] [IsUltrametricDist K]
  [Algebra (LaurentSeries k) (LaurentSeries l)]
local notation "σ" => algebraMap (LaurentSeries k) (LaurentSeries l)




variable [IsAlgClosed K] [FiniteDimensional (LaurentSeries k) (LaurentSeries l)]
variable (D : IntegralChart k l) (c : k ≃+* l)
  (hc : ∀ x, D.i (C x) = C (c x)) (j : l →+* K)

include hc in
theorem fixed_values {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {V : Type} (f : (LaurentSeries k →+* K) → V) :
    (fun G => f (G.comp σ)) '' branch j a b =
      f '' branch (j.comp c.toRingHom) (a ^ degreeIndex D) (b ^ degreeIndex D) := by
  rw [← image_branch D c hc j ha hb,Set.image_image]

include hc in
theorem fixed_lift [CompleteSpace K] [Finite l] {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    {g : LaurentSeries k →+* K}
    (hg : g ∈ branch (j.comp c.toRingHom) (a ^ degreeIndex D) (b ^ degreeIndex D)) :
    ∃ (u : K) (hu : ‖u‖ < 1) (hp : 0 < ‖u‖),
      ‖u‖ ∈ Set.Icc a b ∧ (laurentHom j u hu hp).comp σ = g := by
  rw [← image_branch D c hc j ha.le (ha.le.trans hab)] at hg
  obtain ⟨G,⟨⟨hG,hr⟩,hj⟩,rfl⟩ := hg
  have hu := hr.2.trans_lt hb
  have hp := ha.trans_le hr.1
  refine ⟨G (coord l),hu,hp,hr,?_⟩
  have he := hG.recover hu hp
  rw [hj] at he
  rw [← he]
#print axioms fixed_lift
#print axioms fixed_values
