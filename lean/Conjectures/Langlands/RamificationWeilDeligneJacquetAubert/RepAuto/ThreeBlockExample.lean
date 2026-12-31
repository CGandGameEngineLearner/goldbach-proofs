import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.ThreeBlockConstantTerm
import Mathlib.Topology.Instances.ZMod
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Data.ZMod.Basic

/-!
# An infinite profinite test of the central integral

Take the diagonal copy of 𝔽₂ in (∏ ℕ, 𝔽₂) × 𝔽₂. The additive quotient is
the Cantor group (∏ ℕ, 𝔽₂). The diagonal is a subfield, not an ideal.
The central character uses the first coordinate **after** the left-coset
correction. Its mean vanishes, whereas the constant section integrates to 1.
-/

noncomputable section

namespace LFInfra.RepAuto.ThreeBlock.Binary

open MeasureTheory TopologicalSpace

abbrev A := ℕ → ZMod 2
abbrev R := A × ZMod 2

def diag (t : ZMod 2) : R := (fun _ => t, t)

def difference : R →+ A where
  toFun x := fun i => x.1 i - x.2
  map_zero' := by ext; simp
  map_add' x y := by ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem kernel (x : R) : difference x = 0 ↔ x = diag x.2 := by
  constructor
  · intro h
    refine Prod.ext ?_ rfl
    funext i
    exact sub_eq_zero.mp (congrFun h i)
  · intro h
    rw [h]
    funext i
    exact sub_self _

def chart : Chart R A where
  p := difference
  mul_ker := by
    intro x y hx hy
    rw [(kernel x).mp hx, (kernel y).mp hy]
    funext i
    exact sub_self _
  s a := (a, 0)
  ps a := by funext i; exact sub_zero _

theorem measurable_p : Measurable chart.p := by
  change Measurable (fun x : R => fun i : ℕ => x.1 i - x.2)
  fun_prop

theorem measurable_s : Measurable chart.s := by
  change Measurable (fun a : A => (a, (0 : ZMod 2)))
  fun_prop

def whole : PositiveCompacts A := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

abbrev μ : Measure A := Measure.addHaarMeasure whole

theorem haar : μ.IsAddHaarMeasure := inferInstance

theorem normalized : IsProbabilityMeasure μ :=
  ⟨Measure.addHaarMeasure_self (K₀ := whole)⟩

theorem quotient_compact : CompactSpace chart.Space :=
  chart.compact_space (S := Set.univ) isCompact_univ (fun a => ⟨chart.s a, Set.mem_univ _, chart.ps a⟩)

theorem quotient_probability : IsProbabilityMeasure (chart.probability μ) := by
  let _ := normalized
  exact chart.probability_normalized μ

theorem quotient_invariant (g : Triple R) :
    MeasurePreserving (chart.translate g) (chart.probability μ) (chart.probability μ) := by
  let _ := normalized
  exact chart.right_invariant μ measurable_p measurable_s g

def signChar : AddChar (ZMod 2) ℂ where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro a b
    have h (t : ZMod 2) : t = 0 ∨ t = 1 := by
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      simp [show (1 + 1 : ZMod 2) = 0 by decide]

def χ : AddChar A ℂ where
  toFun a := signChar (a 0)
  map_zero_eq_one' := signChar.map_zero_eq_one
  map_add_eq_mul' _ _ := signChar.map_add_eq_mul _ _

theorem χ_one : χ 1 = -1 := by
  change (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1
  simp

theorem nontrivial : χ ≠ 1 := by
  intro h
  have hh := χ_one
  rw [h, one_apply] at hh
  norm_num at hh

theorem character_integrable : Integrable χ μ := by
  have hc : Continuous (fun a : A => signChar (a 0)) :=
    (continuous_of_discreteTopology (f := fun i : ZMod 2 => signChar i)).comp (continuous_apply 0)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem average_zero : (∫ a, χ a ∂μ) = 0 := by
  apply integral_eq_zero_of_add_left_eq_neg (g := (1 : A))
  intro a
  rw [χ.map_add_eq_mul, χ_one, neg_one_mul]

def θ (n : Triple R) : ℂ := χ (chart.coord n).2

theorem invariant : chart.LeftInvariant θ := by
  intro l h n
  rw [θ, chart.coord_mul h, θ]

/-- Reduction at the first and distinguished coordinates. -/
def reduce (n : Triple R) : Triple (ZMod 2 × ZMod 2) :=
  (((n.1.1.1 0, n.1.1.2), (n.1.2.1 0, n.1.2.2)), (n.2.1 0, n.2.2))

theorem reduce_mul (n m : Triple R) : reduce (mul n m) = mul (reduce n) (reduce m) := rfl

def level : Set (Triple R) := reduce ⁻¹' {0}

theorem continuous_reduce : Continuous reduce := by unfold reduce; fun_prop

theorem open_level : IsOpen level := (isOpen_discrete _).preimage continuous_reduce

theorem compact_level : IsCompact level :=
  (isClosed_singleton.preimage continuous_reduce).isCompact

theorem zero_level : (0 : Triple R) ∈ level := rfl

theorem level_mul {k l : Triple R} (hk : k ∈ level) (hl : l ∈ level) : mul k l ∈ level := by
  change reduce k = 0 at hk
  change reduce l = 0 at hl
  change reduce (mul k l) = 0
  rw [reduce_mul, hk, hl, mul_zero]

theorem level_inverse {k : Triple R} (hk : k ∈ level) : inverse k ∈ level := by
  change inverse (reduce k) = 0
  rw [show reduce k = 0 from hk]
  simp [inverse, Prod.mk_zero_zero]

/-- Projecting the raw central coordinate does not descend to this quotient. -/
theorem correction_needed : ∃ n m, chart.project n = chart.project m ∧
    chart.p n.2 ≠ chart.p m.2 := by
  let n : Triple R := ((0, chart.s 1), 0)
  let l : Triple R := ((1, 0), 0)
  have hl : chart.lattice l := by
    refine ⟨?_, map_zero _, map_zero _⟩
    funext i
    exact sub_self _
  exact ⟨n, mul l n, (chart.project_eq_iff _ _).mpr ⟨l, hl, rfl⟩,
    by simp [mul, n, l, chart.ps]⟩

theorem right_fixed (n : Triple R) (k : Triple R) (hk : k ∈ level) : θ (mul n k) = θ n := by
  let test (t : Triple (ZMod 2 × ZMod 2)) :=
    signChar ((t.2.1 - (t.1.1.1 - (t.1.1.1 - t.1.1.2)) * t.1.2.1) -
      (t.2.2 - (t.1.1.2 - 0) * t.1.2.2))
  change test (reduce (mul n k)) = test (reduce n)
  rw [reduce_mul, show reduce k = 0 from hk, mul_zero]

theorem loc : IsLocallyConstant θ :=
  locallyConstant_of_right_fixed open_level zero_level right_fixed

theorem fiber_zero (x y : A) : chart.center μ θ (chart.s x) (chart.s y) = 0 := by
  have h (z : A) : θ ((chart.s x, chart.s y), chart.s z) = χ z :=
    congrArg (fun t => χ t.2) (chart.coord_rep ((x, y), z))
  unfold Chart.center
  simp_rw [h]
  exact average_zero

theorem measurable_grid : OpensMeasurableSpace (Triple R) :=
  Prod.opensMeasurableSpace (α := R × R) (β := R)

theorem borel_zero : chart.borel μ invariant = 0 := by
  let _ := measurable_grid
  let _ := normalized
  let _ := quotient_compact
  rw [chart.integral_center μ invariant loc.continuous measurable_s]
  simp [fiber_zero]

theorem stages_zero : (∫ x, chart.radical μ θ (chart.s x) ∂μ) = 0 := by
  let _ := measurable_grid
  let _ := normalized
  let _ := quotient_compact
  rw [← chart.transitivity_fixed μ invariant open_level zero_level right_fixed measurable_s]
  exact borel_zero

theorem constant_one : (∫ _ : chart.Space, (1 : ℂ) ∂chart.probability μ) = 1 := by
  let _ := quotient_probability
  simp

theorem not_dirac (q : chart.Space) : chart.probability μ ≠ Measure.dirac q := by
  intro h
  have h₀ := borel_zero
  let _ := measurable_grid
  unfold Chart.borel at h₀
  rw [h, integral_dirac' _ _ (chart.measurable_descend invariant
    loc.continuous.measurable).stronglyMeasurable] at h₀
  revert h₀
  induction q using Quotient.inductionOn with
  | _ n =>
    change θ n = 0 → False
    change (if (chart.coord n).2 0 = 0 then (1 : ℂ) else -1) = 0 → False
    split <;> simp

end LFInfra.RepAuto.ThreeBlock.Binary
