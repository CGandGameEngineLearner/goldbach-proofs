import Conjectures.EdgePublic.TothPoissonTableOfLoops.PathLaws
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TightMax

noncomputable section
open MeasureTheory TothPTL GPathHeat GPathBridge.RW
open scoped Classical
namespace GPathControl

variable {d : ℕ} {β : ℝ}
abbrev Trace (d : ℕ) := ℚ → Lat d

def stamp (β : ℝ) (q : ℚ) := (clamp01 q : ℝ) * β

lemma stamp_zero (β : ℝ) : stamp β 0 = 0 := by simp [stamp,clamp01]
lemma stamp_one (β : ℝ) : stamp β 1 = β := by simp [stamp,clamp01]

def line (I : InterchangeData d β) (x : Lat d) (ω : I.Ω) (q : ℚ) :=
  I.π (stamp β q) ω x
def walk (R : RWData d) (β : ℝ) (x : Lat d) (ξ : R.Ξ) (q : ℚ) :=
  rwPos R x ξ (stamp β q)
lemma line_meas (I : InterchangeData d β) (x : Lat d) : Measurable (line I x) :=
  measurable_pi_iff.mpr fun _ => I.hπ_meas _ _
lemma walk_meas (R : RWData d) (β : ℝ) (x : Lat d) : Measurable (walk R β x) :=
  measurable_pi_iff.mpr fun _ => measurable_rwPos _ _ _

lemma one_law (hβ : 0 < β) (I : InterchangeData d β) (R : RWData d) (x : Lat d)
    (E : Set (Trace d)) (he : MeasurableSet E) :
    I.μ.real (line I x ⁻¹' E) = R.ν.real (walk R β x ⁻¹' E) := by
  let v : Xr d 1 := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
  let B : Set (Fin 1 → ℚ → Lat d) := (fun p => p 0) ⁻¹' E
  have hB : MeasurableSet B := measurable_pi_apply 0 he
  have hl := good_event_law_eq hβ I R v
    (fun i j h => (h (Subsingleton.elim i j)).elim) hB
  have hG : Good_int I v.val = Set.univ := by
    ext ω
    exact iff_of_true (fun _ _ _ i j h => (h (Subsingleton.elim i j)).elim) trivial
  have hR : Good_rw R β v.val = Set.univ := by
    ext ξ
    exact iff_of_true (fun _ _ _ i j h => (h (Subsingleton.elim i j)).elim) trivial
  rw [hG,hR,Set.univ_inter,Set.univ_inter] at hl
  have hmp := measurePreserving_eval (fun _ : Fin 1 => R.ν) 0
  have hh := hmp.measure_preimage ((walk_meas R β x he).nullMeasurableSet)
  exact hl.trans (congrArg ENNReal.toReal hh)

def off (β a b z : ℝ) (q₀ : ℚ) : Set (Trace d) :=
  {p | ∃ q : ℚ, a ≤ stamp β q ∧ stamp β q ≤ b ∧
    ∃ i, z < |(p q i:ℝ) - p q₀ i|}

lemma off_meas (β a b z : ℝ) (q₀ : ℚ) :
    MeasurableSet (off (d:=d) β a b z q₀) := by
  have he : off (d:=d) β a b z q₀ = ⋃ q : ℚ, ⋃ (_ : a ≤ stamp β q), ⋃ (_ : stamp β q ≤ b),
      ⋃ i, {p : Trace d | z < |(p q i:ℝ) - p q₀ i|} := by
    ext p
    simp [off,and_left_comm]
  rw [he]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun i => ?_
  exact measurableSet_lt measurable_const (by fun_prop)

lemma off_shift (R : RWData d) (β a b z : ℝ) (q₀ : ℚ) (x : Lat d) :
    walk R β x ⁻¹' off β a b z q₀ = walk R β 0 ⁻¹' off β a b z q₀ := by
  have h (ξ : R.Ξ) (q : ℚ) (i : Fin d) :
      (walk R β x ξ q i : ℝ) - walk R β x ξ q₀ i =
      (walk R β 0 ξ q i : ℝ) - walk R β 0 ξ q₀ i := by
    unfold walk rwPos
    simp only [Int.cast_sub,Int.cast_add,Pi.zero_apply,Int.cast_zero]
    ring
  ext ξ
  simp only [Set.mem_preimage,off,Set.mem_ofPred_eq,h]

lemma off_forward (hβ : 0 < β) (I : InterchangeData d β) (R : RWData d)
    (x : Lat d) (a b z : ℝ) (q₀ : ℚ) :
    I.μ.real (line I x ⁻¹' off β a b z q₀) =
      R.ν.real (walk R β 0 ⁻¹' off β a b z q₀) := by
  rw [one_law hβ I R x _ (off_meas _ _ _ _ _),off_shift]

def back (I : InterchangeData d β) (y : Lat d) (ω : I.Ω) :=
  line I ((I.π β ω).symm y) ω

lemma off_backward (hβ : 0 < β) (I : InterchangeData d β) (R : RWData d)
    (y : Lat d) (a b z : ℝ) (q₀ : ℚ) :
    I.μ.real (back I y ⁻¹' off β a b z q₀) ≤
      R.ν.real (walk R β 0 ⁻¹' off β a b z q₀) := by
  let E := off (d:=d) β a b z q₀
  let B := E ∩ (fun p => p 1) ⁻¹' {y}
  have hB : MeasurableSet B := (off_meas _ _ _ _ _).inter
    (measurable_pi_apply 1 (measurableSet_singleton y))
  let f := fun x => line I x ⁻¹' B
  let g := fun x => walk R β x ⁻¹' B
  have h : I.μ.real (back I y ⁻¹' E) ≤ 1 * R.ν.real (walk R β 0 ⁻¹' E) := by
    refine dominate zero_le_one f g ?_ ?_ ?_ (fun x => walk_meas R β x hB)
      (fun x => le_of_eq ((one_law hβ I R x B hB).trans (one_mul _).symm))
    · intro ω h
      refine Set.mem_iUnion.mpr ⟨(I.π β ω).symm y,h,?_⟩
      change line I ((I.π β ω).symm y) ω 1 = y
      rw [line,stamp_one,Equiv.apply_symm_apply]
    · intro x
      have heq : walk R β x ⁻¹' E = walk R β 0 ⁻¹' E := off_shift R _ _ _ _ _ _
      rw [← heq]
      exact Set.preimage_mono Set.inter_subset_left
    · intro x x' hxx
      refine Set.disjoint_left.mpr fun ξ h₁ h₂ => hxx ?_
      have he : walk R β x ξ 1 = walk R β x' ξ 1 :=
        Eq.trans (show walk R β x ξ 1 = y from h₁.2) (Eq.symm h₂.2)
      funext i
      have h := congrFun he i
      unfold walk rwPos at h
      exact add_right_cancel (sub_left_inj.mp h)
  rw [one_mul] at h
  exact h

end GPathControl
end
