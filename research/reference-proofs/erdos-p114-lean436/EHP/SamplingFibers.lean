module

public import EHP.SamplingArea

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal

namespace EHP

def samplingAngleCell (k j : ℕ) : Set ℝ :=
  Ioo ((j : ℝ)*Real.pi/(k : ℝ)) (((j : ℝ)+1)*Real.pi/(k : ℝ))

theorem samplingDirection_mem_cell (f : ℂ → ℂ) (k j : ℕ) (hk : 0 < k) (z : ℂ) :
    samplingDirection f k j z ∈ samplingAngleCell k j := by
  have ha := projectiveArgument_mem (f z)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  dsimp [samplingDirection,samplingAngleCell]
  constructor
  · apply (div_lt_div_iff_of_pos_right hkR).mpr
    linarith [ha.2]
  · apply (div_lt_div_iff_of_pos_right hkR).mpr
    linarith [ha.1]

theorem rotated_target_line_periodic (z : ℂ) :
    Function.Periodic (fun φ : ℝ =>
      (Complex.exp (-(φ : ℂ)*Complex.I)*z).im=0) Real.pi := by
  intro φ
  have he : Complex.exp (-((φ+Real.pi : ℝ) : ℂ)*Complex.I)=
      -Complex.exp (-(φ : ℂ)*Complex.I) := by
    rw [show -((φ+Real.pi : ℝ) : ℂ)*Complex.I =
      -(φ : ℂ)*Complex.I-(Real.pi : ℂ)*Complex.I by push_cast; ring,
      Complex.exp_sub_pi_mul_I]
  have he' : Complex.exp (-(((φ+Real.pi : ℝ) : ℂ)*Complex.I))=
      -Complex.exp (-((φ : ℂ)*Complex.I)) := by simpa only [neg_mul] using he
  simp only [he',neg_mul,Complex.neg_im,neg_eq_zero]

theorem samplingDirection_fiber (f : ℂ → ℂ) (k j : ℕ) (hk : 0 < k)
    (θ : ℝ) (hθ : θ ∈ samplingAngleCell k j) (z : ℂ) :
    ((f z).re ≠ 0 ∧ samplingDirection f k j z=θ) ↔
      (f z ≠ 0 ∧ (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let a := Real.pi/2+(j : ℝ)*Real.pi-(k : ℝ)*θ
  have ha : a ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    have h₁ := (div_lt_iff₀ hkR).mp hθ.1
    have h₂ := (lt_div_iff₀ hkR).mp hθ.2
    dsimp [a]
    constructor <;> linarith
  have hperiod : ((Complex.exp (-(a : ℂ)*Complex.I)*f z).im=0) =
      ((Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0) := by
    have h := ((rotated_target_line_periodic (f z)).nat_mul j) (Real.pi/2-(k : ℝ)*θ)
    convert h using 1; dsimp [a]; push_cast; ring_nf
  have heq : samplingDirection f k j z=θ ↔ projectiveArgument (f z)=a := by
    unfold samplingDirection
    rw [div_eq_iff hkR.ne']
    dsimp [a]
    constructor <;> intro h <;> linarith
  rw [heq]
  constructor
  · rintro ⟨hre,he⟩
    have hn : f z≠0 := fun hz => hre (by rw [hz]; rfl)
    refine ⟨hn,?_⟩
    rw [← hperiod]
    exact (projectiveArgument_fiber (f z) hn a ha).mp ⟨hre,he⟩
  · rintro ⟨hn,he⟩
    apply (projectiveArgument_fiber (f z) hn a ha).mpr
    rwa [hperiod]

theorem samplingPlaneMap_fiber (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) (θ h : ℝ) :
    samplingPlaneMap f k j z=(θ : ℂ)+(h : ℂ)*Complex.I ↔
      samplingDirection f k j z=θ ∧ (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h := by
  constructor
  · intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [samplingPlaneMap,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_add,add_zero,mul_one,sub_zero] at hr hi
    refine ⟨hr,?_⟩
    simpa only [Complex.mul_im,hr] using hi
  · rintro ⟨hθ,hh⟩
    simp only [samplingPlaneMap,hθ,hh]

def sampledPointCount (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ f z ≠ 0 ∧
    (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0 ∧
    (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞)

theorem sampling_branch_count_eq (f : ℂ → ℂ) (S : Set ℂ)
    (k j : ℕ) (hk : 0 < k) (θ h : ℝ) (hθ : θ ∈ samplingAngleCell k j) :
    planeFiberCount (samplingPlaneMap f k j) (S \ {z : ℂ | (f z).re=0})
      ((θ : ℂ)+(h : ℂ)*Complex.I) = sampledPointCount f S k θ h := by
  apply congrArg (fun T : Set ℂ => (T.encard : ℝ≥0∞))
  ext z
  simp only [Set.mem_ofPred_eq,Set.mem_sdiff,samplingPlaneMap_fiber]
  rw [show ((z ∈ S ∧ (f z).re≠0) ∧ samplingDirection f k j z=θ ∧
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h) ↔
    (z ∈ S ∧ ((f z).re≠0 ∧ samplingDirection f k j z=θ) ∧
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h) by tauto,
    samplingDirection_fiber f k j hk θ hθ z]
  tauto

theorem sampling_branch_count_zero (f : ℂ → ℂ) (S : Set ℂ)
    (k j : ℕ) (hk : 0 < k) (θ h : ℝ) (hθ : θ ∉ samplingAngleCell k j) :
    planeFiberCount (samplingPlaneMap f k j) (S \ {z : ℂ | (f z).re=0})
      ((θ : ℂ)+(h : ℂ)*Complex.I) = 0 := by
  have he : {z : ℂ | z ∈ S \ {z : ℂ | (f z).re=0} ∧
      samplingPlaneMap f k j z=(θ : ℂ)+(h : ℂ)*Complex.I} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have heq := ((samplingPlaneMap_fiber f k j z θ h).mp hz.2).1
    exact hθ (heq ▸ samplingDirection_mem_cell f k j hk z)
  simp only [planeFiberCount,he,Set.encard_empty,ENat.toENNReal_zero]

end EHP
