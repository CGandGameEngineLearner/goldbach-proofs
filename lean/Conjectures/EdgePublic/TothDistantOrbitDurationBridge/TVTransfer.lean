import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TVRecord

noncomputable section
open MeasureTheory TothPTL DistantTV
open scoped Classical
namespace DistantBridge

variable {d : ℕ} {β : ℝ}

def realMass (I : InterchangeData d β) (x y : Lat d) : ℝ :=
  (I.μ {ω | ∃ j, ω ∈ event I x y j}).toReal

def realArg (I : InterchangeData d β) (x y : Lat d) (F : ℝ → W d → ℝ) : ℝ :=
  let r := TothGreen.radius (y-x)
  ∑' j : ℕ, ∫ ω in event I x y j,
    F (((j:ℝ)+1)*β/r^2) (fun _i u i =>
      let t := (u.val:ℝ)*((j:ℝ)+1)
      let z := I.π ((t-⌊t⌋₊)*β) ω (orb I x ⌊t⌋₊ ω)
      ((z i:ℝ)-x i)/r) ∂I.μ

theorem realArg_one (I : InterchangeData d β) (x y : Lat d) :
    realArg I x y (fun _ _ => 1) = realMass I x y := by
  have h : {ω | ∃ j, ω ∈ event I x y j} = ⋃ j, event I x y j := by ext; simp
  rw [realMass,h,measure_iUnion (event_disj I x y) (event_meas I x y),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top I.μ _)]
  exact tsum_congr fun j => by simp [Measure.real]

end DistantBridge

namespace DistantTV
open DistantBridge TothFarBridge

variable {d : ℕ} {β : ℝ}

lemma clamp {k : ℕ} (u : Q) :
    min (k:ℝ) (max 0 ((u.val*k:ℚ):ℝ)) = (u.val:ℝ)*k := by
  have hu : (0:ℝ) ≤ u.val := by exact_mod_cast u.property.1
  have hu' : (u.val:ℝ) ≤ 1 := by exact_mod_cast u.property.2
  rw [Rat.cast_mul,Rat.cast_natCast,max_eq_right (mul_nonneg hu (Nat.cast_nonneg _)),
    min_eq_right (mul_le_of_le_one_left (Nat.cast_nonneg _) hu')]

lemma actual_eq (I : InterchangeData d β) (x y : Lat d) (F : ℝ → W d → ℝ)
    (hm : Measurable (Function.uncurry F)) (hb : ∀ t p, |F t p| ≤ 1)
    [IsFiniteMeasure (mix I.μ (event I x y) (Xrec I x))] :
    realArg I x y F = ∫ z, test x β (TothGreen.radius (y-x)) F z
      ∂(mix I.μ (event I x y) (Xrec I x)) := by
  rw [mix_int I.μ _ (Xrec_meas I x) (test_meas _ _ _ hm) (fun _ => hb _ _)]
  refine tsum_congr fun j => integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [test,Xrec,TothCapstone.recX,clamp]
  simp only [Nat.cast_add,Nat.cast_one,orb]

lemma pin_eq (R : RWData d) (β : ℝ) (x y : Lat d) (j : ℕ) (ξ : R.Ξ) :
    ξ ∈ pin R β x y j ↔ disp R.N ξ (((j:ℝ)+1)*β) = y-x := by
  have he (t : ℝ) : rwPos R x ξ t = disp R.N ξ t + x := by
    ext i
    simp only [rwPos,disp,Pi.add_apply]
    ring
  unfold pin
  simp only [Set.mem_ofPred_eq,he,eq_sub_iff_add_eq]

lemma ref_eq (R : RWData d) (β : ℝ) (x y : Lat d) (F : ℝ → W d → ℝ)
    (hm : Measurable (Function.uncurry F)) (hb : ∀ t p, |F t p| ≤ 1)
    [IsFiniteMeasure (mix R.ν (pin R β x y) (Yrec R β x))] :
    refArg R β x y F = ∫ z, test x β (TothGreen.radius (y-x)) F z
      ∂(mix R.ν (pin R β x y) (Yrec R β x)) := by
  rw [mix_int R.ν _ (Yrec_meas R β x) (test_meas _ _ _ hm) (fun _ => hb _ _)]
  refine tsum_congr fun j => ?_
  rw [← integral_indicator (pin_meas R β x y j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Set.indicator,pin_eq,test,Yrec,TothCapstone.recY,clamp]
  simp only [Nat.cast_add,Nat.cast_one]
  split_ifs
  · refine congrArg (F _) (funext fun _ => funext fun u => funext fun i => ?_)
    simp only [disp,TothCapstone.rwPos,Int.cast_sub,Int.cast_add]
    ring
  · exact rfl

lemma actual_set (I : InterchangeData d β) (x y : Lat d)
    (s : Set (Hist d)) (hs : MeasurableSet s) :
    mix I.μ (event I x y) (Xrec I x) s =
      I.μ {ω | (true = true → free I x ω) ∧
        ∃ j, hit I x y j ω ∧ TothCapstone.recX I.π β ω x j ∈ s} := by
  rw [mix_union I.μ (Xrec_meas I x) (event_meas I x y) (event_disj I x y) hs]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j,⟨hf,hj⟩,hr⟩
    exact ⟨fun _ => hf,j+1,hj,hr⟩
  · rintro ⟨hf,j,hj,hr⟩
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero 0 hj.1)
    | succ j => exact ⟨j,⟨hf trivial,hj⟩,hr⟩

lemma ref_set (R : RWData d) (β : ℝ) (x y : Lat d)
    (s : Set (Hist d)) (hs : MeasurableSet s) :
    (mix R.ν (pin R β x y) (Yrec R β x)).real s =
     ∑' j : ℕ, (R.ν {ξ | rwPos R x ξ (((j:ℝ)+1)*β) = y ∧ Yrec R β x j ξ ∈ s}).toReal := by
  rw [Measure.real,mix_set R.ν _ (Yrec_meas R β x) hs,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top R.ν _)]
  rfl

end DistantTV
end
