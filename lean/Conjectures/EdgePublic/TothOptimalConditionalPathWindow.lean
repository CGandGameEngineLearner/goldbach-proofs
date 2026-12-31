import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.PathComparison
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.WeightedComparisonD10
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingRates
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.HitCylinder

open TothOCW MeasureTheory

theorem Conjectures.EdgePublic.TothOptimalConditionalPathWindow : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → ∃ c C b : ℝ, 0 < c ∧ 0 < C ∧ 1 < b ∧
∀ β : ℝ, b ≤ β →
let s := (d:ℝ)/2

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let Dir := Fin d × Bool
∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
 (N : Dir → ℝ → Ξ → ℕ),
(∀ i, Measurable (N i 0)) → (∀ i t, Measurable (N i t)) →
(∀ i ξ, N i 0 ξ = 0) → (∀ i ξ, Monotone (fun t => N i t ξ)) →
(∀ (n : ℕ) (e : Fin n → Dir) (a b : Fin n → ℝ) (k : Fin n → ℕ),
 (∀ i, 0 ≤ a i ∧ a i < b i) →
 (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
 (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
 ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
let rw := fun (x : X) ξ t i => x i + (N (i,true) t ξ : ℤ) - N (i,false) t ξ
let G := fun (x y : X) => ∑' i : ℕ, (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y}).toReal

let A := ℕ × (ℚ → X)
let recX := fun (ω : Ω) (x : X) (j : ℕ) => (j,fun u : ℚ =>
 let t := min (j : ℝ) (max 0 (u:ℝ))
 π ((t - (⌊t⌋₊:ℝ))*β) ω (orbit ω ⌊t⌋₊ x))
let recY := fun (ξ : Ξ) (x : X) (j : ℕ) => (j,fun u : ℚ =>
 rw x ξ (min (j : ℝ) (max 0 (u:ℝ))*β))
let realM := fun (T : Finset X) x y (infOnly : Bool) (B : Set A) =>
 (μ {ω | (infOnly = true → free ω x) ∧
    ∃ j, hit ω T x y j ∧ recX ω x j ∈ B}).toReal
let refM := fun (x y : X) (B : Set A) => ∑' i : ℕ,
 (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y ∧ recY ξ x (i+1) ∈ B}).toReal

∀ x y : X, x ≠ y →

let D := β^(s-1)
let J := 1 + (∑ i, ((x i:ℝ)-y i)^2) / β
let u := J / D
let err := if s < 2 then u^(s-1) else if s = 2 then u*(1-Real.log u) else u

∀ flag : Bool,
let M := realM {x,y} x y flag
let H := refM x y
let dist := fun B => |M B / M Set.univ - H B / G x y|
0 < M Set.univ ∧ 0 < G x y ∧
(J ≤ D →
 (∀ B : Set A, MeasurableSet B →
  |M B - H B| ≤ C*G x y*err ∧ dist B ≤ C*err) ∧
 (∃ B : Set A, MeasurableSet B ∧ c*err ≤ dist B)) ∧
(a*β^((d:ℝ)/4) ≤ Real.sqrt (∑ i, ((x i:ℝ)-y i)^2) →
 ∃ B : Set A, MeasurableSet B ∧ c ≤ dist B))) := by
  classical
  intro d hd3 a ha
  obtain ⟨b₁, c, hb₁, hc, hlo⟩ := forbidden_lower_bounds hd3 ha
  obtain ⟨b₂, hb₂, hpos⟩ := same_orbit_pos_and_green_pos hd3
  obtain ⟨b₃, U, hb₃, hU, hup⟩ := realM_hit_univ_le hd3
  obtain ⟨b₄, V, hb₄, hV, hcyl⟩ := hit_cylinder_lower hd3 (uniform_rem_rate hd3)
  let b := max (max b₁ b₂) (max b₃ b₄)
  have hb : 1 < b := hb₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c, 2 * (U + V), b, hc, by positivity, hb, ?_⟩
  intro β hβ s X E tip touches Ω _ μ _ bells count hbell hm hp quiet step π hπm hπ
    orbit hit free Dir Ξ _ ν _ N _ hNm hN0 hmon hNlaw rw G A recX recY realM refM
    x y hxy D J u err flag M H dist
  have hβ1 : 1 ≤ β := hb.le.trans hβ
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  have hβ₁ : b₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₂ : b₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₃ : b₃ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ₄ : b₄ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hpos' := hpos hβ₂ Ω μ bells hbell hm hp π hπm hπ Ξ ν N hNm hN0 hNlaw x y hxy flag
  have hMtotal : M Set.univ =
      (μ {ω | (flag = true → free ω x) ∧ ∃ j, hit ω {x,y} x y j}).toReal := by
    simp only [M, realM, Set.mem_univ, and_true]
  have hHtotal : H Set.univ = G x y := by
    simp only [H, refM, G, Set.mem_univ, and_true]
  have hMpos : 0 < M Set.univ := hMtotal.symm ▸ hpos'.1
  have hGpos : 0 < G x y := hpos'.2
  have hF := hlo hβ₁ Ξ ν N hNm hN0 hmon hNlaw x y
  have hzero : M (forbiddenEvent d) = 0 := realM_forbiddenEvent_eq_zero μ (β := β) π x y flag
  refine ⟨hMpos, hGpos, ?_, fun hfar =>
    forbidden_event_witness M H (G x y) c hzero (hF.2.2 hfar)⟩
  intro hJD
  refine ⟨?_, forbidden_event_witness M H (G x y) (c * err) hzero (hF.2.1 hJD)⟩
  let m := realMeasure μ π β x y flag
  let h := refMeasure ν N β x y
  let : IsFiniteMeasure m := isFiniteMeasure_realMeasure μ π hπm β x y flag
  let : IsFiniteMeasure h := isFiniteMeasure_refMeasure hd3 ν N hNm hN0 hNlaw hβ1 x y
  have hmr (B : Set A) (hB : MeasurableSet B) : (m B).toReal = M B :=
    congrArg ENNReal.toReal (realMeasure_apply μ π hπm β x y flag hB)
  have hhr (B : Set A) (hB : MeasurableSet B) : (h B).toReal = H B :=
    refMeasure_apply_toReal ν N hNm β x y hB
  have hmt := hmr Set.univ MeasurableSet.univ
  have hht := (hhr Set.univ MeasurableSet.univ).trans hHtotal
  have hmu : (m Set.univ).toReal ≤ G x y + U * G x y * err := by
    rw [hmt, hMtotal]
    exact hup hβ₃ Ω μ bells hbell hm hp π hπm hπ Ξ ν N hNm hN0 hNlaw x y hxy hJD flag
  have hml : ∀ B : Set (PathSpace d), IsFinCyl B →
      (h B).toReal ≤ (m B).toReal + V * G x y * err :=
    hcyl hβ₄ Ω μ bells hbell hm hp π hπm hπ Ξ ν N hNm hN0 hmon hNlaw x y hxy hJD flag
  have hD : 0 < D := by dsimp only [D]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hu : 0 < u := div_pos hJ hD
  have he : 0 ≤ err := hu.le.trans (u_and_u_rpow_le_err hd3 hu ((div_le_one hD).mpr hJD)).1
  intro B hB
  have hcmp := path_comparison m h (hmt.symm ▸ hMpos) hGpos he hU.le hV.le hht hmu hml B hB
  rw [hmr B hB, hhr B hB, hmt] at hcmp
  exact hcmp
