import Mathlib
import Conjectures.EdgePublic.TothHistoryDecorrelation.Transfer
import Conjectures.EdgePublic.TothHistoryDecorrelation.Variance

theorem Conjectures.EdgePublic.TothHistoryDecorrelation : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C : ℝ, 0 < C ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →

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

let η := (μ {ω | free ω 0}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Z := fun t : ℝ => Real.log (Real.exp 1+t)/Real.log (Real.log (Real.exp (Real.exp 1)+t))
let χ := ((d:ℝ)-2)/(2*((d:ℝ)+2))
let Φ := fun t : ℝ => (Z t)^(2-(d:ℝ))

let bl := fun (f : (ℕ → ℝ) → ℝ) =>
 (∀ x, |f x| ≤ 1) ∧ ∀ x y (a : ℝ), (∀ i, |x i - y i| ≤ a) → |f x - f y| ≤ a

∀ (l : ℕ) (a : ℝ) (g : (ℕ → ℝ) → ℝ), 0 ≤ a → a ≤ β → bl g → Measurable g →
let m := ∫ θ, g (fun i => η*P θ i) ∂ν
let u := (d:ℝ)*V l*(β-a)
Real.sqrt (avg l a (fun σ => (avg l (β-a) (fun τ => g (ranks l (τ*σ)))-m)^2)) ≤
 C*((1+u)⁻¹ + (Z (V l))^(-χ/3)))) := by
  classical
  intro d hd
  obtain ⟨b₀,hb₀,H₀⟩ := Usha409.staticRate d hd
  obtain ⟨b₁,hb₁,H₁⟩ := History726.transfer hd (History726.var_approx hd)
  refine ⟨max b₀ b₁, hb₀.trans_le (le_max_left _ _), ?_⟩
  intro M hM
  obtain ⟨B,hB,H⟩ := H₀ M ((le_max_left _ _).trans_lt hM)
  obtain ⟨C,hC,H'⟩ := H₁ M ((le_max_right _ _).trans_lt hM) B hB
  refine ⟨C,hC,?_⟩
  intro β hβ hMβ X E tip touches Ω _ μ _ bells count hR hmeasure hpois quiet step π hπ hpath
    orbit hit free η X' E' V step' net avg len above ranks Θ _ ν _ U P hU hP hu hlaw hp
    Z χ Φ bl l a g ha hat hg hmg m u
  obtain ⟨k,hk,havg⟩ := H β ((le_max_left _ _).trans hβ) hMβ Ω μ bells hR hmeasure hpois π hπ hpath l
  have hη : 0 ≤ η := ENNReal.toReal_nonneg
  have hη1 : η ≤ 1 := MeasureTheory.measureReal_le_one (μ := μ) (s := {ω | free ω 0})
  have hstick := Usha409.stickAvg k hk η hη hη1 Θ ν U P hU hP hu hlaw hp g hg hmg
  have hm : |m| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa using
      (MeasureTheory.norm_integral_le_of_norm_le_const
        (μ := ν) (f := fun θ => g (fun i => η * P θ i)) (C := 1)
        (Filter.Eventually.of_forall fun θ => (Real.norm_eq_abs _).le.trans (hg.1 _)))
  apply H' β ((le_max_right _ _).trans hβ) hMβ l a g m ha hat hg hm
  refine le_trans (abs_sub_le _ _ _) (le_trans (add_le_add le_rfl hstick) ?_)
  exact le_trans (le_add_of_nonneg_right (by positivity)) (havg g hg)
