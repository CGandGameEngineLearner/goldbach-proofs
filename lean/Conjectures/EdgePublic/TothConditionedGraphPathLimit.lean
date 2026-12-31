import Mathlib
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Uniform

set_option maxHeartbeats 900000 in
theorem Conjectures.EdgePublic.TothConditionedGraphPathLimit : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ (m r : ℕ), r ≤ m →
let Y := Fin d → ℝ
let Q := Set.Icc (0:ℚ) 1
let P := Fin r → Q → Y
∃ κ : MeasureTheory.Measure P, MeasureTheory.IsProbabilityMeasure κ ∧
 (∀ (n : ℕ) (t : Fin n → Q) (u : Fin n → Fin r → Y),
 (∫ w, Complex.exp (Complex.I*((∑ j, ∑ i, ∑ a, u j i a * w i (t j) a : ℝ):ℂ)) ∂κ) =
 ((Real.exp (-(∑ j, ∑ l, ∑ i, ∑ a, u j i a*u l i a*
  (min ((t j).val:ℝ) ((t l).val:ℝ)-((t j).val:ℝ)*((t l).val:ℝ))))):ℂ)) ∧
let J := Fin r → ℕ
∀ (z : Fin r → Y) (F : J → P → ℝ), (∀ j, Measurable (F j) ∧ ∀ p, |F j p| ≤ 1) →
(∀ j p q (u : ℝ), 0 ≤ u → (∀ i t k, |p i t k-q i t k| ≤ u) → |F j p-F j q| ≤ u) →
let weight := fun (j : J) => ∏ i,
 let t := (j i:ℝ)+1
 t^(-((d:ℝ)/2))*Real.exp (-(∑ k, (z i k)^2)/(4*t))
let L := (∑' j : J, weight j * ∫ w, F j (fun i t k =>
 (t.val:ℝ)*z i k + Real.sqrt ((j i:ℝ)+1)*w i t k) ∂κ) / (∑' j : J, weight j)
∀ ε : ℝ, 0 < ε → ∃ b₀ δ : ℝ, 1 < b₀ ∧ 0 < δ ∧ ∀ β : ℝ, b₀ ≤ β →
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

∀ (T : Finset X) (a b : Fin r → X), T.card = m →
 Function.Injective a → Function.Injective b → (∀ i, a i ∈ T ∧ b i ∈ T) →
(∀ i k, |((b i k:ℝ)-a i k)/Real.sqrt β-z i k| ≤ δ) →
let graph := fun (ω : Ω) (j : J) =>
 (∀ i, hit ω T (a i) (b i) (j i+1)) ∧
 (∀ x ∈ T, x ∉ Set.range a → ∀ k : ℕ, 0 < k → orbit ω k x ∉ T)
let path := fun (j : J) ω (i : Fin r) (u : Q) (k : Fin d) =>
 let t := (u.val:ℝ)*((j i:ℝ)+1)
 let x := π ((t-⌊t⌋₊)*β) ω (orbit ω ⌊t⌋₊ (a i))
 ((x k:ℝ)-a i k)/Real.sqrt β
let mass := (μ {ω | ∃ j, graph ω j}).toReal
0 < mass ∧ |(∑' j : J, ∫ ω in {ω | graph ω j}, F j (path j ω) ∂μ)/mass-L| ≤ ε)) := by
  intro d hd m r _hr Y Q P
  obtain ⟨κ,hκ,hchar⟩ := GPathBridge.bridge_exists hd
  refine ⟨GPathBridge.Multi.joint r κ, inferInstance,
    GPathBridge.Multi.joint_char hchar, ?_⟩
  intro J z F hm hl weight L ε he
  have hF : ∀ j, GPath.Test (F j) := fun j => ⟨(hm j).1, (hm j).2, hl j⟩
  obtain ⟨b₀,δ,hb₀,hδ,hu⟩ := GPath.uniform_limit hd m hchar z hF he
  refine ⟨b₀,δ,hb₀,hδ,?_⟩
  intro β hβ X E tip touches Ω mΩ μ hμ bells count hrange hmeas hlaw
    quiet step π hπ hpath orbit hit free T a b hT ha hb hab hdir graph path mass
  let I : TothPTL.InterchangeData d β :=
    ⟨Ω,mΩ,μ,hμ,bells,hrange,hmeas,hlaw,π,hπ,hpath⟩
  let s : GPath.Scene d r := ⟨β,I,a,b,GPath.delay d m β⟩
  exact hu s hβ rfl T hT ha hb hab hdir
