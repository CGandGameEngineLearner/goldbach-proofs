import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Shared
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MeasureTVExtension

noncomputable section
open TothPTL MeasureTheory
open scoped Classical
namespace GPath.Scene
variable {d r : ℕ} (s : Scene d r)

def orbit (ω : s.I.Ω) (n : ℕ) (x : Lat d) := Nat.iterate (s.I.π s.β ω : Lat d → Lat d) n x

def graph (T : Finset (Lat d)) (ω : s.I.Ω) (j : J r) : Prop :=
  (∀ i, 0 < j i+1 ∧ s.orbit ω (j i+1) (s.a i) = s.b i ∧
    ∀ k : ℕ, 0 < k → k < j i+1 → s.orbit ω k (s.a i) ∉ T) ∧
  (∀ x ∈ T, x ∉ Set.range s.a → ∀ k : ℕ, 0 < k → s.orbit ω k x ∉ T)

def track (j : J r) (ω : s.I.Ω) : U d r := fun i u k =>
  let t := (u.val:ℝ)*((j i:ℝ)+1)
  let x := s.I.π ((t-⌊t⌋₊)*s.β) ω (s.orbit ω ⌊t⌋₊ (s.a i))
  ((x k:ℝ)-s.a i k)/Real.sqrt s.β

def mass (T : Finset (Lat d)) : ℝ :=
  (s.I.μ {ω | ∃ j, s.graph T ω j}).toReal

def arg (T : Finset (Lat d)) (F : J r → U d r → ℝ) : ℝ :=
  ∑' j, ∫ ω in {ω | s.graph T ω j}, F j (s.track j ω) ∂s.I.μ

lemma mass_one (T : Finset (Lat d)) (hbT : ∀ i, s.b i ∈ T) :
    s.arg T (fun _ _ => 1) = s.mass T := by
  let A (j : J r) := {ω | s.graph T ω j}
  have he : {ω | ∃ j, s.graph T ω j} = ⋃ j, A j := by ext; simp [A]
  have hm (j) : MeasurableSet (A j) :=
    TothJBE.measurableSet_graph (s.I.π s.β) (s.I.hπ_meas s.β) T s.a s.b j
  have hd : Pairwise (Function.onFun Disjoint A) := fun _ _ h =>
    Set.disjoint_left.mpr fun ω h₁ h₂ =>
      h (TothJBE.graph_unique_j (s.I.π s.β) T s.a s.b hbT ω h₁.1 h₂.1)
  rw [mass,he,measure_iUnion hd hm,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top s.I.μ _)]
  exact tsum_congr fun j => by simp [A,Measure.real]

end GPath.Scene
end
