-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Existence.Flags.MeasurableFamilies

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {a b a' b' c ε : ℝ} {y y' : Ω → Flag α} {z : Flag α} {j : ℕ}

theorem Bdd.abs_pair_sub (h : z.LawSupportedIn (Icc a b)) (u v : Flag α) : |pair u z - pair v z| ≤ max |a| |b| * dist u v := Flags.abs_pair_sub (h.mono (by grind)) u v

namespace Random

theorem const (h : z.LawSupportedIn (Icc a b)) : Random (fun _ : Ω => z) a b := ⟨stronglyMeasurable_const, fun _ => h⟩

variable (h : Random y a b)
include h

theorem comp {f : Ω' → Ω} (m : Measurable f) : Random (fun ω => y (f ω)) a b := ⟨h.measurable.comp_measurable m, fun _ => h.lawSupportedIn₂ _⟩
theorem map {f : Map α β} (e : f.IsEmb) : Random (fun ω => (y ω).map f) a b :=
  ⟨(Isometry.of_dist_eq e.dist).continuous.comp_stronglyMeasurable h.measurable, fun _ => (h.lawSupportedIn₂ _).map f⟩

theorem smul (p : 0 ≤ c) : Random (fun ω => c • y ω) (c * a) (c * b) := ⟨h.measurable.const_smul c, fun _ => lawSupportedIn_Icc_smul (h.lawSupportedIn₂ _) p⟩

theorem add [CompleteSpace α] (k : Random y' a' b') : Random (fun ω => y ω + y' ω) (a + a') (b + b') :=
  ⟨h.measurable.add k.measurable, fun _ => lawSupportedIn_Icc_add (h.lawSupportedIn₂ _) (k.lawSupportedIn₂ _)⟩

theorem inf (k : Random y' a b) : Random (fun ω => y ω ⊓ y' ω) a b :=
  have d (u v w x : Flag α) : dist (u ⊓ v) (w ⊓ x) ≤ dist u w + dist v x :=
    (integrates_dist ..).le ((integrates_dist ..).add (integrates_dist ..)) fun _ => dist_inf_inf ..
  ⟨(LipschitzWith.uncurry (f := fun y z : Flag α => y ⊓ z) (fun z => .mk_one fun u v => by simpa using d u z v z) fun z => .mk_one fun u v => by
    simpa using d z u z v).continuous.comp_stronglyMeasurable (h.measurable.prodMk k.measurable), fun _ => lawSupportedIn_inf (h.lawSupportedIn₂ _) (k.lawSupportedIn₂ _)⟩

section
variable [IsFiniteMeasure μ]

theorem integrable {f : Flag α → ℝ} (C : ℝ) (l : ∀ u v : Flag α, u.LawSupportedIn (Icc a b) → v.LawSupportedIn (Icc a b) → |f u - f v| ≤ C * dist u v) :
    Integrable (fun ω => f (y ω)) μ := by
  obtain ⟨g, k, e⟩ := (LipschitzOnWith.of_dist_le' (f := f) (s := {u : Flag α | u.LawSupportedIn (Icc a b)}) fun u p v q => l u v p q).extend_real
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty Ω; · exact .of_isEmpty
  simp only [e (h.lawSupportedIn₂ _)]
  exact .of_bound (k.continuous.comp_stronglyMeasurable h.measurable).aestronglyMeasurable _ (.of_forall fun ω =>
    norm_le_norm_add_const_of_dist_le (k.dist_le_mul_of_le (dist_le_width (h.lawSupportedIn₂ ω) (h.lawSupportedIn₂ o))))

theorem integrable_pair (k : Bdd z) : Integrable (fun ω => pair (y ω) z) μ := let ⟨_, _, k⟩ := k; h.integrable _ fun u v _ _ => Bdd.abs_pair_sub k u v
theorem integrable_meanOn (A) : Integrable (fun ω => (y ω).meanOn A) μ := by simpa using h.integrable_pair (μ := μ) (.ind A)
theorem integrable_mean : Integrable (fun ω => (y ω).mean) μ := by simpa using h.integrable_meanOn (μ := μ) ⊤
end

variable [IsProbabilityMeasure μ]

variable [CompleteSpace α]

end Random

variable [CompleteSpace α] [CompleteSpace β]

def samples (y : Ω → Flag α) (l : Fin j → Ω) : Flag α := (List.ofFn fun i => y (l i)).sum

omit [MeasurableSpace Ω] in
@[simp] theorem samples_zero (l : Fin 0 → Ω) : samples y l = 0 := by simp [samples]

omit [MeasurableSpace Ω] in
theorem samples_succ (l : Fin (j + 1) → Ω) : samples y l = y (l 0) + samples y fun i : Fin j => l i.succ := by simp [samples]

theorem Random.samples (h : Random y a b) (j : ℕ) : Random (samples (j := j) y) (j * a) (j * b) := by
  induction j with
  | zero => simpa [funext samples_zero] using Random.const (Ω := Fin 0 → Ω) (lawSupportedIn_const (α := α) (a := 0))
  | succ j ih =>
    convert (h.comp (measurable_pi_apply 0)).add (ih.comp (f := fun (l : Fin (j + 1) → Ω) i => l i.succ) (by fun_prop)) using 1
    exacts [funext samples_succ, by push_cast; ring, by push_cast; ring]

variable [IsProbabilityMeasure μ]

namespace Random
variable (h : Random y a b)
include h

end Random

end GaussianFoundations.Existence.Flags
