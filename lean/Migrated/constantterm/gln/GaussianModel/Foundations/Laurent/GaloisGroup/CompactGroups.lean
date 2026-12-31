-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Laurent.GaloisGroup.Defs

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Topology MeasureTheory Measure

namespace ConjLE
variable {G H : Type*} [Group G] [Group H] {A B C : Subgroup G}

theorem of_le (h : A ≤ B) : ConjLE A B := ⟨1, by simpa using! h⟩
@[refl, simp] theorem refl (A : Subgroup G) : ConjLE A A := of_le le_rfl
@[trans] theorem trans : ConjLE A B → ConjLE B C → ConjLE A C := fun ⟨g, h⟩ ⟨g', k⟩ => ⟨g * g', fun x m => by simpa [mul_assoc] using k _ (h x m)⟩
theorem le [n : B.Normal] : ConjLE A B → A ≤ B := fun ⟨g, h⟩ x m => by simpa [mul_assoc] using n.conj_mem _ (h x m) g
theorem le_of_normal [n : A.Normal] : ConjLE A B → A ≤ B := fun ⟨g, h⟩ x m => by simpa [mul_assoc] using h _ (n.conj_mem x m g)
theorem eq_top (h : ConjLE ⊤ B) : B = ⊤ := top_unique h.le_of_normal

theorem map (π : G →* H) : ConjLE A B → ConjLE (A.map π) (B.map π) := fun ⟨g, h⟩ => ⟨π g, fun _ ⟨x, m, e⟩ => ⟨_, h x m, by simp [e]⟩⟩

theorem iff_fixed : ConjLE A B ↔ ∃ t : G ⧸ B, ∀ x ∈ A, x • t = t := by
  simp [QuotientGroup.mk_surjective.exists, eq_comm (a := ((_ * _ : G) : G ⧸ B)), QuotientGroup.eq, ConjLE, mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem mem_iff (c : IsClosed (A : Set G)) {g : G} (h : ∀ x ∈ A, g⁻¹ * x * g ∈ A) {x} : g⁻¹ * x * g ∈ A ↔ x ∈ A := by
  refine ⟨fun m => ?_, h x⟩
  have : closure (range (g ^ · : ℕ → G)) ⊆ (fun k => k⁻¹ * (g⁻¹ * x * g) * k) ⁻¹' A :=
    closure_minimal (range_subset_iff.2 fun n => n.rec (by simpa) fun _ k => by simpa [pow_succ, mul_assoc] using h _ k) (c.preimage (by fun_prop))
  simpa [mul_assoc] using this ((closure_range_zpow_eq_pow g).le (subset_closure (mem_range_self (-1))))

theorem eq_of_le (h : ConjLE A B) (c : IsClosed (A : Set G)) (l : B ≤ A) : B = A := by
  obtain ⟨g, h⟩ := h
  refine l.antisymm fun x m => ?_
  simpa [mul_assoc] using h (g * x * g⁻¹) ((mem_iff c fun x m => l (h x m)).1 (by simpa [mul_assoc] using m))

theorem antisymm (h : ConjLE A B) (k : ConjLE B A) (c : IsClosed (B : Set G)) : ∃ g, A.map (conjHom g : G →ₜ* G) = B :=
  h.imp fun g h => (k.trans ⟨g, fun x m => by exact ⟨x, m, rfl⟩⟩).eq_of_le c (Subgroup.map_le_iff_le_comap.2 h)

end ConjLE

variable {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]

instance isClosed_diagSub : IsClosed (diagSub G : Set (G × G)) := isClosed_eq continuous_fst continuous_snd

variable {μ : Measure G} [IsProbabilityMeasure μ]

theorem eq_haarLaw_of_left (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ = haarLaw G := by
  simpa using! haarMeasure_unique μ ⊤

instance : (haarLaw G).IsMulRightInvariant := ⟨fun _ => eq_haarLaw_of_left _⟩

instance : (haarLaw G).IsInvInvariant := ⟨have : IsProbabilityMeasure (haarLaw G).inv := ⟨by simp⟩; eq_haarLaw_of_left _⟩

@[simp] theorem prod_haarLaw : (haarLaw G).prod (haarLaw H) = haarLaw (G × H) := eq_haarLaw_of_left _

end GaussianFoundations.Laurent
