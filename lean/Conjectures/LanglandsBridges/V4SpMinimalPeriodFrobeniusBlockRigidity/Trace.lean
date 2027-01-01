import Mathlib
namespace MF
variable {k H Y : Type} [Field k] [Group H]
theorem trconj {i : ℕ} (r : H →* Matrix (Fin i) (Fin i) k) (g x : H) :
    (r (g*x*g⁻¹)).trace = (r x).trace := by
  rw [map_mul,map_mul,Matrix.trace_mul_cycle,← map_mul r g⁻¹ g,inv_mul_cancel,map_one,one_mul]

theorem allTraces [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    [TopologicalSpace H] [IsTopologicalGroup H] {n : ℕ} (δ : H →* Matrix (Fin n) (Fin n) k)
    (F : Y → H) (S : Set Y) {l b : ℕ} {d : Fin l → ℕ}
    (σ : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) k)
    (σ₀ : H →* Matrix (Fin b) (Fin b) k) (hδ : Continuous δ)
    (hs : ∀ i, Continuous (σ i)) (hs₀ : Continuous σ₀)
    (hd : Dense {x : H | ∃ y ∈ S, ∃ g : H, x = g * F y * g⁻¹})
    (he : ∀ y ∈ S, (δ (F y)).trace + 2 = (σ₀ (F y)).trace +
          ∑ i, ((σ i (F y)).trace + (σ i ((F y)⁻¹)).trace)) :
    ∀ g, (δ g).trace + 2 = (σ₀ g).trace + ∑ i, ((σ i g).trace + (σ i g⁻¹).trace) := by
  have hh : (fun g => (δ g).trace + 2) =
      (fun g => (σ₀ g).trace + ∑ i, ((σ i g).trace + (σ i g⁻¹).trace)) := by
    refine Continuous.ext_on hd (hδ.matrix_trace.add continuous_const)
      (hs₀.matrix_trace.add (continuous_finsetSum _ (fun i _ =>
        (hs i).matrix_trace.add (((hs i).comp continuous_inv).matrix_trace)))) ?_
    rintro _ ⟨y,hy,g,rfl⟩
    simp only [mul_inv_rev,inv_inv,← mul_assoc,trconj]
    exact he y hy
  exact fun g => congrFun hh g
end MF
