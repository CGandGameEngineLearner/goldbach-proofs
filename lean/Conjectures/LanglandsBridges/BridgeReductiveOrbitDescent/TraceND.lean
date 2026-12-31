import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Nil
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Stable
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Unip

namespace ODesc

theorem traceND {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) :
    ∀ X ∈ alg H, (∀ Y ∈ alg H, Matrix.trace (X * Y) = 0) → X = 0 := by
  let L : Submodule k (Mat k n) :=
    ⟨⟨⟨{X | X ∈ alg H ∧ ∀ Y ∈ alg H, Matrix.trace (X * Y) = 0}, by
        intro X Y hx hy
        refine ⟨(alg H).add_mem hx.1 hy.1, fun Z hz => ?_⟩
        rw [add_mul, Matrix.trace_add, hx.2 Z hz, hy.2 Z hz, add_zero]⟩,
      ⟨(alg H).zero_mem, by simp⟩⟩, by
        intro a X hx
        refine ⟨(alg H).smul_mem a hx.1, fun Z hz => ?_⟩
        rw [smul_mul_assoc, Matrix.trace_smul, hx.2 Z hz, smul_zero]⟩
  have hL : L = ⊥ := by
    refine unip H hc hr L (fun _ hx => hx.1) ?_ ?_ (fun X hx => nil H X hx.1 hx.2)
    · intro g X hx
      refine ⟨invar H g X hx.1, fun Z hz => ?_⟩
      have hh := hx.2 _ (invar H g⁻¹ Z hz)
      change Matrix.trace (X * ((↑(g.val⁻¹) : Mat k n) * Z * (↑((g.val⁻¹)⁻¹) : Mat k n))) = 0 at hh
      rw [inv_inv] at hh
      simp only [mul_assoc] at hh ⊢
      rw [Matrix.trace_mul_comm]
      simpa only [mul_assoc] using hh
    · intro X hx Y hy
      refine ⟨bracket H X hx.1 Y hy.1, fun Z hz => ?_⟩
      have hh := hx.2 _ (bracket H Y hy.1 Z hz)
      rw [mul_sub, Matrix.trace_sub] at hh
      rw [sub_mul, Matrix.trace_sub, mul_assoc, mul_assoc, Matrix.trace_mul_comm Y,
        mul_assoc]
      exact hh
  intro X hx ht
  have h : X ∈ L := ⟨hx, ht⟩
  rwa [hL, Submodule.mem_bot] at h

end ODesc
