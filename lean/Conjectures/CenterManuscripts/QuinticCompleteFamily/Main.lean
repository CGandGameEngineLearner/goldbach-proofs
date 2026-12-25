import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.DprmCore.BrFinal
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Back
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Fin

/-! Assembly. The DPRM input is a many-one complete r.e. set K given by a quadratic system with
designated first coordinate; the ring A is the image of A' and the solvability set W equals K. -/

open Polynomial

namespace QCF
noncomputable section

theorem io_comm (k : ℕ) (r : ℤ) : io k (algebraMap ℤ (BB k) r) = algebraMap ℤ (RatFunc ℚ) r := by
  rw [eq_intCast, eq_intCast, map_intCast]

def ioA (k : ℕ) : BB k →ₐ[ℤ] RatFunc ℚ := AlgHom.mk (io k) (io_comm k)

theorem ioA_apply (k : ℕ) (b : BB k) : ioA k b = io k b := rfl

theorem main : ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧
    (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧
    (let W := fun e => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ qq e x y
     REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) := by
  obtain ⟨n, Qs, hQ, hK⟩ := DprmCore.dprm_quad_complete'
  obtain ⟨hRE, hC⟩ := hK
  let A : Subalgebra ℤ (RatFunc ℚ) := (Ap Qs).map (ioA (n + 1))
  refine ⟨A, (Ap_fg Qs).map _, ?_, ?_⟩
  · intro q
    constructor
    · intro h
      obtain ⟨b, -, hb⟩ := Subalgebra.mem_map.mp h
      exact const_int (FA (n + 1)) (FA_prim (n + 1)) b q hb
    · rintro ⟨z, rfl⟩
      rw [map_intCast]
      exact intCast_mem A z
  · intro W
    have hW : W = fun e : ℕ => ∃ z : Fin (n + 1) → ℤ, z 0 = (e : ℤ) ∧
        ∀ q ∈ Qs, MvPolynomial.eval z q = 0 := by
      funext e
      apply propext
      constructor
      · rintro ⟨x, y, hx, hy, hq⟩
        obtain ⟨xb, hxb, rfl⟩ := Subalgebra.mem_map.mp hx
        obtain ⟨yb, hyb, rfl⟩ := Subalgebra.mem_map.mp hy
        exact back n Qs hQ e xb yb hxb hyb hq
      · rintro ⟨z, h0, hz⟩
        exact ⟨io (n + 1) (Xn (n + 1) z e), io (n + 1) (Yn (n + 1) z),
          Subalgebra.mem_map.mpr ⟨_, Xn_mem n Qs hQ z e hz h0, rfl⟩,
          Subalgebra.mem_map.mpr ⟨_, Yn_mem (n + 1) Qs z, rfl⟩, qq_pt (n + 1) z e⟩
    rw [hW]
    exact ⟨hRE, hC⟩

end
end QCF
