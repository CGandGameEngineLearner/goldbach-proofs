import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13b
import Conjectures.Bsd.ClosureExportRadcomC05Ext2

/-! Task L-bsd-closure-p14-parity-dispersion-from-subadditivity.
The parity bit is bilinear over ZMod 2, so the parity test at z is the sum of the parity tests
at z + w, (z.1, 0) + w, (0, z.2) + w and w. Subadditivity of dispSign and the four-term
square bound give a pointwise bound; the sum over w (each shift is a bijection of Signs I)
gives 16 times PermObj.dispersion. Uses the definitions PermCharge.parity,
StackHelpers.dispSign and PermObj.dispersion of the imported modules. -/

namespace ClosureP14ParityDispersionFromSubadditivityAux

theorem bit_identity : ∀ x y x' y' : ZMod 2,
    x * y = (x + x') * (y + y') + (x + x') * (0 + y') + (0 + x') * (y + y') + x' * y' := by
  decide

theorem parity_split {I : Type} [Fintype I] (π : Equiv.Perm I)
    (z w : Conjectures.Bsd.SeedC05.PermCharge.Signs I) :
    Conjectures.Bsd.SeedC05.PermCharge.parity π z =
      Conjectures.Bsd.SeedC05.PermCharge.parity π (z + w) +
      Conjectures.Bsd.SeedC05.PermCharge.parity π ((z.1, 0) + w) +
      Conjectures.Bsd.SeedC05.PermCharge.parity π ((0, z.2) + w) +
      Conjectures.Bsd.SeedC05.PermCharge.parity π w := by
  unfold Conjectures.Bsd.SeedC05.PermCharge.parity
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact bit_identity _ _ _ _

theorem sub4 {A : Type} [Add A] (f : A → ℝ) (h : ∀ a b, f (a + b) ≤ f a + f b) (a b c d : A) :
    f (a + b + c + d) ≤ f a + f b + f c + f d := by
  have h1 := h (a + b + c) d
  have h2 := h (a + b) c
  have h3 := h a b
  linarith

theorem sq_le_of_split {G : Type} [Fintype G] (D : G → ℝ) (z : G) (e1 e2 e3 : G ≃ G)
    (hD : 0 ≤ D z)
    (h : ∀ w, D z ≤ D (e1 w) + D (e2 w) + D (e3 w) + D w) :
    D z ^ 2 ≤ 16 * Finset.univ.expect (fun w => D w ^ 2) := by
  have hne : Nonempty G := ⟨z⟩
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card]
  have hpt : ∀ w, D z ^ 2 ≤ 4 * (D (e1 w) ^ 2 + D (e2 w) ^ 2 + D (e3 w) ^ 2 + D w ^ 2) := by
    intro w
    have h1 : D z ^ 2 ≤ (D (e1 w) + D (e2 w) + D (e3 w) + D w) ^ 2 :=
      pow_le_pow_left₀ hD (h w) 2
    nlinarith [sq_nonneg (D (e1 w) - D (e2 w)), sq_nonneg (D (e1 w) - D (e3 w)),
      sq_nonneg (D (e1 w) - D w), sq_nonneg (D (e2 w) - D (e3 w)),
      sq_nonneg (D (e2 w) - D w), sq_nonneg (D (e3 w) - D w)]
  have hsum : ∑ _w : G, D z ^ 2 ≤
      ∑ w : G, 4 * (D (e1 w) ^ 2 + D (e2 w) ^ 2 + D (e3 w) ^ 2 + D w ^ 2) :=
    Finset.sum_le_sum (fun w _ => hpt w)
  have hc1 : ∑ w : G, D (e1 w) ^ 2 = ∑ w : G, D w ^ 2 := Equiv.sum_comp e1 (fun w => D w ^ 2)
  have hc2 : ∑ w : G, D (e2 w) ^ 2 = ∑ w : G, D w ^ 2 := Equiv.sum_comp e2 (fun w => D w ^ 2)
  have hc3 : ∑ w : G, D (e3 w) ^ 2 = ∑ w : G, D w ^ 2 := Equiv.sum_comp e3 (fun w => D w ^ 2)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hc1, hc2, hc3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [mul_div_assoc', le_div_iff₀ hcard]
  linarith

end ClosureP14ParityDispersionFromSubadditivityAux

theorem Conjectures.Bsd.ClosureP14ParityDispersionFromSubadditivity : (∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Length] [C.Complete] (ι I : Type) [Finite ι] [Fintype I] [DecidableEq I] (P : Conjectures.Bsd.SeedC10C13b.PermObj C ι I) (z : Conjectures.Bsd.SeedC05.PermCharge.Signs I), (∀ a b : ι → ZMod 2, Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign P.X P.F (a + b) ≤ Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign P.X P.F a + Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign P.X P.F b) → (Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign P.X P.F (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) z)) ^ 2 ≤ 16 * P.dispersion) := by
  intro C _ _ ι I _ _ _ P z h
  have hzero : ∀ a : ι → ZMod 2, a + a = 0 := by
    intro a
    funext s
    exact CharTwo.add_self_eq_zero (a s)
  have hnn : ∀ a : ι → ZMod 2,
      0 ≤ Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign P.X P.F a := by
    intro a
    have h0 := h 0 0
    rw [add_zero] at h0
    have h1 := h a a
    rw [hzero a] at h1
    linarith
  unfold Conjectures.Bsd.SeedC10C13b.PermObj.dispersion
  refine ClosureP14ParityDispersionFromSubadditivityAux.sq_le_of_split
    (fun w : Conjectures.Bsd.SeedC05.PermCharge.Signs I =>
      Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign P.X P.F
        (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) w))
    z (Equiv.addLeft z) (Equiv.addLeft (z.1, 0)) (Equiv.addLeft (0, z.2)) (hnn _) ?_
  intro w
  have e : (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) z) =
      (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) (z + w)) +
      (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) ((z.1, 0) + w)) +
      (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) ((0, z.2) + w)) +
      (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) w) := by
    funext s
    exact ClosureP14ParityDispersionFromSubadditivityAux.parity_split (P.π s) z w
  have h4 := ClosureP14ParityDispersionFromSubadditivityAux.sub4
    (Conjectures.Bsd.SeedC10C13b.StackHelpers.dispSign P.X P.F) h
    (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) (z + w))
    (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) ((z.1, 0) + w))
    (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) ((0, z.2) + w))
    (fun s => Conjectures.Bsd.SeedC05.PermCharge.parity (P.π s) w)
  rw [← e] at h4
  exact h4
