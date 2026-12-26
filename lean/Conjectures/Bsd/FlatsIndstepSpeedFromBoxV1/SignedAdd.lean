import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Deal

/- Offset arithmetic for the signed ticket exponents, with a bounded binary adder. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire


lemma signedLog (a : ℕ) : Nat.clog 2 (2 * a + 1) ≤ Nat.clog 2 a + 2 := by
  have h := logProd 2 a
  rw [show Nat.clog 2 2 = 1 by decide] at h
  have := logSucc (2 * a)
  omega

lemma signedAdd {σ : Type} {D : Deck σ} {k l a b d : ℕ} (n : ℕ)
    {x : σ → Signed a} {y : σ → Signed b} {z : σ → Signed d}
    (ha : Nat.clog 2 (2 * a + 1) ≤ n) (hb : Nat.clog 2 (2 * b + 1) ≤ n)
    (hd : Nat.clog 2 (2 * d + 1) ≤ n)
    (hx : Cost D x k) (hy : Cost D y l) (e : ∀ s, (z s).val = (x s).val + (y s).val) :
    Cost D z (k + l + 16 * n + 16 * (n + 1)) := by
  let X (s : σ) := (Signed.equiv a (x s)).val
  let Y (s : σ) := (Signed.equiv b (y s)).val
  let Z (s : σ) := (Signed.equiv d (z s)).val
  have bound (v : ℕ) (h : Nat.clog 2 (2 * v + 1) ≤ n) : 2 * v + 1 ≤ 2 ^ n :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) h)
  have A := bound a ha
  have B := bound b hb
  have E := bound d hd
  have fx : ∀ s, X s < 2 ^ n := fun s => (Signed.equiv a (x s)).isLt.trans_le A
  have fy : ∀ s, Y s < 2 ^ n := fun s => (Signed.equiv b (y s)).isLt.trans_le B
  have fz : ∀ s, Z s < 2 ^ n := fun s => (Signed.equiv d (z s)).isLt.trans_le E
  have cx : Cost D (fun s => Signed.equiv a (x s)) k := hx
  have cy : Cost D (fun s => Signed.equiv b (y s)) l := hy
  have sum := RadixWire.Cost.addN n fx fy (cx.map (RadixWire.Gates.fin_val _))
    (cy.map (RadixWire.Gates.fin_val _))
  let shift := 2 ^ n + d - a - b
  have more := RadixWire.Cost.addN (n + 1) (x := fun s => X s + Y s) (y := fun _ => shift)
    (fun s => by rw [pow_succ]; have := fx s; have := fy s; omega)
    (fun _ => by rw [pow_succ]; unfold shift; omega) sum (Cost.const _ _)
  have low := more.map (RadixWire.Gates.modTwo n)
  have q : Cost D Z (k + l + 16 * n + 16 * (n + 1)) := by
    refine (low.congr ?_).le (by omega)
    intro s
    have eq : X s + Y s + shift = Z s + 2 ^ n := by
      have := e s
      have := (x s).bound
      have := (y s).bound
      have := (z s).bound
      simp only [X,Y,Z,Signed.equiv,Equiv.coe_fn_mk,shift]
      omega
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (fz s)]
  have h : Cost D (fun s => Signed.equiv d (z s)) (k + l + 16 * n + 16 * (n + 1)) :=
    RadixWire.Cost.fin (fun s => (Signed.equiv d (z s)).isLt) q
  exact h

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
