import Conjectures.TriangleLogSaving.Gv01.Pack

namespace GV01
open Finset

theorem pack_coeff_succ (n : ℕ) (f g : ℕ → ℕ) :
    packOf (n+1) (coeff f g) =
      f 0 * packOf (n+1) g + 16 * packOf n (coeff (fun i => f (i+1)) g) := by
  have h : coeff f g 0 = f 0 * g 0 := by simp [coeff]
  rw [pack_succ,h]
  simp only [coeff_succ]
  rw [pack_add,pack_mul_left,pack_succ n g]
  ring

theorem pack_product (n : ℕ) (f g : ℕ → ℕ) :
    packOf n f * packOf n g ≡ packOf n (coeff f g) [MOD 16^n] := by
  induction n generalizing f with
  | zero => simp [packOf,Nat.ModEq]
  | succ n ih =>
    let f' := fun i => f (i+1)
    have h : packOf n f' * packOf (n+1) g ≡ packOf n (coeff f' g) [MOD 16^n] :=
      ((pack_mod (Nat.le_succ n) g).mul_left _).trans (ih f')
    rw [pack_succ n f, pack_coeff_succ, add_mul, mul_assoc 16, pow_succ']
    exact (h.mul_left' _).add_left _

theorem pack_congr {m n r : ℕ} (hm : m ≤ n) (hr : m ≤ r)
    {f g a b : ℕ → ℕ} :
    packOf n f * packOf r a + packOf n g * packOf r b ≡
      packOf m (fun i => coeff f a i + coeff g b i) [MOD 16^m] := by
  rw [pack_add]
  exact (((pack_mod hm f).mul (pack_mod hr a)).trans (pack_product m f a)).add
    (((pack_mod hm g).mul (pack_mod hr b)).trans (pack_product m g b))

end GV01
