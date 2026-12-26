import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Rows

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Growth.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Filtrations for estimates on the formal inverse operators. -/
noncomputable section
namespace OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset
variable {p : ℕ} [hp : Fact p.Prime] {D : Scale p} {M : Type}
  [AddCommGroup M] [Module ℂ_[p] M]

structure Gauge (D : Scale p) (M : Type) [AddCommGroup M] [Module ℂ_[p] M] where
  ok : ℕ → M → Prop
  zero : ∀ n, ok n 0
  mono : ∀ {k l : ℕ} {x}, k ≤ l → ok k x → ok l x
  plus : ∀ {k : ℕ} {x y}, ok k x → ok k y → ok k (x+y)
  scale : ∀ {k r : ℕ} {x} {c : ℂ_[p]}, ‖c‖ ≤ base D ^ r → ok k x → ok (k+r) (c • x)

namespace Gauge
variable (g : Gauge D M) {k l r : ℕ} {x y : M}

theorem small {c : ℂ_[p]} (b : ‖c‖ ≤ 1) (a : g.ok k x) : g.ok k (c • x) :=
  g.scale (r:=0) (by rwa [pow_zero]) a

theorem neg (a : g.ok k x) : g.ok k (-x) := by
  rw [← neg_one_smul ℂ_[p]]
  exact g.small (by simp) a

theorem sub (a : g.ok k x) (b : g.ok k y) : g.ok k (x-y) := by
  rw [sub_eq_add_neg]
  exact g.plus a (g.neg b)

theorem ints (n : ℤ) (a : g.ok k x) : g.ok k (n • x) := by
  rw [← Int.cast_smul_eq_zsmul ℂ_[p]]
  exact g.small (IsUltrametricDist.norm_intCast_le_one _ _) a

theorem nats (n : ℕ) (a : g.ok k x) : g.ok k (n • x) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ_[p]]
  exact g.small (IsUltrametricDist.norm_natCast_le_one _ _) a

theorem invPi (a : g.ok k x) : g.ok (k+192) (D.pi⁻¹ • x) := by
  apply g.scale _ a
  rw [show 192 = 8*24 by decide,pow_mul,base_power]
  exact D.c_norm.le

theorem half (b : 2 < p) (a : g.ok k x) : g.ok k ((2:ℂ_[p])⁻¹ • x) := by
  refine g.small ?_ a
  have u : ‖(2:ℂ_[p])‖ = 1 := by simpa using cp_unit p (n:=2) (by decide) b
  rw [norm_inv,u,inv_one]

theorem sum {ι : Type} (s : Finset ι) {w : ι → M}
    (a : ∀ i ∈ s, g.ok k (w i)) : g.ok k (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact g.zero _
  | @insert i s h ih =>
    rw [sum_insert h]
    exact g.plus (a i (mem_insert_self _ _)) (ih (fun j e => a j (mem_insert_of_mem e)))

def RowsAt (c n : ℕ) (x : ℕ → M) := ∀ k, g.ok (n+c*k) (x k)

theorem rows_zero : g.RowsAt k l 0 := fun _ => g.zero _

theorem rows_plus {x y : ℕ → M} (a : g.RowsAt k l x) (b : g.RowsAt k l y) :
    g.RowsAt k l (x+y) := fun i => g.plus (a i) (b i)

theorem rows_sub {x y : ℕ → M} (a : g.RowsAt k l x) (b : g.RowsAt k l y) :
    g.RowsAt k l (x-y) := fun i => g.sub (a i) (b i)

theorem rows_invPi {x : ℕ → M} (a : g.RowsAt k l x) :
    g.RowsAt k (l+192) (D.pi⁻¹ • x) := fun i =>
  g.mono (by omega) (g.invPi (a i))

theorem rows_mono {k' l' : ℕ} {x : ℕ → M} (a : g.RowsAt k l x) (b : k ≤ k') (c : l ≤ l') :
    g.RowsAt k' l' x := fun i => g.mono (Nat.add_le_add c (Nat.mul_le_mul_right i b)) (a i)

theorem rows_Q {x : ℕ → M} (a : g.RowsAt k l x) :
    g.RowsAt k l (Q ℂ_[p] M x) :=
  fun i => g.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le i 1)) _)
    (g.nats _ (a _))

def HasCost (F : End ℂ_[p] M) (d : ℕ) := ∀ {l x}, g.ok l x → g.ok (l+d) (F x)

theorem power {F : End ℂ_[p] M} (b : g.HasCost F r) (n : ℕ) : g.HasCost (F^n) (r*n) := by
  intro l x a
  induction n with
  | zero => simpa using a
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.mul_succ,← Nat.add_assoc]
    exact b ih

theorem rows_map {F : End ℂ_[p] M} (b : g.HasCost F r) {x : ℕ → M}
    (a : g.RowsAt k l x) : g.RowsAt k (l+r) (lift ℂ_[p] M F x) :=
  fun i => g.mono (by omega) (b (a i))

end Gauge

def plug {K : Type} [Field K] {M : Type} [AddCommGroup M] [Module K M] (S : End K M) :
    ℤ[X] →+* End K M := eval₂RingHom' (Int.castRingHom _) S (fun a => Int.cast_commute a _)

variable (S : End ℂ_[p] M)
theorem plug_at (P : ℤ[X]) (x : M) :
    plug S P x = ∑ j ∈ range (P.natDegree+1), P.coeff j • (S^j) x := by
  rw [plug,eval₂RingHom'_apply,eval₂_eq_sum_range]
  simp only [LinearMap.sum_apply,mul_apply_eq_comp,Int.coe_castRingHom,
    intCast_apply_eq_smul]

variable (g : Gauge D M)
theorem plug_cost {r : ℕ} (b : g.HasCost S r) (P : ℤ[X]) :
    g.HasCost (plug S P) (r*P.natDegree) := by
  intro l x a
  rw [plug_at]
  apply g.sum
  intro j hj
  exact g.mono (Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.le_of_lt_succ
    (mem_range.mp hj))) _) (g.ints _ (g.power b j a))

abbrev Bi := Polynomial ℤ[X]

def height (P : Bi) : ℕ := ∑ i ∈ range (P.natDegree+1), (P.coeff i).natDegree

theorem coeff_height (P : Bi) {i : ℕ} (b : i ≤ P.natDegree) :
    (P.coeff i).natDegree ≤ height P :=
  single_le_sum (f:=fun i => (P.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le b))

def toll (c r : ℕ) (P : Bi) := r * height P + c * P.natDegree

theorem op_cost {c r n : ℕ} (b : g.HasCost S r) (P : Bi) {x : ℕ → M}
    (a : g.RowsAt c n x) : g.RowsAt c (n+toll c r P) (op (plug S) P x) := by
  intro k
  rw [op_at]
  apply g.sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine g.mono ?_ (plug_cost S g b (P.coeff j) (a (k+j)))
  have e := Nat.mul_le_mul_left r (coeff_height P hj')
  have d := Nat.mul_le_mul_left c hj'
  rw [Nat.mul_add,toll]
  omega
end OGP.Dw.Rows
