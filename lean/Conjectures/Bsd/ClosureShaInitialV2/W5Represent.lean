import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W4RowAndKit

/-!
p619 W5 Part 2 (`W1+W2`-only ready, zero `W3` dep, zero custom grammar):
Verbatim port of `OAI.NumberTheory.ShaFiniteness.Init.Represent`
(`act`, `send`, `send_zero`, `send_add`, `send_mul`, `send_ok`, `send_local`,
`act_ht`, `send_ht`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W5.Represent

open Classical Real
open Conjectures.Bsd.ShaInitialV2.W1 (Arch FinEmb)
open Conjectures.Bsd.ShaInitialV2.W4 (Integral rowHt rowHt_le)

variable {S I G K : Type} [Field K]

def act (m : G → Equiv.Perm I) (a : MonoidAlgebra K G) : Matrix I I K :=
  Matrix.of fun i j => a.coeff.sum (fun g x => if i = m g j then x else 0)

variable (m : G → Equiv.Perm I)

@[simp] theorem act_zero : act m (0 : MonoidAlgebra K G) = 0 := by
  ext; simp [act]

@[simp] theorem act_add (a b : MonoidAlgebra K G) : act m (a + b) = act m a + act m b := by
  ext; simp [act]
  apply Finsupp.sum_add_index'
  · simp
  · intros; split <;> simp

@[simp] theorem act_single (g : G) (x : K) (i j : I) :
    act m (MonoidAlgebra.single g x) i j = if i = m g j then x else 0 := by
  simp [act]

theorem act_sum {ι : Type} {s : Finset ι} (f : ι → MonoidAlgebra K G) :
    act m (∑ i ∈ s, f i) = ∑ i ∈ s, act m (f i) :=
  map_sum (⟨⟨act m, act_zero m⟩, act_add m⟩ : _ →+ Matrix I I K) ..

theorem act_mul [Fintype I] [Group G] (a b : MonoidAlgebra K G)
    (hm : ∀ g ∈ a.coeff.support, ∀ h ∈ b.coeff.support, m (g * h) = m g * m h) :
    act m (a * b) = act m a * act m b := by
  rw [← a.sum_coeff_single, ← b.sum_coeff_single]
  simp only [Finsupp.sum, Finset.sum_mul, act_sum]
  simp only [Finset.mul_sum, act_sum]
  refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun h hh => ?_
  ext i j
  rw [MonoidAlgebra.single_mul_single, act_single, hm g hg h hh]
  simp only [Matrix.mul_apply, act_single, mul_ite, ite_mul, zero_mul, mul_zero,
    Equiv.Perm.mul_apply]
  by_cases h1 : i = m g (m h j)
  · simp [h1]
  · simp only [h1, ite_false]
    rw [eq_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h2 : k = m h j
    · simp [h2, h1]
    · simp [h2]

def send (A : Matrix S S (MonoidAlgebra K G)) : Matrix (I × S) (I × S) K :=
  Matrix.of fun i j => act m (A i.2 j.2) i.1 j.1

@[simp] theorem send_apply (A : Matrix S S (MonoidAlgebra K G)) (i j : I × S) :
    send m A i j = act m (A i.2 j.2) i.1 j.1 := rfl

theorem send_zero : send m (0 : Matrix S S (MonoidAlgebra K G)) = 0 := by ext; simp

theorem send_add (A B : Matrix S S (MonoidAlgebra K G)) :
    send m (A + B) = send m A + send m B := by ext; simp

theorem send_mul [Group G] [Fintype I] [Fintype S] (A B : Matrix S S (MonoidAlgebra K G))
    (hm : ∀ i j k, ∀ g ∈ (A i k).coeff.support, ∀ h ∈ (B k j).coeff.support,
      m (g * h) = m g * m h) :
    send m (A * B) = send m A * send m B := by
  ext i j
  rw [send_apply, Matrix.mul_apply, act_sum, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [act_mul _ _ _ (hm _ _ _), Matrix.mul_apply]
  rfl

theorem send_ok (A : Matrix S S (MonoidAlgebra K G))
    (h : ∀ i j g, IsIntegral ℤ ((A i j).coeff g)) :
    Integral (send m A) := by
  intro i j
  rw [send_apply, act, Matrix.of_apply, Finsupp.sum]
  exact IsIntegral.sum _ (fun _ _ => by split; exact h ..; exact isIntegral_zero)

private theorem norm_sum_le_one_of_ultra {p : Nat.Primes} {ι : Type*}
    (s : Finset ι) (f : ι → Conjectures.Bsd.ShaInitialV2.W1.Cp p)
    (hf : ∀ g ∈ s, ‖f g‖ ≤ 1) : ‖∑ g ∈ s, f g‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max (f a) (∑ g ∈ s, f g)).trans ?_
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun g hg => hf g (Finset.mem_insert_of_mem hg))

theorem send_local (A : Matrix S S (MonoidAlgebra K G)) {p : Nat.Primes} (v : FinEmb K p)
    (h : ∀ i j g, ‖v ((A i j).coeff g)‖ ≤ 1) (i j : I × S) :
    ‖v (send m A i j)‖ ≤ 1 := by
  rw [send_apply, act, Matrix.of_apply, Finsupp.sum, map_sum]
  refine norm_sum_le_one_of_ultra _ _ fun g _ => ?_
  split
  · exact h ..
  · simp

theorem act_ht [Fintype I] (a : MonoidAlgebra K G) (v : Arch K) (i : I) :
    ∑ j, ‖v (act m a i j)‖ ≤ ∑ g ∈ a.coeff.support, ‖v (a.coeff g)‖ := by
  simp only [act, Matrix.of_apply, Finsupp.sum, map_sum]
  refine (Finset.sum_le_sum fun j _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  simp [← Equiv.symm_apply_eq, apply_ite]

theorem send_ht [NumberField K] [Finite I] [Finite S] [Nonempty S]
    (A : Matrix S S (MonoidAlgebra K G))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ exp c)
    (s : Set G) (hs : s.Finite)
    (hsupp : ∀ i j g, (A i j).coeff g ≠ 0 → g ∈ s) :
    rowHt (send m A) ≤ log (Nat.card S) + (log ((s.ncard : ℝ) + 1) + c) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  refine rowHt_le.mpr ⟨add_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos))
    (add_nonneg (log_nonneg (by simp)) hc), fun v i => ?_⟩
  rw [Fintype.sum_prod_type_right, exp_add, exp_add, exp_log (by positivity),
    exp_log (by positivity)]
  have mid (j : S) : ∑ k, ‖v (send m A i (k, j))‖ ≤ ((s.ncard : ℝ) + 1) * exp c := by
    have sz : (A i.2 j).coeff.support.card ≤ s.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun _ h => hsupp _ _ _ (Finsupp.mem_support_iff.mp h)) hs
    have hact := act_ht m (A i.2 j) v i.1
    have hsum : ∑ g ∈ (A i.2 j).coeff.support, ‖v ((A i.2 j).coeff g)‖ ≤
        ((s.ncard : ℝ) + 1) * exp c := by
      refine (Finset.sum_le_sum fun g _ => h i.2 j g v).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr sz).trans (le_add_of_nonneg_right zero_le_one)) (exp_pos _).le
    exact hact.trans hsum
  calc ∑ j : S, ∑ k : I, ‖v (send m A i (k, j))‖
      ≤ ∑ _j : S, ((s.ncard : ℝ) + 1) * exp c := Finset.sum_le_sum fun j _ => mid j
    _ = (Fintype.card S : ℝ) * (((s.ncard : ℝ) + 1) * exp c) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Conjectures.Bsd.ShaInitialV2.W5.Represent
