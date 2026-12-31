import Mathlib

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

theorem popular {ι : Type*} (I : Finset ι) (f : ι → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (hf : ∀ i ∈ I, f i ≤ b) (ht : 2 * a * I.card ≤ ∑ i ∈ I, f i) :
    a * I.card ≤ ((I.filter (fun i => a ≤ f i)).card:ℝ)*b := by
  have h : ∑ i ∈ I, f i ≤ ∑ i ∈ I, (a + if a ≤ f i then b else 0) := by
    apply sum_le_sum
    intro i hi
    split
    · linarith [hf i hi]
    · linarith
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  linarith

private lemma manyPairs {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℝ)
    (hr : 0 ≤ r) (hs : 4*(r+1) ≤ (S.card:ℝ)) :
    (S.card:ℝ)^2/4 ≤ ∑ e : ZMod N,
        ((S.filter fun z => z+e ∈ S ∧ r + z.val ≤ ((z+e).val:ℝ)).card:ℝ) := by
  let p := fun z x : ZMod N => r + z.val ≤ (x.val:ℝ)
  let A := fun z x : ZMod N => if z.val ≤ x.val then (1:ℝ) else 0
  let B := fun z x : ZMod N => if p z x then (1:ℝ) else 0
  have tri : (S.card:ℝ)^2 ≤ 2 * ∑ z ∈ S, ∑ x ∈ S, A z x := by
    have h : ∑ _z ∈ S, ∑ _x ∈ S, (1:ℝ) ≤ ∑ z ∈ S, ∑ x ∈ S, (A z x + A x z) := by
      refine sum_le_sum fun z _ => sum_le_sum fun x _ => ?_
      unfold A
      split_ifs <;> norm_num
      omega
    simp only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib] at h
    rw [sum_comm (f:=fun z x => A x z)] at h
    linarith
  have line (z : ZMod N) : ∑ x ∈ S, A z x ≤ (r+1) + ∑ x ∈ S, B z x := by
    let Q := Icc z.val (z.val + ⌊r⌋₊)
    have h : ∑ x ∈ S, A z x ≤ ∑ x ∈ S, ((if x.val ∈ Q then 1 else 0) + B z x) := by
      apply sum_le_sum
      intro x _
      unfold A B
      have hq (a : z.val ≤ x.val) (b : ¬p z x) : x.val ∈ Q := by
        refine mem_Icc.mpr ⟨a,?_⟩
        have : x.val - z.val ≤ ⌊r⌋₊ := by
          apply Nat.le_floor
          rw [Nat.cast_sub a]
          unfold p at b
          linarith
        omega
      split_ifs <;> norm_num
      tauto
    rw [sum_add_distrib, sum_boole (fun x : ZMod N => x.val ∈ Q)] at h
    refine h.trans (add_le_add ?_ le_rfl)
    have he : (S.filter (fun x => x.val ∈ Q)).card ≤ Q.card :=
      card_le_card_of_injOn (fun x => x.val) (fun _ hx => (mem_filter.mp hx).2)
        (ZMod.val_injective N).injOn
    have hQ : (Q.card:ℝ) ≤ r+1 := by
      have eq : Q.card = ⌊r⌋₊+1 := by simp only [Q,Nat.card_Icc]; omega
      rw [eq, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le hr]
    exact le_trans (by exact_mod_cast he) hQ
  have h := sum_le_sum (s:=S) (fun z _ => line z)
  rw [sum_add_distrib, sum_const,nsmul_eq_mul] at h
  have he (z : ZMod N) : (∑ x ∈ S, B z x) =
      ∑ e : ZMod N, if z+e ∈ S ∧ p z (z+e) then (1:ℝ) else 0 := by
    symm
    have hrw : S = univ.filter (fun x => x ∈ S) := by simp
    conv_rhs => lhs; rw [hrw]
    rw [sum_filter]
    refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun e => ?_
    by_cases hx : z+e ∈ S <;> simp [hx, B]
  simp_rw [he] at h
  rw [sum_comm (s:=S) (t:=univ)] at h
  simp_rw [sum_boole] at h
  unfold p at h
  nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) S.card)]

theorem vapPairs (α : ℝ) (ha : 0 < α) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∀ S : Finset (ZMod N), α*N ≤ (S.card:ℝ) →
    ∃ E : Finset (ZMod N), δ*N ≤ (E.card:ℝ) ∧ ∀ e ∈ E, δ*N ≤
      ((S.filter fun z => z+e ∈ S ∧ 2*ρ*N + z.val ≤ ((z+e).val:ℝ)).card:ℝ) := by
  refine ⟨α/16, α^2/8, by positivity, by positivity, ⌈8/α⌉₊, ?_⟩
  intro N _ hN S hs
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have h8 := (div_le_iff₀ ha).mp ((Nat.le_ceil (8/α)).trans (Nat.cast_le.mpr hN : (⌈8/α⌉₊:ℝ) ≤ N))
  let r := 2*(α/16)*N
  let f := fun e : ZMod N => ((S.filter fun z => z+e ∈ S ∧ r + z.val ≤ ((z+e).val:ℝ)).card:ℝ)
  have h : 2 * (α^2/8*N) * (univ : Finset (ZMod N)).card ≤ ∑ e, f e := by
    refine le_trans ?_ (manyPairs S r (by unfold r; positivity) (by unfold r; linarith))
    rw [card_univ,ZMod.card]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ α*N by positivity) hs 2]
  have top (e : ZMod N) (_ : e ∈ univ) : f e ≤ N := by
    unfold f
    norm_cast
    exact (card_le_univ _).trans (ZMod.card N).le
  have hh := popular univ f (α^2/8*N) N (by positivity) top h
  rw [card_univ,ZMod.card] at hh
  exact ⟨_,le_of_mul_le_mul_right hh hn, fun _ he => (mem_filter.mp he).2⟩
end TileC
