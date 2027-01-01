import Conjectures.TriangleLogSaving.Gr05.Bank

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 LineCRT with its original credits.
-- CRT coordinates adapted from our Gr05 ResiduePool, period splitting from Gr05 AbelAux.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineD
open Crown

namespace LineAux

private theorem period (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (B : ∀ p : ℕ, Finset (ZMod p)) :
    ((range (qr s)).filter fun z => ∀ p ∈ s, (z : ZMod p) ∈ B p).card =
      ∏ p ∈ s, (B p).card := by
  let a : s → ℕ := fun p => p.val
  have ha : Pairwise (fun i j => Nat.Coprime (a i) (a j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hs _ i.property) (hs _ j.property)).mpr
      (fun h => hij (Subtype.ext h))
  have he : (∏ i, a i) = qr s := prod_attach s id
  have : NeZero (∏ i, a i) := ⟨by
    rw [he]; exact (prod_pos (fun p hp => (hs p hp).pos)).ne'⟩
  let f := fun z : ℕ => ZMod.prodEquivPi a ha (z : ZMod (∏ i, a i))
  have h (z : ℕ) (p : s) : f z p = (z : ZMod (a p)) := by
    unfold f
    rw [ZMod.prodEquivPi_apply,map_natCast]
  refine Eq.trans ?_ ((Fintype.card_piFinset (fun i => B (a i))).trans (prod_attach s fun p => (B p).card))
  refine card_bij (fun z _ => f z) ?_ ?_ ?_
  · intro z hz
    exact Fintype.mem_piFinset.mpr fun p => by rw [h]; exact (mem_filter.mp hz).2 _ p.property
  · intro x hx y hy eq
    have e := (ZMod.prodEquivPi a ha).injective eq
    rw [ZMod.natCast_eq_natCast_iff',he,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] at e
    exact e
  · intro v hv
    obtain ⟨x,rfl⟩ := (ZMod.prodEquivPi a ha).surjective v
    have e : f x.val = ZMod.prodEquivPi a ha x := by unfold f; rw [ZMod.natCast_zmod_val]
    refine ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (by rw [← he]; exact x.val_lt),?_⟩,e⟩
    intro p hp
    rw [← e] at hv
    simpa only [h] using (Fintype.mem_piFinset.mp hv ⟨p,hp⟩)

theorem crt (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (B : ∀ p : ℕ, Finset (ZMod p)) (n : ℕ) :
    |(∑ _z ∈ (range n).filter (fun z => ∀ p ∈ s, (z : ZMod p) ∈ B p), (1:ℝ)) -
      n * (∏ p ∈ s, (B p).card/(p:ℝ))| ≤ qr s := by
  let H := fun z : ℕ => ∀ p ∈ s, (z : ZMod p) ∈ B p
  let d := qr s
  have hd : 0 < d := prod_pos (fun p hp => (hs p hp).pos)
  have he : (∏ p ∈ s, (B p).card/(p:ℝ)) = ((range d).filter H).card/(d:ℝ) := by
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← period s hs B]
    rfl
  have hp (z : ℕ) : H (d+z) ↔ H z := by
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hm
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff d p).mpr (dvd_prod_of_mem id hm), zero_add]
  rw [he]
  change |(∑ _z ∈ (range n).filter H, (1:ℝ)) - _| ≤ (d:ℝ)
  rw [sum_filter]
  change |(∑ z ∈ range n, if H z then (1:ℝ) else 0) - _| ≤ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < d
    · have e : (∑ z ∈ range n, (if H z then (1:ℝ) else 0)) ≤ n :=
        (sum_le_sum (g:= fun _ => (1:ℝ)) fun _ _ => by split <;> simp).trans (by simp)
      have ep : 0 ≤ ∑ z ∈ range n, (if H z then (1:ℝ) else 0) :=
        sum_nonneg fun _ _ => by split <;> simp
      have hnd : (n:ℝ) < d := by exact_mod_cast h
      have hc : (((range d).filter H).card:ℝ) ≤ d := by exact_mod_cast (card_filter_le (range d) H).trans_eq (card_range d)
      have hdiv := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n)
        ((div_le_one (by positivity)).mpr hc)
      exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ n * (((range d).filter H).card/(d:ℝ)) by positivity]⟩
    have eq : n = d+(n-d) := by omega
    rw [eq, sum_range_add, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hp]
    rw [Nat.cast_add, add_mul, mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),add_sub_add_left_eq_sub]
    exact ih (n-d) (by omega)

end LineAux
end EngineD
