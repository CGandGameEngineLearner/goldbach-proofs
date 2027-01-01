import Conjectures.TriangleLogSaving.Gq03.BWeighted

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 ThinRowsCRT with its original credits.
-- Period and CRT reindexing adapted from our GV03 Avg and earlier GU06 draft,
-- following kamyururi's Gu01. The small subset bounds are from our GR05 Sieve.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineA
open Crown

private theorem periodBound (q : ℕ) [NeZero q] (f : ZMod q → Prop) [DecidablePred f] (Q : ℕ) :
    |(((range Q).filter fun i : ℕ => f (i : ZMod q)).card : ℝ) -
      Q * ((univ.filter f).card / (q : ℝ))| ≤ q := by
  have hq : 0 < q := NeZero.pos q
  have qr : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : ((univ.filter f).card : ℝ) ≤ q := by
    exact_mod_cast (show (univ.filter f).card ≤ q by
      simpa only [card_univ, ZMod.card] using card_filter_le univ f)
  have full : ((range q).filter fun i : ℕ => f (i : ZMod q)).card = (univ.filter f).card := by
    apply card_bij (fun (i : ℕ) _ => (i : ZMod q))
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro i hi j hj h
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] using congrArg ZMod.val h
    · intro z hz
      refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z), ?_⟩, ZMod.natCast_zmod_val z⟩
      rw [ZMod.natCast_zmod_val]
      exact (mem_filter.mp hz).2
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases h : Q < q
    · have hm := card_filter_le (range Q) fun i : ℕ => f (i : ZMod q)
      rw [card_range] at hm
      have hm' : ((((range Q).filter fun i : ℕ => f (i : ZMod q)).card) : ℝ) ≤ q := by
        exact_mod_cast hm.trans h.le
      have hs : (Q : ℝ) * ((univ.filter f).card / (q : ℝ)) ≤ q := by
        exact (mul_le_of_le_one_right (by positivity) ((div_le_one qr).mpr hf)).trans
          (by exact_mod_cast h.le)
      exact abs_sub_le_iff.mpr ⟨by linarith [show (0:ℝ) ≤ Q * ((univ.filter f).card / (q:ℝ)) by positivity],
        by linarith [show (0:ℝ) ≤ (((range Q).filter fun i : ℕ => f (i : ZMod q)).card : ℝ) by positivity]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have hsum : ((range (q+n)).filter fun i : ℕ => f (i : ZMod q)).card =
        (univ.filter f).card + ((range n).filter fun i : ℕ => f (i : ZMod q)).card := by
      rw [← full, card_filter, sum_range_add, card_filter, card_filter]
      simp
    rw [hsum, Nat.cast_add, Nat.cast_add, add_mul, mul_div_cancel₀ _ qr.ne', add_sub_add_left_eq_sub]
    exact ih n (by omega)

private def badRow (D : ℕ → Finset ℤ) (x p : ℕ) :=
  ∃ a ∈ D p, (p:ℤ) ∣ (x:ℤ)+a

private lemma rowPeriod (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D : ℕ → Finset ℤ)
    (hin : ∀ p ∈ P, Set.InjOn (fun a : ℤ => (a : ZMod p)) (D p)) :
    |(((range n).filter fun x => ∀ p ∈ P, badRow D x p).card : ℝ) -
      n*(∏ p ∈ P, (D p).card/(p:ℝ))| ≤ qr P := by
  let q := ∏ p : P, p.val
  have : NeZero q := ⟨(prod_pos fun p _ => (hp p.val p.property).pos).ne'⟩
  have hn (p : P) : NeZero p.val := ⟨(hp _ p.property).ne_zero⟩
  let e : ZMod q ≃+* (∀ p : P, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : P => p.val) fun i j hij =>
      (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
        (fun h => hij (Subtype.ext h))
  let s := fun p : P => (D p.val).image fun a : ℤ => -(a : ZMod p.val)
  let F := fun x : ZMod q => e x ∈ Fintype.piFinset s
  let : DecidablePred F := Classical.decPred _
  have cf : (univ.filter F).card = ∏ p ∈ P, (D p).card := by
    calc
      _ = (Fintype.piFinset s).card := card_equiv e.toEquiv (fun x => by
        simp only [mem_filter, mem_univ, true_and]; rfl)
      _ = ∏ p : P, (D p.val).card := by
        rw [Fintype.card_piFinset]
        refine prod_congr rfl fun p _ => card_image_of_injOn ?_
        exact fun _ ha _ hb h => hin _ p.property ha hb (neg_injective h)
      _ = _ := prod_attach P (fun p => (D p).card)
  have eq : (range n).filter (fun x => ∀ p ∈ P, badRow D x p) =
      (range n).filter (fun i : ℕ => F (i : ZMod q)) := by
    refine filter_congr fun i _ => ?_
    simp only [F, map_natCast, Fintype.mem_piFinset, Pi.natCast_apply, s, mem_image,
      badRow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast,
      neg_eq_iff_add_eq_zero]
    simp [add_comm]
  have hq : q = qr P := prod_attach P id
  have hr : (∏ p ∈ P, (D p).card/(p:ℝ)) = (univ.filter F).card / (q : ℝ) := by
    rw [cf, hq, qr, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
  rw [eq, hr, ← hq]
  exact periodBound q F n

theorem thinCRT (n y k : ℕ) (hy : 2 ≤ y) (hk : 0 < k) (P : Finset ℕ)
    (hp : P ⊆ y.primesLE) (D : ℕ → Finset ℤ)
    (hin : ∀ p ∈ P, Set.InjOn (fun a : ℤ => (a : ZMod p)) (D p))
    (T : Finset ℕ) (ht : ∀ x ∈ T, x < n ∧ ∀ p ∈ P, ∀ a ∈ D p, ¬(p:ℤ) ∣ (x:ℤ)+a) :
    (T.card:ℝ) ≤ n*(∏ p ∈ P, (1-(D p).card/(p:ℝ))) +
      (2*n/2^k)*(∏ p ∈ P, (1+2*((D p).card/(p:ℝ)))) + (y:ℝ)^k*y^k := by
  have hy' : 1 ≤ y := by omega
  have h := weighted (range n) P (badRow D) k hk (fun _ => 1) n n 0 ((y:ℝ)^k)
    (by simp) le_rfl (by positivity) (fun p => (D p).card/(p:ℝ)) (by intros; positivity)
    (by
      intro s hs
      have sub := mem_powerset.mp (mem_filter.mp hs).1
      have hq := (tiny_le hy' hp hs).2.1
      have hB := (rowPeriod n s (fun _ h => Nat.prime_of_mem_primesLE (hp (sub h))) D
        (fun _ h => hin _ (sub h))).trans (show (qr s:ℝ) ≤ (y:ℝ)^k by exact_mod_cast hq)
      simp only [sum_const, nsmul_eq_mul, mul_one, abs_one, zero_mul, zero_add]
      exact ⟨hB, by linarith [(abs_le.mp hB).2]⟩)
  have sub : T ⊆ (range n).filter (fun x => ∀ p ∈ P, ¬badRow D x p) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr (ht x hx).1, fun p h ⟨a, ha, hf⟩ => ?_⟩
    exact (ht x hx).2 p h a ha hf
  simp only [sum_const, nsmul_eq_mul, mul_one, zero_add] at h
  have hc : ((tiny P k).card:ℝ) ≤ (y:ℝ)^k := by exact_mod_cast tiny_card (k := k) hy' hp
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  linarith [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (y:ℝ)^k)]

end EngineA
