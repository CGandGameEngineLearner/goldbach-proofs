import Conjectures.TriangleLogSaving.Dc04.Common

open Finset
open scoped Classical
noncomputable section
namespace DR

private theorem residueSum {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    ∑ a ∈ range m, f a = ∑ a : ZMod m, f a := by
  refine sum_bij (fun a _ => (a : ZMod m)) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb hab
    simpa [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)]
      using congrArg ZMod.val hab
  · exact fun b _ => ⟨b.val, mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩

private theorem separateSum (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q)
    (f : ∀ q : ℕ, ZMod q → ℝ) :
    (∑ a ∈ range (prodP s), ∏ q ∈ s, f q a) = ∏ q ∈ s, ∑ a ∈ range q, f q a := by
  let : ∀ q : s, NeZero q.val := fun q => ⟨(hs q q.property).ne_zero⟩
  let : NeZero (∏ q : s, q.val) := ⟨prod_ne_zero_iff.mpr fun q _ => (hs q q.property).ne_zero⟩
  let E := ZMod.prodEquivPi (fun q : s => q.val) (fun i j hij =>
    (Nat.coprime_primes (hs i i.property) (hs j j.property)).mpr (mt Subtype.ext hij))
  have h := E.toEquiv.sum_comp (fun x => ∏ q : s, f q (x q))
  change (∑ x, ∏ q : s, f q (E x q)) = _ at h
  rw [← Fintype.prod_sum] at h
  rw [← prod_attach s (fun q => ∑ a ∈ range q, f q a)]
  unfold prodP
  rw [← prod_attach s (fun q => q)]
  simp_rw [← prod_attach s (fun q => f q _)]
  apply Eq.trans _ (h.trans ?_)
  · rw [← residueSum]
    simp only [map_natCast, Pi.natCast_apply]
    rfl
  · exact prod_congr rfl fun q _ => (residueSum (f q)).symm

private theorem phiProduct (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) :
    ((prodP s).totient : ℝ) = ∏ q ∈ s, ((q : ℝ)-1) := by
  unfold prodP
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have a := hs p (mem_insert_self _ _)
    have b : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul, Nat.totient_prime a, Nat.cast_mul,
      Nat.cast_sub a.one_le, Nat.cast_one, ih b]
    exact Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes a (b q h)).mpr (by rintro rfl; contradiction)

private def wtQ (q : ℕ) (x : ZMod q) : ℝ := if x = 0 then -1 else 1 / ((q:ℝ)-1)

private theorem atNat (q n : ℕ) : wtQ q n = rho q n := by
  simp [wtQ, rho, ZMod.natCast_eq_zero_iff]

private theorem localTotals {q : ℕ} [NeZero q] (hq : q.Prime) :
    (∑ x : ZMod q, wtQ q x) = 0 ∧
    (∑ x : ZMod q, wtQ q x * wtQ q x) = (q:ℝ) / (q-1:ℝ) := by
  have h : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have aux (f : ℝ → ℝ) : ∑ x : ZMod q, f (wtQ q x) =
      f (-1) + ((q:ℝ)-1)*f (1 / ((q:ℝ)-1)) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod q))]
    congr 1
    · simp [wtQ]
    · rw [sum_congr rfl (g := fun _ => f (1 / ((q:ℝ)-1))) (fun x hx => by
        simp [wtQ, (mem_erase.mp hx).1]), sum_const, nsmul_eq_mul,
        card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub hq.one_le,
        Nat.cast_one]
  constructor
  · rw [aux (fun x => x)]
    field_simp
    ring
  · rw [aux (fun x => x*x)]
    field_simp
    ring

private theorem localShift {q : ℕ} (hq : q.Prime) (n p : ℕ) (hp : q.Coprime p) :
    (∑ a ∈ range q, if (a : ZMod q) = 0 then 0 else wtQ q ((n : ZMod q) - (p : ZMod q)*a)) =
      ((q:ℝ)-1)*sig q n := by
  let : Fact q.Prime := ⟨hq⟩
  have h : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hp' : (p : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff p q).mp
    (hq.coprime_iff_not_dvd.mp hp)
  let E := (Equiv.mulLeft₀ (p : ZMod q) hp').trans (Equiv.subLeft (n : ZMod q))
  rw [residueSum (fun (a : ZMod q) => if a = 0 then 0 else wtQ q ((n : ZMod q) - (p : ZMod q)*a))]
  have H := E.sum_comp (wtQ q)
  rw [(localTotals hq).1] at H
  have hi (a : ZMod q) : (if a = 0 then 0 else wtQ q ((n : ZMod q) - (p : ZMod q)*a)) =
      wtQ q (E a) - (if a = 0 then wtQ q n else 0) := by
    by_cases ha : a = 0 <;> simp [ha, E]
  simp_rw [hi]
  rw [sum_sub_distrib, H, sum_ite_eq', ite_eq_left (mem_univ _), atNat, sig]
  field_simp
  ring

theorem factor_avg {K : ℕ} {s : Finset ℕ} (hs : s ∈ mods K) (n p : ℕ)
    (hp : (prodP s).Coprime p) :
    (∑ a ∈ (range (prodP s)).filter (fun a => Nat.Coprime a (prodP s)),
       term s (n+prodP s-(p*a) % (prodP s))) = ((prodP s).totient:ℝ)*shift s n := by
  have hs' : ∀ q ∈ s, Nat.Prime q := fun _ h => of_mod hs h
  let f (q : ℕ) (x : ZMod q) := if x = 0 then 0 else wtQ q ((n : ZMod q) - (p : ZMod q)*x)
  rw [sum_filter, phiProduct s hs', shift, ← prod_mul_distrib]
  refine Eq.trans ?_ ((separateSum s hs' f).trans ?_)
  · apply sum_congr rfl
    intro a _
    have he : Nat.Coprime a (prodP s) ↔ ∀ q ∈ s, (a : ZMod q) ≠ 0 := by
      rw [Nat.coprime_comm, prodP, Nat.coprime_prod_left_iff]
      exact forall_congr' fun q => forall_congr' fun h =>
        (hs' q h).coprime_iff_not_dvd.trans (not_congr (ZMod.natCast_eq_zero_iff a q).symm)
    simp only [he]
    split
    next ha =>
      unfold term
      apply prod_congr rfl
      intro q hq
      have hd : q ∣ prodP s := dvd_prod_of_mem (fun i => i) hq
      have hm : (p*a) % prodP s ≤ n + prodP s := by
        have := Nat.mod_lt (p*a) (prodP_pos hs)
        omega
      have heq : (((p*a) % prodP s : ℕ) : ZMod q) = ↑(p*a) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ _).of_dvd hd)
      unfold f
      rw [← atNat, Nat.cast_sub hm, Nat.cast_add,
        (ZMod.natCast_eq_zero_iff _ _).mpr hd, add_zero, heq, Nat.cast_mul, ite_eq_right (ha q hq)]
    next ha =>
      push Not at ha
      obtain ⟨q,hq,h⟩ := ha
      exact (prod_eq_zero hq (by simp [f,h])).symm
  · exact prod_congr rfl fun q hq => localShift (hs' q hq) n p
      (Nat.coprime_prod_left_iff.mp hp q hq)

theorem cross_avg {K : ℕ} {s t : Finset ℕ} (hs : s ∈ mods K) (ht : t ∈ mods K) :
    (∑ a ∈ range (prodP (s ∪ t)), term s a * term t a) =
      if s = t then (prodP (s ∪ t):ℝ)/((prodP s).totient:ℝ) else 0 := by
  have hu : ∀ q ∈ s ∪ t, Nat.Prime q := fun _ h =>
    (mem_union.mp h).elim (of_mod hs) (of_mod ht)
  let g (r : Finset ℕ) (q : ℕ) (x : ZMod q) := if q ∈ r then wtQ q x else 1
  have H (r : Finset ℕ) (hr : r ⊆ s ∪ t) (a : ℕ) :
      term r a = ∏ q ∈ s ∪ t, g r q a := by
    have he : (s ∪ t).filter (· ∈ r) = r := filter_mem_eq_inter |>.trans
      (inter_eq_right.mpr hr)
    simp only [g, ← prod_filter, he, atNat, term]
  simp_rw [H s subset_union_left, H t subset_union_right, ← prod_mul_distrib]
  rw [separateSum _ hu (fun q x => g s q x * g t q x)]
  split
  next h =>
    subst t
    rw [union_idempotent, phiProduct s (fun _ h => of_mod hs h)]
    unfold prodP
    rw [Nat.cast_prod, ← prod_div_distrib]
    apply prod_congr rfl
    intro q hq
    let : NeZero q := ⟨(of_mod hs hq).ne_zero⟩
    rw [residueSum (fun x : ZMod q => g s q x * g s q x)]
    simpa only [g, hq, ↓reduceIte] using (localTotals (of_mod hs hq)).2
  next h =>
    obtain ⟨q,hq⟩ := not_forall.mp (mt Finset.ext h)
    have hmem : q ∈ s ∪ t := by rw [mem_union]; tauto
    let : NeZero q := ⟨(hu q hmem).ne_zero⟩
    apply prod_eq_zero hmem
    rw [residueSum (fun x : ZMod q => g s q x * g t q x)]
    by_cases hqs : q ∈ s
    · have hqt : q ∉ t := by tauto
      simpa [g, hqs, hqt] using (localTotals (hu q hmem)).1
    · have hqt : q ∈ t := by tauto
      simpa [g, hqs, hqt] using (localTotals (hu q hmem)).1

end DR
