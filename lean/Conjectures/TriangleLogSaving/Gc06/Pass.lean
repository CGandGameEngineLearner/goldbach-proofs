import Mathlib
import Conjectures.TriangleLogSaving.Gc06.Mist

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Weighted with its original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC
private def tiny (P : Finset ℕ) (k : ℕ) := P.powerset.filter fun s => s.card ≤ k

open scoped Topology


-- General weighted form of the pairing argument in our earlier GU06.
-- Adapted from our GR05 Sieve with real weights and general local densities.
private def sg (k n : ℕ) : ℝ := if n < k then (-1)^n else 0

private lemma pair_bound (A : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    ‖(∑ s ∈ A.powerset, sg k s.card) - (if A = ∅ then 1 else 0)‖ ≤
      ∑ s ∈ A.powerset, if s.card = k then (1:ℝ) else 0 := by
  by_cases ha : A = ∅
  · simp [ha, sg,hk]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ha
  rw [ite_eq_right ha, sub_zero, ← insert_erase hx, sum_powerset_insert (notMem_erase _ _),
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) (notMem_erase _ _))]
  by_cases h : s.card+1 < k
  · simp [sg,h,show s.card < k by omega,pow_succ]
    split_ifs <;> norm_num
  by_cases h' : s.card < k
  · simp [sg,h',show s.card+1=k by omega, norm_pow]
    split_ifs <;> norm_num
  simp [sg,h,h']
  split_ifs <;> norm_num

private lemma paired {ι : Type} (I : Finset ι) (P : Finset ℕ) (bad : ι → ℕ → Prop) (k : ℕ) (hk : 0 < k)
    (f : ι → ℝ) :
    let J := fun s : Finset ℕ => I.filter fun i => ∀ p ∈ s, bad i p
    ‖(∑ s ∈ P.powerset, sg k s.card * ∑ i ∈ J s, f i) -
        ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬bad i p), f i‖ ≤
    ∑ s ∈ P.powerset, if s.card = k then ∑ i ∈ J s, ‖f i‖ else (0:ℝ) := by
  dsimp only
  have e (s : Finset ℕ) : (if s.card = k then ∑ i ∈ I.filter (fun i => ∀ p ∈ s, bad i p), ‖f i‖ else (0:ℝ)) =
      ∑ i ∈ I, if ∀ p ∈ s, bad i p then (if s.card = k then ‖f i‖ else 0) else 0 := by
    by_cases h : s.card = k <;> simp [h, sum_filter]
  simp only [e]
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, ← sum_sub_distrib, sum_comm (s := P.powerset)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  let A := P.filter (bad i)
  have hset : P.powerset.filter (fun s => ∀ p ∈ s, bad i p) = A.powerset := by
    ext s; simp only [A, mem_filter, mem_powerset, subset_iff]; grind
  have hn : (∀ p ∈ P, ¬bad i p) ↔ A = ∅ := by simp [A,filter_eq_empty_iff]
  rw [← sum_filter, ← sum_filter, hset, ← sum_mul]
  simp only [hn]
  simpa only [← norm_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_mul] using
    mul_le_mul_of_nonneg_right (pair_bound A k hk) (norm_nonneg (f i))


private lemma majorize (n k : ℕ) (q A S M B C D : ℝ) (hq : 0 ≤ q) (ha : ‖A‖ ≤ B)
    (hc : 0 ≤ C) (h : n ≤ k → ‖S - A*q‖ ≤ C*q+D ∧ M ≤ B*q+D) :
    (if n=k then M else 0) + ‖sg k n * S - (-1)^n * (A*q)‖ ≤
      (C+2*B/2^k)*(2^n*q) + (if n ≤ k then D else 0) := by
  have hb := le_trans (norm_nonneg _) ha
  have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have h2 (hk : k ≤ n) : 2*B*q ≤ 2*B/2^k*(2^n*q) := by
    rw [← mul_assoc (2*B/2^k)]
    apply mul_le_mul_of_nonneg_right _ hq
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  rcases lt_or_ge n k with hn|hn
  · rw [sg, ite_eq_right (ne_of_lt hn), ite_eq_left hn, ite_eq_left hn.le, zero_add, ← mul_sub]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    apply (h hn.le).1.trans
    rw [← mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (le_trans
      (le_add_of_nonneg_right (by positivity)) (le_mul_of_one_le_right (by positivity) h1)) hq) _
  simp only [sg,not_lt_of_ge hn,ite_false,zero_mul, zero_sub, norm_neg, norm_mul, norm_pow,
    norm_one, one_pow, one_mul, Real.norm_of_nonneg hq]
  rw [add_mul]
  have t := mul_le_mul_of_nonneg_right ha hq
  have v : 0 ≤ C*(2^n*q) := by positivity
  rcases hn.eq_or_lt with rfl|hl
  · rw [ite_eq_left rfl, ite_eq_left le_rfl]
    linarith [(h le_rfl).2, h2 le_rfl]
  rw [ite_eq_right (ne_of_gt hl), ite_eq_right (not_le_of_gt hl)]
  linarith [h2 hl.le, show 0 ≤ B*q by positivity]

private theorem weighted {ι : Type} (I : Finset ι) (P : Finset ℕ) (bad : ι → ℕ → Prop) (k : ℕ) (hk : 0 < k)
    (f : ι → ℝ) (A B C D : ℝ) (ha : |A| ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (r : ℕ → ℝ) (hr : ∀ p ∈ P, 0 ≤ r p)
    (h : ∀ s ∈ tiny P k, let J := I.filter fun i => ∀ p ∈ s, bad i p
      |(∑ i ∈ J, f i) - A*(∏ p ∈ s, r p)| ≤ C*(∏ p ∈ s, r p)+D ∧ (∑ i ∈ J, |f i|) ≤ B*(∏ p ∈ s, r p)+D) :
    |(∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬bad i p), f i) - A * (∏ p ∈ P, (1-r p))| ≤
      (C+2*B/2^k)*(∏ p ∈ P, (1+2*r p)) + (tiny P k).card*D := by
  have _ := hd
  simp only [← Real.norm_eq_abs] at ha h ⊢
  let J := fun s : Finset ℕ => I.filter fun i => ∀ p ∈ s, bad i p
  have hD : A * (∏ p ∈ P, (1-r p)) = ∑ s ∈ P.powerset, (-1)^s.card * (A*(∏ p ∈ s, r p)) := by
    simp only [sub_eq_add_neg, prod_one_add, prod_neg, mul_sum]
    apply sum_congr rfl
    intros
    ring
  have hT : (∏ p ∈ P, (1+2*r p)) = ∑ s ∈ P.powerset, 2^s.card*(∏ p ∈ s, r p) := by
    simp only [prod_one_add, prod_mul_distrib, prod_const]
  have hK : (tiny P k).card*D = ∑ s ∈ P.powerset, if s.card ≤ k then D else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  rw [hD,hT,hK]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ s ∈ P.powerset,
    sg k s.card * ∑ i ∈ J s, f i) _).trans ?_
  rw [norm_sub_rev, ← sum_sub_distrib]
  refine (add_le_add (paired I P bad k hk f) (norm_sum_le _ _)).trans ?_
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun s hs => majorize _ _ _ A _ _ B C D
    (prod_nonneg fun p hp => hr p (mem_powerset.mp hs hp)) ha hc
    (fun hsk => h s (mem_filter.mpr ⟨hs,hsk⟩))


-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 ThinRowsCRT with its original credits.
-- Period and CRT reindexing adapted from our GV03 Avg and earlier GU06 draft,
-- following kamyururi's Gu01. The small subset bounds are from our GR05 Sieve.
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


private def blocked (W b x p : ℕ) := p ∣ W*x+b

private lemma rowPeriod (n W b : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : ∀ p ∈ P, ¬ p ∣ W) :
    |(((range n).filter fun x : ℕ => ∀ p ∈ P, blocked W b x p).card : ℝ) -
      n*(∏ p ∈ P, 1/(p:ℝ))| ≤ (∏ p ∈ P, p : ℕ) := by
  let q := ∏ p : P, p.val
  have : NeZero q := ⟨(prod_pos fun p _ => (hp p.val p.property).pos).ne'⟩
  have hn (p : P) : NeZero p.val := ⟨(hp _ p.property).ne_zero⟩
  let e : ZMod q ≃+* (∀ p : P, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : P => p.val) fun i j hij =>
      (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
        (fun h => hij (Subtype.ext h))

  let t : ∀ p : P, ZMod p.val := fun p => -(b : ZMod p.val) * (W : ZMod p.val)⁻¹
  let F := fun x : ZMod q => e x = t
  let : DecidablePred F := Classical.decPred _
  have cf : (univ.filter F).card = 1 := by
    have h : univ.filter F = {e.symm t} := by
      ext x
      simp [F, e.eq_symm_apply]
    rw [h, card_singleton]
  have eq : (range n).filter (fun x : ℕ => ∀ p ∈ P, blocked W b x p) =
      (range n).filter (fun i : ℕ => F (i : ZMod q)) := by
    refine filter_congr fun i _ => ?_
    unfold F
    rw [map_natCast, funext_iff]
    have hsub : (∀ p ∈ P, blocked W b i p) ↔ ∀ p : P, blocked W b i p.val :=
      ⟨fun h p => h p p.property, fun h p hp => h ⟨p,hp⟩⟩
    rw [hsub]
    refine forall_congr' fun p => ?_
    let : Fact p.val.Prime := ⟨hp _ p.property⟩
    have hnw : (W : ZMod p.val) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hw _ p.property
    change p.val ∣ W*i+b ↔ (i : ZMod p.val) = -(b : ZMod p.val) * (W : ZMod p.val)⁻¹
    rw [← div_eq_mul_inv, eq_div_iff hnw, mul_comm, ← add_eq_zero_iff_eq_neg,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
  have hq : q = ∏ p ∈ P, p := prod_attach P id
  have hr : (∏ p ∈ P, 1/(p:ℝ)) = (univ.filter F).card / (q : ℝ) := by
    rw [cf, hq, Nat.cast_prod, prod_div_distrib, prod_const_one, Nat.cast_one]
  rw [eq, hr, ← hq]
  exact periodBound q F n

theorem passCount {W N y m b : ℕ} (hw : 0 < W) (hy : 2 ≤ y) (hm : 0 < m) :
    (N:ℝ)*countRate W y ≤
      (((range N).filter fun x : ℕ => passP W y b x).card:ℝ) +
      (2*N/2^m)*(∏ p ∈ gateP W y, (1+2/(p:ℝ))) + (y:ℝ)^m*y^m := by
  have _ := hw
  let P := gateP W y
  have hp {s : Finset ℕ} (hs : s ∈ tiny P m) {p : ℕ} (h : p ∈ s) : p ∈ y.primesLE ∧ ¬ p ∣ W :=
    mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 h : p ∈ gateP W y)
  have bound (s : Finset ℕ) (hs : s ∈ tiny P m) : (∏ p ∈ s, p) ∈ Icc 1 (y^m) := by
    refine mem_Icc.mpr ⟨prod_pos fun p h => (Nat.prime_of_mem_primesLE (hp hs h).1).pos, ?_⟩
    calc
      _ ≤ ∏ _p ∈ s, y := Finset.prod_le_prod fun p h => (Nat.mem_primesLE.mp (hp hs h).1).1
      _ ≤ y^m := by rw [prod_const]; exact pow_le_pow_right₀ (by omega) (mem_filter.mp hs).2
  have hc : ((tiny P m).card:ℝ) ≤ (y:ℝ)^m := by
    have hi := card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p) (fun s hs => bound s hs)
      (show Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ↑(tiny P m) from by
        intro s hs t ht he
        have hh (u) (hu : u ∈ tiny P m) := Nat.primeFactors_prod
          (s := u) (fun _ h => Nat.prime_of_mem_primesLE (hp hu h).1)
        exact (hh s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hh t ht)))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hi
    exact_mod_cast hi
  have h := weighted (range N) P (blocked W b) m hm (fun _ => 1) N N 0 ((y:ℝ)^m)
    (by simp) le_rfl (by positivity) (fun p => 1/(p:ℝ)) (by intros; positivity)
    (by
      intro s hs
      have hB := (rowPeriod N W b s (fun _ h => Nat.prime_of_mem_primesLE (hp hs h).1)
        (fun _ h => (hp hs h).2)).trans (show ((∏ p ∈ s, p : ℕ):ℝ) ≤ (y:ℝ)^m by
          exact_mod_cast (mem_Icc.mp (bound s hs)).2)
      simp only [sum_const, nsmul_eq_mul, mul_one, abs_one, zero_mul, zero_add]
      exact ⟨hB, by linarith [(abs_le.mp hB).2]⟩)
  simp only [sum_const, nsmul_eq_mul, mul_one, zero_add, ← mul_div_assoc] at h
  have heq : (range N).filter (fun i => ∀ p ∈ P, ¬blocked W b i p) =
      (range N).filter (fun x : ℕ => passP W y b x) := filter_congr fun _ _ => Iff.rfl
  rw [heq] at h
  unfold countRate
  dsimp [P] at hc h
  linarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (y:ℝ)^m)]

end TileC
