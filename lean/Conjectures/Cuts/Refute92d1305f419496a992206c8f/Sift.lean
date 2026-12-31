import Conjectures.Cuts.Refute92d1305f419496a992206c8f.SiftBase

-- Adapted from our GL06 Weighted and ThinRowsCRT, allowing repeated residue classes.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG
open Crown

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

private def countR (H : Finset ℤ) (p : ℕ) := (H.image fun a : ℤ => (a : ZMod p)).card

private def badRow (H : Finset ℤ) (x p : ℕ) := ∃ a ∈ H, (p:ℤ) ∣ (x:ℤ)+a

private lemma rowPeriod (l u : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (H : Finset ℤ) :
    |(((Icc l u).filter fun x => ∀ p ∈ P, badRow H x p).card : ℝ) -
      ((Icc l u).card:ℝ)*(∏ p ∈ P, countR H p/(p:ℝ))| ≤ qr P := by
  let q := ∏ p : P, p.val
  have : NeZero q := ⟨(prod_pos fun p _ => (hp p.val p.property).pos).ne'⟩
  have hn (p : P) : NeZero p.val := ⟨(hp _ p.property).ne_zero⟩
  let e : ZMod q ≃+* (∀ p : P, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : P => p.val) fun i j hij =>
      (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
        (fun h => hij (Subtype.ext h))
  let s := fun p : P => H.image fun a : ℤ => (a : ZMod p.val)
  let t := ((Equiv.addRight (l : ZMod q)).trans (Equiv.neg _)).trans e.toEquiv
  let F := fun x : ZMod q => t x ∈ Fintype.piFinset s
  let : DecidablePred F := Classical.decPred _
  have cf : (univ.filter F).card = ∏ p ∈ P, countR H p := by
    calc
      _ = (Fintype.piFinset s).card := card_equiv t (fun x => by
        simp only [mem_filter, mem_univ, true_and]; rfl)
      _ = ∏ p : P, countR H p.val := Fintype.card_piFinset _
      _ = _ := prod_attach P (countR H)
  have eq (i : ℕ) : F (i : ZMod q) ↔ ∀ p ∈ P, badRow H (i+l) p := by
    change e (-((i:ZMod q) + l)) ∈ Fintype.piFinset s ↔ _
    simp only [map_neg, ← Nat.cast_add, map_natCast, Fintype.mem_piFinset, Pi.neg_apply,
      Pi.natCast_apply, s, mem_image, badRow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_natCast, eq_neg_iff_add_eq_zero]
    simp [add_comm]
  have hcard : ((range (Icc l u).card).filter fun i : ℕ => F (i : ZMod q)).card =
      ((Icc l u).filter fun x => ∀ p ∈ P, badRow H x p).card := by
    apply card_bij (fun i _ => i+l)
    · intro i hi
      simp only [mem_filter, mem_range, Nat.card_Icc, eq] at hi
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hi.2⟩
    · intro i _ j _ h
      exact Nat.add_right_cancel h
    · intro i hi
      simp only [mem_filter, mem_Icc] at hi
      refine ⟨i-l, mem_filter.mpr ⟨mem_range.mpr (by rw [Nat.card_Icc]; omega), ?_⟩, by omega⟩
      rw [eq, Nat.sub_add_cancel hi.1.1]
      exact hi.2
  have hq : q = qr P := prod_attach P id
  have hr : (∏ p ∈ P, countR H p/(p:ℝ)) = (univ.filter F).card / (q : ℝ) := by
    rw [cf, hq, qr, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
  rw [← hcard, hr, ← hq]
  exact periodBound q F _

private theorem totalR {N k : ℕ} (g : Bank N k) (H : Finset ℤ) (hh : H.card ≤ 3) :
    (∏ p ∈ (Y N).primesLE, (1+2*(countR H p/(p:ℝ)))) ≤ (level N)^6 := by
  let P := (Y N).primesLE
  calc
    _ ≤ ∏ p ∈ P, (1+2/(p:ℝ))^3 := by
      refine Finset.prod_le_prod₀ (by intros; positivity) fun p _ => ?_
      have h : (countR H p:ℝ) ≤ 3 := by
        exact_mod_cast (show countR H p ≤ 3 from card_image_le.trans hh)
      have h' := div_le_div_of_nonneg_right h (Nat.cast_nonneg p : (0:ℝ) ≤ p)
      have h2 : 0 ≤ 2/(p:ℝ) := by positivity
      calc
        _ ≤ 1+3*(2/(p:ℝ)) := by simp only [div_eq_mul_inv] at h' ⊢; linarith
        _ ≤ _ := by nlinarith [sq_nonneg (2/(p:ℝ)), pow_nonneg h2 3]
    _ = costT P ^ 3 := by rw [costT, prod_pow]
    _ ≤ ((level N)^2)^3 := pow_le_pow_left₀
      (show 0 ≤ costT P from prod_nonneg fun p _ => by positivity) (g.cost P (by rfl)) 3
    _ = _ := by rw [← pow_mul]

private theorem siftPay {N k : ℕ} (g : Bank N k) {B : ℝ} (hb : B ≤ 2*N) :
    (2*B/2^k*(level N)^6 + rack N*rack N)*(level N)^20 ≤ N := by
  have hl := g.lp
  have hr := g.rp
  have h8 : 8*(level N)^26 ≤ (2:ℝ)^k := calc
    _ ≤ level N*(level N)^26 := mul_le_mul_of_nonneg_right (by linarith [g.lg]) (by positivity)
    _ = (level N)^27 := by ring
    _ ≤ (level N)^300 := pow_le_pow_right₀ g.l (by decide)
    _ ≤ _ := g.cut
  have h1 : 2*B/2^k*(level N)^6*(level N)^20 ≤ N/2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      _ = 4*B*(level N)^26 := by ring
      _ ≤ 4*(2*N)*(level N)^26 := by gcongr
      _ = (N:ℝ)*(8*(level N)^26) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
  have h2 : rack N*rack N*(level N)^20 ≤ N/2 := by
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ ≤ rack N*rack N*(rack N)^20*rack N := by
        have h : 2 ≤ rack N := by linarith [g.lg,g.r]
        gcongr
        exact g.r
      _ = (rack N)^23 := by ring
      _ ≤ _ := g.budget (by decide)
  rw [add_mul]
  linarith

theorem sift {N k : ℕ} (g : Bank N k) (l u : ℕ) (hu : u ≤ N) (H : Finset ℤ) (hh : H.card ≤ 3) :
    |((sifted N l u H).card:ℝ) - ((Icc l u).card:ℝ)*dens N H| * (level N)^20 ≤ N := by
  let I := Icc l u
  let P := (Y N).primesLE
  have hp : P ⊆ (Y N).primesLE := by rfl
  have hr := g.rp
  have h := weighted I P (badRow H) k g.pos (fun _ => 1) I.card I.card 0 (rack N)
    (by simp) le_rfl hr.le (fun p => countR H p/(p:ℝ)) (by intros; positivity)
    (by
      intro s hs
      obtain ⟨_,hbound,hsub⟩ := g.shrunk hp hs
      have hB := (rowPeriod l u s (fun _ h => Nat.prime_of_mem_primesLE (hsub h)) H).trans hbound
      simp only [sum_const, nsmul_eq_mul, mul_one, abs_one, zero_mul, zero_add]
      exact ⟨hB, by linarith [(abs_le.mp hB).2]⟩)
  have he : sifted N l u H = I.filter (fun i => ∀ p ∈ P, ¬badRow H i p) := by
    ext z
    simp only [sifted, I, P, mem_filter, badRow]
    grind
  simp only [sum_const, nsmul_eq_mul, mul_one, zero_add] at h
  have hc : (I.card:ℝ) ≤ 2*N := by
    exact_mod_cast (show I.card ≤ 2*N by unfold I; rw [Nat.card_Icc]; have := g.np; omega)
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right (h.trans ?_) (by positivity)) (siftPay g hc)
  exact add_le_add (mul_le_mul_of_nonneg_left (totalR g H hh) (by positivity))
    (mul_le_mul_of_nonneg_right (g.bill hp) hr.le)

end AsymG
