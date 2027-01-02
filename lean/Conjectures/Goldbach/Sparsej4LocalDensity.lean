import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

lemma sjPer (R : ℕ → Prop) [DecidablePred R] (p : ℕ) (hR : ∀ x, R (x + p) ↔ R x) (n : ℕ) :
    Nat.count R (n * p) = n * Nat.count R p := by
  have hh : ∀ m k, R (m * p + k) ↔ R k := by
    intro m; induction m with
    | zero => simp
    | succ m ihm => intro k; rw [show (m + 1) * p + k = (m * p + k) + p by ring, hR, ihm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, Nat.count_add, ih, add_mul, one_mul]
    congr 1
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr (fun k _ => hh n k)

lemma sjKl (q h : ℕ) (hq : q ≠ 0) :
    Nat.count (fun x => x.Coprime q ∧ (x+h).Coprime q) q = Nat.card {x : ZMod q // IsUnit x ∧ IsUnit (x + h)} := by
  classical
  have : NeZero q := ⟨hq⟩
  rw [Nat.count_eq_card_filter_range, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_nbij' (fun x : ℕ => (x : ZMod q)) ZMod.val ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨(ZMod.isUnit_iff_coprime x q).2 hx.2.1, ?_⟩
    have := (ZMod.isUnit_iff_coprime (x+h) q).2 hx.2.2
    push_cast at this; exact this
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨ZMod.val_lt a, (ZMod.isUnit_iff_coprime a.val q).1 (by rw [ZMod.natCast_zmod_val]; exact ha.1), (ZMod.isUnit_iff_coprime _ q).1 (by push_cast; rw [ZMod.natCast_zmod_val]; exact ha.2)⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]
  · intro a _
    simp [ZMod.natCast_zmod_val]

lemma sjCrt (a b h : ℕ) (hab : a.Coprime b) :
    Nat.card {x : ZMod (a*b) // IsUnit x ∧ IsUnit (x + h)} =
      Nat.card {x : ZMod a // IsUnit x ∧ IsUnit (x + h)} * Nat.card {x : ZMod b // IsUnit x ∧ IsUnit (x + h)} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  have key : ∀ x : ZMod (a*b), (IsUnit x ∧ IsUnit (x + h)) ↔
      (IsUnit (ZMod.chineseRemainder hab x).1 ∧ IsUnit ((ZMod.chineseRemainder hab x).1 + h)) ∧
      (IsUnit (ZMod.chineseRemainder hab x).2 ∧ IsUnit ((ZMod.chineseRemainder hab x).2 + h)) := by
    intro x
    have h1 : ZMod.chineseRemainder hab (x + h) = ZMod.chineseRemainder hab x + (h : ZMod a × ZMod b) := by
      rw [map_add, map_natCast]
    rw [← isUnit_map_iff (ZMod.chineseRemainder hab) x, ← isUnit_map_iff (ZMod.chineseRemainder hab) (x + h), h1,
      Prod.isUnit_iff, Prod.isUnit_iff]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast]
    tauto
  exact ((ZMod.chineseRemainder hab).toEquiv.subtypeEquiv key).trans Equiv.subtypeProdEquivProd

lemma sjCp (p h : ℕ) (hp : p.Prime) :
    Nat.card {x : ZMod p // IsUnit x ∧ IsUnit (x + h)} = p - (if p ∣ h then 1 else 2) := by
  classical
  have := Fact.mk hp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [show (Finset.univ.filter (fun x : ZMod p => IsUnit x ∧ IsUnit (x + h))) = Finset.univ \ {0, -(h : ZMod p)} from by
    ext x; simp [isUnit_iff_ne_zero, add_eq_zero_iff_eq_neg]]
  rw [Finset.card_univ_sdiff, ZMod.card]
  split_ifs with hd
  · have : (h : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p h).2 hd
    simp [this]
  · rw [Finset.card_pair]
    intro e; apply hd
    rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    exact neg_eq_zero.mp e.symm

lemma sjPp (p n h : ℕ) (hp : p.Prime) (hn : 0 < n) :
    Nat.count (fun x => x.Coprime (p^n) ∧ (x+h).Coprime (p^n)) (p^n) = p^(n-1) * (p - if p ∣ h then 1 else 2) := by
  rw [Nat.count_eq_card_filter_range]
  have e1 : (Finset.range (p^n)).filter (fun x => x.Coprime (p^n) ∧ (x+h).Coprime (p^n)) =
      (Finset.range (p^n)).filter (fun x => x.Coprime p ∧ (x+h).Coprime p) :=
    Finset.filter_congr (fun x _ => by simp [Nat.coprime_pow_right_iff hn])
  rw [e1, ← Nat.count_eq_card_filter_range, show p^n = p^(n-1) * p from by rw [← pow_succ]; congr 1; omega]
  rw [sjPer _ p (fun x => by rw [show x + p + h = (x + h) + p by ring]; simp [Nat.coprime_add_self_left]) (p^(n-1)),
    sjKl p h hp.ne_zero, sjCp p h hp]

lemma sjMain (h : ℕ) : ∀ q, q ≠ 0 →
    (Nat.count (fun x => x.Coprime q ∧ (x+h).Coprime q) q : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (if p ∣ h then 1 else 2 : ℝ) / p) := by
  intro q
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _
    have p2 := hp.two_le
    have e : (p:ℝ)^n = p^(n-1) * p := by rw [← pow_succ]; congr 1; omega
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [sjPp p n h hp hn, Nat.primeFactors_prime_pow hn.ne' hp, Finset.prod_singleton]
    split_ifs with hd
    · rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_pow, e]; push_cast; field_simp
    · rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_pow, e]; push_cast; field_simp
  | zero => intro h0; exact absurd rfl h0
  | one => intro _; simp [Nat.count_succ]
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [sjKl _ h (mul_ne_zero ha0 hb0), sjCrt a b h hab, Nat.cast_mul, ← sjKl a h ha0, ← sjKl b h hb0, iha ha0, ihb hb0,
      Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]
    push_cast; ring

theorem Conjectures.Goldbach.Sparsej4LocalDensity : ∀ q h : ℕ, q ≠ 0 →
  let U := (Finset.range q).filter (fun x => x.Coprime q ∧ (x+h).Coprime q)
  (U.card : ℝ) / q = ∏ p ∈ q.primeFactors, (1 - (if p ∣ h then 1 else 2 : ℝ) / p) ∧
  ((q : ℝ) / q.totient)^2 * U.card / q =
    ∏ p ∈ q.primeFactors, if p ∣ h then (p : ℝ)/(p-1) else 1 - 1/((p : ℝ)-1)^2 := by
  intro q h hq U
  have hU : (U.card : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (if p ∣ h then 1 else 2 : ℝ) / p) := by
    rw [← sjMain h q hq, Nat.count_eq_card_filter_range]
  have qp : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have ht : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    push_cast at this; exact this
  have hA : ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [inv_eq_one_div, one_sub_div (by intro e; linarith)]
    exact div_ne_zero (by intro e; linarith) (by intro e; linarith)
  have hk : ∀ A B : ℝ, A ≠ 0 → ((q:ℝ) / (q * A))^2 * (q * B) / q = B / A^2 := by
    intro A B hA; field_simp
  constructor
  · rw [hU]; field_simp
  · rw [hU, ht, hk _ _ hA, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (p:ℝ) - 1 ≠ 0 := by intro e; linarith
    have h2 : (p:ℝ) ≠ 0 := by intro e; linarith
    split_ifs
    · field_simp
    · field_simp
      ring
