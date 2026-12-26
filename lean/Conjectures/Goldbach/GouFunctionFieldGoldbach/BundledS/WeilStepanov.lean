import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.WeilLFunction

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.WeilStepanovAux
section
-- From Goldbach/PostgrhPolyaVinogradovBurgessShortChars/WeilStepanovAux by @jinyouzhi 62bfb2f616.

/-!
# Stepanov–Schmidt Auxiliary Machinery (Reduction, Coset Partition, Hasse Derivatives, Linear Map)

Helper definitions and lemmas for `WeilStepanov.lean`:
1. `reduce_char_and_exp`: reduces `(χ, e)` by `g = gcd (orderOf χ) (A.gcd e)` and modulo `d' = orderOf χ / g`.
2. `galoisCharSum_le_of_coset_upper`: reduces bounding `galoisCharSum q (2 * k) χ' A e''` to an
   upper bound on each multiplicative coset `S c` in `GaloisField q (2 * k)`.
3. `hPow` / `pow_mul_hasseDeriv_pow`: polynomial identity `f ^ b * hasseDeriv b (f ^ (i * N)) = hPow * f ^ (i * N)`.
4. `stepanovPhi` / `stepanovP` / `exists_nonzero_stepanov_coeff`: linear-algebra existence of nonzero
   low-degree coefficients `g i j` annihilating all `stepanovP` equations up to order `< M`.
-/

namespace GammaProg.StepanovAux

noncomputable section

open Polynomial Finset BigOperators
open scoped Classical

local instance instFintypeGaloisFieldWS (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) :=
  Fintype.ofFinite _

section Reduction

lemma mulChar_pow_apply_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) (u : (ZMod q)ˣ) : (χ ^ n) (u : ZMod q) = (χ (u : ZMod q)) ^ n := by
  induction n with
  | zero => simp [MulChar.one_apply u.isUnit]
  | succ n ih => rw [pow_succ, MulChar.mul_apply, ih, pow_succ]

lemma mulChar_map_pow_of_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 1 ≤ n) (x : ZMod q) : χ (x ^ n) = (χ x) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [pow_succ, map_mul, ih (by omega), pow_succ]

lemma mulChar_pow_apply_of_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 1 ≤ n) (x : ZMod q) : (χ ^ n) x = (χ x) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [pow_succ, MulChar.mul_apply, ih (by omega), pow_succ]

lemma orderOf_char_dvd_pred {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ : DirichletCharacter ℂ q) : orderOf χ ∣ q - 1 := by
  have hpow : χ ^ (q - 1) = 1 := by
    ext u
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hu : u ^ (q - 1) = 1 := by
      rw [← hcard]
      exact @pow_card_eq_one (ZMod q)ˣ _ _ u
    have huZ : (u : ZMod q) ^ (q - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
    rw [mulChar_pow_apply_unit, ← mulChar_map_pow_of_pos χ (Nat.sub_pos_of_lt hq.one_lt), huZ,
      map_one, MulChar.one_apply u.isUnit]
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

lemma orderOf_pos_of_char {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ : DirichletCharacter ℂ q) : 0 < orderOf χ :=
  Nat.pos_of_dvd_of_pos (orderOf_char_dvd_pred hq χ) (Nat.sub_pos_of_lt hq.one_lt)

lemma two_le_orderOf_of_ne_one {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : 2 ≤ orderOf χ := by
  have hpos : 0 < orderOf χ := orderOf_pos_of_char hq χ
  have hne1 : orderOf χ ≠ 1 := fun h1 => hχ (orderOf_eq_one_iff.mp h1)
  omega

lemma char_pow_eq_self_of_modEq {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q)
    (x : ZMod q) (hx : IsUnit x) {a b : ℕ} (ha : a = 0 ↔ b = 0)
    (hmod : a ≡ b [MOD orderOf χ']) : χ' (x ^ a) = χ' (x ^ b) := by
  by_cases ha0 : a = 0
  · rw [ha0, ha.mp ha0]
  have hb0 : b ≠ 0 := fun h => ha0 (ha.mpr h)
  rw [mulChar_map_pow_of_pos χ' (Nat.pos_of_ne_zero ha0),
    mulChar_map_pow_of_pos χ' (Nat.pos_of_ne_zero hb0)]
  obtain ⟨u, rfl⟩ := hx
  have hx_pow : (χ' (u : ZMod q)) ^ (orderOf χ') = 1 := by
    rw [← mulChar_pow_apply_unit χ' (orderOf χ') u, pow_orderOf_eq_one, MulChar.one_apply u.isUnit]
  rcases Nat.le_total a b with hle | hle
  · rcases (Nat.modEq_iff_dvd' hle).mp hmod with ⟨k, hk⟩
    have hb : b = a + orderOf χ' * k := by omega
    rw [hb, pow_add, pow_mul, hx_pow, one_pow, mul_one]
  · rcases (Nat.modEq_iff_dvd' hle).mp hmod.symm with ⟨k, hk⟩
    have ha_eq : a = b + orderOf χ' * k := by omega
    rw [ha_eq, pow_add, pow_mul, hx_pow, one_pow, mul_one]

theorem reduce_char_and_exp {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {A : Finset (ZMod q)} (_hA : A.Nonempty)
    (e : ZMod q → ℕ) (hnot : ¬ (∀ a ∈ A, orderOf χ ∣ e a)) :
    ∃ (χ' : DirichletCharacter ℂ q) (e'' : ZMod q → ℕ),
      2 ≤ orderOf χ' ∧
      orderOf χ' ∣ q - 1 ∧
      (∀ a ∈ A, e'' a ≤ orderOf χ') ∧
      Nat.gcd (orderOf χ') (A.gcd e'') = 1 ∧
      ¬ (∀ a ∈ A, orderOf χ' ∣ e'' a) ∧
      (∀ x : ZMod q, χ (∏ a ∈ A, (x - a) ^ e a) = χ' (∏ a ∈ A, (x - a) ^ e'' a)) := by
  let d := orderOf χ
  have hd_pos : 0 < d := orderOf_pos_of_char hq χ
  have hd_ge2 : 2 ≤ d := two_le_orderOf_of_ne_one hq hχ
  have hd_dvd_q : d ∣ q - 1 := orderOf_char_dvd_pred hq χ
  let g := Nat.gcd d (A.gcd e)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hd_pos
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left _ _
  have hg_dvd_gcd : g ∣ A.gcd e := Nat.gcd_dvd_right _ _
  let d' := d / g
  have hd_eq : d' * g = d := Nat.div_mul_cancel hg_dvd_d
  let χ' := χ ^ g
  have hord' : orderOf χ' = d' := by
    change orderOf (χ ^ g) = d / g
    rw [orderOf_pow, Nat.gcd_eq_right hg_dvd_d]
  have hge1 : ∃ a₀ ∈ A, ¬ d ∣ e a₀ := by
    push Not at hnot
    exact hnot
  obtain ⟨a₀, ha₀, hna₀⟩ := hge1
  have hg_lt_d : g < d := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hd_pos hg_dvd_d) ?_
    intro heq
    apply hna₀
    rw [← heq]
    exact hg_dvd_gcd.trans (Finset.gcd_dvd ha₀)
  have hd'_ge2 : 2 ≤ d' := by
    have h0 : d' ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd_eq; omega
    have h1 : d' ≠ 1 := fun h1 => by rw [h1, one_mul] at hd_eq; omega
    omega
  have hd'_dvd_q : d' ∣ q - 1 := dvd_trans ⟨g, hd_eq.symm⟩ hd_dvd_q
  let e₁ : ZMod q → ℕ := fun a => e a / g
  have he₁_mul : ∀ a ∈ A, e₁ a * g = e a := fun a ha =>
    Nat.div_mul_cancel (hg_dvd_gcd.trans (Finset.gcd_dvd ha))
  let e'' : ZMod q → ℕ := fun a =>
    if e₁ a = 0 then 0 else if d' ∣ e₁ a then d' else e₁ a % d'
  have he''_le : ∀ a ∈ A, e'' a ≤ d' := by
    intro a _
    dsimp [e'']
    split_ifs with h0 hdvd
    · omega
    · exact le_rfl
    · exact (Nat.mod_lt _ (by omega)).le
  have he''_zero : ∀ a ∈ A, e'' a = 0 ↔ e₁ a = 0 := by
    intro a _
    dsimp [e'']
    split_ifs with h0 hdvd
    · simp [h0]
    · exact ⟨fun h => by omega, fun h => absurd h h0⟩
    · exact ⟨fun hmod0 => absurd (Nat.dvd_of_mod_eq_zero hmod0) hdvd, fun h => absurd h h0⟩
  have he''_mod : ∀ a ∈ A, e'' a ≡ e₁ a [MOD d'] := by
    intro a _
    dsimp [e'']
    split_ifs with h0 hdvd
    · rw [h0]
    · exact (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).trans (Nat.modEq_zero_iff_dvd.mpr hdvd).symm
    · exact Nat.mod_modEq _ _
  have hgcd_one : Nat.gcd d' (A.gcd e'') = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpd' : p ∣ d' := hpg.trans (Nat.gcd_dvd_left _ _)
    have hp_e'' : p ∣ A.gcd e'' := hpg.trans (Nat.gcd_dvd_right _ _)
    have hp_e₁ : ∀ a ∈ A, p ∣ e₁ a := by
      intro a ha
      have hpa : p ∣ e'' a := hp_e''.trans (Finset.gcd_dvd ha)
      dsimp [e''] at hpa
      split_ifs at hpa with h0 hdvd
      · rw [h0]; exact dvd_zero p
      · exact hpd'.trans hdvd
      · rw [← Nat.div_add_mod (e₁ a) d']
        exact Nat.dvd_add (dvd_mul_of_dvd_left hpd' _) hpa
    have hpg_d : p * g ∣ d := by rw [← hd_eq]; exact Nat.mul_dvd_mul_right hpd' g
    have hpg_e : p * g ∣ A.gcd e := by
      rw [Finset.dvd_gcd_iff]
      intro a ha
      rw [← he₁_mul a ha]
      exact Nat.mul_dvd_mul_right (hp_e₁ a ha) g
    have hle : p * g ≤ g := Nat.le_of_dvd hg_pos (Nat.dvd_gcd hpg_d hpg_e)
    have h2 : 2 ≤ p := hp.two_le
    nlinarith
  have hnot'' : ¬ (∀ a ∈ A, orderOf χ' ∣ e'' a) := by
    intro hall
    apply hna₀
    have ha0_div : d' ∣ e'' a₀ := by simpa [hord'] using hall a₀ ha₀
    have hdvd1 : d' ∣ e₁ a₀ := by
      have hm := (he''_mod a₀ ha₀).symm
      rw [Nat.ModEq] at hm
      exact Nat.dvd_of_mod_eq_zero (hm.trans (Nat.mod_eq_zero_of_dvd ha0_div))
    rw [← hd_eq, ← he₁_mul a₀ ha₀]
    exact Nat.mul_dvd_mul_right hdvd1 g
  refine ⟨χ', e'', hord' ▸ hd'_ge2, hord' ▸ hd'_dvd_q, ?_, hord' ▸ hgcd_one, hnot'', ?_⟩
  · intro a ha; rw [hord']; exact he''_le a ha
  · intro x
    have hprod_pow : (∏ a ∈ A, (x - a) ^ e a) = (∏ a ∈ A, (x - a) ^ e₁ a) ^ g := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a ha => by rw [← pow_mul, he₁_mul a ha]
    rw [hprod_pow, mulChar_map_pow_of_pos χ hg_pos, ← mulChar_pow_apply_of_pos χ hg_pos,
      map_prod, map_prod]
    refine Finset.prod_congr rfl fun a ha => ?_
    have : Fact q.Prime := ⟨hq⟩
    by_cases hxa : x - a = 0
    · by_cases he0 : e'' a = 0
      · rw [he0, (he''_zero a ha).mp he0]
      · have he10 : e₁ a ≠ 0 := fun h => he0 ((he''_zero a ha).mpr h)
        rw [hxa, zero_pow he10, zero_pow he0]
    · exact char_pow_eq_self_of_modEq χ' (x - a) (isUnit_iff_ne_zero.mpr hxa)
        (he''_zero a ha).symm (hord' ▸ (he''_mod a ha).symm)

end Reduction

section CosetPartition

lemma sub_dvd_pow_sub_one_nat (q n : ℕ) (hq : 1 ≤ q) : q - 1 ∣ q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq
    have h2 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq
    have hq_eq : q ^ (k + 1) - 1 = q * (q ^ k - 1) + (q - 1) := by
      zify [hq, h1, h2]
      rw [pow_succ']
      ring
    rw [hq_eq, hm]
    exact ⟨q * m + 1, by ring⟩

lemma mulChar_units_sum_eq_zero {G : Type*} [CommGroup G] [Fintype G]
    (ψ : G →* ℂˣ) (hψ : ∃ g₀ : G, ψ g₀ ≠ 1) : ∑ g : G, (ψ g : ℂ) = 0 := by
  obtain ⟨g₀, hg₀⟩ := hψ
  let S : ℂ := ∑ g : G, (ψ g : ℂ)
  have hmul : (ψ g₀ : ℂ) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    simp_rw [← Units.val_mul, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g => rfl
  have hdiff : ((ψ g₀ : ℂ) - 1) * S = 0 := by linear_combination hmul
  have hne0 : (ψ g₀ : ℂ) - 1 ≠ 0 := fun h => hg₀ (Units.ext (sub_eq_zero.mp h))
  exact (mul_eq_zero.mp hdiff).resolve_left hne0

lemma galoisCharSum_le_of_coset_upper {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (hd'2 : 2 ≤ orderOf χ')
    (hd'_dvd : orderOf χ' ∣ q - 1) (A : Finset (ZMod q)) (e'' : ZMod q → ℕ)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcoset : ∀ c : GaloisField q (2 * k), c ^ (orderOf χ') = 1 →
      ((Finset.univ.filter fun x : GaloisField q (2 * k) =>
        (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q (2 * k)) a) ^ e'' a) ≠ 0 ∧
        (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q (2 * k)) a) ^ e'' a) ^
          ((q ^ (2 * k) - 1) / orderOf χ') = c).card : ℝ) ≤
        ((q ^ (2 * k) : ℝ) / (orderOf χ' : ℝ)) + C₀ * (q : ℝ) ^ k) :
    ‖galoisCharSum q (2 * k) χ' A e''‖ ≤
      ((orderOf χ' : ℝ) ^ 2 * C₀ + (orderOf χ' : ℝ) * (A.card : ℝ)) * (q : ℝ) ^ k := by
  let K := GaloisField q (2 * k)
  let Q := q ^ (2 * k)
  let R := q ^ k
  let d' := orderOf χ'
  let N := (Q - 1) / d'
  have hcardK : Fintype.card K = Q := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q (2 * k) (by omega)
  have hcardKu : Fintype.card Kˣ = Q - 1 := by rw [Fintype.card_units, hcardK]
  have hd_dvd_Q : d' ∣ Q - 1 := hd'_dvd.trans (sub_dvd_pow_sub_one_nat q (2 * k) hq.pos)
  have hNd' : N * d' = Q - 1 := Nat.div_mul_cancel hd_dvd_Q
  let m₀ := (q - 1) / d'
  have hm₀d' : m₀ * d' = q - 1 := Nat.div_mul_cancel hd'_dvd
  let N₀ := (Q - 1) / (q - 1)
  have hN₀q : N₀ * (q - 1) = Q - 1 := Nat.div_mul_cancel (sub_dvd_pow_sub_one_nat q (2 * k) hq.pos)
  have hN_eq : N = N₀ * m₀ := by
    have hmul : N * d' = (N₀ * m₀) * d' := by rw [hNd', mul_assoc, hm₀d', hN₀q]
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hnorm_formula : ∀ y : Kˣ,
      (algebraMap (ZMod q) K (Algebra.norm (ZMod q) (y : K))) = (y : K) ^ N₀ := by
    intro y
    have h1 := FiniteField.algebraMap_norm_eq_pow (K := ZMod q) (K' := K) (x := (y : K))
    rw [Nat.card_eq_fintype_card (α := ZMod q), ZMod.card,
      Nat.card_eq_fintype_card (α := K), hcardK] at h1
    exact h1
  let μ : Subgroup Kˣ := MonoidHom.ker (powMonoidHom d' : Kˣ →* Kˣ)
  obtain ⟨gK, hgK⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_gK : orderOf gK = Q - 1 := by
    rw [← hcardKu, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hgK
  have hN_pow_mem : ∀ y : Kˣ, y ^ N ∈ μ := by
    intro y
    change (y ^ N) ^ d' = 1
    rw [← pow_mul, hNd', ← hcardKu]
    exact pow_card_eq_one
  have hsurj_N : ∀ c : μ, ∃ y : Kˣ, y ^ N = (c : Kˣ) := by
    intro ⟨c, hc⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hgK c)
    have hmd : (gK ^ (m * (d' : ℤ)) : Kˣ) = 1 := by rw [zpow_mul, hm]; exact hc
    have hdvd_m : ((Q - 1 : ℕ) : ℤ) ∣ m * (d' : ℤ) := by
      rw [← hord_gK]; exact orderOf_dvd_iff_zpow_eq_one.mpr hmd
    have hNdvd_m : (N : ℤ) ∣ m := by
      rcases hdvd_m with ⟨t, ht⟩
      have hd'0 : (d' : ℤ) ≠ 0 := by positivity
      refine ⟨t, Int.eq_of_mul_eq_mul_right hd'0 ?_⟩
      calc
        m * (d' : ℤ) = ((Q - 1 : ℕ) : ℤ) * t := ht
        _ = (N : ℤ) * (d' : ℤ) * t := by rw [← hNd', Nat.cast_mul]
        _ = (N : ℤ) * t * (d' : ℤ) := by ring
    rcases hNdvd_m with ⟨s, rfl⟩
    refine ⟨gK ^ s, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm s (N : ℤ), hm]
  let normHom : Kˣ →* (ZMod q)ˣ := Units.map (Algebra.norm (ZMod q) : K →* ZMod q)
  have hχ_ker : ∀ y : Kˣ, y ^ N = 1 → (χ'.toUnitHom) (normHom y) = 1 := by
    intro y hyN
    have hu_pow : (normHom y) ^ m₀ = 1 := by
      ext
      apply (algebraMap (ZMod q) K).injective
      simp only [normHom, Units.val_pow_eq_pow_val, Units.coe_map,
        Units.val_one, map_pow, map_one, hnorm_formula, ← pow_mul, ← hN_eq]
      rw [← Units.val_pow_eq_pow_val, hyN, Units.val_one]
    obtain ⟨gZ, hgZ⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have hord_gZ : orderOf gZ = q - 1 := by
      have h1 := orderOf_eq_card_of_forall_mem_zpowers hgZ
      rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hgZ (normHom y))
    have htm : gZ ^ (t * (m₀ : ℤ)) = 1 := by rw [zpow_mul, ht, zpow_natCast]; exact hu_pow
    have hdvd_tm : ((q - 1 : ℕ) : ℤ) ∣ t * (m₀ : ℤ) := by
      rw [← hord_gZ]; exact orderOf_dvd_iff_zpow_eq_one.mpr htm
    have hdvd_t : (d' : ℤ) ∣ t := by
      rcases hdvd_tm with ⟨s, hs⟩
      have hm₀0 : (m₀ : ℤ) ≠ 0 := by
        have : 0 < m₀ := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at hm₀d'; have := hq.two_le; omega
        exact_mod_cast this.ne'
      refine ⟨s, Int.eq_of_mul_eq_mul_right hm₀0 ?_⟩
      calc
        t * (m₀ : ℤ) = ((q - 1 : ℕ) : ℤ) * s := hs
        _ = (d' : ℤ) * (m₀ : ℤ) * s := by rw [← hm₀d', Nat.cast_mul]; ring
        _ = (d' : ℤ) * s * (m₀ : ℤ) := by ring
    rcases hdvd_t with ⟨s, rfl⟩
    rw [← ht]
    have hpow_gZ : (χ'.toUnitHom gZ) ^ d' = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one]
      rw [← mulChar_pow_apply_unit χ' d' gZ, pow_orderOf_eq_one, MulChar.one_apply gZ.isUnit]
    rw [zpow_mul, map_zpow, zpow_natCast, map_pow, hpow_gZ, one_zpow]
  let ψ_fun : μ → ℂˣ := fun c => (χ'.toUnitHom) (normHom (Classical.choose (hsurj_N c)))
  have hψ_well : ∀ (c : μ) (y : Kˣ), y ^ N = (c : Kˣ) →
      (χ'.toUnitHom) (normHom y) = ψ_fun c := by
    intro c y hy
    let y₀ := Classical.choose (hsurj_N c)
    have hy₀ : y₀ ^ N = (c : Kˣ) := Classical.choose_spec (hsurj_N c)
    have hqN : (y * y₀⁻¹) ^ N = 1 := by rw [mul_pow, hy, inv_pow, hy₀, mul_inv_cancel]
    have h1 := hχ_ker (y * y₀⁻¹) hqN
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h1
    exact h1
  let ψ : μ →* ℂˣ :=
    { toFun := ψ_fun
      map_one' := (hψ_well 1 1 (by simp)).symm.trans (by simp)
      map_mul' := fun c₁ c₂ => by
        let y₁ := Classical.choose (hsurj_N c₁)
        let y₂ := Classical.choose (hsurj_N c₂)
        have hy₁ : y₁ ^ N = (c₁ : Kˣ) := Classical.choose_spec (hsurj_N c₁)
        have hy₂ : y₂ ^ N = (c₂ : Kˣ) := Classical.choose_spec (hsurj_N c₂)
        have hm := hψ_well (c₁ * c₂) (y₁ * y₂) (by rw [mul_pow, hy₁, hy₂]; rfl)
        rw [← hm, map_mul, map_mul] }
  have hψ_nontriv : ∃ c₀ : μ, ψ c₀ ≠ 1 := by
    have hχ'_ne1 : χ' ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hd'2; omega
    have hu_ne : ∃ u : (ZMod q)ˣ, χ' (u : ZMod q) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hχ'_ne1
      ext u
      rw [hall u, MulChar.one_apply u.isUnit]
    obtain ⟨u, hu⟩ := hu_ne
    obtain ⟨y, hy⟩ := FiniteField.unitsMap_norm_surjective (ZMod q) K u
    refine ⟨⟨y ^ N, hN_pow_mem y⟩, ?_⟩
    change ψ_fun ⟨y ^ N, hN_pow_mem y⟩ ≠ 1
    rw [← hψ_well ⟨y ^ N, hN_pow_mem y⟩ y rfl]
    intro h1
    apply hu
    have h1' := congrArg Units.val h1
    simp only [MulChar.coe_toUnitHom, Units.val_one] at h1'
    have hy' : Algebra.norm (ZMod q) (y : K) = (u : ZMod q) := by
      simpa [normHom] using congrArg Units.val hy
    rwa [← hy']
  have hsum_ψ : ∑ c : μ, (ψ c : ℂ) = 0 := mulChar_units_sum_eq_zero ψ hψ_nontriv
  have hcard_μ : Fintype.card μ = d' := by
    have hle : Fintype.card μ ≤ d' := by
      have hinj : Function.Injective (fun c : μ => (c.1 : K)) := fun a b hab =>
        Subtype.ext (Units.ext hab)
      have hne0 : (X ^ d' - C (1 : K) : K[X]) ≠ 0 :=
        X_pow_sub_C_ne_zero (lt_of_lt_of_le (by norm_num) hd'2) (1 : K)
      have hmem : ∀ c : μ, (c.1 : K) ∈ (X ^ d' - C (1 : K) : K[X]).roots := by
        intro c
        rw [mem_roots hne0]
        have hc0 : (c : Kˣ) ^ d' = 1 := c.2
        have hc : (c.1 : K) ^ d' = 1 := by rw [← Units.val_pow_eq_pow_val, hc0, Units.val_one]
        simp [hc]
      have hcard_r := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset μ))
        (t := (X ^ d' - C (1 : K) : K[X]).roots.toFinset)
        (fun c : μ => (c.1 : K))
        (fun c _ => Multiset.mem_toFinset.mpr (hmem c)) (fun a _ b _ h => hinj h)
      have hroots_le : (X ^ d' - C (1 : K) : K[X]).roots.toFinset.card ≤ d' :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C]))
      simpa using hcard_r.trans hroots_le
    have hge : d' ≤ Fintype.card μ := by
      let z₀ : Kˣ := gK ^ N
      have hz₀ : z₀ ∈ μ := hN_pow_mem gK
      have hord_z₀ : orderOf z₀ = d' := by
        dsimp [z₀]
        rw [orderOf_pow, hord_gK, ← hNd', Nat.gcd_eq_right (dvd_mul_right N d')]
        have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at hNd'
          have : 1 < q ^ (2 * k) := Nat.one_lt_pow (by omega) hq.one_lt
          omega
        rw [Nat.mul_div_cancel_left _ hN_pos]
      have hinj_z : Function.Injective (fun i : Fin d' => (⟨z₀ ^ (i : ℕ), pow_mem hz₀ _⟩ : μ)) := by
        intro i j hij
        have hij' : z₀ ^ (i : ℕ) = z₀ ^ (j : ℕ) := congrArg Subtype.val hij
        exact Fin.ext ((pow_injOn_Iio_orderOf (x := z₀)) (by simp [hord_z₀])
          (by simp [hord_z₀]) hij')
      simpa using Fintype.card_le_of_injective _ hinj_z
    exact le_antisymm hle hge
  let fval : K → K := fun x => ∏ a ∈ A, (x - algebraMap (ZMod q) K a) ^ e'' a
  let Sset : K → Finset K := fun c =>
    Finset.univ.filter fun x : K => fval x ≠ 0 ∧ (fval x) ^ N = c
  have hsum_gal : galoisCharSum q (2 * k) χ' A e'' =
      ∑ c : μ, (ψ c : ℂ) * ((Sset (c.1 : K)).card : ℂ) := by
    unfold galoisCharSum
    have hnz : ∀ x : K, fval x = 0 → χ' (Algebra.norm (ZMod q) (fval x)) = 0 := by
      intro x hx
      rw [hx, Algebra.norm_zero]
      exact MulChar.map_nonunit _ not_isUnit_zero
    have hdecomp : (∑ x : K, χ' (Algebra.norm (ZMod q) (fval x))) =
        ∑ c : μ, ∑ x ∈ Sset (c.1 : K), χ' (Algebra.norm (ZMod q) (fval x)) := by
      rw [← Finset.sum_filter_ne_zero]
      have hpart : (Finset.univ.filter fun x : K => χ' (Algebra.norm (ZMod q) (fval x)) ≠ 0) ⊆
          Finset.univ.biUnion (fun c : μ => Sset (c.1 : K)) := by
        intro x hx
        have hfx : fval x ≠ 0 := fun h0 => (Finset.mem_filter.mp hx).2 (hnz x h0)
        let fxu : Kˣ := Units.mk0 (fval x) hfx
        exact Finset.mem_biUnion.mpr ⟨⟨fxu ^ N, hN_pow_mem fxu⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx, rfl⟩⟩
      rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne (Subtype.ext (Units.ext (by
          rw [← (Finset.mem_filter.mp h1).2.2, ← (Finset.mem_filter.mp h2).2.2]))))]
      refine Finset.sum_subset_zero_on_sdiff hpart (fun x hx => ?_) (fun _ _ => rfl)
      rw [Finset.mem_sdiff, Finset.mem_filter] at hx
      by_contra hne
      exact hx.2 ⟨Finset.mem_univ x, hne⟩
    rw [hdecomp]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst : ∀ x ∈ Sset (c.1 : K), χ' (Algebra.norm (ZMod q) (fval x)) = (ψ c : ℂ) := by
      intro x hx
      have hfx : fval x ≠ 0 := (Finset.mem_filter.mp hx).2.1
      let y : Kˣ := Units.mk0 (fval x) hfx
      have hyN : y ^ N = (c : Kˣ) := Units.ext (Finset.mem_filter.mp hx).2.2
      have hψeq := hψ_well c y hyN
      have hLHS : χ' (Algebra.norm (ZMod q) (fval x)) = ((χ'.toUnitHom (normHom y) : ℂˣ) : ℂ) := by
        simp [normHom, y]
      rw [hLHS, hψeq]
      rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_card_lb : (Q : ℝ) - (A.card : ℝ) ≤ ∑ c : μ, ((Sset (c.1 : K)).card : ℝ) := by
    have hzero_sub : (Finset.univ.filter fun x : K => fval x = 0) ⊆
        A.image (algebraMap (ZMod q) K) := by
      intro x hx
      have h0 : fval x = 0 := (Finset.mem_filter.mp hx).2
      dsimp [fval] at h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨a, ha, hpow0⟩ := h0
      exact Finset.mem_image.mpr ⟨a, ha, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)).symm⟩
    have hzero_le : (Finset.univ.filter fun x : K => fval x = 0).card ≤ A.card :=
      (Finset.card_le_card hzero_sub).trans Finset.card_image_le
    have hnz_eq : (Finset.univ.filter fun x : K => fval x ≠ 0) =
        Finset.univ.biUnion (fun c : μ => Sset (c.1 : K)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Sset]
      constructor
      · intro hfx
        exact ⟨⟨(Units.mk0 (fval x) hfx) ^ N, hN_pow_mem _⟩, hfx, by simp⟩
      · rintro ⟨_, hfx, _⟩
        exact hfx
    have hnz_card : (Finset.univ.filter fun x : K => fval x ≠ 0).card =
        ∑ c : μ, (Sset (c.1 : K)).card := by
      rw [hnz_eq, Finset.card_biUnion]
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne (Subtype.ext (Units.ext ((Finset.mem_filter.mp h1).2.2.symm.trans
          (Finset.mem_filter.mp h2).2.2)))
    have hadd : (Finset.univ.filter fun x : K => fval x ≠ 0).card +
        (Finset.univ.filter fun x : K => fval x = 0).card = Q := by
      rw [← hcardK]
      simpa [← Finset.card_univ] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (p := fun x : K => fval x ≠ 0)
    have hQ_le : Q ≤ ∑ c : μ, (Sset (c.1 : K)).card + A.card := by omega
    have hQ_leR : (Q : ℝ) ≤ ∑ c : μ, ((Sset (c.1 : K)).card : ℝ) + (A.card : ℝ) := by
      exact_mod_cast hQ_le
    linarith
  let u : μ → ℝ := fun c => (Q : ℝ) / (d' : ℝ) - ((Sset (c.1 : K)).card : ℝ)
  have hd'_posR : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
  have hsum_u : ∑ c : μ, u c ≤ (A.card : ℝ) := by
    have h1 : ∑ _c : μ, (Q : ℝ) / (d' : ℝ) = (Q : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, hcard_μ, nsmul_eq_mul, mul_div_cancel₀ _ hd'_posR.ne']
    have h2 : ∑ c : μ, u c = (Q : ℝ) - ∑ c : μ, ((Sset (c.1 : K)).card : ℝ) := by
      dsimp [u]; rw [Finset.sum_sub_distrib, h1]
    linarith
  have hu_lb : ∀ c : μ, -(C₀ * (R : ℝ)) ≤ u c := by
    intro c
    have hc0 : (c : Kˣ) ^ d' = 1 := c.2
    have hc_pow : (c.1 : K) ^ d' = 1 := by rw [← Units.val_pow_eq_pow_val, hc0, Units.val_one]
    have hbd := hcoset (c.1 : K) hc_pow
    have hbd' : ((Sset (c.1 : K)).card : ℝ) ≤ (Q : ℝ) / (d' : ℝ) + C₀ * (R : ℝ) := by
      dsimp only [Sset, fval, N, Q, R, d']
      push_cast at hbd ⊢
      exact hbd
    dsimp [u]
    linarith
  have hu_abs : ∀ c₀ : μ, |u c₀| ≤ (d' : ℝ) * C₀ * (R : ℝ) + (A.card : ℝ) := by
    intro c₀
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg A.card
    have hCR0 : 0 ≤ C₀ * (R : ℝ) := mul_nonneg hC₀ hR0
    have hd1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (by omega : 1 ≤ d')
    have hu_ub : u c₀ ≤ (A.card : ℝ) + ((d' : ℝ) - 1) * (C₀ * (R : ℝ)) := by
      have hsplit : ∑ c : μ, u c = u c₀ + ∑ c ∈ Finset.univ.erase c₀, u c := by
        rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ c₀)]
      have hcard_er : ((Finset.univ.erase c₀ : Finset μ).card : ℝ) = (d' : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, hcard_μ,
          Nat.cast_sub (by omega : 1 ≤ d'), Nat.cast_one]
      have herase_lb : -(((d' : ℝ) - 1) * (C₀ * (R : ℝ))) ≤
          ∑ c ∈ Finset.univ.erase c₀, u c := by
        have hle := Finset.sum_le_sum (s := Finset.univ.erase c₀) fun c _ => hu_lb c
        rw [Finset.sum_const, nsmul_eq_mul, hcard_er, mul_neg] at hle
        exact hle
      linarith
    rw [abs_le]
    have hCR_le : C₀ * (R : ℝ) ≤ (d' : ℝ) * C₀ * (R : ℝ) := by nlinarith
    have hCR1_le : ((d' : ℝ) - 1) * (C₀ * (R : ℝ)) ≤ (d' : ℝ) * C₀ * (R : ℝ) := by nlinarith
    constructor <;> linarith [hu_lb c₀]
  have hnorm_ψ : ∀ c : μ, ‖(ψ c : ℂ)‖ = 1 := by
    intro c
    have hc : c ^ d' = 1 := Subtype.ext c.2
    have h1 : (ψ c) ^ d' = 1 := by rw [← map_pow, hc, map_one]
    have hc_pow : (ψ c : ℂ) ^ d' = 1 := by
      calc
        (ψ c : ℂ) ^ d' = (((ψ c ^ d' : ℂˣ) : ℂ)) := (Units.val_pow_eq_pow_val _ _).symm
        _ = ((1 : ℂˣ) : ℂ) := by rw [h1]
        _ = 1 := Units.val_one
    have hnp : ‖(ψ c : ℂ)‖ ^ d' = 1 := by rw [← norm_pow, hc_pow, norm_one]
    have hnn : 0 ≤ ‖(ψ c : ℂ)‖ := norm_nonneg _
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have : ‖(ψ c : ℂ)‖ ^ d' < 1 := pow_lt_one₀ hnn hlt (by omega); linarith
    · have : 1 < ‖(ψ c : ℂ)‖ ^ d' := one_lt_pow₀ hgt (by omega); linarith
  have hdiff : galoisCharSum q (2 * k) χ' A e'' =
      ∑ c : μ, (ψ c : ℂ) * (((-u c : ℝ) : ℂ)) := by
    rw [hsum_gal]
    have hsub0 : (∑ c : μ, (ψ c : ℂ) * ((Sset (c.1 : K)).card : ℂ)) -
        (((Q : ℝ) / (d' : ℝ) : ℝ) : ℂ) * ∑ c : μ, (ψ c : ℂ) =
        ∑ c : μ, (ψ c : ℂ) * ((Sset (c.1 : K)).card : ℂ) := by
      rw [hsum_ψ, mul_zero, sub_zero]
    rw [← hsub0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp [u]; push_cast; ring
  rw [hdiff]
  have hnorm_le : ‖∑ c : μ, (ψ c : ℂ) * (((-u c : ℝ) : ℂ))‖ ≤
      ∑ _c : μ, ((d' : ℝ) * C₀ * (R : ℝ) + (A.card : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul, hnorm_ψ c, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hu_abs c
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.one_le_pow k q hq.pos
  calc
    ‖∑ c : μ, (ψ c : ℂ) * (((-u c : ℝ) : ℂ))‖
      ≤ ∑ _c : μ, ((d' : ℝ) * C₀ * (R : ℝ) + (A.card : ℝ)) := hnorm_le
    _ = (d' : ℝ) * ((d' : ℝ) * C₀ * (R : ℝ) + (A.card : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_μ, nsmul_eq_mul]
    _ = (d' : ℝ) ^ 2 * C₀ * (R : ℝ) + (d' : ℝ) * (A.card : ℝ) * 1 := by ring
    _ ≤ (d' : ℝ) ^ 2 * C₀ * (R : ℝ) + (d' : ℝ) * (A.card : ℝ) * (R : ℝ) := by gcongr
    _ = ((orderOf χ' : ℝ) ^ 2 * C₀ + (orderOf χ' : ℝ) * (A.card : ℝ)) * (q : ℝ) ^ k := by
        dsimp [d', R]; push_cast; ring

end CosetPartition

section HasseDerivBinomial

lemma choose_mul_pow_eq_zero {K : Type*} [Field K] (q : ℕ) [Fact q.Prime] [CharP K q]
    {Q j b : ℕ} (hQ : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m) (hb0 : 0 < b) (hbQ : b < Q) :
    (((j * Q).choose b : ℕ) : K) = 0 := by
  obtain ⟨m, _, rfl⟩ := hQ
  have hpow : (X + 1 : K[X]) ^ (j * q ^ m) = (X ^ (q ^ m) + 1 : K[X]) ^ j := by
    rw [mul_comm j (q ^ m), pow_mul, add_pow_char_pow, one_pow]
  have hLHS : ((X + 1 : K[X]) ^ (j * q ^ m)).coeff b = (((j * q ^ m).choose b : ℕ) : K) := by
    rw [add_pow]
    simp only [one_pow, mul_one, ← C_eq_natCast]
    rw [coeff_finset_sum', Finset.sum_eq_single b]
    · simp
    · intro r _ hrb
      rw [mul_comm, coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h => absurd h hrb.symm
    · intro hb_mem
      have hgt : j * q ^ m < b := by rw [Finset.mem_range] at hb_mem; omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
  have hRHS : ((X ^ (q ^ m) + 1 : K[X]) ^ j).coeff b = 0 := by
    rw [add_pow]
    simp only [one_pow, mul_one, ← pow_mul, ← C_eq_natCast]
    rw [coeff_finset_sum']
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [mul_comm ((X : K[X]) ^ (q ^ m * r)), coeff_C_mul, coeff_X_pow]
    have hne : b ≠ q ^ m * r := by
      intro heq
      rcases eq_or_ne r 0 with rfl | hr
      · simp at heq; omega
      · have hle : q ^ m ≤ q ^ m * r := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr); omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero]
  rw [← hLHS, hpow, hRHS]

lemma hasseDeriv_X_pow_mul_Q {K : Type*} [Field K] (q : ℕ) [Fact q.Prime] [CharP K q]
    {Q j b : ℕ} (hQ : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m) (hbQ : b < Q) :
    hasseDeriv b ((X : K[X]) ^ (j * Q)) = if b = 0 then X ^ (j * Q) else 0 := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hb0]
    have hmon : (X : K[X]) ^ (j * Q) = monomial (j * Q) 1 := by simp [monomial_one_right_eq_X_pow]
    rw [hmon, hasseDeriv_monomial]
    simp [choose_mul_pow_eq_zero q hQ (Nat.pos_of_ne_zero hb0) hbQ]

def taylorPoly {K : Type*} [Field K] (p : K[X]) : (K[X])[X] :=
  ∑ m ∈ Finset.range (p.natDegree + 1), C (hasseDeriv m p) * X ^ m

lemma coeff_taylorPoly {K : Type*} [Field K] (p : K[X]) (m : ℕ) :
    (taylorPoly p).coeff m = hasseDeriv m p := by
  unfold taylorPoly
  rw [coeff_finset_sum']
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [hkm.symm]
    · intro hm_mem; exact absurd (Finset.mem_range.mpr hm) hm_mem
  · have hgt : p.natDegree < m := by omega
    rw [hasseDeriv_eq_zero_of_lt_natDegree p m hgt]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < p.natDegree + 1 := Finset.mem_range.mp hk
    have hkm : m ≠ k := by omega
    simp [hkm]

lemma taylorPoly_mul {K : Type*} [Field K] (p q : K[X]) :
    taylorPoly (p * q) = taylorPoly p * taylorPoly q := by
  ext m
  rw [coeff_taylorPoly, hasseDeriv_mul (k := m) p q, Polynomial.coeff_mul]
  simp only [coeff_taylorPoly]

lemma taylorPoly_one {K : Type*} [Field K] : taylorPoly (1 : K[X]) = 1 := by
  ext m
  rw [coeff_taylorPoly]
  cases m with
  | zero => simp
  | succ m =>
    rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp), coeff_one]
    simp

lemma taylorPoly_pow {K : Type*} [Field K] (f : K[X]) (n : ℕ) :
    taylorPoly (f ^ n) = (taylorPoly f) ^ n := by
  induction n with
  | zero => simp [taylorPoly_one]
  | succ n ih => rw [pow_succ, pow_succ, taylorPoly_mul, ih]

def taylorRemainder {K : Type*} [Field K] (f : K[X]) : (K[X])[X] :=
  ∑ m ∈ Finset.range f.natDegree, C (hasseDeriv (m + 1) f) * X ^ m

lemma taylorPoly_eq_C_add_X_mul {K : Type*} [Field K] (f : K[X]) :
    taylorPoly f = C f + X * taylorRemainder f := by
  unfold taylorPoly taylorRemainder
  rw [Finset.sum_range_succ', hasseDeriv_zero, pow_zero, mul_one, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_succ']
  ring

lemma coeff_taylorRemainder_natDegree_le {K : Type*} [Field K] (f : K[X]) (m : ℕ) :
    ((taylorRemainder f).coeff m).natDegree ≤ f.natDegree := by
  unfold taylorRemainder
  rw [coeff_finset_sum']
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ => ?_⟩
  dsimp only [Function.comp_def]
  rw [coeff_C_mul_X_pow]
  by_cases hkm : m = k
  · subst hkm; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    exact (natDegree_hasseDeriv_le f (m + 1)).trans (Nat.sub_le _ _)
  · rw [ite_eq_right_iff.mpr fun h => absurd h hkm, natDegree_zero]
    exact Nat.zero_le _

lemma coeff_pow_natDegree_le {K : Type*} [Field K] {U : (K[X])[X]} {E : ℕ}
    (hU : ∀ m : ℕ, (U.coeff m).natDegree ≤ E) (t s : ℕ) :
    ((U ^ t).coeff s).natDegree ≤ t * E := by
  induction t generalizing s with
  | zero =>
    rw [pow_zero, ← C_1, coeff_C]
    split_ifs <;> simp
  | succ t ih =>
    rw [pow_succ, coeff_mul]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun ij _ => ?_⟩
    calc
      ((U ^ t).coeff ij.1 * U.coeff ij.2).natDegree
        ≤ ((U ^ t).coeff ij.1).natDegree + (U.coeff ij.2).natDegree := natDegree_mul_le
      _ ≤ t * E + E := Nat.add_le_add (ih ij.1) (hU ij.2)
      _ = (t + 1) * E := by ring

def hPow {K : Type*} [Field K] (i b N : ℕ) (f : K[X]) : K[X] :=
  if i = 0 then (if b = 0 then 1 else 0)
  else ∑ t ∈ Finset.range (b + 1),
    C (((i * N).choose t : ℕ) : K) * f ^ (b - t) * ((taylorRemainder f) ^ t).coeff (b - t)

lemma natDegree_hPow_le {K : Type*} [Field K] (i b N : ℕ) (f : K[X]) :
    (hPow i b N f).natDegree ≤ b * f.natDegree := by
  unfold hPow
  split_ifs with hi hb
  · simp
  · simp
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun t ht => ?_⟩
    have ht_le : t ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hU := coeff_taylorRemainder_natDegree_le f
    calc
      (C (((i * N).choose t : ℕ) : K) * f ^ (b - t) * ((taylorRemainder f) ^ t).coeff (b - t)).natDegree
        ≤ (C (((i * N).choose t : ℕ) : K) * f ^ (b - t)).natDegree +
            (((taylorRemainder f) ^ t).coeff (b - t)).natDegree := natDegree_mul_le
      _ ≤ ((C (((i * N).choose t : ℕ) : K)).natDegree + (f ^ (b - t)).natDegree) +
            t * f.natDegree :=
          Nat.add_le_add natDegree_mul_le (coeff_pow_natDegree_le hU t (b - t))
      _ ≤ (0 + (b - t) * f.natDegree) + t * f.natDegree := by
          gcongr
          · simp
          · exact natDegree_pow_le
      _ = b * f.natDegree := by rw [zero_add, ← add_mul, Nat.sub_add_cancel ht_le]

lemma pow_mul_hasseDeriv_pow {K : Type*} [Field K] (i b N : ℕ) (f : K[X]) (hb : b ≤ N) :
    f ^ b * hasseDeriv b (f ^ (i * N)) = hPow i b N f * f ^ (i * N) := by
  by_cases hi : i = 0
  · subst hi
    simp only [zero_mul, pow_zero, hPow, ite_true]
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp only [hb0, ite_false, zero_mul]
      rw [hasseDeriv_eq_zero_of_lt_natDegree 1 b (by simp; omega), mul_zero]
  · have hb_le : b ≤ i * N := hb.trans (Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hi))
    have hrew : hasseDeriv b (f ^ (i * N)) =
        ((X * taylorRemainder f + C f) ^ (i * N)).coeff b := by
      rw [add_comm, ← taylorPoly_eq_C_add_X_mul, ← taylorPoly_pow, coeff_taylorPoly]
    rw [hrew, add_pow, coeff_finset_sum']
    have hterm : ∀ t ∈ Finset.range (i * N + 1),
        ((X * taylorRemainder f) ^ t * (C f) ^ (i * N - t) *
          (((i * N).choose t : ℕ) : (K[X])[X])).coeff b =
        if t ≤ b then C (((i * N).choose t : ℕ) : K) * f ^ (i * N - t) *
          ((taylorRemainder f) ^ t).coeff (b - t) else 0 := by
      intro t _
      have hprod : (X * taylorRemainder f) ^ t * (C f) ^ (i * N - t) *
            (((i * N).choose t : ℕ) : (K[X])[X]) =
          C (C (((i * N).choose t : ℕ) : K) * f ^ (i * N - t)) *
            (X ^ t * (taylorRemainder f) ^ t) := by
        rw [← C_pow, ← C_eq_natCast, ← C_eq_natCast, map_natCast, C_mul, mul_pow]; ring
      rw [hprod, coeff_C_mul]
      split_ifs with htb
      · have hb_sub : ((X ^ t * (taylorRemainder f) ^ t : (K[X])[X])).coeff b =
            ((taylorRemainder f) ^ t).coeff (b - t) := by
          rw [mul_comm, coeff_mul_X_pow']; simp [htb]
        rw [hb_sub]
      · have hz : ((X ^ t * (taylorRemainder f) ^ t : (K[X])[X])).coeff b = 0 := by
          rw [mul_comm, coeff_mul_X_pow']; simp [htb]
        rw [hz, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hflt : (Finset.range (i * N + 1)).filter (fun t => t ≤ b) = Finset.range (b + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt, Finset.mul_sum]
    have hpow_unfold : hPow i b N f * f ^ (i * N) =
        ∑ t ∈ Finset.range (b + 1),
          C (((i * N).choose t : ℕ) : K) * f ^ (b - t) *
            ((taylorRemainder f) ^ t).coeff (b - t) * f ^ (i * N) := by
      simp [hPow, hi, Finset.sum_mul]
    rw [hpow_unfold]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_le : t ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hexp : b + (i * N - t) = (b - t) + i * N := by omega
    calc
      f ^ b * (C (((i * N).choose t : ℕ) : K) * f ^ (i * N - t) *
          ((taylorRemainder f) ^ t).coeff (b - t))
        = C (((i * N).choose t : ℕ) : K) * (f ^ b * f ^ (i * N - t)) *
            ((taylorRemainder f) ^ t).coeff (b - t) := by ring
      _ = C (((i * N).choose t : ℕ) : K) * f ^ (b + (i * N - t)) *
            ((taylorRemainder f) ^ t).coeff (b - t) := by rw [← pow_add]
      _ = C (((i * N).choose t : ℕ) : K) * f ^ ((b - t) + i * N) *
            ((taylorRemainder f) ^ t).coeff (b - t) := by rw [hexp]
      _ = C (((i * N).choose t : ℕ) : K) * f ^ (b - t) *
            ((taylorRemainder f) ^ t).coeff (b - t) * f ^ (i * N) := by
          rw [pow_add]; ring

end HasseDerivBinomial

section StepanovAuxiliary

def polyOfVec {K : Type*} [CommRing K] (D : ℕ) (v : Fin D → K) : K[X] :=
  ∑ t : Fin D, C (v t) * X ^ (t : ℕ)

lemma polyOfVec_natDegree_lt {K : Type*} [CommRing K] {D : ℕ} (hD : 0 < D)
    (v : Fin D → K) : (polyOfVec D v).natDegree < D := by
  unfold polyOfVec
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  exact ⟨hD, fun t _ => (natDegree_C_mul_X_pow_le (v t) (t : ℕ)).trans_lt t.2⟩

lemma coeff_polyOfVec {K : Type*} [CommRing K] (D : ℕ) (v : Fin D → K) (t : Fin D) :
    (polyOfVec D v).coeff (t : ℕ) = v t := by
  unfold polyOfVec
  rw [coeff_finset_sum', Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    have hne : (t : ℕ) ≠ (s : ℕ) := fun h => hst (Fin.ext h.symm)
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
  · intro ht; exact absurd (Finset.mem_univ t) ht

lemma polyOfVec_add {K : Type*} [CommRing K] (D : ℕ) (v w : Fin D → K) :
    polyOfVec D (v + w) = polyOfVec D v + polyOfVec D w := by
  simp [polyOfVec, map_add, add_mul, Finset.sum_add_distrib]

lemma polyOfVec_smul {K : Type*} [CommRing K] (D : ℕ) (a : K) (v : Fin D → K) :
    polyOfVec D (a • v) = C a * polyOfVec D v := by
  simp only [polyOfVec, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

def stepanovPhi {K : Type*} [CommRing K] (d' J Q N : ℕ) (f : K[X])
    (g : Fin d' → Fin J → K[X]) : K[X] :=
  ∑ i : Fin d', ∑ j : Fin J, g i j * f ^ ((i : ℕ) * N) * X ^ ((j : ℕ) * Q)

def stepanovP {K : Type*} [Field K] (d' J N : ℕ) (f : K[X]) (c : K) (k : ℕ)
    (g : Fin d' → Fin J → K[X]) : K[X] :=
  ∑ i : Fin d', ∑ j : Fin J,
    C (c ^ (i : ℕ)) *
      (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f) * X ^ (j : ℕ)

lemma natDegree_stepanovP_lt {K : Type*} [Field K] {d' J N D_g k : ℕ}
    (hD_g : 0 < D_g) (hJ : 0 < J) (f : K[X]) (c : K)
    (g : Fin d' → Fin J → K[X]) (hg_deg : ∀ i j, (g i j).natDegree < D_g) :
    (stepanovP d' J N f c k g).natDegree < D_g + k * f.natDegree + J := by
  unfold stepanovP
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨by omega, fun i _ => ?_⟩
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨by omega, fun j _ => ?_⟩
  have hinner : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f).natDegree ≤
      (D_g - 1) + k * f.natDegree := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun ab hab => ?_⟩
    have hab_eq : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have h1 : (hasseDeriv ab.1 (g i j)).natDegree ≤ (g i j).natDegree :=
      (natDegree_hasseDeriv_le (g i j) ab.1).trans (Nat.sub_le _ _)
    have h1' : (hasseDeriv ab.1 (g i j)).natDegree ≤ D_g - 1 := by
      have := hg_deg i j; omega
    have h2 : (f ^ ab.1).natDegree ≤ ab.1 * f.natDegree := natDegree_pow_le
    have h3 : (hPow i.1 ab.2 N f).natDegree ≤ ab.2 * f.natDegree :=
      natDegree_hPow_le i.1 ab.2 N f
    calc
      (hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f).natDegree
        ≤ (hasseDeriv ab.1 (g i j) * f ^ ab.1).natDegree +
            (hPow i.1 ab.2 N f).natDegree := natDegree_mul_le
      _ ≤ (hasseDeriv ab.1 (g i j)).natDegree + (f ^ ab.1).natDegree +
            (hPow i.1 ab.2 N f).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ (D_g - 1) + ab.1 * f.natDegree + ab.2 * f.natDegree := by gcongr
      _ = (D_g - 1) + (ab.1 + ab.2) * f.natDegree := by ring
      _ = (D_g - 1) + k * f.natDegree := by rw [hab_eq]
  have hC : (C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f)).natDegree ≤
      (D_g - 1) + k * f.natDegree :=
    (natDegree_mul_le.trans (by simp [natDegree_C])).trans hinner
  have hj : ((X : K[X]) ^ (j : ℕ)).natDegree ≤ J - 1 := by
    refine (natDegree_X_pow_le (j : ℕ)).trans ?_
    have := j.2; omega
  calc
    (C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        hasseDeriv ab.1 (g i j) * f ^ ab.1 * hPow i.1 ab.2 N f) * X ^ (j : ℕ)).natDegree
      ≤ (C (c ^ (i : ℕ)) * _).natDegree + ((X : K[X]) ^ (j : ℕ)).natDegree := natDegree_mul_le
    _ ≤ ((D_g - 1) + k * f.natDegree) + (J - 1) := Nat.add_le_add hC hj
    _ < D_g + k * f.natDegree + J := by omega

lemma stepanovP_eval_eq {K : Type*} [Field K] (q : ℕ) [Fact q.Prime] [CharP K q]
    {d' J Q N k : ℕ} (hQ : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m) (hkQ : k < Q) (hkN : k ≤ N)
    (f : K[X]) (c : K) (g : Fin d' → Fin J → K[X])
    {x : K} (hxQ : x ^ Q = x) (hfc : (f.eval x) ^ N = c) :
    (f.eval x) ^ k * (hasseDeriv k (stepanovPhi d' J Q N f g)).eval x =
      (stepanovP d' J N f c k g).eval x := by
  unfold stepanovPhi stepanovP
  rw [map_sum (hasseDeriv k), eval_finset_sum', Finset.mul_sum]
  conv_rhs => rw [eval_finset_sum']
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d')) = Finset.univ) fun i _ => ?_
  rw [map_sum (hasseDeriv k), eval_finset_sum', Finset.mul_sum]
  conv_rhs => rw [eval_finset_sum']
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin J)) = Finset.univ) fun j _ => ?_
  rw [hasseDeriv_mul]
  have hQ_terms : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      hasseDeriv ab.1 (g i j * f ^ ((i : ℕ) * N)) * hasseDeriv ab.2 (X ^ ((j : ℕ) * Q)) =
      hasseDeriv k (g i j * f ^ ((i : ℕ) * N)) * X ^ ((j : ℕ) * Q) := by
    rw [Finset.sum_eq_single (k, 0)]
    · have h0 : hasseDeriv 0 ((X : K[X]) ^ ((j : ℕ) * Q)) = X ^ ((j : ℕ) * Q) := by simp
      rw [h0]
    · intro ab hab hne
      have hab_eq : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb0 : ab.2 ≠ 0 := by intro h0; apply hne; ext <;> dsimp <;> omega
      rw [hasseDeriv_X_pow_mul_Q q hQ (by omega : ab.2 < Q)]
      simp [hb0]
    · intro hmem; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)) hmem
  rw [hQ_terms, eval_mul, eval_pow, eval_X, mul_comm (j : ℕ) Q, pow_mul x Q (j : ℕ), hxQ]
  rw [hasseDeriv_mul]
  have hsum_eval : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      (f.eval x) ^ k * ((hasseDeriv ab.1 (g i j)).eval x *
        (hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x) =
      c ^ (i : ℕ) * ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        (hasseDeriv ab.1 (g i j)).eval x * (f.eval x) ^ ab.1 * (hPow i.1 ab.2 N f).eval x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hid := congrArg (eval x) (pow_mul_hasseDeriv_pow i.1 ab.2 N f (by omega))
    simp only [eval_mul, eval_pow] at hid
    have hfc_i : (f.eval x) ^ ((i : ℕ) * N) = c ^ (i : ℕ) := by rw [mul_comm, pow_mul, hfc]
    calc
      (f.eval x) ^ k * ((hasseDeriv ab.1 (g i j)).eval x *
          (hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x)
        = (hasseDeriv ab.1 (g i j)).eval x * (f.eval x) ^ ab.1 *
            ((f.eval x) ^ ab.2 * (hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x) := by
            rw [← hab_eq, pow_add]; ring
      _ = (hasseDeriv ab.1 (g i j)).eval x * (f.eval x) ^ ab.1 *
            ((hPow i.1 ab.2 N f).eval x * (f.eval x) ^ ((i : ℕ) * N)) := by rw [hid]
      _ = c ^ (i : ℕ) * ((hasseDeriv ab.1 (g i j)).eval x * (f.eval x) ^ ab.1 *
            (hPow i.1 ab.2 N f).eval x) := by rw [hfc_i]; ring
  rw [eval_finset_sum', ← mul_assoc, Finset.mul_sum]
  have hL : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
      (f.eval x) ^ k * (hasseDeriv ab.1 (g i j) * hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        (f.eval x) ^ k * ((hasseDeriv ab.1 (g i j)).eval x *
          (hasseDeriv ab.2 (f ^ ((i : ℕ) * N))).eval x) :=
    Finset.sum_congr rfl fun ab _ => by rw [eval_mul]
  rw [hL, hsum_eval]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_finset_sum']

lemma exists_nonzero_stepanov_coeff {K : Type*} [Field K]
    {d' J D_g M N : ℕ} (_hd' : 2 ≤ d') (_hM : 1 ≤ M) (hD_g : 0 < D_g) (hJ : 0 < J)
    (f : K[X]) (c : K) (hlt : M * (D_g + M * f.natDegree + J) < d' * J * D_g) :
    ∃ (g : Fin d' → Fin J → K[X]),
      (∃ i j, g i j ≠ 0) ∧
      (∀ i j, (g i j).natDegree < D_g) ∧
      (∀ k < M, stepanovP d' J N f c k g = 0) := by
  let V := (Fin d' × Fin J × Fin D_g) → K
  let W := (Fin M × Fin (D_g + M * f.natDegree + J)) → K
  let toPoly : V → Fin d' → Fin J → K[X] := fun v i j => polyOfVec D_g (fun t => v (i, j, t))
  have hP_add : ∀ k v₁ v₂,
      stepanovP d' J N f c k (toPoly (v₁ + v₂)) =
        stepanovP d' J N f c k (toPoly v₁) + stepanovP d' J N f c k (toPoly v₂) := by
    intro k v₁ v₂
    unfold stepanovP
    have hvec : ∀ i j, toPoly (v₁ + v₂) i j = toPoly v₁ i j + toPoly v₂ i j := by
      intro i j; exact polyOfVec_add D_g _ _
    simp only [hvec, map_add]
    have hterm : ∀ i : Fin d', ∀ j : Fin J,
        C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          (hasseDeriv ab.1 (toPoly v₁ i j) + hasseDeriv ab.1 (toPoly v₂ i j)) * f ^ ab.1 *
            hPow i.1 ab.2 N f) * X ^ (j : ℕ) =
        C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          hasseDeriv ab.1 (toPoly v₁ i j) * f ^ ab.1 * hPow i.1 ab.2 N f) * X ^ (j : ℕ) +
        C (c ^ (i : ℕ)) * (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          hasseDeriv ab.1 (toPoly v₂ i j) * f ^ ab.1 * hPow i.1 ab.2 N f) * X ^ (j : ℕ) := by
      intro i j
      have hs : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          (hasseDeriv ab.1 (toPoly v₁ i j) + hasseDeriv ab.1 (toPoly v₂ i j)) * f ^ ab.1 *
            hPow i.1 ab.2 N f =
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            hasseDeriv ab.1 (toPoly v₁ i j) * f ^ ab.1 * hPow i.1 ab.2 N f) +
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            hasseDeriv ab.1 (toPoly v₂ i j) * f ^ ab.1 * hPow i.1 ab.2 N f) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ab _ => by ring
      rw [hs]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have hP_smul : ∀ k (a : K) v,
      stepanovP d' J N f c k (toPoly (a • v)) = C a * stepanovP d' J N f c k (toPoly v) := by
    intro k a v
    unfold stepanovP
    have hvec : ∀ i j, toPoly (a • v) i j = C a * toPoly v i j := by
      intro i j; exact polyOfVec_smul D_g a _
    have hhd : ∀ i j ab, hasseDeriv ab (C a * toPoly v i j) = C a * hasseDeriv ab (toPoly v i j) := by
      intro i j ab
      rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul]
    simp_rw [hvec, hhd]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        C a * hasseDeriv ab.1 (toPoly v i j) * f ^ ab.1 * hPow i.1 ab.2 N f =
        C a * ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          hasseDeriv ab.1 (toPoly v i j) * f ^ ab.1 * hPow i.1 ab.2 N f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => by ring
    rw [hs]; ring
  let Lmap : V →ₗ[K] W :=
    { toFun := fun v p => (stepanovP d' J N f c p.1.1 (toPoly v)).coeff p.2.1
      map_add' := fun v₁ v₂ => by ext ⟨k, t⟩; rw [hP_add, coeff_add]; rfl
      map_smul' := fun a v => by ext ⟨k, t⟩; rw [hP_smul, coeff_C_mul]; rfl }
  have hV_dim : Module.finrank K V = d' * J * D_g := by
    simp [V, Fintype.card_prod, mul_assoc]
  have hW_dim : Module.finrank K W = M * (D_g + M * f.natDegree + J) := by
    simp [W, Fintype.card_prod]
  have hdim_lt : Module.finrank K W < Module.finrank K V := by rw [hV_dim, hW_dim]; exact hlt
  have hker : LinearMap.ker Lmap ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim_lt
  obtain ⟨v, hv_ker, hv_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨toPoly v, ?_, ?_, ?_⟩
  · have : ∃ p : Fin d' × Fin J × Fin D_g, v p ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne0 (funext h0)
    obtain ⟨⟨i, j, t⟩, ht⟩ := this
    refine ⟨i, j, fun h0 => ht ?_⟩
    have hc := congrArg (fun p : K[X] => p.coeff (t : ℕ)) h0
    simpa [toPoly, coeff_polyOfVec] using hc
  · intro i j; exact polyOfVec_natDegree_lt hD_g _
  · intro k hkM
    have hcoeff0 : ∀ t < D_g + M * f.natDegree + J,
        (stepanovP d' J N f c k (toPoly v)).coeff t = 0 := by
      intro t ht
      have hval := congrArg (fun f : W => f (⟨k, hkM⟩, ⟨t, ht⟩))
        (LinearMap.mem_ker.mp hv_ker)
      exact hval
    have hdeg : (stepanovP d' J N f c k (toPoly v)).natDegree < D_g + M * f.natDegree + J := by
      have hk_le : k * f.natDegree ≤ M * f.natDegree := Nat.mul_le_mul_right _ hkM.le
      exact (natDegree_stepanovP_lt hD_g hJ f c (toPoly v)
        (fun i j => polyOfVec_natDegree_lt hD_g _)).trans_le (by omega)
    ext t
    by_cases ht : t < D_g + M * f.natDegree + J
    · exact hcoeff0 t ht
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (by omega))

end StepanovAuxiliary

end

end GammaProg.StepanovAux

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.WeilStepanov
section
-- From Goldbach/PostgrhPolyaVinogradovBurgessShortChars/WeilStepanov by @jinyouzhi 62bfb2f616.

/-!
# Weil Bound for Polynomial Character Sums via Stepanov–Schmidt (Part 2)

Completes the proof of `weil_poly_char_sum`:
- `NormMatrixNonvanishing`: proves `stepanovPhi ≠ 0` using the `d' × d'` norm matrix over
  `(K[X])[X]` and Kummer irreducibility of `W ^ d' - C c₀` over `FractionRing (FractionRing K[X])[X]`.
- `RootCountingAndMain`: bounds coset sizes via Hasse-derivative multiplicity at every `x ∈ S_c`,
  combines with `galoisCharSum_le_of_coset_upper` and `norm_charSum_le_of_even_power_bound`, and
  proves `weil_poly_char_sum`.
-/

namespace GammaProg.StepanovAux

noncomputable section

open Polynomial Finset BigOperators
open scoped Classical

local instance instFintypeGaloisFieldWS2 (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) :=
  Fintype.ofFinite _

section NormMatrixNonvanishing

def finRot (d' : ℕ) (j : Fin d') : Fin d' ≃ Fin d' where
  toFun i := if h : (i : ℕ) + (j : ℕ) < d' then ⟨(i : ℕ) + (j : ℕ), h⟩
    else ⟨(i : ℕ) + (j : ℕ) - d', by omega⟩
  invFun r := if h : (j : ℕ) ≤ (r : ℕ) then ⟨(r : ℕ) - (j : ℕ), by omega⟩
    else ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
  left_inv i := by
    by_cases h1 : (i : ℕ) + (j : ℕ) < d'
    · simp only [h1, dite_true]
      have h2 : (j : ℕ) ≤ (i : ℕ) + (j : ℕ) := by omega
      simp only [h2, dite_true]
      ext; dsimp; omega
    · simp only [h1, dite_false]
      have h2 : ¬ (j : ℕ) ≤ (i : ℕ) + (j : ℕ) - d' := by omega
      simp only [h2, dite_false]
      ext; dsimp; omega
  right_inv r := by
    by_cases h1 : (j : ℕ) ≤ (r : ℕ)
    · simp only [h1, dite_true]
      have h2 : (r : ℕ) - (j : ℕ) + (j : ℕ) < d' := by omega
      simp only [h2, dite_true]
      ext; dsimp; omega
    · simp only [h1, dite_false]
      have h2 : ¬ (r : ℕ) + d' - (j : ℕ) + (j : ℕ) < d' := by omega
      simp only [h2, dite_false]
      ext; dsimp; omega

def degX {K : Type*} [Field K] (p : (K[X])[X]) : ℕ :=
  (Finset.range (p.natDegree + 1)).sup fun l => (p.coeff l).natDegree

lemma coeff_natDegree_le_degX {K : Type*} [Field K] (p : (K[X])[X]) (l : ℕ) :
    (p.coeff l).natDegree ≤ degX p := by
  by_cases hl : l < p.natDegree + 1
  · exact Finset.le_sup (f := fun l => (p.coeff l).natDegree) (Finset.mem_range.mpr hl)
  · have hlt : p.natDegree < l := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    simp

lemma degX_C {K : Type*} [Field K] (r : K[X]) : degX (C r) = r.natDegree := by
  simp [degX]

lemma degX_zero {K : Type*} [Field K] : degX (0 : (K[X])[X]) = 0 := by
  simp [degX]

lemma degX_add_le {K : Type*} [Field K] (p q : (K[X])[X]) :
    degX (p + q) ≤ max (degX p) (degX q) := by
  unfold degX
  rw [Finset.sup_le_iff]
  intro l _
  rw [coeff_add]
  refine (natDegree_add_le _ _).trans (max_le_max ?_ ?_)
  · exact coeff_natDegree_le_degX p l
  · exact coeff_natDegree_le_degX q l

lemma degX_mul_le {K : Type*} [Field K] (p q : (K[X])[X]) :
    degX (p * q) ≤ degX p + degX q := by
  unfold degX
  rw [Finset.sup_le_iff]
  intro l _
  rw [coeff_mul]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun ij _ => ?_⟩
  calc
    (p.coeff ij.1 * q.coeff ij.2).natDegree
      ≤ (p.coeff ij.1).natDegree + (q.coeff ij.2).natDegree := natDegree_mul_le
    _ ≤ degX p + degX q := Nat.add_le_add (coeff_natDegree_le_degX p ij.1)
        (coeff_natDegree_le_degX q ij.2)

lemma degX_sum_le {ι K : Type*} [Field K] (s : Finset ι) (h : ι → (K[X])[X]) :
    degX (∑ i ∈ s, h i) ≤ s.sup fun i => degX (h i) := by
  induction s using Finset.induction_on with
  | empty => simp [degX_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (degX_add_le _ _).trans (max_le_max le_rfl ih)

lemma degX_prod_le {ι K : Type*} [Field K] (s : Finset ι) (h : ι → (K[X])[X]) :
    degX (∏ i ∈ s, h i) ≤ ∑ i ∈ s, degX (h i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1, degX_C, natDegree_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degX_mul_le _ _).trans (Nat.add_le_add le_rfl ih)

lemma degX_neg {K : Type*} [Field K] (p : (K[X])[X]) : degX (-p) = degX p := by
  simp [degX]

lemma degX_smul_int {K : Type*} [Field K] (z : ℤ) (p : (K[X])[X]) :
    degX (z • p) ≤ degX p := by
  unfold degX
  rw [Finset.sup_le_iff]
  intro l _
  have hz : (z : (K[X])[X]) = C (C (z : K)) := by simp
  rw [zsmul_eq_mul, hz, coeff_C_mul]
  calc
    (C (z : K) * p.coeff l).natDegree
      ≤ (C (z : K)).natDegree + (p.coeff l).natDegree := natDegree_mul_le
    _ = (p.coeff l).natDegree := by simp
    _ ≤ (Finset.range (p.natDegree + 1)).sup fun l => (p.coeff l).natDegree :=
        coeff_natDegree_le_degX p l

lemma degX_X_pow {K : Type*} [Field K] (j : ℕ) : degX ((X : (K[X])[X]) ^ j) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold degX
  rw [Finset.sup_le_iff]
  intro l _
  rw [coeff_X_pow]
  split_ifs <;> simp

lemma degX_X_sub_C {K : Type*} [Field K] (r : K) :
    degX ((X : (K[X])[X]) - C (C r)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [sub_eq_add_neg]
  refine (degX_add_le _ _).trans ?_
  rw [degX_neg, degX_C, natDegree_C]
  have h1 : degX (X : (K[X])[X]) = 0 := by simpa using degX_X_pow (K := K) 1
  simp [h1]

def evQ {K : Type*} [Field K] (Q : ℕ) : (K[X])[X] →+* K[X] :=
  Polynomial.eval₂RingHom (RingHom.id K[X]) ((X : K[X]) ^ Q)

lemma evQ_eq_zero_imp {K : Type*} [Field K] {Q : ℕ} (hQ : 0 < Q) {H : (K[X])[X]}
    (hdeg : degX H < Q) (hev : evQ Q H = 0) : H = 0 := by
  have hrep : evQ Q H = ∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * (X : K[X]) ^ (m * Q) := by
    unfold evQ
    rw [coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [← pow_mul, mul_comm Q m]
  ext l t
  simp only [coeff_zero]
  by_cases ht : t < Q
  · have hc0 : (evQ Q H).coeff (t + l * Q) = 0 := by rw [hev]; simp
    rw [hrep, coeff_finset_sum'] at hc0
    by_cases hl : l < H.natDegree + 1
    · rw [Finset.sum_eq_single l] at hc0
      · rwa [coeff_mul_X_pow] at hc0
      · intro m hm hml
        have hm_deg : (H.coeff m).natDegree < Q := (coeff_natDegree_le_degX H m).trans_lt hdeg
        rcases lt_or_gt_of_ne hml with hlt | hgt
        · have hlt_deg : (H.coeff m * (X : K[X]) ^ (m * Q)).natDegree < t + l * Q := by
            by_cases hm0 : H.coeff m = 0
            · rw [hm0, zero_mul, natDegree_zero]
              have : 0 < l * Q := Nat.mul_pos (by omega) hQ
              omega
            · refine (natDegree_mul_le).trans_lt ?_
              have hx : ((X : K[X]) ^ (m * Q)).natDegree ≤ m * Q := natDegree_X_pow_le _
              have hm1 : m + 1 ≤ l := hlt
              have hmul : (m + 1) * Q ≤ l * Q := Nat.mul_le_mul_right Q hm1
              nlinarith
          exact coeff_eq_zero_of_natDegree_lt hlt_deg
        · rw [coeff_mul_X_pow']
          have hmul : (l + 1) * Q ≤ m * Q := Nat.mul_le_mul_right Q hgt
          have hlt_mQ : t + l * Q < m * Q := by nlinarith
          simp [hlt_mQ]
      · intro hl_mem
        exact absurd (Finset.mem_range.mpr hl) hl_mem
    · have hgt : H.natDegree < l := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      simp
  · have hl_deg : (H.coeff l).natDegree < Q := (coeff_natDegree_le_degX H l).trans_lt hdeg
    exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hl_deg (by omega))

lemma algebraMap_pow_char_pow {q : ℕ} [NeZero q] (_hq : Nat.Prime q) [Fact q.Prime]
    (m : ℕ) (a : ZMod q) :
    (algebraMap (ZMod q) (GaloisField q m) a) ^ q =
      algebraMap (ZMod q) (GaloisField q m) a := by
  rw [← map_pow, ZMod.pow_card]

lemma algebraMap_pow_pow_char {q : ℕ} [NeZero q] (hq : Nat.Prime q) [Fact q.Prime]
    (m r : ℕ) (a : ZMod q) :
    (algebraMap (ZMod q) (GaloisField q m) a) ^ (q ^ r) =
      algebraMap (ZMod q) (GaloisField q m) a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, algebraMap_pow_char_pow hq]

lemma poly_pow_Q_eq_comp {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (_hk : 1 ≤ k) [Fact q.Prime]
    (A : Finset (ZMod q)) (e'' : ZMod q → ℕ) :
    let K := GaloisField q (2 * k)
    let Q := q ^ (2 * k)
    let f : K[X] := ∏ a ∈ A, (X - C (algebraMap (ZMod q) K a)) ^ e'' a
    f ^ Q = f.comp (X ^ Q) := by
  intro K Q f
  have hchar : CharP K q := (Algebra.charP_iff (ZMod q) K q).mp (ZMod.charP q)
  have hsub : ∀ α : K, (X - C α : K[X]) ^ Q = X ^ Q - C (α ^ Q) := by
    intro α
    have hadd : (X : K[X]) ^ Q = (X - C α + C α) ^ Q := by simp
    rw [add_pow_char_pow] at hadd
    rw [C_pow]
    linear_combination -hadd
  have hf_comp : f.comp ((X : K[X]) ^ Q) =
      ∏ a ∈ A, ((X : K[X]) ^ Q - C (algebraMap (ZMod q) K a)) ^ e'' a := by
    dsimp [f]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [pow_comp, sub_comp]
  rw [hf_comp]
  dsimp [f]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul, mul_comm (e'' a) Q, pow_mul, hsub, algebraMap_pow_pow_char hq]

lemma kummer_div_factor_root_in_base {F : Type*} [Field F] {d' : ℕ} (hd'2 : 2 ≤ d')
    {c₀ ζF : F} (hc₀ : c₀ ≠ 0) (hζF_ne0 : ζF ≠ 0)
    (hζF_inj : Function.Injective (fun s : Fin d' => ζF ^ (s : ℕ)))
    (hζF_pow : ζF ^ d' = 1) (hred : ¬ Irreducible ((X : F[X]) ^ d' - C c₀)) :
    ∃ m : ℕ, 2 ≤ m ∧ m ∣ d' ∧ ∃ y : F, y ^ m = c₀ := by
  let P_W : F[X] := X ^ d' - C c₀
  have hPW_monic : P_W.Monic := monic_X_pow_sub_C c₀ (by omega)
  have hPW_deg : P_W.natDegree = d' := by dsimp [P_W]; rw [natDegree_X_pow_sub_C]
  have hPW_ne1 : P_W ≠ 1 := by
    intro h1
    have h0 := congrArg natDegree h1
    rw [hPW_deg, natDegree_one] at h0
    omega
  rw [hPW_monic.irreducible_iff_lt_natDegree_lt hPW_ne1] at hred
  push Not at hred
  obtain ⟨G₁, hG₁_monic, hG₁_mem, hG₁_dvd⟩ := hred
  rw [Finset.mem_Ioc, hPW_deg] at hG₁_mem
  have hG₁_pos : 0 < G₁.natDegree := hG₁_mem.1
  have hG₁_lt : G₁.natDegree < d' := lt_of_le_of_lt hG₁_mem.2 (by omega)
  let E₁ := P_W.SplittingField
  have hPW_splits : (P_W.map (algebraMap F E₁)).Splits := SplittingField.splits P_W
  have hG₁_splits : (G₁.map (algebraMap F E₁)).Splits :=
    hPW_splits.of_dvd (map_ne_zero hPW_monic.ne_zero) (Polynomial.map_dvd _ hG₁_dvd)
  have hPW_has_root : ∃ w₀ : E₁, (P_W.map (algebraMap F E₁)).eval w₀ = 0 := by
    have hcard : 0 < (P_W.map (algebraMap F E₁)).roots.card := by
      rw [splits_iff_card_roots.mp hPW_splits, Polynomial.natDegree_map, hPW_deg]; omega
    obtain ⟨w₀, hw₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    exact ⟨w₀, (mem_roots (map_ne_zero hPW_monic.ne_zero)).mp hw₀⟩
  obtain ⟨w₀, hw₀⟩ := hPW_has_root
  have hw₀_pow : w₀ ^ d' = algebraMap F E₁ c₀ := by
    have : w₀ ^ d' - algebraMap F E₁ c₀ = 0 := by simpa [P_W] using hw₀
    exact sub_eq_zero.mp this
  have hw₀_ne0 : w₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hw₀_pow
    have hc0E : algebraMap F E₁ c₀ ≠ 0 := fun h1 =>
      hc₀ ((algebraMap F E₁).injective (h1.trans (map_zero _).symm))
    exact hc0E hw₀_pow.symm
  let ζE : E₁ := algebraMap F E₁ ζF
  have hζE_inj : Function.Injective (fun s : Fin d' => ζE ^ (s : ℕ)) := by
    intro s₁ s₂ hs
    have h1 : algebraMap F E₁ (ζF ^ (s₁ : ℕ)) = algebraMap F E₁ (ζF ^ (s₂ : ℕ)) := by
      simpa [ζE, map_pow] using hs
    exact hζF_inj ((algebraMap F E₁).injective h1)
  have hζE_pow : ∀ s : ℕ, (ζE ^ s) ^ d' = 1 := by
    intro s
    have h2 : ζE ^ d' = 1 := by
      dsimp [ζE]; rw [← map_pow, hζF_pow, map_one]
    rw [← pow_mul, mul_comm s d', pow_mul, h2, one_pow]
  have hroot_of_unity : ∀ z : E₁, z ^ d' = 1 → ∃ s : Fin d', z = ζE ^ (s : ℕ) := by
    intro z hz
    let fζ : Fin d' → E₁ := fun s => ζE ^ (s : ℕ)
    let S_roots : Finset E₁ := Finset.image fζ Finset.univ
    let R_roots : Finset E₁ := ((X ^ d' - C (1 : E₁) : E₁[X]).roots).toFinset
    have hsub : S_roots ⊆ R_roots := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨s, _, rfl⟩ := hw
      rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero (by omega) (1 : E₁))]
      simp [fζ, hζE_pow]
    have hcard_S : S_roots.card = d' := by
      rw [Finset.card_image_of_injective Finset.univ hζE_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_R : R_roots.card ≤ d' :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C]))
    have heq : S_roots = R_roots := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hzR : z ∈ R_roots := by
      rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero (by omega) (1 : E₁))]
      simp [hz]
    rw [← heq, Finset.mem_image] at hzR
    obtain ⟨s, _, hs⟩ := hzR
    exact ⟨s, hs.symm⟩
  have hG₁_roots : ∃ S : ℕ, (G₁.aroots E₁).prod = ζE ^ S * w₀ ^ G₁.natDegree := by
    have hmap_dvd := Polynomial.map_dvd (algebraMap F E₁) hG₁_dvd
    have hall : ∀ r ∈ G₁.aroots E₁, ∃ s : Fin d', r = ζE ^ (s : ℕ) * w₀ := by
      intro r hr
      rw [mem_aroots, aeval_def, eval₂_eq_eval_map] at hr
      have hrP : (P_W.map (algebraMap F E₁)).eval r = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero hmap_dvd hr.2
      have hr_pow : r ^ d' = w₀ ^ d' := by
        have : r ^ d' - algebraMap F E₁ c₀ = 0 := by simpa [P_W] using hrP
        rw [sub_eq_zero.mp this, hw₀_pow]
      have hz : (r * w₀⁻¹) ^ d' = 1 := by
        rw [mul_pow, inv_pow, hr_pow, mul_inv_cancel₀ (pow_ne_zero _ hw₀_ne0)]
      obtain ⟨s, hs⟩ := hroot_of_unity (r * w₀⁻¹) hz
      exact ⟨s, by rw [← hs, mul_assoc, inv_mul_cancel₀ hw₀_ne0, mul_one]⟩
    have hcard_G₁ : (G₁.aroots E₁).card = G₁.natDegree := by
      have hs := splits_iff_card_roots.mp hG₁_splits
      simpa [Polynomial.natDegree_map] using hs
    have hprod_aux : ∀ m : Multiset E₁, (∀ r ∈ m, ∃ s : Fin d', r = ζE ^ (s : ℕ) * w₀) →
        ∃ S : ℕ, m.prod = ζE ^ S * w₀ ^ m.card := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @cons r m ih =>
        obtain ⟨s, rfl⟩ := hm r (Multiset.mem_cons_self r m)
        obtain ⟨S, hS⟩ := ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
        refine ⟨(s : ℕ) + S, ?_⟩
        rw [Multiset.prod_cons, Multiset.card_cons, hS, pow_add, pow_succ]
        ring
    obtain ⟨S, hS⟩ := hprod_aux (G₁.aroots E₁) hall
    rw [hcard_G₁] at hS
    exact ⟨S, hS⟩
  obtain ⟨S, hS⟩ := hG₁_roots
  have hconst_G₁ : algebraMap F E₁ (G₁.coeff 0) =
      (-1 : E₁) ^ G₁.natDegree * (G₁.aroots E₁).prod := by
    have hm_eq : G₁.map (algebraMap F E₁) =
        (Multiset.map (fun r : E₁ => X - C r) (G₁.aroots E₁)).prod := by
      have hmon : (G₁.map (algebraMap F E₁)).Monic := hG₁_monic.map _
      exact hG₁_splits.eq_prod_roots_of_monic hmon
    have hev0 := congrArg (eval 0) hm_eq
    have hmap_ev0 : (G₁.map (algebraMap F E₁)).eval 0 = algebraMap F E₁ (G₁.coeff 0) := by
      rw [← coeff_zero_eq_eval_zero, coeff_map]
    rw [hmap_ev0, eval_multiset_prod, Multiset.map_map] at hev0
    have hneg : (Multiset.map (eval 0 ∘ fun r : E₁ => X - C r) (G₁.aroots E₁)).prod =
        (-1 : E₁) ^ (G₁.aroots E₁).card * (G₁.aroots E₁).prod := by
      have hterm : Multiset.map (eval 0 ∘ fun r : E₁ => X - C r) (G₁.aroots E₁) =
          Multiset.map (fun r : E₁ => (-1 : E₁) * r) (G₁.aroots E₁) := by
        refine Multiset.map_congr rfl fun r _ => ?_
        simp
      rw [hterm, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id']
    have hcard_G₁ : (G₁.aroots E₁).card = G₁.natDegree := by
      have hs := splits_iff_card_roots.mp hG₁_splits
      simpa [Polynomial.natDegree_map] using hs
    rw [hev0, hneg, hcard_G₁]
  let uF : F := ((-1 : F) ^ G₁.natDegree * ζF ^ S)⁻¹ * G₁.coeff 0
  have huF_pow : algebraMap F E₁ uF = w₀ ^ G₁.natDegree := by
    dsimp [uF]
    rw [map_mul, map_inv₀, map_mul, map_pow, map_pow, map_neg, map_one]
    change ((-1 : E₁) ^ G₁.natDegree * ζE ^ S)⁻¹ * algebraMap F E₁ (G₁.coeff 0) = _
    rw [hconst_G₁, hS]
    have hζE_ne0 : ζE ≠ 0 := fun h0 =>
      hζF_ne0 ((algebraMap F E₁).injective (h0.trans (map_zero _).symm))
    have hunit_ne0 : (-1 : E₁) ^ G₁.natDegree * ζE ^ S ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hζE_ne0)
    calc
      ((-1 : E₁) ^ G₁.natDegree * ζE ^ S)⁻¹ *
          ((-1 : E₁) ^ G₁.natDegree * (ζE ^ S * w₀ ^ G₁.natDegree))
        = (((-1 : E₁) ^ G₁.natDegree * ζE ^ S)⁻¹ * ((-1 : E₁) ^ G₁.natDegree * ζE ^ S)) *
            w₀ ^ G₁.natDegree := by ring
      _ = w₀ ^ G₁.natDegree := by rw [inv_mul_cancel₀ hunit_ne0, one_mul]
  let kdeg := G₁.natDegree
  let t := Nat.gcd kdeg d'
  have ht_pos : 0 < t := Nat.gcd_pos_of_pos_left d' hG₁_pos
  have ht_le_k : t ≤ kdeg := Nat.gcd_le_left d' hG₁_pos
  have ht_lt_d' : t < d' := ht_le_k.trans_lt hG₁_lt
  have ht_dvd_d' : t ∣ d' := Nat.gcd_dvd_right kdeg d'
  let m := d' / t
  have hm_mul : m * t = d' := Nat.div_mul_cancel ht_dvd_d'
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hle1 : m ≤ 1 := by omega
    have hdt : d' ≤ t := by
      calc d' = m * t := hm_mul.symm
        _ ≤ 1 * t := Nat.mul_le_mul_right t hle1
        _ = t := one_mul t
    omega
  have huF_ne0 : uF ≠ 0 := by
    intro h0
    rw [h0, map_zero] at huF_pow
    exact pow_ne_zero kdeg hw₀_ne0 huF_pow.symm
  let uF_u : Fˣ := Units.mk0 uF huF_ne0
  let c₀_u : Fˣ := Units.mk0 c₀ hc₀
  let a_b := Nat.gcdA kdeg d'
  let b_b := Nat.gcdB kdeg d'
  have hbez : (t : ℤ) = (kdeg : ℤ) * a_b + (d' : ℤ) * b_b := Nat.gcd_eq_gcd_ab kdeg d'
  let y_u : Fˣ := uF_u ^ a_b * c₀_u ^ b_b
  let y : F := (y_u : F)
  have hy_E : algebraMap F E₁ y = w₀ ^ t := by
    have hmap_zpow : ∀ (v : Fˣ) (z : ℤ),
        algebraMap F E₁ ((v ^ z : Fˣ) : F) =
          ((Units.map (algebraMap F E₁).toMonoidHom v : E₁ˣ) ^ z : E₁ˣ) := by
      intro v z
      simp [Units.coe_map]
    dsimp [y, y_u]
    rw [map_mul, hmap_zpow, hmap_zpow]
    have hu_eq : Units.map (algebraMap F E₁).toMonoidHom uF_u =
        (Units.mk0 w₀ hw₀_ne0) ^ kdeg := by
      ext
      simpa [uF_u] using huF_pow
    have hc_eq : Units.map (algebraMap F E₁).toMonoidHom c₀_u =
        (Units.mk0 w₀ hw₀_ne0) ^ d' := by
      ext
      simpa [c₀_u] using hw₀_pow.symm
    rw [hu_eq, hc_eq, ← Units.val_mul, ← zpow_natCast (Units.mk0 w₀ hw₀_ne0) kdeg,
      ← zpow_natCast (Units.mk0 w₀ hw₀_ne0) d', ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← hbez, zpow_natCast]
    rfl
  have hy_pow_m : y ^ m = c₀ := by
    apply (algebraMap F E₁).injective
    rw [map_pow, hy_E, ← pow_mul, mul_comm t m, hm_mul, hw₀_pow]
  exact ⟨m, hm_ge2, ⟨t, hm_mul.symm⟩, y, hy_pow_m⟩

lemma poly_W_pow_sub_C_irreducible {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (_hk : 1 ≤ k)
    [Fact q.Prime] (d' : ℕ) (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ q - 1)
    (A : Finset (ZMod q)) (e'' : ZMod q → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1) :
    let K := GaloisField q (2 * k)
    let L := FractionRing K[X]
    let F₁ := FractionRing L[X]
    let f : K[X] := ∏ a ∈ A, (X - C (algebraMap (ZMod q) K a)) ^ e'' a
    let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C (algebraMap (ZMod q) K a))) ^ e'' a
    let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
    let φ₁ : K[X] →+* L := algebraMap K[X] L
    let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
    let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
    Irreducible ((X : F₁[X]) ^ d' - C (φ₃ (φ₂ c₀))) := by
  intro K L F₁ f f_Z c₀ φ₁ φ₂ φ₃
  have hf_monic : f.Monic := by
    refine monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C _).pow _
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hφ₁_inj : Function.Injective φ₁ := IsFractionRing.injective K[X] L
  have hφ₁_f : φ₁ f ≠ 0 := fun h => hf_ne0 (hφ₁_inj (h.trans (map_zero φ₁).symm))
  let α : ZMod q → L := fun a => φ₁ (C (algebraMap (ZMod q) K a))
  have hα_inj : Function.Injective α := fun a b hab =>
    (algebraMap (ZMod q) K).injective (C_injective (hφ₁_inj hab))
  let c₀L : L[X] := φ₂ c₀
  have hc₀L_eq : c₀L = C (φ₁ (f ^ (d' - 1))) * ∏ a ∈ A, (X - C (α a)) ^ e'' a := by
    dsimp [c₀L, c₀, φ₂, f_Z]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [Polynomial.map_pow, Polynomial.map_sub, α]
  have hc₀L_ne0 : c₀L ≠ 0 := by
    rw [hc₀L_eq]
    refine mul_ne_zero ?_ ?_
    · rw [C_ne_zero, map_pow]
      exact pow_ne_zero _ hφ₁_f
    · exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  have hφ₃_inj : Function.Injective φ₃ := IsFractionRing.injective L[X] F₁
  have hc₀F_ne0 : φ₃ c₀L ≠ 0 := fun h => hc₀L_ne0 (hφ₃_inj (h.trans (map_zero φ₃).symm))
  have hrootMult_c₀ : ∀ a ∈ A, c₀L.rootMultiplicity (α a) = e'' a := by
    intro a ha
    rw [hc₀L_eq, rootMultiplicity_C_mul (by rw [map_pow]; exact pow_ne_zero _ hφ₁_f)]
    rw [← Finset.mul_prod_erase A _ ha]
    have h1_ne : (X - C (α a)) ^ e'' a ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
    have h2_ne : (∏ b ∈ A.erase a, (X - C (α b)) ^ e'' b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (X_sub_C_ne_zero _)
    rw [rootMultiplicity_mul (mul_ne_zero h1_ne h2_ne), rootMultiplicity_X_sub_C_pow]
    have hzero : (∏ b ∈ A.erase a, (X - C (α b)) ^ e'' b).rootMultiplicity (α a) = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro hroot
      exfalso
      rw [IsRoot.def, eval_prod] at hroot
      have hne0 : (∏ b ∈ A.erase a, eval (α a) ((X - C (α b)) ^ e'' b)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        rw [eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hne (hα_inj h.symm))
      exact hne0 hroot
    rw [hzero, add_zero]
  obtain ⟨gZ, hgZ⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord_gZ : orderOf gZ = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgZ, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  let m₁ := (q - 1) / d'
  have hm₁_mul : m₁ * d' = q - 1 := Nat.div_mul_cancel hd'_dvd
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hm₁_mul; have := hq.two_le; omega
  let ζ₀ : (ZMod q)ˣ := gZ ^ m₁
  have hord_ζ₀ : orderOf ζ₀ = d' := by
    dsimp [ζ₀]
    rw [orderOf_pow, hord_gZ, ← hm₁_mul, Nat.gcd_eq_right (dvd_mul_right m₁ d'),
      Nat.mul_div_cancel_left _ hm₁_pos]
  let embedKF₁ : K →+* F₁ := φ₃.comp (C.comp (φ₁.comp C))
  have hembed_inj : Function.Injective embedKF₁ :=
    hφ₃_inj.comp (C_injective.comp (hφ₁_inj.comp C_injective))
  let ζF : F₁ := embedKF₁ (algebraMap (ZMod q) K (ζ₀ : ZMod q))
  have hζF_ne0 : ζF ≠ 0 := by
    dsimp [ζF]
    intro h0
    have h1 : algebraMap (ZMod q) K (ζ₀ : ZMod q) = 0 :=
      hembed_inj (h0.trans (map_zero embedKF₁).symm)
    have hz : ((ζ₀ : (ZMod q)ˣ) : ZMod q) = 0 :=
      (algebraMap (ZMod q) K).injective (h1.trans (map_zero (algebraMap (ZMod q) K)).symm)
    exact Units.ne_zero ζ₀ hz
  have hζF_inj : Function.Injective (fun s : Fin d' => ζF ^ (s : ℕ)) := by
    intro s₁ s₂ hs
    have hpowZ : embedKF₁ (algebraMap (ZMod q) K ((ζ₀ ^ (s₁ : ℕ) : (ZMod q)ˣ) : ZMod q)) =
        embedKF₁ (algebraMap (ZMod q) K ((ζ₀ ^ (s₂ : ℕ) : (ZMod q)ˣ) : ZMod q)) := by
      simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using hs
    have hvalZ : (ζ₀ ^ (s₁ : ℕ) : (ZMod q)ˣ) = (ζ₀ ^ (s₂ : ℕ) : (ZMod q)ˣ) := Units.ext <|
      (algebraMap (ZMod q) K).injective (hembed_inj hpowZ)
    exact Fin.ext ((pow_injOn_Iio_orderOf (x := ζ₀)) (by simp [hord_ζ₀])
      (by simp [hord_ζ₀]) hvalZ)
  have hζF_pow : ζF ^ d' = 1 := by
    have h1 : ζ₀ ^ d' = 1 := by rw [← hord_ζ₀]; exact pow_orderOf_eq_one ζ₀
    have : ((ζ₀ ^ d' : (ZMod q)ˣ) : ZMod q) = 1 := by rw [h1, Units.val_one]
    simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using
      congrArg (embedKF₁ ∘ algebraMap (ZMod q) K) this
  by_contra hred
  obtain ⟨m, hm_ge2, hm_dvd_d', y, hy_pow_m⟩ :=
    kummer_div_factor_root_in_base hd'2 hc₀F_ne0 hζF_ne0 hζF_inj hζF_pow hred
  obtain ⟨⟨u_L, v_L⟩, hv_L⟩ := IsLocalization.surj (nonZeroDivisors L[X]) y
  have hv_ne0 : v_L.1 ≠ 0 := nonZeroDivisors.ne_zero v_L.2
  have huv_eq : u_L ^ m = c₀L * v_L.1 ^ m := by
    apply hφ₃_inj
    have h1 : y * φ₃ v_L.1 = φ₃ u_L := hv_L
    calc
      φ₃ (u_L ^ m) = (φ₃ u_L) ^ m := map_pow _ _ _
      _ = (y * φ₃ v_L.1) ^ m := by rw [← h1]
      _ = y ^ m * (φ₃ v_L.1) ^ m := mul_pow _ _ _
      _ = φ₃ c₀L * φ₃ (v_L.1 ^ m) := by rw [hy_pow_m, map_pow]
      _ = φ₃ (c₀L * v_L.1 ^ m) := (map_mul _ _ _).symm
  have hu_ne0 : u_L ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at huv_eq
    exact mul_ne_zero hc₀L_ne0 (pow_ne_zero m hv_ne0) huv_eq.symm
  have hrm_pow : ∀ (p : L[X]) (_hp : p ≠ 0) (n : ℕ) (a : L),
      (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
    intro p hp n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
      ring
  have hm_dvd_e : ∀ a ∈ A, m ∣ e'' a := by
    intro a ha
    have hmult := congrArg (fun p : L[X] => p.rootMultiplicity (α a)) huv_eq
    rw [hrm_pow u_L hu_ne0 m,
      rootMultiplicity_mul (mul_ne_zero hc₀L_ne0 (pow_ne_zero m hv_ne0)),
      hrm_pow v_L.1 hv_ne0 m, hrootMult_c₀ a ha] at hmult
    have hdiff : m * u_L.rootMultiplicity (α a) = e'' a + m * v_L.1.rootMultiplicity (α a) := hmult
    have h1 : m ∣ m * u_L.rootMultiplicity (α a) := dvd_mul_right _ _
    rw [hdiff] at h1
    exact (Nat.dvd_add_left (dvd_mul_right m _)).mp h1
  have hm_dvd_gcd : m ∣ Nat.gcd d' (A.gcd e'') :=
    Nat.dvd_gcd hm_dvd_d' (Finset.dvd_gcd hm_dvd_e)
  rw [hgcd] at hm_dvd_gcd
  have : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hm_dvd_gcd
  omega

lemma circulant_matrix_det_zero_dvd {F : Type*} [Field F] {d' : ℕ} (hd'2 : 2 ≤ d')
    (c₀ : F) (C_val : Fin d' → F) (hC_ne0 : ∃ i, C_val i ≠ 0)
    (u : Fin d' → F) (hu_ne0 : u ≠ 0)
    (hu_mul : (Matrix.of fun r j : Fin d' =>
        if h : (j : ℕ) ≤ (r : ℕ) then C_val ⟨(r : ℕ) - (j : ℕ), by omega⟩
        else c₀ * C_val ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩).mulVec u = 0) :
    ∃ Q_C Q_U : F[X], Q_C ≠ 0 ∧ Q_U ≠ 0 ∧ Q_C.natDegree < d' ∧ Q_U.natDegree < d' ∧
      (X ^ d' - C c₀) ∣ Q_C * Q_U := by
  let M_F : Matrix (Fin d') (Fin d') F := Matrix.of fun r j =>
    if h : (j : ℕ) ≤ (r : ℕ) then C_val ⟨(r : ℕ) - (j : ℕ), by omega⟩
    else c₀ * C_val ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
  let Q_C : F[X] := ∑ i : Fin d', C (C_val i) * X ^ (i : ℕ)
  let Q_U : F[X] := ∑ j : Fin d', C (u j) * X ^ (j : ℕ)
  have hQU_ne0 : Q_U ≠ 0 := by
    have hj0 : ∃ j : Fin d', u j ≠ 0 := by
      by_contra h0; push Not at h0; exact hu_ne0 (funext h0)
    obtain ⟨j₀, hj₀⟩ := hj0
    intro h0
    apply hj₀
    have hc := congrArg (fun p : F[X] => p.coeff (j₀ : ℕ)) h0
    dsimp [Q_U] at hc
    rw [coeff_finset_sum', Finset.sum_eq_single j₀] at hc
    · simpa using hc
    · intro j _ hjj₀
      have hne : (j₀ : ℕ) ≠ (j : ℕ) := fun h => hjj₀ (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hQC_ne0 : Q_C ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hC_ne0
    intro h0
    apply hi₀
    have hc := congrArg (fun p : F[X] => p.coeff (i₀ : ℕ)) h0
    dsimp [Q_C] at hc
    rw [coeff_finset_sum', Finset.sum_eq_single i₀] at hc
    · simpa using hc
    · intro i _ hii₀
      have hne : (i₀ : ℕ) ≠ (i : ℕ) := fun h => hii₀ (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hQC_deg : Q_C.natDegree < d' := by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨by omega, fun i _ => (natDegree_C_mul_X_pow_le _ _).trans_lt i.2⟩
  have hQU_deg : Q_U.natDegree < d' := by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨by omega, fun j _ => (natDegree_C_mul_X_pow_le _ _).trans_lt j.2⟩
  let P_W : F[X] := X ^ d' - C c₀
  let Quot : F[X] := ∑ i : Fin d', ∑ j : Fin d',
    if d' ≤ (i : ℕ) + (j : ℕ) then C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d') else 0
  have hdvd_PW : P_W ∣ Q_C * Q_U := by
    refine ⟨Quot, ?_⟩
    have hsplit_prod : Q_C * Q_U = P_W * Quot + ∑ j : Fin d', ∑ i : Fin d',
        (if (i : ℕ) + (j : ℕ) < d' then C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ))
        else C (c₀ * C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d')) := by
      dsimp [Q_C, Q_U, P_W, Quot]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : (i : ℕ) + (j : ℕ) < d'
      · have hnot : ¬ d' ≤ (i : ℕ) + (j : ℕ) := by omega
        simp only [hlt, hnot, ite_true, ite_false, mul_zero, zero_add]
        rw [map_mul, pow_add]; ring
      · have hge : d' ≤ (i : ℕ) + (j : ℕ) := by omega
        simp only [hlt, hge, ite_true, ite_false]
        have hexp : (i : ℕ) + (j : ℕ) = d' + ((i : ℕ) + (j : ℕ) - d') := by omega
        calc
          C (C_val i) * X ^ (i : ℕ) * (C (u j) * X ^ (j : ℕ))
            = C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ)) := by
                rw [map_mul, pow_add]; ring
          _ = C (C_val i * u j) * (X ^ d' * X ^ ((i : ℕ) + (j : ℕ) - d')) := by
                conv_lhs => rw [hexp, pow_add]
          _ = (X ^ d' - C c₀) * (C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d')) +
                C (c₀ * C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d') := by
                rw [map_mul (C : F →+* F[X]) (c₀ * C_val i) (u j),
                  map_mul (C : F →+* F[X]) c₀ (C_val i),
                  map_mul (C : F →+* F[X]) (C_val i) (u j)]; ring
    have hrem0 : (∑ j : Fin d', ∑ i : Fin d',
        if (i : ℕ) + (j : ℕ) < d' then C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ))
        else C (c₀ * C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d')) = 0 := by
      have hswap : ∀ j : Fin d', (∑ i : Fin d',
          if (i : ℕ) + (j : ℕ) < d' then C (C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ))
          else C (c₀ * C_val i * u j) * X ^ ((i : ℕ) + (j : ℕ) - d')) =
          ∑ r : Fin d', C (M_F r j * u j) * X ^ (r : ℕ) := by
        intro j
        refine (Fintype.sum_equiv (finRot d' j).symm _ _ fun r => ?_).symm
        dsimp only [finRot, Equiv.coe_fn_symm_mk, M_F, Matrix.of_apply]
        by_cases h1 : (j : ℕ) ≤ (r : ℕ)
        · have heq : (r : ℕ) - (j : ℕ) + (j : ℕ) = (r : ℕ) := Nat.sub_add_cancel h1
          simp only [h1, dite_true, Fin.val_mk, heq, r.2, ite_true]
        · have h2 : ¬ (r : ℕ) + d' - (j : ℕ) + (j : ℕ) < d' := by omega
          have heq : (r : ℕ) + d' - (j : ℕ) + (j : ℕ) - d' = (r : ℕ) := by omega
          simp only [h1, dite_false, Fin.val_mk]
          simp only [h2, ite_false, heq, mul_assoc]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hdot : ∑ j : Fin d', M_F r j * u j = 0 := by
        have := congrArg (fun v => v r) hu_mul
        simpa [M_F, Matrix.mulVec, dotProduct] using this
      rw [← Finset.sum_mul, ← map_sum (C : F →+* F[X]), hdot, map_zero, zero_mul]
    rw [hsplit_prod, hrem0, add_zero]
  exact ⟨Q_C, Q_U, hQC_ne0, hQU_ne0, hQC_deg, hQU_deg, hdvd_PW⟩

lemma stepanovPhi_ne_zero {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k) [Fact q.Prime]
    (d' J D_g N : ℕ) (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ q - 1)
    (A : Finset (ZMod q)) (e'' : ZMod q → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1)
    (hNd' : N * d' = q ^ (2 * k) - 1)
    (hdeg_lt : d' * (D_g + (d' - 1) * (∏ a ∈ A, (X - C (algebraMap (ZMod q) (GaloisField q (2 * k)) a)) ^ e'' a).natDegree) <
      q ^ (2 * k))
    (g : Fin d' → Fin J → (GaloisField q (2 * k))[X])
    (hg_ne0 : ∃ i j, g i j ≠ 0) (hg_deg : ∀ i j, (g i j).natDegree < D_g) :
    stepanovPhi d' J (q ^ (2 * k)) N
      (∏ a ∈ A, (X - C (algebraMap (ZMod q) (GaloisField q (2 * k)) a)) ^ e'' a) g ≠ 0 := by
  let K := GaloisField q (2 * k)
  let Q := q ^ (2 * k)
  let f : K[X] := ∏ a ∈ A, (X - C (algebraMap (ZMod q) K a)) ^ e'' a
  let E := f.natDegree
  have hf_monic : f.Monic := monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C _).pow _
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  let B : Fin d' → (K[X])[X] := fun i => ∑ j : Fin J, C (g i j) * X ^ (j : ℕ)
  let C_poly : Fin d' → (K[X])[X] := fun i => B i * C (f ^ (d' - 1 - (i : ℕ)))
  let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C (algebraMap (ZMod q) K a))) ^ e'' a
  let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
  let M' : Matrix (Fin d') (Fin d') (K[X])[X] := Matrix.of fun r j =>
    if h : (j : ℕ) ≤ (r : ℕ) then C_poly ⟨(r : ℕ) - (j : ℕ), by omega⟩
    else c₀ * C_poly ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
  have hB_deg : ∀ i : Fin d', degX (B i) ≤ D_g - 1 := by
    intro i
    refine (degX_sum_le Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    refine (degX_mul_le _ _).trans ?_
    rw [degX_C, degX_X_pow, add_zero]
    have := hg_deg i j
    omega
  have hC_deg : ∀ i : Fin d', degX (C_poly i) + (i : ℕ) * E ≤ D_g + (d' - 1) * E := by
    intro i
    dsimp [C_poly]
    have h1 := degX_mul_le (B i) (C (f ^ (d' - 1 - (i : ℕ))))
    rw [degX_C] at h1
    have h2 : (f ^ (d' - 1 - (i : ℕ))).natDegree ≤ (d' - 1 - (i : ℕ)) * E := natDegree_pow_le
    have h3 := hB_deg i
    have hi : (i : ℕ) ≤ d' - 1 := by omega
    have hD_g : 0 < D_g := by obtain ⟨i₀, j₀, _⟩ := hg_ne0; have := hg_deg i₀ j₀; omega
    calc
      degX (B i * C (f ^ (d' - 1 - (i : ℕ)))) + (i : ℕ) * E
        ≤ (D_g - 1 + (d' - 1 - (i : ℕ)) * E) + (i : ℕ) * E := by gcongr; exact h1.trans (Nat.add_le_add h3 h2)
      _ = (D_g - 1) + ((d' - 1 - (i : ℕ)) + (i : ℕ)) * E := by ring
      _ = (D_g - 1) + (d' - 1) * E := by rw [Nat.sub_add_cancel hi]
      _ ≤ D_g + (d' - 1) * E := by omega
  have hdegX_fZ : degX f_Z = 0 := by
    dsimp [f_Z]
    have hle := degX_prod_le A fun a => (X - C (C (algebraMap (ZMod q) K a)) : (K[X])[X]) ^ e'' a
    have hterm : ∀ a ∈ A, degX ((X - C (C (algebraMap (ZMod q) K a)) : (K[X])[X]) ^ e'' a) = 0 := by
      intro a _
      induction e'' a with
      | zero => rw [pow_zero, ← C_1, degX_C, natDegree_one]
      | succ n ih =>
        rw [pow_succ]
        have := degX_mul_le ((X - C (C (algebraMap (ZMod q) K a)) : (K[X])[X]) ^ n)
          (X - C (C (algebraMap (ZMod q) K a)))
        rw [ih, degX_X_sub_C] at this
        omega
    have hsum0 : ∑ a ∈ A, degX ((X - C (C (algebraMap (ZMod q) K a)) : (K[X])[X]) ^ e'' a) = 0 :=
      Finset.sum_eq_zero fun a ha => hterm a ha
    omega
  have hc₀_deg : degX c₀ ≤ (d' - 1) * E := by
    dsimp [c₀]
    have h1 := degX_mul_le (C (f ^ (d' - 1))) f_Z
    rw [degX_C, hdegX_fZ, add_zero] at h1
    exact h1.trans natDegree_pow_le
  have hM'_deg : ∀ r j : Fin d', degX (M' r j) + (r : ℕ) * E ≤ D_g + (d' - 1) * E + (j : ℕ) * E := by
    intro r j
    dsimp [M']
    split_ifs with hjr
    · let idx : Fin d' := ⟨(r : ℕ) - (j : ℕ), by omega⟩
      have hi := hC_deg idx
      have hidx : (idx : ℕ) + (j : ℕ) = (r : ℕ) := by dsimp [idx]; omega
      calc
        degX (C_poly idx) + (r : ℕ) * E
          = degX (C_poly idx) + (idx : ℕ) * E + (j : ℕ) * E := by rw [← hidx]; ring
        _ ≤ D_g + (d' - 1) * E + (j : ℕ) * E := Nat.add_le_add_right hi _
    · let idx : Fin d' := ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
      have hi := hC_deg idx
      have h1 := degX_mul_le c₀ (C_poly idx)
      have hC_sub : degX (C_poly idx) ≤ D_g + (d' - 1) * E - (idx : ℕ) * E := by omega
      have hmul : degX c₀ + degX (C_poly idx) + (r : ℕ) * E ≤
          ((d' - 1) * E) + (D_g + (d' - 1) * E - (idx : ℕ) * E) + (r : ℕ) * E := by gcongr
      have hfin : (d' - 1) * E + (D_g + (d' - 1) * E - (idx : ℕ) * E) + (r : ℕ) * E ≤
          D_g + (d' - 1) * E + (j : ℕ) * E := by
        have hidx_eq : (idx : ℕ) + (j : ℕ) = (r : ℕ) + d' := by dsimp [idx]; omega
        have hle_i : (idx : ℕ) * E ≤ (d' - 1) * E := Nat.mul_le_mul_right E (by omega)
        have hsum1 : (d' - 1) * E + (r : ℕ) * E + E = (idx : ℕ) * E + (j : ℕ) * E := by
          calc
            (d' - 1) * E + (r : ℕ) * E + E = ((d' - 1) + 1 + (r : ℕ)) * E := by ring
            _ = ((r : ℕ) + d') * E := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d'), add_comm]
            _ = ((idx : ℕ) + (j : ℕ)) * E := by rw [← hidx_eq]
            _ = (idx : ℕ) * E + (j : ℕ) * E := by ring
        omega
      exact (Nat.add_le_add_right h1 _).trans (hmul.trans hfin)
  have hdet_deg : degX M'.det < Q := by
    rw [Matrix.det_apply]
    refine (degX_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (pow_pos hq.pos (2 * k))]
    intro σ _
    refine (degX_smul_int _ _).trans_lt ?_
    have hprod_le : degX (∏ r : Fin d', M' (σ r) r) ≤ d' * (D_g + (d' - 1) * E) := by
      have h1 := degX_prod_le (Finset.univ : Finset (Fin d')) fun r => M' (σ r) r
      have h2 : ∑ r : Fin d', (degX (M' (σ r) r) + (σ r : ℕ) * E) ≤
          ∑ r : Fin d', (D_g + (d' - 1) * E + (r : ℕ) * E) :=
        Finset.sum_le_sum fun r _ => hM'_deg (σ r) r
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
      have hperm : ∑ r : Fin d', ((σ r : ℕ) * E) = ∑ r : Fin d', ((r : ℕ) * E) :=
        Equiv.sum_comp σ (fun r : Fin d' => (r : ℕ) * E)
      rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have hsum_deg : ∑ r : Fin d', degX (M' (σ r) r) ≤ d' * (D_g + (d' - 1) * E) := by omega
      exact h1.trans hsum_deg
    exact hprod_le.trans_lt hdeg_lt
  intro hPhi0
  have hev_c₀ : evQ Q c₀ = (f * f ^ N) ^ d' := by
    dsimp [c₀]
    rw [map_mul]
    have h1 : evQ Q (C (f ^ (d' - 1))) = f ^ (d' - 1) := by simp [evQ]
    have h2 : evQ Q f_Z = f ^ Q := by
      have hcomp : evQ Q f_Z = f.comp (X ^ Q) := by
        dsimp [f_Z, f]
        rw [map_prod, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [map_pow, map_sub, pow_comp, sub_comp]
        simp [evQ, coe_eval₂RingHom]
      rw [hcomp]
      exact (poly_pow_Q_eq_comp hq hk A e'').symm
    rw [h1, h2, ← pow_add]
    have hexp : (d' - 1) + Q = (1 + N) * d' := by
      have hQ1 : 1 ≤ Q := Nat.one_le_pow (2 * k) q hq.pos
      have hmul : (1 + N) * d' = d' + N * d' := by ring
      omega
    rw [hexp, mul_comm (1 + N) d', pow_mul, pow_add, pow_one, mul_pow, ← pow_mul, mul_comm d' N, pow_mul]
  let w : K[X] := f * f ^ N
  have hw_pow : w ^ d' = evQ Q c₀ := hev_c₀.symm
  have hlin : ∑ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) = 0 := by
    have hterm : ∀ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) =
        f ^ (d' - 1) * ((∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) := by
      intro i
      dsimp [C_poly, B, w]
      rw [map_mul, map_sum]
      have hC : evQ Q (C (f ^ (d' - 1 - (i : ℕ)))) = f ^ (d' - 1 - (i : ℕ)) := by
        simp [evQ, coe_eval₂RingHom]
      have hterm_j : ∀ j : Fin J, evQ Q (C (g i j) * X ^ (j : ℕ)) = g i j * X ^ ((j : ℕ) * Q) := by
        intro j
        rw [map_mul, map_pow]
        simp [evQ, coe_eval₂RingHom, ← pow_mul, mul_comm Q (j : ℕ)]
      simp_rw [hterm_j, hC]
      rw [mul_pow, ← pow_mul f N (i : ℕ), mul_comm N (i : ℕ)]
      have hi_le : (i : ℕ) ≤ d' - 1 := by omega
      calc
        (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ (d' - 1 - (i : ℕ)) *
            (f ^ (i : ℕ) * f ^ ((i : ℕ) * N))
          = (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) *
              ((f ^ (d' - 1 - (i : ℕ)) * f ^ (i : ℕ)) * f ^ ((i : ℕ) * N)) := by ring
        _ = (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) *
              (f ^ (d' - 1) * f ^ ((i : ℕ) * N)) := by
            rw [← pow_add, Nat.sub_add_cancel hi_le]
        _ = f ^ (d' - 1) * ((∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) := by
            ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hPhi_rew : (∑ i : Fin d', (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) =
        stepanovPhi d' J Q N f g := by
      unfold stepanovPhi
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hPhi_rew, hPhi0, mul_zero]
  let v : Fin d' → K[X] := fun r => w ^ (r : ℕ)
  have hM'_ev_v : ((evQ Q).mapMatrix M'.transpose).mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Pi.zero_apply, v]
    have hmul_j : (∑ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ)) * w ^ (j : ℕ) = 0 := by
      rw [hlin, zero_mul]
    rw [Finset.sum_mul] at hmul_j
    let termFn : Fin d' → K[X] := fun i =>
      if (i : ℕ) + (j : ℕ) < d' then evQ Q (C_poly i) * w ^ ((i : ℕ) + (j : ℕ))
      else evQ Q c₀ * evQ Q (C_poly i) * w ^ ((i : ℕ) + (j : ℕ) - d')
    have hterm_eq : ∀ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) * w ^ (j : ℕ) = termFn i := by
      intro i
      dsimp [termFn]
      split_ifs with hlt
      · rw [mul_assoc, ← pow_add]
      · have hexp : (i : ℕ) + (j : ℕ) = d' + ((i : ℕ) + (j : ℕ) - d') := by omega
        conv_lhs => rw [mul_assoc, ← pow_add, hexp, pow_add, hw_pow]
        ring
    simp_rw [hterm_eq] at hmul_j
    have hsum_rot : ∑ r : Fin d', evQ Q (M' r j) * w ^ (r : ℕ) = ∑ i : Fin d', termFn i := by
      refine Fintype.sum_equiv (finRot d' j).symm _ _ fun r => ?_
      dsimp only [finRot, Equiv.coe_fn_symm_mk, M', Matrix.of_apply, termFn]
      by_cases h1 : (j : ℕ) ≤ (r : ℕ)
      · have heq : (r : ℕ) - (j : ℕ) + (j : ℕ) = (r : ℕ) := Nat.sub_add_cancel h1
        simp only [h1, dite_true, Fin.val_mk, heq, r.2, ite_true]
      · have h2 : ¬ (r : ℕ) + d' - (j : ℕ) + (j : ℕ) < d' := by omega
        have heq : (r : ℕ) + d' - (j : ℕ) + (j : ℕ) - d' = (r : ℕ) := by omega
        simp only [h1, dite_false, Fin.val_mk]
        simp only [h2, ite_false, heq, map_mul, mul_assoc]
    rw [hsum_rot, hmul_j]
  have hdet_ev0 : evQ Q M'.det = 0 := by
    have hdetT : ((evQ Q).mapMatrix M'.transpose).det = 0 := by
      have hadj := Matrix.adjugate_mul ((evQ Q).mapMatrix M'.transpose)
      have hmul := congrArg (fun M => (M.mulVec v) ⟨0, by omega⟩) hadj
      rw [← Matrix.mulVec_mulVec, hM'_ev_v, Matrix.mulVec_zero, Pi.zero_apply] at hmul
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, v, pow_zero,
        mul_one] using hmul.symm
    have hmap_det : ((evQ Q).mapMatrix M'.transpose).det = evQ Q M'.det := by
      rw [← RingHom.map_det, Matrix.det_transpose]
    exact hmap_det.symm.trans hdetT
  have hH0 : M'.det = 0 := evQ_eq_zero_imp (pow_pos hq.pos (2 * k)) hdet_deg hdet_ev0
  let L := FractionRing K[X]
  let F₁ := FractionRing L[X]
  let φ₁ : K[X] →+* L := algebraMap K[X] L
  let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
  let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
  let φ : (K[X])[X] →+* F₁ := φ₃.comp φ₂
  have hdet_F₁ : (φ.mapMatrix M').det = 0 := by
    rw [← RingHom.map_det, hH0, map_zero]
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet_F₁
  obtain ⟨u, hu_ne0, hu_mul⟩ := hdet_F₁
  have hC_ne0 : ∃ i : Fin d', φ (C_poly i) ≠ 0 := by
    obtain ⟨i₀, j₀, hg_ne⟩ := hg_ne0
    have hφ_inj : Function.Injective φ := (IsFractionRing.injective L[X] F₁).comp
      (Polynomial.map_injective φ₁ (IsFractionRing.injective K[X] L))
    refine ⟨i₀, fun h0 => ?_⟩
    have hC0 : C_poly i₀ = 0 := hφ_inj (h0.trans (map_zero φ).symm)
    have hB0 : B i₀ = 0 := by
      dsimp [C_poly] at hC0
      have hfpow : (C (f ^ (d' - 1 - (i₀ : ℕ))) : (K[X])[X]) ≠ 0 := by
        rw [C_ne_zero]; exact pow_ne_zero _ hf_ne0
      exact (mul_eq_zero.mp hC0).resolve_right hfpow
    have hcoeff := congrArg (fun p : (K[X])[X] => p.coeff (j₀ : ℕ)) hB0
    dsimp [B] at hcoeff
    rw [coeff_finset_sum', Finset.sum_eq_single j₀] at hcoeff
    · simp only [coeff_C_mul_X_pow, ite_true] at hcoeff
      exact hg_ne hcoeff
    · intro j _ hjj₀
      have hne : (j₀ : ℕ) ≠ (j : ℕ) := fun h => hjj₀ (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hM_eq : φ.mapMatrix M' = Matrix.of fun r j : Fin d' =>
      if h : (j : ℕ) ≤ (r : ℕ) then φ (C_poly ⟨(r : ℕ) - (j : ℕ), by omega⟩)
      else φ c₀ * φ (C_poly ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩) := by
    ext r j
    dsimp [M']
    by_cases h1 : (j : ℕ) ≤ (r : ℕ)
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h1, dite_true]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h1, dite_false, map_mul]
  rw [hM_eq] at hu_mul
  obtain ⟨Q_C, Q_U, hQC_ne0, hQU_ne0, hQC_deg, hQU_deg, hdvd_PW⟩ :=
    circulant_matrix_det_zero_dvd hd'2 (φ c₀) (fun i => φ (C_poly i)) hC_ne0 u hu_ne0 hu_mul
  have hPW_irr : Irreducible ((X : F₁[X]) ^ d' - C (φ c₀)) :=
    poly_W_pow_sub_C_irreducible hq hk d' hd'2 hd'_dvd A e'' hgcd
  have hPW_prime : Prime ((X : F₁[X]) ^ d' - C (φ c₀)) := hPW_irr.prime
  rcases hPW_prime.dvd_or_dvd hdvd_PW with hdiv1 | hdiv2
  · have hle := natDegree_le_of_dvd hdiv1 hQC_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega
  · have hle := natDegree_le_of_dvd hdiv2 hQU_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega

end NormMatrixNonvanishing

section RootCountingAndMain

lemma dvd_pow_of_hasseDeriv_eq_zero {K : Type*} [Field K] {Φ : K[X]} {x : K} {M : ℕ}
    (hderiv : ∀ b < M, (hasseDeriv b Φ).eval x = 0) :
    (X - C x) ^ M ∣ Φ := by
  have hcomp : Polynomial.X ^ M ∣ taylor x Φ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro b hb
    rw [taylor_coeff]
    exact hderiv b hb
  rcases hcomp with ⟨q, hq⟩
  have hid := congrArg (fun p : K[X] => p.comp (X - C x)) hq
  have hL : (taylor x Φ).comp (X - C x) = Φ := by
    dsimp [taylor]
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [hL, mul_comp, pow_comp, X_comp] at hid
  exact ⟨q.comp (X - C x), hid⟩

lemma stepanov_param_ineqs {E d' R : ℕ} (hd'2 : 2 ≤ d')
    (hR_big : 100 * (E + 2) ^ 2 * d' ^ 2 ≤ R) :
    0 < (R * R) / (4 * d' * (E + 2)) ∧
    0 < R / d' + 8 * (E + 2) ^ 2 * d' ∧
    R * ((R * R) / (4 * d' * (E + 2)) + R * E + (R / d' + 8 * (E + 2) ^ 2 * d')) <
      d' * (R / d' + 8 * (E + 2) ^ 2 * d') * ((R * R) / (4 * d' * (E + 2))) ∧
    d' * ((R * R) / (4 * d' * (E + 2)) + (d' - 1) * E) < R * R := by
  set Q := R * R
  set K₁ := 8 * (E + 2) ^ 2 * d'
  set J := R / d' + K₁
  set D_g := Q / (4 * d' * (E + 2))
  have hE2_le : E + 2 ≤ (E + 2) ^ 2 := by
    calc E + 2 = (E + 2) * 1 := (mul_one _).symm
      _ ≤ (E + 2) * (E + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (E + 2) ^ 2 := (sq _).symm
  have hd_le : d' ≤ d' ^ 2 := by
    calc d' = d' * 1 := (mul_one _).symm
      _ ≤ d' * d' := Nat.mul_le_mul_left _ (by omega)
      _ = d' ^ 2 := (sq _).symm
  have hE2_ge4 : 4 ≤ (E + 2) ^ 2 := by
    have : 2 * 2 ≤ (E + 2) * (E + 2) := Nat.mul_le_mul (by omega) (by omega)
    simpa [sq] using this
  have hd_ge4 : 4 ≤ d' ^ 2 := by
    have : 2 * 2 ≤ d' * d' := Nat.mul_le_mul hd'2 hd'2
    simpa [sq] using this
  have hR_ge1600 : 1600 ≤ R := by
    have h1 : 100 * 4 * 4 ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr
    omega
  have hR_le_Q : R ≤ Q := by
    change R ≤ R * R
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * R := Nat.mul_le_mul_left R (by omega)
  have h100_le_R : 100 * (E + 2) * d' ≤ R := by
    have h1 : 100 * (E + 2) * d' ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr
    exact h1.trans hR_big
  have h8_le_R : 8 * d' * (E + 2) ≤ R := by
    have h1 : 8 * d' * (E + 2) = 8 * (E + 2) * d' := by ring
    have h2 : 8 * (E + 2) * d' ≤ 100 * (E + 2) * d' := by gcongr; norm_num
    exact (h1.le.trans h2).trans h100_le_R
  have h4_le_Q : 4 * d' * (E + 2) ≤ Q := by
    have : 4 * d' * (E + 2) ≤ 8 * d' * (E + 2) := by
      have : 4 * (d' * (E + 2)) ≤ 8 * (d' * (E + 2)) := Nat.mul_le_mul_right _ (by norm_num)
      linarith
    exact (this.trans h8_le_R).trans hR_le_Q
  have hD_g_pos : 0 < D_g := Nat.div_pos h4_le_Q (by positivity)
  have hK₁_pos : 0 < K₁ := by positivity
  have hJ_pos : 0 < J := Nat.add_pos_right _ hK₁_pos
  have hdim_lt : R * (D_g + R * E + J) < d' * J * D_g := by
    have h1 : R < d' * (R / d') + d' := by
      have hdm := Nat.div_add_mod R d'
      have hmod := Nat.mod_lt R (by omega : 0 < d')
      omega
    have hdK1 : d' * K₁ = 8 * ((E + 2) ^ 2 * d' ^ 2) := by
      change d' * (8 * (E + 2) ^ 2 * d') = _; ring
    have hd_le_big : d' ≤ (E + 2) ^ 2 * d' ^ 2 := by
      calc d' = 1 * d' := (one_mul d').symm
        _ ≤ (E + 2) ^ 2 * d' ^ 2 := Nat.mul_le_mul (by omega) hd_le
    have hK₁_d' : 7 * (E + 2) ^ 2 * d' ^ 2 ≤ d' * K₁ - d' := by
      have h7 : 7 * (E + 2) ^ 2 * d' ^ 2 = 7 * ((E + 2) ^ 2 * d' ^ 2) := by ring
      omega
    have hdJ_eq : d' * J = d' * (R / d') + d' * K₁ := Nat.mul_add d' (R / d') K₁
    have hdJM : 7 * (E + 2) ^ 2 * d' ^ 2 ≤ d' * J - R := by omega
    have hQ_div : Q ≤ 4 * d' * (E + 2) * D_g + 4 * d' * (E + 2) := by
      have hdm := Nat.div_add_mod Q (4 * d' * (E + 2))
      have hmod := Nat.mod_lt Q (by positivity : 0 < 4 * d' * (E + 2))
      change 4 * d' * (E + 2) * D_g + Q % (4 * d' * (E + 2)) = Q at hdm
      omega
    have h8_le_Q : 8 * d' * (E + 2) ≤ Q := h8_le_R.trans hR_le_Q
    have hD_g_lb : Q / 2 ≤ 4 * d' * (E + 2) * D_g := by
      have h2 : 2 * (4 * d' * (E + 2)) = 8 * d' * (E + 2) := by ring
      omega
    have hJ_le : J ≤ R := by
      have h1' : R / d' ≤ R / 2 := Nat.div_le_div_left hd'2 (by omega)
      have h2' : 8 * K₁ ≤ R := by
        have hmul : 8 * K₁ = 64 * (E + 2) ^ 2 * d' := by change 8 * (8 * (E + 2) ^ 2 * d') = _; ring
        have hle : 64 * (E + 2) ^ 2 * d' ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by
          calc 64 * (E + 2) ^ 2 * d' ≤ 100 * (E + 2) ^ 2 * d' := by gcongr; norm_num
            _ ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := Nat.mul_le_mul_left _ hd_le
        exact (hmul.le.trans hle).trans hR_big
      omega
    have hLHS : R * (R * E + J) ≤ (E + 2) * Q := by
      calc
        R * (R * E + J) ≤ R * (R * E + R) := by gcongr
        _ = (E + 1) * Q := by change _ = (E + 1) * (R * R); ring
        _ ≤ (E + 2) * Q := Nat.mul_le_mul_right Q (by omega)
    have hRHS : (E + 2) * Q < (d' * J - R) * D_g := by
      have hmul1 : 7 * (E + 2) * d' * (4 * d' * (E + 2) * D_g) =
          4 * (7 * (E + 2) ^ 2 * d' ^ 2 * D_g) := by ring
      have hQ_ge16 : 16 ≤ Q := (by norm_num : 16 ≤ 1600).trans (hR_ge1600.trans hR_le_Q)
      have h4Q_lt : 4 * Q < 14 * (Q / 2) := by omega
      have h14_le : 14 * (Q / 2) ≤ 7 * d' * (Q / 2) := by
        have : 14 ≤ 7 * d' := by omega
        exact Nat.mul_le_mul_right (Q / 2) this
      have hmul2 : (E + 2) * Q * 4 < 7 * (E + 2) * d' * (Q / 2) := by
        have hL : (E + 2) * Q * 4 = (E + 2) * (4 * Q) := by ring
        have hR : 7 * (E + 2) * d' * (Q / 2) = (E + 2) * (7 * d' * (Q / 2)) := by ring
        rw [hL, hR]
        exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h4Q_lt h14_le) (by omega)
      have hmul3 : 7 * (E + 2) * d' * (Q / 2) ≤ 7 * (E + 2) * d' * (4 * d' * (E + 2) * D_g) :=
        Nat.mul_le_mul_left _ hD_g_lb
      have hmul4 : 7 * (E + 2) ^ 2 * d' ^ 2 * D_g ≤ (d' * J - R) * D_g :=
        Nat.mul_le_mul_right D_g hdJM
      omega
    have hR_le_dJ : R ≤ d' * J := by
      have hd_le_dK : d' ≤ d' * K₁ := Nat.le_mul_of_pos_right d' hK₁_pos
      omega
    have hsub_mul : (d' * J - R) * D_g = d' * J * D_g - R * D_g := Nat.sub_mul _ _ _
    have hRD_le : R * D_g ≤ d' * J * D_g := Nat.mul_le_mul_right D_g hR_le_dJ
    have hdist : R * (D_g + R * E + J) = R * D_g + R * (R * E + J) := by ring
    omega
  have hdeg_lt : d' * (D_g + (d' - 1) * E) < Q := by
    have h1 : d' * D_g ≤ Q / 4 := by
      have hmul_le : (4 * d' * (E + 2)) * D_g ≤ Q := Nat.mul_div_le Q _
      have h4_le : 4 * (d' * D_g) ≤ (4 * d' * (E + 2)) * D_g := by
        have h1' : 4 * (d' * D_g) = (4 * d' * 1) * D_g := by ring
        rw [h1']
        exact Nat.mul_le_mul_right D_g (Nat.mul_le_mul_left (4 * d') (by omega))
      omega
    have h2 : d' * ((d' - 1) * E) ≤ R := by
      have hle1 : d' * ((d' - 1) * E) ≤ d' ^ 2 * (E + 2) := by
        have ha : (d' - 1) * E ≤ d' * (E + 2) := Nat.mul_le_mul (Nat.sub_le d' 1) (by omega)
        calc d' * ((d' - 1) * E) ≤ d' * (d' * (E + 2)) := Nat.mul_le_mul_left d' ha
          _ = d' ^ 2 * (E + 2) := by ring
      have hle2 : d' ^ 2 * (E + 2) ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by
        calc d' ^ 2 * (E + 2) = 1 * (E + 2) * d' ^ 2 := by ring
          _ ≤ 100 * (E + 2) ^ 2 * d' ^ 2 := by gcongr; norm_num
      exact (hle1.trans hle2).trans hR_big
    have hR_le_half : R ≤ Q / 2 := by
      have h2R : 2 * R ≤ Q := by
        change 2 * R ≤ R * R
        exact Nat.mul_le_mul_right R (by omega)
      omega
    have hdist : d' * (D_g + (d' - 1) * E) = d' * D_g + d' * ((d' - 1) * E) := by ring
    have hQ4 : Q / 4 + Q / 2 < Q := by
      have : 4 ≤ Q := (by norm_num : 4 ≤ 1600).trans (hR_ge1600.trans hR_le_Q)
      omega
    omega
  exact ⟨hD_g_pos, hJ_pos, hdim_lt, hdeg_lt⟩

lemma stepanov_final_real_bound {Q R d' D_g N E J K₁ Sc Acard : ℕ}
    (hQ_eq : Q = R * R) (hd'2 : 2 ≤ d') (hR1 : 1 ≤ R) (hE_le : E ≤ Acard * d')
    (hK₁ : K₁ = 8 * (E + 2) ^ 2 * d') (hJ : J = R / d' + K₁)
    (hD_le_Q : D_g ≤ Q) (hNd' : N * d' = Q - 1)
    (hM_mul_le : R * Sc ≤ D_g + (d' - 1) * N * E + (J - 1) * Q) :
    (Sc : ℝ) ≤ (Q : ℝ) / (d' : ℝ) +
      ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) * (R : ℝ) := by
  have hQ_R : (Q : ℝ) = (R : ℝ) ^ 2 := by
    rw [hQ_eq]; push_cast; ring
  have hM_mulR : (R : ℝ) * (Sc : ℝ) ≤
      (D_g : ℝ) + ((d' - 1) * N * E : ℕ) + ((J - 1) * Q : ℕ) := by
    exact_mod_cast hM_mul_le
  have hD_le : (D_g : ℝ) ≤ (R : ℝ) ^ 2 := by
    have : (D_g : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hD_le_Q
    linarith
  have hN_le : (((d' - 1) * N * E : ℕ) : ℝ) ≤ (E : ℝ) * (R : ℝ) ^ 2 := by
    have h1 : (d' - 1) * N ≤ Q := by
      calc (d' - 1) * N ≤ d' * N := Nat.mul_le_mul_right N (by omega)
        _ = N * d' := mul_comm _ _
        _ ≤ Q := by rw [hNd']; omega
    have h2 : (((d' - 1) * N * E : ℕ) : ℝ) ≤ (Q : ℝ) * (E : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right E h1
    nlinarith
  have hJ_le : (((J - 1) * Q : ℕ) : ℝ) ≤
      (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + (K₁ : ℝ) * (R : ℝ) ^ 2 := by
    have h1 : J - 1 ≤ R / d' + K₁ := by omega
    have h2 : (((J - 1 : ℕ) : ℝ)) ≤ ((R / d' : ℕ) : ℝ) + (K₁ : ℝ) := by exact_mod_cast h1
    have hd'_posR : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
    have hdiv_le : ((R / d' : ℕ) : ℝ) ≤ (R : ℝ) / (d' : ℝ) := by
      rw [le_div_iff₀ hd'_posR]
      exact_mod_cast Nat.div_mul_le_self R d'
    have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    calc
      (((J - 1) * Q : ℕ) : ℝ) = ((J - 1 : ℕ) : ℝ) * (Q : ℝ) := by push_cast; ring
      _ ≤ ((R : ℝ) / (d' : ℝ) + (K₁ : ℝ)) * (Q : ℝ) := by gcongr; linarith
      _ = (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + (K₁ : ℝ) * (Q : ℝ) := by ring
      _ = (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + (K₁ : ℝ) * (R : ℝ) ^ 2 := by rw [hQ_R]
  have hK_le : (K₁ : ℝ) + (E : ℝ) + 1 ≤
      ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) := by
    have hK1_le : K₁ ≤ 8 * (Acard * d' + 2) ^ 2 * d' := by rw [hK₁]; gcongr
    have : K₁ + E + 1 ≤ 8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 := by omega
    exact_mod_cast this
  have hS_bound : (R : ℝ) * (Sc : ℝ) ≤
      (R : ℝ) * ((Q : ℝ) / (d' : ℝ) +
        ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) * (R : ℝ)) := by
    calc
      (R : ℝ) * (Sc : ℝ)
        ≤ (D_g : ℝ) + ((d' - 1) * N * E : ℕ) + ((J - 1) * Q : ℕ) := hM_mulR
      _ ≤ (R : ℝ) ^ 2 + (E : ℝ) * (R : ℝ) ^ 2 +
            ((R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + (K₁ : ℝ) * (R : ℝ) ^ 2) := by linarith
      _ = (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) + ((K₁ : ℝ) + (E : ℝ) + 1) * (R : ℝ) ^ 2 := by ring
      _ ≤ (R : ℝ) * ((Q : ℝ) / (d' : ℝ)) +
            ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) * (R : ℝ) ^ 2 := by gcongr
      _ = (R : ℝ) * ((Q : ℝ) / (d' : ℝ) +
            ((8 * (Acard * d' + 2) ^ 2 * d' + Acard * d' + 2 : ℕ) : ℝ) * (R : ℝ)) := by ring
  have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  exact le_of_mul_le_mul_left hS_bound hR_posR

lemma coset_card_upper_of_stepanov {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (hd'2 : 2 ≤ orderOf χ')
    (hd'_dvd : orderOf χ' ∣ q - 1) (A : Finset (ZMod q)) (e'' : ZMod q → ℕ)
    (he''_le : ∀ a ∈ A, e'' a ≤ orderOf χ')
    (hgcd : Nat.gcd (orderOf χ') (A.gcd e'') = 1)
    (hk_big : 100 * (A.card * orderOf χ' + 2) ^ 2 * (orderOf χ') ^ 2 ≤ q ^ k)
    (c : GaloisField q (2 * k)) :
    ((Finset.univ.filter fun x : GaloisField q (2 * k) =>
      (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q (2 * k)) a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - algebraMap (ZMod q) (GaloisField q (2 * k)) a) ^ e'' a) ^
        ((q ^ (2 * k) - 1) / orderOf χ') = c).card : ℝ) ≤
      (q ^ (2 * k) : ℝ) / (orderOf χ' : ℝ) +
        (8 * (A.card * orderOf χ' + 2) ^ 2 * orderOf χ' + A.card * orderOf χ' + 2 : ℕ) *
          (q : ℝ) ^ k := by
  let K := GaloisField q (2 * k)
  let Q := q ^ (2 * k)
  let R := q ^ k
  let d' := orderOf χ'
  let N := (Q - 1) / d'
  let f : K[X] := ∏ a ∈ A, (X - C (algebraMap (ZMod q) K a)) ^ e'' a
  let E := f.natDegree
  have hE_le : E ≤ A.card * d' := by
    dsimp [E, f]
    refine (natDegree_prod_le _ _).trans ?_
    calc
      ∑ a ∈ A, ((X - C (algebraMap (ZMod q) K a) : K[X]) ^ e'' a).natDegree
        ≤ ∑ a ∈ A, e'' a := Finset.sum_le_sum fun a _ =>
            (natDegree_pow_le).trans (by simp)
      _ ≤ ∑ _a ∈ A, d' := Finset.sum_le_sum fun a ha => he''_le a ha
      _ = A.card * d' := by simp
  have hQ_eq : Q = R * R := by dsimp [Q, R]; rw [two_mul, pow_add]
  have hR_big : 100 * (E + 2) ^ 2 * d' ^ 2 ≤ R := by
    have hE' : E + 2 ≤ A.card * d' + 2 := by omega
    calc
      100 * (E + 2) ^ 2 * d' ^ 2 ≤ 100 * (A.card * d' + 2) ^ 2 * d' ^ 2 := by gcongr
      _ ≤ R := hk_big
  let M := R
  let K₁ := 8 * (E + 2) ^ 2 * d'
  let J := M / d' + K₁
  let D_g := Q / (4 * d' * (E + 2))
  have hd_dvd_Q : d' ∣ Q - 1 := hd'_dvd.trans (sub_dvd_pow_sub_one_nat q (2 * k) hq.pos)
  have hNd' : N * d' = Q - 1 := Nat.div_mul_cancel hd_dvd_Q
  have hM_ge1 : 1 ≤ M := Nat.one_le_pow k q hq.pos
  have hparams := stepanov_param_ineqs (E := E) (d' := d') (R := R) hd'2 hR_big
  have hD_g_pos : 0 < D_g := by dsimp [D_g]; rw [hQ_eq]; exact hparams.1
  have hJ_pos : 0 < J := hparams.2.1
  have hdim_lt : M * (D_g + M * E + J) < d' * J * D_g := by
    dsimp [D_g, M, J, K₁]; rw [hQ_eq]; exact hparams.2.2.1
  obtain ⟨g, hg_ne0, hg_deg, hg_zero⟩ :=
    exists_nonzero_stepanov_coeff hd'2 hM_ge1 hD_g_pos hJ_pos f c hdim_lt
  have hdeg_lt : d' * (D_g + (d' - 1) * E) < Q := by
    dsimp [D_g]; rw [hQ_eq]; exact hparams.2.2.2
  have hPhi_ne0 : stepanovPhi d' J Q N f g ≠ 0 :=
    stepanovPhi_ne_zero hq hk d' J D_g N hd'2 hd'_dvd A e'' hgcd hNd' hdeg_lt g hg_ne0 hg_deg
  have hcharK : CharP K q := (Algebra.charP_iff (ZMod q) K q).mp (ZMod.charP q)
  have hQ_pow : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m := ⟨2 * k, by omega, rfl⟩
  have hMN : M ≤ N := by
    have hq_ge3 : 3 ≤ q := by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd'_dvd
      omega
    have hq_le_R : q ≤ R := Nat.le_self_pow (by omega) q
    have hd'_lt_R : d' ≤ R - 1 := by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd'_dvd
      omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [hQ_eq]
    have hRd : R * d' ≤ R * (R - 1) := Nat.mul_le_mul_left R hd'_lt_R
    have hR1 : R * (R - 1) = R * R - R := Nat.mul_sub_one R R
    dsimp [M]
    omega
  let S_c := Finset.univ.filter fun x : K => f.eval x ≠ 0 ∧ (f.eval x) ^ N = c
  have hS_eq : S_c = Finset.univ.filter fun x : K =>
      (∏ a ∈ A, (x - algebraMap (ZMod q) K a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - algebraMap (ZMod q) K a) ^ e'' a) ^ ((q ^ (2 * k) - 1) / orderOf χ') = c := by
    ext x
    simp [S_c, f, N, Q, d', eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  rw [← hS_eq]
  let Φ := stepanovPhi d' J Q N f g
  have hroot_mult : ∀ x ∈ S_c, M ≤ Φ.rootMultiplicity x := by
    intro x hx
    have hfx_ne0 : f.eval x ≠ 0 := (Finset.mem_filter.mp hx).2.1
    have hfc : (f.eval x) ^ N = c := (Finset.mem_filter.mp hx).2.2
    have hxQ : x ^ Q = x := by
      have hc : Fintype.card K = Q := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q (2 * k) (by omega)
      rw [← hc]
      exact FiniteField.pow_card x
    have hderiv0 : ∀ b < M, (hasseDeriv b Φ).eval x = 0 := by
      intro b hb
      have hMQ : M < Q := by
        have h2R : 2 ≤ R := hq.two_le.trans (Nat.le_self_pow (by omega) q)
        have hlt : R * 1 < R * R := Nat.mul_lt_mul_of_pos_left (by omega) hM_ge1
        dsimp [M]; rw [hQ_eq]; omega
      have hid := stepanovP_eval_eq q hQ_pow (hb.trans hMQ) (hb.le.trans hMN) f c g hxQ hfc
      rw [hg_zero b hb, eval_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero b hfx_ne0)
    have hdvd_M : (X - C x) ^ M ∣ Φ := dvd_pow_of_hasseDeriv_eq_zero hderiv0
    exact (le_rootMultiplicity_iff hPhi_ne0).mpr hdvd_M
  have hsum_mult : M * S_c.card ≤ Φ.roots.card := by
    have hcount_le : ∀ (m : Multiset K) (T : Finset K), ∑ x ∈ T, m.count x ≤ m.card := by
      intro m T
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a m ih =>
        rw [Multiset.card_cons]
        have hsplit : ∑ x ∈ T, (a ::ₘ m).count x =
            (if a ∈ T then 1 else 0) + ∑ x ∈ T, m.count x := by
          have hterm : ∀ x ∈ T, (a ::ₘ m).count x =
              (if x = a then 1 else 0) + m.count x := by
            intro x _
            by_cases hxa : x = a
            · subst hxa; simp [Multiset.count_cons_self]; omega
            · simp [Multiset.count_cons_of_ne hxa, hxa]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hsplit]
        split_ifs <;> omega
    calc
      M * S_c.card = ∑ _x ∈ S_c, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ S_c, Φ.rootMultiplicity x := Finset.sum_le_sum fun x hx => hroot_mult x hx
      _ = ∑ x ∈ S_c, Φ.roots.count x := by simp [Polynomial.count_roots]
      _ ≤ Φ.roots.card := hcount_le Φ.roots S_c
  have hPhi_deg : Φ.natDegree ≤ D_g + (d' - 1) * N * E + (J - 1) * Q := by
    unfold Φ stepanovPhi
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    have hg1 : (g i j).natDegree ≤ D_g := (hg_deg i j).le
    have hf1 : (f ^ ((i : ℕ) * N)).natDegree ≤ (d' - 1) * N * E := by
      refine natDegree_pow_le.trans ?_
      have hi : (i : ℕ) ≤ d' - 1 := by omega
      exact Nat.mul_le_mul_right E (Nat.mul_le_mul_right N hi)
    have hx1 : ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree ≤ (J - 1) * Q := by
      refine (natDegree_X_pow_le _).trans ?_
      have hj : (j : ℕ) ≤ J - 1 := by omega
      exact Nat.mul_le_mul_right Q hj
    calc
      (g i j * f ^ ((i : ℕ) * N) * X ^ ((j : ℕ) * Q)).natDegree
        ≤ (g i j * f ^ ((i : ℕ) * N)).natDegree + ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree :=
            natDegree_mul_le
      _ ≤ (g i j).natDegree + (f ^ ((i : ℕ) * N)).natDegree +
            ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ D_g + (d' - 1) * N * E + (J - 1) * Q := by gcongr
  have hM_mul_le : R * S_c.card ≤ D_g + (d' - 1) * N * E + (J - 1) * Q :=
    hsum_mult.trans ((Polynomial.card_roots' Φ).trans hPhi_deg)
  simpa [Q, R, d', Nat.cast_pow] using
    stepanov_final_real_bound hQ_eq hd'2 hM_ge1 hE_le rfl rfl (Nat.div_le_self Q _) hNd' hM_mul_le

theorem weil_poly_char_sum {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {A : Finset (ZMod q)} (hA : A.Nonempty)
    (e : ZMod q → ℕ) (hnot : ¬ (∀ a ∈ A, orderOf χ ∣ e a)) :
    ‖∑ x : ZMod q, χ (∏ a ∈ A, (x - a) ^ e a)‖ ≤
      ((A.card : ℝ) - 1) * Real.sqrt (q : ℝ) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨χ', e'', hd'2, hd'_dvd, he''_le, hgcd, hnot'', hχ_eq⟩ :=
    reduce_char_and_exp hq hχ hA e hnot
  have hrew : (∑ x : ZMod q, χ (∏ a ∈ A, (x - a) ^ e a)) =
      ∑ x : ZMod q, χ' (∏ a ∈ A, (x - a) ^ e'' a) :=
    Finset.sum_congr rfl fun x _ => hχ_eq x
  rw [hrew]
  refine norm_charSum_le_of_even_power_bound hq χ' A hA e'' hnot'' ?_
  let d' := orderOf χ'
  let k₀ := max 1 (100 * (A.card * d' + 2) ^ 2 * d' ^ 2)
  let C₀ : ℝ := ((8 * (A.card * d' + 2) ^ 2 * d' + A.card * d' + 2 : ℕ) : ℝ)
  let C : ℝ := (d' : ℝ) ^ 2 * C₀ + (d' : ℝ) * (A.card : ℝ)
  refine ⟨k₀, C, by positivity, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  have hk_big : 100 * (A.card * d' + 2) ^ 2 * d' ^ 2 ≤ q ^ k := by
    have h1 : 100 * (A.card * d' + 2) ^ 2 * d' ^ 2 ≤ k := (le_max_right 1 _).trans hk
    have h2 : k < 2 ^ k := Nat.lt_pow_self (by norm_num : 1 < 2)
    have h3 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
    omega
  exact galoisCharSum_le_of_coset_upper hq hk1 χ' hd'2 hd'_dvd A e'' C₀ (by positivity)
    (fun c _ => coset_card_upper_of_stepanov hq hk1 χ' hd'2 hd'_dvd A e'' he''_le hgcd hk_big c)

end RootCountingAndMain

end

end GammaProg.StepanovAux

end
