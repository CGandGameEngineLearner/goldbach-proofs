import Mathlib

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.BlueFareyBjs

/-- Weighted sieve survivor sum: keep the elements of `A` which avoid every
forbidden residue indexed by `Q`, with arbitrary real weights `w`. -/
noncomputable def sieveSum {α : Type*} (A : Finset α) (w : α → ℝ)
    (Q : Finset ℕ) (bad : ℕ → α → Prop) : ℝ := by
  classical
  exact ∑ a ∈ A.filter (fun a => ∀ p ∈ Q, ¬ bad p a), w a

open Classical in
/-- Exact one-prime switching step.  Removing the condition at `q` loses
precisely the weighted elements already forbidden at `q` and still surviving
all the other primes of `Q`. -/
lemma sieveSum_insert_eq_sub {α : Type*} (A : Finset α) (w : α → ℝ)
    (Q : Finset ℕ) (bad : ℕ → α → Prop) (q : ℕ) :
    sieveSum A w (insert q Q) bad =
      sieveSum A w Q bad -
        sieveSum (A.filter (fun a => bad q a)) w Q bad := by
  classical
  unfold sieveSum
  let G := A.filter (fun a => ∀ p ∈ Q, ¬ bad p a)
  have hsurv :
      A.filter (fun a => ∀ p ∈ insert q Q, ¬ bad p a) =
        G.filter (fun a => ¬ bad q a) := by
    ext a
    simp only [G, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ha, h⟩
      refine ⟨⟨ha, fun p hp => h p (Or.inr hp)⟩, h q (Or.inl rfl)⟩
    · rintro ⟨⟨ha, hQ⟩, haq⟩
      refine ⟨ha, fun p hp => ?_⟩
      rcases hp with rfl | hp
      · exact haq
      · exact hQ p hp
  have hbad :
      (A.filter (fun a => bad q a)).filter
          (fun a => ∀ p ∈ Q, ¬ bad p a) =
        G.filter (fun a => bad q a) := by
    ext a
    simp only [G, Finset.mem_filter]
    tauto
  have hsplit := Finset.sum_filter_add_sum_filter_not G
    (fun a => ¬ bad q a) w
  simp only [not_not] at hsplit
  rw [hsurv, hbad]
  linarith

open Classical in
/-- Ordered multi-prime switching obtained by repeatedly removing the next
prime from the sieve and from the surviving weighted set. -/
noncomputable def switchExpansion {α : Type*} (A : Finset α) (w : α → ℝ)
    (Q : Finset ℕ) (bad : ℕ → α → Prop) : List ℕ → ℝ
  | [] => sieveSum A w Q bad
  | q :: L =>
      sieveSum A w (Q.erase q) bad -
        switchExpansion (A.filter (fun a => bad q a)) w (Q.erase q) bad L

open Classical in
/-- Expanding an ordered list of switching primes leaves the first unexpanded
survivor sum and alternates the recursively restricted sums thereafter. -/
lemma sieveSum_eq_switchExpansion {α : Type*} (A : Finset α) (w : α → ℝ)
    (Q : Finset ℕ) (bad : ℕ → α → Prop) (L : List ℕ)
    (hnd : L.Nodup) (hL : ∀ q ∈ L, q ∈ Q) :
    sieveSum A w Q bad = switchExpansion A w Q bad L := by
  induction L generalizing A Q with
  | nil =>
      rfl
  | cons q L ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hqL, hndL⟩ := hnd
      have hqQ : q ∈ Q := hL q (by simp)
      have htail : ∀ r ∈ L, r ∈ Q.erase q := by
        intro r hr
        refine Finset.mem_erase.mpr ⟨?_, hL r (by simp [hr])⟩
        intro hqr
        exact hqL (by simpa [hqr] using hr)
      have hstep := sieveSum_insert_eq_sub A w (Q.erase q) bad q
      rw [Finset.insert_erase hqQ] at hstep
      have hrec := ih (A.filter (fun a => bad q a)) (Q.erase q) hndL htail
      rw [switchExpansion, ← hrec, ← hstep]

open Classical in
/-- Apply the first `n` switching predicates to a weighted set. -/
noncomputable def switchSeed {α : Type*} (A : Finset α)
    (bad : ℕ → α → Prop) (L : List ℕ) : Finset α :=
  L.foldl (fun B q => B.filter (fun a => bad q a)) A

open Classical in
/-- Weighted survivor sum at the `j`-th switching stage. -/
noncomputable def switchStageMass {α : Type*} (A : Finset α) (w : α → ℝ)
    (Q : Finset ℕ) (bad : ℕ → α → Prop) (L : List ℕ) (j : ℕ) : ℝ :=
  sieveSum (switchSeed A bad (L.take j)) w
    (Q \ (L.take (j + 1)).toFinset) bad

open Classical in
/-- The recursive ordered switching expression is the alternating sum of its
staged survivor masses. -/
lemma switchExpansion_eq_alternating {α : Type*} (A : Finset α) (w : α → ℝ)
    (Q : Finset ℕ) (bad : ℕ → α → Prop) (L : List ℕ) :
    switchExpansion A w Q bad L =
      ∑ j ∈ Finset.range (L.length + 1),
        (-1 : ℝ) ^ j * switchStageMass A w Q bad L j := by
  induction L generalizing A Q with
  | nil =>
      simp [switchExpansion, switchStageMass, switchSeed]
  | cons q L ih =>
      rw [switchExpansion]
      rw [ih (A.filter (fun a => bad q a)) (Q.erase q)]
      rw [List.length_cons]
      conv_rhs => rw [Finset.sum_range_succ']
      have hfirst :
          switchStageMass A w Q bad (q :: L) 0 =
            sieveSum A w (Q.erase q) bad := by
        have herase : Q \ {q} = Q.erase q := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
          tauto
        simp [switchStageMass, switchSeed, herase]
      simp only [pow_zero, one_mul, hfirst]
      have hstage : ∀ k : ℕ,
          switchStageMass A w Q bad (q :: L) (k + 1) =
            switchStageMass (A.filter (fun a => bad q a)) w (Q.erase q) bad L k := by
        intro k
        have hset : ∀ T : Finset ℕ, Q \ insert q T = Q.erase q \ T := by
          intro T
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        simp only [switchStageMass, switchSeed, List.take_succ_cons,
          List.toFinset_cons, List.foldl_cons]
        rw [hset]
      have hsum :
          (∑ k ∈ Finset.range (L.length + 1),
              (-1 : ℝ) ^ (k + 1) *
                switchStageMass A w Q bad (q :: L) (k + 1)) =
            -(∑ k ∈ Finset.range (L.length + 1),
              (-1 : ℝ) ^ k *
                switchStageMass (A.filter (fun a => bad q a)) w (Q.erase q) bad L k) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [hstage k]
        ring
      rw [hsum]
      ring

open Classical in
/-- The zeroth switching stage after removing the first prime. -/
lemma switchStageMass_zero_cons {α : Type*} (A : Finset α) (w : α → ℝ)
    (Q : Finset ℕ) (bad : ℕ → α → Prop) (q : ℕ) (L : List ℕ) :
    switchStageMass A w Q bad (q :: L) 0 =
      sieveSum A w (Q.erase q) bad := by
  have herase : Q \ {q} = Q.erase q := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    tauto
  simp [switchStageMass, switchSeed, herase]

open Classical in
/-- Advancing one switching stage restricts the seed by the bad predicate of
the prime just consumed and removes that prime from the residual sieve set. -/
lemma switchStageMass_succ_cons {α : Type*} (A : Finset α) (w : α → ℝ)
    (Q : Finset ℕ) (bad : ℕ → α → Prop) (q : ℕ) (L : List ℕ) (k : ℕ) :
    switchStageMass A w Q bad (q :: L) (k + 1) =
      switchStageMass (A.filter (fun a => bad q a)) w (Q.erase q)
        bad L k := by
  have hset : ∀ T : Finset ℕ, Q \ insert q T = Q.erase q \ T := by
    intro T
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  simp only [switchStageMass, switchSeed, List.take_succ_cons,
    List.toFinset_cons, List.foldl_cons]
  rw [hset]

open Classical in
/-- Finite assembly of the BJS switching main/error estimates.  A bonded
inequality `(-1)^j m_j ≤ (-1)^j M_j + e_j` contains an upper estimate at even
levels and a lower estimate at odd levels, so summing it gives an upper bound
for the switched sieve sum with all errors added once. -/
lemma switchExpansion_le_of_stage_bounds {α : Type*} (A : Finset α)
    (w : α → ℝ) (Q : Finset ℕ) (bad : ℕ → α → Prop) (L : List ℕ)
    (main err : ℕ → ℝ)
    (hstage : ∀ j, j ≤ L.length →
      (-1 : ℝ) ^ j * switchStageMass A w Q bad L j ≤
        (-1 : ℝ) ^ j * main j + err j) :
    switchExpansion A w Q bad L ≤
      (∑ j ∈ Finset.range (L.length + 1), (-1 : ℝ) ^ j * main j) +
        ∑ j ∈ Finset.range (L.length + 1), err j := by
  rw [switchExpansion_eq_alternating]
  calc
    (∑ j ∈ Finset.range (L.length + 1),
        (-1 : ℝ) ^ j * switchStageMass A w Q bad L j)
        ≤ ∑ j ∈ Finset.range (L.length + 1),
            ((-1 : ℝ) ^ j * main j + err j) := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact hstage j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range (L.length + 1),
            (-1 : ℝ) ^ j * main j) +
          ∑ j ∈ Finset.range (L.length + 1), err j := by
          rw [Finset.sum_add_distrib]

/-- Arithmetic core of BJS Lemma 40: if `a 2, …, a ℓ` are all at least `1`
and `a 2 ≥ 2ℓ − 3`, then the sum of the consecutive reciprocal products
`∏_{i=2}^{j} a i⁻¹` over `2 ≤ j ≤ ℓ` is at most `1`.

In the Buchstab--Selberg switch application, `a i = q i - 2` where
`q 2 < q 3 < … < q ℓ` are distinct odd primes, so `q 2 ≥ 2ℓ − 1`. -/
lemma sum_reciprocal_products_le_one (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (a : ℕ → ℝ)
    (ha : ∀ i, 2 ≤ i → i ≤ ℓ → 1 ≤ a i)
    (h2 : 2 * (ℓ : ℝ) - 3 ≤ a 2) :
    (∑ j ∈ Finset.Icc 2 ℓ, ∏ i ∈ Finset.Icc 2 j, (a i)⁻¹) ≤ 1 := by
  have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h2pos : 0 < a 2 := by linarith
  have hterm : ∀ j ∈ Finset.Icc 2 ℓ,
      (∏ i ∈ Finset.Icc 2 j, (a i)⁻¹) ≤ (a 2)⁻¹ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h2j : 2 ∈ Finset.Icc 2 j := Finset.mem_Icc.mpr ⟨le_rfl, hj.1⟩
    rw [← Finset.mul_prod_erase (Finset.Icc 2 j) (fun i => (a i)⁻¹) h2j]
    have hset : (Finset.Icc 2 j).erase 2 = Finset.Icc 3 j := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [hset]
    have hprod : ∏ i ∈ Finset.Icc 3 j, (a i)⁻¹ ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro i hi
        have hi' := Finset.mem_Icc.mp hi
        exact inv_nonneg.mpr (by linarith [ha i (by omega) (by omega)])
      · intro i hi
        have hi' := Finset.mem_Icc.mp hi
        exact inv_le_one_of_one_le₀ (ha i (by omega) (by omega))
    calc (a 2)⁻¹ * ∏ i ∈ Finset.Icc 3 j, (a i)⁻¹
        ≤ (a 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (le_of_lt h2pos))
      _ = (a 2)⁻¹ := mul_one _
  calc (∑ j ∈ Finset.Icc 2 ℓ, ∏ i ∈ Finset.Icc 2 j, (a i)⁻¹)
      ≤ ∑ j ∈ Finset.Icc 2 ℓ, (a 2)⁻¹ := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 ℓ).card : ℝ) * (a 2)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((ℓ : ℝ) - 1) * (a 2)⁻¹ := by
        have hc : (Finset.Icc 2 ℓ).card = ℓ - 1 := by
          rw [Nat.card_Icc]
          omega
        have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
          norm_num
        rw [hc, hcast]
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h2pos]
        linarith

/-- BJS Lemma 40 in the form used after extracting `1/(q₁ - 2)`: the
normalized factor `1 + 2∑_{j=2}^ℓ ∏_{i=2}^j (a i)⁻¹` is at most `3`. -/
lemma one_add_two_mul_sum_reciprocal_products_le_three
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (a : ℕ → ℝ)
    (ha : ∀ i, 2 ≤ i → i ≤ ℓ → 1 ≤ a i)
    (h2 : 2 * (ℓ : ℝ) - 3 ≤ a 2) :
    1 + 2 * (∑ j ∈ Finset.Icc 2 ℓ,
      ∏ i ∈ Finset.Icc 2 j, (a i)⁻¹) ≤ 3 := by
  have h := sum_reciprocal_products_le_one ℓ hℓ a ha h2
  linarith

/-- Consecutive reciprocal products along the switching primes. -/
noncomputable def switchReciprocalProduct (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 2 n, (a i)⁻¹

lemma switchReciprocalProduct_succ (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    switchReciprocalProduct a (n + 1) =
      switchReciprocalProduct a n * (a (n + 1))⁻¹ := by
  unfold switchReciprocalProduct
  exact Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1)
    (fun i => (a i)⁻¹)

/-- Exact telescoping identity behind the Buchstab--Selberg switch:
the switched coefficient sum plus its terminal term is
`1 + 2` times the sum of the consecutive reciprocal products. -/
lemma bjs_switch_factor_identity (ℓ : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 2 ℓ,
        switchReciprocalProduct a (j - 1) * (1 + (a j)⁻¹)) +
        switchReciprocalProduct a ℓ =
      1 + 2 * (∑ j ∈ Finset.Icc 2 ℓ, switchReciprocalProduct a j) := by
  induction ℓ with
  | zero =>
      simp [switchReciprocalProduct]
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        simp [switchReciprocalProduct]
      · have hnpos : 1 ≤ n := Nat.pos_of_ne_zero hn
        let f : ℕ → ℝ := fun j =>
          switchReciprocalProduct a (j - 1) * (1 + (a j)⁻¹)
        let g : ℕ → ℝ := fun j => switchReciprocalProduct a j
        let S := ∑ j ∈ Finset.Icc 2 n, f j
        let Q := ∑ j ∈ Finset.Icc 2 n, g j
        let p := switchReciprocalProduct a n
        let x := (a (n + 1))⁻¹
        have hf : (∑ j ∈ Finset.Icc 2 (n + 1), f j) =
            S + p * (1 + x) := by
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1) f]
          simp [S, f, p, x]
        have hg : (∑ j ∈ Finset.Icc 2 (n + 1), g j) =
            Q + p * x := by
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1) g]
          simp [Q, g, p, x, switchReciprocalProduct_succ a hnpos]
        have hp : p * (1 + x) = p + p * x := by ring
        have hih : S + p = 1 + 2 * Q := by
          simpa [S, Q, p, f, g] using ih
        change (∑ j ∈ Finset.Icc 2 (n + 1), f j) +
            switchReciprocalProduct a (n + 1) =
          1 + 2 * (∑ j ∈ Finset.Icc 2 (n + 1), g j)
        rw [hf, hg, switchReciprocalProduct_succ a hnpos, hp]
        linarith

/-- The full BJS third-line coefficient, including its terminal term, is at
most three. -/
lemma bjs_switch_factor_le_three
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (a : ℕ → ℝ)
    (ha : ∀ i, 2 ≤ i → i ≤ ℓ → 1 ≤ a i)
    (h2 : 2 * (ℓ : ℝ) - 3 ≤ a 2) :
    (∑ j ∈ Finset.Icc 2 ℓ,
        switchReciprocalProduct a (j - 1) * (1 + (a j)⁻¹)) +
        switchReciprocalProduct a ℓ ≤ 3 := by
  rw [bjs_switch_factor_identity]
  exact one_add_two_mul_sum_reciprocal_products_le_three ℓ hℓ a ha h2

private lemma prod_inverse_Icc_one_eq
    (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ Finset.Icc 1 k, (a i)⁻¹) =
      (a 1)⁻¹ * switchReciprocalProduct a k := by
  have herase : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [← Finset.mul_prod_erase (Finset.Icc 1 k)
    (fun i => (a i)⁻¹) (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)]
  rw [herase]
  rfl

/-- Normalized main-term sum in the third line of the BJS switching bound:
the summands at levels `1, …, ℓ-1`, followed by the terminal level `ℓ`. -/
noncomputable def switchMainMass (a : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (ℓ - 1),
      (∏ i ∈ Finset.Icc 1 j, (a i)⁻¹) *
        (1 + (a (j + 1))⁻¹)) +
    ∏ i ∈ Finset.Icc 1 ℓ, (a i)⁻¹

/-- Exact telescoping of the BJS third-line main terms.  The terminal term
turns the alternating-looking main sum into
`1/(a 1) * (1 + 2 Σ_{j=2}^ℓ ∏_{i=2}^j 1/a i)`. -/
lemma switchMainMass_eq (a : ℕ → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    switchMainMass a ℓ =
      (a 1)⁻¹ *
        (1 + 2 * (∑ j ∈ Finset.Icc 2 ℓ,
          switchReciprocalProduct a j)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  induction n with
  | zero =>
      simp [switchMainMass, switchReciprocalProduct]
  | succ n ih =>
      let term : ℕ → ℝ := fun j =>
        (∏ i ∈ Finset.Icc 1 j, (a i)⁻¹) * (1 + (a (j + 1))⁻¹)
      let S : ℝ := ∑ j ∈ Finset.Icc 1 n, term j
      let b1 : ℝ := ∏ i ∈ Finset.Icc 1 (n + 1), (a i)⁻¹
      let b2 : ℝ := ∏ i ∈ Finset.Icc 1 (n + 2), (a i)⁻¹
      let U : ℝ :=
        ∑ j ∈ Finset.Icc 2 (n + 1), switchReciprocalProduct a j
      let g : ℝ := switchReciprocalProduct a (n + 2)
      have hih : S + b1 = (a 1)⁻¹ * (1 + 2 * U) := by
        simpa [switchMainMass, S, b1, term, U] using ih
      have hsum : (∑ j ∈ Finset.Icc 1 (n + 1), term j) =
          S + term (n + 1) := by
        exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) term
      have hb2 : b2 = b1 * (a (n + 2))⁻¹ := by
        dsimp [b1, b2]
        exact Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 2)
          (fun i => (a i)⁻¹)
      have hterm : term (n + 1) = b1 + b2 := by
        dsimp [term, b1]
        rw [mul_add, mul_one, ← hb2]
      have hsumR :
          (∑ j ∈ Finset.Icc 2 (n + 2), switchReciprocalProduct a j) =
            U + g := by
        dsimp [U, g]
        exact Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 2)
          (fun j => switchReciprocalProduct a j)
      have hb2prod : b2 = (a 1)⁻¹ * g := by
        dsimp [b2, g]
        exact prod_inverse_Icc_one_eq a (by omega : 1 ≤ n + 2)
      change (∑ j ∈ Finset.Icc 1 (n + 1), term j) + b2 =
        (a 1)⁻¹ *
          (1 + 2 * (∑ j ∈ Finset.Icc 2 (n + 2),
            switchReciprocalProduct a j))
      rw [hsum, hterm, hsumR]
      calc
        S + (b1 + b2) + b2 = (S + b1) + 2 * b2 := by ring
        _ = (a 1)⁻¹ * (1 + 2 * U) + 2 * ((a 1)⁻¹ * g) := by
          rw [hih, hb2prod]
        _ = (a 1)⁻¹ * (1 + 2 * (U + g)) := by ring

/-- The normalized third-line main sum in the BJS switching bound is at most
`3/(a 1)` under the Lemma 40 size conditions. -/
lemma switchMainMass_le_three_mul_inv
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (a : ℕ → ℝ)
    (ha1 : 1 ≤ a 1)
    (ha : ∀ i, 2 ≤ i → i ≤ ℓ → 1 ≤ a i)
    (h2 : 2 * (ℓ : ℝ) - 3 ≤ a 2) :
    switchMainMass a ℓ ≤ 3 * (a 1)⁻¹ := by
  rw [switchMainMass_eq a (by omega : 1 ≤ ℓ)]
  have hbr := one_add_two_mul_sum_reciprocal_products_le_three
    ℓ hℓ a ha h2
  have hinv : 0 ≤ (a 1)⁻¹ := by
    exact inv_nonneg.mpr (by linarith : 0 ≤ a 1)
  calc
    (a 1)⁻¹ *
        (1 + 2 * (∑ j ∈ Finset.Icc 2 ℓ,
          switchReciprocalProduct a j))
        ≤ (a 1)⁻¹ * 3 :=
          mul_le_mul_of_nonneg_left hbr hinv
    _ = 3 * (a 1)⁻¹ := by ring

/-- The normalized BJS level factor before adjoining the first `j` switching
prime factors and the next prime. -/
noncomputable def switchLevelFactor (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc 1 j, (a i)⁻¹) * (1 + (a (j + 1))⁻¹)

/-- The exact alternating normalized main term at every level of a switching
list of length `ℓ`, including its terminal level `ℓ`. -/
noncomputable def switchNormalizedMain (a : ℕ → ℝ) (ℓ j : ℕ) : ℝ :=
  if j < ℓ then
    switchLevelFactor a j
  else if j = ℓ then
    ∏ i ∈ Finset.Icc 1 ℓ, (a i)⁻¹
  else
    0

/-- The normalized BJS main terms telescope exactly to one before any error or
density approximation is introduced. -/
lemma alternating_switchLevelFactor_add_terminal (a : ℕ → ℝ) (ℓ : ℕ) :
    (∑ j ∈ Finset.range ℓ, (-1 : ℝ) ^ j * switchLevelFactor a j) +
      (-1 : ℝ) ^ ℓ *
        (∏ i ∈ Finset.Icc 1 ℓ, (a i)⁻¹) = 1 := by
  induction ℓ with
  | zero =>
      simp [switchLevelFactor]
  | succ n ih =>
      let b : ℝ := ∏ i ∈ Finset.Icc 1 n, (a i)⁻¹
      let x : ℝ := (a (n + 1))⁻¹
      let e : ℝ := (-1 : ℝ) ^ n
      have hb : (∏ i ∈ Finset.Icc 1 (n + 1), (a i)⁻¹) = b * x := by
        dsimp [b, x]
        exact Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)
          (fun i => (a i)⁻¹)
      have hterm : switchLevelFactor a n = b * (1 + x) := by
        dsimp [switchLevelFactor, b, x]
      have hpow : (-1 : ℝ) ^ (n + 1) = -e := by
        dsimp [e]
        rw [pow_succ]
        ring
      have hih :
          (∑ j ∈ Finset.range n,
            (-1 : ℝ) ^ j * switchLevelFactor a j) + e * b = 1 := by
        simpa [e, b] using ih
      rw [Finset.sum_range_succ, hterm, hb, hpow]
      calc
        (∑ j ∈ Finset.range n,
            (-1 : ℝ) ^ j * switchLevelFactor a j) +
            e * (b * (1 + x)) + (-e) * (b * x)
            = (∑ j ∈ Finset.range n,
                (-1 : ℝ) ^ j * switchLevelFactor a j) + e * b := by ring
        _ = 1 := hih

/-- The length-`ℓ` normalized main profile also includes the terminal term,
so its signed sum over all `j ≤ ℓ` is exactly one. -/
lemma alternating_switchNormalizedMain (a : ℕ → ℝ) (ℓ : ℕ) :
    (∑ j ∈ Finset.range (ℓ + 1),
        (-1 : ℝ) ^ j * switchNormalizedMain a ℓ j) = 1 := by
  rw [Finset.sum_range_succ]
  have hlast : switchNormalizedMain a ℓ ℓ =
      ∏ i ∈ Finset.Icc 1 ℓ, (a i)⁻¹ := by
    simp [switchNormalizedMain]
  have hprior :
      (∑ j ∈ Finset.range ℓ,
          (-1 : ℝ) ^ j * switchNormalizedMain a ℓ j) =
        ∑ j ∈ Finset.range ℓ,
          (-1 : ℝ) ^ j * switchLevelFactor a j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjlt : j < ℓ := Finset.mem_range.mp hj
    simp [switchNormalizedMain, hjlt]
  rw [hprior, hlast]
  exact alternating_switchLevelFactor_add_terminal a ℓ

/-- Scaling the normalized main profile by a common density leaves its signed
sum equal to that density. -/
lemma alternating_scaled_switchNormalizedMain
    (a : ℕ → ℝ) (ℓ : ℕ) (C : ℝ) :
    (∑ j ∈ Finset.range (ℓ + 1),
        (-1 : ℝ) ^ j * (C * switchNormalizedMain a ℓ j)) = C := by
  have h := alternating_switchNormalizedMain a ℓ
  calc
    (∑ j ∈ Finset.range (ℓ + 1),
        (-1 : ℝ) ^ j * (C * switchNormalizedMain a ℓ j))
        = C * (∑ j ∈ Finset.range (ℓ + 1),
            (-1 : ℝ) ^ j * switchNormalizedMain a ℓ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
    _ = C := by rw [h, mul_one]

/-- BJS Lemma 37 in finite main/error form: if every signed stage mass is at
most the signed normalized main level plus `err_j`, then the switched sieve sum
is at most the common density `C` plus all stage errors. -/
lemma switchExpansion_le_of_normalized_stage_bounds {α : Type*}
    (A : Finset α) (w : α → ℝ) (Q : Finset ℕ)
    (bad : ℕ → α → Prop) (L : List ℕ) (a : ℕ → ℝ)
    (C : ℝ) (err : ℕ → ℝ)
    (hstage : ∀ j, j ≤ L.length →
      (-1 : ℝ) ^ j * switchStageMass A w Q bad L j ≤
        (-1 : ℝ) ^ j *
          (C * switchNormalizedMain a L.length j) + err j) :
    switchExpansion A w Q bad L ≤
      C + ∑ j ∈ Finset.range (L.length + 1), err j := by
  have h := switchExpansion_le_of_stage_bounds A w Q bad L
    (fun j => C * switchNormalizedMain a L.length j) err hstage
  have hmain := alternating_scaled_switchNormalizedMain a L.length C
  calc
    switchExpansion A w Q bad L ≤
        (∑ j ∈ Finset.range (L.length + 1),
            (-1 : ℝ) ^ j *
              (C * switchNormalizedMain a L.length j)) +
          ∑ j ∈ Finset.range (L.length + 1), err j := h
    _ = C + ∑ j ∈ Finset.range (L.length + 1), err j := by
      rw [hmain]

/-- The same normalized BJS bound applied directly to the original weighted
survivor sum. -/
lemma sieveSum_le_of_normalized_stage_bounds {α : Type*} (A : Finset α)
    (w : α → ℝ) (Q : Finset ℕ) (bad : ℕ → α → Prop) (L : List ℕ)
    (hnd : L.Nodup) (hL : ∀ q ∈ L, q ∈ Q) (a : ℕ → ℝ)
    (C : ℝ) (err : ℕ → ℝ)
    (hstage : ∀ j, j ≤ L.length →
      (-1 : ℝ) ^ j * switchStageMass A w Q bad L j ≤
        (-1 : ℝ) ^ j *
          (C * switchNormalizedMain a L.length j) + err j) :
    sieveSum A w Q bad ≤
      C + ∑ j ∈ Finset.range (L.length + 1), err j := by
  rw [sieveSum_eq_switchExpansion A w Q bad L hnd hL]
  exact switchExpansion_le_of_normalized_stage_bounds
    A w Q bad L a C err hstage

/-- The singular product `∏_{p | M, p > 2} (p−1)/(p−2)` in BJS (113). -/
noncomputable def unitFactor (M : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- BJS (113): adjoining a coprime factor `m` multiplies the singular product
`U_N^{(j)}` by `unitFactor m`; all other Euler factors are unchanged. -/
lemma unitFactor_mul_coprime {N m : ℕ} (h : m.Coprime N) :
    unitFactor (N * m) = unitFactor N * unitFactor m := by
  classical
  have hN : N.Coprime m := h.symm
  have hsubN : N.primeFactors.filter (fun p : ℕ => 2 < p) ⊆ N.primeFactors :=
    fun x hx => (Finset.mem_filter.mp hx).1
  have hsubm : m.primeFactors.filter (fun p : ℕ => 2 < p) ⊆ m.primeFactors :=
    fun x hx => (Finset.mem_filter.mp hx).1
  unfold unitFactor
  rw [hN.primeFactors_mul, Finset.filter_union,
    Finset.prod_union (hN.disjoint_primeFactors.mono hsubN hsubm)]

/-- At an odd prime `q`, the singular product consists of the single factor
`(q - 1)/(q - 2)`. -/
lemma unitFactor_prime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    unitFactor q = ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
  classical
  unfold unitFactor
  rw [hq.primeFactors]
  have hfilter : ({q} : Finset ℕ).filter (fun p => 2 < p) = {q} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hp
      exact hp.1
    · intro hp
      subst p
      exact ⟨rfl, hq2⟩
  rw [hfilter]
  simp

/-- Appending an odd prime coprime to `N` multiplies the BJS singular product
by exactly `(q - 1)/(q - 2)`. -/
lemma unitFactor_mul_prime {N q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hcop : q.Coprime N) :
    unitFactor (N * q) =
      unitFactor N * (((q : ℝ) - 1) / ((q : ℝ) - 2)) := by
  rw [unitFactor_mul_coprime hcop, unitFactor_prime hq hq2]

/-- Multiplying `N` by an arbitrary finite set of distinct odd primes coprime
to `N` multiplies the singular product by the product of their individual
Euler factors. -/
lemma unitFactor_mul_prod_of_coprime :
    ∀ (N : ℕ) (Q : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ 2 < q) → (∀ q ∈ Q, q.Coprime N) →
      unitFactor (N * ∏ q ∈ Q, q) =
        unitFactor N * ∏ q ∈ Q, (((q : ℝ) - 1) / ((q : ℝ) - 2)) := by
  classical
  intro N Q
  induction Q using Finset.induction_on generalizing N with
  | empty =>
      intro hQ hcop
      simp
  | @insert q S hq ih =>
      intro hQ hcop
      have hqData := hQ q (Finset.mem_insert_self q S)
      have hQS : ∀ p ∈ S, p.Prime ∧ 2 < p := by
        intro p hp
        exact hQ p (Finset.mem_insert_of_mem hp)
      have hqcop : q.Coprime N := hcop q (Finset.mem_insert_self q S)
      have hcopS : ∀ p ∈ S, p.Coprime (N * q) := by
        intro p hp
        have hpData := hQS p hp
        have hpN : p.Coprime N := hcop p (Finset.mem_insert_of_mem hp)
        have hpq : p.Coprime q := by
          apply (Nat.coprime_primes hpData.1 hqData.1).mpr
          intro hpq
          exact hq (hpq ▸ hp)
        exact Nat.coprime_mul_iff_right.mpr ⟨hpN, hpq⟩
      have hrec := ih (N * q) hQS hcopS
      simp only [Finset.prod_insert hq]
      rw [← mul_assoc, hrec, unitFactor_mul_prime hqData.1 hqData.2 hqcop]
      ring

/-- Each Euler factor of `unitFactor` is `1 + 1/(p − 2)` (BJS (116)). -/
lemma unitFactor_eq_prod_one_add (M : ℕ) :
    unitFactor M = ∏ p ∈ M.primeFactors.filter (fun p => 2 < p),
      (1 + 1 / ((p : ℝ) - 2)) := by
  classical
  unfold unitFactor
  refine Finset.prod_congr rfl ?_
  intro p hp
  have h2 : 2 < p := (Finset.mem_filter.mp hp).2
  have h2r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2
  have hne : ((p : ℝ) - 2) ≠ 0 := by linarith
  field_simp
  ring

/-- BJS (116), in the form used for prime cutoffs: multiplying the full
singular product by the reciprocal Euler factors at primes `p ≥ x` leaves
exactly the product over `2 < p < x`. -/
lemma unitFactor_mul_tail (M x : ℕ) :
    unitFactor M *
        ∏ p ∈ M.primeFactors.filter (fun p => 2 < p ∧ x ≤ p),
          ((p : ℝ) - 2) / ((p : ℝ) - 1) =
      ∏ p ∈ M.primeFactors.filter (fun p => 2 < p ∧ p < x),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  classical
  let S := M.primeFactors.filter (fun p : ℕ => 2 < p)
  let A := S.filter (fun p : ℕ => p < x)
  let B := S.filter (fun p : ℕ => x ≤ p)
  let f : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let g : ℕ → ℝ := fun p => ((p : ℝ) - 2) / ((p : ℝ) - 1)
  have hS : S = A ∪ B := by
    ext p
    simp only [S, A, B, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hp
      by_cases hpx : p < x
      · exact Or.inl ⟨hp, hpx⟩
      · exact Or.inr ⟨hp, Nat.le_of_not_gt hpx⟩
    · rintro (hp | hp)
      · exact hp.1
      · exact hp.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hlt : p < x := (Finset.mem_filter.mp hpA).2
    have hge : x ≤ p := (Finset.mem_filter.mp hpB).2
    omega
  have hBA : M.primeFactors.filter (fun p => 2 < p ∧ x ≤ p) = B := by
    ext p
    simp only [S, B, Finset.mem_filter]
    tauto
  have hAA : M.primeFactors.filter (fun p => 2 < p ∧ p < x) = A := by
    ext p
    simp only [S, A, Finset.mem_filter]
    tauto
  unfold unitFactor
  rw [hBA, hAA]
  change (∏ p ∈ S, f p) * (∏ p ∈ B, g p) = ∏ p ∈ A, f p
  rw [hS, Finset.prod_union hdisj]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hBone : ∏ p ∈ B, (f p * g p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    simp only [f, g]
    field_simp [h1, h2]
  rw [hBone, mul_one]

private lemma one_sub_inv_ge_exp_neg_two_inv {p : ℕ} (hp : 3 ≤ p) :
    Real.exp (-2 * ((p : ℝ) - 1)⁻¹) ≤
      1 - ((p : ℝ) - 1)⁻¹ := by
  let t : ℝ := ((p : ℝ) - 1)⁻¹
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1pos : 0 < (p : ℝ) - 1 := by linarith
  have htpos : 0 < t := inv_pos.mpr hp1pos
  have ht_half : t ≤ 1 / 2 := by
    dsimp [t]
    have h := (inv_le_inv₀ hp1pos (by norm_num : (0 : ℝ) < 2)).2
      (by linarith : (2 : ℝ) ≤ (p : ℝ) - 1)
    simpa using h
  have hpos : 0 < 1 - t := by linarith
  have hinv_le : (1 - t)⁻¹ ≤ 2 := by
    have h := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).2
      (by linarith : (1 / 2 : ℝ) ≤ 1 - t)
    simpa using h
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have heq : (1 - t)⁻¹ - 1 = t * (1 - t)⁻¹ := by
    field_simp [hpos.ne']
    ring
  have htwice : t * (1 - t)⁻¹ ≤ 2 * t := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hinv_le htpos.le
  have hneglog : -Real.log (1 - t) ≤ 2 * t := by
    linarith
  have hlog_ge : -2 * t ≤ Real.log (1 - t) := by linarith
  calc
    Real.exp (-2 * t) ≤ Real.exp (Real.log (1 - t)) :=
      Real.exp_le_exp.mpr hlog_ge
    _ = 1 - t := Real.exp_log hpos

private lemma one_sub_inv_le_exp_neg_inv (p : ℕ) :
    1 - ((p : ℝ) - 1)⁻¹ ≤ Real.exp (-((p : ℝ) - 1)⁻¹) := by
  have h := Real.add_one_le_exp (-((p : ℝ) - 1)⁻¹)
  linarith

/-- Upper half of the BJS (117) tail estimate, with the factor rewritten as
`1 - 1/(p - 1)`. -/
lemma tail_prod_le_exp_neg_sum_inv (B : Finset ℕ)
    (hB : ∀ p ∈ B, 2 < p) :
    (∏ p ∈ B, ((p : ℝ) - 2) / ((p : ℝ) - 1)) ≤
      Real.exp (-(∑ p ∈ B, ((p : ℝ) - 1)⁻¹)) := by
  have hterm : ∀ p ∈ B,
      ((p : ℝ) - 2) / ((p : ℝ) - 1) ≤
        Real.exp (-((p : ℝ) - 1)⁻¹) := by
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hB p hp
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [show ((p : ℝ) - 2) / ((p : ℝ) - 1) =
        1 - ((p : ℝ) - 1)⁻¹ by field_simp [hne]; ring]
    exact one_sub_inv_le_exp_neg_inv p
  calc
    (∏ p ∈ B, ((p : ℝ) - 2) / ((p : ℝ) - 1))
        ≤ ∏ p ∈ B, Real.exp (-((p : ℝ) - 1)⁻¹) := by
          refine Finset.prod_le_prod₀ ?_ hterm
          intro p hp
          have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hB p hp
          exact div_nonneg (by linarith) (by linarith)
    _ = Real.exp (-(∑ p ∈ B, ((p : ℝ) - 1)⁻¹)) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.sum_neg_distrib]

/-- Lower half of the BJS (117) tail estimate for odd factors at least `3`. -/
lemma exp_neg_two_sum_inv_le_tail_prod (B : Finset ℕ)
    (hB : ∀ p ∈ B, 3 ≤ p) :
    Real.exp (-2 * (∑ p ∈ B, ((p : ℝ) - 1)⁻¹)) ≤
      ∏ p ∈ B, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  have hterm : ∀ p ∈ B,
      Real.exp (-2 * ((p : ℝ) - 1)⁻¹) ≤
        ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hB p hp
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [show ((p : ℝ) - 2) / ((p : ℝ) - 1) =
        1 - ((p : ℝ) - 1)⁻¹ by field_simp [hne]; ring]
    exact one_sub_inv_ge_exp_neg_two_inv (hB p hp)
  calc
    Real.exp (-2 * (∑ p ∈ B, ((p : ℝ) - 1)⁻¹))
        = Real.exp (∑ p ∈ B, -2 * ((p : ℝ) - 1)⁻¹) := by
          congr 1
          rw [Finset.mul_sum]
    _ = ∏ p ∈ B, Real.exp (-2 * ((p : ℝ) - 1)⁻¹) := by
          rw [Real.exp_sum]
    _ ≤ ∏ p ∈ B, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          refine Finset.prod_le_prod₀ ?_ hterm
          intro p hp
          exact (Real.exp_pos _).le

private lemma tail_sum_inv_le_card_div (B : Finset ℕ) {x : ℕ}
    (hx : 1 < x) (hB : ∀ p ∈ B, x ≤ p) :
    (∑ p ∈ B, ((p : ℝ) - 1)⁻¹) ≤
      (B.card : ℝ) / ((x : ℝ) - 1) := by
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hxpos : 0 < (x : ℝ) - 1 := by linarith
  calc
    (∑ p ∈ B, ((p : ℝ) - 1)⁻¹)
        ≤ ∑ p ∈ B, (((x : ℝ) - 1)⁻¹) := by
          refine Finset.sum_le_sum ?_
          intro p hp
          have hpR : (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hB p hp
          have hppos : 0 < (p : ℝ) - 1 := by linarith
          exact (inv_le_inv₀ hppos hxpos).2 (by linarith)
    _ = (B.card : ℝ) * ((x : ℝ) - 1)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (B.card : ℝ) / ((x : ℝ) - 1) := by
          rw [div_eq_mul_inv]

/-- BJS (117)--(118) in cardinal form: if all primes in `B` are at least
`x`, the tail product exceeds `exp(-2 |B|/(x-1))`. -/
lemma exp_neg_two_card_div_le_tail_prod (B : Finset ℕ) {x : ℕ}
    (hx : 4 ≤ x) (hB : ∀ p ∈ B, x ≤ p) :
    Real.exp (-2 * ((B.card : ℝ) / ((x : ℝ) - 1))) ≤
      ∏ p ∈ B, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  have hx4 : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hB3 : ∀ p ∈ B, 3 ≤ p := by
    intro p hp
    have hpR : (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hB p hp
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast hp3R
  have hsum := tail_sum_inv_le_card_div B (by omega) hB
  have hexp : Real.exp (-2 * ((B.card : ℝ) / ((x : ℝ) - 1))) ≤
      Real.exp (-2 * (∑ p ∈ B, ((p : ℝ) - 1)⁻¹)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact hexp.trans (exp_neg_two_sum_inv_le_tail_prod B hB3)

private lemma unitFactor_pos (M : ℕ) : 0 < unitFactor M := by
  classical
  unfold unitFactor
  apply Finset.prod_pos
  intro p hp
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  exact div_pos (by linarith) (by linarith)

/-- BJS (116)--(119) after splitting at `x`: the cut singular product
loses at most the cardinal tail factor `exp(-2 |T|/(x-1))`. -/
lemma unitFactor_tail_lower (M x : ℕ) (hx : 4 ≤ x) :
    unitFactor M *
        Real.exp (-2 *
          (((M.primeFactors.filter (fun p => 2 < p ∧ x ≤ p)).card : ℝ) /
            ((x : ℝ) - 1))) ≤
      ∏ p ∈ M.primeFactors.filter (fun p => 2 < p ∧ p < x),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  classical
  let T := M.primeFactors.filter (fun p : ℕ => 2 < p ∧ x ≤ p)
  have hT : ∀ p ∈ T, x ≤ p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  have htail := exp_neg_two_card_div_le_tail_prod T hx hT
  have hmul := mul_le_mul_of_nonneg_left htail (unitFactor_pos M).le
  rw [← unitFactor_mul_tail M x]
  simpa [T, mul_comm, mul_left_comm, mul_assoc] using hmul

/-- The matching upper bound for the split singular product: its tail is at
most one. -/
lemma unitFactor_tail_upper (M x : ℕ) (hx : 4 ≤ x) :
    (∏ p ∈ M.primeFactors.filter (fun p => 2 < p ∧ p < x),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ unitFactor M := by
  classical
  let T := M.primeFactors.filter (fun p : ℕ => 2 < p ∧ x ≤ p)
  have htail : (∏ p ∈ T, ((p : ℝ) - 2) / ((p : ℝ) - 1)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.1
      have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      exact div_nonneg (by linarith) (by linarith)
    · intro p hp
      have hpx : x ≤ p := (Finset.mem_filter.mp hp).2.2
      have hxR : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hpR : (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpx
      have hp2 : (2 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_one (by linarith)]
      linarith
  have hmul := mul_le_mul_of_nonneg_left htail (unitFactor_pos M).le
  rw [← unitFactor_mul_tail M x]
  simpa [T, mul_comm, mul_left_comm, mul_assoc] using hmul

/-- The BJS auxiliary product `W(x) = ∏_{2<p<x} (1 - 1/(p-1))`. -/
noncomputable def eulerBase (x : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range x).filter (fun p => 2 < p ∧ p.Prime),
    ((p : ℝ) - 2) / ((p : ℝ) - 1)

/-- The reciprocal-prime sum controlling the BJS auxiliary product `W(x)`. -/
noncomputable def eulerReciprocalSum (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range x).filter (fun p => 2 < p ∧ p.Prime),
    ((p : ℝ) - 1)⁻¹

/-- The reciprocal factors contributed by prime divisors of `M` below `x`. -/
noncomputable def eulerCutDensity (M x : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors.filter (fun p => 2 < p ∧ p < x),
    ((p : ℝ) - 1) / ((p : ℝ) - 2)

lemma eulerBase_nonneg (x : ℕ) : 0 ≤ eulerBase x := by
  unfold eulerBase
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.1
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  exact div_nonneg (by linarith) (by linarith)

lemma eulerBase_pos (x : ℕ) : 0 < eulerBase x := by
  unfold eulerBase
  apply Finset.prod_pos
  intro p hp
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.1
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  exact div_pos (by linarith) (by linarith)

/-- BJS (117), upper form for the full auxiliary product `W(x)`. -/
lemma eulerBase_le_exp_neg_eulerReciprocalSum (x : ℕ) :
    eulerBase x ≤ Real.exp (-eulerReciprocalSum x) := by
  unfold eulerBase eulerReciprocalSum
  apply tail_prod_le_exp_neg_sum_inv
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1

/-- BJS (117), lower form for the full auxiliary product `W(x)`. -/
lemma exp_neg_two_eulerReciprocalSum_le_eulerBase (x : ℕ) :
    Real.exp (-2 * eulerReciprocalSum x) ≤ eulerBase x := by
  unfold eulerBase eulerReciprocalSum
  apply exp_neg_two_sum_inv_le_tail_prod
  intro p hp
  have hpData := (Finset.mem_filter.mp hp).2
  have hpPrime : p.Prime := hpData.2
  have hp2 : 2 < p := hpData.1
  have hp3 : 3 ≤ p := by
    have h2 := hpPrime.two_le
    omega
  exact hp3

/-- Exact cancellation rule for the BJS cut product: at primes dividing `M`
the factor `(p - 2)/(p - 1)` cancels `(p - 1)/(p - 2)`, while all other
primes below `x` retain their Euler factor. -/
lemma eulerBase_mul_eulerCutDensity_eq (M x : ℕ) (hM : M ≠ 0) :
    eulerBase x * eulerCutDensity M x =
      ∏ p ∈ (Finset.range x).filter
          (fun p => 2 < p ∧ p.Prime ∧ ¬ p ∣ M),
        ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  classical
  let f : ℕ → ℝ := fun p => ((p : ℝ) - 2) / ((p : ℝ) - 1)
  let g : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let A := (Finset.range x).filter (fun p => 2 < p ∧ p.Prime)
  let D := M.primeFactors.filter (fun p => 2 < p ∧ p < x)
  have hDsubA : D ⊆ A := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpM, hp2, hpx⟩
    have hpPrime : p.Prime := (Nat.mem_primeFactors.mp hpM).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpx, hp2, hpPrime⟩
  have hfilter :
      (Finset.range x).filter (fun p => 2 < p ∧ p.Prime ∧ ¬ p ∣ M) = A \ D := by
    ext p
    simp only [A, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpx, hp2, hpp, hnd⟩
      refine ⟨⟨hpx, hp2, hpp⟩, ?_⟩
      rintro ⟨⟨hpp', hpd, _⟩, _hp2, _hpx⟩
      exact hnd hpd
    · rintro ⟨⟨hpx, hp2, hpp⟩, hnot⟩
      refine ⟨hpx, hp2, hpp, ?_⟩
      intro hpd
      exact hnot ⟨⟨hpp, hpd, hM⟩, hp2, hpx⟩
  have hDprod : ∏ p ∈ D, f p * g p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    simp only [f, g]
    field_simp [h1, h2]
  unfold eulerBase eulerCutDensity
  change (∏ p ∈ A, f p) * (∏ p ∈ D, g p) =
    ∏ p ∈ (Finset.range x).filter (fun p => 2 < p ∧ p.Prime ∧ ¬ p ∣ M), f p
  rw [hfilter, ← Finset.prod_sdiff hDsubA]
  rw [mul_assoc, ← Finset.prod_mul_distrib, hDprod, mul_one]

/-- The two-residue local factor `(p - 2)/p` at primes below `x` that do
not divide `M`. -/
noncomputable def eulerNumerator (M x : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range x).filter
      (fun p => 2 < p ∧ p.Prime ∧ ¬ p ∣ M),
    ((p : ℝ) - 2) / (p : ℝ)

/-- The reciprocal factors `(p - 1)/p` at primes below `x` that do not
divide `M`, with value `1` on the prime divisors of `M`. -/
noncomputable def coarsePhiDensity (M x : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range x).filter (fun p => 2 < p ∧ p.Prime),
    if p ∣ M then 1 else ((p : ℝ) - 1) / (p : ℝ)

/-- Exact conversion between the BJS cut density
`W(x) U_M(x)` and the two-residue numerator used by the Farey model:
each surviving local factor satisfies `(p - 2)/p = (p - 2)/(p - 1) * (p - 1)/p`.
-/
lemma eulerNumerator_eq_cut_mul_coarsePhi (M x : ℕ) (hM : M ≠ 0) :
    eulerNumerator M x =
      eulerBase x * eulerCutDensity M x * coarsePhiDensity M x := by
  classical
  let A := (Finset.range x).filter (fun p => 2 < p ∧ p.Prime)
  let B := A.filter (fun p => ¬ p ∣ M)
  let a : ℕ → ℝ := fun p => ((p : ℝ) - 2) / ((p : ℝ) - 1)
  let b : ℕ → ℝ := fun p => ((p : ℝ) - 1) / (p : ℝ)
  have hBsubA : B ⊆ A := fun p hp => (Finset.mem_filter.mp hp).1
  have hcoarse : coarsePhiDensity M x = ∏ p ∈ B, b p := by
    unfold coarsePhiDensity
    symm
    refine Finset.prod_subset_one_on_sdiff hBsubA ?_ ?_
    · intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpA, hpB⟩
      have hpdiv : p ∣ M := by
        by_contra hnd
        exact hpB (Finset.mem_filter.mpr ⟨hpA, hnd⟩)
      simp [hpdiv]
    · intro p hp
      have hnd : ¬ p ∣ M := (Finset.mem_filter.mp hp).2
      simp [hnd, b]
  have hfilter :
      (Finset.range x).filter (fun p => 2 < p ∧ p.Prime ∧ ¬ p ∣ M) = B := by
    ext p
    simp only [A, B, Finset.mem_filter]
    tauto
  have hcut' : eulerBase x * eulerCutDensity M x = ∏ p ∈ B, a p := by
    rw [eulerBase_mul_eulerCutDensity_eq M x hM, hfilter]
  have hnum : eulerNumerator M x = ∏ p ∈ B, a p * b p := by
    unfold eulerNumerator
    rw [hfilter]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp (hBsubA hp)).2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [a, b]
    field_simp [show (p : ℝ) ≠ 0 by linarith,
      show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hnum, hcut', hcoarse]
  rw [Finset.prod_mul_distrib]


/-- BJS Lemma 38's tail estimate before the logarithmic approximation to
`W(x)`: the product with prime divisors of `M` removed lies between
`W(x) U_M(x) exp(-2 |T|/(x-1))` and `W(x) U_M(x)`. -/
lemma eulerBase_mul_unitFactor_bounds (M x : ℕ) (hx : 4 ≤ x) :
    eulerBase x *
        (unitFactor M *
          Real.exp (-2 *
            (((M.primeFactors.filter (fun p => 2 < p ∧ x ≤ p)).card : ℝ) /
              ((x : ℝ) - 1)))) ≤
      eulerBase x * eulerCutDensity M x ∧
    eulerBase x * eulerCutDensity M x ≤ eulerBase x * unitFactor M := by
  constructor
  · exact mul_le_mul_of_nonneg_left (unitFactor_tail_lower M x hx)
      (eulerBase_nonneg x)
  · exact mul_le_mul_of_nonneg_left (unitFactor_tail_upper M x hx)
      (eulerBase_nonneg x)

end Conjectures.Goldbach.BlueFareyBjs
