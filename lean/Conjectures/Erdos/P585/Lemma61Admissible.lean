import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.Lemma61Chain
import Conjectures.Erdos.P585.Lemma61Bridges
import Conjectures.Erdos.P585.Lemma61CoinFlip

/-!
# Section 6 Lemma 6.1: Admissible Bridge Mass Lower Bound

This module proves the four bridge failure upper bounds (hitting exposed pairs `S`, zero-move
stay, short-gap revisit, long-gap revisit) and combines them to establish that every completion
`φ` has admissible length-`3 τ` bridge mass at least `1 / (8 N)`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical

/-! ## Part F: Admissible Bridges and Lower Bound `≥ 1 / (8 N)` -/

section AdmissibleBridge

/-- An admissible lazy bridge of length `n` from `x` to `x` avoiding exposed vertices `S`:
starts and ends at `x`, never visits `S`, makes at least one move, and its compressed
trajectory visits distinct vertices before returning to `x` (a simple directed cycle). -/
def IsAdmissibleBridge {V : Type} {U : Finset V} {L : Set U} [DecidableEq U]
    (S : Finset V) (x : {u : U // u ∈ L}) {n : ℕ}
    (ω : Fin (n + 1) → {u : U // u ∈ L}) : Prop :=
  ω 0 = x ∧
  ω (Fin.last n) = x ∧
  (∀ t : Fin (n + 1), (ω t).1.1 ∉ S) ∧
  1 ≤ countTrue (moveBits ω) ∧
  Function.Injective (fun i : Fin (countTrue (moveBits ω)) => compressWalk ω i.castSucc)

/-- Any closed walk making at least one move must make at least two moves. -/
lemma closed_walk_moveCount_ge_two {S : Type*} [DecidableEq S] {n : ℕ}
    {ω : Fin (n + 1) → S} (hclosed : ω 0 = ω (Fin.last n))
    (hm : 1 ≤ countTrue (moveBits ω)) :
    2 ≤ countTrue (moveBits ω) := by
  by_contra hlt
  have h1 : countTrue (moveBits ω) = 1 := by omega
  have hns := compressWalk_isNonStay ω ⟨0, by omega⟩
  have h0 : compressWalk ω (⟨0, by omega⟩ : Fin (countTrue (moveBits ω))).castSucc = ω 0 :=
    compressWalk_zero ω
  have hlast : compressWalk ω (⟨0, by omega⟩ : Fin (countTrue (moveBits ω))).succ =
      ω (Fin.last n) := by
    have hidx : (⟨0, by omega⟩ : Fin (countTrue (moveBits ω))).succ =
        Fin.last (countTrue (moveBits ω)) := Fin.ext (by simp [Fin.val_last, h1])
    rw [hidx, compressWalk_last]
  rw [h0, hlast] at hns
  exact hns hclosed

/-- Combinatorial dichotomy: if a closed walk of length `3 * τ` has a non-injective
compressed cycle, then it has a repeat `ω t₁ = ω t₂` either with gap `< τ`
and a move inside `[t₁, t₂]`, or with gap `≥ τ` and a move outside `[t₁, t₂]`. -/
lemma not_injective_compressWalk_cases {S : Type*} [DecidableEq S] {τ : ℕ}
    {ω : Fin (3 * τ + 1) → S}
    (hninj : ¬ Function.Injective
      (fun i : Fin (countTrue (moveBits ω)) => compressWalk ω i.castSucc)) :
    (∃ t₁ t₂ : Fin (3 * τ + 1), t₁ < t₂ ∧ t₂.1 - t₁.1 < τ ∧ ω t₁ = ω t₂ ∧
      ∃ s : Fin (3 * τ), t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧ ω s.castSucc ≠ ω s.succ) ∨
    (∃ t₁ t₂ : Fin (3 * τ + 1), t₁.1 + τ ≤ t₂.1 ∧ ω t₁ = ω t₂ ∧
      ∃ s : Fin (3 * τ), (s.1 < t₁.1 ∨ t₂.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ) := by
  unfold Function.Injective at hninj
  push Not at hninj
  obtain ⟨i₁, i₂, heq, hne⟩ := hninj
  have hord : ∃ a b : Fin (countTrue (moveBits ω)), a < b ∧
      compressWalk ω a.castSucc = compressWalk ω b.castSucc := by
    rcases lt_trichotomy i₁ i₂ with hlt | heq' | hgt
    · exact ⟨i₁, i₂, hlt, heq⟩
    · exact absurd heq' hne
    · exact ⟨i₂, i₁, hgt, heq.symm⟩
  obtain ⟨a, b, hab, hcab⟩ := hord
  let bits := moveBits ω
  obtain ⟨t₁, ht₁⟩ := expandByBits_hit bits a.castSucc
  obtain ⟨t₂, ht₂⟩ := expandByBits_hit bits b.castSucc
  have ht₁₂_lt : t₁ < t₂ := by
    by_contra hle
    have hge : t₂.1 ≤ t₁.1 := by omega
    have hpc := prefixCount_mono bits hge
    rw [ht₁, ht₂] at hpc
    have : a.1 < b.1 := hab
    simp only [Fin.val_castSucc] at hpc
    omega
  have hω_eq : ω t₁ = ω t₂ := by
    have h1 := congrFun (expandByBits_compressWalk ω) t₁
    have h2 := congrFun (expandByBits_compressWalk ω) t₂
    rw [← h1, ← h2]
    unfold expandByBits
    have e1 : (⟨prefixCount bits t₁.1, Nat.lt_succ_of_le (prefixCount_le_countTrue bits t₁.1)⟩ :
        Fin (countTrue bits + 1)) = a.castSucc := Fin.ext ht₁
    have e2 : (⟨prefixCount bits t₂.1, Nat.lt_succ_of_le (prefixCount_le_countTrue bits t₂.1)⟩ :
        Fin (countTrue bits + 1)) = b.castSucc := Fin.ext ht₂
    rw [e1, e2]; exact hcab
  have hmove_in : ∃ s : Fin (3 * τ), t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧ ω s.castSucc ≠ ω s.succ := by
    have hlt_card :
        (Finset.univ.filter (fun s : Fin (3 * τ) => s.1 < t₁.1 ∧ bits s = true)).card <
        (Finset.univ.filter (fun s : Fin (3 * τ) => s.1 < t₂.1 ∧ bits s = true)).card := by
      change prefixCount bits t₁.1 < prefixCount bits t₂.1
      rw [ht₁, ht₂]; exact hab
    have hsub :
        Finset.univ.filter (fun s : Fin (3 * τ) => s.1 < t₁.1 ∧ bits s = true) ⊆
        Finset.univ.filter (fun s : Fin (3 * τ) => s.1 < t₂.1 ∧ bits s = true) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨lt_trans hs.1 ht₁₂_lt, hs.2⟩
    obtain ⟨s, hs2, hs1⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => ne_of_lt hlt_card (congrArg Finset.card h)⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hs2 hs1
    refine ⟨s, by by_contra hlt; exact hs1 (by omega) hs2.2, hs2.1, ?_⟩
    exact of_decide_eq_true hs2.2
  have hmove_out : ∃ s : Fin (3 * τ), (s.1 < t₁.1 ∨ t₂.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ := by
    have hlt_card :
        (Finset.univ.filter (fun s : Fin (3 * τ) => s.1 < t₂.1 ∧ bits s = true)).card <
        (Finset.univ.filter (fun s : Fin (3 * τ) => bits s = true)).card := by
      change prefixCount bits t₂.1 < countTrue bits
      rw [ht₂]; exact b.2
    have hsub :
        Finset.univ.filter (fun s : Fin (3 * τ) => s.1 < t₂.1 ∧ bits s = true) ⊆
        Finset.univ.filter (fun s : Fin (3 * τ) => bits s = true) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.2
    obtain ⟨s, hs2, hs1⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => ne_of_lt hlt_card (congrArg Finset.card h)⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hs2 hs1
    refine ⟨s, Or.inr (by by_contra hlt; exact hs1 (by omega) hs2), ?_⟩
    exact of_decide_eq_true hs2
  by_cases hgap : t₂.1 - t₁.1 < τ
  · exact Or.inl ⟨t₁, t₂, ht₁₂_lt, hgap, hω_eq, hmove_in⟩
  · exact Or.inr ⟨t₁, t₂, by omega, hω_eq, hmove_out⟩

/-- Elementary bound `4 * j + 1 ≤ 5 * 2 ^ (j - 1)` for `1 ≤ j`. -/
lemma four_mul_add_one_le_five_pow_two {j : ℕ} (hj : 1 ≤ j) :
    (4 * (j : ℝ) + 1) ≤ 5 * (2 : ℝ) ^ (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpos : (5 : ℝ) * (2 : ℝ) ^ k ≥ 5 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    have ih' : 4 * ((k : ℝ) + 1) + 1 ≤ 5 * (2 : ℝ) ^ k := by
      simpa using ih (by omega)
    push_cast
    rw [pow_succ]
    linarith

/-- Geometric sum bound `∑_{j=1}^r 10 * (4 j + 1) * q^j ≤ 100 * q` for `0 ≤ q ≤ 1/4`. -/
lemma exposed_short_geom_sum_le {q : ℝ} (hq_nn : 0 ≤ q) (hq_le : q ≤ 1 / 4) (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, 10 * (4 * (j : ℝ) + 1) * q ^ j ≤ 100 * q := by
  have hterm : ∀ j ∈ Finset.Icc 1 r,
      10 * (4 * (j : ℝ) + 1) * q ^ j ≤ 50 * q * (2 * q) ^ (j - 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h4 := four_mul_add_one_le_five_pow_two hj1
    have hpow : q ^ j = q * q ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
    calc
      10 * (4 * (j : ℝ) + 1) * q ^ j
          ≤ 10 * (5 * (2 : ℝ) ^ (j - 1)) * q ^ j := by
            have : 0 ≤ q ^ j := pow_nonneg hq_nn j
            nlinarith
      _ = 50 * q * (2 * q) ^ (j - 1) := by rw [hpow, mul_pow]; ring
  calc
    ∑ j ∈ Finset.Icc 1 r, 10 * (4 * (j : ℝ) + 1) * q ^ j
        ≤ ∑ j ∈ Finset.Icc 1 r, 50 * q * (2 * q) ^ (j - 1) := Finset.sum_le_sum hterm
    _ = 50 * q * ∑ j ∈ Finset.Icc 1 r, (2 * q) ^ (j - 1) := (Finset.mul_sum _ _ _).symm
    _ = 50 * q * ∑ k ∈ Finset.range r, (2 * q) ^ k := by
          congr 1
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
    _ ≤ 50 * q * (1 / (1 - 2 * q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : 1 - 2 * q > 0 := by linarith
          rw [geom_sum_eq (by linarith)]
          have hrew : ((2 * q) ^ r - 1) / (2 * q - 1) = (1 - (2 * q) ^ r) / (1 - 2 * q) := by
            have hd : 1 - 2 * q ≠ 0 := ne_of_gt h1
            have hd' : 2 * q - 1 ≠ 0 := by linarith
            field_simp [hd, hd']; ring
          rw [hrew]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ 2 * q) r])
            (le_of_lt h1)
    _ ≤ 50 * q * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ (by linarith)]; linarith
    _ = 100 * q := by ring

/-- Unconditioned `n`-step hitting probability of exposed vertices `S` under `lazyKernel K`,
where `K` is `pmChainQ p φ` or `pmChainQRev p φ`. -/
theorem exposed_hit_unconditioned_le
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Finset V)
    {L : Set U} [DecidablePred (· ∈ L)]
    (K : {u : U // u ∈ L} → {u : U // u ∈ L} → ℝ)
    (hK_nn : ∀ a b, 0 ≤ K a b) (hK_row : ∀ a, ∑ b, K a b = 1) (hK_diag : ∀ a, K a a = 0)
    (S : Finset V) (x : {u : U // u ∈ L}) (hxS : x.1.1 ∉ S)
    {u r n : ℕ} {q : ℝ} (hq_nn : 0 ≤ q) (hq_le : q ≤ 1 / 4)
    (h100q : 100 * q ≤ 1 / 48)
    (hr1 : 1 ≤ r) (h2ru : 2 * r ≤ u)
    (hshort : ∀ l : ℕ, l ≤ u → ∀ a b, markovPow K l a b ≤ q ^ l)
    (hball : ∀ l : ℕ, ∀ a b, markovPow K l a b ≠ 0 → b.1.1 ∈ Spec.ballFinset H a.1.1 (2 * l))
    (hS_ball : ∀ v : V, ∀ l : ℕ, 1 ≤ l → l ≤ u →
      (S ∩ Spec.ballFinset H v l).card ≤ 10 * (2 * l + 1))
    (htail : (n : ℝ) * 10 * (4 * (r : ℝ) + 1) * q ^ r ≤ 1 / 48) :
    ∑ α ∈ Finset.univ.filter
        (fun α : Fin (n + 1) → {u : U // u ∈ L} => α 0 = x ∧ ∃ t : Fin (n + 1), (α t).1.1 ∈ S),
      walkProb (lazyKernel K) n α ≤ 1 / 24 := by
  have hpow_nn : ∀ l a b, 0 ≤ markovPow K l a b := by
    intro l; induction l with
    | zero => intro a b; rw [markovPow.eq_1]; split_ifs <;> norm_num
    | succ l ih =>
      intro a b; rw [markovPow.eq_2]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hK_nn a z) (ih z b)
  have hpow_add : ∀ a b s t, markovPow K (a + b) s t = ∑ z, markovPow K a s z * markovPow K b z t := by
    intro a; induction a with
    | zero => intro b s t; simp [markovPow.eq_1]
    | succ a ih =>
      intro b s t; rw [Nat.succ_add, markovPow.eq_2]
      simp_rw [ih b, markovPow.eq_2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hstep_S_short : ∀ (l : ℕ) (a : {u : U // u ∈ L}), 1 ≤ l → l ≤ r →
      ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S), markovPow K l a y ≤
        10 * (4 * (l : ℝ) + 1) * q ^ l := by
    intro l a hl1 hlr
    let Tset := Finset.univ.filter (fun y : {u : U // u ∈ L} =>
      y.1.1 ∈ S ∧ y.1.1 ∈ Spec.ballFinset H a.1.1 (2 * l))
    have hsum_eq :
        ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S), markovPow K l a y =
        ∑ y ∈ Tset, markovPow K l a y := by
      symm
      refine Finset.sum_subset (fun y hy => ?_) fun y hy hnot => ?_
      · simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.1
      · simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hy hnot
        by_contra hne
        exact hnot hy (hball l a y hne)
    rw [hsum_eq]
    have hcard_le : Tset.card ≤ 10 * (4 * l + 1) := by
      have hinj : Tset.card ≤ (S ∩ Spec.ballFinset H a.1.1 (2 * l)).card := by
        refine Finset.card_le_card_of_injOn (fun y : {u : U // u ∈ L} => y.1.1) ?_ ?_
        · intro y hy
          simp only [Tset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact Finset.mem_coe.mpr (Finset.mem_inter.mpr hy)
        · intro y₁ _ y₂ _ h; exact Subtype.ext (Subtype.ext h)
      have hb := hS_ball a.1.1 (2 * l) (by omega) (by omega)
      calc
        Tset.card ≤ (S ∩ Spec.ballFinset H a.1.1 (2 * l)).card := hinj
        _ ≤ 10 * (2 * (2 * l) + 1) := hb
        _ = 10 * (4 * l + 1) := by ring
    calc
      ∑ y ∈ Tset, markovPow K l a y
          ≤ ∑ _y ∈ Tset, q ^ l := Finset.sum_le_sum fun y _ => hshort l (by omega) a y
      _ = (Tset.card : ℝ) * q ^ l := by simp
      _ ≤ (10 * (4 * (l : ℝ) + 1)) * q ^ l := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_nn l)
            exact_mod_cast hcard_le
  have hstep_S_long : ∀ (j : ℕ), r < j →
      ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S), markovPow K j x y ≤
        10 * (4 * (r : ℝ) + 1) * q ^ r := by
    intro j hjr
    have hrw : ∀ y, markovPow K j x y = ∑ z, markovPow K (j - r) x z * markovPow K r z y := by
      intro y
      conv_lhs => rw [show j = (j - r) + r by omega]
      exact hpow_add (j - r) r x y
    simp_rw [hrw]
    rw [Finset.sum_comm]
    calc
      ∑ z, ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S),
            markovPow K (j - r) x z * markovPow K r z y
          = ∑ z, markovPow K (j - r) x z *
              ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S), markovPow K r z y := by
            refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ z, markovPow K (j - r) x z * (10 * (4 * (r : ℝ) + 1) * q ^ r) :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hstep_S_short r z hr1 le_rfl) (hpow_nn _ _ _)
      _ = (∑ z, markovPow K (j - r) x z) * (10 * (4 * (r : ℝ) + 1) * q ^ r) :=
            (Finset.sum_mul _ _ _).symm
      _ = 10 * (4 * (r : ℝ) + 1) * q ^ r := by
            rw [markovPow_row_sum K hK_row (j - r) x, one_mul]
  rw [sum_walkProb_lazy_by_bits K hK_diag]
  have hper_b : ∀ b : Fin n → Bool,
      ∑ γ ∈ Finset.univ.filter
          (fun γ : Fin (countTrue b + 1) → {u : U // u ∈ L} =>
            expandByBits b γ 0 = x ∧ ∃ t : Fin (n + 1), (expandByBits b γ t).1.1 ∈ S),
        walkProb K (countTrue b) γ ≤ 1 / 24 := by
    intro b
    set m := countTrue b
    have hm_le : m ≤ n := countTrue_le b
    have hsub :
        Finset.univ.filter
          (fun γ : Fin (m + 1) → {u : U // u ∈ L} =>
            expandByBits b γ 0 = x ∧ ∃ t : Fin (n + 1), (expandByBits b γ t).1.1 ∈ S) ⊆
        (Finset.univ : Finset (Fin m)).biUnion (fun j =>
          Finset.univ.filter (fun γ : Fin (m + 1) → {u : U // u ∈ L} =>
            γ 0 = x ∧ (γ j.succ).1.1 ∈ S)) := by
      intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, expandByBits_zero] at hγ
      rcases hγ with ⟨hγ0, t, htS⟩
      let j := prefixCount b t.1
      have hj_le : j ≤ m := prefixCount_le_countTrue b t.1
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have heq : expandByBits b γ t = γ 0 := by
          unfold expandByBits; congr 1; ext; exact hj0
        rw [heq, hγ0] at htS
        exact hxS htS
      let jf : Fin m := ⟨j - 1, by omega⟩
      refine Finset.mem_biUnion.mpr ⟨jf, Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ0, ?_⟩
      have hidx : jf.succ = ⟨j, Nat.lt_succ_of_le hj_le⟩ := Fin.ext (by simp [jf]; omega)
      rw [hidx]; exact htS
    have h1 :
        ∑ γ ∈ Finset.univ.filter
            (fun γ : Fin (m + 1) → {u : U // u ∈ L} =>
              expandByBits b γ 0 = x ∧ ∃ t : Fin (n + 1), (expandByBits b γ t).1.1 ∈ S),
          walkProb K m γ ≤
        ∑ j : Fin m,
          ∑ γ ∈ Finset.univ.filter (fun γ : Fin (m + 1) → {u : U // u ∈ L} =>
              γ 0 = x ∧ (γ j.succ).1.1 ∈ S), walkProb K m γ := by
      calc
        _ ≤ ∑ γ ∈ (Finset.univ : Finset (Fin m)).biUnion (fun j =>
              Finset.univ.filter (fun γ : Fin (m + 1) → {u : U // u ∈ L} =>
                γ 0 = x ∧ (γ j.succ).1.1 ∈ S)), walkProb K m γ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => walkProb_nonneg hK_nn m _
        _ ≤ _ := lemma61_sum_biUnion_le fun _ => walkProb_nonneg hK_nn m _
    have hfib_j : ∀ j : Fin m,
        ∑ γ ∈ Finset.univ.filter (fun γ : Fin (m + 1) → {u : U // u ∈ L} =>
            γ 0 = x ∧ (γ j.succ).1.1 ∈ S), walkProb K m γ =
        ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S),
          markovPow K (j.1 + 1) x y := by
      intro j
      have hjm : j.1 + 1 ≤ m := j.2
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun γ : Fin (m + 1) → {u : U // u ∈ L} => γ j.succ)
        (t := Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S))
        (fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2.2⟩)]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← sum_walkProb_at_time K hK_row hjm x y]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hyS : y.1.1 ∈ S := (Finset.mem_filter.mp hy).2
      have hidx : (⟨j.1 + 1, Nat.lt_succ_of_le hjm⟩ : Fin (m + 1)) = j.succ := rfl
      rw [hidx]
      constructor
      · rintro ⟨⟨h0, _⟩, hy'⟩; exact ⟨h0, hy'⟩
      · rintro ⟨h0, hy'⟩; exact ⟨⟨h0, hy'.symm ▸ hyS⟩, hy'⟩
    have hreindex :
        ∑ j : Fin m,
          ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S),
            markovPow K (j.1 + 1) x y =
        ∑ j ∈ Finset.Icc 1 m,
          ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S),
            markovPow K j x y := by
      refine Finset.sum_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    have hsplit :
        ∑ j ∈ Finset.Icc 1 m,
          ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S), markovPow K j x y ≤
        1 / 48 + 1 / 48 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun j => j ≤ r)]
      have hpart1 :
          ∑ j ∈ (Finset.Icc 1 m).filter (fun j => j ≤ r),
            ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S), markovPow K j x y ≤
          1 / 48 := by
        calc
          _ ≤ ∑ j ∈ (Finset.Icc 1 m).filter (fun j => j ≤ r), 10 * (4 * (j : ℝ) + 1) * q ^ j :=
                Finset.sum_le_sum fun j hj => by
                  have h1' : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
                  have h2' : j ≤ r := (Finset.mem_filter.mp hj).2
                  exact hstep_S_short j x h1' h2'
          _ ≤ ∑ j ∈ Finset.Icc 1 r, 10 * (4 * (j : ℝ) + 1) * q ^ j := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => by positivity)
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1,
                  (Finset.mem_filter.mp hj).2⟩
          _ ≤ 100 * q := exposed_short_geom_sum_le hq_nn hq_le r
          _ ≤ 1 / 48 := h100q
      have hpart2 :
          ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j ≤ r),
            ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S), markovPow K j x y ≤
          1 / 48 := by
        have hcard_le : ((Finset.Icc 1 m).filter (fun j => ¬ j ≤ r)).card ≤ n := by
          calc
            ((Finset.Icc 1 m).filter (fun j => ¬ j ≤ r)).card ≤ (Finset.Icc 1 m).card :=
              Finset.card_filter_le _ _
            _ = m := by simp
            _ ≤ n := hm_le
        calc
          _ ≤ ∑ _j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j ≤ r), 10 * (4 * (r : ℝ) + 1) * q ^ r :=
                Finset.sum_le_sum fun j hj => hstep_S_long j (by
                  have := (Finset.mem_filter.mp hj).2; omega)
          _ = (((Finset.Icc 1 m).filter (fun j => ¬ j ≤ r)).card : ℝ) *
                (10 * (4 * (r : ℝ) + 1) * q ^ r) := by simp
          _ ≤ (n : ℝ) * (10 * (4 * (r : ℝ) + 1) * q ^ r) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast hcard_le
          _ = (n : ℝ) * 10 * (4 * (r : ℝ) + 1) * q ^ r := by ring
          _ ≤ 1 / 48 := htail
      linarith
    calc
      ∑ γ ∈ Finset.univ.filter
          (fun γ : Fin (m + 1) → {u : U // u ∈ L} =>
            expandByBits b γ 0 = x ∧ ∃ t : Fin (n + 1), (expandByBits b γ t).1.1 ∈ S),
        walkProb K m γ
          ≤ ∑ j : Fin m,
              ∑ γ ∈ Finset.univ.filter (fun γ : Fin (m + 1) → {u : U // u ∈ L} =>
                γ 0 = x ∧ (γ j.succ).1.1 ∈ S), walkProb K m γ := h1
      _ = ∑ j : Fin m,
            ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S),
              markovPow K (j.1 + 1) x y := Finset.sum_congr rfl fun j _ => hfib_j j
      _ = ∑ j ∈ Finset.Icc 1 m,
            ∑ y ∈ Finset.univ.filter (fun y : {u : U // u ∈ L} => y.1.1 ∈ S),
              markovPow K j x y := hreindex
      _ ≤ 1 / 48 + 1 / 48 := hsplit
      _ = 1 / 24 := by norm_num
  calc
    ∑ b : Fin n → Bool, (1 / 2 : ℝ) ^ n *
        ∑ γ ∈ Finset.univ.filter
            (fun γ : Fin (countTrue b + 1) → {u : U // u ∈ L} =>
              expandByBits b γ 0 = x ∧ ∃ t : Fin (n + 1), (expandByBits b γ t).1.1 ∈ S),
          walkProb K (countTrue b) γ
        ≤ ∑ b : Fin n → Bool, (1 / 2 : ℝ) ^ n * (1 / 24 : ℝ) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hper_b b) (by positivity)
    _ = (∑ _b : Fin n → Bool, (1 / 2 : ℝ) ^ n) * (1 / 24 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = 1 / 24 := by rw [sum_bits_half_pow n, one_mul]

/-- Unconditioned `n`-step short-revisit probability (Case 1) under `lazyKernel K`. -/
theorem short_revisit_unconditioned_le
    {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ)
    (hK_nn : ∀ a b, 0 ≤ K a b) (hK_row : ∀ a, ∑ b, K a b = 1) (hK_diag : ∀ a, K a a = 0)
    (x : S) {u r n : ℕ} {q : ℝ} (hq_nn : 0 ≤ q) (hru : r ≤ u)
    (hshort : ∀ a b, markovPow K r a b ≤ q ^ r)
    (hlong_closed : ∀ (k : ℕ) (z : S), 1 ≤ k → markovPow K k z z ≠ 0 → u < k) :
    ∑ α ∈ Finset.univ.filter
        (fun α : Fin (n + 1) → S => α 0 = x ∧
          ∃ t₁ t₂ : Fin (n + 1), t₁ < t₂ ∧ α t₁ = α t₂ ∧
            ∃ s : Fin n, t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧ α s.castSucc ≠ α s.succ),
      walkProb (lazyKernel K) n α ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * q ^ r := by
  have hpow_nn : ∀ l a b, 0 ≤ markovPow K l a b := by
    intro l; induction l with
    | zero => intro a b; rw [markovPow.eq_1]; split_ifs <;> norm_num
    | succ l ih =>
      intro a b; rw [markovPow.eq_2]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hK_nn a z) (ih z b)
  let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    (fun p => p.1 < p.2)
  have hsub :
      Finset.univ.filter
        (fun α : Fin (n + 1) → S => α 0 = x ∧
          ∃ t₁ t₂ : Fin (n + 1), t₁ < t₂ ∧ α t₁ = α t₂ ∧
            ∃ s : Fin n, t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧ α s.castSucc ≠ α s.succ) ⊆
      pairs.biUnion (fun p =>
        Finset.univ.filter (fun α : Fin (n + 1) → S =>
          α 0 = x ∧ α p.1 = α p.2 ∧
            ∃ s : Fin n, p.1.1 ≤ s.1 ∧ s.1 < p.2.1 ∧ α s.castSucc ≠ α s.succ)) := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    rcases hα with ⟨h0, t₁, t₂, hlt, heq, hmv⟩
    exact Finset.mem_biUnion.mpr ⟨(t₁, t₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, heq, hmv⟩⟩
  have hpair_le : ∀ p ∈ pairs,
      ∑ α ∈ Finset.univ.filter (fun α : Fin (n + 1) → S =>
          α 0 = x ∧ α p.1 = α p.2 ∧
            ∃ s : Fin n, p.1.1 ≤ s.1 ∧ s.1 < p.2.1 ∧ α s.castSucc ≠ α s.succ),
        walkProb (lazyKernel K) n α ≤ q ^ r := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [sum_walkProb_lazy_by_bits K hK_diag]
    have hper_b : ∀ b : Fin n → Bool,
        ∑ γ ∈ Finset.univ.filter (fun γ : Fin (countTrue b + 1) → S =>
            expandByBits b γ 0 = x ∧ expandByBits b γ p.1 = expandByBits b γ p.2 ∧
              ∃ s : Fin n, p.1.1 ≤ s.1 ∧ s.1 < p.2.1 ∧
                expandByBits b γ s.castSucc ≠ expandByBits b γ s.succ),
          walkProb K (countTrue b) γ ≤ q ^ r := by
      intro b
      set m := countTrue b
      set k₁ := prefixCount b p.1.1
      set k₂ := prefixCount b p.2.1
      have hk12 : k₁ ≤ k₂ := prefixCount_mono b (le_of_lt hlt)
      have hk2m : k₂ ≤ m := prefixCount_le_countTrue b p.2.1
      by_cases hkeq : k₁ = k₂
      · have hempty :
            Finset.univ.filter (fun γ : Fin (m + 1) → S =>
              expandByBits b γ 0 = x ∧ expandByBits b γ p.1 = expandByBits b γ p.2 ∧
                ∃ s : Fin n, p.1.1 ≤ s.1 ∧ s.1 < p.2.1 ∧
                  expandByBits b γ s.castSucc ≠ expandByBits b γ s.succ) = ∅ := by
          ext γ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, s, hs1, hs2, hne⟩
          have h1 := prefixCount_mono b hs1
          have h2 := prefixCount_mono b (show s.1 + 1 ≤ p.2.1 by omega)
          have h3 := prefixCount_mono b (show s.1 ≤ s.1 + 1 by omega)
          have hsc : prefixCount b (s.1 + 1) = prefixCount b s.1 := by omega
          have hstep : expandByBits b γ s.succ = expandByBits b γ s.castSucc := by
            unfold expandByBits; congr 1; ext; exact hsc
          exact hne hstep.symm
        rw [hempty, Finset.sum_empty]
        exact pow_nonneg hq_nn r
      · have hpos_diff : 1 ≤ k₂ - k₁ := by omega
        have hsubγ :
            Finset.univ.filter (fun γ : Fin (m + 1) → S =>
              expandByBits b γ 0 = x ∧ expandByBits b γ p.1 = expandByBits b γ p.2 ∧
                ∃ s : Fin n, p.1.1 ≤ s.1 ∧ s.1 < p.2.1 ∧
                  expandByBits b γ s.castSucc ≠ expandByBits b γ s.succ) ⊆
            Finset.univ.filter (fun γ : Fin (m + 1) → S =>
              γ 0 = x ∧ γ ⟨k₁, by omega⟩ = γ ⟨k₂, by omega⟩) := by
          intro γ hγ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, expandByBits_zero] at hγ ⊢
          exact ⟨hγ.1, hγ.2.1⟩
        calc
          _ ≤ ∑ γ ∈ Finset.univ.filter (fun γ : Fin (m + 1) → S =>
                γ 0 = x ∧ γ ⟨k₁, by omega⟩ = γ ⟨k₂, by omega⟩), walkProb K m γ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubγ fun _ _ _ => walkProb_nonneg hK_nn m _
          _ = ∑ z : S, markovPow K k₁ x z * markovPow K (k₂ - k₁) z z :=
              sum_walkProb_self_return K hK_row hk12 hk2m x
          _ ≤ ∑ z : S, markovPow K k₁ x z * q ^ r := by
                refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hpow_nn _ _ _)
                by_cases hz : markovPow K (k₂ - k₁) z z = 0
                · rw [hz]; exact pow_nonneg hq_nn r
                · have hgt : u < k₂ - k₁ := hlong_closed (k₂ - k₁) z hpos_diff hz
                  exact markovPow_le_of_ge K hK_nn hK_row (by omega : r ≤ k₂ - k₁) hshort z z
          _ = (∑ z : S, markovPow K k₁ x z) * q ^ r := (Finset.sum_mul _ _ _).symm
          _ = q ^ r := by rw [markovPow_row_sum K hK_row k₁ x, one_mul]
    calc
      ∑ b : Fin n → Bool, (1 / 2 : ℝ) ^ n * _
          ≤ ∑ b : Fin n → Bool, (1 / 2 : ℝ) ^ n * q ^ r :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hper_b b) (by positivity)
      _ = (∑ _b : Fin n → Bool, (1 / 2 : ℝ) ^ n) * q ^ r := (Finset.sum_mul _ _ _).symm
      _ = q ^ r := by rw [sum_bits_half_pow n, one_mul]
  have hcard_pairs : pairs.card ≤ (n + 1) ^ 2 := by
    calc
      pairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).card :=
        Finset.card_filter_le _ _
      _ = (n + 1) ^ 2 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
  calc
    _ ≤ ∑ α ∈ pairs.biUnion (fun p =>
          Finset.univ.filter (fun α : Fin (n + 1) → S =>
            α 0 = x ∧ α p.1 = α p.2 ∧
              ∃ s : Fin n, p.1.1 ≤ s.1 ∧ s.1 < p.2.1 ∧ α s.castSucc ≠ α s.succ)),
          walkProb (lazyKernel K) n α :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          walkProb_nonneg (lazyKernel_nonneg K hK_nn) n _
    _ ≤ ∑ p ∈ pairs, ∑ α ∈ Finset.univ.filter (fun α : Fin (n + 1) → S =>
          α 0 = x ∧ α p.1 = α p.2 ∧
            ∃ s : Fin n, p.1.1 ≤ s.1 ∧ s.1 < p.2.1 ∧ α s.castSucc ≠ α s.succ),
          walkProb (lazyKernel K) n α :=
        lemma61_sum_biUnion_le fun _ => walkProb_nonneg (lazyKernel_nonneg K hK_nn) n _
    _ ≤ ∑ _p ∈ pairs, q ^ r := Finset.sum_le_sum hpair_le
    _ = (pairs.card : ℝ) * q ^ r := by simp
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * q ^ r := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_nn r)
          exact_mod_cast hcard_pairs

/-- Long-gap revisit bridge bound (Case 2) using `bridge_prefix_suffix_joint_comparison`,
double coin-flip decomposition, and `pmChainQ_closed_and_join_long`. -/
theorem long_revisit_bridge_le
    {S : Type*} [Fintype S] [DecidableEq S]
    (Q QRev : S → S → ℝ) (π : S → ℝ)
    (hQ_nn : ∀ a b, 0 ≤ Q a b) (hQ_row : ∀ a, ∑ b, Q a b = 1) (hQ_diag : ∀ a, Q a a = 0)
    (hQR_nn : ∀ a b, 0 ≤ QRev a b) (hQR_row : ∀ a, ∑ b, QRev a b = 1) (hQR_diag : ∀ a, QRev a a = 0)
    (hbal : ∀ a b, π a * lazyKernel Q a b = π b * lazyKernel QRev b a)
    {τ u r : ℕ} (h2ru : 2 * r ≤ u) (hu_lt : u < 2 * r + 2)
    (x : S) {q : ℝ} (hq_nn : 0 ≤ q)
    (hmix_hi : ∀ j : ℕ, τ ≤ j → ∀ a b, markovPow (lazyKernel Q) j a b ≤ (3 / 2 : ℝ) * π b)
    (hmix_lo : (1 / 2 : ℝ) * π x ≤ markovPow (lazyKernel Q) (3 * τ) x x)
    (hshortQ : ∀ a b, markovPow Q r a b ≤ q ^ r)
    (hshortQR : ∀ a b, markovPow QRev r a b ≤ q ^ r)
    (hjoin_long : ∀ (k₁ k₂ : ℕ) (z : S), 1 ≤ k₁ + k₂ →
      markovPow Q k₁ x z ≠ 0 → markovPow QRev k₂ x z ≠ 0 → u < k₁ + k₂) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
        ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
        ∃ t₁ t₂ : Fin (3 * τ + 1), t₁.1 + τ ≤ t₂.1 ∧ ω t₁ = ω t₂ ∧
          ∃ s : Fin (3 * τ), (s.1 < t₁.1 ∨ t₂.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ),
      walkProb (lazyKernel Q) (3 * τ) ω ≤
    3 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r * markovPow (lazyKernel Q) (3 * τ) x x := by
  have hL_nn := lazyKernel_nonneg Q hQ_nn
  have hLR_nn := lazyKernel_nonneg QRev hQR_nn
  have hpowQ_nn : ∀ l a b, 0 ≤ markovPow Q l a b := by
    intro l; induction l with
    | zero => intro a b; rw [markovPow.eq_1]; split_ifs <;> norm_num
    | succ l ih =>
      intro a b; rw [markovPow.eq_2]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hQ_nn a z) (ih z b)
  have hpowQR_nn : ∀ l a b, 0 ≤ markovPow QRev l a b := by
    intro l; induction l with
    | zero => intro a b; rw [markovPow.eq_1]; split_ifs <;> norm_num
    | succ l ih =>
      intro a b; rw [markovPow.eq_2]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hQR_nn a z) (ih z b)
  let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin (3 * τ + 1) × Fin (3 * τ + 1))).filter
    (fun p => p.1.1 + τ ≤ p.2.1)
  have hsub :
      Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
        ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
        ∃ t₁ t₂ : Fin (3 * τ + 1), t₁.1 + τ ≤ t₂.1 ∧ ω t₁ = ω t₂ ∧
          ∃ s : Fin (3 * τ), (s.1 < t₁.1 ∨ t₂.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ) ⊆
      pairs.biUnion (fun p =>
        Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
          ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧ ω p.1 = ω p.2 ∧
            ∃ s : Fin (3 * τ), (s.1 < p.1.1 ∨ p.2.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rcases hω with ⟨h0, hl, t₁, t₂, hgap, heq, hmv⟩
    exact Finset.mem_biUnion.mpr ⟨(t₁, t₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgap⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl, heq, hmv⟩⟩
  have hpair_le : ∀ p ∈ pairs,
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
          ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧ ω p.1 = ω p.2 ∧
            ∃ s : Fin (3 * τ), (s.1 < p.1.1 ∨ p.2.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ),
        walkProb (lazyKernel Q) (3 * τ) ω ≤
      3 * markovPow (lazyKernel Q) (3 * τ) x x * q ^ r := by
    intro p hp
    have hgap : p.1.1 + τ ≤ p.2.1 := (Finset.mem_filter.mp hp).2
    let k₁ := p.1.1
    let k₂ := 3 * τ - p.2.1
    have hk_le : k₁ + k₂ ≤ 3 * τ := by omega
    have hmid_ge : τ ≤ 3 * τ - k₁ - k₂ := by omega
    let P : (Fin (k₁ + 1) → S) → (Fin (k₂ + 1) → S) → Prop := fun α β =>
      α (Fin.last k₁) = β (Fin.last k₂) ∧
      ((∃ s : Fin k₁, α s.castSucc ≠ α s.succ) ∨ (∃ s : Fin k₂, β s.castSucc ≠ β s.succ))
    have hset_sub :
        Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
          ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧ ω p.1 = ω p.2 ∧
            ∃ s : Fin (3 * τ), (s.1 < p.1.1 ∨ p.2.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ) ⊆
        Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
          ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
            P (walkPrefix k₁ (by omega) ω) (walkPrefix k₂ (by omega) (revWalk ω))) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rcases hω with ⟨h0, hl, heq, s, hs_out, hs_ne⟩
      refine ⟨h0, hl, ?_, ?_⟩
      · have e1 : walkPrefix k₁ (by omega) ω (Fin.last k₁) = ω p.1 := by
          unfold walkPrefix; congr 1
        have e2 : walkPrefix k₂ (by omega) (revWalk ω) (Fin.last k₂) = ω p.2 := by
          unfold walkPrefix revWalk; congr 1; ext; simp only [Fin.rev, Fin.val_last]; omega
        rw [e1, e2]; exact heq
      · rcases hs_out with hs1 | hs2
        · refine Or.inl ⟨⟨s.1, hs1⟩, ?_⟩
          have e1 : walkPrefix k₁ (by omega) ω (⟨s.1, hs1⟩ : Fin k₁).castSucc = ω s.castSucc := rfl
          have e2 : walkPrefix k₁ (by omega) ω (⟨s.1, hs1⟩ : Fin k₁).succ = ω s.succ := rfl
          rw [e1, e2]; exact hs_ne
        · have hs_lt : 3 * τ - 1 - s.1 < k₂ := by omega
          refine Or.inr ⟨⟨3 * τ - 1 - s.1, hs_lt⟩, ?_⟩
          have e1 : walkPrefix k₂ (by omega) (revWalk ω) (⟨3 * τ - 1 - s.1, hs_lt⟩ : Fin k₂).castSucc =
              ω s.succ := by
            unfold walkPrefix revWalk; congr 1; ext; simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]; omega
          have e2 : walkPrefix k₂ (by omega) (revWalk ω) (⟨3 * τ - 1 - s.1, hs_lt⟩ : Fin k₂).succ =
              ω s.castSucc := by
            unfold walkPrefix revWalk; congr 1; ext; simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]; omega
          rw [e1, e2]; exact hs_ne.symm
    have hcmp := bridge_prefix_suffix_joint_comparison (lazyKernel Q) (lazyKernel QRev) π hk_le x
      hL_nn hLR_nn hbal (hmix_hi _ hmid_ge) hmix_lo P
    have hprod_le :
        ∑ α ∈ Finset.univ.filter (fun α : Fin (k₁ + 1) → S => α 0 = x),
          ∑ β ∈ Finset.univ.filter (fun β : Fin (k₂ + 1) → S => β 0 = x ∧ P α β),
            walkProb (lazyKernel Q) k₁ α * walkProb (lazyKernel QRev) k₂ β ≤ q ^ r := by
      have hrew :
          ∑ α ∈ Finset.univ.filter (fun α : Fin (k₁ + 1) → S => α 0 = x),
            ∑ β ∈ Finset.univ.filter (fun β : Fin (k₂ + 1) → S => β 0 = x ∧ P α β),
              walkProb (lazyKernel Q) k₁ α * walkProb (lazyKernel QRev) k₂ β =
          ∑ α : Fin (k₁ + 1) → S,
            ∑ β ∈ Finset.univ.filter (fun β : Fin (k₂ + 1) → S => α 0 = x ∧ β 0 = x ∧ P α β),
              walkProb (lazyKernel Q) k₁ α * walkProb (lazyKernel QRev) k₂ β := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hα0 : α 0 = x
        · simp only [hα0, ↓reduceIte, true_and]
        · simp only [hα0, ↓reduceIte, false_and, Finset.filter_false, Finset.sum_empty]
      rw [hrew, sum_walkProb_lazy_pair_by_bits Q QRev hQ_diag hQR_diag]
      have hper_bb : ∀ (b₁ : Fin k₁ → Bool) (b₂ : Fin k₂ → Bool),
          ∑ γ₁ : Fin (countTrue b₁ + 1) → S,
            ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (countTrue b₂ + 1) → S =>
                expandByBits b₁ γ₁ 0 = x ∧ expandByBits b₂ γ₂ 0 = x ∧
                P (expandByBits b₁ γ₁) (expandByBits b₂ γ₂)),
              walkProb Q (countTrue b₁) γ₁ * walkProb QRev (countTrue b₂) γ₂ ≤ q ^ r := by
        intro b₁ b₂
        set m₁ := countTrue b₁
        set m₂ := countTrue b₂
        by_cases hm0 : m₁ + m₂ = 0
        · have hm1 : m₁ = 0 := by omega
          have hm2 : m₂ = 0 := by omega
          have hzero : ∀ γ₁ : Fin (m₁ + 1) → S,
              Finset.univ.filter (fun γ₂ : Fin (m₂ + 1) → S =>
                expandByBits b₁ γ₁ 0 = x ∧ expandByBits b₂ γ₂ 0 = x ∧
                P (expandByBits b₁ γ₁) (expandByBits b₂ γ₂)) = ∅ := by
            intro γ₁; ext γ₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨_, _, _, hmv⟩
            rcases hmv with ⟨s, hs⟩ | ⟨s, hs⟩
            · have hb0 : b₁ s = false := by
                by_contra htrue
                have hbt : b₁ s = true := Bool.eq_true_of_not_eq_false htrue
                have := prefixCount_lt_of_true b₁ hbt
                omega
              exact hs (expandByBits_step_false b₁ γ₁ hb0).symm
            · have hb0 : b₂ s = false := by
                by_contra htrue
                have hbt : b₂ s = true := Bool.eq_true_of_not_eq_false htrue
                have := prefixCount_lt_of_true b₂ hbt
                omega
              exact hs (expandByBits_step_false b₂ γ₂ hb0).symm
          have hsum0 :
              ∑ γ₁ : Fin (m₁ + 1) → S,
                ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (m₂ + 1) → S =>
                    expandByBits b₁ γ₁ 0 = x ∧ expandByBits b₂ γ₂ 0 = x ∧
                    P (expandByBits b₁ γ₁) (expandByBits b₂ γ₂)),
                  walkProb Q m₁ γ₁ * walkProb QRev m₂ γ₂ = 0 :=
            Finset.sum_eq_zero fun γ₁ _ => by rw [hzero γ₁, Finset.sum_empty]
          rw [hsum0]
          exact pow_nonneg hq_nn r
        · have hm_pos : 1 ≤ m₁ + m₂ := by omega
          have hsub_join :
              ∑ γ₁ : Fin (m₁ + 1) → S,
                ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (m₂ + 1) → S =>
                    expandByBits b₁ γ₁ 0 = x ∧ expandByBits b₂ γ₂ 0 = x ∧
                    P (expandByBits b₁ γ₁) (expandByBits b₂ γ₂)),
                  walkProb Q m₁ γ₁ * walkProb QRev m₂ γ₂ ≤
              ∑ z : S, markovPow Q m₁ x z * markovPow QRev m₂ x z := by
            have hle_inner :
                ∑ γ₁ : Fin (m₁ + 1) → S,
                  ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (m₂ + 1) → S =>
                      expandByBits b₁ γ₁ 0 = x ∧ expandByBits b₂ γ₂ 0 = x ∧
                      P (expandByBits b₁ γ₁) (expandByBits b₂ γ₂)),
                    walkProb Q m₁ γ₁ * walkProb QRev m₂ γ₂ ≤
                ∑ γ₁ ∈ Finset.univ.filter (fun γ₁ : Fin (m₁ + 1) → S => γ₁ 0 = x),
                  ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (m₂ + 1) → S =>
                      γ₂ 0 = x ∧ γ₂ (Fin.last m₂) = γ₁ (Fin.last m₁)),
                    walkProb Q m₁ γ₁ * walkProb QRev m₂ γ₂ := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun γ₁ _ => ?_
              by_cases hγ1 : γ₁ 0 = x
              · simp only [hγ1, ↓reduceIte]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ₂ hγ₂ => ?_) (fun γ₂ _ _ =>
                  mul_nonneg (walkProb_nonneg hQ_nn m₁ γ₁) (walkProb_nonneg hQR_nn m₂ γ₂))
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ₂ ⊢
                rw [expandByBits_zero, expandByBits_zero] at hγ₂
                refine ⟨hγ₂.2.1, ?_⟩
                have hlast := hγ₂.2.2.1
                rw [expandByBits_last, expandByBits_last] at hlast
                exact hlast.symm
              · simp only [hγ1, ↓reduceIte]
                have hempty :
                    Finset.univ.filter (fun γ₂ : Fin (m₂ + 1) → S =>
                      expandByBits b₁ γ₁ 0 = x ∧ expandByBits b₂ γ₂ 0 = x ∧
                      P (expandByBits b₁ γ₁) (expandByBits b₂ γ₂)) = ∅ := by
                  ext γ₂
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.notMem_empty, iff_false]
                  rintro ⟨h0, _, _⟩
                  rw [expandByBits_zero] at h0
                  exact hγ1 h0
                rw [hempty, Finset.sum_empty]
            have hsum_z :
                ∑ γ₁ ∈ Finset.univ.filter (fun γ₁ : Fin (m₁ + 1) → S => γ₁ 0 = x),
                  ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (m₂ + 1) → S =>
                      γ₂ 0 = x ∧ γ₂ (Fin.last m₂) = γ₁ (Fin.last m₁)),
                    walkProb Q m₁ γ₁ * walkProb QRev m₂ γ₂ =
                ∑ z : S, markovPow Q m₁ x z * markovPow QRev m₂ x z := by
              have hfac : ∀ γ₁ : Fin (m₁ + 1) → S,
                  ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (m₂ + 1) → S =>
                      γ₂ 0 = x ∧ γ₂ (Fin.last m₂) = γ₁ (Fin.last m₁)),
                    walkProb Q m₁ γ₁ * walkProb QRev m₂ γ₂ =
                  walkProb Q m₁ γ₁ * markovPow QRev m₂ x (γ₁ (Fin.last m₁)) := fun γ₁ => by
                rw [← Finset.mul_sum, sum_walkProb_eq_markovPow]
              simp_rw [hfac]
              rw [← Finset.sum_fiberwise_of_maps_to
                (g := fun γ₁ : Fin (m₁ + 1) → S => γ₁ (Fin.last m₁))
                (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun z _ => ?_
              have hcongr :
                  ∑ γ₁ ∈ (Finset.univ.filter (fun γ₁ : Fin (m₁ + 1) → S => γ₁ 0 = x)).filter
                      (fun γ₁ => γ₁ (Fin.last m₁) = z),
                    walkProb Q m₁ γ₁ * markovPow QRev m₂ x (γ₁ (Fin.last m₁)) =
                  ∑ γ₁ ∈ Finset.univ.filter (fun γ₁ : Fin (m₁ + 1) → S =>
                      γ₁ 0 = x ∧ γ₁ (Fin.last m₁) = z),
                    walkProb Q m₁ γ₁ * markovPow QRev m₂ x z := by
                refine Finset.sum_congr ?_ fun γ₁ hγ₁ => by
                  rw [(Finset.mem_filter.mp hγ₁).2.2]
                ext γ₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hcongr, ← Finset.sum_mul, sum_walkProb_eq_markovPow]
            exact hsum_z ▸ hle_inner
          refine le_trans hsub_join ?_
          by_cases hgt : u < m₁ + m₂
          · have hcases : r ≤ m₁ ∨ r ≤ m₂ := by omega
            rcases hcases with hr1 | hr2
            · calc
                ∑ z : S, markovPow Q m₁ x z * markovPow QRev m₂ x z
                    ≤ ∑ z : S, q ^ r * markovPow QRev m₂ x z :=
                      Finset.sum_le_sum fun z _ =>
                        mul_le_mul_of_nonneg_right
                          (markovPow_le_of_ge Q hQ_nn hQ_row hr1 hshortQ x z) (hpowQR_nn _ _ _)
                _ = q ^ r * ∑ z : S, markovPow QRev m₂ x z := (Finset.mul_sum _ _ _).symm
                _ = q ^ r := by rw [markovPow_row_sum QRev hQR_row m₂ x, mul_one]
            · calc
                ∑ z : S, markovPow Q m₁ x z * markovPow QRev m₂ x z
                    ≤ ∑ z : S, markovPow Q m₁ x z * q ^ r :=
                      Finset.sum_le_sum fun z _ =>
                        mul_le_mul_of_nonneg_left
                          (markovPow_le_of_ge QRev hQR_nn hQR_row hr2 hshortQR x z) (hpowQ_nn _ _ _)
                _ = (∑ z : S, markovPow Q m₁ x z) * q ^ r := (Finset.sum_mul _ _ _).symm
                _ = q ^ r := by rw [markovPow_row_sum Q hQ_row m₁ x, one_mul]
          · have hzero : ∀ z : S, markovPow Q m₁ x z * markovPow QRev m₂ x z = 0 := by
              intro z
              by_cases h1 : markovPow Q m₁ x z = 0
              · rw [h1, zero_mul]
              · by_cases h2 : markovPow QRev m₂ x z = 0
                · rw [h2, mul_zero]
                · exact absurd (hjoin_long m₁ m₂ z hm_pos h1 h2) hgt
            simp_rw [hzero, Finset.sum_const_zero]
            exact pow_nonneg hq_nn r
      calc
        ∑ b₁ : Fin k₁ → Bool, ∑ b₂ : Fin k₂ → Bool,
            (1 / 2 : ℝ) ^ k₁ * (1 / 2 : ℝ) ^ k₂ * _
            ≤ ∑ b₁ : Fin k₁ → Bool, ∑ b₂ : Fin k₂ → Bool,
                (1 / 2 : ℝ) ^ k₁ * (1 / 2 : ℝ) ^ k₂ * q ^ r :=
              Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ =>
                mul_le_mul_of_nonneg_left (hper_bb b₁ b₂) (by positivity)
        _ = (∑ _b₁ : Fin k₁ → Bool, (1 / 2 : ℝ) ^ k₁) *
              ((∑ _b₂ : Fin k₂ → Bool, (1 / 2 : ℝ) ^ k₂) * q ^ r) := by
              have h1 :
                  ∑ _b₂ : Fin k₂ → Bool, (1 / 2 : ℝ) ^ k₁ * (1 / 2 : ℝ) ^ k₂ * q ^ r =
                    (1 / 2 : ℝ) ^ k₁ * ((∑ _b₂ : Fin k₂ → Bool, (1 / 2 : ℝ) ^ k₂) * q ^ r) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => by ring
              rw [Finset.sum_congr rfl fun _ _ => h1, ← Finset.sum_mul]
        _ = q ^ r := by rw [sum_bits_half_pow k₁, sum_bits_half_pow k₂, one_mul, one_mul]
    have hpow_nn_3τ : 0 ≤ markovPow (lazyKernel Q) (3 * τ) x x := by
      rw [← sum_walkProb_eq_markovPow]
      exact Finset.sum_nonneg fun _ _ => walkProb_nonneg hL_nn (3 * τ) _
    calc
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
            ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧ ω p.1 = ω p.2 ∧
              ∃ s : Fin (3 * τ), (s.1 < p.1.1 ∨ p.2.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ),
          walkProb (lazyKernel Q) (3 * τ) ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
              ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
                P (walkPrefix k₁ (by omega) ω) (walkPrefix k₂ (by omega) (revWalk ω))),
              walkProb (lazyKernel Q) (3 * τ) ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hset_sub fun _ _ _ =>
              walkProb_nonneg hL_nn (3 * τ) _
      _ ≤ 3 * markovPow (lazyKernel Q) (3 * τ) x x * _ := hcmp
      _ ≤ 3 * markovPow (lazyKernel Q) (3 * τ) x x * q ^ r :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hcard_pairs : pairs.card ≤ (3 * τ + 1) ^ 2 := by
    calc
      pairs.card ≤ (Finset.univ ×ˢ Finset.univ :
          Finset (Fin (3 * τ + 1) × Fin (3 * τ + 1))).card := Finset.card_filter_le _ _
      _ = (3 * τ + 1) ^ 2 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
  have hpow_nn_3τ : 0 ≤ markovPow (lazyKernel Q) (3 * τ) x x := by
    rw [← sum_walkProb_eq_markovPow]
    exact Finset.sum_nonneg fun _ _ => walkProb_nonneg hL_nn (3 * τ) _
  calc
    _ ≤ ∑ ω ∈ pairs.biUnion (fun p =>
          Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
            ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧ ω p.1 = ω p.2 ∧
              ∃ s : Fin (3 * τ), (s.1 < p.1.1 ∨ p.2.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ)),
          walkProb (lazyKernel Q) (3 * τ) ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => walkProb_nonneg hL_nn (3 * τ) _
    _ ≤ ∑ p ∈ pairs, ∑ ω ∈ Finset.univ.filter (fun ω : Fin (3 * τ + 1) → S =>
          ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧ ω p.1 = ω p.2 ∧
            ∃ s : Fin (3 * τ), (s.1 < p.1.1 ∨ p.2.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ),
          walkProb (lazyKernel Q) (3 * τ) ω :=
        lemma61_sum_biUnion_le fun _ => walkProb_nonneg hL_nn (3 * τ) _
    _ ≤ ∑ _p ∈ pairs, (3 * markovPow (lazyKernel Q) (3 * τ) x x * q ^ r) :=
        Finset.sum_le_sum hpair_le
    _ = (pairs.card : ℝ) * (3 * markovPow (lazyKernel Q) (3 * τ) x x * q ^ r) := by simp
    _ ≤ ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * (3 * markovPow (lazyKernel Q) (3 * τ) x x * q ^ r) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard_pairs
    _ = 3 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r * markovPow (lazyKernel Q) (3 * τ) x x := by ring

/-- Master admissible bridge lower bound: under uniform `(6.2)` mixing, short-step kernel
decay, high girth, and the exposed-ball bound on `S`, the total `pmLazy p φ` mass of
positive-probability admissible length-`3 τ` bridges from `x` to `x` is at least `1 / (8 N)`. -/
theorem admissible_bridge_mass_lb
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj]
    (hJU : J ≤ Spec.induceFinset H U)
    {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (p : U → U → ℝ) (D : ℝ) (hD : 6 ≤ D)
    (hp_symm : ∀ u v, p u v = p v u)
    (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (hp_deg : ∀ u, ∑ v, p u v = 1)
    (φ : {u : U // u ∈ L} ≃ {v : U // v ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    (hne : Nonempty {u : U // u ∈ L})
    (S : Finset V) (x : {u : U // u ∈ L}) (hxS : x.1.1 ∉ S)
    {τ u r : ℕ} {q : ℝ}
    (hq_nn : 0 ≤ q) (h3Dq : 3 / D ≤ q) (hq_le : q ≤ 1 / 4) (h100q : 100 * q ≤ 1 / 48)
    (hr1 : 1 ≤ r) (h2ru : 2 * r ≤ u) (hu_lt : u < 2 * r + 2)
    (hgirth : Spec.girthGt H (4 * u))
    (hS_ball : ∀ v : V, ∀ l : ℕ, 1 ≤ l → l ≤ u →
      (S ∩ Spec.ballFinset H v l).card ≤ 10 * (2 * l + 1))
    (hmix : ∀ j : ℕ, τ ≤ j → ∀ a b : {u : U // u ∈ L},
      ((1 / 2 : ℝ) * pmStationary p φ b ≤ markovPow (pmLazy p φ) j a b ∧
        markovPow (pmLazy p φ) j a b ≤ (3 / 2 : ℝ) * pmStationary p φ b) ∧
      ((1 / 2 : ℝ) * pmStationary p φ b ≤ markovPow (pmLazyRev p φ) j a b ∧
        markovPow (pmLazyRev p φ) j a b ≤ (3 / 2 : ℝ) * pmStationary p φ b))
    (htail_S : ((2 * τ : ℕ) : ℝ) * 10 * (4 * (r : ℝ) + 1) * q ^ r ≤ 1 / 48)
    (htail_stay : (1 / 2 : ℝ) ^ (3 * τ) ≤ (1 / 12 : ℝ) * markovPow (pmLazy p φ) (3 * τ) x x)
    (htail_c1 : 6 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r ≤ 1 / 24)
    (htail_c2 : 3 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r ≤ 1 / 24) :
    1 / (8 * (Fintype.card {u : U // u ∈ L} : ℝ)) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
          IsAdmissibleBridge S x ω ∧ walkProb (pmLazy p φ) (3 * τ) ω ≠ 0),
        walkProb (pmLazy p φ) (3 * τ) ω := by
  rcases pmChainQ_props hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ hφ hne with
    ⟨hQ_nn, hQ_row, hQR_nn, hQR_row, hpi_pos, _, hbalQ, _, _, _, _, hpi_bnd⟩
  have hQ_diag : ∀ a, pmChainQ p φ a a = 0 := fun a => by simp [pmChainQ]
  have hQR_diag : ∀ a, pmChainQRev p φ a a = 0 := fun a => by simp [pmChainQRev]
  have hL_nn : ∀ a b, 0 ≤ pmLazy p φ a b := lazyKernel_nonneg _ hQ_nn
  have hLR_nn : ∀ a b, 0 ≤ pmLazyRev p φ a b := lazyKernel_nonneg _ hQR_nn
  have hbalL : ∀ a b, pmStationary p φ a * pmLazy p φ a b =
      pmStationary p φ b * pmLazyRev p φ b a := pmLazy_rev_balance p φ hbalQ
  have hM_lo : (1 / 2 : ℝ) * pmStationary p φ x ≤ markovPow (pmLazy p φ) (3 * τ) x x :=
    (hmix (3 * τ) (by omega) x x).1.1
  have hM_nn : 0 ≤ markovPow (pmLazy p φ) (3 * τ) x x :=
    le_trans (by positivity [hpi_pos x]) hM_lo
  have hshortQ : ∀ l : ℕ, l ≤ u → ∀ a b, markovPow (pmChainQ p φ) l a b ≤ q ^ l := fun l hl a b =>
    le_trans (pmChainQ_pow_le_short H U J hJU hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ hφ hne
      hl hgirth a b).1 (pow_le_pow_left₀ (by positivity) h3Dq l)
  have hshortQR : ∀ l : ℕ, l ≤ u → ∀ a b, markovPow (pmChainQRev p φ) l a b ≤ q ^ l := fun l hl a b =>
    le_trans (pmChainQ_pow_le_short H U J hJU hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ hφ hne
      hl hgirth a b).2 (pow_le_pow_left₀ (by positivity) h3Dq l)
  have hballQ : ∀ l a b, markovPow (pmChainQ p φ) l a b ≠ 0 →
      b.1.1 ∈ Spec.ballFinset H a.1.1 (2 * l) := fun l a b =>
    (pmChainQ_pow_pos_mem_ball H U J hJU p hp_zero φ hφ l a b).1
  have hballQR : ∀ l a b, markovPow (pmChainQRev p φ) l a b ≠ 0 →
      b.1.1 ∈ Spec.ballFinset H a.1.1 (2 * l) := fun l a b =>
    (pmChainQ_pow_pos_mem_ball H U J hJU p hp_zero φ hφ l a b).2
  have hlong := pmChainQ_closed_and_join_long H U J hJU p hp_zero φ hφ hgirth
  set M := markovPow (pmLazy p φ) (3 * τ) x x
  let All := Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
    ω 0 = x ∧ ω (Fin.last (3 * τ)) = x)
  let Adm := Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
    IsAdmissibleBridge S x ω)
  let BadS_pre := Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
    ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
      ∃ t : Fin (2 * τ + 1), (walkPrefix (2 * τ) (by omega) ω t).1.1 ∈ S)
  let BadS_suf := Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
    ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
      ∃ t : Fin (2 * τ + 1), (walkPrefix (2 * τ) (by omega) (revWalk ω) t).1.1 ∈ S)
  let BadStay := Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
    ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧ countTrue (moveBits ω) = 0)
  let BadC1_pre := Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
    ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
      ∃ t₁ t₂ : Fin (2 * τ + 1), t₁ < t₂ ∧
        walkPrefix (2 * τ) (by omega) ω t₁ = walkPrefix (2 * τ) (by omega) ω t₂ ∧
        ∃ s : Fin (2 * τ), t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧
          walkPrefix (2 * τ) (by omega) ω s.castSucc ≠ walkPrefix (2 * τ) (by omega) ω s.succ)
  let BadC1_suf := Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
    ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
      ∃ t₁ t₂ : Fin (2 * τ + 1), t₁ < t₂ ∧
        walkPrefix (2 * τ) (by omega) (revWalk ω) t₁ = walkPrefix (2 * τ) (by omega) (revWalk ω) t₂ ∧
        ∃ s : Fin (2 * τ), t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧
          walkPrefix (2 * τ) (by omega) (revWalk ω) s.castSucc ≠
          walkPrefix (2 * τ) (by omega) (revWalk ω) s.succ)
  let BadC2 := Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
    ω 0 = x ∧ ω (Fin.last (3 * τ)) = x ∧
      ∃ t₁ t₂ : Fin (3 * τ + 1), t₁.1 + τ ≤ t₂.1 ∧ ω t₁ = ω t₂ ∧
        ∃ s : Fin (3 * τ), (s.1 < t₁.1 ∨ t₂.1 ≤ s.1) ∧ ω s.castSucc ≠ ω s.succ)
  have hAdm_nz :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (3 * τ + 1) → {u : U // u ∈ L} =>
          IsAdmissibleBridge S x ω ∧ walkProb (pmLazy p φ) (3 * τ) ω ≠ 0),
        walkProb (pmLazy p φ) (3 * τ) ω =
      ∑ ω ∈ Adm, walkProb (pmLazy p φ) (3 * τ) ω := by
    refine Finset.sum_subset (fun ω hω => ?_) fun ω hω hnot => ?_
    · simp only [Adm, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact hω.1
    · simp only [Adm, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hω hnot
      by_contra hne0; exact hnot hω hne0
  rw [hAdm_nz]
  have hcover : All ⊆ Adm ∪ (BadS_pre ∪ BadS_suf ∪ BadStay ∪ BadC1_pre ∪ BadC1_suf ∪ BadC2) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨h0, hl⟩
    by_cases hAdm : IsAdmissibleBridge S x ω
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdm⟩)
    · refine Finset.mem_union_right _ ?_
      by_cases hS : ∃ t : Fin (3 * τ + 1), (ω t).1.1 ∈ S
      · obtain ⟨t, htS⟩ := hS
        by_cases ht : t.1 ≤ 2 * τ
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl, ⟨t.1, by omega⟩, ?_⟩
          simpa [walkPrefix] using htS
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl, ⟨3 * τ - t.1, by omega⟩, ?_⟩
          have heq : walkPrefix (2 * τ) (by omega) (revWalk ω) ⟨3 * τ - t.1, by omega⟩ = ω t := by
            unfold walkPrefix revWalk; congr 1; ext; simp only [Fin.rev]; omega
          rw [heq]; exact htS
      · push Not at hS
        by_cases hm0 : countTrue (moveBits ω) = 0
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ ?_)))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl, hm0⟩
        · have hm1 : 1 ≤ countTrue (moveBits ω) := by omega
          have hninj : ¬ Function.Injective
              (fun i : Fin (countTrue (moveBits ω)) => compressWalk ω i.castSucc) := fun hinj =>
            hAdm ⟨h0, hl, hS, hm1, hinj⟩
          rcases not_injective_compressWalk_cases hninj with hC1 | hC2
          · obtain ⟨t₁, t₂, hlt, hgap, heq, s, hs1, hs2, hsne⟩ := hC1
            by_cases ht2 : t₂.1 ≤ 2 * τ
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl,
                ⟨t₁.1, by omega⟩, ⟨t₂.1, by omega⟩, hlt, ?_, ⟨s.1, by omega⟩, hs1, hs2, ?_⟩
              · simpa [walkPrefix] using heq
              · change ω s.castSucc ≠ ω s.succ; exact hsne
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              have ht1_gt : τ < t₁.1 := by omega
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl,
                ⟨3 * τ - t₂.1, by omega⟩, ⟨3 * τ - t₁.1, by omega⟩, by simp; omega, ?_,
                ⟨3 * τ - 1 - s.1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
              · have e1 : walkPrefix (2 * τ) (by omega) (revWalk ω) ⟨3 * τ - t₂.1, by omega⟩ = ω t₂ := by
                  unfold walkPrefix revWalk; congr 1; ext; simp only [Fin.rev]; omega
                have e2 : walkPrefix (2 * τ) (by omega) (revWalk ω) ⟨3 * τ - t₁.1, by omega⟩ = ω t₁ := by
                  unfold walkPrefix revWalk; congr 1; ext; simp only [Fin.rev]; omega
                rw [e1, e2]; exact heq.symm
              · have e1 : walkPrefix (2 * τ) (by omega) (revWalk ω)
                    (⟨3 * τ - 1 - s.1, by omega⟩ : Fin (2 * τ)).castSucc = ω s.succ := by
                  unfold walkPrefix revWalk; congr 1; ext
                  simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]; omega
                have e2 : walkPrefix (2 * τ) (by omega) (revWalk ω)
                    (⟨3 * τ - 1 - s.1, by omega⟩ : Fin (2 * τ)).succ = ω s.castSucc := by
                  unfold walkPrefix revWalk; congr 1; ext
                  simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]; omega
                rw [e1, e2]; exact hsne.symm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl, hC2⟩)
  have hB1 : ∑ ω ∈ BadS_pre, walkProb (pmLazy p φ) (3 * τ) ω ≤ (1 / 8 : ℝ) * M := by
    have h1 := bridge_prefix_comparison (pmLazy p φ) (pmStationary p φ) (n := 3 * τ) (k := 2 * τ)
      (by omega) x hL_nn (fun z => (hmix (3 * τ - 2 * τ) (by omega) z x).1.2) hM_lo
      (fun α => ∃ t : Fin (2 * τ + 1), (α t).1.1 ∈ S)
    have h2 := exposed_hit_unconditioned_le H U (pmChainQ p φ) hQ_nn hQ_row hQ_diag S x hxS
      hq_nn hq_le h100q hr1 h2ru hshortQ hballQ hS_ball htail_S
    calc
      ∑ ω ∈ BadS_pre, walkProb (pmLazy p φ) (3 * τ) ω
          ≤ 3 * M * _ := h1
      _ ≤ 3 * M * (1 / 24 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / 8 : ℝ) * M := by ring
  have hB2 : ∑ ω ∈ BadS_suf, walkProb (pmLazy p φ) (3 * τ) ω ≤ (1 / 8 : ℝ) * M := by
    have h1 := bridge_suffix_comparison (pmLazy p φ) (pmLazyRev p φ) (pmStationary p φ)
      (n := 3 * τ) (k := 2 * τ) (by omega) x hLR_nn (hpi_pos x) hbalL
      (fun z => (hmix (3 * τ - 2 * τ) (by omega) z x).2.2) hM_lo
      (fun β => ∃ t : Fin (2 * τ + 1), (β t).1.1 ∈ S)
    have h2 := exposed_hit_unconditioned_le H U (pmChainQRev p φ) hQR_nn hQR_row hQR_diag S x hxS
      hq_nn hq_le h100q hr1 h2ru hshortQR hballQR hS_ball htail_S
    calc
      ∑ ω ∈ BadS_suf, walkProb (pmLazy p φ) (3 * τ) ω
          ≤ 3 * M * _ := h1
      _ ≤ 3 * M * (1 / 24 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / 8 : ℝ) * M := by ring
  have hB3 : ∑ ω ∈ BadStay, walkProb (pmLazy p φ) (3 * τ) ω ≤ (1 / 12 : ℝ) * M := by
    have hsub_const : BadStay ⊆ ({fun _ : Fin (3 * τ + 1) => x} : Finset _) := by
      intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨h0, _, hm0⟩
      rw [Finset.mem_singleton]
      have hstep_eq : ∀ t : Fin (3 * τ), ω t.castSucc = ω t.succ := by
        intro t
        have hfalse : moveBits ω t = false := by
          by_contra hne
          have hbt : moveBits ω t = true := Bool.eq_true_of_not_eq_false hne
          have := prefixCount_lt_of_true (moveBits ω) hbt
          omega
        unfold moveBits at hfalse
        simpa [decide_eq_false_iff_not] using hfalse
      suffices h : ∀ (k : ℕ) (hk : k ≤ 3 * τ), ω ⟨k, Nat.lt_succ_of_le hk⟩ = x by
        funext i; exact h i.1 (Nat.le_of_lt_succ i.2)
      intro k; induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        have h1 : ω ⟨k + 1, Nat.lt_succ_of_le hk⟩ = ω (⟨k, by omega⟩ : Fin (3 * τ)).succ := rfl
        have h2 : ω (⟨k, by omega⟩ : Fin (3 * τ)).castSucc = ω ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ := rfl
        rw [h1, ← hstep_eq ⟨k, by omega⟩, h2]; exact ih (Nat.le_of_lt hk)
    calc
      ∑ ω ∈ BadStay, walkProb (pmLazy p φ) (3 * τ) ω
          ≤ ∑ ω ∈ ({fun _ : Fin (3 * τ + 1) => x} : Finset _), walkProb (pmLazy p φ) (3 * τ) ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_const fun _ _ _ => walkProb_nonneg hL_nn _ _
      _ = walkProb (pmLazy p φ) (3 * τ) (fun _ => x) := Finset.sum_singleton _ _
      _ = (1 / 2 : ℝ) ^ (3 * τ) := by
            unfold walkProb pmLazy lazyKernel
            simp [hQ_diag]
      _ ≤ (1 / 12 : ℝ) * M := htail_stay
  have hB4 : ∑ ω ∈ BadC1_pre, walkProb (pmLazy p φ) (3 * τ) ω ≤
      3 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r * M := by
    have h1 := bridge_prefix_comparison (pmLazy p φ) (pmStationary p φ) (n := 3 * τ) (k := 2 * τ)
      (by omega) x hL_nn (fun z => (hmix (3 * τ - 2 * τ) (by omega) z x).1.2) hM_lo
      (fun α => ∃ t₁ t₂ : Fin (2 * τ + 1), t₁ < t₂ ∧ α t₁ = α t₂ ∧
        ∃ s : Fin (2 * τ), t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧ α s.castSucc ≠ α s.succ)
    have h2 := short_revisit_unconditioned_le (n := 2 * τ) (pmChainQ p φ) hQ_nn hQ_row hQ_diag x hq_nn
      (by omega : r ≤ u) (hshortQ r (by omega)) hlong.1
    calc
      ∑ ω ∈ BadC1_pre, walkProb (pmLazy p φ) (3 * τ) ω
          ≤ 3 * M * _ := h1
      _ ≤ 3 * M * (((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r * M := by ring
  have hB5 : ∑ ω ∈ BadC1_suf, walkProb (pmLazy p φ) (3 * τ) ω ≤
      3 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r * M := by
    have h1 := bridge_suffix_comparison (pmLazy p φ) (pmLazyRev p φ) (pmStationary p φ)
      (n := 3 * τ) (k := 2 * τ) (by omega) x hLR_nn (hpi_pos x) hbalL
      (fun z => (hmix (3 * τ - 2 * τ) (by omega) z x).2.2) hM_lo
      (fun β => ∃ t₁ t₂ : Fin (2 * τ + 1), t₁ < t₂ ∧ β t₁ = β t₂ ∧
        ∃ s : Fin (2 * τ), t₁.1 ≤ s.1 ∧ s.1 < t₂.1 ∧ β s.castSucc ≠ β s.succ)
    have h2 := short_revisit_unconditioned_le (n := 2 * τ) (pmChainQRev p φ) hQR_nn hQR_row hQR_diag x hq_nn
      (by omega : r ≤ u) (hshortQR r (by omega)) hlong.2.1
    calc
      ∑ ω ∈ BadC1_suf, walkProb (pmLazy p φ) (3 * τ) ω
          ≤ 3 * M * _ := h1
      _ ≤ 3 * M * (((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r * M := by ring
  have hB6 : ∑ ω ∈ BadC2, walkProb (pmLazy p φ) (3 * τ) ω ≤ (1 / 24 : ℝ) * M := by
    have h1 := long_revisit_bridge_le (pmChainQ p φ) (pmChainQRev p φ) (pmStationary p φ)
      hQ_nn hQ_row hQ_diag hQR_nn hQR_row hQR_diag hbalL h2ru hu_lt x hq_nn
      (fun j hj a b => (hmix j hj a b).1.2) hM_lo
      (hshortQ r (by omega)) (hshortQR r (by omega)) (fun k₁ k₂ z => hlong.2.2 k₁ k₂ x z)
    exact le_trans h1 (mul_le_mul_of_nonneg_right htail_c2 hM_nn)
  have hB45 :
      (∑ ω ∈ BadC1_pre, walkProb (pmLazy p φ) (3 * τ) ω) +
      (∑ ω ∈ BadC1_suf, walkProb (pmLazy p φ) (3 * τ) ω) ≤ (1 / 24 : ℝ) * M := by
    have hsum :
        3 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r * M + 3 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r * M =
        (6 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r) * M := by ring
    linarith [mul_le_mul_of_nonneg_right htail_c1 hM_nn]
  have hunion :
      M ≤ (∑ ω ∈ Adm, walkProb (pmLazy p φ) (3 * τ) ω) +
        (∑ ω ∈ BadS_pre, walkProb (pmLazy p φ) (3 * τ) ω) +
        (∑ ω ∈ BadS_suf, walkProb (pmLazy p φ) (3 * τ) ω) +
        (∑ ω ∈ BadStay, walkProb (pmLazy p φ) (3 * τ) ω) +
        (∑ ω ∈ BadC1_pre, walkProb (pmLazy p φ) (3 * τ) ω) +
        (∑ ω ∈ BadC1_suf, walkProb (pmLazy p φ) (3 * τ) ω) +
        (∑ ω ∈ BadC2, walkProb (pmLazy p φ) (3 * τ) ω) := by
    have hnn : ∀ ω, 0 ≤ walkProb (pmLazy p φ) (3 * τ) ω := fun ω => walkProb_nonneg hL_nn _ ω
    have hM_eq : M = ∑ ω ∈ All, walkProb (pmLazy p φ) (3 * τ) ω :=
      (sum_walkProb_eq_markovPow (pmLazy p φ) (3 * τ) x x).symm
    rw [hM_eq]
    have hle0 := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun ω _ _ => hnn ω)
    have hle1 := lemma61_sum_union_le (f := walkProb (pmLazy p φ) (3 * τ)) hnn
      (s₁ := Adm) (s₂ := BadS_pre ∪ BadS_suf ∪ BadStay ∪ BadC1_pre ∪ BadC1_suf ∪ BadC2)
    have hle2 := lemma61_sum_union_le (f := walkProb (pmLazy p φ) (3 * τ)) hnn
      (s₁ := BadS_pre ∪ BadS_suf ∪ BadStay ∪ BadC1_pre ∪ BadC1_suf) (s₂ := BadC2)
    have hle3 := lemma61_sum_union_le (f := walkProb (pmLazy p φ) (3 * τ)) hnn
      (s₁ := BadS_pre ∪ BadS_suf ∪ BadStay ∪ BadC1_pre) (s₂ := BadC1_suf)
    have hle4 := lemma61_sum_union_le (f := walkProb (pmLazy p φ) (3 * τ)) hnn
      (s₁ := BadS_pre ∪ BadS_suf ∪ BadStay) (s₂ := BadC1_pre)
    have hle5 := lemma61_sum_union_le (f := walkProb (pmLazy p φ) (3 * τ)) hnn
      (s₁ := BadS_pre ∪ BadS_suf) (s₂ := BadStay)
    have hle6 := lemma61_sum_union_le (f := walkProb (pmLazy p φ) (3 * τ)) hnn
      (s₁ := BadS_pre) (s₂ := BadS_suf)
    linarith
  have hAdm_ge_half : (1 / 2 : ℝ) * M ≤ ∑ ω ∈ Adm, walkProb (pmLazy p φ) (3 * τ) ω := by
    linarith
  have hM_ge : 1 / (4 * (Fintype.card {u : U // u ∈ L} : ℝ)) ≤ M := by
    have h1 := (hpi_bnd x).1
    have hN_pos : (0 : ℝ) < (Fintype.card {u : U // u ∈ L} : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc
      1 / (4 * (Fintype.card {u : U // u ∈ L} : ℝ))
          = (1 / 2 : ℝ) * (1 / (2 * (Fintype.card {u : U // u ∈ L} : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * pmStationary p φ x := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ M := hM_lo
  calc
    1 / (8 * (Fintype.card {u : U // u ∈ L} : ℝ))
        = (1 / 2 : ℝ) * (1 / (4 * (Fintype.card {u : U // u ∈ L} : ℝ))) := by ring
    _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_left hM_ge (by norm_num)
    _ ≤ ∑ ω ∈ Adm, walkProb (pmLazy p φ) (3 * τ) ω := hAdm_ge_half

end AdmissibleBridge

end Conjectures.Erdos.P585
