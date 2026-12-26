import Mathlib
import Conjectures.Bsd.ClosureHwUltraSpacingCount

/- Pair structure with the Bool split of the ultra-small
sum.  The true slot of a legal pair is shifted by the
gap 2 k logp, keeps ell, b, C, flips sigma by zeta and
scales m by exp (-gap / 2) = 1 / p ^ k, at most 1 / 2.
Hence every ultra-small sum over both Bool values is
1 + exp (-gap / 2) times its false-slot part, the
ultra-small count and the ell sums are twice the
false-slot quantities, and the ultra-small b m sum is
between the false part and 3 / 2 times it.  The false
part itself is not absorbed and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPairBoolBtSplitAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwPairBoolBtSplitAux

open ClosureHwPairBoolBtSplitAux in
theorem Conjectures.Bsd.ClosureHwPairBoolBtSplit :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t : ℝ, 0 < t → (∀ i : I, (L.slot (i, true)).x = (L.slot (i, false)).x - L.ret.gap ∧ (L.slot (i, true)).ℓ = (L.slot (i, false)).ℓ ∧ (L.slot (i, true)).m = (L.slot (i, false)).m * Real.exp (-L.ret.gap / 2) ∧ (L.slot (i, true)).b = (L.slot (i, false)).b ∧ (L.slot (i, true)).C = (L.slot (i, false)).C ∧ (L.slot (i, true)).σ = L.ret.ζ * (L.slot (i, false)).σ) ∧ L.ret.gap = 2 * (L.ret.k : ℝ) * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ≤ L.ret.gap ∧ Real.exp (-L.ret.gap / 2) = 1 / (L.ret.p.val : ℝ) ^ L.ret.k ∧ Real.exp (-L.ret.gap / 2) ≤ 1 / 2 ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) = (1 + Real.exp (-L.ret.gap / 2)) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) = (1 + Real.exp (-L.ret.gap / 2)) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) = (1 + Real.exp (-L.ret.gap / 2)) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m / (L.slot (i, false)).ℓ) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (3 / 2) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ ((Finset.univ.filter (fun j => (L.slot j).ℓ < t)).card : ℝ) = 2 * ((Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)).card : ℝ) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), 1 / (L.slot j).ℓ) = 2 * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), 1 / (L.slot (i, false)).ℓ) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ) = 2 * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (1 + Real.exp (-L.ret.gap / 2)) ^ 2 * ((∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m / (L.slot (i, false)).ℓ))) := by
  intro I E _ _ S L hL t ht
  set e : ℝ := Real.exp (-L.ret.gap / 2) with hedef
  have hpair := hL.pairs
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  have hgap_eq : L.ret.gap = 2 * (L.ret.k : ℝ) * logp L.ret.p := rfl
  have hk1 : (1 : ℝ) ≤ (L.ret.k : ℝ) := by
    exact_mod_cast L.ret.hk
  have hgap_ge : 2 * logp L.ret.p ≤ L.ret.gap := by
    rw [hgap_eq]
    nlinarith only [hlogp, hk1]
  have hp2 : (2 : ℝ) ≤ (L.ret.p.val : ℝ) := by
    have h := L.ret.p.2.two_le
    exact_mod_cast h
  have hp_pos : (0 : ℝ) < (L.ret.p.val : ℝ) := by
    linarith only [hp2]
  have he_eq : e = 1 / (L.ret.p.val : ℝ) ^ L.ret.k := by
    have h1 : -L.ret.gap / 2 = -((L.ret.k : ℝ) * logp L.ret.p) := by
      rw [hgap_eq]
      ring
    have h2 : Real.exp ((L.ret.k : ℝ) * logp L.ret.p) =
        (L.ret.p.val : ℝ) ^ L.ret.k := by
      rw [show (L.ret.k : ℝ) * logp L.ret.p =
          (L.ret.k : ℕ) * logp L.ret.p by simp,
        Real.exp_nat_mul]
      have h3 : Real.exp (logp L.ret.p) = (L.ret.p.val : ℝ) := by
        unfold logp
        rw [Real.exp_log hp_pos]
      rw [h3]
    rw [hedef, h1, Real.exp_neg, h2, inv_eq_one_div]
  have he_pos : (0 : ℝ) < e := by
    rw [hedef]
    exact Real.exp_pos _
  have he_le_half : e ≤ 1 / 2 := by
    rw [he_eq]
    have hpk : (2 : ℝ) ≤ (L.ret.p.val : ℝ) ^ L.ret.k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ L.ret.k :=
          pow_le_pow_right₀ (by norm_num) L.ret.hk
        _ ≤ (L.ret.p.val : ℝ) ^ L.ret.k :=
          pow_le_pow_left₀ (by norm_num) hp2 L.ret.k
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hpk]
  have hℓ : ∀ i : I, (L.slot (i, true)).ℓ =
      (L.slot (i, false)).ℓ := fun i => (hpair i).ℓ
  have hbm : ∀ i : I, (L.slot (i, true)).b * (L.slot (i, true)).m =
      e * ((L.slot (i, false)).b * (L.slot (i, false)).m) := by
    intro i
    rw [(hpair i).b, (hpair i).m, ← hedef]
    ring
  set ULTRA : Finset (I × Bool) := Finset.univ.filter
    (fun j => (L.slot j).ℓ < t) with hULTRA
  set ULTRAF : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t) with hULTRAF
  have hprod : ULTRA = ULTRAF ×ˢ Finset.univ := by
    ext ⟨i, b⟩
    simp only [hULTRA, hULTRAF, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_product, true_and, and_true]
    cases b with
    | false => simp
    | true => rw [hℓ i]
  have hsplit : ∀ f : I × Bool → ℝ,
      (∑ j ∈ ULTRA, f j) =
        ∑ i ∈ ULTRAF, (f (i, false) + f (i, true)) := by
    intro f
    rw [hprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, add_comm]
  have hfactor : ∀ g : I → ℝ,
      (∑ i ∈ ULTRAF, (g i + e * g i)) =
        (1 + e) * ∑ i ∈ ULTRAF, g i := by
    intro g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hBt : (∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m) =
      (1 + e) * ∑ i ∈ ULTRAF,
        (L.slot (i, false)).b * (L.slot (i, false)).m := by
    rw [hsplit]
    have h := hfactor (fun i =>
      (L.slot (i, false)).b * (L.slot (i, false)).m)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbm i]
  have hEllBm : (∑ j ∈ ULTRA,
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) =
      (1 + e) * ∑ i ∈ ULTRAF, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).b * (L.slot (i, false)).m := by
    rw [hsplit]
    have h := hfactor (fun i => (L.slot (i, false)).ℓ *
      (L.slot (i, false)).b * (L.slot (i, false)).m)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : (L.slot (i, true)).ℓ * (L.slot (i, true)).b *
          (L.slot (i, true)).m =
        e * ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m) := by
      rw [hℓ i, (hpair i).b, (hpair i).m, ← hedef]
      ring
    rw [hterm]
  have hBmEll : (∑ j ∈ ULTRA,
        (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) =
      (1 + e) * ∑ i ∈ ULTRAF, (L.slot (i, false)).b *
        (L.slot (i, false)).m / (L.slot (i, false)).ℓ := by
    rw [hsplit]
    have h := hfactor (fun i => (L.slot (i, false)).b *
      (L.slot (i, false)).m / (L.slot (i, false)).ℓ)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : (L.slot (i, true)).b * (L.slot (i, true)).m /
          (L.slot (i, true)).ℓ =
        e * ((L.slot (i, false)).b * (L.slot (i, false)).m /
          (L.slot (i, false)).ℓ) := by
      rw [hℓ i, hbm i]
      ring
    rw [hterm]
  have hBf_nonneg : (0 : ℝ) ≤ ∑ i ∈ ULTRAF,
      (L.slot (i, false)).b * (L.slot (i, false)).m :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (strip_b_pos _).le (L.slot (i, false)).weight.le
  have hBf_le : (∑ i ∈ ULTRAF,
        (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
      ∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m := by
    rw [hBt]
    nlinarith only [hBf_nonneg, he_pos]
  have hBt_le : (∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m) ≤
      (3 / 2) * ∑ i ∈ ULTRAF,
        (L.slot (i, false)).b * (L.slot (i, false)).m := by
    rw [hBt]
    nlinarith only [hBf_nonneg, he_le_half]
  have hcard : (ULTRA.card : ℝ) = 2 * (ULTRAF.card : ℝ) := by
    rw [hprod, Finset.card_product]
    simp
    ring
  have hdouble : ∀ g : I → ℝ,
      (∑ i ∈ ULTRAF, (g i + g i)) = 2 * ∑ i ∈ ULTRAF, g i := by
    intro g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hinv : (∑ j ∈ ULTRA, 1 / (L.slot j).ℓ) =
      2 * ∑ i ∈ ULTRAF, 1 / (L.slot (i, false)).ℓ := by
    rw [hsplit]
    have h := hdouble (fun i => 1 / (L.slot (i, false)).ℓ)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hℓ i]
  have hell : (∑ j ∈ ULTRA, (L.slot j).ℓ) =
      2 * ∑ i ∈ ULTRAF, (L.slot (i, false)).ℓ := by
    rw [hsplit]
    have h := hdouble (fun i => (L.slot (i, false)).ℓ)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hℓ i]
  have hbt2 : (∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      (1 + e) ^ 2 *
        ((∑ i ∈ ULTRAF, (L.slot (i, false)).ℓ *
            (L.slot (i, false)).b * (L.slot (i, false)).m) *
          ∑ i ∈ ULTRAF, (L.slot (i, false)).b *
            (L.slot (i, false)).m / (L.slot (i, false)).ℓ) := by
    have h := (Conjectures.Bsd.ClosureHwUltraSpacingCount
      L hL t ht).2.2.2.2.2.2.2.2
    rw [← hULTRA] at h
    rw [hEllBm, hBmEll] at h
    have heq : (1 + e) * (∑ i ∈ ULTRAF, (L.slot (i, false)).ℓ *
            (L.slot (i, false)).b * (L.slot (i, false)).m) *
          ((1 + e) * ∑ i ∈ ULTRAF, (L.slot (i, false)).b *
            (L.slot (i, false)).m / (L.slot (i, false)).ℓ) =
        (1 + e) ^ 2 *
          ((∑ i ∈ ULTRAF, (L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m) *
            ∑ i ∈ ULTRAF, (L.slot (i, false)).b *
              (L.slot (i, false)).m / (L.slot (i, false)).ℓ) := by
      ring
    linarith only [h, heq]
  refine ⟨fun i => ⟨(hpair i).x, (hpair i).ℓ, (hpair i).m,
    (hpair i).b, (hpair i).C, (hpair i).σ⟩, hgap_eq, hgap_ge,
    ?_, ?_, ?_, ?_, ?_, hBf_le, hBt_le, hcard, hinv, hell, ?_⟩
  · exact he_eq
  · exact he_le_half
  · exact hBt
  · exact hEllBm
  · exact hBmEll
  · exact hbt2
