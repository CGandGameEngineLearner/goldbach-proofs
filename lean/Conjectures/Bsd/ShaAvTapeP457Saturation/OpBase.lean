import Conjectures.Bsd.ClosureShaAvTapeV1

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Saturation

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1 (Arch)

section NSAHelpers

private theorem germEquiv_germ (j : ShelfModel.Stage) {α : Type} (x : Sample → α) :
    germEquiv α (germ j x) = g j x :=
  (germEquiv α).apply_symm_apply _

private theorem hy_single {α : Type} (a : Hy α) :
    ∃ (j : ShelfModel.Stage) (x : Sample → α), a = germ j x := by
  obtain ⟨j, x, hx⟩ := g_surj α (germEquiv α a)
  exact ⟨j, x, (germEquiv α).injective (by rw [germEquiv_germ, hx])⟩

private theorem hy_pair {α β : Type} (a : Hy α) (b : Hy β) :
    ∃ (j : ShelfModel.Stage) (x : Sample → α) (y : Sample → β),
      a = germ j x ∧ b = germ j y := by
  obtain ⟨j, x, y, hx, hy⟩ := pair_surj (germEquiv α a) (germEquiv β b)
  exact ⟨j, x, y,
    (germEquiv α).injective (by rw [germEquiv_germ, hx]),
    (germEquiv β).injective (by rw [germEquiv_germ, hy])⟩

private theorem std_zero' : std (0 : ℝ) = (0 : Hy ℝ) := rfl
private theorem std_one' : std (1 : ℝ) = (1 : Hy ℝ) := rfl

private theorem std_pow (c : ℝ) (m : ℕ) : std (c ^ m) = (std c) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih => rw [pow_succ, pow_succ, std_mul, ih]

private theorem std_two_pow (m : ℕ) : std ((2 : ℝ) ^ m) = (2 : Hy ℝ) ^ m := std_pow 2 m

private theorem std_sub (a b : ℝ) : std (a - b) = std a - std b := by
  have := std_add (a - b) b; simp only [sub_add_cancel] at this; linarith

private theorem max_two_abs_two : max (2 : Hy ℝ) |(2 : Hy ℝ)| = 2 := by
  rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2), max_self]

private theorem hnatToReal_germ (j : ShelfModel.Stage) (nv : Sample → ℕ) :
    hnatToReal (germ j nv) = germ j (fun k => (nv k : ℝ)) :=
  hyMap_germ _ j nv

private theorem hy_abs_germ (j : ShelfModel.Stage) (x : Sample → ℝ) :
    |germ j x| = germ j (fun k => |x k|) := by
  change max (germ j x) (-germ j x) = germ j (fun k => |x k|)
  change hyMap₂ max (germ j x) (hyMap Neg.neg (germ j x)) = germ j (fun k => |x k|)
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => abs_eq_max_neg.symm)

private theorem ev_or_compl {j : ShelfModel.Stage} {P : Sample → Prop}
    (h : ¬ ∀ᶠ k in base j, P k) : ∀ᶠ k in base j, ¬ P k := by
  have hmem := (uf.map (trim j)).mem_or_compl_mem {k | P k}
  rcases hmem with h1 | h2
  · exact (h h1).elim
  · exact h2

private theorem much_one_to_tendsto {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    {j : ShelfModel.Stage} {nv : Sample → ℕ} (he : n = germ j nv) :
    ∀ M : ℕ, ∀ᶠ k in base j, M ≤ nv k := by
  intro M
  by_contra hnot
  have hlt : ∀ᶠ k in base j, nv k < M := (ev_or_compl hnot).mono fun _ hk => Nat.lt_of_not_ge hk
  apply hn
  refine ⟨M, ?_⟩
  have h1 : |hnatToReal n| ≤ std (M : ℝ) := by
    rw [he, hnatToReal_germ, hy_abs_germ, ← germ_const j (M : ℝ)]
    exact (hyPred₂_iff (· ≤ ·)).mpr (hlt.mono fun k hk => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hk.le)
  calc |hnatToReal n| ≤ std (M : ℝ) := h1
    _ ≤ std ((2 : ℝ) ^ M) := std_strictMono.monotone (by
          exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := M)))
    _ = max 2 |(2 : Hy ℝ)| ^ M * |1| := by
          rw [max_two_abs_two, abs_one, mul_one, std_two_pow]

theorem cast_pos_of_fits {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) :
    (0 : Hy ℝ) < hnatToReal n := by
  obtain ⟨j, nv, he⟩ := hy_single n
  have hge := much_one_to_tendsto hn he 1
  rw [he, hnatToReal_germ, ← std_zero', ← germ_const j (0 : ℝ)]
  exact (hyPred₂_iff (· < ·)).mpr (hge.mono fun k hk => by exact_mod_cast hk)

theorem hasSt_iff {x : Hy ℝ} {a : ℝ} :
    HasSt x a ↔ ∀ ε : ℝ, 0 < ε → |x - std a| < std ε := by
  change Much 2 (x - std a) 1 ↔ _
  constructor
  · intro h ε hε
    by_contra hge; push Not at hge
    apply h
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    refine ⟨m, ?_⟩
    simp only [max_two_abs_two, abs_one]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m * ε := by
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
      have := (div_lt_iff₀ hε).mp hm
      nlinarith
    have hs : (1 : Hy ℝ) ≤ (2 : Hy ℝ) ^ m * std ε := by
      have := std_strictMono.monotone h1
      rwa [std_one', std_mul, std_two_pow] at this
    exact hs.trans (mul_le_mul_of_nonneg_left hge (by positivity))
  · intro h ⟨m, hm⟩
    have hpos : (0 : ℝ) < (1 : ℝ) / ((2 : ℝ) ^ m) := by positivity
    have hlt := h _ hpos
    simp only [max_two_abs_two, abs_one] at hm
    have hmul : (2 : Hy ℝ) ^ m * |x - std a| < (2 : Hy ℝ) ^ m * std (1 / (2 : ℝ) ^ m) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have hsimp : (2 : Hy ℝ) ^ m * std (1 / (2 : ℝ) ^ m) = 1 := by
      rw [← std_two_pow, ← std_mul, mul_one_div_cancel (by positivity), std_one']
    rw [hsimp] at hmul
    exact (hm.trans_lt hmul).false

private theorem hasSt_zero : HasSt (0 : Hy ℝ) 0 :=
  hasSt_iff.mpr fun ε hε => by simpa [std_zero'] using std_strictMono hε

private theorem hasSt_add {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x + y) (a + b) := by
  refine hasSt_iff.mpr fun ε hε => ?_
  have h1 := hasSt_iff.mp hx (ε / 2) (by linarith)
  have h2 := hasSt_iff.mp hy (ε / 2) (by linarith)
  rw [std_add, show x + y - (std a + std b) = (x - std a) + (y - std b) by ring]
  calc |(x - std a) + (y - std b)| ≤ |x - std a| + |y - std b| := abs_add_le _ _
    _ < std (ε / 2) + std (ε / 2) := add_lt_add h1 h2
    _ = std ε := by rw [← std_add]; congr 1; ring

private theorem abs_std_eq (c : ℝ) : |std c| = std |c| := by
  by_cases hcp : 0 ≤ c
  · rw [abs_of_nonneg (std_zero'.symm.le.trans (std_strictMono.monotone hcp)), abs_of_nonneg hcp]
  · push Not at hcp
    rw [abs_of_neg ((std_strictMono hcp).trans_eq std_zero'), abs_of_neg hcp]
    exact hyMap_std _ _

private theorem hasSt_mul_std_left {x : Hy ℝ} {a c : ℝ} (hx : HasSt x a) :
    HasSt (std c * x) (c * a) := by
  by_cases hc : c = 0
  · subst hc; simpa [std_zero'] using hasSt_zero
  refine hasSt_iff.mpr fun ε hε => ?_
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have h1 := hasSt_iff.mp hx (ε / |c|) (div_pos hε hcpos)
  rw [std_mul, ← mul_sub, abs_mul, abs_std_eq]
  calc std |c| * |x - std a| < std |c| * std (ε / |c|) :=
        mul_lt_mul_of_pos_left h1 (std_strictMono hcpos)
    _ = std ε := by rw [← std_mul, mul_div_cancel₀ _ hcpos.ne']

private theorem hasSt_div_of_much {x : Hy ℝ} {n : Hy ℕ}
    (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (hx : Much 2 x (hnatToReal n)) :
    HasSt (x / hnatToReal n) 0 := by
  have hpos := cast_pos_of_fits hn
  refine hasSt_iff.mpr fun ε hε => ?_
  rw [std_zero', sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  by_contra hge; push Not at hge
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  apply hx
  refine ⟨m, ?_⟩
  have hpow : std (1 / ε) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
    rw [max_two_abs_two, ← std_two_pow]
    exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
  have h1 : hnatToReal n ≤ std (1 / ε) * |x| := by
    have hge' := mul_le_mul_of_nonneg_left hge (std_zero'.symm.le.trans (std_strictMono.monotone (by positivity : (0 : ℝ) ≤ 1 / ε)))
    have hs : std (1 / ε) * std ε = 1 := by rw [← std_mul, one_div_mul_cancel hε.ne', std_one']
    calc hnatToReal n = (std (1 / ε) * std ε) * hnatToReal n := by rw [hs, one_mul]
      _ = std (1 / ε) * (std ε * hnatToReal n) := mul_assoc ..
      _ ≤ std (1 / ε) * |x| := hge'
  rw [abs_of_pos hpos]
  exact h1.trans (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))

private theorem hasSt_std_div {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (c : ℝ) :
    HasSt (std c / hnatToReal n) 0 := by
  apply hasSt_div_of_much hn
  intro ⟨m, hm⟩
  apply hn
  refine ⟨m + ⌈|c|⌉₊, ?_⟩
  simp only [max_two_abs_two, abs_one, mul_one]
  rw [max_two_abs_two, abs_std_eq] at hm
  have hc : std |c| ≤ std ((2 : ℝ) ^ ⌈|c|⌉₊) := std_strictMono.monotone
    ((Nat.le_ceil |c|).trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := ⌈|c|⌉₊))))
  calc |hnatToReal n| ≤ (2 : Hy ℝ) ^ m * std |c| := hm
    _ ≤ (2 : Hy ℝ) ^ m * std ((2 : ℝ) ^ ⌈|c|⌉₊) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (2 : Hy ℝ) ^ (m + ⌈|c|⌉₊) := by rw [std_two_pow, ← pow_add]

private theorem hasSt_max {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (max x y) (max a b) := by
  refine hasSt_iff.mpr fun ε hε => ?_
  have h1 := abs_lt.mp (hasSt_iff.mp hx ε hε)
  have h2 := abs_lt.mp (hasSt_iff.mp hy ε hε)
  have hlow : std (max a b) - std ε < max x y := by
    rcases max_choice a b with h | h <;> rw [h]
    · exact (show std a - std ε < x by linarith [h1.1]).trans_le (le_max_left _ _)
    · exact (show std b - std ε < y by linarith [h2.1]).trans_le (le_max_right _ _)
  have hhi : max x y < std (max a b) + std ε := max_lt
    (by linarith [h1.2, std_strictMono.monotone (le_max_left a b)])
    (by linarith [h2.2, std_strictMono.monotone (le_max_right a b)])
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem bddAbove_of_grow {z : Hy ℝ} {n : Hy ℕ}
    (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (hz : Grow 2 z (hnatToReal n)) :
    BddAbove {a : ℝ | std a ≤ z / hnatToReal n} := by
  have hpos := cast_pos_of_fits hn
  obtain ⟨m, hm⟩ := hz
  refine ⟨(2 : ℝ) ^ m, fun a ha => ?_⟩
  have h1 : z / hnatToReal n ≤ max 2 |(2 : Hy ℝ)| ^ m := by
    rw [div_le_iff₀ hpos]
    exact (le_abs_self z).trans (by simpa [abs_of_pos hpos] using hm)
  have h2 : max 2 |(2 : Hy ℝ)| ^ m = std ((2 : ℝ) ^ m) := by
    rw [max_two_abs_two, std_two_pow]
  exact std_strictMono.le_iff_le.mp (ha.trans (h1.trans_eq h2))

private theorem grow_of_hasSt_div {x : Hy ℝ} {a : ℝ} {n : Hy ℕ}
    (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (h : HasSt (x / hnatToReal n) a) :
    Grow 2 x (hnatToReal n) := by
  have hpos := cast_pos_of_fits hn
  obtain ⟨m, hm⟩ := exists_nat_gt (|a| + 1)
  refine ⟨m, ?_⟩
  have h1 := hasSt_iff.mp h 1 one_pos
  have h2 : |x / hnatToReal n| < std (|a| + 1) := by
    have ht := abs_sub_abs_le_abs_sub (x / hnatToReal n) (std a)
    rw [abs_std_eq] at ht
    have hsum : std 1 + std |a| = std (|a| + 1) := by rw [← std_add, add_comm]
    linarith
  have h3 : std (|a| + 1) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
    rw [max_two_abs_two, ← std_two_pow]
    exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
  have h4 := h2.le.trans h3
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h4
  rwa [abs_of_pos hpos]

private theorem hasSt_of_grow {x : Hy ℝ} {n : Hy ℕ}
    (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (hx : 0 ≤ x) (hg : Grow 2 x (hnatToReal n)) :
    HasSt (x / hnatToReal n) (sts (x / hnatToReal n)) := by
  have hpos := cast_pos_of_fits hn
  have hbd : BddAbove {a : ℝ | EmbedStd.up a ≤ x / hnatToReal n} := bddAbove_of_grow hn hg
  have hne : {a : ℝ | EmbedStd.up a ≤ x / hnatToReal n}.Nonempty :=
    ⟨0, div_nonneg hx hpos.le⟩
  refine hasSt_iff.mpr fun ε hε => ?_
  have h1 : x / hnatToReal n < std (sts (x / hnatToReal n) + ε) := by
    by_contra hge; push Not at hge
    have hmem : sts (x / hnatToReal n) + ε ∈ {a : ℝ | EmbedStd.up a ≤ x / hnatToReal n} := hge
    have hle : sts (x / hnatToReal n) + ε ≤ sts (x / hnatToReal n) := le_csSup hbd hmem
    linarith
  have h2 : std (sts (x / hnatToReal n) - ε / 2) ≤ x / hnatToReal n := by
    obtain ⟨b, hb, hlt⟩ := exists_lt_of_lt_csSup hne
      (show sts (x / hnatToReal n) - ε / 2 < sts (x / hnatToReal n) by linarith)
    exact (std_strictMono.monotone hlt.le).trans hb
  have hadd : std (sts (x / hnatToReal n) + ε) = std (sts (x / hnatToReal n)) + std ε :=
    std_add _ _
  have hsub : std (sts (x / hnatToReal n) - ε / 2) = std (sts (x / hnatToReal n)) - std (ε / 2) :=
    std_sub _ _
  have hhalf : std (ε / 2) < std ε := std_strictMono (by linarith)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem grow_of_le_nonneg {x y z : Hy ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : Grow 2 y z) : Grow 2 x z := by
  obtain ⟨m, hm⟩ := hy
  exact ⟨m, by rw [abs_of_nonneg hx]; exact hxy.trans ((le_abs_self y).trans hm)⟩

private theorem sts_le_of_hasSt {x y : Hy ℝ} {a b : ℝ}
    (hx : HasSt x a) (hy : HasSt y b) (hxy : x ≤ y) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have h1 := (abs_lt.mp (hasSt_iff.mp hx ((a - b) / 2) (by linarith))).1
  have h2 := (abs_lt.mp (hasSt_iff.mp hy ((a - b) / 2) (by linarith))).2
  have h3 : std (a - b) = std a - std b := std_sub a b
  have h4 : std ((a - b) / 2) + std ((a - b) / 2) = std (a - b) := by
    rw [← std_add]; congr 1; ring
  linarith

private theorem hasSt_zero_div (n : Hy ℕ) : HasSt ((0 : Hy ℝ) / hnatToReal n) 0 := by
  rw [zero_div]; exact hasSt_zero

end NSAHelpers

section QExponent

private theorem factorial_small {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) :
    ∃ k : Hy ℕ, Much 2 (hyMap (fun m : ℕ => (m.factorial : ℝ)) k) (hnatToReal n) ∧
      ∀ m : ℕ, std m ≤ k := by
  obtain ⟨j, nv, he⟩ := hy_single n
  have hge := much_one_to_tendsto hn he
  let kv : Sample → ℕ := fun i =>
    sSup {m : ℕ | ((m.factorial : ℝ) ^ 2) ≤ (max 1 (nv i) : ℝ)}
  have hbdd (i : Sample) : BddAbove {m : ℕ | ((m.factorial : ℝ) ^ 2) ≤ (max 1 (nv i) : ℝ)} := by
    refine ⟨max 1 (nv i) + 1, fun m hm => ?_⟩
    by_contra hlt; push Not at hlt
    have hf : (m : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial m
    have h1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h2 : (m : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by nlinarith
    have h3 : ((max 1 (nv i) : ℕ) : ℝ) + 1 < (m : ℝ) := by exact_mod_cast hlt
    have h4 : ((m.factorial : ℝ) ^ 2) ≤ (max 1 (nv i) : ℝ) := hm
    push_cast at h3
    linarith
  have h0mem (i : Sample) : (0 : ℕ) ∈ {m : ℕ | ((m.factorial : ℝ) ^ 2) ≤ (max 1 (nv i) : ℝ)} := by
    change ((0 : ℕ).factorial : ℝ) ^ 2 ≤ (max 1 (nv i) : ℝ)
    norm_num
  refine ⟨germ j kv, ?_, ?_⟩
  · intro ⟨r, hr⟩
    have hsq : (hyMap (fun m : ℕ => (m.factorial : ℝ)) (germ j kv)) ^ 2 ≤ hnatToReal n := by
      rw [he, hnatToReal_germ]
      change hyMap (fun x => x ^ 2) (hyMap (fun m : ℕ => (m.factorial : ℝ)) (germ j kv)) ≤ _
      rw [hyMap_germ, hyMap_germ]
      refine (hyPred₂_iff (· ≤ ·)).mpr ((hge 1).mono fun i hi => ?_)
      have hm := Nat.sSup_mem ⟨0, h0mem i⟩ (hbdd i)
      change ((kv i).factorial : ℝ) ^ 2 ≤ (max 1 (nv i) : ℝ) at hm
      rwa [max_eq_right (by exact_mod_cast hi)] at hm
    have hgt : std ((2 : ℝ) ^ r) < hyMap (fun m : ℕ => (m.factorial : ℝ)) (germ j kv) := by
      obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ r)
      have hMle : ∀ᶠ i in base j, M ≤ kv i :=
        (hge (M.factorial ^ 2)).mono fun i hi =>
          le_csSup (hbdd i) (by
            change ((M.factorial : ℝ) ^ 2) ≤ (max 1 (nv i) : ℝ)
            exact (show ((M.factorial : ℝ) ^ 2) ≤ (nv i : ℝ) by exact_mod_cast hi).trans
              (le_max_right _ _))
      rw [← germ_const j ((2 : ℝ) ^ r), hyMap_germ]
      exact (hyPred₂_iff (· < ·)).mpr (hMle.mono fun i hi => by
        have h1 : (M : ℝ) ≤ (kv i : ℝ) := by exact_mod_cast hi
        have h2 : (kv i : ℝ) ≤ ((kv i).factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial _
        linarith)
    have hpos : (0 : Hy ℝ) < hyMap (fun m : ℕ => (m.factorial : ℝ)) (germ j kv) :=
      (std_zero'.symm.le.trans_lt (std_strictMono (by positivity : (0 : ℝ) < (2 : ℝ) ^ r))).trans hgt
    have htwo : max (2 : Hy ℝ) |2| ^ r = std ((2 : ℝ) ^ r) := by
      rw [max_two_abs_two, std_two_pow]
    rw [htwo, abs_of_pos (cast_pos_of_fits hn), abs_of_pos hpos] at hr
    have hmul := mul_lt_mul_of_pos_right hgt hpos
    rw [← sq] at hmul
    exact (hmul.trans_le hsq).not_ge hr
  · intro m
    have hMle : ∀ᶠ i in base j, m ≤ kv i :=
      (hge (m.factorial ^ 2)).mono fun i hi =>
        le_csSup (hbdd i) (by
          change ((m.factorial : ℝ) ^ 2) ≤ (max 1 (nv i) : ℝ)
          exact (show ((m.factorial : ℝ) ^ 2) ≤ (nv i : ℝ) by exact_mod_cast hi).trans
            (le_max_right _ _))
    rw [← germ_const j m]
    exact (hyPred₂_iff (· ≤ ·)).mpr hMle

private theorem approx_exp {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (a : ℝ) :
    ∃ y : Hy ℝ, HasSt (y / hnatToReal n) a ∧
      ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = std (q : ℝ) * y := by
  obtain ⟨k, hk, hkm⟩ := factorial_small hn
  obtain ⟨j, nv, kv, hne, hke⟩ := hy_pair n k
  let fval : Sample → ℝ := fun i => ((kv i).factorial : ℝ)
  let zv : Sample → ℤ := fun i => ⌊a * (nv i : ℝ) / fval i⌋
  let y : Hy ℝ := germ j (fun i => (zv i : ℝ) * fval i)
  refine ⟨y, ?_, ?_⟩
  · apply hasSt_iff.mpr; intro ε hε
    have hfpos (i : Sample) : 0 < fval i := by
      dsimp [fval]; exact_mod_cast Nat.factorial_pos (kv i)
    have hsmall : ∀ᶠ i in base j, fval i < ε * (nv i : ℝ) := by
      by_contra hnot
      have hge' : ∀ᶠ i in base j, ε * (nv i : ℝ) ≤ fval i :=
        (ev_or_compl hnot).mono fun _ hi => le_of_not_gt hi
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      apply hk
      refine ⟨m, ?_⟩
      have hpow : std (1 / ε) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
        rw [max_two_abs_two, ← std_two_pow]
        exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
      have hle : hnatToReal n ≤ std (1 / ε) * hyMap (fun m : ℕ => (m.factorial : ℝ)) k := by
        rw [hne, hke, hnatToReal_germ, ← germ_const j (1 / ε), hyMap_germ]
        change germ j (fun i => (nv i : ℝ)) ≤
          hyMap₂ (· * ·) (germ j (fun _ => 1 / ε)) (germ j fval)
        rw [hyMap₂_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (hge'.mono fun i hi => by
          calc (nv i : ℝ) = (1 / ε) * (ε * (nv i : ℝ)) := by field_simp
            _ ≤ (1 / ε) * fval i := mul_le_mul_of_nonneg_left hi (by positivity))
      have hnp : 0 ≤ hnatToReal n := (cast_pos_of_fits hn).le
      have hfp : 0 ≤ hyMap (fun m : ℕ => (m.factorial : ℝ)) k := by
        rw [hke, ← std_zero', ← germ_const j (0 : ℝ), hyMap_germ]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => (hfpos i).le)
      rw [abs_of_nonneg hnp, abs_of_nonneg hfp]
      exact hle.trans (mul_le_mul_of_nonneg_right hpow hfp)
    have hbd : ∀ᶠ i in base j, |((zv i : ℝ) * fval i) / (nv i : ℝ) - a| < ε := by
      refine (hsmall.and (much_one_to_tendsto hn hne 1)).mono fun i ⟨hs, hnp⟩ => ?_
      have hnr : (0 : ℝ) < (nv i : ℝ) := by exact_mod_cast hnp
      have hfl : (zv i : ℝ) * fval i ≤ a * (nv i : ℝ) :=
        (le_div_iff₀ (hfpos i)).mp (Int.floor_le _)
      have hfu : a * (nv i : ℝ) < ((zv i : ℝ) + 1) * fval i :=
        (div_lt_iff₀ (hfpos i)).mp (Int.lt_floor_add_one _)
      have hd1 : ((zv i : ℝ) * fval i) / (nv i : ℝ) ≤ a := (div_le_iff₀ hnr).mpr hfl
      have hd2 : a - fval i / (nv i : ℝ) < ((zv i : ℝ) * fval i) / (nv i : ℝ) := by
        rw [lt_div_iff₀ hnr, sub_mul, div_mul_cancel₀ _ hnr.ne']; linarith
      have hfdiv : fval i / (nv i : ℝ) < ε := (div_lt_iff₀ hnr).mpr hs
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsub_germ : y / hnatToReal n - std a =
        germ j (fun i => ((zv i : ℝ) * fval i) / (nv i : ℝ) - a) := by
      rw [hne, hnatToReal_germ, ← germ_const j a]
      change hyMap₂ (· - ·) (hyMap₂ (· / ·) (germ j _) (germ j _)) (germ j _) = _
      simp only [hyMap₂_germ]
    rw [hsub_germ, hy_abs_germ, ← germ_const j ε]
    exact (hyPred₂_iff (· < ·)).mpr hbd
  · intro q
    have hq : ∀ᶠ i in base j, q.den ≤ kv i := by
      have := hkm q.den
      rw [hke, ← germ_const j q.den] at this
      exact (hyPred₂_iff (· ≤ ·)).mp this
    let wv : Sample → ℤ := fun i =>
      zv i * ((kv i).factorial / q.den : ℕ) * q.num
    refine ⟨germ j wv, ?_⟩
    rw [show hintToReal (germ j wv) = hyMap (fun z : ℤ => (z : ℝ)) (germ j wv) from rfl,
      show std (q : ℝ) = germ j (fun _ => (q : ℝ)) from (germ_const j _).symm]
    change _ = hyMap₂ (· * ·) (germ j (fun _ => (q : ℝ))) (germ j (fun i => (zv i : ℝ) * fval i))
    rw [hyMap_germ, hyMap₂_germ, germ_eq]
    refine hq.mono fun i hi => ?_
    obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos hi
    dsimp only [wv, fval]
    rw [hd, Nat.mul_div_cancel_left d q.den_pos, Rat.cast_def]
    push_cast
    have hdn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp

theorem qExponent_hasSt {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (p : Nat.Primes) :
    ∀ d : ℝ, HasSt (hintToReal (Op.qExponent n p d) / hnatToReal n) (d / Real.log p.val) := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose y hy he using fun i => approx_exp hn (b i)
  let f : ℝ →ₗ[ℚ] Hy ℝ := b.constr ℚ y
  have hcast_add (z1 z2 : Hy ℤ) : hintToReal (z1 + z2) = hintToReal z1 + hintToReal z2 := by
    obtain ⟨j, a1, a2, rfl, rfl⟩ := hy_pair z1 z2
    change hyMap (fun z : ℤ => (z : ℝ)) (hyMap₂ (· + ·) (germ j a1) (germ j a2)) =
      hyMap₂ (· + ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j a1))
        (hyMap (fun z : ℤ => (z : ℝ)) (germ j a2))
    simp only [hyMap_germ, hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => Int.cast_add ..
  have hf (d : ℝ) : HasSt (f d / hnatToReal n) d ∧
      ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = std (q : ℝ) * f d := by
    have h : d ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction h using Submodule.span_induction with
    | mem d h =>
      obtain ⟨i, rfl⟩ := h
      rw [show f (b i) = y i from b.constr_basis ..]
      exact ⟨hy i, he i⟩
    | zero =>
      rw [map_zero, zero_div]
      exact ⟨hasSt_zero, fun _ => ⟨0, by rw [mul_zero]; change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; exact hyMap_std _ _⟩⟩
    | add d e _ _ hd he =>
      rw [map_add, add_div]
      refine ⟨hasSt_add hd.1 he.1, fun q => ?_⟩
      obtain ⟨z1, hz1⟩ := hd.2 q
      obtain ⟨z2, hz2⟩ := he.2 q
      exact ⟨z1 + z2, by rw [hcast_add, hz1, hz2, ← mul_add]⟩
    | smul q d _ hd =>
      rw [map_smul]
      have hstd_rat : (q : Hy ℝ) = std (q : ℝ) := by
        rw [Rat.cast_def, Rat.cast_def]
        have h1 : (q.num : Hy ℝ) = std (q.num : ℝ) := by
          change ((q.num : ℤ) : Hy ℝ) = std (q.num : ℝ)
          exact rfl
        have h2 : (q.den : Hy ℝ) = std (q.den : ℝ) := by
          change ((q.den : ℕ) : Hy ℝ) = std (q.den : ℝ)
          exact rfl
        rw [h1, h2]
        rw [← germ_const ShelfModel.Stage.first (q.num : ℝ), ← germ_const ShelfModel.Stage.first (q.den : ℝ),
          ← germ_const ShelfModel.Stage.first ((q.num : ℝ) / (q.den : ℝ))]
        exact hyMap₂_germ (· / ·) ShelfModel.Stage.first _ _
      have hsmul : q • f d = std (q : ℝ) * f d := by
        rw [Rat.smul_def, hstd_rat]
      refine ⟨?_, fun r => ?_⟩
      · rw [hsmul, mul_div_assoc, Rat.smul_def]
        exact hasSt_mul_std_left hd.1
      · rw [hsmul, ← mul_assoc, ← std_mul, ← Rat.cast_mul]
        exact hd.2 (r * q)
  have lift (d : ℝ) : ∃ z : Hy ℤ, hintToReal z = f (d / Real.log p.val) := by
    obtain ⟨z, hz⟩ := (hf (d / Real.log p.val)).2 1
    exact ⟨z, by rw [hz, Rat.cast_one, std_one', one_mul]⟩
  choose z hz using lift
  have inj : Function.Injective hintToReal := by
    intro x y h
    obtain ⟨j, a, b, rfl, rfl⟩ := hy_pair x y
    change hyMap (fun t : ℤ => (t : ℝ)) (germ j a) = hyMap (fun t : ℤ => (t : ℝ)) (germ j b) at h
    rw [hyMap_germ, hyMap_germ, germ_eq] at h
    exact germ_eq.mpr (h.mono fun _ hk => Int.cast_injective hk)
  let g : ℝ →+ Hy ℤ :=
    { toFun := z
      map_zero' := by apply inj; rw [hz, zero_div, map_zero]; symm; change hyMap (fun z : ℤ => (z : ℝ)) (std 0) = std 0; exact hyMap_std _ _
      map_add' := fun x y => by apply inj; rw [hz, add_div, map_add, hcast_add, hz, hz] }
  exact Classical.epsilon_spec
    (p := fun g : ℝ →+ Hy ℤ => ∀ d, HasSt (hintToReal (g d) / hnatToReal n) (d / Real.log p.val))
    ⟨g, fun d => by change HasSt (hintToReal (z d) / hnatToReal n) _; rw [hz]; exact (hf _).1⟩

private theorem prime_log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

private theorem qExponent_nonneg {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) : (0 : Hy ℤ) ≤ Op.qExponent n p d := by
  rcases eq_or_lt_of_le hd with rfl | hpos
  · rw [map_zero]
  have hst := qExponent_hasSt hn p d
  have hdp : 0 < d / Real.log p.val := div_pos hpos (prime_log_pos p)
  have h1 := (abs_lt.mp (hasSt_iff.mp hst (d / Real.log p.val) hdp)).1
  have h2 : (0 : Hy ℝ) < hintToReal (Op.qExponent n p d) / hnatToReal n := by linarith
  have h3 : (0 : Hy ℝ) < hintToReal (Op.qExponent n p d) :=
    (div_pos_iff_of_pos_right (cast_pos_of_fits hn)).mp h2
  obtain ⟨j, zv, hz⟩ := hy_single (Op.qExponent n p d)
  rw [hz] at h3 ⊢
  rw [← std_zero', ← germ_const j (0 : ℝ)] at h3
  change germ j (fun _ => (0 : ℝ)) < hyMap (fun t : ℤ => (t : ℝ)) (germ j zv) at h3
  rw [hyMap_germ] at h3
  rw [show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const j 0).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp h3).mono fun _ hk =>
    le_of_lt (by exact_mod_cast hk))

private theorem qLog_hasSt {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (p : Nat.Primes) (d : ℝ) :
    HasSt ((hintToReal (Op.qExponent n p d) * std (Real.log p.val)) / hnatToReal n) d := by
  rw [mul_div_right_comm, mul_comm]
  have := hasSt_mul_std_left (c := Real.log p.val) (qExponent_hasSt hn p d)
  rwa [mul_div_cancel₀ _ (prime_log_pos p).ne'] at this

end QExponent

section OpLemmas
open scoped Classical

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

private theorem payload_fromPayload {I : Obj.{0}} (d : GermKit.G D.{0}) (hd : tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem payload_op_zero {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : S.token = g j α) :
    payload (0 : Op S K G) = g j (fun k => (⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩ : D.{0})) := by
  let d := GermKit.G.map (fun β : Type => (⟨Matrix β β (MonoidAlgebra K G), (0 : Matrix β β (MonoidAlgebra K G))⟩ : D.{0})) S.token
  have hd : tok d = (opObj S K G).token := by
    dsimp only [d]; rw [opObj, hmat_tok S (MonoidAlgebra K G), hα]; rfl
  have hz : (0 : Op S K G) = fromPayload (opObj S K G) d hd := rfl
  rw [hz, payload_fromPayload]; dsimp only [d]; rw [hα]; rfl

private theorem payload_op_one {j : ShelfModel.Stage} {α : Sample → Type} {d0 : Sample → D.{0}}
    (hα : S.token = g j α) (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0) :
    payload (1 : Op S K G) = g j (fun k =>
      if h : (d0 k).type = DecidableEq (α k) then
        letI := cast h (d0 k).val
        (⟨Matrix (α k) (α k) (MonoidAlgebra K G), 1⟩ : D.{0})
      else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  let hS := (inferInstance : HIdx S)
  let d := GermKit.G.map₂ (fun (β : Type) (ed : D.{0}) =>
    if h : ed.type = DecidableEq β then
      letI := cast h ed.val
      (⟨Matrix β β (MonoidAlgebra K G), (1 : Matrix β β (MonoidAlgebra K G))⟩ : D.{0})
    else ⟨Matrix β β (MonoidAlgebra K G), 0⟩) S.token (payload hS.idxDec)
  have hd : tok d = (opObj S K G).token := by
    dsimp only [d]; rw [opObj, hmat_tok S (MonoidAlgebra K G), hα, hd0, GermKit.G.map₂_g, GermKit.G.map_g]
    change GermKit.G.map D.type _ = _
    rw [GermKit.G.map_g]
    exact geq.mpr (Eventually.of_forall fun k => by dsimp only; split <;> rfl)
  have h1 : (1 : Op S K G) = fromPayload (opObj S K G) d hd := rfl
  rw [h1, payload_fromPayload]; dsimp only [d]; rw [hα, hd0, GermKit.G.map₂_g]

private theorem payload_op_add (A B : Op S K G) {j : ShelfModel.Stage} {α : Sample → Type}
    {a0 b0 : Sample → D.{0}}
    (hα : S.token = g j α) (ha : payload A = g j a0) (hb : payload B = g j b0) :
    payload (A + B) = g j (fun k =>
      (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
        dToMat (α k) (MonoidAlgebra K G) (a0 k) + dToMat (α k) (MonoidAlgebra K G) (b0 k)⟩ : D.{0})) := by
  let d := NSA.G.map₃ (fun (β : Type) (a b : D.{0}) =>
    (⟨Matrix β β (MonoidAlgebra K G), dToMat β (MonoidAlgebra K G) a + dToMat β (MonoidAlgebra K G) b⟩ : D.{0}))
    S.token (payload A) (payload B)
  have hd : tok d = (opObj S K G).token := by
    dsimp only [d]; change tok _ = (HMatrix S S (MonoidAlgebra K G)).token
    rw [hmat_tok S (MonoidAlgebra K G), hα, ha, hb]; rfl
  have hadd : A + B = fromPayload (opObj S K G) d hd := rfl
  rw [hadd, payload_fromPayload]; dsimp only [d]; rw [hα, ha, hb]; rfl

private theorem payload_op_mul (A B : Op S K G) {j : ShelfModel.Stage} {α : Sample → Type}
    {f0 d0 a0 b0 : Sample → D.{0}}
    (hα : S.token = g j α) (hf : payload (inferInstance : HIdx S).idxFin = g j f0)
    (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (ha : payload A = g j a0) (hb : payload B = g j b0) :
    payload (A * B) = g j (fun k =>
      if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
        letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
        (⟨Matrix (α k) (α k) (MonoidAlgebra K G),
          dToMat (α k) (MonoidAlgebra K G) (a0 k) * dToMat (α k) (MonoidAlgebra K G) (b0 k)⟩ : D.{0})
      else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  let hS := (inferInstance : HIdx S)
  let hidx := NSA.G.map₃ (fun β f ed =>
    if h : f.type = Fintype β ∧ ed.type = DecidableEq β then
      (⟨β, cast h.1 f.val, cast h.2 ed.val⟩ : Σ β : Type, Fintype β × DecidableEq β)
    else ⟨PUnit, inferInstance, inferInstance⟩)
    S.token (payload hS.idxFin) (payload hS.idxDec)
  let d := GermKit.G.map₂ (fun (p : Σ β : Type, Fintype β × DecidableEq β) (ab : D.{0} × D.{0}) =>
    letI := p.2.1; letI := p.2.2
    (⟨Matrix p.1 p.1 (MonoidAlgebra K G), dToMat p.1 (MonoidAlgebra K G) ab.1 * dToMat p.1 (MonoidAlgebra K G) ab.2⟩ : D.{0}))
    hidx (GermKit.G.map₂ Prod.mk (payload A) (payload B))
  have hd : tok d = (opObj S K G).token := by
    dsimp only [d, hidx]; change tok _ = (HMatrix S S (MonoidAlgebra K G)).token
    rw [hmat_tok S (MonoidAlgebra K G), hα, hf, hd0, ha, hb]
    have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
      have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, hα, GermKit.G.map_g])
      rw [hf] at this; exact geq.mp this
    have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
      have := (tok_payload hS.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, hα, GermKit.G.map_g])
      rw [hd0] at this; exact geq.mp this
    simp only [tok, GermKit.G.map_g, GermKit.G.map₂_g, NSA.G.map₃_g]
    exact geq.mpr ((hF'.and hD').mono fun k hfd => by dsimp only; rw [dif_pos hfd])
  have hmul : A * B = fromPayload (opObj S K G) d hd := rfl
  rw [hmul, payload_fromPayload]; dsimp only [d, hidx]
  rw [hα, hf, hd0, ha, hb]
  simp only [GermKit.G.map₂_g, NSA.G.map₃_g]
  have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
    have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, hα, GermKit.G.map_g])
    rw [hf] at this; exact geq.mp this
  have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
    have := (tok_payload hS.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, hα, GermKit.G.map_g])
    rw [hd0] at this; exact geq.mp this
  exact geq.mpr ((hF'.and hD').mono fun k hfd => by dsimp only; rw [dif_pos hfd, dif_pos hfd])

private theorem ev_of_reidx {j : ShelfModel.Stage} {r : Reidx j} {P : Sample → Prop}
    (h : ∀ᶠ k in base r.stage, P (r k)) : ∀ᶠ k in base j, P k := by
  change ∀ᶠ k in full, P (r.run (trim r.stage k)) at h
  change ∀ᶠ k in full, P (trim j k)
  exact (r.eqv.and h).mono fun k ⟨ek, hk⟩ => by
    have : r.run (trim r.stage k) = trim j k := ek
    rwa [this] at hk

private theorem ev_reidx {j : ShelfModel.Stage} {r : Reidx j} {P : Sample → Prop}
    (h : ∀ᶠ k in base j, P k) : ∀ᶠ k in base r.stage, P (r k) := by
  change ∀ᶠ k in full, P (trim j k) at h
  change ∀ᶠ k in full, P (r.run (trim r.stage k))
  exact (r.eqv.and h).mono fun k ⟨ek, hk⟩ => by
    have h' : r.run (trim r.stage k) = trim j k := ek
    rw [h']; exact hk

private theorem supp_congr {α β : Type} {G : Type}
    {m : Matrix β β (MonoidAlgebra K G)} {d : D.{0}} {t : Set G}
    (hα : α = β) (hd : d = ⟨Matrix β β (MonoidAlgebra K G), m⟩) :
    (∀ i i' g, (m i i').coeff g ≠ 0 → g ∈ t) ↔
    (∀ i i' g, ((dToMat α (MonoidAlgebra K G) d) i i').coeff g ≠ 0 → g ∈ t) := by
  cases hα; cases hd; simp [dToMat_mk]

private theorem int_congr {α β : Type} {G : Type}
    {m : Matrix β β (MonoidAlgebra K G)} {d : D.{0}}
    (hα : α = β) (hd : d = ⟨Matrix β β (MonoidAlgebra K G), m⟩) :
    (∀ i i' g, IsIntegral ℤ ((m i i').coeff g)) ↔
    (∀ i i' g, IsIntegral ℤ (((dToMat α (MonoidAlgebra K G) d) i i').coeff g)) := by
  cases hα; cases hd; simp [dToMat_mk]

private theorem sInf_congr_at [NumberField K] {α β : Type} {G : Type}
    {m : Matrix β β (MonoidAlgebra K G)} {d : D.{0}}
    (hα : α = β) (hd : d = ⟨Matrix β β (MonoidAlgebra K G), m⟩) :
    sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K), ‖v ((m i i').coeff g)‖ ≤ Real.exp c} =
    sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K), ‖v (((dToMat α (MonoidAlgebra K G) d) i i').coeff g)‖ ≤ Real.exp c} := by
  cases hα; cases hd; simp [dToMat_mk]

private theorem op_stage_aux (M : Op S K G) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (f0 d0 mv : Sample → D.{0}),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = g j f0 ∧
      payload (inferInstance : HIdx S).idxDec = g j d0 ∧
      payload M = g j mv ∧
      (∀ᶠ k in base j, (f0 k).type = Fintype (α k)) ∧
      (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) ∧
      (∀ᶠ k in base j, (mv k).type = Matrix (α k) (α k) (MonoidAlgebra K G)) := by
  let hS := (inferInstance : HIdx S)
  let j := (support S.token).joint ((support (payload hS.idxFin)).joint
    ((support (payload hS.idxDec)).joint (support (payload M))))
  obtain ⟨α, hα⟩ := support_le (d := S.token) (j := j) (ShelfModel.Stage.le_joint_left ..)
  obtain ⟨f0, hf⟩ := support_le (d := payload hS.idxFin) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))
  obtain ⟨d0, hd0⟩ := support_le (d := payload hS.idxDec) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))
  obtain ⟨mv, hm⟩ := support_le (d := payload M) (j := j)
    ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))
  have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
    have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, ← hα])
    rw [← hf] at this; exact geq.mp this
  have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
    have := (tok_payload hS.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, ← hα])
    rw [← hd0] at this; exact geq.mp this
  have hM' : ∀ᶠ k in base j, (mv k).type = Matrix (α k) (α k) (MonoidAlgebra K G) := by
    have := (tok_payload M).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), ← hα])
    rw [← hm] at this; exact geq.mp this
  exact ⟨j, α, f0, d0, mv, hα.symm, hf.symm, hd0.symm, hm.symm, hF', hD', hM'⟩

private theorem op_pair_stage (A B : Op S K G) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (f0 d0 a0 b0 : Sample → D.{0}),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = g j f0 ∧
      payload (inferInstance : HIdx S).idxDec = g j d0 ∧
      payload A = g j a0 ∧ payload B = g j b0 ∧
      (∀ᶠ k in base j, (f0 k).type = Fintype (α k)) ∧
      (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) ∧
      (∀ᶠ k in base j, (a0 k).type = Matrix (α k) (α k) (MonoidAlgebra K G)) ∧
      (∀ᶠ k in base j, (b0 k).type = Matrix (α k) (α k) (MonoidAlgebra K G)) := by
  let hS := (inferInstance : HIdx S)
  let j := (support S.token).joint ((support (payload hS.idxFin)).joint
    ((support (payload hS.idxDec)).joint ((support (payload A)).joint (support (payload B)))))
  obtain ⟨α, hα⟩ := support_le (d := S.token) (j := j) (ShelfModel.Stage.le_joint_left ..)
  obtain ⟨f0, hf⟩ := support_le (d := payload hS.idxFin) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))
  obtain ⟨d0, hd0⟩ := support_le (d := payload hS.idxDec) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))
  obtain ⟨a0, ha⟩ := support_le (d := payload A) (j := j)
    ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))
  obtain ⟨b0, hb⟩ := support_le (d := payload B) (j := j)
    ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))
  have hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k) := by
    have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, ← hα])
    rw [← hf] at this; exact geq.mp this
  have hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k) := by
    have := (tok_payload hS.idxDec).trans (by rw [DecEqObj, obj₁, Obj.token_ofToken, ← hα])
    rw [← hd0] at this; exact geq.mp this
  have hA' : ∀ᶠ k in base j, (a0 k).type = Matrix (α k) (α k) (MonoidAlgebra K G) := by
    have := (tok_payload A).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), ← hα])
    rw [← ha] at this; exact geq.mp this
  have hB' : ∀ᶠ k in base j, (b0 k).type = Matrix (α k) (α k) (MonoidAlgebra K G) := by
    have := (tok_payload B).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), ← hα])
    rw [← hb] at this; exact geq.mp this
  exact ⟨j, α, f0, d0, a0, b0, hα.symm, hf.symm, hd0.symm, ha.symm, hb.symm, hF', hD', hA', hB'⟩

private theorem op_supported_iff_at (M : Op S K G) (t : Set G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    M.Supported t ↔ ∀ᶠ k in base j,
      ∀ i i' g, ((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g ≠ 0 → g ∈ t := by
  classical
  unfold Op.Supported
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r : Reidx j := ⟨j2, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_left j rm.stage)).choose,
    ShelfModel.Stage.le_joint_left j rm.stage, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_left j rm.stage)).choose_spec⟩
  let r0 : Reidx rm.stage := ⟨j2, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_right j rm.stage)).choose,
    ShelfModel.Stage.le_joint_right j rm.stage, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_right j rm.stage)).choose_spec⟩
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx r α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx r0 _).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx r mv).trans (hm.symm.trans (hp0.trans (g_reidx r0 _).symm)))
  change (∀ᶠ k in base rm.stage, ∀ i i' g, (mv0 k i i').coeff g ≠ 0 → g ∈ t) ↔ _
  constructor
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, ((dToMat (α (r k)) (MonoidAlgebra K G) (mv (r k))) i i').coeff g ≠ 0 → g ∈ t := by
      refine (eα.and (em.and (ev_reidx (r := r0) h))).mono fun k ⟨ea, emk, hk⟩ => ?_
      exact (supp_congr (K := K) (G := G) ea emk).mp hk
    exact ev_of_reidx (r := r) h2
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, (mv0 (r0 k) i i').coeff g ≠ 0 → g ∈ t := by
      refine (eα.and (em.and (ev_reidx (r := r) h))).mono fun k ⟨ea, emk, hk⟩ => ?_
      exact (supp_congr (K := K) (G := G) ea emk).mpr hk
    exact ev_of_reidx (r := r0) h2

private theorem op_integral_iff_at (M : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    M.Integral ↔ ∀ᶠ k in base j,
      ∀ i i' g, IsIntegral ℤ (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g) := by
  classical
  unfold Op.Integral
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r : Reidx j := ⟨j2, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_left j rm.stage)).choose,
    ShelfModel.Stage.le_joint_left j rm.stage, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_left j rm.stage)).choose_spec⟩
  let r0 : Reidx rm.stage := ⟨j2, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_right j rm.stage)).choose,
    ShelfModel.Stage.le_joint_right j rm.stage, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_right j rm.stage)).choose_spec⟩
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx r α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx r0 _).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx r mv).trans (hm.symm.trans (hp0.trans (g_reidx r0 _).symm)))
  change (∀ᶠ k in base rm.stage, ∀ i i' g, IsIntegral ℤ ((mv0 k i i').coeff g)) ↔ _
  constructor
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, IsIntegral ℤ (((dToMat (α (r k)) (MonoidAlgebra K G) (mv (r k))) i i').coeff g) := by
      refine (eα.and (em.and (ev_reidx (r := r0) h))).mono fun k ⟨ea, emk, hk⟩ => ?_
      exact (int_congr (K := K) (G := G) ea emk).mp hk
    exact ev_of_reidx (r := r) h2
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, IsIntegral ℤ ((mv0 (r0 k) i i').coeff g) := by
      refine (eα.and (em.and (ev_reidx (r := r) h))).mono fun k ⟨ea, emk, hk⟩ => ?_
      exact (int_congr (K := K) (G := G) ea emk).mpr hk
    exact ev_of_reidx (r := r0) h2

private theorem ma_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra K G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add]
    change (f a).coeff g + (∑ x ∈ s, f x).coeff g = (f a).coeff g + ∑ x ∈ s, (f x).coeff g
    rw [ih]

private theorem ma_coeff_mul_eq (a b : MonoidAlgebra K G) (g : G) :
    (a * b).coeff g = ∑ h ∈ a.coeff.support, a.coeff h * b.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.mul_def, Finsupp.sum, ma_coeff_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finsupp.sum, ma_coeff_sum]
  have he (m₂ : G) : m₁ * m₂ = g ↔ m₂ = m₁⁻¹ * g :=
    ⟨fun h => eq_inv_mul_of_mul_eq h, fun h => by rw [h, mul_inv_cancel_left]⟩
  have hsing (m₂ : G) (r₂ : K) :
      (MonoidAlgebra.single (m₁ * m₂) (a.coeff m₁ * r₂) : MonoidAlgebra K G).coeff g =
      if m₁ * m₂ = g then a.coeff m₁ * r₂ else 0 := by
    change Finsupp.single (m₁ * m₂) (a.coeff m₁ * r₂) g = _
    rw [Finsupp.single_apply, eq_comm]
  simp only [hsing, he]
  by_cases hm : m₁⁻¹ * g ∈ b.coeff.support
  · rw [Finset.sum_eq_single (m₁⁻¹ * g) (fun _ _ h => if_neg h) (fun h => (h hm).elim), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun x h => if_neg (fun (e : x = m₁⁻¹ * g) => hm (e ▸ h))),
      Finsupp.notMem_support_iff.mp hm, mul_zero]

private theorem op_logHouse_eq_at [NumberField K] (M : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    M.logHouse = germ j (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
        ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}) := by
  classical
  unfold Op.logHouse
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r : Reidx j := ⟨j2, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_left j rm.stage)).choose,
    ShelfModel.Stage.le_joint_left j rm.stage, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_left j rm.stage)).choose_spec⟩
  let r0 : Reidx rm.stage := ⟨j2, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_right j rm.stage)).choose,
    ShelfModel.Stage.le_joint_right j rm.stage, (ShelfModel.Stage.le_iff.mp (ShelfModel.Stage.le_joint_right j rm.stage)).choose_spec⟩
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx r α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx r0 _).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx r mv).trans (hm.symm.trans (hp0.trans (g_reidx r0 _).symm)))
  apply (germEquiv ℝ).injective
  have hL : germEquiv ℝ (Op.logHouse M) =
      g rm.stage (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K), ‖v ((mv0 k i i').coeff g)‖ ≤ Real.exp c}) :=
    germEquiv_germ _ _
  have lhs : g rm.stage (fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K), ‖v ((mv0 k i i').coeff g)‖ ≤ Real.exp c}) =
      g j2 (fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K), ‖v ((mv0 (r0 k) i i').coeff g)‖ ≤ Real.exp c}) :=
    (g_reidx r0 _).symm
  have rhs : g j (fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
      ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}) =
      g j2 (fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
      ‖v (((dToMat (α (r k)) (MonoidAlgebra K G) (mv (r k))) i i').coeff g)‖ ≤ Real.exp c}) :=
    (g_reidx r _).symm
  exact hL.trans (lhs.trans ((geq.mpr ((eα.and em).mono fun k ⟨ea, emk⟩ => sInf_congr_at (K := K) (G := G) ea emk)).trans (rhs.symm.trans (germEquiv_germ j _).symm)))

private theorem op_logHouse_nonneg [NumberField K] (M : Op S K G) : (0 : Hy ℝ) ≤ M.logHouse := by
  obtain ⟨j, α, _, _, mv, hα, _, _, hm, _, _, _⟩ := op_stage_aux M
  rw [op_logHouse_eq_at M hα hm, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k =>
    Real.sInf_nonneg fun _ hc => hc.1)

private theorem sInf_real_bdd_aux [NumberField K] {α : Type} [Finite α]
    {t : Set G} (ht : t.Finite) (m : Matrix α α (MonoidAlgebra K G))
    (hs : ∀ i i' g, (m i i').coeff g ≠ 0 → g ∈ t) :
    ∀ i i' g (v : Arch K),
      ‖v ((m i i').coeff g)‖ ≤ Real.exp (sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
        ‖v ((m i i').coeff g)‖ ≤ Real.exp c}) := by
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype t := ht.fintype
  let A : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K), ‖v ((m i i').coeff g)‖ ≤ Real.exp c}
  have hbdd : BddBelow A := ⟨0, fun _ hc => hc.1⟩
  have hne : A.Nonempty := by
    let c0 : ℝ := ∑ p : α × α × t × Arch K, max 0 (Real.log ‖p.2.2.2 ((m p.1 p.2.1).coeff p.2.2.1.1)‖)
    refine ⟨c0, Finset.sum_nonneg fun _ _ => le_max_left _ _, fun i i' g v => ?_⟩
    by_cases hg : (m i i').coeff g = 0
    · rw [hg, map_zero, norm_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < ‖v ((m i i').coeff g)‖ := norm_pos_iff.mpr ((map_ne_zero v).mpr hg)
      have hle : Real.log ‖v ((m i i').coeff g)‖ ≤ c0 :=
        (le_max_right _ _).trans (Finset.single_le_sum (f := fun p : α × α × t × Arch K => max 0 (Real.log ‖p.2.2.2 ((m p.1 p.2.1).coeff p.2.2.1.1)‖)) (fun _ _ => le_max_left _ _) (Finset.mem_univ (⟨i, i', (⟨g, hs i i' g hg⟩ : t), v⟩ : α × α × t × Arch K)))
      exact (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr hle)
  intro i i' g v
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨δ, hδ, hdel⟩ := Metric.tendsto_nhds_nhds.mp (Real.continuous_exp.continuousAt (x := sInf A)).tendsto ε hε
  obtain ⟨c', hc', hlt⟩ := exists_lt_of_csInf_lt hne (show sInf A < sInf A + δ by linarith)
  have hdist : dist c' (sInf A) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hc'))]; linarith
  have hexp : |Real.exp c' - Real.exp (sInf A)| < ε := hdel hdist
  linarith [hc'.2 i i' g v, (abs_lt.mp hexp).2]

private theorem op_bdd_logHouse_at [NumberField K] (M : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv)
    (hfin : ∀ᶠ k in base j, Finite (α k)) (hsupp : M.FiniteSupport) :
    ∀ᶠ k in base j,
      let c := sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
        ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}
      ∀ i i' g (v : Arch K),
        ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c := by
  obtain ⟨t, ht, hst⟩ := hsupp
  exact (hfin.and ((op_supported_iff_at M t hα hm).mp hst)).mono fun k ⟨hfk, hsk⟩ =>
    @sInf_real_bdd_aux K G _ _ _ (α k) hfk t ht (dToMat (α k) (MonoidAlgebra K G) (mv k)) hsk

private theorem op_hfin_at (j : ShelfModel.Stage) (α : Sample → Type)
    (hα : S.token = g j α) : ∀ᶠ k in base j, Finite (α k) := by
  let hS := (inferInstance : HIdx S)
  let j2 := j.joint (support (payload hS.idxFin))
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j (support (payload hS.idxFin)))
  obtain ⟨f0, hf⟩ := support_le (d := payload hS.idxFin) (j := j2) (ShelfModel.Stage.le_joint_right ..)
  have hF' : ∀ᶠ k in base j2, (f0 k).type = Fintype (α (r k)) := by
    have := (tok_payload hS.idxFin).trans (by rw [FintObj, obj₁, Obj.token_ofToken, hα, ← g_reidx r])
    rw [← hf] at this; exact geq.mp this
  have h2 : ∀ᶠ k in base j2, Finite (α (r k)) :=
    hF'.mono fun k hk => @Finite.of_fintype _ (cast hk (f0 k).val)
  exact ev_of_reidx (r := r) h2

private theorem op_logHouse_le_of_bdd [NumberField K] (M : Op S K G) {x : Hy ℝ}
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}} {xv : Sample → ℝ}
    (hα : S.token = g j α) (hm : payload M = g j mv) (hx : x = germ j xv)
    (h0 : ∀ᶠ k in base j, 0 ≤ xv k)
    (hb : ∀ᶠ k in base j, ∀ i i' g (v : Arch K),
      ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp (xv k)) :
    M.logHouse ≤ x := by
  rw [op_logHouse_eq_at M hα hm, hx]
  exact (hyPred₂_iff (· ≤ ·)).mpr ((h0.and hb).mono fun k ⟨hk0, hkb⟩ =>
    csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨hk0, hkb⟩)

private theorem op_good_of_bdd [NumberField K] {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (M : Op S K G) {x : Hy ℝ} {c : ℝ}
    (hs : M.FiniteSupport) (hi : M.Integral) (hx : HasSt (x / hnatToReal n) c)
    (hle : M.logHouse ≤ x) :
    M.Good n ∧ Op.cost n M ≤ c := by
  have hg_x := grow_of_hasSt_div hn hx
  have h0 := op_logHouse_nonneg M
  have hg_M := grow_of_le_nonneg h0 hle hg_x
  have hG : M.Good n := ⟨hs, hi, hg_M⟩
  have hpos := cast_pos_of_fits hn
  refine ⟨hG, sts_le_of_hasSt (hasSt_of_grow hn h0 hg_M) hx (div_le_div_of_nonneg_right hle hpos.le)⟩

theorem op_good_hasSt [NumberField K] {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    {M : Op S K G} (h : M.Good n) : HasSt (M.logHouse / hnatToReal n) (Op.cost n M) :=
  hasSt_of_grow hn (op_logHouse_nonneg M) h.bound

theorem op_cost_nonneg [NumberField K] {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    {M : Op S K G} (h : M.Good n) : 0 ≤ Op.cost n M :=
  sts_le_of_hasSt hasSt_zero (op_good_hasSt hn h)
    (div_nonneg (op_logHouse_nonneg M) (cast_pos_of_fits hn).le)

theorem op_good_zero [NumberField K] {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) :
    (0 : Op S K G).Good n ∧ Op.cost n (0 : Op S K G) = 0 := by
  obtain ⟨j, α, _, _, _, hα, _, _, _, _, _, _⟩ := op_stage_aux (S := S) (K := K) (G := G) 0
  have hm := payload_op_zero (S := S) (K := K) (G := G) hα
  have hs : (0 : Op S K G).FiniteSupport := ⟨{1}, Set.finite_singleton 1,
    (op_supported_iff_at 0 {1} hα hm).mpr (Eventually.of_forall fun k i i' g hg => by
      simp [dToMat_mk] at hg)⟩
  have hi : (0 : Op S K G).Integral :=
    (op_integral_iff_at 0 hα hm).mpr (Eventually.of_forall fun k i i' g => by
      simp [dToMat_mk, isIntegral_zero])
  have hle := op_logHouse_le_of_bdd 0 hα hm (germ_const j (0 : ℝ)).symm
    (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun k i i' g v => by simp [dToMat_mk])
  obtain ⟨hg, hc⟩ := op_good_of_bdd hn 0 hs hi (hasSt_zero_div n) hle
  exact ⟨hg, hc.antisymm (op_cost_nonneg hn hg)⟩

theorem op_good_one [NumberField K] {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) :
    (1 : Op S K G).Good n ∧ Op.cost n (1 : Op S K G) = 0 := by
  classical
  let hS := (inferInstance : HIdx S)
  obtain ⟨j, α, _, d0, _, hα, _, hd0, _, _, hD', _⟩ := op_stage_aux (S := S) (K := K) (G := G) 1
  have hm := payload_op_one (S := S) (K := K) (G := G) hα hd0
  have hs : (1 : Op S K G).FiniteSupport := ⟨{1}, Set.finite_singleton 1,
    (op_supported_iff_at 1 {1} hα hm).mpr (hD'.mono fun k hdk i i' g hg => by
      rw [dif_pos hdk, dToMat_mk] at hg
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.one_apply_eq, MonoidAlgebra.one_def] at hg
        by_contra h1; exact hg (by rw [MonoidAlgebra.coeff_single]; simp [Ne.symm h1])
      · simp [Matrix.one_apply_ne he] at hg)⟩
  have hi : (1 : Op S K G).Integral :=
    (op_integral_iff_at 1 hα hm).mpr (hD'.mono fun k hdk i i' g => by
      rw [dif_pos hdk, dToMat_mk]
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.one_apply_eq, MonoidAlgebra.one_def]
        by_cases hg : g = 1
        · subst hg; simpa [Finsupp.single_eq_same] using isIntegral_one
        · simpa [by change Finsupp.single (1 : G) (1 : K) g = 0; simp [Ne.symm hg]] using isIntegral_zero
      · simp [Matrix.one_apply_ne he, isIntegral_zero])
  have hle := op_logHouse_le_of_bdd 1 hα hm (germ_const j (0 : ℝ)).symm
    (Eventually.of_forall fun _ => le_rfl)
    (hD'.mono fun k hdk i i' g v => by
      rw [dif_pos hdk, dToMat_mk, Real.exp_zero]
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.one_apply_eq, MonoidAlgebra.one_def]
        by_cases hg : g = 1
        · subst hg; simp [Finsupp.single_eq_same]
        · simp [by change Finsupp.single (1 : G) (1 : K) g = 0; simp [Ne.symm hg]]
      · simp [Matrix.one_apply_ne he])
  obtain ⟨hg, hc⟩ := op_good_of_bdd hn 1 hs hi (hasSt_zero_div n) hle
  exact ⟨hg, hc.antisymm (op_cost_nonneg hn hg)⟩

private theorem scalar_payload_eq (x : Hy K) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (d0 : Sample → D.{0}) (xv : Sample → K),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxDec = g j d0 ∧
      x = germ j xv ∧ (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) ∧
      payload (Op.scalar (S := S) (G := G) x) =
        g j (fun k =>
          if h : (d0 k).type = DecidableEq (α k) then
            letI := cast h (d0 k).val
            ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
              Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (1 : G) (xv k))⟩
          else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  classical
  unfold Op.scalar; dsimp only; rw [payload_fromPayload]
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pd := exists_pay ((tok_payload (inferInstance : HIdx S).idxDec).trans (by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hS0, GermKit.G.map_g]))
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let px := g_surj K (germEquiv K x)
  let sx := px.choose
  let xv0 := px.choose_spec.choose
  let j := rd.stage.joint sx
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left rd.stage sx)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right rd.stage sx)
  refine ⟨j, fun k => α0 (rd (r1 k)), fun k => ⟨DecidableEq (α0 (rd (r1 k))), dv (r1 k)⟩,
    fun k => xv0 (r2 k), ?_, ?_, ?_, Eventually.of_forall fun _ => rfl, ?_⟩
  · exact ((g_reidx r1 _).trans ((g_reidx rd α0).trans hS0.symm)).symm
  · exact ((g_reidx r1 (fun i => (⟨DecidableEq (α0 (rd i)), dv i⟩ : D.{0}))).trans pd.choose_spec.choose_spec).symm
  · apply (germEquiv K).injective
    exact (px.choose_spec.choose_spec.symm.trans (g_reidx r2 xv0).symm).trans (germEquiv_germ j _).symm
  · apply geq.mpr; exact Eventually.of_forall fun k => by dsimp only; rw [dif_pos rfl, cast_eq]

private theorem scalar_payload_rep (x : Hy K) {j : ShelfModel.Stage} {α : Sample → Type}
    {d0 : Sample → D.{0}} {xv : Sample → K}
    (hα : S.token = g j α) (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (hx : x = germ j xv) (hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) :
    payload (Op.scalar (S := S) (G := G) x) =
      g j (fun k =>
        if h : (d0 k).type = DecidableEq (α k) then
          letI := cast h (d0 k).val
          ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
            Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (1 : G) (xv k))⟩
        else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  classical
  obtain ⟨j1, α1, d1, xv1, hα1, hd1, hx1, _, hp1⟩ := scalar_payload_eq (S := S) (G := G) x
  let j2 := j.joint j1
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j j1)
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_right j j1)
  have heα : ∀ᶠ k in base j2, α (r k) = α1 (r1 k) :=
    geq.mp (by exact (g_reidx r _).trans (hα.symm.trans (hα1.trans (g_reidx r1 _).symm)))
  have hed : ∀ᶠ k in base j2, d0 (r k) = d1 (r1 k) :=
    geq.mp (by exact (g_reidx r _).trans (hd0.symm.trans (hd1.trans (g_reidx r1 _).symm)))
  have hex : ∀ᶠ k in base j2, xv (r k) = xv1 (r1 k) :=
    geq.mp (by exact (g_reidx r _).trans ((Eq.trans (germEquiv_germ j xv).symm (Eq.trans (congrArg (germEquiv K) (hx.symm.trans hx1)) (germEquiv_germ j1 xv1))).trans (g_reidx r1 _).symm))
  have heD := ev_reidx (r := r) hD'
  rw [hp1, ← g_reidx r1, ← g_reidx r]
  apply geq.mpr
  refine (heα.and (hed.and (hex.and heD))).mono fun k ⟨ea, ed, ex, eD⟩ => ?_
  dsimp only
  have eD1 : (d1 (r1 k)).type = DecidableEq (α1 (r1 k)) := by rw [← ed, ← ea]; exact eD
  rw [dif_pos eD1, dif_pos eD]
  exact (by
    have haux : ∀ {A B : Type} {D0 D1 : D.{0}} (ea : A = B) (ed : D0 = D1)
        (eD : D0.type = DecidableEq A) (eD1 : D1.type = DecidableEq B) {a b : K} (ex : a = b),
        (⟨Matrix B B (MonoidAlgebra K G), letI : DecidableEq B := cast eD1 D1.val; Matrix.diagonal (fun _ : B => MonoidAlgebra.single (1 : G) b)⟩ : D.{0}) =
        ⟨Matrix A A (MonoidAlgebra K G), letI : DecidableEq A := cast eD D0.val; Matrix.diagonal (fun _ : A => MonoidAlgebra.single (1 : G) a)⟩ := by
      rintro A _ D0 _ rfl rfl _ _ a _ rfl; rfl
    exact haux ea ed eD eD1 ex)

theorem op_scalar_one : (Op.scalar (S := S) (G := G) (1 : Hy K)) = 1 := by
  classical
  let hS := (inferInstance : HIdx S)
  obtain ⟨j, α, _, d0, _, hα, _, hd0, _, _, hD', _⟩ := op_stage_aux (S := S) (K := K) (G := G) 1
  apply payload_inj
  rw [scalar_payload_rep (S := S) (G := G) (1 : Hy K) hα hd0 (germ_const j (1 : K)).symm hD']
  rw [payload_op_one (S := S) (K := K) (G := G) hα hd0]
  apply geq.mpr
  refine hD'.mono fun k hk => ?_
  dsimp only; rw [dif_pos hk, dif_pos hk]
  congr 1

theorem op_scalar_zero : (Op.scalar (S := S) (G := G) (0 : Hy K)) = 0 := by
  classical
  obtain ⟨j, α, _, d0, _, hα, _, hd0, _, _, hD', _⟩ := op_stage_aux (S := S) (K := K) (G := G) 0
  apply payload_inj
  rw [scalar_payload_rep (S := S) (G := G) (0 : Hy K) hα hd0 (germ_const j (0 : K)).symm hD']
  rw [payload_op_zero (S := S) (K := K) (G := G) hα]
  apply geq.mpr
  refine hD'.mono fun k hdk => ?_
  dsimp only; rw [dif_pos hdk]; congr 1; ext i i'; simp [Matrix.diagonal_apply]

theorem op_scalar_mul (x y : Hy K) :
    Op.scalar (S := S) (G := G) (x * y) = Op.scalar x * Op.scalar y := by
  classical
  let hS := (inferInstance : HIdx S)
  obtain ⟨j1, α1, f1, d1, _, hα1, hf1, hd1, _, hF1, hD1, _⟩ :=
    op_stage_aux (S := S) (K := K) (G := G) 1
  obtain ⟨j2, xv, yv, hxv, hyv⟩ := hy_pair x y
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let α k := α1 (r1 k); let f0 k := f1 (r1 k); let d0 k := d1 (r1 k)
  let xv' k := xv (r2 k); let yv' k := yv (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hf : payload hS.idxFin = g j f0 := hf1.trans (g_reidx r1 f1).symm
  have hd0 : payload hS.idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have hx : x = germ j xv' := hxv.trans ((germEquiv K).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hy : y = germ j yv' := hyv.trans ((germEquiv K).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hxy : x * y = germ j (fun k => xv' k * yv' k) := by rw [hx, hy]; exact hyMap₂_germ (· * ·) j xv' yv'
  have hF' := ev_reidx (r := r1) hF1
  have hD' := ev_reidx (r := r1) hD1
  apply payload_inj
  rw [scalar_payload_rep (x * y) hα hd0 hxy hD']
  have hpx := scalar_payload_rep (S := S) (G := G) x hα hd0 hx hD'
  have hpy := scalar_payload_rep (S := S) (G := G) y hα hd0 hy hD'
  rw [payload_op_mul (Op.scalar x) (Op.scalar y) hα hf hd0 hpx hpy]
  apply geq.mpr
  refine (hF'.and hD').mono fun k ⟨hfk, hdk⟩ => ?_
  dsimp only; rw [dif_pos hdk, dif_pos ⟨hfk, hdk⟩]
  letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
  congr 1
  apply Matrix.ext; intro i i'
  have hL : ∀ (d₁ : DecidableEq (α k)),
      dToMat (α k) (MonoidAlgebra K G)
        ⟨Matrix (α k) (α k) (MonoidAlgebra K G), letI := d₁; Matrix.diagonal (fun _ => MonoidAlgebra.single 1 (xv' k))⟩ =
      Matrix.diagonal (fun _ => MonoidAlgebra.single 1 (xv' k)) := by
    intro d₁; rw [dToMat_mk, Subsingleton.elim d₁ (cast hdk (d0 k).val)]
  have hR : ∀ (d₁ : DecidableEq (α k)),
      dToMat (α k) (MonoidAlgebra K G)
        ⟨Matrix (α k) (α k) (MonoidAlgebra K G), letI := d₁; Matrix.diagonal (fun _ => MonoidAlgebra.single 1 (yv' k))⟩ =
      Matrix.diagonal (fun _ => MonoidAlgebra.single 1 (yv' k)) := by
    intro d₁; rw [dToMat_mk, Subsingleton.elim d₁ (cast hdk (d0 k).val)]
  rw [dif_pos hdk, dif_pos hdk]
  rw [hL, hR, Matrix.diagonal_mul_diagonal]
  by_cases he : i = i'
  · subst he; simp [Matrix.diagonal_apply, MonoidAlgebra.single_mul_single]
  · simp [Matrix.diagonal_apply, he]

theorem op_scalar_commute (x : Hy K) (A : Op S K G) :
    Commute (Op.scalar (S := S) (G := G) x) A := by
  classical
  let hS := (inferInstance : HIdx S)
  obtain ⟨j1, α1, f1, d1, a1, hα1, hf1, hd1, ha1, hF1, hD1, _⟩ :=
    op_stage_aux (S := S) (K := K) (G := G) A
  obtain ⟨j2, xv0, hx0⟩ := hy_single x
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let α k := α1 (r1 k); let f0 k := f1 (r1 k); let d0 k := d1 (r1 k); let a0 k := a1 (r1 k)
  let xv k := xv0 (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hf : payload hS.idxFin = g j f0 := hf1.trans (g_reidx r1 f1).symm
  have hd0 : payload hS.idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have ha : payload A = g j a0 := ha1.trans (g_reidx r1 a1).symm
  have hx : x = germ j xv := hx0.trans ((germEquiv K).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hF' := ev_reidx (r := r1) hF1
  have hD' := ev_reidx (r := r1) hD1
  have hpx := scalar_payload_rep (S := S) (G := G) x hα hd0 hx hD'
  change Op.scalar x * A = A * Op.scalar x
  apply payload_inj
  rw [payload_op_mul (Op.scalar x) A hα hf hd0 hpx ha,
      payload_op_mul A (Op.scalar x) hα hf hd0 ha hpx]
  apply geq.mpr
  refine (hF'.and hD').mono fun k ⟨hfk, hdk⟩ => ?_
  dsimp only
  have hfd : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) := ⟨hfk, hdk⟩
  rw [dif_pos hfd, dif_pos hfd, dif_pos hdk]
  simp only [dToMat_mk]
  letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
  congr 1; apply Matrix.ext; intro i i'; apply MonoidAlgebra.ext; apply Finsupp.ext; intro g
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [ma_coeff_mul_eq, ma_coeff_mul_eq]
  have hs_l : ∑ h ∈ (MonoidAlgebra.single (1 : G) (xv k)).coeff.support,
      (MonoidAlgebra.single (1 : G) (xv k)).coeff h *
        ((dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff (h⁻¹ * g)) =
      xv k * (dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g := by
    by_cases hx0 : xv k = 0
    · simp [hx0]
    · have hsupp : (MonoidAlgebra.single (1 : G) (xv k)).coeff.support = {1} := by
        change (Finsupp.single (1 : G) (xv k)).support = {1}
        exact Finsupp.support_single_ne_zero 1 hx0
      rw [hsupp, Finset.sum_singleton, inv_one, one_mul]
      congr 1; change Finsupp.single (1 : G) (xv k) 1 = xv k; exact Finsupp.single_eq_same
  have hs_r : ∑ h ∈ (dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff.support,
      (dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff h *
        ((MonoidAlgebra.single (1 : G) (xv k)).coeff (h⁻¹ * g)) =
      (dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff g * xv k := by
    have he (h : G) : (1 : G) = h⁻¹ * g ↔ h = g :=
      ⟨fun e => inv_mul_eq_one.mp e.symm, fun e => by rw [e, inv_mul_cancel]⟩
    have hsing (h : G) :
        (MonoidAlgebra.single (1 : G) (xv k)).coeff (h⁻¹ * g) =
        if h = g then xv k else 0 := by
      change Finsupp.single (1 : G) (xv k) (h⁻¹ * g) = _
      rw [Finsupp.single_apply, he]
    simp only [hsing, mul_ite, mul_zero]
    by_cases hgmem : g ∈ (dToMat (α k) (MonoidAlgebra K G) (a0 k) i i').coeff.support
    · rw [Finset.sum_eq_single g (fun _ _ hne => if_neg hne) (fun h => (h hgmem).elim), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun x h => if_neg (fun (e : x = g) => hgmem (e ▸ h))),
        Finsupp.notMem_support_iff.mp hgmem, zero_mul]
  rw [hs_l, hs_r, mul_comm]

theorem op_scalar_ne_zero [Nonempty S] {x : Hy K} (hx : x ≠ 0) :
    (Op.scalar (S := S) (G := G) x) ≠ 0 := by
  classical
  intro h
  obtain ⟨j1, α1, _, d1, _, hα1, _, hd1, _, _, hD1, _⟩ :=
    op_stage_aux (S := S) (K := K) (G := G) 0
  obtain ⟨j2, xv0, hx0⟩ := hy_single x
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  obtain ⟨rs, sv, _⟩ := exists_pay ((tok_payload s0).trans hα1)
  let j := (j1.joint j2).joint rs.stage
  let r_a : Reidx j1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r_b : Reidx j2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let r_c : Reidx (j1.joint j2) := Reidx.grow (ShelfModel.Stage.le_joint_left (j1.joint j2) rs.stage)
  let r1 : Reidx j1 := r_a.comp r_c
  let r2 : Reidx j2 := r_b.comp r_c
  let r3 : Reidx rs.stage := Reidx.grow (ShelfModel.Stage.le_joint_right (j1.joint j2) rs.stage)
  let α k := α1 (r1 k); let d0 k := d1 (r1 k); let xv k := xv0 (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have hx' : x = germ j xv := hx0.trans ((germEquiv K).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hD' := ev_reidx (r := r1) hD1
  have hneS : ∀ᶠ k in base j, Nonempty (α k) := by
    have heα : ∀ᶠ k in base j, α k = α1 (rs (r3 k)) :=
      geq.mp ((g_reidx r1 α1).trans (hα1.symm.trans (hα1.trans ((g_reidx rs α1).symm.trans (g_reidx r3 _).symm))))
    exact heα.mono fun k ek => ⟨cast ek.symm (sv (r3 k))⟩
  have hpx := scalar_payload_rep (S := S) (G := G) x hα hd0 hx' hD'
  have hp0 := payload_op_zero (S := S) (K := K) (G := G) hα
  have heq : ∀ᶠ k in base j, xv k = 0 := by
    have := geq.mp (hpx.symm.trans ((congrArg payload h).trans hp0))
    refine (hD'.and (hneS.and this)).mono fun k ⟨hdk, ⟨i⟩, hk⟩ => ?_
    dsimp only at hk; rw [dif_pos hdk] at hk
    have hi := congrFun (congrFun (dyn_inj hk) i) i
    letI := cast hdk (d0 k).val
    simp only [Matrix.diagonal_apply_eq] at hi
    simpa [Finsupp.single_eq_same] using congrArg (fun a : MonoidAlgebra K G => a.coeff 1) hi
  exact hx (hx'.trans ((germ_eq.mpr heq).trans (germ_const j (0 : K))))

theorem op_good_add [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (hA : A.Good n) (hB : B.Good n) :
    (A + B).Good n ∧ Op.cost n (A + B) ≤ max (Op.cost n A) (Op.cost n B) := by
  have hn := Fits.large S (n := n)
  obtain ⟨j, α, _, _, a0, b0, hα, _, _, ha, hb, _, _, _, _⟩ := op_pair_stage A B
  have hm := payload_op_add A B hα ha hb
  obtain ⟨tA, htA, hsA⟩ := hA.supp
  obtain ⟨tB, htB, hsB⟩ := hB.supp
  have hs : (A + B).FiniteSupport := ⟨tA ∪ tB, htA.union htB,
    (op_supported_iff_at (A + B) (tA ∪ tB) hα hm).mpr
      ((((op_supported_iff_at A tA hα ha).mp hsA).and ((op_supported_iff_at B tB hα hb).mp hsB)).mono
        fun k ⟨hkA, hkB⟩ i i' g hg => by
          rw [dToMat_mk] at hg
          change (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g +
            ((dToMat (α k) (MonoidAlgebra K G) (b0 k)) i i').coeff g) ≠ 0 at hg
          by_cases h1 : ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g = 0
          · rw [h1, zero_add] at hg; exact Or.inr (hkB i i' g hg)
          · exact Or.inl (hkA i i' g h1))⟩
  have hi : (A + B).Integral :=
    (op_integral_iff_at (A + B) hα hm).mpr
      ((((op_integral_iff_at A hα ha).mp hA.integral).and ((op_integral_iff_at B hα hb).mp hB.integral)).mono
        fun k ⟨hkA, hkB⟩ i i' g => by
          rw [dToMat_mk]
          exact (hkA i i' g).add (hkB i i' g))
  have hfin := op_hfin_at j α hα
  have hbdA := op_bdd_logHouse_at A hα ha hfin hA.supp
  have hbdB := op_bdd_logHouse_at B hα hb hfin hB.supp
  let cA : Sample → ℝ := fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
    ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖ ≤ Real.exp c}
  let cB : Sample → ℝ := fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
    ‖v (((dToMat (α k) (MonoidAlgebra K G) (b0 k)) i i').coeff g)‖ ≤ Real.exp c}
  let x : Hy ℝ := max A.logHouse B.logHouse + std (Real.log 2)
  have hx_eq : x = germ j (fun k => max (cA k) (cB k) + Real.log 2) := by
    rw [show x = max A.logHouse B.logHouse + std (Real.log 2) from rfl,
      op_logHouse_eq_at A hα ha, op_logHouse_eq_at B hα hb, ← germ_const j (Real.log 2)]
    change hyMap₂ (· + ·) (hyMap₂ max (germ j cA) (germ j cB)) (germ j _) = _
    simp only [hyMap₂_germ]
  have hle := op_logHouse_le_of_bdd (A + B) hα hm hx_eq
    (Eventually.of_forall fun k => add_nonneg
      ((Real.sInf_nonneg (fun _ (hc : 0 ≤ _ ∧ _) => hc.1)).trans (le_max_left _ _))
      (Real.log_nonneg (by norm_num)))
    ((hbdA.and hbdB).mono fun k ⟨hkA, hkB⟩ i i' g v => by
      rw [dToMat_mk, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      change ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g +
        ((dToMat (α k) (MonoidAlgebra K G) (b0 k)) i i').coeff g)‖ ≤ _
      rw [map_add]
      calc ‖v _ + v _‖ ≤ ‖v _‖ + ‖v _‖ := norm_add_le _ _
        _ ≤ Real.exp (cA k) + Real.exp (cB k) := add_le_add (hkA i i' g v) (hkB i i' g v)
        _ ≤ Real.exp (max (cA k) (cB k)) + Real.exp (max (cA k) (cB k)) := add_le_add
            (Real.exp_le_exp.mpr (le_max_left _ _)) (Real.exp_le_exp.mpr (le_max_right _ _))
        _ = Real.exp (max (cA k) (cB k)) * 2 := by ring)
  have hxst : HasSt (x / hnatToReal n) (max (Op.cost n A) (Op.cost n B)) := by
    rw [show x = max A.logHouse B.logHouse + std (Real.log 2) from rfl, add_div,
      ← max_div_div_right (cast_pos_of_fits hn).le]
    simpa only [add_zero] using
      hasSt_add (hasSt_max (op_good_hasSt hn hA) (op_good_hasSt hn hB))
        (hasSt_std_div hn (Real.log 2))
  exact op_good_of_bdd hn (A + B) hs hi hxst hle

theorem op_good_mul [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (hA : A.Good n) (hB : B.Good n) :
    (A * B).Good n ∧ Op.cost n (A * B) ≤ Op.cost n A + Op.cost n B := by
  classical
  have hn := Fits.large S (n := n)
  have hSsmall := (inferInstance : Fits S n).small
  obtain ⟨j, α, f0, d0, a0, b0, hα, hf, hd0, ha, hb, hF', hD', _, _⟩ := op_pair_stage A B
  have hm := payload_op_mul A B hα hf hd0 ha hb
  obtain ⟨tA, htA, hsA⟩ := hA.supp
  obtain ⟨tB, htB, hsB⟩ := hB.supp
  haveI := htA.fintype
  haveI := htB.fintype
  let tAB : Set G := {g | ∃ a ∈ tA, ∃ b ∈ tB, a * b = g}
  have htAB : tAB.Finite := (htA.prod htB).image (fun p => p.1 * p.2) |>.subset fun _ ⟨a, ha, b, hb, e⟩ => ⟨(a, b), ⟨ha, hb⟩, e⟩
  have hsupA := (op_supported_iff_at A tA hα ha).mp hsA
  have hsupB := (op_supported_iff_at B tB hα hb).mp hsB
  have hs : (A * B).FiniteSupport := ⟨tAB, htAB,
    (op_supported_iff_at (A * B) tAB hα hm).mpr
      ((hF'.and (hD'.and (hsupA.and hsupB))).mono fun k ⟨hfk, hdk, hkA, hkB⟩ i i' g hg => by
        rw [dif_pos ⟨hfk, hdk⟩, dToMat_mk] at hg
        letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
        rw [Matrix.mul_apply] at hg
        by_contra hnot
        apply hg
        rw [ma_coeff_sum]
        apply Finset.sum_eq_zero; intro r _
        rw [ma_coeff_mul_eq]
        apply Finset.sum_eq_zero; intro h hh
        have ha_ne : ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i r).coeff h ≠ 0 :=
          Finsupp.mem_support_iff.mp hh
        by_cases hb0 : ((dToMat (α k) (MonoidAlgebra K G) (b0 k)) r i').coeff (h⁻¹ * g) = 0
        · rw [hb0, mul_zero]
        · exfalso; apply hnot
          exact ⟨h, hkA i r h ha_ne, h⁻¹ * g, hkB r i' (h⁻¹ * g) hb0, mul_inv_cancel_left h g⟩)⟩
  have hi : (A * B).Integral :=
    (op_integral_iff_at (A * B) hα hm).mpr
      ((hF'.and (hD'.and (((op_integral_iff_at A hα ha).mp hA.integral).and
        ((op_integral_iff_at B hα hb).mp hB.integral)))).mono fun k ⟨hfk, hdk, hkA, hkB⟩ i i' g => by
          rw [dif_pos ⟨hfk, hdk⟩, dToMat_mk]
          letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
          rw [Matrix.mul_apply, ma_coeff_sum]
          refine IsIntegral.sum _ fun r _ => ?_
          rw [ma_coeff_mul_eq]
          exact IsIntegral.sum _ fun h _ => (hkA i r h).mul (hkB r i' (h⁻¹ * g)))
  have hfin := op_hfin_at j α hα
  have hbdA := op_bdd_logHouse_at A hα ha hfin hA.supp
  have hbdB := op_bdd_logHouse_at B hα hb hfin hB.supp
  let cA : Sample → ℝ := fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
    ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i i').coeff g)‖ ≤ Real.exp c}
  let cB : Sample → ℝ := fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
    ‖v (((dToMat (α k) (MonoidAlgebra K G) (b0 k)) i i').coeff g)‖ ≤ Real.exp c}
  let x : Hy ℝ := A.logHouse + B.logHouse + hlog (hnatToReal (hcard S)) + std (Real.log (max 1 htA.toFinset.card : ℝ))
  have hcard_eq : hcard S = germ j (fun k => Nat.card (α k)) := by
    apply (germEquiv ℕ).injective
    rw [germEquiv_germ]; unfold hcard; rw [Equiv.apply_symm_apply, hα, GermKit.G.map_g]
  have hx_eq : x = germ j (fun k => cA k + cB k + Real.log (Nat.card (α k) : ℝ) +
      Real.log (max 1 htA.toFinset.card : ℝ)) := by
    rw [show x = A.logHouse + B.logHouse + hlog (hnatToReal (hcard S)) +
        std (Real.log (max 1 htA.toFinset.card : ℝ)) from rfl,
      op_logHouse_eq_at A hα ha, op_logHouse_eq_at B hα hb, hcard_eq,
      ← germ_const j (Real.log (max 1 htA.toFinset.card : ℝ))]
    change hyMap₂ (· + ·) (hyMap₂ (· + ·) (hyMap₂ (· + ·) (germ j cA) (germ j cB))
      (hyMap Real.log (hyMap (fun m : ℕ => (m : ℝ)) (germ j _)))) (germ j _) = _
    simp only [hyMap_germ, hyMap₂_germ]
  have hle := op_logHouse_le_of_bdd (A * B) hα hm hx_eq
    (Eventually.of_forall fun k => by
      have h1 : 0 ≤ cA k := Real.sInf_nonneg fun _ hc => hc.1
      have h2 : 0 ≤ cB k := Real.sInf_nonneg fun _ hc => hc.1
      have h3 : 0 ≤ Real.log (max 1 htA.toFinset.card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast le_max_left 1 htA.toFinset.card)
      have h4 : 0 ≤ Real.log (Nat.card (α k) : ℝ) := by
        by_cases hc : Nat.card (α k) = 0
        · simp [hc]
        · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hc)
      linarith)
    ((hF'.and (hD'.and (hsupA.and (hbdA.and hbdB)))).mono fun k ⟨hfk, hdk, hkA, hA', hB'⟩ i i' g v => by
      rw [dif_pos ⟨hfk, hdk⟩, dToMat_mk]
      letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
      rw [Matrix.mul_apply, ma_coeff_sum, map_sum]
      calc ‖∑ r : α k, v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i r *
              (dToMat (α k) (MonoidAlgebra K G) (b0 k)) r i').coeff g)‖
          ≤ ∑ r : α k, ‖v (((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i r *
              (dToMat (α k) (MonoidAlgebra K G) (b0 k)) r i').coeff g)‖ := norm_sum_le _ _
        _ ≤ ∑ _r : α k, (htA.toFinset.card : ℝ) * (Real.exp (cA k) * Real.exp (cB k)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [ma_coeff_mul_eq, map_sum]
            calc ‖∑ h ∈ ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i r).coeff.support, v _‖
                ≤ ∑ h ∈ ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i r).coeff.support, ‖v _‖ := norm_sum_le _ _
              _ ≤ ∑ _h ∈ ((dToMat (α k) (MonoidAlgebra K G) (a0 k)) i r).coeff.support, Real.exp (cA k) * Real.exp (cB k) := by
                  refine Finset.sum_le_sum fun h _ => ?_
                  rw [map_mul, norm_mul]
                  exact mul_le_mul (hA' i r h v) (hB' r i' (h⁻¹ * g) v) (norm_nonneg _) (Real.exp_pos _).le
              _ ≤ ∑ _h ∈ htA.toFinset, Real.exp (cA k) * Real.exp (cB k) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun h hh => htA.mem_toFinset.mpr (hkA i r h (Finsupp.mem_support_iff.mp hh)))
                    (fun _ _ _ => by positivity)
              _ = (htA.toFinset.card : ℝ) * (Real.exp (cA k) * Real.exp (cB k)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.card (α k) : ℝ) * (htA.toFinset.card : ℝ) * (Real.exp (cA k) * Real.exp (cB k)) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]; ring
        _ ≤ Real.exp (cA k + cB k + Real.log (Nat.card (α k) : ℝ) + Real.log (max 1 htA.toFinset.card : ℝ)) := by
            by_cases hc : Nat.card (α k) = 0
            · simp only [hc, Nat.cast_zero, zero_mul]; exact (Real.exp_pos _).le
            · have hpos : (0 : ℝ) < (Nat.card (α k) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
              have hmpos : (0 : ℝ) < (max 1 htA.toFinset.card : ℝ) := by
                exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 htA.toFinset.card)
              rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hpos, Real.exp_log hmpos]
              have hcle : (htA.toFinset.card : ℝ) ≤ (max 1 htA.toFinset.card : ℝ) := by
                exact_mod_cast le_max_right 1 htA.toFinset.card
              calc (Nat.card (α k) : ℝ) * (htA.toFinset.card : ℝ) * (Real.exp (cA k) * Real.exp (cB k))
                _ ≤ (Nat.card (α k) : ℝ) * (max 1 htA.toFinset.card : ℝ) * (Real.exp (cA k) * Real.exp (cB k)) := by gcongr
                _ = Real.exp (cA k) * Real.exp (cB k) * (Nat.card (α k) : ℝ) * (max 1 htA.toFinset.card : ℝ) := by ring)
  have hxst : HasSt (x / hnatToReal n) (Op.cost n A + Op.cost n B) := by
    rw [show x = A.logHouse + B.logHouse + hlog (hnatToReal (hcard S)) +
        std (Real.log (max 1 htA.toFinset.card : ℝ)) from rfl]
    simp only [add_div]
    simpa only [add_zero] using
      hasSt_add (hasSt_add (hasSt_add (op_good_hasSt hn hA) (op_good_hasSt hn hB))
        (hasSt_div_of_much hn hSsmall))
        (hasSt_std_div hn _)
  exact op_good_of_bdd hn (A * B) hs hi hxst hle

theorem op_good_qpow [NumberField K] {n : Hy ℕ} [Fits S n] (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    (Op.qpow (S := S) (K := K) (G := G) n q d).Good n ∧
    Op.cost n (Op.qpow (S := S) (K := K) (G := G) n q d) ≤ d := by
  classical
  have hn := Fits.large S (n := n)
  obtain ⟨j1, α1, _, d1, _, hα1, _, hd1, _, _, hD1, _⟩ :=
    op_stage_aux (S := S) (K := K) (G := G) 1
  obtain ⟨j2, zv0, hz0⟩ := hy_single (Op.qExponent n q d)
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let α k := α1 (r1 k); let d0 k := d1 (r1 k); let zv k := zv0 (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have hz : Op.qExponent n q d = germ j zv := hz0.trans ((germEquiv ℤ).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hD' := ev_reidx (r := r1) hD1
  have hznn : ∀ᶠ k in base j, (0 : ℤ) ≤ zv k := by
    have := qExponent_nonneg hn q hd
    rw [hz, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const j 0).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  let xv : Sample → K := fun k => (q.val : K) ^ (zv k)
  have hqsc : Op.qScalar (K := K) n q d = germ j xv := by
    unfold Op.qScalar; rw [hz]
    rw [show std q.val = germ j (fun _ => q.val) from (germ_const j q.val).symm]
    change hyMap₂ (fun (p : ℕ) (z : ℤ) => (p : K) ^ z) (germ j (fun _ => q.val)) (germ j zv) = _
    rw [hyMap₂_germ]
  have hm := scalar_payload_rep (S := S) (G := G) (Op.qScalar (K := K) n q d) hα hd0 hqsc hD'
  have hs : (Op.qpow (S := S) (K := K) (G := G) n q d).FiniteSupport := ⟨{1}, Set.finite_singleton 1,
    (op_supported_iff_at _ {1} hα hm).mpr (hD'.mono fun k hdk i i' g hg => by
      rw [dif_pos hdk, dToMat_mk] at hg
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq] at hg
        by_contra h1; exact hg (by rw [MonoidAlgebra.coeff_single]; simp [Ne.symm h1])
      · simp [Matrix.diagonal_apply_ne _ he] at hg)⟩
  have hi : (Op.qpow (S := S) (K := K) (G := G) n q d).Integral :=
    (op_integral_iff_at _ hα hm).mpr ((hD'.and hznn).mono fun k ⟨hdk, hzk⟩ i i' g => by
      rw [dif_pos hdk, dToMat_mk]
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq]
        by_cases hg : g = 1
        · subst hg; rw [show (MonoidAlgebra.single (1 : G) (xv k)).coeff (1 : G) = xv k from by change Finsupp.single (1 : G) (xv k) (1 : G) = xv k; exact Finsupp.single_eq_same]
          dsimp [xv]
          rw [← Int.toNat_of_nonneg hzk, zpow_natCast]
          have hqint : IsIntegral ℤ (q.val : K) := by
            have he : (q.val : K) = algebraMap ℤ K (q.val : ℤ) := by simp
            rw [he]; exact isIntegral_algebraMap
          exact hqint.pow _
        · rw [show (MonoidAlgebra.single (1 : G) (xv k)).coeff g = 0 from by
            change Finsupp.single (1 : G) (xv k) g = 0; exact Finsupp.single_eq_of_ne hg]
          exact isIntegral_zero
      · simp [Matrix.diagonal_apply_ne _ he, isIntegral_zero])
  let x : Hy ℝ := hintToReal (Op.qExponent n q d) * std (Real.log q.val)
  have hx_eq : x = germ j (fun k => (zv k : ℝ) * Real.log q.val) := by
    rw [show x = hintToReal (Op.qExponent n q d) * std (Real.log q.val) from rfl, hz,
      show std (Real.log q.val) = germ j (fun _ => Real.log q.val) from (germ_const j _).symm]
    change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j zv)) (germ j _) = _
    simp only [hyMap_germ, hyMap₂_germ]
  have hle := op_logHouse_le_of_bdd (Op.qpow (S := S) (K := K) (G := G) n q d) hα hm hx_eq
    (hznn.mono fun k hzk => mul_nonneg (by exact_mod_cast hzk) (prime_log_pos q).le)
    ((hD'.and hznn).mono fun k ⟨hdk, hzk⟩ i i' g v => by
      rw [dif_pos hdk, dToMat_mk]
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq]
        by_cases hg : g = 1
        · subst hg; rw [show (MonoidAlgebra.single (1 : G) (xv k)).coeff (1 : G) = xv k from by change Finsupp.single (1 : G) (xv k) (1 : G) = xv k; exact Finsupp.single_eq_same]
          dsimp [xv]
          have hqp : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.pos
          rw [map_zpow₀, map_natCast, norm_zpow,
            show ‖(q.val : ℂ)‖ = (q.val : ℝ) from Complex.norm_natCast q.val,
            ← Real.log_zpow, Real.exp_log (zpow_pos hqp _)]
        · rw [show (MonoidAlgebra.single (1 : G) (xv k)).coeff g = 0 from by
            change Finsupp.single (1 : G) (xv k) g = 0; exact Finsupp.single_eq_of_ne hg,
            map_zero, norm_zero]
          exact (Real.exp_pos _).le
      · simp only [Matrix.diagonal_apply_ne _ he]; change ‖v (0 : K)‖ ≤ Real.exp _; rw [map_zero, norm_zero]; exact (Real.exp_pos _).le)
  exact op_good_of_bdd hn _ hs hi (qLog_hasSt hn q d) hle

theorem op_good_rat [NumberField K] {n : Hy ℕ} [Fits S n] {A : Op S K G} (h : A.Good n) :
    Op.Rat n A :=
  ⟨1, one_ne_zero, by rw [op_scalar_one]; exact (op_good_one (Fits.large S (n := n))).1,
    by rw [op_scalar_one, one_mul]; exact h⟩

theorem op_rat_zero [NumberField K] {n : Hy ℕ} [Fits S n] : Op.Rat n (0 : Op S K G) :=
  op_good_rat (op_good_zero (Fits.large S (n := n))).1

theorem op_rat_one [NumberField K] {n : Hy ℕ} [Fits S n] : Op.Rat n (1 : Op S K G) :=
  op_good_rat (op_good_one (Fits.large S (n := n))).1

theorem op_cost_add_le [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (hA : A.Good n) (hB : B.Good n) :
    Op.cost n (A + B) ≤ max (Op.cost n A) (Op.cost n B) :=
  (op_good_add hA hB).2

theorem op_cost_mul_le [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (hA : A.Good n) (hB : B.Good n) :
    Op.cost n (A * B) ≤ Op.cost n A + Op.cost n B :=
  (op_good_mul hA hB).2

theorem op_cost_qpow [NumberField K] [Nonempty S] {n : Hy ℕ} [Fits S n]
    (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Op.cost n (Op.qpow (S := S) (K := K) (G := G) n q d) = d := by
  have hn := Fits.large S (n := n)
  obtain ⟨hg, hle⟩ := op_good_qpow (S := S) (K := K) (G := G) (n := n) q hd
  refine hle.antisymm ?_
  obtain ⟨j1, α1, _, d1, _, hα1, _, hd1, _, _, hD1, _⟩ :=
    op_stage_aux (S := S) (K := K) (G := G) 1
  obtain ⟨j2, zv0, hz0⟩ := hy_single (Op.qExponent n q d)
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  obtain ⟨rs, sv, _⟩ := exists_pay ((tok_payload s0).trans hα1)
  let j := (j1.joint j2).joint rs.stage
  let r_a : Reidx j1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r_b : Reidx j2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let r_c : Reidx (j1.joint j2) := Reidx.grow (ShelfModel.Stage.le_joint_left (j1.joint j2) rs.stage)
  let r1 : Reidx j1 := r_a.comp r_c
  let r2 : Reidx j2 := r_b.comp r_c
  let r3 : Reidx rs.stage := Reidx.grow (ShelfModel.Stage.le_joint_right (j1.joint j2) rs.stage)
  let α k := α1 (r1 k); let d0 k := d1 (r1 k); let zv k := zv0 (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have hz : Op.qExponent n q d = germ j zv := hz0.trans ((germEquiv ℤ).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hD' := ev_reidx (r := r1) hD1
  have hneS : ∀ᶠ k in base j, Nonempty (α k) := by
    have heα : ∀ᶠ k in base j, α k = α1 (rs (r3 k)) :=
      geq.mp ((g_reidx r1 α1).trans (hα1.symm.trans (hα1.trans ((g_reidx rs α1).symm.trans (g_reidx r3 _).symm))))
    exact heα.mono fun k ek => ⟨cast ek.symm (sv (r3 k))⟩
  let xv : Sample → K := fun k => (q.val : K) ^ (zv k)
  have hqsc : Op.qScalar (K := K) n q d = germ j xv := by
    unfold Op.qScalar; rw [hz]
    rw [show std q.val = germ j (fun _ => q.val) from (germ_const j q.val).symm]
    change hyMap₂ (fun (p : ℕ) (z : ℤ) => (p : K) ^ z) (germ j (fun _ => q.val)) (germ j zv) = _
    rw [hyMap₂_germ]
  have hm := scalar_payload_rep (S := S) (G := G) (Op.qScalar (K := K) n q d) hα hd0 hqsc hD'
  have hbd := op_bdd_logHouse_at (Op.qpow (S := S) (K := K) (G := G) n q d) hα hm (op_hfin_at j α hα) hg.supp
  let x : Hy ℝ := hintToReal (Op.qExponent n q d) * std (Real.log q.val)
  have hx_eq : x = germ j (fun k => (zv k : ℝ) * Real.log q.val) := by
    rw [show x = hintToReal (Op.qExponent n q d) * std (Real.log q.val) from rfl, hz,
      show std (Real.log q.val) = germ j (fun _ => Real.log q.val) from (germ_const j _).symm]
    change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j zv)) (germ j _) = _
    simp only [hyMap_germ, hyMap₂_germ]
  have hge : x ≤ (Op.qpow (S := S) (K := K) (G := G) n q d).logHouse := by
    rw [hx_eq, show Op.qpow n q d = Op.scalar (Op.qScalar n q d) from rfl, op_logHouse_eq_at _ hα hm]
    exact (hyPred₂_iff (· ≤ ·)).mpr ((hD'.and (hneS.and hbd)).mono fun k ⟨hdk, ⟨i⟩, hbk⟩ => by
      obtain ⟨v⟩ : Nonempty (Arch K) := inferInstance
      have hb := hbk i i 1 v
      rw [dif_pos hdk, dToMat_mk] at hb ⊢
      letI := cast hdk (d0 k).val
      simp only [Matrix.diagonal_apply_eq] at hb
      rw [show (MonoidAlgebra.single (1 : G) (xv k)).coeff (1 : G) = xv k from by
        change Finsupp.single (1 : G) (xv k) (1 : G) = xv k; exact Finsupp.single_eq_same] at hb
      dsimp [xv] at hb
      have hqp : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.pos
      rw [map_zpow₀, map_natCast, norm_zpow,
        show ‖(q.val : ℂ)‖ = (q.val : ℝ) from Complex.norm_natCast q.val] at hb
      calc (zv k : ℝ) * Real.log (q.val : ℝ)
          = Real.log ((q.val : ℝ) ^ zv k) := (Real.log_zpow (q.val : ℝ) (zv k)).symm
        _ ≤ _ := (Real.log_le_iff_le_exp (zpow_pos hqp _)).mpr hb)
  exact sts_le_of_hasSt (qLog_hasSt hn q d) (op_good_hasSt hn hg)
    (div_le_div_of_nonneg_right hge (cast_pos_of_fits hn).le)

end OpLemmas

section ScriptAndWC

variable {D : Script}

theorem script_pow_ne_zero (D : Script) (q : Nat.Primes) (d : ℝ) :
    scriptPow D q d ≠ 0 := by
  apply op_scalar_ne_zero
  unfold Op.qScalar
  obtain ⟨j, zv, hz⟩ := hy_single (Op.qExponent D.n q d)
  intro h
  have : ∀ᶠ k in base j, (q.val : D.K) ^ (zv k) = 0 := by
    have := congrArg (germEquiv D.K) h
    rw [hz] at this
    rw [show std q.val = germ j (fun _ => q.val) from (germ_const j q.val).symm,
      show (0 : Hy D.K) = germ j (fun _ => (0 : D.K)) from (germ_const j 0).symm] at this
    have : germ j (fun k => (q.val : D.K) ^ (zv k)) = germ j (fun _ => (0 : D.K)) := by
      rw [← hyMap₂_germ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) j (fun _ => q.val) zv]
      exact (germEquiv D.K).injective this
    rw [germ_eq] at this
    exact this
  obtain ⟨k, hk⟩ := this.exists
  exact zpow_ne_zero _ (by exact_mod_cast q.property.ne_zero) hk

theorem script_pow_zero (D : Script) (q : Nat.Primes) : scriptPow D q 0 = 1 := by
  unfold scriptPow Op.qpow Op.qScalar
  rw [map_zero]
  have h1 : hyMap₂ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) (std q.val) (0 : Hy ℤ) = (1 : Hy D.K) := by
    rw [show std q.val = germ ShelfModel.Stage.first (fun _ => q.val) from (germ_const _ _).symm,
      show (0 : Hy ℤ) = germ ShelfModel.Stage.first (fun _ => (0 : ℤ)) from (germ_const ShelfModel.Stage.first (0 : ℤ)).symm,
      show (1 : Hy D.K) = germ ShelfModel.Stage.first (fun _ => (1 : D.K)) from (germ_const _ _).symm,
      hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => zpow_zero _
  rw [h1, op_scalar_one]

theorem script_pow_add (D : Script) (q : Nat.Primes) (d e : ℝ) :
    scriptPow D q (d + e) = scriptPow D q d * scriptPow D q e := by
  unfold scriptPow Op.qpow Op.qScalar
  rw [map_add, ← op_scalar_mul]
  congr 1
  obtain ⟨j, a, b, ha, hb⟩ := hy_pair (Op.qExponent D.n q d) (Op.qExponent D.n q e)
  rw [ha, hb, show std q.val = germ j (fun _ => q.val) from (germ_const j q.val).symm]
  change hyMap₂ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) (germ j (fun _ => q.val))
      (hyMap₂ (· + ·) (germ j a) (germ j b)) =
    hyMap₂ (· * ·)
      (hyMap₂ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) (germ j (fun _ => q.val)) (germ j a))
      (hyMap₂ (fun (p : ℕ) (k : ℤ) => (p : D.K) ^ k) (germ j (fun _ => q.val)) (germ j b))
  simp only [hyMap₂_germ, germ_eq]
  exact Eventually.of_forall fun _ => zpow_add₀ (by exact_mod_cast q.property.ne_zero) _ _

theorem script_scalar_pow (D : Script) (q : Nat.Primes) (d : ℝ) :
    OpScalar (scriptPow D q d) := ⟨_, rfl⟩

theorem script_scalar_one (D : Script) : OpScalar (1 : D.R) := ⟨1, op_scalar_one.symm⟩

theorem script_scalar_mul {f g : D.R} (hf : OpScalar f) (hg : OpScalar g) :
    OpScalar (f * g) := by
  obtain ⟨x, rfl⟩ := hf; obtain ⟨y, rfl⟩ := hg
  exact ⟨x * y, (op_scalar_mul x y).symm⟩

theorem script_scalar_commute {f : D.R} (hf : OpScalar f) (g : D.R) : Commute f g := by
  obtain ⟨x, rfl⟩ := hf; exact op_scalar_commute x g

theorem script_inverse_scalar (D : Script) {f : D.R}
    (hf : Op.Rat D.n f) (hsc : OpScalar f) (hne : f ≠ 0) :
    ∃ g : D.R, Op.Rat D.n g ∧ OpScalar g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨y, rfl⟩ := hsc
  have hy : y ≠ 0 := by rintro rfl; exact hne op_scalar_zero
  obtain ⟨x, hx, hgx, hgxy⟩ := hf
  refine ⟨Op.scalar y⁻¹, ?_, ⟨y⁻¹, rfl⟩, ?_, ?_⟩
  · refine ⟨x * y, mul_ne_zero hx hy, by rwa [op_scalar_mul], ?_⟩
    have : x * y * y⁻¹ = x := by rw [mul_assoc, mul_inv_cancel₀ hy, mul_one]
    rw [← op_scalar_mul, this]; exact hgx
  · rw [← op_scalar_mul, inv_mul_cancel₀ hy, op_scalar_one]
  · rw [← op_scalar_mul, mul_inv_cancel₀ hy, op_scalar_one]

theorem script_rat_pow (D : Script) (q : Nat.Primes) (d : ℝ) :
    Op.Rat D.n (scriptPow D q d) := by
  rcases le_total 0 d with hd | hd
  · exact op_good_rat (op_good_qpow q hd).1
  · have hgood := (op_good_qpow (S := D.S) (K := D.K) (G := Gate) (n := D.n) q (neg_nonneg.mpr hd)).1
    exact ⟨Op.qScalar D.n q (-d), by
      intro hz; exact script_pow_ne_zero D q (-d) (by unfold scriptPow Op.qpow; rw [hz, op_scalar_zero]),
      hgood, by
        have e : scriptPow D q (-d) * scriptPow D q d = 1 := by
          rw [← script_pow_add, neg_add_cancel, script_pow_zero]
        change (scriptPow D q (-d) * scriptPow D q d).Good D.n
        rw [e]; exact (op_good_one (Fits.large D.S (n := D.n))).1⟩

theorem script_wc_one {w w' : ℝ} (h : w ≤ w') : w + Op.cost D.n (1 : D.R) ≤ w' := by
  rw [(op_good_one (Fits.large D.S (n := D.n))).2, add_zero]; exact h

theorem script_wc_pow (q : Nat.Primes) {d w w' : ℝ} (hd : 0 ≤ d) (h : w + d ≤ w') :
    w + Op.cost D.n (scriptPow D q d) ≤ w' := by
  rwa [scriptPow, op_cost_qpow (n := D.n) q hd]

theorem script_wc_mul {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g) {u v w : ℝ}
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    u + Op.cost D.n (f * g) ≤ w := by linarith [op_cost_mul_le hf hg]

theorem script_wc_add {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g) {u v : ℝ}
    (h : u + Op.cost D.n f ≤ v) (k : u + Op.cost D.n g ≤ v) :
    u + Op.cost D.n (f + g) ≤ v := by
  have hm : max (Op.cost D.n f) (Op.cost D.n g) ≤ v - u := max_le (by linarith) (by linarith)
  linarith [op_cost_add_le hf hg]

theorem scriptBopRat_lift {f : D.R} (hf : Op.Rat D.n f) : scriptBopRat D (scriptLift D f) :=
  fun _ => hf

theorem baction_vert_one {C : ShaAvImpossibleV1.Stage} {V : C.Obj} (P : BAction D V) :
    P.vert 1 = ShaAvImpossibleV1.Stage.Obj.id V := P.act_one

theorem baction_vert_add {C : ShaAvImpossibleV1.Stage} {V : C.Obj} (P : BAction D V) {f g : D.R}
    (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    P.vert (f + g) = P.vert f + P.vert g :=
  P.act_add (scriptBopRat_lift hf) (scriptBopRat_lift hg)

theorem baction_vert_mul {C : ShaAvImpossibleV1.Stage} {V : C.Obj} (P : BAction D V) {f g : D.R}
    (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    P.vert (f * g) = (P.vert f).comp (P.vert g) :=
  P.act_mul (scriptBopRat_lift hf) (scriptBopRat_lift hg)

theorem baction_vert_pow_bijective {C : ShaAvImpossibleV1.Stage} {V : C.Obj} (P : BAction D V)
    (q : Nat.Primes) (d : ℝ) : Function.Bijective (P.vert (scriptPow D q d)) := by
  have h1 : (P.vert (scriptPow D q (-d))).comp (P.vert (scriptPow D q d)) = V.id := by
    rw [← baction_vert_mul P (script_rat_pow D q (-d)) (script_rat_pow D q d),
      ← script_pow_add, neg_add_cancel, script_pow_zero, baction_vert_one]
  have h2 : (P.vert (scriptPow D q d)).comp (P.vert (scriptPow D q (-d))) = V.id := by
    rw [← baction_vert_mul P (script_rat_pow D q d) (script_rat_pow D q (-d)),
      ← script_pow_add, add_neg_cancel, script_pow_zero, baction_vert_one]
  exact ⟨fun a b h => by
      have := congrArg (P.vert (scriptPow D q (-d))) h
      change ((P.vert _).comp (P.vert _)) a = ((P.vert _).comp (P.vert _)) b at this
      rw [h1] at this; exact this,
    fun y => ⟨P.vert (scriptPow D q (-d)) y, by
      change ((P.vert _).comp (P.vert _)) y = y; rw [h2]; rfl⟩⟩

/-! ## WC Neutral / Semistable Helpers (from Bundle.WC.{Rebate, Neutral, NeutralLattice}) -/

section WCHelpers
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

theorem wc_deg_le_split (A B : W.Bundle) (Z : (ShaAvImpossibleV1.Stage.Obj.prod A.obj B.obj).Cut) :
    (A.prod B).deg Z ≤
      A.deg ((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z) +
      B.deg ((ShaAvImpossibleV1.Stage.Obj.snd A.obj B.obj).map Z) := by
  have e : Z ⊓ (ShaAvImpossibleV1.Stage.Obj.snd A.obj B.obj).comap ⊥ =
      ((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z).prod ⊥ := by
    apply ShaAvImpossibleV1.Stage.Obj.Cut.ext; rintro ⟨x, y⟩
    constructor
    · rintro ⟨h, hy⟩
      have hy0 : y = 0 := hy
      subst hy0; exact ⟨h, rfl⟩
    · rintro ⟨h, hy⟩
      have hy0 : y = 0 := hy
      subst hy0; exact ⟨h, rfl⟩
  have hreb := WC.Bundle.Fee.rebate (WC.Bundle.integral_snd A B) Z ⊥ ∅ (fun _ => 0)
    (fun _ hv => (Finset.notMem_empty _ hv).elim)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero, WC.Bundle.deg_bot,
    sup_bot_eq] at hreb
  have hreb' : (A.prod B).deg Z ≤ (A.prod B).deg (((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z).prod ⊥) + B.deg ((ShaAvImpossibleV1.Stage.Obj.snd A.obj B.obj).map Z) := e ▸ hreb
  have hdp : (A.prod B).deg (((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z).prod ⊥) =
      A.deg ((ShaAvImpossibleV1.Stage.Obj.inl A.obj B.obj).comap Z) + B.deg ⊥ :=
    WC.Bundle.deg_prod A B _ _
  rw [hdp, WC.Bundle.deg_bot, add_zero] at hreb'
  exact hreb'

theorem wc_semistable_prod {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable) :
    (A.prod B).Semistable where
  top := by
    rw [WC.Bundle.Neutral, show (⊤ : (A.prod B).obj.Cut) = ShaAvImpossibleV1.Stage.Obj.Cut.prod ⊤ ⊤ from (ShaAvImpossibleV1.Stage.Obj.Cut.prod_top_top (X := A.obj) (Y := B.obj)).symm]
    exact (WC.Bundle.deg_prod A B ⊤ ⊤).trans (by rw [ha.top, hb.top, add_zero])
  le Z := (wc_deg_le_split A B Z).trans
    ((add_le_add (ha.le _) (hb.le _)).trans (add_zero _).le)

theorem wc_neutral_grade {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : ShaAvImpossibleV1.Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Neutral X) (hy : B.Neutral Y) :
    A.Neutral (X ⊓ f.comap Y) ∧ B.Neutral (f.map X ⊔ Y) := by
  have t := WC.Bundle.Fee.rebate hf X Y ∅ (fun _ => 0) (fun _ hv => (Finset.notMem_empty _ hv).elim)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero] at t
  rw [hx, hy, add_zero] at t
  exact ⟨le_antisymm (ha.le _) (t.trans (add_le_of_nonpos_right (hb.le _))),
         le_antisymm (hb.le _) (t.trans (add_le_of_nonpos_left (ha.le _)))⟩

theorem wc_neutral_map {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : ShaAvImpossibleV1.Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {X : A.obj.Cut} (hx : A.Neutral X) : B.Neutral (f.map X) := by
  have := (wc_neutral_grade ha hb hf hx (WC.Bundle.deg_bot B)).2
  rwa [sup_bot_eq] at this

theorem wc_neutral_comap {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : ShaAvImpossibleV1.Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {Y : B.obj.Cut} (hy : B.Neutral Y) : A.Neutral (f.comap Y) := by
  have := (wc_neutral_grade ha hb hf ha.top hy).1
  rwa [top_inf_eq] at this

theorem wc_neutral_inf {A : W.Bundle} (ha : A.Semistable) {X Y : A.obj.Cut}
    (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊓ Y) :=
  (wc_neutral_grade ha ha (WC.Bundle.integral_id A) hx hy).1

theorem wc_neutral_sup {A : W.Bundle} (ha : A.Semistable) {X Y : A.obj.Cut}
    (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊔ Y) := by
  have := (wc_neutral_grade ha ha (WC.Bundle.integral_id A) hx hy).2
  have hid : A.obj.id.map X = X := by
    apply ShaAvImpossibleV1.Stage.Obj.Cut.ext; intro x
    rw [ShaAvImpossibleV1.Stage.Obj.Hom.mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  rwa [hid] at this

theorem wc_isClosed_neutral {A : W.Bundle} (ha : A.Semistable) :
    IsClosed {X : A.obj.Cut | A.Neutral X} := by
  have e : {X | A.Neutral X} = {X | (0 : WithBot ℝ) ≤ A.deg X} :=
    Set.ext fun X => ⟨fun hx => le_of_eq hx.symm, le_antisymm (ha.le X)⟩
  rw [e]
  exact WC.Bundle.usc A 0

theorem wc_mass_prod (A B : W.Bundle) : (A.prod B).mass = A.mass + B.mass := by
  have gA := WC.Bundle.good_top A
  have gB := WC.Bundle.good_top B
  have hdeg : (A.prod B).deg ⊤ = ↑(A.mass + B.mass) := by
    have hpt : (⊤ : (A.prod B).obj.Cut) = ShaAvImpossibleV1.Stage.Obj.Cut.prod ⊤ ⊤ :=
      (ShaAvImpossibleV1.Stage.Obj.Cut.prod_top_top (X := A.obj) (Y := B.obj)).symm
    rw [hpt]
    have hdp : (A.prod B).deg (ShaAvImpossibleV1.Stage.Obj.Cut.prod ⊤ ⊤) = A.deg ⊤ + B.deg ⊤ :=
      WC.Bundle.deg_prod A B ⊤ ⊤
    exact hdp.trans (by rw [gA.price, gB.price, ← WithBot.coe_add]; rfl)
  exact WC.Bundle.price_eq (A.prod B) hdeg

theorem wc_fee_integral_inverse {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : ShaAvImpossibleV1.Stage.Obj.Hom A.obj B.obj} {g : ShaAvImpossibleV1.Stage.Obj.Hom B.obj A.obj}
    (hf : A.Integral B f) (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) :
    B.Integral A g := by
  let sw : ShaAvImpossibleV1.Stage.Obj.Hom (ShaAvImpossibleV1.Stage.Obj.prod A.obj B.obj) (ShaAvImpossibleV1.Stage.Obj.prod B.obj A.obj) :=
    (ShaAvImpossibleV1.Stage.Obj.inl B.obj A.obj).comp (ShaAvImpossibleV1.Stage.Obj.snd A.obj B.obj) +
    (ShaAvImpossibleV1.Stage.Obj.inr B.obj A.obj).comp (ShaAvImpossibleV1.Stage.Obj.fst A.obj B.obj)
  have hsw : (A.prod B).Integral (B.prod A) sw := by
    have h1 := WC.Bundle.Fee.comp (WC.Bundle.integral_inl B A) (WC.Bundle.integral_snd A B)
    have h2 := WC.Bundle.Fee.comp (WC.Bundle.integral_inr B A) (WC.Bundle.integral_fst A B)
    have h12 := WC.Bundle.Fee.add h1 h2
    change (A.prod B).deg ⊤ ≤ ((A.prod B).prod (B.prod A)).deg sw.graph + ↑(0 : ℝ)
    change (A.prod B).deg ⊤ ≤ ((A.prod B).prod (B.prod A)).deg sw.graph + ↑(0 + 0 + (0 + 0) : ℝ) at h12
    simpa only [add_zero] using h12
  have hfg : (A.prod B).Neutral f.graph := by
    refine le_antisymm ((wc_semistable_prod ha hb).le _) ?_
    rw [← ha.top]
    simpa only [WC.Bundle.Fee, WithBot.coe_zero, add_zero] using hf
  have hmap : sw.map f.graph = g.graph := by
    apply ShaAvImpossibleV1.Stage.Obj.Cut.ext; rintro ⟨y, x⟩
    rw [ShaAvImpossibleV1.Stage.Obj.Hom.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      have h1 : f a = b := hab
      have hsw_ab : sw (a, b) = (b, a) := Prod.ext (add_zero b) (zero_add a)
      have he : (b, a) = (y, x) := hsw_ab.symm.trans heq
      have hby : b = y := congrArg Prod.fst he
      have hax : a = x := congrArg Prod.snd he
      rw [← hax, ← hby]; change g b = a; rw [← h1, hl a]
    · intro hg
      have h1 : g y = x := hg
      refine ⟨(x, y), ?_, Prod.ext (add_zero y) (zero_add x)⟩
      change f x = y; rw [← h1, hr y]
  have hg : (B.prod A).Neutral g.graph := by
    rw [← hmap]
    exact wc_neutral_map (wc_semistable_prod ha hb) (wc_semistable_prod hb ha) hsw hfg
  show B.deg ⊤ ≤ (B.prod A).deg g.graph + ↑(0 : ℝ)
  rw [hb.top, hg, WithBot.coe_zero, add_zero]

end WCHelpers

end ScriptAndWC

end Conjectures.Bsd.ShaAvTapeP457Saturation
