import Conjectures.Bsd.ShaAvTapeP457SolProfHn.OpBase

/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure-Mathlib op_rat_mul and op_radix split out from OpBase.lean so every file stays < 125 KiB.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1 (Arch FinEmb)

section OpRadixHelpers

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

private theorem germEquiv_germ (j : ShelfModel.Stage) {α : Type} (x : Sample → α) :
    germEquiv α (germ j x) = g j x :=
  (germEquiv α).apply_symm_apply _


private theorem hy_single {α : Type} (a : Hy α) :
    ∃ (j : ShelfModel.Stage) (x : Sample → α), a = germ j x := by
  obtain ⟨j, x, hx⟩ := g_surj α (germEquiv α a)
  exact ⟨j, x, (germEquiv α).injective (by rw [germEquiv_germ, hx])⟩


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


open Classical in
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
  have hmul : payload (A * B) = d :=
    congrArg Subtype.val ((opObj S K G).store.apply_symm_apply ⟨d, hd⟩)
  rw [hmul]; dsimp only [d, hidx]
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


open Classical in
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


open Classical in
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


end OpRadixHelpers

section RadixAndRatMul

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

open NumberField

theorem op_rat_mul [NumberField K] {n : Hy ℕ} [Fits S n] {A B : Op S K G}
    (hA : Op.Rat n A) (hB : Op.Rat n B) : Op.Rat n (A * B) := by
  obtain ⟨x, hx, hgx, hgxA⟩ := hA
  obtain ⟨y, hy, hgy, hgyB⟩ := hB
  refine ⟨x * y, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [op_scalar_mul]; exact (op_good_mul hgx hgy).1
  · rw [op_scalar_mul]
    have hcomm : Op.scalar (S := S) (G := G) y * A = A * Op.scalar (S := S) (G := G) y :=
      (op_scalar_commute y A).eq
    have heq : Op.scalar (S := S) (G := G) x * Op.scalar (S := S) (G := G) y * (A * B) =
        (Op.scalar (S := S) (G := G) x * A) * (Op.scalar (S := S) (G := G) y * B) := by
      rw [mul_assoc, ← mul_assoc (Op.scalar (S := S) (G := G) y) A B, hcomm,
        mul_assoc A (Op.scalar (S := S) (G := G) y) B, ← mul_assoc]
    rw [heq]; exact (op_good_mul hgxA hgyB).1

private theorem radix_split_ring_elem [NumberField K] (m : ℕ) (hm : 1 ≤ m) (x : K) :
    let ω := NumberField.RingOfIntegers.basis K
    let b := NumberField.integralBasis K
    let C : ℝ := 1 + ∑ i, ∑ v : Arch K, ‖v (b i)‖
    ∃ a c : K,
      (x = 0 → a = 0 ∧ c = 0) ∧
      (IsIntegral ℤ x →
        x = a + (m : K) * c ∧
        IsIntegral ℤ a ∧
        IsIntegral ℤ c ∧
        (∀ v : Arch K, ‖v a‖ ≤ (m : ℝ) * C) ∧
        (∀ (B : ℝ) (v : Arch K), ‖v x‖ ≤ B → ‖v c‖ ≤ B / (m : ℝ) + C)) := by
  classical
  let ω := NumberField.RingOfIntegers.basis K
  let b := NumberField.integralBasis K
  let C : ℝ := 1 + ∑ i, ∑ v : Arch K, ‖v (b i)‖
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hC_pos : 0 < C := by
    refine add_pos_of_pos_of_nonneg zero_lt_one ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : IsIntegral ℤ x
  · let xo : NumberField.RingOfIntegers K := ⟨x, hx⟩
    let r := ω.repr xo
    let a : K := ∑ i, ((r i % (m : ℤ) : ℤ) : K) * b i
    let c : K := ∑ i, ((r i / (m : ℤ) : ℤ) : K) * b i
    refine ⟨a, c, ?_, fun _ => ?_⟩
    · intro hx0
      have hxo : xo = 0 := Subtype.ext hx0
      have hr : r = 0 := by simp [r, hxo]
      exact ⟨by simp [a, hr], by simp [c, hr]⟩
    · have hrepr : x = ∑ i, ((r i : ℤ) : K) * b i := by
        have h1 : xo = ∑ i, r i • ω i := (ω.sum_repr xo).symm
        have h2 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h1
        have h2' : (xo : K) = ∑ i, ((r i : ℤ) : K) * b i := by
          change (algebraMap (NumberField.RingOfIntegers K) K) xo = _
          rw [h2, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul, zsmul_eq_mul, NumberField.integralBasis_apply]
        exact h2'
      have hdecomp : x = a + (m : K) * c := by
        rw [hrepr, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd : r i % (m : ℤ) + (m : ℤ) * (r i / (m : ℤ)) = r i := by
          have := Int.mul_ediv_add_emod (r i) (m : ℤ); linarith
        have hdk : ((r i : ℤ) : K) = ((r i % (m : ℤ) : ℤ) : K) + (m : K) * ((r i / (m : ℤ) : ℤ) : K) := by
          have := congrArg (fun z : ℤ => (z : K)) hd.symm
          simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using this
        rw [hdk]; ring
      have hb_int (i) : IsIntegral ℤ (b i) := by
        rw [show b i = (ω i : K) from NumberField.integralBasis_apply K i]
        exact (show IsIntegral ℤ ((ω i : NumberField.RingOfIntegers K) : K) from (ω i).2)
      have ha_int : IsIntegral ℤ a := by
        refine IsIntegral.sum _ fun i _ => ?_
        refine IsIntegral.mul ?_ (hb_int i)
        rw [show ((r i % (m : ℤ) : ℤ) : K) = algebraMap ℤ K (r i % (m : ℤ)) from rfl]
        exact isIntegral_algebraMap
      have hc_int : IsIntegral ℤ c := by
        refine IsIntegral.sum _ fun i _ => ?_
        refine IsIntegral.mul ?_ (hb_int i)
        rw [show ((r i / (m : ℤ) : ℤ) : K) = algebraMap ℤ K (r i / (m : ℤ)) from rfl]
        exact isIntegral_algebraMap
      have ha_bdd : ∀ v : Arch K, ‖v a‖ ≤ (m : ℝ) * C := by
        intro v
        dsimp only [a]
        rw [map_sum]
        calc ‖∑ i, v (((r i % (m : ℤ) : ℤ) : K) * b i)‖
            ≤ ∑ i, ‖v (((r i % (m : ℤ) : ℤ) : K) * b i)‖ := norm_sum_le _ _
          _ = ∑ i, |(((r i % (m : ℤ) : ℤ) : ℝ))| * ‖v (b i)‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
          _ ≤ ∑ i, (m : ℝ) * ‖v (b i)‖ := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have h0 : (0 : ℝ) ≤ ((r i % (m : ℤ) : ℤ) : ℝ) := by
                exact_mod_cast Int.emod_nonneg (r i) hm_pos.ne'
              have h1 : ((r i % (m : ℤ) : ℤ) : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (Int.emod_lt_of_pos (r i) hm_pos).le
              rw [abs_of_nonneg h0]; exact h1
          _ = (m : ℝ) * ∑ i, ‖v (b i)‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ (m : ℝ) * ∑ i, ∑ w : Arch K, ‖w (b i)‖ :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ =>
                  Finset.single_le_sum (fun w _ => norm_nonneg (w (b i))) (Finset.mem_univ v))
                hm_rpos.le
          _ ≤ (m : ℝ) * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hm_rpos.le
      have hc_bdd : ∀ (B : ℝ) (v : Arch K), ‖v x‖ ≤ B → ‖v c‖ ≤ B / (m : ℝ) + C := by
        intro B v hxv
        have hmc : (m : K) * c = x - a := by linear_combination -hdecomp
        have h1 : (m : ℝ) * ‖v c‖ ≤ B + (m : ℝ) * C := by
          have := congrArg (fun z : K => ‖v z‖) hmc
          rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast] at this
          rw [this, map_sub]
          exact (norm_sub_le _ _).trans (add_le_add hxv (ha_bdd v))
        rw [div_add' _ _ _ hm_rpos.ne', le_div_iff₀ hm_rpos]
        linarith
      exact ⟨hdecomp, ha_int, hc_int, ha_bdd, hc_bdd⟩
  · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun h => (hx h).elim⟩

private theorem op_radix_at [NumberField K] {n : Hy ℕ} [Fits S n]
    {f : Op S K G} (hf : f.Good n) (p : Nat.Primes) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost n f ≤ d + e) :
    ∃ a b : Op S K G, f = a + Op.qpow (S := S) (K := K) (G := G) n p d * b ∧
      a.Good n ∧ b.Good n ∧ Op.cost n a ≤ d ∧ Op.cost n b ≤ e ∧
      (f.Pure → a.Pure) ∧ (f.Pure → b.Pure) := by
  classical
  have hn := Fits.large S (n := n)
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, f, ?_, (op_good_zero hn).1, hf, (op_good_zero hn).2.le, by linarith,
      fun _ => by
        obtain ⟨j0, α0, _, _, _, hα0, _, _, _, _, _, _⟩ := op_stage_aux (S := S) (K := K) (G := G) 0
        exact (op_supported_iff_at 0 {1} hα0 (payload_op_zero hα0)).mpr
          (Eventually.of_forall fun _ _ _ _ hg => by simp [dToMat_mk] at hg),
      id⟩
    have hq0 : Op.qpow (S := S) (K := K) (G := G) n p 0 = 1 := by
      have : Op.qExponent n p 0 = 0 := map_zero _
      unfold Op.qpow Op.qScalar; rw [this]
      rw [show hyMap₂ (fun (q : ℕ) (k : ℤ) => (q : K) ^ k) (std p.val) (0 : Hy ℤ) = 1 from by
        rw [show std p.val = germ .first (fun _ => p.val) from (germ_const .first _).symm,
          show (0 : Hy ℤ) = germ .first (fun _ => (0 : ℤ)) from (germ_const .first _).symm,
          show (1 : Hy K) = germ .first (fun _ => (1 : K)) from (germ_const .first _).symm,
          hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun _ => zpow_zero (p.val : K))]
      exact op_scalar_one
    rw [hq0, zero_add, one_mul]
  obtain ⟨j1, α1, f1, d1, m1, hα1, hf1, hd1, hm1, hF1, hD1, _⟩ :=
    op_stage_aux (S := S) (K := K) (G := G) f
  obtain ⟨j2, zv0, hz0⟩ := hy_single (Op.qExponent n p d)
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  let α k := α1 (r1 k); let f0 k := f1 (r1 k); let d0 k := d1 (r1 k)
  let mv k := m1 (r1 k); let zv k := zv0 (r2 k)
  have hα : S.token = g j α := hα1.trans (g_reidx r1 α1).symm
  have hf0 : payload (inferInstance : HIdx S).idxFin = g j f0 := hf1.trans (g_reidx r1 f1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j d0 := hd1.trans (g_reidx r1 d1).symm
  have hmv : payload f = g j mv := hm1.trans (g_reidx r1 m1).symm
  have hz : Op.qExponent n p d = germ j zv :=
    hz0.trans ((germEquiv ℤ).injective (by rw [germEquiv_germ, germEquiv_germ]; exact (g_reidx r2 _).symm))
  have hF' := ev_reidx (r := r1) hF1
  have hD' := ev_reidx (r := r1) hD1
  have hznn : ∀ᶠ k in base j, (0 : ℤ) ≤ zv k := by
    have := qExponent_nonneg hn p hd
    rw [hz, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const j 0).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  let mvN : Sample → ℕ := fun k => p.val ^ (zv k).toNat
  have hmvN_ge1 : ∀ k, 1 ≤ mvN k := fun k => Nat.one_le_pow _ _ p.property.pos
  have hsplit := fun k x => radix_split_ring_elem (K := K) (mvN k) (hmvN_ge1 k) x
  let spA (k : Sample) (x : K) : K := (hsplit k x).choose
  let spB (k : Sample) (x : K) : K := (hsplit k x).choose_spec.choose
  have hsp0 (k : Sample) : spA k 0 = 0 ∧ spB k 0 = 0 := (hsplit k 0).choose_spec.choose_spec.1 rfl
  have hsp_int (k : Sample) (x : K) (hx : IsIntegral ℤ x) :=
    (hsplit k x).choose_spec.choose_spec.2 hx
  let aMat (k : Sample) : Matrix (α k) (α k) (MonoidAlgebra K G) :=
    fun i i' => MonoidAlgebra.ofCoeff (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff.mapRange (spA k) (hsp0 k).1)
  let bMat (k : Sample) : Matrix (α k) (α k) (MonoidAlgebra K G) :=
    fun i i' => MonoidAlgebra.ofCoeff (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff.mapRange (spB k) (hsp0 k).2)
  let dA : GermKit.G D.{0} := g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G), aMat k⟩)
  let dB : GermKit.G D.{0} := g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G), bMat k⟩)
  have hdA : tok dA = (opObj S K G).token := by dsimp [dA]; rw [opObj, hmat_tok S (MonoidAlgebra K G), hα]; rfl
  have hdB : tok dB = (opObj S K G).token := by dsimp [dB]; rw [opObj, hmat_tok S (MonoidAlgebra K G), hα]; rfl
  let A : Op S K G := fromPayload (opObj S K G) dA hdA
  let B : Op S K G := fromPayload (opObj S K G) dB hdB
  have hpA : payload A = g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G), aMat k⟩) := payload_fromPayload dA hdA
  have hpB : payload B = g j (fun k => ⟨Matrix (α k) (α k) (MonoidAlgebra K G), bMat k⟩) := payload_fromPayload dB hdB
  have hqsc : Op.qScalar (K := K) n p d = germ j (fun k => (p.val : K) ^ (zv k)) := by
    unfold Op.qScalar; rw [hz]
    rw [show std p.val = germ j (fun _ => p.val) from (germ_const j p.val).symm]
    change hyMap₂ (fun (q : ℕ) (z : ℤ) => (q : K) ^ z) (germ j (fun _ => p.val)) (germ j zv) = _
    rw [hyMap₂_germ]
  have hpQ := scalar_payload_rep (S := S) (G := G) (Op.qScalar (K := K) n p d) hα hd0 hqsc hD'
  have hpQB := payload_op_mul (Op.qpow (S := S) (K := K) (G := G) n p d) B hα hf0 hd0 hpQ hpB
  have hpRHS := payload_op_add A (Op.qpow (S := S) (K := K) (G := G) n p d * B) hα hpA hpQB
  have hf_int := (op_integral_iff_at f hα hmv).mp hf.integral
  have heq : f = A + Op.qpow (S := S) (K := K) (G := G) n p d * B := by
    apply (opObj S K G).store.injective; apply Subtype.ext
    change payload f = payload (A + Op.qpow (S := S) (K := K) (G := G) n p d * B)
    rw [hmv, hpRHS]; apply geq.mpr
    have hmv_ty : ∀ᶠ k in base j, (mv k).type = Matrix (α k) (α k) (MonoidAlgebra K G) := by
      have := (tok_payload f).trans (by rw [opObj, hmat_tok S (MonoidAlgebra K G), hα])
      rw [hmv] at this; exact geq.mp this
    filter_upwards [hF', hD', hznn, hf_int, hmv_ty] with k hfk hdk hzk hix hty
    rcases hmkeq : mv k with ⟨T, val⟩
    simp only [hmkeq] at hty hix
    subst hty
    have hmat_eq : val =
        aMat k + dToMat (α k) (MonoidAlgebra K G)
          (if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
            letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
            ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
              dToMat (α k) (MonoidAlgebra K G)
                (if hd : (d0 k).type = DecidableEq (α k) then
                  letI := cast hd (d0 k).val
                  ⟨Matrix (α k) (α k) (MonoidAlgebra K G), Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : G) ((p.val : K) ^ zv k))⟩
                else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) * bMat k⟩
          else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
      rw [dite_eq_left ⟨hfk, hdk⟩, dite_eq_left hdk, dToMat_mk, dToMat_mk]
      letI := cast hfk (f0 k).val; letI := cast hdk (d0 k).val
      have hpow : (p.val : K) ^ zv k = (mvN k : K) := by
        calc (p.val : K) ^ zv k = (p.val : K) ^ ((zv k).toNat : ℤ) := by rw [Int.toNat_of_nonneg hzk]
          _ = (p.val : K) ^ (zv k).toNat := zpow_natCast _ _
          _ = (mvN k : K) := by dsimp [mvN]; rw [Nat.cast_pow]
      apply Matrix.ext; intro i i'
      rw [Matrix.add_apply, Matrix.diagonal_mul]
      apply MonoidAlgebra.coeff_inj.mp
      apply Finsupp.ext; intro g
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single_mul_apply,
        inv_one, one_mul, hpow]
      dsimp only [aMat, bMat]
      rw [MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_ofCoeff,
        Finsupp.mapRange_apply, Finsupp.mapRange_apply, hmkeq, dToMat_mk]
      exact (hsp_int k _ (by simpa [hmkeq, dToMat_mk] using hix i i' g)).1
    have hRHS_eq : dToMat (α k) (MonoidAlgebra K G) ⟨_, aMat k⟩ +
        dToMat (α k) (MonoidAlgebra K G)
          (if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
            letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
            ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
              dToMat (α k) (MonoidAlgebra K G)
                (if hd : (d0 k).type = DecidableEq (α k) then
                  letI := cast hd (d0 k).val
                  ⟨Matrix (α k) (α k) (MonoidAlgebra K G), Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : G) ((p.val : K) ^ zv k))⟩
                else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) *
                dToMat (α k) (MonoidAlgebra K G) ⟨_, bMat k⟩⟩
          else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) = val := by
      rw [dToMat_mk, dite_eq_left ⟨hfk, hdk⟩, dToMat_mk, dToMat_mk, dite_eq_left hdk, dToMat_mk]
      rw [dite_eq_left ⟨hfk, hdk⟩, dite_eq_left hdk, dToMat_mk, dToMat_mk] at hmat_eq
      exact hmat_eq.symm
    exact congrArg (fun M => (⟨Matrix (α k) (α k) (MonoidAlgebra K G), M⟩ : D.{0})) hRHS_eq.symm
  -- Support preservation
  have hsupp_imp : ∀ t : Set G, f.Supported t → A.Supported t ∧ B.Supported t := fun t ht => by
    have ht' := (op_supported_iff_at f t hα hmv).mp ht
    refine ⟨(op_supported_iff_at A t hα hpA).mpr (ht'.mono fun k hk i i' g hg => ?_),
            (op_supported_iff_at B t hα hpB).mpr (ht'.mono fun k hk i i' g hg => ?_)⟩
    · rw [dToMat_mk] at hg
      apply hk i i' g; intro hz; apply hg
      change spA k (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g) = 0
      rw [hz, (hsp0 k).1]
    · rw [dToMat_mk] at hg
      apply hk i i' g; intro hz; apply hg
      change spB k (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g) = 0
      rw [hz, (hsp0 k).2]
  obtain ⟨t0, ht0fin, ht0⟩ := hf.supp
  obtain ⟨hsuppA0, hsuppB0⟩ := hsupp_imp t0 ht0
  have hsuppA : A.FiniteSupport := ⟨t0, ht0fin, hsuppA0⟩
  have hsuppB : B.FiniteSupport := ⟨t0, ht0fin, hsuppB0⟩
  have hintA : A.Integral := (op_integral_iff_at A hα hpA).mpr (hf_int.mono fun k hk i i' g => by
    rw [dToMat_mk]; exact (hsp_int k _ (hk i i' g)).2.1)
  have hintB : B.Integral := (op_integral_iff_at B hα hpB).mpr (hf_int.mono fun k hk i i' g => by
    rw [dToMat_mk]; exact (hsp_int k _ (hk i i' g)).2.2.1)
  -- Archimedean bounds
  let bK := NumberField.integralBasis K
  let CK : ℝ := 1 + ∑ i, ∑ v : Arch K, ‖v (bK i)‖
  have hCK_ge1 : 1 ≤ CK := by
    dsimp only [CK]
    have hnn : 0 ≤ ∑ i, ∑ v : Arch K, ‖v (bK i)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hCK_pos : 0 < CK := lt_of_lt_of_le zero_lt_one hCK_ge1
  let H_f : Sample → ℝ := fun k => sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
    ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}
  have hHf_eq : f.logHouse = germ j H_f := op_logHouse_eq_at f hα hmv
  have hHf_bdd := op_bdd_logHouse_at f hα hmv (op_hfin_at j α hα) hf.supp
  let qL : Sample → ℝ := fun k => (zv k : ℝ) * Real.log p.val
  have hqL_eq : hintToReal (Op.qExponent n p d) * std (Real.log p.val) = germ j qL := by
    rw [hz, show std (Real.log p.val) = germ j (fun _ => Real.log p.val) from (germ_const j _).symm]
    change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j zv)) (germ j (fun _ => Real.log p.val)) = germ j qL
    simp only [hyMap_germ, hyMap₂_germ]
    rfl
  let xA : Hy ℝ := hintToReal (Op.qExponent n p d) * std (Real.log p.val) + std (Real.log CK)
  have hxA_eq : xA = germ j (fun k => qL k + Real.log CK) := by
    dsimp only [xA]
    rw [hqL_eq, show std (Real.log CK) = germ j (fun _ => Real.log CK) from (germ_const j _).symm]
    change hyMap₂ (· + ·) (germ j qL) (germ j (fun _ => Real.log CK)) = _
    exact hyMap₂_germ _ _ _ _
  have hleA : A.logHouse ≤ xA := op_logHouse_le_of_bdd A hα hpA hxA_eq
    (hznn.mono fun k hzk => add_nonneg (mul_nonneg (by exact_mod_cast hzk) (prime_log_pos p).le)
      (Real.log_nonneg hCK_ge1))
    ((hznn.and hf_int).mono fun k ⟨hzk, hix⟩ i i' g v => by
      rw [dToMat_mk]
      have h1 := (hsp_int k _ (hix i i' g)).2.2.2.1 v
      have hmv_eq : (mvN k : ℝ) = Real.exp (qL k) := by
        dsimp [mvN, qL]
        have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
        rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hzk,
          ← Real.log_zpow, Real.exp_log (zpow_pos hp_pos _)]
      rw [Real.exp_add, Real.exp_log hCK_pos, ← hmv_eq]
      exact h1)
  have hxA_st : HasSt (xA / hnatToReal n) d := by
    rw [show xA = hintToReal (Op.qExponent n p d) * std (Real.log p.val) + std (Real.log CK) from rfl, add_div]
    simpa only [add_zero] using hasSt_add (qLog_hasSt hn p d) (hasSt_std_div hn (Real.log CK))
  obtain ⟨hgA, hcA⟩ := op_good_of_bdd hn A hsuppA hintA hxA_st hleA
  let xB : Hy ℝ := max (f.logHouse - hintToReal (Op.qExponent n p d) * std (Real.log p.val)) 0 +
    std (Real.log (1 + CK))
  have hxB_eq : xB = germ j (fun k => max (H_f k - qL k) 0 + Real.log (1 + CK)) := by
    dsimp only [xB]
    rw [hHf_eq, hqL_eq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm,
      show std (Real.log (1 + CK)) = germ j (fun _ => Real.log (1 + CK)) from (germ_const j _).symm]
    change hyMap₂ (· + ·) (hyMap₂ max (hyMap₂ (· - ·) (germ j H_f) (germ j qL)) (germ j _)) (germ j _) = _
    simp only [hyMap₂_germ]
  have hleB : B.logHouse ≤ xB := op_logHouse_le_of_bdd B hα hpB hxB_eq
    (Eventually.of_forall fun k => add_nonneg (le_max_right _ _) (Real.log_nonneg (by linarith)))
    ((hznn.and (hf_int.and hHf_bdd)).mono fun k ⟨hzk, hix, hfb⟩ i i' g v => by
      rw [dToMat_mk]
      have h1 : ‖v ((bMat k i i').coeff g)‖ ≤ Real.exp (H_f k) / (mvN k : ℝ) + CK :=
        (hsp_int k _ (hix i i' g)).2.2.2.2 (Real.exp (H_f k)) v (hfb i i' g v)
      have hmv_eq : (mvN k : ℝ) = Real.exp (qL k) := by
        dsimp [mvN, qL]
        have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
        rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hzk,
          ← Real.log_zpow, Real.exp_log (zpow_pos hp_pos _)]
      rw [hmv_eq, ← Real.exp_sub] at h1
      have h2 : Real.exp (H_f k - qL k) + CK ≤ Real.exp (max (H_f k - qL k) 0 + Real.log (1 + CK)) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
        have hm1 : Real.exp (H_f k - qL k) ≤ Real.exp (max (H_f k - qL k) 0) :=
          Real.exp_le_exp.mpr (le_max_left _ _)
        have hm2 : 1 ≤ Real.exp (max (H_f k - qL k) 0) :=
          Real.one_le_exp (le_max_right _ _)
        nlinarith
      exact h1.trans h2)
  have hst_diff : HasSt ((f.logHouse - hintToReal (Op.qExponent n p d) * std (Real.log p.val)) / hnatToReal n)
      (Op.cost n f - d) := by
    rw [sub_div]
    have h1 := op_good_hasSt hn hf
    have h2 := qLog_hasSt hn p d
    have hneg : HasSt (-(hintToReal (Op.qExponent n p d) * std (Real.log p.val) / hnatToReal n)) (-d) := by
      have := hasSt_mul_std_left (c := -1) h2
      have hstd_neg1 : std (-1 : ℝ) = (-1 : Hy ℝ) := by
        have := std_add (-1 : ℝ) 1
        rw [neg_add_cancel, std_zero', std_one'] at this
        linarith
      rwa [hstd_neg1, neg_one_mul, neg_one_mul] at this
    simpa [sub_eq_add_neg] using hasSt_add h1 hneg
  have hxB_st : HasSt (xB / hnatToReal n) (max (Op.cost n f - d) 0) := by
    rw [show xB = max (f.logHouse - hintToReal (Op.qExponent n p d) * std (Real.log p.val)) 0 +
      std (Real.log (1 + CK)) from rfl, add_div, ← max_div_div_right (cast_pos_of_fits hn).le, zero_div]
    simpa only [add_zero] using hasSt_add (hasSt_max hst_diff hasSt_zero) (hasSt_std_div hn (Real.log (1 + CK)))
  obtain ⟨hgB, hcB⟩ := op_good_of_bdd hn B hsuppB hintB hxB_st hleB
  exact ⟨A, B, heq, hgA, hgB, hcA, hcB.trans (max_le (by linarith) he),
    fun hp => (hsupp_imp {1} hp).1, fun hp => (hsupp_imp {1} hp).2⟩

theorem op_radix [NumberField K] {n : Hy ℕ} [Fits S n]
    {f : Op S K G} (hf : f.Good n) (p : Nat.Primes) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost n f ≤ d + e) :
    ∃ a b : Op S K G, f = a + Op.qpow (S := S) (K := K) (G := G) n p d * b ∧
      a.Good n ∧ b.Good n ∧ Op.cost n a ≤ d ∧ Op.cost n b ≤ e ∧
      (f.Pure → a.Pure) ∧ (f.Pure → b.Pure) :=
  op_radix_at hf p hd he hc

end RadixAndRatMul

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod
