import Conjectures.Bsd.ShaAvTapeP457SolProfHn.OpBase

/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Gate operator lemmas (op_gate_one, op_gate_mul, op_good_gate)
for L-bsd-sha-av-tape-p457-sol-prof-hn.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvCoarseV1 (Arch)


section GateProps


private theorem germEquiv_germ {α : Type} (j : ShelfModel.Stage) (x : Sample → α) :
    germEquiv α (germ j x) = g j x :=
  (germEquiv α).apply_symm_apply (g j x)

private theorem hy_zero_eq_germ (j : ShelfModel.Stage) {α : Type} [Zero α] :
    (0 : Hy α) = germ j (fun _ => (0 : α)) := (germ_const j (0 : α)).symm


private theorem hy_le_germ_iff (j : ShelfModel.Stage) (x y : Sample → ℝ) :
    germ j x ≤ germ j y ↔ ∀ᶠ k in base j, x k ≤ y k :=
  hyPred₂_iff (· ≤ ·)


private theorem coeff_single_same' {K G : Type} [Field K] [Group G] (g : G) (a : K) :
    (MonoidAlgebra.single g a).coeff g = a := by
  classical
  change (Finsupp.single g a) g = a
  exact Finsupp.single_eq_same

private theorem coeff_single_ne' {K G : Type} [Field K] [Group G] {g h : G} (hgh : g ≠ h) (a : K) :
    (MonoidAlgebra.single g a).coeff h = 0 := by
  classical
  change (Finsupp.single g a) h = 0
  exact Finsupp.single_eq_of_ne hgh.symm


private theorem std_pow (c : ℝ) (m : ℕ) : std (c ^ m) = (std c) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih => rw [pow_succ, pow_succ, std_mul, ih]

private theorem std_two_pow (m : ℕ) : std ((2 : ℝ) ^ m) = (2 : Hy ℝ) ^ m := std_pow 2 m

private theorem std_zero' : std (0 : ℝ) = (0 : Hy ℝ) := rfl
private theorem std_one' : std (1 : ℝ) = (1 : Hy ℝ) := rfl

private theorem std_sub (a b : ℝ) : std (a - b) = std a - std b := by
  have := std_add (a - b) b; simp only [sub_add_cancel] at this; linarith

private theorem max_two_abs_two : max (2 : Hy ℝ) |(2 : Hy ℝ)| = 2 := by
  rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2), max_self]


private theorem abs_std_eq (c : ℝ) : |std c| = std |c| := by
  by_cases hcp : 0 ≤ c
  · rw [abs_of_nonneg (std_zero'.symm.le.trans (std_strictMono.monotone hcp)), abs_of_nonneg hcp]
  · push Not at hcp
    rw [abs_of_neg ((std_strictMono hcp).trans_eq std_zero'), abs_of_neg hcp]
    exact hyMap_std _ _


private theorem hasSt_zero : HasSt (0 : Hy ℝ) 0 :=
  hasSt_iff.mpr fun ε hε => by simpa [show std 0 = (0 : Hy ℝ) from rfl] using std_strictMono hε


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
    rw [max_two_abs_two]; exact (std_two_pow m).symm
  exact std_strictMono.le_iff_le.mp (ha.trans (h1.trans_eq h2))

private theorem grow_of_hasSt_div {x : Hy ℝ} {a : ℝ} {n : Hy ℕ}
    (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (h : HasSt (x / hnatToReal n) a) :
    Grow 2 x (hnatToReal n) := by
  have hpos := cast_pos_of_fits hn
  obtain ⟨m, hm⟩ := exists_nat_gt (|a| + 1)
  refine ⟨m, ?_⟩
  have h1 := hasSt_iff.mp h 1 one_pos
  have h2 : |x / hnatToReal n| < std (|a| + 1) := by
    have htri := abs_sub_abs_le_abs_sub (x / hnatToReal n) (std a)
    rw [abs_std_eq] at htri
    have hsum : std 1 + std |a| = std (|a| + 1) := by rw [← std_add]; congr 1; ring
    linarith
  have h3 : std (|a| + 1) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
    rw [max_two_abs_two, ← std_two_pow m]
    exact std_strictMono.monotone
      (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
  have h4 := h2.le.trans h3
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h4
  rwa [abs_of_pos hpos]

private theorem hasSt_of_grow {x : Hy ℝ} {n : Hy ℕ}
    (hn : Much 2 (1 : Hy ℝ) (hnatToReal n)) (hx : 0 ≤ x) (hg : Grow 2 x (hnatToReal n)) :
    HasSt (x / hnatToReal n) (sts (x / hnatToReal n)) := by
  have hpos := cast_pos_of_fits hn
  have hbd := bddAbove_of_grow hn hg
  have hne : {a : ℝ | std a ≤ x / hnatToReal n}.Nonempty := ⟨0, div_nonneg hx hpos.le⟩
  refine hasSt_iff.mpr fun ε hε => ?_
  rw [abs_lt]
  have hsts_eq : sts (x / hnatToReal n) = sSup {a : ℝ | std a ≤ x / hnatToReal n} := rfl
  have h1 : x / hnatToReal n < std (sts (x / hnatToReal n) + ε) := by
    by_contra hge; push Not at hge
    have hmem : sts (x / hnatToReal n) + ε ∈ {a : ℝ | std a ≤ x / hnatToReal n} := hge
    have hle' : sts (x / hnatToReal n) + ε ≤ sSup {a : ℝ | std a ≤ x / hnatToReal n} :=
      le_csSup hbd hmem
    rw [← hsts_eq] at hle'; linarith
  have h2 : std (sts (x / hnatToReal n) - ε / 2) ≤ x / hnatToReal n := by
    obtain ⟨b, hb, hlt⟩ := exists_lt_of_lt_csSup hne
      (show sts (x / hnatToReal n) - ε / 2 < sSup {a : ℝ | std a ≤ x / hnatToReal n} by
        linarith [hsts_eq])
    exact (std_strictMono.monotone hlt.le).trans hb
  have hadd : std (sts (x / hnatToReal n) + ε) = std (sts (x / hnatToReal n)) + std ε := std_add _ _
  have hsub : std (sts (x / hnatToReal n) - ε / 2) = std (sts (x / hnatToReal n)) - std (ε / 2) := by
    have := std_add (sts (x / hnatToReal n) - ε / 2) (ε / 2); simp only [sub_add_cancel] at this; linarith
  have hhalf : std (ε / 2) < std ε := std_strictMono (by linarith)
  rw [hadd] at h1; rw [hsub] at h2
  exact ⟨by linarith, by linarith⟩

private theorem grow_of_le_nonneg {x y z : Hy ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : Grow 2 y z) : Grow 2 x z := by
  obtain ⟨m, hm⟩ := hy
  exact ⟨m, by rw [abs_of_nonneg hx]; exact hxy.trans ((le_abs_self y).trans hm)⟩

private theorem grow_add {x y z : Hy ℝ} (hx : Grow 2 x z) (hy : Grow 2 y z) :
    Grow 2 (x + y) z := by
  obtain ⟨m1, h1⟩ := hx; obtain ⟨m2, h2⟩ := hy
  have hge : (1 : Hy ℝ) ≤ max 2 |(2 : Hy ℝ)| := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨max m1 m2 + 1, ?_⟩
  have h1' := h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge (le_max_left m1 m2)) (abs_nonneg _))
  have h2' := h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge (le_max_right m1 m2)) (abs_nonneg _))
  calc |x + y| ≤ |x| + |y| := abs_add_le _ _
    _ ≤ 2 * (max 2 |(2 : Hy ℝ)| ^ (max m1 m2) * |z|) := by linarith
    _ ≤ max 2 |(2 : Hy ℝ)| * (max 2 |(2 : Hy ℝ)| ^ (max m1 m2) * |z|) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = max 2 |(2 : Hy ℝ)| ^ (max m1 m2 + 1) * |z| := by rw [pow_succ']; ring

private theorem sts_le_of_hasSt {x y : Hy ℝ} {a b : ℝ}
    (hx : HasSt x a) (hy : HasSt y b) (hxy : x ≤ y) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have h1 := (abs_lt.mp (hasSt_iff.mp hx ((a - b) / 2) (by linarith))).1
  have h2 := (abs_lt.mp (hasSt_iff.mp hy ((a - b) / 2) (by linarith))).2
  have h3 : std (a - b) = std a - std b := by
    have := std_add (a - b) b; simp only [sub_add_cancel] at this; linarith
  have h4 : std ((a - b) / 2) + std ((a - b) / 2) = std (a - b) := by
    rw [← std_add]; congr 1; ring
  linarith

private theorem hasSt_zero_div (n : Hy ℕ) : HasSt ((0 : Hy ℝ) / hnatToReal n) 0 := by
  rw [zero_div]; exact hasSt_zero

private theorem grow_zero_right (z : Hy ℝ) : Grow 2 (0 : Hy ℝ) z :=
  ⟨0, by simp [abs_nonneg]⟩


variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

private theorem payload_fromPayload {I : Obj.{0}} (d : GermKit.G D.{0}) (hd : tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem ev_reidx {j : ShelfModel.Stage} {r : Reidx j} {P : Sample → Prop}
    (h : ∀ᶠ k in base j, P k) : ∀ᶠ k in base r.stage, P (r k) := by
  change ∀ᶠ k in full, P (trim j k) at h
  change ∀ᶠ k in full, P (r (trim r.stage k))
  exact (r.eqv.and h).mono fun k ⟨ek, hk⟩ => by
    change (r.run (trim r.stage k)) = trim j k at ek
    rw [ek]; exact hk

private theorem g_reidx_to {α : Type*} {j k : ShelfModel.Stage} (r : Reidx j)
    (hk : r.stage = k) (x : Sample → α) : g k (fun i => x (r i)) = g j x := by
  subst hk; exact g_reidx r x

private theorem dToMat_forall_iff {α β R : Type} [Zero R] {m : Matrix β β R} {d : D.{0}}
    (P : R → Prop) (h1 : α = β) (h2 : d = ⟨Matrix β β R, m⟩) :
    (∀ i i', P (dToMat α R d i i')) ↔ (∀ i i', P (m i i')) := by
  subst h1; subst h2; rw [dToMat_mk]

private theorem dToMat_sInf_eq {α β : Type} {K G : Type} [Field K]
    {m : Matrix β β (MonoidAlgebra K G)} {d : D.{0}}
    (P : MonoidAlgebra K G → ℝ → Prop) (h1 : α = β) (h2 : d = ⟨Matrix β β (MonoidAlgebra K G), m⟩) :
    sInf {c : ℝ | 0 ≤ c ∧ ∀ i i', P (dToMat α (MonoidAlgebra K G) d i i') c} =
    sInf {c : ℝ | 0 ≤ c ∧ ∀ i i', P (m i i') c} := by
  subst h1; subst h2; rw [dToMat_mk]

private theorem ma_coeff_sum {K G ι : Type} [Field K] (s : Finset ι)
    (f : ι → MonoidAlgebra K G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ((f a).coeff g + (∑ i ∈ s, f i).coeff g) = _
    rw [ih]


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
    have := (tok_payload M).trans (by rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), ← hα, GermKit.G.map_g])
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
  let pm := exists_pay ((tok_payload M).trans (by rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx_to (k := j2) r rfl α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx_to (k := j2) r0 rfl (fun i => α0 (rm i))).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx_to (k := j2) r rfl mv).trans (hm.symm.trans (hp0.trans (g_reidx_to (k := j2) r0 rfl _).symm)))
  change (∀ᶠ k in base rm.stage, ∀ i i' g, (mv0 k i i').coeff g ≠ 0 → g ∈ t) ↔ _
  constructor
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, ((dToMat (α (r k)) (MonoidAlgebra K G) (mv (r k))) i i').coeff g ≠ 0 → g ∈ t :=
      (eα.and (em.and (ev_reidx (r := r0) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff (fun a => ∀ g, a.coeff g ≠ 0 → g ∈ t) ea emk).mpr hk
    change ∀ᶠ k in full, _ at h2
    exact (r.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r.run (trim j2 k) = trim j k at ek
      change ∀ i i' g, (dToMat (α (trim j k)) (MonoidAlgebra K G) (mv (trim j k)) i i').coeff g ≠ 0 → g ∈ t
      rw [← ek]; exact hk
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, (mv0 (r0 k) i i').coeff g ≠ 0 → g ∈ t :=
      (eα.and (em.and (ev_reidx (r := r) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff (fun a => ∀ g, a.coeff g ≠ 0 → g ∈ t) ea emk).mp hk
    change ∀ᶠ k in full, _ at h2
    exact (r0.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r0.run (trim j2 k) = trim rm.stage k at ek
      change ∀ i i' g, (mv0 (trim rm.stage k) i i').coeff g ≠ 0 → g ∈ t
      rw [← ek]; exact hk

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
  let pm := exists_pay ((tok_payload M).trans (by rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx_to (k := j2) r rfl α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx_to (k := j2) r0 rfl (fun i => α0 (rm i))).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx_to (k := j2) r rfl mv).trans (hm.symm.trans (hp0.trans (g_reidx_to (k := j2) r0 rfl _).symm)))
  change (∀ᶠ k in base rm.stage, ∀ i i' g, IsIntegral ℤ ((mv0 k i i').coeff g)) ↔ _
  constructor
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, IsIntegral ℤ (((dToMat (α (r k)) (MonoidAlgebra K G) (mv (r k))) i i').coeff g) :=
      (eα.and (em.and (ev_reidx (r := r0) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff (fun a => ∀ g, IsIntegral ℤ (a.coeff g)) ea emk).mpr hk
    change ∀ᶠ k in full, _ at h2
    exact (r.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r.run (trim j2 k) = trim j k at ek; rw [← ek]; exact hk
  · intro h
    have h2 : ∀ᶠ k in base j2, ∀ i i' g, IsIntegral ℤ ((mv0 (r0 k) i i').coeff g) :=
      (eα.and (em.and (ev_reidx (r := r) h))).mono fun k ⟨ea, emk, hk⟩ =>
        (dToMat_forall_iff (fun a => ∀ g, IsIntegral ℤ (a.coeff g)) ea emk).mp hk
    change ∀ᶠ k in full, _ at h2
    exact (r0.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
      change r0.run (trim j2 k) = trim rm.stage k at ek; rw [← ek]; exact hk

private theorem op_logHouse_eq_at [NumberField K] (M : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {mv : Sample → D.{0}}
    (hα : S.token = g j α) (hm : payload M = g j mv) :
    M.logHouse = germ j (fun k =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
        ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}) := by
  classical
  unfold Op.logHouse
  dsimp only
  let pt := obj_single_tok S
  let st := pt.choose
  let α0 := pt.choose_spec.choose
  have hS0 : S.token = g st α0 := pt.choose_spec.choose_spec
  let pm := exists_pay ((tok_payload M).trans (by rw [show opObj S K G = HMatrix S S (MonoidAlgebra K G) from rfl, hmat_tok S (MonoidAlgebra K G), hS0, GermKit.G.map_g]))
  let rm := pm.choose
  let mv0 := pm.choose_spec.choose
  have hp0 : payload M = pay rm.stage mv0 := pm.choose_spec.choose_spec.symm
  let j2 := j.joint rm.stage
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j rm.stage)
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_right j rm.stage)
  have eα : ∀ᶠ k in base j2, α (r k) = α0 (rm (r0 k)) :=
    geq.mp ((g_reidx_to (k := j2) r rfl α).trans (hα.symm.trans (hS0.trans ((g_reidx rm α0).symm.trans (g_reidx_to (k := j2) r0 rfl (fun i => α0 (rm i))).symm))))
  have em : ∀ᶠ k in base j2, mv (r k) = ⟨Matrix (α0 (rm (r0 k))) (α0 (rm (r0 k))) (MonoidAlgebra K G), mv0 (r0 k)⟩ :=
    geq.mp ((g_reidx_to (k := j2) r rfl mv).trans (hm.symm.trans (hp0.trans (g_reidx_to (k := j2) r0 rfl _).symm)))
  apply (germEquiv ℝ).injective
  rw [germEquiv_germ, germEquiv_germ, ← g_reidx_to r0 rfl, ← g_reidx_to r rfl]
  exact geq.mpr ((eα.and em).mono fun k ⟨ea, emk⟩ =>
    (dToMat_sInf_eq (fun a c => ∀ g (v : Arch K), ‖v (a.coeff g)‖ ≤ Real.exp c) ea emk).symm)

private theorem op_logHouse_nonneg [NumberField K] (M : Op S K G) : (0 : Hy ℝ) ≤ M.logHouse := by
  obtain ⟨j, α, _, _, mv, hα, _, _, hm, _, _, _⟩ := op_stage_aux M
  rw [op_logHouse_eq_at M hα hm, hy_zero_eq_germ j]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k =>
    Real.sInf_nonneg fun _ hc => hc.1)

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
  have hsup := (op_supported_iff_at M t hα hm).mp hst
  refine (hfin.and hsup).mono fun k ⟨hfk, hsk⟩ => ?_
  haveI := hfk
  haveI : Fintype (α k) := Fintype.ofFinite (α k)
  haveI := ht.fintype
  haveI : Fintype (Arch K) := Fintype.ofFinite (Arch K)
  have hne : {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
      ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}.Nonempty := by
    let val : α k × α k × t × Arch K → ℝ := fun p =>
      max 0 (Real.log ‖p.2.2.2 (((dToMat (α k) (MonoidAlgebra K G) (mv k)) p.1 p.2.1).coeff p.2.2.1.1)‖)
    have hb : BddAbove (Set.range val) := (Set.finite_range val).bddAbove
    let c0 : ℝ := max 0 (sSup (Set.range val))
    refine ⟨c0, le_max_left _ _, fun i i' g v => ?_⟩
    by_cases hg : ((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g = 0
    · rw [hg, map_zero, norm_zero]; exact (Real.exp_pos _).le
    · have hgt : g ∈ t := hsk i i' g hg
      have hpos : 0 < ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ :=
        norm_pos_iff.mpr ((map_ne_zero v).mpr hg)
      have hmem : max 0 (Real.log ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖) ∈ Set.range val :=
        ⟨(i, i', ⟨g, hgt⟩, v), rfl⟩
      have hle : Real.log ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ c0 :=
        ((le_max_right 0 _).trans (le_csSup hb hmem)).trans (le_max_right 0 _)
      exact (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr hle)
  dsimp only
  intro i i' g v
  by_cases hg : ((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g = 0
  · rw [hg, map_zero, norm_zero]; exact (Real.exp_pos _).le
  · apply le_of_forall_pos_le_add
    intro ε hε
    let c := sInf {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
      ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c}
    have hbdd : BddBelow {c : ℝ | 0 ≤ c ∧ ∀ i i' g (v : Arch K),
        ‖v (((dToMat (α k) (MonoidAlgebra K G) (mv k)) i i').coeff g)‖ ≤ Real.exp c} :=
      ⟨0, fun _ hc => hc.1⟩
    have hcont := (Real.continuous_exp.continuousAt (x := c)).tendsto
    obtain ⟨δ, hδ, hdel⟩ := Metric.tendsto_nhds_nhds.mp hcont ε hε
    obtain ⟨c', hc', hlt⟩ := exists_lt_of_csInf_lt hne (show c < c + δ by linarith)
    have hdist : dist c' c < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hc'))]; linarith
    have hexp : |Real.exp c' - Real.exp c| < ε := hdel hdist
    linarith [hc'.2 i i' g v, (abs_lt.mp hexp).2]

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
  change ∀ᶠ k in full, _ at h2
  exact (r.eqv.and h2).mono fun k ⟨ek, hk⟩ => by
    change r.run (trim j2 k) = trim j k at ek
    change Finite (α (trim j k))
    change Finite (α (r.run (trim j2 k))) at hk
    exact ek ▸ hk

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
private theorem payload_mul_eq (A B : Op S K G)
    {j : ShelfModel.Stage} {α : Sample → Type} {f0 d0 a0 b0 : Sample → D.{0}}
    (hα : S.token = g j α)
    (hf : payload (inferInstance : HIdx S).idxFin = g j f0)
    (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (ha : payload A = g j a0) (hb : payload B = g j b0)
    (hF' : ∀ᶠ k in base j, (f0 k).type = Fintype (α k))
    (hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) :
    payload (A * B) = g j (fun k =>
      if h : (f0 k).type = Fintype (α k) ∧ (d0 k).type = DecidableEq (α k) then
        (letI := cast h.1 (f0 k).val; letI := cast h.2 (d0 k).val
         ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
           dToMat (α k) (MonoidAlgebra K G) (a0 k) * dToMat (α k) (MonoidAlgebra K G) (b0 k)⟩)
      else ⟨Matrix PUnit PUnit (MonoidAlgebra K G), 0⟩) := by
  classical
  have h : payload (A * B) = GermKit.G.map₂ (fun (p : Σ α : Type, Fintype α × DecidableEq α) (ab : D.{0} × D.{0}) =>
      letI := p.2.1; letI := p.2.2
      (⟨Matrix p.1 p.1 (MonoidAlgebra K G), dToMat p.1 (MonoidAlgebra K G) ab.1 * dToMat p.1 (MonoidAlgebra K G) ab.2⟩ : D.{0}))
      (hidxTok S (inferInstance : HIdx S)) (GermKit.G.map₂ Prod.mk (payload A) (payload B)) :=
    congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
  rw [h, hidxTok, hα, hf, hd0, ha, hb, NSA.G.map₃_g, GermKit.G.map₂_g, GermKit.G.map₂_g]
  exact geq.mpr ((hF'.and hD').mono fun k hfd => by
    dsimp only; rw [dite_eq_left hfd, dite_eq_left hfd])


open Classical in
private theorem gate_payload_eq (g0 : G) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (d0 : Sample → D.{0}),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxDec = g j d0 ∧
      (∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) ∧
      payload (Op.gate (S := S) (K := K) g0) =
        g j (fun k =>
          if h : (d0 k).type = DecidableEq (α k) then
            letI := cast h (d0 k).val
            ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
              Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g0 (1 : K))⟩
          else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  classical
  let hS := (inferInstance : HIdx S)
  let ps := obj_single_tok S
  let s := ps.choose
  let α0 := ps.choose_spec.choose
  have htok : S.token = g s α0 := ps.choose_spec.choose_spec
  have hF : (FintObj S).token = g s (fun k => Fintype (α0 k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, htok]; rfl
  have hD : (DecEqObj S).token = g s (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, htok]; rfl
  let pf := exists_pay ((tok_payload hS.idxFin).trans hF)
  let rf := pf.choose
  let pd := exists_pay ((tok_payload hS.idxDec).trans (hD.trans (g_reidx rf _).symm))
  let rd := pd.choose
  let dv := pd.choose_spec.choose
  let r1 := rf.comp rd
  refine ⟨rd.stage, fun k => α0 (r1 k), fun k => ⟨DecidableEq (α0 (r1 k)), dv k⟩,
    ?_, ?_, Eventually.of_forall fun _ => rfl, ?_⟩
  · have e1 : g r1.stage (fun k => α0 (r1 k)) = S.token := (g_reidx r1 α0).trans htok.symm
    exact e1.symm
  · exact pd.choose_spec.choose_spec.symm
  · have hpay : payload (Op.gate (S := S) (K := K) g0) =
        pay r1.stage (fun k =>
          letI := dv k
          Matrix.diagonal (fun _ : α0 (r1 k) => MonoidAlgebra.single g0 (1 : K))) := by
      unfold Op.gate
      have := fun {I : Obj.{0}} (d : GermKit.G D.{0}) (hd : tok d = I.token) => payload_fromPayload d hd
      exact this _ _
    rw [hpay]
    apply geq.mpr
    exact Eventually.of_forall fun k => by
      dsimp only
      rw [dite_eq_left rfl, cast_eq]; congr 1; ext i i' g; by_cases h : i = i' <;> simp [Matrix.diagonal_apply, h]

private theorem gate_dyn_eq {α β : Type} {K G : Type} [Field K] [Group G]
    {d1 d2 : D.{0}} {g0 : G}
    (ea : α = β) (ed : d1 = d2)
    (eD : d1.type = DecidableEq α) (eD1 : d2.type = DecidableEq β) :
    (letI := cast eD1 d2.val; (⟨Matrix β β (MonoidAlgebra K G), Matrix.diagonal (fun _ : β => MonoidAlgebra.single g0 (1 : K))⟩ : D.{0})) =
    (letI := cast eD d1.val; (⟨Matrix α α (MonoidAlgebra K G), Matrix.diagonal (fun _ : α => MonoidAlgebra.single g0 (1 : K))⟩ : D.{0})) := by
  subst ea; subst ed; rfl

open Classical in
private theorem gate_payload_rep (g0 : G) {j : ShelfModel.Stage} {α : Sample → Type}
    {d0 : Sample → D.{0}}
    (hα : S.token = g j α) (hd0 : payload (inferInstance : HIdx S).idxDec = g j d0)
    (hD' : ∀ᶠ k in base j, (d0 k).type = DecidableEq (α k)) :
    payload (Op.gate (S := S) (K := K) g0) =
      g j (fun k =>
        if h : (d0 k).type = DecidableEq (α k) then
          letI := cast h (d0 k).val
          ⟨Matrix (α k) (α k) (MonoidAlgebra K G),
            Matrix.diagonal (fun _ : α k => MonoidAlgebra.single g0 (1 : K))⟩
        else ⟨Matrix (α k) (α k) (MonoidAlgebra K G), 0⟩) := by
  classical
  obtain ⟨j1, α1, d1, hα1, hd1, _, hp1⟩ := gate_payload_eq (S := S) (K := K) g0
  let j2 := j.joint j1
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left j j1)
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_right j j1)
  have heα : ∀ᶠ k in base j2, α (r k) = α1 (r1 k) :=
    geq.mp ((g_reidx_to (k := j2) r rfl α).trans (hα.symm.trans (hα1.trans (g_reidx_to (k := j2) r1 rfl α1).symm)))
  have hed : ∀ᶠ k in base j2, d0 (r k) = d1 (r1 k) :=
    geq.mp ((g_reidx_to (k := j2) r rfl d0).trans (hd0.symm.trans (hd1.trans (g_reidx_to (k := j2) r1 rfl d1).symm)))
  have heD := ev_reidx (r := r) hD'
  rw [hp1, ← g_reidx r1, ← g_reidx r]
  apply geq.mpr
  refine (heα.and (hed.and heD)).mono fun k ⟨ea, ed, eD⟩ => ?_
  dsimp only
  have eD1 : (d1 (r1 k)).type = DecidableEq (α1 (r1 k)) := by rw [← ed, ← ea]; exact eD
  rw [dite_eq_left eD1, dite_eq_left eD]
  exact gate_dyn_eq ea ed eD eD1

theorem op_gate_one : (Op.gate (S := S) (K := K) (1 : G)) = 1 := by
  classical
  let hS := (inferInstance : HIdx S)
  obtain ⟨j, α, _, d0, _, hα, _, hd0, _, _, hD', _⟩ := op_stage_aux (S := S) (K := K) (G := G) 1
  apply payload_inj
  have hp1 : payload (1 : Op S K G) =
      GermKit.G.map₂ (fun (α : Type) (ed : D.{0}) =>
        if h : ed.type = DecidableEq α then
          (letI := cast h ed.val; (⟨Matrix α α (MonoidAlgebra K G), (1 : Matrix α α (MonoidAlgebra K G))⟩ : D.{0}))
        else ⟨Matrix α α (MonoidAlgebra K G), 0⟩) S.token (payload hS.idxDec) :=
    congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
  rw [gate_payload_rep (S := S) (K := K) (1 : G) hα hd0 hD',
    hp1, hα, hd0, GermKit.G.map₂_g]
  apply geq.mpr
  refine hD'.mono fun k hk => ?_
  dsimp only; rw [dite_eq_left hk, dite_eq_left hk]
  rfl

theorem op_gate_mul (g1 g2 : G) :
    (Op.gate (S := S) (K := K) (g1 * g2)) = Op.gate g1 * Op.gate g2 := by
  classical
  let hS := (inferInstance : HIdx S)
  obtain ⟨j, α, f0, d0, _, hα, hf, hd0, _, hF', hD', _⟩ :=
    op_stage_aux (S := S) (K := K) (G := G) 1
  apply payload_inj
  rw [gate_payload_rep (S := S) (K := K) (g1 * g2) hα hd0 hD',
    payload_mul_eq (Op.gate g1) (Op.gate g2) hα hf hd0
      (gate_payload_rep (S := S) (K := K) g1 hα hd0 hD')
      (gate_payload_rep (S := S) (K := K) g2 hα hd0 hD') hF' hD']
  apply geq.mpr
  refine (hF'.and hD').mono fun k ⟨hfk, hdk⟩ => ?_
  dsimp only
  rw [dite_eq_left hdk, dite_eq_left ⟨hfk, hdk⟩, dite_eq_left hdk, dite_eq_left hdk, dToMat_mk, dToMat_mk]
  letI := cast hfk (f0 k).val
  letI := cast hdk (d0 k).val
  congr 1
  rw [Matrix.diagonal_mul_diagonal]
  ext i i'
  simp [Matrix.diagonal_apply, MonoidAlgebra.single_mul_single]

theorem op_good_gate [NumberField K] {n : Hy ℕ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (g0 : G) : (Op.gate (S := S) (K := K) g0).Good n ∧ Op.cost n (Op.gate (S := S) (K := K) g0) = 0 := by
  classical
  obtain ⟨j, α, d0, hα, hd0, hD', hm⟩ := gate_payload_eq (S := S) (K := K) g0
  have hs : (Op.gate (S := S) (K := K) g0).FiniteSupport := ⟨{g0}, Set.finite_singleton g0,
    (op_supported_iff_at (Op.gate g0) {g0} hα hm).mpr (hD'.mono fun k hdk i i' g hg => by
      rw [dif_pos hdk, dToMat_mk] at hg
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq] at hg
        by_contra h1; exact hg (coeff_single_ne' (Ne.symm h1) _)
      · simp [Matrix.diagonal_apply_ne _ he] at hg)⟩
  have hi : (Op.gate (S := S) (K := K) g0).Integral :=
    (op_integral_iff_at (Op.gate g0) hα hm).mpr (hD'.mono fun k hdk i i' g => by
      rw [dif_pos hdk, dToMat_mk]
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq]
        by_cases hg : g = g0
        · subst hg; simpa [coeff_single_same'] using isIntegral_one
        · rw [coeff_single_ne' (Ne.symm hg) _]; exact (isIntegral_zero : IsIntegral ℤ (0 : K))
      · rw [Matrix.diagonal_apply_ne _ he]; exact (isIntegral_zero : IsIntegral ℤ (0 : K)))
  have hle := op_logHouse_le_of_bdd (Op.gate g0) hα hm (germ_const j (0 : ℝ)).symm
    (Eventually.of_forall fun _ => le_rfl)
    (hD'.mono fun k hdk i i' g v => by
      rw [dif_pos hdk, dToMat_mk, Real.exp_zero]
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq]
        by_cases hg : g = g0
        · subst hg; simp [coeff_single_same']
        · rw [coeff_single_ne' (Ne.symm hg) _, map_zero, norm_zero]; norm_num
      · simp [Matrix.diagonal_apply_ne _ he])
  obtain ⟨hg, hc⟩ := op_good_of_bdd hn (Op.gate g0) hs hi (hasSt_zero_div n) hle
  exact ⟨hg, hc.antisymm (op_cost_nonneg hn hg)⟩

end GateProps

end Conjectures.Bsd.ShaAvTapeP457SolProfHn
