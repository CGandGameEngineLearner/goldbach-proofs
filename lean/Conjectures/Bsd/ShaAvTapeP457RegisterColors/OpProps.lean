import Conjectures.Bsd.ShaAvTapeP457RegisterColors.Core

/-
Copyright 2026 Contributors to Goldbach Proofs.
Licensed under the Apache License, Version 2.0.
-/

/-!
# Operator cost, rationality, prime powers, and `Script` width helpers

Pure-germ port of `OAI.NumberTheory.ShaFiniteness.Op.{House,Cost,Rat,Exponent,Power}`
for `Conjectures.Bsd.ShaAvTapeP457RegColors`.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457RegColors

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Pas
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeV1

/-! ## Part 5a: Reidx filter pullback & canonical `Op` helpers -/

section OpCostProps

open Classical

theorem reidx_ev {j : ShelfModel.Stage} (r : Reidx j) {p : Sample → Prop}
    (h : ∀ᶠ k in base j, p k) : ∀ᶠ k in base r.stage, p (r k) :=
  (r.eqv.and h).mono fun w ⟨he, hp⟩ => by
    change r (ShelfModel.trim r.stage w) = ShelfModel.trim j w at he
    change p (r (ShelfModel.trim r.stage w))
    rw [he]; exact hp

theorem reidx_ev_back {j : ShelfModel.Stage} (r : Reidx j) {p : Sample → Prop}
    (h : ∀ᶠ k in base r.stage, p (r k)) : ∀ᶠ k in base j, p k :=
  (r.eqv.and h).mono fun w ⟨he, hp⟩ => by
    change r (ShelfModel.trim r.stage w) = ShelfModel.trim j w at he
    change p (r (ShelfModel.trim r.stage w)) at hp
    change p (ShelfModel.trim j w)
    rw [← he]; exact hp

theorem op_tok_eq {D : Script} {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : D.S.token = g j α) :
    (opObj D.S D.K Gate).token = g j (fun k => Matrix (α k) (α k) (MonoidAlgebra D.K Gate)) := by
  rw [opObj, HMatrix, obj₂, NSA.Obj.token_ofToken]
  change G.map₂ (fun a b => Matrix a b (MonoidAlgebra D.K Gate)) D.S.token D.S.token = _
  rw [hα, G.map₂_g]

theorem op_mat_eq_of_payload {K : Type} [Field K] {α : Type}
    {A B : Matrix α α (MonoidAlgebra K Gate)}
    (h : (⟨Matrix α α (MonoidAlgebra K Gate), A⟩ : GermKit.D.{0}) =
         ⟨Matrix α α (MonoidAlgebra K Gate), B⟩) : A = B := by
  simpa only [dToMat_mk] using congrArg (dToMat α (MonoidAlgebra K Gate)) h

theorem op_mat_heq_of_payload {K : Type} [Field K] {α β : Type} (e : α = β)
    {A : Matrix α α (MonoidAlgebra K Gate)} {B : Matrix β β (MonoidAlgebra K Gate)}
    (h : (⟨Matrix α α (MonoidAlgebra K Gate), A⟩ : GermKit.D.{0}) =
         ⟨Matrix β β (MonoidAlgebra K Gate), B⟩) :
    A = cast (congrArg (fun γ => Matrix γ γ (MonoidAlgebra K Gate)) e.symm) B := by
  subst e
  exact op_mat_eq_of_payload h

/-- Canon representation extractor for `M : D.R`. -/
def opCanonS (D : Script) : ShelfModel.Stage := (obj_single_tok D.S).choose
def opCanonA (D : Script) : Sample → Type := (obj_single_tok D.S).choose_spec.choose
theorem opCanon_hS (D : Script) : D.S.token = g (opCanonS D) (opCanonA D) :=
  (obj_single_tok D.S).choose_spec.choose_spec
theorem opCanon_hM (D : Script) :
    (opObj D.S D.K Gate).token =
      g (opCanonS D) (fun k => Matrix (opCanonA D k) (opCanonA D k) (MonoidAlgebra D.K Gate)) :=
  op_tok_eq (opCanon_hS D)

theorem op_pay_canon {D : Script} (M : D.R) :
    ∃ (r : Reidx (opCanonS D))
      (mv : ∀ k, Matrix (opCanonA D (r k)) (opCanonA D (r k)) (MonoidAlgebra D.K Gate)),
      pay r.stage mv = payload M :=
  exists_pay ((tok_payload M).trans (opCanon_hM D))

theorem op_canon_compare {D : Script} (M : D.R)
    {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : D.S.token = g j α)
    (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate))
    (hmv : pay j mv = payload M)
    (rm : Reidx (opCanonS D))
    (mv₀ : ∀ k, Matrix (opCanonA D (rm k)) (opCanonA D (rm k)) (MonoidAlgebra D.K Gate))
    (hmv₀ : pay rm.stage mv₀ = payload M) :
    ∃ (jj : ShelfModel.Stage) (r1 : Reidx rm.stage) (r2 : Reidx j),
      r1.stage = jj ∧ r2.stage = jj ∧
      (∀ᶠ k in base jj, opCanonA D (rm (r1 k)) = α (r2 k)) ∧
      (∀ᶠ k in base jj,
        (⟨Matrix (opCanonA D (rm (r1 k))) (opCanonA D (rm (r1 k))) (MonoidAlgebra D.K Gate), mv₀ (r1 k)⟩ : GermKit.D.{0}) =
        ⟨Matrix (α (r2 k)) (α (r2 k)) (MonoidAlgebra D.K Gate), mv (r2 k)⟩) := by
  let jj := rm.stage.joint j
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left rm.stage j)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right rm.stage j)
  refine ⟨jj, r1, r2, rfl, rfl, ?_, ?_⟩
  · have h1 : D.S.token = g jj (fun k => opCanonA D (rm (r1 k))) := by
      have hc := g_reidx (rm.comp r1) (opCanonA D)
      exact (opCanon_hS D).trans hc.symm
    have h2 : D.S.token = g jj (fun k => α (r2 k)) :=
      hα.trans (g_reidx r2 α).symm
    exact geq.mp (h1.symm.trans h2)
  · have h1 : payload M = g jj (fun k =>
        (⟨Matrix (opCanonA D (rm (r1 k))) (opCanonA D (rm (r1 k))) (MonoidAlgebra D.K Gate), mv₀ (r1 k)⟩ : GermKit.D.{0})) :=
      hmv₀.symm.trans (g_reidx r1 (fun k =>
        (⟨Matrix (opCanonA D (rm k)) (opCanonA D (rm k)) (MonoidAlgebra D.K Gate), mv₀ k⟩ : GermKit.D.{0}))).symm
    have h2 : payload M = g jj (fun k =>
        (⟨Matrix (α (r2 k)) (α (r2 k)) (MonoidAlgebra D.K Gate), mv (r2 k)⟩ : GermKit.D.{0})) :=
      hmv.symm.trans (g_reidx r2 (fun k =>
        (⟨Matrix (α k) (α k) (MonoidAlgebra D.K Gate), mv k⟩ : GermKit.D.{0}))).symm
    exact geq.mp (h1.symm.trans h2)

theorem op_pred_iff {D : Script} (M : D.R)
    (P : ∀ {α : Type}, Matrix α α (MonoidAlgebra D.K Gate) → Prop)
    (hP_congr : ∀ {α β : Type} (e : α = β) (A : Matrix α α (MonoidAlgebra D.K Gate))
      (B : Matrix β β (MonoidAlgebra D.K Gate)),
      (⟨Matrix α α (MonoidAlgebra D.K Gate), A⟩ : GermKit.D.{0}) =
        ⟨Matrix β β (MonoidAlgebra D.K Gate), B⟩ → (P A ↔ P B))
    {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : D.S.token = g j α)
    (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate))
    (hmv : pay j mv = payload M)
    (rm : Reidx (opCanonS D))
    (mv₀ : ∀ k, Matrix (opCanonA D (rm k)) (opCanonA D (rm k)) (MonoidAlgebra D.K Gate))
    (hmv₀ : pay rm.stage mv₀ = payload M) :
    (∀ᶠ k in base rm.stage, P (mv₀ k)) ↔ (∀ᶠ k in base j, P (mv k)) := by
  obtain ⟨jj, r1, r2, hr1, hr2, hαe, hme⟩ := op_canon_compare M hα mv hmv rm mv₀ hmv₀
  subst hr1
  constructor
  · intro hL
    have hL' : ∀ᶠ k in base r1.stage, P (mv₀ (r1 k)) := reidx_ev r1 hL
    have hR' : ∀ᶠ k in base r2.stage, P (mv (r2 k)) := by
      have : r2.stage = r1.stage := hr2
      rw [this]
      exact (hL'.and (hαe.and hme)).mono fun k ⟨hp, he, hm⟩ => (hP_congr he _ _ hm).mp hp
    exact reidx_ev_back r2 hR'
  · intro hR
    have hR' : ∀ᶠ k in base r2.stage, P (mv (r2 k)) := reidx_ev r2 hR
    have hL' : ∀ᶠ k in base r1.stage, P (mv₀ (r1 k)) := by
      have : r2.stage = r1.stage := hr2
      rw [this] at hR'
      exact (hR'.and (hαe.and hme)).mono fun k ⟨hp, he, hm⟩ => (hP_congr he _ _ hm).mpr hp
    exact reidx_ev_back r1 hL'

theorem op_integral_iff {D : Script} (M : D.R)
    {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : D.S.token = g j α)
    (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate))
    (hmv : pay j mv = payload M) :
    Op.Integral M ↔ ∀ᶠ k in base j, ∀ i j' g', IsIntegral ℤ ((mv k i j').coeff g') := by
  unfold Op.Integral
  let pm := exists_pay ((tok_payload M).trans (opCanon_hM D))
  exact op_pred_iff M (fun A => ∀ i j' g', IsIntegral ℤ ((A i j').coeff g'))
    (fun he A B hm => by subst he; rw [op_mat_eq_of_payload hm])
    hα mv hmv pm.choose pm.choose_spec.choose pm.choose_spec.choose_spec

theorem op_supported_iff {D : Script} (M : D.R) (t : Set Gate)
    {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : D.S.token = g j α)
    (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate))
    (hmv : pay j mv = payload M) :
    Op.Supported M t ↔ ∀ᶠ k in base j, ∀ i j' g', (mv k i j').coeff g' ≠ 0 → g' ∈ t := by
  unfold Op.Supported
  let pm := exists_pay ((tok_payload M).trans (opCanon_hM D))
  exact op_pred_iff M (fun A => ∀ i j' g', (A i j').coeff g' ≠ 0 → g' ∈ t)
    (fun he A B hm => by subst he; rw [op_mat_eq_of_payload hm])
    hα mv hmv pm.choose pm.choose_spec.choose pm.choose_spec.choose_spec

/-- Standard log-house function on a single matrix. -/
def matLogHouse {K : Type} [Field K] [NumberField K] {α : Type}
    (A : Matrix α α (MonoidAlgebra K Gate)) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c}

theorem germ_stage_congr {α : Type} {j₁ j₂ : ShelfModel.Stage} (h : j₁ = j₂) (x : Sample → α) :
    (germ j₁ x : Hy α) = germ j₂ x := by subst h; rfl

theorem op_logHouse_eq {D : Script} (M : D.R)
    {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : D.S.token = g j α)
    (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate))
    (hmv : pay j mv = payload M) :
    Op.logHouse M = germ j (fun k => matLogHouse (mv k)) := by
  let pm := exists_pay ((tok_payload M).trans (opCanon_hM D))
  let rm := pm.choose
  let mv₀ := pm.choose_spec.choose
  have hmv₀ : pay rm.stage mv₀ = payload M := pm.choose_spec.choose_spec
  change germ rm.stage (fun k => matLogHouse (mv₀ k)) = germ j (fun k => matLogHouse (mv k))
  obtain ⟨jj, r1, r2, hr1, hr2, hαe, hme⟩ := op_canon_compare M hα mv hmv rm mv₀ hmv₀
  rw [← hy_reidx r1 (fun k => matLogHouse (mv₀ k)), ← hy_reidx r2 (fun k => matLogHouse (mv k))]
  rw [germ_stage_congr hr1, germ_stage_congr hr2]
  exact hy_eq_iff_ev.mpr ((hαe.and hme).mono fun k ⟨he, hm⟩ => by
    have : ∀ {β₁ β₂ : Type} (e : β₁ = β₂)
        (A₁ : Matrix β₁ β₁ (MonoidAlgebra D.K Gate))
        (A₂ : Matrix β₂ β₂ (MonoidAlgebra D.K Gate)),
        (⟨Matrix β₁ β₁ (MonoidAlgebra D.K Gate), A₁⟩ : GermKit.D.{0}) =
          ⟨Matrix β₂ β₂ (MonoidAlgebra D.K Gate), A₂⟩ →
        matLogHouse A₁ = matLogHouse A₂ := by
      intro β₁ β₂ e A₁ A₂ h; subst e; rw [op_mat_eq_of_payload h]
    exact this he _ _ hm)

theorem matLogHouse_spec {K : Type} [Field K] [NumberField K] {α : Type} [Finite α]
    (A : Matrix α α (MonoidAlgebra K Gate)) :
    0 ≤ matLogHouse A ∧ ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp (matLogHouse A) := by
  let s := {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c}
  change sInf s ∈ s
  refine IsClosed.csInf_mem ?_ ?_ ⟨0, fun _ hc => hc.1⟩
  · unfold s
    rw [Set.ofPred_and]
    refine isClosed_Ici.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g =>
      isClosed_iInter fun _ => isClosed_le continuous_const Real.continuous_exp
  obtain ⟨M, hM⟩ := Finite.exists_le fun t :
      (Σ i : α, Σ j : α, (A i j).coeff.support) × Arch K => ‖t.2 ((A t.1.1 t.1.2.1).coeff t.1.2.2)‖
  refine ⟨max 0 M, le_max_left _ _, fun i j g v => ?_⟩
  by_cases e : (A i j).coeff g = 0
  · simp [e, Real.exp_nonneg]
  refine le_trans (hM (⟨i, j, g, Finsupp.mem_support_iff.mpr e⟩, v)) ?_
  linarith [Real.add_one_le_exp (max 0 M), le_max_right (0 : ℝ) M]

theorem matLogHouse_le {K : Type} [Field K] [NumberField K] {α : Type}
    (A : Matrix α α (MonoidAlgebra K Gate)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c) :
    matLogHouse A ≤ c :=
  csInf_le ⟨0, fun _ he => he.1⟩ ⟨hc, hb⟩

theorem op_fintype_ev {D : Script} {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : D.S.token = g j α) : ∀ᶠ k in base j, Nonempty (Fintype (α k)) := by
  have hF : (FintObj D.S).token = g j (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken]
    change G.map Fintype D.S.token = _; rw [hα, G.map_g]
  obtain ⟨rf, fv, _⟩ := exists_pay ((tok_payload D.idx.idxFin).trans hF)
  exact reidx_ev_back rf (Eventually.of_forall fun k => ⟨fv k⟩)

theorem op_finite_ev {D : Script} {j : ShelfModel.Stage} {α : Sample → Type}
    (hα : D.S.token = g j α) : ∀ᶠ k in base j, Finite (α k) :=
  (op_fintype_ev hα).mono fun _ ⟨inst⟩ => @Finite.of_fintype _ inst

theorem op_logHouse_nonneg {D : Script} (M : D.R) : (0 : Hy ℝ) ≤ Op.logHouse M := by
  obtain ⟨rm, mv₀, hmv₀⟩ := op_pay_canon M
  have hαm : D.S.token = g rm.stage (fun k => opCanonA D (rm k)) :=
    (opCanon_hS D).trans (g_reidx rm (opCanonA D)).symm
  rw [op_logHouse_eq M hαm mv₀ hmv₀,
    show (0 : Hy ℝ) = germ rm.stage (fun _ => (0 : ℝ)) from (germ_const _ 0).symm]
  exact hy_le_iff_ev.mpr ((op_finite_ev hαm).mono fun k _ => (matLogHouse_spec (mv₀ k)).1)

theorem op_cast_nonneg (n : Hy ℕ) : (0 : Hy ℝ) ≤ hnatToReal n := by
  obtain ⟨j, nv, hnv⟩ := hy_nat_eq_germ n
  rw [hnv, hnat_to_real_germ,
    show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
  exact hy_le_iff_ev.mpr (Eventually.of_forall fun k => Nat.cast_nonneg (nv k))

theorem op_cast_pos {D : Script} : (0 : Hy ℝ) < hnatToReal D.n := by
  have hlt := (much2_one_iff (hnatToReal D.n)).mp D.fits.large 1
  rw [abs_of_nonneg (op_cast_nonneg D.n)] at hlt
  have h01 : (0 : Hy ℝ) ≤ std ((1 : ℕ) : ℝ) := by
    rw [std_eq_germ .first, show (0 : Hy ℝ) = germ .first (fun _ => (0 : ℝ)) from (germ_const _ 0).symm]
    exact hy_le_iff_ev.mpr (Eventually.of_forall fun _ => by norm_num)
  exact lt_of_le_of_lt h01 hlt

theorem op_pair_real_nat (x : Hy ℝ) (n : Hy ℕ) :
    ∃ (j : ShelfModel.Stage) (xv : Sample → ℝ) (nv : Sample → ℕ),
      x = germ j xv ∧ hnatToReal n = germ j (fun k => (nv k : ℝ)) := by
  obtain ⟨j1, xv, hx1⟩ := hy_real_eq_germ x
  obtain ⟨j2, nv, hn2⟩ := hy_nat_eq_germ n
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  exact ⟨j, fun k => xv (r1 k), fun k => nv (r2 k),
    hx1.trans (hy_reidx r1 xv).symm,
    by rw [hn2, hnat_to_real_germ]; exact (hy_reidx r2 (fun k => (nv k : ℝ))).symm⟩

theorem st_div_of_small {n : Hy ℕ} {x : Hy ℝ} (hn : Much 2 (1 : Hy ℝ) (hnatToReal n))
    (hx : Much 2 x (hnatToReal n)) : HasSt (x / hnatToReal n) 0 := by
  rw [hasSt_iff]
  intro ε hε
  obtain ⟨j, xv, nv, hxv, hnv⟩ := op_pair_real_nat x n
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hnn : (0 : Hy ℝ) ≤ hnatToReal n := op_cast_nonneg n
  have h1 : (std ((2 : ℝ) ^ k) : Hy ℝ) * |x| ≤ hnatToReal n := by
    rw [← two_pow_eq_std]
    have hnot : ¬ (hnatToReal n ≤ (2 : Hy ℝ) ^ k * |x|) := fun hle =>
      hx ⟨k, by simpa [max_eq_left (by norm_num : |(2 : Hy ℝ)| ≤ 2), abs_of_nonneg hnn] using hle⟩
    exact le_of_not_ge hnot
  have hpos_ev : ∀ᶠ i in base j, 0 < (nv i : ℝ) := by
    have hlt := (much2_one_iff (hnatToReal n)).mp hn 1
    rw [abs_of_nonneg hnn] at hlt
    have h01 : (0 : Hy ℝ) < std ((1 : ℕ) : ℝ) := by
      rw [std_eq_germ j, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
      exact hy_lt_iff_ev.mpr (Eventually.of_forall fun _ => by norm_num)
    have h0n : (0 : Hy ℝ) < hnatToReal n := lt_trans h01 hlt
    rw [hnv, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm] at h0n
    exact hy_lt_iff_ev.mp h0n
  have hev : ∀ᶠ i in base j, (2 : ℝ) ^ k * |xv i| ≤ (nv i : ℝ) := by
    rw [hxv, hnv, std_eq_germ j, hy_abs_germ, hy_mul_germ] at h1
    exact hy_le_iff_ev.mp h1
  rw [hxv, hnv, std_eq_germ j 0,
    hy_div_germ, hy_sub_germ, hy_abs_germ, std_eq_germ j]
  exact hy_lt_iff_ev.mpr ((hev.and hpos_ev).mono fun i ⟨hi, hni⟩ => by
    rw [sub_zero, abs_div, abs_of_pos hni, div_lt_iff₀ hni]
    have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hε2 : 1 < ε * (2 : ℝ) ^ k := by
      have := (div_lt_iff₀ hε).mp hk
      nlinarith
    nlinarith [abs_nonneg (xv i)])

theorem op_good_hasSt {D : Script} {f : D.R} (hf : Op.Good D.n f) :
    HasSt (Op.logHouse f / hnatToReal D.n) (Op.cost D.n f) := by
  obtain ⟨j, fv, nv, hfv, hnv⟩ := op_pair_real_nat (Op.logHouse f) D.n
  obtain ⟨M, hM⟩ := (grow2_iff _ _).mp hf.bound
  have hnn : (0 : Hy ℝ) ≤ Op.logHouse f := op_logHouse_nonneg f
  have hpos : (0 : Hy ℝ) < hnatToReal D.n := op_cast_pos (D := D)
  have hle : Op.logHouse f / hnatToReal D.n ≤ std ((2 : ℝ) ^ M) := by
    have hM' : Op.logHouse f ≤ std ((2 : ℝ) ^ M) * hnatToReal D.n := by
      simpa [abs_of_nonneg hnn, abs_of_pos hpos, two_pow_eq_std] using hM
    exact (div_le_iff₀ hpos).mpr hM'
  have hge : (0 : Hy ℝ) ≤ Op.logHouse f / hnatToReal D.n := div_nonneg hnn hpos.le
  let x := Op.logHouse f / hnatToReal D.n
  let S := {r : ℝ | std r ≤ x}
  have hne : S.Nonempty := ⟨0, show std 0 ≤ x by simpa [std_zero_eq] using hge⟩
  have hbdd : BddAbove S := ⟨(2 : ℝ) ^ M, fun r hr => by
    have hle' : (std r : Hy ℝ) ≤ std ((2 : ℝ) ^ M) := hr.trans hle
    rw [std_eq_germ j, std_eq_germ j] at hle'
    obtain ⟨_, hi⟩ := (hy_le_iff_ev.mp hle').exists
    exact hi⟩
  change HasSt x (sSup S)
  rw [hasSt_iff]
  intro ε hε
  have hlt1 : std (sSup S - ε / 2) ≤ x := by
    obtain ⟨r, hr, hrt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ (half_pos hε))
    have : (std (sSup S - ε / 2) : Hy ℝ) ≤ std r := by
      rw [std_eq_germ j, std_eq_germ j]
      exact hy_le_iff_ev.mpr (Eventually.of_forall fun _ => hrt.le)
    exact this.trans hr
  have hlt2 : x < std (sSup S + ε / 2) := by
    by_contra h; push Not at h
    linarith [le_csSup hbdd h]
  have h1 : x - std (sSup S) < std ε := by
    refine lt_of_lt_of_le (sub_lt_sub_right hlt2 _) ?_
    rw [std_eq_germ j, std_eq_germ j, hy_sub_germ, std_eq_germ j]
    exact hy_le_iff_ev.mpr (Eventually.of_forall fun _ => by linarith)
  have h2 : -(std ε) < x - std (sSup S) := by
    refine lt_of_lt_of_le ?_ (sub_le_sub_right hlt1 _)
    rw [std_eq_germ j (sSup S - ε / 2), std_eq_germ j (sSup S), hy_sub_germ,
      ← std_neg_eq, std_eq_germ j (-ε)]
    exact hy_lt_iff_ev.mpr (Eventually.of_forall fun _ => by linarith)
  exact abs_lt.mpr ⟨h2, h1⟩

theorem op_good_cost_nonneg {D : Script} {f : D.R} (hf : Op.Good D.n f) :
    0 ≤ Op.cost D.n f :=
  (hasSt_le_iff hasSt_zero (op_good_hasSt hf)).mpr
    (Or.inl (div_nonneg (op_logHouse_nonneg f) (op_cast_pos (D := D)).le))

end OpCostProps

/-! ## Part 5b: `Op.Good`, `Op.Rat`, `qpow`, and `Script` width helpers -/

section OpAlgebraProps

open Classical

theorem qLog_def_hasSt {D : Script} (p : Nat.Primes) (d : ℝ) :
    HasSt (hintToReal (Op.qExponent D.n p d) * std (Real.log p.val) / hnatToReal D.n) d := by
  have h1 := qExponent_hasSt (D := D) p d
  rw [mul_div_right_comm]
  have h2 := hasSt_mul h1 (hasSt_of_std (Real.log p.val))
  rwa [div_mul_cancel₀ _ (prime_log_pos p).ne'] at h2

theorem op_good_of_mat_le {D : Script} {f : D.R} {x : Hy ℝ} {c : ℝ}
    (hs : Op.FiniteSupport f) (hi : Op.Integral f)
    (hb : Op.logHouse f ≤ x) (hx : HasSt (x / hnatToReal D.n) c) (hc : 0 ≤ c) :
    Op.Good D.n f ∧ Op.cost D.n f ≤ c := by
  have hnn := op_logHouse_nonneg f
  have hpos := op_cast_pos (D := D)
  have hgrow : Grow 2 (Op.logHouse f) (hnatToReal D.n) := by
    rw [grow2_iff]
    obtain ⟨k, hk⟩ := exists_nat_gt (c + 1)
    have hlt_x : x / hnatToReal D.n < std (c + 1) := by
      have h1 := (hasSt_iff _ _).mp hx 1 one_pos
      have hsub : x / hnatToReal D.n - std c < std 1 := (abs_lt.mp h1).2
      have hadd : std (c + 1) = std c + std 1 := by
        rw [std_eq_germ .first, std_eq_germ .first, std_eq_germ .first, hy_add_germ]
      rw [hadd]; linarith
    have h2k : (std (c + 1) : Hy ℝ) ≤ (2 : Hy ℝ) ^ k := by
      rw [two_pow_eq_std, std_eq_germ .first, std_eq_germ .first]
      refine hy_le_iff_ev.mpr (Eventually.of_forall fun _ => ?_)
      have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      linarith
    have hdiv : Op.logHouse f / hnatToReal D.n ≤ (2 : Hy ℝ) ^ k :=
      (div_le_div_of_nonneg_right hb hpos.le).trans (hlt_x.le.trans h2k)
    refine ⟨k, ?_⟩
    have := (div_le_iff₀ hpos).mp hdiv
    rwa [abs_of_nonneg hnn, abs_of_pos hpos]
  have hg : Op.Good D.n f := ⟨hs, hi, hgrow⟩
  exact ⟨hg, (hasSt_le_iff (op_good_hasSt hg) hx).mpr
    (Or.inl (div_le_div_of_nonneg_right hb hpos.le))⟩

theorem op_good_of_mat_bdd_zero {D : Script} {f : D.R}
    (hs : Op.FiniteSupport f) (hi : Op.Integral f)
    (hb : Op.logHouse f = 0) : Op.Good D.n f ∧ Op.cost D.n f = 0 := by
  obtain ⟨hg, hle⟩ := op_good_of_mat_le hs hi hb.le
    (by simpa [zero_div] using hasSt_zero) le_rfl
  exact ⟨hg, le_antisymm hle (op_good_cost_nonneg hg)⟩

theorem op_pay_zero_canon {D : Script} :
    pay (opCanonS D) (fun k => (0 : Matrix (opCanonA D k) (opCanonA D k) (MonoidAlgebra D.K Gate))) =
      payload (0 : D.R) := by
  have hpz : payload (0 : D.R) =
      G.map (fun α => (⟨Matrix α α (MonoidAlgebra D.K Gate), 0⟩ : GermKit.D.{0})) D.S.token := by
    change payload (fromPayload (HMatrix D.S D.S (MonoidAlgebra D.K Gate)) _ _) = _
    exact payload_fromPayload_eq _ _
  rw [hpz, opCanon_hS D, G.map_g]; rfl

theorem op_pay_one {D : Script} :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type)
      (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate)),
      D.S.token = g j α ∧
      pay j mv = payload (1 : D.R) ∧
      ∀ᶠ k in base j, ∀ i j' g', (mv k i j').coeff g' = 0 ∨ (mv k i j').coeff g' = 1 ∧ g' = 1 := by
  obtain ⟨j, α, dv, xv, hα, _, hD_ev, hx, hpay⟩ := op_scalar_rep (D := D) (1 : Hy D.K)
  rw [op_scalar_one] at hpay
  let mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate) := fun k =>
    if h : (dv k).type = DecidableEq (α k) then
      letI := cast h (dv k).val
      Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (1 : Gate) (xv k))
    else 0
  have hxv : ∀ᶠ k in base j, xv k = 1 := by
    rw [show (1 : Hy D.K) = germ j (fun _ => (1 : D.K)) from (germ_const j 1).symm] at hx
    exact hy_eq_iff_ev.mp hx.symm
  refine ⟨j, α, mv, hα, ?_, ?_⟩
  · change g j (fun k => (⟨Matrix (α k) (α k) (MonoidAlgebra D.K Gate), mv k⟩ : GermKit.D.{0})) = _
    rw [hpay]; apply congrArg (g j); funext k; dsimp only [mv]; split <;> rfl
  · refine (hD_ev.and hxv).mono fun k ⟨hd, hv⟩ i j' g' => ?_
    dsimp only [mv]; rw [dite_eq_left hd]
    letI := cast hd (dv k).val
    by_cases hij : i = j'
    · subst hij; rw [Matrix.diagonal_apply_eq, hv]
      by_cases hg : (1 : Gate) = g'
      · right; subst hg; exact ⟨by simp, rfl⟩
      · left; exact Finsupp.single_eq_of_ne (Ne.symm hg)
    · left; rw [Matrix.diagonal_apply_ne _ hij]; rfl

theorem op_good_zero_and_cost {D : Script} :
    Op.Good D.n (0 : D.R) ∧ Op.cost D.n (0 : D.R) = 0 := by
  have hS := opCanon_hS D
  have hpay := op_pay_zero_canon (D := D)
  have hs : Op.FiniteSupport (0 : D.R) := ⟨∅, Set.finite_empty,
    (op_supported_iff 0 ∅ hS _ hpay).mpr (Eventually.of_forall fun _ _ _ _ h => (h rfl).elim)⟩
  have hi : Op.Integral (0 : D.R) :=
    (op_integral_iff 0 hS _ hpay).mpr (Eventually.of_forall fun _ _ _ _ => isIntegral_zero)
  have hb : Op.logHouse (0 : D.R) = 0 := by
    rw [op_logHouse_eq 0 hS _ hpay,
      show (0 : Hy ℝ) = germ (opCanonS D) (fun _ => (0 : ℝ)) from (germ_const _ 0).symm]
    refine hy_eq_iff_ev.mpr ((op_finite_ev hS).mono fun k _ => ?_)
    exact le_antisymm (matLogHouse_le _ le_rfl (fun _ _ _ _ => by simp [Real.exp_zero]))
      (matLogHouse_spec _).1
  exact op_good_of_mat_bdd_zero hs hi hb

theorem op_good_zero {D : Script} : Op.Good D.n (0 : D.R) := op_good_zero_and_cost.1
theorem op_cost_zero {D : Script} : Op.cost D.n (0 : D.R) = 0 := op_good_zero_and_cost.2

theorem op_good_one_and_cost {D : Script} :
    Op.Good D.n (1 : D.R) ∧ Op.cost D.n (1 : D.R) = 0 := by
  obtain ⟨j, α, mv, hα, hmv, hbin⟩ := op_pay_one (D := D)
  have hs : Op.FiniteSupport (1 : D.R) := ⟨{1}, Set.finite_singleton 1,
    (op_supported_iff 1 {1} hα mv hmv).mpr (hbin.mono fun k hk i j' g' hne => by
      rcases hk i j' g' with h0 | ⟨_, hg⟩
      · exact (hne h0).elim
      · exact hg)⟩
  have hi : Op.Integral (1 : D.R) :=
    (op_integral_iff 1 hα mv hmv).mpr (hbin.mono fun k hk i j' g' => by
      rcases hk i j' g' with h0 | ⟨h1, _⟩
      · rw [h0]; exact isIntegral_zero
      · rw [h1]; exact isIntegral_one)
  have hb : Op.logHouse (1 : D.R) = 0 := by
    rw [op_logHouse_eq 1 hα mv hmv,
      show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
    refine hy_eq_iff_ev.mpr (((op_finite_ev hα).and hbin).mono fun k ⟨_, hk⟩ => ?_)
    refine le_antisymm (matLogHouse_le _ le_rfl fun i j' g' v => ?_) (matLogHouse_spec _).1
    rcases hk i j' g' with h0 | ⟨h1, _⟩
    · simp [h0]
    · simp [h1]
  exact op_good_of_mat_bdd_zero hs hi hb

theorem op_good_one {D : Script} : Op.Good D.n (1 : D.R) := op_good_one_and_cost.1
theorem op_cost_one {D : Script} : Op.cost D.n (1 : D.R) = 0 := op_good_one_and_cost.2

theorem op_pay_add_mul {D : Script} (A B : D.R) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type)
      (af : ∀ k, Fintype (α k))
      (av bv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate)),
      D.S.token = g j α ∧
      pay j av = payload A ∧
      pay j bv = payload B ∧
      pay j (fun k => av k + bv k) = payload (A + B) ∧
      pay j (fun k => letI := af k; av k * bv k) = payload (A * B) := by
  have hS₀ := opCanon_hS D
  obtain ⟨ra, av₀, hav₀⟩ := op_pay_canon A
  obtain ⟨rb, bv₀, hbv₀⟩ := op_pay_canon B
  have hF₀ : (FintObj D.S).token = g (opCanonS D) (fun k => Fintype (opCanonA D k)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken]
    change G.map Fintype D.S.token = _; rw [hS₀, G.map_g]
  obtain ⟨rf, fv₀, hfv₀⟩ := exists_pay ((tok_payload D.idx.idxFin).trans hF₀)
  let j0 := ra.stage.joint rb.stage
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left ra.stage rb.stage)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right ra.stage rb.stage)
  let j := j0.joint rf.stage
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_left j0 rf.stage)
  let r3 := Reidx.grow (ShelfModel.Stage.le_joint_right j0 rf.stage)
  let qa := ra.comp (r1.comp r0)
  let qb := rb.comp (r2.comp r0)
  let qf := rf.comp r3
  let α : Sample → Type := fun k => opCanonA D (qa k)
  have hα_a : D.S.token = g j α := hS₀.trans (g_reidx qa (opCanonA D)).symm
  have hα_b : D.S.token = g j (fun k => opCanonA D (qb k)) := hS₀.trans (g_reidx qb (opCanonA D)).symm
  have hα_f : D.S.token = g j (fun k => opCanonA D (qf k)) := hS₀.trans (g_reidx qf (opCanonA D)).symm
  have heq_b : ∀ᶠ k in base j, opCanonA D (qb k) = α k := geq.mp (hα_b.symm.trans hα_a)
  have heq_f : ∀ᶠ k in base j, opCanonA D (qf k) = α k := geq.mp (hα_f.symm.trans hα_a)
  obtain ⟨rg, hrg_eq, hrg⟩ := reindex_of_eventually (heq_b.and heq_f)
  let α' : Sample → Type := fun k => α (rg k)
  have hα' : D.S.token = g j α' :=
    hα_a.trans ((g_reidx rg α).symm.trans (congrArg (fun st => g st α') hrg_eq))
  let av' : ∀ k, Matrix (α' k) (α' k) (MonoidAlgebra D.K Gate) := fun k => av₀ (r1 (r0 (rg k)))
  let bv' : ∀ k, Matrix (α' k) (α' k) (MonoidAlgebra D.K Gate) := fun k =>
    cast (congrArg (fun γ => Matrix γ γ (MonoidAlgebra D.K Gate)) (hrg k).1) (bv₀ (r2 (r0 (rg k))))
  let af' : ∀ k, Fintype (α' k) := fun k =>
    cast (congrArg Fintype (hrg k).2) (fv₀ (r3 (rg k)))
  have hav' : pay j av' = payload A := by
    have h1 := g_reidx (r1.comp (r0.comp rg)) (fun k =>
      (⟨Matrix (opCanonA D (ra k)) (opCanonA D (ra k)) (MonoidAlgebra D.K Gate), av₀ k⟩ : GermKit.D.{0}))
    have h2 : rg.stage = j := hrg_eq
    exact (congrArg (fun st => g st _) h2.symm).trans (h1.trans hav₀)
  have hbv' : pay j bv' = payload B := by
    have h1 := g_reidx (r2.comp (r0.comp rg)) (fun k =>
      (⟨Matrix (opCanonA D (rb k)) (opCanonA D (rb k)) (MonoidAlgebra D.K Gate), bv₀ k⟩ : GermKit.D.{0}))
    have h2 : rg.stage = j := hrg_eq
    refine Eq.trans ?_ (h1.trans hbv₀)
    have hstep : pay j bv' = g rg.stage (fun k =>
        (⟨Matrix (opCanonA D (qb (rg k))) (opCanonA D (qb (rg k))) (MonoidAlgebra D.K Gate),
          bv₀ (r2 (r0 (rg k)))⟩ : GermKit.D.{0})) := by
      have hd_cast : ∀ {β γ : Type} (e : γ = β) (M : Matrix γ γ (MonoidAlgebra D.K Gate)),
          (⟨Matrix β β (MonoidAlgebra D.K Gate),
            cast (congrArg (fun δ => Matrix δ δ (MonoidAlgebra D.K Gate)) e) M⟩ : GermKit.D.{0}) =
          ⟨Matrix γ γ (MonoidAlgebra D.K Gate), M⟩ := by
        intro β γ e M; subst e; rfl
      rw [h2]; exact geq.mpr (Eventually.of_forall fun k => hd_cast (hrg k).1 _)
    exact hstep
  have hfv' : pay j af' = payload D.idx.idxFin := by
    have h1 := g_reidx (r3.comp rg) (fun k =>
      (⟨Fintype (opCanonA D (rf k)), fv₀ k⟩ : GermKit.D.{0}))
    have h2 : rg.stage = j := hrg_eq
    refine Eq.trans ?_ (h1.trans hfv₀)
    have hstep : pay j af' = g rg.stage (fun k =>
        (⟨Fintype (opCanonA D (qf (rg k))), fv₀ (r3 (rg k))⟩ : GermKit.D.{0})) := by
      have hd_cast : ∀ {β γ : Type} (e : γ = β) (F : Fintype γ),
          (⟨Fintype β, cast (congrArg Fintype e) F⟩ : GermKit.D.{0}) = ⟨Fintype γ, F⟩ := by
        intro β γ e F; subst e; rfl
      rw [h2]; exact geq.mpr (Eventually.of_forall fun k => hd_cast (hrg k).2 _)
    exact hstep
  refine ⟨j, α', af', av', bv', hα', hav', hbv', ?_, ?_⟩
  · have hadd_pay : payload (A + B) =
        G.map₃ (fun αx a b => (⟨Matrix αx αx (MonoidAlgebra D.K Gate),
          dToMat αx (MonoidAlgebra D.K Gate) a + dToMat αx (MonoidAlgebra D.K Gate) b⟩ : GermKit.D.{0}))
          D.S.token (payload A) (payload B) := by
      change payload (fromPayload (HMatrix D.S D.S (MonoidAlgebra D.K Gate)) _ _) = _
      exact payload_fromPayload_eq _ _
    rw [hadd_pay, hα', ← hav', ← hbv']
    change g j _ = G.map₃ _ (g j _) (g j _) (g j _)
    rw [G.map₃_g]
    exact geq.mpr (Eventually.of_forall fun k => by simp only [dToMat_mk])
  · have hD₀ : (DecEqObj D.S).token = g (opCanonS D) (fun k => DecidableEq (opCanonA D k)) := by
      rw [DecEqObj, obj₁, NSA.Obj.token_ofToken]
      change G.map DecidableEq D.S.token = _; rw [hS₀, G.map_g]
    obtain ⟨rd, dv₀, hdv₀⟩ := exists_pay ((tok_payload D.idx.idxDec).trans hD₀)
    rw [payload_op_mul (D := D) A B, show instScriptHIdx D = D.idx from rfl]
    let j1 := j.joint rd.stage
    let s1 := Reidx.grow (ShelfModel.Stage.le_joint_left j rd.stage)
    let s2 := Reidx.grow (ShelfModel.Stage.le_joint_right j rd.stage)
    have hα_s1 : D.S.token = g j1 (fun k => α' (s1 k)) := hα'.trans (g_reidx s1 α').symm
    have hfv_s1 : payload D.idx.idxFin = g j1 (fun k =>
        (⟨Fintype (α' (s1 k)), af' (s1 k)⟩ : GermKit.D.{0})) :=
      hfv'.symm.trans (g_reidx s1 _).symm
    have hdv_s1 : payload D.idx.idxDec = g j1 (fun k =>
        (⟨DecidableEq (opCanonA D (rd (s2 k))), dv₀ (s2 k)⟩ : GermKit.D.{0})) :=
      hdv₀.symm.trans (g_reidx s2 _).symm
    have hav_s1 : payload A = g j1 (fun k =>
        (⟨Matrix (α' (s1 k)) (α' (s1 k)) (MonoidAlgebra D.K Gate), av' (s1 k)⟩ : GermKit.D.{0})) :=
      hav'.symm.trans (g_reidx s1 _).symm
    have hbv_s1 : payload B = g j1 (fun k =>
        (⟨Matrix (α' (s1 k)) (α' (s1 k)) (MonoidAlgebra D.K Gate), bv' (s1 k)⟩ : GermKit.D.{0})) :=
      hbv'.symm.trans (g_reidx s1 _).symm
    have hmul_lhs : pay j (fun k => letI := af' k; av' k * bv' k) =
        g j1 (fun k => (⟨Matrix (α' (s1 k)) (α' (s1 k)) (MonoidAlgebra D.K Gate),
          letI := af' (s1 k); av' (s1 k) * bv' (s1 k)⟩ : GermKit.D.{0})) :=
      (g_reidx s1 _).symm
    have hDeq : ∀ᶠ k in base j1, DecidableEq (opCanonA D (rd (s2 k))) = DecidableEq (α' (s1 k)) := by
      have h1 : D.S.token = g j1 (fun k => opCanonA D (rd (s2 k))) :=
        hS₀.trans (g_reidx (rd.comp s2) (opCanonA D)).symm
      exact (geq.mp (h1.symm.trans hα_s1)).mono fun _ he => congrArg DecidableEq he
    rw [hmul_lhs, hidxTok, hα_s1, hfv_s1, hdv_s1, hav_s1, hbv_s1]
    simp only [G.map₂_g, G.map₃_g]
    refine geq.mpr (hDeq.mono fun k hdk => ?_)
    dsimp only
    rw [dite_eq_left ⟨trivial, hdk⟩]
    simp only [dToMat_mk]

theorem op_good_add_and_cost {D : Script} {A B : D.R}
    (hA : Op.Good D.n A) (hB : Op.Good D.n B) :
    Op.Good D.n (A + B) ∧ Op.cost D.n (A + B) ≤ max (Op.cost D.n A) (Op.cost D.n B) := by
  obtain ⟨j, α, af, av, bv, hα, hav, hbv, hadd, _⟩ := op_pay_add_mul A B
  obtain ⟨tA, htAf, htA⟩ := hA.supp
  obtain ⟨tB, htBf, htB⟩ := hB.supp
  have hs : Op.FiniteSupport (A + B) := ⟨tA ∪ tB, htAf.union htBf,
    (op_supported_iff (A + B) (tA ∪ tB) hα _ hadd).mpr (by
      have eA := (op_supported_iff A tA hα av hav).mp htA
      have eB := (op_supported_iff B tB hα bv hbv).mp htB
      exact (eA.and eB).mono fun k ⟨kA, kB⟩ i j' g' hne => by
        rw [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
        by_cases h0 : (av k i j').coeff g' = 0
        · rw [h0, zero_add] at hne; exact Or.inr (kB i j' g' hne)
        · exact Or.inl (kA i j' g' h0))⟩
  have hi : Op.Integral (A + B) :=
    (op_integral_iff (A + B) hα _ hadd).mpr (by
      have eA := (op_integral_iff A hα av hav).mp hA.integral
      have eB := (op_integral_iff B hα bv hbv).mp hB.integral
      exact (eA.and eB).mono fun k ⟨kA, kB⟩ i j' g' => by
        rw [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact (kA i j' g').add (kB i j' g'))
  have hb : Op.logHouse (A + B) ≤ max (Op.logHouse A) (Op.logHouse B) + 1 := by
    rw [op_logHouse_eq (A + B) hα _ hadd, op_logHouse_eq A hα av hav, op_logHouse_eq B hα bv hbv]
    rw [show max (germ j fun k => matLogHouse (av k)) (germ j fun k => matLogHouse (bv k)) =
        germ j (fun k => max (matLogHouse (av k)) (matLogHouse (bv k))) from by
      rcases le_total (germ j fun k => matLogHouse (av k)) (germ j fun k => matLogHouse (bv k)) with h | h
      · rw [max_eq_right h]; exact hy_eq_iff_ev.mpr ((hy_le_iff_ev.mp h).mono fun k hk => (max_eq_right hk).symm)
      · rw [max_eq_left h]; exact hy_eq_iff_ev.mpr ((hy_le_iff_ev.mp h).mono fun k hk => (max_eq_left hk).symm)]
    rw [show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j 1).symm, hy_add_germ]
    refine hy_le_iff_ev.mpr (Eventually.of_forall fun k => ?_)
    haveI : Finite (α k) := @Finite.of_fintype _ (af k)
    have spA := matLogHouse_spec (av k)
    have spB := matLogHouse_spec (bv k)
    refine matLogHouse_le _ (by linarith [le_trans spA.1 (le_max_left (matLogHouse (av k)) (matLogHouse (bv k)))]) fun i j' g' v => ?_
    rw [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    refine (norm_add_le _ _).trans ((add_le_add (spA.2 i j' g' v) (spB.2 i j' g' v)).trans ?_)
    rw [Real.exp_add]
    have h1 := Real.exp_le_exp.mpr (le_max_left (matLogHouse (av k)) (matLogHouse (bv k)))
    have h2 := Real.exp_le_exp.mpr (le_max_right (matLogHouse (av k)) (matLogHouse (bv k)))
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [Real.exp_pos (max (matLogHouse (av k)) (matLogHouse (bv k)))]
  have hst_max : HasSt ((max (Op.logHouse A) (Op.logHouse B) + 1) / hnatToReal D.n)
      (max (Op.cost D.n A) (Op.cost D.n B)) := by
    rw [add_div, ← max_div_div_right (op_cast_nonneg D.n)]
    have h10 : HasSt ((1 : Hy ℝ) / hnatToReal D.n) 0 := by
      refine st_div_of_small D.fits.large ?_
      intro ⟨m, hm⟩
      have hlt := (much2_one_iff (hnatToReal D.n)).mp D.fits.large (2 ^ m)
      have habs : |hnatToReal D.n| = hnatToReal D.n := abs_of_nonneg (op_cast_nonneg D.n)
      have hbad : std ((2 ^ m : ℕ) : ℝ) < hnatToReal D.n := by simpa [habs] using hlt
      have heq : (std ((2 ^ m : ℕ) : ℝ) : Hy ℝ) = (2 : Hy ℝ) ^ m * |(1 : Hy ℝ)| := by
        rw [abs_one, mul_one, two_pow_eq_std]; congr 1; push_cast; rfl
      rw [heq] at hbad
      exact not_lt_of_ge (by simpa [max_eq_left (by norm_num : |(2 : Hy ℝ)| ≤ 2), habs] using hm) hbad
    simpa only [add_zero] using hasSt_add (hasSt_max (op_good_hasSt hA) (op_good_hasSt hB)) h10
  exact op_good_of_mat_le hs hi hb hst_max ((op_good_cost_nonneg hA).trans (le_max_left _ _))

theorem op_good_add {D : Script} {A B : D.R} (hA : Op.Good D.n A) (hB : Op.Good D.n B) :
    Op.Good D.n (A + B) := (op_good_add_and_cost hA hB).1

theorem op_cost_add_le {D : Script} {A B : D.R} (hA : Op.Good D.n A) (hB : Op.Good D.n B) :
    Op.cost D.n (A + B) ≤ max (Op.cost D.n A) (Op.cost D.n B) := (op_good_add_and_cost hA hB).2

theorem norm_sum_exp {ι : Type} (s : Finset ι) {f : ι → ℂ} {a b : ℝ}
    (hs : (s.card : ℝ) ≤ Real.exp b) (h : ∀ i, ‖f i‖ ≤ Real.exp a) :
    ‖∑ i ∈ s, f i‖ ≤ Real.exp (a + b) := by
  refine (norm_sum_le_of_le _ fun i _ => h i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)

theorem op_good_mul_and_cost {D : Script} {A B : D.R}
    (hA : Op.Good D.n A) (hB : Op.Good D.n B) :
    Op.Good D.n (A * B) ∧ Op.cost D.n (A * B) ≤ Op.cost D.n A + Op.cost D.n B := by
  obtain ⟨j, α, af, av, bv, hα, hav, hbv, _, hmul⟩ := op_pay_add_mul A B
  obtain ⟨tA, htAf, htA⟩ := hA.supp
  obtain ⟨tB, htBf, htB⟩ := hB.supp
  let sA : Finset Gate := htAf.toFinset
  let sB : Finset Gate := htBf.toFinset
  let sAB : Finset Gate := sA.biUnion fun g1 => sB.image fun g2 => g1 * g2
  have eA := (op_supported_iff A tA hα av hav).mp htA
  have eB := (op_supported_iff B tB hα bv hbv).mp htB
  have hs : Op.FiniteSupport (A * B) := ⟨(sAB : Set Gate), sAB.finite_toSet,
    (op_supported_iff (A * B) (sAB : Set Gate) hα _ hmul).mpr (
      (eA.and eB).mono fun k ⟨kA, kB⟩ i j' g' hne => by
        letI := af k
        rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
        obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum] at hl
        obtain ⟨g1, hg1, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
        by_contra hnot
        apply hterm
        have h1 : g1 ∈ sA := htAf.mem_toFinset.mpr (kA i l g1 (Finsupp.mem_support_iff.mp hg1))
        have h2 : g1⁻¹ * g' ∉ sB := fun hm => hnot (Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨g1, h1, Finset.mem_image.mpr ⟨g1⁻¹ * g', hm, by simp⟩⟩))
        have h0 : (bv k l j').coeff (g1⁻¹ * g') = 0 := by
          by_contra hc; exact h2 (htBf.mem_toFinset.mpr (kB l j' _ hc))
        rw [h0, mul_zero])⟩
  have hi : Op.Integral (A * B) :=
    (op_integral_iff (A * B) hα _ hmul).mpr (by
      have iA := (op_integral_iff A hα av hav).mp hA.integral
      have iB := (op_integral_iff B hα bv hbv).mp hB.integral
      exact (iA.and iB).mono fun k ⟨kA, kB⟩ i j' g' => by
        letI := af k
        rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_induction _ (IsIntegral ℤ) (fun _ _ ha hb => ha.add hb) isIntegral_zero fun l _ => ?_
        rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
        refine Finset.sum_induction _ (IsIntegral ℤ) (fun _ _ ha hb => ha.add hb) isIntegral_zero fun g1 _ =>
          (kA i l g1).mul (kB l j' _))
  have hcard_eq : hnatToReal (hcard D.S) = germ j (fun k => ((@Fintype.card (α k) (af k) : ℕ) : ℝ)) := by
    have hc : hcard D.S = germ j (fun k => @Fintype.card (α k) (af k)) := by
      refine (germEquiv ℕ).injective ?_
      rw [hcard, Equiv.apply_symm_apply, hα, G.map_g]
      have h2 : (germEquiv ℕ) (germ j (fun k => @Fintype.card (α k) (af k))) =
          g j (fun k => @Fintype.card (α k) (af k)) := by simp [germ]
      rw [h2]
      exact geq.mpr (Eventually.of_forall fun k => by
        let _ := af k; exact Nat.card_eq_fintype_card)
    rw [hc, hnat_to_real_germ]
  have hb : Op.logHouse (A * B) ≤
      Op.logHouse A + Op.logHouse B + std (sA.card : ℝ) + hlog (hnatToReal (hcard D.S)) := by
    rw [op_logHouse_eq (A * B) hα _ hmul, op_logHouse_eq A hα av hav, op_logHouse_eq B hα bv hbv,
      std_eq_germ j, hcard_eq, show hlog (germ j fun k => ((@Fintype.card (α k) (af k) : ℕ) : ℝ)) =
        germ j (fun k => Real.log ((@Fintype.card (α k) (af k) : ℕ) : ℝ)) from hy_map_germ Real.log _,
      hy_add_germ, hy_add_germ, hy_add_germ]
    refine hy_le_iff_ev.mpr (eA.mono fun k kA => ?_)
    letI := af k
    haveI : Finite (α k) := Finite.of_fintype (α k)
    have spA := matLogHouse_spec (av k)
    have spB := matLogHouse_spec (bv k)
    have hnn_log : 0 ≤ Real.log (Fintype.card (α k) : ℝ) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (α k)) with hz | hp
      · simp [hz]
      · exact Real.log_nonneg (by exact_mod_cast hp)
    refine matLogHouse_le _ (by linarith [spA.1, spB.1, (Nat.cast_nonneg sA.card : (0 : ℝ) ≤ sA.card), hnn_log])
      fun i j' g' v => ?_
    rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
    by_cases hemp : Nonempty (α k)
    · have hcard_pos : (0 : ℝ) < (Fintype.card (α k) : ℝ) := by exact_mod_cast Fintype.card_pos
      refine norm_sum_exp Finset.univ (by rw [Finset.card_univ, Real.exp_log hcard_pos]) fun l => ?_
      rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
      have hsub : (av k i l).coeff.support ⊆ sA := fun g1 hg1 =>
        htAf.mem_toFinset.mpr (kA i l g1 (Finsupp.mem_support_iff.mp hg1))
      have hcs : ((av k i l).coeff.support.card : ℝ) ≤ Real.exp (sA.card : ℝ) := by
        have hle : ((av k i l).coeff.support.card : ℝ) ≤ (sA.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith [Real.add_one_le_exp (sA.card : ℝ)]
      refine norm_sum_exp (av k i l).coeff.support hcs fun g1 => ?_
      rw [map_mul, norm_mul, Real.exp_add]
      exact mul_le_mul (spA.2 i l g1 v) (spB.2 l j' _ v) (norm_nonneg _) (Real.exp_nonneg _)
    · haveI : IsEmpty (α k) := not_nonempty_iff.mp hemp
      simp [Real.exp_nonneg]
  have hst_sum : HasSt
      ((Op.logHouse A + Op.logHouse B + std (sA.card : ℝ) + hlog (hnatToReal (hcard D.S))) / hnatToReal D.n)
      (Op.cost D.n A + Op.cost D.n B) := by
    simp only [add_div]
    have h1 := hasSt_add (op_good_hasSt hA) (op_good_hasSt hB)
    have h2 : HasSt (std (sA.card : ℝ) / hnatToReal D.n) 0 := by
      refine st_div_of_small D.fits.large ?_
      intro ⟨m, hm⟩
      obtain ⟨r, hr⟩ := exists_nat_gt |(sA.card : ℝ)|
      have hlt := (much2_one_iff (hnatToReal D.n)).mp D.fits.large (2 ^ (m + r + 1))
      have habs : |hnatToReal D.n| = hnatToReal D.n := abs_of_nonneg (op_cast_nonneg D.n)
      have hbad : std ((2 : ℝ) ^ (m + r + 1)) < |hnatToReal D.n| := by
        simpa [Nat.cast_pow, Nat.cast_ofNat] using hlt
      have hbound : (2 : Hy ℝ) ^ m * |std (sA.card : ℝ)| ≤ std ((2 : ℝ) ^ (m + r + 1)) := by
        rw [abs_std_eq, two_pow_eq_std, std_eq_germ j, std_eq_germ j, std_eq_germ j, hy_mul_germ]
        refine hy_le_iff_ev.mpr (Eventually.of_forall fun _ => ?_)
        rw [pow_add, pow_add, pow_one]
        have hr2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m, pow_pos (by norm_num : (0 : ℝ) < 2) r]
      exact not_lt_of_ge (hm.trans (by
        simpa [max_eq_left (by norm_num : |(2 : Hy ℝ)| ≤ 2), habs] using hbound)) hbad
    have h3 : HasSt (hlog (hnatToReal (hcard D.S)) / hnatToReal D.n) 0 :=
      st_div_of_small D.fits.large D.fits.small
    simpa only [add_zero] using hasSt_add (hasSt_add h1 h2) h3
  exact op_good_of_mat_le hs hi hb hst_sum (add_nonneg (op_good_cost_nonneg hA) (op_good_cost_nonneg hB))

theorem op_good_mul {D : Script} {A B : D.R} (hA : Op.Good D.n A) (hB : Op.Good D.n B) :
    Op.Good D.n (A * B) := (op_good_mul_and_cost hA hB).1

theorem op_cost_mul_le {D : Script} {A B : D.R} (hA : Op.Good D.n A) (hB : Op.Good D.n B) :
    Op.cost D.n (A * B) ≤ Op.cost D.n A + Op.cost D.n B := (op_good_mul_and_cost hA hB).2

theorem op_good_rat {D : Script} {A : D.R} (hA : Op.Good D.n A) : Op.Rat D.n A :=
  ⟨1, one_ne_zero, by rw [op_scalar_one]; exact op_good_one, by rwa [op_scalar_one, one_mul]⟩

theorem op_rat_zero {D : Script} : Op.Rat D.n (0 : D.R) := op_good_rat op_good_zero
theorem op_rat_one {D : Script} : Op.Rat D.n (1 : D.R) := op_good_rat op_good_one

theorem op_rat_add {D : Script} {A B : D.R} (hA : Op.Rat D.n A) (hB : Op.Rat D.n B) :
    Op.Rat D.n (A + B) := by
  obtain ⟨x, hx, gx, a⟩ := hA
  obtain ⟨y, hy, gy, b⟩ := hB
  refine ⟨x * y, mul_ne_zero hx hy, by rw [op_scalar_mul]; exact op_good_mul gx gy, ?_⟩
  rw [mul_add, op_scalar_mul, mul_assoc, mul_assoc, (op_scalar_commute x _).left_comm A]
  exact op_good_add (op_good_mul gy a) (op_good_mul gx b)

theorem op_rat_mul {D : Script} {A B : D.R} (hA : Op.Rat D.n A) (hB : Op.Rat D.n B) :
    Op.Rat D.n (A * B) := by
  obtain ⟨x, hx, gx, a⟩ := hA
  obtain ⟨y, hy, gy, b⟩ := hB
  refine ⟨x * y, mul_ne_zero hx hy, by rw [op_scalar_mul]; exact op_good_mul gx gy, ?_⟩
  rw [op_scalar_mul, mul_assoc, (op_scalar_commute y A).left_comm B, ← mul_assoc]
  exact op_good_mul a b

theorem op_scalar_zero_eq {D : Script} :
    (Op.scalar (S := D.S) (G := Gate) (0 : Hy D.K) : D.R) = 0 := by
  obtain ⟨j, α, dv, xv, hα, _, hD_ev, hx0, hpay⟩ := op_scalar_rep (D := D) (0 : Hy D.K)
  have hxv : ∀ᶠ k in base j, xv k = 0 := by
    rw [show (0 : Hy D.K) = germ j (fun _ => (0 : D.K)) from (germ_const j 0).symm] at hx0
    exact hy_eq_iff_ev.mp hx0.symm
  apply payload_inj
  have hpz : payload (0 : D.R) =
      g j (fun k => (⟨Matrix (α k) (α k) (MonoidAlgebra D.K Gate), 0⟩ : GermKit.D.{0})) := by
    have : payload (0 : D.R) =
        G.map (fun α => (⟨Matrix α α (MonoidAlgebra D.K Gate), 0⟩ : GermKit.D.{0})) D.S.token := by
      change payload (fromPayload (HMatrix D.S D.S (MonoidAlgebra D.K Gate)) _ _) = _
      exact payload_fromPayload_eq _ _
    rw [this, hα]; rfl
  rw [hpay, hpz]
  refine geq.mpr ((hD_ev.and hxv).mono fun k ⟨hd, hv⟩ => ?_)
  dsimp only; rw [dite_eq_left hd]; congr 1
  let _ := cast hd (dv k).val; ext i j'; by_cases h : i = j' <;> simp [h, hv]

theorem op_rat_inv {D : Script} {x : Hy D.K}
    (h : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) x)) :
    Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) x⁻¹) := by
  by_cases hx : x = 0
  · subst hx; rw [inv_zero, op_scalar_zero_eq]; exact op_rat_zero
  obtain ⟨y, hy, gy, a⟩ := h
  refine ⟨y * x, mul_ne_zero hy hx, by rw [op_scalar_mul]; exact a, ?_⟩
  rw [← op_scalar_mul, mul_assoc, mul_inv_cancel₀ hx, mul_one]; exact gy

theorem op_scalar_ne_zero {D : Script} {x : Hy D.K} (hx : x ≠ 0) :
    (Op.scalar (S := D.S) (G := Gate) x : D.R) ≠ 0 := by
  intro h
  have h1 : (Op.scalar (S := D.S) (G := Gate) x⁻¹ : D.R) *
      (Op.scalar (S := D.S) (G := Gate) x : D.R) = 1 := by
    rw [← op_scalar_mul, inv_mul_cancel₀ hx, op_scalar_one]
  rw [h, mul_zero] at h1
  have := scriptPow_ne_zero_eq (D := D) ⟨2, Nat.prime_two⟩ 0
  have hz : scriptPow D ⟨2, Nat.prime_two⟩ 0 = (1 : D.R) := scriptPow_zero_eq ⟨2, Nat.prime_two⟩
  rw [hz] at this
  exact this h1.symm

theorem op_qpow_rep {D : Script} (q : Nat.Primes) (d : ℝ) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type)
      (mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra D.K Gate))
      (kv : Sample → ℤ),
      D.S.token = g j α ∧
      pay j mv = payload (scriptPow D q d) ∧
      Op.qExponent D.n q d = germ j kv ∧
      ∀ᶠ k in base j, ∀ i j' g',
        (i = j' ∧ g' = 1 ∧ (mv k i j').coeff g' = (q.val : D.K) ^ kv k) ∨
        ((i ≠ j' ∨ g' ≠ 1) ∧ (mv k i j').coeff g' = 0) := by
  obtain ⟨j1, α, dv, xv, hα1, _, hD_ev, hx, hpay⟩ :=
    op_scalar_rep (D := D) (Op.qScalar (K := D.K) D.n q d)
  obtain ⟨j2, kv, hkv⟩ := hy_int_eq_germ (Op.qExponent D.n q d)
  let j := j1.joint j2
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j2)
  have hα : D.S.token = g j (fun k => α (r1 k)) := hα1.trans (g_reidx r1 α).symm
  have hkv_j : Op.qExponent D.n q d = germ j (fun k => kv (r2 k)) :=
    hkv.trans (hy_reidx r2 kv).symm
  have hq_ev : ∀ᶠ k in base j, xv (r1 k) = (q.val : D.K) ^ kv (r2 k) := by
    have hq : Op.qScalar (K := D.K) D.n q d = germ j (fun k => (q.val : D.K) ^ kv (r2 k)) := by
      unfold Op.qScalar
      rw [std_eq_germ j q.val, hkv_j, hy_map2_germ]
    rw [hx, (hy_reidx r1 xv).symm] at hq
    exact hy_eq_iff_ev.mp hq
  have hD_j := reidx_ev r1 hD_ev
  let mv : ∀ k, Matrix (α (r1 k)) (α (r1 k)) (MonoidAlgebra D.K Gate) := fun k =>
    if h : (dv (r1 k)).type = DecidableEq (α (r1 k)) then
      letI := cast h (dv (r1 k)).val
      Matrix.diagonal (fun _ : α (r1 k) => MonoidAlgebra.single (1 : Gate) (xv (r1 k)))
    else 0
  refine ⟨j, fun k => α (r1 k), mv, fun k => kv (r2 k), hα, ?_, hkv_j, ?_⟩
  · change g j (fun k => (⟨Matrix (α (r1 k)) (α (r1 k)) (MonoidAlgebra D.K Gate), mv k⟩ : GermKit.D.{0})) = _
    rw [show scriptPow D q d = Op.scalar (Op.qScalar D.n q d) from rfl, hpay]
    have hg := g_reidx r1 (fun k =>
      if h : (dv k).type = DecidableEq (α k) then
        letI := cast h (dv k).val
        (⟨Matrix (α k) (α k) (MonoidAlgebra D.K Gate),
          Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (1 : Gate) (xv k))⟩ : GermKit.D.{0})
      else ⟨Matrix (α k) (α k) (MonoidAlgebra D.K Gate), 0⟩)
    rw [← hg]
    apply congrArg (g j); funext k; dsimp only [mv]; split <;> rfl
  · refine (hD_j.and hq_ev).mono fun k ⟨hd, hv⟩ i j' g' => ?_
    dsimp only [mv]; rw [dite_eq_left hd]
    letI := cast hd (dv (r1 k)).val
    by_cases hij : i = j'
    · subst hij; rw [Matrix.diagonal_apply_eq, hv]
      by_cases hg : (1 : Gate) = g'
      · left; subst hg; exact ⟨rfl, rfl, by simp⟩
      · right; exact ⟨Or.inr (Ne.symm hg), Finsupp.single_eq_of_ne (Ne.symm hg)⟩
    · right; exact ⟨Or.inl hij, by rw [Matrix.diagonal_apply_ne _ hij]; rfl⟩

theorem op_good_qpow_and_cost {D : Script} (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Op.Good D.n (scriptPow D q d) ∧ Op.cost D.n (scriptPow D q d) = d := by
  obtain ⟨j, α, mv, kv, hα, hmv, hkv, hrep⟩ := op_qpow_rep (D := D) q d
  have hknn : ∀ᶠ k in base j, 0 ≤ kv k := by
    have hqnn := qExponent_nonneg (D := D) q hd
    rw [hkv, show (0 : Hy ℤ) = germ j (fun _ => (0 : ℤ)) from (germ_const j 0).symm] at hqnn
    exact hy_le_iff_ev.mp hqnn
  have hs : Op.FiniteSupport (scriptPow D q d) := ⟨{1}, Set.finite_singleton 1,
    (op_supported_iff _ {1} hα mv hmv).mpr (hrep.mono fun k hk i j' g' hne => by
      rcases hk i j' g' with ⟨_, hg, _⟩ | ⟨_, h0⟩
      · exact hg
      · exact (hne h0).elim)⟩
  have hi : Op.Integral (scriptPow D q d) :=
    (op_integral_iff _ hα mv hmv).mpr ((hrep.and hknn).mono fun k ⟨hk, hkn⟩ i j' g' => by
      rcases hk i j' g' with ⟨_, _, hc⟩ | ⟨_, h0⟩
      · rw [hc, ← Int.toNat_of_nonneg hkn, zpow_natCast]
        exact (isIntegral_natCast _).pow _
      · rw [h0]; exact isIntegral_zero)
  have hqlog_eq : hintToReal (Op.qExponent D.n q d) * std (Real.log q.val) =
      germ j (fun k => (kv k : ℝ) * Real.log q.val) := by
    rw [hkv, hint_to_real_germ, std_eq_germ j, hy_mul_germ]
  have hlog_eq : Op.logHouse (scriptPow D q d) =
      hintToReal (Op.qExponent D.n q d) * std (Real.log q.val) := by
    rw [op_logHouse_eq _ hα mv hmv, hqlog_eq]
    obtain ⟨s₀⟩ := D.ne
    obtain ⟨ps, vs, _⟩ := exists_pay ((tok_payload s₀).trans hα)
    let jj := j.joint ps.stage
    let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j ps.stage)
    let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j ps.stage)
    have hα_jj : D.S.token = g jj (fun k => α (r1 k)) := hα.trans (g_reidx r1 α).symm
    have hα_eq : ∀ᶠ k in base jj, α (r1 k) = α (ps (r2 k)) :=
      geq.mp (hα_jj.symm.trans (hα.trans (g_reidx (ps.comp r2) α).symm))
    rw [← hy_reidx r1 (fun k => matLogHouse (mv k)),
      ← hy_reidx r1 (fun k => (kv k : ℝ) * Real.log q.val)]
    refine hy_eq_iff_ev.mpr (((op_finite_ev hα_jj).and
      ((reidx_ev r1 hrep).and ((reidx_ev r1 hknn).and hα_eq))).mono fun k ⟨_, hk, hkn, hαe⟩ => ?_)
    have hval_nn : 0 ≤ (kv (r1 k) : ℝ) * Real.log q.val :=
      mul_nonneg (by exact_mod_cast hkn) (prime_log_pos q).le
    have hexp_eq : Real.exp ((kv (r1 k) : ℝ) * Real.log q.val) = (q.val : ℝ) ^ kv (r1 k) := by
      have hp : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.pos
      rw [← Real.log_zpow, Real.exp_log (zpow_pos hp _)]
    apply le_antisymm
    · refine matLogHouse_le _ hval_nn fun i j' g' v => ?_
      rcases hk i j' g' with ⟨_, _, hc⟩ | ⟨_, h0⟩
      · rw [hc, hexp_eq, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast]
      · rw [h0, map_zero, norm_zero]; exact Real.exp_nonneg _
    · have sp := matLogHouse_spec (mv (r1 k))
      let a : α (r1 k) := cast hαe.symm (vs (r2 k))
      obtain ⟨v⟩ : Nonempty (Arch D.K) := inferInstance
      rcases hk a a 1 with ⟨_, _, hc⟩ | ⟨hbad, _⟩
      · have hle := sp.2 a a 1 v
        rw [hc, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast, ← hexp_eq] at hle
        exact Real.exp_le_exp.mp hle
      · exfalso; rcases hbad with hne | hne <;> exact hne rfl
  obtain ⟨hg, hle⟩ := op_good_of_mat_le hs hi hlog_eq.le (qLog_def_hasSt q d) hd
  have hge : d ≤ Op.cost D.n (scriptPow D q d) :=
    (hasSt_le_iff (qLog_def_hasSt (D := D) q d) (op_good_hasSt hg)).mpr
      (Or.inl (by rw [hlog_eq]))
  exact ⟨hg, le_antisymm hle hge⟩

theorem op_good_qpow {D : Script} (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Op.Good D.n (scriptPow D q d) := (op_good_qpow_and_cost q hd).1

theorem op_cost_qpow {D : Script} (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Op.cost D.n (scriptPow D q d) = d := (op_good_qpow_and_cost q hd).2

theorem op_rat_qpow {D : Script} (q : Nat.Primes) (d : ℝ) :
    Op.Rat D.n (scriptPow D q d) := by
  rcases le_total 0 d with hd | hd
  · exact op_good_rat (op_good_qpow q hd)
  · rw [← neg_neg d]; unfold scriptPow Op.qpow; rw [qScalar_neg]
    exact op_rat_inv (op_good_rat (op_good_qpow q (neg_nonneg.mpr hd)))

theorem script_wc_one {D : Script} {w w' : ℝ} (h : w ≤ w') :
    w + Op.cost D.n (1 : D.R) ≤ w' := by rwa [op_cost_one, add_zero]

theorem script_wc_pow {D : Script} (q : Nat.Primes) {d w w' : ℝ} (hd : 0 ≤ d) (h : w + d ≤ w') :
    w + Op.cost D.n (scriptPow D q d) ≤ w' := by rwa [op_cost_qpow q hd]

theorem script_wc_mul {D : Script} {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    u + Op.cost D.n (f * g) ≤ w := by linarith [op_cost_mul_le hf hg]

theorem script_wc_add {D : Script} {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {u v : ℝ} (h : u + Op.cost D.n f ≤ v) (k : u + Op.cost D.n g ≤ v) :
    u + Op.cost D.n (f + g) ≤ v := by
  have := (op_cost_add_le hf hg).trans (max_le (show _ ≤ v - u by linarith) (by linarith))
  linarith

theorem script_inverse_scalar {D : Script} {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f)
    (hne : f ≠ 0) : ∃ g : D.R, Op.Rat D.n g ∧ OpScalar g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨x, rfl⟩ := hsc
  have hx : x ≠ 0 := by rintro rfl; exact hne op_scalar_zero_eq
  exact ⟨Op.scalar x⁻¹, op_rat_inv hf, ⟨x⁻¹, rfl⟩,
    by rw [← op_scalar_mul, inv_mul_cancel₀ hx, op_scalar_one],
    by rw [← op_scalar_mul, mul_inv_cancel₀ hx, op_scalar_one]⟩

end OpAlgebraProps

end Conjectures.Bsd.ShaAvTapeP457RegColors
