import Conjectures.Bsd.ClosureRcCoreP331V1

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 OpenAI. All rights reserved.

Ported and adapted from openai/math at commit 25d68c071b4859f800ddbe07a3d51f37830104d2
(OAI/NumberTheory/RankCircuits/Frames/{Ambient,Basis,Cast,Domain,Minimum,Packing}.lean),
with a direct Korkine-Zolotarev Cholesky reduction establishing the tighter
`basisFactor d = d^2 * 4^d` bound required by `Conjectures.Bsd.RcCoreP331V1.Frames`.
-/

noncomputable section

namespace Conjectures.Bsd.RcCoreP331FramesRegionImpl

open Matrix MeasureTheory Topology
open Conjectures.Bsd.RcCoreP331V1.Frames

/-! ### Part 1: Cast helpers (`zv`, `zm`, `zg`) -/

section CastHelpers

variable {m n : Type*}

private lemma zv_apply (x : n → ℤ) (i : n) : zv x i = (x i : ℝ) := rfl

private lemma zv_zero : zv (0 : n → ℤ) = 0 := by ext; simp [zv]

private lemma zv_add (x y : n → ℤ) : zv (x + y) = zv x + zv y := by ext; simp [zv]

private lemma zv_sub (x y : n → ℤ) : zv (x - y) = zv x - zv y := by ext; simp [zv]

private lemma zv_zsmul (a : ℤ) (x : n → ℤ) : zv (a • x) = (a : ℝ) • zv x := by
  ext; simp [zv]

private lemma zv_injective : Function.Injective (zv (n := n)) := by
  intro x y h
  ext i
  have hi := congrFun h i
  simpa [zv] using hi

private lemma zv_eq_zero (x : n → ℤ) : zv x = 0 ↔ x = 0 := by
  rw [← zv_zero, zv_injective.eq_iff]

private def zm (A : Matrix n m ℤ) : Matrix n m ℝ := A.map (Int.castRingHom ℝ)

private lemma zv_mulVec [Fintype m] (A : Matrix n m ℤ) (x : m → ℤ) :
    zv (A *ᵥ x) = zm A *ᵥ zv x := by
  ext i
  simp [zv, zm, mulVec, dotProduct]

private lemma val_zg [Fintype n] [DecidableEq n] (g : GL n ℤ) : (zg g).val = zm g.val := rfl

private lemma zg_mul [Fintype n] [DecidableEq n] (g h : GL n ℤ) :
    zg (g * h) = zg g * zg h := map_mul _ g h

private lemma zg_one [Fintype n] [DecidableEq n] : zg (1 : GL n ℤ) = 1 := map_one _

private lemma zg_inv [Fintype n] [DecidableEq n] (g : GL n ℤ) :
    zg g⁻¹ = (zg g)⁻¹ := map_inv _ g

private lemma zg_star [Fintype n] [DecidableEq n] (g : GL n ℤ) :
    zg (star g) = star (zg g) := by
  apply Units.ext
  change zm (star g).val = (star (zg g)).val
  ext i j
  simp [zm, Units.coe_star, star_eq_conjTranspose, val_zg]

private lemma closedEmbedding_zv : IsClosedEmbedding (zv (n := n)) :=
  IsClosedEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real)

private lemma closedEmbedding_zm : IsClosedEmbedding (zm (n := n) (m := m)) :=
  IsClosedEmbedding.piMap (fun _ => closedEmbedding_zv)

private lemma closedEmbedding_zg [Fintype n] [DecidableEq n] :
    IsClosedEmbedding (zg (n := n)) :=
  IsClosedEmbedding.units_map (α := Matrix n n ℤ) (β := Matrix n n ℝ)
    (f := (Int.castRingHom ℝ).mapMatrix.toMonoidHom)
    closedEmbedding_zm

end CastHelpers

/-! ### Part 2: Packing bound and box volume -/

section Packing

private lemma mem_cube {n : Type*} {a b : ℝ} {x : n → ℝ} :
    x ∈ cube a b ↔ ∀ i, a ≤ x i ∧ x i < b := by
  simp [cube, Set.mem_pi]

private lemma measurable_cube {n : Type*} [Fintype n] (a b : ℝ) :
    MeasurableSet (cube (n := n) a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma volume_cube {n : Type*} [Fintype n] (a b : ℝ) :
    volume (cube (n := n) a b) = ENNReal.ofReal (b - a) ^ Fintype.card n := by
  simpa [cube] using (Real.volume_pi_Ico (a := fun _ : n => a) (b := fun _ => b))

private lemma mem_unit {n : Type*} (x : n → ℝ) (z : n → ℤ) :
    x - zv z ∈ cube 0 1 ↔ (fun i => ⌊x i⌋) = z := by
  simp [mem_cube, zv, funext_iff, Int.floor_eq_iff, sub_lt_iff_lt_add', sub_nonneg]

private lemma pack_unit_cover {n : Type*} (x : n → ℝ) : ∃ z, x - zv z ∈ cube 0 1 :=
  ⟨_, (mem_unit ..).mpr rfl⟩

theorem volume_le_of_pack {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (n → ℝ)} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z : n → ℤ, x - y = zv z → z = 0) :
    volume S ≤ 1 := by
  let f (z : n → ℤ) := {x | x ∈ S ∧ x - zv z ∈ cube 0 1}
  let g (z : n → ℤ) := (· + zv z) ⁻¹' f z
  have cover : S ⊆ ⋃ z, f z := by
    intro x hx
    obtain ⟨z, hz⟩ := pack_unit_cover x
    exact Set.mem_iUnion.mpr ⟨z, hx, hz⟩
  have disj : Pairwise (Function.onFun Disjoint g) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    have e := h (x + zv z) hz.1 (x + zv w) hw.1 (z - w) (by simp [zv_sub])
    exact ne (sub_eq_zero.mp e)
  have meas (z : n → ℤ) : MeasurableSet (g z) :=
    (hS.inter ((measurable_cube ..).preimage (measurable_id.sub_const _))).preimage
      (measurable_id.add_const _)
  calc
    volume S ≤ ∑' z, volume (f z) := (measure_mono cover).trans (measure_iUnion_le _)
    _ = ∑' z, volume (g z) := tsum_congr fun z => (measure_preimage_add_right ..).symm
    _ = volume (⋃ z, g z) := (measure_iUnion disj meas).symm
    _ ≤ volume (cube (n := n) 0 1) := measure_mono (Set.iUnion_subset fun z x hx => by
      have h' : (x + zv z) - zv z ∈ cube 0 1 := hx.2
      simpa using h')
    _ = 1 := by simp [volume_cube]

theorem volume_box {n : Type*} [Fintype n] [DecidableEq n]
    (g : GL n ℝ) {a b : ℝ} (h : a ≤ b) :
    volume (box g a b) = ENNReal.ofReal ((b - a) ^ Fintype.card n / |g.val.det|) := by
  change volume ((toLin' g.val) ⁻¹' cube a b) = _
  rw [← Measure.map_apply (toLin' g.val).continuous_of_finiteDimensional.measurable
      (measurable_cube ..),
    Real.map_matrix_volume_pi_eq_smul_volume_pi (GeneralLinearGroup.det_ne_zero g),
    smul_apply, volume_cube, smul_eq_mul, div_eq_mul_inv,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr h) _),
    ENNReal.ofReal_pow (sub_nonneg.mpr h),
    abs_inv, mul_comm]

end Packing

/-! ### Part 3: Ambient volume invariance -/

section Ambient

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
private lemma openEmbedding_val : IsOpenEmbedding (fun g : GL n ℝ => g.val) :=
  Units.isOpenEmbedding_val (R := Matrix n n ℝ)

private lemma openEmbedding_ambientVec : IsOpenEmbedding (ambientVec (n := n)) := by
  let f : Matrix n n ℝ →ₗ[ℝ] n × n → ℝ :=
    { toFun := Matrix.vec, map_add' := vec_add, map_smul' := vec_smul }
  let e := LinearEquiv.ofBijective f vec_bijective
  exact e.toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding.comp openEmbedding_val

private lemma vol_apply (s : Set (GL n ℝ)) :
    vol s = volume (ambientVec '' s) := by
  let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
  have : BorelSpace (GL n ℝ) := ⟨rfl⟩
  exact openEmbedding_ambientVec.measurableEmbedding.comap_apply _ _

open scoped Kronecker in
theorem vol_preimage {a b : GL n ℝ} (ha : abdet a = 1) (hb : abdet b = 1)
    {s : Set (GL n ℝ)}
    (hs : @MeasurableSet (GL n ℝ) (borel (GL n ℝ)) s) :
    vol ((fun x => a * x * b) ⁻¹' s) = vol s := by
  let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
  have : BorelSpace (GL n ℝ) := ⟨rfl⟩
  let A := b.valᵀ ⊗ₖ a.val
  have d : |A.det| = 1 := by
    unfold abdet at ha hb
    simp [A, det_kronecker, abs_mul, abs_pow, ha, hb]
  have ne : A.det ≠ 0 := by intro e; simp [e] at d
  let f := toLin' A
  have inj : Function.Injective f :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ne))
  have app (x : GL n ℝ) : f (ambientVec x) = ambientVec (a * x * b) := by
    have h := kronecker_mulVec_vec a.val x.val b.valᵀ
    rw [transpose_transpose] at h
    exact h
  have pre : ambientVec '' ((fun x => a * x * b) ⁻¹' s) = f ⁻¹' (ambientVec '' s) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, (app _).symm⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨x, rfl⟩ : ∃ x, y = a * x * b := ⟨a⁻¹ * y * b⁻¹, by simp [← mul_assoc]⟩
      exact ⟨x, hy, inj ((app x).trans e)⟩
  rw [vol_apply, vol_apply, pre, ← Measure.map_apply
    f.continuous_of_finiteDimensional.measurable
    (openEmbedding_ambientVec.measurableEmbedding.measurableSet_image' hs)]
  unfold f
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi ne, abs_inv, d]
  simp

end Ambient

/-! ### Part 4: SPD algebra, Frobenius norm, and integral minimum -/

section SPDHelpers

variable {m n : Type*}

private lemma spd_ext {p q : SPD n} (h : p.mat = q.mat) : p = q := by
  cases p; cases q; congr

private lemma spd_symm [Fintype n] (p : SPD n) : p.matᵀ = p.mat := by
  have h := p.posDef.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma spd_eval_nonneg [Fintype n] (p : SPD n) (x : n → ℝ) : 0 ≤ p.eval x := by
  simpa [SPD.eval] using p.posDef.posSemidef.dotProduct_mulVec_nonneg x

private lemma spd_eval_pos [Fintype n] (p : SPD n) {x : n → ℝ} (hx : x ≠ 0) :
    0 < p.eval x := by
  simpa [SPD.eval] using p.posDef.dotProduct_mulVec_pos hx

private lemma spd_eval_smul [Fintype n] (p : SPD n) (c : ℝ) (x : n → ℝ) :
    p.eval (c • x) = c ^ 2 * p.eval x := by
  simp [SPD.eval, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]

private lemma spd_eval_pull [Fintype n] [DecidableEq n] (p : SPD n) (g : GL n ℝ) (x : n → ℝ) :
    (p.pull g).eval x = p.eval (g.val *ᵥ x) := by
  simp only [SPD.eval, SPD.pull, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma spd_pull_pull [Fintype n] [DecidableEq n] (p : SPD n) (g h : GL n ℝ) :
    (p.pull g).pull h = p.pull (g * h) := by
  cases p
  simp only [SPD.pull, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma spd_pull_one [Fintype n] [DecidableEq n] (p : SPD n) :
    p.pull 1 = p := by
  cases p
  simp [SPD.pull]

private def spdInv [Fintype n] [DecidableEq n] (p : SPD n) : SPD n :=
  ⟨p.mat⁻¹, p.posDef.inv⟩

private lemma spd_inv_pull [Fintype n] [DecidableEq n] (p : SPD n) (g : GL n ℝ) :
    spdInv (p.pull g) = (spdInv p).pull (dual g) := by
  have hgi : g.val⁻¹ = g⁻¹.val :=
    Matrix.inv_eq_right_inv (show g.val * g⁻¹.val = 1 from by simp)
  have hgTi : (g.valᵀ)⁻¹ = (g⁻¹.val)ᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.transpose_mul, show g⁻¹.val * g.val = 1 from by simp, Matrix.transpose_one]
  cases p with | mk M hM =>
  simp only [spdInv, SPD.pull, dual, Units.coe_star, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  congr 1
  rw [Matrix.mul_inv_rev (g.valᵀ * M) g.val,
    Matrix.mul_inv_rev g.valᵀ M, hgi, hgTi, Matrix.mul_assoc]

private lemma mat_gram [Fintype n] [DecidableEq n] (g : GL n ℝ) :
    (Conjectures.Bsd.RcCoreP331V1.Frames.gram g).mat = g.valᵀ * g.val := by
  simp [Conjectures.Bsd.RcCoreP331V1.Frames.gram, SPD.pull, SPD.id]

private lemma eval_gram [Fintype n] [DecidableEq n] (g : GL n ℝ) (x : n → ℝ) :
    (Conjectures.Bsd.RcCoreP331V1.Frames.gram g).eval x = (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ x) := by
  rw [Conjectures.Bsd.RcCoreP331V1.Frames.gram, spd_eval_pull]
  simp [SPD.eval, SPD.id]

private lemma pull_gram [Fintype n] [DecidableEq n] (g k : GL n ℝ) :
    (Conjectures.Bsd.RcCoreP331V1.Frames.gram g).pull k =
      Conjectures.Bsd.RcCoreP331V1.Frames.gram (g * k) :=
  spd_pull_pull ..

private lemma inv_gram [Fintype n] [DecidableEq n] (g : GL n ℝ) :
    spdInv (Conjectures.Bsd.RcCoreP331V1.Frames.gram g) =
      Conjectures.Bsd.RcCoreP331V1.Frames.gram (dual g) := by
  rw [Conjectures.Bsd.RcCoreP331V1.Frames.gram, spd_inv_pull,
    Conjectures.Bsd.RcCoreP331V1.Frames.gram]
  congr 1
  simp [spdInv, SPD.id]

private lemma frob_norm_sq [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    let _ : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  dsimp only
  let _ := Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := ℝ)
  have hnonneg : 0 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (norm_nonneg _) _
  have hdef : ‖A‖ = (∑ i : n, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
    Matrix.frobenius_norm_def A
  change ‖A‖ ^ 2 = _
  rw [hdef]
  calc
    ((∑ i : n, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2
        = ((∑ i : n, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
          norm_cast
    _ = ∑ i : n, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) := by
          rw [← Real.rpow_mul hnonneg]
          norm_num
    _ = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma trace_gram [Fintype n] [DecidableEq n] (g : GL n ℝ) :
    let _ : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
    (Conjectures.Bsd.RcCoreP331V1.Frames.gram g).mat.trace = ‖g.val‖ ^ 2 := by
  dsimp only
  rw [frob_norm_sq g.val, mat_gram, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

private lemma trace_inv_gram [Fintype n] [DecidableEq n] (g : GL n ℝ) :
    let _ : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
    (spdInv (Conjectures.Bsd.RcCoreP331V1.Frames.gram g)).mat.trace = ‖g⁻¹.val‖ ^ 2 := by
  dsimp only
  rw [inv_gram, trace_gram (dual g), frob_norm_sq (dual g).val, frob_norm_sq g⁻¹.val]
  simp only [dual, Units.coe_star, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma trace_nonneg [Fintype n] (p : SPD n) : 0 ≤ p.mat.trace :=
  p.posDef.posSemidef.trace_nonneg

private lemma exists_prim [Fintype n] {x : n → ℤ} (hx : x ≠ 0) :
    ∃ (y : n → ℤ) (d : ℤ), Prim y ∧ 0 < d ∧ x = d • y := by
  classical
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  obtain ⟨d, ⟨hd, u, hu⟩, least⟩ := Int.exists_least_of_bdd
    (P := fun d => 0 < d ∧ ∃ u, x ⬝ᵥ u = d)
    ⟨0, fun _ h => h.1.le⟩
    ⟨_, pos, x, rfl⟩
  let y := fun i => x i / d
  have e : x = d • y := by
    ext i
    have mod : Int.emod (x i) d ≤ 0 := by
      by_contra! h
      apply (Int.emod_lt_of_pos _ hd).not_ge
      refine least _ ⟨h, Pi.single i 1 - (y i) • u, ?_⟩
      rw [dotProduct_sub, dotProduct_smul, hu, dotProduct_single, Int.emod_def,
        smul_eq_mul, mul_comm _ d, mul_one]
    have r := le_antisymm mod (Int.emod_nonneg _ hd.ne')
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero r)).symm
  refine ⟨y, d, ⟨u, ?_⟩, hd, e⟩
  rw [e, smul_dotProduct, smul_eq_mul] at hu
  exact mul_left_cancel₀ hd.ne' (hu.trans (mul_one d).symm)

private lemma finite_z_sublevel [Fintype n] (p : SPD n) (B : ℝ) :
    {x : n → ℤ | p.eval (zv x) ≤ B}.Finite := by
  classical
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    have hcomp : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere 0 1
    have hsn : (Metric.sphere (0 : n → ℝ) 1).Nonempty := by
      refine ⟨Pi.single i₀ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      simp [Pi.norm_single]
    have hcont : ContinuousOn (fun y : n → ℝ => p.eval y) (Metric.sphere 0 1) := by
      have : Continuous (fun y : n → ℝ => p.eval y) := by
        unfold SPD.eval
        fun_prop
      exact this.continuousOn
    obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hsn hcont
    have hy₀_ne : y₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hy₀
      norm_num at hy₀
    set c : ℝ := p.eval y₀
    have hc : 0 < c := spd_eval_pos p hy₀_ne
    have hquad : ∀ x : n → ℝ, c * ‖x‖ ^ 2 ≤ p.eval x := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [SPD.eval]
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : n → ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
        have hle : c ≤ p.eval (‖x‖⁻¹ • x) := hmin hmem
        rw [spd_eval_smul, inv_pow] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
        have hcancel : (‖x‖ ^ 2)⁻¹ * p.eval x * ‖x‖ ^ 2 = p.eval x := by
          rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hnx.ne'), one_mul]
        rwa [hcancel] at hmul
    set M : ℤ := ⌈√(max 0 (B / c))⌉ + 1
    have hsub : {x : n → ℤ | p.eval (zv x) ≤ B} ⊆
        Set.univ.pi (fun _ : n => Set.Icc (-M) M) := by
      intro x hx i _
      have h1 : c * ‖zv x‖ ^ 2 ≤ B := (hquad (zv x)).trans hx
      have h2 : ‖zv x‖ ^ 2 ≤ max 0 (B / c) := by
        have : ‖zv x‖ ^ 2 ≤ B / c := (le_div_iff₀' hc).mpr h1
        exact this.trans (le_max_right _ _)
      have h3 : ‖zv x‖ ≤ √(max 0 (B / c)) := by
        have := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq (norm_nonneg _)] at this
      have h4 : |(x i : ℝ)| ≤ √(max 0 (B / c)) := by
        have hi := norm_le_pi_norm (zv x) i
        rw [zv_apply, Real.norm_eq_abs] at hi
        exact hi.trans h3
      have h5 : |(x i : ℝ)| ≤ (M : ℝ) := by
        have hceil : √(max 0 (B / c)) ≤ (⌈√(max 0 (B / c))⌉ : ℝ) := Int.le_ceil _
        have hM : (⌈√(max 0 (B / c))⌉ : ℝ) ≤ (M : ℝ) := by
          simp only [M, Int.cast_add, Int.cast_one]
          linarith
        exact h4.trans (hceil.trans hM)
      rw [abs_le] at h5
      exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
    refine (Set.Finite.pi fun _ => (Set.finite_Icc (-M) M)).subset hsub
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact Set.toFinite _

private lemma minSq_le [Fintype n] (p : SPD n) {x : n → ℤ} (hx : x ≠ 0) :
    minSq p ≤ p.eval (zv x) :=
  ciInf_le (f := fun x : {x : n → ℤ // x ≠ 0} => p.eval (zv x.1))
    ⟨0, Set.forall_mem_range.mpr (fun _ => spd_eval_nonneg p _)⟩ ⟨x, hx⟩

private lemma le_minSq [Fintype n] [Nonempty n] (p : SPD n) {b : ℝ}
    (h : ∀ x : n → ℤ, x ≠ 0 → b ≤ p.eval (zv x)) : b ≤ minSq p := by
  have : Nonempty {x : n → ℤ // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  exact le_ciInf fun x => h x.1 x.2

private lemma exists_prim_min [Fintype n] [Nonempty n] (p : SPD n) :
    ∃ x : n → ℤ, Prim x ∧ p.eval (zv x) = minSq p := by
  let s := {x : n → ℤ | p.eval (zv x) ≤ p.eval (zv 1)} ∩ {x | x ≠ 0}
  obtain ⟨v, ⟨hv, hv0⟩, h⟩ := Set.exists_min_image s (fun x => p.eval (zv x))
    ((finite_z_sublevel p _).inter_of_left _) ⟨1, by simp, by simp⟩
  have b : p.eval (zv v) ≤ minSq p := by
    apply le_minSq
    intro x hx
    rcases le_total (p.eval (zv x)) (p.eval (zv 1)) with le | le
    · exact h x ⟨le, hx⟩
    · exact le_trans hv le
  obtain ⟨x, d, hx, hd, rfl⟩ := exists_prim hv0
  have hxne : x ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu⟩ := hx
    simp at hu
  refine ⟨x, hx, le_antisymm (le_trans ?_ b) (minSq_le p hxne)⟩
  rw [zv_zsmul, spd_eval_smul]
  exact le_mul_of_one_le_left (spd_eval_nonneg p _) (one_le_pow₀ (by exact_mod_cast hd))

private lemma minSq_pos [Fintype n] [Nonempty n] (p : SPD n) : 0 < minSq p := by
  obtain ⟨x, hx, e⟩ := exists_prim_min p
  have hxne : x ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu⟩ := hx
    simp at hu
  exact e ▸ spd_eval_pos p ((zv_eq_zero _).not.mpr hxne)

private lemma minSq_le_pull [Fintype n] [DecidableEq n] [Nonempty n]
    (p : SPD n) (g : GL n ℤ) : minSq p ≤ minSq (p.pull (zg g)) := by
  apply le_minSq
  intro x hx
  rw [spd_eval_pull, val_zg, ← zv_mulVec]
  apply minSq_le
  intro e
  apply hx
  have h := congrArg (g⁻¹.val *ᵥ ·) e
  simpa [mulVec_mulVec] using h

private lemma minSq_pull_zg [Fintype n] [DecidableEq n] [Nonempty n]
    (p : SPD n) (g : GL n ℤ) : minSq (p.pull (zg g)) = minSq p := by
  refine le_antisymm ?_ (minSq_le_pull p g)
  have h := minSq_le_pull (p.pull (zg g)) g⁻¹
  rwa [zg_inv, spd_pull_pull, mul_inv_cancel, spd_pull_one] at h

private lemma minSq_inv_pull_zg [Fintype n] [DecidableEq n] [Nonempty n]
    (p : SPD n) (g : GL n ℤ) : minSq (spdInv (p.pull (zg g))) = minSq (spdInv p) := by
  rw [spd_inv_pull, dual, ← zg_inv, ← zg_star, minSq_pull_zg]

private lemma thick_zg [Fintype n] [DecidableEq n] [Nonempty n]
    (g : GL n ℝ) (γ : GL n ℤ) : thick (g * zg γ) = thick g := by
  rw [thick, thick, ← pull_gram, minSq_pull_zg]

private lemma thick_dual_zg [Fintype n] [DecidableEq n] [Nonempty n]
    (g : GL n ℝ) (γ : GL n ℤ) : thick (dual (g * zg γ)) = thick (dual g) := by
  have hinv : (g * zg γ)⁻¹ = (zg γ)⁻¹ * g⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    simp [mul_assoc]
  have hdual : dual (g * zg γ) = dual g * zg (star γ⁻¹) := by
    simp only [dual, hinv, star_mul, zg_star, zg_inv]
  rw [hdual, thick_zg]

end SPDHelpers

/-! ### Part 5: Unimodular completion of primitive vectors in `ℤ^(d+1)` -/

section Unimodular

private def matFinBlock {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => A i j))

private lemma matFinBlock_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ) :
    matFinBlock A * matFinBlock B = matFinBlock (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [matFinBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [matFinBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [matFinBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [matFinBlock, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma matFinBlock_one {d : ℕ} :
    matFinBlock (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [matFinBlock]
  · simp [matFinBlock, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
  · simp [matFinBlock, Matrix.one_apply]
  · simp [matFinBlock, Matrix.one_apply]

private def glFinBlock {d : ℕ} (γ : GL (Fin d) ℤ) : GL (Fin (d + 1)) ℤ :=
  ⟨matFinBlock γ.val, matFinBlock γ⁻¹.val,
    by rw [matFinBlock_mul, Units.mul_inv, matFinBlock_one],
    by rw [matFinBlock_mul, Units.inv_mul, matFinBlock_one]⟩

private lemma glFinBlock_mulVec {d : ℕ} (γ : GL (Fin d) ℤ) (a : ℤ) (y : Fin d → ℤ) :
    (glFinBlock γ).val *ᵥ Fin.cons a y = Fin.cons a (γ.val *ᵥ y) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [glFinBlock, matFinBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [glFinBlock, matFinBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def matTwoStep (d : ℕ) (a b c e : ℤ) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ :=
  Fin.cases
    (Fin.cases a (Fin.cases c (fun _ => 0)))
    (Fin.cases
      (Fin.cases b (Fin.cases e (fun _ => 0)))
      (fun i => Fin.cases 0 (Fin.cases 0 (fun j => if i = j then 1 else 0))))

private lemma matTwoStep_00 (d : ℕ) (a b c e : ℤ) :
    matTwoStep d a b c e 0 0 = a := rfl
private lemma matTwoStep_01 (d : ℕ) (a b c e : ℤ) :
    matTwoStep d a b c e 0 1 = c := rfl
private lemma matTwoStep_0s (d : ℕ) (a b c e : ℤ) (j : Fin d) :
    matTwoStep d a b c e 0 j.succ.succ = 0 := rfl
private lemma matTwoStep_10 (d : ℕ) (a b c e : ℤ) :
    matTwoStep d a b c e 1 0 = b := rfl
private lemma matTwoStep_11 (d : ℕ) (a b c e : ℤ) :
    matTwoStep d a b c e 1 1 = e := rfl
private lemma matTwoStep_1s (d : ℕ) (a b c e : ℤ) (j : Fin d) :
    matTwoStep d a b c e 1 j.succ.succ = 0 := rfl
private lemma matTwoStep_s0 (d : ℕ) (a b c e : ℤ) (i : Fin d) :
    matTwoStep d a b c e i.succ.succ 0 = 0 := rfl
private lemma matTwoStep_s1 (d : ℕ) (a b c e : ℤ) (i : Fin d) :
    matTwoStep d a b c e i.succ.succ 1 = 0 := rfl
private lemma matTwoStep_ss (d : ℕ) (a b c e : ℤ) (i j : Fin d) :
    matTwoStep d a b c e i.succ.succ j.succ.succ = if i = j then 1 else 0 := rfl

private lemma matTwoStep_mul (d : ℕ) (a₁ b₁ c₁ e₁ a₂ b₂ c₂ e₂ : ℤ) :
    matTwoStep d a₁ b₁ c₁ e₁ * matTwoStep d a₂ b₂ c₂ e₂ =
      matTwoStep d (a₁ * a₂ + c₁ * b₂) (b₁ * a₂ + e₁ * b₂)
        (a₁ * c₂ + c₁ * e₂) (b₁ * c₂ + e₁ * e₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine Fin.cases ?_ (Fin.cases ?_ (fun i' => ?_)) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (fun j' => ?_)) j <;>
    simp [matTwoStep_00, matTwoStep_01, matTwoStep_0s,
      matTwoStep_10, matTwoStep_11, matTwoStep_1s,
      matTwoStep_s0, matTwoStep_s1, matTwoStep_ss]

private lemma matTwoStep_one (d : ℕ) :
    matTwoStep d 1 0 0 1 = 1 := by
  ext i j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i' => ?_)) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (fun j' => ?_)) j
  · simp [matTwoStep_00]
  · simp [matTwoStep_01, Matrix.one_apply]
  · simp [matTwoStep_0s, (Fin.succ_ne_zero j'.succ).symm]
  · simp [matTwoStep_10, Matrix.one_apply]
  · simp [matTwoStep_11]
  · have hne : (1 : Fin (d + 2)) ≠ j'.succ.succ := by
      intro h
      exact (Fin.succ_ne_zero j').symm (Fin.succ_injective _ h)
    simp [matTwoStep_1s, Matrix.one_apply, hne]
  · simp [matTwoStep_s0]
  · have hne : i'.succ.succ ≠ (1 : Fin (d + 2)) := by
      intro h
      exact Fin.succ_ne_zero i' (Fin.succ_injective _ h)
    simp [matTwoStep_s1, Matrix.one_apply, hne]
  · simp [matTwoStep_ss, Matrix.one_apply]

private def glTwoStep (d : ℕ) (a b s t : ℤ) (h : s * a + t * b = 1) :
    GL (Fin (d + 2)) ℤ :=
  ⟨matTwoStep d a b (-t) s, matTwoStep d s (-b) t a,
    by
      rw [matTwoStep_mul]
      have h1 : a * s + -t * -b = 1 := by linarith
      have h2 : b * s + s * -b = 0 := by ring
      have h3 : a * t + -t * a = 0 := by ring
      have h4 : b * t + s * a = 1 := by linarith
      rw [h1, h2, h3, h4, matTwoStep_one],
    by
      rw [matTwoStep_mul]
      have h1 : s * a + t * b = 1 := h
      have h2 : -b * a + a * b = 0 := by ring
      have h3 : s * -t + t * s = 0 := by ring
      have h4 : -b * -t + a * s = 1 := by linarith
      rw [h1, h2, h3, h4, matTwoStep_one]⟩

private lemma exists_gl_col0 : ∀ (d : ℕ) (x : Fin (d + 1) → ℤ),
    Prim x → ∃ γ : GL (Fin (d + 1)) ℤ, γ.val *ᵥ Pi.single 0 1 = x := by
  intro d
  induction d with
  | zero =>
    intro x hx
    obtain ⟨u, hu⟩ := hx
    have h0 : x 0 * u 0 = 1 := by simpa [dotProduct] using hu
    let γ : GL (Fin 1) ℤ :=
      ⟨Matrix.of fun _ _ => x 0, Matrix.of fun _ _ => u 0,
        by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, h0],
        by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm, h0]⟩
    refine ⟨γ, ?_⟩
    ext i
    fin_cases i
    simp [γ, Matrix.mulVec, dotProduct]
  | succ d ih =>
    intro x hx
    let a : ℤ := x 0
    let y : Fin (d + 1) → ℤ := fun j => x j.succ
    have hx_eq : x = Fin.cons a y := by
      ext i
      refine Fin.cases rfl (fun j => rfl) i
    by_cases hy : y = 0
    · obtain ⟨u, hu⟩ := hx
      have h0 : a * u 0 = 1 := by
        rw [hx_eq, hy] at hu
        simpa [dotProduct, Fin.sum_univ_succ] using hu
      let γ : GL (Fin (d + 2)) ℤ := glTwoStep d a 0 (u 0) 0 (by linarith)
      refine ⟨γ, ?_⟩
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
      refine Fin.cases ?_ (Fin.cases ?_ (fun i' => ?_)) i
      · simp [γ, glTwoStep, matTwoStep_00, matTwoStep_0s, a]
      · have hy0 : x (1 : Fin (d + 2)) = 0 := congrFun hy 0
        simp [γ, glTwoStep, matTwoStep_10, hy0]
      · have hyi : x i'.succ.succ = 0 := congrFun hy i'.succ
        simp [γ, glTwoStep, matTwoStep_s0, hyi]
    · obtain ⟨y', b, hy', hb, hy_eq⟩ := exists_prim hy
      obtain ⟨γ', hγ'⟩ := ih y' hy'
      let Γ₁ : GL (Fin (d + 2)) ℤ := glFinBlock γ'
      have h1 : Γ₁.val *ᵥ Fin.cons a (b • Pi.single 0 1) = x := by
        rw [glFinBlock_mulVec, Matrix.mulVec_smul, hγ', ← hy_eq, ← hx_eq]
      obtain ⟨u, hu⟩ := hx
      let u' : Fin (d + 2) → ℤ := Γ₁.valᵀ *ᵥ u
      have hbez : u' 0 * a + u' (Fin.succ 0) * b = 1 := by
        have hdot : Fin.cons a (b • Pi.single 0 1) ⬝ᵥ u' = 1 := by
          rw [show u' = Γ₁.valᵀ *ᵥ u from rfl, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, h1, hu]
        rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ] at hdot
        have htail : ∑ i : Fin d,
            (Fin.cons a (b • Pi.single 0 1) : Fin (d + 2) → ℤ) i.succ.succ * u' i.succ.succ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp
        rw [htail] at hdot
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one] at hdot
        linarith
      let Γ₂ : GL (Fin (d + 2)) ℤ := glTwoStep d a b (u' 0) (u' (Fin.succ 0)) hbez
      refine ⟨Γ₁ * Γ₂, ?_⟩
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      have h2 : Γ₂.val *ᵥ Pi.single 0 1 = Fin.cons a (b • Pi.single 0 1) := by
        ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
        refine Fin.cases ?_ (Fin.cases ?_ (fun i' => ?_)) i
        · simp [Γ₂, glTwoStep, matTwoStep_00]
        · simp [Γ₂, glTwoStep, matTwoStep_10]
        · simp [Γ₂, glTwoStep, matTwoStep_s0]
      rw [h2, h1]

end Unimodular

/-! ### Part 6: KZ-reduced Cholesky decomposition and `basisFactor` bound -/

section KZReduction

private def matRow0Shear {d : ℕ} (z : Fin d → ℤ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Fin.cases (Fin.cases 1 z) (fun i => Fin.cases 0 (fun j => if i = j then 1 else 0))

private lemma matRow0Shear_mul {d : ℕ} (z w : Fin d → ℤ) :
    matRow0Shear z * matRow0Shear w = matRow0Shear (z + w) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [matRow0Shear, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [matRow0Shear, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]
  · simp [matRow0Shear, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [matRow0Shear, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma matRow0Shear_zero {d : ℕ} :
    matRow0Shear (0 : Fin d → ℤ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [matRow0Shear]
  · simp [matRow0Shear, (Fin.succ_ne_zero j').symm]
  · simp [matRow0Shear]
  · simp [matRow0Shear, Matrix.one_apply]

private def glRow0Shear {d : ℕ} (z : Fin d → ℤ) : GL (Fin (d + 1)) ℤ :=
  ⟨matRow0Shear z, matRow0Shear (-z),
    by rw [matRow0Shear_mul, add_neg_cancel, matRow0Shear_zero],
    by rw [matRow0Shear_mul, neg_add_cancel, matRow0Shear_zero]⟩

private lemma single_eval_entry {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) :
    Pi.single i (1 : ℝ) ⬝ᵥ A *ᵥ Pi.single j (1 : ℝ) = A i j := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma eq_of_symm_eval_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (heq : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) : A = B := by
  have hdiag : ∀ i, A i i = B i i := by
    intro i
    have h := heq (Pi.single i 1)
    rwa [single_eval_entry, single_eval_entry] at h
  ext i j
  have h1 := heq (Pi.single i 1 + Pi.single j 1)
  have hAi : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  have hBi : B j i = B i j := by simpa using congrFun (congrFun hB i) j
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    single_eval_entry, hAi, hBi, hdiag] at h1
  linarith

private lemma eval_gram_factor {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem exists_kz_decomp :
    ∀ (d : ℕ) (p : SPD (Fin (d + 1))),
      ∃ (γ : GL (Fin (d + 1)) ℤ) (r : Fin (d + 1) → ℝ)
        (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
        (p.pull (zg γ)).mat = (diagonal r * U)ᵀ * (diagonal r * U) ∧
        (∀ i, 0 < r i) ∧
        (∀ i, U i i = 1) ∧
        (∀ i j, j < i → U i j = 0) ∧
        (∀ i j, i < j → |U i j| ≤ 1 / 2) ∧
        (∀ k : Fin (d + 1), (hk : k.val + 1 < d + 1) →
          (3 / 4 : ℝ) * (r k) ^ 2 ≤ (r ⟨k.val + 1, hk⟩) ^ 2) := by
  intro d
  induction d with
  | zero =>
    intro p
    let a : ℝ := p.mat 0 0
    have ha : 0 < a := by
      have h := spd_eval_pos p (x := Pi.single 0 1) (by simp)
      rw [SPD.eval, single_eval_entry] at h
      exact h
    refine ⟨1, fun _ => √a, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      simp [SPD.pull, zg_one, Matrix.mul_apply, Real.mul_self_sqrt ha.le, a]
    · intro i; exact Real.sqrt_pos.mpr ha
    · intro i; simp
    · intro i j h; omega
    · intro i j h; omega
    · intro k hk; omega
  | succ d ih =>
    intro p
    obtain ⟨x₀, hx₀_prim, hx₀_min⟩ := exists_prim_min p
    obtain ⟨γ₀, hγ₀⟩ := exists_gl_col0 (d + 1) x₀ hx₀_prim
    let p₁ : SPD (Fin (d + 2)) := p.pull (zg γ₀)
    set a : ℝ := p₁.mat 0 0
    have ha_eq : a = minSq p := by
      have h1 : p₁.eval (zv (Pi.single 0 1)) = a := by
        have hzv : zv (Pi.single (0 : Fin (d + 2)) (1 : ℤ)) = Pi.single 0 (1 : ℝ) := by
          ext i; by_cases hi : i = 0 <;> simp [zv, hi]
        rw [hzv, SPD.eval, single_eval_entry]
      rw [← h1, spd_eval_pull, val_zg, ← zv_mulVec, hγ₀, hx₀_min]
    have ha_pos : 0 < a := ha_eq ▸ minSq_pos p
    let v : Fin (d + 1) → ℝ := fun j => a⁻¹ * p₁.mat 0 j.succ
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun i j => p₁.mat i.succ j.succ - a * v i * v j
    have hp₁_sym : ∀ i j, p₁.mat i j = p₁.mat j i := fun i j => by
      have h := congrFun (congrFun (spd_symm p₁) j) i
      simpa [Matrix.transpose_apply] using h
    have hschur : ∀ (t : ℝ) (y : Fin (d + 1) → ℝ),
        p₁.eval (Fin.cons t y) =
          a * (t + v ⬝ᵥ y) ^ 2 + y ⬝ᵥ Q *ᵥ y := by
      intro t y
      have h1 : p₁.eval (Fin.cons t y) =
          a * t ^ 2 + 2 * t * (∑ j : Fin (d + 1), p₁.mat 0 j.succ * y j) +
            ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), y i * (p₁.mat i.succ j.succ * y j) := by
        rw [SPD.eval, dotProduct, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hmv0 : (p₁.mat *ᵥ Fin.cons t y) 0 =
            a * t + ∑ j : Fin (d + 1), p₁.mat 0 j.succ * y j := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          simp [a]
        have hmvs : ∀ i : Fin (d + 1), (p₁.mat *ᵥ Fin.cons t y) i.succ =
            p₁.mat i.succ 0 * t + ∑ j : Fin (d + 1), p₁.mat i.succ j.succ * y j := by
          intro i
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          simp
        rw [hmv0]
        have hsum_s : ∑ i : Fin (d + 1), y i * (p₁.mat *ᵥ Fin.cons t y) i.succ =
            (∑ i : Fin (d + 1), y i * (p₁.mat i.succ 0 * t)) +
            ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), y i * (p₁.mat i.succ j.succ * y j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hmvs i, mul_add, Finset.mul_sum]
        have hcross : ∑ i : Fin (d + 1), y i * (p₁.mat i.succ 0 * t) =
            t * ∑ j : Fin (d + 1), p₁.mat 0 j.succ * y j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hp₁_sym i.succ 0]
          ring
        rw [hsum_s, hcross]
        ring
      have h2 : ∑ j : Fin (d + 1), p₁.mat 0 j.succ * y j = a * (v ⬝ᵥ y) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [v]
        field_simp [ha_pos.ne']
      have h3 : y ⬝ᵥ Q *ᵥ y =
          (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), y i * (p₁.mat i.succ j.succ * y j)) -
            a * (v ⬝ᵥ y) ^ 2 := by
        have hvv : a * (v ⬝ᵥ y) ^ 2 =
            ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), a * (v i * y i * (v j * y j)) := by
          rw [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        have hQ : y ⬝ᵥ Q *ᵥ y =
            ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              (y i * (p₁.mat i.succ j.succ * y j) - a * (v i * y i * (v j * y j))) := by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Q]
          ring
        rw [hQ, hvv]
        simp_rw [Finset.sum_sub_distrib]
      rw [h1, h2, h3]
      ring
    have hQ_pos : Q.PosDef := by
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j
        change Q j i = Q i j
        simp only [Q, hp₁_sym j.succ i.succ]
        ring
      · intro y hy
        let wvec : Fin (d + 2) → ℝ := Fin.cons (-(v ⬝ᵥ y)) y
        have hne : wvec ≠ 0 := by
          intro h0
          apply hy
          ext j
          have := congrFun h0 j.succ
          simpa [wvec] using this
        have hpos := spd_eval_pos p₁ hne
        have hs := hschur (-(v ⬝ᵥ y)) y
        change 0 < p₁.eval (Fin.cons (-(v ⬝ᵥ y)) y) at hpos
        rw [hs] at hpos
        simpa using hpos
    let q : SPD (Fin (d + 1)) := ⟨Q, hQ_pos⟩
    obtain ⟨γq, rq, Uq, hq_fac, hrq_pos, hUq_diag, hUq_low, hUq_half, hrq_kz⟩ := ih q
    let Γ₁ : GL (Fin (d + 2)) ℤ := glFinBlock γq
    let p₂ : SPD (Fin (d + 2)) := p₁.pull (zg Γ₁)
    let w : Fin (d + 1) → ℝ := (zg γq).valᵀ *ᵥ v
    have hp₂_eval : ∀ (t : ℝ) (y : Fin (d + 1) → ℝ),
        p₂.eval (Fin.cons t y) = a * (t + w ⬝ᵥ y) ^ 2 + (q.pull (zg γq)).eval y := by
      intro t y
      have hmv : (zg Γ₁).val *ᵥ Fin.cons t y = Fin.cons t ((zg γq).val *ᵥ y) := by
        ext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [Γ₁, glFinBlock, matFinBlock, val_zg, zm, Matrix.mulVec, dotProduct,
            Fin.sum_univ_succ]
        · simp [Γ₁, glFinBlock, matFinBlock, val_zg, zm, Matrix.mulVec, dotProduct,
            Fin.sum_univ_succ]
      rw [spd_eval_pull, hmv, hschur, spd_eval_pull]
      have hw : v ⬝ᵥ (zg γq).val *ᵥ y = w ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hw]
      rfl
    let z : Fin (d + 1) → ℤ := fun j => -round (w j)
    let Γ₂ : GL (Fin (d + 2)) ℤ := glRow0Shear z
    let p₃ : SPD (Fin (d + 2)) := p₂.pull (zg Γ₂)
    let w' : Fin (d + 1) → ℝ := fun j => w j + (z j : ℝ)
    have hw'_half : ∀ j, |w' j| ≤ 1 / 2 := by
      intro j
      simp only [w', z, Int.cast_neg, ← sub_eq_add_neg]
      exact abs_sub_round (w j)
    have hp₃_eval : ∀ (t : ℝ) (y : Fin (d + 1) → ℝ),
        p₃.eval (Fin.cons t y) = a * (t + w' ⬝ᵥ y) ^ 2 + (q.pull (zg γq)).eval y := by
      intro t y
      have hmv : (zg Γ₂).val *ᵥ Fin.cons t y = Fin.cons (t + zv z ⬝ᵥ y) y := by
        ext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [Γ₂, glRow0Shear, matRow0Shear, val_zg, zm, zv, Matrix.mulVec, dotProduct,
            Fin.sum_univ_succ]
        · simp [Γ₂, glRow0Shear, matRow0Shear, val_zg, zm, Matrix.mulVec, dotProduct,
            Fin.sum_univ_succ]
      rw [spd_eval_pull, hmv, hp₂_eval]
      have hsum : t + zv z ⬝ᵥ y + w ⬝ᵥ y = t + w' ⬝ᵥ y := by
        have hdot : zv z ⬝ᵥ y + w ⬝ᵥ y = w' ⬝ᵥ y := by
          simp only [dotProduct, w', zv, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [hsum]
    let r : Fin (d + 2) → ℝ := Fin.cons (√a) rq
    let U : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
      Fin.cases (Fin.cases 1 w') (fun i => Fin.cases 0 (fun j => Uq i j))
    have hfac_eval : ∀ x : Fin (d + 2) → ℝ,
        x ⬝ᵥ ((diagonal r * U)ᵀ * (diagonal r * U)) *ᵥ x = p₃.eval x := by
      intro x
      let t : ℝ := x 0
      let y : Fin (d + 1) → ℝ := fun j => x j.succ
      have hx : x = Fin.cons t y := by ext i; refine Fin.cases rfl (fun j => rfl) i
      rw [hx, hp₃_eval, eval_gram_factor]
      have hmv : (diagonal r * U) *ᵥ Fin.cons t y =
          Fin.cons (√a * (t + w' ⬝ᵥ y)) ((diagonal rq * Uq) *ᵥ y) := by
        ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp_rw [Matrix.diagonal_mul]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [r, U, dotProduct, mul_add, Finset.mul_sum, mul_assoc]
        · simp [r, U, Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
      rw [hmv, dotProduct, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h0 : √a * (t + w' ⬝ᵥ y) * (√a * (t + w' ⬝ᵥ y)) = a * (t + w' ⬝ᵥ y) ^ 2 := by
        have hsq : √a * √a = a := Real.mul_self_sqrt ha_pos.le
        calc
          √a * (t + w' ⬝ᵥ y) * (√a * (t + w' ⬝ᵥ y))
              = (√a * √a) * (t + w' ⬝ᵥ y) ^ 2 := by ring
          _ = a * (t + w' ⬝ᵥ y) ^ 2 := by rw [hsq]
      have hrest : ∑ i : Fin (d + 1),
          ((diagonal rq * Uq) *ᵥ y) i * ((diagonal rq * Uq) *ᵥ y) i =
          (q.pull (zg γq)).eval y := by
        change ((diagonal rq * Uq) *ᵥ y) ⬝ᵥ ((diagonal rq * Uq) *ᵥ y) = _
        rw [← eval_gram_factor, ← hq_fac, SPD.eval]
      rw [h0, hrest]
    have hp₃_eq : p₃ = p.pull (zg (γ₀ * Γ₁ * Γ₂)) := by
      simp only [p₃, p₂, p₁, zg_mul, spd_pull_pull, mul_assoc]
    refine ⟨γ₀ * Γ₁ * Γ₂, r, U, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hp₃_eq]
      apply eq_of_symm_eval_eq (spd_symm p₃) (by simp [Matrix.transpose_mul])
      intro x
      exact (hfac_eval x).symm
    · intro i
      refine Fin.cases (Real.sqrt_pos.mpr ha_pos) hrq_pos i
    · intro i
      refine Fin.cases rfl hUq_diag i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hij
        exact (Fin.not_lt_zero j hij).elim
      · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
        exact hUq_low i' j' (Fin.succ_lt_succ_iff.mp hij)
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun hij => (lt_irrefl _ hij).elim) (fun j' _ => hw'_half j') j
      · refine Fin.cases (fun hij => (Fin.not_lt_zero _ hij).elim) (fun j' hij => ?_) j
        exact hUq_half i' j' (Fin.succ_lt_succ_iff.mp hij)
    · intro k
      refine Fin.cases ?_ (fun k' => ?_) k
      · intro hk
        have hmin_p₃ : a ≤ p₃.eval (zv (Pi.single (Fin.succ (0 : Fin (d + 1))) (1 : ℤ))) := by
          rw [ha_eq, ← minSq_pull_zg p (γ₀ * Γ₁ * Γ₂), ← hp₃_eq]
          exact minSq_le p₃ (by simp)
        have hzv1 : zv (Pi.single (Fin.succ (0 : Fin (d + 1))) (1 : ℤ)) =
            Fin.cons (0 : ℝ) (Pi.single (0 : Fin (d + 1)) (1 : ℝ)) := by
          ext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp [zv]
          · by_cases hi : i' = 0
            · subst hi; simp [zv]
            · have hne : i'.succ ≠ (1 : Fin (d + 2)) := fun h =>
                hi (Fin.succ_injective _ h)
              simp [zv, hi, hne]
        rw [hzv1, hp₃_eval] at hmin_p₃
        have hw0 : w' ⬝ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℝ) = w' 0 := by
          simp [dotProduct_single]
        have hq0 : (q.pull (zg γq)).eval (Pi.single 0 1) = (rq 0) ^ 2 := by
          rw [SPD.eval, hq_fac, eval_gram_factor]
          have hmv : (diagonal rq * Uq) *ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℝ) =
              Pi.single 0 (rq 0) := by
            ext i
            simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
            rw [Finset.sum_eq_single (0 : Fin (d + 1))]
            · by_cases hi : i = 0
              · subst hi; simp [hUq_diag 0]
              · simp [hi, hUq_low i 0 (Fin.pos_of_ne_zero hi)]
            · intro j _ hj; simp [hj]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hmv, dotProduct_single]
          simp [sq]
        rw [hw0, hq0] at hmin_p₃
        have hw0_sq : (w' 0) ^ 2 ≤ 1 / 4 := by
          have h := hw'_half 0
          rw [← sq_abs]
          nlinarith [abs_nonneg (w' 0)]
        have hr0 : (r 0) ^ 2 = a := Real.sq_sqrt ha_pos.le
        have hr1 : r ⟨(0 : Fin (d + 2)).val + 1, hk⟩ = rq 0 := rfl
        rw [hr0, hr1]
        nlinarith
      · intro hk
        have hk' : k'.val + 1 < d + 1 := by simpa using hk
        exact hrq_kz k' hk'

private lemma r_sq_le_ratio {d : ℕ} {r : Fin (d + 1) → ℝ}
    (hr : ∀ k : Fin (d + 1), (hk : k.val + 1 < d + 1) →
      (3 / 4 : ℝ) * (r k) ^ 2 ≤ (r ⟨k.val + 1, hk⟩) ^ 2) :
    ∀ (i j : Fin (d + 1)), i ≤ j →
      (r i) ^ 2 ≤ (4 / 3 : ℝ) ^ (j.val - i.val) * (r j) ^ 2 := by
  intro i j hij
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = i.val + m := ⟨j.val - i.val, by omega⟩
  have hsub : j.val - i.val = m := by omega
  rw [hsub]
  induction m generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ m ih =>
    have hlt : i.val + m < d + 1 := by omega
    let j' : Fin (d + 1) := ⟨i.val + m, hlt⟩
    have hj'_val : j'.val = i.val + m := rfl
    have hij' : i ≤ j' := by show i.val ≤ j'.val; omega
    have h1 := ih j' hij' hj'_val (by omega)
    have hk' : j'.val + 1 < d + 1 := by omega
    have hstep := hr j' hk'
    have hj_eq : (⟨j'.val + 1, hk'⟩ : Fin (d + 1)) = j :=
      Fin.ext (by show j'.val + 1 = j.val; omega)
    rw [hj_eq] at hstep
    have h2 : (r j') ^ 2 ≤ (4 / 3 : ℝ) * (r j) ^ 2 := by linarith
    calc
      (r i) ^ 2 ≤ (4 / 3 : ℝ) ^ m * (r j') ^ 2 := h1
      _ ≤ (4 / 3 : ℝ) ^ m * ((4 / 3 : ℝ) * (r j) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 / 3 : ℝ) ^ (m + 1) * (r j) ^ 2 := by rw [pow_succ']; ring

private lemma geom_half_sum (s : ℕ) :
    (∑ t ∈ Finset.range s, (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ t) + 1 = (3 / 2 : ℝ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private lemma upper_unit_inv_bounds {d : ℕ} {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, j < i → U i j = 0)
    (hhalf : ∀ i j, i < j → |U i j| ≤ 1 / 2) :
    IsUnit U.det ∧
    (∀ i j, j < i → U⁻¹ i j = 0) ∧
    (∀ i, U⁻¹ i i = 1) ∧
    (∀ i j, i ≤ j → |U⁻¹ i j| ≤ (3 / 2 : ℝ) ^ (j.val - i.val)) := by
  have hdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hdiag]
    · intro i j hij
      exact hlow i j hij
  have hunit : IsUnit U.det := by rw [hdet]; exact isUnit_one
  have hmul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hunit
  have hrow : ∀ i j, U⁻¹ i j +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k), U i k * U⁻¹ k j =
      if i = j then 1 else 0 := by
    intro i j
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    rw [← hij]
    have hsplit : ∑ k : Fin (d + 1), U i k * U⁻¹ k j =
        (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k = i), U i k * U⁻¹ k j) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k ≠ i), U i k * U⁻¹ k j) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k = i) _).symm
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k = i), U i k * U⁻¹ k j =
        U⁻¹ i j := by
      simp [Finset.filter_eq', hdiag i]
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k ≠ i), U i k * U⁻¹ k j =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k), U i k * U⁻¹ k j := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.ne'
      · intro k hk hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk hnot
        have hlt : k < i := lt_of_le_of_ne hnot hk
        rw [hlow i k hlt, zero_mul]
    rw [h1, h2]
  have hall : ∀ (m : ℕ) (i j : Fin (d + 1)), d - i.val = m →
      (j < i → U⁻¹ i j = 0) ∧
      (i = j → U⁻¹ i j = 1) ∧
      (i ≤ j → |U⁻¹ i j| ≤ (3 / 2 : ℝ) ^ (j.val - i.val)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i j hm
      have hgt : ∀ k : Fin (d + 1), i < k →
          (j < k → U⁻¹ k j = 0) ∧
          (k = j → U⁻¹ k j = 1) ∧
          (k ≤ j → |U⁻¹ k j| ≤ (3 / 2 : ℝ) ^ (j.val - k.val)) := by
        intro k hik
        have hkm : d - k.val < m := by omega
        exact ih (d - k.val) hkm k j rfl
      refine ⟨?_, ?_, ?_⟩
      · intro hji
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k), U i k * U⁻¹ k j = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [(hgt k hk).1 (lt_trans hji hk), mul_zero]
        have hr := hrow i j
        rw [h0, ite_eq_right hji.ne'] at hr
        linarith
      · intro hij
        subst hij
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k), U i k * U⁻¹ k i = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [(hgt k hk).1 hk, mul_zero]
        have hr := hrow i i
        rw [h0, ite_eq_left rfl] at hr
        linarith
      · intro hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k), U i k * U⁻¹ k i = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [(hgt k hk).1 hk, mul_zero]
          have hr := hrow i i
          rw [h0, ite_eq_left rfl] at hr
          have h1 : U⁻¹ i i = 1 := by linarith
          simp [h1]
        · have hr := hrow i j
          rw [ite_eq_right hlt.ne] at hr
          have heq : U⁻¹ i j =
              -(∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k), U i k * U⁻¹ k j) := by
            linarith
          rw [heq, abs_neg]
          have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k), U i k * U⁻¹ k j =
              ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k ∧ k ≤ j), U i k * U⁻¹ k j := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              exact hk.1
            · intro k hk hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hk hnot
              rw [(hgt k hk).1 (hnot hk), mul_zero]
          rw [hsum_eq]
          have htri : |∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k ∧ k ≤ j),
              U i k * U⁻¹ k j| ≤
              ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k ∧ k ≤ j),
                (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (j.val - k.val) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [abs_mul]
            exact mul_le_mul (hhalf i k hk.1) ((hgt k hk.1).2.2 hk.2)
              (abs_nonneg _) (by norm_num)
          have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => i < k ∧ k ≤ j),
              (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (j.val - k.val) =
              ∑ t ∈ Finset.range (j.val - i.val), (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ t := by
            refine Finset.sum_bij (fun k _ => j.val - k.val) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
              have : i.val < k.val := hk.1
              have : k.val ≤ j.val := hk.2
              omega
            · intro k₁ hk₁ k₂ hk₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
              have : k₁.val ≤ j.val := hk₁.2
              have : k₂.val ≤ j.val := hk₂.2
              exact Fin.ext (by omega)
            · intro t ht
              simp only [Finset.mem_range] at ht
              refine ⟨⟨j.val - t, by omega⟩, ?_, by dsimp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨show i.val < j.val - t by omega, show j.val - t ≤ j.val by omega⟩
            · intro k _; rfl
          have hgeom := geom_half_sum (j.val - i.val)
          linarith
  exact ⟨hunit,
    fun i j hij => (hall (d - i.val) i j rfl).1 hij,
    fun i => (hall (d - i.val) i i rfl).2.1 rfl,
    fun i j hij => (hall (d - i.val) i j rfl).2.2 hij⟩

private theorem basis_spd_fin (d : ℕ) (p : SPD (Fin (d + 1))) :
    ∃ γ : GL (Fin (d + 1)) ℤ,
      minSq (spdInv p) * (p.pull (zg γ)).mat.trace ≤ basisFactor (d + 1) ∧
      minSq p * (spdInv (p.pull (zg γ))).mat.trace ≤ basisFactor (d + 1) := by
  obtain ⟨γ, r, U, hfac, hr_pos, hU_diag, hU_low, hU_half, hr_kz⟩ := exists_kz_decomp d p
  obtain ⟨hU_unit, hV_low, hV_diag, hV_bound⟩ := upper_unit_inv_bounds hU_diag hU_low hU_half
  let p₃ : SPD (Fin (d + 1)) := p.pull (zg γ)
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := diagonal r * U
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U⁻¹ * diagonal (fun i => (r i)⁻¹)
  have hD1 : diagonal r * diagonal (fun i => (r i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (hr_pos i).ne'
  have hD2 : diagonal (fun i => (r i)⁻¹) * diagonal r = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact inv_mul_cancel₀ (hr_pos i).ne'
  have hAB : A * B = 1 := by
    calc
      A * B = diagonal r * (U * U⁻¹) * diagonal (fun i => (r i)⁻¹) := by
        simp [A, B, Matrix.mul_assoc]
      _ = diagonal r * diagonal (fun i => (r i)⁻¹) := by
        rw [Matrix.mul_nonsing_inv U hU_unit, Matrix.mul_one]
      _ = 1 := hD1
  have hBA : B * A = 1 := by
    calc
      B * A = U⁻¹ * ((diagonal (fun i => (r i)⁻¹) * diagonal r) * U) := by
        simp only [A, B, Matrix.mul_assoc]
      _ = U⁻¹ * U := by rw [hD2, Matrix.one_mul]
      _ = 1 := Matrix.nonsing_inv_mul U hU_unit
  have hp₃_inv : (spdInv p₃).mat = B * Bᵀ := by
    change p₃.mat⁻¹ = B * Bᵀ
    apply Matrix.inv_eq_right_inv
    rw [show p₃.mat = Aᵀ * A from hfac]
    calc
      Aᵀ * A * (B * Bᵀ) = Aᵀ * (A * B) * Bᵀ := by simp [Matrix.mul_assoc]
      _ = Aᵀ * Bᵀ := by rw [hAB, Matrix.mul_one]
      _ = (B * A)ᵀ := (Matrix.transpose_mul B A).symm
      _ = 1 := by rw [hBA, Matrix.transpose_one]
  -- Primal minimum bound: minSq p ≤ (r 0)^2
  have hmin_primal : minSq p ≤ (r 0) ^ 2 := by
    rw [← minSq_pull_zg p γ]
    have hle := minSq_le p₃ (x := Pi.single (0 : Fin (d + 1)) (1 : ℤ)) (by simp)
    have hzv0 : zv (Pi.single (0 : Fin (d + 1)) (1 : ℤ)) = Pi.single 0 (1 : ℝ) := by
      ext i; by_cases hi : i = 0 <;> simp [zv, hi]
    rw [hzv0, SPD.eval, show p₃.mat = Aᵀ * A from hfac, eval_gram_factor] at hle
    have hmv : A *ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℝ) = Pi.single 0 (r 0) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, A, Matrix.diagonal_mul]
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · by_cases hi : i = 0
        · subst hi; simp [hU_diag 0]
        · simp [hi, hU_low i 0 (Fin.pos_of_ne_zero hi)]
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hmv, dotProduct_single] at hle
    simpa [sq] using hle
  -- Dual minimum bound: minSq (spdInv p) ≤ ((r (Fin.last d))^2)⁻¹
  have hmin_dual : minSq (spdInv p) ≤ ((r (Fin.last d)) ^ 2)⁻¹ := by
    rw [← minSq_inv_pull_zg p γ]
    have hle := minSq_le (spdInv p₃) (x := Pi.single (Fin.last d) (1 : ℤ)) (by simp)
    have hzvL : zv (Pi.single (Fin.last d) (1 : ℤ)) = Pi.single (Fin.last d) (1 : ℝ) := by
      ext i; by_cases hi : i = Fin.last d <;> simp [zv, hi]
    rw [hzvL, SPD.eval, hp₃_inv] at hle
    have hdot : Pi.single (Fin.last d) (1 : ℝ) ⬝ᵥ (B * Bᵀ) *ᵥ Pi.single (Fin.last d) 1 =
        (Bᵀ *ᵥ Pi.single (Fin.last d) 1) ⬝ᵥ (Bᵀ *ᵥ Pi.single (Fin.last d) 1) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      rw [← Matrix.mulVec_transpose]
    rw [hdot] at hle
    have hmv : Bᵀ *ᵥ Pi.single (Fin.last d) (1 : ℝ) =
        Pi.single (Fin.last d) (r (Fin.last d))⁻¹ := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.mul_diagonal]
      rw [Finset.sum_eq_single (Fin.last d)]
      · by_cases hj : j = Fin.last d
        · subst hj; simp [hV_diag]
        · have hlt : j < Fin.last d := lt_of_le_of_ne (Fin.le_last j) hj
          simp [hj, hV_low (Fin.last d) j hlt]
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hmv, dotProduct_single] at hle
    simpa [sq, mul_inv] using hle
  -- Trace formulas
  have htr_p₃ : p₃.mat.trace = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (r i * U i j) ^ 2 := by
    rw [show p₃.mat = Aᵀ * A from hfac, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    simp only [A, Matrix.diagonal_mul]
    rw [Finset.sum_comm]
  have htr_inv : (spdInv p₃).mat.trace =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (U⁻¹ i j * (r j)⁻¹) ^ 2 := by
    rw [hp₃_inv, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    simp only [B, Matrix.mul_diagonal]
  refine ⟨γ, ?_, ?_⟩
  · -- Bound 1: minSq (spdInv p) * p₃.mat.trace ≤ (d + 1)^2 * 4^(d + 1)
    have htr_le : p₃.mat.trace ≤
        ((d + 1 : ℝ) ^ 2 * (4 : ℝ) ^ (d + 1)) * (r (Fin.last d)) ^ 2 := by
      rw [htr_p₃]
      have hterm : ∀ i j : Fin (d + 1),
          (r i * U i j) ^ 2 ≤ (4 : ℝ) ^ (d + 1) * (r (Fin.last d)) ^ 2 := by
        intro i j
        have hU_sq : (U i j) ^ 2 ≤ 1 := by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have h := hU_half i j hlt
            rw [← sq_abs]
            nlinarith [abs_nonneg (U i j)]
          · simp [hU_diag]
          · simp [hU_low i j hgt]
        have hr_le := r_sq_le_ratio hr_kz i (Fin.last d) (Fin.le_last i)
        have hpow : (4 / 3 : ℝ) ^ ((Fin.last d).val - i.val) ≤ (4 : ℝ) ^ (d + 1) := by
          calc
            (4 / 3 : ℝ) ^ ((Fin.last d).val - i.val)
                ≤ (4 : ℝ) ^ ((Fin.last d).val - i.val) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
            _ ≤ (4 : ℝ) ^ (d + 1) :=
              pow_le_pow_right₀ (by norm_num) (by simp; omega)
        calc
          (r i * U i j) ^ 2 = (r i) ^ 2 * (U i j) ^ 2 := mul_pow _ _ _
          _ ≤ (r i) ^ 2 * 1 := mul_le_mul_of_nonneg_left hU_sq (sq_nonneg _)
          _ = (r i) ^ 2 := mul_one _
          _ ≤ (4 / 3 : ℝ) ^ ((Fin.last d).val - i.val) * (r (Fin.last d)) ^ 2 := hr_le
          _ ≤ (4 : ℝ) ^ (d + 1) * (r (Fin.last d)) ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      calc
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (r i * U i j) ^ 2
            ≤ ∑ _i : Fin (d + 1), ∑ _j : Fin (d + 1),
                (4 : ℝ) ^ (d + 1) * (r (Fin.last d)) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = ((d + 1 : ℝ) ^ 2 * (4 : ℝ) ^ (d + 1)) * (r (Fin.last d)) ^ 2 := by
          simp [sq]
          ring
    have hrL : r (Fin.last d) ≠ 0 := (hr_pos _).ne'
    calc
      minSq (spdInv p) * p₃.mat.trace
          ≤ ((r (Fin.last d)) ^ 2)⁻¹ * p₃.mat.trace :=
        mul_le_mul_of_nonneg_right hmin_dual (trace_nonneg p₃)
      _ ≤ ((r (Fin.last d)) ^ 2)⁻¹ *
            (((d + 1 : ℝ) ^ 2 * (4 : ℝ) ^ (d + 1)) * (r (Fin.last d)) ^ 2) :=
        mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = basisFactor (d + 1) := by
        unfold basisFactor
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hrL]
  · -- Bound 2: minSq p * (spdInv p₃).mat.trace ≤ (d + 1)^2 * 4^(d + 1)
    have hmul_le : (r 0) ^ 2 * (spdInv p₃).mat.trace ≤ basisFactor (d + 1) := by
      rw [htr_inv, Finset.mul_sum]
      have hterm : ∀ i j : Fin (d + 1),
          (r 0) ^ 2 * (U⁻¹ i j * (r j)⁻¹) ^ 2 ≤ (4 : ℝ) ^ (d + 1) := by
        intro i j
        by_cases hij : i ≤ j
        · have hr_le := r_sq_le_ratio hr_kz 0 j (Fin.zero_le j)
          simp only [Fin.val_zero, Nat.sub_zero] at hr_le
          have hV := hV_bound i j hij
          have hV_sq : (U⁻¹ i j) ^ 2 ≤ (9 / 4 : ℝ) ^ j.val := by
            calc
              (U⁻¹ i j) ^ 2 = |U⁻¹ i j| ^ 2 := (sq_abs _).symm
              _ ≤ ((3 / 2 : ℝ) ^ (j.val - i.val)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hV 2
              _ = (9 / 4 : ℝ) ^ (j.val - i.val) := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              _ ≤ (9 / 4 : ℝ) ^ j.val :=
                pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
          have hrj : 0 < (r j) ^ 2 := sq_pos_of_pos (hr_pos j)
          have hratio : (r 0) ^ 2 * ((r j)⁻¹) ^ 2 ≤ (4 / 3 : ℝ) ^ j.val := by
            rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hrj]
            exact hr_le
          calc
            (r 0) ^ 2 * (U⁻¹ i j * (r j)⁻¹) ^ 2
                = ((r 0) ^ 2 * ((r j)⁻¹) ^ 2) * (U⁻¹ i j) ^ 2 := by ring
            _ ≤ (4 / 3 : ℝ) ^ j.val * (9 / 4 : ℝ) ^ j.val :=
              mul_le_mul hratio hV_sq (sq_nonneg _) (by positivity)
            _ = (3 : ℝ) ^ j.val := by
              rw [← mul_pow]; norm_num
            _ ≤ (4 : ℝ) ^ j.val := pow_le_pow_left₀ (by norm_num) (by norm_num) _
            _ ≤ (4 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        · have hlt : j < i := lt_of_not_ge hij
          rw [hV_low i j hlt]
          simp
      calc
        ∑ i : Fin (d + 1), (r 0) ^ 2 * ∑ j : Fin (d + 1), (U⁻¹ i j * (r j)⁻¹) ^ 2
            = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (r 0) ^ 2 * (U⁻¹ i j * (r j)⁻¹) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ ≤ ∑ _i : Fin (d + 1), ∑ _j : Fin (d + 1), (4 : ℝ) ^ (d + 1) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = basisFactor (d + 1) := by
          unfold basisFactor
          simp [sq]
          ring
    exact (mul_le_mul_of_nonneg_right hmin_primal (trace_nonneg (spdInv p₃))).trans hmul_le

end KZReduction

/-! ### Part 7: Transfer `basis_spd` from `Fin (d + 1)` to arbitrary `n` -/

section Transfer

private def spdRelabel {n m : Type*} [Fintype n] [Fintype m]
    (p : SPD n) (e : n ≃ m) : SPD m :=
  ⟨p.mat.submatrix e.symm e.symm, by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
      exact congrFun (congrFun (spd_symm p) (e.symm i)) (e.symm j)
    · intro x hx
      have hxe : x ∘ e ≠ 0 := by
        intro h0
        apply hx
        ext j
        simpa using congrFun h0 (e.symm j)
      have hpos := spd_eval_pos p hxe
      have heq : x ⬝ᵥ p.mat.submatrix e.symm e.symm *ᵥ x = p.eval (x ∘ e) := by
        simp only [SPD.eval, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← e.sum_comp]
        simp
      simpa [heq] using hpos⟩

private def glReindex {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) : GL n R ≃* GL m R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv

private lemma val_glReindex {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) (g : GL n R) :
    (glReindex e g).val = g.val.submatrix e.symm e.symm := rfl

private lemma zg_glReindex {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) (γ : GL n ℤ) :
    zg (glReindex e γ) = glReindex e (zg γ) := by
  apply Units.ext
  ext i j
  rfl

private lemma relabel_pull {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (p : SPD n) (e : n ≃ m) (g : GL n ℝ) :
    spdRelabel (p.pull g) e = (spdRelabel p e).pull (glReindex e g) := by
  apply spd_ext
  ext i j
  simp only [SPD.pull, spdRelabel, val_glReindex, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← e.sum_comp]
  simp

private lemma inv_relabel {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (p : SPD n) (e : n ≃ m) :
    spdInv (spdRelabel p e) = spdRelabel (spdInv p) e := by
  apply spd_ext
  change (p.mat.submatrix e.symm e.symm)⁻¹ = p.mat⁻¹.submatrix e.symm e.symm
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [← e.sum_comp]
  have h1 : p.mat * p.mat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv p.mat (isUnit_iff_ne_zero.mpr p.posDef.det_pos.ne')
  have h2 := congrFun (congrFun h1 (e.symm i)) (e.symm j)
  simp only [Matrix.mul_apply, Matrix.one_apply] at h2
  simpa using h2

private lemma minSq_relabel {n m : Type*} [Fintype n] [Fintype m] [Nonempty n] [Nonempty m]
    (p : SPD n) (e : n ≃ m) : minSq (spdRelabel p e) = minSq p := by
  have heval : ∀ x : m → ℤ, (spdRelabel p e).eval (zv x) = p.eval (zv (x ∘ e)) := by
    intro x
    simp only [SPD.eval, spdRelabel, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, zv]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp]
    simp
  apply le_antisymm
  · apply le_minSq
    intro x hx
    have hne : x ∘ e.symm ≠ 0 := by
      intro h0
      apply hx
      ext i
      simpa using congrFun h0 (e i)
    have hle := minSq_le (spdRelabel p e) hne
    rw [heval] at hle
    have hcomp : (x ∘ e.symm) ∘ e = x := by ext i; simp
    rwa [hcomp] at hle
  · apply le_minSq
    intro x hx
    rw [heval]
    refine minSq_le p (fun h0 => hx ?_)
    ext j
    simpa using congrFun h0 (e.symm j)

private lemma trace_relabel {n m : Type*} [Fintype n] [Fintype m]
    (p : SPD n) (e : n ≃ m) : (spdRelabel p e).mat.trace = p.mat.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, spdRelabel, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  simp

private theorem exists_eligible {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (g : GL n ℝ) :
    let _ : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
    ∃ γ : GL n ℤ, g * zg γ ∈ eligible := by
  let _ : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
  have hc : 0 < Fintype.card n := Fintype.card_pos
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Fintype.card n = d + 1 := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let e : n ≃ Fin (d + 1) := (Fintype.equivFin n).trans (finCongr hd)
  let p : SPD n := Conjectures.Bsd.RcCoreP331V1.Frames.gram g
  obtain ⟨k, hk1, hk2⟩ := basis_spd_fin d (spdRelabel p e)
  obtain ⟨γ, rfl⟩ := (glReindex e).surjective k
  have hre : (spdRelabel p e).pull (zg (glReindex e γ)) = spdRelabel (p.pull (zg γ)) e := by
    rw [zg_glReindex, relabel_pull]
  have h1 : ((spdRelabel p e).pull (zg (glReindex e γ))).mat.trace = (p.pull (zg γ)).mat.trace := by
    rw [hre, trace_relabel]
  have h2 : (spdInv ((spdRelabel p e).pull (zg (glReindex e γ)))).mat.trace =
      (spdInv (p.pull (zg γ))).mat.trace := by
    rw [hre, inv_relabel, trace_relabel]
  have hmin1 : minSq (spdInv (spdRelabel p e)) = minSq (spdInv p) := by
    rw [inv_relabel, minSq_relabel]
  have hmin2 : minSq (spdRelabel p e) = minSq p := minSq_relabel p e
  rw [hmin1, h1] at hk1
  rw [hmin2, h2] at hk2
  refine ⟨γ, ?_, ?_⟩
  · rw [thick_dual_zg, thick, ← inv_gram, hd]
    rw [pull_gram, trace_gram] at hk1
    exact hk1
  · rw [thick_zg, thick, hd]
    rw [pull_gram, trace_inv_gram] at hk2
    exact hk2

end Transfer

/-! ### Part 8: Measurable fundamental region `exists_region` -/

section Domain

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma measurable_dual :
    let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
    Measurable (dual (n := n)) := by
  let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
  have : BorelSpace (GL n ℝ) := ⟨rfl⟩
  exact continuous_id.inv.star.measurable

private lemma measurable_thick :
    let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
    Measurable (thick (n := n)) := by
  let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
  have : BorelSpace (GL n ℝ) := ⟨rfl⟩
  unfold thick minSq
  apply Measurable.iInf
  intro x
  simp_rw [eval_gram]
  have hcont : Continuous (fun g : GL n ℝ => (g.val *ᵥ zv x.1) ⬝ᵥ (g.val *ᵥ zv x.1)) := by
    have hval : Continuous (fun g : GL n ℝ => g.val) := openEmbedding_val.continuous
    fun_prop
  exact hcont.measurable

private lemma measurable_eligible :
    let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
    let _ : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
    MeasurableSet (eligible (n := n)) := by
  let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
  let _ := Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := ℝ)
  have : BorelSpace (GL n ℝ) := ⟨rfl⟩
  have nm : Measurable (fun g : GL n ℝ => ‖g.val‖) :=
    openEmbedding_val (n := n) |>.continuous.norm.measurable
  exact (measurableSet_le ((measurable_thick.comp measurable_dual).mul (nm.pow_const 2))
    measurable_const).inter
    (measurableSet_le (measurable_thick.mul ((nm.comp measurable_inv).pow_const 2))
      measurable_const)

private lemma exists_windows :
    ∃ U : ℕ → Set (GL n ℝ),
      (∀ i, IsOpen (U i)) ∧ (∀ i, Separated (U i)) ∧ ∀ g, ∃ i, g ∈ U i := by
  have : SecondCountableTopology (GL n ℝ) :=
    openEmbedding_ambientVec.isInducing.secondCountableTopology
  obtain ⟨V, o, pre⟩ := closedEmbedding_zg.isInducing.isOpen_iff.mp
    (isOpen_discrete ({1} : Set (GL n ℤ)))
  have one : (1 : GL n ℝ) ∈ V := by
    have : (1 : GL n ℤ) ∈ zg ⁻¹' V := pre.symm ▸ Set.mem_singleton _
    simpa [zg_one] using this
  have loc (g : GL n ℝ) : ∃ U, IsOpen U ∧ Separated U ∧ g ∈ U := by
    obtain ⟨u, v, ou, ov, gu, gv, sub⟩ := isOpen_prod_iff.mp
      (o.preimage (continuous_fst.inv.mul continuous_snd)) g g (by simpa)
    refine ⟨_, ou.inter ov, ?_, gu, gv⟩
    intro x hx γ h
    have mem : x⁻¹ * (x * zg γ) ∈ V := @sub (x, x * zg γ) ⟨hx.1, h.2⟩
    have : γ ∈ zg ⁻¹' V := by simpa using mem
    rwa [pre, Set.mem_singleton_iff] at this
  choose W o s m using loc
  obtain ⟨f, c⟩ := isLindelof_univ.indexed_countable_subcover W o
    (fun x _ => Set.mem_iUnion.mpr ⟨_, m x⟩)
  exact ⟨W ∘ f, fun _ => o _, fun _ => s _, fun g => Set.mem_iUnion.mp (c (Set.mem_univ g))⟩

theorem exists_region [Nonempty n] :
    let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
    let _ : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
    ∃ s : Set (GL n ℝ), IsRegion s := by
  classical
  let _ : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
  let _ : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
  have : BorelSpace (GL n ℝ) := ⟨rfl⟩
  have : Countable (GL n ℤ) :=
    (show Function.Injective (fun g : GL n ℤ => Matrix.vec g.val) from
      vec_bijective.injective.comp Units.val_injective).countable
  obtain ⟨U, o, sep, c⟩ := exists_windows (n := n)
  let V (i : ℕ) := U i ∩ eligible
  have m (i : ℕ) : MeasurableSet (V i) := (o i).measurableSet.inter measurable_eligible
  refine ⟨⋃ i, (V i ∩ {g | ∀ j, ∀ γ : GL n ℤ, g * zg γ ∈ V j → i ≤ j}), ?_, ?_, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun i => (m i).inter ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun γ => ?_
    by_cases h : i ≤ j
    · simp [h]
    · simp only [h, imp_false]
      exact ((m j).preimage (measurable_id.mul_const (zg γ))).compl
  · exact Set.iUnion_subset fun i _ h => h.1.2
  · intro g hg γ h
    obtain ⟨i, vi, mi⟩ := Set.mem_iUnion.mp hg
    obtain ⟨j, vj, mj⟩ := Set.mem_iUnion.mp h
    have hij : i = j := le_antisymm (mi _ _ vj) (mj i γ⁻¹ (by
      simpa [zg_inv, mul_assoc] using vi))
    subst hij
    exact sep _ g vi.1 γ vj.1
  · intro g
    have ex : ∃ i, ∃ γ : GL n ℤ, g * zg γ ∈ V i := by
      obtain ⟨γ, h⟩ := exists_eligible g
      obtain ⟨i, hi⟩ := c (g * zg γ)
      exact ⟨i, γ, hi, h⟩
    obtain ⟨γ, h⟩ := Nat.find_spec ex
    refine ⟨γ, Set.mem_iUnion.mpr ⟨_, h, ?_⟩⟩
    intro j k h'
    exact Nat.find_min' ex
      (show ∃ δ : GL n ℤ, g * zg δ ∈ V j from ⟨γ * k, by simpa [zg_mul, ← mul_assoc] using h'⟩)

end Domain

end Conjectures.Bsd.RcCoreP331FramesRegionImpl

/-! ### Part 9: Main theorem -/

theorem Conjectures.Bsd.RcCoreP331FramesRegion :
    Conjectures.Bsd.RcCoreP331V1.Frames.FramesRegionAndPackingProp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ _ _
    exact Conjectures.Bsd.RcCoreP331FramesRegionImpl.exists_region
  · intro n _ _ S hS hpack
    exact Conjectures.Bsd.RcCoreP331FramesRegionImpl.volume_le_of_pack hS hpack
  · intro n _ _ g a b hab
    exact Conjectures.Bsd.RcCoreP331FramesRegionImpl.volume_box g hab
  · intro n _ _ a b s ha hb hs
    exact Conjectures.Bsd.RcCoreP331FramesRegionImpl.vol_preimage ha hb hs
