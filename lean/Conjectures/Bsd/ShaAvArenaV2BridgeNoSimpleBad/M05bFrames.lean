import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M05aSpd
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Nat.Log

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.RankCircuits.Frames.Cast
  - OAI.NumberTheory.RankCircuits.Frames.Minimum
  - OAI.NumberTheory.RankCircuits.Frames.Packing
  - OAI.NumberTheory.RankCircuits.Frames.Split
  - OAI.NumberTheory.RankCircuits.Frames.Basis

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! ## Source: OAI.NumberTheory.RankCircuits.Frames.Cast -/

/-!
# Integer lifts for real frames
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.Frames
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open SPD Matrix

variable {m n : Type*}

def zv (x : n → ℤ) : n → ℝ := fun i => (x i : ℝ)

theorem zv_apply (x : n → ℤ) (i : n) : zv x i = (x i : ℝ) := rfl

theorem zv_zero : zv (0 : n → ℤ) = 0 := by ext; simp [zv]

theorem zv_add (x y : n → ℤ) : zv (x+y) = zv x + zv y := by ext; simp [zv]
theorem zv_sub (x y : n → ℤ) : zv (x-y) = zv x - zv y := by ext; simp [zv]
theorem zv_neg (x : n → ℤ) : zv (-x) = -zv x := by ext; simp [zv]

theorem zv_zsmul (a : ℤ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp [zv]

theorem zv_nsmul (a : ℕ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp [zv]

theorem zv_injective : Function.Injective (zv (n := n)) := by
  intro x y h
  ext i
  simpa [zv] using congrFun h i

theorem zv_eq_zero (x : n → ℤ) : zv x = 0 ↔ x = 0 :=
  by rw [← zv_zero, zv_injective.eq_iff]

theorem dot_zv [Fintype n] (x y : n → ℤ) : zv x ⬝ᵥ zv y = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  simp [dotProduct, zv]

theorem zv_elim (x : n → ℤ) (y : m → ℤ) :
    zv (Sum.elim x y) = Sum.elim (zv x) (zv y) := by ext (_|_) <;> rfl

def zm (A : Matrix n m ℤ) : Matrix n m ℝ := A.map (Int.castRingHom ℝ)

theorem zm_apply (A : Matrix n m ℤ) (i : n) (j : m) :
    zm A i j = (A i j : ℝ) := rfl

theorem zm_injective : Function.Injective (zm (n := n) (m := m)) := by
  intro X Y h
  ext i j
  have : (X i j : ℝ) = _ := congr($h i j)
  simpa [zm] using this

theorem zm_vecMulVec (x : n → ℤ) (y : m → ℤ) :
    zm (vecMulVec x y) = vecMulVec (zv x) (zv y) := by
  ext; simp [vecMulVec, zm, zv]

theorem zv_mulVec [Fintype m] (A : Matrix n m ℤ) (x : m → ℤ) :
    zv (A *ᵥ x) = zm A *ᵥ zv x := by
  ext; simp [mulVec, dotProduct, zm, zv]

variable [Fintype n] [DecidableEq n]

def zg : GL n ℤ →* GL n ℝ :=
  GeneralLinearGroup.map (Int.castRingHom ℝ)

theorem val_zg (g : GL n ℤ) : (zg g).val = zm g.val := rfl

theorem zg_injective : Function.Injective (zg (n := n)) := by
  intro g h e
  exact Units.ext (zm_injective congr(($e).val))

theorem zg_star (g : GL n ℤ) : zg (star g) = star (zg g) := by
  apply Units.ext
  rw [val_star, val_zg, val_zg, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  rfl

theorem det_zg (g : GL n ℤ) : |(zg g).val.det| = 1 := by
  have hx : (zg g).val.det = (g.val.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) g.val).symm
  rw [hx]
  exact abs_unit_intCast (GeneralLinearGroup.det g)

variable [Fintype m] [DecidableEq m]

theorem zg_glReindex (e : n ≃ m) (g : GL n ℤ) :
    zg (glReindex e g) = glReindex e (zg g) := Units.ext rfl

theorem zg_glBlock (g : GL n ℤ) (h : GL m ℤ) :
    zg (glBlock g h) = glBlock (zg g) (zg h) := by
  apply Units.ext
  simp [val_zg, val_glBlock, zm, fromBlocks_map]

theorem zg_upperGL (C : Matrix n m ℤ) : zg (upperGL C) = upperGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_upperGL, zm, fromBlocks_map]

theorem zg_lowerGL (C : Matrix m n ℤ) : zg (lowerGL C) = lowerGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_lowerGL, zm, fromBlocks_map]

open Topology

omit [Fintype n] [DecidableEq n] in
theorem closedEmbedding_zv : IsClosedEmbedding (zv (n := n)) :=
  IsClosedEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real)

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem closedEmbedding_zm : IsClosedEmbedding (zm (n := n) (m := m)) :=
  IsClosedEmbedding.piMap (fun _ => closedEmbedding_zv)

theorem closedEmbedding_zg : IsClosedEmbedding (zg (n := n)) :=
  IsClosedEmbedding.units_map (α := Matrix n n ℤ) (β := Matrix n n ℝ)
    (f := (Int.castRingHom ℝ).mapMatrix.toMonoidHom)
    closedEmbedding_zm

end Conjectures.Bsd.ShaAvBridgeV1.RC.Frames


/-! ## Source: OAI.NumberTheory.RankCircuits.Frames.Minimum -/

/-!
# Integral minimum of a real form; primitive vectors
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.Frames
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open SPD Matrix

variable {n : Type*} [Fintype n]

/-- Coordinate ideal is the unit ideal, in Bézout form. -/
def Prim (x : n → ℤ) : Prop := ∃ u : n → ℤ, x ⬝ᵥ u = 1

theorem Prim.ne_zero {x : n → ℤ} (h : Prim x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨u,h⟩ := h; simp at h

theorem prim_smul_unique {x y : n → ℤ} (hx : Prim x) (hy : Prim y)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (e : a • x = b • y) :
    a = b ∧ x = y := by
  have dvd (x y : n → ℤ) (h : Prim x) (a b : ℤ) (e : a • x = b • y) : b ∣ a := by
    obtain ⟨u,hu⟩ := h
    have h' := congr($e ⬝ᵥ u)
    rw [smul_dotProduct, smul_dotProduct, hu, smul_eq_mul, smul_eq_mul, mul_one] at h'
    exact ⟨_,h'⟩
  have ab := le_antisymm (Int.le_of_dvd hb (dvd y x hy b a e.symm))
    (Int.le_of_dvd ha (dvd x y hx a b e))
  subst b
  exact ⟨rfl, smul_right_injective _ ha.ne' e⟩

theorem exists_prim {x : n → ℤ} (hx : x ≠ 0) :
    ∃ (y : n → ℤ) (d : ℤ), Prim y ∧ 0 < d ∧ x = d • y := by
  classical
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  obtain ⟨d,⟨hd,u,hu⟩,least⟩ := Int.exists_least_of_bdd
    (P := fun d => 0 < d ∧ ∃ u, x ⬝ᵥ u = d)
    ⟨0,fun _ h => h.1.le⟩
    ⟨_,pos,x,rfl⟩
  let y := fun i => x i / d
  have e : x = d • y := by
    ext i
    have mod : x i % d ≤ 0 := by
      by_contra! h
      apply (Int.emod_lt_of_pos _ hd).not_ge
      refine least _ ⟨h, Pi.single i 1 - (y i) • u, ?_⟩
      rw [dotProduct_sub, dotProduct_smul, hu, dotProduct_single, Int.emod_def,
        smul_eq_mul, mul_comm _ d, mul_one]
    have r := le_antisymm mod (Int.emod_nonneg _ hd.ne')
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero r)).symm
  refine ⟨y,d,⟨u,?_⟩,hd,e⟩
  rw [e, smul_dotProduct, smul_eq_mul] at hu
  exact mul_left_cancel₀ hd.ne' (hu.trans (mul_one d).symm)

theorem sup_le_sqrt_dot (x : n → ℝ) : ‖x‖ ≤ √(x ⬝ᵥ x) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i * x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem sup_sq_le_dot (x : n → ℝ) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Real.sq_sqrt h]
  exact pow_le_pow_left₀ (norm_nonneg _) (sup_le_sqrt_dot x) _

theorem dot_le_sup_sq (x : n → ℝ) : x ⬝ᵥ x ≤ Fintype.card n * ‖x‖^2 := by
  rw [show Fintype.card n * ‖x‖^2 = ∑ _ : n, ‖x‖^2 by simp]
  apply Finset.sum_le_sum; intro i _
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _

theorem finite_z_sublevel (p : SPD n) (B : ℝ) :
    {x : n → ℤ | p.eval (zv x) ≤ B}.Finite := by
  classical
  have k := isCompact_closedBall (0 : n → ℝ) (√(Real.exp (dist p 1) * B))
  apply (closedEmbedding_zv.isCompact_preimage k).finite_of_discrete.subset
  intro x hx
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  apply (sup_le_sqrt_dot _).trans
  rw [← eval_one]
  exact Real.sqrt_le_sqrt ((p.eval_le 1 _).trans
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le))

/-- Squared first minimum of the marked lattice. -/
def minSq (p : SPD n) : ℝ := ⨅ x : {x : n → ℤ // x ≠ 0}, p.eval (zv x.1)

theorem minSq_le (p : SPD n) {x : n → ℤ} (hx : x ≠ 0) : minSq p ≤ p.eval (zv x) :=
  ciInf_le (f := fun x : {x : n → ℤ // x ≠ 0} => p.eval (zv x.1))
    ⟨0, Set.forall_mem_range.mpr (fun _ => p.eval_nonneg _)⟩ ⟨x,hx⟩

variable [Nonempty n]

theorem le_minSq (p : SPD n) {b : ℝ} (h : ∀ x, x ≠ 0 → b ≤ p.eval (zv x)) :
    b ≤ minSq p := by
  have : Nonempty {x : n → ℤ // x ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  exact le_ciInf fun x => h x x.property

theorem exists_prim_min (p : SPD n) : ∃ x, Prim x ∧ p.eval (zv x) = minSq p := by
  let s := {x | p.eval (zv x) ≤ p.eval (zv 1)} ∩ {x | x ≠ 0}
  obtain ⟨v,⟨hv,hv0⟩,h⟩ := Set.exists_min_image s (fun x => p.eval (zv x))
    ((finite_z_sublevel p _).inter_of_left _) ⟨1, by simp, by simp⟩
  have b : p.eval (zv v) ≤ minSq p := by
    apply le_minSq
    intro x hx
    rcases le_total (p.eval (zv x)) (p.eval (zv 1)) with le|le
    · exact h x ⟨le,hx⟩
    · exact le_trans hv le
  obtain ⟨x,d,hx,hd,rfl⟩ := exists_prim hv0
  refine ⟨x,hx, le_antisymm (le_trans ?_ b) (minSq_le p hx.ne_zero)⟩
  rw [zv_zsmul, eval_smul]
  exact le_mul_of_one_le_left (p.eval_nonneg _) (one_le_pow₀ (by exact_mod_cast hd))

theorem minSq_pos (p : SPD n) : 0 < minSq p := by
  obtain ⟨x,hx,e⟩ := exists_prim_min p
  exact e ▸ p.eval_pos ((zv_eq_zero _).not.mpr hx.ne_zero)

variable [DecidableEq n]

private theorem minSq_le_pull (p : SPD n) (g : GL n ℤ) :
    minSq p ≤ minSq (p.pull (zg g)) := by
  apply le_minSq
  intro x hx
  rw [eval_pull, val_zg, ← zv_mulVec]
  apply minSq_le
  intro e
  apply hx
  have h := congr(g⁻¹.val *ᵥ $e)
  rwa [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h

theorem minSq_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq (p.pull (zg g)) = minSq p := by
  refine le_antisymm ?_ (minSq_le_pull p g)
  simpa [map_inv, pull_inv_cancel] using minSq_le_pull (p.pull (zg g)) g⁻¹

theorem minSq_inv_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq ((p.pull (zg g))⁻¹) = minSq (p⁻¹) := by
  rw [inv_pull, ← map_inv, ← zg_star, minSq_pull_zg]

section
omit [DecidableEq n]

variable {m : Type*} [Fintype m] [Nonempty m]

omit [Nonempty n] in
private theorem minSq_le_relabel (p : SPD n) (e : n ≃ m) :
    minSq p ≤ minSq (p.relabel e) := by
  apply le_minSq
  intro x hx
  rw [eval_relabel]
  refine minSq_le p (x := x ∘ e) ?_
  exact fun h => hx (funext fun j => by simpa using congrFun h (e.symm j))

theorem minSq_relabel (p : SPD n) (e : n ≃ m) :
    minSq (p.relabel e) = minSq p := by
  refine le_antisymm ?_ (minSq_le_relabel p e)
  simpa [relabel_symm] using minSq_le_relabel (p.relabel e) e.symm

omit [Nonempty m] in
theorem minSq_le_first (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.first := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (zv x) (0 : m → ℝ) = zv (Sum.elim x 0) := by simp [zv_elim, zv_zero]
  rw [eval_first, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inl i)))

omit [Nonempty n] in
theorem minSq_le_second (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.second := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (0 : n → ℝ) (zv x) = zv (Sum.elim 0 x) := by simp [zv_elim, zv_zero]
  rw [eval_second, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inr i)))

end

end Conjectures.Bsd.ShaAvBridgeV1.RC.Frames


/-! ## Source: OAI.NumberTheory.RankCircuits.Frames.Packing -/

/-!
# Box packing and Minkowski for real frames
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.Frames
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open SPD Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]


omit [DecidableEq n] in
def cube (a b : ℝ) : Set (n → ℝ) := Set.univ.pi fun _ => Set.Ico a b

section
omit [DecidableEq n]

omit [Fintype n] in
theorem mem_cube {a b : ℝ} {x : n → ℝ} :
    x ∈ cube a b ↔ ∀ i, a ≤ x i ∧ x i < b := by simp [cube, Set.mem_pi]

theorem measurable_cube (a b : ℝ) : MeasurableSet (cube (n := n) a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cube (a b : ℝ) :
    volume (cube (n := n) a b) = ENNReal.ofReal (b-a) ^ Fintype.card n := by
  simpa [cube] using (Real.volume_pi_Ico (a := fun _ : n => a) (b := fun _ => b))

omit [Fintype n] in
theorem mem_unit (x : n → ℝ) (z : n → ℤ) :
    x - zv z ∈ cube 0 1 ↔ (fun i => ⌊x i⌋) = z := by
  simp [mem_cube, funext_iff, Int.floor_eq_iff, sub_lt_iff_lt_add', sub_nonneg, zv]

omit [Fintype n] in
theorem pack_unit_cover (x : n → ℝ) : ∃ z, x - zv z ∈ cube 0 1 :=
  ⟨_, (mem_unit ..).mpr rfl⟩

theorem volume_le_of_pack {S : Set (n → ℝ)} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z, x - y = zv z → z = 0) :
    volume S ≤ 1 := by
  let f (z : n → ℤ) := {x | x ∈ S ∧ x - zv z ∈ cube 0 1}
  let g z := (· + zv z) ⁻¹' f z
  have cover : S ⊆ ⋃ z, f z := by
    intro x hx
    obtain ⟨z,hz⟩ := pack_unit_cover x
    exact Set.mem_iUnion.mpr ⟨z, hx,hz⟩
  have disj : Pairwise (Function.onFun Disjoint g) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    have e := h (x + zv z) hz.1 (x + zv w) hw.1 (z-w) (by simp [zv_sub])
    exact ne (sub_eq_zero.mp e)
  have meas (z) : MeasurableSet (g z) :=
    (hS.inter ((measurable_cube ..).preimage (measurable_id.sub_const _))).preimage
      (measurable_id.add_const _)
  calc
    _ ≤ ∑' z, volume (f z) := (measure_mono cover).trans (measure_iUnion_le _)
    _ = ∑' z, volume (g z) := tsum_congr fun z => (measure_preimage_add_right ..).symm
    _ = volume (⋃ z, g z) := (measure_iUnion disj meas).symm
    _ ≤ volume (cube (n := n) 0 1) := measure_mono (Set.iUnion_subset fun z x hx => by
      have h' : (x + zv z) - zv z ∈ cube 0 1 := hx.2
      simpa using h')
    _ = 1 := by simp [volume_cube]
end

def box (g : GL n ℝ) (a b : ℝ) := (g.val *ᵥ ·) ⁻¹' cube a b

theorem measurable_box (g : GL n ℝ) (a b : ℝ) : MeasurableSet (box g a b) :=
  (measurable_cube ..).preimage (by fun_prop)

theorem volume_box (g : GL n ℝ) {a b : ℝ} (h : a ≤ b) :
    volume (box g a b) = ENNReal.ofReal ((b-a)^Fintype.card n / |g.val.det|) := by
  change volume ((toLin' g.val) ⁻¹' cube a b) = _
  rw [← Measure.map_apply _ (measurable_cube ..),
    Real.map_matrix_volume_pi_eq_smul_volume_pi (GeneralLinearGroup.det_ne_zero g),
    Measure.smul_apply, volume_cube, smul_eq_mul, div_eq_mul_inv,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr h) _), ENNReal.ofReal_pow (sub_nonneg.mpr h),
    abs_inv, mul_comm]
  fun_prop

/-- Form represented by a frame. -/
def gram (g : GL n ℝ) : SPD n := (1 : SPD n).pull g

theorem eval_gram (g : GL n ℝ) (x : n → ℝ) :
    (gram g).eval x = (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ x) := by simp [gram, eval_pull, eval_one]

theorem mat_gram (g : GL n ℝ) : (gram g).mat = g.valᵀ * g.val := by simp [gram, mat_pull, mat_one]

theorem det_gram (g : GL n ℝ) : (gram g).mat.det = g.val.det^2 := by
  simp [mat_gram, det_mul, sq]

theorem pull_gram (g k : GL n ℝ) : (gram g).pull k = gram (g*k) := pull_pull ..

theorem inv_gram (g : GL n ℝ) : (gram g)⁻¹ = gram (star g⁻¹) := by
  rw [gram, inv_pull, gram, show (1 : SPD n)⁻¹ = 1 from gl_injective (by simp [gl_inv, gl_one])]

theorem minkowski [Nonempty n] (p : SPD n) :
    (minSq p / Fintype.card n) ^ Fintype.card n ≤ p.mat.det := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  let c : ℝ := Fintype.card n
  have cp : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let t := √(minSq (gram g) / c)
  have tp : 0 < t := Real.sqrt_pos.2 (div_pos (minSq_pos _) cp)
  have e : t^2 = minSq (gram g) / c := Real.sq_sqrt (div_pos (minSq_pos _) cp).le
  have v : volume (box g 0 t) ≤ 1 := by
    apply volume_le_of_pack (measurable_box ..)
    intro x hx y hy z h
    by_contra ne
    have lower := minSq_le (gram g) ne
    rw [← h, eval_gram, mulVec_sub] at lower
    apply lower.not_gt
    calc
      _ < ∑ _ : n, t^2 := by
        unfold dotProduct
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        have X := mem_cube.mp hx i
        have Y := mem_cube.mp hy i
        rw [Pi.sub_apply, ← sq, sq_lt_sq, abs_of_pos tp, abs_lt]
        constructor <;> linarith
      _ = _ := by
        simp [e]; exact mul_div_cancel₀ _ cp.ne'
  rw [volume_box g tp.le, sub_zero, ENNReal.ofReal_le_one,
    div_le_one (abs_pos.mpr (GeneralLinearGroup.det_ne_zero _))] at v
  change (minSq (gram g) / c)^_ ≤ _
  rw [← e, pow_right_comm, det_gram, ← sq_abs g.val.det]
  exact pow_le_pow_left₀ (pow_nonneg tp.le _) v _

theorem minSq_mul_dual [Nonempty n] (p : SPD n) :
    minSq p * minSq p⁻¹ ≤ (Fintype.card n : ℝ)^2 := by
  have c : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := mul_le_mul (minkowski p) (minkowski p⁻¹)
    (pow_nonneg (div_nonneg (minSq_pos _).le c.le) _) p.det_pos.le
  rw [← mul_pow, div_mul_div_comm, ← sq, mat_inv, det_nonsing_inv,
    Ring.inverse_eq_inv, mul_inv_cancel₀ p.det_pos.ne'] at h
  rw [← div_le_one (by positivity)]
  by_contra! gt
  exact (one_lt_pow₀ gt (Fintype.card_pos (α := n)).ne').not_ge h

def ballPts (g : GL n ℝ) (R : ℝ) : Set (n → ℤ) :=
  {z | ‖g.val *ᵥ zv z‖ ≤ R}

theorem finite_ballPts (g : GL n ℝ) (R : ℝ) : (ballPts g R).Finite := by
  refine (finite_z_sublevel (gram g) (Fintype.card n * R^2)).subset ?_
  intro z hz
  change (_ : ℝ) ≤ _
  rw [eval_gram]
  exact (dot_le_sup_sq _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (Nat.cast_nonneg _))

open Filter in
theorem card_ballPts (g : GL n ℝ) : ∀ᶠ R in atTop,
    (Nat.card (ballPts g R) : ℝ) ≤ (4*R)^Fintype.card n / |g.val.det| := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : n → ℝ) 1).bddAbove_image
    (show ContinuousOn (fun x => ‖g.val *ᵥ x‖) _ by fun_prop)
  filter_upwards [eventually_gt_atTop K, eventually_ge_atTop 0] with R hR hR0
  let := (finite_ballPts g R).fintype
  let f (z : ballPts g R) := (· - zv z.val) ⁻¹' cube 0 1
  have m z : MeasurableSet (f z) := (measurable_cube ..).preimage (by fun_prop)
  have v z : volume (f z) = 1 := by
    unfold f
    simp [sub_eq_add_neg, measure_preimage_add_right, volume_cube]
  have d : Pairwise (Function.onFun Disjoint f) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    exact ne (Subtype.ext (((mem_unit x z.val).mp hz).symm.trans ((mem_unit x w.val).mp hw)))
  have sub : (⋃ z, f z) ⊆ box g (-(2*R)) (2*R) := by
    apply Set.iUnion_subset
    intro z x hx
    have b : ‖g.val *ᵥ (x - zv z.val)‖ ≤ K := by
      apply hK
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h := mem_cube.mp hx i
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2.le
    have t : ‖g.val *ᵥ x‖ < 2*R := by
      rw [← sub_add_cancel x (zv z.val), mulVec_add, two_mul]
      exact (norm_add_le ..).trans_lt (add_lt_add_of_lt_of_le (b.trans_lt hR) z.property)
    apply mem_cube.mpr
    intro i
    have h := (norm_le_pi_norm _ i).trans_lt t
    rw [Real.norm_eq_abs, abs_lt] at h
    exact ⟨h.1.le, h.2⟩
  have bound := measure_mono (μ := volume) sub
  rw [measure_iUnion d m, tsum_fintype, volume_box g (by linarith),
    show 2*R - -(2*R) = 4*R by ring] at bound
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  simpa [v, Nat.card_eq_fintype_card] using bound

end Conjectures.Bsd.ShaAvBridgeV1.RC.Frames


/-! ## Source: OAI.NumberTheory.RankCircuits.Frames.Split -/

/-!
# A balanced-rank splitting lemma (toward quasi-polynomial frames)

Choose an integral basis nearly minimizing the determinant of the leading principal block
(Gram determinant of the first sublattice basis). Write the form in upper block coordinates
`(p,q,C)`. A rank-one exchange manipulation bounds
`minSq p⁻¹ * minSq q` away from zero. Via Minkowski, passing to either subproblem `p` or `q`
degrades a minimum bound (primal or dual) by at most a polynomial factor.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.Frames
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open SPD Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]


private theorem rank_det (p s : SPD n) (v t : n → ℝ) (k : ℝ)
    (h : ∀ x, s.eval x = p.eval (x + (v ⬝ᵥ x) • t) + (v ⬝ᵥ x)^2 * k) :
    s.mat.det = p.mat.det * ((1 + v ⬝ᵥ t)^2 + p⁻¹.eval v * k) := by
  let a := p.mat *ᵥ t
  let b := p.mat⁻¹ *ᵥ v
  let c := a + (p.eval t + k) • v
  let X : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![t i, b i]
  let Y : Matrix (Fin 2) n ℝ := Matrix.of ![v,c]
  have h0 (i) : (p.mat * X) i 0 = a i := rfl
  have h1 (i) : (p.mat * X) i 1 = v i := by
    change (p.mat *ᵥ p.mat⁻¹ *ᵥ v) i = _
    rw [mulVec_mulVec, mat_mul_inv, one_mulVec]
  have e : s.mat = p.mat * (1 + X * Y) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    ext i j
    rw [entry_eq_eval, h, h, h, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, h0, h1]
    change _ = p.mat i j + (a i * v j + v i * c j)
    simp [eval_add, eval_smul, c, a, dotProduct_add, add_dotProduct, mulVec_smul]
    ring
  rw [e, det_mul, det_one_add_mul_comm]
  congr 1
  rw [det_fin_two]
  simp only [Matrix.add_apply]
  change (1 + v ⬝ᵥ t)*(1 + c ⬝ᵥ b) - (0 + v ⬝ᵥ b)*(0 + c ⬝ᵥ t)
    = (1 + v ⬝ᵥ t)^2 + (v ⬝ᵥ b)*k
  have ab : a ⬝ᵥ b = v ⬝ᵥ t := by
    unfold a b
    rw [dotProduct_comm, dot_swap p, mulVec_mulVec, mat_mul_inv, one_mulVec, dotProduct_comm]
  have at' : a ⬝ᵥ t = p.eval t := dotProduct_comm ..
  simp only [c, add_dotProduct, smul_dotProduct, smul_eq_mul, ab, at']
  ring

omit [DecidableEq n] in
private theorem rank_mulVec {m : Type*} (u : m → ℝ) (v x : n → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec]
  ext
  exact mul_comm ..

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem exchange_det (p : SPD n) (q : SPD m) (C U : Matrix n m ℝ)
    (v : n → ℝ) (y : m → ℝ) :
    ((p.upper q C).pull (upperGL U * lowerGL (vecMulVec y v))).first.mat.det =
      p.mat.det * ((1 + v ⬝ᵥ ((C+U) *ᵥ y))^2 + p⁻¹.eval v * q.eval y) := by
  apply rank_det
  intro x
  rw [eval_first, ← pull_pull, pull_upper_upper, eval_pull]
  simp [val_lowerGL, fromBlocks_mulVec, Function.comp_def, rank_mulVec, eval_upper,
    show (fun _ : m => (0:ℝ)) = 0 from rfl, mulVec_smul, eval_smul]

def SmallFirst (E : SPD (n ⊕ m)) : Prop :=
  ∀ g : GL (n ⊕ m) ℤ, E.first.mat.det ≤ 2 * (E.pull (zg g)).first.mat.det

variable [Nonempty n]

theorem exists_smallFirst (E : SPD (n ⊕ m)) :
    ∃ g : GL (n ⊕ m) ℤ, SmallFirst (E.pull (zg g)) := by
  let f := fun g : GL (n ⊕ m) ℤ => (E.pull (zg g)).first.mat.det
  let b := (minSq E / Fintype.card n) ^ Fintype.card n
  have cp : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have pos := div_pos (minSq_pos E) cp
  have bound (g) : b ≤ f g := by
    apply le_trans _ (minkowski _)
    refine pow_le_pow_left₀ pos.le (div_le_div_of_nonneg_right ?_ cp.le) _
    exact le_trans (minSq_pull_zg E g).symm.le (minSq_le_first _)
  have infpos : 0 < ⨅ g, f g := (pow_pos pos _).trans_le (le_ciInf bound)
  obtain ⟨g,h⟩ := exists_lt_of_ciInf_lt (show (⨅ g, f g) < 2 * ⨅ g, f g by linarith)
  refine ⟨g, fun k => h.le.trans ?_⟩
  rw [pull_pull, ← map_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ciInf_le (f := f) ⟨b, Set.forall_mem_range.mpr bound⟩ _

variable [Nonempty m]

theorem exchange (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) : 1 ≤ 4 * (minSq p⁻¹ * minSq q) := by
  obtain ⟨v,⟨u,hu⟩,hv⟩ := exists_prim_min p⁻¹
  obtain ⟨y,⟨w,hw⟩,hy⟩ := exists_prim_min q
  let x := 1 + zv v ⬝ᵥ (C *ᵥ zv y)
  let U := vecMulVec ((-round x) • u) w
  have k := h (upperGL U * lowerGL (vecMulVec y v))
  rw [first_upper, map_mul, zg_upperGL, zg_lowerGL, zm_vecMulVec y v,
    exchange_det, hv, hy] at k
  have e : 1 + zv v ⬝ᵥ ((C + zm U) *ᵥ zv y) = x - round x := by
    unfold U
    rw [add_mulVec, dotProduct_add, zm_vecMulVec, rank_mulVec, dot_zv,
      dotProduct_comm w y, hw, Int.cast_one, one_smul, zv_zsmul, dotProduct_smul,
      dot_zv, hu, Int.cast_one, smul_eq_mul, mul_one, Int.cast_neg]
    simp [x, sub_eq_add_neg, add_assoc]
  rw [e, mul_left_comm] at k
  have k' := (le_of_mul_le_mul_left (le_trans (mul_one _).le k) p.det_pos)
  have sq : (x - round x)^2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) _
  linarith

theorem minSq_upper_bounds (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) :
    minSq (p.upper q C) ≤ minSq p ∧
    minSq ((p.upper q C)⁻¹) ≤ minSq q⁻¹ ∧
    minSq (p.upper q C) ≤ 4 * (Fintype.card n : ℝ)^2 * minSq q ∧
    minSq ((p.upper q C)⁻¹) ≤ 4 * (Fintype.card m : ℝ)^2 * minSq p⁻¹ := by
  have e := minSq_le_first (p.upper q C)
  have f := minSq_le_second ((p.upper q C)⁻¹)
  rw [first_upper] at e
  rw [second_upper_inv] at f
  refine ⟨e, f, e.trans ?_, f.trans ?_⟩
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos p).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual p) (minSq_pos q).le
    linear_combination a + 4*b
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos q⁻¹).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual q) (minSq_pos p⁻¹).le
    linear_combination a + 4*b

end Conjectures.Bsd.ShaAvBridgeV1.RC.Frames


/-! ## Source: OAI.NumberTheory.RankCircuits.Frames.Basis -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.Frames
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open SPD Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

theorem trace_gram (g : GL n ℝ) : (gram g).mat.trace = ‖g.val‖^2 := by
  rw [mat_gram, trace_mul_comm, frob_sq_trace]

theorem trace_inv_gram (g : GL n ℝ) : (gram g)⁻¹.mat.trace = ‖g⁻¹.val‖^2 := by
  rw [inv_gram, trace_gram, val_star, frobenius_norm_transpose]

theorem trace_pull_le (p : SPD n) (h : GL n ℝ) :
    (p.pull h).mat.trace ≤ p.mat.trace * ‖h.val‖^2 := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  rw [pull_gram, trace_gram, trace_gram, Units.val_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul ..) _

omit [DecidableEq n] in
theorem trace_nonneg (p : SPD n) : 0 ≤ p.mat.trace :=
  p.posDef.posSemidef.trace_nonneg

private def Good (n : Type*) [Fintype n] [DecidableEq n] (B : ℝ) : Prop :=
  ∀ E : SPD n, ∃ k, minSq E⁻¹ * (E.pull (zg k)).mat.trace ≤ B ∧
    minSq E * (E.pull (zg k))⁻¹.mat.trace ≤ B

theorem frob_sq_le_of_entry (A : Matrix n n ℝ) (h : ∀ i j, |A i j| ≤ 1) :
    ‖A‖^2 ≤ (Fintype.card n : ℝ)^2 := by
  rw [frob_sq]
  calc
    _ ≤ ∑ _ : n, ∑ _ : n, (1:ℝ)^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
    _ = _ := by simp [sq]

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem upper_bounds {D : ℝ} (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (p : SPD n) (q : SPD m) (C : Matrix n m ℝ) (hC : ∀ i j, |C i j| ≤ 1) :
    (p.upper q C).mat.trace ≤ (p.mat.trace + q.mat.trace) * D^2 ∧
    (p.upper q C)⁻¹.mat.trace ≤ (p⁻¹.mat.trace + q⁻¹.mat.trace) * D^2 := by
  have f (C : Matrix n m ℝ) (h : ∀ i j, |C i j| ≤ 1) : ‖(upperGL C).val‖^2 ≤ D^2 := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _)
    rw [val_upperGL]
    apply frob_sq_le_of_entry
    rintro (i|i) (j|j) <;> simp [h, Matrix.one_apply] <;> split <;> simp
  have t (p : SPD n) (q : SPD m) : p.mat.trace + q.mat.trace = (p.block q).mat.trace := by
    simp [mat_block, trace]
  rw [upper, inv_pull, inv_block, inv_upperGL, t, t]
  constructor
  · exact (trace_pull_le ..).trans (mul_le_mul_of_nonneg_left (f C hC) (trace_nonneg _))
  · apply (trace_pull_le ..).trans
    apply mul_le_mul_of_nonneg_left _ (trace_nonneg _)
    rw [val_star, frobenius_norm_transpose]
    exact f _ (by simpa)

private theorem combine {D B x r s u v t : ℝ} (hx : 0 ≤ x)
    (ha : x ≤ 4 * D^2 * r) (hb : x ≤ 4 * D^2 * s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : r*u ≤ B) (k : s*v ≤ B)
    (ht : t ≤ (u+v)*D^2) :
    x*t ≤ (8 * D^4)*B := by
  have a := mul_le_mul_of_nonneg_right ha hu
  have b := mul_le_mul_of_nonneg_right hb hv
  have c := add_le_add h k
  calc
    _ ≤ x*((u+v)*D^2) := mul_le_mul_of_nonneg_left ht hx
    _ ≤ _ := by
      have d := mul_le_mul_of_nonneg_right (add_le_add a b) (sq_nonneg D)
      have e := mul_le_mul_of_nonneg_right c (show 0 ≤ D^4 by positivity)
      linear_combination d + 4*e

variable [Nonempty n] [Nonempty m]

private theorem good_sum {D B : ℝ} (h1 : 1 ≤ D) (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (hn : Good n B) (hm : Good m B) :
    Good (n ⊕ m) ((8 * D^4)*B) := by
  intro E
  obtain ⟨l,hl⟩ := exists_smallFirst E
  obtain ⟨p,q,C,he⟩ := exists_upper (E.pull (zg l))
  rw [he] at hl
  obtain ⟨hpa,hqa,hqb,hpb⟩ := minSq_upper_bounds p q C hl
  obtain ⟨a,ap,ap'⟩ := hn p
  obtain ⟨b,bq,bq'⟩ := hm q
  let F := (zg a)⁻¹.val * C * (zg b).val
  let Z := Matrix.of fun i j => -round (F i j)
  have small (i) (j) : |(F+zm Z) i j| ≤ 1 := by
    simp [Z, ← sub_eq_add_neg]
    exact (abs_sub_round _).trans (by norm_num)
  obtain ⟨t,u⟩ := upper_bounds hD (p.pull (zg a)) (q.pull (zg b)) _ small
  refine ⟨l * glBlock a b * upperGL Z, ?_⟩
  rw [← minSq_inv_pull_zg E l, ← minSq_pull_zg E l, map_mul, map_mul, ← pull_pull, ← pull_pull,
    he, zg_glBlock, zg_upperGL, pull_upper_block, pull_upper_upper]
  rw [Fintype.card_sum, Nat.cast_add] at hD
  have dn := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD
  have dm := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  have one : 1 ≤ 4 * D^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h1)
  constructor
  · refine combine (minSq_pos _).le (hpb.trans ?_) (hqa.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap bq t
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr
    · exact le_mul_of_one_le_left (minSq_pos _).le one
  · refine combine (minSq_pos _).le (hpa.trans ?_) (hqb.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap' bq' u
    · exact le_mul_of_one_le_left (minSq_pos _).le one
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr

omit [Nonempty n] [Nonempty m] [DecidableEq n] [DecidableEq m] in
theorem trace_relabel (p : SPD n) (e : n ≃ m) :
    (p.relabel e).mat.trace = p.mat.trace := by
  simp only [trace, diag_apply, mat_relabel, submatrix_apply]
  rw [← e.sum_comp]; simp

private theorem good_equiv (e : n ≃ m) {B : ℝ} (h : Good m B) : Good n B := by
  intro p
  obtain ⟨k,hk⟩ := h (p.relabel e)
  obtain ⟨j,rfl⟩ := (glReindex e).surjective k
  use j
  simpa only [zg_glReindex, ← relabel_pull, inv_relabel, minSq_relabel, trace_relabel] using hk

omit [Nonempty n] in
private theorem good_unique [Unique n] {B : ℝ} (hb : 1 ≤ B) : Good n B := by
  have bound (p : SPD n) : minSq p⁻¹ * p.mat.trace ≤ B := by
    have k := minSq_le p⁻¹ (x := 1) one_ne_zero
    have e : p⁻¹.mat default default * p.mat default default = 1 := by
      have h : p⁻¹.mat * p.mat = 1 := p.inv_mul_mat
      simpa [Matrix.mul_apply] using congr($h default default)
    calc
      _ ≤ p⁻¹.eval (zv 1) * p.mat.trace := mul_le_mul_of_nonneg_right k (trace_nonneg _)
      _ = 1 := by simpa [trace, eval, dotProduct, mulVec, zv] using e
      _ ≤ _ := hb
  intro p
  use 1
  rw [map_one, pull_one]
  exact ⟨bound p, by simpa using bound p⁻¹⟩

private theorem good_fin (D : ℝ) (hd : 1 ≤ D) (k N : ℕ) (hN : 0 < N)
    (hk : N ≤ 2^k) (hD : (N : ℝ) ≤ D) :
    Good (Fin N) ((8 * D^4)^k) := by
  induction k generalizing N with
  | zero =>
    have e : N = 1 := by rw [pow_zero] at hk; omega
    subst N
    exact good_unique (by simp)
  | succ k ih =>
    by_cases e : N = 1
    · subst N
      exact good_unique (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd)))
    let a := N / 2
    let b := (N+1) / 2
    have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    have : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
    have : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
    have size : Fintype.card (Fin a ⊕ Fin b) = N := by simp; omega
    rw [pow_succ] at hk
    apply good_equiv (Fintype.equivFinOfCardEq size).symm
    rw [pow_succ']
    exact good_sum hd (by rw [size]; exact hD)
      (ih a (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))
      (ih b (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))

def basisFactor (d : ℕ) : ℝ := (8 * (d:ℝ)^4)^Nat.clog 2 d

theorem one_le_basisFactor {d : ℕ} (hd : 0 < d) : 1 ≤ basisFactor d :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by exact_mod_cast hd)))

theorem basis_spd (p : SPD n) :
    ∃ k, minSq p⁻¹ * (p.pull (zg k)).mat.trace ≤ basisFactor (Fintype.card n) ∧
         minSq p * (p.pull (zg k))⁻¹.mat.trace ≤ basisFactor (Fintype.card n) := by
  have c : 0 < Fintype.card n := Fintype.card_pos
  exact good_equiv (Fintype.equivFin n)
    (good_fin _ (by exact_mod_cast c) _ _ c (Nat.le_pow_clog (by decide) _) le_rfl) p

/-- A unimodular basis change making the sum of squared lengths of the basis vectors
times the squared dual minimum at most `basisFactor n`, and likewise with roles reversed. -/
theorem basis (g : GL n ℝ) :
    ∃ k : GL n ℤ,
      minSq (gram (star g⁻¹)) * ‖(g * zg k).val‖^2 ≤ basisFactor (Fintype.card n) ∧
      minSq (gram g) * ‖(g * zg k)⁻¹.val‖^2 ≤ basisFactor (Fintype.card n) := by
  obtain ⟨k,h,h'⟩ := basis_spd (gram g)
  rw [pull_gram, inv_gram, trace_gram] at h
  rw [pull_gram, trace_inv_gram] at h'
  exact ⟨k,h,h'⟩

end Conjectures.Bsd.ShaAvBridgeV1.RC.Frames

