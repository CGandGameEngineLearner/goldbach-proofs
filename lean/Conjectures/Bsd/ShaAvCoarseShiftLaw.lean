import Conjectures.Bsd.ShaAvCoarseShiftLaw.M04MetricProof

/-!
Proof of Conjectures.Bsd.ShaAvCoarseShiftLaw :
  Conjectures.Bsd.ShaAvCoarseV1.Block2ShiftLaw (i.e. SAV.ShiftLaw).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Line/ShiftAlgebra.lean
  OAI/NumberTheory/ShaAV/Line/ShiftMetric.lean
  OAI/NumberTheory/ShaAV/Line/Separate.lean
  OAI/NumberTheory/ShaAV/Line/ShiftProof.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseShiftLaw

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open PVX AVX Module

/-! ## Recurrence for translating sections (Line.ShiftAlgebra) -/

namespace ShiftAlg

variable {G : Type*} [CommGroup G]

def ratio (m : ℕ) (x y t u : G) : G :=
  x ^ (m + 1) * y ^ (m * (m + 1)) / (t ^ m * u)

@[simp] lemma ratio_zero (x y t : G) : ratio 0 x y t x = 1 := by simp [ratio]

lemma ratio_one (x y t u : G) : ratio 1 x y t u = x ^ 2 * y ^ 2 / (t * u) := by
  simp [ratio]

lemma ratio_step (m : ℕ) (x y t u v w : G) :
    ratio (m + 2) x y t w =
    ratio (m + 1) x y t v ^ 2 / ratio m x y t u * (v ^ 2 * y ^ 2 / (u * w)) := by
  apply Additive.ofMul.injective
  simp only [ratio, ofMul_div, ofMul_mul, ofMul_pow]
  module

end ShiftAlg

/-! ## Splitting a function into pure tensors (Line.Separate) -/

private lemma dual_mem_of_values {K X Y : Type*} [Field K]
    (V : Submodule K (X → K)) (W : Submodule K (Y → K))
    [Module.Finite K V]
    (f : Y → V)
    (h : ∀ x, (fun y => (f y).1 x) ∈ W)
    (φ : Dual K V) :
    (fun y => φ (f y)) ∈ W := by
  let ev (x : X) : V →ₗ[K] K := (LinearMap.proj x).comp V.subtype
  have hs : Submodule.span K (Set.range ev) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    by_contra! h'
    exact hz <| Subtype.ext <| funext fun x => h' (ev x) ⟨x, rfl⟩
  let fA : (V →ₗ[K] K) →ₗ[K] (Y → K) :=
    { toFun := fun ψ y => ψ (f y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hi : ⊤ ≤ W.comap fA := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact h x
  exact hi (show φ ∈ (⊤ : Submodule K (V →ₗ[K] K)) from Submodule.mem_top)

private lemma mem_span_mul_separate {K X Y : Type*} [Field K]
    (V : Submodule K (X → K)) (W : Submodule K (Y → K))
    [Module.Finite K V]
    (f : X × Y → K)
    (hf : ∀ y, (fun x => f (x, y)) ∈ V)
    (hg : ∀ x, (fun y => f (x, y)) ∈ W) :
    f ∈ Submodule.span K {p | ∃ s ∈ V, ∃ t ∈ W,
      p = fun z : X × Y => s z.1 * t z.2} := by
  let g : Y → V := fun y => ⟨fun x => f (x, y), hf y⟩
  let b := Module.finBasis K V
  have e : f = ∑ i, fun z => (b.coord i) (g z.2) * (b i).1 z.1 := by
    funext ⟨x, y⟩
    have := congrArg (fun a : V => a.1 x) (b.sum_repr (g y))
    simpa only [Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Module.Basis.coord_apply] using this.symm
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨(b i).1, (b i).2, _, dual_mem_of_values V W g hg (b.coord i), funext fun _ => mul_comm _ _⟩

/-! ## Shift metric and line-bundle proofs (Line.ShiftMetric & Line.ShiftProof) -/

namespace ShiftImpl

open ShiftAlg

private lemma weight_laws (X : AV) [X.Standard] [X.Algebraic] (w : World) :
    X.MetricLaws w (X.slack.toFun w) (X.weight w) :=
  Classical.epsilon_spec (Classical.epsilon_spec (MetricBuild.metricKit_uncond.exists_laws X) w)

private lemma shift_ne_zero (X : AV) [X.Standard] (m : ℕ) (x y : X.pts) :
    X.shift m x y ≠ 0 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [AV.shift]
  | one => simp [AV.shift, para_ne_zero X]
  | more m h h' =>
    change X.shift (m + 1) x y ^ 2 / X.shift m x y * X.para (x - (m + 1) • y) y ≠ 0
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ h') h) (para_ne_zero X _ _)

private lemma shift_act (X : AV) [X.Standard] {g : AutC} (hg : X.Stable g)
    (m : ℕ) (x y : X.pts) :
    X.shift m (X.toPV.act g x) (X.toPV.act g y) = g (X.shift m x y) := by
  induction m using Nat.twoStepInduction with
  | zero => change (1 : ℂ) = g 1; exact (map_one g).symm
  | one =>
    change X.para (X.toPV.act g x) (X.toPV.act g y) = g (X.para x y)
    exact para_act X hg x y
  | more m h h' =>
    change X.shift (m + 1) (X.toPV.act g x) (X.toPV.act g y) ^ 2 /
        X.shift m (X.toPV.act g x) (X.toPV.act g y) *
        X.para (X.toPV.act g x - (m + 1) • X.toPV.act g y) (X.toPV.act g y) =
      g (X.shift (m + 1) x y ^ 2 / X.shift m x y * X.para (x - (m + 1) • y) y)
    rw [h', h, ← stable_act_nsmul X hg, ← stable_act_sub X hg, para_act X hg,
      map_mul, map_div₀, map_pow]

private def invWt (X : AV) [X.Standard] [X.Algebraic] (w : World) (x : X.pts) : ℝˣ :=
  (Units.mk0 (X.weight w x) ((weight_laws X w).pos x).ne')⁻¹

private lemma invWt_val (X : AV) [X.Standard] [X.Algebraic] (w : World) (x : X.pts) :
    (invWt X w x : ℝ) = (X.weight w x)⁻¹ := by simp [invWt]

private lemma para_norm (X : AV) [X.Standard] [X.Algebraic] (w : World) (x y : X.pts) :
    w.v (X.para x y) =
      ↑(invWt X w x ^ 2 * invWt X w y ^ 2 / (invWt X w (x + y) * invWt X w (x - y))) := by
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, invWt_val]
  have hp := (weight_laws X w).para x y
  have h1 := ((weight_laws X w).pos x).ne'
  have h2 := ((weight_laws X w).pos y).ne'
  have h3 := ((weight_laws X w).pos (x + y)).ne'
  have h4 := ((weight_laws X w).pos (x - y)).ne'
  field_simp at hp ⊢
  linarith

private lemma shift_norm (X : AV) [X.Standard] [X.Algebraic] (w : World)
    (m : ℕ) (x y : X.pts) :
    w.v (X.shift m x y) =
      ↑(ratio m (invWt X w x) (invWt X w y) (invWt X w (x + y)) (invWt X w (x - m • y))) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [AV.shift]
  | one =>
    change w.v (X.para x y) = _
    rw [one_smul, ratio_one, para_norm]
  | more m h h' =>
    have he : x - (m + 1) • y + y = x - m • y := by rw [succ_nsmul]; abel
    have hd : x - (m + 1) • y - y = x - (m + 2) • y := by rw [sub_sub, ← succ_nsmul]
    change w.v (X.shift (m + 1) x y ^ 2 / X.shift m x y * X.para (x - (m + 1) • y) y) = _
    rw [map_mul, map_div₀, map_pow, h, h', para_norm, he, hd,
      ratio_step m _ _ _ (invWt X w (x - m • y)) (invWt X w (x - (m + 1) • y))]
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]

private lemma weight_shift (X : AV) [X.Standard] [X.Algebraic] (w : World)
    (m : ℕ) (x y : X.pts) :
    w.v (X.shift m x y) * X.weight w x ^ (m + 1) * X.weight w y ^ (m * (m + 1)) =
      X.weight w (x + y) ^ m * X.weight w (x - m • y) := by
  rw [shift_norm]
  simp only [ratio, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val,
    invWt_val, inv_pow]
  have h1 := pow_ne_zero (m + 1) ((weight_laws X w).pos x).ne'
  have h2 := pow_ne_zero (m * (m + 1)) ((weight_laws X w).pos y).ne'
  have h3 := pow_ne_zero m ((weight_laws X w).pos (x + y)).ne'
  have h4 := ((weight_laws X w).pos (x - m • y)).ne'
  field_simp

private lemma shift_unit (X : AV) [X.Standard] {Z : PV} {x y : Z.pts → X.pts}
    (hx : Z.Reg X.toPV x) (hy : Z.Reg X.toPV y) (m : ℕ) :
    let H := fun f => pull Z X.toPV f (hyper X.toPV)
    Line.Unit (ratio m (H x) (H y) (H (x + y)) (H (x - m • y)))
      (fun z => X.shift m (x z) (y z)) := by
  intro H
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [zero_smul, sub_zero, ratio_zero, AV.shift]
    exact Line.Unit.one Z
  | one =>
    simp only [one_smul, ratio_one, AV.shift]
    have h := Line.Unit.comp (para_unit X) (reg_pair hx hy)
    rw [pull_paraLine X hx hy] at h
    exact h
  | more m h h' =>
    have hw := reg_sub hx (reg_nsmul hy (m + 1))
    have ht := Line.Unit.comp (para_unit X) (reg_pair hw hy)
    rw [pull_paraLine X hw hy,
      show x - (m + 1) • y + y = x - m • y by rw [succ_nsmul]; abel,
      show x - (m + 1) • y - y = x - (m + 2) • y by rw [sub_sub, ← succ_nsmul]] at ht
    rw [ratio_step m _ _ _ (H (x - m • y)) (H (x - (m + 1) • y))]
    change Line.Unit _ (fun z => X.shift (m + 1) (x z) (y z) ^ 2 / X.shift m (x z) (y z) *
      X.para (x z - (m + 1) • y z) (y z))
    exact ((h'.pow 2).div h).mul ht

private lemma shift_mem (X : AV) [X.Standard] {Z : PV} {x y : Z.pts → X.pts}
    {m : ℕ} {f h : X.pts → ℂ}
    (hf : f ∈ X.toPV.forms m) (hh : h ∈ X.toPV.forms 1)
    (hx : Z.Reg X.toPV x) (hy : Z.Reg X.toPV y) :
    (fun z => X.shift m (x z) (y z) * f (x z + y z) * h (x z - m • y z)) ∈
      Line.Γ (pull Z X.toPV x (hyper X.toPV) ^ (m + 1) *
              pull Z X.toPV y (hyper X.toPV) ^ (m * (m + 1))) := by
  have hf' := Line.comp_mem (forms_le_Γ X.toPV m hf) (reg_add hx hy)
  have hh' := Line.comp_mem (forms_le_Γ X.toPV 1 hh) (reg_sub hx (reg_nsmul hy m))
  rw [map_pow] at hf'
  rw [pow_one] at hh'
  have hs := shift_unit X hx hy m
  dsimp only [ratio] at hs
  simp_rw [mul_assoc]
  exact hs.map (Line.mul_mem hf' hh')

private lemma shift_left (X : AV) [X.Standard] {m : ℕ} {f h : X.pts → ℂ}
    (hf : f ∈ X.toPV.forms m) (hh : h ∈ X.toPV.forms 1) (y : X.pts) :
    (fun x => X.shift m x y * f (x + y) * h (x - m • y)) ∈ X.toPV.forms (m + 1) := by
  simpa only [pull_id, pull_const, one_pow, mul_one, full_Γ_eq (AV.Standard.full (X := X)), id_eq] using
    shift_mem X hf hh (reg_id X.toPV) (reg_const X.toPV X.toPV y)

private lemma shift_right (X : AV) [X.Standard] {m : ℕ} {f h : X.pts → ℂ}
    (hf : f ∈ X.toPV.forms m) (hh : h ∈ X.toPV.forms 1) (x : X.pts) :
    (fun y => X.shift m x y * f (x + y) * h (x - m • y)) ∈ X.toPV.forms (m * (m + 1)) := by
  simpa only [pull_id, pull_const, one_pow, one_mul, full_Γ_eq (AV.Standard.full (X := X)), id_eq] using
    shift_mem X hf hh (reg_const X.toPV X.toPV x) (reg_id X.toPV)

end ShiftImpl

end Conjectures.Bsd.ShaAvCoarseShiftLaw

theorem Conjectures.Bsd.ShaAvCoarseShiftLaw : (Conjectures.Bsd.ShaAvCoarseV1.Block2ShiftLaw) :=
  { ne := fun X _ => Conjectures.Bsd.ShaAvCoarseShiftLaw.ShiftImpl.shift_ne_zero X
    equivariant := fun X _ _ hg => Conjectures.Bsd.ShaAvCoarseShiftLaw.ShiftImpl.shift_act X hg
    isometry := fun X _ _ => Conjectures.Bsd.ShaAvCoarseShiftLaw.ShiftImpl.weight_shift X
    left := fun X _ _ _ _ => Conjectures.Bsd.ShaAvCoarseShiftLaw.ShiftImpl.shift_left X
    right := fun X _ _ _ _ => Conjectures.Bsd.ShaAvCoarseShiftLaw.ShiftImpl.shift_right X
    split := fun X _ _ _ _ hf hh =>
      Conjectures.Bsd.ShaAvCoarseShiftLaw.mem_span_mul_separate _ _ _
        (Conjectures.Bsd.ShaAvCoarseShiftLaw.ShiftImpl.shift_left X hf hh)
        (Conjectures.Bsd.ShaAvCoarseShiftLaw.ShiftImpl.shift_right X hf hh) }
