import Conjectures.Bsd.ShaAvJetsComplete.M09d2OpDiv

/-!
Integrality, height, inversion, and `OK` proof for `Conjectures.Bsd.ShaAvArenaV2.Gauge`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Gauge/{Basic,Proof}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical Polynomial Finset

namespace GaugeExt

section Finite

variable {K : Type} [Field K]

def inv (h : K) (J : ℕ) : Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j => (-1 : K) ^ (i.val - j.val) * (i.val.choose j.val : K) * h⁻¹ ^ j.val

lemma binomial_sum {J : ℕ} (i j : Fin J) :
    (∑ b : Fin J, (-1 : K) ^ (b.val - j.val) * (b.val.choose j.val : K) * (i.val.choose b.val : K)) =
      if i = j then 1 else 0 := by
  have t : (X : K[X]) ^ i.val =
      ∑ b : Fin J, (X + C (-1 : K)) ^ b.val * C (i.val.choose b.val : K) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun b => (X + C (-1 : K)) ^ b * C (i.val.choose b : K))]
    calc (X : K[X]) ^ i.val
        = ((X + C (-1 : K)) + 1) ^ i.val := by simp
      _ = ∑ b ∈ range (i.val + 1), (X + C (-1 : K)) ^ b * C (i.val.choose b : K) := by
          rw [add_pow]; simp
      _ = _ := by
          refine sum_subset (range_mono i.isLt) fun b _ hb => ?_
          rw [mem_range, not_lt] at hb
          simp [Nat.choose_eq_zero_of_lt hb]
  have h := congrArg (fun p : K[X] => p.coeff j.val) t.symm
  simpa only [finsetSum_coeff, coeff_mul_C, coeff_X_add_C_pow, coeff_X_pow,
    Fin.val_inj, eq_comm (a := j)] using h

lemma rows_mul_inv {x : K} (hx : x ≠ 0) (J : ℕ) :
    Gauge.rows x J 0 * inv x J = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc ∑ b : Fin J, Gauge.rows x J 0 i b * inv x J b j
      = (∑ b : Fin J, (-1 : K) ^ (b.val - j.val) * (b.val.choose j.val : K) *
          (i.val.choose b.val : K)) * (x ^ i.val * x⁻¹ ^ j.val) := by
        rw [sum_mul]
        refine sum_congr rfl fun b _ => ?_
        simp only [Gauge.rows, inv, Matrix.of_apply, zero_mul, add_zero]
        ring
    _ = if i = j then 1 else 0 := by
        rw [binomial_sum]
        split_ifs with h
        · subst h
          rw [← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]
        · rw [zero_mul]

lemma norm_choose (m i : ℕ) : ‖(m.choose i : ℂ)‖ ≤ Real.exp (m : ℝ) := by
  rw [Complex.norm_natCast]
  calc (m.choose i : ℝ)
      ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m i
    _ ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

lemma rows_bound [NumberField K] {x : K} (v : Arch K) (hx : ‖v x‖ ≤ Real.exp 1)
    (J r : ℕ) (i j : Fin J) :
    ‖v (Gauge.rows x J r i j)‖ ≤ Real.exp ((2 * (1 + (r : ℝ))) * (J : ℝ)) := by
  simp only [Gauge.rows, Matrix.of_apply, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
    (norm_choose ..) (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith [show (i.val : ℝ) < J by exact_mod_cast i.isLt]

lemma inv_bound [NumberField K] {x : K} {C : ℝ} (v : Arch K) (hc : 0 ≤ C)
    (hx : ‖v x⁻¹‖ ≤ Real.exp C) (J : ℕ) (i j : Fin J) :
    ‖v (inv x J i j)‖ ≤ Real.exp ((1 + C) * (J : ℝ)) := by
  simp only [inv, Matrix.of_apply, map_mul, map_pow, map_natCast, map_neg, map_one,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (mul_le_mul (norm_choose ..)
    (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hi : (i.val : ℝ) < J := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < J := by exact_mod_cast j.isLt
  linarith [mul_le_mul_of_nonneg_left hj.le hc]

end Finite

/-! ## Inverse block operator `Bmat`, `B`, `extra` -/

def Bmat {K : Type} [Field K] (J : Hy ℕ) (x : Hy K) : Op (HFin J) K Gate := by
  classical
  let s := (support (germEquiv ℕ J)).joint (support (germEquiv K x))
  let jv := (support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)).choose
  have hj : NSA.GermKit.g s jv = germEquiv ℕ J :=
    (support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)).choose_spec
  let xv := (support_le (d := germEquiv K x) (j := s) (Stage.le_joint_right ..)).choose
  have hM : (opObj (HFin J) K Gate).token =
      NSA.GermKit.g s (fun k => Matrix (Fin (jv k)) (Fin (jv k)) (MonoidAlgebra K Gate)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, HFin, Obj.token_ofToken, ← hj]; rfl
  let d := pay s (fun k => (inv (xv k) (jv k)).map (MonoidAlgebra.single (1 : Gate)))
  exact fromPayload _ d ((tok_pay ..).trans hM.symm)

def B {D : Script} (g : Gauge D) : D.Bop :=
  letI := D.field
  fun σ => Op.inflate g.port (Bmat g.J (std (g.h σ)))

def extra {D : Script} (g : Gauge D) (r : ℕ) : D.Bop :=
  letI := D.field; letI := D.idx
  fun σ => g.G r σ * B g σ

lemma h_unit {D : Script} (g : Gauge D) (σ : D.Br) (q : Nat.Primes)
    (v : letI := D.field; FinEmb D.K q) :
    letI := D.field; letI : Fact q.val.Prime := ⟨q.property⟩
    ‖v (g.h σ)‖ = 1 := by
  letI := D.field; letI := D.numberField
  exact g.unit q (v.comp (σ⁻¹ : D.Br))

lemma h_ne_zero {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; g.h σ ≠ 0 := by
  letI := D.field; letI := D.numberField
  intro he
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  letI : Fact q.val.Prime := ⟨q.property⟩
  have h := h_unit g σ q (Classical.arbitrary _)
  rw [he, map_zero, norm_zero] at h
  norm_num at h

lemma h_arch {D : Script} (g : Gauge D) (σ : D.Br)
    (v : letI := D.field; Arch D.K) :
    letI := D.field; ‖v (g.h σ)‖ ≤ Real.exp 1 := by
  letI := D.field; letI := D.numberField
  exact g.arch (v.comp (σ⁻¹ : D.Br))

lemma h_integral {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; IsIntegral ℤ (g.h σ) := by
  letI := D.field; letI := D.numberField
  exact Pl.integral_of_fin fun q v => (h_unit g σ q v).le

lemma h_integral_inv {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; IsIntegral ℤ (g.h σ)⁻¹ := by
  letI := D.field; letI := D.numberField
  exact Pl.integral_of_fin fun q v => by
    letI : Fact q.val.Prime := ⟨q.property⟩
    rw [map_inv₀, norm_inv, h_unit g σ q v, inv_one]

private lemma gmat_pay {K : Type} [Field K] (J : Hy ℕ) (x : K) (r : ℕ) :
    ∃ (j : Stage) (jv : Sample → ℕ),
      (HFin J).token = g j (fun k => Fin (jv k)) ∧
      payload (Gauge.Gmat J (std x) (std r)) =
        pay j (fun k => (Gauge.rows x (jv k) r).map (MonoidAlgebra.single (1 : Gate))) := by
  obtain ⟨j, jv, hj⟩ := g_surj ℕ (germEquiv ℕ J)
  have hJ : (HFin J).token = g j (fun k => Fin (jv k)) := by
    rw [HFin, Obj.token_ofToken, ← hj]; rfl
  let s := (support (germEquiv ℕ J)).joint ((support (germEquiv K (std x))).joint (support (germEquiv ℕ (std r))))
  let jv' := (support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)).choose
  have hj' : g s jv' = germEquiv ℕ J :=
    (support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)).choose_spec
  have hJ' : (HFin J).token = g s (fun k => Fin (jv' k)) := by
    rw [HFin, Obj.token_ofToken, ← hj']; rfl
  let xv' := (support_le (d := germEquiv K (std x)) (j := s)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose
  have hx' : g s xv' = germEquiv K (std x) :=
    (support_le (d := germEquiv K (std x)) (j := s)
      ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))).choose_spec
  let rv' := (support_le (d := germEquiv ℕ (std r)) (j := s)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose
  have hr' : g s rv' = germEquiv ℕ (std r) :=
    (support_le (d := germEquiv ℕ (std r)) (j := s)
      ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))).choose_spec
  refine ⟨s, jv', hJ', ?_⟩
  have hx_ev : ∀ᶠ k in base s, xv' k = x :=
    geq.mp (hx'.trans (show germEquiv K (std x) = g s (fun _ => x) from rfl))
  have hr_ev : ∀ᶠ k in base s, rv' k = r :=
    geq.mp (hr'.trans (show germEquiv ℕ (std r) = g s (fun _ => r) from rfl))
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload]
  exact geq.mpr ((hx_ev.and hr_ev).mono fun k ⟨hxk, hrk⟩ => by
    change (⟨Matrix (Fin (jv' k)) (Fin (jv' k)) (MonoidAlgebra K Gate),
      (Gauge.rows (xv' k) (jv' k) (rv' k)).map (MonoidAlgebra.single (1 : Gate))⟩ : D.{0}) = _
    rw [hxk, hrk])

private lemma bmat_pay {K : Type} [Field K] (J : Hy ℕ) (x : K) :
    ∃ (j : Stage) (jv : Sample → ℕ),
      (HFin J).token = g j (fun k => Fin (jv k)) ∧
      payload (Bmat J (std x)) =
        pay j (fun k => (inv x (jv k)).map (MonoidAlgebra.single (1 : Gate))) := by
  let s := (support (germEquiv ℕ J)).joint (support (germEquiv K (std x)))
  let jv' := (support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)).choose
  have hj' : g s jv' = germEquiv ℕ J :=
    (support_le (d := germEquiv ℕ J) (j := s) (Stage.le_joint_left ..)).choose_spec
  have hJ' : (HFin J).token = g s (fun k => Fin (jv' k)) := by
    rw [HFin, Obj.token_ofToken, ← hj']; rfl
  let xv' := (support_le (d := germEquiv K (std x)) (j := s) (Stage.le_joint_right ..)).choose
  have hx' : g s xv' = germEquiv K (std x) :=
    (support_le (d := germEquiv K (std x)) (j := s) (Stage.le_joint_right ..)).choose_spec
  refine ⟨s, jv', hJ', ?_⟩
  have hx_ev : ∀ᶠ k in base s, xv' k = x :=
    geq.mp (hx'.trans (show germEquiv K (std x) = g s (fun _ => x) from rfl))
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload]
  exact geq.mpr (hx_ev.mono fun k hxk => by
    change (⟨Matrix (Fin (jv' k)) (Fin (jv' k)) (MonoidAlgebra K Gate),
      (inv (xv' k) (jv' k)).map (MonoidAlgebra.single (1 : Gate))⟩ : D.{0}) = _
    rw [hxk])

lemma Gmat_mul_Bmat {K : Type} [Field K] (J : Hy ℕ) {x : K} (hx : x ≠ 0) :
    letI : HIdx (HFin J) := hidxHFin J
    Gauge.Gmat J (std x) (std 0) * Bmat J (std x) = 1 := by
  letI : HIdx (HFin J) := hidxHFin J
  obtain ⟨j1, jv1, hJ1, hG1⟩ := gmat_pay J x 0
  obtain ⟨j2, jv2, hJ2, hB2⟩ := bmat_pay J x
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hG : payload (Gauge.Gmat J (std x) (std 0)) =
      pay j (fun k => (Gauge.rows x (jv1 (r1 k)) 0).map (MonoidAlgebra.single (1 : Gate))) :=
    hG1.trans (pay_reidx r1 _).symm
  have hB : payload (Bmat J (std x)) =
      pay j (fun k => (inv x (jv2 (r2 k))).map (MonoidAlgebra.single (1 : Gate))) :=
    hB2.trans (pay_reidx r2 _).symm
  have hJ : (HFin J).token = g j (fun k => Fin (jv1 (r1 k))) :=
    hJ1.trans (g_reidx r1 _).symm
  have hj_eq : ∀ᶠ k in base j, jv1 (r1 k) = jv2 (r2 k) := by
    have ht := g_type_eq (hJ1.symm.trans hJ2)
    exact ht.mono fun k hk => by
      have : Fintype.card (Fin (jv1 (r1 k))) = Fintype.card (Fin (jv2 (r2 k))) :=
        Nat.card_eq_fintype_card.symm.trans ((congrArg Nat.card hk).trans Nat.card_eq_fintype_card)
      simpa using this
  have hB' : payload (Bmat J (std x)) =
      pay j (fun k => (inv x (jv1 (r1 k))).map (MonoidAlgebra.single (1 : Gate))) := by
    rw [hB]
    exact geq.mpr (hj_eq.mono fun k hk => by dsimp only; rw [hk])
  obtain ⟨j', α', fv', dv', _, hS', hF', hD', _⟩ := op_repr1 (0 : Op (HFin J) K Gate)
  let jj := j.joint j'
  let q1 := Reidx.grow (Stage.le_joint_left j j')
  let q2 := Reidx.grow (Stage.le_joint_right j j')
  have hα : ∀ᶠ k in base jj, Fin (jv1 (r1 (q1 k))) = α' (q2 k) := g_type_eq (hJ.symm.trans hS')
  have hGjj := hG.trans (pay_reidx q1 _).symm
  have hBjj := hB'.trans (pay_reidx q1 _).symm
  have hJjj := hJ.trans (g_reidx q1 _).symm
  have hFjj : payload (inferInstance : HIdx (HFin J)).idxFin =
      pay jj (fun k => cast (congrArg Fintype (by exact rfl)) (inferInstance : Fintype (Fin (jv1 (r1 (q1 k)))))) := by
    exact hF'.trans (pay_reidx q2 _).symm |> fun h => h.trans (geq.mpr (hα.mono fun k hk => by
      dsimp only
      have : ∀ (β : Type) (e : Fin (jv1 (r1 (q1 k))) = β) (f1 : Fintype (Fin (jv1 (r1 (q1 k))))) (f2 : Fintype β),
          (⟨Fintype β, f2⟩ : D.{0}) = ⟨Fintype (Fin (jv1 (r1 (q1 k)))), f1⟩ :=
        fun _ e f1 f2 => by subst e; congr 1; exact Subsingleton.elim _ _
      exact this _ hk _ _))
  have hDjj : payload (inferInstance : HIdx (HFin J)).idxDec =
      pay jj (fun k => (inferInstance : DecidableEq (Fin (jv1 (r1 (q1 k)))))) := by
    exact hD'.trans (pay_reidx q2 _).symm |> fun h => h.trans (geq.mpr (hα.mono fun k hk => by
      dsimp only
      have : ∀ (β : Type) (e : Fin (jv1 (r1 (q1 k))) = β) (d1 : DecidableEq (Fin (jv1 (r1 (q1 k))))) (d2 : DecidableEq β),
          (⟨DecidableEq β, d2⟩ : D.{0}) = ⟨DecidableEq (Fin (jv1 (r1 (q1 k)))), d1⟩ :=
        fun _ e d1 d2 => by subst e; congr 1; exact Subsingleton.elim _ _
      exact this _ hk _ _))
  refine OpAlg.op_eq_of_pay (OpExt.mul_pay hJjj hFjj hDjj hGjj hBjj) (OpExt.one_pay hJjj hDjj) ?_
  refine Eventually.of_forall fun k => ?_
  have hmul_map : ∀ {m : ℕ} (A B : Matrix (Fin m) (Fin m) K),
      A.map (MonoidAlgebra.single (1 : Gate)) * B.map (MonoidAlgebra.single (1 : Gate)) =
      (A * B).map (MonoidAlgebra.single (1 : Gate)) := fun A B =>
    (Matrix.map_mul (M := B) (L := A) (f := (MonoidAlgebra.singleOneRingHom : K →+* MonoidAlgebra K Gate))).symm
  rw [hmul_map, rows_mul_inv hx]
  ext i j'
  by_cases h : i = j' <;> simp [Matrix.one_apply, h, MonoidAlgebra.one_def]

lemma G_mul_B {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; letI := D.idx; g.G 0 σ * B g σ = 1 := by
  letI := D.field; letI := D.numberField; letI := D.idx
  letI : HIdx (HFin g.J) := hidxHFin g.J
  show Op.inflate g.port _ * Op.inflate g.port _ = 1
  rw [← OpAlg.inflate_mul, Gmat_mul_Bmat g.J (h_ne_zero g σ), OpAlg.inflate_one]

lemma Bmat_mul_Gmat {K : Type} [Field K] (J : Hy ℕ) {x : K} (hx : x ≠ 0) :
    letI : HIdx (HFin J) := hidxHFin J
    Bmat J (std x) * Gauge.Gmat J (std x) (std 0) = 1 := by
  letI : HIdx (HFin J) := hidxHFin J
  obtain ⟨j1, jv1, hJ1, hG1⟩ := gmat_pay J x 0
  obtain ⟨j2, jv2, hJ2, hB2⟩ := bmat_pay J x
  let j := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hG : payload (Gauge.Gmat J (std x) (std 0)) =
      pay j (fun k => (Gauge.rows x (jv1 (r1 k)) 0).map (MonoidAlgebra.single (1 : Gate))) :=
    hG1.trans (pay_reidx r1 _).symm
  have hB : payload (Bmat J (std x)) =
      pay j (fun k => (inv x (jv2 (r2 k))).map (MonoidAlgebra.single (1 : Gate))) :=
    hB2.trans (pay_reidx r2 _).symm
  have hJ : (HFin J).token = g j (fun k => Fin (jv1 (r1 k))) :=
    hJ1.trans (g_reidx r1 _).symm
  have hj_eq : ∀ᶠ k in base j, jv1 (r1 k) = jv2 (r2 k) := by
    have ht := g_type_eq (hJ1.symm.trans hJ2)
    exact ht.mono fun k hk => by
      have : Fintype.card (Fin (jv1 (r1 k))) = Fintype.card (Fin (jv2 (r2 k))) :=
        Nat.card_eq_fintype_card.symm.trans ((congrArg Nat.card hk).trans Nat.card_eq_fintype_card)
      simpa using this
  have hB' : payload (Bmat J (std x)) =
      pay j (fun k => (inv x (jv1 (r1 k))).map (MonoidAlgebra.single (1 : Gate))) := by
    rw [hB]
    exact geq.mpr (hj_eq.mono fun k hk => by dsimp only; rw [hk])
  obtain ⟨j', α', fv', dv', _, hS', hF', hD', _⟩ := op_repr1 (0 : Op (HFin J) K Gate)
  let jj := j.joint j'
  let q1 := Reidx.grow (Stage.le_joint_left j j')
  let q2 := Reidx.grow (Stage.le_joint_right j j')
  have hα : ∀ᶠ k in base jj, Fin (jv1 (r1 (q1 k))) = α' (q2 k) := g_type_eq (hJ.symm.trans hS')
  have hGjj := hG.trans (pay_reidx q1 _).symm
  have hBjj := hB'.trans (pay_reidx q1 _).symm
  have hJjj := hJ.trans (g_reidx q1 _).symm
  have hFjj : payload (inferInstance : HIdx (HFin J)).idxFin =
      pay jj (fun k => (inferInstance : Fintype (Fin (jv1 (r1 (q1 k)))))) :=
    hF'.trans (pay_reidx q2 _).symm |> fun h => h.trans (geq.mpr (hα.mono fun k hk => by
      dsimp only
      have : ∀ (β : Type) (e : Fin (jv1 (r1 (q1 k))) = β) (f1 : Fintype (Fin (jv1 (r1 (q1 k))))) (f2 : Fintype β),
          (⟨Fintype β, f2⟩ : D.{0}) = ⟨Fintype (Fin (jv1 (r1 (q1 k)))), f1⟩ :=
        fun _ e f1 f2 => by subst e; congr 1; exact Subsingleton.elim _ _
      exact this _ hk _ _))
  have hDjj : payload (inferInstance : HIdx (HFin J)).idxDec =
      pay jj (fun k => (inferInstance : DecidableEq (Fin (jv1 (r1 (q1 k)))))) :=
    hD'.trans (pay_reidx q2 _).symm |> fun h => h.trans (geq.mpr (hα.mono fun k hk => by
      dsimp only
      have : ∀ (β : Type) (e : Fin (jv1 (r1 (q1 k))) = β) (d1 : DecidableEq (Fin (jv1 (r1 (q1 k))))) (d2 : DecidableEq β),
          (⟨DecidableEq β, d2⟩ : D.{0}) = ⟨DecidableEq (Fin (jv1 (r1 (q1 k)))), d1⟩ :=
        fun _ e d1 d2 => by subst e; congr 1; exact Subsingleton.elim _ _
      exact this _ hk _ _))
  refine OpAlg.op_eq_of_pay (OpExt.mul_pay hJjj hFjj hDjj hBjj hGjj) (OpExt.one_pay hJjj hDjj) ?_
  refine Eventually.of_forall fun k => ?_
  have hmul_map : ∀ {m : ℕ} (A B : Matrix (Fin m) (Fin m) K),
      A.map (MonoidAlgebra.single (1 : Gate)) * B.map (MonoidAlgebra.single (1 : Gate)) =
      (A * B).map (MonoidAlgebra.single (1 : Gate)) := fun A B =>
    (Matrix.map_mul (M := B) (L := A) (f := (MonoidAlgebra.singleOneRingHom : K →+* MonoidAlgebra K Gate))).symm
  rw [hmul_map, mul_eq_one_comm.mp (rows_mul_inv hx _)]
  ext i j'
  by_cases h : i = j' <;> simp [Matrix.one_apply, h, MonoidAlgebra.one_def]

lemma B_mul_G {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; letI := D.idx; B g σ * g.G 0 σ = 1 := by
  letI := D.field; letI := D.numberField; letI := D.idx
  letI : HIdx (HFin g.J) := hidxHFin g.J
  show Op.inflate g.port _ * Op.inflate g.port _ = 1
  rw [← OpAlg.inflate_mul, Bmat_mul_Gmat g.J (h_ne_zero g σ), OpAlg.inflate_one]

/-! ## Purity, integrality, height bounds, and `OK` bundle -/

private lemma hcard_hFin (J : Hy ℕ) : hcard (HFin J) = J := by
  obtain ⟨j, jv, hj⟩ := g_surj ℕ (germEquiv ℕ J)
  have hJ : (HFin J).token = g j (fun k => Fin (jv k)) := by
    rw [HFin, Obj.token_ofToken, ← hj]; rfl
  unfold hcard; rw [hJ]
  have he : J = germ j jv := (germEquiv ℕ).injective (by simpa [germ] using hj.symm)
  rw [he]
  change germ j (fun k => Nat.card (Fin (jv k))) = germ j jv
  exact germ_eq_iff.mpr (Eventually.of_forall fun k => by simp [Nat.card_eq_fintype_card])

lemma Gmat_pure {K : Type} [Field K] (J : Hy ℕ) (x : K) (r : ℕ) :
    letI : HIdx (HFin J) := hidxHFin J
    (Gauge.Gmat J (std x) (std r)).Pure := by
  letI : HIdx (HFin J) := hidxHFin J
  obtain ⟨j, jv, hJ, hG⟩ := gmat_pay J x r
  change (Gauge.Gmat J (std x) (std r)).Supported {1}
  rw [OpExt.supported_iff_pay {1} hJ hG]
  refine Eventually.of_forall fun k i j' g hg => ?_
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
  by_cases he : (1 : Gate) = g
  · exact he.symm
  · rw [ite_eq_right he] at hg; exact (hg rfl).elim

lemma Bmat_pure {K : Type} [Field K] (J : Hy ℕ) (x : K) :
    letI : HIdx (HFin J) := hidxHFin J
    (Bmat J (std x)).Pure := by
  letI : HIdx (HFin J) := hidxHFin J
  obtain ⟨j, jv, hJ, hB⟩ := bmat_pay J x
  change (Bmat J (std x)).Supported {1}
  rw [OpExt.supported_iff_pay {1} hJ hB]
  refine Eventually.of_forall fun k i j' g hg => ?_
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
  by_cases he : (1 : Gate) = g
  · exact he.symm
  · rw [ite_eq_right he] at hg; exact (hg rfl).elim

lemma G_pure {D : Script} (g : Gauge D) (r : ℕ) (σ : D.Br) :
    letI := D.field; (g.G r σ).Pure := by
  letI := D.field; letI := D.ne; letI := D.idx
  letI : HIdx (HFin g.J) := hidxHFin g.J
  exact (OpAlg.inflate_pure g.port _).mpr (Gmat_pure g.J (g.h σ) r)

lemma B_pure {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; (B g σ).Pure := by
  letI := D.field; letI := D.ne; letI := D.idx
  letI : HIdx (HFin g.J) := hidxHFin g.J
  exact (OpAlg.inflate_pure g.port _).mpr (Bmat_pure g.J (g.h σ))

lemma G_integral {D : Script} (g : Gauge D) (r : ℕ) (σ : D.Br) :
    letI := D.field; (g.G r σ).Integral := by
  letI := D.field; letI := D.numberField; letI := D.ne; letI := D.idx
  letI : HIdx (HFin g.J) := hidxHFin g.J
  refine (OpAlg.inflate_integral g.port _).mpr ?_
  obtain ⟨j, jv, hJ, hG⟩ := gmat_pay g.J (g.h σ) r
  rw [OpExt.integral_iff_pay hJ hG]
  refine Eventually.of_forall fun k i j' a => ?_
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ((h_integral g σ).pow _).mul (isIntegral_natCast _)
  · exact isIntegral_zero

lemma B_integral {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; (B g σ).Integral := by
  letI := D.field; letI := D.numberField; letI := D.ne; letI := D.idx
  letI : HIdx (HFin g.J) := hidxHFin g.J
  refine (OpAlg.inflate_integral g.port _).mpr ?_
  obtain ⟨j, jv, hJ, hB⟩ := bmat_pay g.J (g.h σ)
  rw [OpExt.integral_iff_pay hJ hB]
  refine Eventually.of_forall fun k i j' a => ?_
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ((isIntegral_one.neg.pow _).mul (isIntegral_natCast _)).mul ((h_integral_inv g σ).pow _)
  · exact isIntegral_zero

lemma G_bdd {D : Script} (g : Gauge D) (r : ℕ) (σ : D.Br) :
    letI := D.field; letI := D.numberField
    OpAlg.Bdd (g.G r σ) (std (2 * (1 + (r : ℝ))) * hnatToReal g.J) := by
  letI := D.field; letI := D.numberField; letI := D.ne; letI := D.idx
  letI : HIdx (HFin g.J) := hidxHFin g.J
  obtain ⟨j, jv, hJ, hG⟩ := gmat_pay g.J (g.h σ) r
  have hJe : hnatToReal g.J = germ j (fun k => (jv k : ℝ)) := by
    rw [← hcard_hFin g.J]; unfold hcard; rw [hJ]
    change hyMap Nat.cast (germ j (fun k => Nat.card (Fin (jv k)))) = _
    rw [hyMap_germ]
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by simp [Nat.card_eq_fintype_card])
  have hxe : std (2 * (1 + (r : ℝ))) * hnatToReal g.J =
      germ j (fun k => (2 * (1 + (r : ℝ))) * (jv k : ℝ)) := by
    rw [hJe, show std (2 * (1 + (r : ℝ))) = germ j (fun _ => 2 * (1 + (r : ℝ))) from (germ_const j _).symm,
      germ_mul]
  have hb : OpAlg.Bdd (Gauge.Gmat g.J (std (g.h σ)) (std r))
      (std (2 * (1 + (r : ℝ))) * hnatToReal g.J) := by
    refine (OpAlg.bdd_iff_pay hJ hG hxe).mpr (Eventually.of_forall fun k i j' a v => ?_)
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact rows_bound v (h_arch g σ v) (jv k) r i j'
    · simp [Real.exp_nonneg]
  obtain ⟨jp, α, β, _, _, _, _, xv, mv, hSt, hAt, _, _, _, _, hX, hM⟩ :=
    OpAlg.inflate_repr g.port (Gauge.Gmat g.J (std (g.h σ)) (std r))
  obtain ⟨jb, bval, hb_eq⟩ := g_surj ℝ (germEquiv ℝ (std (2 * (1 + (r : ℝ))) * hnatToReal g.J))
  let jj := jp.joint jb
  let r1 := Reidx.grow (Stage.le_joint_left jp jb)
  let r2 := Reidx.grow (Stage.le_joint_right jp jb)
  have hSt' : D.S.token = GermKit.g jj (fun k => α (r1 k)) := hSt.trans (g_reidx r1 α).symm
  have hAt' : (HFin g.J).token = GermKit.g jj (fun k => β (r1 k)) := hAt.trans (g_reidx r1 β).symm
  have hX' : payload g.port = pay jj (fun k => xv (r1 k)) := hX.trans (pay_reidx r1 xv).symm
  have hM' := hM.trans (pay_reidx r1 mv).symm
  have hB' : std (2 * (1 + (r : ℝ))) * hnatToReal g.J = germ jj (fun k => bval (r2 k)) :=
    ((germEquiv ℝ).injective (by simpa [germ] using hb_eq.symm)).trans (germ_reidx r2 bval).symm
  have hmb := (OpAlg.bdd_iff_pay hAt' hM' hB').mp hb
  refine (OpAlg.bdd_iff_pay hSt' (OpExt.inflate_pay hSt' hAt' hX' hM') hB').mpr ?_
  have hne : ∀ᶠ k in base jj, Nonempty (α (r1 k)) := by
    obtain ⟨s⟩ := D.ne
    obtain ⟨rs, sv, _⟩ := exists_pay ((tok_payload s).trans hSt')
    rw [← eventually_reidx_iff rs (fun k => Nonempty (α (r1 k)))]
    exact Eventually.of_forall fun k => ⟨sv k⟩
  exact (hne.and hmb).mono fun k ⟨hn, hbk⟩ => by
    letI := hn
    exact (OpAlg.port_all_infM_iff (xv (r1 k))
      (fun m => ∀ a (v : Arch D.K), ‖v (m.coeff a)‖ ≤ Real.exp (bval (r2 k)))
      (by simp [Real.exp_nonneg]) (mv (r1 k))).mpr hbk

lemma B_bdd {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; letI := D.numberField
    ∃ C : ℝ, 0 ≤ C ∧ OpAlg.Bdd (B g σ) (std C * hnatToReal g.J) := by
  letI := D.field; letI := D.numberField; letI := D.ne; letI := D.idx
  letI : HIdx (HFin g.J) := hidxHFin g.J
  obtain ⟨c, hc⟩ := (Set.finite_range (fun v : Arch D.K => ‖v (g.h σ)⁻¹‖)).bddAbove
  refine ⟨1 + max c 0, by positivity, ?_⟩
  obtain ⟨j, jv, hJ, hB⟩ := bmat_pay g.J (g.h σ)
  have hJe : hnatToReal g.J = germ j (fun k => (jv k : ℝ)) := by
    rw [← hcard_hFin g.J]; unfold hcard; rw [hJ]
    change hyMap Nat.cast (germ j (fun k => Nat.card (Fin (jv k)))) = _
    rw [hyMap_germ]
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by simp [Nat.card_eq_fintype_card])
  have hxe : std (1 + max c 0) * hnatToReal g.J =
      germ j (fun k => (1 + max c 0) * (jv k : ℝ)) := by
    rw [hJe, show std (1 + max c 0) = germ j (fun _ => 1 + max c 0) from (germ_const j _).symm,
      germ_mul]
  have hb : OpAlg.Bdd (Bmat g.J (std (g.h σ))) (std (1 + max c 0) * hnatToReal g.J) := by
    refine (OpAlg.bdd_iff_pay hJ hB hxe).mpr (Eventually.of_forall fun k i j' a v => ?_)
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact inv_bound v (le_max_right c 0)
        ((hc (Set.mem_range_self v)).trans
          ((le_max_left c 0).trans (by linarith [Real.add_one_le_exp (max c 0)]))) (jv k) i j'
    · simp [Real.exp_nonneg]
  obtain ⟨jp, α, β, _, _, _, _, xv, mv, hSt, hAt, _, _, _, _, hX, hM⟩ :=
    OpAlg.inflate_repr g.port (Bmat g.J (std (g.h σ)))
  obtain ⟨jb, bval, hb_eq⟩ := g_surj ℝ (germEquiv ℝ (std (1 + max c 0) * hnatToReal g.J))
  let jj := jp.joint jb
  let r1 := Reidx.grow (Stage.le_joint_left jp jb)
  let r2 := Reidx.grow (Stage.le_joint_right jp jb)
  have hSt' : D.S.token = GermKit.g jj (fun k => α (r1 k)) := hSt.trans (g_reidx r1 α).symm
  have hAt' : (HFin g.J).token = GermKit.g jj (fun k => β (r1 k)) := hAt.trans (g_reidx r1 β).symm
  have hX' : payload g.port = pay jj (fun k => xv (r1 k)) := hX.trans (pay_reidx r1 xv).symm
  have hM' := hM.trans (pay_reidx r1 mv).symm
  have hB' : std (1 + max c 0) * hnatToReal g.J = germ jj (fun k => bval (r2 k)) :=
    ((germEquiv ℝ).injective (by simpa [germ] using hb_eq.symm)).trans (germ_reidx r2 bval).symm
  have hmb := (OpAlg.bdd_iff_pay hAt' hM' hB').mp hb
  refine (OpAlg.bdd_iff_pay hSt' (OpExt.inflate_pay hSt' hAt' hX' hM') hB').mpr ?_
  have hne : ∀ᶠ k in base jj, Nonempty (α (r1 k)) := by
    obtain ⟨s⟩ := D.ne
    obtain ⟨rs, sv, _⟩ := exists_pay ((tok_payload s).trans hSt')
    rw [← eventually_reidx_iff rs (fun k => Nonempty (α (r1 k)))]
    exact Eventually.of_forall fun k => ⟨sv k⟩
  exact (hne.and hmb).mono fun k ⟨hn, hbk⟩ => by
    letI := hn
    exact (OpAlg.port_all_infM_iff (xv (r1 k))
      (fun m => ∀ a (v : Arch D.K), ‖v (m.coeff a)‖ ≤ Real.exp (bval (r2 k)))
      (by simp [Real.exp_nonneg]) (mv (r1 k))).mpr hbk

private lemma good_of {D : Script} (g : Gauge D) (X : D.R) {c : ℝ} (hc : 0 ≤ c)
    (hb : letI := D.field; letI := D.numberField; OpAlg.Bdd X (std c * hnatToReal g.J))
    (hi : letI := D.field; X.Integral) (hp : letI := D.field; X.Pure) :
    letI := D.field; letI := D.numberField; letI := D.idx
    X.Good D.n ∧ X.cost D.n ≤ c * sts (hnatToReal g.J / hnatToReal D.n) := by
  letI := D.field; letI := D.numberField; letI := D.ne; letI := D.idx
  haveI : Fits D.S D.n := D.fits
  have hnpos : 0 < hnatToReal D.n := cast_pos (Fits.large (S := D.S) (n := D.n))
  have hJnn : 0 ≤ hnatToReal g.J := by
    rw [← hcard_hFin g.J]
    obtain ⟨j, α, hA⟩ := obj_single_tok (HFin g.J)
    unfold hcard; rw [hA, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const j 0).symm]
    change germ j (fun _ => (0 : ℝ)) ≤ hyMap Nat.cast (germ j (fun k => Nat.card (α k)))
    rw [hyMap_germ]
    exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have hdiv_grow : Grow 2 (hnatToReal g.J / hnatToReal D.n) 1 := by
    obtain ⟨m, hm⟩ := g.fits
    refine ⟨m, ?_⟩
    rw [abs_div, abs_of_nonneg hJnn, abs_of_pos hnpos, abs_one, mul_one]
    rw [abs_of_nonneg hJnn, abs_of_pos hnpos] at hm
    exact (div_le_iff₀ hnpos).mpr hm
  have hst := HasSt.of_grow (div_nonneg hJnn hnpos.le) hdiv_grow
  have hst_nn : 0 ≤ sts (hnatToReal g.J / hnatToReal D.n) := by
    refine (HasSt.le HasSt.zero hst).mpr ?_
    intro ⟨m, hm⟩
    rw [max_eq_right (sub_nonpos.mpr (div_nonneg hJnn hnpos.le)), abs_zero, mul_zero, abs_one] at hm
    norm_num at hm
  refine OpAlg.Bdd.good hb (OpAlg.finiteSupport_of_pure hp) hi ?_ (mul_nonneg hc hst_nn)
  rw [mul_div_assoc]
  exact HasSt.mul (HasSt.of_std c) hst

lemma G_good {D : Script} (g : Gauge D) (r : ℕ) (σ : D.Br) :
    letI := D.field; letI := D.numberField; letI := D.idx
    (g.G r σ).Good D.n :=
  (good_of g (g.G r σ) (by positivity) (G_bdd g r σ) (G_integral g r σ) (G_pure g r σ)).1

lemma B_good {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; letI := D.numberField; letI := D.idx
    (B g σ).Good D.n := by
  obtain ⟨C, hc, hb⟩ := B_bdd g σ
  exact (good_of g (B g σ) hc hb (B_integral g σ) (B_pure g σ)).1

lemma G0_cost {D : Script} (g : Gauge D) (σ : D.Br) :
    letI := D.field; letI := D.numberField; letI := D.idx
    (g.G 0 σ).cost D.n ≤ 2 * sts (hnatToReal g.J / hnatToReal D.n) := by
  simpa using (good_of g (g.G 0 σ) (by positivity) (G_bdd g 0 σ)
    (G_integral g 0 σ) (G_pure g 0 σ)).2

end GaugeExt

end Conjectures.Bsd.ShaAvJetsComplete
