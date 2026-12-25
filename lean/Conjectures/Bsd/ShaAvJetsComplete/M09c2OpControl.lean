import Conjectures.Bsd.ShaAvJetsComplete.M09cOpAlgebra

/-!
Pure-germ `gate`, `scalar`, `ofMatrix`, and `control` laws on
`Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{Algebra,Inverse}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Pas
open Filter Classical

namespace OpAlg

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

lemma gate_one : Op.gate (S := S) (K := K) (1 : G) = 1 := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  refine op_eq_of_pay (OpExt.gate_pay hSt hD 1) (OpExt.one_pay hSt hD) ?_
  refine Eventually.of_forall fun k => ?_
  letI := dv k
  ext i j'
  simp [Matrix.diagonal_apply, Matrix.one_apply, MonoidAlgebra.one_def]

lemma gate_mul (g h : G) :
    Op.gate (S := S) (K := K) (g * h) =
    Op.gate (S := S) (K := K) g * Op.gate (S := S) (K := K) h := by
  obtain ⟨j, α, fv, dv, _, hSt, hF, hD, _⟩ := op_repr1 (0 : Op S K G)
  have h1 := OpExt.gate_pay (K := K) hSt hD (g * h)
  have h2 := OpExt.mul_pay hSt hF hD (OpExt.gate_pay (K := K) hSt hD g) (OpExt.gate_pay (K := K) hSt hD h)
  refine op_eq_of_pay h1 h2 (Eventually.of_forall fun k => ?_)
  letI := fv k; letI := dv k
  refine Matrix.ext fun i j' => ?_
  by_cases h : i = j' <;>
    simp [Matrix.diagonal_apply, h, MonoidAlgebra.single_mul_single]

lemma scalar_zero : Op.scalar (S := S) (G := G) (0 : Hy K) = 0 := by
  obtain ⟨j0, α0, _, dv0, _, hS0, _, hD0, _⟩ := op_repr1 (0 : Op S K G)
  have hX : germEquiv K (0 : Hy K) = g j0 (fun _ => (0 : K)) := by
    have h0 : (0 : Hy K) = germ j0 (fun _ => (0 : K)) := by
      exact (germ_const j0 (0 : K)).symm
    rw [h0]; simp [germ]
  refine op_eq_of_pay (OpExt.scalar_pay hS0 hD0 hX) (OpExt.zero_pay hS0) ?_
  refine Eventually.of_forall fun k => ?_
  letI := dv0 k
  ext i j'; simp [Matrix.diagonal_apply]

lemma scalar_one : Op.scalar (S := S) (G := G) (1 : Hy K) = 1 := by
  obtain ⟨j0, α0, _, dv0, _, hS0, _, hD0, _⟩ := op_repr1 (0 : Op S K G)
  have hX : germEquiv K (1 : Hy K) = g j0 (fun _ => (1 : K)) := by
    have h1 : (1 : Hy K) = germ j0 (fun _ => (1 : K)) := by
      exact (germ_const j0 (1 : K)).symm
    rw [h1]; simp [germ]
  refine op_eq_of_pay (OpExt.scalar_pay hS0 hD0 hX) (OpExt.one_pay hS0 hD0) ?_
  refine Eventually.of_forall fun k => ?_
  letI := dv0 k
  ext i j'; simp [Matrix.diagonal_apply, Matrix.one_apply, MonoidAlgebra.one_def]

private lemma scalar_repr2 (x y : Hy K) :
    ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (xv yv : Sample → K),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = pay j fv ∧
      payload (inferInstance : HIdx S).idxDec = pay j dv ∧
      germEquiv K x = g j xv ∧ germEquiv K y = g j yv := by
  obtain ⟨j0, α0, fv0, dv0, _, hS0, hF0, hD0, _⟩ := op_repr1 (0 : Op S K PUnit)
  obtain ⟨jx, xv, hx⟩ := g_surj K (germEquiv K x)
  obtain ⟨jy, yv, hy⟩ := g_surj K (germEquiv K y)
  let jxy := jx.joint jy
  let j := j0.joint jxy
  let r0 := Reidx.grow (Stage.le_joint_left j0 jxy)
  let rx := (Reidx.grow (Stage.le_joint_left jx jy)).comp (Reidx.grow (Stage.le_joint_right j0 jxy))
  let ry := (Reidx.grow (Stage.le_joint_right jx jy)).comp (Reidx.grow (Stage.le_joint_right j0 jxy))
  refine ⟨j, fun k => α0 (r0 k), fun k => fv0 (r0 k), fun k => dv0 (r0 k),
    fun k => xv (rx k), fun k => yv (ry k),
    hS0.trans (g_reidx r0 α0).symm, hF0.trans (pay_reidx r0 fv0).symm,
    hD0.trans (pay_reidx r0 dv0).symm,
    hx.symm.trans (g_reidx rx xv).symm, hy.symm.trans (g_reidx ry yv).symm⟩

lemma scalar_add (x y : Hy K) :
    Op.scalar (S := S) (G := G) (x + y) =
    Op.scalar (S := S) (G := G) x + Op.scalar (S := S) (G := G) y := by
  obtain ⟨j, α, _, dv, xv, yv, hSt, _, hD, hX, hY⟩ := scalar_repr2 (S := S) x y
  have hXY : germEquiv K (x + y) = g j (fun k => xv k + yv k) := by
    have : x + y = germ j (fun k => xv k + yv k) := by
      rw [← germ_add]
      congr 1
      · exact (germEquiv K).injective (by simpa [germ] using hX)
      · exact (germEquiv K).injective (by simpa [germ] using hY)
    simp [this, germ]
  refine op_eq_of_pay (OpExt.scalar_pay (S := S) (G := G) hSt hD hXY)
    (OpExt.add_pay hSt (OpExt.scalar_pay (S := S) (G := G) hSt hD hX)
      (OpExt.scalar_pay (S := S) (G := G) hSt hD hY)) ?_
  refine Eventually.of_forall fun k => ?_
  letI := dv k
  refine Matrix.ext fun i j' => ?_
  by_cases h : i = j' <;> simp [Matrix.diagonal_apply, h, MonoidAlgebra.single_add]

lemma scalar_mul (x y : Hy K) :
    Op.scalar (S := S) (G := G) (x * y) =
    Op.scalar (S := S) (G := G) x * Op.scalar (S := S) (G := G) y := by
  obtain ⟨j, α, fv, dv, xv, yv, hSt, hF, hD, hX, hY⟩ := scalar_repr2 (S := S) x y
  have hXY : germEquiv K (x * y) = g j (fun k => xv k * yv k) := by
    have : x * y = germ j (fun k => xv k * yv k) := by
      rw [← germ_mul]
      congr 1
      · exact (germEquiv K).injective (by simpa [germ] using hX)
      · exact (germEquiv K).injective (by simpa [germ] using hY)
    simp [this, germ]
  refine op_eq_of_pay (OpExt.scalar_pay (S := S) (G := G) hSt hD hXY)
    (OpExt.mul_pay hSt hF hD (OpExt.scalar_pay (S := S) (G := G) hSt hD hX)
      (OpExt.scalar_pay (S := S) (G := G) hSt hD hY)) ?_
  refine Eventually.of_forall fun k => ?_
  letI := fv k; letI := dv k
  refine Matrix.ext fun i j' => ?_
  by_cases h : i = j' <;>
    simp [Matrix.diagonal_apply, h, MonoidAlgebra.single_mul_single]

def scalarHom : Hy K →+* Op S K G where
  toFun := Op.scalar
  map_zero' := scalar_zero
  map_one' := scalar_one
  map_add' := scalar_add
  map_mul' := scalar_mul

lemma scalar_neg (x : Hy K) : Op.scalar (S := S) (G := G) (-x) = -Op.scalar x :=
  map_neg scalarHom x

lemma scalar_sub (x y : Hy K) :
    Op.scalar (S := S) (G := G) (x - y) = Op.scalar x - Op.scalar y :=
  map_sub scalarHom x y

lemma scalar_commute (x : Hy K) (M : Op S K G) :
    Commute (Op.scalar (S := S) (G := G) x) M := by
  obtain ⟨j0, α0, fv0, dv0, mv0, hS0, hF0, hD0, hM0⟩ := op_repr1 M
  obtain ⟨jx, xv, hx⟩ := g_surj K (germEquiv K x)
  let j := j0.joint jx
  let r0 := Reidx.grow (Stage.le_joint_left j0 jx)
  let rx := Reidx.grow (Stage.le_joint_right j0 jx)
  have hSt : S.token = g j (fun k => α0 (r0 k)) := hS0.trans (g_reidx r0 α0).symm
  have hF : payload (inferInstance : HIdx S).idxFin = pay j (fun k => fv0 (r0 k)) :=
    hF0.trans (pay_reidx r0 fv0).symm
  have hD : payload (inferInstance : HIdx S).idxDec = pay j (fun k => dv0 (r0 k)) :=
    hD0.trans (pay_reidx r0 dv0).symm
  have hM : payload M = pay j (fun k => mv0 (r0 k)) := hM0.trans (pay_reidx r0 mv0).symm
  have hX : germEquiv K x = g j (fun k => xv (rx k)) := hx.symm.trans (g_reidx rx xv).symm
  show Op.scalar x * M = M * Op.scalar x
  refine op_eq_of_pay
    (OpExt.mul_pay hSt hF hD (OpExt.scalar_pay hSt hD hX) hM)
    (OpExt.mul_pay hSt hF hD hM (OpExt.scalar_pay hSt hD hX)) ?_
  refine Eventually.of_forall fun k => ?_
  letI := fv0 (r0 k); letI := dv0 (r0 k)
  refine Matrix.ext fun i j' => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact MonoidAlgebra.single_one_comm (xv (rx k)) _

private lemma hmat_zero_pay {R : Type} [Zero R] {j : Stage} {α : Sample → Type}
    (hSt : S.token = g j α) :
    payload (0 : HMatrix S S R) = pay j (fun k => (0 : Matrix (α k) (α k) R)) := by
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload, hSt]; rfl

private lemma hmat_one_pay {R : Type} [Zero R] [One R] [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {dv : ∀ k, DecidableEq (α k)} (hSt : S.token = g j α)
    (hD : payload hS.idxDec = pay j dv) :
    payload (1 : HMatrix S S R) = pay j (fun k => letI := dv k; (1 : Matrix (α k) (α k) R)) := by
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload, hSt, hD, pay, NSA.GermKit.G.map₂_g]
  apply geq.mpr
  refine Eventually.of_forall fun k => ?_
  simp only [dite_true]

private lemma hmat_add_pay {R : Type} [Zero R] [Add R] {j : Stage} {α : Sample → Type}
    {M N : HMatrix S S R} {mv nv : ∀ k, Matrix (α k) (α k) R}
    (hSt : S.token = g j α) (hM : payload M = pay j mv) (hN : payload N = pay j nv) :
    payload (M + N) = pay j (fun k => mv k + nv k) := by
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload, hSt, hM, hN, pay, pay, NSA.G.map₃_g]
  apply geq.mpr
  refine Eventually.of_forall fun k => ?_
  simp [dToMat]

private lemma hmat_mul_pay {R : Type} [Semiring R] [hS : HIdx S] {j : Stage} {α : Sample → Type}
    {fv : ∀ k, Fintype (α k)} {dv : ∀ k, DecidableEq (α k)}
    {M N : HMatrix S S R} {mv nv : ∀ k, Matrix (α k) (α k) R}
    (hSt : S.token = g j α) (hF : payload hS.idxFin = pay j fv) (hD : payload hS.idxDec = pay j dv)
    (hM : payload M = pay j mv) (hN : payload N = pay j nv) :
    payload (M * N) = pay j (fun k => letI := fv k; letI := dv k; mv k * nv k) := by
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload]
  dsimp only [hidxTok]
  rw [hSt, hF, hD, hM, hN]
  simp only [pay, NSA.GermKit.G.map₂_g, NSA.G.map₃_g, and_self, dite_true, dToMat_mk]

private lemma hmat_repr1 (M : HMatrix S S K) :
    ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (mv : ∀ k, Matrix (α k) (α k) K),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = pay j fv ∧
      payload (inferInstance : HIdx S).idxDec = pay j dv ∧ payload M = pay j mv := by
  obtain ⟨j0, α0, fv0, dv0, _, hS0, hF0, hD0, _⟩ := op_repr1 (0 : Op S K PUnit)
  have hT : (HMatrix S S K).token = g j0 (fun k => Matrix (α0 k) (α0 k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨r, mv, hmv⟩ := exists_pay ((tok_payload M).trans hT)
  exact ⟨r.stage, fun k => α0 (r k), fun k => fv0 (r k), fun k => dv0 (r k), mv,
    hS0.trans (g_reidx r α0).symm, hF0.trans (pay_reidx r fv0).symm,
    hD0.trans (pay_reidx r dv0).symm, hmv.symm⟩

private lemma hmat_repr2 (M N : HMatrix S S K) :
    ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (mv nv : ∀ k, Matrix (α k) (α k) K),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = pay j fv ∧
      payload (inferInstance : HIdx S).idxDec = pay j dv ∧
      payload M = pay j mv ∧ payload N = pay j nv := by
  obtain ⟨j1, α1, fv1, dv1, m1, hS1, hF1, hD1, hM1⟩ := hmat_repr1 M
  have hT1 : (HMatrix S S K).token = g j1 (fun k => Matrix (α1 k) (α1 k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hS1]; rfl
  obtain ⟨r, n2, hn2⟩ := exists_pay ((tok_payload N).trans hT1)
  exact ⟨r.stage, fun k => α1 (r k), fun k => fv1 (r k), fun k => dv1 (r k),
    fun k => m1 (r k), n2,
    hS1.trans (g_reidx r α1).symm, hF1.trans (pay_reidx r fv1).symm,
    hD1.trans (pay_reidx r dv1).symm, hM1.trans (pay_reidx r m1).symm, hn2.symm⟩

lemma ofMatrix_zero : Op.ofMatrix (S := S) (G := G) (0 : HMatrix S S K) = 0 := by
  obtain ⟨j, α, hSt⟩ := obj_single_tok S
  exact op_eq_of_pay (OpExt.ofMatrix_pay hSt (hmat_zero_pay hSt)) (OpExt.zero_pay hSt)
    (Eventually.of_forall fun k => by ext i j'; simp)

lemma ofMatrix_one : Op.ofMatrix (S := S) (G := G) (1 : HMatrix S S K) = 1 := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  refine op_eq_of_pay (OpExt.ofMatrix_pay hSt (hmat_one_pay hSt hD)) (OpExt.one_pay hSt hD) ?_
  refine Eventually.of_forall fun k => ?_
  letI := dv k
  ext i j'; by_cases h : i = j' <;> simp [Matrix.one_apply, h, MonoidAlgebra.one_def]

lemma ofMatrix_add (M N : HMatrix S S K) :
    Op.ofMatrix (G := G) (M + N) = Op.ofMatrix M + Op.ofMatrix N := by
  obtain ⟨j, α, _, _, mv, nv, hSt, _, _, hM, hN⟩ := hmat_repr2 M N
  refine op_eq_of_pay
    (OpExt.ofMatrix_pay hSt (hmat_add_pay hSt hM hN))
    (OpExt.add_pay hSt (OpExt.ofMatrix_pay hSt hM) (OpExt.ofMatrix_pay hSt hN)) ?_
  refine Eventually.of_forall fun k => ?_
  ext i j'; simp [Matrix.map_apply, Matrix.add_apply, MonoidAlgebra.single_add]

lemma ofMatrix_mul (M N : HMatrix S S K) :
    Op.ofMatrix (G := G) (M * N) = Op.ofMatrix M * Op.ofMatrix N := by
  obtain ⟨j, α, fv, dv, mv, nv, hSt, hF, hD, hM, hN⟩ := hmat_repr2 M N
  refine op_eq_of_pay
    (OpExt.ofMatrix_pay hSt (hmat_mul_pay hSt hF hD hM hN))
    (OpExt.mul_pay hSt hF hD (OpExt.ofMatrix_pay hSt hM) (OpExt.ofMatrix_pay hSt hN)) ?_
  refine Eventually.of_forall fun k => ?_
  letI := fv k; letI := dv k
  exact Matrix.map_mul (f := (MonoidAlgebra.singleOneRingHom : K →+* MonoidAlgebra K G))

def ofMatrixHom : HMatrix S S K →+* Op S K G where
  toFun := Op.ofMatrix
  map_zero' := ofMatrix_zero
  map_one' := ofMatrix_one
  map_add' := ofMatrix_add
  map_mul' := ofMatrix_mul

lemma ofMatrix_neg (M : HMatrix S S K) :
    Op.ofMatrix (G := G) (-M) = -Op.ofMatrix M := map_neg ofMatrixHom M

lemma ofMatrix_sub (M N : HMatrix S S K) :
    Op.ofMatrix (G := G) (M - N) = Op.ofMatrix M - Op.ofMatrix N := map_sub ofMatrixHom M N

lemma ofMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → HMatrix S S K) :
    Op.ofMatrix (G := G) (∑ i ∈ s, f i) = ∑ i ∈ s, Op.ofMatrix (f i) :=
  map_sum ofMatrixHom f s

lemma ofMatrix_commute (M : HMatrix S S K) (g : G) :
    Commute (Op.ofMatrix (G := G) M) (Op.gate g) := by
  obtain ⟨j, α, fv, dv, mv, hSt, hF, hD, hM⟩ := hmat_repr1 M
  show Op.ofMatrix M * Op.gate g = Op.gate g * Op.ofMatrix M
  refine op_eq_of_pay
    (OpExt.mul_pay hSt hF hD (OpExt.ofMatrix_pay hSt hM) (OpExt.gate_pay hSt hD g))
    (OpExt.mul_pay hSt hF hD (OpExt.gate_pay hSt hD g) (OpExt.ofMatrix_pay hSt hM)) ?_
  refine Eventually.of_forall fun k => ?_
  letI := fv k; letI := dv k
  refine Matrix.ext fun i j' => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact MonoidAlgebra.single_one_comm _ _

lemma pure_coeff_eq_zero' {x : MonoidAlgebra K G}
    (hx : ∀ g, x.coeff g ≠ 0 → g ∈ ({1} : Set G)) :
    x = MonoidAlgebra.single 1 (x.coeff 1) := by
  ext g
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [← h]
  · by_contra hne
    exact h (Eq.symm (Set.mem_singleton_iff.mp (hx g hne)))

lemma pure_commute_gate {M : Op S K G} (hM : M.Pure) (g : G) :
    Commute M (Op.gate g) := by
  obtain ⟨j, α, fv, dv, mv, hSt, hF, hD, hMv⟩ := op_repr1 M
  have hS := (OpExt.supported_iff_pay {1} hSt hMv).mp hM
  show M * Op.gate g = Op.gate g * M
  refine op_eq_of_pay
    (OpExt.mul_pay hSt hF hD hMv (OpExt.gate_pay hSt hD g))
    (OpExt.mul_pay hSt hF hD (OpExt.gate_pay hSt hD g) hMv) ?_
  refine hS.mono fun k hm => ?_
  letI := fv k; letI := dv k
  refine Matrix.ext fun i j' => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, pure_coeff_eq_zero' (hm i j')]
  exact MonoidAlgebra.single_one_comm _ _

/-! ## `ofMatrix` inverse and `control` laws -/

lemma pure_ofMatrix_extract {M : Op S K G} (hM : M.Pure) :
    ∃ N : HMatrix S S K, Op.ofMatrix (G := G) N = M := by
  obtain ⟨j, α, _, _, mv, hSt, _, _, hMv⟩ := op_repr1 M
  have hS := (OpExt.supported_iff_pay {1} hSt hMv).mp hM
  have hT : (HMatrix S S K).token = g j (fun k => Matrix (α k) (α k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hSt]; rfl
  let d := pay j (fun k => (mv k).map (fun a => a.coeff 1))
  have hd : tok d = (HMatrix S S K).token := (tok_pay ..).trans hT.symm
  refine ⟨fromPayload _ d hd, ?_⟩
  refine op_eq_of_pay (OpExt.ofMatrix_pay hSt (payload_fromPayload d hd)) hMv ?_
  refine hS.mono fun k hm => ?_
  refine Matrix.ext fun i j' => ?_
  exact (pure_coeff_eq_zero' (hm i j')).symm

lemma isUnit_ofMatrix_of_isUnit {M : HMatrix S S K} (h : IsUnit M) :
    IsUnit (Op.ofMatrix (G := G) M) := h.map ofMatrixHom

lemma ofMatrix_isUnit_iff {M : HMatrix S S K} :
    IsUnit (Op.ofMatrix (G := G) M) ↔ IsUnit M := by
  constructor
  · intro hu
    have hp : (Op.ofMatrix (G := G) M).Pure := pure_ofMatrix M
    obtain ⟨N, hN⟩ := pure_ofMatrix_extract (pure_inverse hp)
    have hinj : ∀ {A B : HMatrix S S K}, Op.ofMatrix (G := G) A = Op.ofMatrix B → A = B := by
      intro A B hAB
      obtain ⟨j, α, _, _, av, bv, hSt, _, _, hA, hB⟩ := hmat_repr2 A B
      have hev := op_of_repr_ext (OpExt.ofMatrix_pay hSt hA) (OpExt.ofMatrix_pay hSt hB) hAB
      have hp' : payload A = payload B := by
        rw [hA, hB]
        refine geq.mpr (hev.mono fun k hk => ?_)
        have : av k = bv k := by
          ext i j'
          have := congrArg (fun m => (m i j').coeff 1) hk
          simpa [Matrix.map_apply] using this
        dsimp only; rw [this]
      exact (HMatrix S S K).store.injective (Subtype.ext hp')
    refine isUnit_iff_exists.mpr ⟨N, ?_, ?_⟩
    · apply hinj; rw [ofMatrix_mul, hN, Ring.mul_inverse_cancel _ hu, ofMatrix_one]
    · apply hinj; rw [ofMatrix_mul, hN, Ring.inverse_mul_cancel _ hu, ofMatrix_one]
  · exact isUnit_ofMatrix_of_isUnit

private lemma arr_repr (fn : Arr S (fixed G)) :
    ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (gv : ∀ k, α k → G),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = pay j fv ∧
      payload (inferInstance : HIdx S).idxDec = pay j dv ∧ payload fn = pay j gv := by
  obtain ⟨j0, α0, fv0, dv0, _, hS0, hF0, hD0, _⟩ := op_repr1 (0 : Op S ℚ G)
  have hT : (Arr S (fixed G)).token = g j0 (fun k => α0 k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨r, gv, hgv⟩ := exists_pay ((tok_payload fn).trans hT)
  exact ⟨r.stage, fun k => α0 (r k), fun k => fv0 (r k), fun k => dv0 (r k), gv,
    hS0.trans (g_reidx r α0).symm, hF0.trans (pay_reidx r fv0).symm,
    hD0.trans (pay_reidx r dv0).symm, hgv.symm⟩

private lemma arr_repr2 (fn₁ fn₂ : Arr S (fixed G)) :
    ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (g₁ g₂ : ∀ k, α k → G),
      S.token = g j α ∧ payload (inferInstance : HIdx S).idxFin = pay j fv ∧
      payload (inferInstance : HIdx S).idxDec = pay j dv ∧
      payload fn₁ = pay j g₁ ∧ payload fn₂ = pay j g₂ := by
  obtain ⟨j1, α1, fv1, dv1, g1, hS1, hF1, hD1, h1⟩ := arr_repr fn₁
  have hT1 : (Arr S (fixed G)).token = g j1 (fun k => α1 k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS1]; rfl
  obtain ⟨r, g2, h2⟩ := exists_pay ((tok_payload fn₂).trans hT1)
  exact ⟨r.stage, fun k => α1 (r k), fun k => fv1 (r k), fun k => dv1 (r k),
    fun k => g1 (r k), g2,
    hS1.trans (g_reidx r α1).symm, hF1.trans (pay_reidx r fv1).symm,
    hD1.trans (pay_reidx r dv1).symm, h1.trans (pay_reidx r g1).symm, h2.symm⟩

lemma control_integral (fn : Arr S (fixed G)) : (Op.control (K := K) fn).Integral := by
  obtain ⟨j, α, _, dv, gv, hSt, _, hD, hG⟩ := arr_repr fn
  rw [OpExt.integral_iff_pay hSt (OpExt.control_pay hSt hD hG)]
  refine Eventually.of_forall fun k i j' g => ?_
  letI := dv k
  rw [Matrix.diagonal_apply]
  split_ifs
  · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  · simp [isIntegral_zero]

lemma control_integralAt {p : Nat.Primes} (v : FinEmb K p) (fn : Arr S (fixed G)) :
    (Op.control (K := K) fn).IntegralAt v :=
  integral_to_integralAt v (control_integral fn)

lemma control_mul (fn₁ fn₂ : Arr S (fixed G))
    {j : Stage} {α : Sample → Type} {fv : ∀ k, Fintype (α k)} {dv : ∀ k, DecidableEq (α k)}
    {g₁ g₂ : ∀ k, α k → G} {fn₁₂ : Arr S (fixed G)}
    (hSt : S.token = g j α) (hF : payload (inferInstance : HIdx S).idxFin = pay j fv)
    (hD : payload (inferInstance : HIdx S).idxDec = pay j dv)
    (h₁ : payload fn₁ = pay j g₁) (h₂ : payload fn₂ = pay j g₂)
    (h₁₂ : payload fn₁₂ = pay j (fun k i => g₁ k i * g₂ k i)) :
    Op.control (K := K) fn₁₂ = Op.control fn₁ * Op.control fn₂ := by
  refine op_eq_of_pay (OpExt.control_pay hSt hD h₁₂)
    (OpExt.mul_pay hSt hF hD (OpExt.control_pay hSt hD h₁) (OpExt.control_pay hSt hD h₂)) ?_
  refine Eventually.of_forall fun k => ?_
  letI := fv k; letI := dv k
  simp [Matrix.diagonal_mul_diagonal, MonoidAlgebra.single_mul_single]

lemma control_const {j0 : Stage} {α0 : Sample → Type} (g₀ : G)
    (hS0 : S.token = g j0 α0) (fn : Arr S (fixed G))
    (hfn : payload fn = pay j0 (fun k (_ : α0 k) => g₀)) :
    Op.control (K := K) fn = Op.gate g₀ := by
  obtain ⟨j, α, _, dv, gv, hSt, _, hD, hG⟩ := arr_repr fn
  let jj := j.joint j0
  let r1 := Reidx.grow (Stage.le_joint_left j j0)
  let r2 := Reidx.grow (Stage.le_joint_right j j0)
  have heq := pay_heq_of_eq (hG.symm.trans hfn)
  have hSt' : S.token = g jj (fun k => α (r1 k)) := hSt.trans (g_reidx r1 α).symm
  have hD' : payload (inferInstance : HIdx S).idxDec = pay jj (fun k => dv (r1 k)) :=
    hD.trans (pay_reidx r1 dv).symm
  have hG' : payload fn = pay jj (fun k => gv (r1 k)) := hG.trans (pay_reidx r1 gv).symm
  refine op_eq_of_pay (OpExt.control_pay hSt' hD' hG') (OpExt.gate_pay hSt' hD' g₀) ?_
  have hαeq := g_type_eq (hSt.symm.trans hS0)
  refine (hαeq.and heq).mono fun k ⟨ha, _, hg⟩ => ?_
  letI := dv (r1 k)
  refine Matrix.ext fun i j' => ?_
  have hgi : gv (r1 k) i = g₀ := by
    have : ∀ (β : Type) (e : α (r1 k) = β) (f₁ : α (r1 k) → G) (f₂ : β → G),
        HEq f₁ f₂ → (∀ x, f₂ x = g₀) → ∀ x, f₁ x = g₀ := fun _ e _ _ hf hf2 x => by
      subst e; cases eq_of_heq hf; exact hf2 x
    exact this _ ha _ _ hg (fun _ => rfl) i
  simp [Matrix.diagonal_apply, hgi]

lemma isUnit_control (fn : Arr S (fixed G)) : IsUnit (Op.control (K := K) fn) := by
  obtain ⟨j, α, fv, dv, gv, hSt, hF, hD, hG⟩ := arr_repr fn
  have hT : (Arr S (fixed G)).token = g j (fun k => α k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hSt]; rfl
  let d := pay j (fun k i => (gv k i)⁻¹)
  let fn' : Arr S (fixed G) := fromPayload _ d ((tok_pay ..).trans hT.symm)
  have hG' : payload fn' = pay j (fun k i => (gv k i)⁻¹) := payload_fromPayload d _
  have h1 : Op.control (K := K) fn * Op.control fn' = 1 := by
    refine op_eq_of_pay
      (OpExt.mul_pay hSt hF hD (OpExt.control_pay hSt hD hG) (OpExt.control_pay hSt hD hG'))
      (OpExt.one_pay hSt hD) (Eventually.of_forall fun k => ?_)
    letI := fv k; letI := dv k
    refine Matrix.ext fun i j' => ?_
    by_cases h : i = j' <;>
      simp [Matrix.diagonal_apply, h, MonoidAlgebra.single_mul_single, Matrix.one_apply,
        MonoidAlgebra.one_def]
  have h2 : Op.control (K := K) fn' * Op.control fn = 1 := by
    refine op_eq_of_pay
      (OpExt.mul_pay hSt hF hD (OpExt.control_pay hSt hD hG') (OpExt.control_pay hSt hD hG))
      (OpExt.one_pay hSt hD) (Eventually.of_forall fun k => ?_)
    letI := fv k; letI := dv k
    refine Matrix.ext fun i j' => ?_
    by_cases h : i = j' <;>
      simp [Matrix.diagonal_apply, h, MonoidAlgebra.single_mul_single, Matrix.one_apply,
        MonoidAlgebra.one_def]
  exact isUnit_iff_exists.mpr ⟨Op.control fn', h1, h2⟩

lemma control_mask_commute (fn : Arr S (fixed G)) (p : IPred S) :
    Commute (Op.control (K := K) fn) (Op.mask p) := by
  obtain ⟨j1, α1, fv1, dv1, gv1, hS1, hF1, hD1, hG1⟩ := arr_repr fn
  have hP1 : (IPred S).token = g j1 (fun k => α1 k → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, hS1]; rfl
  obtain ⟨r, pv, hpv⟩ := exists_pay ((tok_payload p).trans hP1)
  have hSt : S.token = g r.stage (fun k => α1 (r k)) := hS1.trans (g_reidx r α1).symm
  have hF : payload (inferInstance : HIdx S).idxFin = pay r.stage (fun k => fv1 (r k)) :=
    hF1.trans (pay_reidx r fv1).symm
  have hD : payload (inferInstance : HIdx S).idxDec = pay r.stage (fun k => dv1 (r k)) :=
    hD1.trans (pay_reidx r dv1).symm
  have hG : payload fn = pay r.stage (fun k => gv1 (r k)) := hG1.trans (pay_reidx r gv1).symm
  show Op.control fn * Op.mask p = Op.mask p * Op.control fn
  refine op_eq_of_pay
    (OpExt.mul_pay hSt hF hD (OpExt.control_pay hSt hD hG) (OpExt.mask_pay hSt hD hpv.symm))
    (OpExt.mul_pay hSt hF hD (OpExt.mask_pay hSt hD hpv.symm) (OpExt.control_pay hSt hD hG)) ?_
  refine Eventually.of_forall fun k => ?_
  letI := fv1 (r k); letI := dv1 (r k)
  refine Matrix.ext fun i j' => ?_
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j'
  · subst h; by_cases hp : pv k i <;> simp [hp]
  · simp [h]

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
