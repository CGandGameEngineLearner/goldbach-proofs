import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureLowerWaveEV1
import Conjectures.Bsd.ClosureExportRadcomQmatRen
import Conjectures.Bsd.ClosureExportRadcomQmatRen2

/-!
# Diagonal chart reflection theory (`L-bsd-wavee-p347-diagonal-chart-refl`)

Ported with Apache-2.0 attribution from `openai/math` at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:
- `lean/OAI/NumberTheory/BSD/RADCOM/C06/Diagonal/Chart.lean`
- `lean/OAI/NumberTheory/BSD/RADCOM/HMat/DetBlock.lean`

Reuses verified `ClosureExportRadcomQmatRen.Chart`, `ClosureExportRadcomQmatRen2.Chart2`,
`ClosureExportRadcomQmatRen2.HMat2`, and `ClosureExportRadcomQmatRen2.RenBasic2`, and proves
`Conjectures.Bsd.LowerWaveEV1.DiagonalChartReflectionTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.WaveeP347DiagonalChartReflAux

open scoped Quaternion Classical BigOperators
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (WallDom qRat)
open Conjectures.Bsd.SeedC06
open Conjectures.Bsd.SeedC06.Diagonal
open Conjectures.Bsd.LowerWaveEV1

/-! ### Small QMat / HMat helpers -/

private lemma qmat_ext_row {ι κ : Type} {A B : QMat ι κ}
    (h : ∀ i : ι, QMat.unitRow i * A = QMat.unitRow i * B) : A = B := by
  apply QMat.ext
  intro i j
  have hij := congrFun (congrFun (congrArg QMat.toMatrix (h i)) ()) j
  simpa only [QMat.unitRow_mul_apply] using hij

private lemma gdet_eq_one_of_involution {ι : Type} [Finite ι] {M : QMat ι ι}
    (h : M * M = 1) : M.gdet = 1 := by
  have h' := congrArg QMat.gdet h
  rw [QMat.gdet_mul, QMat.gdet_one] at h'
  nlinarith [M.gdet_nonneg]

private lemma gdet_adj_eq_one_of_involution {ι : Type} [Finite ι] {M : QMat ι ι}
    (h : M * M = 1) : M.adj.gdet = 1 := by
  apply gdet_eq_one_of_involution
  rw [← QMat.adj_mul, h, QMat.adj_one]

private lemma quad_pull {ι κ : Type} (A : HMat ι) (M : QMat ι κ) (x : QCol κ) :
    (A.pull M).quad x = A.quad (M * x) := by
  unfold HMat.quad
  simp [HMat.mat_pull, QMat.adj_mul, QMat.mul_assoc]

private lemma quad_push {ι κ : Type} (A : HMat ι) (M : QMat κ ι) (x : QCol κ) :
    (A.push M).quad x = A.quad (M.adj * x) := by
  rw [← HMat.pull_adj, quad_pull]

private lemma posDef_pull_of_inv {ι κ : Type} [Finite ι] [Finite κ]
    {A : HMat ι} {M : QMat ι κ} {N : QMat κ ι}
    (hMN : M * N = 1) (hNM : N * M = 1) :
    (A.pull M).PosDef ↔ A.PosDef := by
  constructor
  · intro h x hx
    have hNx : N * x ≠ 0 := by
      intro h0
      apply hx
      calc x = 1 * x := (QMat.one_mul x).symm
        _ = (M * N) * x := by rw [hMN]
        _ = M * (N * x) := QMat.mul_assoc M N x
        _ = M * (0 : QCol κ) := by rw [h0]
        _ = 0 := QMat.mul_zero M
    have hq := h hNx
    rw [quad_pull, ← QMat.mul_assoc, hMN, QMat.one_mul] at hq
    exact hq
  · intro h x hx
    have hMx : M * x ≠ 0 := by
      intro h0
      apply hx
      calc x = 1 * x := (QMat.one_mul x).symm
        _ = (N * M) * x := by rw [hNM]
        _ = N * (M * x) := QMat.mul_assoc N M x
        _ = N * (0 : QCol ι) := by rw [h0]
        _ = 0 := QMat.mul_zero N
    rw [quad_pull]
    exact h hMx

private lemma detP_pull_of_involution {ι : Type} [Finite ι] (A : HMat ι) {M : QMat ι ι}
    (h : M * M = 1) : (A.pull M).detP = A.detP := by
  have hpd : (A.pull M).PosDef ↔ A.PosDef := posDef_pull_of_inv h h
  by_cases ha : A.PosDef
  · rw [(hpd.mpr ha).detP_eq, ha.detP_eq]
    change (M.adj * A.mat * M).gdet = A.mat.gdet
    rw [QMat.gdet_mul, QMat.gdet_mul, gdet_adj_eq_one_of_involution h,
      gdet_eq_one_of_involution h, one_mul, mul_one]
  · rw [HMat.detP_of_not_posDef (mt hpd.mp ha), HMat.detP_of_not_posDef ha]

private lemma detP_push_of_equiv {ι κ : Type} [Finite ι] [Finite κ] (A : HMat ι) (e : κ ≃ ι) :
    (A.push (QMat.select e)).detP = A.detP := by
  let P : QMat κ ι := QMat.select e
  have hPP' : P * P.adj = 1 := QMat.select_mul_adj e.injective
  have hP'P : P.adj * P = 1 := by
    let := Fintype.ofFinite ι
    have h1 : P.adj * P = QMat.diagId (Finset.univ : Finset ι) :=
      QMat.adj_mul_select e.injective (by rw [Finset.coe_univ, e.surjective.range_eq])
    rw [h1]
    apply QMat.ext
    intro i j
    by_cases h : i = j <;> simp [QMat.diagId, QMat.one_apply, h]
  have hpd : (A.push P).PosDef ↔ A.PosDef := by
    rw [← HMat.pull_adj]
    exact posDef_pull_of_inv hP'P hPP'
  by_cases ha : A.PosDef
  · rw [(hpd.mpr ha).detP_eq, ha.detP_eq]
    let eL : QCol ι ≃ₗ[ℝ] QCol κ :=
      LinearEquiv.ofLinearMap (QMat.colMap P) (QMat.colMap P.adj)
        (LinearMap.ext fun x => by
          change P * (P.adj * x) = x
          rw [← QMat.mul_assoc, hPP', QMat.one_mul])
        (LinearMap.ext fun x => by
          change P.adj * (P * x) = x
          rw [← QMat.mul_assoc, hP'P, QMat.one_mul])
    have hconj : QMat.colMap (P * A.mat * P.adj) =
        eL.toLinearMap ∘ₗ QMat.colMap A.mat ∘ₗ eL.symm.toLinearMap := by
      apply LinearMap.ext
      intro x
      change (P * A.mat * P.adj) * x = P * (A.mat * (P.adj * x))
      simp only [QMat.mul_assoc]
    change (P * A.mat * P.adj).gdet = A.mat.gdet
    unfold QMat.gdet
    rw [hconj, LinearMap.det_conj]
  · rw [HMat.detP_of_not_posDef (mt hpd.mp ha), HMat.detP_of_not_posDef ha]

private lemma quad_unitCol {ι : Type} (A : HMat ι) (i : ι) :
    A.quad (QMat.unitCol i) = A.diagonal i := by
  unfold HMat.quad HMat.diagonal
  rw [QMat.adj_unitCol]
  have hmul : QMat.unitRow i * A.mat * QMat.unitCol i = QMat.scalar (A i i) := by
    apply QMat.ext
    intro u v
    cases u; cases v
    rw [QMat.mul_unitCol_apply, QMat.unitRow_mul_apply]
    simp [QMat.scalar]
  rw [hmul, QMat.tr_scalar]

private lemma entriesIn_unitRow {ι : Type} (i : ι) :
    (QMat.unitRow i).EntriesIn qRat := by
  intro u j
  rw [QMat.unitRow_apply]
  split
  · exact one_mem _
  · exact zero_mem _

private lemma entriesIn_sub {ι κ : Type} {S : Type} [SetLike S ℍ] [SubringClass S ℍ]
    {u : S} {A B : QMat ι κ} (hA : A.EntriesIn u) (hB : B.EntriesIn u) :
    (A - B).EntriesIn u := fun i j => sub_mem (hA i j) (hB i j)

private lemma unitRow_ne_zero {ι : Type} (i : ι) : (QMat.unitRow i) ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrArg QMat.toMatrix h) ()) i
  simp [QMat.unitRow_apply] at this

/-! ### Fields 5, 6, 7: `delta_ray`, `det_pull_refl`, `thin_back_det_zero` -/

private theorem delta_ray_aux (g : Chart) {i : ℕ} (hi : i ∈ g.l) :
    (WallDom.rat (g.l ∪ g.r)).Ray (chartDelta g i) := by
  change (g.delta i).Cols (g.l ∪ g.r) ∧ (g.delta i).EntriesIn qRat ∧ g.delta i ≠ 0
  have hcol : (QMat.unitRow i).Cols g.l := QMat.cols_unitRow hi
  have hmul := g.mul_J_left hcol
  refine ⟨?_, ?_, ?_⟩
  · change (QMat.unitRow i * g.J).Cols (g.l ∪ g.r)
    rw [hmul]
    exact ((g.rows.adj.mono Finset.subset_union_right).mul _).sub
      (hcol.mono Finset.subset_union_left)
  · change (QMat.unitRow i * g.J).EntriesIn qRat
    rw [hmul]
    exact entriesIn_sub ((entriesIn_unitRow i).mul g.rat.adj) (entriesIn_unitRow i)
  · intro he
    apply unitRow_ne_zero i
    have h1 := g.delta_J hi
    rw [he, QMat.zero_mul] at h1
    exact h1.symm

private lemma row_invol (g : Chart) {p : Finset ℕ} (hp : g.Scope p) {i : ℕ}
    (hi : i ∈ g.l ∪ p) :
    (QMat.unitRow i * g.J).Cols (g.l ∪ p) ∧ QMat.unitRow i * g.J * g.J = QMat.unitRow i := by
  rcases Finset.mem_union.mp hi with h | h
  · have hray := delta_ray_aux g h
    exact ⟨hray.1.mono (Finset.union_subset_union_right hp.lower), g.delta_J h⟩
  · rw [g.mul_J (QMat.cols_unitRow (hp.upper h))]
    exact ⟨QMat.cols_unitRow hi, g.mul_J (QMat.cols_unitRow (hp.upper h))⟩

private lemma unitRow_pick {s : Finset ℕ} (i : s) :
    QMat.unitRow i * QMat.pick s = QMat.unitRow (i : ℕ) := by
  apply QMat.ext
  intro u j
  rw [QMat.unitRow_mul_apply]
  simp [QMat.pick, QMat.select_apply, QMat.unitRow_apply, eq_comm]

private lemma J_invol (g : Chart) {p : Finset ℕ} (hp : g.Scope p) :
    let M := QMat.pick (g.l ∪ p) * g.J * (QMat.pick (g.l ∪ p)).adj
    M * M = 1 := by
  dsimp only
  apply qmat_ext_row
  intro i
  obtain ⟨hc, hin⟩ := row_invol g hp i.property
  simp only [← QMat.mul_assoc, unitRow_pick]
  rw [QMat.mul_assoc _ (QMat.pick _).adj, QMat.adj_mul_pick, hc.mul_diagId, hin,
    ← unitRow_pick i, QMat.mul_assoc, QMat.pick_mul_adj, QMat.mul_one]

private theorem det_pull_refl_aux (g : Chart) {p : Finset ℕ} {A : HMat ℕ}
    (hp : g.Scope p) (ha : A.On (g.l ∪ p)) :
    ((A.pull (chartRefl g)).restr (g.l ∪ p)).detP = (A.restr (g.l ∪ p)).detP := by
  change ((A.pull g.J).restr (g.l ∪ p)).detP = (A.restr (g.l ∪ p)).detP
  let M := QMat.pick (g.l ∪ p) * g.J * (QMat.pick (g.l ∪ p)).adj
  have e : (A.pull g.J).restr (g.l ∪ p) = (A.restr (g.l ∪ p)).pull M := by
    rw [HMat.restr_eq, ← HMat.pull_adj]
    dsimp only [M]
    rw [HMat.pull_mul, HMat.pull_mul, ha.restr_pull_pick]
  rw [e]
  exact detP_pull_of_involution (A.restr (g.l ∪ p)) (J_invol g hp)

private lemma adj_pick_mul_unitCol {s : Finset ℕ} (i : s) :
    (QMat.pick s).adj * QMat.unitCol i = QMat.unitCol (i : ℕ) := by
  rw [← QMat.adj_adj ((QMat.pick s).adj * QMat.unitCol i), QMat.adj_mul,
    QMat.adj_adj, QMat.adj_unitCol, unitRow_pick, QMat.adj_unitRow]

private lemma diagonal_eq_zero_of_on {A : HMat ℕ} {s : Finset ℕ} (ha : A.On s)
    {i : ℕ} (hi : i ∉ s) : A.diagonal i = 0 := by
  have h0 : A.mat i i = 0 := by
    by_contra hne
    exact hi (ha.1 hne)
  unfold HMat.diagonal
  change (A.mat i i).re = 0
  rw [h0]
  rfl

private theorem thin_back_det_zero_aux (g : Chart) {i : ℕ} {A b : HMat ℕ}
    {s : Finset ℕ} (n : ℕ) (hi : i ∈ g.l) (his : i ∈ s)
    (ha : A.On g.env) (hb : b.On g.env) :
    ((b + (Diagonal.thin g.l n + A - Diagonal.eps n • (chartDelta g i).sq).pull
      (chartRefl g)).restr s).detP = 0 := by
  have hrefl : chartRefl g = g.J := rfl
  have hdelta : chartDelta g i = g.delta i := rfl
  rw [hrefl, hdelta]
  apply HMat.detP_of_not_posDef
  intro hpd
  let x : QCol s := QMat.unitCol ⟨i, his⟩
  have hx : x ≠ 0 := by
    intro h0
    have := congrFun (congrFun (congrArg QMat.toMatrix h0) ⟨i, his⟩) ()
    simp [x, QMat.unitCol_apply] at this
  have hpos := hpd hx
  rw [HMat.restr_eq, quad_push, adj_pick_mul_unitCol] at hpos
  have hi' : i ∉ g.env := Finset.disjoint_left.mp g.disj hi
  have hb0 : b.quad (QMat.unitCol i) = 0 := by
    rw [quad_unitCol, diagonal_eq_zero_of_on hb hi']
  have hA0 : A.quad (QMat.unitCol i) = 0 := by
    rw [quad_unitCol, diagonal_eq_zero_of_on ha hi']
  have hthin : (Diagonal.thin g.l n).quad (QMat.unitCol i) = Diagonal.eps n := by
    rw [Diagonal.thin, HMat.smul_quad, quad_unitCol]
    unfold HMat.diagonal HMat.diagId
    simp [QMat.diagId, hi]
  have hsq : ((g.delta i).sq.pull g.J).quad (QMat.unitCol i) = 1 := by
    have hpull : (g.delta i).sq.pull g.J = (QMat.unitRow i).sq := by
      apply HMat.ext
      change g.J.adj * ((g.delta i).adj * g.delta i) * g.J =
        (QMat.unitRow i).adj * QMat.unitRow i
      rw [← QMat.mul_assoc g.J.adj, ← QMat.adj_mul, QMat.mul_assoc (g.delta i * g.J).adj,
        g.delta_J hi]
    rw [hpull, quad_unitCol]
    unfold HMat.diagonal
    change (((QMat.unitRow i).adj * QMat.unitRow i) i i).re = 1
    rw [QMat.adj_unitRow]
    have hm : (QMat.unitCol i * QMat.unitRow i) i i = 1 := by
      rw [QMat.mul_apply_fintype]
      simp [QMat.unitCol_apply, QMat.unitRow_apply]
    rw [hm]
    simp
  have hpull_add :
      ((Diagonal.thin g.l n + A - Diagonal.eps n • (g.delta i).sq).pull g.J).quad (QMat.unitCol i) =
      (Diagonal.thin g.l n).quad (g.J * QMat.unitCol i) +
      A.quad (g.J * QMat.unitCol i) -
      Diagonal.eps n * ((g.delta i).sq.pull g.J).quad (QMat.unitCol i) := by
    rw [quad_pull, HMat.sub_quad, HMat.add_quad, HMat.smul_quad]
    rw [← quad_pull (g.delta i).sq]
  have hneg_quad : ∀ (M : HMat ℕ) (v : QCol ℕ), M.quad (-v) = M.quad v := fun M v => by
    unfold HMat.quad
    simp [QMat.adj_neg]
  rw [HMat.add_quad, hb0, zero_add, hpull_add, g.J_col hi, hneg_quad, hneg_quad,
    hthin, hA0, hsq] at hpos
  linarith

/-! ### Field 8: `coord_profile_det` via block-shear diagonalization -/

private def sumDiagMat {ι : Type} [Finite ι] (B : HMat ι) (r : ℝ) :
    HMat (ι ⊕ Unit) where
  mat := QMat.ofMatrix (Matrix.of fun p q =>
    match p, q with
    | .inl j, .inl k => B j k
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
    | .inr _, .inr _ => (r : ℍ))
  adj_mat := by
    apply QMat.ext
    intro p q
    cases p <;> cases q <;> simp [QMat.adj_apply, HMat.star_apply]

private lemma sumDiagMat_quad {ι : Type} [Finite ι] (B : HMat ι) (r : ℝ)
    (z : QCol (ι ⊕ Unit)) :
    let v : QCol ι := QMat.ofMatrix (Matrix.of fun j u => z (.inl j) u)
    let c : ℍ := z (.inr ()) ()
    (sumDiagMat B r).quad z = B.quad v + r * (star c * c).re := by
  let := Fintype.ofFinite ι
  intro v c
  unfold HMat.quad
  rw [QMat.tr_fintype, QMat.tr_fintype]
  simp only [Fintype.sum_unique, QMat.mul_apply_fintype, QMat.adj_apply, Fintype.sum_sum_type,
    Fintype.sum_unique]
  have h1 :
      (∑ j : ι,
        star (z (.inl j) ()) *
          ((∑ k : ι, (sumDiagMat B r).mat (.inl j) (.inl k) * z (.inl k) ()) +
            (sumDiagMat B r).mat (.inl j) (.inr ()) * z (.inr ()) ()) +
        star (z (.inr ()) ()) *
          ((∑ k : ι, (sumDiagMat B r).mat (.inr ()) (.inl k) * z (.inl k) ()) +
            (sumDiagMat B r).mat (.inr ()) (.inr ()) * z (.inr ()) ())).re =
      (∑ j : ι, star (v j ()) * ∑ k : ι, B.mat j k * v k ()).re +
        (star c * ((r : ℍ) * c)).re := by
    have ha : ∀ j : ι,
        (sumDiagMat B r).mat (.inl j) (.inr ()) = 0 := fun _ => rfl
    have hb : ∀ k : ι,
        (sumDiagMat B r).mat (.inr ()) (.inl k) = 0 := fun _ => rfl
    have hc : (sumDiagMat B r).mat (.inr ()) (.inr ()) = (r : ℍ) := rfl
    have hd : ∀ j k : ι,
        (sumDiagMat B r).mat (.inl j) (.inl k) = B.mat j k := fun _ _ => rfl
    simp [ha, hb, hc, hd, v, c]
  have h2 : (star c * ((r : ℍ) * c)).re = r * (star c * c).re := by
    have hcomm : (r : ℍ) * c = r • c := by
      ext <;> simp
    rw [hcomm, mul_smul_comm]
    simp
  have h3 :
      ((∑ j : ι, star (v j ()) * ∑ k : ι, B.mat j k * v k ()) : ℍ).re =
      ((∑ k : ι, (∑ j : ι, star (v j ()) * B.mat j k) * v k ()) : ℍ).re := by
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have h4 :
      (∑ k : ι ⊕ Unit, (∑ j : ι ⊕ Unit, star (z j ()) * (sumDiagMat B r).mat j k) * z k ()) =
      (∑ j : ι ⊕ Unit, star (z j ()) * ∑ k : ι ⊕ Unit, (sumDiagMat B r).mat j k * z k ()) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [show (∑ k : ι, (∑ j : ι, star (v j ()) * B.mat j k) * v k ()).re =
      (∑ j : ι, star (v j ()) * ∑ k : ι, B.mat j k * v k ()).re from h3.symm]
  have h5 :
      (∑ k : ι, (∑ j : ι, star (z (.inl j) ()) * (sumDiagMat B r).mat (.inl j) (.inl k) +
          star (z (.inr ()) ()) * (sumDiagMat B r).mat (.inr ()) (.inl k)) * z (.inl k) () +
        (∑ j : ι, star (z (.inl j) ()) * (sumDiagMat B r).mat (.inl j) (.inr ()) +
          star (z (.inr ()) ()) * (sumDiagMat B r).mat (.inr ()) (.inr ())) * z (.inr ()) ()).re =
      (∑ j : ι,
        star (z (.inl j) ()) *
          ((∑ k : ι, (sumDiagMat B r).mat (.inl j) (.inl k) * z (.inl k) ()) +
            (sumDiagMat B r).mat (.inl j) (.inr ()) * z (.inr ()) ()) +
        star (z (.inr ()) ()) *
          ((∑ k : ι, (sumDiagMat B r).mat (.inr ()) (.inl k) * z (.inl k) ()) +
            (sumDiagMat B r).mat (.inr ()) (.inr ()) * z (.inr ()) ())).re := by
    congr 1
    simpa [Fintype.sum_sum_type, Fintype.sum_unique] using h4
  rw [h5, h1, h2]

private lemma star_mul_self_re_pos {c : ℍ} (hc : c ≠ 0) : 0 < (star c * c).re := by
  cases c with
  | mk a b d f =>
    have h : (star (⟨a, b, d, f⟩ : ℍ) * ⟨a, b, d, f⟩).re = a ^ 2 + b ^ 2 + d ^ 2 + f ^ 2 := by
      simp
      ring
    rw [h]
    by_contra hle
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg f]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg f]
    have h3 : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg f]
    have h4 : f = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg f]
    subst h1; subst h2; subst h3; subst h4
    exact hc rfl

private lemma sumDiagMat_posDef_iff {ι : Type} [Finite ι] {B : HMat ι} (hB : B.PosDef) (r : ℝ) :
    (sumDiagMat B r).PosDef ↔ 0 < r := by
  constructor
  · intro hpd
    let z : QCol (ι ⊕ Unit) := QMat.unitCol (.inr ())
    have hz : z ≠ 0 := by
      intro h0
      have := congrFun (congrFun (congrArg QMat.toMatrix h0) (.inr ())) ()
      simp [z, QMat.unitCol_apply] at this
    have hpos := hpd hz
    rw [sumDiagMat_quad] at hpos
    have hv0 : (QMat.ofMatrix (Matrix.of fun j u => z (.inl j) u) : QCol ι) = 0 := by
      apply QMat.ext; intro j u; simp [z, QMat.unitCol_apply]
    have hc1 : z (.inr ()) () = 1 := by simp [z, QMat.unitCol_apply]
    rw [hv0, HMat.quad_zero, zero_add, hc1] at hpos
    simpa using hpos
  · intro hr z hz
    rw [sumDiagMat_quad]
    set v : QCol ι := QMat.ofMatrix (Matrix.of fun j u => z (.inl j) u)
    set c : ℍ := z (.inr ()) ()
    by_cases hv : v = 0
    · have hc : c ≠ 0 := by
        intro hc0
        apply hz
        apply QMat.ext
        intro p u
        cases u
        cases p with
        | inl j => exact congrFun (congrFun (congrArg QMat.toMatrix hv) j) ()
        | inr u => cases u; exact hc0
      rw [hv, HMat.quad_zero, zero_add]
      exact mul_pos hr (star_mul_self_re_pos hc)
    · have hBv : 0 < B.quad v := hB hv
      have hc0 : 0 ≤ (star c * c).re := by
        by_cases hc : c = 0
        · simp [hc]
        · exact (star_mul_self_re_pos hc).le
      nlinarith

private lemma gdet_scalar_real (r : ℝ) : (QMat.scalar (r : ℍ)).gdet = |r| := by
  let e : QCol Unit ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x => ![(x () ()).re, (x () ()).imI, (x () ()).imJ, (x () ()).imK]
      map_add' := fun x y => by
        ext i; fin_cases i <;> rfl
      map_smul' := fun a x => by
        ext i; fin_cases i <;> rfl
      invFun := fun f => QMat.scalar ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun x => by
        apply QMat.ext; intro u v; cases u; cases v
        dsimp only [QMat.scalar]
        cases x () ()
        rfl
      right_inv := fun f => by
        ext i; fin_cases i <;> rfl }
  have hcol : QMat.colMap (QMat.scalar (r : ℍ)) =
      r • (LinearMap.id : QCol Unit →ₗ[ℝ] QCol Unit) := by
    apply LinearMap.ext
    intro x
    apply QMat.ext
    intro u v
    cases u; cases v
    change (QMat.scalar (r : ℍ) * x) () () = r • x () ()
    rw [QMat.mul_apply_fintype]
    simp only [Fintype.sum_unique, QMat.scalar]
    ext <;> simp
  have hdim : Module.finrank ℝ (QCol Unit) = 4 :=
    e.finrank_eq.trans (Module.finrank_fin_fun ℝ)
  unfold QMat.gdet
  rw [hcol, LinearMap.det_smul, LinearMap.det_id, mul_one, hdim]
  have habs : |r ^ 4| = |r| ^ 4 := abs_pow r 4
  rw [habs, show |r| ^ 4 = (|r| ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg |r|),
    Real.sqrt_sq (abs_nonneg r)]

private lemma sumDiagMat_det {ι : Type} [Finite ι] (B : HMat ι) (r : ℝ) :
    (sumDiagMat B r).det = B.det * |r| := by
  let := Fintype.ofFinite ι
  let e : (QCol ι × QCol Unit) ≃ₗ[ℝ] QCol (ι ⊕ Unit) :=
    { toFun := fun p => QMat.ofMatrix (Matrix.of fun k u =>
        match k with
        | .inl j => p.1 j u
        | .inr v => p.2 v u)
      map_add' := fun p q => by apply QMat.ext; intro k u; cases k <;> rfl
      map_smul' := fun a p => by apply QMat.ext; intro k u; cases k <;> rfl
      invFun := fun z =>
        (QMat.ofMatrix (Matrix.of fun j u => z (.inl j) u),
         QMat.ofMatrix (Matrix.of fun v u => z (.inr v) u))
      left_inv := fun p => by
        cases p with
        | mk p1 p2 =>
          refine Prod.ext (QMat.ext fun j u => rfl) (QMat.ext fun v u => rfl)
      right_inv := fun z => by
        apply QMat.ext
        intro k u
        cases k <;> rfl }
  have hconj : QMat.colMap (sumDiagMat B r).mat =
      e.toLinearMap ∘ₗ
        (QMat.colMap B.mat).prodMap (QMat.colMap (QMat.scalar (r : ℍ))) ∘ₗ
        e.symm.toLinearMap := by
    apply LinearMap.ext
    intro z
    apply QMat.ext
    intro k u
    cases u
    cases k with
    | inl j =>
      change ((sumDiagMat B r).mat * z) (.inl j) () =
        (B.mat * QMat.ofMatrix (Matrix.of fun j' u' => z (.inl j') u')) j ()
      rw [QMat.mul_apply_fintype, QMat.mul_apply_fintype]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      have h0 : (sumDiagMat B r).mat (.inl j) (.inr ()) = 0 := rfl
      have h1 : ∀ k : ι, (sumDiagMat B r).mat (.inl j) (.inl k) = B.mat j k := fun _ => rfl
      simp [h0, h1]
    | inr v =>
      cases v
      change ((sumDiagMat B r).mat * z) (.inr ()) () =
        (QMat.scalar (r : ℍ) * QMat.ofMatrix (Matrix.of fun v' u' => z (.inr v') u')) () ()
      rw [QMat.mul_apply_fintype, QMat.mul_apply_fintype]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      have h0 : ∀ k : ι, (sumDiagMat B r).mat (.inr ()) (.inl k) = 0 := fun _ => rfl
      have h1 : (sumDiagMat B r).mat (.inr ()) (.inr ()) = (r : ℍ) := rfl
      simp [h0, h1, QMat.scalar]
  change (sumDiagMat B r).mat.gdet = B.mat.gdet * |r|
  rw [← gdet_scalar_real r]
  unfold QMat.gdet
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, abs_mul,
    Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]

private lemma sumDiagMat_detP {ι : Type} [Finite ι] {B : HMat ι} (hB : B.PosDef) (r : ℝ) :
    (sumDiagMat B r).detP = B.detP * max r 0 := by
  by_cases hr : 0 < r
  · rw [((sumDiagMat_posDef_iff hB r).mpr hr).detP_eq, hB.detP_eq, sumDiagMat_det,
      abs_of_pos hr, max_eq_left hr.le]
  · rw [HMat.detP_of_not_posDef (mt (sumDiagMat_posDef_iff hB r).mp hr),
      max_eq_right (not_lt.mp hr), mul_zero]

private lemma eq_coe_re_of_star_eq {q : ℍ} (h : star q = q) : q = (q.re : ℍ) := by
  cases q with
  | mk a b c d =>
    have hb : b = 0 := by
      have := congrArg (fun x : ℍ => x.imI) h; simp at this; linarith
    have hc : c = 0 := by
      have := congrArg (fun x : ℍ => x.imJ) h; simp at this; linarith
    have hd : d = 0 := by
      have := congrArg (fun x : ℍ => x.imK) h; simp at this; linarith
    subst hb; subst hc; subst hd
    rfl

private theorem coord_profile_det_aux {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (A : HMat ℕ) :
    ∃ a : ℝ, ∀ t : ℝ,
      ((A + t • (QMat.unitRow i).sq).restr s).detP =
        (A.restr (s.erase i)).detP * max (a + t) 0 := by
  let B : HMat (s.erase i) := A.restr (s.erase i)
  by_cases hB : B.PosDef
  · have hinj : Function.Injective (QMat.colMap B.mat) := by
      intro v₁ v₂ hv
      have h0 : B.mat * (v₁ - v₂) = 0 := by
        rw [QMat.mul_sub]
        exact sub_eq_zero.mpr hv
      by_contra hne
      have hsub : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
      have hpos := hB hsub
      have hq0 : B.quad (v₁ - v₂) = 0 := by
        unfold HMat.quad
        rw [QMat.mul_assoc, h0, QMat.mul_zero, QMat.tr_zero]
      linarith
    have hsurj : Function.Surjective (QMat.colMap B.mat) :=
      LinearMap.injective_iff_surjective.mp hinj
    let x : QCol (s.erase i) := QMat.ofMatrix (Matrix.of fun j _ => A j.1 i)
    obtain ⟨u, hu⟩ := hsurj x
    change B.mat * u = x at hu
    refine ⟨A.diagonal i - B.quad u, fun t => ?_⟩
    let e : (↥(s.erase i) ⊕ Unit) ≃ s :=
      { toFun := Sum.elim (fun j => ⟨j.1, (Finset.mem_erase.mp j.2).2⟩) (fun _ => ⟨i, hi⟩)
        invFun := fun j => if h : (j : ℕ) = i then .inr ()
          else .inl ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
        left_inv := by
          rintro (j | ⟨⟩)
          · simp [(Finset.mem_erase.mp j.2).1]
          · simp
        right_inv := by
          intro j
          dsimp only
          split
          · exact Subtype.ext (by symm; assumption)
          · rfl }
    let M : HMat s := (A + t • (QMat.unitRow i).sq).restr s
    let N : HMat (↥(s.erase i) ⊕ Unit) := M.push (QMat.select e)
    let S : QMat (↥(s.erase i) ⊕ Unit) (↥(s.erase i) ⊕ Unit) :=
      QMat.ofMatrix (Matrix.of fun p q =>
        match p, q with
        | .inl j, .inl k => if j = k then 1 else 0
        | .inr _, .inr _ => -1
        | _, _ => 0)
    let T : QMat (↥(s.erase i) ⊕ Unit) (↥(s.erase i) ⊕ Unit) :=
      QMat.ofMatrix (Matrix.of fun p q =>
        match p, q with
        | .inl j, .inl k => if j = k then 1 else 0
        | .inl j, .inr _ => -u j ()
        | .inr _, .inr _ => -1
        | .inr _, .inl _ => 0)
    have hSS : S * S = 1 := by
      apply QMat.ext
      intro p q
      rw [QMat.mul_apply_fintype]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      cases p <;> cases q <;> simp [S, QMat.one_apply]
    have hTT : T * T = 1 := by
      apply QMat.ext
      intro p q
      rw [QMat.mul_apply_fintype]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      cases p <;> cases q <;> simp [T, QMat.one_apply]
    let L := S * T
    have hL_apply : ∀ p q, L p q =
        match p, q with
        | .inl j, .inl k => if j = k then 1 else 0
        | .inl j, .inr _ => -u j ()
        | .inr _, .inr _ => 1
        | .inr _, .inl _ => 0 := by
      intro p q
      change (S * T) p q = _
      rw [QMat.mul_apply_fintype]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      cases p <;> cases q <;> simp [S, T]
    have hN_apply : ∀ p q, N.mat p q =
        match p, q with
        | .inl j, .inl k => B j k
        | .inl j, .inr _ => A j.1 i
        | .inr _, .inl k => A i k.1
        | .inr _, .inr _ => A i i + (t : ℍ) := by
      intro p q
      change (QMat.select e * M.mat * (QMat.select e).adj) p q = _
      rw [QMat.mul_adj_select_apply, QMat.select_mul_apply]
      change ((QMat.pick s * (A.mat + t • ((QMat.unitRow i).adj * QMat.unitRow i)) *
        (QMat.pick s).adj) (e p) (e q)) = _
      rw [QMat.mul_adj_pick_apply, QMat.pick_mul_apply]
      have hsq_ij : ∀ a b : ℕ, ((QMat.unitRow i).adj * QMat.unitRow i) a b =
          if a = i ∧ b = i then 1 else 0 := by
        intro a b
        rw [QMat.adj_unitRow, QMat.mul_apply_fintype, Fintype.sum_unique]
        by_cases ha : a = i <;> by_cases hb : b = i <;>
          simp [QMat.unitCol_apply, QMat.unitRow_apply, ha, hb]
      cases p with
      | inl j =>
        have hj : (j : ℕ) ≠ i := (Finset.mem_erase.mp j.2).1
        cases q with
        | inl k =>
          have hk : (k : ℕ) ≠ i := (Finset.mem_erase.mp k.2).1
          change A.mat j.1 k.1 + t • ((QMat.unitRow i).adj * QMat.unitRow i) j.1 k.1 =
            (QMat.pick (s.erase i) * A.mat * (QMat.pick (s.erase i)).adj) j k
          rw [hsq_ij, QMat.mul_adj_pick_apply, QMat.pick_mul_apply]
          simp [hj, hk]
        | inr v =>
          cases v
          change A.mat j.1 i + t • ((QMat.unitRow i).adj * QMat.unitRow i) j.1 i = A.mat j.1 i
          rw [hsq_ij]
          simp [hj]
      | inr v =>
        cases v
        cases q with
        | inl k =>
          have hk : (k : ℕ) ≠ i := (Finset.mem_erase.mp k.2).1
          change A.mat i k.1 + t • ((QMat.unitRow i).adj * QMat.unitRow i) i k.1 = A.mat i k.1
          rw [hsq_ij]
          simp [hk]
        | inr w =>
          cases w
          change A.mat i i + t • ((QMat.unitRow i).adj * QMat.unitRow i) i i = A.mat i i + (t : ℍ)
          rw [hsq_ij]
          have ht1 : t • (1 : ℍ) = (t : ℍ) := by ext <;> simp
          simp [ht1]
    have hu_entry : ∀ j : s.erase i, ∑ k : s.erase i, B.mat j k * u k () = A j.1 i := fun j => by
      have := congrFun (congrFun (congrArg QMat.toMatrix hu) j) ()
      rw [QMat.mul_apply_fintype] at this
      exact this
    have hu_adj_entry : ∀ k : s.erase i, ∑ j : s.erase i, star (u j ()) * B.mat j k = A i k.1 := fun k => by
      have h1 := congrArg star (hu_entry k)
      rw [star_sum] at h1
      have h2 : ∑ j : s.erase i, star (B.mat k j * u j ()) =
          ∑ j : s.erase i, star (u j ()) * B.mat j k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul, HMat.star_apply]
      rw [h2, HMat.star_apply] at h1
      exact h1
    have hpull_diag : N.pull L = sumDiagMat B (A.diagonal i - B.quad u + t) := by
      apply HMat.ext
      apply QMat.ext
      intro p q
      change (L.adj * N.mat * L) p q = (sumDiagMat B (A.diagonal i - B.quad u + t)).mat p q
      rw [QMat.mul_apply_fintype]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      have hLN : ∀ r c, (L.adj * N.mat) r c =
          match r, c with
          | .inl j, .inl k => B j k
          | .inl j, .inr _ => A j.1 i
          | .inr _, .inl k => 0
          | .inr _, .inr _ => A i i + (t : ℍ) - ∑ j : s.erase i, star (u j ()) * A j.1 i := by
        intro r c
        rw [QMat.mul_apply_fintype]
        simp only [Fintype.sum_sum_type, Fintype.sum_unique]
        cases r with
        | inl j =>
          cases c with
          | inl k =>
            simp [QMat.adj_apply, hL_apply, hN_apply, apply_ite star]
          | inr v =>
            cases v
            simp [QMat.adj_apply, hL_apply, hN_apply, apply_ite star]
        | inr v =>
          cases v
          cases c with
          | inl k =>
            simp only [QMat.adj_apply, hL_apply, hN_apply, star_neg, star_one, neg_mul,
              Finset.sum_neg_distrib, one_mul]
            rw [hu_adj_entry k, neg_add_cancel]
          | inr w =>
            cases w
            simp only [QMat.adj_apply, hL_apply, hN_apply, star_neg, star_one, neg_mul,
              Finset.sum_neg_distrib, one_mul, neg_add_eq_sub]
      cases p with
      | inl j =>
        cases q with
        | inl k =>
          simp [hLN, hL_apply, sumDiagMat]
        | inr v =>
          cases v
          simp only [hLN, hL_apply, sumDiagMat, mul_neg, Finset.sum_neg_distrib, mul_one]
          rw [hu_entry j, neg_add_cancel]
          rfl
      | inr v =>
        cases v
        cases q with
        | inl k =>
          simp [hLN, hL_apply, sumDiagMat]
        | inr w =>
          cases w
          simp only [hLN, hL_apply, zero_mul, Finset.sum_const_zero, zero_add, mul_one]
          change A i i + (t : ℍ) - ∑ j : s.erase i, star (u j ()) * A j.1 i =
            ((A.diagonal i - B.quad u + t : ℝ) : ℍ)
          have hAii : A i i = (A.diagonal i : ℍ) :=
            eq_coe_re_of_star_eq (HMat.star_apply A i i)
          have huA : ∑ j : s.erase i, star (u j ()) * A j.1 i = (B.quad u : ℍ) := by
            have hval : ∑ j : s.erase i, star (u j ()) * A j.1 i = (u.adj * B.mat * u) () () := by
              rw [QMat.mul_assoc, hu, QMat.mul_apply_fintype]
              simp [QMat.adj_apply, x]
            have hst : star ((u.adj * B.mat * u) () ()) = (u.adj * B.mat * u) () () := by
              have hhm : (u.adj * B.mat * u).adj = u.adj * B.mat * u := by
                simp [QMat.adj_mul, B.adj_mat, QMat.mul_assoc]
              have h1 := congrFun (congrFun (congrArg QMat.toMatrix hhm) ()) ()
              change ((u.adj * B.mat * u).adj) () () = (u.adj * B.mat * u) () () at h1
              rwa [QMat.adj_apply] at h1
            have hre : ((u.adj * B.mat * u) () ()).re = B.quad u := by
              unfold HMat.quad
              rw [QMat.tr_fintype, Fintype.sum_unique]
            rw [hval, eq_coe_re_of_star_eq hst, hre]
          rw [hAii, huA]
          push_cast
          abel
    have hdetP_N : (N.pull L).detP = N.detP := by
      dsimp only [L]
      rw [HMat.pull_mul, detP_pull_of_involution _ hTT, detP_pull_of_involution _ hSS]
    calc M.detP = N.detP := (detP_push_of_equiv M e).symm
      _ = (N.pull L).detP := hdetP_N.symm
      _ = (sumDiagMat B (A.diagonal i - B.quad u + t)).detP := by rw [hpull_diag]
      _ = B.detP * max (A.diagonal i - B.quad u + t) 0 := sumDiagMat_detP hB _
  · refine ⟨0, fun t => ?_⟩
    rw [HMat.detP_of_not_posDef hB, zero_mul]
    apply HMat.detP_of_not_posDef
    intro hpd
    apply hB
    intro v hv
    let w : QCol s := QMat.ofMatrix (Matrix.of fun j u =>
      if h : (j : ℕ) = i then 0 else v ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩ u)
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      apply QMat.ext
      intro j u
      have hj : (j : ℕ) ≠ i := (Finset.mem_erase.mp j.2).1
      have h1 := congrFun (congrFun (congrArg QMat.toMatrix h0) ⟨j.1, (Finset.mem_erase.mp j.2).2⟩) u
      simpa [w, hj] using h1
    have hpos := hpd hw
    have hquad_eq : ((A + t • (QMat.unitRow i).sq).restr s).quad w = B.quad v := by
      dsimp only [B]
      rw [HMat.restr_eq, HMat.restr_eq, quad_push, quad_push]
      have hpw : (QMat.pick s).adj * w = (QMat.pick (s.erase i)).adj * v := by
        apply QMat.ext
        intro k u
        rw [QMat.mul_apply_fintype, QMat.mul_apply_fintype]
        simp only [QMat.adj_apply, QMat.pick, QMat.select_apply, apply_ite star, star_one, star_zero]
        by_cases hk : k ∈ s.erase i
        · have hks : k ∈ s := (Finset.mem_erase.mp hk).2
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          rw [Finset.sum_eq_single (⟨k, hks⟩ : s), Finset.sum_eq_single (⟨k, hk⟩ : s.erase i)]
          · simp [w, hki]
          · intro b _ hb; have : (b : ℕ) ≠ k := fun h => hb (Subtype.ext h); simp [this]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro b _ hb; have : (b : ℕ) ≠ k := fun h => hb (Subtype.ext h); simp [this]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · have h1 : ∑ b : s, (if (b : ℕ) = k then (1 : ℍ) else 0) * w b u = 0 := by
            apply Finset.sum_eq_zero
            intro b _
            by_cases hb : (b : ℕ) = k
            · have hbi : (b : ℕ) = i := by
                by_contra hne
                exact hk (Finset.mem_erase.mpr ⟨hb ▸ hne, hb ▸ b.2⟩)
              simp [w, hbi]
            · simp [hb]
          have h2 : ∑ b : s.erase i, (if (b : ℕ) = k then (1 : ℍ) else 0) * v b u = 0 := by
            apply Finset.sum_eq_zero
            intro b _
            have hbk : (b : ℕ) ≠ k := fun h => hk (h ▸ b.2)
            simp [hbk]
          rw [h1, h2]
      have hsq0 : ((QMat.unitRow i).sq).quad ((QMat.pick (s.erase i)).adj * v) = 0 := by
        unfold HMat.quad
        have hzero : QMat.unitRow i * ((QMat.pick (s.erase i)).adj * v) = 0 := by
          apply QMat.ext
          intro u' v'
          rw [QMat.unitRow_mul_apply, QMat.mul_apply_fintype]
          apply Finset.sum_eq_zero
          intro b _
          have hbi : (b : ℕ) ≠ i := (Finset.mem_erase.mp b.2).1
          simp [QMat.adj_apply, QMat.pick, QMat.select_apply, hbi]
        rw [HMat.mat_sq, QMat.mul_assoc, QMat.mul_assoc, hzero, QMat.mul_zero, QMat.mul_zero, QMat.tr_zero]
      rw [hpw, HMat.add_quad, HMat.smul_quad, hsq0, mul_zero, add_zero]
    rwa [hquad_eq] at hpos

end Conjectures.Bsd.WaveeP347DiagonalChartReflAux

theorem Conjectures.Bsd.WaveeP347DiagonalChartRefl : (Conjectures.Bsd.LowerWaveEV1.DiagonalChartReflectionTheory) := by
  exact
    { pairable_chart := @Conjectures.Bsd.SeedC06.Diagonal.Pairable.chart
      mul_fold := @Conjectures.Bsd.SeedC06.Diagonal.Chart.mul_fold
      p_mul_fold := @Conjectures.Bsd.SeedC06.Diagonal.Chart.p_mul_fold
      delta_invol := @Conjectures.Bsd.SeedC06.Diagonal.Chart.delta_J
      delta_ray := @Conjectures.Bsd.WaveeP347DiagonalChartReflAux.delta_ray_aux
      det_pull_refl := @Conjectures.Bsd.WaveeP347DiagonalChartReflAux.det_pull_refl_aux
      thin_back_det_zero := @Conjectures.Bsd.WaveeP347DiagonalChartReflAux.thin_back_det_zero_aux
      coord_profile_det := @Conjectures.Bsd.WaveeP347DiagonalChartReflAux.coord_profile_det_aux }
