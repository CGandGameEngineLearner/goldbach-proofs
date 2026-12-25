import Conjectures.Bsd.ShaAvJetsComplete.M09bOpCore
import Conjectures.Bsd.ShaAvJetsComplete.M02bPlace

/-!
Pure-germ algebraic, support, pure, integral, `scalar`, `gate`, `mask`,
`ofMatrix`, and `Local` laws on `Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Op/{Algebra,Integral,Inverse,Support}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Pas
open Filter Classical

namespace OpAlg

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

/-! ## Equality from `pay` representations -/

lemma op_eq_of_pay {M N : Op S K G} {j : Stage} {α : Sample → Type}
    {mv nv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    (hM : payload M = pay j mv) (hN : payload N = pay j nv)
    (heq : ∀ᶠ k in base j, mv k = nv k) : M = N := by
  have hp : payload M = payload N := by
    rw [hM, hN]
    exact geq.mpr (heq.mono fun k hk => by dsimp only; rw [hk])
  exact (opObj S K G).store.injective (Subtype.ext hp)

lemma op_of_repr_ext {M N : Op S K G} {j : Stage} {α : Sample → Type}
    {mv nv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G)}
    (hM : payload M = pay j mv) (hN : payload N = pay j nv)
    (h : M = N) : ∀ᶠ k in base j, mv k = nv k := by
  have hp : pay j mv = pay j nv := hM.symm.trans ((congrArg payload h).trans hN)
  exact (geq.mp hp).mono fun k hk => by
    have : (⟨Matrix (α k) (α k) (MonoidAlgebra K G), mv k⟩ : D.{0}) =
        ⟨Matrix (α k) (α k) (MonoidAlgebra K G), nv k⟩ := hk
    exact eq_of_heq (by
      have h' : ∀ (a b : D.{0}), a = b → HEq a.val b.val := by rintro _ _ rfl; rfl
      exact h' _ _ hk)

/-! ## Matrix entrywise coefficient helpers -/

private lemma monoidAlg_coeff_mul_supp_set {s t : Set G} {x y : MonoidAlgebra K G}
    (hx : ∀ g, x.coeff g ≠ 0 → g ∈ s) (hy : ∀ g, y.coeff g ≠ 0 → g ∈ t)
    {g : G} (h : (x * y).coeff g ≠ 0) : ∃ a ∈ s, ∃ b ∈ t, a * b = g := by
  classical
  rw [MonoidAlgebra.mul_apply] at h
  obtain ⟨a, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, _, hb2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  dsimp only at hb2
  split_ifs at hb2 with he
  · exact ⟨a, hx a (left_ne_zero_of_mul hb2), b, hy b (right_ne_zero_of_mul hb2), he⟩
  · exact (hb2 rfl).elim

private lemma monoidAlg_coeff_mul_supp {t : Subgroup G} {x y : MonoidAlgebra K G}
    (hx : ∀ g, x.coeff g ≠ 0 → g ∈ t) (hy : ∀ g, y.coeff g ≠ 0 → g ∈ t)
    {g : G} (h : (x * y).coeff g ≠ 0) : g ∈ t := by
  obtain ⟨a, ha, b, hb, rfl⟩ := monoidAlg_coeff_mul_supp_set hx hy h
  exact t.mul_mem ha hb

private lemma monoidAlg_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra K G) (g : G) :
    (∑ k ∈ s, f k).coeff g = ∑ k ∈ s, (f k).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma mul_mem_subring {α : Type} [Fintype α] (R : Subring K)
    (A B : Matrix α α (MonoidAlgebra K G))
    (hA : ∀ i j g, (A i j).coeff g ∈ R) (hB : ∀ i j g, (B i j).coeff g ∈ R) :
    ∀ i j g, ((A * B) i j).coeff g ∈ R := by
  classical
  intro i j g
  rw [Matrix.mul_apply, monoidAlg_coeff_sum]
  refine sum_mem fun l _ => ?_
  rw [MonoidAlgebra.mul_apply]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  dsimp only
  split_ifs
  · exact mul_mem (hA i l a) (hB l j b)
  · exact zero_mem R

private def project_mat {α : Type} (t : Subgroup G) (M : Matrix α α (MonoidAlgebra K G)) :
    Matrix α α (MonoidAlgebra K G) :=
  M.map fun m => MonoidAlgebra.ofCoeff (m.coeff.filter (· ∈ t))

private lemma project_mat_one {α : Type} [DecidableEq α] (t : Subgroup G) :
    project_mat t (1 : Matrix α α (MonoidAlgebra K G)) = 1 := by
  classical
  ext i j g
  rw [project_mat, Matrix.map_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  by_cases hg : g ∈ t
  · rw [if_pos hg]
  · have hne : (1 : G) ≠ g := by rintro rfl; exact hg t.one_mem
    rw [if_neg hg, Matrix.one_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def, Finsupp.single_apply, hne]

private lemma project_mat_mul {α : Type} [Fintype α] {t : Subgroup G}
    {M N : Matrix α α (MonoidAlgebra K G)}
    (hM : ∀ i j g, (M i j).coeff g ≠ 0 → g ∈ t) :
    M * project_mat t N = project_mat t (M * N) := by
  classical
  have hcoeff : ∀ (X : Matrix α α (MonoidAlgebra K G)) (a b : α) (c : G),
      (project_mat t X a b).coeff c = if c ∈ t then (X a b).coeff c else 0 := by
    intro X a b c
    change (MonoidAlgebra.ofCoeff ((X a b).coeff.filter (· ∈ t))).coeff c = _
    rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  refine Matrix.ext fun i j => MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [hcoeff]
  change (∑ l : α, M i l * project_mat t N l j).coeff g =
    if g ∈ t then (∑ l : α, M i l * N l j).coeff g else 0
  rw [monoidAlg_coeff_sum, monoidAlg_coeff_sum]
  split_ifs with hg
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_left,
      Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hat : a ∈ t := hM i l a (Finsupp.mem_support_iff.mp ha)
    have hbt : a⁻¹ * g ∈ t := t.mul_mem (t.inv_mem hat) hg
    rw [hcoeff, if_pos hbt]
  · rw [Finset.sum_eq_zero]
    intro l _
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hat : a ∈ t := hM i l a (Finsupp.mem_support_iff.mp ha)
    have hbt : a⁻¹ * g ∉ t := fun hb => hg (by simpa using t.mul_mem hat hb)
    rw [hcoeff, if_neg hbt, mul_zero]

private lemma inv_mem_of_supp_subgroup {α : Type} [Fintype α] [DecidableEq α]
    {t : Subgroup G} {M : Matrix α α (MonoidAlgebra K G)}
    (hM : ∀ i j g, (M i j).coeff g ≠ 0 → g ∈ t)
    (i j : α) (g : G) (hne : ((Ring.inverse M) i j).coeff g ≠ 0) : g ∈ t := by
  by_cases hu : IsUnit M
  · have hfix : Ring.inverse M = project_mat t (Ring.inverse M) := by
      apply hu.mul_left_cancel
      rw [project_mat_mul hM, Ring.mul_inverse_cancel _ hu, project_mat_one]
    rw [hfix, project_mat, Matrix.map_apply, MonoidAlgebra.coeff_ofCoeff,
      Finsupp.filter_apply] at hne
    by_contra hnt
    exact hne (if_neg hnt)
  · rw [Ring.inverse_non_unit _ hu] at hne
    exact (hne (by simp)).elim

/-! ## `Supported`, `FiniteSupport`, `Pure` -/

lemma supported_mono {M : Op S K G} {s t : Set G} (h : M.Supported s) (hst : s ⊆ t) :
    M.Supported t := by
  obtain ⟨j, α, _, _, mv, hSt, _, _, hM⟩ := op_repr1 M
  rw [OpExt.supported_iff_pay s hSt hM] at h
  rw [OpExt.supported_iff_pay t hSt hM]
  exact h.mono fun k hk i j' g hg => hst (hk i j' g hg)

lemma supported_mul {s t : Set G} {M N : Op S K G}
    (hM : M.Supported s) (hN : N.Supported t) :
    (M * N).Supported {g | ∃ a ∈ s, ∃ b ∈ t, a * b = g} := by
  obtain ⟨j, α, fv, dv, mv, nv, hSt, hF, hD, hMv, hNv⟩ := op_repr2 M N
  rw [OpExt.supported_iff_pay _ hSt hMv] at hM
  rw [OpExt.supported_iff_pay _ hSt hNv] at hN
  rw [OpExt.supported_iff_pay _ hSt (OpExt.mul_pay hSt hF hD hMv hNv)]
  refine (hM.and hN).mono fun k ⟨hm, hn⟩ i j' g hg => ?_
  letI := fv k; letI := dv k
  rw [Matrix.mul_apply, monoidAlg_coeff_sum] at hg
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  exact monoidAlg_coeff_mul_supp_set (hm i l) (hn l j') hl

lemma supported_mul_subgroup {t : Subgroup G} {M N : Op S K G}
    (hM : M.Supported (t : Set G)) (hN : N.Supported (t : Set G)) :
    (M * N).Supported (t : Set G) := by
  refine supported_mono (supported_mul hM hN) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact t.mul_mem ha hb

lemma supported_add {t : Set G} {M N : Op S K G}
    (hM : M.Supported t) (hN : N.Supported t) : (M + N).Supported t := by
  obtain ⟨j, α, _, _, mv, nv, hSt, _, _, hMv, hNv⟩ := op_repr2 M N
  rw [OpExt.supported_iff_pay _ hSt hMv] at hM
  rw [OpExt.supported_iff_pay _ hSt hNv] at hN
  rw [OpExt.supported_iff_pay _ hSt (OpExt.add_pay hSt hMv hNv)]
  refine (hM.and hN).mono fun k ⟨hm, hn⟩ i j' g hg => ?_
  simp only [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hg
  by_cases h1 : (mv k i j').coeff g = 0
  · rw [h1, zero_add] at hg; exact hn i j' g hg
  · exact hm i j' g h1

lemma supported_neg {t : Set G} {M : Op S K G} (hM : M.Supported t) : (-M).Supported t := by
  obtain ⟨j, α, _, _, mv, hSt, _, _, hMv⟩ := op_repr1 M
  rw [OpExt.supported_iff_pay _ hSt hMv] at hM
  rw [OpExt.supported_iff_pay _ hSt (OpExt.neg_pay hSt hMv)]
  refine hM.mono fun k hm i j' g hg => ?_
  simp only [Matrix.neg_apply, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hg
  exact hm i j' g hg

lemma supported_sub {t : Set G} {M N : Op S K G}
    (hM : M.Supported t) (hN : N.Supported t) : (M - N).Supported t := by
  rw [sub_eq_add_neg]; exact supported_add hM (supported_neg hN)

lemma supported_zero (t : Set G) : (0 : Op S K G).Supported t := by
  obtain ⟨j, α, hSt⟩ := obj_single_tok S
  rw [OpExt.supported_iff_pay _ hSt (OpExt.zero_pay hSt)]
  exact Eventually.of_forall fun _ _ _ _ h => (h (by simp)).elim

lemma supported_one {t : Set G} (h1 : (1 : G) ∈ t) : (1 : Op S K G).Supported t := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  rw [OpExt.supported_iff_pay _ hSt (OpExt.one_pay hSt hD)]
  refine Eventually.of_forall fun k i j' g hg => ?_
  letI := dv k
  rw [Matrix.one_apply] at hg
  split_ifs at hg
  · simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
    split_ifs at hg with he
    · rw [← he]; exact h1
    · exact (hg rfl).elim
  · exact (hg (by simp)).elim

lemma supported_gate (g₀ : G) : (Op.gate (S := S) (K := K) g₀).Supported {g₀} := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  rw [OpExt.supported_iff_pay _ hSt (OpExt.gate_pay hSt hD g₀)]
  refine Eventually.of_forall fun k i j' g hg => ?_
  letI := dv k
  rw [Matrix.diagonal_apply] at hg
  split_ifs at hg
  · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
    split_ifs at hg with he
    · rw [← he]; rfl
    · exact (hg rfl).elim
  · exact (hg (by simp)).elim

lemma Supported.inverse {t : Subgroup G} {M : Op S K G} (hM : M.Supported (t : Set G)) :
    (Ring.inverse M).Supported (t : Set G) := by
  obtain ⟨j, α, fv, dv, mv, hSt, hF, hD, hMv⟩ := op_repr1 M
  have hS_supp := (OpExt.supported_iff_pay (t : Set G) hSt hMv).mp hM
  by_cases hu : IsUnit M
  · obtain ⟨N, hMN, hNM⟩ := isUnit_iff_exists.mp hu
    obtain ⟨j2, α2, fv2, dv2, mv2, nv2, hSt2, hF2, hD2, hMv2, hNv2⟩ := op_repr2 M N
    have hMN_ev := op_of_repr_ext (OpExt.mul_pay hSt2 hF2 hD2 hMv2 hNv2) (OpExt.one_pay hSt2 hD2) hMN
    have hNM_ev := op_of_repr_ext (OpExt.mul_pay hSt2 hF2 hD2 hNv2 hMv2) (OpExt.one_pay hSt2 hD2) hNM
    have hS2 := (OpExt.supported_iff_pay (t : Set G) hSt2 hMv2).mp hM
    have hinv_eq : Ring.inverse M = N := hu.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ hu, hMN])
    rw [hinv_eq, OpExt.supported_iff_pay (t : Set G) hSt2 hNv2]
    refine (hS2.and (hMN_ev.and hNM_ev)).mono fun k ⟨hm, hmn, hnm⟩ i j' g hg => ?_
    letI := fv2 k; letI := dv2 k
    have huk : IsUnit (mv2 k) := isUnit_iff_exists.mpr ⟨nv2 k, hmn, hnm⟩
    have hnk : nv2 k = Ring.inverse (mv2 k) :=
      huk.mul_left_cancel (by rw [hmn, Ring.mul_inverse_cancel _ huk])
    rw [hnk] at hg
    exact inv_mem_of_supp_subgroup hm i j' g hg
  · rw [Ring.inverse_non_unit _ hu]
    exact supported_zero _

lemma pure_zero : (0 : Op S K G).Pure := supported_zero {1}
lemma pure_one : (1 : Op S K G).Pure := supported_one rfl

lemma pure_supported_subgroup {M : Op S K G} (h : M.Pure) (t : Subgroup G) :
    M.Supported (t : Set G) :=
  supported_mono h (Set.singleton_subset_iff.mpr t.one_mem)

lemma pure_mul {M N : Op S K G} (hM : M.Pure) (hN : N.Pure) : (M * N).Pure := by
  change (M * N).Supported {1}
  have h1 := supported_mul_subgroup (t := (⊥ : Subgroup G)) hM hN
  simpa using h1

lemma pure_add {M N : Op S K G} (hM : M.Pure) (hN : N.Pure) : (M + N).Pure :=
  supported_add hM hN

lemma pure_neg {M : Op S K G} (hM : M.Pure) : (-M).Pure :=
  supported_neg hM

lemma pure_sub {M N : Op S K G} (hM : M.Pure) (hN : N.Pure) : (M - N).Pure :=
  supported_sub hM hN

lemma pure_inverse {M : Op S K G} (hM : M.Pure) : (Ring.inverse M).Pure := by
  change (Ring.inverse M).Supported {1}
  have h1 := Supported.inverse (t := (⊥ : Subgroup G)) hM
  simpa using h1

lemma pure_ofMatrix (M : HMatrix S S K) : (Op.ofMatrix (G := G) M).Pure := by
  change (Op.ofMatrix (G := G) M).Supported {1}
  obtain ⟨j, α, hSt⟩ := obj_single_tok S
  have hM0 : (HMatrix S S K).token = g j (fun k => Matrix (α k) (α k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hSt]; rfl
  obtain ⟨r, mv, hmv⟩ := exists_pay ((tok_payload M).trans hM0)
  have hSr : S.token = g r.stage (fun k => α (r k)) := hSt.trans (g_reidx r α).symm
  rw [OpExt.supported_iff_pay _ hSr (OpExt.ofMatrix_pay hSr hmv.symm)]
  refine Eventually.of_forall fun k i j' g hg => ?_
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
  split_ifs at hg with he
  · exact he.symm
  · exact (hg rfl).elim

lemma pure_scalar (x : Hy K) : (Op.scalar (S := S) (G := G) x).Pure := by
  change (Op.scalar (S := S) (G := G) x).Supported {1}
  obtain ⟨j0, α0, _, dv0, _, hS0, _, hD0, _⟩ := op_repr1 (0 : Op S K G)
  obtain ⟨jx, xv, hx⟩ := g_surj K (germEquiv K x)
  let j := j0.joint jx
  let r0 := Reidx.grow (Stage.le_joint_left j0 jx)
  let rx := Reidx.grow (Stage.le_joint_right j0 jx)
  have hSt : S.token = g j (fun k => α0 (r0 k)) := hS0.trans (g_reidx r0 α0).symm
  have hD : payload (inferInstance : HIdx S).idxDec = pay j (fun k => dv0 (r0 k)) :=
    hD0.trans (pay_reidx r0 dv0).symm
  have hX : germEquiv K x = g j (fun k => xv (rx k)) := hx.symm.trans (g_reidx rx xv).symm
  rw [OpExt.supported_iff_pay _ hSt (OpExt.scalar_pay hSt hD hX)]
  refine Eventually.of_forall fun k i j' g hg => ?_
  letI := dv0 (r0 k)
  rw [Matrix.diagonal_apply] at hg
  split_ifs at hg
  · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
    split_ifs at hg with he
    · exact he.symm
    · exact (hg rfl).elim
  · exact (hg (by simp)).elim

lemma pure_mask (p : IPred S) : (Op.mask (K := K) (G := G) p).Pure := by
  change (Op.mask (K := K) (G := G) p).Supported {1}
  obtain ⟨j0, α0, _, dv0, _, hS0, _, hD0, _⟩ := op_repr1 (0 : Op S K G)
  have hP0 : (IPred S).token = g j0 (fun k => α0 k → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨r, pv, hpv⟩ := exists_pay ((tok_payload p).trans hP0)
  have hSt : S.token = g r.stage (fun k => α0 (r k)) := hS0.trans (g_reidx r α0).symm
  have hD : payload (inferInstance : HIdx S).idxDec = pay r.stage (fun k => dv0 (r k)) :=
    hD0.trans (pay_reidx r dv0).symm
  rw [OpExt.supported_iff_pay _ hSt (OpExt.mask_pay hSt hD hpv.symm)]
  refine Eventually.of_forall fun k i j' g hg => ?_
  letI := dv0 (r k)
  rw [Matrix.diagonal_apply] at hg
  by_cases hij : i = j'
  · rw [if_pos hij] at hg
    by_cases hp : pv k i
    · rw [if_pos hp, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hg
      by_cases he : (1 : G) = g
      · exact he.symm
      · rw [if_neg he] at hg; exact (hg rfl).elim
    · rw [if_neg hp] at hg; exact (hg (by simp)).elim
  · rw [if_neg hij] at hg; exact (hg (by simp)).elim

lemma finiteSupport_of_pure {M : Op S K G} (h : M.Pure) : M.FiniteSupport :=
  ⟨{1}, Set.finite_singleton 1, h⟩

lemma finiteSupport_add {M N : Op S K G} (hM : M.FiniteSupport) (hN : N.FiniteSupport) :
    (M + N).FiniteSupport := by
  obtain ⟨s, hs, hMs⟩ := hM
  obtain ⟨t, ht, hNt⟩ := hN
  exact ⟨s ∪ t, hs.union ht,
    supported_add (supported_mono hMs Set.subset_union_left) (supported_mono hNt Set.subset_union_right)⟩

lemma finiteSupport_neg {M : Op S K G} (hM : M.FiniteSupport) : (-M).FiniteSupport := by
  obtain ⟨s, hs, hMs⟩ := hM
  exact ⟨s, hs, supported_neg hMs⟩

lemma finiteSupport_sub {M N : Op S K G} (hM : M.FiniteSupport) (hN : N.FiniteSupport) :
    (M - N).FiniteSupport := by
  rw [sub_eq_add_neg]; exact finiteSupport_add hM (finiteSupport_neg hN)

lemma finiteSupport_mul {M N : Op S K G} (hM : M.FiniteSupport) (hN : N.FiniteSupport) :
    (M * N).FiniteSupport := by
  obtain ⟨s, hs, hMs⟩ := hM
  obtain ⟨t, ht, hNt⟩ := hN
  refine ⟨{g | ∃ a ∈ s, ∃ b ∈ t, a * b = g}, ?_, supported_mul hMs hNt⟩
  have heq : {g | ∃ a ∈ s, ∃ b ∈ t, a * b = g} = Set.image2 (· * ·) s t := rfl
  rw [heq]
  exact hs.image2 (· * ·) ht

lemma finiteSupport_zero : (0 : Op S K G).FiniteSupport :=
  finiteSupport_of_pure pure_zero

lemma finiteSupport_one : (1 : Op S K G).FiniteSupport :=
  finiteSupport_of_pure pure_one

lemma finiteSupport_gate (g₀ : G) : (Op.gate (S := S) (K := K) g₀).FiniteSupport :=
  ⟨{g₀}, Set.finite_singleton g₀, supported_gate g₀⟩

lemma finiteSupport_sum {ι : Type*} (s : Finset ι) (f : ι → Op S K G)
    (hf : ∀ i ∈ s, (f i).FiniteSupport) : (∑ i ∈ s, f i).FiniteSupport := by
  induction s using Finset.induction_on with
  | empty => simpa using finiteSupport_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact finiteSupport_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## `Integral`, `IntegralAt`, `Local` -/

lemma integral_zero : (0 : Op S K G).Integral := by
  obtain ⟨j, α, hSt⟩ := obj_single_tok S
  rw [OpExt.integral_iff_pay hSt (OpExt.zero_pay hSt)]
  exact Eventually.of_forall fun _ _ _ _ => by simp [isIntegral_zero]

lemma integral_one : (1 : Op S K G).Integral := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  rw [OpExt.integral_iff_pay hSt (OpExt.one_pay hSt hD)]
  refine Eventually.of_forall fun k i j' g => ?_
  letI := dv k
  rw [Matrix.one_apply]
  split_ifs
  · simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  · simp [isIntegral_zero]

lemma integral_gate (g₀ : G) : (Op.gate (S := S) (K := K) g₀).Integral := by
  obtain ⟨j, α, _, dv, _, hSt, _, hD, _⟩ := op_repr1 (0 : Op S K G)
  rw [OpExt.integral_iff_pay hSt (OpExt.gate_pay hSt hD g₀)]
  refine Eventually.of_forall fun k i j' g => ?_
  letI := dv k
  rw [Matrix.diagonal_apply]
  split_ifs
  · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  · simp [isIntegral_zero]

lemma integral_mask (p : IPred S) : (Op.mask (K := K) (G := G) p).Integral := by
  obtain ⟨j0, α0, _, dv0, _, hS0, _, hD0, _⟩ := op_repr1 (0 : Op S K G)
  have hP0 : (IPred S).token = g j0 (fun k => α0 k → Prop) := by
    rw [IPred, Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨r, pv, hpv⟩ := exists_pay ((tok_payload p).trans hP0)
  have hSt : S.token = g r.stage (fun k => α0 (r k)) := hS0.trans (g_reidx r α0).symm
  have hD : payload (inferInstance : HIdx S).idxDec = pay r.stage (fun k => dv0 (r k)) :=
    hD0.trans (pay_reidx r dv0).symm
  rw [OpExt.integral_iff_pay hSt (OpExt.mask_pay hSt hD hpv.symm)]
  refine Eventually.of_forall fun k i j' g => ?_
  letI := dv0 (r k)
  rw [Matrix.diagonal_apply]
  by_cases hij : i = j'
  · rw [if_pos hij]
    by_cases hp : pv k i
    · rw [if_pos hp, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases he : (1 : G) = g
      · rw [if_pos he]; exact isIntegral_one
      · rw [if_neg he]; exact isIntegral_zero
    · rw [if_neg hp]; simp [isIntegral_zero]
  · rw [if_neg hij]; simp [isIntegral_zero]

lemma integral_add {M N : Op S K G} (hM : M.Integral) (hN : N.Integral) : (M + N).Integral := by
  obtain ⟨j, α, _, _, mv, nv, hSt, _, _, hMv, hNv⟩ := op_repr2 M N
  rw [OpExt.integral_iff_pay hSt hMv] at hM
  rw [OpExt.integral_iff_pay hSt hNv] at hN
  rw [OpExt.integral_iff_pay hSt (OpExt.add_pay hSt hMv hNv)]
  exact (hM.and hN).mono fun k ⟨hm, hn⟩ i j' g => (hm i j' g).add (hn i j' g)

lemma integral_neg {M : Op S K G} (hM : M.Integral) : (-M).Integral := by
  obtain ⟨j, α, _, _, mv, hSt, _, _, hMv⟩ := op_repr1 M
  rw [OpExt.integral_iff_pay hSt hMv] at hM
  rw [OpExt.integral_iff_pay hSt (OpExt.neg_pay hSt hMv)]
  exact hM.mono fun k hm i j' g => (hm i j' g).neg

lemma integral_sub {M N : Op S K G} (hM : M.Integral) (hN : N.Integral) : (M - N).Integral := by
  rw [sub_eq_add_neg]; exact integral_add hM (integral_neg hN)

lemma integral_mul {M N : Op S K G} (hM : M.Integral) (hN : N.Integral) : (M * N).Integral := by
  obtain ⟨j, α, fv, dv, mv, nv, hSt, hF, hD, hMv, hNv⟩ := op_repr2 M N
  rw [OpExt.integral_iff_pay hSt hMv] at hM
  rw [OpExt.integral_iff_pay hSt hNv] at hN
  rw [OpExt.integral_iff_pay hSt (OpExt.mul_pay hSt hF hD hMv hNv)]
  refine (hM.and hN).mono fun k ⟨hm, hn⟩ => ?_
  letI := fv k; letI := dv k
  exact mul_mem_subring (integralClosure ℤ K).toSubring (mv k) (nv k) hm hn

lemma integral_sum {ι : Type*} (s : Finset ι) (f : ι → Op S K G)
    (hf : ∀ i ∈ s, (f i).Integral) : (∑ i ∈ s, f i).Integral := by
  induction s using Finset.induction_on with
  | empty => simpa using integral_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact integral_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_to_integralAt {p : Nat.Primes} (v : FinEmb K p) {M : Op S K G} (hM : M.Integral) :
    M.IntegralAt v := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, _, mv, hSt, _, _, hMv⟩ := op_repr1 M
  rw [OpExt.integral_iff_pay hSt hMv] at hM
  rw [OpExt.integralAt_iff_pay v hSt hMv]
  exact hM.mono fun k hm i j' g => Pl.finEmb_norm_le_one v ⟨_, hm i j' g⟩

lemma integralAt_zero {p : Nat.Primes} (v : FinEmb K p) : (0 : Op S K G).IntegralAt v :=
  integral_to_integralAt v integral_zero

lemma integralAt_one {p : Nat.Primes} (v : FinEmb K p) : (1 : Op S K G).IntegralAt v :=
  integral_to_integralAt v integral_one

lemma integralAt_gate {p : Nat.Primes} (v : FinEmb K p) (g₀ : G) :
    (Op.gate (S := S) (K := K) g₀).IntegralAt v :=
  integral_to_integralAt v (integral_gate g₀)

lemma integralAt_mask {p : Nat.Primes} (v : FinEmb K p) (p0 : IPred S) :
    (Op.mask (K := K) (G := G) p0).IntegralAt v :=
  integral_to_integralAt v (integral_mask p0)

lemma integralAt_add {p : Nat.Primes} {v : FinEmb K p} {M N : Op S K G}
    (hM : M.IntegralAt v) (hN : N.IntegralAt v) : (M + N).IntegralAt v := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, _, mv, nv, hSt, _, _, hMv, hNv⟩ := op_repr2 M N
  rw [OpExt.integralAt_iff_pay v hSt hMv] at hM
  rw [OpExt.integralAt_iff_pay v hSt hNv] at hN
  rw [OpExt.integralAt_iff_pay v hSt (OpExt.add_pay hSt hMv hNv)]
  refine (hM.and hN).mono fun k ⟨hm, hn⟩ i j' g => ?_
  simp only [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hm i j' g) (hn i j' g))

lemma integralAt_neg {p : Nat.Primes} {v : FinEmb K p} {M : Op S K G}
    (hM : M.IntegralAt v) : (-M).IntegralAt v := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, _, _, mv, hSt, _, _, hMv⟩ := op_repr1 M
  rw [OpExt.integralAt_iff_pay v hSt hMv] at hM
  rw [OpExt.integralAt_iff_pay v hSt (OpExt.neg_pay hSt hMv)]
  exact hM.mono fun k hm i j' g => by
    simp only [Matrix.neg_apply, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, map_neg, norm_neg]
    exact hm i j' g

lemma integralAt_sub {p : Nat.Primes} {v : FinEmb K p} {M N : Op S K G}
    (hM : M.IntegralAt v) (hN : N.IntegralAt v) : (M - N).IntegralAt v := by
  rw [sub_eq_add_neg]; exact integralAt_add hM (integralAt_neg hN)

lemma integralAt_mul {p : Nat.Primes} {v : FinEmb K p} {M N : Op S K G}
    (hM : M.IntegralAt v) (hN : N.IntegralAt v) : (M * N).IntegralAt v := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨j, α, fv, dv, mv, nv, hSt, hF, hD, hMv, hNv⟩ := op_repr2 M N
  rw [OpExt.integralAt_iff_pay v hSt hMv] at hM
  rw [OpExt.integralAt_iff_pay v hSt hNv] at hN
  rw [OpExt.integralAt_iff_pay v hSt (OpExt.mul_pay hSt hF hD hMv hNv)]
  refine (hM.and hN).mono fun k ⟨hm, hn⟩ => ?_
  letI := fv k; letI := dv k
  exact mul_mem_subring ((Pl.cpInt p).toSubring.comap v) (mv k) (nv k) hm hn

lemma integralAt_sum {p : Nat.Primes} {v : FinEmb K p} {ι : Type*} (s : Finset ι)
    (f : ι → Op S K G) (hf : ∀ i ∈ s, (f i).IntegralAt v) :
    (∑ i ∈ s, f i).IntegralAt v := by
  induction s using Finset.induction_on with
  | empty => simpa using integralAt_zero v
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact integralAt_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma local_zero {p : Nat.Primes} (v : FinEmb K p) : (0 : Op S K G).Local v :=
  ⟨finiteSupport_zero, integralAt_zero v⟩

lemma local_one {p : Nat.Primes} (v : FinEmb K p) : (1 : Op S K G).Local v :=
  ⟨finiteSupport_one, integralAt_one v⟩

lemma local_add {p : Nat.Primes} {v : FinEmb K p} {M N : Op S K G}
    (hM : M.Local v) (hN : N.Local v) : (M + N).Local v :=
  ⟨finiteSupport_add hM.supp hN.supp, integralAt_add hM.integral hN.integral⟩

lemma local_neg {p : Nat.Primes} {v : FinEmb K p} {M : Op S K G} (hM : M.Local v) :
    (-M).Local v :=
  ⟨finiteSupport_neg hM.supp, integralAt_neg hM.integral⟩

lemma local_sub {p : Nat.Primes} {v : FinEmb K p} {M N : Op S K G}
    (hM : M.Local v) (hN : N.Local v) : (M - N).Local v :=
  ⟨finiteSupport_sub hM.supp hN.supp, integralAt_sub hM.integral hN.integral⟩

lemma local_mul {p : Nat.Primes} {v : FinEmb K p} {M N : Op S K G}
    (hM : M.Local v) (hN : N.Local v) : (M * N).Local v :=
  ⟨finiteSupport_mul hM.supp hN.supp, integralAt_mul hM.integral hN.integral⟩

lemma local_sum {p : Nat.Primes} {v : FinEmb K p} {ι : Type*} (s : Finset ι)
    (f : ι → Op S K G) (hf : ∀ i ∈ s, (f i).Local v) : (∑ i ∈ s, f i).Local v :=
  ⟨finiteSupport_sum s f (fun i hi => (hf i hi).supp),
   integralAt_sum s f (fun i hi => (hf i hi).integral)⟩

/-! ## `gate`, `scalar`, `ofMatrix` algebraic laws -/

end OpAlg

end Conjectures.Bsd.ShaAvJetsComplete
