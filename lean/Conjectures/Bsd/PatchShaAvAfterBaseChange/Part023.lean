import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part022
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part021
-- SPDX-License-Identifier: Apache-2.0

-- TestOp
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.TestOp.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.RFS

open Arch Jets

variable {u : ParamV} {D : ActDataVBc u}

namespace Arch.FrameVBc

variable {d : ℕ} (J : ArchKitVBc D.arena) {j k : (fixed ℕ)}

private def sane {A : Obj.{0}} [HIdx A] {K : Type} [Field K]
    (M : HMatrix A A K) (x : (fixed ℝ)) : Prop :=
  by
    refine Pin21.pred (adB1 (adB1 (adB1 start A) M) x) ?_
    exact fun ρ =>
      (∀ f : Fintype ρ.1.1.2, @Matrix.rank _ _ K f _ ρ.1.2 = @Fintype.card _ f) ∧
      (∀ i j, IsIntegral ℤ (ρ.1.2 i j)) ∧
      ∀ i j (v : OAI.NumberTheory.RankCircuits.Arch K), ‖v (ρ.1.2 i j)‖ ≤ Real.exp ρ.2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 820000 in
private lemma for_any_card {I K : Type} [Field K] [f : Fintype I] {M : Matrix I I K}
    (h : M.rank = Fintype.card I) :
    ∀ g : Fintype I, @Matrix.rank _ _ K g _ M = @Fintype.card I g :=
  fun g => by rw [Subsingleton.elim g f]; exact h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 820000 in
private lemma valid_of_matrix {F : FrameVBc D d} {A : Obj.{0}} [HIdx A]
    (p : HP D.S A) (M : HMatrix A A D.K)
    (e : F.raw = Op.inflate p (Op.ofMatrix M)) {c : ℝ} (hc : 0 ≤ c)
    (h : sane M (D.n * std c)) :
    F.Valid c := by
  constructor
  · exact hc
  · rw [e]
    apply Op.inflate_isUnit
    rw [Op.isUnit_ofMatrix, isUnit_iff_exists]
    (revert h; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start A) M) D.n) (idxFin (I:=A))) (idxDec (I:=A))) _).use ?_; dsimp only [askSt, imB1]; rintro ⟨⟨⟨⟨⟨_,A⟩,M⟩,n⟩,sizeI⟩,decI⟩ h; let _ := sizeI; let _ := decI)
    rw [← isUnit_iff_exists, Matrix.isUnit_iff_rank_card, Nat.card_eq_fintype_card]
    exact h.1 sizeI
  · simp [e]
  · rw [e, Op.inflate_integral]
    (revert h; refine (askSt (adB1 (adB1 (adB1 start A) M) D.n) _).use ?_; dsimp only [askSt, imB1]; rintro ⟨⟨⟨_,A⟩,M⟩,n⟩ h)
    intro i j g
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single]
    classical
    rw [Finsupp.single_apply]
    split
    · exact h.2.1 ..
    · exact isIntegral_zero
  · rw [e, Op.inflate_bdd]
    (revert h; refine (askSt (adB1 (adB1 (adB1 start A) M) D.n) _).use ?_; dsimp only [askSt, imB1]; rintro ⟨⟨⟨_,A⟩,M⟩,n⟩ h)
    intro i j g v
    classical
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · exact h.2.2 ..
    · simpa using (Real.exp_nonneg _)

variable [NeZero d] {a b : ℝ}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 820000 in
lemma tor_valid (p : HP D.S (HCoordVBc u d j)) (hd : d ∣ u.D) (hlt : d < u.D)
    (hj : Sized D.n j a) (t : u.ΓBc) :
    (tor J p t).Valid (2 * a * u.L^1000) := by
  have ha := hj.pos
  have hL := u.L_posBc
  refine valid_of_matrix (F:=tor J p t) (A:=HCoordVBc u d j) p (by refine (imB1 (adB1 start j) _).pick ?_; exact (fun ρ => J.tor d ρ.2 t)) ?_ ?_ ?_
  · rfl
  · positivity
  have h := hj.dyadic_atTopBc (J.tor_good d hd hlt)
  have hb := hj.upper
  (revert h hb; refine (askSt (adB1 (adB1 start j) D.n) _).use ?_; dsimp only [askSt, imB1]; rintro ⟨⟨_,j⟩,n⟩ h hb)
  have hg := h t
  refine ⟨for_any_card hg.rank, hg.integral, fun i j v => (hg.bound i j v).trans ?_⟩
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_right hb (pow_pos hL _).le).trans
  apply le_of_eq; norm_num; ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma formal_valid (p : HP D.S (ProdObj (HCoordVBc u d j) (HFin k))) (hd : d = u.D) (axis : Fin u.dim)
    (hj : Sized D.n j a) (hk : Sized D.n k b) :
    (formal J p axis).Valid (2 * (a + b) * u.L^2) := by
  subst d
  have ha := hj.pos
  have hb := hk.pos
  refine valid_of_matrix (F:=formal J p axis) (A:=ProdObj (HCoordVBc u u.D j) (HFin k)) p (by refine (imB1 (adB1 (adB1 start j) k) _).pick ?_; exact (fun ρ => J.formal u.D ρ.1.2 ρ.2 axis)) ?_ ?_ ?_
  · rfl
  · positivity
  have h := hj.dyadic_atTopBc J.formal_good
  have h₁ := hj.upper
  have h₂ := hk.upper
  (revert h h₁ h₂; refine (askSt (adB1 (adB1 (adB1 start j) D.n) k) _).use ?_; dsimp only [askSt, imB1]; rintro ⟨⟨⟨_,j⟩,n⟩,k⟩ h h₁ h₂)
  have hg := h k axis
  refine ⟨for_any_card hg.rank, hg.integral, fun x y v => (hg.bound x y v).trans (Real.exp_le_exp.mpr ?_)⟩
  refine (mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity)).trans
    (add_le_add h₁ (le_trans (by exact_mod_cast y.2.isLt.le) h₂))) (sq_nonneg _)).trans ?_
  apply le_of_eq; norm_num; ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma formal_band (p : HP D.S (ProdObj (HCoordVBc u d j) (HFin k))) (hd : d = u.D) (axis : Fin u.dim)
    (hj : Sized D.n j a) (x y : D.S) (g : Hy Gate)
    (h : (formal J p axis).raw.coeff x y g ≠ 0) :
    let f := hpSub p hpSnd
    hval (f x) ≤ hval (f y) ∧
    Op.archBdd ((formal J p axis).raw.coeff x y g)
      (((j : (fixed ℝ)) + hval (f y) - hval (f x)) * std (u.L^2)) := by
  subst d
  dsimp only [formal] at h ⊢
  rw [Op.coeff_inflate, ArchKitVBc.formalOp, Op.coeff_ofMatrix] at h ⊢
  split_ifs at h ⊢ <;> try exact (h rfl).elim
  have ht := hj.dyadic_atTopBc J.formal_good
  simp only [hpSub_apply]
  revert h
  dsimp only
  generalize ieval (hpGet p) x = X
  generalize ieval (hpGet p) y = Y
  revert ht
  refine (askSt (adB1 (adB1 (adB1 (adB1 start j) k) X) Y) _).use ?_
  dsimp only [askSt, imB1]
  rintro ⟨⟨⟨⟨_,j⟩,k⟩,X⟩,Y⟩ ht h
  have hg := ht k axis
  refine ⟨le_of_not_gt ?_, hg.bound X Y⟩
  exact fun hlt => h (hg.tri _ _ hlt)

end Arch.FrameVBc

namespace Jets.WorkshopVBc

variable {s : ℝ} (W : WorkshopVBc D s) (J : ArchKitVBc D.arena)

def frameF (t : u.ΓBc) : FrameVBc D (u.lvlBc none) := FrameVBc.tor J (W.station none) t

def frameO (i : Fin u.capBc) (axis : Fin u.dim) : FrameVBc D (u.lvlBc (some i)) :=
  FrameVBc.formal J (W.both (some i)) axis

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma frameF_valid (t : u.ΓBc) :
    (W.frameF J t).Valid (2 * (s * u.L^5) * u.L^1000) :=
  FrameVBc.tor_valid J _ (u.lvl_dvdBc _) (fek_fitsVBc u W.pos).1 (u.j_sizedBc D.large W.pos none) _

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma frameO_valid (i : Fin u.capBc) (axis : Fin u.dim) :
    (W.frameO J i axis).Valid (2 * (u.jScaleBc s (some i) + s*u.L^2) * u.L^2) :=
  FrameVBc.formal_valid J (W.both (some i)) rfl axis
    (u.j_sizedBc D.large W.pos _) (u.k_sizedBc D.large W.pos)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma frameO_band (i : Fin u.capBc) (axis : Fin u.dim) (x y : D.S) (g : Hy Gate)
    (h : (W.frameO J i axis).raw.coeff x y g ≠ 0) :
    hval (W.probe x) ≤ hval (W.probe y) ∧
    Op.archBdd ((W.frameO J i axis).raw.coeff x y g)
      (((u.jBc D.n s (some i) : (fixed ℝ)) + hval (W.probe y) - hval (W.probe x)) * std (u.L^2)) := by
  have := FrameVBc.formal_band J (W.both (some i)) rfl axis
    (u.j_sizedBc D.large W.pos _) x y g h
  rw [show hpSub (W.both (some i)) hpSnd = W.probe from hpPair_snd _] at this
  exact this

variable {M : Type} (l : LayoutVBc u M)

section F

variable (β : M → ℤ) (t : u.ΓBc)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testF_eq :
    W.testF J l β t = (W.frameF J t).test (gatesVBc D.arena l (u.lvl_dvdBc _) β) :=
  FrameVBc.tor_eq ..

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testF_good : (W.testF J l β t).Good D.n := by
  rw [testF_eq]; exact (W.frameF_valid J t).test_good _

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testF_eligible : Eligible D.n l.safe (W.testF J l β t) := by
  rw [testF_eq]
  exact (W.frameF_valid J t).eligible (fun _ => l.mark_shift _)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testF_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testF J l β t).coeff x y g ≠ 0) : W.probe x = W.probe y :=
  Op.diag_inflate (W.orth_probe none).symm h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testF_tri : TriVBc W (W.testF J l β t) :=
  fun x y g h => by rw [W.testF_diag J l β t x y g h]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testF_onPool : OnPort W.pool (W.testF J l β t) := by
  rw [testF, station, Op.inflate_subport]
  exact ⟨_, rfl⟩

end F

section O

variable (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testO_eq :
    W.testO J l i β axis = (W.frameO J i axis).test (gatesVBc D.arena l (u.lvl_dvdBc _) β) :=
  FrameVBc.formal_eq ..

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testO_good : (W.testO J l i β axis).Good D.n := by
  rw [testO_eq]; exact (W.frameO_valid J i axis).test_good _

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testO_eligible : Eligible D.n l.safe (W.testO J l i β axis) := by
  rw [testO_eq]
  exact (W.frameO_valid J i axis).eligible (fun _ => l.mark_shift _)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testO_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testO J l i β axis).coeff x y g ≠ 0) : W.fl x = W.fl y :=
  Op.diag_inflate (W.orth_fl_both i) h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testO_tri : TriVBc W (W.testO J l i β axis) := by
  intro x y g h
  rw [testO_eq, FrameVBc.coeff_test] at h
  exact (W.frameO_band J i axis x y _ h).1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma both_inside (i : u.IndexBc) : ∃ p, W.both i = hpSub W.port p := by
  refine ⟨hpPair (hpSub hpFst (PoolVBc.port _ _ _ i)) hpSnd (hpFst_orth_snd.sub_left _), ?_⟩
  simp only [qIq, ← hpSub_assoc]
  rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1150000 in
lemma testO_onPort : OnPort W.port (W.testO J l i β axis) := by
  obtain ⟨p, hp⟩ := W.both_inside (some i)
  rw [testO, hp, Op.inflate_subport]
  exact ⟨_, rfl⟩

end O

end Jets.WorkshopVBc
end OAI.NumberTheory.RFS
end
end
