import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
Self-contained proof of `Fee/Nonneg.lean` (`0 ≤ S.fee b`) directly over
`Conjectures.Bsd.ClosureShaAvImpossibleV1`, bundled inside the `p643` thick
reserve pack so no `<150`-line giveaway task is published.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsSweetspotV2

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC

private theorem scriptWt_nonneg (D : Script) (u : FinPlace D.K) : 0 ≤ scriptWt D u :=
  (VPlaceWeight_pos u.2).le

theorem cabinet_deg_le_mass {D : Script} (C : Cabinet D) (s : C.menu) (w : ℝ)
    (hsurj : Function.Surjective (C.ev s w)) (X : (C.slot s).obj.Cut) :
    ((C.slot s).can w).deg X ≤ ↑((C.slot s).can w).mass := by
  let A : C.W.Bundle := (C.slot s).can w
  let X' : A.obj.Cut := X
  let ev' : Stage.Obj.Hom (C.V w).obj A.obj := C.ev s w
  have h1 := WC.Sound.rebate (A := C.V w) (B := A) (f := ev') (C.ev_integral s w) ⊤ X' ∅ 0 (by simp)
  have hmap : ev'.map ⊤ ⊔ X' = ⊤ := by
    have hr : ev'.range = ⊤ := Stage.Obj.Hom.range_eq_top.mpr hsurj
    exact (congrArg (· ⊔ X') hr).trans (top_sup_eq X')
  have htop : A.deg (ev'.map ⊤ ⊔ X') = ↑A.mass :=
    (congrArg A.deg hmap).trans (WC.Sound.good_top A).price
  rw [Finset.sum_empty, WithBot.coe_zero, add_zero, add_zero,
    (C.neutral w).top, zero_add] at h1
  exact (h1.trans_eq (congrArg ((C.V w).deg (⊤ ⊓ ev'.comap X') + ·) htop)).trans
    (add_le_of_nonpos_left ((C.neutral w).le _))

theorem cabinet_deg_shrunk_le {D : Script} (C : Cabinet D) (s : C.menu)
    (p : FeeProbe D) (w : ℝ) (X : (C.slot s).obj.Cut) :
    (C.shrunk s p w).deg X ≤ ((C.slot s).can w).deg X := by
  classical
  change C.W.d ((C.slot s).can w).coat.label X +
      ↑(∑ᶠ u, scriptWt D u * (((C.slot s).can w).red u X).idx (C.shrink s p u)
        (((C.slot s).can w).coat.origin u)) ≤
    C.W.d ((C.slot s).can w).coat.label X +
      ↑(∑ᶠ u, scriptWt D u * (((C.slot s).can w).red u X).idx (((C.slot s).can w).base u)
        (((C.slot s).can w).coat.origin u))
  have hsupp1 : (Function.support fun u =>
      scriptWt D u * (((C.slot s).can w).red u X).idx (C.shrink s p u)
        (((C.slot s).can w).coat.origin u)).Finite := by
    refine ((C.shrink_fin s p).and ((C.slot s).can w).coat.near).mono (fun u hu => ?_)
    have he : C.shrink s p u = ((C.slot s).can w).coat.origin u := hu.1.trans hu.2
    simp [he, Tower.Sub.idx_self]
  have hsupp2 : (Function.support fun u =>
      scriptWt D u * (((C.slot s).can w).red u X).idx (((C.slot s).can w).base u)
        (((C.slot s).can w).coat.origin u)).Finite := by
    refine ((C.slot s).can w).coat.near.mono (fun u hu => ?_)
    simp [hu, Tower.Sub.idx_self]
  have hsum : (∑ᶠ u, scriptWt D u * (((C.slot s).can w).red u X).idx (C.shrink s p u)
        (((C.slot s).can w).coat.origin u)) ≤
      (∑ᶠ u, scriptWt D u * (((C.slot s).can w).red u X).idx (((C.slot s).can w).base u)
        (((C.slot s).can w).coat.origin u)) := by
    let F : Finset (FinPlace D.K) := hsupp1.toFinset ∪ hsupp2.toFinset
    rw [finsum_eq_sum_of_support_subset _ (fun u hu => Finset.mem_union_left _ (hsupp1.mem_toFinset.mpr hu)),
      finsum_eq_sum_of_support_subset _ (fun u hu => Finset.mem_union_right _ (hsupp2.mem_toFinset.mpr hu))]
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (scriptWt_nonneg D u)
    exact Tower.Sub.idx_mono_left (((C.slot s).can w).red u X) (C.shrink_le s p u) _
  exact add_le_add le_rfl (WithBot.coe_le_coe.mpr hsum)

theorem square_ev_surjective {D : Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.Square D)
    (s : S.menu) : Function.Surjective (S.ev s s.val.width) := by
  have hinj : Function.Injective (S.ev s s.val.width) := S.inj s le_rfl
  have hwpos : 0 ≤ s.val.width := (mul_pos s.val.t_pos s.val.toBand.ell_pos).le
  have hvol : (S.V s.val.width).obj.vol = (S.slot s).obj.vol := by
    rw [S.V_vol, S.slot_vol, max_eq_left hwpos]
  have hlen : len (S.ev s s.val.width).range = len (⊤ : (S.slot s).obj.Cut) := by
    rw [Stage.Obj.Hom.range, Stage.Obj.Hom.len_map_of_injective hinj]
    exact hvol
  exact Stage.Obj.Hom.range_eq_top.mp (eq_of_len_eq le_top hlen)

theorem square_deg_le_ordinary {D : Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.Square D)
    (s : S.menu) (X : (S.slot s).obj.Cut) :
    ((S.slot s).can s.val.width).deg X ≤ ↑(S.ordinary s) :=
  cabinet_deg_le_mass S.toCabinet s s.val.width (square_ev_surjective S s) X

theorem square_ordinary_nonneg {D : Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.Square D)
    (s : S.menu) : 0 ≤ S.ordinary s := by
  let A : S.W.Bundle := (S.slot s).can s.val.width
  have h : A.deg ⊥ ≤ ↑(S.ordinary s) := square_deg_le_ordinary S s ⊥
  rw [WC.Sound.deg_bot A] at h
  exact WithBot.coe_le_coe.mp h

theorem square_extra_nonneg {D : Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.Square D)
    (s : S.menu) (p : FeeProbe D) : 0 ≤ S.extra s p := by
  let B : S.W.Bundle := S.shrunk s p s.val.width
  let P : B.obj.Cut := S.probe s p
  change 0 ≤ S.ordinary s - B.price P
  rw [sub_nonneg]
  have hle : B.deg P ≤ ↑(S.ordinary s) :=
    (cabinet_deg_shrunk_le S.toCabinet s p s.val.width (S.probe s p)).trans
      (square_deg_le_ordinary S s (S.probe s p))
  show (B.deg P).unbotD 0 ≤ S.ordinary s
  cases hd : B.deg P with
  | bot => exact square_ordinary_nonneg S s
  | coe r =>
    rw [hd] at hle
    exact WithBot.coe_le_coe.mp hle

theorem fee_nonneg_fixed {D : Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.Square D)
    (b : Fee D) : 0 ≤ S.fee b := by
  rw [Cabinet.fee]
  split
  · rename_i hb
    cases b.probe with
    | none => exact square_ordinary_nonneg S ⟨b.slot, hb.mem⟩
    | some p => exact square_extra_nonneg S ⟨b.slot, hb.mem⟩ p
  · exact le_rfl

end Conjectures.Bsd.ShaOpsSweetspotV2
