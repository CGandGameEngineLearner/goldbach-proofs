import Conjectures.Goldbach.LinnikTripleCenteredEnergy
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.FlintTwin
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.FlintPairU
-- SPDX-License-Identifier: Apache-2.0

/- FlintSingles -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus
open Trial

lemma Excluded.join {z : Zone} {t : Task} {a b c d e : ℕ}
    (h : Excluded z t ⟨a,b,d,e⟩) (k : Excluded z t ⟨b,c,d,e⟩) :
    Excluded z t ⟨a,c,d,e⟩ := by
  intro D hD hz o r E F w
  rcases le_total o.m (scaled b) with ht|ht
  · exact h D hD hz o r E ⟨F.lo,ht,F.vl,F.vh⟩ w
  exact k D hD hz o r E ⟨ht,F.hi,F.vl,F.vh⟩ w

lemma full_exclusion (z : Zone) : Excluded z .single ⟨0,716520,0,522060⟩ := by
  cases z with
  | center =>
    exact Excluded.join (solo_check l225_range l225_ok)
      (Excluded.join (solo_check l226_range l226_ok) (solo_check l227_range l227_ok))
  | first =>
    exact Excluded.join (solo_check l167_range l167_ok)
      (Excluded.join (solo_check l166_range l166_ok)
      (Excluded.join (solo_check l162_range l162_ok)
      (Excluded.join (solo_check l163_range l163_ok) (solo_check l164_range l164_ok))))
  | second =>
    exact Excluded.join (solo_check l178_range l178_ok)
      (Excluded.join (solo_check l180_range l180_ok)
      (Excluded.join (solo_check l181_range l181_ok)
      (Excluded.join (solo_check l173_range l173_ok)
      (Excluded.join (solo_check l174_range l174_ok) (solo_check l175_range l175_ok)))))

def floorHigh : Zone → ℕ
  | .second => 280000
  | _ => 320000
def floorLow : Zone → ℕ
  | .center => 280000
  | _ => 240000

lemma high_exclusion (z : Zone) : Excluded z .high ⟨0,716520,0,floorHigh z⟩ := by
  cases z
  · exact solo_check ls11_range ls11_ok
  · exact solo_check ls41_range ls41_ok
  exact solo_check ls69_range ls69_ok
lemma low_exclusion (z : Zone) : Excluded z .low ⟨0,716520,0,floorLow z⟩ := by
  cases z
  · exact solo_check ls29_range ls29_ok
  · exact solo_check ls57_range ls57_ok
  exact solo_check ls87_range ls87_ok

lemma frame {o : Leaf} (h : Aspen.Profile o.m o.V o.J) :
    Cell.Has ⟨0,716520,0,522060⟩ o := by
  have hm := h.last
  have hv := h.second
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [scaled] at hm hv ⊢
  · exact h.start
  · exact hm
  · exact h.range.1.1
  exact hv

theorem single : IrisDual.Single := by
  intro D hD o r E
  obtain ⟨z,hz⟩ := zones D
  exact le_of_not_gt fun w =>
    full_exclusion z D hD hz o r E (frame E.base.crown.profile) w.le

theorem eligible {D : Bed} {o o' : Leaf} {r s v : ℝ} {z : Zone} (hD : D.Legal)
    (hz : Zone.Right D z) (E : IrisDual.Layer D o r) (E' : IrisDual.Layer D o' s)
    (hv : 0 ≤ v) (h : v < Lupin.rate D)
    (u : Lupin.rate D-(1-o.V)*v ≤ Lupin.duty D o)
    (w : o'.V*v < Lupin.duty D o') :
    scaled (floorHigh z) < o.V ∧ scaled (floorLow z) < o'.V := by
  have P := E.base.crown.profile
  have Q := E'.base.crown.profile
  have F := frame P
  have G := frame Q
  constructor
  · apply lt_of_not_ge
    intro ha
    apply high_exclusion z D hD hz o r E ⟨F.lo,F.hi,F.vl,ha⟩
    change o.V*Lupin.rate D ≤ _
    have hb : 0 ≤ 1-o.V := by linarith only [P.second]
    linarith only [u,mul_le_mul_of_nonneg_left h.le hb]
  apply lt_of_not_ge
  intro ha
  exact low_exclusion z D hD hz o' s E' ⟨G.lo,G.hi,G.vl,ha⟩
    ((mul_nonneg Q.range.1.1 hv).trans w.le)

end
end Linnik2.Flint
end

/- FlintMap -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus IrisDual

structure Sheets : Prop where
  h84 : ExcludedPair .center ⟨320000,590000,320000,522060⟩ ⟨280000,590000,280000,522060⟩
  h85 : ExcludedPair .center ⟨320000,590000,320000,522060⟩ ⟨590000,716520,280000,522060⟩
  h71 : ExcludedPair .center ⟨590000,716520,320000,522060⟩ ⟨280000,540000,280000,522060⟩
  h74 : ExcludedPair .center ⟨590000,655000,320000,522060⟩ ⟨540000,590000,280000,522060⟩
  h78 : ExcludedPair .center ⟨590000,655000,320000,522060⟩ ⟨590000,655000,280000,522060⟩
  h79 : ExcludedPair .center ⟨590000,655000,320000,522060⟩ ⟨655000,716520,280000,522060⟩
  h340 : ExcludedPair .center ⟨655000,685000,320000,522060⟩ ⟨540000,590000,280000,522060⟩
  h350 : ExcludedPair .center ⟨685000,716520,320000,522060⟩ ⟨540000,590000,280000,522060⟩
  h34 : ExcludedPair .center ⟨655000,685000,320000,522060⟩ ⟨590000,625000,280000,522060⟩
  h42 : ExcludedPair .center ⟨685000,716520,320000,522060⟩ ⟨590000,625000,280000,522060⟩
  h396 : ExcludedPair .center ⟨655000,716520,320000,522060⟩ ⟨625000,655000,280000,522060⟩
  h81 : ExcludedPair .center ⟨655000,716520,320000,522060⟩ ⟨655000,716520,280000,522060⟩
  h167 : ExcludedPair .first ⟨320000,590000,320000,522060⟩ ⟨240000,540000,240000,522060⟩
  h168 : ExcludedPair .first ⟨320000,590000,320000,522060⟩ ⟨540000,600000,240000,522060⟩
  h166 : ExcludedPair .first ⟨320000,540000,320000,522060⟩ ⟨600000,716520,240000,522060⟩
  h176 : ExcludedPair .first ⟨540000,590000,320000,522060⟩ ⟨590000,655000,240000,522060⟩
  h177 : ExcludedPair .first ⟨540000,590000,320000,522060⟩ ⟨655000,716520,240000,522060⟩
  h172 : ExcludedPair .first ⟨590000,655000,320000,522060⟩ ⟨240000,540000,240000,522060⟩
  h173 : ExcludedPair .first ⟨655000,716520,320000,522060⟩ ⟨240000,540000,240000,522060⟩
  h117 : ExcludedPair .first ⟨590000,625000,320000,522060⟩ ⟨540000,590000,240000,522060⟩
  h125 : ExcludedPair .first ⟨625000,655000,320000,522060⟩ ⟨540000,590000,240000,522060⟩
  h118 : ExcludedPair .first ⟨590000,625000,320000,522060⟩ ⟨590000,625000,240000,522060⟩
  h119 : ExcludedPair .first ⟨590000,625000,320000,522060⟩ ⟨625000,655000,240000,522060⟩
  h126 : ExcludedPair .first ⟨625000,655000,320000,522060⟩ ⟨590000,625000,240000,522060⟩
  h127 : ExcludedPair .first ⟨625000,655000,320000,522060⟩ ⟨625000,655000,240000,522060⟩
  h120 : ExcludedPair .first ⟨590000,625000,320000,522060⟩ ⟨655000,685000,240000,522060⟩
  h121 : ExcludedPair .first ⟨590000,625000,320000,522060⟩ ⟨685000,716520,240000,522060⟩
  h128 : ExcludedPair .first ⟨625000,655000,320000,522060⟩ ⟨655000,685000,240000,522060⟩
  h129 : ExcludedPair .first ⟨625000,655000,320000,522060⟩ ⟨685000,716520,240000,522060⟩
  h400 : ExcludedPair .first ⟨655000,670000,320000,522060⟩ ⟨540000,590000,240000,522060⟩
  h410 : ExcludedPair .first ⟨670000,685000,320000,522060⟩ ⟨540000,590000,240000,522060⟩
  h420 : ExcludedPair .first ⟨685000,700000,320000,522060⟩ ⟨540000,590000,240000,522060⟩
  h430 : ExcludedPair .first ⟨700000,716520,320000,522060⟩ ⟨540000,590000,240000,522060⟩
  h404 : ExcludedPair .first ⟨655000,670000,320000,522060⟩ ⟨590000,607500,240000,522060⟩
  h405 : ExcludedPair .first ⟨655000,670000,320000,522060⟩ ⟨607500,625000,240000,522060⟩
  h414 : ExcludedPair .first ⟨670000,685000,320000,522060⟩ ⟨590000,607500,240000,522060⟩
  h415 : ExcludedPair .first ⟨670000,685000,320000,522060⟩ ⟨607500,625000,240000,522060⟩
  h142 : ExcludedPair .first ⟨685000,716520,320000,522060⟩ ⟨590000,625000,240000,522060⟩
  h496 : ExcludedPair .first ⟨655000,716520,320000,522060⟩ ⟨625000,655000,240000,522060⟩
  h181 : ExcludedPair .first ⟨655000,716520,320000,522060⟩ ⟨655000,716520,240000,522060⟩
  h720 : Excluded .second .high ⟨280000,400000,280000,522060⟩
  h744 : ExcludedPair .second ⟨400000,540000,280000,522060⟩ ⟨240000,540000,240000,522060⟩
  h748 : ExcludedPair .second ⟨400000,540000,280000,522060⟩ ⟨540000,716520,240000,522060⟩
  h750 : ExcludedPair .second ⟨540000,590000,280000,522060⟩ ⟨240000,540000,240000,522060⟩
  h751 : ExcludedPair .second ⟨540000,590000,280000,522060⟩ ⟨540000,590000,240000,522060⟩
  h752 : ExcludedPair .second ⟨540000,590000,280000,522060⟩ ⟨590000,655000,240000,522060⟩
  h753 : ExcludedPair .second ⟨540000,590000,280000,522060⟩ ⟨655000,716520,240000,522060⟩
  h272 : ExcludedPair .second ⟨590000,655000,280000,522060⟩ ⟨240000,540000,240000,522060⟩
  h273 : ExcludedPair .second ⟨655000,716520,280000,522060⟩ ⟨240000,540000,240000,522060⟩
  h274 : ExcludedPair .second ⟨590000,655000,280000,522060⟩ ⟨540000,590000,240000,522060⟩
  h275 : ExcludedPair .second ⟨655000,716520,280000,522060⟩ ⟨540000,590000,240000,522060⟩
  h218 : ExcludedPair .second ⟨590000,625000,280000,522060⟩ ⟨590000,625000,240000,522060⟩
  h219 : ExcludedPair .second ⟨590000,625000,280000,522060⟩ ⟨625000,655000,240000,522060⟩
  h226 : ExcludedPair .second ⟨625000,655000,280000,522060⟩ ⟨590000,625000,240000,522060⟩
  h227 : ExcludedPair .second ⟨625000,655000,280000,522060⟩ ⟨625000,655000,240000,522060⟩
  h279 : ExcludedPair .second ⟨590000,655000,280000,522060⟩ ⟨655000,716520,240000,522060⟩
  h280 : ExcludedPair .second ⟨655000,716520,280000,522060⟩ ⟨590000,655000,240000,522060⟩
  h281 : ExcludedPair .second ⟨655000,716520,280000,522060⟩ ⟨655000,716520,240000,522060⟩

def meanFloor : Zone → ℕ
  | .second => 400000
  | _ => 320000

def areaL (z : Zone) : Cell := ⟨meanFloor z,716520,floorHigh z,522060⟩
def areaR (z : Zone) : Cell := ⟨floorLow z,716520,floorLow z,522060⟩

lemma Sheets.tiles (p : Sheets) (z : Zone) : ExcludedPair z (areaL z) (areaR z) := by
  cases z
  · exact (ExcludedPair.fst (ExcludedPair.snd p.h84 p.h85) (ExcludedPair.snd p.h71 (ExcludedPair.fst (ExcludedPair.snd p.h74 (ExcludedPair.snd p.h78 p.h79)) (ExcludedPair.snd (ExcludedPair.fst p.h340 p.h350) (ExcludedPair.snd (ExcludedPair.fst p.h34 p.h42) (ExcludedPair.snd p.h396 p.h81))))))
  · exact (ExcludedPair.fst (ExcludedPair.snd p.h167 (ExcludedPair.snd p.h168 (ExcludedPair.fst p.h166 (ExcludedPair.snd (ExcludedPair.shrink (a':=540000) (e':=590000) (s':=600000) (t':=655000) p.h176 (by decide) (by decide) (by decide) (by decide)) p.h177)))) (ExcludedPair.snd (ExcludedPair.fst p.h172 p.h173) (ExcludedPair.fst (ExcludedPair.snd (ExcludedPair.fst p.h117 p.h125) (ExcludedPair.snd (ExcludedPair.fst (ExcludedPair.snd p.h118 p.h119) (ExcludedPair.snd p.h126 p.h127)) (ExcludedPair.fst (ExcludedPair.snd p.h120 p.h121) (ExcludedPair.snd p.h128 p.h129)))) (ExcludedPair.snd (ExcludedPair.fst p.h400 (ExcludedPair.fst p.h410 (ExcludedPair.fst p.h420 p.h430))) (ExcludedPair.snd (ExcludedPair.fst (ExcludedPair.snd p.h404 p.h405) (ExcludedPair.fst (ExcludedPair.snd p.h414 p.h415) p.h142)) (ExcludedPair.snd p.h496 p.h181))))))
  · exact (ExcludedPair.fst (ExcludedPair.snd p.h744 p.h748) (ExcludedPair.fst (ExcludedPair.snd p.h750 (ExcludedPair.snd p.h751 (ExcludedPair.snd p.h752 p.h753))) (ExcludedPair.snd (ExcludedPair.fst p.h272 p.h273) (ExcludedPair.fst (ExcludedPair.snd p.h274 (ExcludedPair.snd (ExcludedPair.fst (ExcludedPair.snd p.h218 p.h219) (ExcludedPair.snd p.h226 p.h227)) p.h279)) (ExcludedPair.snd p.h275 (ExcludedPair.snd p.h280 p.h281))))))

theorem Sheets.pair (p : Sheets) : IrisDual.Pair := by
  intro D hD o t r r' E F H v hv hr h₁ h₂
  obtain ⟨z,hz⟩ := zones D
  obtain ⟨U,V⟩ := eligible hD hz E F hv hr h₁ h₂
  have P := E.base.crown.profile
  have Q := F.base.crown.profile
  have L := frame P
  have R := frame Q
  have M := U.le.trans P.shape
  have A : scaled (meanFloor z) ≤ o.m := by
    cases z with
    | center => exact M
    | first => exact M
    | second =>
      apply le_of_not_gt
      intro h
      apply p.h720 D hD hz o r E ⟨M,h.le,U.le,L.vh⟩
      change o.V*Lupin.rate D ≤ _
      have hb : 0 ≤ 1-o.V := by linarith only [P.second]
      linarith only [h₁,mul_le_mul_of_nonneg_left hr.le hb]
  exact p.tiles z D hD hz o t r r' E F H v hv hr h₁ h₂ ⟨A,L.hi,U.le,L.vh⟩
    ⟨V.le.trans Q.shape,R.hi,V.le,R.vh⟩

end
end Linnik2.Flint
end

/- IrisLink -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Balsam (Plane Session)
variable [NeZero n] {F : Price} {A B : Plane 2 n} {C D : Plane 3 n}

def offer (F : Price) (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n)
    (A B : Plane 2 n) (C D : Plane 3 n) : OfferAt n :=
  { F.offer hn b W C D with second := A, smooth := B }

lemma shared (hn : 12 ∣ n) (hR : (bed b W).Legal) (hp : Axes b W C D)
    (hq : Sides b W A B) (hu : valid u) (hv : valid v)
    (h : Session (gauge hn b W) A B C D eps u v) :
    ∃ z, Close (bed b W) (leaf b W u) (leaf b W v) z ∧
      Lupin.Common (bed b W) (leaf b W u) (leaf b W v) z ∧
      Squares (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) z := by
  obtain ⟨z,hz,hg,ha,hb,hc,hd⟩ := h
  refine ⟨z,⟨?_,?_,projected hn hu hv hz,hp.both hR hu hv hc hd⟩,
    Lupin.common hn hR hu hv hg,hq.both hR hu hv ha hb⟩
  · have hlo := (neg_le_neg (min_le_left _ _)).trans hz.1
    simp only [leaf]
    linarith only [hlo]
  have h₁ := hz.2.trans (min_le_left _ _)
  let r := max 0 (plain n u*plain n v+z-4*eps)
  have hr : 0 ≤ r := le_max_left _ _
  refine ⟨r,hr,le_max_right _ _,arc_real hn hu hr ?_,arc_real hn hv hr ?_⟩
  · refine max_le (by exact sqrt_nonneg _) ?_
    linarith only [h₁,min_le_left ((gauge hn b W).rim u) ((gauge hn b W).rim v)]
  refine max_le (by exact sqrt_nonneg _) ?_
  linarith only [h₁,min_le_right ((gauge hn b W).rim u) ((gauge hn b W).rim v)]

lemma together (hn : 12 ∣ n) (hR : (bed b W).Legal) (hp : Axes b W C D)
    (hq : Sides b W A B) (hu : fair u) (hv : fair v)
    (h : (offer F hn b W A B C D).MayPair u v) :
    Two (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) F.k := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := paired hu hv h
  have hs := shared hn hR hp hq hu.1 hv.1 h.2
  obtain ⟨z,hz,_⟩ := hs
  refine ⟨⟨h₁,h₂,h₃,h₄,?_,z,hz⟩,shared hn hR hp hq hu.1 hv.1 h.2⟩
  change selected (Aspen.corrected b W F.safe).law n u +
    selected (Aspen.corrected b W F.safe).law n v ≤ _ at h₅
  rw [Aspen.evaluate b W F.safe u,Aspen.evaluate b W F.safe v] at h₅
  exact h₅

end IrisDual

end
end Linnik2.Lotus
end

/- IrisFinish -/
section
namespace Linnik2.Lotus
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Caper (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (base amount Regular wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Balsam (Plane)
open Lupin (tariff)
variable [NeZero n] {F : Price} {A B : Plane 2 n} {C D : Plane 3 n}

lemma debit (hn : 12 ∣ n) :
    Aspen.debit W (offer F hn b W A B C D) u = F.due (bed b W) (leaf b W u) :=
  F.debit (A:=C) (B:=D) hn

lemma score (hn : 12 ∣ n) :
    (offer F hn b W A B C D).z u = F.z (bed b W) (leaf b W u) :=
  F.score (A:=C) (B:=D) hn

lemma terms (hs : Single) (hp : Pair) (hn : 2520 ∣ n) (hk : 12 ∣ n) (hW : Regular W)
    (hC : Axes b W C D) (hB : Sides b W A B) (hR : (bed b W).Legal) :
    Aspen.Terms W (offer (tariff hR) hk b W A B C D) := by
  have he : gain*(offer (tariff hR) hk b W A B C D).p = Lupin.rate (bed b W) :=
    mul_div_cancel₀ _ Larch.gain_pos.ne'
  constructor
  · intro u hu
    rw [debit,he,Lupin.debit]
    exact hs _ hR _ _ (layer hn b hW hu)
  intro u v hu hv huv r hr
  rw [he] at hr
  rw [debit,debit,he,score,score,Lupin.debit,Lupin.debit,Lupin.score,Lupin.score]
  exact or_iff_not_imp_left.mpr fun h₁ =>
    le_of_not_gt fun h₂ => hp _ hR _ _ _ _ (layer hn b hW hu) (layer hn b hW hv)
      (together hk hR hC hB hu hv huv) r hr.1 hr.2 (not_lt.mp h₁) h₂

lemma valid_price (hs : Single) (hp : Pair) (hn : 2520 ∣ n) (hW : Regular W)
    (hR : (bed b W).Legal) : ValidPrice W (amount b W / gain) := by
  obtain ⟨C,D,hC⟩ := axes b W
  obtain ⟨A,B,hB⟩ := sides b W
  have hk := dvd_trans (by decide : 12 ∣ 2520) hn
  apply (terms hs hp hn hk hW hC hB hR).valid
  rw [←bed_budget hk]
  refine le_trans ?_ (Lupin.bill _).le
  rw [OfferAt.quote]
  simp only [offer,Price.offer,tariff,mul_add,←mul_assoc,mul_div_cancel₀ _ Larch.gain_pos.ne']
  exact le_of_eq (by ring)

theorem schedule (hs : Single) (hp : Pair) : Madrone.Schedule := by
  apply Aspen.Middle.schedule
  intro n _ hn b W hW hb
  exact valid_price hs hp hn hW (lawful hb)

end IrisDual

end
end Linnik2.Lotus
end

namespace Linnik2.Flint
open Trial

theorem whole : Sheets where
  h84 := pair_check h84p_range h84q_range h84_ok
  h85 := pair_check h85p_range h85q_range h85_ok
  h71 := pair_check h71p_range h71q_range h71_ok
  h74 := pair_check h74p_range h74q_range h74_ok
  h78 := pair_check h78p_range h78q_range h78_ok
  h79 := pair_check h79p_range h79q_range h79_ok
  h340 := pair_check h340p_range h340q_range h340_ok
  h350 := pair_check h350p_range h350q_range h350_ok
  h34 := pair_check h34p_range h34q_range h34_ok
  h42 := pair_check h42p_range h42q_range h42_ok
  h396 := pair_check h396p_range h396q_range h396_ok
  h81 := pair_check h81p_range h81q_range h81_ok
  h167 := pair_check h167p_range h167q_range h167_ok
  h168 := pair_check h168p_range h168q_range h168_ok
  h166 := pair_check h166p_range h166q_range h166_ok
  h176 := pair_check h176p_range h176q_range h176_ok
  h177 := pair_check h177p_range h177q_range h177_ok
  h172 := pair_check h172p_range h172q_range h172_ok
  h173 := pair_check h173p_range h173q_range h173_ok
  h117 := pair_check h117p_range h117q_range h117_ok
  h125 := pair_check h125p_range h125q_range h125_ok
  h118 := pair_check h118p_range h118q_range h118_ok
  h119 := pair_check h119p_range h119q_range h119_ok
  h126 := pair_check h126p_range h126q_range h126_ok
  h127 := pair_check h127p_range h127q_range h127_ok
  h120 := pair_check h120p_range h120q_range h120_ok
  h121 := pair_check h121p_range h121q_range h121_ok
  h128 := pair_check h128p_range h128q_range h128_ok
  h129 := pair_check h129p_range h129q_range h129_ok
  h400 := pair_check h400p_range h400q_range h400_ok
  h410 := pair_check h410p_range h410q_range h410_ok
  h420 := pair_check h420p_range h420q_range h420_ok
  h430 := pair_check h430p_range h430q_range h430_ok
  h404 := pair_check h404p_range h404q_range h404_ok
  h405 := pair_check h405p_range h405q_range h405_ok
  h414 := pair_check h414p_range h414q_range h414_ok
  h415 := pair_check h415p_range h415q_range h415_ok
  h142 := pair_check h142p_range h142q_range h142_ok
  h496 := pair_check h496p_range h496q_range h496_ok
  h181 := pair_check h181p_range h181q_range h181_ok
  h720 := solo_check h720p_range h720_ok
  h744 := pair_check h744p_range h744q_range h744_ok
  h748 := pair_check h748p_range h748q_range h748_ok
  h750 := pair_check h750p_range h750q_range h750_ok
  h751 := pair_check h751p_range h751q_range h751_ok
  h752 := pair_check h752p_range h752q_range h752_ok
  h753 := pair_check h753p_range h753q_range h753_ok
  h272 := pair_check h272p_range h272q_range h272_ok
  h273 := pair_check h273p_range h273q_range h273_ok
  h274 := pair_check h274p_range h274q_range h274_ok
  h275 := pair_check h275p_range h275q_range h275_ok
  h218 := pair_check h218p_range h218q_range h218_ok
  h219 := pair_check h219p_range h219q_range h219_ok
  h226 := pair_check h226p_range h226q_range h226_ok
  h227 := pair_check h227p_range h227q_range h227_ok
  h279 := pair_check h279p_range h279q_range h279_ok
  h280 := pair_check h280p_range h280q_range h280_ok
  h281 := pair_check h281p_range h281q_range h281_ok

theorem pair : Lotus.IrisDual.Pair := whole.pair

theorem combined : Madrone.Schedule := Lotus.IrisDual.schedule single pair

end Linnik2.Flint

theorem Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) :=
  Linnik2.Madrone.Schedule.frozen Linnik2.Flint.combined
