import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1
import Conjectures.Bsd.ShaStarBursaMpriceV1.B01SoftView
import Conjectures.Bsd.ShaStarBursaMpriceV1.B02QPrice
import Conjectures.Bsd.ShaStarBursaMpriceV1.B03ModularCore
import Conjectures.Bsd.ShaStarBursaMpriceV1.B04ModularExpand
import Conjectures.Bsd.ShaStarBursaMpriceV1.B05StarPower
import Conjectures.Bsd.ShaStarBursaMpriceV1.B06aDuality
import Conjectures.Bsd.ShaStarBursaMpriceV1.B06bCompLabels
import Conjectures.Bsd.ShaStarBursaMpriceV1.B07StarBuy

noncomputable section

namespace Conjectures.Bsd.ShaStarBursaMpriceV1

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open scoped Classical

variable {S : Type}

private theorem lots [Finite S] [Nonempty S] (x y : Raw ℚ S)
    (h : Mod.Comparison x.lay x.val y.lay y.val) (m : ℕ) (s : Obj ℚ S) :
    ∃ a b : Raw ℚ S, s * x.obj ^ m = a.obj ∧ s * y.obj ^ m = b.obj ∧
      Mod.Comparison a.lay a.val b.lay b.val := by
  induction m with
  | zero =>
    obtain ⟨a, rfl⟩ := s.exists_rep
    exact ⟨a, a, by simp, by simp, Mod.Comparison.refl _ _⟩
  | succ m ih =>
    obtain ⟨a, b, ha, hb, g⟩ := ih
    exact ⟨a.prod x, b.prod y, by rw [pow_succ, ← mul_assoc, ha, Raw.prod_obj],
      by rw [pow_succ, ← mul_assoc, hb, Raw.prod_obj], g.tmul h⟩

private theorem context [Finite S] [Nonempty S] (x y : Raw ℚ S)
    (h : Mod.Comparison x.lay x.val y.lay y.val) (m : ℕ) (s z : Obj ℚ S)
    (hz : (s * x.obj ^ m).Res z) :
    AsymptoticSpan z {s * y.obj ^ m} := by
  obtain ⟨a, b, ha, hb, g⟩ := lots x y h m s
  obtain ⟨d, rfl⟩ := z.exists_rep
  rw [ha] at hz
  rw [hb]
  exact buy_comparison ((Mod.Comparison.of_res (Obj.res_obj.mp hz)).trans g)

private theorem bursa_mono [Finite S] (p : Price ℚ S) (x y : Raw ℚ S)
    (h : Mod.Comparison x.lay x.val y.lay y.val) :
    p.ρ x.obj ≤ p.ρ y.obj := by
  by_cases hx : x.obj = 0
  · rw [hx, p.ρ_zero]; exact p.nonneg_ρ _
  have hy : y.obj ≠ 0 :=
    Raw.obj_ne.mpr ((h.map (fun _ => ())).ne_zero (Raw.obj_ne.mp hx))
  rw [p.ρ_of hx, p.ρ_of hy]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (p.mono_context _ _ hy ?_)
  intro T _ _ f m s z hz
  rw [← Raw.map_obj] at hz
  rw [← Raw.map_obj]
  exact context _ _ (h.map f) m s z hz

def bursaQPrice (p : Price ℚ S) : QPrice S (trivAV ℚ) true 1 where
  val L t := logBot (p.ρ (Raw.of L t).obj)
  val_eq_bot := by
    intro X _ L t
    rw [logBot_eq_bot]
    by_cases h : (Raw.of L t).obj = 0
    · exact iff_of_true (by rw [h, p.ρ_zero]) (Raw.obj_zero.mp h)
    exact iff_of_false (p.pos_ρ h).ne' (Raw.obj_ne.mp h)
  val_tmul L M t u := by
    change logBot (p.ρ (Raw.of L t |>.prod (Raw.of M u)).obj) = _
    rw [Raw.prod_obj, p.ρ_mul, logBot_mul]
  mono_kernel hf _ h := logBot_mono (p.nonneg_ρ _) (p.ρ_res (Obj.res_obj.mpr
    ((Layout.res_iff ..).mpr ⟨_, hf, h⟩)))
  val_smul := by
    intro X _ L c t
    by_cases hc : c = 0
    · subst c
      have e : (Raw.of L (0 : X → ℚ)).obj = 0 := Raw.obj_zero.mpr rfl
      simp [e]
    have mono (a : ℚ) (t : X → ℚ) :
        p.ρ (Raw.of L (a • t)).obj ≤ p.ρ (Raw.of L t).obj := by
      rw [show a • t = fun i => t i * a by ext; exact mul_comm ..]
      exact p.ρ_res (Layout.res_mul t (L.pure_const _))
    have g := mono c⁻¹ (c • t)
    rw [inv_smul_smul₀ hc] at g
    rw [le_antisymm (mono c t) g]
    simp [trivAV_eq_one hc]
  binary s _ := by
    let R := p.width (Subtype.val : s → S) * bits Bool
    refine ⟨Real.log ((2 : ℝ) ^ R), ?_⟩
    intro X _ L hL t u
    let f (b : Bool) := if b then t else u
    have e : ∑ b, f b = t + u := by simp [f]
    obtain ⟨b, hb⟩ := TP.price_ρ_sum p L f (Subtype.val : s → S)
      (fun _ h => ⟨⟨_, hL h⟩, rfl⟩)
    rw [e] at hb
    refine (logBot_mono (p.nonneg_ρ _) hb).trans ?_
    change logBot (p.ρ (Raw.of L (f b)).obj * 2 ^ R) ≤ _
    rw [logBot_mul, logBot_of_ne_zero (show (2 : ℝ) ^ R ≠ 0 by positivity)]
    apply add_le_add_left
    cases b
    · exact le_max_right ..
    · exact le_max_left ..

def bursaMPrice (p : Price ℚ S) : MPrice S where
  W := (bursaQPrice p).width
  price := (bursaQPrice p).toUnitPrice (trivAV_ultra _)
  preserves := by
    intro I _ f X Y _ _ L t M u h
    change logBot (p.ρ (Obj.map f (Raw.of L t).obj)) ≤ logBot (p.ρ (Obj.map f (Raw.of M u).obj))
    have e (x : Obj ℚ I) : p.ρ (Obj.map f x) = (p.pull f).ρ x := by simp [Price.ρ]
    rw [e, e]
    exact logBot_mono ((p.pull f).nonneg_ρ _) (bursa_mono _ _ _ h)

theorem bursaDist (p : Price ℚ S) (x y : S) : (bursaMPrice p).d x y = p.d x y := by
  have e : (bursaQPrice p).val (Layout.wire x y (Fin 2)) (wire (Fin 2) ℚ) =
      ↑((bursaQPrice p).width {x, y} * Real.log (Nat.card (Fin 2))) :=
    (bursaQPrice p).val_wire x y (Fin 2)
  change logBot (p.ρ (Raw.edge ℚ x y (Fin 2)).obj) =
      ↑((bursaMPrice p).d x y * Real.log (Nat.card (Fin 2))) at e
  rw [p.ρ_of (Raw.edge_ne _ _ _ _),
    logBot_of_ne_zero (by positivity), Real.log_rpow (by positivity)] at e
  have e' : p (Raw.edge ℚ x y (Fin 2)).obj * Real.log 2 =
      (bursaMPrice p).d x y * Real.log (Nat.card (Fin 2)) :=
    WithBot.coe_eq_coe.mp e
  have hcard : (Nat.card (Fin 2) : ℝ) = 2 := by simp
  rw [hcard] at e'
  apply mul_right_cancel₀ (Real.log_pos one_lt_two).ne'
  simpa [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d] using e'.symm

end Conjectures.Bsd.ShaStarBursaMpriceV1

theorem Conjectures.Bsd.ShaStarBursaMpriceV1 :
    Conjectures.Bsd.ShaStarEuclidGoalV1.StarBursaMPriceProp := by
  intro S p
  exact ⟨Conjectures.Bsd.ShaStarBursaMpriceV1.bursaMPrice p,
    Conjectures.Bsd.ShaStarBursaMpriceV1.bursaDist p⟩
