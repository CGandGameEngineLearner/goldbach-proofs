import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.CRT

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}
open Adic Geo
variable {r : ℕ} {F : Type} [Field F] [NumberField F]

def like (w : Place F) (D : ℕ) (x y : F) := IsIntegral ℤ (x-y) ∧ close w D x y

lemma like.refl (w : Place F) (D : ℕ) (x : F) : like w D x x := by
  simp [like,close,isIntegral_zero]

lemma like.move [Algebra K F] {x y : F} {w : S F D} (h : like w.val D x y) (σ : GalH K F) :
    like (push σ w).val D (σ x) (σ y) := by
  refine ⟨?_,close.move (w:=w) h.2 σ⟩
  rw [← map_sub]
  exact IsIntegral.map_of_comp_eq (RingHom.id ℤ) σ.toAlgHom.toRingHom (by ext;simp) h.1

lemma isolate (hD : D ≠ 0) (w : S F D) :
    ∃ a : F, a ≠ 0 ∧ w.val.valuation F a = 1 ∧
      ∀ x y, like w.val D x y → Close ((D:F)/a) x y := by
  obtain ⟨a,ha⟩ := crt hD hD (fun u : S F D => if w = u then (1:𝓞 F) else 0)
  have hw := ha w
  simp [close, -map_div₀] at hw
  have hd := (w.val.valuation_lt_one_iff_mem (K:=F) _).mpr w.property
  change w.val.valuation F (algebraMap (𝓞 F) F (D:𝓞 F)) < 1 at hd
  rw [map_natCast] at hd
  have hs := (mul_le_of_le_one_left (show 0 ≤ w.val.valuation F (D:F) from zero_le) hw).trans_lt hd
  rw [← map_mul,div_mul_cancel₀ _ (by exact_mod_cast hD)] at hs
  have he : w.val.valuation F a = 1 := (bounded _ a.property).antisymm
    (le_of_not_gt fun ht => by
      have t := (w.val.valuation F).map_sub_lt ht hs
      erw [sub_sub_cancel,map_one] at t
      exact lt_irrefl _ t)
  refine ⟨a,fun h => ?_,he,fun x y h => ?_⟩
  · rw [h,map_zero] at he;exact zero_ne_one he
  rw [Close,div_div_eq_mul_div]
  apply divided (h.1.mul a.property)
  intro u
  by_cases e : w = u
  · subst u
    erw [mul_div_right_comm,map_mul,he,mul_one]
    exact h.2
  have hu := ha u
  simp [close,e, -map_div₀] at hu
  rw [mul_div_assoc,map_mul]
  exact mul_le_one₀ (bounded _ h.1) zero_le hu

lemma local_probe {P : Poly} {x : Addr → F}
    (ha : ∀ w : S F (modulus r), ∃ y : Addr → F, (∀ i, like w.val (modulus r) (x i) (y i)) ∧
      exactP P y) : probe r P x := by
  intro d _ hx
  have hg : Adic.Good P (deg P) := (scale_exists P).choose_spec
  apply divided (hg (1:F) d (isIntegral_natCast _) x x hx hx (fun i => Close.fixed _ _)).1
  intro w
  obtain ⟨a,hn,he,ht⟩ := isolate (mod_pos r).ne' w
  obtain ⟨y,h,hy⟩ := ha w
  have h' (i) : IsIntegral ℤ ((d:F)*y i) := by
    rw [show (d:F)*y i = (d:F)*x i - d*(x i-y i) by ring]
    exact (hx i).sub ((isIntegral_natCast _).mul (h i).1)
  have t := (hg ((modulus r:F)/a) d (isIntegral_natCast _) x y hx h'
    (fun i => ht _ _ (h i))).2
  change run y P = 0 at hy
  rw [Close,hy,mul_zero,sub_zero,div_div_eq_mul_div,mul_div_right_comm] at t
  have u := bounded (w.val.valuation F) t
  rw [map_mul,he,mul_one] at u
  exact u
end Places

end
end SelOrder
