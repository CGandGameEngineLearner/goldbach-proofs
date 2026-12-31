import Conjectures.TriangleLogSaving.Eg05.ResidueMass
import Conjectures.TriangleLogSaving.Eg05.Transfer

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Local
open EG05.Uniform

variable {M P W A F D E k a b c d : ℕ} {B : Oct Segment}

def localConstant : ℝ := (2^34 * (200000*8)^8 : ℝ)⁻¹

lemma localConstant_pos : 0 < localConstant := by unfold localConstant; positivity

def rate (k a b c d : ℕ) : ℝ := (k:ℝ)^2 * a * b * c * d

lemma pay_formula (o : Separate k a b c d) (A F D E : ℕ) :
    localConstant * volume A F D E^2 / (k:ℝ)^2 * (a:ℝ)⁻¹ * (b:ℝ)⁻¹ * (c:ℝ)⁻¹ * (d:ℝ)⁻¹ =
    supply k a b c d * unitPay A F D E (combined k a b c d) := by
  obtain ⟨ho,_,_,_,_,_,o₁,o₂,o₃,o₄⟩ := o
  have hk : 0 < k := by omega
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  unfold localConstant supply unitPay combined
  push_cast
  field_simp

lemma Separate.local_mass (o : Separate k a b c d)
    (h : Level M P W) (s : Shape B M W A F D E)
    (hq : combined k a b c d ≤ P^10) :
    localConstant * volume A F D E^2 / (k:ℝ)^2 * (a:ℝ)⁻¹ * (b:ℝ)⁻¹ * (c:ℝ)⁻¹ * (d:ℝ)⁻¹ ≤
      ∑ x ∈ B.box.points.filter (admissible k a b c d), weight x := by
  rw [pay_formula o]
  exact o.plan.mass h s (by unfold combined; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) o.kp.pos) o.ap.pos) o.bp.pos) o.cp.pos) o.dp.pos) hq

def admiss (k a : ℕ) (z : ℤ) : ℝ := if (a:ℤ)*k ∣ z then 1 else 0

lemma smooth_hit {z : ℤ} (hz : z ∈ segment (2*M^3)) (D : Finset ℕ) (k a : ℕ) :
    (if a ∣ z.toNat then smoothMass k D (z.toNat / a) else 0) =
      admiss k a z * harmonicMass D := by
  have h0 := (mem_Icc.mp hz).1
  have he : (a:ℤ)*k ∣ z ↔ a*k ∣ z.toNat := by
    rw [←Int.natCast_dvd_natCast] <;> simp [Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  by_cases ha : a ∣ z.toNat
  · have hp := Nat.div_pos (Nat.le_of_dvd (by omega) ha)
      (Nat.pos_of_dvd_of_pos ha (by omega))
    simp only [admiss,he,ite_eq_left ha,smoothMass,hit,hp,true_and,
      Nat.dvd_div_iff_mul_dvd ha]
  · have ht : ¬ a*k ∣ z.toNat := fun h => ha ((dvd_mul_right a k).trans h)
    simp [ha,admiss,he,ht]

lemma model_eq {z : ℤ} (hz : z ∈ segment (2*M^3)) (U D : Finset ℕ) (k : ℕ) :
    model M k U D z = (∑ a ∈ U, admiss k a z) * harmonicMass D := by
  rw [model,spread,ite_eq_left hz,sum_mul]
  exact sum_congr rfl fun a _ => smooth_hit hz D k a

def immersed (M : ℕ) (x : Seed) :=
  (lift x).P ∈ segment (2*M^3) ∧ (lift x).Q ∈ segment (2*M^3) ∧
  (lift x).Rr ∈ segment (2*M^3) ∧ (lift x).Sg ∈ segment (2*M^3)

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def passes (k : ℕ) (v : Quad) (x : Seed) :=
  admiss k v.1 (lift x).P * admiss k v.2.1 (lift x).Q *
  admiss k v.2.2.1 (lift x).Rr * admiss k v.2.2.2 (lift x).Sg

def packMass (A B C D : Finset ℕ) :=
  harmonicMass A * harmonicMass B * harmonicMass C * harmonicMass D

variable {U₀ U₁ U₂ U₃ D₀ D₁ D₂ D₃ : Finset ℕ}

lemma pack_nonneg (A B C D : Finset ℕ) : 0 ≤ packMass A B C D :=
  mul_nonneg (mul_nonneg (mul_nonneg (mass_pos _) (mass_pos _)) (mass_pos _)) (mass_pos _)

lemma expand {x : Seed} (hx : immersed M x) :
    four (model M k U₀ D₀) (model M k U₁ D₁)
      (model M k U₂ D₂) (model M k U₃ D₃) (lift x) =
    (∑ v ∈ U₀ ×ˢ U₁ ×ˢ U₂ ×ˢ U₃, passes k v x) * packMass D₀ D₁ D₂ D₃ := by
  obtain ⟨hp,hq,hr,hs⟩ := hx
  rw [four, model_eq hp, model_eq hq, model_eq hr, model_eq hs]
  simp only [passes,sum_product,packMass,←mul_sum,←sum_mul]
  ring

lemma pass_apply (B : Oct Segment) (k : ℕ) (v : Quad) :
    (∑ x ∈ (color B).points, weight x * passes k v x) =
    ∑ x ∈ B.box.points.filter (admissible k v.1 v.2.1 v.2.2.1 v.2.2.2), weight x := by
  let G := fun x => admissible k v.1 v.2.1 v.2.2.1 v.2.2.2 x
  have he : B.box.points.filter G = (color B).points.filter G := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,hg⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨color_mem.mpr ⟨hx,hg.1⟩,hg⟩
    · intro h
      obtain ⟨hx,hg⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(color_mem.mp hx).1,hg⟩
  change _ = ∑ x ∈ B.box.points.filter G, weight x
  rw [he,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hm := (color_mem.mp hx).2
  simp only [G,admissible,hm,true_and,passes,admiss]
  split_ifs <;> simp_all

theorem main_expand (hi : ∀ x ∈ (color B).points, immersed M x) :
    rawSum (color B) (model M k U₀ D₀) (model M k U₁ D₁)
      (model M k U₂ D₂) (model M k U₃ D₃) =
    (∑ v ∈ U₀ ×ˢ U₁ ×ˢ U₂ ×ˢ U₃, ∑ x ∈ B.box.points.filter
      (admissible k v.1 v.2.1 v.2.2.1 v.2.2.2), weight x) * packMass D₀ D₁ D₂ D₃ := by
  simp_rw [←pass_apply]
  rw [rawSum,sum_comm (s:= U₀ ×ˢ U₁ ×ˢ U₂ ×ˢ U₃),sum_mul]
  exact sum_congr rfl fun x hx => by rw [expand (hi x hx), ←mul_sum,mul_assoc]

end EG05.Local
end
