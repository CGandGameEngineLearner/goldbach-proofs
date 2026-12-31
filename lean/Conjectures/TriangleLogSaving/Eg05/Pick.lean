import Conjectures.TriangleLogSaving.Eg05.ModelMass
import Conjectures.TriangleLogSaving.Eg05.Extract

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Local EG05.Uniform

structure Choice where
  u : Finset ℕ
  t : Finset ℕ
  p : Finset ℕ

structure Menu where
  p : Choice
  q : Choice
  r : Choice
  s : Choice

def Choice.den (b : Choice) := (b.t ×ˢ b.p).image (fun x => x.1*x.2)
def Choice.works (b : Choice) (k : ℕ) (z : ℤ) :=
  ∃ u ∈ b.u, ∃ t ∈ b.t, ∃ p ∈ b.p, ((u:ℤ)*k*(t*p:ℤ)) ∣ z
def Choice.val (b : Choice) (M k : ℕ) := label M k b.u b.den
def Choice.factor (b : Choice) := harmonicMass b.u * harmonicMass b.den
def Menu.factor (m : Menu) := m.p.factor * m.q.factor * m.r.factor * m.s.factor
def Menu.works (m : Menu) (w : Walk) :=
  m.p.works w.1 (lift w.2).P ∧ m.q.works w.1 (lift w.2).Q ∧
  m.r.works w.1 (lift w.2).Rr ∧ m.s.works w.1 (lift w.2).Sg

def Menu.val (m : Menu) (M k : ℕ) (x : Seed) :=
  four (m.p.val M k) (m.q.val M k) (m.r.val M k) (m.s.val M k) (lift x)
def Menu.sum (m : Menu) (M k : ℕ) (B : Oct Segment) :=
  ∑ x ∈ (color B).points, weight x * m.val M k x

structure Setup (m : Menu) (M P W C k : ℕ) : Prop where
  p : Source M W C k m.p.u m.p.den
  q : Source M W C k m.q.u m.q.den
  r : Source M W C k m.r.u m.r.den
  s : Source M W C k m.s.u m.s.den
  joint : ∀ a ∈ m.p.u, ∀ b ∈ m.q.u, ∀ c ∈ m.r.u, ∀ d ∈ m.s.u,
    Separate k a b c d ∧ combined k a b c d ≤ P^10

variable {m : Menu} {b : Choice} {M P W A F D E C k : ℕ}
  {B : Oct Segment} {x : Seed} {z : ℤ} {w : Walk} {J : Finset ℕ}

lemma Choice.factor_nonneg (b : Choice) : 0 ≤ b.factor := mul_nonneg (mass_pos _) (mass_pos _)

lemma Choice.value_nonneg (b : Choice) (M k : ℕ) (z : ℤ) : 0 ≤ b.val M k z :=
  spread_nonneg (actual_nonneg _ _) _ _ z

lemma Choice.value_yields (h : b.val M k z ≠ 0) : b.works k z := by
  unfold val label spread at h
  split_ifs at h with hz
  · obtain ⟨u,hu,he⟩ := exists_ne_zero_of_sum_ne_zero h
    by_cases hd : u ∣ z.toNat
    · rw [ite_eq_left hd,actual] at he
      obtain ⟨v,hv,he'⟩ := exists_ne_zero_of_sum_ne_zero he
      have hv' : k*v ∣ z.toNat / u := by
        by_contra hn
        simp [hit,hn] at he'
      obtain ⟨⟨t,p⟩,ht,rfl⟩ := mem_image.mp hv
      obtain ⟨ht,hp⟩ := mem_product.mp ht
      refine ⟨u,hu,t,ht,p,hp,?_⟩
      have ht' := (Nat.dvd_div_iff_mul_dvd hd).mp hv'
      have heq : (z.toNat:ℤ) = z := Int.toNat_of_nonneg (by have := mem_Icc.mp hz; omega)
      simpa only [Nat.cast_mul,heq,mul_assoc] using Int.natCast_dvd_natCast.mpr ht'
    · simp [hd] at he
  · exact False.elim (h rfl)

lemma Choice.works.base (h : b.works k z) : (k:ℤ) ∣ z := by
  obtain ⟨u,_,t,_,p,_,hd⟩ := h
  exact (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hd

lemma Choice.works.side (h : b.works k z) : ∃ t ∈ b.t, (t:ℤ) ∣ z := by
  obtain ⟨u,_,t,ht,p,_,hd⟩ := h
  exact ⟨t,ht,(dvd_mul_of_dvd_right (dvd_mul_right _ _) _).trans hd⟩

lemma Menu.yields (h : m.val M k x ≠ 0) : m.works (k,x) := by
  simp only [val,four,mul_ne_zero_iff] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
  exact ⟨Choice.value_yields ha,Choice.value_yields hb,Choice.value_yields hc,Choice.value_yields hd⟩

lemma Menu.promising (h : m.works w) (hk : w.1 ∈ J) (hx : w.2 ∈ (color B).points) :
    Promising B.box J m.p.t m.q.t w := by
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨hk,(color_mem.mp hx).1,⟨a.base,b.base⟩,⟨c.base,d.base⟩,a.side,b.side⟩

lemma Setup.first (s : Setup m M P W C k) (tr : Transfers C)
    (h : Level M P W) (hw : C ≤ W) (hm : W^C ≤ M)
    (g : Shape B M W A F D E) (hv : Fits (color B) M)
    (hi : ∀ x ∈ (color B).points, immersed M x) :
    localConstant * volume A F D E^2 / (k:ℝ)^2 * m.factor ≤
      m.sum M k B + (M:ℝ)^8/(W:ℝ)^70 := by
  have hu := tr.replace h.toScale hw hm hv s.p s.q s.r s.s
  rw [main_expand hi] at hu
  apply le_trans _ hu
  let V := m.p.u ×ˢ m.q.u ×ˢ m.r.u ×ˢ m.s.u
  have he (v : Quad) (hv : v ∈ V) :=
    let ho := s.joint _ (mem_product.mp hv).1 _ (mem_product.mp (mem_product.mp hv).2).1
      _ (mem_product.mp (mem_product.mp (mem_product.mp hv).2).2).1
      _ (mem_product.mp (mem_product.mp (mem_product.mp hv).2).2).2
    ho.1.local_mass h g ho.2
  apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (sum_le_sum he)
    (pack_nonneg _ _ _ _))
  simp only [V,sum_product,←mul_sum,←sum_mul,Menu.factor,Choice.factor,harmonicMass,packMass]
  ring

end EG05
end
