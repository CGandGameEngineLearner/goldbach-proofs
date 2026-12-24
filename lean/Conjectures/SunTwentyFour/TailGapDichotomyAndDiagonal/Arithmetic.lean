import Mathlib

namespace Tail24
open Finset

def A (n : ℕ) := ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧
    IsSquare x ∧ IsSquare (x + 24 * y)

lemma rep47 : A 47 := by
  exact ⟨1,1,3,6,rfl,by decide,⟨1,rfl⟩,⟨5,rfl⟩⟩

lemma uniq47 {x y z w : ℕ} (h : 47 = x^2+y^2+z^2+w^2) (hle : z ≤ w)
    (hx : IsSquare x) (hy : IsSquare (x+24*y)) : x=1 ∧ y=1 ∧ z=3 ∧ w=6 := by
  have small (a : ℕ) (ha : a^2 ≤ 47) : a ≤ 6 := by nlinarith
  have sx := small x (by omega)
  have sy := small y (by omega)
  have sz := small z (by omega)
  have sw := small w (by omega)
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  have br : r ≤ 2 := by nlinarith
  have bs : s ≤ 12 := by nlinarith
  have keys : x=0 ∧ y=0 ∨ x=1 ∧ y=0 ∨ x=4 ∧ y=0 ∨ x=1 ∧ y=1 ∨
      x=1 ∧ y=2 ∨ x=1 ∧ y=5 ∨ x=4 ∧ y=4 ∨ x=0 ∧ y=6 := by
    interval_cases r <;> interval_cases s <;> norm_num at hr hs <;> omega
  have choices : ∀ a : Fin 7, ∀ b : Fin 7, ∀ c : Fin 7, ∀ d : Fin 7,
      47 = a.val^2+b.val^2+c.val^2+d.val^2 → c.val ≤ d.val →
      (a.val=0 ∧ b.val=0 ∨ a.val=1 ∧ b.val=0 ∨ a.val=4 ∧ b.val=0 ∨
      a.val=1 ∧ b.val=1 ∨ a.val=1 ∧ b.val=2 ∨ a.val=1 ∧ b.val=5 ∨ a.val=4 ∧ b.val=4 ∨
      a.val=0 ∧ b.val=6) → a.val=1 ∧ b.val=1 ∧ c.val=3 ∧ d.val=6 := by decide +kernel
  exact choices ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ⟨w,by omega⟩ h hle keys

def Diag (δ : ℝ) (n : ℕ) := ∃ a z w : ℕ,
    n = a^4 + (a+6)^2 + z^2 + w^2 ∧ z ≤ w ∧ (w : ℝ) - z ≤ δ * Real.sqrt n

lemma diag_rep {n : ℕ} {δ : ℝ} (h : Diag δ n) : A n := by
  obtain ⟨a,z,w,he,hz,_⟩ := h
  exact ⟨a^2,a+6,z,w,by rw [he];ring,hz,⟨a,by ring⟩,⟨a+12,by ring⟩⟩

lemma autoPrim {n a z w : ℕ} (hn : n % 24=23)
    (he : n=a^4+(a+6)^2+z^2+w^2) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p ∣ a^2 ∧ p ∣ a+6 ∧ p ∣ z ∧ p ∣ w) := by
  rintro ⟨ha,h6,hz,hw⟩
  have ha' := hp.dvd_of_dvd_pow ha
  have hdiv := (Nat.dvd_add_iff_right ha').mpr h6
  have h3 : p ∣ 3 :=
    (hp.dvd_mul.mp (show p ∣ 2*3 from hdiv)).resolve_left
      (fun h => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm)
  have eq := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp h3
  have hpn : p ∣ n := by
    rw [he]
    exact dvd_add (dvd_add (dvd_add (dvd_pow ha' (by decide : 4 ≠ 0))
      (dvd_pow h6 (by decide : 2 ≠ 0))) (dvd_pow hz (by decide : 2 ≠ 0)))
      (dvd_pow hw (by decide : 2 ≠ 0))
  rw [← eq] at hpn
  omega
end Tail24

namespace Tail24
open Finset
open scoped Classical

def Gap (D n : ℕ) := ∀ x y z w : ℕ, n = x^2+y^2+z^2+w^2 → z ≤ w →
    IsSquare x → IsSquare (x+24*y) → z+D < w

def Thin : Prop := ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
    c * (X : ℝ) ≤ (((Icc 1 X).filter (fun n => n % 24=23 ∧ Gap D n)).card : ℝ)

def Cover : Prop := ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
    (((Icc 1 X).filter (fun n => n % 24=23 ∧ ¬ Diag δ n)).card : ℝ) ≤ η * (X : ℝ)

def Frozen : Prop := by
  classical
  let A : ℕ → Prop := fun n =>
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
  exact
    A 47 ∧
    (∀ x y z w : ℕ,
      47 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 → z ≤ w → IsSquare x → IsSquare (x + 24 * y) →
      z + 3 ≤ w) ∧
    (∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      c * (X : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => n % 24 = 23 ∧ A n ∧
          ∀ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 → z ≤ w →
            IsSquare x → IsSquare (x + 24 * y) → z + D < w)).card : ℝ)) ∧
    (∀ δ η : ℝ, 0 < δ → 0 < η → ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      (((Finset.Icc 1 X).filter (fun n => n % 24 = 23 ∧
        ¬ ∃ a z w : ℕ,
          n = a ^ 4 + (a + 6) ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧
          (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ a ^ 2 ∧ p ∣ (a + 6) ∧ p ∣ z ∧ p ∣ w)) ∧
          (w : ℝ) - (z : ℝ) ≤ δ * Real.sqrt (n : ℝ))).card : ℝ) ≤
        η * (X : ℝ))

theorem reduceTail (hs : Thin) (hc : Cover) : Frozen := by
  refine ⟨rep47, ?_, ?_, ?_⟩
  · intro x y z w he ho hx hy
    obtain ⟨_,_,rfl,rfl⟩ := uniq47 he ho hx hy
    decide
  · intro D
    obtain ⟨c,cp,X0,h0,hg⟩ := hs D
    obtain ⟨Y0,_,hy⟩ := hc 1 (c/2) zero_lt_one (by positivity)
    refine ⟨c/2,by positivity,max X0 Y0,le_max_of_le_left h0,?_⟩
    intro X hX
    let allGap := (Icc 1 X).filter (fun n => n % 24=23 ∧ Gap D n)
    let good := (Icc 1 X).filter (fun n => n % 24=23 ∧ A n ∧ Gap D n)
    let miss := (Icc 1 X).filter (fun n => n % 24=23 ∧ ¬ Diag 1 n)
    have inc : allGap ⊆ good ∪ miss := by
      intro n hn
      obtain ⟨hn,hmod,hh⟩ := mem_filter.mp hn
      by_cases h : Diag 1 n
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,hmod,diag_rep h,hh⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hn,hmod,h⟩)
    have cnt : (allGap.card : ℝ) ≤ good.card + (miss.card : ℝ) := by
      exact_mod_cast (card_le_card inc).trans (card_union_le _ _)
    have lower : c * (X : ℝ) ≤ allGap.card := hg X (le_of_max_le_left hX)
    have upper : (miss.card : ℝ) ≤ c/2 * X := hy X (le_of_max_le_right hX)
    change c/2 * (X : ℝ) ≤ good.card
    linarith
  · intro δ η hδ hη
    obtain ⟨X0,h0,hX⟩ := hc δ η hδ hη
    refine ⟨X0,h0,fun X h => le_trans ?_ (hX X h)⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hn,hm,hnone⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn,hm,?_⟩
    rintro ⟨a,z,w,he,ho,hgap⟩
    exact hnone ⟨a,z,w,he,ho,autoPrim hm he,hgap⟩

end Tail24

namespace Tail24
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def twist (x : (ZMod p)) := x^(p/2+2)

lemma twist_sq (hp : p % 4=3) (x : (ZMod p)) : twist x ^ 2 = x^4 := by
  by_cases hx : x=0
  · simp [hx,twist]
  unfold twist
  rw [← pow_mul, show (p/2+2)*2 = p-1+4 by omega, pow_add, ZMod.pow_card_sub_one_eq_one hx, one_mul]

lemma twist_inj (hp : p % 4=3) : Function.Injective (@twist p _) := by
  intro x y he
  have e : (x^2)^2 = (y^2)^2 := by
    rw [← pow_mul, ← pow_mul, show 2*2=4 by decide, ← twist_sq hp, ← twist_sq hp, he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact e
    subst x
    by_cases hy : y=0
    · simp [hy]
    have hodd : Odd (p/2+2) := ⟨p/4+1,by omega⟩
    unfold twist at he
    rw [hodd.neg_pow] at he
    have h2 : (2 : (ZMod p)) ≠ 0 := by
      have a : ¬ p ∣ 2 := by intro hd; have := Nat.le_of_dvd (by decide : 0<2) hd; omega
      simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr a
    exact False.elim ((mul_ne_zero h2 (pow_ne_zero (p/2+2) hy)) (by linear_combination -he))
  · by_cases hx : x=0
    · simp [hx] at e
      simp [hx,e]
    exact False.elim (ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx e hp)

def slope (r : (ZMod p)) (pair : (ZMod p) × (ZMod p)) := (pair.2-r)/twist pair.1

def line (r C : (ZMod p)) := univ.filter fun pair : (ZMod p) × (ZMod p) =>
    pair.1 ≠ 0 ∧ pair.2^2 + C * pair.1^4 = r^2

def menu (C : (ZMod p)) := univ.filter fun h : (ZMod p) => h ≠ 0 ∧ h^2 ≠ -C

lemma slope_facts (hp : p % 4=3) {r C : (ZMod p)} (hr : r ≠ 0) (hC : C ≠ 0)
    {pair : (ZMod p) × (ZMod p)} (hm : pair ∈ line r C) :
    slope r pair ∈ menu C ∧
    (slope r pair ^2+C)*twist pair.1 = -2*r*slope r pair ∧
    pair.2 = r + slope r pair * twist pair.1 := by
  obtain ⟨hx,he⟩ := (mem_filter.mp hm).2
  have ht : twist pair.1 ≠ 0 := pow_ne_zero _ hx
  have h : pair.2 = r + slope r pair * twist pair.1 := by
    rw [slope,div_mul_cancel₀ _ ht]; ring
  have hh : (slope r pair ^2+C)*twist pair.1 = -2*r*slope r pair := by
    apply mul_right_cancel₀ ht
    rw [← twist_sq hp] at he
    conv at he => lhs; lhs; lhs; rw [h]
    linear_combination he
  have hs : slope r pair ≠ 0 := by
    intro hz
    rw [hz] at hh
    simp [hC,ht] at hh
  have h2 : (2 : (ZMod p)) ≠ 0 := by
    have a : ¬ p ∣ 2 := by intro hd; have := Nat.le_of_dvd (by decide : 0<2) hd; omega
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr a
  refine ⟨mem_filter.mpr ⟨mem_univ _,hs,?_⟩,hh,h⟩
  intro heq
  rw [heq,neg_add_cancel,zero_mul] at hh
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hr) hs) hh.symm

lemma line_bound (hp : p % 4=3) {r C : (ZMod p)} (hr : r ≠ 0) (hC : C ≠ 0) :
    (line r C).card ≤ (menu C).card := by
  refine card_le_card_of_injOn (slope r) (fun a ha => (slope_facts hp hr hC ha).1) ?_
  intro a ha b hb he
  obtain ⟨_,ea,fa⟩ := slope_facts hp hr hC ha
  obtain ⟨hm,eb,fb⟩ := slope_facts hp hr hC hb
  rw [he] at ea fa
  have hn : slope r b ^2+C ≠ 0 := fun h => (mem_filter.mp hm).2.2 (eq_neg_of_add_eq_zero_left h)
  have ht := mul_left_cancel₀ hn (ea.trans eb.symm)
  exact Prod.ext (twist_inj hp ht) (by rw [ht] at fa; exact fa.trans fb.symm)
end Tail24

namespace Tail24
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

lemma two_ne (hp : p % 4=3) : (2 : (ZMod p)) ≠ 0 := by
  have a : ¬ p ∣ 2 := by intro hd; have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr a

lemma nonsplit (hp : p % 4=3) (u : (ZMod p)) : 1+u^2 ≠ 0 := by
  intro h
  have he : (1:(ZMod p))^2 = -u^2 := by linear_combination h
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq one_ne_zero he hp

def rt (a : (ZMod p)) := univ.filter fun x : (ZMod p) => x^2=a

lemma rt_size (a : (ZMod p)) : (rt a).card ≤ 2 := by
  by_cases ha : (rt a).Nonempty
  · obtain ⟨x,hx⟩ := ha
    apply le_trans _ (card_le_two (a:=x) (b:=-x))
    apply card_le_card
    intro y hy
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp (((mem_filter.mp hy).2).trans (mem_filter.mp hx).2.symm)
  · simp [not_nonempty_iff_eq_empty.mp ha]

lemma rt_nonzero (hp : p % 4=3) {a : (ZMod p)} (ha : a ≠ 0) (hs : IsSquare a) :
    (rt a).card = 2 := by
  obtain ⟨x,rfl⟩ := hs
  have hx : x ≠ 0 := fun h => ha (by simp [h])
  have hd : x ≠ -x := fun h => (mul_ne_zero (two_ne hp) hx) (by linear_combination h)
  apply le_antisymm (rt_size _)
  rw [← card_pair hd]
  apply card_le_card
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl <;> simp [rt,sq]

lemma hyp_bound (hp : p % 4=3) :
    (∑ v : (ZMod p), (rt (1+v^2)).card) ≤ p := by
  rw [← card_sigma]
  conv => rhs; rw [← ZMod.card p, ← card_univ]
  refine card_le_card_of_injOn (fun a => a.2+a.1) (fun _ _ => mem_univ _) ?_
  rintro ⟨v,x⟩ ha ⟨w,y⟩ hb he
  have hx : x^2=1+v^2 := (mem_filter.mp (mem_sigma.mp ha).2).2
  have hy : y^2=1+w^2 := (mem_filter.mp (mem_sigma.mp hb).2).2
  change x+v=y+w at he
  have h1 : (x+v)*(x-v)=1 := by linear_combination hx
  have h2 : (y+w)*(y-w)=1 := by linear_combination hy
  rw [← he] at h2
  have hn : x+v ≠ 0 := by intro h; simp [h] at h1
  have h3 := mul_left_cancel₀ hn (h1.trans h2.symm)
  have hv : v=w := by apply mul_left_cancel₀ (two_ne hp);linear_combination he - h3
  have he' : x=y := by rw [hv] at he;exact add_right_cancel he
  subst w y
  rfl

def circle (p : ℕ) [Fact p.Prime] :=
  univ.filter fun a : ZMod p × ZMod p => a.1^2+a.2^2=2

lemma circle_bound (hp : p % 4=3) : (circle p).card ≤ p+2 := by
  let C := (circle p).filter fun a => a.1 ≠ 1
  have inc : circle p ⊆ C ∪ {(1,1),(1,-1)} := by
    rintro ⟨x,y⟩ h
    by_cases hx : x=1
    · have he : x^2+y^2=2 := (mem_filter.mp h).2
      subst x
      have hy : y^2=(1:(ZMod p))^2 := by linear_combination he
      apply mem_union_right
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hy
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hx⟩)
  refine (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ card_le_two))
  let m : (ZMod p) × (ZMod p) → (ZMod p) := fun a => (a.2-1)/(a.1-1)
  have key (a : (ZMod p) × (ZMod p)) (ha : a ∈ C) : a.2=1+m a*(a.1-1) ∧
      (1+m a^2)*(a.1-1) = -2*(1+m a) := by
    obtain ⟨hc,hn⟩ := mem_filter.mp ha
    have hn' : a.1-1 ≠ 0 := sub_ne_zero.mpr hn
    have hy : a.2=1+m a*(a.1-1) := by dsimp [m];rw [div_mul_cancel₀ _ hn'];ring
    have he := (mem_filter.mp hc).2
    rw [hy] at he
    exact ⟨hy,by apply mul_right_cancel₀ hn';linear_combination he⟩
  conv => rhs; rw [← ZMod.card p, ← card_univ]
  refine card_le_card_of_injOn m (fun _ _ => mem_univ _) ?_
  intro a ha b hb he
  obtain ⟨ya,xa⟩ := key a ha
  obtain ⟨yb,xb⟩ := key b hb
  rw [he] at ya xa
  have hx := sub_left_inj.mp (mul_left_cancel₀ (nonsplit hp (m b)) (xa.trans xb.symm))
  exact Prod.ext hx (by rw [hx] at ya;exact ya.trans yb.symm)
end Tail24
namespace Tail24
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def vOf (u : (ZMod p)) := (u^2-1)/24

lemma vm (h24 : (24:(ZMod p)) ≠ 0) (u v : (ZMod p)) :
    vOf u = v ↔ u^2=1+24*v := by
  rw [vOf,div_eq_iff h24]
  constructor <;> intro h <;> linear_combination h

def rays (v : (ZMod p)) := (rt (1+24*v)).card

lemma rays_sum (h24 : (24:(ZMod p)) ≠ 0) : (∑ v : (ZMod p), rays v) = p := by
  simp only [rays,rt,← vm h24]
  rw [sum_card_fiberwise_eq_card_filter]
  simp [ZMod.card]

lemma cross_sum (hp : p % 4=3) (h24 : (24:(ZMod p)) ≠ 0) :
    (∑ v : (ZMod p), rays v*rays (-v)) ≤ p+2 := by
  simp only [rays,← card_product]
  rw [← card_sigma]
  apply le_trans _ (circle_bound hp)
  refine card_le_card_of_injOn (fun a => a.2) ?_ ?_
  · rintro ⟨v,x,y⟩ ha
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp ha).2
    have h1 : x^2=1+24*v := (mem_filter.mp hx).2
    have h2 : y^2=1+24*(-v) := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,by change x^2+y^2=2;linear_combination h1+h2⟩
  · rintro ⟨v,x⟩ ha ⟨w,y⟩ hb hxy
    change x=y at hxy
    subst y
    have hv : vOf x.1 = v :=
      (vm h24 _ _).mpr (mem_filter.mp (mem_product.mp (mem_sigma.mp ha).2).1).2
    have hw : vOf x.1 = w :=
      (vm h24 _ _).mpr (mem_filter.mp (mem_product.mp (mem_sigma.mp hb).2).1).2
    rw [hv] at hw
    subst w
    rfl

def bonus (v : (ZMod p)) := if IsSquare (1+v^2) then 0 else rays v

lemma dir_point (hp : p % 4=3) (v : (ZMod p)) :
    2*rays v+2*rays (-v) ≤ 2*(rt (1+v^2)).card+rays v*rays (-v)+2*bonus v+2*bonus (-v) := by
  unfold bonus
  rw [neg_sq]
  split
  next h =>
    rw [rt_nonzero hp (nonsplit hp v) h]
    have a : rays v ≤ 2 := rt_size _
    have b : rays (-v) ≤ 2 := rt_size _
    nlinarith
  next => omega

lemma directions (hp : p % 4=3) (h24 : (24:(ZMod p)) ≠ 0) :
    p ≤ 4*(∑ v : (ZMod p), bonus v)+2 := by
  have h := sum_le_sum (s:=univ) (fun v _ => dir_point hp v)
  simp only [sum_add_distrib,← mul_sum] at h
  have r : (∑ v : (ZMod p), rays (-v)) = ∑ v : (ZMod p), rays v := Equiv.sum_comp (Equiv.neg (ZMod p)) rays
  have b : (∑ v : (ZMod p), bonus (-v)) = ∑ v : (ZMod p), bonus v := Equiv.sum_comp (Equiv.neg (ZMod p)) bonus
  rw [r,b,rays_sum h24] at h
  have c := cross_sum hp h24
  have t := hyp_bound hp
  omega

def profit (u : (ZMod p)) : ℕ := if IsSquare (1+vOf u ^2) then 0 else 1

lemma profit_lower (hp : p % 4=3) (h24 : (24:(ZMod p)) ≠ 0) :
    p ≤ 4*(∑ u : (ZMod p), profit u)+2 := by
  rw [← sum_fiberwise univ vOf profit]
  have eq : ∀ v : (ZMod p), ∑ u : (ZMod p) with vOf u = v, profit u = bonus v := by
    intro v
    let c : ℕ := if IsSquare (1+v^2) then 0 else 1
    calc
      _ = ∑ _u : (ZMod p) with vOf _u = v, c := by
        apply sum_congr rfl
        intro u hu
        unfold profit
        rw [(mem_filter.mp hu).2]
      _ = bonus v := by
        simp only [sum_const,smul_eq_mul,bonus,c,rays,rt,← vm h24]
        split <;> simp
  simp_rw [eq]
  exact directions hp h24
end Tail24
namespace Tail24
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

lemma neg_square (hp : p % 4=3) {a : (ZMod p)} (ha : a ≠ 0) (hn : ¬ IsSquare a) :
    IsSquare (-a) := by
  have h1 : (a^(p/2))^2 = (1:(ZMod p))^2 := by
    rw [← pow_mul,show p/2*2=p-1 by omega,ZMod.pow_card_sub_one_eq_one ha,one_pow]
  have h2 := (sq_eq_sq_iff_eq_or_eq_neg.mp h1).resolve_left (mt (ZMod.euler_criterion p ha).mpr hn)
  have ho : Odd (p/2) := ⟨p/4,by omega⟩
  rw [ZMod.euler_criterion p (neg_ne_zero.mpr ha), ho.neg_pow,h2,neg_neg]

lemma line_rt (hp : p % 4=3) {r C : (ZMod p)} (hr : r ≠ 0) (hc : C ≠ 0) :
    (line r C).card+1+(rt (-C)).card ≤ p := by
  have d1 : Disjoint (menu C) ({0} : Finset (ZMod p)) := by
    simp [menu]
  have d2 : Disjoint (menu C ∪ {0}) (rt (-C)) := by
    rw [disjoint_left]
    intro x hx hx'
    have h := (mem_filter.mp hx').2
    rcases mem_union.mp hx with hh|hh
    · exact (mem_filter.mp hh).2.2 h
    · simp [mem_singleton.mp hh,hc] at h
  have h : (menu C ∪ {0} ∪ rt (-C)).card ≤ p := by
    simpa [ZMod.card] using card_le_univ (menu C ∪ {0} ∪ rt (-C))
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1,card_singleton] at h
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (line_bound hp hr hc) 1) _) h

def coef (u : (ZMod p)) := 2*(1+vOf u ^2)

lemma ordinary (hp : p % 8=7) {r : (ZMod p)} (hr : r ≠ 0) (u : (ZMod p)) :
    (line r (coef u)).card+1+2*profit u ≤ p := by
  have h4 : p % 4=3 := by omega
  have hc : coef u ≠ 0 := mul_ne_zero (two_ne h4) (nonsplit h4 _)
  have h := line_rt h4 hr hc
  unfold profit
  split
  next => omega
  next hn =>
    have hs : IsSquare (-coef u) := by
      rw [coef,← mul_neg]
      exact ((ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (.inr hp)).mul
        (neg_square h4 (nonsplit h4 _) hn)
    rw [rt_nonzero h4 (neg_ne_zero.mpr hc) hs] at h
    omega
end Tail24

namespace Tail24
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def variety (r : (ZMod p)) := univ.filter fun t : (ZMod p) × (ZMod p) × (ZMod p) =>
  t.2.2^2+2*(t.1^4+((t.2.1^2-t.1^2)/24)^2)=r^2

lemma hull (r : (ZMod p)) :
    (variety r).card ≤ (∑ u : (ZMod p), (line r (coef u)).card) +
       (line r (2*(1/24:(ZMod p))^2)).card + 2 := by
  let S (u : (ZMod p)) := (line r (coef u)).image (fun x => (x.1,u*x.1,x.2))
  let T := (line r (2*(1/24:(ZMod p))^2)).image (fun x => ((0:(ZMod p)),x.1,x.2))
  let O : Finset ((ZMod p) × (ZMod p) × (ZMod p)) := {(0,0,r),(0,0,-r)}
  have inc : variety r ⊆ (univ.biUnion S) ∪ T ∪ O := by
    rintro ⟨a,b,s⟩ hm
    have he : s^2+2*(a^4+((b^2-a^2)/24)^2)=r^2 := (mem_filter.mp hm).2
    by_cases ha : a=0
    · subst a
      by_cases hb : b=0
      · subst b
        simp at he
        apply mem_union_right
        simpa [O] using sq_eq_sq_iff_eq_or_eq_neg.mp he
      · apply mem_union_left
        apply mem_union_right
        refine mem_image.mpr ⟨(b,s),mem_filter.mpr ⟨mem_univ _,hb,?_⟩,rfl⟩
        change s^2+2*(1/24:(ZMod p))^2*b^4=r^2
        rw [← he]
        ring
    · apply mem_union_left
      apply mem_union_left
      let u := b/a
      have hu : u*a=b := div_mul_cancel₀ _ ha
      refine mem_biUnion.mpr ⟨u,mem_univ _,mem_image.mpr ⟨(a,s),
        mem_filter.mpr ⟨mem_univ _,ha,?_⟩,by simp [hu]⟩⟩
      change s^2+coef u*a^4=r^2
      rw [← he,← hu,coef,vOf]
      ring
  refine (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ card_le_two))
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))) card_image_le)

lemma variety_bound (hp : p % 8=7) (hbig : 24 < p) {r : (ZMod p)} (hr : r ≠ 0) :
    4*(variety r).card + p ≤ 4*p^2 := by
  have h4 : p % 4=3 := by omega
  have h24 : (24:(ZMod p)) ≠ 0 := by
    have a : ¬ p ∣ 24 := by intro hd; have := Nat.le_of_dvd (by decide : 0<24) hd; omega
    simpa using (ZMod.natCast_eq_zero_iff 24 p).not.mpr a
  have hc : (2*(1/24:(ZMod p))^2) ≠ 0 := mul_ne_zero (two_ne h4) (pow_ne_zero _ (one_div_ne_zero h24))
  have e := line_rt h4 hr hc
  have f := sum_le_sum (s:=univ) (fun u _ => ordinary hp hr u)
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one,← mul_sum] at f
  have g := profit_lower h4 h24
  have h := hull r
  rw [sq]
  omega
end Tail24

namespace Tail24
open Finset
open scoped Classical Nat
variable {p B : ℕ} [Fact p.Prime]

lemma minus_one {q p : ℕ} (h : q ∣ p+1) : (p : ZMod q) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa using (ZMod.natCast_eq_zero_iff (p+1) q).mpr h

omit [Fact p.Prime] in
lemma fac_eight (hb : 24 ≤ B) (hd : B.factorial ∣ p+1) : p % 8=7 := by
  have h := (Nat.dvd_factorial (by decide : 0<8) (by omega : 8 ≤ B)).trans hd
  omega

lemma small_prime (hb : 24 ≤ B) (hd : B.factorial ∣ p+1) {q : ℕ} (hq : q.Prime)
    (hl : q ≤ B) : IsSquare (q : (ZMod p)) := by
  have hp := fac_eight hb hd
  have hx := (Nat.dvd_factorial hq.pos hl).trans hd
  have hqp : p ≠ q := by
    intro h
    rw [h] at hx
    have := hq.one_lt
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr hx)
  let : Fact q.Prime := ⟨hq⟩
  rcases hq.eq_two_or_odd with h|h
  · rw [h,Nat.cast_ofNat]
    exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (.inr hp)
  by_cases h1 : q % 4=1
  · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h1 (by omega : p ≠ 2)).mp
    rw [minus_one hx,ZMod.exists_sq_eq_neg_one_iff]
    omega
  · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega : p % 4=3)
      (by omega : q % 4=3) hqp).mpr
    rw [minus_one hx,ZMod.exists_sq_eq_neg_one_iff]
    omega

lemma small_square (hb : 24 ≤ B) (hd : B.factorial ∣ p+1) (k : ℕ) (hl : k ≤ B) :
    IsSquare (k : (ZMod p)) := by
  induction k using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq => exact small_prime hb hd hq hl
  | mul a b ha hb =>
    rcases eq_or_ne a 0 with rfl|h
    · simp
    rcases eq_or_ne b 0 with rfl|k
    · simp
    rw [Nat.cast_mul]
    exact (ha ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero k)).trans hl)).mul
      (hb ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans hl))

def base (D : ℕ) := (D+1)^2
def limit (D : ℕ) := 2*base D+25

lemma big_p (hd : B.factorial ∣ p+1) (_hb : 24 ≤ B) : B < p := by
  by_contra! h
  have hp : p.Prime := Fact.out
  have h1 := (Nat.dvd_factorial hp.pos h).trans hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr h1)

lemma obtain_root {D d : ℕ} (hd : (limit D).factorial ∣ p+1) (h : d ≤ D) :
    ∃ r : (ZMod p), r ≠ 0 ∧ 2*(base D : (ZMod p))-(d : (ZMod p))^2 = r^2 := by
  have hb : 24 ≤ limit D := by unfold limit;omega
  have hq : d^2 < 2*base D := by unfold base;nlinarith
  have hl : 2*base D-d^2 ≤ limit D := by unfold limit;omega
  have hlt := big_p hd hb
  have hne : ¬p ∣ 2*base D-d^2 := by
    intro hdiv
    have := Nat.le_of_dvd (by omega : 0 < 2*base D-d^2) hdiv
    omega
  obtain ⟨r,hr⟩ := small_square hb hd _ hl
  refine ⟨r,?_,?_⟩
  · intro e
    exact hne ((ZMod.natCast_eq_zero_iff _ _).mp (by rw [hr,e,zero_mul]))
  · rw [Nat.cast_sub hq.le,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hr
    rw [sq r]
    exact hr
end Tail24

namespace Tail24
open Finset Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Classical
variable {q : ℕ} [NeZero q]

noncomputable def recip (q n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = -1 then (n:ℝ)⁻¹ else 0

omit [NeZero q] in
lemma weight_bound {x : ℝ} (hx : x ∈ Set.Ioc 1 2) (n : ℕ) :
    ‖(x-1)*(residueClass (-1 : ZMod q) n / (n : ℝ)^x)‖ ≤
      (if n.Prime then 0 else residueClass (-1 : ZMod q) n)/(n:ℝ) + recip q n := by
  have hy : 0 < x-1 := sub_pos.mpr hx.1
  have hr := residueClass_nonneg (-1 : ZMod q) n
  rw [Real.norm_of_nonneg (by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [recip]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hp : n.Prime
  · by_cases hq : (n : ZMod q) = -1
    · simp only [hp,recip,hq,and_self,ite_true,zero_div,zero_add]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^x)]
      calc
        _ ≤ (x-1)*Real.log (n:ℝ) :=
          mul_le_mul_of_nonneg_left ((residueClass_le _ n).trans vonMangoldt_le_log) hy.le
        _ ≤ (n:ℝ)^(x-1) := by
          rw [← Real.log_rpow hn']
          exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        _ = (n:ℝ)⁻¹*(n:ℝ)^x := by rw [Real.rpow_sub hn',Real.rpow_one,div_eq_inv_mul]
    · simp [recip,hq,residueClass,hp]
  · simp only [hp,recip,false_and,ite_false,add_zero]
    apply le_trans (mul_le_of_le_one_left (by positivity) (by linarith [hx.2] : x-1 ≤ 1))
    apply div_le_div_of_nonneg_left hr hn'
    simpa using Real.rpow_le_rpow_of_exponent_le hu hx.1.le

lemma divergent (q : ℕ) [NeZero q] : ¬ Summable (recip q) := by
  intro hs
  let a : ZMod q := -1
  let f (x : ℝ) (n : ℕ) := (x-1)*(residueClass a n / (n : ℝ)^x)
  have he : ∀ᶠ x : ℝ in 𝓝[>] 1, x ∈ Set.Ioc 1 2 :=
    Ioc_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have h := (summable_residueClass_non_primes_div a).add hs
    have lim (n : ℕ) : Tendsto (fun x => f x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
      rcases n.eq_zero_or_pos with rfl|hn
      · simp [f]
      have hp : (0:ℝ)<n := by exact_mod_cast hn
      have hc : ContinuousAt (fun x => f x n) (1:ℝ) := by
        unfold f
        fun_prop (disch := positivity)
      simpa [f] using tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (1:ℝ)) hc.tendsto
    have hh := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ => 0) h lim
      (he.mono fun x hx n => weight_bound hx n)
    simpa using hh
  have ha : IsUnit a := isUnit_one.neg
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hc : Tendsto (fun x : ℝ => (q.totient:ℝ)⁻¹-(x-1)*C) (𝓝[>] 1) (𝓝 (q.totient:ℝ)⁻¹) := by
    have h : ContinuousAt (fun x : ℝ => (q.totient:ℝ)⁻¹-(x-1)*C) 1 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (1:ℝ)) h.tendsto
  have bad := le_of_tendsto_of_tendsto hc ht (he.mono (by
    intro x hx
    dsimp [f]
    rw [tsum_mul_left]
    have hx' : 0 < x-1 := sub_pos.mpr hx.1
    have h := mul_le_mul_of_nonneg_left (hC hx) hx'.le
    rwa [mul_sub, mul_div_cancel₀ _ hx'.ne'] at h))
  exact (not_lt_of_ge bad) (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero))

lemma primes_many (q : ℕ) [NeZero q] (L : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ q ∣ p+1) ∧ L < ∑ p ∈ s, (p:ℝ)⁻¹ := by
  by_contra! h
  apply divergent q
  apply summable_of_sum_le (c:=L)
  · intro n
    change 0 ≤ recip q n
    unfold recip
    split <;> positivity
  · intro t
    simp only [recip,← sum_filter]
    apply h
    intro p hp
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hp
    exact ⟨ha,(ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add,Nat.cast_one,hb,neg_add_cancel])⟩
end Tail24

namespace Tail24
open Finset
open scoped Classical

def eqn {R : Type} [CommRing R] (D d : ℕ) (t : R × R × R) :=
  24^2 * ((2*t.2.2 + d)^2 + 2*t.1^4) + 2*(t.2.1^2-t.1^2)^2 =
  24^2 * (2*(base D:R)-(d:R)^2)

noncomputable def slab (D d m : ℕ) [NeZero m] :=
  univ.filter fun t : ZMod m × ZMod m × ZMod m => eqn D d t

lemma project {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {D d : ℕ} {t : R × R × R} (h : eqn D d t) : eqn D d (φ t.1,φ t.2.1,φ t.2.2) := by
  unfold eqn at *
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_natCast] using congrArg φ h

lemma slab_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (D d : ℕ) :
    (slab D d (m*n)).card ≤ (slab D d m).card * (slab D d n).card := by
  let e := ZMod.chineseRemainder h
  let f := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let g := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  have key {x y : ZMod (m*n)} (a : f x = f y) (b : g x = g y) : x = y :=
    e.injective (Prod.ext a b)
  rw [← card_product]
  refine card_le_card_of_injOn (fun t =>
    ((f t.1,f t.2.1,f t.2.2),(g t.1,g t.2.1,g t.2.2))) ?_ ?_
  · intro t ht
    have he := (mem_filter.mp ht).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,project f he⟩,
      mem_filter.mpr ⟨mem_univ _,project g he⟩⟩
  · intro a _ b _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (key he.1.1 he.2.1)
      (Prod.ext (key he.1.2.1 he.2.2.1) (key he.1.2.2 he.2.2.2))

lemma slab_prime {D d p : ℕ} [Fact p.Prime] (hd : (limit D).factorial ∣ p+1)
    (h : d ≤ D) : 4*(slab D d p).card+p ≤ 4*p^2 := by
  have hb : 24 ≤ limit D := by unfold limit;omega
  have hp := fac_eight hb hd
  have hbig := hb.trans_lt (big_p hd hb)
  have h24 : (24:ZMod p) ≠ 0 := by
    have a : ¬ p ∣ 24 := by intro hq; have := Nat.le_of_dvd (by decide : 0<24) hq; omega
    simpa using (ZMod.natCast_eq_zero_iff 24 p).not.mpr a
  obtain ⟨r,hr,he⟩ := obtain_root hd h
  have bound : (slab D d p).card ≤ (variety r).card := by
    refine card_le_card_of_injOn (fun t => (t.1,t.2.1,2*t.2.2+d)) ?_ ?_
    · rintro ⟨a,b,z⟩ ht
      have e := (mem_filter.mp ht).2
      unfold eqn at e
      dsimp only at e
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      dsimp only
      rw [← he]
      apply mul_left_cancel₀ (pow_ne_zero 2 h24)
      rw [div_pow]
      have t : (24:ZMod p)^2*((b^2-a^2)^2/24^2)=(b^2-a^2)^2 :=
        mul_div_cancel₀ _ (pow_ne_zero _ h24)
      linear_combination e + 2*t
    · intro a _ b _ he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1 (Prod.ext he.2.1
        (mul_left_cancel₀ (two_ne (by omega : p % 4=3)) (add_right_cancel he.2.2)))
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 bound) p).trans (variety_bound hp hbig hr)
end Tail24
namespace Tail24
open Finset
open scoped Classical

lemma amplify {D : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (limit D).factorial ∣ p+1) :
    ∃ _hm : NeZero (∏ p ∈ s, p), Nat.Coprime 24 (∏ p ∈ s, p) ∧
      ∀ d ≤ D, ((slab D d (∏ p ∈ s, p)).card:ℝ) ≤
       ((∏ p ∈ s, p : ℕ):ℝ)^2 * Real.exp (-(∑ p ∈ s, (p:ℝ)⁻¹)/4) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty,neg_zero,zero_div,Real.exp_zero,mul_one,Nat.cast_one,one_pow]
    refine ⟨inferInstance,by decide,?_⟩
    intro d _
    have b := card_le_univ (slab D d 1)
    simpa [Fintype.card_prod,ZMod.card] using b
  | @insert p s hps ih =>
    have ht : ∀ a ∈ s, Nat.Prime a ∧ (limit D).factorial ∣ a+1 :=
      fun a ha => hs a (mem_insert_of_mem ha)
    obtain ⟨hpp,hd⟩ := hs p (mem_insert_self _ _)
    let : Fact p.Prime := ⟨hpp⟩
    have hb : 24 ≤ limit D := by unfold limit;omega
    have hbig := hb.trans_lt (big_p hd hb)
    have hp24 : Nat.Coprime 24 p := by
      apply Nat.Coprime.symm
      exact hpp.coprime_iff_not_dvd.mpr (fun h =>
        (not_le.mpr hbig) (Nat.le_of_dvd (by decide : 0<24) h))
    have hcop : p.Coprime (∏ a ∈ s, a) := Nat.Coprime.prod_right (fun a ha =>
      (Nat.coprime_primes hpp (ht a ha).1).mpr (by rintro rfl;contradiction))
    obtain ⟨hm,hmc,hc⟩ := ih ht
    let : NeZero (∏ a ∈ s, a) := hm
    rw [prod_insert hps,sum_insert hps]
    refine ⟨inferInstance,hp24.mul_right hmc,?_⟩
    intro d h
    have hp : (0:ℝ)<p := by exact_mod_cast hpp.pos
    have hloc : ((slab D d p).card:ℝ) ≤ (p:ℝ)^2 * Real.exp (-((p:ℝ)⁻¹/4)) := by
      have ht : 4*((slab D d p).card:ℝ)+p ≤ 4*(p:ℝ)^2 := by exact_mod_cast slab_prime hd h
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (sq_nonneg (p:ℝ)))
      have hid : (p:ℝ)^2 * (1-(p:ℝ)⁻¹/4) = (p:ℝ)^2-p/4 := by field_simp
      rw [hid]
      linarith
    have hmul : ((slab D d (p*(∏ a ∈ s, a))).card:ℝ) ≤
        ((slab D d p).card:ℝ) * (slab D d (∏ a ∈ s, a)).card := by exact_mod_cast slab_mul hcop D d
    refine hmul.trans ((mul_le_mul hloc (hc d h) (by positivity) (by positivity)).trans ?_)
    rw [Nat.cast_mul,neg_add,add_div,neg_div,neg_div,Real.exp_add]
    exact le_of_eq (by ring)

lemma choose_mod (D W : ℕ) :
    ∃ m : ℕ, ∃ _hm : NeZero m, Nat.Coprime 24 m ∧
      ∀ d ≤ D, W * (slab D d m).card ≤ m^2 := by
  have : NeZero (limit D).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  obtain ⟨s,hs,hL⟩ := primes_many (limit D).factorial (4*(W:ℝ))
  obtain ⟨hm,hmc,hc⟩ := amplify s hs
  refine ⟨_,hm,hmc,?_⟩
  intro d hd
  let u := (∑ p ∈ s, (p:ℝ)⁻¹)/4
  have hu : (W:ℝ) ≤ Real.exp u := by
    apply le_trans _ (Real.add_one_le_exp u)
    unfold u
    linarith
  have h := mul_le_mul hu (hc d hd) (by positivity) (Real.exp_pos _).le
  rw [neg_div,← show u = (∑ p ∈ s, (p:ℝ)⁻¹)/4 from rfl, mul_left_comm,← Real.exp_add,
    ← sub_eq_add_neg,sub_self,Real.exp_zero,mul_one] at h
  exact_mod_cast h
end Tail24

namespace Tail24
open Finset
open scoped Classical

def inAP (D m n : ℕ) := n % 24=23 ∧ (n : ZMod m) = (base D : ZMod m)

def unpack {m : ℕ} (i : ℕ) (x : ZMod m) := x.val + m*i

def value (a b z d : ℕ) :=
    (a^2)^2+((b^2-a^2)/24)^2+z^2+(z+d)^2

noncomputable def box (D d m l : ℕ) [NeZero m] :=
  ((range l ×ˢ range (5*l) ×ˢ range (m*l^2)) ×ˢ slab D d m).image
    (fun t => value (unpack t.1.1 t.2.1) (unpack t.1.2.1 t.2.2.1) (unpack t.1.2.2 t.2.2.2) d)

lemma box_card (D d m l : ℕ) [NeZero m] :
    (box D d m l).card ≤ 5*m*l^4*(slab D d m).card := by
  apply card_image_le.trans
  rw [card_product,card_product,card_product,card_range,card_range,card_range]
  exact le_of_eq (by ring)

lemma in_slab {D m n a b y z d : ℕ} [NeZero m] (hn : inAP D m n)
    (he : n = (a^2)^2+y^2+z^2+(z+d)^2) (hb : a^2+24*y=b^2) :
    ((a:ZMod m),(b:ZMod m),(z:ZMod m)) ∈ slab D d m := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold eqn
  dsimp only
  have h : (a:ZMod m)^2+24*(y:ZMod m)=(b:ZMod m)^2 := by simpa using congrArg (fun i : ℕ => (i : ZMod m)) hb
  rw [← hn.2,he,← h]
  push_cast
  ring

lemma in_box {D m n l : ℕ} [NeZero m] (hn : inAP D m n) (hl : n < (m*l)^4)
    (h : ¬ Gap D n) : n ∈ (range (D+1)).biUnion (fun d => box D d m l) := by
  unfold Gap at h
  push Not at h
  obtain ⟨x,y,z,w,hnw,hz,⟨a,ha⟩,⟨b,hb⟩,hw⟩ := h
  rw [← sq] at ha hb
  subst x
  let d := w-z
  have hd : d ≤ D := by unfold d;omega
  have he : n = (a^2)^2+y^2+z^2+(z+d)^2 := by rw [show z+d=w by unfold d;omega,hnw]
  have hl' : n < ((m*l)^2)^2 := by rw [← pow_mul];exact hl
  have ha : a^2 < (m*l)^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have hy : y < (m*l)^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have hz' : z < (m*l)^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have hm := NeZero.pos m
  have da : a/m < l := (Nat.div_lt_iff_lt_mul hm).mpr
    (by rw [Nat.mul_comm];exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp ha)
  have db : b/m < 5*l := by
    rw [Nat.div_lt_iff_lt_mul hm,← Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0),← hb]
    nlinarith
  have dz : z/m < m*l^2 := by
    rw [Nat.div_lt_iff_lt_mul hm,show m*l^2*m=(m*l)^2 by ring]
    exact hz'
  have recov (i : ℕ) : unpack (i/m) (i:ZMod m) = i := by
    rw [unpack,ZMod.val_natCast,Nat.mod_add_div]
  refine mem_biUnion.mpr ⟨d,mem_range.mpr (by omega),mem_image.mpr
    ⟨((a/m,b/m,z/m),((a:ZMod m),(b:ZMod m),(z:ZMod m))),mem_product.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr da,mem_product.mpr ⟨mem_range.mpr db,mem_range.mpr dz⟩⟩,
       in_slab hn he hb⟩,?_⟩⟩
  dsimp only
  rw [recov,recov,recov,value,← hb,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide),← he]

lemma ap_lower {D m X : ℕ} [NeZero m] (hc : Nat.Coprime 24 m) (hx : 48*m ≤ X) :
    X ≤ 48*m*((Icc 1 X).filter (inAP D m)).card := by
  let s := Nat.chineseRemainder hc 23 (base D)
  have hs : s.val < 24*m := Nat.chineseRemainder_lt_mul hc _ _ (by decide) (NeZero.ne m)
  have h1 : s.val % 24=23 := s.property.1
  have h2 : (s.val : ZMod m)=(base D:ZMod m) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.2
  have hm : 0<24*m := Nat.mul_pos (by decide) (NeZero.pos m)
  have cnt : (range (X/(24*m))).card ≤ ((Icc 1 X).filter (inAP D m)).card := by
    refine card_le_card_of_injOn (fun k => s.val+k*(24*m)) ?_ ?_
    · intro k hk
      have hh := (Nat.le_div_iff_mul_le hm).mp (Nat.succ_le_of_lt (mem_range.mp hk))
      rw [Nat.succ_mul] at hh
      change s.val+k*(24*m) ∈ _
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_,?_⟩
      · rw [show k*(24*m)=24*(k*m) by ring,Nat.add_mul_mod_self_left,h1]
      · simp [h2]
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel h)
  rw [card_range] at cnt
  apply le_trans _ (Nat.mul_le_mul_left (48*m) cnt)
  have ht := Nat.lt_div_mul_add (a:=X) hm
  nlinarith
end Tail24
namespace Tail24
open Finset
open scoped Classical

lemma box_scale {m X : ℕ} [NeZero m] (hx : m^4 ≤ X) :
    ∃ l : ℕ, X < (m*l)^4 ∧ (m*l)^4 ≤ 16*X := by
  let k := X.sqrt.sqrt
  have hk : k^4 ≤ X := by
    rw [show k^4=(k^2)^2 by ring]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' X.sqrt) 2).trans (Nat.sqrt_le' _)
  have hks : X < (k+1)^4 := by
    rw [show (k+1)^4=((k+1)^2)^2 by ring]
    exact (Nat.lt_succ_sqrt' X).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' X.sqrt)) 2)
  have hkm : m < k+1 := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (hx.trans_lt hks)
  refine ⟨k/m+1,hks.trans_le (Nat.pow_le_pow_left ?_ 4),?_⟩
  · rw [Nat.mul_comm,Nat.add_mul,one_mul]
    exact Nat.lt_div_mul_add (NeZero.pos m)
  · have ht : m*(k/m+1) ≤ 2*k := by
      rw [Nat.mul_comm,Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self k m
      omega
    apply (Nat.pow_le_pow_left ht 4).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left 16 hk

lemma bound_boxes {D m l X : ℕ} [NeZero m] (hl : (m*l)^4 ≤ 16*X)
    (hc : ∀ d ≤ D, 7680*(D+1)*(slab D d m).card ≤ m^2) :
    96*m*((range (D+1)).biUnion (fun d => box D d m l)).card ≤ X := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos D)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16)
  apply le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)))
  rw [mul_sum,mul_sum,mul_sum]
  have point (d : ℕ) (hd : d ∈ range (D+1)) :
      16*((D+1)*(96*m*(box D d m l).card)) ≤ 16*X := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (box_card D d m l))))
    calc
      _ = (m^2*l^4)*(7680*(D+1)*(slab D d m).card) := by ring
      _ ≤ (m^2*l^4)*m^2 := Nat.mul_le_mul_left _ (hc d (Nat.le_of_lt_succ (mem_range.mp hd)))
      _ = (m*l)^4 := by ring
      _ ≤ _ := hl
  apply le_trans (sum_le_sum point)
  rw [sum_const,card_range,smul_eq_mul,Nat.succ_eq_add_one]
  exact le_of_eq (by ring)

theorem sparse_gap : Thin := by
  intro D
  obtain ⟨m,hm,hcop,hc⟩ := choose_mod D (7680*(D+1))
  let : NeZero m := hm
  have hm' := NeZero.pos m
  refine ⟨(96*(m:ℝ))⁻¹,by positivity,max (48*m) (m^4),by omega,?_⟩
  intro X hx
  obtain ⟨l,hl,hle⟩ := box_scale (le_of_max_le_right hx)
  let S := (Icc 1 X).filter (inAP D m)
  let G := (Icc 1 X).filter fun n => n % 24=23 ∧ Gap D n
  let T := (range (D+1)).biUnion fun d => box D d m l
  have inc : S ⊆ G ∪ T := by
    intro n hn
    obtain ⟨hn,ha⟩ := mem_filter.mp hn
    by_cases hg : Gap D n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,ha.1,hg⟩)
    · exact mem_union_right _ (in_box ha ((mem_Icc.mp hn).2.trans_lt hl) hg)
  have h1 : X ≤ 48*m*(G.card+T.card) :=
    (ap_lower (D:=D) hcop (le_of_max_le_left hx)).trans
      (Nat.mul_le_mul_left _ ((card_le_card inc).trans (card_union_le _ _)))
  have h2 : 96*m*T.card ≤ X := bound_boxes hle hc
  have h3 : X ≤ 96*m*G.card := by nlinarith
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ)<96*m)]
  exact_mod_cast h3

theorem finish (hc : Cover) : Frozen := reduceTail sparse_gap hc
end Tail24

namespace Tail24
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

lemma int_dvd {m : ℕ} {z : ℤ} : (m:ℤ) ∣ z ↔ (z : ZMod m) = 0 := by
  simpa [Int.modEq_iff_dvd,eq_comm] using (ZMod.intCast_eq_intCast_iff 0 z m).symm

lemma quadratic_lift (A b c x₀ : ℤ) (h0 : (p:ℤ) ∣ c*x₀^2+b*x₀-A)
    (hu : (2*(c:(ZMod p))*x₀+b : (ZMod p)) ≠ 0) (j : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(j+1) ∣ c*x^2+b*x-A ∧ (x:(ZMod p)) = x₀ := by
  induction j with
  | zero => exact ⟨x₀,by simpa using h0,rfl⟩
  | succ j ih =>
    obtain ⟨x,⟨e,he⟩,hx⟩ := ih
    let v : (ZMod p) := -(e:(ZMod p))/(2*(c:(ZMod p))*x₀+b)
    let u : ℤ := v.val
    have hv : (u:(ZMod p)) = v := by simp [u]
    have he' : (p:ℤ) ∣ e+u*(2*c*x+b) := by
      apply int_dvd.mpr
      push_cast
      rw [hv,hx]
      unfold v
      rw [div_mul_cancel₀ _ hu,← sub_eq_add_neg,sub_self]
    refine ⟨x+(p:ℤ)^(j+1)*u,?_,?_⟩
    · have hd : (p:ℤ) ∣ e+u*(2*c*x+b)+p^(j+1)*c*u^2 :=
        dvd_add he' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_pow_self _ (Nat.succ_ne_zero j)) _) _)
      rw [pow_succ (p:ℤ) (j+1)]
      convert mul_dvd_mul_left ((p:ℤ)^(j+1)) hd using 1
      linear_combination he
    · push_cast
      simp [hx]

lemma odd_root (hp : p ≠ 2) {A : ℤ} {x : (ZMod p)} (hx : x ≠ 0) (h : x^2=(A:(ZMod p))) (k : ℕ) :
    IsSquare (A:ZMod (p^(k+1))) := by
  have ht : (2:(ZMod p)) ≠ 0 := by
    have hq : Nat.Prime p := Fact.out
    have hn : ¬ p ∣ 2 := fun e => hp ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp e).symm
    simpa using (ZMod.natCast_eq_zero_iff _ _).not.mpr hn
  obtain ⟨u,hu,_⟩ := quadratic_lift (p:=p) A 0 1 (x.val:ℤ)
    (int_dvd.mpr (by simp [h])) (by simp [ht,hx]) k
  have he : ((p^(k+1):ℕ):ℤ) ∣ (u^2-A) := by simpa using hu
  have hh := int_dvd.mp he
  push_cast at hh
  exact ⟨(u : ZMod (p^(k+1))),by rw [← sq];exact (sub_eq_zero.mp hh).symm⟩

lemma binary_root {A : ℤ} (h : (A:ZMod 8)=1) (k : ℕ) :
    IsSquare (A:ZMod (2^(k+1))) := by
  have h1 : ((8:ℕ):ℤ) ∣ A-1 := int_dvd.mpr (by simp [h])
  obtain ⟨a,ha⟩ := h1
  obtain ⟨x,hx,_⟩ := quadratic_lift (p:=2) a 1 2 a
    (by norm_num) (by norm_num; rw [show (4:ZMod 2)=0 by decide];simp) k
  have he : ((2^(k+1):ℕ):ℤ) ∣ (1+4*x)^2-A := by
    push_cast
    norm_num at ha hx
    convert dvd_mul_of_dvd_right hx 8 using 1
    linear_combination -ha
  have hh := int_dvd.mp he
  push_cast at hh
  exact ⟨1+4*(x:ZMod (2^(k+1))),by rw [← sq];exact (sub_eq_zero.mp hh).symm⟩
end Tail24

namespace Tail24
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def pairs {R : Type} [CommRing R] [Fintype R] [DecidableEq R] (a : R) :=
  univ.filter fun t : R × R => t.1^2+t.2^2=a

lemma pairs_lower {a : (ZMod p)} (ha : a ≠ 0) (hp : p ≠ 2) :
    p ≤ (pairs a).card+3 := by
  obtain ⟨x,y,he⟩ := ZMod.sq_add_sq p a
  have ht : (2:(ZMod p)) ≠ 0 := by
    have hq : Nat.Prime p := Fact.out
    have hn : ¬ p ∣ 2 := fun e => hp ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp e).symm
    simpa using (ZMod.natCast_eq_zero_iff _ _).not.mpr hn
  let B := univ.filter fun m : (ZMod p) => x+m*y=0
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm n hn
    have h1 : x+m*y=0 := (mem_filter.mp hm).2
    have h2 : x+n*y=0 := (mem_filter.mp hn).2
    by_cases hy : y=0
    · rw [hy,mul_zero,add_zero] at h1
      simp [h1,hy] at he
      exact (ha he.symm).elim
    exact mul_right_cancel₀ hy (add_left_cancel (h1.trans h2.symm))
  let G := univ \ (rt (-1:(ZMod p)) ∪ B)
  have hG : p ≤ G.card+3 := by
    have e := card_sdiff_add_card_eq_card (subset_univ (rt (-1:(ZMod p)) ∪ B))
    rw [card_univ,ZMod.card] at e
    have := (card_union_le _ _).trans (Nat.add_le_add (rt_size (-1:(ZMod p))) hB)
    unfold G
    omega
  let s (m : (ZMod p)) := 2*(x+m*y)/(1+m^2)
  have key (m : (ZMod p)) (hm : m ∈ G) : s m ≠ 0 ∧ (1+m^2)*s m = 2*(x+m*y) := by
    have hn := (mem_sdiff.mp hm).2
    have h1 : 1+m^2 ≠ 0 := fun h => hn (mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _,by linear_combination h⟩))
    have h2 : x+m*y ≠ 0 := fun h => hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact ⟨div_ne_zero (mul_ne_zero ht h2) h1,mul_div_cancel₀ _ h1⟩
  apply hG.trans
  apply Nat.add_le_add_right
  refine card_le_card_of_injOn (fun m => (x-s m,y-m*s m)) ?_ ?_
  · intro m hm
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (x-s m)^2+(y-m*s m)^2=a
    linear_combination he + s m * (key m hm).2
  · intro m hm n hn heq
    simp only [Prod.mk.injEq,sub_right_inj] at heq
    exact mul_right_cancel₀ (key n hn).1 (by rw [← heq.2,heq.1])

def head {R : Type} [CommRing R] (a : R) := a^4+(a+6)^2

lemma few_head (n : (ZMod p)) : (univ.filter fun a : (ZMod p) => head a=n).card ≤ 4 := by
  let g : Polynomial (ZMod p) := (Polynomial.X+Polynomial.C 6)^2 - Polynomial.C n
  let f : Polynomial (ZMod p) := Polynomial.X^4+g
  have dg : g.natDegree ≤ 2 := by
    unfold g
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have df : f.natDegree = 4 := by
    unfold f
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    omega
  have hn : f ≠ 0 := by intro h;simp [h] at df
  apply le_trans _ ((Polynomial.card_roots' f).trans df.le)
  apply le_trans _ (Multiset.toFinset_card_le _)
  apply card_le_card
  intro a ha
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot.def]
  have he := (mem_filter.mp ha).2
  unfold head at he
  simp [f,g]
  linear_combination he

lemma many_fibers {α β : Type} [Fintype β] [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (k : ℕ) (hf : ∀ b ∈ t, k ≤ (s.filter fun a => f a=b).card) :
    t.card*k ≤ s.card := by
  have h := sum_le_sum hf
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at h
  exact h.trans (card_filter_le _ _)

lemma many_lifts {m q l : ℕ} [NeZero m] [NeZero q] (he : m=q*l) (hd : q ∣ m)
    (r : ZMod q) :
    l ≤ (univ.filter fun a : ZMod m => ZMod.castHom hd (ZMod q) a = r).card := by
  have hm := NeZero.pos q
  conv => lhs; rw [← card_range l]
  refine card_le_card_of_injOn (fun i => ((r.val+q*i:ℕ):ZMod m)) ?_ ?_
  · intro i _
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [map_natCast]; simp⟩
  · intro i hi j hj h
    have hlt (a : ℕ) (ha : a ∈ range l) : r.val+q*a < m := by
      have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (mem_range.mp ha))
      rw [Nat.mul_succ] at this
      have := r.val_lt
      omega
    have t := congrArg ZMod.val h
    change ((↑(r.val+q*i) : ZMod m)).val = ((↑(r.val+q*j) : ZMod m)).val at t
    rw [ZMod.val_cast_of_lt (hlt i hi),ZMod.val_cast_of_lt (hlt j hj)] at t
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel t)
end Tail24

namespace Tail24
open Finset
open scoped Classical
variable {p k : ℕ} [Fact p.Prime]

lemma lift_square (hp : p ≠ 2) (π : (ZMod (p^(k+1))) →+* (ZMod p)) {u : (ZMod (p^(k+1)))} {x : (ZMod p)} (hx : x ≠ 0)
    (he : x^2=π u) : ∃ z : (ZMod (p^(k+1))), z^2=u ∧ π z=x := by
  have h : x^2 = ((u.val:ℤ):(ZMod p)) := by
    rw [he]
    simpa only [map_natCast,Int.cast_natCast] using (congrArg π (ZMod.natCast_zmod_val u)).symm
  obtain ⟨z,hz⟩ := odd_root hp hx h k
  have hu : z^2=u := by simpa [sq] using hz.symm
  have heq : (π z)^2=x^2 := by rw [← map_pow,hu,he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with e|e
  · exact ⟨z,hu,e⟩
  exact ⟨-z,by rw [neg_sq,hu],by rw [map_neg,e,neg_neg]⟩

def cut (p k : ℕ) := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)

lemma pairs_lift (hp : p ≠ 2) {u : (ZMod (p^(k+1)))} (hu : cut p k u ≠ 0) :
    (pairs (cut p k u)).card * p^k ≤ (pairs u).card := by
  let π := cut p k
  apply many_fibers _ _ (fun t => (π t.1,π t.2))
  rintro ⟨x,y⟩ h
  have he : x^2+y^2=π u := (mem_filter.mp h).2
  have aux (r : (ZMod p)) : p^k ≤ (univ.filter fun a : (ZMod (p^(k+1))) => π a = r).card :=
    many_lifts (pow_succ' p k) (dvd_pow_self p (Nat.succ_ne_zero k)) r
  by_cases hx : x ≠ 0
  · apply (aux y).trans
    apply card_le_card_of_surjOn Prod.snd
    intro w hw
    have ew : π w=y := (mem_filter.mp hw).2
    have e : x^2=π (u-w^2) := by rw [map_sub,map_pow,ew,← he,add_sub_cancel_right]
    obtain ⟨z,hz,ez⟩ := lift_square hp π hx e
    exact ⟨(z,w),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (show z^2+w^2=u by rw [hz,sub_add_cancel])⟩,Prod.ext ez ew⟩,rfl⟩
  · have hy : y ≠ 0 := by
      intro h
      apply hu
      change π u=0
      rw [← he,not_ne_iff.mp hx,h]
      norm_num
    apply (aux x).trans
    apply card_le_card_of_surjOn Prod.fst
    intro z hz
    have ez : π z=x := (mem_filter.mp hz).2
    have e : y^2=π (u-z^2) := by rw [map_sub,map_pow,ez,← he,add_sub_cancel_left]
    obtain ⟨w,hw,ew⟩ := lift_square hp π hy e
    exact ⟨(z,w),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (show z^2+w^2=u by rw [hw,add_sub_cancel])⟩,Prod.ext ez ew⟩,rfl⟩

def loc {S : Type} [CommRing S] [Fintype S] [DecidableEq S] (n : S) :=
  univ.filter fun t : S × S × S => head t.1+t.2.1^2+t.2.2^2=n

lemma loc_card {S : Type} [CommRing S] [Fintype S] [DecidableEq S] (n : S) :
    (loc n).card = ∑ a : S, (pairs (n-head a)).card := by
  rw [← card_sigma]
  refine card_bij (fun t _ => ⟨t.1,t.2⟩) ?_ ?_ ?_
  · intro t ht
    have e := (mem_filter.mp ht).2
    refine mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    dsimp only
    linear_combination e
  · rintro ⟨x,u⟩ _ ⟨y,v⟩ _ h
    simpa using h
  · rintro ⟨x,y,z⟩ h
    have e : y^2+z^2=n-head x := (mem_filter.mp (mem_sigma.mp h).2).2
    refine ⟨(x,y,z),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    change head x+y^2+z^2=n
    linear_combination e

lemma odd_density (hp : p ≠ 2) (n : (ZMod (p^(k+1)))) :
    (p-4)*(p-3)*(p^k)^2 ≤ (loc n).card := by
  let π := cut p k
  let G := univ.filter fun a : (ZMod p) => head a ≠ π n
  let H := univ.filter fun a : (ZMod (p^(k+1))) => head (π a) ≠ π n
  have hG : p-4 ≤ G.card := by
    have h := card_filter_add_card_filter_not (s:=univ) (fun a : (ZMod p) => head a=π n)
    rw [card_univ,ZMod.card] at h
    have := few_head (π n)
    change p-4 ≤ (univ.filter (fun a : (ZMod p) => ¬head a=π n)).card
    omega
  have hH : G.card*p^k ≤ H.card := by
    apply many_fibers _ _ π
    intro b hb
    apply (many_lifts (pow_succ' p k) (dvd_pow_self p (Nat.succ_ne_zero k)) b).trans
    apply card_le_card
    intro a ha
    have ea : π a=b := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [ea];exact (mem_filter.mp hb).2⟩,ea⟩
  rw [loc_card]
  have ha (a : (ZMod (p^(k+1)))) (hh : a ∈ H) : (p-3)*p^k ≤ (pairs (n-head a)).card := by
    have he : cut p k (n-head a) ≠ 0 := by
      change π (n-head a) ≠ 0
      rw [map_sub,sub_ne_zero]
      simpa only [head,map_add,map_pow,map_ofNat] using Ne.symm (mem_filter.mp hh).2
    exact (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr (pairs_lower he hp))).trans
      (pairs_lift hp he)
  apply le_trans _ (sum_le_sum_of_subset (f:=fun a => (pairs (n-head a)).card) (subset_univ H))
  apply le_trans _ (sum_le_sum ha)
  rw [sum_const,smul_eq_mul,show (p-4)*(p-3)*(p^k)^2=(p-4)*p^k*((p-3)*p^k) by ring]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hG).trans hH)
end Tail24

namespace Tail24
open Finset
open scoped Classical

lemma three_density {n k : ℕ} (hn : n % 24=23) :
    (3^k)^2 ≤ (loc (n:ZMod (3^(k+1)))).card := by
  let π := cut 3 k
  let H := univ.filter fun a : ZMod (3^(k+1)) => π a=0
  have hH : 3^k ≤ H.card :=
    many_lifts (pow_succ' 3 k) (dvd_pow_self 3 (Nat.succ_ne_zero k)) 0
  rw [loc_card]
  have ha (a : ZMod (3^(k+1))) (hh : a ∈ H) : 3^k ≤ (pairs (n-head a)).card := by
    have he : cut 3 k (n-head a) ≠ 0 := by
      change π (n-head a) ≠ 0
      have hx : π a=0 := (mem_filter.mp hh).2
      have hn' : (n:ZMod 3)=(2:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
        unfold Nat.ModEq;omega)
      rw [head,map_sub,map_natCast,map_add,map_pow,map_pow,map_add,map_ofNat,hx,hn']
      decide
    apply le_trans _ (pairs_lift (by decide : 3 ≠ 2) he)
    obtain ⟨x,y,hxy⟩ := ZMod.sq_add_sq 3 (cut 3 k (n-head a))
    have hc := card_pos.mpr (show (pairs (cut 3 k (n-head a))).Nonempty from
      ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy⟩⟩)
    exact Nat.le_mul_of_pos_left _ hc
  apply le_trans _ (sum_le_sum_of_subset (f:=fun a => (pairs (n-head a)).card) (subset_univ H))
  apply le_trans _ (sum_le_sum ha)
  rw [sum_const,smul_eq_mul,sq]
  exact Nat.mul_le_mul_right _ hH

lemma two_density {n k : ℕ} (hn : n % 24=23) :
    (2^k)^2 ≤ (loc (n:ZMod (2^(k+3)))).card := by
  let m := 2^(k+3)
  have hm : m = 8*2^k := by unfold m;rw [pow_add,mul_comm];rfl
  have hd : 8 ∣ m := ⟨_,hm⟩
  let π := ZMod.castHom hd (ZMod 8)
  let A := univ.filter fun a : ZMod m => π a=1
  let B := univ.filter fun a : ZMod m => π a=2
  have ha : 2^k ≤ A.card := many_lifts hm hd 1
  have hb : 2^k ≤ B.card := many_lifts hm hd 2
  rw [sq]
  apply (Nat.mul_le_mul ha hb).trans
  rw [← card_product]
  apply card_le_card_of_surjOn (fun t => (t.1,t.2.1))
  rintro ⟨a,b⟩ h
  obtain ⟨h1,h2⟩ := mem_product.mp h
  have h1' : π a = 1 := (mem_filter.mp h1).2
  have h2' : π b = 2 := (mem_filter.mp h2).2
  let t : ZMod m := n-head a-b^2
  have hn' : (n:ZMod 8)=(7:ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
    unfold Nat.ModEq;omega)
  have hh : ((t.val:ℤ):ZMod 8)=1 := by
    have ht : ((t.val:ℤ):ZMod 8)=π t := by
      simpa only [map_natCast,Int.cast_natCast] using congrArg π (ZMod.natCast_zmod_val t)
    rw [ht]
    unfold t head
    rw [map_sub,map_sub,map_natCast,map_add,map_pow,map_pow,map_add,map_ofNat,map_pow,h1',h2',hn']
    decide
  obtain ⟨w,hw⟩ := binary_root hh (k+2)
  have he : t=w^2 := by simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,sq] using hw
  refine ⟨(a,b,w),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  change head a+b^2+w^2=(n:ZMod m)
  rw [← he]
  unfold t
  ring
end Tail24

namespace Tail24
open Finset
open scoped Classical

lemma loc_mul {m t : ℕ} [NeZero m] [NeZero t] (h : m.Coprime t) (n : ℕ) :
    (loc (n:ZMod m)).card * (loc (n:ZMod t)).card ≤ (loc (n:ZMod (m*t))).card := by
  let e := ZMod.chineseRemainder h
  let f := e.symm
  rw [← card_product]
  refine card_le_card_of_injOn (fun a => (f (a.1.1,a.2.1),f (a.1.2.1,a.2.2.1),
    f (a.1.2.2,a.2.2.2))) ?_ ?_
  · rintro ⟨⟨x,y,z⟩,⟨u,v,w⟩⟩ ha
    obtain ⟨h1,h2⟩ := mem_product.mp ha
    have h1' : head x+y^2+z^2=n := (mem_filter.mp h1).2
    have h2' : head u+v^2+w^2=n := (mem_filter.mp h2).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    apply e.injective
    simp only [head,map_add,map_pow,map_ofNat,map_natCast,f,RingEquiv.apply_symm_apply]
    exact Prod.ext h1' h2'
  · rintro ⟨⟨x,y,z⟩,⟨u,v,w⟩⟩ _ ⟨⟨x',y',z'⟩,⟨u',v',w'⟩⟩ _ he
    simp only [Prod.mk.injEq,f.injective.eq_iff] at he
    simp only [Prod.mk.injEq]
    tauto

lemma local_factor {p n : ℕ} [Fact p.Prime] (hn : n % 24=23) (k : ℕ) :
    ((p^(k+3):ℕ):ℝ)^2 * Real.exp (-(40/(p:ℝ))) ≤
      ((loc (n:ZMod (p^(k+3)))).card:ℝ) := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hp : Nat.Prime p := Fact.out
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have e : ((20/(p:ℝ))+1)^2 ≤ Real.exp (40/(p:ℝ)) := by
    rw [show (40/(p:ℝ)) = 20/p+20/p by ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  by_cases h2 : p=2
  · subst p
    apply le_trans _ (mul_le_mul (Nat.cast_le.mpr (two_density (k:=k) hn)) e
      (sq_nonneg _) (by positivity))
    push_cast
    rw [pow_add]
    nlinarith [sq_nonneg ((2:ℝ)^k)]
  by_cases h3 : p=3
  · subst p
    apply le_trans _ (mul_le_mul (Nat.cast_le.mpr (three_density (k:=k+2) hn)) e
      (sq_nonneg _) (by positivity))
    push_cast
    rw [show k+3=(k+2)+1 by omega,pow_succ _ (k+2)]
    nlinarith [sq_nonneg ((3:ℝ)^(k+2))]
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have := hp.eq_two_or_odd
    omega
  have h5' : (5:ℝ) ≤ p := by exact_mod_cast h5
  have aux : (p:ℝ) ≤ (p-4:ℝ)*(20/(p:ℝ)+1) := by
    field_simp
    linarith
  apply le_trans _ (mul_le_mul (Nat.cast_le.mpr (odd_density (k:=k+2) h2 (n:ZMod (p^(k+3))))) e
    (sq_nonneg _) (by positivity))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 4≤p),Nat.cast_sub (by omega : 3≤p)]
  push_cast
  rw [show k+3=(k+2)+1 by omega,pow_succ _ (k+2),mul_pow]
  calc
    _ ≤ ((p:ℝ)^(k+2))^2*((p-4:ℝ)*(20/p+1))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le aux 2) (sq_nonneg _)
    _ = ((p-4:ℝ)*(p-4:ℝ)*((p:ℝ)^(k+2))^2)*(20/p+1)^2 := by ring
    _ ≤ _ := by gcongr <;> linarith

lemma density_product {n : ℕ} (hn : n % 24=23) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ _hm : NeZero (∏ p ∈ s, p^(k+3)),
      ((∏ p ∈ s, p^(k+3) : ℕ):ℝ)^2 * Real.exp (-(∑ p ∈ s, 40/(p:ℝ))) ≤
        ((loc (n:ZMod (∏ p ∈ s, p^(k+3)))).card:ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty,neg_zero,Real.exp_zero,mul_one,Nat.cast_one,one_pow]
    refine ⟨inferInstance,?_⟩
    have h : 1 ≤ (loc (n:ZMod 1)).card := card_pos.mpr ⟨(0,0,0),
      mem_filter.mpr ⟨mem_univ _,Subsingleton.elim _ _⟩⟩
    exact_mod_cast h
  | @insert p s hnmem ih =>
    have ht : ∀ a ∈ s, Nat.Prime a := fun a ha => hs a (mem_insert_of_mem ha)
    have hp := hs p (mem_insert_self _ _)
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨hm,hc⟩ := ih ht
    let : NeZero (∏ a ∈ s, a^(k+3)) := hm
    have hcop : (p^(k+3)).Coprime (∏ a ∈ s, a^(k+3)) := by
      apply Nat.Coprime.prod_right
      intro a ha
      exact (((Nat.coprime_primes hp (ht a ha)).mpr (by rintro rfl;contradiction)).pow_left _).pow_right _
    rw [prod_insert hnmem,sum_insert hnmem]
    refine ⟨inferInstance,?_⟩
    have hh := mul_le_mul (local_factor (p:=p) hn k) hc (by positivity) (by positivity)
    apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr (loc_mul hcop n))
    rw [Nat.cast_mul (loc _).card]
    apply le_trans _ hh
    rw [Nat.cast_mul,neg_add,Real.exp_add]
    exact le_of_eq (by ring)
end Tail24

namespace Tail24
open Finset
open scoped Classical

lemma log_p_sum {N : ℕ} (hn : 0<N) :
    ∑ p ∈ N.factorial.primeFactors, Real.log (p:ℝ) / p ≤ 2 * Real.log (N:ℝ) := by
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hf := Nat.factorial_pos N
  have hF : (0:ℝ)<N.factorial := by exact_mod_cast hf
  have hq (p : ℕ) (hp : p ∈ N.factorial.primeFactors) :
      (N:ℝ) * (Real.log (p:ℝ)/p) ≤
      2*((N.factorial.factorization p:ℝ)*Real.log (p:ℝ)) := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hl := hpp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
    have hd : N/p ≤ N.factorial.factorization p := by
      rw [Nat.factorization_factorial hpp (show Nat.log p N < Nat.log p N+2 by omega)]
      have hmem : 1 ∈ Ico 1 (Nat.log p N+2) := mem_Ico.mpr ⟨le_rfl,by omega⟩
      simpa using single_le_sum (f:=fun i => N/p^i) (fun _ _ => Nat.zero_le _) hmem
    have hlo := Nat.lt_div_mul_add (a:=N) hpp.pos
    have he : 1 ≤ N/p := (Nat.le_div_iff_mul_le hpp.pos).mpr (by simpa using hl)
    have hd' : N ≤ 2*N.factorial.factorization p*p := by
      have := Nat.mul_le_mul_right p hd
      have := Nat.mul_le_mul_right p he
      nlinarith
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hpp.one_le
    have hdiv : (N:ℝ)/p ≤ 2*N.factorial.factorization p :=
      (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr (by exact_mod_cast hd')
    convert mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg hp') using 1 <;> ring

  have hlog : Real.log (N.factorial:ℝ) =
      ∑ p ∈ N.factorial.primeFactors, (N.factorial.factorization p:ℝ)*Real.log (p:ℝ) := by
    conv => lhs; rw [Nat.prod_primeFactors_pow_factorization hf.ne',Nat.cast_prod]
    rw [Real.log_prod]
    · simp only [Nat.cast_pow,Real.log_pow]
    · intro p hp
      have ht := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  have htop : Real.log (N.factorial:ℝ) ≤ (N:ℝ)*Real.log (N:ℝ) := by
    simpa only [Nat.cast_pow,Real.log_pow] using
      (Real.log_le_log hF (Nat.cast_le (α:=ℝ) |>.mpr (Nat.factorial_le_pow N)))
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_sum]
  apply le_trans (sum_le_sum hq)
  rw [← mul_sum,← hlog]
  linarith

lemma cost_bound {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, ∀ N : ℕ, 0<N →
      ∑ p ∈ N.factorial.primeFactors, 40/(p:ℝ) ≤ C + ε*Real.log (N:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (80/ε))
  refine ⟨B*40,?_⟩
  intro N hn
  let s := N.factorial.primeFactors
  have point (p : ℕ) (hp : p ∈ s) :
      40/(p:ℝ) ≤ (if p<B then 40 else 0) + ε/2 * (Real.log (p:ℝ)/p) := by
    have ht : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hp' : (0:ℝ)<p := by linarith
    split
    next =>
      have hh : 40/(p:ℝ) ≤ 40 := div_le_self (by norm_num) ht
      exact hh.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg ht) hp'.le)))
    next h =>
      have h' : Real.exp (80/ε) < (p:ℝ) := hB.trans_le (by exact_mod_cast le_of_not_gt h)
      have hlog := (div_lt_iff₀ he).mp ((Real.lt_log_iff_exp_lt hp').mpr h')
      rw [zero_add,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hp'.le
  have hsub : s.filter (fun p => p<B) ⊆ range B := fun _ h => mem_range.mpr (mem_filter.mp h).2
  have hc := card_le_card hsub
  rw [card_range] at hc
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num))
    (by convert mul_le_mul_of_nonneg_left (log_p_sum hn) (by positivity : 0≤ε/2) using 1;ring)
end Tail24

namespace Tail24
open Finset
open scoped Classical

lemma common_levels {ε : ℝ} (he : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ K : ℕ, 0<K → ∃ M : ℕ, ∃ _hM : NeZero M,
      (∀ q : ℕ, 0<q → q ≤ K → q ∣ M) ∧ ∀ n : ℕ, n % 24=23 →
        c / (K:ℝ)^ε * (M:ℝ)^2 ≤ ((loc (n:ZMod M)).card:ℝ) := by
  obtain ⟨C,hC⟩ := cost_bound he
  refine ⟨Real.exp (-C),Real.exp_pos _,?_⟩
  intro K hK
  let s := K.factorial.primeFactors
  let M := ∏ p ∈ s, p^(K.factorial+3)
  have hs (p : ℕ) (hp : p ∈ s) : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hm : 0<M := prod_pos (fun p hp => pow_pos (hs p hp).pos _)
  let hne : NeZero M := ⟨hm.ne'⟩
  refine ⟨M,hne,?_,?_⟩
  · intro q hq h
    apply (Nat.dvd_factorial hq h).trans
    apply (Nat.dvd_prod_primeFactors_pow_self (Nat.factorial_pos K).ne').trans
    unfold M s
    rw [prod_pow]
    exact pow_dvd_pow _ (by omega)
  · intro n hn
    obtain ⟨_,hc⟩ := density_product hn K.factorial s hs
    apply le_trans _ hc
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Real.rpow_def_of_pos (by exact_mod_cast hK : (0:ℝ)<K),← Real.exp_sub,Real.exp_le_exp]
    linarith [hC K hK]
end Tail24

namespace Tail24
open Finset
open scoped Classical

section Vand
variable {R : Type} [CommRing R]
def g1 (x y : R) := (x+y)*(x^2+y^2+1)+12
def g2 (x y z : R) := x^2+y^2+z^2+x*y+x*z+y*z+1
def g3 (x y z w : R) := x+y+z+w

lemma step1 {x y : R} (h : head x=head y) : (y-x)*g1 x y=0 := by
  unfold g1
  unfold head at h
  linear_combination -h

lemma step2 {x y z : R} (h : head x=head y) (h' : head x=head z) :
    (y-x)*(z-x)*(z-y)*g2 x y z=0 := by
  have e : (z-y)*g2 x y z = g1 x z-g1 x y := by unfold g1 g2;ring
  rw [mul_assoc _ (z-y),e]
  linear_combination (y-x)*step1 h' - (z-x)*step1 h

lemma step3 {x y z w : R} (h : head x=head y) (h' : head x=head z) (h'' : head x=head w) :
    (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*g3 x y z w=0 := by
  have e : (w-z)*g3 x y z w = g2 x y w-g2 x y z := by unfold g2 g3;ring
  rw [mul_assoc _ (w-z),e]
  linear_combination (z-x)*(z-y)*step2 h h'' - (w-x)*(w-y)*step2 h h'

lemma step4 {x y z w u : R} (h : head x=head y) (h' : head x=head z)
    (h'' : head x=head w) (h''' : head x=head u) :
    (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*(u-x)*(u-y)*(u-z)*(u-w)=0 := by
  have e : u-w = g3 x y z u-g3 x y z w := by unfold g3;ring
  rw [e]
  generalize hx : y-x = a
  generalize hy : z-x = b
  generalize hz : z-y = c
  generalize hw : w-x = d
  generalize hv : w-y = i
  generalize hu : w-z = j
  generalize hr : u-x = l
  generalize hs : u-y = m
  generalize ht : u-z = n
  have ha := step3 h h' h''
  have hb := step3 h h' h'''
  rw [hx,hy,hz,hw,hv,hu] at ha
  rw [hx,hy,hz,hr,hs,ht] at hb
  linear_combination d*i*j*hb - l*m*n*ha
end Vand

lemma separate {q B x y z w u : ℕ}
    (h1 : x<y) (h2 : y<z) (h3 : z<w) (h4 : w<u) (h5 : u<x+B)
    (h : head (x:ZMod q)=head (y:ZMod q)) (h' : head (x:ZMod q)=head (z:ZMod q))
    (h'' : head (x:ZMod q)=head (w:ZMod q)) (h''' : head (x:ZMod q)=head (u:ZMod q)) : q ≤ B^10 := by
  let d := (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*(u-x)*(u-y)*(u-z)*(u-w)
  have hd : q ∣ d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold d
    push_cast [Nat.cast_sub (show x≤y by omega),Nat.cast_sub (show x≤z by omega),
      Nat.cast_sub (show y≤z by omega),Nat.cast_sub (show x≤w by omega),
      Nat.cast_sub (show y≤w by omega),Nat.cast_sub (show z≤w by omega),
      Nat.cast_sub (show x≤u by omega),Nat.cast_sub (show y≤u by omega),
      Nat.cast_sub (show z≤u by omega),Nat.cast_sub (show w≤u by omega)]
    exact step4 h h' h'' h'''
  have hd' : 0<d := by unfold d;repeat' first | apply Nat.mul_pos | omega
  apply (Nat.le_of_dvd hd' hd).trans
  unfold d
  rw [show B^10=B*B*B*B*B*B*B*B*B*B by ring]
  gcongr <;> omega
end Tail24
namespace Tail24
open Finset
open scoped Classical

noncomputable def hits (P q : ℕ) (t : ZMod q) := (range P).filter fun x : ℕ => head (x:ZMod q)=t

lemma packed {P q B : ℕ} (t : ZMod q) (hB : 0<B) (hb : B^10<q) (k : ℕ) :
    ((hits P q t).filter fun x => x/B=k).card ≤ 4 := by
  let s := (hits P q t).filter fun x => x/B=k
  by_contra! h
  have h5 : 5 ≤ s.card := h
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq h5
  let f := u.orderEmbOfFin hc
  have hm (i : Fin 5) : f i / B=k ∧ head (f i:ZMod q)=t := by
    obtain ⟨hi,he⟩ := mem_filter.mp (hu (u.orderEmbOfFin_mem hc i))
    exact ⟨he,(mem_filter.mp hi).2⟩
  have hl : f 4 < f 0+B := by
    have he := Nat.lt_div_mul_add (a:=f 4) hB
    have hh := Nat.div_mul_le_self (f 0) B
    rw [(hm 4).1] at he
    rw [(hm 0).1] at hh
    omega
  apply (not_le_of_gt hb)
  exact separate (f.strictMono (by decide : (0:Fin 5)<1))
    (f.strictMono (by decide : (1:Fin 5)<2)) (f.strictMono (by decide : (2:Fin 5)<3))
    (f.strictMono (by decide : (3:Fin 5)<4)) hl
    ((hm 0).2.trans (hm 1).2.symm) ((hm 0).2.trans (hm 2).2.symm)
    ((hm 0).2.trans (hm 3).2.symm) ((hm 0).2.trans (hm 4).2.symm)

lemma packed_total {P q B : ℕ} (t : ZMod q) (hB : 0<B) (hb : B^10<q) (hle : B≤P) :
    (hits P q t).card*B ≤ 8*P := by
  have hm : Set.MapsTo (fun x => x/B) ↑(hits P q t) ↑(range (P/B+1)) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hx).1).le))
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (fun k _ => packed (P:=P) t hB hb k)))
  rw [sum_const,smul_eq_mul,card_range]
  nlinarith [Nat.div_mul_le_self P B]

lemma hits_bound {P q : ℕ} (hq : 0<q) (hle : q ≤ P^10) (t : ZMod q) :
    ((hits P q t).card:ℝ)*(q:ℝ)^((1:ℝ)/10) ≤ 16*P := by
  by_cases h1 : q=1
  · subst q
    have hc : (hits P 1 t).card ≤ P := (card_filter_le _ _).trans (card_range _).le
    simp only [Nat.cast_one,Real.one_rpow,mul_one]
    exact_mod_cast (show (hits P 1 t).card ≤ 16*P by omega)
  have hex : ∃ r : ℕ, q ≤ r^10 := ⟨P,hle⟩
  obtain ⟨B,hB⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    norm_num at this
    omega)
  have hub := Nat.find_spec hex
  rw [hB] at hub
  have hpos : 0<B := by
    by_contra! hh
    have : B=0 := by omega
    rw [this] at hub
    norm_num at hub
    omega
  have hlt : B^10<q := lt_of_not_ge (Nat.find_min hex (show B < Nat.find hex by omega))
  have hle' := (Nat.pow_lt_pow_iff_left (by decide : 10 ≠ 0)).mp (hlt.trans_le hle)
  have hr : (q:ℝ)^((1:ℝ)/10) ≤ (B+1:ℝ) := by
    have hcast : (q:ℝ) ≤ (B+1:ℝ)^10 := by exact_mod_cast hub
    apply le_trans (Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0:ℝ) ≤ 1/10))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hh : ((hits P q t).card:ℝ)*B ≤ 8*P := by exact_mod_cast packed_total t hpos hlt hle'.le
  have hpos' : (1:ℝ) ≤ B := by exact_mod_cast hpos
  nlinarith [Nat.cast_nonneg (α:=ℝ) (hits P q t).card]
end Tail24
