import Mathlib

/-
Modified from Astra963 (Sample, Grid, LiftSample, ListVariance, Lists) in Chris Ozols,
Dissociated subsets of arbitrary real sets, DOI 10.5281/zenodo.25137984.
https://github.com/cozuya/erdos-963-dissociated/tree/008501885acae25b3cad14a35a13ad80fba2820b
As recorded in PROVENANCE.md, the mathematical and formal work was
produced by GPT-6.3 Astra under Ozols's direction. Module port by Claude Code.
Apache License 2.0 applies. This adaptation updates imports, namespaces
and the proof environment, retaining only the needed material.
The variance normalization below is new. Its sixth-power bound
replaces the twelfth-power list condition throughout the sampler.
License copy in the repository root and at
https://raw.githubusercontent.com/cozuya/erdos-963-dissociated/008501885acae25b3cad14a35a13ad80fba2820b/LICENSE
-/

namespace Gap963.Oz
open Finset
variable {p : ℕ} [Fact p.Prime]

abbrev Draw (p : ℕ) := ZMod p × ZMod p

def target (p Q a w : ℕ) : Finset (ZMod p) :=
  (range (p/(w*Q))).image (fun j => ((Q*j+a : ℕ) : ZMod p))

omit [Fact p.Prime] in
private theorem target_lt {Q a w j : ℕ} (ha : a < Q) (hw : 0 < w)
    (hj : j ∈ range (p/(w*Q))) : w * (Q*j + a) < p := by
  have hj' : j + 1 ≤ p/(w*Q) := mem_range.mp hj
  calc
    _ < w * (Q * (j+1)) := by rw [mul_add Q j 1, mul_one]; gcongr
    _ = (w*Q) * (j+1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hj').trans (Nat.mul_div_le _ _)

private theorem target_val {Q a w j : ℕ} (ha : a < Q) (hw : 0 < w)
    (hj : j ∈ range (p/(w*Q))) : (((Q*j+a : ℕ) : ZMod p)).val = Q*j+a := by
  apply ZMod.val_natCast_of_lt
  exact (Nat.le_mul_of_pos_left _ hw).trans_lt (target_lt ha hw hj)

theorem target_mem {Q a w : ℕ} (ha : a < Q) (hw : 0 < w)
    {z : ZMod p} (hz : z ∈ target p Q a w) :
    w * z.val < p ∧ ∃ j : ℕ, z.val = Q*j+a := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  rw [target_val ha hw hj]
  exact ⟨target_lt ha hw hj, j, rfl⟩

theorem target_size {Q a w : ℕ} (ha : a < Q) (hw : 0 < w)
    (hp : w*Q ≤ p) : p ≤ 2*(w*Q)*(target p Q a w).card := by
  have hQ : 0 < Q := by omega
  have h : (target p Q a w).card = p/(w*Q) := by
    unfold target
    rw [card_image_of_injOn, card_range]
    intro i hi j hj he
    have hv := congrArg ZMod.val he
    rw [target_val ha hw hi, target_val ha hw hj] at hv
    exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel hv)
  rw [h, mul_assoc]
  have hd : w*Q ≤ w*Q*(p/(w*Q)) := Nat.le_mul_of_pos_right _ (Nat.div_pos hp (by positivity))
  have he := Nat.mod_add_div p (w*Q)
  have hm := Nat.mod_lt p (show 0 < w*Q by positivity)
  omega

end Gap963.Oz

/-!
Exact finite grids for the stronger sampling lemma. All expectations are
averages over finite sets. The preliminary modulus may be highly composite.
-/

open Finset
open scoped BigOperators

namespace Gap963.Oz.Grid
noncomputable section

variable {P : ℕ} [NeZero P]

def res (u : ZMod P) (x : ℕ) : ℕ := (u * x).val

def hit (s : ℕ) (u : ZMod P) (x : ℕ) : ℝ :=
  if s * res u x < P then 1 else 0

def aligned (u : ZMod P) (x y : ℕ) : ℝ :=
  if y * res u x = x * res u y then 1 else 0

omit [NeZero P] in
theorem hit_nn (s : ℕ) (u : ZMod P) (x : ℕ) : 0 ≤ hit s u x := by
  unfold hit; split <;> norm_num

def shift (u : ZMod P) (t j : ℕ) := u + (j : ZMod P) * t

private theorem shift_eq {x t a m : ℕ} (hd : t*x = m*a)
    (u : ZMod P) (j : ℕ) :
    res (shift u t j) x ≡ res u x + m*(a*j) [MOD P] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold res shift
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h : (t : ZMod P) * (x : ZMod P) = m*a := by rw [← Nat.cast_mul, ← Nat.cast_mul, hd]
  linear_combination (j : ZMod P) * h

omit [NeZero P] in
theorem shift_fixed {y t : ℕ} (ht : t*y=P) (u : ZMod P) (j : ℕ) :
    res (shift u t j) y = res u y := by
  unfold res shift
  have he : (t : ZMod P) * y = 0 := by
    rw [← Nat.cast_mul, ht, ZMod.natCast_self]
  congr 1
  linear_combination (j : ZMod P) * he

private theorem grid {x t a b m : ℕ} (hm : 0 < m) (hP : m*b=P)
    (hd : t*x=m*a) (hab : b.Coprime a) (u : ZMod P) :
    ∃ e : Equiv.Perm (Fin b), ∀ j : Fin b, (e j).val = res (shift u t j) x / m := by
  let v := fun j : Fin b => res (shift u t j) x
  have hv : ∀ j, v j / m < b := by
    intro j
    rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm b, hP]
    exact ZMod.val_lt _
  let f := fun j : Fin b => (⟨_,hv j⟩ : Fin b)
  have hres : ∀ j, v j ≡ res u x + m*(a*j.val) [MOD P] := fun j => shift_eq hd u _
  have hl : ∀ j, v j % m = res u x % m := by
    intro j
    have h := (hres j).of_dvd (show m ∣ P from ⟨b,hP.symm⟩)
    exact h.trans (by simp [Nat.ModEq])
  have hf : Function.Injective f := by
    intro i j he
    have heq : v i / m = v j / m := congrArg Fin.val he
    have he' : v i = v j := by
      have h := Nat.div_add_mod (v i) m
      rw [heq, hl i, ← hl j, Nat.div_add_mod] at h
      exact h.symm
    have hh := (hres i).symm.trans (he' ▸ hres j)
    have hh := hh.of_dvd (dvd_of_eq hP)
    have e := Nat.ModEq.cancel_left_of_coprime hab
      (Nat.ModEq.mul_left_cancel' hm.ne'
        (Nat.ModEq.add_left_cancel' (res u x) hh))
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using e
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

private theorem shift_avg {b : ℕ} [NeZero b] (t : ℕ) (f : ZMod P → ℝ) :
    (𝔼 u, f u) = 𝔼 u, 𝔼 j : Fin b, f (shift u t j) := by
  rw [expect_comm]
  have hh : ∀ j : Fin b, (𝔼 u : ZMod P, f (shift u t j)) = 𝔼 u, f u := by
    intro j
    exact Fintype.expect_equiv (Equiv.addRight ((j.val : ZMod P)*t)) _ _ (fun _ => rfl)
  simp only [hh,Fintype.expect_const]

theorem hit_avg {s x : ℕ} (hs : 0 < s) (hd : s*x ∣ P) :
    (𝔼 u : ZMod P, hit s u x) = 1/(s:ℝ) := by
  obtain ⟨t,ht⟩ := hd
  have : NeZero s := ⟨hs.ne'⟩
  let m := t*x
  have hm : m*s = P := by unfold m; rw [ht]; ring
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at hm; exact NeZero.ne P hm.symm)
  rw [shift_avg (b := s) t]
  have he : ∀ u : ZMod P, (𝔼 j : Fin s, hit s (shift u t j) x) = 1/(s:ℝ) := by
    intro u
    obtain ⟨e,h⟩ := grid (x := x) (t := t) (a := 1) hm' hm
      (by simp [m]) (by simp) u
    let g := fun i : Fin s => if i = 0 then (1:ℝ) else 0
    have he : ∀ j : Fin s, hit s (shift u t j) x = g (e j) := by
      intro j
      unfold hit g
      congr 1
      apply propext
      rw [Fin.ext_iff, h, Fin.val_zero, Nat.div_eq_zero_iff, or_iff_right hm'.ne']
      conv_lhs => rhs; rw [← hm, Nat.mul_comm]
      rw [Nat.mul_lt_mul_left hs]
    rw [Fintype.expect_equiv e _ g he, expect_eq_sum_div_card]
    simp [g]
  simp only [he,Fintype.expect_const]

/-- Height of the reduced ratio. We apply this with x ≤ y. -/
def den (x y : ℕ) := y / x.gcd y

theorem den_pos {x y : ℕ} (hy : 0 < y) : 0 < den x y :=
  Nat.div_pos (Nat.gcd_le_right x hy) (Nat.gcd_pos_of_pos_right x hy)

private theorem orbit {x y t : ℕ} (hy : 0 < y) (ht : t*y = P) (u : ZMod P) :
    ∃ (m : ℕ) (e : Equiv.Perm (Fin (den x y))), 0 < m ∧ m * den x y = P ∧
      ∀ j : Fin (den x y), (e j).val = res (shift u t j) x / m := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hy
  have hm : t*g*den x y = P := by
    rw [Nat.mul_assoc, den, Nat.mul_div_cancel' (Nat.gcd_dvd_right x y), ht]
  have hm' : 0 < t*g := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at hm; exact NeZero.ne P hm.symm)
  obtain ⟨e,he⟩ := grid (a:=x/g) (x:=x) (t:=t) hm' hm
    (by rw [Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)])
    (Nat.coprime_div_gcd_div_gcd hg).symm u
  exact ⟨_, e, hm',hm,he⟩

private theorem orbit_hit {x y t s : ℕ} (hs : 0 < s) (hy : 0 < y)
    (ht : t*y = P) (u : ZMod P) :
    (𝔼 j : Fin (den x y), hit s (shift u t j) x) ≤ 1/(s:ℝ) + 1/(den x y:ℝ) := by
  obtain ⟨m,e,hm,hP,he⟩ := orbit (x:=x) hy ht u
  let b := den x y
  let S := univ.filter (fun j : Fin b => s * res (shift u t j) x < P)
  have hcard : S.card ≤ b/s+1 := by
    apply le_trans _ (card_range (b/s+1)).le
    apply card_le_card_of_injOn (fun j => (e j).val) _ (Fin.val_injective.comp e.injective).injOn
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [mem_coe, mem_range, he]
    have hh : s * (res (shift u t j) x / m) < b := by
      apply (Nat.mul_lt_mul_left hm).mp
      have h := h.trans_eq hP.symm
      rw [Nat.mul_left_comm m]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) h
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact hh.le))
  rw [expect_eq_sum_div_card]
  simp only [hit, sum_boole, card_univ, Fintype.card_fin]
  have hb : 0 < (b : ℝ) := by exact_mod_cast (den_pos (x := x) hy)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  change (S.card:ℝ) / b ≤ 1/(s:ℝ) + 1/(b:ℝ)
  have hc : ((S.card : ℝ)) * s ≤ b + (s:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right s hcard).trans
      (by rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  field_simp
  linarith

private theorem orbit_line {x y t : ℕ} (hy : 0 < y)
    (ht : t*y = P) (u : ZMod P) :
    (𝔼 j : Fin (den x y), aligned (shift u t j) x y) ≤ 1/(den x y:ℝ) := by
  obtain ⟨m,e,_,_,he⟩ := orbit (x:=x) hy ht u
  let S := univ.filter (fun j : Fin (den x y) =>
    y * res (shift u t j) x = x * res (shift u t j) y)
  have h : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi := (mem_filter.mp hi).2
    have hj := (mem_filter.mp hj).2
    rw [shift_fixed ht] at hi hj
    apply e.injective
    apply Fin.ext
    rw [he, he, Nat.eq_of_mul_eq_mul_left hy (hi.trans hj.symm)]
  rw [expect_eq_sum_div_card]
  simp only [aligned, sum_boole, card_univ, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

private theorem joint_core {s y t b : ℕ} [NeZero b] (hs : 0 < s)
    (hd : s*y ∣ P) (ht : t*y=P) (f : ZMod P → ℝ) (v : ℝ)
    (hf : ∀ u, (𝔼 j : Fin b, f (shift u t j)) ≤ v) :
    (𝔼 u : ZMod P, f u * hit s u y) ≤ v * (1/(s:ℝ)) := by
  rw [shift_avg (b := b) t, ← hit_avg hs hd, mul_expect]
  apply expect_le_expect
  intro u _
  simp only [hit, shift_fixed ht, ← expect_mul]
  exact mul_le_mul_of_nonneg_right (hf u) (hit_nn s u y)

theorem joint_hit {s x y : ℕ} (hs : 0 < s) (hy : 0 < y) (hd : s*y ∣ P) :
    (𝔼 u : ZMod P, hit s u x * hit s u y) ≤
        (1/(s:ℝ) + 1/(den x y:ℝ)) * (1/(s:ℝ)) := by
  have : NeZero (den x y) := ⟨(den_pos hy).ne'⟩
  obtain ⟨t,ht⟩ := (dvd_trans (dvd_mul_left y s) hd)
  exact joint_core (b := den x y) hs hd (t:=t) (by rw [Nat.mul_comm,ht.symm])
    (fun u => hit s u x) _ (orbit_hit hs hy (by rw [Nat.mul_comm,ht.symm]))

theorem joint_line {s x y : ℕ} (hs : 0 < s) (hy : 0 < y) (hd : s*y ∣ P) :
    (𝔼 u : ZMod P, hit s u x * hit s u y * aligned u x y) ≤
        1/(den x y:ℝ) * (1/(s:ℝ)) := by
  have : NeZero (den x y) := ⟨(den_pos hy).ne'⟩
  obtain ⟨t,ht⟩ := (dvd_trans (dvd_mul_left y s) hd)
  apply le_trans _ (joint_core (b := den x y) hs hd (t:=t) (by rw [Nat.mul_comm,ht.symm])
    (fun u => aligned u x y) _ (orbit_line hy (by rw [Nat.mul_comm,ht.symm])))
  apply expect_le_expect
  intro u _
  unfold hit aligned
  split_ifs <;> norm_num

end
end Gap963.Oz.Grid

/-! Three preliminary coordinates and an independent linear measurement
over a prime field. No limiting distributions are used. -/

open Finset
open scoped BigOperators
namespace Gap963.Oz.Grid
noncomputable section

theorem avg_pair {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← expect_product univ univ f, univ_product_univ]

private theorem avg_surjective {A B : Type} [Fintype A] [Fintype B]
    [AddGroup A] [AddGroup B] (L : A → B) (hL : Function.Surjective L)
    (hm : ∀ x y, L (x+y) = L x + L y) (f : B → ℝ) :
    (𝔼 x, f (L x)) = 𝔼 y, f y := by
  have h1 : ∀ y, (𝔼 x, f (L x + y)) = 𝔼 x, f (L x) := by
    intro y
    obtain ⟨v,rfl⟩ := hL y
    apply Fintype.expect_equiv (Equiv.addRight v)
    intro x
    exact congrArg f (hm x v).symm
  have h2 : ∀ x, (𝔼 y, f (L x + y)) = 𝔼 y, f y := by
    intro x
    exact Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun _ => rfl)
  have he := expect_comm univ univ (fun x y => f (L x + y))
  simp only [h1,h2,Fintype.expect_const] at he
  exact he.symm

abbrev Three (P : ℕ) := ZMod P × ZMod P × ZMod P
abbrev Coeff (p : ℕ) := ZMod p × (Fin 3 → ZMod p)

def slot {P : ℕ} (u : Three P) : Fin 3 → ZMod P :=
  ![u.1,u.2.1,u.2.2]

variable {P p : ℕ} [Fact p.Prime]

def measureRow (u : Three P) (v : Coeff p) (x : ℕ) : ZMod p :=
  v.1 * (x:ZMod p) + ∑ j : Fin 3, v.2 j * res (slot u j) x

private theorem row_add (u : Three P) (x : ℕ) (v w : Coeff p) :
    measureRow u (v+w) x = measureRow u v x + measureRow u w x := by
  simp only [measureRow, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
  ring

private theorem row_special (u : Three P) (x : ℕ) (j : Fin 3) (a b : ZMod p) :
    measureRow u (a,fun k => if j = k then b else 0) x =
      a*x + b*res (slot u j) x := by
  simp [measureRow, ite_mul]

def tick (W : Finset (ZMod p)) (z : ZMod p) : ℝ := if z ∈ W then 1 else 0
def dens (W : Finset (ZMod p)) : ℝ := W.card / (p:ℝ)

omit [Fact p.Prime] in
theorem dens_nn (W : Finset (ZMod p)) : 0 ≤ dens W := by
  unfold dens; positivity

private theorem tick_avg (W : Finset (ZMod p)) : (𝔼 z, tick W z) = dens W := by
  rw [expect_eq_sum_div_card]
  simp [tick,dens,ZMod.card]

private theorem row_avg (u : Three P) (W : Finset (ZMod p)) {x : ℕ}
    (hx : 0 < x) (hx' : x < p) :
    (𝔼 v, tick W (measureRow u v x)) = dens W := by
  refine (avg_surjective (fun v => measureRow u v x) ?_ (row_add u x) (tick W)).trans
    (tick_avg W)
  have h : (x:ZMod p) ≠ 0 := by
    intro hz
    have hh := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hx', ZMod.val_zero] at hh
    omega
  intro z
  refine ⟨(z/x,fun _ => 0), ?_⟩
  simp [measureRow,div_mul_cancel₀ _ h]

private theorem row_indep (u : Three P) (W : Finset (ZMod p)) {x y : ℕ}
    (j : Fin 3)
    (hne : (x : ZMod p) * res (slot u j) y ≠ (y : ZMod p) * res (slot u j) x) :
    (𝔼 v, tick W (measureRow u v x) * tick W (measureRow u v y)) = dens W ^ 2 := by
  let L := fun v : Coeff p => (measureRow u v x,measureRow u v y)
  let g := fun z : Draw p => tick W z.1 * tick W z.2
  have hL : Function.Surjective L := by
    let a := (res (slot u j) x : ZMod p)
    let b := (res (slot u j) y : ZMod p)
    let t := fun z : Draw p => (z.1*x+z.2*a,z.1*y+z.2*b)
    have hi : Function.Injective t := by
      rintro ⟨z,w⟩ ⟨z',w'⟩ h
      simp only [t, Prod.mk.injEq] at h
      have he : (x:ZMod p)*b-y*a ≠ 0 := sub_ne_zero.mpr hne
      have hz : z = z' := by
        apply mul_right_cancel₀ he
        linear_combination b*h.1 - a*h.2
      have hw : w = w' := by
        apply mul_right_cancel₀ he
        linear_combination (x:ZMod p)*h.2 - (y:ZMod p)*h.1
      exact Prod.ext hz hw
    intro z
    obtain ⟨⟨c,d⟩,he⟩ := (Finite.injective_iff_bijective.mp hi).surjective z
    refine ⟨(c, fun k => if j=k then d else 0), ?_⟩
    simp only [L,row_special]
    exact he
  have hm (v w) : L (v+w) = L v + L w :=
    Prod.ext (row_add u _ v w) (row_add u _ v w)
  apply (avg_surjective L hL hm g).trans
  rw [avg_pair]
  simp only [g, ← mul_expect, tick_avg, ← expect_mul, sq]

variable [NeZero P]

def cube (f : ZMod P → ℝ) (u : Three P) := f u.1 * f u.2.1 * f u.2.2

omit [NeZero P] in
theorem cube_mul (f g : ZMod P → ℝ) (u : Three P) :
    cube f u * cube g u = cube (fun z => f z * g z) u := by
  unfold cube; ring

theorem cube_avg (f : ZMod P → ℝ) : (𝔼 u : Three P, cube f u) = (𝔼 z, f z)^3 := by
  rw [avg_pair]
  simp only [avg_pair (A:=ZMod P) (B:=ZMod P), cube, ← mul_expect, ← expect_mul]
  ring

def seen (s : ℕ) (W : Finset (ZMod p)) (z : Three P × Coeff p) (x : ℕ) :=
  cube (fun a => hit s a x) z.1 * tick W (measureRow z.1 z.2 x)

theorem seen_avg (W : Finset (ZMod p)) {s x : ℕ} (hs : 0 < s)
    (hd : s*x ∣ P) (hx : 0 < x) (hp : P*P < p) :
    (𝔼 z : Three P × Coeff p, seen s W z x) = (1/(s:ℝ))^3 * dens W := by
  have hx' : x < p :=
    ((Nat.le_mul_of_pos_left _ hs).trans (Nat.le_of_dvd (NeZero.pos P) hd)).trans_lt
    ((Nat.le_mul_of_pos_left _ (NeZero.pos P)).trans_lt hp)
  rw [avg_pair]
  simp only [seen, ← mul_expect, row_avg _ _ hx hx', ← expect_mul, cube_avg, hit_avg hs hd]

private theorem pair_bound (W : Finset (ZMod p)) (u : Three P)
    {x y : ℕ} (hx : 0 < x) (hx' : x ≤ P) (hy' : y ≤ P) (hp : P*P < p) :
    (𝔼 v, tick W (measureRow u v x) * tick W (measureRow u v y)) ≤
      dens W ^ 2 + cube (fun a => aligned a x y) u * dens W := by
  have hnn := dens_nn W
  by_cases h : ∀ j : Fin 3, y * res (slot u j) x = x * res (slot u j) y
  · have ha : cube (fun a => aligned a x y) u = 1 := by
      have h₀ : y * res u.1 x = x * res u.1 y := h 0
      have h₁ : y * res u.2.1 x = x * res u.2.1 y := h 1
      have h₂ : y * res u.2.2 x = x * res u.2.2 y := h 2
      simp [cube,aligned,h₀,h₁,h₂]
    rw [ha,one_mul]
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg (dens W)))
    apply le_trans _ (row_avg u W hx (hx'.trans_lt
      ((Nat.le_mul_of_pos_left _ (NeZero.pos P)).trans_lt hp))).le
    apply expect_le_expect
    intro v _
    unfold tick
    split_ifs <;> norm_num
  push Not at h
  obtain ⟨j,h⟩ := h
  have h₀ : (x:ZMod p) * res (slot u j) y ≠ (y:ZMod p) * res (slot u j) x := by
    intro he
    have h₁ : x * res (slot u j) y < p :=
      (Nat.mul_le_mul hx' (ZMod.val_lt _).le).trans_lt hp
    have h₂ : y * res (slot u j) x < p :=
      (Nat.mul_le_mul hy' (ZMod.val_lt _).le).trans_lt hp
    rw [← Nat.cast_mul, ← Nat.cast_mul] at he
    have hc := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt h₁,ZMod.val_natCast_of_lt h₂] at hc
    exact h hc.symm
  rw [row_indep _ _ _ h₀]
  apply le_add_of_nonneg_right
  have hz : ∀ w : ZMod P, 0 ≤ aligned w x y := by intro w; unfold aligned; split <;> norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (hz _) (hz _)) (hz _)) hnn

theorem seen_second (W : Finset (ZMod p)) {s x y : ℕ} (hs : 0 < s)
    (hx : 0 < x) (hy : 0 < y) (h₁ : s*x ∣ P) (h₂ : s*y ∣ P) (hp : P*P < p) :
    (𝔼 z : Three P × Coeff p, seen s W z x * seen s W z y) ≤
      ((1/(s:ℝ)+1/(den x y:ℝ))*(1/s))^3 * dens W^2 +
        (1/(den x y:ℝ)*(1/s))^3 * dens W := by
  have hx' := (Nat.le_mul_of_pos_left _ hs).trans (Nat.le_of_dvd (NeZero.pos P) h₁)
  have hy' := (Nat.le_mul_of_pos_left _ hs).trans (Nat.le_of_dvd (NeZero.pos P) h₂)
  let G := fun a : ZMod P => hit s a x * hit s a y
  let H := fun a : ZMod P => G a * aligned a x y
  rw [avg_pair]
  calc
    _ ≤ 𝔼 u : Three P, (cube G u * dens W ^ 2 + cube H u * dens W) := by
      apply expect_le_expect
      intro u _
      have hG : ∀ a, 0 ≤ G a := fun _ => mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _)
      have hG' : 0 ≤ cube G u := mul_nonneg (mul_nonneg (hG _) (hG _)) (hG _)
      apply le_trans _ (le_of_eq (show
          cube G u * (dens W ^ 2 + cube (fun a => aligned a x y) u * dens W) =
          cube G u * dens W ^ 2 + cube H u * dens W by
            rw [mul_add, ← mul_assoc, cube_mul]))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_bound W u hx hx' hy' hp) hG')
      rw [mul_expect]
      apply expect_le_expect
      intro v _
      simp only [seen, G, ← cube_mul]
      exact (mul_mul_mul_comm _ _ _ _).le
    _ ≤ _ := by
      rw [expect_add_distrib, ← expect_mul, ← expect_mul, cube_avg, cube_avg]
      have hG : 0 ≤ 𝔼 a, G a :=
        expect_nonneg (fun _ _ => mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _))
      have hH : 0 ≤ 𝔼 a, H a := by
        apply expect_nonneg
        intro a _
        have ha : 0 ≤ aligned a x y := by unfold aligned; split <;> norm_num
        exact mul_nonneg (mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _)) ha
      exact add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG (joint_hit hs hy h₂) _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH (joint_line hs hy h₂) _) (dens_nn W))

/-- An elementary estimate for the normalized error in the second moment. -/
private theorem normalize {s d a t L m : ℝ} (hs : 1 ≤ s) (ha : a = 1/s)
    (hd : 0 < d) (ht : 0 ≤ t) (hL : 1 ≤ L)
    (ht' : 1 ≤ 2*s*L*t) (hm : 1024*L*s^6 ≤ m) :
    ((a+d)*a)^3*t^2 + (d*a)^3*t - (a^3*t)^2 ≤
      (a^3*t)^2 * (1/(4*s) + m/(8*s)*d^3) := by
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by
    by_contra! hz
    rw [le_antisymm hz ht,mul_zero] at ht'
    norm_num at ht'
  let u := s^2*d
  have hu : 0 < u := by unfold u; positivity
  have poly : 3*u + 3*u^2 + u^3 ≤ 1/4 + 126*u^3 := by
    linarith only [hu, mul_nonneg (sq_nonneg (u-1/10)) (show 0 ≤ 125*u+22 by positivity)]
  have cubic : s * ((1+s*d)^3-1) ≤ 1/4 + 126*u^3 := by
    apply le_trans _ poly
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hs (by decide : 3 ≤ 4)) (sq_nonneg d)
    have h₃ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hs (by decide : 4 ≤ 6)) (show 0 ≤ d^3 by positivity)
    unfold u
    linarith only [h₂,h₃]
  have thin : s * (s*d)^3/t ≤ 2*L*u^3 := by
    rw [div_le_iff₀ ht0]
    have h₁ := pow_le_pow_right₀ hs (by decide : 4 ≤ 5)
    have h₂ := mul_le_mul_of_nonneg_right (h₁.trans
      (le_mul_of_one_le_right (show 0 ≤ s^5 by positivity) ht'))
      (show 0 ≤ d^3 by positivity)
    unfold u
    linarith only [h₂]
  have acc : s * ((1+s*d)^3-1) + s*(s*d)^3/t ≤ 1/4 + m/8*d^3 := by
    have hl := mul_le_mul_of_nonneg_right hL (show 0 ≤ u^3 by positivity)
    have hm' : 128*L*u^3 ≤ m/8*d^3 := by
      unfold u
      linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ d^3 by positivity)]
    linarith only [cubic,thin,hl,hm']
  rw [ha]
  calc
    _ = ((1/s)^3*t)^2 / s * (s*((1+s*d)^3-1) + s*(s*d)^3/t) := by
      field_simp
      ring
    _ ≤ ((1/s)^3*t)^2 / s * (1/4 + m/8*d^3) :=
      mul_le_mul_of_nonneg_left acc (by positivity)
    _ = _ := by field_simp

def mu (s : ℕ) (W : Finset (ZMod p)) := (1/(s:ℝ))^3 * dens W

theorem covariance {s L x y m : ℕ} (hs : 0 < s) (hL : 0 < L)
    (W : Finset (ZMod p)) (hW : p ≤ 2*(s*L)*W.card)
    (hx : 0 < x) (hy : 0 < y) (h₁ : s*x ∣ P) (h₂ : s*y ∣ P)
    (hp : P*P < p) (hm : 1024*L*s^6 ≤ m) :
    (𝔼 z : Three P × Coeff p, (seen s W z x - mu s W) * (seen s W z y - mu s W)) ≤
      mu s W ^ 2 * (1/(4*(s:ℝ)) + (m:ℝ)/(8*s)*(1/(den x y:ℝ))^3) := by
  simp only [sub_mul,mul_sub,expect_sub_distrib,← expect_mul, ← mul_expect,
    Fintype.expect_const,seen_avg W hs h₁ hx hp, seen_avg W hs h₂ hy hp,mu]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : 1 ≤ 2*(s:ℝ)*(L:ℝ)*dens W := by
    unfold dens
    rw [← mul_div_assoc,le_div_iff₀ hp',one_mul,mul_assoc 2 (s:ℝ)]
    exact_mod_cast hW
  have hd : 0 < (den x y:ℝ) := by exact_mod_cast den_pos (x:=x) hy
  have hn := normalize (s:=s) (a:=1/(s:ℝ)) (d:=1/(den x y:ℝ)) (L:=L) (m:=m)
    (by exact_mod_cast hs) rfl (by positivity)
    (dens_nn W) (by exact_mod_cast hL) ht (by exact_mod_cast hm)
  linarith only [hn,seen_second W hs hx hy h₁ h₂ hp]

end
end Gap963.Oz.Grid

/-! A variance bound uniform in the actual height of the inputs. -/

open Finset
open scoped BigOperators
namespace Gap963.Oz.Grid
noncomputable section

private theorem cross_den {x y : ℕ} :
    den x y * x = den y x * y := by
  by_cases hx : x = 0
  · simp [den,hx]
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hx))
  rw [← mul_assoc, ← mul_assoc,den,den,Nat.gcd_comm y x,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right x y), Nat.mul_div_cancel' (Nat.gcd_dvd_left x y),
    mul_comm]

private theorem den_card {y : ℕ} (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x ∧ x ≤ y)
    {b : ℕ} (hb : 0 < b) :
    (S.filter (fun x => den x y = b)).card ≤ b := by
  apply le_trans _ (show (Icc 1 b).card ≤ b by simp)
  apply card_le_card_of_injOn (fun x => den y x)
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    obtain ⟨hx₀,hx₁⟩ := hS x hx
    exact mem_Icc.mpr ⟨den_pos hx₀,by
      change x / y.gcd x ≤ b
      rw [← hb, den, Nat.gcd_comm y x]
      exact Nat.div_le_div_right hx₁⟩
  · intro x hx z hz he
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp hz).2
    apply Nat.eq_of_mul_eq_mul_left hb
    change den y x = den y z at he
    calc
      b*x = den y x * y := by rw [← u,cross_den]
      _ = den y z * y := by rw [he]
      _ = b*z := by rw [← v, cross_den]

theorem den_sum {y : ℕ} (hy : 0 < y) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 0 < x ∧ x ≤ y) :
    (∑ x ∈ S, (1/(den x y:ℝ))^3) ≤ 2 := by
  have hd : ∀ x ∈ S, den x y ∈ Icc 1 y :=
    fun _ _ => mem_Icc.mpr ⟨den_pos hy, Nat.div_le_self _ _⟩
  rw [← sum_fiberwise_of_maps_to' hd (fun z => (1/(z:ℝ))^3)]
  let f := fun i : ℕ => -2/(i:ℝ)
  calc
    _ ≤ ∑ b ∈ Icc 1 y, (f (b+1) - f b) := by
      apply sum_le_sum
      intro b hb
      have hb' := (mem_Icc.mp hb).1
      have hx : 1 ≤ (b:ℝ) := by exact_mod_cast hb'
      have hy' : 0 < (b:ℝ) := by linarith
      rw [sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right
        (show (((S.filter (fun x => den x y = b)).card):ℝ) ≤ b by
          exact_mod_cast den_card S hS hb') (by positivity))
      unfold f
      push_cast
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [sum_Icc_sub hy]
      simp only [f, Nat.cast_one, div_one]
      linarith [div_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0)
        (Nat.cast_nonneg (α:=ℝ) (y+1))]

private theorem triangle_bound (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x)
    {s : ℕ} (hs : 0 < s) {a : ℝ} (ha : 0 ≤ a) (C : ℕ → ℕ → ℝ)
    (sym : ∀ x y, C x y = C y x)
    (hc : ∀ x ∈ S, ∀ y ∈ S, C x y ≤
        a * (1/(4*(s:ℝ)) + (S.card:ℝ)/(8*s)*(1/(den x y:ℝ))^3)) :
    (∑ x ∈ S, ∑ y ∈ S, C x y) ≤ (S.card:ℝ)^2 * a / s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  let F := fun x y => if x ≤ y then
      a * (1/(4*(s:ℝ)) + (S.card:ℝ)/(8*s)*(1/(den x y:ℝ))^3) else 0
  have hF : ∀ x y, 0 ≤ F x y := by intro x y; unfold F; split <;> positivity
  have h₁ : ∀ y ∈ S, (∑ x ∈ S, F x y) ≤ S.card*a/(2*(s:ℝ)) := by
    intro y hy
    let T := S.filter (fun x => x ≤ y)
    have ht := den_sum (hS y hy) T (by
      intro x hx
      obtain ⟨hm,hl⟩ := mem_filter.mp hx
      exact ⟨hS x hm,hl⟩)
    unfold F
    rw [← sum_filter, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    apply le_trans (b :=
      a * ((S.card:ℝ)*(1/(4*(s:ℝ))) + (S.card:ℝ)/(8*s)*2))
    · exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le S (fun x => x ≤ y))) (by positivity))
        (mul_le_mul_of_nonneg_left ht (by positivity))) ha
    · apply le_of_eq
      ring
  have h₂ : (∑ y ∈ S, ∑ x ∈ S, F x y) ≤ S.card*(S.card*a/(2*(s:ℝ))) := by
    convert sum_le_sum h₁ using 1
    rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (F x y + F y x) := by
      refine sum_le_sum (fun x hx => sum_le_sum (fun y hy => ?_))
      rcases le_total x y with h|h
      · apply le_add_of_le_of_nonneg _ (hF y x)
        simpa only [F,ite_eq_left h] using hc x hx y hy
      · apply le_add_of_nonneg_of_le (hF x y)
        rw [sym]
        simpa only [F,ite_eq_left h] using hc y hy x hx
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm]
      apply le_trans (add_le_add h₂ h₂)
      apply le_of_eq
      ring

variable {P p : ℕ} [NeZero P] [Fact p.Prime]

def loss (S : Finset ℕ) (s : ℕ) (W : Finset (ZMod p)) (z : Three P × Coeff p) : ℝ :=
  (∑ x ∈ S, (seen s W z x - mu s W)) ^ 2 / ((S.card:ℝ)*mu s W) ^ 2

theorem loss_le (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) {s L : ℕ}
    (hs : 0 < s) (hL : 0 < L) (W : Finset (ZMod p)) (hW : p ≤ 2*(s*L)*W.card)
    (h₁ : ∀ x ∈ S, s*x ∣ P) (hp : P*P < p) (hm : 1024*L*s^6 ≤ S.card) :
    (𝔼 z : Three P × Coeff p, loss S s W z) ≤ 1 / (s:ℝ) := by
  have hv : 0 < S.card := lt_of_lt_of_le (by positivity) hm
  have hp₀ := (Fact.out : p.Prime).pos
  have hw : 0 < W.card := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hW; omega)
  have hm₀ : 0 < mu s W := by unfold mu dens; positivity
  simp only [loss, ← expect_div]
  rw [div_le_iff₀ (by positivity)]
  let C := fun x y => 𝔼 z : Three P × Coeff p, (seen s W z x - mu s W) *
    (seen s W z y - mu s W)
  have sym : ∀ x y, C x y = C y x := by
    intro x y
    simp only [C,mul_comm (seen s W _ x - _)]
  have hv' := triangle_bound S hS hs (sq_nonneg (mu s W)) C sym
    (fun x hx y hy => covariance hs hL W hW (hS x hx) (hS y hy) (h₁ x hx) (h₁ y hy) hp hm)
  apply le_trans _ (hv'.trans (by apply le_of_eq; ring))
  simp only [sq, sum_mul_sum, expect_sum_comm, C,le_refl]

omit [NeZero P] in
theorem loss_small (S : Finset ℕ) {s L : ℕ} (hs : 0 < s) (hL : 0 < L)
    (W : Finset (ZMod p)) (hW : p ≤ 2*(s*L)*W.card)
    (hm : 1024*L*s^6 ≤ S.card) (z : Three P × Coeff p)
    (hz : loss S s W z < 1) : ∃ x ∈ S, seen s W z x ≠ 0 := by
  have hv : 0 < S.card := lt_of_lt_of_le (by positivity) hm
  have hp₀ := (Fact.out : p.Prime).pos
  have hw : 0 < W.card := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hW; omega)
  have hm₀ : 0 < mu s W := by unfold mu dens; positivity
  by_contra! h
  have hh : (∑ x ∈ S, (seen s W z x - mu s W)) = -((S.card:ℝ)*mu s W) := by
    rw [sum_sub_distrib,sum_eq_zero h,sum_const,nsmul_eq_mul,zero_sub]
  rw [loss,hh,neg_sq, div_self (by positivity)] at hz
  exact lt_irrefl _ hz

theorem simultaneous {I : Type} [Fintype I] (S : I → Finset ℕ) (s L c : I → ℕ)
    (hS : ∀ i, ∀ x ∈ S i, 0 < x) (hs : ∀ i, 0 < s i)
    (hc : ∀ i, c i < L i) (hm : ∀ i, 1024*L i*(s i)^6 ≤ (S i).card)
    (hsum : (∑ i, 1/(s i:ℝ)) < 1) (hP : ∀ i, ∀ x ∈ S i, s i*x ∣ P)
    (hp : P*P < p) (hp' : ∀ i, s i*L i ≤ p) :
    ∃ z : Three P × Coeff p, ∀ i, ∃ x ∈ S i, seen (s i) (target p (L i) (c i) (s i)) z x ≠ 0 := by
  let W := fun i => target p (L i) (c i) (s i)
  have hW : ∀ i, p ≤ 2*(s i*L i)*(W i).card :=
    fun i => target_size (hc i) (hs i) (hp' i)
  have hL : ∀ i, 0 < L i := fun i => lt_of_le_of_lt (Nat.zero_le _) (hc i)
  let f := fun (z : Three P × Coeff p) i => loss (S i) (s i) (W i) z
  have ht : (𝔼 z, ∑ i, f z i) < 1 := by
    rw [expect_sum_comm]
    exact lt_of_le_of_lt
      (sum_le_sum (fun i _ => loss_le (S i) (hS i) (hs i) (hL i) (W i) (hW i)
        (hP i) hp (hm i))) hsum
  obtain ⟨z,_,hz⟩ := exists_lt_of_expect_lt univ_nonempty ht
  refine ⟨z,fun i => loss_small (S i) (hs i) (hL i) (W i) (hW i) (hm i) z ?_⟩
  exact lt_of_le_of_lt (single_le_sum (f:=f z)
    (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)) hz

end
end Gap963.Oz.Grid

/-! Prescribe a finite list of labels and residues while preserving every
signed relation. The input lists need not be disjoint. -/

namespace Gap963.Oz
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def Preserves (x b : I → ℕ) : Prop :=
  ∀ e : I → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i * (x i:ℤ)) = 0 →
    (∑ i, e i * (b i:ℤ)) = 0

namespace Grid
private theorem no_wrap {M : ℕ} (hM : 0 < M) (s : I → ℕ) (hs : ∀ i, 0 < s i)
    (hsum : (∑ i, 1/(s i:ℝ)) < 1) (y : I → ℕ) (hy : ∀ i, s i * y i < M)
    (e : I → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : ((∑ i, e i * (y i:ℤ) : ℤ) : ZMod M) = 0) :
    ∑ i, e i * (y i:ℤ) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hz
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [← Int.ofNat_lt,Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos (show (0:ℤ) < M by exact_mod_cast hM)]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  have h : (∑ i, (|e i * (y i:ℤ)|:ℝ)) < M := by
    apply lt_of_le_of_lt _ (show (∑ i, 1/(s i:ℝ)) * (M:ℝ) < M by
      simpa using (mul_lt_mul_of_pos_right hsum hM'))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have h₀ : |e i * (y i:ℤ)| ≤ (y i:ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      simpa using (mul_le_mul_of_nonneg_right (he i) (Int.natCast_nonneg (y i)))
    apply le_trans (show (|e i * (y i:ℤ)|:ℝ) ≤ (y i:ℝ) by exact_mod_cast h₀)
    rw [one_div, le_inv_mul_iff₀ (by exact_mod_cast hs i)]
    exact_mod_cast (hy i).le
  exact_mod_cast h

private theorem linear_row {P p : ℕ} [NeZero P] [Fact p.Prime]
    (u : Three P) (v : Coeff p) (e : I → ℤ) (x : I → ℕ) :
    ((∑ i, e i * ((measureRow u v (x i)).val:ℤ) : ℤ) : ZMod p) =
    v.1 * ((∑ i, e i * (x i:ℤ) : ℤ) : ZMod p) +
    ∑ j : Fin 3, v.2 j * ((∑ i, e i * (res (slot u j) (x i):ℤ) : ℤ) : ZMod p) := by
  push_cast
  simp only [ZMod.natCast_zmod_val, measureRow, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

private theorem linear_grid {P : ℕ} [NeZero P] (u : ZMod P) (e : I → ℤ) (x : I → ℕ) :
    ((∑ i, e i * (res u (x i):ℤ) : ℤ) : ZMod P) =
      u * ((∑ i, e i * (x i:ℤ) : ℤ) : ZMod P) := by
  push_cast
  simp only [res,ZMod.natCast_zmod_val, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem pres {P p : ℕ} [NeZero P] [Fact p.Prime]
    (s : I → ℕ) (hs : ∀ i, 0 < s i) (hsum : (∑ i, 1/(s i:ℝ)) < 1)
    (x : I → ℕ) (u : Three P) (v : Coeff p)
    (hu : ∀ j : Fin 3, ∀ i, s i * res (slot u j) (x i) < P)
    (hv : ∀ i, s i * (measureRow u v (x i)).val < p) :
    Preserves x (fun i => (measureRow u v (x i)).val) := by
  intro e he hrel
  have h : ∀ j : Fin 3, ∑ i, e i * (res (slot u j) (x i):ℤ) = 0 := by
    intro j
    apply no_wrap (NeZero.pos P) s hs hsum _ (hu j) e he
    rw [linear_grid,hrel]
    simp
  apply no_wrap (Fact.out : p.Prime).pos s hs hsum _ hv e he
  rw [linear_row,hrel]
  simp only [h,Int.cast_zero, mul_zero, sum_const_zero, add_zero]

omit [Fintype I] in
private theorem seen_ok {P p s L c x : ℕ} [NeZero P] [Fact p.Prime]
    (u : Three P) (v : Coeff p) (hc : c < L) (hs : 0 < s)
    (h : seen s (target p L c s) (u,v) x ≠ 0) :
    (∀ j : Fin 3, s * res (slot u j) x < P) ∧
    s * (measureRow u v x).val < p ∧ ∃ a : ℕ, (measureRow u v x).val = L*a+c := by
  simp only [seen, cube, ne_eq, mul_eq_zero, not_or] at h
  have H : ∀ z : ZMod P, hit s z x ≠ 0 → s * res z x < P := by
    intro z hh
    by_contra hn
    simp [hit,hn] at hh
  refine ⟨?_, target_mem hc hs ?_⟩
  · intro j
    fin_cases j
    · exact H _ h.1.1.1
    · exact H _ h.1.1.2
    · exact H _ h.1.2
  · by_contra hn
    exact h.2 (ite_eq_right hn)

end Grid

/-- A quantitative simultaneous selection result for arbitrary finite lists. -/
theorem sample_lists (S : I → Finset ℕ) (s L c : I → ℕ)
    (hS : ∀ i, ∀ x ∈ S i, 0 < x) (hs : ∀ i, 0 < s i)
    (hc : ∀ i, c i < L i) (hm : ∀ i, 1024*L i*(s i)^6 ≤ (S i).card)
    (hsum : (∑ i, 1/(s i:ℝ)) < 1) :
    ∃ x b : I → ℕ, (∀ i, x i ∈ S i) ∧ (∀ i, ∃ a : ℕ, b i = L i*a+c i) ∧ Preserves x b := by
  classical
  let P := ∏ i, ∏ x ∈ S i, s i * x
  have hP₀ : 0 < P := prod_pos (fun i _ => prod_pos (fun x hx => mul_pos (hs i) (hS i x hx)))
  have : NeZero P := ⟨hP₀.ne'⟩
  have hP : ∀ i, ∀ x ∈ S i, s i*x ∣ P := by
    intro i x hx
    exact (dvd_prod_of_mem (fun y => s i*y) hx).trans
      (dvd_prod_of_mem (fun j => ∏ y ∈ S j, s j*y) (mem_univ i))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (P*P + (∑ i, s i*L i) + 1)
  have : Fact p.Prime := ⟨hprime⟩
  have hp' : ∀ i, s i*L i ≤ p := by
    intro i
    apply le_trans (single_le_sum (f:=fun j => s j*L j) (fun _ _ => Nat.zero_le _) (mem_univ i))
    omega
  obtain ⟨⟨u,v⟩,hz⟩ := Grid.simultaneous S s L c hS hs hc hm hsum hP (by omega : P*P < p) hp'
  choose x hx hx' using hz
  have hh := fun i => Grid.seen_ok u v (hc i) (hs i) (hx' i)
  exact ⟨x,_,hx,fun i => (hh i).2.2, Grid.pres s hs hsum x u v
    (fun j i => (hh i).1 j) (fun i => (hh i).2.1)⟩

end
end Gap963.Oz
