import Mathlib
import Conjectures.TriangleLogSaving.Da02

open Finset
open scoped Classical
open LayerDA

namespace RowDB
noncomputable section

def partialRow (p a : ℕ) (u : ℕ → ℤ) : Prop :=
  ∃ x ∈ range (p^a), ∃ y ∈ range (p^a),
    x % (p^a/p) = y % (p^a/p) ∧ u x = 0 ∧ u y ≠ 0

def sameAbs (p a : ℕ) (u v : ℕ → ℤ) : Prop :=
  ∀ x ∈ range (p^a), |u x| ≤ 1 ∧ |u x| = |v x|

def topPhase (p a : ℕ) (u v : ℕ → ℤ) : Prop :=
  ∃ s ∈ range (p^a), ∀ r ∈ range (p^a), L p (p^a) v a r = L p (p^a) u a (r+s)

private lemma rowModPos (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    0 < p^a/p := by
  rw [← Nat.pow_sub_one hp.ne_zero (by omega : a ≠ 0)]
  exact pow_pos hp.pos _

private lemma rowEntry (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (r i : ℕ)
    (hi : i ∈ range p) :
    r % (p^a/p)+i*(p^a/p) ∈ range (p^a) ∧
      (r % (p^a/p)+i*(p^a/p)) % (p^a/p) = r % (p^a/p) := by
  let m := p^a/p
  have hm : 0 < m := rowModPos p a hp ha
  have he : p*m = p^a := Nat.mul_div_cancel' (dvd_pow_self p (by omega : a ≠ 0))
  constructor
  · apply mem_range.mpr
    calc
      _ < m + i*m := Nat.add_lt_add_right (Nat.mod_lt r hm) _
      _ = (i+1)*m := by rw [Nat.succ_mul,Nat.add_comm]
      _ ≤ p*m := Nat.mul_le_mul_right _ (mem_range.mp hi)
      _ = _ := he
  · rw [Nat.add_mul_mod_self_right,Nat.mod_mod]

private lemma rowImage (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (r : ℕ) :
    ((range (p^a)).filter fun x => x % (p^a/p) = r % (p^a/p)) =
      (range p).image (fun i => r % (p^a/p)+i*(p^a/p)) := by
  let m := p^a/p
  have hm : 0 < m := rowModPos p a hp ha
  have he : p*m = p^a := Nat.mul_div_cancel' (dvd_pow_self p (by omega : a ≠ 0))
  ext x
  constructor
  · intro h
    obtain ⟨hx,e⟩ := mem_filter.mp h
    have hq : x/m < p := (Nat.div_lt_iff_lt_mul hm).mpr ((mem_range.mp hx).trans_eq he.symm)
    refine mem_image.mpr ⟨x/m,mem_range.mpr hq,?_⟩
    change r % m + x/m*m = x
    rw [← show x % m = r % m from e,Nat.mul_comm,Nat.mod_add_div]
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr (rowEntry p a hp ha r i hi)

lemma row_sum (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (u : ℕ → ℤ) (r : ℕ) :
    M (p^a) u (p^a/p) r = ∑ i ∈ range p, u (r % (p^a/p)+i*(p^a/p)) := by
  rw [M,← sum_filter,rowImage p a hp ha r,sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (rowModPos p a hp ha)
    (Nat.add_left_cancel h)

lemma row_card (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (r : ℕ) :
    ((range (p^a)).filter fun x => x % (p^a/p) = r % (p^a/p)).card = p := by
  rw [rowImage p a hp ha r,card_image_of_injective,card_range]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_right (rowModPos p a hp ha)
    (Nat.add_left_cancel h)

lemma low_sum (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (u : ℕ → ℤ) (k r : ℕ)
    (hk : k ∣ p^a/p) :
    M (p^a) u k r = ∑ x ∈ range (p^a/p), if x % k = r % k then M (p^a) u (p^a/p) x else 0 := by
  let m := p^a/p
  have hm : 0 < m := rowModPos p a hp ha
  have maps : ∀ i ∈ range (p^a), i % m ∈ range m := fun i _ => mem_range.mpr (Nat.mod_lt i hm)
  rw [M,← sum_fiberwise_of_maps_to (g := fun i => i % m) maps]
  refine sum_congr rfl fun x hx => ?_
  have e (i : ℕ) (hi : i ∈ (range (p^a)).filter fun i => i % m = x) : i % k = x % k := by
    rw [← Nat.mod_mod_of_dvd i hk,(mem_filter.mp hi).2]
  by_cases h : x % k = r % k
  · conv_rhs => rw [ite_eq_left h,M,← sum_filter,Nat.mod_eq_of_lt (mem_range.mp hx)]
    exact sum_congr rfl fun i hi => ite_eq_left ((e i hi).trans h)
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => ite_eq_right (fun u => h ((e i hi).symm.trans u))

lemma top_zero (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (u v : ℕ → ℤ)
    (hd : ∀ x ∈ range (p^a), ∀ y ∈ range (p^a), x % (p^a/p) = y % (p^a/p) →
      u x - v x = u y - v y) :
    ∀ r ∈ range (p^a), L p (p^a) v a r = L p (p^a) u a r := by
  intro r hr
  have eq : M (p^a) u (p^a/p) r - M (p^a) v (p^a/p) r = (p:ℤ) * (u r - v r) := by
    rw [row_sum p a hp ha,row_sum p a hp ha,← sum_sub_distrib]
    calc
      _ = ∑ _i ∈ range p, (u r - v r) := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨h,e⟩ := rowEntry p a hp ha r i hi
        exact hd _ h r hr e
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [L,L,lastM _ hr,lastM _ hr,Nat.pow_sub_one hp.ne_zero (by omega : a ≠ 0)]
  linarith only [eq]
lemma hop {α : Type} (p a s : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hs : s ∈ range (p^a)) (hs0 : s ≠ 0)
    (f : ℕ → α) (hinv : ∀ x ∈ range (p^a), f x = f ((x+s) % (p^a))) :
    ∀ x ∈ range (p^a), ∀ y ∈ range (p^a), x % (p^a/p) = y % (p^a/p) → f x = f y := by
  have pos : 0 < p^a := pow_pos hp.pos a
  have dg : Nat.gcd s (p^a) ∣ p^a/p := by
    obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right s (p^a))
    have ne : k ≠ a := by
      intro h
      have dl := Nat.gcd_dvd_left s (p^a)
      rw [e,h] at dl
      exact (not_le_of_gt (mem_range.mp hs)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) dl)
    rw [e,← Nat.pow_sub_one hp.ne_zero (by omega : a ≠ 0)]
    exact Nat.pow_dvd_pow p (by omega)
  have step (z k : ℕ) : f ((z+s*k) % (p^a)) = f (z % (p^a)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      have h := hinv ((z+s*k) % (p^a)) (mem_range.mpr (Nat.mod_lt _ pos))
      rw [Nat.mod_add_mod] at h
      exact h.symm.trans ih
  have red (z : ℕ) : f (z % (p^a)) = f (z % s % (p^a)) := by
    have h := step (z % s) (z / s)
    rw [Nat.mod_add_div] at h
    exact h
  intro x hx y hy e
  obtain ⟨z,hx',hy'⟩ := Nat.chineseRemainder' (Nat.ModEq.of_dvd dg
    (show x ≡ y [MOD p^a/p] from e))
  change z % s = x % s at hx'
  change z % (p^a) = y % (p^a) at hy'
  calc
    f x = f (x % (p^a)) := by rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    _ = f (x % s % (p^a)) := red x
    _ = f (z % (p^a)) := by rw [red z,hx']
    _ = f y := by rw [hy',Nat.mod_eq_of_lt (mem_range.mp hy)]

lemma rigid (p a : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 1 ≤ a) (u v : ℕ → ℤ)
    (hab : sameAbs p a u v) (hmix : partialRow p a u) (htop : topPhase p a u v) :
    ∀ x ∈ range (p^a), ∀ y ∈ range (p^a), x % (p^a/p) = y % (p^a/p) →
      u x - v x = u y - v y := by
  obtain ⟨s,hs,phase⟩ := htop
  have same (w : ℕ → ℤ) {x y : ℕ} (e : x % (p^a/p) = y % (p^a/p)) :
      M (p^a) w (p^(a-1)) x = M (p^a) w (p^(a-1)) y := by
    rw [Nat.pow_sub_one hp.ne_zero (by omega : a ≠ 0)]
    unfold M
    rw [e]
  by_cases h : s = 0
  · subst s
    intro x hx y hy e
    have ex := phase x hx
    have ey := phase y hy
    unfold L at ex ey
    rw [Nat.add_zero,lastM v hx,lastM u hx,same u e,same v e] at ex
    rw [Nat.add_zero,lastM v hy,lastM u hy] at ey
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    rw [mul_sub,mul_sub]
    linarith only [ex,ey]
  exfalso
  have pair (q r : ℕ) : M (p^a) u q r ≡ M (p^a) v q r [ZMOD 2] := by
    unfold M
    apply Int.ModEq.sum
    intro x hx
    split
    · have eh := (hab x hx).2
      unfold Int.ModEq
      rcases abs_eq_abs.mp eh with eq | eq <;> omega
    · exact Int.ModEq.refl _
  have per (z : ℕ) : L p (p^a) u a z = L p (p^a) u a (z % (p^a)) := by
    unfold L M
    rw [Nat.mod_mod, Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow p (Nat.sub_le a 1))]
  have inv (x : ℕ) (hx : x ∈ range (p^a)) :
      L p (p^a) u a x % 2 = L p (p^a) u a ((x+s) % (p^a)) % 2 := by
    rw [← per,← phase x hx]
    exact (((pair (p^a) x).mul_left p).sub (pair (p^(a-1)) x)).eq
  obtain ⟨x,hx,y,hy,e,ux,uy⟩ := hmix
  have ef := hop p a s hp ha hs h (fun z => L p (p^a) u a z % 2) inv x hx y hy e
  change L p (p^a) u a x % 2 = L p (p^a) u a y % 2 at ef
  unfold L at ef
  rw [lastM u hx,lastM u hy,same u e,ux,mul_zero] at ef
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have b := abs_le.mp (hab y hy).1
  have yy : u y = 1 ∨ u y = -1 := by omega
  rcases yy with eq | eq
  · rw [eq,mul_one] at ef
    omega
  · rw [eq,mul_neg_one] at ef
    omega

private lemma opposite (S : Finset ℕ) (u v : ℕ → ℤ)
    (h : (∑ x ∈ S, u x) = ∑ x ∈ S, v x)
    (hne : 0 < (S.filter fun x => u x ≠ v x).card) :
    ∃ x ∈ S, ∃ y ∈ S, u x ≠ v x ∧ u y ≠ v y ∧ u x - v x ≠ u y - v y := by
  let T := S.filter fun x => u x ≠ v x
  obtain ⟨x,hx⟩ := card_pos.mp hne
  obtain ⟨hx',huv⟩ := mem_filter.mp hx
  refine ⟨x,hx',?_⟩
  by_contra! hf
  have hsum : (∑ y ∈ T, (u y - v y)) = 0 := by
    unfold T
    rw [sum_filter]
    refine Eq.trans (b := ∑ y ∈ S, (u y - v y)) (sum_congr rfl ?_) ?_
    · intro y _
      split
      · rfl
      · rename_i h
        simp [not_ne_iff.mp h]
    · rw [sum_sub_distrib,h,sub_self]
  have ec : (∑ y ∈ T, (u y - v y)) = ∑ _y ∈ T, (u x - v x) := by
    apply sum_congr rfl
    intro y hy
    exact (hf y (mem_filter.mp hy).1 huv (mem_filter.mp hy).2).symm
  rw [ec,sum_const,nsmul_eq_mul] at hsum
  exact (mul_ne_zero (by exact_mod_cast hne.ne' : (T.card:ℤ) ≠ 0)
    (sub_ne_zero.mpr huv)) hsum

private lemma row_dist (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (u v : ℕ → ℤ)
    (h : (∑ x ∈ range (p^a), u x) = ∑ x ∈ range (p^a), v x)
    (hd : ∀ x ∈ range (p^a), ∀ y ∈ range (p^a), x % (p^a/p) = y % (p^a/p) →
      u x - v x = u y - v y)
    (hne : 0 < ((range (p^a)).filter fun x => u x ≠ v x).card) :
    2*p ≤ ((range (p^a)).filter fun x => u x ≠ v x).card := by
  obtain ⟨x,hx,y,hy,h1,h2,h3⟩ := opposite _ u v h hne
  let R := fun z : ℕ => (range (p^a)).filter fun i => i % (p^a/p) = z % (p^a/p)
  have dis : Disjoint (R x) (R y) := by
    refine disjoint_left.mpr fun i hi hj => h3 (hd x hx y hy ?_)
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have sub (z : ℕ) (hz : z ∈ range (p^a)) (huv : u z ≠ v z) :
      R z ⊆ (range (p^a)).filter fun i => u i ≠ v i := by
    intro i hi
    obtain ⟨hit,his⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hit, sub_ne_zero.mp ?_⟩
    rw [hd i hit z hz his]
    exact sub_ne_zero.mpr huv
  have H := card_le_card (union_subset (sub x hx h1) (sub y hy h2))
  rwa [card_union_of_disjoint dis, show (R x).card = p from row_card p a hp ha _,
    show (R y).card = p from row_card p a hp ha _, ← two_mul] at H

lemma lower (p a : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 1 ≤ a)
    (twoCase : ∀ u v : ℕ → ℤ, sameAbs p 2 u v → partialRow p 2 u →
      (∀ r ∈ range (p^2), D (p^2) u r = D (p^2) v r) → ∀ r ∈ range (p^2), u r = v r)
    (u v : ℕ → ℤ) (hab : sameAbs p a u v) (hmix : partialRow p a u)
    (h : ∀ r ∈ range (p^a), D (p^a) u r = D (p^a) v r)
    (hne : 0 < ((range (p^a)).filter fun x => u x ≠ v x).card) :
    3 ≤ a ∧ 2*p ≤ ((range (p^a)).filter fun x => u x ≠ v x).card := by
  obtain ⟨h0,h1⟩ := (LayerDA.finish (a := a) hp hp3 u v).mp h
  have hd := rigid p a hp hp3 ha u v hab hmix (h1 a (mem_Icc.mpr ⟨ha,le_rfl⟩))
  have lb := row_dist p a hp ha u v h0 hd hne
  refine ⟨?_,lb⟩
  by_contra! hh
  rcases show a = 1 ∨ a = 2 by omega with rfl|rfl
  · have hc := lb.trans (card_filter_le _ _)
    rw [card_range,pow_one] at hc
    omega
  · obtain ⟨r,hr⟩ := card_pos.mp hne
    exact (mem_filter.mp hr).2 (twoCase u v hab hmix h r (mem_filter.mp hr).1)

private lemma two_rows (p : ℕ) (hp : p.Prime) (u v : ℕ → ℤ)
    (hab : sameAbs p 2 u v)
    (hrig : ∀ x ∈ range (p^2), ∀ y ∈ range (p^2), x % (p^2/p) = y % (p^2/p) →
      u x - v x = u y - v y) (r : ℕ) (hr : r ∈ range (p^2)) :
    (u r = v r ∧ M (p^2) u p r = M (p^2) v p r) ∨
    (M (p^2) v p r = -M (p^2) u p r ∧ |M (p^2) u p r| = (p:ℤ)) := by
  have div : p^2/p = p := by rw [sq,Nat.mul_div_cancel _ hp.pos]
  let F := (range (p^2)).filter fun x => x % p = r % p
  have cr : F.card = p := by
    simpa only [div] using row_card p 2 hp (by decide) r
  have sum (w : ℕ → ℤ) : M (p^2) w p r = ∑ x ∈ F, w x := by
    rw [M,← sum_filter]
  have diff (x : ℕ) (hx : x ∈ F) : u x - v x = u r - v r :=
    hrig x (mem_filter.mp hx).1 r hr (by rw [div]; exact (mem_filter.mp hx).2)
  by_cases e : u r = v r
  · left
    refine ⟨e,?_⟩
    rw [sum,sum]
    exact sum_congr rfl fun x hx => by have := diff x hx; omega
  right
  have neg := (abs_eq_abs.mp (hab r hr).2).resolve_left e
  have flip (x : ℕ) (hx : x ∈ F) : u x = u r ∧ v x = -u r := by
    have := diff x hx
    rcases abs_eq_abs.mp (hab x (mem_filter.mp hx).1).2 with h | h <;> omega
  have one : |u r| = 1 := by
    have b := abs_le.mp (hab r hr).1
    have alt : u r = 1 ∨ u r = -1 := by omega
    rcases alt with h | h <;> simp [h]
  have su : M (p^2) u p r = (p:ℤ) * u r := by
    rw [sum,sum_congr rfl (fun x hx => (flip x hx).1),sum_const,cr,nsmul_eq_mul]
  have sv : M (p^2) v p r = (p:ℤ) * (-u r) := by
    rw [sum,sum_congr rfl (fun x hx => (flip x hx).2),sum_const,cr,nsmul_eq_mul]
  rw [sv,su,mul_neg,abs_mul,abs_of_nonneg (Int.natCast_nonneg p),one,mul_one]
  exact ⟨rfl,rfl⟩

private lemma two_small (p : ℕ) (hp : p.Prime) (u v : ℕ → ℤ)
    (hab : sameAbs p 2 u v) (hmix : partialRow p 2 u) : ∃ x, |M (p^2) u p x| < (p:ℤ) := by
  obtain ⟨x,hx,_,_,_,u0,_⟩ := hmix
  have div : p^2/p = p := by rw [sq,Nat.mul_div_cancel _ hp.pos]
  let F := (range (p^2)).filter fun z => z % p = x % p
  have cr : F.card = p := by
    simpa only [div] using row_card p 2 hp (by decide) x
  refine ⟨x,?_⟩
  rw [M,← sum_filter]
  calc
    _ ≤ ∑ z ∈ F, |u z| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _z ∈ F, (1:ℤ) := by
      refine sum_lt_sum (fun z hz => (hab z (mem_filter.mp hz).1).1) ?_
      exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩,by simp [u0]⟩
    _ = _ := by rw [sum_const,cr,nsmul_eq_mul,mul_one]

lemma two (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (u v : ℕ → ℤ)
    (hab : sameAbs p 2 u v) (hmix : partialRow p 2 u)
    (h : ∀ r ∈ range (p^2), D (p^2) u r = D (p^2) v r) :
    ∀ r ∈ range (p^2), u r = v r := by
  obtain ⟨ht,hl⟩ := (LayerDA.finish (a:=2) hp hp3 u v).mp h
  have hr := rigid p 2 hp hp3 (by decide) u v hab hmix (hl 2 (by decide))
  have alt := two_rows p hp u v hab hr
  obtain ⟨s,_,phase⟩ := hl 1 (by decide)
  have shift (r : ℕ) (hr : r ∈ range (p^2)) :
      M (p^2) v p r = M (p^2) u p (r+s) := by
    have e := phase r hr
    have tot (w : ℕ → ℤ) (x : ℕ) : M (p^2) w 1 x = ∑ z ∈ range (p^2), w z := by
      simp [M,Nat.mod_one]
    rw [L,L,pow_one,Nat.sub_self,pow_zero,tot,tot,ht] at e
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) (sub_left_inj.mp e)
  have per (x : ℕ) : M (p^2) u p (x % p) = M (p^2) u p x := by
    unfold M
    rw [Nat.mod_mod]
  intro r hrr
  rcases alt r hrr with hsame | ⟨hv,hu⟩
  · exact hsame.1
  exfalso
  by_cases hzero : s % p = 0
  · have e := shift r hrr
    rw [← per (r+s),← Nat.add_mod_mod,hzero,Nat.add_zero,per,hv] at e
    have zero : M (p^2) u p r = 0 := by omega
    rw [zero,abs_zero] at hu
    omega
  let F := fun x => |M (p^2) u p x|
  have inv (x : ℕ) (hx : x ∈ range (p^1)) : F x = F ((x+s % p) % (p^1)) := by
    have hm : x ∈ range (p^2) :=
      mem_range.mpr ((mem_range.mp hx).trans_le (Nat.pow_le_pow_right hp.pos (by decide)))
    unfold F
    rw [pow_one,Nat.add_mod_mod,per,← shift x hm]
    rcases alt x hm with g | g
    · rw [g.2]
    · rw [g.1,abs_neg]
  have mem (z : ℕ) : z % p ∈ range (p^1) := by
    rw [pow_one]
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  obtain ⟨x,small⟩ := two_small p hp u v hab hmix
  have e := hop p 1 (s % p) hp (by decide) (mem s) hzero F inv (r % p) (mem r) (x % p) (mem x)
    (by rw [pow_one,Nat.div_self hp.pos,Nat.mod_one,Nat.mod_one])
  unfold F at e
  rw [per,per,hu] at e
  exact (ne_of_lt small) e.symm

def signedPattern (q s b x : ℕ) : ℤ :=
  if x % s = 0 then (if x % q = b then -1 else 1)
  else (if x < q then 1 else 0)

lemma pattern_total {p q s : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : s ∣ q) (b r : ℕ) :
    (∑ i ∈ range p, signedPattern q s b (r % q + i*q)) =
      if r % s = 0 then (p:ℤ) * (if r % q = b then -1 else 1) else 1 := by
  have hmod (i : ℕ) : (r % q + i*q) % s = r % s := by
    rw [← Nat.mod_mod_of_dvd (r % q + i*q) hd, Nat.add_mul_mod_self_right, Nat.mod_mod,
      Nat.mod_mod_of_dvd r hd]
  by_cases hr : r % s = 0
  · simp only [signedPattern,hmod,hr,↓reduceIte,Nat.add_mul_mod_self_right,Nat.mod_mod,
      sum_const,card_range,nsmul_eq_mul]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
    · simp only [signedPattern, Nat.mod_mod_of_dvd r hd, hr, ↓reduceIte, zero_mul, add_zero, Nat.mod_lt r hq]
    · intro i _ hi
      have hil : q ≤ i*q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hi)
      have hn : ¬r % q + i*q < q := by omega
      simp only [signedPattern, hmod, hr, hn, ↓reduceIte]

lemma pattern_rotate {p n q s : ℕ} (hs0 : 0 < s) (hs : s < q)
    (hm : ∀ b r, M n (signedPattern q s b) q r =
      if r % s = 0 then (p:ℤ) * (if r % q = b then -1 else 1) else 1) (r : ℕ) :
    M n (signedPattern q s (q-s)) q r = M n (signedPattern q s 0) q (r+s) := by
  have hmod : (r+s) % q = 0 ↔ r % q = q-s := by
    have hqs : (q-s+s) % q = 0 := by rw [Nat.sub_add_cancel hs.le, Nat.mod_self]
    constructor
    · intro he
      have he' : r % q = (q-s) % q := Nat.ModEq.add_right_cancel' s (he.trans hqs.symm)
      rwa [Nat.mod_eq_of_lt (show q-s < q by omega)] at he'
    · intro he
      rw [← Nat.mod_add_mod, he, hqs]
  rw [hm,hm,Nat.add_mod_right]
  simp only [hmod]

lemma rotate_low {n q s k : ℕ} (hq : 0 < q) (hs : s ∣ q) (hk : k ∣ s)
    (u v : ℕ → ℤ) (rot : ∀ r, M n v q r = M n u q (r+s))
    (low : ∀ w r, M n w k r = ∑ x ∈ range q, if x % k = r % k then M n w q x else 0)
    (r : ℕ) : M n v k r = M n u k r := by
  rw [low, low]
  refine sum_bij (fun x _ => (x+s) % q) (fun x _ => mem_range.mpr (Nat.mod_lt _ hq)) ?_ ?_ ?_
  · intro x hx y hy he
    have h : x % q = y % q := Nat.ModEq.add_right_cancel' s he
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt (mem_range.mp hy)] at h
  · intro y hy
    obtain ⟨x,hx,he⟩ := LayerDA.resid hq y s
    rw [Nat.mod_eq_of_lt (mem_range.mp hy)] at he
    exact ⟨x,hx,he.symm⟩
  · intro x _
    have hm : M n u q ((x+s) % q) = M n u q (x+s) := by simp only [M,Nat.mod_mod]
    have he : (x+s) % k = x % k := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hk, add_zero, Nat.mod_mod]
    rw [Nat.mod_mod_of_dvd (x+s) (hk.trans hs), he, rot, hm]

lemma pattern_count {p n q s : ℕ} (hs0 : 0 < s) (hs : s < q) (hd : s ∣ q)
    (hc : ∀ r, ((range n).filter fun x => x % q = r % q).card = p) :
    ((range n).filter fun x => signedPattern q s 0 x ≠ signedPattern q s (q-s) x).card = 2*p := by
  let C := fun r => (range n).filter fun x => x % q = r % q
  have hsub : (q-s) % q = q-s := Nat.mod_eq_of_lt (by omega)
  have hdis : Disjoint (C 0) (C (q-s)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have he := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    rw [Nat.zero_mod,hsub] at he
    omega
  have e : ((range n).filter fun x => signedPattern q s 0 x ≠ signedPattern q s (q-s) x) =
      C 0 ∪ C (q-s) := by
    ext x
    simp only [C,mem_filter,mem_union]
    rw [Nat.zero_mod,hsub]
    by_cases hx : x % q = 0
    · have hxs : x % s = 0 := by rw [← Nat.mod_mod_of_dvd x hd,hx,Nat.zero_mod]
      simp [signedPattern,hxs,hx,show 0 ≠ q-s by omega]
    by_cases hy : x % q = q-s
    · have hxs : x % s = 0 := by
        rw [← Nat.mod_mod_of_dvd x hd, hy, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd dvd_rfl)]
      simp [signedPattern,hxs,hy,show q-s ≠ 0 by omega]
    simp [signedPattern,hx,hy]
  rw [e,card_union_of_disjoint hdis]
  change ((range n).filter fun x => x % q = 0 % q).card +
    ((range n).filter fun x => x % q = (q-s) % q).card = _
  rw [hc, hc, two_mul]

lemma pattern_D (p a : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 3 ≤ a)
    (u v : ℕ → ℤ) (htop : ∀ r ∈ range (p^a), L p (p^a) v a r = L p (p^a) u a r)
    (hrot : ∀ r, M (p^a) v (p^(a-1)) r = M (p^a) u (p^(a-1)) (r+p^(a-2)))
    (hlow : ∀ k, k ∣ p^(a-2) → ∀ r, M (p^a) v k r = M (p^a) u k r) :
    ∀ h ∈ range (p^a), D (p^a) u h = D (p^a) v h := by
  have hzero : 0 ∈ range (p^a) := mem_range.mpr (pow_pos hp.pos _)
  apply (LayerDA.finish (a := a) hp hp3 u v).mpr
  refine ⟨?_,?_⟩
  · simpa only [M,Nat.mod_one,↓reduceIte] using (hlow 1 (one_dvd _) 0).symm
  intro i hi
  obtain ⟨_,hia⟩ := mem_Icc.mp hi
  by_cases hie : i = a
  · subst i
    refine ⟨0,hzero,fun r hr => ?_⟩
    rw [Nat.add_zero,htop r hr]
  by_cases hip : i = a-1
  · subst i
    have hslt : p^(a-2) < p^a := Nat.pow_lt_pow_right (by omega) (by omega)
    refine ⟨p^(a-2),mem_range.mpr hslt,fun r _ => ?_⟩
    have hper : M (p^a) u (p^(a-2)) (r+p^(a-2)) = M (p^a) u (p^(a-2)) r := by
      simp only [M,Nat.add_mod_right]
    rw [L,L,show a-1-1 = a-2 by omega,hrot,hlow _ dvd_rfl, hper]
  refine ⟨0,hzero,fun r _ => ?_⟩
  rw [Nat.add_zero,L,L,hlow _ (Nat.pow_dvd_pow p (by omega)),
    hlow _ (Nat.pow_dvd_pow p (by omega))]

lemma witness (p a : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 3 ≤ a) :
    ∃ u v : ℕ → ℤ, sameAbs p a u v ∧ partialRow p a u ∧
      (∀ h ∈ range (p^a), D (p^a) u h = D (p^a) v h) ∧
      ((range (p^a)).filter fun x => u x ≠ v x).card = 2*p := by
  let q := p^(a-1)
  let s := p^(a-2)
  let u := signedPattern q s 0
  let v := signedPattern q s (q-s)
  have ha1 : 1 ≤ a := by omega
  have hq : p^a/p = q := (Nat.pow_sub_one hp.ne_zero (by omega : a ≠ 0)).symm
  have hps : p ≤ s := Nat.le_self_pow (by omega : a-2 ≠ 0) p
  have hs0 : 0 < s := by omega
  have hs : s < q := Nat.pow_lt_pow_right (by omega) (by omega : a-2 < a-1)
  have hq0 : 0 < q := by omega
  have hd : s ∣ q := Nat.pow_dvd_pow p (by omega : a-2 ≤ a-1)
  have hn : q+1 < p^a := by
    have he : p^a = q*p := by
      dsimp only [q]
      rw [← pow_succ, Nat.sub_add_cancel ha1]
    rw [he]
    nlinarith
  have hm : ∀ b r, M (p^a) (signedPattern q s b) q r =
      if r % s = 0 then (p:ℤ) * (if r % q = b then -1 else 1) else 1 := by
    intro b r
    have hrow := row_sum p a hp ha1 (signedPattern q s b) r
    rw [hq] at hrow
    exact hrow.trans (pattern_total hp.pos hq0 hd b r)
  have hrot : ∀ r, M (p^a) v q r = M (p^a) u q (r+s) := pattern_rotate hs0 hs hm
  refine ⟨u,v,?_,?_,?_,?_⟩
  · intro x _
    simp only [u,v,signedPattern]
    split_ifs <;> norm_num
  · refine ⟨q+1,mem_range.mpr hn,1,mem_range.mpr (by omega),?_,?_,?_⟩
    · rw [hq, Nat.add_comm q, Nat.add_mod_right]
    · have hx : (q+1) % s = 1 := by
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt (show 1 < s by omega)]
      simp [u,signedPattern,hx]
    · simp [u,signedPattern,Nat.mod_eq_of_lt (show 1 < s by omega),show 1 < q by omega]
  · apply pattern_D p a hp hp3 ha u v _ hrot
    · intro k hk
      apply rotate_low hq0 hd hk u v hrot
      intro w r
      have h := low_sum p a hp ha1 w k r (hq.symm ▸ hk.trans hd)
      rwa [hq] at h
    · apply top_zero p a hp ha1 u v
      intro x _ y _ hxy
      rw [hq] at hxy
      have hxys : x % s = y % s := Nat.ModEq.of_dvd hd hxy
      simp only [u,v,signedPattern,hxy,hxys]
      split_ifs <;> simp
  · apply pattern_count hs0 hs hd
    intro r
    have h := row_card p a hp ha1 r
    rwa [hq] at h
end
end RowDB

theorem Conjectures.TriangleLogSaving.Db04 : (open scoped Classical in
∀ p a : ℕ, p.Prime → 3 ≤ p → 1 ≤ a →
let n := p^a
let I := Finset.range n
let D := fun (u : ℕ → ℤ) (b h : ℕ) =>
 ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
 if (x+(b-1)*y) % n = (h+b*z) % n then u x*u y*u z else 0
∀ t : ℕ,
 (∃ u v : ℕ → ℤ,
   (∀ x ∈ I, |u x| ≤ 1 ∧ |u x| = |v x|) ∧
   (∃ x ∈ I, ∃ y ∈ I, x % (n/p) = y % (n/p) ∧ u x = 0 ∧ u y ≠ 0) ∧
   (∀ h ∈ I, D u 2 h = D v 2 h) ∧
   let d := (I.filter fun x => u x ≠ v x).card
   0 < d ∧ d ≤ t) ↔ (3 ≤ a ∧ 2*p ≤ t)) := by
  intro p a hp hp3 ha n I B t
  constructor
  · rintro ⟨u,v,hab,hmix,h,hd⟩
    obtain ⟨ha3,hp2⟩ := RowDB.lower p a hp hp3 ha (RowDB.two p hp hp3) u v hab hmix h hd.1
    exact ⟨ha3,hp2.trans hd.2⟩
  · rintro ⟨ha3,ht⟩
    obtain ⟨u,v,hab,hmix,h,hd⟩ := RowDB.witness p a hp hp3 ha3
    refine ⟨u,v,hab,hmix,h,?_⟩
    change 0 < ((range (p^a)).filter fun x => u x ≠ v x).card ∧ _
    exact ⟨(by omega),hd.le.trans ht⟩
