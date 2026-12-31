import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DC01
open Finset

def deg (E : ℕ → Finset ℕ) (H : Finset ℕ) (p : ℕ) : ℕ :=
  (H.filter fun x => p ∈ E x).card

def Balance (B : Finset ℕ) (E : ℕ → Finset ℕ) (t : ℕ) : Prop :=
  ∃ U V : Finset ℕ, U ⊆ B ∧ V ⊆ B ∧ Disjoint U V ∧ U.card = V.card + t ∧
    ∀ p : ℕ, p ≠ 0 → deg E U p = deg E V p

def Paths (B : Finset ℕ) (E : ℕ → Finset ℕ) (t : ℕ) : Prop :=
  ∃ (l : ℕ → ℕ) (v e : ℕ → ℕ → ℕ),
    (∀ j < t, v j 0 = 0 ∧ v j (2*l j+1) = 0 ∧
      (∀ i ∈ Finset.Icc 1 (2*l j), v j i ≠ 0) ∧
      ∀ i < 2*l j+1, e j i ∈ B ∧ v j i ≠ v j (i+1) ∧
        E (e j i) = {v j i, v j (i+1)}) ∧
    Set.InjOn (fun z : ℕ × ℕ => e z.1 z.2) {z | z.1 < t ∧ z.2 < 2*l z.1+1}

end DC01

namespace DC01
open Finset

def ends (D m : ℕ) := ({m.minFac, if m/m.minFac ≤ D then m/m.minFac else 0} : Finset ℕ)

def Good (D m : ℕ) : Prop :=
  1 < m ∧ D < m ∧ m ≤ D^2 ∧ m < m.minFac^3 ∧ ¬∃ r : ℕ, r^2 = m

private lemma two_factors {D m : ℕ} (hm : Good D m) (h : ¬m.Prime) :
    m.minFac.Prime ∧ (m/m.minFac).Prime ∧ m.minFac ≠ m/m.minFac ∧ m.minFac ≤ D := by
  obtain ⟨ha, -, hbd, hh, hsq⟩ := hm
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hpos := hp.pos
  have hne : m ≠ 0 := by omega
  have h₀ := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hne) h
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hq : m.minFac ≤ m / m.minFac :=
    Nat.le_of_mul_le_mul_left (by rw [he, ← pow_two]; exact h₀) hpos
  have hbig : 2 ≤ m / m.minFac := hp.two_le.trans hq
  refine ⟨hp, ?_, ?_, ?_⟩
  · by_contra hq'
    have h₂ := Nat.minFac_sq_le_self (show 0 < m/m.minFac by omega) hq'
    have hs : m.minFac ≤ (m/m.minFac).minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (show m/m.minFac ≠ 1 by omega)).two_le
        ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)))
    have := Nat.mul_le_mul_left m.minFac ((Nat.pow_le_pow_left hs 2).trans h₂)
    rw [he, ← pow_succ'] at this
    exact (not_le.mpr hh) this
  · intro e
    exact hsq ⟨m.minFac, by rw [pow_two]; exact (congrArg (m.minFac * ·) e).trans he⟩
  · nlinarith

lemma ends_card {D m : ℕ} (hm : Good D m) (h : ¬m.Prime) : (ends D m).card = 2 := by
  obtain ⟨hp, -, hn, -⟩ := two_factors hm h
  apply card_pair
  split
  · exact hn
  · exact hp.ne_zero

lemma ends_range {D m d : ℕ} (hm : Good D m) (h : ¬m.Prime)
    (he : d ∈ ends D m) (hd : d ≠ 0) : 2 ≤ d ∧ d ≤ D := by
  obtain ⟨hp, hq, -, h₁⟩ := two_factors hm h
  simp only [ends, mem_insert, mem_singleton] at he
  rcases he with rfl | he
  · exact ⟨hp.two_le,h₁⟩
  · split at he
    · exact he.symm ▸ (And.intro hq.two_le ‹m/m.minFac ≤ D›)
    · contradiction

lemma ends_dvd {D m d : ℕ} (hm : Good D m) (h₀ : 2 ≤ d) (h₁ : d ≤ D) :
    d ∣ m ↔ ¬m.Prime ∧ d ∈ ends D m := by
  have hdm := h₁.trans_lt hm.2.1
  constructor
  · intro h
    have hnp : ¬m.Prime := fun hp => (Nat.prime_def_lt'.mp hp).2 d h₀ hdm h
    obtain ⟨hp, hq, -, -⟩ := two_factors hm hnp
    refine ⟨hnp, ?_⟩
    have hh : d ∣ m.minFac * (m/m.minFac) := by rwa [Nat.mul_div_cancel' (Nat.minFac_dvd m)]
    obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp hh
    simp only [ends,mem_insert,mem_singleton]
    rcases (Nat.dvd_prime hp).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime hq).mp hb with rfl|rfl
    · omega
    · simp only [one_mul] at *
      exact Or.inr (ite_eq_left h₁).symm
    · exact Or.inl (mul_one _)
    · exact False.elim ((Nat.ne_of_lt hdm) (Nat.mul_div_cancel' (Nat.minFac_dvd m)))
  · rintro ⟨-, he⟩
    simp only [ends,mem_insert,mem_singleton] at he
    rcases he with rfl | he
    · exact Nat.minFac_dvd _
    · split at he
      · rw [he]
        exact Nat.div_dvd_of_dvd (Nat.minFac_dvd m)
      · omega

end DC01


namespace DC01
open Finset

private theorem permuteThird {n : ℕ} (hn : 3*(n/3) = n) (hn' : 0 < n)
    {f g : ℕ → ℤ} (h : ∀ j ∈ range n, f j = g ((j+n/3) % n)) :
    ∑ j ∈ range n, f j = ∑ j ∈ range n, g j := by
  refine sum_bij' (fun j _ => (j+n/3) % n) (fun j _ => (j+2*(n/3)) % n)
    (fun j _ => mem_range.mpr (Nat.mod_lt _ hn'))
    (fun j _ => mem_range.mpr (Nat.mod_lt _ hn')) ?_ ?_ h
  · intro j hj
    rw [Nat.mod_add_mod, show j + n/3 + 2*(n/3) = j+n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp hj)]
  · intro j hj
    rw [Nat.mod_add_mod, show j + 2*(n/3) + n/3 = j+n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp hj)]

private theorem columnStep {n N x j : ℕ} (hn : 3*(n/3) = n)
    (hN : N ≤ 8*n) (hleft : N ≤ 4*x) (hright : 2*(x+2*n/3*2) < N)
    (h : N/4+1+2*j ∈ (range 3).image (fun i => x+2*n/3*i)) :
    N/4+1+2*((j+n/3) % n) ∈ (range 3).image (fun i => x+2*n/3*i) := by
  obtain ⟨i, hi, he⟩ := mem_image.mp h
  rw [mem_range] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · refine mem_image.mpr ⟨1, mem_range.mpr (by decide), ?_⟩
    rw [Nat.mod_eq_of_lt (show j+n/3<n by omega)]
    omega
  · refine mem_image.mpr ⟨2, mem_range.mpr (by decide), ?_⟩
    rw [Nat.mod_eq_of_lt (show j+n/3<n by omega)]
    omega
  · refine mem_image.mpr ⟨0, mem_range.mpr (by decide), ?_⟩
    rw [Nat.mod_eq_sub_mod (show j+n/3≥n by omega),
      Nat.mod_eq_of_lt (show j+n/3-n<n by omega)]
    omega

private def threeFold (n h : ℕ) (f g k : ℕ → ℤ) : ℤ :=
  ∑ x ∈ range n, ∑ y ∈ range n, ∑ z ∈ range n,
    if (x+y) % n = (h+2*z) % n then f x*g y*k z else 0

private theorem splitFold (n h : ℕ) (f g : ℕ → ℤ) :
    threeFold n h f f f - threeFold n h g g g =
    threeFold n h (f-g) f f + threeFold n h g (f-g) f + threeFold n h g g (f-g) := by
  unfold threeFold
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [Pi.sub_apply]
  split <;> ring

private theorem col_period {n : ℕ} (hn : 3*(n/3) = n) (hp : 0 < n)
    {f g : ℕ → ℤ} (hper : ∀ j ∈ range n, (f-g) j = (f-g) ((j+n/3) % n)) (h : ℕ) :
    threeFold n h f f f - threeFold n h g g g =
    threeFold n ((h+n/3) % n) f f f - threeFold n ((h+n/3) % n) g g g := by
  rw [splitFold, splitFold]
  unfold threeFold
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine permuteThird hn hp fun x hx => sum_congr rfl fun y _ =>
      sum_congr rfl fun z _ => ?_
    rw [hper x hx, Nat.mod_add_mod, Nat.mod_add_mod,
      show x+n/3+y=x+y+n/3 by omega, show h+n/3+2*z=h+2*z+n/3 by omega]
    have hi : ((x+y+n/3) % n=(h+2*z+n/3) % n) ↔ (x+y) % n=(h+2*z) % n :=
      Nat.ModEq.add_iff_right (Nat.ModEq.refl _)
    simp only [hi]
  · refine sum_congr rfl fun x _ => permuteThird hn hp fun y hy =>
      sum_congr rfl fun z _ => ?_
    rw [hper y hy, Nat.add_mod_mod, Nat.mod_add_mod,
      show x+(y+n/3)=x+y+n/3 by omega, show h+n/3+2*z=h+2*z+n/3 by omega]
    have hi : ((x+y+n/3) % n=(h+2*z+n/3) % n) ↔ (x+y) % n=(h+2*z) % n :=
      Nat.ModEq.add_iff_right (Nat.ModEq.refl _)
    simp only [hi]
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      permuteThird hn hp fun z hz => ?_
    have hi : ((h+n/3) % n+2*((z+n/3) % n)) % n = (h+2*z) % n := by
      have he := (Nat.mod_modEq (h+n/3) n).add ((Nat.mod_modEq (z+n/3) n).mul_left 2)
      change ((h+n/3) % n+2*((z+n/3) % n)) % n = (h+n/3+2*(z+n/3)) % n at he
      rw [he, show h+n/3+2*(z+n/3)=h+2*z+n by omega, Nat.add_mod_right]
    rw [hper z hz, hi]

theorem periodic : (open scoped Classical in
∀ N a : ℕ, 2 ≤ a → N ≤ 8*3^a →
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let n : ℕ := 3^a
let J := Finset.range n
let u := fun (S : Finset ℕ) (j : ℕ) =>
 let x := N/4+1+2*j
 (if j=0 then (5:ℤ) else 0) + (if x ∈ R then (if x ∈ S then (1:ℤ) else -1) else 0)
let C := fun (S : Finset ℕ) (b h : ℕ) =>
 ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J,
 if (x+(b-1)*y) % n = (h+b*z) % n then u S x*u S y*u S z else 0
let eq := fun (S T : Finset ℕ) (b : ℕ) =>
 ∀ h ∈ J, C S b h - C T b h = C S b ((h+n/3) % n) - C T b ((h+n/3) % n)
let col := fun x : ℕ => Finset.image (fun i => x + (2*n/3)*i) (Finset.range 3)
let A := (Finset.range N).filter fun x => col x ⊆ F ∧ 2 ≤ G (col x)
let rows := fun H : Finset ℕ => H.biUnion col
∀ A₁ A₂ : Finset ℕ, A₁ ⊆ A → A₂ ⊆ A → eq (rows A₁) (rows A₂) 2) := by
  classical
  intro N a ha hN I R F G n J u C eq col A rows A₁ A₂ hA₁ hA₂
  have hp : 0 < n := pow_pos (by decide : 0 < (3:ℕ)) a
  have hn : 3*(n/3) = n := by
    apply Nat.mul_div_cancel'
    exact dvd_pow_self 3 (show a ≠ 0 by omega)
  have bounds {x : ℕ} (hx : x ∈ A) (i : ℕ) (hi : i < 3) :
      x + 2*n/3*i ∈ I := by
    have he : x + 2*n/3*i ∈ col x :=
      mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
    have hf := (mem_filter.mp hx).2.1 he
    exact (mem_filter.mp (mem_filter.mp hf).1).1
  have step {H : Finset ℕ} (hH : H ⊆ A) {j : ℕ}
      (hj : N/4+1+2*j ∈ rows H) : N/4+1+2*((j+n/3) % n) ∈ rows H := by
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hj
    have hb := (mem_filter.mp (bounds (hH hx) 0 (by decide))).2.1
    simp only [mul_zero, add_zero] at hb
    exact mem_biUnion.mpr ⟨x,hx,columnStep hn hN hb
      (mem_filter.mp (bounds (hH hx) 2 (by decide))).2.2 h⟩
  have back {H : Finset ℕ} (hH : H ⊆ A) {j : ℕ} (hj : j < n) :
      N/4+1+2*j ∈ rows H ↔ N/4+1+2*((j+n/3) % n) ∈ rows H := by
    refine ⟨step hH, fun ht => ?_⟩
    have he := step hH (step hH ht)
    rw [Nat.mod_add_mod (j+n/3) n (n/3), Nat.mod_add_mod,
      show j+n/3+n/3+n/3 = j+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at he
    exact he
  have delta {H : Finset ℕ} (hH : H ⊆ A) (j : ℕ) :
      u (rows H) j - u ∅ j = if N/4+1+2*j ∈ rows H then 2 else 0 := by
    by_cases hj : N/4+1+2*j ∈ rows H
    · have hr : N/4+1+2*j ∈ R := by
        obtain ⟨x,hx,h⟩ := mem_biUnion.mp hj
        exact (mem_filter.mp ((mem_filter.mp (hH hx)).2.1 h)).1
      simp [u,hj,hr]
    · simp [u,hj]
  have hper : ∀ j ∈ range n, (u (rows A₁) - u (rows A₂)) j =
      (u (rows A₁) - u (rows A₂)) ((j+n/3) % n) := by
    intro j hj
    have hh (H : Finset ℕ) (hH : H ⊆ A) :
        u (rows H) j - u ∅ j = u (rows H) ((j+n/3) % n) - u ∅ ((j+n/3) % n) := by
      simp only [delta hH, back hH (mem_range.mp hj)]
    simp only [Pi.sub_apply]
    have h₁ := hh A₁ hA₁
    have h₂ := hh A₂ hA₂
    omega
  intro h _
  simpa only [C, J, show (2:ℕ)-1=1 by decide, one_mul, threeFold] using
    col_period hn hp hper h

end DC01

namespace DC01
open Finset

theorem geometry : (open scoped Classical in
∀ N a K D : ℕ, 1 ≤ K → 1024 ≤ N → Even N → 8 ∣ N → 2 ≤ a → 6*3^a ≤ N → N ≤ 8*3^a →
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
(2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X) →
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let n : ℕ := 3^a
let col := fun x : ℕ => Finset.image (fun i => x + (2*n/3)*i) (Finset.range 3)
let A := (Finset.range N).filter fun x => col x ⊆ F ∧ 2 ≤ G (col x)
1 ≤ D ∧ (↑A : Set ℕ).PairwiseDisjoint col ∧
  ∀ x ∈ A, (col x).card = 3 ∧ 2 ≤ G (col x) ∧ ∀ m ∈ col x, Good D m) := by
  classical
  intro N a K D _ hN _ _ ha _ htop X I R F hD G n col A
  have hn : 3*(2*n/3) = 2*n :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : a ≠ 0)) 2)
  have hs : 0 < 2*n/3 := by omega
  have hd : N/2 ≤ D^2 :=
    (Nat.le_mul_of_pos_left X (pow_pos (by decide : 0 < (2:ℕ)) (K-1))).trans hD.2.1
  have hlow : 2*D < N/2 := hD.1
  have bounds {x : ℕ} (hx : x ∈ A) (i : ℕ) (hi : i < 3) :
      x + 2*n/3*i ∈ I := by
    have he : x + 2*n/3*i ∈ col x :=
      mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
    have hf := (mem_filter.mp hx).2.1 he
    exact (mem_filter.mp (mem_filter.mp hf).1).1
  have window {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) : x < y + 2*n/3 := by
    have hb := (mem_filter.mp (bounds hy 0 (by decide))).2.1
    simp only [mul_zero, add_zero] at hb
    have he := (mem_filter.mp (bounds hx 2 (by decide))).2.2
    omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have : D = 0 := by omega
    rw [this, zero_pow (by decide : 2 ≠ 0)] at hd
    omega
  · intro x hx y hy hne
    apply disjoint_left.mpr
    intro m hmx hmy
    obtain ⟨i, -, hi⟩ := mem_image.mp hmx
    obtain ⟨j, -, hj⟩ := mem_image.mp hmy
    have hx' := window hx hy
    have hy' := window hy hx
    rcases lt_trichotomy i j with hij | rfl | hij
    · have he := Nat.mul_le_mul_left (2*n/3) (Nat.succ_le_of_lt hij)
      rw [Nat.mul_succ] at he
      omega
    · exact hne (Nat.add_right_cancel (hi.trans hj.symm))
    · have he := Nat.mul_le_mul_left (2*n/3) (Nat.succ_le_of_lt hij)
      rw [Nat.mul_succ] at he
      omega
  · intro x hx
    refine ⟨?_, (mem_filter.mp hx).2.2, ?_⟩
    · have hinj : Function.Injective (fun i : ℕ => x + 2*n/3*i) := by
        intro i j h
        exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel h)
      exact (card_image_of_injective _ hinj).trans (card_range 3)
    · intro m hm
      obtain ⟨hr, hsq⟩ := mem_filter.mp ((mem_filter.mp hx).2.1 hm)
      obtain ⟨hi, _, hcube⟩ := mem_filter.mp hr
      obtain ⟨_, hh, hb⟩ := mem_filter.mp hi
      exact ⟨by omega, by omega, by omega, by omega, hsq⟩

end DC01

namespace DC01
open Finset

namespace Extract

variable {E : ℕ → Finset ℕ} {B U V : Finset ℕ}

private lemma degree_total (hc : ∀ x ∈ B, (E x).card = 2) (hu : U ⊆ B) :
    ∑ p ∈ insert 0 (B.biUnion E), deg E U p = U.card * 2 := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ U, 2 := by
      apply sum_congr rfl
      intro x hx
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr, hc x (hu hx)]
      intro p hp
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨x, hu hx, hp⟩)
    _ = _ := by simp

private lemma start_pos (hc : ∀ x ∈ B, (E x).card = 2) (hu : U ⊆ B) (hv : V ⊆ B)
    (ht : V.card < U.card) (hb : ∀ p : ℕ, p ≠ 0 → deg E U p = deg E V p) :
    0 < deg E U 0 := by
  let W := insert 0 (B.biUnion E)
  have h0 : 0 ∈ W := mem_insert_self _ _
  have hh : ∑ p ∈ W.erase 0, deg E U p = ∑ p ∈ W.erase 0, deg E V p :=
    sum_congr rfl (fun p hp => hb p (mem_erase.mp hp).1)
  have hU := (sum_erase_add W (deg E U) h0).trans (degree_total hc hu)
  have hV := (sum_erase_add W (deg E V) h0).trans (degree_total hc hv)
  omega

private lemma degree_drop {x s w : ℕ} (hx : x ∈ U) (hs : s ≠ w)
    (he : E x = {s,w}) (p : ℕ) :
    deg E U p = deg E (U.erase x) p + (if p=s then 1 else 0) + (if p=w then 1 else 0) := by
  unfold deg
  rw [card_filter, card_filter, ← sum_erase_add U _ hx, he]
  by_cases h : p = s
  · simp [h, hs]
  · simp [h]

private lemma other_end {s : ℕ} {A : Finset ℕ} (hs : s ∈ A) (ha : A.card = 2) :
    ∃ w : ℕ, s ≠ w ∧ A = {s,w} := by
  obtain ⟨v,w,hvw,rfl⟩ := card_eq_two.mp ha
  rcases mem_insert.mp hs with rfl | h
  · exact ⟨w,hvw,rfl⟩
  · obtain rfl := mem_singleton.mp h
    exact ⟨v,hvw.symm,pair_comm _ _⟩

private structure Segment (E : ℕ → Finset ℕ) (s : ℕ) (A R : Finset ℕ) (n : ℕ) where
  v : ℕ → ℕ
  e : ℕ → ℕ
  start : v 0 = s
  finish : v n = 0
  inner : ∀ i, 0 < i → i < n → v i ≠ 0
  step : ∀ i, i < n → e i ∈ A ∧ e i ∉ R ∧ v i ≠ v (i+1) ∧ E (e i) = {v i,v (i+1)}
  inj : ∀ i, i < n → ∀ j, j < n → e i = e j → i = j

private def push {α : Type} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => f i

private lemma prepend {x s w n : ℕ} {U' V' : Finset ℕ}
    (hx : x ∈ U) (hxv : x ∉ V) (hs : s ≠ w) (hw : w ≠ 0)
    (he : E x = {s,w}) (hu' : U' ⊆ U.erase x) (hv' : V' ⊆ V)
    (P : Segment E w (V ∪ U.erase x) (V' ∪ U') n) :
    Nonempty (Segment E s (U ∪ V) (U' ∪ V') (n+1)) := by
  have hne : ∀ i, i < n → P.e i ≠ x := by
    intro i hi
    rcases mem_union.mp (P.step i hi).1 with h|h
    · exact fun h' => hxv (h' ▸ h)
    · exact (mem_erase.mp h).1
  refine ⟨⟨push s P.v, push x P.e, rfl, P.finish, ?_, ?_, ?_⟩⟩
  · intro i hi hn
    cases i with
    | zero => omega
    | succ j =>
      change P.v j ≠ 0
      by_cases h : j = 0
      · rwa [h,P.start]
      · exact P.inner j (by omega) (by omega)
  · intro i hi
    cases i with
    | zero =>
      simp only [push, P.start]
      exact ⟨mem_union_left _ hx, fun h => (mem_union.mp h).elim
        (fun h' => notMem_erase _ _ (hu' h')) (fun h' => hxv (hv' h')), hs, he⟩
    | succ j =>
      obtain ⟨hm,hn,hv,he'⟩ := P.step j (by omega)
      have hn' : P.e j ∉ U' ∪ V' := fun h => hn (mem_union.mpr (mem_union.mp h).symm)
      exact ⟨(mem_union.mp hm).elim (mem_union_right _)
        (fun h => mem_union_left _ (mem_erase.mp h).2), hn', hv, he'⟩
  · intro i hi j hj hij
    cases i <;> cases j
    · rfl
    · exact ((hne _ (Nat.lt_of_succ_lt_succ hj)) hij.symm).elim
    · exact ((hne _ (Nat.lt_of_succ_lt_succ hi)) hij).elim
    · exact congrArg Nat.succ (P.inj _ (Nat.lt_of_succ_lt_succ hi)
        _ (Nat.lt_of_succ_lt_succ hj) hij)

private lemma peel (hc : ∀ x ∈ B, (E x).card = 2) (fuel : ℕ) {s : ℕ}
    (hu : U ⊆ B) (hv : V ⊆ B) (hd : Disjoint U V)
    (hsize : U.card + V.card ≤ fuel) (hpos : 0 < deg E U s)
    (hb : ∀ p : ℕ, p ≠ 0 → deg E U p = deg E V p + if p=s then 1 else 0) :
    ∃ U' V' : Finset ℕ, ∃ n : ℕ, U' ⊆ U ∧ V' ⊆ V ∧
      U'.card + V'.card < U.card + V.card ∧
      U.card + V'.card = V.card + U'.card + n % 2 ∧
      (∀ p : ℕ, p ≠ 0 → deg E U' p = deg E V' p) ∧
      Nonempty (Segment E s (U ∪ V) (U' ∪ V') n) := by
  induction fuel generalizing U V s with
  | zero =>
    have hle : deg E U s ≤ U.card := card_filter_le _ _
    omega
  | succ fuel ih =>
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    obtain ⟨w,hsw,he⟩ := other_end hs (hc x (hu hx))
    have hxv := disjoint_left.mp hd hx
    have hcard : (U.erase x).card + 1 = U.card := card_erase_add_one hx
    have hb' : ∀ p : ℕ, p ≠ 0 → deg E V p = deg E (U.erase x) p + if p=w then 1 else 0 := by
      intro p hp
      have hh := hb p hp
      rw [degree_drop hx hsw he] at hh
      omega
    by_cases hw : w = 0
    · subst w
      refine ⟨U.erase x, V, 1, erase_subset _ _, Subset.rfl, by omega, by omega, ?_, ?_⟩
      · intro p hp
        simpa [hp] using (hb' p hp).symm
      · refine ⟨⟨push s (fun _ => 0), fun _ => x, rfl, rfl, ?_, ?_, ?_⟩⟩
        · intro i hi hi'; omega
        · intro i hi
          obtain rfl : i = 0 := by omega
          exact ⟨mem_union_left _ hx, fun h => (mem_union.mp h).elim (notMem_erase _ _) hxv,
            hsw, he⟩
        · intro i hi j hj _; omega
    · have hp : 0 < deg E V w := by rw [hb' _ hw, ite_eq_left rfl]; omega
      obtain ⟨V', U', n, hv', hu', hlt, heq, hdeg, ⟨P⟩⟩ :=
        ih hv ((erase_subset x U).trans hu) (hd.symm.mono_right (erase_subset _ _))
          (by omega) hp hb'
      refine ⟨U', V', n+1, hu'.trans (erase_subset _ _), hv', by omega, ?_,
        fun p hp' => (hdeg p hp').symm, prepend hx hxv hsw hw he hu' hv' P⟩
      omega

private lemma extend {R : Finset ℕ} {t : ℕ} (hr : R ⊆ B) (h : Paths R E t) :
    Paths B E t := by
  obtain ⟨l,v,e,hp,hi⟩ := h
  refine ⟨l,v,e,?_,hi⟩
  intro j hj
  obtain ⟨hs,hf,hn,he⟩ := hp j hj
  exact ⟨hs,hf,hn,fun i h' => ⟨hr (he i h').1, (he i h').2⟩⟩

private lemma join {R : Finset ℕ} {t n : ℕ}
    (hr : R ⊆ B) (h : Paths R E t) (P : Segment E 0 B R n) (ho : n % 2 = 1) :
    Paths B E (t+1) := by
  obtain ⟨l,v,e,hp,hi⟩ := h
  have hlen : 2*(n/2)+1 = n := by omega
  refine ⟨push (n/2) l, push P.v v, push P.e e, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero =>
      simp only [push, hlen]
      refine ⟨P.start, P.finish, ?_, fun i h' => ⟨(P.step i h').1, (P.step i h').2.2⟩⟩
      intro i hi'
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi'
      exact P.inner i h1 (by omega)
    | succ j =>
      obtain ⟨hs,hf,hn,he⟩ := hp j (by omega)
      exact ⟨hs,hf,hn,fun i h' => ⟨hr (he i h').1, (he i h').2⟩⟩
  · rintro ⟨j,i⟩ hj ⟨j',i'⟩ hj' h
    cases j <;> cases j' <;>
      simp only [Set.mem_ofPred_eq, push, hlen, Nat.succ_lt_succ_iff] at hj hj' h
    · exact Prod.ext rfl (P.inj i hj.2 i' hj'.2 h)
    · exact ((P.step i hj.2).2.1 (h.symm ▸ ((hp _ hj'.1).2.2.2 _ hj'.2).1)).elim
    · exact ((P.step i' hj'.2).2.1 (h ▸ ((hp _ hj.1).2.2.2 _ hj.2).1)).elim
    · rename_i j j'
      have heq : (j,i) = (j',i') := hi (x₁ := (j,i)) (x₂ := (j',i')) hj hj' h
      exact congrArg (fun z : ℕ × ℕ => (z.1+1,z.2)) heq

private lemma extract (hc : ∀ x ∈ B, (E x).card = 2) (fuel : ℕ) {t : ℕ}
    (hu : U ⊆ B) (hv : V ⊆ B) (hd : Disjoint U V) (hsize : U.card + V.card ≤ fuel)
    (heq : U.card = V.card + t) (hb : ∀ p : ℕ, p ≠ 0 → deg E U p = deg E V p) :
    Paths (U ∪ V) E t := by
  induction fuel generalizing U V t with
  | zero =>
    obtain rfl : t = 0 := by omega
    exact ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h.1 (Nat.not_lt_zero _)⟩
  | succ fuel ih =>
    by_cases ht : t = 0
    · subst t
      exact ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h.1 (Nat.not_lt_zero _)⟩
    have hp := start_pos hc hu hv (by omega) hb
    obtain ⟨U',V',n,hu',hv',hlt,hdiff,hb',⟨P⟩⟩ :=
      peel hc (fuel+1) hu hv hd hsize hp (fun p h => by simp [h,hb p h])
    have hs := union_subset_union hu' hv'
    have hrec := ih (t := t - n % 2) (hu'.trans hu) (hv'.trans hv) (hd.mono hu' hv')
      (by omega) (by omega) hb'
    by_cases h : n % 2 = 1
    · rw [show t = (t - n % 2)+1 by omega]
      exact join hs hrec P h
    · rw [show t - n % 2 = t by omega] at hrec
      exact extend hs hrec

end Extract

theorem forward {B : Finset ℕ} {E : ℕ → Finset ℕ} {t : ℕ}
    (hc : ∀ x ∈ B, (E x).card = 2) (h : Balance B E t) : Paths B E t := by
  obtain ⟨U,V,hu,hv,hd,heq,hb⟩ := h
  exact Extract.extend (union_subset hu hv)
    (Extract.extract hc (U.card + V.card) hu hv hd le_rfl heq hb)

end DC01

namespace DC01
open Finset

private def colorEdges (l : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (t b : ℕ) : Finset ℕ :=
  (range t).biUnion fun j => (range (l j + (1-b))).image fun i => e j (2*i + b)

private lemma colorBound {l i b : ℕ} (hb : b ≤ 1) (hi : i ∈ range (l + (1-b))) :
    2*i+b < 2*l+1 := by
  rw [mem_range] at hi
  omega

private lemma colorSum {l : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {t : ℕ}
    (hinj : Set.InjOn (fun z : ℕ × ℕ => e z.1 z.2) {z | z.1 < t ∧ z.2 < 2*l z.1+1})
    (f : ℕ → ℕ) (b : ℕ) (hb : b ≤ 1) :
    ∑ x ∈ colorEdges l e t b, f x =
      ∑ j ∈ range t, ∑ i ∈ range (l j + (1-b)), f (e j (2*i+b)) := by
  unfold colorEdges
  rw [sum_biUnion]
  · refine sum_congr rfl (fun j hj => sum_image ?_)
    intro i hi k hk he
    have h := hinj (x₁ := (j,2*i+b)) (x₂ := (j,2*k+b))
      ⟨mem_range.mp hj, colorBound hb hi⟩ ⟨mem_range.mp hj, colorBound hb hk⟩ he
    have h' : 2*i+b = 2*k+b := congrArg Prod.snd h
    omega
  · intro j hj q hq hjq
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,he⟩ := mem_image.mp hy
    have h := hinj (x₁ := (j,2*i+b)) (x₂ := (q,2*k+b))
      ⟨mem_range.mp hj, colorBound hb hi⟩ ⟨mem_range.mp hq, colorBound hb hk⟩ he.symm
    exact hjq (congrArg Prod.fst h)

private lemma pairWeight (p x y : ℕ) (hne : x ≠ y) :
    (if p ∈ ({x,y} : Finset ℕ) then 1 else 0 : ℕ) =
      (if p=x then 1 else 0) + (if p=y then 1 else 0) := by
  by_cases hx : p = x
  · subst p
    simp [hne]
  · simp [hx]

private lemma pathSum (f : ℕ → ℕ) (l : ℕ) (h₀ : f 0 = 0) (h₁ : f (2*l+1) = 0) :
    ∑ i ∈ range (l+1), (f (2*i) + f (2*i+1)) =
      ∑ i ∈ range l, (f (2*i+1) + f (2*i+1+1)) := by
  rw [sum_add_distrib, sum_add_distrib, sum_range_succ', sum_range_succ]
  simp only [mul_zero, h₀, h₁, add_zero, mul_add, mul_one]
  rw [add_comm]

theorem reverse_balance {B : Finset ℕ} {E : ℕ → Finset ℕ} {t : ℕ}
    (h : Paths B E t) : Balance B E t := by
  obtain ⟨l,v,e,hedge,hinj⟩ := h
  have hsub (b : ℕ) (hb : b ≤ 1) : colorEdges l e t b ⊆ B := by
    intro x hx
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    exact ((hedge j (mem_range.mp hj)).2.2.2 _ (colorBound hb hi)).1
  refine ⟨_,_,hsub 0 (by decide),hsub 1 le_rfl,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hy
    obtain ⟨k,hk,he⟩ := mem_image.mp hq'
    have h := hinj (x₁ := (j,2*i+0)) (x₂ := (q,2*k+1))
      ⟨mem_range.mp hj, colorBound (by decide) hi⟩
      ⟨mem_range.mp hq, colorBound le_rfl hk⟩ he.symm
    have h' : 2*i+0 = 2*k+1 := congrArg Prod.snd h
    omega
  · have h0 := colorSum hinj (fun _ => 1) 0 (by decide)
    have h1 := colorSum hinj (fun _ => 1) 1 le_rfl
    simp [sum_add_distrib] at h0 h1
    rw [h0,h1]
  · intro p hp
    let f := fun x => if p ∈ E x then (1:ℕ) else 0
    let g := fun j i => if p = v j i then (1:ℕ) else 0
    rw [deg, deg, card_filter, card_filter, colorSum hinj f 0 (by decide), colorSum hinj f 1 le_rfl]
    apply sum_congr rfl
    intro j hj
    obtain ⟨h0,h1,_,hE⟩ := hedge j (mem_range.mp hj)
    have hw (i : ℕ) (hi : i < 2*l j+1) : f (e j i) = g j i + g j (i+1) := by
      obtain ⟨_,hneq,hpair⟩ := hE i hi
      unfold f g
      rw [hpair, pairWeight _ _ _ hneq]
    refine (sum_congr rfl (fun i hi => hw _ (colorBound (by decide : 0 ≤ 1) hi))).trans ?_
    refine Eq.trans ?_ (sum_congr rfl (fun i hi => hw _ (colorBound (le_refl 1) hi))).symm
    simpa using pathSum (g j) (l j) (by simp [g,h0,hp]) (by simp [g,h1,hp])

end DC01

namespace DC01
open Finset

theorem abstract_balance {A B : Finset ℕ} {E : ℕ → Finset ℕ} {t : ℕ}
    {G : Finset ℕ → ℕ} {same : Finset ℕ → Finset ℕ → Prop}
    (hB : B ⊆ A) (hG : ∀ H ⊆ A, G H + (H ∩ B).card = H.card * 3)
    (hs : ∀ S ⊆ A, ∀ T ⊆ A, same S T ↔ S.card = T.card ∧
      ∀ d : ℕ, d ≠ 0 → deg E (S ∩ B) d = deg E (T ∩ B) d) :
    (∃ S T : Finset ℕ, S ⊆ A ∧ T ⊆ A ∧ Disjoint S T ∧ same S T ∧ G S = G T + t) ↔
      t ≤ (A \ B).card ∧ Balance B E t := by
  constructor
  · rintro ⟨S,T,hS,hT,hd,he,hg⟩
    obtain ⟨hcard,hdeg⟩ := (hs S hS T hT).mp he
    have hu := hG S hS
    have hv := hG T hT
    refine ⟨?_,T ∩ B,S ∩ B,inter_subset_right,inter_subset_right,
      hd.symm.mono inter_subset_left inter_subset_left,by omega,fun p hp => (hdeg p hp).symm⟩
    have hsub : S \ B ⊆ A \ B := by
      intro x hx
      obtain ⟨hxS,hxB⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hS hxS,hxB⟩
    have h₁ := card_le_card hsub
    have h₂ := card_sdiff_add_card_inter S B
    have h₃ := card_le_card (show T ∩ B ⊆ T from inter_subset_left)
    omega
  · rintro ⟨ht,U,V,hU,hV,hd,hc,he⟩
    obtain ⟨P,hP,hPc⟩ := exists_subset_card_eq ht
    have hPA : P ⊆ A := fun _ hx => (mem_sdiff.mp (hP hx)).1
    have hPB : Disjoint P B := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hP hx)).2
    have hS : P ∪ V ⊆ A := union_subset hPA (hV.trans hB)
    have hT := hU.trans hB
    have hi : (P ∪ V) ∩ B = V := by
      ext x
      constructor
      · intro hx
        obtain ⟨hpv,hb⟩ := mem_inter.mp hx
        exact (mem_union.mp hpv).resolve_left fun hp => disjoint_left.mp hPB hp hb
      · exact fun hx => mem_inter.mpr ⟨mem_union_right _ hx,hV hx⟩
    have hi' : U ∩ B = U := inter_eq_left.mpr hU
    have hcard : (P ∪ V).card = U.card := by
      rw [card_union_of_disjoint (hPB.mono_right hV), hPc, hc, add_comm]
    refine ⟨P ∪ V,U,hS,hT,disjoint_union_left.mpr ⟨hPB.mono_right hU,hd.symm⟩,
      (hs _ hS _ hT).mpr ⟨hcard,?_⟩,?_⟩
    · rw [hi,hi']
      exact fun p hp => (he p hp).symm
    · have h₁ := hG _ hS
      have h₂ := hG _ hT
      rw [hi] at h₁
      rw [hi'] at h₂
      omega

end DC01

namespace DC01
open Finset

def G (H : Finset ℕ) := (H.filter Nat.Prime).card

def B (A : Finset ℕ) (c : ℕ → Finset ℕ) := A.filter fun x => G (c x) ≠ 3

def E (D : ℕ) (c : ℕ → Finset ℕ) (x : ℕ) :=
  ((c x).filter fun m => ¬m.Prime).biUnion (ends D)

def readings (D : ℕ) (c : ℕ → Finset ℕ) (S T : Finset ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 D,
    ((S.biUnion c).filter fun x => d ∣ x).card = ((T.biUnion c).filter fun x => d ∣ x).card

structure Frame (D : ℕ) (A : Finset ℕ) (c : ℕ → Finset ℕ) : Prop where
  pos : 1 ≤ D
  pair : (↑A : Set ℕ).PairwiseDisjoint c
  valid : ∀ x ∈ A, (c x).card = 3 ∧ 2 ≤ G (c x) ∧ ∀ m ∈ c x, Good D m

end DC01

namespace DC01
open Finset
variable {D : ℕ} {A : Finset ℕ} {c : ℕ → Finset ℕ}

lemma Frame.expand (f : Frame D A c) (H : Finset ℕ) (hH : H ⊆ A)
    (p : ℕ → Prop) [DecidablePred p] :
    ((H.biUnion c).filter p).card = ∑ x ∈ H, ((c x).filter p).card := by
  rw [filter_biUnion]
  apply card_biUnion
  intro x hx y hy hne
  exact (f.pair (hH hx) (hH hy) hne).mono (filter_subset _ _) (filter_subset _ _)

lemma Frame.size (f : Frame D A c) (H : Finset ℕ) (hH : H ⊆ A) :
    (H.biUnion c).card = H.card * 3 := by
  rw [card_biUnion]
  · exact sum_const_nat (fun x hx => (f.valid x (hH hx)).1)
  · intro x hx y hy hne
    exact f.pair (hH hx) (hH hy) hne

lemma Frame.count (f : Frame D A c) (H : Finset ℕ) (hH : H ⊆ A) :
    G (H.biUnion c) + (H ∩ B A c).card = H.card * 3 := by
  have hi : H ∩ B A c = H.filter (fun x => G (c x) ≠ 3) := by
    ext x
    simp only [B, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hH h.1,h.2⟩⟩
  rw [G, f.expand H hH, hi, card_filter, ← sum_add_distrib]
  apply sum_const_nat
  intro x hx
  obtain ⟨hc,hg,_⟩ := f.valid x (hH hx)
  have le : G (c x) ≤ (c x).card := card_filter_le _ _
  change G (c x) + (if G (c x) ≠ 3 then 1 else 0) = 3
  split <;> omega

end DC01

namespace DC01
open Finset
variable {D : ℕ} {A : Finset ℕ} {c : ℕ → Finset ℕ}

lemma Frame.unique (f : Frame D A c) {x : ℕ} (hx : x ∈ B A c) :
    ∃ m ∈ c x, ¬m.Prime ∧ ((c x).filter fun j => ¬j.Prime) = {m} ∧ E D c x = ends D m := by
  obtain ⟨ha,hn⟩ := mem_filter.mp hx
  obtain ⟨hc,hg,-⟩ := f.valid x ha
  have hh := card_filter_add_card_filter_not (s := c x) Nat.Prime
  unfold G at hn hg
  have h1 : ((c x).filter fun j => ¬j.Prime).card = 1 := by omega
  obtain ⟨m,hm⟩ := card_eq_one.mp h1
  have hmem : m ∈ (c x).filter fun j => ¬j.Prime := by rw [hm]; exact mem_singleton_self _
  exact ⟨m, (mem_filter.mp hmem).1, (mem_filter.mp hmem).2, hm,
    by rw [E, hm, singleton_biUnion]⟩

lemma Frame.absent (f : Frame D A c) {x : ℕ} (ha : x ∈ A) (hx : x ∉ B A c) :
    ((c x).filter fun j => ¬j.Prime) = ∅ := by
  have hg : G (c x) = 3 := by
    by_contra hn
    exact hx (mem_filter.mpr ⟨ha, hn⟩)
  have hh := card_filter_add_card_filter_not (s := c x) Nat.Prime
  have hc := (f.valid x ha).1
  unfold G at hg
  exact card_eq_zero.mp (by omega)

lemma Frame.edge_card (f : Frame D A c) (x : ℕ) (hx : x ∈ B A c) :
    (E D c x).card = 2 := by
  obtain ⟨m,hm,hn,-,he⟩ := f.unique hx
  rw [he]
  exact ends_card ((f.valid x (mem_filter.mp hx).1).2.2 m hm) hn

end DC01

namespace DC01
open Finset
variable {D : ℕ} {A : Finset ℕ} {c : ℕ → Finset ℕ}

lemma Frame.paths_iff (f : Frame D A c) (t : ℕ) :
    Paths (B A c) (E D c) t ↔
    ∃ (l : ℕ → ℕ) (v e : ℕ → ℕ → ℕ),
      (∀ j < t, v j 0 = 0 ∧ v j (2*l j+1) = 0 ∧
        (∀ i ∈ Finset.Icc 1 (2*l j), v j i ≠ 0) ∧
        ∀ i < 2*l j+1, e j i ∈ A ∧ v j i ≠ v j (i+1) ∧
          ∃ m ∈ c (e j i), ¬m.Prime ∧ ends D m = {v j i, v j (i+1)}) ∧
      Set.InjOn (fun z : ℕ × ℕ => e z.1 z.2) {z | z.1 < t ∧ z.2 < 2*l z.1+1} := by
  constructor
  · rintro ⟨l,v,e,hp,hij⟩
    refine ⟨l,v,e,?_,hij⟩
    intro j hj
    obtain ⟨h0,h1,hn,he⟩ := hp j hj
    refine ⟨h0,h1,hn,?_⟩
    intro i hi
    obtain ⟨hx,hs,heq⟩ := he i hi
    obtain ⟨m,hm,hmp,-,hend⟩ := f.unique hx
    exact ⟨(mem_filter.mp hx).1, hs, m, hm, hmp, hend.symm.trans heq⟩
  · rintro ⟨l,v,e,hp,hij⟩
    refine ⟨l,v,e,?_,hij⟩
    intro j hj
    obtain ⟨h0,h1,hn,he⟩ := hp j hj
    refine ⟨h0,h1,hn,?_⟩
    intro i hi
    obtain ⟨ha,hs,m,hm,hmp,heq⟩ := he i hi
    have hmem : m ∈ (c (e j i)).filter fun u => ¬u.Prime := mem_filter.mpr ⟨hm,hmp⟩
    have hx : e j i ∈ B A c := by
      by_contra h
      rw [f.absent ha h] at hmem
      exact notMem_empty _ hmem
    obtain ⟨m',-,-,hsing,hend⟩ := f.unique hx
    rw [hsing] at hmem
    obtain rfl := mem_singleton.mp hmem
    exact ⟨hx,hs,hend.trans heq⟩

end DC01

namespace DC01
open Finset

variable {D : ℕ} {A : Finset ℕ} {c : ℕ → Finset ℕ}

private lemma Frame.frequency (f : Frame D A c) {H : Finset ℕ} (hH : H ⊆ A)
    {d : ℕ} (h₀ : 2 ≤ d) (h₁ : d ≤ D) :
    ((H.biUnion c).filter fun m => d ∣ m).card = deg (E D c) (H ∩ B A c) d := by
  rw [f.expand H hH, deg, ← filter_mem_eq_inter, filter_filter, card_filter]
  apply sum_congr rfl
  intro x hx
  have hs : ((c x).filter fun m => d ∣ m) =
      ((c x).filter fun m => ¬m.Prime).filter (fun m => d ∈ ends D m) := by
    ext m
    simp only [mem_filter]
    by_cases hm : m ∈ c x
    · simp only [hm, true_and]
      exact ends_dvd ((f.valid x (hH hx)).2.2 m hm) h₀ h₁
    · simp [hm]
  rw [hs]
  by_cases hb : x ∈ B A c
  · obtain ⟨m, -, -, hm, he⟩ := f.unique hb
    rw [hm,he,card_filter,sum_singleton]
    simp [hb]
  · rw [f.absent (hH hx) hb]
    simp [hb]

private lemma Frame.outside (f : Frame D A c) (H : Finset ℕ) {d : ℕ}
    (hd : d ≠ 0) (h : ¬(2 ≤ d ∧ d ≤ D)) :
    deg (E D c) (H ∩ B A c) d = 0 := by
  apply card_filter_eq_zero_iff.mpr
  intro x hx he
  have hb := (mem_inter.mp hx).2
  obtain ⟨m, hm, hn, -, hs⟩ := f.unique hb
  rw [hs] at he
  exact h (ends_range ((f.valid x (mem_filter.mp hb).1).2.2 m hm) hn he hd)

lemma Frame.read_eq (f : Frame D A c) (S : Finset ℕ) (hS : S ⊆ A)
    (T : Finset ℕ) (hT : T ⊆ A) :
    readings D c S T ↔ S.card = T.card ∧
      ∀ d : ℕ, d ≠ 0 → deg (E D c) (S ∩ B A c) d = deg (E D c) (T ∩ B A c) d := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h' := h 1 (mem_Icc.mpr ⟨le_rfl,f.pos⟩)
      simp only [one_dvd,filter_true,f.size S hS,f.size T hT] at h'
      omega
    · intro d hd
      by_cases he : 2 ≤ d ∧ d ≤ D
      · rw [← f.frequency hS he.1 he.2, ← f.frequency hT he.1 he.2]
        exact h d (mem_Icc.mpr ⟨by omega,he.2⟩)
      · rw [f.outside S hd he, f.outside T hd he]
  · rintro ⟨hc,he⟩ d hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    by_cases h : d = 1
    · simp only [h,one_dvd,filter_true,f.size S hS,f.size T hT,hc]
    · rw [f.frequency hS (by omega) h₂, f.frequency hT (by omega) h₂]
      exact he d (by omega)

end DC01

theorem Conjectures.TriangleLogSaving.Dc01 : (open scoped Classical in
∀ N a K D : ℕ, 1 ≤ K → 1024 ≤ N → Even N → 8 ∣ N → 2 ≤ a → 6*3^a ≤ N → N ≤ 8*3^a →
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
(2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X) →
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
let n : ℕ := 3^a
let J := Finset.range n
let u := fun (S : Finset ℕ) (j : ℕ) =>
 let x := N/4+1+2*j
 (if j=0 then (5:ℤ) else 0) + (if x ∈ R then (if x ∈ S then (1:ℤ) else -1) else 0)
let C := fun (S : Finset ℕ) (b h : ℕ) =>
 ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J,
 if (x+(b-1)*y) % n = (h+b*z) % n then u S x*u S y*u S z else 0
let eq := fun (S T : Finset ℕ) (b : ℕ) =>
 ∀ h ∈ J, C S b h - C T b h = C S b ((h+n/3) % n) - C T b ((h+n/3) % n)
let col := fun x : ℕ => Finset.image (fun i => x + (2*n/3)*i) (Finset.range 3)
let A := (Finset.range N).filter fun x => col x ⊆ F ∧ 2 ≤ G (col x)
let rows := fun H : Finset ℕ => H.biUnion col
let ends := fun m : ℕ => ({m.minFac, if m/m.minFac ≤ D then m/m.minFac else 0} : Finset ℕ)
∀ t : ℕ, 0 < t →
(∃ A₁ A₂ : Finset ℕ, A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧
 let S := rows A₁
 let T := rows A₂
 same S T ∧ eq S T 2 ∧ G S = G T + t) ↔
t ≤ (A.filter fun x => G (col x) = 3).card ∧
∃ (l : ℕ → ℕ) (v e : ℕ → ℕ → ℕ),
 (∀ j < t, v j 0 = 0 ∧ v j (2*l j+1) = 0 ∧
  (∀ i ∈ Finset.Icc 1 (2*l j), v j i ≠ 0) ∧
  ∀ i < 2*l j+1, e j i ∈ A ∧ v j i ≠ v j (i+1) ∧
    ∃ m ∈ col (e j i), ¬m.Prime ∧ ends m = {v j i, v j (i+1)}) ∧
 Set.InjOn (fun z : ℕ × ℕ => e z.1 z.2) {z | z.1 < t ∧ z.2 < 2*l z.1+1}) := by
  classical
  intro N a K D hK hN hEven hDvd ha hLo hHi X I R F hD G same n J u C eq col A rows ends t
  obtain ⟨h₁,h₂,h₃⟩ := DC01.geometry N a K D hK hN hEven hDvd ha hLo hHi hD
  have f : DC01.Frame D A col := ⟨h₁,h₂,h₃⟩
  have hb : DC01.B A col ⊆ A := Finset.filter_subset _ _
  have hfree : A \ DC01.B A col = A.filter fun x => G (col x) = 3 := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨ha,by
        by_contra h
        exact hn (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
    · intro hx
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨ha,fun hb' => (Finset.mem_filter.mp hb').2 he⟩
  have hbalance := DC01.abstract_balance
    (E := DC01.E D col) (t := t) (G := fun S => G (rows S))
    (same := DC01.readings D col) hb f.count f.read_eq
  rw [hfree] at hbalance
  constructor
  · intro hc
    obtain ⟨S,T,hS,hT,hd,hs,-,hg⟩ : ∃ S T : Finset ℕ, S ⊆ A ∧ T ⊆ A ∧ Disjoint S T ∧
        same (rows S) (rows T) ∧ eq (rows S) (rows T) 2 ∧ G (rows S) = G (rows T) + t := by
      by_cases ht : 0 < t
      · exact hc ht
      · have ht' : t = 0 := by omega
        refine ⟨∅,∅,Finset.empty_subset _,Finset.empty_subset _,by simp,
          fun _ _ => rfl, ?_, by simp only [ht',add_zero]⟩
        intro h _
        simp only [sub_self]
    obtain ⟨hn,hb'⟩ := hbalance.mp ⟨S,T,hS,hT,hd,hs,hg⟩
    exact ⟨hn,(f.paths_iff t).mp (DC01.forward f.edge_card hb')⟩
  · rintro ⟨hn,hp⟩ _
    obtain ⟨S,T,hS,hT,hd,hs,hg⟩ := hbalance.mpr
      ⟨hn,DC01.reverse_balance ((f.paths_iff t).mpr hp)⟩
    exact ⟨S,T,hS,hT,hd,hs,DC01.periodic N a ha hHi S T hS hT,hg⟩
