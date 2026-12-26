import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Ledger

namespace Orchard
open Finset

def mono (S U : Finset ℕ) := S ⊆ U ∨ Disjoint S U
def maj (A B C : Finset ℕ) := A ∩ B ∪ A ∩ C ∪ B ∩ C
def hit (A B C : Finset ℕ) (k : ℕ) :=
  ∃ x ∈ D, (x ∈ A ↔ k.testBit 0 = true) ∧ (x ∈ B ↔ k.testBit 1 = true) ∧ (x ∈ C ↔ k.testBit 2 = true)

namespace Tilt
variable {A B C X U : Finset ℕ} {i j k l x y z t : ℕ}

def tag (A B C : Finset ℕ) (k x : ℕ) :=
  x ∈ D ∧ (x ∈ A ↔ k.testBit 0 = true) ∧ (x ∈ B ↔ k.testBit 1 = true) ∧ (x ∈ C ↔ k.testBit 2 = true)
def takeAt (A B C X : Finset ℕ) (k : ℕ) := ∃ x ∈ X, tag A B C k x
theorem code (A B C : Finset ℕ) (hx : x ∈ D) : ∃ i < 8, tag A B C i x := by
  refine ⟨(if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) + (if x ∈ C then 4 else 0), ?_⟩
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;>
    simp [tag, hx, a, b, c] <;> decide

theorem plus (A : Finset ℕ) (u v : ℕ → ℝ) : lin A (u + v) = lin A u + lin A v := by
  unfold lin
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by simp only [Pi.add_apply]; split <;> ring

theorem mul (A : Finset ℕ) (a : ℝ) (u : ℕ → ℝ) : lin A (a • u) = a * lin A u := by
  unfold lin
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; split <;> ring

def fit (A B C : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x, 0 ≤ w x) ∧ lin A w = 0 ∧ lin B w = 0 ∧ lin C w = 0
noncomputable def p (x i : ℕ) : ℝ := if i = x then 1 else 0
theorem pval (A : Finset ℕ) (hx : x ∈ D) : lin A (p x) = if x ∈ A then -1 else 1 := by
  unfold lin
  rw [sum_eq_single_of_mem x hx]
  · simp [p]
  · intro y _ h; simp [p, h]
theorem nn (x i : ℕ) : 0 ≤ p x i := by unfold p; split <;> norm_num

def s (a j : ℕ) : ℤ := if a.testBit j then -1 else 1
def square (a b c d : ℕ) : Bool :=
  [0,1,2].all fun j => s a j + s b j + s c j + s d j == 0

theorem val (h : tag A B C i x) :
    lin A (p x) = ↑(s i 0) ∧ lin B (p x) = ↑(s i 1) ∧ lin C (p x) = ↑(s i 2) := by
  simp only [pval _ h.1, h.2.1, h.2.2.1, h.2.2.2, s]
  split_ifs <;> norm_num

theorem four (a : tag A B C i x) (b : tag A B C j y)
    (c : tag A B C k z) (d : tag A B C l t) (e : square i j k l) :
    fit A B C (p x + p y + p z + p t) := by
  simp [square] at e
  refine ⟨fun r => add_nonneg (add_nonneg (add_nonneg (nn x r) (nn y r)) (nn z r)) (nn t r), ?_⟩
  simp only [plus, (val a).1, (val a).2.1, (val a).2.2, (val b).1, (val b).2.1, (val b).2.2,
    (val c).1, (val c).2.1, (val c).2.2, (val d).1, (val d).2.1, (val d).2.2]
  exact_mod_cast e

theorem addAt (a : tag A B C i x) (b : hit A B C j) (c : hit A B C k) (d : hit A B C l)
    (e : square i j k l) : ∃ w, fit A B C w ∧ 0 < w x := by
  obtain ⟨y, hy⟩ := b
  obtain ⟨z, hz⟩ := c
  obtain ⟨t, ht⟩ := d
  exact ⟨_, four a (y := y) (z := z) (t := t) hy hz ht e, add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (show 0 < p x x by simp [p]) (nn y x)) (nn z x)) (nn t x)⟩

theorem base (h1 : hit A B C 1) (h2 : hit A B C 2) (h4 : hit A B C 4) (h7 : hit A B C 7) :
    ∃ w, fit A B C w ∧ ∀ x ∈ D, 0 < w x := by
  have point : ∀ x ∈ D, ∃ w, fit A B C w ∧ 0 < w x := by
    intro x hx
    obtain ⟨i, hi, a⟩ := code A B C hx
    have b : hit A B C i := ⟨x, a⟩
    interval_cases i
    · exact addAt a h7 b h7 (by decide)
    · exact addAt a h2 h4 h7 (by decide)
    · exact addAt a h1 h4 h7 (by decide)
    · exact addAt a h4 b h4 (by decide)
    · exact addAt a h1 h2 h7 (by decide)
    · exact addAt a h2 b h2 (by decide)
    · exact addAt a h1 b h1 (by decide)
    · exact addAt a h1 h2 h4 (by decide)
  suffices ∀ S : Finset ℕ, S ⊆ D → ∃ w, fit A B C w ∧ ∀ x ∈ S, 0 < w x from this D Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp [fit, lin]⟩
  | @insert x S _ ih =>
    intro hs
    obtain ⟨v, fv, hv⟩ := point x (hs (mem_insert_self x S))
    obtain ⟨w, fw, hw⟩ := ih ((subset_insert _ _).trans hs)
    refine ⟨v+w, ⟨fun i => add_nonneg (fv.1 i) (fw.1 i), ?_⟩, ?_⟩
    · simp [plus, fv.2.1, fv.2.2.1, fv.2.2.2, fw.2.1, fw.2.2.1, fw.2.2.2]
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact add_pos_of_pos_of_nonneg hv (fw.1 _)
      · exact add_pos_of_nonneg_of_pos (fv.1 i) (hw i h)

def bias (A B C X : Finset ℕ) := ∃ w, fit A B C w ∧ lin X w < 0
theorem tilt (a : takeAt A B C X i) (b : takeAt A B C X j) (c : takeAt A B C X k)
    (d : hit A B C l) (e : square i j k l) : bias A B C X := by
  obtain ⟨x, ax, hx⟩ := a
  obtain ⟨y, ay, hy⟩ := b
  obtain ⟨z, az, hz⟩ := c
  obtain ⟨t, ht⟩ := d
  refine ⟨_, four hx hy hz (t := t) ht e, ?_⟩
  simp only [plus, pval X hx.1, pval X hy.1, pval X hz.1, pval X ht.1,
    ite_eq_left ax, ite_eq_left ay, ite_eq_left az]
  split <;> norm_num

theorem options (p q : ℕ → Prop)
    (a : p 1 ∨ p 3 ∨ p 5 ∨ p 7) (a' : p 0 ∨ p 2 ∨ p 4 ∨ p 6)
    (b : p 2 ∨ p 3 ∨ p 6 ∨ p 7) (b' : p 0 ∨ p 1 ∨ p 4 ∨ p 5)
    (c : p 4 ∨ p 5 ∨ p 6 ∨ p 7) (c' : p 0 ∨ p 1 ∨ p 2 ∨ p 3)
    (d : q 3 ∨ p 1 ∨ p 2 ∨ p 7) (e : q 5 ∨ p 1 ∨ p 4 ∨ p 7)
    (f : q 6 ∨ p 2 ∨ p 4 ∨ p 7) :
    p 0 ∧ p 7 ∨ p 1 ∧ p 6 ∨ p 2 ∧ p 5 ∨ p 3 ∧ p 4 ∨
    p 1 ∧ p 2 ∧ p 4 ∨ p 1 ∧ p 2 ∧ p 7 ∨ p 1 ∧ p 4 ∧ p 7 ∨ p 2 ∧ p 4 ∧ p 7 ∨
    p 3 ∧ p 5 ∧ p 6 ∨ p 0 ∧ p 5 ∧ p 6 ∧ q 3 ∨ p 0 ∧ p 3 ∧ p 6 ∧ q 5 ∨
    p 0 ∧ p 3 ∧ p 5 ∧ q 6 := by
  grind (splits := 30)

theorem side (xs : X ⊆ D) (na : ¬ X ⊆ A) (nb : ¬ X ⊆ B) (nc : ¬ X ⊆ C)
    (a : ¬ Disjoint A X) (b : ¬ Disjoint B X) (c : ¬ Disjoint C X)
    (d : ¬ hit A B C 3 → ¬ Disjoint (maj A B (D \ C)) X)
    (e : ¬ hit A B C 5 → ¬ Disjoint (maj A (D \ B) C) X)
    (f : ¬ hit A B C 6 → ¬ Disjoint (maj (D \ A) B C) X)
    (h0 : hit A B C 0) (h1 : hit A B C 1) (h2 : hit A B C 2)
    (h4 : hit A B C 4) (h7 : hit A B C 7) : bias A B C X := by
  let p := takeAt A B C X
  let q := hit A B C
  have get {x} (hx : x ∈ X) :
      (x ∈ A → p 1 ∨ p 3 ∨ p 5 ∨ p 7) ∧ (x ∉ A → p 0 ∨ p 2 ∨ p 4 ∨ p 6) ∧
      (x ∈ B → p 2 ∨ p 3 ∨ p 6 ∨ p 7) ∧ (x ∉ B → p 0 ∨ p 1 ∨ p 4 ∨ p 5) ∧
      (x ∈ C → p 4 ∨ p 5 ∨ p 6 ∨ p 7) ∧ (x ∉ C → p 0 ∨ p 1 ∨ p 2 ∨ p 3) ∧
      (x ∈ maj A B (D \ C) → q 3 ∨ p 1 ∨ p 2 ∨ p 7) ∧
      (x ∈ maj A (D \ B) C → q 5 ∨ p 1 ∨ p 4 ∨ p 7) ∧
      (x ∈ maj (D \ A) B C → q 6 ∨ p 2 ∨ p 4 ∨ p 7) := by
    obtain ⟨i, hi, h⟩ := code A B C (xs hx)
    have w : p i := ⟨x,hx,h⟩
    have v : q i := ⟨x,h⟩
    interval_cases i <;> simp [maj, w, v, h.1, h.2.1, h.2.2.1, h.2.2.2, Nat.testBit]
  obtain ⟨_,ha,xa⟩ := not_disjoint_iff.mp a
  obtain ⟨_,ya,ka⟩ := not_subset.mp na
  obtain ⟨_,hb,xb⟩ := not_disjoint_iff.mp b
  obtain ⟨_,yb,kb⟩ := not_subset.mp nb
  obtain ⟨_,hc,xc⟩ := not_disjoint_iff.mp c
  obtain ⟨_,yc,kc⟩ := not_subset.mp nc
  have h := options p q ((get xa).1 ha) ((get ya).2.1 ka) ((get xb).2.2.1 hb)
    ((get yb).2.2.2.1 kb) ((get xc).2.2.2.2.1 hc) ((get yc).2.2.2.2.2.1 kc)
  have o3 : q 3 ∨ p 1 ∨ p 2 ∨ p 7 := by
    by_cases g : q 3
    · exact .inl g
    obtain ⟨_,h,hx⟩ := not_disjoint_iff.mp (d g)
    exact (get hx).2.2.2.2.2.2.1 h
  have o5 : q 5 ∨ p 1 ∨ p 4 ∨ p 7 := by
    by_cases g : q 5
    · exact .inl g
    obtain ⟨_,h,hx⟩ := not_disjoint_iff.mp (e g)
    exact (get hx).2.2.2.2.2.2.2.1 h
  have o6 : q 6 ∨ p 2 ∨ p 4 ∨ p 7 := by
    by_cases g : q 6
    · exact .inl g
    obtain ⟨_,h,hx⟩ := not_disjoint_iff.mp (f g)
    exact (get hx).2.2.2.2.2.2.2.2 h
  rcases h o3 o5 o6 with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|
    ⟨u,v,w⟩|⟨u,v,w,t⟩|⟨u,v,w,t⟩|⟨u,v,w,t⟩
  · exact tilt u v u h7 (by decide)
  · exact tilt u v v h1 (by decide)
  · exact tilt u v v h2 (by decide)
  · exact tilt u v u h4 (by decide)
  · exact tilt u v w h7 (by decide)
  · exact tilt u v w h4 (by decide)
  · exact tilt u v w h2 (by decide)
  · exact tilt u v w h1 (by decide)
  · exact tilt u v w h0 (by decide)
  all_goals exact tilt u v w t (by decide)

theorem positive {w v : ℕ → ℝ} {a : ℝ} (hp : ∀ i ∈ D, 0 < w i)
    (hn : ∀ i, 0 ≤ v i) (ha : 0 ≤ a) : ∀ i ∈ D, 0 < (w + a • v) i := by
  intro i hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (hp i hi) (mul_nonneg ha (hn i))

set_option maxRecDepth 4096 in
theorem join (basis : ∃ w, fit A B C w ∧ ∀ x ∈ D, 0 < w x)
    (inU : bias A B C U) (outU : bias A B C (D \ U)) :
    ∃ m, (∀ i ∈ D, 0 < m i) ∧ lin U m = 0 ∧ lin A m = 0 ∧ lin B m = 0 ∧ lin C m = 0 := by
  obtain ⟨w, fw, pos⟩ := basis
  have aux : ∃ v, fit A B C v ∧ ∃ a : ℝ, 0 ≤ a ∧ a * lin U v = -lin U w := by
    rcases le_total 0 (lin U w) with h|h
    · obtain ⟨v,fv,nv⟩ := inU
      exact ⟨v, fv, -lin U w / lin U v, div_nonneg_of_nonpos (neg_nonpos.mpr h) nv.le,
        div_mul_cancel₀ _ nv.ne⟩
    · obtain ⟨v,fv,nv⟩ := outU
      have hv : lin (D \ U) v = -lin U v := by
        unfold lin
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i hi => by by_cases a : i ∈ U <;> simp [hi,a]
      rw [hv, neg_lt_zero] at nv
      exact ⟨v, fv, -lin U w / lin U v, div_nonneg (neg_nonneg.mpr h) nv.le,
        div_mul_cancel₀ _ nv.ne'⟩
  obtain ⟨v, fv, a, av, nv⟩ := aux
  refine ⟨w + a • v, positive pos fv.1 av, ?_⟩
  simp [plus, mul, nv, fv.2.1, fv.2.2.1, fv.2.2.2,
    fw.2.1, fw.2.2.1, fw.2.2.2]

theorem other (hu : U.card ≤ 85) (ha : A.card ≤ 85) : ¬ D \ U ⊆ A := by
  intro h
  have sub : D ⊆ U ∪ A := by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun n => h (mem_sdiff.mpr ⟨hx,n⟩))
  have d := (card_le_card sub).trans (card_union_le _ _)
  rw [show D.card = 171 from card_range _] at d
  omega

theorem avoid (hs : A ⊆ D) (h : ¬ mono A U) : ¬ Disjoint A (D \ U) := by
  intro hd
  apply h
  left
  intro x hx
  by_contra n
  exact disjoint_left.mp hd hx (mem_sdiff.mpr ⟨hs hx,n⟩)

theorem sub (ha : A ⊆ D) (hb : B ⊆ D) : maj A B C ⊆ D := by
  intro x hx
  simp only [maj, mem_union, mem_inter] at hx
  rcases hx with (h|h)|h
  · exact ha h.1
  · exact ha h.1
  · exact hb h.1

end Tilt

open Orchard.Tilt in
theorem tri_mono {U A B C : Finset ℕ} (hu : U ∈ wide)
    (ha : A ∈ Orchard.B) (hb : B ∈ Orchard.B) (hc : C ∈ Orchard.B)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (ua : ¬ U ⊆ A) (ub : ¬ U ⊆ B) (uc : ¬ U ⊆ C)
    (sa : A.card ≤ 85) (sb : B.card ≤ 85) (sc : C.card ≤ 85)
    (h0 : hit A B C 0) (h1 : hit A B C 1) (h2 : hit A B C 2)
    (h4 : hit A B C 4) (h7 : hit A B C 7) :
    mono A U ∨ mono B U ∨ mono C U ∨
    (¬ hit A B C 3 ∧ mono (maj A B (D \ C)) U) ∨
    (¬ hit A B C 5 ∧ mono (maj A (D \ B) C) U) ∨
    (¬ hit A B C 6 ∧ mono (maj (D \ A) B C) U) := by
  classical
  by_contra! h
  obtain ⟨a,b,c,d,e,f⟩ := h
  have rows : ∀ V ∈ Orchard.B, V ⊆ D := by
    intro V hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact row_sub i
  obtain ⟨hs,_,sz,miss,ban⟩ := mem_filter.mp (mem_filter.mp hu).1
  have iu := side (mem_powerset.mp hs) ua ub uc
    (fun z => a (.inr z)) (fun z => b (.inr z)) (fun z => c (.inr z))
    (fun t z => d t (.inr z)) (fun t z => e t (.inr z)) (fun t z => f t (.inr z))
    h0 h1 h2 h4 h7
  have ou := side sdiff_subset (other sz sa) (other sz sb) (other sz sc)
    (avoid (rows A ha) a) (avoid (rows B hb) b) (avoid (rows C hc) c)
    (fun t => avoid (sub (rows A ha) (rows B hb)) (d t))
    (fun t => avoid (sub (rows A ha) sdiff_subset) (e t))
    (fun t => avoid (sub sdiff_subset (rows B hb)) (f t))
    h0 h1 h2 h4 h7
  obtain ⟨m,hm,mU,mA,mB,mC⟩ := Orchard.Tilt.join (base h1 h2 h4 h7) iu ou
  apply ban
  refine ⟨{U,A,B,C}, mem_powersetCard.mpr ⟨?_,?_⟩, m, hm, ?_⟩
  · intro V hV
    simp at hV
    rcases hV with rfl|rfl|rfl|rfl <;> simp [ha,hb,hc]
  · have n : ∀ V ∈ Orchard.B, U ≠ V := fun _ h e => miss (e.symm ▸ h)
    simp [n A ha,n B hb,n C hc,hab,hac,hbc]
  · intro V hV
    simp at hV
    rcases hV with rfl|rfl|rfl|rfl <;> assumption

end Orchard
