import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Conjectures.Goldbach.PrimitivePairGrowthLaws.PartA

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s t : Finset ι} {p : ι → ℤ × H}

def Isolated (p : ι → ℤ × H) (s t : Finset ι) :=
  ∀ I ⊆ s, ∀ J ⊆ t, (∑ i ∈ I, p i) = (∑ j ∈ J, p j) → (∑ i ∈ I, p i) = 0

theorem Isolated.flip (e : Isolated p s t) : Isolated p t s :=
  fun I hi J hj eq => eq.trans (e J hj I hi eq.symm)

theorem Isolated.joint (e : Isolated p s t) {v w r u : ι × ι} {z z' : ℤ × H}
    (a : Detect p s v w (z-z')) (b : Detect p t r u (z-z')) :
    v = w ∧ r = u ∧ z = z' := by
  obtain ⟨⟨I,h,f⟩,k⟩ := a
  obtain ⟨⟨J,l,g⟩,m⟩ := b
  have z0 := f.symm.trans (e I h J l (f.trans g.symm))
  exact ⟨k z0,m z0,sub_eq_zero.mp z0⟩

variable [Fintype H]

def box (H : Type*) [Fintype H] (n : ℤ) := Ico 0 n ×ˢ (univ : Finset H)

omit [AddCommGroup H] in
theorem box_mem {z : ℤ × H} {n : ℤ} : z ∈ box H n ↔ 0 ≤ z.1 ∧ z.1 < n := by
  simp [box]

theorem box_card (H : Type*) [Fintype H] {n : ℤ} (h : 0 ≤ n) :
    ((box H n).card : ℤ) = n*Fintype.card H := by
  simp [box,Int.card_Ico,h]

theorem box_hit (L : Layout p s) (v : ℤ × H) : residue L.base v ∈ box H L.total :=
  mem_product.mpr ⟨residue_range _ _ L.positive,mem_univ _⟩

omit [AddCommGroup H] in
theorem count_boxes {α β : Type*} (K : Finset α) (u : α → ℤ) (T : Finset β)
    (f : α → ℤ × H → β) (h : ∀ a ∈ K, 0 ≤ u a)
    (inside : ∀ a ∈ K, ∀ z ∈ box H (u a), f a z ∈ T)
    (unique : ∀ a ∈ K, ∀ b ∈ K, ∀ z ∈ box H (u a), ∀ w ∈ box H (u b),
      w.1 ≤ z.1 → f a z = f b w → a = b ∧ z = w) :
    (∑ a ∈ K, u a) * Fintype.card H ≤ (T.card : ℤ) := by
  let F := fun a => box H (u a)
  have inj : (K.sigma F).card ≤ T.card := by
    apply card_le_card_of_injOn (fun x => f x.1 x.2)
    · intro x hx
      exact inside _ (mem_sigma.mp hx).1 _ (mem_sigma.mp hx).2
    rintro ⟨a,z⟩ ha ⟨b,w⟩ hb eq
    obtain ⟨aa,az⟩ := mem_sigma.mp ha
    obtain ⟨bb,bw⟩ := mem_sigma.mp hb
    have d : a = b ∧ z = w := by
      rcases le_total w.1 z.1 with le|le
      · exact unique _ aa _ bb _ az _ bw le eq
      · obtain ⟨l,r⟩ := unique _ bb _ aa _ bw _ az le eq.symm
        exact ⟨l.symm,r.symm⟩
    obtain ⟨rfl,rfl⟩ := d
    rfl
  rw [card_sigma] at inj
  apply le_trans _ (Int.ofNat_le.mpr inj)
  rw [sum_mul,Nat.cast_sum]
  exact sum_le_sum fun i hi => (box_card H (h i hi)).ge

def shorter (p : ι → ℤ × H) (x : (ι × ι) × (ι × ι)) :=
  min (span p x.1) (span p x.2)

theorem coupled_count (L : Layout p s) (R : Layout p t) (sep : Isolated p s t) :
    (∑ x ∈ L.pairs ×ˢ R.pairs, shorter p x) ≤
      (Fintype.card H : ℤ) * L.total * R.total := by
  let f := fun (x : (ι × ι) × (ι × ι)) (z : ℤ × H) =>
    (residue L.base (L.spot x.1 + z),residue R.base (R.spot x.2 + z))
  have size : 0 < (Fintype.card H : ℤ) := by
    have : 0 < Fintype.card H := Fintype.card_pos
    omega
  apply le_of_mul_le_mul_right _ size
  refine (count_boxes (L.pairs ×ˢ R.pairs) (shorter p)
    (box H L.total ×ˢ box H R.total) f ?_ ?_ ?_).trans ?_
  · intro x hx
    exact le_min (L.span_pos (mem_product.mp hx).1).le (R.span_pos (mem_product.mp hx).2).le
  · intro x _ z _
    exact mem_product.mpr ⟨box_hit L _,box_hit R _⟩
  · intro x hx y hy z hz w hw le eq
    obtain ⟨a,b⟩ := mem_product.mp hx
    obtain ⟨c,d⟩ := mem_product.mp hy
    obtain ⟨_,z1⟩ := box_mem.mp hz
    obtain ⟨w0,_⟩ := box_mem.mp hw
    have low : 0 ≤ (z-w).1 := sub_nonneg.mpr le
    have high : (z-w).1 < shorter p x := lt_of_le_of_lt (sub_le_self _ w0) z1
    obtain ⟨l,r,e⟩ := sep.joint
      (Layout.detect a c (congrArg Prod.fst eq) low (lt_min_iff.mp high).1)
      (Layout.detect b d (congrArg Prod.snd eq) low (lt_min_iff.mp high).2)
    exact ⟨Prod.ext l r,e⟩
  · rw [card_product,Nat.cast_mul,box_card H L.positive.le,box_card H R.positive.le]
    exact le_of_eq (by ac_rfl)

theorem flat_count (a : Atom p s) (flat : ¬ Live p s)
    (R : Layout p t) (sep : Isolated p s t) :
    ((s ×ˢ R.pairs).card : ℤ) ≤ (Fintype.card H : ℤ) * R.total := by
  obtain ⟨F,h⟩ := before_exists s
  let shift := fun i => ∑ j ∈ F i, p j
  have z : ∀ i ∈ s, (shift i).1 = 0 := by
    intro i hi
    rw [show shift i = ∑ j ∈ F i, p j from rfl,fst_sum]
    exact sum_eq_zero fun j hj => by_contra fun d => flat ⟨j,h.sub i hi hj,d⟩
  let f := fun x : ι × (ι × ι) => residue R.base (R.spot x.2 + shift x.1)
  rw [mul_comm,← box_card H R.positive.le]
  apply Int.ofNat_le.mpr
  refine card_le_card_of_injOn f (fun _ _ => box_hit R _) ?_
  intro x hx y hy eq
  obtain ⟨i,v⟩ := mem_product.mp hx
  obtain ⟨j,w⟩ := mem_product.mp hy
  obtain ⟨I,sub,e,nz⟩ := h.distinct a j i
  have first : (shift x.1 - shift y.1).1 = 0 := by
    rw [Prod.fst_sub,z _ i,z _ j,sub_self]
  obtain ⟨⟨J,l,g⟩,d⟩ := Layout.detect v w eq first.ge (first.trans_lt (R.span_pos v))
  have hit := sep _ sub _ l (e.trans g.symm)
  exact Prod.ext (nz hit).symm (d (e.symm.trans hit))

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

abbrev Point := ℤ × ℤ

def area (a b : Point) : ℤ := a.1*b.2-a.2*b.1

theorem area_swap (a b : Point) : area a b = -area b a := by unfold area; ring

theorem area_add (a b c : Point) : area (a+b) c = area a c + area b c := by
  simp only [area,Prod.fst_add,Prod.snd_add]
  ring

theorem snd_sum {ι : Type*} (s : Finset ι) (f : ι → Point) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  congrArg Prod.snd (sum_pairs s (fun i => (f i).1) (fun i => (f i).2))

theorem snd_times (k : ℤ) (a : Point) : (k • a).2 = k*a.2 := by
  change k • a.2 = _
  rw [zsmul_eq_mul,Int.cast_id]

theorem area_mul (a b : Point) (k l : ℤ) :
    area (k • a) (l • b) = k*l*area a b := by
  simp only [area,fst_times,snd_times]
  ring

theorem area_sum {ι : Type*} (A : Finset ι) (f : ι → Point) (b : Point) :
    area (∑ i ∈ A, f i) b = ∑ i ∈ A, area (f i) b := by
  simp only [area,fst_sum,snd_sum,sum_mul,sum_sub_distrib]

theorem area_total {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (f : ι → Point) (g : κ → Point) :
    area (∑ i ∈ A, f i) (∑ j ∈ B, g j) = ∑ x ∈ A ×ˢ B, area (f x.1) (g x.2) := by
  rw [sum_product,area_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [area_swap,area_sum,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => (area_swap _ _).symm

variable {ι : Type*} {s A B : Finset ι} {y : ι → ℤ} {P : ℤ}

def cross (y g : ι → ℤ) (v : ι × ι) := y v.1*g v.2 - y v.2*g v.1

theorem cross_sum (c : Cut s A B) (a : (∑ i ∈ A, y i) = P)
    (b : (∑ i ∈ B, y i) = -P) (g : ι → ℤ) :
    (∑ v ∈ A ×ˢ B, cross y g v) = P * ∑ i ∈ s, g i := by
  rw [sum_product,← c.parts g]
  simp only [cross,sum_sub_distrib,← mul_sum,← sum_mul,a,b]
  ring

def mix (y : ι → ℤ) (f : ι → Point) (v : ι × ι) : Point :=
  (cross y (fun i => (f i).1) v,cross y (fun i => (f i).2) v)

theorem mix_sum (c : Cut s A B) (a : (∑ i ∈ A, y i) = P)
    (b : (∑ i ∈ B, y i) = -P) (f : ι → Point) :
    (∑ v ∈ A ×ˢ B, mix y f v) = P • (∑ i ∈ s, f i) := by
  apply Prod.ext
  · rw [fst_sum,fst_times,fst_sum]
    exact cross_sum c a b (fun i => (f i).1)
  · rw [snd_sum,snd_times,snd_sum]
    exact cross_sum c a b (fun i => (f i).2)

def vol (y : ι → ℤ) (f : ι → Point) (i j k : ι) :=
  y i * area (f j) (f k) - y j * area (f i) (f k) + y k * area (f i) (f j)

theorem mix_vol (y : ι → ℤ) (f : ι → Point) (v w : ι × ι) :
    area (mix y f v) (mix y f w) =
      y w.1 * vol y f v.1 v.2 w.2 + (-y w.2) * vol y f v.1 v.2 w.1 := by
  simp only [vol,mix,cross,area]
  ring

theorem flat_vol (y : ι → ℤ) (f : ι → Point) {i : ι} (z : y i = 0) (v : ι × ι) :
    area (mix y f v) (f i) = vol y f v.1 v.2 i := by
  simp only [vol,mix,cross,area,z]
  ring

theorem width_bound {x y a b m : ℤ} (ax : |a| ≤ m) (bx : |b| ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |x*a+y*b| ≤ (x+y)*m := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ax hx) (mul_le_mul_of_nonneg_left bx hy)

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s t : Finset ι} {p : ι → ℤ × H}
variable {u : Finset ι} {f : ι → Point} {M : ℤ}

def MinorBound (y : ι → ℤ) (f : ι → Point) (u : Finset ι) (M : ℤ) :=
  ∀ i ∈ u, ∀ j ∈ u, ∀ k ∈ u, |vol y f i j k| ≤ M

def height (p : ι → ℤ × H) := fun i => (p i).1

theorem one_width {L : Layout p s} {R : Layout p t}
    (bound : MinorBound (height p) f u M) (l : s ⊆ u) (r : t ⊆ u)
    {v w : ι × ι} (a : v ∈ L.pairs) (b : w ∈ R.pairs) :
    |area (mix (height p) f v) (mix (height p) f w)| ≤ span p w * M := by
  obtain ⟨i,j⟩ := mem_product.mp a
  obtain ⟨k,m⟩ := mem_product.mp b
  have z := bound _ (l (L.cut.left i)) _ (l (L.cut.right j))
  rw [mix_vol,span,sub_eq_add_neg]
  exact width_bound (z _ (r (R.cut.right m))) (z _ (r (R.cut.left k)))
    (R.pos _ k) (neg_nonneg.mpr (R.neg _ m).le)

theorem both_widths {L : Layout p s} {R : Layout p t}
    (bound : MinorBound (height p) f u M) (l : s ⊆ u) (r : t ⊆ u)
    {x : (ι × ι) × (ι × ι)} (a : x ∈ L.pairs ×ˢ R.pairs) :
    |area (mix (height p) f x.1) (mix (height p) f x.2)| ≤ shorter p x * M := by
  obtain ⟨v,w⟩ := mem_product.mp a
  unfold shorter
  rcases le_total (span p x.1) (span p x.2) with h|h
  · rw [min_eq_left h,area_swap,abs_neg]
    exact one_width bound r l w v
  · rw [min_eq_right h]
    exact one_width bound l r v w

variable [Fintype H]

theorem coupled_area (L : Layout p s) (R : Layout p t) (sep : Isolated p s t)
    (bound : MinorBound (height p) f u M) (l : s ⊆ u) (r : t ⊆ u) (pos : 0 ≤ M) :
    |area (∑ i ∈ s, f i) (∑ i ∈ t, f i)| ≤ (Fintype.card H : ℤ) * M := by
  let g := mix (height p) f
  have left : (∑ i ∈ L.pairs, g i) = L.total • (∑ i ∈ s, f i) :=
    mix_sum L.cut L.sum_A L.sum_B f
  have right : (∑ i ∈ R.pairs, g i) = R.total • (∑ i ∈ t, f i) :=
    mix_sum R.cut R.sum_A R.sum_B f
  have positive := mul_pos L.positive R.positive
  apply le_of_mul_le_mul_left _ positive
  rw [← abs_of_pos positive,← abs_mul,← area_mul,← left,← right,area_total,abs_of_pos positive]
  calc
    _ ≤ ∑ x ∈ L.pairs ×ˢ R.pairs, |area (g x.1) (g x.2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ L.pairs ×ˢ R.pairs, shorter p x * M :=
      sum_le_sum fun _ hx => both_widths bound l r hx
    _ = _ := (sum_mul _ _ _).symm
    _ ≤ (Fintype.card H : ℤ) * L.total * R.total * M :=
      mul_le_mul_of_nonneg_right (coupled_count L R sep) pos
    _ = _ := by ac_rfl

theorem flat_area (a : Atom p s) (flat : ¬ Live p s) (R : Layout p t) (sep : Isolated p s t)
    (bound : MinorBound (height p) f u M) (l : s ⊆ u) (r : t ⊆ u) (pos : 0 ≤ M) :
    |area (∑ i ∈ s, f i) (∑ i ∈ t, f i)| ≤ (Fintype.card H : ℤ) * M := by
  let g := mix (height p) f
  have right : (∑ i ∈ R.pairs, g i) = R.total • (∑ i ∈ t, f i) :=
    mix_sum R.cut R.sum_A R.sum_B f
  have e : area (∑ i ∈ s, f i) (∑ i ∈ R.pairs, g i) =
      R.total * area (∑ i ∈ s, f i) (∑ i ∈ t, f i) := by
    rw [right]
    simpa only [one_zsmul,one_mul] using
      area_mul (∑ i ∈ s, f i) (∑ i ∈ t, f i) 1 R.total
  apply le_of_mul_le_mul_left _ R.positive
  rw [← abs_of_pos R.positive,← abs_mul,← e,area_total,abs_of_pos R.positive]
  calc
    _ ≤ ∑ x ∈ s ×ˢ R.pairs, |area (f x.1) (g x.2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s ×ˢ R.pairs, M := by
      apply sum_le_sum
      intro x hx
      obtain ⟨i,b⟩ := mem_product.mp hx
      obtain ⟨k,m⟩ := mem_product.mp b
      have z : height p x.1 = 0 := by_contra fun d => flat ⟨_,i,d⟩
      rw [area_swap,abs_neg,flat_vol _ f z]
      exact bound _ (r (R.cut.left k)) _ (r (R.cut.right m)) _ (l i)
    _ = ((s ×ˢ R.pairs).card : ℤ)*M := by simp
    _ ≤ (Fintype.card H : ℤ) * R.total * M :=
      mul_le_mul_of_nonneg_right (flat_count a flat R sep) pos
    _ = _ := by ac_rfl

theorem isolated_area (a : Atom p s) (b : Atom p t) (sep : Isolated p s t)
    (live : Live p s ∨ Live p t) (bound : MinorBound (height p) f u M)
    (l : s ⊆ u) (r : t ⊆ u) (pos : 0 ≤ M) :
    |area (∑ i ∈ s, f i) (∑ i ∈ t, f i)| ≤ (Fintype.card H : ℤ) * M := by
  by_cases hl : Live p s
  · obtain ⟨L⟩ := layout_exists a hl
    by_cases hr : Live p t
    · obtain ⟨R⟩ := layout_exists b hr
      exact coupled_area L R sep bound l r pos
    · rw [area_swap,abs_neg]
      exact flat_area b hr L sep.flip bound r l pos
  · obtain ⟨R⟩ := layout_exists b (live.resolve_left hl)
    exact flat_area a hl R sep bound l r pos

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}

def line (a : ℤ) (v : Point) := v.1 + a*v.2

theorem line_sum (a : ℤ) (s : Finset ι) (w : ι → Point) :
    line a (∑ i ∈ s, w i) = ∑ i ∈ s, line a (w i) := by
  simp only [line,fst_sum,snd_sum,mul_sum,sum_add_distrib]

theorem line_times (a k : ℤ) (v : Point) : line a (k • v) = k * line a v := by
  rw [line,fst_times,snd_times,line]
  ring

theorem line_regular (h : s.Nonempty) (nz : ∀ i ∈ s, w i ≠ 0) :
    ∃ a : ℤ, ∀ i ∈ s, line a (w i) ≠ 0 := by
  obtain ⟨i,hi,le⟩ := exists_max_image s (fun i => |(w i).1|) h
  refine ⟨|(w i).1| + 1,?_⟩
  intro j hj eq
  have b := le j hj
  have x := abs_nonneg (w i).1
  unfold line at eq
  have z : (w j).2 = 0 := by
    by_contra d
    have e : 1 ≤ |(w j).2| := abs_pos.mpr d
    have r := mul_le_mul_of_nonneg_left e (show 0 ≤ |(w i).1|+1 by omega)
    have m : |(|(w i).1|+1)*(w j).2| = |-(w j).1| := by congr 1; omega
    rw [abs_mul,abs_of_nonneg (show 0 ≤ |(w i).1|+1 by omega),abs_neg] at m
    omega
  rw [z,mul_zero,add_zero] at eq
  exact nz _ hj (Prod.ext eq z)

theorem Cut.maximum (c : Cut s A B) (h : t ⊆ s) (a : ∀ i ∈ A, 0 < g i)
    (b : ∀ i ∈ B, g i < 0) (e : (∑ i ∈ A, g i) ≤ ∑ i ∈ t, g i) : t = A := by
  have n : ∀ i ∈ t \ A, g i < 0 := by
    intro i hi
    obtain ⟨z,d⟩ := mem_sdiff.mp hi
    have m := h z
    rw [← c.cover] at m
    exact b i ((mem_union.mp m).resolve_left d)
  have p : ∀ i ∈ A \ t, 0 < g i := fun i hi => a i (mem_sdiff.mp hi).1
  have f := sum_inter_add_sum_sdiff t A g
  rw [inter_comm] at f
  have q := sum_inter_add_sum_sdiff A t g
  have l := sum_nonneg (fun i hi => (p i hi).le)
  have r := sum_nonpos (fun i hi => (n i hi).le)
  apply Subset.antisymm
  · by_contra d
    have := sum_neg n (sdiff_nonempty.mpr d)
    omega
  · by_contra d
    have := sum_pos p (sdiff_nonempty.mpr d)
    omega

structure Partition (w : ι → Point) (s : Finset ι) where
  atom : Atom w s
  A : Finset ι
  B : Finset ι
  cut : Cut s A B
  a : ℤ
  pos : ∀ i ∈ A, 0 < line a (w i)
  neg : ∀ i ∈ B, line a (w i) < 0
  top : 0 < line a (∑ i ∈ A, w i)

theorem partition_exists (h : Atom w s) (nz : ∀ i ∈ s, w i ≠ 0) :
    Nonempty (Partition w s) := by
  obtain ⟨a,d⟩ := line_regular h.nonempty nz
  obtain ⟨A,B,c,l,r⟩ := cut_exists s (fun i => line a (w i))
  have z : (∑ i ∈ s, line a (w i)) = 0 := by
    rw [← line_sum,h.zero]
    simp [line]
  obtain ⟨i,hi⟩ := h.nonempty
  exact ⟨⟨h,A,B,c,a,fun j hj => lt_of_le_of_ne (l _ hj) (d _ (c.left hj)).symm,r,
    by rw [line_sum]; exact c.signs z ⟨i,hi,d _ hi⟩ l r⟩⟩

namespace Partition

variable (c : Partition w s)

def V := ∑ i ∈ c.A, w i

theorem opposite : (∑ i ∈ c.B, w i) = -c.V :=
  eq_neg_of_add_eq_zero_left ((c.cut.flip.parts w).trans c.atom.zero)

theorem nz : c.V ≠ 0 := by
  have h : 0 < line c.a c.V := c.top
  intro e
  rw [e] at h
  simp [line] at h

theorem left_ne : c.A.Nonempty := by
  rcases c.A.eq_empty_or_nonempty with e|n
  · exact (c.nz (by unfold V; rw [e,sum_empty])).elim
  · exact n

theorem right_ne : c.B.Nonempty := by
  rcases c.B.eq_empty_or_nonempty with e|n
  · have h := c.opposite
    rw [e,sum_empty] at h
    exact (c.nz (neg_eq_zero.mp h.symm)).elim
  · exact n

theorem multiples (sub : t ⊆ s) {k : ℤ} (e : (∑ i ∈ t, w i) = k • c.V) :
    t = ∅ ∨ t = s ∨ t = c.A ∨ t = c.B := by
  have lt := congrArg (line c.a) e
  rw [line_sum,line_times] at lt
  have pos : 0 < line c.a c.V := c.top
  rcases lt_trichotomy k 0 with n|z|p
  · right; right; right
    refine c.cut.flip.maximum (g := fun i => -line c.a (w i)) sub
      (fun i hi => neg_pos.mpr (c.neg i hi)) (fun i hi => neg_neg_of_pos (c.pos i hi)) ?_
    have m := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) pos.le
    have j : line c.a (∑ i ∈ c.B, w i) = -line c.a c.V := by
      rw [c.opposite,line,line,Prod.fst_neg,Prod.snd_neg]; ring
    rw [sum_neg_distrib,sum_neg_distrib,← line_sum,j]
    omega
  · rw [z,zero_zsmul] at e
    exact t.eq_empty_or_nonempty.imp_right fun ne => Or.inl (c.atom.least _ sub ne e)
  · right; right; left
    apply c.cut.maximum sub c.pos c.neg
    rw [← line_sum,lt]
    exact le_mul_of_one_le_left pos.le (by omega)

end Partition

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {H : Type*} [AddCommGroup H] {p : ι → ℤ × H}

structure ImagePair (p : ι → ℤ × H) (s A B : Finset ι) : Prop where
  cut : Cut s A B
  left : Atom p A
  right : Atom p B
  sep : Isolated p A B

theorem image_pair (c : Partition w s) (p : ι → ℤ × H)
    (kernel : ∀ t ⊆ s, (∑ i ∈ t, p i) = 0 ↔ ∃ k : ℤ, (∑ i ∈ t, w i) = k • c.V) :
    ImagePair p s c.A c.B := by
  have da : c.B ∩ c.A = ∅ := disjoint_iff_inter_eq_empty.mp c.cut.sep.symm
  have db : c.A ∩ c.B = ∅ := disjoint_iff_inter_eq_empty.mp c.cut.sep
  have left := (kernel c.A c.cut.left).mpr ⟨1,(one_zsmul _).symm⟩
  have right := (kernel c.B c.cut.right).mpr ⟨-1,by rw [neg_one_zsmul,c.opposite]⟩
  have parts : ∀ t ⊆ s, (∑ i ∈ t, p i) = 0 →
      (t ∩ c.A = ∅ ∨ t ∩ c.A = c.A) ∧ (t ∩ c.B = ∅ ∨ t ∩ c.B = c.B) := by
    intro t sub e
    obtain ⟨k,h⟩ := (kernel t sub).mp e
    rcases c.multiples sub h with rfl|rfl|rfl|rfl
    · simp
    · exact ⟨Or.inr (inter_eq_right.mpr c.cut.left),Or.inr (inter_eq_right.mpr c.cut.right)⟩
    · exact ⟨Or.inr (inter_self _),Or.inl db⟩
    · exact ⟨Or.inl da,Or.inr (inter_self _)⟩
  refine ⟨c.cut,⟨c.left_ne,left,?_⟩,⟨c.right_ne,right,?_⟩,?_⟩
  · intro t sub ne z
    have h := (parts t (sub.trans c.cut.left) z).1
    rw [inter_eq_left.mpr sub] at h
    exact h.resolve_left ne.ne_empty
  · intro t sub ne z
    have h := (parts t (sub.trans c.cut.right) z).2
    rw [inter_eq_left.mpr sub] at h
    exact h.resolve_left ne.ne_empty
  intro I l J r eq
  let E := I ∪ (c.B \ J)
  have sub : E ⊆ s := union_subset (l.trans c.cut.left) (sdiff_subset.trans c.cut.right)
  have sep := disjoint_of_subset_left l (disjoint_of_subset_right (sdiff_subset (t := J)) c.cut.sep)
  have z : (∑ i ∈ E, p i) = 0 := by
    rw [sum_union sep,eq,add_comm,sum_sdiff r,right]
  have d : E ∩ c.A = I := by
    ext i
    have miss : i ∈ c.B → i ∉ c.A := fun h => disjoint_left.mp c.cut.sep.symm h
    simp only [E,mem_inter,mem_union,mem_sdiff]
    exact ⟨fun h => h.1.resolve_right fun x => miss x.1 h.2,
      fun h => ⟨Or.inl h,l h⟩⟩
  have h := (parts E sub z).1
  rw [d] at h
  rcases h with rfl|rfl
  · exact sum_empty
  · exact left

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {V : Point}

structure Frame (V : Point) where
  d : ℕ
  pos : 0 < d
  a : ℤ
  b : ℤ
  u : ℤ
  v : ℤ
  unit : a*u+b*v = 1
  first : V.1 = d*u
  last : V.2 = d*v

theorem frame_exists (V : Point) (h : V ≠ 0) : Nonempty (Frame V) := by
  let d := V.1.gcd V.2
  have n : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro z
    obtain ⟨x,y⟩ := Int.gcd_eq_zero_iff.mp z
    exact h (Prod.ext x y)
  obtain ⟨u,e⟩ := Int.gcd_dvd_left V.1 V.2
  obtain ⟨v,f⟩ := Int.gcd_dvd_right V.1 V.2
  refine ⟨⟨d,n,V.1.gcdA V.2,V.1.gcdB V.2,u,v,?_,e,f⟩⟩
  apply mul_left_cancel₀ (Int.ofNat_ne_zero.mpr n.ne')
  calc
    _ = (d*u)*V.1.gcdA V.2+(d*v)*V.1.gcdB V.2 := by ring
    _ = V.1*V.1.gcdA V.2+V.2*V.1.gcdB V.2 := by
      exact congrArg₂ (·+·) (congrArg (·*V.1.gcdA V.2) e.symm)
        (congrArg (·*V.1.gcdB V.2) f.symm)
    _ = _ := by rw [← Int.gcd_eq_gcd_ab,mul_one]

namespace Frame

variable (F : Frame V)

def x (z : Point) := F.a*z.1+F.b*z.2
def y (z : Point) := F.u*z.2-F.v*z.1

def proj (w : ι → Point) (i : ι) : ℤ × ZMod F.d := (F.y (w i),F.x (w i))

theorem xV : F.x V = F.d := by
  unfold x
  calc
    _ = F.a*(F.d*F.u)+F.b*(F.d*F.v) :=
      congrArg₂ (·+·) (congrArg (F.a*·) F.first) (congrArg (F.b*·) F.last)
    _ = (F.a*F.u+F.b*F.v)*F.d := by ring
    _ = _ := by rw [F.unit,one_mul]

theorem yV : F.y V = 0 := by
  unfold y
  calc
    _ = F.u*(F.d*F.v)-F.v*(F.d*F.u) :=
      congrArg₂ (·-·) (congrArg (F.u*·) F.last) (congrArg (F.v*·) F.first)
    _ = _ := by ring

theorem xsum (w : ι → Point) (s : Finset ι) :
    F.x (∑ i ∈ s, w i) = ∑ i ∈ s, F.x (w i) := by
  simp only [x,fst_sum,snd_sum,sum_add_distrib,mul_sum]

theorem ysum (w : ι → Point) (s : Finset ι) :
    F.y (∑ i ∈ s, w i) = ∑ i ∈ s, F.y (w i) := by
  simp only [y,fst_sum,snd_sum,sum_sub_distrib,mul_sum]

theorem inverse (z : Point) :
    z.1 = F.u*F.x z-F.b*F.y z ∧ z.2 = F.v*F.x z+F.a*F.y z := by
  unfold x y
  constructor
  · calc
      _ = (F.a*F.u+F.b*F.v)*z.1 := by rw [F.unit,one_mul]
      _ = _ := by ring
  · calc
      _ = (F.a*F.u+F.b*F.v)*z.2 := by rw [F.unit,one_mul]
      _ = _ := by ring

theorem kernel (w : ι → Point) (s : Finset ι) :
    (∑ i ∈ s, F.proj w i) = 0 ↔ ∃ k : ℤ, (∑ i ∈ s, w i) = k • V := by
  unfold proj
  rw [pair_zero,← Int.cast_sum,← F.xsum,← F.ysum,ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize (∑ i ∈ s, w i) = z
  constructor
  · rintro ⟨hy,k,hx⟩
    refine ⟨k,Prod.ext ?_ ?_⟩
    · rw [fst_times]
      calc
        _ = F.u*F.x z-F.b*F.y z := (F.inverse z).1
        _ = k*(F.d*F.u) := by rw [hx,hy]; ring
        _ = k*V.1 := congrArg (k*·) F.first.symm
    · rw [snd_times]
      calc
        _ = F.v*F.x z+F.a*F.y z := (F.inverse z).2
        _ = k*(F.d*F.v) := by rw [hx,hy]; ring
        _ = k*V.2 := congrArg (k*·) F.last.symm
  · rintro ⟨k,rfl⟩
    constructor
    · calc
        _ = k*F.y V := by simp only [y,fst_times,snd_times]; ring
        _ = _ := by rw [F.yV,mul_zero]
    · refine ⟨k,?_⟩
      calc
        _ = k*F.x V := by simp only [x,fst_times,snd_times]; ring
        _ = _ := by rw [F.xV,mul_comm]

end Frame

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {M : ℤ} {V : Point}

def triple (w : ι → Point) (g : ι → ℤ) (i j k : ι) :=
  area (w i) (w j)*g k - area (w i) (w k)*g j + area (w j) (w k)*g i

def Bound (w : ι → Point) (g : ι → ℤ) (s : Finset ι) (M : ℤ) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, |triple w g i j k| ≤ M

def Spans (w : ι → Point) (s : Finset ι) :=
  ∃ i ∈ s, ∃ j ∈ s, area (w i) (w j) ≠ 0

theorem Bound.restrict (b : Bound w g s M) (h : t ⊆ s) : Bound w g t M :=
  fun _ i _ j _ k => b _ (h i) _ (h j) _ (h k)

namespace Frame

variable (F : Frame V)

def test (w : ι → Point) (g : ι → ℤ) (i : ι) : Point := (F.x (w i),g i)

theorem preserve (a b : Point) : F.x a*F.y b-F.x b*F.y a = area a b := by
  unfold x y
  calc
    _ = (F.a*F.u+F.b*F.v)*area a b := by unfold area; ring
    _ = area a b := by rw [F.unit,one_mul]

theorem extend (b : Bound w g s M) : MinorBound (height (F.proj w)) (F.test w g) s M := by
  intro i hi j hj k hk
  have e : vol (height (F.proj w)) (F.test w g) i j k = -triple w g i j k := by
    rw [triple,← F.preserve,← F.preserve,← F.preserve]
    simp only [vol,height,proj,test,area]
    ring
  rw [e,abs_neg]
  exact b _ hi _ hj _ hk

theorem nonflat (rank : Spans w s) : Live (F.proj w) s := by
  obtain ⟨i,hi,j,hj,d⟩ := rank
  by_contra h
  have z : ∀ r ∈ s, F.y (w r) = 0 := fun r hr => by_contra fun m => h ⟨r,hr,m⟩
  apply d
  rw [← F.preserve,z _ hi,z _ hj,mul_zero,mul_zero,sub_self]

theorem pack (w : ι → Point) (g : ι → ℤ) (s : Finset ι) :
    (∑ i ∈ s, F.test w g i) = (F.x (∑ i ∈ s, w i),∑ i ∈ s, g i) := by
  rw [F.xsum]
  exact sum_pairs s _ _

end Frame

theorem full_bound (a : Atom w s) (rank : Spans w s) (bound : Bound w g s M)
    (pos : 0 ≤ M) : |∑ i ∈ s, g i| ≤ M := by
  have nz : ∀ i ∈ s, w i ≠ 0 := by
    intro i hi z
    have eq := a.least {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) (by simp [z])
    obtain ⟨j,hj,k,hk,d⟩ := rank
    rw [← eq,mem_singleton] at hj hk
    exact d (by rw [hj,hk,z]; simp [area])
  obtain ⟨c⟩ := partition_exists a nz
  obtain ⟨F⟩ := frame_exists _ c.nz
  let : NeZero F.d := ⟨F.pos.ne'⟩
  have d := image_pair c (F.proj w) (fun t _ => F.kernel w t)
  have live : Live (F.proj w) c.A ∨ Live (F.proj w) c.B := by
    obtain ⟨i,hi,v⟩ := F.nonflat rank
    rw [← c.cut.cover] at hi
    exact (mem_union.mp hi).imp (fun h => ⟨i,h,v⟩) (fun h => ⟨i,h,v⟩)
  have e := isolated_area d.left d.right d.sep live (F.extend bound) c.cut.left c.cut.right pos
  have fp : 0 < (F.d : ℤ) := Nat.cast_pos.mpr F.pos
  have neg : F.x (∑ i ∈ c.B, w i) = -(F.d : ℤ) := by
    calc
      _ = -F.x c.V := by rw [c.opposite]; simp only [Frame.x,Prod.fst_neg,Prod.snd_neg]; ring
      _ = _ := by rw [F.xV]
  have l : F.x (∑ i ∈ c.A, w i) = F.d := F.xV
  have val : area (∑ i ∈ c.A, F.test w g i) (∑ i ∈ c.B, F.test w g i) =
      (F.d : ℤ) * ∑ i ∈ s, g i := by
    rw [F.pack,F.pack,l,neg,← c.cut.parts g]
    simp only [area]
    ring
  rw [val,abs_mul,abs_of_pos fp,ZMod.card] at e
  exact le_of_mul_le_mul_left e fp

end

end QuotaPlane
end

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι : Type*} {s t : Finset ι} {g : ι → ℤ} {a b : ℤ}

def Free (g : ι → ℤ) (s : Finset ι) : Prop :=
  ∀ u ⊆ s, u.Nonempty → (∑ i ∈ u, g i) ≠ 0

theorem Free.subset (h : Free g s) (e : t ⊆ s) : Free g t :=
  fun u sub => h u (sub.trans e)

theorem Free.neg (h : Free g s) : Free (fun i => -g i) s := by
  intro u sub ne
  rw [sum_neg_distrib]
  exact neg_ne_zero.mpr (h u sub ne)

theorem Free.omit (h : Free g s) {i : ι} (hi : i ∈ s) (sub : t ⊆ s.erase i) :
    (∑ j ∈ t, g j) ≠ (∑ j ∈ s, g j) := by
  intro e
  have ts := sub.trans (erase_subset i s)
  have ne : (s \ t).Nonempty := ⟨i,mem_sdiff.mpr ⟨hi,fun v =>
    notMem_erase i s (sub v)⟩⟩
  exact h _ sdiff_subset ne (by have z := sum_sdiff (f := g) ts; omega)

theorem Free.positive_marks (h : Free g s)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (low : 1-a ≤ ∑ i ∈ s, g i) (high : (∑ i ∈ s, g i) ≤ b-1) :
    ∃ F ⊆ Icc 1 (b-1), F.card = (s.filter fun i => 0 < g i).card ∧
      ∀ z ∈ F, ∃ u ⊆ s, (∑ i ∈ u, g i) = z := by
  induction eqN : s.card using Nat.strong_induction_on generalizing s with
  | ind len ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      exact ⟨∅,empty_subset _,by simp,by simp⟩
    let z := ∑ j ∈ s, g j
    have nz : z ≠ 0 := h s Subset.rfl ne
    have pick : ∃ i ∈ s, (0 < z ∧ 0 < g i) ∨ (z < 0 ∧ g i < 0) := by
      rcases lt_or_gt_of_ne nz with hn|hp
      · obtain ⟨i,hi,k⟩ := exists_lt_of_sum_lt (s := s) (f := g) (g := fun _ => (0 : ℤ))
          (by simpa only [sum_const_zero] using hn)
        exact ⟨i,hi,Or.inr ⟨hn,k⟩⟩
      · obtain ⟨i,hi,k⟩ := exists_lt_of_sum_lt (s := s) (g := g) (f := fun _ => (0 : ℤ))
          (by simpa only [sum_const_zero] using hp)
        exact ⟨i,hi,Or.inl ⟨hp,k⟩⟩
    obtain ⟨i,hi,d⟩ := pick
    have e := sum_erase_add s g hi
    have l := lim i hi
    have less : (s.erase i).card < len := eqN ▸ card_erase_lt_of_mem hi
    have sub := erase_subset i s
    change 1-a ≤ z at low
    change z ≤ b-1 at high
    change _ + _ = z at e
    obtain ⟨F,hF,count,realized⟩ := ih _ less (h.subset sub)
      (fun j hj => lim j (sub hj)) (by omega) (by omega) rfl
    have keep : ∀ x ∈ F, ∃ u ⊆ s, (∑ j ∈ u, g j) = x := by
      intro x hx
      obtain ⟨u,hu,ex⟩ := realized x hx
      exact ⟨u,hu.trans sub,ex⟩
    have fresh : z ∉ F := by
      intro hz
      obtain ⟨u,hu,ez⟩ := realized z hz
      exact h.omit hi hu ez
    have same := insert_erase hi
    have base : (s.filter fun i => 0 < g i).card =
        ((insert i (s.erase i)).filter fun i => 0 < g i).card := by rw [same]
    rw [base,filter_insert]
    rcases d with ⟨pos,ok⟩|⟨_,neg⟩
    · refine ⟨insert z F,insert_subset (mem_Icc.mpr ⟨by omega,high⟩) hF,?_,?_⟩
      · rw [ite_eq_left ok,card_insert_of_notMem fresh,card_insert_of_notMem,count]
        exact fun u => notMem_erase i s (mem_filter.mp u).1
      · intro x hx
        rcases mem_insert.mp hx with rfl|old
        · exact ⟨s,Subset.rfl,rfl⟩
        · exact keep x old
    · rw [ite_eq_right (by omega : ¬0 < g i)]
      exact ⟨F,hF,count,keep⟩

theorem Free.positives (h : Free g s) (hb : 1 ≤ b)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (low : 1-a ≤ ∑ i ∈ s, g i) (high : (∑ i ∈ s, g i) ≤ b-1) :
    ((s.filter fun i => 0 < g i).card : ℤ) ≤ b-1 := by
  obtain ⟨F,sub,count,_⟩ := h.positive_marks lim low high
  have le := card_le_card sub
  rw [Int.card_Icc,count] at le
  omega

theorem Free.negatives (h : Free g s) (ha : 1 ≤ a)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (low : 1-a ≤ ∑ i ∈ s, g i) (high : (∑ i ∈ s, g i) ≤ b-1) :
    ((s.filter fun i => g i < 0).card : ℤ) ≤ a-1 := by
  have e := h.neg.positives (a := b) ha (fun i hi => by have m := lim i hi; omega)
    (by rw [sum_neg_distrib]; omega) (by rw [sum_neg_distrib]; omega)
  simpa only [neg_pos] using e

theorem Free.nonzero (h : Free g s) {i : ι} (hi : i ∈ s) : g i ≠ 0 := by
  simpa only [sum_singleton] using h {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)

theorem Free.length (h : Free g s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (low : 1-a ≤ ∑ i ∈ s, g i) (high : (∑ i ∈ s, g i) ≤ b-1) :
    (s.card : ℤ) ≤ a+b-2 := by
  have pos := h.positives hb lim low high
  have neg := h.negatives ha lim low high
  have eq : (s.filter fun i => ¬0 < g i) = (s.filter fun i => g i < 0) := by
    apply filter_congr
    intro i hi
    have k := h.nonzero hi
    omega
  have count := card_filter_add_card_filter_not (s := s) (fun i => 0 < g i)
  rw [eq] at count
  omega

theorem Atom.erase_free (h : Atom g s) {i : ι} (hi : i ∈ s) : Free g (s.erase i) := by
  intro t ht ne z
  have eq := h.least t (ht.trans (erase_subset _ _)) ne z
  exact notMem_erase i s (ht (eq.symm ▸ hi))

theorem Atom.length (h : Atom g s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a) : (s.card : ℤ) ≤ a+b := by
  obtain ⟨i,hi⟩ := h.nonempty
  have eq := sum_erase_add s g hi
  rw [h.zero] at eq
  have free := h.erase_free hi
  have c := card_erase_add_one hi
  have d := lim i hi
  by_cases nonneg : 0 ≤ g i
  · have le := free.length (a := a+1) (by omega) hb
      (fun j hj => by have v := lim j (mem_erase.mp hj).2; omega) (by omega) (by omega)
    omega
  · have le := free.length (b := b+1) ha (by omega)
      (fun j hj => by have v := lim j (mem_erase.mp hj).2; omega) (by omega) (by omega)
    omega

theorem Atom.shorter (h : Atom g s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (inner : ∃ i ∈ s, -b < g i ∧ g i < a) : (s.card : ℤ) ≤ a+b-1 := by
  obtain ⟨i,hi,d⟩ := inner
  have eq := sum_erase_add s g hi
  rw [h.zero] at eq
  have le := (h.erase_free hi).length ha hb
    (fun j hj => lim j (mem_erase.mp hj).2) (by omega) (by omega)
  have c := card_erase_add_one hi
  omega

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G : Type*} [AddCommGroup G] {s t : Finset ι} {v : ι → G} {i j : ι}

def fuse (v : ι → G) (i j r : ι) := v r + if r = i then v j else 0

theorem sum_fuse (v : ι → G) (i j : ι) (t : Finset ι) :
    (∑ r ∈ t, fuse v i j r) = (∑ r ∈ t, v r) + if i ∈ t then v j else 0 := by
  simp [fuse,sum_add_distrib]

theorem Atom.contract (a : Atom v s) (hi : i ∈ s) (hj : j ∈ s) (d : i ≠ j) :
    Atom (fuse v i j) (s.erase j) := by
  have m := mem_erase.mpr ⟨d,hi⟩
  refine ⟨⟨i,m⟩,?_,?_⟩
  · rw [sum_fuse,ite_eq_left m,sum_erase_add _ _ hj,a.zero]
  intro t sub ne z
  have n : j ∉ t := fun k => notMem_erase j s (sub k)
  have le := sub.trans (erase_subset _ _)
  rw [sum_fuse] at z
  by_cases it : i ∈ t
  · rw [ite_eq_left it] at z
    have full := a.least (insert j t) (insert_subset hj le) (insert_nonempty _ _)
      (by rw [sum_insert n,add_comm,z])
    exact (erase_insert n).symm.trans (congrArg (fun u : Finset ι => u.erase j) full)
  · rw [ite_eq_right it,add_zero] at z
    have eq := a.least _ le ne z
    exact (n (eq.symm ▸ hj)).elim

variable {g : ι → ℤ}

def up (s : Finset ι) (g : ι → ℤ) := s.filter fun i => 0 < g i

def down (s : Finset ι) (g : ι → ℤ) := s.filter fun i => g i < 0

def weight (s : Finset ι) (g : ι → ℤ) := ∑ i ∈ up s g, g i

theorem up_neg (s : Finset ι) (g : ι → ℤ) :
    up s (fun i => -g i) = down s g := by simp [up,down]

theorem down_neg (s : Finset ι) (g : ι → ℤ) :
    down s (fun i => -g i) = up s g := by simp [up,down]

theorem Atom.neg (a : Atom g s) : Atom (fun i => -g i) s := by
  refine ⟨a.nonempty,by rw [sum_neg_distrib,a.zero,neg_zero],?_⟩
  intro t h ne z
  rw [sum_neg_distrib,neg_eq_zero] at z
  exact a.least t h ne z

theorem Atom.weight_neg (a : Atom g s) :
    weight s (fun i => -g i) = weight s g := by
  have split : (∑ i ∈ up s g, g i) + (∑ i ∈ down s g, g i) = 0 := by
    rw [up,down,sum_filter,sum_filter,← sum_add_distrib]
    refine Eq.trans ?_ a.zero
    apply sum_congr rfl
    intro i _
    split_ifs <;> omega
  rw [weight,up_neg,sum_neg_distrib,weight]
  omega

theorem Atom.single (a : Atom g s) (hi : i ∈ s) (z : g i = 0) : s = {i} :=
  (a.least {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
    (by rw [sum_singleton,z])).symm

theorem Atom.pair (a : Atom g s) (hi : i ∈ s) (hj : j ∈ s) (d : i ≠ j)
    (z : g i+g j = 0) : s = {i,j} :=
  (a.least {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (insert_nonempty i _)
    (by rw [sum_insert (notMem_singleton.mpr d),sum_singleton,z])).symm

theorem Atom.both (a : Atom g s) (nonzero : ∀ i ∈ s, g i ≠ 0) :
    (up s g).Nonempty ∧ (down s g).Nonempty := by
  obtain ⟨i,hi⟩ := a.nonempty
  have pos : ∀ f : ι → ℤ, Atom f s → (∀ j ∈ s, f j ≠ 0) → (up s f).Nonempty := by
    intro f b nz
    by_contra bad
    have neg : ∀ j ∈ s, 0 < -f j := by
      intro j hj
      have w := nz j hj
      have n : ¬0 < f j := fun p => bad ⟨j,mem_filter.mpr ⟨hj,p⟩⟩
      omega
    have h := sum_pos' (fun j hj => (neg j hj).le) ⟨i,hi,neg i hi⟩
    rw [sum_neg_distrib,b.zero,neg_zero] at h
    exact lt_irrefl _ h
  refine ⟨pos _ a nonzero,?_⟩
  rw [← up_neg]
  exact pos _ a.neg fun j hj => neg_ne_zero.mpr (nonzero j hj)

theorem division (nz : ∀ i ∈ s, g i ≠ 0) :
    (up s g).card+(down s g).card = s.card := by
  have e : down s g = s.filter fun i => ¬0 < g i := by
    apply filter_congr
    intro i hi
    have d := nz i hi
    omega
  rw [e,up,card_filter_add_card_filter_not]

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {g : ι → ℤ} {i j : ι}

def MassBound (s : Finset ι) (g : ι → ℤ) :=
  ((up s g).card : ℤ) * (down s g).card ≤ weight s g

theorem Atom.mass_flip (a : Atom g s) :
    MassBound s (fun i => -g i) ↔ MassBound s g := by
  rw [MassBound,MassBound,up_neg,down_neg,a.weight_neg,mul_comm]

theorem fuse_up (hi : i ∈ up s g) (hj : j ∈ down s g) (pos : 0 < g i+g j) :
    up (s.erase j) (fuse g i j) = up s g := by
  obtain ⟨ui,pi⟩ := mem_filter.mp hi
  obtain ⟨uj,pj⟩ := mem_filter.mp hj
  have d : i ≠ j := by rintro rfl; omega
  ext r
  simp only [up,mem_filter,mem_erase]
  by_cases equal : r = i
  · subst r
    simp [ui,d,fuse,pos,pi]
  · by_cases jr : r = j
    · subst r
      simp [show ¬0 < g j by omega]
    · simp [fuse,equal,jr]

theorem fuse_down (hi : i ∈ up s g) (pos : 0 < g i+g j) :
    down (s.erase j) (fuse g i j) = (down s g).erase j := by
  obtain ⟨_,pi⟩ := mem_filter.mp hi
  ext r
  simp only [down,mem_filter,mem_erase]
  by_cases equal : r = i
  · subst r
    simp [fuse,show ¬g i < 0 by omega,show ¬g i+g j < 0 by omega]
  · simp [fuse,equal,and_assoc]

theorem fuse_weight (hi : i ∈ up s g) (hj : j ∈ down s g) (pos : 0 < g i+g j) :
    weight (s.erase j) (fuse g i j) = weight s g+g j := by
  rw [weight,fuse_up hi hj pos,sum_fuse,ite_eq_left hi,weight]

theorem Atom.mass_drop (a : Atom g s) (hi : i ∈ up s g) (hj : j ∈ down s g)
    (pos : 0 < g i+g j) (lowest : ∀ r ∈ down s g, g j ≤ g r)
    (induct : ∀ t : Finset ι, t.card < s.card → ∀ v : ι → ℤ, Atom v t → MassBound t v) :
    MassBound s g := by
  obtain ⟨ui,pi⟩ := mem_filter.mp hi
  obtain ⟨uj,pj⟩ := mem_filter.mp hj
  have d : i ≠ j := by rintro rfl; omega
  have prev := induct _ (card_erase_lt_of_mem uj) _ (a.contract ui uj d)
  rw [MassBound,fuse_weight hi hj pos,fuse_up hi hj pos,fuse_down hi pos] at prev
  have count := card_erase_add_one hj
  have n : (((down s g).erase j).card : ℤ)+1 = ((down s g).card : ℤ) := by omega
  unfold MassBound
  by_cases once : (down s g).card = 1
  · rw [once,Nat.cast_one,mul_one,weight]
    have le : (∑ _r ∈ up s g, (1:ℤ)) ≤ ∑ r ∈ up s g, g r := by
      apply sum_le_sum
      intro r hr
      exact (mem_filter.mp hr).2
    simpa using le
  · have bound : weight s g ≤ ((down s g).card : ℤ)*(-g j) := by
      rw [← a.weight_neg,weight,up_neg]
      calc
        _ ≤ ∑ _r ∈ down s g, -g j :=
          sum_le_sum fun r hr => neg_le_neg (lowest r hr)
        _ = _ := by simp
    have nz : 0 < (((down s g).erase j).card : ℤ) := by omega
    have cap : ((up s g).card : ℤ) ≤ -g j := by
      rw [← n] at bound
      apply le_of_mul_le_mul_right _ nz
      nlinarith only [prev,bound]
    rw [← n,mul_add,mul_one]
    omega

theorem Atom.mass (a : Atom g s) : MassBound s g := by
  induction eqN : s.card using Nat.strong_induction_on generalizing s g with
  | ind n ih =>
    by_cases nz : ∀ i ∈ s, g i ≠ 0
    · obtain ⟨lo,hi⟩ := a.both nz
      obtain ⟨i,ui,hp⟩ := exists_max_image _ g lo
      obtain ⟨j,dj,hn⟩ := exists_min_image _ g hi
      have recStep : ∀ t : Finset ι, t.card < s.card → ∀ v : ι → ℤ, Atom v t → MassBound t v :=
        fun t smaller _ m => ih _ (smaller.trans_eq eqN) m rfl
      rcases lt_trichotomy (g i+g j) 0 with neg|e|pos
      · apply a.mass_flip.mp
        exact a.neg.mass_drop (i := j) (j := i) (by rw [up_neg]; exact dj)
          (by rw [down_neg]; exact ui) (by omega)
          (by rw [down_neg]; exact fun r hr => neg_le_neg (hp r hr)) recStep
      · obtain ⟨u,p⟩ := mem_filter.mp ui
        obtain ⟨v,q⟩ := mem_filter.mp dj
        have d : i ≠ j := by rintro rfl; omega
        have full := a.pair u v d e
        rw [full,MassBound,weight]
        simp [up,down,filter_insert,filter_singleton,p,q,show ¬g i < 0 by omega,show ¬0 < g j by omega]
        omega
      · exact a.mass_drop ui dj pos hn recStep
    · push Not at nz
      obtain ⟨i,hi,z⟩ := nz
      rw [a.single hi z]
      simp [MassBound,weight,up,down,filter_singleton,z]

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {M : ℤ} {y : ι → ℤ}

theorem scalar_bound (a : Atom y s) (nz : ∀ i ∈ s, y i ≠ 0)
    (b : ∀ i ∈ s, ∀ j ∈ s, |cross y g (i,j)| ≤ M) (pos : 0 ≤ M) :
    |∑ i ∈ s, g i| ≤ M := by
  have c : Cut s (up s y) (down s y) := by
    constructor
    · ext i
      simp only [up,down,mem_union,mem_filter]
      by_cases hi : i ∈ s
      · have := nz i hi
        simp [hi]
        omega
      · simp [hi]
    · intro t l r i hi
      have p := (mem_filter.mp (l hi)).2
      have n := (mem_filter.mp (r hi)).2
      exact (p.not_ge n.le).elim
  have m := a.mass
  have p : 0 < weight s y :=
    sum_pos (fun _ hi => (mem_filter.mp hi).2) (a.both nz).1
  have f := c.parts y
  rw [a.zero] at f
  have r : (∑ i ∈ down s y, y i) = -weight s y := eq_neg_of_add_eq_zero_right f
  have e := cross_sum c (show (∑ i ∈ up s y, y i) = weight s y by rfl) r g
  apply le_of_mul_le_mul_left _ p
  rw [← abs_of_pos p,← abs_mul,← e,abs_of_pos p]
  calc
    _ ≤ ∑ x ∈ up s y ×ˢ down s y, |cross y g x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ up s y ×ˢ down s y, M :=
      sum_le_sum fun _ h => b _ (c.left (mem_product.mp h).1) _ (c.right (mem_product.mp h).2)
    _ = ((up s y).card : ℤ)*(down s y).card*M := by simp [card_product]
    _ ≤ _ := mul_le_mul_of_nonneg_right m pos

theorem eliminate (u v z : Point) (d : area u v ≠ 0) (a : area z u = 0)
    (b : area z v = 0) : z = 0 := by
  apply Prod.ext
  · apply mul_left_cancel₀ d
    calc
      _ = u.1*area z v - v.1*area z u := by unfold area; ring
      _ = _ := by simp [a,b]
  · apply mul_left_cancel₀ d
    calc
      _ = u.2*area z v - v.2*area z u := by unfold area; ring
      _ = _ := by simp [a,b]

theorem projection (a : Atom w s) (flat : ¬ Spans w s) {i : ι} (hi : i ∈ s)
    {v : Point} (d : area (w i) v ≠ 0) :
    Atom (fun j => area (w j) v) s ∧ ∀ j ∈ s, area (w j) v ≠ 0 := by
  have z : ∀ t ⊆ s, area (∑ j ∈ t, w j) (w i) = 0 := by
    intro t sub
    rw [area_sum]
    exact sum_eq_zero fun j hj => by_contra fun e => flat ⟨j,sub hj,i,hi,e⟩
  have scalar : Atom (fun j => area (w j) v) s := by
    refine ⟨a.nonempty,?_,?_⟩
    · rw [← area_sum,a.zero]
      simp [area]
    intro t sub ne h
    rw [← area_sum] at h
    exact a.least _ sub ne (eliminate _ _ _ d (z t sub) h)
  refine ⟨scalar,fun j hj e => ?_⟩
  have eq := scalar.single hj e
  rw [eq,mem_singleton] at hi
  exact d (hi.symm ▸ e)

theorem line_bound (a : Atom w s) (flat : ¬ Spans w s) {i : ι} (hi : i ∈ s)
    {v : Point} (d : area (w i) v ≠ 0)
    (b : ∀ j ∈ s, ∀ k ∈ s, |area (w j) v*g k-area (w k) v*g j| ≤ M)
    (pos : 0 ≤ M) : |∑ i ∈ s, g i| ≤ M := by
  obtain ⟨scalar,nz⟩ := projection a flat hi d
  exact scalar_bound scalar nz b pos

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {M : ℤ}

theorem transverse (rank : Spans w t) {z : Point} (nz : z ≠ 0) :
    ∃ j ∈ t, area z (w j) ≠ 0 := by
  obtain ⟨j,hj,k,hk,d⟩ := rank
  by_contra h
  push Not at h
  exact nz (eliminate _ _ _ d (h _ hj) (h _ hk))

theorem zero_column (a : Atom w s) {i : ι} (hi : i ∈ s) (z : w i = 0) : s = {i} :=
  (a.least _ (singleton_subset_iff.mpr hi) (singleton_nonempty i) (by rw [sum_singleton,z])).symm

theorem ambient_bound (a : Atom w s) (sub : s ⊆ t) (rank : Spans w t)
    (b : Bound w g t M) (pos : 0 ≤ M) : |∑ i ∈ s, g i| ≤ M := by
  by_cases full : Spans w s
  · exact full_bound a full (b.restrict sub) pos
  obtain ⟨i,hi⟩ := a.nonempty
  by_cases z : w i = 0
  · obtain ⟨j,hj,k,hk,d⟩ := rank
    have h := b _ (sub hi) _ hj _ hk
    have e : triple w g i j k = area (w j) (w k)*g i := by simp [triple,z,area]
    rw [e,abs_mul] at h
    rw [zero_column a hi z,sum_singleton]
    exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |area (w j) (w k)| from
      abs_pos.mpr d)).trans h
  obtain ⟨k,hk,d⟩ := transverse rank z
  apply line_bound a full hi d _ pos
  intro j hj r hr
  have e : area (w j) (w r) = 0 := by_contra fun h => full ⟨j,hj,r,hr,h⟩
  have l := b _ (sub hj) _ (sub hr) _ hk
  have same : triple w g j r k = -(area (w j) (w k)*g r - area (w r) (w k)*g j) := by
    rw [triple,e]
    ring
  rwa [same,abs_neg] at l

structure Padded (w : ι → Point) (g : ι → ℤ) (s : Finset ι) (M : ℤ) : Prop where
  single : ∀ i ∈ s, |g i| ≤ M
  row1 : ∀ i ∈ s, ∀ j ∈ s, |(w i).1*g j-(w j).1*g i| ≤ M
  row2 : ∀ i ∈ s, ∀ j ∈ s, |(w i).2*g j-(w j).2*g i| ≤ M
  minor : Bound w g s M

theorem padded_bound (a : Atom w s) (b : Padded w g s M) : |∑ i ∈ s, g i| ≤ M := by
  obtain ⟨i,hi⟩ := a.nonempty
  have pos := (abs_nonneg _).trans (b.single i hi)
  by_cases full : Spans w s
  · exact full_bound a full b.minor pos
  by_cases x : (w i).1 ≠ 0
  · have d : area (w i) (0,1) ≠ 0 := by simpa [area] using x
    apply line_bound a full hi d _ pos
    intro j hj k hk
    simpa [area] using b.row1 _ hj _ hk
  by_cases y : (w i).2 ≠ 0
  · have d : area (w i) (-1,0) ≠ 0 := by simpa [area] using y
    apply line_bound a full hi d _ pos
    intro j hj k hk
    simpa [area] using b.row2 _ hj _ hk
  have z : w i = 0 := Prod.ext (not_ne_iff.mp x) (not_ne_iff.mp y)
  rw [zero_column a hi z,sum_singleton]
  exact b.single i hi

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

abbrev Change := ℤ × ℤ × ℤ

def Mass (h : ℤ) (v : Change) :=
  max v.1 0 + max v.2.1 0 + max v.2.2 0 ≤ h ∧
  max (-v.1) 0 + max (-v.2.1) 0 + max (-v.2.2) 0 ≤ h

def basis (i : Fin 6) : Change :=
  match i.val with
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (0,0,1)
  | 3 => (1,-1,0)
  | 4 => (1,0,-1)
  | _ => (0,1,-1)

def Linear (f : Change → ℤ) :=
  ∃ a b c : ℤ, ∀ v, f v = a*v.1+b*v.2.1+c*v.2.2

variable {a b c L U h M : ℤ} {v : Change}

theorem oscillation (x : |a| ≤ M) (y : |b| ≤ M) (z : |c| ≤ M)
    (xy : |a-b| ≤ M) (xz : |a-c| ≤ M) (yz : |b-c| ≤ M) :
    max 0 (max a (max b c)) - min 0 (min a (min b c)) ≤ M := by
  rw [abs_le] at x y z xy xz yz
  omega

theorem linear_upper (u : a ≤ U) (l : L ≤ a) (x : ℤ) :
    a*x ≤ U * max x 0 - L * max (-x) 0 := by
  rcases le_total 0 x with p|q
  · rw [max_eq_left p,max_eq_right (neg_nonpos.mpr p),mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right u p
  · rw [max_eq_right q,max_eq_left (neg_nonneg.mpr q),mul_zero,mul_neg,sub_neg_eq_add,zero_add]
    exact mul_le_mul_of_nonpos_right l q

theorem linear_width (fit : Mass h v) (h0 : 0 ≤ U) (l0 : L ≤ 0)
    (x : L ≤ a ∧ a ≤ U) (y : L ≤ b ∧ b ≤ U) (z : L ≤ c ∧ c ≤ U) :
    a*v.1+b*v.2.1+c*v.2.2 ≤ (U-L)*h := by
  have p := mul_le_mul_of_nonneg_left fit.1 h0
  have n := mul_le_mul_of_nonpos_left fit.2 l0
  have e := linear_upper x.2 x.1 v.1
  have f := linear_upper y.2 y.1 v.2.1
  have g := linear_upper z.2 z.1 v.2.2
  linarith only [e,f,g,p,n]

theorem six_tests {f : Change → ℤ} (lin : Linear f) (fit : Mass h v)
    (bound : ∀ i, |f (basis i)| ≤ M) : |f v| ≤ h*M := by
  obtain ⟨a,b,c,form⟩ := lin
  have x : |a| ≤ M := by simpa [form,basis] using bound 0
  have y : |b| ≤ M := by simpa [form,basis] using bound 1
  have z : |c| ≤ M := by simpa [form,basis] using bound 2
  have xy : |a-b| ≤ M := by simpa [form,basis,sub_eq_add_neg] using bound 3
  have xz : |a-c| ≤ M := by simpa [form,basis,sub_eq_add_neg] using bound 4
  have yz : |b-c| ≤ M := by simpa [form,basis,sub_eq_add_neg] using bound 5
  let U := max 0 (max a (max b c))
  let L := min 0 (min a (min b c))
  have h0 : 0 ≤ U := le_max_left _ _
  have l0 : L ≤ 0 := min_le_left _ _
  have p : L ≤ a ∧ a ≤ U := by unfold U L; omega
  have q : L ≤ b ∧ b ≤ U := by unfold U L; omega
  have r : L ≤ c ∧ c ≤ U := by unfold U L; omega
  have hn : 0 ≤ h := by have := fit.1; omega
  have e : (U-L)*h ≤ h*M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (oscillation x y z xy xz yz) hn
  rw [form,abs_le]
  refine ⟨?_,(linear_width fit h0 l0 p q r).trans e⟩
  have n := linear_width fit (neg_nonneg.mpr l0) (neg_nonpos.mpr h0)
    (a := -a) (b := -b) (c := -c) (by omega) (by omega) (by omega)
  linarith only [n,e]

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

def volume (a b c : Change) :=
  (a.1*b.2.1-a.2.1*b.1)*c.2.2 - (a.1*c.2.1-a.2.1*c.1)*b.2.2 +
  (b.1*c.2.1-b.2.1*c.1)*a.2.2

theorem linear_first (b c : Change) : Linear (fun a => volume a b c) := by
  refine ⟨b.2.1*c.2.2-c.2.1*b.2.2,c.1*b.2.2-b.1*c.2.2,b.1*c.2.1-b.2.1*c.1,fun a => ?_⟩
  unfold volume; ring

theorem rotate (a b c : Change) : volume a b c = volume b c a := by unfold volume; ring

theorem linear_second (a c : Change) : Linear (fun b => volume a b c) := by
  obtain ⟨u,v,w,h⟩ := linear_first c a
  exact ⟨u,v,w,fun b => (rotate a b c).trans (h b)⟩

theorem linear_third (a b : Change) : Linear (fun c => volume a b c) := by
  obtain ⟨u,v,w,h⟩ := linear_first a b
  exact ⟨u,v,w,fun c => (rotate c a b).symm.trans (h c)⟩

theorem unit_volume : ∀ i j k : Fin 6, |volume (basis i) (basis j) (basis k)| ≤ 1 := by
  decide +kernel

theorem volume_bound {a b c : Change} {h l r : ℤ} (x : Mass h a) (y : Mass l b) (z : Mass r c) :
    |volume a b c| ≤ h*l*r := by
  rw [mul_assoc]
  apply six_tests (linear_first b c) x
  intro i
  apply six_tests (linear_second (basis i) c) y
  intro j
  simpa only [mul_one] using
    six_tests (linear_third (basis i) (basis j)) z (unit_volume i j)

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {h : ℤ}

def changes (w : ι → Point) (g : ι → ℤ) (i : ι) : Change := ((w i).1,(w i).2,g i)

theorem capacity_bounds (hh : 1 ≤ h)
    (fit : ∀ i ∈ s, Mass h (changes w g i)) : Padded w g s (h*h*h) := by
  have e : Mass h (1,0,0) := by simp [Mass,hh,show 0 ≤ h by omega]
  have f : Mass h (0,1,0) := by simp [Mass,hh,show 0 ≤ h by omega]
  constructor
  · intro i hi
    simpa [volume,changes] using volume_bound e f (fit _ hi)
  · intro i hi j hj
    simpa [volume,changes,sub_eq_add_neg] using volume_bound (fit _ hi) f (fit _ hj)
  · intro i hi j hj
    simpa [volume,changes] using volume_bound e (fit _ hi) (fit _ hj)
  · intro i hi j hj k hk
    simpa only [volume,changes,triple,area] using volume_bound (fit _ hi) (fit _ hj) (fit _ hk)

theorem cube (a : Atom w s) (hh : 1 ≤ h) (fit : ∀ i ∈ s, Mass h (changes w g i)) :
    |∑ i ∈ s, g i| ≤ h*h*h := padded_bound a (capacity_bounds hh fit)

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {h : ℤ} {w : Change}

theorem Mass.nonneg (f : Mass h w) : 0 ≤ h := by have := f.1; omega

theorem Mass.width (f : Mass h w) : |w.1| ≤ h := by
  rw [abs_le]
  have := f.1
  have := f.2
  omega

theorem Mass.neg (f : Mass h w) : Mass h (-w) := by
  simpa only [Mass,Prod.fst_neg,Prod.snd_neg,neg_neg] using And.symm (show _ ∧ _ from f)

theorem Mass.split_nonneg (f : Mass h w) (p : 0 ≤ w.1) :
    ∃ u v : Change, w = u+v ∧ v.1 = 0 ∧ Mass w.1 u ∧ Mass (h-w.1) v := by
  let a := min w.1 (max (-w.2.1) 0)
  let b := min (w.1-a) (max (-w.2.2) 0)
  refine ⟨(w.1,-a,-b),(0,w.2.1+a,w.2.2+b),?_,rfl,?_,?_⟩
  · simp only [Prod.mk_add_mk,add_zero]
    exact Prod.ext rfl (Prod.ext (by dsimp; abel) (by dsimp; abel))
  · simp only [Mass,neg_neg]
    unfold b a
    constructor <;> omega
  · have := f.1
    have := f.2
    simp only [Mass,neg_zero,max_self,zero_add]
    unfold b a
    constructor <;> omega

theorem Mass.split (f : Mass h w) :
    ∃ u v : Change, w = u+v ∧ v.1 = 0 ∧ Mass |w.1| u ∧ Mass (h-|w.1|) v := by
  rcases le_total 0 w.1 with p|q
  · rw [abs_of_nonneg p]
    exact f.split_nonneg p
  · obtain ⟨u,v,e,z,a,b⟩ := f.neg.split_nonneg (neg_nonneg.mpr q)
    rw [abs_of_nonpos q]
    exact ⟨-u,-v,by simpa only [neg_neg,neg_add] using congrArg Neg.neg e,
      by rw [Prod.fst_neg,z,neg_zero],a.neg,b.neg⟩

theorem Linear.distribute {f : Change → ℤ} (l : Linear f) {w u v : Change}
    (e : w = u+v) : f w = f u + f v := by
  obtain ⟨a,b,c,d⟩ := l
  rw [e,d,d,d]
  simp only [Prod.fst_add,Prod.snd_add]
  ring

theorem volume_flat {a b c : Change} (x : a.1 = 0) (y : b.1 = 0) (z : c.1 = 0) :
    volume a b c = 0 := by simp [volume,x,y,z]

theorem slab_product {a b c : Change} {l r : ℤ} (x : Mass h a) (y : Mass l b) (z : Mass r c) :
    |volume a b c| ≤ h*l*r - (h-|a.1|)*(l-|b.1|)*(r-|c.1|) := by
  obtain ⟨u,i,f,i0,u1,i1⟩ := x.split
  obtain ⟨v,j,g,j0,v1,j1⟩ := y.split
  obtain ⟨w,k,t,k0,w1,_⟩ := z.split
  have left := (linear_first b c).distribute f
  have middle := (linear_second i c).distribute g
  have right := (linear_third i j).distribute t
  rw [volume_flat i0 j0 k0,add_zero] at right
  rw [left,middle,right]
  calc
    _ ≤ |volume u b c| + |volume i v c + volume i j w| := abs_add_le _ _
    _ ≤ |a.1| * l*r + ((h-|a.1|)*|b.1| * r + (h-|a.1|)*(l-|b.1|)*|c.1|) :=
      by exact add_le_add (volume_bound u1 y z) ((abs_add_le _ _).trans
        (add_le_add (volume_bound i1 v1 z) (volume_bound i1 j1 w1)))
    _ = _ := by ring

def slab (h k : ℤ) := h*h*h-(h-k)*(h-k)*(h-k)

theorem slab_cap {a b c : Change} {k : ℤ} (hk : k ≤ h)
    (x : Mass h a) (y : Mass h b) (z : Mass h c)
    (i : |a.1| ≤ k) (j : |b.1| ≤ k) (l : |c.1| ≤ k) :
    |volume a b c| ≤ slab h k := by
  refine (slab_product x y z).trans (sub_le_sub_left ?_ _)
  have p : 0 ≤ h-k := by omega
  have u := mul_le_mul (sub_le_sub_left i h) (sub_le_sub_left j h) p (by omega)
  exact mul_le_mul u (sub_le_sub_left l h) p (by
    exact mul_nonneg (by omega) (by omega))

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {h k d m : ℤ}

def stretch (d : ℤ) (a : Change) : Change := (d*a.1,a.2)

theorem stretch_volume (d : ℤ) (a b c : Change) :
    volume (stretch d a) (stretch d b) (stretch d c) = d*volume a b c := by
  unfold volume stretch
  dsimp
  ring

def Narrow (h k d : ℤ) (v : Change) := Mass h (stretch d v) ∧ |(stretch d v).1| ≤ k

theorem narrow_volume {a b c : Change} (p : 0 < d) (r : k ≤ h)
    (x : Narrow h k d a) (y : Narrow h k d b) (z : Narrow h k d c)
    (bound : slab h k ≤ d*m) : |volume a b c| ≤ m := by
  have l := (slab_cap r x.1 y.1 z.1 x.2 y.2 z.2).trans bound
  rw [stretch_volume,abs_mul,abs_of_pos p] at l
  exact le_of_mul_le_mul_left l p

theorem pitch_bounds (p : 0 < d) (l : d ≤ k) (r : k ≤ h)
    (fit : ∀ i ∈ s, Narrow h k d (changes w g i)) (bound : slab h k ≤ d*m) :
    Padded w g s m := by
  have e : Narrow h k d (1,0,0) := by
    simp only [Narrow,Mass,stretch,mul_one,neg_zero,abs_of_pos p]
    constructor <;> omega
  have f : Narrow h k d (0,1,0) := by
    simp only [Narrow,Mass,stretch,mul_zero,neg_zero,abs_zero]
    constructor <;> omega
  constructor
  · intro i hi
    simpa [volume,changes] using narrow_volume p r e f (fit _ hi) bound
  · intro i hi j hj
    simpa [volume,changes,sub_eq_add_neg] using narrow_volume p r (fit _ hi) f (fit _ hj) bound
  · intro i hi j hj
    simpa [volume,changes] using narrow_volume p r e (fit _ hi) (fit _ hj) bound
  · intro i hi j hj k hk
    simpa only [volume,changes,triple,area] using
      narrow_volume p r (fit _ hi) (fit _ hj) (fit _ hk) bound

def shorten (d : ℤ) (w : ι → Point) (i : ι) : Point := ((w i).1/d,(w i).2)

theorem shorten_zero (p : 0 < d) (q : ∀ i ∈ s, d ∣ (w i).1) :
    (∑ i ∈ s, shorten d w i) = 0 ↔ (∑ i ∈ s, w i) = 0 := by
  have e : d*(∑ i ∈ s, (w i).1/d) = (∑ i ∈ s, w i).1 := by
    rw [mul_sum,fst_sum]
    exact sum_congr rfl fun i hi => Int.mul_ediv_cancel' (q i hi)
  rw [Prod.ext_iff,Prod.ext_iff,fst_sum,snd_sum,snd_sum,← e]
  change (∑ i ∈ s, (w i).1/d) = 0 ∧ _ ↔ d*(∑ i ∈ s, (w i).1/d) = 0 ∧ _
  rw [mul_eq_zero,or_iff_right p.ne']
  rfl

theorem pitch_bound (a : Atom w s) (p : 0 < d) (l : d ≤ k) (r : k ≤ h)
    (fit : ∀ i ∈ s, Mass h (changes w g i) ∧ |(w i).1| ≤ k ∧ d ∣ (w i).1)
    (bound : slab h k ≤ d*m) : |∑ i ∈ s, g i| ≤ m := by
  have b : Atom (shorten d w) s :=
    ⟨a.nonempty,(shorten_zero p (fun i hi => (fit i hi).2.2)).mpr a.zero,
      fun t sub n e => a.least _ sub n
        ((shorten_zero p fun i hi => (fit i (sub hi)).2.2).mp e)⟩
  apply padded_bound b (pitch_bounds p l r _ bound)
  intro i hi
  obtain ⟨f,x,y⟩ := fit i hi
  have e : stretch d (changes (shorten d w) g i) = changes w g i := by
    simp only [stretch,changes,shorten,Int.mul_ediv_cancel' y]
  rw [Narrow,e]
  exact ⟨f,x⟩

def pitch (h k : ℤ) := h*h+h*(h-k)+(h-k)*(h-k)

theorem slab_eq (h k : ℤ) : slab h k = k*pitch h k := by unfold slab pitch; ring

theorem pitch_pos (p : 0 < k) (r : k ≤ h) : 0 < pitch h k := by
  have v : 0 < h := by omega
  have u : 0 ≤ h-k := by omega
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos v v)
    (mul_nonneg v.le u)) (mul_nonneg u u)

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {D : ℤ}

def Common (w : ι → Point) (s : Finset ι) (D : ℤ) :=
  ∀ i ∈ s, ∀ j ∈ s, D ∣ area (w i) (w j)

def Suitable (w : ι → Point) (s : Finset ι) (D : ℤ) (z : Point) :=
  ∀ j ∈ s, D ∣ area z (w j)

theorem choose_short (w : ι → Point) (s : Finset ι) (h : 0 < D) :
    ∃ z : Point, 0 < z.1 ∧ Suitable w s D z ∧
      ∀ v : Point, 0 < v.1 → Suitable w s D v → z.1 ≤ v.1 := by
  let P := fun n : ℕ => ∃ z : Point, 0 < z.1 ∧ Suitable w s D z ∧ z.1.toNat = n
  have e : ∃ n, P n := by
    refine ⟨D.toNat,(D,0),h,?_,rfl⟩
    intro j _
    simp [area]
  obtain ⟨z,a,b,c⟩ := Nat.find_spec e
  refine ⟨z,a,b,fun v d f => ?_⟩
  have q := Nat.find_min' e (show P v.1.toNat from ⟨v,d,f,rfl⟩)
  omega

structure Scale (w : ι → Point) (s : Finset ι) (D : ℤ) where
  z : Point
  first : 0 < z.1
  pos : 0 < D
  coord : ∀ i ∈ s, z.1 ∣ (w i).1
  det : Suitable w s D z

theorem scale_exists (h : 0 < D) (b : Common w s D) : Nonempty (Scale w s D) := by
  obtain ⟨z,p,a,least⟩ := choose_short w s h
  refine ⟨⟨z,p,h,?_,a⟩⟩
  intro i hi
  let k := (w i).1 / z.1
  let v := w i - k • z
  have d : Suitable w s D v := by
    intro j hj
    have e : area v (w j) = area (w i) (w j)-k*area z (w j) := by
      simp only [area,v,Prod.fst_sub,Prod.snd_sub,fst_times,snd_times]
      ring
    rw [e]
    exact dvd_sub (b i hi j hj) (dvd_mul_of_dvd_right (a j hj) _)
  have f : v.1 = (w i).1 % z.1 := by
    unfold v k
    rw [Prod.fst_sub,fst_times,mul_comm]
    have := Int.emod_add_mul_ediv (w i).1 z.1
    omega
  have u := Int.emod_lt_of_pos (w i).1 p
  have l := Int.emod_nonneg (w i).1 p.ne'
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra n
  exact (least v (by omega) d).not_gt (by omega)

namespace Scale

variable (F : Scale w s D)

def new (i : ι) : Point := ((w i).1/F.z.1,area F.z (w i)/D)

theorem x {i : ι} (h : i ∈ s) : F.z.1*(F.new i).1 = (w i).1 :=
  Int.mul_ediv_cancel' (F.coord i h)

theorem y {i : ι} (h : i ∈ s) : D*(F.new i).2 = area F.z (w i) :=
  Int.mul_ediv_cancel' (F.det i h)

theorem ratio {i j : ι} (l : i ∈ s) (r : j ∈ s) :
    D*area (F.new i) (F.new j) = area (w i) (w j) := by
  apply mul_left_cancel₀ F.first.ne'
  calc
    _ = (F.z.1*(F.new i).1)*(D*(F.new j).2) -
        (F.z.1*(F.new j).1)*(D*(F.new i).2) := by unfold area; ring
    _ = _ := by rw [F.x l,F.x r,F.y l,F.y r]; unfold area; ring

theorem zero (sub : t ⊆ s) : (∑ i ∈ t, F.new i) = 0 ↔ (∑ i ∈ t, w i) = 0 := by
  have l : F.z.1*(∑ i ∈ t, F.new i).1 = (∑ i ∈ t, w i).1 := by
    rw [fst_sum,fst_sum,mul_sum]
    exact sum_congr rfl fun i hi => F.x (sub hi)
  have r : D*(∑ i ∈ t, F.new i).2 = area F.z (∑ i ∈ t, w i) := by
    rw [snd_sum,mul_sum,area_swap,area_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i hi => (F.y (sub hi)).trans (area_swap _ _)
  generalize (∑ i ∈ t, F.new i) = u at l r ⊢
  generalize (∑ i ∈ t, w i) = v at l r ⊢
  constructor
  · rintro rfl
    have e : v.1 = 0 := l.symm.trans (by simp)
    have f : F.z.1*v.2 = 0 := by simpa [area,e] using r.symm
    exact Prod.ext e ((mul_eq_zero.mp f).resolve_left F.first.ne')
  · rintro rfl
    have e : F.z.1*u.1 = 0 := l
    have f : D*u.2 = 0 := by simpa [area] using r
    exact Prod.ext ((mul_eq_zero.mp e).resolve_left F.first.ne')
      ((mul_eq_zero.mp f).resolve_left F.pos.ne')

theorem lift_atom (a : Atom w t) (sub : t ⊆ s) : Atom F.new t :=
  ⟨a.nonempty,(F.zero sub).mpr a.zero,
    fun r l ne e => a.least r l ne ((F.zero (l.trans sub)).mp e)⟩

theorem lift_rank (rank : Spans w s) : Spans F.new s := by
  obtain ⟨i,hi,j,hj,d⟩ := rank
  refine ⟨i,hi,j,hj,fun e => d ?_⟩
  rw [← F.ratio hi hj,e,mul_zero]

end Scale

end

end QuotaPlane
end

section
open Finset
open scoped Classical
open QuotaMoves

namespace QuotaPlane

noncomputable section

variable {ι : Type*} {s t A B : Finset ι} {w : ι → Point} {g : ι → ℤ}
variable {D M : ℤ}

theorem Scale.price (F : Scale w s D) (b : Bound w g s M) :
    Bound F.new (fun i => D*g i) s M := by
  intro i hi j hj k hk
  have eq : triple F.new (fun i => D*g i) i j k = triple w g i j k := by
    rw [triple,triple,← F.ratio hi hj,← F.ratio hi hk,← F.ratio hj hk]
    ring
  rw [eq]
  exact b i hi j hj k hk

theorem divisor_bound (a : Atom w t) (sub : t ⊆ s) (rank : Spans w s)
    (h : 0 < D) (d : Common w s D) (b : Bound w g s M) :
    D*|∑ i ∈ t, g i| ≤ M := by
  obtain ⟨F⟩ := scale_exists h d
  obtain ⟨i,hi⟩ := a.nonempty
  have l := sub hi
  have pos := (abs_nonneg _).trans (b i l i l i l)
  have e := ambient_bound (F.lift_atom a sub) sub (F.lift_rank rank) (F.price b) pos
  rwa [← mul_sum,abs_mul,abs_of_pos h] at e

def divisor (w : ι → Point) (s : Finset ι) : ℕ :=
  (s ×ˢ s).gcd fun x => (area (w x.1) (w x.2)).natAbs

theorem common_divisor (w : ι → Point) (s : Finset ι) : Common w s (divisor w s) := by
  intro i hi j hj
  rw [Int.natCast_dvd]
  exact gcd_dvd (s := s ×ˢ s) (b := (i,j)) (f := fun x => (area (w x.1) (w x.2)).natAbs) (mem_product.mpr ⟨hi,hj⟩)

theorem positive_divisor (rank : Spans w s) : 0 < (divisor w s : ℤ) := by
  obtain ⟨i,hi,j,hj,d⟩ := rank
  have q := common_divisor w s _ hi _ hj
  by_contra! e
  rw [show (divisor w s : ℤ) = 0 by omega,zero_dvd_iff] at q
  exact d q

theorem determinant_bound (a : Atom w t) (sub : t ⊆ s) (rank : Spans w s)
    (b : Bound w g s M) : (divisor w s : ℤ)*|∑ i ∈ t, g i| ≤ M :=
  divisor_bound a sub rank (positive_divisor rank) (common_divisor w s) b

end

end QuotaPlane
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {p : ι → ℤ}
variable {k m n u v t z : ℤ}

theorem Atom.limit_down (a : Atom p s) (nz : ∀ i ∈ s, p i ≠ 0)
    (lim : ∀ i ∈ s, p i ≤ k) : ((down s p).card : ℤ) ≤ k := by
  have pos := card_pos.mpr (a.both nz).1
  have lower := a.mass
  unfold MassBound weight at lower
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (up s p).card by omega)
  calc
    _ ≤ _ := lower
    _ ≤ ∑ _r ∈ up s p, k := sum_le_sum fun i hi => lim i (mem_filter.mp hi).1
    _ = _ := by simp

theorem Atom.length_symmetric (a : Atom p s) (hk : 2 ≤ k)
    (lim : ∀ i ∈ s, -k ≤ p i ∧ p i ≤ k) : (s.card : ℤ) ≤ 2*k-1 := by
  by_cases inside : ∃ i ∈ s, -k < p i ∧ p i < k
  · have e := a.shorter (by omega : 1 ≤ k) (by omega : 1 ≤ k) lim inside
    omega
  · have nz : ∀ i ∈ s, p i ≠ 0 := by
      intro i hi e
      exact inside ⟨i,hi,by omega,by omega⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := a.both nz
    obtain ⟨u,hp⟩ := mem_filter.mp hi
    obtain ⟨v,hn⟩ := mem_filter.mp hj
    have upBound := lim i u
    have downBound := lim j v
    push Not at inside
    have d : i ≠ j := by rintro rfl; omega
    have o := inside i u (by omega)
    have q : p j = -k := by
      by_contra bad
      have r := inside j v (by omega)
      omega
    rw [a.pair u v d (by omega),card_insert_of_notMem (notMem_singleton.mpr d),card_singleton]
    omega

theorem Atom.rectangle (a : Atom p s) (nz : ∀ i ∈ s, p i ≠ 0) (hk : 2 ≤ k)
    (lim : ∀ i ∈ s, -k ≤ p i ∧ p i ≤ k) :
    1 ≤ ((up s p).card : ℤ) ∧ 1 ≤ ((down s p).card : ℤ) ∧
    ((up s p).card : ℤ) ≤ k ∧ ((down s p).card : ℤ) ≤ k ∧
    (((up s p).card : ℤ) ≤ k-1 ∨ ((down s p).card : ℤ) ≤ k-1) := by
  have pos := card_pos.mpr (a.both nz).1
  have neg := card_pos.mpr (a.both nz).2
  have total := division nz
  have small := a.length_symmetric hk lim
  have right := a.limit_down nz fun i hi => (lim i hi).2
  have left := a.neg.limit_down (k := k) (fun i hi => neg_ne_zero.mpr (nz i hi))
    fun i hi => by have b := lim i hi; omega
  rw [down_neg] at left
  omega

def charge (u v t m n : ℤ) := m*u+n*v-t*(m*n)

def Corners (k u v t z : ℤ) :=
  charge u v t 1 1 ≤ z ∧ charge u v t k 1 ≤ z ∧ charge u v t 1 k ≤ z ∧
  charge u v t (k-1) k ≤ z ∧ charge u v t k (k-1) ≤ z

theorem line_first {a b : ℤ} (lo : a ≤ m) (hi : m ≤ b)
    (l : charge u v t a n ≤ z) (r : charge u v t b n ≤ z) : charge u v t m n ≤ z := by
  unfold charge at *
  rcases le_total (u-t*n) 0 with neg|pos
  · nlinarith only [l,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) neg]
  · nlinarith only [r,mul_nonneg (sub_nonneg.mpr hi) pos]

theorem line_last {a b : ℤ} (lo : a ≤ n) (hi : n ≤ b)
    (l : charge u v t m a ≤ z) (r : charge u v t m b ≤ z) : charge u v t m n ≤ z := by
  unfold charge at *
  rcases le_total (v-t*m) 0 with neg|pos
  · nlinarith only [l,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) neg]
  · nlinarith only [r,mul_nonneg (sub_nonneg.mpr hi) pos]

theorem Corners.upper (bound : Corners k u v t z) (a : 1 ≤ m) (b : 1 ≤ n)
    (c : m ≤ k) (d : n ≤ k) (hole : m ≤ k-1 ∨ n ≤ k-1) :
    charge u v t m n ≤ z := by
  obtain ⟨e,f,g,h,j⟩ := bound
  rcases hole with l|r
  · exact line_last b d (line_first a c e f) (line_first a l g h)
  · exact line_first a c (line_last b d e g) (line_last b r f j)

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {s t : Finset ι} {v : ι → H} {p : ι → G} {g : ι → ℤ}

theorem lift_quantity (a : Atom v s) (h : t ⊆ s) (ne : t.Nonempty)
    (coord : ∀ u ⊆ s, ((∑ i ∈ u, v i) = 0 ↔
      (∑ i ∈ u, p i) = 0 ∧ (∑ i ∈ u, g i) = 0))
    (arrows : ∀ i ∈ t, p i = 0 ∧ g i = -1) :
    ∃ u ⊆ s \ t, Atom p u ∧ (t.card : ℤ) ≤ ∑ i ∈ u, g i := by
  obtain ⟨zp,zg⟩ := (coord s Subset.rfl).mp a.zero
  have vanish : ∀ w ⊆ t, (∑ i ∈ w, p i) = 0 ∧ (∑ i ∈ w, g i) = -(w.card : ℤ) := by
    intro w sub
    refine ⟨sum_eq_zero fun i hi => (arrows i (sub hi)).1,?_⟩
    rw [sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun i hi => (arrows i (sub hi)).2)]
    simp
  obtain ⟨pt,gt⟩ := vanish t Subset.rfl
  have rest := sum_sdiff (f := g) h
  have size := card_pos.mpr ne
  obtain ⟨u,sub,m,good⟩ := profitable (g := g) (remove_zero h zp pt) (by omega)
  refine ⟨u,sub,m,?_⟩
  by_contra! bad
  obtain ⟨w,_,wt,n⟩ := exists_subsuperset_card_eq (empty_subset t)
    (Nat.zero_le (∑ i ∈ u, g i).toNat) (by omega)
  have dis : Disjoint u w :=
    disjoint_left.mpr fun i hi wi => (mem_sdiff.mp (sub hi)).2 (wt wi)
  have us : u ∪ w ⊆ s := union_subset (sub.trans sdiff_subset) (wt.trans h)
  obtain ⟨pw,gw⟩ := vanish w wt
  have full : u ∪ w = s := by
    apply a.least _ us (m.nonempty.mono subset_union_left)
    apply (coord _ us).mpr
    rw [sum_union dis,sum_union dis,m.zero,pw,gw]
    exact ⟨zero_add _,by omega⟩
  have back : t ⊆ w := by
    intro i hi
    have iu : i ∈ u ∪ w := full.symm ▸ h hi
    exact (mem_union.mp iu).resolve_left fun e => (mem_sdiff.mp (sub e)).2 hi
  have le := card_le_card back
  omega

theorem fill_interval {b x : ℤ} (z : ∑ i ∈ s, p i = 0)
    (steps : ∀ u ⊆ s, Atom p u → (∑ i ∈ u, g i) ≤ b+1)
    (left : 0 ≤ x) (right : x ≤ (∑ i ∈ s, g i) + b) :
    ∃ u ⊆ s, (∑ i ∈ u, p i) = 0 ∧ (∑ i ∈ u, g i) ≤ x ∧ x ≤ (∑ i ∈ u, g i)+b := by
  let F := s.powerset.filter fun u => (∑ i ∈ u, p i) = 0 ∧ x ≤ (∑ i ∈ u, g i)+b
  have mem : ∀ u, u ∈ F ↔ u ⊆ s ∧ (∑ i ∈ u, p i) = 0 ∧ x ≤ (∑ i ∈ u, g i)+b := by
    intro u
    simp only [F,mem_filter,mem_powerset]
  obtain ⟨u,hu,small⟩ := exists_min_image F Finset.card
    ⟨s,(mem s).mpr ⟨Subset.rfl,z,right⟩⟩
  obtain ⟨h,zu,hg⟩ := (mem u).mp hu
  refine ⟨u,h,zu,?_,hg⟩
  by_contra! high
  obtain ⟨v,hv,a,_⟩ := profitable zu (left.trans_lt high)
  have step := steps v (hv.trans h) a
  have add := sum_sdiff (f := g) hv
  exact (smaller hv a.nonempty).not_ge (small _ ((mem (u \ v)).mpr
    ⟨sdiff_subset.trans h,remove_zero hv zu a.zero,by omega⟩))

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι X G : Type*} [AddCommGroup G] {s t : Finset ι}

theorem change_sum {x y : ι → X} (h : t ⊆ s) (cost : ι → X → G) :
    (∑ i ∈ s, cost i (t.piecewise y x i)) =
    (∑ i ∈ s, cost i (x i)) + ∑ i ∈ t, (cost i (y i)-cost i (x i)) := by
  have e : (fun i => cost i (t.piecewise y x i)) =
      t.piecewise (fun i => cost i (y i)) (fun i => cost i (x i)) := by
    funext i
    by_cases mem : i ∈ t <;> simp [piecewise,mem]
  change ∑ i ∈ s, (fun i => cost i (t.piecewise y x i)) i = _
  rw [e,sum_piecewise,inter_eq_right.mpr h,sum_sub_distrib,
    ← sum_sdiff (f := fun i => cost i (x i)) h]
  abel

theorem interpolate (x y : ι → X) (outcome : ι → X → G) (gain : ι → X → ℤ)
    {b q : ℤ} (same : (∑ i ∈ s, outcome i (x i)) = ∑ i ∈ s, outcome i (y i))
    (low : (∑ i ∈ s, gain i (x i)) ≤ q) (high : q ≤ (∑ i ∈ s, gain i (y i))+b)
    (step : ∀ u ⊆ s, Atom (fun i => outcome i (y i)-outcome i (x i)) u →
      (∑ i ∈ u, (gain i (y i)-gain i (x i))) ≤ b+1) :
    ∃ z : ι → X, (∀ i, z i = x i ∨ z i = y i) ∧
      (∑ i ∈ s, outcome i (z i)) = (∑ i ∈ s, outcome i (x i)) ∧
      ∃ k : ℤ, 0 ≤ k ∧ k ≤ b ∧ (∑ i ∈ s, gain i (z i))+k = q := by
  obtain ⟨u,sub,zu,lo,hi⟩ := fill_interval (s := s)
    (x := q-∑ i ∈ s, gain i (x i)) (by rw [sum_sub_distrib,same,sub_self]) step
    (by omega) (by rw [sum_sub_distrib]; omega)
  refine ⟨u.piecewise y x,?_,?_,?_⟩
  · intro i
    by_cases mem : i ∈ u <;> simp [piecewise,mem]
  · rw [change_sum sub,zu,add_zero]
  · rw [change_sum sub]
    exact ⟨q-((∑ i ∈ s, gain i (x i)) + ∑ i ∈ u, (gain i (y i)-gain i (x i))),
      by omega,by omega,by omega⟩

theorem scalar_step {p g : ι → ℤ} {a b c : ℤ} (m : Atom p s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 0 ≤ c) (ext : ∀ i ∈ s, -b ≤ p i ∧ p i ≤ a) (one : ∀ i ∈ s, g i ≤ c) :
    (∑ i ∈ s, g i) ≤ (a+b)*c := by
  calc
    _ ≤ ∑ _i ∈ s, c := sum_le_sum one
    _ = (s.card : ℤ)*c := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (m.length ha hb ext) hc

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {p g : ι → ℤ}
variable {k u v a b c z x : ℤ}

def Step (k u v a b c p g : ℤ) :=
  -k ≤ p ∧ p ≤ k ∧
  (0 < p → g ≤ u-a*p) ∧ (p < 0 → g ≤ v+b*p) ∧ (p = 0 → g ≤ c)

def Guard (k u v a b c z : ℤ) := c ≤ z ∧ Corners k u v (a+b) z

theorem Atom.cost (h : Atom p s) (nz : ∀ i ∈ s, p i ≠ 0)
    (terms : ∀ i ∈ s, Step k u v a b c (p i) (g i)) :
    (∑ i ∈ s, g i) ≤ (up s p).card*u+(down s p).card*v-(a+b)*weight s p := by
  have split : (∑ i ∈ s, g i) = (∑ i ∈ up s p, g i)+(∑ i ∈ down s p, g i) := by
    rw [up,down,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have n := nz i hi
    split_ifs <;> omega
  have upper : (∑ i ∈ up s p, g i) ≤ ∑ i ∈ up s p, (u-a*p i) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨i0,pos⟩ := mem_filter.mp hi
    exact (terms i i0).2.2.1 pos
  have lower : (∑ i ∈ down s p, g i) ≤ ∑ i ∈ down s p, (v+b*p i) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨i0,neg⟩ := mem_filter.mp hi
    exact (terms i i0).2.2.2.1 neg
  have opposite := h.weight_neg
  rw [weight,up_neg,sum_neg_distrib] at opposite
  rw [split]
  refine (add_le_add upper lower).trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,neg_eq_iff_eq_neg.mp opposite,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold weight
  ring

theorem Atom.price (h : Atom p s) (hk : 2 ≤ k) (tax : 0 ≤ a+b)
    (terms : ∀ i ∈ s, Step k u v a b c (p i) (g i))
    (bound : Guard k u v a b c z) : (∑ i ∈ s, g i) ≤ z := by
  by_cases nz : ∀ i ∈ s, p i ≠ 0
  · obtain ⟨r,w,y,l,hole⟩ := h.rectangle nz hk
      fun i hi => ⟨(terms i hi).1,(terms i hi).2.1⟩
    have factor := mul_le_mul_of_nonneg_left
      (show ((up s p).card : ℤ)*(down s p).card ≤ weight s p from h.mass) tax
    exact (h.cost nz terms).trans ((sub_le_sub_left factor _).trans (bound.2.upper r w y l hole))
  · push Not at nz
    obtain ⟨i,hi,zero⟩ := nz
    rw [h.single hi zero,sum_singleton]
    exact ((terms i hi).2.2.2.2 zero).trans bound.1

theorem guarded_fill (hk : 2 ≤ k) (tax : 0 ≤ a+b)
    (terms : ∀ i ∈ s, Step k u v a b c (p i) (g i))
    (bound : Guard k u v a b c (z+1)) (zero : ∑ i ∈ s, p i = 0)
    (left : 0 ≤ x) (right : x ≤ (∑ i ∈ s, g i)+z) :
    ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z :=
  fill_interval zero (fun _ sub h => h.price hk tax (fun i hi => terms i (sub hi)) bound)
    left right

def Enough (k u v a b c z : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (p g : ι → ℤ),
    (∀ i ∈ s, Step k u v a b c (p i) (g i)) →
    (∑ i ∈ s, p i) = 0 → ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
    ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z

theorem Enough.necessary (e : Enough k u v a b c z) (pos : 0 ≤ z)
    {ι : Type} {s : Finset ι} {p g : ι → ℤ} (h : Atom p s)
    (terms : ∀ i ∈ s, Step k u v a b c (p i) (g i)) :
    (∑ i ∈ s, g i) ≤ z+1 := by
  by_contra! big
  obtain ⟨t,sub,zero,low,high⟩ := e ι s p g terms h.zero (z+1) (by omega) (by omega)
  rcases t.eq_empty_or_nonempty with empty|ne
  · rw [empty,sum_empty] at high
    omega
  · rw [h.least _ sub ne zero] at low
    omega

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {k m n u v a b c z : ℤ}

def signs (u v i : ℤ) := if 0 ≤ i then u else v

theorem signs_sum (t : Finset ℤ) (u v : ℤ) :
    (∑ i ∈ t, signs u v i) =
      ((t.filter fun i => 0 ≤ i).card : ℤ)*u+((t.filter fun i => ¬0 ≤ i).card : ℤ)*v := by
  unfold signs
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]

theorem halves (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((((Ico (-n) m).filter fun i => 0 ≤ i).card : ℤ) = m) ∧
    ((((Ico (-n) m).filter fun i => ¬0 ≤ i).card : ℤ) = n) := by
  have l : ((Ico (-n) m).filter fun i => 0 ≤ i) = Ico 0 m := by
    ext i
    simp only [mem_filter,mem_Ico]
    omega
  have r : ((Ico (-n) m).filter fun i => ¬0 ≤ i) = Ico (-n) 0 := by
    ext i
    simp only [mem_filter,mem_Ico]
    omega
  rw [l,r,Int.card_Ico,Int.card_Ico]
  omega

theorem sides (hm : 1 ≤ m) (hn : 1 ≤ n) (u v : ℤ) :
    (∑ i ∈ Ico (-n) m, signs u v i) = m*u+n*v := by
  obtain ⟨l,r⟩ := halves hm hn
  rw [signs_sum,l,r]

theorem two_signs (hm : 1 ≤ m) (hn : 1 ≤ n) (cop : IsCoprime m n) :
    Atom (signs n (-m)) (Ico (-n) m) := by
  refine ⟨⟨0,mem_Ico.mpr ⟨by omega,by omega⟩⟩,by rw [sides hm hn]; ring,?_⟩
  intro t sub ne zero
  let x := ((t.filter fun i => 0 ≤ i).card : ℤ)
  let y := ((t.filter fun i => ¬0 ≤ i).card : ℤ)
  rw [signs_sum] at zero
  change x*n+y*(-m) = 0 at zero
  have cross : n*x=m*y := by nlinarith only [zero]
  have count := card_filter_add_card_filter_not (s := t) (fun i => 0 ≤ i)
  have total : x+y = t.card := by unfold x y; omega
  have pos := card_pos.mpr ne
  have px : 0 < x := by
    by_contra! bad
    have e : x = 0 := le_antisymm bad (by unfold x; omega)
    rw [e,mul_zero] at cross
    have zeroY := Int.eq_of_mul_eq_mul_left (show m ≠ 0 by omega)
      (cross.symm.trans (mul_zero m).symm)
    omega
  have py : 0 < y := by
    by_contra! bad
    have e : y = 0 := le_antisymm bad (by unfold y; omega)
    rw [e,mul_zero] at cross
    have zeroX := Int.eq_of_mul_eq_mul_left (show n ≠ 0 by omega)
      (cross.trans (mul_zero n).symm)
    omega
  have xl := Int.le_of_dvd px (cop.dvd_of_dvd_mul_left ⟨y,cross⟩)
  have yl := Int.le_of_dvd py (cop.symm.dvd_of_dvd_mul_left ⟨x,cross.symm⟩)
  apply eq_of_subset_of_card_le sub
  rw [Int.card_Ico]
  omega

theorem Enough.corner (e : Enough k u v a b c z) (hz : 0 ≤ z)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (ml : m ≤ k) (nl : n ≤ k) (cop : IsCoprime m n) :
    charge u v (a+b) m n ≤ z+1 := by
  have h := e.necessary (g := signs (u-a*n) (v-b*m)) hz (two_signs hm hn cop) (by
    intro i _
    unfold Step signs
    split_ifs
    · omega
    · rw [mul_neg,mul_neg]; omega)
  rw [sides hm hn] at h
  unfold charge
  nlinarith only [h]

theorem Enough.guard (e : Enough k u v a b c z) (hk : 2 ≤ k) (hz : 0 ≤ z) :
    Guard k u v a b c (z+1) := by
  have one : Atom (fun _ : ℕ => (0:ℤ)) {0} := by
    refine ⟨singleton_nonempty _,sum_const_zero,?_⟩
    intro t sub ne _
    apply eq_of_subset_of_card_le sub
    rw [card_singleton]
    exact card_pos.mpr ne
  have cost := e.necessary (g := fun _ => c) hz one (fun _ _ => by unfold Step; omega)
  rw [sum_singleton] at cost
  refine ⟨cost,?_⟩
  unfold Corners
  refine ⟨e.corner hz ?_ ?_ ?_ ?_ ⟨1,0,by ring⟩,
    e.corner hz ?_ ?_ ?_ ?_ ⟨0,1,by ring⟩,
    e.corner hz ?_ ?_ ?_ ?_ ⟨1,0,by ring⟩,
    e.corner hz ?_ ?_ ?_ ?_ ⟨-1,1,by ring⟩,
    e.corner hz ?_ ?_ ?_ ?_ ⟨1,-1,by ring⟩⟩ <;> omega

theorem sharp_price (hk : 2 ≤ k) (hz : 0 ≤ z) (tax : 0 ≤ a+b) :
    Enough k u v a b c z ↔ Guard k u v a b c (z+1) := by
  refine ⟨fun e => e.guard hk hz,?_⟩
  intro bound ι s p g terms zero _ left right
  exact guarded_fill hk tax terms bound zero left right

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {h k z : ℤ}

def diameter (h k : ℤ) := (2*k-1)*h-k*(k-1)

def Fits (h : ℤ) (x : ℤ × ℤ) := 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 ≤ h

def Adjacent (k : ℤ) (x y : ℤ × ℤ) := -k ≤ y.1-x.1 ∧ y.1-x.1 ≤ k

theorem Fits.price {x y : ℤ × ℤ} (f : Fits h x) (r : Fits h y) (d : Adjacent k x y) :
    Step k h h 1 0 h (y.1-x.1) (y.2-x.2) := by
  unfold Fits at f r
  unfold Adjacent at d
  unfold Step
  rw [one_mul,zero_mul]
  omega

theorem simplex_guard (hk : 2 ≤ k) (kh : k ≤ h) :
    Guard k h h 1 0 h (diameter h k) := by
  have left := mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ h-k by omega)
  have right := mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ h-k by omega)
  have pos := mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ h by omega)
  unfold Guard Corners charge diameter
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem Guard.raise {u v a b c x y : ℤ} (bnd : Guard k u v a b c x) (le : x ≤ y) :
    Guard k u v a b c y := by
  unfold Guard Corners at *
  omega

theorem simplex_fill (hk : 2 ≤ k) (kh : k ≤ h) (width : diameter h k ≤ z+1)
    (x y : ι → ℤ × ℤ) (tables : ∀ i ∈ s, Fits h (x i) ∧ Fits h (y i) ∧ Adjacent k (x i) (y i))
    (balanced : (∑ i ∈ s, (x i).1) = ∑ i ∈ s, (y i).1)
    {q : ℤ} (lo : (∑ i ∈ s, (x i).2) ≤ q) (hi : q ≤ (∑ i ∈ s, (y i).2)+z) :
    ∃ r : ι → ℤ × ℤ, (∀ i, r i = x i ∨ r i = y i) ∧
      (∑ i ∈ s, (r i).1) = (∑ i ∈ s, (x i).1) ∧
      ∃ b : ℤ, 0 ≤ b ∧ b ≤ z ∧ (∑ i ∈ s, (r i).2)+b = q := by
  apply interpolate x y (fun _ r => r.1) (fun _ r => r.2) balanced lo hi
  intro t sub atom
  refine atom.price hk (by decide : (0:ℤ) ≤ 1+0) ?_ ((simplex_guard hk kh).raise width)
  intro i mem
  obtain ⟨f,g,d⟩ := tables i (sub mem)
  exact f.price g d

def before (d : ℤ) : ℤ × ℤ := (max (-d) 0,0)
def after (h d : ℤ) : ℤ × ℤ := (max d 0,h-max d 0)

theorem extremal_row {p : ℤ} (d : -k ≤ p ∧ p ≤ k) (kh : k ≤ h) :
    Fits h (before p) ∧ Fits h (after h p) ∧ Adjacent k (before p) (after h p) ∧
    (after h p).1-(before p).1 = p ∧ (after h p).2-(before p).2 = h-max p 0 := by
  simp only [Fits,Adjacent,before,after]
  omega

def FullInterval (h k z : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (x y : ι → ℤ × ℤ),
    (∀ i ∈ s, Fits h (x i) ∧ Fits h (y i) ∧ Adjacent k (x i) (y i)) →
    (∑ i ∈ s, (x i).1) = (∑ i ∈ s, (y i).1) →
    ∀ q : ℤ, (∑ i ∈ s, (x i).2) ≤ q → q ≤ (∑ i ∈ s, (y i).2)+z →
    ∃ r : ι → ℤ × ℤ, (∀ i, r i = x i ∨ r i = y i) ∧
      (∑ i ∈ s, (r i).1) = (∑ i ∈ s, (x i).1) ∧
      ∃ b : ℤ, 0 ≤ b ∧ b ≤ z ∧ (∑ i ∈ s, (r i).2)+b = q

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {h k z : ℤ}

theorem choices {ι X : Type*} {x y r : ι → X} (s : Finset ι)
    (pick : ∀ i, r i = x i ∨ r i = y i) :
    ∃ t ⊆ s, ∀ i ∈ s, r i = t.piecewise y x i := by
  refine ⟨s.filter (fun i => r i = y i),filter_subset _ _,?_⟩
  intro i hi
  by_cases e : r i = y i
  · rw [piecewise,ite_eq_left (mem_filter.mpr ⟨hi,e⟩),e]
  · have no : i ∉ s.filter (fun j => r j = y j) := fun ht => e (mem_filter.mp ht).2
    rw [piecewise,ite_eq_right no]
    exact (pick i).resolve_right e

theorem FullInterval.test (f : FullInterval h k z) (kh : k ≤ h) (hz : 0 ≤ z)
    {ι : Type} {s : Finset ι} {p : ι → ℤ} (a : Atom p s)
    (lim : ∀ i ∈ s, -k ≤ p i ∧ p i ≤ k) :
    (∑ i ∈ s, (h-max (p i) 0)) ≤ z+1 := by
  let x := fun i => before (p i)
  let y := fun i => after h (p i)
  have terms : ∀ i ∈ s, Fits h (x i) ∧ Fits h (y i) ∧ Adjacent k (x i) (y i) := by
    intro i hi
    obtain ⟨l,r,u,_⟩ := extremal_row (lim i hi) kh
    exact ⟨l,r,u⟩
  have diff : ∀ i ∈ s, (y i).1-(x i).1 = p i :=
    fun i hi => (extremal_row (lim i hi) kh).2.2.2.1
  have eq : (∑ i ∈ s, (x i).1) = ∑ i ∈ s, (y i).1 := by
    have e := sum_congr (s₁ := s) rfl diff
    rw [sum_sub_distrib,a.zero] at e
    omega
  have low : (∑ i ∈ s, (x i).2) = 0 := by simp [x,before]
  by_contra! far
  have high : z+1 ≤ (∑ i ∈ s, (y i).2)+z := by
    change z+1 ≤ (∑ i ∈ s, (h-max (p i) 0))+z
    omega
  obtain ⟨r,pick,bal,b,blo,bhi,cost⟩ := f ι s x y terms eq (z+1) (by omega) high
  obtain ⟨t,sub,ht⟩ := choices s pick
  have coord := sum_congr (s₁ := s) rfl fun i hi => congrArg Prod.fst (ht i hi)
  have cash := sum_congr (s₁ := s) rfl fun i hi => congrArg Prod.snd (ht i hi)
  have ep := change_sum (x := x) (y := y) sub (fun _ r => r.1)
  have eg := change_sum (x := x) (y := y) sub (fun _ r => r.2)
  have zero : (∑ i ∈ t, p i) = 0 := by
    rw [← sum_congr (s₁ := t) rfl (fun i hi => diff i (sub hi))]
    omega
  rw [← cash] at eg
  rcases t.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty] at eg
    omega
  · rw [a.least t sub ne zero,sum_sub_distrib] at eg
    have greater : z+1 < ∑ i ∈ s, (y i).2 := far
    omega

theorem witness_sum {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : ℤ) :
    (∑ i ∈ Ico (-n) m, (h-max (signs n (-m) i) 0)) = m*(h-n)+n*h := by
  refine Eq.trans ?_ (sides hm hn (h-n) h)
  apply sum_congr rfl
  intro i _
  unfold signs
  split_ifs <;> omega

theorem sharp_simplex (hk : 2 ≤ k) (kh : k ≤ h) (hz : 0 ≤ z) :
    FullInterval h k z ↔ diameter h k ≤ z+1 := by
  constructor
  · intro e
    have bd : 1 ≤ k-1 := by omega
    have pos : 1 ≤ k := by omega
    have atom := two_signs bd pos ⟨-1,1,by ring⟩
    have bound := e.test kh hz atom (by intro i _; unfold signs; split_ifs <;> omega)
    rw [witness_sum bd pos] at bound
    unfold diameter
    nlinarith only [bound]
  · intro bound ι s x y rows same _ lo hi
    exact simplex_fill hk kh bound x y rows same lo hi

theorem square (hh : 2 ≤ h) (hz : 0 ≤ z) :
    FullInterval h h z ↔ h*h ≤ z+1 := by
  rw [sharp_simplex hh le_rfl hz,show diameter h h = h*h by unfold diameter; ring]

theorem capacity_four :
    FullInterval 4 3 13 ∧ ¬ FullInterval 4 3 12 := by
  rw [sharp_simplex (by decide) (by decide) (by decide),
    sharp_simplex (by decide) (by decide) (by decide)]
  decide

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {p g : ι → ℤ} {h z : ℤ}

theorem Atom.unit_price {u v a b c : ℤ} (atom : Atom p s)
    (terms : ∀ i ∈ s, Step 1 u v a b c (p i) (g i))
    (zero : c ≤ z) (two : u+v-(a+b) ≤ z) : (∑ i ∈ s, g i) ≤ z := by
  by_cases nz : ∀ i ∈ s, p i ≠ 0
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := atom.both nz
    obtain ⟨ui,pi⟩ := mem_filter.mp hi
    obtain ⟨uj,pj⟩ := mem_filter.mp hj
    have di := terms i ui
    have dj := terms j uj
    have pos : p i = 1 := by unfold Step at di; omega
    have neg : p j = -1 := by unfold Step at dj; omega
    have gi := di.2.2.1 pi
    have gj := dj.2.2.2.1 pj
    rw [pos,mul_one] at gi
    rw [neg,mul_neg,mul_one] at gj
    have d : i ≠ j := by rintro rfl; omega
    rw [atom.pair ui uj d (by omega),sum_insert (notMem_singleton.mpr d),sum_singleton]
    omega
  · push Not at nz
    obtain ⟨i,hi,e⟩ := nz
    rw [atom.single hi e,sum_singleton]
    exact ((terms i hi).2.2.2.2 e).trans zero

theorem sharp_unit (hh : 1 ≤ h) (hz : 0 ≤ z) : FullInterval h 1 z ↔ 2*h-1 ≤ z+1 := by
  constructor
  · intro e
    have one : (1:ℤ) ≤ 1 := le_rfl
    have atom := two_signs one one ⟨1,0,by ring⟩
    have bound := e.test hh hz atom (by intro i _; unfold signs; split_ifs <;> omega)
    rw [witness_sum one one] at bound
    omega
  · intro bnd α t x y rows same q lo hi
    apply interpolate x y (fun _ r => r.1) (fun _ r => r.2) same lo hi
    intro w sub atom
    refine atom.unit_price (u := h) (v := h) (a := 1) (b := 0) (c := h) ?_ (by omega) (by omega)
    intro i mem
    obtain ⟨f,r,d⟩ := rows i (sub mem)
    exact f.price r d

theorem sharp_constant (hh : 0 ≤ h) (hz : 0 ≤ z) : FullInterval h 0 z ↔ h ≤ z+1 := by
  constructor
  · intro e
    have one : Atom (fun _ : ℕ => (0:ℤ)) {0} := by
      refine ⟨singleton_nonempty _,sum_const_zero,?_⟩
      intro t sub ne _
      apply eq_of_subset_of_card_le sub
      rw [card_singleton]
      exact card_pos.mpr ne
    have bound := e.test hh hz one (by intro i _; omega)
    simpa using bound
  · intro bnd α t x y rows same q lo hi
    apply interpolate x y (fun _ r => r.1) (fun _ r => r.2) same lo hi
    intro w sub atom
    obtain ⟨i,mem⟩ := atom.nonempty
    obtain ⟨f,r,d⟩ := rows i (sub mem)
    unfold Adjacent at d
    unfold Fits at f r
    rw [atom.single mem (by omega),sum_singleton]
    omega

theorem Atom.square_price (atom : Atom p s) (hh : 1 ≤ h)
    (terms : ∀ i ∈ s, Step h h h 1 0 h (p i) (g i)) :
    (∑ i ∈ s, g i) ≤ h*h := by
  by_cases big : 2 ≤ h
  · have bnd := simplex_guard big le_rfl
    rw [show diameter h h = h*h by unfold diameter; ring] at bnd
    exact atom.price big (by decide : (0:ℤ) ≤ 1+0) terms bnd
  · have e : h = 1 := by omega
    subst h
    exact atom.unit_price terms (by decide) (by decide)

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {R : G → ℤ → Prop} {z w h : ℤ} {d : ℕ}

def Limit (R : G → ℤ → Prop) (w : ℤ) :=
  ∀ (ι : Type) (s : Finset ι) (p : ι → G) (g : ι → ℤ),
    Atom p s → (∀ i ∈ s, R (p i) (g i)) → (∑ i ∈ s, g i) ≤ w

def Realizes (R : G → ℤ → Prop) (w : ℤ) :=
  ∃ (ι : Type) (s : Finset ι) (p : ι → G) (g : ι → ℤ),
    Atom p s ∧ (∀ i ∈ s, R (p i) (g i)) ∧ (∑ i ∈ s, g i) = w

def Fills (R : G → ℤ → Prop) (z : ℤ) :=
  ∀ (ι : Type) (s : Finset ι) (p : ι → G) (g : ι → ℤ),
    (∀ i ∈ s, R (p i) (g i)) → (∑ i ∈ s, p i) = 0 →
    ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
    ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z

theorem fills_iff_limit (hz : 0 ≤ z) : Fills R z ↔ Limit R (z+1) := by
  constructor
  · intro e ι s p g a legal
    by_contra! big
    obtain ⟨t,sub,zero,low,high⟩ := e ι s p g legal a.zero (z+1) (by omega) (by omega)
    rcases t.eq_empty_or_nonempty with empty|ne
    · rw [empty,sum_empty] at high
      omega
    · rw [a.least _ sub ne zero] at low
      omega
  · intro e ι s p g legal zero _ lo hi
    exact fill_interval zero (fun t sub a => e ι t p g a fun i mem => legal i (sub mem)) lo hi

theorem threshold (hz : 0 ≤ z) (top : Limit R w) (actual : Realizes R w) :
    Fills R z ↔ w ≤ z+1 := by
  rw [fills_iff_limit hz]
  constructor
  · intro lim
    obtain ⟨ι,s,p,g,atom,legal,e⟩ := actual
    exact e ▸ lim ι s p g atom legal
  · exact fun le ι s p g atom legal => (top ι s p g atom legal).trans le

theorem Limit.tag (bound : Limit R w) (hw : 0 ≤ w) (label : Cap H d) :
    Limit (fun v : G × H => R v.1) (d*w) := by
  intro ι s v g atom legal
  let p := fun i => (v i).1
  let q := fun i => (v i).2
  have a : Atom (fun i => (p i,q i)) s := atom
  exact a.multiply (label _) hw fun t sub m => bound _ t p g m fun i hi => legal i (sub hi)

def Budget (P : G → ℤ) (h : ℤ) (v : G) (g : ℤ) :=
  P v + max g 0 ≤ h ∧ P (-v) + max (-g) 0 ≤ h

def increase (P : G → ℤ) (v : ℤ × G) := max v.1 0 + P v.2

def neutral (G : Type) (_ : G) : ℤ := 0

theorem limit_none (label : Cap G d) (hh : 0 ≤ h) :
    Limit (Budget (neutral G) h) (d*h) := by
  intro ι s p g atom legal
  have size := label _ _ _ atom
  calc
    _ ≤ ∑ _i ∈ s, h := sum_le_sum fun i hi => by
      have u := (legal i hi).1
      unfold neutral at u
      omega
    _ = (s.card : ℤ)*h := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) hh

theorem limit_one (label : Cap G d) (hh : 1 ≤ h) :
    Limit (Budget (increase (neutral G)) h) (d*(h*h)) := by
  have bound : Limit (fun p : ℤ => Step h h h 1 0 h p) (h*h) :=
    fun _ _ _ _ a terms => a.square_price hh terms
  have z := bound.tag (mul_self_nonneg h) label
  intro ι s p g atom legal
  apply z _ _ _ _ atom
  intro i hi
  have v := legal i hi
  simp only [Budget,increase,neutral,Prod.fst_neg] at v
  change Step h h h 1 0 h (p i).1 (g i)
  rw [Step,one_mul,zero_mul]
  omega

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G : Type} [AddCommGroup G] {s : Finset ι}
variable {p : ι → G} {g : ι → ℤ} {h w z : ℤ} {d : ℕ}

def bridge (p : ι → G) (g : ι → ℤ) : ι ⊕ ℕ → ℤ × G :=
  Sum.elim (fun i => (g i,p i)) (fun _ => (-1,0))

theorem bridge_sum (p : ι → G) (g : ι → ℤ) (s : Finset ι) (r : Finset ℕ) :
    (∑ i ∈ s.disjSum r, bridge p g i) = ((∑ i ∈ s, g i)-r.card,∑ i ∈ s, p i) := by
  rw [sum_disjSum]
  change (∑ i ∈ s, (g i,p i))+(∑ _i ∈ r, ((-1:ℤ),(0:G))) = _
  rw [sum_pairs,sum_pairs,Prod.mk_add_mk]
  simp [sub_eq_add_neg]

theorem Atom.boost (a : Atom p s) {r : Finset ℕ} (amount : (∑ i ∈ s, g i) = r.card) :
    Atom (bridge p g) (s.disjSum r) := by
  obtain ⟨i,hi⟩ := a.nonempty
  refine ⟨⟨Sum.inl i,inl_mem_disjSum.mpr hi⟩,?_,?_⟩
  · rw [bridge_sum,amount,a.zero,sub_self]
    rfl
  intro t sub ne zero
  have left : t.toLeft ⊆ s :=
    fun _ mem => inl_mem_disjSum.mp (sub (mem_toLeft.mp mem))
  have right : t.toRight ⊆ r :=
    fun _ mem => inr_mem_disjSum.mp (sub (mem_toRight.mp mem))
  rw [← toLeft_disjSum_toRight (u := t),bridge_sum,Prod.ext_iff] at zero
  change _- _ = (0:ℤ) ∧ (∑ i ∈ t.toLeft, p i) = 0 at zero
  have count := card_disjSum t.toLeft t.toRight
  rw [toLeft_disjSum_toRight] at count
  have size := card_pos.mpr ne
  rcases t.toLeft.eq_empty_or_nonempty with e|non
  · rw [e,sum_empty] at zero
    rw [e,card_empty] at count
    omega
  · have full := a.least _ left non zero.2
    rw [full,amount] at zero
    have allR := eq_of_subset_of_card_le right (by omega)
    rw [← toLeft_disjSum_toRight (u := t),full,allR]

theorem Realizes.boost {P : G → ℤ} (witness : Realizes (Budget P h) w)
    (hw : 0 ≤ w) (hh : 1 ≤ h) (base : P 0 = 0) :
    Realizes (Budget (increase P) h) (w*h) := by
  obtain ⟨ι,s,p,g,atom,legal,cost⟩ := witness
  let r := range w.toNat
  have len : (r.card : ℤ) = w := by simp [r,hw]
  let f : ι ⊕ ℕ → ℤ := Sum.elim (fun _ => 0) (fun _ => h)
  refine ⟨ι ⊕ ℕ,s.disjSum r,bridge p g,f,atom.boost (cost.trans len.symm),?_,?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩|⟨j,_,rfl⟩
    · change Budget (increase P) h (g j,p j) 0
      have bnd := legal j hj
      simp only [Budget,increase,Prod.fst_neg,Prod.snd_neg] at *
      omega
    · change Budget (increase P) h (-1,0) h
      simp only [Budget,increase,Prod.fst_neg,Prod.snd_neg,neg_zero,base]
      omega
  · rw [sum_disjSum]
    change (∑ _i ∈ s, (0:ℤ))+(∑ _i ∈ r, h) = _
    rw [sum_const_zero,zero_add,sum_const,nsmul_eq_mul,len]

theorem realize_none (hit : Attained G d) (hh : 0 ≤ h) :
    Realizes (Budget (neutral G) h) (d*h) := by
  obtain ⟨α,t,v,a,eq⟩ := hit
  refine ⟨α,t,v,fun _ => h,a,?_,?_⟩
  · intro i _
    change Budget (neutral G) h (v i) h
    unfold Budget neutral
    omega
  · rw [sum_const,nsmul_eq_mul,eq]

theorem realize_one (hit : Attained G d) (hh : 1 ≤ h) :
    Realizes (Budget (increase (neutral G)) h) (d*(h*h)) := by
  rw [← mul_assoc]
  exact (realize_none hit (by omega : 0 ≤ h)).boost
    (mul_nonneg (by omega) (by omega)) hh rfl

theorem realize_two (hit : Attained G d) (hh : 1 ≤ h) :
    Realizes (Budget (increase (increase (neutral G))) h) (d*(h*h*h)) := by
  rw [← mul_assoc]
  exact (realize_one hit hh).boost (mul_nonneg (by omega) (mul_self_nonneg h)) hh
    (by simp [increase,neutral])

theorem exact_one (cap : Cap G d) (hit : Attained G d) (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Budget (increase (neutral G)) h) z ↔ d*(h*h) ≤ z+1 :=
  threshold hz (limit_one cap hh) (realize_one hit hh)

theorem cyclic_one (d : ℕ) [NeZero d] (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Budget (increase (neutral (ZMod d))) h) z ↔ d*(h*h) ≤ z+1 :=
  exact_one (cyclic_cap d) (cyclic_attained d) hh hz

end

end QuotaMoves
end

section
open Finset QuotaPlane
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G : Type} [AddCommGroup G] {h z : ℤ} {d : ℕ}
variable {p : ι → ℤ × ℤ × G} {s : Finset ι}

def regroup (p : ι → ℤ × ℤ × G) (i : ι) : Point × G :=
  (((p i).1,(p i).2.1),(p i).2.2)

theorem regroup_zero (p : ι → ℤ × ℤ × G) (s : Finset ι) :
    (∑ i ∈ s, regroup p i) = 0 ↔ (∑ i ∈ s, p i) = 0 := by
  let x := fun i => (p i).1
  let y := fun i => (p i).2.1
  let q := fun i => (p i).2.2
  change (∑ i ∈ s, ((x i,y i),q i)) = 0 ↔ (∑ i ∈ s, (x i,(y i,q i))) = 0
  simp only [pair_zero,and_assoc]

theorem Atom.regrouped (a : Atom p s) : Atom (regroup p) s :=
  ⟨a.nonempty,(regroup_zero p s).mpr a.zero,
    fun t sub n e => a.least _ sub n ((regroup_zero p t).mp e)⟩

theorem limit_two (cap : Cap G d) (hh : 1 ≤ h) :
    Limit (Budget (increase (increase (neutral G))) h) (d*(h*h*h)) := by
  let R := fun w : Point => fun g : ℤ => Mass h (w.1,w.2,g)
  have b : Limit R (h*h*h) := by
    intro ι s w g a l
    exact (le_abs_self _).trans (cube a hh l)
  have top := b.tag (mul_nonneg (mul_self_nonneg h) (by omega)) cap
  intro ι s p g a legal
  apply top ι s (regroup p) g a.regrouped
  intro i hi
  have e := legal _ hi
  simp only [Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg,add_zero] at e
  exact e

theorem exact_two (cap : Cap G d) (hit : Attained G d) (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Budget (increase (increase (neutral G))) h) z ↔ d*(h*h*h) ≤ z+1 :=
  threshold hz (limit_two cap hh) (realize_two hit hh)

theorem cyclic_two (d : ℕ) [NeZero d] (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Budget (increase (increase (neutral (ZMod d)))) h) z ↔ d*(h*h*h) ≤ z+1 :=
  exact_two (cyclic_cap d) (cyclic_attained d) hh hz

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaPlane

namespace QuotaMoves

noncomputable section

variable {G : Type} [AddCommGroup G] {h k r w z : ℤ} {d : ℕ}

def Stride (G : Type) [AddCommGroup G] (h k r : ℤ) (p : ℤ × ℤ × G) (g : ℤ) :=
  Budget (increase (increase (neutral G))) h p g ∧ |p.1| ≤ k ∧ r ∣ p.1

theorem stride_limit (cap : Cap G d) (p : 0 < r) (l : r ≤ k) (u : k ≤ h)
    (b : slab h k ≤ r*w) : Limit (Stride G h k r) (d*w) := by
  let R := fun v : Point => fun g : ℤ =>
    Mass h (v.1,v.2,g) ∧ |v.1| ≤ k ∧ r ∣ v.1
  have h0 : 0 ≤ w := by
    have k0 : 0 < k := by omega
    rw [slab_eq] at b
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact (mul_pos k0 (pitch_pos k0 u)).le.trans b) p
  have i : Limit R w := fun _ _ _ _ a f =>
    (le_abs_self _).trans (pitch_bound a p l u f b)
  have top := i.tag h0 cap
  intro ι s v g a legal
  apply top ι s (regroup v) g a.regrouped
  intro j hj
  have e := legal _ hj
  simp only [Stride,Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg,add_zero] at e
  exact e

theorem slab_limit (cap : Cap G d) (l : 1 ≤ k) (u : k ≤ h) :
    Limit (Stride G h k 1) (d*slab h k) := stride_limit cap (by omega) l u (by rw [one_mul])

theorem pitch_limit (cap : Cap G d) (p : 0 < k) (u : k ≤ h) :
    Limit (Stride G h k k) (d*pitch h k) := stride_limit cap p le_rfl u (slab_eq _ _).le

theorem slab_fills (cap : Cap G d) (l : 1 ≤ k) (u : k ≤ h) (hz : 0 ≤ z)
    (e : (d : ℤ)*slab h k ≤ z+1) : Fills (Stride G h k 1) z :=
  (fills_iff_limit hz).mpr fun _ _ _ _ a f => (slab_limit cap l u _ _ _ _ a f).trans e

theorem pitch_fills (cap : Cap G d) (p : 0 < k) (u : k ≤ h) (hz : 0 ≤ z)
    (e : (d : ℤ)*pitch h k ≤ z+1) : Fills (Stride G h k k) z :=
  (fills_iff_limit hz).mpr fun _ _ _ _ a f => (pitch_limit cap p u _ _ _ _ a f).trans e

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {m n a b k u v c z : ℤ} {d : ℕ}

def series (d : ℕ) (m n : ℤ) := Ico (-((d : ℤ)*n)) ((d : ℤ)*m)

def tagged_sign (d : ℕ) (m n a b i : ℤ) : ℤ × ZMod d :=
  (signs n (-m) i,(signs a b i : ℤ))

theorem series_sum (hd : 0 < d) (hm : 1 ≤ m) (hn : 1 ≤ n) (x y : ℤ) :
    (∑ i ∈ series d m n, signs x y i) = (d : ℤ)*(m*x+n*y) := by
  have pos : (1:ℤ) ≤ d := by omega
  have left : 1 ≤ (d:ℤ)*m := by nlinarith only [pos,hm]
  have right : 1 ≤ (d:ℤ)*n := by nlinarith only [pos,hn]
  rw [series,sides left right]
  ring

theorem signed_atom (hd : 0 < d) (hm : 1 ≤ m) (hn : 1 ≤ n) (bez : a*m+b*n = 1) :
    Atom (tagged_sign d m n a b) (series d m n) := by
  have pos : (1:ℤ) ≤ d := by omega
  have left : 1 ≤ (d:ℤ)*m := by nlinarith only [pos,hm]
  have right : 1 ≤ (d:ℤ)*n := by nlinarith only [pos,hn]
  have zero : ∀ t : Finset ℤ, ((∑ i ∈ t, tagged_sign d m n a b i) = 0 ↔
      (∑ i ∈ t, signs n (-m) i) = 0 ∧ (d:ℤ) ∣ ∑ i ∈ t, signs a b i) := by
    intro t
    unfold tagged_sign
    rw [pair_zero,← Int.cast_sum,ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨⟨0,mem_Ico.mpr ⟨by omega,by omega⟩⟩,?_,?_⟩
  · rw [zero,series_sum hd hm hn,series_sum hd hm hn]
    exact ⟨by ring,dvd_mul_right _ _⟩
  intro t sub ne e
  rw [zero,signs_sum,signs_sum] at e
  let x := ((t.filter fun i => 0 ≤ i).card : ℤ)
  let y := ((t.filter fun i => ¬0 ≤ i).card : ℤ)
  let r := x*a+y*b
  change x*n+y*(-m) = 0 ∧ (d:ℤ) ∣ r at e
  have bal := e.1
  have lhs : x = r*m := by
    unfold r
    linear_combination -x * bez + b * bal
  have rhs : y = r*n := by
    unfold r
    linear_combination -y * bez - a * bal
  have count := card_filter_add_card_filter_not (s := t) (fun i => 0 ≤ i)
  have total : x+y = t.card := by unfold x y; omega
  have size := card_pos.mpr ne
  have rp : 0 < r := by
    by_contra! no
    have l := mul_nonpos_of_nonpos_of_nonneg no (show 0 ≤ m by omega)
    have j := mul_nonpos_of_nonpos_of_nonneg no (show 0 ≤ n by omega)
    omega
  have large := Int.le_of_dvd rp e.2
  have yb := mul_le_mul_of_nonneg_right large (show 0 ≤ n by omega)
  have xb := mul_le_mul_of_nonneg_right large (show 0 ≤ m by omega)
  apply eq_of_subset_of_card_le sub
  rw [series,Int.card_Ico]
  omega

theorem tagged_value (hd : 0 < d) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u v a b : ℤ) :
    (∑ i ∈ series d m n, signs (u-a*n) (v-b*m) i) =
      (d : ℤ)*charge u v (a+b) m n := by
  rw [series_sum hd hm hn,charge]
  ring

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaPlane

namespace QuotaMoves

noncomputable section

variable {ι G : Type} [AddCommGroup G] {h k x y a b : ℤ} {d : ℕ}
variable {s : Finset ι} {p : ι → ℤ × G}

def amplify (k : ℤ) (p : ι → ℤ × G) (i : ι) := (k*(p i).1,(p i).2)

theorem amplify_zero (s : Finset ι) (p : ι → ℤ × G) (hk : 0 < k) :
    (∑ i ∈ s, amplify k p i) = 0 ↔ (∑ i ∈ s, p i) = 0 := by
  change (∑ i ∈ s, (k*(p i).1,(p i).2)) = 0 ↔ (∑ i ∈ s, ((p i).1,(p i).2)) = 0
  rw [pair_zero,pair_zero,← mul_sum,mul_eq_zero,or_iff_right hk.ne']

theorem Atom.amplify (v : Atom p s) (hk : 0 < k) : Atom (QuotaMoves.amplify k p) s :=
  ⟨v.nonempty,(amplify_zero _ _ hk).mpr v.zero,
    fun t sub ne z => v.least t sub ne ((amplify_zero _ _ hk).mp z)⟩

theorem realize_stride_aux (hd : 0 < d) (hk : 0 < k) (lt : k < h)
    (bez : a*h+b*(h-k) = 1) :
    Realizes (Stride (ZMod d) h k k) (d*pitch h k) := by
  have hm : 1 ≤ h := by omega
  have hn : 1 ≤ h-k := by omega
  let S := series d h (h-k)
  let p := tagged_sign d h (h-k) a b
  let f := fun _ : ℤ => (1:ℤ)
  let g : ℤ ⊕ ℕ → ℤ := Sum.elim (signs 0 (h-k)) (fun _ => h)
  let R := Finset.range S.card
  have atom : Atom p S := signed_atom hd hm hn bez
  have count : (∑ i ∈ S, f i) = (R.card : ℤ) := by simp [f,R]
  refine ⟨ℤ ⊕ ℕ,S.disjSum R,amplify k (bridge p f),g,(atom.boost count).amplify hk,?_,?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · change Stride (ZMod d) h k k (k*1,p j) (signs 0 (h-k) j)
      simp only [Stride,Budget,increase,neutral,p,tagged_sign,Prod.fst_neg,Prod.snd_neg,
        signs,mul_one,abs_of_pos hk,dvd_refl,and_true]
      split_ifs <;> omega
    · change Stride (ZMod d) h k k (k*(-1),0) h
      simp only [Stride,Budget,increase,neutral,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,
        mul_neg,mul_one,abs_neg,abs_of_pos hk,dvd_neg,dvd_refl,and_true]
      omega
  · have card : (S.card : ℤ) = (d : ℤ)*(h+(h-k)) := by
      have e := series_sum hd hm hn 1 1
      have l : signs 1 1 = fun _ => 1 := by funext i; simp [signs]
      rw [l,sum_const,nsmul_eq_mul,mul_one,mul_one,mul_one] at e
      exact e
    rw [sum_disjSum]
    change (∑ i ∈ series d h (h-k), signs 0 (h-k) i) + (∑ _i ∈ range S.card, h) = _
    rw [series_sum hd hm hn,sum_const,nsmul_eq_mul,card_range,card,pitch]
    ring

end

end QuotaMoves
end

section
open Finset
open scoped Classical
open QuotaPlane

namespace QuotaMoves

noncomputable section

variable {G : Type} [AddCommGroup G] {h k r z : ℤ} {d : ℕ}

theorem realize_constant (a : Attained G d) (hh : 1 ≤ h) (hk : 0 ≤ k) (r : ℤ) :
    Realizes (Stride G h k r) (d*(h*h)) := by
  obtain ⟨ι,s,p,g,atom,fit,val⟩ := realize_one a hh
  refine ⟨ι,s,fun i => ((0 : ℤ),p i),g,⟨atom.nonempty,?_,?_⟩,?_,val⟩
  · rw [pair_zero,sum_const_zero]
    exact ⟨rfl,atom.zero⟩
  · intro t sub ne e
    exact atom.least t sub ne ((pair_zero _ _ _).mp e).2
  · intro i hi
    refine ⟨?_,by simpa only [abs_zero] using hk,dvd_zero _⟩
    simpa only [Budget,increase,Prod.fst_neg,Prod.snd_neg,neg_zero,max_self,zero_add] using fit i hi

theorem full_pitch (cap : Cap G d) (a : Attained G d) (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Stride G h h h) z ↔ d*(h*h) ≤ z+1 := by
  have b := pitch_limit cap (show 0 < h by omega) le_rfl
  simp only [pitch,sub_self,mul_zero,add_zero] at b
  exact threshold hz b (realize_constant a hh (by omega) _)

theorem coprime_pitch (d : ℕ) [NeZero d] (hk : 0 < k) (u : k ≤ h)
    (cop : IsCoprime h k) (hz : 0 ≤ z) :
    Fills (Stride (ZMod d) h k k) z ↔ d*pitch h k ≤ z+1 := by
  rcases u.eq_or_lt with e|lt
  · subst k
    simpa only [pitch,sub_self,mul_zero,add_zero] using
      full_pitch (cyclic_cap d) (cyclic_attained d) (show 1 ≤ h by omega) hz
  obtain ⟨x,y,bez⟩ := cop
  have e : (x+y)*h+(-y)*(h-k) = 1 := by
    calc
      _ = x*h+y*k := by ring
      _ = _ := bez
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  exact threshold hz (pitch_limit (cyclic_cap d) hk u) (realize_stride_aux hd hk lt e)

theorem unit_stride (d : ℕ) [NeZero d] (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Stride (ZMod d) h 1 1) z ↔ d*(3*h*h-3*h+1) ≤ z+1 := by
  rw [coprime_pitch d (by decide : (0:ℤ) < 1) hh
    (show IsCoprime h 1 from ⟨0,1,by ring⟩) hz]
  rw [show pitch h 1 = 3*h*h-3*h+1 by unfold pitch; ring]

end

end QuotaMoves
end
