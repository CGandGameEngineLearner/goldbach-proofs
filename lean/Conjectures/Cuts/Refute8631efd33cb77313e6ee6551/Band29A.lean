import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band28
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section MinorMoment. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMoment

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph

open Filter FiveCycle.MinorTarget FiveCycle.MinorPower FiveCycle.MinorTransfer FiveCycle.MinorFixed

set_option maxHeartbeats 850000 in
def q (b : ℕ) := 2^(MinorPower.log b/7)

set_option maxHeartbeats 850000 in
def Bound (J : ℕ) : Prop := ∀ᶠ b : ℕ in atTop,
  ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
  ∀ N k v L V S T D B, Box b N k v y L V S T D B →
    2*M b*MinorBand.R J b I ≤ n b → 2*(M b+1)*MinorBand.R J b I ≤ v →
    512*(n b)^2 ≤ k →
    ∀ r : ℕ → Tags I P, (∀ a ∈ tags I P y, product (r a) = a) →
      ∀ i ≤ width b * MinorBand.R J b I,
      ret (tests J b y) r b y i L V (q b)*(b:ℝ)^(26*n b) ≤ 16*↑(2^i*2^y*L:ℕ)*V

set_option maxHeartbeats 850000 in
theorem vanish (h : Family J b I P) (hi : m * MinorBand.R J b I < i)
    (F : Tests I P (m+1)) (r : ℕ → Tags I P) (S T : Finset ℕ) (D B : ℕ → ℝ)
    (A : Finset ℕ) (Y : ℕ) :
    MinorLayer.sum b Y A (MinorMask.coeff S T D B (MinorPieces.piece F r i)) = 0 := by
  rw [flat]
  refine Finset.sum_eq_zero fun e he => ?_
  have hlt : total e.2.2.2 < 2^i :=
    (MinorPieces.size h _).2.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  exact (hlt.not_ge (MinorGeometry.dyad h he).1).elim

set_option maxHeartbeats 850000 in
theorem estimate {J : ℕ} (hm : Bound J) : MinorFixed.Estimate J := by
  filter_upwards [hm,MinorBand.product J,BandGrid.grows J 244,
    eventually_ge_atTop (2^28:ℕ)] with b he ht hg hb
  intro I P hf y hy N k v L V S T D B hx h1 h2 h3 r hr i _
  by_cases hi : i ≤ width b * MinorBand.R J b I
  · have hn : n b = 2*2^(MinorPower.log b/7) := by rw [n,MinorPower.j,pow_succ']
    have hj : 28 ≤ MinorPower.log b := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
    have hj' : 32 ≤ (2:ℕ)*2^(MinorPower.log b/7) :=
      Nat.mul_le_mul_left 2 (show 2^4 ≤ (2:ℕ)^(MinorPower.log b/7) from
        Nat.pow_le_pow_right (by decide) (by omega))
    have hw : width b+1 = M b := by
      have hh := (sizes (by omega : 2^14 ≤ b)).1
      unfold width
      omega
    have hl := MinorMenu.band_size hf hy
    have hp : (2^i*2^y)^2 ≤ (2:ℕ)^(2*2^(MinorPower.log b/7)) := by
      rw [← pow_add,← pow_mul,← hn]
      apply Nat.pow_le_pow_right (by decide)
      rw [← hw,mul_assoc,add_mul,one_mul] at h1
      omega
    have hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v := by
      intro t ht' p hp'
      have hl' : BandGrid.hi J b t ≤ MinorBand.R J b I :=
        Finset.single_le_sum (f:=BandGrid.hi J b) (fun _ _ => Nat.zero_le _) ht'
      have hh := Nat.le_mul_of_pos_left (MinorBand.R J b I)
        (by omega : 0 < 2*(M b+1))
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hf.band t ht' hp')).1).2.trans
        (Nat.pow_le_pow_right (by decide) (hl'.trans (hh.trans h2)))
    have hv := (Nat.mul_le_mul_right (MinorBand.R J b I)
      (show width b ≤ 2*(M b+1) by omega)).trans h2
    have hm' := he I P hf y hy N k v L V S T D B hx h1 h2 h3 r hr i hi
    rw [hn] at hm'
    exact transfer hx hf hg (by omega) hv (ht I P hf) hW hr hj' hp hm'
  rw [vanish hf (by omega : width b * MinorBand.R J b I < i),norm_zero]
  positivity

end FiveCycle.MinorMoment
end

/- Upstream section MinorGroup. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorGroup

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open FiveCycle.MinorPlace FiveCycle.MinorLabel FiveCycle.MinorAngular FiveCycle.MinorWord FiveCycle.MinorPinned

open FiveCycle.MinorNormal FiveCycle.MinorTarget FiveCycle.MinorChange FiveCycle.MinorTransfer
set_option maxHeartbeats 850000 in
theorem moment (hf : Family J b I P) (hL : 0 < L) (hV : 0 < V)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (i n : ℕ) :
    (ret (MinorFixed.tests J b y) r b y i L V (n+1):ℂ) =
    ∑ g ∈ roots (2^i*2^y*L) V,
      value J b y L V (2^i*2^y*L) i (2^y) n g (tags I P y) r
        (MinorFactor.mass I P (width b+1)) := by
  have hU : 0 < 2^i*2^y*L := by positivity
  have geom (x : Vertex I P (width b+1)) (hx : x ∈ vertices I P (width b+1) (2^i*2^y*L) L V) :
      (2^i*2^y*L ≤ (pos x).1 ∧ (pos x).1 ≤ 16*(2^i*2^y*L)) ∧
      (V < (pos x).2 ∧ (pos x).2 ≤ 2*V) ∧ (pos x).1.Coprime (pos x).2 := by
    obtain ⟨hh,_,hc,hh'⟩ := Finset.mem_filter.mp hx
    exact ⟨hh',Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hh).2).2,hc⟩
  unfold ret K
  rw [MinorPinned.group hU hV geom]
  exact Finset.sum_congr rfl fun g hg => change_root hU hV hg hf hr _ _ _ _ _ _

end FiveCycle.MinorGroup
end

/- Upstream section MinorVisits. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorVisits

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open FiveCycle.MinorWord FiveCycle.MinorPinned
variable {D : Finset α}

set_option maxHeartbeats 850000 in
noncomputable def points (s t : β → α) (p : Word β n) :=
  Finset.univ.image (s ∘ p) ∪ Finset.univ.image (t ∘ p)

set_option maxHeartbeats 850000 in
noncomputable def visits (s t : β → α) (z : Word β n × Word β n) :=
  points s t z.1 ∪ points s t z.2

set_option maxHeartbeats 850000 in
private theorem subset {p : Word β n} :
    points s t p ⊆ D ↔ ∀ i, s (p i) ∈ D ∧ t (p i) ∈ D := by
  simp only [points,Finset.union_subset_iff,Finset.image_subset_iff,Function.comp_apply,
    Finset.mem_univ,forall_const,forall_and]

set_option maxHeartbeats 850000 in
theorem path_iff (h : D ⊆ E) (p : Word β n) :
    p ∈ paths D R s t n ↔ p ∈ paths E R s t n ∧ points s t p ⊆ D := by
  rw [mem_path,mem_path,subset]
  simp only [usable,Finset.mem_filter]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨⟨fun i => ⟨(hl i).1,h (hl i).2.1,h (hl i).2.2⟩,hr⟩,fun i => (hl i).2⟩
  rintro ⟨⟨hl,hr⟩,hs⟩
  exact ⟨fun i => ⟨(hl i).1,hs i⟩,hr⟩

set_option maxHeartbeats 850000 in
theorem restrict (h : D ⊆ E) (R : Finset β) (s t : β → α) (G : α → Prop) (n : ℕ) :
    pinned D R s t G n = (pinned E R s t G n).filter fun z => visits s t z ⊆ D := by
  ext z
  rw [Finset.mem_filter,mem,mem,path_iff h,path_iff h,visits,Finset.union_subset_iff]
  tauto

set_option maxHeartbeats 850000 in
theorem count (s t : β → α) (z : Word β n × Word β n) :
    (visits s t z).card ≤ 4*(n+1) := by
  have hh (p : Word β n) : (points s t p).card ≤ (n+1)+(n+1) := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_)) <;> simp
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (hh z.1) (hh z.2)).trans (by omega))

end FiveCycle.MinorVisits
end

/- Upstream section MinorSwitch. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSwitch

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open FiveCycle.MinorWord FiveCycle.MinorPinned FiveCycle.MinorPaired FiveCycle.MinorVisits

set_option maxHeartbeats 850000 in
theorem swap {γ : Type} (G : Finset γ) (D : γ → Finset α)
    (hd : ∀ g ∈ G, D g ⊆ E) (R : Finset β) (s t : β → α) (f : α → Prop)
    (n : ℕ) (A : Word β n × Word β n → ℂ) :
    (∑ g ∈ G, ∑ z ∈ pinned (D g) R s t f n, A z) =
    ∑ z ∈ pinned E R s t f n, ((G.filter fun g => visits s t z ⊆ D g).card:ℂ) * A z := by
  calc
    _ = ∑ g ∈ G, ∑ z ∈ pinned E R s t f n, if visits s t z ⊆ D g then A z else 0 := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [MinorVisits.restrict (hd g hg),Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

end FiveCycle.MinorSwitch
end

/- Upstream section MinorTemplate. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorTemplate

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open FiveCycle.MinorPlace FiveCycle.MinorLabel FiveCycle.MinorAngular FiveCycle.MinorWord FiveCycle.MinorPinned

open FiveCycle.MinorTarget FiveCycle.MinorNormal FiveCycle.MinorTransfer FiveCycle.MinorVisits
open FiveCycle.MinorPaired FiveCycle.MinorForward

set_option maxHeartbeats 300000 in
noncomputable def base (I : Finset ℕ) (P : ℕ → Finset ℕ) (m Z : ℕ) : Finset (Place I P m) :=
  (Finset.univ ×ˢ clip Z).filter fun a => MinorArray.Unique a.1 ∧ MinorFrame.primitive a.2

set_option maxHeartbeats 300000 in
abbrev Template (I : Finset ℕ) (P : ℕ → Finset ℕ) (m n : ℕ) :=
  Word (Arrow I P m) n × Word (Arrow I P m) n

set_option maxHeartbeats 300000 in
noncomputable def family (r : ℕ → Tags I P) (m n y i : ℕ) : Finset (Template I P m n) :=
  pinned (base I P (m+1) (span n i (2^y)))
    (arrows r (tags I P y) (2^y) i (clip (span n i (2^y)))) (source r) (target r) finish n

set_option maxHeartbeats 300000 in
noncomputable def visitsOf (r : ℕ → Tags I P) (z : Template I P m n) :=
  visits (source r) (target r) z

set_option maxHeartbeats 300000 in
noncomputable def jointCount {α γ : Type} (G : Finset γ) (D : γ → Finset α)
    (W : Finset α) := (G.filter fun g => W ⊆ D g).card

set_option maxHeartbeats 300000 in
noncomputable def tally (J b y i L V : ℕ) (r : ℕ → Tags I P) (z : Template I P m n) :=
  jointCount (roots (2^i*2^y*L) V)
    (fun g => nodes J b y L V (span n i (2^y)) (2^i*2^y*L) g I P m) (visitsOf r z)

set_option maxHeartbeats 300000 in
noncomputable def amp (b y i : ℕ) (z : Template I P m n) :=
  amplitude (MinorFactor.mass I P (m+1)) (factor b (2^y) i) z

set_option maxHeartbeats 300000 in
theorem sub (J b y L V Z U : ℕ) (g : Root) (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :
    nodes J b y L V Z U g I P m ⊆ base I P (m+1) Z := by
  intro a ha
  obtain ⟨hb,hu,hp,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
  exact Finset.mem_filter.mpr ⟨hb,hu,hp⟩

set_option maxHeartbeats 300000 in
theorem moment_eq (hf : Family J b I P) (hL : 0 < L) (hV : 0 < V)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (i n : ℕ) :
    (ret (MinorFixed.tests J b y) r b y i L V (n+1):ℂ) =
    ∑ z ∈ family r (width b) n y i, (tally J b y i L V r z:ℂ)*amp b y i z := by
  rw [MinorGroup.moment hf hL hV hr]
  have hs := MinorSwitch.swap (roots (2^i*2^y*L) V)
    (fun g => nodes J b y L V (span n i (2^y)) (2^i*2^y*L) g I P (width b))
    (fun g _ => sub J b y L V (span n i (2^y)) (2^i*2^y*L) g I P (width b))
    (arrows (m:=width b) r (tags I P y) (2^y) i (clip (span n i (2^y))))
    (source r) (target r) finish n (amp b y i)
  unfold MinorChange.value
  exact hs

end FiveCycle.MinorTemplate
end

/- Upstream section MinorWeight. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorWeight

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open FiveCycle.MinorWord FiveCycle.MinorPinned FiveCycle.MinorPaired

set_option maxHeartbeats 850000 in
private theorem sizes (E : Finset α) (R : Finset β) (s t : β → α) (n : ℕ) :
    (paths E R s t n).card ≤ R.card^(n+1) := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_filter_le _ _) _

set_option maxHeartbeats 850000 in
private theorem path_weight {k : β → ℂ} {C : ℝ}
    (hk : ∀ e ∈ R, ‖k e‖ ≤ C) {p : Word β n} (hp : p ∈ paths E R s t n) :
    ‖coeff k p‖ ≤ C^(n+1) := by
  rw [coeff,norm_prod]
  calc
    _ ≤ ∏ _i : Fin (n+1), C := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hk _ (Finset.mem_filter.mp ((mem_path.mp hp).1 i)).1)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

set_option maxHeartbeats 850000 in
theorem sum_le (E : Finset α) (s t : β → α) (G : α → Prop) (n : ℕ)
    {w C : ℝ} {k : β → ℂ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hc : 0 ≤ C) (hk : ∀ e ∈ R, ‖k e‖ ≤ C) :
    (∑ z ∈ pinned E R s t G n, ‖amplitude w k z‖) ≤
      ((R.card:ℝ)*C)^(2*(n+1)) := by
  have ht := sizes E R s t n
  have hp : (pinned E R s t G n).card ≤ R.card^(2*(n+1)) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product,two_mul,pow_add]
    exact Nat.mul_le_mul ht ht
  calc
    _ ≤ ∑ _z ∈ pinned E R s t G n, C^(2*(n+1)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hl,hr,_⟩ := mem.mp hz
      rw [amplitude,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw,
        Complex.norm_conj,two_mul,pow_add]
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hw').trans
        (path_weight hk hl)) (path_weight hk hr) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)

end FiveCycle.MinorWeight
end

/- Upstream section MinorClipSize. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorClipSize

set_option maxHeartbeats 850000 in
theorem bound {H n q : ℕ} (hn : 32 ≤ n) (hq : n = 2*q) (hh : 1 ≤ H)
    (hp : H^2 ≤ 2^n) : (MinorPlace.clip (8*q*H+2)).card ≤ 2^(2*n) := by
  have aux (a : ℕ) (ha : 32 ≤ a) : (16*a)^2 ≤ (2:ℕ)^a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ]
      exact le_trans (by nlinarith : (16*(a+1))^2 ≤ (16*a)^2*2) (Nat.mul_le_mul_right 2 ih)
  let Z := 8*q*H+2
  have he : (Finset.Icc (-(Z:ℤ)) (Z:ℤ)).card = 2*Z+1 := by rw [Int.card_Icc]; omega
  have hs : 2*Z+1 ≤ (16*n)*H := by
    rw [hq]
    have hq' : 1 ≤ q := by omega
    have hpos : 1 ≤ q*H := Nat.mul_pos hq' hh
    unfold Z
    nlinarith
  change (MinorPlace.clip Z).card ≤ _
  rw [MinorPlace.clip,Finset.card_product,he,← sq,two_mul n,pow_add]
  refine (Nat.pow_le_pow_left hs 2).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul (aux n hn) hp

end FiveCycle.MinorClipSize
end

/- Upstream section MinorArrowCount. -/
section
open scoped BigOperators Classical
open FiveCycle.BandFamily FiveCycle.TagChoice FiveCycle.MinorArray FiveCycle.MinorPad FiveCycle.MinorLabel

namespace FiveCycle.MinorArrowCount

variable {J b y m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
private theorem tag_card (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b) :
    Fintype.card (Tags I P) ≤ 2^MinorBand.R J b I := by
  have hprime : ∀ i ∈ I, MasterCrt.Primes (P i) := by
    intro i hi p hp
    exact (Finset.mem_filter.mp (hf.band i hi hp)).2
  have hinj := TagChoice.injective hprime (BandFamily.disjoint hf hg)
  have hpos (f : Tags I P) : 0 < product f ∧ product f ≤ 2^MinorBand.R J b I := by
    have h := MinorPieces.size hf (m := 1) (fun _ => f)
    simpa only [total, Fin.prod_univ_one, one_mul] using h
  calc
    _ = (Finset.univ : Finset (Tags I P)).card := Finset.card_univ.symm
    _ ≤ (Finset.Icc 1 (2^MinorBand.R J b I)).card :=
      Finset.card_le_card_of_injOn product
        (fun f _ => Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (hpos f).1, (hpos f).2⟩) hinj.injOn
    _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]

set_option maxHeartbeats 850000 in
private theorem draw_card (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b) (m : ℕ) :
    Fintype.card (Draw I P m) ≤ (m+1)^I.card * 2^(m*MinorBand.R J b I) := by
  simp only [Draw, Pick, Arr, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [mul_comm m (MinorBand.R J b I), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tag_card hf hg) _)

set_option maxHeartbeats 850000 in
private theorem good_card (hf : Family J b I P) (hg : 244 ≤ BandGrid.g J b) (y : ℕ) :
    (PairOverlap.good (PairTags.tags I P y)).card ≤ ((2:ℕ)^y)^2 := by
  have ht : PairTags.tags I P y ⊆ Finset.Ico (2^y) (2*2^y) := by
    intro a ha
    have h := PairTags.bounds hf hg y a ha
    exact Finset.mem_Ico.mpr ⟨h.2.1, h.2.2.1⟩
  have hcard : (PairTags.tags I P y).card ≤ 2^y := by
    refine (Finset.card_le_card ht).trans_eq ?_
    rw [Nat.card_Ico]
    omega
  calc
    _ ≤ (PairTags.tags I P y ×ˢ PairTags.tags I P y).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ _ := by
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul hcard hcard

set_option maxHeartbeats 850000 in
theorem card (hf : Family J b I P) (hg : 244 ≤ BandGrid.g J b)
    (hy : (PairTags.tags I P y).Nonempty) (r : ℕ → Tags I P) (i m : ℕ) (C : Finset MinorLine.Vec) :
    (MinorLabel.arrows (m:=m) r (PairTags.tags I P y) (2^y) i C).card ≤
      (m+1)^I.card * 2^(3*((m+1)*MinorBand.R J b I)+2) * C.card^2 := by
  let A := PairTags.tags I P y
  let Y := (2:ℕ)^y
  let R := MinorBand.R J b I
  have hwin : (MinorKernel.window Y).card ≤ 4*Y := by
    have hY : 1 ≤ Y := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2:ℕ)))
    rw [MinorKernel.window, Int.card_Icc]
    omega
  have hExp : m*R+3*y+2 ≤ 3*((m+1)*R)+2 := calc
    _ ≤ m*R+3*R+2 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (MinorMenu.band_size hf hy)) _) _
    _ = (m+3)*R+2 := by ring
    _ ≤ (3*(m+1))*R+2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = _ := by ring
  calc
    _ ≤ ((PairOverlap.good A ×ˢ ((Finset.univ : Finset (Draw I P m)) ×ˢ MinorKernel.window Y))
        ×ˢ (C ×ˢ C)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = ((PairOverlap.good A).card * (Fintype.card (Draw I P m) * (MinorKernel.window Y).card))
        * C.card^2 := by simp only [Finset.card_product, Finset.card_univ, pow_two]
    _ ≤ (Y^2 * (((m+1)^I.card * 2^(m*R)) * (4*Y))) * C.card^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (good_card hf hg y) (Nat.mul_le_mul
        (draw_card hf (by omega) m) hwin))
    _ = (m+1)^I.card * 2^(m*R+3*y+2) * C.card^2 := by
      unfold Y
      rw [pow_add, pow_add, show (2:ℕ)^(3*y) = (2^y)^3 by rw [mul_comm 3 y, pow_mul]]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hExp))

set_option maxHeartbeats 850000 in
theorem norm (hf : Family J b I P) {r : ℕ → Tags I P} {i : ℕ} {C : Finset MinorLine.Vec}
    {e : Arrow I P m} (he : e ∈ MinorLabel.arrows (m:=m) r (PairTags.tags I P y) (2^y) i C) :
    ‖MinorLabel.factor b (2^y) i e‖ ≤ 1/(↑(m+1:ℕ):ℝ)^I.card := by
  let d := e.1.2.1
  let M := (↑(m+1:ℕ):ℝ)^I.card
  have hlog : Nat.log 2 (total d.2) = i := (Finset.mem_filter.mp he).2.1
  have htot := (MinorPieces.size hf d.2).1
  have hlow : (2:ℕ)^i ≤ total d.2 := by
    rw [← hlog]
    exact Nat.pow_log_le_self _ htot.ne'
  have hlow' : (↑(2^i:ℕ):ℝ) ≤ (total d.2 : ℝ) := by exact_mod_cast hlow
  have hM : 0 < M := by unfold M; positivity
  have hD : (0:ℝ) < (total d.2 : ℝ) := by exact_mod_cast htot
  have hV := MinorVertex.one_le hf
  have hden : 0 < (total d.2:ℝ)*M*MinorProb.V I P :=
    mul_pos (mul_pos hD hM) (zero_lt_one.trans_le hV)
  have hn : 0 ≤ MinorGraph.rate i d := div_nonneg (by positivity) hden.le
  have hr : MinorGraph.rate i d ≤ 1/M := by
    apply (div_le_div_iff₀ hden hM).mpr
    calc
      _ ≤ (total d.2:ℝ)*M := mul_le_mul_of_nonneg_right hlow' hM.le
      _ ≤ (total d.2:ℝ)*M*MinorProb.V I P :=
        le_mul_of_one_le_right (mul_nonneg hD.le hM.le) hV
      _ = _ := (one_mul _).symm
  rw [MinorLabel.factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
  exact (mul_le_of_le_one_right hn (MinorKernel.norm_le _ _ _)).trans hr

end FiveCycle.MinorArrowCount
end

/- Upstream section MinorAllowance. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAllowance

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open FiveCycle.MinorTemplate FiveCycle.MinorLabel FiveCycle.MinorTarget FiveCycle.MinorPlace FiveCycle.MinorForward

set_option maxHeartbeats 850000 in
theorem total_le (hf : Family J b I P) (hg : 244 ≤ BandGrid.g J b)
    (hy : (tags I P y).Nonempty) (r : ℕ → Tags I P)
    (hn : 32 ≤ N) (hq : N = 2*(n+1))
    (hm : 2*(m+1)*MinorBand.R J b I ≤ N) (hi : i ≤ m*MinorBand.R J b I) :
    (∑ z ∈ family r m n y i, ‖amp b y i z‖) ≤ (2:ℝ)^(6*N^2) := by
  let C := clip (span n i (2^y))
  let R := arrows (m:=m) r (tags I P y) (2^y) i C
  have hH : (2^i*2^y)^2 ≤ (2:ℕ)^N := by
    rw [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hy' := MinorMenu.band_size hf hy
    rw [mul_assoc,add_mul,one_mul] at hm
    omega
  have hc : C.card ≤ 2^(2*N) :=
    MinorClipSize.bound hn hq (Nat.one_le_iff_ne_zero.mpr (by positivity)) hH
  have hR : R.card ≤ (m+1)^I.card * 2^(6*N) := by
    refine (MinorArrowCount.card hf hg hy r i m C).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)).trans ?_)
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc] at hm
    omega
  have hr : (R.card:ℝ)*(1/(↑(m+1:ℕ):ℝ)^I.card) ≤ (2:ℝ)^(6*N) := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hR
  have hw : 1 ≤ (MinorProb.V I P)^(m+1) := one_le_pow₀ (MinorVertex.one_le hf)
  have hw0 : 0 ≤ MinorFactor.mass I P (m+1) := div_nonneg zero_le_one (zero_le_one.trans hw)
  have hw1 : MinorFactor.mass I P (m+1) ≤ 1 :=
    div_le_one_of_le₀ hw (zero_le_one.trans hw)
  refine (MinorWeight.sum_le (R:=R) (base I P (m+1) (span n i (2^y)))
    (source r) (target r) MinorNormal.finish n hw0 hw1 (by positivity : 0 ≤ 1/(↑(m+1:ℕ):ℝ)^I.card)
    (fun e he => MinorArrowCount.norm hf he)).trans ?_
  rw [← hq]
  refine (pow_le_pow_left₀ (by positivity) hr N).trans_eq ?_
  rw [← pow_mul,sq,mul_assoc]

end FiveCycle.MinorAllowance
end

/- Upstream section MinorApprox. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorApprox

set_option maxHeartbeats 850000 in
theorem transfer {α : Type} (S : Finset α) (a : α → ℂ) (count : α → ℕ) (p : α → ℝ)
    {μ D κ B e C : ℝ} (hd : 0 ≤ D) (hk : 0 ≤ κ) (hk' : κ ≤ 1) (hb : 0 ≤ B)
    (he : 0 ≤ e)
    (ht : (μ:ℂ) = ∑ z ∈ S, (count z:ℂ)*a z)
    (ha : (∑ z ∈ S, ‖a z‖) ≤ C)
    (hp : e*C*B ≤ 1)
    (hr : ∀ z ∈ S, |(count z:ℝ) - D*κ*p z| ≤ D*e)
    (hi : ‖∑ z ∈ S, (p z:ℂ)*a z‖*B ≤ 15) :
    μ * B ≤ 16 * D := by
  let M := ∑ z ∈ S, (p z:ℂ)*a z
  have h1 : ‖(μ:ℂ) - (↑(D*κ):ℂ)*M‖ ≤ D*e*C := by
    unfold M
    rw [ht,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (mul_nonneg hd he))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [← mul_assoc,← sub_mul,norm_mul,← Complex.ofReal_mul,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hr z hz) (norm_nonneg _)
  have h2 := norm_le_norm_sub_add (μ:ℂ) ((↑(D*κ):ℂ)*M)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hd hk)] at h2
  refine (mul_le_mul_of_nonneg_right ((le_abs_self μ).trans (h2.trans
    (add_le_add h1 le_rfl))) hb).trans ?_
  calc
    _ = D*(e*C*B) + D*κ*(‖M‖*B) := by ring
    _ ≤ D*1 + D*κ*15 := add_le_add (mul_le_mul_of_nonneg_left hp hd)
      (mul_le_mul_of_nonneg_left hi (mul_nonneg hd hk))
    _ ≤ _ := by linarith only [mul_le_of_le_one_right hd hk']

end FiveCycle.MinorApprox
end

/- Upstream section MinorBudget. -/
section
namespace FiveCycle.MinorBudget

set_option maxHeartbeats 850000 in
theorem price {b n k : ℕ} (_hb : 1 ≤ b) (hn : 32 ≤ n)
    (hbn : b ≤ 2^(2*n)) (hk : 512*n^2 ≤ k) :
    ((2:ℝ)^(80*n^2) * (512 * 2^(n^2) / 2^(k/2)) + 2^(5*n+21) / 2^(80*n^2)) *
      2^(6*n^2) * (b:ℝ)^(26*n) ≤ 1 := by
  let A : ℝ := (2:ℝ)^(80*n^2) * (512 * 2^(n^2) / 2^(k/2))
  let B : ℝ := (2:ℝ)^(5*n+21) / 2^(80*n^2)
  let F : ℝ := (2:ℝ)^(6*n^2)
  let S : ℝ := (2:ℝ)^(52*n^2)
  have hp : (b:ℝ)^(26*n) ≤ S := by
    calc
      _ ≤ ((2:ℝ)^(2*n))^(26*n) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbn) _
      _ = _ := by
        unfold S
        rw [← pow_mul, show (2*n)*(26*n) = 52*n^2 by ring]
  have hhalf : 256*n^2 ≤ k/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ))).mpr
    simpa only [show 256*n^2*2 = 512*n^2 by ring] using hk
  have hn₂ : n ≤ n^2 := by
    rw [pow_two]
    exact (mul_one n).symm.trans_le (Nat.mul_le_mul_left n (by omega))
  have hA : A*F*S ≤ 1 / 2 := by
    have he : A*F*S = (2:ℝ)^(139*n^2+9) / 2^(k/2) := by
      calc
        _ = ((2:ℝ)^(80*n^2) * 2^9 * 2^(n^2) * 2^(6*n^2) * 2^(52*n^2))/2^(k/2) := by
          unfold A F S
          rw [show (512:ℝ) = (2:ℝ)^9 by norm_num]
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
            show 80*n^2+9+n^2+6*n^2+52*n^2 = 139*n^2+9 by ring]
    rw [he]
    apply (div_le_div_iff₀ (pow_pos (by norm_num : 0 < (2:ℝ)) _) (by norm_num)).mpr
    rw [one_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hB : B*F*S ≤ 1 / 2 := by
    have he : B*F*S = (2:ℝ)^(58*n^2+5*n+21) / 2^(80*n^2) := by
      calc
        _ = ((2:ℝ)^(5*n+21) * 2^(6*n^2) * 2^(52*n^2))/2^(80*n^2) := by
          unfold B F S
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by
          rw [← pow_add, ← pow_add, show 5*n+21+6*n^2+52*n^2 = 58*n^2+5*n+21 by ring]
    rw [he]
    apply (div_le_div_iff₀ (pow_pos (by norm_num : 0 < (2:ℝ)) _) (by norm_num)).mpr
    rw [one_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (A+B)*F*S := mul_le_mul_of_nonneg_left hp (by unfold A B F; positivity)
    _ = A*F*S + B*F*S := by ring
    _ ≤ 1/2 + 1/2 := add_le_add hA hB
    _ = _ := by norm_num

set_option maxHeartbeats 850000 in
private theorem seven_le (j : ℕ) (hj : 5 ≤ j) : 7*j ≤ 2*(2:ℕ)^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      rw [pow_succ, ← mul_assoc]
      exact (show 7*(j+1) ≤ (7*j)*2 by omega).trans (Nat.mul_le_mul_right 2 ih)

set_option maxHeartbeats 850000 in
theorem base {b : ℕ} (hb : 2^28 ≤ b) :
    32 ≤ MinorPower.n b ∧ b ≤ 2^(2*MinorPower.n b) := by
  have hlog : 28 ≤ MinorPower.log b := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
  have hj : 5 ≤ MinorPower.j b := by unfold MinorPower.j; omega
  have hsize := MinorPower.sizes ((by decide : (2:ℕ)^14 ≤ 2^28).trans hb)
  obtain ⟨_, _, _, _, _, _, _, _, hle⟩ := hsize
  have hb' : b < (2:ℕ)^(MinorPower.log b+1) := Nat.lt_pow_succ_log_self (by decide) b
  refine ⟨?_, hb'.le.trans (Nat.pow_le_pow_right (by decide) (hle.trans (seven_le _ hj)))⟩
  change (2:ℕ)^5 ≤ 2^MinorPower.j b
  exact Nat.pow_le_pow_right (by decide) hj

end FiveCycle.MinorBudget
end

/- Upstream section MinorCase. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorCase

open Filter FiveCycle.TagChoice FiveCycle.MinorCell FiveCycle.MinorPower FiveCycle.MinorTarget
open FiveCycle.MinorTemplate FiveCycle.BandFamily FiveCycle.PairTags

set_option maxHeartbeats 400000 in
structure Data where
  b : ℕ
  I : Finset ℕ
  P : ℕ → Finset ℕ
  y : ℕ
  i : ℕ
  k : ℕ
  L : ℕ
  V : ℕ
  N : ℕ
  v : ℕ
  S : Finset ℕ
  T : Finset ℕ
  D : ℕ → ℝ
  B : ℕ → ℝ
  r : ℕ → Tags I P
  hf : Family 8000 b I P
  hg : 244 ≤ BandGrid.g 8000 b
  hy : (tags I P y).Nonempty
  hb : 2^28 ≤ b
  hY : b^4500 ≤ 2^y
  prime : ∀ j ∈ I, ∀ p ∈ P j, p.Prime ∧ b^900 < p
  trial : ∀ j : ↥I, ∀ p ∈ P j, (b^8000*(MinorTrial.lowerSet I P j).card)^20 ≤ p
  box : Box b N k v y L V S T D B
  short : 2*M b*MinorBand.R 8000 b I ≤ n b
  rough : 2*(M b+1)*MinorBand.R 8000 b I ≤ v
  sep : 512*(n b)^2 ≤ k
  sec : ∀ a ∈ tags I P y, product (r a) = a
  dyad : i ≤ width b * MinorBand.R 8000 b I

set_option maxHeartbeats 400000 in
def l (d : Data) := MinorMoment.q d.b - 1
set_option maxHeartbeats 400000 in
def U (d : Data) := 2^d.i*2^d.y*d.L
set_option maxHeartbeats 400000 in
def Z (d : Data) := MinorForward.span (l d) d.i (2^d.y)
set_option maxHeartbeats 400000 in
abbrev Sample (d : Data) := Template d.I d.P (width d.b) (l d)
set_option maxHeartbeats 400000 in
noncomputable def samples (d : Data) : Finset (Sample d) :=
  family d.r (width d.b) (l d) d.y d.i

set_option maxHeartbeats 400000 in
noncomputable def cost (d : Data) : ℝ :=
  (2:ℝ)^(80*(n d.b)^2) * (512 * 2^((n d.b)^2) / 2^(d.k/2)) +
    2^(5*n d.b+21) / 2^(80*(n d.b)^2)

set_option maxHeartbeats 400000 in
def Close (d : Data) (κ : ℝ) (p : Sample d → ℝ) :=
  ∀ z ∈ samples d, |(tally 8000 d.b d.y d.i d.L d.V d.r z:ℝ) -
    ((U d:ℝ)*d.V)*κ*p z| ≤ ((U d:ℝ)*d.V)*cost d

set_option maxHeartbeats 400000 in
def Small (d : Data) (p : Sample d → ℝ) :=
  ‖∑ z ∈ samples d, (p z:ℂ)*amp d.b d.y d.i z‖*(d.b:ℝ)^(26*n d.b) ≤ 15

set_option maxHeartbeats 400000 in
def Supply := ∀ d : Data, ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧
  ∃ p : Sample d → ℝ, Close d κ p ∧ Small d p

set_option maxHeartbeats 400000 in
theorem len (d : Data) : l d+1 = MinorMoment.q d.b ∧ n d.b = 2*(l d+1) := by
  have hh : l d + 1 = MinorMoment.q d.b := Nat.sub_add_cancel
    (Nat.one_le_iff_ne_zero.mpr (by unfold MinorMoment.q; positivity))
  exact ⟨hh,by rw [hh,n,j,pow_succ']; rfl⟩

set_option maxHeartbeats 400000 in
theorem size (d : Data) : width d.b + 1 = M d.b := by
  have hb := d.hb
  have hh := (sizes (by omega : 2^14 ≤ d.b)).1
  unfold width
  omega

set_option maxHeartbeats 400000 in
private theorem apply_case (d : Data) (h : Supply) :
    MinorTransfer.ret (MinorFixed.tests 8000 d.b d.y) d.r d.b d.y d.i d.L d.V
      (MinorMoment.q d.b)*(d.b:ℝ)^(26*n d.b) ≤ 16*↑(2^d.i*2^d.y*d.L:ℕ)*d.V := by
  obtain ⟨κ,hk,hk',p,hp,hi⟩ := h d
  obtain ⟨hn,hs⟩ := MinorBudget.base d.hb
  have hb : 1 ≤ d.b := le_trans (by decide) d.hb
  have hc : cost d * 2^(6*(n d.b)^2) * (d.b:ℝ)^(26*n d.b) ≤ 1 :=
    MinorBudget.price hb hn hs d.sep
  obtain ⟨_,_,hl,hV⟩ := MinorCount.limits d.box
  have hL : 0 < d.L := lt_of_lt_of_le (by positivity) hl
  have ht := MinorTemplate.moment_eq d.hf hL hV d.sec d.i (l d)
  rw [(len d).1] at ht
  have ha := MinorAllowance.total_le d.hf d.hg d.hy d.r hn (len d).2
    (by rw [size]; exact d.short) d.dyad
  rw [mul_assoc (16:ℝ)]
  exact MinorApprox.transfer (samples d) (amp d.b d.y d.i) (tally 8000 d.b d.y d.i d.L d.V d.r)
    p (by positivity : 0 ≤ (U d:ℝ)*d.V) hk hk' (by positivity : 0 ≤ (d.b:ℝ)^(26*n d.b))
    (by unfold cost; positivity : 0 ≤ cost d) ht ha hc hp hi

set_option maxHeartbeats 400000 in
theorem bound (h : Supply) : MinorMoment.Bound 8000 := by
  filter_upwards [BandGrid.grows 8000 244,MinorBand.prime_lower 8000 900,
    MinorBand.tags_lower 8000 4500 (by decide),MinorTrial.bound 8000,
    eventually_ge_atTop (2^28:ℕ)] with b hg hp ht hc hb
  intro I P hf y hy N k v L V S T D B hx h1 h2 h3 r hr i hi
  exact apply_case ⟨b,I,P,y,i,k,L,V,N,v,S,T,D,B,r,hf,hg,hy,hb,ht I P hf y hy,
    hp I P hf,hc I P hf,hx,h1,h2,h3,hr,hi⟩ h

end FiveCycle.MinorCase
end

/- Upstream section MinorSquareTail. -/
section
open scoped BigOperators

namespace FiveCycle.MinorSquareTail

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1)^2 ≤ 1 / x - 1 / (x + 1) := by
  have hx' : 0 < x + 1 := by positivity
  have he : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos hx hx')
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hx'.le

private theorem sum_range_le (R k : ℕ) (hR : 0 < R) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((R : ℝ) + i + 1)^2) ≤
      1 / (R : ℝ) - 1 / ((R : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hpos : 0 < (R : ℝ) + k := add_pos_of_pos_of_nonneg (by exact_mod_cast hR) (Nat.cast_nonneg _)
    linarith only [ih, reciprocal_step hpos]

theorem tail {R : ℕ} (hR : 0 < R) (S : Finset ℕ) (hs : ∀ i ∈ S, R < i) :
    (∑ i ∈ S, 1 / (i : ℝ)^2) ≤ 1 / (R : ℝ) := by
  let k := S.sup id - R
  let f (i : ℕ) := R + i + 1
  have hf : Function.Injective f := by
    intro i j he
    change R + i + 1 = R + j + 1 at he
    omega
  have hsub : S ⊆ (Finset.range k).image f := by
    intro i hi
    have hmax : i ≤ S.sup id := Finset.le_sup (f := id) hi
    have hgt := hs i hi
    refine Finset.mem_image.mpr ⟨i - R - 1, Finset.mem_range.mpr ?_, ?_⟩
    · dsimp only [k]
      omega
    · dsimp only [f]
      omega
  calc
    _ ≤ ∑ i ∈ (Finset.range k).image f, 1 / (i : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range k, 1 / ((R : ℝ) + i + 1)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ he => hf he)]
      simp only [f, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := (sum_range_le R k hR).trans (sub_le_self _ (by positivity))

theorem total (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) :
    (∑ i ∈ S, 1 / (i : ℝ)^2) ≤ 2 := by
  have hsub : S ⊆ insert 1 (S.erase 1) := by
    intro i hi
    by_cases he : i = 1
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he, hi⟩))
  have htail := tail (R := 1) (by decide) (S.erase 1) (by
    intro i hi
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    have hpos := hs i hi
    omega)
  calc
    _ ≤ ∑ i ∈ insert 1 (S.erase 1), 1 / (i : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 1 + ∑ i ∈ S.erase 1, 1 / (i : ℝ)^2 := by
      rw [Finset.sum_insert (by simp : 1 ∉ S.erase 1)]
      simp
    _ ≤ _ := by
      simp only [Nat.cast_one, div_one] at htail
      linarith only [htail]

end FiveCycle.MinorSquareTail
end

/- Upstream section MinorScore. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorScore

set_option maxHeartbeats 850000 in
def Cuts (P : ℝ → Prop) (K : ℕ) :=
  ∃ g : ℝ → ℕ, Monotone g ∧ (∀ a, g a ≤ K) ∧
    ∀ a b, g a = g b → (P a ↔ P b)

variable {P Q : ℝ → Prop} {K L : ℕ}

set_option maxHeartbeats 850000 in
theorem mono (h : ∀ a b, a ≤ b → P a → P b) : Cuts P 1 := by
  refine ⟨fun a => if P a then 1 else 0,?_,fun a => by dsimp; split <;> decide,?_⟩
  · intro a b hab
    dsimp
    split
    · rename_i ha
      rw [if_pos (h a b hab ha)]
    · exact Nat.zero_le _
  · intro a b
    dsimp
    by_cases ha : P a <;> by_cases hb : P b <;> simp [ha,hb]

set_option maxHeartbeats 850000 in
theorem change (hp : Cuts P K) (h : ∀ x, P x ↔ Q x) : Cuts Q K := by
  rwa [← show P = Q from funext fun x => propext (h x)]

set_option maxHeartbeats 850000 in
theorem anti (h : ∀ a b, a ≤ b → P b → P a) : Cuts P 1 :=
  by
    refine ⟨fun a => if P a then 0 else 1,?_,fun a => by dsimp; split <;> decide,?_⟩
    · intro a b hab
      dsimp
      by_cases hb : P b
      · rw [if_pos hb,if_pos (h a b hab hb)]
      · rw [if_neg hb]
        split <;> decide
    · intro a b
      dsimp
      by_cases ha : P a <;> by_cases hb : P b <;> simp [ha,hb]

set_option maxHeartbeats 850000 in
theorem weaken (hp : Cuts P K) (h : K ≤ L) : Cuts P L := by
  obtain ⟨g,hg,hl,he⟩ := hp
  exact ⟨g,hg,fun x => (hl x).trans h,he⟩

set_option maxHeartbeats 850000 in
theorem both (hp : Cuts P K) (hq : Cuts Q L) : Cuts (fun x => P x ∧ Q x) (K+L) := by
  obtain ⟨g,hg,hl,he⟩ := hp
  obtain ⟨f,hf,hr,hb⟩ := hq
  refine ⟨fun x => g x + f x,fun _ _ h => Nat.add_le_add (hg h) (hf h),
    fun x => Nat.add_le_add (hl x) (hr x),?_⟩
  intro a b h
  dsimp at h
  have hh : g a = g b := by
    rcases le_total a b with h'|h' <;> have := hg h' <;> have h'' := hf h' <;> omega
  exact and_congr (he a b hh) (hb a b (by omega))

variable {ι : Type} {S : Finset ι} {A : ι → ℝ → Prop} {k : ι → ℕ}
set_option maxHeartbeats 850000 in
theorem combine (h : ∀ i ∈ S, Cuts (A i) (k i))
    (ho : ∀ a b, (∀ i ∈ S, A i a ↔ A i b) → (P a ↔ P b)) :
    Cuts P (∑ i ∈ S, k i) := by
  have ex : ∀ i, ∃ g : ℝ → ℕ, i ∈ S → Monotone g ∧ (∀ a, g a ≤ k i) ∧
      ∀ a b, g a = g b → (A i a ↔ A i b) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨g,hg⟩ := h i hi
      exact ⟨g,fun _ => hg⟩
    exact ⟨fun _ => 0,fun hh => (hi hh).elim⟩
  choose g hg using ex
  refine ⟨fun x => ∑ i ∈ S, g i x,fun a b hab => Finset.sum_le_sum fun i hi => (hg i hi).1 hab,
    fun a => Finset.sum_le_sum fun i hi => (hg i hi).2.1 a,?_⟩
  have eq (a b : ℝ) (hab : a ≤ b) (he : ∑ i ∈ S, g i a = ∑ i ∈ S, g i b) :
      P a ↔ P b := by
    refine ho a b fun i hi => (hg i hi).2.2 a b ?_
    by_contra hh
    exact he.not_lt (Finset.sum_lt_sum (fun j hj => (hg j hj).1 hab)
      ⟨i,hi,lt_of_le_of_ne ((hg i hi).1 hab) hh⟩)
  intro a b he
  exact (le_total a b).elim (fun h => eq a b h he) fun h => (eq b a h he.symm).symm

set_option maxHeartbeats 850000 in
theorem all_on (h : ∀ i ∈ S, Cuts (A i) (k i)) :
    Cuts (fun x => ∀ i ∈ S, A i x) (∑ i ∈ S, k i) :=
  combine h fun _ _ he => forall_congr' fun i => forall_congr' fun hi => he i hi

end FiveCycle.MinorScore
end

/- Upstream section MinorMenuScore. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMenuScore

open FiveCycle.MinorFilter FiveCycle.MinorScore
variable {ι κ τ : Type} [Fintype ι] [Fintype τ] {A : Menu ι κ τ} {M : ℕ}

set_option maxHeartbeats 850000 in
def args (A : Menu ι κ τ) (M : ℕ) :=
  Finset.Icc 1 M ×ˢ insert A.den (Finset.univ.image A.scale)

set_option maxHeartbeats 850000 in
theorem congr (hl : Legal A M) {f g : Probe}
    (he : ∀ u ∈ args A M, f u.1 u.2 ↔ g u.1 u.2) : OK A f ↔ OK A g := by
  have h1 (q) (hq : q ∈ A.picks) : f (A.first q) A.den ↔ g (A.first q) A.den :=
    he (A.first q,A.den) (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (hl.fst q hq),Finset.mem_insert_self _ _⟩)
  have h2 (i : ι) : omegaSum A i f = omegaSum A i g := by
    refine Finset.sum_congr rfl fun t _ => congrArg (A.wt t * ·)
      (Finset.sum_congr rfl fun p hp => ?_)
    have h : f (shift A i t p) (A.scale i) ↔ g (shift A i t p) (A.scale i) :=
      he (shift A i t p,A.scale i) (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (hl.snd i t p hp),Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem A.scale (Finset.mem_univ i))⟩)
    simp only [h]
  unfold OK
  simp_rw [h2]
  exact and_congr (forall_congr' fun q => forall_congr' fun hq => not_congr (h1 q hq)) Iff.rfl

omit [Fintype τ] in
set_option maxHeartbeats 850000 in
theorem card (A : Menu ι κ τ) (M : ℕ) :
    (args A M).card ≤ M*(Fintype.card ι+1) := by
  rw [args,Finset.card_product,Nat.card_Icc,show M+1-1=M by omega]
  refine Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact Finset.card_image_le.trans (Finset.card_univ.le)

set_option maxHeartbeats 850000 in
theorem cuts (hl : Legal A M) (f : ℕ → ℕ → ℝ → Prop)
    (h : ∀ j, 0 < j → ∀ Q, Cuts (f j Q) (16*j)) :
    Cuts (fun r => OK A (fun j Q => f j Q r)) (M*(Fintype.card ι+1)*(16*M)) := by
  refine MinorScore.weaken (MinorScore.combine (S:=args A M)
    (A:=fun u => f u.1 u.2) (k:=fun _ => 16*M) ?_
    (fun _ _ he => congr hl he)) ?_
  · intro u hu
    obtain ⟨hj,hm⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hu).1
    exact MinorScore.weaken (h _ hj _) (Nat.mul_le_mul_left _ hm)
  · rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card A M)

end FiveCycle.MinorMenuScore
end

/- Upstream section MinorCompanion. -/
section
namespace FiveCycle.MinorCompanion

open MinorLine (Vec det)

noncomputable def tau (z : Vec) (r : ℝ) := (z.1:ℝ)+r*z.2

theorem exists_companion (z : Vec) (hz : MinorFrame.primitive z) :
    ∃ w : Vec, det z w = 1 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 1/2 ≤ tau z r →
      -2*tau z r ≤ tau w r ∧ tau w r ≤ 3*tau z r := by
  have hc : IsCoprime z.1 z.2 := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    exact hz
  obtain ⟨u, v, huv⟩ := hc
  let w₀ : Vec := (-v, u)
  have hw₀ : det z w₀ = 1 := by
    dsimp only [det, w₀]
    linear_combination huv
  let e : ℤ := if 0 ≤ z.2 then 1 else 0
  let k : ℤ := z.1+e*z.2
  have hk_eq : (k:ℝ) = tau z (e:ℝ) := by
    simp only [k, tau, Int.cast_add, Int.cast_mul]
  have heBounds : 0 ≤ (e:ℝ) ∧ (e:ℝ) ≤ 1 := by
    dsimp only [e]
    split_ifs <;> norm_num
  have hmax (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : tau z r ≤ (k:ℝ) := by
    rw [hk_eq]
    apply sub_nonneg.mp
    have he : tau z (e:ℝ)-tau z r = ((e:ℝ)-r)*z.2 := by
      unfold tau
      ring
    rw [he]
    by_cases hs : 0 ≤ z.2
    · have hr : r ≤ (e:ℝ) := by simpa [e, hs] using hr₁
      exact mul_nonneg (sub_nonneg.mpr hr) (by exact_mod_cast hs)
    · have hr : (e:ℝ) ≤ r := by simpa [e, hs] using hr₀
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr)
        (by exact_mod_cast (le_of_not_ge hs))
  by_cases hk : 0 < k
  · let l : ℤ := w₀.1+e*w₀.2
    let q : ℤ := l/k
    let w : Vec := (w₀.1-q*z.1, w₀.2-q*z.2)
    have hw : det z w = 1 := by
      unfold det at hw₀
      dsimp only [det, w]
      linear_combination hw₀
    have hw_rem : w.1+e*w.2 = l % k := by
      calc
        _ = l-k*q := by dsimp only [w, l, k]; ring
        _ = _ := by
          dsimp only [q]
          linear_combination -(Int.emod_add_ediv_mul l k)
    have hw_e : tau w (e:ℝ) = (↑(l % k:ℤ):ℝ) := by
      unfold tau
      exact_mod_cast hw_rem
    have hw_nonneg : 0 ≤ tau w (e:ℝ) := by
      rw [hw_e]
      exact_mod_cast (Int.emod_nonneg l hk.ne')
    have hw_le : tau w (e:ℝ) ≤ (k:ℝ) := by
      rw [hw_e]
      exact_mod_cast (Int.emod_lt_of_pos l hk).le
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hw' : (z.1:ℝ)*w.2-(z.2:ℝ)*w.1 = 1 := by
      unfold det at hw
      exact_mod_cast hw
    refine ⟨w, hw, ?_⟩
    intro r hr₀ hr₁ hs
    have hid : (k:ℝ)*tau w r - tau z r*tau w (e:ℝ) = r-e := by
      rw [hk_eq]
      unfold tau
      linear_combination (r-(e:ℝ))*hw'
    have hs₀ : 0 ≤ tau z r := by linarith only [hs]
    have hlow := mul_nonneg hs₀ hw_nonneg
    have hupp := mul_le_mul_of_nonneg_left hw_le hs₀
    have hprod : 1 ≤ (k:ℝ)*(2*tau z r) := by
      calc
        1 ≤ 2*tau z r := by linarith only [hs]
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁
            (by linarith only [hs] : 0 ≤ 2*tau z r)
    refine ⟨(mul_le_mul_iff_left₀ hk').mp ?_, (mul_le_mul_iff_left₀ hk').mp ?_⟩
    · linarith only [hid, hlow, hprod, hr₀, heBounds.2]
    · linarith only [hid, hupp, hprod, hr₁, heBounds.1]
  · refine ⟨w₀, hw₀, ?_⟩
    intro r hr₀ hr₁ hs
    have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hk)
    linarith only [hs, hmax r hr₀ hr₁, hk']

end FiveCycle.MinorCompanion
end

/- Upstream section MinorFiniteProbe. -/
section
namespace FiveCycle.MinorFiniteProbe

open MinorCompanion (tau)
open MinorLine (Vec det dot)

def probe (z w : Vec) (j Q : ℕ) (r : ℝ) : Prop :=
  ∃ m ∈ Finset.Icc (-(2*(j:ℤ))-1) (3*(j:ℤ)+1),
    (Q:ℝ)*|(j:ℝ)*tau w r - (m:ℝ)*tau z r| ≤ tau z r

theorem count {j : ℕ} (hj : 0 < j) :
    (Finset.Icc (-(2*(j:ℤ))-1) (3*(j:ℤ)+1)).card ≤ 8*j := by
  rw [Int.card_Icc]
  omega

theorem bad_iff {z w : Vec} {u c s d : ℤ} {j Q : ℕ}
    (he : u*d-s*c = 1) (hs : 0 < s) (hw : det z w = 1)
    (hj : 0 < j) (hQ : 0 < Q) (hlo : (j:ℤ) < dot s d z)
    (hwl : -2*tau z ((d:ℝ)/s) ≤ tau w ((d:ℝ)/s))
    (hwu : tau w ((d:ℝ)/s) ≤ 3*tau z ((d:ℝ)/s)) :
    MinorLine.Bad z s d j 1 Q ↔ probe z w j Q ((d:ℝ)/s) := by
  let r : ℝ := (d:ℝ)/s
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hdot (p : Vec) : (dot s d p:ℝ) = (s:ℝ)*tau p r := by
    have heq : (s:ℝ)*(r*(p.2:ℝ)) = (d:ℝ)*p.2 := by
      rw [← mul_assoc]
      dsimp only [r]
      rw [mul_div_cancel₀ _ hs'.ne']
    rw [tau, mul_add, heq]
    simp only [dot, Int.cast_add, Int.cast_mul]
  have hz₀ : 0 < (dot s d z:ℝ) := by
    exact_mod_cast ((Int.natCast_nonneg j).trans_lt hlo)
  have hz' : 0 < tau z r := (mul_lt_mul_iff_right₀ hs').mp (by
    simpa only [mul_zero, ← hdot z] using hz₀)
  have hcast (m : ℤ) :
      (Q:ℤ)*|(j:ℤ)*dot s d w-m*dot s d z| ≤ (1:ℤ)*dot s d z ↔
        (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r := by
    calc
      _ ↔ (Q:ℝ)*|(j:ℝ)*(dot s d w:ℝ)-(m:ℝ)*(dot s d z:ℝ)| ≤ (dot s d z:ℝ) := by
        rw [one_mul]
        exact_mod_cast Iff.rfl
      _ ↔ (s:ℝ)*((Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r|) ≤ (s:ℝ)*tau z r := by
        rw [hdot w, hdot z, show (j:ℝ)*((s:ℝ)*tau w r)-(m:ℝ)*((s:ℝ)*tau z r) =
          (s:ℝ)*((j:ℝ)*tau w r-(m:ℝ)*tau z r) by ring]
        rw [abs_mul, abs_of_pos hs', mul_left_comm (Q:ℝ) (s:ℝ)]
      _ ↔ _ := mul_le_mul_iff_right₀ hs'
  change MinorLine.Bad z s d j 1 Q ↔ probe z w j Q r
  rw [MinorLine.linear he hw hj hlo 1 Q]
  constructor
  · rintro ⟨m, hm⟩
    have hm' := (hcast m).mp hm
    refine ⟨m, Finset.mem_Icc.mpr ?_, hm'⟩
    have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (Nat.succ_le_of_lt hQ)
    have hdiff : |(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r := by
      calc
        _ ≤ (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ₁
            (abs_nonneg ((j:ℝ)*tau w r-(m:ℝ)*tau z r))
        _ ≤ _ := hm'
    have hl := mul_le_mul_of_nonneg_left hwl (Nat.cast_nonneg (α := ℝ) j)
    have hu := mul_le_mul_of_nonneg_left hwu (Nat.cast_nonneg (α := ℝ) j)
    change (j:ℝ)*(-2*tau z r) ≤ (j:ℝ)*tau w r at hl
    change (j:ℝ)*tau w r ≤ (j:ℝ)*(3*tau z r) at hu
    have hleft : (-(2*(j:ℝ))-1)*tau z r ≤ (m:ℝ)*tau z r := by
      linarith only [hl, (abs_le.mp hdiff).2]
    have hright : (m:ℝ)*tau z r ≤ (3*(j:ℝ)+1)*tau z r := by
      linarith only [hu, (abs_le.mp hdiff).1]
    exact ⟨by exact_mod_cast (mul_le_mul_iff_left₀ hz').mp hleft,
      by exact_mod_cast (mul_le_mul_iff_left₀ hz').mp hright⟩
  · rintro ⟨m, _, hm⟩
    exact ⟨m, (hcast m).mpr hm⟩

end FiveCycle.MinorFiniteProbe
end

/- Upstream section MinorProbeCuts. -/
section
open scoped BigOperators

namespace FiveCycle.MinorProbeCuts

open MinorScore (Cuts)
open MinorLine (Vec)
open MinorCompanion (tau)
open MinorFiniteProbe (probe)

theorem le (a b c d : ℝ) : Cuts (fun x => a+x*b ≤ c+x*d) 1 := by
  by_cases hbd : b ≤ d
  · apply MinorScore.mono
    intro x y hxy hx
    have hstep := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hbd)
    nlinarith only [hx, hstep]
  · apply MinorScore.anti
    intro x y hxy hy
    have hstep := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (le_of_not_ge hbd))
    nlinarith only [hy, hstep]

theorem lt (a b c d : ℝ) : Cuts (fun x => a+x*b < c+x*d) 1 := by
  by_cases hbd : b ≤ d
  · apply MinorScore.mono
    intro x y hxy hx
    have hstep := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hbd)
    nlinarith only [hx, hstep]
  · apply MinorScore.anti
    intro x y hxy hy
    have hstep := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (le_of_not_ge hbd))
    nlinarith only [hy, hstep]

private theorem witness (z w : Vec) (j Q : ℕ) (m : ℤ) :
    Cuts (fun r => (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r) 2 := by
  let a : ℝ := (Q:ℝ)*((j:ℝ)*w.1-(m:ℝ)*z.1)
  let b : ℝ := (Q:ℝ)*((j:ℝ)*w.2-(m:ℝ)*z.2)
  refine MinorScore.change
    (MinorScore.both (le (-(z.1:ℝ)) (-(z.2:ℝ)) a b) (le a b z.1 z.2)) ?_
  intro r
  have he : (Q:ℝ)*((j:ℝ)*tau w r-(m:ℝ)*tau z r) = a+r*b := by
    dsimp only [tau, a, b]
    ring
  have ha : (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| = |a+r*b| := by
    rw [← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q)]
  change (-(z.1:ℝ)+r * -(z.2:ℝ) ≤ a+r*b ∧ a+r*b ≤ (z.1:ℝ)+r*z.2) ↔
    (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r
  rw [ha, abs_le, tau]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1], h.2⟩

theorem cuts (z w : Vec) {j : ℕ} (hj : 0 < j) (Q : ℕ) :
    Cuts (probe z w j Q) (16*j) := by
  let M := Finset.Icc (-(2*(j:ℤ))-1) (3*(j:ℤ)+1)
  let A (m : ℤ) (r : ℝ) := (Q:ℝ)*|(j:ℝ)*tau w r-(m:ℝ)*tau z r| ≤ tau z r
  have hc : Cuts (probe z w j Q) (∑ _ ∈ M, 2) := by
    apply MinorScore.combine (S := M) (A := A) (k := fun _ => 2)
    · intro m _
      exact witness z w j Q m
    · intro r t h
      change (∃ m ∈ M, A m r) ↔ ∃ m ∈ M, A m t
      constructor
      · rintro ⟨m, hm, hr⟩
        exact ⟨m, hm, (h m hm).mp hr⟩
      · rintro ⟨m, hm, ht⟩
        exact ⟨m, hm, (h m hm).mpr ht⟩
  apply MinorScore.weaken hc
  rw [Finset.sum_const, nsmul_eq_mul]
  change M.card*2 ≤ 16*j
  have hM : M.card ≤ 8*j := MinorFiniteProbe.count hj
  omega

end FiveCycle.MinorProbeCuts
end

/- Upstream section MinorAngleTest. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAngleTest

open FiveCycle.MinorCase FiveCycle.MinorTemplate

open FiveCycle.MinorRoot FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorNormal
open FiveCycle.MinorPlace FiveCycle.MinorPower

open FiveCycle.MinorLine FiveCycle.MinorCompanion FiveCycle.MinorScore
set_option maxHeartbeats 850000 in
abbrev Loc (d : Data) := Place d.I d.P (width d.b+1)

set_option maxHeartbeats 850000 in
noncomputable def mate (z : Vec) : Vec :=
  if h : primitive z then (MinorCompanion.exists_companion z h).choose else (0,0)

set_option maxHeartbeats 850000 in
def testAt (d : Data) (a : Loc d) (r : ℝ) :=
  MinorFilter.OK (MinorMenu.data 8000 d.b d.y a.1)
    (fun j Q => MinorFiniteProbe.probe a.2 (mate a.2) j Q r)

set_option maxHeartbeats 850000 in
theorem legal (d : Data) (a : Loc d) :
    MinorFilter.Legal (MinorMenu.data 8000 d.b d.y a.1) (2^n d.b) := by
  apply MinorMenu.legal d.hf d.hy
  refine le_trans (Nat.mul_le_mul_right _ ?_) d.short
  rw [← MinorCase.size]
  omega

set_option maxHeartbeats 850000 in
theorem cuts (d : Data) (a : Loc d) : Cuts (testAt d a) (2^(3*n d.b+4)) := by
  have hn := (MinorBudget.base d.hb).1
  have ht : Fintype.card ↥d.I+1 ≤ 2^(n d.b) := by
    rw [Fintype.card_coe,d.hf.card]
    exact le_trans (by decide : 8000+1 ≤ 2^32) (Nat.pow_le_pow_right (by decide) hn)
  apply MinorScore.weaken (MinorMenuScore.cuts (legal d a)
    (MinorFiniteProbe.probe a.2 (mate a.2)) (fun _ hj Q => MinorProbeCuts.cuts _ _ hj Q))
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)) ?_
  rw [show (16:ℕ) = 2^4 by decide,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 850000 in
theorem test (d : Data) (a : Loc d) (ha : primitive a.2)
    {u c s k : ℤ} (he : u*k-s*c = 1) (hs : 0 < s) (hk : 0 ≤ k) (hu : k ≤ s)
    (ht : 1/2 ≤ tau a.2 ((k:ℝ)/s)) (hbig : ↑(2^n d.b:ℕ) < dot s k a.2) :
    MinorAngular.check 8000 d.b d.y s k a.1 a.2 ↔ testAt d a ((k:ℝ)/s) := by
  have hm : mate a.2 = (exists_companion a.2 ha).choose := dif_pos ha
  obtain ⟨hdet,hw⟩ := (exists_companion a.2 ha).choose_spec
  rw [← hm] at hdet hw
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have h1 : 0 ≤ (k:ℝ)/s := div_nonneg (by exact_mod_cast hk) hs'.le
  have h2 : (k:ℝ)/s ≤ 1 := (div_le_one hs').mpr (by exact_mod_cast hu)
  obtain ⟨hlo,hhi⟩ := hw _ h1 h2 ht
  apply MinorMenuScore.congr (legal d a)
  rintro ⟨j,Q⟩ h
  obtain ⟨hj,hq⟩ := Finset.mem_product.mp h
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  have hp : 0 < (j,Q).2 := by
    rcases Finset.mem_insert.mp hq with hh|hh
    · exact hh.symm ▸ (legal d a).pos
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
    exact hi ▸ (legal d a).size i
  exact MinorFiniteProbe.bad_iff he hs hdet hj hp
    (lt_of_le_of_lt (Int.ofNat_le.mpr hj') hbig) hlo hhi

end FiveCycle.MinorAngleTest
end

/- Upstream section MinorSlotDvd. -/
section
open scoped BigOperators Classical
open FiveCycle.BandFamily FiveCycle.MinorArray

namespace FiveCycle.MinorSlotDvd

variable {J b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
private def slot (X : Arr I P m) (z : Fin m × ↥I) : ℕ := (X z.1 z.2).val

set_option maxHeartbeats 850000 in
private theorem total_eq_prod (X : Arr I P m) : total X = ∏ z, slot X z :=
  (Fintype.prod_prod_type (slot X)).symm

set_option maxHeartbeats 850000 in
private theorem slot_pairwise (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : MinorArray.Unique X) :
    Pairwise (fun a b => IsRelPrime (slot X a) (slot X b)) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ hn
  apply Nat.coprime_iff_isRelPrime.mp
  apply (Nat.coprime_primes (MinorTag.is_prime hf (X j) i) (MinorTag.is_prime hf (X k) l)).mpr
  intro he
  have hil : i = l := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (BandFamily.disjoint hf hg i.property l.property hne)
      (X j i).property (he.symm ▸ (X k l).property)
  subst l
  exact hn (Prod.ext (hu i (Subtype.ext he)) rfl)

set_option maxHeartbeats 850000 in
theorem squarefree (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : MinorArray.Unique X) : Squarefree (total X) := by
  rw [total_eq_prod X]
  exact Finset.squarefree_prod_of_pairwise_isCoprime ((slot_pairwise hf hg X hu).set_pairwise _)
    (fun z _ => (MinorTag.is_prime hf (X z.1) z.2).squarefree)

set_option maxHeartbeats 850000 in
theorem dvd_iff (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (hu : MinorArray.Unique X) (x : ℕ) :
    total X ∣ x ↔ ∀ (i : ↥I) (j : Fin m), (X j i).val ∣ x := by
  rw [total_eq_prod X]
  constructor
  · intro hd i j
    exact (Finset.dvd_prod_of_mem (slot X) (Finset.mem_univ (j,i))).trans hd
  · intro hd
    exact Fintype.prod_dvd_of_isRelPrime (slot_pairwise hf hg X hu) (fun z => hd z.2 z.1)

end FiveCycle.MinorSlotDvd
end

/- Upstream section MinorProjective. -/
section
open FiveCycle.MinorLine (Vec)
open FiveCycle.MinorFrame (primitive)

namespace FiveCycle.MinorProjective

set_option maxHeartbeats 850000 in
noncomputable def code (p : ℕ) (z : Vec) : Fin (p+1) := by
  classical
  exact if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    if (z.1 : ZMod p) = 0 then
      Fin.last p
    else
      ⟨((z.2 : ZMod p) / (z.1 : ZMod p)).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩
  else 0

set_option maxHeartbeats 850000 in
private theorem reduced_nonzero {p : ℕ} (hp : p.Prime) {z : Vec} (hz : primitive z) :
    (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0 := by
  by_cases h₁ : (z.1 : ZMod p) = 0
  · right
    intro h₂
    have hd₁ := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z.1 p).mp h₁)
    have hd₂ := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z.2 p).mp h₂)
    have hd := Nat.dvd_gcd hd₁ hd₂
    rw [show z.1.natAbs.gcd z.2.natAbs = 1 from hz] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  · exact Or.inl h₁

set_option maxHeartbeats 850000 in
theorem eq_iff_of_nonzero {p : ℕ} (hp : p.Prime) {z v : Vec}
    (hz : (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0)
    (hv : (v.1 : ZMod p) ≠ 0 ∨ (v.2 : ZMod p) ≠ 0) :
    code p z = code p v ↔ (p : ℤ) ∣ MinorLine.det z v := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hval (x : Vec) : (code p x).val =
      if (x.1 : ZMod p) = 0 then p else ((x.2 : ZMod p) / (x.1 : ZMod p)).val := by
    simp only [code, dif_pos hp]
    split <;> rfl
  rw [Fin.ext_iff, hval z, hval v, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [MinorLine.det, Int.cast_sub, Int.cast_mul, sub_eq_zero]
  by_cases hz₁ : (z.1 : ZMod p) = 0
  · by_cases hv₁ : (v.1 : ZMod p) = 0
    · simp [hz₁, hv₁]
    · have hz₂ := hz.resolve_left (fun h => h hz₁)
      have hl := ZMod.val_lt ((v.2 : ZMod p) / (v.1 : ZMod p))
      rw [if_pos hz₁, if_neg hv₁, hz₁, zero_mul]
      exact iff_of_false hl.ne' (fun he => (mul_ne_zero hz₂ hv₁) he.symm)
  · by_cases hv₁ : (v.1 : ZMod p) = 0
    · have hv₂ := hv.resolve_left (fun h => h hv₁)
      have hl := ZMod.val_lt ((z.2 : ZMod p) / (z.1 : ZMod p))
      rw [if_neg hz₁, if_pos hv₁, hv₁, mul_zero]
      exact iff_of_false hl.ne (mul_ne_zero hz₁ hv₂)
    · rw [if_neg hz₁, if_neg hv₁, (ZMod.val_injective p).eq_iff,
        div_eq_div_iff hz₁ hv₁, mul_comm (v.2 : ZMod p)]
      exact eq_comm

set_option maxHeartbeats 850000 in
theorem eq_iff {p : ℕ} (hp : p.Prime) {z v : Vec} (hz : primitive z) (hv : primitive v) :
    code p z = code p v ↔ (p : ℤ) ∣ MinorLine.det z v :=
  eq_iff_of_nonzero hp (reduced_nonzero hp hz) (reduced_nonzero hp hv)

set_option maxHeartbeats 850000 in
theorem line {p : ℕ} (hp : p.Prime) {z : Vec} (hz : primitive z) {u c : ℤ}
    (hc : primitive (u,c)) :
    (p : ℤ) ∣ MinorLine.dot u c z ↔ code p z = code p (-c,u) := by
  have hv : primitive (-c,u) := by
    change (-c).natAbs.Coprime u.natAbs
    rw [Int.natAbs_neg]
    exact Nat.Coprime.symm hc
  have he : MinorLine.det z (-c,u) = MinorLine.dot u c z := by
    dsimp [MinorLine.det, MinorLine.dot]
    ring
  rw [← he]
  exact (eq_iff hp hz hv).symm

end FiveCycle.MinorProjective
end
