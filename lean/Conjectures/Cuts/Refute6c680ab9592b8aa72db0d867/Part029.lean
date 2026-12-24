import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part028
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
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.MinorMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorMoment

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open Filter BPSW.MinorTarget BPSW.MinorPower BPSW.MinorTransfer BPSW.MinorFixed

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound 8000) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MinorFixed.not_correct_ss (estimate h)

end BPSW.MinorMoment
end

/- Adapted from BPSW.MinorGroup in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorGroup

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal BPSW.MinorTarget BPSW.MinorChange BPSW.MinorTransfer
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

end BPSW.MinorGroup
end

/- Adapted from BPSW.MinorVisits in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorVisits

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPinned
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

end BPSW.MinorVisits
end

/- Adapted from BPSW.MinorSwitch in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSwitch

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPinned BPSW.MinorPaired BPSW.MinorVisits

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

end BPSW.MinorSwitch
end

/- Adapted from BPSW.MinorTemplate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorTemplate

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorTarget BPSW.MinorNormal BPSW.MinorTransfer BPSW.MinorVisits
open BPSW.MinorPaired BPSW.MinorForward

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

end BPSW.MinorTemplate
end

/- Adapted from BPSW.MinorWeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorWeight

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPinned BPSW.MinorPaired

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

end BPSW.MinorWeight
end

/- Adapted from BPSW.MinorClipSize in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorClipSize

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

end BPSW.MinorClipSize
end

/- Adapted from BPSW.MinorArrowCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BandFamily BPSW.TagChoice BPSW.MinorArray BPSW.MinorPad BPSW.MinorLabel

namespace BPSW.MinorArrowCount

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

end BPSW.MinorArrowCount
end

/- Adapted from BPSW.MinorAllowance in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAllowance

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorTemplate BPSW.MinorLabel BPSW.MinorTarget BPSW.MinorPlace BPSW.MinorForward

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

end BPSW.MinorAllowance
end

/- Adapted from BPSW.MinorApprox in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorApprox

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

end BPSW.MinorApprox
end

/- Adapted from BPSW.MinorBudget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorBudget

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

end BPSW.MinorBudget
end

/- Adapted from BPSW.MinorCase in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorCase

open Filter BPSW.TagChoice BPSW.MinorCell BPSW.MinorPower BPSW.MinorTarget
open BPSW.MinorTemplate BPSW.BandFamily BPSW.PairTags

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

set_option maxHeartbeats 400000 in
theorem not_correct_ss (h : Supply) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MinorMoment.not_correct_ss (bound h)

end BPSW.MinorCase
end

/- Adapted from BPSW.MinorSquareTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.MinorSquareTail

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

end BPSW.MinorSquareTail
end

/- Adapted from BPSW.MinorScore in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorScore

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

end BPSW.MinorScore
end

/- Adapted from BPSW.MinorMenuScore in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorMenuScore

open BPSW.MinorFilter BPSW.MinorScore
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

end BPSW.MinorMenuScore
end

/- Adapted from BPSW.MinorCompanion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorCompanion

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

end BPSW.MinorCompanion
end

/- Adapted from BPSW.MinorFiniteProbe in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorFiniteProbe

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

end BPSW.MinorFiniteProbe
end

/- Adapted from BPSW.MinorProbeCuts in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.MinorProbeCuts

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

end BPSW.MinorProbeCuts
end

/- Adapted from BPSW.MinorAngleTest in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAngleTest

open BPSW.MinorCase BPSW.MinorTemplate

open BPSW.MinorRoot BPSW.MinorTarget BPSW.MinorArray BPSW.MinorFrame BPSW.MinorNormal
open BPSW.MinorPlace BPSW.MinorPower

open BPSW.MinorLine BPSW.MinorCompanion BPSW.MinorScore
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

end BPSW.MinorAngleTest
end

/- Adapted from BPSW.MinorSlotDvd in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BandFamily BPSW.MinorArray

namespace BPSW.MinorSlotDvd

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

end BPSW.MinorSlotDvd
end

/- Adapted from BPSW.MinorProjective in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.MinorLine (Vec)
open BPSW.MinorFrame (primitive)

namespace BPSW.MinorProjective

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

end BPSW.MinorProjective
end

/- Adapted from BPSW.MinorEnvironment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorEnvironment

open BPSW.BandFamily BPSW.MinorArray BPSW.MinorPlace BPSW.MinorProjective
open BPSW.MinorFrame BPSW.MinorRoot
variable {J b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
def pool (I : Finset ℕ) (P : ℕ → Finset ℕ) := I.biUnion P
set_option maxHeartbeats 850000 in
abbrev Env (I : Finset ℕ) (P : ℕ → Finset ℕ) := (p : ↥(pool I P)) → Fin (p.val+1)

set_option maxHeartbeats 850000 in
def index (X : Arr I P m) (i : ↥I) (j : Fin m) : ↥(pool I P) :=
  ⟨(X j i).val,Finset.mem_biUnion.mpr ⟨i.val,i.property,(X j i).property⟩⟩

set_option maxHeartbeats 850000 in
def observed (a : Place I P m) (w : Env I P) :=
  ∀ (i : ↥I) (j : Fin m), w (index a.1 i j) = code (a.1 j i).val a.2

set_option maxHeartbeats 850000 in
noncomputable def actual (I : Finset ℕ) (P : ℕ → Finset ℕ) (u c : ℤ) : Env I P :=
  fun p => code p.val (-c,u)

set_option maxHeartbeats 850000 in
theorem prime (hf : Family J b I P) (p : ↥(pool I P)) : p.val.Prime := by
  obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp p.property
  exact (Finset.mem_filter.mp (hf.band i hi hp)).2

set_option maxHeartbeats 850000 in
theorem observed_iff (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    {a : Place I P m} (hx : MinorArray.Unique a.1) (hz : primitive a.2)
    {u c : ℤ} (hc : primitive (u,c)) :
    observed a (actual I P u c) ↔ (total a.1:ℤ) ∣ MinorLine.dot u c a.2 := by
  rw [Int.natCast_dvd,MinorSlotDvd.dvd_iff hf hg _ hx]
  unfold observed
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Int.natCast_dvd,MinorProjective.line (MinorTag.is_prime hf (a.1 j) i) hz hc]
  exact eq_comm

set_option maxHeartbeats 850000 in
theorem row_primitive {U V : ℕ} {g : Root} (hU : 0 < U) (hV : 0 < V)
    (hg : g ∈ roots U V) : primitive (g.1,c g) := by
  have h := MinorRoot.det hU hV hg
  have hd : (↑(g.1.gcd (c g).natAbs):ℤ) ∣ 1 := by
    rw [← h]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
    · exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _
  simpa only [primitive,Int.natAbs_natCast,Nat.Coprime] using
    Nat.dvd_one.mp (by simpa only [Int.natCast_dvd,Int.natAbs_one] using hd :
      g.1.gcd (c g).natAbs ∣ 1)

end BPSW.MinorEnvironment
end

/- Adapted from BPSW.MinorMidpoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorMidpoint

open BPSW.MinorCase BPSW.MinorTarget BPSW.MinorPlace BPSW.MinorEnvironment
open BPSW.MinorTemplate BPSW.MinorArray BPSW.MinorPower

set_option maxHeartbeats 850000 in
abbrev Point := ℕ × ℕ × ℕ
set_option maxHeartbeats 850000 in
def grid (R : ℕ) : Finset Point :=
  Finset.Ico R (16*R) ×ˢ (Finset.Ico R (2*R) ×ˢ Finset.range R)

set_option maxHeartbeats 850000 in
def res (d : Data) : ℕ := 2^(80*(n d.b)^2)
set_option maxHeartbeats 850000 in
def H (d : Data) : ℕ := 2^d.i*2^d.y
set_option maxHeartbeats 850000 in
abbrev Site (d : Data) := Place d.I d.P (width d.b+1)
set_option maxHeartbeats 850000 in
abbrev Choice (d : Data) := Env d.I d.P

set_option maxHeartbeats 850000 in
noncomputable def center (R a : ℕ) : ℝ := ((2*a+1:ℕ):ℝ) / (2*R:ℕ)
set_option maxHeartbeats 850000 in
noncomputable def tau (z : MinorLine.Vec) (r : ℝ) := (z.1:ℝ)+r*z.2

set_option maxHeartbeats 850000 in
def spatial (h f : ℕ) (z : MinorLine.Vec) (x y r : ℝ) :=
  let u := x*tau z r
  let v := y*tau z r
  1 ≤ u ∧ u ≤ 16 ∧ 1 < v ∧ v ≤ 2 ∧ (f:ℝ) < h*u ∧ h*u ≤ 2*f

set_option maxHeartbeats 850000 in
def pass (d : Data) (t : Point) (a : Site d) :=
  spatial (H d) (total a.1) a.2 (center (res d) t.1)
    (center (res d) t.2.1) (center (res d) t.2.2) ∧
  MinorAngular.check 8000 d.b d.y ↑(2*res d:ℕ) ↑(2*t.2.2+1:ℕ) a.1 a.2

set_option maxHeartbeats 850000 in
noncomputable def space (d : Data) (t : Point) : Finset (Site d) :=
  (base d.I d.P (width d.b+1) (Z d)).filter (pass d t)

set_option maxHeartbeats 850000 in
noncomputable def active (d : Data) (g : Point × Choice d) : Finset (Site d) :=
  (space d g.1).filter fun a => observed a g.2

set_option maxHeartbeats 850000 in
theorem card (R : ℕ) : ((grid R).card:ℝ) = 15*(R:ℝ)^3 := by
  simp only [grid,Finset.card_product,Nat.card_Ico,Finset.card_range,
    show 16*R-R = 15*R by omega, show 2*R-R = R by omega]
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem inside {R a j : ℕ} (ha : a ∈ Finset.Ico (j*R) ((j+1)*R)) :
    (j:ℝ) < center R a ∧ center R a < j+1 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ha
  rw [Nat.succ_mul] at hu
  have hr : 0 < R := by omega
  have hp : (0:ℝ) < ↑(2*R:ℕ) := by positivity
  rw [center,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · exact_mod_cast (show j*(2*R) < 2*a+1 by rw [mul_left_comm]; omega)
  · exact_mod_cast (show 2*a+1 < (j+1)*(2*R) by rw [mul_left_comm (j+1) 2 R,Nat.succ_mul j R]; omega)

set_option maxHeartbeats 850000 in
theorem sub (d : Data) (g : Point × Choice d) :
    active d g ⊆ base d.I d.P (width d.b+1) (Z d) :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

end BPSW.MinorMidpoint
end

/- Adapted from BPSW.MinorMesh in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.MinorMesh

theorem bound (a b x y : ℝ) (hx : 0 < x) (F : ℝ → Prop)
    (hF : ∀ z, F z → a ≤ z ∧ z ≤ b)
    (h : ∀ z, a < z → z < b → F z)
    (S : Finset ℕ) (hS : ∀ i : ℕ, F (((i:ℝ)+y)/x) → i ∈ S)
    (hleft : -1 ≤ x*a-y) :
    |((S.filter fun i : ℕ => F (((i:ℝ)+y)/x)).card:ℝ) - x*max (b-a) 0| ≤ 2 := by
  let U := S.filter fun i : ℕ => F (((i:ℝ)+y)/x)
  change |(U.card:ℝ) - x*max (b-a) 0| ≤ 2
  by_cases hab : a ≤ b
  · let A := x*a-y
    let B := x*b-y
    have hAB : A ≤ B := by
      dsimp only [A, B]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hab hx.le) y
    have hfloor : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_mono hAB
    have hfloorA : (-1:ℤ) ≤ ⌊A⌋ := Int.le_floor.mpr (by exact_mod_cast hleft)
    have hUpper : U.card ≤ (Finset.Icc ⌊A⌋ ⌊B⌋).card := by
      apply Finset.card_le_card_of_injOn (fun i : ℕ => (i:ℤ))
      · intro i hi
        have hz := hF _ (Finset.mem_filter.mp hi).2
        have ha := (le_div_iff₀ hx).mp hz.1
        have hb := (div_le_iff₀ hx).mp hz.2
        have hAi : A ≤ (i:ℝ) := by dsimp only [A]; linarith only [ha]
        have hiB : (i:ℝ) ≤ B := by dsimp only [B]; linarith only [hb]
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact_mod_cast (Int.floor_le A).trans hAi
        · exact Int.le_floor.mpr (by simpa only [Int.cast_natCast] using hiB)
      · intro i _ j _ hij
        change (i:ℤ) = (j:ℤ) at hij
        exact_mod_cast hij
    have hLower : (Finset.Ico (⌊A⌋+1) ⌊B⌋).card ≤ U.card := by
      have hnonneg (i : ℤ) (hi : i ∈ Finset.Ico (⌊A⌋+1) ⌊B⌋) : 0 ≤ i := by
        have hlo := (Finset.mem_Ico.mp hi).1
        omega
      apply Finset.card_le_card_of_injOn Int.toNat
      · intro i hi
        have hvals : (i.toNat:ℤ) = i := Int.toNat_of_nonneg (hnonneg i hi)
        have hre : (i.toNat:ℝ) = (i:ℝ) := by exact_mod_cast hvals
        obtain ⟨hli, hir⟩ := Finset.mem_Ico.mp hi
        have hlr : (⌊A⌋:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast hli
        have hrr : (i:ℝ) < (⌊B⌋:ℝ) := by exact_mod_cast hir
        have hAi : A < (i.toNat:ℝ) := by rw [hre]; exact (Int.lt_floor_add_one A).trans_le hlr
        have hiB : (i.toNat:ℝ) < B := by rw [hre]; exact hrr.trans_le (Int.floor_le B)
        have hmem : F (((i.toNat:ℝ)+y)/x) := by
          apply h
          · apply (lt_div_iff₀ hx).mpr
            dsimp only [A] at hAi
            linarith only [hAi]
          · apply (div_lt_iff₀ hx).mpr
            dsimp only [B] at hiB
            linarith only [hiB]
        exact Finset.mem_filter.mpr ⟨hS _ hmem, hmem⟩
      · intro i hi j hj hij
        have he := congrArg (fun k : ℕ => (k:ℤ)) hij
        change (i.toNat:ℤ) = (j.toNat:ℤ) at he
        simpa only [Int.toNat_of_nonneg (hnonneg i hi), Int.toNat_of_nonneg (hnonneg j hj)] using he
    rw [Int.card_Icc] at hUpper
    rw [Int.card_Ico] at hLower
    have hu : (U.card:ℤ) ≤ ⌊B⌋+1-⌊A⌋ := by omega
    have hl : ⌊B⌋-(⌊A⌋+1) ≤ (U.card:ℤ) := by omega
    have hur : (U.card:ℝ) ≤ (⌊B⌋:ℝ)+1-(⌊A⌋:ℝ) := by exact_mod_cast hu
    have hlr : (⌊B⌋:ℝ)-((⌊A⌋:ℝ)+1) ≤ (U.card:ℝ) := by exact_mod_cast hl
    have hdist : x*(b-a) = B-A := by
      dsimp only [A, B]
      rw [mul_sub]
      linarith
    rw [max_eq_left (sub_nonneg.mpr hab), hdist]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hlr, Int.floor_le A, Int.lt_floor_add_one B]
    · linarith only [hur, Int.floor_le B, Int.lt_floor_add_one A]
  · have hU : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ha, hb⟩ := hF _ (Finset.mem_filter.mp hi).2
      exact hab (ha.trans hb)
    simp [hU, max_eq_right (sub_nonpos.mpr (le_of_not_ge hab))]

end BPSW.MinorMesh
end

/- Adapted from BPSW.MinorPeriodic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.MinorPeriodic

private theorem remainder (g : ℕ → ℝ) (m : ℕ) (hp : Function.Periodic g m)
    (hzero : ∑ i ∈ Finset.range m, g i = 0) (N : ℕ) :
    (∑ i ∈ Finset.range N, g i) = ∑ i ∈ Finset.range (N % m), g i := by
  have shift (k i : ℕ) : g (m*k+i) = g i := by
    rw [Nat.add_comm, Nat.mul_comm m k]
    exact hp.nat_mul k i
  have whole (k : ℕ) : (∑ i ∈ Finset.range (m*k), g i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      exact (Finset.sum_congr rfl (fun i _ => shift k i)).trans hzero
  calc
    (∑ i ∈ Finset.range N, g i) =
        ∑ i ∈ Finset.range (m*(N/m)+N % m), g i := by
      rw [Nat.add_comm, Nat.mod_add_div]
    _ = ∑ i ∈ Finset.range (N % m), g (m*(N/m)+i) := by
      rw [Finset.sum_range_add, whole, zero_add]
    _ = _ := Finset.sum_congr rfl (fun i _ => shift (N/m) i)

theorem bound (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i)
    (a b : ℕ) (hab : a ≤ b) :
    |(∑ i ∈ Finset.Ico a b, f i) -
      ((b:ℝ)-a)*((∑ i : Fin m, f i.val)/(m:ℝ))| ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  let c := (∑ i ∈ Finset.range m, f i)/(m:ℝ)
  let g (i : ℕ) := f i - c
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc₀ : 0 ≤ c :=
    div_nonneg (Finset.sum_nonneg (fun i _ => (hf i).1)) hm'.le
  have hc₁ : c ≤ 1/(m:ℝ) := by
    apply (div_le_iff₀ hm').2
    calc
      _ ≤ ∑ _ ∈ Finset.range m, (1:ℝ)/(m:ℝ) :=
        Finset.sum_le_sum (fun i _ => (hf i).2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsmall (i : ℕ) : |g i| ≤ 1/(m:ℝ) := by
    change |f i - c| ≤ _
    exact abs_le.mpr ⟨by linarith only [hc₁, (hf i).1],
      by linarith only [hc₀, (hf i).2]⟩
  have hzero : ∑ i ∈ Finset.range m, g i = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, c,
      mul_div_cancel₀ _ hm'.ne', sub_self]
  have hg : Function.Periodic g m := fun i => by simp only [g, hp i]
  have hprefix (N : ℕ) : |∑ i ∈ Finset.range N, g i| ≤ 1 := by
    rw [remainder g m hg hzero N]
    calc
      _ ≤ ∑ i ∈ Finset.range (N % m), |g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (N % m), (1:ℝ)/(m:ℝ) :=
        Finset.sum_le_sum (fun i _ => hsmall i)
      _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
        apply (div_le_iff₀ hm').2
        rw [one_mul]
        exact_mod_cast (Nat.mod_lt N hm).le
  have he : (∑ i ∈ Finset.Ico a b, g i) =
      (∑ i ∈ Finset.Ico a b, f i)-((b:ℝ)-a)*c := by
    change (∑ i ∈ Finset.Ico a b, (f i-c)) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
  change |(∑ i ∈ Finset.Ico a b, f i)-((b:ℝ)-a)*c| ≤ 2
  rw [← he, Finset.sum_Ico_eq_sub g hab]
  calc
    _ ≤ |∑ i ∈ Finset.range b, g i| + |∑ i ∈ Finset.range a, g i| := abs_sub _ _
    _ ≤ 2 := by linarith only [hprefix a, hprefix b]

end BPSW.MinorPeriodic
end

/- Adapted from BPSW.MinorMeshWeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorMeshWeight

theorem average_bounds (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) :
    0 ≤ (∑ i : Fin m, f i.val)/(m:ℝ) ∧
      (∑ i : Fin m, f i.val)/(m:ℝ) ≤ 1/(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Fin.sum_univ_eq_sum_range]
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => (hf i).1)) hm'.le, ?_⟩
  apply (div_le_iff₀ hm').2
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (1:ℝ)/(m:ℝ) :=
      Finset.sum_le_sum (fun i _ => (hf i).2)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem bound (a b x y : ℝ) (hx : 0 < x) (F : ℝ → Prop)
    (hF : ∀ z, F z → a ≤ z ∧ z ≤ b)
    (h : ∀ z, a < z → z < b → F z)
    (hinterval : ∀ u v w, u ≤ v → v ≤ w → F u → F w → F v)
    (S : Finset ℕ) (hS : ∀ i : ℕ, F (((i:ℝ)+y)/x) → i ∈ S)
    (hleft : -1 ≤ x*a-y)
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ S.filter (fun i : ℕ => F (((i:ℝ)+y)/x)), f i) -
      x*max (b-a) 0*((∑ i : Fin m, f i.val)/(m:ℝ))| ≤ 4 := by
  let z (i : ℕ) := ((i:ℝ)+y)/x
  let U := S.filter (fun i => F (z i))
  let avg := (∑ i : Fin m, f i.val)/(m:ℝ)
  have hmono : Monotone z := by
    intro i j hij
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (add_le_add_left hij' y) hx.le
  have hperiod : |(∑ i ∈ U, f i) - (U.card:ℝ)*avg| ≤ 2 := by
    by_cases hU : U.Nonempty
    · let l := U.min' hU
      let r := U.max' hU
      have hl : l ∈ U := Finset.min'_mem U hU
      have hr : r ∈ U := Finset.max'_mem U hU
      have hlr : l ≤ r+1 := (Finset.min'_le U r hr).trans (Nat.le_succ r)
      have hEq : U = Finset.Ico l (r+1) := by
        ext i
        constructor
        · intro hi
          exact Finset.mem_Ico.mpr ⟨Finset.min'_le U i hi,
            Nat.lt_succ_of_le (Finset.le_max' U i hi)⟩
        · intro hi
          obtain ⟨hli, hir⟩ := Finset.mem_Ico.mp hi
          have hh : F (z i) :=
            hinterval _ _ _ (hmono hli) (hmono (Nat.le_of_lt_succ hir))
              (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2
          exact Finset.mem_filter.mpr ⟨hS i hh, hh⟩
      rw [hEq, Nat.card_Ico, Nat.cast_sub hlr]
      exact MinorPeriodic.bound f m hm hf hp l (r+1) hlr
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU]
  have hmesh : |(U.card:ℝ) - x*max (b-a) 0| ≤ 2 :=
    MinorMesh.bound a b x y hx F hF h S hS hleft
  have havg := average_bounds f m hm hf
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have havg' : avg ≤ 1 := havg.2.trans
    ((div_le_iff₀ (by linarith only [hm'] : 0 < (m:ℝ))).mpr (by simpa only [one_mul] using hm'))
  have hscaled : |(U.card:ℝ)*avg - x*max (b-a) 0*avg| ≤ 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg havg.1]
    exact (mul_le_mul_of_nonneg_right hmesh havg.1).trans (by linarith only [havg'])
  change |(∑ i ∈ U, f i) - x*max (b-a) 0*avg| ≤ 4
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hperiod
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hscaled
  exact abs_le.mpr ⟨by linarith only [hp₁, hs₁], by linarith only [hp₂, hs₂]⟩

end BPSW.MinorMeshWeight
end

/- Adapted from BPSW.MinorMeshCompare in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorMeshCompare

theorem bound (U V : Finset ℕ) (x y r t : ℝ) (hx : 0 < x) (hr : 0 < r)
    (hmesh : ∃ a b : ℝ, -1 ≤ x*a-y ∧ -1 ≤ r*a-t ∧
      (∀ i : ℕ, i ∈ U ↔ a ≤ ((i:ℝ)+y)/x ∧ ((i:ℝ)+y)/x ≤ b) ∧
      (∀ j : ℕ, j ∈ V ↔ a ≤ ((j:ℝ)+t)/r ∧ ((j:ℝ)+t)/r ≤ b))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      4+2*(x/r) := by
  obtain ⟨a, b, hleftU, hleftV, hU, hV⟩ := hmesh
  let P (z : ℝ) := a ≤ z ∧ z ≤ b
  have hinside (z : ℝ) (ha : a < z) (hb : z < b) : P z := ⟨ha.le, hb.le⟩
  have hinterval (z₁ z₂ z₃ : ℝ) (h₁ : z₁ ≤ z₂) (h₂ : z₂ ≤ z₃)
      (hP₁ : P z₁) (hP₃ : P z₃) : P z₂ :=
    ⟨hP₁.1.trans h₁, h₂.trans hP₃.2⟩
  have hfilterU {dec : DecidablePred (fun i : ℕ => P (((i:ℝ)+y)/x))} :
      @Finset.filter ℕ (fun i : ℕ => P (((i:ℝ)+y)/x)) dec U = U := by
    letI := dec
    exact Finset.filter_eq_self.mpr (fun i hi => (hU i).mp hi)
  have hfilterV {dec : DecidablePred (fun i : ℕ => P (((i:ℝ)+t)/r))} :
      @Finset.filter ℕ (fun i : ℕ => P (((i:ℝ)+t)/r)) dec V = V := by
    letI := dec
    exact Finset.filter_eq_self.mpr (fun i hi => (hV i).mp hi)
  let avg := (∑ i : Fin m, f i.val)/(m:ℝ)
  let d := max (b-a) 0
  have hweight : |(∑ i ∈ U, f i) - x*d*avg| ≤ 4 := by
    have hh := MinorMeshWeight.bound a b x y hx P (fun _ hP => hP) hinside
      hinterval U (fun i hi => (hU i).mpr hi) hleftU f m hm hf hp
    rwa [hfilterU] at hh
  have hcount : |(V.card:ℝ)-r*d| ≤ 2 := by
    have hh := MinorMesh.bound a b r t hr P (fun _ hP => hP) hinside
      V (fun i hi => (hV i).mpr hi) hleftV
    rwa [hfilterV] at hh
  have havg := MinorMeshWeight.average_bounds f m hm hf
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have havg₁ : avg ≤ 1 := havg.2.trans
    ((div_le_iff₀ (by linarith only [hm₁] : 0 < (m:ℝ))).mpr (by simpa only [one_mul] using hm₁))
  have hratio : 0 ≤ x/r := div_nonneg hx.le hr.le
  have hprod : x/r*avg*(r*d) = x*d*avg := by
    calc
      _ = (x/r*r)*d*avg := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hr.ne']
  have hdiff : |x*d*avg - x/r*avg*(V.card:ℝ)| ≤ 2*(x/r) := by
    rw [← hprod, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hratio havg.1), abs_sub_comm]
    calc
      _ ≤ x/r*avg*2 := mul_le_mul_of_nonneg_left hcount (mul_nonneg hratio havg.1)
      _ ≤ x/r*1*2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left havg₁ hratio) (by norm_num)
      _ = _ := by ring
  change |(∑ i ∈ U, f i) - x/r*avg*(V.card:ℝ)| ≤ 4+2*(x/r)
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hweight
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hdiff
  exact abs_le.mpr ⟨by linarith only [hw₁, hd₁], by linarith only [hw₂, hd₂]⟩

end BPSW.MinorMeshCompare
end

/- Adapted from BPSW.MinorHull in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorHull

set_option maxHeartbeats 850000 in
def interval (P : ℝ → Prop) :=
  ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b

set_option maxHeartbeats 850000 in
noncomputable def node (x y : ℝ) (i : ℕ) : ℝ := ((i:ℝ)+y)/x

set_option maxHeartbeats 850000 in
theorem bound {P : ℝ → Prop} (hi : interval P) {x y r t : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hl : ∀ a, P a → -1 ≤ x*a-y ∧ -1 ≤ r*a-t)
    (U V : Finset ℕ)
    (hu : ∀ i, i ∈ U ↔ P (node x y i))
    (hv : ∀ j, j ∈ V ↔ P (node r t j))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      4+2*(x/r) := by
  let S := U.image (node x y) ∪ V.image (node r t)
  have hu' {i} (h : i ∈ U) : node x y i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have hv' {j} (h : j ∈ V) : node r t j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have hP {a} (h : a ∈ S) : P a := by
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi₀,rfl⟩ := Finset.mem_image.mp h
      exact (hu i).mp hi₀
    obtain ⟨i,hi₀,rfl⟩ := Finset.mem_image.mp h
    exact (hv i).mp hi₀
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let b := S.max' hs
    have ha : P a := hP (S.min'_mem hs)
    have hb : P b := hP (S.max'_mem hs)
    refine MinorMeshCompare.bound U V x y r t hx hr
      ⟨a,b,(hl _ ha).1,(hl _ ha).2,?_,?_⟩ f m hm hf hp
    · exact fun i => ⟨fun h => ⟨S.min'_le _ (hu' h),S.le_max' _ (hu' h)⟩,
        fun h => (hu i).mpr (hi a _ b h.1 h.2 ha hb)⟩
    · exact fun j => ⟨fun h => ⟨S.min'_le _ (hv' h),S.le_max' _ (hv' h)⟩,
        fun h => (hv j).mpr (hi a _ b h.1 h.2 ha hb)⟩
  have eu : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hs ⟨_,hu' h⟩
  have ev : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hs ⟨_,hv' h⟩
  rw [eu,ev,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
  positivity

end BPSW.MinorHull
end

/- Adapted from BPSW.MinorScoreMesh in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorScoreMesh

open BPSW.MinorHull BPSW.MinorScore

set_option maxHeartbeats 850000 in
theorem bound {P D : ℝ → Prop} {K : ℕ} (hP : Cuts P K) (hi : interval D)
    {x y r t : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hl : ∀ a, D a → -1 ≤ x*a-y ∧ -1 ≤ r*a-t)
    (U V : Finset ℕ)
    (hu : ∀ i, i ∈ U ↔ D (node x y i) ∧ P (node x y i))
    (hv : ∀ j, j ∈ V ↔ D (node r t j) ∧ P (node r t j))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      ((K:ℝ)+1)*(4+2*(x/r)) := by
  obtain ⟨g,hg,hk,he⟩ := hP
  let A (i : ℕ) := g (node x y i)
  let B (i : ℕ) := g (node r t i)
  have ha : ∀ i ∈ U, A i ∈ Finset.range (K+1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _))
  have hb : ∀ i ∈ V, B i ∈ Finset.range (K+1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _))
  have hv' : V.card = ∑ k ∈ Finset.range (K+1), (V.filter fun j => B j = k).card := by
    simpa using (Finset.sum_fiberwise_of_maps_to hb (fun _ => (1:ℕ))).symm
  rw [← Finset.sum_fiberwise_of_maps_to ha f,hv',Nat.cast_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ((K:ℝ)+1)*(4+2*(x/r)) = ∑ _ ∈ Finset.range (K+1), (4+2*(x/r)) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
  rw [hsum]
  refine Finset.sum_le_sum fun k _ => ?_
  let Q := fun a => (D a ∧ P a) ∧ g a = k
  have hq : interval Q := by
    rintro a b c hab hbc ⟨⟨hda,hpa⟩,hea⟩ ⟨⟨hdc,_⟩,hec⟩
    have hgb := le_antisymm ((hg hbc).trans hec.le) (hea.ge.trans (hg hab))
    exact ⟨⟨hi _ _ _ hab hbc hda hdc,(he a b (hea.trans hgb.symm)).mp hpa⟩,hgb⟩
  exact MinorHull.bound hq hx hr (fun a h => hl a h.1.1) _ _
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,hv]) f m hm hf hp

end BPSW.MinorScoreMesh
end

/- Adapted from BPSW.MinorSieveError in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSieveError

set_option maxHeartbeats 850000 in
def val (S : Finset ℕ) := ∏ p ∈ S, p
set_option maxHeartbeats 850000 in
noncomputable def weight (i : ℕ) : ℝ := 1/(i:ℝ)^2
variable {S : Finset ℕ} {R : ℕ}

set_option maxHeartbeats 850000 in
theorem inject (hs : ∀ p ∈ S, p.Prime) : Set.InjOn val ↑S.powerset := by
  have e (T) (ht : T ∈ S.powerset) : (val T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp => hs p (Finset.mem_powerset.mp ht hp)
  intro T ht U hu he
  exact (e _ ht).symm.trans ((congrArg Nat.primeFactors he).trans (e _ hu))

set_option maxHeartbeats 850000 in
theorem total (hs : ∀ p ∈ S, p.Prime) :
    (∑ T ∈ S.powerset, weight (val T)) ≤ 2 := by
  rw [← Finset.sum_image (f:=weight) (inject hs)]
  refine MinorSquareTail.total _ ?_
  intro i hi
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.prod_pos fun p hp => (hs p (Finset.mem_powerset.mp ht hp)).pos

set_option maxHeartbeats 850000 in
theorem tail (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R) :
    (∑ T ∈ S.powerset.filter (fun T => R < val T), weight (val T)) ≤ 1/(R:ℝ) := by
  have hi := (inject hs).mono (Finset.coe_subset.mpr
    (Finset.filter_subset (fun T => R < val T) S.powerset))
  rw [← Finset.sum_image (f:=weight) hi]
  refine MinorSquareTail.tail hr _ ?_
  intro i hi
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp ht).2

set_option maxHeartbeats 850000 in
theorem bound (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R)
    (f : Finset ℕ → ℝ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B)
    (h1 : ∀ T ∈ S.powerset, val T ≤ R → |f T| ≤ weight (val T)*E)
    (h2 : ∀ T ∈ S.powerset, R < val T → |f T| ≤ weight (val T)*B) :
    |∑ T ∈ S.powerset, f T| ≤ 2*E + 1/(R:ℝ)*B := by
  calc
    _ ≤ ∑ T ∈ S.powerset, |f T| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ S.powerset, (weight (val T)*E +
        if R < val T then weight (val T)*B else 0) := by
      refine Finset.sum_le_sum fun T ht => ?_
      split
      · rename_i h
        exact (h2 T ht h).trans (le_add_of_nonneg_left
          (mul_nonneg (by unfold weight; positivity) he))
      · rename_i h
        rw [add_zero]
        exact h1 T ht (le_of_not_gt h)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_mul,← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (total hs) he)
        (mul_le_mul_of_nonneg_right (tail hs hr) hb)

end BPSW.MinorSieveError
end

/- Adapted from BPSW.MinorSieveSum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSieveSum

open BPSW.MinorSieveError
variable {S : Finset ℕ} {R : ℕ}

set_option maxHeartbeats 850000 in
def clear (S : Finset ℕ) (n : ℕ) := ∀ p ∈ S, ¬p ∣ n

set_option maxHeartbeats 850000 in
private theorem divides (hs : ∀ p ∈ S, p.Prime) (n : ℕ) :
    val S ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · exact fun h p hp => (Finset.dvd_prod_of_mem (fun x => x) hp).trans h
  intro h
  apply Finset.prod_dvd_of_isRelPrime _ h
  intro p hp q hq hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)

set_option maxHeartbeats 850000 in
theorem avoid (hs : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (if clear S n then (1:ℝ) else 0) =
    ∑ T ∈ S.powerset, if val T ∣ n then (-1:ℝ)^T.card else 0 := by
  let g (p : ℕ) : ℝ := if p ∣ n then -1 else 0
  have h (T : Finset ℕ) (hT : T ∈ S.powerset) :
      (if val T ∣ n then (-1:ℝ)^T.card else 0) = ∏ p ∈ T, g p := by
    simp only [divides (fun p hp => hs p (Finset.mem_powerset.mp hT hp))]
    split
    · rename_i ht
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => (if_pos (ht p hp)).symm
    · rename_i ht
      push Not at ht
      obtain ⟨p,hp,hn⟩ := ht
      exact (Finset.prod_eq_zero hp (show g p = 0 from if_neg hn)).symm
  rw [Finset.sum_congr rfl h,← Finset.prod_one_add]
  split
  · rename_i hc
    exact (Finset.prod_eq_one fun p hp => by simp [g,hc p hp]).symm
  · rename_i hc
    unfold clear at hc
    push Not at hc
    obtain ⟨p,hp,hn⟩ := hc
    exact (Finset.prod_eq_zero hp (show 1+g p = 0 by simp [g,hn])).symm

set_option maxHeartbeats 850000 in
theorem euler (S : Finset ℕ) :
    (∏ p ∈ S, (1-1/(p:ℝ)^2)) =
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card * weight (val T) := by
  simp only [sub_eq_add_neg,Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Finset.prod_neg,weight,val,Nat.cast_prod,one_div,Finset.prod_inv_distrib,
    Finset.prod_pow]

set_option maxHeartbeats 850000 in
theorem split {α : Type} (hs : ∀ p ∈ S, p.Prime)
    (A : Finset α) (N : α → ℕ) (f : α → ℝ) :
    (∑ a ∈ A, if clear S (N a) then f a else 0) =
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card *
      (∑ a ∈ A, if val T ∣ N a then f a else 0) := by
  have h (a : α) : (if clear S (N a) then f a else 0) =
      (if clear S (N a) then (1:ℝ) else 0) * f a := by split <;> simp
  simp_rw [h,avoid hs,Finset.sum_mul,Finset.mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
theorem estimate (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R)
    (f : ℕ → ℝ) (a : ℝ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B)
    (h1 : ∀ T ∈ S.powerset, val T ≤ R → |f (val T) - weight (val T)*a| ≤ weight (val T)*E)
    (h2 : ∀ T ∈ S.powerset, R < val T → |f (val T) - weight (val T)*a| ≤ weight (val T)*B) :
    |(∑ T ∈ S.powerset, (-1:ℝ)^T.card * f (val T)) -
      (∏ p ∈ S, (1-1/(p:ℝ)^2))*a| ≤ 2*E + 1/(R:ℝ)*B := by
  rw [euler,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [mul_assoc,← mul_sub]
  apply MinorSieveError.bound hs hr _ he hb
  · simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h1
  · simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h2

end BPSW.MinorSieveSum
end

/- Adapted from BPSW.MinorScaledRows in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorScaledRows

open BPSW.MinorSieveError

set_option maxHeartbeats 850000 in
def denoms (V e : ℕ) := Finset.Ioc (V/e) (2*V/e)
set_option maxHeartbeats 850000 in
def rows (V e : ℕ) :=
  (denoms V e ×ˢ Finset.Icc 1 (2*V/e)).filter fun x => x.2 < x.1

variable {V e : ℕ} {B : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}

set_option maxHeartbeats 850000 in
theorem mem (he : 0 < e) (x : ℕ × ℕ) :
    x ∈ rows V e ↔ V < e*x.1 ∧ e*x.1 ≤ 2*V ∧ 0 < x.2 ∧ x.2 < x.1 := by
  simp only [rows,denoms,Finset.mem_filter,Finset.mem_product,Finset.mem_Ioc,Finset.mem_Icc]
  rw [Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,mul_comm x.1 e]
  have hh : x.2 ≤ 2*V/e ↔ x.2*e ≤ 2*V := Nat.le_div_iff_mul_le he
  rw [hh]
  rw [mul_comm e x.1]
  constructor
  · omega
  · rintro ⟨hl,hu,hp,hx⟩
    exact ⟨⟨⟨hl,hu⟩,hp,(Nat.mul_le_mul_right e hx.le).trans hu⟩,hx⟩

set_option maxHeartbeats 850000 in
theorem rows_sum (V e : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ rows V e, f x =
      ∑ s ∈ denoms V e, ∑ d ∈ Finset.Ico 1 s, f (s,d) := by
  rw [rows,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hh := (Finset.mem_Ioc.mp hs).2
  have h : (Finset.Icc 1 (2*V/e)).filter (fun d => d < s) = Finset.Ico 1 s := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [← h,Finset.sum_filter]

set_option maxHeartbeats 850000 in
noncomputable def term (V e : ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) (x : ℕ × ℕ) : ℝ :=
  ((e:ℝ)/V)*(1/(x.1:ℝ))*B x.1 x.2*F (((e:ℝ)*x.1)/V) ((x.2:ℝ)/x.1)

set_option maxHeartbeats 850000 in
noncomputable def mass (V e : ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑ x ∈ rows V e, term V e B F x

set_option maxHeartbeats 850000 in
def scale (e : ℕ) (x : ℕ × ℕ) := (e*x.1,e*x.2)

set_option maxHeartbeats 850000 in
theorem rescale (he : 0 < e) (hs : ∀ s d, B (e*s) (e*d) = B s d)
    (V : ℕ) (F : ℝ → ℝ → ℝ) (x : ℕ × ℕ) :
    term V 1 B F (scale e x) = weight e * term V e B F x := by
  have hn : (e:ℝ) ≠ 0 := by positivity
  simp only [term,scale,weight,hs,Nat.cast_one,one_mul,Nat.cast_mul,mul_div_mul_left _ _ hn]
  field_simp

set_option maxHeartbeats 850000 in
theorem multiple (he : 0 < e) (hs : ∀ s d, B (e*s) (e*d) = B s d)
    (V : ℕ) (F : ℝ → ℝ → ℝ) :
    (∑ x ∈ rows V 1, if e ∣ x.1.gcd x.2 then term V 1 B F x else 0) =
      weight e * mass V e B F := by
  have h : (rows V 1).filter (fun x => e ∣ x.1.gcd x.2) = (rows V e).image (scale e) := by
    ext x
    simp only [Finset.mem_filter,mem (by decide : 0 < 1),one_mul,Nat.dvd_gcd_iff,
      Finset.mem_image,mem he]
    constructor
    · rintro ⟨⟨hl,hu,hp,hx⟩,⟨s,hs⟩,⟨d,hd⟩⟩
      simp only [hs,hd] at hl hu hp hx
      have hdpos : 0 < d := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hp
      exact ⟨(s,d),⟨hl,hu,hdpos,Nat.lt_of_mul_lt_mul_left hx⟩,
        Prod.ext hs.symm hd.symm⟩
    · rintro ⟨y,⟨hl,hu,hp,hx⟩,rfl⟩
      exact ⟨⟨hl,hu,Nat.mul_pos he hp,Nat.mul_lt_mul_of_pos_left hx he⟩,
        dvd_mul_right _ _,dvd_mul_right _ _⟩
  have hi : Function.Injective (scale e) := by
    intro x y hxy
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left he (congrArg Prod.fst hxy))
      (Nat.eq_of_mul_eq_mul_left he (congrArg Prod.snd hxy))
  rw [← Finset.sum_filter,h,Finset.sum_image hi.injOn,mass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => rescale he hs V F x

end BPSW.MinorScaledRows
end

/- Adapted from BPSW.MinorAxis in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAxis

open BPSW.MinorHull BPSW.MinorScore BPSW.MinorScaledRows

set_option maxHeartbeats 850000 in
noncomputable def mean (m : ℕ) (f : ℕ → ℝ) := (∑ i : Fin m, f i.val) / m
set_option maxHeartbeats 850000 in
noncomputable def mid (R i : ℕ) := node R (1/2) i
set_option maxHeartbeats 850000 in
noncomputable def bit (P : Prop) : ℝ := if P then 1 else 0

variable {P : ℝ → Prop} {R s e V K m : ℕ} {f : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem half (hr : 0 < R) (i : ℕ) :
    i ∈ Finset.range R ↔ 0 < mid R i ∧ mid R i < 1 := by
  have h : 0 < (R:ℝ) := by positivity
  rw [Finset.mem_range,mid,node,div_lt_iff₀ h,one_mul]
  refine ⟨fun hi => ⟨by positivity,?_⟩,fun hi => ?_⟩
  · linarith only [show (i:ℝ)+1 ≤ R by exact_mod_cast hi]
  · exact_mod_cast (show (i:ℝ) < R by linarith only [hi.2])

set_option maxHeartbeats 850000 in
private theorem normalize {x r c u v k : ℝ} (hx : 0 < x)
    (h : |u-x/r*c*v| ≤ k*(4+2*(x/r))) :
    |1/x*u-c*(1/r*v)| ≤ k*(4/x+2/r) := by
  have hn : x ≠ 0 := hx.ne'
  rw [show 1/x*u-c*(1/r*v) = (u-x/r*c*v)/x by field_simp,
    abs_div,abs_of_pos hx]
  refine (div_le_div_of_nonneg_right h hx.le).trans_eq ?_
  field_simp

set_option maxHeartbeats 850000 in
private theorem as_sum (S : Finset ℕ) (A : ℕ → Prop) :
    ((S.filter A).card:ℝ) = ∑ i ∈ S, bit (A i) := by
  simp only [bit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 850000 in
theorem angle (hs : 0 < s) (hr : 0 < R) (hc : Cuts P K) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |1/(s:ℝ)*(∑ i ∈ Finset.Ico 1 s, f i * bit (P ((i:ℝ)/s))) -
      mean m f * (1/(R:ℝ)*∑ j ∈ Finset.range R, bit (P (mid R j)))| ≤
    ((K:ℝ)+1)*(4/(s:ℝ)+2/(R:ℝ)) := by
  let D := fun a : ℝ => 0 < a ∧ a < 1
  have hD : interval D := fun _ _ _ hab hbc ha hc => ⟨ha.1.trans_le hab,hbc.trans_lt hc.2⟩
  have hu (i : ℕ) : i ∈ Finset.Ico 1 s ↔ D (node s 0 i) := by
    have hs0 : 0 < (s:ℝ) := by positivity
    simp only [D,node,add_zero,Finset.mem_Ico,lt_div_iff₀ hs0,zero_mul,div_lt_iff₀ hs0,
      one_mul,Nat.cast_lt,Nat.cast_pos]
    omega
  have hl (a : ℝ) (ha : D a) : -1 ≤ (s:ℝ)*a-0 ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have := ha.1
    constructor <;> linarith only [show 0 ≤ (s:ℝ)*a by positivity,show 0 ≤ (R:ℝ)*a by positivity]
  have h := MinorScoreMesh.bound hc hD (by positivity) (by positivity) hl
    ((Finset.Ico 1 s).filter (fun i => P (node s 0 i)))
    ((Finset.range R).filter (fun j => P (mid R j)))
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,half hr]; rfl) f m hm hf hp
  rw [as_sum,Finset.sum_filter] at h
  have hh := normalize (by positivity) h
  simpa only [mean,mid,node,add_zero,bit,mul_ite,mul_one,mul_zero] using hh

set_option maxHeartbeats 850000 in
theorem edge (hr : 0 < R) (i : ℕ) :
    i ∈ Finset.Ico R (2*R) ↔ 1 < mid R i ∧ mid R i ≤ 2 := by
  have h : 0 < (R:ℝ) := by positivity
  rw [Finset.mem_Ico,mid,node,lt_div_iff₀ h,one_mul,div_le_iff₀ h]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · linarith only [show (R:ℝ) ≤ i by exact_mod_cast hl]
    · linarith only [show (i:ℝ)+1 ≤ 2*R by exact_mod_cast hu]
  rintro ⟨hl,hu⟩
  have h1 : R < i+1 := by exact_mod_cast (show (R:ℝ) < i+1 by linarith only [hl])
  exact ⟨by omega,by exact_mod_cast (show (i:ℝ) < 2*R by linarith only [hu])⟩

set_option maxHeartbeats 850000 in
theorem short (hv : 0 < V) (he : 0 < e) (hr : 0 < R) (hi : interval P) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(e:ℝ)/V*(∑ i ∈ denoms V e, f i * bit (P ((e:ℝ)*i/V))) -
      mean m f * (1/(R:ℝ)*∑ j ∈ Finset.Ico R (2*R), bit (P (mid R j)))| ≤
      4/((V:ℝ)/e)+2/(R:ℝ) := by
  let x := (V:ℝ)/e
  have hx : 0 < x := by unfold x; positivity
  let Q := fun a : ℝ => (1 < a ∧ a ≤ 2) ∧ P a
  have hQ : interval Q := fun a b c hab hbc ha hc =>
    ⟨⟨ha.1.1.trans_le hab,hbc.trans hc.1.2⟩,hi a b c hab hbc ha.2 hc.2⟩
  have hn (i : ℕ) : node x 0 i = (e:ℝ)*i/V := by
    rw [node,add_zero,show x = (V:ℝ)/e from rfl,div_div_eq_mul_div,mul_comm]
  have hu (i : ℕ) : i ∈ denoms V e ↔ 1 < node x 0 i ∧ node x 0 i ≤ 2 := by
    have hv' : 0 < (V:ℝ) := by positivity
    rw [denoms,Finset.mem_Ioc,Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,
      mul_comm i e,hn,lt_div_iff₀ hv',one_mul,div_le_iff₀ hv']
    norm_cast
  have hl (a : ℝ) (ha : Q a) : -1 ≤ x*a-0 ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have ha' := zero_lt_one.trans ha.1.1
    constructor <;> linarith only [show 0 ≤ x*a by positivity,show 0 ≤ (R:ℝ)*a by positivity]
  have h := MinorHull.bound hQ hx (by positivity) hl
    ((denoms V e).filter (fun i => P (node x 0 i)))
    ((Finset.Ico R (2*R)).filter (fun j => P (mid R j)))
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,edge hr]; rfl) f m hm hf hp
  rw [as_sum,Finset.sum_filter] at h
  have hh := normalize (k:=1) hx (h.trans_eq (one_mul _).symm)
  simpa only [hn,mean,bit,mul_ite,mul_one,mul_zero,one_mul,show 1/x=(e:ℝ)/V by
    rw [one_div,inv_div]] using hh

end BPSW.MinorAxis
end

/- Adapted from BPSW.MinorAxes in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAxes

open BPSW.MinorAxis BPSW.MinorHull BPSW.MinorScore BPSW.MinorScaledRows

variable {R V e m K : ℕ} {B : ℕ → ℕ → ℝ} {P : ℝ → ℝ → Prop}
set_option maxHeartbeats 850000 in
noncomputable def vol (R : ℕ) (P : ℝ → ℝ → Prop) :=
  1/(R:ℝ)*∑ j ∈ Finset.range R, 1/(R:ℝ)*∑ q ∈ Finset.Ico R (2*R), bit (P (mid R q) (mid R j))

set_option maxHeartbeats 850000 in
theorem length (he : 0 < e) (hV : 0 < V) :
    (e:ℝ)/V*(denoms V e).card ≤ 2 := by
  have hn : (denoms V e).card ≤ 2*V/e := by rw [denoms,Nat.card_Ioc]; exact Nat.sub_le _ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (V:ℝ)),mul_comm (e:ℝ)]
  exact_mod_cast (Nat.le_div_iff_mul_le he).mp hn

set_option maxHeartbeats 850000 in
private theorem denoms_mem (he : 0 < e) {s} (hs : s ∈ denoms V e) :
    V < e*s ∧ e*s ≤ 2*V := by
  rw [denoms,Finset.mem_Ioc,Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,
    mul_comm s e] at hs
  exact hs

set_option maxHeartbeats 850000 in
theorem bound (hr : 0 < R) (hv : 0 < V) (he : 0 < e) (hre : R*e ≤ V)
    (hm : 0 < m) (hb : ∀ s i, 0 ≤ B s i ∧ B s i ≤ 1/(m:ℝ))
    (hp : ∀ s i, B s (i+m) = B s i) (hq : ∀ s i, B (s+m) i = B s i)
    (ha : ∀ u, 1 < u → u ≤ 2 → Cuts (P u) K)
    (hi : ∀ r, 0 < r → r < 1 → interval (fun u => P u r)) :
    |mass V e B (fun u r => bit (P u r)) -
      mean m (fun s => mean m (B s)) * vol R P| ≤ 18*((K:ℝ)+1)/R := by
  let A (s : ℕ) := mean m (B s)
  let u (s : ℕ) := (e:ℝ)*s/V
  let b (s j : ℕ) := bit (P (u s) (mid R j))
  let c (j : ℕ) := 1/(R:ℝ)*∑ q ∈ Finset.Ico R (2*R), bit (P (mid R q) (mid R j))
  let v : ℝ := (e:ℝ)/V
  let X : ℝ := v*∑ s ∈ denoms V e, A s * (1/(R:ℝ)*∑ j ∈ Finset.range R, b s j)
  have vr : 0 < (R:ℝ) := by positivity
  have vv : 0 < (V:ℝ) := by positivity
  have vp : 0 < v := by unfold v; positivity
  have hr' : (R:ℝ) ≤ (V:ℝ)/e := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hre)
  have error (s) (hs : s ∈ denoms V e) :
      |(∑ i ∈ Finset.Ico 1 s, term V e B (fun a r => bit (P a r)) (s,i)) -
        v*(A s*(1/(R:ℝ)*∑ j ∈ Finset.range R, b s j))| ≤
        v*(((K:ℝ)+1)*(6/R)) := by
    obtain ⟨hl,hu⟩ := denoms_mem he hs
    have hs' : R ≤ s := le_of_lt (Nat.lt_of_mul_lt_mul_left (by
      rw [mul_comm e R]; exact hre.trans_lt hl : e*R < e*s))
    have hu' : 1 < u s ∧ u s ≤ 2 := by
      unfold u
      rw [lt_div_iff₀ vv,one_mul,div_le_iff₀ vv]
      exact_mod_cast And.intro hl hu
    have h := angle (hr.trans_le hs') hr (ha _ hu'.1 hu'.2) hm (hb s) (hp s)
    have hh : 4/(s:ℝ)+2/R ≤ 6/(R:ℝ) := calc
      _ ≤ 4/(R:ℝ)+2/R := add_le_add (div_le_div_of_nonneg_left (by norm_num) vr (by exact_mod_cast hs')) le_rfl
      _ = _ := by ring
    have heq : (∑ i ∈ Finset.Ico 1 s, term V e B (fun a r => bit (P a r)) (s,i)) =
        v*(1/(s:ℝ)*(∑ i ∈ Finset.Ico 1 s, B s i * bit (P (u s) ((i:ℝ)/s)))) := by
      simp only [Finset.mul_sum,term,v,u,mul_assoc]
    rw [heq,← mul_sub,abs_mul,abs_of_pos vp]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hh (by positivity))) vp.le
  have hX : |mass V e B (fun a r => bit (P a r)) - X| ≤ 2*(((K:ℝ)+1)*(6/R)) := by
    unfold mass X
    rw [rows_sum,Finset.mul_sum _ _ v,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum error).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ v]
    exact mul_le_mul_of_nonneg_right (length he hv) (by positivity)
  have hav (s) : 0 ≤ A s ∧ A s ≤ 1/(m:ℝ) := MinorMeshWeight.average_bounds _ m hm (hb s)
  have hper (s) : A (s+m) = A s := by simp only [A,mean,hq]
  have he' (j) (hj : j ∈ Finset.range R) :
      |v*(∑ s ∈ denoms V e, A s * b s j) - mean m A * c j| ≤ 6/(R:ℝ) := by
    obtain ⟨hl,hu⟩ := (half hr j).mp hj
    refine (short hv he hr (hi _ hl hu) hm hav hper).trans ?_
    exact (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) vr hr')
      (le_refl (2/(R:ℝ)))).trans_eq (by ring)
  have eX : X = 1/(R:ℝ)*∑ j ∈ Finset.range R, v*∑ s ∈ denoms V e, A s * b s j := by
    simp only [X,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
  have hY : |X - mean m A * vol R P| ≤ 6/(R:ℝ) := by
    rw [eX,show vol R P = 1/(R:ℝ)*∑ j ∈ Finset.range R, c j from rfl,
      mul_left_comm (mean m A),Finset.mul_sum _ _ (mean m A),← mul_sub,← Finset.sum_sub_distrib,
      abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/R)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum he')) (by positivity : (0:ℝ) ≤ 1/R)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  refine (abs_sub_le _ X _).trans ((add_le_add hX hY).trans ?_)
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) K]

end BPSW.MinorAxes
end

/- Adapted from BPSW.MinorSpatialScore in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSpatialScore

open BPSW.MinorScore BPSW.MinorLine BPSW.MinorMidpoint BPSW.MinorCase
open BPSW.MinorPower BPSW.MinorArray BPSW.MinorAngleTest BPSW.MinorHull

set_option maxHeartbeats 850000 in
private theorem lower (z : Vec) (x a : ℝ) : Cuts (fun r => a ≤ x*tau z r) 1 := by
  refine MinorScore.change (MinorProbeCuts.le a 0 (x*z.1) (x*z.2)) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

set_option maxHeartbeats 850000 in
private theorem upper (z : Vec) (x a : ℝ) : Cuts (fun r => x*tau z r ≤ a) 1 := by
  refine MinorScore.change (MinorProbeCuts.le (x*z.1) (x*z.2) a 0) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

set_option maxHeartbeats 850000 in
private theorem strict (z : Vec) (x a : ℝ) : Cuts (fun r => a < x*tau z r) 1 := by
  refine MinorScore.change (MinorProbeCuts.lt a 0 (x*z.1) (x*z.2)) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

set_option maxHeartbeats 850000 in
theorem six (h f : ℕ) (z : Vec) (x y : ℝ) : Cuts (spatial h f z x y) 6 := by
  have hc := both (lower z x 1) (both (upper z x 16) (both (strict z y 1)
    (both (upper z y 2) (both (strict z (h*x) f) (upper z (h*x) (2*f))))))
  refine MinorScore.change hc fun r => ?_
  simp only [spatial,mul_assoc]

set_option maxHeartbeats 850000 in
def allTests (d : Data) (W : Finset (Site d)) (x y r : ℝ) :=
  ∀ a ∈ W, spatial (H d) (total a.1) a.2 x y r ∧ testAt d a r

set_option maxHeartbeats 850000 in
theorem short (d : Data) (W : Finset (Site d)) (x r : ℝ) :
    interval (fun y => allTests d W x y r) := by
  intro a b c hab hbc ha hc p hp
  obtain ⟨⟨hl,hu,h1,h2,h3,h4⟩,ht⟩ := ha p hp
  obtain ⟨⟨_,_,h1',h2',_⟩,_⟩ := hc p hp
  refine ⟨⟨hl,hu,?_,?_,h3,h4⟩,ht⟩
  · rcases le_total 0 (tau p.2 r) with h|h
    · exact h1.trans_le (mul_le_mul_of_nonneg_right hab h)
    · exact h1'.trans_le (mul_le_mul_of_nonpos_right hbc h)
  · rcases le_total 0 (tau p.2 r) with h|h
    · exact (mul_le_mul_of_nonneg_right hbc h).trans h2'
    · exact (mul_le_mul_of_nonpos_right hab h).trans h2

set_option maxHeartbeats 850000 in
def K (d : Data) := 2^(4*n d.b+5)

set_option maxHeartbeats 850000 in
theorem cuts (d : Data) (W : Finset (Site d)) (hw : W.card ≤ 2*n d.b) (x y : ℝ) :
    Cuts (allTests d W x y) (K d) := by
  have hh (a : Site d) (_ha : a ∈ W) :=
    both (six (H d) (total a.1) a.2 x y) (MinorAngleTest.cuts d a)
  refine MinorScore.weaken (MinorScore.all_on (S:=W)
    (A:=fun a r => spatial (H d) (total a.1) a.2 x y r ∧ testAt d a r)
    (k:=fun _ => 6+2^(3*n d.b+4)) hh) ?_
  rw [Finset.sum_const,smul_eq_mul]
  have ha : 2*n d.b ≤ 2^n d.b := by
    have hn := (MinorBudget.base d.hb).1
    have h := Nat.lt_two_pow_self (n:=n d.b - 1)
    have eq : 2^n d.b = 2 * 2^(n d.b-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n d.b)]
    rw [eq]
    omega
  have hb : 6 ≤ (2:ℕ)^(3*n d.b+4) :=
    le_trans (by decide : 6 ≤ 2^4) (Nat.pow_le_pow_right (by decide) (by omega))
  refine le_trans (Nat.mul_le_mul (hw.trans ha) (Nat.add_le_add_right hb _)) ?_
  rw [← two_mul,← pow_succ',← pow_add,K]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end BPSW.MinorSpatialScore
end

/- Adapted from BPSW.MinorRowsBound in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRowsBound

open BPSW.MinorSieveSum BPSW.MinorSieveError BPSW.MinorScaledRows
variable {V e : ℕ} {B : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}

set_option maxHeartbeats 850000 in
theorem mass_bound (hV : 0 < V) (he : 0 < e) (hb : ∀ s d, |B s d| ≤ 1)
    (hf : ∀ a r, |F a r| ≤ 15) : |mass V e B F| ≤ 30 := by
  have hv : 0 < (V:ℝ) := by positivity
  have hq : 0 < (e:ℝ) := by positivity
  have hden : ((denoms V e).card:ℝ)*e ≤ 2*V := by
    have hn : (denoms V e).card ≤ 2*V/e := by rw [denoms,Nat.card_Ioc]; exact Nat.sub_le _ _
    exact_mod_cast (Nat.le_div_iff_mul_le he).mp hn
  unfold mass
  rw [rows_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ denoms V e, (e:ℝ)/V*15 := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hs' : 0 < s := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hs).1
      have hs0 : 0 < (s:ℝ) := by positivity
      let t := (e:ℝ)/V*(1/(s:ℝ))
      have ht : 0 ≤ t := by unfold t; positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ Finset.Ico 1 s, t * 1 * 15 := by
          refine Finset.sum_le_sum fun d _ => ?_
          unfold term
          change |t * B s d * _| ≤ _
          rw [abs_mul,abs_mul,abs_of_nonneg ht]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _ _) ht) (hf _ _)
            (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          have hh : ((Finset.Ico 1 s).card:ℝ) ≤ s := by
            exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico 1 s).card ≤ s)
          refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ t*1*15)).trans ?_
          unfold t
          field_simp
          exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      field_simp
      linarith only [hden]

set_option maxHeartbeats 850000 in
noncomputable def clean (V : ℕ) (S : Finset ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∑ x ∈ rows V 1, if clear S (x.1.gcd x.2) then term V 1 B F x else 0

set_option maxHeartbeats 850000 in
theorem sieve {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (hV : 0 < V) (hb : ∀ s d, |B s d| ≤ 1) (hf : ∀ a r, |F a r| ≤ 15)
    (hscale : ∀ T ∈ S.powerset, ∀ s d, B (val T*s) (val T*d) = B s d)
    {R : ℕ} (hR : 0 < R) {a E : ℝ} (ha : |a| ≤ 30) (he : 0 ≤ E)
    (h : ∀ e, 0 < e → e ≤ R → |mass V e B F-a| ≤ E) :
    |clean V S B F - (∏ p ∈ S, (1-1/(p:ℝ)^2))*a| ≤ 2*E + 1/(R:ℝ)*60 := by
  have hp (T) (ht : T ∈ S.powerset) : 0 < val T :=
    Finset.prod_pos fun p h => (hs p (Finset.mem_powerset.mp ht h)).pos
  let f (e : ℕ) := weight e * mass V e B F
  have eq : clean V S B F = ∑ T ∈ S.powerset, (-1:ℝ)^T.card * f (val T) := by
    rw [clean,MinorSieveSum.split hs]
    refine Finset.sum_congr rfl fun T ht => ?_
    exact congrArg ((-1:ℝ)^T.card * ·) (multiple (hp T ht) (hscale T ht) V F)
  rw [eq]
  apply MinorSieveSum.estimate hs hR f a he (by norm_num)
  · intro T ht hle
    unfold f
    have hw : 0 ≤ weight (val T) := by unfold weight; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (h _ (hp T ht) hle) hw
  · intro T ht _
    unfold f
    have hw : 0 ≤ weight (val T) := by unfold weight; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (mass_bound hV (hp T ht) hb hf) ha).trans (by norm_num))) hw

end BPSW.MinorRowsBound
end

/- Adapted from BPSW.MinorVisitedPrimes in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BandFamily BPSW.MinorArray BPSW.MinorPlace

namespace BPSW.MinorVisitedPrimes

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b n : ℕ}

set_option maxHeartbeats 850000 in
def support (W : Finset (Place I P m)) : Finset ℕ :=
  W.biUnion fun a => (Finset.univ : Finset (Fin m × ↥I)).image fun z => (a.1 z.1 z.2).val

set_option maxHeartbeats 850000 in
theorem mem_support {W : Finset (Place I P m)} {p : ℕ} :
    p ∈ support W ↔ ∃ a ∈ W, ∃ (i : ↥I) (j : Fin m), p = (a.1 j i).val := by
  constructor
  · intro hp
    obtain ⟨a, ha, hf⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨a, ha, i, j, rfl⟩
  · rintro ⟨a, ha, i, j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩⟩

set_option maxHeartbeats 850000 in
theorem prime (hf : Family J b I P) {W : Finset (Place I P m)} {p : ℕ} (hp : p ∈ support W) :
    p.Prime := by
  obtain ⟨a, _, i, j, rfl⟩ := mem_support.mp hp
  exact MinorTag.is_prime hf (a.1 j) i

set_option maxHeartbeats 850000 in
private theorem dvd_product (hf : Family J b I P) (W : Finset (Place I P m)) :
    (∏ p ∈ support W, p) ∣ ∏ a ∈ W, total a.1 := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime hf hp) (prime hf hq)).mpr hpq)
  · intro p hp
    obtain ⟨a, ha, i, j, rfl⟩ := mem_support.mp hp
    exact ((Finset.dvd_prod_of_mem (fun l : ↥I => (a.1 j l).val) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun k => TagChoice.product (a.1 k)) (Finset.mem_univ j))).trans
      (Finset.dvd_prod_of_mem (fun e => total e.1) ha)

set_option maxHeartbeats 850000 in
theorem bound (hf : Family J b I P) (W : Finset (Place I P m))
    (hR : 2*m*MinorBand.R J b I ≤ n) (hW : W.card ≤ 2*n) :
    (∏ p ∈ support W, p) ≤ 2^(n^2) := by
  let R := MinorBand.R J b I
  have hExp : W.card*(m*R) ≤ n^2 := calc
    _ ≤ (2*n)*(m*R) := Nat.mul_le_mul_right _ hW
    _ = n*(2*m*R) := by ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ hR
  calc
    _ ≤ ∏ a ∈ W, total a.1 :=
      Nat.le_of_dvd (Finset.prod_pos fun a _ => (MinorPieces.size hf a.1).1) (dvd_product hf W)
    _ ≤ ∏ _a ∈ W, (2:ℕ)^(m*R) :=
      Finset.prod_le_prod' fun a _ => (MinorPieces.size hf a.1).2
    _ = 2^(W.card*(m*R)) := by rw [Finset.prod_const, ← pow_mul, mul_comm (m*R) W.card]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

set_option maxHeartbeats 850000 in
theorem visits_bound {β : Type} {ℓ : ℕ} (hf : Family J b I P)
    (hR : 2*m*MinorBand.R J b I ≤ n) (hℓ : 2*(ℓ+1) ≤ n)
    (s t : β → Place I P m) (z : MinorWord.Word β ℓ × MinorWord.Word β ℓ) :
    (∏ p ∈ support (MinorVisits.visits s t z), p) ≤ 2^(n^2) :=
  bound hf _ hR ((MinorVisits.count s t z).trans (by omega))

end BPSW.MinorVisitedPrimes
end

/- Adapted from BPSW.MinorCylinder in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorCylinder

set_option maxHeartbeats 850000 in
theorem fraction (S T : Finset ℕ) (h : T ⊆ S) (ω₀ : (p : ↥S) → Fin (p.val+1)) :
    (((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).filter
        (fun ω => ∀ p : ↥S, p.val ∈ T → ω p = ω₀ p)).card : ℝ) /
      ((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).card : ℝ) =
        ∏ p ∈ T, 1/((p:ℝ)+1) := by
  let choices (p : ↥S) : Finset (Fin (p.val+1)) :=
    if p.val ∈ T then {ω₀ p} else Finset.univ
  have hfilter :
      ((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).filter
        (fun ω => ∀ p : ↥S, p.val ∈ T → ω p = ω₀ p)) =
        Fintype.piFinset choices := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, choices]
    constructor
    · intro hall p
      by_cases hp : p.val ∈ T
      · simpa only [if_pos hp, Finset.mem_singleton] using hall p hp
      · simp only [if_neg hp, Finset.mem_univ]
    · intro hω p hp
      simpa only [if_pos hp, Finset.mem_singleton] using hω p
  have hratio (p : ↥S) :
      ((choices p).card : ℝ) / (Fintype.card (Fin (p.val+1)) : ℝ) =
        if p.val ∈ T then 1/((p.val:ℝ)+1) else 1 := by
    by_cases hp : p.val ∈ T
    · simp only [choices, if_pos hp, Finset.card_singleton, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    · simp only [choices, if_neg hp, Finset.card_univ, Fintype.card_fin]
      exact div_self (by positivity)
  have hST : S.filter (fun p => p ∈ T) = T := by
    ext p
    exact ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => Finset.mem_filter.mpr ⟨h hp, hp⟩⟩
  rw [hfilter, Fintype.card_piFinset, Finset.card_univ, Fintype.card_pi,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  calc
    _ = ∏ p : ↥S, if p.val ∈ T then 1/((p.val:ℝ)+1) else 1 :=
      Finset.prod_congr rfl fun p _ => hratio p
    _ = ∏ p ∈ S, if p ∈ T then 1/((p:ℝ)+1) else 1 :=
      Finset.prod_coe_sort S (fun p => if p ∈ T then 1/((p:ℝ)+1) else 1)
    _ = _ := by rw [← Finset.prod_filter, hST]

end BPSW.MinorCylinder
end

/- Adapted from BPSW.MinorAgreement in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAgreement

open BPSW.MinorEnvironment BPSW.MinorPlace BPSW.MinorVisitedPrimes
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}
variable {W : Finset (Place I P m)} {w v : Env I P}

set_option maxHeartbeats 850000 in
def agree (W : Finset (Place I P m)) (w : Env I P) := ∀ a ∈ W, observed a w

set_option maxHeartbeats 850000 in
theorem sub (W : Finset (Place I P m)) : support W ⊆ pool I P := by
  intro p hp
  obtain ⟨a,_,i,j,rfl⟩ := mem_support.mp hp
  exact (index a.1 i j).property

set_option maxHeartbeats 850000 in
theorem agree_iff (hw : agree W w) :
    agree W v ↔ ∀ p : ↥(pool I P), p.val ∈ support W → v p = w p := by
  constructor
  · intro hv p hp
    obtain ⟨a,ha,i,j,he⟩ := mem_support.mp hp
    have hh : p = index a.1 i j := Subtype.ext he
    rw [hh]
    exact (hv a ha i j).trans (hw a ha i j).symm
  intro h a ha i j
  exact (h (index a.1 i j) (mem_support.mpr ⟨a,ha,i,j,rfl⟩)).trans (hw a ha i j)

set_option maxHeartbeats 850000 in
noncomputable def density (W : Finset (Place I P m)) : ℝ :=
  ∏ p ∈ support W, 1/((p:ℝ)+1)

set_option maxHeartbeats 850000 in
theorem fraction (hw : agree W w) :
    (((Finset.univ : Finset (Env I P)).filter (agree W)).card:ℝ) /
      (Finset.univ : Finset (Env I P)).card = density W := by
  have e : (Finset.univ : Finset (Env I P)).filter (agree W) =
      (Finset.univ : Finset (Env I P)).filter
        (fun v => ∀ p : ↥(pool I P), p.val ∈ support W → v p = w p) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, agree_iff hw]
  rw [e]
  exact MinorCylinder.fraction (pool I P) (support W) (sub W) w

end BPSW.MinorAgreement
end

