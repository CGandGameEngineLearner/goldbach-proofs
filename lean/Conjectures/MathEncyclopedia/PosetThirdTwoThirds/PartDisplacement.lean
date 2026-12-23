import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartPeak
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.Cycle1
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.Cycle2
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.Cycle3

/- Displacement -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
noncomputable section
namespace Balance
open Relay

theorem Motion.displacement (M : Motion) : M.D ≤ 1.688 := by
  have h₁ : Safe M Cycle1.cfg := by
    constructor
    · norm_num [Cycle1.cfg,tick]
      exact M.preliminary
    · norm_num [Cycle1.cfg,tick]
  have h₂ := improved h₁ Cycle1.verified
  norm_num [Cycle1.cfg,tick] at h₂
  have h₃ : Safe M Cycle2.cfg := by
    constructor
    · norm_num [Cycle2.cfg,tick]
      exact h₂
    · norm_num [Cycle2.cfg,tick]
  have h₄ := improved h₃ Cycle2.verified
  norm_num [Cycle2.cfg,tick] at h₄
  have h₅ : Safe M Cycle3.cfg := by
    constructor
    · norm_num [Cycle3.cfg,tick]
      exact h₄
    · norm_num [Cycle3.cfg,tick]
  have h₆ := improved h₅ Cycle3.verified
  norm_num [Cycle3.cfg,tick] at h₆ ⊢
  exact h₆

def phi (i : ℕ) : ℝ := max (psi i) (i-2*1.688)

namespace Line

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {i j : ℕ} (L : Line S)

theorem displacement (hi : i < S.card) : |L.dev i| ≤ 1.688 :=
  L.by_peak _ (fun _ p => (L.motion p).displacement)
    (fun _ p => (L.rev.motion p).displacement) hi

theorem high (hi : i < S.card) : L.h i ≤ (i:ℝ)+1+1.688 := by
  have h := (abs_le.mp (L.displacement hi)).1
  unfold dev at h
  linarith only [h]

theorem low (hi : i < S.card) : (i:ℝ)+1-1.688 ≤ L.h i := by
  have h := (abs_le.mp (L.displacement hi)).2
  unfold dev at h
  linarith only [h]

theorem phi_bound (hi : i ≤ j) (hj : j < S.card) : phi (j-i) ≤ L.h j - L.h i := by
  refine max_le (L.spread_to hi hj) ?_
  rw [Nat.cast_sub hi]
  linarith only [L.low hj,L.high (hi.trans_lt hj)]

end Line
end Balance
end
end

/- DoorLaw -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

def event (x : P) (C V : Finset P) (w : List P) :=
  C ⊆ prior x w ∧ Disjoint (prior x w) V

def part (S : Finset P) (x : P) (C V : Finset P) (f : List P → ℝ) :=
  ∑ w ∈ orders S, hit (event x C V w) * f w

def family (S : Finset P) (x : P) (C V I : Finset P) :=
  Before S x I ∧ C ⊆ I ∧ Disjoint I V

def back (x : P) (C : Finset P) (w : List P) : ℝ := rank w x - finish C w
def along (x : P) (U : Finset P) (w : List P) : ℝ := entry U w - rank w x

theorem split_part (hx : x ∈ S) {f : List P → ℝ} {a b : Finset P → ℝ}
    (h : ∀ I, family S x C V I →
      blockAvg (S.erase x) I (fun u v => f (u ++ x :: v)) = a I * b I) :
    part S x C V f = integral (S.erase x) (family S x C V) (fun I => a I * b I) := by
  unfold part event
  rw [prior_sum hx (fun I => C ⊆ I ∧ Disjoint I V)]
  exact integral_congr h

theorem part_one (hx : x ∈ S) :
    part S x C V (fun _ => 1) = integral (S.erase x) (family S x C V) (fun _ => 1) := by
  unfold part event
  rw [prior_sum hx (fun I => C ⊆ I ∧ Disjoint I V)]
  exact integral_congr fun I _ => blockAvg_const .. 

theorem along_join (hx : x ∈ S) (hu : x ∉ U) (hs : U ⊆ V)
    (hi : family S x C V A) (he : Ext A u) (hf : Ext (S.erase x \ A) v) :
    along x U (u ++ x :: v) = entry U v := by
  have hn (a : P) (ha : a ∈ u) : a ∉ U :=
    fun e => disjoint_left.mp hi.2.2 (he.mem.mp ha) (hs e)
  rw [along,rank,(hi.1.join hx he hf).idx,entry_skip hn,entry_cons]
  simp only [hu,ite_false,Nat.cast_add,Nat.cast_one]
  ring

theorem back_join (hx : x ∈ S) (hi : family S x C V A)
    (he : Ext A u) (hf : Ext (S.erase x \ A) v) :
    back x C (u ++ x :: v) = entry C u.reverse := by
  have hn (a : P) (ha : a ∈ x :: v) : a ∉ C := by
    intro h
    have hm := hi.2.1 h
    rcases List.mem_cons.mp ha with h'|h'
    · exact hi.1.outside (h' ▸ hm)
    · exact (mem_sdiff.mp (hf.mem.mp h')).2 hm
  have hb := entry_le C u.reverse
  rw [List.length_reverse] at hb
  rw [back,rank,(hi.1.join hx he hf).idx,finish_skip u hn,finish,Nat.cast_sub hb]
  push_cast
  ring

theorem later_mono (h : Lower S B) (ha : A ⊆ B) (hd : Disjoint B U) :
    firstIn (S \ B) U ≤ firstIn (S \ A) U := by
  have he := (h.below A).first (hd.mono_left sdiff_subset)
  rwa [show (S \ A) \ (B \ A) = S \ B by
    ext w
    simp only [mem_sdiff]
    exact ⟨fun t => ⟨t.1.1,fun b => t.2 ⟨b,t.1.2⟩⟩,
      fun t => ⟨⟨t.1,fun h => t.2 (ha h)⟩,fun h => t.2 h.1⟩⟩] at he

theorem back_mono (h : Lower S A) (hb : B ⊆ S) (ha : A ⊆ B) (hc : C ⊆ A) :
    firstIn (P := Pᵒᵈ) A C ≤ firstIn (P := Pᵒᵈ) B C := by
  have he := Lower.first (P := Pᵒᵈ) (h.narrow hb ha).dual (A := C)
    (disjoint_left.mpr fun _ h c => (mem_sdiff.mp h).2 (hc c))
  erw [Finset.sdiff_sdiff_eq_self ha] at he
  exact he

end Balance.Door
end
end

/- DoorCross -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

theorem as_integral (hx : x ∈ S) {f : List P → ℝ} {a : Finset P → ℝ}
    (h : ∀ I, family S x C V I →
      blockAvg (S.erase x) I (fun u v => f (u ++ x :: v)) = a I) :
    part S x C V f = integral (S.erase x) (family S x C V) a := by
  unfold part event
  rw [prior_sum hx (fun I => C ⊆ I ∧ Disjoint I V)]
  exact integral_congr h

theorem anticorr (hx : x ∈ S) (hu : x ∉ U) (hs : U ⊆ V)
    {f : List P → ℝ} {a : Finset P → ℝ} {F : Finset P → List P → ℝ}
    (hf : ∀ I, family S x C V I → ∀ u v, Ext I u → Ext (S.erase x \ I) v →
      f (u ++ x :: v) = F I u)
    (ha : ∀ I, family S x C V I → av (orders I) (F I) = a I)
    (hp : ∀ I, family S x C V I → 0 ≤ a I)
    (hm : ∀ I J, family S x C V I → family S x C V J → I ⊆ J → a I ≤ a J) :
    part S x C V (fun w => f w * along x U w) * part S x C V (fun _ => 1) ≤
      part S x C V (along x U) * part S x C V f := by
  let b := fun I => firstIn (S.erase x \ I) U
  have bb : ∀ I, family S x C V I → 0 ≤ b I := fun I _ => zero_le_one.trans (first_ge ..)
  have bd : ∀ I J, family S x C V I → family S x C V J → I ⊆ J → b J ≤ b I :=
    fun _ _ _ hJ hij => later_mono hJ.1.low hij (hJ.2.2.mono_right hs)
  have he := IdealFamily.negative ((before_lattice S x).constrain C V) hp bb hm bd
  have h₁ : part S x C V f = integral (S.erase x) (family S x C V) a := by
    apply as_integral hx
    intro I hI
    rw [blockAvg_eq _ _ _ (fun u _ => F I u) (hf I hI)]
    simp only [blockAvg,av_const (orders_nonempty _),ha I hI]
  have h₂ : part S x C V (along x U) = integral (S.erase x) (family S x C V) b := by
    apply as_integral hx
    intro I hI
    rw [blockAvg_eq _ _ _ (fun _ v => (entry U v : ℝ))
      (fun _ _ u v => along_join hx hu hs hI u v)]
    simp only [blockAvg,av_const (orders_nonempty _)]
    rfl
  have h₃ : part S x C V (fun w => f w * along x U w) =
      integral (S.erase x) (family S x C V) (fun I => a I*b I) := by
    apply split_part hx
    intro I hI
    rw [blockAvg_eq _ _ _ (fun u v => F I u * (entry U v : ℝ))
      (fun u v h k => by rw [hf I hI u v h k,along_join hx hu hs hI h k]),
      blockAvg_mul _ _ _ (fun v => (entry U v : ℝ)),ha I hI]
    rfl
  rw [h₁,h₂,h₃,part_one hx]
  exact he

theorem first_law (S C : Finset P) (hx : x ∈ S) (hu : x ∉ U) :
    part S x C U (fun w => back x C w * along x U w) * part S x C U (fun _ => 1) ≤
      part S x C U (along x U) * part S x C U (back x C) := by
  refine anticorr hx hu (Subset.refl U) (a := fun I => firstIn (P := Pᵒᵈ) I C)
    (F := fun _ u => entry C u.reverse)
    (fun _ h _ _ u v => back_join hx h u v) ?_ ?_ ?_
  · exact fun I _ => (av_dual I (fun v => ↑(entry C v))).symm
  · exact fun I _ => zero_le_one.trans (first_ge ..)
  · exact fun _ _ hI hJ hij => back_mono hI.1.low hJ.1.sub hij hI.2.1

theorem add_condition (S C V : Finset P) (x : P) (f : List P → ℝ) :
    part S x ∅ V (fun w => hit (C ⊆ prior x w)*f w) = part S x C V f := by
  refine sum_congr rfl fun w _ => ?_
  simp only [event,empty_subset,true_and,hit_and]
  ring

theorem second_law (S C : Finset P) (hx : x ∈ S) (hu : x ∉ U) (hs : U ⊆ V) :
    part S x C V (along x U) * part S x ∅ V (fun _ => 1) ≤
      part S x ∅ V (along x U) * part S x C V (fun _ => 1) := by
  rw [← add_condition S C V x (along x U),← add_condition S C V x (fun _ => 1)]
  simp only [mul_one]
  apply anticorr hx hu hs (a := fun I => hit (C ⊆ I)) (F := fun I _ => hit (C ⊆ I))
  · intro I hI u v hu hv
    rw [(hI.1.join hx hu hv).prior_eq,show u.toFinset = I by ext a;simp [hu.mem]]
  · exact fun I _ => av_const (orders_nonempty I) _
  · exact fun I _ => hit_nonneg _
  · exact fun _ _ _ _ hij => hit_mono (fun he => Subset.trans he hij)

end Balance.Door
end
end

/- DoorEvent -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

def fence (S : Finset P) (y : P) := insert y (up S y)

def busy (S : Finset P) (x y : P) : ℝ :=
  av (orders S) fun w => hit (¬ down S y ⊆ prior x w)

def inner (S : Finset P) (x y : P) :=
  (down S x).filter fun v => down S y ⊆ down S v

theorem x_in (o : Opposed S x y) : x ∈ S.erase y :=
  mem_erase.mpr ⟨fun e => o.fwd.free e.le,o.fwd.left⟩

theorem avoids (o : Opposed S x y) : x ∉ up S y :=
  fun h => o.rev.free (mem_filter.mp h).2.le

theorem complete_iff (hw : Ext S w) (hx : x ∈ S) (hc : C ⊆ S) :
    C ⊆ prior x w ↔ finish C w ≤ w.idxOf x := by
  rw [hw.finish_index hc (hw.pos hx).le]
  exact ⟨fun h a ha => (hw.mem_prior (hc ha) x).mp (h ha),
    fun h a ha => (hw.mem_prior (hc ha) x).mpr (h a ha)⟩

theorem clear_iff (hw : Ext S w) (hx : x ∈ S) (hu : U ⊆ S) (hn : x ∉ U) :
    Disjoint (prior x w) U ↔ w.idxOf x + 1 < entry U w := by
  rw [hw.entry_index hu (hw.pos hx),disjoint_left]
  constructor
  · intro h a ha
    have hh : ¬ w.idxOf a < w.idxOf x := fun e => h ((hw.mem_prior (hu ha) x).mpr e) ha
    have he : w.idxOf x ≠ w.idxOf a := fun e => hn ((hw.inj hx).mp e ▸ ha)
    omega
  · intro he a ha hb
    exact (not_lt.mpr (Nat.le_of_succ_le (he a hb))) ((hw.mem_prior (hu hb) x).mp ha)

theorem reduced_iff (o : Opposed S x y) (hw : Ext (S.erase y) w) :
    event x (down S y) (up S y) w ↔
      finish (down S y) w ≤ w.idxOf x ∧ w.idxOf x + 1 < entry (up S y) w := by
  rw [event,complete_iff hw (x_in o) (down_sub S y),
    clear_iff hw (x_in o) (up_sub S y) (avoids o)]

theorem after_iff (o : Opposed S x y) (hw : Ext S w) :
    Disjoint (prior x w) (fence S y) ↔ w.idxOf x < w.idxOf y := by
  have hx := o.fwd.left
  have hy := o.fwd.right
  rw [disjoint_left]
  constructor
  · intro h
    have he : w.idxOf x ≠ w.idxOf y := fun e => o.fwd.free ((hw.inj hx).mp e).le
    have hn : ¬w.idxOf y < w.idxOf x := fun e => h ((hw.mem_prior hy x).mpr e) (mem_insert_self ..)
    omega
  · intro h a ha hb
    have hm := hw.before x hx
    have hh : y ∈ prior x w := by
      rcases mem_insert.mp hb with e|e
      · exact e ▸ ha
      exact hm.closed.2 hy ha (mem_filter.mp e).2.le
    exact h.not_ge ((hw.mem_prior hy x).mp hh).le

theorem full_iff (o : Opposed S x y) (hw : Ext (S.erase y) w) (hi : i ∈ slots S y w) :
    event x (down S y) (fence S y) (put y i w) ↔
      finish (down S y) w ≤ w.idxOf x ∧ w.idxOf x < i := by
  have he := hw.place o.fwd.right hi
  rw [event,complete_iff (C := down S y) he o.fwd.left (filter_subset _ _),after_iff o he,finish_put hi,
    idx_put hw o.fwd.right hi,shift_idx (x := y) (y := x) (fun e => o.rev.free e.le) (slot_bound hi)]
  split <;> omega

theorem inner_bound (o : Opposed S x y) (hw : Ext (S.erase y) w) :
    (inner S x y).card ≤ w.idxOf x - finish (down S y) w := by
  have hn {v : P} (hv : v ∈ inner S x y) : v ∈ S.erase y := by
    rcases mem_filter.mp (mem_filter.mp hv).1 with ⟨hs,hl⟩
    exact mem_erase.mpr ⟨fun e => o.rev.free (e ▸ hl.le),hs⟩
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn w.idxOf
  · intro v hv
    have hv' := hn hv
    rcases mem_filter.mp hv with ⟨he,hc⟩
    refine mem_Ico.mpr ⟨?_,hw.respects hv' (x_in o) (mem_filter.mp he).2⟩
    apply (hw.finish_index (down_sub S y) (hw.pos hv').le).mpr
    exact fun z hz => hw.respects (down_sub S y hz) hv' (mem_filter.mp (hc hz)).2
  · exact fun _ h _ _ e => (hw.inj (hn h)).mp e

end Balance.Door
end
end

/- DoorReflect -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

theorem halves (t s k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Ico t s, f i =
    (∑ i ∈ Ico t (min s (k+1)), f i) + ∑ i ∈ Ico (max t (k+1)) s, f i := by
  have hd : Disjoint (Ico t (min s (k+1))) (Ico (max t (k+1)) s) := by
    rw [disjoint_left]
    intro i h h'
    rw [mem_Ico] at h h'
    omega
  rw [← sum_union hd,show Ico t (min s (k+1)) ∪ Ico (max t (k+1)) s = Ico t s by
    ext i
    simp only [mem_union,mem_Ico]
    omega]

theorem reflected {a b : ℕ} (f : ℕ → ℝ) (h : ∀ i j, a ≤ i → i < b →
    a ≤ j → j < b → i+j+1=a+b → f i+f j ≤ 0) :
    ∑ i ∈ Ico a b, f i ≤ 0 := by
  have he : ∑ i ∈ Ico a b, f i = ∑ i ∈ Ico a b, f (a+b-1-i) := by
    rw [← av_eq,← av_eq,av_reflect a b f]
  have ht : ∑ i ∈ Ico a b, (f i+f (a+b-1-i)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    exact h i _ hl hr (by omega) (by omega) (by omega)
  rw [sum_add_distrib,← he] at ht
  linarith only [ht]

theorem reflect_pre {t s k : ℕ} (f : ℕ → ℝ)
    (h : ∀ i, t ≤ i → i < s → i ≤ k → f i = 2*(i:ℝ)-k-t) :
    ∑ i ∈ Ico t (min s (k+1)), f i ≤ 0 := by
  apply reflected
  intro i j hi hi' hj hj' he
  rw [h i hi (by omega) (by omega),h j hj (by omega) (by omega)]
  have hn : (i:ℝ)+j ≤ k+t := by exact_mod_cast (show i+j ≤ k+t by omega)
  linarith only [hn]

theorem reflect_post {t s k : ℕ} (f : ℕ → ℝ)
    (h : ∀ i, t ≤ i → i < s → k < i → f i = (s:ℝ)+k-2*i) :
    ∑ i ∈ Ico (max t (k+1)) s, f i ≤ 0 := by
  apply reflected
  intro i j hi hi' hj hj' he
  rw [h i (by omega) hi' (by omega),h j (by omega) hj' (by omega)]
  have hn : (s:ℝ)+k ≤ i+j := by exact_mod_cast (show s+k ≤ i+j by omega)
  linarith only [hn]

theorem post_cap {t s k : ℕ} (f : ℕ → ℝ)
    (h : ∀ i, t ≤ i → i < s → k < i → f i = (k:ℝ)+1-t) :
    ∑ i ∈ Ico (max t (k+1)) s, f i ≤
      hit (t ≤ k ∧ k+1 < s) * (((k:ℝ)+1-t)*(s-(k+1:ℝ))) := by
  by_cases he : t ≤ k ∧ k+1 < s
  · rw [hit_yes he,one_mul]
    have hh : max t (k+1) = k+1 := max_eq_right (by omega)
    rw [hh,sum_congr rfl (g := fun _ => (k:ℝ)+1-t) (fun i hi =>
      h i (by rw [mem_Ico] at hi;omega) (mem_Ico.mp hi).2 (mem_Ico.mp hi).1),
      sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub he.2.le,Nat.cast_succ,mul_comm]
  rw [hit_no he,zero_mul]
  apply sum_nonpos
  intro i hi
  rw [mem_Ico] at hi
  rw [h i (by omega) hi.2 (by omega)]
  exact sub_nonpos.mpr (by exact_mod_cast (show k+1 ≤ t by omega))

theorem pre_slots {t s k : ℕ} (f : ℕ → ℝ)
    (h : ∀ i, t ≤ i → i < s → f i = hit (i ≤ k)) :
    hit (t ≤ k ∧ k+1 < s) * ((k:ℝ)+1-t) ≤ ∑ i ∈ Ico t s, f i := by
  by_cases he : t ≤ k ∧ k+1 < s
  · rw [hit_yes he,one_mul,halves t s k f,min_eq_right he.2.le]
    apply le_add_of_le_of_nonneg
    · rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by
        have hi := mem_Ico.mp hi
        rw [h i hi.1 (by omega),hit_yes (by omega)]),
        sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_succ]
    · exact sum_nonneg fun i hi => by
        rw [mem_Ico] at hi
        rw [h i (by omega) hi.2]
        exact hit_nonneg _
  rw [hit_no he,zero_mul]
  exact sum_nonneg fun i hi => by rw [h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2];exact hit_nonneg _

end Balance.Door
end
end

/- DoorTouch -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

theorem scaled (S : Finset P) (f : List P → ℝ) :
    count S * av (orders S) f = ∑ w ∈ orders S, f w := av_eq .. 

theorem hit_single (I : Finset ℕ) (k : ℕ) :
    ∑ i ∈ I, hit (k = i) = hit (k ∈ I) := by
  by_cases h : k ∈ I
  · rw [hit_yes h,sum_eq_single_of_mem k h (fun i _ hi => hit_no (Ne.symm hi)),hit_yes rfl]
  · rw [hit_no h]
    exact sum_eq_zero fun i hi => hit_no (fun e => h (e ▸ hi))

theorem touch_slots (o : Opposed S x y) (hw : Ext (S.erase y) w) :
    ∑ i ∈ slots S y w, hit ((put y i w).idxOf x + 1 = (put y i w).idxOf y) =
      hit (event x (down S y) (up S y) w) := by
  have ht : finish (down S y) w ≠ w.idxOf x+1 := by
    intro he
    have hn : ¬finish (down S y) w ≤ w.idxOf x := by omega
    rw [hw.finish_index (down_sub S y) (hw.pos (x_in o)).le] at hn
    push Not at hn
    obtain ⟨v,hv,hv'⟩ := hn
    have hb := hw.finished (down_sub S y) hv
    have hh : v = x := (hw.inj (down_sub S y hv)).mp (by omega)
    exact o.fwd.free (hh ▸ (mem_filter.mp hv).2.le)
  have he : event x (down S y) (up S y) w ↔ w.idxOf x + 1 ∈ slots S y w := by
    rw [reduced_iff o hw,slots,mem_Ico]
    omega
  rw [he,← hit_single]
  refine sum_congr rfl fun i hi => ?_
  rw [idx_put hw o.fwd.right hi,shift_idx (x := y) (y := x)
    (fun e => o.rev.free e.le) (slot_bound hi)]
  congr 1
  split <;> exact propext (by omega)

theorem touch (o : Opposed S x y) :
    part (S.erase y) x (down S y) (up S y) (fun _ => 1) =
      count S * mass S x y 1 := by
  rw [mass_av,scaled,insertion_sum o.fwd.right]
  refine sum_congr rfl fun w hw => ?_
  rw [mul_one,touch_slots o (mem_orders.mp hw)]

theorem inner_slots (o : Opposed S x y) (hw : Ext (S.erase y) w) (h : j ≤ (inner S x y).card) :
    hit (event x (down S y) (up S y) w) ≤
      ∑ i ∈ slots S y w, hit ((put y i w).idxOf y + (j+1) = (put y i w).idxOf x) := by
  by_cases he : event x (down S y) (up S y) w
  · rw [hit_yes he]
    obtain ⟨ha,hb⟩ := (reduced_iff o hw).mp he
    have hq := h.trans (inner_bound o hw)
    have hi : w.idxOf x-j ∈ slots S y w := mem_Ico.mpr ⟨by omega,by omega⟩
    apply le_trans _ (single_le_sum (f := fun i => hit
      ((put y i w).idxOf y + (j+1) = (put y i w).idxOf x)) (fun _ _ => hit_nonneg _) hi)
    rw [idx_put hw o.fwd.right hi,shift_idx (x := y) (y := x) (fun e => o.rev.free e.le) (slot_bound hi),
      ite_eq_right (by omega),hit_yes (by omega)]
  rw [hit_no he]
  exact sum_nonneg fun _ _ => hit_nonneg _

theorem inner_mass (o : Opposed S x y) (h : j ≤ (inner S x y).card) :
    mass S x y 1 ≤ mass S y x (j+1) := by
  apply le_of_mul_le_mul_left _ (count_pos S)
  rw [← touch o,mass_av,scaled,insertion_sum o.fwd.right]
  exact sum_le_sum fun w hw => by rw [mul_one];exact inner_slots o (mem_orders.mp hw) h

end Balance.Door
end
end

/- DoorPost -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

theorem post_exact {t s k : ℕ} {z : ℝ} (f : ℕ → ℝ)
    (h : ∀ i, t ≤ i → i < s → f i = hit (t ≤ k ∧ k < i)*z) :
    ∑ i ∈ Ico t s, f i = hit (t ≤ k ∧ k+1 < s) * (((s:ℝ)-(k+1:ℝ))*z) := by
  by_cases he : t ≤ k ∧ k+1 < s
  · rw [hit_yes he,one_mul,halves t s k f]
    have h₁ : ∑ i ∈ Ico t (min s (k+1)), f i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_Ico] at hi
      rw [h i hi.1 (by omega),hit_no (by omega),zero_mul]
    rw [h₁,zero_add,max_eq_right (by omega : t ≤ k+1)]
    rw [sum_congr rfl (g := fun _ => z) (fun i hi => by
      rw [mem_Ico] at hi
      rw [h i (by omega) hi.2,hit_yes (by omega),one_mul]),
      sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub he.2.le,Nat.cast_succ]
  rw [hit_no he,zero_mul]
  apply sum_eq_zero
  intro i hi
  rw [mem_Ico] at hi
  rw [h i hi.1 hi.2,hit_no (by omega),zero_mul]

theorem pluck (o : Opposed S x y) {f g : List P → ℝ}
    (h : ∀ w, Ext (S.erase y) w → ∀ i, i ∈ slots S y w → w.idxOf x < i →
      f (put y i w) = g w) :
    part S x (down S y) (fence S y) f =
      part (S.erase y) x (down S y) (up S y) (fun w => along x (up S y) w * g w) := by
  unfold part
  rw [insertion_sum o.fwd.right]
  refine sum_congr rfl fun w hw => ?_
  have he := mem_orders.mp hw
  dsimp only
  rw [reduced_iff o he,along,rank,slots]
  apply post_exact
  intro i ht hs
  have hi : i ∈ slots S y w := mem_Ico.mpr ⟨ht,hs⟩
  rw [full_iff o he hi]
  by_cases hx : w.idxOf x < i
  · rw [h w he i hi hx]
  rw [hit_no (by omega),zero_mul,zero_mul]

theorem moment₁ (o : Opposed S x y) :
    part S x (down S y) (fence S y) (fun _ => 1) =
      part (S.erase y) x (down S y) (up S y) (along x (up S y)) := by
  simpa only [mul_one] using (pluck o (f := fun _ => 1) (g := fun _ => 1) (by intros;rfl))

theorem moment₂ (o : Opposed S x y) :
    part S x (down S y) (fence S y) (along x (up S y)) =
      part (S.erase y) x (down S y) (up S y)
      (fun w => along x (up S y) w * (along x (up S y) w + 1)) := by
  apply pluck o
  intro w _ i hi h
  rw [along,along,rank,rank,entry_put hi,
    shift_idx (x := y) (y := x) (fun e => o.rev.free e.le) (slot_bound hi),ite_eq_left h]
  push_cast
  ring

theorem cauchy (S C V : Finset P) (x : P) (f : List P → ℝ) :
    part S x C V f ^ 2 ≤ part S x C V (fun _ => 1) * part S x C V (fun w => f w ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq ((orders S).filter (event x C V)) (fun _ => (1:ℝ)) f
  simpa only [part,sum_hit_mul,one_mul,one_pow] using h

theorem moment_cap (o : Opposed S x y) :
    let a := count S * mass S x y 1
    let r := part S x (down S y) (fence S y) (fun _ => 1)
    r^2 + a*r ≤ a*part S x (down S y) (fence S y) (along x (up S y)) := by
  dsimp
  rw [moment₁ o,moment₂ o,← touch o]
  have he := cauchy (S.erase y) (down S y) (up S y) x (along x (up S y))
  simp only [part,mul_add,mul_one,sum_add_distrib,sq] at *
  linarith only [he]

end Balance.Door
end
end

/- DoorLocal -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
noncomputable section
namespace Balance.Door
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y : P} {u v w : List P} {i j k m : ℕ}

def spanNeg (x y : P) (w : List P) : ℝ :=
  ((w.idxOf x - (w.idxOf y + 0) : ℕ) : ℝ)

def costBack (S : Finset P) (x y : P) (w : List P) :=
  back x (down S y) w - 2 * spanNeg x y w

def costAlong (S : Finset P) (x y : P) (w : List P) :=
  hit (event x ∅ (fence S y) w) * along x (up S y) w - 2 * spanNeg y x w

theorem local_pre (o : Opposed S x y) (hw : Ext (S.erase y) w) :
    hit (event x (down S y) (up S y) w) * back x (down S y) w ≤
      ∑ i ∈ slots S y w, hit ((put y i w).idxOf y < (put y i w).idxOf x) := by
  rw [reduced_iff o hw,back,rank,slots]
  apply pre_slots
  intro i ht hs
  have hi : i ∈ slots S y w := mem_Ico.mpr ⟨ht,hs⟩
  rw [idx_put hw o.fwd.right hi,shift_idx (x := y) (y := x)
    (fun e => o.rev.free e.le) (slot_bound hi)]
  congr 1
  split <;> exact propext (by omega)

theorem local_back (o : Opposed S x y) (hw : Ext (S.erase y) w) :
    ∑ i ∈ slots S y w, costBack S x y (put y i w) ≤
      hit (event x (down S y) (up S y) w) * (back x (down S y) w * along x (up S y) w) := by
  rw [reduced_iff o hw,back,along,rank,slots,halves _ _ (w.idxOf x)]
  apply add_le_of_nonpos_of_le
  · apply reflect_pre
    intro i ht hs hi
    have h : i ∈ slots S y w := mem_Ico.mpr ⟨ht,hs⟩
    rw [costBack,back,rank,finish_put h,spanNeg,idx_put hw o.fwd.right h,shift_idx
      (x := y) (y := x) (fun e => o.rev.free e.le) (slot_bound h),ite_eq_right hi.not_gt,
      Nat.cast_sub (by omega)]
    push_cast
    ring
  · apply post_cap
    intro i ht hs hi
    have h : i ∈ slots S y w := mem_Ico.mpr ⟨ht,hs⟩
    rw [costBack,back,rank,finish_put h,spanNeg,idx_put hw o.fwd.right h,shift_idx
      (x := y) (y := x) (fun e => o.rev.free e.le) (slot_bound h),ite_eq_left hi,
      Nat.sub_eq_zero_of_le (by omega)]
    simp

theorem local_along (o : Opposed S x y) (hw : Ext (S.erase y) w) :
    ∑ i ∈ slots S y w, costAlong S x y (put y i w) ≤ 0 := by
  rw [slots,halves _ _ (w.idxOf x)]
  apply add_nonpos
  · apply sum_nonpos
    intro i hi
    rw [mem_Ico] at hi
    have h : i ∈ slots S y w := mem_Ico.mpr ⟨hi.1,by omega⟩
    rw [costAlong,event,after_iff o (hw.place o.fwd.right h),spanNeg,idx_put hw o.fwd.right h,
      shift_idx (x := y) (y := x) (fun e => o.rev.free e.le) (slot_bound h),ite_eq_right (by omega),
      hit_no (by omega),Nat.sub_eq_zero_of_le (by omega)]
    simp
  · apply reflect_post
    intro i ht hs hi
    have h : i ∈ slots S y w := mem_Ico.mpr ⟨ht,hs⟩
    rw [costAlong,event,after_iff o (hw.place o.fwd.right h),along,rank,spanNeg,entry_put h,
      idx_put hw o.fwd.right h,shift_idx (x := y) (y := x)
        (fun e => o.rev.free e.le) (slot_bound h),ite_eq_left hi,
      hit_yes ⟨empty_subset _,hi⟩,Nat.cast_sub (by omega)]
    push_cast
    ring

end Balance.Door
end
end
