import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band30A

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


/- Upstream section MinorLowerSum. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorLowerSum

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorAngleTest
open FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorPower
open FiveCycle.MinorSpatialScore FiveCycle.MinorAxis FiveCycle.MinorRes FiveCycle.MinorLine

open FiveCycle.MinorCenter FiveCycle.MinorFrequency FiveCycle.MinorAxes FiveCycle.MinorLongGrid
open FiveCycle.MinorRowMean FiveCycle.MinorScaledRows FiveCycle.MinorPrimitiveRows
open FiveCycle.MinorVisitedPrimes

variable (d : Data) (W : Finset (Site d))
set_option maxHeartbeats 850000 in
theorem exchange (e : ℕ) (B : ℕ → ℕ → ℝ) :
    mass d.V e B (sliced d W) = average (res d) (fun i =>
      mass d.V e B (fun y r => bit (allTests d W (mid (res d) i) y r))) := by
  simp only [mass,term,sliced,average,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 850000 in
noncomputable def err (d : Data) : ℝ := 270*((K d:ℝ)+1)/res d

set_option maxHeartbeats 850000 in
theorem bound (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) (hc : W.card ≤ 2*n d.b)
    {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime) (f : ℕ → Vec)
    (e : ℕ) (he : 0 < e) (hl : e ≤ res d) :
    |mass d.V e (row T f) (sliced d W) -
     avg (modN T) (fun s => avg (modN T) (row T f s)) * volume d W| ≤ err d := by
  have h : res d*e ≤ d.V := by
    refine (Nat.mul_le_mul_left (res d) hl).trans ?_
    rw [← sq]
    exact square d
  rw [exchange,grid_sum d W hw]
  have heq : err d = 15*(18*((K d:ℝ)+1)/res d) := by unfold err; ring
  rw [heq]
  apply approx (pos d)
  intro i
  exact MinorAxes.bound (pos d) (MinorRealEvent.limits d).2 he h (MinorRowLaw.pos ht)
    (bounds T f) (MinorRowLaw.right T f) (MinorRowLaw.left T f)
    (fun y _ _ => MinorSpatialScore.cuts d W hc (mid (res d) i) y)
    (fun r _ _ => MinorSpatialScore.short d W (mid (res d) i) r)

set_option maxHeartbeats 850000 in
theorem estimate (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) (hc : W.card ≤ 2*n d.b)
    (hp : (∏ p ∈ support W,p) ≤ 2^((n d.b)^2))
    (f : ℕ → Vec) (hf : ∀ p ∈ support W, primitive (f p)) :
    |prim d.V (row (support W) f) (sliced d W) -
      kappa d.V*(volume d W*MinorAgreement.density W)| ≤ 2*err d+1/(res d:ℝ)*60 := by
  exact MinorPrimitiveRows.estimate (MinorRealEvent.limits d).2 (pos d) (support_sub d hp)
    hf (bounded d W) (volume_bound d W) (by unfold err; positivity)
    (bound d W hw hc (fun _ h => MinorVisitedPrimes.prime d.hf h) f)

end FiveCycle.MinorLowerSum
end

/- Upstream section MinorSlices. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSlices

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorAngleTest
open FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorPower
open FiveCycle.MinorSpatialScore FiveCycle.MinorAxis FiveCycle.MinorRes FiveCycle.MinorLine

open FiveCycle.MinorRoot FiveCycle.MinorRealEvent FiveCycle.MinorVisitedPrimes
open FiveCycle.MinorScaledRows FiveCycle.MinorDiscrepancy FiveCycle.MinorRepresentative

set_option maxHeartbeats 850000 in
theorem at_row {V : ℕ} {x : ℕ × ℕ} (hx : x ∈ rows V 1) :
    V < x.1 ∧ x.1 ≤ 2*V ∧ 0 < x.2 ∧ x.2 < x.1 := by
  simpa only [one_mul] using (MinorScaledRows.mem (by decide : 0 < 1) x).mp hx

set_option maxHeartbeats 850000 in
private theorem factor (u v : ℕ) : roots u v =
    (Finset.Icc u (16*u) ×ˢ rows v 1).filter fun g => g.1*g.2.2 ≡ 1 [MOD g.2.1] := by
  ext g
  simp only [roots,rows,denoms,Nat.div_one,Finset.mem_filter,Finset.mem_product,and_assoc]

variable {d : Data} {x : ℕ × ℕ} {W : Finset (Site d)} {f : ℕ → Vec} {u : ℕ}

set_option maxHeartbeats 850000 in
theorem is_root (hx : x ∈ rows d.V 1) (hu : u ∈ Finset.Icc (U d) (16*U d))
    (hh : MinorAllowedProgression.H (support W) f x.1 x.2 u) :
    (u,x) ∈ roots (U d) d.V ∧ x.1.Coprime x.2 ∧ lines (support W) f u (c (u,x)) := by
  obtain ⟨a,he,hl⟩ := hh
  have hg : (u,x) ∈ roots (U d) d.V := by
    rw [factor]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hx⟩,
      (MinorBezout.modEq_iff _ _ _).mpr ⟨a,he⟩⟩
  refine ⟨hg,(MinorBezout.coprime_iff _ _).mpr ⟨u,a,he⟩,?_⟩
  have hdet := MinorRoot.det (limits d).1 (limits d).2 hg
  have hs : 0 < x.1 := Nat.zero_lt_of_lt (at_row hx).1
  have eq : c (u,x) = a := by
    apply mul_left_cancel₀ (by positivity : (x.1:ℤ) ≠ 0)
    dsimp only at hdet
    omega
  rwa [eq]

set_option maxHeartbeats 850000 in
noncomputable def hits (d : Data) (W : Finset (Site d)) (f : ℕ → Vec) (x : ℕ × ℕ) : ℝ :=
  ((Finset.Icc (U d) (16*U d)).filter fun i =>
    MinorAllowedProgression.H (support W) f x.1 x.2 i ∧ ∀ a ∈ W, zone d (i,x) a).card

set_option maxHeartbeats 850000 in
theorem grouped (d : Data) (W : Finset (Site d)) (f : ℕ → Vec) :
    (count d W f:ℝ) = ∑ x ∈ rows d.V 1, hits d W f x := by
  have eq : ((roots (U d) d.V).filter fun g =>
      (∀ a ∈ W, zone d g a) ∧ lines (support W) f g.1 (c g)) =
      (Finset.Icc (U d) (16*U d) ×ˢ rows d.V 1).filter fun g =>
      MinorAllowedProgression.H (support W) f g.2.1 g.2.2 g.1 ∧ ∀ a ∈ W, zone d g a := by
    ext ⟨i,x⟩
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨hg,hz,hl⟩
      have he := MinorRoot.det (limits d).1 (limits d).2 hg
      rw [factor] at hg
      exact ⟨Finset.mem_product.mp (Finset.mem_filter.mp hg).1,⟨_,he,hl⟩,hz⟩
    · rintro ⟨⟨hi,hx⟩,hh,hz⟩
      have hr := is_root hx hi hh
      exact ⟨hr.1,hz,hr.2.2⟩
  rw [count,eq,← Finset.sum_boole,Finset.sum_product,Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [hits,← Finset.sum_boole]

end FiveCycle.MinorSlices
end

/- Upstream section MinorStrip. -/
section
open scoped Classical

namespace FiveCycle.MinorStrip

open MinorAxis (mid)
open MinorHull (node)

private theorem distance {R i j : ℕ} (hR : 0 < R) {a c : ℝ} (ha : 1/2 ≤ a)
    (hi : |mid R i*a-c| ≤ 1/(R:ℝ))
    (hj : |mid R j*a-c| ≤ 1/(R:ℝ)) :
    |(i:ℝ)-j| ≤ 4 := by
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have he : mid R i*a-mid R j*a = ((i:ℝ)-j)*a/(R:ℝ) := by
    simp only [mid, node]
    ring
  have hd := (abs_sub (mid R i*a-c) (mid R j*a-c)).trans (add_le_add hi hj)
  rw [sub_sub_sub_cancel_right, he, abs_div, abs_mul, abs_of_pos hR', abs_of_nonneg ha₀] at hd
  have hprod : |(i:ℝ)-j| * a ≤ 2 := calc
    _ ≤ (1/(R:ℝ)+1/(R:ℝ))*R := (div_le_iff₀ hR').mp hd
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hR'.ne']; norm_num
  have ha' := mul_le_mul_of_nonneg_left ha (abs_nonneg ((i:ℝ)-j))
  linarith only [hprod, ha']

theorem count (R : ℕ) (hR : 0 < R) (a c : ℝ) (ha : 1/2 ≤ a) :
    ((Finset.Ico R (16*R)).filter (fun i : ℕ => |mid R i*a-c| ≤ 1/(R:ℝ))).card ≤ 6 := by
  let S := (Finset.Ico R (16*R)).filter (fun i : ℕ => |mid R i*a-c| ≤ 1/(R:ℝ))
  change S.card ≤ 6
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hsub : S ⊆ Finset.Icc j (j+4) := by
      intro i hi
      have hd := distance hR ha (Finset.mem_filter.mp hi).2 hj
      have hi' : (i:ℝ) ≤ (j:ℝ)+4 := by linarith only [(abs_le.mp hd).2]
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S i hi, by exact_mod_cast hi'⟩
    apply (Finset.card_le_card hsub).trans
    rw [Nat.card_Icc]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

theorem le_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (y ≤ c ↔ y-δ ≤ c)) :
    |y-c| ≤ e := by
  have he := (abs_nonneg δ).trans hδ
  obtain ⟨hδl, hδr⟩ := abs_le.mp hδ
  by_cases h₁ : y ≤ c
  · by_cases h₂ : y-δ ≤ c
    · exact False.elim (h (iff_of_true h₁ h₂))
    · exact abs_le.mpr ⟨by linarith only [not_le.mp h₂, hδl],
        by linarith only [h₁, he]⟩
  · by_cases h₂ : y-δ ≤ c
    · exact abs_le.mpr ⟨by linarith only [not_le.mp h₁, he],
        by linarith only [h₂, hδr]⟩
    · exact False.elim (h (iff_of_false h₁ h₂))

theorem lt_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (c < y ↔ c < y-δ)) :
    |y-c| ≤ e := by
  apply le_change hδ
  intro he
  apply h
  simpa only [not_le] using not_congr he

theorem ge_change {y c δ e : ℝ} (hδ : |δ| ≤ e) (h : ¬ (c ≤ y ↔ c ≤ y-δ)) :
    |y-c| ≤ e := by
  have hneg : |-δ| ≤ e := by simpa only [abs_neg] using hδ
  have hh : ¬ (c ≤ y ↔ c - -δ ≤ y) := by
    intro he
    apply h
    exact he.trans ⟨fun h' => by linarith only [h'], fun h' => by linarith only [h']⟩
  simpa only [abs_sub_comm c y] using le_change hneg hh

end FiveCycle.MinorStrip
end

/- Upstream section MinorLongStrip. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorLongStrip

open MinorAxis (mid)

def mask {α : Type*} (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop) (x : ℝ) : Prop :=
  ∀ a ∈ W, 1 ≤ x*τ a+ε a ∧ x*τ a+ε a ≤ 16 ∧
    b a < x*τ a+ε a ∧ x*τ a+ε a ≤ c a ∧ G a

theorem interval {α : Type*} (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) :
    MinorHull.interval (mask W τ ε b c G) := by
  intro x y z hxy hyz hx hz a ha
  obtain ⟨hx₁, _, hxb, _, hg⟩ := hx a ha
  obtain ⟨_, hz₁, _, hzc, _⟩ := hz a ha
  have hτ' : 0 ≤ τ a := (by norm_num : (0:ℝ) ≤ 1/2).trans (hτ a ha hg)
  have hmon : Monotone (fun x : ℝ => x*τ a+ε a) := by
    intro u v huv
    exact add_le_add_left (mul_le_mul_of_nonneg_right huv hτ') _
  exact ⟨hx₁.trans (hmon hxy), (hmon hyz).trans hz₁,
    hxb.trans_le (hmon hxy), (hmon hyz).trans hzc, hg⟩

theorem bound {α : Type*} (R : ℕ) (hR : 0 < R) (W : Finset α)
    (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) (hε : ∀ a ∈ W, |ε a| ≤ 1/(R:ℝ)) :
    |(((Finset.Ico R (16*R)).filter (fun i => mask W τ ε b c G (mid R i))).card:ℝ) -
      (((Finset.Ico R (16*R)).filter (fun i => mask W τ (fun _ => 0) b c G (mid R i))).card:ℝ)| ≤
      24*(W.card:ℝ) := by
  let I := Finset.Ico R (16*R)
  let A := I.filter (fun i => mask W τ ε b c G (mid R i))
  let B := I.filter (fun i => mask W τ (fun _ => 0) b c G (mid R i))
  let strip (a : α) (t : ℝ) :=
    I.filter (fun i : ℕ => G a ∧ |mid R i*τ a-t| ≤ 1/(R:ℝ))
  let fee (a : α) := strip a 1 ∪ strip a 16 ∪ strip a (b a) ∪ strip a (c a)
  let D := W.biUnion fee
  have hstrip (a : α) (ha : a ∈ W) (t : ℝ) : (strip a t).card ≤ 6 := by
    by_cases hg : G a
    · simpa only [strip, I, hg, true_and] using MinorStrip.count R hR (τ a) t (hτ a ha hg)
    · simp [strip, hg]
  have hfee (a : α) (ha : a ∈ W) : (fee a).card ≤ 24 := by
    dsimp only [fee]
    have h₁ := Finset.card_union_le (strip a 1) (strip a 16)
    have h₂ := Finset.card_union_le (strip a 1 ∪ strip a 16) (strip a (b a))
    have h₃ := Finset.card_union_le (strip a 1 ∪ strip a 16 ∪ strip a (b a)) (strip a (c a))
    have hb₁ := hstrip a ha 1
    have hb₂ := hstrip a ha 16
    have hb₃ := hstrip a ha (b a)
    have hb₄ := hstrip a ha (c a)
    omega
  have hD : D.card ≤ 24*W.card := calc
    _ ≤ ∑ a ∈ W, (fee a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ W, 24 := Finset.sum_le_sum hfee
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_comm _ _
  have stable (i : ℕ) (hi : i ∈ I) (hiD : i ∉ D) (hg : ∀ a ∈ W, G a) :
      mask W τ (fun _ => 0) b c G (mid R i) ↔ mask W τ ε b c G (mid R i) := by
    simp only [mask, add_zero]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    let y := mid R i*τ a
    have hδ : |-ε a| ≤ 1/(R:ℝ) := by simpa only [abs_neg] using hε a ha
    have noStrip (t : ℝ) (ht : strip a t ⊆ fee a) : ¬ |y-t| ≤ 1/(R:ℝ) := by
      intro hh
      exact hiD (Finset.mem_biUnion.mpr ⟨a, ha, ht (Finset.mem_filter.mpr ⟨hi, hg a ha, hh⟩)⟩)
    have h1 : (1 ≤ y ↔ 1 ≤ y+ε a) := by
      by_contra hn
      exact noStrip 1 (fun _ hi' => Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hi')))
        (MinorStrip.ge_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have hb : (b a < y ↔ b a < y+ε a) := by
      by_contra hn
      exact noStrip (b a) (fun _ hi' => Finset.mem_union_left _ (Finset.mem_union_right _ hi'))
        (MinorStrip.lt_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have upper (t : ℝ) (ht : strip a t ⊆ fee a) : (y ≤ t ↔ y+ε a ≤ t) := by
      by_contra hn
      exact noStrip t ht (MinorStrip.le_change hδ (by simpa only [sub_neg_eq_add] using hn))
    have h16 := upper 16 (fun _ hi' => Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hi')))
    have hc := upper (c a) (fun _ hi' => Finset.mem_union_right _ hi')
    exact and_congr h1 (and_congr h16 (and_congr hb (and_congr hc Iff.rfl)))
  have hab : A ⊆ B ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · obtain ⟨hiI, hiA⟩ := Finset.mem_filter.mp hi
      have hiB := (stable i hiI hiD (fun a ha => (hiA a ha).2.2.2.2)).mpr hiA
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hiB⟩)
  have hba : B ⊆ A ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · obtain ⟨hiI, hiB⟩ := Finset.mem_filter.mp hi
      have hiA := (stable i hiI hiD (fun a ha => (hiB a ha).2.2.2.2)).mp hiB
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hiA⟩)
  have hab' : (A.card:ℝ) ≤ (B.card:ℝ)+D.card := by
    exact_mod_cast (Finset.card_le_card hab).trans (Finset.card_union_le B D)
  have hba' : (B.card:ℝ) ≤ (A.card:ℝ)+D.card := by
    exact_mod_cast (Finset.card_le_card hba).trans (Finset.card_union_le A D)
  have hD' : (D.card:ℝ) ≤ 24*(W.card:ℝ) := by exact_mod_cast hD
  change |(A.card:ℝ)-(B.card:ℝ)| ≤ 24*(W.card:ℝ)
  exact abs_le.mpr ⟨by linarith only [hba', hD'], by linarith only [hab', hD']⟩

end FiveCycle.MinorLongStrip
end

/- Upstream section MinorPhysical. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPhysical

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorAngleTest
open FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorPower
open FiveCycle.MinorSpatialScore FiveCycle.MinorAxis FiveCycle.MinorRes FiveCycle.MinorLine

open FiveCycle.MinorRoot FiveCycle.MinorRealEvent FiveCycle.MinorVisitedPrimes
open FiveCycle.MinorScaledRows FiveCycle.MinorDiscrepancy FiveCycle.MinorRepresentative
open FiveCycle.MinorSlices FiveCycle.MinorCenter FiveCycle.MinorLongStrip

set_option maxHeartbeats 850000 in
noncomputable def slope (d : Data) (x : ℕ × ℕ) (a : Site d) := tau a.2 ((x.2:ℝ)/x.1)
set_option maxHeartbeats 850000 in
noncomputable def offset (d : Data) (x : ℕ × ℕ) (a : Site d) :=
  -(a.2.2:ℝ)/((U d:ℝ)*x.1)
set_option maxHeartbeats 850000 in
noncomputable def lo (d : Data) (a : Site d) := (total a.1:ℝ)/H d
set_option maxHeartbeats 850000 in
noncomputable def hi (d : Data) (a : Site d) := 2*(total a.1:ℝ)/H d
set_option maxHeartbeats 850000 in
def gate (d : Data) (x : ℕ × ℕ) (a : Site d) :=
  1 < (x.1:ℝ)/d.V*slope d x a ∧ (x.1:ℝ)/d.V*slope d x a ≤ 2 ∧ testAt d a ((x.2:ℝ)/x.1)

variable {d : Data} {x : ℕ × ℕ} {u : ℕ} {a : Site d}

set_option maxHeartbeats 850000 in
theorem big (hx : x ∈ rows d.V 1) : 2*res d ≤ x.1 := by
  have hh := threshold d
  have hl : 0 < 2^n d.b := by positivity
  have h := square d
  have hv := (at_row hx).1
  nlinarith only [hh,hl,h,hv]

set_option maxHeartbeats 850000 in
theorem slope_bound (hx : x ∈ rows d.V 1) (h : 1 < (x.1:ℝ)/d.V*slope d x a) :
    1/2 ≤ slope d x a := by
  have hv := (limits d).2
  refine MinorCenter.lower (by positivity) ?_ h
  rw [div_le_iff₀ (by positivity : 0 < (d.V:ℝ))]
  exact_mod_cast (at_row hx).2.1

set_option maxHeartbeats 850000 in
theorem offset_bound (hx : x ∈ rows d.V 1)
    (ha : a ∈ base d.I d.P (width d.b+1) (Z d)) :
    |offset d x a| ≤ 1/(res d:ℝ) := by
  obtain ⟨hu,hv⟩ := limits d
  have hs := hv.trans (at_row hx).1
  have hr := pos d
  have hz : |a.2.2| ≤ (Z d:ℤ) := abs_le.mpr
    (Finset.mem_Icc.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2).2)
  have hb : |(a.2.2:ℝ)| ≤ res d := by
    exact_mod_cast hz.trans (by exact_mod_cast MinorRes.box d : (Z d:ℤ) ≤ res d)
  rw [offset,abs_div,abs_neg,abs_of_pos (by positivity : 0 < (U d:ℝ)*x.1),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← sq]
  exact_mod_cast (square d).trans ((at_row hx).1.le.trans (Nat.le_mul_of_pos_left _ hu))

set_option maxHeartbeats 850000 in
theorem upper_eq (hx : x ∈ rows d.V 1) (hg : (u,x) ∈ roots (U d) d.V) (a : Site d) :
    (u:ℝ)/U d*slope d x a + offset d x a = ((act (u,x) a.2).1:ℝ)/U d := by
  obtain ⟨hu,hv⟩ := limits d
  have hs := hv.trans (at_row hx).1
  have hh : (u:ℝ)*x.2-(x.1:ℝ)*c (u,x) = 1 := by
    exact_mod_cast MinorRoot.det hu hv hg
  simp only [act,dot,slope,tau,offset,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  field_simp
  linear_combination (a.2.2:ℝ)*hh

set_option maxHeartbeats 850000 in
theorem lower_eq (hx : x ∈ rows d.V 1) (u : ℕ) (a : Site d) :
    (x.1:ℝ)/d.V*slope d x a = ((act (u,x) a.2).2:ℝ)/d.V := by
  simp only [act,dot_eq _ (Nat.zero_lt_of_lt (at_row hx).1),slope]
  ring

end FiveCycle.MinorPhysical
end

/- Upstream section MinorZoneMask. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorZoneMask

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorAngleTest
open FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorPower
open FiveCycle.MinorSpatialScore FiveCycle.MinorAxis FiveCycle.MinorRes FiveCycle.MinorLine

open FiveCycle.MinorRoot FiveCycle.MinorRealEvent FiveCycle.MinorVisitedPrimes
open FiveCycle.MinorScaledRows FiveCycle.MinorDiscrepancy FiveCycle.MinorRepresentative
open FiveCycle.MinorSlices FiveCycle.MinorCenter FiveCycle.MinorLongStrip

open FiveCycle.MinorPhysical

variable {d : Data} {x : ℕ × ℕ} {u : ℕ} {W : Finset (Site d)}

set_option maxHeartbeats 850000 in
theorem unshifted (d : Data) (x : ℕ × ℕ) (W : Finset (Site d)) (t : ℝ) :
    mask W (slope d x) (fun _ => 0) (lo d) (hi d) (gate d x) t ↔
      allTests d W t ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) := by
  have hh : 0 < (H d:ℝ) := by unfold H; positivity
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  simp only [add_zero,lo,hi,div_lt_iff₀ hh,le_div_iff₀ hh,
    gate,MinorPhysical.slope,spatial]
  rw [mul_comm (t*tau _ _) (H d:ℝ)]
  tauto

set_option maxHeartbeats 850000 in
private theorem normalized (d : Data) (w v : ℤ) (a : Site d) :
    (1 ≤ (w:ℝ)/U d ∧ (w:ℝ)/U d ≤ 16 ∧ lo d a < (w:ℝ)/U d ∧ (w:ℝ)/U d ≤ hi d a ∧
      1 < (v:ℝ)/d.V ∧ (v:ℝ)/d.V ≤ 2) ↔
    ((U d:ℤ) ≤ w ∧ w ≤ ↑(16*U d:ℕ) ∧ ↑(total a.1*d.L:ℕ) < w ∧
      w ≤ ↑(total a.1*(2*d.L):ℕ) ∧ (d.V:ℤ) < v ∧ v ≤ ↑(2*d.V:ℕ)) := by
  obtain ⟨hu,hv⟩ := limits d
  have hU : 0 < (U d:ℝ) := by positivity
  have hV : 0 < (d.V:ℝ) := by positivity
  have hh : 0 < (H d:ℝ) := by unfold H; positivity
  have hL : 0 < d.L := by
    by_contra! h
    rw [U,show d.L = 0 by omega,mul_zero] at hu
    omega
  have he : (U d:ℝ) = (H d:ℝ)*d.L := Nat.cast_mul _ _
  have e1 : lo d a = (total a.1:ℝ)*d.L/U d := by rw [lo,he]; field_simp
  have e2 : hi d a = (total a.1:ℝ)*(2*d.L)/U d := by rw [hi,he]; field_simp
  rw [e1,e2,le_div_iff₀ hU,one_mul,div_le_iff₀ hU,div_lt_div_iff_of_pos_right hU,
    div_le_div_iff_of_pos_right hU,lt_div_iff₀ hV,one_mul,div_le_iff₀ hV]
  norm_cast

set_option maxHeartbeats 850000 in
theorem shifted (hx : x ∈ rows d.V 1) (hg : (u,x) ∈ roots (U d) d.V)
    (hc : x.1.Coprime x.2) (hw : W ⊆ base d.I d.P (width d.b+1) (Z d)) :
    mask W (slope d x) (offset d x) (lo d) (hi d) (gate d x) ((u:ℝ)/U d) ↔
    ∀ a ∈ W, zone d (u,x) a := by
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have he := upper_eq hx hg a
  have hf := lower_eq hx u a
  have ht (h : 1 < ((act (u,x) a.2).2:ℝ)/d.V) :=
    MinorCenter.check (d:=d) (a:=a) (Finset.mem_filter.mp (hw ha)).2.2 hc
      (at_row hx).2.2.2.le (big hx) (slope_bound hx (a:=a) (hf.symm ▸ h))
  simp only [he,gate,hf,zone]
  have heq := normalized d (act (u,x) a.2).1 (act (u,x) a.2).2 a
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := heq.mp ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨a1,a2,a5,a6,a3,a4,(ht h5).mpr h7⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := heq.mpr ⟨h1,h2,h5,h6,h3,h4⟩
    exact ⟨a1,a2,a3,a4,a5,a6,(ht a5).mp h7⟩

end FiveCycle.MinorZoneMask
end

/- Upstream section MinorProgression. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorProgression

open MinorHull (interval node)
open MinorAxis (mid)

theorem bound (H : ℕ → Prop) {U m R : ℕ} (hU : 0 < U) (hm : 0 < m) (hR : 0 < R)
    (r : ℤ) (hH : ∀ i : ℕ, H i ↔ (m:ℤ) ∣ (i:ℤ)-r)
    (L : ℝ → Prop) (hL : interval L) (hL' : ∀ a, L a → 1 ≤ a ∧ a ≤ 16) :
    |(((Finset.Icc U (16*U)).filter (fun i : ℕ => H i ∧ L ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter (fun j => L (mid R j))).card:ℝ)| ≤
      4+2*((U:ℝ)/m/R) := by
  let rem := (r % (m:ℤ)).toNat
  let index (k : ℕ) := m*k+rem
  let x : ℝ := (U:ℝ)/m
  let y : ℝ := (rem:ℝ)/m
  let A := (Finset.Icc U (16*U)).filter (fun i : ℕ => H i ∧ L ((i:ℝ)/U))
  let K := (Finset.range (16*U+1)).filter (fun k => L (node x y k))
  let B := (Finset.Ico R (16*R)).filter (fun j => L (mid R j))
  have hmZ : 0 < (m:ℤ) := by exact_mod_cast hm
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hx : 0 < x := div_pos hU' hm'
  have hremZ : (rem:ℤ) = r % (m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hremZlt : (rem:ℤ) < m := by
    rw [hremZ]
    exact Int.emod_lt_of_pos r hmZ
  have hoff : (m:ℤ) ∣ r-(rem:ℤ) := by
    refine ⟨r/(m:ℤ), ?_⟩
    rw [hremZ]
    linear_combination -(Int.emod_add_ediv_mul r (m:ℤ))
  have hshift (i : ℕ) : H i ↔ (m:ℤ) ∣ (i:ℤ)-(rem:ℤ) := by
    rw [hH]
    constructor
    · intro hi
      rw [show (i:ℤ)-(rem:ℤ) = ((i:ℤ)-r)+(r-(rem:ℤ)) by ring]
      exact dvd_add hi hoff
    · intro hi
      rw [show (i:ℤ)-r = ((i:ℤ)-(rem:ℤ))-(r-(rem:ℤ)) by ring]
      exact dvd_sub hi hoff
  have hindex_H (k : ℕ) : H (index k) := by
    apply (hshift (index k)).mpr
    refine ⟨k, ?_⟩
    simp only [index, Nat.cast_add, Nat.cast_mul, add_sub_cancel_right]
  have hindex_surj (i : ℕ) (hi : H i) : ∃ k : ℕ, index k = i := by
    obtain ⟨q, hq⟩ := (hshift i).mp hi
    have hq₀ : 0 ≤ q := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hmZ.le
      linarith only [hq, hmul, hremZlt, Int.natCast_nonneg i]
    refine ⟨q.toNat, ?_⟩
    have he : (index q.toNat:ℤ) = i := by
      simp only [index, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hq₀]
      linarith only [hq]
    exact_mod_cast he
  have hinj : Function.Injective index := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hij)
  have hnode (k : ℕ) : node x y k = (index k:ℝ)/U := by
    simp only [node, x, y, index, Nat.cast_add, Nat.cast_mul]
    rw [div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm (k:ℝ)]
  have hlegal (k : ℕ) (hk : L (node x y k)) : index k ∈ Finset.Icc U (16*U) := by
    obtain ⟨hl, hh⟩ := hL' _ hk
    rw [hnode, le_div_iff₀ hU', one_mul] at hl
    rw [hnode, div_le_iff₀ hU'] at hh
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
  have hk_mem (k : ℕ) : k ∈ K ↔ L (node x y k) := by
    refine ⟨fun hk => (Finset.mem_filter.mp hk).2, fun hk => ?_⟩
    have hupper := (Finset.mem_Icc.mp (hlegal k hk)).2
    have he : k ≤ index k :=
      (Nat.le_mul_of_pos_left k hm).trans (by unfold index; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
  have hb_mem (j : ℕ) : j ∈ B ↔ L (node R (1/2) j) := by
    refine ⟨fun hj => (Finset.mem_filter.mp hj).2, fun hj => ?_⟩
    obtain ⟨hl, hh⟩ := hL' _ hj
    rw [node, le_div_iff₀ hR', one_mul] at hl
    rw [node, div_le_iff₀ hR'] at hh
    have hlo : R < j+1 := by
      exact_mod_cast (show (R:ℝ) < (j:ℝ)+1 by linarith only [hl])
    have hup : j < 16*R := by
      exact_mod_cast (show (j:ℝ) < 16*(R:ℝ) by linarith only [hh])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hup⟩, hj⟩
  have himage : K.image index = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      have hkn := (hk_mem k).mp hk
      exact Finset.mem_filter.mpr ⟨hlegal k hkn, hindex_H k, by rwa [hnode] at hkn⟩
    · intro hi
      obtain ⟨_, hHi, hLi⟩ := Finset.mem_filter.mp hi
      obtain ⟨k, rfl⟩ := hindex_surj i hHi
      exact Finset.mem_image.mpr ⟨k, (hk_mem k).mpr (by rwa [hnode]), rfl⟩
  have hcard : K.card = A.card := by
    rw [← himage, Finset.card_image_of_injective _ hinj]
  have hy : y < 1 := (div_lt_iff₀ hm').mpr (by
    rw [one_mul]
    exact_mod_cast hremZlt)
  have hleft (a : ℝ) (ha : L a) : -1 ≤ x*a-y ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have ha₀ := zero_le_one.trans (hL' _ ha).1
    have hx₀ := mul_nonneg hx.le ha₀
    have hR₀ := mul_nonneg hR'.le ha₀
    exact ⟨by linarith only [hx₀, hy], by linarith only [hR₀]⟩
  have he := MinorHull.bound hL hx hR' hleft K B hk_mem hb_mem
    (fun _ => (1:ℝ)) 1 (by decide) (by intro i; norm_num) (by intro i; rfl)
  change |(A.card:ℝ)-x/R*(B.card:ℝ)| ≤ 4+2*(x/R)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, Nat.cast_one, div_one, hcard] using he

end FiveCycle.MinorProgression
end

/- Upstream section MinorCompareLong. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorCompareLong

open FiveCycle.MinorAxis FiveCycle.MinorLongStrip

set_option maxHeartbeats 850000 in
theorem range_mid {R i : ℕ} (hr : 0 < R) (hi : i ∈ Finset.Ico R (16*R)) :
    1 ≤ mid R i ∧ mid R i ≤ 16 := by
  have hp : 0 < (R:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  rw [mid,MinorHull.node,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [show (R:ℝ) ≤ i by exact_mod_cast hl]
  · linarith only [show (i:ℝ)+1 ≤ 16*R by exact_mod_cast hu]

set_option maxHeartbeats 850000 in
theorem bound {α : Type*} {U m R : ℕ} (hU : 0 < U) (hm : 0 < m) (hR : 0 < R)
    (D : ℕ → Prop) (hd : ∃ r : ℤ, ∀ i : ℕ, D i ↔ (m:ℤ) ∣ (i:ℤ)-r)
    (W : Finset α) (τ ε b c : α → ℝ) (G : α → Prop)
    (hτ : ∀ a ∈ W, G a → 1/2 ≤ τ a) (hε : ∀ a ∈ W, |ε a| ≤ 1/(R:ℝ)) :
    |(((Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter
        (fun i => mask W τ (fun _ => 0) b c G (mid R i))).card:ℝ)| ≤
        4+(2+24*(W.card:ℝ))*((U:ℝ)/m/R) := by
  obtain ⟨r,hr⟩ := hd
  let L (x : ℝ) := (1 ≤ x ∧ x ≤ 16) ∧ mask W τ ε b c G x
  have hL : MinorHull.interval L := by
    intro x y z hxy hyz hx hz
    exact ⟨⟨hx.1.1.trans hxy,hyz.trans hz.1.2⟩,
      MinorLongStrip.interval W τ ε b c G hτ x y z hxy hyz hx.2 hz.2⟩
  have h := MinorProgression.bound D hU hm hR r hr L hL (fun _ hx => hx.1)
  have f : (Finset.Icc U (16*U)).filter (fun i => D i ∧ L ((i:ℝ)/U)) =
      (Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U)) := by
    refine Finset.filter_congr fun i hi => ?_
    have hh : 1 ≤ (i:ℝ)/U ∧ (i:ℝ)/U ≤ 16 := by
      rw [le_div_iff₀ (by positivity : 0 < (U:ℝ)),one_mul,div_le_iff₀ (by positivity)]
      exact_mod_cast Finset.mem_Icc.mp hi
    simp only [L,hh,true_and]
  have g : (Finset.Ico R (16*R)).filter (fun j => L (mid R j)) =
      (Finset.Ico R (16*R)).filter (fun j => mask W τ ε b c G (mid R j)) := by
    refine Finset.filter_congr fun i hi => ?_
    simp only [L,range_mid hR hi,true_and]
  have h' : |(((Finset.Icc U (16*U)).filter (fun i => D i ∧ mask W τ ε b c G ((i:ℝ)/U))).card:ℝ) -
      (U:ℝ)/m/R * (((Finset.Ico R (16*R)).filter (fun i => mask W τ ε b c G (mid R i))).card:ℝ)| ≤ 4+2*((U:ℝ)/m/R) := by
    rw [← f,← g]
    convert h using 1
    congr! 7
  refine (abs_sub_le _ _ _).trans (add_le_add h' ?_ |>.trans_eq
    (show 4+2*((U:ℝ)/m/R)+((U:ℝ)/m/R)*(24*(W.card:ℝ)) = _ by ring))
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ U/(m:ℝ)/R)]
  exact mul_le_mul_of_nonneg_left (MinorLongStrip.bound R hR W τ ε b c G hτ hε) (by positivity)

end FiveCycle.MinorCompareLong
end

/- Upstream section MinorRowSum. -/
section
open scoped BigOperators

namespace FiveCycle.MinorRowSum

open MinorScaledRows (rows rows_sum denoms)

theorem bound {V U R : ℕ} (hV : 0 < V) (hU : 0 < U) (hR : 0 < R) (h : R*V ≤ U)
    {C : ℝ} (hC : 0 ≤ C) (f g : ℕ × ℕ → ℝ)
    (hfg : ∀ x ∈ rows V 1, |f x-(U:ℝ)*V*g x| ≤ 4+C*((U:ℝ)/x.1/R)) :
    |(∑ x ∈ rows V 1, f x) - (U:ℝ)*V*(∑ x ∈ rows V 1, g x)| ≤
      (U:ℝ)*V*((8+C)/R) := by
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hnorm : (V:ℝ) ≤ (U:ℝ)/R := (le_div_iff₀ hR').mpr (by
    rw [mul_comm (V:ℝ)]
    exact_mod_cast h)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ rows V 1, |f x-(U:ℝ)*V*g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ rows V 1, (4+C*((U:ℝ)/x.1/R)) := Finset.sum_le_sum hfg
    _ = ∑ s ∈ Finset.Ioc V (2*V), ∑ _ ∈ Finset.Ico 1 s, (4+C*((U:ℝ)/s/R)) := by
      rw [rows_sum]
      simp only [denoms, Nat.div_one]
    _ ≤ ∑ _ ∈ Finset.Ioc V (2*V), (8*(V:ℝ)+C*((U:ℝ)/R)) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hVs, hsV⟩ := Finset.mem_Ioc.mp hs
      have hs' : 0 < (s:ℝ) := by exact_mod_cast hV.trans hVs
      have hsV' : (s:ℝ) ≤ 2*(V:ℝ) := by exact_mod_cast hsV
      have hcost : 0 ≤ 4+C*((U:ℝ)/s/R) := add_nonneg (by norm_num) (mul_nonneg hC (div_nonneg (div_nonneg hU'.le hs'.le) hR'.le))
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      calc
        _ ≤ (s:ℝ)*(4+C*((U:ℝ)/s/R)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le s 1) hcost
        _ = (s:ℝ)*4+C*(((U:ℝ)/s)*s/R) := by ring
        _ = 4*(s:ℝ)+C*((U:ℝ)/R) := by rw [div_mul_cancel₀ _ hs'.ne', mul_comm (s:ℝ) 4]
        _ ≤ _ := by linarith only [hsV']
    _ = (V:ℝ)*(8*(V:ℝ)+C*((U:ℝ)/R)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*V-V = V by omega]
    _ ≤ (V:ℝ)*(8*((U:ℝ)/R)+C*((U:ℝ)/R)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnorm]) (Nat.cast_nonneg V)
    _ = _ := by ring

end FiveCycle.MinorRowSum
end

/- Upstream section MinorHitBound. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorHitBound

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorAngleTest
open FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorPower
open FiveCycle.MinorSpatialScore FiveCycle.MinorAxis FiveCycle.MinorRes FiveCycle.MinorLine

open FiveCycle.MinorRoot FiveCycle.MinorRealEvent FiveCycle.MinorVisitedPrimes
open FiveCycle.MinorScaledRows FiveCycle.MinorDiscrepancy FiveCycle.MinorRepresentative
open FiveCycle.MinorSlices FiveCycle.MinorCenter FiveCycle.MinorLongStrip

open FiveCycle.MinorPhysical FiveCycle.MinorZoneMask FiveCycle.MinorLongGrid
open FiveCycle.MinorPrimitiveRows FiveCycle.MinorRowMean

variable {d : Data} {x : ℕ × ℕ} {W : Finset (Site d)} {f : ℕ → Vec}

set_option maxHeartbeats 850000 in
theorem progression (hx : x ∈ rows d.V 1) (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) (hc : x.1.Coprime x.2)
    (ha : MinorShift.allowed (support W) f x.1 x.2) :
    |hits d W f x - (U d:ℝ)/(x.1*modN (support W):ℕ)*
      sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1)| ≤
      4+(2+24*(W.card:ℝ))*((U d:ℝ)/(x.1*modN (support W):ℕ)/res d) := by
  let D := MinorAllowedProgression.H (support W) f x.1 x.2
  have ht (p) (h : p ∈ support W) := MinorVisitedPrimes.prime d.hf h
  have hm := Nat.mul_pos (Nat.zero_lt_of_lt (at_row hx).1) (MinorRowLaw.pos ht)
  have h := MinorCompareLong.bound (limits d).1 hm (pos d) D
    (MinorAllowedProgression.allowed ht hf hc ha)
    W (MinorPhysical.slope d x) (offset d x) (lo d) (hi d) (gate d x)
    (fun _ _ h => slope_bound hx h.1) (fun _ h => offset_bound hx (hw h))

  have eq : hits d W f x = (((Finset.Icc (U d) (16*U d)).filter (fun i => D i ∧
      mask W (MinorPhysical.slope d x) (offset d x) (lo d) (hi d) (gate d x) ((i:ℝ)/U d))).card:ℝ) := by
    unfold hits
    apply congrArg Nat.cast
    apply congrArg Finset.card
    refine Finset.filter_congr fun i hi => and_congr_right fun hh => ?_
    exact (shifted hx (is_root hx hi hh).1 hc hw).symm
  have eq' : sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) =
      1/(res d:ℝ) * (((Finset.Ico (res d) (16*res d)).filter (fun i =>
        mask W (MinorPhysical.slope d x) (fun _ => 0) (lo d) (hi d) (gate d x)
          (mid (res d) i))).card:ℝ) := by
    rw [sliced,average,← Finset.sum_boole]
    refine congrArg (fun v : ℝ => 1/(res d:ℝ)*v) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [unshifted,bit]
  rw [eq,eq',← mul_assoc, mul_one_div]
  exact h

set_option maxHeartbeats 850000 in
theorem per_row (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) (x : ℕ × ℕ) (hx : x ∈ rows d.V 1) :
    |hits d W f x - (U d:ℝ)*d.V*(if x.1.Coprime x.2 then
      term d.V 1 (row (support W) f) (sliced d W) x else 0)| ≤
      4+(2+24*(W.card:ℝ))*((U d:ℝ)/x.1/res d) := by
  have ht (p) (h : p ∈ support W) := MinorVisitedPrimes.prime d.hf h
  have zero (h : ∀ i, ¬ MinorAllowedProgression.H (support W) f x.1 x.2 i) :
      hits d W f x = 0 := by simp [hits,h]
  by_cases hc : x.1.Coprime x.2
  · rw [if_pos hc]
    by_cases ha : MinorShift.allowed (support W) f x.1 x.2
    · have hs := Nat.zero_lt_of_lt (at_row hx).1
      have hv := (limits d).2
      have hp := MinorRowLaw.pos ht
      have he : (U d:ℝ)*d.V*term d.V 1 (row (support W) f) (sliced d W) x =
          (U d:ℝ)/(x.1*modN (support W):ℕ)*sliced d W ((x.1:ℝ)/d.V) ((x.2:ℝ)/x.1) := by
        rw [term,row,if_pos ha,Nat.cast_one,one_mul,Nat.cast_mul]
        field_simp
      rw [he]
      refine (progression hx hw hf hc ha).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.le_mul_of_pos_right x.1 hp)
    rw [zero (MinorAllowedProgression.not_allowed ht hf ha),term,row,if_neg ha,
      mul_zero,zero_mul,mul_zero,sub_zero,abs_zero]
    positivity
  · rw [zero (fun i h => hc ((MinorBezout.coprime_iff _ _).mpr
        ⟨i,h.choose,h.choose_spec.1⟩)),if_neg hc,mul_zero,sub_zero,abs_zero]
    positivity

set_option maxHeartbeats 850000 in
theorem upper (hw : W ⊆ base d.I d.P (width d.b+1) (Z d))
    (hf : ∀ p ∈ support W, primitive (f p)) :
    |(count d W f:ℝ) - (U d:ℝ)*d.V*prim d.V (row (support W) f) (sliced d W)| ≤
      (U d:ℝ)*d.V*((8+(2+24*(W.card:ℝ)))/res d) := by
  rw [grouped,prim]
  exact MinorRowSum.bound (limits d).2 (limits d).1 (pos d) (MinorRes.long d)
    (by positivity) _ _ (per_row hw hf)

end FiveCycle.MinorHitBound
end

/- Upstream section MinorAccuracy. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAccuracy

open FiveCycle.MinorCase FiveCycle.MinorTemplate FiveCycle.MinorMidpoint FiveCycle.MinorAngleTest
open FiveCycle.MinorTarget FiveCycle.MinorArray FiveCycle.MinorFrame FiveCycle.MinorPower
open FiveCycle.MinorSpatialScore FiveCycle.MinorAxis FiveCycle.MinorRes FiveCycle.MinorLine

open FiveCycle.MinorRoot FiveCycle.MinorRealEvent FiveCycle.MinorVisitedPrimes
open FiveCycle.MinorScaledRows FiveCycle.MinorDiscrepancy FiveCycle.MinorRepresentative
open FiveCycle.MinorSlices FiveCycle.MinorCenter FiveCycle.MinorLongStrip

open FiveCycle.MinorPhysical FiveCycle.MinorZoneMask FiveCycle.MinorLongGrid
open FiveCycle.MinorPrimitiveRows FiveCycle.MinorRowMean

open FiveCycle.MinorLowerSum FiveCycle.MinorFrequency FiveCycle.MinorAgreement

set_option maxHeartbeats 850000 in
theorem price (d : Data) {m : ℕ} (hm : m ≤ 2*n d.b) :
    (8+(2+24*(m:ℝ)))/res d + (2*err d+1/(res d:ℝ)*60) ≤ cost d := by
  have hK : 1 ≤ K d := Nat.one_le_iff_ne_zero.mpr (by unfold K; positivity)
  have hN : n d.b ≤ K d := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : 2048*K d ≤ 2^(5*n d.b+21) := by
    change 2^11 * 2^(4*n d.b+5) ≤ (2:ℕ)^_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (8+(2+24*(m:ℝ))) + (2*(270*((K d:ℝ)+1))+60) ≤ (2:ℝ)^(5*n d.b+21) := by
    exact_mod_cast (show (8+(2+24*m)) + (2*(270*(K d+1))+60) ≤ 2^(5*n d.b+21) by omega)
  unfold cost
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h2
    (Nat.cast_nonneg (res d))).trans_eq ?_)
  · unfold err
    ring
  · rw [res,Nat.cast_pow,Nat.cast_ofNat]

set_option maxHeartbeats 850000 in
theorem estimate (d : Data) : Estimate d (kappa d.V) := by
  intro W hw hc hp f hf
  have hu := MinorHitBound.upper hw hf
  have hl := MinorLowerSum.estimate d W hw hc hp f hf
  rw [mul_assoc ((U d:ℝ)*d.V)]
  refine (abs_sub_le _ ((U d:ℝ)*d.V*prim d.V (row (support W) f) (sliced d W)) _).trans ?_
  rw [← mul_sub ((U d:ℝ)*d.V),abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ U d*(d.V:ℝ))]
  refine (add_le_add hu (mul_le_mul_of_nonneg_left hl (by positivity))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (price d hc) (by positivity)

set_option maxHeartbeats 850000 in
theorem accuracy (d : Data) : MinorModel.Accuracy d :=
  ⟨kappa d.V,(kappa_bounds d.V).1,(kappa_bounds d.V).2,
    MinorDiscrepancy.accuracy (estimate d)⟩

end FiveCycle.MinorAccuracy
end

/- Upstream section MinorOrbit. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorOrbit

open FiveCycle.MinorWord FiveCycle.MinorIdealSum FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β Ω : Type}

set_option maxHeartbeats 850000 in
structure Network (α β Ω : Type) where
  X : Finset α
  R : Finset β
  s : β → α
  t : β → α
  k : β → ℂ
  finish : α → Prop
  live : α → Ω → Prop

variable (A : Network α β Ω)
set_option maxHeartbeats 850000 in
noncomputable def selected (w : Ω) := A.X.filter (fun x => A.live x w)
set_option maxHeartbeats 850000 in
noncomputable def arrows := usable A.X A.R A.s A.t
set_option maxHeartbeats 850000 in
noncomputable def vec (j : ℕ) (x : α) (w : Ω) : ℂ :=
  if A.live x w then ((act (selected A w) (kernel A.R A.s A.t A.k))^[j]
    (startVec A.finish)) x else 0

set_option maxHeartbeats 850000 in
theorem accept (w : Ω) {x : α} : x ∈ selected A w ↔ x ∈ A.X ∧ A.live x w :=
  Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem inactive {x : α} {w : Ω} (h : ¬A.live x w) (j : ℕ) : vec A j x w = 0 :=
  if_neg h

set_option maxHeartbeats 850000 in
theorem first (x : α) (w : Ω) :
    vec A 0 x w = if A.live x w then startVec A.finish x else 0 := rfl

set_option maxHeartbeats 850000 in
private theorem mem {E : Finset α} {e : β} :
    e ∈ usable E A.R A.s A.t ↔ e ∈ A.R ∧ A.s e ∈ E ∧ A.t e ∈ E := Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem step (j : ℕ) {x : α} (hx : x ∈ A.X) (w : Ω) :
    vec A (j+1) x w = if A.live x w then
      ∑ e ∈ arrows A, if A.s e = x then A.k e * vec A j (A.t e) w else 0
      else 0 := by
  by_cases hp : A.live x w
  · have hs := (accept A w).mpr ⟨hx,hp⟩
    rw [vec,if_pos hp,if_pos hp,Function.iterate_succ_apply',MinorWord.row _ _ hs]
    have sub : usable (selected A w) A.R A.s A.t ⊆ arrows A := by
      intro e he
      obtain ⟨hr,ha,hb⟩ := (mem A).mp he
      exact (mem A).mpr ⟨hr,((accept A w).mp ha).1,((accept A w).mp hb).1⟩
    refine Eq.trans ?_ (Finset.sum_subset sub ?_)
    · refine Finset.sum_congr rfl fun e he => ?_
      have h := ((accept A w).mp ((mem A).mp he).2.2).2
      rw [vec,if_pos h]
    · intro e he hn
      obtain ⟨hr,_,hb⟩ := (mem A).mp he
      by_cases h : A.s e = x
      · have hh : ¬A.live (A.t e) w := fun hl => hn ((mem A).mpr
          ⟨hr,h.symm ▸ hs,(accept A w).mpr ⟨hb,hl⟩⟩)
        rw [if_pos h,inactive A hh,mul_zero]
      · rw [if_neg h]
  rw [inactive A hp,if_neg hp]

variable [Fintype Ω]
set_option maxHeartbeats 850000 in
noncomputable def sqNorm (f : Ω → ℂ) : ℝ := ∑ w, ‖f w‖^2
set_option maxHeartbeats 850000 in
noncomputable def size (f : α → Ω → ℂ) : ℝ := ∑ x ∈ A.X, sqNorm (f x)
set_option maxHeartbeats 850000 in
noncomputable def pair (f g : Ω → ℂ) : ℂ := ∑ w, conj (f w) * g w
set_option maxHeartbeats 850000 in
noncomputable def bilinear (f g : α → Ω → ℂ) : ℂ :=
  ∑ e ∈ arrows A, A.k e * pair (f (A.s e)) (g (A.t e))

set_option maxHeartbeats 850000 in
theorem norm (j : ℕ) (v : ℝ) :
    (∑ w, power (selected A w) A.R A.s A.t A.finish A.k v j) =
      v * size A (vec A j) := by
  simp only [power,energy,size,sqNorm,← Finset.mul_sum]
  rw [Finset.sum_comm (s:=A.X)]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold selected
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by
    by_cases h : A.live x w <;> simp [vec,selected,h]

set_option maxHeartbeats 850000 in
theorem identity (j : ℕ) :
    bilinear A (vec A (j+1)) (vec A j) = (size A (vec A (j+1)):ℂ) := by
  let F := vec A (j+1)
  let G := vec A j
  let rowF (x : α) (w : Ω) :=
    ∑ e ∈ arrows A, if A.s e = x then A.k e * G (A.t e) w else 0
  have h (x) (hx : x ∈ A.X) (w : Ω) :
      (‖F x w‖:ℂ)^2 = conj (F x w)*rowF x w := by
    rw [← Complex.conj_mul']
    by_cases hl : A.live x w
    · have he : F x w = rowF x w := (step A j hx w).trans (if_pos hl)
      rw [he]
    · rw [show F x w = 0 from inactive A hl _,map_zero,zero_mul,zero_mul]
  have hi : (size A F:ℂ) = ∑ x ∈ A.X, ∑ w, conj (F x w)*rowF x w := by
    simp only [size,sqNorm,Complex.ofReal_sum,Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun w _ => h x hx w
  rw [hi]
  simp only [bilinear,pair,rowF,Finset.mul_sum]
  rw [Finset.sum_comm (s:=A.X)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm (s:=A.X)]
  refine Finset.sum_congr rfl fun e he => ?_
  have ha := ((mem A).mp he).2.1
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,if_pos ha,F,G]
  ring

end FiveCycle.MinorOrbit
end

/- Upstream section MinorDecay. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorDecay

open FiveCycle.MinorOrbit
variable {α β Ω : Type} [Fintype Ω] (A : Network α β Ω)
variable {b q : ℕ}

set_option maxHeartbeats 850000 in
theorem nonneg (f : α → Ω → ℂ) : 0 ≤ size A f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 850000 in
def Split (b : ℕ) (f g : α → Ω → ℂ) := ∃ u v : ℂ,
    bilinear A f g = u+v ∧
    ‖u‖^2*(b:ℝ)^56 ≤ size A f * size A g ∧
    ‖v‖^2*(b:ℝ)^56 ≤ size A f * size A g

set_option maxHeartbeats 850000 in
theorem combine {f g : α → Ω → ℂ} (hb : 2 ≤ b) (h : Split A b f g) :
    ‖bilinear A f g‖^2*(b:ℝ)^52 ≤ size A f * size A g := by
  obtain ⟨u,v,e,hu,hv⟩ := h
  have hs : ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
    nlinarith only [sq_nonneg (‖u‖-‖v‖)]
  have hh : 4*(b:ℝ)^52 ≤ (b:ℝ)^56 := by
    rw [show 56 = 4+52 by decide,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (le_trans (by decide : 4 ≤ 2^4) (Nat.pow_le_pow_left hb _))
  rw [e]
  have he := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖u+v‖)
  have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ (b:ℝ)^56 by positivity)
  linarith only [he,ht,hu,hv]

set_option maxHeartbeats 850000 in
theorem one (hb : 2 ≤ b) {j : ℕ} (h : Split A b (vec A (j+1)) (vec A j)) :
    size A (vec A (j+1)) * (b:ℝ)^52 ≤ size A (vec A j) := by
  have he := combine A hb h
  rw [identity,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg A _),sq,mul_assoc] at he
  rcases (nonneg A (vec A (j+1))).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact nonneg A _
  exact le_of_mul_le_mul_left he hz

set_option maxHeartbeats 850000 in
theorem iterate (hb : 2 ≤ b)
    (h : ∀ j < q, Split A b (vec A (j+1)) (vec A j)) :
    size A (vec A q) * (b:ℝ)^(52*q) ≤ size A (vec A 0) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,pow_add,mul_comm ((b:ℝ)^(52*q)),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (one A hb (h q (by omega))) (by positivity)).trans
      (ih fun j hj => h j (by omega))

end FiveCycle.MinorDecay
end

/- Upstream section MinorNetwork. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorNetwork

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit

set_option maxHeartbeats 850000 in
abbrev Edge (d : Data) := Arrow d.I d.P (width d.b)
set_option maxHeartbeats 850000 in
noncomputable def graph (d : Data) (t : Point) : Network (Site d) (Edge d) (Choice d) :=
  ⟨space d t,edges d,source d.r,target d.r,factor d.b (2^d.y) d.i,finish,observed⟩
set_option maxHeartbeats 850000 in
noncomputable def wt (d : Data) := MinorFactor.mass d.I d.P (width d.b+1)

set_option maxHeartbeats 850000 in
def Step (d : Data) :=
  ∀ t ∈ grid (res d), ∀ j < l d+1, MinorDecay.Split (graph d t) d.b
    (vec (graph d t) (j+1)) (vec (graph d t) j)

set_option maxHeartbeats 850000 in
theorem output_eq (d : Data) (t : Point) :
    (∑ w ∈ omegaSet d, output d (t,w)) =
      wt d * MinorOrbit.size (graph d t) (vec (graph d t) (l d+1)) :=
  MinorOrbit.norm (graph d t) (l d+1) (wt d)

set_option maxHeartbeats 850000 in
theorem initial_eq (d : Data) (t : Point) :
    wt d * MinorOrbit.size (graph d t) (vec (graph d t) 0) ≤ ((omegaSet d).card:ℝ) := by
  rw [← MinorOrbit.norm]
  exact MinorInitial.bound d t

set_option maxHeartbeats 850000 in
theorem energy {d : Data} (h : Step d) : Energy d := by
  intro t ht
  have hb : 2 ≤ d.b := le_trans (by decide) d.hb
  have he := MinorDecay.iterate (graph d t) hb (h t ht)
  have hw : 0 ≤ wt d := by
    have hh := (MinorVertex.one_le d.hf)
    have hpos := zero_lt_one.trans_le hh
    unfold wt MinorFactor.mass
    positivity
  rw [output_eq,(len d).2,← mul_assoc 26 2,mul_assoc (wt d)]
  exact (mul_le_mul_of_nonneg_left he hw).trans (initial_eq d t)

end FiveCycle.MinorNetwork
end

/- Upstream section MinorSwapMean. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSwapMean

open scoped ComplexConjugate
open FiveCycle.MinorOrbit

set_option maxHeartbeats 850000 in
abbrev World (P : Finset ℕ) := (p : ↥P) → Fin (p.val+1)
variable {P : Finset ℕ}

set_option maxHeartbeats 850000 in
private theorem nz (P : Finset ℕ) : (Fintype.card (World P):ℂ) ≠ 0 := by
  haveI : Nonempty (World P) := ⟨fun _ => 0⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

set_option maxHeartbeats 850000 in
def splice (S : Finset ℕ) (w v : World P) : World P :=
  fun p => if p.val ∈ S then v p else w p

set_option maxHeartbeats 850000 in
theorem twice (S : Finset ℕ) (w v : World P) :
    splice S (splice S w v) (splice S v w) = w := by
  funext p
  by_cases hp : p.val ∈ S <;> simp [splice,hp]

set_option maxHeartbeats 850000 in
def flip (P S : Finset ℕ) : World P × World P ≃ World P × World P :=
  let f (x : World P × World P) := (splice S x.1 x.2,splice S x.2 x.1)
  have h : Function.Involutive f := fun _ => Prod.ext (twice _ _ _) (twice _ _ _)
  ⟨f,f,h,h⟩

set_option maxHeartbeats 850000 in
theorem exchange (S : Finset ℕ) (f : World P → World P → ℂ) :
    (∑ w, ∑ v, f (splice S w v) w) = ∑ w, ∑ v, f w (splice S w v) := by
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (flip P S) _ _ fun x => by simp only [flip,Equiv.coe_fn_mk,twice]

set_option maxHeartbeats 850000 in
theorem preserve (S : Finset ℕ) (f : World P → ℂ) :
    (∑ w, ∑ v, f (splice S w v)) = (∑ w, f w)*(Fintype.card (World P):ℂ) := by
  rw [exchange S (fun w _ => f w)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm]

set_option maxHeartbeats 850000 in
noncomputable def ave (S : Finset ℕ) (f : World P → ℂ) (w : World P) :=
  (∑ v, f (splice S w v))/(Fintype.card (World P):ℂ)

set_option maxHeartbeats 850000 in
theorem compose (S T : Finset ℕ) (f : World P → ℂ) :
    ave S (ave T f) = ave (S ∪ T) f := by
  have h (w u v : World P) : splice T (splice S w u) v = splice (S ∪ T) w (splice T u v) := by
    funext p
    by_cases ht : p.val ∈ T <;> by_cases hs : p.val ∈ S <;> simp [splice,ht,hs]
  funext w
  unfold ave
  simp only [h,← Finset.sum_div]
  rw [preserve T (fun u => f (splice (S ∪ T) w u)),mul_div_cancel_right₀ _ (nz P)]

set_option maxHeartbeats 850000 in
theorem self (S : Finset ℕ) (f g : World P → ℂ) :
    pair (ave S f) g = pair f (ave S g) := by
  simp only [pair,ave,map_div₀,map_sum,map_natCast,div_mul_eq_mul_div,
    mul_div_assoc',Finset.sum_mul,Finset.mul_sum,← Finset.sum_div]
  rw [exchange S (fun w u => conj (f w)*g u)]

set_option maxHeartbeats 850000 in
theorem swap (S T : Finset ℕ) (f g : World P → ℂ) :
    pair (ave S f) (ave T g) = pair (ave T f) (ave S g) := by
  rw [self,self,compose,compose,Finset.union_comm]

set_option maxHeartbeats 850000 in
theorem empty (f : World P → ℂ) : ave ∅ f = f := by
  funext w
  have he (v : World P) : splice ∅ w v = w := by funext p; simp [splice]
  simp only [ave,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (nz P)

set_option maxHeartbeats 850000 in
theorem constant (S : Finset ℕ) (c : ℂ) : ave (P:=P) S (fun _ => c) = fun _ => c := by
  funext w
  simp only [ave,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (nz P)

set_option maxHeartbeats 850000 in
theorem sub (S : Finset ℕ) (f g : World P → ℂ) : ave S (f-g) = ave S f - ave S g := by
  funext w
  simp only [ave,Pi.sub_apply,Finset.sum_sub_distrib,sub_div]

set_option maxHeartbeats 850000 in
theorem mul (S : Finset ℕ) (c : ℂ) (f : World P → ℂ) :
    ave S (fun w => c*f w) = fun w => c*ave S f w := by
  funext w
  simp only [ave,← Finset.mul_sum,mul_div_assoc]

set_option maxHeartbeats 850000 in
theorem sum {ι : Type} (S : Finset ℕ) (I : Finset ι) (f : ι → World P → ℂ) :
    ave S (∑ i ∈ I, f i) = ∑ i ∈ I, ave S (f i) := by
  funext w
  simp only [ave,Finset.sum_apply,← Finset.sum_div]
  rw [Finset.sum_comm]

end FiveCycle.MinorSwapMean
end

/- Upstream section MinorDifference. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorDifference

open scoped ComplexConjugate
open FiveCycle.MinorOrbit FiveCycle.MinorSwapMean
variable {P : Finset ℕ}

set_option maxHeartbeats 850000 in
noncomputable def Q (p : ℕ) (f : World P → ℂ) := f - ave {p} f

set_option maxHeartbeats 850000 in
theorem commute (p q : ℕ) (f : World P → ℂ) : Q p (Q q f) = Q q (Q p f) := by
  rw [Q,Q,Q,Q,MinorSwapMean.sub,MinorSwapMean.sub,compose,compose,Finset.union_comm]
  abel

set_option maxHeartbeats 850000 in
theorem adjoint (p : ℕ) (f g : World P → ℂ) : pair (Q p f) g = pair f (Q p g) := by
  have he := MinorSwapMean.self {p} f g
  simp only [pair,Q,Pi.sub_apply,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib] at he ⊢
  rw [he]

set_option maxHeartbeats 850000 in
theorem projection (p : ℕ) (f : World P → ℂ) : Q p (Q p f) = Q p f := by
  rw [Q,Q,MinorSwapMean.sub,compose,Finset.union_idempotent,sub_self,sub_zero]

set_option maxHeartbeats 850000 in
theorem pair_self (f : World P → ℂ) : pair f f = (sqNorm f:ℂ) := by
  simp only [pair,sqNorm,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']

set_option maxHeartbeats 850000 in
theorem pair_sum (S : Finset ℕ) (f : World P → ℂ) (g : ℕ → World P → ℂ) :
    pair f (∑ p ∈ S, g p) = ∑ p ∈ S, pair f (g p) := by
  simp only [pair,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
theorem sum_pair (S : Finset ℕ) (f : ℕ → World P → ℂ) (g : World P → ℂ) :
    pair (∑ p ∈ S, f p) g = ∑ p ∈ S, pair (f p) g := by
  simp only [pair,Finset.sum_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
theorem squared (f : World P → ℂ) : 0 ≤ sqNorm f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 850000 in
theorem cs (f g : World P → ℂ) : ‖pair f g‖^2 ≤ sqNorm f * sqNorm g := by
  simpa only [MinorAction.form,MinorAction.energy,Complex.ofReal_one,one_mul,pair,sqNorm] using
    MinorAction.cs (show (0:ℝ) ≤ 1 from zero_le_one) Finset.univ f g

set_option maxHeartbeats 850000 in
theorem diagonal (p : ℕ) (f : World P → ℂ) : pair f (Q p f) = (sqNorm (Q p f):ℂ) := by
  rw [← pair_self,adjoint,projection]

set_option maxHeartbeats 850000 in
theorem cross (p q : ℕ) (f : World P → ℂ) :
    pair (Q p f) (Q q f) = (sqNorm (Q q (Q p f)):ℂ) := by
  rw [← diagonal,adjoint,adjoint,commute q p,projection]

end FiveCycle.MinorDifference
end

/- Upstream section MinorInfluence. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorInfluence

open scoped ComplexConjugate
open FiveCycle.MinorOrbit FiveCycle.MinorSwapMean
variable {P : Finset ℕ}

open FiveCycle.MinorDifference

set_option maxHeartbeats 850000 in
def Degree : ℕ → Finset ℕ → (World P → ℂ) → Prop
  | 0, S, f => ∀ p ∈ S, Q p f = 0
  | D+1, S, f => ∀ p ∈ S, Degree D (S.erase p) (Q p f)

set_option maxHeartbeats 850000 in
noncomputable def total (S : Finset ℕ) (f : World P → ℂ) := ∑ p ∈ S, Q p f
set_option maxHeartbeats 850000 in
noncomputable def cost (S : Finset ℕ) (f : World P → ℂ) := ∑ p ∈ S, sqNorm (Q p f)

set_option maxHeartbeats 850000 in
theorem first (S : Finset ℕ) (f : World P → ℂ) :
    pair f (total S f) = (cost S f:ℂ) := by
  simp only [total,cost,pair_sum,MinorDifference.diagonal,Complex.ofReal_sum]

set_option maxHeartbeats 850000 in
theorem second (S : Finset ℕ) (f : World P → ℂ) :
    sqNorm (total S f) = cost S f + ∑ p ∈ S, cost (S.erase p) (Q p f) := by
  apply Complex.ofReal_injective
  rw [← pair_self,total,sum_pair,Complex.ofReal_add,cost,Complex.ofReal_sum,
    Complex.ofReal_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [pair_sum,← Finset.add_sum_erase _ _ hp]
  simp only [cross,projection,cost,Complex.ofReal_sum]

set_option maxHeartbeats 850000 in
theorem bound {D : ℕ} {S : Finset ℕ} {f : World P → ℂ} (h : Degree D S f) :
    cost S f ≤ (D:ℝ)*sqNorm f := by
  induction D generalizing S f with
  | zero =>
    rw [Nat.cast_zero,zero_mul,cost]
    apply le_of_eq
    exact Finset.sum_eq_zero fun p hp => by simp [h p hp,sqNorm]
  | succ D ih =>
    have hn : sqNorm (total S f) ≤ (D+1:ℕ)* (cost S f:ℝ) := by
      rw [second,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((D:ℝ)*_)]
      refine add_le_add le_rfl ?_
      rw [cost,Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => ih (h p hp)
    have hp : 0 ≤ cost S f := Finset.sum_nonneg fun _ _ => squared _
    rcases hp.eq_or_lt with hz | hz
    · rw [← hz]
      exact mul_nonneg (by positivity) (squared _)
    have hc := (MinorDifference.cs f (total S f)).trans (mul_le_mul_of_nonneg_left hn (squared f))
    rw [first,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,sq,← mul_assoc,
      mul_comm (sqNorm f)] at hc
    exact le_of_mul_le_mul_right hc hz

end FiveCycle.MinorInfluence
end
