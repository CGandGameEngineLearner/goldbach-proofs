import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorContract
import Conjectures.Erdos.P89.DegreeBound

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include the degree bound through the common real grid.
-/

noncomputable section
open Finset
open scoped Classical

section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.bi_grid (c : Chart a I z M e G q T S) (h : BiRegime P q C)
    (ha : Family P q a S G) (hn : 7*P.card ≤ 8*S.card)
    (hs : Supply S G (expense q P) v) (hv : Limit P q (v + 2*toll P)) :
    ∃ E A, TerminalGrid P S E G A z q T (v+2*toll P) := by
  let d := (Axes.realAxes κ).data S (dilate z T) (dilate z T)
  let m := ⌈exp (level q (3/2))⌉₊
  let b := gridCount κ m
  have hb : Cap b (level q 3) := (c.size.real_count h.toLarge
    (show (1:ℝ) ≤ 3/2 by norm_num)).mono (h.level_mono (by norm_num))
  have he : Cap (d.rows.card:ℝ) (level q 9004) := c.count h.toLarge
  have hk : b*d.rows.card*growth q ≤ middle q ^ 2 := by
    unfold middle growth
    rw [← Real.exp_nat_mul]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    have h₁ : level q 9004 * 100 ≤ exp (8*q) := by
      unfold level;((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
    linarith [h.level_mono (show (3:ℝ) ≤ 9004 by norm_num),
      h.level_mono (show (5:ℝ) ≤ 9004 by norm_num),level_pos q 3]
  have hm : 2*distortion q+4 ≤ m := h.distortion.trans (Nat.le_ceil _)
  have h₀ (g) (hg : G g) := hk.trans (ha.mid g hg).2.1
  have hr (p) (_hp : p ∈ all S) (hg : G (ofPair p)) :
      d.Ready P b (growth q) (ofPair p) :=
    ⟨(c.acts ha.sub hg).valence (m:=m) (Axes.realAxes κ) (by linarith only [hm]),h₀ _ hg⟩
  have hq : d.Qualified P b (growth q) (regularSet S G) := by
    refine Axes.grid_qualified (S:=regularSet S G) (z:=dilate z T) (w:=dilate z T)
      (filter_subset _ _) (fun g => (M g).toAddMonoidHom)
      (fun p hp => ⟨c.acts ha.sub (mem_filter.mp hp).2.1,
        c.opposite ha.sub (mem_filter.mp hp).1 (mem_filter.mp hp).2.1⟩)
      (Axes.realAxes κ) hm ?_
    intro p hp g hg
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
    rcases mem_insert.mp hg with rfl|ht
    · exact h₀ _ h₁
    rw [mem_singleton.mp ht]
    exact h₀ _ h₂
  have hv' : Limit P q v :=
    le_trans (le_add_of_nonneg_right (show 0 ≤ 2*toll P by unfold toll;positivity)) hv
  obtain ⟨E,he',hl,hu,H,hh,hf⟩ := hs.bi_uniform (d:=d) h ha.sub hv' hb (gridCount_one _ _) hq
    (by change 3*P.card ≤ 4*S.card;omega) hr
  let A := ((all E).image ofPair).filter H
  have hg (g) (hg : g ∈ A) := hh _ (mem_filter.mp hg).2
  refine ⟨E,A,he',hl,h.shrink he' hn hl,hu,fun g t => (hg _ t).1,
    fun g t => (hg _ t).2.1,fun g t => (hg _ t).2.2,?_,hv⟩
  obtain ⟨F,hF,hR⟩ := hf
  refine ⟨F,hF,fun R hR' hh' => hR _ hR' (fun p hp h₁ => hh' p hp ?_)⟩
  exact mem_filter.mpr ⟨mem_image_of_mem _ (comparisons_mono sdiff_subset _ (hR' hp)),h₁⟩

end Erdos89.Scale
end

section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem TerminalGrid.bi_projected (d : TerminalGrid P S E G A z q T v)
    (h : BiRegime P q C) (ha : Family P q a S G)
    (hd : Size q ι) (he : Detect a univ q S G)
    (hf : f ∈ rows I) (hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b))
    (ho : occupied E (along a f) ≤ exp (level q 156)) :
    osc a S f ≤ exp (level q 163) := by
  have hx (b) (hb : b ∈ words a A f I.card) :
      Cap (occupied E (along a b)) (level q 158) := by
    refine ⟨Nat.cast_nonneg _,(d.occupied_word h.toLarge ha.sub hw le_rfl hb).trans ?_⟩
    have ht : Cap (occupied E (along a f)) (level q 156) := ⟨Nat.cast_nonneg _,ho⟩
    have hp := hd.power h.toLarge I 6
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (6:ℝ)+1 ≤ 156 by norm_num),
      h.step (show (156:ℝ)+1 ≤ 158 by norm_num),level_pos q 156]
  obtain ⟨B,F,hc,ht⟩ := terminal_tracks h.toLarge hd hf hx
  have ha' := ha.mono d.sub d.good
  have hm := (hd.tracking_cost h.toLarge I).trans (exp_le_exp.mpr
    (h.level_mono (show (10:ℝ) ≤ 160 by norm_num)))
  obtain ⟨U,hu,hU,hf'⟩ := ha'.bi_terminal_propagate h hd d.many d.supply d.limit hc
    (fun _ hg => hg) (by positivity) hm
  have hb := hU.trans (hd.crop_cost h.toLarge I)
  have hp : P.card ≤ 2*U.card := by
    have ht : 4*exp (-4*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
    have hh : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast d.many
    have hu' : (P.card:ℝ) ≤ 2*U.card := by
      linarith [loss_card hu,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hu'
  have hv := he _ (hu.trans d.sub) (h.probe_half hp) _ (rows_mono (subset_univ _) hf)
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left ((hf' f hf ht).trans (hd.terminal_cost h.toLarge I))
    (show 0 ≤ detection q from (exp_pos _).le)).trans
  unfold detection
  rw [← exp_add,exp_le_exp]
  linarith [h.level_mono (show (14:ℝ) ≤ 162 by norm_num),
    h.step (show (162:ℝ)+1 ≤ 163 by norm_num),level_pos q 162]

end Erdos89.Scale
end

section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.bi_wide (c : Chart a I z M e G q T S)
    (d : TerminalGrid P S E G A z q T v) (h : BiRegime P q C)
    (ha : Family P q a S G) (hd : Size q ι) (he : Detect a univ q S G) :
    Digits.Wide (E.image (stamps z T)) (corner κ) (exp (level q 155))
      (2 * exp (T-level q 200)) := by
  intro l hl F hF
  by_contra! hn
  let p := fun x w => |l (corner κ (stamps z T x)) - w| ≤ 2 * exp (T-level q 200)
  have hp (x) (hx : x ∈ E) : ∃ i ∈ F, p x i := hn _ (mem_image_of_mem _ hx)
  obtain ⟨f,hf,ht⟩ := c.complete (exp (level q 190) • l.toLinearMap)
  have hu (x) : ‖readRow e f x‖ = exp (level q 190) * |l x| := by
    rw [ht,Complex.norm_real,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    rfl
  have hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b) := by
    intro b hb
    apply c.accurate h.toLarge hd d.good hf _ hb
    intro x
    rw [hu,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((l.le_opNorm _).trans_eq (by rw [hl,one_mul])) (exp_pos _).le
  have ho : occupied E (along a f) ≤ exp (level q 156) := by
    apply (occupied_intervals (along a f) hp ?_).trans
    · apply (mul_le_mul_of_nonneg_right hF (by norm_num : (0:ℝ) ≤ 121)).trans
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      linarith [h.level_ge (show (1:ℝ) ≤ 155 by norm_num),h.size,
        h.step (show (155:ℝ)+1 ≤ 156 by norm_num)]
    intro i _ x _ hx y _ hy
    rw [← c.along hf,hu]
    exact c.near_projection h.toLarge l hl x y i hx hy
  obtain ⟨x,hx,y,hy,hh⟩ := c.thick l hl
  have hl' := (le_osc a f hx hy).trans (d.bi_projected h ha hd he hf hw ho)
  rw [← c.along hf,hu] at hl'
  have h₁ := (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans hl'
  rw [← exp_add,exp_le_exp] at h₁
  linarith [h.level_mono (show (163:ℝ) ≤ 170 by norm_num),
    h.step (show (170:ℝ)+1 ≤ 190 by norm_num),level_pos q 170]

end Erdos89.Scale
end

section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
open scoped Pointwise

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem TerminalGrid.bi_difference (d : TerminalGrid P S E G A z q T v) (h : BiRegime P q C)
    (ha : Family P q a S G) (hd : Size q ι) :
    ∃ g ∈ A, ∃ g' ∈ A, ∀ i,
      exp (-level q 94) < ‖(a i).slope g-(a i).slope g'‖ ∧
      ‖(a i).slope g-(a i).slope g'‖ ≤ exp (-level q 90) := by
  have he : 10*level q 1*level q 90 ≤ level q 93 := by
    rw [mul_assoc,← level_add]
    linarith [h.step (show (1:ℝ)+90+1 ≤ 93 by norm_num),level_pos q (1+90)]
  obtain ⟨R,hr,hg,hb⟩ := d.supply.bi_rich h d.limit (d.sub.trans ha.sub) (by have := d.many;omega)
  obtain ⟨x,hx,y,hy,hu⟩ := (ha.mono d.sub d.good).difference h.toLarge hd
    (h.level_mono (by norm_num)) he (h.level_range (by norm_num) (by norm_num)) hr hg hb
  refine ⟨_,hg _ hy,_,hg _ hx,fun i => ?_⟩
  exact ⟨lt_of_le_of_lt (exp_le_exp.mpr (by
    linarith [h.step (show (93:ℝ)+1 ≤ 94 by norm_num),level_pos q 93])) (hu i).1,(hu i).2⟩

end Erdos89.Scale
end

section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.bi_density (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : BiRegime P q C) (ha : Family P q a S G) (hd : Size q ι)
    (he : Detect a univ q S G) :
    Fintype.card κ * T - T/level q 60 ≤ log (E.image (stamps z T)).card := by
  have : Nonempty I := c.index.to_subtype
  obtain ⟨g,hg,g',hg',hu⟩ := d.bi_difference h ha hd
  have hm := c.spectrum (d.good g hg) (d.good g' hg')
  have hf (i : I) : (a i.val).slope g - (a i.val).slope g' ≠ 0 ∧
      ‖((a i.val).slope g - (a i.val).slope g')⁻¹‖ ≤ exp (level q 94) := by
    have hp := (exp_pos _).trans (hu i).1
    refine ⟨norm_pos_iff.mp hp,?_⟩
    rw [norm_inv,inv_le_iff_one_le_mul₀ hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hu i).1.le (exp_pos _).le)
    rw [← Real.exp_add,add_neg_cancel,exp_zero]
  have hx := c.close g (d.good _ hg) g' (d.good _ hg') (fun i _ => (hu i).2)
  have hc := hd.side_cut h.toLarge I
  have hn := hd.final_error h.toLarge I c.low
  rw [← Fintype.card_coe I] at hc hn
  have h₁ := c.matched d h.toLarge ha.sub hg
  have h₂ := c.matched d h.toLarge ha.sub hg'
  have hl := hm.density (exp_pos _).le hf hx (exp_pos _).le h.rate_half hc
    (detects_grid _) (d.small h.toLarge) h₁ h₂ (c.bi_wide d h ha hd he)
    (exp_pos _).le h.side_budget (c.digit_bound h.toLarge d.sub)
    (exp_pos _).le (exp_pos _).le hn (h.resolution T) (exp_pos _)
  linarith only [hl,c.size.deficit h.toLarge c.low]

end Erdos89.Scale
end

section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.bi_population (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : BiRegime P q C) (ha : Family P q a S G) (hd : Size q ι)
    (he : Detect a univ q S G) (t : κ → ℤ) :
    ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
      exp (2*(T/level q 60) - Fintype.card κ * T) * P.card := by
  by_cases ht : t ∈ E.image (stamps z T)
  · have h₁ := c.bi_density d h ha hd he
    have h₂ : 0 < ((E.image (stamps z T)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨t,ht⟩)
    have h₃ : 16*level q 5 ≤ T/level q 60 := by
      rw [le_div_iff₀ (level_pos ..),mul_assoc,← level_add]
      linarith [h.step (show (5:ℝ)+60+1 ≤ 400 by norm_num),level_pos q (5+60),c.low]
    apply le_of_mul_le_mul_left _ h₂
    apply (d.uniform.flat _ ht).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold growth
    rw [← exp_nat_mul,← exp_log h₂,← exp_add,exp_le_exp]
    push_cast
    linarith
  have hz : E.filter (fun x => stamps z T x = t) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun x hx => ht (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  rw [hz,card_empty,Nat.cast_zero]
  positivity

end Erdos89.Scale
end

section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
variable {K : Subfield ℂ} {B : Finset (K →+* ℂ)} {a' : B → Coordinate P}
    {J : Finset B} {e' : B → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Simultaneous.bi_terminal (s : Simultaneous P q B a' S G) (h : BiRegime P q C)
    (c : Chart a' J z M e' G q T S) :
    ∃ E A, TerminalGrid P S E G A z q T (totalCost P q B.card+2*toll P) ∧
      Fintype.card κ * T - T/level q 60 ≤ log (E.image (stamps z T)).card ∧
      ∀ t : κ → ℤ, ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
        exp (2*(T/level q 60) - Fintype.card κ * T) * P.card := by
  have hv := h.total_cost s.size univ
  rw [card_univ,Fintype.card_coe] at hv
  have hv' : Limit P q (totalCost P q B.card + 2*toll P) := by
    apply le_trans _ hv
    gcongr
    · unfold toll;positivity
    · norm_num
  have ha := s.state.family
  have hn := h.retained ha.sub s.loss
  obtain ⟨E,A,d⟩ := c.bi_grid h ha (by omega) s.state.supply hv'
  exact ⟨E,A,d,c.bi_density d h ha s.size s.state.detect,
    c.bi_population d h ha s.size s.state.detect⟩

end Erdos89.Scale
end

section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale
open Motion Layers
namespace Places
variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}
variable {γ β : Type} {t : γ → ℕ} {p : ℝ}
    {c d : γ → Motion → ℂ} {B : γ → Motion → β → β → ℂ}
namespace Chosen
variable (h : Chosen P q (exp (-level q 1000)) hK U A j f a S G)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_witness (hr : BiRegime P q C) (hs : Simultaneous P q A a S G) :
    ∃ g, G g ∧ Witness a q g := by
  obtain ⟨R,hR,hg,hb⟩ := hs.bi_rich hr
  exact hs.state.family.gaps hr.toLarge hs.size
    (hr.level_range (by norm_num) (by norm_num)) hR hg hb

end Chosen
end Places
end Erdos89.Scale
end

section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale
open Motion Layers
namespace Places
variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}
variable {γ β : Type} {t : γ → ℕ} {p : ℝ}
    {c d : γ → Motion → ℂ} {B : γ → Motion → β → β → ℂ}
namespace Chosen
variable (h : Chosen P q (exp (-level q 1000)) hK U A j f a S G)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_ready (hr : BiRegime P q C) (t : U → ℕ) :
    ∃ (β : Type) (_ : Fintype β) (p : ℝ) (B : U → Motion → β → β → ℂ),
      Shape q G h.slope h.other p B ∧
      ∀ i, Ready a S G q (p-10) (past t h.indices (t i)) (h.indices i) (B i) := by
  obtain ⟨g,hg,hw⟩ := bi_witness hr h.sim
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with hj|hj|hj|hj
  · have hv (i) := h.real_ready hr.toLarge t i hg hw hj
    refine ⟨Unit ⊕ Unit,inferInstance,250,_,Shape.real (fun i => (hv i).1),?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact fun i => (hv i).2
  · have hv (i) := h.compact_ready hr.toLarge t i hg hw hj
    refine ⟨Bool,inferInstance,250,_,Shape.compact (fun i => (hv i).1),?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact fun i => (hv i).2
  · choose B hm hd using fun i => h.near_ready hr.toLarge t i hg hw hj
    refine ⟨Bool ⊕ Bool,inferInstance,250,B,Shape.near hd,?_⟩
    rw [show (250:ℝ)-10 = 240 by norm_num]
    exact hm
  refine ⟨Bool ⊕ Bool,inferInstance,2100,_,Shape.separated,?_⟩
  rw [show (2100:ℝ)-10 = 2090 by norm_num]
  exact fun i => h.separated_ready hr.toLarge t i hj

end Chosen
end Places
end Erdos89.Scale
end

section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale
open Motion Layers
namespace Places
variable {P S : Finset ℂ} {K : Subfield ℂ} {q C δ : ℝ} {hK : Stable K}
    {U A : Finset (K →+* ℂ)} {j : Fin 4} {f : Lift P K}
    {a : A → Coordinate P} {G : Motion → Prop} {g : Motion}
variable {γ β : Type} {t : γ → ℕ} {p : ℝ}
    {c d : γ → Motion → ℂ} {B : γ → Motion → β → β → ℂ}
end Places
open Places
variable {P S : Finset ℂ} {G : Motion → Prop} {g : Motion} {q C : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiRegime.real_grid (hr : BiRegime P q C) (hd : ¬FieldModel P (100 * W P.card ^ 2)) :
    Nonempty (RealGrid P q) := by
  obtain ⟨U,A,j,f,a,S,G,h⟩ := Places.bi_choose hr hd (exp (-level q 1000))
  let t (i : U) := (Fintype.equivFin U i).val
  have ht : Function.Injective t := Fin.val_injective.comp (Fintype.equivFin U).injective
  have ht' (i) : t i < Fintype.card U := (Fintype.equivFin U i).isLt
  have hc : Fintype.card U = Places.count P.card := (Fintype.card_coe U).trans h.number
  have : Nonempty U := Fintype.card_pos_iff.mp (by rw [hc];exact (count_bounds hr.toLarge).1)
  obtain ⟨β,ft,p,B,hb,hw⟩ := h.bi_ready hr t
  have : Nonempty β := hb.axes
  choose w hw' using fun i => (hw i).1
  obtain ⟨z,M,e,hc',hm⟩ := make_chart hr.toLarge h.sim.size h.sim.state
    hb.bounds.1 hb.bounds.2 ht ht' h.disjoint hw' (fun i => (hw i).2)
  obtain ⟨E,F,hh,_,he⟩ := h.sim.bi_terminal hr hc'
  have hs := h.sim.state.family.sub
  have hp := hh.sub.trans hs
  exact ⟨⟨U,β,hc,hc'.size,t,ht,ht',p,_,rfl,E,hp,hh.many,
    real_grid_loss hr.toLarge hh.sub hs h.sim.loss hh.loss,F,
    fun g hg => h.sim.state.family.mid _ (hh.good _ hg),⟨_,hh.supply,hh.limit⟩,
    z,M,fun g hg => hc'.acts_sub hp (hh.good _ hg),
    fun x hx y hy => hc'.bound x (hh.sub hx) y (hh.sub hy),he,
    h.slope,h.other,B,fun i g hg => ⟨h.sim.state.family.band _ (hh.good _ hg) _,
      h.sim.state.family.band _ (hh.good _ hg) _⟩,fun i g hg => h.reciprocal i g (hh.good _ hg),
    hb.mono hh.good,⟨fun g hg => hm.close _ (hh.good _ hg),
      fun g hg => hm.lower _ (hh.good _ hg)⟩⟩⟩

end Erdos89.Scale
end

section
open Finset Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E : Finset ℂ} {R U : Finset Comparison} {q C v H : ℝ}
    {A : Finset Motion} {z : Comparison} {g : Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_heavy_size (hr : BiRegime P q C) (hR : R ⊆ all P) :
    ((heavyMatches P q R).card:ℝ) ≤ (exp (-200*q)^2 * P.card)^2 := by
  let T := heavyMatches P q R
  have hb : T.card * (exp (1000*q)*P.card) ≤ (R.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum fun a ha => (mem_filter.mp (show a ∈ heavyMatches P q R from ha)).2.le)
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hr.pos
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hR)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (1000*q)*P.card)
  apply hb.trans
  apply (hu.trans (hr.incidences.energy_le hr.const.nonneg _)).trans
  rw [hr.log]
  have he : 16*C*exp (100*q) ≤ exp (-200*q)^4 * exp (1000*q) := by
    rw [← exp_nat_mul,← exp_add]
    have hc := hr.const
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (pow_nonneg hn.le 3) using 1 <;> ring

end Erdos89.Scale
end

section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate
namespace Erdos89.Scale
open Real Pencil Law Motion
variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}
omit [Fintype β] in

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Sample.bi_impossible {L : ChartGrid K ι} {o : γ → ℕ}
    {f : ℂ → Pencil.Stream γ ι} {t : Motion → γ → K} {V : Comparison → β}
    (s : Sample P E q A R) (h : BiRegime P q C) (hc : 0 < C)
    (hE : E ⊆ P) (hA : ∀ g ∈ A, Middle P (middle q) g)
    (hg : GapAt K q) (hb : Places.count P.card ≤ Fintype.card γ)
    (hp : Trial L h.widths o s.law f t V)
    (hN : Trial.Capacity h.widths s.law f (binLimit q))
    {α : Type} (J : Comparison → α)
    (hJ : ∀ x ∈ s.law.space, ∀ z ∈ s.law.space, J x = J z →
      ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp (level q 30)+1)
    (hd : axesCount γ ι * level q 30 - 1 ≤ s.law.cond (fine f) (joint J V)) :
    False := by
  obtain ⟨B,hB,hg'⟩ := hg.get h.toLarge
  have ht := hp.bound hg' hB h.incidences hc h.middle_ge h.pos
    (s.all_mem.trans (comparisons_mono (Finset.offDiag_mono hE) _))
    (fun x hx => hA _ (s.motions x hx)) h.limit_middle hN J hJ hd
  rw [add_sub_cancel_right] at ht
  have hu := h.charge hc (a:=s.law.ent id)
    (by rw [Sample.law,Law.ent_uniform]; exact s.full h.toLarge)
  have hl : (100*q)^2 ≤ (Fintype.card γ:ℝ) := by
    have hw : W P.card = 100*q := by rw [W,h.log,log_exp]
    rw [← hw]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)
  have h₁ : 10000*q ≤ Fintype.card γ * (1/q) := by
    rw [← mul_div_assoc,le_div_iff₀ h.posq]
    linarith only [hl]
  linarith only [ht,hu,h₁,s.dependence h.toLarge hE,h.ge]

end Erdos89.Scale
end

section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate
namespace Erdos89.Scale
open Real Pencil Law Motion
variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}
namespace RealGrid
variable (D : RealGrid P q) {o : γ → ℕ} {e : γ × ι ≃ D.Space}
    {t : Motion → γ → K} {L : ChartGrid K ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_exclude [Nonempty ι] (h : BiRegime P q C) (hc : 0 < C) (g : GapAt K q)
    (s : Sample P D.E q D.A R) (hn : Places.count P.card ≤ Fintype.card γ)
    (ho : Function.Injective o)
    (hg : ∀ x ∈ R, GraphChart L h.widths o e D.T (t (ofPair x)) (D.M (ofPair x))) :
    False := by
  obtain ⟨d,a,b,_,hd,_,_,_,_,_,hk⟩ := D.encoded_step h.toLarge s e (t:=t)
    (fun x hx i => ((hg x hx).regular i).norm)
  let w := level q 30
  let f := tags e D.z (d+w) b
  let J := Mesh.bin d a ∘ D.point
  have hs := D.tag_trial h.toLarge s ho hg hd b
  have h₁ : Trial.Capacity h.widths s.law f (binLimit q) := by
    apply capacity_of_diameter (M:=3*D.T) _ (D.tag_range h.toLarge s e hd b)
    · apply h.limit_size (D.shape_limits h.toLarge).2
      rw [D.axes_equal e]; exact D.axes_limit h.toLarge
    change level q 30 ≤ 3*D.T
    linarith [(D.shape_limits h.toLarge).1,
      h.level_mono (show (30:ℝ) ≤ 400 by norm_num),level_pos q 30]
  refine s.bi_impossible h hc D.sub D.mid g hn hs h₁ J ?_ ?_
  · intro x _ z _ he i
    apply tags_gap e (exp_pos _).le _ i
    intro j
    rw [exp_add,mul_comm (exp d),mul_assoc]
    exact mul_le_of_le_one_right (exp_pos _).le
      (Mesh.same_bin (t:=d) (a:=a) (u:=D.point x) (v:=D.point z) he j)
  rw [D.axes_equal e]
  apply hk.trans_eq
  exact s.law.cond_congr (fun _ _ _ _ _ => (tags_eq e).symm)

end RealGrid
end Erdos89.Scale
end

section
open Filter Finset
open scoped Classical ENNReal Topology ComplexConjugate
namespace Erdos89.Scale
open Real Motion
variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_heavy_quarter (hr : BiRegime P q C) (hR : R ⊆ all P)
    (hG : ∀ z ∈ R, Middle P (middle q) (ofPair z)) :
    ((R.filter (fun z => left z ∈ heavyMatches P q R)).card:ℝ) ≤ toll P / 4 := by
  let T := heavyMatches P q R
  have ht : T ⊆ P ×ˢ P := filter_subset ..
  have hc : T.card ≤ P.card^2 := by simpa [sq] using card_le_card ht
  let U := R.filter fun z => left z ∈ T
  have hu : U ⊆ R := filter_subset ..
  have hb := hr.incidences.marked hr.const.nonneg hr.middle_ge (hu.trans hR)
    (fun _ hz => hG _ (hu hz)) (I:={Unit.unit}) (fun _ => T)
    (fun _ _ => ht) (fun _ => ()) (fun _ hz => ⟨by simp,(mem_filter.mp hz).2⟩)
    (by simpa) hr.Hδ (exp_pos _).le (fun _ _ => bi_heavy_size hr hR)
  apply hb.trans
  rw [hr.log,toll]
  have he : 32 * exp (-200*q)*C * exp (100*q) ≤ 1/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    apply le_trans _ exp_zero.le
    have hc' := hr.const
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg P.card) 3) using 1 <;> ring

end Erdos89.Scale
end

section
open Filter Finset
open scoped Classical ENNReal Topology ComplexConjugate
namespace Erdos89.Scale
open Real Motion
variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_trim_quarter (hr : BiRegime P q C) (hp : E ⊆ P) (hR : R ⊆ all E)
    (hG : ∀ z ∈ R, ofPair z ∈ A) (hm : ∀ g ∈ A, Middle P (middle q) g)
    (hb : 3*toll P < 4*R.card) : ∃ U ⊆ R, Sample P E q A U := by
  let U := R.filter (fun z => left z ∉ heavyMatches P q R)
  have hu : U ⊆ R := filter_subset ..
  refine ⟨U,hu,hu.trans hR,fun _ hz => hG _ (hu hz),?_,?_⟩
  · have hR' := hR.trans (comparisons_mono (offDiag_mono hp) _)
    have hh := bi_heavy_quarter hr hR' (fun _ hz => hm _ (hG _ hz))
    have ht := congrArg (Nat.cast (R:=ℝ))
      (card_filter_add_card_filter_not (s:=R) (fun z => left z ∈ heavyMatches P q R))
    rw [Nat.cast_add] at ht
    unfold U
    linarith
  intro a
  by_cases h : ∃ z ∈ U, left z = a
  · obtain ⟨z,hz,rfl⟩ := h
    have hl := (mem_matchesOf.mp (left_mem (hR (hu hz)))).1
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (le_of_not_gt ?_)
    intro he
    exact (mem_filter.mp hz).2 (mem_filter.mpr ⟨product_subset_product hp hp hl,he⟩)
  push Not at h
  rw [filter_false_of_mem h,card_empty,Nat.cast_zero]
  positivity

end Erdos89.Scale
end

section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate
namespace Erdos89.Scale
open Real Pencil Law Motion
variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem RealGrid.bi_impossible (D : RealGrid P q) (h : BiRegime P q C) (hc : 0 < C)
    (g₁ : GapAt ℝ q) (g₂ : GapAt ℂ q) : False := by
  obtain ⟨v,hs,hv⟩ := D.supply
  obtain ⟨R,hR,hA,hb⟩ := hs.bi_rich h hv D.sub (by have := D.many; omega)
  have hd : (Fintype.card D.γ:ℝ) ≤ level q 1 := by
    apply le_trans _ (Layers.Size_level D.size)
    rw [Fintype.card_prod]
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _
      (Fintype.card_pos_iff.mpr D.shape.axes))
  have hh := Charts.select_chart h.toLarge g₁ g₂ hd D.inj hA
    (fun i g hg => (D.band i g hg).1) D.inv D.stair D.shape
  rw [← D.resolution] at hh
  apply hh
  intro K _ α ι _ _ _ L o e t U hgap hu hcard hα ho hg
  have hl : 3*toll P < 4*(U.card:ℝ) :=
    (mul_lt_mul_of_pos_left hb (by norm_num : (0:ℝ)<3)).trans_le (by exact_mod_cast hcard)
  obtain ⟨W,hW,hS⟩ := bi_trim_quarter h D.sub (hu.trans hR) (fun _ hz => hA _ (hu hz)) D.mid hl
  exact D.bi_exclude h hc hgap hS (D.number ▸ hα) ho (e:=e) (t:=t) (L:=L)
    (fun _ hz => hg _ (hW hz))

end Erdos89.Scale
end

section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate
namespace Erdos89.Scale
open Real Pencil Law Motion
variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}
end Erdos89.Scale
namespace Erdos89

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_degree_bound : BiDegree := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  have ht := tendsto_W.atTop_div_const (show (0:ℝ)<100 by norm_num)
  filter_upwards [Scale.eventually_large C (by linarith),ht.eventually (Scale.gap_eventually ℝ),
    ht.eventually (Scale.gap_eventually ℂ)] with n hn g₁ g₂
  rintro P rfl hp
  by_contra hd
  have hr : Scale.BiRegime P (W P.card/100) C := ⟨hn,hp,hC⟩
  obtain ⟨D⟩ := hr.real_grid hd
  exact D.bi_impossible hr (by linarith) g₁ g₂

end Erdos89
end

end
