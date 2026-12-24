import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M06_SlopeTopo

/-!
Auto-ported bundle `M07_PressurePure` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Pens --- -/
namespace Conjectures.Bsd.SeedC03.Pens
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {ι κ L M N : Type*}

section Projections
variable (p : Pens ι L) (q : Pens κ L) (w : ℝ) (x : L) (f : L → M)

@[simp] theorem w_single : (single w x).w = (fun _ ↦ w) := rfl
@[simp] theorem tgt_single : (single w x).tgt = (fun _ ↦ x) := rfl

@[simp] theorem w_map : (p.map f).w = p.w := rfl
@[simp] theorem tgt_map : (p.map f).tgt = (fun i ↦ f (p.tgt i)) := rfl

@[simp] theorem w_scale : (p.scale w).w = (fun i ↦ w * p.w i) := rfl
@[simp] theorem tgt_scale : (p.scale w).tgt = p.tgt := rfl

@[simp] theorem w_append : (p.append q).w = Sum.elim p.w q.w := rfl
@[simp] theorem tgt_append : (p.append q).tgt = Sum.elim p.tgt q.tgt := rfl

@[simp] theorem w_push : (p.push w x).w = Sum.elim p.w (fun _ ↦ w) := rfl
@[simp] theorem tgt_push : (p.push w x).tgt = Sum.elim p.tgt (fun _ ↦ x) := rfl

@[simp] theorem w_reindex (r : κ → ι) : (p.reindex r).w = (fun i ↦ p.w (r i)) := rfl
@[simp] theorem tgt_reindex (r : κ → ι) : (p.reindex r).tgt = (fun i ↦ p.tgt (r i)) := rfl

end Projections

section Algebra
variable (p : Pens ι L) (q : Pens κ L) (w c : ℝ) (x : L) (f : L → M)

lemma _pens_ext {α β : Type*} {p q : Pens α β} (hw : ∀ i, p.w i = q.w i) (ht : ∀ i, p.tgt i = q.tgt i) : p = q := by cases p; cases q; simp_all [funext_iff]
theorem eq_empty (p : Pens Empty L) : p = empty := _pens_ext (fun i => i.elim) (fun i => i.elim)

@[simp] theorem map_empty : map (ι := Empty) empty f = empty := eq_empty _
@[simp] theorem map_single : (single w x).map f = single w (f x) := rfl
@[simp] theorem map_append :
    (p.append q).map f = (p.map f).append (q.map f) := _pens_ext (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl)
@[simp] theorem map_push :
    (p.push w x).map f = (p.map f).push w (f x) := map_append ..

theorem map_map (g : M → N) :
    (p.map f).map g = p.map (fun i ↦ g (f i)) := rfl
@[simp] theorem map_id : p.map (fun x ↦ x) = p := rfl

@[simp] theorem scale_empty : scale (L := L) empty c = empty := eq_empty _
@[simp] theorem scale_single : (single w x).scale c = single (c * w) x := rfl
@[simp] theorem scale_append :
    (p.append q).scale c = (p.scale c).append (q.scale c) := _pens_ext (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl)
@[simp] theorem scale_push :
    (p.push w x).scale c = (p.scale c).push (c * w) x := scale_append ..

theorem scale_map : (p.map f).scale c = (p.scale c).map f := rfl
theorem scale_scale : (p.scale w).scale c = p.scale (c * w) := _pens_ext (fun _ => by simp [mul_assoc]) (fun _ => rfl)
@[simp] theorem scale_one : p.scale 1 = p := _pens_ext (fun _ => by simp) (fun _ => rfl)

@[simp] theorem empty_nonneg : (empty (L := L)).Nonneg := fun i ↦ i.elim
@[simp] theorem single_nonneg : (single w x).Nonneg ↔ 0 ≤ w := by simp [Nonneg]
@[simp] theorem map_nonneg : (p.map f).Nonneg ↔ p.Nonneg := .rfl
@[simp] theorem append_nonneg : (p.append q).Nonneg ↔ p.Nonneg ∧ q.Nonneg := by
  simp [Nonneg, Sum.forall]
@[simp] theorem push_nonneg : (p.push w x).Nonneg ↔ p.Nonneg ∧ 0 ≤ w := by simp [push]

variable {p q w c x f}

theorem Nonneg.map (hp : p.Nonneg) (f : L → M) : (p.map f).Nonneg := hp
theorem Nonneg.scale (hp : p.Nonneg) (hc : 0 ≤ c) : (p.scale c).Nonneg :=
  fun i ↦ mul_nonneg hc (hp i)
theorem Nonneg.append (hp : p.Nonneg) (hq : q.Nonneg) : (p.append q).Nonneg :=
  (append_nonneg ..).mpr ⟨hp, hq⟩
theorem Nonneg.push (hp : p.Nonneg) (hw : 0 ≤ w) (x : L) : (p.push w x).Nonneg :=
  (push_nonneg ..).mpr ⟨hp, hw⟩
theorem Nonneg.reindex (hp : p.Nonneg) (r : κ → ι) : (p.reindex r).Nonneg := fun i ↦ hp (r i)

end Algebra

section Sum
variable [Fintype ι] [Fintype κ]
  (p : Pens ι L) (q : Pens κ L) (w : ℝ) (x : L)

@[simp] theorem mass_empty : (empty (L := L)).mass = 0 := by simp [mass]
@[simp] theorem mass_single : (single w x).mass = w := by simp [mass]
@[simp] theorem mass_map (f : L → M) : (p.map f).mass = p.mass := rfl
@[simp] theorem mass_scale : (p.scale w).mass = w * p.mass := by simp [mass, Finset.mul_sum]
@[simp] theorem mass_append : (p.append q).mass = p.mass + q.mass := by
  simp [mass, Fintype.sum_sum_type]
@[simp] theorem mass_push : (p.push w x).mass = p.mass + w := by simp [push]
@[simp] theorem mass_reindex_equiv (e : κ ≃ ι) : (p.reindex e).mass = p.mass := e.sum_comp _

variable [ValLat L]

theorem loss_eq : p.loss x = ∑ i, p.w i * gap x (p.tgt i) := rfl

@[simp] theorem loss_empty : empty.loss x = 0 := by simp [loss_eq]
@[simp] theorem loss_single (y : L) : (single w y).loss x = w * gap x y := by simp [loss_eq]
@[simp] theorem loss_scale : (p.scale w).loss x = w * p.loss x := by
  simp [loss_eq, Finset.mul_sum, mul_assoc]
@[simp] theorem loss_append : (p.append q).loss x = p.loss x + q.loss x := by
  simp [loss_eq, Fintype.sum_sum_type]
@[simp] theorem loss_push (y : L) : (p.push w y).loss x = p.loss x + w * gap x y := by
  simp [push]
@[simp] theorem loss_reindex_equiv (e : κ ≃ ι) : (p.reindex e).loss x = p.loss x :=
  e.sum_comp (fun i ↦ p.w i * gap x (p.tgt i))

theorem loss_zero {x : L} (h : ∀ i, x ≤ p.tgt i) : p.loss x = 0 := by
  simp [loss_eq, gap_of_le (h _)]

@[simp] theorem loss_bot [OrderBot L] : p.loss ⊥ = 0 := p.loss_zero fun _ ↦ bot_le

end Sum

section Nonneg
variable [Fintype ι] {p q : Pens ι L}

theorem Nonneg.mass_nonneg (hp : p.Nonneg) : 0 ≤ p.mass :=
  Finset.sum_nonneg fun i _ ↦ hp i

variable [ValLat L]

theorem Nonneg.loss_nonneg (hp : p.Nonneg) (x : L) : 0 ≤ p.loss x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (gap_nonneg x (p.tgt i))

theorem Nonneg.loss_mono (hp : p.Nonneg) : Monotone p.loss :=
  fun _ _ h ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (gap_mono_left h (p.tgt i)) (hp i)

theorem Nonneg.loss_sub_le (hp : p.Nonneg) (x y : L) :
    p.loss x - p.loss y ≤ p.mass * gap x y := by
  rw [loss_eq, loss_eq, mass, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (gap_triangle ..)) (hp i)

theorem Nonneg.loss_submod (hp : p.Nonneg) (x y : L) :
    p.loss (x ⊓ y) + p.loss (x ⊔ y) ≤ p.loss x + p.loss y := by
  simp only [loss_eq, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (by simpa using gap_sort x y (p.tgt i) (p.tgt i)) (hp i)

theorem Nonneg.loss_change (hp : p.Nonneg) (hw : p.w = q.w) (x : L) :
    p.loss x - q.loss x ≤ ∑ i, p.w i * gap (q.tgt i) (p.tgt i) := by
  rw [loss_eq, loss_eq, ← Finset.sum_sub_distrib, ← hw]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr (gap_triangle ..)) (hp i)

theorem Nonneg.loss_ge (hp : p.Nonneg) (hw : p.w = q.w) (ht : p.tgt ≤ q.tgt) (x : L) :
    q.loss x ≤ p.loss x := by
  rw [loss_eq, loss_eq, ← hw]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (gap_anti_right x (ht i)) (hp i)

theorem loss_sort {w : ι → ℝ} (hw : 0 ≤ w) (a b : ι → L) (x y : L) :
    loss ⟨w, a ⊓ b⟩ (x ⊓ y) + loss ⟨w, a ⊔ b⟩ (x ⊔ y) ≤
      loss ⟨w, a⟩ x + loss ⟨w, b⟩ y := by
  simp only [loss_eq, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (gap_sort x y (a i) (b i)) (hw i)

end Nonneg

section Perturb
variable [ValLat L] [Fintype ι]

private lemma abs_gap_sub (x a b : L) : |gap x a - gap x b| ≤ d1 a b := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [d1_comm]
    exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_d1 ..)
  · exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_d1 ..)

theorem abs_loss_le (p : Pens ι L) (x : L) {R : ℝ} (h : ∀ a, gap x a ≤ R) :
    |p.loss x| ≤ (∑ i, |p.w i|) * R := by
  rw [loss_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (gap_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem abs_loss_sub_le (p q : Pens ι L) (x : L) {R : ℝ} (h : ∀ a, gap x a ≤ R) :
    |p.loss x - q.loss x| ≤
      ∑ i, (|p.w i| * d1 (p.tgt i) (q.tgt i) + |p.w i - q.w i| * R) := by
  rw [loss_eq, loss_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  apply (abs_sub_le _ (p.w i * gap x (q.tgt i)) _).trans
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (gap_nonneg ..)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_gap_sub ..) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))

end Perturb

section Interval
variable [ValLat L] [Fintype ι]

lemma loss_map_inf (p : Pens ι L) {x b : L} (h : x ≤ b) :
    (p.map (· ⊓ b)).loss x = p.loss x := by
  simp [loss, ← inf_assoc, inf_eq_left.mpr ((inf_le_left (b := _)).trans h)]

lemma loss_map_sup (p : Pens ι L) {a x : L} (h : a ≤ x) :
    (p.map (· ⊔ a)).loss x = p.loss x - p.loss a := by
  simp only [loss_eq, w_map, tgt_map, ← Finset.sum_sub_distrib, ← mul_sub, gap_eq_sup]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sup_comm (p.tgt i) a, ← sup_assoc, sup_eq_left.mpr h, sub_sub_sub_cancel_right]

lemma loss_map_clamp (p : Pens ι L) {a x b : L} (ha : a ≤ x) (hb : x ≤ b) :
    (p.map (fun y ↦ (y ⊔ a) ⊓ b)).loss x = p.loss x - p.loss a :=
  ((p.map (· ⊔ a)).loss_map_inf hb).trans (p.loss_map_sup ha)

end Interval

section Topology
open Filter
open scoped Topology
variable [TopologicalSpace L] {α : Type*} {p : α → Pens ι L}

lemma tendsto_iff {l : Filter α} {q : Pens ι L} :
    Tendsto p l (𝓝 q) ↔
      Tendsto (fun x ↦ (p x).w) l (𝓝 q.w) ∧ Tendsto (fun x ↦ (p x).tgt) l (𝓝 q.tgt) := by
  have h : Topology.IsInducing (fun p : Pens ι L ↦ (p.w, p.tgt)) := ⟨rfl⟩
  rw [h.tendsto_nhds_iff]
  exact Prod.tendsto_iff ..

variable [TopologicalSpace α]

lemma continuous_iff :
    Continuous p ↔ Continuous (fun x ↦ (p x).w) ∧ Continuous (fun x ↦ (p x).tgt) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff, forall_and]

lemma continuous_w : Continuous (fun p : Pens ι L ↦ p.w) :=
  (continuous_iff.mp continuous_id).1

lemma continuous_tgt : Continuous (fun p : Pens ι L ↦ p.tgt) :=
  (continuous_iff.mp continuous_id).2

lemma continuous_mk {f : α → ι → ℝ} {g : α → ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ mk (f x) (g x)) :=
  continuous_iff.mpr ⟨hf, hg⟩

lemma continuous_single {f : α → ℝ} {g : α → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ single (f x) (g x)) := continuous_mk
      (continuous_pi (fun _ ↦ hf)) (continuous_pi (fun _ ↦ hg))

lemma continuous_scale {f : α → ℝ}
    (hp : Continuous p) (hf : Continuous f) :
    Continuous (fun x ↦ (p x).scale (f x)) :=
  continuous_mk (continuous_pi fun i ↦
    hf.mul ((continuous_apply i).comp (continuous_w.comp hp))) (continuous_tgt.comp hp)

lemma continuous_append {q : α → Pens κ L}
    (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun x ↦ (p x).append (q x)) := by
  apply continuous_mk <;> apply continuous_pi
  · rintro (i|i)
    · exact (continuous_apply i).comp (continuous_w.comp hp)
    · exact (continuous_apply i).comp (continuous_w.comp hq)
  · rintro (i|i)
    · exact (continuous_apply i).comp (continuous_tgt.comp hp)
    · exact (continuous_apply i).comp (continuous_tgt.comp hq)

lemma continuous_push {f : α → ℝ} {g : α → L}
    (hp : Continuous p) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (p x).push (f x) (g x)) :=
  continuous_append hp (continuous_single hf hg)

lemma continuous_map [TopologicalSpace M] {f : α → L → M}
    (hp : Continuous p) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x ↦ (p x).map (f x)) :=
  continuous_mk (continuous_w.comp hp) (continuous_pi fun i ↦
    hf.comp (continuous_id.prodMk ((continuous_apply i).comp (continuous_tgt.comp hp))))

lemma continuous_mass [Fintype ι] (hp : Continuous p) :
    Continuous (fun x ↦ (p x).mass) :=
  continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).comp (continuous_w.comp hp))

lemma continuous_loss [Fintype ι] [ValLat L]
    [ContinuousInf L] [ContinuousLen L] {x : α → L}
    (hp : Continuous p) (hx : Continuous x) :
    Continuous (fun i ↦ (p i).loss (x i)) :=
  continuous_finsetSum _ (fun i _ ↦
    ((continuous_apply i).comp (continuous_w.comp hp)).mul
      (hx.gap ((continuous_apply i).comp (continuous_tgt.comp hp))))

end Topology
end Conjectures.Bsd.SeedC03.Pens

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Objective --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set

variable {L ι : Type*} [Fintype ι]

section
variable [Min L] [Len L] (D : Deg L ℝ) (p : Pens ι L)

@[simp] lemma reg_penalize {x : L} : (D.penalize p).Reg x ↔ D.Reg x := .rfl
lemma deg_penalize (x : L) : (D.penalize p).deg x = D.deg x - p.loss x := rfl

lemma pObj_eq_score (t : ℝ) (x : L) :
    D.pObj p t x = (D.penalize p).score (-t) x := by
  simp only [pObj, score, deg_penalize]
  ring

lemma P_eq_sSup (t : ℝ) :
    D.P p t = sSup (D.pObj p t '' {x | D.Reg x}) := by
  rw [show D.pObj p t = (D.penalize p).score (-t) from funext (D.pObj_eq_score p t)]
  rfl

lemma popt_iff_opt {t : ℝ} {x : L} :
    D.POpt p t x ↔ (D.penalize p).Opt (-t) x := by
  rw [POpt, pObj_eq_score]
  rfl

lemma pObj_add_width (t s : ℝ) (x : L) :
    D.pObj p (t + s) x = D.pObj p t x + s * len x := by
  simp only [pObj]
  ring

lemma pObj_sub_pObj (t s : ℝ) (x : L) :
    D.pObj p t x - D.pObj p s x = (t - s) * len x := by
  simp only [pObj]
  ring

@[simp] lemma pObj_restrict (r : L → Prop) (t : ℝ) (x : L) :
    (D.restrict r).pObj p t x = D.pObj p t x := rfl

lemma pObj_shift (c t : ℝ) (x : L) :
    (D.shift c).pObj p t x = D.pObj p (t + c) x := by
  simp only [pObj, shift, plus]
  ring

lemma P_congr {κ : Type*} [Fintype κ]
    {D E : Deg L ℝ} {p : Pens ι L} {q : Pens κ L} {t s : ℝ}
    (reg : ∀ x, D.Reg x ↔ E.Reg x)
    (eq : ∀ x, D.Reg x → D.pObj p t x = E.pObj q s x) :
    D.P p t = E.P q s := by
  rw [P_eq_sSup, P_eq_sSup]
  have h : {x | D.Reg x} = {x | E.Reg x} := Set.ext reg
  rw [← h]
  exact congrArg sSup (Set.EqOn.image_eq eq)

lemma P_shift (c t : ℝ) :
    (D.shift c).P p t = D.P p (t + c) :=
  P_congr (fun _ ↦ .rfl) (fun _ _ ↦ D.pObj_shift ..)

lemma Same.P_eq {D E : Deg L ℝ} (h : D.Same E) (p : Pens ι L) (t : ℝ) :
    D.P p t = E.P p t := by
  refine P_congr h.iff fun x hx ↦ ?_
  rw [pObj, pObj, h.eq hx]

lemma P_loss_congr {κ : Type*} [Fintype κ]
    {p : Pens ι L} {q : Pens κ L} {t : ℝ}
    (h : ∀ x, D.Reg x → p.loss x = q.loss x) :
    D.P p t = D.P q t :=
  P_congr (fun _ ↦ .rfl) (fun x hx ↦ by rw [pObj, pObj, h x hx])

end

section
variable [ValLat L] {κ : Type*} [Fintype κ]
variable (D : Deg L ℝ) (p : Pens ι L) (q : Pens κ L)

private lemma struct_eq {M : Type*} {D E : Deg M ℝ}
    (h : D.Reg = E.Reg) (f : ∀ x, D.deg x = E.deg x) : D = E := by
  replace f := funext f
  cases D; cases E
  cases h; cases f
  rfl

@[simp] lemma penalize_empty : D.penalize .empty = D := by
  refine struct_eq rfl fun _ ↦ ?_
  simp [deg_penalize]

lemma penalize_append : D.penalize (p.append q) = (D.penalize p).penalize q := by
  refine struct_eq rfl fun _ ↦ ?_
  simp [deg_penalize, sub_add_eq_sub_sub]

lemma pObj_empty (t : ℝ) (x : L) :
    D.pObj .empty t x = D.deg x + t * len x := by simp [pObj]

@[simp] lemma P_empty (t : ℝ) : D.P .empty t = D.H (-t) := by simp [P]

lemma pObj_append (t : ℝ) (x : L) :
    D.pObj (p.append q) t x = D.pObj p t x - q.loss x := by
  simp [pObj, sub_add_eq_sub_sub]

lemma pObj_push (w : ℝ) (y : L) (t : ℝ) (x : L) :
    D.pObj (p.push w y) t x = D.pObj p t x - w * gap x y := by
  simp [pObj, sub_add_eq_sub_sub]

lemma pObj_single (w : ℝ) (y : L) (t : ℝ) (x : L) :
    D.pObj (.single w y) t x = D.deg x + t * len x - w * gap x y := by
  simp [pObj]

lemma P_append (t : ℝ) :
    D.P (p.append q) t = (D.penalize p).P q t := by
  simp only [P, penalize_append]

@[simp] lemma P_reindex_equiv (t : ℝ) (e : κ ≃ ι) :
    D.P (p.reindex e) t = D.P p t :=
  D.P_loss_congr fun _ _ ↦ p.loss_reindex_equiv ..

lemma P_push_zero (y : L) (t : ℝ) :
    D.P (p.push 0 y) t = D.P p t :=
  D.P_loss_congr fun _ _ ↦ by simp

lemma P_push_host {y : L} (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (w t : ℝ) :
    D.P (p.push w y) t = D.P p t :=
  D.P_loss_congr fun _ hx ↦ by simp [gap_of_le (hy hx)]

lemma P_map_inf {y : L} (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (t : ℝ) :
    D.P (p.map (· ⊓ y)) t = D.P p t :=
  D.P_loss_congr fun _ hx ↦ p.loss_map_inf (hy hx)

lemma clampedObj_eq (t : ℝ) (a b : L) (R : ℝ) (x : L) :
    D.clampedObj p t a b R x = D.pObj p t x - R * (gap a x + gap x b) := by
  rw [clampedObj, pObj_push, pObj_push, pObj_add_width,
    show gap a x = len a - len x + gap x a from
      sub_eq_iff_eq_add.mp (gap_sub_rev ..)]
  ring

lemma pinCost_pObj (y : L) (t s : ℝ) (x : L) :
    t * len y - D.pObj (.single (t + s) y) t x =
      -D.deg x + t * gap y x + s * gap x y := by
  rw [pObj_single, show gap y x = len y - len x + gap x y from
    sub_eq_iff_eq_add.mp (gap_sub_rev ..)]
  ring

end

section Law
variable [ValLat L] [OrderBot L]
variable {D : Deg L ℝ} {p : Pens ι L}

lemma Law.penalize (h : D.Law) (hp : p.Nonneg) : (D.penalize p).Law where
  sup := h.sup
  inf := h.inf
  bot := h.bot
  deg_bot := by simp [deg_penalize, h.deg_bot]
  supermod {x y} hx hy := by
    simp only [deg_penalize]
    linarith only [h.supermod hx hy, hp.loss_submod x y]

lemma Law.supermod_pObj (h : D.Law) (hp : p.Nonneg)
    (t : ℝ) {x y : L} (hx : D.Reg x) (hy : D.Reg y) :
    D.pObj p t x + D.pObj p t y ≤ D.pObj p t (x ⊓ y) + D.pObj p t (x ⊔ y) := by
  simp only [pObj]
  linarith only [h.supermod hx hy, hp.loss_submod x y, congrArg (t * ·) (len_val x y)]

omit [OrderBot L] in
lemma penalize_increment (D : Deg L ℝ) (hp : p.Nonneg) :
    D.Increment (D.penalize p) (-p.mass) 0 where
  iff _ := .rfl
  lower {x y} _ _ h := by
    rw [deg_penalize, deg_penalize, ← gap_of_ge h]
    linarith only [hp.loss_sub_le y x]
  upper _ _ h := by
    rw [deg_penalize, deg_penalize]
    linarith only [hp.loss_mono h]

variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L]

lemma Good.penalize (h : D.Good) (hp : p.Nonneg) : (D.penalize p).Good where
  toLaw := h.toLaw.penalize hp
  bdd := h.bdd.imp fun _ hc _ hx ↦ (sub_le_self _ (hp.loss_nonneg _)).trans (hc hx)
  host := h.host
  closed := by
    have hf : Continuous (fun x : L × ℝ ↦ (x.1, x.2 + p.loss x.1)) :=
      continuous_fst.prodMk (continuous_snd.add (Pens.continuous_loss continuous_const continuous_fst))
    simp only [reg_penalize, deg_penalize, le_sub_iff_add_le]
    exact h.closed.preimage hf

lemma FullOn.penalize {x : L} (h : D.FullOn x) (hp : p.Nonneg) :
    (D.penalize p).FullOn x where
  toGood := h.toGood.penalize hp
  top := h.top
  le := h.le

lemma Weak.penalize (h : D.Weak) (hp : p.Nonneg) : (D.penalize p).Weak where
  toLaw := h.toLaw.penalize hp
  bdd := h.bdd.imp fun _ hc _ hx ↦ (sub_le_self _ (hp.loss_nonneg _)).trans (hc hx)
  host := h.host
  usc := by
    have hf : Continuous (fun x ↦ -p.loss x) := (Pens.continuous_loss continuous_const continuous_id).neg
    show UpperSemicontinuousOn (fun x ↦ D.deg x - p.loss x) {x | D.Reg x}
    simpa only [sub_eq_add_neg] using h.usc.add hf.continuousOn.upperSemicontinuousOn

lemma Weak.usc_pObj (h : D.Weak) (p : Pens ι L) (t : ℝ) :
    UpperSemicontinuousOn (D.pObj p t) {x | D.Reg x} := by
  have hl : Continuous (fun x : L ↦ t * len x) := continuous_const.mul continuous_len
  have hf : Continuous (fun x ↦ -p.loss x) := (Pens.continuous_loss continuous_const continuous_id).neg
  unfold pObj
  simp only [sub_eq_add_neg]
  exact (h.usc.add hl.continuousOn.upperSemicontinuousOn).add
    hf.continuousOn.upperSemicontinuousOn

end Law

lemma Good.weak [Lattice L] [OrderBot L] [TopologicalSpace L]
    {D : Deg L ℝ} (h : D.Good) : D.Weak where
  toLaw := h.toLaw
  bdd := h.bdd
  host := h.host
  usc := by
    rw [upperSemicontinuousOn_iff_preimage_Ici]
    intro b
    exact ⟨_, h.closed.preimage (continuous_id.prodMk (continuous_const (y := b))),
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩⟩

end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
open scoped Topology NNReal

variable {L ι : Type*} {D : Deg L ℝ}

lemma Feasible.restrict [LE L] (h : D.Feasible) {r : L → Prop} (ne : ∃ x, D.Reg x ∧ r x) :
    (D.restrict r).Feasible where
  nonempty := ne
  bdd := h.bdd.imp fun _ hc _ hx ↦ hc hx.1
  host := h.host.imp fun _ hu _ hx ↦ hu hx.1

lemma Weak.feasible [Lattice L] [OrderBot L] [TopologicalSpace L] (h : D.Weak) :
    D.Feasible := ⟨⟨_, h.bot⟩, h.bdd, h.host⟩

variable [ValLat L] [OrderBot L] [LenZero L] [Fintype ι]
variable {x u : L} {p q : Pens ι L} {t s c : ℝ}

private lemma gap_le_len (a b : L) : gap a b ≤ len a :=
  sub_le_self _ (LenZero.nonneg _)

lemma P_push_bot (D : Deg L ℝ) (p : Pens ι L) (w t : ℝ) :
    D.P (p.push w ⊥) t = D.P p (t - w) := by
  apply P_congr (fun _ ↦ .rfl)
  intro x _
  rw [pObj_push, gap_of_ge bot_le, LenZero.len_bot]
  simp only [pObj]
  ring

lemma Law.pObj_bot (h : D.Law) (p : Pens ι L) (t : ℝ) :
    D.pObj p t ⊥ = 0 := by simp [pObj, LenZero.len_bot, h.deg_bot]

namespace Feasible
variable (h : D.Feasible)
include h

lemma penalize (p : Pens ι L) : (D.penalize p).Feasible where
  nonempty := h.nonempty
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    obtain ⟨u, hu⟩ := h.host
    refine ⟨c + (∑ i, |p.w i|) * len u, fun x hx ↦ ?_⟩
    rw [deg_penalize, sub_eq_add_neg]
    exact add_le_add (hc hx) ((neg_le_abs _).trans (p.abs_loss_le x fun _ ↦
      (gap_le_len ..).trans (len_mono (hu hx))))
  host := h.host

lemma pObj_le_P (p : Pens ι L) (t : ℝ) (hx : D.Reg x) :
    D.pObj p t x ≤ D.P p t := by
  rw [pObj_eq_score]
  exact (h.penalize p).score_le_H _ hx

lemma P_le_iff : D.P p t ≤ c ↔ ∀ x, D.Reg x → D.pObj p t x ≤ c := by
  simp only [P, (h.penalize p).H_le_iff, reg_penalize, pObj_eq_score]

lemma lt_P_iff : c < D.P p t ↔ ∃ x, D.Reg x ∧ c < D.pObj p t x := by
  simp [← not_le, h.P_le_iff]

lemma popt_iff : D.POpt p t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.pObj p t y ≤ D.pObj p t x := by
  simp only [popt_iff_opt, (h.penalize p).opt_iff, reg_penalize, pObj_eq_score]

lemma P_nonneg (h' : D.Law) (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t := by
  simpa only [h'.pObj_bot] using h.pObj_le_P p t h'.bot

lemma monotone_P (p : Pens ι L) : Monotone (D.P p) :=
  fun _ _ hst ↦ (h.penalize p).antitone_H (neg_le_neg hst)

lemma convexOn_P (p : Pens ι L) : ConvexOn ℝ univ (D.P p) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  simpa only [P, smul_neg, ← neg_add] using
    (h.penalize p).convexOn_H.2 (mem_univ (-s)) (mem_univ (-t)) ha hb hab

lemma lipschitz_P' (p : Pens ι L) {k : ℝ≥0} (hk : ∀ x, D.Reg x → len x ≤ k) :
    LipschitzWith k (D.P p) := by
  simpa only [mul_one] using! ((h.penalize p).lipschitz_H' hk).comp LipschitzWith.id.neg

lemma lipschitz_P (p : Pens ι L) (hu : ∀ x, D.Reg x → x ≤ u) :
    LipschitzWith (len u).toNNReal (D.P p) :=
  h.lipschitz_P' p fun x hx ↦ (len_mono (hu x hx)).trans (Real.le_coe_toNNReal _)

lemma continuous_P (p : Pens ι L) : Continuous (D.P p) :=
  (h.penalize p).continuous_H.comp continuous_id.neg

section Compare

variable {κ : Type*} [Fintype κ] {q' : Pens κ L}

lemma add_P_le_iff {M : Type*} [ValLat M] [OrderBot M] [LenZero M] {E : Deg M ℝ}
    (g : E.Feasible) {r : Pens κ M} :
    D.P p t + E.P r s ≤ c ↔
      ∀ x, D.Reg x → ∀ y, E.Reg y → D.pObj p t x + E.pObj r s y ≤ c := by
  simp only [← le_sub_iff_add_le, h.P_le_iff]
  simp only [le_sub_comm (a := D.pObj _ _ _), g.P_le_iff]

lemma P_le_of_pObj (le : ∀ x, D.Reg x → D.pObj p t x ≤ D.pObj q' s x) :
    D.P p t ≤ D.P q' s :=
  h.P_le_iff.mpr fun x hx ↦ (le x hx).trans (h.pObj_le_P _ _ hx)

lemma P_le_of_loss (le : ∀ x, D.Reg x → q'.loss x ≤ p.loss x) (t : ℝ) :
    D.P p t ≤ D.P q' t :=
  h.P_le_of_pObj fun x hx ↦ sub_le_sub_left (le x hx) _

lemma sub_P_le_of_pObj (le : ∀ x, D.Reg x → D.pObj p t x - D.pObj q' s x ≤ c) :
    D.P p t - D.P q' s ≤ c :=
  sub_le_iff_le_add.mpr (h.P_le_iff.mpr fun x hx ↦ sub_le_iff_le_add.mp
    ((sub_le_sub_left (h.pObj_le_P _ _ hx) _).trans (le x hx)))

lemma sub_P_le_of_loss (le : ∀ x, D.Reg x → q'.loss x - p.loss x ≤ c) (t : ℝ) :
    D.P p t - D.P q' t ≤ c :=
  h.sub_P_le_of_pObj fun x hx ↦ by simpa only [pObj, sub_sub_sub_cancel_left] using le x hx

lemma abs_sub_P_le_of_pObj (le : ∀ x, D.Reg x → |D.pObj p t x - D.pObj q' s x| ≤ c) :
    |D.P p t - D.P q' s| ≤ c :=
  abs_sub_le_iff.mpr ⟨h.sub_P_le_of_pObj fun x hx ↦ (abs_sub_le_iff.mp (le x hx)).1,
    h.sub_P_le_of_pObj fun x hx ↦ (abs_sub_le_iff.mp (le x hx)).2⟩

lemma P_change (hp : p.Nonneg) (hw : p.w = q.w) (t : ℝ) :
    D.P q t - D.P p t ≤ ∑ i, p.w i * gap (q.tgt i) (p.tgt i) :=
  h.sub_P_le_of_loss (fun _ _ ↦ hp.loss_change hw _) t

lemma P_mono (hp : p.Nonneg) (hw : p.w = q.w) (ht : p.tgt ≤ q.tgt) (t : ℝ) :
    D.P p t ≤ D.P q t :=
  h.P_le_of_loss (fun _ _ ↦ hp.loss_ge hw ht _) t

lemma P_anti (hw : p.w ≤ q.w) (ht : p.tgt = q.tgt) (t : ℝ) :
    D.P q t ≤ D.P p t := by
  refine h.P_le_of_loss (fun x _ ↦ ?_) t
  rw [Pens.loss_eq, Pens.loss_eq, ht]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (gap_nonneg ..)

lemma P_append_le (p : Pens ι L) (hq : q'.Nonneg) (t : ℝ) :
    D.P (p.append q') t ≤ D.P p t :=
  h.P_le_of_loss (fun x _ ↦ by simp [hq.loss_nonneg]) t

lemma le_P_append (p : Pens ι L) (hq : q'.Nonneg) (t : ℝ) :
    D.P p (t - q'.mass) ≤ D.P (p.append q') t := by
  refine h.P_le_of_pObj fun x _ ↦ ?_
  have hl : q'.loss x ≤ q'.mass * len x := by
    simpa only [gap_of_ge bot_le, Pens.loss_bot, LenZero.len_bot, sub_zero] using
      hq.loss_sub_le x ⊥
  rw [pObj_append, pObj, pObj]
  linarith only [hl]

lemma P_le_H (hp : p.Nonneg) (t : ℝ) : D.P p t ≤ D.H (-t) := by
  rw [← P_empty]
  exact h.P_le_of_loss (fun x _ ↦ by simp [hp.loss_nonneg]) t

lemma H_le_P (hp : p.Nonneg) (t : ℝ) : D.H (p.mass - t) ≤ D.P p t := by
  simpa only [P_empty, neg_sub, P_append, penalize_empty] using h.le_P_append .empty hp t

variable {w : ℝ}

lemma P_push_le (p : Pens ι L) (hw : 0 ≤ w) (a : L) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P p t :=
  h.P_append_le p ((Pens.single_nonneg w a).mpr hw) t

lemma le_P_push (p : Pens ι L) (hw : 0 ≤ w) (a : L) (t : ℝ) :
    D.P p (t - w) ≤ D.P (p.push w a) t := by
  simpa only [Pens.mass_single, Pens.push] using h.le_P_append p ((Pens.single_nonneg w a).mpr hw) t

lemma P_push_change (p : Pens ι L) (hw : 0 ≤ w) (a b : L) (t : ℝ) :
    D.P (p.push w a) t - D.P (p.push w b) t ≤ w * gap a b := by
  refine h.sub_P_le_of_loss (fun x _ ↦ ?_) t
  rw [Pens.loss_push, Pens.loss_push, add_sub_add_left_eq_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (gap_triangle ..)) hw

lemma P_push_mono (p : Pens ι L) (hw : 0 ≤ w) {a b : L} (hab : a ≤ b) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P (p.push w b) t := by
  simpa [gap_of_le hab] using h.P_push_change p hw a b t

lemma P_push_anti (p : Pens ι L) {v : ℝ} (hw : v ≤ w) (a : L) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P (p.push v a) t := by
  refine h.P_anti (p := p.push v a) (q := p.push w a) ?_ rfl t
  rintro (i|_)
  · exact le_rfl
  · exact hw

end Compare

section Restrict

variable {r r' : L → Prop}

lemma P_restrict_le (ne : ∃ x, D.Reg x ∧ r x) (p : Pens ι L) (t : ℝ) :
    (D.restrict r).P p t ≤ D.P p t :=
  (h.restrict ne).P_le_iff.mpr fun _ hx ↦ h.pObj_le_P _ _ hx.1

lemma P_restrict_mono (ne : ∃ x, D.Reg x ∧ r x)
    (le : ∀ x, D.Reg x → r x → r' x) (p : Pens ι L) (t : ℝ) :
    (D.restrict r).P p t ≤ (D.restrict r').P p t := by
  have g := h.restrict (r := r') (ne.imp fun _ hw ↦ ⟨hw.1, le _ hw.1 hw.2⟩)
  exact (h.restrict ne).P_le_iff.mpr fun _ hx ↦ g.pObj_le_P _ _ ⟨hx.1, le _ hx.1 hx.2⟩

lemma P_restrict_opt (hx : D.POpt p t x) (hr : r x) :
    (D.restrict r).P p t = D.P p t := by
  have ne : ∃ x, D.Reg x ∧ r x := ⟨x, hx.1, hr⟩
  apply (h.P_restrict_le ne p t).antisymm
  exact hx.2 ▸ (h.restrict ne).pObj_le_P p t ⟨hx.1, hr⟩

lemma pObj_le_P_restrict (p : Pens ι L) (t : ℝ) (hx : D.Reg x) (hr : r x) :
    D.pObj p t x ≤ (D.restrict r).P p t :=
  (h.restrict (r := r) ⟨x, hx, hr⟩).pObj_le_P p t ⟨hx, hr⟩

lemma P_restrict_le_iff (ne : ∃ x, D.Reg x ∧ r x) :
    (D.restrict r).P p t ≤ c ↔ ∀ x, D.Reg x → r x → D.pObj p t x ≤ c := by
  rw [(h.restrict ne).P_le_iff]
  exact forall_congr' fun _ ↦ and_imp

lemma lt_P_restrict_iff (ne : ∃ x, D.Reg x ∧ r x) :
    c < (D.restrict r).P p t ↔ ∃ x, D.Reg x ∧ r x ∧ c < D.pObj p t x := by
  simp [← not_le, h.P_restrict_le_iff ne]

end Restrict

lemma abs_P_sub_P_le {R : ℝ} (hR : ∀ x, D.Reg x → len x ≤ R)
    (p q : Pens ι L) (s t : ℝ) :
    |D.P p s - D.P q t| ≤
      |s - t| * R + ∑ i, (|p.w i| * d1 (p.tgt i) (q.tgt i) + |p.w i - q.w i| * R) := by
  refine h.abs_sub_P_le_of_pObj fun x hx ↦ ?_
  rw [pObj, pObj, sub_sub_sub_comm, add_sub_add_left_eq_sub, ← sub_mul]
  refine (abs_sub ..).trans (add_le_add ?_ (p.abs_loss_sub_le q x fun _ ↦
    (gap_le_len ..).trans (hR x hx)))
  rw [abs_mul, abs_of_nonneg (LenZero.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hR x hx) (abs_nonneg _)

variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L] {α : Type*}

lemma tendsto_P {l : Filter α} {f : α → Pens ι L} {g : α → ℝ}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ D.P (f i) (g i)) l (𝓝 (D.P p t)) := by
  obtain ⟨u, hu⟩ := h.host
  let r : Pens ι L × ℝ → ℝ := fun z ↦
    |z.2 - t| * len u +
      ∑ i, (|z.1.w i| * d1 (z.1.tgt i) (p.tgt i) + |z.1.w i - p.w i| * len u)
  have hr : Continuous r := by
    have cw (i) : Continuous (fun z : Pens ι L × ℝ ↦ z.1.w i) := (continuous_apply i).comp (Pens.continuous_w.comp continuous_fst)
    have ct (i) : Continuous (fun z : Pens ι L × ℝ ↦ z.1.tgt i) := (continuous_apply i).comp (Pens.continuous_tgt.comp continuous_fst)
    have hsum : Continuous (fun z : Pens ι L × ℝ ↦ ∑ i, (|z.1.w i| * d1 (z.1.tgt i) (p.tgt i) + |z.1.w i - p.w i| * len u)) := by
      classical
      have hsub : ∀ s : Finset ι, Continuous (fun z : Pens ι L × ℝ ↦ ∑ i ∈ s, (|z.1.w i| * d1 (z.1.tgt i) (p.tgt i) + |z.1.w i - p.w i| * len u)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (((cw i).abs.mul (continuous_d1.comp ((ct i).prodMk continuous_const))).add (((cw i).sub continuous_const).abs.mul continuous_const)).add ih
      exact hsub Finset.univ
    exact ((continuous_snd.sub continuous_const).abs.mul continuous_const).add hsum
  have hz : r (p, t) = 0 := by simp [r]
  rw [tendsto_iff_dist_tendsto_zero]
  have tend : Tendsto (fun i ↦ r (f i, g i)) l (𝓝 0) := by
    rw [← hz]
    exact (hr.tendsto _).comp (hf.prodMk_nhds hg)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) tend
  rw [Real.dist_eq]
  exact h.abs_P_sub_P_le (fun _ hx ↦ len_mono (hu hx)) _ _ _ _

lemma continuous_P' [TopologicalSpace α] {f : α → Pens ι L} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i ↦ D.P (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i ↦ h.tendsto_P (hf.tendsto i) (hg.tendsto i)

end Feasible

variable [TopologicalSpace L]
namespace Good
variable (h : D.Good)
include h

lemma pObj_le_P (p : Pens ι L) (t : ℝ) (hx : D.Reg x) :
    D.pObj p t x ≤ D.P p t := h.feasible.pObj_le_P p t hx

lemma P_le_iff : D.P p t ≤ c ↔ ∀ x, D.Reg x → D.pObj p t x ≤ c :=
  h.feasible.P_le_iff

lemma lt_P_iff : c < D.P p t ↔ ∃ x, D.Reg x ∧ c < D.pObj p t x :=
  h.feasible.lt_P_iff

lemma popt_iff : D.POpt p t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.pObj p t y ≤ D.pObj p t x :=
  h.feasible.popt_iff

lemma P_nonneg (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t := h.feasible.P_nonneg h.toLaw p t

lemma monotone_P (p : Pens ι L) : Monotone (D.P p) := h.feasible.monotone_P p

lemma convexOn_P (p : Pens ι L) : ConvexOn ℝ univ (D.P p) := h.feasible.convexOn_P p

lemma continuous_P (p : Pens ι L) : Continuous (D.P p) := h.feasible.continuous_P p

variable [ContinuousInf L] [ContinuousLen L] {α : Type*}

lemma tendsto_P {l : Filter α} {f : α → Pens ι L} {g : α → ℝ}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ D.P (f i) (g i)) l (𝓝 (D.P p t)) := h.feasible.tendsto_P hf hg

lemma continuous_P' [TopologicalSpace α] {f : α → Pens ι L} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i ↦ D.P (f i) (g i)) := h.feasible.continuous_P' hf hg

omit [LenZero L] in
lemma closed_pObj :
    IsClosed {z : Pens ι L × ℝ × L × ℝ |
      D.Reg z.2.2.1 ∧ z.2.2.2 ≤ D.pObj z.1 z.2.1 z.2.2.1} := by
  have c : Continuous (fun z : Pens ι L × ℝ × L × ℝ ↦
      (z.2.2.1, z.2.2.2 + z.1.loss z.2.2.1 - z.2.1 * len z.2.2.1)) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (((continuous_snd.comp (continuous_snd.comp continuous_snd)).add
        (Pens.continuous_loss continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd)))).sub
        ((continuous_fst.comp continuous_snd).mul (continuous_len.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
  simp only [pObj, le_sub_iff_add_le, ← sub_le_iff_le_add]
  exact h.closed.preimage c

omit [LenZero L] in
lemma usc_pObj {l : Filter α} [l.NeBot] {f : α → Pens ι L} {g : α → ℝ}
    {z : α → L} {v : α → ℝ}
    (tf : Tendsto f l (𝓝 p)) (tg : Tendsto g l (𝓝 t)) (tz : Tendsto z l (𝓝 x))
    (tv : Tendsto v l (𝓝 c))
    (hz : ∀ᶠ i in l, D.Reg (z i) ∧ v i ≤ D.pObj (f i) (g i) (z i)) :
    D.Reg x ∧ c ≤ D.pObj p t x :=
  h.closed_pObj.mem_of_tendsto
    (tf.prodMk_nhds (tg.prodMk_nhds (tz.prodMk_nhds tv))) hz

lemma isClosed_popt :
    IsClosed {z : Pens ι L × ℝ × L | D.POpt z.1 z.2.1 z.2.2} := by
  have c : Continuous (fun z : Pens ι L × ℝ × L ↦
      (z.1, z.2.1, z.2.2, D.P z.1 z.2.1)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
      (h.continuous_P' continuous_fst continuous_snd.fst)))
  convert h.closed_pObj.preimage c using 1
  ext z
  change _ ∧ _ ↔ _ ∧ _
  exact and_congr_right fun hx ↦ (h.pObj_le_P _ _ hx).ge_iff_eq.symm

lemma popt_limit {l : Filter α} [l.NeBot] {f : α → Pens ι L} {g : α → ℝ}
    {z : α → L}
    (tf : Tendsto f l (𝓝 p)) (tg : Tendsto g l (𝓝 t)) (tz : Tendsto z l (𝓝 x))
    (hz : ∀ᶠ i in l, D.POpt (f i) (g i) (z i)) :
    D.POpt p t x :=
  h.isClosed_popt.mem_of_tendsto (tf.prodMk_nhds (tg.prodMk_nhds tz)) hz

end Good

lemma FullOn.lipschitz_P (h : D.FullOn u) (p : Pens ι L) :
    LipschitzWith (len u).toNNReal (D.P p) :=
  h.feasible.lipschitz_P p fun _ ↦ h.le

lemma Weak.P_nonneg (h : D.Weak) (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t :=
  h.feasible.P_nonneg h.toLaw p t

end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
open scoped Topology DistRank

variable {L ι : Type*} [Fintype ι] {D : Deg L ℝ}

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

lemma Weak.sortable (h : D.Weak) : D.Sortable where
  toFeasible := h.feasible
  sup := h.sup
  inf := h.inf
  supermod := h.supermod

lemma Weak.relativeLaw (h : D.Weak) : D.RelativeLaw :=
  ⟨h.sortable, h.usc⟩

end

variable [ValLat L] {p : Pens ι L} {x y : L} {s t : ℝ}

@[simp] lemma PHi_empty (D : Deg L ℝ) [Nonempty L] (t : ℝ) :
    D.PHi .empty t = D.hi (-t) := by simp [PHi]

@[simp] lemma PLo_empty (D : Deg L ℝ) [Nonempty L] (t : ℝ) :
    D.PLo .empty t = D.lo (-t) := by simp [PLo]

@[simp] lemma POpt_empty (D : Deg L ℝ) (t : ℝ) :
    D.POpt .empty t = D.Opt (-t) := by ext; simp [popt_iff_opt]

lemma POpt.toOpt (hx : D.POpt p t x) : (D.penalize p).Opt (-t) x :=
  (popt_iff_opt ..).mp hx

lemma POpt.reg (hx : D.POpt p t x) : D.Reg x := hx.1

lemma POpt.eq (hx : D.POpt p t x) : D.pObj p t x = D.P p t := hx.2

lemma Sortable.penalize (h : D.Sortable) (hp : p.Nonneg) :
    (D.penalize p).Sortable :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

section
variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L]

lemma ClosedLaw.penalize (h : D.ClosedLaw) (hp : p.Nonneg) :
    (D.penalize p).ClosedLaw :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    (Pens.continuous_loss continuous_const continuous_id).neg ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

lemma RelativeLaw.penalize (h : D.RelativeLaw) (hp : p.Nonneg) :
    (D.penalize p).RelativeLaw :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    (Pens.continuous_loss continuous_const continuous_id).neg ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

end

variable [OrderBot L] [LenZero L]

lemma Feasible.pObj_le_of_popt (h : D.Feasible) (hx : D.POpt p t x) (hy : D.Reg y) :
    D.pObj p t y ≤ D.pObj p t x :=
  (h.popt_iff.mp hx).2 _ hy

lemma Feasible.tangent_pObj (h : D.Feasible) (hx : D.Reg x) (p : Pens ι L) (s t : ℝ) :
    D.pObj p s x + (t-s) * len x ≤ D.P p t := by
  apply le_trans _ (h.pObj_le_P p t hx)
  exact le_of_eq (by unfold pObj; ring)

lemma Feasible.tangent_popt (h : D.Feasible) (hx : D.POpt p s x) (t : ℝ) :
    D.P p s + (t-s) * len x ≤ D.P p t :=
  hx.eq ▸ h.tangent_pObj hx.reg p s t

namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg)
include h hp

lemma d1_le_P (hx : D.Reg x) (hy : D.Reg y) (t a : ℝ) :
    a * d1 x y ≤ D.P p (t+a) + D.P p (t-a) - (D.pObj p t x + D.pObj p t y) := by
  rw [add_comm (D.P ..), P, P, pObj_eq_score, pObj_eq_score,
    show -(t-a) = -t+a by ring, show -(t+a) = -t-a by ring]
  exact (h.penalize hp).d1_le hx hy (-t) a

lemma stable_P (hd : DifferentiableAt ℝ (D.P p) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x y⦄, D.Reg x → D.Reg y →
      D.P p t - D.pObj p t x ≤ δ → D.P p t - D.pObj p t y ≤ δ → d1 x y < ε := by
  simp only [P, pObj_eq_score]
  exact (h.penalize hp).stable (differentiableAt_comp_neg.mp hd) hε

lemma popt_unique [Strict L] (hd : DifferentiableAt ℝ (D.P p) t)
    (hx : D.POpt p t x) (hy : D.POpt p t y) : x = y :=
  (h.penalize hp).opt_unique (differentiableAt_comp_neg.mp hd) hx.toOpt hy.toOpt

 
lemma P_le_of_mod {κ : Type*} [Fintype κ] {q : Pens κ L} {a : ℝ}
    (hx : D.Reg x)
    (lip : ∀ y, D.Reg y →
      D.pObj q s y - D.pObj p t y ≤ D.pObj q s x - D.pObj p t x + a * d1 x y) :
    D.P q s - D.pObj q s x ≤ D.P p (t+a) + D.P p (t-a) - 2 * D.pObj p t x := by
  rw [sub_le_iff_le_add, h.P_le_iff]
  intro y hy
  linear_combination lip y hy + h.d1_le_P hp hx hy t a

lemma P_append_approx {κ : Type*} [Fintype κ] {q : Pens κ L}
    (hx : D.POpt p t x) (hq : q.Nonneg) :
    |D.P (p.append q) t - (D.P p t - q.loss x)| ≤
      D.P p (t+q.mass) + D.P p (t-q.mass) - 2 * D.P p t := by
  rw [← hx.eq, ← pObj_append,
    abs_of_nonneg (sub_nonneg.mpr (h.pObj_le_P _ _ hx.reg))]
  refine h.P_le_of_mod hp hx.reg fun y _ => ?_
  rw [pObj_append, pObj_append]
  linear_combination (hq.loss_sub_le x y).trans
    (mul_le_mul_of_nonneg_left (gap_le_d1 ..) hq.mass_nonneg)

lemma P_push_approx (hx : D.POpt p t x) {w : ℝ} (hw : 0 ≤ w) (z : L) :
    |D.P (p.push w z) t - (D.P p t - w * gap x z)| ≤
      D.P p (t+w) + D.P p (t-w) - 2 * D.P p t := by
  simpa only [Pens.push, Pens.loss_single, Pens.mass_single] using
    h.P_append_approx hp hx ((Pens.single_nonneg w z).mpr hw)

 
lemma P_push_small (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ z,
      |D.P (p.push w z) t - (D.P p t - w * gap x z)| < ε * w := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_second_diff hd).eventually (gt_mem_nhds hε)] with w hw he z
  replace hw : 0 < w := hw
  exact lt_of_le_of_lt (h.P_push_approx hp hx hw.le z) ((div_lt_iff₀ hw).mp he)

lemma P_push_deriv (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x) (z : L) :
    Tendsto (fun w => (D.P p t - D.P (p.push w z) t) / w) (𝓝[>] (0 : ℝ)) (𝓝 (gap x z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, h.P_push_small hp hd hx hε] with w hw he
  replace hw : 0 < w := hw
  rw [Real.dist_eq, abs_sub_comm, sub_div' hw.ne', abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  rw [show gap x z * w - (D.P p t - D.P (p.push w z) t) =
      D.P (p.push w z) t - (D.P p t - w * gap x z) by ring]
  exact he z

end Sortable

variable [MetricSpace L] [DistRank L] [IicComplete L]
variable {ι' : Type*} {l : Filter ι'} {z : ι' → ℝ} {w : ι' → L}

private lemma reflect_deriv {f : ℝ → ℝ} {v t : ℝ} {s s' : Set ℝ}
    (h : HasDerivWithinAt f (-v) s' (-t)) (hm : MapsTo Neg.neg s s') :
    HasDerivWithinAt (fun x => f (-x)) v s t := by
  simpa only [neg_mul_neg, mul_one] using!
    h.comp t (hasDerivAt_id' t).neg.hasDerivWithinAt hm

namespace ClosedLaw
variable (h : D.ClosedLaw) (hp : p.Nonneg)
include h hp

lemma PHi_opt (t : ℝ) : D.POpt p t (D.PHi p t) :=
  (popt_iff_opt ..).mpr ((h.penalize hp).hi_opt _)

lemma PHi_reg (t : ℝ) : D.Reg (D.PHi p t) :=
  (h.PHi_opt hp t).reg

lemma le_PHi (hx : D.POpt p t x) : x ≤ D.PHi p t :=
  (h.penalize hp).le_hi hx.toOpt

lemma monotone_PHi : Monotone (D.PHi p) :=
  fun _ _ le => (h.penalize hp).antitone_hi (neg_le_neg le)

lemma popt_right (tz : Tendsto z l (𝓝[>] t)) (hw : ∀ᶠ i in l, D.POpt p (z i) (w i)) :
    Tendsto w l (𝓝 (D.PHi p t)) :=
  (h.penalize hp).opt_left (tendsto_neg_nhdsGT.comp tz) (hw.mono fun _ hi => hi.toOpt)

lemma hasDerivWithinAt_P_right (t : ℝ) :
    HasDerivWithinAt (D.P p) (len (D.PHi p t)) (Ioi t) t :=
  reflect_deriv ((h.penalize hp).hasDerivWithinAt_H_left (-t)) fun y hy => neg_lt_neg (show t < y from hy)

lemma PLo_opt (t : ℝ) : D.POpt p t (D.PLo p t) :=
  (popt_iff_opt ..).mpr ((h.penalize hp).lo_opt _)

lemma PLo_reg (t : ℝ) : D.Reg (D.PLo p t) :=
  (h.PLo_opt hp t).reg

lemma PLo_le (hx : D.POpt p t x) : D.PLo p t ≤ x :=
  (h.penalize hp).lo_le hx.toOpt

lemma monotone_PLo : Monotone (D.PLo p) :=
  fun _ _ le => (h.penalize hp).antitone_lo (neg_le_neg le)

lemma popt_left (tz : Tendsto z l (𝓝[<] t)) (hw : ∀ᶠ i in l, D.POpt p (z i) (w i)) :
    Tendsto w l (𝓝 (D.PLo p t)) :=
  (h.penalize hp).opt_right (tendsto_neg_nhdsLT.comp tz) (hw.mono fun _ lo => lo.toOpt)

lemma hasDerivWithinAt_P_left (t : ℝ) :
    HasDerivWithinAt (D.P p) (len (D.PLo p t)) (Iio t) t :=
  reflect_deriv ((h.penalize hp).hasDerivWithinAt_H_right (-t)) fun y hy => neg_lt_neg (show y < t from hy)

lemma PLo_le_PHi (t : ℝ) : D.PLo p t ≤ D.PHi p t := h.PLo_le hp (h.PHi_opt hp t)

lemma differentiableAt_P_iff :
    DifferentiableAt ℝ (D.P p) t ↔ D.PHi p t = D.PLo p t :=
  differentiableAt_comp_neg.trans (h.penalize hp).differentiableAt_H_iff

lemma hasDerivAt_P (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x) :
    HasDerivAt (D.P p) (len x) t := by
  rw [← hasDerivWithinAt_univ]
  refine reflect_deriv (s' := univ) ?_ (mapsTo_univ ..)
  exact ((h.penalize hp).hasDerivAt_H (differentiableAt_comp_neg.mp hd) hx.toOpt).hasDerivWithinAt

lemma near_popt (hd : DifferentiableAt ℝ (D.P p) t)
    (hw : ∀ᶠ i in l, D.Reg (w i))
    (ht : Tendsto (fun i => D.pObj p t (w i)) l (𝓝 (D.P p t))) :
    Tendsto w l (𝓝 (D.PHi p t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, near⟩ := h.stable_P hp hd hε
  filter_upwards [hw, ht.eventually (lt_mem_nhds (sub_lt_self _ hδ))] with i hi ho
  rw [DistRank.eq]
  exact near hi (h.PHi_reg hp t) (sub_le_comm.mp ho.le) (by rw [(h.PHi_opt hp t).eq]; simpa using hδ.le)

 
lemma popt_mem (c : Set L) (hc : IsClosed c)
    (hd : ∀ t, DifferentiableAt ℝ (D.P p) t → D.PHi p t ∈ c)
    (t : ℝ) : D.PHi p t ∈ c ∧ D.PLo p t ∈ c := by
  have d := dense_diff (h.convexOn_P p)
  constructor
  · refine hc.mem_of_frequently_of_tendsto (f := D.PHi p) ?_
      (h.popt_right hp tendsto_id (Eventually.of_forall fun x => h.PHi_opt hp x))
    intro n
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp n
    obtain ⟨x, dx, hx⟩ := d.exists_between (show t < u from hu)
    exact hu' hx (hd x dx)
  · refine hc.mem_of_frequently_of_tendsto (f := D.PHi p) ?_
      (h.popt_left hp tendsto_id (Eventually.of_forall fun x => h.PHi_opt hp x))
    intro n
    obtain ⟨u, hu, hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp n
    obtain ⟨x, dx, hx⟩ := d.exists_between (show u < t from hu)
    exact hu' hx (hd x dx)

end ClosedLaw
end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.ScoreCover --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {L M : Type*}

section
variable [Len L] [Len M]

 
structure ScoreCover (D : Deg L ℝ) (E : Deg M ℝ)
    (f : L → M) (t u a b : ℝ) : Prop where
  pos : 0 < a
  reg {x} : D.Reg x → E.Reg (f x)
  onto {y} : E.Reg y → ∃ x, D.Reg x ∧ f x = y
  score {x} : D.Reg x → E.score u (f x) = a * D.score t x + b

end

namespace ScoreCover
variable [ValLat L] [OrderBot L] [LenZero L]
variable {D : Deg L ℝ} {E : Deg M ℝ} {f : L → M}
variable {t u a b : ℝ}

section
variable [Len M] (h : D.ScoreCover E f t u a b) (hd : D.Feasible)
include h hd

lemma H : E.H u = a * D.H t + b := by
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h.onto hy
      rw [h.score hx]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hd.score_le_H t hx) h.pos.le) _
    · intro y hy
      rw [← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ h.pos]
      apply hd.H_le_iff.mpr
      intro x hx
      rw [le_div_iff₀ h.pos, le_sub_iff_add_le, mul_comm, ← h.score hx]
      exact hy ⟨_,h.reg hx,rfl⟩
  · obtain ⟨x,hx⟩ := hd.nonempty
    exact ⟨_,_,h.reg hx,rfl⟩

lemma opt_iff {x} (hx : D.Reg x) : D.Opt t x ↔ E.Opt u (f x) := by
  simp [Opt, hx, h.reg hx, h.score hx, h.H hd, h.pos.ne']

lemma opt {x} (hx : D.Opt t x) : E.Opt u (f x) := (h.opt_iff hd hx.1).mp hx

lemma onto_opt {y} (hy : E.Opt u y) : ∃ x, D.Opt t x ∧ f x = y := by
  obtain ⟨x,hx,rfl⟩ := h.onto hy.1
  exact ⟨_,(h.opt_iff hd hx).mpr hy,rfl⟩

end

end ScoreCover

variable [ValLat M] [Strict M] [Nonempty M]
variable {E : Deg M ℝ} {u : ℝ}

lemma hi_of_max {x} (hx : E.Opt u x) (hm : ∀ y, E.Opt u y → y ≤ x) :
    E.hi u = x := by
  have e : ∃ z, E.Opt u z ∧ ∀ y, E.Opt u y → len y ≤ len z :=
    ⟨_, hx, fun _ hy => len_mono (hm _ hy)⟩
  obtain ⟨h, h'⟩ := Classical.epsilon_spec e
  by_contra ne
  exact (Strict.strictMono_len (lt_of_le_of_ne (hm _ h) ne)).not_ge (h' _ hx)

lemma lo_of_min {x} (hx : E.Opt u x) (hm : ∀ y, E.Opt u y → x ≤ y) :
    E.lo u = x := by
  have e : ∃ z, E.Opt u z ∧ ∀ y, E.Opt u y → len z ≤ len y :=
    ⟨_, hx, fun _ hy => len_mono (hm _ hy)⟩
  obtain ⟨h, h'⟩ := Classical.epsilon_spec e
  by_contra ne
  exact (Strict.strictMono_len (lt_of_le_of_ne (hm _ h) (Ne.symm ne))).not_ge (h' _ hx)

namespace ScoreCover
variable [ValLat L] [OrderBot L] [LenZero L] [MetricSpace L] [DistRank L] [IicComplete L]
variable {D : Deg L ℝ} {f : L → M} {t a b : ℝ}
variable (h : D.ScoreCover E f t u a b) (hd : D.ClosedLaw)
include h hd

lemma hi (hf : MonotoneOn f {x | D.Reg x}) : E.hi u = f (D.hi t) := by
  apply hi_of_max (h.opt hd.toFeasible (hd.hi_opt t))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.onto_opt hd.toFeasible hy
  exact hf hx.1 (hd.hi_reg t) (hd.le_hi hx)

lemma lo (hf : MonotoneOn f {x | D.Reg x}) : E.lo u = f (D.lo t) := by
  apply lo_of_min (h.opt hd.toFeasible (hd.lo_opt t))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.onto_opt hd.toFeasible hy
  exact hf (hd.lo_reg t) hx.1 (hd.lo_le hx)

end ScoreCover

end Conjectures.Bsd.SeedC03.Deg

end
