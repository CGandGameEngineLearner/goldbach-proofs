import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore

/-!
Auto-ported bundle `M04_CatExtra` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Ob

variable {C : Sheet} [C.Tensor]

 
def Invertible (X : C.Ob) : Prop :=
  ∃ Y : C.Ob, ∃ f : C.Arr, ((Arr.On (f) (X*Y) (1))) ∧ f.Iso

 
def cross [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V

variable [C.Tag]

 
inductive Colors : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → Colors (X.tag r) s
  | one (s) : Colors 1 s
  | of_zero (h : (0 : C.Ob).Central) (s) : Colors 0 s
  | mul {X Y s} : Colors X s → Colors Y s → Colors (X*Y) s

@[simp] theorem colors_one (s : Set ℝ) : Colors (1 : C.Ob) s := .one s

@[simp] theorem colors_zero [C.Ab] [C.StrictZero] (s : Set ℝ) : Colors (0 : C.Ob) s :=
  .of_zero central_zero s

@[simp] theorem colors_tag (X : C.Ob) (r : ℝ) : (X.tag r).Colors {r} :=
  .tag _ (Set.mem_singleton _)

variable {X Y : C.Ob} {s t : Set ℝ}

theorem Colors.mono (p : X.Colors s) (h : s ⊆ t) : X.Colors t := by
  induction p with
  | tag X hr => exact .tag _ (h hr)
  | one => exact .one _
  | of_zero e => exact .of_zero e _
  | mul _ _ ihx ihy => exact .mul (ihx h) (ihy h)

theorem Colors.mul_union (p : X.Colors s) (q : Y.Colors t) :
    (X*Y).Colors (s ∪ t) :=
  .mul (p.mono Set.subset_union_left) (q.mono Set.subset_union_right)

theorem Colors.apart_tag (p : X.Colors s) (Y : C.Ob) {r : ℝ} (hr : r ∉ s) :
    X.Apart (Y.tag r) := by
  induction p with
  | tag X hr' => exact tag_apart X Y fun h => hr (h ▸ hr')
  | one => exact one_apart _
  | of_zero e => exact e _
  | mul _ _ ihx ihy => exact (ihx hr).mul_left (ihy hr)

theorem Colors.apart (p : X.Colors s) (q : Y.Colors t) (h : Disjoint s t) :
    X.Apart Y := by
  induction q with
  | tag Y hr => exact p.apart_tag Y (fun hr' => Set.disjoint_left.mp h hr' hr)
  | one => exact apart_one _
  | of_zero e => exact (e X).symm
  | mul _ _ ihx ihy => exact (ihx h).mul_right (ihy h)

theorem Colors.central (p : X.Colors ∅) : X.Central := by
  generalize hs : (∅ : Set ℝ) = s at p
  induction p with
  | tag X hr => rw [←hs] at hr; cases hr
  | one => exact central_one
  | of_zero e => exact e
  | mul _ _ ihx ihy => exact (ihx hs).mul (ihy hs)

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.RectTemplate --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
structure RectTemplate (C : Sheet) [C.Tensor] where
  op : C.Ob → C.Ob → C.Cut → C.Cut → C.Cut
  unit {X : C.Ob} {U : C.Cut} : U ≤ X.full → op X 1 U (1 : C.Ob).full = U
  assoc {X Y Z : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ Y.full → W ≤ Z.full →
    op (X*Y) Z (op X Y U V) W = op X (Y*Z) U (op Y Z V W)
  full (X Y) : op X Y X.full Y.full = (X*Y).full
  sup {X Y : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ X.full → W ≤ Y.full →
    op X Y (U ⊔ V) W = op X Y U W ⊔ op X Y V W
  map {f g : C.Arr} {U V : C.Cut} :
    U ≤ f.src.full → V ≤ g.src.full →
    (f*g).map (op f.src g.src U V) = op f.tgt g.tgt (f.map U) (g.map V)
  swap {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → (X.swap Y).map (op X Y U V) = op Y X V U

namespace RectTemplate
open Ob Arr Cut

variable {C : Sheet} [C.Tensor]
  (t : C.RectTemplate)
  {X Y : C.Ob} {U V W : C.Cut}

theorem le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.op X Y U V ≤ (X*Y).full := by
  rw [← t.swap hv hu, ← tgt_swap Y X]
  exact map_le_full ..

theorem unit_left (hu : U ≤ X.full) : t.op 1 X (1 : C.Ob).full U = U := by
  rw [← t.swap hu le_rfl, t.unit hu, swap_one_right, map_id, inf_of_le_left hu]

theorem bot_left (X : C.Ob) (hv : V ≤ Y.full) : t.op X Y ⊥ V = ⊥ := by
  have h := t.map (f := X.zero X) (g := Y.id) bot_le hv
  rw [zero_mul_arr, map_zero_arr, map_zero_arr, map_id, inf_of_le_left hv] at h
  exact h.symm

theorem bot_right (hu : U ≤ X.full) (Y : C.Ob) : t.op X Y U ⊥ = ⊥ := by
  rw [← t.swap bot_le hu, t.bot_left _ hu, map_bot]

theorem sup_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    t.op X Y U (V ⊔ W) = t.op X Y U V ⊔ t.op X Y U W := by
  rw [← t.swap (sup_le hv hw) hu, t.sup hv hw hu, map_sup, t.swap hv hu, t.swap hw hu]

def product (U V : C.Cut) : C.Cut :=
  extend (fun X P => extend (fun Y Q => t.op X Y P Q) V) U

private theorem extend_bot_left (V : C.Cut) (X : C.Ob) :
    extend (fun Y Q => t.op X Y ⊥ Q) V = ⊥ := by
  apply bot_unique
  exact Finset.sup_le fun Y _ => (t.bot_left X (Y := Y) inf_le_right).le

theorem product_le :
    t.product U V ≤ W ↔
    ∀ X Y, t.op X Y (U ⊓ X.full) (V ⊓ Y.full) ≤ W := by
  rw [product, extend_le _ (t.extend_bot_left V)]
  apply forall_congr'
  intro X
  exact extend_le _ (t.bot_right inf_le_right)

theorem product_single (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.product U V = t.op X Y U V := by
  rw [product, extend_single _ (t.extend_bot_left V) X hu]
  exact extend_single _ (t.bot_right hu) Y hv

theorem bot_product (V : C.Cut) : t.product ⊥ V = ⊥ := extend_bot _

theorem product_bot (U : C.Cut) : t.product U ⊥ = ⊥ := by
  apply bot_unique
  rw [product_le]
  intro X Y
  rw [bot_inf_eq, t.bot_right inf_le_right]

theorem sup_product (U V W : C.Cut) :
    t.product (U ⊔ V) W = t.product U W ⊔ t.product V W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_sup (U V W : C.Cut) :
    t.product U (V ⊔ W) = t.product U V ⊔ t.product U W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup_right inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_assoc (U V W : C.Cut) :
    t.product (t.product U V) W = t.product U (t.product V W) := by
  induction U using induction_sup with
  | sup _ _ ih₁ ih₂ => rw [sup_product, sup_product, sup_product, ih₁, ih₂]
  | single X U hu =>
    induction V using induction_sup with
    | sup _ _ ih₁ ih₂ =>
      rw [product_sup, sup_product, sup_product, product_sup, ih₁, ih₂]
    | single Y V hv =>
      induction W using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, product_sup, product_sup, ih₁, ih₂]
      | single Z W hw =>
        rw [t.product_single hu hv, t.product_single hv hw,
            t.product_single (t.le_full hu hv) hw,
            t.product_single hu (t.le_full hv hw), t.assoc hu hv hw]

def rectangle : C.Rectangle where
  cutMonoid := {
    mul := t.product
    one := (1 : C.Ob).full
    mul_assoc := t.product_assoc
    one_mul := by
      intro U
      change t.product (1 : C.Ob).full U = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single le_rfl hu, t.unit_left hu]
    mul_one := by
      intro U
      change t.product U (1 : C.Ob).full = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [sup_product, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single hu le_rfl, t.unit hu]
  }
  full_one := rfl
  full_mul X Y := by
    change _ = t.product X.full Y.full
    rw [t.product_single le_rfl le_rfl, t.full]
  bot_mul := t.bot_product
  mul_bot := t.product_bot
  sup_mul := t.sup_product
  mul_sup := t.product_sup
  map_mul {f g U V} hu hv := by
    change (f*g).map (t.product U V) = t.product (f.map U) (g.map V)
    rw [t.product_single hu hv, t.product_single (map_le_full ..) (map_le_full ..), t.map hu hv]
  map_swap {X Y U V} hu hv := by
    change (X.swap Y).map (t.product U V) = t.product V U
    rw [t.product_single hu hv, t.product_single hv hu, t.swap hu hv]

theorem mul_eq (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    letI := t.rectangle
    U * V = t.op X Y U V :=
  t.product_single hu hv

end RectTemplate
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Meets --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Set Function

variable {α : Type*} {ι κ : Sort*}

def meets [InfSet α] (x : α) (f : ι → α) : α := sInf (insert x (range f))

variable [ConditionallyCompleteLattice α] [OrderBot α] {x y z : α} {f g : ι → α}

theorem isGLB_meets (x : α) (f : ι → α) :
    IsGLB (insert x (range f)) (meets x f) :=
  isGLB_csInf (insert_nonempty ..)

theorem meets_le_self (x : α) (f : ι → α) : meets x f ≤ x :=
  (isGLB_meets x f).1 (mem_insert ..)

theorem meets_le (x : α) (f : ι → α) (i : ι) : meets x f ≤ f i :=
  (isGLB_meets x f).1 (Or.inr (mem_range_self ..))

theorem le_meets (h : y ≤ x) (hf : ∀ i, y ≤ f i) : y ≤ meets x f :=
  (isGLB_meets x f).2 (by rintro _ (rfl | ⟨i, rfl⟩); exact h; exact hf i)

@[simp]
theorem le_meets_iff : y ≤ meets x f ↔ y ≤ x ∧ ∀ i, y ≤ f i :=
  ⟨fun h => ⟨h.trans (meets_le_self ..), fun i => h.trans (meets_le _ _ i)⟩,
   fun h => le_meets h.1 h.2⟩

theorem meets_mono (h : x ≤ y) (hf : ∀ i, f i ≤ g i) : meets x f ≤ meets y g :=
  le_meets ((meets_le_self x f).trans h) (fun i => (meets_le x f i).trans (hf i))

theorem meets_eq [Nonempty ι] (x : α) (f : ι → α) : meets x f = x ⊓ ⨅ i, f i :=
  eq_of_forall_le_iff (fun z => by rw [le_meets_iff, le_inf_iff, le_ciInf_iff (by bddDefault)])

@[simp] theorem meets_bot (f : ι → α) : meets ⊥ f = ⊥ :=
  eq_bot_iff.mpr (meets_le_self ..)

@[simp] theorem meets_empty [IsEmpty ι] (x : α) (f : ι → α) : meets x f = x :=
  eq_of_forall_le_iff (by simp)

@[simp] theorem meets_const [Nonempty ι] (x y : α) : meets x (fun _ : ι => y) = x ⊓ y :=
  eq_of_forall_le_iff (by simp)

theorem meets_comp_surjective (x : α) (f : ι → α) {p : κ → ι} (hp : Surjective p) :
    meets x (fun i => f (p i)) = meets x f :=
  eq_of_forall_le_iff (fun z => by
    rw [le_meets_iff, le_meets_iff]
    exact and_congr_right fun _ => (hp.forall (p := fun i => z ≤ f i)).symm)

theorem meets_inf_left (x y : α) (f : ι → α) :
    meets (x ⊓ y) f = x ⊓ meets y f :=
  eq_of_forall_le_iff (by simp [and_assoc])

theorem meets_inf_meets (x y : α) (f g : ι → α) :
    meets x f ⊓ meets y g = meets (x ⊓ y) (fun i => f i ⊓ g i) :=
  eq_of_forall_le_iff (by simp [forall_and, and_assoc, and_left_comm])

theorem meets_inf (x : α) (f g : ι → α) :
    meets x (fun i => f i ⊓ g i) = meets x f ⊓ meets x g := by
  rw [meets_inf_meets, inf_idem]

theorem meets_clip (x : α) (f : ι → α) :
    meets x (fun i => x ⊓ f i) = meets x f :=
  eq_of_forall_le_iff fun z => by
    rw [le_meets_iff, le_meets_iff]
    exact and_congr_right fun h => by simp [h]

theorem meets_comm (x : α) (f : ι → α) (g : κ → α) :
    meets (meets x f) g = meets (meets x g) f :=
  eq_of_forall_le_iff (by simp [and_assoc, and_comm, and_left_comm])

theorem meets_sum {I J : Type*} (x : α) (f : I ⊕ J → α) :
    meets x f = meets (meets x (fun i => f (.inl i))) (fun j => f (.inr j)) :=
  eq_of_forall_le_iff (by simp [and_assoc])

theorem meets_option {I : Type*} (x : α) (f : Option I → α) :
    meets x f = meets (x ⊓ f none) (fun i => f (some i)) :=
  eq_of_forall_le_iff (by simp [and_assoc, Option.forall])

end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic --- -/
open Set Function Filter Topology

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

variable {α β ι : Type*}

 
def meetsFin [InfSet α] (x : α) (f : ι → α) (s : Finset ι) : α :=
  meets x (fun i : s => f i)

variable [ConditionallyCompleteLattice α] [OrderBot α]
         [ConditionallyCompleteLattice β] [OrderBot β]
         {x y z : α} {f : ι → α} {s : Finset ι}

@[simp] theorem le_meetsFin_iff : y ≤ meetsFin x f s ↔ y ≤ x ∧ ∀ i ∈ s, y ≤ f i := by
  simp [meetsFin]

theorem meetsFin_le_self (x : α) (f : ι → α) (s) : meetsFin x f s ≤ x :=
  meets_le_self ..

theorem meetsFin_le (x : α) (f : ι → α) {i} (hi : i ∈ s) : meetsFin x f s ≤ f i :=
  meets_le _ (fun j : s => f j) ⟨i, hi⟩

theorem le_meetsFin (h : y ≤ x) (hf : ∀ i ∈ s, y ≤ f i) : y ≤ meetsFin x f s :=
  le_meetsFin_iff.mpr ⟨h, hf⟩

section
variable (x) (f)

theorem meets_le_meetsFin (s) : meets x f ≤ meetsFin x f s :=
  le_meetsFin (meets_le_self ..) (fun _ _ => meets_le ..)

theorem antitone_meetsFin : Antitone (meetsFin x f) := fun _ _ h =>
  le_meetsFin (meetsFin_le_self ..) (fun _ hi => meetsFin_le _ _ (h hi))

theorem iInf_meetsFin : (⨅ s, meetsFin x f s) = meets x f := by
  apply le_antisymm
  · apply le_meets
    · exact (ciInf_le (by bddDefault) ∅).trans (meetsFin_le_self ..)
    · intro i
      exact (ciInf_le (by bddDefault) {i}).trans (meetsFin_le _ _ (by simp))
  · exact le_ciInf (meets_le_meetsFin x f)

@[simp] theorem meetsFin_empty : meetsFin x f ∅ = x :=
  eq_of_forall_le_iff (by simp)

@[simp] theorem meetsFin_singleton (i : ι) : meetsFin x f {i} = x ⊓ f i :=
  eq_of_forall_le_iff (by simp)

@[simp] theorem meetsFin_univ [Fintype ι] : meetsFin x f Finset.univ = meets x f :=
  eq_of_forall_le_iff (by simp)

theorem meetsFin_insert [DecidableEq ι] (i : ι) (s) :
    meetsFin x f (insert i s) = meetsFin x f s ⊓ f i :=
  eq_of_forall_le_iff (fun z => by
    rw [le_meetsFin_iff, Finset.forall_mem_insert, le_inf_iff, le_meetsFin_iff, ← and_assoc, and_right_comm])

end

 

theorem rel_meetsFin {R : α → β → Prop} {x' : β} {g : ι → β}
    (h : R x x') (step : ∀ i ∈ s, ∀ ⦃z z'⦄, R z z' → R (z ⊓ f i) (z' ⊓ g i)) :
    R (meetsFin x f s) (meetsFin x' g s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [meetsFin_empty, meetsFin_empty]
  | @insert i s _ ih =>
    rw [meetsFin_insert, meetsFin_insert]
    exact step i (Finset.mem_insert_self ..)
      (ih (fun j hj => step j (Finset.mem_insert_of_mem hj)))

theorem rel_meets_finite [Finite ι] {R : α → β → Prop} {x' : β} {g : ι → β}
    (h : R x x') (step : ∀ i, ∀ ⦃z z'⦄, R z z' → R (z ⊓ f i) (z' ⊓ g i)) :
    R (meets x f) (meets x' g) := by
  let := Fintype.ofFinite ι
  rw [← meetsFin_univ, ← meetsFin_univ]
  exact rel_meetsFin h (fun i _ => step i)

theorem pred_meetsFin {P : α → Prop}
    (h : P x) (step : ∀ i ∈ s, ∀ ⦃z⦄, P z → P (z ⊓ f i)) : P (meetsFin x f s) :=
  rel_meetsFin (R := fun z _ => P z) (x' := x) (g := f) h
    (fun i hi _ _ hz => step i hi hz)

theorem pred_meets_finite [Finite ι] {P : α → Prop}
    (h : P x) (step : ∀ i, ∀ ⦃z⦄, P z → P (z ⊓ f i)) : P (meets x f) :=
  rel_meets_finite (R := fun z _ => P z) (x' := x) (g := f) h
    (fun i _ _ hz => step i hz)

theorem map_meetsFin (φ : α → β)
    (h : ∀ i ∈ s, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (meetsFin x f s) = meetsFin (φ x) (fun i => φ (f i)) s :=
  (rel_meetsFin (R := fun z z' => z ≤ x ∧ φ z = z')
    ⟨le_rfl, rfl⟩ (fun i hi z _ hz =>
      ⟨inf_le_left.trans hz.1, by rw [h i hi z hz.1, hz.2]⟩)).2

theorem map_meets_finite [Finite ι] (φ : α → β)
    (h : ∀ i, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (meets x f) = meets (φ x) (fun i => φ (f i)) := by
  let := Fintype.ofFinite ι
  rw [← meetsFin_univ, ← meetsFin_univ]
  exact map_meetsFin φ (fun i _ => h i)

variable [TopologicalSpace α]

 
section
variable [ContinuousInf α] {γ : Type*} {l : Filter γ} {X : γ → α} {F : γ → ι → α}

theorem _tendsto_meetsFin
    (h : Tendsto X l (𝓝 x)) (hf : ∀ i ∈ s, Tendsto (fun t => F t i) l (𝓝 (f i))) :
    Tendsto (fun t => meetsFin (X t) (F t) s) l (𝓝 (meetsFin x f s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s _ ih =>
    simp only [meetsFin_insert]
    exact (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))).inf_nhds
      (hf i (Finset.mem_insert_self ..))

theorem _tendsto_meets [Finite ι]
    (h : Tendsto X l (𝓝 x)) (hf : ∀ i, Tendsto (fun t => F t i) l (𝓝 (f i))) :
    Tendsto (fun t => meets (X t) (F t)) l (𝓝 (meets x f)) := by
  let := Fintype.ofFinite ι
  simpa using _tendsto_meetsFin h (s := Finset.univ) (fun i _ => hf i)

variable [Finite ι] [TopologicalSpace γ] {t : γ} {s : Set γ}

theorem ContinuousWithinAt.meets
    (h : ContinuousWithinAt X s t) (hf : ∀ i, ContinuousWithinAt (fun t => F t i) s t) :
    ContinuousWithinAt (fun t => meets (X t) (F t)) s t :=
  _tendsto_meets h.tendsto hf

theorem ContinuousAt.meets
    (h : ContinuousAt X t) (hf : ∀ i, ContinuousAt (fun t => F t i) t) :
    ContinuousAt (fun t => meets (X t) (F t)) t :=
  _tendsto_meets h.tendsto hf

theorem ContinuousOn.meets
    (h : ContinuousOn X s) (hf : ∀ i, ContinuousOn (fun t => F t i) s) :
    ContinuousOn (fun t => meets (X t) (F t)) s :=
  fun t ht => (h t ht).meets (fun i => hf i t ht)

theorem Continuous.meets
    (h : Continuous X) (hf : ∀ i, Continuous (fun t => F t i)) :
    Continuous (fun t => meets (X t) (F t)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    h.continuousAt.meets (fun i => (hf i).continuousAt)

end

 
variable [InfConvergenceClass α]

theorem tendsto_meetsFin (x : α) (f : ι → α) :
    Tendsto (meetsFin x f) atTop (𝓝 (meets x f)) := by
  rw [← iInf_meetsFin]
  exact tendsto_atTop_ciInf (antitone_meetsFin x f) (by bddDefault)

theorem pred_meets {P : α → Prop} (hc : IsClosed {x | P x})
    (h : P x) (step : ∀ i, ∀ ⦃z⦄, P z → P (z ⊓ f i)) : P (meets x f) :=
  hc.mem_of_tendsto (tendsto_meetsFin x f)
    (Eventually.of_forall fun _ => pred_meetsFin h (fun i _ => step i))

variable [TopologicalSpace β] [InfConvergenceClass β]

theorem rel_meets {R : α → β → Prop} (hc : IsClosed {p : α × β | R p.1 p.2})
    {x' : β} {g : ι → β} (h : R x x')
    (step : ∀ i, ∀ ⦃z z'⦄, R z z' → R (z ⊓ f i) (z' ⊓ g i)) :
    R (meets x f) (meets x' g) :=
  (hc.mem_of_tendsto ((tendsto_meetsFin x f).prodMk_nhds (tendsto_meetsFin x' g))
    (Eventually.of_forall fun _ => rel_meetsFin h (fun i _ => step i)) : _)

theorem map_meets [T2Space β] {φ : α → β} (hc : ContinuousOn φ (Iic x))
    (h : ∀ i, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (meets x f) = meets (φ x) (fun i => φ (f i)) := by
  have hlim := (hc _ (meets_le_self x f)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_meetsFin x f, Eventually.of_forall (meetsFin_le_self x f)⟩)
  exact tendsto_nhds_unique
    (hlim.congr (fun s => map_meetsFin φ (fun i _ => h i)))
    (tendsto_meetsFin (φ x) (fun i => φ (f i)))

 

variable [Nonempty ι]

omit [TopologicalSpace α] [InfConvergenceClass α] in
theorem meets_eq_iInf (f : ι → α) (i : ι) : meets (f i) f = ⨅ j, f j := by
  rw [meets_eq, inf_eq_right.mpr (ciInf_le (by bddDefault) i)]

theorem pred_iInf {P : α → Prop} (hc : IsClosed {x | P x})
    (h : ∀ i, P (f i)) (step : ∀ i, ∀ ⦃z⦄, P z → P (z ⊓ f i)) :
    P (⨅ i, f i) := by
  inhabit ι
  rw [← meets_eq_iInf f default]
  exact pred_meets hc (h default) step

theorem rel_iInf {R : α → β → Prop} (hc : IsClosed {p : α × β | R p.1 p.2})
    {g : ι → β} (h : ∀ i, R (f i) (g i))
    (step : ∀ i, ∀ ⦃z z'⦄, R z z' → R (z ⊓ f i) (z' ⊓ g i)) :
    R (⨅ i, f i) (⨅ i, g i) := by
  inhabit ι
  rw [← meets_eq_iInf f default, ← meets_eq_iInf g default]
  exact rel_meets hc (h default) step

theorem map_iInf_bounded [T2Space β] {φ : α → β} (hc : ContinuousOn φ (Iic x))
    (hx : ∀ i, f i ≤ x)
    (h : ∀ i, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (⨅ i, f i) = ⨅ i, φ (f i) := by
  inhabit ι
  rw [← meets_eq_iInf f default, ← meets_eq_iInf (fun i => φ (f i)) default]
  exact map_meets (hc.mono (Iic_subset_Iic.mpr (hx default)))
    (fun i z hz => h i z (hz.trans (hx default)))

end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten --- -/
namespace Finset
open scoped Function

variable {ι κ A B : Type*} [Monoid A] [Monoid B]
variable {s t : Finset ι} {f g : ι → A}

 
def ten (s : Finset ι) (f : ι → A) : A :=
  (s.toList.map f).prod

lemma ten_congr (hst : s = t) (h : ∀ i ∈ t, f i = g i) :
    s.ten f = t.ten g := by
  subst s
  unfold ten
  rw [List.map_congr_left (g := g) (fun i hi => h i (mem_toList.mp hi))]

lemma ten_congr' (h : ∀ i ∈ s, f i = g i) :
    s.ten f = s.ten g := ten_congr rfl h

@[simp] lemma ten_empty (f : ι → A) : (∅ : Finset ι).ten f = 1 := by
  simp [ten]

@[simp] lemma ten_singleton (i : ι) (f : ι → A) :
    ({i} : Finset ι).ten f = f i := by simp [ten]

lemma ten_const (s : Finset ι) (a : A) : s.ten (fun _ => a) = a ^ s.card := by
  simp [ten, List.map_const']

@[simp] lemma ten_one (s : Finset ι) : s.ten (fun _ => (1 : A)) = 1 := by
  rw [ten_const, one_pow]

 
lemma toList_induction (s : Finset ι) (P : List ι → Prop) (nil : P []) (cons :
    ∀ i ∈ s, ∀ l : List ι, (∀ x ∈ l, x ∈ s) → i ∉ l → P l → P (i :: l)) :
    P s.toList := by
  suffices ∀ l : List ι, (∀ x ∈ l, x ∈ s) → l.Nodup → P l from
    this _ (fun _ => mem_toList.mp) (nodup_toList _)
  intro l
  induction l with
  | nil => intros; exact nil
  | cons i l ih =>
    intro h hl
    rw [List.nodup_cons] at hl
    have hs (x) (hx : x ∈ l) := h x (.tail _ hx)
    exact cons _ (h i (.head _)) l hs hl.1 (ih hs hl.2)

lemma ten_induction (p : A → Prop) (mul : ∀ a b, p a → p b → p (a*b)) (one : p 1)
    (base : ∀ i ∈ s, p (f i)) :
    p (s.ten f) := by
  refine s.toList_induction (fun l => p (l.map f).prod) one ?_
  intro i hi l _ _ hl
  simpa only [List.map_cons, List.prod_cons] using mul _ _ (base i hi) hl

lemma ten_induction₂ {g : ι → B} (p : A → B → Prop)
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d)) (one : p 1 1)
    (base : ∀ i ∈ s, p (f i) (g i)) :
    p (s.ten f) (s.ten g) := by
  refine s.toList_induction (fun l => p (l.map f).prod (l.map g).prod) one ?_
  intro i hi l _ _ hl
  simpa only [List.map_cons, List.prod_cons] using mul _ _ _ _ (base i hi) hl

lemma map_ten' (k : A → B) (one : k 1 = 1) (mul : ∀ a b, k (a*b) = k a * k b)
    (s : Finset ι) (f : ι → A) :
    k (s.ten f) = s.ten fun i => k (f i) := by
  refine ten_induction₂ (fun a b => k a = b) ?_ one fun _ _ => rfl
  rintro a _ c _ rfl rfl
  exact mul ..

lemma map_ten {F : Type*} [FunLike F A B] [MonoidHomClass F A B]
    (k : F) (s : Finset ι) (f : ι → A) :
    k (s.ten f) = s.ten fun i => k (f i) :=
  map_ten' k (map_one k) (map_mul k) s f

lemma commute_ten (a : A) (h : ∀ i ∈ s, Commute a (f i)) :
    Commute a (s.ten f) :=
  ten_induction (Commute a) (fun _ _ => Commute.mul_right) (Commute.one_right a) h

lemma ten_mul_ten
    (h : (s : Set ι).Pairwise fun i j => Commute (f i) (g j)) :
    s.ten f * s.ten g = s.ten (fun i => f i * g i) := by
  refine s.toList_induction (fun l =>
    (l.map f).prod * (l.map g).prod = (l.map (fun i => f i * g i)).prod) (by simp) ?_
  intro i hi l hs hn ih
  simp only [List.map_cons, List.prod_cons, ← ih]
  have hc : Commute (g i) (l.map f).prod := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact (h (hs j hj) hi (ne_of_mem_of_not_mem hj hn)).symm
  rw [hc.symm.mul_mul_mul_comm]

lemma ten_eq_noncommProd (hc : (s : Set ι).Pairwise (Commute on f)) :
    s.ten f = s.noncommProd f hc := by
  classical
  symm
  exact (noncommProd_congr (show s = s.toList.toFinset by simp)
    (fun _ _ => rfl) hc).trans (noncommProd_toFinset _ _ _ (nodup_toList _))

lemma ten_eq_prod {M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
    s.ten f = s.prod f :=
  (ten_eq_noncommProd (fun _ _ _ _ _ => Commute.all _ _)).trans (noncommProd_eq_prod ..)

lemma ten_of_perm {l : List ι} (hc : (s : Set ι).Pairwise (Commute on f))
    (hl : s.toList.Perm l) :
    s.ten f = (l.map f).prod := by
  apply (hl.map f).prod_eq'
  apply List.pairwise_map.mpr
  exact (nodup_toList s).imp_of_mem fun h₁ h₂ =>
    hc (mem_toList.mp h₁) (mem_toList.mp h₂)

lemma ten_cons {i : ι} (h : i ∉ s) (hc : (cons i s h : Set ι).Pairwise (Commute on f)) :
    (cons i s h).ten f = f i * s.ten f := by
  rw [ten_of_perm hc (toList_cons h), List.map_cons, List.prod_cons, ten]

lemma ten_insert [DecidableEq ι] {i : ι} (h : i ∉ s)
    (hc : ((insert i s : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (insert i s).ten f = f i * s.ten f := by
  rw [← cons_eq_insert _ _ h] at *
  exact ten_cons h hc

lemma ten_union [DecidableEq ι] (h : Disjoint s t)
    (hc : ((s ∪ t : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (s ∪ t).ten f = s.ten f * t.ten f := by
  rw [ten_eq_noncommProd hc, noncommProd_union_of_disjoint h,
    ← ten_eq_noncommProd, ← ten_eq_noncommProd]

lemma toList_perm_of_bijOn {t : Finset κ} {e : ι → κ} (he : Set.BijOn e s t) :
    (s.toList.map e).Perm t.toList := by
  have hn : (s.toList.map e).Nodup :=
    (nodup_toList _).map_on fun _ hx _ hy => he.injOn (mem_toList.mp hx) (mem_toList.mp hy)
  refine (List.perm_ext_iff_of_nodup hn (nodup_toList _)).mpr fun x => ?_
  simp only [List.mem_map, mem_toList]
  change x ∈ e '' (s : Set ι) ↔ x ∈ (t : Set κ)
  rw [he.image_eq]

lemma ten_bijOn {t : Finset κ} {g : κ → A} {e : ι → κ}
    (he : Set.BijOn e s t) (h : ∀ i ∈ s, f i = g (e i))
    (hc : (s : Set ι).Pairwise (Commute on f)) :
    s.ten f = t.ten g := by
  have hp := (toList_perm_of_bijOn he).map g
  rw [List.map_map] at hp
  have heq : s.toList.map f = s.toList.map (g ∘ e) :=
    List.map_congr_left fun i hi => h i (mem_toList.mp hi)
  rw [← heq] at hp
  apply hp.prod_eq'
  apply List.pairwise_map.mpr
  exact (nodup_toList s).imp_of_mem fun h₁ h₂ =>
    hc (mem_toList.mp h₁) (mem_toList.mp h₂)

lemma toList_perm_biUnion [DecidableEq ι] {s : Finset κ} {t : κ → Finset ι}
    (h : (s : Set κ).PairwiseDisjoint t) :
    (s.biUnion t).toList.Perm (s.toList.flatMap (fun i => (t i).toList)) := by
  rw [List.perm_ext_iff_of_nodup (nodup_toList _)]
  · simp
  apply List.nodup_flatten.mpr
  constructor
  · simp [nodup_toList]
  apply List.pairwise_map.mpr
  refine (nodup_toList _).imp_of_mem fun h₁ h₂ hne _ hx hy =>
    disjoint_left.mp (h (mem_toList.mp h₁) (mem_toList.mp h₂) hne)
      (mem_toList.mp hx) (mem_toList.mp hy)

lemma List.prod_map_flatMap (l : List κ) (t : κ → List ι) (f : ι → A) :
    ((l.flatMap t).map f).prod = (l.map (fun i => ((t i).map f).prod)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, ih]

lemma ten_biUnion [DecidableEq ι] {s : Finset κ} {t : κ → Finset ι}
    (h : (s : Set κ).PairwiseDisjoint t)
    (hc : ((s.biUnion t : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (s.biUnion t).ten f = s.ten fun i => (t i).ten f := by
  rw [ten_of_perm hc (toList_perm_biUnion h), List.prod_map_flatMap]
  rfl

end Finset

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.ArrMetric --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Topology

variable {C : Sheet} [C.Length] {X Y : C.Ob}

namespace Arr
variable {f g : C.Arr}

open scoped Classical

instance : PseudoMetricSpace C.Arr where
  dist f g := dist f.graph g.graph / 2 + if f.Par g then 0 else 1
  dist_self f := by simp
  dist_comm f g := by
    rw [dist_comm]
    congr 1
    exact if_congr (show f.Par g ↔ g.Par f from ⟨Arr.Par.symm, Arr.Par.symm⟩) rfl rfl
  dist_triangle f g h := by
    rw [add_add_add_comm]
    apply add_le_add
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (by norm_num)
    · by_cases a : f.Par g <;> by_cases b : g.Par h
      · rw [ite_eq_left a, ite_eq_left b, ite_eq_left (a.trans b), add_zero]
      all_goals split_ifs <;> norm_num

private lemma dist_def (f g : C.Arr) :
    dist f g = dist f.graph g.graph / 2 + if f.Par g then 0 else 1 := rfl

lemma par_of_dist_lt (h : dist f g < 1) : f.Par g := by
  by_contra hn
  rw [dist_def, ite_eq_right hn] at h
  exact h.not_ge (le_add_of_nonneg_left (by positivity))

lemma dist_eq_graph (h : f.Par g) : dist f g = dist f.graph g.graph / 2 := by
  rw [dist_def, ite_eq_left h, add_zero]

lemma lipschitz_graph : LipschitzWith 2 (graph : C.Arr → _) :=
  .of_dist_le_mul fun x y ↦ by
    rw [dist_def, NNReal.coe_ofNat]
    split <;> linarith

lemma continuous_graph : Continuous (graph : C.Arr → _) :=
  lipschitz_graph.continuous

instance [C.Ranked] : MetricSpace C.Arr where
  eq_of_dist_eq_zero {f g} h := by
    have p := par_of_dist_lt (h.trans_lt zero_lt_one)
    rw [dist_eq_graph p] at h
    exact (graph_inj p).mp (dist_eq_zero.mp (by linarith))

lemma eventually_par (f : C.Arr) : ∀ᶠ g in 𝓝 f, g.Par f :=
  (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun _ h ↦ par_of_dist_lt h⟩)

lemma On.eventually (h : (Arr.On (f) (X) (Y))) : ∀ᶠ g in 𝓝 f, (Arr.On (g) (X) (Y)) :=
  (eventually_par f).mono fun _ e ↦ ⟨e.src.trans h.src, e.tgt.trans h.tgt⟩

lemma isOpen_on (X Y : C.Ob) : IsOpen {f | (Arr.On (f) (X) (Y))} :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ On.eventually h

lemma isClosed_on (X Y : C.Ob) : IsClosed {f | (Arr.On (f) (X) (Y))} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro f hf
  change ∀ᶠ g in 𝓝 f, ¬ (Arr.On (g) (X) (Y))
  filter_upwards [eventually_par f] with g hg e
  exact hf ⟨hg.symm.src.trans e.src, hg.symm.tgt.trans e.tgt⟩

end Arr

namespace Ob.Hom

instance : PseudoMetricSpace (X.Hom Y) := .induced arr inferInstance

lemma dist_eq_arr (f g : X.Hom Y) : dist f g = dist f.arr g.arr := rfl

lemma isometry_arr : Isometry (arr : X.Hom Y → _) := fun _ _ ↦ rfl

lemma continuous_arr : Continuous (arr : X.Hom Y → _) :=
  isometry_arr.continuous

instance [C.Ranked] : MetricSpace (X.Hom Y) where
  eq_of_dist_eq_zero h := ext (dist_eq_zero.mp h)

omit [C.Length] in
lemma range_arr : range (arr : X.Hom Y → _) = {f | (Arr.On (f) (X) (Y))} := by
  ext
  exact ⟨by rintro ⟨f, rfl⟩; exact f.on, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

lemma isClosedEmbedding_arr : IsClosedEmbedding (arr : X.Hom Y → _) where
  toIsInducing := ⟨rfl⟩
  injective := arr_injective
  isClosed_range := by rw [range_arr]; exact Arr.isClosed_on ..

end Ob.Hom
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
variable {C : Sheet} {X : C.Ob} {U V : C.Cut}

namespace Cut
variable (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)

 
def fiberSum (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, e X (U ⊓ X.full)

@[simp] theorem fiberSum_bot : fiberSum e ⊥ = 0 := by simp [fiberSum, Cut.support_bot]

include hz

theorem fiberSum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    fiberSum e U = ∑ X ∈ s, e X (U ⊓ X.full) := by
  unfold fiberSum
  exact Finset.sum_subset h (fun X _ hx => by rw [not_mem_support.mp hx, hz])

theorem fiberSum_single (h : U ≤ X.full) :
    fiberSum e U = e X U := by
  rw [fiberSum_subset e hz (support_singleton h), Finset.sum_singleton, inf_of_le_left h]

theorem fiberSum_val (U V : C.Cut)
    (h : ∀ X, let A := U ⊓ X.full; let B := V ⊓ X.full
              e X (A ⊓ B) + e X (A ⊔ B) = e X A + e X B) :
    fiberSum e (U ⊓ V) + fiberSum e (U ⊔ V) = fiberSum e U + fiberSum e V := by
  have expand {A : C.Cut} (ha : A ≤ U ⊔ V) := fiberSum_subset e hz (support_mono ha)
  rw [expand (inf_le_left.trans le_sup_left), expand le_rfl, expand le_sup_left,
    expand le_sup_right, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sup_inf_full_distrib, inf_inf_distrib_right]
  exact h X

theorem fiberSum_mono (h : U ≤ V)
    (he : ∀ X, e X (U ⊓ X.full) ≤ e X (V ⊓ X.full)) :
    fiberSum e U ≤ fiberSum e V := by
  rw [fiberSum_subset e hz (support_mono h), fiberSum]
  exact Finset.sum_le_sum (fun _ _ => he _)

end Cut

namespace Charge
open Cut

section
variable (e : C.Ob → C.Cut → ℝ)
  (hv : ∀ X U V, U ≤ X.full → V ≤ X.full →
    e X (U ⊓ V) + e X (U ⊔ V) = e X U + e X V)
  (hm : ∀ (f : C.Arr) U, U ≤ f.src.full →
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)

include hm in
theorem zero_of_map (X : C.Ob) : e X ⊥ = 0 := by
  have h := hm X.id ⊥ bot_le
  rw [Arr.map_bot, bot_inf_eq, Ob.src_id, Ob.tgt_id] at h
  linarith

 
def ofFiber : C.Charge where
  eval := fiberSum e
  zero := fiberSum_bot _
  val U V := fiberSum_val e (zero_of_map e hm) U V fun X =>
    hv X _ _ inf_le_right inf_le_right
  map f U h := by
    have hz := zero_of_map e hm
    rw [fiberSum_single e hz (f.map_le_full U),
      fiberSum_single e hz (inf_le_left.trans h), fiberSum_single e hz h, hm f U h]

variable {e hv hm}

theorem ofFiber_eval (hu : U ≤ X.full) : ofFiber e hv hm U = e X U :=
  fiberSum_single e (zero_of_map e hm) hu

@[simp] theorem ofFiber_obj (X : C.Ob) : (ofFiber e hv hm).obj X = e X X.full :=
  ofFiber_eval le_rfl

end

variable (q : C.Charge)

theorem finset_sup_fiber (s : Finset C.Ob) (A : C.Ob → C.Cut)
    (h : ∀ X, A X ≤ X.full) :
    q (s.sup A) = ∑ X ∈ s, q (A X) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty]; exact q.zero
  | insert X s hx ih =>
    have hd : Disjoint (A X) (s.sup A) := by
      refine Disjoint.mono_left (h X) (Disjoint.symm ?_)
      rw [disjoint_iff, finset_sup_inf_full_distrib]
      refine bot_unique (Finset.sup_le fun Y hy => ?_)
      exact (inf_full_ne (h Y) (ne_of_mem_of_not_mem hy hx)).le
    rw [Finset.sup_insert, q.sup hd, ih, Finset.sum_insert hx]

theorem eq_sum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    q U = ∑ X ∈ s, q (U ⊓ X.full) :=
  (congrArg q (sup_inf_full_of_subset h)).symm.trans
    (q.finset_sup_fiber _ _ fun _ => inf_le_right)

theorem eq_sum (U : C.Cut) : q U = ∑ X ∈ U.support, q (U ⊓ X.full) :=
  q.eq_sum_subset (Finset.Subset.refl _)

theorem ext_fiber {q r : C.Charge}
    (h : ∀ (X : C.Ob) U, U ≤ X.full → q U = r U) : q = r := by
  cases q with | mk qe qz qv qm =>
  cases r with | mk re rz rv rm =>
  simp only [Charge.mk.injEq]
  funext U
  have eqq : qe U = ∑ X ∈ U.support, qe (U ⊓ X.full) :=
    (Charge.mk qe qz qv qm).eq_sum U
  have eqr : re U = ∑ X ∈ U.support, re (U ⊓ X.full) :=
    (Charge.mk re rz rv rm).eq_sum U
  rw [eqq, eqr]
  exact Finset.sum_congr rfl fun _ _ => h _ _ inf_le_right

theorem ext_obj [C.Reg] {q r : C.Charge}
    (h : ∀ X, q.obj X = r.obj X) : q = r := by
  apply ext_fiber
  intro X U hu
  rw [← q.obj_sub X U hu, ← r.obj_sub X U hu, h]

theorem mono_of_fiber
    (h : ∀ (X : C.Ob) U V, U ≤ V → V ≤ X.full → q U ≤ q V) : Monotone q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv), q.eq_sum V]
  exact Finset.sum_le_sum (fun _ _ => h _ _ _ (inf_le_inf_right _ huv) inf_le_right)

theorem strict_of_fiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → q U < q V) : StrictMono q := by
  intro U V huv
  rw [q.eq_sum_subset (support_mono huv.le), q.eq_sum V]
  have hl (X : C.Ob) : U ⊓ X.full ≤ V ⊓ X.full := inf_le_inf_right _ huv.le
  apply Finset.sum_lt_sum
  · intro X _
    rcases (hl X).eq_or_lt with e | e
    · exact (congrArg q e).le
    · exact (h X _ _ e inf_le_right).le
  · obtain ⟨X, hx⟩ := not_forall.mp (mt eq_of_inf_full_eq huv.ne)
    have lt := lt_of_le_of_ne (hl X) hx
    exact ⟨X, mem_support.mpr ((bot_le.trans_lt lt).ne'), h X _ _ lt inf_le_right⟩

theorem mono_of_nonneg [C.Ab] (h : ∀ X, 0 ≤ q.obj X) : Monotone q := by
  apply q.mono_of_fiber
  intro X U V huv hv
  rw [← sub_nonneg, ← q.obj_cell X U V huv hv]
  exact h _

theorem strict_of_pos [C.Ab]
    (h : ∀ X, X.full ≠ ⊥ → 0 < q.obj X) : StrictMono q := by
  apply q.strict_of_fiber
  intro X U V huv hv
  have hu := huv.le.trans hv
  let p := X.proj U
  have hm : p.map V ≠ ⊥ := by
    rw [Ne, Arr.map_eq_bot_iff (by simpa [p] using hv)]
    simpa [p, Ob.ker_proj hu] using huv.not_ge
  have hq : q (p.map V) = q V - q U := by
    rw [show p = X.proj U from rfl, q.map_proj X U hu V hv, gap, inf_of_le_right huv.le]
  rw [← sub_pos, ← hq, ← q.obj_sub p.tgt (p.map V) (p.map_le_full V)]
  apply h
  intro hx
  apply hm
  have e := (p.tgt.incl (p.map V)).map_full (p.tgt.src_incl (p.map V))
  rw [hx, Arr.map_bot, Ob.im_incl (p.map_le_full V)] at e
  exact e.symm

 
abbrev toLength (h : Monotone q) : C.Length := ⟨q, h⟩

end Charge

variable [C.Length]

theorem Ranked.ofFiber
    (h : ∀ (X : C.Ob) U V, U < V → V ≤ X.full → len U < len V) : C.Ranked :=
  ⟨(Length.charge C).strict_of_fiber h⟩

theorem Ranked.ofPos [C.Ab]
    (h : ∀ X : C.Ob, X.full ≠ ⊥ → 0 < X.rk) : C.Ranked :=
  ⟨(Length.charge C).strict_of_pos h⟩

theorem Cut.len_eq_sum (U : C.Cut) :
    len U = ∑ X ∈ U.support, len (U ⊓ X.full) :=
  (Length.charge C).eq_sum U

open Topology
theorem Complete.ofFiber [C.Ranked]
    (h : ∀ X : C.Ob, IsComplete (Iic X.full)) : C.Complete := by
  constructor
  intro U
  rw [completeSpace_coe_iff_isComplete]
  intro f hf hfU
  have := hf.1
  have per (X : C.Ob) : ∃ V, Tendsto (· ⊓ X.full) f (𝓝 V) := by
    have unif : UniformContinuous (· ⊓ X.full) :=
      (show LipschitzWith 1 (· ⊓ X.full) from .of_dist_le_mul
        (fun A B => by simpa [Cut.dist_eq] using d1_inf_right_le A B X.full)).uniformContinuous
    obtain ⟨V, -, hV⟩ := h X _ (hf.map unif)
      (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun A _ =>
        show A ⊓ X.full ≤ X.full from inf_le_right)))
    exact ⟨V, hV⟩
  choose V hV using per
  have hlim (s : Finset C.Ob) :
      Tendsto (fun A => s.sup (fun X => A ⊓ X.full)) f (𝓝 (s.sup V)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using tendsto_const_nhds
    | insert X s _ ih =>
      simp only [Finset.sup_insert]
      exact (hV X).sup_nhds ih
  have hu : ∀ᶠ A in f, A ≤ U := le_principal_iff.mp hfU
  have ht : Tendsto id f (𝓝 (U.support.sup V)) :=
    (hlim U.support).congr' (hu.mono fun _ ha =>
      Cut.sup_inf_full_of_subset (Cut.support_mono ha))
  exact ⟨_, le_of_tendsto ht hu, tendsto_id'.mp ht⟩

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

 

variable {C : Sheet} [C.Length]

private theorem len_expand_aux (U : C.Cut) {s} (h : U.support ⊆ s) :
    len U = ∑ x ∈ s, len (U ⊓ x.full) :=
  (Length.charge C).eq_sum_subset h

private theorem gap_expand_aux (U V : C.Cut) :
    gap U V = ∑ x ∈ U.support, gap (U ⊓ x.full) (V ⊓ x.full) := by
  rw [gap_eq, len_expand_aux U (Finset.Subset.refl _),
      len_expand_aux (U ⊓ V) (support_mono (show U ⊓ V ≤ U from inf_le_left)),
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [gap_eq, inf_inf_inf_comm U x.full V, inf_idem]

private theorem lift_gap_mul (b : C.Cut → C.Cut → C.Cut)
    (hmono : ∀ ⦃U V W Z⦄, U ≤ V → W ≤ Z → b U W ≤ b V Z)
    (hL : ∀ s : Finset C.Ob, ∀ f W, b (s.sup f) W = s.sup (fun i => b (f i) W))
    (hR : ∀ s : Finset C.Ob, ∀ f U, b U (s.sup f) = s.sup (fun i => b U (f i)))
    (h : ∀ ⦃X Y : C.Ob⦄ ⦃U V W⦄, U ≤ X.full → V ≤ X.full → W ≤ Y.full →
      gap (b U W) (b V W) = gap U V * len W)
    (U V W) : gap (b U W) (b V W) ≤ gap U V * len W := by
  rw [gap_expand_aux U V, Finset.sum_mul]
  have eU := hL U.support (fun i => U ⊓ i.full) W
  rw [sup_inf_full_of_subset (Finset.Subset.refl _)] at eU
  rw [eU]
  refine (gap_sup_sum ..).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [len_expand_aux W (Finset.Subset.refl _), Finset.mul_sum]
  have eW := hR W.support (fun i => W ⊓ i.full) (U ⊓ x.full)
  rw [sup_inf_full_of_subset (Finset.Subset.refl _)] at eW
  rw [eW]
  refine (gap_sup_sum ..).trans (Finset.sum_le_sum fun y _ => ?_)
  have e := h (show U ⊓ x.full ≤ x.full from inf_le_right)
    (show V ⊓ x.full ≤ x.full from inf_le_right)
    (show W ⊓ y.full ≤ y.full from inf_le_right)
  exact le_trans (gap_anti_right _ (hmono inf_le_left inf_le_left)) e.le

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

theorem gap_mul_right_le (U V W : C.Cut) :
    gap (U*W) (V*W) ≤ gap U V * len W :=
  lift_gap_mul (· * ·)
    (fun _ _ _ _ h g => mul_le_mul' h g)
    finset_sup_mul (fun s f U => mul_finset_sup U s f)
    (fun _ _ _ _ _ => gap_mul_right) ..

theorem gap_mul_left_le (U V W : C.Cut) :
    gap (U*V) (U*W) ≤ len U * gap V W := by
  rw [mul_comm]
  exact lift_gap_mul (fun x y => y * x)
    (fun _ _ _ _ h g => mul_le_mul' g h)
    (fun s f U => mul_finset_sup U s f) finset_sup_mul
    (fun _ _ _ _ _ h g i => (gap_mul_left i h g).trans (mul_comm ..)) V W U

theorem len_mul_le (U V : C.Cut) : len (U*V) ≤ len U * len V := by
  simpa [gap_eq] using gap_mul_right_le U ⊥ V

theorem gap_mul_mul_le (U V W Z : C.Cut) :
    gap (U*V) (W*Z) ≤ gap U W * len V + len W * gap V Z :=
  (gap_triangle _ (W*V) _).trans (add_le_add (gap_mul_right_le ..) (gap_mul_left_le ..))

theorem dist_mul_right_le (U V W : C.Cut) :
    dist (U*W) (V*W) ≤ dist U V * len W := by
  rw [dist_eq, d1_eq, dist_eq, d1_eq, add_mul]
  exact add_le_add (gap_mul_right_le ..) (gap_mul_right_le ..)

theorem dist_mul_left_le (U V W : C.Cut) :
    dist (U*V) (U*W) ≤ len U * dist V W := by
  rw [dist_eq, d1_eq, dist_eq, d1_eq, mul_add]
  exact add_le_add (gap_mul_left_le ..) (gap_mul_left_le ..)

theorem dist_mul_mul_le (U V W Z : C.Cut) :
    dist (U*V) (W*Z) ≤ dist U W * len V + len W * dist V Z :=
  (dist_triangle _ (W*V) _).trans (add_le_add (dist_mul_right_le ..) (dist_mul_left_le ..))

instance : ContinuousMul C.Cut where
  continuous_mul := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun z => dist_mul_mul_le z.1 z.2 p.1 p.2) ?_
    have h : Continuous (fun z : C.Cut × C.Cut =>
        dist z.1 p.1 * len z.2 + len p.1 * dist z.2 p.2) :=
      ((continuous_fst.dist continuous_const).mul
        (len_lipschitz.continuous.comp continuous_snd)).add
        (continuous_const.mul (continuous_snd.dist continuous_const))
    simpa using h.tendsto p

end Conjectures.Bsd.SeedC03.Sheet.Cut

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge --- -/
open Set Filter

namespace Conjectures.Bsd.SeedC03.Sheet.Charge

variable {C : Sheet} {q : C.Charge} {U V : C.Cut}

@[simp] theorem strict_bot (q : C.Charge) : q.Strict ⊥ :=
  fun _ _ _ hy h => (not_lt_bot (h.trans_le hy)).elim

namespace Strict

theorem of_le (h : q.Strict V) (le : U ≤ V) : q.Strict U :=
  StrictMonoOn.mono h (Iic_subset_Iic.mpr le)

theorem mono_lt (h : q.Strict U) {x y : C.Cut} (hy : y ≤ U) (hxy : x < y) :
    q x < q y :=
  h (hxy.le.trans hy) hy hxy

theorem mono_le (h : q.Strict U) {x y : C.Cut} (hy : y ≤ U) (hxy : x ≤ y) :
    q x ≤ q y :=
  StrictMonoOn.monotoneOn h (hxy.trans hy) hy hxy

theorem of_strictMonoOn (h : q.Strict U) (le : U ≤ V)
    (h' : StrictMonoOn q (Icc U V)) : q.Strict V := by
  intro x hx y hy hxy
  rw [← add_lt_add_iff_right (q U), ← q.val x, ← q.val y]
  have hxs : x ⊔ U ∈ Icc U V := ⟨le_sup_right, sup_le hx le⟩
  have hys : y ⊔ U ∈ Icc U V := ⟨le_sup_right, sup_le hy le⟩
  rcases (show x ⊓ U ≤ y ⊓ U from inf_le_inf_right _ hxy.le).eq_or_lt with eq|lt
  · rw [eq]
    exact add_lt_add_right (h' hxs hys (sup_lt_sup_of_lt_of_inf_le_inf hxy eq.ge)) _
  · exact add_lt_add_of_lt_of_le (h.mono_lt inf_le_right lt)
      (h'.monotoneOn hxs hys (sup_le_sup_right hxy.le U))

theorem sup (hu : q.Strict U) (hv : q.Strict V) : q.Strict (U ⊔ V) := by
  apply hv.of_strictMonoOn le_sup_right
  intro x hx y hy hxy
  rw [← add_lt_add_iff_left (q U), ← q.val U x, ← q.val U y,
      show U ⊔ x = U ⊔ V from le_antisymm (sup_le le_sup_left hx.2) (sup_le_sup le_rfl hx.1),
      show U ⊔ y = U ⊔ V from le_antisymm (sup_le le_sup_left hy.2) (sup_le_sup le_rfl hy.1)]
  exact add_lt_add_left (hu.mono_lt inf_le_left (inf_strictMonoOn_Icc_sup hx hy hxy)) _

theorem map (hU : q.Strict U) (f : C.Arr) : q.Strict (f.map U) := by
  intro x hx y hy hxy
  rw [← add_lt_add_iff_right (q (U ⊓ f.ker))]
  have heq (z) (hz : z ≤ f.map U) : q z + q (U ⊓ f.ker) = q (U ⊓ f.comap z) := by
    have h := q.map f (inf_le_right.trans (f.comap_le_full z) (a := U ⊓ f.comap z))
    rwa [f.map_inf_comap, inf_eq_right.mpr hz, inf_assoc, inf_eq_right.mpr (f.ker_le_comap _)] at h
  rw [heq x hx, heq y hy]
  apply hU.mono_lt inf_le_left
  refine lt_of_le_of_ne (inf_le_inf le_rfl (f.comap_mono hxy.le)) (fun e => hxy.ne ?_)
  have e' := congrArg f.map e
  rwa [f.map_inf_comap, f.map_inf_comap, inf_eq_right.mpr hx, inf_eq_right.mpr hy] at e'

theorem comap_of_ker (hU : q.Strict U) {f : C.Arr} (hf : q.Strict f.ker) :
    q.Strict (f.comap U) := by
  apply hf.of_strictMonoOn (f.ker_le_comap _)
  intro x hx y hy hxy
  have hx' := hx.2.trans (f.comap_le_full U)
  have hy' := hy.2.trans (f.comap_le_full U)
  rw [← q.map f hx', ← q.map f hy', inf_eq_right.mpr hx.1, inf_eq_right.mpr hy.1]
  apply add_lt_add_left
  apply hU.mono_lt ((Arr.map_le_iff_le_comap hy').mpr hy.2)
  refine lt_of_le_of_ne (f.map_mono hxy.le) (fun e => hxy.ne ?_)
  have e' := congrArg f.comap e
  rwa [Arr.comap_map_of_le hx.1 hx', Arr.comap_map_of_le hy.1 hy'] at e'

theorem comap (hU : q.Strict U) {f : C.Arr} (hf : f.Mono) : q.Strict (f.comap U) :=
  hU.comap_of_ker (hf.symm ▸ q.strict_bot)

end Strict

 
def loc (q : C.Charge) : C.LocLen where
  eval := q
  Local := q.Strict
  local_bot := q.strict_bot
  local_mono := Strict.of_le
  local_sup := Strict.sup
  local_map _ := fun h => h.map _
  local_comap _ := fun hf h => h.comap hf
  zero := q.zero
  mono h := h.mono_le le_rfl
  val _ _ := q.val _ _
  map f _ _ := q.map f

theorem loc_local : q.loc.Local U ↔ q.Strict U := Iff.rfl
theorem loc_apply : q.loc U = q U := rfl
theorem loc_gap : q.loc.gap U V = q.gap U V := rfl
theorem loc_d1 : q.loc.d1 U V = q.d1 U V := rfl

instance : q.loc.Strict := ⟨fun h => (loc_local.mp h).mono_lt le_rfl⟩

theorem CompleteOn.loc (h : q.CompleteOn U) : q.loc.CompleteOn U where
  isLocal := loc_local.mpr h.strict
  complete := by
    apply completeSpace_coe_iff_isComplete.mp
    apply Metric.complete_of_cauchySeq_tendsto
    intro a ha
    obtain ⟨x,hx,h'⟩ := h.complete (fun n => (a n).val.val) (fun n => (a n).2)
      (Metric.cauchySeq_iff.mp ha)
    exact ⟨⟨⟨x,loc_local.mpr (h.strict.of_le hx)⟩,hx⟩,
      tendsto_iff_dist_tendsto_zero.mpr h'⟩

theorem loc_completeOn : q.loc.CompleteOn U ↔ q.CompleteOn U := by
  refine ⟨fun h => ⟨loc_local.mp h.isLocal, ?_⟩, CompleteOn.loc⟩
  intro a ha ha'
  let seq n : q.loc.Dom := ⟨_,h.isLocal.of_le (ha n)⟩
  have hc : CauchySeq seq := Metric.cauchySeq_iff.mpr ha'
  obtain ⟨x,hx,h⟩ := h.complete _ hc (le_principal_iff.mpr
    (show ∀ᶠ n in atTop, seq n ≤ (⟨_,h.isLocal⟩ : q.loc.Dom) from .of_forall ha))
  exact ⟨x.val, hx, tendsto_iff_dist_tendsto_zero.mp h⟩

theorem CompleteOn.of_le (h : q.CompleteOn V) (le : U ≤ V) : q.CompleteOn U :=
  loc_completeOn.mp (h.loc.of_le le)

theorem strict_full_iff (f : C.Arr) :
    q.Strict f.src.full ↔ q.Strict f.ker ∧ q.Strict f.im := by
  refine ⟨fun h => ⟨h.of_le f.ker_le_full, h.map f⟩, ?_⟩
  rintro ⟨hk,hi⟩
  rw [← f.comap_im]
  exact hi.comap_of_ker hk

theorem strict_of_shortExact {f g : C.Arr} (h : ShortExact f g) :
    q.Strict g.src.full ↔ q.Strict f.src.full ∧ q.Strict g.tgt.full := by
  rw [strict_full_iff g, strict_full_iff f, h.mono, h.epi, ← h.eq]
  simp only [strict_bot, true_and]

end Conjectures.Bsd.SeedC03.Sheet.Charge

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic --- -/
open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd.SeedC03.Sheet.LocLen

variable {C : Sheet} (ℓ : C.LocLen) {U V W : C.Cut}

theorem gap_eq (U V : C.Cut) : ℓ.gap U V = ℓ U - ℓ (U ⊓ V) := rfl

theorem gap_nonneg (hu : ℓ.Local U) (V : C.Cut) : 0 ≤ ℓ.gap U V :=
  sub_nonneg.mpr (ℓ.mono hu inf_le_left)

theorem gap_of_le (h : U ≤ V) : ℓ.gap U V = 0 := by
  rw [gap_eq, inf_eq_left.mpr h, sub_self]

theorem gap_of_ge (h : V ≤ U) : ℓ.gap U V = ℓ U - ℓ V := by
  rw [gap_eq, inf_eq_right.mpr h]

@[simp] theorem gap_self (U : C.Cut) : ℓ.gap U U = 0 := ℓ.gap_of_le le_rfl
@[simp] theorem gap_bot (U : C.Cut) : ℓ.gap U ⊥ = ℓ U := by simp [gap]
@[simp] theorem gap_bot_left (U : C.Cut) : ℓ.gap ⊥ U = 0 := ℓ.gap_of_le bot_le

@[simp] theorem gap_inf (U V : C.Cut) : ℓ.gap U (U ⊓ V) = ℓ.gap U V := ℓ.gap_of_ge inf_le_left

theorem gap_eq_sup (hu : ℓ.Local U) (hv : ℓ.Local V) :
    ℓ.gap U V = ℓ (U ⊔ V) - ℓ V :=
  Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap_eq_sup (L := ℓ.Dom) ⟨_,hu⟩ ⟨_,hv⟩

theorem sub_le_gap (U : C.Cut) (hv : ℓ.Local V) :
    ℓ U - ℓ V ≤ ℓ.gap U V :=
  sub_le_sub le_rfl (ℓ.mono hv inf_le_right)

theorem gap_le (hu : ℓ.Local U) (V : C.Cut) : ℓ.gap U V ≤ ℓ U :=
  sub_le_self _ (ℓ.nonneg hu.inf_left)

theorem gap_anti_right (hu : ℓ.Local U) (h : V ≤ W) : ℓ.gap U W ≤ ℓ.gap U V :=
  sub_le_sub le_rfl (ℓ.mono hu.inf_left (inf_le_inf le_rfl h))

theorem gap_mono_left (hv : ℓ.Local V) (h : U ≤ V) (W : C.Cut) : ℓ.gap U W ≤ ℓ.gap V W := by
  calc
    _ ≤ ℓ.gap U (V ⊓ W) := ℓ.gap_anti_right (hv.of_le h) inf_le_right
    _ ≤ ℓ.gap V (V ⊓ W) :=
      Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap_mono_left (x := (⟨_,hv.of_le h⟩ : ℓ.Dom)) (y := ⟨_,hv⟩) h ⟨_,hv.inf_left⟩
    _ = _ := ℓ.gap_inf ..

theorem gap_triangle (hu : ℓ.Local U) (hv : ℓ.Local V) (W : C.Cut) :
    ℓ.gap U W ≤ ℓ.gap U V + ℓ.gap V W := by
  calc
    _ ≤ ℓ.gap U (U ⊓ V ⊓ W) := ℓ.gap_anti_right hu inf_le_right
    _ = ℓ.gap U V + ℓ.gap (U ⊓ V) W := by
      rw [ℓ.gap_of_ge (inf_le_left.trans inf_le_left), gap_eq, gap_eq, sub_add_sub_cancel]
    _ ≤ _ := add_le_add le_rfl (ℓ.gap_mono_left hv inf_le_right W)

theorem gap_sort (hu : ℓ.Local U) (hv : ℓ.Local V) (U' V' : C.Cut) :
    ℓ.gap (U ⊓ V) (U' ⊓ V') + ℓ.gap (U ⊔ V) (U' ⊔ V') ≤ ℓ.gap U U' + ℓ.gap V V' := by
  rw [← ℓ.gap_inf U U', ← ℓ.gap_inf V V']
  refine (add_le_add (ℓ.gap_anti_right hu.inf_left
    (inf_le_inf (show U ⊓ U' ≤ _ from inf_le_right)
      (show V ⊓ V' ≤ _ from inf_le_right)))
    (ℓ.gap_anti_right (hu.sup hv) (sup_le_sup
      (show U ⊓ U' ≤ _ from inf_le_right)
      (show V ⊓ V' ≤ _ from inf_le_right)))).trans ?_
  exact Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap_sort (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩
    ⟨U ⊓ U',hu.inf_left⟩ ⟨V ⊓ V',hv.inf_left⟩

theorem gap_inf_le (hu : ℓ.Local U) (hv : ℓ.Local V) (U' V' : C.Cut) :
    ℓ.gap (U ⊓ V) (U' ⊓ V') ≤ ℓ.gap U U' + ℓ.gap V V' :=
  (le_add_of_nonneg_right (ℓ.gap_nonneg (hu.sup hv) _)).trans (ℓ.gap_sort hu hv ..)

theorem gap_sup_le (hu : ℓ.Local U) (hv : ℓ.Local V) (U' V' : C.Cut) :
    ℓ.gap (U ⊔ V) (U' ⊔ V') ≤ ℓ.gap U U' + ℓ.gap V V' :=
  (le_add_of_nonneg_left (ℓ.gap_nonneg hu.inf_left _)).trans (ℓ.gap_sort hu hv ..)

theorem gap_inf_right_le (hu : ℓ.Local U) (V W : C.Cut) : ℓ.gap (U ⊓ W) (V ⊓ W) ≤ ℓ.gap U V := by
  calc
    _ = ℓ.gap (U ⊓ W) V := by rw [gap_eq, inf_comm V, ← inf_assoc, inf_right_idem, gap_eq]
    _ ≤ _ := ℓ.gap_mono_left hu inf_le_left V

theorem gap_inf_left_le (hu : ℓ.Local U) (V W : C.Cut) : ℓ.gap (V ⊓ U) (V ⊓ W) ≤ ℓ.gap U W := by
  rw [inf_comm V U, inf_comm V W]
  exact ℓ.gap_inf_right_le hu ..

theorem gap_sup_right_le (hu : ℓ.Local U) (hw : ℓ.Local W) (V : C.Cut) :
    ℓ.gap (U ⊔ W) (V ⊔ W) ≤ ℓ.gap U V := by
  simpa only [gap_self, add_zero] using ℓ.gap_sup_le hu hw V W

theorem gap_sup_left_le (hu : ℓ.Local U) (hv : ℓ.Local V) (W : C.Cut) :
    ℓ.gap (U ⊔ V) (U ⊔ W) ≤ ℓ.gap V W := by
  simpa only [gap_self, zero_add] using ℓ.gap_sup_le hu hv U W

theorem d1_comm (U V : C.Cut) : ℓ.d1 U V = ℓ.d1 V U := add_comm ..

@[simp] theorem d1_self (U : C.Cut) : ℓ.d1 U U = 0 := by simp [d1]
@[simp] theorem d1_bot (U : C.Cut) : ℓ.d1 U ⊥ = ℓ U := by simp [d1]

theorem d1_of_le (h : U ≤ V) : ℓ.d1 U V = ℓ V - ℓ U := by
  rw [d1, ℓ.gap_of_le h, ℓ.gap_of_ge h, zero_add]

theorem gap_le_d1 (U : C.Cut) (hv : ℓ.Local V) : ℓ.gap U V ≤ ℓ.d1 U V :=
  le_add_of_nonneg_right (ℓ.gap_nonneg hv _)

theorem d1_nonneg (hu : ℓ.Local U) (hv : ℓ.Local V) : 0 ≤ ℓ.d1 U V := add_nonneg (ℓ.gap_nonneg hu _) (ℓ.gap_nonneg hv _)

theorem abs_sub_le_d1 (hu : ℓ.Local U) (hv : ℓ.Local V) : |ℓ U - ℓ V| ≤ ℓ.d1 U V :=
  Conjectures.Bsd.SeedC03.HeckeWeil.AR.abs_sub_le_d1 (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩

theorem d1_triangle (hu : ℓ.Local U) (hv : ℓ.Local V) (hw : ℓ.Local W) :
    ℓ.d1 U W ≤ ℓ.d1 U V + ℓ.d1 V W :=
  Conjectures.Bsd.SeedC03.HeckeWeil.AR.d1_triangle (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩ ⟨_,hw⟩

theorem d1_inf_le {U' V' : C.Cut} (hu : ℓ.Local U) (hv : ℓ.Local V)
    (hu' : ℓ.Local U') (hv' : ℓ.Local V') :
    ℓ.d1 (U ⊓ V) (U' ⊓ V') ≤ ℓ.d1 U U' + ℓ.d1 V V' :=
  Conjectures.Bsd.SeedC03.HeckeWeil.AR.d1_inf_le (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩ ⟨_,hu'⟩ ⟨_,hv'⟩

theorem d1_inf_right_le (hu : ℓ.Local U) (hv : ℓ.Local V) (W : C.Cut) :
    ℓ.d1 (U ⊓ W) (V ⊓ W) ≤ ℓ.d1 U V := add_le_add (ℓ.gap_inf_right_le hu _ _) (ℓ.gap_inf_right_le hv _ _)

theorem d1_inf_left_le (U : C.Cut) (hv : ℓ.Local V) (hw : ℓ.Local W) :
    ℓ.d1 (U ⊓ V) (U ⊓ W) ≤ ℓ.d1 V W := add_le_add (ℓ.gap_inf_left_le hv _ _) (ℓ.gap_inf_left_le hw _ _)

theorem d1_sup_le {U' V' : C.Cut} (hu : ℓ.Local U) (hv : ℓ.Local V)
    (hu' : ℓ.Local U') (hv' : ℓ.Local V') :
    ℓ.d1 (U ⊔ V) (U' ⊔ V') ≤ ℓ.d1 U U' + ℓ.d1 V V' :=
  Conjectures.Bsd.SeedC03.HeckeWeil.AR.d1_sup_le (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩ ⟨_,hu'⟩ ⟨_,hv'⟩

theorem d1_sup_right_le (hu : ℓ.Local U) (hv : ℓ.Local V) (hw : ℓ.Local W) :
    ℓ.d1 (U ⊔ W) (V ⊔ W) ≤ ℓ.d1 U V := add_le_add (ℓ.gap_sup_right_le hu hw _) (ℓ.gap_sup_right_le hv hw _)

theorem d1_sup_left_le (hu : ℓ.Local U) (hv : ℓ.Local V) (hw : ℓ.Local W) :
    ℓ.d1 (U ⊔ V) (U ⊔ W) ≤ ℓ.d1 V W := add_le_add (ℓ.gap_sup_left_le hu hv _) (ℓ.gap_sup_left_le hu hw _)

section strict
variable [ℓ.Strict]

theorem lt (hv : ℓ.Local V) (h : U < V) : ℓ U < ℓ V := Strict.strict hv h

theorem eq_of_le (hv : ℓ.Local V) (h : U ≤ V) (h' : ℓ V ≤ ℓ U) : U = V := by
  by_contra hn
  exact (ℓ.lt hv (lt_of_le_of_ne h hn)).not_ge h'

theorem gap_eq_zero (hu : ℓ.Local U) : ℓ.gap U V = 0 ↔ U ≤ V :=
  ⟨fun h => inf_eq_left.mp (ℓ.eq_of_le hu inf_le_left (by rw [gap_eq] at h; exact (sub_eq_zero.mp h).le)),
   ℓ.gap_of_le⟩

theorem d1_eq_zero (hu : ℓ.Local U) (hv : ℓ.Local V) : ℓ.d1 U V = 0 ↔ U = V := by
  rw [d1, add_eq_zero_iff_of_nonneg (ℓ.gap_nonneg hu _) (ℓ.gap_nonneg hv _),
    ℓ.gap_eq_zero hu, ℓ.gap_eq_zero hv]
  exact le_antisymm_iff.symm
end strict

section arrow

theorem gap_map (f : C.Arr) (hu : ℓ.Local U) (hu' : U ≤ f.src.full) (V : C.Cut) :
    ℓ.gap (f.map U) V = ℓ.gap U (f.comap V) := by
  rw [gap_eq, gap_eq,
    ← ℓ.map f hu.inf_left (inf_le_left.trans hu' : U ⊓ f.comap V ≤ _),
    ← ℓ.map f hu hu', f.map_inf_comap, inf_assoc,
    inf_eq_right.mpr (f.ker_le_comap _), add_sub_add_right_eq_sub]

theorem gap_map_le (f : C.Arr) (hu : ℓ.Local U) (V : C.Cut) :
    ℓ.gap (f.map U) (f.map V) ≤ ℓ.gap U V := by
  rw [← f.map_inf_src U, ℓ.gap_map f hu.inf_left inf_le_right]
  exact (ℓ.gap_anti_right hu.inf_left (Arr.map_le_iff_inf_le_comap.mp le_rfl)).trans
    (ℓ.gap_inf_right_le hu V _)

theorem map_le (f : C.Arr) (hu : ℓ.Local U) : ℓ (f.map U) ≤ ℓ U := by
  simpa only [Arr.map_bot, gap_bot] using ℓ.gap_map_le f hu ⊥

theorem gap_comap (f : C.Arr) (hc : ℓ.Local (f.comap U)) (V : C.Cut) :
    ℓ.gap (f.comap U) (f.comap V) = ℓ.gap (f.im ⊓ U) V := by
  rw [← ℓ.gap_map f hc (f.comap_le_full _), f.map_comap]

theorem gap_comap_le (f : C.Arr) (hu : ℓ.Local U) (hc : ℓ.Local (f.comap U)) (V : C.Cut) :
    ℓ.gap (f.comap U) (f.comap V) ≤ ℓ.gap U V := by
  rw [ℓ.gap_comap f hc]
  exact ℓ.gap_mono_left hu inf_le_right _

theorem d1_map_le (f : C.Arr) (hu : ℓ.Local U) (hv : ℓ.Local V) :
    ℓ.d1 (f.map U) (f.map V) ≤ ℓ.d1 U V := add_le_add (ℓ.gap_map_le f hu _) (ℓ.gap_map_le f hv _)

theorem d1_comap_le (f : C.Arr) (hu : ℓ.Local U) (hv : ℓ.Local V)
    (hcu : ℓ.Local (f.comap U)) (hcv : ℓ.Local (f.comap V)) :
    ℓ.d1 (f.comap U) (f.comap V) ≤ ℓ.d1 U V := add_le_add (ℓ.gap_comap_le f hu hcu _) (ℓ.gap_comap_le f hv hcv _)

variable {f g : C.Arr}

theorem local_map_iff (hf : f.Mono) (hu : U ≤ f.src.full) :
    ℓ.Local (f.map U) ↔ ℓ.Local U := by
  refine ⟨fun h => (h.comap hf).of_le ((Arr.map_le_iff_le_comap hu).mp le_rfl), fun h => h.map _⟩

theorem map_eq (hf : f.Mono) (hu : ℓ.Local U) (hu' : U ≤ f.src.full) :
    ℓ (f.map U) = ℓ U := by
  rw [← ℓ.map f hu hu', hf, inf_bot_eq, ℓ.zero, add_zero]

theorem gap_map_map (hf : f.Mono) (hu : ℓ.Local U)
    (hu' : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    ℓ.gap (f.map U) (f.map V) = ℓ.gap U V := by
  rw [ℓ.gap_map f hu hu', Arr.comap_map_of_le (hf.trans_le bot_le) hv]

theorem local_im_iff (hf : f.Mono) : ℓ.Local f.im ↔ ℓ.Local f.src.full :=
  ℓ.local_map_iff hf le_rfl

theorem Local.im {ℓ : C.LocLen} (h : ℓ.Local f.src.full) : ℓ.Local f.im := h.map _

theorem Local.ker {ℓ : C.LocLen} (h : ℓ.Local f.src.full) : ℓ.Local f.ker :=
  h.of_le f.ker_le_full

theorem local_of_mono (hf : f.Mono) (ht : ℓ.Local f.tgt.full) : ℓ.Local f.src.full :=
  (ℓ.local_im_iff hf).mp (ht.of_le f.im_le_full)

theorem local_of_epi (hf : f.Epi) (hs : ℓ.Local f.src.full) : ℓ.Local f.tgt.full := by
  rw [← hf]
  exact hs.im

theorem arr_of_mono (hf : f.Mono) (hs : ℓ.Local f.src.full) : ℓ.arr f = ℓ.obj f.src :=
  ℓ.map_eq hf hs le_rfl

theorem arr_of_epi (hf : f.Epi) : ℓ.arr f = ℓ.obj f.tgt :=
  congrArg ℓ hf

theorem arr_le_src (hs : ℓ.Local f.src.full) : ℓ.arr f ≤ ℓ.obj f.src := ℓ.map_le f hs
theorem arr_le_tgt (ht : ℓ.Local f.tgt.full) : ℓ.arr f ≤ ℓ.obj f.tgt :=
  ℓ.mono ht f.im_le_full

theorem obj_le_of_mono (hf : f.Mono) (ht : ℓ.Local f.tgt.full) :
    ℓ.obj f.src ≤ ℓ.obj f.tgt := by
  rw [← ℓ.arr_of_mono hf (ℓ.local_of_mono hf ht)]
  exact ℓ.arr_le_tgt ht

theorem obj_le_of_epi (hf : f.Epi) (hs : ℓ.Local f.src.full) :
    ℓ.obj f.tgt ≤ ℓ.obj f.src := by
  rw [← ℓ.arr_of_epi hf]
  exact ℓ.arr_le_src hs

theorem obj_of_iso (hf : f.Iso) (hs : ℓ.Local f.src.full) :
    ℓ.obj f.src = ℓ.obj f.tgt := by
  rw [← ℓ.arr_of_mono hf.1 hs, ℓ.arr_of_epi hf.2]

theorem ker_add_im (f : C.Arr) (hs : ℓ.Local f.src.full) :
    ℓ f.ker + ℓ f.im = ℓ f.src.full := by
  rw [add_comm]
  simpa only [inf_eq_right.mpr f.ker_le_full, Arr.im] using ℓ.map f hs le_rfl

theorem exact (h : Exact f g) (hs : ℓ.Local g.src.full) :
    ℓ.arr f + ℓ.arr g = ℓ.obj g.src := by
  rw [arr, h.eq]
  exact ℓ.ker_add_im g hs

theorem shortExact (h : ShortExact f g) (hs : ℓ.Local g.src.full) :
    ℓ.obj f.src + ℓ.obj g.tgt = ℓ.obj g.src := by
  rw [← ℓ.arr_of_mono h.mono (ℓ.local_of_mono h.mono (h.mid.symm ▸ hs)), ← ℓ.arr_of_epi h.epi]
  exact ℓ.exact h.toExact hs

end arrow
end Conjectures.Bsd.SeedC03.Sheet.LocLen

end
