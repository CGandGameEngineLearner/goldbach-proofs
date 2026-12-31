-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Classes.Product.Basic
import GaussianModel.MaassForms.Classes.HilbertFunction
import GaussianModel.MaassForms.Curve.Hom

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {C C' : AnyCurve Ω} {ι κ μ : Type} [Finite μ] {E F : SubField Ω} {A : Ω.Sub μ} {X : Sys Ω}

namespace Axis.Generic
variable {x : Axis C} (h : x.Generic E) (h' : x.Generic F) (l : E ≤ F) {T : Frame Ω C.G C.P}
include l

theorem var_le : h.var.Le h'.var.toGround := ⟨l, x.frames_mono l⟩

variable (a : x.adjoin E A)
include a

theorem h0_eq : h'.var.h0 A = h.var.h0 A := have := C.rich; Curve.Var.h0_of_le (h.var_le h' l) rfl a
theorem ht_eq : h'.var.ht A = h.var.ht A := have := C.rich; Curve.Var.ht_of_le (h.var_le h' l) rfl a
theorem val_eq (y) : h'.var.val y A = h.var.val y A := have := C.rich; Curve.Var.val_of_le (h.var_le h' l) rfl a y

theorem Γ_eq (m : T ∈ x.frames E) (o : On T.sitesᶜ A) : h'.var.Γ T A = h.var.Γ T A :=
  have := C.rich; Curve.Var.Γ_of_le (h.var_le h' l) rfl m ⟨a, o⟩

end Axis.Generic

namespace Product
variable (V : Product Ω ι) {R R' : Set ι} {i j : ι} {T : Frame Ω (V.curve i).G (V.curve i).P}

abbrev ground (i) : (V.curve i).out.Ground := (V.defined i).ground

theorem exists_frame (i) (w : ℝ) {S : Set Site} (c : S.Countable) : ∃ T ∈ V.frames i, T.width = w ∧ Disjoint T.sites S := (V.ground i).exists_frame w c

theorem const_K_zero (m : T ∈ V.frames i) : V.const (T.K 0) := (V.ground i).const_K_zero m

theorem fieldOn_K (m : T ∈ V.frames i) (h : i ∈ R) (ψ : Profile _) : V.fieldOn R (T.K (ψ.about (V.pt i))) :=
  V.fieldOn_mono (Set.singleton_subset_iff.2 h) (V.fieldOn_singleton i ▸ Axis.adjoin_K m ψ)

theorem fieldOn_le_iff : V.fieldOn R ≤ F ↔ V.const ≤ F ∧ ∀ i ∈ R, V.fieldOn {i} ≤ F := by simp only [fieldOn_singleton]; simp [fieldOn]

theorem fieldOn_le_const (h : i ∉ R) : V.fieldOn R ≤ (V.var i).const := V.fieldOn_mono (by simpa)

theorem const_le_var (i) : V.const ≤ (V.var i).const := V.const_le_fieldOn _

theorem dom_iff : (V.var i).dom T A ↔ V.field A ∧ On T.sitesᶜ A := by rw [Curve.Var.dom_iff, var_field]

abbrev varOn (h : i ∉ R) : (V.curve i).out.Var := (V.generic_fieldOn h).var

theorem varOn_field (h : i ∉ R) : (V.varOn h).field = V.fieldOn (insert i R) := V.adjoin_fieldOn i R

section
variable (h : i ∉ R) (a : V.fieldOn (insert i R) A)
include a

theorem varOn_val (y) : (V.varOn h).val y A = (V.var i).val y A :=
  (Axis.Generic.val_eq _ (V.generic i) (V.fieldOn_le_const h) ((V.varOn_field h).ge a) y).symm

theorem varOn_Γ (m : T ∈ V.frames i) (o : On T.sitesᶜ A) : (V.varOn h).Γ T A = (V.var i).Γ T A :=
  (Axis.Generic.Γ_eq _ (V.generic i) (V.fieldOn_le_const h) ((V.varOn_field h).ge a) (Axis.frames_mono _ (V.const_le_fieldOn R) m) o).symm

end

theorem var_of_eq {α : Sort*} {x : Axis C} (f : ∀ {C : AnyCurve Ω}, C.out.Var → α) (e : V.axis i = x.any) :
    f (V.var i) = f (V.generic_of_eq e (R := {i}ᶜ) (by simp)).var := by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e; obtain rfl := eq_of_heq e; rfl

theorem fieldOn_le_of_K (c : V.const ≤ F) (h : ∀ i ∈ R, ∀ T ∈ V.frames i, T.Over F (V.pt i)) : V.fieldOn R ≤ F :=
  sup_le c (iSup₂_le fun i m => (V.ground i).adjoin_le.2 ⟨c, h i m⟩)

theorem fieldOn_Γ (m : T ∈ V.frames i) (a : V.fieldOn R A) (o : On T.sitesᶜ A) : V.fieldOn (R \ {i}) ((V.var i).Γ T A) := by
  rw [← V.varOn_Γ (R := R \ {i}) (by simp) (V.fieldOn_mono (by simp) a) m o]; exact (V.varOn (by simp)).const_Γ T A

theorem field_Γ (T) (A : Ω.Sub μ) : V.field ((V.var i).Γ T A) := V.fieldOn_le _ ((V.var i).const_Γ T A)

theorem fieldOn_val {y} (r : (V.ground i).Rational y) (a : V.fieldOn R A) : V.fieldOn (R \ {i}) ((V.var i).val y A) := by
  have := (V.curve i).rich
  have n : i ∉ R \ {i} := by simp
  have a := V.fieldOn_mono (T := insert i (R \ {i})) (by simp) a
  rw [← V.varOn_val n a]
  exact (V.varOn n).const_val (Curve.Ground.Le.rational (F := V.ground i) (F' := (V.varOn n).toGround)
    ⟨V.const_le_fieldOn _, Axis.frames_mono _ (V.const_le_fieldOn _)⟩ r) (V.varOn_field n ▸ a)

theorem fieldOn_of_const [Finite ι] (a : V.field A) (h : ∀ i ∉ R, (V.var i).const A) : V.fieldOn R A := by
  rw [← compl_compl R]
  refine Rᶜ.toFinite.induction_on_subset (motive := fun S _ => V.fieldOn Sᶜ A) _ (by simpa) fun {i S} m _ _ b => ?_
  have := (V.curve i).rich
  have := V.fieldOn_val (V.ground i).rational_base b
  rw [(V.var i).val_const _ (h i m)] at this
  exact V.fieldOn_mono (by intro; simp; tauto) this

theorem var_bdl_of_notMem (a : V.fieldOn R A) (h : i ∉ R) : (V.var i).Subbundle₃ A := ((V.var i).const_iff.1 (V.fieldOn_le_const h a)).1

theorem ht_eq_zero (a : V.fieldOn R A) (h : i ∉ R) : V.ht i A = 0 := ((V.var i).const_iff.1 (V.fieldOn_le_const h a)).2

theorem fieldOn_iff [Finite ι] : V.fieldOn R A ↔ V.field A ∧ ∀ i ∉ R, (V.var i).Subbundle₃ A ∧ V.ht i A = 0 :=
  ⟨fun a => ⟨V.fieldOn_le _ a, fun i n => (V.var i).const_iff.1 (V.fieldOn_le_const n a)⟩, fun h => V.fieldOn_of_const h.1 fun i n => (V.var i).const_iff.2 (h.2 i n)⟩

theorem const_iff [Finite ι] : V.const A ↔ V.FiniteHeight₂ A ∧ ∀ i, V.ht i A = 0 := by rw [← fieldOn_empty, fieldOn_iff, finiteHeight_iff₂]; simp [forall_and, and_assoc]

theorem bdl_iff_forall_var_of_fieldOn (a : V.fieldOn R A) : V.FiniteHeight₂ A ↔ ∀ i ∈ R, (V.var i).Subbundle₃ A :=
  V.finiteHeight_iff₂.trans ⟨fun h i _ => h.2 i, fun h => ⟨V.fieldOn_le _ a, fun i => (em _).elim (h i) (V.var_bdl_of_notMem a)⟩⟩

theorem finiteHeight_of_const₂ (a : V.const A) : V.FiniteHeight₂ A := (V.bdl_iff_forall_var_of_fieldOn (V.const_le_fieldOn ∅ a)).2 (by simp)

@[simp] theorem finiteHeight_perm (g) : V.FiniteHeight₂ (perm g A) ↔ V.FiniteHeight₂ A := by simp only [finiteHeight_iff₂, SubField.perm_iff, Curve.Var.subbundle_perm]

theorem finiteHeight_kernel (m : T ∈ V.frames i) (ψ : Profile _) : V.FiniteHeight₂ (T.K (ψ.about (V.pt i))) :=
  (V.bdl_iff_forall_var_of_fieldOn (V.fieldOn_K m (Set.mem_singleton i) ψ)).2 (by rintro _ rfl; exact (V.var _).subbundle_kernel (V.frames_subset _ m) ψ)

theorem degree_of_notMem (x : X.Over V.const (V.fieldOn R)) (h : i ∉ R) : (V.var i).degree X = 0 :=
  div_eq_zero_iff.2 (.inl (V.ht_eq_zero (Class.inf _ (V.const_le_fieldOn R x.1) x.2) h))

structure IsSubproduct (V : Product Ω κ) (W : Product Ω ι) (e : κ ↪ ι) : Prop where
  axis (a) : W.axis (e a) = V.axis a
  const : V.const ≤ W.fieldOn (Set.range e)ᶜ

theorem IsSubproduct.of_const {V : Product Ω κ} {W : Product Ω ι} {e : κ ↪ ι} (h : ∀ a, W.axis (e a) = V.axis a) (l : V.const ≤ W.const) : V.IsSubproduct W e :=
  ⟨h, l.trans (W.const_le_fieldOn _)⟩

theorem restrict_le (e : κ ↪ ι) : (V.restrict e).IsSubproduct V e := .of_const (fun _ => rfl) le_rfl

@[simp] theorem restrict_refl : V.restrict (.refl ι) = V := rfl

@[simp] theorem restrict_restrict {ν : Type} (e : κ ↪ ι) (e' : ν ↪ κ) : (V.restrict e).restrict e' = V.restrict (e'.trans e) := rfl

namespace IsSubproduct
variable {V : Product Ω κ} {W : Product Ω ι} {e : κ ↪ ι} (h : V.IsSubproduct W e)
include h

theorem fieldOn_le (R : Set κ) : V.fieldOn R ≤ V.const ⊔ W.fieldOn (e '' R) :=
  sup_le le_sup_left <| iSup₂_le fun a m => (Axis.adjoin_mono _ (le_sup_left (b := W.const))).trans <| by
    rw [(W.generic_const (h.axis a)).adjoin_eq le_sup_right
      (W.rich.hasPackingsAndSwaps_of_le_of_le le_sup_right ((sup_le (h.const.trans (W.fieldOn_le _)) W.const_le).trans W.field_le_overfield_const)), W.adjoin_const (h.axis a), sup_assoc]
    exact sup_le_sup_left (sup_le (W.const_le_fieldOn _) (W.fieldOn_mono (by simpa))) _
theorem field_le : V.field ≤ W.field := (h.fieldOn_le _).trans (sup_le (h.const.trans (W.fieldOn_le _)) (W.fieldOn_le _))
theorem var_const_le (b) : (V.var b).const ≤ (W.var (e b)).const :=
  (h.fieldOn_le _).trans (sup_le (h.const.trans (W.fieldOn_le_const (by simp))) (W.fieldOn_le_const (by simp)))
theorem h0_eq (b) (a : V.field A) : (W.var (e b)).h0 A = (V.var b).h0 A :=
  (W.var_of_eq (·.h0 A) (h.axis b)).trans ((V.generic b).h0_eq _ (h.var_const_le b) ((V.var_field b).ge a))
theorem var_finiteHeight_iff (b) (a : V.field A) : (W.var (e b)).Subbundle₃ A ↔ (V.var b).Subbundle₃ A := by
  simp only [Curve.Var.subbundle_iff₂, var_field, a, h.field_le a, h.h0_eq b a]
theorem ht_eq (b) (a : V.field A) : W.ht (e b) A = V.ht b A :=
  (W.var_of_eq (·.ht A) (h.axis b)).trans ((V.generic b).ht_eq _ (h.var_const_le b) ((V.var_field b).ge a))
theorem finiteHeight_of_subproduct (a : V.field A) (b : W.FiniteHeight₂ A) : V.FiniteHeight₂ A := V.finiteHeight_iff₂.2 ⟨a, fun i => (h.var_finiteHeight_iff i a).1 ((W.finiteHeight_iff₂.1 b).2 _)⟩
theorem fixed (x : X.Over V.const V.field) (f : W.Fixed X) : V.Fixed X := ⟨x, h.finiteHeight_of_subproduct (Class.inf _ (V.const_le x.1) x.2) f.2⟩
theorem finiteHeight_iff_of_const_le (l : V.const ≤ W.const) (a : V.field A) : W.FiniteHeight₂ A ↔ V.FiniteHeight₂ A :=
  ⟨h.finiteHeight_of_subproduct a, fun b => (W.bdl_iff_forall_var_of_fieldOn (sup_le (l.trans (W.const_le_fieldOn _)) le_rfl (h.fieldOn_le _ a))).2 <| by
    rintro _ ⟨i, -, rfl⟩; exact (h.var_finiteHeight_iff i a).2 ((V.finiteHeight_iff₂.1 b).2 i)⟩

end IsSubproduct

theorem bdl_restrict_iff (e : κ ↪ ι) : (V.restrict e).FiniteHeight₂ A ↔ V.fieldOn (Set.range e) A ∧ V.FiniteHeight₂ A := by
  rw [← restrict_field, and_congr_right ((V.restrict_le e).finiteHeight_iff_of_const_le le_rfl)]; exact (and_iff_right_of_imp And.left).symm

theorem restrict_fixed (e : κ ↪ ι) : (V.restrict e).Fixed X ↔ X.Over V.const (V.fieldOn (Set.range e)) ∧ V.Fixed X := by
  rw [← restrict_field]; exact ⟨fun x => ⟨x.1, x.1.mono le_rfl (V.restrict_le e).field_le, ((V.bdl_restrict_iff e).1 x.2).2⟩, fun x => (V.restrict_le e).fixed x.1 x.2⟩

theorem Fixed.fibre {V : Product Ω ι} (x : V.Fixed X) (e : κ ↪ ι) : (V.fibre e).Fixed X :=
  ⟨x.1.mono (V.const_le_fieldOn _) (V.fibre_field e).ge, (finiteHeight_iff₂ _).2 ⟨(V.fibre_field e).ge x.2.1, fun a => V.fibre_var e a ▸ (V.finiteHeight_iff₂.1 x.2).2 (e a)⟩⟩

end Product

namespace Surface
variable {S S' : Surface C C'}

theorem fixed_iff : S.Fixed X ↔ X.Over S.const S.field ∧ S.FiniteHeightOnBothFactors (X.source ⊓ X.kernel) := by
  rw [← bdl_toProduct_iff, ← toProduct_field]; exact ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩⟩

@[simp] theorem swap_fixed : S.swap.Fixed X ↔ S.Fixed X := by rw [fixed_iff, fixed_iff, swap_field]; exact and_congr .rfl and_comm

namespace In
variable {V : Product Ω ι} {i j : ι} {R : Set ι} (h : S.In V i j R)

def idx : Fin 2 ↪ ι := ⟨![i, j], by simp [Injective, Fin.forall_fin_two, h.ne, h.ne.symm]⟩

@[simp] theorem idx_zero : h.idx 0 = i := rfl
@[simp] theorem idx_one : h.idx 1 = j := rfl
@[simp] theorem range_idx : Set.range h.idx = {i, j} := by ext; simp [Fin.exists_fin_two, eq_comm]

theorem le : S.toProduct.IsSubproduct V h.idx :=
  ⟨Fin.forall_fin_two.2 ⟨h.left, h.right⟩, h.const.trans_le (V.fieldOn_mono (by rw [range_idx]; rintro _ m (rfl | rfl); exacts [h.notMem m, h.swap.notMem m]))⟩

include h

theorem field_le : S.field ≤ V.field := h.field.trans_le (V.fieldOn_le _)
end In

namespace In
variable {V : Product Ω ι} {i j : ι} (h : S.In V i j)

theorem toProduct_eq : S.toProduct = V.restrict h.idx := Product.ext (h.const.trans V.fieldOn_empty) (funext h.le.axis).symm

include h

theorem const_eq : S.const = V.const := h.const.trans V.fieldOn_empty
theorem field_eq : S.field = V.fieldOn {i, j} := by simpa using h.field
theorem fixed_iff : S.Fixed X ↔ X.Over V.const (V.fieldOn {i, j}) ∧ V.Fixed X := by rw [Surface.Fixed, h.toProduct_eq, V.restrict_fixed, range_idx]
theorem fixed (x : S.Fixed X) : V.Fixed X := (h.fixed_iff.1 x).2

end In
end Surface
end Maass
