import Mathlib
import Conjectures.Bsd.ClosureP14PermService.Flags

noncomputable section

/- Analyze the graded cuts and the action of diagonal signs on summands. -/

section P14GradeMask

namespace Conjectures.Bsd.SeedC03.Sheet

def NoTwo (C : Sheet) : Prop :=
  ∀ (X : C.Ob), ∀ x ∈ X.full, x + x = 0 → x = 0

theorem noTwo_of_ambient {C : Sheet} (h : ∀ x : C.El, x + x = 0 → x = 0) :
    C.NoTwo := fun _ x _ => h x

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet

theorem Sheet.noTwo_of_linear (C : Sheet) (K : Type*) [Field K] [CharZero K]
    [C.Linear K] : C.NoTwo := by
  intro X x hx heq
  rw [← Ob.id_apply hx, ← Linear.one (K := K), ← add_halves (1 : K),
    Linear.add, Arr.add_apply (.refl _), ← map_add, heq, map_zero]

end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SeedC03.Sheet.Stack

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [C.Length] [C.Complete]

def boxFlag (x : ∀ i, (s.part i).Flag) : s.total.Flag :=
  s.total.ofCuts fun t => s.box fun i => (x i).atCut t

def chargeFlag (c : ι → ℝ) : s.total.Flag :=
  s.boxFlag fun i => anchor (c i)

def width (x : s.total.Flag) (c : ι → ℝ) : ℝ :=
  -Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x (s.chargeFlag c) - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x (s.chargeFlag (-c))

def dispSign (x : s.total.Flag) (a : ι → ZMod 2) : ℝ :=
  dist x ((s.diagSign a).pushFlag s.total x)

end Conjectures.Bsd.SeedC03.Sheet.Stack

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

def mask (A : Set ι) : C.Cut :=
  s.box fun i => if i ∈ A then (s.part i).full else ⊥

variable [LinearOrder ι]

def gradeCut (U : C.Cut) (i : ι) : C.Cut :=
  (s.pr i).map (U ⊓ s.mask (Set.Iic i))

def gradedCut (U : C.Cut) : C.Cut := s.box (s.gradeCut U)

variable [C.Length] [C.Complete]

def gradeFlag (x : s.total.Flag) (i : ι) : (s.part i).Flag :=
  (s.part i).ofCuts fun t => s.gradeCut (x.atCut t) i

def gradedFlag (x : s.total.Flag) : s.total.Flag := s.boxFlag (s.gradeFlag x)

end Conjectures.Bsd.SeedC03.Sheet.Stack

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}

section
variable [Finite ι] (s : C.Stack ι)

theorem mask_le_full (A : Set ι) : s.mask A ≤ s.total.full := s.box_le_full _

theorem mask_mono : Monotone s.mask := by
  intro A B h
  refine s.box_mono fun i => ?_
  by_cases hi : i ∈ A
  · simp [hi, h hi]
  · simp [hi]

@[simp] theorem mask_empty : s.mask ∅ = ⊥ := by simp [mask]

@[simp] theorem mask_univ : s.mask Set.univ = s.total.full := by simp [mask]

theorem mask_inter (A B : Set ι) : s.mask (A ∩ B) = s.mask A ⊓ s.mask B := by
  rw [mask, mask, mask, ← box_inf]
  apply congrArg
  funext i
  by_cases i ∈ A <;> by_cases i ∈ B <;> simp [*]

theorem mask_union (A B : Set ι) : s.mask (A ∪ B) = s.mask A ⊔ s.mask B := by
  rw [mask, mask, mask, ← box_sup]
  apply congrArg
  funext i
  by_cases i ∈ A <;> by_cases i ∈ B <;> simp [*]

theorem map_pr_mask (A : Set ι) (i : ι) [Decidable (i ∈ A)] :
    (s.pr i).map (s.mask A) = if i ∈ A then (s.part i).full else ⊥ := by
  rw [mask, map_pr_box']
  by_cases i ∈ A <;> simp [*]

theorem mask_le_iff {A : Set ι} {U : C.Cut} :
    s.mask A ≤ U ↔ ∀ i ∈ A, (s.inc i).im ≤ U := by
  rw [mask, box_le_iff]
  refine forall_congr' fun i => ?_
  by_cases i ∈ A <;> simp [*, Arr.map_bot, Arr.im]

theorem mask_singleton (i : ι) : s.mask {i} = (s.inc i).im :=
  eq_of_forall_ge_iff fun _ => by simp [mask_le_iff]

theorem mem_mask {A : Set ι} {x : C.El} :
    x ∈ s.mask A ↔ x ∈ s.total.full ∧ ∀ i, i ∉ A → s.pr i x = 0 := by
  rw [mask, mem_box]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases i ∈ A <;> simp [*, pr_mem, Cut.mem_bot]

theorem le_mask_iff {A : Set ι} {U : C.Cut} (h : U ≤ s.total.full) :
    U ≤ s.mask A ↔ ∀ i, i ∉ A → (s.pr i).map U = ⊥ := by
  rw [mask, le_box_iff s h]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    exact iff_of_true (by simpa only [tgt_pr] using (s.pr i).map_le_full U)
      (fun h => (h hi).elim)
  · simp [hi]

theorem mask_reindex {κ : Type*} [Finite κ] (e : κ ≃ ι) (A : Set ι) :
    (s.reindex e).mask (e ⁻¹' A) = s.mask A := by
  rw [mask, mask, ← s.reindex_box e]
  apply congrArg
  funext i
  simp

end

variable [Fintype ι] (s : C.Stack ι)

theorem len_mask [C.Length] (A : Set ι) [DecidablePred (· ∈ A)] :
    len (s.mask A) = ∑ i, if i ∈ A then (s.part i).rk else 0 := by
  rw [mask, len_box]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases i ∈ A <;> simp [*]
  · intro i
    by_cases i ∈ A <;> simp [*]

theorem mask_eq_sup (A : Set ι) [DecidablePred (· ∈ A)] :
    s.mask A = (Finset.univ.filter (· ∈ A)).sup fun i => (s.inc i).im :=
  eq_of_forall_ge_iff fun _ => by simp [mask_le_iff]

end Conjectures.Bsd.SeedC03.Sheet.Stack

end P14GradeMask

section P14GradeCut

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

theorem ker_pr_eq_mask (i : ι) : (s.pr i).ker = s.mask {i}ᶜ := by
  refine Cut.ext fun x => ?_
  simp [Arr.mem_ker, mem_mask]

variable [LinearOrder ι]

theorem mask_Iic_inf_ker (i : ι) :
    s.mask (Set.Iic i) ⊓ (s.pr i).ker = s.mask (Set.Iio i) := by
  rw [ker_pr_eq_mask, ← mask_inter]
  apply congrArg
  ext
  simp [lt_iff_le_and_ne]

theorem gradeCut_le_full (U : C.Cut) (i : ι) :
    s.gradeCut U i ≤ (s.part i).full := by
  unfold gradeCut
  rw [← s.tgt_pr i]
  apply Arr.map_le_full

theorem gradeCut_mono : Monotone s.gradeCut :=
  fun _ _ h i => (s.pr i).map_mono (inf_le_inf_right _ h)

@[simp] theorem gradeCut_bot (i : ι) : s.gradeCut ⊥ i = ⊥ := by simp [gradeCut, Arr.map_bot]

@[simp] theorem gradeCut_full (i : ι) : s.gradeCut s.total.full i = (s.part i).full := by
  simp [gradeCut, mask_le_full, map_pr_mask]

theorem gradeCut_box' (U : ι → C.Cut) (i : ι) :
    s.gradeCut (s.box U) i = U i ⊓ (s.part i).full := by
  rw [gradeCut, mask, ← box_inf, map_pr_box']
  simp

theorem gradeCut_box {U : ι → C.Cut} (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    s.gradeCut (s.box U) i = U i := by rw [gradeCut_box', inf_eq_left.mpr (h i)]

theorem gradedCut_box (U : ι → C.Cut) : s.gradedCut (s.box U) = s.box U :=

  (congrArg s.box (funext (s.gradeCut_box' U))).trans (s.box_inf_full U)

theorem gradedCut_mono : Monotone s.gradedCut :=
  fun _ _ h => s.box_mono (s.gradeCut_mono h)

theorem gradeCut_eq (U : C.Cut) (i : ι) :
    s.gradeCut U i = (s.inc i).comap (s.mask (Set.Iio i) ⊔ U) := by
  let M := s.mask (Set.Iic i)
  have loc (V : C.Cut) : (s.inc i).comap V = (s.inc i).comap (M ⊓ V) := by
    rw [Arr.comap_inf, show (s.inc i).comap M = (s.inc i).src.full by
      simp [M, mask, comap_inc_box']]
    exact (inf_of_le_right ((s.inc i).comap_le_full _)).symm
  have e : (s.inc i).comap ((s.pr i).comap (s.gradeCut U i)) = s.gradeCut U i := by
    rw [← Arr.comap_comp (by simp), pr_inc, Ob.comap_id]
    simp [gradeCut_le_full]
  refine e.symm.trans ?_
  rw [loc, gradeCut, Arr.comap_map, src_pr,
    inf_of_le_left (inf_le_right.trans (s.mask_le_full _)),
    ← inf_sup_assoc_of_le _ (inf_le_right : U ⊓ M ≤ M),
    show M ⊓ _ = _ from s.mask_Iic_inf_ker i,
    ← sup_inf_assoc_of_le _ (s.mask_mono Set.Iio_subset_Iic_self),
    inf_comm]
  exact (loc _).symm

theorem map_inc_gradeCut (U : C.Cut) (i : ι) :
    (s.inc i).map (s.gradeCut U i) =
      (s.inc i).im ⊓ (s.mask (Set.Iio i) ⊔ U) := by
  rw [gradeCut_eq, Arr.map_comap]

theorem comap_inc_gradedCut (U : C.Cut) (i : ι) :
    (s.inc i).comap (s.gradedCut U) = s.gradeCut U i :=
  s.comap_inc_box (s.gradeCut_le_full U) i

theorem map_pr_gradedCut (U : C.Cut) (i : ι) :
    (s.pr i).map (s.gradedCut U) = s.gradeCut U i :=
  s.map_pr_box (s.gradeCut_le_full U) i

theorem gradeCut_reindex {κ : Type*} [Finite κ] [LinearOrder κ]
    (e : κ ≃o ι) (U : C.Cut) (i : κ) :
    (s.reindex e.toEquiv).gradeCut U i = s.gradeCut U (e i) := by
  unfold gradeCut
  rw [← s.mask_reindex e.toEquiv,
    show e.toEquiv ⁻¹' Set.Iic (e i) = Set.Iic i by ext; simp]
  rfl

variable [C.Length]

theorem gap_gradeCut_le (U V : C.Cut) (i : ι) :
    gap (s.gradeCut U i) (s.gradeCut V i) ≤ gap U V :=
  ((s.pr i).gap_map_le ..).trans ((gap_inf_le ..).trans (by simp))

theorem len_gradeCut (U : C.Cut) (i : ι) :
    len (s.gradeCut U i) =
      len (U ⊓ s.mask (Set.Iic i)) - len (U ⊓ s.mask (Set.Iio i)) := by
  rw [gradeCut, Arr.len_map, gap_eq, inf_assoc, mask_Iic_inf_ker]
  simp; exact inf_le_right.trans (s.mask_le_full _)

theorem len_gradedCut {U : C.Cut} (h : U ≤ s.total.full) :
    len (s.gradedCut U) = len U := by
  let := Fintype.ofFinite ι
  rw [gradedCut, s.len_box (s.gradeCut_le_full U)]
  simp_rw [len_gradeCut]
  rw [Blocks.sum_prefix_diff (fun A => len (U ⊓ s.mask A))]
  simp [h]

theorem gap_gradedCut {U : C.Cut} (h : U ≤ s.total.full) (V : C.Cut) :
    gap (s.gradedCut U) (s.gradedCut V) ≤ gap U V := by
  rw [gap_eq, gap_eq, s.len_gradedCut h,
    ← s.len_gradedCut (U := U ⊓ V) (inf_le_left.trans h)]
  exact sub_le_sub_left (len_mono (le_inf (s.gradedCut_mono inf_le_left)
    (s.gradedCut_mono inf_le_right))) _

omit [C.Length] in
theorem gradedCut_inf_mask (U : C.Cut) {A : Set ι} (h : IsLowerSet A) :
    s.gradedCut (U ⊓ s.mask A) = s.gradedCut U ⊓ s.mask A := by
  conv => rhs; rw [gradedCut, mask, ← box_inf]
  refine congrArg s.box (funext fun i => ?_)
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi, inf_of_le_left (s.gradeCut_le_full ..), gradeCut, gradeCut,
      inf_assoc, inf_of_le_right (s.mask_mono (show Set.Iic i ≤ A from fun _ e => h e hi))]
  · rw [ite_eq_right hi, inf_bot_eq, gradeCut]
    refine bot_unique (((s.pr i).map_mono (inf_le_left.trans inf_le_right)).trans ?_)
    simp [map_pr_mask, hi]

theorem len_gradedCut_inf_mask (U : C.Cut) {A : Set ι} (h : IsLowerSet A) :
    len (s.gradedCut U ⊓ s.mask A) = len (U ⊓ s.mask A) := by
  rw [← s.gradedCut_inf_mask U h]
  exact s.len_gradedCut (inf_le_right.trans (s.mask_le_full A))

end Conjectures.Bsd.SeedC03.Sheet.Stack

end P14GradeCut

section P14StackSign

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

open Arr Ob

variable (a b : ι → ZMod 2) (A B : Set ι)

theorem diagSign_on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (s.diagSign a) s.total s.total) :=
  s.diag_on _ _

theorem diagInd_on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (s.diagInd A) s.total s.total) :=
  s.diag_on _ _

@[simp] theorem src_diagSign : (s.diagSign a).src = s.total :=
  (s.diagSign_on a).src

@[simp] theorem tgt_diagSign : (s.diagSign a).tgt = s.total :=
  (s.diagSign_on a).tgt

@[simp] theorem src_diagInd : (s.diagInd A).src = s.total :=
  (s.diagInd_on A).src

@[simp] theorem tgt_diagInd : (s.diagInd A).tgt = s.total :=
  (s.diagInd_on A).tgt

theorem pr_diagSign (i : ι) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.pr i) (s.diagSign a)) = if a i = 0 then s.pr i else -s.pr i := by
  rw [diagSign, pr_diag]
  · split
    · rw [id_comp (s.tgt_pr _)]
    · rw [neg_comp, id_comp (s.tgt_pr _)]
  · intro j; split <;> exact ⟨rfl,rfl⟩

theorem diagSign_inc (i : ι) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagSign a) (s.inc i)) = if a i = 0 then s.inc i else -s.inc i := by
  rw [diagSign, diag_inc]
  · split
    · rw [comp_id (s.src_inc _)]
    · rw [comp_neg, comp_id (s.src_inc _)]
  · intro j; split <;> exact ⟨rfl,rfl⟩

theorem pr_diagSign_apply (i : ι) (x : C.El) :
    s.pr i (s.diagSign a x) = if a i = 0 then s.pr i x else -(s.pr i x) := by
  rw [← comp_apply, pr_diagSign]; split <;> simp [neg_apply]

theorem diagSign_inc_apply (i : ι) (x : C.El) :
    s.diagSign a (s.inc i x) = if a i = 0 then s.inc i x else -(s.inc i x) := by
  rw [← comp_apply, diagSign_inc]; split <;> simp [neg_apply]

theorem pr_diagInd (i : ι) [Decidable (i ∈ A)] :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.pr i) (s.diagInd A)) =
      if i ∈ A then s.pr i else s.total.zero (s.part i) := by
  rw [diagInd, pr_diag]
  · by_cases hi : i ∈ A
    · rw [ite_eq_left hi, ite_eq_left hi, id_comp (s.tgt_pr _)]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_comp, src_pr]
  · intro j; split <;> exact ⟨rfl,rfl⟩

theorem diagInd_inc (i : ι) [Decidable (i ∈ A)] :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagInd A) (s.inc i)) =
      if i ∈ A then s.inc i else (s.part i).zero s.total := by
  rw [diagInd, diag_inc]
  · by_cases hi : i ∈ A
    · rw [ite_eq_left hi, ite_eq_left hi, comp_id (s.src_inc _)]
    · rw [ite_eq_right hi, ite_eq_right hi, comp_zero, tgt_inc]
  · intro j; split <;> exact ⟨rfl,rfl⟩

theorem pr_diagInd_apply (i : ι) [Decidable (i ∈ A)] (x : C.El) :
    s.pr i (s.diagInd A x) = if i ∈ A then s.pr i x else 0 := by
  rw [← comp_apply, pr_diagInd]; split <;> simp [zero_apply]

theorem diagInd_inc_apply (i : ι) [Decidable (i ∈ A)] (x : C.El) :
    s.diagInd A (s.inc i x) = if i ∈ A then s.inc i x else 0 := by
  rw [← comp_apply, diagInd_inc]; split <;> simp [zero_apply]

@[simp] theorem diagSign_zero : s.diagSign 0 = s.total.id := by
  simp [diagSign]

theorem diagSign_add :
    s.diagSign (a + b) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagSign a) (s.diagSign b)) := by
  refine s.pr_ext (s.diagSign_on _) ⟨rfl,rfl⟩ fun i => ?_
  rw [pr_diagSign, Pi.add_apply, ← comp_assoc, pr_diagSign]
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h (a i) with ha | ha <;> rcases h (b i) with hb | hb <;>
    simp [ha, hb, neg_comp, pr_diagSign, show (1 : ZMod 2) + 1 = 0 by decide]
  exact Arr.ext rfl rfl (fun x => by simp [neg_apply])

theorem diagSign_self : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagSign a) (s.diagSign a)) = s.total.id := by
  have h : a + a = 0 := funext fun i =>
    (show ∀ x : ZMod 2, x + x = 0 by decide) (a i)
  rw [← diagSign_add, h, diagSign_zero]

theorem iso_diagSign : (s.diagSign a).Iso := by
  have h := s.diagSign_self a
  refine ⟨mono_of_left_inv (g := s.diagSign a) ?_, epi_of_right_inv (g := s.diagSign a) ?_⟩
  · rwa [src_diagSign]
  · rwa [tgt_diagSign]

theorem map_diagSign_box (U : ι → C.Cut) :
    (s.diagSign a).map (s.box U) = s.box U := by
  rw [diagSign, map_diag_box]
  · refine Eq.trans ?_ (s.box_inf_full U)
    apply congrArg; funext i
    split
    · rw [Ob.map_id]
    · rw [map_neg_arr, Ob.map_id]
  · intro i; split <;> exact ⟨rfl,rfl⟩

theorem map_diagSign_mask :
    (s.diagSign a).map (s.mask A) = s.mask A :=
  s.map_diagSign_box a _

theorem diagInd_mem (x : C.El) : s.diagInd A x ∈ s.mask A := by
  refine s.mem_mask.mpr ⟨(s.diagInd_on A).apply_mem x, fun i hi => ?_⟩
  rw [pr_diagInd_apply, ite_eq_right hi]

theorem diagInd_of_mem {A : Set ι} {x : C.El} (hx : x ∈ s.mask A) :
    s.diagInd A x = x := by
  rw [mem_mask] at hx
  refine s.el_ext ((s.diagInd_on A).apply_mem x) hx.1 fun i => ?_
  rw [pr_diagInd_apply]
  split
  · rfl
  · exact (hx.2 _ ‹_›).symm

theorem diagInd_add_compl_apply {x : C.El} (hx : x ∈ s.total.full) :
    s.diagInd A x + s.diagInd Aᶜ x = x := by
  refine s.el_ext (s.total.full.add_mem ((s.diagInd_on A).apply_mem x) ((s.diagInd_on Aᶜ).apply_mem x)) hx fun i => ?_
  by_cases i ∈ A <;> simp [pr_diagInd_apply, *]

theorem im_diagInd : (s.diagInd A).im = s.mask A := by
  rw [Arr.im, src_diagInd]
  apply le_antisymm
  · exact map_le_iff.mpr (fun x _ => s.diagInd_mem A x)
  · intro x hx
    rw [← s.diagInd_of_mem hx]
    exact Arr.mem_map_of_mem _ (s.mask_le_full _ hx)

theorem ker_diagInd : (s.diagInd A).ker = s.mask Aᶜ := by
  refine Cut.ext fun x => ?_
  rw [mem_ker, src_diagInd]
  constructor
  · rintro ⟨hx, he⟩
    rw [← s.diagInd_add_compl_apply A hx, he, zero_add]
    exact s.diagInd_mem ..
  · intro hx
    have hh := s.mask_le_full _ hx
    refine ⟨hh, ?_⟩
    have e := s.diagInd_add_compl_apply A hh
    rwa [s.diagInd_of_mem hx, add_eq_right] at e

theorem diagInd_inter : s.diagInd (A ∩ B) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagInd A) (s.diagInd B)) := by
  refine Arr.ext rfl rfl fun x => s.el_ext ((s.diagInd_on (A ∩ B)).apply_mem x) ((s.diagInd_on A).apply_mem (s.diagInd B x)) fun i => ?_
  by_cases i ∈ A <;> simp [comp_apply, pr_diagInd_apply, *]

theorem diagSign_diagInd : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagSign a) (s.diagInd A)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagInd A) (s.diagSign a)) := by
  refine Arr.ext rfl rfl fun x => s.el_ext ((s.diagSign_on a).apply_mem (s.diagInd A x)) ((s.diagInd_on A).apply_mem (s.diagSign a x)) fun i => ?_
  by_cases i ∈ A <;> simp [comp_apply, pr_diagSign_apply, pr_diagInd_apply, *]

theorem diagSign_comm :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagSign a) (s.diagSign b)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagSign b) (s.diagSign a)) := by
  rw [← diagSign_add, add_comm, diagSign_add]

@[simp] theorem diagInd_univ : s.diagInd Set.univ = s.total.id := by
  simp [diagInd]

@[simp] theorem diagInd_empty : s.diagInd ∅ = s.total.zero s.total := by
  refine Arr.ext rfl rfl fun x => s.el_ext ((s.diagInd_on ∅).apply_mem x) (s.total.full.zero_mem) fun i => ?_
  simp [pr_diagInd_apply, Ob.zero_apply]

variable [C.Length] [C.Ranked]

theorem el_ext_pos {x y : C.El} (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (h : ∀ i, 0 < (s.part i).rk → s.pr i x = s.pr i y) :
    x = y := by
  refine s.el_ext hx hy fun i => ?_
  rcases (s.part i).rk_nonneg.eq_or_lt with hi | hi
  · have g (z) := s.pr_mem i z
    simp only [Ob.rk_eq_zero.mp hi.symm, Cut.mem_bot] at g
    rw [g, g]
  · exact h i hi

theorem diagSign_congr {a b : ι → ZMod 2} (h : ∀ i, 0 < (s.part i).rk → a i = b i) :
    s.diagSign a = s.diagSign b := by
  refine Arr.ext rfl rfl fun x => s.el_ext_pos ((s.diagSign_on a).apply_mem x) ((s.diagSign_on b).apply_mem x) fun i hi => ?_
  rw [pr_diagSign_apply, pr_diagSign_apply, h i hi]

theorem diagInd_congr {A B : Set ι} (h : ∀ i, 0 < (s.part i).rk → (i ∈ A ↔ i ∈ B)) :
    s.diagInd A = s.diagInd B := by
  refine Arr.ext rfl rfl fun x => s.el_ext_pos ((s.diagInd_on A).apply_mem x) ((s.diagInd_on B).apply_mem x) fun i hi => ?_
  simp only [pr_diagInd_apply, h i hi]

end Conjectures.Bsd.SeedC03.Sheet.Stack

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical
open Arr

variable {C : Sheet} {U V : C.Cut}

theorem NoTwo.exists_double [C.Length] [C.Ranked] (h : C.NoTwo)
    {X : C.Ob} (u : U ≤ X.full) {x : C.El} (hx : x ∈ U) :
    ∃ y ∈ U, y + y = x := by
  let f := X.id + X.id
  have src : f.src = X := rfl
  have ff {y} (hy : y ∈ X.full) : f y = y + y := by
    unfold f
    rw [Arr.add_apply (.refl _), Ob.id_apply hy]
  have m : f.Mono := by
    rw [mono_iff, src]
    exact fun y hy e => h X y hy ((ff hy).symm.trans e)
  have e : f.map U = U := by
    refine eq_of_len_eq (map_le_iff.mpr fun y hy => ?_) (m.len_map (src.symm ▸ u))
    rw [ff (u hy)]
    exact U.add_mem hy hy
  obtain ⟨y,hy,rfl⟩ := mem_map.mp (show x ∈ f.map U from e.symm ▸ hx)
  exact ⟨y,hy,(ff (u hy)).symm⟩

namespace Stack
variable {ι : Type*} [Finite ι] (s : C.Stack ι)
variable (a : ι → ZMod 2) {A B : Set ι}

theorem diagSign_add_self (x : C.El) (hx : x ∈ s.total.full) :
    s.diagSign a x + x = s.diagInd {i | a i = 0} x + s.diagInd {i | a i = 0} x := by
  refine s.el_ext (s.total.full.add_mem ((s.diagSign_on a).apply_mem x) hx)
    (s.total.full.add_mem ((s.diagInd_on _).apply_mem x) ((s.diagInd_on _).apply_mem x)) fun i => ?_
  by_cases a i = 0 <;> simp [pr_diagSign_apply, pr_diagInd_apply, *]

theorem map_diagSign_le (u : U ≤ s.total.full) (uv : U ≤ V)
    (h : (s.diagInd {i | a i = 0}).map U ≤ V) : (s.diagSign a).map U ≤ V :=
  map_le_iff.mpr fun x hx => by
    rw [eq_sub_of_add_eq (s.diagSign_add_self a x (u hx))]
    exact V.sub_mem (V.add_mem (map_le_iff.mp h x hx) (map_le_iff.mp h x hx)) (uv hx)

theorem map_diagSign_le_iff [C.Length] [C.Ranked] (g : C.NoTwo)
    (u : U ≤ s.total.full) (uv : U ≤ V) :
    (s.diagSign a).map U ≤ V ↔ (s.diagInd {i | a i = 0}).map U ≤ V := by
  refine ⟨fun h => map_le_iff.mpr fun x hx => ?_, s.map_diagSign_le a u uv⟩
  obtain ⟨y,hy,rfl⟩ := g.exists_double u hx
  simpa using show s.diagInd {i | a i = 0} y + s.diagInd {i | a i = 0} y ∈ V by
    rw [← s.diagSign_add_self a y (u hy)]
    exact V.add_mem (map_le_iff.mp h y hy) (uv hy)

theorem map_diagInd_compl_le (u : U ≤ s.total.full) (uv : U ≤ V)
    (h : (s.diagInd A).map U ≤ V) : (s.diagInd Aᶜ).map U ≤ V :=
  map_le_iff.mpr fun x hx => by
    rw [eq_sub_of_add_eq' (s.diagInd_add_compl_apply A (u hx))]
    exact V.sub_mem (uv hx) (map_le_iff.mp h x hx)

structure SplitInd (U : C.Cut) (A : Set ι) : Prop where
  le : U ≤ s.total.full
  map_le : (s.diagInd A).map U ≤ U

theorem splitInd_univ (u : U ≤ s.total.full) : s.SplitInd U Set.univ :=
  ⟨u, by simp [Ob.map_id]⟩

theorem splitInd_empty (u : U ≤ s.total.full) : s.SplitInd U ∅ :=
  ⟨u, by simp [Ob.map_zero_arr]⟩

theorem splitInd_iff_diagSign [C.Length] [C.Ranked] (g : C.NoTwo) (u : U ≤ s.total.full) :
    s.SplitInd U {i | a i = 0} ↔ (s.diagSign a).map U ≤ U := by
  rw [s.map_diagSign_le_iff a g u le_rfl]
  exact ⟨SplitInd.map_le, fun h => ⟨u,h⟩⟩

namespace SplitInd
variable {s}

theorem compl (h : s.SplitInd U A) : s.SplitInd U Aᶜ :=
  ⟨h.le, s.map_diagInd_compl_le h.le le_rfl h.map_le⟩

theorem inter (ha : s.SplitInd U A) (hb : s.SplitInd U B) : s.SplitInd U (A ∩ B) :=
  ⟨ha.le, by
    rw [diagInd_inter, map_comp]
    exact ((s.diagInd A).map_mono hb.map_le).trans ha.map_le⟩

theorem union (ha : s.SplitInd U A) (hb : s.SplitInd U B) : s.SplitInd U (A ∪ B) := by
  simpa only [Set.compl_inter, compl_compl] using (ha.compl.inter hb.compl).compl

theorem iUnion {κ : Type*} [Finite κ] (u : U ≤ s.total.full) {f : κ → Set ι}
    (h : ∀ i, s.SplitInd U (f i)) : s.SplitInd U (⋃ i, f i) := by
  have all (b : Finset κ) : s.SplitInd U (⋃ i ∈ b, f i) := by
    induction b using Finset.induction with
    | empty => simpa using s.splitInd_empty u
    | insert i b _ ih => simpa using (h i).union ih
  let := Fintype.ofFinite κ
  simpa using all Finset.univ

theorem iInter {κ : Type*} [Finite κ] (u : U ≤ s.total.full) {f : κ → Set ι}
    (h : ∀ i, s.SplitInd U (f i)) : s.SplitInd U (⋂ i, f i) := by
  simpa using (iUnion u fun i => (h i).compl).compl

theorem of_separates (u : U ≤ s.total.full)
    (h : ∀ i ∈ A, ∀ j ∉ A, ∃ B, i ∈ B ∧ j ∉ B ∧ s.SplitInd U B) :
    s.SplitInd U A := by
  choose B hi hj b using fun (i : A) (j : ↥(Aᶜ)) => h i i.2 j j.2
  have e : A = ⋃ i, ⋂ j, B i j := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun hx => ⟨⟨x,hx⟩,hi _⟩,
      fun ⟨i,hx⟩ => by_contra fun k => hj i ⟨x,k⟩ (hx _)⟩

  rw [e]
  exact iUnion u fun i => iInter u (b i)

theorem mem (h : s.SplitInd U A) {x : C.El} (hx : x ∈ U) :
    s.diagInd A x ∈ U ⊓ s.mask A :=
  ⟨map_le_iff.mp h.map_le x hx, s.diagInd_mem A x⟩

theorem eq (h : s.SplitInd U A) :
    U ⊓ s.mask A ⊔ U ⊓ s.mask Aᶜ = U := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  intro x hx
  rw [← s.diagInd_add_compl_apply A (h.le hx)]
  exact Cut.add_mem _ ((show U ⊓ s.mask A ≤ _ from le_sup_left) (h.mem hx))
    ((show U ⊓ s.mask Aᶜ ≤ _ from le_sup_right) (h.compl.mem hx))

theorem of_eq (e : U ≤ U ⊓ s.mask A ⊔ U ⊓ s.mask Aᶜ) : s.SplitInd U A := by
  refine ⟨e.trans (sup_le (inf_le_right.trans (s.mask_le_full _))
    (inf_le_right.trans (s.mask_le_full _))), ((s.diagInd A).map_mono e).trans ?_⟩
  rw [Arr.map_sup]
  refine sup_le (map_le_iff.mpr fun x hx => ?_) ?_
  · rw [s.diagInd_of_mem hx.2]; exact hx.1
  · rw [← ker_diagInd]
    exact ((s.diagInd A).map_mono inf_le_right).trans (by simp [Arr.map_ker])

end SplitInd

theorem map_diagSign_twice (u : U ≤ s.total.full) :
    (s.diagSign a).map ((s.diagSign a).map U) = U := by
  rw [← map_comp, diagSign_self, Ob.map_id, inf_of_le_left u]

theorem inf_map_diagSign [C.Length] [C.Ranked] (g : C.NoTwo)
    (u : U ≤ s.total.full) :
    U ⊓ (s.diagSign a).map U =
      U ⊓ s.mask {i | a i = 0} ⊔ U ⊓ s.mask {i | a i = 0}ᶜ := by
  let A := {i | a i = 0}
  have inv : s.SplitInd (U ⊓ (s.diagSign a).map U) A := by
    rw [s.splitInd_iff_diagSign a g (inf_le_left.trans u),
      (s.iso_diagSign a).mono.map_inf, s.map_diagSign_twice a u, inf_comm]
  refine le_antisymm (inv.eq.ge.trans (sup_le_sup (inf_le_inf inf_le_left le_rfl)
    (inf_le_inf inf_le_left le_rfl))) ?_
  let V := U ⊓ s.mask A ⊔ U ⊓ s.mask Aᶜ
  have split : s.SplitInd V A := SplitInd.of_eq (sup_le_sup
    (le_inf le_sup_left inf_le_right) (le_inf le_sup_right inf_le_right))
  have vu : V ≤ U := sup_le inf_le_left inf_le_left
  exact le_inf vu ((s.map_diagSign_twice a split.le).ge.trans ((s.diagSign a).map_mono
    ((s.map_diagSign_le a split.le le_rfl split.map_le).trans vu)))

theorem disjoint_mask_compl (A : Set ι) : Disjoint (s.mask A) (s.mask Aᶜ) := by
  rw [disjoint_iff, ← mask_inter]
  simp

theorem len_inf_map_diagSign [C.Length] [C.Ranked] (g : C.NoTwo)
    (u : U ≤ s.total.full) :
    len (U ⊓ (s.diagSign a).map U) =
      len (U ⊓ s.mask {i | a i = 0}) + len (U ⊓ s.mask {i | a i = 0}ᶜ) := by
  rw [s.inf_map_diagSign a g u, ← len_val,
    ((s.disjoint_mask_compl _).mono inf_le_right inf_le_right).eq_bot]
  simp

end Stack

end Conjectures.Bsd.SeedC03.Sheet

end P14StackSign

section P14StackBox

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}
variable [C.Length] [C.Complete]
open scoped unitInterval

section
variable [Fintype ι] (s : C.Stack ι)

abbrev Gr := WProd (fun i => Set.Iic (s.part i).full) (fun _ => ⟨1, one_pos⟩)

def ungrade (U : s.Gr) : Set.Iic s.total.full :=
  ⟨s.box (fun i => U i), s.box_le_full _⟩

omit [C.Length] [C.Complete] in
theorem coe_ungrade (U : s.Gr) : (s.ungrade U : C.Cut) = s.box fun i => U i := rfl

theorem embed_ungrade : Embed 1 s.ungrade where
  nonneg := zero_le_one
  top := Subtype.ext s.box_full
  mono := fun _ _ h => show (s.box _ : C.Cut) ≤ s.box _ from s.box_mono h
  len_eq U := by
    rw [WProd.len_eq]
    change len (s.box (fun i => U i)) = _
    rw [s.len_box (fun i => (U i).2)]
    simp only [one_mul]
    rfl
  inf U V := Subtype.ext (s.box_inf (fun i => U i) (fun i => V i))

variable (x y : ∀ i, (s.part i).Flag)

theorem boxFlag_eq_push :
    s.boxFlag x = pushF s.ungrade (WProd.join x) :=
  Ob.ofCuts_eq fun t => by
    rw [atCut_pushF s.embed_ungrade.toPush, WProd.cut_join]
    rfl

theorem pair_boxFlag :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (s.boxFlag x) (s.boxFlag y) = ∑ i, Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (x i) (y i) := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.pair_pushF, WProd.pair_get]
  simp

theorem len_boxFlag : len (s.boxFlag x) = ∑ i, len (x i) := by
  rw [boxFlag_eq_push, s.embed_ungrade.len_pushF, WProd.len_get]
  simp

theorem size_boxFlag_sq : size (s.boxFlag x) ^ 2 = ∑ i, size (x i) ^ 2 := by
  simp only [← pair_self, pair_boxFlag]

theorem gap_boxFlag : gap (s.boxFlag x) (s.boxFlag y) = ∑ i, gap (x i) (y i) := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.gap_pushF, WProd.gap_get]
  simp

theorem dist_boxFlag_sq :
    dist (s.boxFlag x) (s.boxFlag y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.dist_pushF_sq, WProd.dist_sq_get]
  simp

theorem displ_boxFlag :
    displ (s.boxFlag x) (s.boxFlag y) = ∑ i, displ (x i) (y i) := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.displ_pushF, WProd.displ_get]
  simp

theorem pushF_ungrade (z : F s.Gr) :
    pushF s.ungrade z = s.boxFlag (WProd.get z) := by
  rw [boxFlag_eq_push, WProd.join_get]

end

variable [Finite ι] (s : C.Stack ι) (x y : ∀ i, (s.part i).Flag)

theorem atCut_boxFlag (t : ℝ) :
    (s.boxFlag x).atCut t = s.box fun i => (x i).atCut t := by
  let := Fintype.ofFinite ι
  rw [boxFlag_eq_push, atCut_pushF s.embed_ungrade.toPush, WProd.cut_join]
  rfl

theorem map_pr_boxFlag (t : ℝ) (i : ι) :
    (s.pr i).map ((s.boxFlag x).atCut t) = (x i).atCut t := by
  rw [atCut_boxFlag, map_pr_box _ (fun j => (x j).atCut_le t)]

theorem comap_inc_boxFlag (t : ℝ) (i : ι) :
    (s.inc i).comap ((s.boxFlag x).atCut t) = (x i).atCut t := by
  rw [atCut_boxFlag, comap_inc_box _ (fun j => (x j).atCut_le t)]

theorem boxFlag_le : s.boxFlag x ≤ s.boxFlag y ↔ ∀ i, x i ≤ y i := by
  simp only [le_iff_atCut, atCut_boxFlag,
    box_le_box_iff _ (fun i => (x i).atCut_le _)]
  exact forall_comm

theorem boxFlag_inj : s.boxFlag x = s.boxFlag y ↔ ∀ i, x i = y i := by
  simp only [le_antisymm_iff, boxFlag_le, forall_and]

theorem boxFlag_anchor (a : ℝ) :
    s.boxFlag (fun _ => anchor a) = anchor a := by
  refine atCut_ext fun t => ?_
  rw [atCut_boxFlag]
  by_cases t ≤ a <;> simp [atCut_anchor, *]

@[simp] theorem boxFlag_zero : s.boxFlag (fun _ => 0) = 0 := by
  simpa using s.boxFlag_anchor 0

theorem boxFlag_inf :
    s.boxFlag (fun i => x i ⊓ y i) = s.boxFlag x ⊓ s.boxFlag y := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x, s.boxFlag_eq_push y,
    ← s.embed_ungrade.pushF_inf, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_sup :
    s.boxFlag (fun i => x i ⊔ y i) = s.boxFlag x ⊔ s.boxFlag y := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x, s.boxFlag_eq_push y,
    ← s.embed_ungrade.pushF_sup, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_shift (a : ℝ) :
    s.boxFlag (fun i => shift (x i) a) = shift (s.boxFlag x) a := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x,
    ← s.embed_ungrade.toPush.pushF_shift, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_dil (a : ℝ) :
    s.boxFlag (fun i => dil a (x i)) = dil a (s.boxFlag x) := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x,
    ← s.embed_ungrade.toPush.pushF_dil, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_chord (a : I) :
    s.boxFlag (fun i => chord (x i) (y i) a) = chord (s.boxFlag x) (s.boxFlag y) a := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x, s.boxFlag_eq_push y,
    ← s.embed_ungrade.pushF_chord, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_cadd :
    s.boxFlag (fun i => cadd (x i) (y i)) = cadd (s.boxFlag x) (s.boxFlag y) := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x, s.boxFlag_eq_push y,
    ← s.embed_ungrade.pushF_cadd, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_clip (a b : ℝ) :
    s.boxFlag (fun i => clip (x i) a b) = clip (s.boxFlag x) a b := by
  refine atCut_ext fun t => ?_
  rw [atCut_boxFlag, atCut_clip, atCut_boxFlag]
  by_cases t ≤ a <;> by_cases t ≤ b <;> simp [atCut_clip, *]

theorem inCap_boxFlag (a b : ℝ) :
    InCap a b (s.boxFlag x) ↔ ∀ i, InCap a b (x i) := by
  change anchor a ≤ s.boxFlag x ∧ _ ↔ _
  rw [← s.boxFlag_anchor, ← s.boxFlag_anchor b, boxFlag_le, boxFlag_le, ← forall_and]
  rfl

theorem simple_boxFlag :
    Simple (s.boxFlag x) ↔ ∀ i, Simple (x i) := by
  simp only [simple_iff_atCut]
  constructor
  · intro h i
    apply (h.image (s.pr i).map).subset
    rintro _ ⟨t, rfl⟩
    exact ⟨_, Set.mem_range_self t, s.map_pr_boxFlag x t i⟩
  · intro h
    apply ((Set.Finite.pi' h).image s.box).subset
    rintro _ ⟨t, rfl⟩
    exact ⟨_, fun _ => Set.mem_range_self t, (s.atCut_boxFlag x t).symm⟩

theorem boxFlag_reindex {κ : Type*} [Finite κ] (e : κ ≃ ι) :
    (s.reindex e).boxFlag (fun i => x (e i)) = s.boxFlag x :=
  atCut_ext fun t => by
    erw [atCut_boxFlag]
    exact (s.reindex_box e _).trans (s.atCut_boxFlag x t).symm

theorem continuous_boxFlag : Continuous s.boxFlag := by
  let := Fintype.ofFinite ι
  rw [funext s.boxFlag_eq_push]
  exact s.embed_ungrade.toPush.continuous_pushF.comp WProd.continuous_join

end Conjectures.Bsd.SeedC03.Sheet.Stack

namespace Conjectures.Bsd.SeedC03.Sheet.Stack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}
variable [C.Length] [C.Complete]

theorem atCut_chargeFlag [Finite ι] (s : C.Stack ι) (a : ι → ℝ) (t : ℝ) :
    (s.chargeFlag a).atCut t = s.mask {i | t ≤ a i} := by
  rw [chargeFlag, atCut_boxFlag, mask]
  apply congrArg; funext i
  by_cases t ≤ a i <;> simp [atCut_anchor, *]

section
variable [Fintype ι] (s : C.Stack ι)

def blocks : Blocks (Set.Iic s.total.full) ι where
  block i := ⟨s.mask {i}, s.mask_le_full _⟩
  cover := by
    apply eq_of_forall_ge_iff
    intro U
    rw [iSup_le_iff]
    change (∀ i, s.mask {i} ≤ U) ↔ s.total.full ≤ (U : C.Cut)
    simp only [mask_singleton]
    simpa using (s.mask_le_iff (A := Set.univ) (U := U)).symm
  mass := by
    change ∑ i, len (s.mask {i}) = s.total.rk
    simp [len_mask, rk_total]

theorem coe_block (i : ι) :
    (s.blocks.block i : C.Cut) = s.mask {i} := rfl

theorem coe_mask (A : Set ι) :
    (s.blocks.mask A : C.Cut) = s.mask A := by
  suffices s.blocks.mask A = ⟨s.mask A, s.mask_le_full _⟩ from congrArg Subtype.val this
  apply eq_of_forall_ge_iff
  intro U
  simp only [Blocks.mask, iSup_le_iff]
  change (∀ i ∈ A, s.mask {i} ≤ U) ↔ s.mask A ≤ U
  simp only [mask_singleton]
  exact s.mask_le_iff.symm

@[simp] theorem len_block (i : ι) : len (s.blocks.block i) = (s.part i).rk := by
  change len (s.mask {i}) = _
  simp [len_mask]

theorem chargeFlag_eq (a : ι → ℝ) : s.chargeFlag a = s.blocks.flag a :=
  atCut_ext fun t => by rw [atCut_chargeFlag, F.atCut, Blocks.cut_flag, coe_mask]

theorem width_eq (x : s.total.Flag) (a : ι → ℝ) :
    s.width x a = s.blocks.width x a := by
  simp only [width, Blocks.width, chargeFlag_eq]

theorem pair_chargeFlag (x : ∀ i, (s.part i).Flag) (a : ι → ℝ) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (s.boxFlag x) (s.chargeFlag a) = ∑ i, a i * len (x i) := by
  simp only [chargeFlag, pair_boxFlag, pair_anchor]

theorem size_chargeFlag_sq (a : ι → ℝ) :
    size (s.chargeFlag a) ^ 2 = ∑ i, (s.part i).rk * a i ^ 2 := by
  simp only [chargeFlag_eq, Blocks.size_sq_flag, len_block]

theorem size_chargeFlag (a : ι → ℝ) :
    size (s.chargeFlag a) = Real.sqrt (∑ i, (s.part i).rk * a i ^ 2) := by
  simp only [chargeFlag_eq, Blocks.size_flag, len_block]

end

variable [Finite ι] (s : C.Stack ι)

theorem width_boxFlag (x : ∀ i, (s.part i).Flag) (a : ι → ℝ) :
    s.width (s.boxFlag x) a = 0 := by
  let := Fintype.ofFinite ι
  simp [width, pair_chargeFlag]

theorem chargeFlag_const (a : ℝ) :
    s.chargeFlag (fun _ => a) = anchor a := s.boxFlag_anchor a

@[simp] theorem chargeFlag_zero : s.chargeFlag 0 = 0 :=
  (s.chargeFlag_const 0).trans (by simp)

theorem simple_chargeFlag (a : ι → ℝ) : Simple (s.chargeFlag a) := by
  rw [chargeFlag, simple_boxFlag]; exact fun _ => simple_anchor _

theorem continuous_chargeFlag : Continuous s.chargeFlag :=
  s.continuous_boxFlag.comp (continuous_pi fun i => continuous_anchor.comp (continuous_apply i))

theorem chargeFlag_add (c r : ι → ℝ) :
    s.chargeFlag (c + r) = cadd (s.chargeFlag c) (s.chargeFlag r) := by
  let := Fintype.ofFinite ι
  simp only [chargeFlag_eq]
  exact s.blocks.flag_add c r

theorem chargeFlag_smul {a : ℝ} (ha : 0 ≤ a) (c : ι → ℝ) :
    s.chargeFlag (a • c) = dil a (s.chargeFlag c) := by
  let := Fintype.ofFinite ι
  simp only [chargeFlag_eq]
  exact s.blocks.flag_smul ha c

@[simp] theorem size_chargeFlag_neg (c : ι → ℝ) :
    size (s.chargeFlag (-c)) = size (s.chargeFlag c) := by
  let := Fintype.ofFinite ι
  simp only [chargeFlag_eq]
  exact s.blocks.size_flag_neg c

theorem dist_chargeFlag (c r : ι → ℝ) :
    dist (s.chargeFlag c) (s.chargeFlag r) = size (s.chargeFlag (c - r)) := by
  let := Fintype.ofFinite ι
  simp only [chargeFlag_eq]
  exact s.blocks.dist_flag c r

@[simp] theorem width_zero (x : s.total.Flag) : s.width x 0 = 0 := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_zero x

@[simp] theorem width_neg (x : s.total.Flag) (c : ι → ℝ) : s.width x (-c) = s.width x c := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_neg x c

theorem width_add_le (x : s.total.Flag) (c r : ι → ℝ) :
    s.width x (c + r) ≤ s.width x c + s.width x r := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_add_le x c r

theorem width_nonneg (x : s.total.Flag) (c : ι → ℝ) : 0 ≤ s.width x c := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_nonneg x c

theorem width_smul (x : s.total.Flag) (a : ℝ) (c : ι → ℝ) :
    s.width x (a • c) = |a| * s.width x c := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_smul x a c

theorem width_sub (x : s.total.Flag) (c r : ι → ℝ) :
    |s.width x c - s.width x r| ≤ s.width x (c - r) := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_sub x c r

theorem width_dist (x y : s.total.Flag) (c : ι → ℝ) :
    |s.width x c - s.width y c| ≤ 2 * dist x y * size (s.chargeFlag c) := by
  let := Fintype.ofFinite ι
  simp only [width_eq, chargeFlag_eq]
  exact s.blocks.width_dist x y c

theorem width_le (x : s.total.Flag) (c : ι → ℝ) :
    s.width x c ≤ 2 * size x * size (s.chargeFlag c) := by
  let := Fintype.ofFinite ι
  simp only [width_eq, chargeFlag_eq]
  exact s.blocks.width_le x c

theorem width_cap {x : s.total.Flag} {L : ℝ} (h : InCap (-L) L x) (c : ι → ℝ) :
    |s.width x c| ≤ 2 * L * Real.sqrt s.total.rk * size (s.chargeFlag c) := by
  rw [abs_of_nonneg (s.width_nonneg x c), mul_assoc 2 L, ← Ob.rate_flag]
  exact (s.width_le _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.size_le_sqrt (by norm_num)) (size_nonneg _))

theorem chargeFlag_congr {c d : ι → ℝ} (h : ∀ i, 0 < (s.part i).rk → c i = d i) :
    s.chargeFlag c = s.chargeFlag d := by
  let := Fintype.ofFinite ι
  rw [← dist_eq_zero, dist_chargeFlag, size_chargeFlag]
  have : ∑ i, (s.part i).rk * (c - d) i ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (s.part i).rk_nonneg.eq_or_lt with hr | hr
    · rw [← hr, zero_mul]
    · simp [h i hr]
  rw [this, Real.sqrt_zero]

theorem width_congr (x : s.total.Flag) {c d : ι → ℝ}
    (h : ∀ i, 0 < (s.part i).rk → c i = d i) :
    s.width x c = s.width x d := by
  have h' : s.chargeFlag (-c) = s.chargeFlag (-d) :=
    s.chargeFlag_congr fun i hi => congrArg Neg.neg (h i hi)
  rw [width, width, s.chargeFlag_congr h, h']

end Conjectures.Bsd.SeedC03.Sheet.Stack

end P14StackBox

end

/-
Adapted from OpenAI, openai/math, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
BSD/RADCOM/C05/Geom/NoTwo.lean
BSD/RADCOM/C05/Swing/Clearance.lean
BSD/RADCOM/C05/Geom/StackFlag.lean
BSD/RADCOM/C05/Geom/StackGrade.lean
BSD/RADCOM/C05/Geom/StackMask.lean
BSD/RADCOM/C05/Geom/GradeCut.lean
BSD/RADCOM/C05/Geom/StackSign.lean
BSD/RADCOM/C05/Geom/SplitInd.lean
BSD/RADCOM/C05/Geom/StackBox.lean
BSD/RADCOM/C05/Geom/StackWidth.lean
This version uses the verified BSD definitions and replaces project operators and tactics
with explicit terms and proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
