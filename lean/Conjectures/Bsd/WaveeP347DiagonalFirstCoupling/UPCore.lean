import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.WallFreeze

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open Filter
open scoped Classical Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerWaveEV1

/-! ## 1. Free ultrafilters on `ℕ` -/

lemma freeUl_le_atTop (U : Ultrafilter ℕ) [h : FreeUl U] : (U : Filter ℕ) ≤ atTop := by
  obtain ⟨n, hn⟩ := h.exists_nat
  have hnp : ∀ k : ℕ, ({k} : Set ℕ) ∉ (U : Filter ℕ) := by
    intro k hk
    have h1 : ∀ᶠ i in (U : Filter ℕ), n k + 1 ≤ n i :=
      hn.eventually (eventually_ge_atTop (n k + 1))
    obtain ⟨i, hi1, hi2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hk h1)
    change n k + 1 ≤ n i at hi2
    rw [Set.mem_singleton_iff.mp hi1] at hi2
    omega
  intro s hs
  rw [mem_atTop_sets] at hs
  obtain ⟨N, hN⟩ := hs
  have hfin : (Set.Iio N).Finite := Set.finite_lt_nat N
  have hnot : Set.Iio N ∉ (U : Filter ℕ) := by
    intro hmem
    have hbu : (⋃ k ∈ Set.Iio N, ({k} : Set ℕ)) ∈ U := by
      have : (⋃ k ∈ Set.Iio N, ({k} : Set ℕ)) = Set.Iio N := Set.biUnion_of_singleton _
      rw [this]; exact hmem
    obtain ⟨k, _, hsing⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).mp hbu
    exact hnp k hsing
  have hcomp : (Set.Iio N)ᶜ ∈ (U : Filter ℕ) := Ultrafilter.compl_mem_iff_notMem.mpr hnot
  have hci : Set.Ici N ∈ (U : Filter ℕ) := by
    have heq : (Set.Iio N)ᶜ = Set.Ici N := by ext x; simp
    rwa [← heq]
  exact Filter.mem_of_superset hci fun i hi => hN i hi

lemma freeUl_hyperfilter_nat : FreeUl (Filter.hyperfilter ℕ) := by
  refine ⟨id, ?_⟩
  rw [tendsto_id']
  intro s hs
  rw [mem_atTop_sets] at hs
  obtain ⟨N, hN⟩ := hs
  have hci : Set.Ici N ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
    Filter.hyperfilter_le_cofinite (by
      rw [Filter.mem_cofinite]
      exact (Set.finite_lt_nat N).subset fun x hx => by simpa using hx)
  exact Filter.mem_of_superset hci fun i hi => hN i hi

/-! ## 2. Public `UPP` wrappers and `Fits` API -/

abbrev udata {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : UP.Data U C (UPP.upSheet U C) :=
  (UPP.model U C).data

abbrev uob {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (X : ∀ i, (C i).Ob) : (UPP.upSheet U C).Ob :=
  (udata U C).ob X

abbrev ucut {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (A : ∀ i, (C i).Cut) : (UPP.upSheet U C).Cut :=
  (udata U C).cut A

abbrev uarr {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (f : ∀ i, (C i).Arr) : (UPP.upSheet U C).Arr :=
  (udata U C).arr f

section FitsAPI

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob} {A B : ∀ i, (C i).Cut} {f g : ∀ i, (C i).Arr}

lemma fits_const {D : Sheet} [D.Length] (X : D.Ob) :
    UP.Fits (C := fun _ : ι => D) U (fun _ => X) :=
  ⟨X.rk, Eventually.of_forall fun _ => le_rfl⟩

lemma fitsArr_const {D : Sheet} [D.Length] (f : D.Arr) :
    UP.FitsArr (C := fun _ : ι => D) U (fun _ => f) :=
  ⟨fits_const f.src, fits_const f.tgt⟩

lemma fitsCut_const {D : Sheet} [D.Length] (U₀ : D.Cut) (h : ∃ X : D.Ob, U₀ ≤ X.full) :
    UP.FitsCut (C := fun _ : ι => D) U (fun _ => U₀) := by
  obtain ⟨X, hX⟩ := h
  exact (UP.FitsCut.full (fits_const X)).mono (Eventually.of_forall fun _ => hX)

lemma fits_of_le (hx : UP.Fits U X) (h : ∀ᶠ i in (U : Filter ι), (Y i).rk ≤ (X i).rk) :
    UP.Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h1, h2⟩ => h1.trans h2⟩

lemma fits_congr (hx : UP.Fits U X) (h : ∀ᶠ i in (U : Filter ι), X i = Y i) :
    UP.Fits U Y :=
  fits_of_le hx (h.mono fun _ he => le_of_eq (congrArg Ob.rk he.symm))

lemma fits_of_tendsto {r : ℝ} (h : Tendsto (fun i => (X i).rk) U (𝓝 r)) :
    UP.Fits U X := by
  obtain ⟨b, hb⟩ := exists_gt r
  exact ⟨b, h.eventually (ge_mem_nhds hb)⟩

lemma fits_zero : UP.Fits U (C := C) (fun _ => 0) :=
  ⟨0, Eventually.of_forall fun i => by rw [Ob.rk, Ob.full_zero, Cut.len_bot]⟩

lemma fits_plus (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    UP.Fits U (fun i => (X i).plus (Y i)) := by
  obtain ⟨bx, hbx⟩ := hx
  obtain ⟨by', hby⟩ := hy
  exact ⟨bx + by', (hbx.and hby).mono fun i ⟨h1, h2⟩ => by rw [Ob.rk_plus]; linarith⟩

lemma fitsArr_of_on (hx : UP.Fits U X) (hy : UP.Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), (f i).On (X i) (Y i)) : UP.FitsArr U f :=
  ⟨fits_congr hx (h.mono fun _ hf => hf.src.symm),
   fits_congr hy (h.mono fun _ hf => hf.tgt.symm)⟩

lemma fitsArr_of_par (hf : UP.FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (g i).Par (f i)) :
    UP.FitsArr U g := fitsArr_of_on hf.src hf.tgt h

lemma fitsArr_congr (hf : UP.FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), f i = g i) :
    UP.FitsArr U g := fitsArr_of_par hf (h.mono fun _ he => he ▸ ⟨rfl, rfl⟩)

lemma fitsArr_id (hx : UP.Fits U X) : UP.FitsArr U (fun i => (X i).id) := ⟨hx, hx⟩

lemma fitsArr_zero (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    UP.FitsArr U (fun i => (X i).zero (Y i)) := ⟨hx, hy⟩

lemma fitsArr_comp (hg : UP.FitsArr U g) (hf : UP.FitsArr U f) :
    UP.FitsArr U (fun i => (g i).comp (f i)) := ⟨hf.src, hg.tgt⟩

lemma fitsArr_neg (hf : UP.FitsArr U f) : UP.FitsArr U (fun i => -f i) := ⟨hf.src, hf.tgt⟩

lemma fitsArr_add (hf : UP.FitsArr U f) : UP.FitsArr U (fun i => f i + g i) := ⟨hf.src, hf.tgt⟩

lemma fitsArr_sub (hf : UP.FitsArr U f) : UP.FitsArr U (fun i => f i - g i) := ⟨hf.src, hf.tgt⟩

lemma fitsCut_full (hx : UP.Fits U X) : UP.FitsCut U (fun i => (X i).full) :=
  UP.FitsCut.full hx

lemma fitsCut_cut (hx : UP.Fits U X) (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    UP.FitsCut U A := (fitsCut_full hx).mono h

lemma fitsCut_bot : UP.FitsCut U (C := C) (fun _ => ⊥) :=
  fitsCut_cut fits_zero (Eventually.of_forall fun _ => bot_le)

lemma fitsCut_congr (ha : UP.FitsCut U A) (h : ∀ᶠ i in (U : Filter ι), A i = B i) :
    UP.FitsCut U B := ha.mono (h.mono fun _ he => he.ge)

lemma fitsCut_inf_left (hb : UP.FitsCut U B) : UP.FitsCut U (fun i => A i ⊓ B i) :=
  hb.mono (Eventually.of_forall fun _ => inf_le_right)

lemma fitsCut_inf_right (ha : UP.FitsCut U A) : UP.FitsCut U (fun i => A i ⊓ B i) :=
  ha.mono (Eventually.of_forall fun _ => inf_le_left)

lemma fitsCut_map (hf : UP.FitsArr U f) : UP.FitsCut U (fun i => (f i).map (A i)) :=
  fitsCut_cut hf.tgt (Eventually.of_forall fun i => ((f i).map_le_im _).trans (f i).im_le_full)

lemma fitsCut_comap (hf : UP.FitsArr U f) : UP.FitsCut U (fun i => (f i).comap (A i)) :=
  fitsCut_cut hf.src (Eventually.of_forall fun i => (f i).comap_le_full _)

lemma fitsCut_ker (hf : UP.FitsArr U f) : UP.FitsCut U (fun i => (f i).ker) :=
  fitsCut_comap hf

lemma fitsCut_im (hf : UP.FitsArr U f) : UP.FitsCut U (fun i => (f i).im) :=
  fitsCut_map hf

lemma fits_sca [∀ i, (C i).Linear KB] (hx : UP.Fits U X) (a : KB) :
    UP.FitsArr U (fun i => (X i).sca a) :=
  fitsArr_of_on hx hx (Eventually.of_forall fun i => (Linear.scalar a).on (X i))

lemma fits_one [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength] :
    UP.Fits U (C := C) (fun _ => 1) :=
  ⟨1, Eventually.of_forall fun i => by
    change len (1 : (C i).Ob).full ≤ 1
    rw [Rectangle.full_one, ProductLength.len_one]⟩

lemma fits_mul [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    UP.Fits U (fun i => X i * Y i) := by
  obtain ⟨bx, hbx⟩ := hx; obtain ⟨by', hby⟩ := hy
  refine ⟨bx * by', (hbx.and hby).mono fun i ⟨h1, h2⟩ => ?_⟩
  have hrm : (X i * Y i).rk = (X i).rk * (Y i).rk := by
    change len (X i * Y i).full = len (X i).full * len (Y i).full
    rw [Rectangle.full_mul]
    exact ProductLength.len_mul le_rfl le_rfl
  rw [hrm]
  exact mul_le_mul h1 h2 (Ob.rk_nonneg _) ((Ob.rk_nonneg _).trans h1)

lemma fitsArr_mul [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    UP.FitsArr U (fun i => f i * g i) :=
  ⟨by rw [show (fun i => (f i * g i).src) = fun i => (f i).src * (g i).src from
        funext fun i => Tensor.src_mul _ _]; exact fits_mul hf.src hg.src,
   by rw [show (fun i => (f i * g i).tgt) = fun i => (f i).tgt * (g i).tgt from
        funext fun i => Tensor.tgt_mul _ _]; exact fits_mul hf.tgt hg.tgt⟩

lemma fitsArr_braid [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    UP.FitsArr U (fun i => Tensor.braid (X i) (Y i)) :=
  fitsArr_of_on (fits_mul hx hy) (fits_mul hy hx)
    (Eventually.of_forall fun i => Tensor.braid_on (X i) (Y i))

end FitsAPI

/-! ## 3. Basic `uob` / `ucut` / `uarr` lemmas -/

section BasicUP

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob} {A B : ∀ i, (C i).Cut} {f g : ∀ i, (C i).Arr}

lemma uob_congr (h : ∀ᶠ i in (U : Filter ι), X i = Y i) : uob U X = uob U Y :=
  (udata U C).ob_congr h

lemma ucut_congr (h : ∀ᶠ i in (U : Filter ι), A i = B i) : ucut U A = ucut U B :=
  (udata U C).cut_congr h

lemma uarr_congr (h : ∀ᶠ i in (U : Filter ι), f i = g i) : uarr U f = uarr U g :=
  (udata U C).arr_congr h

lemma uob_reflect (hx : UP.Fits U X) (hy : UP.Fits U Y) (h : uob U X = uob U Y) :
    ∀ᶠ i in (U : Filter ι), X i = Y i := (udata U C).ob_reflect hx hy h

lemma uob_eq (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uob U X = uob U Y ↔ ∀ᶠ i in (U : Filter ι), X i = Y i :=
  ⟨uob_reflect hx hy, uob_congr⟩

lemma uob_lift (x : (UPP.upSheet U C).Ob) : ∃ X, UP.Fits U X ∧ uob U X = x :=
  (udata U C).ob_lift x

lemma ucut_lift (a : (UPP.upSheet U C).Cut) : ∃ A, UP.FitsCut U A ∧ ucut U A = a :=
  (udata U C).cut_lift a

lemma ucut_len (ha : UP.FitsCut U A) : Tendsto (fun i => len (A i)) U (𝓝 (len (ucut U A))) :=
  (udata U C).cut_len ha

lemma ucut_bot : ucut (C := C) U (fun _ => ⊥) = ⊥ := (udata U C).cut_bot

lemma ucut_inf (ha : UP.FitsCut U A) (hb : UP.FitsCut U B) :
    ucut U (fun i => A i ⊓ B i) = ucut U A ⊓ ucut U B := (udata U C).cut_inf ha hb

lemma ucut_sup (ha : UP.FitsCut U A) (hb : UP.FitsCut U B) :
    ucut U (fun i => A i ⊔ B i) = ucut U A ⊔ ucut U B := (udata U C).cut_sup ha hb

lemma ucut_full (hx : UP.Fits U X) : ucut U (fun i => (X i).full) = (uob U X).full :=
  (udata U C).cut_full hx

lemma uarr_src_eq (f : ∀ i, (C i).Arr) : (uarr U f).src = uob U (fun i => (f i).src) :=
  (udata U C).src_arr f

lemma uarr_tgt_eq (f : ∀ i, (C i).Arr) : (uarr U f).tgt = uob U (fun i => (f i).tgt) :=
  (udata U C).tgt_arr f

lemma uob_zero : uob (C := C) U (fun _ => 0) = 0 := (udata U C).ob_zero

lemma uarr_id (hx : UP.Fits U X) : uarr U (fun i => (X i).id) = (uob U X).id :=
  (udata U C).arr_id hx

lemma uarr_fst (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uarr U (fun i => (X i).fst (Y i)) = (uob U X).fst (uob U Y) := (udata U C).arr_fst hx hy

lemma uarr_snd (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uarr U (fun i => (X i).snd (Y i)) = (uob U X).snd (uob U Y) := (udata U C).arr_snd hx hy

lemma uarr_comp (hg : UP.FitsArr U g) (hf : UP.FitsArr U f) :
    uarr U (fun i => (g i).comp (f i)) = (uarr U g).comp (uarr U f) :=
  (udata U C).arr_comp hg hf

lemma uarr_add (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    uarr U (fun i => f i + g i) = uarr U f + uarr U g := (udata U C).arr_add hf hg

lemma ucut_map (hf : UP.FitsArr U f) (ha : UP.FitsCut U A) :
    ucut U (fun i => (f i).map (A i)) = (uarr U f).map (ucut U A) := (udata U C).cut_map hf ha

lemma ucut_comap (hf : UP.FitsArr U f) (ha : UP.FitsCut U A) :
    ucut U (fun i => (f i).comap (A i)) = (uarr U f).comap (ucut U A) := (udata U C).cut_comap hf ha

lemma uarr_src (h : ∀ᶠ i in (U : Filter ι), (f i).src = X i) : (uarr U f).src = uob U X :=
  (uarr_src_eq f).trans (uob_congr h)

lemma uarr_tgt (h : ∀ᶠ i in (U : Filter ι), (f i).tgt = X i) : (uarr U f).tgt = uob U X :=
  (uarr_tgt_eq f).trans (uob_congr h)

lemma uarr_on (h : ∀ᶠ i in (U : Filter ι), (f i).On (X i) (Y i)) :
    (uarr U f).On (uob U X) (uob U Y) :=
  ⟨uarr_src (h.mono fun _ hi => hi.src), uarr_tgt (h.mono fun _ hi => hi.tgt)⟩

lemma uarr_par_iff (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    (uarr U f).Par (uarr U g) ↔ ∀ᶠ i in (U : Filter ι), (f i).Par (g i) := by
  constructor
  · intro hp
    have hs := uob_reflect hf.src hg.src (by simpa only [uarr_src_eq] using hp.src)
    have ht := uob_reflect hf.tgt hg.tgt (by simpa only [uarr_tgt_eq] using hp.tgt)
    exact (hs.and ht).mono fun _ ⟨h1, h2⟩ => ⟨h1, h2⟩
  · intro h
    exact ⟨by rw [uarr_src_eq, uarr_src_eq]; exact uob_congr (h.mono fun _ hi => hi.src),
           by rw [uarr_tgt_eq, uarr_tgt_eq]; exact uob_congr (h.mono fun _ hi => hi.tgt)⟩

lemma ucut_mono (hb : UP.FitsCut U B) (h : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    ucut U A ≤ ucut U B := by
  rw [← inf_eq_left, ← ucut_inf (hb.mono h) hb]
  exact ucut_congr (h.mono fun _ => inf_eq_left.mpr)

lemma ucut_le (hx : UP.Fits U X) (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    ucut U A ≤ (uob U X).full := by
  rw [← ucut_full hx]; exact ucut_mono (fitsCut_full hx) h

lemma ucut_lift_le (hb : UP.FitsCut U B) {a} (ha : a ≤ ucut U B) :
    ∃ A, (∀ i, A i ≤ B i) ∧ ucut U A = a := by
  obtain ⟨A, h, rfl⟩ := ucut_lift a
  exact ⟨fun i => A i ⊓ B i, fun _ => inf_le_right, (ucut_inf h hb).trans (inf_eq_left.mpr ha)⟩

lemma ucut_lift_on (hx : UP.Fits U X) {a} (ha : a ≤ (uob U X).full) :
    ∃ A, (∀ i, A i ≤ (X i).full) ∧ ucut U A = a :=
  ucut_lift_le (fitsCut_full hx) ((ucut_full hx).symm ▸ ha)

lemma ucut_im (hf : UP.FitsArr U f) : ucut U (fun i => (f i).im) = (uarr U f).im := by
  unfold Arr.im
  rw [ucut_map hf (fitsCut_full hf.src), ucut_full hf.src, uarr_src_eq]

lemma ucut_ker (hf : UP.FitsArr U f) : ucut U (fun i => (f i).ker) = (uarr U f).ker := by
  unfold Arr.ker
  rw [ucut_comap hf fitsCut_bot, ucut_bot]

lemma uarr_mono (hf : UP.FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    (uarr U f).Mono := by
  change (uarr U f).ker = ⊥
  rw [← ucut_ker hf, ← ucut_bot (U := U) (C := C)]
  exact ucut_congr h

lemma uarr_epi (hf : UP.FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    (uarr U f).Epi := by
  change (uarr U f).im = (uarr U f).tgt.full
  rw [← ucut_im hf, uarr_tgt_eq, ← ucut_full hf.tgt]
  exact ucut_congr h

lemma uarr_iso (hf : UP.FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Iso) :
    (uarr U f).Iso :=
  ⟨uarr_mono hf (h.mono fun _ => And.left), uarr_epi hf (h.mono fun _ => And.right)⟩

lemma uarr_exact (hf : UP.FitsArr U f) (hg : UP.FitsArr U g)
    (h : ∀ᶠ i in (U : Filter ι), Exact (f i) (g i)) :
    Exact (uarr U f) (uarr U g) := by
  refine ⟨?_, ?_⟩
  · rw [uarr_tgt_eq, uarr_src_eq]
    exact uob_congr (h.mono fun _ hi => hi.mid)
  · rw [← ucut_im hf, ← ucut_ker hg]
    exact ucut_congr (h.mono fun _ hi => hi.eq)

lemma uob_plus (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uob U (fun i => (X i).plus (Y i)) = (uob U X).plus (uob U Y) := by
  have h := congrArg Arr.src (uarr_fst hx hy)
  rwa [uarr_src_eq] at h

lemma uob_rk (hx : UP.Fits U X) : Tendsto (fun i => (X i).rk) U (𝓝 (uob U X).rk) := by
  unfold Ob.rk
  rw [← ucut_full hx]
  exact ucut_len (fitsCut_full hx)

lemma uarr_len (hf : UP.FitsArr U f) : Tendsto (fun i => len (f i)) U (𝓝 (len (uarr U f))) := by
  have h := ucut_len (fitsCut_im hf)
  rwa [ucut_im hf] at h

lemma uarr_zero (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uarr U (fun i => (X i).zero (Y i)) = (uob U X).zero (uob U Y) := by
  have hs : (uarr U (fun i => (X i).zero (Y i))).src = uob U X :=
    uarr_src (Eventually.of_forall fun _ => rfl)
  have ht : (uarr U (fun i => (X i).zero (Y i))).tgt = uob U Y :=
    uarr_tgt (Eventually.of_forall fun _ => rfl)
  rw [← hs, ← ht, arr_eq_zero_iff_im ⟨rfl, rfl⟩]
  rw [← ucut_im (fitsArr_zero hx hy), ← ucut_bot (U := U) (C := C)]
  exact ucut_congr (Eventually.of_forall fun i => Ob.im_zero (X i) (Y i))

lemma uarr_neg (hf : UP.FitsArr U f) : uarr U (fun i => -f i) = -uarr U f := by
  have hp : (uarr U f).Par (uarr U (fun i => -f i)) :=
    ⟨by rw [uarr_src_eq, uarr_src_eq]; rfl, by rw [uarr_tgt_eq, uarr_tgt_eq]; rfl⟩
  have hsum : uarr U f + uarr U (fun i => -f i) = (uarr U f).src.zero (uarr U f).tgt := by
    rw [← uarr_add hf (fitsArr_neg hf), uarr_src_eq, uarr_tgt_eq, ← uarr_zero hf.src hf.tgt]
    refine uarr_congr (Eventually.of_forall fun i => ?_)
    refine arr_ext rfl rfl fun x _ => ?_
    rw [Arr.add_apply (f := f i) (g := -f i) ⟨rfl, rfl⟩, Arr.neg_apply, add_neg_cancel, Ob.zero_apply]
  refine arr_ext hp.src.symm hp.tgt.symm fun x _ => ?_
  have he := Arr.congr_apply hsum x
  rw [Arr.add_apply hp, Ob.zero_apply] at he
  rw [Arr.neg_apply]
  exact add_left_cancel (he.trans (add_neg_cancel _).symm)

lemma uarr_sub (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    uarr U (fun i => f i - g i) = uarr U f - uarr U g := by
  have h1 : (fun i => f i - g i) = fun i => f i + (-g i) := funext fun _ => rfl
  rw [h1, uarr_add hf (fitsArr_neg hg), uarr_neg hg]
  rfl

lemma uarr_inl (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uarr U (fun i => (X i).inl (Y i)) = (uob U X).inl (uob U Y) := by
  have hfst := uarr_fst hx hy
  have hsnd := uarr_snd hx hy
  have hfi : UP.FitsArr U (fun i => (X i).inl (Y i)) := ⟨hx, fits_plus hx hy⟩
  have h1 : ((uob U X).fst (uob U Y)).comp (uarr U (fun i => (X i).inl (Y i))) = (uob U X).id := by
    rw [← hfst, ← uarr_comp ⟨fits_plus hx hy, hx⟩ hfi, ← uarr_id hx]
    exact uarr_congr (Eventually.of_forall fun _ => Ob.fst_inl)
  have h2 : ((uob U X).snd (uob U Y)).comp (uarr U (fun i => (X i).inl (Y i))) = (uob U X).zero (uob U Y) := by
    rw [← hsnd, ← uarr_comp ⟨fits_plus hx hy, hy⟩ hfi, ← uarr_zero hx hy]
    exact uarr_congr (Eventually.of_forall fun _ => Ob.snd_inl)
  have htgt : (uarr U (fun i => (X i).inl (Y i))).tgt = (uob U X).plus (uob U Y) := by
    rw [uarr_tgt_eq, ← uob_plus hx hy]; rfl
  refine arr_ext (by rw [uarr_src_eq]; rfl) htgt fun x _ => ?_
  have hpair := (UPP.upSheet U C).pair_fst_snd (uob U X) (uob U Y) (uarr U (fun i => (X i).inl (Y i)) x)
  have hpr : (UPP.upSheet U C).pr ((UPP.upSheet U C).plus (uob U X) (uob U Y)) (uarr U (fun i => (X i).inl (Y i)) x) =
      uarr U (fun i => (X i).inl (Y i)) x := by
    have hmem : uarr U (fun i => (X i).inl (Y i)) x ∈ ((uob U X).plus (uob U Y)).full := by
      rw [← htgt]
      exact (UPP.upSheet U C).tgt_rule (uarr U _).good x
    exact (UPP.upSheet U C).pr_self ((UPP.upSheet U C).plus (uob U X) (uob U Y)) hmem
  rw [hpr] at hpair
  have hf := Arr.congr_apply h1 x
  have hs := Arr.congr_apply h2 x
  rw [Arr.comp_apply] at hf hs
  rw [Ob.zero_apply] at hs
  rw [← hpair]
  change (UPP.upSheet U C).inl (uob U X) (uob U Y) ((uob U X).fst (uob U Y) _) +
    (UPP.upSheet U C).inr (uob U X) (uob U Y) ((uob U X).snd (uob U Y) _) = _
  rw [hf, hs, map_zero, add_zero]
  change (UPP.upSheet U C).inl (uob U X) (uob U Y) ((UPP.upSheet U C).pr (uob U X) x) =
    (UPP.upSheet U C).inl (uob U X) (uob U Y) x
  exact (UPP.upSheet U C).src_rule ((UPP.upSheet U C).inl_rule (uob U X) (uob U Y)) x

lemma uarr_inr (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uarr U (fun i => (X i).inr (Y i)) = (uob U X).inr (uob U Y) := by
  have hfst := uarr_fst hx hy
  have hsnd := uarr_snd hx hy
  have hfi : UP.FitsArr U (fun i => (X i).inr (Y i)) := ⟨hy, fits_plus hx hy⟩
  have h1 : ((uob U X).fst (uob U Y)).comp (uarr U (fun i => (X i).inr (Y i))) = (uob U Y).zero (uob U X) := by
    rw [← hfst, ← uarr_comp ⟨fits_plus hx hy, hx⟩ hfi, ← uarr_zero hy hx]
    exact uarr_congr (Eventually.of_forall fun _ => Ob.fst_inr)
  have h2 : ((uob U X).snd (uob U Y)).comp (uarr U (fun i => (X i).inr (Y i))) = (uob U Y).id := by
    rw [← hsnd, ← uarr_comp ⟨fits_plus hx hy, hy⟩ hfi, ← uarr_id hy]
    exact uarr_congr (Eventually.of_forall fun _ => Ob.snd_inr)
  have htgt : (uarr U (fun i => (X i).inr (Y i))).tgt = (uob U X).plus (uob U Y) := by
    rw [uarr_tgt_eq, ← uob_plus hx hy]; rfl
  refine arr_ext (by rw [uarr_src_eq]; rfl) htgt fun x _ => ?_
  have hpair := (UPP.upSheet U C).pair_fst_snd (uob U X) (uob U Y) (uarr U (fun i => (X i).inr (Y i)) x)
  have hpr : (UPP.upSheet U C).pr ((UPP.upSheet U C).plus (uob U X) (uob U Y)) (uarr U (fun i => (X i).inr (Y i)) x) =
      uarr U (fun i => (X i).inr (Y i)) x := by
    have hmem : uarr U (fun i => (X i).inr (Y i)) x ∈ ((uob U X).plus (uob U Y)).full := by
      rw [← htgt]
      exact (UPP.upSheet U C).tgt_rule (uarr U _).good x
    exact (UPP.upSheet U C).pr_self ((UPP.upSheet U C).plus (uob U X) (uob U Y)) hmem
  rw [hpr] at hpair
  have hf := Arr.congr_apply h1 x
  have hs := Arr.congr_apply h2 x
  rw [Arr.comp_apply] at hf hs
  rw [Ob.zero_apply] at hf
  rw [← hpair]
  change (UPP.upSheet U C).inl (uob U X) (uob U Y) ((uob U X).fst (uob U Y) _) +
    (UPP.upSheet U C).inr (uob U X) (uob U Y) ((uob U X).snd (uob U Y) _) = _
  rw [hf, hs, map_zero, zero_add]
  change (UPP.upSheet U C).inr (uob U X) (uob U Y) ((UPP.upSheet U C).pr (uob U Y) x) =
    (UPP.upSheet U C).inr (uob U X) (uob U Y) x
  exact (UPP.upSheet U C).src_rule ((UPP.upSheet U C).inr_rule (uob U X) (uob U Y)) x

/-! ## 4. `Reg`, `Coker`, `Ab` on `UPP.upSheet` -/

def upRep (x : (UPP.upSheet U C).Ob) : ∀ i, (C i).Ob := (uob_lift x).choose
lemma fits_upRep (x : (UPP.upSheet U C).Ob) : UP.Fits U (upRep x) := (uob_lift x).choose_spec.1
lemma uob_upRep (x : (UPP.upSheet U C).Ob) : uob U (upRep x) = x := (uob_lift x).choose_spec.2
lemma upRep_uob (hx : UP.Fits U X) : ∀ᶠ i in (U : Filter ι), upRep (uob U X) i = X i :=
  uob_reflect (fits_upRep _) hx (uob_upRep _)

instance instUPReg [∀ i, (C i).Reg] : (UPP.upSheet U C).Reg where
  incl x a ha :=
    let A := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose
    uarr U (fun i => (upRep x i).incl (A i))
  incl_tgt x a ha := by
    dsimp only
    rw [uarr_tgt_eq]
    exact (uob_congr (Eventually.of_forall fun i => Ob.tgt_incl (upRep x i) _)).trans (uob_upRep x)
  incl_mono x a ha := by
    dsimp only
    let hA := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose_spec
    let A := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose
    have hf : UP.FitsArr U (fun i => (upRep x i).incl (A i)) :=
      ⟨fits_of_le (fits_upRep x) (Eventually.of_forall fun i => by
          rw [Ob.src_incl, Ob.rk_sub _ _ (hA.1 i)]; exact len_mono (hA.1 i)),
       fits_congr (fits_upRep x) (Eventually.of_forall fun i => (Ob.tgt_incl _ _).symm)⟩
    exact uarr_mono hf (Eventually.of_forall fun i => Ob.mono_incl (upRep x i) (A i))
  incl_im x a ha := by
    dsimp only
    let hA := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose_spec
    let A := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose
    have hf : UP.FitsArr U (fun i => (upRep x i).incl (A i)) :=
      ⟨fits_of_le (fits_upRep x) (Eventually.of_forall fun i => by
          rw [Ob.src_incl, Ob.rk_sub _ _ (hA.1 i)]; exact len_mono (hA.1 i)),
       fits_congr (fits_upRep x) (Eventually.of_forall fun i => (Ob.tgt_incl _ _).symm)⟩
    rw [← ucut_im hf, ← hA.2]
    exact ucut_congr (Eventually.of_forall fun i => Ob.im_incl (hA.1 i))

instance instUPCoker [∀ i, (C i).Coker] : (UPP.upSheet U C).Coker where
  proj x a ha :=
    let A := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose
    uarr U (fun i => (upRep x i).proj (A i))
  proj_src x a ha := by
    dsimp only
    rw [uarr_src_eq]
    exact (uob_congr (Eventually.of_forall fun i => Ob.src_proj (upRep x i) _)).trans (uob_upRep x)
  proj_epi x a ha := by
    dsimp only
    let hA := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose_spec
    let A := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose
    have hf : UP.FitsArr U (fun i => (upRep x i).proj (A i)) :=
      ⟨fits_congr (fits_upRep x) (Eventually.of_forall fun i => (Ob.src_proj _ _).symm),
       fits_of_le (fits_upRep x) (Eventually.of_forall fun i => by
          rw [Ob.tgt_proj, Ob.rk_quot _ _ (hA.1 i)]; linarith [Cut.len_nonneg (A i)])⟩
    exact uarr_epi hf (Eventually.of_forall fun i => Ob.epi_proj (upRep x i) (A i))
  proj_ker x a ha := by
    dsimp only
    let hA := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose_spec
    let A := (ucut_lift_on (fits_upRep x) (uob_upRep x ▸ ha)).choose
    have hf : UP.FitsArr U (fun i => (upRep x i).proj (A i)) :=
      ⟨fits_congr (fits_upRep x) (Eventually.of_forall fun i => (Ob.src_proj _ _).symm),
       fits_of_le (fits_upRep x) (Eventually.of_forall fun i => by
          rw [Ob.tgt_proj, Ob.rk_quot _ _ (hA.1 i)]; linarith [Cut.len_nonneg (A i)])⟩
    rw [← ucut_ker hf, ← hA.2]
    exact ucut_congr (Eventually.of_forall fun i => Ob.ker_proj (hA.1 i))

instance instUPAb [∀ i, (C i).Ab] : (UPP.upSheet U C).Ab where

/-! ## 5. One-sided fractions and functor descent (`desc_map`) -/

def Denom (U : Ultrafilter ι) {C : ι → Sheet} [∀ i, (C i).Length] (f : ∀ i, (C i).Arr) : Prop :=
  UP.FitsArr U f ∧
  Tendsto (fun i => len (f i).ker) U (𝓝 0) ∧
  Tendsto (fun i => (f i).tgt.rk - len (f i).im) U (𝓝 0)

lemma uarr_iso_iff_denom (hf : UP.FitsArr U f) : (uarr U f).Iso ↔ Denom U f := by
  have hk : Tendsto (fun i => len (f i).ker) U (𝓝 (len (uarr U f).ker)) := by
    rw [← ucut_ker hf]; exact ucut_len (fitsCut_ker hf)
  have hc : Tendsto (fun i => (f i).tgt.rk - len (f i).im) U
      (𝓝 ((uarr U f).tgt.rk - len (uarr U f).im)) := by
    rw [uarr_tgt_eq]
    exact (uob_rk hf.tgt).sub (uarr_len hf)
  constructor
  · intro hi
    have h1 : len (uarr U f).ker = 0 := by rw [hi.1, Cut.len_bot]
    have h2 : (uarr U f).tgt.rk - len (uarr U f).im = 0 := by
      have : len (uarr U f).im = (uarr U f).tgt.rk := hi.2.len_eq
      linarith
    exact ⟨hf, h1 ▸ hk, h2 ▸ hc⟩
  · rintro ⟨_, hker, hcok⟩
    have hm : (uarr U f).Mono := Cut.len_eq_zero.mp (tendsto_nhds_unique hk hker)
    have he : (uarr U f).Epi := epi_of_rk_le (by
      have hsub := tendsto_nhds_unique hc hcok
      change (uarr U f).tgt.rk ≤ len (uarr U f).im
      linarith)
    exact ⟨hm, he⟩

lemma exists_fraction [∀ i, (C i).Reg] (a : (UPP.upSheet U C).Arr) :
    ∃ (s f : ∀ i, (C i).Arr), Denom U s ∧ UP.FitsArr U f ∧
      (uarr U s).tgt = a.src ∧ a.comp (uarr U s) = uarr U f := by
  obtain ⟨X, hx, ex⟩ := uob_lift a.src
  obtain ⟨Y, hy, ey⟩ := uob_lift a.tgt
  have hz := fits_plus hx hy
  have hgle : a.graph ≤ (uob U (fun i => (X i).plus (Y i))).full := by
    rw [uob_plus hx hy, ex, ey]
    exact (a.src.id.pair a).im_le_full
  obtain ⟨A, hA, eA⟩ := ucut_lift_on hz hgle
  let b := fun i => ((X i).plus (Y i)).incl (A i)
  have hb : UP.FitsArr U b :=
    ⟨fits_of_le hz (Eventually.of_forall fun i => by
        change (((X i).plus (Y i)).incl (A i)).src.rk ≤ ((X i).plus (Y i)).rk
        rw [Ob.src_incl, Ob.rk_sub _ _ (hA i)]; exact len_mono (hA i)),
     fits_congr hz (Eventually.of_forall fun i => (Ob.tgt_incl _ _).symm)⟩
  let s := fun i => ((X i).fst (Y i)).comp (b i)
  let f := fun i => ((X i).snd (Y i)).comp (b i)
  have hs : UP.FitsArr U s := ⟨hb.src, hx⟩
  have hf : UP.FitsArr U f := ⟨hb.src, hy⟩
  have him : (uarr U b).im = a.graph := by
    rw [← ucut_im hb, ← eA]
    exact ucut_congr (Eventually.of_forall fun i => Ob.im_incl (hA i))
  have hbm : (uarr U b).Mono := uarr_mono hb (Eventually.of_forall fun i => Ob.mono_incl _ _)
  have hfst_b : uarr U s = ((uob U X).fst (uob U Y)).comp (uarr U b) := by
    rw [uarr_comp ⟨hz, hx⟩ hb, uarr_fst hx hy]
  have hsnd_b : uarr U f = ((uob U X).snd (uob U Y)).comp (uarr U b) := by
    rw [uarr_comp ⟨hz, hy⟩ hb, uarr_snd hx hy]
  have hcomp_eq : a.comp (uarr U s) = uarr U f := by
    rw [hfst_b, hsnd_b]
    refine arr_ext rfl ey.symm fun w _ => ?_
    rw [Arr.comp_apply, Arr.comp_apply, Arr.comp_apply]
    have hg : (uarr U b) w ∈ a.graph := him ▸ (uarr U b).apply_mem_im w
    obtain ⟨v, hv, hvw⟩ := hg
    rw [arr_pair_apply (f := a.src.id) (g := a) rfl] at hvw
    rw [← hvw]
    change a ((UPP.upSheet U C).fst (uob U X) (uob U Y)
      ((UPP.upSheet U C).inl a.src a.tgt ((UPP.upSheet U C).pr a.src v) +
       (UPP.upSheet U C).inr a.src a.tgt (a v))) =
      (UPP.upSheet U C).snd (uob U X) (uob U Y)
        ((UPP.upSheet U C).inl a.src a.tgt ((UPP.upSheet U C).pr a.src v) +
         (UPP.upSheet U C).inr a.src a.tgt (a v))
    rw [ex, ey, (UPP.upSheet U C).fst_pair, (UPP.upSheet U C).snd_pair,
      (UPP.upSheet U C).pr_self a.src ((UPP.upSheet U C).pr_mem a.src v),
      (UPP.upSheet U C).src_rule a.good v,
      (UPP.upSheet U C).pr_self a.tgt ((UPP.upSheet U C).tgt_rule a.good v)]
  have hiso : (uarr U s).Iso := by
    rw [hfst_b]
    have hepi : (((uob U X).fst (uob U Y)).comp (uarr U b)).Epi := by
      apply le_antisymm (((uob U X).fst (uob U Y)).comp (uarr U b)).im_le_full
      intro v hv
      have hva : v ∈ a.src.full := ex.symm ▸ hv
      have hg : (a.src.id.pair a) v ∈ (uarr U b).im := him.symm ▸ ⟨v, hva, rfl⟩
      obtain ⟨w, hw, hbw⟩ := hg
      refine ⟨w, hw, ?_⟩
      rw [Arr.comp_apply, hbw, arr_pair_apply (f := a.src.id) (g := a) rfl]
      change (UPP.upSheet U C).fst (uob U X) (uob U Y)
        ((UPP.upSheet U C).inl a.src a.tgt ((UPP.upSheet U C).pr a.src v) +
         (UPP.upSheet U C).inr a.src a.tgt (a v)) = v
      rw [ex, ey, (UPP.upSheet U C).fst_pair,
        (UPP.upSheet U C).pr_self a.src ((UPP.upSheet U C).pr_mem a.src v),
        (UPP.upSheet U C).pr_self a.src hva]
    have hpair_mono : (a.src.id.pair a).Mono := by
      change (a.src.id.pair a).ker = ⊥
      apply le_bot_iff.mp
      intro v hv
      change v ∈ (a.src.id.pair a).comap ⊥ at hv
      rw [Arr.mem_comap] at hv
      have h0 := Cut.mem_bot.mp hv.2
      rw [arr_pair_apply (f := a.src.id) (g := a) rfl] at h0
      have hf0 := congrArg ((UPP.upSheet U C).fst a.src a.tgt) h0
      rw [map_zero, Ob.tgt_id, (UPP.upSheet U C).fst_pair] at hf0
      change (UPP.upSheet U C).pr a.src ((UPP.upSheet U C).pr a.src v) = 0 at hf0
      rw [(UPP.upSheet U C).pr_self a.src ((UPP.upSheet U C).pr_mem a.src v),
        (UPP.upSheet U C).pr_self a.src hv.1] at hf0
      exact Cut.mem_bot.mpr hf0
    have hsrc_rk : (((uob U X).fst (uob U Y)).comp (uarr U b)).src.rk = (uob U X).rk := by
      rw [Arr.src_comp]
      have h1 : len (uarr U b).im = (uarr U b).src.rk := hbm.len_eq
      have h2 : len a.graph = a.src.rk := hpair_mono.len_eq
      rw [← h1, him, h2, ex]
    exact epi_iso_of_le hepi (by rw [hsrc_rk]; exact le_rfl)
  exact ⟨s, f, (uarr_iso_iff_denom hs).mp hiso, hf, by rw [hfst_b]; exact ex, hcomp_eq⟩

lemma exists_equalizer [∀ i, (C i).Reg] (hf : UP.FitsArr U f) (hg : UP.FitsArr U g)
    (h : uarr U f = uarr U g) :
    ∃ s : ∀ i, (C i).Arr, Denom U s ∧ ∀ᶠ i in (U : Filter ι),
      (s i).tgt = (f i).src ∧ (f i).comp (s i) = (g i).comp (s i) := by
  have hpar : ∀ᶠ i in (U : Filter ι), (f i).Par (g i) :=
    (uarr_par_iff hf hg).mp (h ▸ ⟨rfl, rfl⟩)
  let d := fun i => f i - g i
  have hd : UP.FitsArr U d := fitsArr_sub hf
  let s := fun i => (d i).src.incl (d i).ker
  have hs : UP.FitsArr U s :=
    ⟨fits_of_le hd.src (Eventually.of_forall fun i => by
        change ((d i).src.incl (d i).ker).src.rk ≤ (d i).src.rk
        rw [Ob.src_incl, Ob.rk_sub _ _ (d i).ker_le_full]; exact len_mono (d i).ker_le_full),
     fits_congr hd.src (Eventually.of_forall fun i => (Ob.tgt_incl _ _).symm)⟩
  have hdker : (uarr U d).ker = (uarr U d).src.full := by
    have hsub : uarr U d = uarr U f - uarr U g := uarr_sub hf hg
    rw [hsub, h]
    apply le_antisymm (Arr.ker_le_full _)
    intro x hx
    change x ∈ (uarr U g - uarr U g).comap ⊥
    rw [Arr.mem_comap]
    refine ⟨hx, Cut.mem_bot.mpr ?_⟩
    change (uarr U g + -uarr U g) x = 0
    rw [Arr.add_apply (f := uarr U g) (g := -uarr U g) ⟨rfl, rfl⟩, Arr.neg_apply, add_neg_cancel]
  have hmono : (uarr U s).Mono := uarr_mono hs (Eventually.of_forall fun i => Ob.mono_incl _ _)
  have hepi : (uarr U s).Epi := by
    change (uarr U s).im = (uarr U s).tgt.full
    have ht : (uarr U s).tgt = (uarr U d).src := by
      rw [uarr_tgt_eq, uarr_src_eq]
      exact uob_congr (Eventually.of_forall fun i => Ob.tgt_incl _ _)
    rw [ht, ← hdker, ← ucut_im hs, ← ucut_ker hd]
    exact ucut_congr (Eventually.of_forall fun i => Ob.im_incl (d i).ker_le_full)
  refine ⟨s, (uarr_iso_iff_denom hs).mp ⟨hmono, hepi⟩, hpar.mono fun i hi => ?_⟩
  refine ⟨Ob.tgt_incl (d i).src (d i).ker, ?_⟩
  refine arr_ext rfl hi.tgt fun x _ => ?_
  rw [Arr.comp_apply, Arr.comp_apply]
  have hmem : (s i) x ∈ (d i).ker := Ob.incl_apply_mem _ _ _
  change (s i) x ∈ (d i).comap ⊥ at hmem
  rw [Arr.mem_comap] at hmem
  have h0 := Cut.mem_bot.mp hmem.2
  change (f i + -g i) ((s i) x) = 0 at h0
  rw [Arr.add_apply (f := f i) (g := -g i) ⟨hi.src, hi.tgt⟩, Arr.neg_apply] at h0
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

lemma natural_extend [∀ i, (C i).Reg] {D : Sheet} (F G : (UPP.upSheet U C).Map D)
    [F.Total] [G.Total]
    (η : (UPP.upSheet U C).Ob → D.Arr) (hη : ∀ x, (η x).On (F.ob x) (G.ob x))
    (hgen : ∀ f, UP.FitsArr U f →
      (G.arr (uarr U f)).comp (η (uarr U f).src) = (η (uarr U f).tgt).comp (F.arr (uarr U f)))
    (a : (UPP.upSheet U C).Arr) :
    (G.arr a).comp (η a.src) = (η a.tgt).comp (F.arr a) := by
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  have his : (uarr U s).Iso := (uarr_iso_iff_denom hs.1).mpr hs
  have hFs : (F.arr (uarr U s)).Iso := map_iso_arrT F his
  apply hFs.2.cancel
    (by rw [F.tgt_arr, Arr.src_comp, (hη a.src).src, ms])
    (by rw [F.tgt_arr, Arr.src_comp, F.src_arr, ms])
  have h1 := hgen s hs.1
  have h2 := hgen f hf
  have hfs : (uarr U f).src = (uarr U s).src := by rw [← es, Arr.src_comp]
  have hft : (uarr U f).tgt = a.tgt := by rw [← es, Arr.tgt_comp]
  rw [ms] at h1
  rw [hfs, hft] at h2
  calc ((G.arr a).comp (η a.src)).comp (F.arr (uarr U s))
      = (G.arr a).comp ((η a.src).comp (F.arr (uarr U s))) := Arr.comp_assoc ..
    _ = (G.arr a).comp ((G.arr (uarr U s)).comp (η (uarr U s).src)) := by rw [← h1]
    _ = ((G.arr a).comp (G.arr (uarr U s))).comp (η (uarr U s).src) := (Arr.comp_assoc ..).symm
    _ = (G.arr (uarr U f)).comp (η (uarr U s).src) := by rw [← map_arr_compT G ms, es]
    _ = (η a.tgt).comp (F.arr (uarr U f)) := h2
    _ = (η a.tgt).comp ((F.arr a).comp (F.arr (uarr U s))) := by rw [← es, map_arr_compT F ms]
    _ = ((η a.tgt).comp (F.arr a)).comp (F.arr (uarr U s)) := (Arr.comp_assoc ..).symm

lemma desc_map [∀ i, (C i).Reg] {D : Sheet}
    (ob : (∀ i, (C i).Ob) → D.Ob) (arr : (∀ i, (C i).Arr) → D.Arr)
    (ob_c : ∀ {X Y}, UP.Fits U X → (∀ᶠ i in (U : Filter ι), X i = Y i) → ob X = ob Y)
    (arr_c : ∀ {f g}, UP.FitsArr U f → (∀ᶠ i in (U : Filter ι), f i = g i) → arr f = arr g)
    (arr_on : ∀ {f}, UP.FitsArr U f → (arr f).On (ob fun i => (f i).src) (ob fun i => (f i).tgt))
    (arr_id : ∀ {X}, UP.Fits U X → arr (fun i => (X i).id) = (ob X).id)
    (arr_add : ∀ {f g}, UP.FitsArr U f → UP.FitsArr U g →
      (∀ᶠ i in (U : Filter ι), (f i).Par (g i)) → arr (fun i => f i + g i) = arr f + arr g)
    (arr_comp : ∀ {g f}, UP.FitsArr U g → UP.FitsArr U f →
      (∀ᶠ i in (U : Filter ι), (f i).tgt = (g i).src) →
      arr (fun i => (g i).comp (f i)) = (arr g).comp (arr f))
    (arr_iso : ∀ {f}, Denom U f → (arr f).Iso) :
    ∃ F : (UPP.upSheet U C).Map D, F.Total ∧
      (∀ X, UP.Fits U X → F.ob (uob U X) = ob X) ∧
      (∀ f, UP.FitsArr U f → F.arr (uarr U f) = arr f) := by
  have hwell : ∀ {f g}, UP.FitsArr U f → UP.FitsArr U g → uarr U f = uarr U g → arr f = arr g := by
    intro f g hf hg heq
    obtain ⟨s, hs, h⟩ := exists_equalizer hf hg heq
    have hpar := (uarr_par_iff hf hg).mp (heq ▸ ⟨rfl, rfl⟩)
    have hi := arr_iso hs
    have hsf : ∀ᶠ i in (U : Filter ι), (s i).tgt = (f i).src := h.mono fun _ p => p.1
    have hsg : ∀ᶠ i in (U : Filter ι), (s i).tgt = (g i).src :=
      (hsf.and hpar).mono fun _ ⟨h1, h2⟩ => h1.trans h2.src
    have hfs := arr_comp hf hs.1 hsf
    have hgs := arr_comp hg hs.1 hsg
    have hfe := arr_c (f := fun i => (f i).comp (s i)) ⟨hs.1.src, hf.tgt⟩ (h.mono fun _ p => p.2)
    have h1 : (arr s).tgt = (arr f).src := by
      rw [(arr_on hs.1).tgt, (arr_on hf).src]; exact ob_c hs.1.tgt hsf
    have h2 : (arr s).tgt = (arr g).src := by
      rw [(arr_on hs.1).tgt, (arr_on hg).src]; exact ob_c hs.1.tgt hsg
    exact hi.2.cancel h1 h2 (hfs.symm.trans (hfe.trans hgs))
  let Fob : (UPP.upSheet U C).Ob → D.Ob := fun x => ob (upRep x)
  have hFob : ∀ X, UP.Fits U X → Fob (uob U X) = ob X := fun X hx => ob_c (fits_upRep _) (upRep_uob hx)
  let pick (a : (UPP.upSheet U C).Arr) : D.Arr :=
    let h := exists_fraction a
    let s := h.choose
    let f := h.choose_spec.choose
    (arr f).comp (arrInv (arr s))
  have hpick_on (a : (UPP.upSheet U C).Arr) : (pick a).On (Fob a.src) (Fob a.tgt) := by
    let h := exists_fraction a
    let s := h.choose
    let hs := h.choose_spec
    let f := hs.choose
    let hspec := hs.choose_spec
    have his : (arr s).Iso := arr_iso hspec.1
    have h1 : (arr s).tgt = Fob a.src := by
      rw [(arr_on hspec.1.1).tgt, ← hFob _ hspec.1.1.tgt, ← uarr_tgt_eq, hspec.2.2.1]
    have h2 : (arr f).tgt = Fob a.tgt := by
      have ht : (uarr U f).tgt = a.tgt := by rw [← hspec.2.2.2, Arr.tgt_comp]
      rw [(arr_on hspec.2.1).tgt, ← hFob _ hspec.2.1.tgt, ← uarr_tgt_eq, ht]
    have h3 : (arr f).src = (arr s).src := by
      have hs0 : (uarr U f).src = (uarr U s).src := by rw [← hspec.2.2.2, Arr.src_comp]
      rw [uarr_src_eq, uarr_src_eq] at hs0
      rw [(arr_on hspec.2.1).src, (arr_on hspec.1.1).src]
      exact ob_c hspec.2.1.src (uob_reflect hspec.2.1.src hspec.1.1.src hs0)
    exact ⟨by change (arrInv (arr s)).src = Fob a.src; rw [arrInv_src, h1],
           by change (arr f).tgt = Fob a.tgt; exact h2⟩
  have hpick_eq : ∀ {a : (UPP.upSheet U C).Arr} {s f : ∀ i, (C i).Arr},
      Denom U s → UP.FitsArr U f → (uarr U s).tgt = a.src → a.comp (uarr U s) = uarr U f →
      (pick a).comp (arr s) = arr f := by
    intro a s f hs hf ms es
    let h := exists_fraction a
    let s₀ := h.choose
    let h0 := h.choose_spec
    let f₀ := h0.choose
    let hspec := h0.choose_spec
    have hs₀_iso : (uarr U s₀).Iso := (uarr_iso_iff_denom hspec.1.1).mpr hspec.1
    have hinv_frac := exists_fraction ((arrInv (uarr U s₀)).comp (uarr U s))
    obtain ⟨t, u, ht, hu, mt, eu⟩ := hinv_frac
    have ht_iso : (uarr U t).Iso := (uarr_iso_iff_denom ht.1).mpr ht
    have hcomp_s : (uarr U s₀).comp (uarr U u) = (uarr U s).comp (uarr U t) := by
      rw [← eu, ← Arr.comp_assoc, ← Arr.comp_assoc, iso_comp_inv hs₀_iso,
        arr_id_comp (by rw [ms, hspec.2.2.1])]
    have hcomp_f : (uarr U f₀).comp (uarr U u) = (uarr U f).comp (uarr U t) := by
      rw [← hspec.2.2.2, ← es, Arr.comp_assoc, Arr.comp_assoc, hcomp_s]
    have hsu_mid : ∀ᶠ i in (U : Filter ι), (u i).tgt = (s₀ i).src := by
      have : (uarr U u).tgt = (uarr U s₀).src := by
        rw [← eu, Arr.tgt_comp, Arr.tgt_comp, arrInv_tgt]
      rw [uarr_tgt_eq, uarr_src_eq] at this
      exact uob_reflect hu.tgt hspec.1.1.src this
    have hfu_mid : ∀ᶠ i in (U : Filter ι), (u i).tgt = (f₀ i).src := by
      have hfs0 : (uarr U f₀).src = (uarr U s₀).src := by rw [← hspec.2.2.2, Arr.src_comp]
      rw [uarr_src_eq, uarr_src_eq] at hfs0
      exact (hsu_mid.and (uob_reflect hspec.2.1.src hspec.1.1.src hfs0)).mono
        fun _ ⟨h1, h2⟩ => h1.trans h2.symm
    have hst_mid : ∀ᶠ i in (U : Filter ι), (t i).tgt = (s i).src := by
      rw [Arr.src_comp] at mt
      rw [uarr_tgt_eq, uarr_src_eq] at mt
      exact uob_reflect ht.1.tgt hs.1.src mt
    have hft_mid : ∀ᶠ i in (U : Filter ι), (t i).tgt = (f i).src := by
      have hfs1 : (uarr U f).src = (uarr U s).src := by rw [← es, Arr.src_comp]
      rw [uarr_src_eq, uarr_src_eq] at hfs1
      exact (hst_mid.and (uob_reflect hf.src hs.1.src hfs1)).mono
        fun _ ⟨h1, h2⟩ => h1.trans h2.symm
    have harr_s : (arr s₀).comp (arr u) = (arr s).comp (arr t) := by
      rw [← arr_comp hspec.1.1 hu hsu_mid, ← arr_comp hs.1 ht.1 hst_mid]
      exact hwell (fitsArr_comp hspec.1.1 hu) (fitsArr_comp hs.1 ht.1)
        (by rw [uarr_comp hspec.1.1 hu, uarr_comp hs.1 ht.1, hcomp_s])
    have harr_f : (arr f₀).comp (arr u) = (arr f).comp (arr t) := by
      rw [← arr_comp hspec.2.1 hu hfu_mid, ← arr_comp hf ht.1 hft_mid]
      exact hwell (fitsArr_comp hspec.2.1 hu) (fitsArr_comp hf ht.1)
        (by rw [uarr_comp hspec.2.1 hu, uarr_comp hf ht.1, hcomp_f])
    have his₀ : (arr s₀).Iso := arr_iso hspec.1
    have hist : (arr t).Iso := arr_iso ht
    have hm1 : (arr t).tgt = (arr s).src := by
      rw [(arr_on ht.1).tgt, (arr_on hs.1).src]; exact ob_c ht.1.tgt hst_mid
    have hm2 : (arr t).tgt = (arr f).src := by
      rw [(arr_on ht.1).tgt, (arr_on hf).src]; exact ob_c ht.1.tgt hft_mid
    have hm3 : (arr u).tgt = (arr s₀).src := by
      rw [(arr_on hu).tgt, (arr_on hspec.1.1).src]; exact ob_c hu.tgt hsu_mid
    have hm4 : (arr u).tgt = (arr f₀).src := by
      rw [(arr_on hu).tgt, (arr_on hspec.2.1).src]; exact ob_c hu.tgt hfu_mid
    apply hist.2.cancel (by rw [Arr.src_comp]; exact hm1) hm2
    calc ((pick a).comp (arr s)).comp (arr t)
        = (pick a).comp ((arr s).comp (arr t)) := Arr.comp_assoc ..
      _ = ((arr f₀).comp (arrInv (arr s₀))).comp ((arr s₀).comp (arr u)) := by rw [← harr_s]
      _ = (arr f₀).comp (((arrInv (arr s₀)).comp (arr s₀)).comp (arr u)) := by
          rw [Arr.comp_assoc, Arr.comp_assoc]
      _ = (arr f₀).comp (arr u) := by rw [iso_inv_comp his₀, arr_id_comp hm3]
      _ = (arr f).comp (arr t) := harr_f
  have hpick_arr : ∀ f, UP.FitsArr U f → pick (uarr U f) = arr f := by
    intro f hf
    have hid : Denom U (fun i => (f i).src.id) :=
      (uarr_iso_iff_denom (fitsArr_id hf.src)).mp (by rw [uarr_id hf.src]; exact iso_id _)
    have h1 := hpick_eq hid hf (by rw [uarr_id hf.src, uarr_src_eq]; rfl)
      (by rw [uarr_id hf.src, Arr.comp_id (uarr_src_eq f)])
    rw [arr_id hf.src, Arr.comp_id ((hpick_on (uarr U f)).src.trans (by rw [uarr_src_eq, hFob _ hf.src]))] at h1
    exact h1
  let F : (UPP.upSheet U C).Map D := {
    Dom := fun _ => True
    dom_zero := trivial
    dom_plus := fun _ _ => trivial
    dom_iso := fun _ _ => trivial
    ob := Fob
    arr := pick
    src_arr := fun a => (hpick_on a).src
    tgt_arr := fun a => (hpick_on a).tgt
    arr_id' := fun x _ => by
      obtain ⟨X, hx, rfl⟩ := uob_lift x
      rw [← uarr_id hx, hpick_arr _ (fitsArr_id hx), arr_id hx, hFob X hx]
    arr_add' := fun a b hp _ _ => by
      obtain ⟨s₁, f₁, hs₁, hf₁, ms₁, es₁⟩ := exists_fraction a
      obtain ⟨s₂, f₂, hs₂, hf₂, ms₂, es₂⟩ := exists_fraction b
      have his₁ := (uarr_iso_iff_denom hs₁.1).mpr hs₁
      obtain ⟨t, u, ht, hu, mt, eu⟩ := exists_fraction ((arrInv (uarr U s₁)).comp (uarr U s₂))
      let s := fun i => (s₂ i).comp (t i)
      let g₁ := fun i => (f₁ i).comp (u i)
      let g₂ := fun i => (f₂ i).comp (t i)
      have hs : Denom U s := (uarr_iso_iff_denom (fitsArr_comp hs₂.1 ht.1)).mp (by
        rw [uarr_comp hs₂.1 ht.1]
        exact ((uarr_iso_iff_denom hs₂.1).mpr hs₂).comp ((uarr_iso_iff_denom ht.1).mpr ht)
          (by rw [Arr.src_comp] at mt; exact mt))
      have hst_eq : (uarr U s₁).comp (uarr U u) = uarr U s := by
        rw [uarr_comp hs₂.1 ht.1, ← eu, ← Arr.comp_assoc, ← Arr.comp_assoc, iso_comp_inv his₁,
          arr_id_comp (by rw [ms₂, ms₁, hp.src])]
      have ha_s : a.comp (uarr U s) = uarr U g₁ := by
        rw [← hst_eq, ← Arr.comp_assoc, es₁, uarr_comp hf₁ hu]
      have hb_s : b.comp (uarr U s) = uarr U g₂ := by
        rw [uarr_comp hs₂.1 ht.1, ← Arr.comp_assoc, es₂, uarr_comp hf₂ ht.1]
      have hab_s : (a + b).comp (uarr U s) = uarr U (fun i => g₁ i + g₂ i) := by
        rw [Arr.add_comp hp, ha_s, hb_s, ← uarr_add (fitsArr_comp hf₁ hu) (fitsArr_comp hf₂ ht.1)]
      have hpar_g : ∀ᶠ i in (U : Filter ι), (g₁ i).Par (g₂ i) :=
        (uarr_par_iff (fitsArr_comp hf₁ hu) (fitsArr_comp hf₂ ht.1)).mp (by
          rw [← ha_s, ← hb_s]
          exact ⟨rfl, by rw [Arr.tgt_comp, Arr.tgt_comp, hp.tgt]⟩)
      have hms_a : (uarr U s).tgt = a.src := by
        rw [uarr_comp hs₂.1 ht.1, Arr.tgt_comp, ms₂, hp.src.symm]
      have hms_b : (uarr U s).tgt = b.src := by
        rw [uarr_comp hs₂.1 ht.1, Arr.tgt_comp, ms₂]
      have hms_ab : (uarr U s).tgt = (a + b).src := hms_a
      have h1 := hpick_eq hs (fitsArr_comp hf₁ hu) hms_a ha_s
      have h2 := hpick_eq hs (fitsArr_comp hf₂ ht.1) hms_b hb_s
      have h3 := hpick_eq hs (fitsArr_add (fitsArr_comp hf₁ hu)) hms_ab hab_s
      have his := arr_iso hs
      have hpp : (pick a).Par (pick b) :=
        ⟨(hpick_on a).src.trans (hp.src ▸ (hpick_on b).src.symm),
         (hpick_on a).tgt.trans (hp.tgt ▸ (hpick_on b).tgt.symm)⟩
      have ht_s : (arr s).tgt = (pick (a + b)).src := by
        rw [(arr_on hs.1).tgt, (hpick_on (a + b)).src, ← hms_ab, uarr_tgt_eq, hFob _ hs.1.tgt]
      have ht_s' : (arr s).tgt = (pick a + pick b).src := by
        rw [Arr.src_add, (hpick_on a).src]
        exact ht_s.trans (hpick_on (a + b)).src
      apply his.2.cancel ht_s ht_s'
      rw [h3, arr_add (fitsArr_comp hf₁ hu) (fitsArr_comp hf₂ ht.1) hpar_g,
        ← h1, ← h2, Arr.add_comp hpp]
    arr_comp' := fun b a hab _ _ _ => by
      obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
      obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
      have his_t := (uarr_iso_iff_denom ht.1).mpr ht
      obtain ⟨v, w, hv, hw, mv, ew⟩ := exists_fraction ((arrInv (uarr U t)).comp (uarr U f))
      let s' := fun i => (s i).comp (v i)
      let g' := fun i => (g i).comp (w i)
      have hs' : Denom U s' := (uarr_iso_iff_denom (fitsArr_comp hs.1 hv.1)).mp (by
        rw [uarr_comp hs.1 hv.1]
        have hmv : (uarr U v).tgt = (uarr U s).src := by
          rw [Arr.src_comp] at mv
          rw [← es, Arr.src_comp] at mv
          exact mv
        exact ((uarr_iso_iff_denom hs.1).mpr hs).comp ((uarr_iso_iff_denom hv.1).mpr hv) hmv)
      have htw : (uarr U t).comp (uarr U w) = (uarr U f).comp (uarr U v) := by
        rw [← ew, ← Arr.comp_assoc, ← Arr.comp_assoc, iso_comp_inv his_t,
          arr_id_comp (by rw [← es, Arr.tgt_comp, hab, mt])]
      have hba : (b.comp a).comp (uarr U s') = uarr U g' := by
        rw [uarr_comp hs.1 hv.1, ← Arr.comp_assoc, Arr.comp_assoc b a (uarr U s), es,
          Arr.comp_assoc, ← htw, ← Arr.comp_assoc, et, uarr_comp hg hw]
      have h1 := hpick_eq hs' (fitsArr_comp hg hw)
        (by rw [uarr_comp hs.1 hv.1, Arr.tgt_comp, ms]; rfl) hba
      have h2 := hpick_eq hs hf ms es
      have h3 := hpick_eq ht hg mt et
      have hfv_mid : ∀ᶠ i in (U : Filter ι), (v i).tgt = (f i).src := by
        rw [Arr.src_comp] at mv; rw [uarr_tgt_eq, uarr_src_eq] at mv
        exact uob_reflect hv.1.tgt hf.src mv
      have hsv_mid : ∀ᶠ i in (U : Filter ι), (v i).tgt = (s i).src := by
        have : (uarr U f).src = (uarr U s).src := by rw [← es, Arr.src_comp]
        rw [uarr_src_eq, uarr_src_eq] at this
        exact (hfv_mid.and (uob_reflect hf.src hs.1.src this)).mono fun _ ⟨h1, h2⟩ => h1.trans h2
      have htw_mid : ∀ᶠ i in (U : Filter ι), (w i).tgt = (t i).src := by
        have : (uarr U w).tgt = (uarr U t).src := by rw [← ew, Arr.tgt_comp, Arr.tgt_comp, arrInv_tgt]
        rw [uarr_tgt_eq, uarr_src_eq] at this
        exact uob_reflect hw.tgt ht.1.src this
      have hgw_mid : ∀ᶠ i in (U : Filter ι), (w i).tgt = (g i).src := by
        have : (uarr U g).src = (uarr U t).src := by rw [← et, Arr.src_comp]
        rw [uarr_src_eq, uarr_src_eq] at this
        exact (htw_mid.and (uob_reflect hg.src ht.1.src this)).mono fun _ ⟨h1, h2⟩ => h1.trans h2.symm
      have harr_tw : (arr t).comp (arr w) = (arr f).comp (arr v) := by
        rw [← arr_comp ht.1 hw htw_mid, ← arr_comp hf hv.1 hfv_mid]
        exact hwell (fitsArr_comp ht.1 hw) (fitsArr_comp hf hv.1)
          (by rw [uarr_comp ht.1 hw, uarr_comp hf hv.1, htw])
      have his' := arr_iso hs'
      have ht_s' : (arr s').tgt = (pick (b.comp a)).src := by
        rw [(arr_on hs'.1).tgt, (hpick_on (b.comp a)).src, Arr.src_comp, ← ms,
          ← hFob _ hs'.1.tgt]
        have : uob U (fun i => (s' i).tgt) = (uarr U s).tgt := by
          rw [← uarr_tgt_eq, uarr_comp hs.1 hv.1, Arr.tgt_comp]
        rw [this]
      have ht_s'' : (arr s').tgt = ((pick b).comp (pick a)).src := by
        rw [Arr.src_comp, (hpick_on a).src]
        exact ht_s'.trans (hpick_on (b.comp a)).src
      apply his'.2.cancel ht_s' ht_s''
      rw [h1, arr_comp hg hw hgw_mid, ← h3, Arr.comp_assoc, harr_tw, ← h2,
        Arr.comp_assoc (pick a), ← arr_comp hs.1 hv.1 hsv_mid, ← Arr.comp_assoc]
  }
  exact ⟨F, ⟨fun _ => trivial⟩, hFob, hpick_arr⟩

/-! ## 6. Tensor, `Biexact`, `Rectangle`, `ProductLength` on `UPP.upSheet` -/

section UPTensorAPI

variable [∀ i, (C i).Reg] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]

local instance : (UPP.upSheet U C).Tensor := UPP.instUPTensor

lemma uob_one : uob (C := C) U (fun _ => 1) = (1 : (UPP.upSheet U C).Ob) := rfl

lemma uob_mul (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uob U (fun i => X i * Y i) = uob U X * uob U Y :=
  (uob_congr (((upRep_uob hx).and (upRep_uob hy)).mono fun _ ⟨h1, h2⟩ =>
    congrArg₂ (· * ·) h1 h2)).symm

lemma uarr_braid (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uarr U (fun i => Tensor.braid (X i) (Y i)) = Tensor.braid (uob U X) (uob U Y) := by
  change uarr U (fun i => Tensor.braid (X i) (Y i)) =
    uarr U (fun i => Tensor.braid (upRep (uob U X) i) (upRep (uob U Y) i))
  exact (uarr_congr (((upRep_uob hx).and (upRep_uob hy)).mono fun _ ⟨h1, h2⟩ => by
    rw [h1, h2])).symm

lemma uob_mul_rk (x y : (UPP.upSheet U C).Ob) : (x * y).rk = x.rk * y.rk := by
  obtain ⟨X, hx, rfl⟩ := uob_lift x
  obtain ⟨Y, hy, rfl⟩ := uob_lift y
  rw [← uob_mul hx hy]
  refine tendsto_nhds_unique (uob_rk (fits_mul hx hy)) (((uob_rk hx).mul (uob_rk hy)).congr fun i => ?_)
  symm
  change len (X i * Y i).full = len (X i).full * len (Y i).full
  rw [Rectangle.full_mul]
  exact ProductLength.len_mul le_rfl le_rfl

lemma uarr_mul_len (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    len (uarr U (fun i => f i * g i)) = len (uarr U f) * len (uarr U g) := by
  refine tendsto_nhds_unique (uarr_len (fitsArr_mul hf hg))
    (((uarr_len hf).mul (uarr_len hg)).congr fun i => ?_)
  symm
  change len (f i * g i).im = len (f i).im * len (g i).im
  have him : (f i * g i).im = (f i).im * (g i).im := by
    rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]; rfl
  rw [him]
  exact ProductLength.len_mul (f i).im_le_full (g i).im_le_full

private lemma uarr_mul_iso_aux (hf : UP.FitsArr U f) (hg : UP.FitsArr U g)
    (hi : (uarr U f).Iso) (hj : (uarr U g).Iso) :
    (uarr U (fun i => f i * g i)).Iso := by
  have hs : (uarr U (fun i => f i * g i)).src = (uarr U f).src * (uarr U g).src := by
    rw [uarr_src_eq, uarr_src_eq, uarr_src_eq, ← uob_mul hf.src hg.src]
    exact uob_congr (Eventually.of_forall fun i => Tensor.src_mul _ _)
  have ht : (uarr U (fun i => f i * g i)).tgt = (uarr U f).tgt * (uarr U g).tgt := by
    rw [uarr_tgt_eq, uarr_tgt_eq, uarr_tgt_eq, ← uob_mul hf.tgt hg.tgt]
    exact uob_congr (Eventually.of_forall fun i => Tensor.tgt_mul _ _)
  have hl : len (uarr U (fun i => f i * g i)) = (uarr U (fun i => f i * g i)).src.rk := by
    rw [uarr_mul_len hf hg, hs, uob_mul_rk, hi.1.len_eq, hj.1.len_eq]
  have hr : len (uarr U (fun i => f i * g i)) = (uarr U (fun i => f i * g i)).tgt.rk := by
    rw [uarr_mul_len hf hg, ht, uob_mul_rk, hi.2.len_eq, hj.2.len_eq]
  have hm : (uarr U (fun i => f i * g i)).Mono := by
    apply Cut.len_eq_zero.mp
    have hadd := Arr.len_add_ker (uarr U (fun i => f i * g i))
    linarith
  exact ⟨hm, epi_of_rk_le hr.ge⟩

private lemma id_comp_id {D : Sheet} (X : D.Ob) : X.id.comp X.id = X.id :=
  Arr.comp_id (f := X.id) (X := X) rfl

private lemma zero_mul_arr {D : Sheet} [D.Tensor] (X Y : D.Ob) (f : D.Arr) :
    X.zero Y * f = (X * f.src).zero (Y * f.tgt) := by
  have he := Tensor.addMul (f := X.zero Y) (g := X.zero Y) ⟨rfl, rfl⟩ f
  have hz : X.zero Y + X.zero Y = X.zero Y := arr_ext rfl rfl fun x _ => by
    rw [Arr.add_apply (f := X.zero Y) (g := X.zero Y) ⟨rfl, rfl⟩, Ob.zero_apply, add_zero]
  rw [hz] at he
  refine arr_ext (by rw [Tensor.src_mul]; rfl) (by rw [Tensor.tgt_mul]; rfl) fun x _ => ?_
  have h := Arr.congr_apply he x
  rw [Arr.add_apply (f := X.zero Y * f) (g := X.zero Y * f) ⟨rfl, rfl⟩] at h
  rw [Ob.zero_apply]
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma id_mul_add {D : Sheet} [D.Tensor] (X : D.Ob) {f g : D.Arr} (hp : f.Par g) :
    X.id * (f + g) = X.id * f + X.id * g := by
  have hconj (a : D.Arr) : X.id * a =
      (Tensor.braid a.tgt X).comp ((a * X.id).comp (Tensor.braid X a.src)) := by
    have hb := Tensor.braid_nat X.id a
    rw [Ob.src_id, Ob.tgt_id] at hb
    have hbb := Tensor.braid_braid a.tgt X
    rw [← hb, ← Arr.comp_assoc, hbb]
    exact (arr_id_comp (by rw [Tensor.tgt_mul]; rfl)).symm
  have hpar1 : (f * X.id).Par (g * X.id) :=
    ⟨by rw [Tensor.src_mul, Tensor.src_mul, hp.src], by rw [Tensor.tgt_mul, Tensor.tgt_mul, hp.tgt]⟩
  have hpar2 : ((f * X.id).comp (Tensor.braid X f.src)).Par ((g * X.id).comp (Tensor.braid X f.src)) :=
    ⟨rfl, by rw [Arr.tgt_comp, Arr.tgt_comp, hpar1.tgt]⟩
  rw [hconj (f + g), hconj f, hconj g]
  have hs : (f + g).src = f.src := rfl
  have ht : (f + g).tgt = f.tgt := rfl
  rw [hs, ht, ← hp.src, ← hp.tgt, Tensor.addMul hp X.id, Arr.add_comp hpar1, Arr.comp_add _ hpar2]

lemma uarr_mul (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    uarr U (fun i => f i * g i) = uarr U f * uarr U g := by
  have hR (x : (UPP.upSheet U C).Ob) :
      ∃ F : (UPP.upSheet U C).Map (UPP.upSheet U C), F.Total ∧
        (∀ Y, UP.Fits U Y → F.ob (uob U Y) = uob U Y * x) ∧
        (∀ f', UP.FitsArr U f' → F.arr (uarr U f') = uarr U (fun i => f' i * (upRep x i).id)) :=
    desc_map (fun Y => uob U Y * x) (fun f' => uarr U (fun i => f' i * (upRep x i).id))
      (fun _ he => congrArg (· * x) (uob_congr he))
      (fun _ he => uarr_congr (he.mono fun _ hi => by rw [hi]))
      (fun {f'} hf' => ⟨by rw [uarr_src_eq, ← uob_upRep x, ← uob_mul hf'.src (fits_upRep x), uob_upRep]
                           exact uob_congr (Eventually.of_forall fun _ => Tensor.src_mul _ _),
                        by rw [uarr_tgt_eq, ← uob_upRep x, ← uob_mul hf'.tgt (fits_upRep x), uob_upRep]
                           exact uob_congr (Eventually.of_forall fun _ => Tensor.tgt_mul _ _)⟩)
      (fun {Y} hy => by
        rw [← uob_upRep x, ← uob_mul hy (fits_upRep x), uob_upRep, ← uarr_id (fits_mul hy (fits_upRep x))]
        exact uarr_congr (Eventually.of_forall fun _ => (Tensor.id_mul _ _).symm))
      (fun {f1 f2} hf1 hf2 hp => by
        rw [← uarr_add (fitsArr_mul hf1 (fitsArr_id (fits_upRep x)))
          (fitsArr_mul hf2 (fitsArr_id (fits_upRep x)))]
        exact uarr_congr (hp.mono fun _ hi => Tensor.addMul hi _))
      (fun {g1 f1} hg1 hf1 hm => by
        rw [← uarr_comp (fitsArr_mul hg1 (fitsArr_id (fits_upRep x)))
          (fitsArr_mul hf1 (fitsArr_id (fits_upRep x)))]
        exact uarr_congr (hm.mono fun i hi => by
          have := Tensor.comp_mul_comp (f := g1 i) (g := f1 i) (h := (upRep x i).id) (k := (upRep x i).id) hi rfl
          rwa [id_comp_id] at this))
      (fun {f'} hf' => uarr_mul_iso_aux hf'.1 (fitsArr_id (fits_upRep x))
        ((uarr_iso_iff_denom hf'.1).mpr hf')
        (by rw [uarr_id (fits_upRep x)]; exact iso_id _))
  have hL (x : (UPP.upSheet U C).Ob) :
      ∃ F : (UPP.upSheet U C).Map (UPP.upSheet U C), F.Total ∧
        (∀ Y, UP.Fits U Y → F.ob (uob U Y) = x * uob U Y) ∧
        (∀ f', UP.FitsArr U f' → F.arr (uarr U f') = uarr U (fun i => (upRep x i).id * f' i)) :=
    desc_map (fun Y => x * uob U Y) (fun f' => uarr U (fun i => (upRep x i).id * f' i))
      (fun _ he => congrArg (x * ·) (uob_congr he))
      (fun _ he => uarr_congr (he.mono fun _ hi => by rw [hi]))
      (fun {f'} hf' => ⟨by rw [uarr_src_eq, ← uob_upRep x, ← uob_mul (fits_upRep x) hf'.src, uob_upRep]
                           exact uob_congr (Eventually.of_forall fun _ => Tensor.src_mul _ _),
                        by rw [uarr_tgt_eq, ← uob_upRep x, ← uob_mul (fits_upRep x) hf'.tgt, uob_upRep]
                           exact uob_congr (Eventually.of_forall fun _ => Tensor.tgt_mul _ _)⟩)
      (fun {Y} hy => by
        rw [← uob_upRep x, ← uob_mul (fits_upRep x) hy, uob_upRep, ← uarr_id (fits_mul (fits_upRep x) hy)]
        exact uarr_congr (Eventually.of_forall fun _ => (Tensor.id_mul _ _).symm))
      (fun {f1 f2} hf1 hf2 hp => by
        rw [← uarr_add (fitsArr_mul (fitsArr_id (fits_upRep x)) hf1)
          (fitsArr_mul (fitsArr_id (fits_upRep x)) hf2)]
        exact uarr_congr (hp.mono fun i hi => id_mul_add (upRep x i) hi))
      (fun {g1 f1} hg1 hf1 hm => by
        rw [← uarr_comp (fitsArr_mul (fitsArr_id (fits_upRep x)) hg1)
          (fitsArr_mul (fitsArr_id (fits_upRep x)) hf1)]
        exact uarr_congr (hm.mono fun i hi => by
          have := Tensor.comp_mul_comp (f := (upRep x i).id) (g := (upRep x i).id) (h := g1 i) (k := f1 i) rfl hi
          rwa [id_comp_id] at this))
      (fun {f'} hf' => uarr_mul_iso_aux (fitsArr_id (fits_upRep x)) hf'.1
        (by rw [uarr_id (fits_upRep x)]; exact iso_id _)
        ((uarr_iso_iff_denom hf'.1).mpr hf'))
  have h1 : (hR (uarr U g).tgt).choose.arr (uarr U f) = uarr U (fun i => f i * (g i).tgt.id) := by
    rw [(hR (uarr U g).tgt).choose_spec.2.2 f hf]
    rw [uarr_tgt_eq]
    exact uarr_congr ((upRep_uob hg.tgt).mono fun i hi => by rw [hi])
  have h2 : (hL (uarr U f).src).choose.arr (uarr U g) = uarr U (fun i => (f i).src.id * g i) := by
    rw [(hL (uarr U f).src).choose_spec.2.2 g hg]
    rw [uarr_src_eq]
    exact uarr_congr ((upRep_uob hf.src).mono fun i hi => by rw [hi])
  change uarr U (fun i => f i * g i) =
    ((hR (uarr U g).tgt).choose.arr (uarr U f)).comp ((hL (uarr U f).src).choose.arr (uarr U g))
  rw [h1, h2, ← uarr_comp (fitsArr_mul hf (fitsArr_id hg.tgt)) (fitsArr_mul (fitsArr_id hf.src) hg)]
  exact uarr_congr (Eventually.of_forall fun i => by
    have := Tensor.comp_mul_comp (f := f i) (g := (f i).src.id) (h := (g i).tgt.id) (k := g i) rfl rfl
    rw [Arr.comp_id rfl, arr_id_comp rfl] at this
    exact this)

lemma up_tensor_len (a b : (UPP.upSheet U C).Arr) : len (a * b) = len a * len b := by
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  have his := (uarr_iso_iff_denom hs.1).mpr hs
  have hit := (uarr_iso_iff_denom ht.1).mpr ht
  have hist : (uarr U s * uarr U t).Iso := by
    rw [← uarr_mul hs.1 ht.1]
    exact uarr_mul_iso_aux hs.1 ht.1 his hit
  have hlen_epi : ∀ (u v : (UPP.upSheet U C).Arr), v.Epi → v.tgt = u.src → len (u.comp v) = len u :=
    fun u v hv hmid => by
      change len (u.comp v).im = len u.im
      rw [hv.im_comp hmid]
  have h1 : len (a * b) = len (uarr U f * uarr U g) := by
    rw [← es, ← et, Tensor.comp_mul_comp ms mt]
    exact (hlen_epi (a * b) (uarr U s * uarr U t) hist.2 (by rw [Tensor.tgt_mul, Tensor.src_mul, ms, mt])).symm
  rw [h1, ← uarr_mul hf hg, uarr_mul_len hf hg, ← es, ← et,
    hlen_epi a (uarr U s) his.2 ms, hlen_epi b (uarr U t) hit.2 mt]

instance instUPBiexact : (UPP.upSheet U C).Biexact where
  flat Y f g h := by
    refine ⟨by rw [Tensor.tgt_mul, Tensor.src_mul, h.mid]; rfl, ?_⟩
    have hgf : g.comp f = f.src.zero g.tgt := by
      change g.comp f = (g.comp f).src.zero (g.comp f).tgt
      rw [arr_eq_zero_iff_im ⟨rfl, rfl⟩, Arr.im_comp, h.eq]
      exact (arr_map_eq_bot_iff g.ker_le_full).mpr le_rfl
    have hcomp0 : (g * Y.id).comp (f * Y.id) = (f * Y.id).src.zero (g * Y.id).tgt := by
      rw [← Tensor.comp_mul_comp h.mid rfl, hgf, id_comp_id, zero_mul_arr,
        Tensor.src_mul, Tensor.tgt_mul]
    have hle : (f * Y.id).im ≤ (g * Y.id).ker := by
      rw [← arr_map_eq_bot_iff ((f * Y.id).im_le_full.trans
        (congrArg Ob.full (by rw [Tensor.tgt_mul, Tensor.src_mul, h.mid]; rfl)).le),
        ← Arr.im_comp, hcomp0]
      exact Ob.im_zero _ _
    refine ranked_eq_of_le hle ?_
    have h1 : len (f * Y.id).im = len f * Y.rk := by
      change len (f * Y.id) = len f * Y.rk
      rw [up_tensor_len]
      congr 1
      change len Y.id.im = Y.rk
      rw [Ob.im_id]; rfl
    have h2 : len (g * Y.id).ker = len g.ker * Y.rk := by
      have ha : len (g * Y.id) + len (g * Y.id).ker = (g * Y.id).src.rk := Arr.len_add_ker (g * Y.id)
      have hb : len g + len g.ker = g.src.rk := Arr.len_add_ker g
      rw [up_tensor_len, Tensor.src_mul, Ob.src_id, uob_mul_rk] at ha
      have hy : len Y.id = Y.rk := by change len Y.id.im = Y.rk; rw [Ob.im_id]; rfl
      rw [hy] at ha
      calc len (g * Y.id).ker = g.src.rk * Y.rk - len g * Y.rk := by linarith
        _ = (g.src.rk - len g) * Y.rk := by ring
        _ = len g.ker * Y.rk := by rw [← hb]; ring
    have h3 : len g.ker = len f := by rw [← h.eq]; rfl
    rw [h1, h2, h3]

private lemma up_epi_tensor (f g : (UPP.upSheet U C).Arr) (ef : f.Epi) (eg : g.Epi) :
    (f * g).Epi := by
  have h1 : len (f * g) = (f * g).tgt.rk := by
    rw [up_tensor_len, Tensor.tgt_mul, uob_mul_rk, ef.len_eq, eg.len_eq]
  exact epi_of_rk_le h1.ge

private lemma arr_plus_apply_el {D : Sheet} (f g : D.Arr) (z : D.El) :
    (f.plus g) z = D.inl f.tgt g.tgt (f (D.fst f.src g.src z)) +
      D.inr f.tgt g.tgt (g (D.snd f.src g.src z)) := by
  unfold Arr.plus
  rw [arr_pair_apply (f := f.comp (f.src.fst g.src)) (g := g.comp (f.src.snd g.src)) rfl]
  rfl

private lemma up_exists_epi_over {i f : (UPP.upSheet U C).Arr}
    (hm : i.Mono) (ht : i.tgt = f.tgt) (him : f.im = i.im) :
    ∃ u : (UPP.upSheet U C).Arr, u.tgt = i.src ∧ u.Epi ∧ i.comp u = f := by
  let runFn : (UPP.upSheet U C).El → (UPP.upSheet U C).El := fun x =>
    (show f x ∈ i.im from him ▸ f.apply_mem_im x).choose
  have hmem (x) : runFn x ∈ i.src.full := (show f x ∈ i.im from him ▸ f.apply_mem_im x).choose_spec.1
  have heq (x) : i (runFn x) = f x := (show f x ∈ i.im from him ▸ f.apply_mem_im x).choose_spec.2
  let runHom : (UPP.upSheet U C).El →+ (UPP.upSheet U C).El :=
    { toFun := runFn
      map_zero' := by
        apply hm.inj (hmem 0) i.src.full.sg.zero_mem
        rw [heq, map_zero, map_zero]
      map_add' := fun x₁ x₂ => by
        apply hm.inj (hmem (x₁ + x₂)) (i.src.full.sg.add_mem (hmem x₁) (hmem x₂))
        rw [map_add, heq, heq, heq, map_add] }
  have hsrc : ∀ x, runHom ((UPP.upSheet U C).pr f.src x) = runHom x := fun x => by
    apply hm.inj (hmem _) (hmem _)
    rw [heq, heq, (UPP.upSheet U C).src_rule f.good x]
  have hgood : runHom ∈ (UPP.upSheet U C).arrows f.src i.src := by
    apply (UPP.upSheet U C).graph_rule f.src i.src runHom hsrc hmem
    let k : (UPP.upSheet U C).Arr := f.src.id.plus i
    have hk_on : k.On (f.src.plus i.src) (f.src.plus i.tgt) :=
      arr_on_plus ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    have hgr : ((UPP.upSheet U C).fiber f.src).map
        ((UPP.upSheet U C).inl f.src i.src + ((UPP.upSheet U C).inr f.src i.src).comp runHom) =
        (k.comap (f.graph)).sg := by
      ext z
      simp only [AddSubgroup.mem_map, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        change (UPP.upSheet U C).inl f.src i.src x + (UPP.upSheet U C).inr f.src i.src (runHom x) ∈
          k.comap f.graph
        rw [Arr.mem_comap]
        refine ⟨(f.src.plus i.src).full.sg.add_mem
            ((UPP.upSheet U C).tgt_rule ((UPP.upSheet U C).inl_rule f.src i.src) x)
            ((UPP.upSheet U C).tgt_rule ((UPP.upSheet U C).inr_rule f.src i.src) (runHom x)),
          ⟨x, hx, ?_⟩⟩
        rw [arr_pair_apply (f := f.src.id) (g := f) rfl]
        change (UPP.upSheet U C).inl f.src f.tgt ((UPP.upSheet U C).pr f.src x) +
          (UPP.upSheet U C).inr f.src f.tgt (f x) =
          k ((UPP.upSheet U C).inl f.src i.src x + (UPP.upSheet U C).inr f.src i.src (runHom x))
        have hkx : k ((UPP.upSheet U C).inl f.src i.src x + (UPP.upSheet U C).inr f.src i.src (runHom x)) =
            (UPP.upSheet U C).inl f.src i.tgt ((UPP.upSheet U C).pr f.src x) +
            (UPP.upSheet U C).inr f.src i.tgt (i (runHom x)) := by
          unfold k
          rw [arr_plus_apply_el f.src.id i, Ob.src_id, Ob.tgt_id]
          rw [(UPP.upSheet U C).fst_pair, (UPP.upSheet U C).snd_pair]
          change (UPP.upSheet U C).inl f.src i.tgt ((UPP.upSheet U C).pr f.src ((UPP.upSheet U C).pr f.src x)) +
            (UPP.upSheet U C).inr f.src i.tgt (i ((UPP.upSheet U C).pr i.src (runHom x))) = _
          rw [(UPP.upSheet U C).pr_self f.src ((UPP.upSheet U C).pr_mem f.src x),
            (UPP.upSheet U C).src_rule i.good (runHom x)]
        rw [hkx, ht]
        have : i (runHom x) = f x := heq x
        rw [this]
      · intro hz
        change z ∈ k.comap f.graph at hz
        rw [Arr.mem_comap] at hz
        obtain ⟨hz1, x, hx, hkx⟩ := hz
        refine ⟨x, hx, ?_⟩
        rw [arr_pair_apply (f := f.src.id) (g := f) rfl] at hkx
        have hfst := congrArg ((UPP.upSheet U C).fst f.src i.tgt) hkx
        have hsnd := congrArg ((UPP.upSheet U C).snd f.src i.tgt) hkx
        have hkz : k z = (UPP.upSheet U C).inl f.src i.tgt ((UPP.upSheet U C).pr f.src ((UPP.upSheet U C).fst f.src i.src z)) +
            (UPP.upSheet U C).inr f.src i.tgt (i ((UPP.upSheet U C).snd f.src i.src z)) :=
          arr_plus_apply_el f.src.id i z
        rw [hkz, (UPP.upSheet U C).fst_pair,
          (UPP.upSheet U C).pr_self f.src ((UPP.upSheet U C).pr_mem f.src _)] at hfst
        rw [hkz, (UPP.upSheet U C).snd_pair,
          (UPP.upSheet U C).pr_self i.tgt ((UPP.upSheet U C).tgt_rule i.good _)] at hsnd
        rw [← ht, Ob.tgt_id] at hfst hsnd
        rw [(UPP.upSheet U C).fst_pair] at hfst
        change (UPP.upSheet U C).pr f.src ((UPP.upSheet U C).pr f.src x) = _ at hfst
        rw [(UPP.upSheet U C).pr_self f.src ((UPP.upSheet U C).pr_mem f.src x),
          (UPP.upSheet U C).pr_self f.src hx] at hfst
        rw [(UPP.upSheet U C).snd_pair, (UPP.upSheet U C).pr_self i.tgt (ht ▸ (UPP.upSheet U C).tgt_rule f.good x)] at hsnd
        have hfx_eq : (UPP.upSheet U C).fst f.src i.src z = x := by
          rw [← (UPP.upSheet U C).pr_self f.src ((UPP.upSheet U C).tgt_rule ((UPP.upSheet U C).fst_rule f.src i.src) z), ← hfst]
        have hsnd_eq : (UPP.upSheet U C).snd f.src i.src z = runHom x := by
          apply hm.inj ((UPP.upSheet U C).tgt_rule ((UPP.upSheet U C).snd_rule f.src i.src) z) (hmem x)
          rw [← hsnd]; exact (heq x).symm
        have hpz := ((UPP.upSheet U C).pair_fst_snd f.src i.src z).trans ((UPP.upSheet U C).pr_self _ hz1)
        rw [hfx_eq, hsnd_eq] at hpz
        exact hpz
    rw [hgr]
    exact (k.comap f.graph).adm
  let u : (UPP.upSheet U C).Arr := { src := f.src, tgt := i.src, run := runHom, good := hgood }
  have hcomp : i.comp u = f := arr_ext rfl ht fun x _ => by rw [Arr.comp_apply]; exact heq x
  have hepi : u.Epi := by
    have h1 : i.map u.im = i.map i.src.full := by
      rw [← Arr.im_comp, hcomp, him]; rfl
    have h2 : i.comap (i.map u.im) = i.comap (i.map i.src.full) := congrArg i.comap h1
    rw [mono_comap_map hm u.im_le_full, mono_comap_map hm le_rfl] at h2
    exact h2
  exact ⟨u, rfl, hepi, hcomp⟩

private def cutExtend {D : Sheet} (fn : D.Ob → D.Cut → D.Cut) (U₀ : D.Cut) : D.Cut :=
  U₀.support.sup fun X => fn X (U₀ ⊓ X.full)

private lemma cutExtend_bot {D : Sheet} (fn : D.Ob → D.Cut → D.Cut) :
    cutExtend fn ⊥ = ⊥ := by
  unfold cutExtend; rw [Cut.support_bot, Finset.sup_empty]

private lemma cutExtend_le {D : Sheet} (fn : D.Ob → D.Cut → D.Cut) (hb : ∀ X, fn X ⊥ = ⊥)
    {U₀ W₀ : D.Cut} : cutExtend fn U₀ ≤ W₀ ↔ ∀ X, fn X (U₀ ⊓ X.full) ≤ W₀ := by
  unfold cutExtend
  rw [Finset.sup_le_iff]
  constructor
  · intro h X
    by_cases hx : X ∈ U₀.support
    · exact h X hx
    · rw [Cut.not_mem_support.mp hx, hb X]; exact bot_le
  · intro h X _; exact h X

private lemma cutExtend_single {D : Sheet} (fn : D.Ob → D.Cut → D.Cut) (hb : ∀ X, fn X ⊥ = ⊥)
    {X : D.Ob} {U₀ : D.Cut} (hu : U₀ ≤ X.full) : cutExtend fn U₀ = fn X U₀ := by
  apply eq_of_forall_ge_iff
  intro W₀
  rw [cutExtend_le fn hb]
  constructor
  · intro h; simpa only [inf_eq_left.mpr hu] using h X
  · intro h Y
    by_cases hxy : X = Y
    · subst hxy; rwa [inf_eq_left.mpr hu]
    · rw [Cut.inf_full_ne hu hxy, hb Y]; exact bot_le

private def upRectOp (X Y : (UPP.upSheet U C).Ob) (A B : (UPP.upSheet U C).Cut) :
    (UPP.upSheet U C).Cut :=
  (X.incl A * Y.incl B).im

private lemma upRectOp_im {f g : (UPP.upSheet U C).Arr} {X Y : (UPP.upSheet U C).Ob}
    (hf : f.tgt = X) (hg : g.tgt = Y) :
    upRectOp X Y f.im g.im = (f * g).im := by
  obtain ⟨u, tu, eu, cu⟩ := up_exists_epi_over (Ob.mono_incl X f.im)
    (by rw [Ob.tgt_incl, hf]) (Ob.im_incl (hf ▸ f.im_le_full)).symm
  obtain ⟨v, tv, ev, cv⟩ := up_exists_epi_over (Ob.mono_incl Y g.im)
    (by rw [Ob.tgt_incl, hg]) (Ob.im_incl (hg ▸ g.im_le_full)).symm
  unfold upRectOp
  conv_rhs => rw [← cu, ← cv]
  rw [Tensor.comp_mul_comp tu tv,
    (up_epi_tensor u v eu ev).im_comp (by rw [Tensor.tgt_mul, Tensor.src_mul, tu, tv])]

private lemma upRectOp_rep {X : (UPP.upSheet U C).Ob} {A : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) : ∃ f : (UPP.upSheet U C).Arr, f.tgt = X ∧ f.im = A :=
  ⟨X.incl A, Ob.tgt_incl X A, Ob.im_incl hA⟩

private lemma im_add_le_sup {D : Sheet} {a b : D.Arr} (hp : a.Par b) :
    (a + b).im ≤ a.im ⊔ b.im := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Arr.add_apply hp]
  exact Cut.mem_sup.mpr ⟨a x, a.apply_mem_im x, b x, b.apply_mem_im x, rfl⟩

private lemma id_map_eq {D : Sheet} {X : D.Ob} {A : D.Cut} (hA : A ≤ X.full) :
    X.id.map A = A := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change D.pr X x ∈ A
    rwa [D.pr_self X (hA hx)]
  · intro x hx
    exact ⟨x, hx, D.pr_self X (hA hx)⟩

private lemma upRectOp_unit {X : (UPP.upSheet U C).Ob} {A : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) : upRectOp X 1 A (1 : (UPP.upSheet U C).Ob).full = A := by
  obtain ⟨f, tf, rfl⟩ := upRectOp_rep hA
  have h1 : (1 : (UPP.upSheet U C).Ob).id.im = (1 : (UPP.upSheet U C).Ob).full := Ob.im_id _
  rw [← h1, upRectOp_im tf (Ob.tgt_id _), Tensor.id_one, mul_one]

private lemma upRectOp_assoc {X Y Z : (UPP.upSheet U C).Ob} {A B E : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) (hB : B ≤ Y.full) (hE : E ≤ Z.full) :
    upRectOp (X * Y) Z (upRectOp X Y A B) E = upRectOp X (Y * Z) A (upRectOp Y Z B E) := by
  obtain ⟨f, tf, rfl⟩ := upRectOp_rep hA
  obtain ⟨g, tg, rfl⟩ := upRectOp_rep hB
  obtain ⟨h, th, rfl⟩ := upRectOp_rep hE
  rw [upRectOp_im tf tg, upRectOp_im tg th,
    upRectOp_im (show (f * g).tgt = X * Y by rw [Tensor.tgt_mul, tf, tg]) th,
    upRectOp_im tf (show (g * h).tgt = Y * Z by rw [Tensor.tgt_mul, tg, th]), mul_assoc]

private lemma upRectOp_full (X Y : (UPP.upSheet U C).Ob) :
    upRectOp X Y X.full Y.full = (X * Y).full := by
  have hx : X.id.im = X.full := Ob.im_id X
  have hy : Y.id.im = Y.full := Ob.im_id Y
  rw [← hx, ← hy, upRectOp_im (Ob.tgt_id X) (Ob.tgt_id Y), ← Tensor.id_mul, Ob.im_id]

private lemma upRectOp_sup {X Y : (UPP.upSheet U C).Ob} {A B E : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) (hB : B ≤ X.full) (hE : E ≤ Y.full) :
    upRectOp X Y (A ⊔ B) E = upRectOp X Y A E ⊔ upRectOp X Y B E := by
  obtain ⟨f, tf, rfl⟩ := upRectOp_rep hA
  obtain ⟨g, tg, rfl⟩ := upRectOp_rep hB
  obtain ⟨h, th, rfl⟩ := upRectOp_rep hE
  have e : f.tgt = g.tgt := tf.trans tg.symm
  rw [← arr_im_copair e, upRectOp_im (show (f.copair g).tgt = X from tf) th,
    upRectOp_im tf th, upRectOp_im tg th]
  have hsub : (f.copair g * h).im ≤ (f * h).im ⊔ (g * h).im := by
    unfold Arr.copair
    have hpar0 : (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src)) :=
      ⟨by rw [Arr.src_comp, Arr.src_comp]; rfl, by rw [Arr.tgt_comp, Arr.tgt_comp, e]⟩
    have hpar1 : (f.comp (f.src.fst g.src) * h).Par (g.comp (f.src.snd g.src) * h) :=
      ⟨by rw [Tensor.src_mul, Tensor.src_mul, hpar0.src],
       by rw [Tensor.tgt_mul, Tensor.tgt_mul, hpar0.tgt]⟩
    rw [Tensor.addMul hpar0 h]
    refine (im_add_le_sup hpar1).trans (sup_le_sup ?_ ?_)
    · have hc := Tensor.comp_mul_comp (f := f) (g := f.src.fst g.src) (h := h) (k := h.src.id) rfl rfl
      rw [Arr.comp_id rfl] at hc
      rw [hc]; exact Arr.im_comp_le_im _ _
    · have hc := Tensor.comp_mul_comp (f := g) (g := f.src.snd g.src) (h := h) (k := h.src.id) rfl rfl
      rw [Arr.comp_id rfl] at hc
      rw [hc]; exact Arr.im_comp_le_im _ _
  have hsup : (f * h).im ⊔ (g * h).im ≤ (f.copair g * h).im := by
    refine sup_le ?_ ?_
    · have hc := Tensor.comp_mul_comp (f := f.copair g) (g := f.src.inl g.src) (h := h) (k := h.src.id) rfl rfl
      rw [arr_copair_inl e, Arr.comp_id rfl] at hc
      rw [hc]; exact Arr.im_comp_le_im _ _
    · have hc := Tensor.comp_mul_comp (f := f.copair g) (g := f.src.inr g.src) (h := h) (k := h.src.id) rfl rfl
      rw [arr_copair_inr e, Arr.comp_id rfl] at hc
      rw [hc]; exact Arr.im_comp_le_im _ _
  exact le_antisymm hsub hsup

private lemma upRectOp_map {f g : (UPP.upSheet U C).Arr} {A B : (UPP.upSheet U C).Cut}
    (hA : A ≤ f.src.full) (hB : B ≤ g.src.full) :
    (f * g).map (upRectOp f.src g.src A B) = upRectOp f.tgt g.tgt (f.map A) (g.map B) := by
  obtain ⟨u, tu, rfl⟩ := upRectOp_rep hA
  obtain ⟨v, tv, rfl⟩ := upRectOp_rep hB
  rw [upRectOp_im tu tv, ← Arr.im_comp, ← Arr.im_comp f, ← Arr.im_comp g,
    upRectOp_im (by rw [Arr.tgt_comp]) (by rw [Arr.tgt_comp]), Tensor.comp_mul_comp tu tv]

private lemma upRectOp_swap {X Y : (UPP.upSheet U C).Ob} {A B : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) (hB : B ≤ Y.full) :
    (Tensor.braid X Y).map (upRectOp X Y A B) = upRectOp Y X B A := by
  obtain ⟨f, tf, rfl⟩ := upRectOp_rep hA
  obtain ⟨g, tg, rfl⟩ := upRectOp_rep hB
  subst tf; subst tg
  rw [upRectOp_im rfl rfl, ← Arr.im_comp, Tensor.braid_nat, upRectOp_im rfl rfl]
  have hepi : (Tensor.braid f.src g.src).Epi :=
    epi_of_right_inv (by rw [Tensor.braid_braid, (Tensor.braid_on f.src g.src).tgt])
  exact hepi.im_comp (by rw [(Tensor.braid_on f.src g.src).tgt, Tensor.src_mul])

private lemma upRectOp_le_full {X Y : (UPP.upSheet U C).Ob} {A B : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) (hB : B ≤ Y.full) : upRectOp X Y A B ≤ (X * Y).full := by
  rw [← upRectOp_swap hB hA]
  exact ((Tensor.braid Y X).map_le_im _).trans
    ((Tensor.braid Y X).im_le_full.trans (congrArg Ob.full (Tensor.braid_on Y X).tgt).le)

private lemma upRectOp_bot_left (X : (UPP.upSheet U C).Ob) {Y : (UPP.upSheet U C).Ob}
    {B : (UPP.upSheet U C).Cut} (hB : B ≤ Y.full) : upRectOp X Y ⊥ B = ⊥ := by
  have h := upRectOp_map (f := X.zero X) (g := Y.id) bot_le hB
  rw [zero_mul_arr] at h
  have h0 : ((X * Y.id.src).zero (X * Y.id.tgt)).map (upRectOp (X.zero X).src Y.id.src ⊥ B) = ⊥ :=
    le_bot_iff.mp ((((X * Y.id.src).zero (X * Y.id.tgt)).map_le_im _).trans (Ob.im_zero _ _).le)
  have h1 : (X.zero X).map ⊥ = ⊥ := Arr.map_bot _
  have h2 : Y.id.map B = B := id_map_eq hB
  rw [h0, h1, h2] at h
  exact h.symm

private lemma upRectOp_bot_right {X : (UPP.upSheet U C).Ob} {A : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) (Y : (UPP.upSheet U C).Ob) : upRectOp X Y A ⊥ = ⊥ := by
  rw [← upRectOp_swap bot_le hA, upRectOp_bot_left Y hA, Arr.map_bot]

private lemma upRectOp_sup_right {X Y : (UPP.upSheet U C).Ob} {A B E : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) (hB : B ≤ Y.full) (hE : E ≤ Y.full) :
    upRectOp X Y A (B ⊔ E) = upRectOp X Y A B ⊔ upRectOp X Y A E := by
  rw [← upRectOp_swap (sup_le hB hE) hA, upRectOp_sup hB hE hA, Arr.map_sup,
    upRectOp_swap hB hA, upRectOp_swap hE hA]

private lemma upRectOp_unit_left {X : (UPP.upSheet U C).Ob} {A : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) : upRectOp 1 X (1 : (UPP.upSheet U C).Ob).full A = A := by
  rw [← upRectOp_swap hA le_rfl, upRectOp_unit hA]
  have hbr1 : Tensor.braid (1 : (UPP.upSheet U C).Ob) X = X.id := by
    have hm := Tensor.braid_mul (1 : (UPP.upSheet U C).Ob) 1 X
    rw [one_mul, Tensor.id_one, mul_one, one_mul] at hm
    have hsrc : (Tensor.braid (1 : (UPP.upSheet U C).Ob) X).src = X := by
      rw [(Tensor.braid_on 1 X).src, one_mul]
    have htgt : (Tensor.braid (1 : (UPP.upSheet U C).Ob) X).tgt = X := by
      rw [(Tensor.braid_on 1 X).tgt, mul_one]
    have hiso : (Tensor.braid (1 : (UPP.upSheet U C).Ob) X).Iso :=
      ⟨mono_of_left_inv (by rw [Tensor.braid_braid, (Tensor.braid_on 1 X).src]),
       epi_of_right_inv (by rw [Tensor.braid_braid, (Tensor.braid_on 1 X).tgt])⟩
    apply hiso.2.cancel (htgt.trans hsrc.symm) htgt
    rw [← hm, arr_id_comp htgt]
  have hbr : Tensor.braid X (1 : (UPP.upSheet U C).Ob) = X.id := by
    have hbb := Tensor.braid_braid X (1 : (UPP.upSheet U C).Ob)
    rw [hbr1, one_mul] at hbb
    rwa [Arr.comp_id (by rw [(Tensor.braid_on X 1).src, mul_one])] at hbb
  rw [hbr, id_map_eq hA]

private def upCutProd (A B : (UPP.upSheet U C).Cut) : (UPP.upSheet U C).Cut :=
  cutExtend (fun X P => cutExtend (fun Y Q => upRectOp X Y P Q) B) A

private lemma upCutProd_le {A B E : (UPP.upSheet U C).Cut} :
    upCutProd A B ≤ E ↔ ∀ X Y, upRectOp X Y (A ⊓ X.full) (B ⊓ Y.full) ≤ E := by
  have hb1 : ∀ X, cutExtend (fun Y Q => upRectOp X Y ⊥ Q) B = ⊥ := fun X =>
    le_bot_iff.mp ((cutExtend_le _ (fun Y => upRectOp_bot_right bot_le Y)).mpr
      fun Y => (upRectOp_bot_left X inf_le_right).le)
  rw [upCutProd, cutExtend_le _ hb1]
  refine forall_congr' fun X => cutExtend_le _ (fun Y => upRectOp_bot_right inf_le_right Y)

private lemma upCutProd_single {X Y : (UPP.upSheet U C).Ob} {A B : (UPP.upSheet U C).Cut}
    (hA : A ≤ X.full) (hB : B ≤ Y.full) : upCutProd A B = upRectOp X Y A B := by
  have hb1 : ∀ Z, cutExtend (fun W Q => upRectOp Z W ⊥ Q) B = ⊥ := fun Z =>
    le_bot_iff.mp ((cutExtend_le _ (fun W => upRectOp_bot_right bot_le W)).mpr
      fun W => (upRectOp_bot_left Z inf_le_right).le)
  rw [upCutProd, cutExtend_single _ hb1 hA, cutExtend_single _ (fun W => upRectOp_bot_right hA W) hB]

private lemma upCutProd_sup_left (A B E : (UPP.upSheet U C).Cut) :
    upCutProd (A ⊔ B) E = upCutProd A E ⊔ upCutProd B E := by
  apply eq_of_forall_ge_iff; intro W₀
  rw [sup_le_iff, upCutProd_le, upCutProd_le, upCutProd_le, ← forall_and]
  refine forall_congr' fun X => ?_
  rw [← forall_and]
  refine forall_congr' fun Y => ?_
  rw [Cut.sup_inf_full_distrib, upRectOp_sup inf_le_right inf_le_right inf_le_right, sup_le_iff]

private lemma upCutProd_sup_right (A B E : (UPP.upSheet U C).Cut) :
    upCutProd A (B ⊔ E) = upCutProd A B ⊔ upCutProd A E := by
  apply eq_of_forall_ge_iff; intro W₀
  rw [sup_le_iff, upCutProd_le, upCutProd_le, upCutProd_le, ← forall_and]
  refine forall_congr' fun X => ?_
  rw [← forall_and]
  refine forall_congr' fun Y => ?_
  rw [Cut.sup_inf_full_distrib, upRectOp_sup_right inf_le_right inf_le_right inf_le_right, sup_le_iff]

private lemma upCutProd_assoc (A B E : (UPP.upSheet U C).Cut) :
    upCutProd (upCutProd A B) E = upCutProd A (upCutProd B E) := by
  induction A using Cut.induction_sup with
  | sup _ _ h1 h2 => rw [upCutProd_sup_left, upCutProd_sup_left, upCutProd_sup_left, h1, h2]
  | single X A hA =>
    induction B using Cut.induction_sup with
    | sup _ _ h1 h2 => rw [upCutProd_sup_right, upCutProd_sup_left, upCutProd_sup_left, upCutProd_sup_right, h1, h2]
    | single Y B hB =>
      induction E using Cut.induction_sup with
      | sup _ _ h1 h2 => rw [upCutProd_sup_right, upCutProd_sup_right, upCutProd_sup_right, h1, h2]
      | single Z E hE =>
        rw [upCutProd_single hA hB, upCutProd_single hB hE,
          upCutProd_single (upRectOp_le_full hA hB) hE,
          upCutProd_single hA (upRectOp_le_full hB hE), upRectOp_assoc hA hB hE]

private lemma upCutProd_one_mul (A : (UPP.upSheet U C).Cut) :
    upCutProd (1 : (UPP.upSheet U C).Ob).full A = A := by
  induction A using Cut.induction_sup with
  | sup _ _ h1 h2 => rw [upCutProd_sup_right, h1, h2]
  | single X A hA => rw [upCutProd_single le_rfl hA, upRectOp_unit_left hA]

private lemma upCutProd_mul_one (A : (UPP.upSheet U C).Cut) :
    upCutProd A (1 : (UPP.upSheet U C).Ob).full = A := by
  induction A using Cut.induction_sup with
  | sup _ _ h1 h2 => rw [upCutProd_sup_left, h1, h2]
  | single X A hA => rw [upCutProd_single hA le_rfl, upRectOp_unit hA]

instance instUPRectangle : (UPP.upSheet U C).Rectangle where
  cutMonoid :=
    { mul := upCutProd
      one := (1 : (UPP.upSheet U C).Ob).full
      mul_assoc := upCutProd_assoc
      one_mul := upCutProd_one_mul
      mul_one := upCutProd_mul_one }
  full_one := rfl
  full_mul X Y := by
    change (X * Y).full = upCutProd X.full Y.full
    rw [upCutProd_single le_rfl le_rfl, upRectOp_full]
  bot_mul B := by
    change upCutProd ⊥ B = ⊥
    exact cutExtend_bot _
  mul_bot A := le_bot_iff.mp (upCutProd_le.mpr fun X Y => by
    rw [bot_inf_eq, upRectOp_bot_right inf_le_right Y])
  sup_mul := upCutProd_sup_left
  mul_sup := upCutProd_sup_right
  map_mul {f g A B} hA hB := by
    change (f * g).map (upCutProd A B) = upCutProd (f.map A) (g.map B)
    rw [upCutProd_single hA hB, upCutProd_single ((f.map_le_im _).trans f.im_le_full)
      ((g.map_le_im _).trans g.im_le_full), upRectOp_map hA hB]
  map_swap {X Y A B} hA hB := by
    change (Tensor.braid X Y).map (upCutProd A B) = upCutProd B A
    rw [upCutProd_single hA hB, upCutProd_single hB hA, upRectOp_swap hA hB]

instance instUPProductLength : (UPP.upSheet U C).ProductLength where
  len_one := by
    rw [← Rectangle.full_one]
    change (1 : (UPP.upSheet U C).Ob).rk = 1
    rw [← uob_one (U := U) (C := C)]
    exact tendsto_nhds_unique (uob_rk (fits_one (U := U) (C := C)))
      (tendsto_const_nhds.congr fun i => by
        change (1 : ℝ) = len (1 : (C i).Ob).full
        rw [Rectangle.full_one, ProductLength.len_one])
  len_mul {X Y A B} hA hB := by
    have h1 : A * B = (X.incl A * Y.incl B).im := by
      have hi : (X.incl A * Y.incl B).im = (X.incl A).im * (Y.incl B).im := by
        rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]; rfl
      rw [hi, Ob.im_incl hA, Ob.im_incl hB]
    rw [h1]
    change len (X.incl A * Y.incl B) = len A * len B
    rw [up_tensor_len]
    change len (X.incl A).im * len (Y.incl B).im = len A * len B
    rw [Ob.im_incl hA, Ob.im_incl hB]

end UPTensorAPI

/-! ## 7. `Linear K` on `UPP.upSheet` -/

section UPLinearAPI

variable [∀ i, (C i).Reg] [∀ i, (C i).Linear KB]

private def upCenterApp (a : KB) (x : (UPP.upSheet U C).Ob) : (UPP.upSheet U C).Arr :=
  uarr U (fun i => (upRep x i).sca a)

private lemma upCenterApp_on (a : KB) (x : (UPP.upSheet U C).Ob) :
    (upCenterApp a x).On x x := by
  change (uarr U (fun i => (Linear.scalar a).app (upRep x i))).On x x
  simpa only [uob_upRep] using uarr_on (U := U)
    (Eventually.of_forall fun i => (Linear.scalar a).on (upRep x i))

private lemma upCenterApp_eq (a : KB) (hx : UP.Fits U X) :
    upCenterApp a (uob U X) = uarr U (fun i => (X i).sca a) :=
  uarr_congr ((upRep_uob hx).mono fun _ hi => by rw [hi])

private def upCenter (a : KB) : (UPP.upSheet U C).Center where
  app := upCenterApp a
  on := upCenterApp_on a
  natural f := by
    exact natural_extend (idMap _) (idMap _) (upCenterApp a) (upCenterApp_on a) (fun g hg => by
      change (uarr U g).comp (upCenterApp a (uarr U g).src) =
        (upCenterApp a (uarr U g).tgt).comp (uarr U g)
      rw [uarr_src_eq, uarr_tgt_eq, upCenterApp_eq a hg.src, upCenterApp_eq a hg.tgt,
        ← uarr_comp hg (fits_sca hg.src a), ← uarr_comp (fits_sca hg.tgt a) hg]
      exact uarr_congr (Eventually.of_forall fun i => (Linear.scalar a).natural (g i))) f
  stable x b hb := by
    obtain ⟨X, hx, rfl⟩ := uob_lift x
    obtain ⟨B, hB, rfl⟩ := ucut_lift_on hx hb
    have ht := fitsCut_cut hx (Eventually.of_forall hB)
    rw [upCenterApp_eq a hx, ← ucut_map (fits_sca hx a) ht]
    exact ucut_mono ht (Eventually.of_forall fun i => (Linear.scalar a).stable (X i) (B i) (hB i))

instance instUPLinear : (UPP.upSheet U C).Linear KB where
  scalar := upCenter
  add x a b := by
    obtain ⟨X, hx, rfl⟩ := uob_lift x
    change upCenterApp (a + b) (uob U X) = upCenterApp a (uob U X) + upCenterApp b (uob U X)
    rw [upCenterApp_eq _ hx, upCenterApp_eq _ hx, upCenterApp_eq _ hx,
      ← uarr_add (fits_sca hx a) (fits_sca hx b)]
    exact uarr_congr (Eventually.of_forall fun i => Linear.add (X i) a b)
  mul x a b := by
    obtain ⟨X, hx, rfl⟩ := uob_lift x
    change upCenterApp (a * b) (uob U X) = (upCenterApp a (uob U X)).comp (upCenterApp b (uob U X))
    rw [upCenterApp_eq _ hx, upCenterApp_eq _ hx, upCenterApp_eq _ hx,
      ← uarr_comp (fits_sca hx a) (fits_sca hx b)]
    exact uarr_congr (Eventually.of_forall fun i => Linear.mul (X i) a b)
  one x := by
    obtain ⟨X, hx, rfl⟩ := uob_lift x
    change upCenterApp 1 (uob U X) = (uob U X).id
    rw [upCenterApp_eq 1 hx, ← uarr_id hx]
    exact uarr_congr (Eventually.of_forall fun i => Linear.one (X i))

lemma uarr_sca (hx : UP.Fits U X) (a : KB) :
    uarr U (fun i => (X i).sca a) = (uob U X).sca a :=
  (upCenterApp_eq a hx).symm

end UPLinearAPI

end BasicUP

/-! ## 8. Properties of `upConstMap U C` -/

section ConstMap

variable {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
variable (C : Sheet) [C.Length]

instance instTotalUpConstMap : (upConstMap U C).Total := ⟨fun _ => trivial⟩

lemma fitsCut_const_any (A : C.Cut) :
    UP.FitsCut (C := fun _ : ι => C) U (fun _ => A) := by
  induction A using Cut.induction_sup with
  | single X U₀ hU => exact fitsCut_const U₀ ⟨X, hU⟩
  | sup U₁ U₂ h1 h2 => exact h1.sup h2

instance instPPUpConstMap : (upConstMap U C).PP where
  cut A := ucut (C := fun _ => C) U (fun _ => A)
  bot := ucut_bot
  inf A B _ _ _ _ := ucut_inf (fitsCut_const_any U C A) (fitsCut_const_any U C B)
  sup A B := ucut_sup (fitsCut_const_any U C A) (fitsCut_const_any U C B)
  full X _ := ucut_full (fits_const X)
  map f A _ _ _ := ucut_map (fitsArr_const f) (fitsCut_const_any U C A)
  comap f A _ _ _ := ucut_comap (fitsArr_const f) (fitsCut_const_any U C A)

lemma upConstMap_rk (X : C.Ob) : ((upConstMap U C).ob X).rk = X.rk :=
  tendsto_nhds_unique (uob_rk (fits_const (U := U) X)) tendsto_const_nhds

lemma injective_upConstMap_ob : Function.Injective (upConstMap U C).ob := by
  intro X Y h
  have ev := uob_reflect (fits_const (U := U) X) (fits_const (U := U) Y) h
  obtain ⟨_, hi⟩ := ev.exists
  exact hi

lemma upConstMap_ob_mul [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength] (X Y : C.Ob) :
    letI : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
    (upConstMap U C).ob (X * Y) = (upConstMap U C).ob X * (upConstMap U C).ob Y :=
  uob_mul (fits_const X) (fits_const Y)

lemma upConstMap_arr_mul [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength] (f g : C.Arr) :
    letI : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
    (upConstMap U C).arr (f * g) = (upConstMap U C).arr f * (upConstMap U C).arr g :=
  uarr_mul (fitsArr_const f) (fitsArr_const g)

lemma upConstMap_ob_one [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength] :
    letI : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
    (upConstMap U C).ob 1 = 1 :=
  uob_one

lemma upConstMap_arr_braid [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength] (X Y : C.Ob) :
    letI : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
    (upConstMap U C).arr (Tensor.braid X Y) =
      Tensor.braid ((upConstMap U C).ob X) ((upConstMap U C).ob Y) :=
  uarr_braid (fits_const X) (fits_const Y)

end ConstMap

end Conjectures.Bsd.DiagFirst
