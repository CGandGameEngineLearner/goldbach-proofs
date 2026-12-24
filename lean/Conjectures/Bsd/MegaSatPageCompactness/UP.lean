import Mathlib
import Conjectures.Bsd.MegaSatPageCompactness.SheetAux

/- SPDX-License-Identifier: Apache-2.0
Constructs `RadcomC09C10.UPBundle` from `SeedC03.Sheet.UPTheory` along with
all `arr_*`, `cut_*`, and `ob_*` laws (including `arr_swap`), adapted from
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(`Cat/UP/{Basic,FitsCut,Algebra,Localization,PreFun,Desc,Natural,Tensor,Rectangle}.lean`
and `Cat/Tensor/{RectTemplate,Reg}.lean`).
-/

noncomputable section
namespace Conjectures.Bsd.MegaSatPageCompactness.UPAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.MegaSatPageCompactness.SheetAux

/-! ## Elementary `Fits` lemmas -/

section Fits
variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob} {A B : ∀ i, (C i).Cut} {f g : ∀ i, (C i).Arr}

lemma fits_of_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), (Y i).rk ≤ (X i).rk) :
    Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h1, h2⟩ => h1.trans h2⟩

lemma fits_congr (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), X i = Y i) : Fits U Y :=
  fits_of_le hx (h.mono fun _ he => le_of_eq (congrArg Ob.rk he.symm))

lemma fitsArr_of_on (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (X i) (Y i)) : FitsArr U f :=
  ⟨fits_congr hx (h.mono fun _ hf => hf.src.symm), fits_congr hy (h.mono fun _ hf => hf.tgt.symm)⟩

lemma fitsArr_of_par (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (g i).Par (f i)) :
    FitsArr U g := fitsArr_of_on hf.src hf.tgt h

lemma fitsCut_congr (ha : FitsCut U A) (h : ∀ᶠ i in (U : Filter ι), A i = B i) :
    FitsCut U B := ha.mono (h.mono fun _ he => he.ge)

lemma fits_zero : Fits U (C := C) (fun _ => 0) :=
  ⟨0, .of_forall fun _ => by rw [Ob.rk, cut_full_zero, Cut.len_bot]⟩

lemma fits_id (hx : Fits U X) : FitsArr U (fun i => (X i).id) := ⟨hx, hx⟩
lemma fits_zeroArr (hx : Fits U X) (hy : Fits U Y) : FitsArr U (fun i => (X i).zero (Y i)) := ⟨hx, hy⟩
lemma fits_full (hx : Fits U X) : FitsCut U (fun i => (X i).full) := .full hx
lemma fits_cut (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) : FitsCut U A :=
  (fits_full hx).mono h

lemma fitsArr_comp (hg : FitsArr U g) (hf : FitsArr U f) : FitsArr U (fun i => Arr.comp (g i) (f i)) :=
  ⟨hf.src, hg.tgt⟩
lemma fitsArr_neg (hf : FitsArr U f) : FitsArr U (fun i => -f i) := ⟨hf.src, hf.tgt⟩
lemma fitsArr_add (hf : FitsArr U f) : FitsArr U (fun i => f i + g i) := ⟨hf.src, hf.tgt⟩
lemma fitsArr_sub (hf : FitsArr U f) : FitsArr U (fun i => f i - g i) := ⟨hf.src, hf.tgt⟩
lemma fitsCut_bot : FitsCut U (C := C) (fun _ => ⊥) :=
  fits_cut fits_zero (.of_forall fun _ => bot_le)
lemma fitsCut_inf_left (hb : FitsCut U B) : FitsCut U (fun i => A i ⊓ B i) :=
  hb.mono (.of_forall fun _ => inf_le_right)
lemma fitsArr_map (hf : FitsArr U f) : FitsCut U (fun i => (f i).map (A i)) :=
  fits_cut hf.tgt (.of_forall fun _ => map_le_full _ _)
lemma fitsArr_comap (hf : FitsArr U f) : FitsCut U (fun i => (f i).comap (A i)) :=
  fits_cut hf.src (.of_forall fun _ => comap_le_full _ _)
lemma fitsArr_ker (hf : FitsArr U f) : FitsCut U (fun i => (f i).ker) := fitsArr_comap hf
lemma fitsArr_im (hf : FitsArr U f) : FitsCut U (fun i => (f i).im) := fitsArr_map hf

lemma fits_of_mono (ht : Fits U (fun i => (f i).tgt))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) : Fits U (fun i => (f i).src) :=
  fits_of_le ht (h.mono fun _ => Mono.rk_le)

lemma fits_of_epi (hs : Fits U (fun i => (f i).src))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) : Fits U (fun i => (f i).tgt) :=
  fits_of_le hs (h.mono fun _ => Epi.rk_le)

lemma fits_plus (hx : Fits U X) (hy : Fits U Y) : Fits U (fun i => HasPlus.plus (X i) (Y i)) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x + y, (hx.and hy).mono fun i h => ?_⟩
  rw [rk_plus]; exact add_le_add h.1 h.2

lemma fits_fst (hx : Fits U X) (hy : Fits U Y) : FitsArr U (fun i => (X i).fst (Y i)) :=
  ⟨fits_plus hx hy, hx⟩
lemma fits_snd (hx : Fits U X) (hy : Fits U Y) : FitsArr U (fun i => (X i).snd (Y i)) :=
  ⟨fits_plus hx hy, hy⟩
lemma fits_inl (hx : Fits U X) (hy : Fits U Y) : FitsArr U (fun i => (X i).inl (Y i)) :=
  ⟨hx, fits_plus hx hy⟩
lemma fits_inr (hx : Fits U X) (hy : Fits U Y) : FitsArr U (fun i => (X i).inr (Y i)) :=
  ⟨hy, fits_plus hx hy⟩

lemma fitsArr_pair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).pair (g i)) := ⟨hf.src, fits_plus hf.tgt hg.tgt⟩
lemma fitsArr_copair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).copair (g i)) := ⟨fits_plus hf.src hg.src, hf.tgt⟩
lemma fitsArr_plus (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => HasPlus.plus (f i) (g i)) :=
  ⟨fits_plus hf.src hg.src, fits_plus hf.tgt hg.tgt⟩
lemma fitsArr_graph (hf : FitsArr U f) : FitsCut U (fun i => (f i).graph) :=
  fitsArr_im (fitsArr_pair (fits_id hf.src) hf)
lemma fits_box (hx : Fits U X) (hy : Fits U Y) :
    FitsCut U (fun i => (X i).box (Y i) (A i) (B i)) :=
  (fitsArr_map (fits_inl hx hy)).sup (fitsArr_map (fits_inr hx hy))
lemma fits_incl [∀ i, (C i).Reg] (hx : Fits U X) : FitsArr U (fun i => (X i).incl (A i)) := by
  have ht : Fits U (fun i => ((X i).incl (A i)).tgt) :=
    fits_congr hx (.of_forall fun i => (incl_on (X i) (A i)).tgt.symm)
  exact ⟨fits_of_mono ht (.of_forall fun i => mono_incl (X i) (A i)), ht⟩
lemma fits_proj [∀ i, (C i).Coker] (hx : Fits U X) : FitsArr U (fun i => (X i).proj (A i)) := by
  have hs : Fits U (fun i => ((X i).proj (A i)).src) :=
    fits_congr hx (.of_forall fun i => (proj_on (X i) (A i)).src.symm)
  exact ⟨hs, fits_of_epi hs (.of_forall fun i => epi_proj (X i) (A i))⟩

lemma fitsCut_cover (ha : FitsCut U A) :
    ∃ S : Finset (∀ i, (C i).Ob), (∀ X ∈ S, Fits U X) ∧
      ∀ᶠ i in (U : Filter ι), ∀ x ∈ cutSupportFinset (A i), ∃ X ∈ S, X i = x := by
  classical
  induction ha with
  | @full X hx =>
    refine ⟨{X}, by simpa using hx, .of_forall fun i x h => ⟨X, by simp, ?_⟩⟩
    exact (cutSupport_singleton le_rfl h).symm
  | sup _ _ ih ik =>
    obtain ⟨S, s, c⟩ := ih
    obtain ⟨T, t, d⟩ := ik
    refine ⟨S ∪ T, fun X h => (Finset.mem_union.mp h).elim (s _) (t _), ?_⟩
    filter_upwards [c, d] with i c d x h
    rw [cutSupport_sup, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨X, hx, rfl⟩ := c x h; exact ⟨X, Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨X, hx, rfl⟩ := d x h; exact ⟨X, Finset.mem_union_right _ hx, rfl⟩
  | mono _ h ih =>
    obtain ⟨S, s, c⟩ := ih
    refine ⟨S, s, ?_⟩
    filter_upwards [c, h] with i c h x hx
    exact c x (cutSupport_mono h hx)

lemma fitsCut_induction_sup {p : ∀ A : ∀ i, (C i).Cut, FitsCut U A → Prop}
    (single : ∀ (X : ∀ i, (C i).Ob) (A : ∀ i, (C i).Cut) (hx : Fits U X)
        (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full), p A (fits_cut hx h))
    (sup : ∀ A B (ha : FitsCut U A) (hb : FitsCut U B), p A ha → p B hb → p _ (ha.sup hb))
    (ha : FitsCut U A) : p A ha := by
  classical
  obtain ⟨S, s, c⟩ := fitsCut_cover ha
  let part (T : Finset (∀ i, (C i).Ob)) i := T.sup fun X => A i ⊓ (X i).full
  have aux (T : Finset (∀ i, (C i).Ob)) (ht : T ⊆ S) : ∃ h, p (part T) h := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [part, Finset.sup_empty]
      exact ⟨fitsCut_bot, single _ _ fits_zero (.of_forall fun _ => bot_le)⟩
    | @insert X T _ ih =>
      rw [Finset.insert_subset_iff] at ht
      obtain ⟨h, pT⟩ := ih ht.2
      simp only [part, Finset.sup_insert]
      have hX := s _ ht.1
      have hi := fitsCut_inf_left (A := A) (fits_full hX)
      exact ⟨hi.sup h, sup _ _ hi h (single _ _ hX (.of_forall fun _ => inf_le_right)) pT⟩
  obtain ⟨h, pS⟩ := aux S le_rfl
  let err (i : ι) := if part S i = A i then ⊥ else A i
  have eq : (fun i => part S i ⊔ err i) = A := by
    funext i; unfold err; split
    · rename_i he; rw [he, sup_bot_eq]
    · exact sup_eq_right.mpr (Finset.sup_le fun _ _ => inf_le_left)
  have e : ∀ᶠ i in (U : Filter ι), err i ≤ (0 : (C i).Ob).full := by
    filter_upwards [c] with i c
    have h' : cutSupportFinset (A i) ⊆ S.image (fun X => X i) := fun x hx =>
      Finset.mem_image.mpr (c x hx)
    have hi : part S i = A i := by
      have := sup_inf_full_of_subset h'
      rwa [Finset.sup_image] at this
    simp [err, hi]
  have z : ∃ h, p (fun i => part S i ⊔ err i) h :=
    ⟨h.sup (fits_cut fits_zero e), sup _ _ h (fits_cut fits_zero e) pS (single _ _ fits_zero e)⟩
  rw [eq] at z
  exact z.choose_spec

lemma rank_one_sheet {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] :
    (1 : D.Ob).rk = 1 := by
  rw [Ob.rk, Rectangle.full_one, ProductLength.len_one]

lemma rank_prod_sheet {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength]
    (x y : D.Ob) : (x * y).rk = x.rk * y.rk := by
  unfold Ob.rk; rw [Rectangle.full_mul]; exact ProductLength.len_mul le_rfl le_rfl

lemma fits_one [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength] :
    Fits U (C := C) (fun _ => 1) :=
  ⟨1, .of_forall fun _ => rank_one_sheet.le⟩

lemma fits_mul [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    (hx : Fits U X) (hy : Fits U Y) : Fits U (fun i => X i * Y i) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x * y, (hx.and hy).mono fun i h => ?_⟩
  rw [rank_prod_sheet]
  exact mul_le_mul h.1 h.2 (Ob.rk_nonneg _) ((Ob.rk_nonneg _).trans h.1)

lemma fitsArr_one [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength] :
    FitsArr U (C := C) (fun _ => 1) :=
  fitsArr_of_on fits_one fits_one (.of_forall fun _ =>
    ⟨by rw [← ob_id_one]; rfl, by rw [← ob_id_one]; rfl⟩)

lemma fitsArr_mul [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    (hf : FitsArr U f) (hg : FitsArr U g) : FitsArr U (fun i => f i * g i) :=
  fitsArr_of_on (fits_mul hf.src hg.src) (fits_mul hf.tgt hg.tgt)
    (.of_forall fun _ => ⟨src_mul _ _, tgt_mul _ _⟩)

lemma fits_swap [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    (hx : Fits U X) (hy : Fits U Y) : FitsArr U (fun i => (X i).swap (Y i)) :=
  fitsArr_of_on (fits_mul hx hy) (fits_mul hy hx) (.of_forall fun _ => swap_on _ _)

lemma cut_mul_le_full {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length]
    {x y : D.Ob} {u v : D.Cut} (hu : u ≤ x.full) (hv : v ≤ y.full) :
    u * v ≤ (x * y).full := by
  have h := Rectangle.map_mul (f := x.id) (g := y.id) (U := u) (V := v) hu hv
  rw [SheetAux.map_id, SheetAux.map_id, inf_eq_left.mpr hu, inf_eq_left.mpr hv] at h
  rw [← h]
  exact (tgt_mul x.id y.id) ▸ map_le_full (x.id * y.id) (u * v)

lemma fitsCut_mul [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    (ha : FitsCut U A) (hb : FitsCut U B) : FitsCut U (fun i => A i * B i) :=
  fitsCut_induction_sup (U := U) (C := C)
    (p := fun A _ => FitsCut U (fun i => A i * B i))
    (fun X A hx hA => fitsCut_induction_sup (U := U) (C := C)
      (p := fun B _ => FitsCut U (fun i => A i * B i))
      (fun Y B hy hB => fits_cut (fits_mul hx hy) ((hA.and hB).mono fun _ h => cut_mul_le_full h.1 h.2))
      (fun B1 B2 _ _ h1 h2 => by
        simp_rw [Rectangle.mul_sup (C := _) ]; exact h1.sup h2)
      hb)
    (fun A1 A2 _ _ h1 h2 => by
      simp_rw [Rectangle.sup_mul (C := _) ]; exact h1.sup h2)
    ha

end Fits

/-! ## Elementary localization lemma (`Cat/UP/Localization.lean`) -/

private structure ExtensionData (C D : Sheet) where
  Good : C.Arr → Prop
  id (x) : Good (Ob.id x)
  add {f g} : Good f → Good g → f.Par g → Good (f + g)
  comp {g f} : Good g → Good f → f.tgt = g.src → Good (Arr.comp g f)
  clear (f : C.Arr) : ∃ s, Good s ∧ s.Iso ∧ s.tgt = f.src ∧ Good (Arr.comp f s)
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  src_arr {f} : Good f → (arr f).src = ob f.src
  tgt_arr {f} : Good f → (arr f).tgt = ob f.tgt
  arr_id (x) : arr (Ob.id x) = (ob x).id
  arr_add {f g} : Good f → Good g → f.Par g → arr (f + g) = arr f + arr g
  arr_comp {g f} : Good g → Good f → f.tgt = g.src → arr (Arr.comp g f) = Arr.comp (arr g) (arr f)
  arr_iso {f} : Good f → f.Iso → (arr f).Iso

private lemma extensionData_extend {C D : Sheet} (p : ExtensionData C D) :
    ∃ (ob : C.Ob → D.Ob) (arr : C.Arr → D.Arr),
      ob = p.ob ∧
      (∀ f, (arr f).src = ob f.src) ∧
      (∀ f, (arr f).tgt = ob f.tgt) ∧
      (∀ x, arr x.id = (ob x).id) ∧
      (∀ f g, f.Par g → arr (f + g) = arr f + arr g) ∧
      (∀ g f, f.tgt = g.src → arr (Arr.comp g f) = Arr.comp (arr g) (arr f)) ∧
      (∀ f, p.Good f → arr f = p.arr f) := by
  have exists_send (f : C.Arr) :
      ∃ b : D.Arr, Arr.On b (p.ob f.src) (p.ob f.tgt) ∧
        ∀ r, p.Good r → p.Good (Arr.comp f r) → r.tgt = f.src →
          Arr.comp b (p.arr r) = p.arr (Arr.comp f r) := by
    obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
    let b := Arr.comp (p.arr (Arr.comp f s)) (inv (p.arr s))
    have hsi := p.arr_iso hs his
    have hb : Arr.On b (p.ob f.src) (p.ob f.tgt) :=
      ⟨by change (inv (p.arr s)).src = _; rw [src_inv, p.tgt_arr hs, ms],
       by change (p.arr (Arr.comp f s)).tgt = _; rw [p.tgt_arr hfs]; rfl⟩
    have he : Arr.comp b (p.arr s) = p.arr (Arr.comp f s) := by
      dsimp only [b]
      rw [comp_assoc, iso_inv_comp hsi, comp_id (by rw [p.src_arr hfs]; change p.ob s.src = (p.arr s).src; exact (p.src_arr hs).symm)]
    refine ⟨b, hb, fun r hr hfr mr => ?_⟩
    obtain ⟨u, hu, hiu, mu, hru⟩ := p.clear (Arr.comp (inv s) r)
    have hmu : u.tgt = r.src := by simpa [src_comp] using mu
    let v := Arr.comp (Arr.comp (inv s) r) u
    have hv : p.Good v := hru
    have tv : v.tgt = s.src := tgt_inv s
    have e : Arr.comp r u = Arr.comp s v := by
      dsimp only [v]
      rw [← comp_assoc, ← comp_assoc, iso_comp_inv his, id_comp (mr.trans ms.symm)]
    have hui := p.arr_iso hu hiu
    apply hui.2.cancel
    · rw [p.tgt_arr hu, hmu, src_comp, p.src_arr hr]
    · rw [p.tgt_arr hu, hmu, p.src_arr hfr]; rfl
    · rw [comp_assoc, ← p.arr_comp hr hu hmu, ← p.arr_comp hfr hu (by rw [src_comp]; exact hmu),
          comp_assoc f, e, p.arr_comp hs hv tv, ← comp_assoc, he,
          ← p.arr_comp hfs hv (by rw [src_comp]; exact tv), comp_assoc]
  let send (f : C.Arr) : D.Arr := (exists_send f).choose
  have src_send (f) : (send f).src = p.ob f.src := (exists_send f).choose_spec.1.src
  have tgt_send (f) : (send f).tgt = p.ob f.tgt := (exists_send f).choose_spec.1.tgt
  have send_comp_arr {f r} (hr : p.Good r) (hfr : p.Good (Arr.comp f r)) (mr : r.tgt = f.src) :
      Arr.comp (send f) (p.arr r) = p.arr (Arr.comp f r) :=
    (exists_send f).choose_spec.2 r hr hfr mr
  have send_of {f} (hf : p.Good f) : send f = p.arr f := by
    have e := send_comp_arr (p.id f.src) (p.comp hf (p.id f.src) rfl) rfl
    rw [p.arr_id, comp_id (by rw [src_send]), comp_id rfl] at e
    exact e
  have clear_two (f g : C.Arr) :
      ∃ s, p.Good s ∧ s.Iso ∧ s.tgt = f.src ∧
        p.Good (Arr.comp f s) ∧ p.Good (Arr.comp g s) := by
    obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
    obtain ⟨t, ht, hit, mt, hgst⟩ := p.clear (Arr.comp g s)
    have hmt : t.tgt = s.src := by simpa [src_comp] using mt
    exact ⟨Arr.comp s t, p.comp hs ht hmt, his.comp hit hmt, ms,
      by rw [← comp_assoc]; exact p.comp hfs ht hmt,
      by rw [← comp_assoc]; exact hgst⟩
  refine ⟨p.ob, send, rfl, src_send, tgt_send,
    fun x => (send_of (p.id x)).trans (p.arr_id x), ?_, ?_, fun _ => send_of⟩
  · intro f g hp
    obtain ⟨s, hs, his, ms, hfs, hgs⟩ := clear_two f g
    have hfg : p.Good (Arr.comp (f + g) s) := by
      rw [arr_add_comp hp]
      exact p.add hfs hgs ⟨by rfl, hp.tgt⟩
    apply (p.arr_iso hs his).2.cancel
    · rw [p.tgt_arr hs, ms]; exact (src_send (f + g)).symm
    · rw [p.tgt_arr hs, ms, src_add]; exact (src_send f).symm
    · rw [arr_add_comp ⟨by rw [src_send, src_send, hp.src], by rw [tgt_send, tgt_send, hp.tgt]⟩,
          send_comp_arr hs hfg ms,
          send_comp_arr hs hfs ms,
          send_comp_arr hs hgs (ms.trans hp.src),
          arr_add_comp hp, p.arr_add hfs hgs ⟨rfl, hp.tgt⟩]
  · intro g f hf
    obtain ⟨s, hs, his, ms, hfs, hgfs⟩ := clear_two f (Arr.comp g f)
    apply (p.arr_iso hs his).2.cancel
    · rw [p.tgt_arr hs, ms, src_send]; rfl
    · rw [p.tgt_arr hs, ms, src_comp, src_send]
    · rw [comp_assoc, send_comp_arr hs hfs ms, send_comp_arr hs hgfs (by rw [src_comp]; exact ms)]
      have h := send_comp_arr (f := g) hfs (by rwa [← comp_assoc]) (by rw [tgt_comp]; exact hf)
      rw [← comp_assoc] at h
      exact h.symm

/-! ## Concrete `UPBundle` API over a `UP.Data` instance -/

section Concrete
variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Length]
variable {D : Sheet} [D.Length] [D.Ranked] [D.HonestMeets] (data : UP.Data U C D)
variable {X Y Z : ∀ i, (C i).Ob} {A B : ∀ i, (C i).Cut} {f g : ∀ i, (C i).Arr}

include data

lemma d_ob_eq (hx : Fits U X) (hy : Fits U Y) :
    data.ob X = data.ob Y ↔ ∀ᶠ i in (U : Filter ι), X i = Y i :=
  ⟨data.ob_reflect hx hy, data.ob_congr⟩

lemma d_arr_src (h : ∀ᶠ i in (U : Filter ι), (f i).src = X i) :
    (data.arr f).src = data.ob X :=
  (data.src_arr f).trans (data.ob_congr h)

lemma d_arr_tgt (h : ∀ᶠ i in (U : Filter ι), (f i).tgt = X i) :
    (data.arr f).tgt = data.ob X :=
  (data.tgt_arr f).trans (data.ob_congr h)

lemma d_arr_on (h : ∀ᶠ i in (U : Filter ι), Arr.On (f i) (X i) (Y i)) :
    Arr.On (data.arr f) (data.ob X) (data.ob Y) :=
  ⟨d_arr_src data (h.mono fun _ hi => hi.src), d_arr_tgt data (h.mono fun _ hi => hi.tgt)⟩

lemma d_arr_on_iff (hf : FitsArr U f) (hx : Fits U X) (hy : Fits U Y) :
    Arr.On (data.arr f) (data.ob X) (data.ob Y) ↔
      ∀ᶠ i in (U : Filter ι), Arr.On (f i) (X i) (Y i) := by
  constructor
  · rintro ⟨hs, ht⟩
    rw [data.src_arr] at hs; rw [data.tgt_arr] at ht
    exact (data.ob_reflect hf.src hx hs).and (data.ob_reflect hf.tgt hy ht) |>.mono
      fun _ ⟨h1, h2⟩ => ⟨h1, h2⟩
  · exact d_arr_on data

lemma d_arr_par_iff (hf : FitsArr U f) (hg : FitsArr U g) :
    (data.arr f).Par (data.arr g) ↔ ∀ᶠ i in (U : Filter ι), (f i).Par (g i) := by
  unfold Arr.Par; rw [data.src_arr, data.tgt_arr]
  exact d_arr_on_iff data hf hg.src hg.tgt

lemma d_cut_mono (hb : FitsCut U B) (h : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    data.cut A ≤ data.cut B := by
  rw [← inf_eq_left, ← data.cut_inf (hb.mono h) hb,
      data.cut_congr (h.mono fun _ => inf_eq_left.mpr)]

lemma d_cut_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    data.cut A ≤ (data.ob X).full := by
  rw [← data.cut_full hx]; exact d_cut_mono data (fits_full hx) h

lemma d_cut_lift_le (hb : FitsCut U B) {a : D.Cut} (ha : a ≤ data.cut B) :
    ∃ A, (∀ i, A i ≤ B i) ∧ data.cut A = a := by
  obtain ⟨A, h, rfl⟩ := data.cut_lift a
  exact ⟨fun i => A i ⊓ B i, fun _ => inf_le_right, (data.cut_inf h hb).trans (inf_eq_left.mpr ha)⟩

lemma d_cut_lift_on (hx : Fits U X) {a : D.Cut} (ha : a ≤ (data.ob X).full) :
    ∃ A, (∀ i, A i ≤ (X i).full) ∧ data.cut A = a :=
  d_cut_lift_le data (fits_full hx) ((data.cut_full hx).symm ▸ ha)

lemma d_cut_im (hf : FitsArr U f) : data.cut (fun i => (f i).im) = (data.arr f).im := by
  unfold Arr.im
  rw [data.cut_map hf (fits_full hf.src), data.cut_full hf.src, data.src_arr]

lemma d_cut_ker (hf : FitsArr U f) : data.cut (fun i => (f i).ker) = (data.arr f).ker := by
  unfold Arr.ker
  rw [data.cut_comap hf fitsCut_bot, data.cut_bot]

lemma d_arr_mono (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    (data.arr f).Mono := by
  rw [Arr.Mono, ← d_cut_ker data hf, ← data.cut_bot]
  exact data.cut_congr h

lemma d_arr_epi (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    (data.arr f).Epi := by
  rw [Arr.Epi, ← d_cut_im data hf, data.tgt_arr, ← data.cut_full hf.tgt]
  exact data.cut_congr h

lemma d_arr_iso (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Iso) :
    (data.arr f).Iso :=
  ⟨d_arr_mono data hf (h.mono fun _ => And.left), d_arr_epi data hf (h.mono fun _ => And.right)⟩

lemma d_ob_plus (hx : Fits U X) (hy : Fits U Y) :
    data.ob (fun i => HasPlus.plus (X i) (Y i)) = HasPlus.plus (data.ob X) (data.ob Y) := by
  have h := congrArg Arr.src (data.arr_fst hx hy)
  rwa [data.src_arr] at h

lemma d_ob_rk (hx : Fits U X) : Tendsto (fun i => (X i).rk) U (𝓝 (data.ob X).rk) := by
  unfold Ob.rk; rw [← data.cut_full hx]; exact data.cut_len (fits_full hx)

lemma d_arr_len (hf : FitsArr U f) : Tendsto (fun i => len (f i)) U (𝓝 (len (data.arr f))) := by
  change Tendsto (fun i => len (f i).im) U (𝓝 (len (data.arr f).im))
  rw [← d_cut_im data hf]; exact data.cut_len (fitsArr_im hf)

lemma d_tendsto_ker (hf : FitsArr U f) :
    Tendsto (fun i => len (f i).ker) U (𝓝 (len (data.arr f).ker)) := by
  rw [← d_cut_ker data hf]; exact data.cut_len (fitsArr_ker hf)

lemma d_tendsto_coker (hf : FitsArr U f) :
    Tendsto (fun i => (f i).tgt.rk - len (f i).im) U
      (𝓝 ((data.arr f).tgt.rk - len (data.arr f))) := by
  rw [data.tgt_arr]; exact (d_ob_rk data hf.tgt).sub (d_arr_len data hf)

lemma d_arr_mono_iff (hf : FitsArr U f) :
    (data.arr f).Mono ↔ Tendsto (fun i => len (f i).ker) U (𝓝 0) := by
  change (data.arr f).ker = ⊥ ↔ _
  have h0 : (data.arr f).ker = ⊥ ↔ len (data.arr f).ker = 0 :=
    ⟨fun e => by rw [e, Cut.len_bot], fun h => (eq_of_len_eq bot_le (Cut.len_bot.trans h.symm)).symm⟩
  rw [h0]
  exact ⟨fun e => e ▸ d_tendsto_ker data hf, tendsto_nhds_unique (d_tendsto_ker data hf)⟩

lemma d_arr_epi_iff (hf : FitsArr U f) :
    (data.arr f).Epi ↔ Tendsto (fun i => (f i).tgt.rk - len (f i).im) U (𝓝 0) := by
  rw [epi_iff_len, eq_comm, ← sub_eq_zero]
  exact ⟨fun e => e ▸ d_tendsto_coker data hf, tendsto_nhds_unique (d_tendsto_coker data hf)⟩

lemma d_arr_zero (hx : Fits U X) (hy : Fits U Y) :
    data.arr (fun i => (X i).zero (Y i)) = (data.ob X).zero (data.ob Y) := by
  have hz : FitsArr U (fun i => (X i).zero (Y i)) := fits_zeroArr hx hy
  have hadd : data.arr (fun i => (X i).zero (Y i)) + data.arr (fun i => (X i).zero (Y i)) =
      data.arr (fun i => (X i).zero (Y i)) := by
    rw [← data.arr_add hz hz]
    exact data.arr_congr (.of_forall fun _ => add_zero_arr _ _)
  apply arr_ext (data.src_arr _) (data.tgt_arr _)
  intro v
  have e := arr_congr_apply hadd v
  rw [arr_add_apply (arr_par_refl _)] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

lemma d_arr_neg (hf : FitsArr U f) : data.arr (fun i => -f i) = -data.arr f := by
  have hadd : data.arr f + data.arr (fun i => -f i) = (data.arr f).src.zero (data.arr f).tgt := by
    rw [← data.arr_add hf (fitsArr_neg hf), data.src_arr, data.tgt_arr, ← d_arr_zero data hf.src hf.tgt]
    exact data.arr_congr (.of_forall fun _ => arr_add_neg _)
  have hs : (data.arr (fun i => -f i)).src = (-data.arr f).src := by
    rw [data.src_arr, src_neg, data.src_arr]; rfl
  have ht : (data.arr (fun i => -f i)).tgt = (-data.arr f).tgt := by
    rw [data.tgt_arr, tgt_neg, data.tgt_arr]; rfl
  have hp : (data.arr f).Par (data.arr (fun i => -f i)) :=
    ⟨by rw [data.src_arr, data.src_arr]; rfl, by rw [data.tgt_arr, data.tgt_arr]; rfl⟩
  apply arr_ext hs ht
  intro v
  have e := arr_congr_apply hadd v
  rw [arr_add_apply (f := data.arr f) (g := data.arr (fun i => -f i)) hp, zero_apply] at e
  exact add_left_cancel (e.trans (add_neg_cancel ((data.arr f) v)).symm)

lemma d_arr_sub (hf : FitsArr U f) (hg : FitsArr U g) :
    data.arr (fun i => f i - g i) = data.arr f - data.arr g :=
  (data.arr_add hf (fitsArr_neg hg)).trans (by rw [d_arr_neg data hg]; rfl)

lemma d_arr_inl (hx : Fits U X) (hy : Fits U Y) :
    data.arr (fun i => (X i).inl (Y i)) = (data.ob X).inl (data.ob Y) := by
  refine tgt_plus_ext (X := data.ob X) (Y := data.ob Y) (by rw [data.src_arr]; rfl)
    (by rw [data.tgt_arr]; exact d_ob_plus data hx hy) rfl ?_ ?_
  · rw [fst_inl, ← data.arr_fst hx hy, ← data.arr_comp (fits_fst hx hy) (fits_inl hx hy),
        ← data.arr_id hx]
    exact data.arr_congr (.of_forall fun _ => fst_inl _ _)
  · rw [snd_inl, ← data.arr_snd hx hy, ← data.arr_comp (fits_snd hx hy) (fits_inl hx hy),
        ← d_arr_zero data hx hy]
    exact data.arr_congr (.of_forall fun _ => snd_inl _ _)

lemma d_arr_inr (hx : Fits U X) (hy : Fits U Y) :
    data.arr (fun i => (X i).inr (Y i)) = (data.ob X).inr (data.ob Y) := by
  refine tgt_plus_ext (X := data.ob X) (Y := data.ob Y) (by rw [data.src_arr]; rfl)
    (by rw [data.tgt_arr]; exact d_ob_plus data hx hy) rfl ?_ ?_
  · rw [fst_inr, ← data.arr_fst hx hy, ← data.arr_comp (fits_fst hx hy) (fits_inr hx hy),
        ← d_arr_zero data hy hx]
    exact data.arr_congr (.of_forall fun _ => fst_inr _ _)
  · rw [snd_inr, ← data.arr_snd hx hy, ← data.arr_comp (fits_snd hx hy) (fits_inr hx hy),
        ← data.arr_id hy]
    exact data.arr_congr (.of_forall fun _ => snd_inr _ _)

lemma d_arr_pair (hf : FitsArr U f) (hg : FitsArr U g) :
    data.arr (fun i => (f i).pair (g i)) = (data.arr f).pair (data.arr g) := by
  unfold Arr.pair
  have hl := fits_inl hf.tgt hg.tgt
  have hr := fits_inr hf.tgt hg.tgt
  rw [data.arr_add (fitsArr_comp hl hf) (fitsArr_comp hr hg),
      data.arr_comp hl hf, data.arr_comp hr hg,
      d_arr_inl data hf.tgt hg.tgt, d_arr_inr data hf.tgt hg.tgt, data.tgt_arr, data.tgt_arr]

lemma d_im_arr_incl [∀ i, (C i).Reg] (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    (data.arr (fun i => (X i).incl (A i))).im = data.cut A := by
  rw [← d_cut_im data (fits_incl hx)]
  exact data.cut_congr (h.mono fun _ => im_incl)

def d_reg [∀ i, (C i).Reg] : D.Reg where
  incl x a h :=
    (show ∃ f : D.Arr, f.tgt = x ∧ f.Mono ∧ f.im = a from by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨A, hA, rfl⟩ := d_cut_lift_on data hx h
      exact ⟨_, d_arr_tgt data (.of_forall fun i => (incl_on (X i) (A i)).tgt),
        d_arr_mono data (fits_incl hx) (.of_forall fun i => mono_incl (X i) (A i)),
        d_im_arr_incl data hx (.of_forall hA)⟩).choose
  incl_tgt x a h := by
    classical exact (Classical.choose_spec (show ∃ f : D.Arr, f.tgt = x ∧ f.Mono ∧ f.im = a from by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨A, hA, rfl⟩ := d_cut_lift_on data hx h
      exact ⟨_, d_arr_tgt data (.of_forall fun i => (incl_on (X i) (A i)).tgt),
        d_arr_mono data (fits_incl hx) (.of_forall fun i => mono_incl (X i) (A i)),
        d_im_arr_incl data hx (.of_forall hA)⟩)).1
  incl_mono x a h := by
    classical exact (Classical.choose_spec (show ∃ f : D.Arr, f.tgt = x ∧ f.Mono ∧ f.im = a from by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨A, hA, rfl⟩ := d_cut_lift_on data hx h
      exact ⟨_, d_arr_tgt data (.of_forall fun i => (incl_on (X i) (A i)).tgt),
        d_arr_mono data (fits_incl hx) (.of_forall fun i => mono_incl (X i) (A i)),
        d_im_arr_incl data hx (.of_forall hA)⟩)).2.1
  incl_im x a h := by
    classical exact (Classical.choose_spec (show ∃ f : D.Arr, f.tgt = x ∧ f.Mono ∧ f.im = a from by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨A, hA, rfl⟩ := d_cut_lift_on data hx h
      exact ⟨_, d_arr_tgt data (.of_forall fun i => (incl_on (X i) (A i)).tgt),
        d_arr_mono data (fits_incl hx) (.of_forall fun i => mono_incl (X i) (A i)),
        d_im_arr_incl data hx (.of_forall hA)⟩)).2.2

def d_coker [∀ i, (C i).Coker] : D.Coker where
  proj x a h :=
    (show ∃ f : D.Arr, f.src = x ∧ f.Epi ∧ f.ker = a from by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨A, hA, rfl⟩ := d_cut_lift_on data hx h
      exact ⟨_, d_arr_src data (.of_forall fun i => (proj_on (X i) (A i)).src),
        d_arr_epi data (fits_proj hx) (.of_forall fun i => epi_proj (X i) (A i)),
        by rw [← d_cut_ker data (fits_proj hx)]
           exact data.cut_congr (.of_forall fun i => ker_proj (hA i))⟩).choose
  proj_src x a h := by
    classical exact (Classical.choose_spec (show ∃ f : D.Arr, f.src = x ∧ f.Epi ∧ f.ker = a from by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨A, hA, rfl⟩ := d_cut_lift_on data hx h
      exact ⟨_, d_arr_src data (.of_forall fun i => (proj_on (X i) (A i)).src),
        d_arr_epi data (fits_proj hx) (.of_forall fun i => epi_proj (X i) (A i)),
        by rw [← d_cut_ker data (fits_proj hx)]
           exact data.cut_congr (.of_forall fun i => ker_proj (hA i))⟩)).1
  proj_epi x a h := by
    classical exact (Classical.choose_spec (show ∃ f : D.Arr, f.src = x ∧ f.Epi ∧ f.ker = a from by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨A, hA, rfl⟩ := d_cut_lift_on data hx h
      exact ⟨_, d_arr_src data (.of_forall fun i => (proj_on (X i) (A i)).src),
        d_arr_epi data (fits_proj hx) (.of_forall fun i => epi_proj (X i) (A i)),
        by rw [← d_cut_ker data (fits_proj hx)]
           exact data.cut_congr (.of_forall fun i => ker_proj (hA i))⟩)).2.1
  proj_ker x a h := by
    classical exact (Classical.choose_spec (show ∃ f : D.Arr, f.src = x ∧ f.Epi ∧ f.ker = a from by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨A, hA, rfl⟩ := d_cut_lift_on data hx h
      exact ⟨_, d_arr_src data (.of_forall fun i => (proj_on (X i) (A i)).src),
        d_arr_epi data (fits_proj hx) (.of_forall fun i => epi_proj (X i) (A i)),
        by rw [← d_cut_ker data (fits_proj hx)]
           exact data.cut_congr (.of_forall fun i => ker_proj (hA i))⟩)).2.2

def d_ab [∀ i, (C i).Ab] : D.Ab :=
  { toReg := d_reg data, toCoker := d_coker data }

lemma d_exists_fraction [∀ i, (C i).Reg] (a : D.Arr) :
    ∃ s f, (FitsArr U s ∧ (data.arr s).Iso) ∧ FitsArr U f ∧
      (data.arr s).tgt = a.src ∧ Arr.comp a (data.arr s) = data.arr f := by
  letI := d_reg data
  obtain ⟨X, hx, ex⟩ := data.ob_lift a.src
  obtain ⟨Y, hy, ey⟩ := data.ob_lift a.tgt
  have ha : Arr.On a (data.ob X) (data.ob Y) := ⟨ex.symm, ey.symm⟩
  let Z := fun i => HasPlus.plus (X i) (Y i)
  have hz : Fits U Z := fits_plus hx hy
  have hgl : a.graph ≤ (data.ob Z).full := by
    change a.graph ≤ _
    dsimp only [Z]
    rw [d_ob_plus data hx hy, ← ha.src, ← ha.tgt]
    exact im_le_full _
  obtain ⟨A, hA, eA⟩ := d_cut_lift_on data hz hgl
  let b := fun i => (Z i).incl (A i)
  have hb : FitsArr U b := fits_incl hz
  have hm : (data.arr b).Mono := d_arr_mono data hb (.of_forall fun i => mono_incl (Z i) (A i))
  have him : (data.arr b).im = a.graph := (d_im_arr_incl data hz (.of_forall hA)).trans eA
  have hbt : (data.arr b).tgt = HasPlus.plus a.src a.tgt := by
    rw [d_arr_tgt data (.of_forall fun i => (incl_on (Z i) (A i)).tgt)]
    dsimp only [Z]; rw [d_ob_plus data hx hy, ex, ey]
  have hlen_im : len a.graph = a.src.rk := by
    have hm_gr : (a.src.id.pair a).Mono := mono_iff.mpr fun v hv h0 => by
      have := arr_congr_apply (fst_pair (f := a.src.id) (g := a) rfl) v
      change (a.src.fst a.tgt) ((a.src.id.pair a) v) = a.src.id v at this
      rw [h0, map_zero, id_apply (X := a.src) hv] at this
      exact this.symm
    exact hm_gr.len_eq
  have hepi_s : (Arr.comp (a.src.fst a.tgt) (data.arr b)).Epi := by
    apply epi_iff.mpr; intro v hv
    have hm' : (a.src.id.pair a) v ∈ (data.arr b).im := him.symm ▸ mem_im.mpr ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hbw⟩ := mem_im.mp hm'
    refine ⟨w, hw, ?_⟩
    change (a.src.fst a.tgt) ((data.arr b) w) = v
    rw [hbw]
    have := arr_congr_apply (fst_pair (f := a.src.id) (g := a) rfl) v
    change (a.src.fst a.tgt) ((a.src.id.pair a) v) = a.src.id v at this
    rwa [id_apply (X := a.src) hv] at this
  have hiso_s : (Arr.comp (a.src.fst a.tgt) (data.arr b)).Iso :=
    hepi_s.iso_of_le (by
      rw [src_comp, tgt_comp]; change (data.arr b).src.rk ≤ a.src.rk
      rw [← hm.len_eq, show len (data.arr b) = len (data.arr b).im from rfl, him, hlen_im])
  have heq_s : Arr.comp a (Arr.comp (a.src.fst a.tgt) (data.arr b)) =
      Arr.comp (a.src.snd a.tgt) (data.arr b) := by
    apply arr_ext (f := Arr.comp a (Arr.comp (a.src.fst a.tgt) (data.arr b)))
      (g := Arr.comp (a.src.snd a.tgt) (data.arr b)) rfl
      (by rw [tgt_comp, tgt_comp]; rfl)
    intro w
    obtain ⟨v, hv, hvw⟩ := mem_im.mp (by
      have hm' : (data.arr b) w ∈ (data.arr b).im :=
        mem_im.mpr ⟨D.pr (data.arr b).src w, D.pr_mem _ w, D.src_rule (data.arr b).good w⟩
      rwa [him] at hm')
    change a ((a.src.fst a.tgt) ((data.arr b) w)) = (a.src.snd a.tgt) ((data.arr b) w)
    rw [← hvw]
    have e1 := arr_congr_apply (fst_pair (f := a.src.id) (g := a) rfl) v
    have e2 := arr_congr_apply (snd_pair (f := a.src.id) (g := a) rfl) v
    change (a.src.fst a.tgt) ((a.src.id.pair a) v) = a.src.id v at e1
    change (a.src.snd a.tgt) ((a.src.id.pair a) v) = a v at e2
    rw [e1, e2, id_apply (X := a.src) hv]
  refine ⟨fun i => Arr.comp ((X i).fst (Y i)) (b i),
    fun i => Arr.comp ((X i).snd (Y i)) (b i),
    ⟨fitsArr_comp (fits_fst hx hy) hb, ?_⟩,
    fitsArr_comp (fits_snd hx hy) hb, ?_, ?_⟩
  · rw [data.arr_comp (fits_fst hx hy) hb, data.arr_fst hx hy, ex, ey]
    exact hiso_s
  · rw [data.tgt_arr]; exact ex
  · rw [data.arr_comp (fits_fst hx hy) hb, data.arr_comp (fits_snd hx hy) hb,
        data.arr_fst hx hy, data.arr_snd hx hy, ex, ey]
    exact heq_s

lemma d_exists_equalizer [∀ i, (C i).Reg] (hf : FitsArr U f) (hg : FitsArr U g)
    (h : data.arr f = data.arr g) :
    ∃ s, (FitsArr U s ∧ (data.arr s).Iso) ∧
      ∀ᶠ i in (U : Filter ι), (s i).tgt = (f i).src ∧ Arr.comp (f i) (s i) = Arr.comp (g i) (s i) := by
  let d := fun i => f i - g i
  have hd : FitsArr U d := fitsArr_sub hf
  have hker : (data.arr d).ker = (data.arr d).src.full := by
    dsimp only [d]; rw [d_arr_sub data hf hg, h]
    change (_ + -data.arr g).ker = (data.arr g).src.full
    rw [arr_add_neg, ker_zero]
  let s := fun i => (d i).src.incl (d i).ker
  have hs : FitsArr U s := fits_incl hd.src
  refine ⟨s, ⟨hs, d_arr_mono data hs (.of_forall fun i => mono_incl _ _), ?_⟩, ?_⟩
  · have et : (data.arr s).tgt = (data.arr d).src := by
      rw [data.src_arr]
      exact d_arr_tgt data (.of_forall fun i => (incl_on _ _).tgt)
    rw [Arr.Epi, et, ← hker, ← d_cut_ker data hd]
    exact d_im_arr_incl data hd.src (.of_forall fun i => ker_le_full (d i))
  · exact ((d_arr_par_iff data hf hg).mp (h ▸ arr_par_refl _)).mono fun i hi =>
      ⟨(incl_on _ _).tgt, arr_ext rfl hi.tgt fun v => by
        have hm := map_incl_apply_mem (d i).src (d i).ker v
        have h0 := (mem_ker.mp hm.1).2
        rw [sub_apply hi, sub_eq_zero] at h0
        exact h0⟩

/-! ## Descent helper (`PreFun`) -/

private structure DPreFun {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet}
    [∀ i, (C i).Length] {D : Sheet} [D.Length] [D.Ranked] [D.HonestMeets]
    (data : UP.Data U C D) where
  ob : (∀ i, (C i).Ob) → D.Ob
  arr : (∀ i, (C i).Arr) → D.Arr
  ob_congr {X' Y'} : Fits U X' → (∀ᶠ i in (U : Filter ι), X' i = Y' i) → ob X' = ob Y'
  arr_congr {f' g'} : FitsArr U f' → (∀ᶠ i in (U : Filter ι), f' i = g' i) → arr f' = arr g'
  arr_on {f'} : FitsArr U f' → Arr.On (arr f') (ob (fun i => (f' i).src)) (ob (fun i => (f' i).tgt))
  arr_id {X'} : Fits U X' → arr (fun i => (X' i).id) = (ob X').id
  arr_add {f' g'} : FitsArr U f' → FitsArr U g' → (∀ᶠ i in (U : Filter ι), (f' i).Par (g' i)) →
    arr (fun i => f' i + g' i) = arr f' + arr g'
  arr_comp {g' f'} : FitsArr U g' → FitsArr U f' → (∀ᶠ i in (U : Filter ι), (f' i).tgt = (g' i).src) →
    arr (fun i => Arr.comp (g' i) (f' i)) = Arr.comp (arr g') (arr f')
  arr_iso {f'} : FitsArr U f' → (data.arr f').Iso → (arr f').Iso

private lemma d_desc [∀ i, (C i).Reg] (p : DPreFun data) :
    ∃ (ob : D.Ob → D.Ob) (arr : D.Arr → D.Arr),
      (∀ a, (arr a).src = ob a.src) ∧
      (∀ a, (arr a).tgt = ob a.tgt) ∧
      (∀ x, arr x.id = (ob x).id) ∧
      (∀ a b, a.Par b → arr (a + b) = arr a + arr b) ∧
      (∀ b a, a.tgt = b.src → arr (Arr.comp b a) = Arr.comp (arr b) (arr a)) ∧
      (∀ X, Fits U X → ob (data.ob X) = p.ob X) ∧
      (∀ f, FitsArr U f → arr (data.arr f) = p.arr f) := by
  let rep (x : D.Ob) := (data.ob_lift x).choose
  have fits_rep (x : D.Ob) : Fits U (rep x) := (data.ob_lift x).choose_spec.1
  have ob_rep (x : D.Ob) : data.ob (rep x) = x := (data.ob_lift x).choose_spec.2
  have rep_ob {X} (hx : Fits U X) : ∀ᶠ i in (U : Filter ι), rep (data.ob X) i = X i :=
    data.ob_reflect (fits_rep _) hx (ob_rep _)
  have arr_eq_of_eq {f g} (hf : FitsArr U f) (hg : FitsArr U g) (e : data.arr f = data.arr g) :
      p.arr f = p.arr g := by
    obtain ⟨s, ⟨hsf, hsi⟩, h⟩ := d_exists_equalizer data hf hg e
    have hi := p.arr_iso hsf hsi
    have mf := h.mono fun _ hh => hh.1
    have mg := (mf.and ((d_arr_par_iff data hf hg).mp (e ▸ arr_par_refl _))).mono
      fun _ ⟨h1, h2⟩ => h1.trans h2.src
    apply hi.2.cancel
    · rw [(p.arr_on hsf).tgt, (p.arr_on hf).src]; exact p.ob_congr hsf.tgt mf
    · rw [(p.arr_on hsf).tgt, (p.arr_on hg).src]; exact p.ob_congr hsf.tgt mg
    · rw [← p.arr_comp hf hsf mf, ← p.arr_comp hg hsf mg]
      exact p.arr_congr (fitsArr_comp hf hsf) (h.mono fun _ hh => hh.2)
  let q (x : D.Ob) := p.ob (rep x)
  have hq X (hx : Fits U X) : q (data.ob X) = p.ob X := p.ob_congr (fits_rep _) (rep_ob hx)
  let Good (a : D.Arr) := ∃ f, FitsArr U f ∧ data.arr f = a
  have ex (a : D.Arr) : ∃ b, ∀ f, FitsArr U f → data.arr f = a → b = p.arr f := by
    by_cases h : Good a
    · obtain ⟨g, hg, rfl⟩ := h
      exact ⟨p.arr g, fun _ hf e => arr_eq_of_eq hg hf e.symm⟩
    · exact ⟨(0 : D.Ob).id, fun f hf e => (h ⟨f, hf, e⟩).elim⟩
  let r a := (ex a).choose
  have hr f (hf : FitsArr U f) : r (data.arr f) = p.arr f := (ex _).choose_spec f hf rfl
  let E : ExtensionData D D := {
    Good := Good
    id x := by obtain ⟨X, hx, rfl⟩ := data.ob_lift x; exact ⟨_, fits_id hx, data.arr_id hx⟩
    add := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ -; exact ⟨_, fitsArr_add hf, data.arr_add hf hg⟩
    comp := by rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ -; exact ⟨_, fitsArr_comp hg hf, data.arr_comp hg hf⟩
    clear a := by
      obtain ⟨s, f, ⟨hsf, hsi⟩, hf, em, e⟩ := d_exists_fraction data a
      exact ⟨_, ⟨_, hsf, rfl⟩, hsi, em, ⟨_, hf, e.symm⟩⟩
    ob := q
    arr := r
    src_arr := by rintro _ ⟨f, hf, rfl⟩; rw [hr _ hf, data.src_arr, hq _ hf.src]; exact (p.arr_on hf).src
    tgt_arr := by rintro _ ⟨f, hf, rfl⟩; rw [hr _ hf, data.tgt_arr, hq _ hf.tgt]; exact (p.arr_on hf).tgt
    arr_id x := by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      rw [← data.arr_id hx, hr _ (fits_id hx), hq _ hx]; exact p.arr_id hx
    arr_add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hp
      rw [hr _ hf, hr _ hg, ← data.arr_add hf hg, hr _ (fitsArr_add hf)]
      exact p.arr_add hf hg ((d_arr_par_iff data hf hg).mp hp)
    arr_comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ e
      rw [data.tgt_arr, data.src_arr] at e
      rw [hr _ hf, hr _ hg, ← data.arr_comp hg hf, hr _ (fitsArr_comp hg hf)]
      exact p.arr_comp hg hf (data.ob_reflect hf.tgt hg.src e)
    arr_iso := by rintro _ ⟨f, hf, rfl⟩ hi; rw [hr _ hf]; exact p.arr_iso hf hi }
  obtain ⟨ob, arr, ho, hs, ht, hid, had, hcp, ha⟩ := extensionData_extend E
  exact ⟨ob, arr, hs, ht, hid, had, hcp,
    fun X hx => (congrFun ho _).trans (hq X hx),
    fun f hf => (ha _ ⟨f, hf, rfl⟩).trans (hr f hf)⟩

/-! ## `Tensor`, `Rectangle`, `ProductLength` on `D` -/

section TensorInst
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength] [∀ i, (C i).Reg]

lemma d_tensor_and_rect :
    ∃ (t : D.Tensor) (r : @Sheet.Rectangle D t),
      @Sheet.ProductLength D t r _ ∧
      data.ob (fun _ => 1) = t.obMonoid.one ∧
      (∀ X Y, Fits U X → Fits U Y → data.ob (fun i => X i * Y i) = t.obMonoid.mul (data.ob X) (data.ob Y)) ∧
      (∀ f g, FitsArr U f → FitsArr U g → data.arr (fun i => f i * g i) = t.arrMonoid.mul (data.arr f) (data.arr g)) ∧
      (∀ X Y, Fits U X → Fits U Y → data.arr (fun i => (X i).swap (Y i)) = t.braid (data.ob X) (data.ob Y)) ∧
      (∀ A B, FitsCut U A → FitsCut U B → data.cut (fun i => A i * B i) = r.cutMonoid.mul (data.cut A) (data.cut B)) := by
  let rep (x : D.Ob) := (data.ob_lift x).choose
  have fits_rep (x : D.Ob) : Fits U (rep x) := (data.ob_lift x).choose_spec.1
  have ob_rep (x : D.Ob) : data.ob (rep x) = x := (data.ob_lift x).choose_spec.2
  have rep_ob {X} (hx : Fits U X) : ∀ᶠ i in (U : Filter ι), rep (data.ob X) i = X i :=
    data.ob_reflect (fits_rep _) hx (ob_rep _)
  let ob1 : D.Ob := data.ob (fun _ => 1)
  let obM (x y : D.Ob) : D.Ob := data.ob (fun i => rep x i * rep y i)
  have obM_eq {X Y} (hx : Fits U X) (hy : Fits U Y) :
      data.ob (fun i => X i * Y i) = obM (data.ob X) (data.ob Y) :=
    (data.ob_congr (((rep_ob hx).and (rep_ob hy)).mono fun _ h => congrArg₂ (· * ·) h.1 h.2)).symm
  letI : Monoid D.Ob := {
    one := ob1
    mul := obM
    one_mul := fun x => by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      change obM ob1 (data.ob X) = data.ob X
      dsimp only [ob1]; rw [← obM_eq fits_one hx]
      exact data.ob_congr (.of_forall fun _ => one_mul _)
    mul_one := fun x => by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      change obM (data.ob X) ob1 = data.ob X
      dsimp only [ob1]; rw [← obM_eq hx fits_one]
      exact data.ob_congr (.of_forall fun _ => mul_one _)
    mul_assoc := fun x y z => by
      obtain ⟨X, hx, rfl⟩ := data.ob_lift x
      obtain ⟨Y, hy, rfl⟩ := data.ob_lift y
      obtain ⟨Z, hz, rfl⟩ := data.ob_lift z
      change obM (obM (data.ob X) (data.ob Y)) (data.ob Z) = obM (data.ob X) (obM (data.ob Y) (data.ob Z))
      rw [← obM_eq hx hy, ← obM_eq hy hz, ← obM_eq (fits_mul hx hy) hz, ← obM_eq hx (fits_mul hy hz)]
      exact data.ob_congr (.of_forall fun _ => mul_assoc _ _ _) }
  have arr_prod_on {f g} (hf : FitsArr U f) (hg : FitsArr U g) :
      Arr.On (data.arr (fun i => f i * g i))
        ((data.arr f).src * (data.arr g).src) ((data.arr f).tgt * (data.arr g).tgt) := by
    rw [data.src_arr, data.src_arr, data.tgt_arr, data.tgt_arr]
    change Arr.On _ (obM (data.ob _) (data.ob _)) (obM (data.ob _) (data.ob _))
    rw [← obM_eq hf.src hg.src, ← obM_eq hf.tgt hg.tgt]
    exact d_arr_on data (.of_forall fun _ => ⟨src_mul _ _, tgt_mul _ _⟩)
  have prod_rank (x y : D.Ob) : (x * y).rk = x.rk * y.rk := by
    obtain ⟨X, hx, rfl⟩ := data.ob_lift x
    obtain ⟨Y, hy, rfl⟩ := data.ob_lift y
    change (obM (data.ob X) (data.ob Y)).rk = _
    rw [← obM_eq hx hy]
    exact tendsto_nhds_unique (d_ob_rk data (fits_mul hx hy))
      (((d_ob_rk data hx).mul (d_ob_rk data hy)).congr fun _ => (rank_prod_sheet _ _).symm)
  have arr_prod_len {f g} (hf : FitsArr U f) (hg : FitsArr U g) :
      len (data.arr (fun i => f i * g i)) = len (data.arr f) * len (data.arr g) :=
    tendsto_nhds_unique (d_arr_len data (fitsArr_mul hf hg))
      (((d_arr_len data hf).mul (d_arr_len data hg)).congr fun i => by
        symm
        change len (f i * g i).im = len (f i).im * len (g i).im
        rw [Arr.im, src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]
        exact ProductLength.len_mul (im_le_full _) (im_le_full _))
  have arr_prod_iso {f g} (hf : FitsArr U f) (hg : FitsArr U g)
      (hi : (data.arr f).Iso) (hj : (data.arr g).Iso) :
      (data.arr (fun i => f i * g i)).Iso := by
    have ho := arr_prod_on hf hg
    rw [Arr.Iso, mono_iff_len, epi_iff_len, ho.src, ho.tgt, prod_rank, prod_rank,
        arr_prod_len hf hg]
    exact ⟨congrArg₂ _ (mono_iff_len.mp hi.1) (mono_iff_len.mp hj.1),
           congrArg₂ _ (epi_iff_len.mp hi.2) (epi_iff_len.mp hj.2)⟩
  let preR (x : D.Ob) : DPreFun data := {
    ob := fun X => data.ob X * x
    arr := fun f => data.arr (fun i => f i * (rep x i).id)
    ob_congr := fun _ he => by rw [data.ob_congr he]
    arr_congr := fun _ he => data.arr_congr (he.mono fun _ hi => by rw [hi])
    arr_on := fun hf => by
      have t := arr_prod_on hf (fits_id (fits_rep x))
      rw [data.arr_id (fits_rep x), ob_rep, data.src_arr, data.tgt_arr] at t
      exact t
    arr_id := fun {X} hx => by
      simp only [← ob_id_mul]
      rw [data.arr_id (fits_mul hx (fits_rep x))]
      change (data.ob (fun i => X i * rep x i)).id = (obM (data.ob X) x).id
      rw [obM_eq hx (fits_rep x), ob_rep]
    arr_add := fun hf hg hp => by
      rw [← data.arr_add (fitsArr_mul hf (fits_id (fits_rep x)))
            (fitsArr_mul hg (fits_id (fits_rep x)))]
      exact data.arr_congr (hp.mono fun _ hi => add_mul_arr hi _)
    arr_comp := fun hg hf hm => by
      rw [← data.arr_comp (fitsArr_mul hg (fits_id (fits_rep x)))
            (fitsArr_mul hf (fits_id (fits_rep x)))]
      exact data.arr_congr (hm.mono fun _ hi => (comp_mul_id hi _).symm)
    arr_iso := fun hf hi => by
      have e : (data.arr (fun i => (rep x i).id)).Iso := by
        rw [data.arr_id (fits_rep x)]; exact iso_id _
      exact arr_prod_iso hf (fits_id (fits_rep x)) hi e }
  let preL (x : D.Ob) : DPreFun data := {
    ob := fun X => x * data.ob X
    arr := fun f => data.arr (fun i => (rep x i).id * f i)
    ob_congr := fun _ he => by rw [data.ob_congr he]
    arr_congr := fun _ he => data.arr_congr (he.mono fun _ hi => by rw [hi])
    arr_on := fun hf => by
      have t := arr_prod_on (fits_id (fits_rep x)) hf
      rw [data.arr_id (fits_rep x), ob_rep, data.src_arr, data.tgt_arr] at t
      exact t
    arr_id := fun {X} hx => by
      simp only [← ob_id_mul]
      rw [data.arr_id (fits_mul (fits_rep x) hx)]
      change (data.ob (fun i => rep x i * X i)).id = (obM x (data.ob X)).id
      rw [obM_eq (fits_rep x) hx, ob_rep]
    arr_add := fun hf hg hp => by
      rw [← data.arr_add (fitsArr_mul (fits_id (fits_rep x)) hf)
            (fitsArr_mul (fits_id (fits_rep x)) hg)]
      exact data.arr_congr (hp.mono fun _ hi => mul_add_arr _ hi)
    arr_comp := fun hg hf hm => by
      rw [← data.arr_comp (fitsArr_mul (fits_id (fits_rep x)) hg)
            (fitsArr_mul (fits_id (fits_rep x)) hf)]
      exact data.arr_congr (hm.mono fun _ hi => (id_mul_comp _ hi).symm)
    arr_iso := fun hf hi => by
      have e : (data.arr (fun i => (rep x i).id)).Iso := by
        rw [data.arr_id (fits_rep x)]; exact iso_id _
      exact arr_prod_iso (fits_id (fits_rep x)) hf e hi }
  choose Rob Rarr Rsrc Rtgt Rid Radd Rcomp Rob_eq Rarr_eq using fun x => d_desc data (preR x)
  choose Lob Larr Lsrc Ltgt Lid Ladd Lcomp Lob_eq Larr_eq using fun x => d_desc data (preL x)
  have Rob_all (x y : D.Ob) : Rob x y = y * x := by
    obtain ⟨Y, hy, rfl⟩ := data.ob_lift y; exact Rob_eq x Y hy
  have Lob_all (x y : D.Ob) : Lob x y = x * y := by
    obtain ⟨Y, hy, rfl⟩ := data.ob_lift y; exact Lob_eq x Y hy
  have Rarr_val {X f} (hx : Fits U X) (hf : FitsArr U f) :
      Rarr (data.ob X) (data.arr f) = data.arr (fun i => f i * (X i).id) :=
    (Rarr_eq _ f hf).trans (data.arr_congr ((rep_ob hx).mono fun i hi => congrArg (fun Y => f i * Y.id) hi))
  have Larr_val {X f} (hx : Fits U X) (hf : FitsArr U f) :
      Larr (data.ob X) (data.arr f) = data.arr (fun i => (X i).id * f i) :=
    (Larr_eq _ f hf).trans (data.arr_congr ((rep_ob hx).mono fun i hi => congrArg (fun Y => Y.id * f i) hi))
  have Riso (x : D.Ob) {a : D.Arr} (ha : a.Iso) : (Rarr x a).Iso := by
    have e1 := Rcomp x (inv a) a (by rw [src_inv])
    have e2 := Rcomp x a (inv a) (by rw [tgt_inv])
    rw [iso_inv_comp ha, Rid, Rob_all] at e1
    rw [iso_comp_inv ha, Rid, Rob_all] at e2
    exact ⟨mono_iff.mpr fun v hv h0 => by
        have := arr_congr_apply e1 v
        rw [comp_apply, h0, map_zero, id_apply (X := a.src * x) (by rwa [Rsrc, Rob_all] at hv)] at this
        exact this,
      epi_iff.mpr fun w hw => by
        have := arr_congr_apply e2 w
        rw [comp_apply, id_apply (X := a.tgt * x) (by rwa [Rtgt, Rob_all] at hw)] at this
        exact ⟨Rarr x (inv a) w, by
          have ht := D.tgt_rule (Rarr x (inv a)).good w
          rw [Rtgt, Rob_all, tgt_inv] at ht
          rw [Rsrc, Rob_all]; exact ht, this.symm⟩⟩
  have Liso (x : D.Ob) {a : D.Arr} (ha : a.Iso) : (Larr x a).Iso := by
    have e1 := Lcomp x (inv a) a (by rw [src_inv])
    have e2 := Lcomp x a (inv a) (by rw [tgt_inv])
    rw [iso_inv_comp ha, Lid, Lob_all] at e1
    rw [iso_comp_inv ha, Lid, Lob_all] at e2
    exact ⟨mono_iff.mpr fun v hv h0 => by
        have := arr_congr_apply e1 v
        rw [comp_apply, h0, map_zero, id_apply (X := x * a.src) (by rwa [Lsrc, Lob_all] at hv)] at this
        exact this,
      epi_iff.mpr fun w hw => by
        have := arr_congr_apply e2 w
        rw [comp_apply, id_apply (X := x * a.tgt) (by rwa [Ltgt, Lob_all] at hw)] at this
        exact ⟨Larr x (inv a) w, by
          have ht := D.tgt_rule (Larr x (inv a)).good w
          rw [Ltgt, Lob_all, tgt_inv] at ht
          rw [Lsrc, Lob_all]; exact ht, this.symm⟩⟩
  let arrM (a b : D.Arr) : D.Arr := Arr.comp (Rarr b.tgt a) (Larr a.src b)
  have arr_prod {f g} (hf : FitsArr U f) (hg : FitsArr U g) :
      data.arr (fun i => f i * g i) = arrM (data.arr f) (data.arr g) := by
    dsimp only [arrM]
    rw [data.src_arr, data.tgt_arr, Rarr_val hg.tgt hf, Larr_val hf.src hg,
        ← data.arr_comp (fitsArr_mul hf (fits_id hg.tgt)) (fitsArr_mul (fits_id hf.src) hg)]
    exact data.arr_congr (.of_forall fun _ => mul_eq_comp _ _)
  have src_prod (a b : D.Arr) : (arrM a b).src = a.src * b.src := by
    dsimp only [arrM]; rw [src_comp, Lsrc, Lob_all]
  have tgt_prod (a b : D.Arr) : (arrM a b).tgt = a.tgt * b.tgt := by
    dsimp only [arrM]; rw [tgt_comp, Rtgt, Rob_all]
  have iso_prod {a b : D.Arr} (ha : a.Iso) (hb : b.Iso) : (arrM a b).Iso :=
    (Riso b.tgt ha).comp (Liso a.src hb) (by rw [Ltgt, Lob_all, Rsrc, Rob_all])
  have nat_ext (Fob Gob : D.Ob → D.Ob) (Farr Garr : D.Arr → D.Arr)
      (Fsrc : ∀ a, (Farr a).src = Fob a.src) (Ftgt : ∀ a, (Farr a).tgt = Fob a.tgt)
      (Gsrc : ∀ a, (Garr a).src = Gob a.src) (Gtgt : ∀ a, (Garr a).tgt = Gob a.tgt)
      (Fcomp : ∀ b a, a.tgt = b.src → Farr (Arr.comp b a) = Arr.comp (Farr b) (Farr a))
      (Gcomp : ∀ b a, a.tgt = b.src → Garr (Arr.comp b a) = Arr.comp (Garr b) (Garr a))
      (Fiso : ∀ a, a.Iso → (Farr a).Iso)
      (η : ∀ x, D.Arr) (ηon : ∀ x, Arr.On (η x) (Fob x) (Gob x))
      (base : ∀ f, FitsArr U f →
        Arr.comp (η (data.arr f).tgt) (Farr (data.arr f)) =
          Arr.comp (Garr (data.arr f)) (η (data.arr f).src)) (a : D.Arr) :
      Arr.comp (η a.tgt) (Farr a) = Arr.comp (Garr a) (η a.src) := by
    obtain ⟨s, f, ⟨hsf, hsi⟩, hf, ms, es⟩ := d_exists_fraction data a
    apply (Fiso (data.arr s) hsi).2.cancel
    · rw [Ftgt, ms, src_comp, Fsrc]
    · rw [Ftgt, ms, src_comp, (ηon _).src]
    · have ht1 : a.tgt = (data.arr f).tgt := by rw [← es, tgt_comp]
      have hs1 : (data.arr f).src = (data.arr s).src := by rw [← es, src_comp]
      have hbf := base f hf
      rw [← ht1, hs1] at hbf
      have hbs : Arr.comp (η a.src) (Farr (data.arr s)) =
          Arr.comp (Garr (data.arr s)) (η (data.arr s).src) := by
        simpa [ms] using base s hsf
      rw [comp_assoc, ← Fcomp a (data.arr s) ms, es, hbf, ← es,
          Gcomp a (data.arr s) ms, comp_assoc, ← hbs, ← comp_assoc]
  have interchange (a b : D.Arr) :
      Arr.comp (Rarr b.tgt a) (Larr a.src b) = Arr.comp (Larr a.tgt b) (Rarr b.src a) := by
    symm
    refine nat_ext (Rob b.src) (Rob b.tgt) (Rarr b.src) (Rarr b.tgt)
      (Rsrc b.src) (Rtgt b.src) (Rsrc b.tgt) (Rtgt b.tgt)
      (Rcomp b.src) (Rcomp b.tgt) (fun _ => Riso b.src)
      (fun x => Larr x b) (fun x => ⟨by rw [Lsrc, Lob_all, Rob_all], by rw [Ltgt, Lob_all, Rob_all]⟩)
      (fun f hf => ?_) a
    symm
    refine nat_ext (Lob (data.arr f).src) (Lob (data.arr f).tgt)
      (Larr (data.arr f).src) (Larr (data.arr f).tgt)
      (Lsrc _) (Ltgt _) (Lsrc _) (Ltgt _)
      (Lcomp _) (Lcomp _) (fun _ => Liso _)
      (fun y => Rarr y (data.arr f))
      (fun y => ⟨by rw [Rsrc, Rob_all, Lob_all], by rw [Rtgt, Rob_all, Lob_all]⟩)
      (fun g hg => ?_) b
    rw [data.src_arr, data.tgt_arr, data.src_arr, data.tgt_arr,
        Rarr_val hg.src hf, Larr_val hf.tgt hg, Rarr_val hg.tgt hf, Larr_val hf.src hg,
        ← data.arr_comp (fitsArr_mul (fits_id hf.tgt) hg) (fitsArr_mul hf (fits_id hg.src)),
        ← data.arr_comp (fitsArr_mul hf (fits_id hg.tgt)) (fitsArr_mul (fits_id hf.src) hg)]
    exact data.arr_congr (.of_forall fun _ => (mul_eq_comp _ _).symm.trans (mul_eq_comp' _ _))
  have prod_comp {a b c d : D.Arr} (h : a.tgt = c.src) (k : b.tgt = d.src) :
      Arr.comp (arrM c d) (arrM a b) = arrM (Arr.comp c a) (Arr.comp d b) := by
    dsimp only [arrM]
    rw [src_comp, tgt_comp, Rcomp d.tgt c a h, Lcomp a.src d b k,
        comp_assoc, ← comp_assoc (Larr c.src d), ← h, k, ← interchange, comp_assoc, comp_assoc]
  have prod_add {a b : D.Arr} (hp : a.Par b) (c : D.Arr) :
      arrM (a + b) c = arrM a c + arrM b c := by
    dsimp only [arrM]
    rw [show (a + b).src = a.src from rfl, Radd c.tgt a b hp,
        arr_add_comp (f := Rarr c.tgt a) (g := Rarr c.tgt b)
          ⟨by rw [Rsrc, Rsrc, hp.src], by rw [Rtgt, Rtgt, hp.tgt]⟩, hp.src]
  have prod_id (x y : D.Ob) : (x * y).id = arrM x.id y.id := by
    dsimp only [arrM]; rw [src_id, tgt_id, Rid, Lid, Rob_all, Lob_all]
    exact (comp_id (f := (x * y).id) rfl).symm
  let arr1 : D.Arr := (1 : D.Ob).id
  have arr_unit : data.arr (fun _ => 1) = arr1 := by
    dsimp only [arr1]
    rw [show (1 : D.Ob) = data.ob (fun _ => 1) from rfl, ← data.arr_id fits_one]
    exact data.arr_congr (.of_forall fun _ => ob_id_one.symm)
  have arr_induction {P : D.Arr → Prop}
      (base : ∀ f, FitsArr U f → P (data.arr f))
      (step : ∀ b s : D.Arr, s.Iso → s.tgt = b.src → P s → P (Arr.comp b s) → P b)
      (a : D.Arr) : P a := by
    obtain ⟨s, f, ⟨hsf, hsi⟩, hf, ms, es⟩ := d_exists_fraction data a
    exact step a (data.arr s) hsi ms (base s hsf) (es.symm ▸ base f hf)
  have prod_assoc (a b c : D.Arr) : arrM (arrM a b) c = arrM a (arrM b c) := by
    have base {f g h} (hf : FitsArr U f) (hg : FitsArr U g) (hh : FitsArr U h) :
        arrM (arrM (data.arr f) (data.arr g)) (data.arr h) =
          arrM (data.arr f) (arrM (data.arr g) (data.arr h)) := by
      rw [← arr_prod hf hg, ← arr_prod hg hh, ← arr_prod (fitsArr_mul hf hg) hh,
          ← arr_prod hf (fitsArr_mul hg hh)]
      exact data.arr_congr (.of_forall fun _ => mul_assoc _ _ _)
    obtain ⟨s, f, ⟨hsf, hsi⟩, hf, ms, es⟩ := d_exists_fraction data a
    obtain ⟨t, g, ⟨htf, hti⟩, hg, mt, et⟩ := d_exists_fraction data b
    obtain ⟨u, h, ⟨huf, hui⟩, hh, mu, eu⟩ := d_exists_fraction data c
    apply (iso_prod (iso_prod hsi hti) hui).2.cancel
    · rw [tgt_prod, tgt_prod, src_prod, src_prod, ms, mt, mu]
    · rw [tgt_prod, tgt_prod, src_prod, src_prod, ms, mt, mu, mul_assoc]
    · calc Arr.comp (arrM (arrM a b) c) (arrM (arrM (data.arr s) (data.arr t)) (data.arr u))
          = arrM (arrM (data.arr f) (data.arr g)) (data.arr h) := by
              rw [prod_comp (a := arrM (data.arr s) (data.arr t)) (b := data.arr u)
                    (c := arrM a b) (d := c) (by rw [tgt_prod, src_prod, ms, mt]) mu,
                  prod_comp (a := data.arr s) (b := data.arr t) (c := a) (d := b) ms mt, es, et, eu]
        _ = arrM (data.arr f) (arrM (data.arr g) (data.arr h)) := base hf hg hh
        _ = Arr.comp (arrM a (arrM b c)) (arrM (data.arr s) (arrM (data.arr t) (data.arr u))) := by
              rw [prod_comp (a := data.arr s) (b := arrM (data.arr t) (data.arr u))
                    (c := a) (d := arrM b c) ms (by rw [tgt_prod, src_prod, mt, mu]),
                  prod_comp (a := data.arr t) (b := data.arr u) (c := b) (d := c) mt mu, es, et, eu]
        _ = Arr.comp (arrM a (arrM b c)) (arrM (arrM (data.arr s) (data.arr t)) (data.arr u)) := by
              rw [base hsf htf huf]
  have prod_unit (a : D.Arr) : arrM a arr1 = a :=
    arr_induction (P := fun x => arrM x arr1 = x)
      (fun f hf => by
        rw [← arr_unit, ← arr_prod hf fitsArr_one]
        exact data.arr_congr (.of_forall fun _ => mul_one _))
      (fun b s hs ms h1 h2 => by
        apply hs.2.cancel
        · rw [ms, src_prod]; exact (mul_one b.src).symm
        · exact ms
        · have hpc := prod_comp (a := s) (b := arr1) (c := b) (d := arr1) ms (show arr1.tgt = arr1.src from rfl)
          rw [id_comp_self (1 : D.Ob), h1, h2] at hpc
          exact hpc)
      a
  have unit_prod (a : D.Arr) : arrM arr1 a = a :=
    arr_induction (P := fun x => arrM arr1 x = x)
      (fun f hf => by
        rw [← arr_unit, ← arr_prod fitsArr_one hf]
        exact data.arr_congr (.of_forall fun _ => one_mul _))
      (fun b s hs ms h1 h2 => by
        apply hs.2.cancel
        · rw [ms, src_prod]; exact (one_mul b.src).symm
        · exact ms
        · have hpc := prod_comp (a := arr1) (b := s) (c := arr1) (d := b) (show arr1.tgt = arr1.src from rfl) ms
          rw [id_comp_self (1 : D.Ob), h1, h2] at hpc
          exact hpc)
      a
  letI : Monoid D.Arr := {
    one := arr1
    mul := arrM
    mul_assoc := prod_assoc
    one_mul := unit_prod
    mul_one := prod_unit }
  let br (x y : D.Ob) : D.Arr := data.arr (fun i => (rep x i).swap (rep y i))
  have arr_br {X Y} (hx : Fits U X) (hy : Fits U Y) :
      data.arr (fun i => (X i).swap (Y i)) = br (data.ob X) (data.ob Y) :=
    (data.arr_congr (((rep_ob hx).and (rep_ob hy)).mono fun _ h => congrArg₂ Ob.swap h.1 h.2)).symm
  have br_on (x y : D.Ob) : Arr.On (br x y) (x * y) (y * x) := by
    obtain ⟨X, hx, rfl⟩ := data.ob_lift x
    obtain ⟨Y, hy, rfl⟩ := data.ob_lift y
    rw [← arr_br hx hy]
    change Arr.On _ (obM (data.ob X) (data.ob Y)) (obM (data.ob Y) (data.ob X))
    rw [← obM_eq hx hy, ← obM_eq hy hx]
    exact d_arr_on data (.of_forall fun _ => swap_on _ _)
  have br_br (x y : D.Ob) : Arr.comp (br x y) (br y x) = (y * x).id := by
    obtain ⟨X, hx, rfl⟩ := data.ob_lift x
    obtain ⟨Y, hy, rfl⟩ := data.ob_lift y
    rw [← arr_br hx hy, ← arr_br hy hx]
    change _ = (obM (data.ob Y) (data.ob X)).id
    rw [← obM_eq hy hx, ← data.arr_comp (fits_swap hx hy) (fits_swap hy hx),
        ← data.arr_id (fits_mul hy hx)]
    exact data.arr_congr (.of_forall fun _ => swap_swap _ _)
  have br_mul (x y z : D.Ob) : br (x * y) z = Arr.comp (br x z * y.id) (x.id * br y z) := by
    obtain ⟨X, hx, rfl⟩ := data.ob_lift x
    obtain ⟨Y, hy, rfl⟩ := data.ob_lift y
    obtain ⟨Z, hz, rfl⟩ := data.ob_lift z
    change br (obM (data.ob X) (data.ob Y)) (data.ob Z) =
      Arr.comp (arrM (br (data.ob X) (data.ob Z)) (data.ob Y).id)
        (arrM (data.ob X).id (br (data.ob Y) (data.ob Z)))
    rw [← obM_eq hx hy, ← arr_br (fits_mul hx hy) hz, ← arr_br hx hz, ← arr_br hy hz,
        ← data.arr_id hx, ← data.arr_id hy,
        ← arr_prod (fits_swap hx hz) (fits_id hy), ← arr_prod (fits_id hx) (fits_swap hy hz),
        ← data.arr_comp (fitsArr_mul (fits_swap hx hz) (fits_id hy))
          (fitsArr_mul (fits_id hx) (fits_swap hy hz))]
    exact data.arr_congr (.of_forall fun _ => swap_mul_left _ _ _)
  have br_nat (a b : D.Arr) :
      Arr.comp (br a.tgt b.tgt) (a * b) = Arr.comp (b * a) (br a.src b.src) := by
    have base {f g} (hf : FitsArr U f) (hg : FitsArr U g) :
        Arr.comp (br (data.arr f).tgt (data.arr g).tgt) (arrM (data.arr f) (data.arr g)) =
          Arr.comp (arrM (data.arr g) (data.arr f)) (br (data.arr f).src (data.arr g).src) := by
      rw [data.tgt_arr, data.tgt_arr, data.src_arr, data.src_arr,
          ← arr_br hf.tgt hg.tgt, ← arr_br hf.src hg.src,
          ← arr_prod hf hg, ← arr_prod hg hf,
          ← data.arr_comp (fits_swap hf.tgt hg.tgt) (fitsArr_mul hf hg),
          ← data.arr_comp (fitsArr_mul hg hf) (fits_swap hf.src hg.src)]
      exact data.arr_congr (.of_forall fun _ => swap_nat _ _)
    obtain ⟨s, f, ⟨hsf, hsi⟩, hf, ms, es⟩ := d_exists_fraction data a
    obtain ⟨t, g, ⟨htf, hti⟩, hg, mt, et⟩ := d_exists_fraction data b
    have hst := base hsf htf
    rw [ms, mt] at hst
    apply (iso_prod hsi hti).2.cancel
    · rw [tgt_prod, ms, mt, src_comp]; exact (src_prod a b).symm
    · rw [tgt_prod, ms, mt, src_comp, (br_on _ _).src]
    · change Arr.comp (Arr.comp (br a.tgt b.tgt) (arrM a b)) (arrM (data.arr s) (data.arr t)) =
        Arr.comp (Arr.comp (arrM b a) (br a.src b.src)) (arrM (data.arr s) (data.arr t))
      rw [comp_assoc, prod_comp (a := data.arr s) (b := data.arr t) (c := a) (d := b) ms mt,
          es, et, comp_assoc, hst,
          ← comp_assoc (arrM b a),
          prod_comp (a := data.arr t) (b := data.arr s) (c := b) (d := a) mt ms, es, et]
      have hbf := base hf hg
      have ht1 : (data.arr f).tgt = a.tgt := by rw [← es, tgt_comp]
      have ht2 : (data.arr g).tgt = b.tgt := by rw [← et, tgt_comp]
      have hs1 : (data.arr f).src = (data.arr s).src := by rw [← es, src_comp]
      have hs2 : (data.arr g).src = (data.arr t).src := by rw [← et, src_comp]
      rwa [ht1, ht2, hs1, hs2] at hbf
  let t : D.Tensor := {
    obMonoid := inferInstance
    arrMonoid := inferInstance
    braid := br
    src_mul := src_prod
    tgt_mul := tgt_prod
    id_one := rfl
    id_mul := prod_id
    comp_mul_comp := fun h k => (prod_comp h k).symm
    addMul := fun hp c => prod_add hp c
    braid_on := br_on
    braid_braid := br_br
    braid_nat := br_nat
    braid_mul := br_mul }
  letI : D.Tensor := t
  letI : D.Reg := d_reg data
  have epi_mul_D (a b : D.Arr) (ha : a.Epi) (hb : b.Epi) : (a * b).Epi := by
    have hlen : len (a * b) = (a * b).tgt.rk := by
      have aux : ∀ x y : D.Arr, len (x * y) = len x * len y := by
        intro x y
        obtain ⟨s, f, ⟨hsf, hsi⟩, hf, ms, es⟩ := d_exists_fraction data x
        obtain ⟨t', g, ⟨htf, hti⟩, hg, mt, et⟩ := d_exists_fraction data y
        have hst : (data.arr s * data.arr t').tgt = (x * y).src := by
          rw [src_mul, tgt_mul, ms, mt]
        have he : (data.arr s * data.arr t').Epi := (iso_prod hsi hti).2
        rw [← he.len_comp hst, ← hsi.2.len_comp ms, ← hti.2.len_comp mt,
            ← comp_mul_comp ms mt, es, et,
            show data.arr f * data.arr g = arrM (data.arr f) (data.arr g) from rfl, ← arr_prod hf hg]
        exact arr_prod_len hf hg
      rw [aux, epi_iff_len.mp ha, epi_iff_len.mp hb, tgt_mul, prod_rank]
    exact epi_iff_len.mpr hlen
  let op (x y : D.Ob) (u v : D.Cut) : D.Cut := (x.incl u * y.incl v).im
  have op_im {a b : D.Arr} {x y : D.Ob} (ha : a.tgt = x) (hb : b.tgt = y) :
      op x y a.im b.im = (a * b).im := by
    obtain ⟨u, tu, eu, au⟩ := Mono.exists_epi_over (mono_incl x a.im)
      (ha.trans (incl_on x a.im).tgt.symm) (im_incl (ha ▸ im_le_full a)).symm
    obtain ⟨v, tv, ev, bv⟩ := Mono.exists_epi_over (mono_incl y b.im)
      (hb.trans (incl_on y b.im).tgt.symm) (im_incl (hb ▸ im_le_full b)).symm
    dsimp only [op]
    conv => rhs; rw [← au, ← bv]
    rw [comp_mul_comp tu tv, (epi_mul_D u v eu ev).im_comp (by rw [tgt_mul, src_mul, tu, tv])]
  have ex_im {x : D.Ob} {u : D.Cut} (hu : u ≤ x.full) : ∃ a : D.Arr, a.tgt = x ∧ a.im = u :=
    ⟨x.incl u, (incl_on x u).tgt, im_incl hu⟩
  have op_bot_l (x y : D.Ob) (v : D.Cut) : op x y ⊥ v = ⊥ := by
    dsimp only [op]
    have h0 : x.incl ⊥ = (x.sub ⊥).zero x := by
      apply arr_ext (f := x.incl ⊥) (g := (x.sub ⊥).zero x) rfl (incl_on x ⊥).tgt
      intro w
      have := map_incl_apply_mem x ⊥ w
      exact mem_bot_iff.mp this.1
    rw [h0, zero_mul_arr, im_zero]
  have op_swap {x y : D.Ob} {u v : D.Cut} (hu : u ≤ x.full) (hv : v ≤ y.full) :
      (x.swap y).map (op x y u v) = op y x v u := by
    obtain ⟨a, ta, rfl⟩ := ex_im hu
    obtain ⟨b, tb, rfl⟩ := ex_im hv
    rw [op_im ta tb, ← im_comp, ← ta, ← tb, swap_nat,
        (epi_swap a.src b.src).im_comp (by rw [(swap_on _ _).tgt, src_mul])]
    exact (op_im rfl rfl).symm
  have op_le {x y : D.Ob} {u v : D.Cut} (hu : u ≤ x.full) (hv : v ≤ y.full) :
      op x y u v ≤ (x * y).full := by
    rw [← op_swap hv hu, ← (swap_on y x).tgt]; exact map_le_full _ _
  have op_sup_l {x y : D.Ob} {u v w : D.Cut} (hu : u ≤ x.full) (hv : v ≤ x.full) (hw : w ≤ y.full) :
      op x y (u ⊔ v) w = op x y u w ⊔ op x y v w := by
    obtain ⟨a, ta, rfl⟩ := ex_im hu
    obtain ⟨b, tb, rfl⟩ := ex_im hv
    obtain ⟨c, tc, rfl⟩ := ex_im hw
    have hcp : (a.copair b).im = a.im ⊔ b.im := im_copair (ta.trans tb.symm)
    rw [← hcp, op_im (show (a.copair b).tgt = x from ta) tc, op_im ta tc, op_im tb tc]
    apply le_antisymm
    · rintro z ⟨p, _, rfl⟩
      have e : a.copair b * c =
          Arr.comp (a * c) (a.src.fst b.src * c.src.id) +
            Arr.comp (b * c) (a.src.snd b.src * c.src.id) := by
        unfold Arr.copair
        rw [add_mul_arr (f := Arr.comp a (a.src.fst b.src)) (g := Arr.comp b (a.src.snd b.src))
              ⟨rfl, ta.trans tb.symm⟩]
        congr 1
        · conv => lhs; arg 2; rw [← comp_id (f := c) rfl]
          exact comp_mul_comp rfl rfl
        · conv => lhs; arg 2; rw [← comp_id (f := c) rfl]
          exact comp_mul_comp rfl rfl
      rw [arr_congr_apply e p,
          arr_add_apply (f := Arr.comp (a * c) (a.src.fst b.src * c.src.id))
            (g := Arr.comp (b * c) (a.src.snd b.src * c.src.id))
            ⟨rfl, by rw [tgt_comp, tgt_comp, tgt_mul, tgt_mul, ta, tb]⟩]
      exact mem_sup_iff.mpr
        ⟨_, mem_im.mpr ⟨(a.src.fst b.src * c.src.id) p,
            by have h0 := D.tgt_rule (a.src.fst b.src * c.src.id).good p
               rw [tgt_mul] at h0; rw [src_mul]; exact h0, rfl⟩,
         _, mem_im.mpr ⟨(a.src.snd b.src * c.src.id) p,
            by have h0 := D.tgt_rule (a.src.snd b.src * c.src.id).good p
               rw [tgt_mul] at h0; rw [src_mul]; exact h0, rfl⟩, rfl⟩
    · refine sup_le ?_ ?_
      · have h := congrArg (· * c) (copair_inl (f := a) (g := b) (ta.trans tb.symm))
        rintro z ⟨p, _, rfl⟩
        exact mem_im.mpr ⟨(a.src.inl b.src * c.src.id) p,
          by have h0 := D.tgt_rule (a.src.inl b.src * c.src.id).good p
             rw [tgt_mul] at h0; rw [src_mul]; exact h0, by
            have := arr_congr_apply h p
            have hc' : Arr.comp (a.copair b * c) (a.src.inl b.src * c.src.id) =
                Arr.comp (a.copair b) (a.src.inl b.src) * Arr.comp c c.src.id :=
              (comp_mul_comp (f := a.copair b) (g := a.src.inl b.src) (h := c) (k := c.src.id) rfl rfl).symm
            rw [comp_id rfl] at hc'
            exact (arr_congr_apply hc' p).trans this⟩
      · have h := congrArg (· * c) (copair_inr (f := a) (g := b) (ta.trans tb.symm))
        rintro z ⟨p, _, rfl⟩
        exact mem_im.mpr ⟨(a.src.inr b.src * c.src.id) p,
          by have h0 := D.tgt_rule (a.src.inr b.src * c.src.id).good p
             rw [tgt_mul] at h0; rw [src_mul]; exact h0, by
            have := arr_congr_apply h p
            have hc' : Arr.comp (a.copair b * c) (a.src.inr b.src * c.src.id) =
                Arr.comp (a.copair b) (a.src.inr b.src) * Arr.comp c c.src.id :=
              (comp_mul_comp (f := a.copair b) (g := a.src.inr b.src) (h := c) (k := c.src.id) rfl rfl).symm
            rw [comp_id rfl] at hc'
            exact (arr_congr_apply hc' p).trans this⟩
  have op_bot_r {x : D.Ob} {u : D.Cut} (hu : u ≤ x.full) (y : D.Ob) : op x y u ⊥ = ⊥ := by
    rw [← op_swap bot_le hu, op_bot_l, SheetAux.map_bot]
  have op_sup_r {x y : D.Ob} {u v w : D.Cut} (hu : u ≤ x.full) (hv : v ≤ y.full) (hw : w ≤ y.full) :
      op x y u (v ⊔ w) = op x y u v ⊔ op x y u w := by
    rw [← op_swap (sup_le hv hw) hu, op_sup_l hv hw hu, SheetAux.map_sup, op_swap hv hu, op_swap hw hu]
  let prod (u v : D.Cut) : D.Cut := cutExtend (fun x p => cutExtend (fun y q => op x y p q) v) u
  have ext_bot_l (v : D.Cut) (x : D.Ob) : cutExtend (fun y q => op x y ⊥ q) v = ⊥ :=
    le_antisymm (Finset.sup_le fun y _ => (op_bot_l x y _).le) bot_le
  have prod_le {u v w : D.Cut} :
      prod u v ≤ w ↔ ∀ x y, op x y (u ⊓ x.full) (v ⊓ y.full) ≤ w := by
    dsimp only [prod]
    rw [cutExtend_le _ (ext_bot_l v)]
    exact forall_congr' fun x => cutExtend_le _ (op_bot_r inf_le_right)
  have prod_single {x y : D.Ob} {u v : D.Cut} (hu : u ≤ x.full) (hv : v ≤ y.full) :
      prod u v = op x y u v := by
    dsimp only [prod]
    rw [cutExtend_single _ (ext_bot_l v) hu, cutExtend_single _ (op_bot_r hu) hv]
  have bot_prod (v : D.Cut) : prod ⊥ v = ⊥ := cutExtend_bot _ (ext_bot_l v)
  have prod_bot (u : D.Cut) : prod u ⊥ = ⊥ :=
    le_antisymm (prod_le.mpr fun x y => by rw [bot_inf_eq, op_bot_r inf_le_right]) bot_le
  have sup_prod (u v w : D.Cut) : prod (u ⊔ v) w = prod u w ⊔ prod v w := by
    apply eq_of_forall_ge_iff; intro z
    rw [sup_le_iff, prod_le, prod_le, prod_le, ← forall_and]
    refine forall_congr' fun x => ?_
    rw [← forall_and]
    refine forall_congr' fun y => ?_
    rw [cut_sup_inf_full_distrib, op_sup_l inf_le_right inf_le_right inf_le_right, sup_le_iff]
  have prod_sup (u v w : D.Cut) : prod u (v ⊔ w) = prod u v ⊔ prod u w := by
    apply eq_of_forall_ge_iff; intro z
    rw [sup_le_iff, prod_le, prod_le, prod_le, ← forall_and]
    refine forall_congr' fun x => ?_
    rw [← forall_and]
    refine forall_congr' fun y => ?_
    rw [cut_sup_inf_full_distrib, op_sup_r inf_le_right inf_le_right inf_le_right, sup_le_iff]
  have op_unit_r {x : D.Ob} {u : D.Cut} (hu : u ≤ x.full) : op x 1 u (1 : D.Ob).full = u := by
    obtain ⟨a, ta, rfl⟩ := ex_im hu
    rw [← im_id (1 : D.Ob)]
    exact (op_im (a := a) (b := (1 : D.Ob).id) ta rfl).trans (by rw [ob_id_one, mul_one])
  have op_unit_l {x : D.Ob} {u : D.Cut} (hu : u ≤ x.full) : op 1 x (1 : D.Ob).full u = u := by
    rw [← op_swap hu le_rfl, op_unit_r hu, swap_one_right, SheetAux.map_id, inf_eq_left.mpr hu]
  have op_assoc {x y z : D.Ob} {u v w : D.Cut} (hu : u ≤ x.full) (hv : v ≤ y.full) (hw : w ≤ z.full) :
      op (x * y) z (op x y u v) w = op x (y * z) u (op y z v w) := by
    obtain ⟨a, ta, rfl⟩ := ex_im hu
    obtain ⟨b, tb, rfl⟩ := ex_im hv
    obtain ⟨c, tc, rfl⟩ := ex_im hw
    rw [op_im ta tb, op_im tb tc, op_im (by rw [tgt_mul, ta, tb]) tc,
        op_im ta (by rw [tgt_mul, tb, tc]), mul_assoc]
  have op_map {a b : D.Arr} {u v : D.Cut} (hu : u ≤ a.src.full) (hv : v ≤ b.src.full) :
      (a * b).map (op a.src b.src u v) = op a.tgt b.tgt (a.map u) (b.map v) := by
    obtain ⟨p, tp, rfl⟩ := ex_im hu
    obtain ⟨q, tq, rfl⟩ := ex_im hv
    rw [op_im tp tq, ← im_comp, ← comp_mul_comp tp tq, ← im_comp, ← im_comp,
        op_im (by rw [tgt_comp]) (by rw [tgt_comp])]
  let rect : @Sheet.Rectangle D t := {
    cutMonoid := {
      mul := prod
      one := (1 : D.Ob).full
      mul_assoc := fun u v w => by
        refine cut_induction_sup (P := fun u => prod (prod u v) w = prod u (prod v w)) u (fun x u hu => ?_)
          (fun u1 u2 h1 h2 => by rw [sup_prod, sup_prod, sup_prod, h1, h2])
        refine cut_induction_sup (P := fun v => prod (prod u v) w = prod u (prod v w)) v (fun y v hv => ?_)
          (fun v1 v2 h1 h2 => by rw [prod_sup, sup_prod, sup_prod, prod_sup, h1, h2])
        refine cut_induction_sup (P := fun w => prod (prod u v) w = prod u (prod v w)) w (fun z w hw => ?_)
          (fun w1 w2 h1 h2 => by rw [prod_sup, prod_sup, prod_sup, h1, h2])
        rw [prod_single hu hv, prod_single hv hw, prod_single (op_le hu hv) hw,
            prod_single hu (op_le hv hw), op_assoc hu hv hw]
      one_mul := fun u => cut_induction_sup (P := fun u => prod (1 : D.Ob).full u = u) u
        (fun x u hu => by rw [prod_single le_rfl hu, op_unit_l hu])
        (fun u1 u2 h1 h2 => by rw [prod_sup, h1, h2])
      mul_one := fun u => cut_induction_sup (P := fun u => prod u (1 : D.Ob).full = u) u
        (fun x u hu => by rw [prod_single hu le_rfl, op_unit_r hu])
        (fun u1 u2 h1 h2 => by rw [sup_prod, h1, h2]) }
    full_one := rfl
    full_mul := fun x y => by
      change (x * y).full = prod x.full y.full
      rw [prod_single le_rfl le_rfl]
      have hxy : op x y x.full y.full = (x * y).full := by
        rw [← im_id x, ← im_id y, ← im_id (x * y), ob_id_mul]
        exact op_im (a := x.id) (b := y.id) rfl rfl
      exact hxy.symm
    bot_mul := bot_prod
    mul_bot := prod_bot
    sup_mul := sup_prod
    mul_sup := prod_sup
    map_mul := fun {a b u v} hu hv => by
      change (a * b).map (prod u v) = prod (a.map u) (b.map v)
      rw [prod_single hu hv, prod_single (map_le_full _ _) (map_le_full _ _), op_map hu hv]
    map_swap := fun {x y u v} hu hv => by
      change (x.swap y).map (prod u v) = prod v u
      rw [prod_single hu hv, prod_single hv hu, op_swap hu hv] }
  letI : @Sheet.Rectangle D t := rect
  have cut_prod {A B} (ha : FitsCut U A) (hb : FitsCut U B) :
      data.cut (fun i => A i * B i) = data.cut A * data.cut B :=
    fitsCut_induction_sup
      (p := fun A _ => data.cut (fun i => A i * B i) = data.cut A * data.cut B)
      (fun X A hx hA => fitsCut_induction_sup
        (p := fun B _ => data.cut (fun i => A i * B i) = data.cut A * data.cut B)
        (fun Y B hy hB => by
          have hAl : data.cut A ≤ (data.ob X).full := d_cut_le data hx hA
          have hBl : data.cut B ≤ (data.ob Y).full := d_cut_le data hy hB
          change data.cut (fun i => A i * B i) = prod (data.cut A) (data.cut B)
          rw [prod_single hAl hBl, ← d_im_arr_incl data hx hA, ← d_im_arr_incl data hy hB,
              op_im (d_arr_tgt data (.of_forall fun i => (incl_on _ _).tgt))
                    (d_arr_tgt data (.of_forall fun i => (incl_on _ _).tgt)),
              show data.arr (fun i => (X i).incl (A i)) * data.arr (fun i => (Y i).incl (B i)) =
                arrM _ _ from rfl,
              ← arr_prod (fits_incl hx) (fits_incl hy), ← d_cut_im data (fitsArr_mul (fits_incl hx) (fits_incl hy))]
          exact data.cut_congr ((hA.and hB).mono fun i h => by
            rw [Arr.im, src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl,
                ← Arr.im, ← Arr.im, im_incl h.1, im_incl h.2]))
        (fun B1 B2 h1 h2 ih1 ih2 => by
          have : (fun i => A i * (B1 i ⊔ B2 i)) = fun i => A i * B1 i ⊔ A i * B2 i :=
            funext fun _ => Rectangle.mul_sup _ _ _
          rw [this, data.cut_sup (fitsCut_mul (fits_cut hx hA) h1) (fitsCut_mul (fits_cut hx hA) h2),
              data.cut_sup h1 h2, ih1, ih2, Rectangle.mul_sup])
        hb)
      (fun A1 A2 h1 h2 ih1 ih2 => by
        have : (fun i => (A1 i ⊔ A2 i) * B i) = fun i => A1 i * B i ⊔ A2 i * B i :=
          funext fun _ => Rectangle.sup_mul _ _ _
        rw [this, data.cut_sup (fitsCut_mul h1 hb) (fitsCut_mul h2 hb),
            data.cut_sup h1 h2, ih1, ih2, Rectangle.sup_mul])
      ha
  have pl : @Sheet.ProductLength D t rect _ := {
    len_one := by
      change len (1 : D.Ob).full = 1
      rw [show (1 : D.Ob) = data.ob (fun _ => 1) from rfl]
      exact tendsto_nhds_unique (d_ob_rk data fits_one)
        (tendsto_const_nhds.congr fun _ => rank_one_sheet.symm)
    len_mul := fun {x y u v} hu hv => by
      obtain ⟨a, ta, rfl⟩ := ex_im hu
      obtain ⟨b, tb, rfl⟩ := ex_im hv
      have hmul : a.im * b.im = (a * b).im := (prod_single (ta ▸ im_le_full a) (tb ▸ im_le_full b)).trans (op_im ta tb)
      rw [hmul]
      obtain ⟨s, f, ⟨hsf, hsi⟩, hf, ms, es⟩ := d_exists_fraction data a
      obtain ⟨t', g, ⟨htf, hti⟩, hg, mt, et⟩ := d_exists_fraction data b
      have hst : (data.arr s * data.arr t').tgt = (a * b).src := by
        rw [src_mul, tgt_mul, ms, mt]
      have he : (data.arr s * data.arr t').Epi := (iso_prod hsi hti).2
      change len (a * b) = len a * len b
      rw [← he.len_comp hst, ← hsi.2.len_comp ms, ← hti.2.len_comp mt,
          ← comp_mul_comp ms mt, es, et,
          show data.arr f * data.arr g = arrM (data.arr f) (data.arr g) from rfl,
          ← arr_prod hf hg]
      exact arr_prod_len hf hg }
  exact ⟨t, rect, pl, rfl, fun _ _ hx hy => obM_eq hx hy, fun _ _ hf hg => arr_prod hf hg,
    fun _ _ hx hy => arr_br hx hy, fun _ _ ha hb => cut_prod ha hb⟩

end TensorInst

end Concrete

/-- Package a `UPTheory.exists_model` output into `RadcomC09C10.UPBundle` together
with `arr_swap` (and `ob_one`, `ob_mul`, `ob_plus`, `arr_mul`, `cut_mul`). -/
lemma exists_upBundle {ι : Type 1} [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
    [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] :
    ∃ (up : UPBundle U C),
      ∀ (X Y : ∀ i, (C i).Ob), Fits U X → Fits U Y →
        up.data.arr (fun i => (X i).swap (Y i)) = (up.data.ob X).swap (up.data.ob Y) := by
  obtain ⟨M⟩ := UPTheory.exists_model U C
  letI := M.length; letI := M.ranked; letI := M.honestMeets
  obtain ⟨t, r, _, ho1, hom, ham, hasw, hcm⟩ := d_tensor_and_rect M.data
  let ab := d_ab M.data
  let up : UPBundle U C := {
    D := M.D
    ab := ab
    tensor := t
    rect := r
    length := M.length
    ranked := M.ranked
    honestMeets := M.honestMeets
    data := M.data
    fits_zero := fits_zero
    fits_one := fits_one
    fits_mul := fits_mul
    fits_plus := fits_plus
    ob_one := ho1
    ob_mul := fun hx hy => hom _ _ hx hy
    ob_plus := fun hx hy => d_ob_plus M.data hx hy
    arr_mul := fun hf hg => ham _ _ hf hg
    cut_mul := fun ha hb => hcm _ _ ha hb }
  exact ⟨up, fun X Y hx hy => hasw X Y hx hy⟩

end Conjectures.Bsd.MegaSatPageCompactness.UPAux
