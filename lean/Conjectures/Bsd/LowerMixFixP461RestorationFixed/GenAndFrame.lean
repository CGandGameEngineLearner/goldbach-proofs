import Mathlib
import Conjectures.Bsd.LowerMixFixP461RestorationFixed.Steps
import Conjectures.Bsd.LowerMixFixP461RestorationFixed.SheetAux

/-!
Countability of `HMat.Allowed`, mixed-frame auxiliary arithmetic (`OK.add_aux`,
`OK.sub_aux`, `Fits.add_aux`, `restr_add_aux`, `energy_add_aux`), functorial push
of `PenExt.Ex` across `W.η`, and `GenCover` / `ex_exists_gen`.
-/

noncomputable section

namespace Conjectures.Bsd.LowerMixFixP461RestorationFixed.GenAndFrame

open Conjectures.Bsd.SeedC03 (Coh Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.LowerMixFixP461RestorationFixed.SheetAux
open scoped Quaternion

/-! ## 1. Countability of `HMat.Allowed` -/

lemma countable_qRatH : (qRatH : Set ℍ).Countable := by
  let f : ℚ × ℚ × ℚ × ℚ → ℍ := fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  refine (Set.countable_range f).mono fun x hx => ?_
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := mem_qRatH.mp hx
  exact ⟨(a, b, c, d), by ext <;> assumption⟩

lemma countable_color_coeff (c : Color) : (c.coeff : Set ℍ).Countable := by
  cases c with
  | E =>
    refine (Set.countable_range (fun q : ℚ => (q : ℍ))).mono fun x hx => ?_
    obtain ⟨q, hq⟩ := mem_qRat.mp hx
    exact ⟨q, hq⟩
  | M =>
    exact countable_qRatH.mono qRatI_le_qRatH

lemma countable_hmat_allowed : {A : HMat ℕ | A.Allowed}.Countable := by
  have hK : ∀ c : Color, Countable (c.coeff : Set ℍ) := fun c => (countable_color_coeff c).to_subtype
  let U : Finset ℕ → Finset ℕ → Set (HMat ℕ) :=
    fun s t => {A | A.Allowed ∧ ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s ∧ j ∈ t}
  have hU : ∀ s t : Finset ℕ, (U s t).Countable := fun s t => by
    let f : U s t → ∀ (i : s), t → (color i.1).coeff :=
      fun A i j => ⟨A.1 i.1 j.1, A.2.1.mem i.1 j.1⟩
    have hinj : Function.Injective f := fun A B e => by
      apply Subtype.ext; apply HMat.ext; apply QMat.ext
      intro i j
      by_cases hij : i ∈ s ∧ j ∈ t
      · exact congrArg Subtype.val (congrFun (congrFun e ⟨i, hij.1⟩) ⟨j, hij.2⟩)
      · have hzA : A.1 i j = 0 := not_ne_iff.mp fun hn => hij (A.2.2 hn)
        have hzB : B.1 i j = 0 := not_ne_iff.mp fun hn => hij (B.2.2 hn)
        exact hzA.trans hzB.symm
    have hcod : Countable (∀ (i : s), t → (color i.1).coeff) := by
      have := fun i : s => hK (color i.1)
      infer_instance
    exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
  refine (Set.countable_iUnion fun s => Set.countable_iUnion fun t => hU s t).mono ?_
  intro A hA
  obtain ⟨s, t, hst⟩ := A.mat.isFinite
  exact Set.mem_iUnion₂.mpr ⟨s, t, hA, hst⟩

/-! ## 2. Frame auxiliary arithmetic -/

lemma qmat_quad_eq_zero_of_on_disj {s t : Finset ℕ} {R : HMat ℕ} {x : QCol ℕ}
    (hR : R.On t) (hd : Disjoint s t) (hx : x.Rows s) : R.quad x = 0 := by
  have hzero : R.mat * x = 0 := by
    apply QMat.ext
    intro i j
    rw [QMat.mul_apply_of_cols hR.2]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ∉ s := Finset.disjoint_left.mp hd.symm hk
    rw [hx.eq_zero hk' j, mul_zero]
  change (x.adj * R.mat * x).tr = 0
  rw [QMat.mul_assoc, hzero, QMat.mul_zero]
  simp [QMat.tr]

lemma width_mono {S T : Finset ℕ} {A : HMat ℕ} (h : A.Width S) (hST : S ⊆ T) : A.Width T :=
  ⟨h.allowed, h.on.mono hST⟩

lemma frame_ok_add_aux {a : ℕ} {b : Mix.Frame a} {u R : HMat ℕ}
    (hu : b.OK u) (hR : R.Width b.aux) : b.OK (u + R) := by
  have hsub : b.aux ⊆ b.axes := Finset.subset_union_right
  refine ⟨hu.valid, Steps.width_add hu.width (width_mono hR hsub), ?_⟩
  intro x hx hne
  rw [HMat.add_quad, qmat_quad_eq_zero_of_on_disj hR.on hu.valid.disj hx, add_zero]
  exact hu.pd hx hne

lemma frame_ok_sub_aux {a : ℕ} {b : Mix.Frame a} {u R : HMat ℕ}
    (hu : b.OK u) (hR : R.Width b.aux) : b.OK (u - R) := by
  rw [sub_eq_add_neg]
  have hneg : (-R).Width b.aux := by
    refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, ?_, ?_⟩
    · intro hz; exact hR.allowed.color (fun e => hz (by change -R i j = 0; rw [e, neg_zero]))
    · change -R i j ∈ (color i).coeff; exact neg_mem (hR.allowed.mem i j)
    · intro i j hz; exact hR.on.1 (fun e => hz (by change -R i j = 0; rw [e, neg_zero]))
    · intro i j hz; exact hR.on.2 (fun e => hz (by change -R i j = 0; rw [e, neg_zero]))
  exact frame_ok_add_aux hu hneg

lemma frame_fits_add_aux {a : ℕ} {b : Mix.Frame a} {u d R : HMat ℕ}
    (hf : b.Fits u d) (hR : R.Width b.aux) : b.Fits (u + R) d :=
  ⟨frame_ok_add_aux hf.ok hR, by rw [add_sub_right_comm]; exact frame_ok_add_aux hf.sub hR, hf.onMark⟩

lemma frame_restr_add_aux {a : ℕ} {b : Mix.Frame a} {u R : HMat ℕ}
    (hu : b.Valid) (hR : R.On b.aux) : (u + R).restr b.mark = u.restr b.mark := by
  apply HMat.ext; apply QMat.ext
  intro i j
  have hi : i.1 ∉ b.aux := Finset.disjoint_left.mp hu.disj i.2
  have hRij : R i.1 j.1 = 0 := by
    by_contra hne
    exact hi (hR.1 hne)
  change (QMat.select (Subtype.val : b.mark → ℕ) * (u + R).mat * (QMat.select (Subtype.val : b.mark → ℕ)).adj) i j = (QMat.select (Subtype.val : b.mark → ℕ) * u.mat * (QMat.select (Subtype.val : b.mark → ℕ)).adj) i j
  have hsel : QMat.select (Subtype.val : b.mark → ℕ) * R.mat = 0 := by
    apply QMat.ext; intro r c
    rw [QMat.mul_apply_of_rows _ hR.1 r c]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : r.1 ≠ k := fun e => Finset.disjoint_left.mp hu.disj r.2 (e ▸ hk)
    simp [QMat.select_apply, hne]
  rw [HMat.mat_add, QMat.mul_add, hsel, add_zero]

lemma frame_energy_add_aux {a : ℕ} {b : Mix.Frame a} {u R : HMat ℕ}
    (hu : b.Valid) (hR : R.On b.aux) :
    b.energy (u + R) = b.energy u + hmatInner R b.gram := by
  have hsel : QMat.select (Subtype.val : b.mark → ℕ) * R.mat = 0 := by
    apply QMat.ext
    intro i j
    have hi : i.1 ∉ b.aux := Finset.disjoint_left.mp hu.disj i.2
    have hRij : R i.1 j = 0 := by
      by_contra hne
      exact hi (hR.1 hne)
    rw [QMat.mul_apply_of_rows _ hR.1 i j]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : i.1 ≠ k := fun e => Finset.disjoint_left.mp hu.disj i.2 (e ▸ hk)
    simp [QMat.select_apply, hne]
  have helim : hmatElimOn (u + R) b.mark = hmatElimOn u b.mark + R := by
    unfold hmatElimOn hmatSchur
    rw [frame_restr_add_aux hu hR, HMat.mat_add, QMat.mul_add, hsel, add_zero]
    abel
  unfold Mix.Frame.energy hmatInner
  rw [helim, HMat.mat_add, QMat.add_mul, QMat.tr_add]

/-! ## 3. Pushing `PenExt.Ex` across `W.η` -/

lemma eta_ob_plus {W : Coh} [W.Strict] (X Y : W.C.Ob) :
    W.η.ob (Ob.plus X Y) = Ob.plus (W.η.ob X) (W.η.ob Y) := by
  have h := congrArg Arr.src (Map.StrictAdd.fst (F := W.η) X Y (W.over.total.all X) (W.over.total.all Y))
  rw [eta_src_arr] at h
  exact h

lemma eta_arr_inl {W : Coh} [W.Strict] (X Y : W.C.Ob) :
    W.η.arr (X.inl Y) = (W.η.ob X).inl (W.η.ob Y) := by
  have hfst : W.η.arr (X.fst Y) = (W.η.ob X).fst (W.η.ob Y) :=
    Map.StrictAdd.fst (F := W.η) X Y (W.over.total.all X) (W.over.total.all Y)
  have hsnd : W.η.arr (X.snd Y) = (W.η.ob X).snd (W.η.ob Y) :=
    Map.StrictAdd.snd (F := W.η) X Y (W.over.total.all X) (W.over.total.all Y)
  have hf_comp : Arr.comp (X.fst Y) (X.inl Y) = X.id :=
    arr_ext rfl rfl fun x => by
      change W.C.fst X Y (W.C.inl X Y x) = W.C.pr X x
      have h := W.C.fst_pair X Y x 0
      rwa [map_zero, add_zero] at h
  have hs_comp : Arr.comp (X.snd Y) (X.inl Y) = X.zero Y :=
    arr_ext rfl rfl fun x => by
      change W.C.snd X Y (W.C.inl X Y x) = 0
      have h := W.C.snd_pair X Y x 0
      rw [map_zero, add_zero] at h
      rw [h, map_zero]
  apply arr_ext (eta_src_arr _) ((eta_tgt_arr _).trans (eta_ob_plus X Y))
  intro x
  have hp := W.G.pair_fst_snd (W.η.ob X) (W.η.ob Y) (W.η.arr (X.inl Y) x)
  have hm : W.η.arr (X.inl Y) x ∈ W.G.fiber (Ob.plus (W.η.ob X) (W.η.ob Y)) := by
    have h1 := apply_mem (W.η.arr (X.inl Y)) x
    rw [eta_tgt_arr, show (X.inl Y).tgt = Ob.plus X Y from rfl, eta_ob_plus] at h1
    exact h1
  have hpr : W.G.pr (W.G.plus (W.η.ob X) (W.η.ob Y)) (W.η.arr (X.inl Y) x) = W.η.arr (X.inl Y) x := W.G.pr_self _ hm
  rw [hpr] at hp
  have h1 : W.G.fst (W.η.ob X) (W.η.ob Y) (W.η.arr (X.inl Y) x) = W.G.pr (W.η.ob X) x := by
    change ((W.η.ob X).fst (W.η.ob Y)) (W.η.arr (X.inl Y) x) = (W.η.ob X).id x
    rw [← hfst, ← comp_apply, ← eta_arr_comp (by rfl), hf_comp, eta_arr_id]
  have h2 : W.G.snd (W.η.ob X) (W.η.ob Y) (W.η.arr (X.inl Y) x) = 0 := by
    change ((W.η.ob X).snd (W.η.ob Y)) (W.η.arr (X.inl Y) x) = 0
    rw [← hsnd, ← comp_apply, ← eta_arr_comp (by rfl), hs_comp, eta_arr_zero, apply_zero]
  rw [← hp, h1, h2, map_zero, add_zero]
  exact W.G.src_rule ((W.η.ob X).inl (W.η.ob Y)).good x

lemma eta_arr_inr {W : Coh} [W.Strict] (X Y : W.C.Ob) :
    W.η.arr (X.inr Y) = (W.η.ob X).inr (W.η.ob Y) := by
  have hfst : W.η.arr (X.fst Y) = (W.η.ob X).fst (W.η.ob Y) :=
    Map.StrictAdd.fst (F := W.η) X Y (W.over.total.all X) (W.over.total.all Y)
  have hsnd : W.η.arr (X.snd Y) = (W.η.ob X).snd (W.η.ob Y) :=
    Map.StrictAdd.snd (F := W.η) X Y (W.over.total.all X) (W.over.total.all Y)
  have hf_comp : Arr.comp (X.fst Y) (X.inr Y) = Y.zero X :=
    arr_ext rfl rfl fun y => by
      change W.C.fst X Y (W.C.inr X Y y) = 0
      have h := W.C.fst_pair X Y 0 y
      rw [map_zero, zero_add] at h
      rw [h, map_zero]
  have hs_comp : Arr.comp (X.snd Y) (X.inr Y) = Y.id :=
    arr_ext rfl rfl fun y => by
      change W.C.snd X Y (W.C.inr X Y y) = W.C.pr Y y
      have h := W.C.snd_pair X Y 0 y
      rwa [map_zero, zero_add] at h
  apply arr_ext (eta_src_arr _) ((eta_tgt_arr _).trans (eta_ob_plus X Y))
  intro y
  have hp := W.G.pair_fst_snd (W.η.ob X) (W.η.ob Y) (W.η.arr (X.inr Y) y)
  have hm : W.η.arr (X.inr Y) y ∈ W.G.fiber (Ob.plus (W.η.ob X) (W.η.ob Y)) := by
    have h1 := apply_mem (W.η.arr (X.inr Y)) y
    rw [eta_tgt_arr, show (X.inr Y).tgt = Ob.plus X Y from rfl, eta_ob_plus] at h1
    exact h1
  have hpr : W.G.pr (W.G.plus (W.η.ob X) (W.η.ob Y)) (W.η.arr (X.inr Y) y) = W.η.arr (X.inr Y) y := W.G.pr_self _ hm
  rw [hpr] at hp
  have h1 : W.G.fst (W.η.ob X) (W.η.ob Y) (W.η.arr (X.inr Y) y) = 0 := by
    change ((W.η.ob X).fst (W.η.ob Y)) (W.η.arr (X.inr Y) y) = 0
    rw [← hfst, ← comp_apply, ← eta_arr_comp (by rfl), hf_comp, eta_arr_zero, apply_zero]
  have h2 : W.G.snd (W.η.ob X) (W.η.ob Y) (W.η.arr (X.inr Y) y) = W.G.pr (W.η.ob Y) y := by
    change ((W.η.ob X).snd (W.η.ob Y)) (W.η.arr (X.inr Y) y) = (W.η.ob Y).id y
    rw [← hsnd, ← comp_apply, ← eta_arr_comp (by rfl), hs_comp, eta_arr_id]
  rw [← hp, h1, h2, map_zero, zero_add]
  exact W.G.src_rule ((W.η.ob X).inr (W.η.ob Y)).good y

lemma eta_arr_pair {W : Coh} [W.Strict] {f g : W.C.Arr} (h : f.src = g.src) :
    W.η.arr (f.pair g) = (W.η.arr f).pair (W.η.arr g) := by
  unfold Arr.pair
  have hpar : (Arr.comp (f.tgt.inl g.tgt) f).Par (Arr.comp (f.tgt.inr g.tgt) g) :=
    ⟨by rw [src_comp, src_comp, h], rfl⟩
  rw [eta_arr_add hpar, eta_arr_comp rfl, eta_arr_comp rfl,
      eta_arr_inl, eta_arr_inr, eta_tgt_arr, eta_tgt_arr]

lemma eta_arr_copair {W : Coh} [W.Strict] {f g : W.C.Arr} (h : f.tgt = g.tgt) :
    W.η.arr (f.copair g) = (W.η.arr f).copair (W.η.arr g) := by
  unfold Arr.copair
  have hfst := Map.StrictAdd.fst (F := W.η) f.src g.src (W.over.total.all f.src) (W.over.total.all g.src)
  have hsnd := Map.StrictAdd.snd (F := W.η) f.src g.src (W.over.total.all f.src) (W.over.total.all g.src)
  have hpar : (Arr.comp f (f.src.fst g.src)).Par (Arr.comp g (f.src.snd g.src)) :=
    ⟨rfl, by rw [tgt_comp, tgt_comp, h]⟩
  rw [eta_arr_add hpar, eta_arr_comp rfl, eta_arr_comp rfl,
      hfst, hsnd, eta_src_arr, eta_src_arr]

lemma push_ex_eta {T : Tower} {W : Coh} [W.Strict] {F : Pen T W.C} (hF : PenExt.Ex F) :
    PenExt.Ex (F.push W.η) where
  width := hF.width
  upper := hF.upper
  lower := hF.lower
  map_one hu := by
    change W.η.arr (F.map _ _ 1) = (W.η.ob (F.obj _)).id
    rw [hF.map_one hu, eta_arr_id]
  map_add {u v s t} hu hv hs ht := by
    change W.η.arr (F.map u v (s + t)) = W.η.arr (F.map u v s) + W.η.arr (F.map u v t)
    rw [hF.map_add hu hv hs ht]
    exact eta_arr_add ⟨by rw [F.src_map, F.src_map], by rw [F.tgt_map, F.tgt_map]⟩
  map_comp {u v w s t} hu hv hw hs ht := by
    change Arr.comp (W.η.arr (F.map v w t)) (W.η.arr (F.map u v s)) = W.η.arr (F.map u w (t * s))
    rw [← eta_arr_comp (by rw [F.tgt_map, F.src_map]), hF.map_comp hu hv hw hs ht]
  lexAt {u d s t} hu hon hs hp := by
    have hlex := hF.lexAt hu hon hs hp
    have hcol : (F.push W.η).col u d s t = W.η.arr (F.col u d s t) :=
      (eta_arr_pair (by rw [F.src_map, F.src_map])).symm
    have hrow : (F.push W.η).row u d s t = W.η.arr (F.row u d s t) := by
      unfold Pen.row
      change (-(W.η.arr (F.map (u + d) (u + d + d) t))).copair (W.η.arr (F.map (u + d) (u + d + d) s)) = _
      rw [← eta_arr_neg]
      exact (eta_arr_copair (by rw [tgt_neg, F.tgt_map, F.tgt_map])).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hcol, Arr.Mono, ← eta_cut_ker, hlex.mono]
      exact W.over.pp.bot
    · rw [hcol, hrow, eta_tgt_arr, eta_src_arr, hlex.exact.mid]
    · rw [hcol, hrow, ← eta_cut_im, ← eta_cut_ker, hlex.exact.eq]
  epi {u d s t} hu hon hs hp := by
    have hepi := hF.epi hu hon hs hp
    have hrow : (F.push W.η).row u d s t = W.η.arr (F.row u d s t) := by
      unfold Pen.row
      change (-(W.η.arr (F.map (u + d) (u + d + d) t))).copair (W.η.arr (F.map (u + d) (u + d + d) s)) = _
      rw [← eta_arr_neg]
      exact (eta_arr_copair (by rw [tgt_neg, F.tgt_map, F.tgt_map])).symm
    rw [hrow, Arr.Epi, ← eta_cut_im, hepi, eta_tgt_arr]
    exact W.over.pp.full _ (W.over.total.all _)

/-! ## 4. `GenCover` and `ex_exists_gen` -/

structure GenCover (T : Tower) (S : Finset ℕ) (q : ℚ) (d : HMat ℕ)
    {ι : Type} [Fintype ι] (c : ι → T.A) : Prop where
  pos : 0 < q
  width : d.Width S
  nonneg : 0 ≤ d
  mem (i) : c i ∈ T.H d
  surj {C : Sheet} {F : Pen T C} {u v : HMat ℕ} :
    PenExt.Ex F → S ⊆ F.supp →
    u - (q : ℝ) • HMat.diagId S ∈ F.dom → v - u = d →
    ∀ y ∈ (F.obj v).full, ∃ x : ι → C.El, (∀ i, x i ∈ (F.obj u).full) ∧
      ∑ i, F.map u v (c i) (x i) = y

lemma row_epi_iff {T : Tower} {C : Sheet} {F : Pen T C} {u d : HMat ℕ} {s t : T.A} :
    (F.row u d s t).Epi ↔ ∀ y ∈ (F.obj (u + d + d)).full,
      ∃ z ∈ (F.obj (u + d)).full, ∃ z' ∈ (F.obj (u + d)).full,
        F.map (u + d) (u + d + d) s z + F.map (u + d) (u + d + d) t z' = y := by
  rw [epi_iff, Pen.row, tgt_copair, tgt_neg, F.tgt_map]
  constructor
  · intro h y hy
    obtain ⟨w, _, rfl⟩ := h y hy
    rw [copair_apply (by rw [tgt_neg, F.tgt_map, F.tgt_map]), SheetAux.neg_apply,
        src_neg, F.src_map, F.src_map]
    refine ⟨C.snd (F.obj (u + d)) (F.obj (u + d)) w,
            C.tgt_rule (C.snd_rule (F.obj (u + d)) (F.obj (u + d))) w,
            -C.fst (F.obj (u + d)) (F.obj (u + d)) w,
            cut_neg_mem _ (C.tgt_rule (C.fst_rule (F.obj (u + d)) (F.obj (u + d))) w), ?_⟩
    rw [map_neg, add_comm]
  · intro h y hy
    obtain ⟨z, hz, z', hz', rfl⟩ := h y hy
    refine ⟨C.inl (F.obj (u + d)) (F.obj (u + d)) (-z') +
            C.inr (F.obj (u + d)) (F.obj (u + d)) z,
            by
              rw [src_copair, src_neg, F.src_map, F.src_map]
              exact (C.fiber (C.plus (F.obj (u + d)) (F.obj (u + d)))).add_mem
                (C.tgt_rule (C.inl_rule _ _) _) (C.tgt_rule (C.inr_rule _ _) _),
            ?_⟩
    rw [copair_apply (by rw [tgt_neg, F.tgt_map, F.tgt_map]), SheetAux.neg_apply,
        src_neg, F.src_map, F.src_map, C.fst_pair, C.snd_pair,
        pr_self (cut_neg_mem _ hz'), pr_self hz,
        map_neg, neg_neg, add_comm]

lemma width_zero (S : Finset ℕ) : (0 : HMat ℕ).Width S :=
  ⟨⟨fun _ _ hz => (hz rfl).elim, fun _ _ => zero_mem _⟩,
   ⟨fun _ _ hz => (hz rfl).elim, fun _ _ hz => (hz rfl).elim⟩⟩

lemma genCover_one (T : Tower) [T.BasicLaws] (S : Finset ℕ) {q : ℚ} (hq : 0 < q) :
    GenCover T S q 0 (fun _ : Unit => 1) where
  pos := hq
  width := width_zero S
  nonneg := le_rfl
  mem _ := by rw [T.H_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  surj := by
    intro C F u v hf hS hl e y hy
    obtain rfl := (sub_eq_zero.mp e).symm
    have hu : u ∈ F.dom := by
      have hsub : u - (q : ℝ) • HMat.diagId S ≤ u :=
        sub_le_self u (by
          rw [HMat.nonneg_iff]
          intro x
          rw [HMat.smul_quad]
          exact mul_nonneg (by exact_mod_cast hq.le) (HMat.quad_nonneg (Steps.diagId_nonneg S) x))
      have hw : u.Width F.supp := by
        have h1 := hf.width hl
        have hdiag : ((q : ℝ) • HMat.diagId S).Width F.supp :=
          width_mono (Steps.width_rat_smul (Steps.width_diagId S) q) hS
        have heq : u = (u - (q : ℝ) • HMat.diagId S) + (q : ℝ) • HMat.diagId S := by abel
        rw [heq]
        exact Steps.width_add h1 hdiag
      exact hf.upper hl hw hsub
    refine ⟨fun _ => y, fun _ => hy, ?_⟩
    rw [Fintype.sum_unique, hf.map_one hu, apply_id hy]

lemma genCover_step {T : Tower} [T.BasicLaws] {S : Finset ℕ} {q : ℚ} {d a : HMat ℕ}
    {ι : Type} [Fintype ι] {c : ι → T.A} {s t : T.A}
    (hc : GenCover T S q d c) (ha : a.On S) (hs : a.Step) (hle : a ≤ q • HMat.diagId S)
    (hp : T.Pencil a s t) :
    GenCover T S q (d + a) (Sum.elim (fun i => s * c i) (fun i => t * c i)) where
  pos := hc.pos
  width := Steps.width_add hc.width ⟨Steps.step_allowed hs, ha⟩
  nonneg := add_nonneg hc.nonneg (Steps.step_nonneg hs)
  mem := by
    rintro (i | i)
    · rw [add_comm]; exact T.mul_mem hp.left (hc.mem i)
    · rw [add_comm]; exact T.mul_mem hp.right (hc.mem i)
  surj := by
    intro C F u v hf hS hl e y hy
    have ev : v = u + d + a := by rw [sub_eq_iff_eq_add.mp e]; abel
    subst v
    have hdiag_w : ((q : ℝ) • HMat.diagId S).Width F.supp :=
      width_mono (Steps.width_rat_smul (Steps.width_diagId S) q) hS
    have hu : u ∈ F.dom := by
      have hsub : u - (q : ℝ) • HMat.diagId S ≤ u :=
        sub_le_self u (by
          rw [HMat.nonneg_iff]
          intro x; rw [HMat.smul_quad]
          exact mul_nonneg (by exact_mod_cast hc.pos.le) (HMat.quad_nonneg (Steps.diagId_nonneg S) x))
      have heq : u = (u - (q : ℝ) • HMat.diagId S) + (q : ℝ) • HMat.diagId S := by abel
      exact hf.upper hl (heq ▸ Steps.width_add (hf.width hl) hdiag_w) hsub
    have hm : u + d ∈ F.dom :=
      hf.upper hu (Steps.width_add (hf.width hu) (width_mono hc.width hS)) (le_add_of_nonneg_right hc.nonneg)
    have hon : a.On F.supp := ha.mono hS
    have hv : u + d + a ∈ F.dom :=
      hf.upper hm (Steps.width_add (hf.width hm) ⟨Steps.step_allowed hs, hon⟩)
        (le_add_of_nonneg_right (Steps.step_nonneg hs))
    have hw : u + d - a ∈ F.dom := by
      have hsub : u - (q : ℝ) • HMat.diagId S ≤ u + d - a := by
        have hle' : a ≤ (q : ℝ) • HMat.diagId S := hle
        exact sub_le_sub (le_add_of_nonneg_right hc.nonneg) hle'
      exact hf.upper hl (Steps.width_sub (hf.width hm) ⟨Steps.step_allowed hs, hon⟩) hsub
    have hrow := row_epi_iff.mp (hf.epi hw hon hs hp)
    have hsubadd : u + d - a + a = u + d := sub_add_cancel (u + d) a
    rw [hsubadd] at hrow
    obtain ⟨z, hz, z', hz', rfl⟩ := hrow y hy
    obtain ⟨x, hx, rfl⟩ := hc.surj hf hS hl (add_sub_cancel_left u d) z hz
    obtain ⟨x', hx', rfl⟩ := hc.surj hf hS hl (add_sub_cancel_left u d) z' hz'
    refine ⟨Sum.elim x x', ?_, ?_⟩
    · rintro (i | i)
      · exact hx i
      · exact hx' i
    · have hm' : ∀ i, c i ∈ T.H (u + d - u) := fun i => by simpa using hc.mem i
      have hs' : s ∈ T.H (u + d + a - (u + d)) := by simpa using hp.left
      have ht' : t ∈ T.H (u + d + a - (u + d)) := by simpa using hp.right
      rw [Fintype.sum_sum_type, map_sum, map_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ =>
          (arr_congr_apply (hf.map_comp hu hm hv (hm' i) hs') (x i)).symm)
        (Finset.sum_congr rfl fun i _ =>
          (arr_congr_apply (hf.map_comp hu hm hv (hm' i) ht') (x' i)).symm)

lemma exists_genCover (T : Tower) [T.Laws] {S : Finset ℕ} {q : ℚ} {d : HMat ℕ}
    (hq : 0 < q) (hd : d.Width S) (hn : 0 ≤ d) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → T.A), GenCover T S q d c := by
  have hzero : (0 : HMat ℕ).Width S := width_zero S
  refine Steps.penSteps.walk (P := fun d => ∃ (ι : Type) (_ : Fintype ι) (c : ι → T.A),
    GenCover T S q d c) hzero hd hn hq ⟨Unit, inferInstance, fun _ => 1, genCover_one T S hq⟩ ?_
  rintro u a _ hon hs hle _ _ ⟨ι, hi, c, hc⟩
  obtain ⟨s, t, hp⟩ := T.exists_pencil hs
  exact ⟨ι ⊕ ι, inferInstance, _, @genCover_step T _ S q u a ι hi c s t hc hon hs hle hp⟩

lemma ex_exists_gen {T : Tower} [T.Laws] {C : Sheet} {F : Pen T C} {u v : HMat ℕ}
    (hf : PenExt.Ex F) (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → T.A),
      (∀ i, c i ∈ T.H (v - u)) ∧ ∀ y ∈ (F.obj v).full,
        ∃ x : ι → C.El, (∀ i, x i ∈ (F.obj u).full) ∧ ∑ i, F.map u v (c i) (x i) = y := by
  obtain ⟨q, hq, hl⟩ := hf.lower hu
  obtain ⟨ι, hi, c, hc⟩ := exists_genCover T hq (Steps.width_sub (hf.width hv) (hf.width hu))
    (sub_nonneg.mpr hle)
  exact ⟨ι, hi, c, hc.mem, hc.surj hf (Finset.Subset.refl _) hl rfl⟩

end Conjectures.Bsd.LowerMixFixP461RestorationFixed.GenAndFrame
