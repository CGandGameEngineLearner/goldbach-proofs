import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Self-contained compatibility helpers over `ClosureExportRadcomC06Faithful`
(avoiding `ClosureExportRadcomC04Exact`/`C04Exact2`/`C10C13e`/`C10C13g` due to
`Arr.src_into` collision with `CatDiagramOps`).
-/

noncomputable section

namespace Conjectures.Bsd.C04RTheoryCompat

open Filter
open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box SlotV Band)

/-! ## Sheet.Map helpers (no collision with `C04Exact`/`C04Exact2`) -/

theorem cut_bot {C D : Sheet} (F : C.Map D) [F.PP] : F.cut ⊥ = ⊥ :=
  (inferInstance : F.PP).bot

theorem cut_sup {C D : Sheet} (F : C.Map D) [F.PP] (U V : C.Cut) :
    F.cut (U ⊔ V) = F.cut U ⊔ F.cut V :=
  (inferInstance : F.PP).sup U V

theorem cut_inf {C D : Sheet} (F : C.Map D) [F.PP] {X : C.Ob} (hX : F.Dom X) {U V : C.Cut}
    (hU : U ≤ X.full) (hV : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  (inferInstance : F.PP).inf U V hX hU hV

theorem cut_full {C D : Sheet} (F : C.Map D) [F.PP] {X : C.Ob} (hX : F.Dom X) :
    F.cut X.full = (F.ob X).full :=
  (inferInstance : F.PP).full X hX

theorem cut_map {C D : Sheet} (F : C.Map D) [F.PP] (f : C.Arr) (U : C.Cut)
    (hs : F.Dom f.src) (ht : F.Dom f.tgt) (hU : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  (inferInstance : F.PP).map f U hs ht hU

theorem cut_comap {C D : Sheet} (F : C.Map D) [F.PP] (f : C.Arr) (U : C.Cut)
    (hs : F.Dom f.src) (ht : F.Dom f.tgt) (hU : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  (inferInstance : F.PP).comap f U hs ht hU

theorem arr_on {C D : Sheet} (F : C.Map D) (f : C.Arr) :
    Arr.On (F.arr f) (F.ob f.src) (F.ob f.tgt) :=
  ⟨F.src_arr f, F.tgt_arr f⟩

theorem cut_le_full {C D : Sheet} (F : C.Map D) [F.PP] {X : C.Ob} (hX : F.Dom X)
    {U : C.Cut} (hU : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full := by
  have hin := cut_inf F hX hU le_rfl
  rw [inf_eq_left.mpr hU, cut_full F hX] at hin
  exact hin.le.trans inf_le_right

/-! ## `comp_into` and `outOf_comp` (replacing `C10C13g`) -/

private theorem pick_spec_aux {C : Sheet} {X Y : C.Ob} {P : C.Arr → Prop}
    (h : ∃ f, f.On X Y ∧ P f ∧ ∀ g, g.On X Y → P g → g = f) :
    P (Arr.pick X Y P) := by
  unfold Arr.pick
  rw [dite_eq_left h]
  exact h.choose_spec.2.1

private theorem zip_eq_iff_aux {C : Sheet} {X Y : C.Ob} {x x' y y' : C.El}
    (hx : x ∈ X.full) (hy : y ∈ Y.full) (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip Y x y = X.zip Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro e
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (X.fst Y) e
      rw [Ob.fst_zip, Ob.fst_zip, Ob.id_apply hx, Ob.id_apply hx'] at h1; exact h1
    · have h2 := congrArg (X.snd Y) e
      rw [Ob.snd_zip, Ob.snd_zip, Ob.id_apply hy, Ob.id_apply hy'] at h2; exact h2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem exists_arr_aux {C : Sheet} (X Y : C.Ob) (U : C.Cut)
    (hu : U ≤ (X.plus Y).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f : C.Arr, f.On X Y ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [Ob.zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem Y.full) (by rw [Ob.zip_zero_zero]; exact Cut.zero_mem U)
    map_add' := fun x x' => uniq (Cut.add_mem Y.full (mem x) (mem x')) (by
      rw [Ob.zip_add]; exact Cut.add_mem U (zipval x) (zipval x'))
  }
  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro a
      exact uniq (mem a) (by
        change X.zip Y (X.id a) (val a) ∈ U
        rw [Ob.zip_id_left]; exact zipval a)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ a ∈ X.full, X.zip Y a (val a) = z) ↔ z ∈ U
        constructor
        · rintro ⟨a, -, rfl⟩; exact zipval a
        · intro hz
          have hz' := hu hz
          refine ⟨X.fst Y z, Ob.fst_mem z, ?_⟩
          have hunz : X.zip Y (X.fst Y z) (X.snd Y z) = z := Ob.unzip z hz'
          rw [uniq (Ob.snd_mem z) (hunz.symm ▸ hz), hunz]
      rw [e]; exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : f.On X Y := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext fun z => ?_⟩
  constructor
  · intro hz
    have hzf : z ∈ (X.plus Y).full := hf.graph_le_full hz
    have hunz : X.zip Y (X.fst Y z) (X.snd Y z) = z := Ob.unzip z hzf
    have heq := (hf.zip_mem_graph (x := X.fst Y z) (y := X.snd Y z) (Ob.snd_mem z)).mp
      (hunz.symm ▸ hz)
    rw [← hunz, ← heq]; exact zipval _
  · intro hz
    have hzf : z ∈ (X.plus Y).full := hu hz
    have hunz : X.zip Y (X.fst Y z) (X.snd Y z) = z := Ob.unzip z hzf
    rw [← hunz, hf.zip_mem_graph (Ob.snd_mem z)]
    exact uniq (Ob.snd_mem z) (hunz.symm ▸ hz)

theorem comp_into {C : Sheet} {f i : C.Arr} (hi : i.Mono)
    (ht : f.tgt = i.tgt) (hle : f.im ≤ i.im) :
    Arr.comp i (f.into i) = f := by
  unfold Arr.into
  apply pick_spec_aux (P := fun g => Arr.comp i g = f)
  let R : C.Cut := (f.copair (-i)).ker
  have mem {x y : C.El} : f.src.zip i.src x y ∈ R ↔ f x = i y := by
    have hmem : f.src.zip i.src x y ∈ (f.copair (-i)).src.full := by
      change f.src.zip i.src x y ∈ (f.src.plus (-i).src).full
      rw [Arr.src_neg]
      exact Ob.zip_mem (X := f.src) (Y := i.src) x y
    rw [show R = (f.copair (-i)).ker from rfl, Arr.mem_ker, and_iff_right hmem]
    have hc : (f.copair (-i)) (f.src.zip i.src x y) = f x - i y := by
      have hneg : (-i).src = i.src := Arr.src_neg i
      unfold Arr.copair
      rw [Arr.add_apply (f := Arr.comp f (f.src.fst (-i).src))
        (g := Arr.comp (-i) (f.src.snd (-i).src)) ⟨rfl, ht⟩]
      rw [Arr.comp_apply f (f.src.fst (-i).src) (f.src.zip i.src x y),
        Arr.comp_apply (-i) (f.src.snd (-i).src) (f.src.zip i.src x y)]
      rw [hneg, Ob.fst_zip, Ob.snd_zip, Arr.neg_apply,
        Arr.apply_id (f := f) rfl x, Arr.apply_id (f := i) rfl y, sub_eq_add_neg]
    rw [hc, sub_eq_zero]
  have total (x : C.El) (_ : x ∈ f.src.full) :
      ∃! y, y ∈ i.src.full ∧ f.src.zip i.src x y ∈ R := by
    obtain ⟨y, hy, e⟩ := Arr.mem_im.mp (hle (Arr.apply_mem_im f x))
    exact ⟨y, ⟨hy, mem.mpr e.symm⟩,
      fun _ hy' => hi.inj hy'.1 hy ((mem.mp hy'.2).symm.trans e.symm)⟩
  obtain ⟨g, hg, he⟩ := exists_arr_aux f.src i.src R
    (by
      show (f.copair (-i)).ker ≤ (f.src.plus i.src).full
      have hs : (f.copair (-i)).src = f.src.plus i.src := by
        change f.src.plus (-i).src = f.src.plus i.src
        rw [Arr.src_neg]
      rw [← hs]
      exact Arr.ker_le_full (f.copair (-i))) total
  have eq : Arr.comp i g = f := by
    refine Arr.ext hg.src ht.symm (fun x => ?_)
    exact (mem.mp (he ▸ (hg.zip_mem_graph (x := x) (y := g x)
      (hg.tgt ▸ g.apply_mem x)).mpr rfl)).symm
  exact ⟨g, hg, eq, fun _ hg' heq => hi.cancel hg'.tgt hg.tgt (heq.trans eq.symm)⟩

theorem outOf_comp {C : Sheet} {f p : C.Arr} (hp : p.Epi)
    (hs : f.src = p.src) (hle : p.ker ≤ f.ker) :
    Arr.comp (f.outOf p) p = f := by
  unfold Arr.outOf
  apply pick_spec_aux (P := fun g => Arr.comp g p = f)
  let R : C.Cut := (p.pair f).im
  have mem (x : C.El) : p.tgt.zip f.tgt (p x) (f x) ∈ R := by
    show p.tgt.zip f.tgt (p x) (f x) ∈ (p.pair f).im
    rw [← Arr.pair_apply (f := p) (g := f) hs.symm x]
    exact Arr.apply_mem_im (p.pair f) x
  have total (y : C.El) (hy : y ∈ p.tgt.full) :
      ∃! z, z ∈ f.tgt.full ∧ p.tgt.zip f.tgt y z ∈ R := by
    obtain ⟨x, hx, rfl⟩ := hp.surj hy
    refine ⟨f x, ⟨f.apply_mem x, mem x⟩, ?_⟩
    rintro z ⟨hz, hz'⟩
    obtain ⟨x', hx', eq⟩ := Arr.mem_im.mp hz'
    rw [Arr.pair_apply (f := p) (g := f) hs.symm x',
      zip_eq_iff_aux (p.apply_mem x') (f.apply_mem x') hy hz] at eq
    have hk : x' - x ∈ p.ker := Arr.mem_ker.mpr
      ⟨Cut.sub_mem p.src.full hx' hx, by rw [map_sub, eq.1, sub_self]⟩
    simpa only [map_sub, eq.2, sub_eq_zero] using (Arr.mem_ker.mp (hle hk)).2
  obtain ⟨g, hg, he⟩ := exists_arr_aux p.tgt f.tgt R
    (by
      show (p.pair f).im ≤ (p.tgt.plus f.tgt).full
      rw [show p.tgt.plus f.tgt = (p.pair f).tgt by rw [Arr.tgt_pair]]
      exact Arr.im_le_full (p.pair f)) total
  have eq : Arr.comp g p = f := by
    refine Arr.ext hs.symm hg.tgt (fun x => ?_)
    exact (hg.zip_mem_graph (f.apply_mem x)).mp (he.symm ▸ mem x)
  exact ⟨g, hg, eq, fun _ hg' heq => hp.cancel hg'.src.symm hg.src.symm (heq.trans eq.symm)⟩

/-! ## Minimal `ClosureP02DomChargeSpecAux` helpers (self-contained) -/

theorem mem_map {C : Sheet} {f : C.Arr} {U : C.Cut} {x : C.El} :
    x ∈ f.map U ↔ ∃ y, y ∈ U ∧ f.run y = x := by
  change x ∈ AddSubgroup.map f.run U.sg ↔ _
  rw [AddSubgroup.mem_map]
  rfl

theorem mem_comap {C : Sheet} {f : C.Arr} {U : C.Cut} {x : C.El} :
    x ∈ f.comap U ↔ x ∈ f.src.full ∧ f.run x ∈ U := by
  change x ∈ C.fiber f.src ⊓ AddSubgroup.comap f.run U.sg ↔ _
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_comap]
  rfl

theorem mem_bot {C : Sheet} {x : C.El} : x ∈ (⊥ : C.Cut) ↔ x = 0 := by
  change x ∈ (⊥ : AddSubgroup C.El) ↔ _
  exact AddSubgroup.mem_bot

theorem mem_ker {C : Sheet} {f : C.Arr} {x : C.El} :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f.run x = 0 := by
  unfold Sheet.Arr.ker
  rw [mem_comap, mem_bot]

theorem map_le {C : Sheet} (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_map.mp hx
  exact C.tgt_rule f.good y

theorem comap_le {C : Sheet} (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => (mem_comap.mp hx).1

theorem ker_le {C : Sheet} (f : C.Arr) : f.ker ≤ f.src.full := comap_le f ⊥

theorem ker_le_comap {C : Sheet} (f : C.Arr) (Z : C.Cut) : f.ker ≤ f.comap Z := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_ker.mp hx
  exact mem_comap.mpr ⟨h1, by rw [h2]; exact Z.sg.zero_mem⟩

theorem map_bot {C : Sheet} (f : C.Arr) : f.map ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
  exact mem_bot.mpr (by rw [mem_bot.mp hy, map_zero])

theorem map_comap_of_le_im {C : Sheet} (f : C.Arr) (Z : C.Cut) (h : Z ≤ f.im) :
    f.map (f.comap Z) = Z := by
  apply le_antisymm
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    exact (mem_comap.mp hy).2
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp (h hz)
    exact mem_map.mpr ⟨y, mem_comap.mpr ⟨hy, hz⟩, rfl⟩

theorem id_im {C : Sheet} (X : C.Ob) : X.id.im = X.full := by
  apply le_antisymm (map_le X.id X.id.src.full)
  intro x hx
  exact mem_map.mpr ⟨x, hx, C.pr_self X hx⟩

theorem id_ker {C : Sheet} (X : C.Ob) : X.id.ker = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨h1, h2⟩ := mem_ker.mp hx
  exact mem_bot.mpr ((C.pr_self X h1).symm.trans h2)

theorem cut_mono {C D : Sheet} (F : C.Map D) [F.PP] {U V : C.Cut} (h : U ≤ V) :
    F.cut U ≤ F.cut V := by
  have h1 := Sheet.Map.PP.sup (F := F) U V
  rw [sup_eq_right.mpr h] at h1
  exact sup_eq_right.mp h1.symm

theorem cut_ker {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) :
    F.cut f.ker = (F.arr f).ker := by
  have h := Sheet.Map.PP.comap (F := F) f ⊥ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) bot_le
  exact h.trans (congrArg (F.arr f).comap (cut_bot F))

theorem mul_le_mul_cut {C : Sheet} [C.Tensor] [C.Rectangle] {U U' V V' : C.Cut}
    (h1 : U ≤ U') (h2 : V ≤ V') : U * V ≤ U' * V' := by
  have a : U * V ≤ U' * V := by
    have h3 := Sheet.Rectangle.sup_mul U U' V
    rw [sup_eq_right.mpr h1] at h3
    rw [h3]; exact le_sup_left
  have b : U' * V ≤ U' * V' := by
    have h3 := Sheet.Rectangle.mul_sup U' V V'
    rw [sup_eq_right.mpr h2] at h3
    rw [h3]; exact le_sup_left
  exact a.trans b

theorem rho_map {C D : Sheet} [D.Length] (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) (U : C.Cut)
    (h : U ≤ f.src.full) :
    len (F.cut (f.map U)) + len (F.cut (U ⊓ f.ker)) = len (F.cut U) := by
  have hd : ∀ X, F.Dom X := Sheet.Map.Total.all
  have h1 := cut_map F f U (hd _) (hd _) h
  have h2 := cut_inf F (hd f.src) h (ker_le f)
  have h4 : F.cut U ≤ (F.arr f).src.full := by
    rw [F.src_arr f, ← cut_full F (hd _)]
    exact cut_mono F h
  rw [h1, h2, cut_ker F f]
  exact Sheet.Arr.len_map_add (F.arr f) h4

theorem cut_eq_bot_of_len {D : Sheet} [D.Length] [D.Ranked] {V : D.Cut} (h : len V = 0) :
    V = ⊥ := by
  by_contra hne
  have h1 := Sheet.Ranked.strict (bot_lt_iff_ne_bot.mpr hne)
  rw [Sheet.Cut.len_bot, h] at h1
  exact lt_irrefl _ h1

theorem sat_exists {W : Coh} {A : W.C.Ob} {X : W.G.Cut} (hreg : W.Reg A X) :
    ∃ U, W.Saturated A U ∧ W.η.cut U = X := by
  obtain ⟨U, hUA, hUX⟩ := hreg.lift
  obtain ⟨V, hVQ, hVbot, hVB⟩ := W.exists_torsion (A.quot U)
  have hp0src : (A.proj U).src = A := Sheet.Coker.proj_src A _ _
  have hp0ker : (A.proj U).ker = U := (Sheet.Coker.proj_ker A _ _).trans (inf_eq_left.mpr hUA)
  obtain ⟨U', hU'def⟩ : ∃ U' : W.C.Cut, U' = (A.proj U).comap V := ⟨_, rfl⟩
  have hU'A : U' ≤ A.full := by
    have h1 := comap_le (A.proj U) V; rwa [hp0src, ← hU'def] at h1
  have hUU' : U ≤ U' := by
    have h1 := ker_le_comap (A.proj U) V; rwa [hp0ker, ← hU'def] at h1
  have hU'X : W.η.cut U' = X := by
    have h1 := cut_comap W.η (A.proj U) V (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hVQ
    rw [hVbot] at h1
    have h2 := cut_ker W.η (A.proj U)
    rw [hp0ker, hUX] at h2
    rw [hU'def]
    exact h1.trans h2.symm
  refine ⟨U', ⟨hU'A, ?_⟩, hU'X⟩
  rw [W.bundle_iff]
  intro Z hZ hZbot
  have hp1src : (A.proj U').src = A := Sheet.Coker.proj_src A _ _
  have hp1epi : (A.proj U').im = (A.proj U').tgt.full := Sheet.Coker.proj_epi A _ _
  have hp1ker : (A.proj U').ker = U' :=
    (Sheet.Coker.proj_ker A _ _).trans (inf_eq_left.mpr hU'A)
  have hqsrc : ((A.quot U).proj V).src = A.quot U := Sheet.Coker.proj_src _ _ _
  have hqker : ((A.quot U).proj V).ker = V :=
    (Sheet.Coker.proj_ker _ _ _).trans (inf_eq_left.mpr hVQ)
  obtain ⟨Z', hZ'def⟩ : ∃ Z' : W.C.Cut, Z' = (A.proj U').comap Z := ⟨_, rfl⟩
  have hZ'A : Z' ≤ A.full := by
    have h1 := comap_le (A.proj U') Z; rwa [hp1src, ← hZ'def] at h1
  have hU'Z' : U' ≤ Z' := by
    have h1 := ker_le_comap (A.proj U') Z; rwa [hp1ker, ← hZ'def] at h1
  have hmapZ' : (A.proj U').map Z' = Z := by
    rw [hZ'def]; exact map_comap_of_le_im _ _ (by rw [hp1epi]; exact hZ)
  have e1 := rho_map W.η (A.proj U') Z' (by rw [hp1src]; exact hZ'A)
  rw [hmapZ', hZbot, hp1ker, inf_eq_right.mpr hU'Z', hU'X, Sheet.Cut.len_bot, zero_add] at e1
  have e2 := rho_map W.η (A.proj U) Z' (by rw [hp0src]; exact hZ'A)
  rw [hp0ker, inf_eq_right.mpr (hUU'.trans hU'Z'), hUX] at e2
  have hZ1bot : W.η.cut ((A.proj U).map Z') = ⊥ := cut_eq_bot_of_len (by linarith)
  have hZ1le : (A.proj U).map Z' ≤ ((A.quot U).proj V).src.full := by
    rw [hqsrc]; exact map_le (A.proj U) Z'
  have hZ2bot : W.η.cut (((A.quot U).proj V).map ((A.proj U).map Z')) = ⊥ := by
    have h1 := cut_map W.η ((A.quot U).proj V) ((A.proj U).map Z')
      (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hZ1le
    rw [h1, hZ1bot, map_bot]
  have hZ2 : ((A.quot U).proj V).map ((A.proj U).map Z') = ⊥ :=
    (W.bundle_iff _).mp hVB (map_le _ _) hZ2bot
  have hZ1V : (A.proj U).map Z' ≤ V := by
    intro z hz
    have hz2 : ((A.quot U).proj V).run z = 0 := by
      have h1 : ((A.quot U).proj V).run z ∈ ((A.quot U).proj V).map ((A.proj U).map Z') :=
        mem_map.mpr ⟨z, hz, rfl⟩
      rw [hZ2] at h1; exact mem_bot.mp h1
    have h3 : z ∈ ((A.quot U).proj V).ker := mem_ker.mpr ⟨hZ1le hz, hz2⟩
    rwa [hqker] at h3
  have hZ'U' : Z' ≤ U' := by
    intro x hx
    rw [hU'def]
    exact mem_comap.mpr ⟨by rw [hp0src]; exact hZ'A hx, hZ1V (mem_map.mpr ⟨x, hx, rfl⟩)⟩
  rw [← hmapZ']
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
  have hy' : y ∈ (A.proj U').ker := by rw [hp1ker]; exact hZ'U' hy
  exact mem_bot.mpr (mem_ker.mp hy').2

theorem sat_spec {W : Coh} {A : W.C.Ob} {X : W.G.Cut} (hreg : W.Reg A X) :
    W.Saturated A (W.sat A X) ∧ W.η.cut (W.sat A X) = X :=
  Classical.epsilon_spec (sat_exists hreg)

theorem incl_spec {W : Coh} {A B : W.C.Ob} (h : W.Below A B) :
    Sheet.Arr.On (W.incl A B) A B ∧ W.η.arr (W.incl A B) = (W.η.ob A).id := by
  have hI : W.Integral A B (W.η.ob A).id := h.toIntegral
  unfold Coh.incl Coh.lift
  rw [dite_eq_left hI]
  exact hI.lift.choose_spec

theorem charge_mul_full {W : Coh} {A : W.C.Ob} {S : W.C.Cut} (hS : S ≤ A.full) (T : W.C.Ob) :
    W.charge (S * T.full) + W.d (A.quot S * T) = W.d (A * T) := by
  have hi_tgt : (A.incl S).tgt = A := Sheet.Reg.incl_tgt A _ _
  have hi_im : (A.incl S).im = S := (Sheet.Reg.incl_im A _ _).trans (inf_eq_left.mpr hS)
  have hp_src : (A.proj S).src = A := Sheet.Coker.proj_src A _ _
  have hp_epi : (A.proj S).Epi := Sheet.Coker.proj_epi A _ _
  have hp_ker : (A.proj S).ker = S := (Sheet.Coker.proj_ker A _ _).trans (inf_eq_left.mpr hS)
  have hex : Sheet.Exact (A.incl S) (A.proj S) :=
    ⟨hi_tgt.trans hp_src.symm, hi_im.trans hp_ker.symm⟩
  have hex2 : Sheet.Exact (A.incl S * T.id) (A.proj S * T.id) :=
    Sheet.RightExact.exact T hex hp_epi
  have hepi2 : (A.proj S * T.id).im = (A.proj S * T.id).tgt.full :=
    Sheet.RightExact.epi T hp_epi
  have him : (A.incl S * T.id).im = S * T.full := by
    change (A.incl S * T.id).map (A.incl S * T.id).src.full = S * T.full
    rw [Sheet.Tensor.src_mul, Sheet.Rectangle.full_mul, Sheet.Rectangle.map_mul le_rfl le_rfl]
    change (A.incl S).im * T.id.im = S * T.full
    rw [hi_im, id_im]
  have hker : (A.proj S * T.id).ker = S * T.full := hex2.eq.symm.trans him
  have key := W.charge.map (A.proj S * T.id) (U := (A.proj S * T.id).src.full) le_rfl
  have e_im : (A.proj S * T.id).map (A.proj S * T.id).src.full = (A.quot S * T).full := by
    change (A.proj S * T.id).im = _
    rw [hepi2, Sheet.Tensor.tgt_mul]; rfl
  have e_ker : (A.proj S * T.id).src.full ⊓ (A.proj S * T.id).ker = S * T.full := by
    rw [inf_eq_right.mpr (ker_le _), hker]
  have e_src : (A.proj S * T.id).src.full = (A * T).full := by
    rw [Sheet.Tensor.src_mul, hp_src]; rfl
  rw [e_im, e_ker, e_src] at key
  change W.charge (S * T.full) + W.charge (A.quot S * T).full = W.charge (A * T).full
  linarith

theorem phi_im {C : Sheet} (φ : C.Cut → ℝ)
    (hφ : ∀ (f : C.Arr) (U : C.Cut), U ≤ f.src.full → φ (f.map U) + φ (U ⊓ f.ker) = φ U)
    (f : C.Arr) : φ f.im + φ f.ker = φ f.src.full := by
  have h := hφ f f.src.full le_rfl
  rw [inf_eq_right.mpr (ker_le f)] at h
  exact h

theorem phi_quot {C : Sheet} [C.Coker] (φ : C.Cut → ℝ)
    (hφ : ∀ (f : C.Arr) (U : C.Cut), U ≤ f.src.full → φ (f.map U) + φ (U ⊓ f.ker) = φ U)
    (X : C.Ob) (U : C.Cut) (hU : U ≤ X.full) : φ (X.quot U).full + φ U = φ X.full := by
  have h := phi_im φ hφ (X.proj U)
  have hsrc : (X.proj U).src = X := Sheet.Coker.proj_src X _ _
  have hepi : (X.proj U).im = (X.proj U).tgt.full := Sheet.Coker.proj_epi X _ _
  have hker : (X.proj U).ker = U := (Sheet.Coker.proj_ker X _ _).trans (inf_eq_left.mpr hU)
  rw [hepi, hker, hsrc] at h
  exact h

theorem band_formula {W : Coh} (φ : W.C.Cut → ℝ)
    (hφ : ∀ (f : W.C.Arr) (U : W.C.Cut), U ≤ f.src.full → φ (f.map U) + φ (U ⊓ f.ker) = φ U)
    {L B : W.C.Ob} (hLB : W.Below L B) :
    φ (W.band L B).full + φ L.full = φ B.full + φ ⊥ := by
  obtain ⟨hon, harr⟩ := incl_spec hLB
  have hker : (W.incl L B).ker = ⊥ := by
    have hcut : W.η.cut (W.incl L B).ker = ⊥ := by
      rw [cut_ker W.η (W.incl L B), harr, id_ker]
    have hkl : (W.incl L B).ker ≤ L.full := by
      have h1 := ker_le (W.incl L B); rwa [hon.src] at h1
    exact (W.bundle_iff L).mp hLB.left hkl hcut
  have hle : (W.incl L B).im ≤ B.full := by
    have h1 := map_le (W.incl L B) (W.incl L B).src.full; rwa [hon.tgt] at h1
  have e1 := phi_im φ hφ (W.incl L B)
  have e2 := phi_quot φ hφ B (W.incl L B).im hle
  rw [hker, hon.src] at e1
  change φ (B.quot (W.incl L B).im).full + φ L.full = φ B.full + φ ⊥
  linarith

theorem rho_full {W : Coh} (A : W.C.Ob) : len (W.η.cut A.full) = W.r A := by
  rw [cut_full W.η (Sheet.Map.Total.all A)]; rfl

theorem below_tape {W : Coh} (v : W.Place) {h : ℝ} (hh : 0 ≤ h) : W.Below (v.line (-h)) 1 := by
  have h1 := v.mono (show -h ≤ 0 by linarith)
  rwa [v.zero] at h1

theorem tape_r {W : Coh} (v : W.Place) {h : ℝ} (hh : 0 ≤ h) :
    W.r (W.band (v.line (-h)) 1) = 0 := by
  have key := band_formula (fun U => len (W.η.cut U)) (rho_map W.η) (below_tape v hh)
  rw [rho_full, rho_full, rho_full, cut_bot W.η, Sheet.Cut.len_bot] at key
  have h1 : W.η.ob 1 = 1 := by have h2 := (v.isLine 0).eta; rwa [v.zero] at h2
  have h3 : W.r (v.line (-h)) = W.r 1 := by unfold Coh.r; rw [(v.isLine (-h)).eta, h1]
  linarith

theorem tape_d {W : Coh} (v : W.Place) {h : ℝ} (hh : 0 ≤ h) :
    W.d (W.band (v.line (-h)) 1) = v.weight * h := by
  have key := band_formula (fun U => W.charge U) (fun f _ hU => W.charge.map f hU) (below_tape v hh)
  have h0 : W.charge ⊥ = 0 := W.charge.zero
  have hL : W.charge (v.line (-h)).full = v.weight * (-h) := v.d_line (-h)
  have h1 : W.charge (1 : W.C.Ob).full = v.weight * 0 := by
    have h2 := v.d_line 0; rw [v.zero] at h2; exact h2
  change W.charge (W.band (v.line (-h)) 1).full = v.weight * h
  linarith

/-! ## Minimal `MaxEval`, `SlotTheory`, `SlotAffine` interfaces (replacing `C04Exact2`) -/

/-- Slot evaluation maximum principles (identical to `C04Exact2`'s `MaxEval`). -/
structure MaxEval {W : Coh} [W.Here] (F : W.C.RF) : Prop where
  joint_epi {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band)
    (mass : ∑ i, (B i).mass ≤ w) : (W.η.arr (F.joint B w)).Epi
  joint_mono {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band)
    (mass : w ≤ ∑ i, (B i).mass) : (W.η.arr (F.joint B w)).Mono
  eval_epi {B : Box} {w : ℝ} (mass : B.mass ≤ w) : (W.η.arr (F.eval B w)).Epi
  eval_mono {B : Box} {w : ℝ} (mass : w ≤ B.mass) : (W.η.arr (F.eval B w)).Mono

/-- Minimal `SlotTheory` interface (only `maxEval` is used by `RTheory`). -/
class SlotTheory : Prop where
  maxEval {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P) : MaxEval F

/-- Sharp slopes: slot degrees are affine in duration (identical to `C04Exact2`). -/
class SlotAffine : Prop where
  slope {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.SharpRF P)
      (B : Box) (u v : ℝ) :
    W.d (F.S B v) - W.d (F.S B u) = F.ρ * B.vol * (v - u)

theorem maxEval_of [SlotTheory] {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) : MaxEval F :=
  SlotTheory.maxEval h

theorem degree_slope_of [SlotAffine] {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.SharpRF P) (B : Box) (u v : ℝ) :
    W.d (F.S B v) - W.d (F.S B u) = F.ρ * B.vol * (v - u) :=
  SlotAffine.slope h B u v

end Conjectures.Bsd.C04RTheoryCompat
