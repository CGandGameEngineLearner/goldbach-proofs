import Mathlib
import Conjectures.Bsd.ClosureLowerMixFixV1
import Conjectures.Bsd.WavebC14BackRules
import Conjectures.Bsd.LowerMixFixP461RestorationFixed.GenAndFrame

/-!
Proof of `Conjectures.Bsd.LowerMixFixV1.BlockRestorationCoreFixed` (`p461`),
porting `OAI/NumberTheory/BSD/RADCOM/Mix/Restoration.lean` (Apache-2.0)
with the fixed ambient `GaugeSpec` in `LowerMixFixV1.ReachesAt`.
-/

noncomputable section

namespace Conjectures.Bsd.LowerMixFixP461RestorationFixed

open Conjectures.Bsd.SeedC03 (Coh Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back BackAPI arrBack arrFront obBack obPerp obOrth)
open Conjectures.Bsd.LowerMixFixV1
open Conjectures.Bsd.LowerMixFixP461RestorationFixed.SheetAux
open Conjectures.Bsd.LowerMixFixP461RestorationFixed.GenAndFrame

section Chain
variable {C : Sheet}

private lemma map_ker_le {a b c d : C.Arr}
    (h : Arr.comp d a = Arr.comp c b) (hbd : b.tgt = c.src) :
    b.map a.ker ≤ c.ker := by
  change b.map a.ker ≤ c.comap ⊥
  have hsrc : b.map a.ker ≤ c.src.full := hbd ▸ (map_le_im b a.ker).trans (im_le_full b)
  rw [← map_le_iff_le_comap hsrc, ← map_comp, ← h, map_comp, map_ker, SheetAux.map_bot]

private lemma exists_monic [C.Length] [C.Ranked] {I : Type} [Countable I]
    (X : I → C.Ob) (σ : I → I) (p : I → ℂ → C.Arr)
    (ty : ∀ i x, Arr.On (p i x) (X i) (X (σ i)))
    (comm : ∀ i x y, Arr.comp (p (σ i) x) (p i y) = Arr.comp (p (σ i) y) (p i x))
    (mono : ∀ i x y, x ≠ y → (p i x).ker ⊓ (p i y).ker = ⊥) :
    ∃ x : ℂ, ∀ i, (p i x).Mono := by
  classical
  let S (i : I) (s : Finset ℂ) : C.Cut := s.sup (fun y => (p i y).ker)
  have inst : ∀ i x, (p i x).ker ≤ (X i).full := fun i x => (ty i x).src ▸ ker_le_full (p i x)
  have ind : ∀ (s : Finset ℂ) (i : I) (x : ℂ), x ∉ s → (p i x).ker ⊓ S i s = ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i x _; simp [S]
    | @insert y s _ ih =>
      intro i x hx
      simp only [Finset.mem_insert, not_or] at hx
      rw [eq_bot_iff, ← mono i x y hx.1]
      refine le_inf inf_le_left ?_
      change _ ≤ (p i y).comap ⊥
      have hsrc : (p i x).ker ⊓ S i (insert y s) ≤ (p i y).src.full :=
        inf_le_left.trans ((ty i y).src ▸ inst i x)
      rw [← map_le_iff_le_comap hsrc]
      have transport : ∀ z, (p i y).map (p i z).ker ≤ (p (σ i) z).ker := fun z =>
        map_ker_le (comm i y z) ((ty i y).tgt.trans (ty (σ i) z).src.symm)
      rw [← ih (σ i) x hx.2]
      refine le_inf ((map_mono (p i y) inf_le_left).trans (transport x))
        ((map_mono (p i y) inf_le_right).trans ?_)
      dsimp only [S]
      rw [Finset.sup_insert, map_sup, map_ker, bot_sup_eq, map_finset_sup]
      exact Finset.sup_le fun z hz => (transport z).trans
        (Finset.le_sup (f := fun t => (p (σ i) t).ker) hz)
  have lenS : ∀ i (s : Finset ℂ), ∑ x ∈ s, len (p i x).ker = len (S i s) := by
    intro i s
    induction s using Finset.induction_on with
    | empty => simp [S]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, ih]
      have hv := arr_len_val (p i x).ker (S i s)
      rw [ind s i x hx, Cut.len_bot, zero_add] at hv
      have : S i (insert x s) = (p i x).ker ⊔ S i s := by simp [S]
      rw [this]
      linarith
  have hsum : ∀ i, Summable (fun x => len (p i x).ker) := fun i =>
    summable_of_sum_le (fun x => Cut.len_nonneg _) (c := len (X i).full) fun s =>
      (lenS i s).le.trans (arr_len_mono_cut (Finset.sup_le fun x _ => inst i x))
  have hcount : (⋃ i, Function.support (fun x => len (p i x).ker)).Countable :=
    Set.countable_iUnion fun i => (hsum i).countable_support
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have hne : (⋃ i, Function.support (fun x => len (p i x).ker))ᶜ.Nonempty :=
    Set.nonempty_compl.mpr fun e => Set.not_countable_univ (α := ℂ) (e ▸ hcount)
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, fun i => len_eq_zero_iff.mp ?_⟩
  by_contra h
  exact hx (Set.mem_iUnion.mpr ⟨i, h⟩)

variable [C.Linear ℂ]

private lemma monic_combo {s t : C.Arr} (hst : t.Par s)
    (h : s.ker ⊓ t.ker = ⊥) (x y : ℂ) (hne : x ≠ y) :
    (s + x • t).ker ⊓ (s + y • t).ker = ⊥ := by
  have hpt : (y • t).Par (x • t) := ⟨rfl, (tgt_smul y t).trans (tgt_smul x t).symm⟩
  have hp1 : (s + y • t).Par (s + x • t) := ⟨rfl, rfl⟩
  have hxt : (x • t).Par s := ⟨hst.src, (tgt_smul x t).trans hst.tgt⟩
  have hyt : (y • t).Par s := ⟨hst.src, (tgt_smul y t).trans hst.tgt⟩
  have hsub : (s + x • t) - (s + y • t) = (x - y) • t := by
    rw [← sub_smul_arr]
    apply arr_ext (by rw [src_sub, src_add, src_sub, src_smul, hst.src])
                  (by rw [tgt_sub, tgt_add, tgt_sub, tgt_smul, hst.tgt])
    intro a
    rw [sub_apply hp1 a, sub_apply hpt a, sum_apply hxt a, sum_apply hyt a]
    abel
  have ht0 := (le_ker_sub (s + x • t) (s + y • t) hp1).trans (le_ker_smul _ (x - y)⁻¹)
  rw [hsub, mul_smul_arr, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul_arr] at ht0
  rw [eq_bot_iff, ← h]
  refine le_inf ?_ ht0
  have hxt' : (x • t).Par (s + x • t) := ⟨hst.src, (tgt_smul x t).trans hst.tgt⟩
  have hs : (s + x • t) - x • t = s := by
    apply arr_ext (by rw [src_sub, src_add]) (by rw [tgt_sub, tgt_add])
    intro a
    rw [sub_apply hxt' a, sum_apply hxt a, add_sub_cancel_right]
  exact (le_inf inf_le_left (ht0.trans (le_ker_smul t x))).trans
    ((le_ker_sub (s + x • t) (x • t) hxt').trans (congrArg Arr.ker hs).le)

end Chain

private lemma combo_comm_ok {C : Sheet} [C.Linear ℂ] {f g s t s' t' : C.Arr} (x : ℂ)
    (p : t.Par s) (q : t'.Par s') (hg : t'.tgt = g.src)
    (a : Arr.comp s f = Arr.comp g s') (b : Arr.comp t f = Arr.comp g t') :
    Arr.comp (s + x • t) f = Arr.comp g (s' + x • t') := by
  have hpx : (x • t).Par s := ⟨p.src, (tgt_smul x t).trans p.tgt⟩
  have hqx : (x • t').Par s' := ⟨q.src, (tgt_smul x t').trans q.tgt⟩
  rw [sum_comp hpx, comp_add hqx, smul_comp, comp_smul x g t' hg, a, b]

section Restore
variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
  {b : Mix.Frame a} {Q P D : HMat ℕ} [W.Here] [M.Laws]

private lemma int_pen (hP : b.OK P) (hQ : b.OK Q) (s : T.A) :
    W.Integral (M.obj b P) (M.obj b Q) (((M.pen b).push W.η).map P Q s) :=
  integral_mk (Mix.Laws.bundle (M := M) hP) (Mix.Laws.bundle (M := M) hQ) ((M.pen b).map_on P Q s) rfl

private lemma pen_mem_dom (hb : b.Valid) {u : HMat ℕ} (hu : b.OK u) : u ∈ (M.pen b).dom := by
  rw [Mix.Laws.dom (M := M) hb]
  exact ⟨hu.width, by simpa only [sub_zero] using hu.pd⟩

private lemma restoring [T.Laws] {gs : GaugeSpec T.E} [M.Action gs] [M.Energy] [W.Linear ℂ]
    (hb : b.Valid) (hD : D.Step) (hon : D.On b.aux) (hz : hmatInner D b.gram = 0) :
    ∃ r : HMat ℕ → W.G.Arr,
      (∀ {u}, b.OK u → BundleIsom W (M.obj b u) (M.obj b (u + D)) (r u)) ∧
      ∀ {u d m}, b.Fits u d → LitMult.Adm gs d m →
        Arr.comp (r u) (M.mult b u d m) = Arr.comp (M.mult b (u + D) d m) (r (u - d)) := by
  obtain ⟨s, t, hst⟩ := T.exists_pencil hD
  have hw : D.Width b.aux := ⟨Steps.step_allowed hD, hon⟩
  let F := (M.pen b).push W.η
  have hFex : PenExt.Ex F := push_ex_eta (Mix.Laws.ex (M := M) hb)
  let I := {u : HMat ℕ // b.OK u}
  have : Countable I :=
    Set.countable_coe_iff.mpr (countable_hmat_allowed.mono (s₁ := {u | b.OK u}) fun _ h => h.width.allowed)
  let p (u : HMat ℕ) (x : ℂ) : W.G.Arr := F.map u (u + D) s + x • F.map u (u + D) t
  have hPI : ∀ {u}, b.OK u → ∀ x : ℂ, W.Integral (M.obj b u) (M.obj b (u + D)) (p u x) :=
    fun hu x => integral_add (int_pen M hu (frame_ok_add_aux hu hw) s)
      (integral_smul (int_pen M hu (frame_ok_add_aux hu hw) t) x)
  have hsupp : D.On (M.pen b).supp := by
    rw [Mix.Laws.supp (M := M) hb]
    exact hon.mono Finset.subset_union_right
  have hlex : ∀ i : I, PenExt.LexAt F i.val D s t := fun i =>
    hFex.lexAt (pen_mem_dom M hb i.property) hsupp hD hst
  have hpar : ∀ u, (F.map u (u + D) t).Par (F.map u (u + D) s) := fun u =>
    ⟨by rw [F.src_map, F.src_map], by rw [F.tgt_map, F.tgt_map]⟩
  obtain ⟨x, hmx⟩ : ∃ x : ℂ, ∀ i : I, (p i.val x).Mono := by
    refine exists_monic (fun i : I => F.obj i.val)
      (fun i => ⟨i.val + D, frame_ok_add_aux i.property hw⟩)
      (fun i x => p i.val x)
      (fun i x => (hPI i.property x).on)
      ?_ ?_
    · intro i x y
      have hcomm_st :
          Arr.comp (F.map (i.val + D) (i.val + D + D) t) (F.map i.val (i.val + D) s) =
          Arr.comp (F.map (i.val + D) (i.val + D + D) s) (F.map i.val (i.val + D) t) := by
        have hu := pen_mem_dom M hb i.property
        have hv := pen_mem_dom M hb (frame_ok_add_aux i.property hw)
        have hvv := pen_mem_dom M hb (frame_ok_add_aux (frame_ok_add_aux i.property hw) hw)
        have hs1 : s ∈ T.H (i.val + D - i.val) := by simpa using hst.left
        have ht1 : t ∈ T.H (i.val + D - i.val) := by simpa using hst.right
        have hs2 : s ∈ T.H (i.val + D + D - (i.val + D)) := by simpa using hst.left
        have ht2 : t ∈ T.H (i.val + D + D - (i.val + D)) := by simpa using hst.right
        rw [hFex.map_comp hu hv hvv hs1 ht2, hFex.map_comp hu hv hvv ht1 hs2, mul_comm]
      have htgt1 : (F.map i.val (i.val + D) t).tgt = (F.map (i.val + D) (i.val + D + D) s).src := by
        rw [F.tgt_map, F.src_map]
      dsimp only [p]
      let s1 := F.map i.val (i.val + D) s
      let t1 := F.map i.val (i.val + D) t
      let s2 := F.map (i.val + D) (i.val + D + D) s
      let t2 := F.map (i.val + D) (i.val + D + D) t
      have hp1x : (x • t2).Par s2 := ⟨(hpar (i.val + D)).src, (tgt_smul x _).trans (hpar (i.val + D)).tgt⟩
      have hp1y : (y • t2).Par s2 := ⟨(hpar (i.val + D)).src, (tgt_smul y _).trans (hpar (i.val + D)).tgt⟩
      have hq1x : (x • t1).Par s1 := ⟨(hpar i.val).src, (tgt_smul x _).trans (hpar i.val).tgt⟩
      have hq1y : (y • t1).Par s1 := ⟨(hpar i.val).src, (tgt_smul y _).trans (hpar i.val).tgt⟩
      have hs1_t : s1.tgt = s2.src := by rw [F.tgt_map, F.src_map]
      have ht1_t : t1.tgt = s2.src := by rw [F.tgt_map, F.src_map]
      have hs1_t' : s1.tgt = t2.src := by rw [F.tgt_map, F.src_map]
      have ht1_t' : t1.tgt = t2.src := by rw [F.tgt_map, F.src_map]
      rw [sum_comp hp1x, comp_add hq1y, comp_add hq1y,
          sum_comp hp1y, comp_add hq1x, comp_add hq1x,
          smul_comp, smul_comp, smul_comp, smul_comp,
          comp_smul y s2 t1 ht1_t, comp_smul y t2 t1 ht1_t',
          comp_smul x s2 t1 ht1_t, comp_smul x t2 t1 ht1_t',
          mul_smul_arr, mul_smul_arr, show x * y = y * x from mul_comm x y]
      have hcm : Arr.comp t2 s1 = Arr.comp s2 t1 := hcomm_st
      rw [hcm]
      have hpar_mid : ∀ c : ℂ, (c • Arr.comp s2 t1).Par (Arr.comp s2 s1) := fun c =>
        ⟨by rw [src_smul, src_comp, src_comp, (hpar i.val).src],
         by rw [tgt_smul, tgt_comp, tgt_comp]⟩
      have hpar_r : ((y * x) • Arr.comp t2 t1).Par (x • Arr.comp s2 t1) :=
        ⟨by rw [src_smul, src_smul, src_comp, src_comp],
         by rw [tgt_smul, tgt_smul, tgt_comp, tgt_comp, (hpar (i.val + D)).tgt]⟩
      have hpar_r' : ((y * x) • Arr.comp t2 t1).Par (y • Arr.comp s2 t1) :=
        ⟨by rw [src_smul, src_smul, src_comp, src_comp],
         by rw [tgt_smul, tgt_smul, tgt_comp, tgt_comp, (hpar (i.val + D)).tgt]⟩
      have hpar_all1 : (x • Arr.comp s2 t1 + (y * x) • Arr.comp t2 t1).Par (Arr.comp s2 s1 + y • Arr.comp s2 t1) :=
        ⟨by rw [src_add, src_add, src_smul, src_comp, src_comp, (hpar i.val).src],
         by rw [tgt_add, tgt_add, tgt_smul, tgt_comp, tgt_comp]⟩
      have hpar_all2 : (y • Arr.comp s2 t1 + (y * x) • Arr.comp t2 t1).Par (Arr.comp s2 s1 + x • Arr.comp s2 t1) :=
        ⟨by rw [src_add, src_add, src_smul, src_comp, src_comp, (hpar i.val).src],
         by rw [tgt_add, tgt_add, tgt_smul, tgt_comp, tgt_comp]⟩
      apply arr_ext (by rw [src_add, src_add]; rfl) (by rw [tgt_add, tgt_add]; rfl)
      intro a
      rw [sum_apply hpar_all1 a, sum_apply (hpar_mid y) a, sum_apply hpar_r a,
          sum_apply hpar_all2 a, sum_apply (hpar_mid x) a, sum_apply hpar_r' a]
      abel
    · intro i x y hne
      apply monic_combo (hpar i.val) _ x y hne
      rw [← ker_pair (by rw [F.src_map, F.src_map])]
      exact (hlex i).mono
  refine ⟨fun u => p u x, ?_, ?_⟩
  · intro u hu
    have hv : b.OK (u + D) := frame_ok_add_aux hu hw
    have hr : W.r (M.obj b (u + D)) = W.r (M.obj b u) := by
      rw [Mix.Energy.rank (M := M) hu, Mix.Energy.rank (M := M) hv, frame_restr_add_aux hb hon]
    have hPIu := hPI hu x
    have hiso : (p u x).Iso := arr_iso_of_mono_le (hmx ⟨u, hu⟩) (by
      rw [hPIu.on.tgt, hPIu.on.src]; exact hr.le)
    refine integral_to_isom hPIu hiso ?_
    rw [(Mix.Energy.semi (M := M) hu).eq, (Mix.Energy.semi (M := M) hv).eq,
        frame_energy_add_aux hb hon, hz, add_zero, hr]
  · intro u d m hf hm
    have he : ∀ w, w ∈ T.H D →
        Arr.comp (F.map u (u + D) w) (M.mult b u d m) =
        Arr.comp (M.mult b (u + D) d m) (F.map (u - d) (u - d + D) w) := fun w hmem => by
      have hfD : b.Fits (u + D) d := frame_fits_add_aux hf hw
      have hsub : u - d + D = u + D - d := by abel
      rw [hsub]
      exact Mix.Action.mult_natural (M := M) (gs := gs) hf hfD hm (by simpa using hmem)
    have htgt : (F.map (u - d) (u - d + D) t).tgt = (M.mult b (u + D) d m).src := by
      rw [F.tgt_map]
      have hsub : u - d + D = u + D - d := by abel
      rw [hsub]
      exact (M.act_typed b (u + D - d) (u + D) m).src.symm
    exact combo_comm_ok x (hpar u) (hpar (u - d)) htgt (he s hst.left) (he t hst.right)

private lemma reach_add [T.Laws] {gs : GaugeSpec T.E} [M.Action gs] [M.Energy]
    [W.Linear ℂ] (hBack : BackAPI)
    {u : HMat ℕ} (hQ : b.OK Q) (hu : b.OK u)
    (hD : D.Step) (hon : D.On b.aux) (hz : hmatInner D b.gram = 0) (hle : u ≤ Q) :
    ∃ s : Finset (Back W.G).Arr, ReachesAt gs M b Q (u + D) s := by
  classical
  have hw : D.Width b.aux := ⟨Steps.step_allowed hD, hon⟩
  have := hBack
  obtain ⟨r, iso, comm⟩ := restoring (gs := gs) M hQ.valid hD hon hz
  obtain ⟨ι, hι, w, hw_mem, gen⟩ :=
    ex_exists_gen (push_ex_eta (Mix.Laws.ex (M := M) hQ.valid))
      (pen_mem_dom M hQ.valid hu) (pen_mem_dom M hQ.valid hQ) hle
  let L (i : ι) : W.G.Arr := W.η.arr ((M.pen b).map u Q (w i))
  have hIL : ∀ i, W.Integral (M.obj b u) (M.obj b Q) (L i) := fun i => int_pen M hu hQ (w i)
  let rinv : W.G.Arr := (bundleIsom_inv (iso hu)).choose
  have hrinv_spec := (bundleIsom_inv (iso hu)).choose_spec
  let f (i : ι) : W.G.Arr := Arr.comp (L i) rinv
  have hIf : ∀ i, W.Integral (M.obj b (u + D)) (M.obj b Q) (f i) :=
    fun i => integral_comp (hIL i) hrinv_spec.2.2.1
  have hM_on : ∀ w d m, Arr.On (M.mult b w d m) (W.η.ob (M.obj b (w - d))) (W.η.ob (M.obj b w)) :=
    fun w d m => M.act_typed b (w - d) w m
  have hshort_eq : ∀ w d m, M.short b w d m = arrBack (M.mult b w d m) := fun _ _ _ => rfl
  refine ⟨Finset.univ.image fun i => arrBack (f i), ?_, ?_, ?_, ?_⟩
  · intro _ h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    exact back_on_iff.mpr (hIf i).on
  · intro _ h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    rw [front_back]
    exact hIf i
  · intro _ d m h hq hp hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    have hy : b.Fits u d := by
      have hnegD : (-D).Width b.aux := by
        refine ⟨⟨fun {i j} hz => hw.allowed.color (fun e => hz (by change -D i j = 0; rw [e, neg_zero])),
                 fun i j => neg_mem (hw.allowed.mem i j)⟩,
                fun {i j} hz => hw.on.1 (fun e => hz (by change -D i j = 0; rw [e, neg_zero])),
                fun {i j} hz => hw.on.2 (fun e => hz (by change -D i j = 0; rw [e, neg_zero]))⟩
      have h1 : b.Fits (u + D + (-D)) d := frame_fits_add_aux hp hnegD
      rw [← sub_eq_add_neg] at h1
      simpa only [add_sub_cancel_right] using h1
    have he : (r u).map (M.mult b u d m).im = (M.mult b (u + D) d m).im := by
      rw [← im_comp, comm hy hm, im_comp_epi (bundleIsom_iso (iso hy.sub)).2
        (by rw [(iso hy.sub).on.tgt, (hM_on (u + D) d m).src, show u - d + D = u + D - d by abel])]
    rw [hshort_eq, hshort_eq]
    have hmap_le_src : (arrBack (M.mult b Q d m)).ker ≤ (arrBack (f i)).src.full := by
      rw [back_src, (hIf i).on.tgt, ← (hM_on Q d m).tgt, ← back_src]
      exact ker_le_full _
    rw [map_le_iff_le_comap hmap_le_src]
    rw [← back_perp_im (M.mult b Q d m), ← back_perp_im (M.mult b (u + D) d m)]
    rw [show (M.mult b (u + D) d m).tgt = (f i).src by rw [(hM_on (u + D) d m).tgt, (hIf i).on.src],
        ← back_perp_map (f i) (M.mult b (u + D) d m).im]
    rw [show (M.mult b Q d m).tgt = (f i).tgt by rw [(hM_on Q d m).tgt, (hIf i).on.tgt]]
    rw [back_perp_le_perp_iff ((map_le_im _ _).trans (im_le_full _))]
    have hnat := Mix.Action.mult_natural (M := M) (gs := gs) hy hq hm (hw_mem i)
    calc (f i).map (M.mult b (u + D) d m).im
        = (L i).map (rinv.map (M.mult b (u + D) d m).im) := map_comp (L i) rinv _
      _ = (L i).map (rinv.map ((r u).map (M.mult b u d m).im)) := by rw [he]
      _ = (L i).map ((Arr.comp rinv (r u)).map (M.mult b u d m).im) := by rw [map_comp]
      _ = (L i).map ((W.η.ob (M.obj b u)).id.map (M.mult b u d m).im) := by rw [hrinv_spec.2.2.2.1]
      _ = (L i).map (M.mult b u d m).im := by
          rw [map_id ((hM_on u d m).tgt ▸ im_le_full _)]
      _ = (Arr.comp (L i) (M.mult b u d m)).im := (im_comp _ _).symm
      _ = (Arr.comp (M.mult b Q d m) (W.η.arr ((M.pen b).map (u - d) (Q - d) (w i)))).im := by
          rw [hnat]
      _ = (M.mult b Q d m).map (W.η.arr ((M.pen b).map (u - d) (Q - d) (w i))).im := im_comp _ _
      _ ≤ (M.mult b Q d m).im := map_le_im _ _
  · intro U hU hker
    let Y := W.η.ob (M.obj b Q)
    rw [eq_bot_iff, ← back_perp_full Y, back_le_perp_iff le_rfl hU]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := gen y hy
    refine cut_sum_mem Finset.univ (obOrth Y U) (fun i => ((M.pen b).push W.η).map u Q (w i) (x i)) ?_
    intro i _
    have hk := hker (arrBack (f i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [← back_perp_im (f i), show (f i).tgt = Y from (hIf i).on.tgt] at hk
    have hle' : (f i).im ≤ obOrth Y U :=
      (back_le_perp_iff ((hIf i).on.tgt ▸ im_le_full (f i)) hU).mp hk
    apply hle'
    rw [show (f i).im = (L i).im by
      rw [im_comp_epi hrinv_spec.2.1.2 (hrinv_spec.1.tgt.trans (hIL i).on.src.symm)]]
    exact ⟨x i, (hIL i).on.src.symm ▸ hx i, rfl⟩

end Restore

end Conjectures.Bsd.LowerMixFixP461RestorationFixed

theorem Conjectures.Bsd.LowerMixFixP461RestorationFixed :
    Conjectures.Bsd.LowerMixFixV1.BlockRestorationCoreFixed := by
  constructor
  intro T W a _ _ gs M _ _ _ hℂ b Q P D hQ hP hD hon hz hle
  obtain ⟨_⟩ := hℂ
  have hw : D.Width b.aux := ⟨Conjectures.Bsd.LowerMixFixP461RestorationFixed.Steps.step_allowed hD, hon⟩
  have hsub := Conjectures.Bsd.LowerMixFixP461RestorationFixed.GenAndFrame.frame_ok_sub_aux hP hw
  have hres := Conjectures.Bsd.LowerMixFixP461RestorationFixed.reach_add (gs := gs) M ⟨Conjectures.Bsd.WavebC14BackRules.mirror_laws⟩ hQ hsub hD hon hz hle
  simpa only [sub_add_cancel] using hres
