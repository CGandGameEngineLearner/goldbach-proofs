import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.WallRay

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open Filter
open scoped Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep qRat RatReal)
open Conjectures.Bsd.SeedC06 (Tower MarkMap)

/-! ## Factorization through epis and quotient maps -/

section FactorQuot

variable {C : Sheet}

lemma exists_eq_comp_of_epi {f p : C.Arr} (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    ∃ g : C.Arr, g.On p.tgt f.tgt ∧ g.comp p = f := by
  let runFn : C.El → C.El := fun y => f (e.surj (C.pr_mem p.tgt y)).choose
  have hmem (y : C.El) : (e.surj (C.pr_mem p.tgt y)).choose ∈ p.src.full :=
    (e.surj (C.pr_mem p.tgt y)).choose_spec.1
  have heq (y : C.El) : p (e.surj (C.pr_mem p.tgt y)).choose = C.pr p.tgt y :=
    (e.surj (C.pr_mem p.tgt y)).choose_spec.2
  have hwell : ∀ x₁ x₂ : C.El, x₁ ∈ p.src.full → x₂ ∈ p.src.full → p x₁ = p x₂ → f x₁ = f x₂ := by
    intro x₁ x₂ hx₁ hx₂ hp
    have hsub : x₁ - x₂ ∈ p.ker := by
      change x₁ - x₂ ∈ p.comap ⊥
      rw [Arr.mem_comap]
      exact ⟨p.src.full.sg.sub_mem hx₁ hx₂, Cut.mem_bot.mpr (by rw [map_sub, hp, sub_self])⟩
    have hfsub := h hsub
    change x₁ - x₂ ∈ f.comap ⊥ at hfsub
    rw [Arr.mem_comap] at hfsub
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Cut.mem_bot.mp hfsub.2)
  have hrun_p : ∀ x : C.El, runFn (p x) = f x := fun x => by
    have hx : C.pr p.src x ∈ p.src.full := C.pr_mem p.src x
    have hpx : p (C.pr p.src x) = p x := C.src_rule p.good x
    have h1 : p (e.surj (C.pr_mem p.tgt (p x))).choose = p (C.pr p.src x) := by
      rw [heq, hpx, C.pr_self p.tgt (C.tgt_rule p.good x)]
    have h2 := hwell _ _ (hmem (p x)) hx h1
    have hfx : f (C.pr p.src x) = f x := by rw [← s]; exact C.src_rule f.good x
    exact h2.trans hfx
  let runHom : C.El →+ C.El :=
    { toFun := runFn
      map_zero' := by
        have hz : runFn (p 0) = f 0 := hrun_p 0
        rw [map_zero, map_zero] at hz
        exact hz
      map_add' := fun y₁ y₂ => by
        obtain ⟨x₁, _, hx₁⟩ := e.surj (C.pr_mem p.tgt y₁)
        obtain ⟨x₂, _, hx₂⟩ := e.surj (C.pr_mem p.tgt y₂)
        have h1 : runFn (C.pr p.tgt y₁) = runFn y₁ := by
          apply hwell _ _ (hmem _) (hmem _)
          rw [heq, heq, C.pr_self p.tgt (C.pr_mem p.tgt y₁)]
        have h2 : runFn (C.pr p.tgt y₂) = runFn y₂ := by
          apply hwell _ _ (hmem _) (hmem _)
          rw [heq, heq, C.pr_self p.tgt (C.pr_mem p.tgt y₂)]
        have h12 : runFn (C.pr p.tgt (y₁ + y₂)) = runFn (y₁ + y₂) := by
          apply hwell _ _ (hmem _) (hmem _)
          rw [heq, heq, C.pr_self p.tgt (C.pr_mem p.tgt (y₁ + y₂))]
        rw [← h12, map_add, ← hx₁, ← hx₂, ← map_add, hrun_p, map_add,
          ← hrun_p x₁, ← hrun_p x₂, hx₁, hx₂, h1, h2] }
  have hsrc : ∀ y, runHom (C.pr p.tgt y) = runHom y := fun y => by
    apply hwell _ _ (hmem _) (hmem _)
    rw [heq, heq, C.pr_self p.tgt (C.pr_mem p.tgt y)]
  have htgt : ∀ y, runHom y ∈ C.fiber f.tgt := fun y => C.tgt_rule f.good _
  have hgood : runHom ∈ C.arrows p.tgt f.tgt := by
    apply C.graph_rule p.tgt f.tgt runHom hsrc htgt
    have hgr_eq : (C.fiber p.tgt).map (C.inl p.tgt f.tgt + (C.inr p.tgt f.tgt).comp runHom) =
        (p.pair f).im.sg := by
      ext z
      simp only [AddSubgroup.mem_map, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, hx, hpx⟩ := e.surj hy
        refine ⟨x, hx, ?_⟩
        rw [arr_pair_apply s.symm]
        change C.inl p.tgt f.tgt (p x) + C.inr p.tgt f.tgt (f x) =
          C.inl p.tgt f.tgt y + C.inr p.tgt f.tgt (runHom y)
        rw [hpx]
        have : runHom (p x) = f x := hrun_p x
        rw [hpx] at this
        rw [this]
      · rintro ⟨x, _, rfl⟩
        refine ⟨p x, C.tgt_rule p.good x, ?_⟩
        rw [arr_pair_apply s.symm]
        change C.inl p.tgt f.tgt (p x) + C.inr p.tgt f.tgt (runHom (p x)) =
          C.inl p.tgt f.tgt (p x) + C.inr p.tgt f.tgt (f x)
        have : runHom (p x) = f x := hrun_p x
        rw [this]
    rw [hgr_eq]
    exact (p.pair f).im.adm
  let g : C.Arr := { src := p.tgt, tgt := f.tgt, run := runHom, good := hgood }
  refine ⟨g, ⟨rfl, rfl⟩, arr_ext s.symm rfl fun x _ => ?_⟩
  rw [Arr.comp_apply]
  exact hrun_p x

lemma arr_ker_le_ker_comp (g f : C.Arr) : f.ker ≤ (g.comp f).ker := by
  intro x hx
  change x ∈ f.comap ⊥ at hx
  rw [Arr.mem_comap] at hx
  change x ∈ (g.comp f).comap ⊥
  rw [Arr.mem_comap]
  refine ⟨hx.1, Cut.mem_bot.mpr ?_⟩
  change g (f x) = 0
  rw [Cut.mem_bot.mp hx.2, map_zero]

lemma epi_of_comp {g f : C.Arr} (h : (g.comp f).Epi) : g.Epi := by
  have h1 : g.tgt.full = (g.comp f).im := by
    have := h.im
    rw [Arr.tgt_comp] at this
    exact this.symm
  exact le_antisymm g.im_le_full (h1.le.trans (Arr.im_comp_le_im g f))

lemma mono_of_left_inv {f g : C.Arr} (h : g.comp f = f.src.id) : f.Mono := by
  apply le_bot_iff.mp
  calc f.ker ≤ (g.comp f).ker := arr_ker_le_ker_comp g f
    _ = f.src.id.ker := by rw [h]
    _ = ⊥ := Ob.ker_id f.src

lemma epi_of_right_inv {f g : C.Arr} (h : f.comp g = f.tgt.id) : f.Epi := by
  have hi : (f.comp g).Epi := by rw [h]; exact (iso_id f.tgt).2
  exact epi_of_comp hi

lemma epi_comap_inj {p : C.Arr} (e : p.Epi) {U V : C.Cut}
    (hu : U ≤ p.tgt.full) (hv : V ≤ p.tgt.full) :
    p.comap U = p.comap V ↔ U = V := by
  constructor
  · intro h
    have h1 : p.map (p.comap U) = U := by
      rw [Arr.map_comap, e.im, inf_eq_right.mpr hu]
    have h2 : p.map (p.comap V) = V := by
      rw [Arr.map_comap, e.im, inf_eq_right.mpr hv]
    rw [← h1, h, h2]
  · intro h; rw [h]

lemma mono_comap_map {f : C.Arr} (m : f.Mono) {U : C.Cut} (hu : U ≤ f.src.full) :
    f.comap (f.map U) = U := by
  apply le_antisymm
  · intro x hx
    rw [Arr.mem_comap] at hx
    obtain ⟨hxf, y, hy, hfy⟩ := hx
    have hsub : x - y ∈ f.ker := by
      change x - y ∈ f.comap ⊥
      rw [Arr.mem_comap]
      exact ⟨f.src.full.sg.sub_mem hxf (hu hy), Cut.mem_bot.mpr (by rw [map_sub, hfy, sub_self])⟩
    have h0 : x - y = 0 := Cut.mem_bot.mp (m.le hsub)
    rwa [sub_eq_zero.mp h0]
  · exact (Arr.map_le_iff_le_comap hu).mp le_rfl

lemma arr_comp_zero {f : C.Arr} {X Y : C.Ob} (hf : f.src = Y) :
    f.comp (X.zero Y) = X.zero f.tgt := by
  refine arr_ext rfl rfl fun x _ => ?_
  rw [Arr.comp_apply, Ob.zero_apply, Ob.zero_apply, map_zero]

variable [C.Coker]

def quotMap (f : C.Arr) (U V : C.Cut) : C.Arr :=
  if h : (f.src.proj U).ker ≤ ((f.tgt.proj V).comp f).ker then
    (exists_eq_comp_of_epi (Ob.epi_proj f.src U)
      ((Arr.src_comp _ _).trans (Ob.src_proj f.src U).symm) h).choose
  else
    (f.src.quot U).zero (f.tgt.quot V)

lemma quotMap_on (f : C.Arr) (U V : C.Cut) :
    (quotMap f U V).On (f.src.quot U) (f.tgt.quot V) := by
  unfold quotMap
  split_ifs with h
  · exact (exists_eq_comp_of_epi (Ob.epi_proj f.src U)
      ((Arr.src_comp _ _).trans (Ob.src_proj f.src U).symm) h).choose_spec.1
  · exact ⟨rfl, rfl⟩

lemma quotMap_proj {f : C.Arr} {U V : C.Cut} (h : f.map U ≤ V) :
    (quotMap f U V).comp (f.src.proj U) = (f.tgt.proj V).comp f := by
  have hker : (f.src.proj U).ker ≤ ((f.tgt.proj V).comp f).ker := by
    rw [Ob.ker_proj_inf, Arr.ker_comp (Ob.src_proj f.tgt V).symm, Ob.ker_proj_inf]
    rw [← Arr.map_le_iff_le_comap inf_le_right]
    exact le_inf ((f.map_mono inf_le_left).trans h) ((f.map_le_im _).trans f.im_le_full)
  unfold quotMap
  simp only [hker, ↓reduceDIte]
  exact (exists_eq_comp_of_epi (Ob.epi_proj f.src U)
    ((Arr.src_comp _ _).trans (Ob.src_proj f.src U).symm) hker).choose_spec.2

lemma mono_quotMap {f : C.Arr} {U V : C.Cut}
    (hU : U ≤ f.src.full) (hV : V ≤ f.tgt.full) (hc : f.comap V = U) :
    (quotMap f U V).Mono := by
  have hmap : f.map U ≤ V := (Arr.map_le_iff_le_comap hU).mpr hc.ge
  have hp := quotMap_proj hmap
  have hqon := quotMap_on f U V
  have h1 : (f.src.proj U).comap (quotMap f U V).ker = (f.src.proj U).comap ⊥ := by
    rw [← Arr.ker_comp (by rw [Ob.tgt_proj, hqon.src]), hp,
      Arr.ker_comp (Ob.src_proj f.tgt V).symm, Ob.ker_proj hV, hc]
    change U = (f.src.proj U).ker
    rw [Ob.ker_proj hU]
  exact (epi_comap_inj (Ob.epi_proj f.src U)
    ((quotMap f U V).ker_le_full.trans (congrArg Ob.full hqon.src).le) bot_le).mp h1

end FactorQuot

/-! ## Subsystems, quotients, markers, and descent -/

section Descend

variable {J : Type} {C C' : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B H K : HMat ℕ} {p q r : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

def WallSubsys (W : WallRep C J) (D : WallDom) (U : HMat ℕ → C.Cut) : Prop :=
  (∀ ⦃A⦄, D.Valid A → U A ≤ (W.X A).full) ∧
  (∀ ⦃A⦄ ⦃p : Wall J⦄, D.Valid A → D.Step p → (W.d p A).map (U A) ≤ U (A + p.wt))

def WallQuot [C.Coker] (W : WallRep C J) (U : HMat ℕ → C.Cut) : WallRep C J where
  X A := (W.X A).quot (U A)
  d p A := quotMap (W.d p A) (U A) (U (A + p.wt))

def WallMarkTyped (W : WallRep C J) (D : WallDom) (P : HMat ℕ → Prop) (m : MarkMap T C) : Prop :=
  ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H → (m H A s).On (W.X A) (W.X (A + H))

lemma WallMarkLaws.typed (l : W.MarkLaws D P m) : WallMarkTyped W D P m :=
  fun _ _ _ hA hH hs => l.on hA hH hs

def MarkMap.shift (m : MarkMap T C) (B : HMat ℕ) : MarkMap T C :=
  fun H A s => m H (B + A) s

lemma MarkMap.shift_zero (m : MarkMap T C) : MarkMap.shift m 0 = m := by
  funext H A s; simp [MarkMap.shift]

lemma WallMarkLaws.markHom (ml : W.MarkLaws D P m) (hH : P H) {s : T.A} (hs : s ∈ T.H H) :
    W.Hom D (W.shift H) (fun A => m H A s) where
  on {A} hA := by
    change (m H A s).On (W.X A) (W.X (H + A))
    rw [add_comm]; exact ml.on hA hH hs
  comm {A p} hA hp := by
    change (m H (A + p.wt) s).comp (W.d p A) = (W.d p (H + A)).comp (m H A s)
    rw [add_comm H A]; exact ml.comm hA hH hs hp

lemma WallMarkLaws.shift {B : HMat ℕ} (ml : W.MarkLaws D' P m)
    (hs : ∀ ⦃A⦄, D.Valid A → D'.Valid (B + A))
    (hstep : ∀ ⦃p : Wall J⦄, D.Step p → D'.Step p) :
    (W.shift B).MarkLaws D P (MarkMap.shift m B) where
  on {A H s} hA hH hs' := by
    change (m H (B + A) s).On (W.X (B + A)) (W.X (B + (A + H)))
    rw [← add_assoc]; exact ml.on (hs hA) hH hs'
  one {A} hA := ml.one (hs hA)
  add {A H s t} hA hH hs' ht := ml.add (hs hA) hH hs' ht
  mul {A H K s t} hA hH hK hs' ht := by
    change m (H + K) (B + A) (t * s) = (m K (B + (A + H)) t).comp (m H (B + A) s)
    rw [← add_assoc]; exact ml.mul (hs hA) hH hK hs' ht
  comm {A H s p} hA hH hs' hp := by
    change (m H (B + (A + p.wt)) s).comp (W.d p (B + A)) =
      (W.d p (B + (A + H))).comp (m H (B + A) s)
    rw [← add_assoc, ← add_assoc]; exact ml.comm (hs hA) hH hs' (hstep hp)

lemma WallCover.shift {B : HMat ℕ} (cv : W.Cover D')
    (hs : ∀ ⦃A⦄, D.Valid A → D'.Valid (B + A))
    (hstep : ∀ ⦃p : Wall J⦄, D.Step p → D'.Step p) :
    (W.shift B).Cover D := by
  intro A p q hA hp hq alt nz
  change (W.d q (B + (A + p.wt))).im ⊔ (W.d p (B + (A + q.wt))).im =
    (W.X (B + (A + p.wt + q.wt))).full
  rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
  exact cv (hs hA) (hstep hp) (hstep hq) alt nz

lemma WallMarkCover.shift {B : HMat ℕ} (mc : W.MarkCover D' P m)
    (hs : ∀ ⦃A⦄, D.Valid A → D'.Valid (B + A)) :
    (W.shift B).MarkCover D P (MarkMap.shift m B) := by
  intro A H s t hA hH hS hp nz
  change (m H (B + (A + H)) t).im ⊔ (m H (B + (A + H)) s).im =
    (W.X (B + (A + H + H))).full
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  exact mc (hs hA) hH hS hp nz

lemma WallMarkLinear.shift [C.Linear KB] {B : HMat ℕ} (ml : W.MarkLinear D' m)
    (hs : ∀ ⦃A⦄, D.Valid A → D'.Valid (B + A)) :
    (W.shift B).MarkLinear D (MarkMap.shift m B) :=
  fun _ hA a => ml (hs hA) a

lemma WallMarkLaws.map (F : C.Map C') [F.Total] (h : W.MarkLaws D P m)
    (dc : D.Closed) (pc : D.MarkClosed P) (hw : WallTyped W D) :
    (W.map F).MarkLaws D P (m.map F) where
  on {A H s} ha hv hu := map_arr_on F (h.on ha hv hu)
  one {A} ha := (congrArg F.arr (h.one ha)).trans (map_arr_idT F _)
  add {A H s t} ha hv hs ht := by
    change F.arr (m H A (s + t)) = F.arr (m H A s) + F.arr (m H A t)
    rw [h.add ha hv hs ht]
    exact map_arr_addT F ⟨(h.on ha hv hs).src.trans (h.on ha hv ht).src.symm,
      (h.on ha hv hs).tgt.trans (h.on ha hv ht).tgt.symm⟩
  mul {A H K s t} ha hv hk hs ht := by
    change F.arr (m (H + K) A (t * s)) = (F.arr (m K (A + H) t)).comp (F.arr (m H A s))
    rw [h.mul ha hv hk hs ht]
    exact map_arr_compT F ((h.on ha hv hs).tgt.trans (h.on (pc.valid ha hv) hk ht).src.symm)
  comm {A H s p} ha hv hs hp := by
    have h1 := map_arr_compT F ((hw ha hp).tgt.trans (h.on (dc.step ha hp) hv hs).src.symm)
    have h2 := map_arr_compT F ((h.on ha hv hs).tgt.trans (hw (pc.valid ha hv) hp).src.symm)
    change (F.arr (m H (A + p.wt) s)).comp (F.arr (W.d p A)) =
      (F.arr (W.d p (A + H))).comp (F.arr (m H A s))
    rw [← h1, ← h2, h.comm ha hv hs hp]

lemma WallMarkCover.map (F : C.Map C') [F.Total] [F.PP] (h : W.MarkCover D P m) :
    (W.map F).MarkCover D P (m.map F) := by
  intro A H s t ha hv hS hp hn
  have nz' : (W.X A).full ≠ ⊥ := fun e => hn (by
    change (F.ob (W.X A)).full = ⊥
    rw [← Map.PP.full (F := F) (W.X A) (Map.Total.all _), e, Map.PP.bot])
  have hmap (g : C.Arr) : (F.arr g).im = Map.PP.cut (F := F) g.im := by
    change (F.arr g).map (F.arr g).src.full = Map.PP.cut (F := F) (g.map g.src.full)
    rw [F.src_arr, ← Map.PP.full (F := F) g.src (Map.Total.all _),
      Map.PP.map (F := F) g g.src.full (Map.Total.all _) (Map.Total.all _) le_rfl]
  change (F.arr (m H (A + H) t)).im ⊔ (F.arr (m H (A + H) s)).im =
    (F.ob (W.X (A + H + H))).full
  rw [hmap, hmap, ← Map.PP.sup (F := F), h ha hv hS hp nz',
    Map.PP.full (F := F) _ (Map.Total.all _)]

lemma WallMarkLinear.map (F : C.Map C') [F.Total] [C.Linear KB] [C'.Linear KB] [F.Linear KB]
    (h : W.MarkLinear D m) : (W.map F).MarkLinear D (m.map F) := by
  intro A ha a
  change F.arr (m 0 A (algebraMap KB T.A a)) = (F.ob (W.X A)).sca a
  rw [h ha]
  exact Map.Linear.sca (F := F) (W.X A) (Map.Total.all _) a

lemma MarkIntertwine.id (t : WallMarkTyped W D P m) :
    m.Intertwine D P m (fun A => (W.X A).id) := by
  intro A H s hA hH hs
  have h := t hA hH hs
  rw [arr_id_comp h.tgt, Arr.comp_id h.src]

lemma MarkIntertwine.trans (h : m.Intertwine D P m' f) (k : m'.Intertwine D P m'' g) :
    m.Intertwine D P m'' (fun A => (g A).comp (f A)) := by
  intro A H s hA hH hs
  rw [Arr.comp_assoc, h hA hH hs, ← Arr.comp_assoc, k hA hH hs, Arr.comp_assoc]

lemma MarkIntertwine.congr (h : m.Intertwine D P m' f) (pc : D.MarkClosed P)
    (e : ∀ ⦃A⦄, D.Valid A → f A = g A) : m.Intertwine D P m' g := by
  intro A H s hA hH hs
  rw [← e (pc.valid hA hH), h hA hH hs, e hA]

lemma MarkIntertwine.map (F : C.Map C') [F.Total] (h : m.Intertwine D P m' f)
    (pc : D.MarkClosed P) (hm : WallMarkTyped W D P m) (hm' : WallMarkTyped W' D P m')
    (hf : ∀ ⦃A⦄, D.Valid A → (f A).On (W.X A) (W'.X A)) :
    (m.map F).Intertwine D P (m'.map F) (fun A => F.arr (f A)) := by
  intro A H s ha hv hs
  have h1 := map_arr_compT F ((hm ha hv hs).tgt.trans (hf (pc.valid ha hv)).src.symm)
  have h2 := map_arr_compT F ((hf ha).tgt.trans (hm' ha hv hs).src.symm)
  change (F.arr (f (A + H))).comp (F.arr (m H A s)) =
    (F.arr (m' H A s)).comp (F.arr (f A))
  rw [← h1, ← h2, h ha hv hs]

lemma WallMarkLaws.zero (h : W.MarkLaws D P m) (hA : D.Valid A) (hH : P H) :
    m H A 0 = (W.X A).zero (W.X (A + H)) := by
  have hz := (T.H H).zero_mem
  have hon := h.on hA hH hz
  refine arr_ext hon.src hon.tgt fun x _ => ?_
  have hadd := Arr.congr_apply (h.add hA hH hz hz) x
  rw [add_zero, Arr.add_apply ⟨rfl, rfl⟩] at hadd
  rw [Ob.zero_apply]
  exact add_eq_left.mp hadd.symm

lemma WallMarkLaws.neg (h : W.MarkLaws D P m) (hA : D.Valid A) (hH : P H) {s : T.A} (hs : s ∈ T.H H) :
    m H A (-s) = -m H A s := by
  have hn := (T.H H).neg_mem hs
  have ha := h.on hA hH hs
  have hb := h.on hA hH hn
  refine arr_ext (hb.src.trans ha.src.symm) (hb.tgt.trans ha.tgt.symm) fun x _ => ?_
  have hadd := Arr.congr_apply (h.add hA hH hn hs) x
  rw [Arr.add_apply ⟨hb.src.trans ha.src.symm, hb.tgt.trans ha.tgt.symm⟩,
    neg_add_cancel, WallMarkLaws.zero h hA hH, Ob.zero_apply] at hadd
  rw [Arr.neg_apply]
  exact eq_neg_of_add_eq_zero_left hadd.symm

lemma tower_one_mem [T.BasicLaws] : (1 : T.A) ∈ T.H 0 := by
  rw [T.H_zero]
  exact Submodule.mem_one.mpr ⟨1, map_one _⟩

lemma tower_scalar_mem [T.BasicLaws] (x : KB) : algebraMap KB T.A x ∈ T.H 0 := by
  rw [T.H_zero]
  exact Submodule.mem_one.mpr ⟨x, rfl⟩

lemma WallMarkLaws.swap (h : W.MarkLaws D P m) (hA : D.Valid A) (hH : P H) (hK : P K)
    {s t : T.A} (hs : s ∈ T.H H) (ht : t ∈ T.H K) :
    (m K (A + H) t).comp (m H A s) = (m H (A + K) s).comp (m K A t) := by
  rw [← h.mul hA hH hK hs ht, ← h.mul hA hK hH ht hs, add_comm H, mul_comm t]

lemma paste {a b c x y u v : C.Arr}
    (h : b.comp x = u.comp a) (k : c.comp y = v.comp b) :
    c.comp (y.comp x) = (v.comp u).comp a := by
  rw [← Arr.comp_assoc, k, Arr.comp_assoc, h, Arr.comp_assoc]

lemma WallRep_laws_test (dc : D.Closed) (t : WallTyped W D)
    (sep : ∀ ⦃A B a b⦄, D.Valid A → D.Valid B →
      a.On (W.X A) (W.X B) → b.On (W.X A) (W.X B) →
      (∀ ⦃V : WallRep C J⦄ ⦃f⦄, V.Laws D → V.Hom D W f → a.comp (f A) = b.comp (f A)) →
      (∀ ⦃V : WallRep C J⦄ ⦃f⦄, V.Laws D → W.Hom D V f → (f B).comp a = (f B).comp b) →
      a = b) :
    W.Laws D where
  on {A p} hA hp := t hA hp
  zero {A p} hA hp e := by
    have e' : A + p.wt = A := by rw [show p.wt = 0 by simp [Wall.wt, e], add_zero]
    apply sep hA hA (by simpa only [e'] using t hA hp) ⟨rfl, rfl⟩
    · intro V f l h
      rw [← h.comm hA hp, l.zero hA hp e, e', Arr.comp_id (h.on hA).src, arr_id_comp (h.on hA).tgt]
    · intro V f l h
      have hc := h.comm hA hp
      rw [l.zero hA hp e, e', arr_id_comp (h.on hA).tgt] at hc
      rw [hc, Arr.comp_id (h.on hA).src]
  add {A p q} hA hp hq ha := by
    have s : D.Step (p + q) := ⟨hp.ray, dc.add hp.scalar hq.scalar, add_nonneg hp.nonneg hq.nonneg⟩
    have b := dc.step hA hp
    have e : A + (p + q).wt = A + p.wt + q.wt := by
      have hwt : (p + q).wt = p.wt + q.wt := by
        change (p.t + q.t) • p.v.sq = p.t • p.v.sq + q.t • q.v.sq
        rw [← ha.1, add_smul]
      rw [hwt, add_assoc]
    refine sep hA (dc.step b hq) (by rw [← e]; exact t hA s)
      ((t b hq).comp (t hA hp)) ?_ ?_
    · intro V f l h
      rw [← h.comm hA s, e, l.add hA hp hq ha]
      exact paste (h.comm hA hp) (h.comm b hq)
    · intro V f l h
      rw [paste (h.comm hA hp) (h.comm b hq), ← e, h.comm hA s, l.add hA hp hq ha]
  comm {A p q} hA hp hq := by
    have b := dc.step hA hp
    have c := dc.step hA hq
    have e : A + p.wt + q.wt = A + q.wt + p.wt := add_right_comm ..
    refine sep hA (dc.step b hq) ((t b hq).comp (t hA hp))
      (by rw [e]; exact (t c hp).comp (t hA hq)) ?_ ?_
    · intro V f l h
      rw [← paste (h.comm hA hp) (h.comm b hq), ← paste (h.comm hA hq) (h.comm c hp), e, l.comm hA hp hq]
    · intro V f l h
      rw [paste (h.comm hA hp) (h.comm b hq), e, paste (h.comm hA hq) (h.comm c hp), l.comm hA hp hq]

lemma WallRep_markLaws_test [T.BasicLaws] (dc : D.Closed) (pc : D.MarkClosed P)
    (t : WallTyped W D) (u : WallMarkTyped W D P m)
    (sep : ∀ ⦃A B a b⦄, D.Valid A → D.Valid B →
      a.On (W.X A) (W.X B) → b.On (W.X A) (W.X B) →
      (∀ ⦃V : WallRep C J⦄ ⦃n f⦄, V.MarkLaws D P n →
        V.Hom D W f → n.Intertwine D P m f → a.comp (f A) = b.comp (f A)) →
      (∀ ⦃V : WallRep C J⦄ ⦃n f⦄, V.MarkLaws D P n →
        W.Hom D V f → m.Intertwine D P n f → (f B).comp a = (f B).comp b) →
      a = b) :
    W.MarkLaws D P m where
  on {A H s} hA hH hs := u hA hH hs
  one {A} hA := by
    refine sep hA hA (by simpa only [add_zero] using u hA pc.zero tower_one_mem) ⟨rfl, rfl⟩ ?_ ?_
    · intro V n f l h i
      rw [← i hA pc.zero tower_one_mem, l.one hA, add_zero, Arr.comp_id (h.on hA).src, arr_id_comp (h.on hA).tgt]
    · intro V n f l h i
      have hc := i hA pc.zero tower_one_mem
      rw [l.one hA, add_zero, arr_id_comp (h.on hA).tgt] at hc
      rw [hc, Arr.comp_id (h.on hA).src]
  add {A H s v} hA hH hs hv := by
    have w := (T.H H).add_mem hs hv
    have us := u hA hH hs
    have uv := u hA hH hv
    have hpar : (m H A s).Par (m H A v) := ⟨us.src.trans uv.src.symm, us.tgt.trans uv.tgt.symm⟩
    refine sep hA (pc.valid hA hH) (u hA hH w) ⟨by rw [Arr.src_add, us.src], by rw [Arr.tgt_add, us.tgt]⟩ ?_ ?_
    · intro V n f l h i
      have ls := l.on hA hH hs
      have lv := l.on hA hH hv
      have hpar' : (n H A s).Par (n H A v) := ⟨ls.src.trans lv.src.symm, ls.tgt.trans lv.tgt.symm⟩
      rw [← i hA hH w, l.add hA hH hs hv, Arr.comp_add _ hpar', Arr.add_comp hpar, i hA hH hs, i hA hH hv]
    · intro V n f l h i
      have ls := l.on hA hH hs
      have lv := l.on hA hH hv
      have hpar' : (n H A s).Par (n H A v) := ⟨ls.src.trans lv.src.symm, ls.tgt.trans lv.tgt.symm⟩
      rw [i hA hH w, l.add hA hH hs hv, Arr.add_comp hpar', Arr.comp_add _ hpar, i hA hH hs, i hA hH hv]
  mul {A H K s v} hA hH hK hs hv := by
    have w : v * s ∈ T.H (H + K) := mul_comm s v ▸ T.mul_mem hs hv
    have a := pc.add hH hK
    have b := pc.valid hA hH
    refine sep hA (pc.valid hA a) (u hA a w)
      (by rw [← add_assoc]; exact (u b hK hv).comp (u hA hH hs)) ?_ ?_
    · intro V n f l h i
      rw [← i hA a w, l.mul hA hH hK hs hv, ← add_assoc]
      exact paste (i hA hH hs) (i b hK hv)
    · intro V n f l h i
      rw [i hA a w, l.mul hA hH hK hs hv, ← add_assoc]
      exact (paste (i hA hH hs) (i b hK hv)).symm
  comm {A H s p} hA hH hs hp := by
    have b := dc.step hA hp
    have c := pc.valid hA hH
    have e : A + p.wt + H = A + H + p.wt := add_right_comm ..
    refine sep hA (pc.valid b hH) ((u b hH hs).comp (t hA hp))
      (by rw [e]; exact (t c hp).comp (u hA hH hs)) ?_ ?_
    · intro V n f l h i
      rw [← paste (h.comm hA hp) (i b hH hs), ← paste (i hA hH hs) (h.comm c hp), e, l.comm hA hH hs hp]
    · intro V n f l h i
      rw [paste (h.comm hA hp) (i b hH hs), e, paste (i hA hH hs) (h.comm c hp), l.comm hA hH hs hp]

lemma WallRep_markLinear_test [T.BasicLaws] [C.Linear KB] (h0 : P 0) (u : WallMarkTyped W D P m)
    (sep : ∀ ⦃A a b⦄, D.Valid A →
      a.On (W.X A) (W.X A) → b.On (W.X A) (W.X A) →
      (∀ ⦃V : WallRep C J⦄ ⦃n f⦄, V.MarkLinear D n →
        V.Hom D W f → n.Intertwine D P m f → a.comp (f A) = b.comp (f A)) →
      (∀ ⦃V : WallRep C J⦄ ⦃n f⦄, V.MarkLinear D n →
        W.Hom D V f → m.Intertwine D P n f → (f A).comp a = (f A).comp b) →
      a = b) :
    W.MarkLinear D m := by
  intro A hA x
  refine sep hA (by simpa only [add_zero] using u hA h0 (tower_scalar_mem x)) ((Linear.scalar x).on _) ?_ ?_
  · intro V n f l h i
    rw [← i hA h0 (tower_scalar_mem x), add_zero, l hA]
    have hnat := (Linear.scalar x).natural (f A)
    rw [(h.on hA).src, (h.on hA).tgt] at hnat
    exact hnat
  · intro V n f l h i
    have hc := i hA h0 (tower_scalar_mem x)
    rw [add_zero, l hA] at hc
    rw [hc]
    have hnat := (Linear.scalar x).natural (f A)
    rw [(h.on hA).src, (h.on hA).tgt] at hnat
    exact hnat.symm

lemma nz_of_epi (h : W.Hom D W' f) (hA : D.Valid A)
    (e : (f A).Epi) (nz : (W'.X A).full ≠ ⊥) : (W.X A).full ≠ ⊥ := by
  intro eq
  apply nz
  have h1 : (f A).map (W.X A).full = (W'.X A).full := by
    rw [← (h.on hA).src, ← (h.on hA).tgt]
    exact e.im
  rw [eq, Arr.map_bot] at h1
  exact h1.symm

lemma fill_cover (h : W.Hom D W' f) (hB : D.Valid B) (e : (f B).Epi)
    {a b a' b' u v : C.Arr}
    (ha : a'.tgt = W'.X B) (hb : b'.tgt = W'.X B)
    (ca : (f B).comp a = a'.comp u) (cb : (f B).comp b = b'.comp v)
    (s : a.im ⊔ b.im = (W.X B).full) :
    a'.im ⊔ b'.im = (W'.X B).full := by
  apply le_antisymm (sup_le (a'.im_le_full.trans (congrArg Ob.full ha).le)
    (b'.im_le_full.trans (congrArg Ob.full hb).le))
  have h1 : (f B).map (W.X B).full = (W'.X B).full := by
    rw [← (h.on hB).src, ← (h.on hB).tgt]; exact e.im
  rw [← h1, ← s, Arr.map_sup, ← Arr.im_comp, ← Arr.im_comp, ca, cb]
  exact sup_le_sup (Arr.im_comp_le_im ..) (Arr.im_comp_le_im ..)

lemma WallRep_cover_test (dc : D.Closed) (t : WallTyped W D)
    (sep : ∀ ⦃A B⦄, D.Valid A → D.Valid B → (W.X A).full ≠ ⊥ →
      ∃ V : WallRep C J, ∃ f, V.Cover D ∧ V.Hom D W f ∧ (f A).Epi ∧ (f B).Epi) :
    W.Cover D := by
  intro A p q hA hp hq ha nz
  have h1 := dc.step hA hp
  have h2 := dc.step hA hq
  have hb := dc.step h1 hq
  obtain ⟨V, f, c, h, ea, eb⟩ := sep hA hb nz
  have e := add_right_comm A p.wt q.wt
  have sq := h.comm h2 hp
  have tq := (t h2 hp).tgt
  rw [← e] at sq tq
  exact fill_cover h hb eb (t h1 hq).tgt tq (h.comm h1 hq) sq (c hA hp hq ha (nz_of_epi h hA ea nz))

lemma WallRep_markCover_test (pc : D.MarkClosed P) (t : WallMarkTyped W D P m)
    (sep : ∀ ⦃A B⦄, D.Valid A → D.Valid B → (W.X A).full ≠ ⊥ →
      ∃ V : WallRep C J, ∃ n f, V.MarkCover D P n ∧ V.Hom D W f ∧
        n.Intertwine D P m f ∧ (f A).Epi ∧ (f B).Epi) :
    W.MarkCover D P m := by
  intro A H s v hA hH hS hp nz
  have h1 := pc.valid hA hH
  have hb := pc.valid h1 hH
  obtain ⟨V, n, f, c, h, i, ea, eb⟩ := sep hA hb nz
  exact fill_cover h hb eb (t h1 hH hp.right).tgt (t h1 hH hp.left).tgt
    (i h1 hH hp.right) (i h1 hH hp.left) (c hA hH hS hp (nz_of_epi h hA ea nz))

lemma WallHom.laws_epi (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi)
    (dc : D.Closed) (t : WallTyped W' D) (l : W.Laws D) : W'.Laws D := by
  apply WallRep_laws_test dc t
  intro A B a b hA _ ta tb ep _
  exact (e hA).cancel ((h.on hA).tgt.trans ta.src.symm) ((h.on hA).tgt.trans tb.src.symm) (ep l h)

lemma WallHom.cover_epi (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi)
    (dc : D.Closed) (t : WallTyped W' D) (c : W.Cover D) : W'.Cover D :=
  WallRep_cover_test dc t fun _ _ a b _ => ⟨_, _, c, h, e a, e b⟩

lemma WallHom.markLaws_epi [T.BasicLaws] (h : W.Hom D W' f)
    (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi) (i : m.Intertwine D P m' f)
    (dc : D.Closed) (pc : D.MarkClosed P)
    (t : WallTyped W' D) (u : WallMarkTyped W' D P m') (l : W.MarkLaws D P m) :
    W'.MarkLaws D P m' := by
  apply WallRep_markLaws_test dc pc t u
  intro A B a b hA _ ta tb ep _
  exact (e hA).cancel ((h.on hA).tgt.trans ta.src.symm) ((h.on hA).tgt.trans tb.src.symm) (ep l h i)

lemma WallHom.markCover_epi (h : W.Hom D W' f) (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi)
    (i : m.Intertwine D P m' f) (pc : D.MarkClosed P) (u : WallMarkTyped W' D P m')
    (c : W.MarkCover D P m) : W'.MarkCover D P m' :=
  WallRep_markCover_test pc u fun _ _ a b _ => ⟨_, _, _, c, h, i, e a, e b⟩

lemma WallHom.markLinear_epi [T.BasicLaws] [C.Linear KB] (h : W.Hom D W' f)
    (e : ∀ ⦃A⦄, D.Valid A → (f A).Epi) (i : m.Intertwine D P m' f)
    (h0 : P 0) (u : WallMarkTyped W' D P m') (l : W.MarkLinear D m) :
    W'.MarkLinear D m' := by
  apply WallRep_markLinear_test h0 u
  intro A a b hA ta tb ep _
  exact (e hA).cancel ((h.on hA).tgt.trans ta.src.symm) ((h.on hA).tgt.trans tb.src.symm) (ep l h i)

lemma WallIso.laws (h : W.Iso D W' f) (dc : D.Closed) (t : WallTyped W' D) (l : W.Laws D) :
    W'.Laws D := WallHom.laws_epi h.toHom (fun _ hA => (h.iso hA).2) dc t l

lemma WallIso.cover (h : W.Iso D W' f) (dc : D.Closed) (t : WallTyped W' D) (c : W.Cover D) :
    W'.Cover D := WallHom.cover_epi h.toHom (fun _ hA => (h.iso hA).2) dc t c

lemma WallIso.markLaws [T.BasicLaws] (h : W.Iso D W' f) (i : m.Intertwine D P m' f)
    (dc : D.Closed) (pc : D.MarkClosed P)
    (t : WallTyped W' D) (u : WallMarkTyped W' D P m') (l : W.MarkLaws D P m) :
    W'.MarkLaws D P m' := WallHom.markLaws_epi h.toHom (fun _ hA => (h.iso hA).2) i dc pc t u l

lemma WallIso.markCover (h : W.Iso D W' f) (i : m.Intertwine D P m' f)
    (pc : D.MarkClosed P) (u : WallMarkTyped W' D P m') (c : W.MarkCover D P m) :
    W'.MarkCover D P m' := WallHom.markCover_epi h.toHom (fun _ hA => (h.iso hA).2) i pc u c

lemma WallIso.markLinear [T.BasicLaws] [C.Linear KB] (h : W.Iso D W' f)
    (i : m.Intertwine D P m' f) (h0 : P 0) (u : WallMarkTyped W' D P m') (l : W.MarkLinear D m) :
    W'.MarkLinear D m' := WallHom.markLinear_epi h.toHom (fun _ hA => (h.iso hA).2) i h0 u l

lemma WallIso.map (F : C.Map C') [F.Total] (h : W.Iso D W' f)
    (dc : D.Closed) (hw : WallTyped W D) (hw' : WallTyped W' D) :
    (W.map F).Iso D (W'.map F) (fun A => F.arr (f A)) where
  toHom := WallHom.map F h.toHom dc hw hw'
  iso ha := map_iso_arrT F (h.iso ha)

lemma WallIso.inverts (i : W.Iso D W' f) (dc : D.Closed) (hp : D.Step p)
    (t : WallTyped W D) (t' : WallTyped W' D) (v : W.Inverts D p) :
    W'.Inverts D p := by
  intro A hA
  have a := i.on hA
  have b := i.on (dc.step hA hp)
  have c := t hA hp
  have d := t' hA hp
  have h1 : ((f (A + p.wt)).comp (W.d p A)).Iso :=
    (i.iso (dc.step hA hp)).comp (v hA) (c.tgt.trans b.src.symm)
  have h2 : (((f (A + p.wt)).comp (W.d p A)).comp (arrInv (f A))).Iso :=
    h1.comp (iso_inv (i.iso hA)) (by rw [arrInv_tgt, Arr.src_comp, a.src, c.src])
  rw [i.comm hA hp, Arr.comp_assoc, iso_comp_inv (i.iso hA),
    Arr.comp_id (by rw [d.src, a.tgt])] at h2
  exact h2

lemma WallIso.kills (i : W.Iso D W' f) (dc : D.Closed) (hp : D.Step p)
    (t : WallTyped W D) (t' : WallTyped W' D) (k : W.Kills D p) :
    W'.Kills D p where
  zero {A} hA := (arr_eq_zero_iff_im (t' hA hp)).mpr (by
    have h1 : W'.im p (A + p.wt) = (W'.d p A).im := by
      unfold WallRep.im WallRep.into; rw [add_sub_cancel_right]
    rw [← h1, ← WallHom.map_im i.toHom dc t' (dc.step hA hp) hp (i.iso (dc.back (dc.step hA hp) hp)).2,
      WallKills.im_bot k dc hp (dc.step hA hp), Arr.map_bot])
  alt hq alt := WallIso.inverts i dc hq t t' (k.alt hq alt)

lemma WallLaws.im_subsys (l : W.Laws D) (dc : D.Closed) (hp : D.Step p) :
    WallSubsys W D (W.im p) := by
  refine ⟨fun _ hA => l.im_le dc hA hp, fun _ _ hA hq => ?_⟩
  unfold WallRep.im WallRep.into
  rw [← Arr.im_comp]
  have hc := l.comm (dc.back hA hp) hp hq
  rw [sub_add_cancel, sub_add_eq_add_sub] at hc
  rw [hc]
  exact Arr.im_comp_le_im _ _

lemma WallKills.mono (k : W.Kills D p) (dc : D.Closed) (l : W.Laws D)
    (hp : D.Step p) (hq : D.Step q) (ha : p.Same q) (hle : p.t ≤ q.t) :
    W.Kills D q where
  zero {A} hA := (arr_eq_zero_iff_im (l.on hA hq)).mpr (by
    let r : Wall J := ⟨p.v, p.j, q.t - p.t⟩
    have hr : D.Step r := ⟨hp.ray, dc.sub hq.scalar hp.scalar, sub_nonneg.mpr hle⟩
    have hadd : r + p = q := by
      cases p; cases q
      obtain ⟨rfl, rfl⟩ := ha
      change (⟨_, _, _⟩ : Wall J) = ⟨_, _, _⟩
      simp [r, sub_add_cancel]
    have hsame : r.Same p := ⟨rfl, rfl⟩
    have hcomp := l.add hA hr hp hsame
    rw [hadd] at hcomp
    have hzero := k.zero (dc.step hA hr)
    rw [hcomp, hzero, arr_zero_comp]
    exact Ob.im_zero _ _)
  alt hr alt := k.alt hr ⟨ha.1.trans alt.1, ne_of_eq_of_ne ha.2 alt.2⟩

end Descend

/-! ## Stationary cocones and stabilization -/

section Stab

variable {J : Type} {C : Sheet} {W V Z : WallRep C J} {D : WallDom}
  {A B H : HMat ℕ} {p q r : Wall J} {f g : HMat ℕ → C.Arr}
  {x z : ℕ → HMat ℕ → C.Arr} {Y : HMat ℕ → C.Ob}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C}

structure Cocone (X : ℕ → C.Ob) (d : ℕ → C.Arr) (Y : C.Ob) (x : ℕ → C.Arr) : Prop where
  on (n) : (x n).On (X n) Y
  comm (n) : (x (n + 1)).comp (d n) = x n

lemma down_nat {Q : ℕ → Prop} (h : ∀ n, Q (n + 1) → Q n)
    {n k : ℕ} (le : n ≤ k) : Q k → Q n := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun hm => ih (h _ hm)

lemma Cocone.restrict {X : ℕ → C.Ob} {d : ℕ → C.Arr} {Y Z : C.Ob} {x z : ℕ → C.Arr}
    (cx : Cocone X d Y x) (cz : Cocone X d Z z)
    {n k : ℕ} (le : n ≤ k) {a : C.Arr} (h : a.comp (x k) = z k) :
    a.comp (x n) = z n :=
  down_nat (Q := fun j => a.comp (x j) = z j)
    (fun j e => by rw [← cx.comm j, ← Arr.comp_assoc, e, cz.comm]) le h

lemma Cocone.factor {X : ℕ → C.Ob} {d : ℕ → C.Arr} {Y Z : C.Ob} {x z : ℕ → C.Arr}
    (cx : Cocone X d Y x) (cz : Cocone X d Z z)
    (epi : ∀ᶠ n in atTop, (x n).Epi)
    (ker : ∀ᶠ n in atTop, (x n).ker ≤ (z n).ker) :
    ∃ a : C.Arr, a.On Y Z ∧ ∀ n, a.comp (x n) = z n := by
  have h : ∀ᶠ n in atTop, ∃ a : C.Arr, a.On Y Z ∧ a.comp (x n) = z n := by
    filter_upwards [epi, ker] with n e k
    obtain ⟨a, ta, ea⟩ := exists_eq_comp_of_epi e ((cz.on n).src.trans (cx.on n).src.symm) k
    exact ⟨a, ⟨(cx.on n).tgt ▸ ta.src, (cz.on n).tgt ▸ ta.tgt⟩, ea⟩
  obtain ⟨N, e, a, ta, ea⟩ := (epi.and h).exists
  refine ⟨a, ta, fun n => ?_⟩
  obtain ⟨k, le, b, tb, eb⟩ := ((eventually_ge_atTop (max N n)).and h).exists
  have eq : a = b := e.cancel ((cx.on N).tgt.trans ta.src.symm) ((cx.on N).tgt.trans tb.src.symm)
    (ea.trans (cx.restrict cz (le_of_max_le_left le) eb).symm)
  rw [eq]
  exact cx.restrict cz (le_of_max_le_right le) eb

lemma Cocone.mono {X : ℕ → C.Ob} {d : ℕ → C.Arr} {Y : C.Ob} {x : ℕ → C.Arr}
    (cx : Cocone X d Y x) (td : ∀ n, (d n).On (X n) (X (n + 1)))
    (md : ∀ n, (d n).Mono) (mx : ∀ᶠ n in atTop, (x n).Mono) (n : ℕ) : (x n).Mono := by
  obtain ⟨k, le, hm⟩ := ((eventually_ge_atTop n).and mx).exists
  refine down_nat (Q := fun j => (x j).Mono) ?_ le hm
  intro j h
  rw [← cx.comm j]
  exact h.comp (md j) ((td j).tgt.trans (cx.on (j + 1)).src.symm)

lemma Cocone.build {X : ℕ → C.Ob} {d : ℕ → C.Arr}
    (td : ∀ n, (d n).On (X n) (X (n + 1))) (N : ℕ) (hi : ∀ n ≥ N, (d n).Iso) :
    ∃ Y x, Cocone X d Y x ∧ ∀ n ≥ N, (x n).Iso := by
  induction N generalizing X d with
  | zero =>
    let x : ℕ → C.Arr := Nat.rec (X 0).id (fun n u => u.comp (arrInv (d n)))
    have t (n : ℕ) : (x n).On (X n) (X 0) := by
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih => exact ih.comp (arrInv_on (td n))
    refine ⟨X 0, x, ⟨t, ?_⟩, ?_⟩
    · intro n
      change ((x n).comp (arrInv (d n))).comp (d n) = x n
      rw [Arr.comp_assoc, iso_inv_comp (hi n (Nat.zero_le n)),
        Arr.comp_id ((t n).src.trans (td n).src.symm)]
    · intro n
      induction n with
      | zero => exact fun _ => iso_id _
      | succ n ih =>
        exact fun _ => (ih (Nat.zero_le n)).comp (iso_inv (hi n (Nat.zero_le n)))
          (by rw [arrInv_tgt, (td n).src, (t n).src])
  | succ N ih =>
    obtain ⟨Y, x, c, i⟩ := ih (X := fun n => X (n + 1)) (d := fun n => d (n + 1))
      (fun n => td (n + 1)) (fun n hn => hi _ (Nat.succ_le_succ hn))
    refine ⟨Y, fun n => Nat.casesOn n ((x 0).comp (d 0)) x, ⟨?_, ?_⟩, ?_⟩
    · rintro (_ | n)
      · exact (c.on 0).comp (td 0)
      · exact c.on n
    · rintro (_ | n)
      · rfl
      · exact c.comm n
    · rintro (_ | n) le
      · exact (Nat.not_succ_le_zero _ le).elim
      · exact i n (Nat.le_of_succ_le_succ le)

lemma Cocone.build_eventually {X : ℕ → C.Ob} {d : ℕ → C.Arr}
    (td : ∀ n, (d n).On (X n) (X (n + 1))) (hi : ∀ᶠ n in atTop, (d n).Iso) :
    ∃ Y x, Cocone X d Y x ∧ ∀ᶠ n in atTop, (x n).Iso := by
  obtain ⟨N, h⟩ := eventually_atTop.mp hi
  obtain ⟨Y, x, c, i⟩ := Cocone.build td N h
  exact ⟨_, _, c, (eventually_ge_atTop N).mono i⟩

def stage (r : Wall J) (A : HMat ℕ) (n : ℕ) : HMat ℕ :=
  n • r.wt + A

lemma stage_zero (r : Wall J) (A : HMat ℕ) : stage r A 0 = A := by simp [stage]

lemma stage_add (r : Wall J) (A B : HMat ℕ) (n : ℕ) :
    stage r (A + B) n = stage r A n + B := (add_assoc ..).symm

lemma stage_succ (r : Wall J) (A : HMat ℕ) (n : ℕ) :
    stage r A (n + 1) = stage r A n + r.wt := by
  unfold stage; rw [succ_nsmul, add_right_comm]

lemma stage_valid (dc : D.Closed) (hr : D.Step r) (hA : D.Valid A) (n : ℕ) :
    D.Valid (stage r A n) := by
  unfold stage
  rw [add_comm]
  have h1 : D.Valid (A + (n : ℝ) • r.wt) := by
    have : (n : ℝ) • r.wt = ((n : ℝ) * r.t) • r.v.sq := by
      unfold Wall.wt; rw [smul_smul]
    rw [this]
    have hns : D.Scalar ((n : ℝ) * r.t) := by
      have := dc.nsmul hr.scalar n
      rwa [nsmul_eq_mul] at this
    exact dc.step' hA hr.ray hns
  rwa [Nat.cast_smul_eq_nsmul] at h1

lemma stage_d_on (dc : D.Closed) (hr : D.Step r) (t : WallTyped W D)
    (hA : D.Valid A) (n : ℕ) :
    (W.d r (stage r A n)).On (W.X (stage r A n)) (W.X (stage r A (n + 1))) := by
  rw [stage_succ]; exact t (stage_valid dc hr hA n) hr

structure Cones (W : WallRep C J) (D : WallDom) (r : Wall J)
    (Y : HMat ℕ → C.Ob) (x : ℕ → HMat ℕ → C.Arr) : Prop where
  cone {A : HMat ℕ} : D.Valid A →
    Cocone (fun n => W.X (stage r A n)) (fun n => W.d r (stage r A n)) (Y A) (fun n => x n A)

lemma Cones.on (h : Cones W D r Y x) (hA : D.Valid A) (n : ℕ) :
    (x n A).On (W.X (stage r A n)) (Y A) := (h.cone hA).on n

structure Natural (W : WallRep C J) (D : WallDom) (r : Wall J)
    (V : WallRep C J) (x : ℕ → HMat ℕ → C.Arr) : Prop extends Cones W D r V.X x where
  typed : WallTyped V D
  comm {A : HMat ℕ} {p : Wall J} : D.Valid A → D.Step p → ∀ n,
    (x n (A + p.wt)).comp (W.d p (stage r A n)) = (V.d p A).comp (x n A)

structure Resolution (W : WallRep C J) (D : WallDom) (r : Wall J)
    (V : WallRep C J) (x : ℕ → HMat ℕ → C.Arr) : Prop extends Natural W D r V x where
  dc : D.Closed
  hr : D.Step r
  epi {A : HMat ℕ} : D.Valid A → ∀ᶠ n in atTop, (x n A).Epi

lemma Cones.descend (h : Cones W D r Y x) (dc : D.Closed) (hr : D.Step r)
    (hf : W.Hom D (W.shift H) f) (hA : D.Valid A) (hB : D.Valid (A + H))
    (epi : ∀ᶠ n in atTop, (x n A).Epi)
    (ker : ∀ᶠ n in atTop, (f (stage r A n)).map (x n A).ker ≤ (x n (A + H)).ker) :
    ∃ b : C.Arr, b.On (Y A) (Y (A + H)) ∧
      ∀ n, (x n (A + H)).comp (f (stage r A n)) = b.comp (x n A) := by
  have eq (n) : H + stage r A n = stage r (A + H) n := by rw [stage_add, add_comm]
  have t (n) : (f (stage r A n)).On (W.X (stage r A n)) (W.X (stage r (A + H) n)) := by
    have h1 := hf.on (stage_valid dc hr hA n)
    change (f (stage r A n)).On (W.X (stage r A n)) (W.X (H + stage r A n)) at h1
    rwa [eq] at h1
  have cz : Cocone (fun n => W.X (stage r A n)) (fun n => W.d r (stage r A n))
      (Y (A + H)) (fun n => (x n (A + H)).comp (f (stage r A n))) := by
    refine ⟨fun n => (h.on hB n).comp (t n), fun n => ?_⟩
    rw [Arr.comp_assoc, stage_succ, hf.comm (stage_valid dc hr hA n) hr]
    change (x (n + 1) (A + H)).comp ((W.d r (H + stage r A n)).comp (f (stage r A n))) = _
    rw [eq, ← Arr.comp_assoc, (h.cone hB).comm n]
  have k : ∀ᶠ n in atTop, (x n A).ker ≤ ((x n (A + H)).comp (f (stage r A n))).ker := by
    filter_upwards [ker] with n kn
    rw [Arr.ker_comp ((t n).tgt.trans (h.on hB n).src.symm),
      ← Arr.map_le_iff_le_comap ((x n A).ker_le_full.trans
        (congrArg Ob.full ((h.on hA n).src.trans (t n).src.symm)).le)]
    exact kn
  obtain ⟨b, tb, eb⟩ := (h.cone hA).factor cz epi k
  exact ⟨b, tb, fun n => (eb n).symm⟩

lemma Natural.hom (h : Natural W D r V x) (n : ℕ) :
    (W.shift (n • r.wt)).Hom D V (x n) where
  on {A} hA := h.on hA n
  comm {A p} hA hp := h.comm hA hp n

lemma Natural.initial (h : Natural W D r V x) : W.Hom D V (x 0) := by
  have h0 := h.hom 0
  have heq : W.shift (0 • r.wt) = W := by
    cases W; simp [WallRep.shift]
  rwa [heq] at h0

lemma Resolution.laws (h : Resolution W D r V x) (l : W.Laws D) : V.Laws D := by
  apply WallRep_laws_test h.dc h.typed
  intro A B a b hA _ ta tb ep _
  obtain ⟨n, e⟩ := (h.epi hA).exists
  exact e.cancel ((h.on hA n).tgt.trans ta.src.symm) ((h.on hA n).tgt.trans tb.src.symm)
    (ep (WallLaws.shift l (fun _ hA' => stage_valid h.dc h.hr hA' n) (fun _ hp => hp)) (h.hom n))

lemma Resolution.cover (h : Resolution W D r V x) (cv : W.Cover D) : V.Cover D := by
  apply WallRep_cover_test h.dc h.typed
  intro A B hA hB _
  obtain ⟨n, ea, eb⟩ := ((h.epi hA).and (h.epi hB)).exists
  exact ⟨_, _, WallCover.shift cv (fun _ hA' => stage_valid h.dc h.hr hA' n) (fun _ hp => hp),
    h.hom n, ea, eb⟩

lemma Resolution.factor (h : Resolution W D r V x) (hz : Natural W D r Z z)
    (ker : ∀ ⦃A⦄, D.Valid A → ∀ᶠ n in atTop, (x n A).ker ≤ (z n A).ker) :
    ∃ g, V.Hom D Z g ∧ ∀ ⦃A⦄, D.Valid A → ∀ n, (g A).comp (x n A) = z n A := by
  have : Nonempty C.Arr := ⟨(0 : C.Ob).id⟩
  choose! g tg cg using fun (A) (hA : D.Valid A) =>
    (h.cone hA).factor (hz.cone hA) (h.epi hA) (ker hA)
  refine ⟨g, ⟨fun {A} hA => tg A hA, ?_⟩, fun A => cg A⟩
  intro A p hA hp
  obtain ⟨n, e⟩ := (h.epi hA).exists
  have hx := h.on hA n
  have hga := tg A hA
  have hgb := tg (A + p.wt) (h.dc.step hA hp)
  have hdv := h.typed hA hp
  have hdz := hz.typed hA hp
  apply e.cancel
    (hx.tgt.trans (by rw [Arr.src_comp, hdv.src]))
    (hx.tgt.trans (by rw [Arr.src_comp, hga.src]))
  rw [Arr.comp_assoc, ← h.comm hA hp, ← Arr.comp_assoc, cg _ (h.dc.step hA hp),
    hz.comm hA hp, Arr.comp_assoc, cg _ hA]

lemma Resolution.mark [T.BasicLaws] (h : Resolution W D r V x)
    (pc : D.MarkClosed P) (ml : W.MarkLaws D P m)
    (ker : ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H → ∀ᶠ n in atTop,
      (m H (stage r A n) s).map (x n A).ker ≤ (x n (A + H)).ker) :
    ∃ m', V.MarkLaws D P m' ∧ m.Intertwine D P m' (x 0) ∧
      (W.MarkCover D P m → V.MarkCover D P m') ∧
      (∀ [C.Linear KB], W.MarkLinear D m → V.MarkLinear D m') := by
  have : Nonempty C.Arr := ⟨(0 : C.Ob).id⟩
  choose! m' tm cm using fun (H A s) (hA : D.Valid A) (hH : P H) (hs : s ∈ T.H H) =>
    h.toCones.descend h.dc h.hr (WallMarkLaws.markHom ml hH hs) hA (pc.valid hA hH)
      (h.epi hA) (ker hA hH hs)
  have t : WallMarkTyped V D P m' := fun _ _ _ hA hH hs => tm _ _ _ hA hH hs
  have c (n : ℕ) : (MarkMap.shift m (n • r.wt)).Intertwine D P m' (x n) :=
    fun _ _ _ hA hH hs => cm _ _ _ hA hH hs n
  have c0 : m.Intertwine D P m' (x 0) := by
    have h0 := c 0
    rwa [zero_smul, MarkMap.shift_zero] at h0
  refine ⟨m', ?_, c0, ?_, ?_⟩
  · apply WallRep_markLaws_test h.dc pc h.typed t
    intro A B a b hA _ ta tb ep _
    obtain ⟨n, e⟩ := (h.epi hA).exists
    exact e.cancel ((h.on hA n).tgt.trans ta.src.symm) ((h.on hA n).tgt.trans tb.src.symm)
      (ep (WallMarkLaws.shift ml (fun _ hA' => stage_valid h.dc h.hr hA' n) (fun _ hp => hp))
        (h.hom n) (c n))
  · intro cv
    apply WallRep_markCover_test pc t
    intro A B hA hB _
    obtain ⟨n, ea, eb⟩ := ((h.epi hA).and (h.epi hB)).exists
    exact ⟨_, _, _, WallMarkCover.shift cv (fun _ hA' => stage_valid h.dc h.hr hA' n),
      h.hom n, c n, ea, eb⟩
  · intro _ l
    apply WallRep_markLinear_test pc.zero t
    intro A a b hA ta tb ep _
    obtain ⟨n, e⟩ := (h.epi hA).exists
    exact e.cancel ((h.on hA n).tgt.trans ta.src.symm) ((h.on hA n).tgt.trans tb.src.symm)
      (ep (WallMarkLinear.shift l (fun _ hA' => stage_valid h.dc h.hr hA' n)) (h.hom n) (c n))

lemma Resolution.raise (h : Resolution W D r V x) (hA : D.Valid A) (n : ℕ) :
    (V.d r A).comp (x (n + 1) A) = x n (A + r.wt) := by
  rw [← h.comm hA h.hr, stage_succ, ← stage_add,
    (h.cone (h.dc.step hA h.hr)).comm n]

lemma Resolution.uniq (h : Resolution W D r V x) (t : WallTyped Z D) (i : Z.Inverts D r)
    (hf : V.Hom D Z f) (hg : V.Hom D Z g)
    (e : ∀ ⦃A⦄, D.Valid A → (f A).comp (x 0 A) = (g A).comp (x 0 A)) :
    ∀ ⦃A⦄, D.Valid A → f A = g A := by
  have all (n : ℕ) : ∀ ⦃A⦄, D.Valid A → (f A).comp (x n A) = (g A).comp (x n A) := by
    induction n with
    | zero => exact e
    | succ n ih =>
      intro A hA
      have hfa := hf.on hA
      have hga := hg.on hA
      have hdz := t hA h.hr
      have hxn := h.on hA (n + 1)
      apply (i hA).1.cancel
        (by rw [Arr.tgt_comp, hfa.tgt, hdz.src])
        (by rw [Arr.tgt_comp, hga.tgt, hdz.src])
      rw [← Arr.comp_assoc, ← hf.comm hA h.hr, Arr.comp_assoc, h.raise hA,
        ih (h.dc.step hA h.hr),
        ← Arr.comp_assoc, ← hg.comm hA h.hr, Arr.comp_assoc, h.raise hA]
  intro A hA
  obtain ⟨n, en⟩ := (h.epi hA).exists
  exact en.cancel ((h.on hA n).tgt.trans (hf.on hA).src.symm)
    ((h.on hA n).tgt.trans (hg.on hA).src.symm) (all n hA)

lemma Resolution.zero (h : Resolution W D r V x) (hp : D.Step p)
    (hz : ∀ ⦃A⦄, D.Valid A → W.d p A = (W.X A).zero (W.X (A + p.wt))) (hA : D.Valid A) :
    V.d p A = (V.X A).zero (V.X (A + p.wt)) := by
  obtain ⟨n, e⟩ := (h.epi hA).exists
  have hdv := h.typed hA hp
  have hxa := h.on hA n
  have hxb := h.on (h.dc.step hA hp) n
  rw [stage_add] at hxb
  apply e.cancel (hxa.tgt.trans hdv.src.symm) hxa.tgt
  rw [← h.comm hA hp, hz (stage_valid h.dc h.hr hA n), arr_comp_zero hxb.src, arr_zero_comp,
    hxb.tgt, hxa.src]

lemma Resolution.iso_of_kernel (h : Resolution W D r V x) (t : WallTyped W D)
    (hp : D.Step p) (hA : D.Valid A)
    (event : ∀ᶠ n in atTop, (W.d p (stage r A n)).Iso ∧
      (W.d p (stage r A n)).map (x n A).ker = (x n (A + p.wt)).ker) :
    (V.d p A).Iso := by
  have b := h.dc.step hA hp
  obtain ⟨n, ea, eb, i, k⟩ := ((h.epi hA).and ((h.epi b).and event)).exists
  have hxa := h.on hA n
  have hxb := h.on b n
  rw [stage_add] at hxb
  have hdw := t (stage_valid h.dc h.hr hA n) hp
  have hdv := h.typed hA hp
  constructor
  · change (V.d p A).ker = ⊥
    rw [← epi_comap_inj ea
      ((V.d p A).ker_le_full.trans (congrArg Ob.full (hdv.src.trans hxa.tgt.symm)).le) bot_le,
      ← Arr.ker_comp (hxa.tgt.trans hdv.src.symm), ← h.comm hA hp,
      Arr.ker_comp (hdw.tgt.trans hxb.src.symm), ← k,
      mono_comap_map i.1 ((x n A).ker_le_full.trans
        (congrArg Ob.full (hxa.src.trans hdw.src.symm)).le)]
    rfl
  · have e := eb.comp i.2 (hdw.tgt.trans hxb.src.symm)
    rw [h.comm hA hp] at e
    exact epi_of_comp e

structure Stable (W : WallRep C J) (D : WallDom) (r : Wall J)
    (V : WallRep C J) (x : ℕ → HMat ℕ → C.Arr) : Prop extends Resolution W D r V x where
  iso {A : HMat ℕ} : D.Valid A → ∀ᶠ n in atTop, (x n A).Iso

lemma exists_stable (dc : D.Closed) (hr : D.Step r) (l : W.Laws D)
    (late : ∀ ⦃A⦄, D.Valid A → ∀ᶠ n in atTop, (W.d r (stage r A n)).Iso) :
    ∃ V x, Stable W D r V x := by
  have : Nonempty C.Arr := ⟨(0 : C.Ob).id⟩
  have : Nonempty C.Ob := ⟨0⟩
  choose! Y y c i using fun (A) (hA : D.Valid A) =>
    Cocone.build_eventually (stage_d_on dc hr (WallLaws.typed l) hA) (late hA)
  let x := fun n A => y A n
  have h : Cones W D r Y x := ⟨fun hA => c _ hA⟩
  have epi (A) (hA : D.Valid A) : ∀ᶠ n in atTop, (x n A).Epi :=
    (i A hA).mono fun _ e => e.2
  choose! d td cd using fun (p A) (hA : D.Valid A) (hp : D.Step p) =>
    h.descend dc hr (WallLaws.dHom l hp) hA (dc.step hA hp) (epi A hA)
      ((i A hA).mono fun n e => by
        change (W.d p (stage r A n)).map (y A n).ker ≤ (y (A + p.wt) n).ker
        rw [e.1, Arr.map_bot]; exact bot_le)
  exact ⟨⟨Y, d⟩, x, {
    toCones := h
    typed := fun _ _ hA hp => td _ _ hA hp
    comm := fun hA hp => cd _ _ hA hp
    dc := dc
    hr := hr
    epi := fun hA => epi _ hA
    iso := fun hA => i _ hA
  }⟩

lemma Stable.mono (h : Stable W D r V x) (t : WallTyped W D)
    (hm : ∀ ⦃A⦄, D.Valid A → (W.d r A).Mono) (hA : D.Valid A) (n : ℕ) : (x n A).Mono :=
  (h.cone hA).mono (stage_d_on h.dc h.hr t hA)
    (fun k => hm (stage_valid h.dc h.hr hA k)) ((h.iso hA).mono fun _ i => i.1) n

lemma Stable.iso_step (h : Stable W D r V x) (t : WallTyped W D)
    (hp : D.Step p) (hA : D.Valid A)
    (late : ∀ᶠ n in atTop, (W.d p (stage r A n)).Iso) : (V.d p A).Iso := by
  apply h.toResolution.iso_of_kernel t hp hA
  filter_upwards [late, h.iso hA, h.iso (h.dc.step hA hp)] with n e ia ib
  exact ⟨e, by rw [ia.1, ib.1, Arr.map_bot]⟩

lemma Stable.inverts (h : Stable W D r V x) : V.Inverts D r := by
  intro A hA
  have b := h.dc.step hA h.hr
  obtain ⟨n, i, j⟩ :=
    ((h.iso b).and ((tendsto_add_atTop_nat 1).eventually (h.iso hA))).exists
  change (x (n + 1) A).Iso at j
  have hdv := h.typed hA h.hr
  have hxn := h.on hA (n + 1)
  rw [← h.toResolution.raise hA] at i
  have u := i.comp (iso_inv j) (by rw [arrInv_tgt, Arr.src_comp, hxn.src])
  rw [Arr.comp_assoc, iso_comp_inv j, Arr.comp_id (by rw [hdv.src, hxn.tgt])] at u
  exact u

lemma Stable.initial_iso (h : Stable W D r V x) (hA : D.Valid A)
    (n : ℕ) (i : (x n A).Iso) : (x 0 (stage r A n)).Iso := by
  induction n generalizing A with
  | zero => simpa [stage_zero] using i
  | succ n ih =>
    rw [stage_succ, ← stage_add]
    apply ih (h.dc.step hA h.hr)
    have hdv := h.typed hA h.hr
    have hxn := h.on hA (n + 1)
    rw [← h.toResolution.raise hA]
    exact (h.inverts hA).comp i (hxn.tgt.trans hdv.src.symm)

lemma late_iso [C.Length] [C.Ranked]
    (dc : D.Closed) (hr : D.Step r) (t : WallTyped W D)
    (hp : D.Step p) (hm : ∀ ⦃A⦄, D.Valid A → (W.d p A).Mono) (hA : D.Valid A)
    (late : ∀ᶠ n in atTop, (W.X (stage r A n)).rk = (W.X (stage r (A + p.wt) n)).rk) :
    ∀ᶠ n in atTop, (W.d p (stage r A n)).Iso := by
  filter_upwards [late] with n e
  rw [stage_add] at e
  have a := stage_valid dc hr hA n
  have hmono := hm a
  have hon := t a hp
  exact mono_iso_of_le hmono (by rw [hon.src, hon.tgt, e])

lemma wall_nsmul_step {r : Wall J} (dc : D.Closed) (hr : D.Step r) (n : ℕ) :
    D.Step (⟨r.v, r.j, (n : ℝ) * r.t⟩ : Wall J) :=
  ⟨hr.ray, by have := dc.nsmul hr.scalar n; rwa [nsmul_eq_mul] at this,
    mul_nonneg (Nat.cast_nonneg n) hr.nonneg⟩

lemma wall_nsmul_wt (r : Wall J) (n : ℕ) :
    (⟨r.v, r.j, (n : ℝ) * r.t⟩ : Wall J).wt = n • r.wt := by
  change ((n : ℝ) * r.t) • r.v.sq = n • (r.t • r.v.sq)
  rw [← smul_smul, Nat.cast_smul_eq_nsmul]

lemma dc_pad (dc : D.Closed) {v : QRow ℕ} (hA : D.Valid A) (hv : D.Ray v) (n : ℕ) :
    D.Valid (A + n • v.sq) := by
  simpa only [Nat.cast_smul_eq_nsmul] using dc.step' hA hv (dc.rat (RatReal.natCast n))

/-! ### Padding resolution of a freeze -/

structure Target (W : WallRep C J) (D : WallDom) (p r : Wall J)
    (V : WallRep C J) (f : HMat ℕ → C.Arr) : Prop extends W.Hom D V f where
  dc : D.Closed
  hp : D.Step p
  hr : D.Step r
  alt : p.Alt r
  l : W.Laws D
  lv : V.Laws D
  k : V.Kills D p

structure FT (W : WallRep C J) (D : WallDom) (p r : Wall J)
    (V : WallRep C J) (f : HMat ℕ → C.Arr) : Prop extends Target W D p r V f where
  fz : W.Freeze D p V f
  unit : r.wt = p.v.sq

lemma with_freeze [Nontrivial J] (fz : W.Freeze D p V f)
    (dc : D.Closed) (hp : D.Step p) (l : W.Laws D) (lv : V.Laws D) :
    ∃ r, FT W D p r V f := by
  obtain ⟨j, hj⟩ := exists_ne p.j
  let r : Wall J := ⟨p.v, j, 1⟩
  have hr : D.Step r := ⟨hp.ray, dc.one, zero_le_one⟩
  have alt : p.Alt r := ⟨rfl, hj.symm⟩
  exact ⟨r, ⟨fz.toHom, dc, hp, hr, alt, l, lv, fz.kills⟩, fz, by simp [r, Wall.wt]⟩

def padded (V : WallRep C J) (f : HMat ℕ → C.Arr) (r : Wall J) (n : ℕ) (A : HMat ℕ) : C.Arr :=
  (arrInv (V.d ⟨r.v, r.j, (n : ℝ) * r.t⟩ A)).comp (f (stage r A n))

lemma Target.raise_iso (h : Target W D p r V f) (n : ℕ) :
    V.Iso D (V.shift (n • r.wt)) (V.d ⟨r.v, r.j, (n : ℝ) * r.t⟩) := by
  have hs := wall_nsmul_step h.dc h.hr n
  have hwt := wall_nsmul_wt r n
  rw [← hwt]
  exact ⟨WallLaws.dHom h.lv hs, fun {A} a => h.k.alt hs h.alt a⟩

lemma Target.raise_t (h : Target W D p r V f) (n : ℕ) (hA : D.Valid A) :
    (V.d ⟨r.v, r.j, (n : ℝ) * r.t⟩ A).On (V.X A) (V.X (stage r A n)) :=
  (h.raise_iso n).on hA

lemma Target.pad_hom (h : Target W D p r V f) (n : ℕ) :
    (W.shift (n • r.wt)).Hom D V (padded V f r n) :=
  WallHom.trans
    (WallHom.shift h.toHom (fun _ hA => stage_valid h.dc h.hr hA n) (fun _ hq => hq))
    ((WallIso.symm (h.raise_iso n) h.dc (WallLaws.typed h.lv)
      (WallLaws.typed (WallLaws.shift h.lv (fun _ hA => stage_valid h.dc h.hr hA n) (fun _ hq => hq)))).toHom)

lemma Target.padded_ker (h : Target W D p r V f) (hA : D.Valid A) (n : ℕ) :
    (padded V f r n A).ker = (f (stage r A n)).ker := by
  have hrt := h.raise_t n hA
  have hfa := h.on (stage_valid h.dc h.hr hA n)
  exact (iso_inv ((h.raise_iso n).iso hA)).1.ker_comp (by rw [arrInv_src, hrt.tgt, hfa.tgt])

lemma Target.padded_raise (h : Target W D p r V f) (hA : D.Valid A) (n : ℕ) :
    (V.d ⟨r.v, r.j, (n : ℝ) * r.t⟩ A).comp (padded V f r n A) = f (stage r A n) := by
  have hrt := h.raise_t n hA
  have hfa := h.on (stage_valid h.dc h.hr hA n)
  unfold padded
  rw [← Arr.comp_assoc, iso_comp_inv ((h.raise_iso n).iso hA),
    arr_id_comp (by rw [hfa.tgt, hrt.tgt])]

lemma Target.padded_initial (h : Target W D p r V f) (hA : D.Valid A) :
    padded V f r 0 A = f A := by
  have e := h.padded_raise hA 0
  rw [h.lv.zero hA (wall_nsmul_step h.dc h.hr 0) (by simp),
    arr_id_comp ((h.pad_hom 0).on hA).tgt, stage_zero] at e
  exact e

lemma Target.natural (h : Target W D p r V f) :
    Natural W D r V (padded V f r) where
  typed := WallLaws.typed h.lv
  comm hA hp n := (h.pad_hom n).comm hA hp
  cone {A} hA := by
    refine ⟨fun n => (h.pad_hom n).on hA, fun n => ?_⟩
    have h0 := (h.pad_hom n).on hA
    have h1 := (h.pad_hom (n + 1)).on hA
    have hrt := h.raise_t (n + 1) hA
    apply ((h.raise_iso (n + 1)).iso hA).1.cancel
      (by rw [Arr.tgt_comp, h1.tgt, hrt.src])
      (by rw [h0.tgt, hrt.src])
    have hs : (⟨r.v, r.j, ((n + 1 : ℕ) : ℝ) * r.t⟩ : Wall J) =
        (⟨r.v, r.j, (n : ℝ) * r.t⟩ : Wall J) + r := by
      change (⟨r.v, r.j, ((n + 1 : ℕ) : ℝ) * r.t⟩ : Wall J) =
        ⟨r.v, r.j, (n : ℝ) * r.t + r.t⟩
      congr 1; push_cast; ring
    rw [← Arr.comp_assoc, h.padded_raise hA (n + 1), stage_succ,
      h.comm (stage_valid h.dc h.hr hA n) h.hr, hs,
      h.lv.add hA (wall_nsmul_step h.dc h.hr n) h.hr ⟨rfl, rfl⟩,
      Arr.comp_assoc, h.padded_raise hA n, wall_nsmul_wt, add_comm A]
    rfl

lemma Target.padded_le (h : Target W D p r V f) (hA : D.Valid A) (n : ℕ) :
    W.im p (stage r A n) ≤ (padded V f r n A).ker := by
  have a := stage_valid h.dc h.hr hA n
  rw [h.padded_ker hA, ← arr_map_eq_bot_iff
    ((h.l.im_le h.dc a h.hp).trans (congrArg Ob.full (h.on a).src.symm).le)]
  exact le_bot_iff.mp ((WallHom.map_im_le h.toHom h.dc a h.hp).trans_eq
    (WallKills.im_bot h.k h.dc h.hp a))

lemma FT.resolution (h : FT W D p r V f) :
    Resolution W D r V (padded V f r) where
  toNatural := h.toTarget.natural
  dc := h.dc
  hr := h.hr
  epi {A} hA := by
    filter_upwards [h.fz.epi hA] with n en
    have e : (f (stage r A n)).Epi := by
      rw [stage, add_comm, h.unit]; exact en
    have hrt := h.toTarget.raise_t n hA
    have hfa := h.on (stage_valid h.dc h.hr hA n)
    exact (iso_inv ((h.toTarget.raise_iso n).iso hA)).2.comp e
      (by rw [hfa.tgt, arrInv_src, hrt.tgt])

lemma FT.ker (h : FT W D p r V f) (hA : D.Valid A) (n : ℕ) :
    (padded V f r n A).ker = W.im p (stage r A n) :=
  (h.toTarget.padded_ker hA n).trans (h.fz.ker (stage_valid h.dc h.hr hA n))

end Stab

/-! ## Public Freeze API -/

section FreezeAPI

variable {J : Type} {C C' : Sheet}
  {W W' W'' V : WallRep C J} {D : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C}

lemma Freeze.congr (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (e : ∀ ⦃A⦄, D.Valid A → f A = g A) : W.Freeze D p W' g where
  toHom := WallHom.congr fz.toHom dc e
  kills := fz.kills
  ker {A} hA := e hA ▸ fz.ker hA
  epi {A} hA := (fz.epi hA).mono fun n h => e (dc_pad dc hA hp.ray n) ▸ h

lemma Freeze.post (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (t' : WallTyped W' D) (t'' : WallTyped W'' D) (i : W'.Iso D W'' g) :
    W.Freeze D p W'' (fun A => (g A).comp (f A)) where
  toHom := WallHom.trans fz.toHom i.toHom
  kills := WallIso.kills i dc hp t' t'' fz.kills
  ker {A} hA := ((i.iso hA).1.ker_comp ((fz.on hA).tgt.trans (i.on hA).src.symm)).trans (fz.ker hA)
  epi {A} hA := (fz.epi hA).mono fun n h =>
    let a := dc_pad dc hA hp.ray n
    (i.iso a).2.comp h ((fz.on a).tgt.trans (i.on a).src.symm)

lemma Freeze.exact (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (t : WallTyped W D) (hA : D.Valid A) : Exact (W.into p A) (f A) :=
  ⟨(t.into dc hA hp).tgt.trans (fz.on hA).src.symm, (fz.ker hA).symm⟩

lemma Freeze.mono_of_bot (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (t : WallTyped W D) (hA : D.Valid A) (z : (W.X (A - p.wt)).full = ⊥) : (f A).Mono := by
  change (f A).ker = ⊥
  rw [fz.ker hA]
  unfold WallRep.im
  change (W.into p A).map (W.into p A).src.full = ⊥
  rw [(t.into dc hA hp).src, z, Arr.map_bot]

lemma Freeze.map (F : C.Map C') [F.Total] [F.PP] (fz : W.Freeze D p W' f)
    (dc : D.Closed) (hw : WallTyped W D) (hw' : WallTyped W' D) :
    (W.map F).Freeze D p (W'.map F) (fun A => F.arr (f A)) where
  toHom := WallHom.map F fz.toHom dc hw hw'
  kills := WallKills.map F fz.kills
  ker {A} ha := by
    have hker (u : C.Arr) : (F.arr u).ker = Map.PP.cut (F := F) u.ker := by
      change (F.arr u).comap ⊥ = Map.PP.cut (F := F) (u.comap ⊥)
      rw [← Map.PP.bot (F := F), Map.PP.comap (F := F) u ⊥ (Map.Total.all _) (Map.Total.all _) bot_le]
    have him (u : C.Arr) : (F.arr u).im = Map.PP.cut (F := F) u.im := by
      change (F.arr u).map (F.arr u).src.full = Map.PP.cut (F := F) (u.map u.src.full)
      rw [F.src_arr, ← Map.PP.full (F := F) u.src (Map.Total.all _),
        Map.PP.map (F := F) u u.src.full (Map.Total.all _) (Map.Total.all _) le_rfl]
    change (F.arr (f A)).ker = (F.arr (W.into p A)).im
    rw [hker, fz.ker ha, him]; rfl
  epi {A} ha := (fz.epi ha).mono fun _ hn => map_epi_arrT F hn

variable [Nontrivial J]

theorem freeze_lift (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (l' : W'.Laws D) (lv : V.Laws D) (kv : V.Kills D p) (hg : W.Hom D V g) :
    ∃ i, W'.Hom D V i ∧ ∀ ⦃A⦄, D.Valid A → (i A).comp (f A) = g A := by
  obtain ⟨r, h⟩ := with_freeze fz dc hp l l'
  have z : Target W D p r V g := ⟨hg, h.dc, h.hp, h.hr, h.alt, h.l, lv, kv⟩
  obtain ⟨a, t, e⟩ := h.resolution.factor z.natural fun _ hA =>
    Eventually.of_forall fun n => (h.ker hA n).le.trans (z.padded_le hA n)
  exact ⟨a, t, fun _ hA => by rw [← h.toTarget.padded_initial hA, e hA, z.padded_initial hA]⟩

theorem freeze_uniq (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (l' : W'.Laws D) (lv : V.Laws D) (kv : V.Kills D p)
    {i j : HMat ℕ → C.Arr} (hi : W'.Hom D V i) (hj : W'.Hom D V j)
    (e : ∀ ⦃A⦄, D.Valid A → (i A).comp (f A) = (j A).comp (f A)) :
    ∀ ⦃A⦄, D.Valid A → i A = j A := by
  obtain ⟨r, h⟩ := with_freeze fz dc hp l l'
  exact h.resolution.uniq (WallLaws.typed lv) (kv.alt h.hr h.alt) hi hj
    (fun _ hA => by rw [h.toTarget.padded_initial hA, e hA])

theorem freeze_cover (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (l' : W'.Laws D) (cv : W.Cover D) : W'.Cover D := by
  obtain ⟨r, h⟩ := with_freeze fz dc hp l l'
  exact h.resolution.cover cv

theorem freeze_keeps (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (l' : W'.Laws D) (hq : D.Step q) (k : W.Kills D q) : W'.Kills D q := by
  obtain ⟨r, h⟩ := with_freeze fz dc hp l l'
  refine ⟨fun {A} hA => h.resolution.zero hq (fun _ hB => k.zero hB) hA, fun {q'} hq' alt => ?_⟩
  intro A hA
  apply h.resolution.iso_of_kernel (WallLaws.typed h.l) hq' hA
  refine Eventually.of_forall fun n => ?_
  have b := stage_valid h.dc h.hr hA n
  refine ⟨k.alt hq' alt b, ?_⟩
  have t := WallLaws.typed (WallLaws.shift h.l (fun _ hB => by rw [add_comm]; exact dc.step hB hq') (fun _ hs => hs))
  have hmi := WallHom.map_im (WallLaws.dHom h.l hq') h.dc t b h.hp (k.alt hq' alt (h.dc.back b h.hp)).2
  rw [h.ker hA, h.ker (h.dc.step hA hq')]
  change (W.d q' (stage r A n)).map (W.im p (stage r A n)) = W.im p (stage r (A + q'.wt) n)
  rw [hmi]
  unfold WallRep.im WallRep.into
  change (W.d p (q'.wt + (stage r A n - p.wt))).im = (W.d p (stage r (A + q'.wt) n - p.wt)).im
  rw [← add_sub_assoc, stage_add, add_comm q'.wt (stage r A n)]

theorem freeze_mark [T.BasicLaws] (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (l' : W'.Laws D) (pc : D.MarkClosed P) (ml : W.MarkLaws D P m) :
    ∃ m', W'.MarkLaws D P m' ∧ m.Intertwine D P m' f ∧
      (W.MarkCover D P m → W'.MarkCover D P m') ∧
      (∀ [C.Linear KB], W.MarkLinear D m → W'.MarkLinear D m') := by
  obtain ⟨r, h⟩ := with_freeze fz dc hp l l'
  obtain ⟨m', l1, c, rest⟩ := h.resolution.mark pc ml (by
    intro A H s hA hH hs
    refine Eventually.of_forall fun n => ?_
    rw [h.ker hA, h.ker (pc.valid hA hH), stage_add]
    have hmi := WallHom.map_im_le (WallMarkLaws.markHom ml hH hs) h.dc (stage_valid h.dc h.hr hA n) h.hp
    change (m H (stage r A n) s).map (W.im p (stage r A n)) ≤ W.im p (stage r A n + H)
    simpa only [WallRep.im, WallRep.into, WallRep.shift, add_comm H, sub_add_eq_add_sub] using hmi)
  refine ⟨m', l1, ?_, rest⟩
  intro A H s hA hH hs
  rw [← h.toTarget.padded_initial hA, ← h.toTarget.padded_initial (pc.valid hA hH)]
  exact c hA hH hs

theorem freeze_iso (fz : W.Freeze D p W' f) (fg : W.Freeze D p W'' g)
    (dc : D.Closed) (hp : D.Step p) (l : W.Laws D) (l' : W'.Laws D) (l'' : W''.Laws D) :
    ∃ i, W'.Iso D W'' i ∧ ∀ ⦃A⦄, D.Valid A → (i A).comp (f A) = g A := by
  obtain ⟨i, hi, ei⟩ := freeze_lift fz dc hp l l' l'' fg.kills fg.toHom
  obtain ⟨j, hj, ej⟩ := freeze_lift fg dc hp l l'' l' fz.kills fz.toHom
  have hli : ∀ ⦃A⦄, D.Valid A → (j A).comp (i A) = (W'.X A).id :=
    freeze_uniq fz dc hp l l' l' fz.kills (WallHom.trans hi hj) (WallHom.id (WallLaws.typed l'))
      (fun _ hA => by rw [Arr.comp_assoc, ei hA, ej hA, arr_id_comp (fz.on hA).tgt])
  have hri : ∀ ⦃A⦄, D.Valid A → (i A).comp (j A) = (W''.X A).id :=
    freeze_uniq fg dc hp l l'' l'' fg.kills (WallHom.trans hj hi) (WallHom.id (WallLaws.typed l''))
      (fun _ hA => by rw [Arr.comp_assoc, ej hA, ei hA, arr_id_comp (fg.on hA).tgt])
  refine ⟨i, ⟨hi, ?_⟩, ei⟩
  intro A hA
  exact ⟨mono_of_left_inv (by rw [(hi.on hA).src]; exact hli hA),
         epi_of_right_inv (by rw [(hi.on hA).tgt]; exact hri hA)⟩

section RankedFreeze

variable [C.Length] [C.Ranked]

lemma Freeze.len_arr (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (cv : W.Cover D) (hA : D.Valid A) (growth : WallGrowsAt W D A p.v) :
    len (f A).im = (W.X A).rk - (W.X (A - p.wt)).rk := by
  have hm : (W.into p A).Mono :=
    wallMono (growth.sub dc hp.scalar) dc l cv (dc.back hA hp) hp
  have hex := Freeze.exact fz dc hp (WallLaws.typed l) hA
  have hadd := Arr.len_add_ker (f A)
  rw [(fz.on hA).src, ← hex.eq] at hadd
  have him : len (W.into p A).im = (W.X (A - p.wt)).rk :=
    hm.len_eq.trans (congrArg Ob.rk ((WallLaws.typed l).into dc hA hp).src)
  rw [him] at hadd
  change len (f A) = (W.X A).rk - (W.X (A - p.wt)).rk
  linarith

lemma Freeze.epi_iff (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (cv : W.Cover D) (hA : D.Valid A) (growth : WallGrowsAt W D A p.v) :
    (f A).Epi ↔ (W.X A).rk - (W.X (A - p.wt)).rk = (W'.X A).rk := by
  rw [← Freeze.len_arr fz dc hp l cv hA growth, ← (fz.on hA).tgt]
  constructor
  · intro he; exact he.len_eq
  · intro he; exact epi_of_rk_le he.ge

lemma Freeze.len (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (cv : W.Cover D) (t' : WallTyped W' D)
    {a c : ℝ} (hc : 0 ≤ c) (hA : D.Valid A) (prof : WallProfile W D A p.v a c) :
    (W'.X A).rk = c * p.t := by
  have h1 : ∀ᶠ n : ℕ in atTop,
      (W'.X A).rk = (W.X (A + n • p.v.sq)).rk - (W.X (A + n • p.v.sq - p.wt)).rk := by
    filter_upwards [fz.epi hA] with n epi
    obtain ⟨i, ti, iso⟩ := WallKills.pad fz.kills dc hp t' hA n
    have hn := dc_pad dc hA hp.ray n
    have gn : WallGrowsAt W D (A + n • p.v.sq) p.v := by
      have g0 : WallGrowsAt W D A p.v := ⟨a, c, hc, prof⟩
      have := g0.add dc (dc.rat (RatReal.natCast n))
      rwa [Nat.cast_smul_eq_nsmul] at this
    have hrk : (W'.X A).rk = (W'.X (A + n • p.v.sq)).rk := by
      have hlen1 := iso.1.len_eq
      have hlen2 := iso.2.len_eq
      rw [ti.src] at hlen1
      rw [ti.tgt] at hlen2
      exact hlen1.symm.trans hlen2
    rw [hrk]
    exact ((Freeze.epi_iff fz dc hp l cv hn gn).mp epi).symm
  obtain ⟨n, e, hn⟩ := (h1.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (p.t - a)))).exists
  change p.t - a ≤ (n : ℝ) at hn
  have p1 := prof.add dc (dc.rat (RatReal.natCast n))
  rw [Nat.cast_smul_eq_nsmul] at p1
  rw [e, p1.len dc, Wall.wt, (p1.sub dc hp.scalar).len dc,
    max_eq_left (by linarith [hp.nonneg]), max_eq_left (by linarith)]
  ring

lemma Freeze.epi_of_le (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
    (l : W.Laws D) (cv : W.Cover D) (t' : WallTyped W' D)
    {a c : ℝ} (hc : 0 ≤ c) (hA : D.Valid A) (prof : WallProfile W D A p.v a c)
    (hle : p.t ≤ a) : (f A).Epi := by
  rw [Freeze.epi_iff fz dc hp l cv hA ⟨a, c, hc, prof⟩,
    Freeze.len fz dc hp l cv t' hc hA prof, prof.len dc, Wall.wt, (prof.sub dc hp.scalar).len dc,
    max_eq_left (hp.nonneg.trans hle), max_eq_left (sub_nonneg.mpr hle)]
  ring

theorem exists_freeze [C.Coker] (g : WallGrows W D p.v)
    (dc : D.Closed) (l : W.Laws D) (cv : W.Cover D) (hp : D.Step p) :
    ∃ V f, W.Freeze D p V f ∧ V.Laws D := by
  have clean : ∀ ⦃q : Wall J⦄, D.Step q → p.Alt q → ∀ ⦃A : HMat ℕ⦄, D.Valid A →
      (W.d q A).comap (W.im p (A + q.wt)) = W.im p A := by
    intro q hq alt A hA
    have b := dc.back hA hp
    have pb := wallPullback cv dc l (alt.1 ▸ g b) b hq hp ⟨alt.1.symm, alt.2.symm⟩
    rw [sub_add_cancel, sub_add_eq_add_sub] at pb
    exact pb.comap_im
  obtain ⟨j, hj⟩ := exists_ne p.j
  let r : Wall J := ⟨p.v, j, 1⟩
  have hr : D.Step r := ⟨hp.ray, dc.one, zero_le_one⟩
  have ha : p.Alt r := ⟨rfl, hj.symm⟩
  have hsub : WallSubsys W D (W.im p) := WallLaws.im_subsys l dc hp
  let WQ : WallRep C J := WallQuot W (W.im p)
  have htQ : WallTyped WQ D := fun A q hA hq => by
    have hon := l.on hA hq
    have hqm := quotMap_on (W.d q A) (W.im p A) (W.im p (A + q.wt))
    rwa [hon.src, hon.tgt] at hqm
  have hproj : W.Hom D WQ (fun A => (W.X A).proj (W.im p A)) :=
    { on := fun {A} _ => Ob.proj_on (W.X A) (W.im p A)
      comm := fun {A q} hA hq => by
        change ((W.X (A + q.wt)).proj (W.im p (A + q.wt))).comp (W.d q A) =
          (quotMap (W.d q A) (W.im p A) (W.im p (A + q.wt))).comp ((W.X A).proj (W.im p A))
        have hon := l.on hA hq
        have hqm := quotMap_proj (f := W.d q A) (U := W.im p A) (V := W.im p (A + q.wt))
          (hsub.2 hA hq)
        rw [hon.src, hon.tgt] at hqm
        exact hqm.symm }
  have lQ : WQ.Laws D := WallHom.laws_epi hproj (fun _ _ => Ob.epi_proj ..) dc htQ l
  have monoQ : ∀ ⦃q : Wall J⦄, D.Step q → p.Alt q → ∀ ⦃A⦄, D.Valid A → (WQ.d q A).Mono := by
    intro q hq alt A hA
    have hon := l.on hA hq
    exact mono_quotMap
      ((hsub.1 hA).trans (congrArg Ob.full hon.src.symm).le)
      ((hsub.1 (dc.step hA hq)).trans (congrArg Ob.full hon.tgt.symm).le)
      (clean hq alt hA)
  have hlate : ∀ ⦃A⦄, D.Valid A → ∃ c : ℝ,
      ∀ᶠ n in atTop, (WQ.X (stage r A n)).rk = c * p.t := by
    intro A hA
    obtain ⟨a, c, hc, pr⟩ := g hA
    refine ⟨c, ?_⟩
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max p.t 0 - a))] with n hn
    have a0 := stage_valid dc hr hA n
    have le : max p.t 0 ≤ a + (n : ℝ) := by linarith
    obtain ⟨u, w⟩ := max_le_iff.mp le
    have sn : D.Scalar (n : ℝ) := dc.rat (RatReal.natCast n)
    have hstage : stage r A n = A + (n : ℝ) • p.v.sq := by
      unfold stage; rw [add_comm, Nat.cast_smul_eq_nsmul]
      simp [r, Wall.wt]
    have hlen_im : len (W.im p (stage r A n)) = c * max (a + (n : ℝ) - p.t) 0 := by
      have hm := wallMono (g (dc.back a0 hp)) dc l cv (dc.back a0 hp) hp
      have h1 : len (W.im p (stage r A n)) = (W.X (stage r A n - p.wt)).rk :=
        hm.len_eq.trans (congrArg Ob.rk ((WallLaws.typed l).into dc a0 hp).src)
      rw [h1, hstage]
      exact ((pr.add dc sn).sub dc hp.scalar).len dc
    change ((W.X (stage r A n)).quot (W.im p (stage r A n))).rk = c * p.t
    rw [Ob.rk_quot _ _ (hsub.1 a0), hlen_im, hstage, pr _ sn,
      max_eq_left w, max_eq_left (sub_nonneg.mpr u)]
    ring
  have hlate_iso : ∀ ⦃A⦄, D.Valid A → ∀ᶠ n in atTop, (WQ.d r (stage r A n)).Iso := by
    intro A hA
    apply late_iso dc hr (WallLaws.typed lQ) hr (monoQ hr ha) hA
    obtain ⟨c, ec⟩ := hlate hA
    filter_upwards [ec, (tendsto_add_atTop_nat 1).eventually ec] with n e1 e2
    rw [e1, stage_add, ← stage_succ, e2]
  obtain ⟨V, x, sv⟩ := exists_stable dc hr lQ hlate_iso
  let u : HMat ℕ → C.Arr := fun A => (x 0 A).comp ((W.X A).proj (W.im p A))
  refine ⟨V, u, {
    toHom := WallHom.trans hproj sv.toResolution.toNatural.initial
    kills := {
      zero := fun {A} hA => by
        apply sv.toResolution.zero hp _ hA
        intro B hB
        have d := dc.step hB hp
        rw [arr_eq_zero_iff_im (lQ.on hB hp)]
        have h1 : WQ.im p (B + p.wt) = (WQ.d p B).im := by
          unfold WallRep.im WallRep.into; rw [add_sub_cancel_right]
        rw [← h1, ← WallHom.map_im hproj dc (WallLaws.typed lQ) d hp (Ob.epi_proj ..)]
        rw [arr_map_eq_bot_iff ((hsub.1 d).trans (congrArg Ob.full (Ob.src_proj ..).symm).le),
          Ob.ker_proj (hsub.1 d)]
      alt := fun {q} hq alt A hA => by
        apply sv.iso_step (WallLaws.typed lQ) hq hA
        apply late_iso dc hr (WallLaws.typed lQ) hq (monoQ hq alt) hA
        obtain ⟨a, c, hc, pr⟩ := g hA
        have hlate_p : ∀ ⦃B⦄ ⦃a0 : ℝ⦄, D.Valid B → WallProfile W D B p.v a0 c →
            ∀ᶠ n in atTop, (WQ.X (stage r B n)).rk = c * p.t := by
          intro B a0 hB prB
          filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
            (eventually_ge_atTop (max p.t 0 - a0))] with n hn
          have b0 := stage_valid dc hr hB n
          have le : max p.t 0 ≤ a0 + (n : ℝ) := by linarith
          obtain ⟨u0, w0⟩ := max_le_iff.mp le
          have sn : D.Scalar (n : ℝ) := dc.rat (RatReal.natCast n)
          have hstage : stage r B n = B + (n : ℝ) • p.v.sq := by
            unfold stage; rw [add_comm, Nat.cast_smul_eq_nsmul]; simp [r, Wall.wt]
          have hlen_im : len (W.im p (stage r B n)) = c * max (a0 + (n : ℝ) - p.t) 0 := by
            have hm := wallMono (g (dc.back b0 hp)) dc l cv (dc.back b0 hp) hp
            have h1 : len (W.im p (stage r B n)) = (W.X (stage r B n - p.wt)).rk :=
              hm.len_eq.trans (congrArg Ob.rk ((WallLaws.typed l).into dc b0 hp).src)
            rw [h1, hstage]
            exact ((prB.add dc sn).sub dc hp.scalar).len dc
          change ((W.X (stage r B n)).quot (W.im p (stage r B n))).rk = c * p.t
          rw [Ob.rk_quot _ _ (hsub.1 b0), hlen_im, hstage, prB _ sn,
            max_eq_left w0, max_eq_left (sub_nonneg.mpr u0)]
          ring
        have pr' : WallProfile W D (A + q.wt) p.v (a + q.t) c := by
          change WallProfile W D (A + q.t • q.v.sq) p.v (a + q.t) c
          rw [← alt.1]
          exact pr.add dc hq.scalar
        filter_upwards [hlate_p hA pr, hlate_p (dc.step hA hq) pr'] with n e1 e2
        exact e1.trans e2.symm
    }
    ker := fun {A} hA => by
      have hm := sv.mono (WallLaws.typed lQ) (monoQ hr ha) hA 0
      have hp_on := hproj.on hA
      have hx_on := sv.toResolution.toNatural.initial.on hA
      exact (hm.ker_comp (hp_on.tgt.trans hx_on.src.symm)).trans (Ob.ker_proj (hsub.1 hA))
    epi := fun {A} hA => by
      filter_upwards [sv.iso hA] with n hi
      have h0 := sv.initial_iso hA n hi
      have heq : stage r A n = A + n • p.v.sq := by
        unfold stage; rw [add_comm]; simp [r, Wall.wt]
      rw [heq] at h0
      have hn := dc_pad dc hA hp.ray n
      have hp_on := hproj.on hn
      have hx_on := sv.toResolution.toNatural.initial.on hn
      exact h0.2.comp (Ob.epi_proj ..) (hp_on.tgt.trans hx_on.src.symm)
  }, sv.toResolution.laws lQ⟩

end RankedFreeze

end FreezeAPI

end Conjectures.Bsd.DiagFirst
