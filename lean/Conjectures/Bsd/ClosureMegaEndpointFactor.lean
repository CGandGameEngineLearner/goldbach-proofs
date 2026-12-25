import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace KoszulBridge
noncomputable section
variable {C : Sheet} {X Y Z : C.Ob} {f g p : C.Arr}
private theorem pairVal (h : f.src = g.src) (x : C.El) :
    (f.pair g) x = C.inl f.tgt g.tgt (f x) + C.inr f.tgt g.tgt (g x) := by
  unfold Arr.pair
  exact Arr.add_apply (f := (f.tgt.inl g.tgt).comp f) (g := (f.tgt.inr g.tgt).comp g)
    ⟨h, rfl⟩ x

private theorem through (hp : p.Epi) (hq : g.src = p.src) (hk : p.ker ≤ g.ker) :
    ∃ u : C.Arr, u.On p.tgt g.tgt ∧ u.comp p = g := by
  classical
  have hpre (x : C.El) : ∃ z ∈ p.src.full, p z = C.pr p.tgt x := by
    apply Arr.mem_im.mp
    rw [show p.im = p.tgt.full from hp]
    exact C.pr_mem _ _
  choose r hr hrp using hpre
  have eq (a b : C.El) (he : p a = p b) : g a = g b := by
    have hmem : C.pr p.src (a - b) ∈ p.ker := by
      apply Arr.mem_ker.mpr
      refine ⟨C.pr_mem _ _, ?_⟩
      rw [C.src_rule p.good, map_sub, he, sub_self]
    have heq := (Arr.mem_ker.mp (hk hmem)).2
    rw [← hq, C.src_rule g.good, map_sub] at heq
    exact sub_eq_zero.mp heq
  let d : C.El →+ C.El := {
    toFun := fun x => g (r x)
    map_zero' := by
      exact (eq (r 0) 0 (by rw [hrp, map_zero, map_zero])).trans (map_zero g.run)
    map_add' := by
      intro a b
      rw [← map_add]
      exact eq _ _ (by rw [hrp, map_add, map_add, hrp, hrp]) }
  have fac (x : C.El) : d (p x) = g x := by
    exact eq _ _ ((hrp _).trans (C.pr_self _ (C.tgt_rule p.good x)))
  have base (x : C.El) : d (C.pr p.tgt x) = d x :=
    eq _ _ ((hrp _).trans ((C.pr_self _ (C.pr_mem _ _)).trans (hrp x).symm))
  have graph : (C.fiber p.tgt).map (C.inl p.tgt g.tgt + (C.inr p.tgt g.tgt).comp d) =
      (p.pair g).im.sg := by
    ext y
    change (∃ a ∈ C.fiber p.tgt, C.inl p.tgt g.tgt a + C.inr p.tgt g.tgt (d a) = y) ↔
      y ∈ (p.pair g).im
    constructor
    · rintro ⟨a, ha, rfl⟩
      apply Arr.mem_im.mpr
      refine ⟨r a, hr _, ?_⟩
      rw [pairVal hq.symm, hrp, C.pr_self _ ha]
      rfl
    · intro hy
      obtain ⟨a, _, rfl⟩ := Arr.mem_im.mp hy
      exact ⟨p a, C.tgt_rule p.good a, by rw [fac, pairVal hq.symm]⟩
  let u : C.Arr := ⟨p.tgt, g.tgt, d,
    C.graph_rule _ _ d base (fun x => C.tgt_rule g.good (r x))
      (graph.symm ▸ (p.pair g).im.adm)⟩
  exact ⟨u, ⟨rfl, rfl⟩, Arr.ext hq.symm rfl fac⟩

private theorem mapComp {D : Sheet} (F : C.Map D) [F.Total] (h : f.tgt = g.src) :
    F.arr (g.comp f) = (F.arr g).comp (F.arr f) :=
  F.arr_comp' _ _ h (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)

private theorem faithful {W : Coh} {A B : W.C.Ob} {a b : W.C.Arr}
    (hb : W.Bundle B) (ha : a.On A B) (hb' : b.On A B)
    (he : W.η.arr a = W.η.arr b) : a = b := by
  let F := W.η
  have par : a.Par b := ⟨ha.src.trans hb'.src.symm, ha.tgt.trans hb'.tgt.symm⟩
  have neg : a.Par (-b) := par
  have eq : F.arr (a + -b) = F.arr (b + -b) := by
    rw [F.arr_add' _ _ neg (Map.Total.all _) (Map.Total.all _),
        F.arr_add' b (-b) ⟨rfl, rfl⟩ (Map.Total.all _) (Map.Total.all _)]
    exact congrArg (fun e => e + F.arr (-b)) he
  have kill (x : W.G.El) : F.arr (a + -b) x = 0 := by
    rw [eq]
    have h : b + -b = b.src.zero b.tgt := by
      refine Arr.ext rfl rfl ?_
      intro y
      rw [Arr.add_apply (show b.Par (-b) from ⟨rfl,rfl⟩), Arr.neg_apply, add_neg_cancel]
      rfl
    let z := b.src.zero b.tgt
    have zz : z + z = z := by
      refine Arr.ext rfl rfl ?_
      intro y
      rw [Arr.add_apply (Arr.on_self z)]
      change (0 : W.C.El) + 0 = 0
      exact add_zero _
    have ee := F.arr_add' z z (Arr.on_self z) (Map.Total.all _) (Map.Total.all _)
    rw [zz] at ee
    have ee' := Arr.congr_apply ee x
    rw [Arr.add_apply (Arr.on_self _)] at ee'
    rw [h]
    exact (add_left_cancel (show F.arr z x + F.arr z x = F.arr z x + 0 by
      rw [← ee', add_zero]))
  let d := a + -b
  have img : F.cut d.im = ⊥ := by
    change Map.PP.cut F (d.map d.src.full) = ⊥
    rw [Map.PP.map (F := F) d _ (Map.Total.all _) (Map.Total.all _) le_rfl]
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨z, _, rfl⟩ := Arr.mem_map.mp hx
    exact Cut.mem_bot.mpr (kill z)
  have hbim : d.im = ⊥ := (W.bundle_iff B).mp hb (by
    rw [← ha.tgt]
    exact d.im_le_full) img
  apply Arr.ext par.src par.tgt
  intro x
  have h := d.apply_mem_im x
  rw [hbim, Cut.mem_bot] at h
  change (a + -b) x = 0 at h
  rw [Arr.add_apply neg, Arr.neg_apply, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

private theorem koszul {a b : C.Arr} (hf : f.On X Y) (hg : g.On X Y)
    (ha : a.On Y Z) (hb : b.On Y Z) (hm : (f.pair g).tgt = p.src)
    (hk : (f.pair g).im = p.ker) (hp : p.Epi) (he : a.comp g = b.comp f) :
    ∃ u : C.Arr, u.On p.tgt Z ∧
      u.comp (p.comp (Y.inl Y)) = b ∧ u.comp (p.comp (-(Y.inr Y))) = a := by
  let l := b.comp (Y.fst Y)
  let r := a.comp (Y.snd Y)
  have par : l.Par (-r) := ⟨rfl,hb.tgt.trans ha.tgt.symm⟩
  let d := l + -r
  have ds : d.src = p.src := by
    change C.plus Y Y = p.src
    change C.plus f.tgt g.tgt = p.src at hm
    rwa [hf.tgt, hg.tgt] at hm
  have form (x : C.El) : d x = b (C.fst Y Y x) + -a (C.snd Y Y x) := by
    exact Arr.add_apply par x
  have act (x y : C.El) :
      d (C.inl Y Y x + C.inr Y Y y) = b x + -a y := by
    rw [form, C.fst_pair, C.snd_pair]
    rw [show b (C.pr Y x) = b x from Arr.apply_id hb.src x,
        show a (C.pr Y y) = a y from Arr.apply_id ha.src y]
  have ker : p.ker ≤ d.ker := by
    intro z hz
    apply Arr.mem_ker.mpr
    refine ⟨by rw [ds]; exact p.ker_le_full hz, ?_⟩
    rw [← hk] at hz
    obtain ⟨x,_,rfl⟩ := Arr.mem_im.mp hz
    rw [pairVal (hf.src.trans hg.src.symm), hf.tgt, hg.tgt, act]
    have e : a (g x) = b (f x) := Arr.congr_apply he x
    rw [e, add_neg_cancel]
  obtain ⟨u, hu, hu'⟩ := through hp ds ker
  have uz : u.tgt = Z := hu.tgt.trans hb.tgt
  refine ⟨u, ⟨hu.src,uz⟩, Arr.ext hb.src.symm (uz.trans hb.tgt.symm) ?_,
    Arr.ext ha.src.symm (uz.trans ha.tgt.symm) ?_⟩
  · intro x
    change (u.comp p) (C.inl Y Y x) = b x
    rw [hu']
    simpa only [map_zero, add_zero, neg_zero] using act x 0
  · intro x
    change (u.comp p) (-(C.inr Y Y x)) = a x
    rw [hu', map_neg]
    have hr : d (C.inr Y Y x) = -(a x) := by
      simpa only [map_zero, zero_add] using act 0 x
    rw [hr, neg_neg]

end
end KoszulBridge

open KoszulBridge

theorem Conjectures.Bsd.ClosureMegaEndpointFactor : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Strict] {X Y B : W.C.Ob} {f₀ f₁ p : W.C.Arr} {g₀ g₁ : W.G.Arr}, f₀.On X Y → f₁.On X Y → (f₀.pair f₁).tgt = p.src → (f₀.pair f₁).im = p.ker → (f₀.pair f₁).Mono → p.Epi → W.Integral Y B g₀ → W.Integral Y B g₁ → Conjectures.Bsd.SeedC03.Sheet.Arr.comp g₀ (W.η.arr f₁) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp g₁ (W.η.arr f₀) → (W.η.ob B).full ≤ g₀.im ⊔ g₁.im → ∃ u, u.On p.tgt B ∧ (W.η.arr u).Epi) := by
  intro W inst X Y B f₀ f₁ p g₀ g₁ h₀ h₁ hm hk _ hp i₀ i₁ hc hspan
  obtain ⟨a, ha, rfl⟩ := i₀.lift
  obtain ⟨b, hb, rfl⟩ := i₁.lift
  have hcomm : a.comp f₁ = b.comp f₀ := by
    apply faithful i₀.right (show (a.comp f₁).On X B from ⟨h₁.src, ha.tgt⟩)
      (show (b.comp f₀).On X B from ⟨h₀.src, hb.tgt⟩)
    rw [mapComp W.η (h₁.tgt.trans ha.src.symm), mapComp W.η (h₀.tgt.trans hb.src.symm)]
    exact hc
  obtain ⟨u, hu, hb', ha'⟩ := koszul h₀ h₁ ha hb hm hk hp hcomm
  refine ⟨u, hu, le_antisymm (Arr.im_le_full _) ?_⟩
  rw [W.η.tgt_arr, hu.tgt]
  apply le_trans hspan
  apply sup_le
  · rw [← ha', mapComp W.η (show (p.comp (-(Y.inr Y))).tgt = u.src from hu.src.symm)]
    exact Arr.im_comp_le_im _ _
  · rw [← hb', mapComp W.η (show (p.comp (Y.inl Y)).tgt = u.src from hu.src.symm)]
    exact Arr.im_comp_le_im _ _
