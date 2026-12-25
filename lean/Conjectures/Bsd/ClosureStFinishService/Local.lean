import Conjectures.Bsd.ClosureExportRadcomStServices
import Conjectures.Bsd.ClosureStFinishService.CohLoc

/-
Unconditional proof of Conjectures.Bsd.ClosureStFinishService.LocalAux.LocalTheory.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/SpecArrow/{Basic,Operations}, C07/E/BoxProfile, C07/D/{Masks,LocalProof}.
-/

noncomputable section


namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

/-- Boolean family of projectors. -/
structure Masks {C : Sheet} {α : Type*} [MeasurableSpace α]
    (X : C.Ob) (f : Set α → C.Arr) : Prop where
  on (m) : Arr.On (f m) X X
  univ : f Set.univ = X.id
  compl {m} (hm : MeasurableSet m) : f (mᶜ) = X.id - f m
  inter {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f (m ∩ n) = Arr.comp (f m) (f n)

structure Local {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    (F : PhaseRF W P G) (p : Nat.Primes) (d : ℝ) : Prop where
  masks (B w) :
    Masks ((W.place (some p)).red d (F.fam.S B w)) (F.loc p d B w)
  im_spec (B w) {m} (hm : MeasurableSet m) :
    (F.loc p d B w m).im = (W.place (some p)).spec d (F.fam.S B w) (F.proj B w m).im
  ker_spec (B w) {m} (hm : MeasurableSet m) :
    (F.loc p d B w m).ker = (W.place (some p)).spec d (F.fam.S B w) (F.proj B w m).ker
  strip (B w) : F.loc p d B w (B.band.strip (G := G)) = ((W.place (some p)).red d (F.fam.S B w)).id
  len_eval [EvalTheory] (ω : (W.place (some p)).Ev) (B w) {m} (hm : MeasurableSet m) :
    ω.len.arr (F.loc p d B w m) = d * len (F.proj B w m)
  res (B A w) {m} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F.loc p d A w m) ((W.place (some p)).redArr d (F.fam.res B A w)) =
      Sheet.Arr.comp ((W.place (some p)).redArr d (F.fam.res B A w)) (F.loc p d B w m)
  rad (B q u v) {m} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F.loc p d B v m) ((W.place (some p)).redArr d ((F.fam.slot B).rad q u v)) =
      Sheet.Arr.comp ((W.place (some p)).redArr d ((F.fam.slot B).rad q u v)) (F.loc p d B u m)
  down {k} (hk : 0 ≤ k) (hkd : k ≤ d) (B w) {m} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F.loc p k B w m) ((W.place (some p)).down d k (F.fam.S B w)) =
      Sheet.Arr.comp ((W.place (some p)).down d k (F.fam.S B w)) (F.loc p d B w m)
  hom {F' : PhaseRF W P G} (hF' : F'.Valid)
      {f} (hf : F.IsHom F' f) (B w) {m} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F'.loc p d B w m) ((W.place (some p)).redArr d (f (.slot B w))) =
      Sheet.Arr.comp ((W.place (some p)).redArr d (f (.slot B w))) (F.loc p d B w m)

class LocalTheory : Prop where
  law {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} {F : PhaseRF W P G}
    (hF : F.Valid) {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) :
    Local F p d

end Conjectures.Bsd.ClosureStFinishService.LocalAux

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Set MeasureTheory
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07

/-! ### Arrow specialization calculus -/

section SpecCalc
variable {W : Coh} [W.Strict] {v : W.Place} {h k : ℝ}
  {A B C D : W.C.Ob} {X Y : W.G.Cut} {f g : W.G.Arr} {f' g' : W.C.Arr}

omit [W.Strict] in
theorem spec_unique (s : v.Specializes h A B f f') (t : v.Specializes h A B f g') :
    f' = g' :=
  (graph_inj ⟨s.on'.src.trans t.on'.src.symm, s.on'.tgt.trans t.on'.tgt.symm⟩).mp
    (s.graph.symm.trans t.graph)

omit [W.Strict] in
theorem specializable_spec (s : v.Specializable h A B f) :
    v.Specializes h A B f (v.shadow h A B f) := by
  unfold Coh.Place.Specializable at s
  rw [Coh.Place.shadow, dite_eq_left s]
  exact s.choose_spec

omit [W.Strict] in
theorem shadow_on (v : W.Place) (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) :
    Arr.On (v.shadow h A B f) (v.red h A) (v.red h B) := by
  unfold Coh.Place.shadow
  split
  · rename_i s; exact s.choose_spec.on'
  · exact zero_on _ _

theorem eq_of_charge_red (v : W.Place) (hp : 0 ≤ h)
    {U V : W.C.Cut} (hv : V ≤ (v.red h A).full) (hle : U ≤ V)
    (hc : W.charge V ≤ W.charge U) : U = V :=
  by_contra fun hne =>
    (charge_strict_mono_lt (tor_strict (tor_red v hp A)) hv (hle.lt_of_ne hne)).not_ge hc

theorem spec_full (e : v.Extended) (hp : 0 ≤ h) (ha : W.Bundle A) :
    v.spec h A (W.η.ob A).full = (v.red h A).full := by
  have hx : W.Host A (W.η.ob A).full := ⟨ha, le_rfl⟩
  refine eq_of_charge_red v hp le_rfl (e.spec_le hp hx) ?_
  rw [e.charge_spec hp hx]
  change W.d (v.red h A) ≤ v.weight * h * len (W.η.ob A).full
  rw [d_red v hp ha]
  rfl

theorem spec_bot (e : v.Extended) (hp : 0 ≤ h) (ha : W.Bundle A) :
    v.spec h A ⊥ = ⊥ := by
  have hx : W.Host A ⊥ := ⟨ha, bot_le⟩
  refine (eq_of_charge_red v hp (e.spec_le hp hx) bot_le ?_).symm
  rw [e.charge_spec hp hx, Cut.len_bot, mul_zero, W.charge.zero]

theorem dom_graph (ha : W.Bundle A) (hb : W.Bundle B)
    (hf : Arr.On f (W.η.ob A) (W.η.ob B)) : W.Host (A.plus B) f.graph :=
  ⟨bundle_plus ha hb, by rw [ob_plusT W.η]; exact graph_le_full_on hf⟩

theorem charge_spec_graph (e : v.Extended) (hp : 0 ≤ h) (ha : W.Bundle A) (hb : W.Bundle B)
    (hf : Arr.On f (W.η.ob A) (W.η.ob B)) :
    W.charge (v.spec h (A.plus B) f.graph) = W.charge.obj (v.red h A) := by
  rw [e.charge_spec hp (dom_graph ha hb hf), len_graph, hf.src]
  change v.weight * h * W.r A = W.d (v.red h A)
  rw [d_red v hp ha]

theorem specializes_of_le (e : v.Extended) (hp : 0 ≤ h) (ha : W.Bundle A) (hb : W.Bundle B)
    (hf : Arr.On f (W.η.ob A) (W.η.ob B)) (hg : Arr.On f' (v.red h A) (v.red h B))
    (hle : v.spec h (A.plus B) f.graph ≤ f'.graph) :
    v.Specializes h A B f f' := by
  refine ⟨hp, ha, hb, hf, hg, eq_of_charge_red (A := A.plus B) v hp ?_ hle ?_⟩
  · rw [red_plus v hp ha hb]; exact graph_le_full_on hg
  · change W.charge f'.graph ≤ W.charge (v.spec h (A.plus B) f.graph)
    rw [charge_spec_graph e hp ha hb hf]
    have hm : (f'.src.id.pair f').Mono := mono_pair_left (mono_id _) rfl
    change W.charge.arr (f'.src.id.pair f') ≤ W.charge.obj (v.red h A)
    rw [W.charge.arr_mono hm, src_pair, Ob.src_id, hg.src]

theorem specializes_of_ge (e : v.Extended) (hp : 0 ≤ h) (ha : W.Bundle A) (hb : W.Bundle B)
    (hf : Arr.On f (W.η.ob A) (W.η.ob B)) (hg : Arr.On f' (v.red h A) (v.red h B))
    (hge : f'.graph ≤ v.spec h (A.plus B) f.graph) :
    v.Specializes h A B f f' := by
  refine ⟨hp, ha, hb, hf, hg, (eq_of_charge_red (A := A.plus B) v hp (e.spec_le hp (dom_graph ha hb hf)) hge ?_).symm⟩
  rw [charge_spec_graph e hp ha hb hf]
  have hm : (f'.src.id.pair f').Mono := mono_pair_left (mono_id _) rfl
  change W.charge.obj (v.red h A) ≤ W.charge.arr (f'.src.id.pair f')
  rw [W.charge.arr_mono hm, src_pair, Ob.src_id, hg.src]

theorem specializes_arr (e : v.Extended) (hp : 0 ≤ h) (ha : W.Bundle A) (hb : W.Bundle B)
    {q : W.C.Arr} (hq : Arr.On q A B) :
    v.Specializes h A B (W.η.arr q) (v.redArr h q) := by
  refine ⟨hp, ha, hb, ⟨W.η.src_arr q ▸ congrArg W.η.ob hq.src, W.η.tgt_arr q ▸ congrArg W.η.ob hq.tgt⟩,
    redArr_on v hq, ?_⟩
  have hp_on : Arr.On (A.id.pair q) A (A.plus B) := pair_on (id_on A) hq
  have hm : (v.redArr h (A.id.pair q)).Mono := by
    rw [redArr_pair v hp ha (hq.tgt.symm ▸ hb) hq.src.symm, redArr_id]
    exact mono_pair_left (mono_id _) (by rw [Ob.src_id, src_redArr, hq.src])
  have hx : W.Host A (W.η.ob A).full := ⟨ha, le_rfl⟩
  have hy : W.Host (A.plus B) ((W.η.arr (A.id.pair q)).map (W.η.ob A).full) :=
    ⟨bundle_plus ha hb, by
      rw [ob_plusT W.η]
      exact (W.η.arr (A.id.pair q)).map_le_full _ |>.trans_eq
        (by rw [W.η.tgt_arr, tgt_pair, Ob.tgt_id, hq.tgt, ob_plusT W.η])⟩
  have hle : (v.redArr h (A.id.pair q)).map (v.spec h A (W.η.ob A).full) ≤
      v.spec h (A.plus B) ((W.η.arr (A.id.pair q)).map (W.η.ob A).full) :=
    e.map_spec hp hx hy hp_on le_rfl
  have eq : (v.redArr h (A.id.pair q)).map (v.spec h A (W.η.ob A).full) =
      v.spec h (A.plus B) ((W.η.arr (A.id.pair q)).map (W.η.ob A).full) := by
    refine eq_of_charge_red (A := A.plus B) v hp (e.spec_le hp hy) hle ?_
    rw [e.charge_spec hp hy, spec_full e hp ha,
        Arr.map_full (f := W.η.arr (A.id.pair q)) (by rw [W.η.src_arr, src_pair, Ob.src_id]),
        Arr.map_full (f := v.redArr h (A.id.pair q)) (by rw [src_redArr, src_pair, Ob.src_id])]
    change v.weight * h * len (W.η.arr (A.id.pair q)).im ≤ W.charge.arr (v.redArr h (A.id.pair q))
    rw [W.charge.arr_mono hm, src_redArr, src_pair, Ob.src_id]
    change v.weight * h * len (W.η.arr (A.id.pair q)).im ≤ W.d (v.red h A)
    rw [d_red v hp ha]
    have hgm : (W.η.arr (A.id.pair q)).Mono :=
      mono_arrT W.η (mono_pair_left (mono_id A) hq.src.symm)
    rw [Arr.len_im, Arr.Mono.len_eq hgm, W.η.src_arr, src_pair, Ob.src_id]
    rfl
  rw [Arr.map_full (f := W.η.arr (A.id.pair q)) (by rw [W.η.src_arr, src_pair, Ob.src_id]),
      spec_full e hp ha,
      Arr.map_full (f := v.redArr h (A.id.pair q)) (by rw [src_redArr, src_pair, Ob.src_id])] at eq
  have g1 : (W.η.arr (A.id.pair q)).im = (W.η.arr q).graph := by
    rw [arr_pairT W.η hq.src.symm, arr_idT W.η, Arr.graph, W.η.src_arr, hq.src]
  have g2 : (v.redArr h (A.id.pair q)).im = (v.redArr h q).graph := by
    rw [redArr_pair v hp ha (hq.tgt.symm ▸ hb) hq.src.symm, redArr_id, Arr.graph, src_redArr, hq.src]
  rw [g1, g2] at eq
  exact eq.symm

theorem specializes_id (e : v.Extended) (hp : 0 ≤ h) (ha : W.Bundle A) :
    v.Specializes h A A (W.η.ob A).id (v.red h A).id := by
  have t := specializes_arr e hp ha ha (id_on A)
  rwa [arr_idT W.η, redArr_id] at t

theorem spec_subgraph (s : v.Specializes h A B f f') (e : v.Extended)
    (hx : X ≤ (W.η.ob A).full) :
    v.spec h (A.plus B) (((W.η.ob A).id.pair f).map X) =
      ((v.red h A).id.pair f').map (v.spec h A X) := by
  have hX : W.Host A X := ⟨s.left, hx⟩
  have hpair_on : Arr.On ((W.η.ob A).id.pair f) (W.η.ob A) (W.η.ob (A.plus B)) := by
    rw [ob_plusT W.η]; exact pair_on (id_on _) s.on
  have hD : W.Host (A.plus B) (((W.η.ob A).id.pair f).map X) :=
    ⟨bundle_plus s.left s.right, hpair_on.tgt ▸ ((W.η.ob A).id.pair f).map_le_full X⟩
  have hinGraph : v.spec h (A.plus B) (((W.η.ob A).id.pair f).map X) ≤ f'.graph := by
    have hsub : ((W.η.ob A).id.pair f).map X ≤ f.graph := by
      rw [Arr.graph, s.on.src]; exact ((W.η.ob A).id.pair f).map_le_im X
    have hmono : v.spec h (A.plus B) (((W.η.ob A).id.pair f).map X) ≤
        v.spec h (A.plus B) f.graph := by
      have := e.map_spec s.nonneg hD (dom_graph s.left s.right s.on) (id_on (A.plus B))
        (by rw [arr_idT W.η, Ob.map_id, inf_eq_left.mpr hD.le]; exact hsub)
      rwa [redArr_id, Ob.map_id, inf_eq_left.mpr (e.spec_le s.nonneg hD)] at this
    exact hmono.trans_eq s.graph
  have hfirst : (A.fst B |> v.redArr h).map (v.spec h (A.plus B) (((W.η.ob A).id.pair f).map X)) ≤
      v.spec h A X := by
    have hmap_le : (W.η.arr (A.fst B)).map (((W.η.ob A).id.pair f).map X) ≤ X := by
      rw [arr_fstT W.η, ← Arr.map_comp, ← s.on.tgt]
      have hfp := fst_comp_pair (f := (W.η.ob A).id) (g := f) (by rw [Ob.src_id, s.on.src])
      rw [Ob.tgt_id] at hfp
      rw [hfp, Ob.map_id]
      exact inf_le_left
    exact e.map_spec s.nonneg hD hX (fst_on A B) hmap_le
  rw [redArr_fst v s.nonneg s.left s.right] at hfirst
  refine eq_of_charge_red (A := A.plus B) v s.nonneg ?_ ?_ ?_
  · rw [red_plus v s.nonneg s.left s.right]
    exact (pair_on (id_on _) s.on').tgt ▸ ((v.red h A).id.pair f').map_le_full _
  · intro z hz
    obtain ⟨hzg, heq⟩ := mem_graph.mp (hinGraph hz)
    have hx_mem : (v.red h A).fst (v.red h B) z ∈ v.spec h A X :=
      hfirst (Arr.mem_map_of_mem _ hz)
    refine Arr.mem_map.mpr ⟨(v.red h A).fst (v.red h B) z, hx_mem, ?_⟩
    rw [pair_apply (by rw [Ob.src_id, s.on'.src]), Ob.tgt_id, s.on'.tgt,
        Ob.id_apply (by rw [← s.on'.src]; exact s.on'.src ▸ ((v.red h A).fst (v.red h B)).apply_mem z),
        show f' ((v.red h A).fst (v.red h B) z) = (v.red h A).snd (v.red h B) z by
          simpa only [s.on'.src, s.on'.tgt] using heq]
    exact unzip (v.red h A) (v.red h B) (by simpa only [s.on'.src, s.on'.tgt] using hzg)
  · have hm1 : ((v.red h A).id.pair f').Mono := mono_pair_left (mono_id _) s.on'.src.symm
    have hm2 : ((W.η.ob A).id.pair f).Mono := mono_pair_left (mono_id _) s.on.src.symm
    rw [W.charge.map_mono_arr hm1 (by rw [src_pair, Ob.src_id]; exact e.spec_le s.nonneg hX),
        e.charge_spec s.nonneg hX, e.charge_spec s.nonneg hD,
        Arr.Mono.len_map hm2 (by rw [src_pair, Ob.src_id]; exact hx)]

theorem spec_map_spec (s : v.Specializes h A B f f') (e : v.Extended)
    (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full) (hle : f.map X ≤ Y) :
    f'.map (v.spec h A X) ≤ v.spec h B Y := by
  have hD : W.Host (A.plus B) (((W.η.ob A).id.pair f).map X) :=
    ⟨bundle_plus s.left s.right, by
      rw [ob_plusT W.η]
      exact (pair_on (id_on _) s.on).tgt ▸ ((W.η.ob A).id.pair f).map_le_full X⟩
  have hmap_le : (W.η.arr (A.snd B)).map (((W.η.ob A).id.pair f).map X) ≤ Y := by
    rw [arr_sndT W.η, ← Arr.map_comp, ← s.on.tgt]
    have hsp := snd_comp_pair (f := (W.η.ob A).id) (g := f) (by rw [Ob.src_id, s.on.src])
    rw [Ob.tgt_id] at hsp
    rw [hsp]
    exact hle
  have hk := e.map_spec s.nonneg hD ⟨s.right, hy⟩ (snd_on A B) hmap_le
  rw [redArr_snd v s.nonneg s.left s.right, spec_subgraph s e hx, ← Arr.map_comp, ← s.on'.tgt] at hk
  have hsp' := snd_comp_pair (f := (v.red h A).id) (g := f') (by rw [Ob.src_id, s.on'.src])
  rw [Ob.tgt_id] at hsp'
  rwa [hsp'] at hk

theorem spec_im_le (s : v.Specializes h A B f f') (e : v.Extended) :
    f'.im ≤ v.spec h B f.im := by
  have h := spec_map_spec s e le_rfl (s.on.tgt ▸ f.im_le_full) (by rw [Arr.map_full s.on.src])
  rw [spec_full e s.nonneg s.left] at h
  rwa [Arr.map_full s.on'.src] at h

theorem spec_ker_le (s : v.Specializes h A B f f') (e : v.Extended) :
    v.spec h A f.ker ≤ f'.ker := by
  have hle : f'.map (v.spec h A f.ker) ≤ v.spec h B ⊥ :=
    spec_map_spec s e (s.on.src ▸ f.ker_le_full) bot_le (by rw [Arr.map_ker])
  rw [spec_bot e s.nonneg s.right] at hle
  exact (Arr.map_eq_bot_iff (s.on'.src ▸ e.spec_le s.nonneg ⟨s.left, s.on.src ▸ f.ker_le_full⟩)).mp
    (le_bot_iff.mp hle)

theorem spec_equation (s : v.Specializes h A B f f') (e : v.Extended)
    (hc : W.Bundle C) (hd : W.Bundle D) (hg : Arr.On g (W.η.ob C) (W.η.ob D))
    {a b : W.C.Arr} (ha : Arr.On a C A) (hb : Arr.On b D B)
    (sq : Arr.comp (W.η.arr b) g = Arr.comp f (W.η.arr a))
    {x y : W.C.El} (hz : zip (v.red h C) (v.red h D) x y ∈ v.spec h (C.plus D) g.graph) :
    f' (v.redArr h a x) = v.redArr h b y := by
  have hmap : (W.η.arr (HasPlus.plus a b)).map g.graph ≤ f.graph := by
    rw [arr_plusT W.η]
    exact map_graph_le_of_sq (by rw [W.η.src_arr, ha.src, hg.src])
      (by rw [W.η.src_arr, hb.src, hg.tgt]) (by rw [W.η.tgt_arr, ha.tgt, s.on.src])
      (by rw [W.η.tgt_arr, hb.tgt, s.on.tgt]) sq
  have le := e.map_spec s.nonneg (dom_graph hc hd hg) (dom_graph s.left s.right s.on)
    (arr_plus_on ha hb) hmap
  have hredp : v.redArr h (HasPlus.plus a b) = HasPlus.plus (v.redArr h a) (v.redArr h b) := by
    have := mulPlus_nat_on (id_on (v.tape h)) ha hb
    rw [tape_mulPlus v s.nonneg hc hd, tape_mulPlus v s.nonneg s.left s.right,
        Arr.id_comp (by rw [tgt_mul, Ob.tgt_id, tgt_arr_plus, ha.tgt, hb.tgt]; rfl),
        Arr.comp_id (by rw [src_arr_plus]; change (v.redArr h a).src.plus (v.redArr h b).src = _; rw [src_redArr, src_redArr, ha.src, hb.src, red_plus v s.nonneg hc hd])] at this
    exact this
  have hsg : v.spec h (A.plus B) f.graph = f'.graph := s.graph
  rw [hredp, hsg] at le
  have hm := le (Arr.mem_map_of_mem _ hz)
  rw [arr_plus_apply, (redArr_on v ha).src, (redArr_on v hb).src, fst_zip, snd_zip,
      Arr.apply_id (f := v.redArr h a) (redArr_on v ha).src,
      Arr.apply_id (f := v.redArr h b) (redArr_on v hb).src] at hm
  have hm' : zip f'.src f'.tgt (v.redArr h a x) (v.redArr h b y) ∈ f'.graph := by
    simpa only [(redArr_on v ha).tgt, (redArr_on v hb).tgt, s.on'.src, s.on'.tgt] using hm
  exact (zip_mem_graph (f := f') (by rw [s.on'.tgt, ← (redArr_on v hb).tgt]; exact (v.redArr h b).apply_mem y)).mp hm'

theorem spec_plus (s : v.Specializes h A B f f') (t : v.Specializes h C D g g') (e : v.Extended) :
    v.Specializes h (A.plus C) (B.plus D) (HasPlus.plus f g) (HasPlus.plus f' g') := by
  have ha := bundle_plus s.left t.left
  have hb := bundle_plus s.right t.right
  have hu : Arr.On (HasPlus.plus f g) (W.η.ob (A.plus C)) (W.η.ob (B.plus D)) := by
    rw [ob_plusT W.η, ob_plusT W.η]; exact arr_plus_on s.on t.on
  have hz : Arr.On (HasPlus.plus f' g') (v.red h (A.plus C)) (v.red h (B.plus D)) := by
    rw [red_plus v s.nonneg s.left t.left, red_plus v s.nonneg s.right t.right]
    exact arr_plus_on s.on' t.on'
  refine specializes_of_le e s.nonneg ha hb hu hz ?_
  have hle : v.spec h ((A.plus C).plus (B.plus D)) (HasPlus.plus f g).graph ≤
      ((v.red h (A.plus C)).plus (v.red h (B.plus D))).full := by
    rw [← red_plus v s.nonneg ha hb]
    exact e.spec_le s.nonneg (dom_graph ha hb hu)
  intro z hzm
  have hzf := hle hzm
  let x := (v.red h (A.plus C)).fst (v.red h (B.plus D)) z
  let y := (v.red h (A.plus C)).snd (v.red h (B.plus D)) z
  have hy : y ∈ (v.red h (B.plus D)).full := ((v.red h (A.plus C)).snd (v.red h (B.plus D))).apply_mem z
  have hzip : zip (v.red h (A.plus C)) (v.red h (B.plus D)) x y ∈
      v.spec h ((A.plus C).plus (B.plus D)) (HasPlus.plus f g).graph := by
    rw [unzip _ _ hzf]; exact hzm
  have sq1 : Arr.comp (W.η.arr (B.fst D)) (HasPlus.plus f g) =
      Arr.comp f (W.η.arr (A.fst C)) := by
    rw [arr_fstT W.η, arr_fstT W.η]; exact fst_arr_plus s.on.tgt t.on.tgt |>.trans (by rw [s.on.src, t.on.src])
  have sq2 : Arr.comp (W.η.arr (B.snd D)) (HasPlus.plus f g) =
      Arr.comp g (W.η.arr (A.snd C)) := by
    rw [arr_sndT W.η, arr_sndT W.η]; exact snd_arr_plus s.on.tgt t.on.tgt |>.trans (by rw [s.on.src, t.on.src])
  have j := spec_equation s e ha hb hu (fst_on A C) (fst_on B D) sq1 hzip
  have k := spec_equation t e ha hb hu (snd_on A C) (snd_on B D) sq2 hzip
  rw [redArr_fst v s.nonneg s.left t.left, redArr_fst v s.nonneg s.right t.right] at j
  rw [redArr_snd v s.nonneg s.left t.left, redArr_snd v s.nonneg s.right t.right] at k
  rw [← unzip _ _ hzf]
  have hzip' : zip (HasPlus.plus f' g').src (HasPlus.plus f' g').tgt x y ∈ (HasPlus.plus f' g').graph := by
    refine (zip_mem_graph (f := HasPlus.plus f' g') (hz.tgt.symm ▸ hy)).mpr ?_
    rw [arr_plus_apply, s.on'.src, t.on'.src, j, k, s.on'.tgt, t.on'.tgt]
    rw [red_plus v s.nonneg s.right t.right] at hy
    exact unzip _ _ hy
  simpa only [hz.src, hz.tgt] using hzip'

theorem spec_comp (t : v.Specializes h B C g g') (s : v.Specializes h A B f f') (e : v.Extended) :
    v.Specializes h A C (Arr.comp g f) (Arr.comp g' f') := by
  refine specializes_of_ge e s.nonneg s.left t.right (t.on.comp s.on) (t.on'.comp s.on') ?_
  rw [graph_comp_eq s.on'.src (t.on'.src.trans s.on'.tgt.symm),
      graph_comp_eq s.on.src (t.on.src.trans s.on.tgt.symm), ← s.graph]
  have hp := spec_plus (specializes_id e s.nonneg s.left) t e
  exact spec_map_spec hp e (dom_graph s.left s.right s.on).le
    (by rw [← graph_comp_eq s.on.src (t.on.src.trans s.on.tgt.symm)]
        exact (dom_graph s.left t.right (t.on.comp s.on)).le)
    le_rfl

theorem spec_pair (s : v.Specializes h A B f f') (t : v.Specializes h A C g g') (e : v.Extended) :
    v.Specializes h A (B.plus C) (f.pair g) (f'.pair g') := by
  have hk := spec_comp (spec_plus s t e) (specializes_arr e s.nonneg s.left (bundle_plus s.left s.left)
    (pair_on (id_on A) (id_on A))) e
  have eq1 : Arr.comp (HasPlus.plus f g) (W.η.arr (A.id.pair A.id)) = f.pair g := by
    rw [arr_pairT W.η rfl, arr_idT W.η,
        arr_plus_pair rfl s.on.src t.on.src, Arr.comp_id s.on.src, Arr.comp_id t.on.src]
  have eq2 : Arr.comp (HasPlus.plus f' g') (v.redArr h (A.id.pair A.id)) = f'.pair g' := by
    rw [redArr_pair v s.nonneg s.left s.left rfl, redArr_id,
        arr_plus_pair rfl s.on'.src t.on'.src, Arr.comp_id s.on'.src, Arr.comp_id t.on'.src]
  rwa [eq1, eq2] at hk

theorem spec_codiag (e : v.Extended) (hp : 0 ≤ h) (hc : W.Bundle C) :
    v.Specializes h (C.plus C) C ((W.η.ob C).id.copair (W.η.ob C).id)
      ((v.red h C).id.copair (v.red h C).id) := by
  have hk := specializes_arr e hp (bundle_plus hc hc) hc (copair_on (id_on C) (id_on C))
  rw [arr_copairT W.η rfl, arr_idT W.η] at hk
  have hcop : ∀ X : W.C.Ob, X.id.copair X.id = X.fst X + X.snd X := fun X =>
    Arr.ext (by rw [src_copair, Arr.src_add, src_fst, Ob.src_id])
      (by rw [tgt_copair, Arr.tgt_add, tgt_fst, Ob.tgt_id]) fun z => by
        rw [copair_apply (f := X.id) (g := X.id) rfl, Arr.add_apply (f := X.fst X) (g := X.snd X) ⟨rfl, rfl⟩]
        change X.id (X.fst X z) + X.id (X.snd X z) = X.fst X z + X.snd X z
        rw [Ob.id_apply (show (X.fst X).run z ∈ X.full from (X.fst X).apply_mem z),
            Ob.id_apply (show (X.snd X).run z ∈ X.full from (X.snd X).apply_mem z)]
  have hred : v.redArr h (C.id.copair C.id) = (v.red h C).id.copair (v.red h C).id := by
    rw [hcop C, hcop (v.red h C)]
    have hadd : v.redArr h (C.fst C + C.snd C) = v.redArr h (C.fst C) + v.redArr h (C.snd C) :=
      mul_add_arr (v.tape h).id ⟨rfl, rfl⟩
    rw [hadd, redArr_fst v hp hc hc, redArr_snd v hp hc hc]
  rwa [hred] at hk

theorem spec_add (s : v.Specializes h A B f f') (t : v.Specializes h A B g g') (e : v.Extended) :
    v.Specializes h A B (f + g) (f' + g') := by
  have hk := spec_comp (spec_codiag e s.nonneg s.right) (spec_pair s t e) e
  have eq1 : Arr.comp ((W.η.ob B).id.copair (W.η.ob B).id) (f.pair g) = f + g := by
    rw [copair_pair rfl (s.on.src.trans t.on.src.symm) s.on.tgt t.on.tgt,
        Arr.id_comp s.on.tgt, Arr.id_comp t.on.tgt]
  have eq2 : Arr.comp ((v.red h B).id.copair (v.red h B).id) (f'.pair g') = f' + g' := by
    rw [copair_pair rfl (s.on'.src.trans t.on'.src.symm) s.on'.tgt t.on'.tgt,
        Arr.id_comp s.on'.tgt, Arr.id_comp t.on'.tgt]
  rwa [eq1, eq2] at hk

theorem spec_neg (s : v.Specializes h A B f f') (e : v.Extended) :
    v.Specializes h A B (-f) (-f') := by
  have hk := spec_comp s (specializes_arr e s.nonneg s.left s.left (Arr.On.neg (id_on A))) e
  rw [arr_negT W.η, arr_idT W.η, Arr.comp_neg, Arr.comp_id s.on.src,
      redArr_neg, redArr_id, Arr.comp_neg, Arr.comp_id s.on'.src] at hk
  exact hk

theorem spec_sub (s : v.Specializes h A B f f') (t : v.Specializes h A B g g') (e : v.Extended) :
    v.Specializes h A B (f - g) (f' - g') :=
  spec_add s (spec_neg t e) e

theorem spec_red (s : v.Specializes h A B f f') (e : v.Extended)
    (pk : 0 ≤ k) (le : k ≤ h) :
    v.Specializes k A B f (v.redArr k f') := by
  refine ⟨pk, s.left, s.right, s.on, ?_, ?_⟩
  · have := redArr_on (h := k) v s.on'
    rwa [red_red_of_le v pk le A, red_red_of_le v pk le B] at this
  · change v.spec k (A.plus B) f.graph = (v.redArr k f').graph
    have hsg : v.spec h (A.plus B) f.graph = f'.graph := s.graph
    rw [← e.down_spec pk le (dom_graph s.left s.right s.on), hsg]
    unfold Coh.Place.down
    rw [red_plus v s.nonneg s.left s.right, ← s.on'.src, ← s.on'.tgt]
    exact map_reduce_graph_of v pk (s.on'.src.symm ▸ hasRoofRed_red v s.nonneg s.left)
      (s.on'.tgt.symm ▸ hasRoofRed_red v s.nonneg s.right)

theorem spec_down (s : v.Specializes h A B f f') (t : v.Specializes k A B f g')
    (e : v.Extended) (le : k ≤ h) :
    Arr.comp g' (v.down h k A) = Arr.comp (v.down h k B) f' := by
  rw [spec_unique t (spec_red s e t.nonneg le)]
  exact redArr_reduce v k s.on'

end SpecCalc

/-! ### Box profile marginal and Boolean Masks -/

private lemma m_profile_eq {G : QGroup} (i : Intensity G) (B : Box) : i.m B.profile = B.mass := by
  unfold Intensity.m
  rw [Box.hypo_profile]
  calc i.μ.real (B.strip ×ˢ Ico 0 B.h)
      = (i.μ.map (fun x => (x.1.t, x.2))).real (Ioo B.lo B.hi ×ˢ Ico 0 B.h) := by
        exact (congrArg ENNReal.toReal (Measure.map_apply
          (f := fun x : Z G × ℝ => (x.1.t, x.2))
          ((Z.continuous_t.comp continuous_fst).prodMk continuous_snd).measurable
          (measurableSet_Ioo.prod measurableSet_Ico))).symm
    _ = ((volume : Measure ℝ).prod (volume.restrict (Ici (0 : ℝ)))).real
          (Ioo B.lo B.hi ×ˢ Ico 0 B.h) := by rw [i.marginal]
    _ = B.mass := by
        rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
            Measure.restrict_apply measurableSet_Ico,
            inter_eq_left.mpr Ico_subset_Ici_self, Real.volume_Ioo, Real.volume_Ico,
            sub_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr B.lo_lt_hi.le),
            ENNReal.toReal_ofReal B.h_nonneg, Box.mass, Band.ell, mul_comm]

section MasksAux
variable {C : Sheet} {α : Type*} [MeasurableSpace α]
  {X : C.Ob} {f : Set α → C.Arr} (h : Masks X f) {m : Set α}
include h

private theorem masks_proj (hm : MeasurableSet m) : IsProj (f m) X :=
  ⟨h.on m, by rw [← h.inter hm hm, inter_self]⟩

private theorem masks_compl_rest (hm : MeasurableSet m) : f mᶜ = rest (f m) := by
  rw [h.compl hm, rest, (h.on m).src]

private theorem masks_im_compl (hm : MeasurableSet m) : (f mᶜ).im = (f m).ker := by
  rw [masks_compl_rest h hm, isProj_im_rest (masks_proj h hm)]

private theorem masks_ker_compl (hm : MeasurableSet m) : (f mᶜ).ker = (f m).im := by
  rw [← masks_im_compl h hm.compl, compl_compl]

end MasksAux

section BaseAux
variable {W : Coh} {P : GoodSet} {G : QGroup} {F : Conjectures.Bsd.SeedC07.PhaseRF W P G}

private theorem base_masks (hF : F.Base) (B : Box) (w : ℝ) :
    Masks (W.η.ob (F.fam.S B w)) (F.proj B w) where
  on := F.proj_on B w
  univ := hF.proj_univ B w
  compl := hF.proj_compl B w
  inter := hF.proj_inter B w

private theorem base_rk_slot (hF : F.Base) (B : Box) (w : ℝ) :
    (W.η.ob (F.fam.S B w)).rk = F.fam.ρ * B.mass := by
  rw [← Ob.len_id, ← hF.proj_univ B w, hF.len_proj B w MeasurableSet.univ,
      show B.profile.piece univ = (B.profile : Profile G) by
        apply Profile.ext; intro z
        rw [Profile.piece_apply _ MeasurableSet.univ, indicator_of_mem (mem_univ z)],
      m_profile_eq]

private theorem base_proj_strip (hF : F.Base) (B : Box) (w : ℝ) :
    F.proj B w (B.band.strip (G := G)) = (W.η.ob (F.fam.S B w)).id := by
  have hp : B.profile.piece (B.band.strip (G := G)) = (B.profile : Profile G) := by
    apply Profile.ext; intro z
    rw [Profile.piece_apply _ B.band.measurableSet_strip]
    by_cases hz : z ∈ B.band.strip (G := G)
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, B.profile_of_notMem hz]
  have hep : (F.proj B w (B.band.strip (G := G))).Epi := Arr.epi_of_le (by
    rw [F.tgt_proj, base_rk_slot hF B w, hF.len_proj B w B.band.measurableSet_strip,
        hp, m_profile_eq])
  exact (epi_cancel_iff hep (by rw [F.src_proj, F.tgt_proj]) (by rw [F.tgt_proj, Ob.src_id])).mp
    ((masks_proj (base_masks hF B w) B.band.measurableSet_strip).idem.trans
      (Arr.id_comp (F.tgt_proj B w _)).symm)

end BaseAux

/-! ### Phase projector specialization proof -/

section LocalProofAux
variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} {F : Conjectures.Bsd.SeedC07.PhaseRF W P G}

private theorem square {p : Nat.Primes} {d : ℝ} {A B : W.C.Ob}
    {f g : W.G.Arr} {f' g' : W.C.Arr} {a : W.C.Arr}
    (sf : (W.place (some p)).Specializes d A A f f')
    (sg : (W.place (some p)).Specializes d B B g g')
    (ha : Arr.On a A B)
    (sq : Arr.comp g (W.η.arr a) = Arr.comp (W.η.arr a) f) :
    Arr.comp g' ((W.place (some p)).redArr d a) =
      Arr.comp ((W.place (some p)).redArr d a) f' := by
  have e := W.extended (some p)
  have sa := specializes_arr e sf.nonneg sf.left sg.left ha
  refine spec_unique (spec_comp sg sa e) ?_
  rw [sq]
  exact spec_comp sa sf e

private theorem buildLocal (h : F.Valid) {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) :
    Conjectures.Bsd.ClosureStFinishService.LocalAux.Local F p d := by
  have e := W.extended (some p)
  have sp {B w m} (hm : MeasurableSet m) :=
    specializable_spec (h.specializable hp hd B w hm)
  have masks (B : Box) (w : ℝ) :
      Masks ((W.place (some p)).red d (F.fam.S B w)) (F.loc p d B w) := by
    have sid := specializes_id e hd (sp (B := B) (w := w) MeasurableSet.univ).left
    refine ⟨fun m => shadow_on (W.place (some p)) d _ _ _, ?_, ?_, ?_⟩
    · refine spec_unique (sp MeasurableSet.univ) ?_
      rw [h.proj_univ]; exact sid
    · intro m hm
      refine spec_unique (sp hm.compl) ?_
      rw [h.proj_compl B w hm]
      exact spec_sub sid (sp hm) e
    · intro m n hm hn
      refine spec_unique (sp (hm.inter hn)) ?_
      rw [h.proj_inter B w hm hn]
      exact spec_comp (sp hm) (sp hn) e
  have im_eq (B : Box) (w : ℝ) {m : Set (Z G)} (hm : MeasurableSet m) :
      (F.loc p d B w m).im =
        (W.place (some p)).spec d (F.fam.S B w) (F.proj B w m).im := by
    refine le_antisymm (spec_im_le (sp hm) e) ?_
    rw [← masks_ker_compl (masks B w) hm, ← masks_ker_compl (base_masks h.toBase B w) hm]
    exact spec_ker_le (sp hm.compl) e
  exact {
    masks := masks
    im_spec := im_eq
    ker_spec := fun B w m hm => by
      rw [← masks_im_compl (masks B w) hm, ← masks_im_compl (base_masks h.toBase B w) hm]
      exact im_eq B w hm.compl
    strip := fun B w => by
      have s := sp (B := B) (w := w) B.band.measurableSet_strip
      refine spec_unique s ?_
      rw [base_proj_strip h.toBase B w]
      exact specializes_id e hd s.left
    len_eval := fun ω B w m hm => by
      change ω.len (F.loc p d B w m).im = d * len (F.proj B w m)
      rw [im_eq B w hm]
      exact ω.len_spec hd (e.dom ⟨(sp hm).left, (F.tgt_proj B w m) ▸ (F.proj B w m).im_le_full⟩)
    res := fun B A w m hm =>
      square (sp hm) (sp hm) (h.rf.valid.res B A w) (h.proj_res B A w hm)
    rad := fun B q u v m hm =>
      square (sp hm) (sp hm) ((h.rf.valid.slot B).rad q u v) (h.proj_rad B q u v hm)
    down := fun hk le B w m hm =>
      spec_down (sp hm) (specializable_spec (h.specializable hp hk B w hm)) e le
    hom := fun h' _ hf B w m hm =>
      square (sp hm) (specializable_spec (h'.specializable hp hd B w hm))
        (hf.fam.on (SlotV.slot B w)) (hf.proj B w hm)
  }

end LocalProofAux

end Conjectures.Bsd.ClosureStFinishService.LocalAux

theorem Conjectures.Bsd.ClosureStFinishService.LocalAux.localTheory :
    Conjectures.Bsd.ClosureStFinishService.LocalAux.LocalTheory :=
  ⟨fun h => Conjectures.Bsd.ClosureStFinishService.LocalAux.buildLocal h⟩
