import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase2Sig
import Conjectures.Bsd.ClosureP06PushThm.CohProps
import Conjectures.Bsd.ClosureP06PushThm.RFTransport

noncomputable section

namespace Conjectures.Bsd.ClosureP06PushThm.P06Push

open Set Filter MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet.Map.Total

/-! ## Section 5: Specializes, shadow, loc, Transport, and Rotation.push.Haar -/

section SpecAndTransport

lemma shadow_eq {W : Coh} {v : W.Place} {h : ℝ} {A B : W.C.Ob}
    {f : W.G.Arr} {g : W.C.Arr} (hs : v.Specializes h A B f g) :
    v.shadow h A B f = g := by
  unfold Coh.Place.shadow
  have hex : ∃ g', v.Specializes h A B f g' := ⟨g, hs⟩
  rw [dite_eq_left hex]
  have hs' := hex.choose_spec
  have hpar : hex.choose.Par g := ⟨hs'.on'.src.trans hs.on'.src.symm, hs'.on'.tgt.trans hs.on'.tgt.symm⟩
  exact (Arr.graph_inj hpar).mp (hs'.graph.symm.trans hs.graph)

lemma push_specializes {W V : Coh} [W.Here] [V.Here] (f : Coh.Strong W V) [f.toMap.Here]
    {p : Nat.Primes} {d : ℝ} {X Y : W.C.Ob} {u : W.G.Arr} {g : W.C.Arr}
    (hs : (W.place (some p)).Specializes d X Y u g) :
    (V.place (some p)).Specializes d (f.c.ob X) (f.c.ob Y) (f.g.arr u) (f.c.arr g) where
  nonneg := hs.nonneg
  left := f.toMap.bundle hs.left
  right := f.toMap.bundle hs.right
  on := ⟨by rw [f.g.src_arr, hs.on.src, f.toMap.eta_ob],
         by rw [f.g.tgt_arr, hs.on.tgt, f.toMap.eta_ob]⟩
  on' := ⟨by rw [f.c.src_arr, hs.on'.src, map_red f.toMap],
          by rw [f.c.tgt_arr, hs.on'.tgt, map_red f.toMap]⟩
  graph := by
    have hhost : W.Host (X.plus Y) u.graph := by
      refine ⟨?_, ?_⟩
      · rw [W.bundle_iff]
        intro U hU hηU
        have h1 : (X.fst Y).map U = ⊥ := by
          apply (W.bundle_iff _).mp hs.left ((X.fst Y).map_le_full U)
          rw [map_cut_map W.η (X.fst Y) (by rw [Ob.src_fst]; exact hU), hηU, Arr.map_bot]
        have h2 : (X.snd Y).map U = ⊥ := by
          apply (W.bundle_iff _).mp hs.right ((X.snd Y).map_le_full U)
          rw [map_cut_map W.η (X.snd Y) (by rw [Ob.src_snd]; exact hU), hηU, Arr.map_bot]
        apply bot_unique
        intro z hz
        have hzf : X.fst Y z = 0 := by
          have : X.fst Y z ∈ (X.fst Y).map U := Arr.mem_map.mpr ⟨z, hz, rfl⟩
          rw [h1] at this; exact this
        have hzs : X.snd Y z = 0 := by
          have : X.snd Y z ∈ (X.snd Y).map U := Arr.mem_map.mpr ⟨z, hz, rfl⟩
          rw [h2] at this; exact this
        have hzip := Ob.zip_fst_snd (X := X) (Y := Y) z
        change X.zip Y (X.fst Y z) (X.snd Y z) = W.C.pr (X.plus Y) z at hzip
        rw [hzf, hzs, Ob.zip_zero_zero, W.C.pr_self _ (hU hz)] at hzip
        exact hzip.symm
      · rw [map_ob_plus W.η]
        exact hs.on.graph_le_full
    have hspec := (f.toMap.place (some p)).spec hs.nonneg hhost
    change (V.place (some p)).spec d ((f.c.ob X).plus (f.c.ob Y)) (f.g.arr u).graph = (f.c.arr g).graph
    rw [← map_ob_plus f.c, ← map_cut_graph f.g, ← hspec]
    change f.c.cut ((W.place (some p)).spec d (HasPlus.plus X Y) u.graph) = (f.c.arr g).graph
    rw [hs.graph, map_cut_graph f.c]

lemma push_loc {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (h : F.Valid) (f : Coh.Strong W V) [f.toMap.Here]
    {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d) (B : Box) (w : ℝ)
    {m : Set (Z G)} (hm : MeasurableSet m) :
    (F.push f).loc p d B w m = f.c.arr (F.loc p d B w m) := by
  obtain ⟨g, hg⟩ := h.specializable hp hd B w hm
  have h1 : F.loc p d B w m = g := shadow_eq hg
  have h2 : (F.push f).loc p d B w m = f.c.arr g := shadow_eq (push_specializes f hg)
  rw [h1, h2]

/-! ### Killed / Local / right_unit for v.red d X -/

lemma epi_id_mul {C : Sheet} [C.Tensor] [C.RightExact] (X : C.Ob) {f : C.Arr} (hf : f.Epi) :
    (X.id * f).Epi := by
  have hnat := Tensor.braid_nat f X.id
  rw [Ob.tgt_id, Ob.src_id] at hnat
  have hswap_epi : ∀ A B : C.Ob, (A.swap B).Epi := fun A B => by
    have hon : (A.swap B).On (A * B) (B * A) := Tensor.braid_on A B
    exact Arr.epi_of_right_inv (g := B.swap A) (by rw [hon.tgt]; exact Tensor.braid_braid A B)
  have hsw_tgt : (f.tgt.swap X).On (f.tgt * X) (X * f.tgt) := Tensor.braid_on f.tgt X
  have he2 : ((f.tgt.swap X).comp (f * X.id)).Epi :=
    (hswap_epi f.tgt X).comp (RightExact.epi X hf)
      (by rw [Tensor.tgt_mul, Ob.tgt_id, hsw_tgt.src])
  have h3 : ((X.id * f).comp (f.src.swap X)).Epi := hnat ▸ he2
  exact h3.of_comp

lemma killed_tape {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 ≤ d) :
    v.Killed d (v.tape d) := by
  refine ⟨hd, ?_⟩
  unfold Coh.Place.power Coh.Place.incoming
  let ι := W.incl (v.line (-d)) 1
  let π := v.tapeProj d
  have hbw : W.Below (v.line (-d)) 1 := (below_line_one_iff v d).mpr hd
  have hι : ι.On (v.line (-d)) 1 := by
    unfold ι Coh.incl Coh.lift
    rw [dite_eq_left hbw.toIntegral]
    exact hbw.toIntegral.lift.choose_spec.1
  have hπ_on : π.On 1 (v.tape d) := ⟨Ob.src_proj .., Ob.tgt_proj ..⟩
  have hπ_epi : π.Epi := Ob.epi_proj 1 ι.im
  have hπι : π.comp ι = (v.line (-d)).zero (v.tape d) := by
    have him : ι.im ≤ (1 : W.C.Ob).full := by rw [← hι.tgt]; exact ι.im_le_full
    have hker : π.ker = ι.im := Ob.ker_proj him
    refine Arr.ext hι.src (Ob.tgt_proj ..) fun x => ?_
    have hx : ι x ∈ π.ker := by
      rw [hker]
      exact Arr.mem_im.mpr ⟨ι.src.id x, ι.src.id_mem x, by rw [Arr.apply_id (f := ι) rfl]⟩
    exact (Arr.mem_ker.mp hx).2
  have hcomp : (ι * (v.tape d).id).comp ((v.line (-d)).id * π) =
      (v.line (-d)).zero (v.tape d) := by
    have h1 : (ι * (v.tape d).id).comp ((v.line (-d)).id * π) = ι * π := by
      rw [← Tensor.comp_mul_comp (by rw [Ob.tgt_id, hι.src]) (by rw [hπ_on.tgt, Ob.src_id]),
        Arr.comp_id hι.src, Arr.id_comp hπ_on.tgt]
    have h2 : ι * π = ((1 : W.C.Ob).id * π).comp (ι * (1 : W.C.Ob).id) := by
      rw [← Tensor.comp_mul_comp (by rw [hι.tgt, Ob.src_id]) (by rw [Ob.tgt_id, hπ_on.src]),
        Arr.id_comp hι.tgt, Arr.comp_id hπ_on.src]
    rw [h1, h2, Tensor.id_one, one_mul, mul_one, hπι]
  have hepi : ((v.line (-d)).id * π).Epi := epi_id_mul (v.line (-d)) hπ_epi
  have hmid : ((v.line (-d)).id * π).tgt = (ι * (v.tape d).id).src := by
    rw [Tensor.tgt_mul, Tensor.src_mul, Ob.tgt_id, Ob.src_id, hπ_on.tgt, hι.src]
  rw [← hepi.im_comp hmid, hcomp]
  apply bot_unique
  intro z hz
  obtain ⟨y, _, rfl⟩ := Arr.mem_im.mp hz
  exact Cut.zero_mem _

lemma killed_red {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 ≤ d) (X : W.C.Ob) :
    v.Killed d (v.red d X) := by
  refine ⟨hd, ?_⟩
  unfold Coh.Place.power Coh.Place.incoming Coh.Place.red
  rw [Tensor.id_mul, ← mul_assoc, im_right]
  change v.power d (v.tape d) * X.full = ⊥
  rw [(killed_tape v hd).power, Rectangle.bot_mul]

lemma local_red {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 ≤ d) (X : W.C.Ob) :
    v.Local (v.red d X) :=
  ⟨d, killed_red v hd X⟩

lemma tor_of_killed {W : Coh} [W.Strict] {v : W.Place} {d : ℝ} {A : W.C.Ob}
    (hk : v.Killed d A) : W.Tor A := by
  unfold Coh.Tor Coh.r
  rw [← Ob.len_full]
  have hbw : W.Below (v.line (-d)) 1 := (below_line_one_iff v d).mpr hk.nonneg
  have hηι : W.η.arr (W.incl (v.line (-d)) 1) = (W.η.ob (v.line (-d))).id := by
    unfold Coh.incl Coh.lift
    rw [dite_eq_left hbw.toIntegral]
    exact hbw.toIntegral.lift.choose_spec.2
  have hη : W.η.arr (v.incoming d A) = (W.η.ob A).id := by
    unfold Coh.Place.incoming
    rw [eta_right, hηι, (v.isLine (-d)).eta, Tensor.id_one, one_mul]
  have h0 : (W.η.ob A).full = ⊥ := by
    have him := map_cut_im W.η (v.incoming d A)
    rw [show (v.incoming d A).im = v.power d A from rfl, hk.power, map_cut_bot W.η,
      hη, Ob.im_id] at him
    exact him.symm
  rw [h0, Cut.len_bot]

lemma roof_tape {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 < d) :
    Coh.Strict.roof (v.tape d) = v.tapeProj d := by
  have hbw : W.Below (v.line (-d)) 1 := (below_line_one_iff v d).mpr hd.le
  let ι := W.incl (v.line (-d)) 1
  have hspec : ι.On (v.line (-d)) 1 ∧ W.η.arr ι = (W.η.ob (v.line (-d))).id := by
    unfold ι Coh.incl Coh.lift
    rw [dite_eq_left hbw.toIntegral]
    exact hbw.toIntegral.lift.choose_spec
  have him : ι.im ≤ (1 : W.C.Ob).full := by rw [← hspec.1.tgt]; exact ι.im_le_full
  have hnb : ¬ W.Bundle (v.tape d) := by
    intro hb
    have htor := tor_of_killed (killed_tape v hd.le)
    have h0 : (v.tape d).full = ⊥ := by
      apply (W.bundle_iff _).mp hb le_rfl
      rw [map_cut_full W.η]
      exact Cut.len_eq_zero.mp (by rw [Ob.len_full]; exact htor)
    have hm : ι.Mono := by
      rw [Arr.Mono]
      apply (W.bundle_iff _).mp (v.isLine (-d)).bundle (by rw [← hspec.1.src]; exact ι.ker_le_full)
      rw [map_cut_ker W.η ι, hspec.2]
      exact (Ob.iso_id _).1
    have hch := W.charge.map ι le_rfl
    rw [show ι.map ι.src.full = ι.im from rfl, inf_eq_right.mpr ι.ker_le_full,
      hspec.1.src, hm.ker, W.charge.zero, add_zero] at hch
    have hq := W.charge.obj_quot 1 ι.im him
    change W.d (v.tape d) = W.d 1 - W.charge ι.im at hq
    have hdt0 : W.d (v.tape d) = 0 := by unfold Coh.d; rw [h0, W.charge.zero]
    rw [hdt0, d_one', show W.charge ι.im = W.d (v.line (-d)) from hch, v.d_line (-d)] at hq
    have hpos : 0 < v.weight * d := mul_pos v.pos hd
    linarith
  have hrq := Coh.Strict.roof_quot (W := W) him hnb
  rw [Coh.Strict.roof_id W.bundle_one, Arr.comp_id (Ob.src_proj 1 ι.im)] at hrq
  exact hrq

lemma right_unit_killed {W : Coh} [W.Strict] {v : W.Place} {d : ℝ} {X : W.C.Ob}
    (hk : v.Killed d X) {U : W.C.Cut} (hu : U ≤ X.full) :
    U * (v.tape d).full = U := by
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : X.full = ⊥ := by
      have hp := hk.power
      unfold Coh.Place.power Coh.Place.incoming at hp
      have hi1 : W.incl (v.line (-0)) 1 = (1 : W.C.Ob).id := by
        rw [neg_zero, v.zero]
        have hb : W.Below 1 1 := v.zero ▸ v.mono le_rfl
        have hspec : (W.incl 1 1).On 1 1 ∧ W.η.arr (W.incl 1 1) = (W.η.ob 1).id := by
          unfold Coh.incl Coh.lift
          rw [dite_eq_left hb.toIntegral]
          exact hb.toIntegral.lift.choose_spec
        exact lift_unique W.bundle_one hspec.1 ⟨rfl, rfl⟩ (hspec.2.trans (map_arr_id W.η 1).symm)
      rw [hi1, Tensor.id_one, one_mul, Ob.im_id] at hp
      exact hp
    have hu0 : U = ⊥ := le_bot_iff.mp (hu.trans h0.le)
    rw [hu0, Rectangle.bot_mul]
  have hdpos : 0 < d := lt_of_le_of_ne hk.nonneg (Ne.symm hd0)
  let π := v.tapeProj d
  let f := X.id * π
  have hπ_on : π.On 1 (v.tape d) := ⟨Ob.src_proj .., Ob.tgt_proj ..⟩
  have hπ_epi : π.Epi := Ob.epi_proj 1 _
  have hf_on : f.On X (X * v.tape d) := by
    have h := on_right (show X.id.On X X from ⟨rfl, rfl⟩) (1 : W.C.Ob)
    exact ⟨by rw [Tensor.src_mul, Ob.src_id, hπ_on.src, mul_one],
           by rw [Tensor.tgt_mul, Ob.tgt_id, hπ_on.tgt]⟩
  -- Prove f.Iso via π * X.id and swap
  have hred_iso : (π * X.id).Iso := by
    refine ⟨?_, RightExact.epi X hπ_epi⟩
    let ι := W.incl (v.line (-d)) 1
    have hbw : W.Below (v.line (-d)) 1 := (below_line_one_iff v d).mpr hk.nonneg
    have hι : ι.On (v.line (-d)) 1 := by
      unfold ι Coh.incl Coh.lift
      rw [dite_eq_left hbw.toIntegral]
      exact hbw.toIntegral.lift.choose_spec.1
    have him : ι.im ≤ (1 : W.C.Ob).full := by rw [← hι.tgt]; exact ι.im_le_full
    have hex : Exact ι π := ⟨hι.tgt.trans (Ob.src_proj ..).symm, (Ob.ker_proj him).symm⟩
    have hexR : Exact (ι * X.id) (π * X.id) := RightExact.exact X hex hπ_epi
    rw [Arr.Mono, ← hexR.eq]
    exact hk.power
  have hf_iso : f.Iso := by
    have hnat := Tensor.braid_nat π X.id
    rw [Ob.src_id, Ob.tgt_id, hπ_on.src, hπ_on.tgt] at hnat
    have hsw : ∀ A B : W.C.Ob, (A.swap B).Iso := fun A B => by
      have hon : (A.swap B).On (A * B) (B * A) := Tensor.braid_on A B
      exact ⟨Arr.mono_of_left_inv (g := B.swap A) (by rw [hon.src]; exact Tensor.braid_braid B A),
             Arr.epi_of_right_inv (g := B.swap A) (by rw [hon.tgt]; exact Tensor.braid_braid A B)⟩
    have h1 : (f.comp ((1 : W.C.Ob).swap X)).Iso := by
      change ((X.id * π).comp (Tensor.braid 1 X)).Iso
      rw [← hnat]
      have hsw_t : ((v.tape d).swap X).On (v.tape d * X) (X * v.tape d) := Tensor.braid_on (v.tape d) X
      exact (hsw (v.tape d) X).comp hred_iso
        (by rw [Tensor.tgt_mul, Ob.tgt_id, hπ_on.tgt, hsw_t.src])
    have h2 : (f.comp ((1 : W.C.Ob).swap X)).comp (X.swap 1) = f := by
      rw [Arr.comp_assoc,
        show ((1 : W.C.Ob).swap X).comp (X.swap 1) = (X * 1).id from Tensor.braid_braid 1 X,
        Arr.comp_id (by rw [hf_on.src, mul_one])]
    rw [← h2]
    have hsw1 : ((1 : W.C.Ob).swap X).On (1 * X) (X * 1) := Tensor.braid_on 1 X
    have hsw2 : (X.swap 1).On (X * 1) (1 * X) := Tensor.braid_on X 1
    exact h1.comp (hsw X 1) (by rw [hsw2.tgt, Arr.src_comp, hsw1.src])
  have htorX : W.Tor X := tor_of_killed hk
  have hηX0 : W.η.ob X = 0 :=
    Sheet.StrictZero.eq_zero (W.η.ob X) (Cut.len_eq_zero.mp (by rw [Ob.len_full]; exact htorX))
  have hηf : W.η.arr f = (W.η.ob f.src).id := by
    have hsrc0 : (W.η.arr f).src = 0 := by rw [W.η.src_arr, hf_on.src, hηX0]
    have htgt0 : (W.η.arr f).tgt = 0 := by
      rw [W.η.tgt_arr, hf_on.tgt, ob_mul_eta, hηX0]
      exact Sheet.StrictZero.eq_zero _ (by rw [Rectangle.full_mul, Ob.full_zero, Rectangle.bot_mul])
    have hid0 : (W.η.ob f.src).id.src = 0 := by rw [Ob.src_id, hf_on.src, hηX0]
    have hidt0 : (W.η.ob f.src).id.tgt = 0 := by rw [Ob.tgt_id, hf_on.src, hηX0]
    refine Arr.ext (hsrc0.trans hid0.symm) (htgt0.trans hidt0.symm) fun x => ?_
    have hm1 : (W.η.arr f).run x ∈ (0 : W.G.Ob).full := htgt0 ▸ (W.η.arr f).apply_mem x
    have hm2 : (W.η.ob f.src).id.run x ∈ (0 : W.G.Ob).full := hidt0 ▸ (W.η.ob f.src).id.apply_mem x
    rw [Ob.full_zero] at hm1 hm2
    exact (show (W.η.arr f).run x = 0 from hm1).trans (show (W.η.ob f.src).id.run x = 0 from hm2).symm
  have hef : f = X.id := by
    suffices f = f.src.id by rwa [hf_on.src] at this
    apply Coh.Strict.compare (W := W) hf_iso hηf
    rw [hf_on.src, hf_on.tgt]
    intro hnb
    have hnb' : ¬ W.Bundle (X * v.tape d) := fun hb =>
      hnb (bundle_of_iso hf_iso (by rwa [hf_on.tgt]) |> fun h => by rwa [hf_on.src] at h)
    rw [Coh.Strict.roof_mul hnb', roof_tape v hdpos]
    have h1 : f.comp (Coh.Strict.roof X) = (X.id * π).comp (Coh.Strict.roof X * (1 : W.C.Ob).id) := by
      rw [Tensor.id_one, mul_one]
    rw [h1, ← Tensor.comp_mul_comp (by rw [Coh.Strict.roof_tgt, Ob.src_id])
      (by rw [Ob.tgt_id, hπ_on.src]), Arr.id_comp (Coh.Strict.roof_tgt X), Arr.comp_id hπ_on.src]
  have hd := Rectangle.map_mul (f := X.id) (g := π)
    (show U ≤ X.id.src.full from hu)
    (show (1 : W.C.Ob).full ≤ π.src.full by rw [hπ_on.src])
  rw [show π.map (1 : W.C.Ob).full = π.im by rw [Arr.im, hπ_on.src], hπ_epi.im, hπ_on.tgt,
    Rectangle.full_one, mul_one, show X.id * π = X.id from hef, Ob.map_id, inf_eq_left.mpr hu] at hd
  exact hd.symm

/-! ### Distributivity (X + Y) * A ≅ (X * A) + (Y * A) for right_specializes -/

lemma arr_comp_add {C : Sheet} (f : C.Arr) {g h : C.Arr} (hp : g.Par h) :
    f.comp (g + h) = f.comp g + f.comp h := by
  have hp' : (f.comp g).Par (f.comp h) := ⟨by rw [Arr.src_comp, Arr.src_comp, hp.src], rfl⟩
  refine Arr.ext (by rw [Arr.src_comp, Arr.src_add, Arr.src_add, Arr.src_comp])
    (by rw [Arr.tgt_comp, Arr.tgt_add, Arr.tgt_comp]) fun x => ?_
  rw [Arr.comp_apply, Arr.add_apply hp, map_add, Arr.add_apply hp', Arr.comp_apply, Arr.comp_apply]

lemma snd_comp_pair {C : Sheet} (f g : C.Arr) (h : f.src = g.src) :
    (f.tgt.snd g.tgt).comp (f.pair g) = g := by
  refine Arr.ext (by rw [Arr.src_comp, Arr.src_pair, h]) (by rw [Arr.tgt_comp, Ob.tgt_snd]) fun x => ?_
  rw [Arr.comp_apply, Arr.pair_apply h, Ob.snd_zip, Arr.id_apply_apply (f := g) rfl]

def distArr {C : Sheet} [C.Tensor] (X Y A : C.Ob) : C.Arr :=
  (X.fst Y * A.id).pair (X.snd Y * A.id)

def distInvArr {C : Sheet} [C.Tensor] (X Y A : C.Ob) : C.Arr :=
  (X.inl Y * A.id).copair (X.inr Y * A.id)

lemma distArr_on {C : Sheet} [C.Tensor] (X Y A : C.Ob) :
    (distArr X Y A).On ((X.plus Y) * A) ((X * A).plus (Y * A)) :=
  ⟨by unfold distArr; rw [Arr.src_pair, Tensor.src_mul, Ob.src_fst, Ob.src_id],
   by unfold distArr; rw [Arr.tgt_pair, Tensor.tgt_mul, Tensor.tgt_mul, Ob.tgt_fst, Ob.tgt_snd, Ob.tgt_id]⟩

lemma distInvArr_on {C : Sheet} [C.Tensor] (X Y A : C.Ob) :
    (distInvArr X Y A).On ((X * A).plus (Y * A)) ((X.plus Y) * A) :=
  ⟨by unfold distInvArr Arr.copair; rw [Arr.src_add, Arr.src_comp, Ob.src_fst, Tensor.src_mul, Tensor.src_mul, Ob.src_inl, Ob.src_inr, Ob.src_id],
   by unfold distInvArr Arr.copair; rw [Arr.tgt_add, Arr.tgt_comp, Tensor.tgt_mul, Ob.tgt_inl, Ob.tgt_id]⟩

lemma fst_comp_distArr {C : Sheet} [C.Tensor] (X Y A : C.Ob) :
    ((X * A).fst (Y * A)).comp (distArr X Y A) = X.fst Y * A.id := by
  unfold distArr
  have ht1 : (X.fst Y * A.id).tgt = X * A := by rw [Tensor.tgt_mul, Ob.tgt_fst, Ob.tgt_id]
  have ht2 : (X.snd Y * A.id).tgt = Y * A := by rw [Tensor.tgt_mul, Ob.tgt_snd, Ob.tgt_id]
  have := Arr.fst_comp_pair (X.fst Y * A.id) (X.snd Y * A.id)
  rwa [ht1, ht2] at this

lemma snd_comp_distArr {C : Sheet} [C.Tensor] (X Y A : C.Ob) :
    ((X * A).snd (Y * A)).comp (distArr X Y A) = X.snd Y * A.id := by
  unfold distArr
  have hsrc : (X.fst Y * A.id).src = (X.snd Y * A.id).src := by
    rw [Tensor.src_mul, Tensor.src_mul, Ob.src_fst, Ob.src_snd]
  have ht1 : (X.fst Y * A.id).tgt = X * A := by rw [Tensor.tgt_mul, Ob.tgt_fst, Ob.tgt_id]
  have ht2 : (X.snd Y * A.id).tgt = Y * A := by rw [Tensor.tgt_mul, Ob.tgt_snd, Ob.tgt_id]
  have := snd_comp_pair (X.fst Y * A.id) (X.snd Y * A.id) hsrc
  rwa [ht1, ht2] at this

lemma dist_comp_inv {C : Sheet} [C.Tensor] (X Y A : C.Ob) :
    (distArr X Y A).comp (distInvArr X Y A) = ((X * A).plus (Y * A)).id := by
  have hs1 : (X.inl Y * A.id).src = X * A := by rw [Tensor.src_mul, Ob.src_inl, Ob.src_id]
  have hs2 : (X.inr Y * A.id).src = Y * A := by rw [Tensor.src_mul, Ob.src_inr, Ob.src_id]
  have hp : ((X.inl Y * A.id).comp ((X.inl Y * A.id).src.fst (X.inr Y * A.id).src)).Par
      ((X.inr Y * A.id).comp ((X.inl Y * A.id).src.snd (X.inr Y * A.id).src)) :=
    ⟨rfl, by rw [Arr.tgt_comp, Arr.tgt_comp, Tensor.tgt_mul, Tensor.tgt_mul, Ob.tgt_inl, Ob.tgt_inr]⟩
  have h1 : ((X * A).fst (Y * A)).comp ((distArr X Y A).comp (distInvArr X Y A)) =
      (X * A).fst (Y * A) := by
    rw [← Arr.comp_assoc, fst_comp_distArr]
    unfold distInvArr Arr.copair
    rw [arr_comp_add _ hp, ← Arr.comp_assoc, ← Arr.comp_assoc,
      ← comp_right (Ob.tgt_inl X Y) A, Ob.fst_inl,
      ← comp_right (Ob.tgt_inr X Y) A, Ob.fst_inr,
      zero_right, ← Tensor.id_mul, hs1, hs2, Arr.id_comp (Ob.tgt_fst _ _)]
    refine Arr.ext (by rw [Arr.src_add, Ob.src_fst]) (by rw [Arr.tgt_add, Ob.tgt_fst]) fun z => ?_
    have hp2 : ((X * A).fst (Y * A)).Par (((Y * A).zero (X * A)).comp ((X * A).snd (Y * A))) := ⟨rfl, rfl⟩
    rw [Arr.add_apply hp2]
    change (X * A).fst (Y * A) z + 0 = (X * A).fst (Y * A) z
    exact add_zero _
  have h2 : ((X * A).snd (Y * A)).comp ((distArr X Y A).comp (distInvArr X Y A)) =
      (X * A).snd (Y * A) := by
    rw [← Arr.comp_assoc, snd_comp_distArr]
    unfold distInvArr Arr.copair
    rw [arr_comp_add _ hp, ← Arr.comp_assoc, ← Arr.comp_assoc,
      ← comp_right (Ob.tgt_inl X Y) A, Ob.snd_inl,
      ← comp_right (Ob.tgt_inr X Y) A, Ob.snd_inr,
      zero_right, ← Tensor.id_mul, hs1, hs2, Arr.id_comp (Ob.tgt_snd _ _)]
    refine Arr.ext (by rw [Arr.src_add, Arr.src_comp, Ob.src_fst, Ob.src_snd])
      (by rw [Arr.tgt_add, Arr.tgt_comp, Ob.tgt_snd]; rfl) fun z => ?_
    have hp2 : (((X * A).zero (Y * A)).comp ((X * A).fst (Y * A))).Par ((X * A).snd (Y * A)) := ⟨rfl, rfl⟩
    rw [Arr.add_apply hp2]
    change 0 + (X * A).snd (Y * A) z = (X * A).snd (Y * A) z
    exact zero_add _
  refine prExt (binaryStack (X * A) (Y * A))
    ((distArr_on X Y A).comp (distInvArr_on X Y A)) ⟨rfl, rfl⟩ fun b => ?_
  cases b
  · exact h1.trans (Arr.comp_id (Ob.src_fst _ _)).symm
  · exact h2.trans (Arr.comp_id (Ob.src_snd _ _)).symm

lemma inv_comp_dist {C : Sheet} [C.Tensor] (X Y A : C.Ob) :
    (distInvArr X Y A).comp (distArr X Y A) = ((X.plus Y) * A).id := by
  have hp : ((X.inl Y).comp (X.fst Y)).Par ((X.inr Y).comp (X.snd Y)) := ⟨rfl, rfl⟩
  have h1 : (X.inl Y).comp (X.fst Y) + (X.inr Y).comp (X.snd Y) = (X.plus Y).id :=
    Arr.ext rfl rfl fun z => by
      rw [Arr.add_apply hp, Arr.comp_apply, Arr.comp_apply]
      exact C.pair_fst_snd X Y z
  have h2 := congrArg (· * A.id) h1
  rw [Tensor.add_mul hp A.id, comp_right rfl A, comp_right rfl A, ← Tensor.id_mul] at h2
  rw [← h2]
  unfold distInvArr Arr.copair
  have hs1 : (X.inl Y * A.id).src = X * A := by rw [Tensor.src_mul, Ob.src_inl, Ob.src_id]
  have hs2 : (X.inr Y * A.id).src = Y * A := by rw [Tensor.src_mul, Ob.src_inr, Ob.src_id]
  have hp' : ((X.inl Y * A.id).comp ((X.inl Y * A.id).src.fst (X.inr Y * A.id).src)).Par
      ((X.inr Y * A.id).comp ((X.inl Y * A.id).src.snd (X.inr Y * A.id).src)) :=
    ⟨rfl, by rw [Arr.tgt_comp, Arr.tgt_comp, Tensor.tgt_mul, Tensor.tgt_mul, Ob.tgt_inl, Ob.tgt_inr]⟩
  rw [Arr.add_comp hp', Arr.comp_assoc, Arr.comp_assoc, hs1, hs2,
    fst_comp_distArr, snd_comp_distArr]

lemma dist_map_graph {C : Sheet} [C.Tensor] [C.Rectangle]
    {X Y : C.Ob} (A : C.Ob) {f : C.Arr} (hf : f.On X Y) :
    (distArr X Y A).map (f.graph * A.full) = (f * A.id).graph := by
  have h1 : f.graph * A.full = ((X.id.pair f) * A.id).im := by
    rw [im_right]; unfold Arr.graph; rw [hf.src]
  have hmid : ((X.id.pair f) * A.id).tgt = (distArr X Y A).src := by
    rw [Tensor.tgt_mul, Arr.tgt_pair, Ob.tgt_id, hf.tgt, Ob.tgt_id, (distArr_on X Y A).src]
  have hcomp : (distArr X Y A).comp ((X.id.pair f) * A.id) = (X * A).id.pair (f * A.id) := by
    have hfst : ((X * A).fst (Y * A)).comp ((distArr X Y A).comp ((X.id.pair f) * A.id)) =
        (X * A).id := by
      rw [← Arr.comp_assoc, fst_comp_distArr,
        ← comp_right (by rw [Arr.tgt_pair, Ob.tgt_id, hf.tgt, Ob.src_fst]) A]
      have hp1 := Arr.fst_comp_pair X.id f
      rw [Ob.tgt_id, hf.tgt] at hp1
      rw [hp1, ← Tensor.id_mul]
    have hsnd : ((X * A).snd (Y * A)).comp ((distArr X Y A).comp ((X.id.pair f) * A.id)) =
        f * A.id := by
      rw [← Arr.comp_assoc, snd_comp_distArr,
        ← comp_right (by rw [Arr.tgt_pair, Ob.tgt_id, hf.tgt, Ob.src_snd]) A]
      have hp2 := snd_comp_pair X.id f ((Ob.src_id X).trans hf.src.symm)
      rw [Ob.tgt_id, hf.tgt] at hp2
      rw [hp2]
    have hon1 : ((distArr X Y A).comp ((X.id.pair f) * A.id)).On (X * A) ((X * A).plus (Y * A)) :=
      (distArr_on X Y A).comp ⟨by rw [Tensor.src_mul, Arr.src_pair, Ob.src_id, Ob.src_id],
        by rw [Tensor.tgt_mul, Arr.tgt_pair, Ob.tgt_id, hf.tgt, Ob.tgt_id]⟩
    have hon2 : ((X * A).id.pair (f * A.id)).On (X * A) ((X * A).plus (Y * A)) :=
      ⟨by rw [Arr.src_pair, Ob.src_id],
       by rw [Arr.tgt_pair, Ob.tgt_id, Tensor.tgt_mul, hf.tgt, Ob.tgt_id]⟩
    refine prExt (binaryStack (X * A) (Y * A)) hon1 hon2 fun b => ?_
    cases b
    · have hp1 := Arr.fst_comp_pair (X * A).id (f * A.id)
      rw [Ob.tgt_id, Tensor.tgt_mul, hf.tgt, Ob.tgt_id] at hp1
      exact hfst.trans hp1.symm
    · have hp2 := snd_comp_pair (X * A).id (f * A.id)
        (by rw [Ob.src_id, Tensor.src_mul, hf.src, Ob.src_id])
      rw [Ob.tgt_id, Tensor.tgt_mul, hf.tgt, Ob.tgt_id] at hp2
      exact hsnd.trans hp2.symm
  have him : (distArr X Y A).map ((X.id.pair f) * A.id).im =
      ((distArr X Y A).comp ((X.id.pair f) * A.id)).im := by
    unfold Arr.im
    rw [← Arr.map_comp, Arr.src_comp]
  rw [h1, him, hcomp]
  unfold Arr.graph
  rw [Tensor.src_mul, hf.src, Ob.src_id]

lemma eta_distArr {W : Coh} [W.Strict] (X Y A : W.C.Ob) :
    W.η.arr (distArr X Y A) = distArr (W.η.ob X) (W.η.ob Y) (W.η.ob A) := by
  unfold distArr
  have hsrc : (X.fst Y * A.id).src = (X.snd Y * A.id).src := by
    rw [Tensor.src_mul, Tensor.src_mul, Ob.src_fst, Ob.src_snd]
  rw [map_arr_pair W.η hsrc, eta_right, eta_right,
    Sheet.Map.StrictAdd.fst (F := W.η) X Y (all _) (all _),
    Sheet.Map.StrictAdd.snd (F := W.η) X Y (all _) (all _)]

def distLeftArr {C : Sheet} [C.Tensor] (T X Y : C.Ob) : C.Arr :=
  (T.id * X.fst Y).pair (T.id * X.snd Y)

def distLeftInvArr {C : Sheet} [C.Tensor] (T X Y : C.Ob) : C.Arr :=
  (T.id * X.inl Y).copair (T.id * X.inr Y)

lemma distLeftArr_on {C : Sheet} [C.Tensor] (T X Y : C.Ob) :
    (distLeftArr T X Y).On (T * (X.plus Y)) ((T * X).plus (T * Y)) :=
  ⟨by unfold distLeftArr; rw [Arr.src_pair, Tensor.src_mul, Ob.src_id, Ob.src_fst],
   by unfold distLeftArr; rw [Arr.tgt_pair, Tensor.tgt_mul, Tensor.tgt_mul, Ob.tgt_id, Ob.tgt_fst, Ob.tgt_snd]⟩

lemma distLeftInvArr_on {C : Sheet} [C.Tensor] (T X Y : C.Ob) :
    (distLeftInvArr T X Y).On ((T * X).plus (T * Y)) (T * (X.plus Y)) :=
  ⟨by unfold distLeftInvArr Arr.copair; rw [Arr.src_add, Arr.src_comp, Ob.src_fst, Tensor.src_mul, Tensor.src_mul, Ob.src_id, Ob.src_inl, Ob.src_inr],
   by unfold distLeftInvArr Arr.copair; rw [Arr.tgt_add, Arr.tgt_comp, Tensor.tgt_mul, Ob.tgt_id, Ob.tgt_inl]⟩

lemma fst_comp_distLeft {C : Sheet} [C.Tensor] (T X Y : C.Ob) :
    ((T * X).fst (T * Y)).comp (distLeftArr T X Y) = T.id * X.fst Y := by
  unfold distLeftArr
  have ht1 : (T.id * X.fst Y).tgt = T * X := by rw [Tensor.tgt_mul, Ob.tgt_id, Ob.tgt_fst]
  have ht2 : (T.id * X.snd Y).tgt = T * Y := by rw [Tensor.tgt_mul, Ob.tgt_id, Ob.tgt_snd]
  have := Arr.fst_comp_pair (T.id * X.fst Y) (T.id * X.snd Y)
  rwa [ht1, ht2] at this

lemma snd_comp_distLeft {C : Sheet} [C.Tensor] (T X Y : C.Ob) :
    ((T * X).snd (T * Y)).comp (distLeftArr T X Y) = T.id * X.snd Y := by
  unfold distLeftArr
  have hsrc : (T.id * X.fst Y).src = (T.id * X.snd Y).src := by
    rw [Tensor.src_mul, Tensor.src_mul, Ob.src_fst, Ob.src_snd]
  have ht1 : (T.id * X.fst Y).tgt = T * X := by rw [Tensor.tgt_mul, Ob.tgt_id, Ob.tgt_fst]
  have ht2 : (T.id * X.snd Y).tgt = T * Y := by rw [Tensor.tgt_mul, Ob.tgt_id, Ob.tgt_snd]
  have := snd_comp_pair (T.id * X.fst Y) (T.id * X.snd Y) hsrc
  rwa [ht1, ht2] at this

lemma comp_left {C : Sheet} [C.Tensor] (T : C.Ob) {g f : C.Arr} (h : f.tgt = g.src) :
    T.id * (g.comp f) = (T.id * g).comp (T.id * f) := by
  have htt : T.id.comp T.id = T.id := Arr.comp_id (f := T.id) (Ob.src_id T)
  have e := Tensor.comp_mul_comp (f := T.id) (g := T.id) rfl h
  rwa [htt] at e

lemma zero_left {C : Sheet} [C.Tensor] (T X Y : C.Ob) :
    T.id * X.zero Y = (T * X).zero (T * Y) := by
  have hsw1 : (T.swap X).On (T * X) (X * T) := Tensor.braid_on T X
  have hswYT : (Y.swap T).On (Y * T) (T * Y) := Tensor.braid_on Y T
  have hnat := Tensor.braid_nat (X.zero Y) T.id
  rw [Ob.src_id, Ob.tgt_id] at hnat
  have hsw : ((T.id * X.zero Y).comp (X.swap T)) = (Y.swap T).comp ((X * T).zero (Y * T)) := by
    rw [← zero_right X Y T]
    exact hnat.symm
  have h0 : (Y.swap T).comp ((X * T).zero (Y * T)) = (X * T).zero (T * Y) :=
    Arr.ext rfl (by rw [Arr.tgt_comp, hswYT.tgt]; rfl) fun x => by
      rw [Arr.comp_apply]; exact map_zero _
  rw [h0] at hsw
  have hcomp := congrArg (fun a : C.Arr => a.comp (T.swap X)) hsw
  rw [Arr.comp_assoc,
    show (X.swap T).comp (T.swap X) = (T * X).id from Tensor.braid_braid X T,
    Arr.comp_id (by rw [Tensor.src_mul, Ob.src_id]; rfl)] at hcomp
  rw [hcomp]
  exact Arr.ext (by rw [Arr.src_comp, hsw1.src]; rfl) rfl fun x => by
    rw [Arr.comp_apply]; rfl

lemma distLeft_iso {C : Sheet} [C.Tensor] (T X Y : C.Ob) :
    (distLeftArr T X Y).Iso := by
  have hs1 : (T.id * X.inl Y).src = T * X := by rw [Tensor.src_mul, Ob.src_id, Ob.src_inl]
  have hs2 : (T.id * X.inr Y).src = T * Y := by rw [Tensor.src_mul, Ob.src_id, Ob.src_inr]
  have hp : ((T.id * X.inl Y).comp ((T.id * X.inl Y).src.fst (T.id * X.inr Y).src)).Par
      ((T.id * X.inr Y).comp ((T.id * X.inl Y).src.snd (T.id * X.inr Y).src)) :=
    ⟨rfl, by rw [Arr.tgt_comp, Arr.tgt_comp, Tensor.tgt_mul, Tensor.tgt_mul, Ob.tgt_inl, Ob.tgt_inr]⟩
  refine ⟨Arr.mono_of_left_inv (g := distLeftInvArr T X Y) ?_,
          Arr.epi_of_right_inv (g := distLeftInvArr T X Y) ?_⟩
  · -- inv ∘ distLeft = id
    have h1 : (X.inl Y).comp (X.fst Y) + (X.inr Y).comp (X.snd Y) = (X.plus Y).id :=
      Arr.ext rfl rfl fun z => by
        rw [Arr.add_apply (⟨rfl, rfl⟩ : ((X.inl Y).comp (X.fst Y)).Par ((X.inr Y).comp (X.snd Y))),
          Arr.comp_apply, Arr.comp_apply]
        exact C.pair_fst_snd X Y z
    have hadd_left : ∀ {A B : C.Ob} {f g : C.Arr}, f.On A B → g.On A B →
        T.id * (f + g) = T.id * f + T.id * g := fun {A B f g} hf hg => by
      have hpfg : f.Par g := ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩
      have hb : ∀ u : C.Arr, u.On A B →
          T.id * u = (B.swap T).comp ((u * T.id).comp (T.swap A)) := fun u hu => by
        have hn := Tensor.braid_nat u T.id
        rw [hu.src, hu.tgt, Ob.src_id, Ob.tgt_id] at hn
        have hc := congrArg (fun a : C.Arr => a.comp (T.swap A)) hn.symm
        rw [Arr.comp_assoc,
          show (Tensor.braid A T).comp (T.swap A) = (T * A).id from Tensor.braid_braid A T,
          Arr.comp_id (by rw [Tensor.src_mul, Ob.src_id, hu.src]), Arr.comp_assoc] at hc
        exact hc
      have hfg_on : (f + g).On A B := ⟨by rw [Arr.src_add, hf.src], by rw [Arr.tgt_add, hf.tgt]⟩
      rw [hb (f + g) hfg_on, hb f hf, hb g hg, Tensor.add_mul hpfg T.id]
      have hp1 : (f * T.id).Par (g * T.id) :=
        ⟨by rw [Tensor.src_mul, Tensor.src_mul, hpfg.src],
         by rw [Tensor.tgt_mul, Tensor.tgt_mul, hpfg.tgt]⟩
      have hp2 : ((f * T.id).comp (T.swap A)).Par ((g * T.id).comp (T.swap A)) :=
        ⟨rfl, by rw [Arr.tgt_comp, Arr.tgt_comp, hp1.tgt]⟩
      rw [Arr.add_comp hp1, arr_comp_add _ hp2]
    have h2 := congrArg (T.id * ·) h1
    rw [hadd_left (f := (X.inl Y).comp (X.fst Y)) (g := (X.inr Y).comp (X.snd Y)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩,
      comp_left T rfl, comp_left T rfl, ← Tensor.id_mul] at h2
    rw [(distLeftArr_on T X Y).src, ← h2]
    unfold distLeftInvArr Arr.copair
    rw [Arr.add_comp hp, Arr.comp_assoc, Arr.comp_assoc, hs1, hs2,
      fst_comp_distLeft, snd_comp_distLeft]
  · -- distLeft ∘ inv = id
    rw [(distLeftArr_on T X Y).tgt]
    have h1 : ((T * X).fst (T * Y)).comp ((distLeftArr T X Y).comp (distLeftInvArr T X Y)) =
        (T * X).fst (T * Y) := by
      rw [← Arr.comp_assoc, fst_comp_distLeft]
      unfold distLeftInvArr Arr.copair
      rw [arr_comp_add _ hp, ← Arr.comp_assoc, ← Arr.comp_assoc,
        ← comp_left T (Ob.tgt_inl X Y), Ob.fst_inl,
        ← comp_left T (Ob.tgt_inr X Y), Ob.fst_inr,
        zero_left, ← Tensor.id_mul, hs1, hs2, Arr.id_comp (Ob.tgt_fst _ _)]
      refine Arr.ext (by rw [Arr.src_add, Ob.src_fst]) (by rw [Arr.tgt_add, Ob.tgt_fst]) fun z => ?_
      have hp2 : ((T * X).fst (T * Y)).Par (((T * Y).zero (T * X)).comp ((T * X).snd (T * Y))) := ⟨rfl, rfl⟩
      rw [Arr.add_apply hp2]
      change (T * X).fst (T * Y) z + 0 = (T * X).fst (T * Y) z
      exact add_zero _
    have h2 : ((T * X).snd (T * Y)).comp ((distLeftArr T X Y).comp (distLeftInvArr T X Y)) =
        (T * X).snd (T * Y) := by
      rw [← Arr.comp_assoc, snd_comp_distLeft]
      unfold distLeftInvArr Arr.copair
      rw [arr_comp_add _ hp, ← Arr.comp_assoc, ← Arr.comp_assoc,
        ← comp_left T (Ob.tgt_inl X Y), Ob.snd_inl,
        ← comp_left T (Ob.tgt_inr X Y), Ob.snd_inr,
        zero_left, ← Tensor.id_mul, hs1, hs2, Arr.id_comp (Ob.tgt_snd _ _)]
      refine Arr.ext (by rw [Arr.src_add, Arr.src_comp, Ob.src_fst, Ob.src_snd])
        (by rw [Arr.tgt_add, Arr.tgt_comp, Ob.tgt_snd]; rfl) fun z => ?_
      have hp2 : (((T * X).zero (T * Y)).comp ((T * X).fst (T * Y))).Par ((T * X).snd (T * Y)) := ⟨rfl, rfl⟩
      rw [Arr.add_apply hp2]
      change 0 + (T * X).snd (T * Y) z = (T * X).snd (T * Y) z
      exact zero_add _
    refine prExt (binaryStack (T * X) (T * Y))
      ((distLeftArr_on T X Y).comp (distLeftInvArr_on T X Y)) ⟨rfl, rfl⟩ fun b => ?_
    cases b
    · exact h1.trans (Arr.comp_id (Ob.src_fst _ _)).symm
    · exact h2.trans (Arr.comp_id (Ob.src_snd _ _)).symm

lemma bundle_plus {W : Coh} {X Y : W.C.Ob} (hX : W.Bundle X) (hY : W.Bundle Y) :
    W.Bundle (X.plus Y) := by
  rw [W.bundle_iff]
  intro U hU hηU
  have h1 : (X.fst Y).map U = ⊥ := by
    apply (W.bundle_iff _).mp hX ((X.fst Y).map_le_full U)
    rw [map_cut_map W.η (X.fst Y) (by rw [Ob.src_fst]; exact hU), hηU, Arr.map_bot]
  have h2 : (X.snd Y).map U = ⊥ := by
    apply (W.bundle_iff _).mp hY ((X.snd Y).map_le_full U)
    rw [map_cut_map W.η (X.snd Y) (by rw [Ob.src_snd]; exact hU), hηU, Arr.map_bot]
  apply bot_unique
  intro z hz
  have hzf : X.fst Y z = 0 := by
    have : X.fst Y z ∈ (X.fst Y).map U := Arr.mem_map.mpr ⟨z, hz, rfl⟩
    rw [h1] at this; exact this
  have hzs : X.snd Y z = 0 := by
    have : X.snd Y z ∈ (X.snd Y).map U := Arr.mem_map.mpr ⟨z, hz, rfl⟩
    rw [h2] at this; exact this
  have hzip := Ob.zip_fst_snd (X := X) (Y := Y) z
  change X.zip Y (X.fst Y z) (X.snd Y z) = W.C.pr (X.plus Y) z at hzip
  rw [hzf, hzs, Ob.zip_zero_zero, W.C.pr_self _ (hU hz)] at hzip
  exact hzip.symm

lemma roof_tape_mul_bundle {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 < d)
    {X : W.C.Ob} (hX : W.Bundle X) :
    Coh.Strict.roof (v.tape d * X) = v.tapeProj d * X.id := by
  by_cases hX0 : X.full = ⊥
  · have hXeq : X = 0 := Sheet.StrictZero.eq_zero X hX0
    subst hXeq
    have h0 : (v.tape d * 0).full = ⊥ := by rw [Rectangle.full_mul, Ob.full_zero, Rectangle.mul_bot]
    have hTX : v.tape d * 0 = 0 := Sheet.StrictZero.eq_zero _ h0
    have h10 : (1 : W.C.Ob) * 0 = 0 := Sheet.StrictZero.eq_zero _ (by rw [Rectangle.full_mul, Ob.full_zero, Rectangle.mul_bot])
    rw [hTX]
    have hb0 : W.Bundle 0 := (W.bundle_iff 0).mpr fun _ hU _ =>
      le_bot_iff.mp (hU.trans (by rw [Ob.full_zero]))
    rw [Coh.Strict.roof_id hb0]
    have hpsrc : (v.tapeProj d).src = 1 := Ob.src_proj ..
    have hptgt : (v.tapeProj d).tgt = v.tape d := Ob.tgt_proj ..
    refine Arr.ext (by rw [Ob.src_id, Tensor.src_mul, hpsrc, Ob.src_id, h10])
      (by rw [Ob.tgt_id, Tensor.tgt_mul, hptgt, Ob.tgt_id, hTX]) fun x => ?_
    have hm1 : (0 : W.C.Ob).id.run x ∈ (0 : W.C.Ob).full := (0 : W.C.Ob).id.apply_mem x
    have hm2 : (v.tapeProj d * (0 : W.C.Ob).id).run x ∈ (0 : W.C.Ob).full := by
      have hm := (v.tapeProj d * (0 : W.C.Ob).id).apply_mem x
      rwa [Tensor.tgt_mul, hptgt, Ob.tgt_id, hTX] at hm
    rw [Ob.full_zero] at hm1 hm2
    exact (show (0 : W.C.Ob).id.run x = 0 from hm1).trans
      (show (v.tapeProj d * (0 : W.C.Ob).id).run x = 0 from hm2).symm
  · have hnb : ¬ W.Bundle (v.tape d * X) := by
      intro hb
      have htor : W.Tor (v.tape d * X) := tor_of_killed (killed_red v hd.le X)
      have h0 : (v.tape d * X).full = ⊥ := by
        apply (W.bundle_iff _).mp hb le_rfl
        rw [map_cut_full W.η]
        exact Cut.len_eq_zero.mp (by rw [Ob.len_full]; exact htor)
      have hrX_pos : 0 < W.r X := by
        refine lt_of_le_of_ne (W.η.ob X).rk_nonneg ?_
        intro hr0
        have hη0 : W.η.cut X.full = ⊥ := by
          rw [map_cut_full W.η]
          exact Cut.len_eq_zero.mp (by rw [Ob.len_full]; exact hr0.symm)
        exact hX0 ((W.bundle_iff X).mp hX le_rfl hη0)
      have hdt : W.d (v.tape d) = v.weight * d := by
        have hbw : W.Below (v.line (-d)) 1 := (below_line_one_iff v d).mpr hd.le
        let ι := W.incl (v.line (-d)) 1
        have hspec : ι.On (v.line (-d)) 1 ∧ W.η.arr ι = (W.η.ob (v.line (-d))).id := by
          unfold ι Coh.incl Coh.lift
          rw [dite_eq_left hbw.toIntegral]
          exact hbw.toIntegral.lift.choose_spec
        have him : ι.im ≤ (1 : W.C.Ob).full := by rw [← hspec.1.tgt]; exact ι.im_le_full
        have hm : ι.Mono := by
          rw [Arr.Mono]
          apply (W.bundle_iff _).mp (v.isLine (-d)).bundle (by rw [← hspec.1.src]; exact ι.ker_le_full)
          rw [map_cut_ker W.η ι, hspec.2]
          exact (Ob.iso_id _).1
        have hch := W.charge.map ι le_rfl
        rw [show ι.map ι.src.full = ι.im from rfl, inf_eq_right.mpr ι.ker_le_full,
          hspec.1.src, hm.ker, W.charge.zero, add_zero] at hch
        have hq := W.charge.obj_quot 1 ι.im him
        change W.d (v.tape d) = W.d 1 - W.charge ι.im at hq
        rw [hq, d_one', show W.charge ι.im = W.d (v.line (-d)) from hch, v.d_line (-d)]
        ring
      have hsw_on : ((v.tape d).swap X).On (v.tape d * X) (X * v.tape d) := Tensor.braid_on _ _
      have hsw_iso : ((v.tape d).swap X).Iso :=
        ⟨Arr.mono_of_left_inv (g := X.swap (v.tape d)) (by rw [hsw_on.src]; exact Tensor.braid_braid _ _),
         Arr.epi_of_right_inv (g := X.swap (v.tape d)) (by rw [hsw_on.tgt]; exact Tensor.braid_braid _ _)⟩
      have hdTX := d_of_iso hsw_iso
      rw [hsw_on.src, hsw_on.tgt, W.d_mul hX (v.tape d), hdt,
        tor_of_killed (killed_tape v hd.le), mul_zero, add_zero] at hdTX
      have hd0 : W.d (v.tape d * X) = 0 := by unfold Coh.d; rw [h0, W.charge.zero]
      rw [hd0] at hdTX
      have hpos : 0 < W.r X * (v.weight * d) := mul_pos hrX_pos (mul_pos v.pos hd)
      linarith
    rw [Coh.Strict.roof_mul hnb, roof_tape v hd, Coh.Strict.roof_id hX]

lemma distLeft_tape_eq_id {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 < d)
    {X Y : W.C.Ob} (hX : W.Bundle X) (hY : W.Bundle Y) :
    distLeftArr (v.tape d) X Y = (v.tape d * (X.plus Y)).id := by
  let T := v.tape d
  let f := distLeftArr T X Y
  have hf_on : f.On (T * (X.plus Y)) ((T * X).plus (T * Y)) := distLeftArr_on T X Y
  have hf_iso : f.Iso := distLeft_iso T X Y
  have htorT : W.Tor T := tor_of_killed (killed_tape v hd.le)
  have hηT0 : W.η.ob T = 0 := Sheet.StrictZero.eq_zero _ (Cut.len_eq_zero.mp (by rw [Ob.len_full]; exact htorT))
  have hη_src0 : W.η.ob f.src = 0 := by
    rw [hf_on.src, ob_mul_eta, hηT0]
    exact Sheet.StrictZero.eq_zero _ (by rw [Rectangle.full_mul, Ob.full_zero, Rectangle.bot_mul])
  have hη_tgt0 : W.η.ob f.tgt = 0 := by
    rw [hf_on.tgt, map_ob_plus W.η, ob_mul_eta, ob_mul_eta, hηT0]
    have h0a : (0 : W.G.Ob) * W.η.ob X = 0 :=
      Sheet.StrictZero.eq_zero _ (by rw [Rectangle.full_mul, Ob.full_zero, Rectangle.bot_mul])
    have h0b : (0 : W.G.Ob) * W.η.ob Y = 0 :=
      Sheet.StrictZero.eq_zero _ (by rw [Rectangle.full_mul, Ob.full_zero, Rectangle.bot_mul])
    rw [h0a, h0b]
    exact Sheet.StrictZero.eq_zero _ (by
      have hlen : len ((0 : W.G.Ob).plus 0).full = 0 := by
        rw [Ob.len_full, Ob.rk_plus, ← Ob.len_full, Ob.full_zero, Cut.len_bot, add_zero]
      exact Cut.len_eq_zero.mp hlen)
  have hηf : W.η.arr f = (W.η.ob f.src).id := by
    refine Arr.ext (by rw [W.η.src_arr, Ob.src_id])
      (by rw [W.η.tgt_arr, Ob.tgt_id, hη_tgt0, hη_src0]) fun x => ?_
    have hm1 : (W.η.arr f).run x ∈ (0 : W.G.Ob).full := by
      have hmem := (W.η.arr f).apply_mem x; rwa [W.η.tgt_arr, hη_tgt0] at hmem
    have hm2 : (W.η.ob f.src).id.run x ∈ (0 : W.G.Ob).full := by
      have ht : (W.η.ob f.src).id.tgt = 0 := (Ob.tgt_id _).trans hη_src0
      exact ht ▸ (W.η.ob f.src).id.apply_mem x
    rw [Ob.full_zero] at hm1 hm2
    exact (show (W.η.arr f).run x = 0 from hm1).trans (show (W.η.ob f.src).id.run x = 0 from hm2).symm
  suffices f = f.src.id by rwa [hf_on.src] at this
  apply Coh.Strict.compare (W := W) hf_iso hηf
  rw [hf_on.src, hf_on.tgt]
  intro _
  rw [roof_tape_mul_bundle v hd (bundle_plus hX hY)]
  change f.comp (v.tapeProj d * (X.plus Y).id) = Coh.Strict.roof (HasPlus.plus (T * X) (T * Y))
  rw [Coh.Strict.roof_plus, roof_tape_mul_bundle v hd hX, roof_tape_mul_bundle v hd hY]
  have hpsrc : (v.tapeProj d).src = 1 := Ob.src_proj ..
  have hptgt : (v.tapeProj d).tgt = T := Ob.tgt_proj ..
  have hon1 : (f.comp (v.tapeProj d * (X.plus Y).id)).On (X.plus Y) ((T * X).plus (T * Y)) :=
    hf_on.comp ⟨by rw [Tensor.src_mul, hpsrc, Ob.src_id, one_mul],
      by rw [Tensor.tgt_mul, hptgt, Ob.tgt_id]⟩
  have hon2 : ((v.tapeProj d * X.id).plus (v.tapeProj d * Y.id)).On (X.plus Y) ((T * X).plus (T * Y)) :=
    ⟨by rw [Arr.src_plus, Tensor.src_mul, Tensor.src_mul, hpsrc, Ob.src_id, Ob.src_id, one_mul, one_mul],
     by rw [Arr.tgt_plus, Tensor.tgt_mul, Tensor.tgt_mul, hptgt, Ob.tgt_id, Ob.tgt_id]⟩
  refine prExt (binaryStack (T * X) (T * Y)) hon1 hon2 fun b => ?_
  cases b
  · dsimp only [binaryStack, cond, f]
    rw [← Arr.comp_assoc, fst_comp_distLeft,
      ← Tensor.comp_mul_comp (by rw [hptgt, Ob.src_id]) (by rw [Ob.tgt_id, Ob.src_fst]),
      Arr.id_comp hptgt, Arr.comp_id (Ob.src_fst ..)]
    have hfp := Arr.fst_plus (f := v.tapeProj d * X.id) (g := v.tapeProj d * Y.id)
      (by rw [Tensor.tgt_mul, hptgt, Ob.tgt_id]) (by rw [Tensor.tgt_mul, hptgt, Ob.tgt_id])
    rw [show HasPlus.plus (v.tapeProj d * X.id) (v.tapeProj d * Y.id) =
        (v.tapeProj d * X.id).plus (v.tapeProj d * Y.id) from rfl,
      hfp, Tensor.src_mul, Tensor.src_mul, hpsrc, Ob.src_id, Ob.src_id, one_mul, one_mul]
    symm
    calc (v.tapeProj d * X.id).comp (X.fst Y)
        = (v.tapeProj d * X.id).comp ((1 : W.C.Ob).id * X.fst Y) := by rw [Tensor.id_one, one_mul]
      _ = ((v.tapeProj d).comp (1 : W.C.Ob).id) * (X.id.comp (X.fst Y)) :=
          (Tensor.comp_mul_comp (by rw [Ob.tgt_id, hpsrc]) (by rw [Ob.tgt_fst, Ob.src_id])).symm
      _ = v.tapeProj d * X.fst Y := by rw [Arr.comp_id hpsrc, Arr.id_comp (Ob.tgt_fst ..)]
  · dsimp only [binaryStack, cond, f]
    rw [← Arr.comp_assoc, snd_comp_distLeft,
      ← Tensor.comp_mul_comp (by rw [hptgt, Ob.src_id]) (by rw [Ob.tgt_id, Ob.src_snd]),
      Arr.id_comp hptgt, Arr.comp_id (Ob.src_snd ..)]
    have hsp := Arr.snd_plus (f := v.tapeProj d * X.id) (g := v.tapeProj d * Y.id)
      (by rw [Tensor.tgt_mul, hptgt, Ob.tgt_id]) (by rw [Tensor.tgt_mul, hptgt, Ob.tgt_id])
    rw [show HasPlus.plus (v.tapeProj d * X.id) (v.tapeProj d * Y.id) =
        (v.tapeProj d * X.id).plus (v.tapeProj d * Y.id) from rfl,
      hsp, Tensor.src_mul, Tensor.src_mul, hpsrc, Ob.src_id, Ob.src_id, one_mul, one_mul]
    symm
    calc (v.tapeProj d * Y.id).comp (X.snd Y)
        = (v.tapeProj d * Y.id).comp ((1 : W.C.Ob).id * X.snd Y) := by rw [Tensor.id_one, one_mul]
      _ = ((v.tapeProj d).comp (1 : W.C.Ob).id) * (Y.id.comp (X.snd Y)) :=
          (Tensor.comp_mul_comp (by rw [Ob.tgt_id, hpsrc]) (by rw [Ob.tgt_snd, Ob.src_id])).symm
      _ = v.tapeProj d * X.snd Y := by rw [Arr.comp_id hpsrc, Arr.id_comp (Ob.tgt_snd ..)]

lemma red_plus_eq {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 < d)
    {X Y : W.C.Ob} (hX : W.Bundle X) (hY : W.Bundle Y) :
    v.red d (X.plus Y) = (v.red d X).plus (v.red d Y) := by
  have heq := distLeft_tape_eq_id v hd hX hY
  have ht := congrArg Arr.tgt heq
  rw [(distLeftArr_on (v.tape d) X Y).tgt, Ob.tgt_id] at ht
  exact ht.symm

lemma redArr_fst_eq {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 < d)
    {X Y : W.C.Ob} (hX : W.Bundle X) (hY : W.Bundle Y) :
    v.redArr d (X.fst Y) = (v.red d X).fst (v.red d Y) := by
  have h1 := fst_comp_distLeft (v.tape d) X Y
  rw [distLeft_tape_eq_id v hd hX hY,
    Arr.comp_id (by rw [Ob.src_fst]; exact (red_plus_eq v hd hX hY).symm)] at h1
  exact h1.symm

lemma redArr_snd_eq {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 < d)
    {X Y : W.C.Ob} (hX : W.Bundle X) (hY : W.Bundle Y) :
    v.redArr d (X.snd Y) = (v.red d X).snd (v.red d Y) := by
  have h1 := snd_comp_distLeft (v.tape d) X Y
  rw [distLeft_tape_eq_id v hd hX hY,
    Arr.comp_id (by rw [Ob.src_snd]; exact (red_plus_eq v hd hX hY).symm)] at h1
  exact h1.symm

lemma redArr_distArr {W : Coh} [W.Strict] (v : W.Place) {d : ℝ} (hd : 0 < d)
    {X Y A : W.C.Ob} (hX : W.Bundle X) (hY : W.Bundle Y) (hA : W.Bundle A) :
    v.redArr d (distArr X Y A) = distArr (v.red d X) (v.red d Y) A := by
  have hon1 : (v.redArr d (distArr X Y A)).On (((v.red d X).plus (v.red d Y)) * A)
      ((v.red d X * A).plus (v.red d Y * A)) := by
    have h := reduceOn v d (distArr_on X Y A)
    have hs : v.red d ((X.plus Y) * A) = ((v.red d X).plus (v.red d Y)) * A := by
      unfold Coh.Place.red
      rw [← mul_assoc]
      exact congrArg (· * A) (red_plus_eq v hd hX hY)
    have ht : v.red d ((X * A).plus (Y * A)) = (v.red d X * A).plus (v.red d Y * A) := by
      rw [red_plus_eq v hd (hX.mul hA) (hY.mul hA)]
      unfold Coh.Place.red
      rw [mul_assoc, mul_assoc]
    rwa [hs, ht] at h
  have hon2 : (distArr (v.red d X) (v.red d Y) A).On (((v.red d X).plus (v.red d Y)) * A)
      ((v.red d X * A).plus (v.red d Y * A)) := distArr_on ..
  refine prExt (binaryStack (v.red d X * A) (v.red d Y * A)) hon1 hon2 fun b => ?_
  cases b
  · dsimp only [binaryStack, cond]
    rw [fst_comp_distArr, ← redArr_fst_eq v hd hX hY]
    have hfa : (v.red d X * A).fst (v.red d Y * A) = v.redArr d ((X * A).fst (Y * A)) := by
      have h := redArr_fst_eq v hd (hX.mul hA) (hY.mul hA)
      unfold Coh.Place.red at h ⊢
      rw [← mul_assoc, ← mul_assoc] at h
      exact h.symm
    rw [hfa, reduceComp v d (by rw [(distArr_on X Y A).tgt, Ob.src_fst]),
      fst_comp_distArr, Coh.Place.redArr, Coh.Place.redArr, mul_assoc]
  · dsimp only [binaryStack, cond]
    rw [snd_comp_distArr, ← redArr_snd_eq v hd hX hY]
    have hsa : (v.red d X * A).snd (v.red d Y * A) = v.redArr d ((X * A).snd (Y * A)) := by
      have h := redArr_snd_eq v hd (hX.mul hA) (hY.mul hA)
      unfold Coh.Place.red at h ⊢
      rw [← mul_assoc, ← mul_assoc] at h
      exact h.symm
    rw [hsa, reduceComp v d (by rw [(distArr_on X Y A).tgt, Ob.src_snd]),
      snd_comp_distArr, Coh.Place.redArr, Coh.Place.redArr, mul_assoc]

lemma right_specializes {W : Coh} [W.Here] {p : Nat.Primes} {d : ℝ}
    {X Y A : W.C.Ob} {u : W.G.Arr} {g : W.C.Arr}
    (hs : (W.place (some p)).Specializes d X Y u g) (hA : W.Bundle A) :
    (W.place (some p)).Specializes d (X * A) (Y * A) (u * (W.η.ob A).id) (g * A.id) := by
  let v := W.place (some p)
  have hext : v.Extended := W.extended (some p)
  have hhost_plus : W.Host (X.plus Y) u.graph :=
    ⟨bundle_plus hs.left hs.right, by rw [map_ob_plus W.η]; exact hs.on.graph_le_full⟩
  have hhost_A : W.Host A (W.η.ob A).full := ⟨hA, le_rfl⟩
  have hhost_mul : W.Host ((X.plus Y) * A) (u.graph * (W.η.ob A).full) :=
    ⟨hhost_plus.bundle.mul hA, by rw [ob_mul_eta]; exact cut_mul_le_full hhost_plus.le le_rfl⟩
  have hhost_sum : W.Host ((X * A).plus (Y * A)) (u * (W.η.ob A).id).graph :=
    ⟨bundle_plus (hs.left.mul hA) (hs.right.mul hA),
     by rw [map_ob_plus W.η, ob_mul_eta, ob_mul_eta]; exact (on_right hs.on (W.η.ob A)).graph_le_full⟩
  refine ⟨hs.nonneg, hs.left.mul hA, hs.right.mul hA, ?_, ?_, ?_⟩
  · rw [ob_mul_eta, ob_mul_eta]
    exact on_right hs.on (W.η.ob A)
  · change (g * A.id).On (v.tape d * (X * A)) (v.tape d * (Y * A))
    rw [← mul_assoc, ← mul_assoc]
    exact on_right hs.on' A
  · change v.spec d ((X * A).plus (Y * A)) (u * (W.η.ob A).id).graph = (g * A.id).graph
    by_cases hd0 : d = 0
    · subst hd0
      have ht0 : (v.tape 0).full = ⊥ := by
        have hp := (killed_tape v le_rfl).power
        unfold Coh.Place.power Coh.Place.incoming at hp
        have hi1 : W.incl (v.line (-0)) 1 = (1 : W.C.Ob).id := by
          rw [neg_zero, v.zero]
          have hb : W.Below 1 1 := v.zero ▸ v.mono le_rfl
          have hspec : (W.incl 1 1).On 1 1 ∧ W.η.arr (W.incl 1 1) = (W.η.ob 1).id := by
            unfold Coh.incl Coh.lift; rw [dite_eq_left hb.toIntegral]; exact hb.toIntegral.lift.choose_spec
          exact lift_unique W.bundle_one hspec.1 ⟨rfl, rfl⟩ (hspec.2.trans (map_arr_id W.η 1).symm)
        rw [hi1, Tensor.id_one, one_mul, Ob.im_id] at hp
        exact hp
      have h1 : v.spec 0 ((X * A).plus (Y * A)) (u * (W.η.ob A).id).graph = ⊥ := by
        have hle := hext.spec_le le_rfl hhost_sum
        rw [Coh.Place.red, Rectangle.full_mul, ht0, Rectangle.bot_mul] at hle
        exact le_bot_iff.mp hle
      have h2 : (g * A.id).graph = ⊥ := by
        have hle : (g * A.id).graph ≤ ((v.red 0 (X * A)).plus (v.red 0 (Y * A))).full := by
          have hon : (g * A.id).On (v.red 0 (X * A)) (v.red 0 (Y * A)) := by
            change (g * A.id).On (v.tape 0 * (X * A)) (v.tape 0 * (Y * A))
            rw [← mul_assoc, ← mul_assoc]; exact on_right hs.on' A
          exact hon.graph_le_full
        have h0x : (v.red 0 (X * A)).full = ⊥ := by rw [Coh.Place.red, Rectangle.full_mul, ht0, Rectangle.bot_mul]
        have h0y : (v.red 0 (Y * A)).full = ⊥ := by rw [Coh.Place.red, Rectangle.full_mul, ht0, Rectangle.bot_mul]
        have h0xy : ((v.red 0 (X * A)).plus (v.red 0 (Y * A))).full = ⊥ := by
          rw [← Ob.box_full_full, h0x, h0y, Ob.box_bot_bot]
        rw [h0xy] at hle
        exact le_bot_iff.mp hle
      rw [h1, h2]
    have hdpos : 0 < d := lt_of_le_of_ne hs.nonneg (Ne.symm hd0)
    have hη_dist : (W.η.arr (distArr X Y A)).map (u.graph * (W.η.ob A).full) =
        (u * (W.η.ob A).id).graph := by
      rw [eta_distArr]
      exact dist_map_graph (W.η.ob A) hs.on
    have hη_inv : (W.η.arr (distInvArr X Y A)).map (u * (W.η.ob A).id).graph =
        u.graph * (W.η.ob A).full := by
      rw [← hη_dist, ← Arr.map_comp,
        ← map_arr_comp W.η _ _ ((distArr_on X Y A).tgt.trans (distInvArr_on X Y A).src.symm),
        inv_comp_dist, map_arr_id W.η, Ob.map_id, inf_eq_left.mpr]
      rw [ob_mul_eta, map_ob_plus W.η]
      exact cut_mul_le_full hs.on.graph_le_full le_rfl
    have hspec_eq : v.spec d ((X * A).plus (Y * A)) (u * (W.η.ob A).id).graph =
        (v.redArr d (distArr X Y A)).map (v.spec d ((X.plus Y) * A) (u.graph * (W.η.ob A).full)) := by
      apply le_antisymm
      · have hle := hext.map_spec hs.nonneg hhost_sum hhost_mul (distInvArr_on X Y A) hη_inv.le
        have h2 := (v.redArr d (distArr X Y A)).map_mono hle
        rw [← Arr.map_comp,
          reduceComp v d ((distInvArr_on X Y A).tgt.trans (distArr_on X Y A).src.symm),
          dist_comp_inv] at h2
        have hid : v.redArr d ((X * A).plus (Y * A)).id = (v.red d ((X * A).plus (Y * A))).id := by
          unfold Coh.Place.redArr Coh.Place.red; exact (Tensor.id_mul _ _).symm
        rw [hid, Ob.map_id, inf_eq_left.mpr (hext.spec_le hs.nonneg hhost_sum)] at h2
        exact h2
      · exact hext.map_spec hs.nonneg hhost_mul hhost_sum (distArr_on X Y A) hη_dist.le
    rw [hspec_eq, hext.spec_mul hs.nonneg hhost_plus hhost_A]
    have hsg : v.spec d (X.plus Y) u.graph = g.graph := hs.graph
    rw [hsg]
    have hspecA : v.spec d A (W.η.ob A).full = (v.tape d).full * A.full := by
      rw [v.spec_reg hs.nonneg (reg_full hA)]
      have hsatA : W.sat A (W.η.ob A).full = A.full := by
        have hsat_full : W.Saturated A A.full := ⟨le_rfl, by
          rw [W.bundle_iff]; intro U hU _
          have him := (Ob.epi_proj A A.full).im
          rw [Ob.tgt_proj] at him
          have h0 : (A.quot A.full).full = ⊥ := by rw [← him, Arr.im, Ob.src_proj, Ob.map_proj_self]
          exact le_bot_iff.mp (hU.trans h0.le)⟩
        exact sat_eq_of_saturated (reg_full hA) hsat_full (map_cut_full W.η A)
      rw [hsatA]; rfl
    rw [hspecA, ← mul_assoc]
    have hgru : g.graph * (v.tape d).full = g.graph := by
      have hg_le : g.graph ≤ (v.red d (X.plus Y)).full := by
        rw [← hsg]; exact hext.spec_le hs.nonneg hhost_plus
      exact right_unit_killed (killed_red v hs.nonneg (X.plus Y)) hg_le
    rw [hgru, redArr_distArr v hdpos hs.left hs.right hA]
    exact dist_map_graph A hs.on'

lemma right_loc {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (h : F.Valid) {A : W.C.Ob} (hA : W.Bundle A)
    {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d) (B : Box) (w : ℝ)
    {m : Set (Z G)} (hm : MeasurableSet m) :
    (F.right A).loc p d B w m = F.loc p d B w m * A.id := by
  obtain ⟨g, hg⟩ := h.specializable hp hd B w hm
  have h1 : F.loc p d B w m = g := shadow_eq hg
  have h2 : (F.right A).loc p d B w m = g * A.id := shadow_eq (right_specializes hg hA)
  rw [h1, h2]

lemma ev_len_arr_right [EvalTheory] {W : Coh} [W.Here] {p : Nat.Primes}
    (ω : (W.place (some p)).Ev) {D : W.C.Arr} (hloc : (W.place (some p)).Local D.tgt)
    {A : W.C.Ob} (hA : W.Bundle A) :
    ω.len.arr (D * A.id) = W.r A * ω.len.arr D := by
  let U := D.im
  have hU : U ≤ D.tgt.full := D.im_le_full
  let Z := D.tgt.sub U
  let ι := D.tgt.incl U
  have hι_mono : ι.Mono := D.tgt.mono_incl U
  have hι_im : ι.im = U := Ob.im_incl hU
  have hι_src : ι.src = Z := rfl
  have hlocU : ω.len.Local U := (ω.local_full hloc).of_le hU
  have hlocZ_cut : ω.len.Local Z.full := by
    have hcom : ι.comap U = Z.full := by
      rw [← hι_im, ← hι_src]
      apply le_antisymm (ι.comap_le_full _)
      intro x hx
      exact ⟨hx, Arr.mem_im.mpr ⟨x, hx, rfl⟩⟩
    rw [← hcom]
    exact hlocU.comap hι_mono
  have hlocZ : (W.place (some p)).Local Z := ω.local_full_iff.mp hlocZ_cut
  have hlenZ : ω.len.obj Z = ω.len U := by
    have hm := ω.len.map ι hlocZ_cut le_rfl
    rw [show ι.map Z.full = ι.im from rfl, hι_im,
      inf_eq_right.mpr (by rw [← hι_src]; exact ι.ker_le_full),
      hι_mono.ker, ω.len.eval_bot, add_zero] at hm
    exact hm.symm
  have hιA_mono : (ι * A.id).Mono := by
    rw [Arr.Mono, ker_right ι hA.flat, hι_mono.ker, Rectangle.bot_mul]
  have hιA_im : (ι * A.id).im = U * A.full := by rw [im_right, hι_im]
  have hlocZA_cut : ω.len.Local (Z * A).full := by
    have hsw_on : (A.swap Z).On (A * Z) (Z * A) := Tensor.braid_on A Z
    have hswZA : (Z.swap A).On (Z * A) (A * Z) := Tensor.braid_on Z A
    have hsw_epi : (A.swap Z).Epi :=
      Arr.epi_of_right_inv (g := Z.swap A) (by rw [hsw_on.tgt]; exact Tensor.braid_braid A Z)
    have hlocAZ : (W.place (some p)).Local (A * Z) := by
      obtain ⟨d, hk⟩ := hlocZ
      refine ⟨d, hk.nonneg, ?_⟩
      let v := W.place (some p)
      have hkZA : v.power d (Z * A) = ⊥ := by
        unfold Coh.Place.power Coh.Place.incoming
        rw [Tensor.id_mul, ← mul_assoc, im_right]
        change v.power d Z * A.full = ⊥
        rw [hk.power, Rectangle.bot_mul]
      have hbw : W.Below (v.line (-d)) 1 := (below_line_one_iff v d).mpr hk.nonneg
      have hι_on : (W.incl (v.line (-d)) 1).On (v.line (-d)) 1 := by
        unfold Coh.incl Coh.lift; rw [dite_eq_left hbw.toIntegral]; exact hbw.toIntegral.lift.choose_spec.1
      have hcomm : (v.incoming d (A * Z)).comp ((v.line (-d)).id * (Z.swap A)) =
          (Z.swap A).comp (v.incoming d (Z * A)) := by
        unfold Coh.Place.incoming
        have h1 : (W.incl (v.line (-d)) 1 * (A * Z).id).comp ((v.line (-d)).id * (Z.swap A)) =
            W.incl (v.line (-d)) 1 * (Z.swap A) := by
          rw [← Tensor.comp_mul_comp (by rw [Ob.tgt_id, hι_on.src]) (by rw [hswZA.tgt, Ob.src_id]),
            Arr.comp_id hι_on.src, Arr.id_comp hswZA.tgt]
        have h2 : ((1 : W.C.Ob).id * (Z.swap A)).comp (W.incl (v.line (-d)) 1 * (Z * A).id) =
            W.incl (v.line (-d)) 1 * (Z.swap A) := by
          rw [← Tensor.comp_mul_comp (by rw [hι_on.tgt, Ob.src_id]) (by rw [Ob.tgt_id, hswZA.src]),
            Arr.id_comp hι_on.tgt, Arr.comp_id hswZA.src]
        rw [h1, ← h2, Tensor.id_one, one_mul]
      have hepi : ((v.line (-d)).id * (Z.swap A)).Epi :=
        epi_id_mul _ (Arr.epi_of_right_inv (g := A.swap Z) (by rw [hswZA.tgt]; exact Tensor.braid_braid Z A))
      have hmid : ((v.line (-d)).id * (Z.swap A)).tgt = (v.incoming d (A * Z)).src := by
        unfold Coh.Place.incoming
        rw [Tensor.tgt_mul, Tensor.src_mul, Ob.tgt_id, hswZA.tgt, Ob.src_id, hι_on.src]
      change (v.incoming d (A * Z)).im = ⊥
      rw [← hepi.im_comp hmid, hcomm]
      have him_eq : ((Z.swap A).comp (v.incoming d (Z * A))).im = (Z.swap A).map (v.power d (Z * A)) := by
        unfold Coh.Place.power Arr.im
        rw [Arr.src_comp, Arr.map_comp]
      rw [him_eq, hkZA, Arr.map_bot]
    rw [← hsw_on.tgt, ← hsw_epi.im, Arr.im, hsw_on.src]
    exact (ω.local_full hlocAZ).map (A.swap Z)
  have hlenZA : ω.len (U * A.full) = ω.len.obj (Z * A) := by
    have hm := ω.len.map (ι * A.id) (by rw [Tensor.src_mul, Ob.src_id]; exact hlocZA_cut) le_rfl
    rw [show (ι * A.id).map (ι * A.id).src.full = (ι * A.id).im from rfl, hιA_im,
      inf_eq_right.mpr (Arr.ker_le_full _), hιA_mono.ker, ω.len.eval_bot, add_zero,
      Tensor.src_mul, Ob.src_id] at hm
    exact hm
  have hlen_swap : ω.len.obj (Z * A) = ω.len.obj (A * Z) := by
    have hsw_on : (Z.swap A).On (Z * A) (A * Z) := Tensor.braid_on Z A
    have hsw_iso : (Z.swap A).Iso :=
      ⟨Arr.mono_of_left_inv (g := A.swap Z) (by rw [hsw_on.src]; exact Tensor.braid_braid A Z),
       Arr.epi_of_right_inv (g := A.swap Z) (by rw [hsw_on.tgt]; exact Tensor.braid_braid Z A)⟩
    have hm := ω.len.map (Z.swap A) (by rw [hsw_on.src]; exact hlocZA_cut) le_rfl
    rw [show (Z.swap A).map (Z.swap A).src.full = (Z.swap A).im from rfl, hsw_iso.2.im,
      inf_eq_right.mpr (Arr.ker_le_full _), hsw_iso.1.ker, ω.len.eval_bot, add_zero,
      hsw_on.src, hsw_on.tgt] at hm
    exact hm.symm
  change ω.len (D * A.id).im = W.r A * ω.len D.im
  rw [im_right, hlenZA, hlen_swap, ω.len_bundle_mul hA hlocZ, hlenZ]

lemma push_rotation_window [EvalTheory] {W V : Coh} [W.Here] [V.Here]
    {S : GoodSet} {G : QGroup} (R : Rotation (W.evalBase S) G)
    (f : Coh.Strong W V) [f.toMap.Here] (n : ℝ) :
    (R.push f).window n = R.window n := by
  unfold Rotation.window EvalBase.β
  have hθ_meas : ∀ {EB : EvalBase} (R' : Rotation EB G), Measurable (R'.θ n) := fun {EB} R' => by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro p
    have hm : Measurable (fun ω : EB.Ω p => R'.θ n ⟨p, ω⟩) :=
      (Z.equivProd (G := G)).symm.continuous.measurable.comp
        ((measurable_const (a := logPrime p.val - n)).prodMk (R'.measurable p))
    exact hm hs
  rw [Measure.map_sum (hθ_meas (R.push f)).aemeasurable, Measure.map_sum (hθ_meas R).aemeasurable]
  congr 1
  funext p
  rw [Measure.map_smul, Measure.map_smul]
  · congr 1
    have hmk : ∀ (EB : EvalBase) (q : EB.good),
        Measurable (Sigma.mk q : EB.Ω q → EB.Site) := fun _ q _ hs =>
      MeasurableSpace.measurableSet_iInf.mp hs q
    rw [Measure.map_map (hθ_meas (R.push f)) (hmk (V.evalBase S) p),
      Measure.map_map (hθ_meas R) (hmk (W.evalBase S) p)]
    have hcomp : (R.push f).θ n ∘ Sigma.mk p = (R.θ n ∘ Sigma.mk p) ∘ f.toMap.eval (some p.val) := by
      funext ω; rfl
    have hm_R : Measurable (R.θ n ∘ Sigma.mk p) := (hθ_meas R).comp (hmk (W.evalBase S) p)
    rw [hcomp, ← Measure.map_map hm_R (f.toMap.measurable_eval (some p.val)), f.toMap.map_eval]
  · exact (hθ_meas _).aemeasurable
  · exact (hθ_meas _).aemeasurable

end SpecAndTransport

end Conjectures.Bsd.ClosureP06PushThm.P06Push
