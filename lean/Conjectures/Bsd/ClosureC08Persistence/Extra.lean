import Conjectures.Bsd.ClosureC08Persistence.CohSat

/-!
Additional helper lemmas bridging `CohSat` to `Germ`/`Atlas`/`Audit`/main theorem:
`local_red`, `len_bundle_mul_cut`, `Visible` lattice ops, `Coh.Map`/`Coh.Strong`,
`chargeDist`/`Cheap`, and `cohCutDefect_id`.
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Coh/{Map,Visible}.lean, C03/Strong/Neutral.lean, C03/Loc/Loss/Defect.lean,
C08/Core/{Rotor,ChargeDist}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC08PersistenceAux

open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

/-! ### `local_red` and `len_bundle_mul_cut` -/

lemma local_red {W : Coh} [W.Strict] (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) :
    v.Local (v.red h A) :=
  ⟨h, killed_red v hp A⟩

lemma locLen_local_im_iff {C : Sheet} (ℓ : C.LocLen) {f : C.Arr} (hf : f.Mono) :
    ℓ.Local f.im ↔ ℓ.Local f.src.full := by
  constructor
  · intro h
    have he : f.comap f.im = f.src.full := by
      rw [Arr.comap_im]
    rw [← he]
    exact ℓ.local_comap f hf h
  · intro h
    have hm := ℓ.local_map f h
    rwa [Arr.map_full rfl] at hm

lemma locLen_arr_of_mono {C : Sheet} (ℓ : C.LocLen) {f : C.Arr} (hf : f.Mono)
    (h : ℓ.Local f.src.full) : ℓ.arr f = ℓ.obj f.src := by
  have hm := ℓ.map f h le_rfl
  rw [Arr.map_full rfl, hf, inf_bot_eq, ℓ.zero, add_zero] at hm
  exact hm

lemma len_bundle_mul_cut [EvalTheory] {W : Coh} [W.Strict] {v : W.Place} (ω : v.Ev)
    {A B : W.C.Ob} {U : W.C.Cut} (ha : W.Bundle A) (hb : v.Local B) (hu : U ≤ B.full) :
    ω.len (A.full * U) = W.r A * ω.len U := by
  have hU : ω.len.Local (B.incl U).im := by
    rw [Ob.im_incl hu]
    exact (ω.local_full hb).of_le hu
  have hSrc : ω.len.Local (B.incl U).src.full := (locLen_local_im_iff ω.len (Ob.mono_incl B U)).mp hU
  have hB' : v.Local (B.incl U).src := ω.local_full_iff.mp hSrc
  have hTensor : ω.len.Local (A * (B.incl U).src).full := by
    have hBA : v.Local ((B.incl U).src * A) := by
      obtain ⟨h, hh, e⟩ := hB'
      refine ⟨h, hh, ?_⟩
      unfold Coh.Place.power Coh.Place.incoming at e ⊢
      rw [id_mul, ← mul_assoc, im_mul, e, bot_mul_cut]
    have hsw : ((B.incl U).src.swap A).im = (A * (B.incl U).src).full :=
      (iso_swap _ _).2.trans (congrArg Ob.full (swap_on _ _).tgt)
    have hlm := ω.len.local_map ((B.incl U).src.swap A) (ω.local_full hBA)
    rwa [Arr.map_full (swap_on _ _).src, hsw] at hlm
  have hmono_id_mul : (A.id * B.incl U).Mono := by
    have hm1 : (B.incl U * A.id).Mono := flat_mono_mul_id ha.flat (Ob.mono_incl B U)
    have hnat : Arr.comp (B.swap A) (B.incl U * A.id) =
        Arr.comp (A.id * B.incl U) ((B.incl U).src.swap A) := by
      have := swap_nat (B.incl U) A.id
      rwa [Ob.tgt_id, Ob.src_id, Ob.tgt_incl] at this
    have hcomp_m : (Arr.comp (A.id * B.incl U) ((B.incl U).src.swap A)).Mono := by
      rw [← hnat]
      exact mono_comp (iso_swap B A).1 hm1 (by rw [tgt_mul, Ob.tgt_incl, Ob.tgt_id, (swap_on B A).src])
    apply bot_unique
    intro x hx
    have hx' := Arr.mem_ker.mp hx
    have hsw_i : ((B.incl U).src.swap A).Epi := (iso_swap _ _).2
    have hxim : x ∈ ((B.incl U).src.swap A).im := by
      rw [hsw_i, (swap_on _ _).tgt]
      have hs : (A.id * B.incl U).src = A * (B.incl U).src := by rw [src_mul, Ob.src_id, Ob.src_incl]
      rw [Ob.src_incl] at hs; exact hs ▸ hx'.1
    obtain ⟨y, hy, hyx⟩ := Arr.mem_im.mp hxim
    have hyk : y ∈ (Arr.comp (A.id * B.incl U) ((B.incl U).src.swap A)).ker :=
      Arr.mem_ker.mpr ⟨hy, by rw [Arr.comp_apply, hyx, hx'.2]⟩
    rw [hcomp_m] at hyk
    rw [mem_cut_bot.mp hyk, map_zero] at hyx
    exact mem_cut_bot.mpr hyx.symm
  have e1 := locLen_arr_of_mono ω.len (Ob.mono_incl B U) hSrc
  have e2 := locLen_arr_of_mono ω.len hmono_id_mul (by
    rw [src_mul, Ob.src_id]; exact hTensor)
  rw [LocLen.arr, Ob.im_incl hu] at e1
  rw [LocLen.arr, im_mul, Ob.im_id, Ob.im_incl hu, src_mul, Ob.src_id] at e2
  rw [e2, ω.len_bundle_mul ha hB', ← e1]

/-! ### `Cut.dist_eq`, `Visible` ops, `cohCutDefect_id` -/

lemma cut_dist_eq {C : Sheet} [C.Length] (X Y : C.Cut) : dist X Y = d1 X Y := rfl

lemma vis_inf {W : Coh} {A : W.C.Ob} {X Y : W.G.Cut}
    (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊓ Y) := by
  refine ⟨⟨h.bundle, inf_le_left.trans h.le⟩, ?_⟩
  obtain ⟨u, hu, tu⟩ := mem_closure_iff_seq_limit.mp h.mem_closure
  obtain ⟨v, hv, tv⟩ := mem_closure_iff_seq_limit.mp k.mem_closure
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => u n ⊓ v n, fun n => reg_inf (hu n) (hv n), ?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_inf_le (u n) (v n) X Y)
    (by
      have h1 := (tendsto_iff_dist_tendsto_zero.mp tu).add (tendsto_iff_dist_tendsto_zero.mp tv)
      rwa [add_zero] at h1))

lemma vis_sup {W : Coh} {A : W.C.Ob} {X Y : W.G.Cut}
    (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊔ Y) := by
  refine ⟨⟨h.bundle, sup_le h.le k.le⟩, ?_⟩
  obtain ⟨u, hu, tu⟩ := mem_closure_iff_seq_limit.mp h.mem_closure
  obtain ⟨v, hv, tv⟩ := mem_closure_iff_seq_limit.mp k.mem_closure
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => u n ⊔ v n, fun n => reg_sup (hu n) (hv n), ?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_sup_le (u n) (v n) X Y)
    (by
      have h1 := (tendsto_iff_dist_tendsto_zero.mp tu).add (tendsto_iff_dist_tendsto_zero.mp tv)
      rwa [add_zero] at h1))

lemma vis_approx {W : Coh} {A : W.C.Ob} {X : W.G.Cut} (h : W.Visible A X) :
    ∃ v : ℕ → W.G.Cut, (∀ n, W.Reg A (v n)) ∧ Tendsto v atTop (𝓝 X) :=
  mem_closure_iff_seq_limit.mp h.mem_closure

lemma cohCutDefect_id {W : Coh} [W.Strict] (v : W.Place) {h : ℝ} (p : 0 ≤ h)
    (ev : v.Extended) {A : W.C.Ob} {X : W.G.Cut} (hx : W.Host A X) (Y : W.G.Cut) :
    cohCutDefect W v h A.id X Y =
      v.weight * h * gap X Y - W.charge.gap (v.spec h A X) (v.spec h A Y) := by
  rw [cohCutDefect_eq v h ⟨rfl, rfl⟩, arr_idT W.η, Ob.map_id,
    Ob.src_id, Ob.tgt_id, redArr_id, Ob.map_id,
    inf_of_le_left hx.le, inf_of_le_left (ev.spec_le p hx)]

/-! ### `Coh.Map` and `Coh.Strong` preservation lemmas -/

section CohMapLemmas
variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)

lemma map_r (A : W.C.Ob) : V.r (F.c.ob A) = W.r A := by
  rw [Coh.r, F.eta_ob, F.rk]; rfl

lemma map_len_cut {A : W.G.Ob} {X : W.G.Cut} (hx : X ≤ A.full) :
    len (F.g.cut X) = len X := by
  have h1 : (F.g.ob (A.sub X)).rk = (A.sub X).rk := F.rk _
  have hsub : F.g.ob (A.sub X) = (F.g.ob A).sub (F.g.cut X) := by
    have := Sheet.Map.StrictSub.incl (F := F.g) A X (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hx
    have hs := congrArg Arr.src this
    rwa [F.g.src_arr, Ob.src_incl, Ob.src_incl] at hs
  rw [hsub] at h1
  have hrkW : (A.sub X).rk = len X := by
    have := Arr.Mono.len_eq (Ob.mono_incl (X := A) (U := X))
    rw [Ob.src_incl, ← Arr.len_im, Ob.im_incl hx] at this
    exact this.symm
  have hrkV : ((F.g.ob A).sub (F.g.cut X)).rk = len (F.g.cut X) := by
    have := Arr.Mono.len_eq (Ob.mono_incl (X := F.g.ob A) (U := F.g.cut X))
    rw [Ob.src_incl, ← Arr.len_im, Ob.im_incl (cut_le_fullT F.g hx)] at this
    exact this.symm
  rw [hrkV, hrkW] at h1
  exact h1

lemma map_gap_cut {A : W.G.Ob} {X Y : W.G.Cut} (hx : X ≤ A.full) (hy : Y ≤ A.full) :
    gap (F.g.cut X) (F.g.cut Y) = gap X Y := by
  unfold gap
  rw [← cut_infT F.g hx hy, map_len_cut F hx, map_len_cut F (inf_le_left.trans hx)]

lemma map_dist_cut {A : W.G.Ob} {X Y : W.G.Cut} (hx : X ≤ A.full) (hy : Y ≤ A.full) :
    dist (F.g.cut X) (F.g.cut Y) = dist X Y := by
  rw [cut_dist_eq, cut_dist_eq, d1, d1, map_gap_cut F hx hy, map_gap_cut F hy hx]

lemma map_charge {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    V.charge (F.c.cut U) = W.charge U := by
  have h1 : V.d (F.c.ob (A.sub U)) = W.d (A.sub U) := F.d _
  have hsub : F.c.ob (A.sub U) = (F.c.ob A).sub (F.c.cut U) := by
    have := Sheet.Map.StrictSub.incl (F := F.c) A U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hu
    have hs := congrArg Arr.src this
    rwa [F.c.src_arr, Ob.src_incl, Ob.src_incl] at hs
  rw [hsub] at h1
  have hsubW : W.d (A.sub U) = W.charge U := by
    have := W.charge.arr_mono (Ob.mono_incl (X := A) (U := U))
    rw [Charge.arr, Ob.im_incl hu, Charge.obj, Ob.src_incl] at this
    exact this.symm
  have hsubV : V.d ((F.c.ob A).sub (F.c.cut U)) = V.charge (F.c.cut U) := by
    have := V.charge.arr_mono (Ob.mono_incl (X := F.c.ob A) (U := F.c.cut U))
    rw [Charge.arr, Ob.im_incl (cut_le_fullT F.c hu), Charge.obj, Ob.src_incl] at this
    exact this.symm
  rw [hsubV, hsubW] at h1
  exact h1

lemma map_eta_cut_le {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    V.η.cut (F.c.cut U) = F.g.cut (W.η.cut U) := by
  have h1 : F.c.cut U = (F.c.arr (A.incl U)).im :=
    (congrArg F.c.cut (Ob.im_incl hu).symm).trans (cut_imT F.c (A.incl U))
  have h2 : W.η.cut U = (W.η.arr (A.incl U)).im :=
    (congrArg W.η.cut (Ob.im_incl hu).symm).trans (cut_imT W.η (A.incl U))
  rw [h1, cut_imT V.η, F.eta_arr, h2, cut_imT F.g]

lemma map_ob_quot {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    F.c.ob (A.quot U) = (F.c.ob A).quot (F.c.cut U) := by
  have := Sheet.Map.StrictQuot.proj (F := F.c) A U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hu
  have ht := congrArg Arr.tgt this
  rwa [F.c.tgt_arr, Ob.tgt_proj, Ob.tgt_proj] at ht

lemma map_saturated {A : W.C.Ob} {U : W.C.Cut} (h : W.Saturated A U) :
    V.Saturated (F.c.ob A) (F.c.cut U) := by
  refine ⟨cut_le_fullT F.c h.le, ?_⟩
  rw [← map_ob_quot F h.le]
  exact F.bundle h.bundle

lemma map_reg {A : W.C.Ob} {X : W.G.Cut} (h : W.Reg A X) :
    V.Reg (F.c.ob A) (F.g.cut X) :=
  bundle_reg_of_eq (F.bundle h.bundle) (cut_le_fullT F.c (reg_sat_le h))
    ((map_eta_cut_le F (reg_sat_le h)).trans (congrArg F.g.cut (reg_eta_sat h)))

lemma map_cut_sat {A : W.C.Ob} {X : W.G.Cut} (h : W.Reg A X) :
    F.c.cut (W.sat A X) = V.sat (F.c.ob A) (F.g.cut X) :=
  sat_eq_of_reg (map_reg F h) (map_saturated F (reg_saturated h))
    ((map_eta_cut_le F (reg_sat_le h)).trans (congrArg F.g.cut (reg_eta_sat h)))

lemma map_deg {A : W.C.Ob} {X : W.G.Cut} (h : W.Reg A X) :
    V.deg (F.c.ob A) (F.g.cut X) = W.deg A X := by
  rw [Coh.deg, ← map_cut_sat F h, map_charge F (reg_sat_le h)]; rfl

lemma map_visible {A : W.C.Ob} {X : W.G.Cut} (h : W.Visible A X) :
    V.Visible (F.c.ob A) (F.g.cut X) := by
  refine ⟨⟨F.bundle h.bundle, F.eta_ob A ▸ cut_le_fullT F.g h.le⟩, ?_⟩
  obtain ⟨u, hu, tu⟩ := vis_approx h
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => F.g.cut (u n), fun n => map_reg F (hu n), ?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr <|
    (tendsto_iff_dist_tendsto_zero.mp tu).congr fun n =>
      (map_dist_cut F (hu n).le h.le).symm

lemma strong_H (F : Coh.Strong W V) {A : W.C.Ob} (h : W.Bundle A) :
    (V.D (F.c.ob A)).H = (W.D A).H := by
  funext t
  let p : Pens (Fin 0) W.G.Cut := ⟨Fin.elim0, Fin.elim0⟩
  have hP := F.P_fin h p (-t) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hl1 : ∀ x : V.G.Cut, (p.map F.g.cut).loss x = 0 := fun _ => by simp [Pens.loss, Pens.map]
  have hl2 : ∀ x : W.G.Cut, p.loss x = 0 := fun _ => by simp [Pens.loss]
  simpa only [Deg.P, Deg.H, Deg.score, Deg.penalize, hl1, hl2, sub_zero, neg_neg] using hP

lemma strong_neutral [V.Metric] (F : Coh.Strong W V) {A : W.C.Ob} (h : W.Neutral A) :
    V.Neutral (F.c.ob A) := by
  refine ⟨F.bundle h.bundle, by rw [F.d, h.eq, zero_mul], fun {X} hx => ?_⟩
  rw [zero_mul]
  have hscore : (V.D (F.c.ob A)).score 0 X ≤ (V.D (F.c.ob A)).H 0 := by
    have bdd : BddAbove ((V.D (F.c.ob A)).score 0 '' {Y | (V.D (F.c.ob A)).Reg Y}) := by
      obtain ⟨c, hc⟩ := Coh.Metric.bdd (F.bundle h.bundle)
      exact ⟨c, by rintro _ ⟨Y, hy, rfl⟩; simpa [Deg.score] using hc hy⟩
    exact le_csSup bdd ⟨X, hx, rfl⟩
  rw [strong_H F h.bundle] at hscore
  have hle : (W.D A).H 0 ≤ 0 := csSup_le ⟨_, ⊥, bundle_reg_bot h.bundle, rfl⟩
    (by rintro _ ⟨Y, hy, rfl⟩; simpa [Deg.score] using h.le hy)
  simpa [Deg.score] using hscore.trans hle

end CohMapLemmas

/-! ### `chargeDist` and `Cheap` helpers -/

section ChargeDistLemmas
variable {W : Coh} {A : W.C.Ob} {X Y : W.G.Cut} {ι : Type*} {l : Filter ι} {x y : ι → W.G.Cut}

lemma neutral_le_chargeDist (a : W.Neutral A) {t : ℝ}
    (h : ∀ Y, W.Reg A Y → t ≤ dist X Y - W.deg A Y) : t ≤ W.chargeDist A X := by
  exact le_csInf ⟨_, ⊥, bundle_reg_bot a.bundle, rfl⟩ (by rintro _ ⟨Y, hY, rfl⟩; exact h Y hY)

lemma neutral_chargeDist_nonneg (a : W.Neutral A) (X : W.G.Cut) : 0 ≤ W.chargeDist A X :=
  neutral_le_chargeDist a fun _ h => sub_nonneg.mpr ((a.le h).trans dist_nonneg)

lemma neutral_chargeDist_le (a : W.Neutral A) (X : W.G.Cut) (hy : W.Reg A Y) :
    W.chargeDist A X ≤ dist X Y - W.deg A Y :=
  csInf_le ⟨0, by rintro _ ⟨_, h, rfl⟩; exact sub_nonneg.mpr ((a.le h).trans dist_nonneg)⟩ ⟨Y, hy, rfl⟩

lemma neutral_exists_dist_sub_deg_lt (a : W.Neutral A) {t : ℝ} (ht : W.chargeDist A X < t) :
    ∃ Y, W.Reg A Y ∧ dist X Y - W.deg A Y < t := by
  by_contra! h
  exact ht.not_ge (neutral_le_chargeDist a h)

lemma neutral_chargeDist_inf_le (a : W.Neutral A) (X Y : W.G.Cut) :
    W.chargeDist A (X ⊓ Y) ≤ W.chargeDist A X + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add]
  refine neutral_le_chargeDist a fun X' hx => ?_
  rw [sub_le_comm]
  exact neutral_le_chargeDist a fun Y' hy => by
    have hsm := supermod_coh hx hy
    linarith [neutral_chargeDist_le a (X ⊓ Y) (reg_inf hx hy), hsm, a.le (reg_sup hx hy),
      dist_inf_le X Y X' Y']

lemma neutral_chargeDist_sup_le (a : W.Neutral A) (X Y : W.G.Cut) :
    W.chargeDist A (X ⊔ Y) ≤ W.chargeDist A X + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add]
  refine neutral_le_chargeDist a fun X' hx => ?_
  rw [sub_le_comm]
  exact neutral_le_chargeDist a fun Y' hy => by
    have hsm := supermod_coh hx hy
    linarith [neutral_chargeDist_le a (X ⊔ Y) (reg_sup hx hy), hsm, a.le (reg_inf hx hy),
      dist_sup_le X Y X' Y']

lemma neutral_chargeDist_eq_zero [W.Metric] (a : W.Neutral A) :
    W.chargeDist A X = 0 ↔ W.Clear A X := by
  constructor
  · intro h
    have hc : (X, (0 : ℝ)) ∈ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
      refine (Coh.Metric.closed a.bundle).closure_subset (Metric.mem_closure_iff.mpr ?_)
      intro ε hε
      obtain ⟨Y, hY, hεY⟩ := neutral_exists_dist_sub_deg_lt a (h.trans_lt hε)
      refine ⟨(Y, W.deg A Y), ⟨hY, le_rfl⟩, ?_⟩
      have hn := a.le hY
      rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hn)]
      exact max_lt (by linarith [hεY, hn]) (by linarith [hεY, dist_nonneg (x := X) (y := Y)])
    exact ⟨hc.1, a, le_antisymm (a.le hc.1) hc.2⟩
  · intro hc
    exact le_antisymm
      ((neutral_chargeDist_le a X hc.toReg).trans (by rw [hc.eq, dist_self, sub_zero]))
      (neutral_chargeDist_nonneg a X)

lemma neutral_exists_dist_sub_deg_le [W.Metric] (a : W.Neutral A) (X : W.G.Cut) :
    ∃ Y, W.Reg A Y ∧ dist X Y - W.deg A Y ≤ 2 * W.chargeDist A X := by
  rcases (neutral_chargeDist_nonneg a X).eq_or_lt with h | h
  · have hc := (neutral_chargeDist_eq_zero a).mp h.symm
    exact ⟨X, hc.toReg, by rw [hc.eq, dist_self, ← h, mul_zero, sub_zero]⟩
  · obtain ⟨Y, hr, he⟩ := neutral_exists_dist_sub_deg_lt a (lt_two_mul_self h)
    exact ⟨Y, hr, he.le⟩

lemma cheap_inf (h : W.Cheap A l x) (k : W.Cheap A l y) (a : W.Neutral A) :
    W.Cheap A l (fun i => x i ⊓ y i) :=
  squeeze_zero (fun _ => neutral_chargeDist_nonneg a _)
    (fun _ => neutral_chargeDist_inf_le a _ _) (by simpa using h.add k)

lemma cheap_sup (h : W.Cheap A l x) (k : W.Cheap A l y) (a : W.Neutral A) :
    W.Cheap A l (fun i => x i ⊔ y i) :=
  squeeze_zero (fun _ => neutral_chargeDist_nonneg a _)
    (fun _ => neutral_chargeDist_sup_le a _ _) (by simpa using h.add k)

lemma cheap_approx [W.Metric] (h : W.Cheap A l x) (a : W.Neutral A) :
    ∃ y : ι → W.G.Cut, (∀ i, W.Reg A (y i)) ∧
      Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) ∧
      Tendsto (fun i => W.deg A (y i)) l (𝓝 0) := by
  choose y hy he using fun i => neutral_exists_dist_sub_deg_le a (x i)
  have hh := h.const_mul 2
  rw [mul_zero] at hh
  refine ⟨y, hy, squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hh, ?_⟩
  · linarith [a.le (hy i), he i]
  · suffices Tendsto (fun i => -W.deg A (y i)) l (𝓝 0) from by simpa using this.neg
    refine squeeze_zero (fun i => neg_nonneg.mpr (a.le (hy i))) (fun i => ?_) hh
    linarith [dist_nonneg (x := x i) (y := y i), he i]

end ChargeDistLemmas

end Conjectures.Bsd.ClosureC08PersistenceAux
