import Conjectures.Bsd.ClosureC07PrslotTheory.LocLoss

/-!
Local isomorphisms, sharp isogenies, affine rate calculus, and flow laws
for `Conjectures.Bsd.ClosureC07PrslotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C04/Slot/{Local,Sharp,SharpCut,SharpLoss,Flow}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.RadcomProviders2

/-! ### Local iso/epi (`C04/Slot/Local`) -/

section LocalIsoEpi
variable {W : Coh} [W.Strict] {v w : W.Place} {A B C D : W.C.Ob}
  {f g i j : W.C.Arr} {d lo hi lo' hi' : ℝ} {X X' Y Y' : W.G.Cut}

lemma localIso_localEpi (hf : v.LocalIso f) : v.LocalEpi f :=
  fun d hd => (hf d hd).2

lemma epi_generic_of_red (hd : 0 < d) (t : f.tgt = B) (b : W.Bundle B)
    (hf : (v.redArr d f).Epi) : (W.η.arr f).Epi := by
  apply Arr.epi_of_le
  rw [W.η.tgt_arr, t]
  apply le_of_mul_le_mul_left _ (mul_pos v.pos hd)
  have hdef : 0 ≤ placeDefect v d f := by
    have hle : (v.redArr d f).im ≤ v.spec d B (W.η.arr f).im := by
      rw [im_redArr v d t, reg_spec_eq_reduce (bundle_reg_im b t) v hd.le]
      exact (v.reduce d B).map_mono
        ((reg_le_sat_iff (bundle_reg_im b t) (t ▸ f.im_le_full)).mpr (cut_imT W.η f).le)
    rw [defect_eq_im v hd.le t b, sub_nonneg]
    exact (tor_strict (tor_red v hd.le B)).monotoneOn
      (hle.trans (dom_spec_le ((bundle_reg_im b t).dom v) hd.le))
      (dom_spec_le ((bundle_reg_im b t).dom v) hd.le) hle
  rw [placeDefect, sub_nonneg, hf.im, tgt_redArr, t, show W.charge (v.red d B).full = W.d (v.red d B) from rfl,
    d_red v hd.le b] at hdef
  exact hdef

lemma localEpi_generic (hf : v.LocalEpi f) (t : f.tgt = B) (b : W.Bundle B) :
    (W.η.arr f).Epi :=
  epi_generic_of_red zero_lt_one t b (hf 1 zero_le_one)

lemma localEpi_defect_zero (hf : v.LocalEpi f) (t : f.tgt = B) (b : W.Bundle B) (hd : 0 ≤ d) :
    placeDefect v d f = 0 :=
  (defect_zero_epi v hd t b (localEpi_generic hf t b)).mpr (hf d hd)

lemma mono_generic_of_red (on : Arr.On f A B) (a : W.Bundle A) (b : W.Bundle B)
    (hd : 0 < d) (hf : (v.redArr d f).Mono) : (W.η.arr f).Mono := by
  apply Arr.mono_of_le
  rw [W.η.src_arr, on.src]
  apply le_of_mul_le_mul_left _ (mul_pos v.pos hd)
  have hdef : 0 ≤ placeDefect v d f := by
    have hle : (v.redArr d f).im ≤ v.spec d B (W.η.arr f).im := by
      rw [im_redArr v d on.tgt, reg_spec_eq_reduce (bundle_reg_im b on.tgt) v hd.le]
      exact (v.reduce d B).map_mono
        ((reg_le_sat_iff (bundle_reg_im b on.tgt) (on.tgt ▸ f.im_le_full)).mpr (cut_imT W.η f).le)
    rw [defect_eq_im v hd.le on.tgt b, sub_nonneg]
    exact (tor_strict (tor_red v hd.le B)).monotoneOn
      (hle.trans (dom_spec_le ((bundle_reg_im b on.tgt).dom v) hd.le))
      (dom_spec_le ((bundle_reg_im b on.tgt).dom v) hd.le) hle
  rw [placeDefect, sub_nonneg, d_im W (by rw [src_redArr, on.src]) hf, d_red v hd.le a] at hdef
  exact hdef

lemma localIso_generic (hf : v.LocalIso f) (on : Arr.On f A B) (a : W.Bundle A) (b : W.Bundle B) :
    (W.η.arr f).Iso :=
  ⟨mono_generic_of_red on a b zero_lt_one (hf 1 zero_le_one).1,
   localEpi_generic (localIso_localEpi hf) on.tgt b⟩

lemma localIso_isogeny (hf : v.LocalIso f) (on : Arr.On f A B) (a : W.Bundle A) (b : W.Bundle B) :
    W.Isogeny A B f :=
  ⟨a, b, on, localIso_generic hf on a b⟩

lemma localEpi_localIso (hf : v.LocalEpi f) (on : Arr.On f A B)
    (a : W.Bundle A) (b : W.Bundle B) (rk : W.r A ≤ W.r B) : v.LocalIso f := by
  have m : (W.η.arr f).Iso := (localEpi_generic hf on.tgt b).iso_of_le (by
    rw [W.η.src_arr, on.src, W.η.tgt_arr, on.tgt]; exact rk)
  have i : W.Isogeny A B f := ⟨a, b, on, m⟩
  intro d hd
  exact (isogeny_defect_zero i v hd).mp (localEpi_defect_zero hf on.tgt b hd)

/-! ### Sharpness (`C04/Slot/{Sharp,SharpCut,SharpLoss}`) -/

lemma redArr_zero_iff (v : W.Place) (d : ℝ) (hf : Arr.On f A B) :
    v.redArr d f = (v.red d A).zero (v.red d B) ↔ f.im ≤ v.power d B := by
  rw [Arr.eq_zero_iff_im (redArr_on v hf), im_redArr v d hf.tgt,
    Arr.map_eq_bot_iff (by rw [src_reduce]; exact hf.tgt ▸ f.im_le_full), ker_reduce]

lemma epi_redArr_criterion (v : W.Place) (d : ℝ) (t : f.tgt = B) :
    (v.redArr d f).Epi ↔ v.power d B ⊔ f.im = B.full := by
  have heq : (v.reduce d B).tgt = (v.redArr d f).tgt := by rw [tgt_reduce, tgt_redArr, t]
  rw [Arr.Epi, ← (epi_reduce v d B).comap_inj
      ((v.redArr d f).im_le_full.trans_eq (congrArg Ob.full heq.symm))
      (congrArg Ob.full heq.symm).le,
    ← heq, Arr.comap_full, im_redArr v d t, Arr.comap_map,
    inf_of_le_left (by rw [src_reduce]; exact t ▸ f.im_le_full), ker_reduce, src_reduce, sup_comm]
  rfl

lemma sharp_lower_le (hf : v.Sharp A B f lo hi) (p : 0 ≤ d) (l : d ≤ lo) :
    f.im ≤ v.power d B :=
  hf.lower.trans (power_anti v p l B)

lemma sharp_upper_le (hf : v.Sharp A B f lo hi) (u : hi ≤ d) :
    v.power d B ≤ f.im :=
  (power_anti v hf.hi_nonneg u B).trans hf.upper

lemma sharp_redArr_zero (hf : v.Sharp A B f lo hi) (p : 0 ≤ d) (l : d ≤ lo) :
    v.redArr d f = (v.red d A).zero (v.red d B) :=
  (redArr_zero_iff v d hf.on).mpr (sharp_lower_le hf p l)

lemma sharp_localIso (hf : v.Sharp A B f lo hi) (c : w.Coprime v) : w.LocalIso f := by
  refine localEpi_localIso (fun d p => ?_) hf.on hf.source hf.target (isogeny_r_eq hf.toIsogeny).le
  rw [epi_redArr_criterion w d hf.on.tgt]
  refine le_antisymm (sup_le (power_le_full w d B) (hf.on.tgt ▸ f.im_le_full)) ?_
  calc B.full = (1 : W.C.Ob).full * B.full := by rw [full_one, one_mul]
    _ = (w.power d 1 ⊔ v.power hi 1) * B.full := by rw [c p hf.hi_nonneg]
    _ = w.power d 1 * B.full ⊔ v.power hi 1 * B.full := Rectangle.sup_mul ..
    _ = w.power d B ⊔ v.power hi B := by rw [power_one_mul, power_one_mul]
    _ ≤ w.power d B ⊔ f.im := sup_le_sup_left hf.upper _

lemma isSharp_localIso (hf : v.IsSharp A B f) (c : w.Coprime v) : w.LocalIso f := by
  obtain ⟨_, _, h⟩ := hf; exact sharp_localIso h c

lemma sharp_defect_eq_loss (hf : v.Sharp A B f lo hi) (u : hi ≤ d) :
    placeDefect v d f = cohLoss W f :=
  (defect_eq_loss_iff_of_epi v (hf.hi_nonneg.trans u) hf.on.tgt hf.target hf.generic.2).mpr
    (sharp_upper_le hf u)

lemma sharp_cutDefect_eq_loss (hf : v.Sharp A B f lo hi) (u : hi ≤ d)
    (hx : W.Reg A X) (hy : W.Reg B Y) (l : Y ≤ (W.η.arr f).map X) :
    placeCutDefect v d f X Y = cohCutLoss W f X Y :=
  cutDefect_eq_loss v (hf.hi_nonneg.trans u) hf.on hx hy
    (by rw [hf.generic.1.ker]; exact bot_le) l (sharp_defect_eq_loss hf u)

lemma sharp_cutLoss_mem (hf : v.Sharp A B f lo hi)
    (hx : W.Reg A X) (hy : W.Reg B Y) (l : Y ≤ (W.η.arr f).map X) :
    cohCutLoss W f X Y ∈ Set.Icc (v.weight * lo * (len X - len Y))
      (v.weight * hi * (len X - len Y)) := by
  have hgap : gap ((W.η.arr f).map X) Y = len X - len Y := by
    rw [gap, inf_of_le_right l, hf.generic.1.len_map (by rw [W.η.src_arr, hf.on.src]; exact hx.le)]
  rw [← sharp_cutDefect_eq_loss hf le_rfl hx hy l, ← hgap]
  refine ⟨?_, cutDefect_le v hf.hi_nonneg hf.on (hx.dom v) (hy.dom v)⟩
  refine le_trans ?_ (cutDefect_mono v hf.nonneg hf.le hf.on (hx.dom v) (hy.dom v))
  rw [cutDefect_eq v lo hf.on, sharp_redArr_zero hf hf.nonneg le_rfl]
  have hmap0 : ((v.red lo A).zero (v.red lo B)).map (v.spec lo A X) = ⊥ :=
    le_bot_iff.mp ((((v.red lo A).zero (v.red lo B)).map_le_im (v.spec lo A X)).trans_eq
      ((Arr.eq_zero_iff_im ⟨Ob.src_zero .., Ob.tgt_zero ..⟩).mp rfl))
  rw [hmap0]
  simp [Charge.gap]

lemma sharp_deg_mem (hf : v.Sharp A B f lo hi) (hx : W.Reg A X)
    (e : (W.η.arr f).map X = Y) :
    W.deg B Y - W.deg A X ∈ Set.Icc (v.weight * lo * len X) (v.weight * hi * len X) := by
  rw [← e, isogeny_deg_map_diff hf.toIsogeny hx]
  simpa only [Cut.len_bot, sub_zero] using sharp_cutLoss_mem hf hx (bundle_reg_bot hf.target) bot_le

lemma sharp_d_mem (hf : v.Sharp A B f lo hi) :
    W.d B - W.d A ∈ Set.Icc (v.weight * lo * W.r A) (v.weight * hi * W.r A) := by
  have := sharp_deg_mem hf (bundle_reg_full hf.source) (Y := (W.η.ob B).full)
    (by rw [Arr.map_full (by rw [W.η.src_arr, hf.on.src]), hf.generic.2.im, W.η.tgt_arr, hf.on.tgt])
  rw [deg_full, deg_full, Ob.len_full, rk_eta] at this
  exact this

lemma sharp_deg_interval (hf : v.Sharp A B f lo hi)
    (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X')
    (e : (W.η.arr f).map X = Y) (e' : (W.η.arr f).map X' = Y') :
    W.deg B Y' - W.deg A X' - (W.deg B Y - W.deg A X) ∈
      Set.Icc (v.weight * lo * (len X' - len X)) (v.weight * hi * (len X' - len X)) := by
  rw [← e, ← e', isogeny_deg_map_diff_sub hf.toIsogeny hx hx' le]
  have h := sharp_cutLoss_mem hf hx' (isogeny_reg_map hf.toIsogeny hx) ((W.η.arr f).map_mono le)
  rw [hf.generic.1.len_map (by rw [W.η.src_arr, hf.on.src]; exact hx.le)] at h
  exact h

lemma sharp_of_square_epi (hf : v.Sharp A B f lo hi) (hg : W.Isogeny C D g)
    (ti : Arr.On i A C) (tj : Arr.On j B D) (ei : i.Epi) (ej : j.Epi)
    (sq : Arr.comp g i = Arr.comp j f) :
    v.Sharp C D g lo hi := by
  have img : g.im = j.map f.im := by
    rw [← ei.im_comp (ti.tgt.trans hg.on.src.symm), sq, Arr.im_comp]
  refine ⟨hg, hf.nonneg, hf.le, ?_, ?_⟩ <;>
    rw [img, ← map_power_of_epi v _ tj ej]
  · exact j.map_mono hf.lower
  · exact j.map_mono hf.upper

lemma sharp_postMap (hf : v.Sharp A B f lo hi) (hx : W.Reg A X)
    (e : (W.η.arr f).map X = Y) :
    v.Sharp (W.post A X) (W.post B Y) (cohPostMap W f X Y) lo hi := by
  have hy : W.Reg B Y := e ▸ isogeny_reg_map hf.toIsogeny hx
  exact sharp_of_square_epi hf (isogeny_postMap hf.toIsogeny hx e)
    (proj_on W A X) (proj_on W B Y) (epi_proj W A X) (epi_proj W B Y)
    (postMap_proj_eq hf.on hx hy e.le)

lemma isSharp_postMap (hf : v.IsSharp A B f) (hx : W.Reg A X)
    (e : (W.η.arr f).map X = Y) :
    v.IsSharp (W.post A X) (W.post B Y) (cohPostMap W f X Y) := by
  obtain ⟨_, _, h⟩ := hf
  exact ⟨_, _, sharp_postMap h hx e⟩

lemma defect_square (m : f.tgt = j.src) (n : i.tgt = g.src)
    (e : (W.η.arr i).Epi) (a : (W.η.arr j).Mono)
    (ri : (v.redArr d i).Epi) (rj : (v.redArr d j).Mono)
    (sq : Arr.comp j f = Arr.comp g i) :
    placeDefect v d f = placeDefect v d g := by
  have len_eq : len (W.η.arr f) = len (W.η.arr g) := by
    rw [← a.len_comp (by rw [W.η.tgt_arr, W.η.src_arr, m]),
      ← arr_compT W.η m, sq, arr_compT W.η n,
      e.len_comp (by rw [W.η.tgt_arr, W.η.src_arr, n])]
  have red_eq : W.charge.arr (v.redArr d f) = W.charge.arr (v.redArr d g) := by
    rw [← W.charge.arr_comp_mono rj (by rw [tgt_redArr, src_redArr, m]),
      ← redArr_comp v d m, sq, redArr_comp v d n,
      W.charge.arr_comp_epi ri (by rw [tgt_redArr, src_redArr, n])]
  unfold placeDefect
  have len_im_eq : len (W.η.arr f).im = len (W.η.arr g).im := by
    rw [Arr.len_im, Arr.len_im, len_eq]
  rw [len_im_eq]
  exact congrArg (v.weight * d * len (W.η.arr g).im - ·) red_eq

lemma isSharp_d_square (hf : v.IsSharp A B f) (hg : v.IsSharp C D g)
    (ti : Arr.On i A C) (tj : Arr.On j B D)
    (ri : v.LocalIso i) (rj : v.LocalIso j)
    (sq : Arr.comp j f = Arr.comp g i) :
    W.d B - W.d A = W.d D - W.d C := by
  obtain ⟨_, hf_hi, f'⟩ := hf
  obtain ⟨_, hg_hi, g'⟩ := hg
  have d0 : 0 ≤ max hf_hi hg_hi := f'.hi_nonneg.trans (le_max_left ..)
  rw [← isogeny_loss f'.toIsogeny, ← isogeny_loss g'.toIsogeny,
    ← sharp_defect_eq_loss f' (le_max_left hf_hi hg_hi),
    ← sharp_defect_eq_loss g' (le_max_right hf_hi hg_hi)]
  exact defect_square (f'.on.tgt.trans tj.src.symm) (ti.tgt.trans g'.on.src.symm)
    (localEpi_generic (localIso_localEpi ri) ti.tgt g'.source)
    (localIso_generic rj tj f'.target g'.target).1
    (ri _ d0).2 (rj _ d0).1 sq

end LocalIsoEpi

/-! ### Affine rates and flows (`C04/Slot/Flow`) -/

def HasRate (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ u v, f v - f u = s * (v - u)

private lemma hasRate_linear_le (g : ℝ →+ ℝ) (mono : Monotone g) (x : ℝ) :
    g x ≤ g 1 * x := by
  have bound (y : ℝ) : g y ≤ g 1 * (y + 1) := calc
    g y ≤ g (⌈y⌉ • 1) := mono (by simpa using Int.le_ceil y)
    _ = g 1 * ⌈y⌉ := by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    _ ≤ g 1 * (y + 1) := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one y).le
      (by simpa using mono zero_le_one)
  by_contra! c
  obtain ⟨n, hn⟩ := Archimedean.arch (g 1 + 1) (sub_pos.mpr c)
  have h := bound (n • x)
  rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  rw [nsmul_eq_mul] at hn
  linarith only [h, hn]

lemma hasRate_of_incr {f : ℝ → ℝ} (mon : Monotone f)
    (inc : ∀ d, 0 ≤ d → ∀ x y, f (x + d) - f x = f (y + d) - f y) :
    HasRate f (f 1 - f 0) := by
  have all (d x y) : f (x + d) - f x = f (y + d) - f y := by
    rcases le_total 0 d with h | h
    · exact inc d h x y
    have := inc (-d) (by linarith) (x + d) (y + d)
    rw [add_neg_cancel_right, add_neg_cancel_right] at this
    linarith
  let G : ℝ →+ ℝ :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self _
      map_add' := fun x y => by have := all y x 0; rw [zero_add] at this; linarith }
  have m : Monotone G := fun _ _ h => sub_le_sub_right (mon h) _
  intro x y
  have e : f y - f x = G (y - x) := by rw [map_sub]; simp [G]
  rw [e]; change _ = G 1 * _
  refine le_antisymm (hasRate_linear_le G m _) ?_
  simpa only [map_neg, mul_neg, neg_le_neg_iff] using hasRate_linear_le G m (-(y - x))

section Flows
variable {W : Coh} [W.Here] {X : W.C.Radial} {Q : Set Nat.Primes} {B : Box}
  {x : ℝ → W.G.Cut} {p q : Nat.Primes} {u v : ℝ}

def RadialSpeed (X : W.C.Radial) : ℝ := W.d (X.obj 1) - W.d (X.obj 0)

structure IsStable (X : W.C.Radial) (Q : Set Nat.Primes) (x : ℝ → W.G.Cut) : Prop where
  reg (w : ℝ) : W.Reg (X.obj w) (x w)
  map_eq {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.η.arr (X.rad p u v)).map (x u) = x v

lemma isFlow_isogeny (h : IsFlow X Q) (hp : p ∈ Q) (hu : u ≤ v) :
    W.Isogeny (X.obj u) (X.obj v) (X.rad p u v) := by
  obtain ⟨_, _, f'⟩ := h.isSharp hp hu
  exact f'.toIsogeny

lemma isFlow_d_mono (h : IsFlow X Q) : Monotone fun u => W.d (X.obj u) := by
  obtain ⟨p, hp⟩ := h.two.nonempty
  exact fun _ _ le => isogeny_d_le (isFlow_isogeny h hp le)

lemma isFlow_localIso (h : IsFlow X Q) (hp : p ∈ Q) (ne : q ≠ p) (hu : u ≤ v) :
    (W.place (some q)).LocalIso (X.rad p u v) :=
  isSharp_localIso (h.isSharp hp hu) (W.coprime (by simpa))

lemma isFlow_hasRate (h : IsFlow X Q) : HasRate (fun u => W.d (X.obj u)) (RadialSpeed X) := by
  refine hasRate_of_incr (isFlow_d_mono h) ?_
  intro d hd a b
  rcases le_total a b with le | le
  · obtain ⟨p, hp, q, hq, ne⟩ := h.two
    have su := le_add_of_nonneg_right (a := a) hd
    have sv := le_add_of_nonneg_right (a := b) hd
    exact isSharp_d_square (h.isSharp hp su) (h.isSharp hp sv)
      (h.valid.rad q a b) (h.valid.rad q (a + d) (b + d))
      (isFlow_localIso h hq ne le) (isFlow_localIso h hq ne (by linarith))
      (h.rad_comm hp hq su le (by ring))
  · obtain ⟨p, hp, q, hq, ne⟩ := h.two
    have su := le_add_of_nonneg_right (a := b) hd
    have sv := le_add_of_nonneg_right (a := a) hd
    exact (isSharp_d_square (h.isSharp hp su) (h.isSharp hp sv)
      (h.valid.rad q b a) (h.valid.rad q (b + d) (a + d))
      (isFlow_localIso h hq ne le) (isFlow_localIso h hq ne (by linarith))
      (h.rad_comm hp hq su le (by ring))).symm

lemma valid_rad_quot (h : X.Valid) (x : ℝ → W.G.Cut) (p : Nat.Primes) (u v : ℝ) :
    (X.quot (fun w => W.sat (X.obj w) (x w))).rad p u v = cohPostMap W (X.rad p u v) (x u) (x v) := by
  change (X.rad p u v).quotMap (W.sat (X.obj u) (x u)) (W.sat (X.obj v) (x v)) =
    (X.rad p u v).quotMap (W.sat (X.rad p u v).src (x u)) (W.sat (X.rad p u v).tgt (x v))
  rw [(h.rad p u v).src, (h.rad p u v).tgt]

lemma comp_rad_quot (h : IsFlow X Q) (s : IsStable X Q x)
    {w : ℝ} (hp : p ∈ Q) (hq : q ∈ Q) (hu : u ≤ v) (hv : v ≤ w) :
    Arr.comp ((X.quot (fun r => W.sat (X.obj r) (x r))).rad q v w)
      ((X.quot (fun r => W.sat (X.obj r) (x r))).rad p u v) =
      cohPostMap W (Arr.comp (X.rad q v w) (X.rad p u v)) (x u) (x w) := by
  rw [valid_rad_quot h.valid, valid_rad_quot h.valid]
  exact (postMap_comp (h.valid.rad p u v) (h.valid.rad q v w)
    (s.reg u) (s.reg v) (s.reg w) (s.map_eq hp hu).le (s.map_eq hq hv).le).symm

lemma isFlow_quot (h : IsFlow X Q) (s : IsStable X Q x) :
    IsFlow (X.quot (fun r => W.sat (X.obj r) (x r))) Q where
  valid := tbl_valid_quot h.valid _
  two := h.two
  rad_self hp u := by
    rw [valid_rad_quot h.valid, h.rad_self hp, postMap_id W]; rfl
  rad_comp hp _ _ _ hu hv := by
    rw [comp_rad_quot h s hp hp hu hv, h.rad_comp hp hu hv, valid_rad_quot h.valid]
  rad_comm hp hq _ _ _ _ hu hu' diff := by
    rw [comp_rad_quot h s hp hq hu (by linarith),
      comp_rad_quot h s hq hp hu' (by linarith), h.rad_comm hp hq hu hu' diff]
  isSharp hp _ _ hu := by
    rw [valid_rad_quot h.valid]
    exact isSharp_postMap (h.isSharp hp hu) (s.reg _) (s.map_eq hp hu)

lemma flowsIn_quot (h : FlowsIn X Q B) (s : IsStable X Q x) :
    FlowsIn (X.quot (fun r => W.sat (X.obj r) (x r))) Q B where
  toIsFlow := isFlow_quot h.toIsFlow s
  sharp hp _ _ hu := by
    rw [valid_rad_quot h.valid]
    exact sharp_postMap (h.sharp hp hu) (s.reg _) (s.map_eq hp hu)

private lemma le_of_linear {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → (a - b) * t ≤ c) : a ≤ b := by
  by_contra! hn
  obtain ⟨n, hn⟩ := Archimedean.arch (c + 1) (sub_pos.mpr hn)
  rw [nsmul_eq_mul, mul_comm] at hn
  linarith only [hn, h n (Nat.cast_nonneg _)]

private lemma flow_bounds (p : Nat.Primes) (r : ℝ) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ t : ℝ, 0 ≤ t → r * t ∈ Set.Icc (B.lowDepth p t * l) (B.highDepth p t * l)) :
    r ∈ Set.Icc (B.nuLo * l) (B.nuHi * l) := by
  constructor
  · refine le_of_linear (c := B.h * SeedC07.logPrime p * B.nuLo * l) fun t ht => ?_
    have h' : (t - B.h * SeedC07.logPrime p) * B.nuLo ≤ B.lowDepth p t :=
      mul_le_mul_of_nonneg_right (le_max_left ..) B.nuLo_pos.le
    linarith only [(h t ht).1, mul_le_mul_of_nonneg_right h' hl]
  · refine le_of_linear (c := B.h * SeedC07.logPrime p * B.nuHi * l) fun t ht => ?_
    have := (h t ht).2
    rw [Box.highDepth] at this
    linarith only [this]

lemma flowsIn_speed_mem (h : FlowsIn X Q B) (u : ℝ) :
    RadialSpeed X ∈ Set.Icc (B.nuLo * W.r (X.obj u)) (B.nuHi * W.r (X.obj u)) := by
  obtain ⟨p, hp⟩ := h.two.nonempty
  refine flow_bounds p _ (r_nonneg W _) fun t ht => ?_
  have := sharp_d_mem (h.sharp hp (le_add_of_nonneg_right (a := u) ht))
  rw [W.place_weight, one_mul, one_mul, isFlow_hasRate h.toIsFlow u (u + t),
    show u + t - u = t by ring] at this
  exact this

end Flows

end Conjectures.Bsd.ClosureC07PrslotTheoryAux
