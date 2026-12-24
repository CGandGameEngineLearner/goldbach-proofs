import Conjectures.Bsd.ClosureC07PrslotTheory.CohSatInt

/-!
Local reduction, specialization, coprime CRT, cut loss, and defect calculus
for `Conjectures.Bsd.ClosureC07PrslotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Loc/{Killed,Reduction,Red,Subdivision,Coprime}, C03/Loc/Spec/Basic,
C03/Loc/Loss/{Basic,Generic,CRT,Defect,Interval,Equality,Sum}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Power, reduction, and down helpers -/

section PlaceMore
variable {W : Coh} [W.Strict] (v : W.Place) {A B D : W.C.Ob} {U V : W.C.Cut}
  {f g : W.C.Arr} {h k : ℝ}

private lemma map_id_mul_cut {C : Sheet} [C.Tensor] [C.Rectangle] {X : C.Ob} {f : C.Arr}
    {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ f.src.full) :
    (X.id * f).map (U * V) = U * f.map V := by
  rw [map_mul_cut (by rw [Ob.src_id]; exact hu) hv, Ob.map_id, inf_eq_left.mpr hu]

private lemma map_mul_id_cut {C : Sheet} [C.Tensor] [C.Rectangle] {f : C.Arr} {Y : C.Ob}
    {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    (f * Y.id).map (U * V) = f.map U * V := by
  rw [map_mul_cut hu (by rw [Ob.src_id]; exact hv), Ob.map_id, inf_eq_left.mpr hv]

private lemma mul_comm_tapeProj {h : ℝ} (hp : 0 ≤ h) (k : ℝ) :
    (v.tape h).id * v.tapeProj k = v.tapeProj k * (v.tape h).id :=
  commute_of_apart
    (by rw [Ob.src_id, src_tapeProj]; exact central_tape v hp 1)
    (by rw [Ob.tgt_id, tgt_tapeProj]; exact central_tape v hp (v.tape k))

private lemma id_mul_eq_conj {C : Sheet} [C.Tensor] (Y : C.Ob) (f : C.Arr) :
    Y.id * f = Arr.comp (f.tgt.swap Y) (Arr.comp (f * Y.id) (Y.swap f.src)) := by
  have s := swap_nat f Y.id; rw [Ob.tgt_id, Ob.src_id] at s
  rw [← Arr.comp_assoc, s, Arr.comp_assoc, swap_swap, Arr.comp_id (by rw [src_mul, Ob.src_id])]

private lemma cut_mul_le_mul_left {C : Sheet} [C.Tensor] [C.Rectangle]
    {U V : C.Cut} (h : U ≤ V) (W : C.Cut) : U * W ≤ V * W :=
  sup_eq_right.mp (by rw [← Rectangle.sup_mul, sup_eq_right.mpr h])

private lemma cut_mul_le_mul_right {C : Sheet} [C.Tensor] [C.Rectangle]
    (W : C.Cut) {U V : C.Cut} (h : U ≤ V) : W * U ≤ W * V :=
  sup_eq_right.mp (by rw [← Rectangle.mul_sup, sup_eq_right.mpr h])

private lemma iso_arrT {C G : Sheet} (F : Sheet.Map C G) [F.Total] [F.PP] {f : C.Arr}
    (hi : f.Iso) : (F.arr f).Iso :=
  ⟨mono_arrT F hi.1, epi_arrT F hi.2⟩

private lemma epi_id_mul_of_epi {C : Sheet} [C.Tensor] [C.RightExact] (Y : C.Ob) {g : C.Arr}
    (hg : g.Epi) : (Y.id * g).Epi := by
  rw [id_mul_eq_conj Y g]
  exact epi_comp (iso_swap g.tgt Y).2
    (epi_comp (RightExact.epi Y hg) (iso_swap Y g.src).2
      (by rw [(swap_on Y g.src).tgt, src_mul, Ob.src_id]))
    (by rw [Arr.tgt_comp, tgt_mul, Ob.tgt_id, (swap_on g.tgt Y).src])

private lemma mono_id_mul_of_mono {C : Sheet} [C.Tensor] (Y : C.Ob) {f : C.Arr}
    (hf : (f * Y.id).Mono) : (Y.id * f).Mono := by
  rw [id_mul_eq_conj Y f]
  exact mono_comp (iso_swap f.tgt Y).1
    (mono_comp hf (iso_swap Y f.src).1
      (by rw [(swap_on Y f.src).tgt, src_mul, Ob.src_id]))
    (by rw [Arr.tgt_comp, tgt_mul, Ob.tgt_id, (swap_on f.tgt Y).src])

private lemma ker_id_mul_of_epi {C : Sheet} [C.Tensor] [C.RightExact] [C.Reg] [C.Rectangle]
    (X : C.Ob) {p : C.Arr} (hp : p.Epi) : (X.id * p).ker = X.full * p.ker := by
  have ex : Exact (p.src.incl p.ker) p := ⟨Ob.tgt_incl .., Ob.im_incl p.ker_le_full⟩
  have h1 : (p * X.id).ker = p.ker * X.full := by
    rw [← (RightExact.exact X ex hp).eq, im_mul, Ob.im_incl p.ker_le_full, Ob.im_id]
  have h2 := swap_nat p X.id; rw [Ob.tgt_id, Ob.src_id] at h2
  have hk := congrArg Arr.ker h2
  rw [Arr.ker_comp (by rw [tgt_mul, Ob.tgt_id, (swap_on p.tgt X).src]),
    mono_ker_bot (iso_swap p.tgt X).1, Arr.comap_bot,
    Arr.ker_comp (by rw [(swap_on p.src X).tgt, src_mul, Ob.src_id])] at hk
  have hm := congrArg (p.src.swap X).map hk
  rw [(iso_swap p.src X).2.map_comap
    (by rw [(swap_on p.src X).tgt, ← Ob.src_id (X := X), ← src_mul]; exact (X.id * p).ker_le_full),
    h1, Rectangle.map_swap p.ker_le_full le_rfl] at hm
  exact hm.symm

private lemma ker_mul_id_of_epi {C : Sheet} [C.Tensor] [C.RightExact] [C.Reg] [C.Rectangle]
    {p : C.Arr} (hp : p.Epi) (X : C.Ob) : (p * X.id).ker = p.ker * X.full := by
  have ex : Exact (p.src.incl p.ker) p := ⟨Ob.tgt_incl .., Ob.im_incl p.ker_le_full⟩
  rw [← (RightExact.exact X ex hp).eq, im_mul, Ob.im_incl p.ker_le_full, Ob.im_id]

private lemma ker_id_mul_of_flat {C : Sheet} [C.Tensor] [C.Reg] [C.Rectangle]
    {X : C.Ob} (s : X.Flat) (g : C.Arr) : (X.id * g).ker = X.full * g.ker := by
  have ex : Exact (g.src.incl g.ker) g := ⟨Ob.tgt_incl .., Ob.im_incl g.ker_le_full⟩
  have h1 : (g * X.id).ker = g.ker * X.full := by
    rw [← (s ex).eq, im_mul, Ob.im_incl g.ker_le_full, Ob.im_id]
  have h2 := swap_nat g X.id; rw [Ob.tgt_id, Ob.src_id] at h2
  have hk := congrArg Arr.ker h2
  rw [Arr.ker_comp (by rw [tgt_mul, Ob.tgt_id, (swap_on g.tgt X).src]),
    mono_ker_bot (iso_swap g.tgt X).1, Arr.comap_bot,
    Arr.ker_comp (by rw [(swap_on g.src X).tgt, src_mul, Ob.src_id])] at hk
  have hm := congrArg (g.src.swap X).map hk
  rw [(iso_swap g.src X).2.map_comap
    (by rw [(swap_on g.src X).tgt, ← Ob.src_id (X := X), ← src_mul]; exact (X.id * g).ker_le_full),
    h1, Rectangle.map_swap g.ker_le_full le_rfl] at hm
  exact hm.symm

private lemma exchange_ker {C : Sheet} [C.Tensor] [C.RightExact] [C.Reg] [C.Rectangle]
    {g : C.Arr} {Y : C.Ob} {V : C.Cut} (e : g.Epi) (s : g.tgt.Flat) (hv : V ≤ Y.full) :
    g.ker * Y.full ⊓ g.src.full * V = g.ker * V := by
  let i := Y.incl V
  have hi_im : i.im = V := Ob.im_incl hv
  have hi_m : i.Mono := Ob.mono_incl Y V
  have hi_tgt : i.tgt = Y := Ob.tgt_incl Y V
  have hi_src : i.src = Y.sub V := Ob.src_incl Y V
  have hsrc : g.src.full * V = (g.src.id * i).im := by rw [im_mul, Ob.im_id, hi_im]
  rw [hsrc, inf_comm, ← Arr.map_comap, ← ker_mul_id_of_epi e Y,
    ← Arr.ker_comp (by rw [tgt_mul, Ob.tgt_id, hi_tgt, src_mul, Ob.src_id])]
  have hcomm : Arr.comp (g * Y.id) (g.src.id * i) = Arr.comp (g.tgt.id * i) (g * i.src.id) := by
    rw [← comp_mul_comp (Ob.tgt_id _) (by rw [hi_tgt, Ob.src_id]),
      ← comp_mul_comp (Ob.src_id _) (Ob.tgt_id _).symm,
      Arr.comp_id (Ob.tgt_id _), Arr.id_comp (Ob.src_id _),
      Arr.id_comp hi_tgt, Arr.comp_id (Ob.tgt_id _)]
  have hm_tgt : (g.tgt.id * i).Mono := by
    change (g.tgt.id * i).ker = ⊥
    rw [ker_id_mul_of_flat s i, mono_ker_bot hi_m, mul_bot_cut]
  rw [hcomm, Arr.ker_comp (by rw [tgt_mul, src_mul, Ob.src_id, Ob.tgt_id]),
    mono_ker_bot hm_tgt, Arr.comap_bot, ker_mul_id_of_epi e i.src,
    map_id_mul_cut g.ker_le_full le_rfl, Arr.map_full rfl, hi_im]

private lemma id_mul_shortExact_of_flat_tgt (ex : ShortExact f g) (hs : g.tgt.Flat) (Y : W.C.Ob) :
    ShortExact (Y.id * f) (Y.id * g) := by
  have hex_mul : Exact (f * Y.id) (g * Y.id) := RightExact.exact Y ex.toExact ex.epi
  have hex_id : Exact (Y.id * f) (Y.id * g) := by
    refine ⟨by rw [tgt_mul, src_mul, Ob.tgt_id, Ob.src_id, ex.toExact.mid], ?_⟩
    have h2_eq := hex_mul.eq
    rw [id_mul_eq_conj Y f, Arr.im_comp, Arr.im_comp,
      (iso_swap Y f.src).2.im, (swap_on Y f.src).tgt,
      Arr.map_full (by rw [src_mul, Ob.src_id]), h2_eq]
    have s2 := swap_nat g Y.id; rw [Ob.tgt_id, Ob.src_id] at s2
    have hk := congrArg Arr.ker s2
    rw [Arr.ker_comp (by rw [tgt_mul, Ob.tgt_id, (swap_on g.tgt Y).src]),
      mono_ker_bot (iso_swap g.tgt Y).1, Arr.comap_bot,
      Arr.ker_comp (by rw [(swap_on g.src Y).tgt, src_mul, Ob.src_id])] at hk
    have hm := congrArg (g.src.swap Y).map hk
    rw [(iso_swap g.src Y).2.map_comap
      (by rw [(swap_on g.src Y).tgt, ← Ob.src_id (X := Y), ← src_mul]; exact (Y.id * g).ker_le_full)] at hm
    rw [ex.toExact.mid]
    exact hm
  have hmono_mul : (f * Y.id).Mono := by
    obtain ⟨p, hp_tgt, hp_bundle, hp_epi⟩ := W.exists_cover Y
    have hmsrc : (f * p.src.id).Mono := flat_mono_mul_id ⟨rfl, rfl⟩ hp_bundle.flat ex.mono
    have hpe : (f.src.id * p).Epi := epi_id_mul_of_epi f.src hp_epi
    let U := (f * Y.id).ker
    let W' := (f.src.id * p).comap U
    have hU : (f.src.id * p).map W' = U :=
      hpe.map_comap (by simpa only [tgt_mul, Ob.tgt_id, hp_tgt, src_mul, Ob.src_id] using (f * Y.id).ker_le_full)
    have hW' : W' = (Arr.comp (f * Y.id) (f.src.id * p)).ker := by
      rw [Arr.ker_comp (by rw [tgt_mul, Ob.tgt_id, hp_tgt, src_mul, Ob.src_id])]
    have hcomm : Arr.comp (f * Y.id) (f.src.id * p) = Arr.comp (f.tgt.id * p) (f * p.src.id) := by
      rw [← comp_mul_comp (Ob.tgt_id (X := f.src)).symm (hp_tgt.trans (Ob.src_id (X := Y)).symm),
        ← comp_mul_comp (Ob.src_id (X := f.tgt)) (Ob.tgt_id (X := p.src)).symm,
        Arr.comp_id (Ob.tgt_id (X := f.src)), Arr.id_comp hp_tgt,
        Arr.id_comp (Ob.src_id (X := f.tgt)), Arr.comp_id (Ob.tgt_id (X := p.src))]
    have hmap : (f * p.src.id).map W' = (f * p.src.id).map (f.src.full * p.ker) := by
      rw [hW', hcomm, Arr.ker_comp (by rw [tgt_mul, src_mul, Ob.src_id, Ob.tgt_id]),
        Arr.map_comap, ker_id_mul_of_epi f.tgt hp_epi, im_mul, Ob.im_id, ex.toExact.eq, ex.toExact.mid,
        exchange_ker ex.epi hs p.ker_le_full, ← ex.toExact.eq,
        map_mul_id_cut le_rfl p.ker_le_full, Arr.map_full rfl]
    have hW_eq : W' = f.src.full * p.ker := by
      have h1 := congrArg (f * p.src.id).comap hmap
      have hleW : W' ≤ (f * p.src.id).src.full := by
        rw [hW', src_mul, Ob.src_id, ← Ob.src_id (X := f.src), ← src_mul]
        exact (Arr.src_comp (f * Y.id) (f.src.id * p) ▸ (Arr.comp (f * Y.id) (f.src.id * p)).ker_le_full)
      rw [Arr.comap_map_of_le (by rw [mono_ker_bot hmsrc]; exact bot_le) hleW,
          Arr.comap_map_of_le (by rw [mono_ker_bot hmsrc]; exact bot_le)
            (by rw [src_mul, Ob.src_id, full_mul]; exact cut_mul_le_mul_right _ p.ker_le_full)] at h1
      exact h1
    change U = ⊥
    rw [← hU, hW_eq, ← ker_id_mul_of_epi f.src hp_epi, Arr.map_ker]
  exact ⟨hex_id, mono_id_mul_of_mono Y hmono_mul, epi_id_mul_of_epi Y ex.epi⟩

lemma incoming_zero (A : W.C.Ob) : v.incoming 0 A = A.id := by
  unfold Coh.Place.incoming
  have hb : W.Below (v.line (-0)) 1 := below_line_neg v le_rfl
  have heq : W.incl (v.line (-0)) 1 = (1 : W.C.Ob).id := by
    refine bundle_ext W.bundle_one (incl_on W _ 1) (by rw [neg_zero, v.zero]; exact id_on 1) ?_
    rw [below_eta_incl hb, neg_zero, v.zero, arr_idT W.η]
  rw [heq, id_one, one_mul]

lemma power_zero (A : W.C.Ob) : v.power 0 A = A.full := by
  rw [Coh.Place.power, incoming_zero, Ob.im_id]

lemma power_one_mul (h : ℝ) (A : W.C.Ob) : v.power h 1 * A.full = v.power h A := by
  rw [← power_mul, one_mul]

lemma power_one_mul_le (h : ℝ) (U : W.C.Cut) : v.power h 1 * U ≤ U := by
  have h1 := cut_mul_le_mul_left (power_le_full v h 1) U
  rwa [full_one, one_mul] at h1

lemma map_power_one_mul (h : ℝ) (u : U ≤ f.src.full) :
    f.map (v.power h 1 * U) = v.power h 1 * f.map U := by
  have := map_id_mul_cut (power_le_full v h 1) u
  simpa only [id_one, one_mul] using this

lemma map_power (h : ℝ) (s : f.src = A) :
    f.map (v.power h A) = v.power h 1 * f.im := by
  rw [← power_one_mul v h A, map_power_one_mul v h (s ▸ le_rfl), Arr.map_full s]

lemma map_power_le (h : ℝ) (hf : Arr.On f A B) :
    f.map (v.power h A) ≤ v.power h B := by
  rw [map_power v h hf.src, ← power_one_mul v h B]
  exact cut_mul_le_mul_right _ (hf.tgt ▸ f.im_le_full)

lemma map_power_of_epi (h : ℝ) (hf : Arr.On f A B) (e : f.Epi) :
    f.map (v.power h A) = v.power h B := by
  rw [map_power v h hf.src, e.im, hf.tgt, power_one_mul]

lemma ker_reduce (h : ℝ) (A : W.C.Ob) : (v.reduce h A).ker = v.power h A :=
  (exact_reduce v h A).eq.symm

lemma redArr_zero_arr (h : ℝ) (A B : W.C.Ob) :
    v.redArr h (A.zero B) = (v.red h A).zero (v.red h B) :=
  mul_zero_arr (v.tape h).id A B

lemma iso_redArr (h : ℝ) (i : f.Iso) : (v.redArr h f).Iso := by
  obtain ⟨g, hg_on, hg_sq, _⟩ := outOf_exists i.2 (by rw [Ob.src_id])
    (by rw [i.1.ker, Ob.ker_id])
  have hg_right : Arr.comp f g = f.tgt.id := by
    apply i.2.cancel (by rw [Arr.src_comp, hg_on.src]) (by rw [Ob.src_id])
    rw [Arr.comp_assoc, hg_sq, Arr.comp_id rfl, Arr.id_comp rfl]
  have hleft : Arr.comp ((v.tape h).id * g) (v.redArr h f) = (v.redArr h f).src.id := by
    rw [Coh.Place.redArr, ← comp_mul_comp (Ob.src_id (v.tape h)) hg_on.src.symm,
      Arr.comp_id (Ob.src_id (v.tape h)), hg_sq, src_mul, Ob.src_id]
    exact (id_mul (v.tape h) f.src).symm
  have hright : Arr.comp (v.redArr h f) ((v.tape h).id * g) = (v.redArr h f).tgt.id := by
    rw [Coh.Place.redArr, ← comp_mul_comp (Ob.src_id (v.tape h)) hg_on.tgt,
      Arr.comp_id (Ob.src_id (v.tape h)), hg_right, tgt_mul, Ob.tgt_id]
    exact (id_mul (v.tape h) f.tgt).symm
  exact ⟨mono_of_left_inv hleft, epi_of_right_inv hright⟩

lemma epi_redArr (h : ℝ) (e : f.Epi) : (v.redArr h f).Epi :=
  epi_id_mul_of_epi (v.tape h) e

lemma shortExact_redArr (h : ℝ) (ex : ShortExact f g) (b : W.Bundle g.tgt) :
    ShortExact (v.redArr h f) (v.redArr h g) :=
  id_mul_shortExact_of_flat_tgt ex b.flat (v.tape h)

lemma killed_tape_mul {h : ℝ} (a : v.Killed h A) (u : U ≤ A.full) :
    (v.tape h).full * U = U := by
  rw [← map_reduce v h u, killed_reduce_eq v a, Ob.map_id, inf_of_le_left u]

lemma red_red_of_ge (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    v.red k (v.red h A) = v.red h A :=
  killed_red_eq v (killed_of_le v (killed_red v p A) le)

lemma reduce_red_of_ge (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    v.reduce k (v.red h A) = (v.red h A).id :=
  killed_reduce_eq v (killed_of_le v (killed_red v p A) le)

lemma reduce_reduce_of_ge (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    Arr.comp (v.reduce k (v.red h A)) (v.reduce h A) = v.reduce h A := by
  rw [reduce_red_of_ge v p le, Arr.id_comp (tgt_reduce v h A)]

lemma reduce_comm_self (h k : ℝ) (hp : 0 ≤ h) (hk : 0 ≤ k) (A : W.C.Ob) :
    Arr.comp (v.reduce h (v.red k A)) (v.reduce k A) =
      Arr.comp (v.reduce k (v.red h A)) (v.reduce h A) := by
  have he : v.redArr h (v.reduce k A) = v.reduce k (v.red h A) := by
    unfold Coh.Place.redArr Coh.Place.reduce Coh.Place.red
    rw [← mul_assoc, mul_comm_tapeProj v hp k, mul_assoc, ← id_mul]
  rw [← he, redArr_reduce v h (reduce_on v k A)]

lemma reduce_reduce_of_le (p : 0 ≤ k) (le : k ≤ h) (A : W.C.Ob) :
    Arr.comp (v.reduce k (v.red h A)) (v.reduce h A) = v.reduce k A := by
  rw [reduce_comm_self v k h p (p.trans le), reduce_reduce_of_ge v p le]

lemma tgt_down (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    (v.down k h A).tgt = v.red h A := by
  rw [Coh.Place.down, tgt_reduce, red_red_of_le v p le]

lemma down_on (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    Arr.On (v.down k h A) (v.red k A) (v.red h A) :=
  ⟨src_reduce v h (v.red k A), tgt_down v p le A⟩

lemma down_reduce (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    Arr.comp (v.down k h A) (v.reduce k A) = v.reduce h A :=
  reduce_reduce_of_le v p le A

lemma down_nat (h : ℝ) (hf : Arr.On f (v.red k A) (v.red k B)) :
    Arr.comp (v.down k h B) f = Arr.comp (v.redArr h f) (v.down k h A) :=
  (redArr_reduce v h hf).symm

lemma red_eq_right (h : ℝ) (hp : 0 ≤ h) (A : W.C.Ob) :
    v.red h A = A * v.tape h := by
  have := congrArg Arr.tgt (central_tape v hp A)
  rw [(swap_on _ _).tgt, Ob.tgt_id] at this
  exact this.symm

lemma coprime_sup_mul {w : W.Place} (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (U : W.C.Cut) :
    v.power h 1 * U ⊔ w.power k 1 * U = U := by
  rw [← Rectangle.sup_mul, c p q, full_one, one_mul]

lemma coprime_crt {w : W.Place} (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k)
    (u : U ≤ A.full) :
    U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U := by
  rw [ker_reduce, ker_reduce, ← power_one_mul v h A, ← power_one_mul w k A]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ((coprime_sup_mul v c p q U).symm.trans_le ?_)
  exact sup_le_sup
    (le_inf (power_one_mul_le v h U) (cut_mul_le_mul_right _ u))
    (le_inf (power_one_mul_le w k U) (cut_mul_le_mul_right _ u))

end PlaceMore

/-! ### Specialization (`C03/Loc/Spec/Basic`) -/

section SpecBasic
variable {W : Coh} [W.Strict] {v : W.Place} {A B : W.C.Ob} {X Y : W.G.Cut}
  {f : W.C.Arr} {h k : ℝ}

lemma dom_inf (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊓ Y) :=
  ⟨⟨a.bundle, inf_le_left.trans a.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr (reg_inf (a.ok.resolve_left e) (b.ok.resolve_left e))⟩

lemma dom_sup (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊔ Y) :=
  ⟨⟨a.bundle, sup_le a.le b.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr (reg_sup (a.ok.resolve_left e) (b.ok.resolve_left e))⟩

lemma dom_map (a : v.Dom A X) (b : W.Bundle B) (hf : Arr.On f A B) :
    v.Dom B ((W.η.arr f).map X) :=
  ⟨⟨b, by rw [← hf.tgt, ← W.η.tgt_arr]; exact (W.η.arr f).map_le_full X⟩,
    a.ok.imp_right fun r => reg_map r b hf⟩

lemma dom_comap (b : v.Dom B Y) (a : W.Bundle A) (hf : Arr.On f A B) :
    v.Dom A ((W.η.arr f).comap Y) :=
  ⟨⟨a, by rw [← hf.src, ← W.η.src_arr]; exact (W.η.arr f).comap_le_full Y⟩,
    b.ok.imp_right fun r => reg_comap r a hf⟩

lemma reg_spec_eq_reduce (a : W.Reg A X) (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.reduce h A).map (W.sat A X) := by
  rw [map_reduce v h (reg_sat_le a), v.spec_reg p a]; rfl

lemma reg_shortExact_red (a : W.Reg A X) (v : W.Place) (h : ℝ) :
    ShortExact (v.redArr h (W.inc A X)) (v.redArr h (W.proj A X)) :=
  shortExact_redArr v h (coh_shortExact W A X) (by rw [tgt_proj]; exact reg_bundle_post a)

lemma reg_im_red_inc (a : W.Reg A X) (v : W.Place) (p : 0 ≤ h) :
    (v.redArr h (W.inc A X)).im = v.spec h A X := by
  rw [im_redArr v h (tgt_inc W A X), reg_im_inc a, reg_spec_eq_reduce a v p]

lemma spec_full (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A (W.η.ob A).full = (v.red h A).full := by
  rw [v.spec_reg p (bundle_reg_full a), sat_full, Coh.Place.red, full_mul]; rfl

lemma spec_bot (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A ⊥ = ⊥ := by
  rw [v.spec_reg p (bundle_reg_bot a), bundle_sat_bot a, mul_bot_cut]

lemma dom_spec_le (a : v.Dom A X) (p : 0 ≤ h) :
    v.spec h A X ≤ (v.red h A).full := by
  rcases a.ok with e | r
  · exact e.spec_le p a.toHost
  · rw [← reg_im_red_inc r v p]
    exact (v.redArr h (W.inc A X)).im_le_full.trans_eq (by rw [tgt_redArr, tgt_inc])

lemma dom_charge_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge (v.spec h A X) = v.weight * h * len X := by
  rcases a.ok with e | r
  · exact e.charge_spec p a.toHost
  · rw [← reg_im_red_inc r v p,
      d_im W (A := v.red h (W.pre A X)) (by rw [src_redArr, src_inc]) (reg_shortExact_red r v h).mono,
      d_red v p (reg_bundle_pre r), reg_r_pre r]

lemma dom_map_spec (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y)
    (hf : Arr.On f A B) (le : (W.η.arr f).map X ≤ Y) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.map_spec p a.toHost b.toHost hf le
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  rw [reg_spec_eq_reduce r v p, reg_spec_eq_reduce s v p, map_redArr_reduce v h hf]
  exact (v.reduce h B).map_mono (reg_map_sat_le r s hf le)

lemma dom_mono (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) (le : X ≤ Y) :
    v.spec h A X ≤ v.spec h A Y := by
  have i : (W.η.arr A.id).map X ≤ Y := by
    rw [arr_idT W.η, Ob.map_id, inf_of_le_left a.le]; exact le
  have j := dom_map_spec a p b (id_on A) i
  rwa [redArr_id, Ob.map_id, inf_of_le_left (dom_spec_le a p)] at j

lemma dom_down_spec (a : v.Dom A X) (p : 0 ≤ k) (le : k ≤ h) :
    (v.down h k A).map (v.spec h A X) = v.spec k A X := by
  rcases a.ok with e | r
  · exact e.down_spec p le a.toHost
  · rw [Coh.Place.down, reg_spec_eq_reduce r v (p.trans le), reg_spec_eq_reduce r v p,
      ← Arr.map_comp, reduce_reduce_of_le v p le]

lemma dom_spec_inf_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A (X ⊓ Y) ≤ v.spec h A X ⊓ v.spec h A Y :=
  le_inf (dom_mono (dom_inf a b) p a inf_le_left) (dom_mono (dom_inf a b) p b inf_le_right)

lemma dom_le_spec_sup (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A X ⊔ v.spec h A Y ≤ v.spec h A (X ⊔ Y) :=
  sup_le (dom_mono a p (dom_sup a b) le_sup_left) (dom_mono b p (dom_sup a b) le_sup_right)

lemma dom_map_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (hf : Arr.On f A B) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B ((W.η.arr f).map X) :=
  dom_map_spec a p (dom_map a b hf) hf le_rfl

lemma dom_spec_comap_le (b : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A) (hf : Arr.On f A B) :
    v.spec h A ((W.η.arr f).comap Y) ≤ (v.redArr h f).comap (v.spec h B Y) := by
  have c := dom_comap b a hf
  rw [← Arr.map_le_iff_le_comap (by rw [src_redArr, hf.src]; exact dom_spec_le c p)]
  exact dom_map_spec c p b hf (by rw [Arr.map_comap]; exact inf_le_right)

end SpecBasic

/-! ### Loss, cutLoss, and Isogeny (`C03/Loc/Loss/{Basic,Generic,CRT,Defect,Equality,Sum}`) -/

def cohLoss (W : Coh) (f : W.C.Arr) : ℝ :=
  W.deg f.src (W.η.arr f).ker + W.deg f.tgt (W.η.arr f).im - W.d f.src

def cohCutLoss (W : Coh) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  W.deg f.src (X ⊓ (W.η.arr f).comap Y) + W.deg f.tgt ((W.η.arr f).map X ⊔ Y) -
    W.deg f.src X - W.deg f.tgt Y

def placeDefect {W : Coh} (v : W.Place) (h : ℝ) (f : W.C.Arr) : ℝ :=
  v.weight * h * len (W.η.arr f).im - W.charge (v.redArr h f).im

def placeCutDefect {W : Coh} (v : W.Place) (h : ℝ) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  v.weight * h * gap ((W.η.arr f).map X) Y
    - W.charge.gap ((v.redArr h f).map (v.spec h f.src X)) (v.spec h f.tgt Y)

def placeTotalCutDefect {W : Coh} (v : W.Place) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  ⨆ r : Set.Ici (0 : ℝ), placeCutDefect v r f X Y

section LossCalc
variable {W : Coh} [W.Strict] {A B D : W.C.Ob} {f g : W.C.Arr} {X X' Y Y' : W.G.Cut}

lemma loss_eq (hf : Arr.On f A B) :
    cohLoss W f = W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im - W.d A := by
  rw [cohLoss, hf.src, hf.tgt]

lemma cutLoss_eq (hf : Arr.On f A B) (X Y : W.G.Cut) :
    cohCutLoss W f X Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.deg A X - W.deg B Y := by
  rw [cohCutLoss, hf.src, hf.tgt]

lemma cutLoss_split (h : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    cohCutLoss W f X Y =
      cohCutLoss W f (X ⊓ (W.η.arr f).comap Y') Y + cohCutLoss W f X Y' := by
  have hm : (W.η.arr f).map X ⊔ Y' = (W.η.arr f).map X ⊔ Y :=
    le_antisymm (sup_le le_sup_left h') (sup_le_sup_left h _)
  unfold cohCutLoss
  rw [inf_assoc, inf_of_le_right ((W.η.arr f).comap_mono h), hm, Arr.map_inf_comap,
    inf_comm _ Y', inf_sup_assoc_of_le _ h, inf_of_le_left h']
  abel

lemma cutLoss_split' (h : X' ≤ X) (h' : X ⊓ (W.η.arr f).comap Y ≤ X')
    (hx : X' ≤ (W.η.ob f.src).full) :
    cohCutLoss W f X Y =
      cohCutLoss W f X' Y + cohCutLoss W f X ((W.η.arr f).map X' ⊔ Y) := by
  rw [cutLoss_split (Y' := (W.η.arr f).map X' ⊔ Y) le_sup_right
    (sup_le_sup ((W.η.arr f).map_mono h) le_rfl), sup_comm _ Y,
    Arr.comap_sup_map, W.η.src_arr, inf_of_le_left hx, ← inf_sup_assoc_of_le _ h,
    sup_of_le_right h']

lemma loss_eq_sub (hf : Arr.On f A B) (hb : W.Bundle B) :
    cohLoss W f = W.deg B (W.η.arr f).im - W.charge f.im := by
  have e : W.charge f.im + W.charge f.ker = W.d A := hf.src ▸ W.charge.arr_add_ker f
  rw [loss_eq hf, Coh.deg, bundle_sat_ker hb hf, ← e]; abel

lemma loss_of_mono (hf : Arr.On f A B) (hb : W.Bundle B) (hm : f.Mono) :
    cohLoss W f = W.deg B (W.η.arr f).im - W.d A := by
  rw [loss_eq_sub hf hb, d_im W hf.src hm]

lemma loss_of_eta_epi (hf : Arr.On f A B) (he : (W.η.arr f).Epi) :
    cohLoss W f = W.deg A (W.η.arr f).ker + W.d B - W.d A := by
  rw [loss_eq hf, he.im, W.η.tgt_arr, hf.tgt, deg_full]

lemma loss_nonneg (hf : Arr.On f A B) (hb : W.Bundle B) : 0 ≤ cohLoss W f := by
  rw [loss_eq hf]; exact sub_nonneg.mpr (deg_ker_im hf hb)

lemma cutLoss_nonneg (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    0 ≤ cohCutLoss W f X Y := by
  rw [cutLoss_eq hf, sup_comm, sub_sub]
  exact sub_nonneg.mpr (map_supermod hf hx hy)

lemma cutLoss_eq_sub (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    cohCutLoss W f X Y =
      W.deg B ((W.η.arr f).map X ⊔ Y) - W.charge (f.map (W.sat A X) ⊔ W.sat B Y) := by
  rw [cutLoss_eq hf, sub_sub, map_balance hf hx hy, sup_comm (f.map _)]
  abel

lemma cutLoss_full_bot (hf : Arr.On f A B) (hb : W.Bundle B) :
    cohCutLoss W f (W.η.ob A).full ⊥ = cohLoss W f := by
  rw [cutLoss_eq hf, bundle_deg_bot hb, deg_full, sub_zero, Arr.comap_bot,
    Arr.map_full (by rw [W.η.src_arr, hf.src]), sup_bot_eq,
    inf_of_le_right (by rw [← hf.src, ← W.η.src_arr]; exact (W.η.arr f).ker_le_full),
    loss_eq hf]

lemma cutLoss_le_of_split (hf : Arr.On f A B)
    (hx : W.Reg A X) (hy : W.Reg B Y) (hy' : W.Reg B Y')
    (h : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    cohCutLoss W f X Y' ≤ cohCutLoss W f X Y := by
  rw [cutLoss_split h h']
  exact le_add_of_nonneg_left (cutLoss_nonneg hf (reg_inf hx (reg_comap hy' hx.bundle hf)) hy)

lemma isogeny_mono (h : W.Isogeny A B f) : f.Mono :=
  bundle_mono h.source h.on.src h.generic.1

lemma isogeny_d_le (h : W.Isogeny A B f) : W.d A ≤ W.d B :=
  bundle_d_le h.source h.on h.generic

lemma isogeny_iso (h : W.Isogeny A B f) (e : W.d B ≤ W.d A) : f.Iso :=
  bundle_iso h.source h.on h.generic e

lemma isogeny_r_eq (h : W.Isogeny A B f) : W.r A = W.r B := by
  have := h.generic.rk_eq
  simpa [W.η.src_arr, W.η.tgt_arr, h.on.src, h.on.tgt, rk_eta] using this

lemma isogeny_of_mono (hf : Arr.On f A B) (hb : W.Bundle B)
    (hm : f.Mono) (hr : W.r B ≤ W.r A) : W.Isogeny A B f :=
  ⟨bundle_of_mono hb hf hm, hb, hf, eta_iso_of_mono W hf hm hr⟩

lemma isogeny_of_iso (hf : Arr.On f A B) (ha : W.Bundle A) (hi : f.Iso) :
    W.Isogeny A B f :=
  ⟨ha, bundle_of_iso ha hf hi, hf, iso_arrT W.η hi⟩

lemma isogeny_comp (hg : W.Isogeny B D g) (hf : W.Isogeny A B f) :
    W.Isogeny A D (Arr.comp g f) :=
  isogeny_of_mono (hg.on.comp hf.on) hg.target
    ((isogeny_mono hg).comp (isogeny_mono hf) (hf.on.tgt.trans hg.on.src.symm))
    ((isogeny_r_eq hf).trans (isogeny_r_eq hg)).ge

lemma isogeny_reg_map (hf : W.Isogeny A B f) (hx : W.Reg A X) :
    W.Reg B ((W.η.arr f).map X) :=
  reg_map hx hf.target hf.on

lemma isogeny_reg_comap (hf : W.Isogeny A B f) (hy : W.Reg B Y) :
    W.Reg A ((W.η.arr f).comap Y) :=
  reg_comap hy hf.source hf.on

lemma isogeny_map_comap (hf : W.Isogeny A B f) (hy : W.Host B Y) :
    (W.η.arr f).map ((W.η.arr f).comap Y) = Y :=
  hf.generic.2.map_comap (by rw [W.η.tgt_arr, hf.on.tgt]; exact hy.le)

lemma isogeny_loss (h : W.Isogeny A B f) : cohLoss W f = W.d B - W.d A := by
  rw [loss_of_mono h.on h.target (isogeny_mono h), h.generic.2.im, W.η.tgt_arr, h.on.tgt, deg_full]

lemma isogeny_deg_map_diff (hf : W.Isogeny A B f) (hx : W.Reg A X) :
    W.deg B ((W.η.arr f).map X) - W.deg A X = cohCutLoss W f X ⊥ := by
  rw [cutLoss_eq hf.on, Arr.comap_bot, hf.generic.1.ker, inf_bot_eq, sup_bot_eq,
    bundle_deg_bot hx.bundle, bundle_deg_bot hf.target, zero_add, sub_zero]

lemma isogeny_deg_map_diff_sub (hf : W.Isogeny A B f)
    (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X') :
    (W.deg B ((W.η.arr f).map X') - W.deg A X') -
      (W.deg B ((W.η.arr f).map X) - W.deg A X) =
      cohCutLoss W f X' ((W.η.arr f).map X) := by
  rw [isogeny_deg_map_diff hf hx', isogeny_deg_map_diff hf hx,
    cutLoss_split' le (by rw [Arr.comap_bot, hf.generic.1.ker, inf_bot_eq]; exact bot_le)
      (by rw [hf.on.src]; exact hx.le), sup_bot_eq]
  ring

lemma isogeny_postMap [W.Strict] (hf : W.Isogeny A B f) (hx : W.Reg A X)
    (e : (W.η.arr f).map X = Y) :
    W.Isogeny (W.post A X) (W.post B Y) (cohPostMap W f X Y) := by
  subst Y
  have hy := isogeny_reg_map hf hx
  refine ⟨reg_bundle_post hx, reg_bundle_post hy, postMap_on W hf.on .., ?_⟩
  rw [eta_postMap hf.on hx hy le_rfl]
  exact iso_quotMap hf.generic (by rw [W.η.src_arr, hf.on.src]; exact hx.le) rfl

end LossCalc

/-! ### Local defects and CRT sum bound (`C03/Loc/Loss/{CRT,Defect,Equality,Sum}`) -/

section DefectCalc
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr} {X Y : W.G.Cut} {h k : ℝ}

lemma sum_gap_map_le {ι : Type*} (s : Finset ι) (fv : ι → W.C.Arr) {K U V : W.C.Cut}
    (hf : ∀ i ∈ s, (fv i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (fv i).ker) ⊔ (J ⊓ (fv j).ker) = J)
    (hU : U ≤ A.full) (hK : K ≤ U)
    (he : W.η.cut K = W.η.cut U)
    (hmap : ∀ i ∈ s, (fv i).map K ≤ (fv i).map V) :
    ∑ i ∈ s, W.charge.gap ((fv i).map U) ((fv i).map V)
      ≤ W.charge U - W.charge K := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (charge_le_of_eta_eq W hK hU he)
  | @insert i s hi ih =>
    let U' := U ⊓ (fv i).comap ((fv i).map V)
    have hi₁ := Finset.mem_insert_self i s
    have hIU : U ≤ (fv i).src.full := (hf i hi₁).symm ▸ hU
    have hK' : K ≤ U' := le_inf hK
      ((Arr.map_le_iff_le_comap (hK.trans hIU)).mp (hmap i hi₁))
    have h' : U' ≤ U := inf_le_left
    have he' : W.η.cut K = W.η.cut U' :=
      le_antisymm (cut_mono W.η hK') ((cut_mono W.η h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (fv j).map U = (fv j).map U' := by
      refine le_antisymm ?_ ((fv j).map_mono h')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : U ⊓ (fv i).ker ≤ U' := inf_le_inf_left _ ((fv i).ker_le_comap _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) U hU, Arr.map_sup]
      exact sup_le ((fv j).map_mono hker)
        (((fv j).map_mono inf_le_right).trans (by rw [Arr.map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj l hl => crt j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl))
      (h'.trans hU) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, W.charge.gap_map (fv i) hIU]
    change W.charge U - W.charge U' + _ ≤ _
    rw [← sub_add_sub_cancel (W.charge U) (W.charge U') (W.charge K)]
    exact add_le_add le_rfl (le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => by rw [hsame j hj])) hsum)

lemma cutDefect_eq (v : W.Place) (h : ℝ) (hf : Arr.On f A B) (X Y : W.G.Cut) :
    placeCutDefect v h f X Y =
      v.weight * h * gap ((W.η.arr f).map X) Y
        - W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) := by
  rw [placeCutDefect, hf.src, hf.tgt]

lemma cutDefect_eq_sup (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y =
      W.charge (v.spec h B ((W.η.arr f).map X ⊔ Y)) -
        W.charge ((v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y) := by
  rw [cutDefect_eq v h hf, gap_eq_sup, mul_sub, W.charge.gap_eq_sup, dom_charge_spec b p,
    dom_charge_spec (dom_sup (dom_map a b.bundle hf) b) p]
  abel

lemma cutDefect_sup_le (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y ≤
      v.spec h B ((W.η.arr f).map X ⊔ Y) :=
  (sup_le_sup (dom_map_spec_le a p b.bundle hf) le_rfl).trans
    (dom_le_spec_sup (dom_map a b.bundle hf) p b)

lemma cutDefect_eq_inf (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y =
      W.charge (v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y)) -
        W.charge (v.spec h A (X ⊓ (W.η.arr f).comap Y)) := by
  rw [cutDefect_eq v h hf, Arr.gap_map, W.charge.gap_map, gap, Charge.gap,
    dom_charge_spec a p, dom_charge_spec (dom_inf a (dom_comap b a.bundle hf)) p, mul_sub]
  · abel
  · rw [src_redArr, hf.src]; exact dom_spec_le a p
  · rw [W.η.src_arr, hf.src]; exact a.le

lemma cutDefect_inf_le (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    v.spec h A (X ⊓ (W.η.arr f).comap Y) ≤
      v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) :=
  (dom_spec_inf_le a p (dom_comap b a.bundle hf)).trans
    (inf_le_inf le_rfl (dom_spec_comap_le b p a.bundle hf))

lemma cutDefect_nonneg (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) : 0 ≤ placeCutDefect v h f X Y := by
  rw [cutDefect_eq_inf v p hf a b, sub_nonneg]
  exact (tor_strict (tor_red v p A)).monotoneOn
    ((cutDefect_inf_le v p hf a b).trans (inf_le_left.trans (dom_spec_le a p)))
    (inf_le_left.trans (dom_spec_le a p))
    (cutDefect_inf_le v p hf a b)

lemma cutDefect_le (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y ≤ v.weight * h * gap ((W.η.arr f).map X) Y := by
  rw [cutDefect_eq v h hf, Charge.gap, sub_le_self_iff, sub_nonneg]
  have hle : (v.redArr h f).map (v.spec h A X) ≤ (v.red h B).full := by
    rw [← hf.tgt, ← tgt_redArr v h f]; exact (v.redArr h f).map_le_full _
  exact (tor_strict (tor_red v p B)).monotoneOn (inf_le_left.trans hle) hle inf_le_left

lemma cutDefect_full_bot (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Bundle A) (b : W.Bundle B) :
    placeCutDefect v h f (W.η.ob A).full ⊥ = placeDefect v h f := by
  rw [cutDefect_eq v h hf, spec_full v p a, spec_bot v p b,
    Arr.map_full (by rw [W.η.src_arr, hf.src]),
    Arr.map_full (by rw [src_redArr, hf.src])]
  simp [placeDefect, gap, Charge.gap, W.charge.zero]

lemma defect_eq_im (v : W.Place) (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    placeDefect v h f = W.charge (v.spec h B (W.η.arr f).im) - W.charge (v.redArr h f).im := by
  rw [dom_charge_spec ((bundle_reg_im b t).dom v) p, placeDefect, Arr.len_im]

lemma defect_eq_ker (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Bundle A) (b : W.Bundle B) :
    placeDefect v h f = W.charge (v.redArr h f).ker - W.charge (v.spec h A (W.η.arr f).ker) := by
  rw [← cutDefect_full_bot v p hf a b,
    cutDefect_eq_inf v p hf ((bundle_reg_full a).dom v) ((bundle_reg_bot b).dom v),
    spec_full v p a, spec_bot v p b, Arr.comap_bot, Arr.comap_bot,
    inf_of_le_right (by rw [← hf.src, ← src_redArr v h f]; exact (v.redArr h f).ker_le_full),
    inf_of_le_right (by rw [← hf.src, ← W.η.src_arr]; exact (W.η.arr f).ker_le_full)]

lemma defect_zero_ker (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Bundle A) (b : W.Bundle B) :
    placeDefect v h f = 0 ↔ v.spec h A (W.η.arr f).ker = (v.redArr h f).ker := by
  rw [defect_eq_ker v p hf a b, sub_eq_zero, eq_comm]
  have hk_le : (v.redArr h f).ker ≤ (v.red h A).full := by
    rw [← hf.src, ← src_redArr v h f]; exact (v.redArr h f).ker_le_full
  have hle : v.spec h A (W.η.arr f).ker ≤ (v.redArr h f).ker := by
    have := dom_spec_comap_le ((bundle_reg_bot b).dom v) p a hf
    rwa [spec_bot v p b, Arr.comap_bot, Arr.comap_bot] at this
  refine ⟨fun e => by_contra fun n =>
    (tor_strict (tor_red v p A) (hle.trans hk_le) hk_le (hle.lt_of_ne n)).ne e, congrArg _⟩

lemma defect_zero_epi (v : W.Place) (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    placeDefect v h f = 0 ↔ (v.redArr h f).Epi := by
  have hle : (v.redArr h f).im ≤ v.spec h B (W.η.arr f).im := by
    rw [im_redArr v h t, reg_spec_eq_reduce (bundle_reg_im b t) v p]
    exact (v.reduce h B).map_mono ((reg_le_sat_iff (bundle_reg_im b t) (t ▸ f.im_le_full)).mpr (cut_imT W.η f).le)
  rw [defect_eq_im v p t b, e.im, W.η.tgt_arr, t, spec_full v p b, sub_eq_zero]
  rw [e.im, W.η.tgt_arr, t, spec_full v p b] at hle
  refine ⟨fun eq => by
    unfold Arr.Epi; rw [tgt_redArr, t]
    exact by_contra fun n =>
      (tor_strict (tor_red v p B) hle (Set.mem_Iic.mpr le_rfl) (hle.lt_of_ne n)).ne' eq,
    fun hep => by rw [hep.im, tgt_redArr, t]⟩

lemma isogeny_defect_zero (hf : W.Isogeny A B f) (v : W.Place) (p : 0 ≤ h) :
    placeDefect v h f = 0 ↔ (v.redArr h f).Iso := by
  have a := defect_zero_ker v p hf.on hf.source hf.target
  rw [hf.generic.1.ker, spec_bot v p hf.source, eq_comm] at a
  have b := defect_zero_epi v p hf.on.tgt hf.target hf.generic.2
  exact ⟨fun e => ⟨(a.mp e.symm).symm, b.mp e⟩, fun i => (a.mpr i.1.symm).symm⟩

lemma shrink_iff (v : W.Place) (h : ℝ) {I Z : W.C.Cut} (u : Z ≤ B.full) (l : I ≤ Z)
    (e : W.η.cut I = W.η.cut Z) :
    W.charge ((v.reduce h B).map Z) - W.charge ((v.reduce h B).map I)
        = W.charge Z - W.charge I ↔
      Z ⊓ v.power h B ≤ I := by
  rw [W.charge.map_eq_gap (by rw [src_reduce]; exact u),
    W.charge.map_eq_gap (by rw [src_reduce]; exact l.trans u),
    Charge.gap, Charge.gap, ker_reduce, sub_sub_sub_comm, sub_eq_self, sub_eq_zero]
  have le : I ⊓ v.power h B ≤ Z ⊓ v.power h B := inf_le_inf l le_rfl
  constructor
  · intro q
    rw [← eq_of_charge_le_eta_eq W le (inf_le_left.trans u)
      (by rw [cut_infT W.η (l.trans u) (power_le_full v h B),
        cut_infT W.η u (power_le_full v h B), e]) q.le]
    exact inf_le_left
  · intro h'
    exact congrArg _ (le_antisymm (le_inf h' inf_le_right) le)

lemma defect_eq_loss_iff_of_epi (v : W.Place) (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    placeDefect v h f = cohLoss W f ↔ v.power h B ≤ f.im := by
  have r := bundle_reg_im b t
  have eq_im : W.sat B (W.η.arr f).im = B.full := by
    rw [e.im, W.η.tgt_arr, t, sat_full]
  rw [defect_eq_im v p t b, loss_eq_sub ⟨rfl, t⟩ b,
    im_redArr v h t, reg_spec_eq_reduce r v p, Coh.deg,
    shrink_iff v h (reg_sat_le r) ((reg_le_sat_iff r (t ▸ f.im_le_full)).mpr (cut_imT W.η f).le)
      ((cut_imT W.η f).trans (reg_eta_sat r).symm),
    eq_im, inf_of_le_right (power_le_full v h B)]

lemma cutDefect_eq_loss (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y)
    (lo : (W.η.arr f).ker ≤ X) (hi : Y ≤ (W.η.arr f).map X)
    (e : placeDefect v h f = cohLoss W f) :
    placeCutDefect v h f X Y = cohCutLoss W f X Y := by
  have r_im := bundle_reg_im b.bundle hf.tgt
  have e_sat : W.sat B (W.η.arr f).im ⊓ v.power h B ≤ f.im := by
    rw [defect_eq_im v p hf.tgt b.bundle, loss_eq_sub hf b.bundle,
      im_redArr v h hf.tgt, reg_spec_eq_reduce r_im v p, Coh.deg] at e
    exact (shrink_iff v h (reg_sat_le r_im)
      ((reg_le_sat_iff r_im (hf.tgt ▸ f.im_le_full)).mpr (cut_imT W.η f).le)
      ((cut_imT W.η f).trans (reg_eta_sat r_im).symm)).mp e
  have r_sup := reg_sup (reg_map a b.bundle hf) b
  have hle_sup : f.map (W.sat A X) ⊔ W.sat B Y ≤ W.sat B ((W.η.arr f).map X ⊔ Y) :=
    (reg_le_sat_iff r_sup (sup_le (hf.tgt ▸ f.map_le_full _) (reg_sat_le b))).mpr
      (by rw [cut_supT W.η, reg_eta_map_sat a hf.src, reg_eta_sat b])
  rw [cutDefect_eq_sup v p hf (a.dom v) (b.dom v), cutLoss_eq_sub hf a b,
    reg_spec_eq_reduce r_sup v p, reg_spec_eq_reduce a v p, reg_spec_eq_reduce b v p,
    map_redArr_reduce v h hf, ← Arr.map_sup, Coh.deg]
  refine (shrink_iff v h (reg_sat_le r_sup) hle_sup
    (by rw [cut_supT W.η, reg_eta_map_sat a hf.src, reg_eta_sat b, reg_eta_sat r_sup])).mpr ?_
  rw [sup_of_le_left hi]
  have r_map := reg_map a b.bundle hf
  have le1 : W.sat B ((W.η.arr f).map X) ⊓ v.power h B ≤ f.im :=
    le_trans (inf_le_inf ((reg_le_sat_iff r_im (reg_sat_le r_map)).mpr
      ((reg_eta_sat r_map).le.trans ((W.η.arr f).map_le_im X))) le_rfl) e_sat
  have c := reg_sat_comap r_map hf
  rw [Arr.comap_map_of_le lo (by rw [W.η.src_arr, hf.src]; exact a.le)] at c
  refine le_trans ?_ le_sup_left
  rw [c, Arr.map_comap]
  exact le_inf le1 inf_le_left

private lemma charge_map_bound (t : W.Tor A) (s : f.src = A) {U V : W.C.Cut} (u : U ≤ A.full) (l : V ≤ U) :
    W.charge (f.map U) - W.charge (f.map V) ≤ W.charge U - W.charge V := by
  rw [W.charge.map_eq_gap (s.symm ▸ u), W.charge.map_eq_gap (s.symm ▸ l.trans u),
    Charge.gap, Charge.gap, sub_sub_sub_comm, sub_le_self_iff, sub_nonneg]
  exact (tor_strict t).monotoneOn (inf_le_left.trans (l.trans u)) (inf_le_left.trans u) (inf_le_inf l le_rfl)

lemma cutDefect_mono (v : W.Place) (p : 0 ≤ h) (le : h ≤ k) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y ≤ placeCutDefect v k f X Y := by
  have q := p.trans le
  have c := dom_sup (dom_map a b.bundle hf) b
  have dm : (v.down k h B).map ((v.redArr k f).map (v.spec k A X)) =
      (v.redArr h f).map (v.spec h A X) := by
    have t := redArr_reduce v h (redArr_on v (h := k) hf)
    rw [redArr_redArr_of_le v p le] at t
    rw [← dom_down_spec a p le, Coh.Place.down, ← Arr.map_comp, ← t, Arr.map_comp]
    rfl
  rw [cutDefect_eq_sup v p hf a b, cutDefect_eq_sup v q hf a b,
    ← dom_down_spec c p le, ← dom_down_spec b p le, ← dm, ← Arr.map_sup]
  exact charge_map_bound (tor_red v q B) (src_reduce v h (v.red k B))
    (dom_spec_le c q) (cutDefect_sup_le v q hf a b)

lemma sum_cutDefect_le {ι : Type*} (s : Finset ι) (vv : ι → W.Place) (H : ι → ℝ)
    (c : (s : Set ι).Pairwise fun i j => (vv i).Coprime (vv j))
    (p : ∀ i ∈ s, 0 ≤ H i) (hf : Arr.On f A B) (a : W.Reg A X) (b : W.Reg B Y) :
    ∑ i ∈ s, placeCutDefect (vv i) (H i) f X Y ≤ cohCutLoss W f X Y := by
  have e : W.η.cut (f.map (W.sat A X) ⊔ W.sat B Y) = (W.η.arr f).map X ⊔ Y := by
    rw [cut_supT W.η, reg_eta_map_sat a hf.src, reg_eta_sat b]
  have r_sup := reg_sup (reg_map a b.bundle hf) b
  rw [cutLoss_eq_sub hf a b]
  have eq (i) (hi : i ∈ s) :
      placeCutDefect (vv i) (H i) f X Y =
        W.charge.gap (((vv i).reduce (H i) B).map (W.sat B ((W.η.arr f).map X ⊔ Y)))
          (((vv i).reduce (H i) B).map (f.map (W.sat A X) ⊔ W.sat B Y)) := by
    have le : f.map (W.sat A X) ⊔ W.sat B Y ≤ W.sat B ((W.η.arr f).map X ⊔ Y) :=
      (reg_le_sat_iff r_sup (sup_le (hf.tgt ▸ f.map_le_full _) (reg_sat_le b))).mpr e.le
    rw [cutDefect_eq_sup (vv i) (p i hi) hf (a.dom _) (b.dom _),
      reg_spec_eq_reduce r_sup (vv i) (p i hi),
      reg_spec_eq_reduce a (vv i) (p i hi),
      reg_spec_eq_reduce b (vv i) (p i hi),
      map_redArr_reduce (vv i) (H i) hf, ← Arr.map_sup,
      Charge.gap, inf_of_le_right (((vv i).reduce (H i) B).map_mono le)]
  rw [Finset.sum_congr rfl eq, Coh.deg]
  exact sum_gap_map_le s (fun i => (vv i).reduce (H i) B)
    (fun i _ => src_reduce (vv i) (H i) B)
    (fun i hi j hj n _ => coprime_crt (vv i) (c hi hj n) (p i hi) (p j hj))
    (reg_sat_le r_sup)
    ((reg_le_sat_iff r_sup (sup_le (hf.tgt ▸ f.map_le_full _) (reg_sat_le b))).mpr e.le)
    (e.trans (reg_eta_sat r_sup).symm)
    (fun _ _ => le_rfl)

lemma cutDefect_le_loss (v : W.Place) (p : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) :
    placeCutDefect v h f X Y ≤ cohCutLoss W f X Y := by
  simpa using sum_cutDefect_le {()} (fun _ => v) (fun _ => h)
    (by simp) (fun _ _ => p) hf a b

lemma cutDefect_le_total (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) (p : 0 ≤ h) :
    placeCutDefect v h f X Y ≤ placeTotalCutDefect v f X Y :=
  le_ciSup (f := fun r : Set.Ici (0 : ℝ) => placeCutDefect v r f X Y)
    ⟨_, Set.forall_mem_range.mpr fun r => cutDefect_le_loss v r.prop hf a b⟩ ⟨h, p⟩

lemma totalCutDefect_nonneg (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) : 0 ≤ placeTotalCutDefect v f X Y :=
  (cutDefect_nonneg v le_rfl hf (a.dom _) (b.dom _)).trans (cutDefect_le_total v hf a b le_rfl)

lemma tendsto_cutDefect (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) :
    Tendsto (fun r : Set.Ici (0 : ℝ) => placeCutDefect v r f X Y) atTop (𝓝 (placeTotalCutDefect v f X Y)) :=
  tendsto_atTop_ciSup (fun r _ l => cutDefect_mono v r.prop l hf (a.dom _) (b.dom _))
    ⟨_, Set.forall_mem_range.mpr fun r => cutDefect_le_loss v r.prop hf a b⟩

lemma sum_totalCutDefect_le {ι : Type*} (vv : ι → W.Place)
    (c : Pairwise fun i j => (vv i).Coprime (vv j))
    (hf : Arr.On f A B) (a : W.Reg A X) (b : W.Reg B Y) (s : Finset ι) :
    ∑ i ∈ s, placeTotalCutDefect (vv i) f X Y ≤ cohCutLoss W f X Y :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => tendsto_cutDefect (vv i) hf a b)
    (fun r => sum_cutDefect_le s vv (fun _ => r) (fun _ _ _ _ n => c n)
      (fun _ _ => r.prop) hf a b)

end DefectCalc

end Conjectures.Bsd.ClosureC07PrslotTheoryAux
