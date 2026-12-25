import Conjectures.Bsd.ClosureStFinishService.CohSat

/-
Coprime places, reduction subdivision (down/up), and specialization calculus.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Loc/{Coprime,Subdivision,Spec/Basic}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Exactness and tensor helpers -/

section TensorExactAux
variable {C : Sheet} [C.Ab] [C.Tensor] [C.RightExact]

private theorem id_mul_eq_swap (f : C.Arr) (A : C.Ob) :
    A.id * f = Arr.comp (f.tgt.swap A) (Arr.comp (f * A.id) (A.swap f.src)) := by
  have hnat : Arr.comp (f.tgt.swap A) (f * A.id) = Arr.comp (A.id * f) (f.src.swap A) := by
    have := Tensor.braid_nat f A.id
    simp only [Ob.src_id, Ob.tgt_id] at this
    exact this
  rw [← Arr.comp_assoc, hnat, Arr.comp_assoc, swap_swap f.src A,
      Arr.comp_id (by rw [src_mul, Ob.src_id])]

theorem exact_id_mul_of_epi {f g : C.Arr} (hex : Exact f g) (hg : g.Epi) (A : C.Ob) :
    Exact (A.id * f) (A.id * g) := by
  have hm := RightExact.exact A hex hg
  have h1 : A.id * f = Arr.comp (f.tgt.swap A) (Arr.comp (f * A.id) (A.swap f.src)) :=
    id_mul_eq_swap f A
  have h2 : A.id * g = Arr.comp (g.tgt.swap A) (Arr.comp (g * A.id) (A.swap g.src)) :=
    id_mul_eq_swap g A
  have hmid : (A.id * f).tgt = (A.id * g).src := by
    rw [tgt_mul, src_mul, Ob.tgt_id, Ob.src_id, hex.mid]
  refine ⟨hmid, ?_⟩
  have hi_im : (A.id * f).im = (f.tgt.swap A).map (f * A.id).im := by
    rw [h1, Arr.im_comp, Arr.im_comp, epi_im_full (iso_swap A f.src).2,
        (swap_on A f.src).tgt, Arr.map_full (by rw [src_mul, Ob.src_id])]
  have hi_ker : (A.id * g).ker = (A.swap g.src).comap (g * A.id).ker := by
    apply Cut.ext; intro x
    rw [h2, Arr.mem_ker, Arr.mem_comap, Arr.mem_ker]
    have hs : (Arr.comp (g.tgt.swap A) (Arr.comp (g * A.id) (A.swap g.src))).src = (A.swap g.src).src := rfl
    rw [hs]
    have hmem_s : (A.swap g.src) x ∈ (g * A.id).src.full := by
      have hm := (A.swap g.src).apply_mem x
      rwa [(swap_on A g.src).tgt, ← Ob.src_id A, ← src_mul] at hm
    have hmem_t : (g * A.id) ((A.swap g.src) x) ∈ (g.tgt.swap A).src.full := by
      have hm := (g * A.id).apply_mem ((A.swap g.src) x)
      rwa [tgt_mul, Ob.tgt_id, ← (swap_on g.tgt A).src] at hm
    constructor
    · rintro ⟨hx, h0⟩
      refine ⟨hx, hmem_s, mem_cut_bot.mp ?_⟩
      rw [← mono_ker_bot (iso_swap g.tgt A).1]
      exact Arr.mem_ker.mpr ⟨hmem_t, by simpa [Arr.comp_apply] using h0⟩
    · rintro ⟨hx, _, h0⟩
      refine ⟨hx, ?_⟩
      change (g.tgt.swap A) ((g * A.id) ((A.swap g.src) x)) = 0
      rw [h0, (g.tgt.swap A).run.map_zero]
  have hmap_sw : (A.swap f.tgt).map (A.id * f).im = (f * A.id).im := by
    rw [hi_im, ← Arr.map_comp, swap_swap A f.tgt, Ob.map_id,
        inf_eq_left.mpr (by rw [← Ob.tgt_id A, ← tgt_mul]; exact (f * A.id).im_le_full)]
  have hker_sw : (A.swap g.src).map (A.id * g).ker = (g * A.id).ker := by
    rw [hi_ker, Arr.map_comap, epi_im_full (iso_swap A g.src).2, (swap_on A g.src).tgt,
        inf_eq_right.mpr (by rw [← Ob.src_id A, ← src_mul]; exact (g * A.id).ker_le_full)]
  have hmid' : f.tgt = g.src := hex.mid
  have hrev (U : C.Cut) (hU : U ≤ (A * f.tgt).full) :
      (f.tgt.swap A).map ((A.swap f.tgt).map U) = U := by
    rw [← Arr.map_comp, swap_swap f.tgt A, Ob.map_id, inf_eq_left.mpr hU]
  calc (A.id * f).im
      = (f.tgt.swap A).map ((A.swap f.tgt).map (A.id * f).im) :=
          (hrev _ (by rw [← Ob.tgt_id A, ← tgt_mul]; exact (A.id * f).im_le_full)).symm
    _ = (f.tgt.swap A).map ((A.swap f.tgt).map (A.id * g).ker) := by
          congr 1; rw [hmap_sw, hmid', hm.eq, ← hker_sw]
    _ = (A.id * g).ker :=
          hrev _ (by rw [hmid', ← Ob.src_id A, ← src_mul]; exact (A.id * g).ker_le_full)

theorem epi_id_mul {f : C.Arr} (hf : f.Epi) (A : C.Ob) : (A.id * f).Epi := by
  have he : (f * A.id).Epi := RightExact.epi A hf
  rw [id_mul_eq_swap f A]
  exact epi_comp (iso_swap f.tgt A).2
    (epi_comp he (iso_swap A f.src).2 (by rw [(swap_on A f.src).tgt, src_mul, Ob.src_id]))
    (by rw [Arr.tgt_comp, tgt_mul, Ob.tgt_id, (swap_on f.tgt A).src])

private theorem flat_id_mul_mono_tape {W : Coh} [W.Strict] (v : W.Place) {h : ℝ} (hp : 0 ≤ h)
    {A : W.C.Ob} {U : W.C.Cut} (hs : W.Saturated A U) (ha : W.Bundle A) :
    (v.redArr h (A.incl U)).Mono := by
  have hse_a : ShortExact (A.incl U) (A.proj U) := A.shortExact U
  have hb_line : W.Bundle (v.line (-h)) := line_bundle v (-h)
  have hbl : W.Below (v.line (-h)) 1 := below_line_neg v hp
  have hse_t : ShortExact (W.incl (v.line (-h)) 1) (v.tapeProj h) := by
    refine ⟨⟨by rw [(incl_on W _ 1).tgt, src_tapeProj], ?_⟩,
      below_mono_incl hbl, epi_tapeProj v h⟩
    rw [tapeProj_eq_proj, Ob.ker_proj (power_le_full v h 1), Coh.Place.power, Coh.Place.incoming,
        id_one, mul_one]
  have hm_sub : ((v.line (-h)).id * A.incl U).Mono :=
    flat_mono_id_mul hb_line.flat (A.mono_incl U)
  have hm_one : ((1 : W.C.Ob).id * A.incl U).Mono :=
    flat_mono_id_mul W.bundle_one.flat (A.mono_incl U)
  have hm_quot : (W.incl (v.line (-h)) 1 * (A.quot U).id).Mono :=
    flat_mono_mul_id hs.bundle.flat (below_mono_incl hbl)
  have he_sub : (v.tapeProj h * (A.sub U).id).Epi := RightExact.epi (A.sub U) (epi_tapeProj v h)
  have hex_sub : Exact (W.incl (v.line (-h)) 1 * (A.sub U).id) (v.tapeProj h * (A.sub U).id) :=
    RightExact.exact (A.sub U) hse_t.toExact hse_t.epi
  have hex_A : Exact (W.incl (v.line (-h)) 1 * A.id) (v.tapeProj h * A.id) :=
    RightExact.exact A hse_t.toExact hse_t.epi
  have hex_line : Exact ((v.line (-h)).id * A.incl U) ((v.line (-h)).id * A.proj U) :=
    exact_id_mul_of_epi hse_a.toExact hse_a.epi (v.line (-h))
  have hex_one : Exact ((1 : W.C.Ob).id * A.incl U) ((1 : W.C.Ob).id * A.proj U) :=
    exact_id_mul_of_epi hse_a.toExact hse_a.epi 1
  -- Direct 3x3 element chase
  have mono_inj_on_aux : ∀ {f : W.C.Arr}, f.Mono → ∀ {a b : W.C.El},
      a ∈ f.src.full → b ∈ f.src.full → f a = f b → a = b := by
    intro f hm a b ha hb he
    have hsub_mem : a - b ∈ f.src.full := by
      rw [sub_eq_add_neg]; exact f.src.full.sg.add_mem ha (f.src.full.sg.neg_mem hb)
    have hf_sub : f (a - b) = 0 := by
      change f.run (a - b) = 0
      rw [f.run.map_sub, show f.run a = f.run b from he, sub_self]
    have hk : a - b ∈ f.ker := Arr.mem_ker.mpr ⟨hsub_mem, hf_sub⟩
    rw [hm] at hk; exact sub_eq_zero.mp (mem_cut_bot.mp hk)
  change (v.redArr h (A.incl U)).ker = ⊥
  rw [← le_bot_iff]
  intro x hx
  have hx_mem : x ∈ (v.tape h * A.sub U).full := by
    simpa [Coh.Place.redArr, src_mul, Ob.src_id, Ob.src_incl] using (Arr.mem_ker.mp hx).1
  have hx_zero : ((v.tape h).id * A.incl U) x = 0 := (Arr.mem_ker.mp hx).2
  obtain ⟨y, hy_mem, rfl⟩ := Arr.epi_iff.mp he_sub (by simpa [tgt_mul, tgt_tapeProj, Ob.tgt_id] using hx_mem)
  have hy_A : ((v.tapeProj h * A.id) (((1 : W.C.Ob).id * A.incl U) y)) = 0 := by
    have hsq := comp_mul_comp (f := v.tapeProj h) (g := (1 : W.C.Ob).id) (h := A.id) (k := A.incl U)
      (by rw [Ob.tgt_id, src_tapeProj]) (by rw [Ob.tgt_incl, Ob.src_id])
    have hsq' := comp_mul_comp (f := (v.tape h).id) (g := v.tapeProj h) (h := A.incl U) (k := (A.sub U).id)
      (by rw [tgt_tapeProj, Ob.src_id]) (by rw [Ob.tgt_id, Ob.src_incl])
    rw [Arr.id_comp (tgt_tapeProj v h), Arr.comp_id (Ob.src_incl A U)] at hsq'
    rw [Arr.comp_id (src_tapeProj v h), Arr.id_comp (Ob.tgt_incl A U)] at hsq
    have : Arr.comp (v.tapeProj h * A.id) ((1 : W.C.Ob).id * A.incl U) =
        Arr.comp ((v.tape h).id * A.incl U) (v.tapeProj h * (A.sub U).id) := by
      rw [← hsq, ← hsq']
    simpa [Arr.comp_apply] using (congrArg (fun a : W.C.Arr => a y) this).trans hx_zero
  have hy_ker : ((1 : W.C.Ob).id * A.incl U) y ∈ (v.tapeProj h * A.id).ker :=
    Arr.mem_ker.mpr ⟨by
      have hm := ((1 : W.C.Ob).id * A.incl U).apply_mem y
      simpa [src_mul, tgt_mul, Ob.src_id, Ob.tgt_id, src_tapeProj, Ob.tgt_incl] using hm, hy_A⟩
  rw [← hex_A.eq] at hy_ker
  obtain ⟨z, hz_mem, hz_eq⟩ := Arr.mem_im.mp hy_ker
  have hz_proj : ((W.incl (v.line (-h)) 1 * (A.quot U).id) (((v.line (-h)).id * A.proj U) z)) = 0 := by
    have hsq1 := comp_mul_comp (f := W.incl (v.line (-h)) 1) (g := (v.line (-h)).id) (h := (A.quot U).id) (k := A.proj U)
      (by rw [Ob.tgt_id, (incl_on W _ 1).src]) (by rw [Ob.tgt_proj, Ob.src_id])
    have hsq2 := comp_mul_comp (f := (1 : W.C.Ob).id) (g := W.incl (v.line (-h)) 1) (h := A.proj U) (k := A.id)
      (by rw [(incl_on W _ 1).tgt, Ob.src_id]) (by rw [Ob.tgt_id, Ob.src_proj])
    rw [Arr.comp_id (incl_on W _ 1).src, Arr.id_comp (Ob.tgt_proj _ _)] at hsq1
    rw [Arr.id_comp (incl_on W _ 1).tgt, Arr.comp_id (Ob.src_proj _ _)] at hsq2
    have hsq : Arr.comp (W.incl (v.line (-h)) 1 * (A.quot U).id) ((v.line (-h)).id * A.proj U) =
        Arr.comp ((1 : W.C.Ob).id * A.proj U) (W.incl (v.line (-h)) 1 * A.id) := by
      rw [← hsq1, ← hsq2]
    have hpi : Arr.comp (A.proj U) (A.incl U) = (A.sub U).zero (A.quot U) := by
      refine Arr.ext (by rw [Arr.src_comp, Ob.src_incl, Ob.src_zero])
        (by rw [Arr.tgt_comp, Ob.tgt_proj, Ob.tgt_zero]) fun a => ?_
      have : (A.incl U) a ∈ (A.proj U).ker := by
        rw [← hse_a.eq]; exact (A.incl U).apply_mem_im a
      exact (Arr.mem_ker.mp this).2
    have h0 : Arr.comp ((1 : W.C.Ob).id * A.proj U) ((1 : W.C.Ob).id * A.incl U) =
        ((1 : W.C.Ob).id * A.incl U).src.zero ((1 : W.C.Ob).id * A.proj U).tgt := by
      rw [← id_mul_comp 1 hse_a.mid, hpi, mul_zero_arr, src_mul, tgt_mul, Ob.src_id, Ob.tgt_id,
          Ob.src_incl, Ob.tgt_proj]
    calc (W.incl (v.line (-h)) 1 * (A.quot U).id) (((v.line (-h)).id * A.proj U) z)
        = ((1 : W.C.Ob).id * A.proj U) ((W.incl (v.line (-h)) 1 * A.id) z) := congrArg (fun a : W.C.Arr => a z) hsq
      _ = ((1 : W.C.Ob).id * A.proj U) (((1 : W.C.Ob).id * A.incl U) y) := by rw [hz_eq]
      _ = 0 := by
          have := congrArg (fun a : W.C.Arr => a y) h0
          rwa [Arr.comp_apply, Ob.zero_apply] at this
  have hz_k : ((v.line (-h)).id * A.proj U) z = 0 := by
    have hk : ((v.line (-h)).id * A.proj U) z ∈ (W.incl (v.line (-h)) 1 * (A.quot U).id).ker :=
      Arr.mem_ker.mpr ⟨by simpa [src_mul, Ob.src_id, Ob.src_proj, (incl_on W _ 1).src, tgt_mul, Ob.tgt_id, Ob.tgt_proj] using ((v.line (-h)).id * A.proj U).apply_mem z, hz_proj⟩
    rw [hm_quot] at hk; exact mem_cut_bot.mp hk
  have hz_lk : z ∈ ((v.line (-h)).id * A.proj U).ker :=
    Arr.mem_ker.mpr ⟨by simpa [src_mul, Ob.src_id, Ob.src_proj, (incl_on W _ 1).src] using hz_mem, hz_k⟩
  rw [← hex_line.eq] at hz_lk
  obtain ⟨u, hu_mem, hu_eq⟩ := Arr.mem_im.mp hz_lk
  have hsq_u : Arr.comp (W.incl (v.line (-h)) 1 * A.id) ((v.line (-h)).id * A.incl U) =
      Arr.comp ((1 : W.C.Ob).id * A.incl U) (W.incl (v.line (-h)) 1 * (A.sub U).id) := by
    have a := comp_mul_comp (f := W.incl (v.line (-h)) 1) (g := (v.line (-h)).id) (h := A.id) (k := A.incl U)
      (by rw [Ob.tgt_id, (incl_on W _ 1).src]) (by rw [Ob.tgt_incl, Ob.src_id])
    have b := comp_mul_comp (f := (1 : W.C.Ob).id) (g := W.incl (v.line (-h)) 1) (h := A.incl U) (k := (A.sub U).id)
      (by rw [(incl_on W _ 1).tgt, Ob.src_id]) (by rw [Ob.tgt_id, Ob.src_incl])
    rw [Arr.comp_id (incl_on W _ 1).src, Arr.id_comp (Ob.tgt_incl _ _)] at a
    rw [Arr.id_comp (incl_on W _ 1).tgt, Arr.comp_id (Ob.src_incl _ _)] at b
    rw [← a, ← b]
  have hy_eq : ((1 : W.C.Ob).id * A.incl U) ((W.incl (v.line (-h)) 1 * (A.sub U).id) u) =
      ((1 : W.C.Ob).id * A.incl U) y := by
    calc ((1 : W.C.Ob).id * A.incl U) ((W.incl (v.line (-h)) 1 * (A.sub U).id) u)
        = (W.incl (v.line (-h)) 1 * A.id) (((v.line (-h)).id * A.incl U) u) := (congrArg (fun a : W.C.Arr => a u) hsq_u).symm
      _ = (W.incl (v.line (-h)) 1 * A.id) z := by rw [hu_eq]
      _ = ((1 : W.C.Ob).id * A.incl U) y := hz_eq
  have hu_mem_src : (W.incl (v.line (-h)) 1 * (A.sub U).id) u ∈ ((1 : W.C.Ob).id * A.incl U).src.full := by
    have hm := (W.incl (v.line (-h)) 1 * (A.sub U).id).apply_mem u
    have heq_t : (W.incl (v.line (-h)) 1 * (A.sub U).id).tgt = ((1 : W.C.Ob).id * A.incl U).src := by
      rw [tgt_mul, src_mul, (incl_on W _ 1).tgt, Ob.tgt_id, Ob.src_id, Ob.src_incl]
    exact heq_t ▸ hm
  have hy_mem_src : y ∈ ((1 : W.C.Ob).id * A.incl U).src.full := by
    have heq_s : (v.tapeProj h * (A.sub U).id).src = ((1 : W.C.Ob).id * A.incl U).src := by
      rw [src_mul, src_mul, src_tapeProj, Ob.src_id, Ob.src_id, Ob.src_incl]
    exact heq_s ▸ hy_mem
  have hy_u : y = (W.incl (v.line (-h)) 1 * (A.sub U).id) u :=
    mono_inj_on_aux hm_one hy_mem_src hu_mem_src hy_eq.symm
  have hti : Arr.comp (v.tapeProj h) (W.incl (v.line (-h)) 1) = (v.line (-h)).zero (v.tape h) := by
    refine Arr.ext (by rw [Arr.src_comp, (incl_on W _ 1).src, Ob.src_zero])
      (by rw [Arr.tgt_comp, tgt_tapeProj, Ob.tgt_zero]) fun a => ?_
    have : (W.incl (v.line (-h)) 1) a ∈ (v.tapeProj h).ker := by
      rw [← hse_t.eq]; exact (W.incl (v.line (-h)) 1).apply_mem_im a
    exact (Arr.mem_ker.mp this).2
  have hzero : Arr.comp (v.tapeProj h * (A.sub U).id) (W.incl (v.line (-h)) 1 * (A.sub U).id) =
      (W.incl (v.line (-h)) 1 * (A.sub U).id).src.zero (v.tapeProj h * (A.sub U).id).tgt := by
    have hmc := comp_mul_comp (f := v.tapeProj h) (g := W.incl (v.line (-h)) 1)
      (h := (A.sub U).id) (k := (A.sub U).id) (by rw [(incl_on W _ 1).tgt, src_tapeProj]) rfl
    rw [← hmc, hti, Arr.id_comp (Ob.tgt_id (A.sub U)), zero_mul_arr, src_mul, tgt_mul, (incl_on W _ 1).src,
        tgt_tapeProj]
  rw [hy_u]
  refine mem_cut_bot.mpr ?_
  have := congrArg (fun a : W.C.Arr => a u) hzero
  rwa [Arr.comp_apply, Ob.zero_apply] at this

end TensorExactAux

/-! ### Coprime places and reduction subdivision -/

section PlaceSubdiv
variable {W : Coh} [W.Strict] {v w : W.Place} {A B : W.C.Ob} {U : W.C.Cut} {h k l : ℝ} {f : W.C.Arr}

theorem power_one_mul (v : W.Place) (h : ℝ) (A : W.C.Ob) :
    v.power h 1 * A.full = v.power h A := by
  rw [← power_mul v h 1 A, one_mul]

theorem coprime_symm (c : v.Coprime w) : w.Coprime v := by
  intro h k p q; rw [sup_comm]; exact c q p

theorem coprime_sup_mul (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (U : W.C.Cut) :
    v.power h 1 * U ⊔ w.power k 1 * U = U := by
  rw [← Rectangle.sup_mul, c p q, full_one, one_mul]

theorem coprime_sup (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (A : W.C.Ob) :
    v.power h A ⊔ w.power k A = A.full := by
  rw [← power_one_mul v h A, ← power_one_mul w k A, coprime_sup_mul c p q]

theorem coprime_crt (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (hu : U ≤ A.full) :
    U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U := by
  change U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U
  rw [← (exact_reduce v h A).eq, ← (exact_reduce w k A).eq]
  change U ⊓ v.power h A ⊔ U ⊓ w.power k A = U
  rw [← power_one_mul v h A, ← power_one_mul w k A]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ((coprime_sup_mul c p q U).symm.trans_le ?_)
  exact sup_le_sup
    (le_inf ((cut_mul_mono (power_le_full v h 1) le_rfl).trans_eq (by rw [full_one, one_mul]))
      (cut_mul_mono le_rfl hu))
    (le_inf ((cut_mul_mono (power_le_full w k 1) le_rfl).trans_eq (by rw [full_one, one_mul]))
      (cut_mul_mono le_rfl hu))

theorem incoming_add (v : W.Place) (hp : 0 ≤ h) (hq : 0 ≤ k) (A : W.C.Ob) :
    v.incoming (h + k) A = Arr.comp (v.incoming h A) (v.shiftArr (-h) (v.incoming k A)) := by
  have h1 : W.Below (v.line (-(h + k))) (v.line (-h)) := v.mono (by linarith)
  have h2 : W.Below (v.line (-h)) 1 := below_line_neg v hp
  have hcomp : Arr.comp (W.incl (v.line (-h)) 1) (W.incl (v.line (-(h + k))) (v.line (-h))) =
      W.incl (v.line (-(h + k))) 1 := by
    refine bundle_ext W.bundle_one ((incl_on W _ 1).comp (incl_on W _ _)) (incl_on W _ 1) ?_
    rw [arr_compT W.η (by rw [(incl_on W _ _).tgt, (incl_on W _ 1).src]),
        below_eta_incl h1, below_eta_incl h2, below_eta_incl (below_line_neg v (add_nonneg hp hq)),
        line_eta v (-h), line_eta v (-(h + k))]
    exact Arr.ext rfl rfl fun x => Ob.id_apply ((1 : W.G.Ob).id_mem x)
  have hshift : W.incl (v.line (-(h + k))) (v.line (-h)) = v.shiftArr (-h) (W.incl (v.line (-k)) 1) := by
    have hs : (v.shiftArr (-h) (W.incl (v.line (-k)) 1)).src = v.line (-(h + k)) := by
      rw [Coh.Place.shiftArr, src_mul, Ob.src_id, (incl_on W _ 1).src, ← v.add]; ring_nf
    have ht : (v.shiftArr (-h) (W.incl (v.line (-k)) 1)).tgt = v.line (-h) := by
      rw [Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, (incl_on W _ 1).tgt, mul_one]
    refine bundle_ext (line_bundle v (-h)) (incl_on W _ _) ⟨hs, ht⟩ ?_
    rw [below_eta_incl h1, Coh.Place.shiftArr, arr_mulT W.η, arr_idT W.η,
        below_eta_incl (below_line_neg v hq), line_eta v (-h), line_eta v (-k),
        line_eta v (-(h + k)), id_one, one_mul]
  have hcomp_id : Arr.comp A.id A.id = A.id :=
    Arr.ext rfl rfl fun x => Ob.id_apply (A.id_mem x)
  have h1s : (W.incl (v.line (-h)) 1).src = (v.shiftArr (-h) (W.incl (v.line (-k)) 1)).tgt := by
    rw [(incl_on W _ 1).src, Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, (incl_on W _ 1).tgt, mul_one]
  unfold Coh.Place.incoming
  rw [← hcomp, hshift]
  have hmul := comp_mul_comp (f := W.incl (v.line (-h)) 1)
    (g := v.shiftArr (-h) (W.incl (v.line (-k)) 1)) (h := A.id) (k := A.id) h1s.symm rfl
  rw [hcomp_id] at hmul
  rw [hmul, Coh.Place.shiftArr, Coh.Place.shiftArr, mul_assoc]

theorem power_add (v : W.Place) (hp : 0 ≤ h) (hq : 0 ≤ k) (A : W.C.Ob) :
    v.power (h + k) A = v.power h 1 * v.power k A := by
  have h1 : v.power (h + k) A = (Arr.comp (v.incoming h A) (v.shiftArr (-h) (v.incoming k A))).im := by
    rw [Coh.Place.power, incoming_add v hp hq A]
  have htgt : (v.incoming k A).tgt = A := by
    rw [Coh.Place.incoming, tgt_mul, (incl_on W _ 1).tgt, Ob.tgt_id, one_mul]
  have hle : v.power k A ≤ A.full := by
    rw [Coh.Place.power]
    have hm := (v.incoming k A).im_le_full
    rwa [htgt] at hm
  rw [h1, Arr.im_comp, Coh.Place.shiftArr, im_mul, Ob.im_id, Coh.Place.incoming,
      map_mul_cut (f := W.incl (v.line (-h)) 1) (g := A.id)
        (by rw [(incl_on W _ 1).src])
        (by rw [Ob.src_id]; exact hle),
      Ob.map_id, show (v.incoming k A).im = v.power k A from rfl, inf_eq_left.mpr hle,
      show (W.incl (v.line (-h)) 1).map (v.line (-h)).full = (W.incl (v.line (-h)) 1).im from
        Arr.map_full (incl_on W _ 1).src]
  have hp1 : v.power h 1 = (W.incl (v.line (-h)) 1).im := by
    rw [Coh.Place.power, Coh.Place.incoming, im_mul, Ob.im_id, full_one, mul_one]
  rw [hp1]

theorem down_src (v : W.Place) (h k : ℝ) (A : W.C.Ob) : (v.down h k A).src = v.red h A :=
  src_reduce v k (v.red h A)
theorem epi_down (v : W.Place) (h k : ℝ) (A : W.C.Ob) : (v.down h k A).Epi :=
  epi_reduce v k (v.red h A)
theorem ker_down (v : W.Place) (h k : ℝ) (A : W.C.Ob) :
    (v.down h k A).ker = v.power k (v.red h A) :=
  (exact_reduce v k (v.red h A)).eq.symm
theorem tgt_down (v : W.Place) (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    (v.down k h A).tgt = v.red h A := by
  rw [Coh.Place.down, tgt_reduce, red_red_of_le v p le]
theorem down_on (v : W.Place) (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    Arr.On (v.down k h A) (v.red k A) (v.red h A) :=
  ⟨down_src v k h A, tgt_down v p le A⟩

theorem reduce_comm (v w : W.Place) (hp : 0 ≤ h) (A : W.C.Ob) :
    Arr.comp (v.reduce h (w.red k A)) (w.reduce k A) =
      Arr.comp (w.reduce k (v.red h A)) (v.reduce h A) := by
  have heq : v.redArr h (w.reduce k A) = w.reduce k (v.red h A) := by
    unfold Coh.Place.redArr Coh.Place.reduce Coh.Place.red
    have hcom : (v.tape h).id * w.tapeProj k = w.tapeProj k * (v.tape h).id :=
      commute_of_apart (f := (v.tape h).id) (g := w.tapeProj k)
        (by rw [Ob.src_id, src_tapeProj]; exact central_tape v hp 1)
        (by rw [Ob.tgt_id, tgt_tapeProj]; exact central_tape v hp (w.tape k))
    rw [← mul_assoc, hcom, mul_assoc, ← id_mul (v.tape h) A]
  rw [← heq]
  exact (redArr_reduce v h (reduce_on w k A)).symm

theorem down_reduce (v : W.Place) (p : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    Arr.comp (v.down k h A) (v.reduce k A) = v.reduce h A := by
  have hkill : v.Killed k (v.red h A) := killed_of_le v (killed_red v p A) le
  change Arr.comp (v.reduce h (v.red k A)) (v.reduce k A) = v.reduce h A
  rw [reduce_comm v v p A, killed_reduce_eq v hkill, Arr.id_comp (tgt_reduce v h A)]

theorem down_redArr (v : W.Place) (p : 0 ≤ h) (le : h ≤ k) (hf : Arr.On f A B) :
    Arr.comp (v.down k h B) (v.redArr k f) = Arr.comp (v.redArr h f) (v.down k h A) := by
  unfold Coh.Place.down
  rw [← redArr_reduce v h (redArr_on v hf), redArr_redArr_of_le v p le]

theorem shiftArr_comp (v : W.Place) (t : ℝ) {g f : W.C.Arr} (mid : f.tgt = g.src) :
    v.shiftArr t (Arr.comp g f) = Arr.comp (v.shiftArr t g) (v.shiftArr t f) :=
  id_mul_comp (v.line t) mid

theorem epi_shiftArr (v : W.Place) (t : ℝ) {f : W.C.Arr} (e : f.Epi) :
    (v.shiftArr t f).Epi := epi_id_mul e (v.line t)

private theorem up_ker (v : W.Place) (hp : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    (v.shiftArr (h - k) (v.reduce h A)).ker ≤
      (Arr.comp (v.reduce k A) (v.incoming (k - h) A)).ker := by
  have hsub_nn : 0 ≤ k - h := sub_nonneg.mpr le
  have hsum : (k - h) + h = k := sub_add_cancel k h
  have hneg : -(k - h) = h - k := neg_sub k h
  have hker_eq : (v.shiftArr (h - k) (v.reduce h A)).ker =
      (v.shiftArr (h - k) (v.incoming h A)).im :=
    (exact_id_mul_of_epi (exact_reduce v h A) (epi_reduce v h A) (v.line (h - k))).eq.symm
  rw [hker_eq]
  have hsrc : (v.shiftArr (h - k) (v.incoming h A)).im ≤
      (Arr.comp (v.reduce k A) (v.incoming (k - h) A)).src.full := by
    have hs : (Arr.comp (v.reduce k A) (v.incoming (k - h) A)).src = v.line (-(k - h)) * A := by
      rw [Arr.src_comp, Coh.Place.incoming, src_mul, (incl_on W _ 1).src, Ob.src_id]
    have ht : (v.shiftArr (h - k) (v.incoming h A)).tgt = v.line (-(k - h)) * A := by
      rw [Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, Coh.Place.incoming, tgt_mul,
          (incl_on W _ 1).tgt, Ob.tgt_id, one_mul, ← hneg]
    rw [hs, ← ht]
    exact (v.shiftArr (h - k) (v.incoming h A)).im_le_full
  have hmap : (v.incoming (k - h) A).map (v.shiftArr (h - k) (v.incoming h A)).im = v.power k A := by
    rw [← Arr.im_comp, ← hneg, ← incoming_add v hsub_nn hp A, hsum]; rfl
  refine (arr_map_le_iff_le_comap (Arr.comp (v.reduce k A) (v.incoming (k - h) A)) hsrc).mp ?_
  rw [Arr.map_comp, hmap, show v.power k A = (v.reduce k A).ker from (exact_reduce v k A).eq, Arr.map_ker]

theorem up_rule (v : W.Place) (hp : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    Arr.On (v.up h k A) (v.shift (h - k) (v.red h A)) (v.red k A) ∧
      Arr.comp (v.up h k A) (v.shiftArr (h - k) (v.reduce h A)) =
        Arr.comp (v.reduce k A) (v.incoming (k - h) A) := by
  have hs : (Arr.comp (v.reduce k A) (v.incoming (k - h) A)).src =
      (v.shiftArr (h - k) (v.reduce h A)).src := by
    rw [Arr.src_comp, Coh.Place.incoming, src_mul, (incl_on W _ 1).src, Ob.src_id,
        Coh.Place.shiftArr, src_mul, Ob.src_id, src_reduce]; congr 2; ring
  obtain ⟨r, hr_on, hr_sq, _⟩ := outOf_exists (epi_shiftArr v (h - k) (epi_reduce v h A)) hs (up_ker v hp le A)
  have ht1 : (v.shiftArr (h - k) (v.reduce h A)).tgt = v.shift (h - k) (v.red h A) := by
    rw [Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, tgt_reduce]; rfl
  have ht2 : (Arr.comp (v.reduce k A) (v.incoming (k - h) A)).tgt = v.red k A := by
    rw [Arr.tgt_comp, tgt_reduce]
  unfold Coh.Place.up
  refine Classical.epsilon_spec (p := fun r =>
    Arr.On r (v.shift (h - k) (v.red h A)) (v.red k A) ∧
      Arr.comp r (v.shiftArr (h - k) (v.reduce h A)) =
        Arr.comp (v.reduce k A) (v.incoming (k - h) A))
    ⟨r, ⟨hr_on.src.trans ht1, hr_on.tgt.trans ht2⟩, hr_sq⟩

theorem up_down (v : W.Place) (hp : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    Arr.comp (v.up h k A) (v.shiftArr (h - k) (v.down k h A)) = v.incoming (k - h) (v.red k A) := by
  apply epi_cancel_right (epi_shiftArr v (h - k) (epi_reduce v k A))
    (by rw [Arr.src_comp, Coh.Place.shiftArr, src_mul, Ob.src_id, down_src, Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, tgt_reduce])
    (by rw [Coh.Place.incoming, src_mul, (incl_on W _ 1).src, Ob.src_id,
            Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, tgt_reduce]; change v.line (-(k - h)) * v.red k A = _; congr 2; ring)
  rw [Arr.comp_assoc,
      ← shiftArr_comp v (h - k) (by rw [tgt_reduce, down_src]),
      down_reduce v hp le A, (up_rule v hp le A).2,
      ← incoming_nat v (h := k - h) (reduce_on v k A), neg_sub k h]

theorem im_up (v : W.Place) (hp : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    (v.up h k A).im = v.power (k - h) (v.red k A) := by
  rw [Coh.Place.power, ← up_down v hp le A, Arr.im_comp,
      epi_im_full (epi_shiftArr v (h - k) (epi_down v k h A)),
      Arr.map_full (by rw [(up_rule v hp le A).1.src, Coh.Place.shiftArr, tgt_mul, Ob.tgt_id,
                           tgt_down v hp le A]; rfl)]

theorem exact_up_down (v : W.Place) (hp : 0 ≤ h) (le : h ≤ k) (A : W.C.Ob) :
    Exact (v.up h k A) (v.down k (k - h) A) :=
  ⟨by rw [(up_rule v hp le A).1.tgt, down_src],
   (im_up v hp le A).trans (ker_down v k (k - h) A).symm⟩

theorem mono_up (v : W.Place) (hp : 0 ≤ h) (le : h ≤ k) (ha : W.Bundle A) :
    (v.up h k A).Mono := by
  have ti : W.Tor (v.red h A) := tor_red v hp A
  have t : W.Tor (v.up h k A).src := by
    rw [(up_rule v hp le A).1.src, Coh.Place.shift, Coh.Tor, r_mul, ti, mul_zero]
  by_contra n
  have pos : 0 < W.charge (v.up h k A).ker :=
    charge_pos W (v.up h k A).ker_le_full (tor_cut t (v.up h k A).ker_le_full) n
  have e := d_epi_eq W (down_on v (sub_nonneg.mpr le) (sub_le_self k hp) A) (epi_down v k (k - h) A)
  rw [← (exact_up_down v hp le A).eq, d_red v (hp.trans le) ha, d_red v (sub_nonneg.mpr le) ha] at e
  have f := charge_arr_add_ker W.charge (v.up h k A)
  rw [(up_rule v hp le A).1.src] at f
  have hds : W.d (v.shift (h - k) (v.red h A)) = W.d (v.red h A) := by
    rw [Coh.Place.shift, W.d_mul (line_bundle v (h - k)) (v.red h A),
        line_r v (h - k), ti, one_mul, mul_zero, add_zero]
  rw [show W.charge.arr (v.up h k A) = W.charge (v.up h k A).im from rfl,
      show W.charge.obj (v.shift (h - k) (v.red h A)) = W.d (v.shift (h - k) (v.red h A)) from rfl,
      hds, d_red v hp ha] at f
  have hwg : v.weight * k * W.r A = v.weight * (k - h) * W.r A + v.weight * h * W.r A := by ring
  linarith

theorem up_redArr (v : W.Place) (hp : 0 ≤ h) (le : h ≤ k) (hf : Arr.On f A B) :
    Arr.comp (v.up h k B) (v.shiftArr (h - k) (v.redArr h f)) =
      Arr.comp (v.redArr k f) (v.up h k A) := by
  apply epi_cancel_right (epi_shiftArr v (h - k) (epi_reduce v h A))
    (by rw [Arr.src_comp, Coh.Place.shiftArr, src_mul, Ob.src_id, src_redArr, hf.src,
            Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, tgt_reduce])
    (by rw [Arr.src_comp, (up_rule v hp le A).1.src,
            Coh.Place.shiftArr, tgt_mul, Ob.tgt_id, tgt_reduce]; rfl)
  have h1 : Arr.comp (Arr.comp (v.up h k B) (v.shiftArr (h - k) (v.redArr h f))) (v.shiftArr (h - k) (v.reduce h A)) =
      Arr.comp (v.redArr k f) (Arr.comp (v.reduce k A) (v.incoming (k - h) A)) := by
    rw [Arr.comp_assoc,
        ← shiftArr_comp v (h - k) (by rw [tgt_reduce, src_redArr, hf.src]),
        redArr_reduce v h hf, shiftArr_comp v (h - k) (by rw [hf.tgt, src_reduce]),
        ← Arr.comp_assoc,
        (up_rule v hp le B).2,
        Arr.comp_assoc,
        ← neg_sub k h, incoming_nat v (h := k - h) hf,
        ← Arr.comp_assoc,
        ← redArr_reduce v k hf,
        Arr.comp_assoc]
  rw [h1, ← (up_rule v hp le A).2, ← Arr.comp_assoc]

/-! ### Place.Dom and specialization properties -/

theorem dom_inf {v : W.Place} {X Y : W.G.Cut} (a : v.Dom A X) (b : v.Dom A Y) :
    v.Dom A (X ⊓ Y) :=
  ⟨⟨a.bundle, inf_le_left.trans a.le⟩, by
    by_cases e : v.Extended
    · exact Or.inl e
    · exact Or.inr (reg_inf (a.ok.resolve_left e) (b.ok.resolve_left e))⟩

theorem dom_sup {v : W.Place} {X Y : W.G.Cut} (a : v.Dom A X) (b : v.Dom A Y) :
    v.Dom A (X ⊔ Y) :=
  ⟨⟨a.bundle, sup_le a.le b.le⟩, by
    by_cases e : v.Extended
    · exact Or.inl e
    · exact Or.inr (reg_sup (a.ok.resolve_left e) (b.ok.resolve_left e))⟩

theorem dom_map {v : W.Place} {X : W.G.Cut} (a : v.Dom A X) (hb : W.Bundle B)
    (hf : Arr.On f A B) : v.Dom B ((W.η.arr f).map X) :=
  ⟨⟨hb, (W.η.tgt_arr f ▸ congrArg W.η.ob hf.tgt) ▸ (W.η.arr f).map_le_full X⟩,
   a.ok.imp_right fun r => reg_map r hb hf⟩

theorem dom_comap {v : W.Place} {Y : W.G.Cut} (b : v.Dom B Y) (ha : W.Bundle A)
    (hf : Arr.On f A B) : v.Dom A ((W.η.arr f).comap Y) :=
  ⟨⟨ha, (W.η.src_arr f ▸ congrArg W.η.ob hf.src) ▸ (W.η.arr f).comap_le_full Y⟩,
   b.ok.imp_right fun r => reg_comap r ha hf⟩

theorem reg_spec_eq_reduce {X : W.G.Cut} (r : W.Reg A X) (v : W.Place) (hp : 0 ≤ h) :
    v.spec h A X = (v.reduce h A).map (W.sat A X) := by
  rw [v.spec_reg hp r, map_reduce v h (reg_sat_le r)]
  rfl

private theorem bundle_sub {W : Coh} {A : W.C.Ob} (ha : W.Bundle A) {U : W.C.Cut} :
    W.Bundle (A.sub U) := by
  rw [W.bundle_iff]
  intro V hv he
  have hV : (A.incl U).map V ≤ A.full := by
    have hm := (A.incl U).map_le_full V
    rwa [Ob.tgt_incl] at hm
  have hcut : W.η.cut ((A.incl U).map V) = ⊥ := by
    rw [cut_mapT W.η ((Ob.src_incl A U).symm ▸ hv), he, Arr.map_bot]
  have hbot : (A.incl U).map V = ⊥ := (W.bundle_iff A).mp ha hV hcut
  exact le_bot_iff.mp (((arr_map_le_iff_le_comap (A.incl U) ((Ob.src_incl A U).symm ▸ hv)).mp le_rfl).trans_eq
    (by rw [hbot, arr_comap_bot, A.mono_incl U]))

theorem dom_spec_le {v : W.Place} {X : W.G.Cut} (a : v.Dom A X) (hp : 0 ≤ h) :
    v.spec h A X ≤ (v.red h A).full := by
  rcases a.ok with e | r
  · exact e.spec_le hp a.toHost
  · rw [reg_spec_eq_reduce r v hp, ← tgt_reduce v h A]
    exact (v.reduce h A).map_le_full _

theorem dom_charge_spec {v : W.Place} {X : W.G.Cut} (a : v.Dom A X) (hp : 0 ≤ h) :
    W.charge (v.spec h A X) = v.weight * h * len X := by
  rcases a.ok with e | r
  · exact e.charge_spec hp a.toHost
  · rw [reg_spec_eq_reduce r v hp]
    have hm : (v.redArr h (A.incl (W.sat A X))).Mono :=
      flat_id_mul_mono_tape v hp (reg_saturated r) a.bundle
    have him : (v.redArr h (A.incl (W.sat A X))).im = (v.reduce h A).map (W.sat A X) := by
      rw [im_redArr v h (Ob.tgt_incl A _), Ob.im_incl (reg_sat_le r)]
    rw [← him, d_im W (by rw [src_redArr, Ob.src_incl]) hm,
        d_red v hp (bundle_sub a.bundle), r_sub W (reg_sat_le r), reg_eta_sat r]

theorem dom_map_spec {v : W.Place} {X Y : W.G.Cut} (a : v.Dom A X) (hp : 0 ≤ h)
    (b : v.Dom B Y) (hf : Arr.On f A B) (hle : (W.η.arr f).map X ≤ Y) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.map_spec hp a.toHost b.toHost hf hle
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  rw [reg_spec_eq_reduce r v hp, reg_spec_eq_reduce s v hp, map_redArr_reduce v h hf]
  apply (v.reduce h B).map_mono
  exact (reg_le_sat_iff s (hf.tgt ▸ f.map_le_full _)).mpr
    ((reg_eta_map_sat r hf.src).trans_le hle)

theorem dom_mono {v : W.Place} {X Y : W.G.Cut} (a : v.Dom A X) (hp : 0 ≤ h)
    (b : v.Dom A Y) (hle : X ≤ Y) : v.spec h A X ≤ v.spec h A Y := by
  have hi : (W.η.arr A.id).map X ≤ Y := by
    rw [arr_idT W.η, Ob.map_id, inf_eq_left.mpr a.le]; exact hle
  have j := dom_map_spec a hp b (id_on A) hi
  rwa [redArr_id, Ob.map_id, inf_eq_left.mpr (dom_spec_le a hp)] at j

theorem dom_down_spec {v : W.Place} {X : W.G.Cut} (a : v.Dom A X) (hp : 0 ≤ k) (le : k ≤ h) :
    (v.down h k A).map (v.spec h A X) = v.spec k A X := by
  rcases a.ok with e | r
  · exact e.down_spec hp le a.toHost
  · rw [reg_spec_eq_reduce r v (hp.trans le), reg_spec_eq_reduce r v hp,
        ← Arr.map_comp, down_reduce v hp le A]

theorem dom_spec_inf_le {v : W.Place} {X Y : W.G.Cut} (a : v.Dom A X) (hp : 0 ≤ h)
    (b : v.Dom A Y) : v.spec h A (X ⊓ Y) ≤ v.spec h A X ⊓ v.spec h A Y :=
  le_inf (dom_mono (dom_inf a b) hp a inf_le_left) (dom_mono (dom_inf a b) hp b inf_le_right)

theorem dom_le_spec_sup {v : W.Place} {X Y : W.G.Cut} (a : v.Dom A X) (hp : 0 ≤ h)
    (b : v.Dom A Y) : v.spec h A X ⊔ v.spec h A Y ≤ v.spec h A (X ⊔ Y) :=
  sup_le (dom_mono a hp (dom_sup a b) le_sup_left) (dom_mono b hp (dom_sup a b) le_sup_right)

theorem dom_map_spec_le {v : W.Place} {X : W.G.Cut} (a : v.Dom A X) (hp : 0 ≤ h)
    (hb : W.Bundle B) (hf : Arr.On f A B) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B ((W.η.arr f).map X) :=
  dom_map_spec a hp (dom_map a hb hf) hf le_rfl

theorem dom_spec_comap_le {v : W.Place} {Y : W.G.Cut} (b : v.Dom B Y) (hp : 0 ≤ h)
    (ha : W.Bundle A) (hf : Arr.On f A B) :
    v.spec h A ((W.η.arr f).comap Y) ≤ (v.redArr h f).comap (v.spec h B Y) := by
  have c := dom_comap b ha hf
  exact (arr_map_le_iff_le_comap (v.redArr h f)
    ((src_redArr v h f).symm ▸ (hf.src.symm ▸ dom_spec_le c hp))).mp
    (dom_map_spec c hp b hf (by rw [Arr.map_comap]; exact inf_le_right))

theorem place_spec_full (v : W.Place) (hp : 0 ≤ h) (ha : W.Bundle A) :
    v.spec h A (W.η.ob A).full = (v.red h A).full := by
  rw [v.spec_reg hp (bundle_reg_full ha), sat_full, Coh.Place.red, full_mul]
  rfl

theorem place_spec_bot (v : W.Place) (hp : 0 ≤ h) (ha : W.Bundle A) :
    v.spec h A ⊥ = ⊥ := by
  rw [v.spec_reg hp (bundle_reg_bot ha), bundle_sat_bot ha, mul_bot_cut]

end PlaceSubdiv

end Conjectures.Bsd.ClosureStFinishService.LocalAux
