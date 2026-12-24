import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13

-- The RADCOM interfaces are those of the approved export of openai/math
-- (25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC10C13
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 Conjectures.Bsd.RadcomMegaC11C13.C11

namespace RankedRectangles

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} {U V W : C.Cut} {X Y : C.Ob}

/-- Pull back a subobject and restrict to a second subobject, in either order. -/
theorem map_pull (f : C.Arr) (h : V ≤ f.src.full) (U : C.Cut) :
    f.map (V ⊓ f.comap U) = f.map V ⊓ U := by
  apply Cut.sg_injective
  ext x
  constructor
  · rintro ⟨y, ⟨hy, _, hU⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hU⟩
  · rintro ⟨⟨y, hy, rfl⟩, hU⟩
    exact ⟨y, ⟨hy, h hy, hU⟩, rfl⟩

theorem pull_le (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ h => h.1

theorem map_tgt (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := by
  rintro _ ⟨y, _, rfl⟩
  exact C.tgt_rule f.good y

theorem id_map (h : V ≤ Y.full) : Y.id.map V = V := by
  apply Cut.sg_injective
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change C.pr Y y ∈ V.sg
    rw [C.pr_self Y (h hy)]
    exact hy
  · intro hx
    exact ⟨x, hx, C.pr_self Y (h hx)⟩

variable [C.Length]

/-- Rank-nullity on a relative preimage. The kernel contribution is unchanged. -/
theorem pull_len (f : C.Arr) (h : V ≤ f.src.full) (U : C.Cut) :
    len (V ⊓ f.comap U) = len V - len (f.map V) + len (f.map V ⊓ U) := by
  have hk : f.ker ≤ f.comap U := by
    intro x hx
    exact ⟨hx.1, (bot_le : (⊥ : C.Cut) ≤ U) hx.2⟩
  have hr := f.len_map_add (inf_le_left.trans h : V ⊓ f.comap U ≤ _)
  rw [map_pull f h U, inf_assoc, inf_eq_right.mpr hk] at hr
  linarith only [hr, f.len_map_add h]

variable [C.Tensor] [C.Rectangle]

omit [C.Length] in
theorem mono (h : U ≤ V) (W : C.Cut) : U * W ≤ V * W :=
  sup_eq_right.mp ((Rectangle.sup_mul U V W).symm.trans (by rw [sup_eq_right.mpr h]))

omit [C.Length] in
theorem mono' (W : C.Cut) (h : U ≤ V) : W * U ≤ W * V :=
  sup_eq_right.mp ((Rectangle.mul_sup W U V).symm.trans (by rw [sup_eq_right.mpr h]))

variable [C.Ranked] [C.ProductLength]

/-- The modular law for rank recovers meet preservation from join preservation. -/
theorem meet (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    (U ⊓ V) * W = U * W ⊓ V * W := by
  have le := le_inf (mono (inf_le_left : U ⊓ V ≤ U) W) (mono inf_le_right W)
  refine le.eq_or_lt.resolve_right fun h => ?_
  have e := len_val (U * W) (V * W)
  have hl := Ranked.strict h
  rw [← Rectangle.sup_mul, ProductLength.len_mul (sup_le hu hv) hw,
    ProductLength.len_mul hu hw, ProductLength.len_mul hv hw] at e
  rw [ProductLength.len_mul (inf_le_left.trans hu) hw] at hl
  linarith only [e, hl, congrArg (· * len W) (len_val U V)]

theorem pull {f : C.Arr} (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    f.comap U * V = f.src.full * V ⊓ (f * Y.id).comap (U * V) := by
  have hsrc : f.src.full * V ≤ (f * Y.id).src.full := by
    rw [Tensor.src_mul, Rectangle.full_mul]
    exact mono' _ hv
  have le : f.comap U * V ≤ f.src.full * V := mono (pull_le f _) _
  have hm : f.map (f.comap U) ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hm' : (f * Y.id).map (f.comap U * V) ≤ U * V := by
    rw [Rectangle.map_mul (pull_le f U) hv, id_map hv]
    exact mono hm _
  have lc : f.comap U * V ≤ (f * Y.id).comap (U * V) :=
    fun x hx => ⟨hsrc (le hx), hm' ⟨x, hx, rfl⟩⟩
  refine (le_inf le lc).eq_or_lt.resolve_right fun h => ?_
  have hl := Ranked.strict h
  have e := pull_len f (le_refl _) U
  rw [inf_eq_right.mpr (pull_le f U)] at e
  rw [pull_len _ hsrc, Rectangle.map_mul (le_refl _) hv, id_map hv,
    ← meet (map_tgt f _) hu hv, ProductLength.len_mul (pull_le f U) hv,
    ProductLength.len_mul (le_refl _) hv, ProductLength.len_mul (map_tgt f _) hv,
    ProductLength.len_mul (inf_le_right.trans hu) hv, e] at hl
  linarith only [hl]

/-- No separate purity hypotheses are required for objects with quotients. -/
theorem pureRects [C.Coker] : C.PureRects where
  inf_mul := meet
  comap_mul := pull
  exchange := by
    intro X Y U V hu hv
    let f := Coker.proj X U hu
    have ks : f.src = X := Coker.proj_src X U hu
    have ke : f.comap ⊥ = U := Coker.proj_ker X U hu
    have ker := pull (f := f) (bot_le : (⊥ : C.Cut) ≤ _) hv
    have top := pull (f := f) (bot_le : (⊥ : C.Cut) ≤ _) (le_refl Y.full)
    rw [ke, ks, Rectangle.bot_mul] at ker top
    rw [top, ker, inf_right_comm, inf_eq_right.mpr (mono' _ hv)]

end RankedRectangles

/-- Restriction to a finer filter preserves all uniform witnesses. -/
private theorem along {C : Conjectures.Bsd.SeedC03.Sheet}
    [C.Tensor] [C.Length] [C.Rectangle] [C.Complete] [C.Linear KB]
    {β : Beta} {l l' : Filter ℕ} {A : ℕ → StageA C}
    (h : StageA.ValidSeq β l A) (hl : l' ≤ l) : StageA.ValidSeq β l' A := by
  obtain ⟨K, γ, ε, hK, hγ, hε, hA⟩ := h.valid
  exact ⟨h.large.mono_left hl, K, γ, ε, hK, hγ, hε.mono_left hl, hA⟩

theorem Conjectures.Bsd.ClosureMegaC11Stage : (∀ [Conjectures.Bsd.RadcomMegaC11C13.C11.Installer] [Conjectures.Bsd.RadcomMegaC11C13.C11.GuardService.{1}] [Conjectures.Bsd.RadcomMegaC11C13.C11.AtoB] [Conjectures.Bsd.RadcomMegaC11C13.C11.BToC] [Conjectures.Bsd.RadcomMegaC11C13.C11.GradeStepTheorem] [Conjectures.Bsd.RadcomMegaC11C13.C11.OpStepTheorem] [Conjectures.Bsd.RadcomMegaC11C13.C11.CToE] [Conjectures.Bsd.RadcomMegaC11C13.C11.PaletteProvider] [Conjectures.Bsd.RadcomMegaC11C13.C11.FerryBridge], Conjectures.Bsd.RadcomMegaC11C13.C11.Stage) := by
  intro _ _ _ _ _ _ _ _ _
  constructor
  intro _ G hG W V D _ _ _ _ _ _ Φ _ pad Uj _ J δ _ _ ι U _ L _ _ R T a β ha hb A hA hg
  have : D.G.PureRects := RankedRectangles.pureRects
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have : FreeUl u := ⟨id, tendsto_id.mono_left hu⟩
  -- Work on a single free filter, for both sampling and flattening.
  have gv := GuardService.worldGuard_valid R β
  obtain ⟨S, s, P, hS, hs, strict, guards, hP⟩ :=
    AtoB.produce hu gv (along hA hu) hg
  have : Nonempty S := hS.to_subtype
  obtain ⟨free, E, eHere, eK, eC, tower, M, N, ν, reps, R', ms, ml, ns, nl, flat⟩ :=
    Installer.install R u
  have : E.G.PureRects := RankedRectangles.pureRects
  obtain ⟨w, hw, r, final, padded⟩ :=
    BToC.exists_step hG pad hu (reps := reps) flat hs strict guards
  obtain ⟨lin, linear⟩ := ml.upLinear
  obtain ⟨label, grade⟩ := GradeStepTheorem.exists_label (F := M.lim.g) hu hs hw
  obtain ⟨asgn, p, Q, op⟩ := OpStepTheorem.exists_op (F := M.lim.g) hu hs hw hP grade
  have : NeZero (4 * a) := ⟨by omega⟩
  obtain ⟨e, he⟩ := CToE.exists_frames (F := M.lim.g) hu hs hw grade op ha hb (Fintype.card_fin _)
  obtain ⟨box, palette, law, valid, neutral⟩ :=
    PaletteProvider.palette hw.1 final padded (Fin (4*a))
  obtain ⟨c, hc⟩ := FerryBridge.realize (T := T) op.rich he law valid neutral
  exact ⟨_, _, free, E, eHere, eK, N, ns, nl, R', c, hc⟩
