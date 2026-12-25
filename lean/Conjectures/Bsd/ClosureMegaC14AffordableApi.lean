import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureC08OptimizerTheory.M12_Wave

/-!
# Affordable dual cuts

The convention for cost and the target rules are those of RADCOM C14,
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
in particular C14/Back/Generic.lean and C14/Folding/Affordable.lean.

We work on the original sheet. The annihilator K of a dual cut is
affordable precisely when K maximizes the score among its regular
extensions. This also gives a proof of arbitrary joins by a decreasing
net of finite intersections on the original sheet.
-/

noncomputable section

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.MegaC14C15.Sheet
open Conjectures.Bsd.MegaC14C15.Coh
open Filter Topology

namespace Conjectures.Bsd.C14AffordableProof

section Mirror

variable {C : Sheet} [BackAPI]

theorem orthoAnti (D : C.Ob) : Antitone (obOrth D) :=
  (BackAPI.laws C).orth_anti D

theorem perpAnti (D : C.Ob) : Antitone (obPerp D) :=
  (BackAPI.laws C).perp_anti D

theorem perpBound (D : C.Ob) (K : C.Cut) :
    obPerp D K ≤ (obBack D).full :=
  (BackAPI.laws C).perp_le D K

theorem perpOrtho {D : C.Ob} {X : (Back C).Cut} (h : X ≤ (obBack D).full) :
    obPerp D (obOrth D X) = X :=
  ((BackAPI.laws C).perp_orth D X).trans (inf_eq_left.mpr h)

theorem orthoPerp {D : C.Ob} {K : C.Cut} (h : K ≤ D.full) :
    obOrth D (obPerp D K) = K :=
  ((BackAPI.laws C).orth_perp D K).trans (inf_eq_left.mpr h)

theorem orthoBot (D : C.Ob) : obOrth D ⊥ = D.full := by
  apply le_antisymm ((BackAPI.laws C).orth_le D ⊥)
  exact (orthoPerp (D := D) le_rfl).symm.le.trans (orthoAnti D bot_le)

theorem orthoFull (D : C.Ob) : obOrth D (obBack D).full = ⊥ := by
  apply le_bot_iff.mp
  exact (orthoAnti D (perpBound D ⊥)).trans (orthoPerp (D := D) bot_le).le

theorem lengthPerp [C.Length] {D : C.Ob} {K : C.Cut} (h : K ≤ D.full) :
    len (obPerp D K) = D.rk - len K :=
  (BackAPI.laws C).len_perp h

theorem lengthOrtho [C.Length] {D : C.Ob} {X : (Back C).Cut}
    (h : X ≤ (obBack D).full) :
    len X = D.rk - len (obOrth D X) := by
  have e := lengthPerp (D := D)
    (K := obOrth D X) ((BackAPI.laws C).orth_le D X)
  rwa [perpOrtho h] at e

theorem orthoSup {D : C.Ob} {X Y : (Back C).Cut}
    (hx : X ≤ (obBack D).full) (hy : Y ≤ (obBack D).full) :
    obOrth D (X ⊔ Y) = obOrth D X ⊓ obOrth D Y := by
  refine le_antisymm (le_inf (orthoAnti D le_sup_left) (orthoAnti D le_sup_right)) ?_
  have e : obOrth D X ⊓ obOrth D Y ≤ D.full :=
    inf_le_left.trans ((BackAPI.laws C).orth_le D X)
  refine (orthoPerp e).symm.le.trans (orthoAnti D (sup_le ?_ ?_))
  · exact (perpOrtho hx).symm.le.trans (perpAnti D inf_le_left)
  · exact (perpOrtho hy).symm.le.trans (perpAnti D inf_le_right)

theorem backOn {p : C.Arr} {A B : C.Ob} (h : Arr.On p B A) :
    Arr.On (arrBack p) (obBack A) (obBack B) := by
  rw [← h.src, ← h.tgt]
  exact (BackAPI.laws C).arr_on p

omit [BackAPI] in
theorem backFront (f : (Back C).Arr) : arrBack (arrFront f) = f :=
  (backKit C).arr.apply_symm_apply f

theorem frontOn {f : (Back C).Arr} {A B : C.Ob}
    (h : Arr.On f (obBack A) (obBack B)) : Arr.On (arrFront f) B A := by
  have e : Arr.On (arrBack (arrFront f))
      (obBack (arrFront f).tgt) (obBack (arrFront f).src) :=
    (BackAPI.laws C).arr_on _
  rw [backFront] at e
  exact ⟨(backKit C).ob.injective (e.tgt.symm.trans h.tgt),
    (backKit C).ob.injective (e.src.symm.trans h.src)⟩

theorem perpPull {p : C.Arr} {A B : C.Ob} {K : C.Cut}
    (h : Arr.On p B A) (hk : K ≤ A.full) :
    obPerp B (p.comap K) = (arrBack p).map (obPerp A K) := by
  rw [← h.src, ← h.tgt]
  exact (BackAPI.laws C).perp_comap p (h.tgt.symm ▸ hk)

end Mirror

section Bounds

variable {W : Coh} {A B : W.C.Ob} {K L : W.G.Cut} {t u : ℝ}

/-- No regular extension increases degree minus t times length. -/
def StableFrom (W : Coh) (A : W.C.Ob) (t : ℝ) (K : W.G.Cut) : Prop :=
  ∀ ⦃L : W.G.Cut⦄, W.Reg A L → K ≤ L →
    W.deg A L - W.deg A K ≤ t * (len L - len K)

theorem restrictScore (x : W.Reg A K) (sx : StableFrom W A t K) (y : W.Reg A L) :
    W.deg A L - W.deg A (K ⊓ L) ≤ t * (len L - len (K ⊓ L)) := by
  have v := sx (x.sup y) le_sup_left
  have l : len (K ⊔ L) - len K = len L - len (K ⊓ L) := by
    rw [sup_comm, ← gap_eq_sup, gap_eq, inf_comm]
  rw [l] at v
  linarith only [v, W.supermod x y]

theorem stableInf (x : W.Reg A K) (sx : StableFrom W A t K)
    (y : W.Reg A L) (sy : StableFrom W A t L) :
    StableFrom W A t (K ⊓ L) := by
  intro P p le
  have a := restrictScore x sx p
  have b := restrictScore y sy (x.inf p)
  rw [← inf_assoc, inf_comm L K, inf_eq_left.mpr le] at b
  linarith only [a, b]

theorem stablePull (x : W.Reg A K) (sx : StableFrom W A t K)
    {p : W.C.Arr} (hp : Arr.On p B A) :
    StableFrom W B t ((W.η.arr p).comap K) := by
  intro L y le
  have j := W.map_supermod hp y x
  rw [inf_eq_right.mpr le] at j
  have v := sx (x.sup (y.map x.bundle hp)) le_sup_left
  have hL : L ≤ (W.η.arr p).src.full := by
    rw [(W.η.arr_on hp).src]
    exact y.le
  have gap := (W.η.arr p).gap_map hL K
  rw [gap_eq_sup, sup_comm, gap_eq, inf_eq_right.mpr le] at gap
  rw [gap] at v
  linarith only [j, v]

/-- The bound on all extensions is exactly an upper bound on the slopes
of the saturated quotient. -/
theorem slopeBound [W.Metric] [W.Strict] (x : W.Reg A K) :
    StableFrom W A t K ↔ (W.slope (W.post A K)).Upper t := by
  rw [x.bundle_post.upper_iff]
  constructor
  · intro s L y
    have le : K ≤ ((W.η.ob A).proj K).comap L :=
      (Ob.ker_proj x.le).symm.le.trans (Arr.ker_le_comap _ _)
    have e := s (x.reg_proj_comap y) le
    have hL : L ≤ ((W.η.ob A).quot K).full := by
      rw [← x.eta_post]
      exact y.le
    rw [x.deg_proj_comap y, Arr.len_comap, Ob.ker_proj x.le,
      ((W.η.ob A).epi_proj K).im, Ob.tgt_proj, inf_eq_right.mpr hL] at e
    linarith only [e]
  · intro h L y le
    have e := h (x.reg_proj_map y)
    rw [x.deg_proj_map y le, Ob.len_map_proj _ _ x.le _ y.le,
      gap_eq, inf_eq_right.mpr le] at e
    exact e

end Bounds

section Rules

variable {W : Coh} {A B : W.C.Ob} {X Y : (Back W.G).Cut} {t u : ℝ}
variable [BackAPI]

theorem regularPerp {K : W.G.Cut} (x : W.Reg A K) :
    Regular W A (obPerp (W.η.ob A) K) := by
  refine ⟨⟨x.bundle, perpBound _ _⟩, ?_⟩
  rwa [orthoPerp x.le]

theorem regularBot (a : W.Bundle A) : Regular W A ⊥ := by
  refine ⟨⟨a, bot_le⟩, ?_⟩
  rw [orthoBot]
  exact a.reg_full

theorem regularFull (a : W.Bundle A) : Regular W A (H W A).full := by
  refine ⟨⟨a, le_rfl⟩, ?_⟩
  rw [H, orthoFull]
  exact a.reg_bot

theorem criterion (x : Regular W A X) :
    Affordable W A t X ↔ StableFrom W A t (obOrth (W.η.ob A) X) := by
  have hx : X ≤ (obBack (W.η.ob A)).full := x.le
  constructor
  · intro h L y le
    have v := h.diff (regularPerp y) ((perpAnti _ le).trans (perpOrtho hx).le)
    rw [cost, cost, orthoPerp y.le, lengthOrtho hx, lengthPerp y.le,
      sub_sub_sub_cancel_left, sub_sub_sub_cancel_left] at v
    exact v
  · intro h
    refine ⟨x, ?_⟩
    intro Y y le
    have hy : Y ≤ (obBack (W.η.ob A)).full := y.le
    rw [cost, cost, lengthOrtho hx, lengthOrtho hy,
      sub_sub_sub_cancel_left, sub_sub_sub_cancel_left]
    exact h y.reg (orthoAnti _ le)

theorem costBound (x : Affordable W A t X) : cost W A X ≤ t * len X := by
  have e := x.diff (regularBot x.bundle) bot_le
  have b : cost W A ⊥ = 0 := by rw [cost, orthoBot, W.deg_full, sub_self]
  rwa [b, Cut.len_bot, sub_zero, sub_zero] at e

theorem affordableBot (a : W.Bundle A) (t : ℝ) : Affordable W A t ⊥ := by
  refine ⟨regularBot a, ?_⟩
  intro Y _ le
  rw [le_bot_iff.mp le, sub_self, sub_self, mul_zero]

theorem affordableSemi (a : W.Semi A t) : Affordable W A t (H W A).full := by
  apply (criterion (regularFull a.bundle)).mpr
  rw [H, orthoFull]
  intro L y _
  rw [a.bundle.deg_bot, Cut.len_bot, sub_zero, sub_zero]
  exact a.le y

omit [BackAPI] in
theorem affordableFree (x : Free W A X) : Affordable W A 0 X := by
  refine ⟨x.toRegular, ?_⟩
  intro Y y _
  have h := x.neutral.semi.le y.reg
  rw [zero_mul] at h
  rw [x.zero_cost, zero_mul, cost, x.neutral.eq]
  linarith only [h]

theorem affordableSup (x : Affordable W A t X) (y : Affordable W A t Y) :
    Affordable W A t (X ⊔ Y) := by
  have e := orthoSup (D := W.η.ob A) x.le y.le
  have r : Regular W A (X ⊔ Y) := by
    refine ⟨⟨x.bundle, sup_le x.le y.le⟩, ?_⟩
    rw [e]
    exact x.reg.inf y.reg
  rw [criterion r, e]
  exact stableInf x.reg ((criterion x.toRegular).mp x)
    y.reg ((criterion y.toRegular).mp y)

theorem affordableMap (x : Affordable W A t X) (b : W.Bundle B)
    {f : (Back W.C).Arr} (hf : Arr.On f (obBack A) (obBack B)) :
    Affordable W B t ((Harr W f).map X) := by
  have p := frontOn hf
  have e := perpPull (W.η.arr_on p) x.reg.le
  rw [perpOrtho (D := W.η.ob A) x.le] at e
  rw [Harr, ← e]
  have z := x.reg.comap b p
  rw [criterion (regularPerp z), orthoPerp z.le]
  exact stablePull x.reg ((criterion x.toRegular).mp x) p

theorem affordableSlope [W.Strict] [W.Metric] (x : Regular W A X) :
    Affordable W A t X ↔ (W.slope (bpre W A X)).Upper t :=
  (criterion x).trans (slopeBound x.reg)

/-- A map out of a bundle with bounded slopes induces an affordable image
on the dual sheet. -/
theorem affordableImage [W.Metric] (a : W.Bundle A) (b : W.Bundle B)
    (s : (W.slope A).Upper t) {p : W.C.Arr} (hp : Arr.On p B A) :
    Affordable W B t (arrBack (W.η.arr p)).im := by
  have u : Affordable W A t (H W A).full := by
    rw [criterion (regularFull a), H, orthoFull]
    intro L y _
    rw [a.deg_bot, Cut.len_bot, sub_zero, sub_zero]
    exact a.upper_iff.mp s y
  have v := affordableMap u b (backOn hp)
  have e : arrFront (arrBack p) = p := (backKit W.C).arr.symm_apply_apply p
  rw [Harr, e, H, Arr.map_full (backOn (W.η.arr_on hp)).src] at v
  exact v

theorem projImage [W.Strict] (x : Regular W A X) :
    (arrBack (W.η.arr (W.proj A (obOrth (W.η.ob A) X)))).im = X := by
  rw [x.reg.eta_proj]
  have eq : arrBack ((W.η.ob A).proj (obOrth (W.η.ob A) X)) =
      (obBack (W.η.ob A)).incl (obPerp (W.η.ob A) (obOrth (W.η.ob A) X)) :=
    (BackAPI.laws W.G).arr_proj _ _
  rw [eq, perpOrtho (D := W.η.ob A) x.le, Ob.im_incl (X := obBack (W.η.ob A)) x.le]

theorem affordableMul [W.Metric] [W.Strict] [W.TensorCompat]
    (x : Affordable W A t X) (y : Affordable W B u Y) :
    Affordable W (A * B) (t + u) (X * Y) := by
  have bx : W.Bundle (bpre W A X) := x.reg.bundle_post
  have by' : W.Bundle (bpre W B Y) := y.reg.bundle_post
  have h : (W.slope (bpre W A X * bpre W B Y)).Upper (t + u) := by
    rw [W.slope_mul bx by']
    exact ((affordableSlope x.toRegular).mp x).mul ((affordableSlope y.toRegular).mp y)
  have hx := W.proj_on A (obOrth (W.η.ob A) X)
  have hy := W.proj_on B (obOrth (W.η.ob B) Y)
  have e := affordableImage (bx.mul by') (x.bundle.mul y.bundle) h (hx.mul hy)
  have tensor (p q : W.G.Arr) : arrBack (p * q) = arrBack p * arrBack q :=
    (BackAPI.laws W.G).arr_mul _ _
  rw [W.η.arr_mulT, tensor, Arr.im_mul,
    projImage x.toRegular, projImage y.toRegular] at e
  exact e

end Rules

section Limits

variable {W : Coh} {A : W.C.Ob} {t : ℝ} [W.Metric]

/-- For each regular comparison cut L, intersect with it along the net.
The lower bound on the degree then passes through the closed hypograph. -/
theorem limitStable {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → W.G.Cut}
    {P : W.G.Cut} (a : W.Bundle A) (le : P ≤ (W.η.ob A).full)
    (hk : Tendsto K l (𝓝 P)) (r : ∀ i, W.Reg A (K i))
    (h : ∀ i, StableFrom W A t (K i)) :
    W.Reg A P ∧ StableFrom W A t P := by
  have step {L : W.G.Cut} (y : W.Reg A L) (e : P ≤ L) :
      W.Reg A P ∧ W.deg A L - W.deg A P ≤ t * (len L - len P) := by
    have hi := hk.inf_nhds (tendsto_const_nhds (x := L))
    rw [inf_eq_left.mpr e] at hi
    have hr := ((tendsto_len hi).const_sub (len L)).const_mul t
    have hc := hi.prodMk_nhds (hr.const_sub (W.deg A L))
    rw [sub_le_comm]
    apply (Coh.Metric.closed a).mem_of_tendsto hc
    apply Filter.Eventually.of_forall
    intro i
    refine ⟨(r i).inf y, ?_⟩
    exact sub_le_comm.mp (restrictScore (r i) (h i) y)
  exact ⟨(step a.reg_full le).1, fun _ y e => (step y e).2⟩

variable [BackAPI]

theorem affordableJoin (s : Set (Back W.G).Cut) (a : W.Bundle A)
    (h : ∀ X ∈ s, Affordable W A t X) : Affordable W A t (sSup s) := by
  classical
  let D := W.η.ob A
  let U (v : Finset s) : (Back W.G).Cut := v.sup Subtype.val
  let K (v : Finset s) := obOrth D (U v)
  have fin (v : Finset s) : Affordable W A t (U v) := by
    unfold U
    induction v using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact affordableBot a t
    | @insert i v _ ih =>
      rw [Finset.sup_insert]
      exact affordableSup (h i.val i.property) ih
  have bd : (obBack D).full ∈ upperBounds s := fun _ hx => (h _ hx).le
  have lub := Cut.isLUB_sSup_bdd (s := s) ⟨(obBack D).full, bd⟩
  have anti : Antitone K :=
    fun _ _ e => orthoAnti D (Finset.sup_mono e)
  have glb : IsGLB (Set.range K) (obOrth D (sSup s)) := by
    constructor
    · rintro _ ⟨v, rfl⟩
      exact orthoAnti D (Finset.sup_le fun i _ => lub.1 i.property)
    · intro L hl
      have e : L ≤ D.full := (hl (Set.mem_range_self ∅)).trans
        ((BackAPI.laws W.G).orth_le D (U ∅))
      refine (orthoPerp e).symm.le.trans (orthoAnti D (lub.2 ?_))
      intro X hx
      have j : L ≤ obOrth D X := by
        simpa only [K, U, Finset.sup_singleton] using
          hl (Set.mem_range_self ({⟨X, hx⟩} : Finset s))
      exact (perpOrtho (D := D) (bd hx)).symm.le.trans (perpAnti D j)
  have z := limitStable a ((BackAPI.laws W.G).orth_le D (sSup s))
    (tendsto_atTop_isGLB anti glb) (fun i => (fin i).reg)
    (t := t) (fun i => (criterion (fin i).toRegular).mp (fin i))
  exact (criterion ⟨⟨a, lub.2 bd⟩, z.1⟩).mpr z.2

end Limits

end Conjectures.Bsd.C14AffordableProof

open Conjectures.Bsd.C14AffordableProof

theorem Conjectures.Bsd.ClosureMegaC14AffordableApi : (∀ [Conjectures.Bsd.MegaC14C15.Sheet.BackAPI], Conjectures.Bsd.MegaC14C15.Coh.Affordable.API) := by
  intro api
  constructor
  intro W metric strict tensor
  exact {
    cost_bound := costBound
    slope := fun x => (affordableSlope x).trans
      (by rw [SLaw.upper_iff, bpre, x.reg.bundle_post.slope_call])
    semi := affordableSemi
    free := affordableFree
    map := fun x b hp => affordableMap x b hp
    mul := affordableMul
    sup := affordableSup
    join := affordableJoin
  }
