import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2


/-!
The plot requirement for a product of zones in the frozen HX system
only asks that each inner family be legal. Taking a singleton inner
family therefore makes *every* two-valued family of lengths internal.
The standard cut of a hyperfinite interval rules this out for distinct
values. This argument is specific to the formal interface here.

The payload evaluation lemma and its two elementary helpers are from
Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle (Apache-2.0).
They are repeated here because they are private in the source module.
-/

noncomputable section
namespace PodIndex
open Filter Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2

private theorem payload_fromPayload {I : Obj.{0}} (d : GermKit.G GermKit.D.{0})
    (hd : GermKit.tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

private theorem reidx_mono {j : Stage} (r : Reidx j) {p : Sample → Prop}
    (hp : ∀ᶠ k in base j, p k) : ∀ᶠ k in base r.stage, p (r k) := by
  change ∀ᶠ w in full, p (trim j w) at hp
  change ∀ᶠ w in full, p (r (trim r.stage w))
  refine (hp.and r.eqv).mono fun w ⟨hw, he⟩ => ?_
  have he' : r (trim r.stage w) = trim j w := he
  rw [he']; exact hw
private theorem ieval_spec {A B : Obj.{0}} (f : Arr A B) (x : A)
    {j : Stage} {α β : Sample → Type}
    (hA : A.token = GermKit.g j α) (hB : B.token = GermKit.g j β)
    {rf : Reidx j} {fv : ∀ k, α (rf k) → β (rf k)}
    (hf : payload f = GermKit.pay rf.stage fv)
    {rx : Reidx rf.stage} {xv : ∀ k, α (rf (rx k))}
    (hx : payload x = GermKit.pay rx.stage xv) :
    payload (ieval f x) = GermKit.pay rx.stage (fun k => fv (rx k) (xv k)) := by
  classical
  dsimp only [ieval]
  rw [payload_fromPayload]
  let pt := obj_pair_tok A B
  let j0 := pt.choose
  let α0 := pt.choose_spec.choose
  let β0 := pt.choose_spec.choose_spec.choose
  have hA0 : A.token = GermKit.g j0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hB0 : B.token = GermKit.g j0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hF0 : (Arr A B).token = GermKit.g j0 (fun i => α0 i → β0 i) := by
    rw [Arr, obj₂, Obj.token_ofToken, hA0, hB0]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF0)
  let rf0 := pf.choose
  let fv0 := pf.choose_spec.choose
  have hf0 : GermKit.pay rf0.stage fv0 = payload f := pf.choose_spec.choose_spec
  let px := GermKit.exists_pay ((tok_payload x).trans (hA0.trans (GermKit.g_reidx rf0 α0).symm))
  let rx0 := px.choose
  let xv0 := px.choose_spec.choose
  have hx0 : GermKit.pay rx0.stage xv0 = payload x := px.choose_spec.choose_spec
  let m := rx0.stage.joint rx.stage
  let q0 : Reidx rx0.stage := Reidx.grow (Stage.le_joint_left rx0.stage rx.stage)
  let q : Reidx rx.stage := Reidx.grow (Stage.le_joint_right rx0.stage rx.stage)
  have hα_eq : (fun k => α0 (rf0 (rx0 (q0 k)))) =ᶠ[base m] (fun k => α (rf (rx (q k)))) := by
    have ht : GermKit.g m (fun k => α0 (rf0 (rx0 (q0 k)))) = GermKit.g m (fun k => α (rf (rx (q k)))) := by
      calc GermKit.g m (fun k => α0 (rf0 (rx0 (q0 k))))
          = GermKit.g q0.stage (fun k => α0 (rf0 (rx0 (q0 k)))) := rfl
        _ = GermKit.g rx0.stage (fun k => α0 (rf0 (rx0 k))) :=
            GermKit.g_reidx q0 (fun k => α0 (rf0 (rx0 k)))
        _ = GermKit.g rf0.stage (fun k => α0 (rf0 k)) :=
            GermKit.g_reidx rx0 (fun k => α0 (rf0 k))
        _ = GermKit.g j0 α0 := GermKit.g_reidx rf0 α0
        _ = A.token := hA0.symm
        _ = GermKit.g j α := hA
        _ = GermKit.g rf.stage (fun k => α (rf k)) := (GermKit.g_reidx rf α).symm
        _ = GermKit.g rx.stage (fun k => α (rf (rx k))) :=
            (GermKit.g_reidx rx (fun k => α (rf k))).symm
        _ = GermKit.g q.stage (fun k => α (rf (rx (q k)))) :=
            (GermKit.g_reidx q (fun k => α (rf (rx k)))).symm
        _ = GermKit.g m (fun k => α (rf (rx (q k)))) := rfl
    exact GermKit.geq.mp ht
  have hβ_eq : (fun k => β0 (rf0 (rx0 (q0 k)))) =ᶠ[base m] (fun k => β (rf (rx (q k)))) := by
    have ht : GermKit.g m (fun k => β0 (rf0 (rx0 (q0 k)))) = GermKit.g m (fun k => β (rf (rx (q k)))) := by
      calc GermKit.g m (fun k => β0 (rf0 (rx0 (q0 k))))
          = GermKit.g q0.stage (fun k => β0 (rf0 (rx0 (q0 k)))) := rfl
        _ = GermKit.g rx0.stage (fun k => β0 (rf0 (rx0 k))) :=
            GermKit.g_reidx q0 (fun k => β0 (rf0 (rx0 k)))
        _ = GermKit.g rf0.stage (fun k => β0 (rf0 k)) :=
            GermKit.g_reidx rx0 (fun k => β0 (rf0 k))
        _ = GermKit.g j0 β0 := GermKit.g_reidx rf0 β0
        _ = B.token := hB0.symm
        _ = GermKit.g j β := hB
        _ = GermKit.g rf.stage (fun k => β (rf k)) := (GermKit.g_reidx rf β).symm
        _ = GermKit.g rx.stage (fun k => β (rf (rx k))) :=
            (GermKit.g_reidx rx (fun k => β (rf k))).symm
        _ = GermKit.g q.stage (fun k => β (rf (rx (q k)))) :=
            (GermKit.g_reidx q (fun k => β (rf (rx k)))).symm
        _ = GermKit.g m (fun k => β (rf (rx (q k)))) := rfl
    exact GermKit.geq.mp ht
  have hf_eq : (fun k => (⟨α0 (rf0 (rx0 (q0 k))) → β0 (rf0 (rx0 (q0 k))), fv0 (rx0 (q0 k))⟩ : GermKit.D))
      =ᶠ[base m] (fun k => ⟨α (rf (rx (q k))) → β (rf (rx (q k))), fv (rx (q k))⟩) := by
    have ht : GermKit.pay m (fun k => fv0 (rx0 (q0 k))) = GermKit.pay m (fun k => fv (rx (q k))) := by
      calc GermKit.pay m (fun k => fv0 (rx0 (q0 k)))
          = GermKit.pay q0.stage (fun k => fv0 (rx0 (q0 k))) := rfl
        _ = GermKit.pay rx0.stage (fun k => fv0 (rx0 k)) :=
            GermKit.pay_reidx q0 (fun k => fv0 (rx0 k))
        _ = GermKit.pay rf0.stage fv0 := GermKit.pay_reidx rx0 fv0
        _ = payload f := hf0
        _ = GermKit.pay rf.stage fv := hf
        _ = GermKit.pay rx.stage (fun k => fv (rx k)) := (GermKit.pay_reidx rx fv).symm
        _ = GermKit.pay q.stage (fun k => fv (rx (q k))) :=
            (GermKit.pay_reidx q (fun k => fv (rx k))).symm
        _ = GermKit.pay m (fun k => fv (rx (q k))) := rfl
    exact GermKit.geq.mp ht
  have hx_eq : (fun k => (⟨α0 (rf0 (rx0 (q0 k))), xv0 (q0 k)⟩ : GermKit.D))
      =ᶠ[base m] (fun k => ⟨α (rf (rx (q k))), xv (q k)⟩) := by
    have ht : GermKit.pay m (fun k => xv0 (q0 k)) = GermKit.pay m (fun k => xv (q k)) := by
      calc GermKit.pay m (fun k => xv0 (q0 k))
          = GermKit.pay q0.stage (fun k => xv0 (q0 k)) := rfl
        _ = GermKit.pay rx0.stage xv0 := GermKit.pay_reidx q0 xv0
        _ = payload x := hx0
        _ = GermKit.pay rx.stage xv := hx
        _ = GermKit.pay q.stage (fun k => xv (q k)) := (GermKit.pay_reidx q xv).symm
        _ = GermKit.pay m (fun k => xv (q k)) := rfl
    exact GermKit.geq.mp ht
  change GermKit.pay rx0.stage (fun k => fv0 (rx0 k) (xv0 k)) = _
  rw [← GermKit.pay_reidx q0, ← GermKit.pay_reidx q]
  apply GermKit.geq.mpr
  refine ((hα_eq.and hβ_eq).and (hf_eq.and hx_eq)).mono fun k ⟨⟨hαk, hβk⟩, hfk, hxk⟩ => ?_
  have hd_app : ∀ {A1 B1 A2 B2 : Type} {f1 : A1 → B1} {f2 : A2 → B2} {a1 : A1} {a2 : A2},
      A1 = A2 → B1 = B2 →
      (⟨A1 → B1, f1⟩ : GermKit.D) = ⟨A2 → B2, f2⟩ →
      (⟨A1, a1⟩ : GermKit.D) = ⟨A2, a2⟩ →
      (⟨B1, f1 a1⟩ : GermKit.D) = ⟨B2, f2 a2⟩ := by
    rintro A1 B1 _ _ f1 f2 a1 a2 rfl rfl h1 h2
    have hf' : f1 = f2 := GermKit.dyn_inj h1
    have ha' : a1 = a2 := GermKit.dyn_inj h2
    rw [hf', ha']
  exact hd_app hαk hβk hfk hxk

open GermKit

private def bound (s : Sample) := max s.idx (horizonCount s.idx)
private abbrev Cells (s : Sample) := Fin (bound s)
private def box := Obj.ofToken (g Stage.first Cells)

private lemma boxTok : box.token = g Stage.first Cells :=
  Obj.token_ofToken _

private lemma boxFinite : IsHFinite box := by
  unfold IsHFinite
  rw [boxTok, G.map_g]
  have h : (fun s => Finite (Cells s)) = (fun _ : Sample => True) :=
    funext fun _ => eq_true inferInstance
  rw [h]
  rfl

private lemma boxCard : hcard box = W1.horizonN := by
  unfold hcard
  rw [boxTok, G.map_g]
  have h : (fun s => Nat.card (Cells s)) = bound := by
    funext s
    exact Nat.card_fin _
  rw [h]
  rfl

def test : Probe :=
  ⟨box, ⟨boxFinite, 1, by
    change hcard box ≤ W1.horizonN ^ 1
    rw [boxCard, pow_one]⟩⟩

private def atN (n : ℕ) (s : Sample) : Cells s :=
  ⟨min n (bound s - 1), by
    have h : 0 < bound s := (horizonCount_pos _).trans_le (le_max_right _ _)
    omega⟩

def standard (x : test) : Prop := ∃ n, payload x = pay Stage.first (atN n)

private def point (r : Reidx Stage.first) (v : ∀ s, Cells (r s)) : test :=
  fromPayload box (pay r.stage v) ((tok_pay _ _).trans ((g_reidx r Cells).trans boxTok.symm))

private theorem point_eq (r : Reidx Stage.first) (v : ∀ s, Cells (r s)) :
    payload (point r v) = pay r.stage v :=
  payload_fromPayload _ _

private def ident (j : Stage) : Reidx j := ⟨j, id, le_rfl, EventuallyEq.rfl⟩

/-- An internal equality class cannot be precisely the standard cut.
Take the greatest element in each finite equality class. If this gives
the standard integer n, its successor lies in that same class. -/
theorem noCut (f : Arr test.obj HReal) (h : ∀ x y : test, standard y →
    (ieval f x = ieval f y ↔ standard x)) : False := by
  classical
  have hf0 : (Arr test.obj HReal).token =
      g Stage.first (fun s => Cells s → ℝ) := by
    change (Arr box HReal).token = _
    rw [Arr, obj₂, Obj.token_ofToken, boxTok]
    rfl
  obtain ⟨r, F, hF⟩ := exists_pay ((tok_payload f).trans hf0)
  have ev (x : ∀ s, Cells (r s)) :
      payload (ieval f (point r x)) = pay r.stage (fun s => F s (x s)) :=
    ieval_spec f (point r x) (A := test.obj) (B := HReal)
      (α := Cells) (β := fun _ => ℝ) boxTok rfl
      (rf := r) (fv := F) hF.symm (rx := ident r.stage) (xv := x) (point_eq r x)
  let t (n : ℕ) (s : Sample) := atN n (r s)
  have ht (n : ℕ) : standard (point r (t n)) :=
    ⟨n, (point_eq r _).trans (pay_reidx r (atN n))⟩
  let S (s : Sample) : Finset (Cells (r s)) :=
    Finset.univ.filter fun z => F s z = F s (t 0 s)
  have ne (s : Sample) : (S s).Nonempty :=
    ⟨t 0 s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let m (s : Sample) := (S s).max' (ne s)
  have eq0 : ieval f (point r m) = ieval f (point r (t 0)) := by
    apply payload_inj
    rw [ev, ev]
    apply pay_eq.mpr
    exact Eventually.of_forall fun s => (Finset.mem_filter.mp ((S s).max'_mem (ne s))).2
  obtain ⟨n, hn⟩ := (h _ _ (ht 0)).mp eq0
  rw [point_eq, ← pay_reidx r (atN n)] at hn
  have hm : ∀ᶠ s in base r.stage, m s = t n s := pay_eq.mp hn
  have he := (h _ _ (ht 0)).mpr (ht (n+1))
  have hp := congrArg (payload (I := HReal)) he
  rw [ev, ev] at hp
  have he' : ∀ᶠ s in base r.stage, F s (t (n+1) s) = F s (t 0 s) := pay_eq.mp hp
  have hb : ∀ᶠ s in base Stage.first, n + 2 ≤ s.idx :=
    (idx_ge (fun _ => n + 2)).mono fun _ hw => hw
  obtain ⟨s, hs, hs', hlarge⟩ := (hm.and (he'.and (reidx_mono r hb))).exists
  have hle : t (n+1) s ≤ m s :=
    Finset.le_max' (S s) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'⟩)
  rw [hs] at hle
  change min (n + 1) (bound (r s) - 1) ≤ min n (bound (r s) - 1) at hle
  have : n + 2 ≤ bound (r s) := hlarge.trans (le_max_left _ _)
  omega

end PodIndex
end

noncomputable section
namespace PodIndex

open Filter Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaInitialV2.W2.HX
open GermKit

private theorem unitCard : hnatToReal (hcard (fixed Unit)) = 1 := by
  have he : hcard (fixed Unit) = std (Nat.card Unit) :=
    (germEquiv ℕ).symm_apply_apply (std (Nat.card Unit))
  rw [he, hnatToReal, hyMap_std]
  simp only [show Nat.card Unit = 1 from Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, Nat.cast_one]
  rfl

private theorem unitFinite : IsHFinite (fixed Unit) := by
  change (gc Prop (Finite Unit)).1 = (gc Prop True).1
  rw [eq_true (inferInstance : Finite Unit)]

private theorem unitSmall (G : W1.Scale) : G.Small (fixed Unit) :=
  ⟨unitFinite, by
    change G.Mod (hnatToReal (hcard (fixed Unit)))
    rw [unitCard]
    exact ScaleExt.mod_one G⟩

private lemma allUnit (x y : fixed Unit) : x = y := by
  obtain ⟨j, a, b, ha, hb⟩ := hy_pair_germ (α := Unit) (β := Unit) x y
  rw [← ha, ← hb]
  exact germ_eq.mpr (Eventually.of_forall fun _ => Subsingleton.elim _ _)

section Zones
variable {G : W1.Scale} {κ : Sig G} (C : HXSys G κ) {A : κ.Wire}

/-- The projection of a singleton product is the original zone. -/
private lemma singleImage (U : C.Zone A) :
    C.imageZone (C.piZone (unitSmall G) (fun _ : fixed Unit => U))
      (Knobs.eval (fun _ : fixed Unit => A) (std ())) = U := by
  apply C.ext
  ext y
  let W := fun _ : fixed Unit => A
  let U' : ∀ i, C.Zone (W i) := fun _ => U
  have hG : (⊤ : Obs G).q.Small (fixed Unit) := unitSmall _
  rw [C.repr_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((C.repr_pi hG (unitSmall G) (A := W) (U := U') x).mp hx) (std ())
  · intro hy
    let t : ∀ i, C.Pin ⊤ (W i) := fun _ => y
    refine ⟨C.tuple hG (A := W) t, ?_, C.tuple_eval hG (A := W) (x := t) (std ())⟩
    refine (C.repr_pi hG (unitSmall G) (A := W) (U := U') _).mpr ?_
    intro i
    rw [C.tuple_eval]
    exact hy

/-- The hypotheses on the inner families in legal_piZone are pointwise
in the outer parameter. The singleton product realizes every family. -/
private lemma zonePlot {P : Probe} (U : P → C.Zone A) :
    C.zoneSpace.plot (I := P) (fun i => Law.code (U i)) := by
  let W := fun _ : fixed Unit => A
  let ev0 := Knobs.eval W (std ())
  let V := fun i : P => C.piZone (unitSmall G) (A := W) (fun _ => U i)
  have hV : C.zoneSpace.plot (I := P) (fun i => Law.code (V i)) := by
    apply C.legal_piZone (P := P) (fun _ => fixed Unit) (fun _ => unitSmall G)
      (fun _ => W) (fun i _ => U i)
    · exact fun _ Q _ => AllLegal.legal_all A Q
    · exact fun i Q _ => AllLegal.legal_all (U i) Q
  have h := C.legal_imageZone (P := P) (fun _ => Knobs.pi W) (fun _ => A) V (fun _ => ev0)
    (AllLegal.legal_all (Knobs.pi W) P) (AllLegal.legal_all A P)
    hV (AllLegal.legal_all ev0 P)
  have he : (fun i : P => C.imageZone (V i) ev0) = U :=
    funext fun i => singleImage C (U i)
  exact he ▸ h

private lemma allEqualLength (U V : C.Zone A) : C.length U = C.length V := by
  classical
  by_contra hne
  let Z : test → C.Zone A := fun i => if standard i then U else V
  have h := C.legal_length (P := test) (fun _ => A) Z
    (AllLegal.legal_all A test) (zonePlot C Z)
  change ∃ w : test → Hy ℝ, IsInternal (A := test.obj) (B := HReal) w ∧
    ∀ i, G.Mod (w i) ∧ (C.length (Z i)).val = w i at h
  obtain ⟨w, ⟨f, he⟩, hw⟩ := h
  have read (i : test) : ieval f i = (C.length (Z i)).val :=
    (congrFun he i).symm.trans (hw i).2.symm
  apply noCut f
  intro x y hy
  rw [read, read, show Z y = U by simp [Z, hy]]
  by_cases hx : standard x
  · simp [Z, hx]
  · rw [show Z x = V by simp [Z, hx]]
    exact iff_of_false (fun h => hne (Subtype.ext h.symm)) hx

theorem zeroDim (V : C.Obj) : V.dim = 0 :=
  sub_eq_zero.mpr (allEqualLength C V.num V.den)

end Zones

/-- A hyperfinite menu can be empty. -/
private theorem emptyMenu (A : Obj.{0}) : ∃ s : HFinset A, HFinset.card s = 0 := by
  classical
  let p := obj_single_tok A
  let j := p.choose
  let α := p.choose_spec.choose
  have hA : A.token = g j α := p.choose_spec.choose_spec
  have hS : (HFinset A).token = g j (fun k => Finset (α k)) := by
    rw [HFinset, obj₁, Obj.token_ofToken, hA]
    rfl
  let e := fun k => (∅ : Finset (α k))
  let s := fromPayload (HFinset A) (pay j e) ((tok_pay ..).trans hS.symm)
  have hs : payload s = pay j e :=
    congrArg Subtype.val ((HFinset A).store.apply_symm_apply _)
  let ps := exists_pay ((tok_payload s).trans hS)
  let r := ps.choose
  let v := ps.choose_spec.choose
  have hc : pay r.stage v = pay r.stage (fun k => e (r k)) :=
    ps.choose_spec.choose_spec.trans (hs.trans (pay_reidx r e).symm)
  refine ⟨s, ?_⟩
  change germ r.stage (fun k => (v k).card) = std (0 : ℕ)
  rw [← germ_const r.stage]
  apply germ_eq.mpr
  exact (pay_eq.mp hc).mono fun k hk => by
    change (v k).card = 0
    rw [hk]
    rfl

private theorem oneLeQ (i : ℕ) : (1 : Hy ℝ) ≤ W1.ScaleSeq.Q i := by
  have hQ : W1.ScaleSeq.Q i =
      germ Stage.first (fun s => ((2 ^ (2 ^ (s.idx ^ (i + 1))) : ℕ) : ℝ)) := by
    change hnatToReal (Conjectures.Bsd.ShaAvImpossibleV1.scriptQN i) = _
    simp only [Conjectures.Bsd.ShaAvImpossibleV1.scriptQN,
      Conjectures.Bsd.ShaAvImpossibleV1.scriptQbits,
      Conjectures.Bsd.ShaAvImpossibleV1.scriptIdx, hnatToReal, hyMap_germ]
  rw [hQ, show (1 : Hy ℝ) = germ Stage.first (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun s => by
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ (2 ^ (s.idx ^ (i + 1))) from Nat.one_le_two_pow))

private theorem onePerm : Nonempty (HPerm (fixed Unit)) := by
  have h : HPerm (fixed Unit) = fixed (Unit ≃ Unit) := by
    apply Obj.token_injective
    rw [HPerm, HEquiv, obj₂, Obj.token_ofToken]
    rfl
  rw [h]
  exact ⟨std (Equiv.refl Unit)⟩

theorem hasPod : Nonempty W3.Pod := by
  classical
  obtain ⟨m, hm⟩ := emptyMenu (HPerm (W3.XTR.Packet (fixed Unit)))
  have small : W3.XTR.precision.Mod (hlog (hnatToReal (HFinset.card m) + 1)) := by
    rw [hm, show hnatToReal 0 = 0 from
      (hyMap_std (fun k : ℕ => (k : ℝ)) 0).trans (by rw [Nat.cast_zero]; rfl), zero_add]
    have hlog1 : hlog 1 = 0 :=
      (hyMap_std Real.log 1).trans (by rw [Real.log_one]; rfl)
    rw [hlog1]
    exact ScaleExt.mod_zero _
  obtain ⟨perm⟩ := onePerm
  let move := iconst (fixed Gate) perm
  let hall : W3.Hall := {
    I := fixed Unit
    idx := Jets.hidxFixed Unit
    ne := ⟨std ()⟩
    bound := unitCard.le.trans (oneLeQ _)
    move := move
    move_one := fun _ => allUnit _ _
    move_mul := fun _ _ _ => allUnit _ _ }
  exact ⟨⟨⟨fixed Unit, ⟨unitFinite⟩, (unitSmall _).2, m, small⟩, hall⟩⟩
end PodIndex
end

theorem Conjectures.Bsd.ShaV2PodTheory : (Conjectures.Bsd.ShaInitialV2.W3.BlockPodTheory) := by
  obtain ⟨d⟩ := PodIndex.hasPod
  constructor
  refine ⟨d, ?_⟩
  intro G κ C V c X inst s
  exact (s.dim_pos.ne' (PodIndex.zeroDim C V)).elim
