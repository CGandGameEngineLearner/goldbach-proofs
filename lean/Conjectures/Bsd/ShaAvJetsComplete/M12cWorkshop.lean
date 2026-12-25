import Conjectures.Bsd.ShaAvJetsComplete.M12bLocalPaths

/-!
`WorkshopV` core operators, twists (`twistV_mul`, `twistV_one`, `bend_*`),
`Wheel`, `Mount`, and `Pricing` (`raw_*`, `term_*`, `ride_at`, `center_at`,
`raw_center`, `term_zero`, `raw_clears`, `term_clears`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/{Wheel,Mount,Pricing}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical

namespace JetsW3

variable {u : ParamV} {M : Type}

def SwitchV_gatesV {K : Amb} [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
    (S : SwitchV A M) (l : LayoutV u M) (i : pIndex u) : pGrid u (pLvl u i) → Gate :=
  gatesV A l (pLvl_dvd u i) (S.β i)

namespace FactoryExt

variable {K : Amb} [NumberField K] [IsGalois ℚ K] {A : ArenaV u K} (F : Raw.Factory A)

abbrev Path (i : pIndex u) := (F.table i).Path
abbrev Paths := ∀ i, Path F i
def quiet : Paths F := fun i => (F.table i).still
def tor (i : pIndex u) (t : pΓ u) := (F.table i).tor t

lemma site_t (i : pIndex u) (t : pΓ u) : (F.table i).Site (tor F i t) :=
  (F.table i).site_tor t

lemma site_z (S : SwitchV A M) (i : pIndex u) (σ : Gal(K/ℚ)) :
    (F.table i).Site (S.z i σ) :=
  (F.table i).site_z S i rfl σ

end FactoryExt

lemma wheel_ndV (u : ParamV) : (wheelV u).Nodup := by
  rw [wheelV, List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange _).map (by simp [Function.Injective])⟩

lemma wheel_lengthV (u : ParamV) : (wheelV u).length = pCap u + 1 := by
  simp [wheelV]

private lemma d_eq_heq' {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

lemma LayoutV_shift_add {K : Amb} [NumberField K] [IsGalois ℚ K] (l : LayoutV u M)
    (f g : M → pΓ u) : l.shift (f + g) = l.shift f * l.shift g := by
  unfold LayoutV.shift
  rw [← map_mul]
  congr 1
  ext ⟨a, b⟩
  · change (a - (f b + g b)) _ = ((a - g b) - f b) _
    simp only [Pi.sub_apply, Pi.add_apply]; abel
  · rfl

lemma LayoutV_shift_zero {K : Amb} [NumberField K] [IsGalois ℚ K] (l : LayoutV u M) :
    l.shift 0 = 1 := by
  unfold LayoutV.shift
  rw [← map_one (l.y.prod l.mark l.disj).gate]
  congr 1
  ext ⟨a, b⟩ <;> simp

lemma shift_commuteV {K : Amb} [NumberField K] [IsGalois ℚ K] (l : LayoutV u M)
    (f g : M → pΓ u) : Commute (l.shift f) (l.shift g) := by
  change l.shift f * l.shift g = l.shift g * l.shift f
  rw [← LayoutV_shift_add (K := K) l f g, ← LayoutV_shift_add (K := K) l g f, add_comm]

lemma payload_fromPayload' {I : Obj.{0}} (d : NSA.GermKit.G NSA.GermKit.D.{0})
    (h : tok d = I.token) : payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, h⟩)

lemma germEquiv_hyMap_g' {α β : Type} (f : α → β) {n : Hy α} {s : Stage} {nv : Sample → α}
    (hn : GermKit.g s nv = germEquiv α n) :
    germEquiv β (hyMap f n) = GermKit.g s (fun k => f (nv k)) := by
  rw [hyMap, ← hn, G.map_g, Equiv.apply_symm_apply]

lemma fixed_tok_g' (α : Type) (s : Stage) :
    (fixed α).token = GermKit.g s (fun _ => α) := by
  change gc Type α = GermKit.g s (fun _ => α)
  exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))

lemma d_mk_eq_of_heq' {α β : Type} {a : α} {b : β}
    (hα : α = β) (hab : HEq a b) : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩ := by
  subst hα; cases eq_of_heq hab; rfl

lemma arr_comp_hp_pay {S A B : Obj.{0}} (p : HP S A) (fn : Arr A B)
    {s : Stage} {α β γ : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β) (hB : B.token = GermKit.g s γ)
    {pv : ∀ k, Port (α k) (β k)} {fv : ∀ k, β k → γ k}
    (hp : payload p = pay s pv) (hf : payload fn = pay s fv) :
    ∃ fn' : Arr S B, payload fn' = pay s (fun k x => fv k ((pv k).get x)) ∧
      ∀ x : S, fn' x = fn (p x) := by
  have hSB : (Arr S B).token = GermKit.g s (fun k => α k → γ k) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS, hB]; rfl
  let fn' : Arr S B := fromPayload _ (pay s (fun k x => fv k ((pv k).get x)))
    ((tok_pay ..).trans hSB.symm)
  refine ⟨fn', payload_fromPayload' _ _, fun x => ?_⟩
  obtain ⟨rx, xv, hxv⟩ := exists_pay ((tok_payload x).trans hS)
  have hSr := hS.trans (g_reidx rx α).symm
  have hAr := hA.trans (g_reidx rx β).symm
  have hBr := hB.trans (g_reidx rx γ).symm
  have h1 := OpAlg.ieval_pay hSr hBr (f := fn')
    ((payload_fromPayload' _ ((tok_pay ..).trans hSB.symm)).trans
      (pay_reidx rx (fun k x => fv k ((pv k).get x))).symm) hxv.symm
  have hpx := OpAlg.hp_apply_pay hSr hAr (hp.trans (pay_reidx rx pv).symm) hxv.symm
  have h2 := OpAlg.ieval_pay hAr hBr (hf.trans (pay_reidx rx fv).symm) hpx
  apply (Obj.store _).injective; apply Subtype.ext
  exact h1.trans h2.symm

lemma inflate_control_eq {S A : Obj.{0}} [HIdx S] [HIdx A] {K : Type} [Field K]
    (p : HP S A) (fn : Arr A (fixed Gate)) :
    ∃ fn' : Arr S (fixed Gate),
      Op.inflate p (Op.control (K := K) fn) = Op.control (K := K) fn' ∧
      ∀ x : S, fn' x = fn (p x) := by
  obtain ⟨j, α, β, fS, dS, fA, dA, pv, _, hSt, hAt, hfS, hdS, hfA, hdA, hP, _⟩ :=
    OpAlg.inflate_repr p (0 : Op A K Gate)
  have hF0 : (Arr A (fixed Gate)).token = GermKit.g j (fun k => β k → Gate) := by
    rw [Arr, obj₂, Obj.token_ofToken, hAt, fixed_tok_g' Gate j]; rfl
  obtain ⟨rf, fv, hfv⟩ := exists_pay ((tok_payload fn).trans hF0)
  have hSr := hSt.trans (g_reidx rf α).symm
  have hAr := hAt.trans (g_reidx rf β).symm
  have hGr := fixed_tok_g' Gate rf.stage
  have hPr := hP.trans (pay_reidx rf pv).symm
  obtain ⟨fn', hfn'_pay, hfn'_app⟩ :=
    arr_comp_hp_pay p fn hSr hAr hGr hPr hfv.symm
  refine ⟨fn', ?_, hfn'_app⟩
  have hctrlA := OpExt.control_pay (K := K) hAr (hdA.trans (pay_reidx rf dA).symm) hfv.symm
  have hctrlS := OpExt.control_pay (K := K) hSr (hdS.trans (pay_reidx rf dS).symm) hfn'_pay
  refine OpAlg.op_eq_of_pay (OpExt.inflate_pay hSr hAr hPr hctrlA) hctrlS ?_
  refine Eventually.of_forall fun k => ?_
  letI : DecidableEq (β (rf k)) := dA (rf k)
  letI : DecidableEq (α (rf k)) := dS (rf k)
  refine Matrix.ext fun s t => ?_
  change (pv (rf k)).infM (Matrix.diagonal fun i => MonoidAlgebra.single (fv k i) (1 : K)) s t =
    Matrix.diagonal (fun i => MonoidAlgebra.single (fv k ((pv (rf k)).get i)) (1 : K)) s t
  rw [Port.infM, Port.vary, Matrix.of_apply]
  by_cases hst : s = t
  · subst hst
    have hf : (pv (rf k)).Fiber s s := (pv (rf k)).put_get s
    rw [if_pos hf, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hst]
    by_cases hf : (pv (rf k)).Fiber s t
    · have hne : (pv (rf k)).get s ≠ (pv (rf k)).get t := fun he =>
        hst (by rw [← hf, ← he, (pv (rf k)).put_get])
      rw [if_pos hf, Matrix.diagonal_apply_ne _ hne]
    · rw [if_neg hf]

private lemma fint_tok_eq {A : Obj.{0}} {s : Stage} {α : Sample → Type}
    (h : A.token = GermKit.g s α) : (FintObj A).token = GermKit.g s (fun k => Fintype (α k)) := by
  rw [FintObj, obj₁, Obj.token_ofToken, h]; exact G.map_g ..

private lemma deceq_tok_eq {A : Obj.{0}} {s : Stage} {α : Sample → Type}
    (h : A.token = GermKit.g s α) : (DecEqObj A).token = GermKit.g s (fun k => DecidableEq (α k)) := by
  rw [DecEqObj, obj₁, Obj.token_ofToken, h]; exact G.map_g ..

section Workshop

variable {K : Amb} {D : ActDataV u} {s : ℝ}

local instance (D : ActDataV u) : NumberField D.K := D.nf
local instance (D : ActDataV u) : IsGalois ℚ D.K := D.gal
local instance (D : ActDataV u) : HIdx D.S := D.idx
local instance (D : ActDataV u) : Nonempty D.S := D.ne
local instance (D : ActDataV u) : Fits D.S D.n := D.fits

abbrev WheelIdx (D : ActDataV u) (s : ℝ) (i : pIndex u) :=
  ProdObj (StationV u D.n s i) (ProbeV u D.n s)

lemma j_tok_g (u : ParamV) (n : Hy ℕ) (s : ℝ) (i : pIndex u)
    {st : Stage} {jv : Sample → ℕ} (hj : pJ u n s i = germ st jv) :
    (StationV u n s i).token = GermKit.g st (fun k => CoordV u (pLvl u i) (jv k)) := by
  have hjg : GermKit.g st jv = germEquiv ℕ (pJ u n s i) := by
    rw [hj]; exact ((germEquiv ℕ).apply_symm_apply _).symm
  rw [StationV, HCoordV, HPadV, ProdObj, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken,
    HFin, HFin, Obj.token_ofToken, Obj.token_ofToken, fixed_tok_g' (pGrid u (pLvl u i)) st]
  have hpow := germEquiv_hyMap_g' (fun m : ℕ => m ^ (u.dim + 1)) hjg
  change G.map₂ Prod _ (G.map₂ Prod
    (G.map Fin (germEquiv ℕ (hyMap (fun m => m ^ (u.dim + 1)) (pJ u n s i))))
    (G.map Fin (germEquiv ℕ (pJ u n s i)))) = _
  rw [hpow, ← hjg]; rfl

lemma k_tok_g (u : ParamV) (n : Hy ℕ) (s : ℝ)
    {st : Stage} {kv : Sample → ℕ} (hk : pK u n s = germ st kv) :
    (ProbeV u n s).token = GermKit.g st (fun k => Fin (kv k)) := by
  have hkg : GermKit.g st kv = germEquiv ℕ (pK u n s) := by
    rw [hk]; exact ((germEquiv ℕ).apply_symm_apply _).symm
  rw [ProbeV, HFin, Obj.token_ofToken, ← hkg]; rfl

lemma wheel_tok_g (u : ParamV) (n : Hy ℕ) (s : ℝ) (i : pIndex u)
    {st : Stage} {jv kv : Sample → ℕ}
    (hj : pJ u n s i = germ st jv) (hk : pK u n s = germ st kv) :
    (ProdObj (StationV u n s i) (ProbeV u n s)).token =
      GermKit.g st (fun r => Raw.LeafV u (pLvl u i) (jv r) (kv r)) := by
  rw [ProdObj, obj₂, Obj.token_ofToken, j_tok_g u n s i hj, k_tok_g u n s hk]; rfl

lemma WorkshopV_late (W : WorkshopV D s) (i : pIndex u) {P : ℕ → Prop}
    (h : ∀ᶠ j in atTop, P j) :
    ∃ (st : Stage) (jv : Sample → ℕ),
      pJ u D.n s i = germ st jv ∧ ∀ᶠ k in base st, P (jv k) :=
  (pJ_sized W.pos i).dyadic_atTop (h.mono fun _ hj _ => hj)

lemma WorkshopV_late_k (W : WorkshopV D s) {P : ℕ → Prop}
    (h : ∀ᶠ k in atTop, P k) :
    ∃ (st : Stage) (kv : Sample → ℕ),
      pK u D.n s = germ st kv ∧ ∀ᶠ r in base st, P (kv r) :=
  (pK_sized W.pos).dyadic_atTop (h.mono fun _ hk _ => hk)

lemma WorkshopV_late_jk (W : WorkshopV D s) (i : pIndex u) {Pj Pk : ℕ → Prop}
    (hj : ∀ᶠ j in atTop, Pj j) (hk : ∀ᶠ k in atTop, Pk k) :
    ∃ (st : Stage) (jv kv : Sample → ℕ),
      pJ u D.n s i = germ st jv ∧ pK u D.n s = germ st kv ∧
      ∀ᶠ r in base st, Pj (jv r) ∧ Pk (kv r) := by
  obtain ⟨s1, jv1, hj1, hp1⟩ := WorkshopV_late W i hj
  obtain ⟨s2, kv2, hk2, hp2⟩ := WorkshopV_late_k W hk
  let st := s1.joint s2
  let r1 := Reidx.grow (Stage.le_joint_left s1 s2)
  let r2 := Reidx.grow (Stage.le_joint_right s1 s2)
  exact ⟨st, fun r => jv1 (r1 r), fun r => kv2 (r2 r),
    hj1.trans (germ_reidx r1 jv1).symm,
    hk2.trans (germ_reidx r2 kv2).symm,
    ((eventually_reidx_iff r1 _).mpr hp1).and ((eventually_reidx_iff r2 _).mpr hp2)⟩

def WorkshopV_bend (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (i : pIndex u) : D.script.R :=
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  Op.inflate (W.station i) (twistV u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i))

def WorkshopV_rawMat (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    (P : D.arena.Zone) (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) :
    letI := D.nf; HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
  letI := D.nf; letI := D.gal
  let sj := (support (germEquiv ℕ (pJ u D.n s i))).joint (support (germEquiv ℕ (pK u D.n s)))
  let pj := support_le (d := germEquiv ℕ (pJ u D.n s i)) (j := sj) (Stage.le_joint_left ..)
  let pk := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sj) (Stage.le_joint_right ..)
  let jv := pj.choose; let kv := pk.choose
  have hj : pJ u D.n s i = germ sj jv :=
    (germEquiv ℕ).injective (by simpa [germ] using pj.choose_spec.symm)
  have hk : pK u D.n s = germ sj kv :=
    (germEquiv ℕ).injective (by simpa [germ] using pk.choose_spec.symm)
  have hM : (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K).token =
      GermKit.g sj (fun r => Matrix (Raw.LeafV u (pLvl u i) (jv r) (kv r))
        (Raw.LeafV u (pLvl u i) (jv r) (kv r)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, wheel_tok_g u D.n s i hj hk]; rfl
  fromPayload _ (pay sj (fun r => (F.table i).forward P a (jv r) (kv r)))
    ((tok_pay ..).trans hM.symm)

lemma WorkshopV_rawMat_pay (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    (P : D.arena.Zone) (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i)
    {st : Stage} {jv kv : Sample → ℕ}
    (hj : pJ u D.n s i = germ st jv) (hk : pK u D.n s = germ st kv) :
    letI := D.nf
    payload (WorkshopV_rawMat (s := s) F i P a) =
      pay st (fun r => (F.table i).forward P a (jv r) (kv r)) := by
  letI := D.nf; letI := D.gal
  let sj := (support (germEquiv ℕ (pJ u D.n s i))).joint (support (germEquiv ℕ (pK u D.n s)))
  let pj := support_le (d := germEquiv ℕ (pJ u D.n s i)) (j := sj) (Stage.le_joint_left ..)
  let pk := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sj) (Stage.le_joint_right ..)
  let jv0 := pj.choose; let kv0 := pk.choose
  have hj0 : pJ u D.n s i = germ sj jv0 :=
    (germEquiv ℕ).injective (by simpa [germ] using pj.choose_spec.symm)
  have hk0 : pK u D.n s = germ sj kv0 :=
    (germEquiv ℕ).injective (by simpa [germ] using pk.choose_spec.symm)
  have hraw : payload (WorkshopV_rawMat (s := s) F i P a) =
      pay sj (fun r => (F.table i).forward P a (jv0 r) (kv0 r)) := payload_fromPayload' _ _
  let w := sj.joint st
  let q0 := Reidx.grow (Stage.le_joint_left sj st)
  let q1 := Reidx.grow (Stage.le_joint_right sj st)
  have ej : ∀ᶠ r in base w, jv0 (q0 r) = jv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 jv0).trans (hj0.symm.trans (hj.trans (germ_reidx q1 jv).symm)))
  have ek : ∀ᶠ r in base w, kv0 (q0 r) = kv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 kv0).trans (hk0.symm.trans (hk.trans (germ_reidx q1 kv).symm)))
  rw [hraw, ← pay_reidx q0, ← pay_reidx q1]
  apply geq.mpr
  refine (ej.and ek).mono fun r ⟨e1, e2⟩ => ?_
  dsimp only
  generalize jv0 (q0 r) = j1 at e1 ⊢; generalize jv (q1 r) = j2 at e1 ⊢
  generalize kv0 (q0 r) = k1 at e2 ⊢; generalize kv (q1 r) = k2 at e2 ⊢
  subst e1; subst e2; rfl

def WorkshopV_raw (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    (P : D.arena.Zone) (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) : D.script.R :=
  letI := D.nf; letI := D.idx
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  JetsExt.mount (W.both i) (WorkshopV_rawMat (s := s) F i P a)

def WorkshopV_term (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (i : pIndex u) (P : D.arena.Zone)
    (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) : D.script.R :=
  letI := D.nf; letI := D.idx
  Ring.inverse (WorkshopV_bend W l S i) * WorkshopV_raw W F i P a * WorkshopV_bend W l S i

def WorkshopV_ride (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (σ : D.script.Br) (P : pIndex u → D.arena.Zone)
    (a : letI := D.nf; letI := D.gal; FactoryExt.Paths F) : D.script.R :=
  letI := D.nf; letI := D.idx
  ((wheelV u).map (fun i => WorkshopV_term W F l S i (P i) (a i))).prod *
    Op.gate ((permV D l σ)⁻¹)

def WorkshopV_hub (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) : D.script.Bop :=
  fun σ => WorkshopV_ride W F l S σ (fun i => S.z i σ) (FactoryExt.quiet F)

def WorkshopV_shaft (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    (P : D.arena.Zone) :
    letI := D.nf; HMatrix (StationV u D.n s i) (StationV u D.n s i) D.K :=
  letI := D.nf; letI := D.gal
  let sj := support (germEquiv ℕ (pJ u D.n s i))
  let pj := support_le (d := germEquiv ℕ (pJ u D.n s i)) (j := sj) le_rfl
  let jv := pj.choose
  have hj : pJ u D.n s i = germ sj jv :=
    (germEquiv ℕ).injective (by simpa [germ] using pj.choose_spec.symm)
  have hM : (HMatrix (StationV u D.n s i) (StationV u D.n s i) D.K).token =
      GermKit.g sj (fun r => Matrix (CoordV u (pLvl u i) (jv r)) (CoordV u (pLvl u i) (jv r)) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, j_tok_g u D.n s i hj]; rfl
  fromPayload _ (pay sj (fun r => (F.table i).stem P (jv r))) ((tok_pay ..).trans hM.symm)

lemma WorkshopV_shaft_pay_eq (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    (P : D.arena.Zone) {st : Stage} {jv : Sample → ℕ} (hj : pJ u D.n s i = germ st jv) :
    letI := D.nf
    payload (WorkshopV_shaft (s := s) F i P) = pay st (fun r => (F.table i).stem P (jv r)) := by
  letI := D.nf; letI := D.gal
  let sj := support (germEquiv ℕ (pJ u D.n s i))
  let pj := support_le (d := germEquiv ℕ (pJ u D.n s i)) (j := sj) le_rfl
  let jv0 := pj.choose
  have hj0 : pJ u D.n s i = germ sj jv0 :=
    (germEquiv ℕ).injective (by simpa [germ] using pj.choose_spec.symm)
  have hraw : payload (WorkshopV_shaft (s := s) F i P) =
      pay sj (fun r => (F.table i).stem P (jv0 r)) := payload_fromPayload' _ _
  let w := sj.joint st
  let q0 := Reidx.grow (Stage.le_joint_left sj st)
  let q1 := Reidx.grow (Stage.le_joint_right sj st)
  have ej : ∀ᶠ r in base w, jv0 (q0 r) = jv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 jv0).trans (hj0.symm.trans (hj.trans (germ_reidx q1 jv).symm)))
  rw [hraw, ← pay_reidx q0, ← pay_reidx q1]
  apply geq.mpr
  refine ej.mono fun r e1 => ?_
  dsimp only
  generalize jv0 (q0 r) = j1 at e1 ⊢; generalize jv (q1 r) = j2 at e1 ⊢
  subst e1; rfl

/-! ## `twistV` algebra and `WorkshopV.bend_*` -/

lemma twistV_mul {K : Amb} (u : ParamV) (d : ℕ) [NeZero d] (j : Hy ℕ)
    (g₁ g₂ : pGrid u d → Gate) :
    letI : HIdx (HCoordV u d j) := hidxProd (hidxFixed (pGrid u d))
      (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) j)) (hidxHFin j))
    twistV (K := K) u d j g₁ * twistV (K := K) u d j g₂ = twistV (K := K) u d j (g₁ * g₂) := by
  letI : HIdx (HCoordV u d j) := hidxProd (hidxFixed (pGrid u d))
    (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) j)) (hidxHFin j))
  let sj := g_surj ℕ (germEquiv ℕ j)
  let s0 := sj.choose; let jv0 := sj.choose_spec.choose
  have hj0 : GermKit.g s0 jv0 = germEquiv ℕ j := sj.choose_spec.choose_spec
  have h0t : (HCoordV u d j).token = GermKit.g s0 (fun k => CoordV u d (jv0 k)) := by
    rw [HCoordV, HPadV, ProdObj, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken,
      HFin, HFin, Obj.token_ofToken, Obj.token_ofToken, fixed_tok_g' (pGrid u d) s0,
      germEquiv_hyMap_g' (fun m => m ^ (u.dim + 1)) hj0, ← hj0]; rfl
  have hA0 : (Arr (HCoordV u d j) (fixed Gate)).token =
      GermKit.g s0 (fun k => CoordV u d (jv0 k) → Gate) := by
    rw [Arr, obj₂, Obj.token_ofToken, h0t, fixed_tok_g' Gate s0]; rfl
  let gfn (g : pGrid u d → Gate) : Arr (HCoordV u d j) (fixed Gate) :=
    fromPayload _ (pay s0 (fun k (c : CoordV u d (jv0 k)) => g c.1)) ((tok_pay ..).trans hA0.symm)
  obtain ⟨rf, fS, hfS⟩ := exists_pay ((tok_payload (inferInstance : HIdx (HCoordV u d j)).idxFin).trans
    (fint_tok_eq h0t))
  obtain ⟨rd, dS, hdS⟩ := exists_pay ((tok_payload (inferInstance : HIdx (HCoordV u d j)).idxDec).trans
    (deceq_tok_eq (h0t.trans (g_reidx rf _).symm)))
  let r := rf.comp rd
  have hSr := h0t.trans (g_reidx r _).symm
  have hfSr := hfS.symm.trans (pay_reidx rd fS).symm
  have hdSr := hdS.symm
  have hp (g : pGrid u d → Gate) :
      payload (gfn g) = pay r.stage (fun k (c : CoordV u d (jv0 (r k))) => g c.1) :=
    (payload_fromPayload' _ _).trans (pay_reidx r _).symm
  have hc1 := OpExt.control_pay (K := K) hSr hdSr (hp g₁)
  have hc2 := OpExt.control_pay (K := K) hSr hdSr (hp g₂)
  have hcm := OpExt.control_pay (K := K) hSr hdSr (hp (g₁ * g₂))
  refine OpAlg.op_eq_of_pay (OpExt.mul_pay hSr hfSr hdSr hc1 hc2) hcm ?_
  refine Eventually.of_forall fun k => ?_
  change (letI := fS (rd k); letI := dS k;
    Matrix.diagonal (fun c : CoordV u d (jv0 (rf (rd k))) => MonoidAlgebra.single (g₁ c.1) (1 : K)) *
    Matrix.diagonal (fun c : CoordV u d (jv0 (rf (rd k))) => MonoidAlgebra.single (g₂ c.1) (1 : K)) =
    Matrix.diagonal (fun c : CoordV u d (jv0 (rf (rd k))) => MonoidAlgebra.single ((g₁ * g₂) c.1) (1 : K)))
  letI := fS (rd k); letI := dS k
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    MonoidAlgebra.single_mul_single, mul_one, Pi.mul_apply]

lemma twistV_one {K : Amb} (u : ParamV) (d : ℕ) [NeZero d] (j : Hy ℕ) :
    letI : HIdx (HCoordV u d j) := hidxProd (hidxFixed (pGrid u d))
      (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) j)) (hidxHFin j))
    twistV (K := K) u d j 1 = 1 := by
  letI : HIdx (HCoordV u d j) := hidxProd (hidxFixed (pGrid u d))
    (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) j)) (hidxHFin j))
  let sj := g_surj ℕ (germEquiv ℕ j)
  let s0 := sj.choose; let jv0 := sj.choose_spec.choose
  have hj0 : GermKit.g s0 jv0 = germEquiv ℕ j := sj.choose_spec.choose_spec
  have h0t : (HCoordV u d j).token = GermKit.g s0 (fun k => CoordV u d (jv0 k)) := by
    rw [HCoordV, HPadV, ProdObj, ProdObj, obj₂, obj₂, Obj.token_ofToken, Obj.token_ofToken,
      HFin, HFin, Obj.token_ofToken, Obj.token_ofToken, fixed_tok_g' (pGrid u d) s0,
      germEquiv_hyMap_g' (fun m => m ^ (u.dim + 1)) hj0, ← hj0]; rfl
  have hA0 : (Arr (HCoordV u d j) (fixed Gate)).token =
      GermKit.g s0 (fun k => CoordV u d (jv0 k) → Gate) := by
    rw [Arr, obj₂, Obj.token_ofToken, h0t, fixed_tok_g' Gate s0]; rfl
  let gfn : Arr (HCoordV u d j) (fixed Gate) :=
    fromPayload _ (pay s0 (fun _ _ => (1 : Gate))) ((tok_pay ..).trans hA0.symm)
  obtain ⟨rf, fS, hfS⟩ := exists_pay ((tok_payload (inferInstance : HIdx (HCoordV u d j)).idxFin).trans
    (fint_tok_eq h0t))
  obtain ⟨rd, dS, hdS⟩ := exists_pay ((tok_payload (inferInstance : HIdx (HCoordV u d j)).idxDec).trans
    (deceq_tok_eq (h0t.trans (g_reidx rf _).symm)))
  let r := rf.comp rd
  have hSr := h0t.trans (g_reidx r _).symm
  have hfSr := hfS.symm.trans (pay_reidx rd fS).symm
  have hdSr := hdS.symm
  have hp : payload gfn = pay r.stage (fun _ _ => (1 : Gate)) :=
    (payload_fromPayload' _ _).trans (pay_reidx r _).symm
  refine OpAlg.op_eq_of_pay (OpExt.control_pay (K := K) hSr hdSr hp)
    (OpExt.one_pay (K := K) (G := Gate) hSr hdSr) ?_
  refine Eventually.of_forall fun k => ?_
  change (letI := dS k;
    Matrix.diagonal (fun _ : CoordV u d (jv0 (rf (rd k))) => MonoidAlgebra.single (1 : Gate) (1 : K)) =
    (1 : Matrix (CoordV u d (jv0 (rf (rd k)))) (CoordV u d (jv0 (rf (rd k)))) (MonoidAlgebra K Gate)))
  letI := dS k
  refine Matrix.ext fun a b => ?_
  rw [Matrix.diagonal_apply, Matrix.one_apply, MonoidAlgebra.one_def]

lemma WorkshopV_twist_eq_control (W : WorkshopV D s) (i : pIndex u)
    (g : pGrid u (pLvl u i) → Gate) :
    letI := D.nf; letI := D.idx
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    ∃ fn : Arr D.S (fixed Gate),
      Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) g) =
        Op.control (K := D.K) fn ∧
      Op.Supported (Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) g))
        (Set.range g) := by
  letI := D.nf; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  let sj := g_surj ℕ (germEquiv ℕ (pJ u D.n s i))
  let s0 := sj.choose; let jv0 := sj.choose_spec.choose
  have hj0 : GermKit.g s0 jv0 = germEquiv ℕ (pJ u D.n s i) := sj.choose_spec.choose_spec
  have h0t : (StationV u D.n s i).token =
      GermKit.g s0 (fun k => CoordV u (pLvl u i) (jv0 k)) :=
    j_tok_g u D.n s i ((germEquiv ℕ).injective (by simpa [germ] using hj0.symm))
  have hA0 : (Arr (StationV u D.n s i) (fixed Gate)).token =
      GermKit.g s0 (fun k => CoordV u (pLvl u i) (jv0 k) → Gate) := by
    rw [Arr, obj₂, Obj.token_ofToken, h0t, fixed_tok_g' Gate s0]; rfl
  let gfn : Arr (StationV u D.n s i) (fixed Gate) :=
    fromPayload _ (pay s0 (fun _ c => g c.1)) ((tok_pay ..).trans hA0.symm)
  obtain ⟨fn, hctrl, _⟩ := inflate_control_eq (K := D.K) (W.station i) gfn
  refine ⟨fn, hctrl, ?_⟩
  obtain ⟨rf, fA, hfA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (StationV u D.n s i)).idxFin).trans
    (fint_tok_eq h0t))
  obtain ⟨rd, dA, hdA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (StationV u D.n s i)).idxDec).trans
    (deceq_tok_eq (h0t.trans (g_reidx rf _).symm)))
  let r := rf.comp rd
  have hAr := h0t.trans (g_reidx r _).symm
  have htw_pay := OpExt.control_pay (K := D.K) (fn := gfn) hAr hdA.symm
    ((payload_fromPayload' _ _).trans (pay_reidx r (fun k (c : CoordV u (pLvl u i) (jv0 k)) => g c.1)).symm)
  have hsuppA : Op.Supported (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) g) (Set.range g) := by
    refine (OpExt.supported_iff_pay (Set.range g) hAr htw_pay).mpr (Eventually.of_forall fun k => ?_)
    change (letI := dA k;
      ∀ (a b : CoordV u (pLvl u i) (jv0 (rf (rd k)))) (g₀ : Gate),
        (Matrix.diagonal (fun c : CoordV u (pLvl u i) (jv0 (rf (rd k))) =>
          MonoidAlgebra.single (g c.1) (1 : D.K)) a b).coeff g₀ ≠ 0 → g₀ ∈ Set.range g)
    letI := dA k
    intro a b g₀ hne
    rw [Matrix.diagonal_apply] at hne
    split_ifs at hne with hab
    · subst hab
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
      split_ifs at hne with hg
      · exact ⟨a.1, hg⟩
      · exact (hne rfl).elim
    · simp at hne
  -- inflate preserves support: use inflate_repr
  obtain ⟨ji, αi, βi, fSi, dSi, fAi, dAi, pvi, cvi, hSi, hAi, hfSi, hdSi, hfAi, hdAi, hPi, hCi⟩ :=
    OpAlg.inflate_repr (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) g)
  have hsub := (OpExt.supported_iff_pay (Set.range g) hAi hCi).mp hsuppA
  refine (OpExt.supported_iff_pay (Set.range g) hSi (OpExt.inflate_pay hSi hAi hPi hCi)).mpr ?_
  refine hsub.mono fun k hk a b g₀ hne => ?_
  change ((pvi k).infM (cvi k) a b).coeff g₀ ≠ 0 at hne
  rw [Port.infM, Port.vary, Matrix.of_apply] at hne
  split_ifs at hne with hf
  · exact hk _ _ _ hne
  · simp at hne

lemma WorkshopV_bend_mul_inv (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.gal; letI := D.idx
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    WorkshopV_bend W l S i *
      Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)⁻¹) = 1 := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  change Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)) *
    Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)⁻¹) = 1
  rw [← OpAlg.inflate_mul]
  have hm := twistV_mul (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i) (SwitchV_gatesV S l i)⁻¹
  have ho := twistV_one (K := D.K) u (pLvl u i) (pJ u D.n s i)
  have heq : twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i) *
      twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)⁻¹ = 1 :=
    hm.trans ((congrArg (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i)) (mul_inv_cancel _)).trans ho)
  rw [heq, OpAlg.inflate_one]

lemma WorkshopV_bend_inv_mul (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.gal; letI := D.idx
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)⁻¹) *
      WorkshopV_bend W l S i = 1 := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  change Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)⁻¹) *
    Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)) = 1
  rw [← OpAlg.inflate_mul]
  have hm := twistV_mul (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)⁻¹ (SwitchV_gatesV S l i)
  have ho := twistV_one (K := D.K) u (pLvl u i) (pJ u D.n s i)
  have heq : twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)⁻¹ *
      twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i) = 1 :=
    hm.trans ((congrArg (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i)) (inv_mul_cancel _)).trans ho)
  rw [heq, OpAlg.inflate_one]

lemma WorkshopV_bend_unit (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.idx; IsUnit (WorkshopV_bend W l S i) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  exact ⟨⟨WorkshopV_bend W l S i, _, WorkshopV_bend_mul_inv W l S i, WorkshopV_bend_inv_mul W l S i⟩, rfl⟩

lemma WorkshopV_bend_inv_eq (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.gal; letI := D.idx
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    Ring.inverse (WorkshopV_bend W l S i) =
      Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) (SwitchV_gatesV S l i)⁻¹) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  exact ((WorkshopV_bend_unit W l S i).mul_left_cancel (by
    rw [Ring.mul_inverse_cancel _ (WorkshopV_bend_unit W l S i),
      WorkshopV_bend_mul_inv W l S i])).symm

lemma WorkshopV_twist_good (W : WorkshopV D s) (i : pIndex u) (g : pGrid u (pLvl u i) → Gate) :
    letI := D.nf; letI := D.idx
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    (Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) g)).Good D.n := by
  letI := D.nf; letI := D.ne; letI := D.idx
  haveI : Fits D.S D.n := D.fits
  obtain ⟨fn, h, hsupp⟩ := WorkshopV_twist_eq_control W i g
  have hfs : (Op.control (K := D.K) fn).FiniteSupport := by
    rw [← h]; exact ⟨Set.range g, Set.finite_range g, hsupp⟩
  rw [h]; exact OpAlg.good_control fn hfs

lemma WorkshopV_twist_cost (W : WorkshopV D s) (i : pIndex u) (g : pGrid u (pLvl u i) → Gate) :
    letI := D.nf; letI := D.idx
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    (Op.inflate (W.station i) (twistV (K := D.K) u (pLvl u i) (pJ u D.n s i) g)).cost D.n = 0 := by
  letI := D.nf; letI := D.idx
  obtain ⟨fn, h, _⟩ := WorkshopV_twist_eq_control W i g
  rw [h]; exact OpAlg.cost_control D.n fn

lemma WorkshopV_bend_good (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.idx; (WorkshopV_bend W l S i).Good D.n := by
  letI := D.nf; letI := D.gal; letI := D.idx
  exact WorkshopV_twist_good W i _

lemma WorkshopV_bend_inv_good (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.idx; (Ring.inverse (WorkshopV_bend W l S i)).Good D.n := by
  letI := D.nf; letI := D.gal; letI := D.idx
  rw [WorkshopV_bend_inv_eq W l S i]; exact WorkshopV_twist_good W i _

lemma WorkshopV_bend_cost (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.idx; (WorkshopV_bend W l S i).cost D.n = 0 := by
  letI := D.nf; letI := D.gal; letI := D.idx
  exact WorkshopV_twist_cost W i _

lemma WorkshopV_bend_inv_cost (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.idx; (Ring.inverse (WorkshopV_bend W l S i)).cost D.n = 0 := by
  letI := D.nf; letI := D.gal; letI := D.idx
  rw [WorkshopV_bend_inv_eq W l S i]; exact WorkshopV_twist_cost W i _

lemma WorkshopV_bend_robust (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u)
    {q : Nat.Primes} (v : letI := D.nf; FinEmb D.K q) :
    letI := D.nf; letI := D.idx; JetsExt.Robust v (WorkshopV_bend W l S i) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  exact ⟨WorkshopV_bend_unit W l S i,
    OpAlg.Good.local (WorkshopV_bend_good W l S i) v,
    OpAlg.Good.local (WorkshopV_bend_inv_good W l S i) v⟩

lemma WorkshopV_station_tri (W : WorkshopV D s) (i : pIndex u)
    (X : letI := D.nf; letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i;
      Op (StationV u D.n s i) D.K Gate) :
    letI := D.nf; letI := D.idx
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    TriV W (Op.inflate (W.station i) X) := by
  intro x y g h
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  exact (congrArg hval (OpAlg.diag_inflate (W.orth_probe i) h)).le

lemma WorkshopV_bend_tri (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    TriV W (WorkshopV_bend W l S i) :=
  WorkshopV_station_tri W i _

lemma WorkshopV_bend_inv_tri (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.idx; TriV W (Ring.inverse (WorkshopV_bend W l S i)) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  rw [WorkshopV_bend_inv_eq W l S i]; exact WorkshopV_station_tri W i _

/-! ## `Wheel`, `Mount`, and `Pricing` lemmas -/

lemma ofMatrix_mul_single {α K : Type} [Fintype α] [DecidableEq α] [Field K]
    (A B : Matrix α α K) :
    A.map (MonoidAlgebra.single (1 : Gate)) * B.map (MonoidAlgebra.single (1 : Gate)) =
      (A * B).map (MonoidAlgebra.single (1 : Gate)) := by
  ext i i' : 2
  refine Finsupp.ext fun g₀ => ?_
  have hcsum : ∀ (t : Finset α) (f : α → MonoidAlgebra K Gate),
      (∑ l ∈ t, f l).coeff g₀ = ∑ l ∈ t, (f l).coeff g₀ := fun t f => by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih, MonoidAlgebra.coeff_add]
  change (∑ l, MonoidAlgebra.single (1 : Gate) (A i l) *
      MonoidAlgebra.single (1 : Gate) (B l i')).coeff g₀ =
    (MonoidAlgebra.single (1 : Gate) (∑ l, A i l * B l i')).coeff g₀
  rw [hcsum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : g₀ = 1
  · subst hg; simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
  · simp [Ne.symm hg, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]

lemma WorkshopV_raw_unit (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    {P : D.arena.Zone} (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i)
    (hp : letI := D.nf; letI := D.gal; (F.table i).Site P) :
    letI := D.nf; letI := D.idx; IsUnit (WorkshopV_raw W F i P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  change IsUnit (Op.inflate (W.both i) (Op.ofMatrix (G := Gate) (WorkshopV_rawMat (s := s) F i P a)))
  apply OpAlg.inflate_isUnit
  obtain ⟨st, jv, kv, hj, hk, hrun⟩ :=
    WorkshopV_late_jk W i (F.table i).runs (Eventually.of_forall (fun _ : ℕ => trivial))
  have hAt := wheel_tok_g u D.n s i hj hk
  have hM := WorkshopV_rawMat_pay (s := s) F i P a hj hk
  obtain ⟨rf, fA, hfA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (WheelIdx D s i)).idxFin).trans
    (fint_tok_eq hAt))
  obtain ⟨rd, dA, hdA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (WheelIdx D s i)).idxDec).trans
    (deceq_tok_eq (hAt.trans (g_reidx rf _).symm)))
  let r := rf.comp rd
  have hAr := hAt.trans (g_reidx r _).symm
  have hfAr := hfA.symm.trans (pay_reidx rd fA).symm
  have hdAr := hdA.symm
  have hMr := hM.trans (pay_reidx r _).symm
  let yv : ∀ t, Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))
      (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) D.K :=
    fun t => Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t)))
  have hMY : (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K).token =
      GermKit.g rd.stage (fun t => Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))
        (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hAr]; rfl
  let Y : HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
    fromPayload _ (pay rd.stage yv) ((tok_pay ..).trans hMY.symm)
  have hYr : payload Y = pay rd.stage yv := payload_fromPayload' _ _
  have hr_ev : ∀ᶠ t in base rd.stage, (F.table i).Running (jv (r t)) :=
    ((eventually_reidx_iff r _).mpr hrun).mono fun _ h => h.1
  have hXY : Op.ofMatrix (G := Gate) (WorkshopV_rawMat (s := s) F i P a) * Op.ofMatrix Y = 1 := by
    refine OpAlg.op_eq_of_pay
      (OpExt.mul_pay hAr hfAr hdAr (OpExt.ofMatrix_pay hAr hMr) (OpExt.ofMatrix_pay hAr hYr))
      (OpExt.one_pay hAr hdAr) (hr_ev.mono fun t ht => ?_)
    let ft₀ : Fintype (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) := inferInstance
    let dt₀ : DecidableEq (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) := inferInstance
    have hfe : fA (rd t) = ft₀ := Subsingleton.elim _ _
    have hde : dA t = dt₀ := Subsingleton.elim _ _
    have hunit : IsUnit ((F.table i).forward P a (jv (r t)) (kv (r t))) :=
      ht.forward_unit hp a _
    have hstep1 :
        (letI := fA (rd t); letI := dA t;
          (((F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate))) *
          ((Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t)))).map (MonoidAlgebra.single (1 : Gate)))) =
        ((1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) _ D.K).map (MonoidAlgebra.single (1 : Gate))) := by
      have hm : (letI := fA (rd t);
          ((F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate)) *
          (Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t)))).map (MonoidAlgebra.single (1 : Gate))) =
        ((F.table i).forward P a (jv (r t)) (kv (r t)) *
          Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t)))).map (MonoidAlgebra.single (1 : Gate)) := by
        convert ofMatrix_mul_single ((F.table i).forward P a (jv (r t)) (kv (r t)))
          (Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t))))
      exact hm.trans (congrArg (Matrix.map · _) (Ring.mul_inverse_cancel _ hunit))
    have hstep2 :
        (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ (fA (rd t)) _ _)
          (((F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate)))
          ((yv t).map (MonoidAlgebra.single (1 : Gate)))) =
        ((1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) _ D.K).map
          (MonoidAlgebra.single (1 : Gate))) := by
      have heq_f : ∀ (fi : Fintype (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))),
          fi = ft₀ →
          (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ fi _ _)
            (((F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate)))
            ((yv t).map (MonoidAlgebra.single (1 : Gate)))) =
          ((1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) _ D.K).map
            (MonoidAlgebra.single (1 : Gate))) := fun fi hf => by subst hf; exact hstep1
      exact heq_f (fA (rd t)) hfe
    refine hstep2.trans ?_
    have hmap1 : ((1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))
          (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) D.K).map
        (MonoidAlgebra.single (1 : Gate))) =
        (1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))
          (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) (MonoidAlgebra D.K Gate)) := by
      refine Matrix.ext fun x y => ?_
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply, MonoidAlgebra.one_def]
      split_ifs <;> simp
    exact hmap1.trans (congrArg (fun di : DecidableEq (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) =>
      @OfNat.ofNat (Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))
        (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) (MonoidAlgebra D.K Gate)) 1
        (@One.toOfNat1 _ (@Matrix.one _ _ di _ _))) hde.symm)
  have hYX : Op.ofMatrix (G := Gate) Y * Op.ofMatrix (WorkshopV_rawMat (s := s) F i P a) = 1 := by
    refine OpAlg.op_eq_of_pay
      (OpExt.mul_pay hAr hfAr hdAr (OpExt.ofMatrix_pay hAr hYr) (OpExt.ofMatrix_pay hAr hMr))
      (OpExt.one_pay hAr hdAr) (hr_ev.mono fun t ht => ?_)
    let ft₀ : Fintype (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) := inferInstance
    let dt₀ : DecidableEq (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) := inferInstance
    have hfe : fA (rd t) = ft₀ := Subsingleton.elim _ _
    have hde : dA t = dt₀ := Subsingleton.elim _ _
    have hunit : IsUnit ((F.table i).forward P a (jv (r t)) (kv (r t))) :=
      ht.forward_unit hp a _
    have hstep1 :
        (letI := fA (rd t); letI := dA t;
          ((Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t)))).map (MonoidAlgebra.single (1 : Gate))) *
          (((F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate)))) =
        ((1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) _ D.K).map (MonoidAlgebra.single (1 : Gate))) := by
      have hm : (letI := fA (rd t);
          (Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t)))).map (MonoidAlgebra.single (1 : Gate)) *
          ((F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate))) =
        (Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t))) *
          (F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate)) := by
        convert ofMatrix_mul_single (Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t))))
          ((F.table i).forward P a (jv (r t)) (kv (r t)))
      exact hm.trans (congrArg (Matrix.map · _) (Ring.inverse_mul_cancel _ hunit))
    have hstep2 :
        (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ (fA (rd t)) _ _)
          ((yv t).map (MonoidAlgebra.single (1 : Gate)))
          (((F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate)))) =
        ((1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) _ D.K).map
          (MonoidAlgebra.single (1 : Gate))) := by
      have heq_f : ∀ (fi : Fintype (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))),
          fi = ft₀ →
          (@HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ fi _ _)
            ((yv t).map (MonoidAlgebra.single (1 : Gate)))
            (((F.table i).forward P a (jv (r t)) (kv (r t))).map (MonoidAlgebra.single (1 : Gate)))) =
          ((1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) _ D.K).map
            (MonoidAlgebra.single (1 : Gate))) := fun fi hf => by subst hf; exact hstep1
      exact heq_f (fA (rd t)) hfe
    refine hstep2.trans ?_
    have hmap1 : ((1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))
          (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) D.K).map
        (MonoidAlgebra.single (1 : Gate))) =
        (1 : Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))
          (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) (MonoidAlgebra D.K Gate)) := by
      refine Matrix.ext fun x y => ?_
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply, MonoidAlgebra.one_def]
      split_ifs <;> simp
    exact hmap1.trans (congrArg (fun di : DecidableEq (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) =>
      @OfNat.ofNat (Matrix (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))
        (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) (MonoidAlgebra D.K Gate)) 1
        (@One.toOfNat1 _ (@Matrix.one _ _ di _ _))) hde.symm)
  exact ⟨⟨Op.ofMatrix (WorkshopV_rawMat (s := s) F i P a), Op.ofMatrix Y, hXY, hYX⟩, rfl⟩

lemma ipair_pay {A B : Obj.{0}} {s : Stage} {α β : Sample → Type}
    (hA : A.token = GermKit.g s α) (hB : B.token = GermKit.g s β)
    {a : A} {b : B} {av : ∀ k, α k} {bv : ∀ k, β k}
    (ha : payload a = pay s av) (hb : payload b = pay s bv) :
    payload (JetsW3.ipair a b) = pay s (fun k => (av k, bv k)) := by
  let pt := obj_pair_tok A B
  let spt := pt.choose; let α0 := pt.choose_spec.choose; let β0 := pt.choose_spec.choose_spec.choose
  have hA0 : A.token = GermKit.g spt α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hB0 : B.token = GermKit.g spt β0 := pt.choose_spec.choose_spec.choose_spec.2
  let pa := exists_pay ((tok_payload a).trans hA0)
  let ra := pa.choose; let a0 := pa.choose_spec.choose
  let pb := exists_pay ((tok_payload b).trans (hB0.trans (g_reidx ra β0).symm))
  let rb := pb.choose; let b0 := pb.choose_spec.choose
  have hraw : payload (JetsW3.ipair a b) = pay rb.stage (fun k => (a0 (rb k), b0 k)) :=
    payload_fromPayload' _ _
  let w := rb.stage.joint s
  let q1 := Reidx.grow (Stage.le_joint_left rb.stage s)
  let q2 := Reidx.grow (Stage.le_joint_right rb.stage s)
  have eA : ∀ᶠ k in base w, α0 (ra (rb (q1 k))) = α (q2 k) :=
    geq.mp ((g_reidx (ra.comp (rb.comp q1)) α0).trans (hA0.symm.trans (hA.trans (g_reidx q2 α).symm)))
  have eB : ∀ᶠ k in base w, β0 (ra (rb (q1 k))) = β (q2 k) :=
    geq.mp ((g_reidx (ra.comp (rb.comp q1)) β0).trans (hB0.symm.trans (hB.trans (g_reidx q2 β).symm)))
  have ea : ∀ᶠ k in base w, HEq (a0 (rb (q1 k))) (av (q2 k)) :=
    (geq.mp ((pay_reidx (rb.comp q1) a0).trans
      (pa.choose_spec.choose_spec.trans (ha.trans (pay_reidx q2 av).symm)))).mono fun _ h => (d_eq_heq' h).2
  have eb : ∀ᶠ k in base w, HEq (b0 (q1 k)) (bv (q2 k)) :=
    (geq.mp ((pay_reidx q1 b0).trans
      (pb.choose_spec.choose_spec.trans (hb.trans (pay_reidx q2 bv).symm)))).mono fun _ h => (d_eq_heq' h).2
  rw [hraw, ← pay_reidx q1, ← pay_reidx q2]
  apply geq.mpr
  refine (eA.and (eB.and (ea.and eb))).mono fun k ⟨e1, e2, ha', hb'⟩ => ?_
  have aux : ∀ {X₁ X₂ Y₁ Y₂ : Type} {x₁ : X₁} {x₂ : X₂} {y₁ : Y₁} {y₂ : Y₂},
      X₁ = X₂ → Y₁ = Y₂ → HEq x₁ x₂ → HEq y₁ y₂ →
      (⟨X₁ × Y₁, (x₁, y₁)⟩ : NSA.GermKit.D.{0}) = ⟨X₂ × Y₂, (x₂, y₂)⟩ := by
    intro X₁ X₂ Y₁ Y₂ x₁ x₂ y₁ y₂ e1' e2' hx' hy'
    subst e1'; subst e2'; cases eq_of_heq hx'; cases eq_of_heq hy'; rfl
  exact aux e1 e2 ha' hb'

lemma hmat_entry_pay {A : Obj.{0}} {K : Type} [Field K] {M : HMatrix A A K} {a b : A}
    {s : Stage} {α : Sample → Type} {mv : ∀ k, Matrix (α k) (α k) K}
    {av bv : ∀ k, α k}
    (hA : A.token = GermKit.g s α) (hM : payload M = pay s mv)
    (ha : payload a = pay s av) (hb : payload b = pay s bv) :
    M a b = germ s (fun k => mv k (av k) (bv k)) := by
  change (germEquiv K).symm _ = _
  apply (germEquiv K).injective
  rw [Equiv.apply_symm_apply, show germEquiv K (germ s _) = GermKit.g s _ from
    (germEquiv K).apply_symm_apply _]
  let pt := obj_pair_tok A A
  let s0 := pt.choose; let α0 := pt.choose_spec.choose; let β0 := pt.choose_spec.choose_spec.choose
  have hA0 : A.token = GermKit.g s0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hA0' : A.token = GermKit.g s0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hM0 : (HMatrix A A K).token = GermKit.g s0 (fun k => Matrix (α0 k) (β0 k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken]
    conv_lhs => arg 2; rw [hA0]
    conv_lhs => arg 3; rw [hA0']
    rfl
  let pm := exists_pay ((tok_payload M).trans hM0)
  let rm := pm.choose; let m0 := pm.choose_spec.choose
  let pi := exists_pay ((tok_payload a).trans (hA0.trans (g_reidx rm α0).symm))
  let ri := pi.choose; let i0 := pi.choose_spec.choose
  let pj := exists_pay ((tok_payload b).trans (hA0'.trans (g_reidx (rm.comp ri) β0).symm))
  let rj := pj.choose; let j0 := pj.choose_spec.choose
  let w := rj.stage.joint s
  let q0 := Reidx.grow (Stage.le_joint_left rj.stage s)
  let q1 := Reidx.grow (Stage.le_joint_right rj.stage s)
  change GermKit.g rj.stage (fun k => m0 (ri (rj k)) (i0 (rj k)) (j0 k)) = _
  rw [← g_reidx q0, ← g_reidx q1]
  have e1 : ∀ᶠ k in base w, α0 (rm (ri (rj (q0 k)))) = α (q1 k) :=
    geq.mp ((g_reidx (rm.comp (ri.comp (rj.comp q0))) α0).trans
      (hA0.symm.trans (hA.trans (g_reidx q1 α).symm)))
  have e2 : ∀ᶠ k in base w, β0 (rm (ri (rj (q0 k)))) = α (q1 k) :=
    geq.mp ((g_reidx (rm.comp (ri.comp (rj.comp q0))) β0).trans
      (hA0'.symm.trans (hA.trans (g_reidx q1 α).symm)))
  have em : ∀ᶠ k in base w, HEq (m0 (ri (rj (q0 k)))) (mv (q1 k)) :=
    (geq.mp ((pay_reidx ((ri.comp rj).comp q0) m0).trans
      (pm.choose_spec.choose_spec.trans (hM.trans (pay_reidx q1 mv).symm)))).mono fun _ h => (d_eq_heq' h).2
  have ei : ∀ᶠ k in base w, HEq (i0 (rj (q0 k))) (av (q1 k)) :=
    (geq.mp ((pay_reidx (rj.comp q0) i0).trans
      (pi.choose_spec.choose_spec.trans (ha.trans (pay_reidx q1 av).symm)))).mono fun _ h => (d_eq_heq' h).2
  have ej : ∀ᶠ k in base w, HEq (j0 (q0 k)) (bv (q1 k)) :=
    (geq.mp ((pay_reidx q0 j0).trans
      (pj.choose_spec.choose_spec.trans (hb.trans (pay_reidx q1 bv).symm)))).mono fun _ h => (d_eq_heq' h).2
  refine geq.mpr ((e1.and (e2.and (em.and (ei.and ej)))).mono fun k ⟨es, es', hm, hi', hj'⟩ => ?_)
  have aux : ∀ {X₁ X₂ Y : Type} (ea : X₁ = Y) (eb : X₂ = Y)
      {m₁ : Matrix X₁ X₂ K} {m₂ : Matrix Y Y K} {a₁ : X₁} {b₁ : X₂} {a₂ b₂ : Y},
      HEq m₁ m₂ → HEq a₁ a₂ → HEq b₁ b₂ → m₁ a₁ b₁ = m₂ a₂ b₂ := by
    intro X₁ X₂ Y ea eb m₁ m₂ a₁ b₁ a₂ b₂ hm' ha' hb'
    subst ea; subst eb; cases eq_of_heq hm'; cases eq_of_heq ha'; cases eq_of_heq hb'; rfl
  exact aux es es' hm hi' hj'

lemma hval_pay {n : Hy ℕ} {s : Stage} {nv : Sample → ℕ} (hn : n = germ s nv)
    {a : HFin n} {av : ∀ k, Fin (nv k)} (ha : payload a = pay s av) :
    hval a = germ s (fun k => (av k).val) := by
  let s0 := g_surj ℕ (germEquiv ℕ n)
  let j0 := s0.choose; let nv0 := s0.choose_spec.choose
  have htok0 : (HFin n).token = GermKit.g j0 (fun k => Fin (nv0 k)) := by
    rw [HFin, Obj.token_ofToken, ← s0.choose_spec.choose_spec]; rfl
  let px := exists_pay ((tok_payload a).trans htok0)
  let rx := px.choose; let xv := px.choose_spec.choose
  change germ rx.stage (fun k => (xv k).val) = germ s (fun k => (av k).val)
  let w := rx.stage.joint s
  let q1 := Reidx.grow (Stage.le_joint_left rx.stage s)
  let q2 := Reidx.grow (Stage.le_joint_right rx.stage s)
  have en : ∀ᶠ k in base w, nv0 (rx (q1 k)) = nv (q2 k) :=
    germ_eq_iff.mp ((germ_reidx (rx.comp q1) nv0).trans
      (((germEquiv ℕ).injective (by simpa [germ] using s0.choose_spec.choose_spec)).trans
        (hn.trans (germ_reidx q2 nv).symm)))
  have ex : ∀ᶠ k in base w, HEq (xv (q1 k)) (av (q2 k)) :=
    (geq.mp ((pay_reidx q1 xv).trans (px.choose_spec.choose_spec.trans
      (ha.trans (pay_reidx q2 av).symm)))).mono fun _ h => (d_eq_heq' h).2
  rw [← germ_reidx q1, ← germ_reidx q2]
  exact germ_eq_iff.mpr ((en.and ex).mono fun k ⟨e1, e2⟩ => by
    have aux : ∀ {m₁ m₂ : ℕ} {x₁ : Fin m₁} {x₂ : Fin m₂}, m₁ = m₂ → HEq x₁ x₂ → x₁.val = x₂.val := by
      intro m₁ m₂ x₁ x₂ hm hx; subst hm; cases eq_of_heq hx; rfl
    exact aux e1 e2)

lemma WorkshopV_raw_tri (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    {P : D.arena.Zone} (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i)
    (hp : letI := D.nf; letI := D.gal; (F.table i).Site P) :
    TriV W (WorkshopV_raw W F i P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  intro x y g h
  have hmc : Op.coeff (WorkshopV_raw W F i P a) x y g =
      WorkshopV_rawMat (s := s) F i P a (W.both i x) (W.both i y) := JetsExt.mount_coeff h
  rw [hmc] at h
  obtain ⟨st, jv, kv, hj, hk, hrun⟩ :=
    WorkshopV_late_jk W i (F.table i).runs (Eventually.of_forall (fun _ : ℕ => trivial))
  obtain ⟨j0, α0, hS0⟩ := obj_single_tok D.S
  let w := st.joint j0
  let q1 := Reidx.grow (Stage.le_joint_left st j0)
  let q2 := Reidx.grow (Stage.le_joint_right st j0)
  have hSw := hS0.trans (g_reidx q2 α0).symm
  have hjw := hj.trans (germ_reidx q1 jv).symm
  have hkw := hk.trans (germ_reidx q1 kv).symm
  have hStw := j_tok_g u D.n s i hjw
  have hPrw := k_tok_g u D.n s hkw
  have hWtw := wheel_tok_g u D.n s i hjw hkw
  obtain ⟨r1, pxv, hpxv⟩ := hp_exists_pay hSw hStw (W.station i)
  obtain ⟨r2, pkv, hpkv⟩ :=
    hp_exists_pay (hSw.trans (g_reidx r1 _).symm) (hPrw.trans (g_reidx r1 _).symm) W.probe
  let r := r1.comp r2
  obtain ⟨rx, xv, hxv⟩ := exists_pay ((tok_payload x).trans (hSw.trans (g_reidx r _).symm))
  obtain ⟨ry, yv, hyv⟩ := exists_pay ((tok_payload y).trans (hSw.trans (g_reidx (r.comp rx) _).symm))
  let q := rx.comp ry
  let rq := r.comp q
  have hSq := hSw.trans (g_reidx rq _).symm
  have hStq := hStw.trans (g_reidx rq _).symm
  have hPrq := hPrw.trans (g_reidx rq _).symm
  have hWtq := hWtw.trans (g_reidx rq _).symm
  have hstx := OpAlg.hp_apply_pay hSq hStq (hpxv.symm.trans (pay_reidx (r2.comp q) pxv).symm)
    (hxv.symm.trans (pay_reidx ry xv).symm)
  have hsty := OpAlg.hp_apply_pay hSq hStq (hpxv.symm.trans (pay_reidx (r2.comp q) pxv).symm)
    hyv.symm
  have hprx := OpAlg.hp_apply_pay hSq hPrq (hpkv.symm.trans (pay_reidx q pkv).symm)
    (hxv.symm.trans (pay_reidx ry xv).symm)
  have hpry := OpAlg.hp_apply_pay hSq hPrq (hpkv.symm.trans (pay_reidx q pkv).symm)
    hyv.symm
  have hbx : payload (W.both i x) =
      pay ry.stage (fun t => ((pxv (r2 (q t))).get (xv (ry t)), (pkv (q t)).get (xv (ry t)))) := by
    rw [WorkshopV_both_apply]
    exact ipair_pay hStq hPrq hstx hprx
  have hby : payload (W.both i y) =
      pay ry.stage (fun t => ((pxv (r2 (q t))).get (yv t), (pkv (q t)).get (yv t))) := by
    rw [WorkshopV_both_apply]
    exact ipair_pay hStq hPrq hsty hpry
  have hMq := WorkshopV_rawMat_pay (s := s) F i P a (hjw.trans (germ_reidx rq _).symm)
    (hkw.trans (germ_reidx rq _).symm)
  have heval := hmat_entry_pay hWtq hMq hbx hby
  rw [heval] at h
  have hne_ev : ∀ᶠ t in base ry.stage,
      (F.table i).forward P a (jv (q1 (rq t))) (kv (q1 (rq t)))
        ((pxv (r2 (q t))).get (xv (ry t)), (pkv (q t)).get (xv (ry t)))
        ((pxv (r2 (q t))).get (yv t), (pkv (q t)).get (yv t)) ≠ 0 := by
    by_contra hnot
    apply h
    have hz : ∀ᶠ t in base ry.stage,
        (F.table i).forward P a (jv (q1 (rq t))) (kv (q1 (rq t)))
          ((pxv (r2 (q t))).get (xv (ry t)), (pkv (q t)).get (xv (ry t)))
          ((pxv (r2 (q t))).get (yv t), (pkv (q t)).get (yv t)) = 0 :=
      (((Ultrafilter.eventually_or (f := uf.map (trim ry.stage))).mp
        (Eventually.of_forall fun t => Classical.em _)).resolve_left hnot).mono fun _ h => not_not.mp h
    exact (germ_eq_iff.mpr hz).trans (germ_const ry.stage 0)
  have hrun_q : ∀ᶠ t in base ry.stage, (F.table i).Running (jv (q1 (rq t))) :=
    ((eventually_reidx_iff (q1.comp rq) _).mpr hrun).mono fun _ h => h.1
  have hle_ev : ∀ᶠ t in base ry.stage,
      ((pkv (q t)).get (xv (ry t))).val ≤ ((pkv (q t)).get (yv t)).val :=
    (hrun_q.and hne_ev).mono fun t ⟨hr, hn⟩ => hr.forward_tri hp a _ _ _ hn
  change hval (W.probe x) ≤ hval (W.probe y)
  have hkq := hkw.trans (germ_reidx rq _).symm
  rw [hval_pay hkq hprx, hval_pay hkq hpry]
  exact germ_le_iff.mpr hle_ev

lemma WorkshopV_term_tri (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (i : pIndex u) {P : D.arena.Zone} (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i)
    (hp : letI := D.nf; letI := D.gal; (F.table i).Site P) :
    TriV W (WorkshopV_term W F l S i P a) :=
  TriV_mul W (TriV_mul W (WorkshopV_bend_inv_tri W l S i) (WorkshopV_raw_tri W F i a hp))
    (WorkshopV_bend_tri W l S i)

/-! ## `Mount` and `Pricing` lemmas -/

lemma WorkshopV_probe_both (W : WorkshopV D s) (i : pIndex u)
    (X : letI := D.nf; HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K) :
    letI := D.nf; letI := D.idx
    letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
    JetsExt.mount W.probe X = JetsExt.mount (W.both i) (OpAlg.hpInflate hpSnd X) := by
  letI := D.nf; letI := D.idx
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  rw [JetsExt.mount_apply, JetsExt.mount_apply, ← OpAlg.inflate_ofMatrix,
    ← OpAlg.inflate_subport, WorkshopV_both_snd]

lemma WorkshopV_probe_bend (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u)
    (X : letI := D.nf; HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K) :
    letI := D.nf; letI := D.idx
    letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
    Commute (JetsExt.mount W.probe X) (WorkshopV_bend W l S i) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  rw [JetsExt.mount_apply]
  exact OpAlg.pure_commute_inflate (hpOrth_symm (W.orth_probe i))
    (OpAlg.pure_ofMatrix (G := Gate) X) _

lemma WorkshopV_probe_bend_inv (W : WorkshopV D s)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u)
    (X : letI := D.nf; HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K) :
    letI := D.nf; letI := D.idx
    letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
    Commute (JetsExt.mount W.probe X) (Ring.inverse (WorkshopV_bend W l S i)) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  rw [JetsExt.mount_apply, WorkshopV_bend_inv_eq W l S i]
  exact OpAlg.pure_commute_inflate (hpOrth_symm (W.orth_probe i))
    (OpAlg.pure_ofMatrix (G := Gate) X) _

lemma WorkshopV_raw_robust (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    {i : pIndex u} {q : Nat.Primes} {v : letI := D.nf; FinEmb D.K q}
    {P : D.arena.Zone} {a : letI := D.nf; letI := D.gal; FactoryExt.Path F i}
    (hp : letI := D.nf; letI := D.gal; (F.table i).Site P)
    (h : letI := D.nf; letI := D.gal; Raw.TableExt.LocalPath (F.table i) v P a) :
    letI := D.nf; letI := D.idx; JetsExt.Robust v (WorkshopV_raw W F i P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  letI : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨st, jv, kv, hj, hk, hrun⟩ :=
    WorkshopV_late_jk W i ((F.table i).runs.and h) (Eventually.of_forall (fun _ : ℕ => trivial))
  have hAt := wheel_tok_g u D.n s i hj hk
  have hM := WorkshopV_rawMat_pay (s := s) F i P a hj hk
  obtain ⟨rf, fA, hfA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (WheelIdx D s i)).idxFin).trans
    (fint_tok_eq hAt))
  obtain ⟨rd, dA, hdA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (WheelIdx D s i)).idxDec).trans
    (deceq_tok_eq (hAt.trans (g_reidx rf _).symm)))
  let r := rf.comp rd
  refine JetsExt.mount_robust
    ⟨rd.stage, fun t => Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)),
      fun t => fA (rd t), dA,
      fun t => (F.table i).forward P a (jv (r t)) (kv (r t)),
      hAt.trans (g_reidx r _).symm,
      hfA.symm.trans (pay_reidx rd fA).symm, hdA.symm, hM.trans (pay_reidx r _).symm, ?_⟩
  refine ((eventually_reidx_iff r _).mpr hrun).mono fun t ⟨⟨hr, hl⟩, _⟩ => ?_
  let ft₀ : Fintype (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) := inferInstance
  let dt₀ : DecidableEq (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))) := inferInstance
  have hfe : fA (rd t) = ft₀ := Subsingleton.elim _ _
  have hde : dA t = dt₀ := Subsingleton.elim _ _
  have hl' := hl (kv (r t))
  have hres : IsUnit ((F.table i).forward P a (jv (r t)) (kv (r t))) ∧
      (∀ i_1 i', ‖v ((F.table i).forward P a (jv (r t)) (kv (r t)) i_1 i')‖ ≤ 1) ∧
      (∀ i_1 i', ‖v (Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t))) i_1 i')‖ ≤ 1) :=
    ⟨hr.forward_unit hp a _, hl'.1, hl'.2⟩
  have hgoal_inst : ∀ (fi : Fintype (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t))))
      (di : DecidableEq (Raw.LeafV u (pLvl u i) (jv (r t)) (kv (r t)))),
      fi = ft₀ → di = dt₀ →
      (letI := fi; letI := di;
        IsUnit ((F.table i).forward P a (jv (r t)) (kv (r t))) ∧
        (∀ i_1 i', ‖v ((F.table i).forward P a (jv (r t)) (kv (r t)) i_1 i')‖ ≤ 1) ∧
        (∀ i_1 i', ‖v (Ring.inverse ((F.table i).forward P a (jv (r t)) (kv (r t))) i_1 i')‖ ≤ 1)) :=
    fun _ _ hf hd => by subst hf; subst hd; exact hres
  exact hgoal_inst (fA (rd t)) (dA t) hfe hde

lemma WorkshopV_term_robust (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    {i : pIndex u} {q : Nat.Primes} {v : letI := D.nf; FinEmb D.K q}
    {P : D.arena.Zone} {a : letI := D.nf; letI := D.gal; FactoryExt.Path F i}
    (hp : letI := D.nf; letI := D.gal; (F.table i).Site P)
    (h : letI := D.nf; letI := D.gal; Raw.TableExt.LocalPath (F.table i) v P a) :
    letI := D.nf; letI := D.idx; JetsExt.Robust v (WorkshopV_term W F l S i P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  exact JetsExt.robust_mul
    (JetsExt.robust_mul (JetsExt.robust_inverse (WorkshopV_bend_robust W l S i v))
      (WorkshopV_raw_robust W F hp h))
    (WorkshopV_bend_robust W l S i v)

lemma WorkshopV_ride_at (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    {q : Nat.Primes} {v : letI := D.nf; FinEmb D.K q}
    (σ : D.script.Br) (P : pIndex u → D.arena.Zone)
    (a : letI := D.nf; letI := D.gal; FactoryExt.Paths F)
    (hp : letI := D.nf; letI := D.gal; ∀ i, (F.table i).Site (P i))
    (h : letI := D.nf; letI := D.gal; ∀ i, Raw.TableExt.LocalPath (F.table i) v (P i) (a i)) :
    letI := D.nf; letI := D.idx; At v (WorkshopV_ride W F l S σ P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  suffices JetsExt.Robust v (WorkshopV_ride W F l S σ P a) from this.2
  unfold WorkshopV_ride
  generalize wheelV u = L
  induction L with
  | nil => simpa using JetsExt.robust_gate (S := D.S) v ((permV D l σ)⁻¹)
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact JetsExt.robust_mul (WorkshopV_term_robust W F l S (hp i) (h i)) ih

lemma WorkshopV_center_at (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (σ : D.script.Br) (P : pIndex u → D.arena.Zone)
    (hp : letI := D.nf; letI := D.gal; ∀ i, (F.table i).Site (P i))
    (v : letI := D.nf; letI := D.gal; FinEmb D.K D.arena.p) :
    letI := D.nf; letI := D.idx; At v (WorkshopV_ride W F l S σ P (FactoryExt.quiet F)) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  exact WorkshopV_ride_at W F l S σ P _ hp (fun i => Raw.TableExt.local_still _ (hp i) v)

lemma WorkshopV_coarse (W : WorkshopV D s) (i : pIndex u) (c : ℝ) :
    Grow 2 ((hnatToReal (pJ u D.n s i) + hnatToReal (pK u D.n s)) * std c) (hnatToReal D.n) := by
  haveI : Fits D.S D.n := D.fits
  have hnpos : 0 < hnatToReal D.n := by
    by_contra hle; push Not at hle
    exact (Fits.large (S := D.S) (n := D.n)) ⟨0, by
      have hnn : 0 ≤ hnatToReal D.n := by
        obtain ⟨sn, nv, hnv⟩ := hy_single_germ D.n
        rw [← hnv, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ sn (fun _ => 0) from (germ_const sn 0).symm]
        exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      simp [le_antisymm hle hnn]⟩
  have hj := (pJ_sized (D := D) W.pos i).2.2.2
  have hk := (pK_sized (D := D) W.pos).2.2.2
  have hsum_nn : 0 ≤ hnatToReal (pJ u D.n s i) + hnatToReal (pK u D.n s) := by
    have hnn_hy : ∀ x : Hy ℕ, 0 ≤ hnatToReal x := fun x => by
      obtain ⟨sn, nv, hnv⟩ := hy_single_germ x
      rw [← hnv, hnatToReal, hyMap_germ, show (0 : Hy ℝ) = germ sn (fun _ => 0) from (germ_const sn 0).symm]
      exact germ_le_iff.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    exact add_nonneg (hnn_hy _) (hnn_hy _)
  let B : ℝ := (2 * pJScale u s i + 2 * (s * u.L ^ 2)) * max |c| 1
  obtain ⟨m, hm⟩ := exists_nat_gt B
  refine ⟨m, ?_⟩
  have h2 : max 2 |(2 : Hy ℝ)| = (2 : Hy ℝ) := by
    have hp2 : (0 : Hy ℝ) ≤ 2 := by exact_mod_cast (show (0 : ℝ) ≤ 2 by norm_num)
    rw [abs_of_nonneg hp2, max_eq_right le_rfl]
  rw [h2, abs_mul, abs_of_nonneg hsum_nn, abs_of_pos hnpos, ← std_abs]
  have hle1 : (hnatToReal (pJ u D.n s i) + hnatToReal (pK u D.n s)) * std |c| ≤
      hnatToReal D.n * std B := by
    calc (hnatToReal (pJ u D.n s i) + hnatToReal (pK u D.n s)) * std |c|
        ≤ (hnatToReal D.n * std (2 * pJScale u s i) + hnatToReal D.n * std (2 * (s * u.L ^ 2))) *
          std (max |c| 1) := by
          apply mul_le_mul (add_le_add hj hk) (std_strictMono.monotone (le_max_left _ _))
            (by rw [← std_zero]; exact std_strictMono.monotone (abs_nonneg c))
            (by
              rw [← mul_add, ← std_add]
              exact mul_nonneg hnpos.le (by
                rw [← std_zero]
                exact std_strictMono.monotone (by
                  have h1 := (pJ_sized (D := D) W.pos i).1
                  have h2' := (pK_sized (D := D) W.pos).1
                  linarith)))
      _ = hnatToReal D.n * std B := by
          rw [← mul_add, ← std_add, mul_assoc, ← std_mul]
  refine hle1.trans ?_
  rw [mul_comm (hnatToReal D.n)]
  refine mul_le_mul_of_nonneg_right ?_ hnpos.le
  rw [← std_two, ← std_pow]
  exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le))

lemma WorkshopV_raw_pure (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    (P : D.arena.Zone) (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) :
    letI := D.nf; letI := D.idx; (WorkshopV_raw W F i P a).Pure := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  exact JetsExt.mount_pure (W.both i) _

lemma WorkshopV_raw_on (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    (P : D.arena.Zone) (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) :
    letI := D.nf; letI := D.idx; OnPort (W.both i) (WorkshopV_raw W F i P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  exact JetsExt.mount_on (W.both i) _

lemma WorkshopV_raw_rat (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    {P : D.arena.Zone} (hp : letI := D.nf; letI := D.gal; (F.table i).Site P)
    (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) :
    letI := D.nf; letI := D.idx; Op.Rat D.n (WorkshopV_raw W F i P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  obtain ⟨c, hc⟩ := (F.table i).forward_tag hp a
  obtain ⟨st, jv, kv, hj, hk, hrun⟩ :=
    WorkshopV_late_jk W i hc (Eventually.of_forall (fun _ : ℕ => trivial))
  have hAt := wheel_tok_g u D.n s i hj hk
  have hM := WorkshopV_rawMat_pay (s := s) F i P a hj hk
  have htag : JetsExt.HTag (WorkshopV_rawMat (s := s) F i P a)
      ((hnatToReal (pJ u D.n s i) + hnatToReal (pK u D.n s)) * std c) := by
    refine ⟨st, _, fun r => (F.table i).forward P a (jv r) (kv r),
      fun r => ((jv r : ℝ) + (kv r : ℝ)) * c, hAt, hM, ?_, ?_⟩
    · rw [hj, hk, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, germ_add,
        show std c = germ st (fun _ => c) from (germ_const st c).symm, germ_mul]
    · exact hrun.mono fun r hr => hr.1 (kv r)
  exact JetsExt.hTag_rat htag (WorkshopV_coarse W i c) (W.both i)

lemma WorkshopV_term_rat (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (i : pIndex u) {P : D.arena.Zone} (hp : letI := D.nf; letI := D.gal; (F.table i).Site P)
    (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) :
    letI := D.nf; letI := D.idx; Op.Rat D.n (WorkshopV_term W F l S i P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  exact OpAlg.Rat.mul (OpAlg.Rat.mul (OpAlg.Good.rat (WorkshopV_bend_inv_good W l S i))
    (WorkshopV_raw_rat W F i hp a)) (OpAlg.Good.rat (WorkshopV_bend_good W l S i))

lemma WorkshopV_raw_center (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    {P : D.arena.Zone} (hp : letI := D.nf; letI := D.gal; (F.table i).Site P) :
    letI := D.nf; letI := D.idx
    letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
    WorkshopV_raw W F i P (FactoryExt.quiet F i) =
      JetsExt.mount (W.station i) (WorkshopV_shaft (s := s) F i P) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  have e : Op.ofMatrix (G := Gate) (WorkshopV_rawMat (s := s) F i P (FactoryExt.quiet F i)) =
      Op.inflate hpFst (Op.ofMatrix (G := Gate) (WorkshopV_shaft (s := s) F i P)) := by
    obtain ⟨st, jv, kv, hj, hk, hrun⟩ :=
      WorkshopV_late_jk W i (F.table i).runs (Eventually.of_forall (fun _ : ℕ => trivial))
    have hjt := j_tok_g u D.n s i hj
    have hkt := k_tok_g u D.n s hk
    have hWt := wheel_tok_g u D.n s i hj hk
    have hM := WorkshopV_rawMat_pay (s := s) F i P (FactoryExt.quiet F i) hj hk
    have hS := WorkshopV_shaft_pay_eq (s := s) F i P hj
    have hP := JetsW3.hpFst_pay_at hjt hkt
    refine OpAlg.op_eq_of_pay (OpExt.ofMatrix_pay hWt hM)
      (OpExt.inflate_pay hWt hjt hP (OpExt.ofMatrix_pay hjt hS)) ?_
    refine hrun.mono fun r ⟨hr, _⟩ => Matrix.ext fun x y => ?_
    rw [Matrix.map_apply, FactoryExt.quiet, hr.forward_still hp, Port.infM, Port.vary, Matrix.of_apply]
    rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩; simp [Port.Fiber, Port.fst]
    split_ifs <;> simp
  rw [WorkshopV_raw, JetsExt.mount_apply, JetsExt.mount_apply, e,
    ← OpAlg.inflate_subport, WorkshopV_both_fst]

lemma WorkshopV_raw_station (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    {P : D.arena.Zone} (hp : letI := D.nf; letI := D.gal; (F.table i).Site P) :
    letI := D.nf; letI := D.idx; OnPort (W.station i) (WorkshopV_raw W F i P (FactoryExt.quiet F i)) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  rw [WorkshopV_raw_center W F i hp]; exact JetsExt.mount_on (W.station i) _

lemma WorkshopV_term_zero (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.idx; WorkshopV_term W F l S i D.arena.zero.zero (FactoryExt.quiet F i) = 1 := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  have hraw1 : WorkshopV_raw W F i D.arena.zero.zero (FactoryExt.quiet F i) = 1 := by
    rw [WorkshopV_raw_center W F i (F.table i).zero, JetsExt.mount_apply]
    obtain ⟨st, jv, hj, hrun⟩ := WorkshopV_late W i (F.table i).runs
    have hjt := j_tok_g u D.n s i hj
    have hS := WorkshopV_shaft_pay_eq (s := s) F i D.arena.zero.zero hj
    obtain ⟨rf, _, _⟩ := exists_pay ((tok_payload (inferInstance : HIdx (StationV u D.n s i)).idxFin).trans
      (fint_tok_eq hjt))
    obtain ⟨rd, dA, hdA⟩ := exists_pay ((tok_payload (inferInstance : HIdx (StationV u D.n s i)).idxDec).trans
      (deceq_tok_eq (hjt.trans (g_reidx rf _).symm)))
    let r := rf.comp rd
    have h1 : Op.ofMatrix (G := Gate) (WorkshopV_shaft (s := s) F i D.arena.zero.zero) = 1 := by
      refine OpAlg.op_eq_of_pay
        (OpExt.ofMatrix_pay (hjt.trans (g_reidx r _).symm) (hS.trans (pay_reidx r _).symm))
        (OpExt.one_pay (hjt.trans (g_reidx r _).symm) hdA.symm)
        (((eventually_reidx_iff r _).mpr hrun).mono fun t ht => ?_)
      change (letI := dA t;
        ((F.table i).stem D.arena.zero.zero (jv (rf (rd t)))).map (MonoidAlgebra.single (1 : Gate)) =
        (1 : Matrix (CoordV u (pLvl u i) (jv (rf (rd t)))) (CoordV u (pLvl u i) (jv (rf (rd t)))) (MonoidAlgebra D.K Gate)))
      let dt₀ : DecidableEq (CoordV u (pLvl u i) (jv (rf (rd t)))) :=
        fun a b => instDecidableEqProd a b
      have hde : dA t = dt₀ := Subsingleton.elim _ _
      have ht' : (F.table i).Running (jv (rf (rd t))) := ht
      have hst0 : (F.table i).stem D.arena.zero.zero (jv (rf (rd t))) = 1 := ht'.stem_zero
      rw [hde]
      convert congrArg (Matrix.map · (MonoidAlgebra.single (1 : Gate))) hst0 using 1
      · refine Matrix.ext fun x y => ?_
        rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply, MonoidAlgebra.one_def]
        split_ifs <;> simp
    rw [h1, OpAlg.inflate_one]
  rw [WorkshopV_term, hraw1, mul_one, Ring.inverse_mul_cancel _ (WorkshopV_bend_unit W l S i)]

lemma WorkshopV_raw_clears (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) (σ : D.script.Br) :
    letI := D.nf; letI := D.idx
    Clears D.n (shareV u s i) (WorkshopV_raw W F i (S.z i σ) (FactoryExt.quiet F i)) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  have hz := FactoryExt.site_z F S i σ
  rw [WorkshopV_raw_center W F i hz, JetsExt.mount_apply]
  obtain ⟨st, jv, hj, hrun⟩ := WorkshopV_late W i (F.table i).runs
  have hjt := j_tok_g u D.n s i hj
  have hS := WorkshopV_shaft_pay_eq (s := s) F i (S.z i σ) hj
  have he := (pJ_sized (D := D) W.pos i).2.2.2
  obtain ⟨sn, nv, hnv⟩ := hy_single_germ D.n
  let w := st.joint sn
  let q1 := Reidx.grow (Stage.le_joint_left st sn)
  let q2 := Reidx.grow (Stage.le_joint_right st sn)
  have hjw := hj.trans (germ_reidx q1 jv).symm
  have hnw : D.n = germ w (fun r => nv (q2 r)) := hnv.symm.trans (germ_reidx q2 nv).symm
  have he_ev : ∀ᶠ r in base w, (jv (q1 r) : ℝ) ≤ (nv (q2 r) : ℝ) * (2 * pJScale u s i) := by
    rw [hjw, hnw, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ,
      show std (2 * pJScale u s i) = germ w (fun _ => 2 * pJScale u s i) from (germ_const w _).symm,
      germ_mul] at he
    exact germ_le_iff.mp he
  have htag : JetsExt.HTag (WorkshopV_shaft (s := s) F i (S.z i σ))
      (hnatToReal D.n * std (shareV u s i)) := by
    refine ⟨w, _, _, fun r => (nv (q2 r) : ℝ) * shareV u s i,
      j_tok_g u D.n s i hjw, hS.trans (pay_reidx q1 _).symm, ?_, ?_⟩
    · rw [hnw, hnatToReal, hyMap_germ,
        show std (shareV u s i) = germ w (fun _ => shareV u s i) from (germ_const w _).symm,
        germ_mul]
    · refine (((eventually_reidx_iff q1 _).mpr hrun).and he_ev).mono fun r ⟨hr, hle⟩ => ?_
      exact JetsExt.tag_mono (hr.stem_tag S i rfl σ)
        (charge_limit W.pos i (by linarith) (Nat.cast_nonneg _))
  exact JetsExt.hTag_clears htag (W.station i)

lemma WorkshopV_term_clears (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (i : pIndex u) (σ : D.script.Br) :
    letI := D.nf; letI := D.idx
    Clears D.n (shareV u s i) (WorkshopV_term W F l S i (S.z i σ) (FactoryExt.quiet F i)) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  have h1 := JetsExt.clears_free (WorkshopV_bend_inv_good W l S i) (WorkshopV_bend_inv_cost W l S i)
  have h2 := JetsExt.clears_free (WorkshopV_bend_good W l S i) (WorkshopV_bend_cost W l S i)
  exact JetsExt.clears_mono (JetsExt.clears_mul (JetsExt.clears_mul h1 (WorkshopV_raw_clears W F S i σ)) h2)
    (by linarith)

end Workshop

end JetsW3

end Conjectures.Bsd.ShaAvJetsComplete
