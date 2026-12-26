import Mathlib
import Conjectures.Bsd.ClosureStage3AxisFoundation

/-!
SPDX-License-Identifier: Apache-2.0

Ticket operations for the separated W32 posts. Based on the constructions of
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, BSD/RADCOM,
C15/Endpoint/Combine and Cat/Builder/Mirror, and the BSD desk modules
ClosureStage3AxisFoundation, ClosureMegaBackApi and ClosureP02DomChargeSpec.
The product law is used only with a unit on one side. The other side of
the tensor image is bounded by its target, with no identity law for actions.
-/
noncomputable section

namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open scoped Quaternion

variable {T : Tower} {W : Coh} {a : ℕ}

private theorem etaOne (W : Coh) [W.Here] : W.η.ob 1 = 1 := by
  have h := W.η.splits.unit_on
  rw [show W.η.splits.unit = 1 from Map.StrictMul.unit_one (F := W.η),
    ← Tensor.id_one] at h
  exact h.src.symm

/-- The existence clause only requires the two product rules. -/
theorem productsExist (T : Tower) (a : ℕ) (W : Coh) [W.Here] (gs : GaugeSpec T.E) :
    ∃ M : Mix T W a, Products M gs := by
  let M : Mix T W a :=
    { pen := fun _ =>
        { supp := ∅
          dom := Set.univ
          obj := fun _ => 1
          map := fun _ _ _ => (1 : W.C.Ob).id
          map_on := fun _ _ _ => ⟨rfl, rfl⟩ }
      act := fun _ _ _ _ => (W.η.ob 1).id
      act_typed := fun _ _ _ _ => ⟨rfl, rfl⟩ }
  refine ⟨M, ⟨rfl, ?_, ?_⟩⟩
  · intro b c Q R _ _ _
    exact (one_mul (1 : W.C.Ob)).symm
  · intro b c Q R d e m n _ _ _ _ _ _
    change (W.η.ob 1).id = (W.η.ob 1).id * (W.η.ob 1).id
    rw [etaOne, Tensor.id_one, one_mul]

private theorem botOK (a : ℕ) : (⊥ : Frame a).OK 0 := by
  refine ⟨⟨fun i hi => False.elim (Finset.notMem_empty i hi),
    Finset.disjoint_empty_left _⟩, HMat.Width.zero, ?_⟩
  intro x hx hn
  apply (hn _).elim
  apply QMat.ext
  intro i j
  exact hx.eq_zero (Finset.notMem_empty i) j

theorem unitTicket [W.Here] {gs : GaugeSpec T.E} {M : Mix T W a} (p : Products M gs) :
    Nonempty (Ticket M ⊥ 0 0) := by
  have r : W.r 1 = 1 := by
    unfold Coh.r Ob.rk
    rw [etaOne, SeedC03.Sheet.Rectangle.full_one, ProductLength.len_one]
  have d : W.d 1 = 0 := by
    have h := W.d_mul W.bundle_one 1
    rw [r, one_mul, one_mul, mul_one] at h
    linarith
  refine ⟨⟨botOK a, 1, W.bundle_one, by rw [r]; exact one_pos,
    by rw [d, zero_mul], (1 : W.C.Ob).id, ?_, Ob.epi_id _⟩⟩
  rw [p.unit]
  exact ⟨rfl, rfl⟩

private theorem postValid (i : Fin a) : (post 0 i).fr.Valid := by
  constructor
  · intro j hj
    have he : j = xi (post 0 i).idx := Finset.mem_singleton.mp hj
    rw [he]
    unfold color xi
    exact if_pos (by omega)
  · apply Finset.disjoint_left.mpr
    intro j hj hu
    simp only [post, Post.fr, Frame.unary, Frame.aux, muSupp, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_image] at hj hu
    obtain ⟨l, hl, k, _, heq⟩ := hu
    subst l
    rw [hj] at heq
    simp [xi, mu] at heq <;> omega

private theorem auxHere (p : Post a) : p.u ∈ p.fr.aux :=
  Finset.mem_biUnion.mpr ⟨p.lane, Finset.mem_singleton_self _,
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

private theorem widthRay (p : Post a) (hp : p.fr.Valid) (c : ℚ) : (p.ray c).Width p.fr.axes := by
  have hz : p.z ∈ p.fr.mark := Finset.mem_singleton_self _
  have hu : p.u ∈ p.fr.axes := Finset.mem_union_right _ (auxHere p)
  have rz := QMat.Graded.unitRow (K := Color.coeff) (c := color) p.z
  have ru := QMat.Graded.unitRow (K := Color.coeff) (c := color) p.u
  have eu : color p.u = .E := by
    unfold color Post.u mu
    exact if_pos (by omega)
  rw [hp.color_mark _ hz] at rz
  rw [eu] at ru
  apply QMat.Graded.width (rz.sub (ru.rat_smul c))
  apply (QMat.cols_unitRow (Finset.mem_union_left p.fr.aux hz)).sub
  intro i j hn
  have hc : (QMat.unitRow p.u).Cols p.fr.axes := QMat.cols_unitRow hu
  exact hc (i := i) (j := j) (fun h =>
    hn (by rw [QMat.rat_smul_apply, h, smul_zero]))

private theorem markPositive {p : Post a} {x : QCol ℕ}
    (hx : x.Rows p.fr.mark) (hn : x ≠ 0) : 0 < Quaternion.normSq (x p.z ()) := by
  have h : x p.z () ≠ 0 := by
    intro e
    apply hn
    apply QMat.ext
    intro i j
    cases j
    by_cases hi : i = p.z
    · subst i
      exact e
    · exact hx.eq_zero (fun h => hi (Finset.mem_singleton.mp h)) _
  rw [Quaternion.normSq_eq_norm_mul_self]
  exact mul_pos (norm_pos_iff.mpr h) (norm_pos_iff.mpr h)

/-- On the marker line the auxiliary coordinate vanishes. Both coordinate
    tests therefore use at most six units of the available positive width. -/
private theorem postFits (p : Post a) (hp : p.fr.Valid) (c : ℚ) (m : ℕ) (hm : 10 < m) (d : Coord) :
    p.fr.Fits ((m : ℚ) • p.ray c) (d.width p.z 2) := by
  have hw := (widthRay p hp c).rat_smul (m : ℚ)
  have wd : (d.width p.z 2).Width p.fr.mark := by
    rw [Coord.width, QMat.sq_unitRow]
    exact (HMat.Width.diagId {p.z}).rat_smul _
  have eq (x : QCol ℕ) (hx : x.Rows p.fr.mark) :
      ((m : ℚ) • p.ray c).quad x = (m : ℝ) * Quaternion.normSq (x p.z ()) := by
    have vanish : x p.u () = 0 :=
      hx.eq_zero (Finset.disjoint_right.mp hp.disj (auxHere p)) _
    rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_natCast, HMat.smul_quad, Post.ray, sq_quad,
      QMat.sub_mul, QMat.sub_apply, mulUnitRow, ← Rat.cast_smul_eq_qsmul ℝ,
      QMat.smul_mul, QMat.smul_apply, mulUnitRow, vanish, smul_zero, sub_zero]
  have large : (10 : ℝ) < m := by exact_mod_cast hm
  refine ⟨⟨hp, hw, ?_⟩, ⟨hp, hw.sub (wd.mono Finset.subset_union_left),
    ?_⟩, wd.on⟩
  · intro x hx hn
    rw [eq x hx]
    exact mul_pos (by linarith) (markPositive (p := p) hx hn)
  · intro x hx hn
    rw [HMat.sub_quad, eq x hx, Coord.width, ← Rat.cast_smul_eq_qsmul ℝ,
      HMat.smul_quad, sq_quad, mulUnitRow, ← sub_mul]
    apply mul_pos _ (markPositive (p := p) hx hn)
    cases d <;> norm_num [Coord.deg] <;> linarith

theorem axisFits (i : Fin a) (c : ℚ) (m : ℕ) (hm : 10 < m) (d : Coord) :
    (post 0 i).fr.Fits ((m : ℚ) • (post 0 i).ray c) (d.width (z i) 2) := by
  rw [← marker i]
  exact postFits _ (postValid i) c m hm d

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof

namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix

private theorem sideQuad {A : HMat ℕ} {s t u : Finset ℕ} {x : QCol ℕ}
    (ha : A.On s) (hp : A.PosDefOn t) (hd : Disjoint s u) (hx : x.Rows (t ∪ u)) :
    0 ≤ A.quad x ∧ (QMat.diagId s * x ≠ 0 → 0 < A.quad x) := by
  have rows : (QMat.diagId s * x).Rows t := by
    intro i j nz
    have hi : i ∈ s := ((QMat.rows_diagId s).mul x) nz
    rw [QMat.diagId_mul_apply, if_pos hi] at nz
    exact (Finset.mem_union.mp (hx nz)).resolve_right (Finset.disjoint_left.mp hd hi)
  have eq : A.quad (QMat.diagId s * x) = A.quad x := by
    rw [← HMat.pull_quad, ha.pull_diagId]
  rw [← eq]
  refine ⟨?_, fun hn => hp rows hn⟩
  by_cases hz : QMat.diagId s * x = 0
  · simp only [hz, HMat.quad_zero, le_refl]
  · exact (hp rows hz).le

theorem okAdd {a : ℕ} {b c : Frame a} {Q R : HMat ℕ}
    (ap : b.Apart c) (u : b.OK Q) (v : c.OK R) : (b ⊔ c).OK (Q + R) := by
  have hm : (b ⊔ c).mark = b.mark ∪ c.mark := rfl
  have hu : (b ⊔ c).aux = b.aux ∪ c.aux := by
    change muSupp (b.slots ∪ c.slots) = muSupp b.slots ∪ muSupp c.slots
    unfold muSupp
    rw [Finset.union_biUnion]
  have he : (b ⊔ c).axes = b.axes ∪ c.axes := by
    unfold Frame.axes
    rw [hm, hu]
    ext i
    simp only [Finset.mem_union, or_assoc, or_left_comm, or_comm]
  have bm : b.mark ⊆ b.axes := Finset.subset_union_left
  have cm : c.mark ⊆ c.axes := Finset.subset_union_left
  have ba : b.aux ⊆ b.axes := Finset.subset_union_right
  have ca : c.aux ⊆ c.axes := Finset.subset_union_right
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    rw [hm] at hi
    exact (Finset.mem_union.mp hi).elim (u.valid.color_mark i) (v.valid.color_mark i)
  · rw [hm, hu]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨u.valid.disj, ap.disj.mono bm ca⟩,
       Finset.disjoint_union_right.mpr ⟨ap.disj.symm.mono cm ba, v.valid.disj⟩⟩
  · rw [he]
    exact (u.width.mono Finset.subset_union_left).add (v.width.mono Finset.subset_union_right)
  · intro x hx hn
    rw [hm] at hx
    have left := sideQuad u.width.on u.pd (ap.disj.mono_right cm) hx
    have right := sideQuad v.width.on v.pd (ap.disj.symm.mono_right bm)
      (show x.Rows (c.mark ∪ b.mark) by rwa [Finset.union_comm])
    rw [HMat.add_quad]
    by_cases hz : QMat.diagId b.axes * x = 0
    · refine add_pos_of_nonneg_of_pos left.1 (right.2 ?_)
      intro hw
      have hs : x.Rows (b.axes ∪ c.axes) := hx.mono (Finset.union_subset_union bm cm)
      have splitEq : QMat.diagId (b.axes ∪ c.axes) = QMat.diagId b.axes + QMat.diagId c.axes :=
        congrArg (fun A : HMat ℕ => A.mat) (HMat.diagId_union ap.disj)
      have eq := hs.diagId_mul
      rw [splitEq, QMat.add_mul, hz, hw, add_zero] at eq
      exact hn eq.symm
    · exact add_pos_of_pos_of_nonneg (left.2 hz) right.1

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof

namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Sheet
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open ClosureP02DomChargeSpecAux

/- Build the mirror laws from the opposite-sheet construction, as in
   WavebC14BackRules (Apache-2.0). -/
private theorem ticketBack : BackAPI := by
  have hm : MirrorExists := by
    constructor
    intro C
    obtain ⟨D, ob, arr, perp, orth, h⟩ := WavebC14BackRulesAux.mirrorBase C
    exact ⟨⟨D, ob, arr, perp, orth⟩,
      { arr_on := h.arr_on
        ob_zero := h.ob_zero
        ob_plus := h.ob_plus
        arr_id := h.arr_id
        arr_comp := h.arr_comp
        arr_add := h.arr_add
        arr_fst := h.arr_fst
        arr_snd := h.arr_snd
        perp_le := h.perp_le
        orth_le := h.orth_le
        perp_orth := h.perp_orth
        orth_perp := h.orth_perp
        perp_anti := h.perp_anti
        orth_anti := h.orth_anti
        perp_comap := h.perp_comap }⟩
  exact @Conjectures.Bsd.ClosureMegaBackApi hm

private theorem dualLength {W : Coh} {A : W.C.Ob} {U : (Back W.G).Cut}
    (reg : Coh.Regular W A U) :
    len U = W.r A - len (obOrth (W.η.ob A) U) := by
  have e : obPerp (W.η.ob A) (obOrth (W.η.ob A) U) = U :=
    ((ticketBack.laws W.G).perp_orth (W.η.ob A) U).trans (inf_eq_left.mpr reg.le)
  have h : len (obPerp (W.η.ob A) (obOrth (W.η.ob A) U)) =
      W.r A - len (obOrth (W.η.ob A) U) :=
    (ticketBack.laws W.G).len_perp reg.reg.le
  rwa [e] at h

/-- Quotient by the saturated annihilator. Its generic kernel contains
    every image whose transpose kills the prescribed dual cut. -/
private theorem axisProjection {W : Coh} {A : W.C.Ob} {U : (Back W.G).Cut}
    (reg : Coh.Regular W A U) :
    ∃ (B : W.C.Ob) (p : W.C.Arr), W.Bundle B ∧ Arr.On p A B ∧ p.Epi ∧
      W.r B = len U ∧ W.d B = Coh.cost W A U ∧
      ∀ f : W.G.Arr, f.tgt = W.η.ob A → U ≤ (arrBack f).ker →
        f.im ≤ (W.η.arr p).ker := by
  let K := obOrth (W.η.ob A) U
  let S := W.sat A K
  obtain ⟨hs, he⟩ : W.Saturated A S ∧ W.η.cut S = K := sat_spec reg.reg
  refine ⟨A.quot S, A.proj S, hs.bundle, A.proj_on S, A.epi_proj S, ?_, ?_, ?_⟩
  · have q := phi_quot (fun V => len (W.η.cut V)) (rho_map W.η) A S hs.le
    rw [rho_full, rho_full, he] at q
    exact (eq_sub_of_add_eq q).trans (dualLength reg).symm
  · exact W.charge.obj_quot A S hs.le
  · intro f tgt h
    have hf : obOrth f.tgt (arrBack f).ker = f.im :=
      (ticketBack.laws W.G).toLaws.orth_ker f
    rw [tgt] at hf
    have hk : (W.η.arr (A.proj S)).ker = K := by
      rw [← cut_ker W.η, Ob.ker_proj hs.le, he]
    rw [hk, ← hf]
    exact (ticketBack.laws W.G).orth_anti (W.η.ob A) h

theorem axisTicket {T : Tower} {a : ℕ} {W : Coh} [W.Here]
    {gs : GaugeSpec T.E} {M : Mix T W a}
    (tests : TestAdmissible a gs) (i : Fin a) (R : ℝ) (c : ℚ)
    (x : Coord → Option KB) (m : ℕ) (rat : ∀ d, RationalLabel (x d))
    (fits : ∀ d : Coord, (post 0 i).fr.Fits ((m : ℚ) • (post 0 i).ray c)
      (d.width (z i) 2)) (cut : CutAt gs M i R c x m) :
    ∃ t : Ticket M (post 0 i).fr ((m : ℚ) • (post 0 i).ray c) (R * m),
      ∀ d : Coord, t.Support gs (d.width (z i) 2) (d.ell T.E gs (z i) (x d) 2) := by
  obtain ⟨U, reg, ne, bound, testsKer⟩ := cut
  obtain ⟨B, p, bundle, onP, epi, rank, degree, kill⟩ := axisProjection reg
  have pos : 0 < W.r B := by
    have h := Ranked.strict (bot_lt_iff_ne_bot.mpr ne)
    rw [Cut.len_bot] at h
    exact rank.symm ▸ h
  have low : W.d B ≤ R * m * W.r B := by
    rw [degree, rank]
    exact bound
  refine ⟨⟨(fits .X).ok, B, bundle, pos, low, p, onP, epi⟩, ?_⟩
  intro d
  refine ⟨fits d, tests i d (x d) (rat d), ?_⟩
  apply kill
  · exact (M.act_typed _ _ _ _).tgt
  · simpa only [Mix.test, Mix.short, marker] using testsKer d

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof

namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult

variable {a : ℕ} {b c : Frame a} {Q R d : HMat ℕ}

private theorem fitsZero (u : b.OK Q) : b.Fits Q 0 :=
  ⟨u, by rw [sub_zero]; exact u, HMat.on_zero _⟩

private theorem fitsLeft (ap : b.Apart c) (u : b.Fits Q d) (v : c.OK R) :
    (b ⊔ c).Fits (Q + R) d := by
  refine ⟨okAdd ap u.ok v, ?_, u.onMark.mono (le_sup_left : b ≤ b ⊔ c).1⟩
  rw [show Q + R - d = Q - d + R by abel]
  exact okAdd ap u.sub v

private theorem fitsRight (ap : b.Apart c) (u : b.OK Q) (v : c.Fits R d) :
    (b ⊔ c).Fits (Q + R) d := by
  refine ⟨okAdd ap u v.ok, ?_, v.onMark.mono (le_sup_right : c ≤ b ⊔ c).1⟩
  rw [show Q + R - d = Q + (R - d) by abel]
  exact okAdd ap u v.sub

private theorem tensorKill {C : SeedC03.Sheet} [C.Tensor] [C.Rectangle]
    {f g p q : C.Arr} (hf : f.tgt = p.src) (hg : g.tgt = q.src)
    (k : f.im ≤ p.ker ∨ g.im ≤ q.ker) : (f * g).im ≤ (p * q).ker := by
  have left : f.im ≤ p.src.full := by rw [← hf]; exact f.im_le_full
  have right : g.im ≤ q.src.full := by rw [← hg]; exact g.im_le_full
  have both : (f * g).im ≤ (p * q).src.full := by
    rw [Tensor.src_mul, ← hf, ← hg, ← Tensor.tgt_mul]
    exact (f * g).im_le_full
  apply (Arr.map_eq_bot_iff both).mp
  rw [Arr.im_mul, SeedC03.Sheet.Rectangle.map_mul left right]
  rcases k with h | h
  · rw [(Arr.map_eq_bot_iff left).mpr h, SeedC03.Sheet.Rectangle.bot_mul]
  · rw [(Arr.map_eq_bot_iff right).mpr h, SeedC03.Sheet.Rectangle.mul_bot]

variable {T : Tower} {W : Coh} {gs : GaugeSpec T.E} {M : Mix T W a}

private theorem multTarget {h : ℝ} (t : Ticket M b Q h) (d : HMat ℕ) (m : LitMult T.E) :
    (M.mult b Q d m).tgt = (W.η.arr t.p).src := by
  rw [W.η.src_arr, t.on.src]
  exact (M.act_typed b (Q - d) Q m).tgt

theorem tensor [W.Here] (prod : Products M gs) (one : Adm gs 0 1)
    {b c : Frame a} {Q R : HMat ℕ} {h h' : ℝ}
    (t : Ticket M b Q h) (t' : Ticket M c R h') (ap : b.Apart c) :
    ∃ u : Ticket M (b ⊔ c) (Q + R) (h + h'),
      (∀ d l, t.Support gs d l → u.Support gs d l) ∧
      (∀ d l, t'.Support gs d l → u.Support gs d l) := by
  have rank : W.r (t.B * t'.B) = W.r t.B * W.r t'.B := by
    unfold SeedC03.Coh.r
    rw [etaObjMul, Ob.rk_mul]
  have low : W.d (t.B * t'.B) ≤ (h + h') * W.r (t.B * t'.B) := by
    rw [W.d_mul t.bundle, rank]
    linarith only [mul_le_mul_of_nonneg_left t'.low t.pos.le,
      mul_le_mul_of_nonneg_right t.low t'.pos.le]
  have typed : (t.p * t'.p).On (M.obj (b ⊔ c) (Q + R)) (t.B * t'.B) := by
    constructor
    · rw [Tensor.src_mul, t.on.src, t'.on.src, prod.obj_add ap t.ok t'.ok]
    · rw [Tensor.tgt_mul, t.on.tgt, t'.on.tgt]
  have surj : (t.p * t'.p).Epi := by
    change (t.p * t'.p).im = (t.p * t'.p).tgt.full
    rw [Arr.im_mul, t.epi.im, t'.epi.im, Tensor.tgt_mul, SeedC03.Sheet.Rectangle.full_mul]
  let u : Ticket M (b ⊔ c) (Q + R) (h + h') :=
    ⟨okAdd ap t.ok t'.ok, t.B * t'.B, t.bundle.mul t'.bundle,
      by rw [rank]; exact mul_pos t.pos t'.pos, low, t.p * t'.p, typed, surj⟩
  refine ⟨u, ?_, ?_⟩
  · intro d m hs
    refine ⟨fitsLeft ap hs.fits t'.ok, hs.adm, ?_⟩
    have eq := prod.mult ap hs.fits (fitsZero t'.ok) hs.adm one (Or.inr rfl)
    rw [add_zero, mul_one] at eq
    change (M.mult (b ⊔ c) (Q + R) d m).im ≤ (W.η.arr (t.p * t'.p)).ker
    rw [eq, etaArrMul]
    exact tensorKill (multTarget t d m) (multTarget t' 0 1) (Or.inl hs.kill)
  · intro d m hs
    refine ⟨fitsRight ap t.ok hs.fits, hs.adm, ?_⟩
    have eq := prod.mult ap (fitsZero t.ok) hs.fits one hs.adm (Or.inl rfl)
    rw [zero_add, one_mul] at eq
    change (M.mult (b ⊔ c) (Q + R) d m).im ≤ (W.η.arr (t.p * t'.p)).ker
    rw [eq, etaArrMul]
    exact tensorKill (multTarget t 0 1) (multTarget t' d m) (Or.inr hs.kill)

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof
end

open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketProof in
theorem Conjectures.Bsd.Stage3AxisTicketsL3 : (Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.TicketTask) := by
  intro T a W inst gs
  refine ⟨productsExist T a W gs, ?_⟩
  intro M prod one tests
  refine ⟨unitTicket prod, ?_, ?_⟩
  · intro i R c x m rat hm cut
    exact axisTicket tests i R c x m rat (axisFits i c m hm) cut
  · intro b b' A A' h h' t t' ap
    exact tensor prod one t t' ap
