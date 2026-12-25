import Conjectures.Bsd.ShaAvJetsComplete.M12eDriveTurn

/-!
Path comparisons over the coefficient field (`Compare`), lifting auxiliary
matrices (`Extras`), comparing paths to centers (`Legs`), and combining path
comparisons for individual transfers (`Walk`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/{Compare,Extras,Legs,Walk}.lean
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

/-! ## `Compare`: path comparisons over the coefficient field -/

lemma Copy_nonzero {K : Amb} {ι : Type} {M : Matrix ι ι K} {N : Matrix ι ι ℂ}
    (h : Copy M N) {x y} (hne : M x y ≠ 0) : N x y ≠ 0 :=
  fun he => hne (Subtype.ext ((h x y).trans he))

private lemma Copy_sub {K : Amb} {ι : Type} {A A' : Matrix ι ι K} {B B' : Matrix ι ι ℂ}
    (ha : Copy A B) (hb : Copy A' B') : Copy (A - A') (B - B') := fun x y => by
  simp [Matrix.sub_apply, ha x y, hb x y]

private lemma Copy_mul {K : Amb} {ι : Type} [Fintype ι] {A A' : Matrix ι ι K} {B B' : Matrix ι ι ℂ}
    (ha : Copy A B) (hb : Copy A' B') : Copy (A * A') (B * B') := fun x y => by
  simp only [Matrix.mul_apply, IntermediateField.coe_sum, IntermediateField.coe_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [ha x j, hb j y]

private lemma Copy_rank_le {K : Amb} {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} {B : Matrix ι ι ℂ} (h : Copy A B) : A.rank ≤ B.rank := by
  let f : K →+* ℂ := K.val.toRingHom
  have hB : B = f.mapMatrix A := h.map_eq.symm
  rw [hB, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range A.col)
  have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range A.col) hs_sub
  letI := hs_fin.fintype
  have hcard : Fintype.card s = Module.finrank K ↥(Submodule.span K (Set.range A.col)) := by
    rw [← hs_span, ← Set.toFinset_card]; exact (finrank_span_set_eq_card hs_li).symm
  rw [← hcard]
  choose c hc using fun x : s => hs_sub x.2
  let M : Matrix ι s K := Matrix.of (fun i x => A i (c x))
  have hM_inj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum : ∑ x : s, v x • (x : ι → K) = 0 := by
      ext i
      have hi := congrFun hv i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [show (∑ x : s, v x * (x : ι → K) i) = ∑ x : s, A i (c x) * v x from
        Finset.sum_congr rfl fun x _ => by
          have := congrFun (hc x) i
          simp only [Matrix.col_apply] at this
          rw [← this, mul_comm]]
      exact congrArg (fun z : K => (z : ℂ)) hi
    exact funext (Fintype.linearIndependent_iff.mp hs_li v hsum)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin
    (LinearMap.ker_eq_bot.mpr hM_inj)
  let L : Matrix s ι K := LinearMap.toMatrix' g
  have hLM : L * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact hg
  have hLM_C : L.map f * M.map f = 1 := by
    ext x y
    have := congrArg f (congrFun (congrFun hLM x) y)
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at this ⊢
    by_cases hxy : x = y
    · subst hxy; simpa using this
    · simpa [hxy] using this
  have hli_C : LinearIndependent ℂ (fun x : s => (f.mapMatrix A).col (c x)) := by
    refine Fintype.linearIndependent_iff.mpr fun v hv => ?_
    have hMv : (M.map f).mulVec v = 0 := by
      ext i
      have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M, Matrix.of_apply,
        Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, RingHom.mapMatrix_apply] at hi ⊢
      simpa [mul_comm] using hi
    have hv0 : v = 0 := by
      calc v = (1 : Matrix s s ℂ).mulVec v := by simp
        _ = (L.map f * M.map f).mulVec v := by rw [hLM_C]
        _ = (L.map f).mulVec ((M.map f).mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMv, Matrix.mulVec_zero]
    exact congrFun hv0
  have hle := hli_C.fintype_card_le_finrank
  have hsub : Submodule.span ℂ (Set.range (fun x : s => (f.mapMatrix A).col (c x))) ≤
      Submodule.span ℂ (Set.range (f.mapMatrix A).col) :=
    Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨c x, rfl⟩)
  calc Fintype.card s
      = Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (fun x : s => (f.mapMatrix A).col (c x)))) :=
        (finrank_span_eq_card hli_C).symm
    _ ≤ Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (f.mapMatrix A).col)) :=
        Submodule.finrank_mono hsub

lemma Tag_pairwise {K : Amb} {ι : Type} {M N P : Matrix ι ι K} {a b : ℝ}
    (hm : Tag M a) (hn : Tag N b)
    (h : ∀ x y, ∃ z, P x y = M x z * N z y) : Tag P (a + b) := by
  obtain ⟨f, hf, h0, ha, hm⟩ := hm
  obtain ⟨g, hg, h1, hb, hn⟩ := hn
  refine ⟨_, Gr.wf_add hf hg, fun w => add_nonneg (h0 w) (h1 w), ?_, fun w x y => ?_⟩
  · rw [Gr.asum_add]
    exact add_le_add ha hb
  · obtain ⟨z, hz⟩ := h x y
    rw [hz, IntermediateField.coe_mul, map_mul, Real.exp_add]
    exact mul_le_mul (hm w x z) (hn w z y) ((w.v).nonneg _) (Real.exp_nonneg _)

namespace RawExt

variable {u : ParamV} {K : Amb} {d j k : ℕ} [NeZero d]

abbrev LeafMatV (u : ParamV) (d j k : ℕ) (R : Type) :=
  Matrix (Raw.LeafV u d j k) (Raw.LeafV u d j k) R

def Edge (x y : Raw.LeafV u d j k) : Prop := x.1.1 = y.1.1 ∧ x.2 ≤ y.2

structure Trim (b : ℝ) (M : LeafMatV u d j k K) : Prop where
  tag : Tag M b
  unit : IsUnit M
  edge : ∀ x y, M x y ≠ 0 → Edge x y

lemma Margin_trim [NumberField K] [IsGalois ℚ K] {M : LeafMatV u d j k ℂ} {b : ℝ} (h : Raw.Margin K M b) :
    Trim b (copy K M) :=
  let hc := copy_of_mem h.based
  ⟨h.cost.tag hc, hc.unit h.unit, fun _ _ hne => h.edge _ _ (Copy_nonzero hc hne)⟩

lemma Trim_scale_left {M N : LeafMatV u d j k K} {a b : ℝ}
    (h : Trim a M) (g : Raw.Scaling b N) : Trim (a + b) (N * M) := by
  have e (x y) : (N * M) x y = N x x * M x y := by
    nth_rw 1 [← g.diag.diagonal_diag]
    exact Matrix.diagonal_mul _ _ _ _
  rw [show a + b = b + a by ring]
  exact ⟨Tag_pairwise g.tag h.tag (fun x y => ⟨x, e x y⟩),
    g.unit.mul h.unit, fun x y hne => h.edge x y (right_ne_zero_of_mul ((e x y) ▸ hne))⟩

lemma Trim_scale_right {M N : LeafMatV u d j k K} {a b : ℝ}
    (h : Trim a M) (g : Raw.Scaling b N) : Trim (a + b) (M * N) := by
  have e (x y) : (M * N) x y = M x y * N y y := by
    nth_rw 1 [← g.diag.diagonal_diag]
    exact Matrix.mul_diagonal _ _ _ _
  exact ⟨Tag_pairwise h.tag g.tag (fun x y => ⟨y, e x y⟩),
    h.unit.mul g.unit, fun x y hne => h.edge x y (left_ne_zero_of_mul ((e x y) ▸ hne))⟩

variable [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}

lemma Table_overlap (T : Raw.Table A d) {z : A.Zone}
    (hd : d = pdF u) (hz : T.Site z) (a : T.Path) :
    ∃ c : ℝ, ∀ᶠ (j : ℕ) in atTop, ∀ k, ∃ M : LeafMatV u d j k K,
      Tag M (((j : ℝ) + k) * c) ∧
      (∀ x y, M x y ≠ 0 →
        Edge x y ∧ y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) ∧
      ∀ x y, (T.forward z a j k - M * T.forward z T.still j k) x y ≠ 0 →
        j + x.2.val ≤ x.1.2.2.val + y.2.val := by
  obtain ⟨c, h⟩ := T.solid.overlap hd z hz a
  refine ⟨c, ?_⟩
  filter_upwards [T.runs, h] with j hj h k
  obtain ⟨N, hb, hc, hedge, herr⟩ := h k
  have ht := copy_of_mem hb
  refine ⟨_, hc.tag ht, fun x y ne => ?_, fun x y ne => ?_⟩
  · rcases hedge x y (Copy_nonzero ht ne) with rfl | ⟨he, hlt, hwt⟩
    · exact ⟨⟨rfl, le_rfl⟩, le_rfl⟩
    · refine ⟨⟨he, hlt.le⟩, ?_⟩
      simp only [Raw.board] at hwt
      exact_mod_cast hwt
  · have e : Copy (T.forward z a j k - copy K N * T.forward z T.still j k)
        ((T.packet j).forward z a k - N * (T.packet j).forward z T.still k) :=
      Copy_sub (hj.forward_copy hz a k) (Copy_mul ht (hj.forward_copy hz T.still k))
    have hwt := (herr x y (Copy_nonzero e ne)).2
    simp only [Raw.board] at hwt
    exact_mod_cast hwt

lemma Table_endpoint (T : Raw.Table A d) (hd : d = u.D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ bad : Finset (CoordV u d j),
      (bad.card : ℝ) ≤ ε * Fintype.card (CoordV u d j) ∧
      ∀ t x y, y ∉ bad → T.stem (T.tor t) j x y ≠ 0 →
        y.1.val = x.1.val + (A.iso t).val := by
  filter_upwards [T.runs, T.perm hd ε hε] with j hj h
  obtain ⟨bad, hb, h⟩ := h
  exact ⟨bad, hb, fun t x y hy ne => h t x y hy (Copy_nonzero (hj.stem_copy (T.site_tor t)) ne)⟩

def Table_Link (T : Raw.Table A d) (J : ArchKitV A) (z : A.Zone) (a b : T.Path)
    (e : Fin u.dim) (c : ℝ) (j : ℕ) : Prop :=
  ∀ k, ∃ L R : LeafMatV u d j k K,
    Trim (((j : ℝ) + k) * c) L ∧ Trim (((j : ℝ) + k) * c) R ∧
    ((T.forward z b j k - L * J.formal d j k e * R * T.forward z a j k).rank : ℝ)
      ≤ (1 / u.P ^ (20 * Param.A)) * Fintype.card (Raw.LeafV u d j k)

lemma Table_walk (T : Raw.Table A d) {z : A.Zone}
    (hd : d = u.D) {J : ArchKitV A} (hJ : Raw.Calibrated T J)
    (hz : T.Site z) (a : T.Path) :
    ∃ b : ℕ → T.Path, b 0 = T.still ∧ b (2 * u.dim) = a ∧
      ∀ i < 2 * u.dim, b i = b (i + 1) ∨ ∃ e c,
        ∀ᶠ j in atTop, Table_Link T J z (b i) (b (i + 1)) e c j := by
  obtain ⟨b, b0, bn, h⟩ := T.solid.walk hd z hz a
  refine ⟨b, b0, bn, fun i hi => ?_⟩
  rcases h i hi with h | ⟨e, c, h⟩
  · exact .inl h
  · obtain ⟨c', hJ⟩ := hJ.formal hd
    right
    refine ⟨e, c + c', ?_⟩
    filter_upwards [T.runs, h, hJ] with j hj h hJ k
    obtain ⟨L, R, hL, hR, h⟩ := h k
    obtain ⟨U, V, hU, hV, hJ⟩ := hJ k e
    rw [mul_add]
    refine ⟨_, _, Trim_scale_right (Margin_trim hL) hU, Trim_scale_left (Margin_trim hR) hV, ?_⟩
    have hc_eq : Copy
        (T.forward z (b (i + 1)) j k -
          copy K L * U * J.formal d j k e * (V * copy K R) * T.forward z (b i) j k)
        ((T.packet j).forward z (b (i + 1)) k -
          L * (T.packet j).forward A.zero.zero (T.axis e) k * R * (T.packet j).forward z (b i) k) := by
      have hmul : copy K L * U * J.formal d j k e * (V * copy K R) =
          copy K L * T.forward A.zero.zero (T.axis e) j k * copy K R := by
        rw [hJ]; simp only [mul_assoc]
      rw [hmul]
      exact Copy_sub (hj.forward_copy hz _ _)
        (Copy_mul (Copy_mul (Copy_mul (copy_of_mem hL.based) (hj.forward_copy T.zero _ _))
          (copy_of_mem hR.based)) (hj.forward_copy hz _ _))
    exact (by exact_mod_cast Copy_rank_le hc_eq : (_ : ℝ) ≤ _).trans h

end RawExt

/-! ## `Extras`: lifting auxiliary matrices from finite comparisons -/

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}

section WorkshopBody

local instance (D : ActDataV u) : NumberField D.K := D.nf
local instance (D : ActDataV u) : IsGalois ℚ D.K := D.gal
local instance (D : ActDataV u) : HIdx D.S := D.idx
local instance (D : ActDataV u) : Nonempty D.S := D.ne
local instance (D : ActDataV u) : Fits D.S D.n := D.fits
local instance (D : ActDataV u) (s : ℝ) (i : pIndex u) : HIdx (StationV u D.n s i) :=
  hidxStation u D.n s i
local instance (D : ActDataV u) (s : ℝ) : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
local instance (D : ActDataV u) (s : ℝ) (i : pIndex u) : HIdx (WheelIdx D s i) :=
  hidxBoth u D.n s i

def hidxPool (u : ParamV) (n : Hy ℕ) (s : ℝ) : HIdx (PoolV u n s) := by
  let sn := g_surj ℕ (germEquiv ℕ n)
  let s0 := sn.choose; let nv := sn.choose_spec.choose
  have hn : GermKit.g s0 nv = germEquiv ℕ n := sn.choose_spec.choose_spec
  have hPool : (PoolV u n s).token = GermKit.g s0 (fun k => PoolStdV u (nv k) s) := by
    rw [PoolV, Obj.token_ofToken, ← hn]; rfl
  have hF : (FintObj (PoolV u n s)).token =
      GermKit.g s0 (fun k => Fintype (PoolStdV u (nv k) s)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hPool]; exact G.map_g ..
  have hD : (DecEqObj (PoolV u n s)).token =
      GermKit.g s0 (fun k => DecidableEq (PoolStdV u (nv k) s)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hPool]; exact G.map_g ..
  let fv : ∀ k, Fintype (PoolStdV u (nv k) s) := fun k => by
    unfold PoolStdV RelayV; infer_instance
  let dv : ∀ k, DecidableEq (PoolStdV u (nv k) s) := fun k => Classical.decEq _
  exact ⟨fromPayload _ (pay s0 fv) ((tok_pay ..).trans hF.symm),
    fromPayload _ (pay s0 dv) ((tok_pay ..).trans hD.symm)⟩

local instance (D : ActDataV u) (s : ℝ) : HIdx (PoolV u D.n s) := hidxPool u D.n s
local instance (D : ActDataV u) (s : ℝ) : HIdx (ProdObj (PoolV u D.n s) (ProbeV u D.n s)) :=
  hidxProd (hidxPool u D.n s) (hidxProbe u D.n s)

def short {A : Obj.{0}} [HIdx A] (ε : ℝ) {K : Type} [Field K] (B : HMatrix A A K) : Prop :=
  ∃ (st : Stage) (α : Sample → Type) (fA : ∀ k, Fintype (α k)) (dA : ∀ k, DecidableEq (α k))
    (mv : ∀ k, Matrix (α k) (α k) K),
    A.token = GermKit.g st α ∧
    payload (inferInstance : HIdx A).idxFin = pay st fA ∧
    payload (inferInstance : HIdx A).idxDec = pay st dA ∧
    payload B = pay st mv ∧
    ∀ᶠ k in base st, letI := fA k; letI := dA k;
      ((mv k).rank : ℝ) ≤ ε * (Fintype.card (α k) : ℝ)

lemma WorkshopV_mount_rank (W : WorkshopV D s) {A : Obj.{0}} [HIdx A]
    (p : HP D.S A) {B : HMatrix A A D.K} {ε : ℝ}
    (h : short ε B) (hε : 0 ≤ ε) :
    (JetsExt.mount p B).rank ≤ ε := by
  haveI : Nonempty A := ⟨p Classical.ofNonempty⟩
  rw [JetsExt.mount_apply, OpAlg.rank_inflate]
  obtain ⟨st, α, fA, dA, mv, hAt, hfA, hdA, hB, hbd⟩ := h
  refine (HasSt.le (OpAlg.rank_hasSt (Op.ofMatrix (G := Gate) B)) (HasSt.of_std ε)).mpr ?_
  have hr : (Op.ofMatrix (G := Gate) B).rawRank =
      germ st (fun k => letI := fA k; letI := dA k;
        ((mv k).map (fun x => (MonoidAlgebra.single (1 : Gate) x).coeff 1)).rank) :=
    OpExt.rawRank_eq_pay hAt hfA (OpExt.ofMatrix_pay hAt hB)
  have hc : hcard A = germ st (fun k => letI := fA k; Fintype.card (α k)) := by
    unfold hcard; rw [hAt]
    change germ st (fun k => Nat.card (α k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fA k; exact Nat.card_eq_fintype_card)
  have hle : hnatToReal (Op.ofMatrix (G := Gate) B).rawRank / hnatToReal (hcard A) ≤ std ε := by
    rw [hr, hc, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, germ_div,
      show std ε = germ st (fun _ => ε) from (germ_const st ε).symm]
    refine germ_le_iff.mpr (hbd.mono fun k hk => ?_)
    letI := fA k; letI := dA k
    have he : (mv k).map (fun x => (MonoidAlgebra.single (1 : Gate) x).coeff 1) = mv k := by
      ext i j; simp [MonoidAlgebra.coeff_single]
    rw [he]
    by_cases hz : Fintype.card (α k) = 0
    · simp [hz, hε]
    · exact (div_le_iff₀ (by positivity)).mpr hk
  intro ⟨m, hm⟩
  rw [max_eq_right (sub_nonpos.mpr hle), abs_zero, mul_zero, abs_one] at hm
  norm_num at hm

lemma WorkshopV_turn_low (W : WorkshopV D s) (l : LayoutV u M)
    (S : SwitchV D.arena M) (i : pIndex u)
    {A : Obj.{0}} [HIdx A] (p : HP D.S A) {B : HMatrix A A D.K}
    (h : short (tinyV u) B)
    (r : Op.Rat D.n (JetsExt.mount p B)) :
    Low D.n (tinyV u) (WorkshopV_turn W l S i (JetsExt.mount p B)) := by
  have hP1 : (1 : ℝ) ≤ u.P := ArchExt.one_le_P u
  have hε : 0 ≤ tinyV u := by
    unfold tinyV
    generalize u.P = Pv at hP1 ⊢
    exact div_nonneg zero_le_one (pow_nonneg (lt_of_lt_of_le zero_lt_one hP1).le _)
  exact ⟨Ring.inverse (WorkshopV_bend W l S i), JetsExt.mount p B, WorkshopV_bend W l S i,
    OpAlg.Good.rat (WorkshopV_bend_inv_good W l S i), r,
    OpAlg.Good.rat (WorkshopV_bend_good W l S i),
    JetsExt.mount_pure p B, WorkshopV_mount_rank W p h hε, rfl⟩

lemma WorkshopV_mount_plain (W : WorkshopV D s) {A : Obj.{0}} [HIdx A]
    (p : HP D.S A) {B : HMatrix A A D.K} {a : Hy ℝ}
    (h : JetsExt.HTag B a)
    (hu : ∃ (st : Stage) (α : Sample → Type) (fA : ∀ k, Fintype (α k)) (dA : ∀ k, DecidableEq (α k))
      (mv : ∀ k, Matrix (α k) (α k) D.K),
      A.token = GermKit.g st α ∧
      payload (inferInstance : HIdx A).idxFin = pay st fA ∧
      payload (inferInstance : HIdx A).idxDec = pay st dA ∧
      payload B = pay st mv ∧
      ∀ᶠ k in base st, letI := fA k; letI := dA k; IsUnit (mv k))
    (ha : Grow 2 a (hnatToReal D.n)) :
    Plain D.n p (JetsExt.mount p B) := by
  refine ⟨JetsExt.mount_on p B, JetsExt.mount_pure p B, JetsExt.hTag_rat h ha p, ?_⟩
  obtain ⟨st, α, fA, dA, mv, hAt, hfA, hdA, hB, hunit⟩ := hu
  let yv : ∀ k, Matrix (α k) (α k) D.K := fun k =>
    letI := fA k; letI := dA k; Ring.inverse (mv k)
  have hM : (HMatrix A A D.K).token = GermKit.g st (fun k => Matrix (α k) (α k) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hAt]; rfl
  let Y : HMatrix A A D.K := fromPayload _ (pay st yv) ((tok_pay ..).trans hM.symm)
  have hY : payload Y = pay st yv := payload_fromPayload' _ _
  have hmul : ∀ (U V : HMatrix A A D.K) (uv vv : ∀ k, Matrix (α k) (α k) D.K),
      payload U = pay st uv → payload V = pay st vv →
      (∀ᶠ k in base st, letI := fA k; letI := dA k; uv k * vv k = 1) →
      JetsExt.mount p U * JetsExt.mount p V = 1 := by
    intro U V uv vv hU hV he
    rw [JetsExt.mount_apply, JetsExt.mount_apply, ← OpAlg.inflate_mul]
    have hUV : Op.ofMatrix (G := Gate) U * Op.ofMatrix (G := Gate) V = 1 :=
      OpAlg.op_eq_of_pay
        (OpExt.mul_pay hAt hfA hdA (OpExt.ofMatrix_pay hAt hU) (OpExt.ofMatrix_pay hAt hV))
        (OpExt.one_pay hAt hdA) (he.mono fun k hk => by
          letI := fA k; letI := dA k
          exact (ofMatrix_mul_single (uv k) (vv k)).trans
            (by rw [hk]; ext x y; simp [Matrix.one_apply, MonoidAlgebra.one_def]; split_ifs <;> simp))
    rw [hUV, OpAlg.inflate_one]
  exact ⟨⟨JetsExt.mount p B, JetsExt.mount p Y,
    hmul B Y mv yv hB hY (hunit.mono fun k hk => by
      letI := fA k; letI := dA k; exact Ring.mul_inverse_cancel _ hk),
    hmul Y B yv mv hY hB (hunit.mono fun k hk => by
      letI := fA k; letI := dA k; exact Ring.inverse_mul_cancel _ hk)⟩, rfl⟩

private lemma hp_ext_of_pay {S A : Obj.{0}} {p q : HP S A}
    {st : Stage} {α β : Sample → Type}
    (hS : S.token = GermKit.g st α) (hA : A.token = GermKit.g st β)
    {pv qv : ∀ k, Port (α k) (β k)}
    (hp : payload p = pay st pv) (hq : payload q = pay st qv)
    (he : ∀ᶠ k in base st, pv k = qv k) : p = q :=
  (HP S A).store.injective (Subtype.ext (hp.trans ((geq.mpr (he.mono fun k hk => by
    dsimp only; rw [hk])).trans hq.symm)))

lemma WorkshopV_both_on (W : WorkshopV D s) (i : pIndex u)
    (B : HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K) :
    OnPort W.port (JetsExt.mount (W.both i) B) := by
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  let P0 := ProdObj (PoolV u D.n s) (ProbeV u D.n s)
  let q1 : HP P0 (StationV u D.n s i) := hpSub hpFst (PoolV.port u D.n s i)
  let q2 : HP P0 (ProbeV u D.n s) := hpSnd
  have ho : hpOrth q1 q2 := hpOrth_sub_left hpFst_orth_snd (PoolV.port u D.n s i)
  let q' : HP P0 (WheelIdx D s i) := hpPair q1 q2 ho
  have hsub_eq : W.both i = hpSub W.port q' := by
    let s0 := (support D.S.token).joint
      ((support (PoolV u D.n s).token).joint
        ((support (ProbeV u D.n s).token).joint (support (StationV u D.n s i).token)))
    obtain ⟨α, hα⟩ := support_le (d := D.S.token) (j := s0) (Stage.le_joint_left ..)
    obtain ⟨β, hβ⟩ := support_le (d := (PoolV u D.n s).token) (j := s0)
      ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
    obtain ⟨γ, hγ⟩ := support_le (d := (ProbeV u D.n s).token) (j := s0)
      ((Stage.le_joint_left ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))
    obtain ⟨δ, hδ⟩ := support_le (d := (StationV u D.n s i).token) (j := s0)
      ((Stage.le_joint_right ..).trans ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..)))
    have hP0 : (ProdObj (PoolV u D.n s) (ProbeV u D.n s)).token =
        GermKit.g s0 (fun k => β k × γ k) := by
      rw [ProdObj, obj₂, Obj.token_ofToken, ← hβ, ← hγ]; rfl
    have hWh : (WheelIdx D s i).token = GermKit.g s0 (fun k => δ k × γ k) := by
      rw [WheelIdx, ProdObj, obj₂, Obj.token_ofToken, ← hδ, ← hγ]; rfl
    obtain ⟨r1, pv, hpv⟩ := hp_exists_pay hα.symm hP0 W.port
    have hβ1 := hβ.symm.trans (g_reidx r1 β).symm
    have hγ1 := hγ.symm.trans (g_reidx r1 γ).symm
    have hδ1 := hδ.symm.trans (g_reidx r1 δ).symm
    have hP01 := hP0.trans (g_reidx r1 _).symm
    have hWh1 := hWh.trans (g_reidx r1 _).symm
    have hα1 := hα.symm.trans (g_reidx r1 α).symm
    obtain ⟨r2, cv, hcv⟩ := hp_exists_pay hβ1 hδ1 (PoolV.port u D.n s i)
    let r := r1.comp r2
    let st := r2.stage
    have hα2 := hα1.trans (g_reidx r2 _).symm
    have hβ2 := hβ1.trans (g_reidx r2 _).symm
    have hγ2 := hγ1.trans (g_reidx r2 _).symm
    have hδ2 := hδ1.trans (g_reidx r2 _).symm
    have hP02 := hP01.trans (g_reidx r2 _).symm
    have hWh2 := hWh1.trans (g_reidx r2 _).symm
    have hpv2 := hpv.symm.trans (pay_reidx r2 pv).symm
    have hfv2 := hpFst_pay_at hβ2 hγ2
    have hsv2 := hpSnd_pay_at hβ2 hγ2
    obtain ⟨r3, q1v, hq1v, hq1e⟩ := hpSub_pay hpFst (PoolV.port u D.n s i) hP02 hβ2 hδ2 hfv2 hcv.symm
    obtain ⟨r4, poolv, hpoolv, hpoole⟩ := hpSub_pay W.port hpFst
      hα2 hP02 hβ2 hpv2 hfv2
    obtain ⟨r5, probev, hprobev, hprobee⟩ := hpSub_pay W.port hpSnd
      hα2 hP02 hγ2 hpv2 hsv2
    let w1 := r3.stage.joint (r4.stage.joint r5.stage)
    let a3 : Reidx r3.stage := Reidx.grow (k := w1) (Stage.le_joint_left ..)
    let a4 : Reidx r4.stage :=
      Reidx.grow (k := w1) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
    let a5 : Reidx r5.stage :=
      Reidx.grow (k := w1) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
    have hq1_w := hq1v.trans (pay_reidx a3 q1v).symm
    have hpool_w := hpoolv.trans (pay_reidx a4 poolv).symm
    have hprobe_w := hprobev.trans (pay_reidx a5 probev).symm
    -- unify base indices
    have hαw := hα2.trans ((g_reidx r3 _).symm.trans (g_reidx a3 _).symm)
    have hβw := hβ2.trans ((g_reidx r3 _).symm.trans (g_reidx a3 _).symm)
    have hγw := hγ2.trans ((g_reidx r3 _).symm.trans (g_reidx a3 _).symm)
    have hδw := hδ2.trans ((g_reidx r3 _).symm.trans (g_reidx a3 _).symm)
    have hP0w := hP02.trans ((g_reidx r3 _).symm.trans (g_reidx a3 _).symm)
    have hWhw := hWh2.trans ((g_reidx r3 _).symm.trans (g_reidx a3 _).symm)
    have e34 : (fun k => r3 (a3 k)) =ᶠ[base w1] (fun k => r4 (a4 k)) := by
      change ∀ᶠ k in full, r3 (a3 (trim w1 k)) = r4 (a4 (trim w1 k))
      exact ((r3.comp a3).eqv.and (r4.comp a4).eqv).mono fun k ⟨h1, h2⟩ => h1.trans h2.symm
    have e35 : (fun k => r3 (a3 k)) =ᶠ[base w1] (fun k => r5 (a5 k)) := by
      change ∀ᶠ k in full, r3 (a3 (trim w1 k)) = r5 (a5 (trim w1 k))
      exact ((r3.comp a3).eqv.and (r5.comp a5).eqv).mono fun k ⟨h1, h2⟩ => h1.trans h2.symm
    have hq1_e : ∀ᶠ k in base w1,
        q1v (a3 k) = (Port.fst : Port (β (r1 (r2 (r3 (a3 k)))) × γ (r1 (r2 (r3 (a3 k))))) _).sub
          (cv (r3 (a3 k))) :=
      (eventually_reidx_iff a3 _).mpr hq1e
    have hpool_e : ∀ᶠ k in base w1,
        poolv (a4 k) = (pv (r2 (r4 (a4 k)))).sub Port.fst :=
      (eventually_reidx_iff a4 _).mpr hpoole
    have hprobe_e : ∀ᶠ k in base w1,
        probev (a5 k) = (pv (r2 (r5 (a5 k)))).sub Port.snd :=
      (eventually_reidx_iff a5 _).mpr hprobee
    have hpool_w' : payload W.pool =
        pay w1 (fun k => (pv (r2 (r3 (a3 k)))).sub Port.fst) :=
      hpool_w.trans (geq.mpr ((hpool_e.and e34).mono fun k ⟨hp, hk⟩ => by
        dsimp only at hp hk ⊢
        rw [hp]
        generalize r4 (a4 k) = m4 at hk ⊢; generalize r3 (a3 k) = m3 at hk ⊢
        subst hk; rfl))
    have hprobe_w' : payload W.probe =
        pay w1 (fun k => (pv (r2 (r3 (a3 k)))).sub Port.snd) :=
      hprobe_w.trans (geq.mpr ((hprobe_e.and e35).mono fun k ⟨hp, hk⟩ => by
        dsimp only at hp hk ⊢
        rw [hp]
        generalize r5 (a5 k) = m5 at hk ⊢; generalize r3 (a3 k) = m3 at hk ⊢
        subst hk; rfl))
    obtain ⟨r6, stv, hstv, hste⟩ := hpSub_pay W.pool (PoolV.port u D.n s i)
      hαw hβw hδw hpool_w' (hcv.symm.trans (pay_reidx (r3.comp a3) cv).symm)
    obtain ⟨r7, hv7, hqv⟩ := hpPair_pay_at q1 q2 ho
      hP0w hδw hγw hq1_w (hsv2.trans (pay_reidx (r3.comp a3) _).symm)
    obtain ⟨r8, hv8, hb_lhs⟩ := hpPair_pay_at (W.station i) W.probe (W.orth_probe i)
      (hαw.trans (g_reidx r6 _).symm) (hδw.trans (g_reidx r6 _).symm) (hγw.trans (g_reidx r6 _).symm)
      hstv (hprobe_w'.trans (pay_reidx r6 _).symm)
    obtain ⟨r9, b_rhs, hb_rhs, hle_rhs⟩ := hpSub_pay W.port q'
      (hαw.trans (g_reidx r7 _).symm) (hP0w.trans (g_reidx r7 _).symm) (hWhw.trans (g_reidx r7 _).symm)
      (hpv2.trans (pay_reidx ((r3.comp a3).comp r7) _).symm) hqv
    let wf := r8.stage.joint r9.stage
    let f8 : Reidx r8.stage := Reidx.grow (k := wf) (Stage.le_joint_left ..)
    let f9 : Reidx r9.stage := Reidx.grow (k := wf) (Stage.le_joint_right ..)
    have e89 : (fun k => r6 (r8 (f8 k))) =ᶠ[base wf] (fun k => r7 (r9 (f9 k))) := by
      change ∀ᶠ k in full, _
      exact (((r6.comp r8).comp f8).eqv.and ((r7.comp r9).comp f9).eqv).mono fun k ⟨h1, h2⟩ =>
        h1.trans h2.symm
    have haux : ∀ {S₀ A₀ B₀ C₀ : Type} (p₀ : Port S₀ (A₀ × B₀)) (c₀ : Port A₀ C₀),
        ((p₀.sub Port.fst).sub c₀).pair (p₀.sub Port.snd)
          ((Port.fst_orth_snd.sub_left c₀).inside p₀) =
        p₀.sub ((Port.fst.sub c₀).pair Port.snd (Port.fst_orth_snd.sub_left c₀)) := by
      intro S₀ A₀ B₀ C₀ p₀ c₀
      have hget : ∀ s, (((p₀.sub Port.fst).sub c₀).pair (p₀.sub Port.snd)
            ((Port.fst_orth_snd.sub_left c₀).inside p₀)).get s =
          (p₀.sub ((Port.fst.sub c₀).pair Port.snd (Port.fst_orth_snd.sub_left c₀))).get s :=
        fun _ => rfl
      have hput : ∀ s a, (((p₀.sub Port.fst).sub c₀).pair (p₀.sub Port.snd)
            ((Port.fst_orth_snd.sub_left c₀).inside p₀)).put s a =
          (p₀.sub ((Port.fst.sub c₀).pair Port.snd (Port.fst_orth_snd.sub_left c₀))).put s a := by
        intro s ⟨a1, a2⟩
        simp only [Port.pair, Port.sub, Port.fst, Port.snd, p₀.get_put, p₀.put_put]
      cases h1 : ((p₀.sub Port.fst).sub c₀).pair (p₀.sub Port.snd)
          ((Port.fst_orth_snd.sub_left c₀).inside p₀)
      cases h2 : p₀.sub ((Port.fst.sub c₀).pair Port.snd (Port.fst_orth_snd.sub_left c₀))
      congr
      · funext s; simpa [h1, h2] using hget s
      · funext s a; simpa [h1, h2] using hput s a
    refine (HP D.S (WheelIdx D s i)).store.injective (Subtype.ext ?_)
    change payload (hpPair (W.station i) W.probe (W.orth_probe i)) = payload (hpSub W.port q')
    rw [hb_lhs.trans (pay_reidx f8 _).symm, hb_rhs.trans (pay_reidx f9 _).symm]
    apply geq.mpr
    refine (((eventually_reidx_iff f9 _).mpr hle_rhs).and
      (((eventually_reidx_iff (r8.comp f8) _).mpr hste).and
      (((eventually_reidx_iff ((r6.comp r8).comp f8) _).mpr hq1_e).and e89))).mono fun k
      ⟨hr, hst, hq1k, he89⟩ => ?_
    dsimp only at hr hst hq1k he89 ⊢
    have hL : (stv (r8 (f8 k))).pair ((pv (r2 (r3 (a3 (r6 (r8 (f8 k))))))).sub Port.snd)
          (hv8 (f8 k)) =
        (((pv (r2 (r3 (a3 (r6 (r8 (f8 k))))))).sub Port.fst).sub
          (cv (r3 (a3 (r6 (r8 (f8 k))))))).pair
          ((pv (r2 (r3 (a3 (r6 (r8 (f8 k))))))).sub Port.snd)
          ((Port.fst_orth_snd.sub_left (cv (r3 (a3 (r6 (r8 (f8 k))))))).inside _) := by
      congr 1
    have hR : b_rhs (f9 k) =
        (pv (r2 (r3 (a3 (r7 (r9 (f9 k))))))).sub
          ((Port.fst.sub (cv (r3 (a3 (r7 (r9 (f9 k))))))).pair Port.snd
            (Port.fst_orth_snd.sub_left (cv (r3 (a3 (r7 (r9 (f9 k)))))))) := by
      rw [hr]
      congr 2
      have hq1_R : q1v (a3 (r7 (r9 (f9 k)))) =
          Port.fst.sub (cv (r3 (a3 (r7 (r9 (f9 k)))))) := by
        rw [← he89]; exact hq1k
      congr 1
    rw [hL, hR]
    generalize r6 (r8 (f8 k)) = mL at he89 ⊢
    generalize r7 (r9 (f9 k)) = mR at he89 ⊢
    subst he89
    exact congrArg (fun x => (⟨_, x⟩ : NSA.GermKit.D.{0}))
      (haux (pv (r2 (r3 (a3 mL)))) (cv (r3 (a3 mL))))
  rw [hsub_eq]
  exact JetsExt.onPort_larger (JetsExt.mount_on (hpSub W.port q') B)

abbrev LeafOp (D : ActDataV u) (s : ℝ) (i : pIndex u) :=
  HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K

def sided {i : pIndex u} (B : LeafOp D s i) : Prop :=
  ∃ (st : Stage) (jv kv : Sample → ℕ),
    pJ u D.n s i = germ st jv ∧ pK u D.n s = germ st kv ∧
    ∃ mv : ∀ r, Matrix (Raw.LeafV u (pLvl u i) (jv r) (kv r))
      (Raw.LeafV u (pLvl u i) (jv r) (kv r)) D.K,
      payload B = pay st mv ∧
      ∀ᶠ r in base st, ∀ x y, mv r x y ≠ 0 → RawExt.Edge x y

private lemma hpSub_apply_eq {S A B : Obj.{0}} (x : HP S A) (y : HP A B) (a : S) :
    hpSub x y a = y (x a) := by
  let s0 := (support S.token).joint ((support A.token).joint (support B.token))
  obtain ⟨α, hα⟩ := support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)
  obtain ⟨β, hβ⟩ := support_le (d := A.token) (j := s0)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  obtain ⟨γ, hγ⟩ := support_le (d := B.token) (j := s0)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  obtain ⟨rx, xv, hxv⟩ := hp_exists_pay hα.symm hβ.symm x
  obtain ⟨ry, yv, hyv⟩ := hp_exists_pay (hβ.symm.trans (g_reidx rx β).symm)
    (hγ.symm.trans (g_reidx rx γ).symm) y
  let r := rx.comp ry
  have hSr := hα.symm.trans (g_reidx r α).symm
  have hAr := hβ.symm.trans (g_reidx r β).symm
  have hBr := hγ.symm.trans (g_reidx r γ).symm
  obtain ⟨rs, zv, hzv, hze⟩ := hpSub_pay x y hSr hAr hBr
    (hxv.symm.trans (pay_reidx ry xv).symm) hyv.symm
  obtain ⟨ra, av, hav⟩ := exists_pay ((tok_payload a).trans (hSr.trans (g_reidx rs _).symm))
  have hSra := hSr.trans ((g_reidx rs _).symm.trans (g_reidx ra _).symm)
  have hAra := hAr.trans ((g_reidx rs _).symm.trans (g_reidx ra _).symm)
  have hBra := hBr.trans ((g_reidx rs _).symm.trans (g_reidx ra _).symm)
  have h1 := OpAlg.hp_apply_pay hSra hBra (hzv.trans (pay_reidx ra zv).symm) hav.symm
  have h2 := OpAlg.hp_apply_pay hSra hAra
    (hxv.symm.trans (pay_reidx (ry.comp (rs.comp ra)) xv).symm) hav.symm
  have h3 := OpAlg.hp_apply_pay hAra hBra
    (hyv.symm.trans (pay_reidx (rs.comp ra) yv).symm) h2
  exact B.store.injective (Subtype.ext (h1.trans ((geq.mpr
    (((eventually_reidx_iff ra _).mpr hze).mono fun k hk => by
      dsimp only; rw [hk]; rfl)).trans h3.symm)))

private lemma fixed_val_germ' {G : Type} {st : Stage} {xv : Sample → G} {a : Hy G}
    (h : payload a = pay st xv) : a = germ st xv := by
  have hpayC : payload a = payC G (germEquiv G a) := rfl
  have hge : germEquiv G a = GermKit.g st xv :=
    (payCEquiv G).injective (Subtype.ext (hpayC.symm.trans h))
  exact (germEquiv G).injective (hge.trans (by simp [germ]))

lemma WorkshopV_sided_turn (W : WorkshopV D s) (l : LayoutV u M)
    (S : SwitchV D.arena M) (i : pIndex u)
    {B : LeafOp D s i} (hb : sided B) :
    WorkshopV_turn W l S i (JetsExt.mount (W.both i) B) = JetsExt.mount (W.both i) B := by
  refine WorkshopV_turn_fixed W l S i (JetsExt.mount_pure (W.both i) B) fun x y g hne => ?_
  obtain ⟨st, jv, kv, hj, hk, mv, hB, hedge⟩ := hb
  have hAt := wheel_tok_g u D.n s i hj hk
  have hBne : B (W.both i x) (W.both i y) ≠ 0 := by
    rw [JetsExt.mount_coeff hne] at hne; exact hne
  obtain ⟨rx, ax0, hax0⟩ := exists_pay ((tok_payload (W.both i x)).trans hAt)
  obtain ⟨ry, ay0, hay0⟩ := exists_pay ((tok_payload (W.both i y)).trans (hAt.trans (g_reidx rx _).symm))
  let rw := rx.comp ry
  let w := rw.stage
  let ax := fun r => ax0 (ry r)
  let ay := fun r => ay0 r
  have hax : payload (W.both i x) = pay w ax := hax0.symm.trans (pay_reidx ry ax0).symm
  have hay : payload (W.both i y) = pay w ay := hay0.symm
  have hval := hmat_entry_pay (hAt.trans (g_reidx rw _).symm) (hB.trans (pay_reidx rw mv).symm) hax hay
  have hne_ev : ∀ᶠ r in base w, mv (rw r) (ax r) (ay r) ≠ 0 := by
    by_contra hnot
    have hez : ∀ᶠ r in base w, mv (rw r) (ax r) (ay r) = 0 :=
      ((Ultrafilter.eventually_or (f := uf.map (trim w))).mp
        (Eventually.of_forall fun r => Classical.em _)).resolve_right hnot
    exact hBne (hval.trans (by
      rw [show (0 : Hy D.K) = germ w (fun _ => 0) from (germ_const w 0).symm]
      exact germ_eq_iff.mpr hez))
  have hfst : ∀ᶠ r in base w, (ax r).1.1 = (ay r).1.1 :=
    (((eventually_reidx_iff rw _).mpr hedge).and hne_ev).mono fun r ⟨he, hn⟩ => (he _ _ hn).1
  have hjw := hj.trans (germ_reidx rw jv).symm
  have hkw := hk.trans (germ_reidx rw kv).symm
  have hj0 : GermKit.g w (jv ∘ rw) = germEquiv ℕ (pJ u D.n s i) := by
    rw [hjw]; simp only [germ, Equiv.apply_symm_apply]; rfl
  have hJ1 : (HFin (hyMap (fun m => m ^ (u.dim + 1)) (pJ u D.n s i))).token =
      GermKit.g w (fun r => Fin (jv (rw r) ^ (u.dim + 1))) := by
    rw [HFin, Obj.token_ofToken, germEquiv_hyMap_g' (fun m => m ^ (u.dim + 1)) hj0]; rfl
  have hJ2 : (HFin (pJ u D.n s i)).token = GermKit.g w (fun r => Fin (jv (rw r))) := by
    rw [HFin, Obj.token_ofToken, show germEquiv ℕ (pJ u D.n s i) = GermKit.g w (jv ∘ rw) from hj0.symm]; rfl
  have hPad : (HPadV u.dim (pJ u D.n s i)).token =
      GermKit.g w (fun r => Fin (jv (rw r) ^ (u.dim + 1)) × Fin (jv (rw r))) := by
    rw [HPadV, ProdObj, obj₂, Obj.token_ofToken, hJ1, hJ2]; rfl
  have hG := fixed_tok_g' (pGrid u (pLvl u i)) w
  have hSt : (StationV u D.n s i).token = GermKit.g w (fun r => CoordV u (pLvl u i) (jv (rw r))) := by
    change (ProdObj (fixed (pGrid u (pLvl u i))) (HPadV u.dim (pJ u D.n s i))).token = _
    rw [ProdObj, obj₂, Obj.token_ofToken, hG, hPad]; rfl
  have hProbe : (ProbeV u D.n s).token = GermKit.g w (fun r => Fin (kv (rw r))) := by
    rw [ProbeV, HFin, Obj.token_ofToken,
      show germEquiv ℕ (pK u D.n s) = GermKit.g w (kv ∘ rw) by
        rw [hkw]; simp only [germ, Equiv.apply_symm_apply]; rfl]; rfl
  have hx_st : payload (W.station i x) = pay w (fun r => (ax r).1) := by
    rw [← WorkshopV_both_fst W i, hpSub_apply_eq]
    exact OpAlg.hp_apply_pay (wheel_tok_g u D.n s i hjw hkw) hSt (hpFst_pay_at hSt hProbe) hax
  have hy_st : payload (W.station i y) = pay w (fun r => (ay r).1) := by
    rw [← WorkshopV_both_fst W i, hpSub_apply_eq]
    exact OpAlg.hp_apply_pay (wheel_tok_g u D.n s i hjw hkw) hSt (hpFst_pay_at hSt hProbe) hay
  have hx_f : payload (hpFst (A := fixed (pGrid u (pLvl u i))) (B := HPadV u.dim (pJ u D.n s i))
      (W.station i x)) = pay w (fun r => (ax r).1.1) :=
    OpAlg.hp_apply_pay hSt hG (hpFst_pay_at hG hPad) hx_st
  have hy_f : payload (hpFst (A := fixed (pGrid u (pLvl u i))) (B := HPadV u.dim (pJ u D.n s i))
      (W.station i y)) = pay w (fun r => (ay r).1.1) :=
    OpAlg.hp_apply_pay hSt hG (hpFst_pay_at hG hPad) hy_st
  exact (fixed (pGrid u (pLvl u i))).store.injective (Subtype.ext
    (hx_f.trans ((geq.mpr (hfst.mono fun r hr => by dsimp only; rw [hr])).trans hy_f.symm)))

lemma WorkshopV_sided_tri (W : WorkshopV D s) (i : pIndex u)
    {B : LeafOp D s i} (hb : sided B) :
    TriV W (JetsExt.mount (W.both i) B) := by
  intro x y g hne
  obtain ⟨st, jv, kv, hj, hk, mv, hB, hedge⟩ := hb
  have hAt := wheel_tok_g u D.n s i hj hk
  have hBne : B (W.both i x) (W.both i y) ≠ 0 := by
    rw [JetsExt.mount_coeff hne] at hne; exact hne
  obtain ⟨rx, ax0, hax0⟩ := exists_pay ((tok_payload (W.both i x)).trans hAt)
  obtain ⟨ry, ay0, hay0⟩ := exists_pay ((tok_payload (W.both i y)).trans (hAt.trans (g_reidx rx _).symm))
  let rw := rx.comp ry
  let w := rw.stage
  let ax := fun r => ax0 (ry r)
  let ay := fun r => ay0 r
  have hax : payload (W.both i x) = pay w ax := hax0.symm.trans (pay_reidx ry ax0).symm
  have hay : payload (W.both i y) = pay w ay := hay0.symm
  have hval := hmat_entry_pay (hAt.trans (g_reidx rw _).symm) (hB.trans (pay_reidx rw mv).symm) hax hay
  have hne_ev : ∀ᶠ r in base w, mv (rw r) (ax r) (ay r) ≠ 0 := by
    by_contra hnot
    have hez : ∀ᶠ r in base w, mv (rw r) (ax r) (ay r) = 0 :=
      ((Ultrafilter.eventually_or (f := uf.map (trim w))).mp
        (Eventually.of_forall fun r => Classical.em _)).resolve_right hnot
    exact hBne (hval.trans (by
      rw [show (0 : Hy D.K) = germ w (fun _ => 0) from (germ_const w 0).symm]
      exact germ_eq_iff.mpr hez))
  have hsnd : ∀ᶠ r in base w, (ax r).2.val ≤ (ay r).2.val :=
    (((eventually_reidx_iff rw _).mpr hedge).and hne_ev).mono fun r ⟨he, hn⟩ => (he _ _ hn).2
  have hjw := hj.trans (germ_reidx rw jv).symm
  have hkw := hk.trans (germ_reidx rw kv).symm
  have hj0 : GermKit.g w (jv ∘ rw) = germEquiv ℕ (pJ u D.n s i) := by
    rw [hjw]; simp only [germ, Equiv.apply_symm_apply]; rfl
  have hJ1 : (HFin (hyMap (fun m => m ^ (u.dim + 1)) (pJ u D.n s i))).token =
      GermKit.g w (fun r => Fin (jv (rw r) ^ (u.dim + 1))) := by
    rw [HFin, Obj.token_ofToken, germEquiv_hyMap_g' (fun m => m ^ (u.dim + 1)) hj0]; rfl
  have hJ2 : (HFin (pJ u D.n s i)).token = GermKit.g w (fun r => Fin (jv (rw r))) := by
    rw [HFin, Obj.token_ofToken, show germEquiv ℕ (pJ u D.n s i) = GermKit.g w (jv ∘ rw) from hj0.symm]; rfl
  have hPad : (HPadV u.dim (pJ u D.n s i)).token =
      GermKit.g w (fun r => Fin (jv (rw r) ^ (u.dim + 1)) × Fin (jv (rw r))) := by
    rw [HPadV, ProdObj, obj₂, Obj.token_ofToken, hJ1, hJ2]; rfl
  have hG := fixed_tok_g' (pGrid u (pLvl u i)) w
  have hSt : (StationV u D.n s i).token = GermKit.g w (fun r => CoordV u (pLvl u i) (jv (rw r))) := by
    change (ProdObj (fixed (pGrid u (pLvl u i))) (HPadV u.dim (pJ u D.n s i))).token = _
    rw [ProdObj, obj₂, Obj.token_ofToken, hG, hPad]; rfl
  have hProbe : (ProbeV u D.n s).token = GermKit.g w (fun r => Fin (kv (rw r))) := by
    rw [ProbeV, HFin, Obj.token_ofToken,
      show germEquiv ℕ (pK u D.n s) = GermKit.g w (kv ∘ rw) by
        rw [hkw]; simp only [germ, Equiv.apply_symm_apply]; rfl]; rfl
  have hx_p : payload (W.probe x) = pay w (fun r => (ax r).2) := by
    rw [← WorkshopV_both_snd W i, hpSub_apply_eq]
    exact OpAlg.hp_apply_pay (wheel_tok_g u D.n s i hjw hkw) hProbe (hpSnd_pay_at hSt hProbe) hax
  have hy_p : payload (W.probe y) = pay w (fun r => (ay r).2) := by
    rw [← WorkshopV_both_snd W i, hpSub_apply_eq]
    exact OpAlg.hp_apply_pay (wheel_tok_g u D.n s i hjw hkw) hProbe (hpSnd_pay_at hSt hProbe) hay
  rw [hvalOfPort, hvalOfPort, hval_pay hkw hx_p, hval_pay hkw hy_p]
  exact germ_le_iff.mpr hsnd

/-! ## `Walk`: combining path comparisons for individual transfers -/

private lemma hy_nat_add_le_add_left {a b c : Hy ℕ} (h : b ≤ c) : a + b ≤ a + c := by
  obtain ⟨sa, av, ha⟩ := hy_single_germ a
  obtain ⟨sb, bv, hb⟩ := hy_single_germ b
  obtain ⟨sc, cv, hc⟩ := hy_single_germ c
  let w := sa.joint (sb.joint sc)
  let ra : Reidx sa := Reidx.grow (k := w) (Stage.le_joint_left ..)
  let rb : Reidx sb := Reidx.grow (k := w) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  let rc : Reidx sc := Reidx.grow (k := w) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  rw [ha.symm.trans (germ_reidx ra av).symm, hb.symm.trans (germ_reidx rb bv).symm,
    hc.symm.trans (germ_reidx rc cv).symm]
  change (germ w (fun k => av (ra k)) + germ w (fun k => bv (rb k))) ≤
    (germ w (fun k => av (ra k)) + germ w (fun k => cv (rc k)))
  rw [germ_add, germ_add]
  have hbc : ∀ᶠ r in base w, bv (rb r) ≤ cv (rc r) := germ_le_iff.mp (by
    rw [show germ w (fun r => bv (rb r)) = b from (germ_reidx rb bv).trans hb,
      show germ w (fun r => cv (rc r)) = c from (germ_reidx rc cv).trans hc]
    exact h)
  exact germ_le_iff.mpr (hbc.mono fun r hr => Nat.add_le_add_left hr _)

lemma OverflowV_mul_right {W : WorkshopV D s} {X Y : D.script.R}
    (h : OverflowV W X) (g : TriV W Y) : OverflowV W (X * Y) := by
  intro x y a ha
  obtain ⟨z, g1, g2, h1, h2, _⟩ := OpAlg.coeff_mul_via ha
  exact (h x z g1 h1).trans (hy_nat_add_le_add_left (g z y g2 h2))

lemma StepV_mul_right {W : WorkshopV D s} {J : ArchKitV D.arena}
    {l : LayoutV u M} {S : SwitchV D.arena M}
    {X Y Z : D.script.R}
    (h : StepV W J l S X Y) (r : Op.Rat D.n Z) (t : TriV W Z) :
    StepV W J l S (X * Z) (Y * Z) := by
  rcases h with ⟨i, e, P, Q, p, q, h⟩ | ⟨Q, o, p, q, a, b, h⟩
  · exact .inl ⟨i, e, P, Q, p, q, by rw [← mul_assoc, ← sub_mul]; exact JetsExt.low_mul_right h r⟩
  · exact .inr ⟨Q, o, p, q, a, b, by rw [← mul_assoc, ← sub_mul]; exact OverflowV_mul_right h t⟩

private def Via {α : Type} (r : α → α → Prop) (n : ℕ) (x y : α) : Prop :=
  ∃ f : ℕ → α, f 0 = x ∧ f n = y ∧ ∀ i < n, r (f i) (f (i + 1))

private lemma Via_append {α : Type} {r : α → α → Prop} {n m : ℕ} {x y z : α}
    (h : Via r n x y) (g : Via r m y z) : Via r (n + m) x z := by
  obtain ⟨a, ha, ea, h⟩ := h
  obtain ⟨b, hb, eb, g⟩ := g
  let f i := if i < n then a i else b (i - n)
  have left i (hi : i ≤ n) : f i = a i := by
    rcases hi.eq_or_lt with rfl | lt
    · simp [f, hb, ea]
    · exact if_pos lt
  have right i (hi : n ≤ i) : f i = b (i - n) := if_neg (not_lt.mpr hi)
  refine ⟨f, (left 0 (Nat.zero_le n)).trans ha, by simp [f, eb], fun i hi => ?_⟩
  rcases lt_or_ge i n with hlt | hle
  · rw [left i hlt.le, left _ hlt]
    exact h i hlt
  · rw [right i hle, right _ (by omega), show i + 1 - n = (i - n) + 1 by omega]
    exact g _ (by omega)

/-! ## `Legs`: comparing paths to centers -/

private lemma mount_leaf_eq {W : WorkshopV D s} {i : pIndex u}
    (B : LeafOp D s i) {st : Stage} {jv kv : Sample → ℕ}
    (hj : pJ u D.n s i = germ st jv) (hk : pK u D.n s = germ st kv)
    {mv : ∀ r, Matrix (Raw.LeafV u (pLvl u i) (jv r) (kv r))
      (Raw.LeafV u (pLvl u i) (jv r) (kv r)) D.K}
    (hB : payload B = pay st mv)
    {x y : D.S} {g₀ : Hy Gate}
    (hne : Op.coeff (JetsExt.mount (W.both i) B) x y g₀ ≠ 0) :
    ∃ (rw : Reidx st)
      (ax ay : ∀ r, Raw.LeafV u (pLvl u i) (jv (rw r)) (kv (rw r))),
      payload (W.both i x) = pay rw.stage ax ∧
      payload (W.both i y) = pay rw.stage ay ∧
      ∀ᶠ r in base rw.stage, mv (rw r) (ax r) (ay r) ≠ 0 := by
  have hAt := wheel_tok_g u D.n s i hj hk
  have hBne : B (W.both i x) (W.both i y) ≠ 0 := by
    rw [JetsExt.mount_coeff hne] at hne; exact hne
  obtain ⟨rx, ax0, hax0⟩ := exists_pay ((tok_payload (W.both i x)).trans hAt)
  obtain ⟨ry, ay0, hay0⟩ := exists_pay ((tok_payload (W.both i y)).trans (hAt.trans (g_reidx rx _).symm))
  let rw := rx.comp ry
  let ax := fun r => ax0 (ry r)
  let ay := fun r => ay0 r
  have hax : payload (W.both i x) = pay rw.stage ax := hax0.symm.trans (pay_reidx ry ax0).symm
  have hay : payload (W.both i y) = pay rw.stage ay := hay0.symm
  have hval := hmat_entry_pay (hAt.trans (g_reidx rw _).symm) (hB.trans (pay_reidx rw mv).symm) hax hay
  have hne_ev : ∀ᶠ r in base rw.stage, mv (rw r) (ax r) (ay r) ≠ 0 := by
    by_contra hnot
    have hez : ∀ᶠ r in base rw.stage, mv (rw r) (ax r) (ay r) = 0 :=
      ((Ultrafilter.eventually_or (f := uf.map (trim rw.stage))).mp
        (Eventually.of_forall fun r => Classical.em _)).resolve_right hnot
    exact hBne (hval.trans (by
      rw [show (0 : Hy D.K) = germ rw.stage (fun _ => 0) from (germ_const rw.stage 0).symm]
      exact germ_eq_iff.mpr hez))
  exact ⟨rw, ax, ay, hax, hay, hne_ev⟩

private lemma StepV_refl {W : WorkshopV D s}
    {J : ArchKitV D.arena}
    {l : LayoutV u M} {S : SwitchV D.arena M}
    (X : D.script.R) : StepV W J l S X X := by
  refine .inr ⟨1, JetsExt.onPort_one, OpAlg.pure_one, OpAlg.rat_one, TriV_one W,
    fun x y g h => by
      by_cases he : x = y
      · subst he; exact le_rfl
      · exfalso; apply h
        rw [← OpAlg.gate_one, OpAlg.coeff_gate]
        simp [he],
    fun x y g h => by
      rw [one_mul, sub_self, OpAlg.coeff_zero] at h
      exact (h rfl).elim⟩

private lemma leaf_fl_hval {W : WorkshopV D s} {x : D.S}
    {w : Stage} {jv kv : Sample → ℕ}
    {ax : ∀ r, Raw.LeafV u (pLvl u none) (jv r) (kv r)}
    (hj : pJ u D.n s none = germ w jv) (hk : pK u D.n s = germ w kv)
    (hax : payload (W.both none x) = pay w ax) :
    hvalOfPort W.fl x = germ w (fun r => (ax r).1.2.2.val) := by
  have hj0 : GermKit.g w jv = germEquiv ℕ (pJ u D.n s none) := by
    rw [hj]; simp [germ]
  have hk0 : GermKit.g w kv = germEquiv ℕ (pK u D.n s) := by
    rw [hk]; simp [germ]
  have hJ1 : (HFin (hyMap (fun m => m ^ (u.dim + 1)) (pJ u D.n s none))).token =
      GermKit.g w (fun r => Fin (jv r ^ (u.dim + 1))) := by
    rw [HFin, Obj.token_ofToken, germEquiv_hyMap_g' (fun m => m ^ (u.dim + 1)) hj0]; rfl
  have hJ2 : (HFin (pJ u D.n s none)).token = GermKit.g w (fun r => Fin (jv r)) := by
    rw [HFin, Obj.token_ofToken, ← hj0]; rfl
  have hPad : (HPadV u.dim (pJ u D.n s none)).token =
      GermKit.g w (fun r => Fin (jv r ^ (u.dim + 1)) × Fin (jv r)) := by
    rw [HPadV, ProdObj, obj₂, Obj.token_ofToken, hJ1, hJ2]; rfl
  have hG : (fixed (pGrid u (pLvl u none))).token =
      GermKit.g w (fun _ => pGrid u (pLvl u none)) := fixed_tok_g' (pGrid u (pLvl u none)) w
  have hSt : (StationV u D.n s none).token =
      GermKit.g w (fun r => CoordV u (pLvl u none) (jv r)) := by
    change (ProdObj (fixed (pGrid u (pLvl u none))) (HPadV u.dim (pJ u D.n s none))).token = _
    rw [ProdObj, obj₂, Obj.token_ofToken, hG, hPad]; rfl
  have hProbe : (ProbeV u D.n s).token = GermKit.g w (fun r => Fin (kv r)) := by
    rw [ProbeV, HFin, Obj.token_ofToken, ← hk0]; rfl
  have hx_st : payload (W.station none x) = pay w (fun r => (ax r).1) := by
    rw [← WorkshopV_both_fst W none, hpSub_apply_eq]
    exact OpAlg.hp_apply_pay (wheel_tok_g u D.n s none hj hk) hSt (hpFst_pay_at hSt hProbe) hax
  have hx_mid : payload (hpSnd (W.station none x)) = pay w (fun r => (ax r).1.2) :=
    OpAlg.hp_apply_pay hSt hPad (hpSnd_pay_at hG hPad) hx_st
  have hx_end : payload (hpSnd (hpSnd (W.station none x))) = pay w (fun r => (ax r).1.2.2) :=
    OpAlg.hp_apply_pay hPad hJ2 (hpSnd_pay_at hJ1 hJ2) hx_mid
  have hfl_eq : W.fl x = hpSnd (hpSnd (W.station none x)) := by
    unfold WorkshopV.fl
    rw [hpSub_apply_eq]
    exact hpSub_apply_eq (hpSnd (A := fixed (pGrid u (pLvl u none))) (B := HPadV u.dim (pJ u D.n s none)))
      (hpSnd (A := HFin (hyMap (fun m => m ^ (u.dim + 1)) (pJ u D.n s none))) (B := HFin (pJ u D.n s none)))
      (W.station none x)
  rw [hvalOfPort, hfl_eq]
  exact hval_pay hj hx_end

private lemma leaf_probe_hval {W : WorkshopV D s} {i : pIndex u} {x : D.S}
    {w : Stage} {jv kv : Sample → ℕ}
    {ax : ∀ r, Raw.LeafV u (pLvl u i) (jv r) (kv r)}
    (hj : pJ u D.n s i = germ w jv) (hk : pK u D.n s = germ w kv)
    (hax : payload (W.both i x) = pay w ax) :
    hvalOfPort W.probe x = germ w (fun r => (ax r).2.val) := by
  have hj0 : GermKit.g w jv = germEquiv ℕ (pJ u D.n s i) := by
    rw [hj]; simp [germ]
  have hk0 : GermKit.g w kv = germEquiv ℕ (pK u D.n s) := by
    rw [hk]; simp [germ]
  have hJ1 : (HFin (hyMap (fun m => m ^ (u.dim + 1)) (pJ u D.n s i))).token =
      GermKit.g w (fun r => Fin (jv r ^ (u.dim + 1))) := by
    rw [HFin, Obj.token_ofToken, germEquiv_hyMap_g' (fun m => m ^ (u.dim + 1)) hj0]; rfl
  have hJ2 : (HFin (pJ u D.n s i)).token = GermKit.g w (fun r => Fin (jv r)) := by
    rw [HFin, Obj.token_ofToken, ← hj0]; rfl
  have hPad : (HPadV u.dim (pJ u D.n s i)).token =
      GermKit.g w (fun r => Fin (jv r ^ (u.dim + 1)) × Fin (jv r)) := by
    rw [HPadV, ProdObj, obj₂, Obj.token_ofToken, hJ1, hJ2]; rfl
  have hG := fixed_tok_g' (pGrid u (pLvl u i)) w
  have hSt : (StationV u D.n s i).token =
      GermKit.g w (fun r => CoordV u (pLvl u i) (jv r)) := by
    change (ProdObj (fixed (pGrid u (pLvl u i))) (HPadV u.dim (pJ u D.n s i))).token = _
    rw [ProdObj, obj₂, Obj.token_ofToken, hG, hPad]; rfl
  have hProbe : (ProbeV u D.n s).token = GermKit.g w (fun r => Fin (kv r)) := by
    rw [ProbeV, HFin, Obj.token_ofToken, ← hk0]; rfl
  have hval : payload (W.probe x) = pay w (fun r => (ax r).2) := by
    rw [← WorkshopV_both_snd W i, hpSub_apply_eq]
    exact OpAlg.hp_apply_pay (wheel_tok_g u D.n s i hj hk) hProbe (hpSnd_pay_at hSt hProbe) hax
  rw [hvalOfPort]
  exact hval_pay hk hval

private lemma leaf_mount_mul_sub {W : WorkshopV D s} {i : pIndex u}
    (B A : LeafOp D s i) :
    JetsExt.mount (W.both i) (B * A) =
      JetsExt.mount (W.both i) B * JetsExt.mount (W.both i) A := by
  rw [JetsExt.mount_apply, JetsExt.mount_apply, JetsExt.mount_apply, ← OpAlg.inflate_mul]
  exact congrArg (Op.inflate (W.both i)) (OpAlg.ofMatrix_mul B A)

private lemma leaf_mount_sub {W : WorkshopV D s} {i : pIndex u}
    (B A : LeafOp D s i) :
    JetsExt.mount (W.both i) (B - A) =
      JetsExt.mount (W.both i) B - JetsExt.mount (W.both i) A := by
  rw [JetsExt.mount_apply, JetsExt.mount_apply, JetsExt.mount_apply,
    OpAlg.ofMatrix_sub B A, OpAlg.inflate_sub]

private lemma hidx_pay_of_tok {A : Obj.{0}} [HIdx A] {st : Stage} {α : Sample → Type}
    (hAt : A.token = GermKit.g st α) :
    ∃ (r : Reidx st) (fA : ∀ k, Fintype (α (r k))) (dA : ∀ k, DecidableEq (α (r k))),
      payload (inferInstance : HIdx A).idxFin = pay r.stage fA ∧
      payload (inferInstance : HIdx A).idxDec = pay r.stage dA := by
  have hF : (FintObj A).token = GermKit.g st (fun k => Fintype (α k)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hAt]; exact G.map_g ..
  have hD : (DecEqObj A).token = GermKit.g st (fun k => DecidableEq (α k)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hAt]; exact G.map_g ..
  obtain ⟨rf, f0, hf0⟩ := exists_pay ((tok_payload (inferInstance : HIdx A).idxFin).trans hF)
  obtain ⟨rd, d0, hd0⟩ := exists_pay ((tok_payload (inferInstance : HIdx A).idxDec).trans
    (hD.trans (g_reidx rf _).symm))
  exact ⟨rf.comp rd, fun k => f0 (rd k), d0,
    hf0.symm.trans (pay_reidx rd f0).symm, hd0.symm⟩

private lemma leaf_raw_eq_mount (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (i : pIndex u)
    (P : D.arena.Zone) (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) :
    letI := D.nf; letI := D.idx
    WorkshopV_raw W F i P a = JetsExt.mount (W.both i) (WorkshopV_rawMat (s := s) F i P a) := rfl

private lemma mat_rank_eq_indep {α K : Type} [Field K]
    (f1 f2 : Fintype α) (d1 d2 : DecidableEq α) (M : Matrix α α K) :
    (letI := f1; letI := d1; M.rank) = (letI := f2; letI := d2; M.rank) := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim d1 d2; rfl

private lemma fint_card_eq_indep {α : Type} (f1 f2 : Fintype α) :
    (letI := f1; Fintype.card α) = (letI := f2; Fintype.card α) := by
  cases Subsingleton.elim f1 f2; rfl

private lemma mat_mul_eq_indep {α K : Type} [Semiring K]
    (f1 f2 : Fintype α) (A B : Matrix α α K) :
    (letI := f1; A * B) = (letI := f2; A * B) := by
  cases Subsingleton.elim f1 f2; rfl

lemma WorkshopV_step_fek (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    {P : D.arena.Zone} (hp : letI := D.nf; letI := D.gal; (F.table none).Site P)
    (a : letI := D.nf; letI := D.gal; FactoryExt.Path F none) :
    StepV W F.arch l S (WorkshopV_term W F l S none P (FactoryExt.quiet F none))
      (WorkshopV_term W F l S none P a) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  letI : HIdx (WheelIdx D s none) := hidxBoth u D.n s none
  obtain ⟨c, h⟩ := RawExt.Table_overlap (F.table none) rfl hp a
  obtain ⟨st0, jv0, hj0, hlate⟩ := WorkshopV_late W none h
  obtain ⟨rj, _, hgood⟩ := reindex_of_eventually hlate
  let sj := rj.stage.joint (support (germEquiv ℕ (pK u D.n s)))
  let aj : Reidx rj.stage := Reidx.grow (k := sj) (Stage.le_joint_left ..)
  obtain ⟨kv0, hk0⟩ := support_le (d := germEquiv ℕ (pK u D.n s)) (j := sj)
    (Stage.le_joint_right ..)
  let st := sj
  let jv' := fun r => jv0 (rj (aj r))
  let kv' := kv0
  have hj : pJ u D.n s none = germ st jv' := hj0.trans (germ_reidx (rj.comp aj) jv0).symm
  have hk : pK u D.n s = germ st kv' :=
    (germEquiv ℕ).injective (by simpa [germ] using hk0.symm)
  choose Bv hBv_tag hBv_edge hBv_err using fun r => hgood (aj r) (kv' r)
  have hM : (HMatrix (WheelIdx D s none) (WheelIdx D s none) D.K).token =
      GermKit.g st (fun r => RawExt.LeafMatV u (pLvl u none) (jv' r) (kv' r) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, wheel_tok_g u D.n s none hj hk]; rfl
  let B : LeafOp D s none := fromPayload _ (pay st Bv) ((tok_pay ..).trans hM.symm)
  have hB_pay : payload B = pay st Bv := payload_fromPayload' _ _
  have hB_side : sided B :=
    ⟨st, jv', kv', hj, hk, Bv, hB_pay, Eventually.of_forall fun r x y hne => (hBv_edge r x y hne).1⟩
  have hB_tag : JetsExt.HTag B ((hnatToReal (pJ u D.n s none) + hnatToReal (pK u D.n s)) * std c) := by
    have ha_eq : (hnatToReal (pJ u D.n s none) + hnatToReal (pK u D.n s)) * std c =
        germ st (fun r => ((jv' r : ℝ) + kv' r) * c) := by
      rw [hj, hk, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, germ_add,
        show std c = germ st (fun _ => c) from (germ_const st c).symm, germ_mul]
    rw [ha_eq]
    exact ⟨st, fun r => Raw.LeafV u (pLvl u none) (jv' r) (kv' r), Bv,
      fun r => ((jv' r : ℝ) + kv' r) * c,
      wheel_tok_g u D.n s none hj hk, hB_pay, rfl, Eventually.of_forall hBv_tag⟩
  right
  refine ⟨JetsExt.mount (W.both none) B, WorkshopV_both_on W none B,
    JetsExt.mount_pure (W.both none) B,
    JetsExt.hTag_rat hB_tag (WorkshopV_coarse W none c) (W.both none),
    WorkshopV_sided_tri W none hB_side, ?_, ?_⟩
  · intro x y g hne
    obtain ⟨rw, ax, ay, hax, hay, hne_ev⟩ := mount_leaf_eq B hj hk hB_pay hne
    have hjw : pJ u D.n s none = germ rw.stage (fun r => jv' (rw r)) := hj.trans (germ_reidx rw jv').symm
    have hkw : pK u D.n s = germ rw.stage (fun r => kv' (rw r)) := hk.trans (germ_reidx rw kv').symm
    have hfy := leaf_fl_hval hjw hkw hay
    have hfx := leaf_fl_hval hjw hkw hax
    have hpx := leaf_probe_hval hjw hkw hax
    have hpy := leaf_probe_hval hjw hkw hay
    rw [hfy, hfx, hpx, hpy, germ_add, germ_add]
    exact germ_le_iff.mpr (hne_ev.mono fun r hr => (hBv_edge (rw r) _ _ hr).2)
  · rw [← WorkshopV_turn_raw, ← WorkshopV_turn_raw, ← WorkshopV_sided_turn W l S none hB_side,
      ← map_mul, ← map_sub]
    refine WorkshopV_turn_overflow W l S none ?_
    rw [leaf_raw_eq_mount, leaf_raw_eq_mount, ← leaf_mount_mul_sub, ← leaf_mount_sub]
    intro x y g hne
    let A1 := WorkshopV_rawMat (s := s) F none P a
    let A0 := WorkshopV_rawMat (s := s) F none P (FactoryExt.quiet F none)
    have hA1 := WorkshopV_rawMat_pay (s := s) F none P a hj hk
    have hA0 := WorkshopV_rawMat_pay (s := s) F none P (FactoryExt.quiet F none) hj hk
    let errv := fun r => (F.table none).forward P a (jv' r) (kv' r) -
      Bv r * (F.table none).forward P (FactoryExt.quiet F none) (jv' r) (kv' r)
    let E_mat : LeafOp D s none := fromPayload _ (pay st errv) ((tok_pay ..).trans hM.symm)
    have hE_pay : payload E_mat = pay st errv := payload_fromPayload' _ _
    have hE_eq : JetsExt.mount (W.both none) (A1 - B * A0) =
        JetsExt.mount (W.both none) E_mat := by
      have hAt := wheel_tok_g u D.n s none hj hk
      obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok hAt
      have hAt' := hAt.trans (g_reidx ru _).symm
      have h1 := OpExt.ofMatrix_pay (G := Gate) hAt hA1
      have h2 := OpExt.ofMatrix_pay (G := Gate) hAt hB_pay
      have h3 := OpExt.ofMatrix_pay (G := Gate) hAt hA0
      have hmul := OpExt.mul_pay hAt' hfA hdA
        (h2.trans (pay_reidx ru _).symm) (h3.trans (pay_reidx ru _).symm)
      have hsub := OpExt.sub_pay hAt' (h1.trans (pay_reidx ru _).symm) hmul
      have hof : Op.ofMatrix (G := Gate) (A1 - B * A0) = Op.ofMatrix (G := Gate) E_mat := by
        rw [OpAlg.ofMatrix_sub, OpAlg.ofMatrix_mul]
        exact OpAlg.op_eq_of_pay hsub
          ((OpExt.ofMatrix_pay (G := Gate) hAt hE_pay).trans (pay_reidx ru _).symm)
          (Eventually.of_forall fun r => by
            letI := fA r; letI := dA r
            rw [ofMatrix_mul_single]
            have hm := mat_mul_eq_indep (fA r)
              (instFintypeProd (CoordV u (pLvl u none) (jv' (ru r))) (Fin (kv' (ru r))))
              (Bv (ru r))
              ((F.table none).forward P (FactoryExt.quiet F none) (jv' (ru r)) (kv' (ru r)))
            ext p q : 2
            simp only [errv, Matrix.sub_apply, Matrix.map_apply, MonoidAlgebra.single_sub]
            exact congrArg MonoidAlgebra.coeff (congrArg (fun z => MonoidAlgebra.single (1 : Gate)
              (((F.table none).forward P a (jv' (ru r)) (kv' (ru r))) p q) -
              MonoidAlgebra.single (1 : Gate) z) (congrFun (congrFun hm p) q)))
      rw [JetsExt.mount_apply, JetsExt.mount_apply, hof]
    rw [hE_eq] at hne
    obtain ⟨rw, ax, ay, hax, hay, hne_ev⟩ := mount_leaf_eq E_mat hj hk hE_pay hne
    have hjw : pJ u D.n s none = germ rw.stage (fun r => jv' (rw r)) := hj.trans (germ_reidx rw jv').symm
    have hkw : pK u D.n s = germ rw.stage (fun r => kv' (rw r)) := hk.trans (germ_reidx rw kv').symm
    have hpx := leaf_probe_hval hjw hkw hax
    have hfx := leaf_fl_hval hjw hkw hax
    have hpy := leaf_probe_hval hjw hkw hay
    rw [hpx, hfx, hpy, hjw, germ_add, germ_add]
    exact germ_le_iff.mpr (hne_ev.mono fun r hr => hBv_err (rw r) _ _ hr)

private def OM (i : Fin (pCap u)) (c : ℝ) (B : LeafOp D s (some i)) : Prop :=
  ∃ (st : Stage) (jv kv : Sample → ℕ),
    pJ u D.n s (some i) = germ st jv ∧ pK u D.n s = germ st kv ∧
    ∃ mv : ∀ r, RawExt.LeafMatV u (pLvl u (some i)) (jv r) (kv r) D.K,
      payload B = pay st mv ∧
      ∀ᶠ r in base st, RawExt.Trim (((jv r : ℝ) + kv r) * c) (mv r)

private lemma isUnit_mat_indep {α K : Type} [Field K]
    {f1 f2 : Fintype α} {d1 d2 : DecidableEq α} {M : Matrix α α K}
    (h : letI := f1; letI := d1; IsUnit M) : letI := f2; letI := d2; IsUnit M := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim d1 d2; exact h

private lemma om_side (W : WorkshopV D s) (l : LayoutV u M)
    (S : SwitchV D.arena M) (i : Fin (pCap u))
    {c : ℝ} {B : LeafOp D s (some i)} (hb : OM (D := D) (s := s) i c B) :
    SideV W (JetsExt.mount (W.both (some i)) B) ∧
      WorkshopV_turn W l S (some i) (JetsExt.mount (W.both (some i)) B) =
        JetsExt.mount (W.both (some i)) B := by
  obtain ⟨st, jv, kv, hj, hk, mv, hB, htr⟩ := hb
  have hs : sided B := ⟨st, jv, kv, hj, hk, mv, hB, htr.mono fun r hr => hr.edge⟩
  have hAt := wheel_tok_g u D.n s (some i) hj hk
  have ha_eq : (hnatToReal (pJ u D.n s (some i)) + hnatToReal (pK u D.n s)) * std c =
      germ st (fun r => ((jv r : ℝ) + kv r) * c) := by
    rw [hj, hk, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, germ_add,
      show std c = germ st (fun _ => c) from (germ_const st c).symm, germ_mul]
  have htag : JetsExt.HTag B ((hnatToReal (pJ u D.n s (some i)) + hnatToReal (pK u D.n s)) * std c) :=
    ⟨st, fun r => Raw.LeafV u (pLvl u (some i)) (jv r) (kv r), mv,
      fun r => ((jv r : ℝ) + kv r) * c, hAt, hB, ha_eq, htr.mono fun r hr => hr.tag⟩
  obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok hAt
  have hunit_ev : ∀ᶠ r in base ru.stage, letI := fA r; letI := dA r; IsUnit (mv (ru r)) :=
    ((eventually_reidx_iff ru _).mpr htr).mono fun r hr =>
      isUnit_mat_indep
        (f1 := instFintypeProd (CoordV u (pLvl u (some i)) (jv (ru r))) (Fin (kv (ru r))))
        (f2 := fA r)
        (d1 := fun a b => instDecidableEqProd a b)
        (d2 := dA r)
        hr.unit
  have hAt_ru : (WheelIdx D s (some i)).token =
      GermKit.g ru.stage (fun r => Raw.LeafV u (pLvl u (some i)) (jv (ru r)) (kv (ru r))) :=
    hAt.trans (g_reidx ru _).symm
  have hB_ru : payload B = pay ru.stage (fun r => mv (ru r)) := hB.trans (pay_reidx ru mv).symm
  have hp := WorkshopV_mount_plain W (W.both (some i)) htag
    ⟨ru.stage, fun r => Raw.LeafV u (pLvl u (some i)) (jv (ru r)) (kv (ru r)),
      fA, dA, fun r => mv (ru r), hAt_ru, hfA, hdA, hB_ru, hunit_ev⟩
    (WorkshopV_coarse W (some i) c)
  refine ⟨⟨⟨WorkshopV_both_on W (some i) B, hp.pure, hp.rat, hp.unit⟩,
    WorkshopV_sided_tri W (some i) hs, fun x y g hne => ?_⟩,
    WorkshopV_sided_turn W l S (some i) hs⟩
  letI : HIdx (HFin (pJ u D.n s none)) := hidxHFin (pJ u D.n s none)
  have h1 : Op.coeff (Op.inflate (W.both (some i)) (Op.ofMatrix (G := Gate) B)) x y g ≠ 0 := by
    rwa [← JetsExt.mount_apply]
  have hfl : hpOrth (W.both (some i)) W.fl := hpOrth_symm (WorkshopV_orth_fl_both W i)
  exact OpAlg.diag_inflate hfl h1

private lemma formalOp_eq_mount (W : WorkshopV D s) (J : ArchKitV D.arena)
    (i : Fin (pCap u)) (e : Fin u.dim) {st : Stage} {jv kv : Sample → ℕ}
    (hj : pJ u D.n s (some i) = germ st jv) (hk : pK u D.n s = germ st kv)
    (hM : (HMatrix (WheelIdx D s (some i)) (WheelIdx D s (some i)) D.K).token =
      GermKit.g st (fun r => RawExt.LeafMatV u (pLvl u (some i)) (jv r) (kv r) D.K)) :
    let O : LeafOp D s (some i) := fromPayload _
      (pay st (fun r => J.formal (pLvl u (some i)) (jv r) (kv r) e))
      ((tok_pay ..).trans hM.symm)
    Op.inflate (W.both (some i))
      (J.formalOp (pLvl u (some i)) (pJ u D.n s (some i)) (pK u D.n s) e) =
      JetsExt.mount (W.both (some i)) O := by
  intro O
  have hO_pay : payload O = pay st (fun r => J.formal (pLvl u (some i)) (jv r) (kv r) e) :=
    payload_fromPayload' _ _
  rw [JetsExt.mount_apply]
  refine congrArg (Op.inflate (W.both (some i))) ?_
  change Op.ofMatrix (G := Gate) _ = Op.ofMatrix (G := Gate) O
  refine congrArg (Op.ofMatrix (G := Gate)) ?_
  let s1 := (support (germEquiv ℕ (pJ u D.n s (some i)))).joint (support (germEquiv ℕ (pK u D.n s)))
  let pj1 := support_le (d := germEquiv ℕ (pJ u D.n s (some i))) (j := s1) (Stage.le_joint_left ..)
  let pk1 := support_le (d := germEquiv ℕ (pK u D.n s)) (j := s1) (Stage.le_joint_right ..)
  let jv1 := pj1.choose; have hj1 := pj1.choose_spec
  let kv1 := pk1.choose; have hk1 := pk1.choose_spec
  have hj1' : pJ u D.n s (some i) = germ s1 jv1 :=
    (germEquiv ℕ).injective (by simpa [germ] using hj1.symm)
  have hk1' : pK u D.n s = germ s1 kv1 :=
    (germEquiv ℕ).injective (by simpa [germ] using hk1.symm)
  refine (HMatrix (WheelIdx D s (some i)) (WheelIdx D s (some i)) D.K).store.injective
    (Subtype.ext ?_)
  have hM1 : (HMatrix (WheelIdx D s (some i)) (WheelIdx D s (some i)) D.K).token =
      GermKit.g s1 (fun r => RawExt.LeafMatV u (pLvl u (some i)) (jv1 r) (kv1 r) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, wheel_tok_g u D.n s (some i) hj1' hk1']; rfl
  have hL : payload (fromPayload (HMatrix (ProdObj (HCoordV u (pLvl u (some i)) (pJ u D.n s (some i)))
      (HFin (pK u D.n s))) (ProdObj (HCoordV u (pLvl u (some i)) (pJ u D.n s (some i)))
      (HFin (pK u D.n s))) D.K)
      (pay s1 (fun r => J.formal (pLvl u (some i)) (jv1 r) (kv1 r) e))
      ((tok_pay ..).trans hM1.symm)) =
      pay s1 (fun r => J.formal (pLvl u (some i)) (jv1 r) (kv1 r) e) :=
    payload_fromPayload' _ _
  let w := s1.joint st
  let q0 : Reidx s1 := Reidx.grow (k := w) (Stage.le_joint_left ..)
  let q1 : Reidx st := Reidx.grow (k := w) (Stage.le_joint_right ..)
  have ej : ∀ᶠ r in base w, jv1 (q0 r) = jv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 jv1).trans (hj1'.symm.trans (hj.trans (germ_reidx q1 jv).symm)))
  have ek : ∀ᶠ r in base w, kv1 (q0 r) = kv (q1 r) :=
    germ_eq_iff.mp ((germ_reidx q0 kv1).trans (hk1'.symm.trans (hk.trans (germ_reidx q1 kv).symm)))
  change payload _ = payload O
  rw [hL, hO_pay, ← pay_reidx q0, ← pay_reidx q1]
  apply geq.mpr
  refine (ej.and ek).mono fun r ⟨e1, e2⟩ => ?_
  dsimp only
  generalize jv1 (q0 r) = j1 at e1 ⊢; generalize jv (q1 r) = j2 at e1 ⊢
  generalize kv1 (q0 r) = k1 at e2 ⊢; generalize kv (q1 r) = k2 at e2 ⊢
  subst e1; subst e2; rfl

private lemma formalOp_rat (W : WorkshopV D s) (J : ArchKitV D.arena)
    (i : Fin (pCap u)) (e : Fin u.dim) {st : Stage} {jv kv : Sample → ℕ}
    (hj : pJ u D.n s (some i) = germ st jv) (hk : pK u D.n s = germ st kv)
    (hAt : (WheelIdx D s (some i)).token =
      GermKit.g st (fun r => Raw.LeafV u (pLvl u (some i)) (jv r) (kv r)))
    (O : LeafOp D s (some i))
    (hO_pay : payload O = pay st (fun r => J.formal (pLvl u (some i)) (jv r) (kv r) e)) :
    Op.Rat D.n (JetsExt.mount (W.both (some i)) O) := by
  obtain ⟨sn, nv, hnv⟩ := hy_single_germ D.n
  obtain ⟨sf, jf, hjf, hfg⟩ := WorkshopV_late W (some i) J.formal_good
  let ww := st.joint (sn.joint sf)
  let q0 : Reidx st := Reidx.grow (k := ww) (Stage.le_joint_left ..)
  let qn : Reidx sn := Reidx.grow (k := ww)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  let qf : Reidx sf := Reidx.grow (k := ww) (Stage.le_joint_right .. |>.trans (Stage.le_joint_right ..))
  have ej_n : ∀ᶠ r in base ww, jv (q0 r) = upDy ((nv (qn r) : ℝ) * pJScale u s (some i)) := by
    have hpj : pJ u D.n s (some i) = germ sn (fun r => upDy ((nv r : ℝ) * pJScale u s (some i))) := by
      unfold pJ dyLen; rw [← hnv, hyMap_germ]
    exact germ_eq_iff.mp ((germ_reidx q0 jv).trans (hj.symm.trans (hpj.trans (germ_reidx qn _).symm)))
  have ej_f : ∀ᶠ r in base ww, jv (q0 r) = jf (qf r) :=
    germ_eq_iff.mp ((germ_reidx q0 jv).trans (hj.symm.trans (hjf.trans (germ_reidx qf jf).symm)))
  have hfg_w : ∀ᶠ r in base ww,
      FormalGoodV D.arena u.D (jv (q0 r)) (kv (q0 r))
        (J.formal u.D (jv (q0 r)) (kv (q0 r)) e) :=
    (ej_n.and (ej_f.and ((eventually_reidx_iff qf _).mpr hfg))).mono fun r ⟨hn, hf, hg⟩ => by
      rw [hf]
      exact hg (hf ▸ hn ▸ (upDySpec _).2.1) (kv (q0 r)) e
  have hb_eq : (hnatToReal (pJ u D.n s (some i)) + hnatToReal (pK u D.n s)) * std (u.L ^ 2) =
      germ ww (fun r => ((jv (q0 r) : ℝ) + kv (q0 r)) * u.L ^ 2) := by
    rw [hj.trans (germ_reidx q0 jv).symm, hk.trans (germ_reidx q0 kv).symm,
      hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, germ_add,
      show std (u.L ^ 2) = germ ww (fun _ => u.L ^ 2) from (germ_const ww _).symm]
    change germ ww _ * germ ww _ = _
    rw [germ_mul]
  have hAtw := hAt.trans (g_reidx q0 _).symm
  have hMpw := (OpExt.ofMatrix_pay (K := D.K) (G := Gate) hAt hO_pay).trans (pay_reidx q0 _).symm
  have hbdd : OpAlg.Bdd (Op.ofMatrix (G := Gate) O)
      ((hnatToReal (pJ u D.n s (some i)) + hnatToReal (pK u D.n s)) * std (u.L ^ 2)) :=
    (OpAlg.bdd_iff_pay hAtw hMpw hb_eq).mpr (hfg_w.mono fun r hg p q g₀ v => by
      change ‖v ((Finsupp.single (1 : Gate)
        (J.formal (pLvl u (some i)) (jv (q0 r)) (kv (q0 r)) e p q)) g₀)‖ ≤ _
      rw [Finsupp.single_apply]
      split_ifs
      · refine (hg.bound p q v).trans (Real.exp_le_exp.mpr ?_)
        have hL2 : 0 ≤ u.L ^ 2 := sq_nonneg _
        have hle : (jv (q0 r) : ℝ) + (q.2.val : ℝ) - (p.2.val : ℝ) ≤
            (jv (q0 r) : ℝ) + (kv (q0 r) : ℝ) := by
          have h1 : (q.2.val : ℝ) ≤ kv (q0 r) := by exact_mod_cast q.2.isLt.le
          have h2 : (0 : ℝ) ≤ p.2.val := Nat.cast_nonneg _
          linarith
        exact mul_le_mul_of_nonneg_right hle hL2
      · simpa using Real.exp_nonneg _)
  have hpure : (Op.ofMatrix (G := Gate) O).Pure := OpAlg.pure_ofMatrix O
  have hint : (Op.ofMatrix (G := Gate) O).Integral :=
    (OpExt.integral_iff_pay hAtw hMpw).mpr (hfg_w.mono fun r hg p q g₀ => by
      change IsIntegral ℤ ((Finsupp.single (1 : Gate)
        (J.formal (pLvl u (some i)) (jv (q0 r)) (kv (q0 r)) e p q)) g₀)
      rw [Finsupp.single_apply]
      split_ifs
      · exact hg.integral p q
      · exact isIntegral_zero)
  have hb_nn : (0 : Hy ℝ) ≤ (hnatToReal (pJ u D.n s (some i)) + hnatToReal (pK u D.n s)) * std (u.L ^ 2) := by
    rw [hb_eq, show (0 : Hy ℝ) = germ ww (fun _ => (0 : ℝ)) from (germ_const ww 0).symm]
    exact germ_le_iff.mpr (Eventually.of_forall fun _ => by positivity)
  have hgr := WorkshopV_coarse W (some i) (u.L ^ 2)
  have hnpos : 0 < hnatToReal D.n := cast_pos (Fits.large D.S (n := D.n))
  have hM_good : (Op.ofMatrix (G := Gate) O).Good D.n := by
    refine ⟨OpAlg.finiteSupport_of_pure hpure, hint, ?_⟩
    obtain ⟨m, hm⟩ := hgr
    refine ⟨m, ?_⟩
    rw [abs_of_nonneg (OpAlg.logHouse_nonneg _), abs_of_pos hnpos]
    rw [abs_of_nonneg hb_nn, abs_of_pos hnpos] at hm
    exact (hbdd.logHouse_le hb_nn).trans hm
  rw [JetsExt.mount_apply]
  exact OpAlg.Good.rat ((OpAlg.inflate_good (W.both (some i)) D.n (Op.ofMatrix (G := Gate) O)).mpr hM_good)

private lemma ord_rat_sub (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (i : Fin (pCap u)) {P : D.arena.Zone} (hp : (F.table (some i)).Site P)
    (a b : FactoryExt.Path F (some i))
    {L O R E_mat : LeafOp D s (some i)}
    (hL : Op.Rat D.n (JetsExt.mount (W.both (some i)) L))
    (hO : Op.Rat D.n (JetsExt.mount (W.both (some i)) O))
    (hR : Op.Rat D.n (JetsExt.mount (W.both (some i)) R))
    (hE_eq : Op.ofMatrix (G := Gate)
      (WorkshopV_rawMat (s := s) F (some i) P b -
        L * O * R * WorkshopV_rawMat (s := s) F (some i) P a) =
      Op.ofMatrix (G := Gate) E_mat) :
    Op.Rat D.n (JetsExt.mount (W.both (some i)) E_mat) := by
  have hb := WorkshopV_raw_rat W F (some i) hp b
  have ha := WorkshopV_raw_rat W F (some i) hp a
  rw [leaf_raw_eq_mount] at hb ha
  have hsub := OpAlg.Rat.sub hb (OpAlg.Rat.mul (OpAlg.Rat.mul (OpAlg.Rat.mul hL hO) hR) ha)
  rw [← leaf_mount_mul_sub, ← leaf_mount_mul_sub, ← leaf_mount_mul_sub, ← leaf_mount_sub] at hsub
  rwa [JetsExt.mount_apply, ← hE_eq, ← JetsExt.mount_apply]

private lemma ord_hE_eq (F : Raw.Factory D.arena)
    (i : Fin (pCap u)) {P : D.arena.Zone}
    (a b : FactoryExt.Path F (some i)) (e : Fin u.dim)
    {st : Stage} {jv kv : Sample → ℕ}
    (hj : pJ u D.n s (some i) = germ st jv) (hk : pK u D.n s = germ st kv)
    (hAt : (WheelIdx D s (some i)).token =
      GermKit.g st (fun r => Raw.LeafV u (pLvl u (some i)) (jv r) (kv r)))
    (Lv Rv : ∀ r, RawExt.LeafMatV u (pLvl u (some i)) (jv r) (kv r) D.K)
    {L R O E_mat : LeafOp D s (some i)}
    (hL_pay : payload L = pay st Lv) (hR_pay : payload R = pay st Rv)
    (hO_pay : payload O = pay st (fun r => F.arch.formal (pLvl u (some i)) (jv r) (kv r) e))
    (hE_pay : payload E_mat = pay st (fun r =>
      (F.table (some i)).forward P b (jv r) (kv r) -
        Lv r * F.arch.formal (pLvl u (some i)) (jv r) (kv r) e * Rv r *
          (F.table (some i)).forward P a (jv r) (kv r))) :
    Op.ofMatrix (G := Gate)
      (WorkshopV_rawMat (s := s) F (some i) P b -
        L * O * R * WorkshopV_rawMat (s := s) F (some i) P a) =
      Op.ofMatrix (G := Gate) E_mat := by
  have hAb_pay := WorkshopV_rawMat_pay (s := s) F (some i) P b hj hk
  have hAa_pay := WorkshopV_rawMat_pay (s := s) F (some i) P a hj hk
  obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok hAt
  have hAt' := hAt.trans (g_reidx ru _).symm
  rw [OpAlg.ofMatrix_sub, OpAlg.ofMatrix_mul, OpAlg.ofMatrix_mul, OpAlg.ofMatrix_mul]
  have hLp := (OpExt.ofMatrix_pay (K := D.K) (G := Gate) hAt hL_pay).trans (pay_reidx ru _).symm
  have hOp := (OpExt.ofMatrix_pay (K := D.K) (G := Gate) hAt hO_pay).trans (pay_reidx ru _).symm
  have hRp := (OpExt.ofMatrix_pay (K := D.K) (G := Gate) hAt hR_pay).trans (pay_reidx ru _).symm
  have hAp := (OpExt.ofMatrix_pay (K := D.K) (G := Gate) hAt hAa_pay).trans (pay_reidx ru _).symm
  have hBp := (OpExt.ofMatrix_pay (K := D.K) (G := Gate) hAt hAb_pay).trans (pay_reidx ru _).symm
  have hm1 := OpExt.mul_pay hAt' hfA hdA hLp hOp
  have hm2 := OpExt.mul_pay hAt' hfA hdA hm1 hRp
  have hm3 := OpExt.mul_pay hAt' hfA hdA hm2 hAp
  exact OpAlg.op_eq_of_pay (OpExt.sub_pay hAt' hBp hm3)
    ((OpExt.ofMatrix_pay (K := D.K) (G := Gate) hAt hE_pay).trans (pay_reidx ru _).symm)
    (Eventually.of_forall fun r => by
      letI := fA r; letI := dA r
      rw [ofMatrix_mul_single, ofMatrix_mul_single, ofMatrix_mul_single]
      have hm : ∀ (f1 f2 : Fintype (Raw.LeafV u (pLvl u (some i)) (jv (ru r)) (kv (ru r))))
          (X1 X2 X3 X4 : Matrix (Raw.LeafV u (pLvl u (some i)) (jv (ru r)) (kv (ru r)))
            (Raw.LeafV u (pLvl u (some i)) (jv (ru r)) (kv (ru r))) D.K),
          (letI := f1; X1 * X2 * X3 * X4) = (letI := f2; X1 * X2 * X3 * X4) := by
        intro f1 f2 _ _ _ _; cases Subsingleton.elim f1 f2; rfl
      have hmul := hm (fA r)
        (instFintypeProd (CoordV u (pLvl u (some i)) (jv (ru r))) (Fin (kv (ru r))))
        (Lv (ru r)) (F.arch.formal (pLvl u (some i)) (jv (ru r)) (kv (ru r)) e)
        (Rv (ru r)) ((F.table (some i)).forward P a (jv (ru r)) (kv (ru r)))
      funext p q
      rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
        Matrix.sub_apply, hmul, ← MonoidAlgebra.single_sub])

private lemma ord_short {A : Obj.{0}} [HIdx A]
    {st : Stage} {α : Sample → Type}
    (f0 : ∀ r, Fintype (α r)) (d0 : ∀ r, DecidableEq (α r))
    (mv : ∀ r, Matrix (α r) (α r) D.K)
    (hAt : A.token = GermKit.g st α)
    {ε : ℝ}
    (hrank : ∀ r, letI := f0 r; letI := d0 r;
      ((mv r).rank : ℝ) ≤ ε * (Fintype.card (α r) : ℝ))
    {E_mat : HMatrix A A D.K}
    (hE_pay : payload E_mat = pay st mv) :
    short ε E_mat := by
  obtain ⟨ru, fA, dA, hfA, hdA⟩ := hidx_pay_of_tok hAt
  refine ⟨ru.stage, fun r => α (ru r), fA, dA, fun r => mv (ru r),
    hAt.trans (g_reidx ru _).symm, hfA, hdA, hE_pay.trans (pay_reidx ru _).symm,
    Eventually.of_forall fun r => ?_⟩
  have hconv : ∀ (f1 f2 : Fintype (α (ru r))) (d1 d2 : DecidableEq (α (ru r)))
      (X : Matrix (α (ru r)) (α (ru r)) D.K),
      ((letI := f1; letI := d1; (X.rank : ℝ)) ≤ ε * (letI := f1; (Fintype.card (α (ru r)) : ℝ))) →
      ((letI := f2; letI := d2; (X.rank : ℝ)) ≤ ε * (letI := f2; (Fintype.card (α (ru r)) : ℝ))) := by
    intro f1 f2 d1 d2 _ hh; cases Subsingleton.elim f1 f2; cases Subsingleton.elim d1 d2; exact hh
  exact hconv (f0 (ru r)) (fA r) (d0 (ru r)) (dA r) (mv (ru r)) (hrank (ru r))

lemma WorkshopV_step_ord (W : WorkshopV D s)
    (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
    (i : Fin (pCap u)) {P : D.arena.Zone}
    (hp : (F.table (some i)).Site P)
    {a b : FactoryExt.Path F (some i)}
    {e : Fin u.dim} {c : ℝ}
    (h : ∀ᶠ j in atTop, RawExt.Table_Link (F.table (some i)) F.arch P a b e c j) :
    StepV W F.arch l S (WorkshopV_term W F l S (some i) P a)
      (WorkshopV_term W F l S (some i) P b) := by
  obtain ⟨st0, jv0, hj0, hlate⟩ := WorkshopV_late W (some i) h
  obtain ⟨rj, _, hgood⟩ := reindex_of_eventually hlate
  let st := rj.stage.joint (support (germEquiv ℕ (pK u D.n s)))
  let aj : Reidx rj.stage := Reidx.grow (k := st) (Stage.le_joint_left ..)
  obtain ⟨kv, hk0⟩ := support_le (d := germEquiv ℕ (pK u D.n s)) (j := st)
    (Stage.le_joint_right ..)
  let jv := fun r => jv0 (rj (aj r))
  have hj : pJ u D.n s (some i) = germ st jv := hj0.trans (germ_reidx (rj.comp aj) jv0).symm
  have hk : pK u D.n s = germ st kv :=
    (germEquiv ℕ).injective (by simpa [germ] using hk0.symm)
  have hAt := wheel_tok_g u D.n s (some i) hj hk
  choose Lv Rv hL_tr hR_tr hrank using fun r => hgood (aj r) (kv r)
  have hM : (HMatrix (WheelIdx D s (some i)) (WheelIdx D s (some i)) D.K).token =
      GermKit.g st (fun r => RawExt.LeafMatV u (pLvl u (some i)) (jv r) (kv r) D.K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, hAt]; rfl
  let L : LeafOp D s (some i) := fromPayload _ (pay st Lv) ((tok_pay ..).trans hM.symm)
  let R : LeafOp D s (some i) := fromPayload _ (pay st Rv) ((tok_pay ..).trans hM.symm)
  let O : LeafOp D s (some i) := fromPayload _
    (pay st (fun r => F.arch.formal (pLvl u (some i)) (jv r) (kv r) e))
    ((tok_pay ..).trans hM.symm)
  have hL : OM i c L := ⟨st, jv, kv, hj, hk, Lv, payload_fromPayload' _ _, Eventually.of_forall hL_tr⟩
  have hR : OM i c R := ⟨st, jv, kv, hj, hk, Rv, payload_fromPayload' _ _, Eventually.of_forall hR_tr⟩
  obtain ⟨sl, tl⟩ := om_side W l S i hL
  obtain ⟨sr, tr⟩ := om_side W l S i hR
  left
  refine ⟨i, e, JetsExt.mount (W.both (some i)) L, JetsExt.mount (W.both (some i)) R, sl, sr, ?_⟩
  rw [← tl, ← tr, ← WorkshopV_turn_testO W F.arch l S i e, ← WorkshopV_turn_raw,
    ← WorkshopV_turn_raw, ← map_mul, ← map_mul, ← map_mul, ← map_sub]
  have hO_pay : payload O =
      pay st (fun r => F.arch.formal (pLvl u (some i)) (jv r) (kv r) e) := payload_fromPayload' _ _
  have hO_eq : Op.inflate (W.both (some i))
      (F.arch.formalOp (pLvl u (some i)) (pJ u D.n s (some i)) (pK u D.n s) e) =
      JetsExt.mount (W.both (some i)) O :=
    formalOp_eq_mount W F.arch i e hj hk hM
  rw [hO_eq, leaf_raw_eq_mount, leaf_raw_eq_mount,
    ← leaf_mount_mul_sub, ← leaf_mount_mul_sub, ← leaf_mount_mul_sub, ← leaf_mount_sub]
  let A_b := WorkshopV_rawMat (s := s) F (some i) P b
  let A_a := WorkshopV_rawMat (s := s) F (some i) P a
  let E_mat : LeafOp D s (some i) := fromPayload _
    (pay st (fun r => (F.table (some i)).forward P b (jv r) (kv r) -
      Lv r * F.arch.formal (pLvl u (some i)) (jv r) (kv r) e * Rv r *
        (F.table (some i)).forward P a (jv r) (kv r)))
    ((tok_pay ..).trans hM.symm)
  have hE_pay : payload E_mat =
      pay st (fun r => (F.table (some i)).forward P b (jv r) (kv r) -
        Lv r * F.arch.formal (pLvl u (some i)) (jv r) (kv r) e * Rv r *
          (F.table (some i)).forward P a (jv r) (kv r)) := payload_fromPayload' _ _
  have hE_eq := ord_hE_eq F i a b e hj hk hAt Lv Rv (L := L) (R := R) (O := O) (E_mat := E_mat)
    (payload_fromPayload' _ _) (payload_fromPayload' _ _) hO_pay hE_pay
  have hshort := ord_short (fun r => inferInstance) (fun r => inferInstance) _ hAt hrank hE_pay
  have hO_rat : Op.Rat D.n (JetsExt.mount (W.both (some i)) O) :=
    formalOp_rat W F.arch i e hj hk hAt O hO_pay
  have hrat_sub : Op.Rat D.n (JetsExt.mount (W.both (some i)) E_mat) :=
    ord_rat_sub W F i hp a b sl.plain.rat hO_rat sr.plain.rat hE_eq
  have hturn_eq : JetsExt.mount (W.both (some i)) (A_b - L * O * R * A_a) =
      JetsExt.mount (W.both (some i)) E_mat := by
    rw [JetsExt.mount_apply, JetsExt.mount_apply, hE_eq]
  rw [hturn_eq]
  exact WorkshopV_turn_low W l S (some i) (W.both (some i)) hshort hrat_sub

lemma WorkshopV_leg (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (i : pIndex u) {P : D.arena.Zone}
    (hp : letI := D.nf; letI := D.gal; (F.table i).Site P)
    (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) :
    letI := D.nf; letI := D.gal
    ∃ b : ℕ → FactoryExt.Path F i, b 0 = FactoryExt.quiet F i ∧ b (2 * u.dim) = a ∧
      ∀ n < 2 * u.dim, StepV W F.arch l S
        (WorkshopV_term W F l S i P (b n)) (WorkshopV_term W F l S i P (b (n + 1))) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  cases i with
  | none =>
    refine ⟨fun n => if n = 0 then FactoryExt.quiet F none else a, if_pos rfl,
      if_neg (by have := u.dim_pos; omega), ?_⟩
    rintro (_ | n) _
    · exact WorkshopV_step_fek W F l S hp a
    · exact StepV_refl _
  | some i =>
    obtain ⟨b, h0, hf, h⟩ := RawExt.Table_walk (F.table (some i)) rfl (F.calibrated _) hp a
    refine ⟨b, h0, hf, fun n hn => ?_⟩
    rcases h n hn with e | ⟨_, _, h⟩
    · rw [e]; exact StepV_refl _
    · exact WorkshopV_step_ord W F l S i hp h

/-! ## `Walk`: changing terms along the wheel -/

private lemma change_one (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (σ : D.script.Br) (P : pIndex u → D.arena.Zone)
    (hp : letI := D.nf; letI := D.gal; ∀ i, (F.table i).Site (P i))
    {A B : List (pIndex u)} {i : pIndex u} (he : wheelV u = A ++ i :: B)
    {b : letI := D.nf; letI := D.gal; FactoryExt.Paths F}
    (hq : letI := D.nf; letI := D.gal; ∀ j, j ∉ i :: B → b j = FactoryExt.quiet F j)
    {x y : letI := D.nf; letI := D.gal; FactoryExt.Path F i}
    (h : StepV W F.arch l S (WorkshopV_term W F l S i (P i) x)
      (WorkshopV_term W F l S i (P i) y)) :
    StepV W F.arch l S (WorkshopV_ride W F l S σ P (Function.update b i x))
      (WorkshopV_ride W F l S σ P (Function.update b i y)) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  let f j z := WorkshopV_term W F l S j (P j) z
  let Z := OpAlg.run (A ++ B) (fun j => f j (b j)) * Op.gate ((permV D l σ)⁻¹)
  have e z : WorkshopV_ride W F l S σ P (Function.update b i z) = f i z * Z := by
    obtain ⟨_, nd, disj⟩ := List.nodup_append.mp (he ▸ wheel_ndV u)
    have left j (hj : j ∈ A) : j ∉ i :: B := fun h => disj j hj j h rfl
    have ne j (hj : j ∈ A) : j ≠ i := fun h => left j hj (List.mem_cons.mpr (.inl h))
    have c : Commute (OpAlg.run A (fun j => f j (b j))) (f i z) := by
      refine (OpAlg.run_commute fun j hj => ?_).symm
      rw [hq j (left j hj)]
      exact (WorkshopV_center_term W F l S (ne j hj) (hp j) _ _).symm
    have run_eq (L : List (pIndex u)) (h : ∀ j ∈ L, j ≠ i) :
        OpAlg.run L (fun j => f j (Function.update b i z j)) = OpAlg.run L (fun j => f j (b j)) :=
      OpAlg.run_congr fun j hj => congrArg _ (Function.update_of_ne (h j hj) ..)
    change OpAlg.run (wheelV u) (fun j => f j (Function.update b i z j)) * _ = _
    rw [he, OpAlg.run_append, OpAlg.run_cons, run_eq A ne,
      run_eq B (fun j hj he => (List.nodup_cons.mp nd).1 (he ▸ hj)),
      Function.update_self, c.left_comm, mul_assoc]
    change f i z * ((OpAlg.run A (fun j => f j (b j)) * OpAlg.run B (fun j => f j (b j))) *
        Op.gate ((permV D l σ)⁻¹)) = _
    rw [← OpAlg.run_append A B (fun j => f j (b j))]
  rw [e, e]
  refine StepV_mul_right h ?_ ?_
  · exact OpAlg.Rat.mul
      (OpAlg.run_closed OpAlg.rat_one OpAlg.Rat.mul
        (fun j => WorkshopV_term_rat W F l S j (hp j) (b j)))
      (OpAlg.Good.rat (OpAlg.good_gate _))
  · exact TriV_mul W
      (OpAlg.run_closed (TriV_one W) (TriV_mul W)
        (fun j => WorkshopV_term_tri W F l S j (b j) (hp j)))
      (TriV_gate W _)

private lemma sequence (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (σ : D.script.Br) (P : pIndex u → D.arena.Zone)
    (hp : letI := D.nf; letI := D.gal; ∀ i, (F.table i).Site (P i))
    {A B : List (pIndex u)} (he : wheelV u = A ++ B)
    {b : letI := D.nf; letI := D.gal; FactoryExt.Paths F}
    (hq : letI := D.nf; letI := D.gal; ∀ j, j ∉ B → b j = FactoryExt.quiet F j) :
    Via (fun x y => StepV W F.arch l S (WorkshopV_ride W F l S σ P x)
        (WorkshopV_ride W F l S σ P y))
      (2 * u.dim * B.length) (FactoryExt.quiet F) b := by
  letI := D.nf; letI := D.gal
  induction B generalizing A b with
  | nil =>
    rw [List.length_nil, mul_zero]
    exact ⟨fun _ => b, funext fun j => hq j (by simp), rfl, by simp⟩
  | cons i B ih =>
    rw [List.length_cons, mul_add, mul_one]
    apply Via_append (y := Function.update b i (FactoryExt.quiet F i))
    · refine ih (A := A ++ [i]) (by simpa using he) (fun j hj => ?_)
      by_cases h : j = i
      · subst j; exact Function.update_self ..
      · rw [Function.update_of_ne h]
        exact hq j (by simp [h, hj])
    · obtain ⟨a, h0, hf, h⟩ := WorkshopV_leg W F l S i (hp i) (b i)
      exact ⟨fun n => Function.update b i (a n), congrArg _ h0, by simp [hf],
        fun n hn => change_one W F l S σ P hp he hq (h n hn)⟩

lemma WorkshopV_close (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena)
    (l : LayoutV u M) (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (σ : D.script.Br) (P : pIndex u → D.arena.Zone)
    (hp : letI := D.nf; letI := D.gal; ∀ i, (F.table i).Site (P i))
    (b : letI := D.nf; letI := D.gal; FactoryExt.Paths F) :
    CloseV W F.arch l S (WorkshopV_ride W F l S σ P (FactoryExt.quiet F))
      (WorkshopV_ride W F l S σ P b) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  have h := sequence W F l S σ P hp (A := []) (B := wheelV u) rfl (b := b) (by
    intro j hj; exfalso; exact hj (by cases j <;> simp [wheelV]))
  rw [wheel_lengthV] at h
  obtain ⟨f, h0, hf, h⟩ := h
  refine ⟨WorkshopV_eligible W F l S hp σ b,
    fun n => WorkshopV_ride W F l S σ P (f n),
    congrArg _ h0, congrArg _ hf,
    fun n => ⟨WorkshopV_eligible W F l S hp σ (f n), ?_⟩, h⟩
  exact TriV_mul W
    (OpAlg.run_closed (TriV_one W) (TriV_mul W)
      (fun j => WorkshopV_term_tri W F l S j (f n j) (hp j)))
    (TriV_gate W _)

end WorkshopBody

end JetsW3

end Conjectures.Bsd.ShaAvJetsComplete
