import Conjectures.Bsd.ShaAvJetsComplete.M06FiniteApi

/-!
Replication of finite packets and near-full packing into the standard pad
(`Replicate` + `Packing`), culminating in `Raw.Theory.directory`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/{Replicate,Packing}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete.Raw

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical

variable {I J : Type} {u : ParamV} {K : Amb} {d j : ℕ}

section PadLemmas
variable [DecidableEq J] (t : Tile I J)

lemma Based.pad {M : Matrix I I ℂ} (h : Based K M) : Based K (t.pad M 1) := by
  intro x y
  rcases t.entry x y with ⟨s, r, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hf
  · rw [Tile.pad_put]
    exact h ..
  · simp
  · simp [hf.pad]

lemma Cost.pad {c} {M : Matrix I I ℂ} (h : Cost M c) : Cost (t.pad M 1) c := by
  obtain ⟨f, hf, h0, hc, h⟩ := h
  refine ⟨f, hf, h0, hc, fun w x y => ?_⟩
  rcases t.entry x y with ⟨s, r, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hp
  · rw [Tile.pad_put]
    exact h ..
  · simp [h0]
  · simp [hp.pad, Real.exp_nonneg]

section
variable {M : Matrix I I (PowerSeries ℂ)} {c : ℝ}

private lemma coeff_pad {w : World} {n : ℕ} (hc : 0 ≤ c)
    (h : ∀ x y, w.v (PowerSeries.coeff n (M x y)) ≤ Real.exp c) (x y) :
    w.v (PowerSeries.coeff n (t.pad M 1 x y)) ≤ Real.exp c := by
  rcases t.entry x y with ⟨s, r, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hp
  · rw [Tile.pad_put]
    exact h ..
  · rw [Tile.pad_spare, Pi.one_apply, PowerSeries.coeff_one]
    split
    · simp only [map_one, Real.one_le_exp_iff]
      exact hc
    · simp [Real.exp_nonneg]
  · simp [hp.pad, Real.exp_nonneg]

lemma SeriesCost.pad (h : SeriesCost j M c) : SeriesCost j (t.pad M 1) c := by
  obtain ⟨f, hf, h0, hc, h⟩ := h
  exact ⟨f, hf, h0, hc, fun w x y n =>
    coeff_pad t (mul_nonneg (by positivity) (h0 w)) (fun _ _ => h ..) x y⟩

lemma SlopedCost.pad {slope} (h : SlopedCost j slope M c) :
    SlopedCost j slope (t.pad M 1) c := by
  obtain ⟨hs, hs0, f, hf, h0, hc, h⟩ := h
  refine ⟨hs, hs0, f, hf, h0, hc, fun w x y n => coeff_pad t ?_ (fun _ _ => h ..) x y⟩
  exact add_nonneg (mul_nonneg (by positivity) (h0 w)) (mul_nonneg (by positivity) (hs0 w))

end

variable {q : Nat.Primes} {e : ℂ ≃+* Cp q}

lemma Records.pad {N : Type} {Y : N → Polynomial ℂ}
    {M : N → Matrix I I (PowerSeries ℂ)} (h : Records K e Y M) :
    Records K e Y (fun i => t.pad (M i) 1) := by
  intro k x y
  rcases t.entry x y with ⟨s, r, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hp
  · simp only [Tile.pad_put]
    exact h ..
  · exact ⟨1, one_mem _, by simp⟩
  · exact ⟨0, zero_mem _, by simp [hp.pad]⟩

variable [DecidableEq I] [Fintype I] [Fintype J]

lemma LocalGL.pad {M : Matrix I I ℂ} (h : LocalGL e M) :
    LocalGL e (t.pad M 1) := by
  refine ⟨fun x y => ?_, ?_⟩
  · letI : Fact q.val.Prime := ⟨q.property⟩
    rcases t.entry x y with ⟨s, r, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hp
    · rw [Tile.pad_put]
      exact h.entry ..
    · simp
    · simp [hp.pad]
  · letI : Fact q.val.Prime := ⟨q.property⟩
    simp [Tile.det_pad, h.det]

lemma Tile.press (M : Matrix I I (PowerSeries ℂ)) (k : ℕ) :
    Jet.press k (t.pad M 1) = (t.post (Fin k)).pad (Jet.press k M) 1 := by
  refine Matrix.ext ?_
  rintro ⟨x, a⟩ ⟨y, b⟩
  rw [Jet.press_coeff]
  dsimp only
  rcases t.entry x y with ⟨s, r, c, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | hp
  · rw [pad_put]
    exact (((t.post _).pad_put _ _ s (r, a) (c, b)).trans (Jet.press_coeff k M _ _)).symm
  · rw [pad_spare, Pi.one_apply, PowerSeries.coeff_one, pad_post_spare]
    split_ifs <;> first | rfl | omega
  · rw [hp.pad, (hp.post a b).pad]
    simp

end PadLemmas

section LocPad
variable [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
    [DecidableEq J] [Fintype I] [Fintype J]

lemma Localized.pad {M : Matrix I I ℂ}
    {r : I → ℕ} {r' : J → ℕ} {p : I → pGrid u d} {p' : J → pGrid u d}
    {v ε τ R} (h : Localized A j r p v ε τ R M) (t : Tile I J)
    (hr : ∀ s x, r' (t.put s x) = r x) (hp : ∀ s x, p' (t.put s x) = p x)
    (hn : 0 < t.n) (hε : 0 ≤ ε) (hd : t.Dense ε) :
    Localized A j r' p' v (ε + ε) τ R (t.pad M 1) := by
  intro w
  obtain ⟨e, he, h⟩ := h w
  refine ⟨e, he, fun a ha hb => ?_⟩
  obtain ⟨src, dst, h0, hs, ht, F, hF, h⟩ := h a ha (fun x y => by
    simpa only [Tile.pad_put, hr] using hb (t.put ⟨0, hn⟩ x) (t.put ⟨0, hn⟩ y))
  let g (x : t.Spare) := if dst (p' x) = src (p' x) then 0 else (1 : ℂ)
  refine ⟨src, dst, h0, hs, ht, t.pad F g, t.rank_ratio hF hε hd g, fun x y => ?_⟩
  rcases t.entry x y with ⟨s, i, j, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hf
  · simpa [hr, hp] using h i j
  · simp [g, Real.exp_nonneg]
  · simp [hf.pad, Real.exp_nonneg]

end LocPad

variable {s s' : Shape}

/-- A replication on shapes, optionally preserving weight and overflow constraints. -/
structure Resize (s s' : Shape) (fek : Prop) extends Tile s.I s'.I where
  weight : fek → ∀ l x y (m : ℕ), 0 < m → s.wt y ≤ s.wt x + m →
    s'.wt (toTile.put l y) ≤ s'.wt (toTile.put l x) + m
  edge : fek → ∀ l x (m : ℕ), s.edge ≤ s.wt x + m →
    s'.edge ≤ s'.wt (toTile.put l x) + m

variable {fek : Prop} (t : Resize s s' fek)

def Resize.slot (u : ParamV) (d : ℕ) : Tile (Slot u d s.I) (Slot u d s'.I) :=
  t.toTile.pre _

def Resize.spur (u : ParamV) (d k : ℕ) : Tile (Spur u d s.I k) (Spur u d s'.I k) :=
  (t.slot u d).post _

variable [NeZero d]

lemma Margin.pad {k : ℕ} {M : Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ} {b}
    (h : Margin K M b) : Margin K ((t.spur u d k).pad M 1) b := by
  refine ⟨h.based.pad _, h.cost.pad _, Tile.unit_pad _ h.unit, fun x y ne => ?_⟩
  rcases (t.spur u d k).entry x y with ⟨l, r, c, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | hf
  · rw [Tile.pad_put] at ne
    exact h.edge _ _ ne
  · exact ⟨rfl, le_rfl⟩
  · exact (ne (hf.pad ..)).elim

variable [NumberField K] [IsGalois ℚ K] {A : ArenaV u K} {D : Domain A d}

def Pack.resize (P : Pack D s) : Pack D s' where
  eval z a := (t.slot u d).pad (P.eval z a) 1
  center z := (t.slot u d).pad (P.center z) 1

variable {P : Pack D s}

lemma Pack.forward_resize (z a k) :
    (P.resize t).forward z a k = (t.spur u d k).pad (P.forward z a k) 1 :=
  (t.slot u d).press _ _

lemma Static.resize (h : Static j P) : Static j (P.resize t) where
  based z hz a x y n := by
    simp only [Pack.resize]
    rcases (t.slot u d).entry x y with ⟨l, r, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hf
    · rw [Tile.pad_put]
      exact h.based z hz ..
    · rw [Tile.pad_spare, Pi.one_apply, PowerSeries.coeff_one]
      split <;> simp
    · simp [hf.pad]
  center z hz a x y := by
    simp only [Pack.resize]
    rcases (t.slot u d).entry x y with ⟨l, r, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hf
    · simp [h.center z hz]
    · simp
    · simp [hf.pad]
  still z hz x y := by
    simp only [Pack.resize]
    rcases (t.slot u d).entry x y with ⟨l, r, c, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hf
    · simp [h.still z hz]
    · simp
    · simp [hf.pad]
  identity := by simp only [Pack.resize, h.identity, Tile.pad_one]
  gl z hz q hq e := (h.gl z hz q hq e).pad _
  price S i hi σ := (h.price S i hi σ).pad _

private lemma L_pos' (u : ParamV) : (0 : ℝ) < u.L := by
  have ht : (1 : ℝ) ≤ (u.t : ℝ) := by
    linarith [u.base.t_big, Real.one_le_exp (show (0 : ℝ) ≤ 1e100 by norm_num)]
  have hlog : Real.log u.X = (u.t : ℝ) * Real.log 2 := by
    change Real.log ((2 ^ u.t : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  change (0 : ℝ) < Real.log u.X * 100
  rw [hlog]
  positivity

private lemma P_eq' (u : ParamV) : u.P = (2 : ℝ) ^ (100 * (u.t * (1 + u.dim))) := by
  unfold ParamV.P ParamV.big Param.P Param.X Param.r Param.pow2Aux
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]

private lemma div_pow_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (n : ℕ) : 0 ≤ c / a ^ n :=
  div_nonneg hc (pow_nonneg ha.le n)

private lemma div_pow_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) : 0 < c / a ^ n :=
  div_pos hc (pow_pos ha n)

private lemma half_div_P_pow_pos (u : ParamV) (n : ℕ) : 0 < (1 : ℝ) / 2 / u.P ^ n := by
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  rw [P_eq' u, ← pow_mul]
  exact div_pos h1 (pow_pos two_pos _)

lemma TestLoc.resize (h : TestLoc j P (1 / 2)) (hn : 0 < t.n)
    (ht : t.toTile.Dense (1 / 2 / u.L ^ 30))
    (hf : t.toTile.Dense (1 / 2 / u.P ^ (160 * Param.A))) :
    TestLoc j (P.resize t) 1 where
  tor hd v := by
    have hL := L_pos' u
    simp only [Pack.resize]
    convert (h.tor hd v).pad (p' := Prod.fst) (r' := fun _ => 0)
      (t.slot u d) (fun _ _ => rfl) (fun _ _ => rfl) hn (by positivity) (ht.pre _) using 1
    ring
  formal hd e k hk := by
    have hε : 0 ≤ (1 / 2 : ℝ) / u.P ^ (160 * Param.A) := by
      rw [P_eq' u]
      exact div_pow_nonneg (pow_pos (by norm_num) _) (by norm_num) _
    rw [Pack.forward_resize]
    have hpad := (h.formal hd e k hk).pad (p' := fun x => x.1.1) (r' := fun x => x.2.val)
      (t.spur u d k) (fun _ _ => rfl) (fun _ _ => rfl) hn hε ((hf.pre _).post _)
    rwa [show (1 / 2 : ℝ) / u.P ^ (160 * Param.A) + (1 / 2 : ℝ) / u.P ^ (160 * Param.A) =
      1 / u.P ^ (160 * Param.A) by ring] at hpad

lemma Step.resize {z a b e c} (h : Step P z a b e j c) :
    Step (P.resize t) z a b e j c := by
  intro k
  obtain ⟨L, R, hL, hR, h⟩ := h k
  refine ⟨_, _, hL.pad t, hR.pad t, ?_⟩
  simp only [Pack.forward_resize, ← Tile.pad_mul, ← Tile.pad_sub, mul_one, sub_self]
  have hε : 0 ≤ (1 : ℝ) / u.P ^ (20 * Param.A) := by
    rw [P_eq' u]
    exact div_pow_nonneg (pow_pos (by norm_num) _) zero_le_one _
  exact Tile.rank_ratio_zero _ h hε

lemma Overlap.resize {z a c} (h : Overlap P z a j c) (hf : fek) :
    Overlap (P.resize t) z a j c := by
  intro k
  obtain ⟨M, hb, hc, hwt, h⟩ := h k
  refine ⟨(t.spur u d k).pad M 1, hb.pad _, hc.pad _, fun x y ne => ?_, ?_⟩
  · rcases (t.spur u d k).entry x y with ⟨l, x, y, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hp
    · rw [Tile.pad_put] at ne
      rcases hwt x y ne with rfl | ⟨he, hlt, hwt⟩
      · exact .inl rfl
      refine .inr ⟨he, hlt, ?_⟩
      change s'.wt (t.put l y.1.2) + (x.2.val : ℝ) ≤ s'.wt (t.put l x.1.2) + y.2.val
      have hwe := t.weight hf l x.1.2 y.1.2 (y.2.val - x.2.val) (Nat.sub_pos_of_lt hlt)
      rw [Nat.cast_sub hlt.le] at hwe
      linarith only [hwe (by linarith only [hwt])]
    · exact .inl rfl
    · exact (ne (hp.pad ..)).elim
  · simp only [Pack.forward_resize, ← Tile.pad_mul, ← Tile.pad_sub, mul_one, sub_self]
    intro x y ne
    rcases (t.spur u d k).entry x y with ⟨l, x, y, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hp
    · rw [Tile.pad_put] at ne
      obtain ⟨hle, hwt⟩ := h x y ne
      refine ⟨hle, ?_⟩
      change s'.edge + (x.2.val : ℝ) ≤ s'.wt (t.put l x.1.2) + y.2.val
      have hwe := t.edge hf l x.1.2 (y.2.val - x.2.val)
      rw [Nat.cast_sub hle] at hwe
      linarith only [hwe (by linarith only [hwt])]
    · simp at ne
    · exact (ne (hp.pad ..)).elim

lemma Solid.resize {s s' : ℕ → Shape} {P : ∀ j, Pack D (s j)} (h : Solid P)
    (t : ∀ j, Resize (s j) (s' j) (d = pdF u)) :
    Solid (fun j => (P j).resize (t j)) where
  static := h.static.mono fun j hj => hj.resize (t j)
  tor hd := (h.tor hd).mono fun j hj v => (hj v).pad ((t j).slot u d)
  formal hd := (h.formal hd).imp fun _ hs =>
    hs.mono fun j hj e => (hj e).pad ((t j).slot u d)
  growth z hz a :=
    (h.growth z hz a).imp fun _ hc => hc.mono fun j hj => hj.pad ((t j).slot u d)
  walk hd z hz a := by
    obtain ⟨b, b0, bn, h⟩ := h.walk hd z hz a
    refine ⟨b, b0, bn, fun i hi => ?_⟩
    rcases h i hi with h | ⟨e, c, h⟩
    · exact .inl h
    · exact .inr ⟨e, c, h.mono fun j hj => hj.resize (t j)⟩
  overlap hd z hz a :=
    (h.overlap hd z hz a).imp fun _ hc => hc.mono fun j hj => hj.resize (t j) hd
  ram S i hi q hq w τ := by
    obtain ⟨e, he, a, hs, h⟩ := h.ram S i hi q hq w τ
    exact ⟨e, he, a, hs, h.mono fun j hj => hj.pad ((t j).slot u d)⟩
  meet S i hi w σ v hv := by
    obtain ⟨e, he, a, b, h⟩ := h.meet S i hi w σ v hv
    refine ⟨e, he, a, b, h.mono fun j hj => ?_⟩
    convert hj.pad ((t j).slot u d) using 1
    funext x
    cases x <;> rfl

/-! ## Choosing near-full replication (SF.Jets.Packing) -/

lemma resize_best (s s' : Shape) (fek : Prop) :
    ∃ t : Resize s s' fek, ∀ ε, (∃ w : Resize s s' fek, w.toTile.Dense ε) →
      t.toTile.Dense ε := by
  have : Nonempty (Resize s s' fek) :=
    ⟨⟨⟨0, Function.Embedding.ofIsEmpty⟩, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩⟩
  let spare (t : Resize s s' fek) := Nat.card t.Spare
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := wellFounded_lt.has_min (Set.range spare) (Set.range_nonempty _)
  use t
  rintro ε ⟨w, hw⟩
  apply LE.le.trans hw
  have hm : Nat.card t.Spare ≤ Nat.card w.Spare :=
    le_of_not_gt (ht (spare w) ⟨w, rfl⟩)
  have ht := t.card
  have hw := w.card
  exact_mod_cast show w.n * Fintype.card s.I ≤ t.n * Fintype.card s.I by omega

lemma FitsPad.resize {s : Shape} {j : ℕ} {fek : Prop} {ε : ℝ}
    (h : FitsPad u.dim j s.wt s.edge fek ε) :
    ∃ w : Resize s (board u j) fek, w.toTile.Dense ε := by
  obtain ⟨n, hn, f, h⟩ := h
  refine ⟨⟨⟨n, (Equiv.prodComm ..).toEmbedding.trans f⟩, ?_, ?_⟩, hn⟩
  · intro hf l x y m hm hw
    simp only [board]
    exact_mod_cast (h hf).1 l x y m hm hw
  · intro hf l x m hw
    simp only [board]
    exact_mod_cast (h hf).2 l x m hw

lemma Correct.table {s : ℕ → Shape} {P : ∀ j, Pack D (s j)} (h : Correct P) :
    Nonempty (Table A d) := by
  choose t ht using fun j => resize_best (s j) (board u j) (d = pdF u)
  have dense (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, (t j).toTile.Dense ε :=
    (h.fit ε hε).mono fun j hj => ht j ε hj.resize
  refine ⟨⟨D, (fun j => (P j).resize (t j)), h.toSolid.resize t, ?_, ?_⟩⟩
  · have pos : ∀ᶠ j in atTop, 0 < (t j).n := by
      filter_upwards [dense (1 / 2) (by norm_num), eventually_gt_atTop 0] with j hj hj0
      have : NeZero j := ⟨hj0.ne'⟩
      exact_mod_cast pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hj)
        (Nat.cast_nonneg _)
    have hL := L_pos' u
    have ht0 : 0 < (1 : ℝ) / 2 / u.L ^ 30 := by positivity
    have hfn : ∀ n : ℕ, ∀ᶠ j in atTop, (t j).toTile.Dense ((1 : ℝ) / 2 / u.P ^ n) :=
      fun n => dense _ (half_div_P_pow_pos u n)
    filter_upwards [pos, h.loc, dense (1 / 2 / u.L ^ 30) ht0, hfn (160 * Param.A)]
      with j hj hl ht hf
    exact hl.resize (t j) hj ht hf
  · intro hd ε hε
    filter_upwards [dense ε hε, h.perm hd] with j hj hp
    let r := (t j).slot u d
    refine ⟨(Finset.univ (α := r.Spare)).map (Function.Embedding.subtype _), ?_,
      fun v x y hy hne => ?_⟩
    · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact r.spare_le (hj.pre _)
    change r.pad _ 1 x y ≠ 0 at hne
    rcases r.entry x y with ⟨l, x, y, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | hf
    · rw [Tile.pad_put] at hne
      exact hp v x y hne
    · exact (hy (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)).elim
    · exact (hne (hf.pad ..)).elim

theorem Theory.directory (h : Theory A) : Nonempty (Directory A) := by
  refine ⟨fun d _ hd => Classical.choice ?_⟩
  obtain ⟨D, s, P, hP⟩ := h d hd
  exact hP.table

end Conjectures.Bsd.ShaAvJetsComplete.Raw
