import Conjectures.Bsd.ClosureStFinishService.SlotScene

/-
Speed lemma, variable-denominator triangles, lowering, pair overlap, three collision,
and SlotTheory provider.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C04/Slot/{Theory,Speed,Triangle,Lower,Couple,Triple,Provider}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.ClosureStFinishService.SlotAux

/-! ### SlotTheory interface (mirroring C04/Slot/Theory.lean) -/

structure BandWeighted (I : Band) (m mν : Band → ℝ) : Prop where
  nonneg {J} (h : J ≤ I) : 0 ≤ m J
  lo {J} (h : J ≤ I) : m J * J.nuLo ≤ mν J
  hi {J} (h : J ≤ I) : mν J ≤ m J * J.nuHi
  add {J} (h : J ≤ I) {ι : Type} [Fintype ι] {f : ι → Band} (part : J.Subdivision f) :
    ∑ i, m (f i) = m J
  addν {J} (h : J ≤ I) {ι : Type} [Fintype ι] {f : ι → Band} (part : J.Subdivision f) :
    ∑ i, mν (f i) = mν J

structure ObColengths {C : Sheet} (X : C.Ob) (L U : C.Cut → ℝ) : Prop where
  le {a} : a ≤ X.full → L a ≤ U a
  anti_L {a b} : a ≤ b → b ≤ X.full → L b ≤ L a
  anti_U {a b} : a ≤ b → b ≤ X.full → U b ≤ U a
  super_L {a b} : a ≤ X.full → b ≤ X.full → L a + L b ≤ L (a ⊔ b) + L (a ⊓ b)
  sub_U {a b} : a ≤ X.full → b ≤ X.full → U (a ⊔ b) + U (a ⊓ b) ≤ U a + U b

def crossKer {W : Coh} [W.Here] (F : W.C.RF) (p : Nat.Primes) (w : ℝ)
    (M : Box) (D : ℝ) (B : Box) (d : ℝ) : W.C.Cut :=
  (Arr.comp (F.cross p d M B w) ((W.place (some p)).down D d (F.S M w))).ker

def PairOverlap {W : Coh} [W.Here] (F : W.C.RF) (p : Nat.Primes) (w : ℝ) : Prop :=
  ∀ {I J : Band} (_ : J = I.translate (logPrime p))
    {M : Box} {D a b : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b)
    (_ : (a + b) * (logPrime p * I.nuHi) ≤ D)
    (_ : Box.Cross p D M (I.box (a + b))) (_ : Box.Cross p D M (J.box (a + b)))
    {c d : ℝ} (_ : 0 ≤ c) (_ : 0 ≤ d) (_ : d ≤ (a + b - c) * (logPrime p * I.nuLo)),
    crossKer F p w M D (I.box a) D ⊓ crossKer F p w M D (J.box b) D ≤
      crossKer F p w M D (I.box c) d ⊓ crossKer F p w M D (J.box c) d

def ThreeCollision {W : Coh} [W.Here] (F : W.C.RF) (p : Nat.Primes) (w : ℝ) : Prop :=
  ∀ {I J K : Band} (_ : J = I.translate (logPrime p)) (_ : K = J.translate (logPrime p))
    {M : Box} {D a b c H : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 0 ≤ c) (_ : a + b + c ≤ H)
    (_ : H * (logPrime p * J.nuHi) ≤ D)
    (_ : Box.Cross p D M (I.box H)) (_ : Box.Cross p D M (J.box H))
    (_ : Box.Cross p D M (K.box H))
    {m mν : Band → ℝ} (_ : BandWeighted I m mν)
    {L U : W.C.Cut → ℝ} (_ : ObColengths ((W.place (some p)).red D (F.S M w)) L U)
    (_ : ∀ (j : ℕ), j ≤ 2 → ∀ (I' : Band), I' ≤ I →
      ∀ t ∈ Set.Icc 0 H, ∀ d ∈ Set.Icc 0 D,
      let x := crossKer F p w M D ((I'.translate (j * logPrime p)).box t) d
      L x = m I' * t * d ∧ U x = m I' * t * d),
    logPrime p * mν I * (a + p.val * b) * c ≤ L
      (crossKer F p w M D (K.box c) D ⊔
       (crossKer F p w M D (I.box a) D ⊓ crossKer F p w M D (J.box b) D))

class SlotTheory : Prop where
  maxEval {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P) : MaxEval F
  upgrade {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P)
    (lower : ∀ (B : Box) (p : Nat.Primes), p ∈ P → ∀ u v, u ≤ v →
      ((F.slot B).rad p u v).im ≤ (W.place (some p)).power (B.lowDepth p (v - u)) (F.S B v))
    (slope : ∀ (B : Box) (u v : ℝ), u ≤ v →
      W.d (F.S B v) - W.d (F.S B u) ≤ F.ρ * B.vol * (v - u)) :
    F.SharpRF P
  pairOverlap {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ) : PairOverlap F p w
  threeCollision {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ) : ThreeCollision F p w

namespace Overlap

private theorem mask_squeeze {I : Band} {m mν : Band → ℝ}
    (mass : BandWeighted I m mν) {k : ℝ} (hk : 0 ≤ k) (f : Band → ℝ)
    (sub : ∀ ⦃J L R : Band⦄, J ≤ I → BandBin J L R → f J ≤ f L + f R)
    (bound : ∀ ⦃J : Band⦄, J ≤ I → f J ≤ m J * (J.nuHi - J.nuLo) * k) : f I ≤ 0 := by
  have t : Tendsto (fun ε => m I * ε * k) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ)) (a := 0) (s := Set.Ioi 0)).const_mul (m I)).mul_const k
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  refine band_patch (P := fun J => f J ≤ m J * ε * k) ?_ ?_
  · intro J L R h b l r
    refine (sub h b).trans ((add_le_add l r).trans ?_)
    rw [← mass.add h b.subdivision, Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    exact le_of_eq (by ring)
  · intro x _
    have c := Real.continuous_exp.continuousAt (x := x)
    refine ⟨_, c (Ioo_mem_nhds (sub_lt_self _ (half_pos he)) (lt_add_of_pos_right _ (half_pos he))), ?_⟩
    intro J h _ ssub
    have l : Real.exp x - ε / 2 < J.nuLo := (ssub (band_lo_mem_cc J)).1
    have r : J.nuHi < Real.exp x + ε / 2 := (ssub (band_hi_mem_cc J)).2
    exact (bound h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (mass.nonneg h)) hk)

private theorem mask_weighted {α : Type*} [Lattice α] [OrderBot α] (M : Mask α)
    {I : Band} {m mν : Band → ℝ} (bot : M.Has ⊥ 0) (mass : BandWeighted I m mν)
    {k : ℝ} (hk : 0 ≤ k) (X : Band → α)
    (bin : ∀ ⦃J L R : Band⦄, J ≤ I → BandBin J L R → X J = X L ⊔ X R ∧ X L ⊓ X R = ⊥)
    (bounds : ∀ ⦃J : Band⦄, J ≤ I → m J * J.nuLo * k ≤ M.low (X J) ∧ M.high (X J) ≤ m J * J.nuHi * k) :
    M.Has (X I) (mν I * k) := by
  refine M.has ?_ ?_
  · refine sub_nonpos.mp (mask_squeeze mass hk (fun J => mν J * k - M.low (X J)) ?_ ?_)
    · intro J L R h b
      have v := M.sup_low (X L) (X R)
      rw [← (bin h b).1, (bin h b).2, bot.1] at v
      rw [← mass.addν h b.subdivision, Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false]; linarith
    · intro J h; linarith [(bounds h).1, mul_le_mul_of_nonneg_right (mass.hi h) hk]
  · refine sub_nonpos.mp (mask_squeeze mass hk (fun J => M.high (X J) - mν J * k) ?_ ?_)
    · intro J L R h b
      have v := M.sup_high (X L) (X R)
      rw [← (bin h b).1, (bin h b).2, bot.2] at v
      rw [← mass.addν h b.subdivision, Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false]; linarith
    · intro J h; linarith [(bounds h).2, mul_le_mul_of_nonneg_right (mass.lo h) hk]

private theorem mask_triple {α : Type*} [Lattice α] (M : Mask α)
    {a b c W V x y z : α} (xa : x ≤ a) (yb : y ≤ b) (zc : z ≤ c)
    (xw : x ≤ W) (yv : y ≤ V) (zv : z ≤ V) :
    M.low x + M.low y + M.low z - M.low (x ⊓ b) - M.low (W ⊔ V) ≤ M.low (c ⊓ (a ⊔ b)) := by
  refine le_trans ?_ (M.mono_low (inf_le_inf zc (sup_le_sup xa yb)))
  have hsum : z ⊔ (x ⊔ y) ≤ W ⊔ V := sup_le (zv.trans le_sup_right) (sup_le_sup xw yv)
  linarith [M.mono_low hsum, M.mono_low (inf_le_inf (le_refl x) yb), M.sup_low x y, M.sup_low z (x ⊔ y)]

namespace Scene
variable {W : Coh} [W.Here]

/-! ### Speed lemma (C04/Slot/Speed) -/

structure Step (s : Scene W) (u w x : ℝ) : Prop where
  nn : 0 ≤ x
  eq : w - u = x * s.lip

theorem Step.le {s : Scene W} {u w x : ℝ} (e : s.Step u w x) : u ≤ w := by
  rw [← sub_nonneg, e.eq]; exact mul_nonneg e.nn s.pos.le
theorem Step.trans {s : Scene W} {u v w x y : ℝ} (e : s.Step u v x) (f : s.Step v w y) :
    s.Step u w (x + y) := ⟨add_nonneg e.nn f.nn, by linarith [e.eq, f.eq]⟩

def Fast (s : Scene W) (q t : ℝ) {w : ℝ} (X : s.L w) : Prop :=
  ∀ ⦃u x : ℝ⦄, s.Step u w x → s.move u X ≤ s.pref (max (q * (t - x)) 0) u

theorem Fast.sup {s : Scene W} {q t w : ℝ} {X Y : s.L w}
    (h : s.Fast q t X) (g : s.Fast q t Y) : s.Fast q t (X ⊔ Y) :=
  fun _ _ e => by rw [s.move_sup]; exact sup_le (h e) (g e)

theorem sees_move_pkt (s : Scene W) {I : Band} {H w : ℝ} (h : s.Sees (I.box H))
    {X : s.L w} (le : X ≤ s.pkt I H w) (u : ℝ) : s.move u X ≤ s.pkt I H u :=
  (s.move_mono u le).trans (sees_move_rect s h s.nn le_rfl u w)

theorem sees_drop_speed (s : Scene W) {I : Band} {H q t u v w x y : ℝ}
    (h : s.Sees (I.box H)) (hq : 0 ≤ q) (fit : q * t ≤ s.D)
    {X : s.L w} (le : X ≤ s.pkt I H w) (fast : s.Fast q t X)
    (e : s.Step v w x) (xt : x ≤ t) (f : s.Step u v y) :
    s.wtL (s.move v X) - s.wtL (s.move u X) ≤ s.F.ρ * I.ell * y * (q * (t - x)) := by
  have pd := Scene.dur_nonneg hq xt
  have ld := s.dur_le hq fit e.nn
  have fast' := fast e; rw [max_eq_left pd] at fast'
  have le' : s.move v X ≤ s.rect (I.box H) (q * (t - x)) v := by
    rw [sees_rect_eq s h pd ld]; exact le_inf (s.sees_move_pkt h le v) fast'
  rw [← s.move_move f.le e.le X]
  refine (s.drop_mono le' u).trans ?_
  rw [sees_drop_rect s h pd ld u v]
  exact periodRF_shortfall_thin s.ok s.good pd f.le s.lower (I.box H) f.eq

theorem sees_wtL_fast_le (s : Scene W) {I : Band} {H q t w : ℝ}
    (h : s.Sees (I.box H)) (hq : 0 ≤ q) (fit : q * t ≤ s.D)
    {X : s.L w} (le : X ≤ s.pkt I H w) (fast : s.Fast q t X) (ht : 0 ≤ t) :
    s.wtL X ≤ s.F.ρ * I.ell * q * area t t := by
  let u := fun x : ℝ => w - x * s.lip
  have hstep : ∀ x, 0 ≤ x → s.Step (u x) w x := fun x hx => ⟨hx, by unfold u; ring⟩
  have hmid : ∀ x y, x ≤ y → s.Step (u y) (u x) (y - x) := fun x y xy => ⟨sub_nonneg.mpr xy, by unfold u; ring⟩
  have hstop : s.move (u t) X = ⊥ := bot_unique (by
    have := fast (hstep t ht)
    rw [show t - t = 0 by ring, mul_zero, max_self, s.pref_zero] at this
    exact this)
  have hb := area_upper (k := s.F.ρ * I.ell * q) (t := t) ht
    (fun x => -s.wtL (s.move (u x) X)) fun x y hx xy hy => by
      linarith [s.sees_drop_speed h hq fit le fast (hstep x hx) (xy.trans hy) (hmid x y xy)]
  have hu0 : u 0 = w := by simp [u]
  rw [hu0, hstop, s.move_self, s.wtL_bot] at hb
  simpa using hb

private theorem speed_bonus (s : Scene W) {I : Band} {q r x δ z y a : ℝ}
    (hq : 0 ≤ q) (hr : 1 ≤ r) (lo : r * q ≤ s.lip * I.nuLo)
    (save : δ ≤ (r - 1) * max (x - a) 0)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (ya : y ≤ a) :
    q * (x + δ + z - y) ≤ (I.box y).lowDepth s.p ((z + x) * s.lip) := by
  let m := max (z + x - y) 0
  have mm : 0 ≤ m := le_max_right _ _
  have dm : z + x - y ≤ m := le_max_left _ _
  have am : max (x - a) 0 ≤ m := max_le (by linarith) mm
  have lip := s.pos.le
  rw [Box.lowDepth, band_h_box_of_nonneg I hy, band_box_eq, ← sub_mul]
  calc q * (x + δ + z - y) ≤ q * (m + (r - 1) * m) := by
        have b := mul_le_mul_of_nonneg_left am (sub_nonneg.mpr hr)
        exact mul_le_mul_of_nonneg_left (by linarith) hq
    _ = m * (r * q) := by ring
    _ ≤ m * (s.lip * I.nuLo) := by gcongr
    _ = max (z + x - y) 0 * s.lip * I.nuLo := by rw [← mul_assoc]
    _ = max ((z + x - y) * s.lip) 0 * I.nuLo := by rw [max_mul_of_nonneg _ _ lip, zero_mul]

theorem sees_fast_after (s : Scene W) {I : Band} {q t t' r x v w a : ℝ}
    (h : s.Sees (I.box a)) (hq : 0 ≤ q) (fit : q * t ≤ s.D)
    (step : s.Step v w x) (fit' : q * t' ≤ s.D)
    (hr : 1 ≤ r) (lo : r * q ≤ s.lip * I.nuLo) (save : t - x - t' ≤ (r - 1) * max (x - a) 0) :
    s.Fast q t' (s.move v (s.cap I q t a w)) := by
  intro u z e
  rw [s.move_move e.le step.le, s.gc u w, s.cap_le_iff]
  intro y hy ya yt
  have total := e.trans step
  rw [← s.gc u w]
  refine sees_move_rect_pref s (sees_thinner s h ya) (Scene.dur_nonneg hq yt) (s.dur_le hq fit hy)
    total.le (le_max_right _ _) (max_le (s.dur_le hq fit' e.nn) s.nn) ?_
  rw [total.eq]
  refine le_trans ?_ (s.speed_bonus hq hr lo save e.nn hy ya)
  linarith [le_max_left (q * (t' - z)) 0]

theorem sees_fast_cap (s : Scene W) {I : Band} {q t a w : ℝ}
    (h : s.Sees (I.box a)) (hq : 0 ≤ q) (fit : q * t ≤ s.D) (lo : q ≤ s.lip * I.nuLo) :
    s.Fast q t (s.cap I q t a w) := by
  rw [← s.move_self (s.cap I q t a w)]
  exact s.sees_fast_after h hq fit ⟨le_rfl, by ring⟩ fit le_rfl (by linarith) (by simp)

theorem sees_fast_iff (s : Scene W) {I : Band} {H q t a w : ℝ}
    (h : s.Sees (I.box H)) (hq : 0 ≤ q) (fit : q * t ≤ s.D)
    (lo : q ≤ s.lip * I.nuLo) (ht : t ≤ H) (ha : 0 ≤ a) (aH : a ≤ H)
    {X : s.L w} (le : X ≤ s.pkt I a w) :
    s.Fast q t X ↔ X ≤ s.cap I q t a w := by
  refine ⟨fun fast => ?_, fun g _ _ e => (s.move_mono _ g).trans
    (s.sees_fast_cap (sees_thinner s h aH) hq fit lo e)⟩
  rcases le_total t 0 with t0 | t0
  · have := fast ⟨le_rfl, by ring⟩
    rw [s.move_self, sub_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hq t0), s.pref_zero] at this
    exact this.trans bot_le
  · have tt := sees_thinner s h ht
    have bound := s.sees_wtL_fast_le h hq fit
      (sup_le (le.trans (sees_pkt_mono s h aH)) ((sees_cap_le_pkt s tt hq fit).trans (sees_pkt_mono s h ht)))
      (fast.sup (s.sees_fast_cap tt hq fit lo)) t0
    rw [← sees_wtL_cap s tt hq fit t0 le_rfl] at bound
    rw [← sees_cap_inf_pkt s h hq fit ha aH]
    exact le_inf ((sup_eq_right.mp (eq_of_ge le_sup_right bound).symm).trans (s.cap_mono_width ht)) le

theorem sees_move_cap (s : Scene W) {I : Band} {H q t t' r x u w a : ℝ}
    (h : s.Sees (I.box H)) (hq : 0 ≤ q) (fit : q * t ≤ s.D)
    (step : s.Step u w x) (fit' : q * t' ≤ s.D)
    (hr : 1 ≤ r) (lo : r * q ≤ s.lip * I.nuLo)
    (ht' : t' ≤ H) (ha : 0 ≤ a) (aH : a ≤ H) (save : t - x - t' ≤ (r - 1) * max (x - a) 0) :
    s.move u (s.cap I q t a w) ≤ s.cap I q t' a u := by
  have b := sees_thinner s h aH
  exact (s.sees_fast_iff h hq fit' ((le_mul_of_one_le_left hq hr).trans lo) ht' ha aH
    (s.sees_move_pkt b (sees_cap_le_pkt s b hq fit) u)).mp
    (s.sees_fast_after b hq fit step fit' hr lo save)

private theorem sees_cap_cross_le (s : Scene W) {I J : Band} {H q t w : ℝ}
    (i : s.Sees (I.box H)) (j : s.Sees (J.box H)) (g : s.F.WeakRF s.P)
    (hq : 0 ≤ q) (fit : q * t ≤ s.D) (lo : q ≤ s.lip * I.nuLo) (lo' : q ≤ s.lip * J.nuLo)
    (ht : t ≤ H) (hH : 0 ≤ H) (n : ℤ) (step : I.translate (n * s.lip) = J) :
    s.cap I q t H w ≤ s.cap J q t H w := by
  refine (s.sees_fast_iff j hq fit lo' ht hH le_rfl ?_).mp (s.sees_fast_cap i hq fit lo)
  refine s.cap_le_iff.mpr fun y hy yH yt => ?_
  have pd := Scene.dur_nonneg hq yt
  have ld := s.dur_le hq fit hy
  have c : Box.Cross s.p (q * (t - y)) (J.box H) (I.box y) := by
    apply Box.Cross.of_translate n ⟨step.le, max_le_max yH le_rfl⟩
    rw [band_h_box_of_nonneg I hy, band_h_box_of_nonneg J hH, band_box_eq, band_box_eq]
    have l : q ≤ s.lip * min I.nuLo J.nuLo := by
      rcases le_total I.nuLo J.nuLo with a | a
      · rwa [min_eq_left a]
      · rwa [min_eq_right a]
    exact mul_le_mul l (sub_le_sub ht le_rfl) (sub_nonneg.mpr yt) (hq.trans l)
  exact (sees_rect_cross s j pd ld g c w).trans (sees_rect_longer s j pd ld le_rfl w)

theorem sees_cap_cross (s : Scene W) {I J : Band} {H q t w : ℝ}
    (i : s.Sees (I.box H)) (j : s.Sees (J.box H)) (g : s.F.WeakRF s.P)
    (hq : 0 ≤ q) (fit : q * t ≤ s.D) (lo : q ≤ s.lip * I.nuLo) (lo' : q ≤ s.lip * J.nuLo)
    (ht : t ≤ H) (hH : 0 ≤ H) (step : I.translate s.lip = J) :
    s.cap I q t H w = s.cap J q t H w :=
  le_antisymm (s.sees_cap_cross_le i j g hq fit lo lo' ht hH 1 (by simpa))
    (s.sees_cap_cross_le j i g hq fit lo' lo ht hH (-1) (by
      rw [← step, Int.cast_neg, Int.cast_one, neg_one_mul, band_translate_translate,
          show s.lip + -s.lip = 0 by ring, band_translate_zero]))

/-! ### Variable-denominator triangles (C04/Slot/Triangle) -/

private theorem bin_restrict {I L R J : Band} (b : BandBin I L R) (h : J ≤ I) :
    J ≤ L ∨ J ≤ R ∨ ∃ l r, BandBin J l r ∧ l ≤ L ∧ r ≤ R := by
  have left := b.lo.le.trans h.1
  have right := h.2.trans b.hi.ge
  rcases le_or_gt J.hi L.hi with a | a
  · exact Or.inl ⟨left, a⟩
  rcases le_or_gt L.hi J.lo with c | c
  · exact Or.inr (Or.inl ⟨b.mid.ge.trans c, right⟩)
  right; right
  exact ⟨⟨_, _, c, (sub_le_sub a.le le_rfl).trans J.small⟩,
    ⟨_, _, a, (sub_le_sub le_rfl c.le).trans J.small⟩,
    ⟨rfl, rfl, rfl⟩, ⟨left, le_rfl⟩, ⟨b.mid.ge, right⟩⟩

private theorem box_bin_tr {I L R : Band} (b : BandBin I L R) (z a : ℝ) :
    BoxBin ((I.translate z).box a) ((L.translate z).box a) ((R.translate z).box a) :=
  ⟨⟨congrArg (· + z) b.lo, congrArg (· + z) b.hi, congrArg (· + z) b.mid⟩, rfl, rfl⟩

def tri (s : Scene W) (I : Band) (z g t a w : ℝ) : s.L w :=
  ⨆ J : Band, ⨆ (_ : J ≤ I), s.cap (J.translate z) (g * J.nuLo) t a w

structure Fits (s : Scene W) (I : Band) (z g t H : ℝ) : Prop where
  nn : 0 ≤ g
  dur : g * I.nuHi * t ≤ s.D
  see : s.Sees ((I.translate z).box H)

def Laws (s : Scene W) {w : ℝ} (M : Mask (s.L w)) (m : Band → ℝ) (I : Band) (z H : ℝ) : Prop :=
  ∀ ⦃J : Band⦄, J ≤ I → s.AreaLaw M (m J) (J.translate z) H

theorem tri_le_iff {s : Scene W} {I : Band} {z g t a w : ℝ} {X : s.L w} :
    s.tri I z g t a w ≤ X ↔ ∀ J : Band, J ≤ I → s.cap (J.translate z) (g * J.nuLo) t a w ≤ X := by
  simp only [tri, iSup_le_iff]
theorem cap_le_tri {s : Scene W} {I J : Band} {z g t a w : ℝ} (h : J ≤ I) :
    s.cap (J.translate z) (g * J.nuLo) t a w ≤ s.tri I z g t a w :=
  tri_le_iff.mp le_rfl J h
theorem tri_mono {s : Scene W} {I J : Band} {z g t a b w : ℝ} (ji : J ≤ I) (le : b ≤ a) :
    s.tri J z g t b w ≤ s.tri I z g t a w :=
  tri_le_iff.mpr fun _ h => (s.cap_mono_width le).trans (cap_le_tri (h.trans ji))
theorem tri_bot {s : Scene W} {I : Band} {z g t a w : ℝ} (ht : t < 0) :
    s.tri I z g t a w = ⊥ :=
  bot_unique <| tri_le_iff.mpr fun _ _ => s.cap_le_iff.mpr fun _ hy _ yt =>
    False.elim (ht.not_ge (hy.trans yt))
theorem tri_full {s : Scene W} {I : Band} {z g t a w : ℝ} (le : t ≤ a) :
    s.tri I z g t a w = s.tri I z g t t w :=
  le_antisymm (tri_le_iff.mpr fun _ h =>
    (s.cap_le_iff.mpr fun _ hy _ yt => s.rect_le_cap hy yt yt).trans (cap_le_tri h))
    (tri_mono le_rfl le)

private theorem fit_mono {s : Scene W} {q q' t : ℝ} (fit : q * t ≤ s.D) (nn : 0 ≤ q') (le : q' ≤ q) :
    q' * t ≤ s.D := by
  rcases le_total t 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos nn h).trans s.nn
  · exact (mul_le_mul_of_nonneg_right le h).trans fit

theorem Fits.lo {s : Scene W} {I : Band} {z g t H : ℝ} (f : s.Fits I z g t H) : 0 ≤ g * I.nuLo :=
  mul_nonneg f.nn I.nuLo_pos.le
theorem Fits.hi {s : Scene W} {I : Band} {z g t H : ℝ} (f : s.Fits I z g t H) : 0 ≤ g * I.nuHi :=
  mul_nonneg f.nn I.nuHi_pos.le
theorem Fits.lo_hi {s : Scene W} {I : Band} {z g t H : ℝ} (f : s.Fits I z g t H) :
    g * I.nuLo ≤ g * I.nuHi := mul_le_mul_of_nonneg_left I.nuLo_lt_nuHi.le f.nn
theorem Fits.dur_lo {s : Scene W} {I : Band} {z g t H : ℝ} (f : s.Fits I z g t H) :
    g * I.nuLo * t ≤ s.D := fit_mono f.dur f.lo f.lo_hi
theorem Fits.earlier {s : Scene W} {I : Band} {z g t t' H : ℝ} (f : s.Fits I z g t H) (le : t' ≤ t) :
    s.Fits I z g t' H := ⟨f.nn, (mul_le_mul_of_nonneg_left le f.hi).trans f.dur, f.see⟩
theorem Fits.sub {s : Scene W} {I J : Band} {z g t H : ℝ} (f : s.Fits I z g t H) (le : J ≤ I) :
    s.Fits J z g t H :=
  ⟨f.nn, fit_mono f.dur (mul_nonneg f.nn J.nuHi_pos.le)
    (mul_le_mul_of_nonneg_left (band_nuHi_le_nuHi le) f.nn),
   sees_mono (B := (I.translate z).box H) (A := (J.translate z).box H) s f.see
     ⟨band_translate_le_translate le z, le_rfl⟩⟩
theorem Fits.enter {s : Scene W} {I J : Band} {z g t H a y d w : ℝ} (f : s.Fits I z g t H)
    (aH : a ≤ H) (h : J ≤ I) (hy : 0 ≤ y) (ya : y ≤ a) (yt : y ≤ t) (hd : 0 ≤ d)
    (le : d ≤ g * J.nuLo * (t - y)) :
    s.rect ((J.translate z).box y) d w ≤ s.tri I z g t a w :=
  let e := f.sub h
  (sees_rect_longer s (sees_thinner s e.see (ya.trans aH)) hd le (s.dur_le e.lo e.dur_lo hy) w).trans
    ((s.rect_le_cap hy ya yt).trans (cap_le_tri h))
theorem Fits.mono {s : Scene W} {I : Band} {z g t t' a H w : ℝ} (f : s.Fits I z g t H)
    (le : t' ≤ t) (aH : a ≤ H) : s.tri I z g t' a w ≤ s.tri I z g t a w :=
  tri_le_iff.mpr fun _ h => s.cap_le_iff.mpr fun _ hy ya yt =>
    f.enter aH h hy ya (yt.trans le) (Scene.dur_nonneg (f.sub h).lo yt)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) (f.sub h).lo)

private theorem Fits.top_cap {s : Scene W} {I : Band} {z g t a H w : ℝ} (f : s.Fits I z g t H) (aH : a ≤ H) :
    s.tri I z g t a w ≤ s.cap (I.translate z) (g * I.nuHi) t a w :=
  tri_le_iff.mpr fun J h => s.cap_le_iff.mpr fun y hy ya yt => by
    have hbox : (J.translate z).box y ≤ (I.translate z).box y :=
      ⟨band_translate_le_translate h z, le_rfl⟩
    have hdur0 : 0 ≤ g * J.nuLo * (t - y) := Scene.dur_nonneg (f.sub h).lo yt
    have hdur : g * J.nuLo * (t - y) ≤ g * I.nuHi * (t - y) :=
      mul_le_mul_of_nonneg_right ((f.sub h).lo_hi.trans
        (mul_le_mul_of_nonneg_left (band_nuHi_le_nuHi h) f.nn)) (sub_nonneg.mpr yt)
    have hD : g * I.nuHi * (t - y) ≤ s.D := s.dur_le f.hi f.dur hy
    have hstep := sees_rect_mono (B := (I.translate z).box y) (A := (J.translate z).box y)
      s (sees_thinner s f.see (ya.trans aH)) hbox hdur0 hdur hD w
    exact hstep.trans (s.rect_le_cap (I := I.translate z) (q := g * I.nuHi) (t := t) (a := a) hy ya yt)

theorem Fits.pkt_bound {s : Scene W} {I : Band} {z g t a H w : ℝ} (f : s.Fits I z g t H) (aH : a ≤ H) :
    s.tri I z g t a w ≤ s.pkt (I.translate z) a w :=
  (f.top_cap aH).trans (sees_cap_le_pkt s (sees_thinner s f.see aH) f.hi f.dur)

private theorem Fits.bin {s : Scene W} {I A B : Band} {z g t a H w : ℝ} (f : s.Fits I z g t H)
    (b : BandBin I A B) (aH : a ≤ H) :
    s.tri I z g t a w = s.tri A z g t a w ⊔ s.tri B z g t a w := by
  refine le_antisymm ?_ (sup_le (tri_mono b.left le_rfl) (tri_mono b.right le_rfl))
  refine tri_le_iff.mpr fun J h => ?_
  rcases bin_restrict b h with l | r | ⟨X, Y, splt, l, r⟩
  · exact (cap_le_tri l).trans le_sup_left
  · exact (cap_le_tri r).trans le_sup_right
  · refine s.cap_le_iff.mpr fun y hy ya yt => ?_
    have e := f.sub h
    have pd := Scene.dur_nonneg e.lo yt
    rw [(sees_rect_bin s (sees_thinner s e.see (ya.trans aH)) pd (s.dur_le e.lo e.dur_lo hy)
      (box_bin_tr splt z y) w).1]
    have le : ∀ {K : Band}, K ≤ J → g * J.nuLo * (t - y) ≤ g * K.nuLo * (t - y) := fun k =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Band.nuLo_le_nuLo k) f.nn) (sub_nonneg.mpr yt)
    exact sup_le_sup ((f.sub b.left).enter aH l hy ya yt pd (le splt.left))
      ((f.sub b.right).enter aH r hy ya yt pd (le splt.right))

private theorem direct_sup {s : Scene W} {w : ℝ} {A B x y u v : s.L w} (d : A ⊓ B = ⊥)
    (xA : x ≤ A) (yB : y ≤ B) (uA : u ≤ A) (vB : v ≤ B) :
    (x ⊔ y) ⊓ (u ⊔ v) = (x ⊓ u) ⊔ (y ⊓ v) ∧ (x ⊓ u) ⊓ (y ⊓ v) = ⊥ := by
  have dz : ∀ {i j : s.L w}, i ≤ A → j ≤ B → i ⊓ j = ⊥ := fun l r => bot_unique ((inf_le_inf l r).trans d.le)
  have val : ∀ {i j : s.L w}, i ≤ A → j ≤ B → s.wtL (i ⊔ j) = s.wtL i + s.wtL j := fun l r => by
    rw [← s.wtL_val, dz l r, s.wtL_bot, add_zero]
  refine ⟨Eq.symm (eq_of_ge (sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)) ?_),
    dz (inf_le_left.trans xA) (inf_le_left.trans yB)⟩
  rw [val (inf_le_left.trans xA) (inf_le_left.trans yB)]
  have e := s.wtL_val (x ⊔ y) (u ⊔ v)
  rw [sup_sup_sup_comm, val (sup_le xA uA) (sup_le yB vB), val xA yB, val uA vB] at e
  linarith [s.wtL_val x u, s.wtL_val y v]

private theorem Fits.has_inter {s : Scene W} {I : Band} {z g t a b H w : ℝ}
    {M : Mask (s.L w)} {m mν : Band → ℝ} (f : s.Fits I z g t H)
    (mass : BandWeighted I m mν) (laws : s.Laws M m I z H)
    (aH : a ≤ H) (hb : 0 ≤ b) (ba : b ≤ a) (bt : b ≤ t) :
    M.Has (s.tri I z g t a w ⊓ s.pkt (I.translate z) b w) (g * mν I * area t b) := by
  have bH := ba.trans aH
  have zbot : M.Has ⊥ 0 := by
    have l := laws le_rfl hb bH le_rfl s.nn
    rwa [sees_rect_eq s (sees_thinner s f.see bH) le_rfl s.nn, s.pref_zero, inf_bot_eq, mul_zero] at l
  rw [mul_comm g, mul_assoc]
  refine mask_weighted M zbot mass (mul_nonneg f.nn (area_nonneg hb bt))
    (fun J => s.tri J z g t a w ⊓ s.pkt (J.translate z) b w) ?_ ?_
  · intro J A B h bin
    have e := f.sub h; have l := e.sub bin.left; have r := e.sub bin.right
    rw [e.bin bin aH, Scene.pkt,
        (sees_rect_bin s (sees_thinner s e.see bH) s.nn le_rfl (box_bin_tr bin z b) w).1]
    exact direct_sup (sees_rect_bin s (sees_thinner s e.see aH) s.nn le_rfl (box_bin_tr bin z a) w).2
      (l.pkt_bound aH) (r.pkt_bound aH)
      (sees_pkt_mono s (sees_thinner s l.see aH) ba) (sees_pkt_mono s (sees_thinner s r.see aH) ba)
  · intro J h
    have e := f.sub h; have see := sees_thinner s e.see bH
    constructor
    · refine le_trans ?_ (M.mono_low (le_inf ((s.cap_mono_width ba).trans (cap_le_tri le_rfl))
        (sees_cap_le_pkt s see e.lo e.dur_lo)))
      rw [(sees_mask_cap s see e.lo e.dur_lo (laws h) bH hb bt).1]; exact le_of_eq (by ring)
    · refine (M.mono_high (inf_le_inf (e.top_cap aH) le_rfl)).trans ?_
      rw [sees_cap_inf_pkt s (sees_thinner s e.see aH) e.hi e.dur hb ba,
          (sees_mask_cap s see e.hi e.dur (laws h) bH hb bt).2]; exact le_of_eq (by ring)

theorem Fits.has {s : Scene W} {I : Band} {z g t a H w : ℝ} {M : Mask (s.L w)} {m mν : Band → ℝ}
    (f : s.Fits I z g t H) (mass : BandWeighted I m mν) (laws : s.Laws M m I z H)
    (aH : a ≤ H) (ha : 0 ≤ a) (ht : a ≤ t) : M.Has (s.tri I z g t a w) (g * mν I * area t a) := by
  have k := f.has_inter mass laws aH ha le_rfl ht
  rwa [inf_eq_left.mpr (f.pkt_bound aH)] at k

theorem Fits.has_full {s : Scene W} {I : Band} {z g t H w : ℝ} {M : Mask (s.L w)} {m mν : Band → ℝ}
    (f : s.Fits I z g t H) (mass : BandWeighted I m mν) (laws : s.Laws M m I z H)
    (ht : 0 ≤ t) (tH : t ≤ H) : M.Has (s.tri I z g t H w) (g * mν I * area t t) := by
  rw [tri_full tH]; exact f.has mass laws tH ht le_rfl

private theorem std_weighted (s : Scene W) (I : Band) :
    BandWeighted I (fun J => s.F.ρ * J.ell) (fun J => s.F.ρ * J.dNu) where
  nonneg {J} _ := mul_nonneg (rf_ρ_nonneg s.F) J.ell_pos.le
  lo {J} _ := by
    nlinarith [mul_le_mul_of_nonneg_left (band_nuLo_mul_ell_lt_dNu J).le (rf_ρ_nonneg s.F)]
  hi {J} _ := by
    nlinarith [mul_le_mul_of_nonneg_left (band_dNu_lt_nuHi_mul_ell J).le (rf_ρ_nonneg s.F)]
  add _ _ _ _ part := by rw [← Finset.mul_sum, subdiv_sum_ell part]
  addν _ _ _ _ part := by rw [← Finset.mul_sum, subdiv_sum_dNu part]

theorem Fits.weight {s : Scene W} {I : Band} {z g t a H w : ℝ} (f : s.Fits I z g t H)
    (aH : a ≤ H) (ha : 0 ≤ a) (ht : a ≤ t) :
    s.wtL (s.tri I z g t a w) = g * (s.F.ρ * I.dNu) * area t a :=
  (f.has (std_weighted s I) (fun _ h => by
    simpa only [band_ell_translate] using sees_standard_law s (f.sub h).see (w := w)) aH ha ht).1

/-! ### Lowering and Couple and Triple (C04/Slot/{Lower,Couple,Triple}) -/

private theorem scaled {s : Scene W} {g z : ℝ} (le : g ≤ s.lip * Real.exp z) (J : Band) :
    g * J.nuLo ≤ s.lip * (J.translate z).nuLo := by
  rw [J.nuLo_translate, mul_comm J.nuLo, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right le J.nuLo_pos.le

theorem Fits.cross {s : Scene W} {I : Band} {z z' g t H w : ℝ}
    (f : s.Fits I z g t H) (f' : s.Fits I z' g t H) (weak : s.F.WeakRF s.P)
    (step : z' = z + s.lip) (le : g ≤ s.lip * Real.exp z) (ht : t ≤ H) (hH : 0 ≤ H) :
    s.tri I z g t H w = s.tri I z' g t H w := by
  have le' : g ≤ s.lip * Real.exp z' :=
    le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [s.pos])) s.pos.le)
  unfold tri
  refine iSup_congr fun J => iSup_congr fun h => ?_
  have e := f.sub h
  exact s.sees_cap_cross e.see (f'.sub h).see weak e.lo e.dur_lo
    (scaled le J) (scaled le' J) ht hH (by rw [step, band_translate_translate])

theorem Fits.lower_quick {s : Scene W} {I : Band} {z g t t' H a r x u w : ℝ}
    (f : s.Fits I z g t H) (step : s.Step u w x) (early : t' ≤ t)
    (hr : 1 ≤ r) (le : r * g ≤ s.lip * Real.exp z)
    (ht : t' ≤ H) (ha : 0 ≤ a) (aH : a ≤ H) (save : t - x - t' ≤ (r - 1) * max (x - a) 0) :
    s.move u (s.tri I z g t a w) ≤ s.tri I z g t' a u := by
  rw [s.gc u w, tri_le_iff]; intro J h; rw [← s.gc u w]
  have e := f.sub h
  exact (s.sees_move_cap e.see e.lo e.dur_lo step (e.earlier early).dur_lo hr
    (by rw [← mul_assoc]; exact scaled le J) ht ha aH save).trans (cap_le_tri h)

private theorem Fits.loss_chain {s : Scene W} {I : Band} {t H a x u w : ℝ}
    (f : s.Fits I 0 s.lip t H) (step : s.Step u w x) (ha : 0 ≤ a) (aH : a ≤ H) :
    let r := (s.F.slot (I.box a)).rad s.p u w
    s.wtL (s.tri I 0 s.lip t a w) - s.wtL (s.move u (s.tri I 0 s.lip t a w)) ≤ placeDefect s.pl s.D r ∧
    placeDefect s.pl s.D r ≤ cohLoss W r ∧ cohLoss W r ≤ s.lip * (s.F.ρ * I.dNu) * a * x := by
  have i := periodRF_isogeny_rad s.ok s.good (I.box a) step.le
  refine ⟨?_, defect_le_loss s.pl s.nn i.on.tgt i.target, ?_⟩
  · refine (s.drop_mono (f.pkt_bound aH) u).trans ?_
    rw [Scene.pkt, sees_drop_rect s (sees_thinner s f.see aH) s.nn le_rfl, band_translate_zero,
        placeShortfall_eq_defect s.pl s.nn i.on.tgt i.target i.generic.2]
  · rw [isogeny_loss i]
    refine (s.slope _ _ _ step.le).trans ?_
    rw [Box.vol, band_h_box_of_nonneg I ha, band_box_eq, step.eq]
    exact le_of_eq (by ring)

private theorem Fits.exact_width {s : Scene W} {I : Band} {t H a x u w : ℝ}
    (f : s.Fits I 0 s.lip t H) (step : s.Step u w x) (ht : t - x ≤ H)
    (ha : 0 ≤ a) (le : a ≤ t - x) :
    s.move u (s.tri I 0 s.lip t a w) = s.tri I 0 s.lip (t - x) a u ∧
    placeDefect s.pl s.D ((s.F.slot (I.box a)).rad s.p u w) =
      cohLoss W ((s.F.slot (I.box a)).rad s.p u w) := by
  have aH := le.trans ht
  have m := f.lower_quick step (sub_le_self t step.nn) le_rfl (by simp) ht ha aH (by simp)
  obtain ⟨low, mid, high⟩ := f.loss_chain step ha aH
  have e := sub_le_self t step.nn
  have diff : s.wtL (s.tri I 0 s.lip t a w) - s.wtL (s.tri I 0 s.lip (t - x) a u) =
      s.lip * (s.F.ρ * I.dNu) * a * x := by
    rw [f.weight aH ha (le.trans e), (f.earlier e).weight aH ha le]; unfold area; ring
  rw [← diff] at high
  refine ⟨eq_of_ge m ?_, le_antisymm mid ?_⟩
  · exact (sub_le_sub_iff_left _).mp (low.trans (mid.trans high))
  · exact high.trans ((sub_le_sub le_rfl (s.strict.monotone m)).trans low)

theorem Fits.lower {s : Scene W} {I : Band} {t H a x u w : ℝ}
    (f : s.Fits I 0 s.lip t H) (step : s.Step u w x) (ht : t - x ≤ H)
    (ha : 0 ≤ a) (aH : a ≤ H) :
    s.move u (s.tri I 0 s.lip t a w) = s.tri I 0 s.lip (t - x) a u := by
  rcases le_total a (t - x) with lt | lt
  · exact (f.exact_width step ht ha lt).1
  · refine le_antisymm (f.lower_quick step (sub_le_self t step.nn) le_rfl (by simp) ht ha aH (by simp)) ?_
    rcases lt_or_ge (t - x) 0 with neg | pos
    · rw [tri_bot neg]; exact bot_le
    · rw [tri_full lt, ← (f.exact_width step ht pos le_rfl).1]
      exact s.move_mono u (tri_mono le_rfl lt)

theorem Fits.inter {s : Scene W} {I : Band} {z g t a H w : ℝ} (f : s.Fits I z g t H)
    (ha : 0 ≤ a) (aH : a ≤ H) :
    s.tri I z g t H w ⊓ s.pkt (I.translate z) a w = s.tri I z g t a w := by
  rcases le_total t a with ta | ht
  · rw [(tri_full (ta.trans aH)).trans (tri_full ta).symm]
    exact inf_eq_left.mpr (f.pkt_bound aH)
  · symm
    refine eq_of_ge (le_inf (tri_mono le_rfl aH) (f.pkt_bound aH)) ?_
    rw [f.weight aH ha ht]
    exact (f.has_inter (std_weighted s I) (fun _ h => by
      simpa only [band_ell_translate] using sees_standard_law s (f.sub h).see (w := w)) le_rfl ha aH ht).1.le

theorem sharp_scene (s : Scene W) {u w : ℝ} (uw : u ≤ w) (hi : s.M.highDepth s.p (w - u) = s.D) :
    s.pl.Sharp (s.F.S s.M u) (s.F.S s.M w) ((s.F.slot s.M).rad s.p u w)
      (s.M.lowDepth s.p (w - u)) (s.M.highDepth s.p (w - u)) := by
  have nn := sub_nonneg.mpr uw
  refine sharp_of_defect (periodRF_isogeny_rad s.ok s.good s.M uw)
    (s.M.lowDepth_nonneg s.p (w - u)) (s.M.lowDepth_le_highDepth s.p nn) (s.lower s.M u w uw) ?_
  rw [hi]
  let x := (w - u) / s.lip
  have step : s.Step u w x := ⟨div_nonneg nn s.pos.le, (div_mul_cancel₀ _ s.pos.ne').symm⟩
  have f : s.Fits s.M.band 0 s.lip (s.M.h + x) s.M.h := by
    refine ⟨s.pos.le, ?_, by simpa using s.sees_self⟩
    rw [← hi, Box.highDepth, step.eq]; exact le_of_eq (by ring)
  have r : s.M.h + x - x = s.M.h := add_sub_cancel_right _ _
  simpa using (f.exact_width step r.le s.M.h_nonneg r.ge).2

structure Couple (s : Scene W) (I : Band) (a b H : ℝ) : Prop where
  weak : s.F.WeakRF s.P
  lo : s.Fits I 0 s.lip H H
  mid : s.Fits I s.lip s.lip H H
  an : 0 ≤ a
  bn : 0 ≤ b
  room : a + b ≤ H

private theorem Couple.whole {s : Scene W} {I : Band} {a b H t w : ℝ} (c : s.Couple I a b H)
    (ht : t ≤ H) : s.tri I 0 s.lip t H w = s.tri I s.lip s.lip t H w :=
  (c.lo.earlier ht).cross (c.mid.earlier ht) c.weak (zero_add _).symm (by simp) ht ((c.an.trans (le_add_of_nonneg_right c.bn)).trans c.room)

private theorem Couple.meet {s : Scene W} {I : Band} {a b H t w : ℝ} (c : s.Couple I a b H)
    (ht : t ≤ H) :
    s.tri I 0 s.lip t a w ⊓ s.tri I s.lip s.lip t b w =
      s.tri I 0 s.lip t a w ⊓ s.pkt (I.translate s.lip) b w := by
  have ah := (le_add_of_nonneg_right c.bn).trans c.room
  have bh := (le_add_of_nonneg_left c.an).trans c.room
  have hnh := c.an.trans ah
  have xv : s.tri I 0 s.lip t a w ⊓ s.pkt (I.translate s.lip) b w ≤ s.tri I s.lip s.lip t b w := by
    rw [← (c.mid.earlier ht).inter c.bn bh, ← c.whole ht]
    exact inf_le_inf (tri_mono le_rfl ah) le_rfl
  exact le_antisymm (inf_le_inf le_rfl ((c.mid.earlier ht).pkt_bound bh)) (le_inf inf_le_left xv)

private theorem Couple.bound {s : Scene W} {I : Band} {a b H t w : ℝ} (c : s.Couple I a b H)
    (ht : t ≤ H) :
    s.wtL (s.tri I 0 s.lip t a w ⊓ s.pkt (I.translate s.lip) b w) ≤
      s.lip * (s.F.ρ * I.dNu) * a * b := by
  have ah := (le_add_of_nonneg_right c.bn).trans c.room
  have bh := (le_add_of_nonneg_left c.an).trans c.room
  have hnh := c.an.trans ah
  have ratio_gt : 1 < Real.exp s.lip := Real.one_lt_exp_iff.mpr s.pos
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi b)
    (tendsto_id.const_mul (s.lip * (s.F.ρ * I.dNu) * a)))
  filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
  have step : s.Step (w - x * s.lip) w x := ⟨c.bn.trans hx.le, by ring⟩
  let δ := (Real.exp s.lip - 1) * max (x - b) 0
  have hδ : 0 < δ := mul_pos (sub_pos.mpr ratio_gt) (lt_max_of_lt_left (sub_pos.mpr hx))
  have le_drop : ∀ (t' : ℝ), t' ≤ H →
      s.wtL (s.tri I 0 s.lip t' a w ⊓ s.pkt (I.translate s.lip) b w) ≤
        s.wtL (s.tri I 0 s.lip t' a w) - s.wtL (s.move (w - x * s.lip) (s.tri I 0 s.lip t' a w)) := by
    intro t' ht'
    obtain ⟨n, hn⟩ := exists_nat_gt (t' / δ)
    replace hn := (div_lt_iff₀ hδ).mp hn
    induction n generalizing t' with
    | zero =>
      have neg : t' < 0 := by simpa using hn
      simp [tri_bot neg, s.move_bot, s.wtL_bot]
    | succ n ih =>
      have le := sub_le_self t' hδ.le
      rw [Nat.cast_succ] at hn
      have prev := ih (t' - δ) (le.trans ht') (by linarith)
      have le' := (sub_le_self (t' - δ) step.nn).trans le
      have hmid_le : s.move (w - x * s.lip) (s.tri I 0 s.lip t' a w ⊓ s.pkt (I.translate s.lip) b w) ≤
          s.move (w - x * s.lip) (s.tri I 0 s.lip (t' - δ) a w) := by
        have xv : s.tri I 0 s.lip t' a w ⊓ s.pkt (I.translate s.lip) b w ≤ s.tri I s.lip s.lip t' b w := by
          rw [← (c.mid.earlier ht').inter c.bn bh, ← c.whole ht']
          exact inf_le_inf (tri_mono le_rfl ah) le_rfl
        have quick := (c.mid.earlier ht').lower_quick step le' ratio_gt.le (mul_comm _ _).le
          (le'.trans ht') c.bn bh (by dsimp [δ]; linarith)
        rw [(c.lo.earlier (le.trans ht')).lower step (le'.trans ht') c.an ah,
            ← (c.lo.earlier (le'.trans ht')).inter c.an ah]
        exact le_inf ((s.move_mono _ xv).trans (quick.trans ((tri_mono le_rfl bh).trans (c.whole (le'.trans ht')).ge)))
          (s.sees_move_pkt (sees_thinner s c.lo.see ah)
            (inf_le_left.trans ((c.lo.earlier ht').pkt_bound ah)) _)
      have hmono := (c.lo.earlier ht').mono (w := w) le ah
      have hb := s.drop_mono (sup_le hmono (inf_le_left (b := s.pkt (I.translate s.lip) b w))) (w - x * s.lip)
      rw [s.move_sup, sup_eq_left.mpr hmid_le] at hb
      have hval := s.wtL_val (s.tri I 0 s.lip (t' - δ) a w) (s.tri I 0 s.lip t' a w ⊓ s.pkt (I.translate s.lip) b w)
      have hinter : s.tri I 0 s.lip (t' - δ) a w ⊓ (s.tri I 0 s.lip t' a w ⊓ s.pkt (I.translate s.lip) b w) =
          s.tri I 0 s.lip (t' - δ) a w ⊓ s.pkt (I.translate s.lip) b w := by
        rw [← inf_assoc, inf_eq_left.mpr hmono]
      rw [hinter] at hval; linarith
  exact (le_drop t ht).trans ((c.lo.earlier ht).loss_chain step c.an ah |> fun ⟨l, m, r⟩ => l.trans (m.trans r))

private theorem Couple.exact_pair {s : Scene W} {I : Band} {a b H w : ℝ} (c : s.Couple I a b H) :
    s.tri I 0 s.lip (a + b) a w ⊔ s.tri I s.lip s.lip (a + b) b w = s.tri I 0 s.lip (a + b) H w ∧
    s.wtL (s.tri I 0 s.lip (a + b) a w ⊓ s.pkt (I.translate s.lip) b w) =
      s.lip * (s.F.ρ * I.dNu) * a * b := by
  have ah := (le_add_of_nonneg_right c.bn).trans c.room
  have bh := (le_add_of_nonneg_left c.an).trans c.room
  have le : s.tri I 0 s.lip (a + b) a w ⊔ s.tri I s.lip s.lip (a + b) b w ≤
      s.tri I 0 s.lip (a + b) H w :=
    sup_le (tri_mono le_rfl ah) ((tri_mono le_rfl bh).trans (c.whole c.room).ge)
  have val := s.wtL_val (s.tri I 0 s.lip (a + b) a w) (s.tri I s.lip s.lip (a + b) b w)
  rw [c.meet c.room, (c.lo.earlier c.room).weight ah c.an (le_add_of_nonneg_right c.bn),
      (c.mid.earlier c.room).weight bh c.bn (le_add_of_nonneg_left c.an)] at val
  have wt : s.wtL (s.tri I 0 s.lip (a + b) H w) = s.lip * (s.F.ρ * I.dNu) * area (a + b) (a + b) := by
    rw [tri_full c.room, (c.lo.earlier c.room).weight c.room (add_nonneg c.an c.bn) le_rfl]
  unfold area at wt val
  have bd := c.bound (w := w) c.room
  refine ⟨eq_of_ge le (by linarith), le_antisymm bd (by linarith [s.strict.monotone le])⟩

theorem Couple.prefix_le {s : Scene W} {I : Band} {a b H y d w : ℝ} (c : s.Couple I a b H)
    (hy : 0 ≤ y) (hd : 0 ≤ d) (dur : d ≤ (a + b - y) * (s.lip * I.nuLo)) :
    s.rect (I.box y) d w ⊔ s.rect ((I.translate s.lip).box y) d w ≤
      s.pkt I a w ⊔ s.pkt (I.translate s.lip) b w := by
  have yy : y ≤ a + b := sub_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans dur) (mul_pos s.pos I.nuLo_pos))
  rw [mul_comm] at dur
  have yh := yy.trans c.room
  have f := c.lo.earlier c.room; have g := c.mid.earlier c.room
  have ah := (le_add_of_nonneg_right c.bn).trans c.room
  have bh := (le_add_of_nonneg_left c.an).trans c.room
  have le := sup_le (f.enter (w := w) le_rfl le_rfl hy yh yy hd dur)
    ((g.enter le_rfl le_rfl hy yh yy hd dur).trans (c.whole c.room).ge)
  rw [← c.exact_pair.1] at le
  simpa using le.trans (sup_le_sup (f.pkt_bound ah) (g.pkt_bound bh))

theorem Couple.triple {s : Scene W} {I : Band} {a b c H w : ℝ}
    {M : Mask (s.L w)} {m mν : Band → ℝ}
    (k : s.Couple I a b H)
    (mid : s.Fits I s.lip (s.lip * Real.exp s.lip) H H)
    (high : s.Fits I (s.lip + s.lip) (s.lip * Real.exp s.lip) H H)
    (cn : 0 ≤ c) (tH : a + b + c ≤ H) (mass : BandWeighted I m mν)
    (lowLaw : s.Laws M m I 0 H) (midLaw : s.Laws M m I s.lip H)
    (highLaw : s.Laws M m I (s.lip + s.lip) H) :
    s.lip * mν I * (a + Real.exp s.lip * b) * c ≤
      M.low (s.pkt (I.translate (s.lip + s.lip)) c w ⊓
        (s.pkt (I.translate 0) a w ⊔ s.pkt (I.translate s.lip) b w)) := by
  let l := s.lip; let p := Real.exp l; let q := l * p; let z := l + l
  let T := b + c; let t := a + b + c
  have rq : l ≤ q := le_mul_of_one_le_right s.pos.le (Real.one_le_exp s.pos.le)
  have ppos : 0 < p := Real.exp_pos l
  obtain ⟨u, Tu, ut, cross⟩ : ∃ u, T ≤ u ∧ u ≤ t ∧ l * (t - T) = q * (u - T) := by
    refine ⟨a / p + T, le_add_of_nonneg_left (div_nonneg k.an ppos.le),
      by dsimp [t, T]; linarith [div_le_self k.an (Real.one_le_exp s.pos.le)], ?_⟩
    have htT : t - T = a := by dsimp [t, T]; ring
    rw [htT, add_sub_cancel_right]; dsimp [q]; rw [mul_assoc, mul_div_cancel₀ _ ppos.ne']
  have early : a + b ≤ t := le_add_of_nonneg_right cn
  have bu : b ≤ u := (le_add_of_nonneg_right cn).trans Tu
  have cu : c ≤ u := (le_add_of_nonneg_left k.bn).trans Tu
  have uH := ut.trans tH; have cH := cu.trans uH
  have ah := (le_add_of_nonneg_right k.bn).trans k.room
  have bh := (le_add_of_nonneg_left k.an).trans k.room
  have nh := k.an.trans ah
  have low := k.lo.earlier tH; have first := k.mid.earlier tH
  have second := mid.earlier uH; have last := high.earlier uH
  have hstab : s.tri I 0 l t a w ⊓ s.pkt (I.translate l) b w =
      s.tri I 0 l (a + b) a w ⊓ s.pkt (I.translate l) b w :=
    (eq_of_ge (inf_le_inf ((k.lo.earlier tH).mono early ah) le_rfl)
      ((k.bound tH).trans k.exact_pair.2.ge)).symm
  have hinter : M.low (s.tri I 0 l t a w ⊓ s.pkt (I.translate l) b w) = l * mν I * a * b := by
    rw [hstab]
    have f := k.lo.earlier k.room
    have u' := f.has mass lowLaw ah k.an (le_add_of_nonneg_right k.bn)
    have v' := (k.mid.earlier k.room).has mass midLaw bh k.bn (le_add_of_nonneg_left k.an)
    have val := u'.tight.val v'.tight
    rw [u'.1, v'.1, k.exact_pair.1, k.meet k.room, (f.has_full mass lowLaw (add_nonneg k.an k.bn) k.room).1] at val
    unfold area at val; linarith
  have hhull : M.low (s.tri I l l t H w ⊔ s.tri I l q u H w) ≤
      l * mν I * area t t + q * mν I * area u T - l * mν I * area t T := by
    have scale_mul : ∀ (r1 r2 u1 v1 : ℝ), r1 * u1 ≤ r2 * v1 → ∀ (J : Band), r1 * J.nuLo * u1 ≤ r2 * J.nuLo * v1 :=
      fun r1 r2 u1 v1 le J => by
        rw [show r1 * J.nuLo * u1 = r1 * u1 * J.nuLo by ring,
            show r2 * J.nuLo * v1 = r2 * v1 * J.nuLo by ring]
        exact mul_le_mul_of_nonneg_right le J.nuLo_pos.le
    have Tt := Tu.trans ut; have TH := Tt.trans tH
    have hleft : s.tri I l l t T w ≤ s.tri I l q u T w :=
      tri_le_iff.mpr fun J h =>
        (s.cap_le_iff (I := J.translate l) (q := l * J.nuLo) (t := t) (a := T) (w := w)).mpr fun y hy yt lt => by
          have hdur_le : l * (t - y) ≤ q * (u - y) := by
            have hdiff : q * (u - y) - l * (t - y) = (q - l) * (T - y) := by
              have h1 : q * (u - y) = q * (u - T) + q * (T - y) := by ring
              have h2 : l * (t - y) = l * (t - T) + l * (T - y) := by ring
              rw [h1, h2, ← cross]; ring
            have hnn := mul_nonneg (sub_nonneg.mpr rq) (sub_nonneg.mpr yt)
            linarith
          exact ((second.sub h).enter (w := w) TH le_rfl hy yt (yt.trans Tu)
            (Scene.dur_nonneg (first.sub h).lo lt) (scale_mul l q (t - y) (u - y) hdur_le J)).trans
            (tri_mono h le_rfl)
    have hright : s.tri I l q u H w ≤ s.tri I l l t H w ⊔ s.tri I l q u T w :=
      tri_le_iff.mpr fun J h =>
        (s.cap_le_iff (I := J.translate l) (q := q * J.nuLo) (t := u) (a := H) (w := w)).mpr fun y hy yH yu => by
          rcases le_total y T with le | le
          · exact ((s.rect_le_cap (I := J.translate l) (q := q * J.nuLo) (t := u) (a := T) hy le yu).trans
              (cap_le_tri (I := I) (J := J) h)).trans le_sup_right
          · have hdur_le : q * (u - y) ≤ l * (t - y) := by
              have hdiff : l * (t - y) - q * (u - y) = (q - l) * (y - T) := by
                have h1 : q * (u - y) = q * (u - T) - q * (y - T) := by ring
                have h2 : l * (t - y) = l * (t - T) - l * (y - T) := by ring
                rw [h1, h2, ← cross]; ring
              have hnn := mul_nonneg (sub_nonneg.mpr rq) (sub_nonneg.mpr le)
              linarith
            exact (((first.sub h).enter (w := w) le_rfl le_rfl hy yH (yu.trans ut)
              (Scene.dur_nonneg (second.sub h).lo yu) (scale_mul q l (u - y) (t - y) hdur_le J)).trans
              (tri_mono h le_rfl)).trans le_sup_left
    refine (M.mono_low (sup_le le_sup_left hright)).trans ?_
    have a' := first.has_full mass midLaw ((add_nonneg k.bn cn).trans Tt) tH
    have b' := second.has mass midLaw TH (add_nonneg k.bn cn) Tu
    rw [← a'.1, ← b'.1, ← (first.has mass midLaw TH (add_nonneg k.bn cn) Tt).1, a'.tight.val b'.tight,
        le_sub_iff_add_le]
    exact add_le_add le_rfl (M.mono_low (le_inf (tri_mono le_rfl TH) hleft))
  refine le_trans ?_ (mask_triple M (low.pkt_bound ah) (second.pkt_bound bh) (last.pkt_bound cH)
    ((tri_mono le_rfl ah).trans (k.whole tH).le) (tri_mono le_rfl bh)
    ((tri_mono le_rfl cH).trans (second.cross last k.weak rfl le_rfl uH nh).ge))
  rw [(low.has mass lowLaw ah k.an ((le_add_of_nonneg_right k.bn).trans early)).1,
      (second.has mass midLaw bh k.bn bu).1, (last.has mass highLaw cH cn cu).1, hinter]
  refine le_trans ?_ (sub_le_sub le_rfl hhull)
  unfold area; dsimp only [T, t, l, p, q]; exact le_of_eq (by ring)

end Scene

private def mkScene {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (M : Box) {D : ℝ} (nn : 0 ≤ D) : Scene W :=
  ⟨inferInstance, F, P, h.toPeriodRF, p, hp,
    (fun B _ _ le => (h.sharp B hp le).lower),
    (fun B u v _ => (sharpRF_hasRate_slot h.toSharpRF B u v).le), M, D, nn⟩

theorem upgrade {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P)
    (lower : ∀ (B : Box) (p : Nat.Primes), p ∈ P → ∀ u v, u ≤ v →
      ((F.slot B).rad p u v).im ≤ (W.place (some p)).power (B.lowDepth p (v - u)) (F.S B v))
    (slope : ∀ (B : Box) (u v : ℝ), u ≤ v →
      W.d (F.S B v) - W.d (F.S B u) ≤ F.ρ * B.vol * (v - u)) : F.SharpRF P where
  toPeriodRF := h
  sharp B {p} hp {u v} le :=
    let s : Scene W := ⟨inferInstance, F, P, h, p, hp, (fun A => lower A p hp), slope, B,
      B.highDepth p (v - u), B.highDepth_nonneg p (sub_nonneg.mpr le)⟩
    Scene.sharp_scene s le rfl

theorem pairOverlap {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ) : PairOverlap F p w := by
  rintro I _ rfl M D a b ha hb fit i j y d hy hd le
  rw [mul_comm] at fit
  have nn : 0 ≤ D := (mul_nonneg (mul_nonneg (SeedC04.logPrime_pos p).le I.nuHi_pos.le) (add_nonneg ha hb)).trans fit
  let s := mkScene h hp M nn
  have k : s.Couple I a b (a + b) :=
    ⟨h, ⟨s.pos.le, fit, Or.inr ⟨h, by rw [band_translate_zero]; exact i⟩⟩,
      ⟨s.pos.le, fit, Or.inr ⟨h, j⟩⟩, ha, hb, le_rfl⟩
  exact Scene.L.le_iff.mp (k.prefix_le (w := w) hy hd le)

theorem threeCollision {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ) : ThreeCollision F p w := by
  rintro I _ _ rfl rfl M D a b c H ha hb hc room fit i j k m mν mass L U col law
  rw [band_translate_translate] at k ⊢
  have ab := (le_add_of_nonneg_right hc).trans room
  have n := (add_nonneg ha hb).trans ab
  have nn : 0 ≤ D := (mul_nonneg n (mul_nonneg (SeedC04.logPrime_pos p).le (I.translate (logPrime p)).nuHi_pos.le)).trans fit
  let s := mkScene h hp M nn
  have large : s.lip * Real.exp s.lip * I.nuHi * H ≤ D := by
    rw [mul_comm, mul_right_comm s.lip, mul_assoc s.lip]
    rw [band_nuHi_translate] at fit; exact fit
  have le := le_mul_of_one_le_right s.pos.le (Real.one_le_exp s.pos.le)
  have q := s.pos.le.trans le
  have small := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le I.nuHi_pos.le) n).trans large
  have pair : s.Couple I a b H :=
    ⟨h, ⟨s.pos.le, small, Or.inr ⟨h, by rw [band_translate_zero]; exact i⟩⟩,
      ⟨s.pos.le, small, Or.inr ⟨h, j⟩⟩, ha, hb, ab⟩
  let mask : Mask (s.L w) := {
    low x := L x.cut
    high x := U x.cut
    le x := col.le x.le
    mono_low := fun _ _ t => col.anti_L t (Scene.L.le _)
    mono_high := fun _ _ t => col.anti_U t (Scene.L.le _)
    sup_low x y := (col.super_L x.le y.le).trans (add_comm _ _).le
    sup_high x y := (add_comm _ _).le.trans (col.sub_U x.le y.le)
  }
  have laws : ∀ (r : ℕ), r ≤ 2 → s.Laws mask m I (r * s.lip) H :=
    fun r hr J le y hy yH d hd ld => law r hr J le y ⟨hy, yH⟩ d ⟨hd, ld⟩
  have main := pair.triple (M := mask)
    ⟨q, large, Or.inr ⟨h, j⟩⟩ ⟨q, large, Or.inr ⟨h, k⟩⟩ hc room mass
    (by simpa using laws 0 (by decide))
    (by simpa using laws 1 (by decide))
    (by simpa [two_mul] using laws 2 le_rfl)
  rw [band_translate_zero] at main
  rw [← exp_logPrime]
  exact main

end Overlap

theorem slotTheory : SlotTheory where
  maxEval h := weakRF_maxEval h
  upgrade := Overlap.upgrade
  pairOverlap := Overlap.pairOverlap
  threeCollision := Overlap.threeCollision

end Conjectures.Bsd.ClosureStFinishService.LocalAux
