import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Tail
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Digit
import Conjectures.CenterManuscripts.SurfaceGrowthGap.Assembly

namespace SurfaceFilterTrichotomy
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB Polynomial

/-- Sum of magnitudes of all fixed-`t` parameters and polynomial evaluations at `T = S.T b e t`. -/
def constSum {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (t : ℤ) : ℕ :=
  (D.K.eval T).natAbs + (D.a.eval T).natAbs + (D.b.eval T).natAbs + (D.c.eval T).natAbs +
  (D.κ.eval T).natAbs + (D.α.eval T).natAbs + (D.β.eval T).natAbs +
  (D.cX.eval T).natAbs + (D.cY.eval T).natAbs +
  (X.W0.eval T).natAbs + (X.We.eval T).natAbs + (X.Wx.eval T).natAbs +
  (X.Wy.eval T).natAbs + (X.Wz.eval T).natAbs +
  (T ^ X.d).natAbs + X.M + e + t.natAbs

/-- Exponent `J` so that `(env D T).Fit 2 J` holds for every `t : ℤ`. -/
def JAt {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) : ℕ :=
  (2 * S.D.K.eval (S.T b e t)).natAbs

/-- Monomial cap for fixed-`t` sign comparison. -/
def mAt {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  cap (constSum S.X (S.T b e t) e t + 6 + 24 + mass L + 4)

/-- Prefix depth for fixed-`t` sign comparison. -/
def hAt {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  2 * mAt S b e t L + 1

/-- Thickness parameter for fixed-`t` `Tall` condition. -/
def BAt {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  let m := mAt S b e t L
  (m + 1) * (m + 1) + (2 * m) * (2 * m) * JAt S b e t

/-- Congruence modulus at fixed `(e, b, t, L)`. -/
def MAt {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  period S.X (S.T b e t) (modulus L)

/-- Extendible-branch witness predicate at fixed `(e, b, t, L)`. -/
def passAt {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) (w : Word) : Prop :=
  Reduced w ∧ Tall (BAt S b e t L) (w.drop (hAt S b e t L)) ∧
  S.valid e (S.T b e t) w ∧ test L (extend t (point S.X (S.T b e t) e w))

lemma fit_two {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) :
    (env S.D (S.T b e t)).Fit 2 (JAt S b e t) := by
  have hg := S.env_good b e t
  refine ⟨hg, le_rfl, by have := hg.kbig; omega, ?_⟩
  change 2 * S.D.K.eval (S.T b e t) ≤ (2 : ℤ) ^ (2 * S.D.K.eval (S.T b e t)).natAbs
  have hK : 0 < S.D.K.eval (S.T b e t) := by have := hg.Kbig; change 6 < S.D.K.eval (S.T b e t) at this; omega
  have hlt : (2 * S.D.K.eval (S.T b e t)).natAbs < 2 ^ (2 * S.D.K.eval (S.T b e t)).natAbs :=
    Nat.lt_two_pow_self
  have hltZ : (((2 * S.D.K.eval (S.T b e t)).natAbs : ℕ) : ℤ) ≤
      ((2 ^ (2 * S.D.K.eval (S.T b e t)).natAbs : ℕ) : ℤ) := by exact_mod_cast hlt.le
  rw [Int.natAbs_of_nonneg (by omega)] at hltZ
  simpa using hltZ

lemma cost_const_le (d : Args) {n : ℕ} (z : ℤ) (hz : z.natAbs ≤ n) : Cost d n (both z) :=
  Cost.const d z (hz.trans (cap_gt n).le)

private lemma nat_le_sum18 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ) :
    let s := a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18
    a1 ≤ s ∧ a2 ≤ s ∧ a3 ≤ s ∧ a4 ≤ s ∧ a5 ≤ s ∧ a6 ≤ s ∧ a7 ≤ s ∧ a8 ≤ s ∧ a9 ≤ s ∧
    a10 ≤ s ∧ a11 ≤ s ∧ a12 ≤ s ∧ a13 ≤ s ∧ a14 ≤ s ∧ a15 ≤ s ∧ a16 ≤ s ∧ a17 ≤ s ∧ a18 ≤ s := by
  intro s
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma rep_linear_at {N M : ℕ} {Q : Quad N} {a b c u : Z}
    (ha : Rep Q M a) (hb : Cost Q.toArgs M b) (hc : Rep Q M c)
    (h1 : 0 < b.1) (h2 : 0 < b.2) (he : a + b * u = c) : Rep Q (M + 4) u := by
  have h := hc.sub ha
  rw [← he, add_sub_cancel_left] at h
  exact h.div (hb.mono (by omega)) h1 h2

set_option maxHeartbeats 1500000 in
lemma rep_link_fixed {D : Data} (X : Aux D) {T : ℤ} {e N M : ℕ} {t : ℤ} {w v : Word} {p q : Pt}
    (Q : Quad N) (hNM : N ≤ M) (hn : constSum X T e t ≤ M)
    (hB : Big D X T)
    (hv : ∀ i, Rep Q M (orbAt D w T i, orbAt D v T i))
    (hp : link X T e w p) (hq : link X T e v q) :
    ∀ i, Rep Q (M + 24) (extend t p i, extend t q i) := by
  have hcs := nat_le_sum18 (D.K.eval T).natAbs (D.a.eval T).natAbs (D.b.eval T).natAbs (D.c.eval T).natAbs
    (D.κ.eval T).natAbs (D.α.eval T).natAbs (D.β.eval T).natAbs (D.cX.eval T).natAbs (D.cY.eval T).natAbs
    (X.W0.eval T).natAbs (X.We.eval T).natAbs (X.Wx.eval T).natAbs (X.Wy.eval T).natAbs (X.Wz.eval T).natAbs
    (T ^ X.d).natAbs X.M e t.natAbs
  have hN (z : ℤ) (hz : z.natAbs ≤ constSum X T e t) : Cost Q.toArgs M (both z) :=
    cost_const_le Q.toArgs z (hz.trans hn)
  have hr (z : ℤ) (hz : z.natAbs ≤ constSum X T e t) : Rep Q M (both z) :=
    Rep.base hNM (hN z hz)
  have hx : Rep Q (M + 4) (p 0, q 0) :=
    rep_linear_at (hr (D.α.eval T) hcs.2.2.2.2.2.1)
      (hN (D.cX.eval T) hcs.2.2.2.2.2.2.2.1) (hv 0)
      hB.pX hB.pX (Prod.ext hp.1 hq.1)
  have hy : Rep Q (M + 4) (p 1, q 1) :=
    rep_linear_at (hr (D.β.eval T) hcs.2.2.2.2.2.2.1)
      (hN (D.cY.eval T) hcs.2.2.2.2.2.2.2.2.1) (hv 1)
      hB.pY hB.pY (Prod.ext hp.2.1 hq.2.1)
  have hM : Rep Q M (both (X.M : ℤ)) := hr (X.M : ℤ) (by rw [Int.natAbs_natCast]; exact hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have he : Rep Q M (both (e : ℤ)) := hr (e : ℤ) (by rw [Int.natAbs_natCast]; exact hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have h1 : Rep Q M 1 := Rep.base hNM (Cost.one _ _)
  have hz : Rep Q (M + 24) (p 2, q 2) := by
    have ha := ((hr (X.W0.eval T) hcs.2.2.2.2.2.2.2.2.2.1).mono (by omega)).add
      ((hr (X.We.eval T) hcs.2.2.2.2.2.2.2.2.2.2.1).mul he)
    have hb := ((hr (X.Wx.eval T) hcs.2.2.2.2.2.2.2.2.2.2.2.1).mono (by omega)).mul hx
    have hd := ((hr (X.Wy.eval T) hcs.2.2.2.2.2.2.2.2.2.2.2.2.1).mono (by omega)).mul hy
    have hh := ((ha.mono (by omega)).add hb).add (hd.mono (by omega))
    have hf := hM.mul (hv 2)
    have hg := (((h1.add he).mono (by omega)).add hx).add (hy.mono (by omega))
    have hk := ((hr (T ^ X.d) hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).mono (by omega)).mul hg
    let u : Z := (p 2, q 2) - both (T ^ X.d) * (1 + both (e : ℤ) + (p 0, q 0) + (p 1, q 1))
    have hu : Rep Q (M + 16) u := by
      have hh' := (hf.mono (show M + 4 ≤ M + 12 by omega)).sub hh
      have eq : both (X.M : ℤ) * (orbAt D w T 2, orbAt D v T 2) -
          (both (X.W0.eval T) + both (X.We.eval T) * both (e : ℤ) +
            both (X.Wx.eval T) * (p 0, q 0) + both (X.Wy.eval T) * (p 1, q 1)) =
          both (X.Wz.eval T) * u := by
        ext <;> simp only [both, u, Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul,
          Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one]
        · have h := hp.2.2; unfold wnum at h; linarith
        · have h := hq.2.2; unfold wnum at h; linarith
      rw [eq] at hh'
      exact hh'.div ((hN (X.Wz.eval T) hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1).mono (by omega)) hB.pZ hB.pZ
    have hz' := hu.add (hk.mono (by omega))
    unfold u at hz'
    rw [sub_add_cancel] at hz'
    exact hz'.mono (by omega)
  intro i
  fin_cases i
  · exact (hr t hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).mono (by omega)
  · exact hx.mono (by omega)
  · exact hy.mono (by omega)
  · exact hz

lemma apart_mono {r1 r2 x y X Y : ℤ} (h1 : 0 < x) (h2 : 0 < y) (h3 : 0 < X) (h4 : 0 < Y)
    (hr : r1 ≤ r2) (h : Apart r2 r2 x y X Y) : Apart r1 r1 x y X Y := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨(mul_le_mul_of_nonneg_left hr h1.le).trans_lt a,
      (mul_le_mul_of_nonneg_left hr h3.le).trans_lt b⟩
  · exact Or.inr ⟨(mul_le_mul_of_nonneg_left hr h2.le).trans_lt a,
      (mul_le_mul_of_nonneg_left hr h4.le).trans_lt b⟩

set_option maxHeartbeats 2000000 in
lemma viaAt {W : ℕ → Prop} (S : SFB.Setup W) {b e : ℕ} {t : ℤ} {L : Tests}
    {i : I} {a u v : Word} {p q : Pt}
    (ha : a.length = 2 * mAt S b e t L)
    (hu : Tall (BAt S b e t L) u) (hv : Tall (BAt S b e t L) v)
    (hr : Reduced (i :: (a ++ u))) (hr' : Reduced (i :: (a ++ v)))
    (hp : link S.X (S.T b e t) e (i :: (a ++ u)) p)
    (hq : link S.X (S.T b e t) e (i :: (a ++ v)) q)
    (hpq : ∀ j, p j ≡ q j [ZMOD modulus L]) :
    test L (extend t p) ↔ test L (extend t q) := by
  obtain ⟨j, l, hij, hil, hjl⟩ := (by decide : ∀ i : I, ∃ j l : I, i ≠ j ∧ i ≠ l ∧ j ≠ l) i
  set T := S.T b e t
  set n := constSum S.X T e t
  set m := mAt S b e t L
  set F := env S.D T
  set P : I → Z := fun r => (orbAt S.D (a ++ u) T r, orbAt S.D (a ++ v) T r)
  set R : I → Z := fun r => (orbAt S.D (i :: (a ++ u)) T r, orbAt S.D (i :: (a ++ v)) T r)
  set τ : ℤ := (m : ℤ) + 1
  let d : Args := ⟨(τ, τ), P j, P l⟩
  have hcs := nat_le_sum18 (S.D.K.eval T).natAbs (S.D.a.eval T).natAbs (S.D.b.eval T).natAbs (S.D.c.eval T).natAbs
    (S.D.κ.eval T).natAbs (S.D.α.eval T).natAbs (S.D.β.eval T).natAbs (S.D.cX.eval T).natAbs (S.D.cY.eval T).natAbs
    (S.X.W0.eval T).natAbs (S.X.We.eval T).natAbs (S.X.Wx.eval T).natAbs (S.X.Wy.eval T).natAbs (S.X.Wz.eval T).natAbs
    (T ^ S.X.d).natAbs S.X.M e t.natAbs
  have hN (z : ℤ) (hz : z.natAbs ≤ n) : Cost d n (both z) := cost_const_le d z hz
  have hlin (r : I) : Cost d n (both ((linP S.D r).eval T)) := by
    fin_cases r
    · exact hN (S.D.a.eval T) hcs.2.1
    · exact hN (S.D.b.eval T) hcs.2.2.1
    · exact hN (S.D.c.eval T) hcs.2.2.2.1
  obtain ⟨-, hx, hy⟩ := Cost.vars d n
  have hS : Cost d (n + 6) (R i + P i) := by
    have hh := (((hN (S.D.K.eval T) hcs.1).mono (by omega)).mul (hx.mul hy)).add
      ((hlin i).mono (by omega))
    rw [show R i + P i = both (S.D.K.eval T) * (d.x * d.y) + both ((linP S.D i).eval T) from
      Prod.ext (roots hij hil hjl S.D T (a ++ u)).1 (roots hij hil hjl S.D T (a ++ v)).1]
    exact hh.mono (by omega)
  have hP : Cost d (n + 6) (R i * P i) := by
    rw [show R i * P i = d.x * d.x + d.y * d.y -
        (both ((linP S.D j).eval T) * d.x + both ((linP S.D l).eval T) * d.y) - both (S.D.κ.eval T) from
      Prod.ext (roots hij hil hjl S.D T (a ++ u)).2 (roots hij hil hjl S.D T (a ++ v)).2]
    exact (((hx.mul hx).add (hy.mul hy)).sub (((hlin j).mul hx).add ((hlin l).mul hy))).sub
      ((hN (S.D.κ.eval T) hcs.2.2.2.2.1).mono (by omega))
  have hfg := S.env_good b e t
  let Q : Quad (n + 6) := ⟨d, R i, P i, hfg.advance hr, hfg.advance hr', hS, hP⟩
  have hR (r : I) : Rep Q (n + 6) (R r) := by
    rcases (by decide : ∀ i j l r : Fin 3, i ≠ j → i ≠ l → j ≠ l → r = i ∨ r = j ∨ r = l)
      i j l r hij hil hjl with rfl | rfl | rfl
    · exact Rep.root Q
    · rw [show R r = P r from Prod.ext (E.other F (a ++ u) hij.symm) (E.other F (a ++ v) hij.symm)]
      exact Rep.base le_rfl (hx.mono (by omega))
    · rw [show R r = P r from Prod.ext (E.other F (a ++ u) hil.symm) (E.other F (a ++ v) hil.symm)]
      exact Rep.base le_rfl (hy.mono (by omega))
  have hE := rep_link_fixed (t := t) S.X Q le_rfl (Nat.le_add_right n 6) (S.size b e t) hR hp hq
  have hok : Q.toArgs.Ok m := by
    have h1 := (hfg.inv (SurfaceCore.reduced_tail hr)).1
    have h2 := (hfg.inv (SurfaceCore.reduced_tail hr')).1
    refine ⟨by change (m : ℤ) < (m : ℤ) + 1; omega, by change (m : ℤ) < (m : ℤ) + 1; omega,
      by change 0 < F.v (a ++ u) j; linarith [h1 j], by change 0 < F.v (a ++ u) l; linarith [h1 l],
      by change 0 < F.v (a ++ v) j; linarith [h2 j], by change 0 < F.v (a ++ v) l; linarith [h2 l], ?_⟩
    intro c1 c2 hc1 hc2
    have hcmp := (fit_two S b e t).compare (fit_two S b e t) hu hv (2 * m) a j l i c1 c2
      ((m + 1) * (m + 1)) hjl hij.symm hil.symm hc1 hc2 ha.ge le_rfl hr hr'
    have hpow : τ ^ (m + 1) ≤ (2 : ℤ) ^ ((m + 1) * (m + 1)) := by
      have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      have hltZ : τ ≤ (2 : ℤ) ^ (m + 1) := by
        change (m : ℤ) + 1 ≤ _
        exact_mod_cast hlt.le
      calc τ ^ (m + 1) ≤ ((2 : ℤ) ^ (m + 1)) ^ (m + 1) :=
            pow_le_pow_left₀ (by omega) hltZ (m + 1)
        _ = (2 : ℤ) ^ ((m + 1) * (m + 1)) := by rw [← pow_mul]
    exact apart_mono
      (pow_pos (by change 0 < F.v (a ++ u) j; linarith [h1 j]) c1)
      (pow_pos (by change 0 < F.v (a ++ u) l; linarith [h1 l]) c2)
      (pow_pos (by change 0 < F.v (a ++ v) j; linarith [h2 j]) c1)
      (pow_pos (by change 0 < F.v (a ++ v) l; linarith [h2 l]) c2) hpow hcmp
  apply test_eq hE hok
  intro r
  fin_cases r
  · exact Int.ModEq.refl t
  · exact hpq 0
  · exact hpq 1
  · exact hpq 2

lemma restoreAt {W : ℕ → Prop} (S : SFB.Setup W) {b e : ℕ} {t : ℤ} {L : Tests} {w : Word}
    (hw : passAt S b e t L w) (x : Word) :
    ∃ y c : Word, passAt S b e t L y ∧
      c.length ≤ hAt S b e t L + span (BAt S b e t L) (MAt S b e t L) ∧
      y.length ≤ hAt S b e t L + span (BAt S b e t L) (MAt S b e t L) + x.length ∧
      orbAt S.D y (S.T b e t) = orbAt S.D (c ++ x) (S.T b e t) := by
  obtain ⟨hr, hu, hp, htest⟩ := hw
  obtain ⟨i, a, v, rfl, ha, hv⟩ := tall_cut hu
  set F := env S.D (S.T b e t)
  set M := MAt S b e t L
  have : NeZero M := ⟨(period_pos (S.size b e t) (modulus_pos L)).ne'⟩
  have hr0 : Reduced (i :: a) := (reduced_iff_chain _).mpr
    ((reduced_iff_chain ((i :: a) ++ v)).mp hr).left_of_append
  obtain ⟨u, c, hr', hu', hc, hl, he, hmod⟩ := correct (M := M) F (i :: a) v x hr0 (BAt S b e t L)
  have hm : modPt M (F.v ((i :: a) ++ u)) = modPt M (F.v ((i :: a) ++ v)) := by
    rw [E.mod_app, E.mod_app, hmod]
  obtain ⟨q, hq, hc'⟩ := link.move hp (S.size b e t) hm
  have hh : (i :: a).length = hAt S b e t L := by simp [ha, hAt]
  refine ⟨(i :: a) ++ u, (i :: a) ++ c, ⟨hr', ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← hh, List.drop_left]; exact hu'
  · unfold Setup.valid; rw [hq.eq (S.size _ _ _)]; exact hq
  · rw [hq.eq (S.size _ _ _)]
    exact (viaAt S ha hv hu' hr hr' hp hq hc').mp htest
  · rw [List.length_append, hh]; exact Nat.add_le_add_left hc _
  · rw [List.length_append, hh, add_assoc]; exact Nat.add_le_add_left hl _
  · change F.v _ = F.v _
    rw [List.append_assoc, E.app, E.app F (i :: a) (c ++ x), E.app, he]

/-- Quadratic upper bound on `Nat.card (Slice (S.ok b e L t) H)` from `card_sols_at_t`. -/
lemma slice_upper_sq {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ H ≥ N,
      (Nat.card (Slice (S.ok b e L t) H) : ℝ) ≤ c * (Real.log H) ^ 2 := by
  let C3 := S.X.C3
  refine ⟨1 + 3 * ((C3 + 2 : ℝ) + 1 / Real.log 2) ^ 2, by positivity, 3, fun H hH => ?_⟩
  have hcard := card_sols_at_t S.good S.X (S.size b e t) e H (by omega)
  have hinj : Nat.card (Slice (S.ok b e L t) H) ≤
      Nat.card {p : Fin 3 → ℤ // (∀ j, (p j).natAbs ≤ H) ∧
        evP (pdOf S.X).P (S.T b e t) e (p 0) (p 1) (p 2) = 0} := by
    have : Finite {p : Fin 3 → ℤ // (∀ j, (p j).natAbs ≤ H) ∧
        evP (pdOf S.X).P (S.T b e t) e (p 0) (p 1) (p 2) = 0} := hcard.1
    exact Nat.card_le_card_of_injective
      (fun p => ⟨p.1, p.2.2, p.2.1.1⟩)
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
  have hle : (Nat.card (Slice (S.ok b e L t) H) : ℝ) ≤
      1 + 3 * ((C3 : ℝ) + (Nat.log 2 H : ℝ) + 1) ^ 2 := by
    have h1 := hinj.trans hcard.2
    exact_mod_cast h1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogH_ge1 : 1 ≤ Real.log H := by
    have h3 : (3 : ℝ) ≤ H := by exact_mod_cast hH
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
      _ ≤ Real.log H := Real.log_le_log (by norm_num) h3
  have hnatlog : (Nat.log 2 H : ℝ) ≤ Real.log H / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ Nat.log 2 H ≤ (H : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : H ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlog
  have hlin : (C3 : ℝ) + (Nat.log 2 H : ℝ) + 1 ≤ ((C3 + 2 : ℝ) + 1 / Real.log 2) * Real.log H := by
    have h1 : (C3 : ℝ) + 1 ≤ (C3 + 2 : ℝ) * Real.log H := by nlinarith
    have h2 : (Nat.log 2 H : ℝ) ≤ (1 / Real.log 2) * Real.log H := by
      simpa [div_eq_mul_inv, mul_comm] using hnatlog
    linarith
  have hsq : ((C3 : ℝ) + (Nat.log 2 H : ℝ) + 1) ^ 2 ≤
      (((C3 + 2 : ℝ) + 1 / Real.log 2) * Real.log H) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  have h1sq : (1 : ℝ) ≤ (Real.log H) ^ 2 := by nlinarith
  nlinarith

/-- Quadratic lower + upper bounds whenever `passAt S b e t L w` holds for some `w`. -/
lemma branch_bounds {W : ℕ → Prop} (S : SFB.Setup W) {b e : ℕ} {t : ℤ} {L : Tests} {w : Word}
    (hw : passAt S b e t L w) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∃ N : ℕ, ∀ H ≥ N,
      a * (Real.log H) ^ 2 ≤ (Nat.card (Slice (S.ok b e L t) H) : ℝ) ∧
      (Nat.card (Slice (S.ok b e L t) H) : ℝ) ≤ c * (Real.log H) ^ 2 := by
  obtain ⟨c, hc, N1, hup⟩ := slice_upper_sq S b e t L
  set T := S.T b e t
  set F := env S.D T
  set k := hAt S b e t L + span (BAt S b e t L) (MAt S b e t L)
  have hF := S.env_good b e t
  obtain ⟨b0, hb0, he⟩ := exp_big F hF
  obtain ⟨C, hC, hread⟩ := read_bound (b0 ^ 2) S.X T e k
  have hstep : ∀ n : ℕ, 2 ≤ n → (pairs n).card ≤ Nat.card (Cuts k) * Nat.card (Slice (S.ok b e L t) (C ^ n)) := by
    intro n hn
    choose w' hw' h1 h2 hl using fun j : ↥(pairs n) => pair_word j
    have hrest : ∀ j : ↥(pairs n), ∃ c0 : Cuts k, ∃ q : Pt,
        S.ok b e L t q ∧ link S.X T e (c0.val ++ w' j) q := by
      intro j
      obtain ⟨y, c0, ⟨-, -, hy, hq⟩, hc0, -, hveq⟩ := restoreAt S hw (w' j)
      refine ⟨⟨c0, hc0⟩, _, ⟨link.ev hy, hq⟩, ?_⟩
      change link S.X T e (c0 ++ w' j) _
      unfold link; rw [← hveq]; exact hy
    choose c0 q hq hlink using hrest
    have hu (j : ↥(pairs n)) (i : I) : (q j i).natAbs ≤ C ^ n := by
      have hev (l : I) : (F.v (w' j) l).natAbs ≤ (b0 ^ 2) ^ n := by
        rw [← pow_mul]; exact (he _ (hw' j) _).trans (Nat.pow_le_pow_right hb0 (hl j l))
      have hm := hread n (by omega) _ hev (c0 j) i
      rw [← (hlink j).eq (S.size b e t)]
      change (fromOrbit S.X T e (F.v ((c0 j).val ++ w' j)) i).natAbs ≤ _
      rw [E.app]; exact hm
    let f : ↥(pairs n) → Cuts k × Slice (S.ok b e L t) (C ^ n) := fun j => (c0 j, ⟨q j, hq j, hu j⟩)
    have hi : Function.Injective f := by
      intro i j heq
      have hc' : c0 i = c0 j := congrArg Prod.fst heq
      have hp' : q i = q j := congrArg (fun x => x.2.val) heq
      have hli := hlink i
      rw [hc', hp'] at hli
      have hs : F.v ((c0 j).val ++ w' i) = F.v ((c0 j).val ++ w' j) := hli.det (hlink j)
      rw [E.app, E.app] at hs
      have hw'' := hF.inj (hw' i) (hw' j) (F.inj _ hs)
      exact Subtype.ext (Prod.ext (by rw [← h1, ← h1, hw'']) (by rw [← h2, ← h2, hw'']))
    have hi' := Nat.card_le_card_of_injective f hi
    rwa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe] at hi'
  have hKpos : 0 < Nat.card (Cuts k) := by
    have : Nonempty (Cuts k) := ⟨⟨[], by simp⟩⟩
    exact Nat.card_pos
  have hlogC : 0 < Real.log C := Real.log_pos (by exact_mod_cast (by omega : 1 < C))
  set a : ℝ := 1 / (16 * (Nat.card (Cuts k) : ℝ) * (Real.log C) ^ 2)
  have ha : 0 < a := by positivity
  refine ⟨a, c, ha, hc, max N1 (C ^ 2), fun H hH => ⟨?_, hup H ((le_max_left _ _).trans hH)⟩⟩
  have hHC2 : C ^ 2 ≤ H := (le_max_right _ _).trans hH
  have hC2pos : 0 < C ^ 2 := pow_pos (by omega) 2
  set n := Nat.log C H
  have hn2 : 2 ≤ n := Nat.le_log_of_pow_le (by omega : 1 < C) hHC2
  have hCn : C ^ n ≤ H := Nat.pow_log_le_self C (by omega)
  have hmono : Nat.card (Slice (S.ok b e L t) (C ^ n)) ≤ Nat.card (Slice (S.ok b e L t) H) :=
    Nat.card_le_card_of_injective
      (fun p => ⟨p.1, p.2.1, fun i => (p.2.2 i).trans hCn⟩)
      (fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))
  have h1 : (n : ℝ) ^ 2 / 4 ≤ (Nat.card (Cuts k) : ℝ) * (Nat.card (Slice (S.ok b e L t) H) : ℝ) := by
    have hpair := many n hn2
    have hst : ((pairs n).card : ℝ) ≤ (Nat.card (Cuts k) : ℝ) * (Nat.card (Slice (S.ok b e L t) (C ^ n)) : ℝ) := by
      exact_mod_cast hstep n hn2
    have hmo : (Nat.card (Slice (S.ok b e L t) (C ^ n)) : ℝ) ≤ (Nat.card (Slice (S.ok b e L t) H) : ℝ) := by
      exact_mod_cast hmono
    have hKn : (0 : ℝ) ≤ (Nat.card (Cuts k) : ℝ) := by positivity
    nlinarith
  have hlogH : Real.log H ≤ ((n : ℝ) + 1) * Real.log C := by
    have hlt : (H : ℝ) < (C : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < C) H
    have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hlg := Real.log_lt_log hHpos hlt
    rw [Real.log_pow] at hlg
    push_cast at hlg
    linarith
  have hlog_le : Real.log H ≤ 2 * (n : ℝ) * Real.log C := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hlog_sq : (Real.log H) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * (Real.log C) ^ 2 := by
    have hH1 : 0 ≤ Real.log H := Real.log_nonneg (by
      have : 1 ≤ C ^ 2 := Nat.one_le_pow 2 C (by omega)
      exact_mod_cast (this.trans hHC2))
    nlinarith [sq_nonneg (2 * (n : ℝ) * Real.log C - Real.log H)]
  have hKposR : (0 : ℝ) < (Nat.card (Cuts k) : ℝ) := by exact_mod_cast hKpos
  unfold a
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end
end SurfaceFilterTrichotomy
