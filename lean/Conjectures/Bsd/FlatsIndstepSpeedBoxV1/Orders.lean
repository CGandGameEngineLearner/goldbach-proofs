import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Market
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Dyadic

/- Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Orders.lean, Apache-2.0.
   Bounds are explicit. Capped quotients use parallel comparisons and a population count. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

variable {c : Scale} (f : Focus c)

/-- Supply capacity; must not depend on arithmetic accuracies. -/
def spool := f.w * c.r0 ^ shield 1000

/-- Exponent and meter-log bounds in each phase. -/
def book₁ := f.w * c.r ^ shield 1000
def book₂ := f.w * c.S ^ shield 1000

namespace Data
variable (g : Data c) (f : Focus c)

/-- Geometry endpoint of a catalyst wire. -/
def rail (j : g.Rung) (a : Dir c.k) (t : Bool) : g.Vertex :=
  (g.level j a.1, bif t then g.F.minus a.2 else g.F.plus a.2)

def cap₁ := f.v * g.h

/-- At the first rung only: payload + catalysts. -/
abbrev order₁ : Request g.Vertex (Demand₁ c.k) where
  edge := Sum.elim
    (fun _ t => (g.level g.first t, g.F.center))
    (g.rail g.first)
  width := Sum.elim (fun _ => f.v) (fun _ => g.cap₁ f)
  mark := c.k * f.v

/-- Unit for bridge-color rounding. -/
def lot := f.w / g.P ^ shield 100

def stock (C : g.Color) (a : Dir c.k) := (C a).val * g.lot f

def cap₂ := f.v * g.F.h

/-- Chain: diagonal probes + catalysts. -/
abbrev order₂ (C : g.Color) : Request g.Vertex g.Demand₂ where
  edge := Sum.elim (fun p => g.diag p.2 p.1) (fun p => g.rail p.1 p.2)
  width := Sum.elim (fun p => g.stock f C p.1) (fun _ => g.cap₂ f)
  mark := 0

lemma capacity :
    g.layout.capacity f = f.b * (2 * g.cap₁ f + g.F.m * (2 * g.cap₂ f)) := by
  simp [layout, Layout.capacity, Focus.hop, cap₁, cap₂, f.v_eq]
  ring

lemma P_pos : 0 < g.P := lt_of_lt_of_le (by decide) g.P_min

lemma r0_r (c : Scale) : c.r0 ≤ c.r := by
  rw [c.r0_eq, c.r_eq]
  apply Scale.expLe
  obtain ⟨_, _, _, hr, _⟩ := c.levels
  omega

lemma r_S (c : Scale) : c.r ≤ c.S := by
  rw [c.r_eq, c.S_eq]
  apply Scale.expLe
  have := c.levels.ds
  omega

lemma r0_S (c : Scale) : c.r0 ≤ c.S := (r0_r c).trans (r_S c)

lemma v_small : f.v ≤ f.w * g.P ^ 2 := by
  rw [f.v_eq, pow_two, mul_comm f.w, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans (by decide) g.P_min) g.P_radix)

lemma width₁ (i) : (g.order₁ f).width i ≤ f.w * g.P ^ shield 500 := by
  rw [shield_eq]
  cases i with
  | inl => exact (g.v_small f).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g.P_pos (by decide)))
  | inr =>
    change f.v * g.h ≤ _
    refine (Nat.mul_le_mul (g.v_small f) g.P_h).trans ?_
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g.P_pos (by decide))

lemma width₂ (C) (i) : (g.order₂ f C).width i ≤ f.w * g.P ^ shield 500 := by
  rw [shield_eq]
  cases i with
  | inl a =>
    change (C a.1).val * g.lot f ≤ _
    rw [mul_comm]
    apply Nat.mul_le_mul (Nat.div_le_self ..)
    refine (Nat.le_of_lt_succ (C a.1).isLt).trans ?_
    exact Nat.pow_le_pow_right g.P_pos (by rw [shield_eq]; decide)
  | inr =>
    change f.v * g.F.h ≤ _
    refine (Nat.mul_le_mul (g.v_small f) (g.h_le.trans g.P_h)).trans ?_
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g.P_pos (by decide))

private lemma mass_bound {D : Type} [Fintype D] (r : Request g.Vertex D)
    (h : ∀ i, r.width i ≤ f.w * g.P ^ shield 500)
    (hd : Fintype.card D ≤ g.P ^ 3)
    (hm : r.mark ≤ f.w * g.P ^ 3) :
    r.mass ≤ f.w * g.P ^ shield 700 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, shield_eq] at hs
  have hs' : ∑ i, r.width i ≤ f.w * g.P ^ 503 := by
    refine hs.trans ((Nat.mul_le_mul_right _ hd).trans ?_)
    rw [mul_left_comm, ← pow_add]
  have hm' := hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g.P_pos (by decide : 3 ≤ 503)))
  unfold Request.mass
  refine (Nat.add_le_add hs' hm').trans ?_
  rw [← mul_two]
  refine (Nat.mul_le_mul_left _ (show 2 ≤ g.P from le_trans (by decide) g.P_min)).trans ?_
  rw [mul_assoc, ← pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g.P_pos (by rw [shield_eq]; decide))

lemma mass₁ : (g.order₁ f).mass ≤ f.w * g.P ^ shield 700 := by
  apply g.mass_bound f _ (g.width₁ f)
  · simp only [Demand₁, Dir, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
    have := g.P_min
    have := g.P_k
    refine le_trans (b := 3 * g.P) (by omega) ?_
    refine (Nat.mul_le_mul_right _ (show 3 ≤ g.P from by omega)).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right g.P_pos (by decide)
  · change c.k * f.v ≤ _
    refine (Nat.mul_le_mul g.P_k (g.v_small f)).trans ?_
    rw [mul_left_comm, ← pow_succ']

lemma mass₂ (C) : (g.order₂ f C).mass ≤ f.w * g.P ^ shield 700 := by
  apply g.mass_bound f _ (g.width₂ f C) _ (Nat.zero_le _)
  simp only [Base.Demand₂, Base.Rung, Dir, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  calc
    _ = 4 * (c.k * g.F.m) := by ring
    _ ≤ g.P * (g.P * g.P) :=
      Nat.mul_le_mul (le_trans (by decide) g.P_min) (Nat.mul_le_mul g.P_k g.P_m)
    _ = g.P ^ 3 := by ring

lemma stamp_bound {m a b : ℕ} (hm : m ≤ f.w * g.P ^ shield 700)
    (ha : a ≤ b) (hb : c.r0 ≤ b) : a * m ≤ f.w * b ^ shield 1000 := by
  have hp := g.P_upper.trans hb
  refine (Nat.mul_le_mul ha (hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))).trans ?_
  rw [mul_left_comm, ← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (g.P_pos.trans_le hp)
    (by rw [shield_eq, shield_eq]; decide))

def stamp₁ : Form g.Vertex g.Edge (g.order₁ f).width (spool f) (book₁ f) :=
  (g.off₁ (g.order₁ f) (spool f) (book₁ f) (g.stamp_bound f (g.mass₁ f) g.N_small le_rfl)
    (g.stamp_bound f (g.mass₁ f) g.B₁_small (r0_r c))).choose

lemma sound₁ : Sound g.market (g.order₁ f) g.N (L1 c) (H1 c) g.B₁ (g.stamp₁ f) :=
  Exists.choose_spec _

def stamp₂ (C) : Form g.Vertex g.Edge (g.order₂ f C).width (spool f) (book₂ f) :=
  (g.off₂ (g.order₂ f C) (spool f) (book₂ f) (g.stamp_bound f (g.mass₂ f C) g.N_small le_rfl)
    (g.stamp_bound f (g.mass₂ f C) g.B₂_small (r0_S c))).choose

lemma sound₂ (C) : Sound g.market (g.order₂ f C) g.N (L2 c) (H2 c) g.B₂ (g.stamp₂ f C) :=
  Exists.choose_spec _

abbrev K₁ := Key g.Edge (spool f) (book₁ f)
abbrev K₂ := Key g.Edge (spool f) (book₂ f)

lemma marked_eq {w b : ℕ} (K : Key g.Edge w b) :
    marked g.market K = ∑ a, (K.width (g.bridge a)).val := by
  change (∑ e : g.Edge, if g.cost e = 0 then (K.width e).val else 0) = _
  rw [Fintype.sum_sum_type]
  simp [fun a => (g.cost_pos a).ne', show ∀ a, g.cost (.inr a) = 0 from fun _ => rfl]

def beam (K : g.K₁ f) (a : Dir c.k) : ℕ :=
  (K.width (g.bridge a)).val

lemma beams (K : g.K₁ f) (v : (g.stamp₁ f).valid K) :
    ∑ a, g.beam f K a ≤ c.k * f.v := by
  have h := (g.sound₁ f).mark K v
  rw [g.marked_eq K] at h
  exact h

lemma no_bridge (C : g.Color) (K : g.K₂ f) (v : (g.stamp₂ f C).valid K)
    (a : Dir c.k) : (K.width (g.bridge a)).val = 0 := by
  have h := (g.sound₂ f C).mark K v
  rw [g.marked_eq K] at h
  simpa [order₂] using (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)).trans h

/-- Round each bridge width (per rung share) up; colors have fixed size. -/
def color (K : g.K₁ f) : g.Color :=
  fun a => ⟨min g.tints (g.beam f K a / (g.F.m * g.lot f) + 1), by omega⟩

lemma lot_pos : 0 < g.lot f := by
  apply Nat.div_pos _ (pow_pos g.P_pos _)
  have hs : c.S ≤ c.s := by rw [c.s_eq]; exact Nat.lt_two_pow_self.le
  have hd : f.d ≤ f.w := by
    rw [f.w_eq]
    exact Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)
  exact g.P_small.trans ((r0_S c).trans (hs.trans (f.d_low.trans hd)))

lemma stock_top : c.k * f.v ≤ g.tints * g.lot f := by
  have hw : f.w ≤ g.P ^ shield 100 * (2 * g.lot f) := by
    have hb : f.w < g.lot f * g.P ^ shield 100 + g.P ^ shield 100 :=
      Nat.lt_div_mul_add (pow_pos g.P_pos _)
    rw [mul_comm, mul_assoc, two_mul]
    have hm := Nat.le_mul_of_pos_left (g.P ^ shield 100) (g.lot_pos f)
    omega
  calc
    _ ≤ g.P * (f.w * g.P ^ 2) := Nat.mul_le_mul g.P_k (g.v_small f)
    _ ≤ g.P * ((g.P ^ shield 100 * (2 * g.lot f)) * g.P ^ 2) := by gcongr
    _ = (2 * g.P ^ 103) * g.lot f := by rw [shield_eq]; ring
    _ ≤ g.P * g.P ^ 103 * g.lot f := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (by decide) g.P_min))
    _ ≤ _ := by
      rw [← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right g.P_pos (by rw [shield_eq]; decide))

lemma stocked (K : g.K₁ f) (v : (g.stamp₁ f).valid K) (a : Dir c.k) :
    g.beam f K a ≤ g.F.m * g.stock f (g.color f K) a := by
  have h : g.beam f K a ≤ c.k * f.v :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans (g.beams f K v)
  unfold stock
  simp only [color]
  rw [mul_left_comm]
  rcases min_choice g.tints (g.beam f K a / (g.F.m * g.lot f) + 1) with hmin | hmin
  · rw [hmin]
    exact (h.trans (g.stock_top f)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ g.F.m_pos))
  · rw [hmin, add_mul, one_mul]
    exact (Nat.lt_div_mul_add (Nat.mul_pos g.F.m_pos (g.lot_pos f))).le

def excess := 2 * (g.F.m * g.lot f)

def Safe (C : g.Color) : Prop :=
  ∑ a, g.F.m * g.stock f C a ≤ c.k * (f.v + g.excess f)

lemma safe (K : g.K₁ f) (v : (g.stamp₁ f).valid K) : g.Safe f (g.color f K) := by
  calc
    _ ≤ ∑ a, (g.beam f K a + g.F.m * g.lot f) := by
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [stock, color]
      rw [mul_left_comm]
      apply (Nat.mul_le_mul_right _ (min_le_right ..)).trans
      rw [add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply (Nat.add_le_add_right (g.beams f K v) _).trans
      apply le_of_eq
      simp [Dir, excess]; ring

open RadixWire

private lemma capped_div (T m w : ℕ) (hm : 0 < m) :
    Gates (fun x : Fin (w + 1) =>
      (⟨min T (x.val / m + 1), by omega⟩ : Fin (T + 1)))
      (T * (8 * Nat.clog 2 (w + 1) + 1) + 4096 * T * (1 + Nat.clog 2 T)) := by
  let pred := fun (x : Fin (w + 1)) (j : Fin T) => j.val * m ≤ x.val
  have ht : Gates pred (Nat.card (Fin T) * (8 * Nat.clog 2 (w + 1) + 1)) := by
    apply Cost.piConst
    intro j
    by_cases h : j.val * m ≤ w
    · let lo : Fin (w + 1) := ⟨j.val * m, Nat.lt_succ_of_le h⟩
      have r := ((Cost.const _ lo).pair (Cost.own (Fin (w + 1)))).map
        (RadixWire.Gates.fin_le (w + 1))
      simp only [zero_add] at r
      exact r
    · refine ((Cost.const _ False).le (Nat.zero_le _)).congr ?_
      intro x
      unfold pred
      exact propext ⟨False.elim, fun le => h (le.trans (Nat.le_of_lt_succ x.isLt))⟩
  have eq (x : Fin (w + 1)) : pop (pred x) = min T (x.val / m + 1) := by
    let e : {j : Fin T // pred x j} ≃ Fin (min T (x.val / m + 1)) := {
      toFun := fun j => ⟨j.val.val, lt_min j.val.isLt
        (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr j.property))⟩
      invFun := fun j => ⟨⟨j.val,(lt_min_iff.mp j.isLt).1⟩,
        (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ (lt_min_iff.mp j.isLt).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_fin _)
  have v := ht.map (pop_gates (I := Fin T))
  rw [Nat.card_fin] at v
  exact RadixWire.Cost.fin (fun _ => by omega)
    (v.congr (fun x => eq x))

lemma tints_le : g.tints ≤ c.S ^ 2 := by
  have h := g.P_small.trans (r0_S c)
  unfold Base.tints
  rw [shield_eq] at *
  rw [show (200:ℕ) = 100 * 2 by decide, pow_mul]
  exact Nat.pow_le_pow_left h _

lemma spool_log : Nat.clog 2 (spool f + 1) ≤ c.S ^ 2 := by
  have hd := f.d_top
  rw [f.binary, c.h_pow] at hd
  have hd' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  apply Nat.clog_le_of_le_pow
  rw [spool, f.w_eq, f.binary, c.s_eq, c.r0_eq, shield_eq, shield_eq, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add]
  apply Nat.succ_le_of_lt
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have hj := c.levels.j
  rw [c.dJ_eq] at hj
  obtain ⟨ak, am, a0, ar, ad, aS, ap, _⟩ := c.levels
  omega

lemma color_gates :
    Gates (g.color f) (c.S ^ shield 10000) := by
  let cost := g.tints * (8 * Nat.clog 2 (spool f + 1) + 1) +
    4096 * g.tints * (1 + Nat.clog 2 g.tints)
  have hc : Gates (g.color f) (Nat.card (Dir c.k) * cost) := by
    apply Cost.piConst
    intro a
    have hw : Cost (.own (g.K₁ f)) (fun K => K.width) 0 :=
      (show Cost (.own (g.K₁ f)) (keyEquiv g.Edge (spool f) (book₁ f)) 0 from Cost.own _).fst
    have r := (hw.eval (g.bridge a)).map
      (capped_div g.tints _ _ (Nat.mul_pos g.F.m_pos (g.lot_pos f)))
    rw [zero_add] at r
    exact r
  refine hc.le ?_
  have hh : 4096 ≤ c.S := by
    obtain ⟨ak, am, a0, ar, ad, aS, _⟩ := c.levels
    omega
  have kS := g.P_k.trans (g.P_upper.trans (r0_S c))
  have hl : Nat.clog 2 g.tints ≤ c.S ^ 2 :=
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans g.tints_le
  have hx : Nat.card (Dir c.k) ≤ 2 * c.S := by
    simp [Dir, kS]
  calc
    _ ≤ 2 * c.S * (c.S ^ 2 * (8 * (c.S ^ 2) + 1) +
          4096 * (c.S ^ 2) * (1 + c.S ^ 2)) := by
      unfold cost
      have := spool_log f
      have := g.tints_le
      gcongr
    _ ≤ 20000 * c.S ^ 5 := by
      have hc3 := Nat.pow_le_pow_right (by omega : 0 < c.S) (by decide : 3 ≤ 5)
      nlinarith only [hc3, Nat.zero_le (c.S ^ 5)]
    _ ≤ c.S ^ 2 * c.S ^ 5 := by
      exact Nat.mul_le_mul_right _ (le_trans (by decide : 20000 ≤ (4096:ℕ)^2)
        (Nat.pow_le_pow_left hh _))
    _ ≤ _ := by
      rw [← pow_add, shield_eq]
      exact Nat.pow_le_pow_right (by omega) (by decide)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
