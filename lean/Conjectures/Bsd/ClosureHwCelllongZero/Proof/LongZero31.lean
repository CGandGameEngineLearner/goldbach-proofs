import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S6

noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.TailSquare.Long

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {X : ℝ}

/-- The jitter term is the clear angular term for a different *fixed* palette. -/
def enlarged (P : Palette) (X : ℝ) : Palette :=
  { P with
    c := fun a => P.c a / jitter X
    cap := P.cap / jitter X
    meas := P.meas.div_const _
    mem := fun a => ⟨div_pos (P.mem a).1 (jitter_pos X),
      div_le_div_of_nonneg_right (P.mem a).2 (jitter_pos X).le⟩ }

lemma enlarged_clip (P : Palette) (X : ℝ) (R : Tracks S θ)
    (q : PPIdx) (x y t : ℝ) (a : Two) :
    clipReward (enlarged P X) R q x y t a 1 =
      clipReward P R q x y t a (jitter X) := by
  have h (u : Style) : (enlarged P X).C u = P.C u / jitter X := by
    change P.z u.1 * (P.c u.2 / jitter X) = P.z u.1 * P.c u.2 / jitter X
    rw [mul_div_assoc]
  unfold clipReward
  apply MeasureTheory.integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [pairClip,div_one,h] <;> rfl

lemma split_cell (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) :
    P.cellScore X R χ x y i t a =
      bankPair S P X x y t a + angular P R χ x y i t a +
      jitWeight X * angular (enlarged P X) R clear x y 1 t a := by
  rw [pair_split,add_assoc]
  congr 1
  unfold remainder angular
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hp : q.1 ∈ S :=
    (show q.1 ∈ S ∧ |y-x-shift q| ≤ 1 from (Set.Finite.mem_toFinset _).mp hq).1
  rw [reward_exact R P χ q X x y i t a hp,enlarged_clip]
  have hz : hue clear q = 1 := by simp [hue,clear]
  rw [hz]
  ring

/-- A fixed palette has a polynomial bound on canonical rails at every large distance. -/
lemma canonical_plain (hS : Sᶜ.Finite) (h : OriginBound θ χ) (P : Palette) :
    ∀ᶠ D : ℝ in atTop, plain P D (echoTracks S θ) χ := by
  obtain ⟨C,hc,t⟩ := h
  obtain ⟨M,hm⟩ := eventually_atTop.1 (drop_finite hS)
  filter_upwards [t, cutoff_large.eventually (eventually_ge_atTop M),
    rows_plain (S:=S) (θ:=θ) hc, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop P.cap,eventually_ge_atTop (P.n : ℝ)] with D w m rows hD cap hn
  apply rows P (echoTracks S θ) χ
  have hc' : P.cap ≤ 4*D^4 := by
    linarith [le_self_pow₀ hD (by decide : 4 ≠ 0)]
  have hn' : (P.n:ℝ) ≤ exp (2*D) := by linarith [Real.add_one_le_exp (2*D)]
  intro u hu t a
  obtain ⟨b,k,r⟩ := w P hc' hn'
  refine ⟨b,k,?_⟩
  intro v hv c cut
  rw [abs_sub_comm] at cut
  have p := hm _ (m.trans cut.le)
  have l := r (v-u) ⟨by linarith [hv.1,hu.2],by linarith [hu.1,hv.2]⟩ cut
  rw [show bucket D u v = bucket D 0 (v-u) by unfold bucket; ring_nf]
  unfold clean
  split
  next a' =>
    rw [abs_of_pos (sub_pos.mpr a')] at l p
    rw [center_base χ P D _ _ t _ p]
    exact l _
  next a' =>
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt a'))] at l p
    rw [center_base χ P D _ _ t _ p]
    exact l _

lemma angular_le (P : Palette) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) (hi : |i| = 1) :
    angular P R χ x y i t a ≤ baseScore P X R χ x y t a + cost0 := by
  have hh : angular P R χ x y i t a - i * Short.first P R χ (t+x) (t+y) a ≤ cost0 :=
    (abs_le.mp (Short.square P R χ x y i t a hi)).2
  have hf := le_abs_self (i * Short.first P R χ (t+x) (t+y) a)
  rw [abs_mul,hi,one_mul] at hf
  unfold baseScore
  linarith only [hh,hf,mul_nonneg (show 0 ≤ X^8 by positivity)
    (le_max_right (bankPair S P 1 x y t a) 0)]

lemma far_cell (hS : Sᶜ.Finite) (h : OriginBound θ χ) (z : OriginBound θ clear)
    (P : Palette) (hX : 1 ≤ X) :
    ∀ᶠ d : ℝ in atTop, ∀ x y i t : ℝ, ∀ a : Two, y-x = d → |i| = 1 →
      P.cellScore X (echoTracks S θ) χ x y i t a ≤ 22*(1+jitWeight X)*d^10 := by
  filter_upwards [canonical_plain hS h P,canonical_plain hS z (enlarged P X),
    cutoff_small,eventually_gt_atTop (100:ℝ),eventually_ge_atTop X,
    eventually_ge_atTop cost0] with d u v cut hd hx e x y i t a eq hi
  subst d
  have x0 : 0 ≤ X := by linarith
  have c := combo (X:=X) P (echoTracks S θ) χ x y i t a hi
  have r := angular_le (X:=X) (enlarged P X) (echoTracks S θ) clear x y 1 t a (by norm_num)
  have a₁ := c.trans (add_le_add (at_distance P _ χ u hd cut t a x0 hx) le_rfl)
  have a₂ := r.trans (add_le_add (at_distance (enlarged P X) _ clear v hd cut t a x0 hx) le_rfl)
  have ec : cost0 ≤ (y-x)^10 := e.trans (le_self_pow₀ (by linarith) (by decide))
  rw [split_cell]
  linarith only [a₁,ec,mul_le_mul_of_nonneg_left a₂ (jitWeight_nonneg X),
    mul_le_mul_of_nonneg_left ec (jitWeight_nonneg X)]

/-- The threshold may depend on the entire span. No pointwise jitter estimate at distance U is needed. -/
lemma far_echo (hS : Sᶜ.Finite) (h : OriginBound θ χ) (z : OriginBound θ clear)
    (P : Palette) (hX : 1 ≤ X) (U : ℝ) :
    ∃ G : ℝ, ∀ g ≥ G, ∀ x y i t : ℝ, ∀ a : Two, |y-x| ≤ U → |i| = 1 →
      P.echoScore X (echoTracks S θ) χ 1 g x y i t a ≤
      P.cellScore X (echoTracks S θ) χ x y i t a + X⁻¹/8 := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (far_cell hS h z P hX)
  have hx : 0 < X := by linarith
  let δ := X⁻¹/16 * exp (-(U/2))
  obtain ⟨A,hA⟩ := pow_absorb (22*(1+jitWeight X)) 10
    (show 0 < δ by unfold δ; positivity)
  refine ⟨max D A + U,?_⟩
  intro g hg
  have small (x y i t : ℝ) (a : Two) (e : |y-x| ≤ U) (hi : |i| = 1) :
      exp (-g/2) * P.cellScore X (echoTracks S θ) χ (x-g) y i t a ≤ X⁻¹/16 := by
    have big : max D A ≤ y-(x-g) := by linarith [(abs_le.mp e).1]
    obtain ⟨u,v⟩ := max_le_iff.mp big
    refine (mul_le_mul_of_nonneg_left ((hD _ u _ _ i t a rfl hi).trans (hA _ v))
      (exp_pos (-g/2)).le).trans ?_
    unfold δ
    rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith [(abs_le.mp e).2]))
  intro x y i t a e hi
  unfold Palette.echoScore
  rw [one_mul,mul_add]
  exact add_le_add le_rfl ((add_le_add (small x y i t a e hi)
    (small y x i t a.swap (by rwa [abs_sub_comm]) hi)).trans_eq (by ring))

def center (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) :=
  if x < y then P.cellScore X R χ x y i t a else P.cellScore X R χ y x i t a.swap

def CenterBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (X U : ℝ)
    (P : Palette) : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ s, x i ∈ Set.Icc 0 U) → Separated s x → (∀ i, 0 < m i) →
      ∀ (t : ℝ) (a : Fin n → Style),
        off s m (fun i j =>
          center P X (echoTracks S θ) χ (x i) (x j) (mark true (σ i) (σ j)) t (a i,a j)
            - X⁻¹/8) ≤ X^10 * ∑ i ∈ s, m i ^ 2

lemma deliver (hS : Sᶜ.Finite) (h : OriginBound θ χ) (z : OriginBound θ clear)
    (P : Palette) (hX : 1 ≤ X) (U : ℝ) (b : CenterBound S θ χ X U P) :
    CellBound S θ χ true P X U (X^10) 0 1 := by
  obtain ⟨G,w⟩ := far_echo hS h z P hX U
  refine ⟨G,1,one_pos,?_⟩
  intro p _ hp k hk _
  let g := 2 * (k:ℝ) * logp p
  have hg : G ≤ g := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact hp.le.trans (le_mul_of_one_le_left (logp_pos _).le (by linarith))
  refine ⟨echoTracks S θ,?_⟩
  intro n s x m σ hx hs hm t a
  refine le_trans ?_ (b n s x m σ hx hs hm t a)
  unfold off
  apply sum_le_sum
  intro q hq
  obtain ⟨l,r,_⟩ := mem_offDiag.mp hq
  apply mul_le_mul_of_nonneg_left _ (mul_pos (hm _) (hm _)).le
  have e : |x q.2-x q.1| ≤ U := abs_le.mpr
    ⟨by linarith [(hx _ l).2,(hx _ r).1],by linarith [(hx _ r).2,(hx _ l).1]⟩
  let i := mark true (σ q.1) (σ q.2)
  have hi : |i| = 1 := by unfold i mark; split <;> norm_num
  by_cases lt : x q.1 < x q.2 <;> simp only [Palette.sortedScore,center,lt,↓reduceIte]
  · have aux := w g hg (x q.1) (x q.2) i t (a q.1,a q.2) e hi
    dsimp only [g,i] at aux
    linarith only [aux]
  · have aux := w g hg (x q.2) (x q.1) i t (a q.1,a q.2).swap (by rwa [abs_sub_comm]) hi
    dsimp only [g,i] at aux
    linarith only [aux]

lemma zero_second {P : Palette} {U : ℝ} (hX : 1 ≤ X)
    (b : CellBound S θ χ true P X U (X^10) 0 1) :
    CellBound S θ χ false P X U (X^11) 0 1 := by
  obtain ⟨T,δ,hδ,w⟩ := b
  refine ⟨T,δ,hδ,?_⟩
  intro p hp ht k hk he
  obtain ⟨R,r⟩ := w p hp ht k hk he
  refine ⟨R,?_⟩
  intro n s x m σ hx hs hm t a
  have q := r n s x m (fun _ => false) hx hs hm t a
  simp [mark] at q ⊢
  exact q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (by decide))
    (sum_nonneg fun _ _ => sq_nonneg _))

def Central (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) :=
  ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → (∀ a, 2*X^4 ≤ P.c a) →
    P.n = 1 → CenterBound S θ χ X (X^14) P

theorem zero_of_central (hS : Sᶜ.Finite) (h : OriginBound θ χ) (z : OriginBound θ clear)
    (b : Central S θ χ) : CellLong S θ χ 0 := by
  intro c hc
  refine ⟨0,by simpa using hc.le,11,le_rfl,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),b] with X hX q P cap lo hn
  have r := deliver hS h z P hX (X^14) (q P cap lo hn)
  exact ⟨r,zero_second hX r⟩
open ShortPhase.PrimePair FlipHarm AnalyticNumberTheory.RiemannZeta

theorem origin_from_lift (e : Env) : OriginBound e.θ e.flip := by
  have rh := GaussianFoundations.Main.riemann
  have hr : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2 :=
    riemannHypothesisProp_iff_mathlib.mpr rh
  have hXi : ∀ {s : ℂ}, xiValue s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 :=
    fun {_} => xi_eq_zero_iff
  have half : riemannZeta (1/2 : ℂ) ≠ 0 := by
    intro hz
    have hv := xi_ne_zero_ofReal (1/2)
    push_cast at hv
    exact hv (hXi.mpr ⟨hz, by norm_num, by norm_num⟩)
  obtain ⟨C,hC,H⟩ := Conjectures.Bsd.ClosureHwGroupedEndpointKernelEcho half
    (fun s hs => hr s hs.1 hs.2.1 hs.2.2)
  have w := OddSite28.EC.windows29 GaussianFoundations.Fourth.elliptic_curves e
    (OddSite28.EC.raw_of_lift e)
  have h := remote_of_sparse (Walsh.Fine.low_good
    (Walsh.Fine.of_orders (Walsh.Fine.windows_orders w)))
  exact origin_shell (join_bound hC.le H h)

theorem cellLong_zero (e : Env) (hS : Sᶜ.Finite)
    (b : Central S e.θ e.flip) : CellLong S e.θ e.flip 0 := by
  have z := origin_from_lift (squareTwist e)
  rw [squareTwist_color] at z
  exact zero_of_central hS (origin_from_lift e) z b

end ShortPhase.TailSquare.Long
end
