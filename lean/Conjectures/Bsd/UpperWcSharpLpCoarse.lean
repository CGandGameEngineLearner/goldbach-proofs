import Mathlib
import Conjectures.Bsd.ClosureUpperWaveCV1

noncomputable section

namespace Conjectures.Bsd.UpperWaveCV1.SharpLP

open Real Filter

section

open Real Filter
variable {R : Region} {C M p X K x d g : ℝ}

lemma Reach.mono {x' d' : ℝ} (r : Reach R x d) (hx : x ≤ x') (hd : d ≤ d') :
    Reach R x' d' := by
  refine Frequently.mono r ?_
  rintro w ⟨u, hu, h, hh, hx0, hd0⟩
  exact ⟨u, hu, h, hh, hx0.trans hx, hd0.trans hd⟩

lemma Reach.lower (r : Reach R x d) (seed : Seed R X K) : -1 ≤ d := by
  obtain ⟨w, ⟨u, hu, h, hh, -, hd⟩, L, hL⟩ := (Frequently.and_eventually r seed).exists
  obtain ⟨_, high⟩ := hL.high
  exact ((high u hu).1 h hh).2.trans hd

lemma Reach.hard {c : ℝ → ℝ} (r : Reach R x d) (law : Hard R M C c)
    (hC : 1 ≤ C) (hg : C ≤ g) (hd : 0 ≤ d) :
    Reach R (x + C*g^4*(d + exp (-g) + M⁻¹) + c g) (exp (-g)) := by
  apply frequently_atTop.2
  intro W
  obtain ⟨w, hw, ⟨u, hu, h, hh, hx, hd0⟩, step⟩ :=
    frequently_atTop.1 (Frequently.and_eventually r (law g hg)) W
  obtain ⟨w', hw', h', hh', hd', hx'⟩ := step u hu h hh
  refine ⟨w', hw.trans hw', u, hu, h', hh', hx'.trans ?_, hd'⟩
  gcongr
  exact max_le hd hd0

lemma Reach.soft (r : Reach R x d) (law : Soft R p C) (hC : 1 ≤ C) (hg : C ≤ g) :
    Reach R (x + exp (-g)*(2+d)) (C*g) := by
  apply frequently_atTop.2
  intro W
  obtain ⟨w, ⟨u, hu, h, hh, hx, hd⟩, step⟩ :=
    (Frequently.and_eventually r (law g hg W)).exists
  obtain ⟨w', hw', h', hh', _, _, _, _, t, _, ht, _, hd', hx', _⟩ := step u hu h hh
  refine ⟨w', hw', u, hu, h', hh', hx'.trans ?_, hd'⟩
  have : exp (-g) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  gcongr 2
  linarith only [hd,ht,this]

lemma Reach.split (z : ℝ) (r : Reach R x d) (law : Soft R p C)
    (hC : 1 ≤ C) (hg : C ≤ g) :
    Reach R (x + exp (-g)*(2+d)) (d - z + exp (-g)) ∨
    Reach R (x + C*p*g) (z + exp (-g)) := by
  refine or_iff_not_imp_right.mpr fun hn => frequently_atTop.2 fun W => ?_
  obtain ⟨W', bad⟩ := eventually_atTop.1 (not_frequently.mp hn)
  obtain ⟨w, ⟨u, hu, h, hh, hx, hd⟩, step⟩ :=
    (Frequently.and_eventually r (law g hg (max W W'))).exists
  obtain ⟨w', hw', h', hh', w'', hw'', h'', hh'', t, _, ht, hd', _, hx', hd'', hx''⟩ :=
    step u hu h hh
  rcases le_total t z with hz|hz
  · exact (bad w'' ((le_max_right ..).trans hw'')
      ⟨u, hu, h'', hh'', hx''.trans (by gcongr), hd''.trans (by gcongr)⟩).elim
  refine ⟨w', (le_max_left ..).trans hw', u, hu, h', hh', hx'.trans ?_, hd'.trans (by gcongr)⟩
  have : exp (-g) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  gcongr 2
  linarith only [hd,ht,this]

/-- Large enough for uniform exponential estimates. -/
structure Large (C y : ℝ) : Prop where
  ci : 1 ≤ C
  cy : C ≤ y
  ten : 10 ≤ y
  rate : y^20 ≤ exp y

lemma large_eventually (hC : 1 ≤ C) : ∀ᶠ y in atTop, Large C y := by
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 10,
    (tendsto_exp_div_pow_atTop 20).eventually (eventually_ge_atTop 1)] with y hy h10 hrate
  exact ⟨hC, hy, h10, (one_le_div (by positivity : 0 < y^20)).mp hrate⟩

end

section

open Real
namespace Integral

def value (s : ℝ) (p : Pair) := p.x + s*(p.d + 1)
def B (A : Set Pair) (s : ℝ) := sInf (value s '' A)

structure Okay (A : Set Pair) : Prop where
  pos : ∀ p ∈ A, 0 ≤ p.x ∧ -1 ≤ p.d
  ne : A.Nonempty

variable {A : Set Pair} {s x d : ℝ}

lemma Okay.lower (h : Okay A) (hs : 0 ≤ s) : 0 ∈ lowerBounds (value s '' A) := by
  rintro _ ⟨p,hp,rfl⟩
  exact add_nonneg (h.pos p hp).1 (mul_nonneg hs (by linarith [(h.pos p hp).2]))

lemma Okay.nonneg (h : Okay A) (hs : 0 ≤ s) : 0 ≤ B A s :=
  le_csInf (h.ne.image _) (fun _ ha => h.lower hs ha)

lemma Okay.use (h : Okay A) (hs : 0 ≤ s) {p : Pair} (hp : p ∈ A) :
    B A s ≤ value s p :=
  csInf_le ⟨0, h.lower hs⟩ ⟨p,hp,rfl⟩

lemma Okay.le (h : Okay A) (hs : 0 ≤ s)
    (hp : ∃ p ∈ A, p.x ≤ x ∧ p.d ≤ d) :
    B A s ≤ x + s*(d + 1) := by
  obtain ⟨p,hp,hpx,hpd⟩ := hp
  refine (h.use hs hp).trans ?_
  unfold value
  gcongr

lemma Okay.inf (h : Okay A) (hb : ∀ p ∈ A, x ≤ value s p) : x ≤ B A s :=
  le_csInf (h.ne.image _) (by rintro _ ⟨p,hp,rfl⟩; exact hb p hp)

lemma Okay.mono (h : Okay A) (hs : 0 ≤ s) {t : ℝ} (ht : s ≤ t) :
    B A s ≤ B A t := by
  apply h.inf
  intro p hp
  exact (h.use hs hp).trans <| by
    have hd : 0 ≤ p.d + 1 := by linarith [(h.pos p hp).2]
    unfold value
    gcongr

lemma okay_of (ha : (∀ p ∈ A, 0 ≤ p.x ∧ -1 ≤ p.d) ∧
    ∃ p ∈ A, p.x ≤ x ∧ p.d ≤ d) : Okay A := by
  obtain ⟨h,p,hp,_⟩ := ha
  exact ⟨h,p,hp⟩

variable {z K : ℝ}

/-- Error potential. -/
def w (K z s : ℝ) := 3*K*s*(log (8/(z*s)) + 4)

/-- Modified high infimum. -/
def margin (K z : ℝ) (A : Set Pair) (s : ℝ) :=
  (1-z)*(B A s - w K z s)

lemma w_step (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 < s) (hk : 1 ≤ K) :
    z*s + 3*s*(K*log (8/(z*s))) ≤ w K z (2*s) - w K z s := by
  unfold w
  rw [show 8/(z*(2*s)) = 8/(z*s)/2 by ring, log_div (by positivity : 8/(z*s) ≠ 0) (by norm_num)]
  have hzK : z ≤ 6*K := by linarith
  linear_combination s*hzK + 6*K*s*(log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))

lemma w_nonneg (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hk : 1 ≤ K) :
    0 ≤ w K z s := by
  have h := log_nonneg ((one_le_div (by positivity : 0 < z*s)).mpr (by nlinarith : z*s ≤ 8))
  unfold w
  positivity

lemma w_small (hz : 0 < z) (hz1 : z ≤ 1) (hk : 1 ≤ K) :
    w K z (z^2) ≤ 30*K*z := by
  unfold w
  rw [show 8/(z*z^2) = (2/z)^3 by ring, log_pow]
  push_cast
  have hlog : 3*log (2/z) + 4 ≤ 10/z := by
    have hind : (1:ℝ) ≤ 4/z := (one_le_div hz).mpr (by linarith)
    rw [show 10/z = 3*(2/z)+4/z by ring]
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 2/z)]
  calc
    _ ≤ 3*K*z^2*(10/z) := by gcongr
    _ = _ := by field_simp; ring

variable {T : Set Pair}

/-- Exchange inequality before taking infima. -/
lemma exchange_point {h l h' l' : Pair} {k t : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (hs : 0 < s) (hk : 0 ≤ k)
    (e : Exchange k (z*s) h l h' l' t) :
    value (2*s) h' + value ((1-z)*s) l' ≤
      value s h + value ((2-z)*s) l + (z*s + 3*s*k) := by
  unfold value
  linear_combination e.cost + s*e.copy + s*e.shiftH + (1-z)*s*e.shiftL + z*s*hk

/-- Scalarized exchange inequality on infima. -/
lemma exchange (a : Okay A) (b : Okay T)
    (hz : 0 < z) (hz1 : z < 1) (hs : 0 < s) (hs1 : s ≤ 1) (hk : 1 ≤ K)
    (e : ∀ h ∈ A, ∀ l ∈ T,
      ∃ h' ∈ A, ∃ l' ∈ T, ∃ t, Exchange (K*log (8/(z*s))) (z*s) h l h' l' t) :
    margin K z A (2*s) - margin K z A s ≤ B T ((1-z)*(2*s)) - B T ((1-z)*s) := by
  have hlog : 0 ≤ K*log (8/(z*s)) := mul_nonneg (by positivity)
    (log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith)))
  rw [le_sub_iff_add_le]
  apply b.inf
  intro l hl
  have main : B A (2*s) + B T ((1-z)*s) ≤
      B A s + value ((2-z)*s) l + (w K z (2*s) - w K z s) := by
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply a.inf
    intro h hh
    rw [sub_le_iff_le_add, sub_le_iff_le_add]
    obtain ⟨h',hh',l',hl',_,e'⟩ := e h hh l hl
    refine (add_le_add (a.use (by positivity) hh') (b.use (by positivity) hl')).trans
      ((exchange_point hz hz1 hs hlog e').trans (add_le_add le_rfl (w_step hz hz1.le hs hk)))
  have extra := b.use (by positivity : 0 ≤ (1-z)*s) hl
  unfold value at main extra ⊢
  unfold margin
  linear_combination (1-z)*main + z*extra

end Integral
end

section

open Real Finset
namespace Integral

/-- Partitions. Gaps `z*s` occurring in exchange will move by a natural
number of cells. Two ranges: the low range includes extra end cells. -/
structure Grid (z : ℝ) where
  hz : 0 < z
  small : z ≤ 1/2
  N : ℕ
  q : ℕ
  qpos : 0 < q
  ratio : z*q = 2^N

variable {z : ℝ}
namespace Grid
def scale (g : Grid z) (i : ℕ) := z^2 / 2^g.N * 2^i
def point (g : Grid z) (j : ℕ) := z * g.scale 0 * j
def total (g : Grid z) : ℕ := g.q + 2^g.N

lemma total_eq (g : Grid z) : (g.total : ℝ) = (1+z)*g.q := by
  unfold total
  push_cast
  linear_combination -g.ratio

lemma last (g : Grid z) : g.scale g.N = z^2 := div_mul_cancel₀ _ (by positivity)
lemma scale_pos (g : Grid z) (i : ℕ) : 0 < g.scale i := by
  have := g.hz
  unfold scale
  positivity
lemma lt (g : Grid z) : z < 1 := by linarith [g.small]
lemma scale_le (g : Grid z) {i : ℕ} (hi : i ≤ g.N) : g.scale i ≤ 1 := by
  calc
    _ ≤ g.scale g.N := by unfold scale; gcongr; norm_num
    _ = z^2 := g.last
    _ ≤ 1 := pow_le_one₀ g.hz.le g.lt.le

lemma mem (g : Grid z) {j : ℕ} (hj : j < g.total) : g.point j ∈ Set.Icc 0 1 := by
  have := g.hz
  have := g.scale_pos 0
  unfold point
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ z * g.scale 0 * g.total := by gcongr
    _ = (1+z)*(g.scale 0 * (z*g.q)) := by rw [total_eq]; ring
    _ = (1+z)*z^2 := by rw [g.ratio, scale, pow_zero, mul_one, div_mul_cancel₀]; positivity
    _ ≤ (1+(1:ℝ)/2)*(1/2)^2 := by gcongr <;> exact g.small
    _ ≤ 1 := by norm_num

lemma high (g : Grid z) {j : ℕ} (hj : j < g.q) : g.point j ∈ Set.Icc 0 1 :=
  g.mem (hj.trans_le (Nat.le_add_right ..))

lemma low (g : Grid z) {j : ℕ} (hj : j < g.total) : g.point j ∈ Set.Icc 0 2 :=
  ⟨(g.mem hj).1, (g.mem hj).2.trans (by norm_num)⟩

lemma shift (g : Grid z) (i j : ℕ) : g.point (j + 2^i) - g.point j = z * g.scale i := by
  unfold point scale
  push_cast
  ring

lemma sum_shift {m q r : ℕ} (hr : q + r ≤ m) {f t : ℕ → ℝ}
    (h : ∀ j < q, f j ≤ t (j+r)) (ht : ∀ j < m, 0 ≤ t j) :
    ∑ j ∈ range q, f j ≤ ∑ j ∈ range m, t j := by
  calc
    _ ≤ ∑ j ∈ range q, t (j+r) := sum_le_sum fun j hj => h j (mem_range.mp hj)
    _ = ∑ j ∈ (range q).image (·+r), t j := by rw [sum_image]; intro i _ j _; exact add_right_cancel
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      rw [mem_range] at hi ⊢; omega) (fun j hj _ => ht j (mem_range.mp hj))

def gap (g : Grid z) (K : ℝ) (H L : ℝ → Set Pair) (s : ℝ) :=
  (∑ j ∈ range g.q, margin K z (H (g.point j)) s) -
  (∑ j ∈ range g.total, B (L (g.point j)) ((1-z)*s))

variable {K X : ℝ} {H L : ℝ → Set Pair}

lemma step (g : Grid z) (a : AtWidth H L X K) (hk : 1 ≤ K)
    {i : ℕ} (hi : i ≤ g.N) :
    g.gap K H L (g.scale (i+1)) ≤ g.gap K H L (g.scale i) := by
  obtain ⟨_, hiH⟩ := a.high
  have hr : g.q + 2^i ≤ g.total := by unfold total; gcongr
  have hs := g.scale_pos i
  have hz := g.hz
  have hz' := g.lt
  rw [show g.scale (i+1) = 2*g.scale i by unfold scale; ring]
  unfold gap
  have aux : ∀ a b c d : ℝ, a-c ≤ b-d → a-b ≤ c-d := by intros; linarith
  apply aux
  rw [ ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_shift hr
  · intro j hj
    have hl := g.low (j := j+2^i) (by omega)
    have hstep := a.exchange _ (g.high hj) _ ⟨?_,hl.2⟩
    · rw [g.shift] at hstep
      exact exchange (okay_of (hiH _ (g.high hj))) (okay_of (a.low _ hl))
        hz hz' hs (g.scale_le hi) hk hstep
    · rw [← sub_pos, g.shift]
      positivity
  · intro j hj
    exact sub_nonneg.mpr ((okay_of (a.low _ (g.low hj))).mono (by positivity)
      (by gcongr; linarith))

lemma telescope (g : Grid z) (a : AtWidth H L X K) (hk : 1 ≤ K) :
    g.gap K H L (z^2) ≤ g.gap K H L (g.scale 0) := by
  rw [← g.last]
  suffices ∀ i ≤ g.N, g.gap K H L (g.scale i) ≤ g.gap K H L (g.scale 0) from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hi' : i ≤ g.N := Nat.le_of_succ_le hi
    exact (g.step a hk hi').trans (ih hi')

lemma initial (g : Grid z) (a : AtWidth H L X K) (hk : 1 ≤ K)
    (hint : ∀ u ∈ Set.Icc 0 1, B (H u) (g.scale 0) ≤ z) :
    g.gap K H L (g.scale 0) ≤ g.q * z := by
  have hz := g.hz
  have hz' := g.lt
  have hs := g.scale_pos 0
  unfold gap
  refine (sub_le_self _ (sum_nonneg fun j hj =>
    (okay_of (a.low _ (g.low (mem_range.mp hj)))).nonneg (by positivity))).trans ?_
  conv_rhs => rw [← nsmul_eq_mul, ← card_range g.q, ← sum_const]
  apply sum_le_sum
  intro j hj
  have ll := hint _ (g.high (mem_range.mp hj))
  have hw := w_nonneg hz hz'.le hs (g.scale_le (Nat.zero_le _)) hk
  unfold margin
  linear_combination (1-z)*ll + (1-z)*hw + sq_nonneg z

lemma terminal (g : Grid z) (a : AtWidth H L X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (highB : ∀ u ∈ Set.Icc 0 1, X + 100*z*(X+K) ≤ B (H u) (z^2)) :
    g.q * z < g.gap K H L (z^2) := by
  have hz := g.hz
  have hz' := g.lt
  let Y := X + 2*z*K
  have lowB : ∀ j < g.total, B (L (g.point j)) ((1-z)*z^2) ≤ Y := by
    intro j hj
    have h := a.low _ (g.low hj)
    calc
      _ ≤ X + (1-z)*z^2*(K+1) := (okay_of h).le (by positivity) h.2
      _ ≤ X + 1*z*(2*K) := by gcongr <;> nlinarith
      _ = _ := by unfold Y; ring
  unfold gap
  rw [lt_sub_iff_add_lt]
  calc
    _ ≤ g.q * z + ∑ _j ∈ range g.total, Y := add_le_add le_rfl (sum_le_sum fun j hj => lowB j (mem_range.mp hj))
    _ = ∑ _j ∈ range g.q, (z + (1+z)*Y) := by
        simp only [sum_const, card_range, nsmul_eq_mul, total_eq]; ring
    _ < _ := ?_
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr g.qpos.ne')
  intro j hj
  unfold margin
  calc
    _ ≤ z*K + (1+z)*X + 2*(2*z*K) := by
        unfold Y
        linear_combination z*hk + 2*z*K*hz'.le
    _ < (1-z)*(X + 100*z*X + 70*z*K) := by
        -- surplus = (98-100z)zX+(65-70z)zK
        have hp : 0 < 48*z*X + 30*z*K := by positivity
        linear_combination hp + (100*z*X+70*z*K)*g.small
    _ ≤ _ := by
        gcongr 1
        linarith only [w_small hz hz'.le hk, highB _ (g.high (mem_range.mp hj))]

end Grid

lemma width {K X : ℝ} {H L : ℝ → Set Pair} (a : AtWidth H L X K)
    (hk : 1 ≤ K) (hx : 0 ≤ X)
    (n : ℕ) (hn : (2:ℝ) ≤ n) (hz : z = 1/n) :
    ∃ u ∈ Set.Icc 0 1, ∃ h ∈ H u,
      h.x ≤ X + 100*z*(X+K) ∧ h.d ≤ (X + 100*z*(X+K)) / z^2 := by
  have np : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  have zp : 0 < z := by rw [hz]; positivity
  obtain ⟨D, hi⟩ := a.high
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (z*(D+1)) (by norm_num : (1:ℝ) < 2)
  let g : Grid z := {
    hz := zp
    small := by rw [hz]; gcongr
    N := N
    q := n * 2^N
    qpos := by positivity
    ratio := by rw [hz]; push_cast; field_simp
  }
  have hint : ∀ u ∈ Set.Icc 0 1, B (H u) (g.scale 0) ≤ z := by
    intro u hu
    have high := hi u hu
    refine ((okay_of high).le (g.scale_pos 0).le high.2).trans ?_
    rw [zero_add, Grid.scale, pow_zero, mul_one, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    change z^2 * (D+1) ≤ z*2^N
    linear_combination z*hN.le
  by_contra no
  apply ((g.telescope a hk).trans (g.initial a hk hint)).not_gt
  apply g.terminal a hk hx
  intro u hu
  have ok := okay_of (hi u hu)
  apply ok.inf
  intro h hh
  obtain ⟨hx',hd⟩ := ok.pos h hh
  by_contra! bad
  unfold value at bad
  refine no ⟨u,hu,h,hh,?_,(le_div_iff₀ (by positivity)).mpr ?_⟩
  · linear_combination bad.le + z^2*hd
  · linarith only [hx',bad,sq_nonneg z]

end Integral

open Filter
variable {K X p : ℝ} {R : Region}

lemma Seed.integrate (seed : Seed R X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (n : ℕ) (hn : (2:ℝ) ≤ n) :
    let z : ℝ := 1/n
    Reach R (X + 100*z*(X+K)) ((X + 100*z*(X+K)) / z^2) := by
  apply Eventually.frequently
  filter_upwards [seed] with w hw
  obtain ⟨_,a⟩ := hw
  exact Integral.width a hk hx n hn rfl

lemma Seed.precise (seed : Seed R X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (hp : 0 < p) : ∃ d, Reach R (X+p) d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (100*(X+K)/p))
  obtain ⟨hn,bd⟩ := max_le_iff.mp hn.le
  refine ⟨_, (seed.integrate hk hx n hn).mono (add_le_add le_rfl ?_) le_rfl⟩
  rw [show 100*(1/(n:ℝ))*(X+K) = 100*(X+K)/n by ring]
  exact (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hp).mp bd)

end

section

open Real Filter
namespace Coarse

variable {C y t M X K : ℝ} {R : Region}

def fee (C t M g d : ℝ) :=
  C*g^4*(d + exp (-g) + M⁻¹) + C*(t+g)

lemma step (law : Hard R M C (fun g => C*(t+g))) (hC : 1 ≤ C)
    {x d g : ℝ} (r : Reach R x d) (hg : C ≤ g) (hd : 0 ≤ d) :
    Reach R (x + fee C t M g d) (exp (-g)) := by
  rw [fee, ← add_assoc]
  exact r.hard law hC hg hd

lemma first (hC : 1 ≤ C) (ht : C ≤ t) (hm : M⁻¹ ≤ 1) :
    fee C t M C (404*C*t) ≤ (406*C^6 + 2*C)*t := by
  have h1 : 1 ≤ t := hC.trans ht
  have he : exp (-C) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hi := one_le_mul_of_one_le_of_one_le hC h1
  unfold fee
  calc
    _ ≤ C*C^4*(404*C*t + C*t + C*t) + C*(t+t) := by
        have he' := he.trans hi
        have hm' := hm.trans hi
        gcongr
    _ = _ := by ring

lemma second (hC : 1 ≤ C) (hy : C ≤ y) (hyt : y ≤ t) (ht : y^4=t) (hm : M⁻¹ ≤ 1) :
    fee C t M y (exp (-C)) ≤ 5*C*t := by
  have h1 : 1 ≤ t := by linarith
  have he : exp (-C) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have he' : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [fee, ht]
  calc
    _ ≤ C*t*(1+1+1) + C*(t+t) := by gcongr
    _ = _ := by ring

lemma third (h : Large C y) (hyt : y ≤ t) (ht : y^4=t) (hm : M⁻¹ ≤ exp (-y)) :
    fee C t M (10*t) (exp (-y)) ≤ 14*C*t := by
  obtain ⟨ci,cy,ten,rate⟩ := h
  have h1 : 1 ≤ t := by linarith
  have he : exp (-(10*t)) ≤ exp (-y) := exp_le_exp.mpr (by linarith)
  have hprod : (10*t)^4*exp (-y) ≤ t := by
    refine le_trans ?_ h1
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    calc
      _ ≤ (y*t)^4 := by gcongr
      _ = y^20 := by rw [← ht]; ring
      _ ≤ _ := rate
  unfold fee
  linear_combination C*(10*t)^4*he + C*(10*t)^4*hm + 3*C*hprod

def factor (C : ℝ) := 122*C + 406*C^6

lemma run (h : Large C y) (ht : y^4=t) (hm : exp (t/10) ≤ M)
    (hx : 0 ≤ X) (hk : 1 ≤ K) (hxt : X ≤ C*t) (hkt : K ≤ C*t)
    (seed : Seed R X K) (law : Hard R M C (fun g => C*(t+g))) :
    Reach R (factor C*t) (exp (-10*t)) := by
  have ci := h.ci
  have cy := h.cy
  have ten := h.ten
  have hy2 : y^2 ≤ t := by rw [← ht]; exact pow_le_pow_right₀ (by linarith) (by decide)
  have hy : y ≤ t/10 := by nlinarith only [hy2,ten]
  have hyt : y ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hm' : M⁻¹ ≤ exp (-y) := by
    rw [exp_neg]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr hy).trans hm)
  have hm1 : M⁻¹ ≤ 1 := hm'.trans (exp_le_one_iff.mpr (by linarith))
  have r0 : Reach R (101*C*t) (404*C*t) := by
    apply (seed.integrate hk hx 2 (by norm_num)).mono <;> push_cast
    · linear_combination 51*hxt + 50*hkt
    · linear_combination 204*hxt + 200*hkt
  have r1 := step law ci r0 le_rfl (by positivity)
  have r2 := step law ci r1 cy (by positivity)
  have r3 := step law ci r2 (by linarith : C ≤ 10*t) (by positivity)
  rw [neg_mul]
  refine r3.mono ?_ le_rfl
  unfold factor
  linarith only [first ci (cy.trans hyt) hm1, second ci cy hyt ht hm1, third h hyt ht hm']

theorem main (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ᶠ t : ℝ in atTop, ∀ M : ℝ, exp (t/10) ≤ M →
      ∀ R X K, 0 ≤ X → X ≤ C*t → 1 ≤ K → K ≤ C*t →
      Seed R X K →
      Hard R M C (fun g => C * (t + g)) →
      Reach R (D*t) (exp (-10*t)) := by
  refine ⟨factor C, by unfold factor; linarith [show 0 ≤ C^6 by positivity], ?_⟩
  have large : ∀ᶠ t in atTop, Large C (sqrt (sqrt t)) :=
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).eventually (large_eventually hC)
  filter_upwards [large,eventually_ge_atTop 0] with t h ht
  intro M hm R X K hx hxt hk hkt seed law
  exact run h (by rw [show 4=2*2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg t), sq_sqrt ht])
    hm hx hk hxt hkt seed law

end Coarse
end

end Conjectures.Bsd.UpperWaveCV1.SharpLP

theorem Conjectures.Bsd.UpperWcSharpLpCoarse : (Conjectures.Bsd.UpperWaveCV1.SharpLP.WaveCSharpLPCoarse) :=
  fun C hC => Conjectures.Bsd.UpperWaveCV1.SharpLP.Coarse.main C hC
