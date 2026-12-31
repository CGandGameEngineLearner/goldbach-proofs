import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Folding
-- SPDX-License-Identifier: Apache-2.0

/-! ### AvgRoom -/

/-! A common diagonal subgroup acting on the two chart orientations. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def same (L : Level) : ChartGroup where
  link _ _ := L.straight
  id _ := L.straight_one
  inv h := Level.straight_inv h
  comp h g := Level.straight_mul h g

def flat (L : Level) (B : ℝ) : Room (same L) where
  box := slab B
  meas := slab_meas B
  finite := slab_finite B
  hits _ _ := L.finite_straight B

variable {U V : Strip} {i j : Bool} {B : ℝ} {F : Amplitude} {K : ℝ}

lemma mode_packet (L : Level) (h : U.Good i F K) (hb : U.cover ≤ B) (n : ℤ) :
    Packet (flat L B) (mode i n F) :=
  ⟨h.regular n,(h.packet hb n L 0).outside⟩

lemma packet (L : Level) (a : Batch U i) (hb : U.cover ≤ B) :
    Packet (flat L B) a.signal :=
  ⟨a.regular,(a.packet hb L 0).outside⟩

lemma same_corr {L H : Level} (h : L.straight = H.straight) (t : ZMod H.k)
    (B : ℝ) (i : Bool) (a b : Chart → ℂ) :
    (flat L B).corr i i a b = (H.window t B).corr i i a b := by
  have he : (flat L B).active i i = (H.window t B).active i i := by
    ext p
    rw [Room.mem_active,Room.mem_active,Level.straight_at,←h]
    rfl
  simp only [Room.corr,Room.orbit,he]

lemma same_id (L : Level) {w : ℕ} (hw : 0 < w) (hd : L.q ∣ w) :
    (L.diagonal hw hd).Identifies (same L) false true :=
  Level.diagonal_id (0 : ZMod L.k) false hw hd

variable (a : Batch U i) (b : Batch V j)

theorem expand (L : Level) {B : ℝ} (ha : U.cover ≤ B) (w : ℝ) :
    (flat L B).slice i j w a.signal b.signal =
    ∑ m ∈ a.S, ∑ n ∈ b.S, (flat L B).slice i j w (a.term m) (b.term n) := by
  have he (g : Chart) (p : Motion) : a.signal g * conj (b.signal (p.move g)) =
      ∑ m ∈ a.S, ∑ n ∈ b.S, a.term m g * conj (b.term n (p.move g)) := by
    simp only [Batch.signal,Batch.term,map_sum,sum_mul,mul_sum]
    exact sum_comm
  have hi (p : Motion) (m : ℕ) (hm : m ∈ a.S) (n : ℕ) (hn : n ∈ b.S) : Integrable
      (fun g => a.term m g * conj (b.term n (p.move g))) :=
    ((mode_packet L (a.good m hm) ha _).mul (((b.good n hn).regular _).comp p).star).int
  simp only [Room.slice,he]
  rw [sum_comm (s:=a.S)]
  calc
    _ = ∑ p ∈ (flat L B).fibre i j w, ∑ m ∈ a.S, ∑ n ∈ b.S,
        ∫ g, a.term m g * conj (b.term n (p.move g)) := by
      refine sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ (hi p m hm)]
      exact sum_congr rfl fun m hm => integral_finsetSum _ (hi p m hm)
    _ = _ := by
      simp_rw [sum_comm (s:=a.S) (t:=b.S)]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem formula (L : Level) {B : ℝ} (ha : U.cover ≤ B) (hb : V.cover ≤ B)
    {J : Column} (hJ : J.Identifies (same L) i j) :
    (flat L B).slice i j J.c a.signal b.signal =
    ∑ m ∈ a.S, ∑ n ∈ b.S, (((J.c^2)⁻¹:ℝ):ℂ) *
      (J.kloosterman (a.ν m) (b.ν n) * ∫ y, J.smooth i j (a.ν m) (b.ν n) (a.F m) (b.F n) y) := by
  rw [expand a b L ha]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  exact Column.slice_eq hJ (a.good m hm).axis (b.good n hn).axis
    (mode_packet L (a.good m hm) ha _) (mode_packet L (b.good n hn) hb _)


end MovingPlane.Average
end

/-! ### AvgColumn -/

/-! The mixed frame identity on the common subgroup, over multiples of its level. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open MovingPlane.Sep

def col (k w : ℕ) : Column :=
  if h : 0 < w ∧ k ∣ w then ⟨1,w,k,one_pos,h.1,Nat.coprime_one_left _,h.2⟩
  else ⟨1,1,1,one_pos,one_pos,Nat.coprime_one_left _,dvd_refl _⟩

def block (W : ℝ) := Icc 1 ⌊W⌋₊

lemma mem_block {n : ℕ} {W : ℝ} : n ∈ block W ↔ 0 < n ∧ (n:ℝ) ≤ W := by
  constructor
  · intro hn
    obtain ⟨hp,hu⟩ := mem_Icc.mp hn
    have hh : 0 < ⌊W⌋₊ := hp.trans hu
    exact ⟨hp, (Nat.cast_le.mpr hu).trans (Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp hh)))⟩
  exact fun h => mem_Icc.mpr ⟨h.1,Nat.le_floor h.2⟩

lemma col_eq (L : Level) {w : ℕ} (hw : 0 < w) (hd : L.q ∣ w) :
    col L.k w = L.diagonal hw hd := by
  rw [col,dite_eq_left (show 0 < w ∧ L.k ∣ w from
    ⟨hw,dvd_trans L.div (dvd_trans (dvd_mul_right ..) hd)⟩)]
  rfl

lemma member_id (L : Level) {w : ℕ} (hw : 0 < w) :
    (col L.k (L.q*w)).c = L.size w ∧
    (col L.k (L.q*w)).Identifies (same L) false true := by
  rw [col_eq L (Nat.mul_pos L.qp hw) (dvd_mul_right ..)]
  exact ⟨Level.diagonal_c .., same_id L _ _⟩

lemma member (L : Level) {W : ℝ} {p : Motion} (h : p ∈ L.straight) (hp : 0 < p.c)
    (hu : p.c ≤ W) : p.c ∈ (block W).image L.size := by
  obtain ⟨a,b,c,d,ht,⟨v,rfl⟩,_⟩ := h
  have hc := ((Level.straight_coord ..).mp ht).2.2.1
  have he : p.c = L.size v.natAbs := by
    have h' := congrArg abs hc
    rw [abs_of_pos hp,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at h'
    rw [Level.size,Nat.cast_mul]
    exact h'
  rw [he] at hp hu ⊢
  apply mem_image_of_mem
  rw [mem_block]
  refine ⟨Nat.pos_of_ne_zero (fun hv => ?_),le_trans ?_ hu⟩
  · simp [Level.size,hv] at hp
  rw [Level.size,Nat.cast_mul]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast L.qp)

variable {L : Level} {Z B W : ℝ} {a b : Edge}
  {f g : Key → ℂ} {K H : ℝ}

theorem pure_flat (h : Match a b Z) (hw : 16*Z ≤ W)
    (hB : a.U.cover ≤ B) (hC : b.U.cover ≤ B)
    (hf : Factor (rangeOf a b) false f K) (hg : Factor (rangeOf a b) true g H) :
    (∑ v ∈ block W, evaluate a b (col L.k (L.q*v)) (pair f g)) = (flat L B).corr false true
      (a.batch false hf.meas hf.nn).signal (b.batch true hg.meas hg.nn).signal := by
  let u := a.batch false hf.meas hf.nn
  let v := b.batch true hg.meas hg.nn
  have he (p : Motion) (hp : p ∈ (same L).link false true) (y : Chart)
      (hx : u.signal y ≠ 0) (hy : v.signal (p.move y) ≠ 0) : p.c ∈ (block W).image L.size := by
    obtain ⟨hl,hu⟩ := h.c_range (u.active hx).2.1.1 (a.signal_face hx) (b.signal_face hy)
    exact member L hp hl (hu.trans hw)
  rw [Room.cut (packet L u hB) v.regular _ he,sum_image L.size_injective.injOn]
  refine sum_congr rfl fun w hw' => ?_
  let J := col L.k (L.q*w)
  have hm := member_id L (mem_Icc.mp hw').1
  have hc : J.c = L.size w := hm.1
  rw [←hc,formula u v L hB hC hm.2,evaluate]
  refine sum_congr (show a.I = u.S from rfl) fun m hm =>
    sum_congr (show b.I = v.S from rfl) fun n hn => ?_
  have he' : (∫ y, J.smooth false true (a.freq m) (b.freq n)
      (a.amp false K f m) (b.amp true H g n) y) = J.sample a b m n (pair f g) := by
    simp_rw [J.smooth_pair hf hg hm hn]
    exact integral_indicator (J.live_meas ..)
  exact congrArg (fun z => (((J.c^2)⁻¹:ℝ):ℂ)*(J.kloosterman (a.freq m) (b.freq n)*z)) he'.symm


end MovingPlane.Average
end

/-! ### AvgInversion -/

/-! Separation of fixed smooth weights with all parameters as coordinates. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def plane (ξ x : E) := osc ⟪ξ,x⟫

structure Tests (L : (E → ℂ) → ℂ) : Prop where
  int : ∀ f : 𝓢(E, ℂ), Integrable fun ξ => (𝓕 f) ξ * L (plane ξ)
  inv : ∀ f : 𝓢(E, ℂ), L f = ∫ ξ, (𝓕 f) ξ * L (plane ξ)

lemma fourier (f : 𝓢(E,ℂ)) (x : E) : f x = ∫ ξ, (𝓕 f) ξ * plane ξ x := by
  calc
    _ = (𝓕⁻ (𝓕 f)) x := by rw [FourierTransform.fourierInv_fourier_eq]
    _ = _ := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm, plane, osc]
      push_cast
      ring_nf

theorem Tests.eval (x : E) : Tests (fun F => F x) where
  int f := (𝓕 f).integrable.mul_bdd
    (g := fun ξ => plane ξ x) (c:=1)
    (osc_cont.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by simp [plane])
  inv f := fourier f x

set_option maxHeartbeats 800000 in
theorem Tests.sampling {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {a : Ω → ℂ} (ha : Integrable a μ) {p : Ω → E} (hp : Measurable p) :
    Tests (fun F => ∫ x, a x * F (p x) ∂μ) := by
  suffices ∀ f : 𝓢(E,ℂ), Integrable (fun ξ => (𝓕 f) ξ * (∫ x, a x * plane ξ (p x) ∂μ)) ∧
      (∫ x, a x * f (p x) ∂μ) = ∫ ξ, (𝓕 f) ξ * (∫ x, a x * plane ξ (p x) ∂μ) from
    ⟨fun f => (this f).1, fun f => (this f).2⟩
  intro f
  let g : Ω → E → ℂ := fun x ξ => a x * ((𝓕 f) ξ * plane ξ (p x))
  have hi : Integrable (Function.uncurry g) (μ.prod volume) := by
    have hb := (ha.mul_prod ((𝓕 f).integrable (μ:=volume))).mul_bdd
      (g:=fun x : Ω × E => plane x.2 (p x.1)) (c:=1)
      (osc_cont.measurable.comp (measurable_snd.inner (hp.comp measurable_fst))).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [plane])
    refine hb.congr (Eventually.of_forall fun x => ?_)
    cases x
    simp only [g,mul_assoc]
    rfl
  have hx (ξ : E) : (𝓕 f) ξ * (∫ x, a x * plane ξ (p x) ∂μ) = ∫ x, g x ξ ∂μ := by
    rw [←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp [g]
    ring
  simp_rw [hx]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [←integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [g]
  rw [fourier f]
  exact (integral_const_mul _ _).symm

variable {L : (E → ℂ) → ℂ}

theorem Tests.const_mul (h : Tests L) (z : ℂ) : Tests (fun F => z * L F) where
  int f := by
    simp_rw [mul_left_comm _ z]
    exact (h.int f).const_mul z
  inv f := by
    simp_rw [mul_left_comm _ z]
    rw [integral_const_mul,h.inv]

theorem Tests.sum {ι : Type} {s : Finset ι} {T : ι → (E → ℂ) → ℂ}
    (h : ∀ i ∈ s, Tests (T i)) : Tests (fun F => ∑ i ∈ s, T i F) where
  int f := by
    simp_rw [mul_sum]
    exact integrable_finsetSum _ (fun i hi => (h i hi).int f)
  inv f := by
    simp_rw [mul_sum]
    rw [integral_finsetSum _ (fun i hi => (h i hi).int f)]
    exact sum_congr rfl fun i hi => (h i hi).inv f

lemma weighted_int (f : 𝓢(E,ℂ)) (d : ℕ) : Integrable fun ξ => (1 + ‖ξ‖)^d * ‖f ξ‖ := by
  refine (((f.integrable (μ:=volume)).norm.add (f.integrable_pow_mul volume d)).const_mul
    ((2:ℝ)^(d-1))).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg ξ) d) (norm_nonneg (f ξ))
  simpa only [Pi.add_apply, one_pow, mul_assoc, add_mul, one_mul] using h

def tax (f : 𝓢(E,ℂ)) (d : ℕ) := 1 + ∫ ξ, (1 + ‖ξ‖)^d * ‖(𝓕 f) ξ‖

lemma tax_one (f : 𝓢(E,ℂ)) (d : ℕ) : 1 ≤ tax f d :=
  le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)

theorem Tests.bound (h : Tests L) (f : 𝓢(E,ℂ)) (d : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ ξ, ‖L (plane ξ)‖ ≤ (1+‖ξ‖)^d * K) : ‖L f‖ ≤ tax f d * K := by
  rw [h.inv,tax,add_mul,one_mul]
  refine le_add_of_nonneg_of_le hK ?_
  rw [←integral_mul_const]
  refine norm_integral_le_of_norm_le ((weighted_int (𝓕 f) d).mul_const K)
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul,mul_comm, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (he ξ) (norm_nonneg _)

end MovingPlane.Average
end

/-! ### AvgCut -/

/-! Fixed cutoffs for the level, determinant and modulus in a complementary divisor exchange. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open Real

/-- A fixed determinant window. -/
def roof (x : ℝ) := smoothTransition (2*x-2) * smoothTransition (16-x)

/-- A smooth level cutoff covering one full interval with ratio 8. -/
def ledge (x : ℝ) := smoothTransition (2*x-1) * smoothTransition (16-x)

/-- Successive scales have ratio 4/3. -/
def step (x : ℝ) := smoothTransition (4*x - 5)
def tile (x : ℝ) := step x - step (3*x/4)

/-- Smooth positive continuation of the identity, used in denominators. -/
def guard (x : ℝ) := x + exp (-x) * smoothTransition (2-64*x)

variable {x : ℝ}
lemma guard_eq (hx : 1/32 ≤ x) : guard x = x := by
  rw [guard,smoothTransition.zero_of_nonpos (by linarith),mul_zero,add_zero]
lemma guard_pos (x : ℝ) : 0 < guard x := by
  unfold guard
  rcases lt_or_ge 0 x with h|h
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (exp_pos _).le (smoothTransition.nonneg _))
  rw [smoothTransition.one_of_one_le (by linarith),mul_one]
  linarith only [add_one_le_exp (-x)]

lemma guard_smooth : ContDiff ℝ ∞ guard :=
  contDiff_id.add (contDiff_id.neg.exp.mul (smoothTransition.contDiff.comp (by fun_prop)))

lemma tile_smooth : ContDiff ℝ ∞ tile := by
  have h : ContDiff ℝ ∞ step := smoothTransition.contDiff.comp (by fun_prop)
  exact h.sub (h.comp (by fun_prop))

lemma roof_smooth : ContDiff ℝ ∞ roof :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

lemma ledge_smooth : ContDiff ℝ ∞ ledge :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

lemma roof_one (h : x ∈ Set.Icc (3/2 : ℝ) 14) : roof x = 1 := by
  rw [roof, smoothTransition.one_of_one_le (by linarith only [h.1]),
    smoothTransition.one_of_one_le (by linarith only [h.2]), one_mul]

lemma ledge_one (h : x ∈ Set.Icc (1 : ℝ) 8) : ledge x = 1 := by
  rw [ledge, smoothTransition.one_of_one_le (by linarith only [h.1]),
    smoothTransition.one_of_one_le (by linarith only [h.2]), one_mul]

lemma roof_out (h : x ∉ Set.Icc (1 : ℝ) 16) : roof x = 0 := by
  rw [Set.mem_Icc,not_and_or] at h
  rcases h with h|h
  · rw [roof,smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  rw [roof,smoothTransition.zero_of_nonpos (x:=16-x) (by linarith),mul_zero]

lemma ledge_out (h : x ∉ Set.Icc (1/2 : ℝ) 16) : ledge x = 0 := by
  rw [Set.mem_Icc,not_and_or] at h
  rcases h with h|h
  · rw [ledge,smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  rw [ledge,smoothTransition.zero_of_nonpos (x:=16-x) (by linarith),mul_zero]

lemma tile_out (h : x ∉ Set.Icc (5/4 : ℝ) 2) : tile x = 0 := by
  rw [Set.mem_Icc,not_and_or] at h
  unfold tile step
  rcases h with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith),sub_zero]
  rw [smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith),sub_self]

lemma roof_unit (x : ℝ) : roof x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
   (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans (smoothTransition.le_one _)⟩

lemma ledge_unit (x : ℝ) : ledge x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
   (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans (smoothTransition.le_one _)⟩

lemma tile_abs (x : ℝ) : |tile x| ≤ 1 := by
  unfold tile step
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _),
     (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)⟩

end MovingPlane.Average
end

/-! ### AvgSchwartz -/

/-! One Schwartz function simultaneously encodes the old and the new phase. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

abbrev Space := EuclideanSpace ℝ (Fin 14)

/-- The rescaled transverse coordinates are ordered x, x', y, y', z.
    They are followed by the two indices and the fixed parameters. -/
def point (x x' y y' z m n l a b u v d q : ℝ) : Space :=
  WithLp.toLp 2 ![x,x',y,y',z,m,n,l,a,b,u,v,d,q]

def ratio (p : Space) := (4*p 0*p 1 - p 7*p 2*p 3)/guard (p 4)

def drift (p : Space) :=
  (p 8*p 5*p 3/guard (p 0) + p 9*p 6*p 2/guard (p 1) - (p 10*p 5 + p 11*p 6)) /
    guard (ratio p)

def raw (p : Space) : ℂ :=
  (tile (ratio p) * roof (p 12 / guard (ratio p))^2 *
    ledge (ratio p / guard (p 13)) : ℝ) • osc (drift p)

lemma pr (j : Fin 14) : ContDiff ℝ ∞ (fun p : Space => p j) :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff

lemma gd {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {g : Space → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun x => f x / guard (g x)) :=
  hf.div (guard_smooth.comp hg) (fun _ => (guard_pos _).ne')

lemma ratio_sm : ContDiff ℝ ∞ ratio :=
  gd (((contDiff_const.mul (pr 0)).mul (pr 1)).sub (((pr 7).mul (pr 2)).mul (pr 3))) (pr 4)

lemma drift_sm : ContDiff ℝ ∞ drift := by
  have hl := gd (((pr 8).mul (pr 5)).mul (pr 3)) (pr 0)
  have hr := gd (((pr 9).mul (pr 6)).mul (pr 2)) (pr 1)
  exact gd ((hl.add hr).sub (((pr 10).mul (pr 5)).add ((pr 11).mul (pr 6)))) ratio_sm

lemma raw_sm : ContDiff ℝ ∞ raw := by
  have hr := roof_smooth.comp (gd (pr 12) ratio_sm)
  have hl := ledge_smooth.comp (gd ratio_sm (pr 13))
  exact (((tile_smooth.comp ratio_sm).mul (hr.pow 2)).mul hl).smul ((osc_smooth.of_le le_top).comp drift_sm)

def bump : ContDiffBump (0:Space) := ⟨256, 512, by norm_num, by norm_num⟩

def fixed : 𝓢(Space, ℂ) :=
  (bump.hasCompactSupport.smul_right (f':=raw)).toSchwartzMap
    (bump.contDiff.smul raw_sm)

lemma fixed_eq {p : Space} (hp : ∀ j, |p j| ≤ 64) : fixed p = raw p := by
  have h : p ∈ Metric.closedBall (0:Space) bump.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_of_sq_le_sq _ bump.rIn_pos.le
    rw [EuclideanSpace.norm_sq_eq]
    refine (sum_le_sum (g:=fun _ => (64:ℝ)^2) fun j _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp _) 2
    norm_num [bump]
  change bump p • raw p = raw p
  rw [bump.one_of_mem_closedBall h,one_smul]

lemma point_small {x x' y y' z m n l a b u v d q : ℝ}
    (hx : |x| ≤ 64) (hx' : |x'| ≤ 64) (hy : |y| ≤ 64) (hy' : |y'| ≤ 64)
    (hz : |z| ≤ 64) (hm : |m| ≤ 64) (hn : |n| ≤ 64) (hl : |l| ≤ 64)
    (ha : |a| ≤ 64) (hb : |b| ≤ 64) (hu : |u| ≤ 64) (hv : |v| ≤ 64)
    (hd : |d| ≤ 64) (hq : |q| ≤ 64) :
    ∀ j, |point x x' y y' z m n l a b u v d q j| ≤ 64 := by
  intro j
  fin_cases j
  all_goals assumption

lemma dot (ξ : Space) (x x' y y' z m n l a b u v d q : ℝ) :
    ⟪ξ,point x x' y y' z m n l a b u v d q⟫ =
    ξ 0*x + ξ 1*x' + ξ 2*y + ξ 3*y' + ξ 4*z + ξ 5*m + ξ 6*n +
    ξ 7*l + ξ 8*a + ξ 9*b + ξ 10*u + ξ 11*v + ξ 12*d + ξ 13*q := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply,Fin.sum_univ_succ,point,WithLp.ofLp_toLp,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp [add_assoc]

end MovingPlane.Average
end

/-! ### AvgValue -/

/-! Evaluation of the smooth weight on a transverse frame. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

structure Gauge where
  u : ℝ
  v : ℝ
  d : ℝ
  q : ℝ
  hu : |u| ≤ 4
  hv : |v| ≤ 4
  hd : |d| ≤ 32
  hq : q ∈ Set.Icc (1/16:ℝ) 4

def Gauge.eval (g : Gauge) (m n r : ℝ) :=
  ((tile r * roof (g.d/r)^2 * ledge (r/g.q) : ℝ):ℂ) * osc (-(g.u*m+g.v*n)/r)

lemma Gauge.out (g : Gauge) (m n : ℝ) {r : ℝ} (hr : r ∉ Set.Icc (5/4:ℝ) 2) :
    g.eval m n r = 0 := by simp [eval,tile_out hr]

lemma Gauge.settle (g : Gauge) {x x' y y' z m n l a b r : ℝ}
    (hx : x ∈ Set.Icc (1:ℝ) 2) (hx' : x' ∈ Set.Icc (1:ℝ) 2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (1:ℝ) 16) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hn : n ∈ Set.Icc (0:ℝ) 1) (hl : l ∈ Set.Icc (0:ℝ) 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (he : (4*x*x'-l*y*y')/z = r) :
    fixed (point x x' y y' z m n l a b g.u g.v g.d g.q) =
    g.eval m n r * osc ((a*m*y'/x + b*n*y/x')/r) := by
  have h₁ {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) : |w| ≤ 64 := by
    rw [abs_of_nonneg hw.1]; linarith only [hw.2]
  have h₂ {w : ℝ} (hw : w ∈ Set.Icc (1:ℝ) 2) : |w| ≤ 64 := by
    rw [abs_of_nonneg (zero_le_one.trans hw.1)]; linarith only [hw.2]
  have h₃ : |z| ≤ 64 := by
    rw [abs_of_nonneg (zero_le_one.trans hz.1)]; linarith only [hz.2]
  have h₄ : |g.q| ≤ 64 := by
    rw [abs_of_nonneg (by linarith only [g.hq.1])]; linarith only [g.hq.2]
  rw [fixed_eq (point_small (h₂ hx) (h₂ hx') (h₁ hy) (h₁ hy') h₃
    (h₁ hm) (h₁ hn) (h₁ hl) (ha.trans (by norm_num)) (hb.trans (by norm_num))
    (g.hu.trans (by norm_num)) (g.hv.trans (by norm_num)) (g.hd.trans (by norm_num)) h₄)]
  let p := point x x' y y' z m n l a b g.u g.v g.d g.q
  have hr : ratio p = r := by
    change (4*x*x'-l*y*y')/guard z = r
    rw [guard_eq (by linarith only [hz.1]),he]
  change raw p = _
  rw [raw,hr, Complex.real_smul]
  by_cases hr' : r ∈ Set.Icc (5/4:ℝ) 2
  · have hd : drift p = (a*m*y'/x + b*n*y/x')/r + -(g.u*m+g.v*n)/r := by
      rw [drift,hr,guard_eq (x:=r) (by linarith only [hr'.1])]
      change (a*m*y'/guard x + b*n*y/guard x' - (g.u*m+g.v*n))/r = _
      rw [guard_eq (by linarith only [hx.1]),guard_eq (by linarith only [hx'.1])]
      ring
    rw [hd,osc_add,guard_eq (x:=r) (by linarith only [hr'.1]),eval]
    change ((tile r*roof (g.d/r)^2*ledge (r/guard g.q) : ℝ):ℂ) * _ = _
    rw [guard_eq (by linarith only [g.hq.1])]
    ring
  rw [g.out _ _ hr',tile_out hr']
  simp

end MovingPlane.Average
end

/-! ### AvgSite -/

/-! Normal coordinates and the phase cancellation on the two strips. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open MovingPlane.Sep

def wide (a : Edge) (i : Bool) (t : Row) := lead i t / a.U.P
def thin (a : Edge) (i : Bool) (t : Row) := side i t / a.U.W
def index (a : Edge) (m : ℕ) := (m:ℝ) / a.M
def lean (a b : Edge) (Z : ℝ) := a.U.W*b.U.W/Z
def speed (a b : Edge) (Z : ℝ) := (a.σ:ℝ)*a.M*b.U.W/(Z*a.U.P)

def coords (a b : Edge) (Z : ℝ) (g : Gauge) (p : Site) : Space :=
  point (wide a false p.1.2) (wide b true p.2.1.2)
    (thin a false p.1.2) (thin b true p.2.1.2) p.2.2
    (index a p.1.1) (index b p.2.1.1)
    (lean a b Z) (speed a b Z) (speed b a Z) g.u g.v g.d g.q

variable {a b : Edge} {Z : ℝ} {i : Bool} {t : Row} {m n : ℕ}

lemma wide_mem (ht : t ∈ a.U.face i) : wide a i t ∈ Set.Icc (1:ℝ) 2 :=
  ⟨(one_le_div a.U.hp).mpr ht.1.1, (div_le_iff₀ a.U.hp).mpr ht.1.2⟩

lemma thin_mem (ht : t ∈ a.U.face i) : thin a i t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg ht.2.1 a.U.hw.le,(div_le_one a.U.hw).mpr ht.2.2⟩

lemma M_pos (hm : m ∈ a.I) : 0 < a.M :=
  (Nat.cast_pos.mpr (a.indices m hm).1).trans_le (a.indices m hm).2

lemma index_mem (hm : m ∈ a.I) : index a m ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) a.pos,(div_le_one (M_pos hm)).mpr (a.indices m hm).2⟩

lemma lean_mem (h : Match a b Z) : lean a b Z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (mul_pos a.U.hw b.U.hw).le h.pos.le,(div_le_one h.pos).mpr h.product⟩

lemma speed_abs (h : Match a b Z) : |speed a b Z| ≤ 1 := by
  rw [speed,abs_div,abs_mul,abs_mul,abs_of_pos (mul_pos h.pos a.U.hp),
    abs_of_pos b.U.hw, abs_of_nonneg a.pos,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  exact (div_le_one (mul_pos h.pos a.U.hp)).mpr h.left

lemma frac_eq (h : Match a b Z) (p : Site) :
    (4*wide a false p.1.2*wide b true p.2.1.2 -
      lean a b Z*thin a false p.1.2*thin b true p.2.1.2)/p.2.2 = frac Z p := by
  have ha := a.U.hp; have hb := b.U.hp
  have hc := a.U.hw; have hd := b.U.hw
  have he : 4*wide a false p.1.2*wide b true p.2.1.2 -
      lean a b Z*thin a false p.1.2*thin b true p.2.1.2 =
      wedge p.2.1.2 p.1.2 / Z := by
    have hz := h.pos
    change 4*(p.1.2.2/a.U.P)*(p.2.1.2.1/b.U.P) -
      (a.U.W*b.U.W/Z)*(p.1.2.1/a.U.W)*(p.2.1.2.2/b.U.W) =
      (p.2.1.2.1*p.1.2.2-p.2.1.2.2*p.1.2.1)/Z
    field_simp
    rw [h.scale]
    ring
  simp only [he,frac,div_eq_mul_inv,mul_inv_rev]
  ring

lemma drift_eq (a b : Edge) (Z : ℝ) (i : Bool) (p : Site)
    (hm : (proj i p).1.1 ∈ a.I) :
    osc ((speed a b Z * index a (proj i p).1.1 * thin b (!i) (proj (!i) p).1.2 /
      wide a i (proj i p).1.2) / frac Z p) = correction a i Z p := by
  rw [correction, speed,index,thin,wide,side,Bool.not_not,Edge.freq,Int.cast_mul,
    Int.cast_natCast,← div_eq_mul_inv]
  apply congrArg osc
  congr 1
  have ha := a.U.hp
  have hb := b.U.hw
  have hc := M_pos hm
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

theorem coords_eval (h : Match a b Z) (g : Gauge) {p : Site} (hp : p ∈ rangeOf a b) :
    fixed (coords a b Z g p) =
      g.eval (index a p.1.1) (index b p.2.1.1) (frac Z p) *
      (correction a false Z p * correction b true Z p) := by
  refine (g.settle (wide_mem hp.1.2.1) (wide_mem hp.2.2.1)
    (thin_mem hp.1.2.1) (thin_mem hp.2.2.1) hp.1.2.2 (index_mem hp.1.1)
    (index_mem hp.2.1) (lean_mem h) (speed_abs h) (speed_abs h.symm) (frac_eq h p)).trans ?_
  rw [add_div,osc_add]
  exact congrArg (_ * ·) (congrArg₂ (· * ·) (drift_eq a b Z false p hp.1.1)
    (drift_eq b a Z true p hp.2.1))

end MovingPlane.Average
end

/-! ### AvgWaves -/

/-! Separation of plane waves into pure tests and retention of their interval phases. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open MovingPlane.Sep

structure Tone where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

def Tone.base (t : Tone) (a : Edge) (i : Bool) (y : Row) :=
  t.x*wide a i y + t.y*thin a i y

def Tone.wave (t : Tone) (a : Edge) (i : Bool) (p : Key) : ℂ :=
  (roof p.2:ℂ) * osc (t.base a i p.1.2 + t.z*p.2 + t.w*index a p.1.1)

lemma Tone.bound (t : Tone) (a : Edge) (i : Bool) (p : Key) : ‖t.wave a i p‖ ≤ 1 := by
  rw [wave,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (roof_unit _).1]
  exact (roof_unit _).2

lemma Tone.meas (t : Tone) (a : Edge) (i : Bool) : Measurable (t.wave a i) := by
  have hh := roof_smooth.continuous.measurable
  have hl := (continuous_lead i).measurable
  have hs := (continuous_side i).measurable
  unfold wave base index wide thin osc
  fun_prop

lemma Tone.factor (t : Tone) (a : Edge) (i : Bool) (s : Set Site) :
    Factor s i (t.wave a i) 1 :=
  ⟨t.meas a i,zero_le_one,fun _ _ => t.bound ..⟩

def Tone.batch (t : Tone) (a : Edge) (i : Bool) := a.batch i (t.meas a i) zero_le_one

def left (ξ : Space) : Tone := ⟨ξ 0,ξ 2,ξ 4,ξ 5⟩
def right (ξ : Space) : Tone := ⟨ξ 1,ξ 3,0,ξ 6⟩

lemma left_w (ξ : Space) : |(left ξ).w| ≤ ‖ξ‖ := by
  rw [←Real.norm_eq_abs]
  exact PiLp.norm_apply_le ξ 5

lemma right_w (ξ : Space) : |(right ξ).w| ≤ ‖ξ‖ := by
  rw [←Real.norm_eq_abs]
  exact PiLp.norm_apply_le ξ 6

def scalar (a b : Edge) (Z : ℝ) (g : Gauge) (ξ : Space) :=
  osc (ξ 7*lean a b Z + ξ 8*speed a b Z + ξ 9*speed b a Z +
    ξ 10*g.u + ξ 11*g.v + ξ 12*g.d + ξ 13*g.q)

lemma scalar_norm (a b : Edge) (Z : ℝ) (g : Gauge) (ξ : Space) :
    ‖scalar a b Z g ξ‖ = 1 := osc_norm _

def test (a b : Edge) (Z : ℝ) (g : Gauge) (F : Space → ℂ) (p : Site) :=
  (roof p.2.2:ℂ)^2 * F (coords a b Z g p)

theorem test_wave (a b : Edge) (Z : ℝ) (g : Gauge) (ξ : Space) (p : Site) :
    test a b Z g (plane ξ) p = scalar a b Z g ξ *
    pair ((left ξ).wave a false) ((right ξ).wave b true) p := by
  rw [test,plane,coords,dot,scalar,pair,Tone.wave,Tone.wave,Tone.base,Tone.base]
  simp only [left,right,proj,Bool.false_eq_true,ite_true,ite_false,zero_mul,add_zero]
  rw [mul_mul_mul_comm _ (osc _) _ (osc _),←osc_add,mul_left_comm (osc _),←osc_add, sq]
  congr 2
  ring

lemma coords_meas (a b : Edge) (Z : ℝ) (g : Gauge) : Measurable (coords a b Z g) := by
  suffices Continuous (coords a b Z g) from this.measurable
  suffices Continuous (fun p => (coords a b Z g p).ofLp) from (PiLp.continuous_toLp 2 (fun _ : Fin 14 => ℝ)).comp this
  apply continuous_pi
  intro j
  fin_cases j
  all_goals simp [coords,point,wide,thin,index,side,lead] <;> fun_prop

end MovingPlane.Average
end

/-! ### AvgFunctional -/

/-! Fourier inversion on the complete finite family of integrals over the frames. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open MovingPlane.Sep

variable (a b : Edge) (Z : ℝ) (g : Gauge) (J : Column)

lemma sample_tests (m n : ℕ) :
    Tests (fun F => J.sample a b m n (test a b Z g F)) := by
  let f (y : Chart) := J.factor a b m n y * (roof (J.index y):ℂ)^2
  have hi : IntegrableOn f (J.live a b) := by
    have ht := roof_smooth.continuous.measurable
    have hm : Measurable f :=
      (J.factor_meas a b m n).mul
        ((Complex.measurable_ofReal.comp (ht.comp J.index_meas)).pow_const 2)
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (J.live_fin a b))
      hm.aestronglyMeasurable (‖a.a m‖ * ‖b.a n‖) (Eventually.of_forall fun y => ?_)
    unfold f
    rw [norm_mul,J.factor_norm,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (roof_unit _).1]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (roof_unit _).1 (roof_unit _).2)
  have h := Tests.sampling hi ((coords_meas a b Z g).comp (J.site_meas m n))
  simpa only [Column.sample,test,Function.comp_apply,Column.site,f,mul_assoc] using h

lemma eval_tests : Tests (fun F => evaluate a b J (test a b Z g F)) := by
  refine Tests.sum (s:=a.I) (T:=fun m F => ∑ n ∈ b.I, (((J.c^2)⁻¹:ℝ):ℂ) *
    (J.kloosterman (a.freq m) (b.freq n)* J.sample a b m n (test a b Z g F))) ?_
  intro m _
  refine Tests.sum (s:=b.I) (T:=fun n F => (((J.c^2)⁻¹:ℝ):ℂ) *
    (J.kloosterman (a.freq m) (b.freq n)* J.sample a b m n (test a b Z g F))) ?_
  exact fun n _ => ((sample_tests a b Z g J m n).const_mul _).const_mul _

def collection (L : Level) (W : ℝ) (F : Space → ℂ) :=
  ∑ v ∈ block W, evaluate a b (col L.k (L.q*v)) (test a b Z g F)

lemma collection_tests (L : Level) (W : ℝ) : Tests (collection a b Z g L W) :=
  Tests.sum (s:=block W) (T:=fun v F => evaluate a b (col L.k (L.q*v)) (test a b Z g F))
    (fun _ _ => eval_tests ..)

lemma sample_plane (m n : ℕ) (ξ : Space) :
    J.sample a b m n (test a b Z g (plane ξ)) = scalar a b Z g ξ *
      J.sample a b m n (pair ((left ξ).wave a false) ((right ξ).wave b true)) := by
  rw [Column.sample,Column.sample,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [test_wave,mul_left_comm]

variable {a b Z} {L : Level} {W B : ℝ}

theorem collection_plane (h : Match a b Z) (hw : 16*Z ≤ W)
    (hB : a.U.cover ≤ B) (hC : b.U.cover ≤ B) (ξ : Space) :
    collection a b Z g L W (plane ξ) = scalar a b Z g ξ * (flat L B).corr false true
      ((left ξ).batch a false).signal ((right ξ).batch b true).signal := by
  refine Eq.trans ?_ (congrArg (scalar a b Z g ξ * ·) (pure_flat (L:=L) h hw hB hC ((left ξ).factor a false _) ((right ξ).factor b true _)))
  rw [collection]
  simp only [evaluate,sample_plane,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end MovingPlane.Average
end

/-! ### AvgFrame -/

/-! Exact reduction of a smoothed sum over multiples of the level to the transverse frame. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open MovingPlane.Sep

variable {a b : Edge} {Z : ℝ} (g : Gauge) (J : Column) {m n : ℕ}

lemma roof_active (h : Match a b Z) {y : Chart} (hy : y ∈ J.live a b)
    (hr : J.c/Z ∈ Set.Icc (5/4:ℝ) 2) : roof (J.index y) = 1 := by
  have hl := (le_div_iff₀ h.pos).mp hr.1
  have hu := (div_le_iff₀ h.pos).mp hr.2
  obtain ⟨hw,hv⟩ := h.wedge_bounds hy.1
  exact roof_one ⟨(le_div_iff₀ J.cp).mpr (by linarith only [hw,hu]),
    (div_le_iff₀ J.cp).mpr (by linarith only [hv,hl,h.pos])⟩

lemma sample_fixed (h : Match a b Z) (hm : m ∈ a.I) (hn : n ∈ b.I) :
    J.sample a b m n (test a b Z g fixed) =
    ((a.U.area*b.U.area:ℝ):ℂ) * (a.a m * b.a n *
      g.eval (index a m) (index b n) (J.c/Z)) := by
  have he : J.sample a b m n (test a b Z g fixed) =
      ∫ _y in J.live a b, a.a m * b.a n * g.eval (index a m) (index b n) (J.c/Z) := by
    apply setIntegral_congr_fun (J.live_meas a b)
    intro y hy
    dsimp only
    rw [test,coords_eval h g (Column.site_in hm hn hy),Column.frac_site hy,Column.factor]
    by_cases hr : J.c/Z ∈ Set.Icc (5/4:ℝ) 2
    · change a.a m * b.a n * J.shift a b m n y * ((roof (J.index y):ℂ)^2 *
        (g.eval (index a m) (index b n) (J.c/Z) *
        (correction a false Z (J.site m n y) * correction b true Z (J.site m n y)))) = _
      rw [roof_active J h hy hr,Complex.ofReal_one,one_pow,one_mul]
      linear_combination (a.a m*b.a n*g.eval (index a m) (index b n) (J.c/Z)) *
        Column.cancel_phase h hy m n
    simp only [g.out _ _ hr,zero_mul,mul_zero]
  rw [he,setIntegral_const,Complex.real_smul]
  by_cases hr : J.c/Z ∈ Set.Icc (5/4:ℝ) 2
  · rw [Column.live_eq h (show J.c/Z ∈ Set.Icc (1:ℝ) 2 from
      ⟨(by norm_num : (1:ℝ) ≤ 5/4).trans hr.1,hr.2⟩),Edge.rect_vol]
  simp [g.out _ _ hr]

def atom (a b : Edge) (Z : ℝ) (g : Gauge) (k w : ℕ) (m n : ℕ) :=
  ((((w:ℝ)^2)⁻¹:ℝ):ℂ) * ((col k w).kloosterman (a.freq m) (b.freq n) *
    (a.a m * b.a n * g.eval (index a m) (index b n) (w/Z)))

def series (a b : Edge) (Z : ℝ) (g : Gauge) (k w : ℕ) :=
  ∑ m ∈ a.I, ∑ n ∈ b.I, atom a b Z g k w m n

theorem collection_fixed (h : Match a b Z) (L : Level) (W : ℝ) :
    collection a b Z g L W fixed =
      ((a.U.area*b.U.area:ℝ):ℂ) * ∑ v ∈ block W, series a b Z g L.k (L.q*v) := by
  rw [collection,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have he : (col L.k (L.q*v)).c = ((L.q*v:ℕ):ℝ) := (member_id L (mem_block.mp hv).1).1
  rw [evaluate,series,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [sample_fixed g _ h hm hn,he,atom]
  ring

end MovingPlane.Average
end

/-! ### AvgMean -/

/-! A comparison of the level sum with the two diagonal masses. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def power (a : Edge) (i : Bool) (t : Tone) (B : ℝ) (L : Level) :=
  ‖(flat L B).corr i i (t.batch a i).signal (t.batch a i).signal‖

def Mean (S : Finset ℕ) (L : ℕ → Level) (a : Edge) (i : Bool) (X : ℝ) :=
  ∀ (t : Tone) (B : ℝ), a.U.cover ≤ B →
    (∑ u ∈ S, power a i t B (L u)) ≤ a.U.area * X * (1+|t.w|)^2

variable {S : Finset ℕ} {L : ℕ → Level} {a b : Edge} {Z X Y W : ℝ}
  {g : ℕ → Gauge} {z : ℕ → ℂ} {i : Bool}

lemma power_nn (a : Edge) (i : Bool) (t : Tone) (B : ℝ) (L : Level) :
    0 ≤ power a i t B L := norm_nonneg _

lemma Mean.mono (h : Mean S L a i X) (hle : X ≤ Y) : Mean S L a i Y :=
  fun t B hB => (h t B hB).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle a.U.area_pos.le) (sq_nonneg _))

def funds (a b : Edge) (X Y : ℝ) := Real.sqrt (a.U.area * b.U.area * (X*Y))

lemma Mean.plane_bound (h : Match a b Z) (hw : 16*Z ≤ W)
    (hz : ∀ u ∈ S, ‖z u‖ ≤ 1) (ha : Mean S L a false X) (hb : Mean S L b true Y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (g : ℕ → Gauge) (ξ : Space) :
    ‖∑ u ∈ S, z u * collection a b Z (g u) (L u) W (plane ξ)‖ ≤
      (1+‖ξ‖)^2 * funds a b X Y := by
  let B := max a.U.cover b.U.cover
  have hB : a.U.cover ≤ B := le_max_left _ _
  have hC : b.U.cover ≤ B := le_max_right _ _
  have hu := a.U.area_pos
  have hv := b.U.area_pos
  have hp := (ha (left ξ) B hB).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (left_w ξ) 1) 2)
    (mul_nonneg hu.le hX))
  have hq := (hb (right ξ) B hC).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (right_w ξ) 1) 2)
    (mul_nonneg hv.le hY))
  have hil (u : ℕ) (hu : u ∈ S) :
      ‖z u * collection a b Z (g u) (L u) W (plane ξ)‖^2 ≤
        power a false (left ξ) B (L u) * power b true (right ξ) B (L u) := by
    rw [collection_plane _ h hw hB hC,norm_mul,norm_mul,scalar_norm,one_mul]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hz u hu)) 2).trans
      (Room.cauchy_sq (packet _ ((left ξ).batch a false) hB)
        (packet _ ((right ξ).batch b true) hC) false true)
  apply le_of_sq_le_sq _ (by unfold funds; positivity)
  refine (Folding.cs_squares S _ _ _ (fun _ _ => power_nn ..) (fun _ _ => power_nn ..)
    hil).trans ((mul_le_mul hp hq (sum_nonneg fun _ _ => power_nn ..) (by positivity)).trans_eq ?_)
  rw [funds,mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  ring

theorem Mean.transfer (h : Match a b Z) (hw : 16*Z ≤ W)
    (hz : ∀ u ∈ S, ‖z u‖ ≤ 1) (ha : Mean S L a false X) (hb : Mean S L b true Y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (g : ℕ → Gauge) :
    (a.U.area*b.U.area) *
      ‖∑ u ∈ S, z u * ∑ v ∈ block W, series a b Z (g u) (L u).k ((L u).q*v)‖ ≤
      tax fixed 2 * funds a b X Y := by
  have ht := Tests.sum (s:=S) (T:=fun u F => z u * collection a b Z (g u) (L u) W F)
    (fun u _ => (collection_tests a b Z (g u) (L u) W).const_mul (z u))
  have he := ht.bound fixed 2 (Real.sqrt_nonneg _) (Mean.plane_bound h hw hz ha hb hX hY g)
  have hu := a.U.area_pos
  have hv := b.U.area_pos
  simp only [collection_fixed _ h, mul_left_comm _ (((a.U.area*b.U.area):ℝ):ℂ),
    ←mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos hv] at he
  exact he

end MovingPlane.Average
end

/-! ### AvgPositive -/

/-! Accumulating the signed slices before applying the triangle inequality. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

variable {U : Strip} {i : Bool} {B W : ℝ} (a : Batch U i) (L : Level)

lemma corr_norm (hB : U.cover ≤ B) :
    (flat L B).corr i i a.signal a.signal = (‖(flat L B).corr i i a.signal a.signal‖:ℂ) := by
  have hf := packet L a hB
  let E := flat L B
  have he (k : Bool) : E.pair k i i a.signal a.signal = fun g => (E.energy k i a.signal g:ℂ) := by
    funext g
    rw [Room.energy,E.pair_norm,Room.pair,Room.share,Complex.mul_conj',Complex.ofReal_mul,
      Complex.ofReal_mul,sq]
  rw [Room.diagonal hf, Room.gram hf hf]
  change (∑ k : Bool, ∫ g, E.pair k i i a.signal a.signal g) = _
  simp_rw [he,integral_complex_ofReal,Complex.ofReal_sum]
  rfl

def zero (B : ℝ) := (flat L B).slice i i 0 a.signal a.signal
def off (B W : ℝ) := ∑ v ∈ block W, (flat L B).slice i i (L.size v) a.signal a.signal

lemma zero_le (B : ℝ) : ‖zero a L B‖ ≤ 30*U.area*a.power :=
  (Room.zero_slice (flat L B) i a.signal (fun _ hp hc _ hf hh =>
    Level.zero_c (L:=L) hp hc (a.active hf) (a.active hh))).trans a.mass

lemma decompose (hB : U.cover ≤ B) (hw : 4*U.area ≤ W) :
    (‖(flat L B).corr i i a.signal a.signal‖:ℂ) =
      zero a L B + (off a L B W + conj (off a L B W)) := by
  let E := flat L B
  let Z := (block W).image L.size
  let Y := Z.image Neg.neg
  have hx (x : ℝ) (h : x ∈ Z) : 0 < x := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact Nat.cast_pos.mpr (Nat.mul_pos L.qp (mem_block.mp hv).1)
  have hy (x : ℝ) (h : x ∈ Y) : x < 0 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact neg_neg_of_pos (hx _ hv)
  have hd : Disjoint Z Y := disjoint_left.mpr fun x hv hw => (hx _ hv).not_ge (hy _ hw).le
  have hz : (0:ℝ) ∉ Z ∪ Y := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (lt_irrefl _) (hx _ h)
    exact (lt_irrefl _) (hy _ h)
  rw [←corr_norm _ _ hB,Room.cut (packet L a hB) a.regular (insert 0 (Z ∪ Y))]
  · rw [sum_insert hz,sum_union hd,show Y=Z.image Neg.neg from rfl,sum_image neg_injective.injOn]
    simp_rw [Room.neg_slice,←map_sum,show Z = (block W).image L.size from rfl,
      sum_image L.size_injective.injOn]
    rfl
  intro p hp g hf hh
  by_cases hc : p.c=0
  · exact mem_insert.mpr (.inl hc)
  have h₀ := (Strip.self_small (a.active hf) (a.active hh)).trans hw
  refine mem_insert.mpr (.inr (mem_union.mpr ?_))
  rcases lt_or_gt_of_ne hc with h|h
  · have hm : p⁻¹ ∈ L.straight := Level.straight_inv hp
    have hn : (p⁻¹).c = -p.c := rfl
    rw [abs_of_neg h,←hn] at h₀
    have hv : (p⁻¹).c ∈ Z := member L hm (by rw [hn]; linarith) h₀
    exact Or.inr (mem_image.mpr ⟨(p⁻¹).c,hv,by rw [hn,neg_neg]⟩)
  exact Or.inl (member L hp h ((le_abs_self _).trans h₀))

theorem collect {S : Finset ℕ} (H : ℕ → Level) (z : ℕ → ℝ)
    (hB : U.cover ≤ B) (hw : 4*U.area ≤ W) (hz : ∀ u ∈ S, 0 ≤ z u) :
    (∑ u ∈ S, z u * ‖(flat (H u) B).corr i i a.signal a.signal‖) ≤
      (∑ u ∈ S, z u) * (30*U.area*a.power) +
      2*‖∑ u ∈ S, (z u:ℂ) * off a (H u) B W‖ := by
  let d (u : ℕ) := (z u:ℂ) * zero a (H u) B
  let f (u : ℕ) := (z u:ℂ) * off a (H u) B W
  have he : ((∑ u ∈ S, z u * ‖(flat (H u) B).corr i i a.signal a.signal‖ : ℝ):ℂ) =
      (∑ u ∈ S, d u) + ((∑ u ∈ S, f u) + conj (∑ u ∈ S, f u)) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,decompose _ _ hB hw,map_sum,
      ←sum_add_distrib,d,f,mul_add,map_mul,Complex.conj_ofReal]
  apply (Real.le_norm_self _).trans
  rw [←Complex.norm_real,he]
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_add_le ..).trans_eq ?_))
  · rw [sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun u hu => ?_)
    dsimp only [d]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hz u hu)]
    exact mul_le_mul_of_nonneg_left (zero_le ..) (hz u hu)
  rw [Complex.norm_conj,two_mul]

end MovingPlane.Average
end
