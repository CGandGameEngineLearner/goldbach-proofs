import Mathlib

/-! Growth strictly below a geometric rate on boxes of powers of a base. -/

namespace DigitRank
noncomputable section

abbrev Seq := ℕ → ℂ

def box (k : ℕ) (a C : ℝ) (u : Seq) : Prop :=
  ∀ j n : ℕ, n ≤ k^j → ‖u n‖ ≤ C * a^j

def small (k : ℕ) (R : ℝ) (u : Seq) : Prop :=
  ∃ a C : ℝ, 1 ≤ a ∧ a < R ∧ 0 ≤ C ∧ box k a C u

variable {k : ℕ} {a b C D R : ℝ} {u v : Seq}

theorem box.weaken (h : box k a C u) (ha : 1 ≤ a) (hc : 0 ≤ C)
    (hab : a ≤ b) (hcd : C ≤ D) : box k b D u := by
  intro j n hn
  refine (h j n hn).trans ?_
  have : 0 ≤ a := by linarith
  gcongr
  exact hc.trans hcd

theorem small.add (hu : small k R u) (hv : small k R v) :
    small k R (u + v) := by
  obtain ⟨a,C,ha,har,hc,h⟩ := hu
  obtain ⟨b,D,hb,hbr,hd,g⟩ := hv
  refine ⟨max a b,C+D,ha.trans (le_max_left _ _),max_lt har hbr,add_nonneg hc hd,?_⟩
  intro j n hn
  simp only [Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (h.weaken ha hc (le_max_left _ _) le_rfl j n hn)
      (g.weaken hb hd (le_max_right _ _) le_rfl j n hn))

theorem small.smul (hu : small k R u) (z : ℂ) : small k R (z • u) := by
  obtain ⟨a,C,ha,har,hc,h⟩ := hu
  refine ⟨a,‖z‖ * C,ha,har,by positivity,?_⟩
  intro j n hn
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j n hn) (norm_nonneg _)

theorem small.shift (hu : small k R u) : small k R (fun n => u (k*n)) := by
  obtain ⟨a,C,ha,har,hc,h⟩ := hu
  have h0 : 0 ≤ a := by linarith
  refine ⟨a,C*a,ha,har,by positivity,?_⟩
  intro j n hn
  have hh := h (j+1) (k*n) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hn)
  rwa [pow_succ', ← mul_assoc] at hh

theorem small.const (hr : 1 < R) (h : ∀ n, ‖u n‖ ≤ C) : small k R u := by
  refine ⟨1,C,le_rfl,hr,(norm_nonneg _).trans (h 0),fun _ n _ => ?_⟩
  simpa using h n

def below (k : ℕ) (hr : 1 < R) : Submodule ℂ Seq := by
  refine ⟨⟨⟨{u | small k R u},?_⟩,?_⟩,?_⟩
  · exact small.add
  · exact small.const (C:=0) hr (by simp)
  · exact fun z _ h => small.smul h z

/-- A nonzero vector modulo a stable subspace, with controlled error. -/
theorem quotient_mode {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (T : Module.End ℂ E) (W : Submodule ℂ E)
    (hst : W ≤ Submodule.comap T W) (he : ∃ x, x ∉ W) :
    ∃ (x : E) (z : ℂ), x ∉ W ∧ T x - z • x ∈ W := by
  obtain ⟨x,hx⟩ := he
  have : Nontrivial (E ⧸ W) :=
    ⟨W.mkQ x,0,by simpa using hx⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (W.mapQ W T hst)
  obtain ⟨y,hy⟩ := hz.exists_hasEigenvector
  obtain ⟨v,rfl⟩ := W.mkQ_surjective y
  refine ⟨v,z,?_,?_⟩
  · simpa using hy.2
  · have hh := hy.apply_eq_smul
    have hv : W.mkQ (T v - z • v) = 0 := by
      rw [map_sub, map_smul, sub_eq_zero]
      exact hh
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hv

end
end DigitRank

namespace DigitRank
noncomputable section

/-- Bounded changes on every fixed-length integer interval. -/
def localBound (u : Seq) : Prop :=
  ∀ L : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ i j : ℕ, i ≤ j + L → j ≤ i + L → ‖u i - u j‖ ≤ M

def dilate (k : ℕ) : Module.End ℂ Seq where
  toFun u n := u (k*n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Mode (k : ℕ) (u : Seq) (z : ℂ) (a C : ℝ) : Prop where
  base : 2 ≤ k
  radius : 1 ≤ a
  gap : a < ‖z‖
  size : 0 ≤ C
  step : ∀ j n : ℕ, n ≤ k^j → ∀ r < k, ‖u (k*n+r) - z * u n‖ ≤ C * a^j

variable {k : ℕ} {R a C : ℝ} {u : Seq} {z : ℂ}

private theorem all_digits (hu : localBound u) (ha : 1 ≤ a) (hC : 0 ≤ C)
    (h : box k a C (dilate k u - z • u)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j n : ℕ, n ≤ k^j → ∀ r < k, ‖u (k*n+r) - z*u n‖ ≤ D * a^j := by
  obtain ⟨M,hM,hm⟩ := hu k
  refine ⟨M+C,add_nonneg hM hC,?_⟩
  intro j n hn r hr
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u (k*n)) _).trans (add_le_add ?_ (h j n hn))
  exact (hm _ _ (by omega) (by omega)).trans (le_mul_of_one_le_right hM (one_le_pow₀ ha))

private theorem slow_radius (hk : 2 ≤ k) (ha : 1 ≤ a) (har : a < R)
    (step : ∀ j n : ℕ, n ≤ k^j → ∀ r < k, ‖u (k*n+r) - z*u n‖ ≤ C * a^j)
    (hz : ‖z‖ < R) : small k R u := by
  obtain ⟨b,h,hb⟩ := exists_between (max_lt har hz)
  obtain ⟨hab,hzb⟩ := max_lt_iff.mp h
  have hd : 0 < b - ‖z‖ := sub_pos.mpr hzb
  let D := max (‖u 0‖ + ‖u 1‖) (C/(b-‖z‖))
  have hl : ‖u 0‖ + ‖u 1‖ ≤ D := le_max_left _ _
  have hD : 0 ≤ D := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hl
  have hh : C ≤ D*(b-‖z‖) := (div_le_iff₀ hd).mp (le_max_right _ _)
  refine ⟨b,D,ha.trans hab.le,hb,hD,?_⟩
  intro j
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    intro n hn
    interval_cases n <;> linarith [norm_nonneg (u 0),norm_nonneg (u 1)]
  | succ j ih =>
    intro n hn
    have hk0 : 0 < k := by omega
    have hl' : n/k ≤ k^j := by
      have he : n/k ≤ k^(j+1)/k := Nat.div_le_div_right hn
      rwa [pow_succ, Nat.mul_div_cancel _ hk0] at he
    have h₁ := step j _ hl' (n % k) (Nat.mod_lt n hk0)
    rw [Nat.div_add_mod] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (ih _ hl') (norm_nonneg z)
    rw [← norm_mul] at h₂
    have h₃ := (norm_le_norm_sub_add (u n) (z * u (n/k))).trans (add_le_add h₁ h₂)
    refine h₃.trans ?_
    have h0 : 0 ≤ a := by linarith
    have h4 : C*a^j ≤ (D * (b - ‖z‖))*b^j := by gcongr
    rw [pow_succ]
    linarith only [h4]

theorem mode_of_step (hk : 2 ≤ k) (hv : localBound u) (hx : ¬ small k R u)
    (hm : small k R (dilate k u - z • u)) :
    ∃ (a C : ℝ), R ≤ ‖z‖ ∧ a < R ∧ Mode k u z a C := by
  obtain ⟨a,C,ha,har,hC,hc⟩ := hm
  obtain ⟨D,hD,h⟩ := all_digits hv ha hC hc
  have hz : R ≤ ‖z‖ := le_of_not_gt (fun h' => hx (slow_radius hk ha har h h'))
  exact ⟨a,D,hz,har,hk,ha,har.trans_le hz,hD,h⟩

theorem extract_mode (hk : 2 ≤ k) (hr : 1 < R)
    (V : Submodule ℂ Seq) [FiniteDimensional ℂ V]
    (hv : ∀ v ∈ V, localBound v)
    (ht : ∀ v ∈ V, dilate k v ∈ V) (he : ∃ v ∈ V, ¬ small k R v) :
    ∃ u ∈ V, ¬ small k R u ∧ ∃ (z : ℂ) (a C : ℝ), R ≤ ‖z‖ ∧ a < R ∧ Mode k u z a C := by
  let W := (below k hr).comap V.subtype
  let T : Module.End ℂ V := (dilate k).restrict (fun {v} h => ht v h)
  have hw : W ≤ Submodule.comap T W := by
    intro v h
    exact small.shift (show small k R (v : Seq) from h)
  obtain ⟨v,hv',hn⟩ := he
  obtain ⟨x,z,hx,hm⟩ := quotient_mode T W hw ⟨⟨v,hv'⟩,hn⟩
  change ¬ small k R (x : Seq) at hx
  change small k R (dilate k x - z • (x : Seq)) at hm
  exact ⟨x,x.property,hx,z,mode_of_step hk (hv _ x.property) hx hm⟩

end
end DigitRank

/-! Continuous scaling limits extracted from approximate dilation modes. -/
namespace DigitRank
noncomputable section
open Filter Topology

def blockIndex (k j : ℕ) (x : ℝ) : ℕ := ⌊(k:ℝ)^j * x⌋₊

def view (k : ℕ) (z : ℂ) (u : Seq) (x : ℝ) (j : ℕ) := u (blockIndex k j x) / z^j

variable {k : ℕ} {R a C : ℝ} {u : Seq} {z : ℂ} {x : ℝ} {l : ℕ}

theorem block_le (hx : x ≤ (k:ℝ)^l) (j : ℕ) : blockIndex k j x ≤ k^(l+j) := by
  have h : (k:ℝ)^j*x ≤ ↑(k^(l+j)) := by
    push_cast
    rw [pow_add, mul_comm ((k:ℝ)^l)]
    gcongr
  exact Nat.floor_le_of_le h

theorem block_drop (hk : 2 ≤ k) (j : ℕ) (x : ℝ) :
    blockIndex k (j+1) x / k = blockIndex k j x := by
  have h : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold blockIndex
  rw [← Nat.floor_div_natCast, pow_succ]
  congr 1
  field_simp

namespace Mode
variable (h : Mode k u z a C)
include h

theorem large : 1 < ‖z‖ := lt_of_le_of_lt h.radius h.gap
theorem nz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.large)
theorem squeeze : a/‖z‖ < 1 := (div_lt_one (zero_lt_one.trans h.large)).mpr h.gap

theorem increment (hx : x ≤ (k:ℝ)^l) (j : ℕ) :
    dist (view k z u x j) (view k z u x (j+1)) ≤ C*a^l/‖z‖ * (a/‖z‖)^j := by
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.base
  let n := blockIndex k (j+1) x
  have hm := h.step (l+j) _ (block_le hx j) _ (Nat.mod_lt n hk)
  have hn : k * blockIndex k j x + n % k = n := by
    rw [← block_drop h.base j x]
    exact Nat.div_add_mod _ _
  rw [hn] at hm
  rw [dist_comm, dist_eq_norm]
  have he : view k z u x (j+1) - view k z u x j =
      (u n - z*u (blockIndex k j x))/z^(j+1) := by
    unfold view
    change u n / _ - _ = _
    rw [pow_succ]
    have := h.nz
    field_simp
  rw [he, norm_div, norm_pow]
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans_eq ?_
  rw [div_pow, pow_add, pow_succ]
  have := h.nz
  field_simp

theorem converges (x : ℝ) : ∃ w, Tendsto (view k z u x) atTop (𝓝 w) := by
  have hbase : (1:ℝ) < k := by exact_mod_cast (by have := h.base; omega : 1 < k)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt x hbase
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ h.squeeze (h.increment hl.le))

def profile (x : ℝ) : ℂ := (h.converges x).choose

theorem tendsto (x : ℝ) : Tendsto (view k z u x) atTop (𝓝 (h.profile x)) :=
  (h.converges x).choose_spec

theorem estimate (hx : x ≤ (k:ℝ)^l) (j : ℕ) :
    dist (view k z u x j) (h.profile x) ≤ C*a^l/‖z‖ * (a/‖z‖)^j / (1-a/‖z‖) :=
  dist_le_of_le_geometric_of_tendsto _ _ h.squeeze (h.increment hx) (h.tendsto x) j

theorem nontrivial (ha : a < R) (hu : ¬small k R u) :
    ∃ x : ℝ, 0 < x ∧ h.profile x ≠ 0 := by
  by_contra! hz
  have hp := zero_lt_one.trans h.large
  have hD : 0 ≤ C/‖z‖/(1-a/‖z‖) :=
    div_nonneg (div_nonneg h.size hp.le) (sub_nonneg.mpr h.squeeze.le)
  refine hu ⟨a,‖u 0‖ + C/‖z‖/(1-a/‖z‖),h.radius,ha,add_nonneg (norm_nonneg _) hD,?_⟩
  intro l n hn
  have ha0 : 0 ≤ a := le_trans zero_le_one h.radius
  rw [add_mul]
  rcases Nat.eq_zero_or_pos n with rfl|hn'
  · exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h.radius))
      (mul_nonneg hD (pow_nonneg ha0 _))
  have h₁ := h.estimate (l:=l) (x:=(n:ℝ)) (by exact_mod_cast hn) 0
  rw [hz _ (by positivity)] at h₁
  simp only [view, blockIndex, pow_zero, one_mul, Nat.floor_natCast, div_one,
    dist_zero_right, mul_one] at h₁
  refine (le_add_of_nonneg_of_le (mul_nonneg (norm_nonneg _) (pow_nonneg ha0 _)) ?_)
  exact h₁.trans_eq (by ring)

end Mode
end
end DigitRank

namespace DigitRank
noncomputable section
open Filter Topology

def residual (u : Seq) : Seq := fun n => u n + u (n/2) + u (n/3)

variable {k : ℕ} {R a C : ℝ} {u : Seq} {z : ℂ}

private theorem neighbor_floor {x y : ℝ} (h : x < y+1) : ⌊x⌋₊ ≤ ⌊y⌋₊ + 1 := by
  by_cases hx : 0 ≤ x
  · have hs : (⌊x⌋₊:ℝ) < ↑⌊y⌋₊+1+1 := by linarith [Nat.floor_le hx, Nat.lt_floor_add_one y]
    have h' : ⌊x⌋₊ < ⌊y⌋₊ + 1 + 1 := by exact_mod_cast hs
    omega
  · simp [Nat.floor_of_nonpos (le_of_not_ge hx)]

namespace Mode
variable (h : Mode k u z a C)
include h

theorem real_base : 1 < (k:ℝ) := by exact_mod_cast (by have := h.base; omega : 1 < k)

theorem scale_profile (x : ℝ) : h.profile (k*x) = z * h.profile x := by
  have ht := (h.tendsto x).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique (h.tendsto _) ((tendsto_const_nhds.mul ht).congr ?_)
  intro j
  change z * view k z u x (j+1) = view k z u (k*x) j
  have he : blockIndex k (j+1) x = blockIndex k j (k*x) := by
    unfold blockIndex
    rw [pow_succ, mul_assoc]
  unfold view
  rw [he, pow_succ]
  have := h.nz
  field_simp

theorem continuous_profile (hu : localBound u) : Continuous h.profile := by
  obtain ⟨D,hD,hd⟩ := hu 1
  have hpos := zero_lt_one.trans h.large
  have hk0 := zero_lt_one.trans h.real_base
  have ha := le_trans zero_le_one h.radius
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hpos.le) h.squeeze
  have hd' := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le)
    (inv_lt_one_of_one_lt₀ h.large)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (x+1) h.real_base
  let E := fun j : ℕ => C*a^l/‖z‖ * (a/‖z‖)^j / (1-a/‖z‖)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (hg.const_mul (C*a^l/‖z‖)).div_const (1-a/‖z‖)
  have hδ : Tendsto (fun j : ℕ => D / ‖z‖^j) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using hd'.const_mul D
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  have hv : Tendsto (fun j : ℕ => E j + D/‖z‖^j + E j) atTop (𝓝 0) := by
    simpa only [add_zero] using (hE.add hδ).add hE
  obtain ⟨j,hj⟩ := (hv.eventually (gt_mem_nhds hε)).exists
  refine ⟨1/(k:ℝ)^j,by positivity,?_⟩
  intro y hy
  have hy' : dist y x < 1 :=
    hy.trans_le (div_le_self zero_le_one (one_le_pow₀ h.real_base.le))
  rw [Real.dist_eq, lt_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
    (pow_pos hk0 j), ← abs_mul, mul_sub, abs_lt] at hy
  rw [Real.dist_eq, abs_lt] at hy'
  have hn := hd (blockIndex k j y) (blockIndex k j x)
    (neighbor_floor (by linarith only [hy.2])) (neighbor_floor (by linarith only [hy.1]))
  have hview : dist (view k z u y j) (view k z u x j) ≤ D/‖z‖^j := by
    rw [dist_eq_norm, view, view, ← sub_div, norm_div, norm_pow]
    exact div_le_div_of_nonneg_right hn (by positivity)
  have p := h.estimate (l:=l) (x:=y) (by linarith) j
  have q := h.estimate (l:=l) (x:=x) (by linarith) j
  rw [dist_comm] at p
  exact (dist_triangle _ _ _).trans_lt
    ((add_le_add ((dist_triangle _ _ _).trans (add_le_add p hview)) q).trans_lt hj)

theorem vanishing (hz : R ≤ ‖z‖) {v : Seq} (hw : small k R v) (x : ℝ) :
    Tendsto (view k z v x) atTop (𝓝 0) := by
  obtain ⟨b,D,hb,hb',hD,hv⟩ := hw
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt x h.real_base
  have hp := zero_lt_one.trans h.large
  have hq : 0 ≤ b/‖z‖ := div_nonneg (zero_le_one.trans hb) hp.le
  have hq' := (div_lt_one hp).mpr (hb'.trans_le hz)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul (D*b^l)
  rw [mul_zero] at hlim
  apply squeeze_zero_norm _ hlim
  intro j
  rw [view, norm_div, norm_pow, div_pow, ← mul_div_assoc, mul_assoc, ← pow_add]
  exact div_le_div_of_nonneg_right (hv _ _ (block_le hl.le j)) (by positivity)

theorem harmonic (hz : R ≤ ‖z‖) (hw : small k R (residual u)) (x : ℝ) :
    h.profile x + h.profile (x/2) + h.profile (x/3) = 0 := by
  refine tendsto_nhds_unique (((h.tendsto x).add (h.tendsto (x/2))).add (h.tendsto (x/3)))
    ((h.vanishing hz hw x).congr ?_)
  intro j
  simp only [view, residual, blockIndex, ← mul_div_assoc, Nat.floor_div_ofNat, add_div]

end Mode
end
end DigitRank

/-! Finite-dimensional spaces of sections and of translates. -/
namespace DigitRank
noncomputable section
open Filter Topology

def Stable (k : ℕ) (V : Submodule ℂ Seq) : Prop :=
  ∀ u ∈ V, ∀ r < k, (fun n => u (k*n+r)) ∈ V

/-- Finite-dimensionality of the span of the base-k kernel over the complex numbers. -/
def Regular (k : ℕ) (u : Seq) : Prop :=
  ∃ V : Submodule ℂ Seq, FiniteDimensional ℂ V ∧ Stable k V ∧ u ∈ V

def Translates (F : ℝ → ℂ) : Prop :=
  ∃ (ε : ℝ) (V : Submodule ℂ Seq), 0 < ε ∧ FiniteDimensional ℂ V ∧
    ∀ y : ℝ, 0 < y → y < ε → (fun n : ℕ => F (n+y)) ∈ V

variable {k : ℕ} {R a C : ℝ} {u v : Seq} {z : ℂ} {V : Submodule ℂ Seq}
  {F G : ℝ → ℂ}

theorem Stable.block (hv : Stable k V) (hk : 0 < k) (hu : u ∈ V)
    {j c : ℕ} (hc : c < k^j) : (fun n => u (k^j*n+c)) ∈ V := by
  induction j generalizing u c with
  | zero =>
    rw [pow_zero] at hc
    simpa [show c = 0 by omega] using hu
  | succ j ih =>
    have hc' : c/k < k^j := by
      rwa [Nat.div_lt_iff_lt_mul hk, ← pow_succ]
    have h := ih (hv u hu _ (Nat.mod_lt c hk)) hc'
    simpa only [pow_succ', Nat.mul_assoc, Nat.mul_add, Nat.add_assoc, Nat.div_add_mod] using h

theorem Mode.translates (h : Mode k u z a C) [FiniteDimensional ℂ V]
    (hv : Stable k V) (hu : u ∈ V) : Translates h.profile := by
  refine ⟨1,V,one_pos,inferInstance,?_⟩
  intro y hy hy'
  apply V.isClosed_of_finiteDimensional.mem_of_tendsto
    (f := fun j : ℕ => fun n : ℕ => view k z u (n+y) j) (b := atTop)
    (tendsto_pi_nhds.mpr fun n => h.tendsto (n+y))
  refine Eventually.of_forall fun j => ?_
  have hk : 0 < k := by have := h.base; omega
  have hc : blockIndex k j y < k^j := by
    unfold blockIndex
    rw [Nat.floor_lt (by positivity)]
    push_cast
    exact mul_lt_of_lt_one_right (by positivity) hy'
  have he (n : ℕ) : blockIndex k j (n+y) = k^j*n + blockIndex k j y := by
    unfold blockIndex
    rw [mul_add, add_comm, ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_add_natCast
      (by positivity), add_comm]
  have m := V.smul_mem (z^j)⁻¹ (hv.block hk hu hc)
  simp only [view, he, div_eq_inv_mul]
  exact m

theorem Translates.add (hf : Translates F) (hg : Translates G) : Translates (F+G) := by
  obtain ⟨a,V,ha,hV,h⟩ := hf
  obtain ⟨b,W,hb,hW,g⟩ := hg
  refine ⟨min a b,V ⊔ W,lt_min ha hb,inferInstance,?_⟩
  intro y hy h'
  exact Submodule.add_mem_sup (h _ hy (lt_min_iff.mp h').1) (g _ hy (lt_min_iff.mp h').2)

theorem Translates.smul (hf : Translates F) (w : ℂ) : Translates (w • F) := by
  obtain ⟨a,V,ha,hV,h⟩ := hf
  exact ⟨a,V,ha,hV,fun y hy h' => V.smul_mem w (h y hy h')⟩

theorem Translates.dilate (hf : Translates F) (m : ℕ) (hm : 0 < m) :
    Translates (fun x => F (m*x)) := by
  obtain ⟨a,V,ha,hV,h⟩ := hf
  have hm' : 0 < (m:ℝ) := by positivity
  refine ⟨a/m,V.map (DigitRank.dilate m),by positivity,inferInstance,?_⟩
  intro y hy hy'
  refine ⟨_,h (m*y) (by positivity) ((lt_div_iff₀' hm').mp hy'),?_⟩
  funext n
  change F ((↑(m*n):ℝ) + (m:ℝ)*y) = F ((m:ℝ)*(n+y))
  rw [Nat.cast_mul, mul_add]

end
end DigitRank

/-! Local regularity and small residual pass to the dilation eigenspace. -/
namespace DigitRank
noncomputable section

variable {k : ℕ} {R : ℝ} {u v : Seq}

theorem localBound.add (hu : localBound u) (hv : localBound v) : localBound (u+v) := by
  intro L
  obtain ⟨C,hC,h⟩ := hu L
  obtain ⟨D,hD,g⟩ := hv L
  refine ⟨C+D,add_nonneg hC hD,fun i j hi hj => ?_⟩
  simp only [Pi.add_apply,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (h i j hi hj) (g i j hi hj))

theorem localBound.smul (hu : localBound u) (z : ℂ) : localBound (z • u) := by
  intro L
  obtain ⟨C,hC,h⟩ := hu L
  refine ⟨‖z‖*C,by positivity,fun i j hi hj => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (h i j hi hj) (norm_nonneg _)

theorem localBound.dilate (hu : localBound u) (k : ℕ) : localBound (DigitRank.dilate k u) := by
  intro L
  obtain ⟨C,hC,h⟩ := hu (k*L)
  refine ⟨C,hC,fun i j hi hj => h (k*i) (k*j) ?_ ?_⟩
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hi
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hj

def admissible (k : ℕ) (hr : 1 < R) : Submodule ℂ Seq := by
  refine ⟨⟨⟨{u | localBound u ∧ small k R (residual u)},?_⟩,?_⟩,?_⟩
  · intro u v hu hv
    refine ⟨localBound.add hu.1 hv.1,?_⟩
    have e : residual (u+v) = residual u + residual v := by
      ext1 i
      simp only [residual,Pi.add_apply]
      ring
    rw [e]; exact small.add hu.2 hv.2
  · exact ⟨fun _ => ⟨0,le_rfl,by simp⟩,small.const (C:=0) hr (by simp [residual])⟩
  · intro z u hu
    refine ⟨localBound.smul hu.1 z,?_⟩
    have e : residual (z • u) = z • residual u := by
      ext1 i
      simp [residual,mul_add]
    rw [e]; exact small.smul hu.2 z

theorem residual_dilate (hr : 1 < R) (hu : localBound u) (h : small k R (residual u)) :
    small k R (residual (dilate k u)) := by
  obtain ⟨C,hC,hc⟩ := hu k
  let e := fun m : ℕ => fun n : ℕ => u (k*(n/m)) - u (k*n/m)
  have h₀ (m : ℕ) (hm : 0 < m) : small k R (e m) := by
    refine small.const (C:=C) hr fun n => hc _ _ ?_ ?_
    · exact (Nat.mul_div_le_mul_div_assoc k n m).trans (Nat.le_add_right _ _)
    · rcases Nat.eq_zero_or_pos k with rfl|hk
      · simp
      apply le_of_lt
      rw [Nat.div_lt_iff_lt_mul hm, ← Nat.mul_succ, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)) hk
  have he : residual (dilate k u) = (fun n => residual u (k*n)) + e 2 + e 3 := by
    funext n
    simp only [residual,Pi.add_apply,e,dilate,LinearMap.coe_mk,AddHom.coe_mk]
    ring
  rw [he]
  exact (h.shift.add (h₀ 2 (by decide))).add (h₀ 3 (by decide))

structure Shape (F : ℝ → ℂ) : Prop where
  cont : Continuous F
  shifts : Translates F
  eqn : ∀ x : ℝ, F x + F (x/2) + F (x/3) = 0

def Alive (F : ℝ → ℂ) : Prop := ∃ x, 0 < x ∧ F x ≠ 0

theorem Regular.limit (hk : 2 ≤ k) (hr : 1 < R) (hv : Regular k u)
    (hu : localBound u) (hw : small k R (residual u)) (hn : ¬small k R u) :
    ∃ (F : ℝ → ℂ) (z : ℂ), Shape F ∧ Alive F ∧ 1 < ‖z‖ ∧ ∀ x : ℝ, F (k*x) = z * F x := by
  obtain ⟨V,fd,hs,hm⟩ := hv
  let W := V ⊓ admissible k hr
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (show W ≤ V from inf_le_left)
  have ht : ∀ v ∈ W, dilate k v ∈ W := by
    intro v h
    exact ⟨by simpa [dilate] using hs v h.1 0 (by omega),localBound.dilate h.2.1 k,
      residual_dilate hr h.2.1 h.2.2⟩
  obtain ⟨v,hv,hn',z,a,C,hz,ha,p⟩ := extract_mode hk hr W (fun _ h => h.2.1) ht
    ⟨u,⟨hm,hu,hw⟩,hn⟩
  exact ⟨p.profile,z,⟨p.continuous_profile hv.2.1,p.translates hs hv.1,p.harmonic hz hv.2.2⟩,
    p.nontrivial ha hn',p.large,p.scale_profile⟩

end
end DigitRank
