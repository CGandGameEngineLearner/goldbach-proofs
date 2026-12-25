import Mathlib
import Conjectures.Bsd.ClosureUpperSweetSpotV1

namespace Conjectures.Bsd.UpperSsHwFoldCoverV2Aux

namespace SsFoldAux

noncomputable def dens (x : ℝ) : ℝ := 2 / (Real.pi * (1 + x ^ 2) ^ 2)
noncomputable def G (x : ℝ) : ℝ := (x / (1 + x ^ 2) + Real.arctan x) / Real.pi

lemma hasDerivAt_G (x : ℝ) : HasDerivAt G (dens x) x := by
  have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have hne : (1 + x ^ 2) ≠ 0 := by positivity
  have h1 := (hasDerivAt_id' x).div hd hne
  have h2 := (h1.add (Real.hasDerivAt_arctan x)).div_const Real.pi
  have key : dens x = ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2 + 1 / (1 + x ^ 2)) / Real.pi := by
    unfold dens
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [key]
  exact h2

lemma dens_anti {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : dens y ≤ dens x := by
  unfold dens
  have hx : 0 < Real.pi * (1 + x ^ 2) ^ 2 := by positivity
  apply div_le_div_of_nonneg_left (by norm_num) hx
  have : (1 + x ^ 2) ^ 2 ≤ (1 + y ^ 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  exact mul_le_mul_of_nonneg_left this Real.pi_pos.le

lemma dens_nonneg (x : ℝ) : 0 ≤ dens x := by unfold dens; positivity

lemma step {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) : G (x + h) - G x ≤ h * dens x := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope G dens (show x < x + h by linarith)
    (fun y _ => (hasDerivAt_G y).continuousAt.continuousWithinAt)
    (fun y _ => hasDerivAt_G y)
  have hc1 : dens c ≤ dens x := dens_anti (by nlinarith [hc.1, hc.2])
  have : G (x + h) - G x = h * dens c := by
    rw [hcd, show x + h - x = h by ring]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hc1 hh.le

lemma tele {x0 h : ℝ} (hx : 0 ≤ x0) (hh : 0 < h) (m : ℕ) :
    G (x0 + m * h) - G x0 ≤ ∑ k ∈ Finset.range m, h * dens (x0 + k * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hs := step (x := x0 + m * h) (h := h) (by positivity) hh
    have e : x0 + ((m + 1 : ℕ) : ℝ) * h = x0 + m * h + h := by push_cast; ring
    rw [e]
    linarith

lemma G_zero : G 0 = 0 := by simp [G]

lemma G_le {x : ℝ} (hx : 0 ≤ x) : G x ≤ x := by
  rcases hx.lt_or_eq with hx | hx
  · have := step (x := 0) (h := x) le_rfl hx
    rw [G_zero, zero_add] at this
    have hd : dens 0 ≤ 1 := by
      unfold dens
      rw [div_le_one (by positivity)]
      have := Real.pi_gt_three
      norm_num; linarith
    nlinarith
  · subst hx; simp [G_zero]

lemma G_ge {x : ℝ} (hx : 0 < x) : 1 / 2 - 1 / x ≤ G x := by
  have h1 : Real.arctan x⁻¹ = Real.pi / 2 - Real.arctan x := Real.arctan_inv_of_pos hx
  have h2 : Real.arctan x⁻¹ ≤ x⁻¹ := Real.arctan_le_self (by positivity)
  have h3 : 0 ≤ x / (1 + x ^ 2) := by positivity
  have hpi := Real.pi_gt_three
  unfold G
  rw [le_div_iff₀ Real.pi_pos]
  have : 1 / x * Real.pi ≥ x⁻¹ := by
    rw [one_div]; nlinarith [inv_pos.mpr hx]
  nlinarith

/-- the mass sum over 2m cells -/
lemma mass_sum (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) (h b : ℝ) (hh : h = ε / 12)
    (hb : b = (1 - ε / 4) * h) (hm : 96 / ε ^ 2 ≤ m) :
    1 - ε ≤ ∑ i : Fin (m + m), b * dens (|((i : ℕ) : ℝ) - m| * h + h) := by
  have hh0 : 0 < h := by rw [hh]; positivity
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => b * dens (|(i : ℝ) - m| * h + h)) (m + m),
    Finset.sum_range_add]
  rw [← Finset.sum_range_reflect]
  have eL : ∑ j ∈ Finset.range m, b * dens (|((m - 1 - j : ℕ) : ℝ) - m| * h + h)
      = (b / h) * ∑ j ∈ Finset.range m, h * dens (2 * h + j * h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < m := Finset.mem_range.mp hj
    have : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]
    have : |(m : ℝ) - 1 - j - m| = j + 1 := by
      rw [show (m : ℝ) - 1 - j - m = -(j + 1) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [this]
    field_simp
    ring_nf
  have eR : ∑ j ∈ Finset.range m, b * dens (|((m + j : ℕ) : ℝ) - m| * h + h)
      = (b / h) * ∑ j ∈ Finset.range m, h * dens (h + j * h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have : |((m + j : ℕ) : ℝ) - m| = j := by
      push_cast; rw [show (m : ℝ) + j - m = j by ring, abs_of_nonneg (by positivity)]
    rw [this]
    field_simp
    ring_nf
  rw [eL, eR]
  have t1 := tele (x0 := 2 * h) (by positivity) hh0 m
  have t2 := tele (x0 := h) hh0.le hh0 m
  have hmh : 8 / ε ≤ m * h := by
    rw [hh]
    have : 96 / ε ^ 2 * (ε / 12) = 8 / ε := by field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have hmpos : 0 < (m : ℝ) * h := lt_of_lt_of_le (by positivity) hmh
  have g1 := G_ge (x := 2 * h + m * h) (by positivity)
  have g2 := G_ge (x := h + m * h) (by positivity)
  have g3 := G_le (x := 2 * h) (by positivity)
  have g4 := G_le (x := h) hh0.le
  have i1 : 1 / (2 * h + m * h) ≤ ε / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ ε / 8 * (m * h) := by
      have := mul_le_mul_of_nonneg_left hmh (show 0 ≤ ε / 8 by positivity)
      have e : ε / 8 * (8 / ε) = 1 := by field_simp
      linarith
    nlinarith
  have i2 : 1 / (h + m * h) ≤ ε / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ ε / 8 * (m * h) := by
      have := mul_le_mul_of_nonneg_left hmh (show 0 ≤ ε / 8 by positivity)
      have e : ε / 8 * (8 / ε) = 1 := by field_simp
      linarith
    nlinarith
  have hbh : b / h = 1 - ε / 4 := by rw [hb]; field_simp
  rw [hbh]
  have hS : 1 - ε / 2 ≤ (∑ j ∈ Finset.range m, h * dens (2 * h + j * h)) +
      ∑ j ∈ Finset.range m, h * dens (h + j * h) := by
    have e1 : 2 * h + (m : ℝ) * h = 2 * h + m * h := rfl
    rw [hh] at g3 g4
    rw [hh] at t1 t2 g1 g2 i1 i2 ⊢
    linarith
  have hq : 0 ≤ 1 - ε / 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hS hq]

end SsFoldAux

namespace SsFoldPL

abbrev Pl := Fin 2 → ℝ

noncomputable def lin (p q : ℝ) : Pl →L[ℝ] ℝ :=
  p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    q • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

@[simp] lemma lin_apply (p q : ℝ) (z : Pl) : lin p q z = p * z 0 + q * z 1 := by
  simp [lin]

structure SubLin (f : Pl → ℝ) : Prop where
  sub : ∀ x y, f (x + y) ≤ f x + f y
  hp : ∀ (t : ℝ) (x : Pl), 0 ≤ t → f (t • x) = t * f x

lemma SubLin.ofLin (ℓ : Pl →L[ℝ] ℝ) : SubLin (fun z => ℓ z) :=
  ⟨fun x y => by simp, fun t x _ => by simp⟩

lemma SubLin.ofNegLin (ℓ : Pl →L[ℝ] ℝ) : SubLin (fun z => -(ℓ z)) :=
  ⟨fun x y => by rw [map_add]; linarith, fun t x _ => by rw [map_smul, smul_eq_mul]; ring⟩

lemma SubLin.zero : SubLin (fun _ => 0) := ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩

lemma SubLin.ofAbs (ℓ : Pl →L[ℝ] ℝ) : SubLin (fun z => |ℓ z|) :=
  ⟨fun x y => by rw [map_add]; exact abs_add_le _ _,
   fun t x ht => by rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg ht]⟩

lemma SubLin.max {f g : Pl → ℝ} (hf : SubLin f) (hg : SubLin g) :
    SubLin (fun z => max (f z) (g z)) :=
  ⟨fun x y => le_trans (max_le_max (hf.sub x y) (hg.sub x y)) max_add_add_le_max_add_max,
   fun t x ht => by rw [hf.hp t x ht, hg.hp t x ht, mul_max_of_nonneg _ _ ht]⟩

lemma SubLin.add {f g : Pl → ℝ} (hf : SubLin f) (hg : SubLin g) :
    SubLin (fun z => f z + g z) :=
  ⟨fun x y => by linarith [hf.sub x y, hg.sub x y],
   fun t x ht => by rw [hf.hp t x ht, hg.hp t x ht]; ring⟩

lemma SubLin.cmul {f : Pl → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : SubLin f) :
    SubLin (fun z => c * f z) :=
  ⟨fun x y => by nlinarith [hf.sub x y],
   fun t x ht => by rw [hf.hp t x ht]; ring⟩

lemma SubLin.sum {ι : Type*} (s : Finset ι) (f : ι → Pl → ℝ) (hf : ∀ i, SubLin (f i)) :
    SubLin (fun z => ∑ i ∈ s, f i z) :=
  ⟨fun x y => by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun i _ => (hf i).sub x y),
   fun t x ht => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => (hf i).hp t x ht)⟩

lemma SubLin.convex {f : Pl → ℝ} (hf : SubLin f) : ConvexOn ℝ Set.univ f :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ => by
    calc f (a • x + b • y) ≤ f (a • x) + f (b • y) := hf.sub _ _
    _ = a • f x + b • f y := by rw [hf.hp a x ha, hf.hp b y hb]; simp [smul_eq_mul]⟩

/-! real case lemmas -/

lemma tPQ (u v : ℝ) : max 0 (min u v) = max 0 (max (-u) (-v)) - max (-u) (-v) := by
  simp only [max_def, min_def]; split_ifs <;> linarith

lemma caseLT {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 0) :
    max 0 (max (-u) (-v)) + max (-u) (-v) + 2 * |u| = 2 * (u - v) := by
  rw [abs_of_nonneg hu]; simp only [max_def]; split_ifs <;> linarith

lemma caseEQ {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    max 0 (max (-u) (-v)) + max (-u) (-v) + 2 * |u| = u := by
  rw [abs_of_nonneg hu]; simp only [max_def]; split_ifs <;> linarith

lemma caseGT {u v : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v) :
    max 0 (max (-u) (-v)) + max (-u) (-v) + 2 * |u| = -4 * u := by
  rw [abs_of_nonpos hu]; simp only [max_def]; split_ifs <;> linarith

lemma gLT (u v : ℝ) : 2 * (u - v) ≤ max 0 (max (-u) (-v)) + max (-u) (-v) + 2 * |u| := by
  have := le_abs_self u; simp only [max_def]; split_ifs <;> linarith

lemma gEQ (u v : ℝ) : u ≤ max 0 (max (-u) (-v)) + max (-u) (-v) + 2 * |u| := by
  have := le_abs_self u; simp only [max_def]; split_ifs <;> linarith

lemma gGT (u v : ℝ) : -4 * u ≤ max 0 (max (-u) (-v)) + max (-u) (-v) + 2 * |u| := by
  have := neg_abs_le u; simp only [max_def]; split_ifs <;> linarith

lemma eNonneg (u v : ℝ) : 0 ≤ max 0 (max (-u) (-v)) + max (-u) (-v) + 2 * |u| := by
  have := le_abs_self u; have := neg_abs_le u; simp only [max_def]; split_ifs <;> linarith

lemma eUpper (u v : ℝ) : max 0 (max (-u) (-v)) + max (-u) (-v) + 2 * |u| ≤ 4 * |u| + 2 * |v| := by
  have := le_abs_self u; have := neg_abs_le u
  have := le_abs_self v; have := neg_abs_le v
  simp only [max_def]; split_ifs <;> linarith

lemma absLin (p q : ℝ) (z : Pl) : |p * z 0 + q * z 1| ≤ (|p| + |q|) * (|z 0| + |z 1|) := by
  calc |p * z 0 + q * z 1| ≤ |p * z 0| + |q * z 1| := abs_add_le _ _
  _ = |p| * |z 0| + |q| * |z 1| := by rw [abs_mul, abs_mul]
  _ ≤ (|p| + |q|) * (|z 0| + |z 1|) := by
    nlinarith [abs_nonneg p, abs_nonneg q, abs_nonneg (z 0), abs_nonneg (z 1)]

/-! parameters -/

structure Prm where
  m : ℕ
  h : ℝ
  δ : ℝ
  η : ℝ
  κ : ℝ

variable (p : Prm)

def Prm.b : ℝ := p.h - p.δ
def Prm.a (i : Fin (p.m + p.m)) : ℝ := (((i : ℕ) : ℝ) - p.m) * p.h

noncomputable def Prm.A (i : Fin (p.m + p.m)) : Pl →L[ℝ] ℝ := lin (1 / p.b) (-(p.a i) / p.b)
noncomputable def Prm.B (i : Fin (p.m + p.m)) : Pl →L[ℝ] ℝ := lin (-1 / p.δ) ((p.a i + p.h) / p.δ)

noncomputable def Prm.T (i : Fin (p.m + p.m)) (z : Pl) : ℝ := max 0 (min (p.A i z) (p.B i z))
noncomputable def Prm.P (i : Fin (p.m + p.m)) (z : Pl) : ℝ := max 0 (max (-(p.A i z)) (-(p.B i z)))
noncomputable def Prm.Q (i : Fin (p.m + p.m)) (z : Pl) : ℝ := max (-(p.A i z)) (-(p.B i z))
noncomputable def Prm.e (i : Fin (p.m + p.m)) (z : Pl) : ℝ := p.P i z + p.Q i z + 2 * |p.A i z|
noncomputable def Prm.Y (z : Pl) : ℝ := ∑ i, p.T i z
noncomputable def Prm.E (z : Pl) : ℝ := ∑ i, p.e i z
noncomputable def Nf (z : Pl) : ℝ := |z 0| + |z 1|
noncomputable def Prm.D (z : Pl) : ℝ := max (z 1) 0 + p.η * p.E z + p.κ * Nf z

noncomputable def Prm.el (j i : Fin (p.m + p.m)) : Pl →L[ℝ] ℝ :=
  if j < i then (2 : ℝ) • (p.A j - p.B j) else if j = i then p.A j else (-4 : ℝ) • p.A j

noncomputable def Prm.sg (i : Fin (p.m + p.m)) : ℝ := if (i : ℕ) < p.m then -1 else 1

noncomputable def Prm.dl (i : Fin (p.m + p.m)) : Pl →L[ℝ] ℝ :=
  lin 0 1 + p.η • ∑ j, p.el j i + p.κ • lin (p.sg i) 1

def Prm.pt (i : Fin (p.m + p.m)) (r y : ℝ) : Pl := ![r * (p.a i + p.b * y), r]

structure Prm.Ok : Prop where
  hδ : 0 < p.δ
  hδh : p.δ < p.h
  hη : 0 < p.η
  hκ : 0 < p.κ

variable {p}

lemma Prm.Ok.hb (hp : p.Ok) : 0 < p.b := by unfold Prm.b; linarith [hp.hδh]
lemma Prm.Ok.hh (hp : p.Ok) : 0 < p.h := by linarith [hp.hδ, hp.hδh]

lemma A_pt (hp : p.Ok) (i j : Fin (p.m + p.m)) (r y : ℝ) :
    p.A j (p.pt i r y) = r * (p.a i - p.a j + p.b * y) / p.b := by
  have := hp.hb.ne'
  simp [Prm.A, Prm.pt]
  field_simp
  ring

lemma B_pt (hp : p.Ok) (i j : Fin (p.m + p.m)) (r y : ℝ) :
    p.B j (p.pt i r y) = r * (p.a j + p.h - p.a i - p.b * y) / p.δ := by
  have := hp.hδ.ne'
  simp [Prm.B, Prm.pt]
  field_simp
  ring

lemma a_sub (i j : Fin (p.m + p.m)) : p.a i - p.a j = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * p.h := by
  unfold Prm.a; ring

lemma cone_lt (hp : p.Ok) {i j : Fin (p.m + p.m)} (hji : j < i) {r y : ℝ} (hr : 0 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ p.A j (p.pt i r y) ∧ p.B j (p.pt i r y) ≤ 0 := by
  have hji' : (j : ℕ) + 1 ≤ (i : ℕ) := hji
  have hc : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hji'
  have hs := a_sub (p := p) i j
  have hh := hp.hh
  have hb := hp.hb
  have hk : p.h ≤ p.a i - p.a j := by rw [hs]; nlinarith
  have hb1 : p.b * y ≤ p.b := by nlinarith
  rw [A_pt hp, B_pt hp]
  constructor
  · apply div_nonneg _ hb.le
    apply mul_nonneg hr; nlinarith
  · apply div_nonpos_of_nonpos_of_nonneg _ hp.hδ.le
    apply mul_nonpos_of_nonneg_of_nonpos hr; nlinarith

lemma cone_gt (hp : p.Ok) {i j : Fin (p.m + p.m)} (hij : i < j) {r y : ℝ} (hr : 0 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    p.A j (p.pt i r y) ≤ 0 ∧ 0 ≤ p.B j (p.pt i r y) := by
  have hij' : (i : ℕ) + 1 ≤ (j : ℕ) := hij
  have hc : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij'
  have hs := a_sub (p := p) j i
  have hh := hp.hh
  have hb := hp.hb
  have hk : p.h ≤ p.a j - p.a i := by rw [hs]; nlinarith
  have hb1 : p.b * y ≤ p.b := by nlinarith
  have hbh : p.b ≤ p.h := by unfold Prm.b; linarith [hp.hδ]
  rw [A_pt hp, B_pt hp]
  constructor
  · apply div_nonpos_of_nonpos_of_nonneg _ hb.le
    apply mul_nonpos_of_nonneg_of_nonpos hr; nlinarith
  · apply div_nonneg _ hp.hδ.le
    apply mul_nonneg hr; nlinarith

lemma cone_eq (hp : p.Ok) (i : Fin (p.m + p.m)) {r y : ℝ} (hr : 0 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    p.A i (p.pt i r y) = r * y ∧ r * y ≤ p.B i (p.pt i r y) := by
  have hb := hp.hb
  have hδ := hp.hδ
  rw [A_pt hp, B_pt hp]
  constructor
  · field_simp; ring
  · rw [le_div_iff₀ hδ]
    have : p.h = p.b + p.δ := by unfold Prm.b; ring
    rw [this]
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hy1), mul_nonneg hr hy0]

lemma e_pt (hp : p.Ok) (i j : Fin (p.m + p.m)) {r y : ℝ} (hr : 0 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : p.e j (p.pt i r y) = p.el j i (p.pt i r y) := by
  unfold Prm.e Prm.P Prm.Q Prm.el
  split_ifs with h1 h2
  · obtain ⟨u, v⟩ := cone_lt hp h1 hr hy0 hy1
    rw [caseLT u v]; simp
  · subst h2
    obtain ⟨u, v⟩ := cone_eq hp j hr hy0 hy1
    rw [caseEQ (by rw [u]; positivity) (by rw [u]; exact v)]
  · have h3 : i < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    obtain ⟨u, v⟩ := cone_gt hp h3 hr hy0 hy1
    rw [caseGT u v]; simp

lemma e_ge (i j : Fin (p.m + p.m)) (z : Pl) : p.el j i z ≤ p.e j z := by
  unfold Prm.e Prm.P Prm.Q Prm.el
  split_ifs with h1 h2
  · have := gLT (p.A j z) (p.B j z); simpa using this
  · exact gEQ _ _
  · have := gGT (p.A j z) (p.B j z); simpa using this

lemma T_pt_ne (hp : p.Ok) {i j : Fin (p.m + p.m)} (hne : j ≠ i) {r y : ℝ} (hr : 0 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : p.T j (p.pt i r y) = 0 := by
  unfold Prm.T
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨_, v⟩ := cone_lt hp h hr hy0 hy1
    exact max_eq_left (min_le_right _ _ |>.trans v)
  · obtain ⟨u, _⟩ := cone_gt hp h hr hy0 hy1
    exact max_eq_left (min_le_left _ _ |>.trans u)

lemma Y_pt (hp : p.Ok) (i : Fin (p.m + p.m)) {r y : ℝ} (hr : 0 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : p.Y (p.pt i r y) = r * y := by
  unfold Prm.Y
  rw [Finset.sum_eq_single i (fun j _ hj => T_pt_ne hp hj hr hy0 hy1) (by simp)]
  unfold Prm.T
  obtain ⟨u, v⟩ := cone_eq hp i hr hy0 hy1
  rw [u, min_eq_left v, max_eq_right (by positivity)]

lemma sg_pt (hp : p.Ok) (i : Fin (p.m + p.m)) {r y : ℝ} (hr : 0 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |p.pt i r y 0| = p.sg i * p.pt i r y 0 := by
  have hh := hp.hh
  have hb := hp.hb
  have hbh : p.b ≤ p.h := by unfold Prm.b; linarith [hp.hδ]
  simp only [Prm.pt, Prm.sg, Matrix.cons_val_zero]
  split_ifs with h
  · have hc : ((i : ℕ) : ℝ) + 1 ≤ (p.m : ℝ) := by exact_mod_cast h
    have : p.a i + p.b * y ≤ 0 := by
      unfold Prm.a; nlinarith
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr this)]; ring
  · have hc : (p.m : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast not_lt.mp h
    have : 0 ≤ p.a i + p.b * y := by
      unfold Prm.a; nlinarith
    rw [abs_of_nonneg (mul_nonneg hr this)]; ring

lemma D_pt (hp : p.Ok) (i : Fin (p.m + p.m)) {r y : ℝ} (hr : 0 ≤ r)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : p.D (p.pt i r y) = p.dl i (p.pt i r y) := by
  unfold Prm.D Prm.dl Prm.E Nf
  rw [sg_pt hp i hr hy0 hy1]
  have h1 : p.pt i r y 1 = r := by simp [Prm.pt]
  rw [Finset.sum_congr rfl (fun j _ => e_pt hp i j hr hy0 hy1)]
  simp [h1, abs_of_nonneg hr, max_eq_left hr]

lemma dl_le (hp : p.Ok) (i : Fin (p.m + p.m)) (z : Pl) : p.dl i z ≤ p.D z := by
  unfold Prm.D Prm.dl Prm.E Nf
  have h1 : (∑ j, p.el j i z) ≤ ∑ j, p.e j z := Finset.sum_le_sum (fun j _ => e_ge i j z)
  have h2 : p.sg i * z 0 + z 1 ≤ |z 0| + |z 1| := by
    have := le_abs_self (z 1)
    unfold Prm.sg; split_ifs
    · have := neg_abs_le (z 0); linarith
    · have := le_abs_self (z 0); linarith
  have h3 : z 1 ≤ max (z 1) 0 := le_max_left _ _
  have hη := hp.hη.le
  have hκ := hp.hκ.le
  simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hη, mul_le_mul_of_nonneg_left h2 hκ]

lemma A_apply (hp : p.Ok) (j : Fin (p.m + p.m)) (z : Pl) :
    p.A j z = (z 0 - p.a j * z 1) / p.b := by
  have := hp.hb.ne'
  simp [Prm.A]; field_simp; ring

lemma B_apply (hp : p.Ok) (j : Fin (p.m + p.m)) (z : Pl) :
    p.B j z = ((p.a j + p.h) * z 1 - z 0) / p.δ := by
  have := hp.hδ.ne'
  simp [Prm.B]; field_simp; ring

lemma el_e0 (hp : p.Ok) (j i : Fin (p.m + p.m)) :
    p.el j i ![1, 0] = if j < i then 2 * (1 / p.b + 1 / p.δ) else if j = i then 1 / p.b else -4 / p.b := by
  have := hp.hb.ne'
  have := hp.hδ.ne'
  unfold Prm.el
  split_ifs <;> simp [Prm.A, Prm.B] <;> ring

lemma dl_e0 (hp : p.Ok) (i : Fin (p.m + p.m)) :
    p.dl i ![1, 0] = p.η * ∑ j, p.el j i ![1, 0] + p.κ * p.sg i := by
  simp [Prm.dl]

lemma dl_lt (hp : p.Ok) {i k : Fin (p.m + p.m)} (hik : i < k) :
    p.dl i ![1, 0] < p.dl k ![1, 0] := by
  rw [dl_e0 hp, dl_e0 hp]
  have hb1 : 0 < 1 / p.b := by have := hp.hb; positivity
  have hd1 : 0 < 1 / p.δ := by have := hp.hδ; positivity
  have hik' : (i : ℕ) < (k : ℕ) := hik
  have hs : (∑ j, p.el j i ![1, 0]) < ∑ j, p.el j k ![1, 0] := by
    apply Finset.sum_lt_sum
    · intro j _
      rw [el_e0 hp, el_e0 hp]
      have e4 : -4 / p.b = -4 * (1 / p.b) := by ring
      rw [e4]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;>
        simp only [Fin.lt_def, Fin.ext_iff] at * <;>
        first | linarith | (exfalso; omega)
    · refine ⟨k, Finset.mem_univ _, ?_⟩
      rw [el_e0 hp, el_e0 hp]
      have e4 : -4 / p.b = -4 * (1 / p.b) := by ring
      rw [e4]
      simp [not_lt.mpr hik.le, hik.ne']
      have : 0 < p.b⁻¹ := by have := hp.hb; positivity
      linarith
  have hsg : p.sg i ≤ p.sg k := by
    unfold Prm.sg; split_ifs <;> first | (exfalso; omega) | norm_num
  nlinarith [mul_lt_mul_of_pos_left hs hp.hη, mul_le_mul_of_nonneg_left hsg hp.hκ.le]

lemma dl_inj (hp : p.Ok) : Function.Injective p.dl := by
  intro i k hik
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := dl_lt hp h; rw [hik] at this; exact lt_irrefl _ this
  · have := dl_lt hp h; rw [hik] at this; exact lt_irrefl _ this

lemma P_sub (j : Fin (p.m + p.m)) : SubLin (p.P j) :=
  SubLin.max SubLin.zero (SubLin.max (SubLin.ofNegLin _) (SubLin.ofNegLin _))

lemma Q_sub (j : Fin (p.m + p.m)) : SubLin (p.Q j) :=
  SubLin.max (SubLin.ofNegLin _) (SubLin.ofNegLin _)

lemma e_sub (j : Fin (p.m + p.m)) : SubLin (p.e j) :=
  SubLin.add (SubLin.add (P_sub j) (Q_sub j)) (SubLin.cmul (by norm_num) (SubLin.ofAbs _))

lemma E_sub : SubLin p.E := SubLin.sum Finset.univ p.e e_sub

lemma coord_sub (k : Fin 2) : SubLin (fun z : Pl => z k) :=
  ⟨fun x y => by simp, fun t x _ => by simp⟩

lemma coord_abs_sub (k : Fin 2) : SubLin (fun z : Pl => |z k|) :=
  ⟨fun x y => by simpa using abs_add_le (x k) (y k),
   fun t x ht => by simp [abs_mul, abs_of_nonneg ht]⟩

lemma N_sub : SubLin Nf := SubLin.add (coord_abs_sub 0) (coord_abs_sub 1)

lemma seg_sub : SubLin (fun z : Pl => max (z 1) 0) := SubLin.max (coord_sub 1) SubLin.zero

lemma rem_sub (hp : p.Ok) : SubLin (fun z => p.η * p.E z + p.κ * Nf z) :=
  SubLin.add (SubLin.cmul hp.hη.le E_sub) (SubLin.cmul hp.hκ.le N_sub)

lemma D_sub (hp : p.Ok) : SubLin p.D :=
  SubLin.add (SubLin.add seg_sub (SubLin.cmul hp.hη.le E_sub)) (SubLin.cmul hp.hκ.le N_sub)

lemma e_nonneg (j : Fin (p.m + p.m)) (z : Pl) : 0 ≤ p.e j z := eNonneg _ _

lemma E_nonneg (z : Pl) : 0 ≤ p.E z := Finset.sum_nonneg (fun j _ => e_nonneg j z)

noncomputable def Prm.W (j : Fin (p.m + p.m)) : ℝ :=
  4 * (|1 / p.b| + |-(p.a j) / p.b|) + 2 * (|-1 / p.δ| + |(p.a j + p.h) / p.δ|)

noncomputable def Prm.Cw : ℝ := ∑ j, p.W j

lemma Cw_nonneg : 0 ≤ p.Cw := Finset.sum_nonneg (fun j _ => by unfold Prm.W; positivity)

lemma e_le (j : Fin (p.m + p.m)) (z : Pl) : p.e j z ≤ p.W j * Nf z := by
  have h1 := eUpper (p.A j z) (p.B j z)
  have h2 : |p.A j z| ≤ (|1 / p.b| + |-(p.a j) / p.b|) * Nf z := by
    unfold Prm.A Nf; rw [lin_apply]; exact absLin _ _ _
  have h3 : |p.B j z| ≤ (|-1 / p.δ| + |(p.a j + p.h) / p.δ|) * Nf z := by
    unfold Prm.B Nf; rw [lin_apply]; exact absLin _ _ _
  unfold Prm.e Prm.P Prm.Q Prm.W
  nlinarith

lemma E_le (z : Pl) : p.E z ≤ p.Cw * Nf z := by
  unfold Prm.E Prm.Cw
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => e_le j z)

lemma T_le (hp : p.Ok) (j : Fin (p.m + p.m)) (z : Pl) : p.T j z ≤ max (z 1) 0 := by
  have hb := hp.hb
  have hδ := hp.hδ
  unfold Prm.T
  rw [A_apply hp, B_apply hp]
  apply max_le (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  by_cases hc : z 0 ≤ p.a j * z 1 + p.b * z 1
  · refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ hb]; linarith
  · refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hδ]
    have : p.h = p.b + p.δ := by unfold Prm.b; ring
    rw [this]; push_neg at hc; nlinarith

lemma T_pos (hp : p.Ok) {j : Fin (p.m + p.m)} {z : Pl} (h : 0 < p.T j z) :
    p.a j * z 1 < z 0 ∧ z 0 < (p.a j + p.h) * z 1 := by
  unfold Prm.T at h
  rw [lt_max_iff] at h
  rcases h with h | h
  · exact absurd h (lt_irrefl _)
  rw [lt_min_iff, A_apply hp, B_apply hp] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := (div_pos_iff_of_pos_right hp.hb).mp h1
  have h2' := (div_pos_iff_of_pos_right hp.hδ).mp h2
  constructor <;> linarith

lemma T_unique (hp : p.Ok) {j k : Fin (p.m + p.m)} {z : Pl} (hj : 0 < p.T j z)
    (hk : 0 < p.T k z) : j = k := by
  obtain ⟨j1, j2⟩ := T_pos hp hj
  obtain ⟨k1, k2⟩ := T_pos hp hk
  have hh := hp.hh
  have hz : 0 < z 1 := by nlinarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (j : ℕ) + 1 ≤ (k : ℕ) := h
    have hc : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h'
    have hs := a_sub (p := p) k j
    have : p.a j + p.h ≤ p.a k := by rw [← sub_nonneg] at hc ⊢; nlinarith
    nlinarith
  · have h' : (k : ℕ) + 1 ≤ (j : ℕ) := h
    have hc : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h'
    have hs := a_sub (p := p) j k
    have : p.a k + p.h ≤ p.a j := by rw [← sub_nonneg] at hc ⊢; nlinarith
    nlinarith

lemma T_nonneg (j : Fin (p.m + p.m)) (z : Pl) : 0 ≤ p.T j z := le_max_left _ _

lemma Y_nonneg (z : Pl) : 0 ≤ p.Y z := Finset.sum_nonneg (fun j _ => T_nonneg j z)

lemma Y_le (hp : p.Ok) (z : Pl) : p.Y z ≤ max (z 1) 0 := by
  by_cases hall : ∀ j, p.T j z = 0
  · unfold Prm.Y; rw [Finset.sum_eq_zero (fun j _ => hall j)]; exact le_max_right _ _
  · push_neg at hall
    obtain ⟨j, hj⟩ := hall
    have hjpos : 0 < p.T j z := lt_of_le_of_ne (T_nonneg j z) (Ne.symm hj)
    unfold Prm.Y
    rw [Finset.sum_eq_single j ?_ (by simp)]
    · exact T_le hp j z
    · intro k _ hk
      by_contra hk0
      have hkpos : 0 < p.T k z := lt_of_le_of_ne (T_nonneg k z) (Ne.symm hk0)
      exact hk (T_unique hp hkpos hjpos)

lemma T_hp (j : Fin (p.m + p.m)) (t : ℝ) (x : Pl) (ht : 0 ≤ t) : p.T j (t • x) = t * p.T j x := by
  unfold Prm.T
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_max_of_nonneg _ _ ht, mul_zero,
    mul_min_of_nonneg _ _ ht]

lemma Y_hp (t : ℝ) (x : Pl) (ht : 0 ≤ t) : p.Y (t • x) = t * p.Y x := by
  unfold Prm.Y; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => T_hp j t x ht)

lemma Y_cont : Continuous p.Y := by
  unfold Prm.Y Prm.T
  fun_prop

lemma D_cont : Continuous p.D := by
  unfold Prm.D Prm.E Prm.e Prm.P Prm.Q Nf
  fun_prop

lemma T_def (j : Fin (p.m + p.m)) (z : Pl) : p.T j z = p.P j z - p.Q j z := tPQ _ _

lemma T_defect (j : Fin (p.m + p.m)) (x y : Pl) :
    |p.T j (x + y) - p.T j x - p.T j y| ≤ p.e j x + p.e j y - p.e j (x + y) := by
  rw [T_def, T_def, T_def]
  have h1 := (P_sub (p := p) j).sub x y
  have h2 := (Q_sub (p := p) j).sub x y
  have h3 := (SubLin.ofAbs (p.A j)).sub x y
  unfold Prm.e
  rw [abs_le]; constructor <;> linarith

lemma Y_defect (hp : p.Ok) (x y : Pl) :
    |p.Y (x + y) - p.Y x - p.Y y| ≤ (1 / p.η) * (p.D x + p.D y - p.D (x + y)) := by
  have hY : p.Y (x + y) - p.Y x - p.Y y = ∑ j, (p.T j (x + y) - p.T j x - p.T j y) := by
    unfold Prm.Y; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hE : p.E x + p.E y - p.E (x + y) = ∑ j, (p.e j x + p.e j y - p.e j (x + y)) := by
    unfold Prm.E; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : |p.Y (x + y) - p.Y x - p.Y y| ≤ p.E x + p.E y - p.E (x + y) := by
    rw [hY, hE]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => T_defect j x y))
  have h2 := seg_sub.sub x y
  have h3 := N_sub.sub x y
  have hη := hp.hη
  have h4 : p.η * (p.E x + p.E y - p.E (x + y)) ≤ p.D x + p.D y - p.D (x + y) := by
    unfold Prm.D
    nlinarith [mul_le_mul_of_nonneg_left h3 hp.hκ.le]
  calc |p.Y (x + y) - p.Y x - p.Y y| ≤ p.E x + p.E y - p.E (x + y) := h1
  _ = (1 / p.η) * (p.η * (p.E x + p.E y - p.E (x + y))) := by field_simp
  _ ≤ (1 / p.η) * (p.D x + p.D y - p.D (x + y)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)

lemma D_upper (hp : p.Ok) (z : Pl) : p.D z ≤ max (z 1) 0 + (p.η * p.Cw + p.κ) * Nf z := by
  unfold Prm.D
  have := mul_le_mul_of_nonneg_left (E_le (p := p) z) hp.hη.le
  nlinarith

lemma D_thick (hp : p.Ok) (z : Pl) : p.κ * (|z 0| + |z 1|) ≤ p.D z := by
  unfold Prm.D Nf
  have := mul_nonneg hp.hη.le (E_nonneg (p := p) z)
  have := le_max_right (z 1) 0
  linarith

lemma D_ge_seg (hp : p.Ok) (z : Pl) : max (z 1) 0 ≤ p.D z := by
  unfold Prm.D Nf
  have := mul_nonneg hp.hη.le (E_nonneg (p := p) z)
  have := mul_nonneg hp.hκ.le (add_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1)))
  linarith

lemma interval_disj (hp : p.Ok) {i j : Fin (p.m + p.m)} (hne : i ≠ j) :
    Disjoint ((fun y => p.a i + p.b * y) '' Set.Ioo 0 1) ((fun y => p.a j + p.b * y) '' Set.Ioo 0 1) := by
  have hb := hp.hb
  have hbh : p.b ≤ p.h := by unfold Prm.b; linarith [hp.hδ]
  rw [Set.disjoint_left]
  rintro x ⟨y, ⟨hy0, hy1⟩, rfl⟩ ⟨y', ⟨hy0', hy1'⟩, hxy⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (i : ℕ) + 1 ≤ (j : ℕ) := h
    have hc : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h'
    have hs := a_sub (p := p) j i
    have : p.a i + p.h ≤ p.a j := by rw [← sub_nonneg] at hc ⊢; nlinarith [hp.hh]
    nlinarith
  · have h' : (j : ℕ) + 1 ≤ (i : ℕ) := h
    have hc : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h'
    have hs := a_sub (p := p) i j
    have : p.a j + p.h ≤ p.a i := by rw [← sub_nonneg] at hc ⊢; nlinarith [hp.hh]
    nlinarith

end SsFoldPL

namespace SsFoldGlue

open SsFoldPL

lemma density_eq (x : ℝ) :
    Conjectures.Bsd.ErUpperMegaA.HeckeWeil.Win.Phys.density x = SsFoldAux.dens x := rfl

lemma build (p : Prm) (hp : p.Ok) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : p.h = ε / 12)
    (hδ : p.δ = ε / 4 * p.h) (hm : 96 / ε ^ 2 ≤ p.m) (hmpos : 0 < p.m)
    (hη : p.η * p.Cw ≤ ε / 2) (hκ : p.κ = ε / 2) :
    ∃ F : Conjectures.Bsd.BridgeUpperMega.V2.FoldV2,
      0 < F.n ∧
      (∀ i : Fin F.n, 0 < (F.chart i).b) ∧
      1 - ε ≤ ∑ i : Fin F.n, F.mass i ∧
      (∀ z : Conjectures.Bsd.BridgeUpperMega.V2.PlaneV2,
        F.D z ≤ Conjectures.Bsd.BridgeUpperMega.V2.segV2 z + ε * (|z 0| + |z 1|)) := by
  have hb := hp.hb
  have hh0 := hp.hh
  have hbh : p.b ≤ p.h := by unfold Prm.b; linarith [hp.hδ]
  have hbv : p.b = (1 - ε / 4) * p.h := by unfold Prm.b; rw [hδ]; ring
  have hrem : (fun z => p.D z - Conjectures.Bsd.BridgeUpperMega.V2.segV2 z)
      = fun z => p.η * p.E z + p.κ * Nf z := by
    funext z
    unfold Prm.D Conjectures.Bsd.BridgeUpperMega.V2.segV2
    ring
  refine ⟨Conjectures.Bsd.BridgeUpperMega.V2.FoldV2.mk p.D p.Y
      ⟨⟨D_cont, (D_sub hp).hp⟩, (D_sub hp).convex,
        ⟨p.κ, hp.hκ, D_thick hp⟩, D_ge_seg hp, by rw [hrem]; exact (rem_sub hp).convex⟩
      ⟨Y_cont, fun t x ht => Y_hp t x ht⟩
      Y_nonneg
      (Y_le hp)
      (1 / p.η)
      (by have := hp.hη; positivity)
      (Y_defect hp)
      (p.m + p.m)
      (fun i => ⟨p.a i, p.b, hb.ne'⟩)
      (fun i j hij => interval_disj hp hij)
      p.dl
      (dl_inj hp)
      (dl_le hp)
      (fun i r y hr hy => D_pt hp i hr hy.1 hy.2)
      (fun i r y hr hy => Y_pt hp i hr hy.1 hy.2)
      (fun i => p.b * SsFoldAux.dens (|((i : ℕ) : ℝ) - p.m| * p.h + p.h))
      (fun i => mul_nonneg hb.le (SsFoldAux.dens_nonneg _))
      ?_, ?_, ?_, ?_, ?_⟩
  · intro i y hy
    show p.b * SsFoldAux.dens (|((i : ℕ) : ℝ) - p.m| * p.h + p.h) ≤
      |p.b| * SsFoldAux.dens (p.a i + p.b * y)
    rw [abs_of_pos hb]
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply SsFoldAux.dens_anti
    have k1 : (((i : ℕ) : ℝ) - p.m) * p.h ≤ |((i : ℕ) : ℝ) - p.m| * p.h :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hh0.le
    have k2 : -(|((i : ℕ) : ℝ) - p.m| * p.h) ≤ (((i : ℕ) : ℝ) - p.m) * p.h := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le (((i : ℕ) : ℝ) - p.m)) hh0.le
      linarith
    have k3 : 0 ≤ p.b * y := mul_nonneg hb.le hy.1
    have k4 : p.b * y ≤ p.b := by nlinarith [hy.2]
    apply sq_le_sq'
    · unfold Prm.a; linarith
    · unfold Prm.a; linarith
  · show 0 < p.m + p.m; omega
  · intro i; exact hb
  · have := SsFoldAux.mass_sum ε hε hε1 p.m p.h p.b hh hbv hm
    exact this
  · intro z
    have h1 := D_upper hp z
    have hN : 0 ≤ Nf z := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h2 : (p.η * p.Cw + p.κ) * Nf z ≤ ε * Nf z := by
      apply mul_le_mul_of_nonneg_right _ hN; rw [hκ]; linarith
    show p.D z ≤ max (z 1) 0 + ε * (|z 0| + |z 1|)
    unfold Nf at h1 h2
    linarith

end SsFoldGlue

end Conjectures.Bsd.UpperSsHwFoldCoverV2Aux

theorem Conjectures.Bsd.UpperSsHwFoldCoverV2 : (Conjectures.Bsd.UpperSweetSpotV1.SweetFoldCoverV2) := by
  show Conjectures.Bsd.BridgeUpperMega.V2.HeckeWeilFoldedCellCoverV2
  intro ε hε
  have hε'0 : 0 < min ε 1 := lt_min hε one_pos
  have hε'1 : min ε 1 ≤ 1 := min_le_right _ _
  have hε'ε : min ε 1 ≤ ε := min_le_left _ _
  generalize hE : min ε 1 = e at hε'0 hε'1 hε'ε
  obtain ⟨m, hm, hmpos⟩ : ∃ m : ℕ, 96 / e ^ 2 ≤ m ∧ 0 < m :=
    ⟨⌈96 / e ^ 2⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (96 / e ^ 2)], by omega⟩
  let p0 : Conjectures.Bsd.UpperSsHwFoldCoverV2Aux.SsFoldPL.Prm := ⟨m, e / 12, e / 4 * (e / 12), 0, 0⟩
  have hC := Conjectures.Bsd.UpperSsHwFoldCoverV2Aux.SsFoldPL.Cw_nonneg (p := p0)
  generalize hCw : p0.Cw = C at hC
  let p : Conjectures.Bsd.UpperSsHwFoldCoverV2Aux.SsFoldPL.Prm :=
    ⟨m, e / 12, e / 4 * (e / 12), e / (2 * (C + 1)), e / 2⟩
  have hpC : p.Cw = C := hCw
  have hp : p.Ok := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 0 < e / 4 * (e / 12); positivity
    · show e / 4 * (e / 12) < e / 12; nlinarith
    · show 0 < e / (2 * (C + 1)); positivity
    · show 0 < e / 2; positivity
  obtain ⟨F, h1, h2, h3, h4⟩ := Conjectures.Bsd.UpperSsHwFoldCoverV2Aux.SsFoldGlue.build p hp e hε'0 hε'1
    rfl rfl hm hmpos (by
      rw [hpC]
      show e / (2 * (C + 1)) * C ≤ e / 2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith) rfl
  refine ⟨F, h1, h2, by linarith, fun z => ?_⟩
  have := h4 z
  have hN : 0 ≤ |z 0| + |z 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hε'ε hN]
