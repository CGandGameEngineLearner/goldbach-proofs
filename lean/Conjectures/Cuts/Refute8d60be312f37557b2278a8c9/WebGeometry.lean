import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Registers

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.G.Ops -/
noncomputable section FromHWGOps

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology unitInterval

variable {F : Frame} {A B C D : F} {W : Web F}

namespace Web

lemma act_isometry (W : Web F) (g : (Frame.Gate _ A B)) : Isometry (W.act g) :=
  Isometry.of_dist_eq (W.dist_act g)

lemma act_eq_iff (g : (Frame.Gate _ A B)) (x : W A) (y : W B) :
    (Web.act _ g x) = y ↔ x = (Web.act _ (Frame.inv _ g) y) :=
  ⟨fun h => h ▸ (inv_act g x).symm, fun h => h ▸ act_inv g y⟩

lemma inv_act_eq_iff (g : (Frame.Gate _ A B)) (y : W B) (x : W A) :
    (Web.act _ (Frame.inv _ g) y) = x ↔ y = (Web.act _ g x) := by
  rw [act_eq_iff, F.inv_inv]

@[simp] lemma inv_assoc_act (x : W A) (y : W B) (z : W C) :
    (Web.act _ (Frame.inv _ (F.assoc A B C)) (((Web.ten _ x (Web.ten _ y z))))) = (Web.ten _ (((Web.ten _ x y))) z) := by
  rw [inv_act_eq_iff, act_assoc]

lemma inv_unitor_act (x : W A) :
    (Web.act _ (Frame.inv _ (F.unitor A)) x) = (Web.ten _ x 0) := by
  rw [inv_act_eq_iff, act_unitor]

@[simp] lemma act_shuffle (x : W A) (y : W B) (z : W C) (t : W D) :
    (Web.act _ (F.shuffle A B C D) (((Web.ten _ (((Web.ten _ x y))) (Web.ten _ z t))))) = (Web.ten _ (((Web.ten _ x z))) (Web.ten _ y t)) := by
  simp [Frame.shuffle]

lemma dist_ten_comm (x x' : W A) (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) = dist ((Web.ten _ y x)) ((Web.ten _ y' x')) := by
  rw [← W.dist_act (F.swap A B), act_swap, act_swap]

@[simp] lemma dist_ten_l (x : W A) (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x y')) = dist y y' := by rw [dist_ten_comm, dist_ten_r]

lemma isometry_ten_l (x : W A) : Isometry (fun y : W B => (Web.ten _ x y)) :=
  Isometry.of_dist_eq (dist_ten_l x)

lemma isometry_ten_r (y : W B) : Isometry (fun x : W A => (Web.ten _ x y)) :=
  Isometry.of_dist_eq (fun _ _ => dist_ten_r ..)

lemma size_ten_comm (x : W A) (y : W B) : size ((Web.ten _ x y)) = size ((Web.ten _ y x)) := by
  rw [← W.size_act (F.swap A B), act_swap]

@[simp] lemma size_ten_zero (x : W A) (B : F) : size ((Web.ten _ x (W.o B))) = size x := by
  rw [size, ← W.ten_zero A B, dist_ten_r]; rfl

@[simp] lemma size_zero_ten (A : F) (x : W B) : size ((Web.ten _ (W.o A) x)) = size x := by
  rw [size_ten_comm, size_ten_zero]

lemma dist_ten_le (x x' : W A) (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ≤ dist x x' + dist y y' := by
  simpa using dist_triangle ((Web.ten _ x y)) ((Web.ten _ x' y)) ((Web.ten _ x' y'))

lemma size_ten_le (x : W A) (y : W B) : size ((Web.ten _ x y)) ≤ size x + size y := by
  simpa [size] using dist_ten_le x 0 y 0

lemma continuous_act (W : Web F) (g : (Frame.Gate _ A B)) : Continuous (W.act g) :=
  (W.act_isometry g).continuous

lemma continuous_ten :
    Continuous (fun p : W A × W B => (Web.ten _ p.1 p.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_ten_le ..) ?_
  have h : Continuous (fun q : W A × W B => dist q.1 p.1 + dist q.2 p.2) := by fun_prop
  simpa using h.tendsto p

lemma tendsto_gten {α : Type*} {l : Filter α} {x : α → W A} {a}
    {y : α → W B} {b} (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun t => (Web.ten _ (x t) (y t))) l (𝓝 ((Web.ten _ a b))) :=
  tendsto_op W.ten continuous_ten hx hy

lemma tendsto_gact {α : Type*} {l : Filter α} {x : α → W A} {a}
    (hx : Tendsto x l (𝓝 a)) (g : (Frame.Gate _ A B)) :
    Tendsto (fun t => (Web.act _ g (x t))) l (𝓝 ((Web.act _ g a))) :=
  ((W.continuous_act g).tendsto a).comp hx

lemma continuous_gten {α : Type*} [TopologicalSpace α]
    {x : α → W A} {y : α → W B} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => (Web.ten _ (x t) (y t))) :=
  continuous_op W.ten continuous_ten hx hy

@[simp] lemma pair_act (g : (Frame.Gate _ A B)) (x y : W A) :
    pair ((Web.act _ g x)) ((Web.act _ g y)) = pair x y := by simp [pair]

lemma act_chord [CompleteCat W] (g : (Frame.Gate _ A B)) (x y : W A) (t : I) :
    (Web.act _ g (chord x y t)) = chord ((Web.act _ g x)) ((Web.act _ g y)) t := by
  apply eq_chord
  · rw [dist_act, dist_chord_left, dist_act]
  · rw [dist_act, dist_chord_right, dist_act]

end Web

@[simp] lemma center_zero : Center (0 : W A) := by simp [Center]

lemma isClosed_center : IsClosed {x : W A | Center x} :=
  isClosed_eq ((Web.continuous_gten continuous_id continuous_id).size.pow 2)
    (continuous_const.mul (continuous_id.size.pow 2))

@[simp] lemma center_act (g : (Frame.Gate _ A B)) (x : W A) :
    Center ((Web.act _ g x)) ↔ Center x := by
  unfold Center
  rw [← W.act_par, Web.size_act, Web.size_act]

lemma Center.act {x : W A} (hx : Center x) (g : (Frame.Gate _ A B)) :
    Center ((Web.act _ g x)) :=
  (center_act ..).mpr hx

@[simp] lemma center_ten_zero (x : W A) (B : F) :
    Center ((Web.ten _ x (0 : W B))) ↔ Center x := by
  unfold Center
  rw [← W.size_act (F.shuffle ..), Web.act_shuffle, Web.ten_zero]
  simp

lemma center_ten_comm (x : W A) (y : W B) :
    Center ((Web.ten _ x y)) ↔ Center ((Web.ten _ y x)) := by
  rw [← center_act (F.swap A B), Web.act_swap]

@[simp] lemma center_zero_ten (A : F) (x : W B) :
    Center ((Web.ten _ (0 : W A) x)) ↔ Center x := by rw [center_ten_comm, center_ten_zero]

end Conjectures.Bsd.SeedC03.HeckeWeil.G

alias Filter.Tendsto.gten := Conjectures.Bsd.SeedC03.HeckeWeil.G.Web.tendsto_gten
alias Filter.Tendsto.gact := Conjectures.Bsd.SeedC03.HeckeWeil.G.Web.tendsto_gact
alias Continuous.gten := Conjectures.Bsd.SeedC03.HeckeWeil.G.Web.continuous_gten

end
end
end FromHWGOps

/- HW.G.Power -/
noncomputable section FromHWGPower

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

variable {F : Frame} {A : F}

abbrev powReg (A : F) : ℕ → F
  | 0 => F.unit
  | n + 1 => (Frame.box _ A (powReg A n))

variable {W : Web F}

def powPt (x : W A) : (n : ℕ) → W (powReg A n)
  | 0 => 0
  | n + 1 => (Web.ten _ x (powPt x n))

@[simp] theorem powPt_zero (x : W A) : powPt x 0 = 0 := rfl

theorem powPt_succ (x : W A) (n : ℕ) : powPt x (n + 1) = (Web.ten _ x (powPt x n)) := rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGPower

/- HW.G.Box -/
noncomputable section FromHWGBox

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped unitInterval

structure Fraction {X : Type*} [MetricSpace X] (x y : X) (t : I) (z : X) : Prop where
  left : dist z x ≤ t * dist x y
  right : dist z y ≤ (1 - (t : ℝ)) * dist x y

section
variable {X : Type*} [MetricSpace X] {x y z : X} {t : I}

def Short (x y : X) : Prop := ∃ z, Fraction x y halfTime z

lemma Fraction.map {Y : Type*} [MetricSpace Y] {f : X → Y} (h : Fraction x y t z)
    (hf : Isometry f) : Fraction (f x) (f y) t (f z) := by
  constructor
  · simpa only [hf.dist_eq] using h.left
  · simpa only [hf.dist_eq] using h.right

lemma Fraction.symm (h : Fraction x y t z) : Fraction y x (unitInterval.symm t) z := by
  constructor
  · rw [dist_comm y]; exact h.right
  · rw [unitInterval.coe_symm_eq, sub_sub_cancel, dist_comm y]; exact h.left

lemma Short.symm (h : Short x y) : Short y x := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by simpa using hz.symm⟩

lemma Short.map {Y : Type*} [MetricSpace Y] {f : X → Y} (h : Short x y)
    (hf : Isometry f) : Short (f x) (f y) :=
  h.elim fun _ hz => ⟨_, hz.map hf⟩

lemma Short.refl (x : X) : Short x x := ⟨x, by constructor <;> simp⟩

variable [Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.Space X]

lemma Fraction.eq (h : Fraction x y t z) : z = chord x y t := eq_chord h.left h.right

lemma fraction_chord (x y : X) (t : I) : Fraction x y t (chord x y t) :=
  ⟨(dist_chord_left ..).le, (dist_chord_right ..).le⟩

lemma short (x y : X) : Short x y := ⟨_, fraction_chord ..⟩
end

open Web

variable {F : Frame} {A B C : F} {W : Web F}

section
variable [Curved W]

lemma Curved.cross_le (x y z w : W A) : cross x y z w ≤ dist x y * dist z w := by
  obtain ⟨X, c, f, h⟩ := Curved.ambient (W := W) A
  simpa only [cross, h.dist_eq] using AR.cross_le (f x) (f y) (f z) (f w)

lemma Fraction.cn {x y z : W A} {t} (h : Fraction x y t z) (w : W A) :
    dist w z ^ 2 ≤
      (1 - (t : ℝ)) * dist w x ^ 2 + t * dist w y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  obtain ⟨X, c, f, hf⟩ := Curved.ambient (W := W) A
  simpa only [← (h.map hf).eq, hf.dist_eq] using AR.cn (f x) (f y) t (f w)

variable {x x' : W A} {y y' : W B} {m : W A} {n : W B} {t : I}

private lemma frac_ten_aux (hx : Fraction x x' t m) (hy : Fraction y y' t n) :
    dist ((Web.ten _ m n)) ((Web.ten _ x y)) ≤ t * dist ((Web.ten _ x y)) ((Web.ten _ x' y')) := by
  have h₀ := (hy.map (isometry_ten_l x)).cn ((Web.ten _ x y))
  have h₁ := (hy.map (isometry_ten_l x')).cn ((Web.ten _ x y))
  have h₂ := (hx.map (isometry_ten_r n)).cn ((Web.ten _ x y))
  simp only [dist_self, dist_ten_l, dist_ten_r] at h₀ h₁ h₂
  rw [dist_comm]
  have ht := unitInterval.nonneg t
  have hu := unitInterval.one_minus_nonneg t
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination (1 - (t : ℝ)) * h₀ + (t : ℝ) * h₁ + h₂

lemma Fraction.ten (hx : Fraction x x' t m) (hy : Fraction y y' t n) :
    Fraction ((Web.ten _ x y)) ((Web.ten _ x' y')) t ((Web.ten _ m n)) := by
  refine ⟨frac_ten_aux hx hy, ?_⟩
  rw [dist_comm ((Web.ten _ x y))]
  exact frac_ten_aux hx.symm hy.symm

lemma Short.ten (hx : Short x x') (hy : Short y y') : Short ((Web.ten _ x y)) ((Web.ten _ x' y')) :=
  hx.elim fun _ hx => hy.elim fun _ hy => ⟨_, hx.ten hy⟩

lemma Short.box (hx : Short x x') (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 + dist ((Web.ten _ x y')) ((Web.ten _ x' y)) ^ 2 =
      2 * dist x x' ^ 2 + 2 * dist y y' ^ 2 := by
  apply le_antisymm
  · have h := Curved.cross_le ((Web.ten _ x y)) ((Web.ten _ x y')) ((Web.ten _ x' y)) ((Web.ten _ x' y'))
    simp only [cross, dist_ten_l, dist_ten_r] at h
    linarith
  · obtain ⟨m, hm⟩ := hx
    have h₀ := (hm.map (isometry_ten_r y')).cn ((Web.ten _ x y))
    have h₁ := (hm.map (isometry_ten_r y')).cn ((Web.ten _ x' y))
    have h₂ := (hm.map (isometry_ten_r y)).cn ((Web.ten _ m y'))
    simp only [dist_ten_l, dist_ten_r, coe_halfTime] at h₀ h₁ h₂
    rw [dist_comm ((Web.ten _ x' y)) ((Web.ten _ x y'))] at h₁
    rw [dist_comm y', dist_comm ((Web.ten _ m y')), dist_comm ((Web.ten _ m y'))] at h₂
    linarith

end

def coupling (x x' : W A) (y y' : W B) : ℝ :=
  dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 - dist x x' ^ 2 - dist y y' ^ 2

lemma coupling_comm (x x' : W A) (y y' : W B) :
    coupling x x' y y' = coupling y y' x x' := by
  rw [coupling, coupling, dist_ten_comm]
  ring

lemma dist_sq_ten (x x' : W A) (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + coupling x x' y y' := by
  rw [coupling]; ring

lemma coupling_le (x x' : W A) (y y' : W B) :
    coupling x x' y y' ≤ 2 * dist x x' * dist y y' := by
  rw [coupling]
  linear_combination pow_le_pow_left₀ dist_nonneg (dist_ten_le x x' y y') 2

variable [Curved W] {x x' : W A} {y y' : W B}

lemma Short.abs_coupling (hx : Short x x') (y y' : W B) :
    |coupling x x' y y'| ≤ 2 * dist x x' * dist y y' := by
  refine abs_le.mpr ⟨?_, coupling_le ..⟩
  have h := coupling_le x x' y' y
  rw [coupling, dist_comm y'] at h
  rw [coupling]
  linarith [hx.box y y']

lemma Short.couple_ten (hx : Short x x') (hy : Short y y') (z z' : W C) :
    coupling ((Web.ten _ x y)) ((Web.ten _ x' y')) z z' =
      coupling x x' z z' + coupling y y' z z' := by
  have h₀ := hx.box ((Web.ten _ y z)) ((Web.ten _ y' z'))
  have h₁ := hy.box ((Web.ten _ x z)) ((Web.ten _ x' z'))
  have h₂ := (hx.ten hy.symm).box z z'
  let g := (Frame.seq _ (Frame.inv _ (F.assoc B A C)) (Frame.par _ (F.swap B A) (F.id C)))
  rw [← W.dist_act g, ← W.dist_act g ((Web.ten _ y (Web.ten _ x' z')))] at h₁
  simp only [g, act_seq, inv_assoc_act, act_par, act_swap, act_id] at h₁
  rw [dist_comm ((Web.ten _ (((Web.ten _ x' y))) z'))] at h₁
  rw [← W.dist_act (Frame.inv _ (F.assoc A B C)),
      ← W.dist_act (Frame.inv _ (F.assoc A B C)) ((Web.ten _ x (Web.ten _ y' z')))] at h₀
  simp only [inv_assoc_act] at h₀
  unfold coupling
  linarith [hx.box y y']

lemma Short.pow (hx : Short x x') (n : ℕ) : Short (powPt x n) (powPt x' n) := by
  induction n with
  | zero => exact Short.refl _
  | succ n ih => exact hx.ten ih

lemma Short.couple_pow (hx : Short x x') (n : ℕ) (y y' : W B) :
    coupling (powPt x n) (powPt x' n) y y' = n * coupling x x' y y' := by
  induction n with
  | zero => simp [coupling]
  | succ n ih =>
    rw [powPt_succ, powPt_succ, hx.couple_ten (hx.pow _), ih, Nat.cast_succ]
    ring

lemma Short.dist_sq_pow (hx : Short x x') (n : ℕ) :
    dist (powPt x n) (powPt x' n) ^ 2 =
      n * dist x x' ^ 2 + n * ((n : ℝ) - 1) * coupling x x' x x' / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, powPt_succ, dist_sq_ten, ih, coupling_comm x _ (powPt ..),
      hx.couple_pow, Nat.cast_succ]
    ring

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGBox

/- HW.G.Drift -/
noncomputable section FromHWGDrift

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped unitInterval Topology

variable {F : Frame} {A B : F} {W : Web F} {x x' : W A}

@[simp] lemma zero_powPt (n : ℕ) : powPt (0 : W A) n = 0 := by
  induction n <;> simp [*, powPt_succ]

def drift (x x' : W A) : ℝ := √(coupling x x' x x' / 2)

lemma drift_nonneg (x x' : W A) : 0 ≤ drift x x' := Real.sqrt_nonneg _

lemma drift_le (x x' : W A) : drift x x' ≤ dist x x' := by
  rw [drift, Real.sqrt_le_iff]
  refine ⟨dist_nonneg, ?_⟩
  linarith [coupling_le x x' x x']

lemma drift_comm (x x' : W A) : drift x x' = drift x' x := by
  unfold drift coupling
  rw [dist_comm, dist_comm x]

@[simp] lemma drift_self (x : W A) : drift x x = 0 := by simp [drift, coupling]

lemma center_iff_coupling : Center x ↔ coupling x 0 x 0 = 0 := by
  rw [Center, coupling, ten_zero, dist_origin, dist_origin]
  constructor <;> intro h <;> linarith

lemma Center.drift_zero (hx : Center x) : drift x 0 = 0 := by
  simp [drift, center_iff_coupling.mp hx]

variable [Curved W]

lemma Short.tendsto_sq (h : Short x x') :
    Tendsto (fun n => (dist (powPt x n) (powPt x' n) / n) ^ 2)
      atTop (𝓝 (coupling x x' x x' / 2)) := by
  let c := coupling x x' x x' / 2
  have : Tendsto (fun n : ℕ => c + (dist x x' ^ 2 - c) / n) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_pow, h.dist_sq_pow]
  unfold c
  field_simp
  ring

lemma Short.tendsto_drift (h : Short x x') :
    Tendsto (fun n => dist (powPt x n) (powPt x' n) / n) atTop (𝓝 (drift x x')) := by
  refine h.tendsto_sq.sqrt.congr fun n => Real.sqrt_sq (by positivity)

lemma Short.drift_sq (h : Short x x') : drift x x' ^ 2 = coupling x x' x x' / 2 :=
  tendsto_nhds_unique (h.tendsto_drift.pow 2) h.tendsto_sq

lemma Short.coupling_bound (h : Short x x') (y y' : W B) :
    |coupling x x' y y'| ≤ 2 * drift x x' * dist y y' := by
  apply ge_of_tendsto ((h.tendsto_drift.const_mul 2).mul_const (dist y y'))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have a := (h.pow n).abs_coupling y y'
  rw [h.couple_pow, abs_mul, Nat.abs_cast] at a
  field_simp
  linarith

lemma Short.dist_sq_ten_of_drift (h : Short x x') (hd : drift x x' = 0)
    (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have : coupling x x' y y' = 0 := by simpa [hd] using h.coupling_bound y y'
  rw [dist_sq_ten, this, add_zero]

lemma Short.center (h : Short x 0) (hd : drift x 0 = 0) : Center x := by
  rw [center_iff_coupling]
  linarith [h.drift_sq, congrArg (· ^ 2) hd]

lemma Short.tendsto_size (h : Short x 0) :
    Tendsto (fun n => size (powPt x n) / n) atTop (𝓝 (drift x 0)) := by
  simpa [dist_origin] using h.tendsto_drift

lemma Short.drift_triangle {y : W A} (h : Short x x') (h₁ : Short x y) (h₂ : Short y x') :
    drift x x' ≤ drift x y + drift y x' := by
  refine le_of_tendsto_of_tendsto' h.tendsto_drift (h₁.tendsto_drift.add h₂.tendsto_drift) ?_
  intro n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (by positivity)

omit [Curved W] in
lemma drift_ten_r (x x' : W A) (y : W B) : drift ((Web.ten _ x y)) ((Web.ten _ x' y)) = drift x x' := by
  unfold drift coupling
  rw [← W.dist_act (F.shuffle ..)]
  simp

omit [Curved W] in
lemma drift_ten_l (x : W A) (y y' : W B) : drift ((Web.ten _ x y)) ((Web.ten _ x y')) = drift y y' := by
  unfold drift coupling
  rw [← W.dist_act (F.shuffle ..)]
  simp

lemma Short.drift_ten {y y' : W B} (hx : Short x x') (hy : Short y y') :
    drift ((Web.ten _ x y)) ((Web.ten _ x' y')) ≤ drift x x' + drift y y' := by
  simpa [drift_ten_l, drift_ten_r] using
    (hx.ten hy).drift_triangle (hx.ten (.refl y)) ((Short.refl x').ten hy)

structure Radial (x : W A) : Prop where
  center : Center x
  short : Short x 0

namespace Radial

lemma ten {y : W B} (hx : Radial x) (hy : Radial y) : Radial ((Web.ten _ x y)) := by
  have h := hx.short.ten hy.short
  rw [ten_zero] at h
  refine ⟨h.center (le_antisymm ?_ (drift_nonneg ..)), h⟩
  simpa [hx.center.drift_zero, hy.center.drift_zero] using hx.short.drift_ten hy.short

lemma drift_eq_zero (hx : Radial x) (hx' : Radial x') (h : Short x x') :
    drift x x' = 0 := by
  refine le_antisymm ((h.drift_triangle hx.short hx'.short.symm).trans ?_) (drift_nonneg ..)
  rw [drift_comm 0, hx.center.drift_zero, hx'.center.drift_zero, add_zero]

lemma dist_sq_ten (hx : Radial x) (hx' : Radial x') (h : Short x x') (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  h.dist_sq_ten_of_drift (hx.drift_eq_zero hx' h) y y'

lemma dist_le_ten (hx : Radial x) (hx' : Radial x') (y y' : W B) :
    dist y y' ≤ dist ((Web.ten _ x y)) ((Web.ten _ x' y')) := by
  have h := Curved.cross_le ((Web.ten _ x y)) ((Web.ten _ x' y')) ((Web.ten _ (W.o A) y)) ((Web.ten _ (W.o A) y'))
  rw [cross, hx.short.dist_sq_ten_of_drift hx.center.drift_zero,
    hx'.short.dist_sq_ten_of_drift hx'.center.drift_zero,
    dist_ten_l, dist_ten_r, dist_ten_r, dist_comm y' y] at h
  nlinarith [dist_nonneg (x := (Web.ten _ x y)) (y := (Web.ten _ x' y'))]

end Radial

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGDrift

/- HW.G.Center -/
noncomputable section FromHWGCenter

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped unitInterval Topology

variable {F : Frame} {A B : F} {W : Web F} [CompleteCat W]
variable {x x' : W A} {y y' : W B}

lemma ten_chord (x x' : W A) (y y' : W B) (t : I) :
    (Web.ten _ (chord x x' t) (chord y y' t)) = chord ((Web.ten _ x y)) ((Web.ten _ x' y')) t :=
  ((fraction_chord ..).ten (fraction_chord ..)).eq

lemma powPt_chord (x x' : W A) (t : I) (n : ℕ) :
    powPt (chord x x' t) n = chord (powPt x n) (powPt x' n) t := by
  induction n <;> simp [powPt_succ, *, ten_chord]

lemma drift_triangle (x y z : W A) : drift x z ≤ drift x y + drift y z :=
  Short.drift_triangle (short ..) (short ..) (short ..)

lemma drift_ten_le (x x' : W A) (y y' : W B) :
    drift ((Web.ten _ x y)) ((Web.ten _ x' y')) ≤ drift x x' + drift y y' :=
  Short.drift_ten (short ..) (short ..)

lemma drift_lipschitz (x y z : W A) : |drift x z - drift y z| ≤ dist x y := by
  have h := drift_triangle y x z
  rw [drift_comm y x] at h
  rw [abs_le]
  constructor <;> linarith [drift_triangle x y z, drift_le x y]

lemma tendsto_drift (x y : W A) :
    Tendsto (fun n => dist (powPt x n) (powPt y n) / n) atTop (𝓝 (drift x y)) :=
  (short ..).tendsto_drift

lemma dist_sq_pow (x y : W A) (n : ℕ) :
    dist (powPt x n) (powPt y n) ^ 2 =
      n * dist x y ^ 2 + n * ((n : ℝ) - 1) * drift x y ^ 2 := by
  rw [(short ..).dist_sq_pow, (short ..).drift_sq]; ring

lemma drift_chord_le (x y z w : W A) (t : I) :
    drift (chord x y t) (chord z w t) ≤ (1 - t) * drift x z + t * drift y w := by
  refine le_of_tendsto_of_tendsto' (tendsto_drift ..)
    (((tendsto_drift ..).const_mul _).add ((tendsto_drift ..).const_mul _)) ?_
  intro n
  rw [powPt_chord, powPt_chord, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (dist_chord_le ..) (by positivity)

lemma center_iff_drift : Center x ↔ drift x 0 = 0 :=
  ⟨Center.drift_zero, (short ..).center⟩

namespace Center

lemma radial (hx : Center x) : Radial x := ⟨hx, short ..⟩

lemma ten (hx : Center x) (hy : Center y) : Center ((Web.ten _ x y)) :=
  (hx.radial.ten hy.radial).center

lemma drift_eq (hx : Center x) (hx' : Center x') : drift x x' = 0 :=
  hx.radial.drift_eq_zero hx'.radial (short ..)

lemma dist_sq_ten (hx : Center x) (hx' : Center x') (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  hx.radial.dist_sq_ten hx'.radial (short ..) y y'

lemma dist_sq_ten' (hy : Center y) (hy' : Center y') (x x' : W A) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_ten_comm, hy.dist_sq_ten hy', add_comm]

lemma size_sq_ten (hx : Center x) (y : W B) :
    size ((Web.ten _ x y)) ^ 2 = size x ^ 2 + size y ^ 2 := by
  simpa [size] using hx.dist_sq_ten center_zero y 0

lemma size_sq_ten' (hy : Center y) (x : W A) :
    size ((Web.ten _ x y)) ^ 2 = size x ^ 2 + size y ^ 2 := by
  rw [size_ten_comm, hy.size_sq_ten, add_comm]

lemma pair_ten (hx : Center x) (hx' : Center x') (y y' : W B) :
    pair ((Web.ten _ x y)) ((Web.ten _ x' y')) = pair x x' + pair y y' := by
  unfold pair
  rw [hx.dist_sq_ten hx', hx.size_sq_ten, hx'.size_sq_ten]; ring

lemma dist_sq_pow (hx : Center x) (hx' : Center x') (n : ℕ) :
    dist (powPt x n) (powPt x' n) ^ 2 = n * dist x x' ^ 2 := by
  simp [G.dist_sq_pow, hx.drift_eq hx']

lemma dist_pow (hx : Center x) (hx' : Center x') (n : ℕ) :
    dist (powPt x n) (powPt x' n) = √n * dist x x' := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), hx.dist_sq_pow hx', mul_pow,
      Real.sq_sqrt (by positivity)]

lemma size_sq_pow (hx : Center x) (n : ℕ) :
    size (powPt x n) ^ 2 = n * size x ^ 2 := by
  simpa [size] using hx.dist_sq_pow center_zero n

lemma size_pow (hx : Center x) (n : ℕ) :
    size (powPt x n) = √n * size x := by
  simpa [size] using hx.dist_pow center_zero n

lemma pow (hx : Center x) (n : ℕ) : Center (powPt x n) := by
  induction n with
  | zero => exact center_zero
  | succ n ih => exact hx.ten ih

lemma chord (hx : Center x) (hx' : Center x') (t : I) :
    Center (AR.chord x x' t) := by
  rw [center_iff_drift]
  refine le_antisymm ?_ (drift_nonneg ..)
  simpa [hx.drift_zero, hx'.drift_zero] using drift_chord_le x x' 0 0 t

end Center

lemma drift_sq_ten (x x' : W A) (y y' : W B) :
    drift ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 =
      drift x x' ^ 2 + drift y y' ^ 2 + coupling x x' y y' := by
  simp only [(short ..).drift_sq]
  rw [(short ..).couple_ten (short ..),
    coupling_comm x, (short ..).couple_ten (short ..),
    coupling_comm y _ ((Web.ten _ x y)), (short ..).couple_ten (short ..),
    coupling_comm y _ x]
  ring

lemma Center.drift_left (hx : Center x) (x' : W A) : drift x x' = drift 0 x' := by
  have h := hx.drift_zero
  have h' := (drift_comm ..).trans h
  linarith [drift_triangle x 0 x', drift_triangle 0 x x']

lemma Center.coupling (hx : Center x) (hy : Center y) (x' : W A) (y' : W B) :
    G.coupling x x' y y' = G.coupling 0 x' 0 y' := by
  have h := drift_sq_ten x x' y y'
  rw [(hx.ten hy).drift_left, hx.drift_left, hy.drift_left] at h
  have g := drift_sq_ten 0 x' 0 y'
  rw [ten_zero] at g
  linarith

lemma Center.pair_ten_left (hx : Center x) (hy : Center y) (x' : W A) (y' : W B) :
    pair ((Web.ten _ x y)) ((Web.ten _ x' y')) = pair x x' + pair y y' := by
  have h := hx.coupling hy x' y'
  unfold G.coupling at h
  rw [ten_zero, dist_origin_left, dist_origin_left, dist_origin_left] at h
  unfold pair
  rw [hx.size_sq_ten]
  linarith

lemma Center.ten_iff (hx : Center x) : Center ((Web.ten _ x y)) ↔ Center y := by
  rw [center_iff_drift, center_iff_drift]
  have h := hx.ten (center_zero (W := W) (A := B))
  rw [drift_comm ((Web.ten _ x y)), ← h.drift_left, drift_ten_l, drift_comm]

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGCenter

/- HW.G.Latitude -/
noncomputable section FromHWGLatitude

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped unitInterval

variable {F : Frame} {A B : F} {W : Web F} [Lat W]
variable {x x' : W A} {y y' : W B}

@[local simp] alias Lat_rate_one_rule := Lat.rate_one

@[simp] lemma le_act_iff (g : (Frame.Gate _ A B)) (x x' : W A) :
    (Web.act _ g x) ≤ (Web.act _ g x') ↔ x ≤ x' :=
  (ord g).le_iff_le

lemma act_mono (W : Web F) [Lat W] (g : (Frame.Gate _ A B)) : Monotone (W.act g) :=
  (ord g).monotone

lemma ten_inf (x : W A) (y y' : W B) :
    (Web.ten _ x (y ⊓ y')) = (Web.ten _ x y) ⊓ (Web.ten _ x y') := by
  apply (W.act_isometry (F.swap A B)).injective
  simp [Lat.act_inf, Lat.inf_ten]

lemma ten_sup (x : W A) (y y' : W B) :
    (Web.ten _ x (y ⊔ y')) = (Web.ten _ x y) ⊔ (Web.ten _ x y') := by
  apply (W.act_isometry (F.swap A B)).injective
  simp [Lat.act_sup, Lat.sup_ten]

@[simp] lemma le_ten_iff (x x' : W A) (y : W B) :
    (Web.ten _ x y) ≤ (Web.ten _ x' y) ↔ x ≤ x' := by
  simp only [← inf_eq_left, ← Lat.inf_ten, (isometry_ten_r y).injective.eq_iff]

@[simp] lemma le_ten_iff' (x : W A) (y y' : W B) :
    (Web.ten _ x y) ≤ (Web.ten _ x y') ↔ y ≤ y' := by
  rw [← le_act_iff (F.swap A B)]
  simp

lemma ten_mono (hx : x ≤ x') (hy : y ≤ y') : (Web.ten _ x y) ≤ (Web.ten _ x' y') :=
  ((le_ten_iff ..).mpr hx).trans ((le_ten_iff' ..).mpr hy)

lemma ten_shift (x : W A) (y : W B) (s : ℝ) :
    (Web.ten _ x (shift y s)) = shift ((Web.ten _ x y)) s := by
  apply (W.act_isometry (F.swap A B)).injective
  simp [Lat.act_shift, Lat.shift_ten]

lemma shift_ten_shift (x : W A) (y : W B) (s t : ℝ) :
    (Web.ten _ (shift x s) (shift y t)) = shift ((Web.ten _ x y)) (s + t) := by
  rw [ten_shift, Lat.shift_ten, shift_shift]

@[simp] lemma anchor_ten_anchor (s t : ℝ) :
    (Web.ten _ (anchor s : W A) (anchor t : W B)) = anchor (s + t) := by
  simp [anchor, shift_ten_shift]

@[simp] lemma act_anchor (g : (Frame.Gate _ A B)) (s : ℝ) :
    (Web.act _ g (anchor s : W A)) = anchor s := by simp [anchor, Lat.act_shift]

@[simp] lemma len_act (g : (Frame.Gate _ A B)) (x : W A) : len ((Web.act _ g x)) = len x := by
  simpa using pair_act g x (anchor 1)

lemma len_zero_ten (y : W B) : len ((Web.ten _ (W.o A) y)) = len y := by
  have h := size_sq_shift ((Web.ten _ (W.o A) y)) 1
  simp [← ten_shift, size_sq_shift] at h
  linarith

@[simp] lemma len_ten (x : W A) (y : W B) : len ((Web.ten _ x y)) = len x + len y := by
  have h := dist_sq_shift ((Web.ten _ x y)) ((Web.ten _ (W.o A) y)) 1
  rw [← Lat.shift_ten, dist_ten_r, dist_ten_r, len_zero_ten] at h
  simp [o, dist_origin, size_sq_shift] at h
  linarith

@[simp] lemma len_powPt (x : W A) (n : ℕ) : len (powPt x n) = n * len x := by
  induction n with
  | zero => simp
  | succ n ih => rw [powPt_succ, len_ten, ih, Nat.cast_succ]; ring

lemma powPt_shift (x : W A) (s : ℝ) (n : ℕ) :
    powPt (shift x s) n = shift (powPt x n) (n * s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, powPt_succ, ih, shift_ten_shift, Nat.cast_succ, add_mul, one_mul, add_comm s]

lemma abs_len_sub_le_drift (x x' : W A) : |len x - len x'| ≤ drift x x' := by
  apply ge_of_tendsto (tendsto_drift x x')
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := abs_len_sub (powPt x n) (powPt x' n)
  rw [le_div_iff₀' (by positivity)]
  simpa [← mul_sub, abs_mul] using h

lemma Center.len_zero (hx : Center x) : len x = 0 := by
  simpa [hx.drift_zero] using abs_len_sub_le_drift x 0

lemma center_iff_len [TrivialCenter W] : Center x ↔ len x = 0 :=
  ⟨Center.len_zero, TrivialCenter.center x⟩

def dev (x : W A) : W A := shift x (-len x)

@[simp] lemma len_dev (x : W A) : len (dev x) = 0 := by simp [dev, len_shift]

lemma center_dev [TrivialCenter W] (x : W A) : Center (dev x) :=
  TrivialCenter.center _ (len_dev _)

lemma Center.dev (hx : Center x) : G.dev x = x := by simp [G.dev, hx.len_zero]

@[simp] lemma dev_shift (x : W A) (t : ℝ) : dev (shift x t) = dev x := by
  simp [dev, len_shift, shift_shift]

@[simp] lemma shift_dev (x : W A) : shift (dev x) (len x) = x := by
  simp [dev, shift_shift]

@[simp] lemma dev_zero : dev (0 : W A) = 0 := by simp [dev]

@[simp] lemma dev_ten (x : W A) (y : W B) :
    dev ((Web.ten _ x y)) = (Web.ten _ (dev x) (dev y)) := by
  unfold dev
  rw [shift_ten_shift, len_ten, neg_add]

lemma continuous_dev : Continuous (dev : W A → W A) := by
  exact continuous_id.shift continuous_id.len.neg

lemma dist_sq_dev (x x' : W A) :
    dist (dev x) (dev x') ^ 2 = dist x x' ^ 2 - (len x - len x') ^ 2 := by
  unfold dev
  rw [dist_sq_shift_both, Lat.rate_one]; ring

lemma dist_dev_le (x x' : W A) : dist (dev x) (dev x') ≤ dist x x' := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_dev]
  exact sub_le_self _ (sq_nonneg _)

lemma dist_sq_ten_dev (hx : Center (dev x)) (hx' : Center (dev x')) (y y' : W B) :
    dist ((Web.ten _ x y)) ((Web.ten _ x' y')) ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + 2 * (len x - len x') * (len y - len y') := by
  have h := hx.dist_sq_ten hx' (dev y) (dev y')
  rw [← dev_ten, ← dev_ten, dist_sq_dev, dist_sq_dev, dist_sq_dev,
    len_ten, len_ten] at h
  linarith

lemma drift_eq_len (hx : Center (dev x)) (hx' : Center (dev x')) :
    drift x x' = |len x - len x'| := by
  rw [← sq_eq_sq₀ (drift_nonneg ..) (abs_nonneg _), sq_abs, (short ..).drift_sq,
      coupling, dist_sq_ten_dev hx hx']
  ring

lemma pair_ten_left_dev (hx : Center (dev x)) (hy : Center (dev y))
    (x' : W A) (y' : W B) :
    pair ((Web.ten _ x y)) ((Web.ten _ x' y')) =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  have h := hx.pair_ten_left hy x' y'
  unfold dev at h
  rw [shift_ten_shift, pair_shift_left, pair_shift_left, pair_shift_left, len_ten] at h
  linarith

lemma radial_extends {Y : Type*} [Cone Y] {Z : Type*} (d : ℝ → Z → Z)
    (dnonpos : ∀ s, s ≤ 0 → ∀ z, d s z = d 0 z)
    (dinv : ∀ s, 0 < s → ∀ z, d s⁻¹ (d s z) = z)
    (f : Z → Y) (hf : ∀ (t : I) z, f (d t z) = dil t (f z)) (s : ℝ) (z : Z) :
    f (d s z) = dil s (f z) := by
  rcases le_total s 0 with h | h
  · rw [dnonpos s h, dil_nonpos h]
    simpa using hf 0 z
  rcases le_total s 1 with h' | h'
  · exact hf ⟨s, h, h'⟩ z
  have e := hf ⟨s⁻¹, by positivity, inv_le_one_of_one_le₀ h'⟩ (d s z)
  have hs : 0 < s := by linarith
  rw [dinv s hs] at e
  rw [e, dil_inv_dil hs]

section
variable [Conic W]

lemma act_dil (g : (Frame.Gate _ A B)) (x : W A) (s : ℝ) : (Web.act _ g (dil s x)) = dil s ((Web.act _ g x)) := by
  refine radial_extends dil (fun _ h _ => by simp [dil_nonpos h])
    (fun _ h => inv_dil_dil h) (W.act g) ?_ s x
  intro t z
  rw [← chord_zero_left, act_chord, act_zero, chord_zero_left]

lemma ten_dil (x : W A) (y : W B) (s : ℝ) :
    (Web.ten _ (dil s x) (dil s y)) = dil s ((Web.ten _ x y)) := by
  let d (s : ℝ) (z : W A × W B) := (dil s z.1, dil s z.2)
  refine radial_extends d (fun _ h _ => by simp [d, dil_nonpos h])
    (fun _ h _ => by simp [d, inv_dil_dil h]) (fun z => (Web.ten _ z.1 z.2)) ?_ s (x, y)
  intro t z
  simp only [d, ← chord_zero_left, ten_chord, ten_zero]

lemma act_cadd (g : (Frame.Gate _ A B)) (x x' : W A) :
    (Web.act _ g (cadd x x')) = cadd ((Web.act _ g x)) ((Web.act _ g x')) := by
  simp [cadd_eq, act_dil, act_chord]

lemma ten_cadd (x x' : W A) (y y' : W B) :
    (Web.ten _ (cadd x x') (cadd y y')) = cadd ((Web.ten _ x y)) ((Web.ten _ x' y')) := by
  simp [cadd_eq, ten_dil, ten_chord]

lemma Center.dil (hx : Center x) (s : ℝ) : Center (AR.dil s x) := by
  rcases le_total s 0 with h | h
  · simp [dil_nonpos h]
  unfold Center at *
  rw [ten_dil, size_dil h, size_dil h, mul_pow, hx]
  ring

lemma Center.cadd (hx : Center x) (hx' : Center x') : Center (AR.cadd x x') :=
  (hx.chord hx' _).dil _

lemma dev_dil (x : W A) (s : ℝ) : dev (dil s x) = dil s (dev x) := by
  rcases le_total s 0 with h | h
  · simp [dil_nonpos h]
  simp [dev, len_dil h, dil_shift h]

lemma powPt_dil (x : W A) (s : ℝ) (n : ℕ) :
    powPt (dil s x) n = dil s (powPt x n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [powPt_succ, powPt_succ, ih, ten_dil]

end

end Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.G.Web Filter
open scoped unitInterval
variable {F : Frame} {A B : F} {W : Web F} [Lat W]
variable {x : W A} {y : W B}
lemma InCap.gact {a b} (hx : InCap a b x) (g : (Frame.Gate _ A B)) :
    InCap a b ((Web.act _ g x)) :=
  ⟨by simpa using act_mono W g hx.1, by simpa using act_mono W g hx.2⟩

lemma InCap.gten {a b c d} (hx : InCap a b x) (hy : InCap c d y) :
    InCap (a + c) (b + d) ((Web.ten _ x y)) :=
  ⟨by simpa using ten_mono hx.1 hy.1, by simpa using ten_mono hx.2 hy.2⟩

lemma Capped.gact (hx : Capped x) (g : (Frame.Gate _ A B)) :
    Capped ((Web.act _ g x)) := by
  obtain ⟨a, b, h⟩ := hx.cap
  exact (h.gact g).capped

lemma Capped.gten (hx : Capped x) (hy : Capped y) :
    Capped ((Web.ten _ x y)) := by
  obtain ⟨a, b, h⟩ := hx.cap
  obtain ⟨c, d, j⟩ := hy.cap
  exact (h.gten j).capped

lemma Tight.gact (hx : Tight x) (g : (Frame.Gate _ A B)) :
    Tight ((Web.act _ g x)) :=
  isClosed_tight.mem_of_tendsto (hx.tendsto_clip.gact g)
    (Eventually.of_forall fun _ => ((capped_clip ..).gact g).tight)

lemma Tight.gten (hx : Tight x) (hy : Tight y) :
    Tight ((Web.ten _ x y)) :=
  isClosed_tight.mem_of_tendsto (hx.tendsto_clip.gten hy.tendsto_clip)
    (Eventually.of_forall fun _ => ((capped_clip ..).gten (capped_clip ..)).tight)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWGLatitude
