import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Revaluation
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.WebGeometry

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.G.Prism -/
noncomputable section FromHWGPrism

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Optics

open Filter Topology AR

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

def cappedAct (g : (Frame.Gate _ A B)) (x : Bnd (W A)) : Bnd (W B) :=
  ⟨(Web.act _ g x.val), (Bnd.capped x).gact g⟩

def cappedTen (x : Bnd (W A)) (y : Bnd (W B)) : Bnd (W ((Frame.box _ A B))) :=
  ⟨(Web.ten _ x.val y.val), (Bnd.capped x).gten (Bnd.capped y)⟩

@[simp] lemma cappedAct_val (g : (Frame.Gate _ A B)) (x : Bnd (W A)) :
    (cappedAct g x).val = (Web.act _ g x.val) := rfl

@[simp] lemma cappedTen_val (x : Bnd (W A)) (y : Bnd (W B)) :
    (cappedTen x y).val = (Web.ten _ x.val y.val) := rfl

variable (W) in

abbrev Hue := (A : F) → Bnd (W A) → ℝ

structure Node (φ : Hue W) (r : ℝ) : Prop where
  mono (A : F) : Monotone (φ A)
  modular {A : F} (x y) : φ A (x ⊓ y) + φ A (x ⊔ y) = φ A x + φ A y
  zero (A : F) : φ A 0 = 0
  shift {A : F} (x t) : φ A (shift x t) = φ A x + r * t
  act {A B : F} (g : (Frame.Gate _ A B)) (x) : φ B (cappedAct g x) = φ A x
  ten {A B : F} (x y) : φ _ (cappedTen x y) = φ A x + φ B y

namespace Node

variable {φ ψ : Hue W} {r s : ℝ}

lemma add (h : Node φ r) (k : Node ψ s) : Node (φ + ψ) (r + s) where
  mono A := (h.mono A).add (k.mono A)
  modular := by
    intro A x y
    simp only [Pi.add_apply]
    rw [add_add_add_comm, h.modular, k.modular]; ring
  zero := by intro; simp [h.zero, k.zero]
  shift := by intros; simp only [Pi.add_apply, h.shift, k.shift]; ring
  act := by intros; simp only [Pi.add_apply, h.act, k.act]
  ten := by intros; simp only [Pi.add_apply, h.ten, k.ten]; ring

lemma smul (h : Node φ r) (hs : 0 ≤ s) : Node (s • φ) (s * r) where
  mono A _ _ hx := mul_le_mul_of_nonneg_left (h.mono A hx) hs
  modular := by intros; simp only [Pi.smul_apply, ← smul_add, h.modular]
  zero := by intro; simp [h.zero]
  shift := by intros; simp only [Pi.smul_apply, smul_eq_mul, h.shift, mul_add, mul_assoc]
  act := by intros; simp only [Pi.smul_apply, h.act]
  ten := by intros; simp only [Pi.smul_apply, h.ten, smul_add]

lemma anchor (h : Node φ r) (A : F) (t) : φ A (AR.anchor t) = r * t := by
  rw [AR.anchor, h.shift, h.zero, zero_add]

lemma range (h : Node φ r) {a b} {x : Bnd (W A)} (hx : InCap a b x) :
    φ A x ∈ Set.Icc (r * a) (r * b) := by
  rw [← h.anchor A, ← h.anchor A]
  exact ⟨h.mono A hx.1, h.mono A hx.2⟩

lemma eq_zero (h : Node φ 0) : φ = 0 := by
  ext A x
  obtain ⟨_, _, hx⟩ := Region.capped_val.mp (Bnd.capped x)
  simpa using h.range hx

end Node

variable (W)

def prism : Set (Hue W) := {φ | Node φ 1}

def original : prism W :=
  ⟨fun _ => len, {
    mono := fun _ => len_mono
    modular := fun x y => len_val x y
    zero := fun A => len_zero (X := W A)
    shift := by
      intro A x t
      change len (shift x.val t) = len x.val + _
      rw [len_shift, Lat.rate_one]
    act := fun g x => len_act g x.val
    ten := fun x y => len_ten x.val y.val
  }⟩

lemma node {W : Web F} [Lat W] (p : prism W) : Node p.val 1 := p.prop

lemma convex_prism : Convex ℝ (prism W) := by
  rintro φ (h : Node φ 1) ψ (k : Node ψ 1) a b ha hb e
  simpa [prism, e] using (h.smul ha).add (k.smul hb)

lemma closed_prism : IsClosed (prism W) := by
  rw [isClosed_iff_forall_filter]
  intro φ l hl m t
  have hp : ∀ᶠ ψ in l, Node ψ 1 := le_principal_iff.mp m
  have u (A : F) (x) : Tendsto (fun ψ : Hue W => ψ A x) l (𝓝 (φ A x)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (show Tendsto id _ _ from t) A) x
  exact {
    mono := fun A _ _ hx => le_of_tendsto_of_tendsto (u ..) (u ..)
      (hp.mono fun _ h => h.mono A hx)
    modular := fun x y => tendsto_nhds_unique_of_eventuallyEq
      ((u ..).add (u ..)) ((u ..).add (u ..)) (hp.mono fun _ h => h.modular x y)
    zero := fun A => tendsto_nhds_unique_of_eventuallyEq
      (u ..) tendsto_const_nhds (hp.mono fun _ h => h.zero A)
    shift := fun x t => tendsto_nhds_unique_of_eventuallyEq
      (u ..) ((u ..).add tendsto_const_nhds) (hp.mono fun _ h => h.shift x t)
    act := fun g x => tendsto_nhds_unique_of_eventuallyEq
      (u ..) (u ..) (hp.mono fun _ h => h.act g x)
    ten := fun x y => tendsto_nhds_unique_of_eventuallyEq
      (u ..) ((u ..).add (u ..)) (hp.mono fun _ h => h.ten x y)
  }

lemma compact_prism : IsCompact (prism W) := by
  choose a b h using fun A (x : Bnd (W A)) => Region.capped_val.mp (Bnd.capped x)
  refine (isCompact_pi_infinite fun A => isCompact_pi_infinite fun x =>
    isCompact_Icc (a := 1 * a A x) (b := 1 * b A x)).of_isClosed_subset (closed_prism W) ?_
  rintro φ (n : Node φ 1) A x
  exact n.range (h A x)

instance : CompactSpace (prism W) := isCompact_iff_compactSpace.mp (compact_prism W)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Optics

end
end
end FromHWGPrism

/- HW.G.Lens -/
noncomputable section FromHWGLens

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Optics

open AR Web

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

lemma extend {ι X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {j : ι → X} (hj : DenseRange j) (f : ι → Y) (K : NNReal)
    (h : ∀ a b, dist (f a) (f b) ≤ K * dist (j a) (j b)) :
    ∃ g : C(X, Y), LipschitzWith K g ∧ ∀ a, g (j a) = f a := by
  choose s t using fun a : Set.range j => a.property
  have e : LipschitzWith K (f ∘ s) := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [t, Subtype.dist_eq] using h (s a) (s b)
  have l := Dense.lipschitzWith_extend hj e
  refine ⟨⟨_, l.continuous⟩, l, fun a => ?_⟩
  let x : Set.range j := ⟨j a, a, rfl⟩
  refine (Dense.extend_eq hj e.continuous x).trans ?_
  exact dist_le_zero.mp ((h (s x) a).trans_eq (by rw [t]; simp [x]))

variable (p : prism W)

def tone (A : F) : Val (Bnd (W A)) where
  eval := p.val A
  mono := (node p).mono A
  add := (node p).modular

variable [RevalAPI.{1}]

def kit (A : F) : RevalKit (tone p A) :=
  (reval_bnd _ ((node p).zero A) 1 (node p).shift).some

abbrev Y (A : F) := (kit p A).Y

def read : Bnd (W A) → Y p A := (kit p A).map

lemma read0 : read p (0 : Bnd (W A)) = 0 := (kit p A).zero

lemma readLen (x : Bnd (W A)) : len (read p x) = p.val A x := (kit p A).len ..

lemma readShift (x : Bnd (W A)) (t : ℝ) :
    read p (shift x t) = shift (read p x) t := (kit p A).shift ..

lemma readInf (x y : Bnd (W A)) : read p (x ⊓ y) = read p x ⊓ read p y :=
  (kit p A).inf ..

lemma readSup (x y : Bnd (W A)) : read p (x ⊔ y) = read p x ⊔ read p y :=
  (kit p A).sup ..

lemma readMono : Monotone (read p (A := A)) := by
  intro _ _ h
  rw [← inf_eq_left, ← readInf, inf_eq_left.mpr h]

lemma dense : DenseRange (read p (A := A)) := (kit p A).dense

lemma readRate (A : F) : rate (Y p A) = 1 := by
  have h := readLen p (anchor 1 (X := Bnd (W A)))
  rw [(node p).anchor, anchor, readShift, read0, len_shift] at h
  simpa using h

lemma readCall (x y : Bnd (W A)) (t : ℝ) :
    call (read p x) (read p y) t = p.val A y - p.val A (y ⊓ shift x t) := by
  rw [call, gap, ← readShift, ← readInf, readLen, readLen]

variable [DisplAPI.{1}]

lemma readIsometry (f : Bnd (W A) → Bnd (W B)) (c : ℝ)
    (i : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (s : ∀ x t, f (shift x t) = shift (f x) t)
    (l : ∀ x, p.val _ (f x) = p.val _ x + c) (x y) :
    dist (read p (f x)) (read p (f y)) = dist (read p x) (read p y) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← area_bt, ← area_bt]
  simp only [area, readCall, ← s, ← i, l, add_sub_add_right_eq_sub]

lemma actIsom (g : (Frame.Gate _ A B)) (x y : Bnd (W A)) :
    dist (read p (cappedAct g x)) (read p (cappedAct g y)) =
      dist (read p x) (read p y) :=
  readIsometry p _ 0 (fun a b => Region.ext (Lat.act_inf g a.val b.val))
    (fun a t => Region.ext (Lat.act_shift g a.val t))
    (by simp [(node p).act]) x y

lemma tenIsom (x y : Bnd (W A)) (z : Bnd (W B)) :
    dist (read p (cappedTen x z)) (read p (cappedTen y z)) =
      dist (read p x) (read p y) :=
  readIsometry p (cappedTen · z) _
    (fun a b => Region.ext (Lat.inf_ten a.val b.val z.val))
    (fun a t => Region.ext (Lat.shift_ten a.val t z.val))
    (fun _ => (node p).ten ..) x y

lemma tenIsom' (x : Bnd (W A)) (y z : Bnd (W B)) :
    dist (read p (cappedTen x y)) (read p (cappedTen x z)) =
      dist (read p y) (read p z) :=
  readIsometry p (cappedTen x) _
    (fun a b => Region.ext (ten_inf x.val a.val b.val))
    (fun a t => Region.ext (ten_shift x.val a.val t))
    (fun _ => ((node p).ten ..).trans (add_comm ..)) y z

lemma existsAct (g : (Frame.Gate _ A B)) :
    ∃ f : C(Y p A, Y p B), ∀ x, f (read p x) = read p (cappedAct g x) := by
  obtain ⟨f, _, e⟩ := extend (dense p) (fun x => read p (cappedAct g x)) 1 (by simp [actIsom])
  exact ⟨f, e⟩

def rotate (g : (Frame.Gate _ A B)) := (existsAct p g).choose

lemma rotate_apply (g : (Frame.Gate _ A B)) (x) :
    rotate p g (read p x) = read p (cappedAct g x) :=
  (existsAct p g).choose_spec ..

lemma existsTen (A B : F) :
    ∃ f : C(Y p A × Y p B, Y p ((Frame.box _ A B))), ∀ x y,
      f (read p x, read p y) = read p (cappedTen x y) := by
  obtain ⟨f, _, e⟩ := extend ((dense p).prodMap (dense p))
    (fun z : Bnd (W A) × Bnd (W B) => read p (cappedTen z.1 z.2)) 2 (by
      rintro ⟨x, y⟩ ⟨u, v⟩
      simp only [Prod.map_apply, Prod.dist_eq, NNReal.coe_ofNat, two_mul]
      apply (dist_triangle _ (read p (cappedTen u y)) _).trans
      rw [tenIsom, tenIsom']
      exact add_le_add (le_max_left ..) (le_max_right ..))
  exact ⟨f, fun x y => e (x, y)⟩

def merge := (existsTen p A B).choose

theorem continuous_merge : Continuous (merge p : Y p A × Y p B → Y p ((Frame.box _ A B))) :=
  (merge p).continuous

lemma merge_apply (x : Bnd (W A)) (y : Bnd (W B)) :
    merge p (read p x, read p y) = read p (cappedTen x y) :=
  (existsTen p A B).choose_spec ..

omit [DisplAPI.{1}] in
lemma read_congr {x y : Bnd (W A)} (h : x.val = y.val) : read p x = read p y :=
  congrArg _ (Region.ext h)

def web : Web F where
  Pt := Y p
  act g x := rotate p g x
  ten x y := merge p (x, y)
  act_id x := by
    induction x using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i x
    rw [rotate_apply]
    apply read_congr; simp
  act_seq g h x := by
    induction x using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i x
    rw [rotate_apply, rotate_apply, rotate_apply]
    apply read_congr; simp
  act_par g h x y := by
    induction x using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i x
    induction y using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i y
    rw [merge_apply, rotate_apply, rotate_apply, rotate_apply, merge_apply]
    apply read_congr; simp
  act_swap x y := by
    induction x using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i x
    induction y using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i y
    rw [merge_apply, rotate_apply, merge_apply]
    apply read_congr; simp
  act_assoc x y z := by
    induction x using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i x
    induction y using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i y
    induction z using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i z
    rw [merge_apply, merge_apply, rotate_apply, merge_apply, merge_apply]
    apply read_congr; simp
  act_unitor x := by
    induction x using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i x
    rw [← read0 p, merge_apply, rotate_apply]
    apply read_congr; simp
  act_zero g := by
    rw [← read0 p, rotate_apply, ← read0 p]
    apply read_congr; simp
  dist_act g x y := by
    induction x using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i x
    induction y using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i y
    rw [rotate_apply, rotate_apply, actIsom]
  ten_zero A B := by
    rw [← read0 p, ← read0 p, merge_apply, ← read0 p]
    apply read_congr; simp
  dist_ten_r x y z := by
    induction x using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i x
    induction y using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i y
    induction z using DenseRange.induction_on (dense p)
    · apply isClosed_eq <;> fun_prop
    rename_i z
    rw [merge_apply, merge_apply, tenIsom]

instance : CompleteCat (web p) where
  comparison A := Cat.comparison (X := Y p A)
  complete A := Cat.complete (X := Y p A)

instance : LatData (web p) where
  kit A := LatKit.of (Y p A)

def see : Bnd (W A) → web p A := read p

lemma seeZero : see p (0 : Bnd (W A)) = 0 := read0 p

lemma seeLen (x : Bnd (W A)) : len (see p x) = p.val A x := readLen p x

lemma seeShift (x : Bnd (W A)) (t : ℝ) :
    see p (shift x t) = shift (see p x) t := readShift ..

lemma seeInf (x y : Bnd (W A)) : see p (x ⊓ y) = see p x ⊓ see p y := readInf ..

lemma seeSup (x y : Bnd (W A)) : see p (x ⊔ y) = see p x ⊔ see p y := readSup ..

lemma seeMono : Monotone (see p (A := A)) := readMono ..

lemma seeAct (g : (Frame.Gate _ A B)) (x) : see p (cappedAct g x) = (Web.act _ g (see p x)) :=
  (rotate_apply ..).symm

lemma seeTen (x : Bnd (W A)) (y : Bnd (W B)) :
    see p (cappedTen x y) = (Web.ten _ (see p x) (see p y)) :=
  (merge_apply ..).symm

lemma seeDense : DenseRange (see p (A := A)) := dense p

lemma seeCongr {x y : Bnd (W A)} (h : x.val = y.val) : see p x = see p y :=
  congrArg _ (Region.ext h)

instance : Lat (web p) where
  rate_one A := readRate p A
  act_inf g x y := by
    induction x using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq (((web p).continuous_act g).comp (continuous_id.inf continuous_const))
        (((web p).continuous_act g).inf continuous_const)
    rename_i x
    induction y using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq (((web p).continuous_act g).comp (continuous_const.inf continuous_id))
        (continuous_const.inf ((web p).continuous_act g))
    rename_i y
    rw [← seeInf, ← seeAct, ← seeAct, ← seeAct, ← seeInf]
    exact seeCongr p (Lat.act_inf g x.val y.val)
  act_shift g x t := by
    induction x using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq (((web p).continuous_act g).comp (continuous_id.shift continuous_const))
        (((web p).continuous_act g).shift continuous_const)
    rename_i x
    rw [← seeShift, ← seeAct, ← seeAct, ← seeShift]
    exact seeCongr p (Lat.act_shift g x.val t)
  inf_ten x y z := by
    induction x using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq ((continuous_id.inf continuous_const).gten continuous_const)
        ((continuous_id.gten continuous_const).inf continuous_const)
    rename_i x
    induction y using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq ((continuous_const.inf continuous_id).gten continuous_const)
        (continuous_const.inf (continuous_id.gten continuous_const))
    rename_i y
    induction z using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq (continuous_const.gten continuous_id)
        ((continuous_const.gten continuous_id).inf (continuous_const.gten continuous_id))
    rename_i z
    rw [← seeInf, ← seeTen, ← seeTen, ← seeTen, ← seeInf]
    exact seeCongr p (Lat.inf_ten x.val y.val z.val)
  sup_ten x y z := by
    induction x using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq ((continuous_id.sup continuous_const).gten continuous_const)
        ((continuous_id.gten continuous_const).sup continuous_const)
    rename_i x
    induction y using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq ((continuous_const.sup continuous_id).gten continuous_const)
        (continuous_const.sup (continuous_id.gten continuous_const))
    rename_i y
    induction z using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq (continuous_const.gten continuous_id)
        ((continuous_const.gten continuous_id).sup (continuous_const.gten continuous_id))
    rename_i z
    rw [← seeSup, ← seeTen, ← seeTen, ← seeTen, ← seeSup]
    exact seeCongr p (Lat.sup_ten x.val y.val z.val)
  shift_ten x t y := by
    induction x using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq ((continuous_id.shift continuous_const).gten continuous_const)
        ((continuous_id.gten continuous_const).shift continuous_const)
    rename_i x
    induction y using DenseRange.induction_on (seeDense p)
    · exact isClosed_eq (continuous_const.gten continuous_id)
        ((continuous_const.gten continuous_id).shift continuous_const)
    rename_i y
    rw [← seeShift, ← seeTen, ← seeTen, ← seeShift]
    exact seeCongr p (Lat.shift_ten x.val t y.val)

instance : AllTight (web p) where
  tight {A} x := bt_tight (X := Y p A) x

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Optics

end
end
end FromHWGLens

/- HW.G.Probe -/
noncomputable section FromHWGProbe

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Optics

open AR Web

variable {F : Frame} {W : Web F} [Lat W] {A B C : F}

def probe (y z : W A) (x : W B) : ℝ := coupling y z 0 x / 2

omit [Lat W] in
lemma probe_zero (y z : W A) : probe y z (0 : W B) = 0 := by
  simp [probe, coupling]

lemma probe_mono {y z : W A} (h : y ≤ z) : Monotone (probe y z (B := B)) := by
  intro x u hx
  have g := cross_nonneg (ten_mono h (le_refl (0 : W B))) (ten_mono (le_refl z) hx)
  rw [cross, dist_ten_l, dist_ten_l] at g
  unfold probe coupling
  linarith

lemma probe_swap (y z : W A) (x : W B) : probe z y x = -probe y z x := by
  unfold probe coupling
  rw [dist_comm ((Web.ten _ z _)), dist_comm z]
  linarith [(short y z).box 0 x]

omit [Lat W] in
lemma probe_act (y z : W A) (g : (Frame.Gate _ B C)) (x : W B) :
    probe y z ((Web.act _ g x)) = probe y z x := by
  symm
  unfold probe coupling
  rw [← W.dist_act g 0 x, ← W.dist_act ((Frame.par _ (F.id A) g)) ((Web.ten _ y _))]
  simp only [act_par, act_id, act_zero]

lemma probe_ten (y z : W A) (x : W B) (u : W C) :
    probe y z ((Web.ten _ x u)) = probe y z x + probe y z u := by
  unfold probe
  rw [← ten_zero, coupling_comm, (short ..).couple_ten (short ..),
      coupling_comm _ x, coupling_comm _ u, add_div]

lemma probe_shift (y z : W A) (x : W B) (t : ℝ) :
    probe y z (shift x t) = probe y z x + (len z - len y) * t := by
  unfold probe coupling
  rw [ten_shift, dist_comm _ (shift ..), dist_comm _ (shift ..),
      dist_sq_shift, dist_sq_shift, len_ten, len_ten, Lat.rate_one, Lat.rate_one,
      dist_comm x, dist_comm ((Web.ten _ z x))]
  ring

lemma probe_end (y z : W A) (x : W B) (t : ℝ) :
    probe y (shift z t) x = probe y z x + t * len x := by
  unfold probe coupling
  rw [Lat.shift_ten, dist_comm _ (shift ..), dist_comm _ (shift ..),
      dist_sq_shift, dist_sq_shift, len_ten, len_ten, Lat.rate_one, Lat.rate_one,
      len_zero, dist_comm z, dist_comm ((Web.ten _ z x))]
  ring

private lemma amp {a b : ℝ} (h : ∀ n : ℕ, n * a ≤ b) : a ≤ 0 := by
  by_contra! p
  obtain ⟨n, e⟩ := exists_nat_gt (b / a)
  exact ((div_lt_iff₀ p).mp e).not_ge (h n)

lemma probe_submod (y z : W A) (x u : W B) :
    probe y z (x ⊓ u) + probe y z (x ⊔ u) ≤ probe y z x + probe y z u := by
  rw [← sub_nonpos]
  apply amp (b := (dist 0 x ^ 2 + dist 0 u ^ 2 -
      dist 0 (x ⊓ u) ^ 2 - dist 0 (x ⊔ u) ^ 2) / 2)
  intro n
  have h := WBT.dist_sq_sort ((Web.ten _ (powPt y n) 0)) ((Web.ten _ (powPt y n) 0))
    ((Web.ten _ (powPt z n) x)) ((Web.ten _ (powPt z n) u))
  rw [inf_idem, sup_idem, ← ten_inf, ← ten_sup] at h
  simp only [dist_sq_ten, (short y z).couple_pow] at h
  unfold probe
  linear_combination h / 2

lemma probe_modular (y z : W A) (x u : W B) :
    probe y z (x ⊓ u) + probe y z (x ⊔ u) = probe y z x + probe y z u := by
  refine le_antisymm (probe_submod ..) ?_
  have h := probe_submod z y x u
  simp only [probe_swap y z] at h
  linarith

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Optics

end
end
end FromHWGProbe

/- HW.G.PureLens -/
noncomputable section FromHWGPureLens

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Optics

open AR Web

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

lemma half_probe (p : prism W) (he : p.val ∈ (prism W).extremePoints ℝ)
    {φ ψ : Hue W} {M : ℝ} (h : Node φ M) (k : Node ψ M) (hm : 0 < M)
    (e : ∀ A x, φ A x + ψ A x = 2 * M * p.val A x)
    (x : Bnd (W A)) : φ A x = M * p.val A x := by
  have norm {θ} (g : Node θ M) : M⁻¹ • θ ∈ prism W := by
    simpa only [prism, Set.mem_ofPred, inv_mul_cancel₀ hm.ne'] using g.smul (inv_nonneg.mpr hm.le)
  have q := he.2 (norm h) (norm k) (by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext B y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_add, e]
    field_simp)
  rw [← q]
  exact (mul_inv_cancel_left₀ hm.ne' _).symm

variable [RevalAPI.{1}] [DisplAPI.{1}] (p : prism W)

lemma seeAnchor (t : ℝ) : see p (A := A) (anchor t) = anchor t := by
  rw [anchor, seeShift, seeZero, anchor]

lemma seeInCap {x : Bnd (W A)} {a b} (h : InCap a b x) :
    InCap a b (see p x) :=
  ⟨by rw [← seeAnchor]; exact seeMono p h.1,
   by rw [← seeAnchor]; exact seeMono p h.2⟩

lemma seeCapped (x : Bnd (W A)) : Capped (see p x) := by
  obtain ⟨_, _, h⟩ := Region.capped_val.mp (Bnd.capped x)
  exact ⟨_, _, seeInCap p h⟩

lemma probe_node {y z : web p A} (h : y ≤ z) :
    Node (fun _ x => probe y z (see p x)) (len z - len y) where
  mono _ := (probe_mono h).comp (seeMono p)
  modular := by intros; rw [seeInf, seeSup, probe_modular]
  zero := by intro; rw [seeZero, probe_zero]
  shift := by intros; rw [seeShift, probe_shift]
  act := by intros; rw [seeAct, probe_act]
  ten := by intros; rw [seeTen, probe_ten]

lemma probe_product (he : p.val ∈ (prism W).extremePoints ℝ)
    {y : web p A} (hy : Capped y) (x : Bnd (W B)) :
    probe 0 y (see p x) = len y * len (see p x) := by
  obtain ⟨a, b, ha, hb⟩ := hy
  obtain ⟨M, m⟩ := exists_gt (max 0 (max (len y - a) (b - len y)))
  rw [max_lt_iff, max_lt_iff] at m
  have f : 0 ≤ shift y (M - len y) :=
    le_shift_iff.mpr ((anchor_mono (by linarith : -(M - len y) ≤ a)).trans ha)
  have g : y ≤ shift 0 (M + len y) := hb.trans (anchor_mono (by linarith))
  have h := probe_node p f
  have k := probe_node p g
  rw [len_shift, Lat.rate_one, len_zero, one_mul, sub_zero, add_sub_cancel] at h
  rw [len_shift, Lat.rate_one, len_zero, one_mul, zero_add, add_sub_cancel_right] at k
  have e := half_probe p he h k m.1 (by
    intro D w
    rw [probe_end, probe_end, probe_swap 0, seeLen]
    ring) x
  rw [probe_end, ← seeLen] at e
  linarith

def Focused : Prop :=
  ∀ (A : F) (x : Bnd (W A)),
    size (see p (cappedTen x x)) ^ 2 =
      2 * size (see p x) ^ 2 + 2 * len (see p x) ^ 2

lemma focused_extreme (he : p.val ∈ (prism W).extremePoints ℝ) :
    Focused p := by
  intro A x
  have h := probe_product p he (seeCapped p x) x
  rw [probe, coupling, ten_zero, dist_origin_left, dist_origin_left] at h
  rw [seeTen]
  linarith

lemma Focused.diag {p : prism W} (hf : Focused p) (x : web p A) :
    size ((Web.ten _ x x)) ^ 2 = 2 * size x ^ 2 + 2 * len x ^ 2 := by
  induction x using (seeDense p).induction_on with
  | hp =>
    exact isClosed_eq ((continuous_id.gten continuous_id).size.pow 2)
      ((continuous_const.mul (continuous_id.size.pow 2)).add
        (continuous_const.mul (continuous_id.len.pow 2)))
  | ih x => rw [← seeTen]; exact hf A x

lemma Focused.center {p : prism W} (hf : Focused p) :
    TrivialCenter (web p) where
  center x h := by rw [Center, hf.diag, h]; ring

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Optics

end
end
end FromHWGPureLens

/- HW.AR.ProductDispl -/
noncomputable section FromHWARProductDispl

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

universe u

class ProductDisplAPI : Prop where
  displ_prod {X Y Z : Type u} [BT X] [BT Y] [BT Z]
      (rX : rate X = 1) (rY : rate Y = 1)
      (f : X → Y → Z)
      (mono : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → f x y ≤ f x' y')
      (sx : ∀ x y t, f (shift x t) y = shift (f x y) t)
      (sy : ∀ x y t, f x (shift y t) = shift (f x y) t)
      (mixed : ∀ x x' y y', dist (f x y) (f x' y') ^ 2 =
        dist x x' ^ 2 + dist y y' ^ 2 + 2 * (len x' - len x) * (len y' - len y))
      (x x' y y') :
    displ (f x y) (f x' y') =
      ((displ x x').prod (displ y y')).map (fun p => p.1 + p.2)

export ProductDisplAPI (displ_prod)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARProductDispl

/- HW.G.WebConvolution -/
noncomputable section FromHWGWebConvolution

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open AR

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

lemma act_call (g : (Frame.Gate _ A B)) (x y : W A) (t : ℝ) :
    call ((Web.act _ g x)) ((Web.act _ g y)) t = call x y t := by
  simp only [call, gap, ← Lat.act_shift, ← Lat.act_inf, len_act]

lemma act_displ [DisplAPI.{1}] [StrikeAPI] (g : (Frame.Gate _ A B)) (x y : W A) :
    displ ((Web.act _ g x)) ((Web.act _ g y)) = displ x y :=
  displ_unique (displ_int ..) fun _ => (act_call ..).trans (displ_call ..).symm

variable [AllTight W] [TrivialCenter W] [ProductDisplAPI.{1}]

lemma displ_ten_pair (x x' : W A) (y y' : W B) :
    displ ((Web.ten _ x y)) ((Web.ten _ x' y')) = (displ x x').conv (displ y y') :=
  displ_prod (Lat.rate_one _) (Lat.rate_one _) _
    (fun hx hy => ten_mono hx hy) (fun _ _ _ => Lat.shift_ten ..) ten_shift
    (by intros; rw [dist_sq_ten_dev (center_dev _) (center_dev _)]; ring) ..

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGWebConvolution
