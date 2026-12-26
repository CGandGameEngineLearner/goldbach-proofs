import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletPrice
-- SPDX-License-Identifier: Apache-2.0

/- Yaxes -/
section
/- LotusAxis -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Balsam (Wing Plane)
def slow (o : Leaf) := (3/4)*o.J

structure Axis (b : (ZMod 35)ˣ) (W : Point n) (x : ℝ) (cost : Leaf → ℝ)
    (A : Plane 3 n) : Prop where
  head : ∀ u, valid u → rate x * A.base u = (leaf b W u).L
  extra : ∀ u, valid u → A.extra u = cost (leaf b W u)

lemma raw_axis (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Axis b W (bed b W).C (fun _ => 0) A := by
  let K := Madrone.Violet.tri b W
  have h : var K ≤ (bed b W).C := (Balsam.dot_self K).symm.le
  obtain ⟨A,hA⟩ := Wing.raw_cube _ (norm_scaled h)
  refine ⟨A,fun u hu => axis_head (dot_nonneg _) K hA hu,?_⟩
  exact fun u hu => Wing.raw_extra hA hu

lemma smooth_axis (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Axis b W (bed b W).Q slow A := by
  let K := Madrone.Violet.tri b W
  let σ := finRotate n
  have h : var (triple σ K) ≤ (bed b W).Q := (Balsam.dot_self _).symm.le
  have ht := norm_scaled h
  rw [←triple_scale] at ht
  obtain ⟨A,hA⟩ := Wing.smoothed_cube σ _ ht
  refine ⟨A,fun u hu => axis_head (dot_nonneg _) K hA hu,?_⟩
  intro u hu
  rw [Wing.smooth_extra _ hA hu,slow,leaf_J]


end
end Linnik2.Lotus.Violet
end
/- LotusPair -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Balsam (Plane)
variable {A : Plane 3 n} {cost : Leaf → ℝ}

def joint (x : ℝ) (c : Leaf → ℝ) (o o' : Leaf) (w : ℝ) :=
  Cone x (√(c o+eps)*√(c o'+eps)) o.L o'.L (o.S+c o) (o'.S+c o') w

lemma Axis.joint (ha : Axis b W x cost A) (hx : 0 ≤ x) (hr : x ≤ 800)
    (hu : valid u) (hv : valid v) (h : A.Price eps u v z) :
    Lotus.Violet.joint x cost (leaf b W u) (leaf b W v) z := by
  obtain ⟨r,hr',hh⟩ := h
  have he := (le_abs_self r).trans hr'
  rw [Plane.capacity,ha.extra _ hu,ha.extra _ hv] at he
  rw [Lotus.Violet.joint,←ha.head _ hu,←ha.head _ hv]
  apply lift_cone hx hr he
  simp only [Plane.diagFee,Plane.scale,ha.extra _ hu,ha.extra _ hv] at hh
  exact hh

structure Axes (b : (ZMod 35)ˣ) (W : Point n) (A B : Plane 3 n) : Prop where
  raw : Axis b W (bed b W).C (fun _ => 0) A
  smooth : Axis b W (bed b W).Q slow B

theorem axes (b : (ZMod 35)ˣ) (W : Point n) : ∃ A B, Axes b W A B := by
  obtain ⟨A,hA⟩ := raw_axis b W
  obtain ⟨B,hB⟩ := smooth_axis b W
  exact ⟨A,B,hA,hB⟩

structure CubicPair (R : Bed) (o o' : Leaf) (z : ℝ) : Prop where
  raw : Cone R.C eps o.L o'.L o.S o'.S z
  smooth : Cone R.Q (√(slow o+eps)*√(slow o'+eps)) o.L o'.L o.G o'.G z

lemma Axes.both {B : Plane 3 n} (h : Axes b W A B) (hR : (bed b W).Legal)
    (hu : valid u) (hv : valid v) (ha : A.Price eps u v z) (hb : B.Price eps u v z) :
    CubicPair (bed b W) (leaf b W u) (leaf b W v) z := by
  have hC : (bed b W).C ≤ 800 := by
    linarith only [hR.inner.high,hR.sum,hR.q,sq_nonneg ((bed b W).B),sq_nonneg ((bed b W).P)]
  have hQ : (bed b W).Q ≤ 800 := by
    linarith only [hR.inner.high,hR.sum,hR.c,sq_nonneg ((bed b W).B),sq_nonneg ((bed b W).P)]
  refine ⟨?_,h.smooth.joint hR.q hQ hu hv hb⟩
  simpa only [joint,zero_add,add_zero,Real.mul_self_sqrt eps_pos.le] using
    h.raw.joint hR.c hC hu hv ha


end
end Linnik2.Lotus.Violet
end
/- LotusGauge -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable [NeZero n]
open Mulberry (Gauge)

lemma A_nonneg (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) : 0 ≤ (bed b W).A :=
  (show 0 ≤ var (wall W) from expect_nonneg fun _ _ => sq_nonneg _).trans
    (wall_norm hn b W)

def gauge (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) : Gauge where
  field := Aspen.supply (scale (bed b W).A (wall W))
  unit d _ := by
    by_cases h : n = d
    · subst d
      rw [Aspen.supply_self]
      exact norm_scaled (wall_norm hn b W)
    simp [Aspen.supply,h]

lemma gauge_cov (hn : 12 ∣ n) :
    (gauge hn b W).cov u = (leaf b W u).y/pad (bed b W).A := by
  simp only [Gauge.cov,gauge,Aspen.supply_self,scale,div_mul_eq_mul_div,←expect_div,
    centre,mul_sub,expect_sub_distrib,←expect_mul,Aspen.Violet.wall_zero,zero_mul,zero_div,sub_zero,leaf,tilt]

omit [NeZero n] in
lemma gauge_rim (hn : 12 ∣ n) :
    (gauge hn b W).rim u = let o := leaf b W u
      √(o.m^2-o.V^2-((o.m*o.w-o.V*o.y)/pad (bed b W).A)^2/o.m) := by
  simp only [Gauge.rim,radius,rawGap,gauge,Aspen.supply_self,scale,div_mul_eq_mul_div,
    ←expect_div,leaf,tilt,sqv,squared,plain,one_pow,one_mul,←sub_div,mul_div_assoc']

lemma gauge_diag (hn : 12 ∣ n) :
    (gauge hn b W).diag eps u =
      (leaf b W u).S-((leaf b W u).y/pad (bed b W).A)^2+11*eps := by
  rw [Gauge.diag,gauge_cov]
  rfl


end
end Linnik2.Lotus.Violet
end
/- LotusProject -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

variable {S T U H : ℝ}

open Mulberry (Gauge)
variable [NeZero n]

lemma projected (hn : 12 ∣ n) (hu : valid u) (hv : valid v)
    (h : -Balsam.depth (gauge hn b W) eps u v ≤ z ∧
          z ≤ Balsam.ceiling (gauge hn b W) eps u v) :
    Projection (leaf b W u).S (leaf b W v).S z (leaf b W u).y (leaf b W v).y
      ((bed b W).A+eps) := by
  have h₁ := (Gauge.diag_pos (gauge hn b W) eps_pos hu).le
  have h₂ := (Gauge.diag_pos (gauge hn b W) eps_pos hv).le
  have lo := (neg_le_neg (min_le_right _ _)).trans h.1
  have hi := h.2.trans (min_le_right _ _)
  simp only [Balsam.tube,gauge_cov,gauge_diag] at h₁ h₂ lo hi
  exact project (A_nonneg hn b W) h₁ h₂ (abs_le.mpr
    ⟨by linarith only [lo],by linarith only [hi]⟩)


end
end Linnik2.Lotus.Violet
end
/- LotusArc -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

def Leaf.Arc (o : Leaf) (x r : ℝ) :=
  r^2 ≤ o.m^2-o.V^2 ∧
    (o.m*o.w-o.V*o.y)^2 ≤ (x+eps)*o.m*(o.m^2-o.V^2-r^2)

variable [NeZero n]

lemma arc_real (hn : 12 ∣ n) (hu : valid u) (hr : 0 ≤ r)
    (ht : r ≤ (gauge hn b W).rim u) :
    (leaf b W u).Arc (bed b W).A r := by
  have hm := (Mulberry.mean_mem hu).1
  have hv : squared n u ≤ plain n u := expect_le_expect fun i _ =>
    (show u i^2 ≤ u i by nlinarith only [(hu.2 i).1,(hu.2 i).2])
  have ht' := (moments b W hu).mid.trans hv
  rw [gauge_rim] at ht
  refine arc_bound (A_nonneg hn b W) hm (expect_nonneg fun _ _ => sq_nonneg _) hv ?_ hr ht
  have ha := A_nonneg hn b W
  have h₀ : 0 < (bed b W).A+eps := add_pos_of_nonneg_of_pos ha eps_pos
  have hw : var (wall W) ≤ pad (bed b W).A ^ 2 := by
    rw [pad_sq ha]
    exact (wall_norm hn b W).trans (le_add_of_nonneg_right eps_pos.le)
  have hh := Finch.Gannet.Canopy.residual (wall W) hu.2 hw
  rw [pad_sq ha] at hh
  change (plain n u * tilt W (sqv u) - squared n u * tilt W u)^2 ≤
    ((bed b W).A+eps)*(plain n u^2*(leaf b W u).H-plain n u*squared n u^2) at hh
  simp only [leaf] at hh ht' ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left ht' (mul_nonneg h₀.le (sq_nonneg (plain n u)))]


end
end Linnik2.Lotus.Violet
end
/- LotusJoint -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

open Balsam (Session Plane)
structure Close (R : Bed) (o o' : Leaf) (z : ℝ) : Prop where
  bottom : -(1-o.m)*(1-o'.m)-2*eps ≤ z
  upper : ∃ r : ℝ, 0 ≤ r ∧ o.m*o'.m+z-4*eps ≤ r ∧ o.Arc R.A r ∧ o'.Arc R.A r
  proj : Projection o.S o'.S z o.y o'.y (R.A+eps)
  cube : CubicPair R o o' z

variable [NeZero n]
end
end Linnik2.Lotus.Violet
end
end

/- Ymix -/
section
/- LotusMix -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

structure Mix where
  α : ℝ
  μ : ℝ
  root : 0 ≤ α
  wall : 0 ≤ μ
  total : μ+0.225*α ≤ 1

def Mix.value (M : Mix) (v : Leaf) (z : ℝ) := v.V + M.μ*(z-v.V) + M.α*v.w₀

def Mix.fill (M : Mix) (b : (ZMod 35)ˣ) (W : Point n) (k : ℝ) :=
  fun i => (1-M.μ)+M.μ*Aspen.Violet.density b W k i+M.α*Madrone.Violet.root b i

variable [NeZero n]
open Aspen (PDF)

lemma Mix.pdf (M : Mix) (b : (ZMod 35)ˣ) (W : Point n) (hn : 12 ∣ n) (hk : 0.398 < x) :
    PDF (M.fill b W x) := by
  have h := Aspen.Violet.corrected b W hk
  constructor
  · intro i
    unfold fill
    linarith only [M.total,mul_nonneg M.wall (h.nn i),
      mul_le_mul_of_nonneg_left (Aspen.Violet.range_root b i).1 M.root]
  simp only [fill,expect_add_distrib,←mul_expect,expect_const univ_nonempty,h.sum,
    Aspen.Violet.root_zero hn,mul_zero,mul_one,add_zero,sub_add_cancel]

def Z (R : Bed) (o : Leaf) (k : ℝ) :=
  (k*o.V+o.w+Aspen.pad k*o.X)/(k+Aspen.pad k*R.x)

lemma Mix.read (M : Mix) (hn : 12 ∣ n) (hk : 0.398 < x) :
    selected (M.pdf b W hn hk).law n u =
      M.value (leaf b W u) (Z (bed b W) (leaf b W u) x) := by
  have h : Z (bed b W) (leaf b W u) x = selected (Aspen.Violet.corrected b W hk).law n u :=
    (Aspen.Violet.evaluate b W hk u).symm
  rw [value,h,PDF.score,PDF.score]
  simp only [fill,add_mul,mul_assoc,expect_add_distrib,←mul_expect,leaf,squared,Balsam.dot,sqv]
  ring


end
end Linnik2.Lotus.Violet
end
/- LotusPrice -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {p q m V J : ℝ}

structure Price where
  p : ℝ
  β : ℝ
  γ : ℝ
  k : ℝ
  pos : 0 < p
  slope : 0 ≤ β
  floor : 0 ≤ γ
  safe : 0.398 < k
  rho : Mix
  tax : Mix

def Price.z (F : Price) (R : Bed) (o : Leaf) := F.rho.value o (Z R o F.k)
def Price.taxed (F : Price) (R : Bed) (o : Leaf) := F.tax.value o (Z R o F.k)
def Price.due (F : Price) (R : Bed) (o : Leaf) :=
  o.Y - F.β*(1.18*F.taxed R o-(F.taxed R o)^2) - F.γ

def Leaf.orbit (o : Leaf) := o.m+0.4*o.V+0.15*o.J

structure Couple (R : Bed) (o o' : Leaf) (k : ℝ) : Prop where
  means : o.m+o'.m ≤ 1.350733
  motion : o.orbit+o'.orbit ≤ 1.670305
  twice : o.m+2*o.V+(o'.m+2*o'.V) ≤ 3.198811
  weight : o.V+o'.V ≤ 1.000001
  selected : Z R o k + Z R o' k ≤ 1.000001
  shared : ∃ r : ℝ, Close R o o' r

open Balsam (Plane)
variable [NeZero n] {A B : Plane 3 n}

def Price.offer (F : Price) (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n)
    (A B : Plane 3 n) : OfferAt n where
  rho := (F.rho.pdf b W hn F.safe).law
  tax := (F.tax.pdf b W hn F.safe).law
  sigma := (Aspen.Violet.corrected b W F.safe).law
  field := gauge hn b W |>.field
  width := fun _ => 1
  gauge := gauge hn b W
  second := Balsam.empty 2 n
  smooth := Balsam.empty 2 n
  raw := A
  filtered := B
  p := F.p/gain
  β := F.β/gain
  γ := F.γ/gain
  pos := div_pos F.pos Linnik2.Violet.gain_pos
  slope := div_nonneg F.slope Linnik2.Violet.gain_pos.le
  floor := div_nonneg F.floor Linnik2.Violet.gain_pos.le

lemma Price.debit (F : Price) (hn : 12 ∣ n) :
    Aspen.Violet.debit W (F.offer hn b W A B) u = F.due (bed b W) (leaf b W u) := by
  simp only [Aspen.Violet.debit,offer,due,trimmed,taxed,mul_div_cancel₀ _ Linnik2.Violet.gain_pos.ne']
  rw [Mix.read F.tax hn F.safe]
  rfl

lemma Price.score (F : Price) (hn : 12 ∣ n) :
    (F.offer hn b W A B).z u = F.z (bed b W) (leaf b W u) := F.rho.read hn F.safe


end
end Linnik2.Lotus.Violet
end
end

/- Yside -/
section
/- IrisAxis -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Linnik2.Lotus.IrisDual (twoRate quad_scale pair_scale QuadRule lift_square trimQ)
open Balsam (Wing Plane)
def high (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :=
  quad (Madrone.Violet.bin b W) (centre u)

structure Side (b : (ZMod 35)ˣ) (W : Point n) (x : ℝ) (cost : Leaf → ℝ)
    (A : Plane 2 n) : Prop where
  head : ∀ u, valid u → twoRate x * A.base u = high b W u
  extra : ∀ u, valid u → A.extra u = cost (leaf b W u)

lemma side_head {A : Plane 2 n} {F : Wing n} (hx : 0 ≤ x) (K : Balsam.Q n)
    (ha : F.Represents 2 (fun u => quad (scale x K) (centre u)) A) (hu : valid u) :
    twoRate x * A.base u = quad K (centre u) := by
  rw [twoRate,mul_assoc,(ha hu).1]
  change pad x * quad (scale x K) (centre u) = _
  rw [quad_scale,mul_div_cancel₀ _ (pad_pos hx).ne']

lemma raw_side (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Side b W ((bed b W).B^2) (fun _ => 0) A := by
  let K := Madrone.Violet.bin b W
  have h : var K ≤ (bed b W).B^2 := by
    rw [bed,sq_sqrt (dot_nonneg _)]
    exact (Balsam.dot_self K).symm.le
  obtain ⟨A,hA⟩ := Wing.raw_square _ (norm_scaled h)
  refine ⟨A,fun u hu => side_head (sq_nonneg _) K hA hu,?_⟩
  exact fun u hu => Wing.raw_extra hA hu

lemma smooth_side (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Side b W ((bed b W).P^2) slow A := by
  let K := Madrone.Violet.bin b W
  let σ := finRotate n
  have h : var (pair σ K) ≤ (bed b W).P^2 := by
    rw [bed,sq_sqrt (dot_nonneg _)]
    exact (Balsam.dot_self _).symm.le
  have ht := norm_scaled h
  rw [←pair_scale] at ht
  obtain ⟨A,hA⟩ := Wing.smoothed_square σ _ ht
  refine ⟨A,fun u hu => side_head (sq_nonneg _) K hA hu,?_⟩
  intro u hu
  rw [Wing.smooth_extra _ hA hu,slow,leaf_J]

end IrisDual

end
end Linnik2.Lotus.Violet
end
/- IrisTandem -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Linnik2.Lotus.IrisDual (twoRate quad_scale pair_scale QuadRule lift_square trimQ)
open Balsam (Plane)
variable {S T X Y Z L N C : ℝ} {A B : Plane 2 n} {cost : Leaf → ℝ}
def upper (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :=
  max 0 (high b W u)

lemma Side.joint (ha : Side b W x cost A) (hx : 0 ≤ x) (hr : x ≤ 110)
    (hu : valid u) (hv : valid v) (h : A.Price eps u v z) :
    ∃ r : ℝ, |r| ≤ √(cost (leaf b W u)+eps)*√(cost (leaf b W v)+eps) ∧
      QuadRule x (upper b W u) (upper b W v)
      ((leaf b W u).S+cost (leaf b W u)) ((leaf b W v).S+cost (leaf b W v)) z r := by
  obtain ⟨r,hr',hh⟩ := h
  rw [Plane.capacity,ha.extra _ hu,ha.extra _ hv] at hr'
  refine ⟨r,hr',?_⟩
  simp only [Plane.diagFee,Plane.scale,ha.extra _ hu,ha.extra _ hv] at hh
  rw [upper,upper,←ha.head _ hu,←ha.head _ hv]
  have he := eps_pos
  exact (lift_square hx hr hh).positive (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by positivity)

structure Sides (b : (ZMod 35)ˣ) (W : Point n) (A B : Plane 2 n) : Prop where
  raw : Side b W ((bed b W).B^2) (fun _ => 0) A
  smooth : Side b W ((bed b W).P^2) slow B

structure Squares (R : Bed) (o o' : Leaf) (L N z : ℝ) : Prop where
  raw : ∃ r, |r| ≤ eps ∧ QuadRule (R.B^2) L N o.S o'.S z r
  smooth : ∃ r, |r| ≤ √(slow o+eps)*√(slow o'+eps) ∧
    QuadRule (R.P^2) L N o.G o'.G z r

theorem sides (b : (ZMod 35)ˣ) (W : Point n) : ∃ A B, Sides b W A B := by
  obtain ⟨A,hA⟩ := raw_side b W
  obtain ⟨B,hB⟩ := smooth_side b W
  exact ⟨A,B,hA,hB⟩

lemma Sides.both (h : Sides b W A B) (hR : (bed b W).Legal)
    (hu : valid u) (hv : valid v) (ha : A.Price eps u v z) (hb : B.Price eps u v z) :
    Squares (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) z := by
  have hB : (bed b W).B^2 ≤ 110 := by
    linarith only [hR.inner.high,hR.sum,hR.q,hR.c,sq_nonneg ((bed b W).P)]
  have hP : (bed b W).P^2 ≤ 110 := by
    linarith only [hR.inner.high,hR.sum,hR.q,hR.c,sq_nonneg ((bed b W).B)]
  refine ⟨?_,h.smooth.joint (sq_nonneg _) hP hu hv hb⟩
  simpa only [zero_add,add_zero,Real.mul_self_sqrt eps_pos.le] using!
    h.raw.joint (sq_nonneg _) hB hu hv ha

end IrisDual

end
end Linnik2.Lotus.Violet
end
/- IrisLimit -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Linnik2.Lotus.IrisDual (twoRate quad_scale pair_scale QuadRule lift_square trimQ)
open Larch (fourPay threePay extraPay plusPay)
def four (R : Bed) (o : Leaf) (q : ℝ) (t : ℝ) :=
  let x := o.m*t
  fourPay R.D o.m o.V o.y o.w (max o.B (-0.051*o.S)+q) o.total (o.bend R (2*(o.m-x))) x

structure Limit (R : Bed) (o : Leaf) (q : ℝ) : Prop where
  cap : o.Y ≤ R.D
  a : o.Y ≤ four R o q 0
  b : o.Y ≤ four R o q 0.16
  c : o.Y ≤ four R o q 0.33
  d : o.Y ≤ four R o q 0.5
  three : o.Y ≤ threePay R.D o.m o.y (max o.B (-0.051*o.S)+q) o.total
  edge : 1/3 ≤ o.m → o.Y ≤ extraPay R.D o.m o.y (max o.B (-0.051*o.S)+q) o.total
  plus : 3/8 ≤ o.m → o.Y ≤ plusPay R.D o.m o.V o.y o.w (max o.B (-0.051*o.S)+q) o.total (o.bend R (-1/2))

variable [NeZero n]
lemma high_cost (hW : Regular W) :
    two W (centre u) ≤ max (leaf b W u).B (-0.051*(leaf b W u).S)+upper b W u := by
  rw [Madrone.Violet.two_eq (f:=centre u) b hW (Larch.mass_zero u)]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

lemma high_box (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :
    0 ≤ upper b W u ∧ upper b W u ≤ (bed b W).cover (leaf b W u).S (leaf b W u).J := by
  rw [leaf_S,leaf_J]
  have h : 0 ≤ var (centre u) := expect_nonneg fun _ _ => sq_nonneg _
  have h' := Tamarack.energy_nn (finRotate n) (centre u)
  exact ⟨le_max_left _ _,max_le (le_min (mul_nonneg (sqrt_nonneg _) h)
      (mul_nonneg (sqrt_nonneg _) h')) (le_min (quad_le _ _) (smooth_le _ _ _))⟩

lemma scan (hn : 12 ∣ n) (hW : Regular W) (hu : valid u) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (leaf b W u).Y ≤ fourPay (base W) (plain n u) (squared n u) (tilt W u)
        (tilt W (sqv u)) (two W (centre u)) (three W (centre u))
        (two W (Larch.bend u (plain n u*t))) (plain n u*t)) :
    (leaf b W u).Y ≤ four (bed b W) (leaf b W u) (upper b W u) t := by
  have hm := (Mulberry.mean_mem hu).1
  have hl := cut_le hn b hW hu (2*(plain n u-plain n u*t))
  rw [←Larch.bend_cut] at hl
  exact h.trans (mono_four ⟨mul_nonneg hm ht.1,mul_le_of_le_one_right hm ht.2⟩
    (high_cost hW) (leaf_three hW) hl)

theorem limit (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W) (hu : valid u) :
    Limit (bed b W) (leaf b W u) (upper b W u) := by
  have h := (Madrone.Violet.menu_eq u hW).le
  simp only [Larch.pick,le_min_iff] at h
  obtain ⟨hc,⟨ha,hb⟩,⟨hd,he⟩,h₃,h₄,h₅⟩ := h
  have hq := high_cost (b:=b) (u:=u) hW
  have ht := leaf_three (b:=b) (u:=u) hW
  have hl := cut_le hn b hW hu (-1/2)
  rw [←Larch.rise_cut] at hl
  exact ⟨hc,scan hn hW hu (by constructor <;> norm_num) ha,
    scan hn hW hu (by constructor <;> norm_num) hb,
    scan hn hW hu (by constructor <;> norm_num) hd,
    scan hn hW hu (by constructor <;> norm_num) he,
    h₃.trans (mono_three (Mulberry.mean_mem hu).1 hq ht),
    fun hp => h₄.trans (mono_extra hp hq ht),fun hp => h₅.trans (mono_plus hp hq ht hl)⟩

end IrisDual

end
end Linnik2.Lotus.Violet
end
end

/- Yphase -/
section
namespace Linnik2.Lotus.Violet.Lupin
open Finset Real
open Finch.Gannet.Canopy.Mulberry (error)
open Cinnamon (time)
open scoped Classical BigOperators
noncomputable section

def column (r : Fin 12) : (ZMod 35)ˣ := (ZMod.unitOfCoprime 33 (by decide))^r.val

lemma col_key : ∀ r, Caper.clockKey (column r).val = Mint.mul r * (Mint.start false:ℕ) :=
  by decide +kernel

def NUM : Fin 12 → ℤ := ![153357559,66380515,-45436323,-88310567,-203252681,-129814365,
   -133562963,-52501367,58169319,61123795,181981357,133209753]
def coeff (r : Fin 12) : ℝ := NUM r /16128384

lemma cert_l : ∀ t : Fin 12, (∑ r : Fin 12, |NUM (r-t)|) ≤ 82*16128384 := by
  decide +kernel
lemma cert_m : ∀ t i : Fin 12,
    (∑ r : Fin 12, NUM (r-t) * Mint.stem false (i-r)) =
    (if t = i then 11 else -1) * (1344032*735) := by decide +kernel

lemma coeff_mass (t : Fin 12) : (∑ r : Fin 12, |coeff (r-t)|) ≤ 82 := by
  have h : (↑(∑ r : Fin 12, |NUM (r-t)|) : ℝ) ≤ 82*16128384 := by exact_mod_cast cert_l t
  simp only [Int.cast_sum,Int.cast_abs] at h
  simp only [coeff,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16128384),←sum_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<16128384)).mpr h

lemma phase_key {n : ℕ} (r : Fin 12) (i : Fin n) :
    Balsam.phase (column r) i = Mint.stem false (time 12 i-r) / (735:ℝ) := by
  rw [Balsam.phase,col_key,←Mint.core,←Mint.score_orbit false r (time 12 i-r),sub_add_cancel]

lemma indicator {n : ℕ} (t : Fin 12) (i : Fin n) :
    (if t = time 12 i then (1:ℝ) else 0) =
    1/12 + ∑ r : Fin 12, coeff (r-t) * Balsam.phase (column r) i := by
  have he := congrArg (fun z : ℤ => (z:ℝ)) (cert_m t (time 12 i))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at he
  simp only [phase_key,coeff,div_mul_div_comm,←sum_div]
  split_ifs at * <;> linarith only [he]

variable {d n : ℕ} {f : Fin n → ℝ} {c : Fin d → Fin n} {a : ℝ}

lemma error_bound (h : 0 ≤ a) (h₀ : |error f c| ≤ a)
    (h₁ : ∀ r, |error (fun i => Balsam.phase (column r) i*f i) c| ≤ a) (t : Fin 12) :
    |error (fun i => (if t = time 12 i then (1:ℝ) else 0) * f i) c| ≤ 83*a := by
  have eq : error (fun i => (if t = time 12 i then (1:ℝ) else 0) * f i) c =
      (1/12)*error f c + ∑ r, coeff (r-t)*error (fun i => Balsam.phase (column r) i*f i) c := by
    simp only [indicator,error,add_mul,sum_mul,mul_assoc,expect_add_distrib,expect_sum_comm,
      ←mul_expect,mul_sub,sum_sub_distrib]
    ring
  rw [eq]
  refine (abs_add_le ..).trans ?_
  have ht : |∑ r, coeff (r-t)*error (fun i => Balsam.phase (column r) i*f i) c| ≤ 82*a := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun i => |coeff (i-t)| * a) fun i _ => ?_).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h₁ i) (abs_nonneg _)
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (coeff_mass t) h
  rw [abs_mul,abs_of_pos (by norm_num : 0 < (1:ℝ)/12)]
  linarith only [h,h₀,ht]

lemma transfer (h : 0 ≤ a) (h₀ : |error f c| ≤ a)
    (h₁ : ∀ r, |error (fun i => Balsam.phase (column r) i*f i) c| ≤ a)
    (H : Fin 12 → ℝ) (hh : ∀ t, |H t| ≤ 1) :
    |error (fun i => H (time 12 i)*f i) c| ≤ 996*a := by
  let z (t : Fin 12) (i : Fin n) := (if t = time 12 i then (1:ℝ) else 0)*f i
  have he (i : Fin n) : H (time 12 i)*f i = ∑ t, H t*z t i := by simp [z]
  have eq : error (fun i => H (time 12 i)*f i) c = ∑ t, H t*error (z t) c := by
    simp only [error,he,expect_sum_comm,←mul_expect,mul_sub,sum_sub_distrib]
  rw [eq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => 83*a) fun t _ => ?_).trans ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hh t)).trans (error_bound h h₀ h₁ t)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end Linnik2.Lotus.Violet.Lupin
end

/- Ywatch -/
section
/- LupinListen -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable [NeZero n] {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}

lemma root_precise (hn : 12 ∣ n) (b : (ZMod 35)ˣ) :
    (𝔼 i : Fin n, root b i ^ 2) = 2726592/(12*2765^2) := by
  obtain ⟨e,r,h⟩ := Mint.Violet.score_exists (Caper.valid35 b).1 (Caper.valid35 b).2.1
    (Caper.valid35 b).2.2
  have he : (𝔼 i : Fin n, root b i ^ 2) = (𝔼 i, Mint.Violet.core e i ^ 2) := by
    unfold root
    rw [Cinnamon.time_mean hn (fun a => (Mint.Violet.score (Caper.clockKey b.val) a)^2)]
    exact Fintype.expect_equiv (Equiv.subRight r) _ _ (fun i => congrArg (· ^ 2) (h i))
  rw [he]
  simp only [Mint.Violet.core,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_pow,←sum_div,←Int.cast_pow,←Int.cast_sum,Mint.Violet.square_stem]
  norm_num

omit [NeZero n] in
lemma A_le {R : Bed} (h : R.Legal) : R.A ≤ 32 := by
  unfold Bed.A
  linarith only [h.inner.first,h.inner.corr,sq_nonneg (R.l-5.3)]

omit [NeZero n] in
lemma plain_old (b₁ : (ZMod 35)ˣ) (h : (watch (gauge hn b W)).record fine u c) (p : Fin 7) (q : Fin 5) :
    |error (fun i => Madrone.root b₁ i^q.val * u i^p.val) c| ≤ fine := by
  simpa only [error,watch,Balsam.listen,Balsam.phase,Bool.false_eq_true,↓reduceIte,
    one_mul,Madrone.root] using h.error_le fine_pos (b₁,p,q,false)

lemma wall_old (b₁ : (ZMod 35)ˣ) (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) (p : Fin 7) (q : Fin 5) :
    |error (fun i => wall W i * (Madrone.root b₁ i^q.val * u i^p.val)) c| ≤ 6*fine := by
  have he := h.error_le fine_pos (b₁,p,q,true)
  have ha := A_nonneg hn b W
  have hp := pad_pos ha
  have hm : pad (bed b W).A ≤ 6 := by
    have hsq := pad_sq ha
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hsq]
    unfold eps
    linarith only [A_le hR]
  simp only [watch,Balsam.listen,Balsam.phase,error,gauge,Aspen.supply_self,
    scale,↓reduceIte,div_mul_eq_mul_div,←expect_div,←sub_div,abs_div,abs_of_pos hp] at he
  refine ((div_le_iff₀ hp).mp he).trans ?_
  rw [mul_comm fine]
  exact mul_le_mul_of_nonneg_right hm fine_pos.le


lemma power_cap (b : (ZMod 35)ˣ) (q : Fin 5) (t : Fin 12) :
    |Mint.Violet.score (Caper.clockKey b.val) t ^ q.val| ≤ 1 := by
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  obtain ⟨h₃,h₅,h₇⟩ := Caper.valid35 b
  obtain ⟨r,i,h⟩ := Mint.Violet.score_exists h₃ h₅ h₇
  rw [h,abs_le]
  have ha := Mint.Violet.ranged r (t-i)
  constructor <;> linarith only [ha.1,ha.2]

omit [NeZero n] in
lemma plain_read (h : (watch (gauge hn b W)).record fine u c) (p : Fin 7) (q : Fin 5) :
    |error (fun i => root b i^q.val * u i^p.val) c| ≤ 996*fine := by
  apply transfer (f:=fun i => u i^p.val) fine_pos.le _ _ _ (power_cap b q)
  · simpa only [Fin.val_zero,pow_zero,one_mul] using plain_old b h p 0
  intro r
  simpa only [Fin.val_one,pow_one,Madrone.root,Balsam.phase] using plain_old (column r) h p 1

lemma wall_read (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) (p : Fin 7) (q : Fin 5) :
    |error (fun i => wall W i * (root b i^q.val * u i^p.val)) c| ≤ 996*(6*fine) := by
  have h₀ : |error (fun i => wall W i * u i^p.val) c| ≤ 6*fine := by
    simpa only [Fin.val_zero,pow_zero,one_mul] using wall_old b h hR p 0
  have h₁ (r) : |error (fun i => Balsam.phase (column r) i*(wall W i * u i^p.val)) c| ≤ 6*fine := by
    simpa only [Fin.val_one,pow_one,Madrone.root,Balsam.phase,mul_left_comm (wall W _)]
      using wall_old (column r) h hR p 1
  simpa only [root,mul_left_comm (wall W _)]
    using transfer (by norm_num [fine]) h₀ h₁ _ (power_cap b q)

end Lupin

end
end Linnik2.Lotus.Violet
end
/- LupinReads -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}
def fuzz : ℝ := 0.000000000001

structure Sight (o : Leaf) (u g a : Fin d → ℝ) : Prop where
  box : ∀ i, u i ∈ Set.Icc (0:ℝ) 1
  m : |(𝔼 i, u i) - o.m| ≤ fuzz
  V : |(𝔼 i, u i^2) - o.V| ≤ fuzz
  H : |(𝔼 i, u i^3) - o.H| ≤ fuzz
  K : |(𝔼 i, u i^4) - o.K| ≤ fuzz
  y₀ : |(𝔼 i, g i*u i) - o.y₀| ≤ fuzz
  w₀ : |(𝔼 i, g i*u i^2) - o.w₀| ≤ fuzz
  y : |(𝔼 i, a i*u i) - o.y| ≤ fuzz
  w : |(𝔼 i, a i*u i^2) - o.w| ≤ fuzz

variable [NeZero n]
lemma sight (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) (hu : valid u) :
    Sight (leaf b W u) (u ∘ c) (root b ∘ c) (wall W ∘ c) := by
  have h₁ (p : Fin 7) (q : Fin 5) := (plain_read h p q).trans
    (show 996*fine ≤ fuzz by norm_num [fine,fuzz])
  have h₂ (p : Fin 7) := (wall_read h hR p 0).trans
    (show 996*(6*fine) ≤ fuzz by norm_num [fine,fuzz])
  refine ⟨fun i => hu.2 _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul] using! h₁ 1 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 2 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 3 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 4 0
  · simpa only [error,Fin.val_one,pow_one] using! h₁ 1 1
  · simpa only [error,Fin.val_one,pow_one] using! h₁ 2 1
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul] using! h₂ 1
  simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₂ 2

end Lupin

end
end Linnik2.Lotus.Violet
end
/- LupinPools -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}
def rms : ℝ := 2726592/(12*2765^2)

structure Fields (R : Bed) (g a : Fin d → ℝ) : Prop where
  box : ∀ i, g i ∈ Set.Icc (-0.225:ℝ) 0.271
  g0 : |𝔼 i, g i| ≤ fuzz
  a0 : |𝔼 i, a i| ≤ fuzz
  gg : |(𝔼 i, g i^2) - rms| ≤ fuzz
  ag : |(𝔼 i, a i*g i) - (rms+0.17240*R.l)| ≤ fuzz
  aa : (𝔼 i, a i^2) ≤ R.A + 0.000000001

variable [NeZero n]

lemma mixed_base (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) :
    (𝔼 i, wall W i * root b i) = rms+0.17240*(bed b W).l := by
  rw [←corr_eq]
  have e (i : Fin n) : wall W i * root b i = root b i^2+root b i * gap b W i := by
    unfold gap
    ring
  simp only [e,expect_add_distrib,root_precise hn,rms,Balsam.dot]

lemma wall_bound (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) :
    (𝔼 i, (wall W ∘ c) i^2) ≤ (bed b W).A + 0.000000001 := by
  have h₁ := h.2
  have ha := A_nonneg hn b W
  have hp := add_pos_of_nonneg_of_pos ha eps_pos
  change (𝔼 i, (gauge hn b W).field n (c i)^2) ≤ 1+fine at h₁
  simp only [gauge,Aspen.supply_self,scale,div_pow,←expect_div,pad_sq ha] at h₁
  refine ((div_le_iff₀ hp).mp h₁).trans ?_
  have h₂ := A_le hR
  unfold eps fine
  linarith only [h₂]

lemma fields (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) :
    Fields (bed b W) (root b ∘ c) (wall W ∘ c) := by
  have h₁ (q : Fin 5) := (plain_read h 0 q).trans
    (show 996*fine ≤ fuzz by norm_num [fine,fuzz])
  have h₂ (q : Fin 5) := (wall_read h hR 0 q).trans
    (show 996*(6*fine) ≤ fuzz by norm_num [fine,fuzz])
  refine ⟨fun i => Aspen.Violet.range_root _ _,?_,?_,?_,?_,wall_bound h hR⟩
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_one,pow_zero,mul_one,
      Aspen.Violet.root_zero hn,sub_zero] using! h₁ 1
  · simpa only [error,Fin.val_zero,pow_zero,mul_one,Aspen.Violet.wall_zero,sub_zero] using! h₂ 0
  · have he := h₁ 2
    simp only [error,Fin.val_zero,pow_zero,mul_one] at he
    unfold rms
    rw [←root_precise hn b]
    exact he
  simpa only [error,Fin.val_zero,Fin.val_one,pow_one,pow_zero,mul_one,
    mixed_base hn] using! h₂ 1

end Lupin

end
end Linnik2.Lotus.Violet
end
/- LupinDisk -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
open Balsam (watch fine fine_pos cross AtSample)
variable {R : Bed} {o o' : Leaf}

structure Disk (R : Bed) (o o' : Leaf) (z : ℝ) (d : ℕ) (u v g a : Fin d → ℝ) : Prop where
  left : Sight o u g a
  right : Sight o' v g a
  field : Fields R g a
  joint : ∀ i, u i^2+v i^2 ≤ 1+fine^2
  cov : |(𝔼 i, u i*v i) - (o.m*o'.m+z)| ≤ 2*fuzz

def Common (R : Bed) (o o' : Leaf) (z : ℝ) :=
  ∃ (d : ℕ) (_ : NeZero d) (u v g a : Fin d → ℝ), Disk R o o' z d u v g a

lemma covariance {d : ℕ} [NeZero d] {u v g a : Fin d → ℝ}
    (hu : Sight o u g a) (hv : Sight o' v g a)
    (hm : o.m ∈ Set.Icc (0:ℝ) 1) (hn : o'.m ∈ Set.Icc (0:ℝ) 1) :
    |(𝔼 i, u i*v i) - (o.m*o'.m+(𝔼 i, (u i-o.m)*(v i-o'.m)))| ≤ 2*fuzz := by
  have h := Balsam.abs_add_mul (a:=o'.m) (b:=o.m) hu.m hv.m
  rw [abs_of_nonneg hn.1,abs_of_nonneg hm.1] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hm.2,hn.2] : o'.m + o.m ≤ 2) (by norm_num [fuzz])))
  simp only [sub_mul,mul_sub,expect_sub_distrib,←mul_expect,←expect_mul,
    expect_const univ_nonempty]
  exact le_of_eq (congrArg _ (by ring))

variable [NeZero n]
lemma common (hn : 12 ∣ n) (hR : (bed b W).Legal) (hu : valid u) (hv : valid v)
    (h : AtSample (gauge hn b W) u v z) :
    Common (bed b W) (leaf b W u) (leaf b W v) z := by
  obtain ⟨d,hd,c,rfl,h₁,h₂,h₃⟩ := h
  have ha := sight h₁ hR hu
  have hb := sight h₂ hR hv
  exact ⟨d,hd,_,_,_,_,ha,hb,fields h₁ hR,h₃,
    covariance ha hb (Mulberry.mean_mem hu) (Mulberry.mean_mem hv)⟩

end Lupin

end
end Linnik2.Lotus.Violet
end
end

/- Yrate -/
section
/- LupinRate -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
variable {R : Bed}

def high (R : Bed) :=
  0.10638+0.014*R.l+0.018*R.x+0.105*R.delta-0.49*R.U+0.12*R.delta^2

def low (R : Bed) :=
  0.0604+0.014*R.l+0.045*R.x+0.0544*R.delta+0.106*R.U+0.071*R.delta^2

def rebate (R : Bed) :=
  0.00024+0.003*R.x+0.00018*R.delta+0.01*R.U+0.002*R.delta^2

def rate (R : Bed) := max (high R) (low R)
def slope (R : Bed) := (R.budget-2.2043*rate R-4.09754*rebate R)/1.27101
def Core (R : Bed) : Prop := R.U+0.073*R.x+0.08*R.delta^2-0.024*R.l ≤ 0.022

lemma base_le (h : R.Legal) : 0.8148*R.D ≤ R.budget := by
  unfold Bed.budget Aspen.Violet.budget
  linarith only [h.inner.left,h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.D-1)]

lemma positive (h : R.Legal) : 0 < rate R := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold low
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg (R.l+0.014/0.09),
    sq_nonneg (R.delta+0.0544/0.142)]

lemma floor_nn (h : R.Legal) : 0 ≤ rebate R := by
  unfold rebate
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.delta+0.045)]

lemma slope_nn (h : R.Legal) : 0 ≤ slope R := by
  unfold slope rate Bed.budget Aspen.Violet.budget
  refine div_nonneg ?_ (by norm_num)
  rcases le_total (low R) (high R) with h₁|h₁
  · rw [max_eq_left h₁]
    unfold rebate high Bed.delta
    linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.D-1),
      sq_nonneg (R.l-0.15),sq_nonneg (R.D-1+0.8)]
  rw [max_eq_right h₁]
  unfold rebate low Bed.delta
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.D-1),
    sq_nonneg (R.l-0.15),sq_nonneg (R.D-1+0.8)]

lemma bill (R : Bed) : 2.2043*rate R+1.27101*slope R+4.09754*rebate R = R.budget := by
  unfold slope
  ring

end Lupin

end
end Linnik2.Lotus.Violet
end
/- LupinZones -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace Lupin
variable {R : Bed}

lemma core_range (h : R.Legal) (hc : Core R) :
    R.U ≤ 0.024 ∧ R.x ≤ 0.56 ∧ -0.55 ≤ R.delta ∧ R.delta ≤ 0.55 ∧ low R ≤ high R := by
  have hx := h.inner.corr
  have hu := h.inner.charge
  have hl := sq_nonneg (R.l-0.024/0.146)
  have hd := sq_nonneg R.delta
  unfold Core at hc
  have h₁ : R.U+0.08*R.delta^2 ≤ 0.024 := by
    linarith only [hc,hx,hl]
  refine ⟨by linarith only [h₁,hd],?_,?_,?_,?_⟩
  · linarith only [hc,hx,hu,hd,sq_nonneg (R.l-0.74)]
  · linarith only [h₁,hu,sq_nonneg (R.delta+0.55)]
  · linarith only [h₁,hu,sq_nonneg (R.delta-0.55)]
  unfold low high
  linarith only [hc,hx,hu,hd,sq_nonneg (R.delta+0.3),
    sq_nonneg (R.l-0.55),sq_nonneg R.l]

def intensity (R : Bed) : ℝ := by
  classical
  exact if Core R then 0.32 else 0

lemma intensity_core (hc : Core R) : intensity R = 0.32 := ite_eq_left hc
lemma intensity_rest (hc : ¬Core R) : intensity R = 0 := ite_eq_right hc

def tariff (h : R.Legal) : Price where
  p := rate R
  β := slope R
  γ := rebate R
  k := 1.1
  pos := positive h
  slope := slope_nn h
  floor := floor_nn h
  safe := by norm_num
  rho := ⟨0,1,le_rfl,by norm_num,by norm_num⟩
  tax := ⟨intensity R,0.5,by unfold intensity; split <;> norm_num,by norm_num,
    by unfold intensity; split <;> norm_num⟩

def duty (R : Bed) (o : Leaf) :=
  o.Y - slope R*(1.18-(o.V+0.5*(Z R o 1.1-o.V)+intensity R*o.w₀))*(o.V+0.5*(Z R o 1.1-o.V)+intensity R*o.w₀) - rebate R

lemma debit (h : R.Legal) (o : Leaf) : (tariff h).due R o = duty R o := by
  simp only [Price.due,Price.taxed,Mix.value,tariff,duty]
  ring

lemma score (h : R.Legal) (o : Leaf) : (tariff h).z R o = Z R o 1.1 := by
  simp only [Price.z,Mix.value,tariff,one_mul,zero_mul,add_zero]
  ring

end Lupin

end
end Linnik2.Lotus.Violet
end
end

/- Yiris -/
section
/- IrisLeaves -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual

structure Layer (R : Bed) (o : Leaf) (q : ℝ) : Prop where
  base : Rules R o
  cuts : Iris.Faces o.m o.V o.J o.H o.K
  sq : 0 ≤ q ∧ q ≤ R.cover o.S o.J
  high : Limit R o q

structure Two (R : Bed) (o o' : Leaf) (q q' k : ℝ) : Prop where
  pair : Couple R o o' k
  witness : ∃ z : ℝ, Close R o o' z ∧ Lupin.Common R o o' z ∧ Squares R o o' q q' z

def Single := ∀ (R : Bed), R.Legal → ∀ (o : Leaf) (q : ℝ), Layer R o q →
  Lupin.duty R o ≤ Lupin.rate R

def Pair := ∀ (R : Bed), R.Legal → ∀ (o o' : Leaf) (q q' : ℝ),
    Layer R o q → Layer R o' q' → Two R o o' q q' 1.1 →
    ∀ r : ℝ, 0 ≤ r → r < Lupin.rate R → Lupin.rate R-(1-Z R o 1.1)*r ≤ Lupin.duty R o →
    Z R o' 1.1*r < Lupin.duty R o' → False

variable [NeZero n]
lemma layer (hn : 2520 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W) (hu : fair u) :
    Layer (bed b W) (leaf b W u) (upper b W u) :=
  ⟨rules hn b hW hu,Iris.faces hu,high_box b W u,
   limit (dvd_trans (by decide : 12 ∣ 2520) hn) b hW hu.1⟩

end IrisDual

end
end Linnik2.Lotus.Violet
end
/- IrisLink -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Balsam (Plane Session)
variable [NeZero n] {F : Price} {A B : Plane 2 n} {C D : Plane 3 n}

def offer (F : Price) (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n)
    (A B : Plane 2 n) (C D : Plane 3 n) : OfferAt n :=
  { F.offer hn b W C D with second := A, smooth := B }

lemma shared (hn : 12 ∣ n) (hR : (bed b W).Legal) (hp : Axes b W C D)
    (hq : Sides b W A B) (hu : valid u) (hv : valid v)
    (h : Session (gauge hn b W) A B C D eps u v) :
    ∃ z, Close (bed b W) (leaf b W u) (leaf b W v) z ∧
      Lupin.Common (bed b W) (leaf b W u) (leaf b W v) z ∧
      Squares (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) z := by
  obtain ⟨z,hz,hg,ha,hb,hc,hd⟩ := h
  refine ⟨z,⟨?_,?_,projected hn hu hv hz,hp.both hR hu hv hc hd⟩,
    Lupin.common hn hR hu hv hg,hq.both hR hu hv ha hb⟩
  · have hlo := (neg_le_neg (min_le_left _ _)).trans hz.1
    simp only [leaf]
    linarith only [hlo]
  have h₁ := hz.2.trans (min_le_left _ _)
  let r := max 0 (plain n u*plain n v+z-4*eps)
  have hr : 0 ≤ r := le_max_left _ _
  refine ⟨r,hr,le_max_right _ _,arc_real hn hu hr ?_,arc_real hn hv hr ?_⟩
  · refine max_le (by exact sqrt_nonneg _) ?_
    linarith only [h₁,min_le_left ((gauge hn b W).rim u) ((gauge hn b W).rim v)]
  refine max_le (by exact sqrt_nonneg _) ?_
  linarith only [h₁,min_le_right ((gauge hn b W).rim u) ((gauge hn b W).rim v)]

lemma together (hn : 12 ∣ n) (hR : (bed b W).Legal) (hp : Axes b W C D)
    (hq : Sides b W A B) (hu : fair u) (hv : fair v)
    (h : (offer F hn b W A B C D).MayPair u v) :
    Two (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) F.k := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := paired hu hv h
  have hs := shared hn hR hp hq hu.1 hv.1 h.2
  obtain ⟨z,hz,_⟩ := hs
  refine ⟨⟨h₁,h₂,h₃,h₄,?_,z,hz⟩,shared hn hR hp hq hu.1 hv.1 h.2⟩
  change selected (Aspen.Violet.corrected b W F.safe).law n u +
    selected (Aspen.Violet.corrected b W F.safe).law n v ≤ _ at h₅
  rw [Aspen.Violet.evaluate b W F.safe u,Aspen.Violet.evaluate b W F.safe v] at h₅
  exact h₅

end IrisDual

end
end Linnik2.Lotus.Violet
end
/- IrisFinish -/
section
namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}

open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}
namespace IrisDual
open Balsam (Plane)
open Linnik2.Lotus.Violet.Lupin (tariff)
variable [NeZero n] {F : Price} {A B : Plane 2 n} {C D : Plane 3 n}

lemma debit (hn : 12 ∣ n) :
    Aspen.Violet.debit W (offer F hn b W A B C D) u = F.due (bed b W) (leaf b W u) :=
  F.debit (A:=C) (B:=D) hn

lemma score (hn : 12 ∣ n) :
    (offer F hn b W A B C D).z u = F.z (bed b W) (leaf b W u) :=
  F.score (A:=C) (B:=D) hn

lemma terms (hs : Single) (hp : Pair) (hn : 2520 ∣ n) (hk : 12 ∣ n) (hW : Regular W)
    (hC : Axes b W C D) (hB : Sides b W A B) (hR : (bed b W).Legal) :
    Aspen.Violet.Terms W (offer (tariff hR) hk b W A B C D) := by
  have he : gain*(offer (tariff hR) hk b W A B C D).p = Lupin.rate (bed b W) :=
    mul_div_cancel₀ _ Linnik2.Violet.gain_pos.ne'
  constructor
  · intro u hu
    rw [debit,he,Lupin.debit]
    exact hs _ hR _ _ (layer hn b hW hu)
  intro u v hu hv huv r hr
  rw [he] at hr
  rw [debit,debit,he,score,score,Lupin.debit,Lupin.debit,Lupin.score,Lupin.score]
  exact or_iff_not_imp_left.mpr fun h₁ =>
    le_of_not_gt fun h₂ => hp _ hR _ _ _ _ (layer hn b hW hu) (layer hn b hW hv)
      (together hk hR hC hB hu hv huv) r hr.1 hr.2 (not_lt.mp h₁) h₂

lemma valid_price (hs : Single) (hp : Pair) (hn : 2520 ∣ n) (hW : Regular W)
    (hR : (bed b W).Legal) : ValidPrice W (amount b W / gain) := by
  obtain ⟨C,D,hC⟩ := axes b W
  obtain ⟨A,B,hB⟩ := sides b W
  have hk := dvd_trans (by decide : 12 ∣ 2520) hn
  apply (terms hs hp hn hk hW hC hB hR).valid
  rw [←bed_budget hk]
  refine le_trans ?_ (Lupin.bill _).le
  rw [OfferAt.quote]
  simp only [offer,Price.offer,tariff,mul_add,←mul_assoc,mul_div_cancel₀ _ Linnik2.Violet.gain_pos.ne']
  exact le_of_eq (by ring)

theorem schedule (hs : Single) (hp : Pair) : Madrone.Violet.Schedule := by
  apply Aspen.Violet.Middle.schedule
  intro n _ hn b W hW hb
  exact valid_price hs hp hn hW (lawful hb)

end IrisDual

end
end Linnik2.Lotus.Violet
end
end
