import Conjectures.Bsd.ClosureUpperFlatsV1
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCube
import Mathlib.InformationTheory.Hamming

/-!
Proof of `Conjectures.Bsd.UpperFlatsV1.EucFrameAPIProp` (`L-bsd-upper-flats-euc-frame-api-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/HeckeWeil/Flats/Euc/{Tools,Fill,Cube,Parallel,Cycle,Beacon,Orientation}.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsEucFrameApiV1Proof

open Filter Topology Finset AffineMap
open scoped BigOperators
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Tensor
open ErhDzBsd.NumberTheory.Transcendence.Tensor.WireGeometry
open ErhDzBsd.NumberTheory.Transcendence.Schanuel
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
open Conjectures.Bsd.UpperFlatsV1

variable [Laws]
local instance : Geometry ℚ := geometry (Rat.castHom ℂ)


/-! ### From Euc/Tools.lean -/
section
variable {S : Type} (p : Price ℚ S)


lemma wl : WireLaws p.d := Geometry.wirelaws p

lemma d_comm (x y : S) : p.d x y = p.d y x := (wl p).comm x y

lemma d_self (x : S) : p.d x x = 0 := (wl p).self x

lemma d_tri (x y z : S) : p.d x z ≤ p.d x y + p.d y z := (wl p).triangle x y z

lemma d_nn (x y : S) : 0 ≤ p.d x y := by
  linarith [d_tri p x y x, d_comm p x y, d_self p x]

lemma d_rect (x y z w : S) :
    p.d x w ≤ p.d x y + p.d y z + p.d z w := by
  linarith [d_tri p x z w, d_tri p x y z]

/-- CAT inequality for a site on a segment, as seen from `z`. -/
lemma d_cmp {a b c : S} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : Between p.d a b c t) (z : S) :
    p.d c z ^ 2 ≤ (1 - t) * p.d a z ^ 2 + t * p.d b z ^ 2 - t * (1 - t) * p.d a b ^ 2 := by
  let q : Price ℚ (Fin 4) := p.pull ![a, b, c, z]
  simpa [q] using (family ℚ).cat (d := q.d) ⟨q, rfl⟩ ht (x := 0) (y := 1) (o := 2)
    (by simpa [q, Between] using h) 3

lemma d_mid {a b c : S} (h : Between p.d a b c (1 / 2)) (z : S) :
    4 * p.d c z ^ 2 + p.d a b ^ 2 ≤ 2 * (p.d a z ^ 2 + p.d b z ^ 2) := by
  linarith [d_cmp p (by constructor <;> norm_num) h z]

/-- Quadruple inequality: sum of squared diagonals ≤ sum of squared sides (via adding a
midpoint). -/
lemma d_quad (a b c d : S) :
    p.d a b ^ 2 + p.d c d ^ 2 ≤
      p.d a c ^ 2 + p.d b c ^ 2 + p.d b d ^ 2 + p.d a d ^ 2 := by
  let r : Price ℚ (Fin 4) := p.pull ![a, b, c, d]
  obtain ⟨q, e, h⟩ := addSite r 0 1 (t := 1 / 2) (by constructor <;> norm_num)
  have s : (q.pull some).d 0 1 ^ 2 + (q.pull some).d 2 3 ^ 2 ≤
      (q.pull some).d 0 2 ^ 2 + (q.pull some).d 1 2 ^ 2 +
      (q.pull some).d 1 3 ^ 2 + (q.pull some).d 0 3 ^ 2 := by
    simp only [Price.d_pull]
    have t := pow_le_pow_left₀ (d_nn q _ _) (d_tri q (some 2) none (some 3)) 2
    rw [d_comm q _ none] at t
    linarith [d_mid q h (some 2), d_mid q h (some 3),
      sq_nonneg (q.d none (some 2) - q.d none (some 3))]
  rw [e] at s
  simpa [r] using s

/-- No extra constraints in the wire family. -/
def free (F : Family) : Constraint F Empty where
  holds _ := F.good
  closed _ := F.closed _
  pull f _ h := F.pull h f
  good := id
  insert := F.insert

/-- Extending wire distances through a Euclidean placement, via `WireGeometry.extend`. -/
lemma kirsz [Finite S] [Nonempty S] {T E : Type} [Finite T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : T → E) (i : S → T) (inj : Function.Injective i)
    (h : ∀ a b, p.d a b ≤ dist (f (i a)) (f (i b))) :
    ∃ q : Price ℚ T, (∀ a b, q.d (i a) (i b) = p.d a b) ∧
      ∀ a b, q.d a b ≤ dist (f a) (f b) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  have := Nonempty.map i inferInstance
  obtain ⟨_, ⟨q, rfl⟩, h', cap⟩ :=
    WireGeometry.extend (free (family ℚ)) f (d := p.d) (i := Empty.elim) ⟨p, rfl⟩ i inj h
  exact ⟨q, congrFun₂ h', cap⟩

/-- Pointwise ultralimits of bounded wire distances via properness. -/
lemma ultralimit [Nonempty S] {ι : Type} (U : Ultrafilter ι) (P : ι → Price ℚ S)
    (bdd : ∀ a b, ∃ c, ∀ᶠ i in U, (P i).d a b ≤ c) :
    ∃ q : Price ℚ S, ∀ a b, Tendsto (fun i => (P i).d a b) U (𝓝 (q.d a b)) := by
  have h a b : ∃ d, Tendsto (fun i => (P i).d a b) U (𝓝 d) := by
    obtain ⟨c, bnd⟩ := bdd a b
    obtain ⟨d, _, lim⟩ := isCompact_Icc (a := 0) (b := c) |>.ultrafilter_le_nhds
      (U.map fun i => (P i).d a b)
      (le_principal_iff.mpr (show ∀ᶠ i in U, (P i).d a b ∈ Set.Icc 0 c from
        bnd.mono fun i hi => ⟨d_nn _ _ _, hi⟩))
    exact ⟨_, lim⟩
  choose d lim using h
  have t : Tendsto (fun i => (P i).d) U (𝓝 d) :=
    tendsto_pi_nhds.mpr (fun a => tendsto_pi_nhds.mpr (lim a))
  obtain ⟨q, rfl⟩ := proper (K := ℚ) |>.isClosed_range.mem_of_tendsto t
    (.of_forall fun i => ⟨P i, rfl⟩)
  exact ⟨q, lim⟩
end

/-! ### From Euc/Fill.lean -/
section
/-! Fill an isometry from distant anchors.

For wire distances on Euclidean sites bounded by the Euclidean distances (`Contract`),
vectors spanning exact directions form a subspace. One way to force exact directions is via
increasingly distant anchors in a limit.
-/





variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Wire distances dominated by ambient distances. -/
def Contract (p : Price ℚ E) : Prop := ∀ x y, p.d x y ≤ dist x y

/-- Displacements parallel to `v` (anywhere) give exact distances. -/
def Exact (p : Price ℚ E) (v : E) : Prop :=
  ∀ t : ℝ, ∀ x, p.d x (x + t • v) = ‖t • v‖

/-- Lower bound for distances between antipodes along `v`. -/
def AxisHit (p : Price ℚ E) (v : E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → 2 * t * ‖v‖ ≤ p.d ((-t) • v) (t • v)

variable {p : Price ℚ E} {u v : E}

lemma exact_zero : Exact p 0 := by intro t x; simp [d_self]

lemma Exact.smul (h : Exact p v) (a : ℝ) : Exact p (a • v) :=
  fun _ x => by rw [smul_smul]; exact h _ _

omit [InnerProductSpace ℝ E] in
lemma Contract.step (c : Contract p) (x y : E) : p.d x (x + y) ≤ ‖y‖ := by
  simpa using c x (x + y)

lemma Exact.long (h : Exact p v) (x : E) (t : ℝ) :
    p.d (x - t • v) (x + t • v) = 2 * ‖t • v‖ := by
  rw [show x + t • v = x - t • v + (2 * t) • v by module, h,
    mul_smul, norm_smul]
  norm_num

lemma Exact.mid (h : Exact p v) (x : E) (t : ℝ) :
    Between p.d (x - t • v) (x + t • v) x (1 / 2) := by
  have a := h.long x t
  constructor
  · rw [a, d_comm, sub_eq_add_neg, ← neg_smul, h, neg_smul, norm_neg]
    ring
  · rw [a, h]; ring

/-- Exact vectors are closed under addition: see `x+t•u` as midpoint between `x+t•u±t•v`; CAT
from `x` forces the two diagonal lengths exact as well. -/
lemma Contract.add (c : Contract p) (a : Exact p u) (b : Exact p v) :
    Exact p (u + v) := by
  intro t x
  have h := d_mid p (b.mid (x + t • u) t) x
  rw [d_comm _ _ x, a, d_comm _ _ x, d_comm _ (x + _ + _) x,
    b.long, add_sub_assoc, add_assoc] at h
  rw [smul_add]
  apply le_antisymm (c.step ..)
  apply le_of_sq_le_sq _ (d_nn ..)
  have l := pow_le_pow_left₀ (d_nn ..) (c.step x (t • u - t • v)) 2
  linarith [parallelogram_law_with_norm ℝ (t • u) (t • v)]

/-- Antipodal exactness implies exactness on parallel lines, since a broken path between distant
antipodes can capture such a displacement with arbitrarily little excess. -/
lemma Contract.diag (c : Contract p) (hit : AxisHit p v) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖v‖ ≤ p.d x (x + t • v) := by
  by_cases hv : v = 0
  · simp [hv, d_self]
  have vn := norm_pos_iff.mpr hv
  let e := t * ‖v‖ - p.d x (x + t • v)
  by_contra! bad
  have ep : 0 < e := sub_pos.mpr bad
  obtain ⟨M, hm, large⟩ : ∃ M : ℝ, 0 ≤ M ∧ ‖x‖ ^ 2 < M * ‖v‖ * e := by
    use (‖x‖ ^ 2 + 1) / (‖v‖ * e), by positivity
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith
  have h := ((hit (M + t) (by positivity)).trans
    (d_rect p _ x (x + t • v) _)).trans
    (add_le_add (add_le_add ((c _ _).trans (dist_triangle _ (-(M • v)) _)) le_rfl) (c _ _))
  rw [dist_eq_norm, show (-(M + t)) • v - -(M • v) = -(t • v) by module,
    norm_neg, norm_smul_of_nonneg ht, dist_comm _ x, dist_eq_norm, sub_neg_eq_add,
    dist_eq_norm, add_smul, add_sub_add_right_eq_sub] at h
  have h' : 2 * (M * ‖v‖) + e ≤ ‖x + M • v‖ + ‖x - M • v‖ := by unfold e; linarith
  have l := parallelogram_law_with_norm ℝ x (M • v)
  rw [norm_smul_of_nonneg hm] at l
  linarith only [large, l, pow_le_pow_left₀ (by positivity) h' 2,
    sq_nonneg (‖x + M • v‖ - ‖x - M • v‖), sq_nonneg e]

lemma Contract.exact (c : Contract p) (hit : AxisHit p v) :
    Exact p v := by
  intro t x
  apply le_antisymm (c.step ..)
  rw [norm_smul, Real.norm_eq_abs]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact c.diag hit x ht
  · rw [abs_of_nonpos ht, d_comm]
    simpa using c.diag hit (x + t • v) (neg_nonneg.mpr ht)

variable {ι : Type} {l : Filter ι} [l.NeBot]
variable {P : ι → Price ℚ E} {ε M : ι → ℝ}

/-- In the limit, force lower bounds for any fixed pair of antipodes on the axis of `v` via
controlling distances to receding anchor antipodes. -/
lemma axis_limit
    (lim : ∀ x y, Tendsto (fun i => (P i).d x y) l (𝓝 (p.d x y)))
    (me : Tendsto M l atTop) (zero : Tendsto ε l (𝓝 0))
    (hit : ∀ᶠ i in l, 2 * M i * ‖v‖ ≤ (P i).d ((-M i) • v) (M i • v) + ε i)
    (minus : ∀ x, ∀ᶠ i in l, (P i).d ((-M i) • v) x ≤ dist ((-M i) • v) x + ε i)
    (plus : ∀ x, ∀ᶠ i in l, (P i).d (M i • v) x ≤ dist (M i • v) x + ε i) :
    AxisHit p v := by
  intro t _
  rw [← add_zero (p.d ..), ← mul_zero (3 : ℝ)]
  apply ge_of_tendsto ((lim _ _).add (tendsto_const_nhds.mul zero))
  filter_upwards [me.eventually_ge_atTop t, hit, minus ((-t) • v), plus (t • v)]
    with i ht lo a b
  rw [neg_smul, neg_smul, dist_neg_neg] at a
  rw [← neg_smul, ← neg_smul] at a
  rw [d_comm] at b
  rw [dist_eq_norm, ← sub_smul, norm_smul_of_nonneg (sub_nonneg.mpr ht)] at a b
  linarith [d_rect (P i) ((- M i) • v) ((-t) • v) (t • v) (M i • v)]

variable {k : ℕ}

/-- Coordinate unit vector. -/
def unit (i : Fin k) : EucSpace k := EuclideanSpace.single i 1

@[simp] lemma norm_unit (i : Fin k) : ‖unit i‖ = 1 := by simp [unit]

lemma smul_unit (i : Fin k) (a : ℝ) :
    a • unit i = EuclideanSpace.single i a := by
  ext j
  simp [unit]

lemma Contract.fill {q : Price ℚ (EucSpace k)} (c : Contract q)
    (h : ∀ i, Exact q (unit i)) :
    q.d = dist := by
  funext x y
  have e (v : EucSpace k) : Exact q v := by
    rw [← (EuclideanSpace.basisFun _ ℝ).sum_repr v]
    exact Finset.sum_induction _ (Exact q) (fun _ _ => c.add) exact_zero
      (fun i _ => Exact.smul (by simpa [unit] using h i) _)
  simpa [dist_comm x y, dist_eq_norm] using e (y - x) 1 x
end

/-! ### From Euc/Cube.lean -/
section
variable {k : ℕ}

/-- Complete from finite to all Euclidean sites by Kirsz plus ultralimit. -/
lemma complete {S : Type} [Finite S] [Nonempty S] (p : Price ℚ S)
    (f : S → EucSpace k) (inj : Function.Injective f)
    (h : ∀ a b, p.d a b ≤ dist (f a) (f b)) :
    ∃ q : Price ℚ (EucSpace k), Contract q ∧ ∀ a b, q.d (f a) (f b) = p.d a b := by
  classical
  have finite (t : Finset (EucSpace k)) :
      ∃ q : Price ℚ (EucSpace k), (∀ a b, q.d (f a) (f b) = p.d a b) ∧
        ∀ x ∈ t, ∀ y ∈ t, q.d x y ≤ dist x y := by
    let m := (t : Set (EucSpace k)) ∪ Set.range f
    let g : S → m := fun a => ⟨f a, .inr ⟨a, rfl⟩⟩
    have := (t.finite_toSet.union (Set.finite_range f)).to_subtype
    obtain ⟨q, e, c⟩ := kirsz p Subtype.val g
      (fun _ _ eq => inj (congrArg Subtype.val eq)) h
    have := Nonempty.map g inferInstance
    obtain ⟨r, hr⟩ := Function.Injective.hasLeftInverse
      (show Function.Injective (Subtype.val : m → _) from Subtype.val_injective)
    refine ⟨q.pull r, fun a b => ?_, fun x hx y hy => ?_⟩
    · rw [Price.d_pull]
      exact (congrArg₂ _ (hr (g a)) (hr (g b))).trans (e a b)
    · rw [Price.d_pull]
      exact (congrArg₂ _ (hr ⟨x, .inl hx⟩) (hr ⟨y, .inl hy⟩)).trans_le (c ..)
  choose P e cap using finite
  let U := Ultrafilter.of (atTop (α := Finset (EucSpace k)))
  have bound x y : ∀ᶠ t in U, (P t).d x y ≤ dist x y := by
    apply (Ultrafilter.of_le _)
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y]
      with t hx hy
    exact cap t x hx y hy
  obtain ⟨q, lim⟩ := ultralimit U P (fun x y => ⟨_, bound x y⟩)
  exact ⟨q, fun x y => le_of_tendsto (lim ..) (bound x y), fun a b =>
    tendsto_nhds_unique (lim _ _) (by simp [e])⟩

/-- Centered unit cube corner with positive coordinates on `s`. -/
def corner (s : Finset (Fin k)) : EucSpace k :=
  WithLp.toLp 2 fun i => if i ∈ s then 1 / 2 else -(1 / 2)

lemma corner_inj : Function.Injective (corner (k := k)) := by
  intro s t h; ext i
  have := congrArg (fun x : EucSpace k => x i) h
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> norm_num [corner, a, b] at *

lemma corner_neg (s : Finset (Fin k)) : corner sᶜ = - corner s := by
  ext i
  by_cases a : i ∈ s <;> simp [corner, a]

lemma corner_sq (s t : Finset (Fin k)) :
    dist (corner s) (corner t) ^ 2 = (symmDiff s t).card := by
  rw [EuclideanSpace.dist_sq_eq]
  have e : symmDiff s t = Finset.univ.filter (fun i => i ∈ symmDiff s t) := by simp
  rw [e, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;>
    norm_num [corner, Real.dist_eq, Finset.mem_symmDiff, a, b]

/-- One k-cube forces a k-flat. -/
lemma cube (p : Price ℚ (Finset (Fin k)))
    (e : ∀ s t, p.d s t = dist (corner s) (corner t)) :
    EucFlatOAI k := by
  let M (n : ℕ) : ℝ := n + 1
  have pos n : 0 < M n := by unfold M; positivity
  have step n : ∃ q : Price ℚ (EucSpace k), Contract q ∧
      ∀ s, q.d ((-M n) • corner s) (M n • corner s) = 2 * M n * ‖corner s‖ := by
    obtain ⟨q, c, d⟩ := complete (p.scale (M n) (pos n).le) (fun s => M n • corner s)
      ((smul_right_injective _ (pos n).ne').comp corner_inj)
      (fun s t => by rw [Price.d_scale, e, dist_smul₀, Real.norm_of_nonneg (pos n).le])
    refine ⟨q, c, fun s => ?_⟩
    rw [neg_smul, ← smul_neg, ← corner_neg, d, Price.d_scale, e, corner_neg,
      dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    norm_num
    ring
  choose P cap hit using step
  let U := Ultrafilter.of (atTop (α := ℕ))
  have tend : Tendsto M U atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left (Ultrafilter.of_le _)
  obtain ⟨q, lim⟩ := ultralimit U P (fun x y => ⟨_, .of_forall fun i => cap i x y⟩)
  have c : Contract q := fun x y => le_of_tendsto (lim ..) (.of_forall fun i => cap i x y)
  have a s : Exact q (corner s) :=
    c.exact (axis_limit lim tend tendsto_const_nhds
      (.of_forall fun i => by rw [hit, add_zero])
      (fun _ => .of_forall fun i => by rw [add_zero]; apply cap)
      (fun _ => .of_forall fun i => by rw [add_zero]; apply cap))
  refine ⟨q, c.fill (fun i => ?_)⟩
  have b : unit i = corner {i} + corner Finset.univ := by
    ext j
    by_cases e : j = i <;> norm_num [unit, corner, e]
  rw [b]
  exact c.add (a _) (a _)
end

/-! ### From Euc/Parallel.lean -/
section
variable {k : ℕ} {S : Type}

/-- Two Euclidean charts, a bounded distance apart. -/
structure Strip (p : Price ℚ S) (f g : EucSpace k → S) : Prop where
  front (x y) : p.d (f x) (f y) = dist x y
  back (x y) : p.d (g x) (g y) = dist x y
  width (x) : p.d (f x) (g x) ≤ 1


lemma priced_between {p : Price ℚ S} {f : EucSpace k → S}
    (h : ∀ x y, p.d (f x) (f y) = dist x y)
    (x y : EucSpace k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Between p.d (f x) (f y) (f (lineMap x y t)) t := by
  constructor
  · rw [h, h, dist_comm, dist_lineMap_left, Real.norm_of_nonneg ht.1]
  · rw [h, h, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

namespace Strip

variable {p : Price ℚ S} {f g : EucSpace k → S} (s : Strip p f g)
include s

/-- A half of cross-distance translation invariance: apply convexity between here and a very
distant translate (where the cross distance is still bounded). -/
lemma drift (x y z : EucSpace k) : p.d (f (x + z)) (g (y + z)) ≤ p.d (f x) (g y) := by
  suffices h : p.d (f (x + z)) (g (y + z)) ≤
      (1 - 0) * p.d (f x) (g y) + 0 * (1 + dist x y) by simpa using h
  have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply ge_of_tendsto (((tendsto_const_nhds.sub l).mul tendsto_const_nhds).add
    (l.mul tendsto_const_nhds))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  let v := t⁻¹ • z
  have eq (a : EucSpace k) : a + z = lineMap a (a + v) t := by
    simp [lineMap_apply, v, smul_smul, ht.1.ne', add_comm]
  have ti := Set.Ioc_subset_Icc_self ht
  rw [eq, eq]
  apply ((wl p).convex _ _ _ _ _ _ _ ti
    (priced_between s.front _ _ ti) (priced_between s.back _ _ ti)).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ti.1)
  simpa [s.back] using (d_tri p (f (x + v)) (g (x + v)) (g (y + v))).trans
    (add_le_add (s.width _) le_rfl)

lemma drift_eq (x y z : EucSpace k) : p.d (f (x + z)) (g (y + z)) = p.d (f x) (g y) :=
  le_antisymm (s.drift ..) (by simpa using s.drift (x + z) (y + z) (-z))

lemma closest : ∃ o, ∀ y, p.d (f 0) (g o) ≤ p.d (f 0) (g y) := by
  have c : LipschitzWith 1 (fun x => p.d (f 0) (g x)) := by
    refine lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, ← s.back, abs_le]
    constructor <;>
      linarith [d_tri p (f 0) (g x) (g y), d_tri p (f 0) (g y) (g x), d_comm p (g x) (g y)]
  have zero : (0 : EucSpace k) ∈ Metric.closedBall 0 2 := by simp
  obtain ⟨o, _, h⟩ := (isCompact_closedBall ..).exists_isMinOn ⟨_, zero⟩ c.continuous.continuousOn
  refine ⟨o, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 2
  · exact h hy
  · apply (h zero).trans
    rw [Metric.mem_closedBall, ← s.back] at hy
    linarith [d_tri p (g y) (f 0) (g 0), d_comm p (f 0) (g y), s.width 0]

variable {o : EucSpace k}

/-- Translating coordinates on the second chart by `o` we have corresponding points mutually
nearest (by translation invariance). Get at least the Euclidean diagonal length by CAT
looking at points a small way along the segment in the second chart. -/
lemma separation (h : ∀ y, p.d (f 0) (g o) ≤ p.d (f 0) (g y)) (x y : EucSpace k) :
    p.d (f 0) (g o) ^ 2 + dist x y ^ 2 ≤ p.d (f x) (g (o + y)) ^ 2 := by
  rw [← s.drift_eq x (o + y) (-x), add_neg_cancel]
  have d : dist x y = dist o (o + y + -x) := by
    rw [dist_comm, dist_eq_norm, add_assoc]; simp [sub_eq_add_neg]
  rw [d, ← s.back]
  generalize o + y + -x = a
  rw [← one_mul (p.d (g o) (g a) ^ 2), ← sub_zero (1 : ℝ)]
  have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply le_of_tendsto (tendsto_const_nhds.add ((tendsto_const_nhds.sub l).mul tendsto_const_nhds))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
  have ti := Set.Ioc_subset_Icc_self ht
  have cmp := d_cmp p ti (priced_between s.back o a ti) (f 0)
  rw [d_comm, d_comm _ _ (f 0), d_comm _ _ (f 0)] at cmp
  apply le_of_mul_le_mul_left _ ht.1
  linear_combination cmp + pow_le_pow_left₀ (d_nn ..) (h (lineMap o a t)) 2

/-- Exact Euclidean diagonal, by bounding sum of squares of both diagonals. -/
lemma cross (h : ∀ y, p.d (f 0) (g o) ≤ p.d (f 0) (g y)) (x y : EucSpace k) :
    p.d (f x) (g (o + y)) ^ 2 = p.d (f 0) (g o) ^ 2 + dist x y ^ 2 := by
  have a z : p.d (f z) (g (o + z)) = p.d (f 0) (g o) := by simpa using s.drift_eq 0 o z
  have q := d_quad p (f x) (g (o + y)) (f y) (g (o + x))
  rw [s.front, s.back, d_comm p _ (f y), a, a, dist_add_left, dist_comm y x] at q
  have yy := s.separation h y x
  rw [dist_comm] at yy
  linarith [s.separation h x y]

/-- Charts must coincide up to translation (in wire distances), else we'd have a cube in one
higher dimension. -/
lemma meet (h : ∀ y, p.d (f 0) (g o) ≤ p.d (f 0) (g y))
    (short : ¬ EucFlatOAI (k + 1)) :
    p.d (f 0) (g o) = 0 := by
  let d := p.d (f 0) (g o)
  by_contra! bad
  have pos : 0 < d := lt_of_le_of_ne' (d_nn ..) bad
  let w (a : Finset (Fin (k + 1))) : EucSpace k :=
    WithLp.toLp 2 fun i => corner a i.succ
  let place (a : Finset (Fin (k + 1))) :=
    if 0 ∈ a then f (d • w a) else g (o + d • w a)
  apply short (cube ((p.pull place).scale d⁻¹ (by positivity)) _)
  intro a b
  apply (sq_eq_sq₀ (d_nn ..) dist_nonneg).mp
  rw [Price.d_scale, Price.d_pull, mul_pow, inv_pow, inv_mul_eq_iff_eq_mul₀ (by positivity),
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  have e : dist (d • w a) (d • w b) ^ 2 =
      d ^ 2 * ∑ i : Fin k, dist (corner a i.succ) (corner b i.succ) ^ 2 := by
    rw [dist_smul₀, Real.norm_of_nonneg pos.le, mul_pow, EuclideanSpace.dist_sq_eq]
  rw [mul_add, ← e]
  unfold place
  split_ifs with ha hb hb
  · rw [s.front]; simp [corner, ha, hb]
  · rw [s.cross h]
    congr 1
    norm_num [corner, ha, hb, d, Real.dist_eq]
  · rw [d_comm, s.cross h, dist_comm (d • _)]
    congr 1
    norm_num [corner, ha, hb, d, Real.dist_eq]
  · rw [s.back]; simp [corner, ha, hb]

lemma displacement (short : ¬ EucFlatOAI (k + 1)) :
    ∃ o : EucSpace k, ∀ y, p.d (f 0) (g y) = dist o y := by
  obtain ⟨o, h⟩ := s.closest
  have e := s.meet h short
  refine ⟨o, fun y => ?_⟩
  rw [← s.back]
  linarith [d_tri p (f 0) (g o) (g y), d_tri p (g o) (f 0) (g y), d_comm p (f 0) (g o)]

end Strip

/-- Signed coordinate displacement by `l` (`true` for negative direction). -/
def lamp (l : ℝ) (a : EucAxis k) : EucSpace k :=
  (if a.1 then -l else l) • unit a.2

/-- Picking probe according to a largest coordinate of the displacement. -/
lemma Strip.lit {p : Price ℚ S} {f g : EucSpace k → S}
    (s : Strip p f g) (k0 : 1 ≤ k) (short : ¬ EucFlatOAI (k + 1)) (l : ℝ) :
    ∃ a, p.d (f 0) (g 0) + k * l ≤ k * p.d (f 0) (g (lamp l a)) := by
  obtain ⟨o, h⟩ := s.displacement short
  have : NeZero k := ⟨by omega⟩
  obtain ⟨i, _, mx⟩ := Finset.univ.exists_max_image (fun i => ‖o i‖) Finset.univ_nonempty
  have b : ‖o‖ ≤ k * |o i| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (mx j hj) 2)).trans
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast k0])
      (sq_nonneg _)
  refine ⟨(decide (0 ≤ o i), i), ?_⟩
  rw [h, h, dist_zero_right]
  apply (add_le_add b le_rfl).trans
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (PiLp.dist_apply_le _ _ i)) (by positivity)
  rw [lamp, smul_unit]
  simp only [decide_eq_true_eq, PiLp.single_eq_same, Real.dist_eq]
  clear h b mx
  split_ifs <;> grind
end

/-! ### From Euc/Cycle.lean -/
section
namespace EucFrame

variable {k : ℕ} {f : EucFrame k} {S : Type} {p : Price ℚ S}

lemma Fits.loss {r : f.Row S} (h : EucFrame.Fits f p r) (i : Fin k) :
    p.d (r (f.plus i)) (r (f.minus i)) ≤ 2 * f.M := by
  apply (h _ _).trans
  rw [f.cap_cost]
  norm_cast

lemma Fits.credit {r : f.Row S} (h : EucFrame.Fits f p r) :
    f.catalyst p r ≤ f.credit := by
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ => Fits.loss h i)).trans
  simp [Conjectures.Bsd.UpperFlatsV1.EucFrame.credit]

lemma Fits.defect {r : f.Row S} (h : EucFrame.Fits f p r) (i : Fin k) :
    2 * f.M - p.d (r (f.plus i)) (r (f.minus i)) ≤
      f.credit - f.catalyst p r := by
  have q := Finset.single_le_sum (fun j _ => sub_nonneg.mpr (Fits.loss h j)) (Finset.mem_univ i)
  simpa [Finset.sum_sub_distrib, Conjectures.Bsd.UpperFlatsV1.EucFrame.credit, Conjectures.Bsd.UpperFlatsV1.EucFrame.catalyst] using q

lemma Pair.credit {r s} (h : EucFrame.Pair f p r s) :
    f.catalyst p r + f.catalyst p s ≤ 2 * f.credit := by
  linarith [Fits.credit h.source, Fits.credit h.target]

variable {r s : Fin f.m → f.Row S} (h : EucFrame.Chain f p r s)

/-- Numerical conditions for chain control. -/
structure Costs (f : EucFrame k) (η : ℝ) : Prop where
  lamp (a) : (f.cap f.center (f.diode a) : ℝ) ≤ f.L
  splice : f.m * (f.splice : ℝ) ≤ 1
  length : 4 * (f.m : ℝ) ^ 3 ≤ f.L
  budget : 3 * (k : ℝ) ≤ η * f.m

lemma Costs.splice_le {η} (c : Costs f η) : (f.splice : ℝ) ≤ 1 := by
  nlinarith [c.splice, show (1 : ℝ) ≤ f.m by exact_mod_cast f.m_pos]

lemma prev {n : ℕ} (i : Fin n) :
    let j := (finRotate n).symm i
    (i.val = 0 ∧ j.val + 1 = n) ∨ j.val + 1 = i.val := by
  obtain _ | n := n
  · exact Fin.elim0 i
  intro j
  have t : j + 1 = i := by rw [← finRotate_apply]; exact (finRotate _).apply_symm_apply i
  rw [← t, Fin.val_add_one]
  split
  next e => rw [e]; exact .inl ⟨rfl, rfl⟩
  next => exact .inr rfl

include h

lemma Chain.short {η} (c : Costs f η) (a : f.Site) (i : Fin f.m) :
    p.d (r ⟨0, f.m_pos⟩ a) (s i a) ≤ 2 * f.m := by
  have step (n : ℕ) (hn : n < f.m) :
      p.d (r ⟨0, f.m_pos⟩ a) (s ⟨n, hn⟩ a) ≤ 2 * n + 1 := by
    induction n with
    | zero => simpa using (h.pair ⟨0, f.m_pos⟩).link a
    | succ n ih =>
      apply (d_rect p _ (s ⟨n, by omega⟩ a) (r ⟨n + 1, hn⟩ a) _).trans
      apply (add_le_add (add_le_add (ih _) ((h.step _ _ rfl a).trans c.splice_le))
        ((h.pair _).link a)).trans
      push_cast
      linarith
  exact (step i.val i.isLt).trans (by
    linarith [show (i.val : ℝ) + 1 ≤ f.m by exact_mod_cast i.isLt])

lemma Chain.prev_link {η} (c : Costs f η) (a : f.Site) (i : Fin f.m) :
    p.d (s ((finRotate _).symm i) a) (r i a) ≤ 1 ∧
    p.d (s ((finRotate _).symm i) a) (r i a) ≤
      (f.splice : ℝ) + (if i = ⟨0, f.m_pos⟩ then 1 else 0) := by
  rcases prev i with ⟨z, last⟩ | t
  · rw [ite_eq_left (Fin.ext z), d_comm]
    exact ⟨h.closing _ _ z last a, (h.closing _ _ z last a).trans
      (le_add_of_nonneg_left (by exact_mod_cast f.splice_pos.le))⟩
  · exact ⟨(h.step _ _ t a).trans c.splice_le,
      (h.step _ _ t a).trans (le_add_of_nonneg_right (by split <;> norm_num))⟩

/-- Average probe in a direction is only slightly above nominal (or below). Estimate each probe
via CAT quadruple inequality with the lamp in the first row as reference; the potential `V`
telescopes leaving an error small since `L` is large against `m`. -/
lemma Chain.probes {η} (c : Costs f η) (a : EucAxis k) :
    ∑ i, f.probe p (r i) (s i) a ≤ f.m * (f.L : ℝ) + 3 := by
  let ref := r ⟨0, f.m_pos⟩ (f.diode a)
  let X (i) := s i f.center
  let V i := p.d (X i) ref ^ 2
  let Y i := s i (f.diode a)
  let e := (finRotate f.m).symm
  let t i := p.d (X (e i)) (Y i)
  have m : (1 : ℝ) ≤ f.m := by exact_mod_cast f.m_pos
  have step (i) :
      2 * f.L * (t i - f.L) ≤ V (e i) - V i + 8 * (f.m : ℝ) ^ 2 := by
    have one : p.d (X (e i)) (X i) ≤ 2 := by
      apply (d_tri p _ (r i f.center) _).trans
      exact (add_le_add (Chain.prev_link h c _ _).1 ((h.pair i).link _)).trans (by norm_num)
    have two : p.d (Y i) (X i) ≤ f.L := by
      rw [d_comm]; exact ((h.pair i).target _ _).trans (c.lamp a)
    have three : p.d (Y i) ref ≤ 2 * f.m := by rw [d_comm]; exact Chain.short h c _ i
    unfold V t
    linear_combination d_quad p (X (e i)) (Y i) (X i) ref
      + pow_le_pow_left₀ (d_nn ..) one 2
      + pow_le_pow_left₀ (d_nn ..) two 2
      + pow_le_pow_left₀ (d_nn ..) three 2
      + sq_nonneg (p.d (X (e i)) (Y i) - f.L)
      + 4 * pow_le_pow_left₀ zero_le_one m 2
  have sum : ∑ i, t i ≤ f.m * (f.L : ℝ) + 1 := by
    have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, e.sum_comp, sub_self, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at q
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (f.L : ℝ) by have := f.L_pos; positivity)
    linear_combination q + 2 * c.length
  have path (i) :
      f.probe p (r i) (s i) a ≤
        ((f.splice : ℝ) + if i = ⟨0, f.m_pos⟩ then 1 else 0) + t i := by
    apply (d_tri p _ (X (e i)) _).trans
    rw [d_comm]; exact add_le_add (Chain.prev_link h c _ i).2 le_rfl
  apply (Finset.sum_le_sum (fun i _ => path i)).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)]
  linarith [c.splice]

omit h

lemma Costs.valid {η} (c : Costs f η)
    (edge : ∀ {S : Type} (p : Price ℚ S) (r s : f.Row S), f.Pair p r s →
      ∃ a : EucAxis k,
        p.d (r f.center) (s f.center) + f.h * (f.catalyst p r + f.catalyst p s) ≤
          f.h * (2 * f.credit) - k * (f.L : ℝ) + k * f.probe p r s a + η) :
    f.Valid η where
  edge := edge
  chain p r s h a := by
    apply (add_le_add (mul_le_mul_of_nonneg_left (Chain.probes h c a) (by positivity))
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_card_nsmul _ _ _ (fun i _ => Pair.credit (h.pair i))) (by positivity))).trans
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have mp := f.m_pos
    field_simp
    linarith [c.budget]

end EucFrame
end

/-! ### From Euc/Beacon.lean -/
section
/-! Finite lit probe by compactness.

`Strip.lit` for finite palettes nearly saturating antipodal distances.
-/





variable {k : ℕ}

/-- Finite subset in Euclidean space, including center, probes and antipodes; also a tolerance. -/
structure Palette (k L : ℕ) where
  M : ℕ
  le : L ≤ M
  ε : ℝ
  pos : 0 < ε
  t : Set (EucSpace k)
  finite : t.Finite
  zero : 0 ∈ t
  lamp (a : EucAxis k) : lamp L a ∈ t
  plus (j : Fin k) : (M : ℝ) • unit j ∈ t
  minus (j : Fin k) : (-(M : ℝ)) • unit j ∈ t

variable {L : ℕ}

/-- Constraints on two copies. -/
structure Palette.Holds (r : Palette k L) (p : Price ℚ (Bool × EucSpace k)) : Prop where
  cap (b) : ∀ x ∈ r.t, ∀ y ∈ r.t, p.d (b, x) (b, y) ≤ dist x y + r.ε
  link : ∀ x ∈ r.t, p.d (false, x) (true, x) ≤ 1
  saturate (b) (j : Fin k) :
    2 * r.M ≤ p.d (b, (-(r.M : ℝ)) • unit j) (b, (r.M : ℝ) • unit j) + r.ε

/-- If near saturation, can detect displacement by a probe. -/
def Beacon (r : Palette k L) (η : ℝ) :=
  ∀ p : Price ℚ (Bool × EucSpace k), r.Holds p →
    ∃ a, p.d (false, 0) (true, 0) + k * (L : ℝ) ≤ k * p.d (false, 0) (true, lamp L a) + η

/-- Contrapose: if all finite palettes fail `Beacon` here, we can take limits with palettes
growing, antipodes receding, tolerance shrinking. In the limit the two copies are exact
charts by antipodal saturation. -/
lemma beacon_limit (k0 : 1 ≤ k) (h : ¬EucFlatOAI (k + 1))
    {η : ℝ} (pos : 0 < η)
    {ι : Type} (U : Ultrafilter ι) (r : ι → Palette k L)
    (long : Tendsto (fun i => ((r i).M : ℝ)) U atTop)
    (fine : Tendsto (fun i => (r i).ε) U (𝓝 0))
    (mem : ∀ x, ∀ᶠ i in U, x ∈ (r i).t) :
    ∃ i, Beacon (r i) η := by
  by_contra! g
  unfold Beacon at g
  push Not at g
  choose P holds dark using g
  have cap (b) (x y) : ∀ᶠ i in U, (P i).d (b, x) (b, y) ≤ dist x y + (r i).ε := by
    filter_upwards [mem x, mem y] with i hx hy
    exact (holds i).cap _ x hx y hy
  have link (x) : ∀ᶠ i in U, (P i).d (false, x) (true, x) ≤ 1 := by
    filter_upwards [mem x] with i hx
    exact (holds i).link x hx
  have bounded (u v) : ∃ c, ∀ᶠ i in U, (P i).d u v ≤ c := by
    obtain ⟨b, x⟩ := u; obtain ⟨b', y⟩ := v
    use dist x y + 2
    filter_upwards [cap b x y, link y, fine.eventually_le_const zero_lt_one]
      with i c l small
    have a : (P i).d (b, y) (b', y) ≤ 1 := by
      cases b <;> cases b'
      · rw [d_self]; norm_num
      · exact l
      · rw [d_comm]; exact l
      · rw [d_self]; norm_num
    linarith [d_tri (P i) (b, x) (b, y) (b', y)]
  obtain ⟨q, lim⟩ := ultralimit U P bounded
  have full (b) (x y) : q.d (b, x) (b, y) = dist x y := by
    let f := Prod.mk b (β := EucSpace k)
    have c : Contract (q.pull f) := by
      intro v w
      rw [Price.d_pull, ← add_zero (dist ..)]
      exact le_of_tendsto_of_tendsto (lim ..) (tendsto_const_nhds.add fine) (cap ..)
    rw [← Price.d_pull q f x y]
    refine congrFun₂ (c.fill (fun j => c.exact ?_)) x y
    refine axis_limit (P := fun i => (P i).pull f)
      (fun u v => by simpa using lim (f u) (f v)) long fine ?_ ?_ ?_
    · exact .of_forall (fun i => by simpa [f] using (holds i).saturate b j)
    · intro u
      filter_upwards [mem u] with i hu
      rw [Price.d_pull]
      exact (holds i).cap b _ ((r i).minus _) u hu
    · intro u
      filter_upwards [mem u] with i hu
      rw [Price.d_pull]
      exact (holds i).cap b _ ((r i).plus _) u hu
  have strip : Strip q (Prod.mk false) (Prod.mk true) :=
    ⟨full _, full _, fun x => le_of_tendsto (lim ..) (link x)⟩
  obtain ⟨a, lit⟩ := strip.lit k0 h L
  have loss := le_of_tendsto_of_tendsto (((lim ..).const_mul _).add_const _)
    ((lim ..).add_const _) (.of_forall fun i => (dark i a).le)
  linarith

/-- Palette including any given finite set; `n` controls catalyst radius and precision. -/
def paint (L n : ℕ) (s : Finset (EucSpace k)) : Palette k L where
  M := n + L
  le := by omega
  ε := 1 / (n + 1 : ℝ)
  pos := by positivity
  t := insert 0 (Set.range (lamp L) ∪
    (Set.range (fun j => ((n + L : ℕ) : ℝ) • unit j) ∪
    (Set.range (fun j => (-((n + L : ℕ) : ℝ)) • unit j) ∪ (s : Set (EucSpace k)))))
  finite := ((Set.finite_range _).union
    ((Set.finite_range _).union ((Set.finite_range _).union s.finite_toSet))).insert _
  zero := .inl rfl
  lamp a := .inr (.inl ⟨a, rfl⟩)
  plus j := .inr (.inr (.inl ⟨j, rfl⟩))
  minus j := .inr (.inr (.inr (.inl ⟨j, rfl⟩)))

lemma beacon (k0 : 1 ≤ k) (h : ¬EucFlatOAI (k + 1)) (L : ℕ)
    {η : ℝ} (pos : 0 < η) :
    ∃ r : Palette k L, Beacon r η := by
  let U := Ultrafilter.of (atTop ×ˢ atTop : Filter (ℕ × Finset (EucSpace k)))
  have le : (U : Filter (ℕ × Finset (EucSpace k))) ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  have left : Tendsto Prod.fst (U : Filter (ℕ × Finset (EucSpace k))) atTop :=
    tendsto_fst.mono_left le
  have right : Tendsto Prod.snd (U : Filter (ℕ × Finset (EucSpace k))) atTop :=
    tendsto_snd.mono_left le
  obtain ⟨i, b⟩ := beacon_limit k0 h pos U (fun i => paint L i.1 i.2)
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := Prod.fst)
      (g := fun i => i.1 + L) (fun i => Nat.le_add_right ..) left))
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp left)
    (fun x => (right.eventually (eventually_finset_mem_atTop x)).mono
      (fun i hx => .inr (.inr (.inr (.inr hx)))))
  exact ⟨_, b⟩
end

/-! ### From Euc/Orientation.lean -/
section
/-! The finite orientation frame.

Choose `m` then `L` for `Cycle` estimates, choose finite palette by `beacon`, round caps up
slightly to positive rationals (positive integer lengths unchanged), and finally choose
large catalyst weight `h` to handle the case of significant deficit.
-/




lemma cover (x ε : ℝ) (h : 0 ≤ x) (pos : 0 < ε) :
    ∃ q : ℚ, 0 < q ∧ x ≤ q ∧ (q : ℝ) ≤ x + ε ∧
      ∀ n : ℕ, 0 < n → x = n → q = n := by
  by_cases t : ∃ n : ℕ, 0 < n ∧ x = n
  · obtain ⟨n, p, rfl⟩ := t
    exact ⟨n, by positivity, by simp, by push_cast; linarith,
      fun i _ e => by exact_mod_cast e⟩
  · obtain ⟨q, l, u⟩ := exists_rat_btwn (show x < x + ε by linarith)
    exact ⟨q, by exact_mod_cast h.trans_lt l, l.le, u.le,
      fun i p e => (t ⟨i, p, e⟩).elim⟩

lemma axisDist {k : ℕ} (i : Fin k) (m : ℕ) :
    dist ((m : ℝ) • unit i) ((-(m : ℝ)) • unit i) = ((2 * m : ℕ) : ℝ) := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_unit, mul_one, Real.norm_of_nonneg]
  · push_cast; ring
  · rw [sub_neg_eq_add]; positivity

theorem eucFrameAPI : EucFrameAPI := by
  intro k k0 short η pos
  classical
  obtain ⟨m, pay⟩ := exists_nat_gt (3 * (k : ℝ) / η)
  have mp : 0 < m := by
    exact_mod_cast (show 0 < (m : ℝ) from (lt_of_le_of_lt (by positivity) pay))
  let L := 4 * m ^ 3
  have lp : 0 < L := by unfold L; positivity
  obtain ⟨c, works⟩ := beacon k0 short L pos
  have M_pos := lp.trans_le c.le
  choose cap cp cap_lo cap_hi round using
    fun x y : c.t => cover (dist x.val y.val) _ dist_nonneg c.pos
  obtain ⟨h, hh⟩ := exists_nat_gt ((1 + (k : ℝ) * L) / c.ε)
  have hp : 0 < (h : ℝ) := (lt_trans (by have := c.pos; positivity) hh)
  letI : Finite c.t := c.finite.to_subtype
  let f : EucFrame k := {
    M := c.M
    L
    h
    m
    M_pos
    L_pos := lp
    h_pos := by exact_mod_cast hp
    m_pos := mp
    le := c.le
    Site := c.t
    finite := c.finite.to_subtype
    center := ⟨_, c.zero⟩
    diode := fun a => ⟨_, c.lamp a⟩
    plus := fun i => ⟨_, c.plus i⟩
    minus := fun i => ⟨_, c.minus i⟩
    mark := Subtype.val
    mark_center := rfl
    mark_plus := fun i => smul_unit i _
    mark_minus := fun i => smul_unit i _
    cap
    cap_pos := cp
    cap_mark := cap_lo
    cap_cost := fun i =>
      (round ⟨_, c.plus i⟩ ⟨_, c.minus i⟩ (2 * c.M) (by positivity)
        (axisDist i c.M)).trans (by simp)
    splice := 1 / m
    splice_pos := by positivity }
  have cost : EucFrame.Costs f η := by
    constructor
    · intro a
      have e := round f.center (f.diode a) L lp (by
        change dist 0 (lamp (L : ℝ) a) = _
        unfold lamp; split <;> simp [norm_smul])
      change (cap f.center (f.diode a) : ℝ) ≤ (L : ℝ)
      rw [e]
      simp
    · change (m : ℝ) * ((1 / m : ℚ) : ℝ) ≤ _
      push_cast
      field_simp; exact le_rfl
    · simp [f, L]
    · exact ((div_lt_iff₀' pos).mp pay).le
  refine ⟨f, EucFrame.Costs.valid cost ?_⟩
  -- Edge estimate by cases on deficit.
  intro S p r s pair
  rw [show f.h = h by rfl, show f.L = L by rfl]
  by_cases good : 2 * f.credit - (f.catalyst p r + f.catalyst p s) ≤ c.ε
  swap
  · let a : EucAxis k := (false, ⟨0, k0⟩)
    use a
    have nn : 0 ≤ (k : ℝ) * f.probe p r s a := mul_nonneg (by positivity) (d_nn ..)
    have b := ((div_lt_iff₀ c.pos).mp hh).trans
      (mul_lt_mul_of_pos_left (not_le.mp good) hp)
    linarith [pair.link f.center]
  -- Small deficit: apply `Beacon`.
  let row : Bool → f.Row S := fun b => if b then s else r
  have fits (b) : f.Fits p (row b) := by
    cases b
    · exact pair.source
    · exact pair.target
  have loss (b) : f.credit - f.catalyst p (row b) ≤ c.ε := by
    unfold row
    split <;> linarith only [good, EucFrame.Fits.credit pair.source, EucFrame.Fits.credit pair.target]
  let base (x : EucSpace k) : c.t := if h : x ∈ c.t then ⟨x, h⟩ else f.center
  let q := p.pull (fun a : Bool × EucSpace k => row a.1 (base a.2))
  have pull (a b) {x y} (hx : x ∈ c.t) (hy : y ∈ c.t) :
      q.d (a, x) (b, y) = p.d (row a ⟨x, hx⟩) (row b ⟨y, hy⟩) := by
    simp [q, base, hx, hy]
  have holds : c.Holds q := by
    constructor
    · intro b x hx y hy
      rw [pull _ _ hx hy]
      exact (fits b _ _).trans (cap_hi _ _)
    · intro x hx; rw [pull _ _ hx hx]; exact pair.link ⟨_, hx⟩
    · intro b j
      rw [d_comm, pull _ _ (c.plus j) (c.minus j)]
      exact sub_le_iff_le_add'.mp ((EucFrame.Fits.defect (fits b) j).trans (loss b))
  obtain ⟨a, axis⟩ := works q holds
  rw [pull _ _ c.zero c.zero, pull _ _ c.zero (c.lamp a)] at axis
  change p.d (r f.center) (s f.center) + _ ≤ k * f.probe p r s a + η at axis
  refine ⟨a, ?_⟩
  linarith only [axis, mul_le_mul_of_nonneg_left (EucFrame.Pair.credit pair) hp.le]
end

end Conjectures.Bsd.UpperFlatsEucFrameApiV1Proof

theorem Conjectures.Bsd.UpperFlatsEucFrameApiV1 :
    Conjectures.Bsd.UpperFlatsV1.EucFrameAPIProp :=
  fun h => @Conjectures.Bsd.UpperFlatsEucFrameApiV1Proof.eucFrameAPI h
