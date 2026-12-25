import Conjectures.Bsd.ClosureUpperFlatsV1
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCube
import Mathlib.InformationTheory.Hamming

/-!
Proof of `Conjectures.Bsd.UpperFlatsV1.EucMeshAPIProp` (`L-bsd-upper-flats-euc-mesh-api-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/HeckeWeil/Flats/Euc/{Tools,Fill,Cube,Parallel,Word,Translation,Gain,Scatter,Iterate,Polish,MeshProof}.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsEucMeshApiV1Proof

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

/-! ### From Euc/Word.lean -/
section
/-! Alphabet boxes.

EucMesh nodes: length-`n` words on `b`-bit symbols, with Hamming distance counting symbols.
-/



namespace Box


variable {n b : ℕ}

/-- Alphabet of `b`-bit symbols. -/
abbrev Symbol (b : ℕ) := Fin b → ZMod 2

/-- Words of `n` symbols, also used as binary translations. -/
abbrev Word (n b : ℕ) := Fin n → Symbol b

lemma card : Fintype.card (Word n b) = 2 ^ (b * n) := by
  simp [Word, Symbol, pow_mul]

variable (x y z : Word n b)

lemma bit : x + x = 0 := by funext i j; exact CharTwo.add_self_eq_zero _

/-- Symbol support. -/
def supp (a : Word n b) : Finset (Fin n) := {i | a i ≠ 0}

/-- Symbol weight. -/
def wt (a : Word n b) := (supp a).card

/-- Unnormalized Hamming distance (symbols). -/
def H (a b : Word n b) := hammingDist a b

lemma wt_eq : wt x = H x 0 := rfl

lemma max_h : H x y ≤ n := hammingDist_le_card_fintype.trans (Fintype.card_fin _).le

lemma max_wt : wt x ≤ n := max_h x _

lemma H_offset : H (x + z) (y + z) = H x y :=
  hammingDist_comp (fun i a => a + z i) (fun _ => add_left_injective _)

lemma H_step : H x (x + y) = wt y := by
  simpa [H, wt_eq, add_comm y x, hammingDist_comm (0 : Word n b) y] using H_offset 0 y x

lemma cut {p q : ℕ} (h : wt x ≤ p + q) :
    ∃ a b, wt a ≤ p ∧ wt b ≤ q ∧ a + b = x := by
  obtain ⟨s, _, sub, e⟩ := exists_subsuperset_card_eq
    (empty_subset (supp x)) (n := min p (wt x)) (by simp) (min_le_right ..)
  let a : Word n b := fun i => if i ∈ s then x i else 0
  let c : Word n b := fun i => if i ∈ s then 0 else x i
  refine ⟨a, c, ?_, ?_, ?_⟩
  · have t : supp a ⊆ s := by intro i; by_cases u : i ∈ s <;> simp [supp, a, u]
    exact (card_le_card t).trans (by omega)
  · have t : supp c ⊆ supp x \ s := by intro i; by_cases u : i ∈ s <;> simp [supp, c, u]
    apply (card_le_card t).trans
    rw [card_sdiff_of_subset sub, e]
    unfold wt at *
    omega
  · ext i; by_cases u : i ∈ s <;> simp [a, c, u]

lemma partition (k m : ℕ) (h : wt x ≤ k * m) :
    ∃ a : Fin k → Word n b, (∀ i, wt (a i) ≤ m) ∧ ∑ i, a i = x := by
  induction k generalizing x with
  | zero =>
    have t : x = 0 := by simpa [wt_eq, H] using h
    exact ⟨0, fun i => Fin.elim0 i, by simp [t]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨y, z, hy, hz, e⟩ := cut x h
    obtain ⟨a, ha, rfl⟩ := ih y hy
    exact ⟨Fin.cons z a, Fin.cases hz ha,
      by rw [Fin.sum_univ_succ]; simpa using (add_comm _ _).trans e⟩

/-- Possible steps, parameterized by translations of limited symbol weight. -/
abbrev Ports (n b m : ℕ) := {a : Word n b // wt a ≤ m}

lemma degree (m : ℕ) :
    Fintype.card (Ports n b m) ≤ 2 ^ (n + b * m) := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun x : Ports n b m => supp x.val)), Fintype.card_sigma]
  have fiber (s : Finset (Fin n)) :
      Fintype.card {x : Ports n b m // supp x.val = s} ≤ 2 ^ (b * m) := by
    rcases isEmpty_or_nonempty {x : Ports n b m // supp x.val = s} with em | ⟨⟨z, e⟩⟩
    · simp
    apply le_trans (b := Fintype.card (s → Symbol b))
    · refine Fintype.card_le_of_injective (fun x i => x.val.val i) ?_
      rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      by_cases u : i ∈ s
      · exact congrFun h ⟨i, u⟩
      · have a : i ∉ supp x.val := hx ▸ u
        have b : i ∉ supp y.val := hy ▸ u
        simp [supp] at a b
        exact a.trans b.symm
    · have l : s.card ≤ m := by rw [← e]; exact z.property
      calc
        _ = 2 ^ (b * s.card) := by simp [Symbol, pow_mul]
        _ ≤ _ := by gcongr
  simpa [pow_add] using sum_le_card_nsmul univ _ _ (fun s _ => fiber s)

end Box
end

/-! ### From Euc/Translation.lean -/
section
/-! Translation energies on binary groups. -/






variable {G : Type} [AddCommGroup G] [Fintype G]

lemma around (f : G → ℝ) (a : G) : (𝔼 x, f (x + a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma pairs (f : G → G → ℝ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 a, 𝔼 x, f x (x + a) := by
  symm
  rw [expect_comm]
  exact expect_congr rfl (fun x _ =>
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl))

/-- Quadruple inequality for a squared distance. -/
structure Square {S : Type} (d : S → S → ℝ) : Prop where
  self (x) : d x x = 0
  comm (x y) : d x y = d y x
  quad (a b c e) : d a b + d c e ≤ d a c + d b c + d b e + d a e

/-- Translation energy at increment `a` (taking `d` the squared distance). -/
def shift (d : G → G → ℝ) (a : G) := 𝔼 x, d x (x + a)

/-- Subadditive: in a binary group, averaging `quad` on a parallelogram of increments `a` and
`b` gives equal energies for both diagonals. -/
lemma Square.subadd {d : G → G → ℝ} (h : Square d) (bit : ∀ a : G, a + a = 0)
    (a b : G) : shift d (a + b) ≤ shift d a + shift d b := by
  have s (x) :
      d x (x + (a + b)) + d (x + a) (x + a + (a + b)) ≤
      d x (x + a) + d (x + a) (x + a + b) + d (x + b) (x + b + a) + d x (x + b) := by
    have s1 : x + a + (a + b) = x + b := by rw [add_assoc x a (a + b), ← add_assoc a, bit, zero_add]
    have s2 : x + a + b = x + (a + b) := add_assoc x a b
    have s3 : x + b + a = x + (a + b) := by rw [add_assoc x b a, add_comm b a]
    rw [s1, s2, s3, h.comm (x + a) (x + (a + b)), h.comm (x + b) (x + (a + b))]
    exact h.quad ..
  have sum := expect_le_expect (s := univ) (fun x _ => s x)
  simp only [expect_add_distrib,
    around (fun x => d x (x + (a + b))) a, around (fun x => d x (x + a)) b,
    around (fun x => d x (x + b)) a] at sum
  unfold shift
  linarith

lemma Square.grid {d : G → G → ℝ} (h : Square d) (bit : ∀ a : G, a + a = 0)
    {ι : Type} (f : ι → G) (s : Finset ι) :
    shift d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, shift d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shift, h.self]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h.subadd bit ..).trans (add_le_add le_rfl ih)

/-- Squared jump of a scalar function. -/
def jump {S : Type} (f : S → ℝ) (x y : S) := (f x - f y) ^ 2

lemma square_jump {S : Type} (f : S → ℝ) : Square (jump f) where
  self := by simp [jump]
  comm := by intros; unfold jump; ring
  quad a b c e := by
    unfold jump
    linear_combination sq_nonneg (f a + f b - f c - f e)

/-- Squared wire distance. -/
def hop {S : Type} (p : Price ℚ S) (x y : S) := p.d x y ^ 2

lemma square_hop {S : Type} (p : Price ℚ S) : Square (hop p) where
  self := by simp [hop, d_self]
  comm := by intros; unfold hop; rw [d_comm]
  quad := d_quad p

/-- Mean absolute deviation. -/
def scatter {S : Type} [Fintype S] (f : S → ℝ) := 𝔼 x, |f x - (𝔼 y, f y)|

lemma scatter_le {f : G → ℝ} {e : ℝ}
    (h : ∀ a, (𝔼 x, |f x - f (x + a)|) ≤ e) : scatter f ≤ e := by
  calc
    _ ≤ 𝔼 x, 𝔼 y, |f x - f y| := expect_le_expect (fun x _ => by
      simpa [expect_sub_distrib] using (abs_expect_le univ (fun y => f x - f y)))
    _ ≤ _ := by rw [pairs]; exact expect_le univ_nonempty (fun a _ => h a)

lemma find_near {ι S : Type} [Fintype ι] [Fintype S] [Nonempty S]
    (f : ι → S → ℝ) {e : ℝ} (h : ∀ i, scatter (f i) ≤ e) :
    ∃ x, ∀ i, |f i x - (𝔼 y, f i y)| ≤ Fintype.card ι * e := by
  have b : (𝔼 x, ∑ i, |f i x - (𝔼 y, f i y)|) ≤ Fintype.card ι * e := by
    rw [expect_sum_comm]
    apply (sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans
    simp
  obtain ⟨x, _, t⟩ := exists_le_of_expect_le univ_nonempty b
  exact ⟨x, fun i => (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ i)).trans t⟩

lemma scatter_shift (f : G → ℝ) (a : G) :
    scatter (fun x => f (x + a)) = scatter f := by
  unfold scatter
  rw [around]
  exact around (fun x => |f x - _|) _
end

/-! ### From Euc/Gain.lean -/
section
open Finset Filter Topology

variable {k : ℕ}

/-- Squared-distance tolerance for cube exclusion. -/
lemma exclusion (fail : ¬EucFlatOAI k) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : Price ℚ (Finset (Fin k)),
      ¬ (∀ s t, |hop q s t - (symmDiff s t).card| ≤ η) := by
  by_contra! bad
  choose p near using fun n : ℕ => bad (1 / (n + 1)) (by positivity)
  let U := Ultrafilter.of (atTop (α := ℕ))
  have lim (s t) : Tendsto (fun n => hop (p n) s t) U
      (𝓝 ((symmDiff s t).card : ℝ)) := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => near n s t)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have bounded (s t) : ∃ c, ∀ᶠ n in U, (p n).d s t ≤ c := by
    refine ⟨(symmDiff s t).card + 2, ?_⟩
    filter_upwards [(lim s t).eventually_le_const (lt_add_one _)] with n h
    unfold hop at h
    nlinarith
  obtain ⟨q, end_⟩ := ultralimit U p bounded
  exact fail (cube q (fun s t => by
    apply (sq_eq_sq₀ (d_nn ..) dist_nonneg).mp
    rw [corner_sq]
    exact tendsto_nhds_unique ((end_ s t).pow 2) (lim s t)))

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Small scatter in squared distance for each translation. -/
def Concentrated (p : Price ℚ G) (e : ℝ) :=
  ∀ a, scatter (fun x => hop p x (x + a)) ≤ e

/-- Sampling subset sums at a common translate, nearly realizing expected squared distances. -/
lemma sample_cube (p : Price ℚ G) (bit : ∀ x : G, x + x = 0)
    {e : ℝ} (h : Concentrated p e) (a : Fin k → G) :
    ∃ q : Price ℚ (Finset (Fin k)), ∀ s t,
      |hop q s t - shift (hop p) (∑ i ∈ symmDiff s t, a i)| ≤
        Fintype.card (Finset (Fin k) × Finset (Fin k)) * e := by
  let f (st : Finset (Fin k) × Finset (Fin k)) (x) :=
    let y := x + ∑ i ∈ st.1, a i
    hop p y (y + ∑ i ∈ symmDiff st.1 st.2, a i)
  have cost st : scatter (f st) ≤ e :=
    le_trans (scatter_shift (fun x => hop p x (x + _)) _).le (h _)
  obtain ⟨x, l⟩ := find_near f cost
  refine ⟨p.pull (fun s => x + ∑ i ∈ s, a i), fun s t => ?_⟩
  have avg : (𝔼 y, f (s, t) y) = shift (hop p) (∑ i ∈ symmDiff s t, a i) :=
    around (fun y => hop p y (y + _)) _
  have id : x + (∑ i ∈ t, a i) = x + (∑ i ∈ s, a i) + ∑ i ∈ symmDiff s t, a i := by
    rw [add_assoc, add_right_inj]
    have as_filter (s : Finset (Fin k)) :
        (∑ i ∈ s, a i) = ∑ i, if i ∈ s then a i else 0 := by
      rw [← sum_filter]
      simp
    rw [as_filter t, as_filter s, as_filter (symmDiff s t), ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases u : i ∈ s <;> by_cases v : i ∈ t <;> simp [u, v, bit, mem_symmDiff]
  rw [← avg, hop, Price.d_pull, id]
  exact l (s, t)

/-- Near saturation in subadditivity (with uniform budget on component energies) forces near
saturation on each subsum. -/
lemma near_max (p : Price ℚ G) (bit : ∀ x : G, x + x = 0)
    (a : Fin k → G) {w δ : ℝ} (d0 : 0 ≤ δ)
    (edge : ∀ i, shift (hop p) (a i) ≤ w)
    (diag : k * w - δ ≤ shift (hop p) (∑ i, a i)) (s : Finset (Fin k)) :
    |shift (hop p) (∑ i ∈ s, a i) - s.card * w| ≤ δ := by
  have high (t) : shift (hop p) (∑ i ∈ t, a i) ≤ t.card * w := by
    apply ((square_hop p).grid bit a t).trans
    simpa using sum_le_card_nsmul t _ _ (fun i _ => edge i)
  have h := (square_hop p).subadd bit (∑ i ∈ s, a i) (∑ i ∈ sᶜ, a i)
  rw [sum_add_sum_compl] at h
  have c : (k : ℝ) = s.card + sᶜ.card := by exact_mod_cast (by simp : k = s.card + sᶜ.card)
  have cw := congrArg (· * w) c
  exact abs_le.mpr ⟨by linarith [high sᶜ], by linarith [high s]⟩

/-- Energy of any sum of `k` increments is bounded by `ρ * (k * w)` if increments have energy at
most `w` and there's concentration on that scale (`τ * w`). -/
def Gain (k : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (p : Price ℚ G),
    (∀ x : G, x + x = 0) → ∀ (w : ℝ), 0 < w → Concentrated p (τ * w) →
      ∀ (a : Fin k → G), (∀ i, shift (hop p) (a i) ≤ w) →
        shift (hop p) (∑ i, a i) ≤ ρ * (k * w)

lemma gain (fail : ¬EucFlatOAI k) (k0 : 0 < k) :
    ∃ ρ τ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < τ ∧ Gain k ρ τ := by
  obtain ⟨η, pos, gap⟩ := exclusion fail
  obtain ⟨t, t0, t1⟩ := exists_between (lt_min pos (show 0 < (k : ℝ) by positivity))
  let N := Fintype.card (Finset (Fin k) × Finset (Fin k))
  refine ⟨1 - t / 2 / k, t / 2 / N, ⟨?_, ?_⟩, by unfold N; positivity, ?_⟩
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [(lt_min_iff.mp t1).2]))
  · exact sub_lt_self _ (by positivity)
  intro H _ _ p bit w w0 conc a edge
  by_contra! diag
  rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at diag
  obtain ⟨q, near⟩ := sample_cube p bit conc a
  apply gap (q.scale (Real.sqrt w)⁻¹ (by positivity))
  intro s r
  rw [hop, Price.d_scale, mul_pow, inv_pow, Real.sq_sqrt w0.le]
  apply le_of_mul_le_mul_right _ w0
  rw [show ∀ x, |x| * w = |x * w| by simp [abs_mul, abs_of_pos w0], sub_mul,
    mul_right_comm, inv_mul_cancel₀ w0.ne', one_mul]
  apply (abs_sub_le _ (shift (hop p) (∑ i ∈ symmDiff s r, a i)) _).trans
  apply (add_le_add (near s r) (near_max p bit a (by positivity) edge diag.le _)).trans
  change (N : ℝ) * _ + _ ≤ _
  rw [← mul_assoc, mul_div_cancel₀ _ (by unfold N; positivity)]
  nlinarith [(lt_min_iff.mp t1).1]
end

/-! ### From Euc/Scatter.lean -/
section
/-! Concentration for smoothed box prices. -/




namespace Box


variable {n b : ℕ}

/-- Scalar Lipschitz implies small translation energies by subadditivity. -/
lemma lip_step {g : Word n b → ℝ} {c : ℝ} (c0 : 0 ≤ c)
    (lip : ∀ x y, g x - g y ≤ c * H x y) (a : Word n b) :
    shift (jump g) a ≤ n * c ^ 2 := by
  obtain ⟨d, wt, rfl⟩ := partition a n 1 (by simpa using max_wt a)
  have one (i) : shift (jump g) (d i) ≤ c ^ 2 := by
    refine expect_le univ_nonempty (fun x _ => ?_)
    have h := lip x (x + d i)
    have h' := lip (x + d i) x
    rw [show H _ x = H x _ from hammingDist_comm ..] at h'
    rw [H_step] at h h'
    have : c * Box.wt (d i) ≤ c := mul_le_of_le_one_right c0 (by exact_mod_cast wt i)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg c0]; rw [abs_le]; constructor <;> linarith)
  apply ((square_jump g).grid bit d univ).trans
  simpa using sum_le_card_nsmul univ _ _ (fun i _ => one i)

/-- Small scatter for approximately Lipschitz functions via Lipschitz minorant. -/
lemma concentration {f : Word n b → ℝ} {e c : ℝ} (pos : 0 < e)
    (c0 : 0 ≤ c)
    (small : n * c ^ 2 ≤ e ^ 2 / 2)
    (modulus : ∀ x y, f x - f y ≤ c * H x y + e / 8) :
    scatter f ≤ e := by
  choose y _ low using fun x => univ.exists_min_image (fun y => f y + c * H x y) univ_nonempty
  let g x := f (y x) + c * H x (y x)
  have near x : g x ≤ f x ∧ f x ≤ g x + e / 8 :=
    ⟨by simpa [g, H] using low x x (mem_univ _), by unfold g; linarith [modulus x (y x)]⟩
  have lip x z : g x - g z ≤ c * H x z := by
    have t : (H x (y z) : ℝ) ≤ H x z + H z (y z) := by
      unfold H
      exact_mod_cast hammingDist_triangle x z (y z)
    unfold g
    linarith [low x (y z) (mem_univ _), mul_le_mul_of_nonneg_left t c0]
  refine scatter_le (fun a => ?_)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_expect]
  have cost x z : e * |f x - f z| ≤ jump g x z + e ^ 2 / 2 := by
    have t : |f x - f z| ≤ |g x - g z| + e / 8 := by
      rw [abs_le]
      constructor <;> linarith [near x, near z, abs_le.mp (le_refl |g x - g z|)]
    unfold jump
    linarith [sq_nonneg (|g x - g z| - e / 2), sq_abs (g x - g z),
      mul_le_mul_of_nonneg_left t pos.le, sq_nonneg e]
  apply (expect_le_expect (fun x _ => cost x _)).trans
  rw [expect_add_distrib, Fintype.expect_const]
  change shift (jump g) a + _ ≤ _
  linarith [lip_step c0 lip a]

/-- Distances bounded by scaled sqrt normalized Hamming. -/
def Smooth (A : ℝ) (p : Price ℚ (Word n b)) : Prop :=
  ∀ x y, hop p x y ≤ A ^ 2 / n * H x y

lemma diameter {A} {p : Price ℚ (Word n b)} (pos : 0 < A) (h : Smooth A p)
    (np : 0 < n) (x y) : p.d x y ≤ A := by
  refine le_of_sq_le_sq ((h x y).trans ?_) pos.le
  have t : (H x y : ℝ) ≤ n := by exact_mod_cast max_h x y
  exact (mul_le_mul_of_nonneg_left t (by positivity)).trans (by field_simp; exact le_rfl)

lemma modulus {A} {p : Price ℚ (Word n b)} (pos : 0 < A) (h : Smooth A p)
    (np : 0 < n) {e : ℝ} (ep : 0 < e) (a x y : Word n b) :
    hop p x (x + a) - hop p y (y + a) ≤
      (32 * A ^ 4 / e / n) * H x y + e / 8 := by
  have d (u v) : p.d u v * (2 * A) ≤ 16 * A ^ 4 / e / n * H u v + e / 16 := by
    have z := h u v
    unfold hop at z
    linear_combination (norm := skip) (16 * A ^ 2 / e) * z
      + (1 / (16 * e)) * sq_nonneg (16 * A * p.d u v - e)
    apply le_of_eq
    field_simp
    ring
  have z : p.d x (x + a) - p.d y (y + a) ≤ p.d x y + p.d (x + a) (y + a) := by
    linarith [d_rect p x y (y + a) (x + a), d_comm p (x + a) (y + a)]
  unfold hop
  rw [sq_sub_sq, mul_comm]
  apply (mul_le_mul z (show _ ≤ 2 * A from by
    linarith [diameter pos h np x (x + a), diameter pos h np y (y + a)])
    (add_nonneg (d_nn ..) (d_nn ..)) (add_nonneg (d_nn ..) (d_nn ..))).trans
  have d' := d (x + a) (y + a)
  rw [H_offset] at d'
  linear_combination d x y + d'


/-- Squared distances concentrate uniformly at large `n`: for a fixed increment, this scalar
function of the starting point is approximately Lipschitz. -/
lemma calm {A e : ℝ} (pos : 0 < A) (ep : 0 < e) :
    ∀ᶠ n in atTop, ∀ b, ∀ p : Price ℚ (Word n b), Smooth A p → Concentrated p e := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((32 * A ^ 4 / e) ^ 2 / (e ^ 2 / 2))]
    with n np large b p h a
  apply concentration ep _ _ (modulus pos h np ep a)
  · positivity
  · rw [div_le_iff₀ (by positivity)] at large
    rw [div_pow, sq (n : ℝ), ← div_div, mul_div_cancel₀ _ (by positivity)]
    exact (div_le_iff₀' (by positivity)).mpr large

end Box
end

/-! ### From Euc/Iterate.lean -/
section
/-! Iterate translation contraction. -/




namespace Box


variable {k : ℕ} {A ρ τ : ℝ}

/-- Iterate `Gain` on a `k`-ary tree of fixed depth `j` over support-size fraction `1/r`; `n`
large and divisible ensures concentration and that we can partition translations evenly. -/
lemma stage (k0 : 0 < k) (pos : 0 < A)
    (rho : 0 < ρ) (tau : 0 < τ) (gain : Gain k ρ τ)
    (j r : ℕ) (r0 : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ b, ∀ p : Price ℚ (Word n b), Smooth A p →
      ∀ m, n = r * (k ^ j * m) → ∀ x, wt x ≤ k ^ j * m →
        shift (hop p) x ≤ ρ ^ j * A ^ 2 / r := by
  induction j generalizing r with
  | zero =>
    filter_upwards [eventually_gt_atTop 0] with n np b p h m e x wx
    apply expect_le univ_nonempty
    intro y _
    apply (h _ _).trans
    rw [H_step, pow_zero, one_mul]
    field_simp
    exact_mod_cast (Nat.mul_le_mul_right r wx).trans (le_of_eq (by rw [mul_comm, ← e]))
  | succ j ih =>
    let w := ρ ^ j * A ^ 2 / (r * k : ℕ)
    have w0 : 0 < w := by unfold w; positivity
    filter_upwards [ih (r * k) (by positivity), calm pos (mul_pos tau w0)]
      with n step calm b p h m e x wx
    rw [pow_succ', mul_assoc] at wx
    rw [pow_succ', mul_assoc k, ← mul_assoc] at e
    obtain ⟨a, d, rfl⟩ := partition x _ _ wx
    apply (gain p bit w w0 (calm b p h) a (fun i => step b p h m e _ (d i))).trans
    apply le_of_eq
    unfold w
    rw [pow_succ' ρ, Nat.cast_mul]
    field_simp

/-- Iterate until we beat `1`. -/
lemma small_mean (k0 : 0 < k) (pos : 0 < A) (fail : ¬EucFlatOAI k) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in atTop, q ∣ n →
      ∀ b, ∀ p : Price ℚ (Word n b), Smooth A p →
        ∃ x, (𝔼 y, p.d x y) ≤ 1 := by
  obtain ⟨ρ, τ, hr, ht, g⟩ := gain fail k0
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (sq_pos_of_pos pos)) hr.2
  refine ⟨k ^ j, by positivity, ?_⟩
  filter_upwards [stage k0 pos hr.1 ht g j 1 Nat.zero_lt_one]
    with n stage dvd b p h
  obtain ⟨m, rfl⟩ := dvd
  have t : (𝔼 x, 𝔼 y, hop p x y) ≤ 1 := by
    rw [pairs]
    apply expect_le univ_nonempty
    intro a _
    apply (stage b p h m (by simp) a (max_wt _)).trans
    simpa using ((lt_div_iff₀ (sq_pos_of_pos pos)).mp hj).le
  obtain ⟨x, _, tx⟩ := exists_le_of_expect_le univ_nonempty t
  refine ⟨x, ?_⟩
  have e := expect_le_expect (s := univ) (fun y _ =>
    show 2 * p.d x y ≤ 1 + hop p x y by unfold hop; linarith [sq_nonneg (p.d x y - 1)])
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at e
  linarith

end Box
end

/-! ### From Euc/Polish.lean -/
section
/-! Smooth box prices by Kirszbraun extension. -/




namespace Box


variable {n b : ℕ}

lemma two_cells {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℝ) (x y : ι) :
    (∑ i : ι, dist (if i = x then a else 0) (if i = y then a else 0) ^ 2)
      = if x ≠ y then 2 * a ^ 2 else 0 := by
  by_cases e : x = y
  · simp [e]
  rw [ite_eq_left e, two_mul]
  calc
    _ = ∑ i : ι, ((if i = x then a ^ 2 else 0) + if i = y then a ^ 2 else 0) := by
      refine sum_congr rfl (fun i _ => ?_)
      split_ifs with h t t
      · exact (e (h.symm.trans t)).elim
      · simp
      · simp
      · simp
    _ = _ := by simp [sum_add_distrib]

/-- Coordinates for one-hot symbols and word spikes. -/
abbrev Pins (n b : ℕ) := (Fin n × Symbol b) ⊕ Word n b

/-- Ambient space of the spiked placement. -/
abbrev Wheel (n b : ℕ) := EuclideanSpace ℝ (Pins n b)

/-- Placement by concatenated one-hot symbols plus orthogonal spike per word. -/
def loc (c t : ℝ) (x : Word n b) : Wheel n b :=
  WithLp.toLp 2 (Sum.elim
    (fun ij => if ij.2 = x ij.1 then Real.sqrt (c / 2) else 0)
    (fun i => if i = x then t else 0))

lemma loc_sq {c : ℝ} (c0 : 0 ≤ c) (t : ℝ) (x y : Word n b) :
    dist (loc c t x) (loc c t y) ^ 2 = c * H x y + if x ≠ y then 2 * t ^ 2 else 0 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [loc, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, two_cells,
    Real.sq_sqrt (by positivity : 0 ≤ c / 2)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, H, hammingDist]
  ring

lemma loc_one (c : ℝ) (x : Word n b) : dist (loc c 1 x) (loc c 0 x) = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type]
  simp [loc]


/-- Transfer to a smooth price: distances dominated by spiked placement; extend to unspiked
sites by Kirsz. -/
lemma polish (p : Price ℚ (Word n b)) {A : ℝ}
    (hop_cap : ∀ x y, hop p x y ≤ A ^ 2 / n * H x y + 1) :
    ∃ q : Price ℚ (Word n b), Smooth A q ∧
      ∀ x y, p.d x y ≤ q.d x y + 2 := by
  let c := A ^ 2 / n
  have c0 : 0 ≤ c := by unfold c; positivity
  let f : Word n b ⊕ Word n b → Wheel n b := Sum.elim (loc c 1) (loc c 0)
  have cap (x y) : p.d x y ≤ dist (f (.inl x)) (f (.inl y)) := by
    by_cases e : x = y
    · rw [e, d_self]; exact dist_nonneg
    apply le_of_sq_le_sq _ dist_nonneg
    apply (hop_cap x y).trans
    simp only [f, Sum.elim_inl, loc_sq c0, ite_eq_left e]
    exact add_le_add le_rfl (by norm_num)
  obtain ⟨q, d, h⟩ := kirsz p f Sum.inl Sum.inl_injective cap
  refine ⟨q.pull Sum.inr, fun x y => ?_, fun x y => ?_⟩
  · rw [hop, Price.d_pull]
    apply (pow_le_pow_left₀ (d_nn ..) (h ..) 2).trans
    simp [f, loc_sq c0, c]
  · have ok x : q.d (.inl x) (.inr x) ≤ 1 := (h ..).trans_eq (loc_one c x)
    rw [Price.d_pull, ← d]
    linarith [d_rect q (.inl x) (.inr x) (.inr y) (.inl y),
      d_comm q (.inr y) (.inl y), ok x, ok y]

lemma walk (r m : ℕ) (cover : n ≤ r * m) {x : Word n b}
    {P : ℕ → Word n b → Prop} (base : P 0 x)
    (step : ∀ i y, P i y → ∀ a : Ports n b m, P (i + 1) (y + a.val)) (y : Word n b) :
    P r y := by
  have h i z (w : wt z ≤ i * m) : P i (x + z) := by
    induction i generalizing z with
    | zero =>
      have : z = 0 := by
        rw [wt_eq, H, Nat.zero_mul, Nat.le_zero, hammingDist_eq_zero] at w
        exact w
      simpa [this]
    | succ i ih =>
      rw [Nat.succ_mul] at w
      obtain ⟨u, v, uw, vw, rfl⟩ := cut z w
      rw [← add_assoc]
      exact step _ _ (ih _ uw) ⟨_, vw⟩
  exact add_neg_cancel_left x y ▸ h r (-x + y) ((max_wt _).trans cover)

/-- Initial rough bound, within adjacency by edge cap and otherwise by diameter. -/
lemma prepay (p : Price ℚ (Word n b)) (r m : ℕ) (rp : 0 < r)
    (cover : n ≤ r * m)
    (step : ∀ x (a : Ports n b m), p.d x (x + a.val) ≤ 1) (x y) :
    hop p x y ≤ ((r : ℝ) ^ 2) ^ 2 / n * H x y + 1 := by
  by_cases near : H x y ≤ m
  · obtain ⟨a, rfl⟩ : ∃ a, x + a = y := ⟨_, add_neg_cancel_left x y⟩
    rw [H_step] at near
    apply (pow_le_pow_left₀ (d_nn ..) (step x ⟨a, near⟩) 2).trans
    rw [one_pow]
    exact le_add_of_nonneg_left (by positivity)
  have diam : p.d x y ≤ r :=
    walk r m cover (x := x) (P := fun i y => p.d x y ≤ i)
      (by simp [d_self]) (fun _ z hz a => by
        rw [Nat.cast_add, Nat.cast_one]
        exact (d_tri p x z _).trans (add_le_add hz (step z a))) y
  have far := Nat.lt_of_not_ge near
  have np : 0 < n := (Nat.zero_le m).trans_lt (far.trans_le (max_h ..))
  apply (pow_le_pow_left₀ (d_nn ..) diam 2).trans
  apply le_add_of_le_of_nonneg _ zero_le_one
  field_simp
  exact_mod_cast cover.trans (Nat.mul_le_mul (by nlinarith) far.le)

end Box
end

/-! ### From Euc/MeshProof.lean -/
section
namespace Box


variable {n b : ℕ}

/-- Numbering. -/
lemma transport {r m : ℕ} (cover : n ≤ r * m)
    (center : ∀ p : Price ℚ (Word n b),
      (∀ x (a : Ports n b m), p.d x (x + a.val) ≤ 1) → ∃ y, (𝔼 x, p.d y x) ≤ 3) :
    Nonempty (EucMesh (2 ^ (b * n)) (Fintype.card (Ports n b m))) := by
  let e := Fintype.equivFinOfCardEq (card (n := n) (b := b))
  let g := Fintype.equivFin (Ports n b m)
  exact ⟨{
    step := fun i x => e (e.symm x + (g.symm i).val)
    back := by intro i x; simp [add_assoc, bit]
    walk := by
      intro x P hx step y
      simpa using walk r m cover (P := fun _ z => P (e z)) (x := e.symm x)
        (by simpa) (fun i z hz a => by simpa using step (g a) (e z) hz) (e.symm y)
    center := by
      intro p h
      obtain ⟨x, t⟩ := center (p.pull e) (fun x a => by simpa using h (g a) (e x))
      exact ⟨e x, le_of_eq_of_le
        (Fintype.expect_equiv e _ _ (fun y => Price.d_pull ..)).symm t⟩
  }⟩

theorem eucMeshAPI : EucMeshAPI := by
  intro k k0 fail r r0 start
  let l := 2 * r
  have l0 : 0 < l := by unfold l; positivity
  obtain ⟨q, q0, h⟩ := small_mean k0 (A := (l : ℝ) ^ 2) (by positivity) fail
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp h
  let m := q * (s + start)
  let n := l * m
  have large : s + start ≤ n :=
    (Nat.le_mul_of_pos_left _ q0).trans (Nat.le_mul_of_pos_left _ l0)
  specialize hs n (by omega) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  refine ⟨l * n, (by omega : start ≤ n).trans (Nat.le_mul_of_pos_left _ l0),
    Fintype.card (Ports n l m), ?_, transport (r := l) le_rfl ?_⟩
  · apply (Nat.pow_le_pow_left (degree m) r).trans
    rw [← pow_mul, show (n + l * m) * r = l * n by unfold n l; ring]
  · intro p h
    obtain ⟨z, smooth, near⟩ := polish p (prepay p l m l0 le_rfl h)
    obtain ⟨x, avg⟩ := hs l z smooth
    refine ⟨x, (expect_le_expect (fun y _ => near x y)).trans ?_⟩
    rw [expect_add_distrib, Fintype.expect_const]
    linarith

end Box
end

end Conjectures.Bsd.UpperFlatsEucMeshApiV1Proof

theorem Conjectures.Bsd.UpperFlatsEucMeshApiV1 :
    Conjectures.Bsd.UpperFlatsV1.EucMeshAPIProp :=
  fun h => @Conjectures.Bsd.UpperFlatsEucMeshApiV1Proof.Box.eucMeshAPI h
