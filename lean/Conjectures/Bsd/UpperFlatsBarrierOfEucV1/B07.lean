import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCAT
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCube
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice2
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedSpectralBooks2
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorFlat
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorPrice
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B04
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B05
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B06

/-!
Coarse module `B07` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.Transcendence.TensorRate.Distance
  OAI.NumberTheory.Transcendence.TensorRate.CopyCost
  OAI.NumberTheory.Transcendence.TensorRate.FlatLaw
  OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Basic
  OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
  OAI.NumberTheory.Transcendence.TensorRate.Dilation
  OAI.NumberTheory.Transcendence.TensorRate.LowerDilation
  OAI.NumberTheory.Transcendence.TensorRate.Crossing
  OAI.NumberTheory.Transcendence.TensorRate.NoFork
  OAI.NumberTheory.Transcendence.TensorRate.Hull
  OAI.NumberTheory.Transcendence.TensorRate.Convexity
-/


/-! ### OAI.NumberTheory.Transcendence.TensorRate.Distance -/
/-!
# Prices of placements

Building especially on TensorPrice.Labels. Passing through a TensorPrice
price on a larger field gives all its cost laws on arbitrary rates.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical
variable {K F S T I J X : Type} [Field K] [Field F]

namespace PlacementMetric

variable (p : Price K S)

lemma d_self (a : S) : p.d a a = 0 := by
  apply p.pure_cost
  exact Layout.At.pure (s := a) (fun _ _ e =>
    congrArg (wire _ K) (Prod.ext (e.1 rfl) (e.2 rfl)))

lemma triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  (p.res (wiring.join a b c (Fin 2))).trans (p.mul_le _ _)

lemma pair (a b : S) : p.width (cond · a b) = p.d a b := by
  rw [p.d_symm,Price.d,Raw.edge_label,Price.width,
    show (cond · a b) = (fun i : Bool => if i then a else b)
      from funext fun i => by cases i <;> rfl]

lemma width_le [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b) :
    p.width f ≤ ∑ j, p.d (a j) (b j) :=
  (p.res (wiring.tree f a b h (Fin 2))).trans (p.prod_le _ _)

def pseudo : PseudoMetricSpace S where
  dist := p.d
  dist_self := d_self p
  dist_comm := p.d_symm
  dist_triangle := triangle p

lemma pull_eq (f g : T → S) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g := by
  apply Subtype.ext
  funext x
  obtain ⟨r,rfl⟩ := x.exists_rep
  have h' : ∀ i, p.d (g i) (f i) = 0 := fun i => (p.d_symm ..).trans (h i)
  let b := p.move r r.lay.finite_supp.toFinset (by simp)
  exact le_antisymm (by simpa [h] using b f g) (by simpa [h'] using b g f)

lemma separate :
    ∃ (B : Type) (_ : MetricSpace B) (f : S → B) (q : Price K B),
      q.d = dist ∧ Function.Surjective f ∧ q.pull f = p := by
  let := pseudo p
  let f : S → SeparationQuotient S := SeparationQuotient.mk
  have surj : Function.Surjective f := SeparationQuotient.surjective_mk
  obtain ⟨g,hg⟩ := surj.hasRightInverse
  refine ⟨_,inferInstance,f,p.pull g,?_,surj,?_⟩
  · funext a b
    rw [Price.d_pull]
    exact congrArg₂ dist (hg a) (hg b)
  · apply Subtype.ext
    funext x
    rw [Price.pull_apply,Price.pull_apply,Obj.map_map]
    have eq := pull_eq p (g ∘ f) id (fun i => by
      change dist (f (g (f i))) (f i) = _
      rw [hg,dist_self])
    rw [← Price.pull_apply,eq,Price.pull_apply,Obj.map_id]

section

variable [Fintype I] (A : I → Type) [∀ i, Finite (A i)]
  (t : (∀ i, A i) → K) (f g : I → S)

/-- Varying alphabets (adapted from TensorPrice.relay). -/
lemma relay :
    (deployed A t g * ∏ i, (Raw.edge K (f i) (g i) (A i)).obj).Res
      (deployed A t f) := by
  let := Fintype.ofFinite (∀ i, A i)
  let L := Layout.pi (fun i => Layout.atom (g i) (A i))
  let M := Layout.pi (fun i => Layout.atom (f i) (A i))
  let E := fun i => Raw.edge K (f i) (g i) (A i)
  let q := (Raw.of L t).prod (Raw.pi E)
  unfold deployed
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let e : (∀ i, A i) × (∀ i, A i) → q.X := fun p => (p.2,fun i => (p.1 i,p.2 i))
  have he : (M.prod L).Local q.lay e :=
    fun _ _ _ h => ⟨h.2,fun i => ⟨h.1 i,h.2 i⟩⟩
  have k (x y) : q.val (e (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, wire (A i) K (x i,y i) = _
    simp [wire, Finset.prod_boole, ← funext_iff]
  simpa [k] using Layout.res_pull_contract q.val he ((M.prod L).pure_const 1)

lemma move_le :
    p (deployed A t f) - p (deployed A t g) ≤
      ∑ i, p.d (f i) (g i) * bits (A i) := by
  rw [sub_le_iff_le_add']
  refine (p.res (relay A t f g)).trans ((p.mul_le ..).trans ?_)
  gcongr
  refine (p.prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases isEmpty_or_nonempty (A i)
  · have z : (Raw.edge K (f i) (g i) (A i)).obj = 0 :=
      Raw.obj_zero.mpr (funext (fun x => isEmptyElim x.1))
    rw [z,p.zero]
    exact mul_nonneg (p.d_nonneg ..) (bits_nonneg _)
  exact (p.edge ..).le

lemma move :
    |p (deployed A t f) - p (deployed A t g)| ≤
      ∑ i, p.d (f i) (g i) * bits (A i) :=
  abs_sub_le_iff.mpr ⟨move_le p A t f g,(move_le p A t g f).trans_eq
    (Finset.sum_congr rfl (fun _ _ => by rw [p.d_symm]))⟩

end

end PlacementMetric

lemma base_tensor (σ : K →+* F) [Finite X] (L : Layout S X) (t : X → K) :
    Obj.base σ (Raw.of L t).obj = (Raw.of L (σ ∘ t)).obj := rfl

lemma base_sum (σ : K →+* F) [Finite X] [Fintype J] (L : Layout S X) (t : J → X → K) :
    Obj.base σ (Raw.of L (∑ j, t j)).obj = (Raw.of L (∑ j, σ ∘ t j)).obj := by
  rw [base_tensor, show σ ∘ (∑ j, t j) = ∑ j, σ ∘ t j by ext; simp]

lemma Reads.field {L : Layout S X} {t : J → X → K} {s : S}
    (h : Reads L t s) (σ : K →+* F) : Reads L (fun j => σ ∘ t j) s := by
  intro i j x y a b
  exact h i j x y (by simpa using a) (by simpa using b)

lemma rates_rules (p : Rates K S) : PlacementRules p := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have r (x) : q.ρ (Obj.base σ x) = p.ρ x := by
    simp only [Price.ρ,Rates.ρ,Obj.base_eq_zero,g x]
  have D : p.d = q.d := (funext fun a => funext (g.d a)).symm
  have W {I : Type} [Finite I] (f : I → S) : p.width f = q.width f := (g.width f).symm
  refine {
    d_self := D.symm ▸ PlacementMetric.d_self q
    d_comm := D.symm ▸ q.d_symm
    d_nonneg := D.symm ▸ q.d_nonneg
    triangle := D.symm ▸ PlacementMetric.triangle q
    width_mono := fun _ _ h => by rw [W,W]; exact q.width_mono h
    label := fun _ _ _ _ => by rw [W,← g,← Raw.base_obj,Raw.base_label,q.label]
    wire := fun _ _ _ _ _ => by rw [D,← g,← Raw.base_obj,Raw.base_edge,q.edge]
    width_pair := fun _ _ => by rw [D,W,PlacementMetric.pair]
    width_ge := fun _ _ _ => by rw [D,W]; exact q.d_width ..
    width_le := fun _ _ _ h => by rw [D,W]; exact PlacementMetric.width_le _ _ _ _ h
    move := fun A _ t f e => by
      rw [D,← g,← g]; exact PlacementMetric.move q A (σ ∘ t) f e
    sum := ?_
    direct := ?_
  }
  · intro I J X _ _ _ _ f L supp t z
    cases isEmpty_or_nonempty J
    · simp at z
    obtain ⟨j,n,h⟩ := q.sum_hit L (fun j => σ ∘ t j) f supp (by
      rw [← base_sum]; exact base_ne σ (Raw.obj_ne.mpr z))
    rw [← base_tensor,ne_eq,Obj.base_eq_zero] at n
    refine ⟨j,Raw.obj_ne.mp n,?_⟩
    rw [← g,← g,W,base_sum]
    exact h
  · intro I J X _ _ _ _ f L supp t read
    simp_rw [W,← r]
    rw [base_sum]
    exact Full.direct q L _ f supp (fun i => (read i).field σ)

theorem Placements.of_prerequisites : Placements where
  finite := finite_rates
  wiring _ _ _ := ErhDzBsd.NumberTheory.Transcendence.TensorRate.wiring
  collapsed := scaled_lone
  rules := rates_rules
  separate p := by
    obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
    obtain ⟨T,_,f,q',D,surj,rfl⟩ := PlacementMetric.separate q
    have b : PriceLift σ (fun x => q' (Obj.base σ x)) q' := fun _ => rfl
    refine ⟨T,_,f,⟨_,b.rates⟩, (funext fun a => funext (b.d a)).symm.trans D,
      surj, fun a c => (g.d a c).symm.trans ?_, ?_⟩
    · rw [Price.d_pull,D]
    · intro x; rw [← g,Price.pull_apply,Obj.map_base]

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.CopyCost -/
/-!
# Copy cost for ordinary prices

Transfer `LabelCopyBound` from infinite-field prices.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S I J A B X : Type} [Field K]

lemma Rates.copy_cost [LabelCopyBound] [Finite X] [Fintype J] [Nonempty J]
    [Finite A] [Finite B] [Nonempty A]
    (p : Rates K S) (L : Layout S X) (t : J → X → K)
    (a : A → S) (b : B → S) (h : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have stamp' : Obj.base σ (stamp L t b).obj = (stamp L (fun j => σ ∘ t j) b).obj := by
    rw [stamp,stamp,base_sum]
    apply congrArg (fun z => (Raw.of _ z).obj)
    apply Finset.sum_congr rfl
    intro j _
    funext xy
    simp only [Function.comp_apply, tmul_apply, map_mul, apply_ite σ, map_one, map_zero]
  rw [← g, ← g, stamp', base_sum, Rates.width, ← g.width, Rates.width, ← g.width]
  exact LabelCopyBound.copy q L _ a b fun i => (h i).field σ

/-! More width API. -/

lemma Rates.width_congr (p : Rates K S) [Finite I] [Finite J]
    {f : I → S} {g : J → S} (h : Set.range f = Set.range g) :
    p.width f = p.width g :=
  le_antisymm ((rates_rules p).width_mono _ _ h.le) ((rates_rules p).width_mono _ _ h.ge)

lemma Rates.width_empty (p : Rates K S) [Finite I] [IsEmpty I] (f : I → S) :
    p.width f = 0 := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  rw [Rates.width, ← g.width]
  have e : (q.pull f).width id = 0 := (q.pull f).empty_sites _
  rw [q.width_pull, Function.comp_id] at e
  exact e

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.FlatLaw -/
/-!
# Flat diagonal theorem

Supply the inputs for the DiagonalPrice proof.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open DiagonalPrice
open scoped Classical

namespace Rates

variable {K S I E : Type} [Field K]

/-- Evaluate via a map f (fixed through the application of flatDiagonalLaw). -/
def wid (p : Rates K S) (f : E → S) (s : Finset E) : ℝ :=
  p.width (fun i : s => f i)

lemma wid_eq [Finite I] (p : Rates K S) (f : E → S)
    {s : Finset E} (i : I → E) (h : Set.range i = s) :
    p.wid f s = p.width (f ∘ i) :=
  p.width_congr (show Set.range (f ∘ (Subtype.val : s → E)) = Set.range (f ∘ i) by
    simp [Set.range_comp,h])

lemma wid_image (p : Rates K S) (f : E → S) (r : Finset I) (i : I → E) :
    p.wid f (r.image i) = p.width (f ∘ i ∘ (Subtype.val : r → I)) :=
  p.wid_eq f _ (by simp [Set.range_comp])

lemma wid_mono (p : Rates K S) (f : E → S) :
    Monotone (p.wid f) := fun _ _ h =>
  (rates_rules p).width_mono _ _ (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_,h x.property⟩,rfl⟩)

/-- Copy a bit from sites A, charging the price increment from A∩B to B.
`Reads` calculation via TensorClass.diag; cf. also Raw.label_pow.
-/
lemma wid_submodular [LabelCopyBound] (p : Rates K S) (f : E → S) :
    IntersectingSubmodular (p.wid f) := by
  intro A B hn
  let i : ↥(A ∩ B : Finset E) → E := Subtype.val
  let a : A → E := Subtype.val
  let b : B → E := Subtype.val
  have := hn.to_subtype
  have := (hn.mono Finset.inter_subset_left).to_subtype
  let L := Layout.shared (f ∘ a) (Fin 2)
  let t (j : Fin 2) (x : A → Fin 2) : K := if x = (fun _ => j) then 1 else 0
  have read (k) : Reads L t ((f ∘ i) k) := by
    intro j ℓ x y hx hy h
    simp [t] at hx hy
    subst x; subst y
    exact h ⟨_,(Finset.mem_inter.mp k.property).1⟩ rfl
  let c := Sum.elim a b
  have stamp' : (stamp L t (f ∘ b)).obj = (Raw.label K (f ∘ c) (Fin 2)).obj := by
    symm
    rw [Raw.obj_eq]
    refine .inl ⟨Equiv.sumArrowEquivProdArrow .., fun _ _ _ h =>
      ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, ?_⟩
    intro x
    simp only [Raw.label, stamp, Raw.of, shared_expansion, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tmul_apply, t, ite_mul, one_mul, zero_mul, ← ite_and]
    simp [funext_iff]
  have h := p.copy_cost L t (f ∘ i) (f ∘ b) read

  have join : Sum.elim (f ∘ i) (f ∘ b) = f ∘ Sum.elim i b := funext (by rintro (_|_) <;> rfl)
  have range : Set.range (Sum.elim i b) = B := by simp [i,b]; exact fun _ h => h.2
  rw [stamp', show ∑ j, t j = shared A (Fin 2) K from (shared_expansion ..).symm,
    join, ← p.wid_eq f _ range, bits_two, mul_one] at h
  change p.width (f ∘ c) ≤ p.wid f A + (p.wid f B - p.wid f (A ∩ B)) at h
  rw [p.wid_eq f c (by simp [c,a,b])]
  linarith

lemma map_coin [Finite I] (p : Rates K S) (f : I → S) :
    p (Obj.map f ((Raw.label K id (Fin 2)).obj)) = p.width f := by
  rw [← Raw.map_obj, Raw.map_label]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma wid_laws [LabelCopyBound] (jc : JointConvexity) (tri : TriangleWidthLaw)
    (p : Rates K S) (f : E → S) (C : Set E) (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y) :
    DiagonalPriceLawsOn C (p.wid f) where
  monotone := p.wid_mono f
  submodular := p.wid_submodular f
  wire x hx y hy := by
    rw [p.wid_eq f (cond · x y) (by ext; simp [or_comm,eq_comm]),
      show f ∘ (cond · x y) = (cond · (f x) (f y)) from funext (by rintro (_|_) <;> rfl),
      (rates_rules p).width_pair, hd x hx y hy]
  triangle_le x hx y hy z hz := by
    rw [p.wid_eq f ![x,y,z] (by ext; simp [eq_comm]; tauto)]
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2),
      ← hd x hx y hy, ← hd y hy z hz, ← hd z hz x hx]
    exact tri p (f ∘ ![x,y,z])
  -- Uses also code/material from Chevron.Pricing (total_convex).
  jointlyConvex := by
    intro P _ h a b ha hb he
    obtain rfl : a = 1-b := by linarith
    rw [wid_image,wid_image,wid_image, ← map_coin, ← map_coin, ← map_coin]
    have both (x : P) := h x.1 x.2
    have mid (x : P) := hc (both x).1 (both x).2 ha hb he
    apply jc _ _ _ _ _ _ ⟨hb,by linarith⟩
    · intro x
      simp only [Function.comp_apply]
      rw [hd _ (both x).1 _ (mid x), hd _ (both x).1 _ (both x).2,
        ← AffineMap.lineMap_apply_module, dist_comm, dist_lineMap_left, Real.norm_of_nonneg hb]
    · intro x
      simp only [Function.comp_apply]
      rw [hd _ (mid x) _ (both x).2, hd _ (both x).1 _ (both x).2,
        ← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg ha]

end Rates

theorem FlatLaw.of_prerequisites [LabelCopyBound] (jc : JointConvexity) (tri : TriangleWidthLaw) :
    FlatLaw := by
  intro K S E _ _ _ _ _ _ d p C hc g hd I _ i
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) d
  cases isEmpty_or_nonempty I with
  | inl h => simp [p.width_empty]
  | inr h =>
    have : Nonempty C := h.map i
    obtain ⟨f,hf⟩ := (Subtype.val_injective (p := fun x => x ∈ C)).hasLeftInverse
    let e := g ∘ f
    have ei : g ∘ i = e ∘ (fun a => (i a : E)) := funext fun a => congrArg g (hf (i a)).symm
    have laws := p.wid_laws jc tri e C hc (by
      intro x hx y hy
      simp only [e, Function.comp_apply, hd,
        show f x = _ from hf ⟨x,hx⟩, show f y = _ from hf ⟨y,hy⟩]
      rfl)
    let s := Finset.univ.image (fun a => (i a : E))
    have hs : s.Nonempty := Finset.univ_nonempty.image _
    have range : Set.range (fun a => (i a : E)) = s := by simp [s]
    rw [ei, ← p.wid_eq _ _ range, W_eq hs]
    exact flatDiagonalLaw laws hc s hs (by rw [← range]; rintro _ ⟨a,rfl⟩; exact (i a).property)

-- As in Chevron.Pricing.
theorem Patch.of_prerequisites [PriceCorrespondence] (fl : FlatLaw) : Patch where
  width p hd g :=
    fl ⟨_,PriceCorrespondence.rates p⟩ Set.univ convex_univ Subtype.val
      (fun x y => congrFun (congrFun hd x) y) (fun i => ⟨g i,trivial⟩)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Basic -/
noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Filter

/-! ### Rules of the price -/

def det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

/-- A directed side of a convex polygon: nontrivial maximal edge, polygon
on the left. A segment as polygon gives both directions. -/
def Side (K : Set Plane) (a b : Plane) : Prop :=
  a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ ∀ x ∈ K,
    0 ≤ det (b - a) (x - a) ∧ (det (b - a) (x - a) = 0 → x ∈ segment ℝ a b)

def halfPerimeter (K : Set Plane) : ℝ :=
  (∑ᶠ e : {e : Plane × Plane // Side K e.1 e.2}, dist e.val.1 e.val.2) / 2

def Δ (S : Finset Plane) : ℝ :=
  halfPerimeter (convexHull ℝ (S : Set Plane))

/-- Leg layout for an agreement tensor. -/
abbrev broadcast (S : Finset Plane) (A : Type) :=
  Layout.shared (fun x : S => (x : Plane)) A

def readable {X A : Type} (L : Layout Plane X) (t : X → ℂ) (f : X → A)
    (S : Finset Plane) : Prop :=
  ∀ s ∈ S, ∀ x y, t x ≠ 0 → t y ≠ 0 → L.rel s x y → f x = f y

def extended {X A : Type} (t : X → ℂ) (f : X → A) (S : Finset Plane) :
    X × (S → A) → ℂ :=
  fun (x, y) => if y = (fun _ => f x) then t x else 0

/-- In real-bound form. `FTP L t c` reads “the price of t placed
according to L is ≤ c”. -/
structure Rules : Prop where
  sides_finite (S : Finset Plane) :
    Set.Finite {e : Plane × Plane | Side (convexHull ℝ (S : Set Plane)) e.1 e.2}
  delta_eq_width (S : Finset Plane) : Δ S = width S

  -- Local rules
  zero {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (c : ℝ) :
    FTP L 0 c
  price {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) :
    t ≠ 0 → ∃ p : ℝ, 0 ≤ p ∧ ∀ c, (FTP L t c ↔ p ≤ c)
  single {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp.Subsingleton) (t : X → ℂ) : FTP L t 0
  reindex {X X' : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (t : X → ℂ) (e : X' ≃ X) (c : ℝ) :
    FTP (L.comap e) (t ∘ e) c ↔ FTP L t c
  res {X X' : Type} [Finite X] [Finite X'] [Nonempty X] [Nonempty X']
    {L : Layout Plane X} {L' : Layout Plane X'} {t : X → ℂ} {t' : X' → ℂ} {c : ℝ} :
    L.Res t L' t' → FTP L t c → FTP L' t' c
  product {X X' : Type} [Finite X] [Finite X'] [Nonempty X] [Nonempty X']
    {L : Layout Plane X} {L' : Layout Plane X'} {t : X → ℂ} {t' : X' → ℂ} {c c' : ℝ} :
    FTP L t c → FTP L' t' c' → FTP (L.prod L') (tmul t t') (c + c')

  -- Sums
  sum {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    {S : Finset Plane} (hS : L.supp ⊆ S) {I : Type} [Fintype I] [Nonempty I]
    (t : I → X → ℂ) (c : I → ℝ) (b : ℝ)
    (ht : ∀ i, FTP L (t i) (c i)) (hb : ∀ i, c i ≤ b) :
    FTP L (∑ i, t i) (b + Δ S * bits I) ∧
    (0 < Δ S →
      let p := Δ S * Real.logb 2 (∑ i, (2 : ℝ) ^ (c i / Δ S))
      FTP L (∑ i, t i) p ∧ p ≤ b + Δ S * bits I)

  -- Cloning
  agreement (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] (c : ℝ) :
    FTP (broadcast S A) (shared S A ℂ) c ↔ Δ S * bits A ≤ c
  payback {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (t : X → ℂ) (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] (c : ℝ) :
    FTP (L.prod (broadcast S A)) (tmul t (shared S A ℂ)) (c + Δ S * bits A) ↔ FTP L t c
  move {X A : Type} [Finite X] [Finite A] [Nonempty X] [Nonempty A]
    (L : Layout Plane X) (a b : Plane) (t : X × A → ℂ) (c : ℝ) :
    FTP (L.prod (Layout.atom a A)) t c →
    FTP (L.prod (Layout.atom b A)) t (c + dist a b * bits A)

  -- Copying
  copy {X A : Type} [Finite X] [Finite A] [Nonempty X] [Nonempty A]
    {L : Layout Plane X} {t : X → ℂ} {f : X → A} {S : Finset Plane} {c : ℝ}
    (ht : FTP L t c) (hS : S.Nonempty) (hr : readable L t f S)
    (h : ℕ) (hh : (f '' Function.support t).ncard ≤ h) (S' : Finset Plane) :
    FTP (L.prod (broadcast S' A)) (extended t f S')
      (c + (Δ (S ∪ S') - Δ S) * Real.logb 2 h)

  -- Limits
  closed {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (c : ℝ) :
    IsClosed {t : X → ℂ | FTP L t c}

/-! ### The test -/

def plus : Plane := !₂[1/2, 0]
def minus : Plane := !₂[-1/2, 0]
def u (η : ℝ) : Plane := !₂[0, η]
def v (η : ℝ) : Plane := !₂[-1/2, 4 * η]
def w (η : ℝ) : Plane := !₂[1/2, 4 * η]
def triangle (η : ℝ) : Finset Plane := {u η, v η, w η}

structure Test where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1
  Pass : Type
  [passGroup : AddCommGroup Pass]
  [passFinite : Fintype Pass]
  Sym : Type
  [symGroup : AddCommGroup Sym]
  [symFinite : Fintype Sym]

instance (t : Test) : AddCommGroup t.Pass := t.passGroup
instance (t : Test) : Fintype t.Pass := t.passFinite
instance (t : Test) : AddCommGroup t.Sym := t.symGroup
instance (t : Test) : Fintype t.Sym := t.symFinite

namespace Test

variable (t : Test)

/-- Pass symbols; then endpoint symbols; then the three inputs. -/
abbrev X := (t.Pass × t.Pass) × (t.Sym × t.Sym) × t.Sym × t.Sym × t.Sym

def sites : Layout Plane t.X :=
  (Layout.wire plus minus _).prod
    ((Layout.wire plus minus _).prod (Layout.triple (u t.η) (v t.η) (w t.η) _))

def Y : t.X → ℂ := fun ((j, k), (x, y), p, q, r) =>
  if j = k ∧ x = y ∧ x = p + q + r then 1 else 0

def value : ℝ :=
  bits (t.Pass × t.Sym) +
    (Δ (triangle t.η) + (Real.sqrt (1/4 + t.η^2) - 1/2)) * bits t.Sym

end Test

/-! ### The barrier -/

def fro {X : Type} [Fintype X] (f : X → ℂ) : ℝ :=
  Real.sqrt (∑ x, ‖f x‖ ^ 2)

def K (L : ℝ) := (2 : ℝ) ^ (L ^ 2)

def Q (L : ℝ) := ⌊Real.sqrt (K L)⌋₊

def mass {I : Type} (F : MvPolynomial I ℤ) : ℝ :=
  ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|

/-- Certification at price c. Bounds on total degrees, log coefficient
norms, log parameter magnitudes are respectively D, M, H. -/
def Certified {X : Type} (L : Layout Plane X) (x : X → ℂ) (c D M H : ℝ) : Prop :=
  ∃ (I : Type) (F : X → MvPolynomial I ℤ) (a : I → ℂ),
    (∀ i, ((F i).totalDegree : ℝ) ≤ D) ∧
    (∀ i, Real.logb 2 (1 + mass (F i)) ≤ M) ∧
    (∀ j, Real.logb 2 (max 1 ‖a j‖) ≤ H) ∧
    (∀ z : I → ℂ, FTP L (fun i => MvPolynomial.aeval z (F i)) c) ∧
    (∀ i, x i = MvPolynomial.aeval a (F i))

/-- **thm:T (price barrier).** Even a certain inverse polynomial
tolerance on the relative error suffices. -/
structure Barrier : Prop where
  rules : Rules
  test (t : Test) (c : ℝ) : FTP t.sites t.Y c ↔ t.value ≤ c
  result (size degree logMass logMagnitude : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ b : ℕ, ∀ᶠ L : ℝ in atTop, ∀ t : Test,
      bits t.X ≤ size.eval L →
      ∀ (x G E : t.X → ℂ),
        (∀ i, t.Y i = (x i).re + G i + E i) →
        (∀ i, ∃ z : ℤ, G i = 2 ^ Q L * (z : ℂ)) →
        fro E / fro t.Y ≤ 1 / L ^ b →
        ∀ c : ℝ, Certified t.sites x c (degree.eval L) (logMass.eval L)
          (logMagnitude.eval (K L)) →
        t.value - C * L ^ 2 ≤ c

end ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.TensorCost

/-! ### OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth -/
/-!
# Perimeter and Gaussian width; the test geometry

Fix a horizontal projection. Every vertical line across the range
meets a unique lower side, using half-open horizontal intervals.
We construct these sides by a sweep in slope, and thus also get
finiteness. This yields the perimeter formula by averaging over
projection directions.

We then collect facts on the shapes for the geometric amplifier,
including the stencil cover check.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open scoped RealInnerProductSpace

namespace Sweep

def X (g : Plane) : Plane →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap

lemma X_eq (g x : Plane) : X g x = ⟪x, g⟫ := real_inner_comm x g

def Y (g : Plane) (m : ℝ) : Plane →ₗ[ℝ] ℝ :=
  X (Cap.orth g) - m • X g

lemma Y_eq (g : Plane) (m : ℝ) (x : Plane) :
    Y g m x = X (Cap.orth g) x - m * X g x := rfl

variable {g : Plane} {m : ℝ}

lemma coord_ext (hg : g ≠ 0) {x y : Plane}
    (h : X g x = X g y) (h' : Y g m x = Y g m y) : x = y := by
  rw [Y_eq, Y_eq, h, sub_left_inj] at h'
  simp only [X_eq] at h h'
  exact ext_inner_right ℝ fun z => mul_right_cancel₀ (show ‖g‖^2 ≠ 0 by positivity)
    (by rw [Cap.projection, Cap.projection, h, h'])

lemma det_XY (g : Plane) (m : ℝ) (p q : Plane) :
    ‖g‖^2 * det p q = X g p * Y g m q - Y g m p * X g q := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [det, Real.inner_apply, Y_eq, X_eq, PiLp.inner_apply, Cap.orth, Fin.sum_univ_two]
  simp
  ring

variable {A : Set Plane} {a b : Plane}

/-- Description of lower side via minimizing the oblique coordinate. -/
structure Low (g : Plane) (m : ℝ) (A : Set Plane) (a b : Plane) : Prop where
  left : a ∈ A
  right : b ∈ A
  lt : X g a < X g b
  level : Y g m b = Y g m a
  minimal : ∀ z ∈ A, Y g m a ≤ Y g m z
  hull : ∀ z ∈ A, Y g m z = Y g m a → X g z ∈ Set.Icc (X g a) (X g b)

lemma side_iff (hg : g ≠ 0) (hl : X g a < X g b)
    (he : Y g m b = Y g m a) : Side A a b ↔ Low g m A a b := by
  have im (f : Plane →ₗ[ℝ] ℝ) : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
    image_segment ℝ f.toAffineMap a b
  have ix (z : Plane) (hz : Y g m z = Y g m a) :
      z ∈ segment ℝ a b ↔ X g z ∈ Set.Icc (X g a) (X g b) := by
    rw [← segment_eq_Icc hl.le, ← im]
    refine ⟨Set.mem_image_of_mem _, ?_⟩
    rintro ⟨w, hw, h⟩
    suffices w = z by rwa [← this]
    apply coord_ext hg h (m := m)
    have := Set.mem_image_of_mem (Y g m) hw
    rwa [im, he, ← hz, segment_same, Set.mem_singleton_iff] at this
  have hm (z : Plane) :
      ‖g‖^2 * det (b-a) (z-a) =
        (X g b - X g a) * (Y g m z - Y g m a) := by
    simp [det_XY g m, map_sub, he]
  have p : 0 < ‖g‖^2 := by positivity
  have q := sub_pos.mpr hl
  have hs z : (0 ≤ det (b-a) (z-a)) ↔ Y g m a ≤ Y g m z := by
    rw [← mul_nonneg_iff_of_pos_left p, hm, mul_nonneg_iff_of_pos_left q, sub_nonneg]
  have heq z : det (b-a) (z-a) = 0 ↔ Y g m z = Y g m a := by
    rw [← mul_eq_zero_iff_left p.ne', hm, mul_eq_zero_iff_left q.ne', sub_eq_zero]
  simp only [Side, hs, heq]
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, hl, he, fun z h' => (h.2.2.2 z h').1, ?_⟩, ?_⟩
  · exact fun z hz hy => (ix z hy).mp ((h.2.2.2 z hz).2 hy)
  · intro h
    exact ⟨ne_of_apply_ne _ hl.ne, h.left, h.right, fun z hz =>
      ⟨h.minimal z hz, fun hy => (ix z hy).mpr (h.hull z hz hy)⟩⟩

def slope (g a b : Plane) : ℝ :=
  (X (Cap.orth g) b - X (Cap.orth g) a) / (X g b - X g a)

lemma Y_le_left (hx : X g a < X g b) : Y g m a ≤ Y g m b ↔ m ≤ slope g a b := by
  rw [slope, le_div_iff₀ (sub_pos.mpr hx), Y_eq, Y_eq]
  constructor <;> intro h <;> linarith only [h]

lemma Y_le_right (hx : X g a < X g b) : Y g m b ≤ Y g m a ↔ slope g a b ≤ m := by
  rw [slope, div_le_iff₀ (sub_pos.mpr hx), Y_eq, Y_eq]
  constructor <;> intro h <;> linarith only [h]

lemma side_low (hg : g ≠ 0) (hx : X g a < X g b) :
    Side A a b ↔ Low g (slope g a b) A a b :=
  side_iff hg hx (le_antisymm ((Y_le_right hx).mpr le_rfl) ((Y_le_left hx).mpr le_rfl))

variable {u : ℝ} {c d : Plane}

lemma Low.same (hg : g ≠ 0) (h : Low g m A a b) (k : Low g m A c d) :
    a = c ∧ b = d := by
  have e := le_antisymm (h.minimal _ k.left) (k.minimal _ h.left)
  refine ⟨coord_ext hg ?_ e, coord_ext hg ?_ (h.level.trans (e.trans k.level.symm))⟩
  · exact le_antisymm (h.hull _ k.left e.symm).1 (k.hull _ h.left e).1
  · exact le_antisymm (k.hull _ h.right (h.level.trans e)).2
      (h.hull _ k.right (k.level.trans e.symm)).2

lemma Low.le {m' : ℝ} (h : Low g m A a b) (k : Low g m' A c d) (hx : X g a < X g d) :
    m ≤ m' :=
  le_trans ((Y_le_left hx).mp (h.minimal _ k.right))
    ((Y_le_right hx).mp (k.level.le.trans (k.minimal _ h.left)))

lemma unique_side (hg : g ≠ 0) (h : Side A a b) (k : Side A c d)
    (hx : u ∈ Set.Ico (X g a) (X g b)) (kx : u ∈ Set.Ico (X g c) (X g d)) :
    a = c ∧ b = d := by
  rw [side_low hg (hx.1.trans_lt hx.2)] at h
  rw [side_low hg (kx.1.trans_lt kx.2)] at k
  have e := le_antisymm (h.le k (hx.1.trans_lt kx.2)) (k.le h (kx.1.trans_lt hx.2))
  rw [e] at h
  exact Low.same hg h k

lemma Low.convexHull_mem (h : Low g m A a b) :
    Low g m (convexHull ℝ A) a b := by
  let y := Y g m a
  have hb : convexHull ℝ A ⊆ {z | y ≤ Y g m z ∧
      (Y g m z = y → X g z ∈ Set.Icc (X g a) (X g b))} := by
    refine convexHull_min (fun z hz => ⟨h.minimal z hz, h.hull z hz⟩) ?_
    rw [convex_iff_forall_pos]
    rintro c ⟨hc, ic⟩ d ⟨hd, id⟩ r s hr hs e
    simp only [Set.mem_ofPred, map_add, map_smul]
    refine ⟨convex_Ici y hc hd hr.le hs.le e, fun he => convex_Icc _ _ (ic ?_) (id ?_)
      hr.le hs.le e⟩
    · refine le_antisymm (le_of_not_gt fun hh => ?_) hc
      have := add_lt_add_of_lt_of_le (smul_lt_smul_of_pos_left hh hr)
        (smul_le_smul_of_nonneg_left hd hs.le)
      rw [he, ← add_smul, e, one_smul] at this
      exact lt_irrefl _ this
    · refine le_antisymm (le_of_not_gt fun hh => ?_) hd
      have := add_lt_add_of_le_of_lt (smul_le_smul_of_nonneg_left hc hr.le)
        (smul_lt_smul_of_pos_left hh hs)
      rw [he, ← add_smul, e, one_smul] at this
      exact lt_irrefl _ this
  exact ⟨subset_convexHull _ _ h.left, subset_convexHull _ _ h.right, h.lt, h.level,
    fun _ hz => (hb hz).1, fun _ hz => (hb hz).2⟩

lemma get_slope {L R : Finset Plane} (hl : L.Nonempty) (hr : R.Nonempty)
    (hlr : ∀ a ∈ L, ∀ b ∈ R, X g a < X g b) :
    ∃ m y : ℝ, (∃ a ∈ L, Y g m a = y) ∧ (∃ b ∈ R, Y g m b = y) ∧
      ∀ z ∈ L ∪ R, y ≤ Y g m z := by
  -- First slope at which some right point gets under all left points
  let beneath b := L.sup' hl (fun a => slope g a b)
  obtain ⟨b, hb, hb'⟩ := R.exists_min_image beneath hr
  let m := beneath b
  have under (a) (ha : a ∈ L) : Y g m b ≤ Y g m a :=
    (Y_le_right (hlr a ha b hb)).mpr (L.le_sup' (fun a => slope g a b) ha)
  have hover z (hz : z ∈ R) : ∃ a ∈ L, Y g m a ≤ Y g m z := by
    have : m ≤ L.sup' hl (fun a => slope g a z) := hb' z hz
    obtain ⟨a, ha, h⟩ := (Finset.le_sup'_iff _).mp this
    exact ⟨a, ha, (Y_le_left (hlr a ha z hz)).mpr h⟩
  obtain ⟨a, ha, h⟩ := hover b hb
  refine ⟨m, Y g m b, ⟨a, ha, le_antisymm h (under a ha)⟩, ⟨b, hb, rfl⟩, ?_⟩
  rintro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact under z h
  · obtain ⟨w, hw, e⟩ := hover z h
    exact (under w hw).trans e

open Cap
variable {s : Finset Plane}
abbrev H (s : Finset Plane) := convexHull ℝ (s : Set Plane)

lemma xmax (hs : s.Nonempty) (g : Plane) : ∃ a ∈ s, X g a = support s g := by
  simpa [support, hs, X_eq, eq_comm] using Finset.exists_mem_eq_sup' hs (fun a => ⟪a, g⟫)

lemma supports_nonneg (s : Finset Plane) (g : Plane) : -support s (-g) ≤ support s g := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [support]
  have := le_support hx (-g)
  rw [inner_neg_right] at this
  exact (neg_le.mp this).trans (le_support hx g)

lemma H_le {z : Plane} (hz : z ∈ H s) (g : Plane) : X g z ≤ support s g := by
  apply show H s ⊆ X g ⁻¹' Set.Iic (support s g) from ?_
  · exact hz
  · refine convexHull_min (fun x hx => ?_) ((convex_Iic _).linear_preimage _)
    simpa [X_eq] using le_support hx g

lemma H_ge {z : Plane} (hz : z ∈ H s) (g : Plane) : -support s (-g) ≤ X g z := by
  rw [neg_le]
  simpa [X_eq] using H_le hz (-g)

lemma exists_side (hu : u ∈ Set.Ico (-support s (-g)) (support s g)) :
    ∃ a ∈ s, ∃ b ∈ s, Side (H s) a b ∧ u ∈ Set.Ico (X g a) (X g b) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [support] at hu
  let L := s.filter fun a => X g a ≤ u
  let R := s.filter fun a => u < X g a
  have hl : L.Nonempty := by
    obtain ⟨x, hx, e⟩ := xmax hs (-g)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa [← e, X_eq] using hu.1⟩⟩
  have hr : R.Nonempty := by
    obtain ⟨x, hx, e⟩ := xmax hs g
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, e.symm ▸ hu.2⟩⟩
  obtain ⟨m, y, ⟨c, hc, ec⟩, ⟨d, hd, ed⟩, h⟩ := get_slope (g := g) hl hr
    (fun _ hc _ hd => lt_of_le_of_lt (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2)
  let F := s.filter fun a => Y g m a = y
  have hc' : c ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ec⟩
  have hd' : d ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, ed⟩
  obtain ⟨a, ha, ha'⟩ := F.exists_min_image (X g) ⟨_, hc'⟩
  obtain ⟨b, hb, hb'⟩ := F.exists_max_image (X g) ⟨_, hc'⟩
  obtain ⟨ha, ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, eb⟩ := Finset.mem_filter.mp hb
  have la := (ha' _ hc').trans (Finset.mem_filter.mp hc).2
  have lb : u < X g b := lt_of_lt_of_le (Finset.mem_filter.mp hd).2 (hb' _ hd')
  have low : Low g m (s : Set Plane) a b := by
    refine ⟨ha, hb, la.trans_lt lb, eb.trans ea.symm, ?_, ?_⟩
    · intro z hz
      refine ea.le.trans (h z ?_)
      simpa [L, R, (show z ∈ s from hz)] using le_or_gt (X g z) u
    · intro z hz e
      have hz' : z ∈ F := Finset.mem_filter.mpr ⟨hz, e.trans ea⟩
      exact ⟨ha' z hz', hb' z hz'⟩
  have hg : g ≠ 0 := by
    intro eg
    simpa [X_eq, eg] using low.lt
  exact ⟨a, ha, b, hb, (side_iff hg low.lt low.level).mpr low.convexHull_mem, la, lb⟩

abbrev sides (s : Finset Plane) := {e : Plane × Plane | Side (H s) e.1 e.2}

lemma finite (s : Finset Plane) : (sides s).Finite := by
  refine (s.finite_toSet.prod s.finite_toSet).subset ?_
  rintro ⟨a, b⟩ (h : Side (H s) a b)
  let g := b - a
  have hg : g ≠ 0 := sub_ne_zero.mpr h.1.symm
  have hx : X g a < X g b := by
    rw [← sub_pos, ← map_sub, X_eq]
    change 0 < ⟪g, g⟫
    rw [real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨c, hc, d, hd, k, e⟩ :=
    exists_side ⟨H_ge h.2.1 _, hx.trans_le (H_le h.2.2.1 _)⟩
  obtain ⟨rfl, rfl⟩ := unique_side hg h k ⟨le_rfl, hx⟩ e
  exact ⟨hc, hd⟩

open MeasureTheory

lemma sweep (s : Finset Plane) [Fintype (sides s)] (g : Plane) :
    support s g + support s (-g) =
      ∑ e : sides s, max ⟪e.val.2 - e.val.1, g⟫ 0 := by
  have heq : Set.Ico (-support s (-g)) (support s g) =
      ⋃ e : sides s, Set.Ico (X g e.val.1) (X g e.val.2) := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨a, _, b, _, h, hx⟩ := exists_side ht
      exact ⟨⟨⟨a, b⟩, h⟩, hx⟩
    · rintro ⟨⟨e, h⟩, hx⟩
      exact ⟨(H_ge h.2.1 _).trans hx.1, hx.2.trans_le (H_le h.2.2.1 _)⟩
  have hm := congrArg volume.real heq
  rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr (supports_nonneg s g)),
    measureReal_iUnion_fintype _ (fun _ => measurableSet_Ico) (fun _ => by simp)] at hm
  · simpa only [Real.volume_real_Ico, sub_neg_eq_add, X_eq, inner_sub_left] using hm
  · rintro ⟨e, h⟩ ⟨f, k⟩ ne
    apply Set.disjoint_left.mpr
    intro t he hf
    have hg : g ≠ 0 := by
      intro eg
      simp [X_eq, eg] at he
    obtain ⟨l, r⟩ := unique_side hg h k he hf
    exact ne (Subtype.ext (Prod.ext l r))

lemma sweep' (s : Finset Plane) [Fintype (sides s)] (g : Plane) :
    support s g + support s (-g) =
      (∑ e : sides s, |⟪e.val.2 - e.val.1, g⟫|) / 2 := by
  have e := congrArg₂ (· + ·) (sweep s g) (sweep s (-g))
  have add (x : ℝ) : max x 0 + max (-x) 0 = |x| := by grind [abs_eq_max_neg]
  simp only [neg_neg, ← Finset.sum_add_distrib, inner_neg_right, add] at e
  linarith

open ProbabilityTheory Filter

lemma formula (s : Finset Plane) : Δ s = width s := by
  -- Pairing and Gaussian normalization, as in Flat.Geometry width_triangle
  let := (finite s).fintype
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have hi' := integral_congr_ae (μ := μ) (.of_forall (sweep' s))
  rw [integral_add (integrable s) hn, hm, integral_div,
    integral_finsetSum _ (fun _ _ => (integ _).abs)] at hi'
  have hi'' := congrArg (√(2 * Real.pi) * ·) hi'
  simp only [← mul_div_assoc, Finset.mul_sum, abs_projection] at hi''
  rw [← Finset.mul_sum] at hi''
  rw [width_eq]
  change (∑ᶠ e : sides s, dist e.val.1 e.val.2) / _ = _
  simp only [finsum_eq_sum_of_fintype, dist_eq_norm_sub']
  linarith

end Sweep

open Cap
open MeasureTheory
open scoped Pointwise

section Width

variable {S T : Finset Plane}

lemma width_empty : width ∅ = 0 := by simp [width]

lemma width_singleton (p : Plane) : width {p} = 0 := by
  simpa using Cap.width_pair p p

lemma width_mono (hn : S.Nonempty) (h : S ⊆ T) : width S ≤ width T := by
  rw [width_eq, width_eq]
  apply mul_le_mul_of_nonneg_left (integral_mono (integrable S) (integrable T) _) (by positivity)
  intro g
  rw [support, dite_eq_left hn]
  exact Finset.sup'_le _ _ fun x hx => le_support (h hx) _

lemma width_nonneg (S : Finset Plane) : 0 ≤ width S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact width_empty.ge
  · simpa [width_singleton] using
      width_mono (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.mpr hx)

lemma width_add (hS : S.Nonempty) (hT : T.Nonempty) :
    width (S + T) = width S + width T := by
  rw [width_eq, width_eq, width_eq, ← mul_add, ← integral_add (integrable S) (integrable T)]
  congr 1
  refine integral_congr_ae (.of_forall fun g => le_antisymm ?_ ?_)
  · rw [support, dite_eq_left (hS.add hT)]
    refine Finset.sup'_le _ _ fun z hz => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_left]
    exact add_le_add (le_support hx g) (le_support hy g)
  · obtain ⟨x, hx, e⟩ := Sweep.xmax hS g
    obtain ⟨y, hy, f⟩ := Sweep.xmax hT g
    dsimp only
    rw [← e, ← f, ← map_add, Sweep.X_eq]
    exact le_support (Finset.add_mem_add hx hy) _

lemma width_translate (S : Finset Plane) (p : Plane) :
    width ({p} + S) = width S := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  rw [width_add (Finset.singleton_nonempty p) h, width_singleton, zero_add]

end Width

namespace Test

variable (t : Test)

def a := plus - u t.η
def b := minus - u t.η
def c := t.b - t.a
def d := t.a + t.a + t.b
def e := t.a + t.b + t.b

lemma norm_c : ‖t.c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [EuclideanSpace.norm_sq_eq, c, a, b, plus, minus, u, Fin.sum_univ_two]

lemma norm_a : ‖t.a‖ = √(1/4 + t.η^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  norm_num [EuclideanSpace.norm_sq_eq, a, plus, u, Fin.sum_univ_two]

lemma norm_b : ‖t.b‖ = √(1/4 + t.η^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  norm_num [EuclideanSpace.norm_sq_eq, b, minus, u, Fin.sum_univ_two]

lemma v_eq : v t.η = u t.η - t.d := by
  ext i
  fin_cases i <;> simp [v, u, d, a, b, plus, minus] <;> ring

lemma w_eq : w t.η = u t.η - t.e := by
  ext i
  fin_cases i <;> simp [w, u, e, a, b, plus, minus] <;> ring

def queryCost : ℝ :=
  width {u t.η, plus, minus} + width (triangle t.η)

lemma first_width :
    width {u t.η, plus, minus} = (‖t.a‖ + 1 + ‖t.b‖) / 2 := by
  rw [width_triangle, perim3]
  have hc : minus - plus = t.c := by simp [c, a, b]
  rw [dist_eq_norm_sub', dist_eq_norm_sub', dist_eq_norm, hc, norm_c]
  rfl

lemma second_width :
    width (triangle t.η) = (‖t.d‖ + 1 + ‖t.e‖) / 2 := by
  have hc : t.e - t.d = t.c := by unfold e d c; abel
  simp only [triangle, width_triangle, perim3, t.v_eq, t.w_eq]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm_sub']
  simp [hc, norm_c]

lemma value_eq : t.value = bits t.Pass + t.queryCost * bits t.Sym := by
  rw [value, Sweep.formula, queryCost, t.first_width, t.norm_a, t.norm_b, bits_prod]
  ring

lemma value_nonneg : 0 ≤ t.value := by
  rw [value_eq, queryCost]
  exact add_nonneg (bits_nonneg _) (mul_nonneg
    (add_nonneg (width_nonneg _) (width_nonneg _)) (bits_nonneg _))

/-- Auxiliary label clone shape S. -/
def shape : Finset Plane :=
  {3 • (t.a + t.b)} +
    ({0, -t.a, -t.b} + {0, -t.d, -t.e} + {0, t.a} + {0, t.b})

lemma shape_nonempty : t.shape.Nonempty := by simp [shape]

lemma shape_width : width t.shape = t.queryCost + (‖t.a‖ + ‖t.b‖) := by
  have hab : t.b - t.a = t.c := rfl
  have hed : t.e - t.d = t.c := by unfold e d c; abel
  rw [shape, width_translate, width_add, width_add, width_add, width_pair, width_pair,
    width_triangle, width_triangle, queryCost, t.first_width, t.second_width]
  · simp only [perim3, dist_eq_norm, neg_sub_neg]
    simp [hab, hed, norm_c, add_assoc]
  all_goals simp

/-- Axes: 0 and five more. -/
abbrev Axis := Fin 6

def step : Axis → Plane :=
  ![t.c, t.c, t.a + t.a, t.b + t.b, t.d, t.e]

lemma sum_step_norm : (∑ i, ‖t.step i‖) = width t.shape + t.queryCost := by
  rw [t.shape_width, queryCost, t.first_width, t.second_width]
  simp [step, Fin.sum_univ_succ, ← two_smul ℝ, norm_smul, norm_c]
  ring

namespace Stencil

-- Finite check in coordinates
abbrev Vec := ℤ × ℤ
def A : Vec := (1, 0)
def B : Vec := (0, 1)
def C := B - A
def D := A + A + B
def E := A + B + B

def pool : List Vec := do
  let x ← [0, -A, -B]
  let y ← [0, -D, -E]
  let z ← [0, A]
  let w ← [0, B]
  return 3 • (A + B) + (x + y + z + w)

def bit (b : Bool) (x : Vec) := if b then x else 0

lemma coverPool : ∀ i j k l m : Bool,
    let p := A + (bit i C + bit j (A+A) + bit k (B+B) + bit l D + bit m E)
    (A + p ∈ pool ∧ B + p ∈ pool) ∨ p ∈ pool ∨ p - D ∈ pool ∨ p - E ∈ pool := by
  intro i j k l m
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;>
    simp [bit, pool, A, B, C, D, E]

def send : Vec →+ Plane where
  toFun v := v.1 • t.a + v.2 • t.b
  map_zero' := by simp
  map_add' v w := by simp [add_smul]; abel

lemma A_eq : send t A = t.a := by simp [A, send]
lemma B_eq : send t B = t.b := by simp [B, send]
lemma C_eq : send t C = t.c := by simp [C, c, A_eq, B_eq]
lemma D_eq : send t D = t.d := by simp [D, d, A_eq, B_eq]
lemma E_eq : send t E = t.e := by simp [E, e, A_eq, B_eq]
lemma bit_eq (b : Bool) (v : Vec) : send t (bit b v) = if b then send t v else 0 := by
  cases b <;> simp [bit]

lemma mem_shape {p : Vec} (h : p ∈ pool) : send t p ∈ t.shape := by
  simp only [pool, List.bind_eq_flatMap, List.mem_flatMap,
    show ∀ x : Vec, (pure x : List Vec) = [x] from fun _ => rfl,
    List.mem_singleton] at h
  obtain ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩ := h
  rw [map_add, map_nsmul, map_add, A_eq, B_eq, map_add, map_add, map_add]
  apply Finset.add_mem_add (Finset.mem_singleton_self _)
  refine Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add ?_ ?_) ?_) ?_
  · simp at hx; rcases hx with rfl | rfl | rfl <;> simp [A_eq, B_eq]
  · simp at hy; rcases hy with rfl | rfl | rfl <;> simp [D_eq, E_eq]
  · simp at hz; rcases hz with rfl | rfl <;> simp [A_eq]
  · simp at hw; rcases hw with rfl | rfl <;> simp [B_eq]

end Stencil

open Stencil in
/-- Geometric fact for the stencil protocol. Corner shift sum omitting
axis 0. Label can be read at both output sites, or at one of the three
input sites. -/
lemma stencil (J : Finset Axis) (hJ : 0 ∉ J) :
    let p := t.a + ∑ i ∈ J, t.step i
    (t.a + p ∈ t.shape ∧ t.b + p ∈ t.shape) ∨
      p ∈ t.shape ∨ p - t.d ∈ t.shape ∨ p - t.e ∈ t.shape := by
  let h (i : Axis) := decide (i ∈ J)
  let z := A + (bit (h 1) C + bit (h 2) (A+A) + bit (h 3) (B+B) + bit (h 4) D + bit (h 5) E)
  have ez : t.a + ∑ i ∈ J, t.step i = send t z := by
    rw [show (∑ i ∈ J, t.step i) = ∑ i, if i ∈ J then t.step i else 0 by simp]
    rw [Fin.sum_univ_succ]
    simp [z, h, bit_eq, A_eq, B_eq, C_eq, D_eq, E_eq, step, Fin.sum_univ_succ, hJ, add_assoc]
  dsimp only
  rw [ez, ← A_eq, ← B_eq, ← D_eq, ← E_eq, ← map_add, ← map_add, ← map_sub, ← map_sub]
  rcases coverPool (h 1) (h 2) (h 3) (h 4) (h 5) with hh | hh | hh | hh
  · exact .inl ⟨mem_shape _ hh.1, mem_shape _ hh.2⟩
  · exact .inr (.inl (mem_shape _ hh))
  · exact .inr (.inr (.inl (mem_shape _ hh)))
  · exact .inr (.inr (.inr (mem_shape _ hh)))

/-- A fixed finite site set containing test layout support,
with a coarse width bound. -/
def cloud : Finset Plane :=
  {u t.η, plus, minus} + {0, -t.d, -t.e}

lemma cloud_width : width t.cloud ≤ 20 := by
  have ha : ‖t.a‖ ≤ 2 := by
    rw [t.norm_a]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [t.pos, t.small]
  have hb : ‖t.b‖ ≤ 2 := by rwa [t.norm_b, ← t.norm_a]
  have hd : ‖t.d‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [norm_add_le t.a t.a])
  have he : ‖t.e‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [norm_add_le t.a t.b])
  have hc : t.e - t.d = t.c := by unfold e d c; abel
  rw [cloud, width_add (by simp) (by simp), t.first_width, width_triangle]
  simp only [perim3, dist_eq_norm, neg_sub_neg, hc]
  simp [norm_c]
  linarith

lemma supp_cloud : t.sites.supp ⊆ t.cloud := by
  let L : Finset Plane := {u t.η, plus, minus}
  have incl {s : Plane} (hs : s ∈ L) : s ∈ t.cloud :=
    Finset.mem_add.mpr ⟨_, hs, 0, by simp, add_zero _⟩
  rintro s ⟨x, y, h⟩
  change s ∈ t.cloud
  by_contra hs
  apply h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> intro e <;> exfalso <;> subst s <;> apply hs
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · rw [t.v_eq, sub_eq_add_neg]
    exact Finset.add_mem_add (by simp) (by simp)
  · rw [t.w_eq, sub_eq_add_neg]
    exact Finset.add_mem_add (by simp) (by simp)

end Test

end ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.TensorCost

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Dilation -/
/-!
# Sizes and dilation
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- Scale and normalization. -/
class ScalingLaws : Prop where
  nonneg {K S : Type} [Field K] (p : Rates K S) (x) : 0 ≤ p x
  zero {K S : Type} [Field K] (p : Rates K S) : p 0 = 0
  mul {K S : Type} [Field K] (p : Rates K S) (x y : Obj K S)
    (_ : x ≠ 0) (_ : y ≠ 0) : p (x*y) = p x + p y
  res {K S : Type} [Field K] (p : Rates K S) (x y : Obj K S)
    (_ : x.Res y) : p y ≤ p x
  pure {K S X : Type} [Field K] (p : Rates K S) [Finite X]
    (L : Layout S X) (t : X → K) (_ : L.Pure t) :
    p (Raw.of L t).obj = 0

  scale {K S : Type} [Field K] [Finite S] [Nonempty S]
    (φ : Point K S) (a : ℝ) (_ : 0 ≤ a) :
    ∃ p : Rates K S, (∀ x, p x = a * Real.logb 2 (φ x)) ∧ p.width id = a ∧
      (φ.Modular → IsModRates p)
  normalize {K S I : Type} [Field K] [Finite I] [Nonempty I]
    (p : Rates K S) (f : I → S) :
    (p.width f = 0 ∧ ∀ x, p (Obj.map f x) = 0) ∨
    (0 < p.width f ∧ ∃ φ : Point K I,
      (∀ x, p (Obj.map f x) = p.width f * Real.logb 2 (φ x)) ∧
      (IsModRates p → φ.Modular))

open Filter Topology

structure Grow {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E) : Prop where
  translate (v : E) (x : Obj K E) : p (Obj.map (· + v) x) = p x
  mono (x : Obj K E) :
    MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)
  limit :
    ∃ q : Rates K E,
      q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, p x ≤ q x) ∧
      (∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))) ∧
      (∀ x (r : ℝ), 0 < r → p (Obj.map (r • ·) x) / r ≤ q x) ∧
      (∀ {I : Type} (x y : Obj K I),
        (∀ f : I → E, p (Obj.map f x) ≤ p (Obj.map f y)) →
        ∀ f : I → E, q (Obj.map f x) ≤ q (Obj.map f y)) ∧
      (IsModRates p → IsModRates q)

def FlatDilation : Prop :=
  ∀ {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E), p.d = dist → Grow p

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.LowerDilation -/
/-!
# Lower dilation

Analogue at zero; for the prose before 'Operations on a list of columns'.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical
open Filter Topology

def LowerDilation : Prop :=
  ∀ {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E), p.d = dist →
    ∃ q : Rates K E,
      q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, q x ≤ p x) ∧
      (∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) (𝓝[>] 0) (𝓝 (q x))) ∧
      (IsModRates p → IsModRates q)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Crossing -/
/-!
# Metric crossing for tensor prices over an arbitrary field
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Crossing

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open Filter Topology

variable (K : Type) [Field K]

abbrev W (X : Type) := wire X K
abbrev wl {S : Type} := @Layout.wire S
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

structure Cut (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K

variable {K}
def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def Works [Fintype R] [Fintype R'] (f : Cut K X Y R) (g : Cut K X Y R') :=
  tmul (W K X) (W K Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

variable (K)
open ErhDzBsd.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut K X Y R) (g : Cut K X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

theorem shifted (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2) :
    ∃ x y r r' : ℕ → ℝ,
      Tendsto x atTop (𝓝 t) ∧ Tendsto y atTop (𝓝 u) ∧
      Tendsto r atTop (𝓝 (Real.sqrt (t^2 + u^2 + δ))) ∧
      Tendsto r' atTop (𝓝 (Real.sqrt (t^2 + u^2 - δ))) ∧
      ∀ᶠ n in atTop, CutSizes K (x n) (y n) (r n) (r' n) n := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨⟨i,j⟩,a,b⟩
    by_cases he : a = b <;> by_cases he' : i = j <;>
    · have hcast := congrArg (Int.cast : ℤ → K) (hF i j a b).symm
      unfold ErhDzBsd.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.entry at hcast
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_ite,
        Int.cast_one, Int.cast_zero, he, he', and_self, ite_true, ite_false,
        and_false, false_and] at hcast
      simpa [W, wire, Cut.eval, rev, he, he'] using hcast

theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he

/-! ## A charge calculus (compare TP) -/

variable {K} {S : Type} (P : Price K S)

def Charge [Finite X] (L : Layout S X) (T : X → K) (p : ℝ) : Prop :=
  P (Raw.of L T).obj ≤ p

section Calculus

variable [Finite X]
variable {L : Layout S X} {T : X → K} {M : Layout S Y} {U : Y → K} {p q : ℝ}

variable {P}

theorem Charge.res [Finite Y] (h : Charge P L T p) (hr : L.Res T M U) : Charge P M U p := by
  exact (P.res (Obj.res_obj.mpr hr)).trans h

theorem Charge.pull [Finite Y] (h : Charge P L T p) {f : Y → X} (hf : M.Local L f) :
    Charge P M (fun y => T (f y)) p :=
  h.res (Layout.res_pull _ hf)

theorem Charge.contract [Fintype Y] {V : X × Y → K} (h : Charge P (L.prod M) V p) :
    Charge P L (fun x => ∑ y, V (x,y)) p :=
  h.res (Layout.res_contract ..)

theorem Charge.mul {T' : X → K} (h : Charge P L T p) (k : Charge P L T' q) :
    Charge P L (fun x => T x * T' x) (p+q) := by
  apply Charge.pull (T := tmul T T') _ (L.local_id.prod L.local_id)
  exact (P.mul_le (Raw.of L T).obj (Raw.of L T').obj).trans (add_le_add h k)

theorem Charge.add [Finite S] {T' : X → K} (h : Charge P L T p) (k : Charge P L T' q) :
    Charge P L (T+T') (max p q + P.width id) := by
  -- Cf. proof of TensorPrice.Price.logPrice
  obtain ⟨j,b⟩ := P.summation L (fun b : Bool => if b then T else T') id (by simp)
  simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
  apply b.trans
  split
  · exact add_le_add_left (le_trans h (le_max_left ..)) _
  · exact add_le_add_left (le_trans k (le_max_right ..)) _

variable (P)

theorem wire_charge (a b : S) (X : Type) [Finite X] [Nonempty X] :
    Charge P (wl a b X) (W K X) (P.d a b * bits X) :=
  (P.edge ..).le

theorem at_charge {a : S} (h : L.At a T) : Charge P L T 0 := by
  exact (P.pure_cost _ h.pure).le

variable {P}

/-- Send an argument. -/
theorem Charge.send [Fintype Y] [Nonempty Y] {a b : S} {T : X × Y → K}
    (h : Charge P (L.prod (.atom b Y)) T p) {f : X → Y} (hf : L.At a f) :
    Charge P L (fun x => T (x,f x)) (p + P.d a b * bits Y) := by
  have hk : (L.prod (.atom b Y)).Local (wl a b Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  classical
  simpa [W, Tensor.wire] using (h.mul ((wire_charge P _ _ _).pull hk)).contract

end Calculus

section Cut

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem centered {I : Type} [Finite I] {L : Layout S I} (f : X → Y → R → K)
    {i : I → X} {j : I → Y} {r : I → R} {x y p : S}
    (hi : L.At x i) (hj : L.At y j) (hr : L.At p r) :
    Charge P L (fun a => f (i a) (j a) (r a)) (P.d x p * bits X + P.d y p * bits Y) := by
  have h : ((L.prod (.atom p Y)).prod (.atom p X)).At p
      (fun a => f a.2 a.1.2 (r a.1.1)) :=
    fun _ _ he => by dsimp only; rw [he.2 rfl, he.1.2 rfl, hr _ _ he.1.1]
  simpa only [zero_add] using
    ((at_charge P h).send (hi.pull (L.local_fst _))).send hj

def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'

theorem cut [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    Charge P ((wl x y X).prod (wl z w Y)) f.eval
      (cost P x y z w p p' (bits X) (bits Y) (bits R)) := by
  let L := ((wl x y X).prod (wl z w Y)).prod (.atom p R)
  have hr : L.At p Prod.snd := fun _ _ h => h.2 rfl
  have hl := centered P f.left (i := fun a : Quad X Y × R => a.1.1.1)
    (j := fun a => a.1.2.1) (x := x) (y := z) (L := L)
    (fun _ _ h => h.1.1.1 rfl) (fun _ _ h => h.1.2.1 rfl) hr
  have hh := centered P f.right (L := L.prod (.atom p' R))
    (i := fun a => a.1.1.1.2) (j := fun a => a.1.1.2.2) (r := Prod.snd)
    (x := y) (y := w) (p := p')
    (fun _ _ h => h.1.1.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl) (fun _ _ h => h.2 rfl)
  convert (hl.mul (hh.send hr)).contract using 1
  · rfl
  · unfold cost; ring

theorem cut_rev [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    Charge P ((wl x y X).prod (wl z w Y)) (f.eval ∘ rev)
      (cost P x y w z p p' (bits X) (bits Y) (bits R)) :=
  (cut P f x y w z _ _).pull (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)

end Cut

theorem crossing [Finite S] (x y z w : S) (t u δ : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hl : -(t^2+u^2) < δ) (hr : δ < t^2+u^2)
    (p p' m m' : S) :
    t * P.d x y + u * P.d z w ≤
      max (cost P x y z w p p' t u (Real.sqrt (t^2+u^2+δ)))
          (cost P x y w z m m' t u (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨t',u',r,s,ht',hu',hr',hs,h⟩ := shifted K t u δ ht hu hl hr
  have cp (z w p p' : S) {v : ℝ} {v' : ℕ → ℝ} (hv : Tendsto v' atTop (𝓝 v)) :
      Tendsto (fun n => cost P x y z w p p' (t' n) (u' n) (v' n)) atTop
        (𝓝 (cost P x y z w p p' t u v)) :=
    ((ht'.mul_const _).add (hu'.mul_const _)).add (hv.mul_const _)
  rw [← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _))
    (((cp z w p p' hr').max (cp w z m m' hs)).add
      (tendsto_const_nhds.div_atTop (a := P.width id) tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
    hr'.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hl])),
    hs.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hr])), h]
    with n hn ha hb hc hd he
  obtain ⟨X,Y,R,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
  have := nonempty_of_bits_eq hn ha hX
  have := nonempty_of_bits_eq hn hb hY
  have := nonempty_of_bits_eq hn hc hR
  have := nonempty_of_bits_eq hn hd hR'
  have hq := (cut P f x y z w p p').add (cut_rev P g x y z w m m')
  rw [← hw] at hq
  change P ((Raw.edge K x y X).obj * (Raw.edge K z w Y).obj) ≤ _ at hq
  rw [P.mul (Raw.edge_ne K x y X) (Raw.edge_ne K z w Y), P.edge, P.edge, hX,hY,hR,hR'] at hq
  have hnp : 0 < (n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hnp
  rw [add_mul (max _ _), div_mul_cancel₀ _ hnp.ne', max_mul_of_nonneg _ _ hnp.le]
  convert hq using 1
  · ring
  · unfold cost; ring_nf

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Crossing

/-! ### OAI.NumberTheory.Transcendence.TensorRate.NoFork -/
/-!
# No fork from crossing

A discrete random walk argument.

Work with prices on finite sets. We have both

* stretch: ability to insert intermediate points
  (and even with joint convexity), and
* the metric crossing inequality.

Then intermediate points are necessarily unique (up to d=0).
Thus stretch yields joint convexity even for
existing intermediate points, giving geodesic geometry.

For uniqueness:

* Consider z,w on xy, not necessarily at the same fraction;
  paths xy can be different through z and w.
* If we can advance z by h to z' and w by h to w' toward y, claim

          2 d(z,w) ≤ d(z',w) + d(z,w').

  Indeed apply crossing between xy and zw, rates t and 1;
  shift bonds by δ=2tc (subleading to t²).
  Route with centers z,z' or w,w' depending on branch.
  Taking t large gives

          d(z,w) ≤ max {d(z',w)+hc, d(z,w')−hc}.

  But c was arbitrary.
* Thus also

          2 d(z,w)^2 ≤ d(z',w)^2 + d(z,w')^2.

* If z,w have i,j steps left respectively (distances ih,jh
  to y), this gives

          d(z,w)^2 ≤ h²((i−j)^2 + i+j)

  by induction (RHS harmonic in interior). At i=j can let h
  go to zero, so d=0 as required.

Port/adaptation notice: includes modifications of
ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.Geodesic and TensorPrice.Labels.
Also compare unbalanced shifts in WireGeometry.Crossing.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Crossing

open Tensor WireGeometry
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
variable {K S T : Type} [Field K]

lemma between (p : Price K S) {x y z : S} {t : ℝ}
    (h : p.d x z ≤ t * p.d x y) (h' : p.d z y ≤ (1-t) * p.d x y) :
    Between p.d x y z t := by
  constructor <;> linarith only [PlacementMetric.triangle p x z y,h,h']

section

variable [Finite S]

omit [Finite S] in
lemma span [Finite T] (p : Price K S)
    (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  rw [hf,hg,PlacementMetric.d_self,mul_zero] at a b
  apply between <;> rw [← Price.d_pull q i (f z) (g z),eq]
  · simpa only [zero_add] using a
  · simpa only [add_zero] using b

lemma shift (p : Price K S) {x y z z' w w' : S} {h : ℝ} (hh : 0 < h)
    (hz : p.d x z + h + p.d z' y = p.d x y)
    (hw : p.d x w + h + p.d w' y = p.d x y)
    (ez : p.d z z' = h) (ew : p.d w w' = h) :
    2 * p.d z w ≤ p.d z' w + p.d z w' := by
  let c := (p.d z w' - p.d z' w)/2 / h
  have hc : c * h = (p.d z w' - p.d z' w)/2 := div_mul_cancel₀ _ hh.ne'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η := ε/2 / h
  have hη : 0 < η := by unfold η; positivity
  have eη : η * h = ε/2 := div_mul_cancel₀ _ hh.ne'
  obtain ⟨t,ht⟩ := exists_gt (max (2*|c|) (1/(2*η)))
  rw [max_lt_iff, div_lt_iff₀ (by positivity : 0 < 2*η)] at ht
  have t0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
  have ac : 2*c < t := by linarith only [ht.1, le_abs_self c]
  have bc : -(2*c) < t := by linarith only [ht.1, neg_le_abs c]
  have a : Real.sqrt (t^2+1^2+2*t*c) ≤ t+c+η := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith only [bc,t0,hη], by linarith only [ht.2, sq_nonneg (c+η)]⟩
  have b : Real.sqrt (t^2+1^2-2*t*c) ≤ t-c+η := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith only [ac,t0,hη], by linarith only [ht.2, sq_nonneg (-c+η)]⟩
  have le := crossing p x y z w t 1 (2*t*c) t0 zero_lt_one
    (by linarith only [mul_lt_mul_of_pos_left bc t0])
    (by linarith only [mul_lt_mul_of_pos_left ac t0]) z z' w w'
  unfold cost at le
  rw [ez,ew,PlacementMetric.d_self,PlacementMetric.d_self,p.d_symm y z',p.d_symm y w',p.d_symm w z'] at le
  rcases le_max_iff.mp le with l|l
  · rw [← hz] at l
    linarith only [l,hc,eη,mul_le_mul_of_nonneg_right a hh.le]
  · rw [← hw] at l
    linarith only [l,hc,eη,mul_le_mul_of_nonneg_right b hh.le]

def Arm (p : Price K S) (x y z : S) (a : ℝ) : Prop :=
  p.d x z + a = p.d x y ∧ p.d z y = a

omit [Finite S] in
lemma arm_pull (q : Price K T) (f : S → T) (x y z : S) (a : ℝ) :
    Arm (q.pull f) x y z a ↔ Arm q (f x) (f y) (f z) a := by
  simp only [Arm,Price.d_pull]

lemma advance (p : Price K S) {x y z : S} {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (hz : Arm p x y z (a+h)) :
    ∃ q : Price K (Option S), q.pull some = p ∧
      q.d (some z) none = h ∧ Arm q (some x) (some y) none a := by
  have hp : 0 < a+h := by positivity
  obtain ⟨q,rfl,_,b⟩ := span p some (·.getD z) (·.getD y)
    (fun _ => rfl) (fun _ => rfl) (t := h/(a+h))
    ⟨by positivity,(div_le_one hp).mpr (by linarith only [ha])⟩
  rw [arm_pull] at hz
  have k : Between q.d (some z) (some y) none (h/(a+h)) := b none
  rw [Between,hz.2,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne', add_sub_cancel_right] at k
  refine ⟨q,rfl,k.1,?_,k.2⟩
  linarith only [hz.1,k.1,k.2,PlacementMetric.triangle q (some x) none (some y),
    PlacementMetric.triangle q (some x) (some z) none]

lemma walk {h : ℝ} (hh : 0 < h) (n i j : ℕ) (hn : i+j ≤ n)
    (p : Price K S) {x y z w : S}
    (hz : Arm p x y z (i*h)) (hw : Arm p x y w (j*h)) :
    p.d z w ^ 2 ≤ ((i:ℝ)*h - j*h)^2 + ((i:ℝ)+j) * h^2 := by
  induction n using Nat.strong_induction_on generalizing i j S x y z w with
  | ind n ih =>
    cases i
    · simp only [Nat.cast_zero,zero_mul,zero_sub,neg_sq,zero_add] at hz ⊢
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply pow_le_pow_left₀ (p.d_nonneg ..)
      apply (PlacementMetric.triangle p z y w).trans
      rw [hz.2,p.d_symm,hw.2,zero_add]
    cases j
    · simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero] at hw ⊢
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply pow_le_pow_left₀ (p.d_nonneg ..)
      apply (PlacementMetric.triangle p z y w).trans
      rw [hz.2,p.d_symm,hw.2,add_zero]
    rename_i i j
    have hz₀ := hz
    rw [Nat.cast_succ,add_mul,one_mul] at hz₀
    obtain ⟨p',rfl,ez,hz'⟩ := advance p (by positivity) hh hz₀
    rw [arm_pull] at hw hz
    have hw₀ := hw
    rw [Nat.cast_succ,add_mul,one_mul] at hw₀
    obtain ⟨q,rfl,ew,hw'⟩ := advance p' (by positivity) hh hw₀
    rw [Price.d_pull] at ez
    rw [arm_pull] at hw hz hz'
    rw [Price.d_pull,Price.d_pull]
    have a := ih (n-1) (by omega) i (j+1) (by omega) q hz' hw
    have b := ih (n-1) (by omega) (i+1) j (by omega) q hz hw'
    have s := shift q (x := some (some x)) (y := some (some y)) hh (ez := ez) (ew := ew)
      (by rw [hz'.2, ← hz.1,Nat.cast_succ]; ring)
      (by rw [hw'.2, ← hw.1,Nat.cast_succ]; ring)
    have avg {x y z : ℝ} (hz : 0 ≤ z) (h : 2*z ≤ x+y) :
        z^2 ≤ (x^2 + y^2)/2 := by
      linarith only [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg (x-y)]
    refine ((avg (q.d_nonneg ..) s).trans (div_le_div_of_nonneg_right
      (add_le_add a b) (by norm_num))).trans_eq ?_
    push_cast
    ring

/-- Uniqueness of intermediate points. -/
lemma noFork (p : Price K S) {x y z w : S} {t : ℝ}
    (hz : Between p.d x y z t) (hw : Between p.d x y w t) :
    p.d z w = 0 := by
  by_contra g
  have pos := lt_of_le_of_ne (p.d_nonneg ..) (Ne.symm g)
  have hp : 0 < p.d z y := by
    have a := PlacementMetric.triangle p z y w
    rw [p.d_symm y w,hw.2,← hz.2] at a
    linarith only [pos,a]
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * p.d z y ^ 2 / p.d z w ^ 2)
  have hn0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
  rw [div_lt_iff₀ (by positivity)] at hn
  let h := p.d z y / n
  have e : n * h = p.d z y := mul_div_cancel₀ _ hn0.ne'
  have a : Arm p x y z (n*h) :=
    ⟨by rw [e,hz.1,hz.2]; ring,e.symm⟩
  have b : Arm p x y w (n*h) :=
    ⟨by rw [e,hw.1,hz.2]; ring, by rw [e,hw.2,hz.2]⟩
  have l := mul_le_mul_of_nonneg_left
    (walk (show 0 < h from div_pos hp hn0) (n+n) n n le_rfl p a b) hn0.le
  rw [← e] at hn
  linarith only [hn,l]

end

open Set

private lemma joint_finite [Finite S] [Finite T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := span p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply PlacementMetric.pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact noFork q bet bet'
  rw [← Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h

theorem joint (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := Cube.Geodesic.finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h

theorem wires (p : Price K S) : WireLaws p.d where
  self := PlacementMetric.d_self p
  comm := p.d_symm
  triangle := PlacementMetric.triangle p
  convex a b z a' b' z' t ht hz hz' := by
    have d (x y : S) : p.d x y = (p.pull (cond · x y)).d true false := by
      rw [Price.d_pull]; rfl
    rw [d z z',d a a',d b b']
    exact joint p _ _ _ ht (fun i => by cases i; exact hz'; exact hz) _
  crossing x y z w t u δ ht hu hl hr a a' m m' := by
    have h := crossing (p.pull ![x,y,z,w,a,a',m,m']) 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
    simp only [cost,Price.d_pull] at h
    exact h

theorem geometry (K : Type) [Field K] : Cube.Geodesic.Geometry K where
  wirelaws := wires
  compact := Price.compact
  stretch := stretch

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Crossing

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Hull -/
-- Reuse substantial hull construction (private 'terms'),
-- not the public version with heavier prerequisites (TensorPrice.Laws).

/-!
# Complete hull and limits

Uses Cube.Geodesic (last step modified to not require Laws)
and CAT.UL. Use pointed limit to get both complete and
extension from any starting price; no iteration needed.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate.Crossing

open Tensor WireGeometry
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice CAT
open Filter Topology
open scoped Classical

variable {K S T I J : Type} [Field K]

lemma tendsto_move {A : I → Type} (p : ∀ i, Price K (A i))
    (x : Obj K S) {l : Filter I} (f g : ∀ i, S → A i) {b : ℝ}
    (h : Tendsto (fun i => (p i).pull (f i) x) l (𝓝 b))
    (hg : ∀ s, Tendsto (fun i => (p i).d (f i s) (g i s)) l (𝓝 0)) :
    Tendsto (fun i => (p i).pull (g i) x) l (𝓝 b) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let t := r.lay.finite_supp.toFinset
  have u : Tendsto (fun i => (∑ s ∈ t, (p i).d (f i s) (g i s)) * bits r.X) l (𝓝 0) := by
    simpa using (tendsto_finsetSum t (fun s _ => hg s)).mul_const (bits r.X)
  refine h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun i => ?_) u)
  rw [Real.dist_eq,abs_sub_le_iff]
  have k := (p i).move r t (by simp [t])
  refine ⟨sub_le_iff_le_add'.mpr (k _ _), sub_le_iff_le_add'.mpr ((k _ (f i)).trans_eq ?_)⟩
  simp only [Price.pull_apply,(p i).d_symm]

lemma tendsto_place (p : Price K T) (x : Obj K S) {l : Filter I}
    (f : I → S → T) (g : S → T)
    (hg : ∀ s, Tendsto (fun i => p.d (f i s) (g s)) l (𝓝 0)) :
    Tendsto (fun i => p.pull (f i) x) l (𝓝 (p.pull g x)) :=
  tendsto_move (fun _ => p) x (fun _ => g) f tendsto_const_nhds
    (fun s => (hg s).congr (fun _ => p.d_symm ..))

/-- Price limit with a chosen representing family. -/
lemma systemLimit (u : Ultrafilter I) {A : I → Type}
    (p : ∀ i, Price K (A i)) (f : ∀ i, S → A i)
    (d : S → S → ℝ)
    (h : ∀ a b, Tendsto (fun i => (p i).d (f i a) (f i b)) u (𝓝 (d a b))) :
    ∃ q : Price K S, q.d = d ∧
      ∀ {J : Type} (x : Obj K J) (g : J → S) (k : ∀ i, J → A i),
        (∀ j, Tendsto (fun i => (p i).d (f i (g j)) (k i j)) u (𝓝 0)) →
        Tendsto (fun i => (p i).pull (k i) x) u (𝓝 (q.pull g x)) := by
  simp_rw [← Price.d_pull] at h
  obtain ⟨q,tq⟩ := Price.ultralimit (fun a b => d a b + 1)
    (fun i => (p i).pull (f i)) u (fun a b => h a b (ge_mem_nhds (lt_add_one _)))
  refine ⟨q,funext fun a => funext fun b => ?_,?_⟩
  · exact tendsto_nhds_unique (((Price.continuous_d a b).tendsto q).comp tq) (h a b)
  · intro J x g k hk
    refine tendsto_move p x (fun i => f i ∘ g) _ ?_ hk
    simp_rw [Price.pull_comp]
    exact ((Price.continuous_eval (Obj.map g x)).tendsto q).comp tq

lemma extendDense [MetricSpace T] (p : Price K S) (e : S → T)
    (he : DenseRange e) (hd : ∀ a b, dist (e a) (e b) = p.d a b) :
    ∃ q : Price K T, q.d = dist ∧ q.pull e = p := by
  have (a : T) : ∃ f : ℕ → S, Tendsto (fun n => e (f n)) (hyperfilter ℕ) (𝓝 a) := by
    obtain ⟨g,hg,t⟩ := mem_closure_iff_seq_limit.mp (he a)
    choose f eq using hg
    rw [← funext eq] at t
    exact ⟨f,t.mono_left Nat.hyperfilter_le_atTop⟩
  choose f h using this
  obtain ⟨q,d,tq⟩ := systemLimit (hyperfilter ℕ) (fun _ => p)
    (fun n a => f a n) dist (fun a b => by simp_rw [← hd]; exact (h a).dist (h b))
  refine ⟨q,d,Price.ext fun x => ?_⟩
  refine tendsto_nhds_unique (tq x e (fun _ => id) (fun j => ?_)) ?_
  · simp_rw [← hd]
    exact tendsto_iff_dist_tendsto_zero.mp (h (e j))
  · simpa only [Price.pull_apply,Obj.map_id] using tendsto_const_nhds

lemma ul (u : Ultrafilter I) {A : I → Type} [∀ i, MetricSpace (A i)]
    (o : ∀ i, A i) (p : ∀ i, Price K (A i))
    (hd : ∀ i, (p i).d = dist) :
    ∃ q : Price K (UL u o), q.d = dist ∧
      ∀ {J : Type} (x : Obj K J) (k : ∀ i, J → A i) (g : J → UL u o),
        (∀ j, UL.Lim (fun i => k i j) (g j)) →
        Tendsto (fun i => (p i).pull (k i) x) u (𝓝 (q.pull g x)) := by
  obtain ⟨q,d,tq⟩ := systemLimit u p (fun i (a : UL u o) => a.rep i) dist
    (fun a b => by simp_rw [hd]; exact a.lim_rep.dist b.lim_rep)
  exact ⟨q,d, fun x k g h => tq x g k
    (fun j => by simp_rw [hd]; simpa using (g j).lim_rep.dist (h j))⟩

local instance instGeomHull (K : Type) [Field K] : Cube.Geodesic.Geometry K := geometry K

private lemma finiteHull [Finite S] [Nonempty S] (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q,he,h⟩ := Cube.Geodesic.terms p
  obtain ⟨X,_,f,r,d,surj,rfl⟩ := PlacementMetric.separate q
  have b : CAT.Space X := Cube.Geodesic.space_of_segments r d (by
    intro x y t
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    refine ⟨f (.join x y t),?_⟩
    have k : Between (r.pull f).d x y (.join x y t) t := h (.join x y t)
    simpa only [Between,Price.d_pull,d] using k)
  exact ⟨X,_,b,r,f ∘ Cube.Geodesic.Term.leaf,d, by rw [Price.pull_comp,he]⟩

private lemma approximate [Nonempty S] (p : Price K S) (s : Finset S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧
      ∀ x : Obj K S, x.supp ⊆ s → p'.pull f x = p x := by
  let i : Option s → S := fun a => a.elim Classical.ofNonempty Subtype.val
  let g : S → Option s := fun a => if h : a ∈ s then some ⟨a,h⟩ else none
  have h : Set.EqOn (i ∘ g) id s := fun _ ha => by simp [i,g,Finset.mem_coe.mp ha]
  obtain ⟨X,_,_,r,f,d,e⟩ := finiteHull (p.pull i)
  refine ⟨X,_,inferInstance,r,f ∘ g,d, fun x hx => ?_⟩
  rw [Price.pull_comp,e,← Price.pull_comp,Price.pull_apply,
    Obj.map_congr (h.mono hx),Obj.map_id]

theorem hull (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.Space X)
      (r : Price K X) (f : S → X), r.d = dist ∧ r.pull f = p := by
  cases isEmpty_or_nonempty S
  · refine ⟨Empty,inferInstance,inferInstance,⟨by simp⟩,0,isEmptyElim,funext fun a => isEmptyElim a,?_⟩
    exact Price.ext fun x => (p.empty_sites x).symm
  let l : Filter (Finset S × ℕ) := atTop ×ˢ atTop
  let u := Ultrafilter.of l
  have hu : (u : Filter _) ≤ l := Ultrafilter.of_le l
  have : UL.Free u := ⟨Prod.snd,tendsto_snd.mono_left hu⟩
  choose X met cat r f d e using fun i : Finset S × ℕ => approximate p i.1
  have ev (x) : Tendsto (fun i => (r i).pull (f i) x) u (𝓝 (p x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_fst.mono_left hu).eventually
      (eventually_ge_atTop x.finite_supp.toFinset)] with i hi
    exact (e i x ((by simp : x.supp ⊆ (↑x.finite_supp.toFinset : Set S)).trans hi)).symm
  have near (a b) : UL.Near u (fun i => f i a) (fun i => f i b) := by
    apply UL.Near.of_tendsto (a := p.d a b)
    simp_rw [← d,← Price.d_pull]
    exact ev _
  let o : S := Classical.ofNonempty
  obtain ⟨q,hq,tq⟩ := ul u (fun i => f i o) r d
  refine ⟨_,inferInstance,inferInstance,inferInstance,q,fun a => (near a o).pt,hq,Price.ext fun x => ?_⟩
  exact tendsto_nhds_unique (tq x f _ (fun a => (near a o).lim_pt)) (ev x)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate.Crossing

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Convexity -/
/-!
# Spatial results

Passage between `Rates` and TensorPrice prices with optional modularity.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor WireGeometry
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open Filter Topology
open scoped Classical

variable {K F S T I : Type} [Field K] [Field F]

def back (σ : K →+* F) (p : Price F S) : Rates K S :=
  ⟨fun x => p (Obj.base σ x), (Full.rates p).base σ⟩

lemma back_obj (σ : K →+* F) (p : Price F S) (x : Obj K S) :
    back σ p x = p (Obj.base σ x) := rfl

lemma back_place (σ : K →+* F) (p : Price F S) (f : T → S) (x : Obj K T) :
    back σ p (Obj.map f x) = back σ (p.pull f) x := by
  rw [back_obj,back_obj,Price.pull_apply,Obj.map_base]

lemma back_d (σ : K →+* F) (p : Price F S) :
    (back σ p).d = p.d := by
  funext a b; rw [Rates.d,back_obj,← Raw.base_obj,Raw.base_edge]; rfl

lemma back_dist (σ : K →+* F) [MetricSpace S] (p : Price F S) (e : p.d = dist)
    (f : T → S) (a b : T) :
    dist (f a) (f b) = (back σ (p.pull f)).d a b := by rw [back_d,Price.d_pull,e]

lemma Rates.back (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : Price E S),
      p = ErhDzBsd.NumberTheory.Transcendence.TensorRate.back σ q := by
  obtain ⟨E,_,σ,_,_,q,h⟩ := p.big
  exact ⟨E,_,σ,q,Subtype.ext (funext fun x => (h x).symm)⟩

/-- Select an extension allowing modularity where needed. -/
lemma service [ModularLaws] (K : Type) [Field K] (m : Prop) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E),
      (∀ {S : Type} (p : Rates K S), (m → IsModRates p) →
        ∃ q : Price E S, p = back σ q) ∧
      (∀ {S : Type} (q : Price E S), m → IsModRates (back σ q)) := by
  by_cases hm : m
  · refine ⟨K,_,RingHom.id _, ?_,?_⟩
    · intro S p h
      have a := (ModularLaws.system _).mpr (h hm)
      refine ⟨⟨_,a⟩,Subtype.ext (funext fun x => ?_)⟩
      exact congrArg (fun y => p y) (base_id x).symm
    · intro S q _
      rw [← ModularLaws.system]
      exact price_id ⟨q,fun _ => rfl⟩
  · obtain ⟨E,_,σ,nf,_⟩ := exists_big K
    refine ⟨E,_,σ,?_,fun _ e => (hm e).elim⟩
    intro S p _
    obtain ⟨q,g⟩ := p.2.lift σ nf
    exact ⟨q,Subtype.ext (funext fun x => (g x).symm)⟩

lemma serve [ModularLaws] (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : Price E S),
      p = back σ q ∧
      (∀ {T : Type} (r : Price E T), IsModRates p → IsModRates (back σ r)) := by
  obtain ⟨E,_,σ,g,h⟩ := service K (IsModRates p)
  obtain ⟨q,e⟩ := g p id
  exact ⟨E,_,σ,q,e,h⟩

theorem PriceHull.of_prerequisites : PriceHull where
  hull := Crossing.hull
  joint p x f g h _ ht a b := Crossing.joint p f g h ht (fun i => Crossing.between p (a i) (b i)) x

theorem JointConvexity.of_prerequisites [PriceHull] : JointConvexity := by
  intro K S T _ p x f g h t ht a b
  obtain ⟨E,_,σ,q,rfl⟩ := p.back
  rw [back_d] at a b
  simp only [back_obj,← Obj.map_base]
  exact PriceHull.joint q _ f g h t ht a b

local instance instGeomCross (K : Type) [Field K] : Cube.Geodesic.Geometry K := Crossing.geometry K

lemma cn (p : Price K S) (a b c z : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hac : p.d a c ≤ t*p.d a b) (hbc : p.d b c ≤ (1-t)*p.d a b) :
    p.d z c ^ 2 ≤ (1-t)*p.d z a^2 + t*p.d z b^2 - t*(1-t)*p.d a b^2 := by
  -- As in Cube.Geodesic.space_of_segments
  let f : Fin 4 → S := ![a,b,c,z]
  have g : (Cube.Geodesic.family K).good (fun i j => p.d (f i) (f j)) :=
    ⟨p.pull f,Cube.Geodesic.dist_pull p f⟩
  rw [p.d_symm z c,p.d_symm z a,p.d_symm z b]
  exact (Cube.Geodesic.family K).cat (x := 0) (y := 1) (o := 2) g ht
    (Crossing.between p hac (by rwa [p.d_symm])) 3

theorem SpatialCAT.of_prerequisites : SpatialCAT where
  cn p a b c z _ ht h k := by
    obtain ⟨_,_,_,q,rfl⟩ := p.back
    rw [back_d] at h k ⊢
    exact ErhDzBsd.NumberTheory.Transcendence.TensorRate.cn q a b c z ht h k
  space p e h := by
    obtain ⟨_,_,_,q,rfl⟩ := p.back
    rw [back_d] at e
    rw [← e] at h
    apply Cube.Geodesic.space_of_segments q e
    intro a b t
    rw [← e]
    obtain ⟨c,hac,hbc⟩ := h a b t t.2
    exact ⟨c,Crossing.between q hac (by rwa [q.d_symm])⟩

theorem SpatialExtension.of_prerequisites [ModularLaws] [PriceHull] : SpatialExtension := by
  intro K S _ p
  obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
  obtain ⟨T,_,_,_,r,f,d,rfl⟩ := PriceHull.hull q
  exact ⟨T,_,inferInstance,inferInstance,back σ r,f,(back_d ..).trans d,
    back_dist _ _ d f, back_place σ r f, h r⟩

open CAT in
theorem SpatialStability.of_prerequisites [ModularLaws] : SpatialStability where
  pull p f := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    exact ⟨back σ (q.pull f),fun x => (back_place ..).symm,h _⟩
  separate p := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    obtain ⟨T,_,f,r,d,surj,rfl⟩ := PlacementMetric.separate q
    exact ⟨T,_,back σ r,f,(back_d ..).trans d,surj,
      back_dist _ _ d f, back_place σ r f,h _⟩
  scale p r hr := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    exact ⟨back σ (q.scale r hr),fun _ => rfl,fun _ _ => rfl,h _⟩
  completion p e de d := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    rw [back_d] at d
    obtain ⟨r,dr,rfl⟩ := Crossing.extendDense q e de d
    refine ⟨back σ r,(back_d ..).trans dr,h _,back_place σ r e,?_⟩
    intro I J x l f g hg
    simp only [back_obj,← Obj.map_base,Price.pull_apply,Obj.map_map]
    exact Crossing.tendsto_place r (Obj.base σ x) (fun i => e ∘ f i) g
      (fun j => by rw [dr]; exact tendsto_iff_dist_tendsto_zero.mp (hg j))
  ultralimit {K I} _ u S _ o p hp := by
    obtain ⟨_,_,σ,g,h⟩ := service K (∀ i, IsModRates (p i))
    choose q eq using fun i => g (p i) (fun m => m i)
    obtain ⟨r,d,t⟩ := Crossing.ul u o q (fun i => by rw [← back_d σ,← eq,hp])
    let e (x : NearCenter u o) := UL.Near.pt x.prop
    have lim (x) : UL.Lim x.val (e x) := UL.Near.lim_pt x.prop
    refine ⟨_,inferInstance,e,back σ r,(back_d ..).trans d,h _,?_,
      fun a b => (lim a).dist (lim b),?_⟩
    · intro a
      obtain ⟨x,hx,g⟩ := UL.exists_lim a
      exact ⟨⟨x,hx⟩,g⟩
    · intro J x f
      simp only [eq,back_obj,← Obj.map_base]
      exact t (Obj.base σ x) (fun i j => (f j).val i) _ (fun j => lim (f j))

lemma widen [Finite S] (p : Price K S) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧
      Between q.d (some a) (some b) none t ∧ q.width id = p.width id := by
  obtain ⟨q,rfl,h,k⟩ := Crossing.span p some (·.getD a) (·.getD b)
    (fun _ => rfl) (fun _ => rfl) ht
  refine ⟨q,rfl,k none,le_antisymm ?_ ?_⟩
  · refine (h _).trans ?_
    let z := q.pull some
    change (1-t)*(z.pull (Option.getD · a)).width id + t*(z.pull (Option.getD · b)).width id ≤ z.width id
    rw [z.width_pull,z.width_pull]
    have bound (f : Option S → S) : z.width f ≤ z.width id := z.width_mono (by simp)
    refine (add_le_add (mul_le_mul_of_nonneg_left (bound _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (bound _) ht.1)).trans_eq ?_
    ring
  · rw [Price.width_pull]; exact q.width_mono (by simp)

theorem SegmentInsertion.of_prerequisites [ModularLaws] : SegmentInsertion := by
  intro K S _ _ _ φ m a b t ht
  obtain ⟨p,w,e⟩ := (ModularLaws.normalized φ).mp m
  obtain ⟨q,rfl,g,wq⟩ := widen p a b ht
  let ψ : Point K (Option S) := ⟨q.ρ,Full.isPoint q (wq.trans w)⟩
  have d : ψ.d = q.d := funext fun a => funext fun b => Full.log q _
  have d' : φ.d a b = q.d (some a) (some b) := by
    rw [Point.d,← e,Full.log,← Price.d_pull]; rfl
  refine ⟨ψ,(ModularLaws.normalized ψ).mpr ⟨q,wq.trans w,fun _ => rfl⟩,?_,?_⟩
  · intro x
    rw [← e]
    change q.ρ _ = _
    simp [Price.ρ]
  · rw [d,d',q.d_symm (some b)]
    exact g

theorem ScalingLaws.of_prerequisites [ModularLaws] : ScalingLaws where
  nonneg p _ := by obtain ⟨_,_,_,q,rfl⟩ := p.back; exact q.nonneg _
  zero p := by obtain ⟨_,_,_,q,rfl⟩ := p.back; rw [back_obj,map_zero,q.zero]
  mul p x y hx hy := by
    obtain ⟨_,_,σ,q,rfl⟩ := p.back
    rw [back_obj,map_mul]
    exact q.mul (base_ne σ hx) (base_ne σ hy)
  res p _ _ h := by obtain ⟨_,_,σ,q,rfl⟩ := p.back; exact q.res (h.base σ)
  pure p _ L t h := by
    obtain ⟨_,_,σ,q,rfl⟩ := p.back
    exact q.pure_cost (Raw.of L (σ ∘ t)) (h.hom σ)
  scale φ a ha := by
    refine ⟨⟨_,φ.atWidth_rates ha⟩,fun _ => rfl,φ.bit_width a,fun h => ?_⟩
    rw [← ModularLaws.system,ModularLaws.finite]
    rcases ha.eq_or_lt with rfl|ha
    · exact Or.inl (fun _ => zero_mul _)
    exact Or.inr ⟨φ,h,a,ha,fun _ => rfl⟩
  normalize {K S I} _ _ _ p f := by
    let q := fun x => p (Obj.map f x)
    have h : (∀ x, q x = 0) ∨ ∃ (φ : Point K I) (a : ℝ), 0 < a ∧
        (∀ x, q x = a * Real.logb 2 (φ x)) ∧ (IsModRates p → φ.Modular) := by
      by_cases m : IsModRates p
      · let v : Price K S := ⟨_,(ModularLaws.system _).mpr m⟩
        rcases (ModularLaws.finite q).mp (v.pull f).spec with h|⟨φ,hφ,a,ha,h⟩
        · exact Or.inl h
        exact Or.inr ⟨φ,a,ha,h,fun _ => hφ⟩
      rcases (finite_rates q).mpr (p.is_pull f) with h|⟨φ,a,ha,h⟩
      · exact Or.inl h
      exact Or.inr ⟨φ,a,ha,h,fun e => (m e).elim⟩
    have w : p.width f = q (coin K I) := by
      unfold q coin
      rw [← Raw.map_obj,Raw.map_label]
      rfl
    rcases h with h | ⟨φ,a,ha,g,d⟩
    · exact Or.inl ⟨w.trans (h _),h⟩
    · rw [w,g,show a * Real.logb 2 (φ (coin K I)) = a from φ.bit_width a]
      exact Or.inr ⟨ha,φ,g,d⟩

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
