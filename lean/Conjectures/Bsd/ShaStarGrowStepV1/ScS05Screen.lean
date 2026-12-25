import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScC06bCompactDet
import Conjectures.Bsd.ShaStarGrowStepV1.ScS03PriceJoint
import Conjectures.Bsd.ShaStarGrowStepV1.B04fBoseAssembly

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.Screen

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Conjectures.Bsd.SgCapacityScreenV1.Bose
open Conjectures.Bsd.SgCapacityScreenV1.Mom
open MeasureTheory ProbabilityTheory
open Filter Topology

private lemma d_comm' {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) (a b : S) : p.d a b = p.d b a := pr_d_comm p a b

private lemma d_triangle' {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) (a b c : S) : p.d a c ≤ p.d a b + p.d b c := pr_d_triangle p a b c

private lemma d_nonneg' {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) (a b : S) : 0 ≤ p.d a b := pr_d_nonneg p a b

private lemma scale_triv_d {S K : Type} [Field K] {W : Finset S → ℝ}
    (p : Price W (trivAV K)) {r : ℝ} (hr : 0 < r) (x y : S) :
    (pr_scale_triv p hr).d x y = r * p.d x y := rfl

private lemma sgExt_width {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    [DecidableEq S] [DecidableEq T]
    {W : Finset S → ℝ} {W' : Finset T → ℝ} {q : Price W' v} {f : S → T} {p : Price W v}
    (h : Conjectures.Bsd.ShaStarGrowV1.SgPriceExtends q f p) {s : Finset S} (hs : s.Nonempty) :
    W' (s.image f) = W s := by
  have : Nonempty s := hs.to_subtype
  let : Fintype s := Fintype.ofFinite s
  have hh : (pr_pull q f).val (Layout.shared (Subtype.val : s → S) (Fin 2)) (shared s _ _) =
      p.val (Layout.shared (Subtype.val : s → S) (Fin 2)) (shared s _ _) := h _ _
  rw [pr_val_shared, pr_val_shared] at hh
  have himg : Finset.univ.image (Subtype.val : s → S) = s := by ext; simp
  rw [himg] at hh
  have hlog : Real.log (Nat.card (Fin 2)) ≠ 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (Real.log_pos (by norm_num)).ne'
  exact mul_right_cancel₀ hlog (WithBot.coe_injective (by convert hh))

-- === EllipticRank/Star/Screen/Chart.lean ===
abbrev Rate {S : Type} (W : Finset S → ℝ) := Price W (trivAV ℚ)
abbrev sliver : Filter ℝ := 𝓝[>] 0

variable [PgInst]

section ChartSec





open scoped Classical


variable {S E : Type} {W : Finset S → ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma quad (r : Rate W) (A p B q : S) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    r.d A q ^ 2 + r.d B p ^ 2 - r.d p q ^ 2 -
        (b/a * r.d p A ^ 2 + a/b * r.d q B ^ 2) ≤
      r.d A B ^ 2 := by
  let t := b / (a+b)
  have ht : 0 < t := by unfold t; positivity
  have hlt : t < 1 := (div_lt_one (by positivity : 0 < a+b)).mpr (by linarith)
  obtain ⟨_, s, hs, hm⟩ := pg_insert_many r
    (fun _ : Unit => q) (fun _ => A) (fun _ => t) fun _ => ⟨ht.le, hlt.le⟩
  let m := Sum.inr (α := S) ()
  have h (z : S) :
      s.d m (.inl z) ^ 2 ≤ (1-t)*r.d q z ^ 2 + t*r.d A z ^ 2 -
        t*(1-t)*r.d A q ^ 2 := by
    rw [d_comm' r A q]
    simpa only [sgExt_d hs] using pg_cat s ⟨ht.le, hlt.le⟩ (hm ()) (.inl z)
  have tr : r.d B p ≤ s.d m (.inl B) + s.d m (.inl p) := by
    rw [←sgExt_d hs, d_comm' s m (.inl B)]
    exact d_triangle' s ..
  rw [d_comm' r p A, d_comm' r p q]
  have h' := sub_pos.mpr hlt
  have w₁ : t*(1-t)*(b/a) = t^2 := by unfold t; field_simp; ring
  have w₂ : t*(1-t)*(a/b) = (1-t)^2 := by unfold t; field_simp; ring
  apply le_of_mul_le_mul_left _ (mul_pos ht h')
  linear_combination
    (1-t) * h B + t * h p +
    (t*(1-t)) * pow_le_pow_left₀ (d_nonneg' r ..) tr 2 +
    sq_nonneg ((1-t)*s.d m (.inl B) - t*s.d m (.inl p)) -
    (r.d A p ^ 2) * w₁ - (r.d q B ^ 2) * w₂

structure Stationary (r : Rate W) (f : E → S) (z : S) : Prop where
  flat (x y) : r.d (f x) (f y) = dist x y
  still (x : E) : Tendsto
    (fun t : ℝ => (r.d (f (t • x)) z ^ 2 - r.d (f 0) z ^ 2) / t)
    sliver (𝓝 0)

def Ray (r : Rate W) (f : E → S) (z : S) (x : E) (a : ℝ) (A : ℝ → S) : Prop :=
  ∀ᶠ t in sliver, Between r.d (f (t • x)) z (A t) (t*a)

omit [PgInst] in
lemma ev_unit {a : ℝ} (ha : 0 ≤ a) : ∀ᶠ t in sliver, t*a ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi 0) ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id) |>.mul_const a)).eventually
      (gt_mem_nhds (show (0:ℝ)*a < 1 by simp))] with t ht ht'
  exact ⟨mul_nonneg (le_of_lt ht) ha, le_of_lt ht'⟩

namespace Stationary

variable {r : Rate W} {f : E → S} {z : S} {x y : E} {a b : ℝ} {A B : ℝ → S}
  (h : Stationary r f z)

omit [PgInst] in
private lemma tid : Tendsto (fun t => t) sliver (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

include h

omit [PgInst] in
private lemma value (x : E) :
    Tendsto (fun t : ℝ => r.d (f (t • x)) z ^ 2) sliver (𝓝 (r.d (f 0) z ^ 2)) := by
  convert! (tid.mul (h.still x)).add_const (r.d (f 0) z ^ 2) |>.congr' _ using 2
  · ring
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    field_simp
    ring

private lemma to_base (ha : 0 ≤ a) (hA : Ray r f z x a A) (y : E) :
    Tendsto (fun t => r.d (A t) (f (t • y)) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + a ^ 2 * r.d (f 0) z ^ 2)) := by
  let U (y : E) (t : ℝ) :=
    (1-t*a)*dist x y ^ 2 +
    a*((r.d (f (t • y)) z ^ 2 - r.d (f 0) z ^ 2)/t -
       (r.d (f (t • x)) z ^ 2 - r.d (f 0) z ^ 2)/t) +
    a^2 * r.d (f (t • x)) z ^ 2
  have limit (y : E) : Tendsto (U y) sliver
      (𝓝 (dist x y ^ 2 + a ^ 2 * r.d (f 0) z ^ 2)) := by
    convert! ((((tid.mul_const a).const_sub 1).mul_const (dist x y ^ 2)).add
      (((h.still y).sub (h.still x)).const_mul a)).add
        ((h.value x).const_mul (a^2)) using 2
    ring
  have upper (y : E) :
      ∀ᶠ t in sliver, r.d (A t) (f (t • y)) ^ 2 / t ^ 2 ≤ U y t := by
    filter_upwards [hA, self_mem_nhdsWithin, ev_unit ha] with t ht ht0 ht1
    change 0 < t at ht0
    apply (div_le_iff₀ (by positivity)).mpr
    refine (pg_cat r ht1 ht _).trans_eq ?_
    rw [d_comm' r z, h.flat, dist_smul₀, Real.norm_of_nonneg ht0.le]
    dsimp [U]; field_simp; ring
  let y' := x - (y - x)
  have e : dist x y' = dist x y := by
    rw [dist_comm x y]
    simp [y', dist_eq_norm]
  have e' : dist y y' = 2 * dist x y := by
    rw [dist_comm x y, dist_eq_norm, dist_eq_norm, show y - y' = (2:ℝ) • (y-x) by
      dsimp [y']; rw [two_smul]; abel, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have lower :
      Tendsto (fun t => 2 * (dist x y ^ 2 + a ^ 2 * r.d (f (t • x)) z ^ 2) - U y' t)
        sliver (𝓝 (dist x y ^ 2 + a ^ 2 * r.d (f 0) z ^ 2)) := by
    convert! ((((h.value x).const_mul (a^2)).const_add (dist x y ^ 2)).const_mul 2).sub
      (limit y') using 2
    rw [e]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower (limit y) _ (upper y)
  filter_upwards [upper y', hA, self_mem_nhdsWithin] with t hU ht ht0
  change 0 < t at ht0
  have bet : Between r.d (f (t • y)) (f (t • y')) (f (t • x)) (1/2) := by
    simp only [Between, h.flat, dist_smul₀, e, e', dist_comm y x]
    constructor <;> ring
  have mid := pg_cat r ⟨by norm_num, by norm_num⟩ bet (A t)
  rw [ht.1, h.flat (t • y), dist_smul₀, e', Real.norm_of_nonneg ht0.le,
    d_comm' r (f (t • y)), d_comm' r (f (t • y'))] at mid
  apply (le_div_iff₀ (by positivity)).mpr
  linear_combination 2 * mid + (div_le_iff₀ (by positivity)).mp hU

private lemma dists_pos (ha : 0 < a) (hb : 0 < b)
    (hA : Ray r f z x a A) (hB : Ray r f z y b B) :
    Tendsto (fun t => r.d (A t) (B t) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + (a-b) ^ 2 * r.d (f 0) z ^ 2)) := by
  let L := dist x y ^ 2 + (a-b) ^ 2 * r.d (f 0) z ^ 2
  have lower : Tendsto (fun t =>
      r.d (A t) (f (t • y)) ^ 2 / t ^ 2 +
      r.d (B t) (f (t • x)) ^ 2 / t ^ 2 - dist x y ^ 2 -
      a*b * (r.d (f (t • x)) z ^ 2 + r.d (f (t • y)) z ^ 2)) sliver (𝓝 L) := by
    convert! (((h.to_base ha.le hA y).add (h.to_base hb.le hB x)).sub_const
      (dist x y ^ 2)).sub (((h.value x).add (h.value y)).const_mul (a*b)) using 2
    rw [dist_comm y x]
    dsimp [L]; ring
  have upper : Tendsto (fun t =>
      (1-t*a)*(r.d (B t) (f (t • x)) ^ 2 / t ^ 2) +
      a * (((t*b - 2)*b * r.d (f (t • y)) z ^ 2 +
        (r.d (f (t • y)) z ^ 2 - r.d (f 0) z ^ 2) / t) +
        (a * r.d (f (t • x)) z ^ 2 - (r.d (f (t • x)) z ^ 2 - r.d (f 0) z ^ 2) / t)))
      sliver (𝓝 L) := by
    convert! (((tid.mul_const a).const_sub 1).mul (h.to_base hb.le hB x)).add
      (((((((tid.mul_const b).sub_const 2).mul_const b).mul (h.value y)).add
        (h.still y)).add (((h.value x).const_mul a).sub (h.still x))).const_mul a) using 2
    rw [dist_comm y x]
    dsimp [L]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [hA, hB, self_mem_nhdsWithin] with t ht hu ht0
    change 0 < t at ht0
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans (le_of_eq ?_) (quad r (A t) (f (t • x)) (B t) (f (t • y)) ha hb)
    rw [h.flat, dist_smul₀, Real.norm_of_nonneg ht0.le, ht.1, hu.1]
    field_simp
  · filter_upwards [hA, hB, self_mem_nhdsWithin, ev_unit ha.le] with t ht hu ht0 ht1
    change 0 < t at ht0
    apply (div_le_iff₀ (by positivity)).mpr
    refine (pg_cat r ht1 ht (B t)).trans_eq ?_
    rw [d_comm' r z, hu.2, d_comm' r _ (B t)]
    field_simp; ring

private lemma dists_zero (ha : 0 ≤ a)
    (hA : Ray r f z x a A) (hB : Ray r f z y 0 B) :
    Tendsto (fun t => r.d (A t) (B t) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + a ^ 2 * r.d (f 0) z ^ 2)) := by
  apply (h.to_base ha hA y).congr'
  filter_upwards [hB] with t ht
  suffices r.d (A t) (f (t • y)) = r.d (A t) (B t) by rw [this]
  have h0 : r.d (f (t • y)) (B t) = 0 := by simp [ht.1]
  exact le_antisymm (by simpa [d_comm' r (B t),h0] using d_triangle' r (A t) (B t) (f (t • y)))
    (by simpa [h0] using d_triangle' r (A t) (f (t • y)) (B t))

lemma dists (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : Ray r f z x a A) (hB : Ray r f z y b B) :
    Tendsto (fun t => r.d (A t) (B t) ^ 2 / t ^ 2)
      sliver (𝓝 (dist x y ^ 2 + (a-b) ^ 2 * r.d (f 0) z ^ 2)) := by
  rcases hb.eq_or_lt with rfl | hb'
  · simpa using h.dists_zero ha hA hB
  rcases ha.eq_or_lt with rfl | ha'
  · simp_rw [d_comm' r (A _), dist_comm x, zero_sub, neg_sq]
    exact h.dists_zero hb hB hA
  exact h.dists_pos ha' hb' hA hB

end Stationary

end ChartSec

-- === EllipticRank/Star/Screen/Margin.lean ===
section MarginSec





open scoped Classical


variable {S I : Type} {W : Finset S → ℝ} (p : Rate W)

private lemma slope {f : ℝ → ℝ} {w c : ℝ}
    (h : Doubles f w c) (hpos : ∀ t, 0 < t → 0 ≤ f t) : 0 ≤ w := by
  by_contra! hw
  obtain ⟨n, hn⟩ := exists_nat_gt ((f 1 + 2*c) / (-w * Real.log 2))
  replace hn := (div_lt_iff₀ (mul_pos (neg_pos.mpr hw) (Real.log_pos (by norm_num)))).mp hn
  linarith only [hn, le_of_abs_le (h.iter n 1 zero_lt_one),
    hpos (2^n*1) (by positivity)]

private def cold (s : Finset S) := s.image fun x => (⟨x,0⟩ : Pair S)
private lemma cold_good (x : S) (s : Finset S) : Good ⟨x,1⟩ (cold s) := by
  simp [Good, cold]

private lemma cold_gain {x : S} {s : Finset S} (hx : x ∈ s) : ∃ c,
    Doubles (fun t => thermal p id t ⟨x,1⟩ (cold s)) (W s) c := by
  obtain ⟨c,hc⟩ := doubling S ℚ _ _ (cold_good x s)
  refine ⟨c, ?_⟩
  simpa [sites, cold, Finset.image_image, Function.comp_def, hx] using hc p id

include p

lemma diminishing {s u : Finset S} (hs : s.Nonempty) (hu : s ⊆ u) (v : Finset S) :
    W (u ∪ v) - W u ≤ W (s ∪ v) - W s := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨_,d₁⟩ := cold_gain p (Finset.mem_union_left v hx)
  obtain ⟨_,d₂⟩ := cold_gain p hx
  obtain ⟨_,d₃⟩ := cold_gain p (Finset.mem_union_left v (hu hx))
  obtain ⟨_,d₄⟩ := cold_gain p (hu hx)
  apply sub_nonneg.mp
  apply slope ((d₁.sub d₂).sub (d₃.sub d₄))
  intro t ht
  simp only [Pi.sub_apply, sub_nonneg]
  apply (show ∀ a b c d : ℝ, a+d ≤ b+c → a-b ≤ c-d by intros; linarith)
  rw [←EReal.coe_le_coe_iff]
  simp only [EReal.coe_add]
  simp_rw [coe_thermal _ (cold_good x _) _ ht]
  let R := billPair id t (⟨x,1⟩ : Pair S)
  let F (u : Finset S) := (cold u).image (billPair id t)
  have e (u : Finset S) : (cold (u ∪ v)).image (billPair id t) = F u ∪ F v := by simp [F,cold,Finset.image_union]
  rw [e,e]
  have h := model_increment p R R (F s) (F v) (F u)
  have hu' : F s ⊆ F u := Finset.image_subset_image (Finset.image_subset_image hu)
  rw [Finset.union_insert, model_insert, Finset.union_eq_left.mpr hu'] at h
  exact h

lemma widen {s u : Finset S} (hs : s.Nonempty) (hu : s ⊆ u) : W s ≤ W u := by
  simpa [Finset.union_eq_right.mpr hu] using diminishing p hs hu u

lemma free_shadow {s : Finset S} (hs : s.Nonempty)
    {t : Finset I} (ht : t.Nonempty) (f : I → S) (z : S)
    (free : W (insert z (t.image f)) ≤ W (t.image f)) :
    W (insert z s) - W s ≤ ∑ i ∈ t, (W (insert (f i) s) - W s) := by
  have free' : W (insert z s) ≤ W (s ∪ t.image f) := by
    apply (widen p (Finset.insert_nonempty ..)
      (Finset.insert_subset_insert _ Finset.subset_union_left)).trans
    apply sub_nonpos.mp
    have h := diminishing p (ht.image f)
      (show t.image f ⊆ s ∪ t.image f from Finset.subset_union_right) {z}
    rw [Finset.union_singleton, Finset.union_singleton] at h
    exact h.trans (sub_nonpos.mpr free)
  refine (sub_le_sub_right free' _).trans ?_
  clear free free' ht
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert h]
    have e := diminishing p hs (show s ⊆ s ∪ t.image f from Finset.subset_union_left) {f i}
    rw [Finset.union_singleton, Finset.union_singleton] at e
    linarith only [e, ih]


end MarginSec

-- === EllipticRank/Star/Screen/Tangent.lean ===
section TangentSec





open scoped Classical

variable {S I E : Type} {W : Finset S → ℝ}

private lemma shrink [Fintype I] [Nonempty I] (p : Rate W)
    (x : S) (f g : I → S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, Between p.d x (f i) (g i) t) :
    W (Finset.univ.image g) ≤ t * W (Finset.univ.image f) := by
  let L := Layout.shared (id : I → I) (Fin 2)
  let T := shared I (Fin 2) ℚ
  have val (f : I → S) :
      p.real (L.map f) T = W (Finset.univ.image f) * Real.log 2 := by
    rw [show L.map f = Layout.shared f (Fin 2) by
        simp [L, Layout.shared, Layout.map_pi, Layout.map_atom]]
    simpa [FlexPrice.real, T] using congrArg (WithBot.unbotD 0) (pr_val_shared p f (Fin 2))
  have hi := Joint.real_between p L T (fun _ => x) f g ht (fun i _ => h i)
  rw [val, val, val, Finset.image_const Finset.univ_nonempty, p.width_singleton,
    zero_mul, mul_zero, zero_add, ← mul_assoc] at hi
  exact le_of_mul_le_mul_right hi (Real.log_pos (by norm_num))

abbrev Box (ι : Type) := EuclideanSpace ℝ ι
abbrev Loft (ι : Type) := Box (Option ι)

variable {ι : Type}

def base (x : Loft ι) : Box ι := .toLp 2 (fun i => x (some i))
def pair (a : ℝ) (x : Box ι) : Loft ι := .toLp 2 (fun i => i.elim a x.ofLp)

@[simp] lemma base_pair (a : ℝ) (x : Box ι) : base (pair a x) = x := rfl

@[simp] lemma height_pair (a : ℝ) (x : Box ι) : pair a x none = a := rfl
@[simp] lemma pair_some (a : ℝ) (x : Box ι) (i : ι) : pair a x (some i) = x i := rfl

variable [Fintype ι]

lemma loft_dist (x y : Loft ι) :
    dist x y ^ 2 = dist (base x) (base y) ^ 2 + (x none - y none) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_option, EuclideanSpace.dist_sq_eq, add_comm, Real.dist_eq, sq_abs]
  rfl

local instance (priority := high) loftDec : DecidableEq (Loft ι) := Classical.typeDecidableEq _

private lemma halfspace {W : Finset (Loft ι) → ℝ} (p : Rate W)
    (hd : ∀ x y : Loft ι, 0 ≤ x none → 0 ≤ y none → p.d x y = dist x y)
    (s : Finset (Loft ι)) (hs : s.Nonempty) (h0 : ∀ x ∈ s, 0 ≤ x none) :
    gwidth s ≤ W s := by
  let u := Ultrafilter.of (atTop (α := ℝ))
  let A (t : ℝ) : Loft ι := pair t 0
  let f (t : ℝ) (x : Loft ι) := (1/2 : ℝ) • (A t + x)
  have height (x : Loft ι) (t : ℝ) (h : -x none ≤ t) : 0 ≤ (f t x) none := by
    simp [f, A]
    linarith
  have eventually (x : Loft ι) : ∀ᶠ t in u, 0 ≤ (f t x) none :=
    Ultrafilter.of_le _ ((eventually_ge_atTop _).mono (height x))
  have dist_f (t : ℝ) (x y : Loft ι) : dist (f t x) (f t y) = 1/2 * dist x y := by
    dsimp [f]
    rw [dist_smul₀, dist_add_left, Real.norm_of_nonneg (by norm_num)]
  let air : Bose.Air ℝ (Loft ι) ℚ (Loft ι) := {
    u := u
    site := f
    av := fun _ => trivAV ℚ
    width := fun _ => (2:ℝ) • W
    price := fun _ => pr_scale_triv p zero_lt_two
    metric := fun x y => tendsto_const_nhds.congr' (by
      filter_upwards [eventually x, eventually y] with t hx hy
      rw [scale_triv_d, hd _ _ hx hy, dist_f]
      ring)
  }
  apply le_of_tendsto (air.width_limit s hs)
  filter_upwards [show ∀ᶠ t in air.u, (0:ℝ) ≤ t from
    Ultrafilter.of_le _ (eventually_ge_atTop _)] with t ht
  have := hs.to_subtype
  have hm (x : s) : Between p.d (A t) x (f t x) (1/2) := by
    have ha : 0 ≤ A t none := ht
    have hx := h0 x.1 x.2
    have hf := height x t ((neg_nonpos.mpr hx).trans ht)
    rw [Between, hd _ _ ha hf, hd _ _ ha hx, hd _ _ hf hx]
    simp only [dist_eq_norm,
      show A t - f t x = (1/2 : ℝ) • (A t - x.val) by dsimp [f]; module,
      show f t x - x.val = (1/2 : ℝ) • (A t - x.val) by dsimp [f]; module,
      norm_smul]
    norm_num
  have h := shrink p (A t) (Subtype.val : s → Loft ι) (f t ∘ Subtype.val)
    ⟨by norm_num, by norm_num⟩ hm
  change W (Finset.univ.image (f t ∘ (Subtype.val : s → Loft ι))) ≤ 1/2 * W (Finset.univ.image (Subtype.val : s → Loft ι)) at h
  rw [← Finset.image_image,
    show Finset.univ.image (Subtype.val : s → Loft ι) = s by ext; simp] at h
  change 2 * W (s.image (f t)) ≤ W s
  linarith

def floor (s : Finset (Box ι)) := s.image (pair 0)
def tent (s : Finset (Box ι)) (a : ℝ) := insert (pair a 0) (floor s)

variable {p : Rate W} {f : Box ι → S} {z : S}

private lemma tangent (h : Stationary p f z) {D : ℝ} (hD : 0 < D) (eD : p.d (f 0) z = D)
    (g : Box ι → ℝ → S) (g0 : ∀ x, g x 0 = f x)
    (hg : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → Between p.d (f x) z (g x t) t)
    (s : Finset (Box ι)) :
    gwidth (tent s D) ≤ W (insert z (s.image f)) := by
  let a (x : Loft ι) := max (x none) 0 / D
  have ha (x : Loft ι) : 0 ≤ a x := by dsimp [a]; positivity
  let σ (t : ℝ) (x : Loft ι) := g (t • base x) (t * a x)
  have ray (x : Loft ι) : Ray p f z (base x) (a x) (σ · x) := by
    filter_upwards [ev_unit (ha x)] with t ht using hg _ _ ht
  let r (t : ℝ) := if 0 < t then t⁻¹ else 1
  have pos (t : ℝ) : 0 < r t := by dsimp [r]; split <;> positivity

  let u := Ultrafilter.of sliver
  let P (t : ℝ) := pr_scale_triv (pr_pull p (σ t)) (pos t)
  let d (x y : Loft ι) := Real.sqrt
    (dist (base x) (base y) ^ 2 + (a x - a y) ^ 2 * D ^ 2)
  have tend (x y : Loft ι) :
      Tendsto (fun t => (P t).d x y) u (𝓝 (d x y)) := by
    refine Tendsto.mono_left ?_ (Ultrafilter.of_le _)
    have lim := (h.dists (ha x) (ha y) (ray x) (ray y)).sqrt
    rw [eD] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [←div_pow, Real.sqrt_sq (div_nonneg (d_nonneg' p ..) ht.le)]
    change p.d (σ t x) (σ t y) / t = (pr_scale_triv (pr_pull p (σ t)) (pos t)).d x y
    rw [scale_triv_d]
    have hpd : (pr_pull p (σ t)).d x y = p.d (σ t x) (σ t y) := pr_pull_d p (σ t) x y
    rw [hpd]
    simp [r, ht, div_eq_inv_mul]
  obtain ⟨W', q, -, qd, qw⟩ := compact u P fun x y =>
    ⟨_, (tend x y).eventually (ge_mem_nhds (lt_add_one (d x y)))⟩
  have hs : (tent s D).Nonempty := Finset.insert_nonempty _ _
  have dim (x y : Loft ι) (hx : 0 ≤ x none) (hy : 0 ≤ y none) : q.d x y = dist x y := by
    rw [tendsto_nhds_unique (qd x y) (tend x y)]
    have e : (a x - a y)^2 * D^2 = (x none - y none)^2 := by
      dsimp [a]; rw [max_eq_left hx, max_eq_left hy]; field_simp
    dsimp [d]; rw [e, ← loft_dist, Real.sqrt_sq dist_nonneg]
  refine (halfspace q dim _ hs ?_).trans ?_
  · simp [tent, floor, hD.le]
  apply le_of_tendsto (qw _ hs)
  apply Ultrafilter.of_le
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with t ht
  change r t * W ((tent s D).image (σ t)) ≤ _
  rw [show r t = t⁻¹ by simp [r, ht.1], inv_mul_le_iff₀ ht.1]
  let v (i : Option s) : Loft ι := i.elim (pair D 0) (pair 0 ∘ Subtype.val)
  let b (i : Option s) : S := i.elim z (f ∘ Subtype.val)
  rw [show tent s D = Finset.univ.image v by
        ext; simp [tent, floor, Option.exists, v]; grind,
    Finset.image_image,
    show insert z (s.image f) = Finset.univ.image b by
        ext; simp [Option.exists, b]; grind]
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  apply shrink p (f 0) b (σ t ∘ v) ⟨ht.1.le, ht.2⟩
  rintro (_|i)
  · simpa [v,b,σ,a,max_eq_left hD.le,hD.ne'] using hg 0 t ⟨ht.1.le, ht.2⟩
  · simp [v,b,σ,a,g0, Between, h.flat, norm_smul, Real.norm_of_nonneg ht.1.le]
    rw [dist_comm, dist_eq_norm, show i.val - t • i.val = (1-t) • i.val by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg h1]

theorem Stationary.width (h : Stationary p f z) {D : ℝ}
    (hD : 0 < D) (eD : p.d (f 0) z = D) (s : Finset (Box ι)) :
    gwidth (tent s D) ≤ W (insert z (s.image f)) := by
  let I := Box ι × Set.Icc (0:ℝ) 1
  let j : S → S ⊕ I := Sum.inl
  obtain ⟨_, q, qext, m⟩ := pg_insert_many p
    (fun i : I => f i.1) (fun _ => z) (fun i => i.2.1) (fun i => i.2.2)
  have h' : Stationary q (j ∘ f) (j z) := by
    constructor
    · intro x y; simpa only [j, Function.comp_apply, sgExt_d qext] using h.flat x y
    · intro x; simpa only [j, Function.comp_apply, sgExt_d qext] using h.still x
  -- Keep the Finset instances of the abstract lemmas above.
  let : DecidableEq (S ⊕ I) := fun _ _ => Classical.propDecidable _
  rw [← sgExt_width qext (Finset.insert_nonempty ..), Finset.image_insert, Finset.image_image]
  let g (x : Box ι) (t : ℝ) := if ht : t ≠ 0 ∧ t ∈ Set.Icc (0:ℝ) 1
    then Sum.inr ((x,⟨t,ht.2⟩) : I) else j (f x)
  refine tangent h' hD ((sgExt_d qext _ _).trans eD) g (by simp [g]) ?_ s
  intro x t ht
  by_cases e : t = 0
  · subst t
    simp [Between, g, Price.d, q.width_singleton]
  · rw [show g x t = .inr (x,⟨t,ht⟩) by simp [g,e,ht.1,ht.2]]
    exact m (x,⟨t,ht⟩)


end TangentSec

-- === EllipticRank/Star/Screen/Cube.lean ===
section CubeSec
local instance (priority := high) loftDecCube {ι : Type} : DecidableEq (Loft ι) := loftDec





open scoped RealInnerProductSpace Classical

namespace Cube


private lemma decay {r : ℝ} (hr : 0 < r) :
    r * ∫ x : ℝ, Real.exp (-(r*|x|)) ∂(gaussianReal 0 1) ≤ ∫ x : ℝ, Real.exp (-|x|) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let f (x : ℝ) := gaussianPDFReal 0 1 x • Real.exp (-(r*|x|))
  have h := Measure.integral_comp_smul volume f r⁻¹
  simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos hr, smul_eq_mul] at h
  rw [← h]
  apply integral_mono_of_nonneg
  · exact .of_forall fun x => show 0 ≤ f _ by dsimp [f, gaussianPDFReal]; positivity
  · rw [← integrableOn_univ, ← (show Set.Iic (0:ℝ) ∪ Set.Ioi 0 = _ from Set.Iic_union_Ioi)]
    apply IntegrableOn.union
    · exact (integrableOn_exp_Iic 0).congr_fun (fun x hx => by simp [abs_of_nonpos (show x ≤ 0 from hx)])
        measurableSet_Iic
    · exact (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => by simp [abs_of_pos (show 0 < x from hx)])
        measurableSet_Ioi
  · refine .of_forall fun x => ?_
    show f (r⁻¹*x) ≤ Real.exp (-|x|)
    dsimp [f]
    rw [abs_mul, abs_inv, abs_of_pos hr, mul_inv_cancel_left₀ hr.ne']
    apply mul_le_of_le_one_left (Real.exp_pos _).le
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    apply mul_le_one₀
    · apply inv_le_one_of_one_le₀
      apply Real.one_le_sqrt.mpr
      linarith [Real.two_le_pi]
    · positivity
    · apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)


variable (ι : Type) [Fintype ι]

def corners (r : ℝ) : Finset (Box ι) := Finset.univ.image fun s : ι → Bool =>
  .toLp 2 (fun i => if s i then r else -r)
lemma corners_ne (r : ℝ) : (corners ι r).Nonempty :=
  Finset.univ_nonempty.image _

def gain (r a : ℝ) := gwidth (tent (corners ι r) a) - gwidth (floor (corners ι r))

variable {ι}

private lemma cost_le {r : ℝ} (hr : 0 ≤ r)
    (g : Loft ι) (M : ℝ) :
    (∀ x ∈ floor (corners ι r), ⟪x,g⟫ ≤ M) ↔ r * ∑ i : ι, |g (some i)| ≤ M := by
  simp only [floor, corners, Finset.forall_mem_image, Finset.mem_univ, forall_true_left,
    PiLp.inner_apply, Fintype.sum_option, height_pair, zero_mul, zero_add,
    pair_some, Real.inner_apply, Finset.mul_sum]
  constructor
  · intro h
    refine le_trans (le_of_eq ?_) (@h (fun i => decide (0 ≤ g (some i))))
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : 0 ≤ g (some i)
    · simp [e, abs_of_nonneg e]
    · simp [e, abs_of_neg (not_le.mp e)]
  · intro h s
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    split
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) hr
    · rw [neg_mul, ←mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hr

private abbrev law (ι : Type) [Fintype ι] := Measure.pi (fun _ : Option ι => gaussianReal 0 1)

private lemma int_coord (i : Option ι) :
    Integrable (fun g => g i) (law ι) := by
  have h : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  exact (measurePreserving_eval (fun _ => gaussianReal 0 1) i).integrable_comp_of_integrable h

private lemma int_sum :
    Integrable (fun g => ∑ i : ι, |g (some i)|) (law ι) :=
  integrable_finsetSum _ (fun i _ => (int_coord (some i)).abs)

private def bump (r a : ℝ) (g : Option ι → ℝ) :=
  max (a * g none - r * ∑ i : ι, |g (some i)|) 0

private lemma int_bump (r a : ℝ) : Integrable (bump r a) (law ι) :=
  (((int_coord none).const_mul _).sub (int_sum.const_mul _)).sup (integrable_const _)


private lemma width {s : Finset (Loft ι)} (hs : s.Nonempty)
    (f : Loft ι → ℝ) (cf : Continuous f)
    (hf : ∀ g M, (∀ x ∈ s, ⟪x,g⟫ ≤ M) ↔ f g ≤ M) :
    gwidth s = Real.sqrt (2 * Real.pi) * ∫ g, f (.toLp 2 g) ∂law ι := by
  have e : (fun g => ⨆ x : s, ⟪(x.val),g⟫) = f := by
    funext g
    apply eq_of_forall_ge_iff
    intro M
    have := hs.to_subtype
    simpa only [ciSup_le_iff (Set.finite_range _).bddAbove, Subtype.forall] using hf g M
  rw [gwidth, e, ←map_pi_eq_stdGaussian,
    integral_map (by fun_prop) cf.aestronglyMeasurable]

private lemma formula {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    gain ι r a = Real.sqrt (2 * Real.pi) * ∫ g, bump r a g ∂law ι := by
  let f (g : Loft ι) := r * ∑ i : ι, |g (some i)|
  have cf : Continuous f := by fun_prop
  have w : (floor (corners ι r)).Nonempty := (corners_ne ..).image _
  have top (g : Loft ι) (M : ℝ) :
      (∀ x ∈ tent (corners ι r) a, ⟪x,g⟫ ≤ M) ↔ max (a*g none) (f g) ≤ M := by
    rw [tent, Finset.forall_mem_insert, cost_le hr, max_le_iff]
    simp [f, PiLp.inner_apply, Fintype.sum_option, mul_comm]
  have int : Integrable (fun g => f (.toLp 2 g)) (law ι) := int_sum.const_mul r
  have wt : (tent (corners ι r) a).Nonempty := Finset.insert_nonempty ..
  rw [gain, width w f cf (cost_le hr), width wt _ _ top, ←mul_sub,
    ←integral_sub _ int]
  · congr 1
    simp [bump, f, ←max_sub_sub_right]
  · exact ((int_coord none).const_mul _).sup int
  · fun_prop

variable (ι)

private lemma scale {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    gain ι r a = a * gain ι (r/a) 1 := by
  rw [formula hr, formula (by positivity), mul_left_comm, ← integral_const_mul a]
  congr 1
  simp [bump, mul_max_of_nonneg _ _ ha.le, mul_sub, ←mul_assoc, mul_div_cancel₀ _ ha.ne']

private lemma gain_pos : 0 < gain ι 1 1 := by
  rw [formula zero_le_one]
  have : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' _ one_ne_zero).isOpenPosMeasure
  apply mul_pos (by positivity)
  refine integral_pos_of_integrable_nonneg_nonzero (by unfold bump; fun_prop)
    (int_bump _ _) (fun _ => le_max_right ..)
    (x := fun i : Option ι => i.elim 1 (fun _ => 0)) ?_
  simp [bump]

private lemma bdd :
    BddAbove (Set.range fun r : Set.Ioi (0:ℝ) => r.val ^ Fintype.card ι * gain ι r 1) := by
  let C := ∫ x : ℝ, Real.exp x ∂(gaussianReal 0 1)
  let D := ∫ x : ℝ, Real.exp (-|x|)
  refine ⟨Real.sqrt (2 * Real.pi) * (C * D^Fintype.card ι), ?_⟩
  rintro _ ⟨⟨r,hr⟩,rfl⟩
  change 0 < r at hr
  change r ^ Fintype.card ι * gain ι r 1 ≤ _
  rw [formula hr.le, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let F (i : Option ι) : ℝ → ℝ := i.elim Real.exp (fun _ x => Real.exp (-(r*|x|)))
  have int (i : Option ι) : Integrable (F i) (gaussianReal 0 1) := by
    cases i with
    | none =>
      simpa [F] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
    | some _ =>
      apply (integrable_const (1:ℝ)).mono'
      · simp [F]; fun_prop
      · filter_upwards with x
        simp [F]
        positivity
  have up : (∫ g, bump r 1 g ∂law ι) ≤ ∫ g, ∏ i, F i (g i) ∂law ι := by
    apply integral_mono (int_bump ..) (Integrable.fintype_prod_dep int)
    intro g
    simp only [F, Fintype.prod_option, Option.elim_some, Option.elim_none, ←Real.exp_sum,
      Finset.sum_neg_distrib, ←Finset.mul_sum, ←Real.exp_add, bump, one_mul, ← sub_eq_add_neg]
    exact max_le (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
      (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans ?_
  rw [integral_fintype_prod_eq_prod F, Fintype.prod_option]
  simp only [F, Option.elim_some, Option.elim_none, Finset.prod_const, Finset.card_univ]
  rw [mul_left_comm, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun _ => (Real.exp_pos _).le))
  exact pow_le_pow_left₀ (by positivity) (decay hr) _

lemma amplification {D : ℝ} (hD : 0 < D) {I : Type} [Fintype I] (a : I → ℝ)
    (ha : ∀ i, 0 < a i)
    (bound : ∀ r : ℝ, gain ι r D ≤ ∑ i, gain ι r (a i)) :
    D ^ (Fintype.card ι + 1) ≤ ∑ i, a i ^ (Fintype.card ι + 1) := by
  let n := Fintype.card ι
  let F (r : Set.Ioi (0:ℝ)) := r.val ^ n * gain ι r 1
  let M := ⨆ r, F r
  have hM (r) : F r ≤ M := le_ciSup (bdd ι) r
  have pos : 0 < M :=
    lt_of_lt_of_le (by simpa [F] using gain_pos ι) (hM ⟨1,by simp⟩)
  have up {r : ℝ} (hr : 0 < r) (i : I) :
      r^n * gain ι r (a i) ≤ a i ^ (n+1) * M := by
    have := ha i
    rw [scale ι hr.le this]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (hM ⟨r/a i, div_pos hr this⟩) (by positivity))
    dsimp [F]; rw [div_pow, pow_succ]; field_simp
  apply le_of_mul_le_mul_right _ pos
  apply (le_div_iff₀' (pow_pos hD _)).mp
  apply ciSup_le
  rintro ⟨r,hr⟩
  apply (le_div_iff₀' (pow_pos hD _)).mpr
  have ht : 0 < r*D := mul_pos hr hD
  refine le_trans ?_ (show (r*D)^n * gain ι (r*D) D ≤ _ from
    (mul_le_mul_of_nonneg_left (bound _) (pow_nonneg ht.le n)).trans (by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => up ht i)))
  rw [scale ι ht.le hD, mul_div_cancel_right₀ _ hD.ne', mul_pow, pow_succ]
  dsimp [F,n]
  exact le_of_eq (by ring)

end Cube

end CubeSec

-- === EllipticRank/Star/Screen/Test.lean ===
section TestSec
local instance (priority := high) loftDecTest {ι : Type} : DecidableEq (Loft ι) := loftDec





open scoped Classical

open scoped RealInnerProductSpace
variable {S ι I : Type} [Fintype ι] [Fintype I] {W : Finset S → ℝ} {p : Rate W}

def Pillar {E : Type} [NormedAddCommGroup E] (d : S → S → ℝ)
    (f : E → S) (w : S) (a : ℝ) : Prop :=
  ∃ g : E → ℝ → S, (∀ x, g x 0 = f x) ∧ g 0 1 = w ∧
    ∀ x t y u, d (g x t) (g y u) ^ 2 = dist x y ^ 2 + (t-u)^2 * a^2

private lemma Pillar.money {f : Box ι → S} {w : S} {a : ℝ}
    (h : Pillar p.d f w a) (ha : 0 < a)
    (s : Finset (Box ι)) (hs : s.Nonempty) :
    W (s.image f) = gwidth (floor s) ∧
    W (insert w (s.image f)) = gwidth (tent s a) := by
  obtain ⟨g,g0,g1,gd⟩ := h
  let σ (x : Loft ι) := g (base x) (x none / a)
  have iso (x y : Loft ι) : p.d (σ x) (σ y) = dist x y := by
    apply (sq_eq_sq₀ (d_nonneg' p ..) dist_nonneg).mp
    rw [gd, loft_dist, ←sub_div, div_pow, div_mul_cancel₀ _ (by positivity)]
  have e : (floor s).image σ = s.image f := by
    simp [floor, Finset.image_image, Function.comp_def, σ, g0]
  constructor
  · rw [←e]
    exact Bose.width_formula p σ iso _ (hs.image _)
  · rw [←Bose.width_formula p σ iso _ (show (tent s a).Nonempty from Finset.insert_nonempty ..),
      tent, Finset.image_insert, e, show σ (pair a 0) = w by simp [σ,ha.ne',g1]]

private lemma pair_dist (x y : Box ι) (a b : ℝ) :
    dist (pair a x) (pair b y)^2 = dist x y ^ 2 + (a-b)^2 :=
  loft_dist ..

omit [Fintype ι] in
private lemma pair_zero : pair (ι:=ι) 0 0 = 0 := by
  ext (_|_) <;> rfl

private lemma pair_norm (x : Box ι) (a : ℝ) :
    ‖pair a x‖^2 = ‖x‖^2 + a^2 := by
  simpa [pair_zero] using pair_dist x 0 a 0

private lemma Pillar.offset {f : Loft ι → S} {w : S} {a : ℝ}
    (h : Pillar p.d f w a) (L : Loft ι ≃ₗᵢ[ℝ] Loft ι) (r : ℝ) :
    Pillar p.d (fun x => f (L (pair r x))) w (Real.sqrt (r^2 + a^2)) := by
  obtain ⟨g,g0,g1,gd⟩ := h
  refine ⟨fun x t => g (L (pair (r-t*r) x)) t, by simp [g0], by simp [g1,pair_zero], ?_⟩
  intro x t y u
  rw [gd, L.dist_map, pair_dist, Real.sq_sqrt (by positivity)]
  ring

private lemma maximize {f : Loft ι → S}
    (hf : ∀ x y, p.d (f x) (f y) = dist x y) (z : S) {K : ℝ} (hK : 1 < K) :
    ∃ L : Loft ι ≃ₗᵢ[ℝ] Loft ι, ∃ r : ℝ, ∀ x : Loft ι,
      p.d (f x) z ^ 2 - K*‖x‖^2 ≤ p.d (f (L (pair r 0))) z ^ 2 - K*r^2 := by
  let d := p.d (f 0) z
  let g (x : Loft ι) := p.d (f x) z ^ 2 - K*‖x‖^2
  have gc : Continuous g := by
    have hl : LipschitzWith 1 (fun x => p.d (f x) z) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← hf, abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add.mpr (d_triangle' p ..),
        by rw [d_comm' p (f x) (f y)]; exact sub_le_iff_le_add.mpr (d_triangle' p ..)⟩
    exact (hl.continuous.pow 2).sub (continuous_const.mul (continuous_norm.pow 2))
  have hd : 0 ≤ d := d_nonneg' p ..
  have kp := sub_pos.mpr hK
  let B := 2*d / (K-1)
  have ho : (0 : Loft ι) ∈ Metric.closedBall 0 B := Metric.mem_closedBall_self (by positivity)
  obtain ⟨y, -, my⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_,ho⟩ gc.continuousOn
  have e : ‖pair (ι:=ι) ‖y‖ 0‖ = ‖y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [pair_norm])
  refine ⟨(ℝ ∙ ((pair ‖y‖ 0) - y))ᗮ.reflection, ‖y‖, ?_⟩
  intro x
  rw [Submodule.reflection_sub e]
  change g x ≤ g y
  rcases le_total ‖x‖ B with hx | hx
  · exact my (by simpa)
  · refine le_trans ?_ (my ho)
    have h : p.d (f x) z ≤ ‖x‖ + d := by simpa [hf] using d_triangle' p (f x) (f 0) z
    dsimp [g]
    rw [norm_zero]
    change _ ≤ d^2 - K*0^2
    linear_combination pow_le_pow_left₀ (d_nonneg' p ..) h 2 +
      ‖x‖ * (div_le_iff₀ kp).mp hx


private lemma still {f : Box ι → S} (hf : ∀ x y, p.d (f x) (f y) = dist x y)
    {z : S} {K : ℝ} (h : ∀ x, p.d (f x) z ^ 2 - p.d (f 0) z ^ 2 ≤ K * ‖x‖ ^ 2) :
    Stationary p f z := by
  have lo (x : Box ι) :
      -(K * ‖x‖ ^ 2) ≤ p.d (f x) z ^ 2 - p.d (f 0) z ^ 2 := by
    have b : Between p.d (f x) (f (-x)) (f 0) (1/2) := by
      simp only [Between, hf, dist_eq_norm, sub_neg_eq_add, sub_zero, zero_add,
        ←two_smul ℝ, norm_smul]
      norm_num; ring
    have hh := pg_cat p ⟨by norm_num, by norm_num⟩ b z
    have hn := h (-x)
    rw [norm_neg] at hn
    linarith only [hh, hn, sq_nonneg (p.d (f x) (f (-x)))]
  refine ⟨hf, fun x => ?_⟩
  have t : Tendsto (fun t => K * ‖t • x‖ ^ 2 / t) sliver (𝓝 0) := by
    have : Tendsto (fun t => K * ‖x‖ ^ 2 * t) sliver (𝓝 0) := by
      have id0 : Tendsto (fun t => t) sliver (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using id0.const_mul (K * ‖x‖ ^ 2)
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (neg_zero (G := ℝ) ▸ t.neg) t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (lo _) (le_of_lt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_le_div_of_nonneg_right (h _) (le_of_lt ht)

variable [Nonempty I]

private lemma detect {f : Box ι → S} {z : S} (hf : Stationary p f z) {w : I → S}
    (free : W (insert z (Finset.univ.image w)) ≤ W (Finset.univ.image w))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (hp : ∀ i, Pillar p.d f (w i) (a i))
    (hd : 0 < p.d (f 0) z) :
    p.d (f 0) z ^ (Fintype.card ι + 1) ≤ ∑ i, a i ^ (Fintype.card ι + 1) := by
  apply Cube.amplification _ hd a ha
  intro r
  let s := Cube.corners ι r
  have hs : s.Nonempty := Cube.corners_ne ..
  let i₀ : I := Classical.arbitrary _
  have money (i) := (hp i).money (ha i) s hs
  unfold Cube.gain
  rw [←(money i₀).1]
  refine le_trans (sub_le_sub_right (hf.width hd rfl s) _) ?_
  refine (free_shadow p (hs.image _) Finset.univ_nonempty w z free).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (· - _) (money i).2

theorem test {ρ : ℝ} (hρ : 1 < ρ)
    (hn : Fintype.card I ≤ ρ ^ (Fintype.card ι + 1))
    {z : S} {w : I → S}
    (free : W (insert z (Finset.univ.image w)) ≤ W (Finset.univ.image w))
    (f : Loft ι → S) (hf : ∀ x y, p.d (f x) (f y) = dist x y)
    {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ i, ∃ a ∈ Set.Ioc (0:ℝ) A, Pillar p.d f (w i) a) :
    p.d (f 0) z ≤ ρ * A := by
  choose a ha hp using hp
  obtain ⟨L,r,m⟩ := maximize hf z (show 1 < ρ^2 from one_lt_pow₀ hρ (by decide))
  let g (x : Box ι) := f (L (pair r x))
  have flat (x y) : p.d (g x) (g y) = dist x y := by
    apply (sq_eq_sq₀ (d_nonneg' p ..) dist_nonneg).mp
    simp [g, hf, pair_dist]
  have stat : Stationary p g z := by
    apply still (K := ρ^2) flat
    intro x
    dsimp [g]
    have h := m (L (pair r x))
    rw [L.norm_map, pair_norm] at h
    linarith only [h]
  let B := Real.sqrt (r^2 + A^2)
  let b (i : I) := Real.sqrt (r^2 + a i^2)
  have hb (i) : 0 < b i := by have := (ha i).1; dsimp [b]; positivity
  have ups (i) : b i ≤ B :=
    Real.sqrt_le_sqrt (by gcongr; exact (ha i).1.le; exact (ha i).2)
  have hρ0 := zero_lt_one.trans hρ
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have detect' : p.d (g 0) z ≤ ρ * B := by
    rcases (d_nonneg' p (g 0) z).eq_or_lt with e | dpos
    · rw [← e]
      positivity
    apply le_of_pow_le_pow_left₀ (n := Fintype.card ι + 1) (by simp) (by positivity)
    refine (detect stat free b hb (fun i => (hp i).offset L r) dpos).trans ?_
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hb i).le (ups i) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
    gcongr
  have d2 := pow_le_pow_left₀ (d_nonneg' p ..) detect' 2
  rw [mul_pow, show B^2 = _ from Real.sq_sqrt (by positivity)] at d2
  have m0 := m 0
  rw [norm_zero] at m0
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
  dsimp [g] at d2
  rw [mul_pow]
  linarith only [m0,d2]


end TestSec

end Conjectures.Bsd.SgCapacityScreenV1.Screen
