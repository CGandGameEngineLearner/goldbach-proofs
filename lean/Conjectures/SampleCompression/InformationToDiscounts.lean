import Mathlib

-- carl-joseph-lee / sub_e40997efdea7fe26f8ea316d40977328 / lean/Conjectures/SampleCompression/WeightedShortExtraction.lean

namespace SCBudgetShortDualI3

open Finset

/-- Separate the convex hull of the deficit vectors from the nonpositive orthant.
The separation argument adapts the finite incidence argument in IncidenceDual. -/
theorem dual {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (g : I → J → ℝ) (c : ℝ)
    (h : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ j, c * (∑ i, w i) ≤ ∑ i, w i * g i j) :
    ∃ q : J → ℝ, (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧ ∀ i, c ≤ ∑ j, q j * g i j := by
  classical
  let D : J → I → ℝ := fun j i => c - g i j
  have inter : ¬ Disjoint (Set.Iic (0 : I → ℝ)) (convexHull ℝ (Set.range D)) := by
    intro hd
    obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact
      (convex_Iic _) isClosed_Iic (convex_convexHull _ _)
      ((Set.finite_range D).isCompact_convexHull ℝ) hd
    have hu0 : 0 < u := by simpa using hu 0 (Set.mem_Iic.mpr le_rfl)
    let w : I → ℝ := fun i => f (Pi.single i 1)
    have hw (i : I) : 0 ≤ w i := by
      by_contra! hi
      let t := u / (-w i)
      have ht : 0 ≤ t := (div_pos hu0 (neg_pos.mpr hi)).le
      have hs : 0 ≤ (Pi.single i 1 : I → ℝ) := by
        intro b
        simp only [Pi.zero_apply, Pi.single_apply]
        split <;> norm_num
      have hb := hu (-(t • Pi.single i 1)) (neg_nonpos.mpr (smul_nonneg ht hs))
      rw [map_neg, map_smul, smul_eq_mul] at hb
      have eq : t * (-w i) = u := div_mul_cancel₀ u (neg_pos.mpr hi).ne'
      rw [mul_neg] at eq
      exact hb.ne eq
    obtain ⟨j,hj⟩ := h w hw
    have pos := (hu0.trans huv).trans (hv (D j) (subset_convexHull ℝ _ (Set.mem_range_self j)))
    have expand : D j = ∑ i, D j i • (Pi.single i 1 : I → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [expand, map_sum] at pos
    have he : (∑ i, f (D j i • (Pi.single i 1 : I → ℝ))) =
        c * (∑ i, w i) - ∑ i, w i * g i j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      change (c - g i j) * w i = _
      ring
    exact (sub_nonpos.mpr hj).not_gt (he ▸ pos)
  obtain ⟨z,hz,hull⟩ := Set.not_disjoint_iff.mp inter
  rw [convexHull_range_eq_exists_affineCombination] at hull
  obtain ⟨R,v,hv,h₁,eq⟩ := hull
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h₁] at eq
  refine ⟨fun j => if j ∈ R then v j else 0, ?_, ?_, ?_⟩
  · intro j
    change 0 ≤ if j ∈ R then v j else 0
    split
    · exact hv _ ‹_›
    · exact le_rfl
  · simpa only [Finset.sum_ite_mem, Finset.univ_inter] using
      (show (∑ j ∈ R, v j) = 1 from h₁)
  · intro i
    have hi := (show z ≤ 0 from hz) i
    rw [← eq, Finset.sum_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul, D, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h₁, one_mul, Pi.zero_apply] at hi
    simpa only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] using sub_nonpos.mp hi

end SCBudgetShortDualI3

/-!
A finite variational test for discounted labeled covering.
X indexes samples, M messages and R predictions. K is the discounted success matrix.
This file is independent of gln and uses only Mathlib.
-/

noncomputable section
namespace SCBudgetInfoI3
open Finset Real
variable {X M R : Type} [Fintype X] [Fintype M] [Fintype R]

def Law (q : M → R → ℝ) : Prop :=
  (∀ t f, 0 ≤ q t f) ∧ ∀ t, ∑ f, q t f = 1

def score (K : X → M → R → ℝ) (q : M → R → ℝ) (s : X) : ℝ :=
  ∑ t, ∑ f, K s t f * q t f

def Cover (K : X → M → R → ℝ) (b : X → ℝ) : Prop :=
  ∃ q, Law q ∧ ∀ s, b s ≤ score K q s

def Dual (K : X → M → R → ℝ) (b : X → ℝ) : Prop :=
  ∀ p : X → ℝ, (∀ s, 0 ≤ p s) → ∀ U : M → ℝ,
    (∀ t f, ∑ s, p s * K s t f ≤ U t) → ∑ s, p s * b s ≤ ∑ t, U t

def Flow (K : X → M → R → ℝ) (r : X → M → R → ℝ) : Prop :=
  (∀ s t f, 0 ≤ r s t f) ∧ (∀ s, ∑ t, ∑ f, r s t f = 1) ∧
    ∀ s t f, 0 < r s t f → 0 < K s t f

def mass (p : X → ℝ) (r : X → M → R → ℝ) (t : M) (f : R) : ℝ :=
  ∑ s, p s * r s t f

def post (p : X → ℝ) (r : X → M → R → ℝ) (t : M) (f : R) : ℝ :=
  mass p r t f / (∑ j, mass p r t j)

def value (K : X → M → R → ℝ) (b p : X → ℝ)
    (r : X → M → R → ℝ) (q : M → R → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ f, (p s * r s t f) *
    (log (K s t f / (b s * r s t f)) + log (q t f))

/-- No choice of decoder remains in this test. Zero mass terms contribute zero. -/
def Info (K : X → M → R → ℝ) (b : X → ℝ) : Prop :=
  ∀ p : X → ℝ, (∀ s, 0 ≤ p s) →
    ∃ r, Flow K r ∧ 0 ≤ value K b p r (post p r)

lemma sum_swap (g : X → M → R → ℝ) :
    (∑ s, ∑ t, ∑ f, g s t f) = ∑ t, ∑ f, ∑ s, g s t f := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype M] in
lemma post_props {p : X → ℝ} {r : X → M → R → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hr : ∀ s t f, 0 ≤ r s t f) (t : M) :
    (∀ f, 0 ≤ post p r t f) ∧ (∑ f, post p r t f) ≤ 1 ∧
      ∀ f, 0 < mass p r t f → 0 < post p r t f := by
  have h (f) : 0 ≤ mass p r t f := sum_nonneg fun s _ => mul_nonneg (hp s) (hr s t f)
  have h0 : 0 ≤ ∑ f, mass p r t f := sum_nonneg fun f _ => h f
  refine ⟨fun f => div_nonneg (h f) h0, ?_, ?_⟩
  · unfold post
    rw [← sum_div]
    rcases h0.eq_or_lt with he|he
    · rw [← he]; norm_num
    · rw [div_self he.ne']
  · exact fun f hf => div_pos hf (hf.trans_le (single_le_sum (fun i _ => h i) (mem_univ f)))

lemma gibbs {a q : R → ℝ} (ha : ∀ f, 0 ≤ a f) (hq : ∀ f, 0 ≤ q f)
    (hs : ∑ f, q f = 1) (hsup : ∀ f, 0 < a f → 0 < q f) :
    (∑ f, a f * log (q f)) ≤ ∑ f, a f * log (a f / ∑ j, a j) := by
  let A := ∑ j, a j
  have hA : 0 ≤ A := sum_nonneg fun f _ => ha f
  rw [← sub_nonpos, ← sum_sub_distrib]
  calc
    _ ≤ ∑ f, (A * q f - a f) := by
      refine sum_le_sum fun f _ => ?_
      rcases (ha f).eq_or_lt with h|h
      · simpa [← h] using mul_nonneg hA (hq f)
      have h' := hsup f h
      have hA' : 0 < A := h.trans_le (single_le_sum (fun j _ => ha j) (mem_univ f))
      have h'' : 0 < a f / A := div_pos h hA'
      rw [← mul_sub, ← log_div h'.ne' h''.ne']
      refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h' h'')) h.le).trans ?_
      change a f * (q f / (a f / A) - 1) ≤ _
      apply le_of_eq
      field_simp
    _ = 0 := by rw [sum_sub_distrib, ← mul_sum, hs, mul_one, sub_self]

lemma improve {p : X → ℝ} {r K : X → M → R → ℝ} {q : M → R → ℝ} (b : X → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hr : Flow K r) (hq : Law q)
    (hsup : ∀ s t f, 0 < r s t f → 0 < q t f) :
    value K b p r q ≤ value K b p r (post p r) := by
  unfold value
  simp only [mul_add, sum_add_distrib]
  apply add_le_add le_rfl
  rw [sum_swap, sum_swap (fun s t f => p s * r s t f * log (post p r t f))]
  simp only [← sum_mul]
  refine sum_le_sum fun t _ => ?_
  have h (f) : 0 ≤ mass p r t f :=
    sum_nonneg fun s _ => mul_nonneg (hp s) (hr.1 s t f)
  apply gibbs h (hq.1 t) (hq.2 t)
  intro f hf
  by_contra! h'
  apply hf.not_ge
  apply sum_nonpos
  intro s _
  exact mul_nonpos_of_nonneg_of_nonpos (hp s) (le_of_not_gt fun e => (hsup s t f e).not_ge h')

theorem cover_info {K : X → M → R → ℝ} {b : X → ℝ}
    (hK : ∀ s t f, 0 ≤ K s t f) (hb : ∀ s, 0 < b s) (hc : Cover K b) : Info K b := by
  obtain ⟨q,hq,hcover⟩ := hc
  intro p hp
  have hpos (s) := (hb s).trans_le (hcover s)
  let r (s : X) (t : M) (f : R) := K s t f * q t f / score K q s
  have h0 (s t f) : 0 ≤ r s t f :=
    div_nonneg (mul_nonneg (hK s t f) (hq.1 t f)) (hpos s).le
  have h1 (s) : ∑ t, ∑ f, r s t f = 1 := by
    simp only [r, ← sum_div]
    exact div_self (hpos s).ne'
  have hs (s t f) (h : 0 < r s t f) : 0 < K s t f ∧ 0 < q t f := by
    rcases (hK s t f).eq_or_lt with hk | hk
    · simp [r, ← hk] at h
    rcases (hq.1 t f).eq_or_lt with hf | hf
    · simp [r, ← hf] at h
    exact ⟨hk, hf⟩
  have hr : Flow K r := ⟨h0, h1, fun s t f h => (hs s t f h).1⟩
  refine ⟨r, hr, le_trans ?_ (improve b hp hr hq (fun s t f h => (hs s t f h).2))⟩
  refine sum_nonneg fun s _ => sum_nonneg fun t _ => sum_nonneg fun f _ => ?_
  rcases (h0 s t f).eq_or_lt with hr0|hr0
  · rw [← hr0]; simp
  obtain ⟨hk,hf⟩ := hs s t f hr0
  apply mul_nonneg (mul_nonneg (hp s) hr0.le)
  rw [← log_mul (div_pos hk (mul_pos (hb s) hr0)).ne' hf.ne']
  apply log_nonneg
  have he : K s t f / (b s * r s t f) * q t f = score K q s / b s := by
    dsimp [r]
    have := hpos s
    have := hb s
    field_simp
  rw [he]
  exact (one_le_div (hb s)).mpr (hcover s)

/-- A weighted log comparison, including cells of zero mass. -/
lemma cell_bound {a b k r q : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hk : 0 ≤ k) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hs : 0 < a*b*r → 0 < k ∧ 0 < q) :
    a*b*r * (log (k / (b*r)) + log q) ≤ a*k*q - a*b*r := by
  rcases (mul_nonneg (mul_nonneg ha hb.le) hr).eq_or_lt with h|h
  · rw [← h, zero_mul, sub_zero]
    exact mul_nonneg (mul_nonneg ha hk) hq
  obtain ⟨hk',hq'⟩ := hs h
  have hr' : 0 < r := by
    exact hr.lt_of_ne fun e => by simp [← e] at h
  have hx := div_pos hk' (mul_pos hb hr')
  rw [← log_mul hx.ne' hq'.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (mul_pos hx hq')) h.le).trans ?_
  apply le_of_eq
  field_simp

theorem info_dual [Nonempty R] {K : X → M → R → ℝ} {b : X → ℝ}
    (hK : ∀ s t f, 0 ≤ K s t f) (hb : ∀ s, 0 < b s) (hi : Info K b) : Dual K b := by
  intro a ha U hU
  let p (s : X) := a s * b s
  have hp (s) : 0 ≤ p s := mul_nonneg (ha s) (hb s).le
  obtain ⟨r,hr,hval⟩ := hi p hp
  let q := post p r
  have hq (t) := post_props hp hr.1 t
  have hn (t) : 0 ≤ U t := by
    obtain ⟨f⟩ := ‹Nonempty R›
    exact (sum_nonneg fun s _ => mul_nonneg (ha s) (hK s t f)).trans (hU t f)
  have upper : (∑ s, ∑ t, ∑ f, a s * K s t f * q t f) ≤ ∑ t, U t := by
    rw [sum_swap]
    refine sum_le_sum fun t _ => ?_
    calc
      _ ≤ ∑ f, U t * q t f := by
        refine sum_le_sum fun f _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hU t f) ((hq t).1 f)
      _ ≤ U t := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (hn t) (hq t).2.1
  have norm : (∑ s, ∑ t, ∑ f, p s * r s t f) = ∑ s, a s * b s := by
    simp only [← mul_sum, hr.2.1, mul_one, p]
  have h : value K b p r q ≤ ∑ s, ∑ t, ∑ f,
      (a s * K s t f * q t f - p s * r s t f) := by
    refine sum_le_sum fun s _ => sum_le_sum fun t _ => sum_le_sum fun f _ => ?_
    apply cell_bound (ha s) (hb s) (hK s t f) (hr.1 s t f) ((hq t).1 f)
    intro h
    have hr' : 0 < r s t f := by
      exact (hr.1 s t f).lt_of_ne fun e => by simp [← e] at h
    have hm : 0 < mass p r t f := lt_of_lt_of_le h
      (single_le_sum (f := fun i => p i * r i t f)
        (fun i _ => mul_nonneg (hp i) (hr.1 i t f)) (mem_univ s))
    exact ⟨hr.2.2 s t f hr', (hq t).2.2 f hm⟩
  simp only [sum_sub_distrib, norm] at h
  exact (sub_nonneg.mp (hval.trans h)).trans upper


end SCBudgetInfoI3
end

/-! The only upstream theorem used here is Carl's finite separation lemma from the desk. -/
noncomputable section
open Finset
namespace SCBudgetInfoI3
variable {X M R : Type} [Fintype X] [Fintype M] [Fintype R] [Nonempty R]

theorem dual_cover {K : X → M → R → ℝ} {b : X → ℝ} (hd : Dual K b) :
    Cover K b := by
  classical
  let g (s : X) (D : M → R) := (∑ t, K s t (D t)) - b s
  have ht (p : X → ℝ) (hp : ∀ s, 0 ≤ p s) :
      ∃ D, 0 * (∑ s, p s) ≤ ∑ s, p s * g s D := by
    choose D _ hD using fun t : M =>
      exists_max_image (univ : Finset R) (fun f => ∑ s, p s * K s t f) univ_nonempty
    have h := hd p hp (fun t => ∑ s, p s * K s t (D t)) (fun t f => hD t f (mem_univ f))
    refine ⟨D, ?_⟩
    simp only [g, mul_sub, mul_sum, sum_sub_distrib, zero_mul, sum_const_zero]
    rw [sum_comm]
    exact sub_nonneg.mpr h
  obtain ⟨w,hw,hw1,h⟩ := SCBudgetShortDualI3.dual g 0 ht
  let q (t : M) (f : R) := ∑ D : M → R, if D t = f then w D else 0
  have hq : Law q := by
    constructor
    · intro t f
      exact sum_nonneg fun D _ => by split <;> simp [hw D]
    · intro t
      unfold q
      rw [sum_comm]
      simpa using hw1
  refine ⟨q,hq,fun s => ?_⟩
  have e := h s
  simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul] at e
  refine (sub_nonneg.mp e).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  unfold score
  refine sum_le_sum fun t _ => le_of_eq ?_
  simp only [q, mul_sum]
  rw [sum_comm (s := (univ : Finset R))]
  apply sum_congr rfl
  intro D _
  simp [mul_ite, mul_comm]

theorem cover_iff_info {K : X → M → R → ℝ} {b : X → ℝ}
    (hK : ∀ s t f, 0 ≤ K s t f) (hb : ∀ s, 0 < b s) :
    Cover K b ↔ Info K b :=
  ⟨cover_info hK hb, fun hi => dual_cover (info_dual hK hb hi)⟩

/-- Messages and predictions may be restricted by any success relation.
    Choosing A(s,t,f) := (t ⊆ s ∧ f fits s) gives the labeled version.
    The target exponent can also depend on the sample as in PW2. -/
theorem discounted_iff_info (A : X → M → R → Prop) [∀ s t f, Decidable (A s t f)]
    (cost : M → ℕ) (budget : X → ℕ) (z : ℝ) (hz : 0 < z) :
    let K := fun s t f => if A s t f then z ^ cost t else 0
    let b := fun s => z ^ budget s
    Cover K b ↔ Info K b := by
  apply cover_iff_info
  · intro s t f
    split <;> positivity
  · intro s
    exact pow_pos hz _

end SCBudgetInfoI3
end

/-! Entropy form with a variable integer budget for each sample.
    The two finite conditional entropies are written as sums of log probabilities.
    A general nonnegative p scales all terms by the same total mass. -/
noncomputable section
open Finset Real
namespace SCBudgetInfoI3
variable {X M R : Type} [Fintype X] [Fintype M] [Fintype R]

def mean (p : X → ℝ) (r g : X → M → R → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ f, p s * r s t f * g s t f

def jointGivenSample (p : X → ℝ) (r : X → M → R → ℝ) : ℝ :=
  mean p r fun s t f => - log (r s t f)

def predGivenMessage (p : X → ℝ) (r : X → M → R → ℝ) : ℝ :=
  mean p r fun _ t f => - log (post p r t f)

def slack (p : X → ℝ) (r : X → M → R → ℝ) (cost : M → ℕ) (budget : X → ℕ) : ℝ :=
  mean p r fun s t _ => (budget s : ℝ) - (cost t : ℝ)

variable (A : X → M → R → Prop) [∀ s t f, Decidable (A s t f)]
  (cost : M → ℕ) (budget : X → ℕ) (z : ℝ)

def success (s : X) (t : M) (f : R) := if A s t f then z ^ cost t else (0 : ℝ)

def Legal (r : X → M → R → ℝ) : Prop :=
  (∀ s t f, 0 ≤ r s t f) ∧ (∀ s, ∑ t, ∑ f, r s t f = 1) ∧
    ∀ s t f, 0 < r s t f → A s t f

theorem split_value (hz : 0 < z) (p : X → ℝ) (r : X → M → R → ℝ) (hr : Legal A r) :
    value (success A cost z) (fun s => z ^ budget s) p r (post p r) =
      jointGivenSample p r - predGivenMessage p r + (-log z) * slack p r cost budget := by
  unfold value jointGivenSample predGivenMessage slack mean
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => sum_congr rfl fun f _ => ?_
  rcases (hr.1 s t f).eq_or_lt with h|h
  · simp [← h]
  rw [success, ite_eq_left (hr.2.2 s t f h),
    log_div (pow_pos hz _).ne' (mul_pos (pow_pos hz _) h).ne',
    log_mul (pow_pos hz _).ne' h.ne', log_pow, log_pow]
  ring

/-- The entropy and length formulation of the fixed-discount covering test. -/
theorem cover_iff_entropy [Nonempty R] (hz : 0 < z) :
    Cover (success A cost z) (fun s => z ^ budget s) ↔
      ∀ p : X → ℝ, (∀ s, 0 ≤ p s) → ∃ r, Legal A r ∧
        predGivenMessage p r ≤ jointGivenSample p r + (-log z) * slack p r cost budget := by
  have hk : ∀ s t f, 0 ≤ success A cost z s t f := by
    intro s t f
    unfold success
    split <;> positivity
  have hleg (r : X → M → R → ℝ) : Flow (success A cost z) r ↔ Legal A r := by
    have h (s t f) : 0 < success A cost z s t f ↔ A s t f := by
      unfold success
      split
      · exact iff_of_true (pow_pos hz _) (by assumption)
      · simp [*]
    simp only [Flow, Legal, h]
  rw [cover_iff_info hk (fun s => pow_pos hz (budget s))]
  unfold Info
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  apply exists_congr
  intro r
  rw [hleg]
  apply and_congr_right
  intro hr
  rw [split_value A cost budget z hz p r hr]
  constructor <;> intro h <;> linarith

end SCBudgetInfoI3
end

noncomputable section
open scoped Classical
open Finset Real
namespace SCBudgetInfoI3.Labeled
variable {X : Type} [Fintype X]

abbrev Msg (X : Type) := Finset (X × Bool)
abbrev Samples (H : Set (X → Bool)) :=
  {S : Msg X // ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b}

def accept (H : Set (X → Bool)) (S : Samples H) (T : Msg X) (f : X → Bool) : Prop :=
  T ⊆ S.1 ∧ ∀ x b, (x,b) ∈ S.1 → f x = b

def deskCover (H : Set (X → Bool)) (k : ℕ) (z : ℝ) : Prop :=
  ∃ q : Finset (X × Bool) → (X → Bool) → ℝ,
    (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1) ∧
    ∀ S : Msg X, (∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b) →
      z^k ≤ ∑ T ∈ S.powerset, z^T.card *
        (∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)

theorem score_eq (H : Set (X → Bool)) (z : ℝ) (S : Samples H)
    (q : Msg X → (X → Bool) → ℝ) :
    score (success (accept H) Finset.card z) q S =
    ∑ T ∈ S.1.powerset, z^T.card *
      (∑ f : X → Bool, if (∀ x b, (x,b) ∈ S.1 → f x = b) then q T f else 0) := by
  unfold score
  symm
  refine sum_congr rfl (g := fun T => ∑ f, success (accept H) Finset.card z S T f * q T f) ?_
    |>.trans (sum_subset (subset_univ _) ?_)
  · intro T hT
    have h := mem_powerset.mp hT
    simp only [success, accept, h, true_and, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  · intro T _ hT
    have h : ¬ T ⊆ S.1 := fun e => hT (mem_powerset.mpr e)
    simp [success, accept, h]

theorem desk_iff_entropy (H : Set (X → Bool)) (k : ℕ) (z : ℝ) (hz : 0 < z) :
    deskCover H k z ↔
      ∀ p : Samples H → ℝ, (∀ s, 0 ≤ p s) → ∃ r, Legal (accept H) r ∧
        predGivenMessage p r ≤ jointGivenSample p r +
          (-log z) * slack p r Finset.card (fun _ => k) := by
  rw [← cover_iff_entropy (accept H) Finset.card (fun _ => k) z hz]
  constructor
  · rintro ⟨q, hn,hs,h⟩
    refine ⟨q, ⟨hn,hs⟩, fun S => ?_⟩
    rw [score_eq]
    exact h S.1 S.2
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq.1,hq.2,fun S hS => ?_⟩
    have e := h ⟨S,hS⟩
    rw [score_eq] at e
    exact e

end SCBudgetInfoI3.Labeled
end

theorem Conjectures.SampleCompression.InformationToDiscounts : (by
  classical
  exact ∀ (Y : Type) [Fintype Y] (H : Set (Y → Bool)) (k : ℕ),
    let X := {S : Finset (Y × Bool) // ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b}
    let M := Finset (Y × Bool)
    let R := Y → Bool
    let A (s : X) (t : M) (f : R) := t ⊆ s.1 ∧ ∀ x b, (x,b) ∈ s.1 → f x = b
    let cost (t : M) := t.card
    let budget (_ : X) := k
    let cover (z : ℝ) : Prop := ∃ q : Finset (Y × Bool) → (Y → Bool) → ℝ,
      (∀ T f, 0 ≤ q T f) ∧ (∀ T, ∑ f, q T f = 1) ∧
      ∀ S : Finset (Y × Bool), (∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b) →
        z^k ≤ ∑ T ∈ S.powerset, z^T.card *
          (∑ f : Y → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)
    let legal (r : X → M → R → ℝ) : Prop :=
      (∀ s t f, 0 ≤ r s t f) ∧ (∀ s, ∑ t, ∑ f, r s t f = 1) ∧
      ∀ s t f, 0 < r s t f → A s t f
    let test : Prop := ∀ p : X → ℝ, (∀ s, 0 ≤ p s) → ∃ r, legal r ∧
      let mass (t : M) (f : R) := ∑ s, p s * r s t f
      let post (t : M) (f : R) := mass t f / ∑ j, mass t j
      let avg (g : X → M → R → ℝ) := ∑ s, ∑ t, ∑ f, p s * r s t f * g s t f
      let h₁ := avg fun s t f => -Real.log (r s t f)
      let h₂ := avg fun _ t f => -Real.log (post t f)
      let slack := avg fun s t _ => (budget s : ℝ) - (cost t : ℝ)
      h₂ ≤ h₁ ∧ 0 ≤ slack
    test → ∀ z : ℝ, 0 < z → z < 1 → cover z) := by
  intro X _ H k
  dsimp only
  intro ht z hz hz'
  apply (SCBudgetInfoI3.Labeled.desk_iff_entropy H k z hz).mpr
  intro p hp
  obtain ⟨r,hr,h1,h2⟩ := ht p hp
  exact ⟨r, hr, h1.trans (le_add_of_nonneg_right
    (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hz.le hz'.le)) h2))⟩
