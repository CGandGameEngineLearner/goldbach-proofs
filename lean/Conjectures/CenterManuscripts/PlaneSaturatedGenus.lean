import Mathlib
import Conjectures.CenterManuscripts.PlaneSingularBudget

/-!
# Saturated plane genus and rational parametrization

Motivation from Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over
the Rationals, section 5 at revision 6a1c1f1dbf. The result is classical.
This proof uses the approved CMSingularBudget.dimV and .bound associated
with L-center-manuscripts-plane-singular-budget. The higher order jets
and the rationality proof below use only elementary dimension estimates.
-/
namespace PlaneInter
open MvPolynomial Module
noncomputable section
variable {K : Type} [Field K]

abbrev Ring2 (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Space (K : Type) [Field K] (n : ℕ) := restrictTotalDegree (Fin 2) K n

theorem twice_rank (K : Type) [Field K] (n : ℕ) :
    finrank K (Space K n) * 2 = (n+1)*(n+2) := by
  rw [mul_comm, mul_comm (n+1)]
  exact CMSingularBudget.dimV K n

variable {e k n : ℕ} {f g : Ring2 K}

theorem small (u : Space K n) : u.val.totalDegree ≤ n :=
  (mem_restrictTotalDegree _ _ _).mp u.property

def shiftMul (f : Ring2 K) (h : f.totalDegree+n ≤ k) :
    Space K n →ₗ[K] Space K k where
  toFun u := ⟨f * u.val, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul _ _).trans ((Nat.add_le_add_left (small u) _).trans h))⟩
  map_add' u v := Subtype.ext (mul_add f u.val v.val)
  map_smul' a u := Subtype.ext (mul_smul_comm a f u.val)

variable {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem bound (hp : Prime f) (he : g.totalDegree ≤ e) (hfg : ¬ f ∣ g)
    (A : Ring2 K →ₗ[K] W) (hA : Function.Surjective A)
    (h₁ : ∀ p, A (f*p) = 0) (h₂ : ∀ p, A (g*p) = 0) :
    finrank K W ≤ f.totalDegree * e := by
  apply le_trans _ (Nat.mul_le_mul_left _ he)
  apply CMSingularBudget.bound hp hfg A hA
  intro a b
  rw [map_sub, h₁, h₂, sub_zero]

abbrev Pt (K : Type) := Fin 2 → K

def values (s : Finset (Pt K)) : Ring2 K →ₗ[K] (s → K) :=
  LinearMap.pi fun x => (aeval x.val).toLinearMap

end
end PlaneInter

/-!
Taylor coefficients in every characteristic. A jet of index n stores all
terms through degree n. Its dimension is (n+1)(n+2)/2.
-/

namespace PlaneInter
open MvPolynomial Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {x : Pt K} {p q : Ring2 K} {m n : ℕ}

def origin (x : Pt K) : Ring2 K →ₐ[K] Ring2 K :=
  aeval fun i => X i + C (x i)

theorem shift_back (x : Pt K) (p : Ring2 K) : origin x (origin (-x) p) = p := by
  have h : (origin x).comp (origin (-x)) = AlgHom.id K (Ring2 K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [origin]
  exact DFunLike.congr_fun h p

theorem center_coeff (x : Pt K) (p : Ring2 K) :
    (origin x p).coeff 0 = aeval x p := by
  have h : constantCoeff.comp (origin x).toRingHom = (aeval x).toRingHom := by
    apply ringHom_ext
    · intro r
      simp [origin]
    · intro i
      simp [origin]
  rw [← constantCoeff_eq]
  exact DFunLike.congr_fun h p

def deep (p : Ring2 K) (n : ℕ) : Prop :=
  ∀ i : Fin 2 →₀ ℕ, Finsupp.degree i < n → p.coeff i = 0

def vanish (p : Ring2 K) (x : Pt K) (n : ℕ) : Prop := deep (origin x p) n

theorem deep.mul (hp : deep p m) (hq : deep q n) : deep (p*q) (m+n) := by
  intro i hi
  rw [coeff_mul]
  apply sum_eq_zero
  intro z hz
  rw [← HasAntidiagonal.mem_antidiagonal.mp hz, map_add] at hi
  by_cases h : Finsupp.degree z.1 < m
  · rw [hp _ h, zero_mul]
  rw [hq _ (by omega), mul_zero]

theorem vanish_one : vanish p x 1 ↔ aeval x p = 0 := by
  constructor
  · intro h
    rw [← center_coeff]
    exact h _ (by simp)
  intro h i hi
  have he := (Finsupp.degree_eq_zero_iff i).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
  rwa [he, center_coeff]

theorem vanish_pow (h : aeval x p = 0) (n : ℕ) : vanish (p^n) x n := by
  induction n with
  | zero => exact fun _ hh => (Nat.not_lt_zero _ hh).elim
  | succ n ih =>
    unfold vanish at *
    rw [pow_succ, map_mul]
    exact ih.mul (vanish_one.mpr h)

theorem vanish_dvd (hp : vanish p x m) (h : p ∣ q) : vanish q x m := by
  obtain ⟨r,rfl⟩ := h
  unfold vanish at *
  rw [map_mul]
  exact hp.mul (show deep (origin x r) 0 from fun _ hi => (Nat.not_lt_zero _ hi).elim)


def window (K : Type) [Field K] (n : ℕ) : Ring2 K →ₗ[K] Ring2 K :=
  ∑ i ∈ Finset.range (n+1), homogeneousComponent i

theorem window_coeff (i : Fin 2 →₀ ℕ) (p : Ring2 K) :
    (window K n p).coeff i = if Finsupp.degree i ≤ n then p.coeff i else 0 := by
  rw [window, LinearMap.sum_apply, coeff_sum]
  simp [coeff_homogeneousComponent]

theorem window_mem (n : ℕ) (p : Ring2 K) : window K n p ∈ Space K n := by
  rw [Space, mem_restrictTotalDegree, totalDegree, Finset.sup_le_iff]
  intro i hi
  rw [mem_support_iff, window_coeff] at hi
  change Finsupp.degree i ≤ n
  exact le_of_not_gt fun h => hi (ite_eq_right (not_le_of_gt h))

theorem window_eq (v : Space K n) : window K n v.val = v.val := by
  apply MvPolynomial.ext
  intro i
  rw [window_coeff]
  by_cases h : Finsupp.degree i ≤ n
  · exact ite_eq_left h
  have hz : v.val.coeff i = 0 := by
    by_contra hh
    exact h ((le_totalDegree (mem_support_iff.mpr hh)).trans (small v))
  simp [hz]

def atPoint (x : Pt K) (n : ℕ) : Ring2 K →ₗ[K] Space K n :=
  ((window K n).codRestrict _ (window_mem n)).comp (origin x).toLinearMap

theorem atPoint_val (p : Ring2 K) (x : Pt K) (n : ℕ) :
    (atPoint x n p).val = window K n (origin x p) := rfl

theorem atPoint_zero : atPoint x n p = 0 ↔ vanish p x (n+1) := by
  constructor
  · intro h i hi
    have he : window K n (origin x p) = 0 := congrArg Subtype.val h
    have hw := window_coeff (n := n) i (origin x p)
    rw [he, ite_eq_left (Nat.le_of_lt_succ hi)] at hw
    exact hw.symm
  intro h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro i
  rw [atPoint_val, window_coeff]
  split_ifs with e
  · exact h i (Nat.lt_succ_of_le e)
  rfl

theorem discard (p : Ring2 K) (n : ℕ) : deep (p - window K n p) (n+1) := by
  intro i hi
  rw [coeff_sub, window_coeff, ite_eq_left (Nat.le_of_lt_succ hi), sub_self]


/-- When f has order at least m+1 the product jet through degree m+n+1
depends on the jet of the other factor only through degree n. -/
def timesJet (f : Ring2 K) (x : Pt K) (m n : ℕ) : Space K n →ₗ[K] Space K (m+n+1) :=
  ((window K (m+n+1)).codRestrict _ (window_mem _)).comp
    ((LinearMap.mul K (Ring2 K) (origin x f)).comp (Space K n).subtype)

theorem window_zero (h : deep p (n+1)) : window K n p = 0 := by
  apply MvPolynomial.ext
  intro i
  rw [window_coeff]
  split_ifs with e
  · exact h i (Nat.lt_succ_of_le e)
  rfl

theorem timesJet_mul (hp : vanish p x (m+1)) (q : Ring2 K) (n : ℕ) :
    atPoint x (m+n+1) (p*q) = timesJet p x m n (atPoint x n q) := by
  apply Subtype.ext
  change window K (m+n+1) (origin x (p*q)) =
    window K (m+n+1) (origin x p * window K n (origin x q))
  rw [map_mul, ← sub_eq_zero, ← map_sub, ← mul_sub]
  apply window_zero
  have h := deep.mul hp (discard (origin x q) n)
  rwa [show m+1+(n+1) = m+n+1+1 by omega] at h

theorem jet_lift (x : Pt K) (n : ℕ) (z : Space K n) :
    atPoint x n (origin (-x) z.val) = z := by
  apply Subtype.ext
  rw [atPoint_val, shift_back, window_eq]


section Joint
variable {ι : Type} [Fintype ι] (z : ι → Pt K)

private theorem selector (hz : Function.Injective z) (i : ι) :
    ∃ p : Ring2 K, aeval (z i) p = 1 ∧ ∀ j, i ≠ j → aeval (z j) p = 0 := by
  have basic (j : ι) :
      ∃ p : Ring2 K, aeval (z i) p = 1 ∧ (i ≠ j → aeval (z j) p = 0) := by
    by_cases e : i = j
    · exact ⟨1, map_one _, fun h => (h e).elim⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (hz.ne e)
    exact ⟨C (z i k - z j k)⁻¹ * (X k - C (z j k)),
      by simp [sub_ne_zero.mpr hk], by simp⟩
  choose q hq hq' using basic
  refine ⟨∏ j, q j, ?_, fun j h => ?_⟩
  · rw [map_prod]; exact prod_eq_one fun _ _ => hq _
  rw [map_prod]
  exact prod_eq_zero (mem_univ j) (hq' j h)

theorem vanish_mono (hp : vanish p x m) (h : n ≤ m) : vanish p x n :=
  fun i hi => hp i (hi.trans_le h)

/-- A polynomial selector can be flattened at all marked points. -/
private theorem patch_one (hz : Function.Injective z) (r : ι → ℕ) (i : ι)
    (v : Space K (r i)) :
    ∃ p : Ring2 K, atPoint (z i) (r i) p = v ∧
      ∀ j, i ≠ j → atPoint (z j) (r j) p = 0 := by
  obtain ⟨q,hq,hq'⟩ := selector z hz i
  let N := univ.sup fun j => r j + 1
  have hN (j : ι) : r j + 1 ≤ N := le_sup (f := fun k => r k + 1) (mem_univ j)
  let u := 1 - q^N
  let g := origin (-(z i)) v.val
  refine ⟨(1-u^N)*g, ?_, fun j hij => ?_⟩
  · have hu : aeval (z i) u = 0 := by unfold u; rw [map_sub, map_one, map_pow, hq, one_pow, sub_self]
    have h := vanish_dvd (vanish_mono (vanish_pow hu N) (hN i)) (dvd_mul_right _ g)
    rw [sub_mul, one_mul, map_sub, atPoint_zero.mpr h, sub_zero]
    exact jet_lift _ _ _
  apply atPoint_zero.mpr
  have hd : q^N ∣ 1-u^N := by
    simpa [u] using sub_dvd_pow_sub_pow (1 : Ring2 K) u N
  exact vanish_dvd (vanish_mono (vanish_pow (hq' j hij) N) (hN j))
    (hd.trans (dvd_mul_right _ _))

abbrev Pool (K : Type) [Field K] (r : ι → ℕ) := ∀ i, Space K (r i)

def recordJets (r : ι → ℕ) : Ring2 K →ₗ[K] Pool K r :=
  LinearMap.pi fun i => atPoint (z i) (r i)

theorem record_onto (hz : Function.Injective z) (r : ι → ℕ) :
    Function.Surjective (recordJets z r) := by
  intro v
  choose p hp hp' using fun i => patch_one z hz r i (v i)
  refine ⟨∑ i, p i, ?_⟩
  funext j
  change atPoint (z j) (r j) (∑ i, p i) = v j
  rw [map_sum, sum_eq_single j]
  · exact hp j
  · exact fun i _ hij => hp' i j hij
  · simp

end Joint
end
end PlaneInter

/-!
The local intersection estimate by truncated jets. At a point where the two
orders are at least m+1 and n+1, test terms up to degree m+n+1. Multiplication
by the equations consumes at most the dimensions through n and m. The rank
left over is at least (m+1)(n+1).
-/
namespace PlaneInter
open MvPolynomial Module
noncomputable section
variable {K ι : Type} [Field K]

private def act (p : Ring2 K) (z : ι → Pt K) (a b r : ι → ℕ)
    (hr : ∀ i, r i = a i + b i + 1) : Pool K b →ₗ[K] Pool K r :=
  LinearMap.pi fun i => by
    change Pool K b →ₗ[K] Space K (r i)
    rw [hr i]
    exact (timesJet p (z i) (a i) (b i)).comp (LinearMap.proj i)

private theorem act_apply {p : Ring2 K} (z : ι → Pt K) (a b r : ι → ℕ)
    (hr : ∀ i, r i = a i + b i + 1) (hp : ∀ i, vanish p (z i) (a i + 1))
    (q : Ring2 K) :
    recordJets z r (p*q) = act p z a b r hr (recordJets z b q) := by
  have he : r = fun i => a i + b i + 1 := funext hr
  subst r
  funext i
  exact timesJet_mul (hp i) q (b i)

theorem rank_loss (K : Type) [Field K] (m n : ℕ) :
    finrank K (Space K (m+n+1)) =
      finrank K (Space K m) + finrank K (Space K n) + (m+1)*(n+1) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  simp only [add_mul, twice_rank]
  ring

variable [Fintype ι]

private theorem rank_joint (K : Type) [Field K] (a b : ι → ℕ) :
    finrank K (Pool K fun i => a i + b i + 1) =
      finrank K (Pool K b × Pool K a) + ∑ i, (a i + 1)*(b i + 1) := by
  rw [finrank_prod]
  simp only [Pool, finrank_pi_fintype, rank_loss, Finset.sum_add_distrib]
  ac_rfl


/-- Affine Bézout with lower bounds on the two orders at each point. The
orders may differ from one point to the next, over a field of any characteristic. -/
theorem intersection_orders {p q : Ring2 K} {e : ℕ} (hp : Prime p)
    (hq : q.totalDegree ≤ e) (hpq : ¬ p ∣ q) (z : ι → Pt K) (hz : Function.Injective z)
    (a b : ι → ℕ) (hv : ∀ i, vanish p (z i) (a i + 1))
    (hw : ∀ i, vanish q (z i) (b i + 1)) :
    ∑ i, (a i + 1) * (b i + 1) ≤ p.totalDegree * e := by
  let r := fun i => a i + b i + 1
  have h1 (i) : r i = a i + b i + 1 := rfl
  have h2 (i) : r i = b i + a i + 1 := by rw [h1, add_comm (a i)]
  let T := (act p z a b r h1).coprod (act q z b a r h2)
  let U := LinearMap.range T
  let A := U.mkQ.comp (recordJets z r)
  have hA : Function.Surjective A :=
    U.mkQ_surjective.comp (record_onto z hz r)
  have hj (v) : A (p*v) = 0 := by
    rw [show A (p*v) = U.mkQ (recordJets z r (p*v)) from rfl,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨(recordJets z b v, 0), ?_⟩
    rw [act_apply z a b r h1 hv]
    simp [T]
  have hk (v) : A (q*v) = 0 := by
    rw [show A (q*v) = U.mkQ (recordJets z r (q*v)) from rfl,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨(0, recordJets z a v), ?_⟩
    rw [act_apply z b a r h2 hw]
    simp [T]
  have hcap := bound hp hq hpq A hA hj hk
  have hr := U.finrank_quotient_add_finrank
  have hu : finrank K U ≤ finrank K (Pool K b × Pool K a) := T.finrank_range_le
  have hr' : finrank K (Pool K r) = _ := rank_joint K a b
  omega


variable {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- A system of homogeneous linear constraints has a solution off the
principal ideal once the number of constraints fits the Hilbert function. -/
theorem avoid_multiple {p : Ring2 K} (hne : p ≠ 0) (k : ℕ) (A : Ring2 K →ₗ[K] W)
    (cost : finrank K W + finrank K (Space K k) <
      finrank K (Space K (p.totalDegree+k))) :
    ∃ q : Ring2 K, q.totalDegree ≤ p.totalDegree+k ∧ ¬ p ∣ q ∧ A q = 0 := by
  let B := A.comp (Space K (p.totalDegree+k)).subtype
  let T : Space K k →ₗ[K] Space K (p.totalDegree+k) := shiftMul p le_rfl
  by_contra! h
  have hker : LinearMap.ker B ≤ LinearMap.range T := by
    intro q hq
    have hdiv : p ∣ q.val := by
      by_contra hd
      exact h q.val (small q) hd (LinearMap.mem_ker.mp hq)
    obtain ⟨u,hu⟩ := hdiv
    have hk : u.totalDegree ≤ k := by
      by_cases h0 : u = 0
      · simp [h0]
      have hs := small q
      rw [hu, totalDegree_mul_of_isDomain hne h0] at hs
      omega
    exact ⟨⟨u,(mem_restrictTotalDegree _ _ _).mpr hk⟩, Subtype.ext hu.symm⟩
  have h₁ := (Submodule.finrank_mono hker).trans T.finrank_range_le
  have h₂ : finrank K (LinearMap.range B) ≤ finrank K W := Submodule.finrank_le _
  have he := B.finrank_range_add_finrank_ker
  omega

theorem rank_step (K : Type) [Field K] {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    finrank K (Space K (d+k)) + (d-1).choose 2 =
      finrank K (Space K k) + d*(d+k) + 1 := by
  have h₂ : (d-1).choose 2 * 2 = (d-1)*(d-2) := by
    rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range_id_mul_two, Nat.sub_sub]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
  have h₀ := twice_rank K (d+k)
  have h₁ := twice_rank K k
  have ha : d - 1 = m + 1 := by omega
  have hb : d - 2 = m := by omega
  rw [ha,hb] at h₂
  rw [ha]
  subst d
  nlinarith only [h₀, h₁, h₂]

end
end PlaneInter

/-!
A geometric budget for all prescribed orders on an irreducible plane curve.
Large orders can be used as supplied. We choose the auxiliary degree after
seeing their total cost, and count multiples of the original equation exactly.
-/
namespace PlaneInter
open MvPolynomial Module Finset
noncomputable section
open scoped Classical
variable {K ι : Type} [Field K] {p : Ring2 K}

theorem no_line (hp : Prime p) (hd : 2 ≤ p.totalDegree) (z : Pt K) :
    ¬ p ∣ X 0 - C (z 0) := by
  rintro ⟨w,hw⟩
  have hw' : w ≠ 0 := by
    intro h
    rw [h, mul_zero, sub_eq_zero] at hw
    have e := congrArg totalDegree hw
    rw [totalDegree_X, totalDegree_C] at e
    contradiction
  have h := totalDegree_sub (X 0 : Ring2 K) (C (z 0))
  rw [hw, totalDegree_mul_of_isDomain hp.ne_zero hw', totalDegree_X, totalDegree_C] at h
  omega

private theorem through (hp : Prime p) (hd : 2 ≤ p.totalDegree) (s : Finset (Pt K)) :
    ∃ g : Ring2 K, ¬ p ∣ g ∧ ∀ x ∈ s, aeval x g = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, hp.not_isUnit ∘ isUnit_of_dvd_one, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨g,hg,hz⟩ := ih
    refine ⟨(X 0 - C (x 0))*g, fun h => (hp.dvd_or_dvd h).elim (no_line hp hd x) hg, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp
    rw [map_mul, hz y hy, mul_zero]

variable [IsAlgClosed K]

theorem curve_witness {g : Ring2 K} (hp : Prime p) (hg : ¬ p ∣ g) :
    ∃ x : Pt K, aeval x p = 0 ∧ aeval x g ≠ 0 := by
  by_contra! h
  apply hg
  let I := Ideal.span ({p} : Set (Ring2 K))
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hgf : g ∈ vanishingIdeal K (zeroLocus K I) := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    exact h x (hx p (Ideal.subset_span (Set.mem_singleton p)))
  rw [IsPrime.vanishingIdeal_zeroLocus] at hgf
  exact Ideal.mem_span_singleton.mp hgf

private theorem outside (hp : Prime p) (hd : 2 ≤ p.totalDegree) (s : Finset (Pt K)) :
    ∃ x : Pt K, x ∉ s ∧ aeval x p = 0 := by
  obtain ⟨g,hg,hz⟩ := through hp hd s
  obtain ⟨x,hx,hg'⟩ := curve_witness hp hg
  exact ⟨x, fun h => hg' (hz x h), hx⟩

theorem more_points (hp : Prime p) (hd : 2 ≤ p.totalDegree) (s : Finset (Pt K)) (r : ℕ) :
    ∃ t : Finset (Pt K), t.card = r ∧ Disjoint s t ∧ ∀ y ∈ t, aeval y p = 0 := by
  induction r with
  | zero => exact ⟨∅,by simp⟩
  | succ r ih =>
    obtain ⟨t,hc,hdis,hz⟩ := ih
    obtain ⟨x,hx,hxz⟩ := outside hp hd (s ∪ t)
    rw [mem_union, not_or] at hx
    refine ⟨insert x t, by rw [card_insert_of_notMem hx.2,hc], ?_, ?_⟩
    · exact disjoint_insert_right.mpr ⟨hx.1,hdis⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hxz
    exact hz _ hy


variable [Fintype ι]

omit [IsAlgClosed K] in
theorem jet_rank (a : ι → ℕ) :
    finrank K (Pool K a) = ∑ i, (a i + 2).choose 2 := by
  unfold Pool
  rw [finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  have h := twice_rank K (a i)
  rw [Nat.choose_two_right, show a i + 2 - 1 = a i + 1 by omega, mul_comm, ← h]
  omega

omit [IsAlgClosed K] in
theorem order_cost (a : ι → ℕ) :
    ∑ i, (a i+2)*(a i+1) = 2 * (∑ i, (a i + 2).choose 2) := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm 2, Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range_id_mul_two,
    show a i + 2 - 1 = a i + 1 by omega]

omit [IsAlgClosed K] in
theorem extra_intersection {q : Ring2 K} {e : ℕ} (hp : Prime p) (hq : q.totalDegree ≤ e)
    (hpq : ¬ p ∣ q) (z : ι → Pt K) (hz : Function.Injective z)
    (m n : ι → ℕ) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (t : Finset (Pt K)) (hdis : Disjoint (univ.image z) t)
    (hv : ∀ i, vanish p (z i) (m i))
    (hw : ∀ i, vanish q (z i) (n i))
    (hpt : ∀ y ∈ t, aeval y p = 0) (hqt : ∀ y ∈ t, aeval y q = 0) :
    ∑ i, m i*n i + t.card ≤ p.totalDegree*e := by
  let u : ι ⊕ t → Pt K := Sum.elim z Subtype.val
  let a : ι ⊕ t → ℕ := Sum.elim (fun i => m i - 1) (fun _ => 0)
  let b : ι ⊕ t → ℕ := Sum.elim (fun i => n i - 1) (fun _ => 0)
  have hi : Function.Injective u := by
    apply hz.sumElim Subtype.val_injective
    intro i x he
    have h' := mem_image_of_mem z (mem_univ i)
    rw [he] at h'
    exact disjoint_left.mp hdis h' x.property
  have ha (i) : m i - 1 + 1 = m i := Nat.sub_add_cancel (hm i)
  have hb (i) : n i - 1 + 1 = n i := Nat.sub_add_cancel (hn i)
  have h₁ : ∀ j, vanish p (u j) (a j+1) := by
    rintro (i | x)
    · simpa only [u,a,Sum.elim_inl,ha] using hv i
    exact vanish_one.mpr (hpt _ x.property)
  have h₂ : ∀ j, vanish q (u j) (b j+1) := by
    rintro (i | x)
    · simpa only [u,b,Sum.elim_inl,hb] using hw i
    exact vanish_one.mpr (hqt _ x.property)
  have ht := intersection_orders hp hq hpq u hi a b h₁ h₂
  rw [Fintype.sum_sum_type] at ht
  simpa [a,b,ha,hb] using ht

omit [IsAlgClosed K] in
theorem adjoint (hp : Prime p) (hd : 2 ≤ p.totalDegree) (z : ι → Pt K) (a : ι → ℕ)
    (t : Finset (Pt K)) (k : ℕ)
    (he : t.card + ((p.totalDegree-1).choose 2 + (∑ i, (a i+2).choose 2)) ≤
      p.totalDegree * (p.totalDegree+k)) :
    ∃ q : Ring2 K, q.totalDegree ≤ p.totalDegree + k ∧ ¬ p ∣ q ∧
      (∀ i, vanish q (z i) (a i+1)) ∧ ∀ y ∈ t, aeval y q = 0 := by
  let A := (recordJets z a).prod (values t)
  have hcost : finrank K (Pool K a × (t → K)) + finrank K (Space K k) <
      finrank K (Space K (p.totalDegree+k)) := by
    rw [finrank_prod, jet_rank, finrank_pi, Fintype.card_coe]
    have hr := rank_step K hd k
    omega
  obtain ⟨q,hq,hpq,hA⟩ := avoid_multiple hp.ne_zero k A hcost
  exact ⟨q,hq,hpq,fun i => atPoint_zero.mp (congrFun (congrArg Prod.fst hA) i),
    fun y hy => congrFun (congrArg Prod.snd hA) ⟨y,hy⟩⟩

private theorem room (d k : ℕ) (hd : 2 ≤ d) :
    (d-1).choose 2 + k ≤ d*(d+k) := by
  rw [Nat.choose_two_right, mul_add]
  exact Nat.add_le_add ((Nat.div_le_self ..).trans
    (Nat.mul_le_mul (by omega) (by omega))) (by nlinarith)

/-- The genus budget at an arbitrary finite family of distinct plane points.
There is no regularity condition on the tangent cones. For example a triple
point costs three slots, including in positive characteristic. -/
theorem multiplicity_genus (hp : Irreducible p) (hd : 2 ≤ p.totalDegree)
    (z : ι → Pt K) (hz : Function.Injective z) (a : ι → ℕ)
    (hv : ∀ i, vanish p (z i) (a i + 2)) :
    ∑ i, (a i + 2).choose 2 ≤ (p.totalDegree - 1).choose 2 := by
  let k := ∑ i, (a i + 2).choose 2
  let d := p.totalDegree
  let r := d*(d+k) - ((d-1).choose 2+k)
  obtain ⟨t,ht,hdis,hpt⟩ := more_points hp.prime hd (univ.image z) r
  have he : t.card + ((d-1).choose 2 + k) = d * (d+k) := by
    rw [ht]
    exact Nat.sub_add_cancel (room d k hd)
  obtain ⟨q,hq,hpq,hw,hqt⟩ := adjoint hp.prime hd z a t k he.le
  have hub := extra_intersection hp.prime hq hpq z hz (fun i => a i+2) (fun i => a i+1)
    (by intro; omega) (by intro; omega) t hdis hv hw hpt hqt
  rw [order_cost] at hub
  change 2*k+t.card ≤ d*(d+k) at hub
  change k ≤ (d-1).choose 2
  omega

end
end PlaneInter

/-!
A degree estimate for a rational pencil will produce a linear relation among
the elements tⁱ and x tⁱ. This file turns it into a rational formula for x.
-/

namespace PlaneInter
open IntermediateField
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem algebraic_constant [IsAlgClosed K] {t : L} (ht : IsAlgebraic K t) :
    ∃ c : K, algebraMap K L c = t := by
  let := IntermediateField.adjoin.finiteDimensional ht.isIntegral
  have h := mem_adjoin_simple_self K t
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic K⟮t⟯, IntermediateField.mem_bot] at h
  exact h

theorem independent_powers {t : L} (ht : Transcendental K t) (n : ℕ) :
    LinearIndependent K (fun i : Fin (n+1) => t^i.val) := by
  have h := (Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  have hi := h.comp (fun i : Fin (n+1) => i.val) Fin.val_injective
  simpa only [Function.comp_def, Polynomial.coe_basisMonomials,
    ← Polynomial.X_pow_eq_monomial, AlgHom.toLinearMap_apply, map_pow,
    Polynomial.aeval_X] using hi

theorem relation_in_field {t x : L} (ht : Transcendental K t) {n : ℕ}
    (a b : Fin (n+1) → K) (hne : (a,b) ≠ 0)
    (he : (∑ i, a i • t^i.val) + (∑ i, b i • t^i.val) * x = 0) :
    x ∈ K⟮t⟯ := by
  let A (f : Fin (n+1) → K) := ∑ i, f i • t^i.val
  have hA (f) : A f ∈ K⟮t⟯ := by
    simp only [A, Algebra.smul_def]
    exact sum_mem fun i _ => mul_mem ((K⟮t⟯).algebraMap_mem _) (pow_mem (mem_adjoin_simple_self K t) _)
  have hb : A b ≠ 0 := by
    intro h
    change A a + A b * x = 0 at he
    rw [h, zero_mul, add_zero] at he
    have hI := Fintype.linearIndependent_iff.mp (independent_powers ht n)
    exact hne (Prod.ext (funext (hI a he)) (funext (hI b h)))
  have hx : x = -A a / A b := by
    rw [eq_div_iff hb, mul_comm, eq_neg_iff_add_eq_zero, add_comm]
    exact he
  rw [hx]
  exact div_mem (neg_mem (hA a)) (hA b)

open MvPolynomial

theorem rational_point {t : L} (ht : Transcendental K t)
    (φ : MvPolynomial (Fin 2) K →ₐ[K] L)
    (hv : Transcendental K (φ (X 0)))
    (hs : ∀ j, φ (X j) ∈ K⟮t⟯)
    {p : MvPolynomial (Fin 2) K} (hp : φ p = 0) :
    ∃ z : Fin 2 → RatFunc K, aeval z p = 0 ∧ Transcendental K (z 0) := by
  let r := RatFunc.algEquivOfTranscendental t ht
  let f : RatFunc K →ₐ[K] L := (K⟮t⟯).val.comp r.toAlgHom
  let z := fun j => r.symm ⟨φ (X j), hs j⟩
  have he (i) : f (z i) = φ (X i) := by
    change (r (r.symm ⟨φ (X i), hs i⟩)).val = _
    rw [AlgEquiv.apply_symm_apply]
  have hF : f.comp (aeval z) = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, he]
  refine ⟨z, f.injective ?_, ?_⟩
  · rw [map_zero]
    change (f.comp (aeval z)) p = 0
    rw [hF, hp]
  intro h
  apply hv
  rw [← he]
  exact h.algHom f
end
end PlaneInter

/-!
# A pencil with one moving intersection parametrizes the curve

This proof uses no analysis of function field extensions. On a degree d
curve, the two groups of d+1 forms gⁱh^(d−i) and Xⱼgⁱh^(d−i) have a
relation modulo the curve. Indeed one can kill 2d+1 additional points,
whereas Bézout leaves room for at most 2d.
-/
namespace PlaneInter
open MvPolynomial Module Finset IntermediateField
noncomputable section
open scoped Classical
variable {K ι : Type} [Field K] {p q g h : Ring2 K} {d e : ℕ}

theorem vanish.prod {m n : ℕ} {x : Pt K}
    (hp : vanish p x m) (hq : vanish q x n) : vanish (p*q) x (m+n) := by
  unfold vanish
  rw [map_mul]
  exact deep.mul hp hq

theorem vanish.power {m : ℕ} {x : Pt K} (hp : vanish p x m) (N : ℕ) :
    vanish (p^N) x (N*m) := by
  induction N with
  | zero => rw [zero_mul]; exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.prod hp

variable [Fintype ι]

def binaryForm (g h : Ring2 K) (d : ℕ) : (Fin (d+1) → K) →ₗ[K] Ring2 K :=
  Fintype.linearCombination K fun i => g^i.val * h^(d-i.val)

theorem binary_degree (hg : g.totalDegree ≤ e) (hh : h.totalDegree ≤ e)
    (a : Fin (d+1) → K) : (binaryForm g h d a).totalDegree ≤ d*e := by
  rw [binaryForm, Fintype.linearCombination_apply]
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
  intro i _
  refine (totalDegree_smul_le ..).trans ((totalDegree_mul ..).trans ?_)
  have he : i.val*e + (d-i.val)*e = d*e := by
    rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  exact (Nat.add_le_add ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hg))
    ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hh))).trans_eq he

theorem binary_order {x : Pt K} {m : ℕ} (hg : vanish g x m) (hh : vanish h x m)
    (a : Fin (d+1) → K) : vanish (binaryForm g h d a) x (d*m) := by
  rw [binaryForm, Fintype.linearCombination_apply]
  intro b hb
  rw [map_sum, coeff_sum]
  apply sum_eq_zero
  intro i _
  have he := (hg.power i.val).prod (hh.power (d-i.val))
  rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at he
  rw [smul_eq_C_mul]
  exact vanish_dvd he (dvd_mul_left _ _) b hb

theorem binary_image {L : Type} [Field L] [Algebra K L]
    (φ : Ring2 K →ₐ[K] L) (hh : φ h ≠ 0) (a : Fin (d+1) → K) :
    φ (binaryForm g h d a) = (∑ i, a i • (φ g / φ h)^i.val) * φ h^d := by
  rw [binaryForm, Fintype.linearCombination_apply, map_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [map_smul, map_mul, map_pow, map_pow, smul_mul_assoc, div_pow]
  congr 1
  have he : φ h^d = φ h^i.val * φ h^(d-i.val) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  rw [he, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hh)]

def pencilMap (g h : Ring2 K) (d : ℕ) (j : Fin 2) :
    ((Fin (d+1) → K) × (Fin (d+1) → K)) →ₗ[K] Ring2 K :=
  let B := binaryForm g h d
  B.coprod ((LinearMap.mulRight K (X j)).comp B)

theorem pencil_apply (g h : Ring2 K) (j : Fin 2) (a b : Fin (d+1) → K) :
    pencilMap g h d j (a,b) = binaryForm g h d a + binaryForm g h d b * X j := rfl


theorem pencil_relation [IsAlgClosed K] (hp : Prime p) (hd : 2 ≤ p.totalDegree)
    (hg : g.totalDegree ≤ e) (hh : h.totalDegree ≤ e)
    (z : ι → Pt K) (hz : Function.Injective z)
    (m n : ι → ℕ) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hv : ∀ i, vanish p (z i) (m i))
    (hw : ∀ i, vanish g (z i) (n i)) (hu : ∀ i, vanish h (z i) (n i))
    (hs : ∑ i, m i * n i + 1 = p.totalDegree*e) (j : Fin 2) :
    ∃ a b : Fin (p.totalDegree+1) → K, (a,b) ≠ 0 ∧
      p ∣ binaryForm g h p.totalDegree a + binaryForm g h p.totalDegree b * X j := by
  let d := p.totalDegree
  obtain ⟨t,ht,hdis,hpt⟩ := more_points hp hd (univ.image z) (2*d+1)
  let A := (values t).comp (pencilMap g h d j)
  have hin : ¬ Function.Injective A := by
    intro hin
    have hc := LinearMap.finrank_le_finrank_of_injective hin
    rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_coe, Fintype.card_fin] at hc
    omega
  rw [← LinearMap.ker_eq_bot] at hin
  obtain ⟨⟨a,b⟩,hab,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hin
  let q := binaryForm g h d a + binaryForm g h d b * X j
  have hqt : ∀ y ∈ t, aeval y q = 0 :=
    fun y hy => congrFun (LinearMap.mem_ker.mp hab) ⟨y,hy⟩
  have hq : q.totalDegree ≤ d * e + 1 := by
    apply (totalDegree_add ..).trans
    exact max_le ((binary_degree hg hh a).trans (Nat.le_succ _))
      ((totalDegree_mul ..).trans (Nat.add_le_add (binary_degree hg hh b) (totalDegree_X _).le))
  have horder (i) : vanish q (z i) (d*n i) := by
    have ha := binary_order (hw i) (hu i) a
    have hb := vanish_dvd (binary_order (hw i) (hu i) b) (dvd_mul_right _ (X j))
    intro r hr
    unfold q
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha r hr, hb r hr, add_zero]
  refine ⟨a, b, hne, ?_⟩
  change p ∣ q
  by_contra hh'
  have hdp : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  have hbound := extra_intersection hp hq hh' z hz m (fun i => d*n i) hm
    (fun i => Nat.mul_pos hdp (hn i)) t hdis hv horder hpt hqt
  have hsum : (∑ i, m i * (d * n i)) + d = d*(d*e) := by
    simp_rw [mul_left_comm (m _) d]
    rw [← Finset.mul_sum, ← mul_add_one, hs]
  change (∑ i, m i * (d * n i)) + t.card ≤ d * (d*e+1) at hbound
  rw [mul_add, mul_one] at hbound
  omega


theorem pencil_coordinates {L : Type} [Field L] [Algebra K L]
    (φ : Ring2 K →ₐ[K] L) (hp : φ p = 0) (hh : φ h ≠ 0)
    (ht : Transcendental K (φ g / φ h)) (j : Fin 2)
    (a b : Fin (d+1) → K) (hne : (a,b) ≠ 0)
    (hdv : p ∣ binaryForm g h d a + binaryForm g h d b * X j) :
    φ (X j) ∈ K⟮φ g / φ h⟯ := by
  apply relation_in_field ht a b hne
  have hi := map_dvd φ hdv
  rw [hp, zero_dvd_iff, map_add, map_mul, binary_image φ hh, binary_image φ hh] at hi
  apply (mul_eq_zero.mp (show _ * φ h ^ d = 0 from ?_)).resolve_right (pow_ne_zero d hh)
  rw [add_mul, mul_right_comm _ (φ (X j))]
  exact hi

theorem pencil_parametrizes [IsAlgClosed K] {L : Type} [Field L] [Algebra K L]
    (φ : Ring2 K →ₐ[K] L) (hp : Prime p) (hd : 2 ≤ p.totalDegree)
    (hφ : φ p = 0) (hX : Transcendental K (φ (X 0)))
    (hg : g.totalDegree ≤ e) (hh : h.totalDegree ≤ e)
    (h₀ : φ h ≠ 0) (ht : Transcendental K (φ g / φ h))
    (z : ι → Pt K) (hz : Function.Injective z)
    (m n : ι → ℕ) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hv : ∀ i, vanish p (z i) (m i))
    (hw : ∀ i, vanish g (z i) (n i)) (hu : ∀ i, vanish h (z i) (n i))
    (hs : ∑ i, m i * n i + 1 = p.totalDegree*e) :
    ∃ y : Fin 2 → RatFunc K, aeval y p = 0 ∧ Transcendental K (y 0) := by
  apply rational_point ht φ hX _ hφ
  intro j
  obtain ⟨a,b,hne,hdv⟩ := pencil_relation hp hd hg hh z hz m n hm hn hv hw hu hs j
  exact pencil_coordinates φ hφ h₀ ht j a b hne hdv


/-- The generic point, presented only through the kernel it must have. -/
theorem generic_point (hp : Prime p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : Ring2 K →ₐ[K] L),
      ∀ f, φ f = 0 ↔ p ∣ f := by
  let I : Ideal (Ring2 K) := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let R := Ring2 K ⧸ I
  let L := FractionRing R
  let φ := (IsScalarTower.toAlgHom K R L).comp (Ideal.Quotient.mkₐ K I)
  refine ⟨L, inferInstance, inferInstance, φ, ?_⟩
  intro f
  change algebraMap R L (Ideal.Quotient.mk I f) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective R L),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end
end PlaneInter

/-!
Equality in the plane genus budget is constructive at the level of function
fields. Two independent sections with all but one intersection prescribed
give a rational parametrization. All arguments work in positive characteristic.
-/
namespace PlaneInter
open MvPolynomial Finset
noncomputable section
open scoped Classical
variable {K L ι : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  {p g h : Ring2 K}

theorem first_coordinate (hp : Prime p) (hd : 2 ≤ p.totalDegree)
    (φ : Ring2 K →ₐ[K] L) (hφ : ∀ f, φ f = 0 ↔ p ∣ f) :
    Transcendental K (φ (X 0)) := by
  intro halg
  obtain ⟨c,hc⟩ := algebraic_constant halg
  apply no_line hp hd (fun _ => c)
  apply (hφ _).mp
  rw [map_sub, sub_eq_zero, ← hc]
  exact (φ.commutes c).symm

theorem ratio_transcendental (φ : Ring2 K →ₐ[K] L) (hφ : ∀ f, φ f = 0 ↔ p ∣ f)
    (hh : φ h ≠ 0) {w : Pt K} (hpw : aeval w p = 0)
    (hgw : aeval w g ≠ 0) (hhw : aeval w h = 0) :
    Transcendental K (φ g / φ h) := by
  intro halg
  obtain ⟨c,hc⟩ := algebraic_constant halg
  have hdiv : p ∣ g - C c * h := by
    apply (hφ _).mp
    rw [map_sub, map_mul, sub_eq_zero, ← (eq_div_iff hh).mp hc]
    exact congrArg (· * φ h) (φ.commutes c).symm
  have h := map_dvd (aeval w) hdiv
  rw [hpw, zero_dvd_iff, map_sub, map_mul, hhw, mul_zero, sub_zero] at h
  exact hgw h

variable [Fintype ι]


/-- Base points of order a+2 and additional distinct points paid for at
weight one. A separated pair of adjoints leaves exactly one free intersection. -/
theorem adjoint_pencil (hp : Prime p) (hd : 2 ≤ p.totalDegree) {e : ℕ}
    (hg : g.totalDegree ≤ e) (hh : h.totalDegree ≤ e) (hph : ¬ p ∣ h)
    {w : Pt K} (hpw : aeval w p = 0) (hgw : aeval w g ≠ 0) (hhw : aeval w h = 0)
    (z : ι → Pt K) (hz : Function.Injective z) (a : ι → ℕ)
    (t : Finset (Pt K)) (hdis : Disjoint (univ.image z) t)
    (hv : ∀ i, vanish p (z i) (a i + 2))
    (hvg : ∀ i, vanish g (z i) (a i + 1))
    (hvh : ∀ i, vanish h (z i) (a i + 1))
    (hpt : ∀ y ∈ t, aeval y p = 0)
    (hgt : ∀ y ∈ t, aeval y g = 0)
    (hht : ∀ y ∈ t, aeval y h = 0)
    (he : 2 * (∑ i, (a i+2).choose 2) + t.card + 1 = p.totalDegree * e) :
    ∃ y : Fin 2 → RatFunc K, aeval y p = 0 ∧ Transcendental K (y 0) := by
  obtain ⟨E,_,_,φ,hφ⟩ := generic_point hp
  have h₀ : φ h ≠ 0 := mt (hφ _).mp hph
  have ht := ratio_transcendental φ hφ h₀ hpw hgw hhw
  let u : ι ⊕ t → Pt K := Sum.elim z Subtype.val
  let m : ι ⊕ t → ℕ := Sum.elim (fun i => a i + 2) (fun _ => 1)
  let n : ι ⊕ t → ℕ := Sum.elim (fun i => a i + 1) (fun _ => 1)
  have hi : Function.Injective u := by
    apply hz.sumElim Subtype.val_injective
    intro i x hij
    have h' := mem_image_of_mem z (mem_univ i)
    rw [hij] at h'
    exact disjoint_left.mp hdis h' x.property
  refine pencil_parametrizes φ hp hd ((hφ _).mpr dvd_rfl) (first_coordinate hp hd φ hφ)
    hg hh h₀ ht u hi m n ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (i|x) <;> exact Nat.succ_pos _
  · rintro (i|x) <;> exact Nat.succ_pos _
  · rintro (i|x)
    · exact hv i
    exact vanish_one.mpr (hpt _ x.property)
  · rintro (i|x)
    · exact hvg i
    exact vanish_one.mpr (hgt _ x.property)
  · rintro (i|x)
    · exact hvh i
    exact vanish_one.mpr (hht _ x.property)
  rw [Fintype.sum_sum_type]
  rw [← order_cost] at he
  simpa [m,n] using he


theorem saturated_genus (hp : Irreducible p) (hd : 2 ≤ p.totalDegree)
    (z : ι → Pt K) (hz : Function.Injective z) (a : ι → ℕ)
    (hv : ∀ i, vanish p (z i) (a i + 2))
    (he : ∑ i, (a i+2).choose 2 = (p.totalDegree - 1).choose 2) :
    ∃ y : Fin 2 → RatFunc K, aeval y p = 0 ∧ Transcendental K (y 0) := by
  let d := p.totalDegree
  let k := (d-1).choose 2
  let r := d*(d+k) - (2*k+1)
  have hroom : 2*k + 1 ≤ d*(d+k) := by
    change 2 ≤ d at hd
    nlinarith
  obtain ⟨t,ht,hdis,hpt⟩ := more_points hp.prime hd (univ.image z) r
  have ht' : t.card + (2*k+1) = d*(d+k) := by
    rw [ht]
    exact Nat.sub_add_cancel hroom
  have bound (s : Finset (Pt K)) (h : s.card ≤ t.card + 1) :
      s.card + ((p.totalDegree-1).choose 2 + (∑ i, (a i+2).choose 2)) ≤
      p.totalDegree * (p.totalDegree+k) := by
    rw [he]
    change s.card + (k+k) ≤ d*(d+k)
    omega
  obtain ⟨g,hg,hpg,hvg,hgt⟩ := adjoint hp.prime hd z a t k (bound _ (Nat.le_succ _))
  obtain ⟨w,hpw,hgw⟩ := curve_witness hp.prime hpg
  obtain ⟨h,hh,hph,hvh,hhs⟩ := adjoint hp.prime hd z a (insert w t) k
    (bound _ (card_insert_le ..))
  have hht (y) (hy : y ∈ t) := hhs y (mem_insert_of_mem hy)
  apply adjoint_pencil hp.prime hd hg hh hph hpw hgw (hhs _ (mem_insert_self ..))
    z hz a t hdis hv hvg hvh hpt hgt hht
  rw [he]
  change 2*k + t.card + 1 = d*(d+k)
  omega

/-- A closed plane equation pays at least choose(m,2) for each marked
multiplicity m. If the entire budget is spent, it has a nonconstant
rational parametrization. No tangent cone or separability condition is used. -/
theorem sharp_genus (hp : Irreducible p) (hd : 2 ≤ p.totalDegree)
    (z : ι → Pt K) (hz : Function.Injective z) (m : ι → ℕ)
    (hm : ∀ i, 2 ≤ m i) (hv : ∀ i, vanish p (z i) (m i)) :
    (∑ i, (m i).choose 2) < (p.totalDegree-1).choose 2 ∨
    ((∑ i, (m i).choose 2) = (p.totalDegree-1).choose 2 ∧
      ∃ y : Fin 2 → RatFunc K, aeval y p = 0 ∧ Transcendental K (y 0)) := by
  let a := fun i => m i - 2
  have ha (i) : a i + 2 = m i := Nat.sub_add_cancel (hm i)
  have hw (i) : vanish p (z i) (a i + 2) := by rw [ha]; exact hv i
  have hb := multiplicity_genus hp hd z hz a hw
  simp only [ha] at hb
  rcases hb.eq_or_lt with he | hl
  · exact Or.inr ⟨he, saturated_genus hp hd z hz a hw (by simpa only [ha] using he)⟩
  exact Or.inl hl

end
end PlaneInter

theorem Conjectures.CenterManuscripts.PlaneSaturatedGenus : (by
  classical
  exact ∀ (K : Type) [Field K] [IsAlgClosed K] (p : MvPolynomial (Fin 2) K),
    Irreducible p → 2 ≤ p.totalDegree →
    ∀ (ι : Type) [Fintype ι] (z : ι → Fin 2 → K), Function.Injective z →
    ∀ m : ι → ℕ, (∀ i, 2 ≤ m i) →
    (∀ (i : ι) (a : Fin 2 →₀ ℕ), a 0 + a 1 < m i →
      (MvPolynomial.aeval (fun j : Fin 2 =>
        (MvPolynomial.X j : MvPolynomial (Fin 2) K) + MvPolynomial.C (z i j)) p).coeff a = 0) →
    let S := ∑ i, (m i).choose 2
    let B := (p.totalDegree - 1).choose 2
    S < B ∨ (S = B ∧ ∃ y : Fin 2 → RatFunc K,
      MvPolynomial.aeval y p = 0 ∧ Transcendental K (y 0))) := by
  intro K _ _ p hp hd ι _ z hz m hm h
  apply PlaneInter.sharp_genus hp hd z hz m hm
  intro i a ha
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at ha
  exact h i a ha
