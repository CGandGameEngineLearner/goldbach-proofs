import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Intersections

/-!
# Paired interpolation on projective charts

A small separated relation between two lists of abscissas in each
reciprocal chart forces an affine correspondence. We use an elementary
bidegree intersection bound via the Sylvester matrix.
-/

noncomputable section

namespace PairedCharts

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {ι : Type*}

open PaleyCurve

variable {s : Finset ι} {x y : ι → K}

/-- The sum of the two degrees is additive under multiplication. -/
def cost (f : K[X][Y]) : ℕ := xdeg f + f.natDegree

lemma cost_mul {f g : K[X][Y]} (hf : f ≠ 0) (hg : g ≠ 0) :
    cost (f * g) = cost f + cost g := by
  have h₁ : swap f ≠ 0 := by simpa using hf
  have h₂ : swap g ≠ 0 := by simpa using hg
  simp only [cost, xdeg, map_mul, natDegree_mul hf hg, natDegree_mul h₁ h₂]
  omega

/-- Select a single factor carrying enough nodes for all subsequent comparisons. -/
lemma rich_factor {r : ℕ} (f : K[X][Y]) (hf : f ≠ 0)
    (ha : ∀ i ∈ s, f.evalEval (x i) (y i) = 0) (hsize : cost f * r < s.card) :
    ∃ q, Irreducible q ∧ q ∣ f ∧
      ∃ t ⊆ s, cost q * r < t.card ∧ ∀ i ∈ t, q.evalEval (x i) (y i) = 0 := by
  classical
  induction f using WfDvdMonoid.induction_on_irreducible generalizing s with
  | zero => exact False.elim (hf rfl)
  | unit f hu =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hsize)
    exact False.elim ((hu.map (evalEvalRingHom (x i) (y i))).ne_zero (ha i hi))
  | mul g q hg hq ih =>
    let t := s.filter fun i => q.evalEval (x i) (y i) = 0
    have hts : t ⊆ s := filter_subset _ _
    by_cases h : cost q * r < t.card
    · exact ⟨q, hq, dvd_mul_right _ _, t, hts, h,
        fun i hi => (mem_filter.mp hi).2⟩
    have hz : ∀ i ∈ s \ t, g.evalEval (x i) (y i) = 0 := by
      intro i hi
      obtain ⟨his, hit⟩ := mem_sdiff.mp hi
      have hi' := ha i his
      rw [evalEval_mul] at hi'
      exact (mul_eq_zero.mp hi').resolve_left fun h0 => hit (mem_filter.mpr ⟨his,h0⟩)
    rw [cost_mul hq.ne_zero hg, Nat.add_mul] at hsize
    obtain ⟨p, hp, hd, a, has, hcard, hall⟩ := ih hg hz (by rw [card_sdiff_of_subset hts]; omega)
    exact ⟨p, hp, hd.trans (dvd_mul_left _ _), a, has.trans sdiff_subset, hcard, hall⟩

lemma monic_factor {q f : K[X][Y]} (hq : Irreducible q)
    (hl : IsUnit f.leadingCoeff) (hd : q ∣ f)
    (ha : ∀ i ∈ s, q.evalEval (x i) (y i) = 0) :
    ∃ p, p.Monic ∧ Irreducible p ∧ p ∣ f ∧ cost p = cost q ∧
      ∀ i ∈ s, p.evalEval (x i) (y i) = 0 := by
  have hu : IsUnit q.leadingCoeff := by
    obtain ⟨g, hg⟩ := hd
    rw [hg, leadingCoeff_mul] at hl
    exact isUnit_of_mul_isUnit_left hl
  obtain ⟨a, ha', he⟩ := Polynomial.isUnit_iff.mp hu
  let b : K[X][Y] := C (C a⁻¹)
  have hb : IsUnit b := (ha'.inv.map C).map C
  refine ⟨b * q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Monic, leadingCoeff_mul, ← he]
    simp [b, ← C_mul, ha'.ne_zero]
  · exact (associated_unit_mul_left q b hb).irreducible_iff.mpr hq
  · exact (associated_unit_mul_left q b hb).dvd_iff_dvd_left.mpr hd
  · rw [cost_mul hb.ne_zero hq.ne_zero]
    simp [cost, xdeg, b, swap_C_C]
  · intro i hi
    rw [evalEval_mul, ha i hi, mul_zero]

lemma fiber_coeff {p : K[X][Y]} (hp : p.Monic) (x y : K) {d : ℕ}
    (h : p.map (evalRingHom x) ∣ (X - C y) ^ d) :
    p.nextCoeff.eval x = -(p.natDegree : K) * y := by
  obtain ⟨i, _, ha⟩ := (dvd_prime_pow (prime_X_sub_C y) d).mp h
  have he := eq_of_monic_of_associated (hp.map (evalRingHom x)) ((monic_X_sub_C y).pow i) ha
  have hi := congrArg natDegree he
  rw [hp.natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at hi
  have hnext := congrArg nextCoeff he
  rw [(monic_X_sub_C y).nextCoeff_pow, nextCoeff_X_sub_C, ← hi] at hnext
  simpa [apply_ite, nextCoeff, hp.natDegree_map, coeff_map, nsmul_eq_mul] using hnext

/-- Two nonconstant polynomials of degree at most r agree on paired values. -/
def Separated (s : Finset ι) (x y : ι → K) (r : ℕ) : Prop :=
  ∃ f g : K[X], 0 < f.natDegree ∧ f.natDegree ≤ r ∧
    0 < g.natDegree ∧ g.natDegree ≤ r ∧ ∀ i ∈ s, f.eval (x i) = g.eval (y i)

lemma Separated.symm {r : ℕ} (h : Separated s x y r) : Separated s y x r := by
  obtain ⟨f, g, a, b, c, d, e⟩ := h
  exact ⟨g, f, c, d, a, b, fun i hi => (e i hi).symm⟩

def front (f : K[X]) (a : K) := f.reverse.comp (X - C a)

lemma front_deg (f : K[X]) (a : K) : (front f a).natDegree ≤ f.natDegree := by
  simpa only [front, natDegree_comp, natDegree_X_sub_C, mul_one] using reverse_natDegree_le f

lemma front_at (f : K[X]) (a : K) : (front f a).eval a = f.leadingCoeff := by
  simp [front, eval_comp, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]

lemma front_off (f : K[X]) {a b : K} (h : b ≠ a) :
    (front f a).eval b = f.eval (b-a)⁻¹ * (b-a)^f.natDegree := by
  let _ : Invertible ((b-a)⁻¹) := invertibleOfNonzero (inv_ne_zero (sub_ne_zero.mpr h))
  have he := eval₂_reverse_mul_pow (RingHom.id K) ((b-a)⁻¹) f
  simp only [invOf_eq_inv, inv_inv, eval₂_id, inv_pow] at he
  simp only [front, eval_comp, eval_sub, eval_X, eval_C]
  exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (sub_ne_zero.mpr h))).mp he

def clearing (f g : K[X]) (a b : K) : K[X][Y] :=
  C (front f a) * ((X - C b)^g.natDegree).map C -
  C ((X - C a)^f.natDegree) * (front g b).map C

lemma clearing_deg (f g : K[X]) (a b : K) :
    (clearing f g a b).natDegree ≤ g.natDegree ∧ xdeg (clearing f g a b) ≤ f.natDegree := by
  have h : ∀ (p q : K[X]), (C p * q.map C : K[X][Y]).natDegree ≤ q.natDegree :=
    fun p q => natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_map_le)
  have k : ∀ (p q : K[X]), (p.map C * C q : K[X][Y]).natDegree ≤ p.natDegree :=
    fun p q => by rw [mul_comm]; exact h q p
  constructor
  · unfold clearing
    exact natDegree_sub_le _ _ |>.trans (max_le ((h _ _).trans (by simp [natDegree_pow]))
      ((h _ _).trans (front_deg g b)))
  · rw [xdeg, clearing, map_sub, map_mul, map_mul, swap_C, swap_C, swap_map_C, swap_map_C]
    exact natDegree_sub_le _ _ |>.trans (max_le ((k _ _).trans (front_deg f a))
      ((k _ _).trans (by simp [natDegree_pow])))

lemma clearing_at (f g : K[X]) (a b : K) (hf : 0 < f.natDegree) :
    (clearing f g a b).map (evalRingHom a) = C f.leadingCoeff * (X - C b)^g.natDegree := by
  have hh : ∀ p : K[X], (p.map C).map (evalRingHom a) = p := by
    intro p
    ext i
    simp [coeff_map]
  rw [clearing, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, hh]
  simp [front_at, zero_pow hf.ne']

lemma clearing_eval {f g : K[X]} {a b z w : K}
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (h : (z = a ∧ w = b) ∨ (z ≠ a ∧ w ≠ b ∧ f.eval (z-a)⁻¹ = g.eval (w-b)⁻¹)) :
    (clearing f g a b).evalEval z w = 0 := by
  rw [clearing, evalEval_sub, evalEval_mul, evalEval_mul, evalEval_map_C, evalEval_map_C,
      evalEval_C, evalEval_C, eval_pow, eval_pow, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C]
  rcases h with ⟨rfl, rfl⟩ | ⟨hz, hw, h⟩
  · simp [zero_pow hf.ne', zero_pow hg.ne']
  · rw [front_off f hz, front_off g hw, h]
    ring

/-- The reciprocal tests do not require a value at the new infinity. -/
def Pointed [DecidableEq ι] (s : Finset ι) (x y : ι → K) (r : ℕ) : Prop :=
  ∀ i ∈ s, Separated (s.filter (· ≠ i))
    (fun j => (x j - x i)⁻¹) (fun j => (y j - y i)⁻¹) r

lemma Pointed.symm [DecidableEq ι] {r : ℕ} (h : Pointed s x y r) : Pointed s y x r :=
  fun i hi => (h i hi).symm

/-- The coefficient immediately below the leading one of a rich component
recovers the entire second projection. -/
theorem recover [DecidableEq ι] {r : ℕ}
    (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hn : 2 * r^2 < s.card) (hchar : ∀ i : ℕ, 0 < i → i ≤ r → (i : K) ≠ 0)
    (hsep : Separated s x y r) (hchart : Pointed s x y r) :
    ∃ u : K[X], u.natDegree ≤ r ∧ ∀ i ∈ s, u.eval (x i) = y i := by
  classical
  obtain ⟨f, g, _, hf, hg, hg', he⟩ := hsep
  let p : K[X][Y] := g.map C - C f
  have hg₀ : g ≠ 0 := fun h => by simp [h] at hg
  have hdn : p.natDegree = g.natDegree := by
    have hlt : (C f : K[X][Y]).natDegree < (g.map C).natDegree := by
      rw [natDegree_C, natDegree_map_eq_of_injective C_injective]
      exact hg
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans
      (natDegree_map_eq_of_injective C_injective _)
  have hl : IsUnit p.leadingCoeff := by
    rw [← coeff_natDegree, hdn]
    change IsUnit ((g.map C - C f).coeff g.natDegree)
    rw [coeff_sub, coeff_C_of_ne_zero hg.ne', sub_zero, coeff_map, coeff_natDegree]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg₀)).map C
  have hp : p ≠ 0 := fun h => hl.ne_zero (by simp [h])
  have hdx : xdeg p ≤ r := by
    rw [xdeg, show p = g.map C - C f from rfl, map_sub, swap_C, swap_map_C]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_map_le.trans hf))
  have ha : ∀ i ∈ s, p.evalEval (x i) (y i) = 0 := by
    intro i hi
    rw [show p = g.map C - C f from rfl, evalEval_sub, evalEval_map_C, evalEval_C, he i hi, sub_self]
  have hsize : cost p * r < s.card := by
    rw [cost, hdn]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right r (Nat.add_le_add hdx hg')) ?_
    simpa only [Nat.add_mul, pow_two, two_mul] using hn
  obtain ⟨q, hq, hd, t, hts, ht, hz⟩ := rich_factor p hp ha hsize
  obtain ⟨u, hm, hu, hud, hc, hea⟩ := monic_factor hq hl hd hz
  have hpos : u.natDegree ≠ 0 := by
    intro h
    apply hu.not_isUnit
    have ht : u.coeff 0 = 1 := by rw [← h, coeff_natDegree, hm.leadingCoeff]
    rw [eq_C_of_natDegree_eq_zero h, ht, C_1]
    exact isUnit_one
  have hun : u.natDegree ≤ r := (natDegree_le_of_dvd hud hp).trans (hdn.le.trans hg')
  have hux : xdeg u ≤ r := by
    apply le_trans _ hdx
    apply natDegree_le_of_dvd _ (show swap p ≠ 0 by simpa using hp)
    obtain ⟨l, hl⟩ := hud
    exact ⟨swap l, by rw [hl, map_mul]⟩
  have hnxt : u.nextCoeff.natDegree ≤ r := by
    simpa only [nextCoeff, ite_eq_right hpos] using (coeff_bound u (u.natDegree-1)).trans hux
  refine ⟨C (-(u.natDegree : K))⁻¹ * u.nextCoeff,
    natDegree_mul_le.trans (by simpa using hnxt), ?_⟩
  intro i hi
  obtain ⟨a, b, ha₀, ha', hb₀, hb', heq⟩ := hchart i hi
  let w := clearing a b (x i) (y i)
  have hew : ∀ j ∈ t, w.evalEval (x j) (y j) = 0 := by
    intro j hj
    apply clearing_eval ha₀ hb₀
    by_cases hji : j = i
    · exact Or.inl ⟨congrArg x hji, congrArg y hji⟩
    · exact Or.inr ⟨fun h => hji (hx (hts hj) hi h), fun h => hji (hy (hts hj) hi h),
        heq j (mem_filter.mpr ⟨hts hj,hji⟩)⟩
  have huw : u ∣ w := by
    apply divides_of_many hu hpos (hx.mono hts) hea hew
    obtain ⟨hw₁, hw₂⟩ := clearing_deg a b (x i) (y i)
    rw [← hc, cost] at ht
    rw [Nat.add_mul, add_comm] at ht
    refine lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (hw₂.trans ha')) ?_) ht
    rw [Nat.mul_comm (xdeg u)]
    exact Nat.mul_le_mul_right _ (hw₁.trans hb')
  have hdiv := Polynomial.map_dvd (evalRingHom (x i)) huw
  rw [show w = clearing a b (x i) (y i) from rfl, clearing_at a b _ _ ha₀] at hdiv
  have hau : IsUnit (C a.leadingCoeff) :=
    (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (by intro h; simp [h] at ha₀))).map C
  have hv := (associated_unit_mul_left _ _ hau).dvd_iff_dvd_right.mp hdiv
  rw [eval_mul, eval_C, fiber_coeff hm _ _ hv]
  exact inv_mul_cancel_left₀ (neg_ne_zero.mpr (hchar _ (Nat.pos_of_ne_zero hpos) hun)) _

/-- Separated polynomial agreement in all reciprocal charts forces affinity. -/
theorem affine [DecidableEq ι] {r : ℕ}
    (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hn : 2 * r^2 < s.card) (hchar : ∀ i : ℕ, 0 < i → i ≤ r → (i : K) ≠ 0)
    (hsep : Separated s x y r) (hchart : Pointed s x y r) :
    ∃ a b : K, a ≠ 0 ∧ ∀ i ∈ s, y i = a * x i + b := by
  obtain ⟨u, hu, eu⟩ := recover hx hy hn hchar hsep hchart
  obtain ⟨v, hv, ev⟩ := recover hy hx hn hchar hsep.symm hchart.symm
  obtain ⟨_, _, hr₁, hr₂, _⟩ := hsep
  have hr := hr₁.trans_le hr₂
  have hs : max (r * r) 1 < s.card := by
    rw [pow_two, two_mul] at hn
    have := Nat.mul_pos hr hr
    omega
  have hc : v.comp u - X = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx.injective
    · intro i
      change eval (x i) _ = 0
      rw [eval_sub, eval_X, eval_comp, eu i i.property, ev i i.property, sub_self]
    · refine (natDegree_sub_le _ _).trans_lt ?_
      rw [natDegree_comp, natDegree_X]
      simpa using (max_le_max (Nat.mul_le_mul hv hu) (le_refl 1)).trans_lt hs
  have hu₁ := congrArg natDegree (sub_eq_zero.mp hc)
  rw [natDegree_comp, natDegree_X] at hu₁
  obtain ⟨a, ha, b, h⟩ := natDegree_eq_one.mp (show u.natDegree = 1 from Nat.eq_one_of_dvd_one ⟨v.natDegree, by rw [mul_comm, hu₁]⟩)
  exact ⟨a, b, ha, fun i hi => by rw [← eu i hi, ← h, eval_add, eval_mul, eval_C, eval_X, eval_C]⟩

end PairedCharts
