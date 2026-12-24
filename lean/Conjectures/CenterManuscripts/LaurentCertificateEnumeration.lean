import Mathlib
import Conjectures.CenterManuscripts.FieldSystemWitness
import Conjectures.CenterManuscripts.FieldIntegralDecision

/-!
Effective certificates for Laurent orbits. We use the rational power-basis
arithmetic and unbounded search of FieldSystemWitness, and the algebraic integer
test FieldIntegralDecision. The infinite tests below have finite witnesses:
bounded torsion, a two-term shift argument for exponential sums, and finite
sum-of-products expressions for membership in the generated ring.
-/

noncomputable section
namespace LaurentCertificate
open FieldSysCommon
open scoped Classical

/-- The factor 2 is only needed at the prime 2. -/
theorem order_bound (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  let S := n.primeFactors
  have oddpart : (∏ p ∈ S.erase 2, p) ≤ (∏ p ∈ S.erase 2, (p - 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod ?_
    intro p hp
    obtain ⟨h2, hs⟩ := Finset.mem_erase.mp hp
    have h := (Nat.prime_of_mem_primeFactors hs).two_le
    have h' : 2 ≤ p - 1 := by omega
    rw [sq]
    exact le_trans (show p ≤ 2 * (p-1) by omega) (Nat.mul_le_mul_right _ h')
  have rad : (∏ p ∈ S, p) ≤ 2 * (∏ p ∈ S, (p - 1)) ^ 2 := by
    by_cases h : 2 ∈ S
    · rw [← S.prod_erase_mul (fun p => p) h, ← S.prod_erase_mul (fun p => p - 1) h]
      simpa [mul_comm] using Nat.mul_le_mul_left 2 oddpart
    · rw [Finset.erase_eq_of_notMem h] at oddpart
      omega
  rw [Nat.totient_eq_div_primeFactors_mul]
  let d := n / ∏ p ∈ S, p
  calc
    n = d * ∏ p ∈ S, p := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)).symm
    _ ≤ d^2 * (2 * (∏ p ∈ S, (p - 1))^2) :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) rad
    _ = _ := by change _ = 2 * (d * ∏ p ∈ S, (p - 1)) ^ 2; ring

variable {K : Type} [Field K] [NumberField K]
variable (a : K) {l : A}

theorem rank_bound (hm : minpoly ℚ a = pol l)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) : Module.finrank ℚ K ≤ l.length := by
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) a
  have eq := IntermediateField.adjoin.finrank hi
  change Module.finrank ℚ (IntermediateField.adjoin ℚ ({a} : Set K)).toSubalgebra = _ at eq
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    ha, hm] at eq
  change Module.finrank ℚ (⊤ : IntermediateField ℚ K) = _ at eq
  rw [IntermediateField.finrank_top'] at eq
  exact eq.le.trans (Polynomial.natDegree_le_of_degree_le (pol_degree_lt l).le)

theorem torsion_bound {c : K} (hc : IsOfFinOrder c) :
    orderOf c ≤ 2 * (Module.finrank ℚ K)^2 := by
  have pos := hc.orderOf_pos
  let : NeZero (orderOf c) := ⟨pos.ne'⟩
  let : NeZero ((orderOf c : ℕ) : K) := ⟨by exact_mod_cast pos.ne'⟩
  have h := minpoly.natDegree_le (A := ℚ) c
  rw [← (IsPrimitiveRoot.orderOf c).minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat pos), Polynomial.natDegree_cyclotomic] at h
  exact (order_bound _).trans (by gcongr)

theorem certify_injective {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {y c : K}
    (hy : y ≠ 0) (hc : c ≠ 0) (ht : ∀ i < 2 * d^2, c^(i+1) ≠ 1) :
    Function.Injective (fun i : ℕ => y * c^i) := by
  have step {i j : ℕ} (h : i < j) (e : y * c^i = y * c^j) : False := by
    have hpow : c^(j-i) = 1 := by
      rw [pow_sub₀ c hc h.le, ← mul_left_cancel₀ hy e, mul_inv_cancel₀ (pow_ne_zero _ hc)]
    have ho : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.mpr ⟨j-i, by omega, hpow⟩
    have hpos := ho.orderOf_pos
    have hb := (torsion_bound ho).trans (show 2 * (Module.finrank ℚ K)^2 ≤ 2 * d^2 by gcongr)
    exact ht (orderOf c - 1) (by omega) (by rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one])
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => step h e.symm) (le_of_not_gt fun h => step h e)

section Series
omit [NumberField K]

def series (v : List (K × K)) (i : ℕ) := (v.map fun t => t.1 * t.2^i).sum

def shift (b : K) (v : List (K × K)) := v.map fun t => (t.1 * (t.2 - b), t.2)

theorem shift_series (b : K) (v : List (K × K)) (i : ℕ) :
    series (shift b v) i = series v (i+1) - b * series v i := by
  induction v with
  | nil => simp [series, shift]
  | cons t v ih =>
    simp only [shift, series, List.map_cons, List.sum_cons] at *
    rw [ih, pow_succ]
    ring

/-- A length-bound for testing exponential series even with repeated or zero bases. -/
theorem zero_series (v : List (K × K)) (h : ∀ i < v.length, series v i = 0) :
    ∀ i, series v i = 0 := by
  cases v with
  | nil => simp [series]
  | cons t v =>
    have e (i : ℕ) :
        series (shift t.2 v) i = series (t :: v) (i + 1) - t.2 * series (t :: v) i := by
      rw [shift_series]
      simp only [series, List.map_cons, List.sum_cons, pow_succ]
      ring
    have hf : ∀ i, series (shift t.2 v) i = 0 :=
      zero_series (shift t.2 v) (by
        intro i hi
        simp only [shift, List.length_map] at hi
        rw [e, h _ (by simp; omega), h _ (by simp; omega), mul_zero, sub_zero])
    intro i
    induction i with
    | zero => exact h 0 (by simp)
    | succ i hi => simpa [hi] using (e i).symm.trans (hf i)
termination_by v.length
decreasing_by subst_vars; simp [shift]

theorem compare_series (u v : List (K × K))
    (h : ∀ i < u.length + v.length, series u i = series v i) :
    ∀ i, series u i = series v i := by
  let w := u ++ v.map fun t => (-t.1, t.2)
  have e (i : ℕ) : series w i = series u i - series v i := by
    simp [w, series, Function.comp_def, sub_eq_add_neg, List.sum_neg]
  have full := zero_series w (fun i hi => by
    rw [e, sub_eq_zero]
    exact h i (by simpa [w] using hi))
  exact fun i => sub_eq_zero.mp ((e i).symm.trans (full i))

end Series

def ev (a x : K) (p : P) :=
  (p.map fun t => val a t.1 * x^t.2.1 * x⁻¹^t.2.2).sum

def terms (a y c : K) (p : P) : List (K × K) :=
  p.map fun t => (val a t.1 * y^t.2.1 * y⁻¹^t.2.2, c^t.2.1 * c⁻¹^t.2.2)

theorem series_terms (y c : K) (p : P) (i : ℕ) :
    series (terms a y c p) i = ev a (y*c^i) p := by
  unfold ev series terms
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, mul_inv, mul_pow, inv_pow, ← pow_mul]
  rw [Nat.mul_comm t.2.1 i, Nat.mul_comm t.2.2 i]
  ring

abbrev B := List A
abbrev D := List B
abbrev Test := A × A → Bool

def gens (a : K) (s : B) : Set K :=
  (↑(s.map (val a)).toFinset : Set K) ∪ {x : K | IsIntegral ℤ x}

abbrev ringO (a : K) (s : B) := Algebra.adjoin ℤ (gens a s)

def plus (v : B) := v.foldr addA []
def times (v : B) := v.foldr mulA [1]
def expr (d : D) := plus (d.map times)
def allowed (a : K) (s : B) (d : D) :=
  ∀ m ∈ d, ∀ v ∈ m, val a v ∈ gens a s

lemma val_nil : val a [] = 0 := by simp [val, pol]
lemma val_one : val a [1] = 1 := by rw [val_cons, val_nil]; simp

lemma val_plus (v : B) : val a (plus v) = (v.map (val a)).sum := by
  induction v with
  | nil => exact val_nil a
  | cons x v ih => simp only [plus, List.foldr_cons, val_addA, List.map_cons, List.sum_cons] at *; rw [ih]

lemma val_times (v : B) : val a (times v) = (v.map (val a)).prod := by
  induction v with
  | nil => exact val_one a
  | cons x v ih => simp only [times, List.foldr_cons, val_mulA, List.map_cons, List.prod_cons] at *; rw [ih]

lemma val_expr (d : D) :
    val a (expr d) = (d.map fun m => (m.map (val a)).prod).sum := by
  simp [expr, val_plus, Function.comp_def, val_times]

lemma expr_sound {s : B} {d : D} (h : allowed a s d) : val a (expr d) ∈ ringO a s := by
  rw [val_expr]
  refine Subalgebra.list_sum_mem _ fun z hz => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hz
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact Algebra.subset_adjoin (h m hm v hv)

lemma expr_mul (d e : D) :
    val a (expr (d.flatMap fun m => e.map (m ++ ·))) = val a (expr d) * val a (expr e) := by
  simp only [val_expr]
  induction d with
  | nil => simp
  | cons m d ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons, add_mul]
    congr 1
    simp only [List.map_map, Function.comp_def, List.map_append, List.prod_append]
    exact List.sum_map_mul_left e (fun v => (v.map (val a)).prod) _

lemma expr_complete (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (s : B) {x : K}
    (hx : x ∈ ringO a s) : ∃ d : D, allowed a s d ∧ val a (expr d) = x := by
  have gen (z : K) (hz : z ∈ gens a s) :
      ∃ d : D, allowed a s d ∧ val a (expr d) = z := by
    obtain ⟨v, rfl⟩ := val_onto a ha z
    exact ⟨[[v]], by simpa [allowed] using hz, by simp [val_expr]⟩
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact gen z hz
  | algebraMap r => exact gen _ (Or.inr (isIntegral_algebraMap))
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨u ++ v, ?_, by simp [val_expr]⟩
    intro m hm
    exact (List.mem_append.mp hm).elim (hu m) (hv m)
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨u.flatMap (fun m => v.map (m ++ ·)), ?_, expr_mul a u v⟩
    intro m hm z hz
    obtain ⟨f, hf, hfm⟩ := List.mem_flatMap.mp hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfm
    exact (List.mem_append.mp hz).elim (hu f hf z) (hv g hg z)

def accurate (a : K) (l : A) (g : Test) :=
  ∀ x : A, g (l,x) = true ↔ IsIntegral ℤ (val a x)

def witness (g : Test) (l : A) (s : B) (x : A) (d : D) : Bool :=
  eqA l (expr d) x && d.all fun m => m.all fun v =>
    g (l,v) || s.any (fun u => eqA l u v)

abbrev Item := A × A × D × D
abbrev Row := D × List Item
abbrev Duo := A × A
abbrev Input := A × B × List P × Option A
abbrev DataC := Duo × Duo × List Row

def readItem (a : K) (t : Item) := (val a t.1, val a t.2.1)

def regular (R : Subalgebra ℤ K) (t : K × K) :=
  t.2 ∈ R ∧ t.1 * (t.2 - 1) ∈ R

def acceptable (g : Test) (l : A) (s : B) (t : Item) :=
  witness g l s t.2.1 t.2.2.1 &&
    witness g l s (mulA t.1 (addA t.2.1 [-1])) t.2.2.2

section Check
variable {g : Test} (hm : minpoly ℚ a = pol l)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (hg : accurate a l g)
include hm hg

theorem witness_spec (s : B) (x : A) (d : D) :
    witness g l s x d = true ↔ val a (expr d) = val a x ∧ allowed a s d := by
  simp only [witness, Bool.and_eq_true, eqA_iff a hm, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true, hg _, allowed, gens, Set.mem_union, Set.mem_ofPred_eq,
    SetLike.mem_coe, List.mem_toFinset, List.mem_map]
  simp [or_comm]

theorem witness_sound (s : B) (x : A) (d : D) (h : witness g l s x d = true) :
    val a x ∈ ringO a s := by
  obtain ⟨e, h⟩ := (witness_spec a hm hg s x d).mp h
  exact e ▸ expr_sound a h

include ha in
theorem witness_complete (s : B) (x : A) (h : val a x ∈ ringO a s) :
    ∃ d : D, witness g l s x d = true := by
  obtain ⟨d, h₁, h₂⟩ := expr_complete a ha s h
  exact ⟨d, (witness_spec a hm hg s x d).mpr ⟨h₂,h₁⟩⟩

theorem item_sound (s : B) (t : Item) (h : acceptable g l s t = true) :
    regular (ringO a s) (readItem a t) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨witness_sound a hm hg _ _ _ h₁, ?_⟩
  simpa [readItem, val_mulA, val_addA, val_cons, val_nil, sub_eq_add_neg] using
    witness_sound a hm hg _ _ _ h₂

include ha in
theorem list_complete (s : B) (v : List (K × K)) (h : ∀ t ∈ v, regular (ringO a s) t) :
    ∃ u : List Item, u.map (readItem a) = v ∧ u.all (acceptable g l s) = true := by
  induction v with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons t v ih =>
    obtain ⟨u, hu, hgood⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨x,y⟩ := t
    obtain ⟨b,rfl⟩ := val_onto a ha x
    obtain ⟨c,rfl⟩ := val_onto a ha y
    have hh := h _ List.mem_cons_self
    obtain ⟨e, he⟩ := witness_complete a hm ha hg s c hh.1
    obtain ⟨f, hf⟩ := witness_complete a hm ha hg s (mulA b (addA c [-1]))
      (by simpa [val_mulA, val_addA, val_cons, val_nil, sub_eq_add_neg] using hh.2)
    exact ⟨(b,c,e,f) :: u, by simp [hu, readItem], by simp [acceptable, he, hf, hgood]⟩

end Check

def walk (z : Duo) (i : ℕ) : A := mulA z.1 (powA z.2 i)
def readSum (u : List Item) (i : ℕ) : A :=
  plus (u.map fun t => mulA t.1 (powA t.2.1 i))

def rowTest (g : Test) (l : A) (s : B) (z w : Duo) (p : P) (r : Row) : Bool :=
  witness g l s (evalPolyA p z.1 w.1) r.1 &&
  r.2.all (acceptable g l s) &&
  (List.range (p.length + r.2.length)).all fun i =>
    eqA l (evalPolyA p (walk z i) (walk w i)) (readSum r.2 i)

def pairInv (a : K) (z w : Duo) :=
  val a w.1 = (val a z.1)⁻¹ ∧ val a w.2 = (val a z.2)⁻¹

def certified (a : K) (s : B) (p : P) (y c : K) :=
  ev a y p ∈ ringO a s ∧ ∃ v : List (K × K),
    (∀ t ∈ v, regular (ringO a s) t) ∧ ∀ i : ℕ, ev a (y*c^i) p = series v i

lemma readSum_eq (u : List Item) (i : ℕ) :
    val a (readSum u i) = series (u.map (readItem a)) i := by
  simp [readSum, series, val_plus, Function.comp_def, val_mulA, val_powA, readItem]

lemma walk_eq {z w : Duo} (hi : pairInv a z w) (p : P) (i : ℕ) :
    val a (evalPolyA p (walk z i) (walk w i)) = ev a (val a z.1 * val a z.2^i) p := by
  simp only [val_evalPolyA, walk, val_mulA, val_powA, hi.1, hi.2, ev, mul_inv, inv_pow]

section Check
variable {g : Test} (hm : minpoly ℚ a = pol l)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (hg : accurate a l g)
include hm hg

theorem row_sound {s : B} {z w : Duo} (hi : pairInv a z w) {p : P} {r : Row}
    (h : rowTest g l s z w p r = true) : certified a s p (val a z.1) (val a z.2) := by
  simp only [rowTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    eqA_iff a hm, walk_eq a hi, readSum_eq] at h
  refine ⟨?_, r.2.map (readItem a), ?_, ?_⟩
  · simpa only [val_evalPolyA, hi.1, ev] using witness_sound a hm hg _ _ _ h.1.1
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact item_sound a hm hg s u (h.1.2 u hu)
  · intro i
    rw [← series_terms]
    apply compare_series _ _ _ i
    intro j hj
    rw [series_terms]
    exact h.2 j (by simpa only [terms, List.length_map] using hj)

include ha in
theorem row_complete {s : B} {z w : Duo} (hi : pairInv a z w) {p : P}
    (h : certified a s p (val a z.1) (val a z.2)) :
    ∃ r, rowTest g l s z w p r = true := by
  obtain ⟨hy, v, hv, he⟩ := h
  obtain ⟨u, rfl, hu⟩ := list_complete a hm ha hg s v hv
  obtain ⟨d, hd⟩ := witness_complete a hm ha hg s (evalPolyA p z.1 w.1)
    (by simpa only [val_evalPolyA, hi.1, ev] using hy)
  refine ⟨(d,u), ?_⟩
  simp only [rowTest, hd, hu, Bool.and_self, Bool.true_and, List.all_eq_true, eqA_iff a hm,
    walk_eq a hi, readSum_eq]
  exact fun i _ => he i

end Check

def substA (t x : A) := x.foldr (fun q z => addA [q] (mulA z t)) []
def normTest (l : A) (b : Option A) (x : A) : Bool :=
  b.casesOn true (fun t => eqA l (mulA x (substA t x)) [1])
def invTest (l x y : A) : Bool := eqA l (mulA x y) [1]
def longTest (l x : A) :=
  (List.range (2 * (l.length * l.length))).all (fun i => !eqA l (powA x (i+1)) [1])

def test (g : Test) (u : Input) (v : DataC) :=
  let l := u.1
  let s := u.2.1
  let F := u.2.2.1
  let b := u.2.2.2
  let z := v.1
  let w := v.2.1
  invTest l z.1 w.1 && invTest l z.2 w.2 && longTest l z.2 &&
    normTest l b z.1 && normTest l b z.2 &&
    F.all fun p => v.2.2.any (rowTest g l s z w p)

variable {s : B} {F : List P} {b : Option A} {σ : K ≃ₐ[ℚ] K}

lemma subst_eq {t : A} (ht : val a t = σ a) (x : A) :
    val a (substA t x) = σ (val a x) := by
  induction x with
  | nil => simp [substA, val_nil]
  | cons q x ih =>
    change val a (addA [q] (mulA (substA t x) t)) = _
    rw [val_addA, val_mulA, ih, ht, val_cons, val_nil, zero_mul, add_zero, val_cons,
      map_add, map_mul, σ.commutes]

lemma norm_spec (hm : minpoly ℚ a = pol l) (hb : ∀ t ∈ b, val a t = σ a ∧ σ a ≠ a)
    (x : A) : normTest l b x = true ↔ (b.isSome = true → val a x * σ (val a x) = 1) := by
  cases b with
  | none => simp [normTest]
  | some t =>
    have ht := (hb t rfl).1
    simp [normTest, eqA_iff a hm, val_mulA, val_one, subst_eq a ht]

lemma inv_spec (hm : minpoly ℚ a = pol l) (x y : A) :
    invTest l x y = true ↔ val a x * val a y = 1 := by
  rw [invTest, eqA_iff a hm, val_mulA, val_one]

lemma long_spec (hm : minpoly ℚ a = pol l) (x : A) :
    longTest l x = true ↔ ∀ i < 2 * l.length^2, val a x^(i+1) ≠ 1 := by
  simp [longTest, List.all_eq_true, sq, ← Bool.not_eq_true, eqA_iff a hm, val_powA, val_one]

def target (a : K) (s : B) (F : List P) (b : Option A) (σ : K ≃ₐ[ℚ] K) (y c : K) :=
  (y ≠ 0 ∧ (b.isSome = true → y * σ y = 1) ∧ ∀ p ∈ F, ev a y p ∈ ringO a s) ∧
  Function.Injective (fun n : ℕ => y*c^n) ∧
  (∀ n : ℕ, y*c^n ≠ 0 ∧ (b.isSome = true → (y*c^n)*σ (y*c^n) = 1)) ∧
  ∀ p ∈ F, ∃ u : List (K × K), (∀ t ∈ u, regular (ringO a s) t) ∧
    ∀ n : ℕ, ev a (y*c^n) p = series u n

section Certificate
variable {g : Test} (hm : minpoly ℚ a = pol l)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (hg : accurate a l g)
    (hb : ∀ t ∈ b, val a t = σ a ∧ σ a ≠ a)
include hm ha hg hb

theorem sound {v : DataC} (h : test g (l,s,F,b) v = true) :
    target a s F b σ (val a v.1.1) (val a v.1.2) := by
  rcases v with ⟨z,w,rows⟩
  simp only [test, Bool.and_eq_true, inv_spec a hm, norm_spec a hm hb, long_spec a hm,
    List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ey,ec⟩,ht⟩,ny⟩,nc⟩,hr⟩ := h
  have hy := left_ne_zero_of_mul_eq_one ey
  have hc := left_ne_zero_of_mul_eq_one ec
  have hi : pairInv a z w :=
    ⟨(inv_eq_of_mul_eq_one_right ey).symm, (inv_eq_of_mul_eq_one_right ec).symm⟩
  have spec (p : P) (hp : p ∈ F) : certified a s p (val a z.1) (val a z.2) := by
    obtain ⟨r, _, h⟩ := hr p hp
    exact row_sound a hm hg hi h
  refine ⟨⟨hy,ny,fun p hp => (spec p hp).1⟩,
    certify_injective (rank_bound a hm ha) hy hc ht, ?_, fun p hp => (spec p hp).2⟩
  intro n
  refine ⟨mul_ne_zero hy (pow_ne_zero n hc), fun he => ?_⟩
  rw [map_mul, map_pow, mul_mul_mul_comm, ← mul_pow, ny he, nc he, one_pow, one_mul]

theorem complete {y c : K} (h : target a s F b σ y c) :
    ∃ v : DataC, test g (l,s,F,b) v = true := by
  obtain ⟨Y,inj,termsOK,repr⟩ := h
  have hc : c ≠ 0 := by
    intro h0
    exact (by decide : (1 : ℕ) ≠ 2) (inj (by simp [h0]))
  have nc (he : b.isSome = true) : c * σ c = 1 := by
    have h := (termsOK 1).2 he
    rwa [pow_one, map_mul, mul_mul_mul_comm, Y.2.1 he, one_mul] at h
  obtain ⟨u, rfl⟩ := val_onto a ha y
  obtain ⟨v, rfl⟩ := val_onto a ha c
  obtain ⟨u', hu'⟩ := val_onto a ha (val a u)⁻¹
  obtain ⟨v', hv'⟩ := val_onto a ha (val a v)⁻¹
  have hi : pairInv a (u,v) (u',v') := ⟨hu',hv'⟩
  have each (p : P) (hp : p ∈ F) := row_complete a hm ha hg hi
    (show certified a s p (val a u) (val a v) from ⟨Y.2.2 p hp, repr p hp⟩)
  choose! row good using each
  refine ⟨((u,v),(u',v'),F.map row), ?_⟩
  simp only [test, Bool.and_eq_true, inv_spec a hm, norm_spec a hm hb, long_spec a hm,
    List.all_eq_true, List.any_eq_true, hu', hv', mul_inv_cancel₀ Y.1, mul_inv_cancel₀ hc]
  refine ⟨⟨⟨⟨⟨trivial,trivial⟩, ?_⟩, Y.2.1⟩, nc⟩, fun p hp => ⟨row p, List.mem_map_of_mem hp, good p hp⟩⟩
  intro i _ e
  have : i + 1 = 0 := inj (by simp only [e, pow_zero])
  omega

end Certificate

section Effectivity
open Computable
variable {X : Type} [Primcodable X]

lemma eqC {l x y : X → A} (cl : Computable l) (cx : Computable x) (cy : Computable y) :
    Computable (fun v => eqA (l v) (x v) (y v)) :=
  eqAC.comp (g := fun v => (l v,x v,y v)) (cl.pair (cx.pair cy))

lemma andC {f g : X → Bool} (cf : Computable f) (cg : Computable g) :
    Computable (fun v => f v && g v) := Primrec.and.to_comp.comp cf cg

lemma plusC : Computable plus :=
  foldC Computable.id (const []) (addAC.comp (fst.comp snd) (snd.comp snd)).to₂

lemma timesC : Computable times :=
  foldC Computable.id (const [1]) (mulAC.comp (fst.comp snd) (snd.comp snd)).to₂

lemma exprC : Computable expr :=
  plusC.comp (mapC Computable.id (timesC.comp snd).to₂)

variable {g : Test} {l : X → A} {s : X → B}

lemma witnessC {x : X → A} {d : X → D}
    (cg : Computable g) (cl : Computable l) (cs : Computable s)
    (cx : Computable x) (cd : Computable d) :
    Computable (fun v => witness g (l v) (s v) (x v) (d v)) := by
  unfold witness
  refine andC (eqC cl (exprC.comp cd) cx) (allC cd (Computable₂.mk ?_))
  refine allC snd (Computable₂.mk ?_)
  refine Primrec.or.to_comp.comp (cg.comp ((cl.comp (fst.comp fst)).pair snd))
    (anyC (cs.comp (fst.comp fst)) (Computable₂.mk ?_))
  exact eqC (cl.comp (fst.comp (fst.comp fst))) snd (snd.comp fst)

lemma acceptableC {t : X → Item} (cg : Computable g) (cl : Computable l)
    (cs : Computable s) (ct : Computable t) :
    Computable (fun v => acceptable g (l v) (s v) (t v)) := by
  have c := fst.comp (snd.comp ct)
  exact andC (witnessC cg cl cs c (fst.comp (snd.comp (snd.comp ct))))
    (witnessC cg cl cs (mulAC.comp (fst.comp ct) (addAC.comp c (const [-1])))
      (snd.comp (snd.comp (snd.comp ct))))

lemma walkC {z : X → Duo} {i : X → ℕ} (cz : Computable z) (ci : Computable i) :
    Computable (fun x => walk (z x) (i x)) :=
  mulAC.comp (fst.comp cz) (powAC.comp (snd.comp cz) ci)

lemma readSumC {u : X → List Item} {i : X → ℕ} (cu : Computable u) (ci : Computable i) :
    Computable (fun x => readSum (u x) (i x)) :=
  plusC.comp (mapC cu (mulAC.comp (fst.comp snd)
    (powAC.comp (fst.comp (snd.comp snd)) (ci.comp fst))).to₂)

lemma polyC {p : X → P} {x y : X → A} (cp : Computable p)
    (cx : Computable x) (cy : Computable y) :
    Computable (fun v => evalPolyA (p v) (x v) (y v)) :=
  evalPolyAC.comp (g := fun v => (x v,y v)) (cx.pair cy) cp

lemma rowC {z w : X → Duo} {p : X → P} {r : X → Row}
    (cg : Computable g) (cl : Computable l) (cs : Computable s)
    (cz : Computable z) (cw : Computable w) (cp : Computable p) (cr : Computable r) :
    Computable (fun v => rowTest g (l v) (s v) (z v) (w v) (p v) (r v)) := by
  unfold rowTest
  refine andC (andC (witnessC cg cl cs
    (polyC cp (fst.comp cz) (fst.comp cw)) (fst.comp cr))
    (allC (snd.comp cr) (Computable₂.mk ?_))) (allC ?_ (Computable₂.mk ?_))
  · exact acceptableC cg (cl.comp fst) (cs.comp fst) snd
  · exact Primrec.list_range.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.list_length.to_comp.comp cp) (Primrec.list_length.to_comp.comp (snd.comp cr)))
  · exact eqC (cl.comp fst) (polyC (cp.comp fst)
      (walkC (cz.comp fst) snd) (walkC (cw.comp fst) snd))
      (readSumC (snd.comp (cr.comp fst)) snd)

lemma substC {t x : X → A} (ct : Computable t) (cx : Computable x) :
    Computable (fun v => substA (t v) (x v)) := by
  unfold substA
  refine foldC (b := fun v q => addA [q.1] (mulA q.2 (t v))) cx (const ([] : A)) (Computable₂.mk ?_)
  exact addAC.comp (list_cons.comp (fst.comp snd) (const []))
    (mulAC.comp (snd.comp snd) (ct.comp fst))

lemma normC {b : X → Option A} {x : X → A} (cl : Computable l)
    (cb : Computable b) (cx : Computable x) :
    Computable (fun v => normTest (l v) (b v) (x v)) := by
  unfold normTest
  refine option_casesOn cb (const true) (Computable₂.mk ?_)
  exact eqC (cl.comp fst) (mulAC.comp (cx.comp fst) (substC snd (cx.comp fst))) (const [1])

lemma invC {x y : X → A} (cl : Computable l) (cx : Computable x) (cy : Computable y) :
    Computable (fun v => invTest (l v) (x v) (y v)) :=
  eqC cl (mulAC.comp cx cy) (const [1])

lemma longC {x : X → A} (cl : Computable l) (cx : Computable x) :
    Computable (fun v => longTest (l v) (x v)) := by
  have c := Primrec.list_length.to_comp.comp cl
  unfold longTest
  refine allC (Primrec.list_range.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (const 2) (Primrec.nat_mul.to_comp.comp c c))) (Computable₂.mk ?_)
  exact Primrec.not.to_comp.comp (eqC (cl.comp fst)
    (powAC.comp (cx.comp fst) (Primrec.succ.to_comp.comp snd)) (const [1]))

lemma testC (cg : Computable g) : Computable₂ (test g) := by
  refine Computable₂.mk ?_
  unfold test
  dsimp only
  have cl : Computable (fun v : Input × DataC => v.1.1) := fst.comp fst
  have cz : Computable (fun v : Input × DataC => v.2.1) := fst.comp snd
  have cw : Computable (fun v : Input × DataC => v.2.2.1) := fst.comp (snd.comp snd)
  have cs : Computable (fun v : Input × DataC => v.1.2.1) := fst.comp (snd.comp fst)
  have cb : Computable (fun v : Input × DataC => v.1.2.2.2) :=
    snd.comp (snd.comp (snd.comp fst))
  refine andC (andC (andC (andC (andC (invC cl (fst.comp cz) (fst.comp cw))
    (invC cl (snd.comp cz) (snd.comp cw))) (longC cl (snd.comp cz)))
    (normC cl cb (fst.comp cz))) (normC cl cb (snd.comp cz)))
    (allC (fst.comp (snd.comp (snd.comp fst))) (Computable₂.mk ?_))
  refine anyC (snd.comp (snd.comp (snd.comp fst))) (Computable₂.mk ?_)
  exact rowC cg (cl.comp (fst.comp fst)) (cs.comp (fst.comp fst))
    (cz.comp (fst.comp fst)) (cw.comp (fst.comp fst)) (snd.comp fst) snd

end Effectivity

end LaurentCertificate
end

theorem Conjectures.CenterManuscripts.LaurentCertificateEnumeration : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let orbit := fun {K : Type} [Field K] (R : Subalgebra ℤ K) (U : List (K × K)) (n : ℕ) => (U.map (fun t => t.1 * t.2^n)).sum; let ok := fun {K : Type} [Field K] (R : Subalgebra ℤ K) (U : List (K × K)) => ∀ t ∈ U, t.2 ∈ R ∧ t.1 * (t.2 - 1) ∈ R; ∃ g : A × B × List P × Option A →. (A × A), Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → let Y := {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s}; (∃ y c : K, y ∈ Y ∧ Function.Injective (fun n : ℕ => y*c^n) ∧ (∀ n : ℕ, y*c^n ≠ 0 ∧ (b.isSome = true → (y*c^n) * σ (y*c^n) = 1)) ∧ ∀ p ∈ F, ∃ U : List (K × K), ok (O a s) U ∧ ∀ n : ℕ, ev a (y*c^n,(y*c^n)⁻¹) p = orbit (O a s) U n) → ∃ r ∈ g (l,s,F,b), let y := val a r.1; let c := val a r.2; y ∈ Y ∧ Function.Injective (fun n : ℕ => y*c^n) ∧ (∀ n : ℕ, y*c^n ≠ 0 ∧ (b.isSome = true → (y*c^n) * σ (y*c^n) = 1)) ∧ ∀ p ∈ F, ∃ U : List (K × K), ok (O a s) U ∧ ∀ n : ℕ, ev a (y*c^n,(y*c^n)⁻¹) p = orbit (O a s) U n) := by
  classical
  intro A P pol valid val Z B T S R O ev orbit ok
  obtain ⟨g, cg, hg⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨f, cf, spec⟩ := FieldSysCommon.search (LaurentCertificate.testC cg)
  refine ⟨fun u => (f u).map Prod.fst, cf.map (Computable.fst.comp Computable.snd).to₂, ?_⟩
  intro K _ _ a l hl s F b σ _ hb Y
  rintro ⟨y,c,hy⟩
  have acc : LaurentCertificate.accurate a l g := hg K a l hl
  have hex := LaurentCertificate.complete a hl.1 hl.2 acc hb
    (show LaurentCertificate.target a s F b σ y c from hy)
  obtain ⟨v, hv, htest⟩ := spec (l,s,F,b) hex
  exact ⟨v.1, Part.mem_map Prod.fst hv, LaurentCertificate.sound a hl.1 hl.2 acc hb htest⟩
