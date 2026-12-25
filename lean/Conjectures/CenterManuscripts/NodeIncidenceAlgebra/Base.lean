import Mathlib
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H06RiemannRoch
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H08Constant
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H09Fibre
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H10Basic

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

abbrev Input := List (ℤ × ℕ × ℕ)
abbrev K := AlgebraicClosure ℚ
abbrev RatMap := Input × Input × Input

def poly (l : Input) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

def polyQ (l : Input) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (poly l)

def polyK (l : Input) : MvPolynomial (Fin 2) K :=
  MvPolynomial.map (Int.castRingHom K) (poly l)

def Z (l : Input) : Set (ℚ × ℚ) :=
  {u : ℚ × ℚ | aeval ![u.1, u.2] (poly l) = 0}

def absq (l : Input) : Prop :=
  Irreducible (polyK l)

def high (l : Input) : Prop :=
  Irreducible (polyK l) ∧
    ∀ E : WeierstrassCurve K, ∀ [_h : E.IsElliptic],
      ∀ x y : E.toAffine.FunctionField,
        aeval ![x, y] (poly l) = 0 → IsAlgebraic K x ∧ IsAlgebraic K y

def par (l : Input) : Prop :=
  ∃ x y : RatFunc K, aeval ![x, y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)

def one (l : Input) : Prop :=
  absq l ∧ ¬ high l ∧ ¬ par l

def bad (l : Input) (u : ℚ × ℚ) : Prop :=
  u ∈ Z l ∧ ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i (poly l)) = 0

def ev (l : Input) (u : K × K) : K :=
  aeval ![u.1, u.2] (poly l)

def U (l : Input) (p : RatMap) : Set (K × K) :=
  {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}

def act (p : RatMap) (u : K × K) : K × K :=
  (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u)

def iso (l w : Input) (p q : RatMap) : Prop :=
  (U l p).Nonempty ∧ (U w q).Nonempty ∧
    (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧
    (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u)

def singSet (w : Input) : Set (K × K) :=
  {u : K × K | ev w u = 0 ∧ ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i (poly w)) = 0}

def excSet (l : Input) (p : RatMap) : Set (ℚ × ℚ) :=
  Z l ∩ Z p.1

def balanced (l w : Input) (p q : RatMap) (B : List (ℚ × ℚ)) : Prop :=
  (∀ u ∈ B, u ∈ excSet l p) ∧ {u | u ∈ excSet l p ∧ u ∉ B}.ncard = (excSet w q).ncard

def target (l : Input) (B : List (ℚ × ℚ)) (n : ℕ) (e : Bool) (w : Input) : Prop :=
  absq w ∧ (poly w).totalDegree = n ∧
    ∃ p q, iso l w p q ∧ (e = true → (∀ u, ¬ bad w u) → balanced l w p q B)

lemma polyK_eq_map_polyQ (l : Input) :
    polyK l = MvPolynomial.map (algebraMap ℚ K) (polyQ l) := by
  unfold polyK polyQ
  rw [MvPolynomial.map_map]
  congr 1

lemma totalDegree_map_eq_of_injective {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  congr 1
  ext m
  simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, map_eq_zero_iff f hf]

lemma totalDegree_polyQ (l : Input) : (polyQ l).totalDegree = (poly l).totalDegree :=
  totalDegree_map_eq_of_injective Int.cast_injective (poly l)

lemma totalDegree_polyK (l : Input) : (polyK l).totalDegree = (poly l).totalDegree :=
  totalDegree_map_eq_of_injective Int.cast_injective (poly l)

lemma represent_poly_int (p : MvPolynomial (Fin 2) ℤ) : ∃ l : Input, poly l = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨[(a, 0, 0)], by simp [poly]⟩
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨u ++ v, by simp [poly]⟩
  | mul_X p i hp =>
    obtain ⟨u, rfl⟩ := hp
    fin_cases i
    · refine ⟨u.map fun t => (t.1, t.2.1 + 1, t.2.2), ?_⟩
      induction u with
      | nil => simp [poly]
      | cons a u ih =>
        unfold poly at ih ⊢
        simp only [List.map_cons, List.sum_cons, ih, pow_succ, add_mul,
          show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        congr 1
        ring
    · refine ⟨u.map fun t => (t.1, t.2.1, t.2.2 + 1), ?_⟩
      induction u with
      | nil => simp [poly]
      | cons a u ih =>
        unfold poly at ih ⊢
        simp only [List.map_cons, List.sum_cons, ih, pow_succ, add_mul]
        congr 1
        exact (mul_assoc _ _ _).symm

lemma represent_poly_rat (p : MvPolynomial (Fin 2) ℚ) :
    ∃ (l : Input) (c : ℚ), c ≠ 0 ∧ p = C c * polyQ l := by
  let D : ℕ := ∏ m ∈ p.support, (p.coeff m).den
  have hDpos : 0 < D := Finset.prod_pos fun m _ => (p.coeff m).pos
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  let q : MvPolynomial (Fin 2) ℤ :=
    ∑ m ∈ p.support, monomial m (((D : ℚ) * p.coeff m).num)
  have hq : MvPolynomial.map (Int.castRingHom ℚ) q = C (D : ℚ) * p := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_map, coeff_C_mul]
    simp only [q, coeff_sum, coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m (fun b _ hbm => ite_eq_right hbm) (fun h => (h hm).elim),
        ite_eq_left rfl]
      have hdvd : (p.coeff m).den ∣ D := Finset.dvd_prod_of_mem _ hm
      obtain ⟨k, hk⟩ := hdvd
      have hrat : (D : ℚ) * p.coeff m = ((k : ℤ) * (p.coeff m).num : ℤ) := by
        rw [hk, Nat.cast_mul, mul_assoc, mul_comm (k : ℚ), ← mul_assoc,
          mul_comm ((p.coeff m).den : ℚ), Rat.mul_den_eq_num]
        push_cast
        ring
      rw [hrat, Rat.num_intCast]
      simp
    · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (fun h => hm (by rw [← h]; exact hb)))]
      rw [notMem_support_iff.mp hm, mul_zero, map_zero]
  obtain ⟨l, hl⟩ := represent_poly_int q
  refine ⟨l, (D : ℚ)⁻¹, inv_ne_zero hDne, ?_⟩
  rw [polyQ, hl, hq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hDne, map_one, one_mul]

lemma isUnit_iff_totalDegree_zero {F : Type*} [Field F] {p : MvPolynomial (Fin 2) F}
    (hp : p ≠ 0) : IsUnit p ↔ p.totalDegree = 0 := by
  constructor
  · intro hu
    obtain ⟨u, rfl⟩ := hu
    have hmul := congrArg MvPolynomial.totalDegree u.mul_inv
    rw [totalDegree_mul_of_isDomain hp (Units.ne_zero u⁻¹), totalDegree_one] at hmul
    omega
  · intro h0
    have hC := totalDegree_eq_zero_iff_eq_C.mp h0
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [hC, h, map_zero])
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr hc).map C

lemma irreducible_of_map_field {F E : Type*} [Field F] [Field E] {f : F →+* E}
    {p : MvPolynomial (Fin 2) F} (h : Irreducible (MvPolynomial.map f p)) : Irreducible p := by
  have hp0 : p ≠ 0 := fun h0 => h.ne_zero (by rw [h0, map_zero])
  have hdeg : ∀ q : MvPolynomial (Fin 2) F, (MvPolynomial.map f q).totalDegree = q.totalDegree :=
    totalDegree_map_eq_of_injective f.injective
  refine ⟨fun hu => h.not_isUnit (hu.map _), fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h0 => hp0 (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => hp0 (by rw [hab, h0, mul_zero])
  rcases h.isUnit_or_isUnit (by rw [hab, map_mul]) with hu | hu
  · left
    rw [isUnit_iff_totalDegree_zero ha0, ← hdeg a]
    exact (isUnit_iff_totalDegree_zero (fun h0 =>
      ha0 (MvPolynomial.map_injective f f.injective (h0.trans (map_zero _).symm)))).mp hu
  · right
    rw [isUnit_iff_totalDegree_zero hb0, ← hdeg b]
    exact (isUnit_iff_totalDegree_zero (fun h0 =>
      hb0 (MvPolynomial.map_injective f f.injective (h0.trans (map_zero _).symm)))).mp hu

lemma irreducible_polyQ_of_absq {l : Input} (h : absq l) : Irreducible (polyQ l) := by
  have h' : Irreducible (MvPolynomial.map (algebraMap ℚ K) (polyQ l)) :=
    (polyK_eq_map_polyQ l) ▸ h
  exact irreducible_of_map_field h'

lemma aeval_polyK_eq_aeval_poly {E : Type*} [CommRing E] [Algebra K E]
    (l : Input) (x : Fin 2 → E) :
    aeval x (polyK l) = aeval x (poly l) := by
  rw [polyK, aeval_def, eval₂_map, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

lemma aeval_polyQ_eq_aeval_poly {E : Type*} [CommRing E] [Algebra ℚ E]
    (l : Input) (x : Fin 2 → E) :
    aeval x (polyQ l) = aeval x (poly l) := by
  rw [polyQ, aeval_def, eval₂_map, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

lemma collapse_rat_poly {m : ℕ} (b : MvPolynomial (Fin m) K) (hb : b ≠ 0) :
    ∃ b₀ : MvPolynomial (Fin m) ℚ, b₀ ≠ 0 ∧
      ∀ x : Fin m → ℚ, MvPolynomial.eval x b₀ ≠ 0 →
        MvPolynomial.eval (fun i => algebraMap ℚ K (x i)) b ≠ 0 := by
  classical
  let S : Submodule ℚ K := Submodule.span ℚ (↑b.coeffs : Set K)
  have : FiniteDimensional ℚ S := Module.Finite.span_of_finite ℚ (Finset.finite_toSet b.coeffs)
  let e := Module.finBasis ℚ S
  have hmem : ∀ s : Fin m →₀ ℕ, b.coeff s ∈ S := by
    intro s
    by_cases hs : s ∈ b.support
    · exact Submodule.subset_span (mem_coeffs_iff.mpr ⟨s, hs, rfl⟩)
    · rw [notMem_support_iff.mp hs]
      exact S.zero_mem
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, b.coeff s₀ ≠ 0 := by
    by_contra! hh
    exact hb (MvPolynomial.ext _ _ fun s => by simpa using hh s)
  have hv₀ : e.repr ⟨b.coeff s₀, hmem s₀⟩ ≠ 0 := by
    intro h0
    apply hs₀
    exact congrArg Subtype.val ((e.repr.map_eq_zero_iff).mp h0)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, e.repr ⟨b.coeff s₀, hmem s₀⟩ j₀ ≠ 0 := by
    by_contra! hh
    exact hv₀ (Finsupp.ext hh)
  let φ : S →ₗ[ℚ] ℚ := (Finsupp.lapply j₀).comp e.repr.toLinearMap
  let b₀ : MvPolynomial (Fin m) ℚ :=
    ∑ s ∈ b.support, monomial s (φ ⟨b.coeff s, hmem s⟩)
  refine ⟨b₀, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin m) ℚ => p.coeff s₀) h0
    rw [AddMonoidAlgebra.coeff_zero] at hc
    have hsm : s₀ ∈ b.support := MvPolynomial.mem_support_iff.mpr hs₀
    simp only [b₀, coeff_sum, coeff_monomial] at hc
    rw [Finset.sum_eq_single s₀ (fun t _ ht => ite_eq_right ht) (fun h => (h hsm).elim),
      ite_eq_left rfl] at hc
    exact hj₀ hc
  · intro x hx hzero
    apply hx
    have hsum : ∑ s ∈ b.support,
        (s.prod fun i k => x i ^ k) • (⟨b.coeff s, hmem s⟩ : S) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      rw [← hzero, eval_eq']
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.smul_def, mul_comm]
      congr 1
      simp [map_prod, map_pow]
    have hφ := congrArg φ hsum
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hφ
    rw [eval_eq']
    have hsub : b₀.support ⊆ b.support := by
      intro s hs
      rw [MvPolynomial.mem_support_iff] at hs
      by_contra hns
      apply hs
      simp only [b₀, coeff_sum, coeff_monomial]
      exact Finset.sum_eq_zero fun t ht => ite_eq_right (fun h => hns (by rw [← h]; exact ht))
    rw [Finset.sum_subset hsub (fun s _ hs => by rw [notMem_support_iff.mp hs, zero_mul])]
    rw [← hφ]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [b₀, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single s (fun t _ ht => ite_eq_right ht) (fun h => (h hs).elim),
      ite_eq_left rfl, mul_comm]
    congr 1
    exact (Finsupp.prod_fintype s (fun i k => x i ^ k) (fun _ => pow_zero _)).symm

lemma three_le_totalDegree_of_one {l : Input} (h : one l) : 3 ≤ (poly l).totalDegree := by
  by_contra hlt
  have hdeg : (poly l).totalDegree ≤ 2 := by omega
  have coeff2 : ∃ a b c d e f : ℤ,
      poly l = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
        C d * X 0 + C e * X 1 + C f := by
    let p := poly l
    let c (i j : ℕ) (m : Fin 2 →₀ ℕ) := if m 0 = i ∧ m 1 = j then p.coeff m else 0
    let a (i j : ℕ) := ∑ m ∈ p.support, c i j m
    refine ⟨a 2 0, a 1 1, a 0 2, a 1 0, a 0 1, a 0 0, ?_⟩
    refine (MvPolynomial.as_sum p).trans ?_
    simp only [a, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hd := (le_totalDegree hm).trans hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [c]
    generalize m 0 = i, m 1 = j at hd ⊢
    have h0 : i ≤ 2 := by omega
    have h1 : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> simp [mul_assoc] at hd ⊢
  obtain ⟨a, b, c, d, e, f, hp⟩ := coeff2
  have good : (a : K) ≠ 0 ∨ (b : K) ≠ 0 ∨ (c : K) ≠ 0 ∨ (d : K) ≠ 0 ∨ (e : K) ≠ 0 := by
    by_contra! hh
    simp only [Int.cast_eq_zero] at hh
    obtain ⟨ha, hb, hc, hd, he⟩ := hh
    have hi := h.1
    change Irreducible (MvPolynomial.map (Int.castRingHom K) (poly l)) at hi
    simp only [hp, ha, hb, hc, hd, he, map_zero, zero_mul, zero_add, map_C] at hi
    by_cases hf : Int.castRingHom K f = 0
    · rw [hf, map_zero] at hi
      exact hi.ne_zero rfl
    · exact hi.not_isUnit ((isUnit_iff_ne_zero.mpr hf).map C)
  let A := algebraMap K (RatFunc K)
  let u : RatFunc K := RatFunc.X
  have hu : Transcendental K u := RatFunc.transcendental_X (K := K)
  have root : ∀ r s t : K, (r ≠ 0 ∨ s ≠ 0) → ∃ z : K, r * z ^ 2 + s * z + t = 0 := by
    intro r s t hr
    by_cases h0 : r = 0
    · have hs := hr.resolve_left (not_not.mpr h0)
      refine ⟨-t / s, ?_⟩
      rw [h0, zero_mul, zero_add, mul_div_cancel₀ _ hs, neg_add_cancel]
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * r * t) (by decide : 0 < 2)
    refine ⟨(w - s) / (2 * r), ?_⟩
    field_simp
    linear_combination hw
  have side : ∀ p q r s t w : K, (p ≠ 0 ∨ q ≠ 0 ∨ r = 0 ∧ t ≠ 0) →
      ∃ x y : RatFunc K, A p * x ^ 2 + A q * x * y + A r * y ^ 2 +
        A s * x + A t * y + A w = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) := by
    intro p q r s t w hcond
    have hr : ∃ z : K, p * z ^ 2 + q * z + r = 0 := by
      by_cases h0 : p ≠ 0 ∨ q ≠ 0
      · exact root _ _ _ h0
      push Not at h0
      exact ⟨0, by simp [((hcond.resolve_left (not_not.mpr h0.1)).resolve_left
        (not_not.mpr h0.2)).1]⟩
    obtain ⟨z, hz⟩ := hr
    let B := 2 * p * z + q
    let C0 := s * z + t
    have hv : ∃ v y : RatFunc K, A p * v ^ 2 + A s * v + A w + (A B * v + A C0) * y = 0 ∧
        ¬ (IsAlgebraic K v ∧ IsAlgebraic K y) := by
      by_cases H : A B * u + A C0 = 0
      · have hb0 : B = 0 := by
          by_contra hn
          have hne := (map_ne_zero_iff A A.injective).mpr hn
          have heq : u = A (-C0 / B) := by
            rw [map_div₀, map_neg, eq_div_iff hne, mul_comm]
            exact eq_neg_of_add_eq_zero_left H
          exact hu (heq.symm ▸ isAlgebraic_algebraMap (-C0 / B))
        have hc0 : C0 = 0 := by
          rw [hb0, map_zero, zero_mul, zero_add] at H
          exact (map_eq_zero_iff A A.injective).mp H
        obtain ⟨v, hv⟩ := root p s w (by
          by_contra! h0
          have hq : q = 0 := by simpa [B, h0.1] using hb0
          have ht : t = 0 := by simpa [C0, h0.2] using hc0
          simp [h0.1, hq, ht] at hcond)
        refine ⟨A v, u, ?_, fun h0 => hu h0.2⟩
        simpa [hb0, hc0] using congrArg A hv
      · refine ⟨u, -(A p * u ^ 2 + A s * u + A w) / (A B * u + A C0), ?_, fun h0 => hu h0.1⟩
        rw [mul_div_cancel₀ _ H, add_neg_cancel]
    obtain ⟨v, y, hv, htr⟩ := hv
    refine ⟨v + A z * y, y, ?_, ?_⟩
    · have hzero := congrArg A hz
      simp only [map_add, map_mul, map_pow, map_zero] at hzero
      simp only [B, C0, map_add, map_mul, map_ofNat] at hv
      linear_combination hv + y ^ 2 * hzero
    · intro h0
      have hv0 : IsAlgebraic K v := by
        have hsub : IsAlgebraic K ((v + A z * y) - A z * y) :=
          h0.1.sub ((isAlgebraic_algebraMap z).mul h0.2)
        simpa only [add_sub_cancel_right] using hsub
      exact htr ⟨hv0, h0.2⟩
  apply h.2.2
  by_cases hside : (a : K) ≠ 0 ∨ (b : K) ≠ 0 ∨ (c : K) = 0 ∧ (e : K) ≠ 0
  · obtain ⟨x, y, hxy, hn⟩ := side a b c d e f hside
    refine ⟨x, y, ?_, hn⟩
    rw [hp]
    simpa [A, aeval_C] using hxy
  · have hside' : (c : K) ≠ 0 ∨ (b : K) ≠ 0 ∨ (a : K) = 0 ∧ (d : K) ≠ 0 := by tauto
    obtain ⟨y, x, hxy, hn⟩ := side c b a e d f hside'
    refine ⟨x, y, ?_, fun ⟨hx, hy⟩ => hn ⟨hy, hx⟩⟩
    rw [hp]
    have hxy' : A a * x ^ 2 + A b * x * y + A c * y ^ 2 + A d * x + A e * y + A f = 0 := by
      linear_combination hxy
    simpa [A, aeval_C] using hxy'

lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (max_le_max le_rfl ih)

lemma degreeOf_map_eq_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (i : σ) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).degreeOf i = p.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  congr 1
  ext m
  simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, map_eq_zero_iff f hf]

private lemma degreeOf_ne_zero_of_one_aux {l : Input} (h : one l) (j : Fin 2) :
    (polyQ l).degreeOf j ≠ 0 := by
  intro h0
  let p : MvPolynomial (Fin 2) K := polyK l
  have hp_deg : p.degreeOf j = 0 := by
    show (polyK l).degreeOf j = 0
    rw [polyK_eq_map_polyQ, degreeOf_map_eq_of_injective (algebraMap ℚ K).injective, h0]
  let i : Fin 2 := 1 - j
  have hij : i ≠ j := by fin_cases j <;> decide
  let q : Polynomial K := ∑ m ∈ p.support, Polynomial.monomial (m i) (p.coeff m)
  have heq : p = Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X i) q := by
    refine (MvPolynomial.as_sum p).trans ?_
    rw [show Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X i) q =
      (Polynomial.eval₂RingHom (C : K →+* MvPolynomial (Fin 2) K) (X i)) q from rfl]
    simp only [q, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    change monomial m (p.coeff m) = Polynomial.eval₂ C (X i) (Polynomial.monomial (m i) (p.coeff m))
    rw [Polynomial.eval₂_monomial]
    have hmj : m j = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support j hm).trans hp_deg.le)
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    fin_cases j
    · simp only [Fin.prod_univ_two, show i = 1 from by decide,
        show m 0 = 0 from hmj, pow_zero, one_mul]
    · simp only [Fin.prod_univ_two, show i = 0 from by decide,
        show m 1 = 0 from hmj, pow_zero, mul_one]
  have hnat_le : ∀ r : Polynomial K,
      r.natDegree ≤ (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X i) r).totalDegree := by
    intro r
    by_cases hr0 : r = 0
    · simp [hr0]
    let m0 : Fin 2 →₀ ℕ := Finsupp.single i r.natDegree
    have hc : (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X i) r).coeff m0 =
        r.leadingCoeff := by
      rw [Polynomial.eval₂_eq_sum_range, coeff_sum]
      rw [Finset.sum_eq_single r.natDegree]
      · simp [m0, coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
      · intro k _ hne
        rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
        have hmn : Finsupp.single i k ≠ m0 := fun he =>
          hne (by simpa [m0] using congrArg (fun f => f i) he)
        simp [hmn]
      · intro hns
        exact (hns (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
    have hmem : m0 ∈ (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X i) r).support :=
      MvPolynomial.mem_support_iff.mpr (hc ▸ Polynomial.leadingCoeff_ne_zero.mpr hr0)
    simpa [m0] using le_totalDegree hmem
  have hq_irr : Irreducible q := by
    refine ⟨fun hu => h.1.not_isUnit ?_, fun a b hab => ?_⟩
    · change IsUnit p
      rw [heq]
      exact hu.map (Polynomial.eval₂RingHom (C : K →+* MvPolynomial (Fin 2) K) (X i))
    · have hp_eq : p = Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X i) a *
          Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X i) b := by
        rw [heq, hab, Polynomial.eval₂_mul]
      rcases h.1.isUnit_or_isUnit hp_eq with ha | hb
      · left
        have h0a := (isUnit_iff_totalDegree_zero ha.ne_zero).mp ha
        have hna : a.natDegree = 0 := Nat.eq_zero_of_le_zero ((hnat_le a).trans h0a.le)
        have ha_ne : a ≠ 0 := fun hz =>
          h.1.ne_zero (by change p = 0; rw [hp_eq, hz, Polynomial.eval₂_zero, zero_mul])
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha_ne, hna]
        rfl
      · right
        have h0b := (isUnit_iff_totalDegree_zero hb.ne_zero).mp hb
        have hnb : b.natDegree = 0 := Nat.eq_zero_of_le_zero ((hnat_le b).trans h0b.le)
        have hb_ne : b ≠ 0 := fun hz =>
          h.1.ne_zero (by change p = 0; rw [hp_eq, hz, Polynomial.eval₂_zero, mul_zero])
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb_ne, hnb]
        rfl
  have hq_deg_ne0 : q.degree ≠ 0 := fun hd =>
    hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd)
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_root q hq_deg_ne0
  have hqd : q.natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (Polynomial.degree_eq_one_of_irreducible_of_root hq_irr hr0)
  have htd : p.totalDegree ≤ 1 := by
    rw [heq, Polynomial.eval₂_eq_sum_range]
    refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X_pow]
    have := Finset.mem_range.mp hk
    omega
  have htd_eq : p.totalDegree = (poly l).totalDegree := totalDegree_polyK l
  have hge3 := three_le_totalDegree_of_one h
  omega

lemma degreeOf_one_ne_zero_of_one {l : Input} (h : one l) : (polyQ l).degreeOf 1 ≠ 0 :=
  degreeOf_ne_zero_of_one_aux h 1

lemma degreeOf_zero_ne_zero_of_one {l : Input} (h : one l) : (polyQ l).degreeOf 0 ≠ 0 :=
  degreeOf_ne_zero_of_one_aux h 0

lemma short_weierstrass_equiv (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ A B : K, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      Nonempty (E.toAffine.FunctionField ≃ₐ[K]
        (⟨0, 0, 0, A, B⟩ : WeierstrassCurve K).toAffine.FunctionField) := by
  let A : K := -27 * E.c₄
  let B : K := -54 * E.c₆
  have hΔ : E.Δ ≠ 0 := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := E))
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have e0 := E.c_relation
    have h1 : 4 * A ^ 3 + 27 * B ^ 2 = -78732 * (1728 * E.Δ) := by
      unfold A B
      linear_combination 78732 * e0
    rw [h0] at h1
    exact hΔ ((mul_eq_zero.mp (mul_eq_zero.mp h1.symm |>.resolve_left (by norm_num))).resolve_left
      (by norm_num))
  let Es : WeierstrassCurve K := ⟨0, 0, 0, A, B⟩
  let x : E.toAffine.FunctionField :=
    algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (algebraMap (Polynomial K) E.toAffine.CoordinateRing Polynomial.X)
  let y : E.toAffine.FunctionField :=
    algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (AdjoinRoot.root E.toAffine.polynomial)
  let u : E.toAffine.FunctionField := 36 * x + algebraMap K _ (3 * E.b₂)
  let v : E.toAffine.FunctionField :=
    108 * (2 * y + algebraMap K _ E.a₁ * x + algebraMap K _ E.a₃)
  have hxy : y ^ 2 + algebraMap K _ E.a₁ * x * y + algebraMap K _ E.a₃ * y =
      x ^ 3 + algebraMap K _ E.a₂ * x ^ 2 + algebraMap K _ E.a₄ * x + algebraMap K _ E.a₆ := by
    have hr := AdjoinRoot.mk_self (f := E.toAffine.polynomial)
    change AdjoinRoot.mk E.toAffine.polynomial
      (Polynomial.X ^ 2 + Polynomial.C (Polynomial.C E.a₁ * Polynomial.X + Polynomial.C E.a₃) *
        Polynomial.X - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C E.a₂ * Polynomial.X ^ 2 +
        Polynomial.C E.a₄ * Polynomial.X + Polynomial.C E.a₆)) = 0 at hr
    rw [map_sub, map_add, map_pow, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at hr
    have hr' := congrArg (algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField) hr
    simp only [map_sub, map_add, map_mul, map_pow, map_zero] at hr'
    change y ^ 2 + (algebraMap K _ E.a₁ * x + algebraMap K _ E.a₃) * y -
      (x ^ 3 + algebraMap K _ E.a₂ * x ^ 2 + algebraMap K _ E.a₄ * x + algebraMap K _ E.a₆) = 0 at hr'
    linear_combination hr'
  have huv : v ^ 2 = u ^ 3 + algebraMap K _ A * u + algebraMap K _ B := by
    simp only [u, v, A, B, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    linear_combination 46656 * hxy
  have htr_x : Transcendental K x := by
    intro ⟨p, hp0, hp⟩
    apply hp0
    have hev : Polynomial.aeval x p =
        algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
          (algebraMap (Polynomial K) E.toAffine.CoordinateRing p) := by
      have h1 := Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom K (Polynomial K) E.toAffine.FunctionField) Polynomial.X p
      rw [Polynomial.aeval_X_left_apply] at h1
      simpa only [IsScalarTower.coe_toAlgHom',
        IsScalarTower.algebraMap_apply (Polynomial K) E.toAffine.CoordinateRing
          E.toAffine.FunctionField] using h1
    have h0 := hev.symm.trans hp
    have h1 : algebraMap (Polynomial K) E.toAffine.CoordinateRing p =
        algebraMap (Polynomial K) E.toAffine.CoordinateRing 0 :=
      IsFractionRing.injective E.toAffine.CoordinateRing E.toAffine.FunctionField
        (h0.trans (by simp))
    exact FaithfulSMul.algebraMap_injective (Polynomial K) E.toAffine.CoordinateRing h1
  have htr_u : Transcendental K u := by
    have : CharZero E.toAffine.FunctionField :=
      charZero_of_injective_algebraMap (algebraMap K E.toAffine.FunctionField).injective
    intro ha
    apply htr_x
    have hx_eq : x = (u - algebraMap K _ (3 * E.b₂)) * algebraMap K _ (36⁻¹ : K) := by
      dsimp only [u]
      rw [map_inv₀, show (algebraMap K E.toAffine.FunctionField) 36 = (36 : E.toAffine.FunctionField) by
        simp [map_ofNat]]
      field_simp; ring
    rw [hx_eq]
    exact (ha.sub (isAlgebraic_algebraMap _)).mul (isAlgebraic_algebraMap _)
  have hroot : Es.toAffine.polynomial.eval₂ (Polynomial.aeval (R := K) u).toRingHom v = 0 := by
    simp only [Es, WeierstrassCurve.Affine.polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow, map_zero,
      Polynomial.aeval_X, Polynomial.aeval_C, zero_mul, add_zero]
    linear_combination huv
  let φ : Es.toAffine.CoordinateRing →ₐ[K] E.toAffine.FunctionField :=
    AdjoinRoot.liftAlgHom Es.toAffine.polynomial (Polynomial.aeval u) v hroot
  have hφ_inj : Function.Injective φ := by
    let : Module.Finite (Polynomial K) Es.toAffine.CoordinateRing :=
      Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis Es.toAffine)
    let : Algebra.IsIntegral (Polynomial K) Es.toAffine.CoordinateRing :=
      Algebra.IsIntegral.of_finite _ _
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    obtain ⟨p, hp0, q, hq⟩ :=
      (Algebra.IsIntegral.isIntegral (R := Polynomial K) z).isAlgebraic.exists_ne_zero_dvd
        (mem_nonZeroDivisors_of_ne_zero hne)
    apply hp0
    apply transcendental_iff_injective.mp htr_u
    have hφP : φ (algebraMap (Polynomial K) Es.toAffine.CoordinateRing p) = Polynomial.aeval u p :=
      AdjoinRoot.liftAlgHom_of _ _ _ _ _
    rw [← hφP, hq, map_mul, hz, zero_mul, map_zero]
  let ψ : Es.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField :=
    IsFractionRing.liftAlgHom hφ_inj
  have hψ_u : u ∈ ψ.fieldRange :=
    ⟨algebraMap _ _ (algebraMap (Polynomial K) _ Polynomial.X),
      (IsFractionRing.lift_algebraMap hφ_inj _).trans
        ((AdjoinRoot.liftAlgHom_of _ _ _ _ _).trans (Polynomial.aeval_X u))⟩
  have hψ_v : v ∈ ψ.fieldRange :=
    ⟨algebraMap _ _ (AdjoinRoot.root Es.toAffine.polynomial),
      (IsFractionRing.lift_algebraMap hφ_inj _).trans
        (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  have : CharZero E.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K E.toAffine.FunctionField).injective
  have hψ_x : x ∈ ψ.fieldRange := by
    have hx_eq : x = (u - algebraMap K _ (3 * E.b₂)) / algebraMap K _ 36 := by
      dsimp only [u]
      rw [show (algebraMap K E.toAffine.FunctionField) 36 = (36 : E.toAffine.FunctionField) by
        simp [map_ofNat]]
      field_simp; ring
    rw [hx_eq]
    exact ψ.fieldRange.div_mem (ψ.fieldRange.sub_mem hψ_u (ψ.fieldRange.algebraMap_mem _))
      (ψ.fieldRange.algebraMap_mem _)
  have hψ_y : y ∈ ψ.fieldRange := by
    have hy_eq : y = (v / algebraMap K _ 108 - algebraMap K _ E.a₁ * x - algebraMap K _ E.a₃) /
        algebraMap K _ 2 := by
      dsimp only [v]
      rw [show (algebraMap K E.toAffine.FunctionField) 108 = (108 : E.toAffine.FunctionField) by
        simp [map_ofNat],
        show (algebraMap K E.toAffine.FunctionField) 2 = (2 : E.toAffine.FunctionField) by
        simp [map_ofNat]]
      field_simp; ring
    rw [hy_eq]
    exact ψ.fieldRange.div_mem
      (ψ.fieldRange.sub_mem
        (ψ.fieldRange.sub_mem (ψ.fieldRange.div_mem hψ_v (ψ.fieldRange.algebraMap_mem _))
          (ψ.fieldRange.mul_mem (ψ.fieldRange.algebraMap_mem _) hψ_x))
        (ψ.fieldRange.algebraMap_mem _))
      (ψ.fieldRange.algebraMap_mem _)
  have hsurj : Function.Surjective ψ := by
    rw [← AlgHom.fieldRange_eq_top]
    apply top_unique
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := E.toAffine.CoordinateRing) z
    suffices hmem : ∀ c : E.toAffine.CoordinateRing,
        algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField c ∈ ψ.fieldRange by
      exact ψ.fieldRange.div_mem (hmem a) (hmem b)
    intro c
    have hpoly : ∀ r : Polynomial K,
        algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
          (algebraMap (Polynomial K) E.toAffine.CoordinateRing r) ∈ ψ.fieldRange := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r s hr hs => simp only [map_add]; exact ψ.fieldRange.add_mem hr hs
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply K (Polynomial K) E.toAffine.CoordinateRing,
          ← IsScalarTower.algebraMap_apply K E.toAffine.CoordinateRing E.toAffine.FunctionField]
        exact ψ.fieldRange.mul_mem (ψ.fieldRange.algebraMap_mem _) (ψ.fieldRange.pow_mem hψ_x k)
    refine AdjoinRoot.induction_on (f := E.toAffine.polynomial) c fun q => ?_
    induction q using Polynomial.induction_on' with
    | add r s hr hs =>
      simp only [map_add] at hr hs ⊢
      exact ψ.fieldRange.add_mem hr hs
    | monomial k r =>
      have hk : algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
          (AdjoinRoot.mk E.toAffine.polynomial (Polynomial.monomial k r)) =
          algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
            (algebraMap (Polynomial K) E.toAffine.CoordinateRing r) * y ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        rfl
      rw [hk]
      exact ψ.fieldRange.mul_mem (hpoly r) (ψ.fieldRange.pow_mem hψ_y k)
  exact ⟨A, B, hdisc, ⟨(AlgEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩).symm⟩⟩

end Conjectures.CenterManuscripts.NodeAlg
