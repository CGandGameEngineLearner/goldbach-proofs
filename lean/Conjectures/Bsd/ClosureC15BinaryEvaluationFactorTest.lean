import Mathlib
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C15_SmallPolynomial
import Conjectures.Bsd.ClosureBrktExclude

namespace QuickBin

open Polynomial Finset OAI.NumberTheory.BSD.RADCOM.C15

noncomputable def binary {R : Type*} [CommRing R] (f : ℤ[X]) (h : ℕ) (x y : R) : R :=
  ∑ ij ∈ antidiagonal h, (f.coeff ij.1 : R) * (y ^ ij.1 * x ^ ij.2)

theorem binary_eval {R : Type*} [CommRing R] (f : ℤ[X]) (h : ℕ) (x y : R) :
    binary f h x y = MvPolynomial.eval₂Hom (Int.castRingHom R) ![y, x] (f.homogenize h) := by
  rw [binary, homogenize, map_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_two]

theorem val_bin {D : Type} {R A : Type*} [AddCommGroup D] [CommRing R] [CommRing A]
    (V : D → R → A → Prop) (h0 : ∀ d : D, V d 0 0) (h1 : V 0 1 1)
    (hneg : ∀ (d : D) (x : R) (a : A), V d x a → V d (-x) (-a))
    (hadd : ∀ (d : D) (x y : R) (a b : A), V d x a → V d y b → V d (x + y) (a + b))
    (hmul : ∀ (d e : D) (x y : R) (a b : A), V d x a → V e y b → V (d + e) (x * y) (a * b))
    (f : ℤ[X]) (h : ℕ) {d : D} {x y : R} {x' y' : A} (hx : V d x x') (hy : V d y y') :
    V (h • d) (binary f h x y) (binary f h x' y') := by
  have hpow : ∀ {u : R} {u' : A}, V d u u' → ∀ k : ℕ, V (k • d) (u ^ k) (u' ^ k) := by
    intro u u' hu k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact hmul _ _ _ _ _ _ ih hu
  have hnat : ∀ n : ℕ, V 0 (n : R) (n : A) := by
    intro n
    induction n with
    | zero => simpa using h0 0
    | succ n ih =>
      push_cast
      simpa using hadd _ _ _ _ _ ih h1
  have hint : ∀ n : ℤ, V 0 (n : R) (n : A) := by
    intro n
    cases n with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [Int.cast_negSucc, Int.cast_negSucc]
      exact hneg _ _ _ (hnat (n + 1))
  have term : ∀ ij ∈ antidiagonal h, V (h • d) ((f.coeff ij.1 : R) * (y ^ ij.1 * x ^ ij.2))
      ((f.coeff ij.1 : A) * (y' ^ ij.1 * x' ^ ij.2)) := by
    intro ij hij
    have e : h • d = 0 + (ij.1 • d + ij.2 • d) := by
      rw [zero_add, ← add_nsmul, mem_antidiagonal.mp hij]
    rw [e]
    exact hmul _ _ _ _ _ _ (hint _) (hmul _ _ _ _ _ _ (hpow hy _) (hpow hx _))
  have key : ∀ s : Finset (ℕ × ℕ), (∀ ij ∈ s, ij ∈ antidiagonal h) →
      V (h • d) (∑ ij ∈ s, (f.coeff ij.1 : R) * (y ^ ij.1 * x ^ ij.2))
        (∑ ij ∈ s, (f.coeff ij.1 : A) * (y' ^ ij.1 * x' ^ ij.2)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simpa using h0 _
    | cons a s ha ih =>
      intro hs
      rw [Finset.sum_cons, Finset.sum_cons]
      exact hadd _ _ _ _ _ (term a (hs a (Finset.mem_cons_self _ _)))
        (ih fun ij hij => hs ij (Finset.mem_cons_of_mem hij))
  exact key _ (fun _ hh => hh)

theorem binary_pow {R : Type*} [CommRing R] {f : ℤ[X]} {S L h}
    (hf : SmallPolynomial S L h f) {q} (hq : q ∈ S)
    {x y : R} {a b k : ℕ}
    (ha : (x * y ^ q.val - y * x ^ q.val) ^ a = 0) (hb : (q.val : R) ^ b = 0)
    (hk : a + b ≤ (h / (q.val * L)) * k) :
    binary f h x y ^ k = 0 := by
  obtain ⟨A, B, hAB⟩ := hf.congruence q hq
  rw [binary_eval, hAB]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_pow]
  apply sum_eq_zero
  intro i _
  rw [mul_pow, mul_pow _ _ (k - i), ← pow_mul, ← pow_mul (q.val : R)]
  by_cases hie : a ≤ (h / (q.val * L)) * i
  · rw [pow_eq_zero_of_le hie ha]
    simp
  · have hkb : b ≤ (h / (q.val * L)) * (k - i) := by
      rw [Nat.mul_sub]; omega
    rw [pow_eq_zero_of_le hkb hb]
    simp

theorem factorAux {R : Type*} [CommRing R] {K : Type*} [Field K] [IsAlgClosed K] (ι : K →+* R)
    (x y : R) (ℓ : Option K → R)
    (h0 : ℓ none = x) (ha : ∀ a, ∃ c, ℓ (some a) = ι c * (y - ι a * x))
    {h : ℕ} {f : K[X]} (hne : f ≠ 0) (hd : f.natDegree ≤ h) :
    ∃ (l : List (Option K)) (c : K), l.length = h ∧
      (l.map ℓ).prod = ι c * MvPolynomial.eval₂Hom ι ![y, x] (f.homogenize h) := by
  induction h using Nat.strong_induction_on generalizing f with
  | ind h ih =>
  by_cases hd0 : f.natDegree = 0
  · let a := f.coeff 0
    have he : f = C a := eq_C_of_natDegree_eq_zero hd0
    rw [he] at hne ⊢
    have hane : a ≠ 0 := fun hz => hne (by rw [hz, map_zero])
    refine ⟨List.replicate h none, a⁻¹, by simp, ?_⟩
    simp [h0, ← mul_assoc, ← map_mul, hane]
  cases h with
  | zero => omega
  | succ k =>
  obtain ⟨a, ha'⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hne]; exact_mod_cast hd0)
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr ha'
  have hx : X - C a ≠ 0 := left_ne_zero_of_mul hne
  have hg : g ≠ 0 := right_ne_zero_of_mul hne
  rw [natDegree_mul hx hg, natDegree_X_sub_C] at hd
  have hg' : g.natDegree ≤ k := by omega
  obtain ⟨l, c, hk, he⟩ := ih k (by omega) hg hg'
  obtain ⟨d, hℓ⟩ := ha a
  refine ⟨some a :: l, d * c, by simp [hk], ?_⟩
  rw [List.map_cons, List.prod_cons, he, hℓ, show k + 1 = 1 + k by omega,
    homogenize_mul _ _ (by simp) hg']
  simp
  ring

theorem binary_factor {R : Type*} [CommRing R] {f : ℤ[X]} {S L h}
    (hf : SmallPolynomial S L h f)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (ι : K →+* R)
    (x y : R) (ℓ : Option K → R)
    (h0 : ℓ none = x) (ha : ∀ a, ∃ c, ℓ (some a) = ι c * (y - ι a * x)) :
    ∃ (l : List (Option K)) (c : K), l.length = h ∧ (l.map ℓ).prod = ι c * binary f h x y := by
  have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
  have hne : f.map (Int.castRingHom K) ≠ 0 := fun he =>
    hf.ne_zero (map_injective _ hinj (he.trans (Polynomial.map_zero _).symm))
  obtain ⟨l, c, hl, hc⟩ := factorAux ι x y ℓ h0 ha hne (natDegree_map_le.trans hf.degree)
  refine ⟨l, c, hl, ?_⟩
  rw [hc, homogenize_map, MvPolynomial.eval₂Hom_map_hom, binary_eval,
    Subsingleton.elim (ι.comp _) (Int.castRingHom R)]

end QuickBin

theorem Conjectures.Bsd.ClosureC15BinaryEvaluationFactorTest : (∀ (S : Finset Nat.Primes) (L h : ℕ) (f : Polynomial ℤ), OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial S L h f → ∀ (bin : ∀ (R : Type 1) [CommRing R], R → R → R), (∀ (R : Type 1) [CommRing R] (x y : R), bin R x y = (Finset.HasAntidiagonal.antidiagonal (A := ℕ) h).sum (fun ij => (f.coeff ij.1 : R) * (y ^ ij.1 * x ^ ij.2))) → (∀ (R : Type 1) [CommRing R] (x y : R), bin R x y = MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin 2 => if i = 0 then y else x) (f.homogenize h)) ∧ (∀ (D : Type) (R A : Type 1) [AddCommGroup D] [CommRing R] [CommRing A] (V : D → R → A → Prop), (∀ (d : D) (x : R) (a b : A), V d x a → V d x b → a = b) → (∀ d : D, V d 0 0) → V 0 1 1 → (∀ (d : D) (x : R) (a : A), V d x a → V d (-x) (-a)) → (∀ (d : D) (x y : R) (a b : A), V d x a → V d y b → V d (x + y) (a + b)) → (∀ (d e : D) (x y : R) (a b : A), V d x a → V e y b → V (d + e) (x * y) (a * b)) → ∀ (d : D) (x y : R) (x' y' : A), V d x x' → V d y y' → V (h • d) (bin R x y) (bin A x' y')) ∧ (∀ (R : Type 1) [CommRing R] (q : Nat.Primes), q ∈ S → ∀ (x y : R) (a b k : ℕ), (x * y ^ q.val - y * x ^ q.val) ^ a = 0 → (q.val : R) ^ b = 0 → a + b ≤ (h / (q.val * L)) * k → bin R x y ^ k = 0) ∧ (∀ (R : Type 1) (K : Type) [CommRing R] [Field K] [CharZero K] [IsAlgClosed K] (ι : K →+* R) (x y : R) (ell : Option K → R), ell none = x → (∀ a : K, ∃ c : K, ell (some a) = ι c * (y - ι a * x)) → ∃ (l : List (Option K)) (c : K), l.length = h ∧ (l.map ell).prod = ι c * bin R x y)) := by
  intro S L h f hf bin hbin
  refine ⟨fun R _ x y => ?_, fun D R A _ _ _ V _ h0 h1 hneg hadd hmul d x y x' y' hx hy => ?_,
    fun R _ q hq x y a b k ha hb hk => ?_, fun R K _ _ _ _ ι x y ell h0 ha => ?_⟩
  · rw [hbin, show (Finset.HasAntidiagonal.antidiagonal (A := ℕ) h).sum
        (fun ij => (f.coeff ij.1 : R) * (y ^ ij.1 * x ^ ij.2)) = QuickBin.binary f h x y from rfl,
      QuickBin.binary_eval]
    have hv : (![y, x] : Fin 2 → R) = fun i => if i = 0 then y else x := by
      funext i; fin_cases i <;> rfl
    rw [hv]
  · rw [hbin, hbin]
    exact QuickBin.val_bin V h0 h1 hneg hadd hmul f h hx hy
  · rw [hbin]
    exact QuickBin.binary_pow hf hq ha hb hk
  · obtain ⟨l, c, hl, hc⟩ := QuickBin.binary_factor hf ι x y ell h0 ha
    exact ⟨l, c, hl, by rw [hbin]; exact hc⟩
