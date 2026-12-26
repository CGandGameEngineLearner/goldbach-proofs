import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable

/-
A direct height argument for the reciprocal budget problem.
The denominator itself is one more homogeneous factor. Pairwise resultants
bound the gcd of any two factors, so each large factor requires its own
prime in the budget. This leaves two small factors, for which a second
use of the same Sylvester matrix bounds the height of the rational point.

For list encodings, rational arithmetic and finite enumeration this proof
uses the verified FieldBoundedRootTable and FieldSystemVerification modules.
-/

namespace Conjectures.CenterManuscripts.ReciprocalBudget

open Polynomial Finset

private def ht (x : ℚ) := max x.num.natAbs x.den
private def cutoff (H : ℕ) := (2*H).factorial * H^(2*H)
private def small (H : ℕ) := (cutoff H + H).factorial
private def radius (H : ℕ) := 2 * H * cutoff H * small H

private def mono (x : ℚ) (d i : ℕ) : ℤ := x.num ^ i * (x.den : ℤ) ^ (d-i)

private def hom (f : ℤ[X]) (d : ℕ) (x : ℚ) : ℤ :=
  ∑ i ∈ range (d+1), mono x d i * f.coeff i

private theorem ht_pos (x : ℚ) : 0 < ht x := x.den_pos.trans_le (le_max_right _ _)

private theorem mono_bound (x : ℚ) (d i : ℕ) (hi : i ≤ d) :
    |mono x d i| ≤ (ht x : ℤ)^d := by
  have ha : |x.num| ≤ (ht x : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_max_left x.num.natAbs x.den)
  have hb : (x.den : ℤ) ≤ (ht x : ℤ) := by exact_mod_cast (le_max_right x.num.natAbs x.den)
  rw [mono, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  calc
    _ ≤ (ht x : ℤ)^i * (ht x : ℤ)^(d-i) := by gcongr
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi]

private theorem hom_eval (f : ℤ[X]) (d : ℕ) (hf : f.natDegree ≤ d) (x : ℚ) :
    (hom f d x : ℚ) = (x.den : ℚ) ^ d * (f.map (Int.castRingHom ℚ)).eval x := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hnum : (x.num : ℚ) = x * x.den := (div_eq_iff hd).mp x.num_div_den
  rw [hom, Int.cast_sum, eval_eq_sum_range' (lt_of_le_of_lt
    (natDegree_map_le.trans hf) (Nat.lt_succ_self d)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mono, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast,
    hnum, mul_pow, mul_assoc (x ^ i), ← pow_add, Nat.add_sub_of_le hi', coeff_map]
  simp only [Int.coe_castRingHom]
  ring

private theorem hom_one (x : ℚ) : hom 1 1 x = x.den := by
  have h := hom_eval 1 1 (by simp) x
  simp only [Polynomial.map_one, eval_one, pow_one, mul_one] at h
  exact_mod_cast h

private def col {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (x : ℚ) (j : Fin k) : ℤ :=
  ∑ i, mono x (k-1) i.val * A i j

private theorem shifted (f : ℤ[X]) (x : ℚ) {k d j : ℕ} (h : j+d < k) :
    (∑ i : Fin k, mono x (k-1) i.val *
      (if i.val ∈ Set.Icc j (j+d) then f.coeff (i.val-j) else 0)) =
      mono x (k-1-d) j * hom f d x := by
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  rw [hom, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun l hl => ⟨j+l, by have := mem_range.mp hl; omega⟩) ?_ ?_ ?_ ?_
  · intro l hl
    have := mem_range.mp hl
    simp only [mem_filter, mem_univ, true_and, Set.mem_Icc]
    omega
  · intro i _ j _ he
    exact Nat.add_left_cancel (congrArg Fin.val he)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, Set.mem_Icc] at hi
    exact ⟨i.val - j, mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩
  · intro i hi
    have := mem_range.mp hi
    change mono x (k-1-d) j * (mono x d i * f.coeff i) =
      mono x (k-1) (j+i) * f.coeff (j+i-j)
    rw [Nat.add_sub_cancel_left, ← mul_assoc]
    unfold mono
    rw [pow_add, show k-1-(j+i) = (k-1-d-j)+(d-i) by omega, pow_add]
    ring

private theorem col_cases {f g : ℤ[X]} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : ℚ) (j : Fin (m+n)) :
    ∃ u : ℤ, |u| ≤ (ht x : ℤ) ^ (m+n-2) ∧
      (col (sylvester f g m n) x j = u * hom f m x ∨
       col (sylvester f g m n) x j = u * hom g n x) := by
  have h1 : (1 : ℤ) ≤ ht x := by exact_mod_cast ht_pos x
  induction j using Fin.addCases with
  | left j =>
    refine ⟨mono x (m+n-1-n) j.val,
      (mono_bound _ _ _ (by omega)).trans (pow_le_pow_right₀ h1 (by omega)), Or.inr ?_⟩
    simp only [col, sylvester, Matrix.of_apply, Fin.addCases_left]
    exact shifted g x (by omega)
  | right j =>
    refine ⟨mono x (m+n-1-m) j.val,
      (mono_bound _ _ _ (by omega)).trans (pow_le_pow_right₀ h1 (by omega)), Or.inl ?_⟩
    simp only [col, sylvester, Matrix.of_apply, Fin.addCases_right]
    exact shifted f x (by omega)

private theorem adj_identity {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (x : ℚ) (i : Fin k) :
    ∑ j, col A x j * A.adjugate j i = A.det * mono x (k-1) i.val := by
  unfold col
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_adjugate]
  simp [Matrix.smul_apply, Matrix.one_apply, mul_comm]

private theorem det_bound {H k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (hH : 0 < H) (hk : k ≤ 2 * H) (h : ∀ i j, |A i j| ≤ (H : ℤ)) :
    |A.det| ≤ (cutoff H : ℤ) := by
  have h' := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) h
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h'
  refine h'.trans ?_
  rw [cutoff, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hk))
    (pow_le_pow_right₀ (by exact_mod_cast hH : (1 : ℤ) ≤ H) hk) (by positivity) (by positivity)

private theorem adj_bound {H k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (hH : 0 < H) (hk : k ≤ 2 * H) (h : ∀ i j, |A i j| ≤ (H : ℤ)) (i j : Fin k) :
    |A.adjugate i j| ≤ (cutoff H : ℤ) := by
  rw [Matrix.adjugate_apply]
  apply det_bound _ hH hk
  intro u v
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · simpa using (show (1 : ℤ) ≤ H by exact_mod_cast hH)
    · simp
  · exact h _ _

private theorem entries_bound {f g : ℤ[X]} {m n H : ℕ}
    (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) (hg : ∀ i, |g.coeff i| ≤ (H : ℤ))
    (i j : Fin (m+n)) : |sylvester f g m n i j| ≤ (H : ℤ) := by
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split <;> first | apply hf | apply hg | simp

private theorem col_gcd {k : ℕ} (hk : 0 < k) (x : ℚ) (A : Matrix (Fin k) (Fin k) ℤ)
    (D : ℕ) (hc : ∀ i, (D : ℤ) ∣ col A x i) : D ∣ A.det.natAbs := by
  have h (i : Fin k) : (D : ℤ) ∣ A.det * mono x (k-1) i.val := by
    rw [← adj_identity]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hc j) _
  have h0 := Int.natAbs_dvd_natAbs.mpr (h ⟨0,hk⟩)
  have h1 := Int.natAbs_dvd_natAbs.mpr (h ⟨k-1,by omega⟩)
  simp [mono, Int.natAbs_mul, Int.natAbs_pow] at h0 h1
  have h2 := Nat.dvd_gcd h1 h0
  rwa [Nat.gcd_mul_left, (x.reduced.pow (k-1) (k-1)).gcd_eq_one, mul_one] at h2

private theorem col_height {H k : ℕ} (hH : 0 < H) (hk : k ≤ 2*H) (hk2 : 2 ≤ k)
    (x : ℚ) (A : Matrix (Fin k) (Fin k) ℤ) (hn : A.det ≠ 0)
    (hA : ∀ i j, |A i j| ≤ (H : ℤ))
    (hc : ∀ i, |col A x i| ≤ (ht x : ℤ) ^ (k-2) * small H) :
    ht x ≤ radius H := by
  have hu : (0 : ℤ) < ht x := by exact_mod_cast ht_pos x
  have hm : ∃ i : Fin k, |mono x (k-1) i.val| = (ht x : ℤ)^(k-1) := by
    rcases le_total x.num.natAbs x.den with h | h
    · exact ⟨⟨0,by omega⟩, by simp [mono, ht, max_eq_right h, abs_pow]⟩
    · exact ⟨⟨k-1,by omega⟩, by simp [mono, ht, max_eq_left h, abs_pow]⟩
  obtain ⟨i, hi⟩ := hm
  have h1 : (1 : ℤ) ≤ |A.det| := by have := abs_pos.mpr hn; omega
  have hf : (ht x : ℤ) ^ (k-2) * ht x ≤ (ht x : ℤ) ^ (k-2) * radius H := by
    calc
      _ = (ht x : ℤ) ^ (k-1) := by rw [← pow_succ, show k-2+1 = k-1 by omega]
      _ ≤ |A.det * mono x (k-1) i.val| := by
        rw [abs_mul, hi]
        exact le_mul_of_one_le_left (by positivity) h1
      _ ≤ ∑ _j : Fin k, ((ht x : ℤ) ^ (k-2) * small H) * cutoff H := by
        rw [← adj_identity]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hc j) (adj_bound A hH hk hA j i) (abs_nonneg _) (by positivity)
      _ ≤ (2 * H : ℕ) * (((ht x : ℤ) ^ (k-2) * small H) * cutoff H) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
      _ = _ := by simp only [radius, Nat.cast_mul]; ring
  exact_mod_cast (le_of_mul_le_mul_left hf (pow_pos hu _))

private def PairOK (H : ℕ) (x : ℚ) (u v : ℕ) : Prop :=
  u.gcd v ≤ cutoff H ∧ (u ≤ small H → v ≤ small H → ht x ≤ radius H)

private theorem pair_ok {H m n : ℕ} (hH : 0 < H) (hm : 0 < m) (hn : 0 < n)
    (hk : m+n ≤ 2*H) {f g : ℤ[X]}
    (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) (hg : ∀ i, |g.coeff i| ≤ (H : ℤ))
    (hr : f.resultant g m n ≠ 0) (x : ℚ) :
    PairOK H x (hom f m x).natAbs (hom g n x).natAbs := by
  let A := sylvester f g m n
  have hd : A.det ≠ 0 := hr
  have hA : ∀ i j, |A i j| ≤ (H : ℤ) := entries_bound hf hg
  constructor
  · let D := Nat.gcd (hom f m x).natAbs (hom g n x).natAbs
    have hD : D ∣ A.det.natAbs := by
      apply col_gcd (by omega) x A
      intro i
      obtain ⟨u, _, he⟩ := col_cases (f := f) (g := g) hm hn x i
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_natCast]
      rcases he with h | h
      · rw [h, Int.natAbs_mul]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
      · rw [h, Int.natAbs_mul]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    refine (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hD).trans ?_
    have h := det_bound A hH hk hA
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · intro ha hb
    apply col_height hH hk (by omega) x A hd hA
    intro i
    obtain ⟨u, hu, he⟩ := col_cases (f := f) (g := g) hm hn x i
    rcases he with h | h
    · rw [h, abs_mul, ← Int.natCast_natAbs (hom f m x)]
      exact mul_le_mul hu (Nat.cast_le.mpr ha) (by positivity) (by positivity)
    · rw [h, abs_mul, ← Int.natCast_natAbs (hom g n x)]
      exact mul_le_mul hu (Nat.cast_le.mpr hb) (by positivity) (by positivity)

noncomputable section

private abbrev Row := List ℤ

private def poly (l : Row) : ℚ[X] :=
  (l.zipIdx.map fun t => C (t.1 : ℚ) * X ^ t.2).sum

private theorem poly_cons (i : ℤ) (l : Row) : poly (i::l) = C (i : ℚ) + poly l * X := by
  unfold poly
  rw [List.zipIdx_cons', List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, pow_succ, mul_assoc]

private theorem map_iz (l : Row) : (RootC.iz l).map (Int.castRingHom ℚ) = poly l := by
  induction l with
  | nil => simp [RootC.iz, poly]
  | cons i l ih => rw [poly_cons, RootC.iz, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, ih]; rfl

private theorem degree_iz (l : Row) : (poly l).natDegree = (RootC.iz l).natDegree := by
  rw [← map_iz]
  exact natDegree_map_eq_of_injective (Int.cast_injective) _

private def lengthSize (l : Row) := l.length + RootC.size l
private def scale (L : List Row) (c : ℤ) := 1 + c.natAbs + (L.map lengthSize).sum
private def hv (x : ℚ) (l : Row) := hom (RootC.iz l) (RootC.iz l).natDegree x
private def values (L : List Row) (x : ℚ) := x.den :: L.map fun l => (hv x l).natAbs

private theorem entry_size {l : Row} {H : ℕ} (h : lengthSize l ≤ H) :
    (RootC.iz l).natDegree ≤ H ∧ ∀ i, |(RootC.iz l).coeff i| ≤ (H : ℤ) := by
  have h1 : l.length ≤ H := (Nat.le_add_right _ _).trans h
  have h2 : RootC.size l ≤ H := (Nat.le_add_left _ _).trans h
  refine ⟨RootC.support_iz _ (by omega), fun i => ?_⟩
  have h3 (z : ℤ) (hz : z ∈ l) : |z| ≤ (H : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show z.natAbs ≤ RootC.size l from
      List.le_sum_of_mem (List.mem_map_of_mem hz)).trans h2
  rw [← Int.natCast_natAbs]
  exact_mod_cast RootC.small_iz h3 i

private theorem paired {l k : Row} {H : ℕ} (hH : 0 < H)
    (hl : lengthSize l ≤ H) (hk : lengthSize k ≤ H)
    (hpl : 0 < (poly l).natDegree) (hpk : 0 < (poly k).natDegree)
    (hp : IsCoprime (poly l) (poly k)) (x : ℚ) :
    PairOK H x (hv x l).natAbs (hv x k).natAbs := by
  obtain ⟨hf,hf'⟩ := entry_size hl
  obtain ⟨hg,hg'⟩ := entry_size hk
  rw [degree_iz] at hpl hpk
  apply pair_ok hH hpl hpk (by omega) hf' hg'
  have hn := resultant_ne_zero _ _ hp
  rw [degree_iz, degree_iz, ← map_iz, ← map_iz, resultant_map_map] at hn
  exact fun h => hn (by rw [h, map_zero])

private theorem paired_den {l : Row} {H : ℕ} (hH : 0 < H) (hl : lengthSize l ≤ H)
    (hpl : 0 < (poly l).natDegree) (x : ℚ) :
    PairOK H x x.den (hv x l).natAbs := by
  obtain ⟨hf,hf'⟩ := entry_size hl
  rw [degree_iz] at hpl
  have h1 (i : ℕ) : |(1 : ℤ[X]).coeff i| ≤ (H : ℤ) := by
    rw [coeff_one]
    split
    · rw [abs_one]
      exact_mod_cast hH
    · simp
  have hr : (1 : ℤ[X]).resultant (RootC.iz l) 1 (RootC.iz l).natDegree ≠ 0 := by
    rw [resultant_one_left, pow_one, coeff_natDegree]
    exact mul_ne_zero (by simp) (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpl))
  have h := pair_ok hH Nat.one_pos hpl (by omega) h1 hf' hr x
  rw [hom_one, Int.natAbs_natCast] at h
  exact h

private theorem values_pairwise {L : List Row} {H : ℕ} (hH : 0 < H)
    (hL : ∀ l ∈ L, lengthSize l ≤ H)
    (hdeg : ∀ l ∈ L, 0 < (poly l).natDegree)
    (hpair : L.Pairwise fun l k => IsCoprime (poly l) (poly k)) (x : ℚ) :
    (values L x).Pairwise (PairOK H x) := by
  rw [values, List.pairwise_cons, List.pairwise_map]
  constructor
  · intro u hu
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
    exact paired_den hH (hL l hl) (hdeg l hl) x
  · induction L with
    | nil => exact .nil
    | cons l L ih =>
      rw [List.pairwise_cons] at hpair ⊢
      refine ⟨fun k hk => paired hH (hL l (by simp)) (hL k (by simp [hk]))
        (hdeg l (by simp)) (hdeg k (by simp [hk])) (hpair.1 k hk) x, ?_⟩
      exact ih (fun k hk => hL k (by simp [hk])) (fun k hk => hdeg k (by simp [hk])) hpair.2

private def degSum (L : List Row) := (L.map fun l => (RootC.iz l).natDegree).sum
private def denom (L : List Row) (x : ℚ) := (L.map fun l => (poly l).eval x).prod

private theorem cleared (L : List Row) (x : ℚ) :
    (((L.map (hv x)).prod : ℤ) : ℚ) = (x.den:ℚ)^degSum L * denom L x := by
  induction L with
  | nil => simp [degSum, denom]
  | cons l L ih =>
    have hx : ((hv x l : ℤ) : ℚ) = (x.den:ℚ)^(RootC.iz l).natDegree * (poly l).eval x := by
      rw [hv, hom_eval _ _ le_rfl x, map_iz]
    rw [List.map_cons, List.prod_cons, Int.cast_mul, ih, hx]
    simp only [degSum, denom, List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    ring

private theorem product_dvd {L : List Row} {x v : ℚ} {c : ℤ} (e : v * denom L x = (c:ℚ)) :
    (values L x).prod ∣ v.den * x.den^(degSum L + 1) * c.natAbs := by
  have hvn : (v.num : ℚ) = v * v.den := (div_eq_iff (by exact_mod_cast v.den_ne_zero)).mp
    v.num_div_den
  have he : v.num * (L.map (hv x)).prod = (v.den:ℤ) * (x.den:ℤ)^degSum L * c := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, cleared, hvn, Int.cast_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_natCast]
    linear_combination ((v.den:ℚ) * (x.den:ℚ)^degSum L) * e
  have ha : (L.map (hv x)).prod.natAbs = (L.map fun l => (hv x l).natAbs).prod := by
    clear he e
    induction L with
    | nil => rfl
    | cons l L ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        Int.natAbs_mul, ih]
  have hz := congrArg Int.natAbs he
  rw [Int.natAbs_mul, ha, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast, Int.natAbs_natCast] at hz
  refine ⟨v.num.natAbs, ?_⟩
  rw [values, List.prod_cons, pow_succ]
  convert congrArg (fun z => x.den * z) hz.symm using 1 <;> ring

private def Charge (H u p : ℕ) : Prop :=
  (p = 0 ∧ u ≤ small H) ∨
    (p.Prime ∧ small H < u ∧ ∃ k : ℕ, p^k ∣ u ∧ ¬p^k ∣ small H)

private theorem charge_exists {H u n : ℕ} {c : ℤ} {x v : ℚ}
    (hc : c ≠ 0) (hcH : c.natAbs ≤ H)
    (hu : u ∣ v.den * x.den^n * c.natAbs) :
    ∃ p ∈ insert 0 (x.den.primeFactors ∪ v.den.primeFactors), Charge H u p := by
  by_cases h : u ≤ small H
  · exact ⟨0, mem_insert_self _ _, .inl ⟨rfl, h⟩⟩
  have hd : ¬ u ∣ small H := fun hd => h (Nat.le_of_dvd (Nat.factorial_pos _) hd)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hd
  push Not at hd
  obtain ⟨p, k, hp, hpu, hps⟩ := hd
  refine ⟨p, ?_, .inr ⟨hp, lt_of_not_ge h, k, hpu, hps⟩⟩
  apply mem_insert_of_mem
  by_contra hn
  have hcp : p.Coprime (v.den * x.den^n) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    apply hn
    apply mem_union.mpr
    rcases hp.dvd_mul.mp hd with h | h
    · exact .inr (Nat.mem_primeFactors.mpr ⟨hp, h, v.den_ne_zero⟩)
    · exact .inl (Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow h, x.den_ne_zero⟩)
  exact hps (((hcp.pow_left k).dvd_of_dvd_mul_left (hpu.trans hu)).trans
    (Nat.dvd_factorial (Int.natAbs_pos.mpr hc) (hcH.trans (Nat.le_add_left _ _))))

private theorem charge_unique {H u w p : ℕ} {x : ℚ} (h : radius H < ht x)
    (hp : PairOK H x u w) (hu : Charge H u p) (hw : Charge H w p) : False := by
  rcases hu with ⟨rfl,hu⟩ | ⟨hpr,hu,k,hk,hk'⟩ <;>
    rcases hw with ⟨h0,hw⟩ | ⟨hpr',hw,l,hl,hl'⟩
  · exact h.not_ge (hp.2 hu hw)
  · exact hpr'.ne_zero rfl
  · exact hpr.ne_zero h0
  · have hd := Nat.dvd_gcd ((pow_dvd_pow p (min_le_left k l)).trans hk)
      ((pow_dvd_pow p (min_le_right k l)).trans hl)
    have hb := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hd).trans hp.1
    have hf : p ^ min k l ∣ small H := Nat.dvd_factorial (pow_pos hpr.pos _)
      (hb.trans (Nat.le_add_right _ _))
    rcases le_total k l with h | h
    · exact hk' (min_eq_left h ▸ hf)
    · exact hl' (min_eq_right h ▸ hf)

private theorem charged_length {H : ℕ} {x : ℚ} (h : radius H < ht x)
    {a : List ℕ} (hp : a.Pairwise (PairOK H x)) {s : Finset ℕ}
    (hc : ∀ u ∈ a, ∃ p ∈ s, Charge H u p) : a.length ≤ s.card := by
  induction a generalizing s with
  | nil => exact Nat.zero_le _
  | cons u a ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨p,hpS,hpU⟩ := hc u List.mem_cons_self
    have h' : a.length ≤ (s.erase p).card := by
      apply ih hp.2
      intro w hw
      obtain ⟨q,hqS,hqW⟩ := hc w (List.mem_cons_of_mem _ hw)
      refine ⟨q, mem_erase.mpr ⟨?_, hqS⟩, hqW⟩
      intro e
      exact charge_unique h (hp.1 w hw) hpU (e ▸ hqW)
    rw [card_erase_of_mem hpS] at h'
    have := card_pos.mpr ⟨p,hpS⟩
    rw [List.length_cons]
    omega

private theorem height_bound {L : List Row} {c : ℤ} {x v : ℚ} (hc : c ≠ 0)
    (hdeg : ∀ l ∈ L, 0 < (poly l).natDegree)
    (hpair : L.Pairwise fun l k => IsCoprime (poly l) (poly k))
    (e : v * denom L x = (c : ℚ))
    (budget : (x.den.primeFactors ∪ v.den.primeFactors).card < L.length) :
    ht x ≤ radius (scale L c) := by
  by_contra! h
  have hH : 0 < scale L c := by unfold scale; omega
  have hcH : c.natAbs ≤ scale L c := by unfold scale; omega
  have hL (l : Row) (hl : l ∈ L) : lengthSize l ≤ scale L c :=
    (List.le_sum_of_mem (List.mem_map_of_mem hl : lengthSize l ∈ L.map lengthSize)).trans
      (Nat.le_add_left _ _)
  have hb := charged_length h (values_pairwise hH hL hdeg hpair x)
    (fun _ hu => charge_exists hc hcH ((List.dvd_prod hu).trans (product_dvd e)))
  rw [values, List.length_cons, List.length_map] at hb
  have := hb.trans (card_insert_le _ _)
  omega

open FieldSysCommon

private theorem factorialP : Primrec Nat.factorial := by
  have h : Primrec₂ (fun n k : ℕ => (n + 1) * k) :=
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd).to₂
  apply (Primrec.nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem radiusP : Primrec radius := by
  have hc : Primrec cutoff := Primrec.nat_mul.comp (factorialP.comp Primrec.nat_double)
    (RootC.powP.comp Primrec.id Primrec.nat_double)
  have hs : Primrec small := factorialP.comp (Primrec.nat_add.comp hc Primrec.id)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.nat_double hc) hs

private theorem scaleP : Primrec₂ scale := by
  have h : Primrec lengthSize := Primrec.nat_add.comp Primrec.list_length RootC.sizeP
  exact (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 1) (primrec_int_natAbs.comp Primrec.snd))
    (Primrec.list_sum (Primrec.list_map Primrec.fst (h.comp Primrec.snd).to₂))).to₂

private theorem primeP : PrimrecPred Nat.Prime := by
  have h : PrimrecRel (fun d n : ℕ => ¬(2 ≤ d ∧ n % d = 0)) :=
    PrimrecPred.not (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)))
  refine (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.id)
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq ?_
  intro n
  rw [Nat.prime_def_lt']
  change (2 ≤ n ∧ ∀ d < n, ¬(2 ≤ d ∧ n % d = 0)) ↔ _
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact and_congr_right fun _ => ⟨fun H d hd hn h => H d hn ⟨hd,h⟩,
    fun H d hn h => H d h.1 hn h.2⟩

private theorem primeCountC : Computable (fun n : ℕ => n.primeFactors.card) := by
  have ht : PrimrecRel (fun n p : ℕ => p.Prime ∧ p ∣ n ∧ n ≠ 0) := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    exact PrimrecPred.and (primeP.comp Primrec.snd)
      (PrimrecPred.and (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd)
        (Primrec.const 0)) (PrimrecPred.not (Primrec.eq.comp Primrec.fst (Primrec.const 0))))
  have hr : Primrec (fun n : ℕ => List.range (n + 1)) :=
    Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
  refine (Primrec.list_length.to_comp.comp (RootC.filterC hr.to_comp ht.decide.to_comp)).of_eq ?_
  intro n
  let l := (List.range (n + 1)).filter (fun p => decide (p.Prime ∧ p ∣ n ∧ n ≠ 0))
  have hl : l.toFinset = n.primeFactors := by
    ext p
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      ← Nat.mem_primeFactors]
    exact and_iff_right_of_imp (fun hp => Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  rw [← hl]
  exact (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm

private theorem rawC : Computable (fun q : ℚ => (q.num,q.den)) := by
  classical
  have h : PrimrecRel (fun q : ℚ => fun t : ℤ × ℕ =>
      (0 < t.2 ∧ t.1.natAbs.Coprime t.2) ∧ mkRatSafe t = q) :=
    PrimrecPred.and (primrec_pos_coprime.comp
      (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
      (Primrec.eq.comp (primrec_mkRatSafe.comp Primrec.snd) Primrec.fst)
  obtain ⟨s, cs, hs⟩ := search h.decide.to_comp
  refine cs.of_eq_tot ?_
  intro x
  obtain ⟨t, ht, hg⟩ := hs x ⟨(x.num,x.den), decide_eq_true ⟨⟨x.pos,x.reduced⟩, mkRatSafe_rat x⟩⟩
  obtain ⟨hgood, he⟩ := of_decide_eq_true hg
  have e : (x.num,x.den) = t := by
    rw [← he, mkRatSafe_num hgood, mkRatSafe_den hgood]
  rw [e]
  exact ht

private theorem invC : Computable (fun x : ℚ => x⁻¹) := by
  refine (RootC.quotC.comp (primrec_int_ofNat.to_comp.comp (Computable.snd.comp rawC))
    (Computable.fst.comp rawC)).of_eq ?_
  intro x
  change ((x.den : ℤ) : ℚ) / (x.num : ℚ) = x⁻¹
  rw [Int.cast_natCast, ← inv_div, Rat.num_div_den]

private theorem evalC : Computable₂ (fun l : Row => fun x : ℚ => (poly l).eval x) := by
  have hb : Computable₂ (fun t : Row × ℚ => fun p : ℤ × ℚ => (p.1 : ℚ) + p.2 * t.2) :=
    (qadd.comp (RootC.castP.to_comp.comp (Computable.fst.comp Computable.snd))
      (qmul.comp (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst))).to₂
  refine (foldC Computable.fst (Computable.const 0) hb).to₂.of_eq ?_
  rintro ⟨l,x⟩
  induction l with
  | nil => simp [poly]
  | cons z l ih =>
    simp only [poly_cons, eval_add, eval_mul, eval_C, eval_X, List.foldr_cons]
    exact congrArg (fun q : ℚ => (z : ℚ) + q * x) ih

private theorem denomC : Computable₂ denom := by
  have hb : Computable₂ (fun t : List Row × ℚ => fun p : Row × ℚ =>
      (poly p.1).eval t.2 * p.2) :=
    (qmul.comp (evalC.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.fst)) (Computable.snd.comp Computable.snd)).to₂
  refine (foldC Computable.fst (Computable.const 1) hb).to₂.of_eq ?_
  rintro ⟨L,x⟩
  induction L with
  | nil => simp [denom]
  | cons l L ih =>
    simp only [denom, List.map_cons, List.prod_cons, List.foldr_cons]
    exact congrArg (fun q : ℚ => (poly l).eval x * q) ih

private abbrev Input := List Row × ℤ

private def candidate (t : Input) (x : ℚ) : ℚ × ℚ := (x, (t.2 : ℚ) / denom t.1 x)

private def accept (t : Input) (p : ℚ × ℚ) : Bool :=
  decide (p.2 * denom t.1 p.1 = (t.2 : ℚ)) &&
  decide ((p.1.den * p.2.den).primeFactors.card < t.1.length)

private def table (t : Input) : List (ℚ × ℚ) :=
  (((RootC.ratios (radius (scale t.1 t.2))).map (candidate t)).filter (accept t)).dedup

private theorem candidateC : Computable₂ candidate := by
  have hd : Computable (fun p : Input × ℚ => denom p.1.1 p.2) :=
    denomC.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hc : Computable (fun p : Input × ℚ => (p.1.2 : ℚ)) :=
    RootC.castP.to_comp.comp (Computable.snd.comp Computable.fst)
  refine (Computable.snd.pair (qmul.comp hc (invC.comp hd))).of_eq ?_
  rintro ⟨t,x⟩
  simp only [candidate, div_eq_mul_inv]

private theorem acceptC : Computable₂ accept := by
  have hx : Computable (fun p : Input × ℚ × ℚ => p.2.1) := Computable.fst.comp Computable.snd
  have hv : Computable (fun p : Input × ℚ × ℚ => p.2.2) := Computable.snd.comp Computable.snd
  have hl : Computable (fun p : Input × ℚ × ℚ => p.1.1) := Computable.fst.comp Computable.fst
  have hc : Computable (fun p : Input × ℚ × ℚ => (p.1.2 : ℚ)) :=
    RootC.castP.to_comp.comp (Computable.snd.comp Computable.fst)
  have hden : Computable Rat.den := Computable.snd.comp rawC
  exact (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (qmul.comp hv (denomC.comp hl hx)) hc)
    (Primrec.nat_lt.decide.to_comp.comp
      (primeCountC.comp (Primrec.nat_mul.to_comp.comp (hden.comp hx) (hden.comp hv)))
      (Primrec.list_length.to_comp.comp hl))).to₂

private theorem tableC : Computable table :=
  RootC.dedupP.to_comp.comp (RootC.filterC (mapC
    (RootC.ratiosC.comp (radiusP.to_comp.comp (scaleP.to_comp.comp Computable.fst Computable.snd)))
    candidateC) acceptC)

private theorem table_spec {L : List Row} {c : ℤ} (hc : c ≠ 0)
    (hdeg : ∀ l ∈ L, 0 < (poly l).natDegree)
    (hpair : L.Pairwise fun l k => IsCoprime (poly l) (poly k)) (x v : ℚ) :
    (x,v) ∈ table (L,c) ↔ v * denom L x = (c:ℚ) ∧
      (x.den.primeFactors ∪ v.den.primeFactors).card < L.length := by
  rw [table, List.mem_dedup, List.mem_filter]
  have ht : accept (L,c) (x,v) = true ↔ v * denom L x = (c:ℚ) ∧
      (x.den.primeFactors ∪ v.den.primeFactors).card < L.length := by
    simp only [accept, Bool.and_eq_true, decide_eq_true_eq,
      Nat.primeFactors_mul x.den_ne_zero v.den_ne_zero]
  rw [ht]
  refine and_iff_right_of_imp ?_
  rintro ⟨e,h⟩
  have hh := height_bound hc hdeg hpair e h
  have hd : denom L x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    exact hc (Int.cast_eq_zero.mp e.symm)
  refine List.mem_map.mpr ⟨x, ?_, Prod.ext rfl ((div_eq_iff hd).mpr e.symm)⟩
  apply (RootC.ratios_iff _ _).mpr
  refine ⟨x.num, (x.den : ℤ), ?_, ?_, ?_⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast (le_max_left _ _).trans hh
  · rw [Nat.abs_cast]
    exact_mod_cast (le_max_right _ _).trans hh
  · rw [Int.cast_natCast, x.num_div_den]

end
end Conjectures.CenterManuscripts.ReciprocalBudget

open Conjectures.CenterManuscripts.ReciprocalBudget in
theorem Conjectures.CenterManuscripts.HqqReciprocalBudget : (by
  classical
  exact let P := fun l : List ℤ => (l.zipIdx.map fun t => Polynomial.C (t.1 : ℚ) * Polynomial.X^t.2).sum; ∃ f : List (List ℤ) × ℤ →. List (ℚ × ℚ), Partrec f ∧ ∀ L : List (List ℤ), ∀ c : ℤ, 2 ≤ L.length → c ≠ 0 → (∀ l ∈ L, 0 < (P l).natDegree) → L.Pairwise (fun l k => IsCoprime (P l) (P k)) → ∃ w ∈ f (L,c), w.Nodup ∧ ∀ x v : ℚ, ((x,v) ∈ w ↔ v*(L.map fun l => (P l).eval x).prod = (c:ℚ) ∧ (x.den.primeFactors ∪ v.den.primeFactors).card < L.length)) := by
  classical
  refine ⟨fun t => Part.some (table t), tableC, ?_⟩
  intro L c _ hc hdeg hp
  exact ⟨table (L,c), Part.mem_some _, List.nodup_dedup _, table_spec hc hdeg hp⟩
