import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.UnitProjection

-- RadicalIndex

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {ι : Type} [Fintype ι]


theorem approx_vector (T : ι → ℕ) (ht : ∀ i, 0 < T i) (z : ι → ℝ) :
    ∃ (a : ι → ℤ) (k : ℤ), k ≠ 0 ∧ k.natAbs ≤ ∏ i, T i ∧
      ∀ i, |(a i:ℝ) - k * z i| * (T i:ℝ) < 1 := by
  classical
  let A := ∏ i, T i
  let f (x : Fin (A+1)) (i : ι) := (x.val:ℝ) * z i
  let g (x : Fin (A+1)) (i : ι) := Int.fract (f x i) * (T i:ℝ)
  have hg (x i) : 0 ≤ g x i := mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _)
  let F : Fin (A+1) → ∀ i, Fin (T i) := fun x i ↦
    ⟨⌊g x i⌋₊,(Nat.floor_lt (hg x i)).mpr
      (mul_lt_of_lt_one_left (by exact_mod_cast ht i) (Int.fract_lt_one _))⟩
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    rw [Fintype.card_pi]; simp [A])
  let a (i : ι) := ⌊f x i⌋ - ⌊f y i⌋
  let k : ℤ := x.val - (y.val:ℤ)
  have ha (i) : |(a i:ℝ) - k * z i| * (T i:ℝ) < 1 := by
    have he' : ⌊g x i⌋₊ = ⌊g y i⌋₊ := congrArg Fin.val (congrFun he i)
    have h1 := Nat.floor_le (hg x i)
    have h2 := Nat.lt_floor_add_one (g x i)
    rw [he'] at h1 h2
    have h3 := Nat.floor_le (hg y i)
    have h4 := Nat.lt_floor_add_one (g y i)
    rw [← abs_of_nonneg (Nat.cast_nonneg (T i) (α := ℝ)),← abs_mul]
    have eq : ((a i:ℝ) - k * z i) * T i = g y i - g x i := by
      simp only [a,k,g,Int.fract,f,Int.cast_sub,Int.cast_natCast]
      ring
    rw [eq,abs_lt]
    constructor <;> linarith only [h1,h2,h3,h4]
  have hk : |(k:ℝ)| ≤ A := by
    simp only [k,Int.cast_sub,Int.cast_natCast,abs_le]
    have hx : (x.val:ℝ) ≤ A := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    have hy : (y.val:ℝ) ≤ A := by exact_mod_cast Nat.le_of_lt_succ y.isLt
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x.val,Nat.cast_nonneg (α := ℝ) y.val]

  refine ⟨a,k,?_,?_,ha⟩
  · simp only [k,sub_ne_zero,ne_eq,Nat.cast_inj]
    exact fun h ↦ hxy (Fin.ext h)
  · have hh : (k.natAbs:ℝ) ≤ A := by simpa using hk
    exact_mod_cast hh

variable {K : Type} [Field K] [NumberField K] {w : ι → K}

theorem radical_index [Nonempty ι] (hw : ∀ i, w i ≠ 0) (hi : Independent w)
    (T : ι → ℕ) (ht : ∀ i, 0 < T i)
    (hh : ∀ i, 36 * (Module.finrank ℚ K:ℝ) * Fintype.card ι * logHeight₁ (w i) ≤ T i)
    (r : ι → ℤ) {N : ℤ} (hN : N ≠ 0) {y : K} (hy : y ≠ 0)
    (he : ∏ i, w i ^ r i = y^N) :
    ∃ k : ℤ, k ≠ 0 ∧ k.natAbs ≤ ∏ i, T i ∧ ∀ i, N ∣ r i * k := by
  obtain ⟨a,k,hk,hkt,ha⟩ := approx_vector T ht (fun i ↦ (r i:ℝ) / N)
  refine ⟨k,hk,hkt,?_⟩
  let d := Module.finrank ℚ K
  let m := Fintype.card ι
  have hd : 0 < d := Module.finrank_pos
  have hm : 0 < m := Fintype.card_pos
  let x := (∏ i, w i ^ a i) / y^k
  have hx : x ≠ 0 := div_ne_zero (prod_ne_zero_iff.mpr
    (fun i _ ↦ zpow_ne_zero _ (hw i))) (zpow_ne_zero _ hy)
  let b (i : ι) := a i * N - r i * k
  have eq : ∏ i, w i ^ b i = x ^ N := by
    unfold b x
    rw [monomial_sub hw,he,div_zpow,← zpow_mul,← zpow_mul,mul_comm k]
  by_cases hb : b = 0
  · intro i
    have hz : a i * N - r i * k = 0 := congrFun hb i
    exact ⟨a i,by rw [← sub_eq_zero.mp hz,mul_comm]⟩
  have hn (l : ℕ) (hl : 0 < l) : x^l ≠ 1 := by
    intro h
    apply monomial_not_root hi hb l hl
    rw [eq,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,h,one_zpow]
  exfalso
  have hf := height_floor x hx hn
  have hmain : |(N:ℝ)| * logHeight₁ x ≤ ∑ i, |(b i:ℝ)| * logHeight₁ (w i) := by
    have h := logHeight₁_prod_le univ (fun i ↦ w i ^ b i)
    rw [eq] at h
    simpa only [logHeight₁_zpow,Nat.cast_natAbs,Int.cast_abs] using h
  have hrp : 0 < |(N:ℝ)| := abs_pos.mpr (by exact_mod_cast hN)
  have hterm (i) : |(b i:ℝ)| * logHeight₁ (w i) < |(N:ℝ)| / (36 * d * m) := by
    have he' : |(b i:ℝ)| = |(a i:ℝ) - k * ((r i:ℝ) / N)| * |(N:ℝ)| := by
      rw [← abs_mul]
      congr 1
      have : (N:ℝ) ≠ 0 := abs_pos.mp hrp
      simp only [b,Int.cast_sub,Int.cast_mul]
      field_simp

    rw [he',lt_div_iff₀ (by positivity)]
    have h1 := (mul_le_mul_of_nonneg_left (hh i)
      (abs_nonneg _)).trans_lt (ha i)
    have h2 := mul_lt_mul_of_pos_right h1 hrp
    dsimp only [d,m]
    linarith only [h2]
  have hlt := hmain.trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ hterm i))
  rw [sum_const,card_univ,nsmul_eq_mul] at hlt
  apply (mul_le_mul_of_nonneg_left hf hrp.le).not_gt
  refine hlt.trans_eq ?_
  change (m:ℝ) * _ = _ * (1/(36*d))
  field_simp
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalPower

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}

lemma strip_prime_power {ℓ t e : ℕ} (hp : ℓ.Prime) {a k : ℤ}
    (hk : k ≠ 0) (hb : k.natAbs ≤ ℓ^e)
    (h : (ℓ:ℤ)^(t+e) ∣ a*k) : (ℓ:ℤ)^t ∣ a := by
  have hp' : Prime (ℓ:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  induction e generalizing k with
  | zero =>
    refine hp'.pow_dvd_of_dvd_mul_right t ?_ h
    intro hh
    have := Int.natAbs_le_of_dvd_ne_zero hh hk
    simp only [Int.natAbs_natCast] at this
    rw [pow_zero] at hb
    have := hp.two_le
    omega
  | succ e ih =>
    rw [← Nat.add_assoc,pow_succ] at h
    by_cases hdiv : (ℓ:ℤ) ∣ k
    · obtain ⟨k,rfl⟩ := hdiv
      rw [mul_comm (ℓ:ℤ) k,← mul_assoc] at h
      have hn : (ℓ:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      refine ih (right_ne_zero_of_mul hk) ?_ ((mul_dvd_mul_iff_right hn).mp h)
      rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ,mul_comm] at hb
      exact Nat.le_of_mul_le_mul_right hb hp.pos
    · exact hp'.pow_dvd_of_dvd_mul_right t hdiv
        (dvd_trans (dvd_mul_of_dvd_left (pow_dvd_pow (ℓ:ℤ) (Nat.le_add_right t e)) _) h)

variable {u : Fin (s-1) → K} {q ℓ e t : ℕ}

theorem radical_power (hs : 2 ≤ s) (hq : 1 < q) (hp : ℓ.Prime)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hb : M s (Module.finrank ℚ K) q * P s (Module.finrank ℚ K)
      (∏ i, logHeight₁ (u i)) ≤ (ℓ:ℝ)^e)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hL : ¬ ℓ ∣ Module.finrank K L) {m : ℕ} (hm : ¬ ℓ ∣ m)
    (r : Fin (s-1) → ℤ) {y : L} (hy : y ≠ 0)
    (he : algebraMap K L ((∏ i, u i ^ r i)^m) = y^(ℓ^(t+e))) :
    ∀ i, (ℓ:ℤ)^t ∣ r i := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  let d := Module.finrank ℚ K
  let b i := r i * (m:ℤ) * (Module.finrank K L:ℤ)
  have he' : ∏ i, u i ^ b i = (Algebra.norm K y) ^ ((ℓ^(t+e):ℕ):ℤ) := by
    have h := congrArg (Algebra.norm K) he
    rw [Algebra.norm_algebraMap,map_pow] at h
    simpa only [b,zpow_mul,zpow_natCast,prod_pow] using h
  obtain ⟨T,hT,h1,h2⟩ := projection_grid (s := s) hs hq hu hi
  have h3 (i) : 36 * (d:ℝ) * Fintype.card (Fin (s-1)) * logHeight₁ (u i) ≤ T i := by
    refine le_trans ?_ (h1 i)
    rw [Fintype.card_fin]
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_logHeight₁ _)
    exact mul_le_mul (by change 36*(d:ℝ) ≤ 72*(d:ℝ)^2; nlinarith)
      (Nat.cast_le.mpr (Nat.sub_le s 1)) (by positivity) (by positivity)
  have : Nonempty (Fin (s-1)) := ⟨⟨0,by omega⟩⟩
  have hℓ := hp.pos
  obtain ⟨k,hk,hk',hdv⟩ := radical_index hu hi T hT h3 b
    (by positivity : ((ℓ^(t+e):ℕ):ℤ) ≠ 0) (Algebra.norm_ne_zero_iff.mpr hy) he'
  have ht : ∏ i, T i ≤ ℓ^e := by
    have hl : ∏ i, (T i:ℝ) ≤ (ℓ:ℝ)^e := (le_mul_of_one_le_left
      (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans (h2.trans hb)
    exact_mod_cast hl
  have hp' : Prime (ℓ:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  intro i
  have hv := hdv i
  rw [Nat.cast_pow] at hv
  have hdiv := strip_prime_power hp hk (hk'.trans ht) hv
  exact hp'.pow_dvd_of_dvd_mul_right t (mt Int.natCast_dvd_natCast.mp hm)
    (hp'.pow_dvd_of_dvd_mul_right t (mt Int.natCast_dvd_natCast.mp hL) hdiv)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- KummerTrace

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
variable {K E : Type} [Field K] [Field E] [Algebra K E] {ℓ : ℕ}

def contains (K : Type) {E : Type} [Field K] [Field E] [Algebra K E] (x : E) :=
  ∃ y : K, algebraMap K E y = x

lemma trace_zero [FiniteDimensional K E] (hp : ℓ.Prime) {x : E} {a : K}
    (hx : x^ℓ = algebraMap K E a) (hn : ∀ b : K, b^ℓ ≠ a) :
    Algebra.trace K E x = 0 := by
  have hmin : (X^ℓ - Polynomial.C a : K[X]) = minpoly K x :=
    minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hp hn)
      (by simp [hx]) (monic_X_pow_sub_C _ hp.ne_zero)
  have h2 := hp.two_le
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,← hmin,nextCoeff,natDegree_X_pow_sub_C]
  simp [hp.ne_zero,coeff_X_pow,coeff_C,show ℓ-1 ≠ 0 by omega,show ℓ-1 ≠ ℓ by omega]

lemma no_power (hp : ℓ.Prime) (hμ : ∀ z : E, z^ℓ = 1 → contains K z)
    {x : E} {a : K} (hx : x^ℓ = algebraMap K E a) (hn : ¬ contains K x) :
    ∀ b : K, b^ℓ ≠ a := by
  rintro b rfl
  rw [map_pow] at hx
  have hb : algebraMap K E b ≠ 0 := by
    intro hz
    rw [hz,zero_pow hp.ne_zero] at hx
    exact hn ⟨0,by rw [map_zero,eq_zero_of_pow_eq_zero hx]⟩
  obtain ⟨y,hy⟩ := hμ (x / algebraMap K E b) (by
    rw [div_pow,hx,div_self (pow_ne_zero _ hb)])
  exact hn ⟨y*b,by rw [map_mul,hy,div_mul_cancel₀ _ hb]⟩

open Classical in
theorem filter_zero [CharZero K] (hp : ℓ.Prime)
    (hμ : ∀ z : E, z^ℓ = 1 → contains K z)
    {ι : Type} [Fintype ι] (x : ι → E) (a : ι → K)
    (hx : ∀ i, contains K ((x i)^ℓ)) (S : Finset ι)
    (hs : ∑ i ∈ S, algebraMap K E (a i) * x i = 0) :
    ∑ i ∈ S.filter (fun i ↦ contains K (x i)), algebraMap K E (a i) * x i = 0 := by
  let A := IntermediateField.adjoin K (Set.range x)
  have ha : ∀ z ∈ Set.range x, IsIntegral K z := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc⟩ := hx i
    exact IsIntegral.of_pow hp.pos (hc ▸ isIntegral_algebraMap)
  let : FiniteDimensional K A := IntermediateField.finiteDimensional_adjoin ha
  let y (i : ι) : A := ⟨x i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  let f := algebraMap A E
  have fy (i) : f (y i) = x i := rfl
  have fm (c : K) : f (algebraMap K A c) = algebraMap K E c := rfl
  have hS : ∑ i ∈ S, a i • y i = 0 := by
    apply f.injective
    simp only [Algebra.smul_def,map_sum,map_mul,fy,fm,map_zero]
    exact hs
  have htr (i) : algebraMap K E (Algebra.trace K A (y i)) =
      if contains K (x i) then (Module.finrank K A:E) * x i else 0 := by
    split
    next hi =>
      obtain ⟨b,hb⟩ := hi
      have he : y i = algebraMap K A b := f.injective (by rw [fy,fm,hb])
      rw [he,Algebra.trace_algebraMap,map_nsmul,nsmul_eq_mul,hb]
    next hi =>
      obtain ⟨b,hb⟩ := hx i
      have he : y i ^ ℓ = algebraMap K A b := f.injective (by rw [map_pow,fy,fm,hb])
      rw [trace_zero hp he (no_power hp hμ hb.symm hi),map_zero]
  have ht := congrArg (algebraMap K E) (congrArg (Algebra.trace K A) hS)
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,htr,map_zero] at ht
  have hne : (Module.finrank K A:E) ≠ 0 := by
    rw [← map_natCast (algebraMap K E)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  apply mul_left_cancel₀ hne
  rw [mul_zero,sum_filter,mul_sum]
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun i _ ↦ ?_
  split <;> ring
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- KummerField

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open IntermediateField
variable {K E : Type} [Field K] [Field E] [Algebra K E]

lemma contains_iff (L : IntermediateField K E) (x : E) :
    contains L x ↔ x ∈ L := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · exact fun hx ↦ ⟨⟨x,hx⟩,rfl⟩

lemma cube_eq {z : E} (hz : z^3 = 1) (hn : z ≠ 1) : z^2 + z + 1 = 0 := by
  apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1) = 0 by
    rw [show (z-1)*(z^2+z+1) = z^3-1 by ring,hz,sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem prepare (K E : Type) [Field K] [Field E] [Algebra K E] {ℓ : ℕ}
    (hc : ℓ = 2 ∨ ℓ = 3) :
    ∃ L : IntermediateField K E, FiniteDimensional K L ∧ Module.finrank K L < ℓ ∧
      ∀ z : E, z^ℓ = 1 → z ∈ L := by
  rcases hc with rfl | rfl
  · refine ⟨⊥,inferInstance,by rw [IntermediateField.finrank_bot (F := K) (E := E)]; decide,fun z hz ↦ ?_⟩
    rcases sq_eq_one_iff.mp hz with rfl|rfl
    · exact one_mem _
    · exact neg_mem (one_mem _)
  by_cases he : ∃ w : E, w^3 = 1 ∧ w ≠ 1
  swap
  · refine ⟨⊥,inferInstance,by rw [IntermediateField.finrank_bot (F := K) (E := E)]; decide,fun z hz ↦ ?_⟩
    rw [show z = 1 from Classical.byContradiction (fun hn ↦ he ⟨z,hz,hn⟩)]
    exact one_mem _
  obtain ⟨w,hw,hw'⟩ := he
  have hw2 := cube_eq hw hw'
  have hi : IsIntegral K w := IsIntegral.of_pow (by decide : 0 < 3)
    (by rw [hw]; exact isIntegral_one)
  refine ⟨K⟮w⟯,adjoin.finiteDimensional hi,?_,?_⟩
  · let P : K[X] := X^2 + X + 1
    have hdeg : P.natDegree = 2 := by
      have h : (X^2 + X : K[X]).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
      unfold P
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h]; simp),h]
    have hm : P.Monic := by
      rw [Monic,leadingCoeff,hdeg]
      unfold P
      rw [coeff_add,coeff_add,coeff_X_pow,coeff_X,coeff_one]; norm_num
    have hz : (aeval w) P = 0 := by simpa [P] using hw2
    rw [adjoin.finrank hi]
    exact Nat.lt_succ_of_le ((natDegree_le_natDegree (minpoly.min K w hm hz)).trans hdeg.le)
  intro z hz
  have hmem := mem_adjoin_simple_self K w
  by_cases h1 : z = 1
  · rw [h1]; exact one_mem _
  have h2 := cube_eq hz h1
  have h3 : (z-w)*(z+w+1) = 0 := by linear_combination h2 - hw2
  rcases mul_eq_zero.mp h3 with h | h
  · rw [sub_eq_zero.mp h]; exact hmem
  · rw [show z = -(w+1) by linear_combination h]
    exact neg_mem (add_mem hmem (one_mem _))

def radix (p : ℕ) := if p = 2 then 3 else 2

lemma radix_choice (p : ℕ) : radix p = 2 ∨ radix p = 3 := by unfold radix; split <;> simp
lemma prime (p : ℕ) : (radix p).Prime := by rcases radix_choice p with h|h <;> rw [h] <;> decide
lemma distinct (p : ℕ) : radix p ≠ p := by unfold radix; split <;> omega

variable [NumberField K] {v : FinitePlace K} {p r : ℕ}
lemma coprime_pow (hp : p.Prime) (r : ℕ) : ¬ radix p ∣ p^r :=
  fun h ↦ distinct p ((Nat.prime_dvd_prime_iff_eq (prime p) hp).mp ((prime p).dvd_of_dvd_pow h))

lemma radix_norm (D : Depth v p r) (s : ℕ) : ‖((radix p:ℕ):Kv v)^s‖ = 1 := by
  have h : ¬(p:ℤ) ∣ (radix p:ℤ) := fun he ↦ distinct p
    ((Nat.prime_dvd_prime_iff_eq D.prime (prime p)).mp (Int.natCast_dvd_natCast.mp he)).symm
  rw [norm_pow,show ‖(radix p:Kv v)‖ = 1 by simpa using unit_coeff D.prime D.small h,one_pow]

lemma divided_norm (D : Depth v p r) (x : Kv v) (s : ℕ) :
    ‖x / (radix p:Kv v)^s‖ = ‖x‖ := by rw [norm_div,radix_norm D,div_one]
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- KummerSieve

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical
variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {ℓ : ℕ}

structure Tower (ι E : Type) [Field E] (ℓ : ℕ) where
  X : ℕ → ι → E
  ne : ∀ s i, X s i ≠ 0
  step : ∀ s i, X (s+1) i ^ ℓ = X s i

namespace Tower
variable [Fintype ι] (R : Tower ι E ℓ) (L : IntermediateField K E)

def ratio (s : ℕ) (j i : ι) := R.X s i / R.X s j

omit [Fintype ι] in
lemma ratio_step (s : ℕ) (j i : ι) :
    R.ratio (s+1) j i ^ ℓ = R.ratio s j i := by
  rw [ratio,div_pow,R.step,R.step]; rfl

omit [Fintype ι] in
lemma ratio_power (s : ℕ) (j i : ι) :
    R.ratio s j i ^ (ℓ^s) = R.ratio 0 j i := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ',pow_mul,R.ratio_step,ih]

def keep (s : ℕ) (j : ι) := univ.filter fun i ↦ R.ratio s j i ∈ L

lemma mem (s : ℕ) (j i : ι) : i ∈ R.keep L s j ↔ R.ratio s j i ∈ L := by simp [keep]

lemma anchor (s : ℕ) (j : ι) : j ∈ R.keep L s j :=
  (R.mem L s j j).mpr (by rw [ratio,div_self (R.ne _ _)]; exact one_mem _)

lemma nested (s : ℕ) (j : ι) : R.keep L (s+1) j ⊆ R.keep L s j := by
  intro i hi
  rw [R.mem,← R.ratio_step]
  exact pow_mem ((R.mem L _ _ _).mp hi) _

omit [Fintype ι] in
lemma ratio_mem (hp : ℓ.Prime) {n : ℕ} (hn : ¬ ℓ ∣ n) {s : ℕ} {i j : ι}
    (hi : R.ratio s j i ∈ L) :
    R.ratio (s+1) j i ^ n ∈ L ↔ R.ratio (s+1) j i ∈ L := by
  refine ⟨fun h ↦ ?_,fun h ↦ pow_mem h _⟩
  obtain ⟨a,b,hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  let x := R.ratio (s+1) j i
  have hx : x ≠ 0 := div_ne_zero (R.ne _ _) (R.ne _ _)
  have he : x = (x^ℓ)^a * (x^n)^b := by
    rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,← zpow_add₀ hx,
      mul_comm _ a,mul_comm _ b,hab,zpow_one]
  change x ∈ L
  rw [he,show x^ℓ = _ from R.ratio_step s j i]
  exact L.mul_mem (L.pow_mem hi _) (L.pow_mem h _)

theorem split [CharZero K] (hp : ℓ.Prime) (hμ : ∀ z : E, z^ℓ = 1 → z ∈ L)
    {n : ℕ} (hn : ¬ ℓ ∣ n) (s : ℕ) (j : ι) (a : ι → K)
    (hs : ∑ i ∈ R.keep L s j, algebraMap K E (a i) * R.X (s+1) i ^ n = 0) :
    ∑ i ∈ R.keep L (s+1) j, algebraMap K E (a i) * R.X (s+1) i ^ n = 0 := by
  let S := R.keep L s j
  let x i := if i ∈ S then R.ratio (s+1) j i ^ n else 0
  let c i := algebraMap K L (a i)
  have hx (i) : contains L ((x i)^ℓ) := by
    rw [contains_iff]
    unfold x
    split
    next hi =>
      rw [← pow_mul,mul_comm,pow_mul,R.ratio_step]
      exact pow_mem ((R.mem L _ _ _).mp hi) _
    next => rw [zero_pow hp.ne_zero]; exact zero_mem _
  have eq (T : Finset ι) (ht : T ⊆ S) :
      ∑ i ∈ T, algebraMap L E (c i) * x i =
        (∑ i ∈ T, algebraMap K E (a i) * R.X (s+1) i ^ n) / R.X (s+1) j ^ n := by
    rw [sum_div]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [show x i = _ from ite_eq_left (ht hi),ratio,div_pow,← mul_div_assoc]
    rfl
  have h := filter_zero hp (fun z hz ↦ (contains_iff L z).mpr (hμ z hz))
    x c hx S (by rw [eq S (Subset.refl _),hs,zero_div])
  have heq : S.filter (fun i ↦ contains L (x i)) = R.keep L (s+1) j := by
    ext i
    rw [mem_filter,contains_iff]
    constructor
    · rintro ⟨hi,hx⟩
      rw [show x i = _ from ite_eq_left hi] at hx
      exact (R.mem L _ _ _).mpr ((R.ratio_mem L hp hn ((R.mem L _ _ _).mp hi)).mp hx)
    · intro hi
      have h1 := R.nested L s j hi
      exact ⟨h1,by rw [show x i = _ from ite_eq_left h1]; exact pow_mem ((R.mem L _ _ _).mp hi) _⟩
  rw [heq,eq _ (R.nested L s j)] at h
  exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ (R.ne _ _))
end Tower
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- KummerIsolate

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical
variable {K E ι : Type} [Field K] [Field E] [Algebra K E] [NumberField K] [Fintype ι]
    {s q m ℓ e t : ℕ} {u : Fin (s-1) → K} {a : ι → Fin (s-1) → ℕ}

lemma logarithmic_steps {A : ℝ} (ha : 1 ≤ A) (hp : ℓ.Prime) :
    ∃ e : ℕ, A < (ℓ:ℝ)^e ∧ (e:ℝ)*log ℓ ≤ log A + log ℓ := by
  have hl : (1:ℝ) < ℓ := by exact_mod_cast hp.one_lt
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near ha hl
  refine ⟨n+1,h2,?_⟩
  have h := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h
  rw [Nat.cast_succ,add_mul,one_mul]
  exact add_le_add_left h _

lemma eq_of_small_difference {x y T : ℕ} (hx : x < T) (hy : y < T)
    (hd : (T:ℤ) ∣ (x:ℤ) - y) : x = y := by
  by_contra hn
  have he := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
  rw [Int.natAbs_natCast] at he
  omega

theorem Tower.separation (R : Tower ι E ℓ) (L : IntermediateField K E)
    [FiniteDimensional K L] (hL : Module.finrank K L < ℓ)
    (hs : 2 ≤ s) (hq : 1 < q) (hp : ℓ.Prime) (hm : ¬ ℓ ∣ m)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hb : M s (Module.finrank ℚ K) q * P s (Module.finrank ℚ K)
      (∏ i, logHeight₁ (u i)) ≤ (ℓ:ℝ)^e)
    (j : ι) (h0 : ∀ i, R.ratio 0 j i =
      algebraMap K E ((∏ k, u k ^ ((a i k:ℤ) - a j k)) ^ m)) (i : ι)
    (hx : i ∈ R.keep L (t+e) j) : ∀ k, (ℓ:ℤ)^t ∣ (a i k:ℤ) - a j k := by
  let y : L := ⟨R.ratio (t+e) j i,(R.mem L _ _ _).mp hx⟩
  have hy : y ≠ 0 := fun h ↦ div_ne_zero (R.ne _ _) (R.ne _ _) (congrArg Subtype.val h)
  have hdeg : ¬ℓ ∣ Module.finrank K L :=
    fun h ↦ hL.not_ge (Nat.le_of_dvd Module.finrank_pos h)
  refine radical_power (s := s) hs hq hp hu hi hb hdeg hm
    (fun k ↦ (a i k:ℤ) - a j k) hy ?_
  apply (algebraMap L E).injective
  rw [← IsScalarTower.algebraMap_apply K L E,← h0,map_pow]
  exact (R.ratio_power _ _ _).symm

theorem Tower.isolate (R : Tower ι E ℓ) (L : IntermediateField K E)
    [FiniteDimensional K L] (hL : Module.finrank K L < ℓ)
    (hs : 2 ≤ s) (hq : 1 < q) (hp : ℓ.Prime) (hm : ¬ ℓ ∣ m)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hb : M s (Module.finrank ℚ K) q * P s (Module.finrank ℚ K)
      (∏ i, logHeight₁ (u i)) ≤ (ℓ:ℝ)^e)
    (ha : Function.Injective a) (ht : ∀ i k, a i k < ℓ^t)
    (j : ι) (h0 : ∀ i, R.ratio 0 j i =
      algebraMap K E ((∏ k, u k ^ ((a i k:ℤ) - a j k)) ^ m)) :
    R.keep L (t+e) j = {j} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨R.anchor L _ j,fun i hi' ↦ ha (funext fun k ↦ ?_)⟩
  exact eq_of_small_difference (ht i k) (ht j k) (by
    rw [Nat.cast_pow]
    exact R.separation L hL hs hq hp hm hu hi hb j h0 i hi' k)
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- KummerLocal

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
variable {K ι κ : Type} [Field K] [NumberField K] {v : FinitePlace K}
    {p r : ℕ} {u : κ → K} [Fintype κ] {a : ι → κ → ℕ} {o : κ → ℕ}

def roots (D : Depth v p r) (z : ι → Kv v) (hz : ∀ i, ‖z i‖ ≤ rad v p) :
    Tower ι (Kv v) (radix p) where
  X s i := expKv (z i / (radix p:Kv v)^s)
  ne s i := by
    have hb := (divided_norm D (z i) s).trans_le (hz i)
    have hh : rad v p < 1 := exp_lt_one_iff.mpr (by
      have := D.loss_pos
      have := logQ_pos v
      linarith)
    intro he
    have hl := (D.exp_close hb).trans_lt (hb.trans_lt hh)
    rw [he,zero_sub,norm_neg,norm_one] at hl
    exact lt_irrefl _ hl
  step s i := by
    have hb := (divided_norm D (z i) (s+1)).trans_le (hz i)
    have hd : (radix p:Kv v) ≠ 0 := by
      have h := radix_norm D 1
      rw [pow_one] at h
      exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    rw [← D.exp_nat hb,pow_succ]
    congr 1
    field_simp

def diff (a : ι → κ → ℕ) (o : κ → ℕ) (i : ι) (k : κ) : ℤ := (a i k:ℤ) - o k

theorem local_tower (D : Depth v p r) (hq : ∃ f : ℕ, 0 < f ∧ normQ v = p^f)
    (hr : 2 * Module.finrank ℚ K < p^r*(p-1)) (hu : ∀ k, u k ≠ 0)
    (hs : ∀ i, v (1-∏ k, u k ^ diff a o i k) < 1) :
    ∃ R : Tower ι (Kv v) (radix p),
      (∀ s i, R.X s i =
        expKv (frequency (diff a o i) (rescale (normQ v-1)
          (fun k ↦ localLog v p r (localUnit v (u k)))) / (radix p:Kv v)^s)) ∧
      (∀ i, R.X 0 i = algebraMap K (Kv v) ((∏ k, u k ^ diff a o i k) ^ (p^r))) ∧
      (∀ j i, R.ratio 0 j i = algebraMap K (Kv v)
        ((∏ k, u k ^ ((a i k:ℤ) - a j k)) ^ (p^r))) := by
  let z := rescale (normQ v-1) (fun k ↦ localLog v p r (localUnit v (u k)))
  have hstep (i) := Step.reduced D hq (hs i)
  have hb (i) : ‖frequency (diff a o i) z‖ ≤ rad v p := by
    refine frequency_le (exp_pos _).le (fun k ↦ ?_) _
    unfold z rescale
    rw [norm_div,(hstep i).coprime,div_one]
    exact D.radius hr (localUnit_val v (hu k))
  let R := roots D (fun i ↦ frequency (diff a o i) z) hb
  have h0 (i) : R.X 0 i = algebraMap K (Kv v) ((∏ k, u k ^ diff a o i k) ^ (p^r)) := by
    have h := (hstep i).exp_frequency D hr hu 1
    simp only [Nat.cast_one,one_mul,node,mul_one] at h
    change expKv (_ / (radix p:Kv v)^0) = _
    rw [pow_zero,div_one]
    exact h
  refine ⟨R,fun _ _ ↦ rfl,h0,fun j i ↦ ?_⟩
  rw [Tower.ratio,h0,h0,← map_div₀,← div_pow,← prod_div_distrib]
  congr 2
  exact prod_congr rfl fun k _ ↦ by
    rw [← zpow_sub₀ (hu k)]
    simp [diff]
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- KummerTerminal

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical

theorem hasse_count {f : ℤ[X]} (hf : f ≠ 0) {ι : Type} [Fintype ι] {m : ℕ}
    (z : ι → ℤ) (hz : Function.Injective z)
    (h : ∀ i, ∀ k < m, (hasseDeriv k f).eval (z i) = 0) :
    Fintype.card ι * m ≤ f.natDegree := by
  have h1 (i) : m ≤ f.roots.count (z i) := by
    rw [count_roots,le_rootMultiplicity_iff hf,X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
    exact fun k hk ↦ (taylor_coeff _ _ _).trans (h i k hk)
  by_cases hm : m = 0
  · simp [hm]
  have h2 : univ.image z ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Nat.pos_of_ne_zero hm).trans_le (h1 i)))
  calc
    Fintype.card ι * m = ∑ _i : ι, m := by simp
    _ ≤ ∑ i, f.roots.count (z i) := sum_le_sum (fun i _ ↦ h1 i)
    _ = ∑ x ∈ univ.image z, f.roots.count x := by rw [sum_image hz.injOn]
    _ ≤ ∑ x ∈ f.roots.toFinset, f.roots.count x := sum_le_sum_of_subset_of_nonneg h2
      (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ f.natDegree := by rw [Multiset.toFinset_sum_count_eq]; exact card_roots' _

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] [CharZero K] [Fintype ι]
    {ℓ N s m : ℕ}

theorem Tower.terminal (R : Tower ι E ℓ) (L : IntermediateField K E)
    (hp : ℓ.Prime) (hμ : ∀ x : E, x^ℓ = 1 → x ∈ L)
    (j : ι) (hiso : R.keep L (s+1) j = {j})
    (f : ι → ℤ[X]) (hf : f j ≠ 0) (hd : (f j).natDegree < N*m)
    (hvan : ∀ n < ℓ*N, ¬ ℓ ∣ n → ∀ k < m,
      ∑ i ∈ R.keep L s j, algebraMap K E (special f n k i:K) * R.X (s+1) i ^ n = 0) :
    False := by
  let z (i : Fin N) := ℓ * i.val + 1
  have hz : Function.Injective (fun i ↦ (z i:ℤ)) := by
    intro i j he
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel (Nat.cast_injective he :
      ℓ*i.val+1 = ℓ*j.val+1))
  have h : Fintype.card (Fin N) * m ≤ (f j).natDegree := by
    apply hasse_count hf _ hz
    intro i k hk
    have hn : z i < ℓ*N := by
      have h1 := Nat.mul_le_mul_left ℓ (show i.val+1 ≤ N from i.isLt)
      rw [Nat.mul_add,Nat.mul_one] at h1
      have := hp.two_le
      unfold z
      omega
    have hnd : ¬ ℓ ∣ z i := fun he ↦ hp.not_dvd_one
      ((Nat.dvd_add_right (dvd_mul_right ℓ i.val)).mp he)
    have he := R.split L hp hμ hnd s j (fun i' ↦ (special f (z i) k i':K))
      (hvan _ hn hnd k hk)
    rw [hiso,sum_singleton] at he
    exact Int.cast_eq_zero.mp ((map_eq_zero _).mp
      ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (R.ne _ _))))
  rw [Fintype.card_fin] at h
  exact hd.not_ge h
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- UnitMargin

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {s d q : ℕ} {V B δ : ℝ}

def unitMargin (s d q : ℕ) (V B δ : ℝ) :=
  U s d q V B δ / unitFactor s d - d * log B

lemma unitFactor_pos (s : ℕ) (hd : 0 < d) : 0 < unitFactor s d := by unfold unitFactor; positivity

lemma unit_CP (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hw : 1 ≤ N s d * P s d V) :
    8 * d * unitFactor s d ≤ C s d q * P s d V := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hw) (N_pos s hd).le
  have hl : 0 < log q := log_pos (by exact_mod_cast hq)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hf := unitFactor_pos s hd
  have hb : 8 * (d:ℝ) * unitFactor s d ≤
      65536 * 16^(s-1) * (d:ℝ)^4 * ((d:ℝ)^s) := by
    rw [unitFactor,mul_pow,show (d:ℝ)^s = (d:ℝ)^(s-1)*d by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    have hh : (16:ℝ)*2^(s-1) ≤ 65536*16^(s-1)*(d:ℝ)^4 :=
      (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity) (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd'))
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (d:ℝ)^(s-1)*d)]
  have h1 : 8 * (d:ℝ) * unitFactor s d ≤ A s d * (d:ℝ)^s * P s d V := by
    have he := one_le_mul_of_one_le_of_one_le hs' hw
    refine (le_mul_of_one_le_right (by positivity) he).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb (zero_le_one.trans he),
      mul_le_mul_of_nonneg_right (A_lower hs hd) (show 0 ≤ (d:ℝ)^s * P s d V by positivity)]
  unfold C
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  have hlq : log q ≤ q := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg q (α := ℝ)),
    mul_le_mul_of_nonneg_left hlq (show 0 ≤ 8*d*unitFactor s d by positivity)]

lemma unit_margin (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hB : 1 ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hw : 1 ≤ N s d * P s d V) :
    T s d q V B / unitFactor s d ≤ unitMargin s d q V B δ ∧
      d * log q ≤ U s d q V B δ / unitFactor s d := by
  have hf := unitFactor_pos s hd
  have h := unit_CP hs hd hq hw
  have hc := (show 0 < 8 * d * unitFactor s d by positivity).trans_le h
  have h₂ := mul_le_mul_of_nonneg_right h (log_nonneg hB)
  have h₃ := mul_le_mul_of_nonneg_right h (log_natCast_nonneg q)
  have h₄ := delta_free hs hd hq hB hδ hδ' hw
  unfold T unitMargin
  constructor
  · rw [div_le_iff₀ hf,sub_mul,div_mul_cancel₀ _ hf.ne']
    linarith only [hc,h₂,h₄,mul_nonneg hc.le (log_natCast_nonneg q)]
  · rw [le_div_iff₀ hf]
    linarith only [hc,h₃,h₄,mul_nonneg hc.le (log_nonneg hB),mul_nonneg hc.le (log_natCast_nonneg q)]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- UnitInput

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}

structure UnitInput (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K)
    (t : Fin (s-1) → ℤ) (B δ : ℝ) (p r : ℕ) : Prop where
  size : 4 ≤ s
  unit : ∀ i, v (u i) = 1
  nonzero : ∀ i, u i ≠ 0
  indep : Independent u
  primitive : Primitive t
  large : 1 ≤ B
  coeff : ∀ i, |(t i:ℝ)| ≤ B
  pos : 0 < δ
  small : δ ≤ 1/2
  config : Depth v p r
  norm : ∃ f : ℕ, 0 < f ∧ normQ v = p^f
  margin : 2 * Module.finrank ℚ K < p^r*(p-1)
  depth_le : p^r ≤ 4 * Module.finrank ℚ K
  sharp : ‖form v p r u t‖ < exp (-(unitMargin s (Module.finrank ℚ K) (normQ v)
    (∏ i, logHeight₁ (u i)) B δ))

lemma UnitFailure.normalize (h : UnitFailure v s u b z B δ) :
    ∃ t p r, UnitInput v s u t B δ p r := by
  have hs := h.size
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨g,t,hg,hgB,ht,htB,he⟩ := primitive_factor h.bounded h.active
  obtain ⟨p,hp,hvp,f,hf,hqf⟩ := residue_prime v
  obtain ⟨r,hr2,hr'⟩ := choose_depth (show 0 < 2 * Module.finrank ℚ K by omega) hp
  have hr : Module.finrank ℚ K < p^r * (p-1) := by omega
  have hpq : p ≤ normQ v := by rw [hqf]; exact Nat.le_self_pow hf.ne' _
  have D : Depth v p r := ⟨hp,hvp,hpq,hr⟩
  refine ⟨t,p,r,hs,h.unit,h.nonzero,h.indep,ht,h.large,htB,h.pos,h.small,D,
    ⟨f,hf,hqf⟩,hr2,by omega,?_⟩
  let x := ∏ i, u i ^ t i
  have hx := monomial_not_root h.indep ht.ne
  have hunit : v x = 1 := by simp [x,map_prod,map_zpow₀,h.unit]
  have hq := normQ_gt v
  have hh := (unit_margin (by omega : 2 ≤ s) hd hq h.large h.pos h.small
    (prod_control (s := s) h.nonzero h.indep).1).2
  have hfail := h.fail
  rw [prod_factor u he,zpow_natCast] at hfail
  have hnear : v (1-z*x^g) < 1 := by
    by_contra! hbad
    exact hfail.not_ge ((neg_nonpos.mpr (log_nonneg hbad)).trans
      ((mul_nonneg (Nat.cast_nonneg _) (logQ_pos v).le).trans hh))
  have hle := hfail.trans_le ((reduce_to_power v hx h.root hg hgB hnear hp hvp hpq hr).resolve_left
    (not_le.mpr (hh.trans_lt hfail)))
  have hm : 0 < (normQ v-1) * p^r := Nat.mul_pos (Nat.sub_pos_of_lt hq) (pow_pos hp.pos _)
  rw [form_norm v D h.nonzero hunit,liftExp,← log_lt_iff_lt_exp
    (((FinitePlace.pos_iff (w := v)).mpr (sub_ne_zero.mpr (hx _ hm).symm)))]
  unfold unitMargin
  linarith only [hle]

theorem Counter.unit_input (h : Counter v s) :
    ∃ n ≤ s, ∃ w t B δ p r, UnitInput v n w t B δ p r := by
  obtain ⟨n,hn,u,b,z,B,δ,h⟩ := h.to_units
  obtain ⟨t,p,r,h'⟩ := h.normalize
  exact ⟨n,hn,u,t,B,δ,p,r,h'⟩

lemma UnitInput.capacity (h : UnitInput v s u t B δ p r) {L : Fin (s-1) → ℕ} {J : ℕ}
    (hc : (J-1) * (normQ v - 1) < ∏ i, (L i + 1)) : Capacity v u L J :=
  unit_capacity v h.unit _ hc

lemma UnitInput.budget (h : UnitInput v s u t B δ p r) :
    T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B /
      unitFactor s (Module.finrank ℚ K) ≤
    unitMargin s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ :=
  (unit_margin (by have := h.size; omega : 2 ≤ s) Module.finrank_pos (normQ_gt v)
    h.large h.pos h.small (prod_control (s := s) h.nonzero h.indep).1).1
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- KummerFrame

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}

namespace Kummer
open Classical
def volume (s : ℕ) (v : FinitePlace K) (u : Fin (s-1) → K) :=
  M s (Module.finrank ℚ K) (normQ v) *
    P s (Module.finrank ℚ K) (∏ i, logHeight₁ (u i))

structure Frame (s : ℕ) (v : FinitePlace K) (u : Fin (s-1) → K) (p r : ℕ)
    (J : ℕ) (L : Fin (s-1) → ℕ) (F : ℝ) where
  a : Fin J → Fin (s-1) → ℕ
  o : Fin (s-1) → ℕ
  inj : Function.Injective a
  box : ∀ i k, a i k ≤ L k
  origin : ∀ k, o k ≤ L k
  close : ∀ i, v (1-∏ k, u k ^ diff a o i k) < 1
  field : IntermediateField K (Kv v)
  finite : FiniteDimensional K field
  deg : Module.finrank K field < radix p
  unity : ∀ z : Kv v, z^(radix p) = 1 → z ∈ field
  R : Tower (Fin J) (Kv v) (radix p)
  formula : ∀ l i, R.X l i =
    expKv (frequency (diff a o i) (rescale (normQ v-1)
      (fun k ↦ localLog v p r (localUnit v (u k)))) / (radix p:Kv v)^l)
  base : ∀ i, R.X 0 i = algebraMap K (Kv v) ((∏ k, u k ^ diff a o i k) ^ (p^r))
  last : ℕ
  length : ((last:ℝ)+1)*log (radix p) ≤ log (volume s v u) + log F + 2*log (radix p)
  single : ∀ j, R.keep field (last+1) j = {j}

variable {L : Fin (s-1) → ℕ} {F : ℝ} {J : ℕ}

lemma volume_ge (h : UnitInput v s u t B δ p r) : 1 ≤ volume s v u := by
  have hs := h.size
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  refine (prod_control (s := s) h.nonzero h.indep).1.trans
    (mul_le_mul_of_nonneg_right ?_ (by
      unfold P; exact div_nonneg (prod_nonneg (fun _ _ ↦ zero_le_logHeight₁ _)) (by positivity)))
  exact (le_mul_of_one_le_right (N_pos _ hd).le
    (show (1:ℝ) ≤ normQ v by exact_mod_cast (normQ_gt v).le)).trans
    (Nq_le_M (by omega) hd (normQ_gt v))

theorem setup (h : UnitInput v s u t B δ p r) (hJ : 0 < J)
    (hc : Capacity v u L J) (hF : 1 ≤ F) (hL : ∀ i, (L i:ℝ) ≤ F) :
    Nonempty (Frame s v u p r J L F) := by
  obtain ⟨a,o,ha,haL,ho,hv⟩ := capacity_slice v h.nonzero hJ hc
  obtain ⟨R,hR,h0,he⟩ := local_tower (a := a) (o := o) h.config h.norm h.margin h.nonzero hv
  obtain ⟨A,hA,hd,hμ⟩ := prepare K (Kv v) (radix_choice p)
  have hp := prime p
  obtain ⟨e,hb,he'⟩ := logarithmic_steps (volume_ge h) hp
  obtain ⟨l,hl,hl'⟩ := logarithmic_steps hF hp
  have hlo : l ≠ 0 := by intro hx; rw [hx,pow_zero] at hl; exact hl.not_ge hF
  have hl'': ∀ i k, a i k < (radix p)^l := fun i k ↦ by
    exact_mod_cast ((Nat.cast_le.mpr (haL i k)).trans (hL k)).trans_lt hl
  refine ⟨⟨a,o,ha,haL,ho,hv,A,hA,hd,hμ,R,hR,h0,l+e-1,?_,?_⟩⟩
  · rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.sub_add_cancel (by omega : 1 ≤ l+e),
      Nat.cast_add]
    linarith only [he',hl']
  intro j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l+e)]
  exact R.isolate A hd (by have := h.size; omega : 2 ≤ s) (normQ_gt v) hp
    (coprime_pow h.config.prime r) h.nonzero h.indep hb.le ha hl'' j (he j)

namespace Frame
variable (Q : Frame s v u p r J L F)

theorem witness (j : Fin J) (f : Fin J → ℤ[X]) (hf : f j ≠ 0)
    {N m : ℕ} (hd : (f j).natDegree < N*m) :
    ∃ n < radix p * N, ¬ radix p ∣ n ∧ ∃ k < m,
      ∑ i ∈ Q.R.keep Q.field Q.last j, algebraMap K (Kv v) (special f n k i:K) *
        Q.R.X (Q.last+1) i ^ n ≠ 0 := by
  by_contra! hnone
  exact Q.R.terminal Q.field (prime p) Q.unity j (Q.single j) f hf hd hnone

lemma start (j : Fin J) : Q.R.keep Q.field 0 j = univ := by
  refine eq_univ_of_forall (fun i ↦ ?_)
  rw [Q.R.mem,Tower.ratio,Q.base,Q.base]
  exact Q.field.div_mem (Q.field.algebraMap_mem _) (Q.field.algebraMap_mem _)
end Frame
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
