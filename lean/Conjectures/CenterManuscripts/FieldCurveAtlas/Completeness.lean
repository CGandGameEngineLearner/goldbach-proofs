import Mathlib
import Conjectures.CenterManuscripts.FieldCurveAtlas.Engine
import Conjectures.CenterManuscripts.FieldCurveAtlas.Soundness
import Conjectures.CenterManuscripts.FieldCurveAtlas.AlgebraCore

namespace FieldCurveAtlasComplete

open scoped Classical
open FieldCurveAtlasAux FieldCurveAtlasSound FieldCurveAtlasAlg

/-! ## Section 1: Variable-support bounds and SPoly lifting -/

def varsBound (N : ℕ) (P : MvPolynomial ℕ ℚ) : Prop :=
  ∀ μ ∈ P.support, ∀ k, N < k → μ k = 0

lemma varsBound_mono {N M : ℕ} (hNM : N ≤ M) {P : MvPolynomial ℕ ℚ}
    (hP : varsBound N P) : varsBound M P :=
  fun μ hμ k hk => hP μ hμ k (lt_of_le_of_lt hNM hk)

lemma varsBound_zero (N : ℕ) : varsBound N 0 := by
  intro μ hμ; simp at hμ

lemma varsBound_C (N : ℕ) (c : ℚ) : varsBound N (MvPolynomial.C c) := by
  intro μ hμ k _
  have h0 : μ = 0 := by
    by_contra hne
    have hc : (MvPolynomial.C c : MvPolynomial ℕ ℚ).coeff μ = 0 := by
      simp [MvPolynomial.coeff_C, Ne.symm hne]
    exact (MvPolynomial.mem_support_iff.mp hμ) hc
  rw [h0]; rfl

lemma varsBound_one (N : ℕ) : varsBound N 1 := by
  simpa using varsBound_C N 1

lemma varsBound_X {N k0 : ℕ} (hk0 : k0 ≤ N) : varsBound N (MvPolynomial.X k0) := by
  intro μ hμ k hk
  have h1 : μ = Finsupp.single k0 1 := by
    by_contra hne
    have hc : (MvPolynomial.X k0 : MvPolynomial ℕ ℚ).coeff μ = 0 := by
      simp [MvPolynomial.coeff_X', Ne.symm hne]
    exact (MvPolynomial.mem_support_iff.mp hμ) hc
  rw [h1, Finsupp.single_eq_of_ne (by omega)]

lemma varsBound_add {N : ℕ} {P Q : MvPolynomial ℕ ℚ}
    (hP : varsBound N P) (hQ : varsBound N Q) : varsBound N (P + Q) := by
  intro μ hμ k hk
  have hsub := Finset.mem_union.mp (MvPolynomial.support_add hμ)
  rcases hsub with h1 | h2
  · exact hP μ h1 k hk
  · exact hQ μ h2 k hk

lemma varsBound_neg {N : ℕ} {P : MvPolynomial ℕ ℚ} (hP : varsBound N P) :
    varsBound N (-P) := by
  intro μ hμ k hk
  apply hP μ _ k hk
  rw [MvPolynomial.mem_support_iff] at hμ ⊢
  rw [MvPolynomial.coeff_neg] at hμ
  exact neg_ne_zero.mp hμ

lemma varsBound_sub {N : ℕ} {P Q : MvPolynomial ℕ ℚ}
    (hP : varsBound N P) (hQ : varsBound N Q) : varsBound N (P - Q) := by
  rw [sub_eq_add_neg]; exact varsBound_add hP (varsBound_neg hQ)

lemma varsBound_mul {N : ℕ} {P Q : MvPolynomial ℕ ℚ}
    (hP : varsBound N P) (hQ : varsBound N Q) : varsBound N (P * Q) := by
  intro μ hμ k hk
  have hmem := MvPolynomial.support_mul P Q hμ
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨μ1, hμ1, μ2, hμ2, rfl⟩
  simp [hP μ1 hμ1 k hk, hQ μ2 hμ2 k hk]

lemma varsBound_pow {N : ℕ} {P : MvPolynomial ℕ ℚ} (hP : varsBound N P) (d : ℕ) :
    varsBound N (P ^ d) := by
  induction d with
  | zero => simpa using varsBound_one N
  | succ d ih => rw [pow_succ]; exact varsBound_mul ih hP

lemma varsBound_list_sum {N : ℕ} {L : List (MvPolynomial ℕ ℚ)}
    (hL : ∀ P ∈ L, varsBound N P) : varsBound N L.sum := by
  induction L with
  | nil => simpa using varsBound_zero N
  | cons hd tl ih =>
    rw [List.sum_cons]
    exact varsBound_add (hL hd (List.mem_cons_self ..)) (ih fun P hP => hL P (List.mem_cons_of_mem _ hP))

lemma varsBound_list_prod {N : ℕ} {L : List (MvPolynomial ℕ ℚ)}
    (hL : ∀ P ∈ L, varsBound N P) : varsBound N L.prod := by
  induction L with
  | nil => simpa using varsBound_one N
  | cons hd tl ih =>
    rw [List.prod_cons]
    exact varsBound_mul (hL hd (List.mem_cons_self ..)) (ih fun P hP => hL P (List.mem_cons_of_mem _ hP))

lemma varsBound_monomial {N : ℕ} (m : Monom) (c : ℚ)
    (hm : ∀ k, N < k → m.getD k 0 = 0) :
    varsBound N (MvPolynomial.monomial (monToFinsupp m) c) := by
  intro μ hμ k hk
  have heq : μ = monToFinsupp m := by
    by_contra hne
    have h0 : (MvPolynomial.monomial (monToFinsupp m) c).coeff μ = 0 := by
      simp [MvPolynomial.coeff_monomial, Ne.symm hne]
    exact (MvPolynomial.mem_support_iff.mp hμ) h0
  rw [heq, monToFinsupp_apply]
  exact hm k hk

lemma varsBound_spOfAF (N : ℕ) (v : AFType) : varsBound N (toMvPoly (spOfAF v)) := by
  rw [toMvPoly_spOfAF, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  have : ∀ k, varsBound N (MvPolynomial.C ((polF v).coeff k) * MvPolynomial.X 0 ^ k) :=
    fun k => varsBound_mul (varsBound_C N _) (varsBound_pow (varsBound_X (Nat.zero_le N)) k)
  intro μ hμ k hk
  by_contra hne
  have hzero : (∑ i ∈ Finset.range ((polF v).natDegree + 1),
      MvPolynomial.C ((polF v).coeff i) * (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ^ i).coeff μ = 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hc
    exact hne (this i μ (MvPolynomial.mem_support_iff.mpr hc) k hk)
  exact (MvPolynomial.mem_support_iff.mp hμ) hzero

lemma varsBound_spOfPF (p : PFType) : varsBound 2 (toMvPoly (spOfPF p)) := by
  unfold spOfPF
  rw [toMvPoly_flatten]
  apply varsBound_list_sum
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨_, hmem, rfl⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨t, _, rfl⟩
  rw [toMvPoly_mul]
  refine varsBound_mul (varsBound_spOfAF 2 t.1) ?_
  unfold toMvPoly
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  apply varsBound_monomial
  intro k hk
  have : [0, t.2.1, t.2.2].length ≤ k := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

lemma varsBound_spOfUnivX (R : List AFType) : varsBound 2 (toMvPoly (spOfUnivX R)) := by
  unfold spOfUnivX
  rw [toMvPoly_flatten]
  apply varsBound_list_sum
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨_, hmem, rfl⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨k, _, rfl⟩
  rw [toMvPoly_mul]
  refine varsBound_mul (varsBound_spOfAF 2 _) ?_
  unfold toMvPoly
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  apply varsBound_monomial
  intro j hj
  have : [0, k, 0].length ≤ j := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

lemma varsBound_spOfUnivY (R : List AFType) : varsBound 2 (toMvPoly (spOfUnivY R)) := by
  unfold spOfUnivY
  rw [toMvPoly_flatten]
  apply varsBound_list_sum
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨_, hmem, rfl⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨k, _, rfl⟩
  rw [toMvPoly_mul]
  refine varsBound_mul (varsBound_spOfAF 2 _) ?_
  unfold toMvPoly
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  apply varsBound_monomial
  intro j hj
  have : [0, 0, k].length ≤ j := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

lemma varsBound_spProdGS (gs : List PFType) (idxs : List ℕ) :
    varsBound 2 (toMvPoly (spProdGS gs idxs)) := by
  unfold spProdGS
  have gen : ∀ (l : List ℕ) (acc : SPoly), varsBound 2 (toMvPoly acc) →
      varsBound 2 (toMvPoly (l.foldl (fun a i => spMul a (spOfPF (gs.getD i []))) acc)) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
      intro acc hacc
      exact ih _ (by rw [toMvPoly_mul]; exact varsBound_mul hacc (varsBound_spOfPF _))
  exact gen idxs spOne (by rw [toMvPoly_one]; exact varsBound_one 2)

lemma varsBound_spSubstNF (f : NFType) (gs : List PFType) (q : PFType) :
    varsBound 2 (toMvPoly (spSubstNF f gs q)) := by
  unfold spSubstNF
  rw [toMvPoly_flatten]
  apply varsBound_list_sum
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨_, hmem, rfl⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨t, _, rfl⟩
  rw [toMvPoly_mul, toMvPoly_mul, toMvPoly_pow]
  exact varsBound_mul (varsBound_spOfAF 2 _)
    (varsBound_mul (varsBound_spProdGS _ _) (varsBound_pow (varsBound_spOfPF _) _))

lemma varsBound_spOfNF (n : ℕ) (f : NFType) (hf : okNF n f = true) :
    varsBound n (toMvPoly (spOfNF f)) := by
  unfold okNF at hf
  rw [List.all_eq_true] at hf
  unfold spOfNF
  rw [toMvPoly_flatten]
  apply varsBound_list_sum
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨_, hmem, rfl⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨t, ht, rfl⟩
  rw [toMvPoly_mul]
  refine varsBound_mul (varsBound_spOfAF n _) ?_
  have ht_ok : ∀ i ∈ t.2, i < n := fun i hi =>
    decide_eq_true_eq.mp ((List.all_eq_true.mp (hf t ht)) i hi)
  unfold spProdVarsShift
  have gen : ∀ (l : List ℕ) (acc : SPoly), (∀ i ∈ l, i < n) → varsBound n (toMvPoly acc) →
      varsBound n (toMvPoly (l.foldl (fun a i => spMul a (spVar (i + 1))) acc)) := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons hd tl ih =>
      intro acc hl hacc
      refine ih _ (fun i hi => hl i (List.mem_cons_of_mem _ hi)) ?_
      rw [toMvPoly_mul, toMvPoly_var]
      exact varsBound_mul hacc (varsBound_X (by have := hl hd (List.mem_cons_self ..); omega))
  exact gen t.2 spOne ht_ok (by rw [toMvPoly_one]; exact varsBound_one n)

lemma varsBound_spComposePF (n : ℕ) (p : PFType) (h0 h1 : NFType)
    (h0ok : okNF n h0 = true) (h1ok : okNF n h1 = true) :
    varsBound n (toMvPoly (spComposePF p h0 h1)) := by
  unfold spComposePF
  rw [toMvPoly_flatten]
  apply varsBound_list_sum
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨_, hmem, rfl⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨t, _, rfl⟩
  rw [toMvPoly_mul, toMvPoly_mul, toMvPoly_pow, toMvPoly_pow]
  exact varsBound_mul (varsBound_spOfAF n _)
    (varsBound_mul (varsBound_pow (varsBound_spOfNF n h0 h0ok) _)
      (varsBound_pow (varsBound_spOfNF n h1 h1ok) _))

lemma varsBound_spWeilZ (n e i : ℕ) (hi : i < n) :
    varsBound (n * e) (toMvPoly (spWeilZ e i)) := by
  unfold spWeilZ
  rw [toMvPoly_flatten]
  apply varsBound_list_sum
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨_, hmem, rfl⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨t, ht, rfl⟩
  rw [List.mem_range] at ht
  rw [toMvPoly_mul, toMvPoly_var, toMvPoly_pow, toMvPoly_var]
  have hle : 1 + i * e + t ≤ n * e := by
    have h1 : (i + 1) * e ≤ n * e := Nat.mul_le_mul_right e hi
    linarith
  exact varsBound_mul (varsBound_X hle) (varsBound_pow (varsBound_X (Nat.zero_le _)) t)

lemma varsBound_spSubstWeil (n e : ℕ) (F : SPoly)
    (hF : ∀ t ∈ F, ∀ k, n < k → t.2.getD k 0 = 0) :
    varsBound (n * e) (toMvPoly (spSubstWeil e F)) := by
  unfold spSubstWeil
  rw [toMvPoly_flatten]
  apply varsBound_list_sum
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨_, hmem, rfl⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨t, ht, rfl⟩
  rw [toMvPoly_scale]
  refine varsBound_mul (varsBound_C _ _) ?_
  unfold spSubstWeilMon
  have gen : ∀ (m : ℕ),
      varsBound (n * e) (toMvPoly ((List.range m).foldl (fun acc k =>
        spMul acc (spPow (if k = 0 then spVar 0 else spWeilZ e (k - 1)) (t.2.getD k 0))) spOne)) := by
    intro m
    induction m with
    | zero => rw [List.range_zero, List.foldl_nil, toMvPoly_one]; exact varsBound_one _
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        toMvPoly_mul, toMvPoly_pow]
      refine varsBound_mul ih ?_
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, toMvPoly_var]
        exact varsBound_pow (varsBound_X (Nat.zero_le _)) _
      · simp only [hm0, ↓reduceIte]
        by_cases hmn : m ≤ n
        · exact varsBound_pow (varsBound_spWeilZ n e (m - 1) (by omega)) _
        · have hzero : t.2.getD m 0 = 0 := hF t ht m (by omega)
          rw [hzero, pow_zero]
          exact varsBound_one _
  exact gen t.2.length

lemma termBound_spOfAF (N : ℕ) (v : AFType) :
    ∀ t ∈ spOfAF v, ∀ k, N < k → t.2.getD k 0 = 0 := by
  unfold spOfAF
  intro t ht k hk
  rw [List.mem_map] at ht
  rcases ht with ⟨i, _, rfl⟩
  have hlen : [i].length ≤ k := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

lemma termBound_spMul {N : ℕ} {A B : SPoly}
    (hA : ∀ t ∈ A, ∀ k, N < k → t.2.getD k 0 = 0)
    (hB : ∀ t ∈ B, ∀ k, N < k → t.2.getD k 0 = 0) :
    ∀ t ∈ spMul A B, ∀ k, N < k → t.2.getD k 0 = 0 := by
  unfold spMul
  intro t ht k hk
  rw [List.mem_flatten] at ht
  rcases ht with ⟨l, hl, htl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨a, ha, rfl⟩
  rw [List.mem_map] at htl
  rcases htl with ⟨b, hb, rfl⟩
  unfold monAdd
  by_cases hlt : k < max a.2.length b.2.length
  · simp only [List.getD_eq_getElem?_getD] at hA hB ⊢
    simp [hlt, hA a ha k hk, hB b hb k hk]
  · have hlen : ((List.range (max a.2.length b.2.length)).map
        (fun k => a.2.getD k 0 + b.2.getD k 0)).length ≤ k := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]; rfl

lemma termBound_spPow {N : ℕ} {A : SPoly}
    (hA : ∀ t ∈ A, ∀ k, N < k → t.2.getD k 0 = 0) (d : ℕ) :
    ∀ t ∈ spPow A d, ∀ k, N < k → t.2.getD k 0 = 0 := by
  induction d with
  | zero =>
    intro t ht k _
    simp [spPow, spOne] at ht
    rcases ht with rfl
    simp [List.getD_eq_getElem?_getD]
  | succ d ih =>
    exact termBound_spMul hA ih

lemma termBound_spOfNF (n : ℕ) (f : NFType) (hf : okNF n f = true) :
    ∀ t ∈ spOfNF f, ∀ k, n < k → t.2.getD k 0 = 0 := by
  unfold okNF at hf
  rw [List.all_eq_true] at hf
  unfold spOfNF
  intro t ht k hk
  rw [List.mem_flatten] at ht
  rcases ht with ⟨l, hl, htl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨u, hu, rfl⟩
  have hu_ok : ∀ i ∈ u.2, i < n := fun i hi =>
    decide_eq_true_eq.mp ((List.all_eq_true.mp (hf u hu)) i hi)
  have hprod : ∀ t ∈ spProdVarsShift u.2, ∀ k, n < k → t.2.getD k 0 = 0 := by
    unfold spProdVarsShift
    have gen : ∀ (ls : List ℕ) (acc : SPoly), (∀ i ∈ ls, i < n) →
        (∀ t ∈ acc, ∀ k, n < k → t.2.getD k 0 = 0) →
        ∀ t ∈ ls.foldl (fun a i => spMul a (spVar (i + 1))) acc, ∀ k, n < k → t.2.getD k 0 = 0 := by
      intro ls
      induction ls with
      | nil => intro acc _ h; exact h
      | cons hd tl ih =>
        intro acc hls hacc
        refine ih _ (fun i hi => hls i (List.mem_cons_of_mem _ hi)) (termBound_spMul hacc ?_)
        intro t ht k hk
        unfold spVar at ht
        simp only [List.mem_singleton] at ht
        rcases ht with rfl
        have hhd : hd < n := hls hd (List.mem_cons_self ..)
        have hlen : (monVar (hd + 1)).length ≤ k := by simp [monVar]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    refine gen u.2 spOne hu_ok ?_
    intro t ht k _
    simp [spOne] at ht; rcases ht with rfl; simp [List.getD_eq_getElem?_getD]
  exact termBound_spMul (termBound_spOfAF n u.1) hprod t htl k hk

lemma termBound_spComposePF (n : ℕ) (p : PFType) (h0 h1 : NFType)
    (h0ok : okNF n h0 = true) (h1ok : okNF n h1 = true) :
    ∀ t ∈ spComposePF p h0 h1, ∀ k, n < k → t.2.getD k 0 = 0 := by
  unfold spComposePF
  intro t ht k hk
  rw [List.mem_flatten] at ht
  rcases ht with ⟨l, hl, htl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨u, _, rfl⟩
  exact termBound_spMul (termBound_spOfAF n u.1)
    (termBound_spMul (termBound_spPow (termBound_spOfNF n h0 h0ok) u.2.1)
      (termBound_spPow (termBound_spOfNF n h1 h1ok) u.2.2)) t htl k hk

def monOfFinsupp (μ : ℕ →₀ ℕ) : Monom :=
  (List.range (μ.support.sup id + 1)).map (fun k => μ k)

lemma monToFinsupp_monOfFinsupp (μ : ℕ →₀ ℕ) :
    monToFinsupp (monOfFinsupp μ) = μ := by
  ext k
  rw [monToFinsupp_apply]
  unfold monOfFinsupp
  by_cases hk : k < μ.support.sup id + 1
  · simp [List.getD_eq_getElem?_getD, hk]
  · have hlen : ((List.range (μ.support.sup id + 1)).map (fun k => μ k)).length ≤ k := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    by_contra hne
    have hmem : k ∈ μ.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
    have hle : k ≤ μ.support.sup id := Finset.le_sup (f := id) hmem
    omega

lemma monOfFinsupp_getD_zero (μ : ℕ →₀ ℕ) :
    (monOfFinsupp μ).getD 0 0 = μ 0 := by
  unfold monOfFinsupp
  have hpos : 0 < μ.support.sup id + 1 := Nat.succ_pos _
  simp [List.getD_eq_getElem?_getD, hpos]

noncomputable def spOfMvPoly (P : MvPolynomial ℕ ℚ) : SPoly :=
  P.support.toList.map (fun μ => (ofRat (P.coeff μ), monOfFinsupp μ))

lemma toMvPoly_spOfMvPoly (P : MvPolynomial ℕ ℚ) :
    toMvPoly (spOfMvPoly P) = P := by
  unfold spOfMvPoly toMvPoly
  rw [List.map_map]
  have hfn : ((fun t : Frac × Monom => MvPolynomial.monomial (monToFinsupp t.2) (fracVal t.1)) ∘
      fun μ => (ofRat (P.coeff μ), monOfFinsupp μ)) =
      fun μ => MvPolynomial.monomial μ (P.coeff μ) := by
    funext μ
    simp [monToFinsupp_monOfFinsupp, fracVal_ofRat]
  rw [hfn]
  have hsum : (P.support.toList.map (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum =
      ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    change ((P.support.toList : Multiset (ℕ →₀ ℕ)).map
      (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum = _
    rw [Finset.coe_toList]
    rfl
  rw [hsum]
  exact P.as_sum.symm

lemma spNoVar0_spOfMvPoly (P : MvPolynomial ℕ ℚ)
    (h0 : ∀ μ ∈ P.support, μ 0 = 0) :
    spNoVar0 (spOfMvPoly P) = true := by
  unfold spNoVar0 spOfMvPoly
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_map] at ht
  rcases ht with ⟨μ, hμ, rfl⟩
  rw [Finset.mem_toList] at hμ
  rw [decide_eq_true_eq, monOfFinsupp_getD_zero]
  exact h0 μ hμ

lemma mem_ideal_span_list {R α : Type} [CommRing R] (g : α → R) (l : List α)
    (x : R) (hx : x ∈ Ideal.span (g '' (↑l.toFinset : Set α))) :
    ∃ cs : List R, cs.length = l.length ∧
      x = ((List.range l.length).map (fun k => cs.getD k 0 * (l.map g).getD k 0)).sum := by
  let I : Ideal R :=
    { carrier := { y | ∃ cs : List R, cs.length = l.length ∧
        y = ((List.range l.length).map (fun k => cs.getD k 0 * (l.map g).getD k 0)).sum }
      zero_mem' := ⟨List.replicate l.length 0, List.length_replicate, by
        symm
        apply List.sum_eq_zero
        intro u hu
        rw [List.mem_map] at hu
        rcases hu with ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        simp [List.getD_eq_getElem?_getD, hk]⟩, add_mem' := by
        rintro a b ⟨ca, hca, rfl⟩ ⟨cb, hcb, rfl⟩
        refine ⟨(List.range l.length).map (fun k => ca.getD k 0 + cb.getD k 0), by simp, ?_⟩
        have hadd : ∀ m : ℕ,
            ((List.range m).map (fun k => ca.getD k 0 * (l.map g).getD k 0)).sum +
            ((List.range m).map (fun k => cb.getD k 0 * (l.map g).getD k 0)).sum =
            ((List.range m).map (fun k => (ca.getD k 0 + cb.getD k 0) * (l.map g).getD k 0)).sum := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
              List.sum_append, List.sum_cons, List.sum_nil, add_zero]
            rw [← ih]; ring
        rw [hadd]
        congr 1
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        simp [List.getD_eq_getElem?_getD, hk]
      smul_mem' := by
        rintro r a ⟨ca, hca, rfl⟩
        refine ⟨ca.map (r * ·), by simp [hca], ?_⟩
        have hmul : ∀ m : ℕ,
            r * ((List.range m).map (fun k => ca.getD k 0 * (l.map g).getD k 0)).sum =
            ((List.range m).map (fun k => (r * ca.getD k 0) * (l.map g).getD k 0)).sum := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
              List.sum_append, List.sum_cons, List.sum_nil, add_zero, mul_add, ih, mul_assoc]
        rw [smul_eq_mul, hmul]
        congr 1
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        have hkc : k < ca.length := by omega
        simp [List.getD_eq_getElem?_getD, hkc] }
  have hle : Ideal.span (g '' (↑l.toFinset : Set α)) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [Finset.mem_coe, List.mem_toFinset] at ha
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    refine ⟨(List.range l.length).map (fun k => if k = idx then (1 : R) else 0), by simp, ?_⟩
    rw [list_sum_range, Finset.sum_eq_single idx]
    · simp [List.getD_eq_getElem?_getD, hidx]
    · intro k hk hne
      have hkl : k < l.length := Finset.mem_range.mp hk
      simp [List.getD_eq_getElem?_getD, hkl, hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hidx)
  exact hle hx

/-! ## Section 2: checkDeg, checkFinX/Y, and ChartCert construction -/

lemma exists_checkDeg {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) :
    checkDeg (convA l) (minpoly ℚ a).natDegree = true := by
  set e := (minpoly ℚ a).natDegree
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hpos : 1 ≤ e := minpoly.natDegree_pos hint
  have hmon : (polF (convA l)).Monic := by
    rw [polF_convA, ← hv.1]; exact minpoly.monic hint
  have hdeg : (polF (convA l)).natDegree = e := by
    rw [polF_convA, ← hv.1]
  have hcoeff_e : fracVal ((convA l).getD e fracZero) = 1 := by
    have hce : (polF (convA l)).coeff e = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [polF_coeff] at hce
    split_ifs at hce with he
    · exact hce
    · exact absurd hce zero_ne_one
  unfold checkDeg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hpos, ?_⟩, fun k hk => ?_⟩
  · rw [fracIsZero_iff, fracVal_add, fracVal_neg, fracVal_one, hcoeff_e, add_neg_cancel]
  · split_ifs with hgt
    · rw [fracIsZero_iff]
      have h0 : (polF (convA l)).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [polF_coeff, if_pos hk] at h0
      exact h0
    · rfl

lemma evalKN_spOfUnivX {K : Type} [Field K] [Algebra ℚ K] (a : K) (R : List AFType) :
    evalKN a 2 (toMvPoly (spOfUnivX R)) =
      ((List.range R.length).map (fun k =>
        MvPolynomial.C (Polynomial.aeval a (polF (R.getD k []))) *
          MvPolynomial.X (0 : Fin 2) ^ k)).sum := by
  unfold spOfUnivX
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, evalKN_spOfAF]
  congr 1
  have hmon : monToFinsupp [0, k, 0] = Finsupp.single 1 k := by
    ext j
    rw [monToFinsupp_apply, Finsupp.single_apply]
    match j with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | j + 3 => simp
  unfold toMvPoly evalKN
  simp only [List.map_singleton, List.sum_singleton, hmon, fracVal_one,
    MvPolynomial.eval₂Hom_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  simp

lemma evalKN_spOfUnivY {K : Type} [Field K] [Algebra ℚ K] (a : K) (R : List AFType) :
    evalKN a 2 (toMvPoly (spOfUnivY R)) =
      ((List.range R.length).map (fun k =>
        MvPolynomial.C (Polynomial.aeval a (polF (R.getD k []))) *
          MvPolynomial.X (1 : Fin 2) ^ k)).sum := by
  unfold spOfUnivY
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, evalKN_spOfAF]
  congr 1
  have hmon : monToFinsupp [0, 0, k] = Finsupp.single 2 k := by
    ext j
    rw [monToFinsupp_apply, Finsupp.single_apply]
    match j with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | j + 3 => simp
  unfold toMvPoly evalKN
  simp only [List.map_singleton, List.sum_singleton, hmon, fracVal_one,
    MvPolynomial.eval₂Hom_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  simp

lemma exists_finCertX {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (pF qF : PFType)
    (hP : Irreducible (evalKN a 2 (toMvPoly (spOfPF pF))))
    (hndvd : ¬ (evalKN a 2 (toMvPoly (spOfPF pF)) ∣ evalKN a 2 (toMvPoly (spOfPF qF)))) :
    ∃ fc : FinCert, checkFinX (convA l) pF qF fc = true := by
  obtain ⟨A, B, R, hR_ne, hAB⟩ := elim_mvpoly_K_X _ _ hP hndvd
  obtain ⟨aPF, _, haPF⟩ := exists_pf_of_mvpoly a l hv A
  obtain ⟨bPF, _, hbPF⟩ := exists_pf_of_mvpoly a l hv B
  choose mkA hmkA _ using exists_af_of_K a l hv
  let RL : List AFType := (List.range (R.natDegree + 1)).map (fun k => mkA (R.coeff k))
  have hRL_eq : evalKN a 2 (toMvPoly (spOfUnivX RL)) = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R := by
    rw [evalKN_spOfUnivX, List.length_map, List.length_range, list_sum_range,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < R.natDegree + 1 := Finset.mem_range.mp hk
    simp [RL, List.getD_eq_getElem?_getD, hk', hmkA, MvPolynomial.algebraMap_eq]
  have hdiff0 : evalKN a 2 (toMvPoly (spOfUnivX RL) -
      (toMvPoly (spOfPF aPF) * toMvPoly (spOfPF pF) + toMvPoly (spOfPF bPF) * toMvPoly (spOfPF qF))) = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, hRL_eq, haPF, hbPF, hAB, sub_self]
  have hdiff_vars : varsBound 2 (toMvPoly (spOfUnivX RL) -
      (toMvPoly (spOfPF aPF) * toMvPoly (spOfPF pF) + toMvPoly (spOfPF bPF) * toMvPoly (spOfPF qF))) :=
    varsBound_sub (varsBound_spOfUnivX RL)
      (varsBound_add (varsBound_mul (varsBound_spOfPF aPF) (varsBound_spOfPF pF))
        (varsBound_mul (varsBound_spOfPF bPF) (varsBound_spOfPF qF)))
  obtain ⟨Csp, hCsp⟩ := exists_dvd_minpoly_mvpoly a l hv 2 _ hdiff_vars hdiff0
  have hR_i0 : ∃ i0 < R.natDegree + 1, R.coeff i0 ≠ 0 :=
    ⟨R.natDegree, Nat.lt_succ_self _, Polynomial.leadingCoeff_ne_zero.mpr hR_ne⟩
  obtain ⟨i0, hi0_lt, hi0_ne⟩ := hR_i0
  let uA : AFType := mkA (R.coeff i0)⁻¹
  have hu0 : evalKN a 2 (1 - toMvPoly (spOfAF uA) * toMvPoly (spOfAF (RL.getD i0 []))) = 0 := by
    rw [map_sub, map_one, map_mul, evalKN_spOfAF, evalKN_spOfAF]
    have hget : RL.getD i0 [] = mkA (R.coeff i0) := by
      simp [RL, List.getD_eq_getElem?_getD, hi0_lt]
    rw [hget, hmkA, hmkA, ← map_mul, inv_mul_cancel₀ hi0_ne, map_one, sub_self]
  have hu_vars : varsBound 2 (1 - toMvPoly (spOfAF uA) * toMvPoly (spOfAF (RL.getD i0 []))) :=
    varsBound_sub (varsBound_one 2) (varsBound_mul (varsBound_spOfAF 2 _) (varsBound_spOfAF 2 _))
  obtain ⟨Vsp, hVsp⟩ := exists_dvd_minpoly_mvpoly a l hv 2 _ hu_vars hu0
  refine ⟨(((RL, i0), (spOfAF uA, Vsp)), ((spOfPF aPF, spOfPF bPF), Csp)), ?_⟩
  unfold checkFinX
  simp only [Bool.and_eq_true, spEq_iff, toMvPoly_add, toMvPoly_mul, toMvPoly_one]
  constructor
  · linear_combination hCsp
  · linear_combination hVsp

lemma exists_finCertY {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (pF qF : PFType)
    (hP : Irreducible (evalKN a 2 (toMvPoly (spOfPF pF))))
    (hndvd : ¬ (evalKN a 2 (toMvPoly (spOfPF pF)) ∣ evalKN a 2 (toMvPoly (spOfPF qF)))) :
    ∃ fc : FinCert, checkFinY (convA l) pF qF fc = true := by
  obtain ⟨A, B, R, hR_ne, hAB⟩ := elim_mvpoly_K_Y _ _ hP hndvd
  obtain ⟨aPF, _, haPF⟩ := exists_pf_of_mvpoly a l hv A
  obtain ⟨bPF, _, hbPF⟩ := exists_pf_of_mvpoly a l hv B
  choose mkA hmkA _ using exists_af_of_K a l hv
  let RL : List AFType := (List.range (R.natDegree + 1)).map (fun k => mkA (R.coeff k))
  have hRL_eq : evalKN a 2 (toMvPoly (spOfUnivY RL)) = Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) R := by
    rw [evalKN_spOfUnivY, List.length_map, List.length_range, list_sum_range,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < R.natDegree + 1 := Finset.mem_range.mp hk
    simp [RL, List.getD_eq_getElem?_getD, hk', hmkA, MvPolynomial.algebraMap_eq]
  have hdiff0 : evalKN a 2 (toMvPoly (spOfUnivY RL) -
      (toMvPoly (spOfPF aPF) * toMvPoly (spOfPF pF) + toMvPoly (spOfPF bPF) * toMvPoly (spOfPF qF))) = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, hRL_eq, haPF, hbPF, hAB, sub_self]
  have hdiff_vars : varsBound 2 (toMvPoly (spOfUnivY RL) -
      (toMvPoly (spOfPF aPF) * toMvPoly (spOfPF pF) + toMvPoly (spOfPF bPF) * toMvPoly (spOfPF qF))) :=
    varsBound_sub (varsBound_spOfUnivY RL)
      (varsBound_add (varsBound_mul (varsBound_spOfPF aPF) (varsBound_spOfPF pF))
        (varsBound_mul (varsBound_spOfPF bPF) (varsBound_spOfPF qF)))
  obtain ⟨Csp, hCsp⟩ := exists_dvd_minpoly_mvpoly a l hv 2 _ hdiff_vars hdiff0
  have hR_i0 : ∃ i0 < R.natDegree + 1, R.coeff i0 ≠ 0 :=
    ⟨R.natDegree, Nat.lt_succ_self _, Polynomial.leadingCoeff_ne_zero.mpr hR_ne⟩
  obtain ⟨i0, hi0_lt, hi0_ne⟩ := hR_i0
  let uA : AFType := mkA (R.coeff i0)⁻¹
  have hu0 : evalKN a 2 (1 - toMvPoly (spOfAF uA) * toMvPoly (spOfAF (RL.getD i0 []))) = 0 := by
    rw [map_sub, map_one, map_mul, evalKN_spOfAF, evalKN_spOfAF]
    have hget : RL.getD i0 [] = mkA (R.coeff i0) := by
      simp [RL, List.getD_eq_getElem?_getD, hi0_lt]
    rw [hget, hmkA, hmkA, ← map_mul, inv_mul_cancel₀ hi0_ne, map_one, sub_self]
  have hu_vars : varsBound 2 (1 - toMvPoly (spOfAF uA) * toMvPoly (spOfAF (RL.getD i0 []))) :=
    varsBound_sub (varsBound_one 2) (varsBound_mul (varsBound_spOfAF 2 _) (varsBound_spOfAF 2 _))
  obtain ⟨Vsp, hVsp⟩ := exists_dvd_minpoly_mvpoly a l hv 2 _ hu_vars hu0
  refine ⟨(((RL, i0), (spOfAF uA, Vsp)), ((spOfPF aPF, spOfPF bPF), Csp)), ?_⟩
  unfold checkFinY
  simp only [Bool.and_eq_true, spEq_iff, toMvPoly_add, toMvPoly_mul, toMvPoly_one]
  constructor
  · linear_combination hCsp
  · linear_combination hVsp

lemma evalKN_spComposePF {K : Type} [Field K] [Algebra ℚ K] (a : K) (n : ℕ)
    (p : PFType) (h0 h1 : NFType) :
    evalKN a n (toMvPoly (spComposePF p h0 h1)) =
      MvPolynomial.aeval ![evalKN a n (toMvPoly (spOfNF h0)), evalKN a n (toMvPoly (spOfNF h1))]
        (evalKN a 2 (toMvPoly (spOfPF p))) := by
  unfold spComposePF
  rw [evalKN_spOfPF, toMvPoly_flatten, map_list_sum, map_list_sum, List.map_map, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_mul, toMvPoly_pow, map_mul, map_pow, evalKN_spOfAF,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, MvPolynomial.algebraMap_eq]
  ring

lemma evalKN_spSubstNF_mod_P {K : Type} [Field K] [Algebra ℚ K] (a : K) (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) K))
    (qF : PFType) (gsF : List PFType) (h0 h1 : MvPolynomial (Fin n) K)
    (hgs_rel : ∀ i (hi : i < n),
      MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spOfPF (gsF.getD i [])))) -
        MvPolynomial.X ⟨i, hi⟩ * MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spOfPF qF))) ∈ P)
    (f : NFType) (hf : okNF n f = true) :
    MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spSubstNF f gsF qF))) -
      (MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spOfPF qF)))) ^ maxTermLen f *
        evalKN a n (toMvPoly (spOfNF f)) ∈ P := by
  let q_h : MvPolynomial (Fin n) K := MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spOfPF qF)))
  let π := Ideal.Quotient.mk P
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_mul, map_pow]
  have hgs_q : ∀ i (hi : i < n),
      π (MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spOfPF (gsF.getD i []))))) =
        π (MvPolynomial.X ⟨i, hi⟩) * π q_h := by
    intro i hi
    have h0' := Ideal.Quotient.eq_zero_iff_mem.mpr (hgs_rel i hi)
    rw [map_sub, map_mul, sub_eq_zero] at h0'
    exact h0'
  have hprod_q : ∀ (idxs : List ℕ), (∀ i ∈ idxs, i < n) →
      π (MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spProdGS gsF idxs)))) =
        (idxs.map (fun i => if h : i < n then π (MvPolynomial.X ⟨i, h⟩) else 0)).prod *
          (π q_h) ^ idxs.length := by
    intro idxs hok
    unfold spProdGS
    have gen : ∀ (l : List ℕ) (acc : SPoly), (∀ i ∈ l, i < n) →
        π (MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly
            (l.foldl (fun a i => spMul a (spOfPF (gsF.getD i []))) acc)))) =
          π (MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly acc))) *
            (l.map (fun i => if h : i < n then π (MvPolynomial.X ⟨i, h⟩) else 0)).prod *
            (π q_h) ^ l.length := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons hd tl ih =>
        intro acc hl
        have hhd : hd < n := hl hd (List.mem_cons_self ..)
        rw [List.foldl_cons, ih _ (fun i hi => hl i (List.mem_cons_of_mem _ hi)),
          toMvPoly_mul, map_mul, map_mul, map_mul, hgs_q hd hhd]
        simp only [List.map_cons, List.prod_cons, List.length_cons, hhd, ↓reduceDIte, pow_succ]
        ring
    simpa [toMvPoly_one] using gen idxs spOne hok
  unfold spSubstNF
  rw [toMvPoly_flatten, evalKN_spOfNF a n f hf, map_list_sum, map_list_sum, map_list_sum,
    map_list_sum, List.map_map, List.map_map, List.map_map, List.map_map]
  have hmul_sum : ∀ (c : MvPolynomial (Fin n) K ⧸ P) (L : List (MvPolynomial (Fin n) K ⧸ P)),
      c * L.sum = (L.map (c * ·)).sum := by
    intro c L; induction L with | nil => simp | cons hd tl ih => simp [mul_add, ih]
  rw [hmul_sum]
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t ht
  unfold okNF at hf
  have htok : ∀ i ∈ t.2, i < n := fun i hi =>
    decide_eq_true_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hf) t ht)) i hi)
  have hle : t.2.length ≤ maxTermLen f := le_maxTermLen_of_mem ht
  simp only [Function.comp_def, toMvPoly_mul, toMvPoly_pow, map_mul, map_pow, evalKN_spOfAF,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_list_prod, List.map_map]
  rw [hprod_q t.2 htok]
  have hpow : (π q_h) ^ t.2.length * (π q_h) ^ (maxTermLen f - t.2.length) = (π q_h) ^ maxTermLen f := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hprod_eq : (t.2.map (fun i => if h : i < n then π (MvPolynomial.X ⟨i, h⟩) else 0)).prod =
      (t.2.map (fun i => π (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0))).prod := by
    congr 1
    apply List.map_congr_left
    intro i hi
    have hlt := htok i hi
    simp [hlt]
  rw [hprod_eq]
  calc
    π (MvPolynomial.C (Polynomial.aeval a (polF t.1))) *
        ((t.2.map (fun i => π (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0))).prod *
          (π q_h) ^ t.2.length * (π q_h) ^ (maxTermLen f - t.2.length))
      = π (MvPolynomial.C (Polynomial.aeval a (polF t.1))) *
          ((t.2.map (fun i => π (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0))).prod *
            ((π q_h) ^ t.2.length * (π q_h) ^ (maxTermLen f - t.2.length))) := by ring
    _ = π (MvPolynomial.C (Polynomial.aeval a (polF t.1))) *
          ((t.2.map (fun i => π (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0))).prod *
            (π q_h) ^ maxTermLen f) := by rw [hpow]
    _ = (π q_h) ^ maxTermLen f * (π (MvPolynomial.C (Polynomial.aeval a (polF t.1))) *
          (t.2.map (fun i => π (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0))).prod) := by ring

set_option maxHeartbeats 800000 in
lemma exists_chartCert_of_nonmaximal_minPrime {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hv : validA a l) (n : ℕ) (s : List NType) (hok : okA n s)
    (hdim : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span ((MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘ polyA a n) ''
        (↑s.toFinset : Set NType))) ≤ 1)
    (P : Ideal (MvPolynomial (Fin n) K))
    (hP_min : P ∈ (Ideal.span (polyA a n '' (↑s.toFinset : Set NType))).minimalPrimes)
    (hP_notmax : ¬ P.IsMaximal) :
    ∃ cc : ChartCert, checkChart (convInp (l, n, s)) cc = true ∧
      evalKN a n (toMvPoly (chartU cc.2.2.2.1 cc.1.1.2.1 cc.2.1.1.1 cc.2.1.1.2)) ∉ P := by
  let S : Set (MvPolynomial (Fin n) K) := polyA a n '' (↑s.toFinset : Set NType)
  let J_K : Ideal (MvPolynomial (Fin n) K) := Ideal.span S
  have hP_prime : P.IsPrime := hP_min.1.1
  have hJK_le_P : J_K ≤ P := hP_min.1.2
  have hdim' : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) '' S)) ≤ 1 := by
    have hcomp : (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘ polyA a n) ''
        (↑s.toFinset : Set NType) = MvPolynomial.map (algebraMap K (AlgebraicClosure K)) '' S := by
      ext x; simp [S]
    rwa [hcomp] at hdim
  have hno2 : ∀ P1 P2 : Ideal (MvPolynomial (Fin n) K),
      P1.IsPrime → P2.IsPrime → P < P1 → P1 < P2 → False :=
    fun P1 P2 h1 h2 h01 h12 => no_prime_chain_two n S hdim' P P1 P2 hP_prime h1 h2 hJK_le_P h01 h12
  obtain ⟨p, q, gs, h0, h1, hp_irr, hp_ndvd_q, hp_mem, hq_not_mem, hgs_rel, hp_dvd_ker⟩ :=
    exists_plane_model_of_nonmaximal_prime n P hP_prime hP_notmax hno2
  obtain ⟨pF, hpF_red, hpF_eq⟩ := exists_pf_of_mvpoly a l hv p
  obtain ⟨qF, hqF_red, hqF_eq⟩ := exists_pf_of_mvpoly a l hv q
  choose gsF_fn hgsF_red hgsF_eq using fun k : Fin n => exists_pf_of_mvpoly a l hv (gs k)
  let gsF : List PFType := (List.range n).map (fun i => if h : i < n then gsF_fn ⟨i, h⟩ else [])
  have hgsF_len : gsF.length = n := by simp [gsF]
  have hgsF_get : ∀ i (hi : i < n), gsF.getD i [] = gsF_fn ⟨i, hi⟩ := by
    intro i hi; simp [gsF, List.getD_eq_getElem?_getD, hi]
  let cF : CFType := (pF, qF, gsF)
  have hallRed : allRedCF cF = true := by
    unfold allRedCF cF
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hpF_red, hqF_red⟩, fun g hg => ?_⟩
    simp only [gsF, List.mem_map, List.mem_range] at hg
    rcases hg with ⟨i, hi, rfl⟩
    simp only [hi, ↓reduceDIte]
    exact hgsF_red ⟨i, hi⟩
  obtain ⟨h0F, hh0F_ok, hh0F_eq⟩ := exists_nf_of_mvpoly a l hv n h0
  obtain ⟨h1F, hh1F_ok, hh1F_eq⟩ := exists_nf_of_mvpoly a l hv n h1
  -- Separator v_poly ∈ (∏_{Q ∈ minP, Q ≠ P} Q) \ P
  have hmin_fin : J_K.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) J_K
  let minFS : Finset (Ideal (MvPolynomial (Fin n) K)) := hmin_fin.toFinset
  have hex_w : ∀ Q ∈ minFS.erase P, ∃ w : MvPolynomial (Fin n) K, w ∈ Q ∧ w ∉ P := by
    intro Q hQ
    have hne : Q ≠ P := (Finset.mem_erase.mp hQ).1
    have hQmin : Q ∈ J_K.minimalPrimes := hmin_fin.mem_toFinset.mp (Finset.mem_erase.mp hQ).2
    by_contra hno
    push_neg at hno
    have hle : Q ≤ P := fun x hx => hno x hx
    exact hne (le_antisymm hle (hP_min.2 hQmin.1 hle))
  choose w_fn hw_in hw_not using hex_w
  let v_poly : MvPolynomial (Fin n) K :=
    ∏ Q ∈ (minFS.erase P).attach, w_fn Q.1 Q.2
  have hv_not_P : v_poly ∉ P := by
    intro hvP
    have hprod_not : ∀ (T : Finset {Q // Q ∈ minFS.erase P}),
        (∏ Q ∈ T, w_fn Q.1 Q.2) ∉ P := by
      intro T
      refine Finset.induction_on T ?_ ?_
      · simp; exact hP_prime.one_notMem
      · intro Q T' hQT' ih hmem
        rw [Finset.prod_insert hQT'] at hmem
        rcases hP_prime.mem_or_mem hmem with h1 | h2
        · exact hw_not Q.1 Q.2 h1
        · exact ih h2
    exact hprod_not _ hvP
  have hv_in_other : ∀ Q ∈ J_K.minimalPrimes, Q ≠ P → v_poly ∈ Q := by
    intro Q hQmin hQP
    have hQmem : Q ∈ minFS.erase P := Finset.mem_erase.mpr ⟨hQP, hmin_fin.mem_toFinset.mpr hQmin⟩
    have hdvd : w_fn Q hQmem ∣ v_poly :=
      Finset.dvd_prod_of_mem (fun x : {x // x ∈ minFS.erase P} => w_fn x.1 x.2)
        (Finset.mem_attach _ ⟨Q, hQmem⟩)
    rcases hdvd with ⟨r, hr⟩
    rw [hr]
    exact Ideal.mul_mem_right r Q (hw_in Q hQmem)
  obtain ⟨vF, hvF_ok, hvF_eq⟩ := exists_nf_of_mvpoly a l hv n v_poly
  -- finX and finY
  obtain ⟨finX, hfinX⟩ := exists_finCertX a l hv pF qF (by rw [hpF_eq]; exact hp_irr)
    (by rw [hpF_eq, hqF_eq]; exact hp_ndvd_q)
  obtain ⟨finY, hfinY⟩ := exists_finCertY a l hv pF qF (by rw [hpF_eq]; exact hp_irr)
    (by rw [hpF_eq, hqF_eq]; exact hp_ndvd_q)
  have hgs_rel' : ∀ i (hi : i < n),
      MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spOfPF (gsF.getD i [])))) -
        MvPolynomial.X ⟨i, hi⟩ * MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spOfPF qF))) ∈ P := by
    intro i hi
    rw [hgsF_get i hi, hgsF_eq ⟨i, hi⟩, hqF_eq]
    exact hgs_rel ⟨i, hi⟩
  -- Helper to lift any F_sp (varsBound 2) with aeval ![h0, h1] (evalKN a 2 F_sp) ∈ P
  have lift_ker : ∀ (F_sp : SPoly), varsBound 2 (toMvPoly F_sp) →
      MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly F_sp)) ∈ P →
      ∃ H Hl : SPoly, spEq F_sp (spAdd (spMul H (spOfPF pF)) (spMul Hl (spOfAF (convA l)))) = true := by
    intro F_sp hFvars hFmem
    obtain ⟨W, hW⟩ := hp_dvd_ker _ hFmem
    obtain ⟨wPF, _, hwPF⟩ := exists_pf_of_mvpoly a l hv W
    have hdiff0 : evalKN a 2 (toMvPoly F_sp - toMvPoly (spOfPF wPF) * toMvPoly (spOfPF pF)) = 0 := by
      rw [map_sub, map_mul, hwPF, hpF_eq, hW, mul_comm, sub_self]
    have hdiff_vars : varsBound 2 (toMvPoly F_sp - toMvPoly (spOfPF wPF) * toMvPoly (spOfPF pF)) :=
      varsBound_sub hFvars (varsBound_mul (varsBound_spOfPF wPF) (varsBound_spOfPF pF))
    obtain ⟨Hl, hHl⟩ := exists_dvd_minpoly_mvpoly a l hv 2 _ hdiff_vars hdiff0
    refine ⟨spOfPF wPF, Hl, ?_⟩
    rw [spEq_iff, toMvPoly_add, toMvPoly_mul, toMvPoly_mul]
    linear_combination -hHl
  -- h0Cert and h1Cert
  have hh0_cert : ∃ H Hl : SPoly,
      spEq (spAdd (spSubstNF h0F gsF qF) (spNeg (spMul (spVar 1) (spPow (spOfPF qF) (maxTermLen h0F)))))
        (spAdd (spMul H (spOfPF pF)) (spMul Hl (spOfAF (convA l)))) = true := by
    apply lift_ker
    · rw [toMvPoly_add, toMvPoly_neg, toMvPoly_mul, toMvPoly_var, toMvPoly_pow]
      exact varsBound_add (varsBound_spSubstNF _ _ _)
        (varsBound_neg (varsBound_mul (varsBound_X (by omega)) (varsBound_pow (varsBound_spOfPF _) _)))
    · rw [toMvPoly_add, toMvPoly_neg, toMvPoly_mul, toMvPoly_var, toMvPoly_pow,
        map_add, map_neg, map_mul, map_pow, map_add, map_neg, map_mul, map_pow]
      have hX1 : evalKN a 2 (MvPolynomial.X 1) = MvPolynomial.X (0 : Fin 2) := by
        simpa [toMvPoly_var] using evalKN_spVar_succ a 2 0 (by omega)
      rw [hX1, MvPolynomial.aeval_X, Matrix.cons_val_zero, ← sub_eq_add_neg, mul_comm h0]
      have hsub := evalKN_spSubstNF_mod_P a n P qF gsF h0 h1 hgs_rel' h0F hh0F_ok
      rw [hh0F_eq] at hsub
      exact hsub
  obtain ⟨H0, H0l, hh0_eq⟩ := hh0_cert
  have hh1_cert : ∃ H Hl : SPoly,
      spEq (spAdd (spSubstNF h1F gsF qF) (spNeg (spMul (spVar 2) (spPow (spOfPF qF) (maxTermLen h1F)))))
        (spAdd (spMul H (spOfPF pF)) (spMul Hl (spOfAF (convA l)))) = true := by
    apply lift_ker
    · rw [toMvPoly_add, toMvPoly_neg, toMvPoly_mul, toMvPoly_var, toMvPoly_pow]
      exact varsBound_add (varsBound_spSubstNF _ _ _)
        (varsBound_neg (varsBound_mul (varsBound_X (by omega)) (varsBound_pow (varsBound_spOfPF _) _)))
    · rw [toMvPoly_add, toMvPoly_neg, toMvPoly_mul, toMvPoly_var, toMvPoly_pow,
        map_add, map_neg, map_mul, map_pow, map_add, map_neg, map_mul, map_pow]
      have hX2 : evalKN a 2 (MvPolynomial.X 2) = MvPolynomial.X (1 : Fin 2) := by
        simpa [toMvPoly_var] using evalKN_spVar_succ a 2 1 (by omega)
      rw [hX2, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        ← sub_eq_add_neg, mul_comm h1]
      have hsub := evalKN_spSubstNF_mod_P a n P qF gsF h0 h1 hgs_rel' h1F hh1F_ok
      rw [hh1F_eq] at hsub
      exact hsub
  obtain ⟨H1, H1l, hh1_eq⟩ := hh1_cert
  -- fCerts
  have hex_fc : ∀ idx : ℕ, ∃ fc : SPoly × SPoly,
      idx < s.length → checkFCert (convA l) cF ((convS s).getD idx []) fc = true := by
    intro idx
    by_cases hidx : idx < s.length
    · have hget : (convS s).getD idx [] = convN s[idx] := by
        simp [convS, List.getD_eq_getElem?_getD, hidx]
      have hok_f : okNF n (convN s[idx]) = true := by
        unfold okNF convN
        simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, decide_eq_true_eq]
        intro t ht i hi
        exact hok s[idx] (List.getElem_mem hidx) t ht i hi
      have hsub_P := evalKN_spSubstNF_mod_P a n P qF gsF h0 h1 hgs_rel' (convN s[idx]) hok_f
      have hf_in_P : evalKN a n (toMvPoly (spOfNF (convN s[idx]))) ∈ P := by
        rw [evalKN_spOfNF_convN a n s[idx] (hok s[idx] (List.getElem_mem hidx))]
        exact hJK_le_P (Ideal.subset_span ⟨s[idx], Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hidx)), rfl⟩)
      have hmemP : MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spSubstNF (convN s[idx]) gsF qF))) ∈ P := by
        have hmulP := Ideal.mul_mem_left P
          ((MvPolynomial.aeval ![h0, h1] (evalKN a 2 (toMvPoly (spOfPF qF)))) ^ maxTermLen (convN s[idx]))
          hf_in_P
        simpa using Ideal.add_mem P hsub_P hmulP
      obtain ⟨H, Hl, hHeq⟩ := lift_ker _ (varsBound_spSubstNF _ _ _) hmemP
      refine ⟨(H, Hl), fun _ => ?_⟩
      unfold checkFCert
      rw [hget]
      exact hHeq
    · exact ⟨([], []), fun h => absurd h hidx⟩
  choose fc_fn hfc_fn using hex_fc
  let fCerts : List (SPoly × SPoly) := (List.range s.length).map fc_fn
  -- bCerts
  let uSP : SPoly := chartU vF qF h0F h1F
  have huSP_eval : evalKN a n (toMvPoly uSP) = v_poly * MvPolynomial.aeval ![h0, h1] q := by
    unfold uSP chartU
    rw [toMvPoly_mul, map_mul, hvF_eq, evalKN_spComposePF, hh0F_eq, hh1F_eq, hqF_eq]
  have huSP_vars : varsBound n (toMvPoly uSP) := by
    unfold uSP chartU
    rw [toMvPoly_mul]
    exact varsBound_mul (varsBound_spOfNF n vF hvF_ok) (varsBound_spComposePF n qF h0F h1F hh0F_ok hh1F_ok)
  have hu_not_P : evalKN a n (toMvPoly uSP) ∉ P := by
    rw [huSP_eval]
    intro hmem
    rcases hP_prime.mem_or_mem hmem with hvP | hqP
    · exact hv_not_P hvP
    · exact hq_not_mem hqP
  let bSPs : List SPoly := chartB n cF h0F h1F
  have hex_bc : ∀ idx : ℕ, ∃ bc : ℕ × (List SPoly × SPoly),
      idx < bSPs.length → checkBCert (convA l) ((convS s).map spOfNF) uSP (bSPs.getD idx []) bc = true := by
    intro idx
    by_cases hidx : idx < bSPs.length
    · have hb_in_P : evalKN a n (toMvPoly (bSPs.getD idx [])) ∈ P ∧ varsBound n (toMvPoly (bSPs.getD idx [])) := by
        unfold bSPs chartB at hidx ⊢
        rcases idx with _ | i
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          refine ⟨?_, varsBound_spComposePF n pF h0F h1F hh0F_ok hh1F_ok⟩
          rw [evalKN_spComposePF, hh0F_eq, hh1F_eq, hpF_eq]
          exact hp_mem
        · have hi : i < n := by simp at hidx; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_range hi, Option.map_some, Option.getD_some]
          refine ⟨?_, ?_⟩
          · dsimp only [cF]
            rw [← List.getD_eq_getElem?_getD, toMvPoly_add, toMvPoly_neg, toMvPoly_mul,
              map_add, map_neg, map_mul, evalKN_spComposePF, evalKN_spComposePF,
              evalKN_spVar_succ a n i hi, hh0F_eq, hh1F_eq, hgsF_get i hi, hgsF_eq ⟨i, hi⟩,
              hqF_eq, ← sub_eq_add_neg]
            exact hgs_rel ⟨i, hi⟩
          · rw [toMvPoly_add, toMvPoly_neg, toMvPoly_mul, toMvPoly_var]
            exact varsBound_add (varsBound_spComposePF n _ h0F h1F hh0F_ok hh1F_ok)
              (varsBound_neg (varsBound_mul (varsBound_X (by omega))
                (varsBound_spComposePF n qF h0F h1F hh0F_ok hh1F_ok)))
      have hub_rad : evalKN a n (toMvPoly (spMul uSP (bSPs.getD idx []))) ∈ J_K.radical := by
        rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
        intro Q hQmin
        rw [toMvPoly_mul, map_mul]
        by_cases hQP : Q = P
        · rw [hQP]; exact Ideal.mul_mem_left P _ hb_in_P.1
        · rw [huSP_eval]
          exact Ideal.mul_mem_right _ Q (Ideal.mul_mem_right _ Q (hv_in_other Q hQmin hQP))
      rcases hub_rad with ⟨N0, hN0⟩
      let N : ℕ := max 1 N0
      have hN1 : 1 ≤ N := le_max_left 1 N0
      have hpow_JK : (evalKN a n (toMvPoly (spMul uSP (bSPs.getD idx [])))) ^ N ∈ J_K := by
        have hle : N0 ≤ N := le_max_right 1 N0
        rw [show N = N0 + (N - N0) by omega, pow_add]
        exact Ideal.mul_mem_right _ J_K hN0
      have hpow_JK' : (evalKN a n (toMvPoly (spMul uSP (bSPs.getD idx [])))) ^ N ∈
          Ideal.span (polyA a n ''
            (@List.toFinset _ (fun a b => Classical.propDecidable (a = b)) s : Set NType)) := by
        have hset : (@List.toFinset _ (fun a b => Classical.propDecidable (a = b)) s : Set NType) =
            (↑s.toFinset : Set NType) := by ext x; simp
        rw [hset]; exact hpow_JK
      obtain ⟨csK, hcsK_len, hcsK_eq⟩ := mem_ideal_span_list (polyA a n) s _ hpow_JK'
      choose csF hcsF_ok hcsF_eq using fun k : ℕ => exists_nf_of_mvpoly a l hv n (csK.getD k 0)
      let csSP : List SPoly := (List.range s.length).map (fun k => spOfNF (csF k))
      have hdot_eval : evalKN a n (toMvPoly (spDot csSP ((convS s).map spOfNF))) =
          ((List.range s.length).map (fun k => csK.getD k 0 * (s.map (polyA a n)).getD k 0)).sum := by
        rw [toMvPoly_dot, map_list_sum, List.map_map]
        have hlen_c : csSP.length = s.length := by simp [csSP]
        rw [hlen_c]
        congr 1
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        simp only [Function.comp_def, map_mul, csSP, convS, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hk, List.getElem?_eq_getElem hk,
          Option.map_some, Option.getD_some, hcsF_eq]
        congr 1
        exact evalKN_spOfNF_convN a n s[k] (hok s[k] (List.getElem_mem hk))
      have hdiff0 : evalKN a n (toMvPoly (spPow (spMul uSP (bSPs.getD idx [])) N) -
          toMvPoly (spDot csSP ((convS s).map spOfNF))) = 0 := by
        rw [map_sub, toMvPoly_pow, map_pow, hdot_eval, ← hcsK_eq, sub_self]
      have hdiff_vars : varsBound n (toMvPoly (spPow (spMul uSP (bSPs.getD idx [])) N) -
          toMvPoly (spDot csSP ((convS s).map spOfNF))) := by
        apply varsBound_sub
        · rw [toMvPoly_pow, toMvPoly_mul]
          exact varsBound_pow (varsBound_mul huSP_vars hb_in_P.2) N
        · rw [toMvPoly_dot]
          apply varsBound_list_sum
          intro P' hP'
          rw [List.mem_map] at hP'
          rcases hP' with ⟨k, hk, rfl⟩
          rw [List.mem_range] at hk
          have hkl : k < s.length := by simpa [csSP] using hk
          refine varsBound_mul ?_ ?_
          · have h1 : csSP.getD k [] = spOfNF (csF k) := by
              simp [csSP, List.getD_eq_getElem?_getD, hkl]
            rw [h1]; exact varsBound_spOfNF n (csF k) (hcsF_ok k)
          · have h2 : ((convS s).map spOfNF).getD k [] = spOfNF (convN s[k]) := by
              simp [convS, List.getD_eq_getElem?_getD, hkl]
            rw [h2]
            apply varsBound_spOfNF
            unfold okNF convN
            simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
              forall_apply_eq_imp_iff₂, decide_eq_true_eq]
            intro t ht i hi; exact hok s[k] (List.getElem_mem hkl) t ht i hi
      obtain ⟨Qsp, hQsp⟩ := exists_dvd_minpoly_mvpoly a l hv n _ hdiff_vars hdiff0
      refine ⟨(N, (csSP, Qsp)), fun _ => ?_⟩
      unfold checkBCert
      simp only [Bool.and_eq_true, decide_eq_true_eq, spEq_iff, toMvPoly_add, toMvPoly_mul]
      refine ⟨⟨hN1, by simp [csSP, convS]⟩, ?_⟩
      linear_combination -hQsp
    · exact ⟨(0, ([], [])), fun h => absurd h hidx⟩
  choose bc_fn hbc_fn using hex_bc
  let bCerts : List (ℕ × (List SPoly × SPoly)) := (List.range bSPs.length).map bc_fn
  refine ⟨((cF, (finX, finY)), (((h0F, h1F), ((H0, H0l), (H1, H1l))), (fCerts, (vF, bCerts)))), ?_, hu_not_P⟩
  unfold checkChart checkChart1 checkChart2
  dsimp only [convInp]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hallRed, hgsF_len⟩, hh0F_ok⟩, hh1F_ok⟩, hvF_ok⟩, hfinX⟩, hfinY⟩, hh0_eq⟩, hh1_eq⟩,
    ⟨⟨⟨by simp [fCerts, convS], fun idx hidx => ?_⟩, by simp [bCerts, bSPs]⟩, fun idx hidx => ?_⟩⟩
  · have hidx' : idx < s.length := by simpa [convS] using hidx
    have hget : fCerts.getD idx ([], []) = fc_fn idx := by
      simp [fCerts, List.getD_eq_getElem?_getD, hidx']
    rw [hget]
    exact hfc_fn idx hidx'
  · change idx < bSPs.length at hidx
    have hget : bCerts.getD idx (0, ([], [])) = bc_fn idx := by
      simp [bCerts, List.getD_eq_getElem?_getD, hidx]
    rw [hget]
    exact hbc_fn idx hidx

/-! ## Section 3: Every prime above J' is maximal -> finiteness of V_σ -/

lemma finite_zeros_of_all_primes_maximal {K : Type} [Field K] [NumberField K]
    (n : ℕ) (J' : Ideal (MvPolynomial (Fin n) K))
    (hall_max : ∀ Q : Ideal (MvPolynomial (Fin n) K), Q.IsPrime → J' ≤ Q → Q.IsMaximal)
    (σ : K →+* AlgebraicClosure ℚ) :
    { z : Fin n → AlgebraicClosure ℚ | ∀ g ∈ J', MvPolynomial.eval₂ σ z g = 0 }.Finite := by
  let L := AlgebraicClosure K
  have hmin_fin : J'.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) J'
  let minFS := hmin_fin.toFinset
  have hex_univ : ∀ i : Fin n, ∃ R : Polynomial K, R ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) K) R ∈ J'.radical := by
    intro i
    have hex_Q : ∀ Q ∈ minFS, ∃ mQ : Polynomial K, mQ ≠ 0 ∧
        Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) K) mQ ∈ Q := by
      intro Q hQ
      have hQmin := hmin_fin.mem_toFinset.mp hQ
      have hQprime : Q.IsPrime := hQmin.1.1
      have hQmax : Q.IsMaximal := hall_max Q hQprime hQmin.1.2
      letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L) :=
        (MvPolynomial.map (algebraMap K L)).toAlgebra
      haveI : Algebra.IsIntegral (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) L) :=
        ⟨isIntegral_mvPoly_map n⟩
      haveI : Q.IsPrime := hQprime
      have hbot : (⊥ : Ideal (MvPolynomial (Fin n) L)).under (MvPolynomial (Fin n) K) ≤ Q := by
        intro f hf
        have h0 : MvPolynomial.map (algebraMap K L) f = 0 := Ideal.mem_bot.mp hf
        have hf0 : f = 0 := MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective (by rw [h0, map_zero])
        rw [hf0]; exact Q.zero_mem
      obtain ⟨QL, _, hQLp, hQLu⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (R := MvPolynomial (Fin n) K)
          (S := MvPolynomial (Fin n) L) Q ⊥ hbot
      haveI : QL.IsPrime := hQLp
      have hQLmax : QL.IsMaximal :=
        Ideal.isMaximal_of_isIntegral_of_isMaximal_under QL (by rw [hQLu]; exact hQmax)
      obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (k := L) (K := L) hQLmax
      have hint_xi : IsIntegral K (x i) := Algebra.IsIntegral.isIntegral (x i)
      refine ⟨minpoly K (x i), minpoly.ne_zero hint_xi, ?_⟩
      rw [← hQLu]
      show MvPolynomial.map (algebraMap K L) (Polynomial.aeval (MvPolynomial.X i) (minpoly K (x i))) ∈ QL
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      change MvPolynomial.eval x (MvPolynomial.map (algebraMap K L)
        (Polynomial.aeval (MvPolynomial.X i) (minpoly K (x i)))) = 0
      have hev : MvPolynomial.eval x (MvPolynomial.map (algebraMap K L)
          (Polynomial.aeval (MvPolynomial.X i) (minpoly K (x i)))) =
          Polynomial.aeval (x i) (minpoly K (x i)) := by
        rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Polynomial.aeval_def,
          Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : (MvPolynomial.eval₂Hom (algebraMap K L) x).comp (algebraMap K (MvPolynomial (Fin n) K)) =
            algebraMap K L := by
          ext r; simp [MvPolynomial.algebraMap_eq]
        rw [hcomp, MvPolynomial.eval₂Hom_X']
      rw [hev, minpoly.aeval]
    choose mQ hmQ_ne hmQ_in using hex_Q
    refine ⟨∏ Q ∈ minFS.attach, mQ Q.1 Q.2, ?_, ?_⟩
    · rw [Finset.prod_ne_zero_iff]
      intro Q _
      exact hmQ_ne Q.1 Q.2
    · rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro Q hQmin
      have hQmem : Q ∈ minFS := hmin_fin.mem_toFinset.mpr hQmin
      have hdvd : mQ Q hQmem ∣ ∏ Q' ∈ minFS.attach, mQ Q'.1 Q'.2 :=
        Finset.dvd_prod_of_mem (fun x : {x // x ∈ minFS} => mQ x.1 x.2) (Finset.mem_attach _ ⟨Q, hQmem⟩)
      rcases hdvd with ⟨w, hw⟩
      rw [hw, map_mul]
      exact Ideal.mul_mem_right _ Q (hmQ_in Q hQmem)
  choose R hR_ne hR_rad using hex_univ
  have hsub : { z : Fin n → AlgebraicClosure ℚ | ∀ g ∈ J', MvPolynomial.eval₂ σ z g = 0 } ⊆
      Set.pi Set.univ (fun i => ((Polynomial.map σ (R i)).roots.toFinset : Set (AlgebraicClosure ℚ))) := by
    intro z hz i _
    rcases hR_rad i with ⟨N, hN⟩
    have h0 : MvPolynomial.eval₂ σ z ((Polynomial.aeval (MvPolynomial.X i) (R i)) ^ N) = 0 := hz _ hN
    rw [MvPolynomial.eval₂_pow] at h0
    have h0' : MvPolynomial.eval₂ σ z (Polynomial.aeval (MvPolynomial.X i) (R i)) = 0 :=
      eq_zero_of_pow_eq_zero h0
    have hev : MvPolynomial.eval₂ σ z (Polynomial.aeval (MvPolynomial.X i) (R i)) =
        (Polynomial.map σ (R i)).eval (z i) := by
      rw [Polynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom, Polynomial.hom_eval₂,
        Polynomial.eval_map]
      congr 1
      · ext r; simp [MvPolynomial.algebraMap_eq]
      · simp
    rw [hev] at h0'
    have hmap_ne : Polynomial.map σ (R i) ≠ 0 :=
      fun h => hR_ne i (Polynomial.map_injective σ σ.injective (by rw [h, Polynomial.map_zero]))
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap_ne).mpr h0'))
  exact (Set.Finite.pi fun i => Finset.finite_toSet _).subset hsub

/-! ## Section 4: Weil remainder certificates and Vandermonde finiteness -/

noncomputable def splitFin (M : ℕ) : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Fin M) ℚ) :=
  MvPolynomial.aeval fun k =>
    if k = 0 then Polynomial.X
    else if h : k - 1 < M then Polynomial.C (MvPolynomial.X ⟨k - 1, h⟩) else 0

noncomputable def unsplitFin (M : ℕ) : Polynomial (MvPolynomial (Fin M) ℚ) →ₐ[ℚ] MvPolynomial ℕ ℚ where
  toRingHom := Polynomial.eval₂RingHom
    (MvPolynomial.rename (fun j : Fin M => j.1 + 1)).toRingHom
    (MvPolynomial.X 0)
  commutes' r := by
    rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
    change Polynomial.eval₂ _ _ (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r
    rw [Polynomial.eval₂_C]
    simp

lemma unsplitFin_C (M : ℕ) (p : MvPolynomial (Fin M) ℚ) :
    unsplitFin M (Polynomial.C p) = MvPolynomial.rename (fun j : Fin M => j.1 + 1) p := by
  change Polynomial.eval₂ _ _ (Polynomial.C p) = _
  rw [Polynomial.eval₂_C]
  rfl

lemma unsplitFin_X (M : ℕ) : unsplitFin M Polynomial.X = MvPolynomial.X 0 := by
  change Polynomial.eval₂ _ _ Polynomial.X = _
  exact Polynomial.eval₂_X _ _

lemma unsplitFin_splitFin {M : ℕ} (P : MvPolynomial ℕ ℚ) (hP : varsBound M P) :
    unsplitFin M (splitFin M P) = P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_finsuppProd, map_finsuppProd]
  have hC : unsplitFin M (splitFin M (MvPolynomial.C (P.coeff μ))) = MvPolynomial.C (P.coeff μ) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  rw [hC]
  congr 1
  refine Finsupp.prod_congr fun k hk => ?_
  rw [map_pow, map_pow]
  congr 1
  have hk_le : k ≤ M := by
    by_contra hgt
    exact (Finsupp.mem_support_iff.mp hk) (hP μ hμ k (by omega))
  by_cases hk0 : k = 0
  · subst hk0
    have hs0 : splitFin M (MvPolynomial.X 0) = Polynomial.X := by simp [splitFin]
    rw [hs0, unsplitFin_X]
  · have hlt : k - 1 < M := by omega
    have hs : splitFin M (MvPolynomial.X k) = Polynomial.C (MvPolynomial.X ⟨k - 1, hlt⟩) := by
      simp [splitFin, hk0, hlt]
    rw [hs, unsplitFin_C, MvPolynomial.rename_X]
    congr 1
    dsimp only
    omega

lemma unsplitFin_map_C (M : ℕ) (p : Polynomial ℚ) :
    unsplitFin M (p.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin M) ℚ)) =
      Polynomial.aeval (MvPolynomial.X 0) p := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p1 p2 h1 h2; rw [Polynomial.map_add, map_add, map_add, h1, h2]
  · intro d c
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, map_pow, map_mul, map_pow, unsplitFin_C, unsplitFin_X,
      MvPolynomial.rename_C, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]

lemma exists_weilRemCert {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (F : SPoly)
    (hF : ∀ t ∈ F, ∀ k, n < k → t.2.getD k 0 = 0) :
    let e := (minpoly ℚ a).natDegree
    ∃ (Gs_fin : Fin e → MvPolynomial (Fin (n * e)) ℚ) (wc : WeilRemCert),
      checkWeilRem (convA l) e F wc = true ∧
      wc.1.length = e ∧
      ∀ r : Fin e, toMvPoly (wc.1.getD r.1 []) =
        MvPolynomial.rename (fun j : Fin (n * e) => j.1 + 1) (Gs_fin r) := by
  set e := (minpoly ℚ a).natDegree
  have hdeg_chk := exists_checkDeg a l hv
  obtain ⟨he1, hdeg_l, hmon_l⟩ := checkDeg_spec hdeg_chk
  let M_pol : Polynomial (MvPolynomial (Fin (n * e)) ℚ) :=
    (polF (convA l)).map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin (n * e)) ℚ)
  have hM_mon : M_pol.Monic := hmon_l.map _
  have hM_deg : M_pol.natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin (n * e)) ℚ), hdeg_l]
  let A_pol : Polynomial (MvPolynomial (Fin (n * e)) ℚ) :=
    splitFin (n * e) (toMvPoly (spSubstWeil e F))
  let Rem := Polynomial.modByMonic A_pol M_pol
  let Quo := Polynomial.divByMonic A_pol M_pol
  have hdiv_eq : Rem + M_pol * Quo = A_pol := Polynomial.modByMonic_add_div A_pol M_pol
  have hRem_lt : Rem.degree < M_pol.degree := Polynomial.degree_modByMonic_lt A_pol hM_mon
  have hRem_sum : Rem = ∑ r ∈ Finset.range e, Polynomial.C (Rem.coeff r) * Polynomial.X ^ r := by
    have hcoeff_ge : ∀ r, e ≤ r → Rem.coeff r = 0 := by
      intro r hr
      apply Polynomial.coeff_eq_zero_of_degree_lt
      calc Rem.degree < M_pol.degree := hRem_lt
        _ = (M_pol.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hM_mon.ne_zero
        _ = (e : WithBot ℕ) := by rw [hM_deg]
        _ ≤ (r : WithBot ℕ) := Nat.cast_le.mpr hr
    refine Polynomial.ext_iff.mpr fun k => ?_
    symm
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hk : k < e
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk.symm]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hk)
    · rw [hcoeff_ge k (Nat.le_of_not_lt hk)]
      apply Finset.sum_eq_zero
      intro r hr
      have hrk : k ≠ r := by have := Finset.mem_range.mp hr; omega
      simp [hrk]
  let Gs_fin : Fin e → MvPolynomial (Fin (n * e)) ℚ := fun r => Rem.coeff r.1
  let Gs : List SPoly := (List.range e).map (fun r =>
    spOfMvPoly (MvPolynomial.rename (fun j : Fin (n * e) => j.1 + 1) (Rem.coeff r)))
  let Qsp : SPoly := spOfMvPoly (unsplitFin (n * e) Quo)
  have hno0 : ∀ G ∈ Gs, spNoVar0 G = true := by
    intro G hG
    simp only [Gs, List.mem_map, List.mem_range] at hG
    rcases hG with ⟨r, _, rfl⟩
    apply spNoVar0_spOfMvPoly
    intro μ hμ
    rw [MvPolynomial.mem_support_iff] at hμ
    by_contra hne
    have h0 : (MvPolynomial.rename (fun j : Fin (n * e) => j.1 + 1) (Rem.coeff r)).coeff μ = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro ν hν
      have h0' : Finsupp.mapDomain (fun j : Fin (n * e) => j.1 + 1) ν 0 = μ 0 :=
        congrArg (fun f : ℕ →₀ ℕ => f 0) hν
      have hnot0 : Finsupp.mapDomain (fun j : Fin (n * e) => j.1 + 1) ν 0 = 0 := by
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨j, hj⟩
        exact Nat.succ_ne_zero j.1 hj
      exact False.elim (hne (by rw [← h0', hnot0]))
    exact hμ h0
  have hsumT : toMvPoly (spSumT Gs) = unsplitFin (n * e) Rem := by
    rw [hRem_sum, map_sum]
    unfold spSumT
    rw [toMvPoly_flatten, List.length_map, List.length_range, List.map_map, list_sum_range]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < e := Finset.mem_range.mp hr
    simp only [Function.comp_def]
    rw [toMvPoly_mul, toMvPoly_pow, toMvPoly_var, map_mul, map_pow, unsplitFin_C, unsplitFin_X]
    congr 1
    simp [Gs, List.getD_eq_getElem?_getD, hr_lt, toMvPoly_spOfMvPoly]
  have hweq : toMvPoly (spSubstWeil e F) =
      toMvPoly (spSumT Gs) + toMvPoly Qsp * toMvPoly (spOfAF (convA l)) := by
    have h1 := congrArg (unsplitFin (n * e)) hdiv_eq
    rw [map_add, map_mul, unsplitFin_splitFin _ (varsBound_spSubstWeil n e F hF),
      ← hsumT, unsplitFin_map_C, ← toMvPoly_spOfAF, ← toMvPoly_spOfMvPoly (unsplitFin (n * e) Quo)] at h1
    linear_combination -h1
  refine ⟨Gs_fin, (Gs, Qsp), ?_, by simp [Gs], fun r => ?_⟩
  · unfold checkWeilRem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, spEq_iff,
      toMvPoly_add, toMvPoly_mul]
    exact ⟨⟨by simp [Gs], hno0⟩, hweq⟩
  · simp [Gs, List.getD_eq_getElem?_getD, r.2, toMvPoly_spOfMvPoly, Gs_fin]

/-! ## Section 5: Rabinowitsch + Rational Root Bounds -> BoundCert -> Completeness -/

lemma rabinowitsch_pow_mem {L : Type} [Field L] [IsAlgClosed L]
    (M : ℕ) (S : Set (MvPolynomial (Fin M) L)) (H : MvPolynomial (Fin M) L)
    (hvan : ∀ y : Fin M → L, (∀ g ∈ S, MvPolynomial.eval y g = 0) → MvPolynomial.eval y H = 0) :
    ∃ N : ℕ, H ^ N ∈ Ideal.span S := by
  let R := MvPolynomial (Fin M) L
  let R1 := MvPolynomial (Fin (M + 1)) L
  let emb : R →ₐ[L] R1 := MvPolynomial.rename Fin.castSucc
  let K_I : Ideal R1 := Ideal.span (insert (1 - MvPolynomial.X (Fin.last M) * emb H) (emb '' S))
  have htop : K_I = ⊤ := by
    by_contra hne
    obtain ⟨Max, hMax, hle⟩ := Ideal.exists_le_maximal K_I hne
    obtain ⟨v, hv⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (k := L) (K := L) hMax
    let y : Fin M → L := fun i => v (Fin.castSucc i)
    have hy : ∀ g ∈ S, MvPolynomial.eval y g = 0 := by
      intro g hg
      have hmem : emb g ∈ Max := hle (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩))
      rw [hv, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
      change MvPolynomial.eval v (MvPolynomial.rename Fin.castSucc g) = 0 at hmem
      rwa [MvPolynomial.eval_rename] at hmem
    have hH0 : MvPolynomial.eval y H = 0 := hvan y hy
    have h1mem : 1 - MvPolynomial.X (Fin.last M) * emb H ∈ Max :=
      hle (Ideal.subset_span (Set.mem_insert _ _))
    rw [hv, MvPolynomial.mem_vanishingIdeal_singleton_iff] at h1mem
    change MvPolynomial.eval v (1 - MvPolynomial.X (Fin.last M) * MvPolynomial.rename Fin.castSucc H) = 0 at h1mem
    simp only [map_sub, map_one, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename] at h1mem
    have hHev : MvPolynomial.eval (v ∘ Fin.castSucc) H = 0 := hH0
    rw [hHev, mul_zero, sub_zero] at h1mem
    exact one_ne_zero h1mem
  let A_loc := Localization.Away H
  let invH : A_loc := IsLocalization.mk' A_loc 1 ⟨H, Submonoid.mem_powers H⟩
  let φ : R1 →ₐ[L] A_loc := MvPolynomial.aeval fun i : Fin (M + 1) =>
    Fin.lastCases invH (fun j => algebraMap R A_loc (MvPolynomial.X j)) i
  have hφ_emb : ∀ f : R, φ (emb f) = algebraMap R A_loc f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.aeval _ (MvPolynomial.rename Fin.castSucc (MvPolynomial.C c)) =
        algebraMap R A_loc (MvPolynomial.C c)
      rw [MvPolynomial.rename_C, MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply L R A_loc]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      change MvPolynomial.aeval _ (MvPolynomial.rename Fin.castSucc (MvPolynomial.X j)) = _
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.lastCases_castSucc]
  have hφ_kill : φ (1 - MvPolynomial.X (Fin.last M) * emb H) = 0 := by
    rw [map_sub, map_one, map_mul, hφ_emb]
    have hXlast : φ (MvPolynomial.X (Fin.last M)) = invH := by
      change MvPolynomial.aeval _ (MvPolynomial.X (Fin.last M)) = invH
      rw [MvPolynomial.aeval_X, Fin.lastCases_last]
    rw [hXlast]
    have hspec : invH * algebraMap R A_loc H = 1 := by
      have h1 := IsLocalization.mk'_spec A_loc (1 : R) ⟨H, Submonoid.mem_powers H⟩
      rw [map_one] at h1
      exact h1
    rw [hspec, sub_self]
  have hmap_le : K_I.map φ.toRingHom ≤ (Ideal.span S).map (algebraMap R A_loc) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨g, hg, rfl⟩
    · change φ (1 - MvPolynomial.X (Fin.last M) * emb H) ∈ _
      rw [hφ_kill]; exact Ideal.zero_mem _
    · change φ (emb g) ∈ _
      rw [hφ_emb]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
  have h1_in : algebraMap R A_loc 1 ∈ (Ideal.span S).map (algebraMap R A_loc) := by
    have h1K : (1 : R1) ∈ K_I := by rw [htop]; trivial
    have h1M : φ 1 ∈ K_I.map φ.toRingHom := Ideal.mem_map_of_mem φ.toRingHom h1K
    simpa only [map_one] using hmap_le h1M
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers H) A_loc] at h1_in
  rcases h1_in with ⟨m, hm, hN⟩
  rw [Submonoid.mem_powers_iff] at hm
  rcases hm with ⟨N, rfl⟩
  exact ⟨N, by simpa using hN⟩

lemma exists_int_clear_poly (P : Polynomial ℚ) (hP : P ≠ 0) :
    ∃ (d : ℕ) (R : Polynomial ℤ), 0 < d ∧ R ≠ 0 ∧
      Polynomial.map (Int.castRingHom ℚ) R = Polynomial.C (d : ℚ) * P := by
  let d : ℕ := ∏ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).den
  have hd_pos : 0 < d := Finset.prod_pos fun k _ => (P.coeff k).pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  let R : Polynomial ℤ := ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((P.coeff k).num * ((∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, (P.coeff j).den : ℕ) : ℤ)) *
      Polynomial.X ^ k
  have hmap : Polynomial.map (Int.castRingHom ℚ) R = Polynomial.C (d : ℚ) * P := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    rw [show R.coeff k = (Polynomial.lcoeff ℤ k) R from rfl]
    simp only [R, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < P.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hprod : (∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, (P.coeff j).den) * (P.coeff k).den = d :=
          Finset.prod_erase_mul _ (fun j => (P.coeff j).den) (Finset.mem_range.mpr hk)
        have hrat : ((P.coeff k).num : ℚ) = P.coeff k * ((P.coeff k).den : ℚ) := by
          have := Rat.mul_den_eq_num (P.coeff k)
          linarith
        rw [hrat]
        have hprodQ : ((∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, (P.coeff j).den : ℕ) : ℚ) *
            ((P.coeff k).den : ℚ) = (d : ℚ) := by
          exact_mod_cast hprod
        calc P.coeff k * ((P.coeff k).den : ℚ) *
              ((∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, (P.coeff j).den : ℕ) : ℚ)
            = (((∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, (P.coeff j).den : ℕ) : ℚ) *
                ((P.coeff k).den : ℚ)) * P.coeff k := by ring
          _ = (d : ℚ) * P.coeff k := by rw [hprodQ]
      · intro j _ hjk; simp [hjk.symm]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hk)
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · intro j hj; have := Finset.mem_range.mp hj; simp [show k ≠ j by omega]
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hmap
    exact hP ((mul_eq_zero.mp hmap.symm).resolve_left (Polynomial.C_ne_zero.mpr hd_ne))
  exact ⟨d, R, hd_pos, hR_ne, hmap⟩

lemma exists_upShift_of_ne_zero (R : Polynomial ℤ) (hR : R ≠ 0) :
    ∃ (k : ℕ) (Q : List ℤ),
      1 ≤ Q.length ∧ Q.getD 0 0 ≠ 0 ∧ Q.getD (Q.length - 1) 0 ≠ 0 ∧
      Polynomial.X ^ k * upPoly Q = R := by
  have hex : ∃ m : ℕ, R.coeff m ≠ 0 := ⟨R.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hR⟩
  let k := Nat.find hex
  have hk_ne : R.coeff k ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ j < k, R.coeff j = 0 := fun j hj => by
    by_contra hne; exact Nat.find_min hex hj hne
  have hk_le : k ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero hk_ne
  let d := R.natDegree - k
  let Q : List ℤ := (List.range (d + 1)).map (fun i => R.coeff (k + i))
  refine ⟨k, Q, by simp [Q], ?_, ?_, ?_⟩
  · simp [Q, List.getD_eq_getElem?_getD, hk_ne]
  · have hlen : Q.length - 1 = d := by simp [Q]
    rw [hlen]
    have hkd : k + d = R.natDegree := Nat.add_sub_of_le hk_le
    simp only [Q, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_self d), Option.map_some, Option.getD_some, hkd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hR
  · ext m
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hmk
    · unfold upPoly
      rw [list_sum_range, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      by_cases hlt : m - k < d + 1
      · rw [Finset.sum_eq_single (m - k)]
        · simp [Q, List.getD_eq_getElem?_getD, hlt, Nat.add_sub_of_le hmk]
        · intro i _ him; simp [Polynomial.coeff_C_mul_X_pow, him.symm]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by simpa [Q] using hlt))
      · rw [Finset.sum_eq_zero]
        · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro i hi
          have hi' : i < d + 1 := by simpa [Q] using Finset.mem_range.mp hi
          simp [Polynomial.coeff_C_mul_X_pow, show m - k ≠ i by omega]
    · exact (hk_min m (by omega)).symm

set_option maxHeartbeats 1200000 in
theorem exists_cert_of_dim_le_one {K : Type} [Field K] [NumberField K] (a : K) (l : AType)
    (hv : validA a l) (n : ℕ) (s : List NType) (hok : okA n s)
    (hdim : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span ((MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘ polyA a n) ''
        (↑s.toFinset : Set NType))) ≤ 1) :
    ∃ cert : Cert, checkCert (convInp (l, n, s)) cert = true := by
  let S : Set (MvPolynomial (Fin n) K) := polyA a n '' (↑s.toFinset : Set NType)
  let J_K : Ideal (MvPolynomial (Fin n) K) := Ideal.span S
  set e := (minpoly ℚ a).natDegree
  have hdeg_chk : checkDeg (convA l) e = true := exists_checkDeg a l hv
  have hint_a : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have he_pos : 0 < e := minpoly.natDegree_pos hint_a
  have hdim' : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) '' S)) ≤ 1 := by
    have hcomp : (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘ polyA a n) ''
        (↑s.toFinset : Set NType) = MvPolynomial.map (algebraMap K (AlgebraicClosure K)) '' S := by
      ext x; simp [S]
    rwa [hcomp] at hdim
  -- 1. Build a ChartCert for every non-maximal minimal prime of J_K
  have hmin_fin : J_K.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) J_K
  let nonMaxFS : Finset (Ideal (MvPolynomial (Fin n) K)) :=
    hmin_fin.toFinset.filter (fun P => ¬ P.IsMaximal)
  have hex_cc : ∀ P ∈ nonMaxFS, ∃ cc : ChartCert,
      checkChart (convInp (l, n, s)) cc = true ∧
      evalKN a n (toMvPoly (chartU cc.2.2.2.1 cc.1.1.2.1 cc.2.1.1.1 cc.2.1.1.2)) ∉ P := by
    intro P hP
    have hP_f := Finset.mem_filter.mp hP
    exact exists_chartCert_of_nonmaximal_minPrime a l hv n s hok hdim P
      (hmin_fin.mem_toFinset.mp hP_f.1) hP_f.2
  choose cc_fn hcc_chk hcc_notP using hex_cc
  let ccs : List ChartCert := nonMaxFS.attach.toList.map (fun P => cc_fn P.1 P.2)
  have hccs_chk : ∀ cc ∈ ccs, checkChart (convInp (l, n, s)) cc = true := by
    intro cc hcc
    simp only [ccs, List.mem_map] at hcc
    rcases hcc with ⟨P, _, rfl⟩
    exact hcc_chk P.1 P.2
  -- 2. J' = J_K + (u_1, ..., u_m) has only maximal primes above it
  let sAll : List SPoly := allSysSP (convS s) ccs
  let J' : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span ((fun F : SPoly => evalKN a n (toMvPoly F)) '' (↑sAll.toFinset : Set SPoly))
  have hJK_le_J' : J_K ≤ J' := by
    rw [Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [Finset.mem_coe, List.mem_toFinset] at hf
    have hmem_sAll : spOfNF (convN f) ∈ sAll := by
      unfold sAll allSysSP convS
      exact List.mem_append_left _ (List.mem_map.mpr ⟨convN f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩)
    have heq := evalKN_spOfNF_convN a n f (hok f hf)
    rw [← heq]
    exact Ideal.subset_span ⟨spOfNF (convN f), Finset.mem_coe.mpr (List.mem_toFinset.mpr hmem_sAll), rfl⟩
  have hall_max : ∀ Q : Ideal (MvPolynomial (Fin n) K), Q.IsPrime → J' ≤ Q → Q.IsMaximal := by
    intro Q hQprime hJ'Q
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := J_K) (J := Q) (le_trans hJK_le_J' hJ'Q)
    by_cases hPmax : P.IsMaximal
    · have hEq : P = Q := le_antisymm hPQ (hPmax.eq_of_le hQprime.ne_top hPQ ▸ le_rfl)
      rwa [← hEq]
    · have hP_nm : P ∈ nonMaxFS :=
        Finset.mem_filter.mpr ⟨hmin_fin.mem_toFinset.mpr hPmin, hPmax⟩
      let cc := cc_fn P hP_nm
      let uSP := chartU cc.2.2.2.1 cc.1.1.2.1 cc.2.1.1.1 cc.2.1.1.2
      have hu_in_sAll : uSP ∈ sAll := by
        unfold sAll allSysSP
        apply List.mem_append_right
        refine List.mem_map.mpr ⟨cc, ?_, rfl⟩
        exact List.mem_map.mpr ⟨⟨P, hP_nm⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have hu_in_Q : evalKN a n (toMvPoly uSP) ∈ Q :=
        hJ'Q (Ideal.subset_span ⟨uSP, Finset.mem_coe.mpr (List.mem_toFinset.mpr hu_in_sAll), rfl⟩)
      have hPQ_lt : P < Q := lt_of_le_of_ne hPQ fun heq =>
        hcc_notP P hP_nm (show evalKN a n (toMvPoly uSP) ∈ P from heq ▸ hu_in_Q)
      by_contra hQnotmax
      obtain ⟨M, hMmax, hQM⟩ := Ideal.exists_le_maximal Q hQprime.ne_top
      have hQM_lt : Q < M := lt_of_le_of_ne hQM fun heq => hQnotmax (heq ▸ hMmax)
      exact no_prime_chain_two n S hdim' P Q M hPmin.1.1 hQprime hMmax.isPrime hPmin.1.2 hPQ_lt hQM_lt
  -- 3. Every F ∈ sAll has termBound n -> build WeilRemCerts
  have hsAll_tb : ∀ F ∈ sAll, ∀ t ∈ F, ∀ k, n < k → t.2.getD k 0 = 0 := by
    intro F hF
    unfold sAll allSysSP at hF
    rw [List.mem_append, List.mem_map, List.mem_map] at hF
    rcases hF with ⟨fF, hfF, rfl⟩ | ⟨cc, hcc_mem, rfl⟩
    · unfold convS at hfF
      rw [List.mem_map] at hfF
      rcases hfF with ⟨f, hf, rfl⟩
      apply termBound_spOfNF n (convN f)
      unfold okNF convN
      simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, decide_eq_true_eq]
      intro t ht i hi; exact hok f hf t ht i hi
    · have hchk := hccs_chk cc hcc_mem
      unfold checkChart checkChart1 at hchk
      dsimp only [convInp] at hchk
      simp only [Bool.and_eq_true] at hchk
      have hok0 := hchk.1.1.1.1.1.1.1.2
      have hok1 := hchk.1.1.1.1.1.1.2
      have hokv := hchk.1.1.1.1.1.2
      unfold chartU
      exact termBound_spMul (termBound_spOfNF n _ hokv)
        (termBound_spComposePF n _ _ _ hok0 hok1)
  have hex_wc : ∀ idx : Fin sAll.length,
      ∃ (Gs_fin : Fin e → MvPolynomial (Fin (n * e)) ℚ) (wc : WeilRemCert),
        checkWeilRem (convA l) e (sAll.getD idx.1 []) wc = true ∧
        wc.1.length = e ∧
        ∀ r : Fin e, toMvPoly (wc.1.getD r.1 []) =
          MvPolynomial.rename (fun j : Fin (n * e) => j.1 + 1) (Gs_fin r) := by
    intro idx
    have hmem : sAll.getD idx.1 [] ∈ sAll := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.2, Option.getD_some]
      exact List.getElem_mem idx.2
    exact exists_weilRemCert a l hv n (sAll.getD idx.1 []) (hsAll_tb _ hmem)
  choose Gs_fin wc_fn hwc_chk hwc_len hwc_ren using hex_wc
  let wcs : List WeilRemCert := (List.range sAll.length).map (fun idx =>
    if h : idx < sAll.length then wc_fn ⟨idx, h⟩ else ([], []))
  let gAll : List SPoly := (wcs.map Prod.fst).flatten
  -- Express gAll as a list of Fin (n * e) polynomials
  let gFinList : List (MvPolynomial (Fin (n * e)) ℚ) :=
    ((List.range sAll.length).map (fun idx =>
      if h : idx < sAll.length then (List.range e).map (fun r =>
        if hr : r < e then Gs_fin ⟨idx, h⟩ ⟨r, hr⟩ else 0) else [])).flatten
  have hgFin_len : gFinList.length = gAll.length := by
    simp only [gFinList, gAll, wcs, List.length_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro idx hidx
    rw [List.mem_range] at hidx
    simp [hidx, hwc_len ⟨idx, hidx⟩]
  have hgFin_ren : ∀ j < gAll.length,
      toMvPoly (gAll.getD j []) =
        MvPolynomial.rename (fun i : Fin (n * e) => i.1 + 1) (gFinList.getD j 0) := by
    have hmap_eq : gAll.map toMvPoly =
        gFinList.map (MvPolynomial.rename (fun i : Fin (n * e) => i.1 + 1)) := by
      simp only [gAll, gFinList, wcs, List.map_flatten, List.map_map]
      congr 1
      apply List.map_congr_left
      intro idx hidx
      rw [List.mem_range] at hidx
      simp only [Function.comp_def, hidx, ↓reduceDIte]
      apply List.ext_getElem
      · simp [hwc_len ⟨idx, hidx⟩]
      · intro r hr1 hr2
        have hr : r < e := by simpa [hwc_len ⟨idx, hidx⟩] using hr1
        simp only [List.getElem_map, List.getElem_range, hr, ↓reduceDIte]
        have hget := hwc_ren ⟨idx, hidx⟩ ⟨r, hr⟩
        have hget' : (wc_fn ⟨idx, hidx⟩).1.getD r [] = (wc_fn ⟨idx, hidx⟩).1[r]'(by rw [hwc_len]; exact hr) := by
          simp [List.getD_eq_getElem?_getD, show r < (wc_fn ⟨idx, hidx⟩).1.length by rw [hwc_len]; exact hr]
        rw [← hget', hget]
    intro j hj
    have hj' : j < gFinList.length := by omega
    have h1 := congrArg (fun L : List (MvPolynomial ℕ ℚ) => L[j]?) hmap_eq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
      Option.map_some, Option.some.injEq] at h1
    simpa [List.getD_eq_getElem?_getD, hj, hj'] using h1
  -- 4. Vandermonde finiteness of V_W ⊆ (Fin (n * e) → ℚ̄)
  let Qbar := AlgebraicClosure ℚ
  let V_W : Set (Fin (n * e) → Qbar) :=
    { y | ∀ g ∈ gFinList, MvPolynomial.eval₂ (algebraMap ℚ Qbar) y g = 0 }
  have hVW_fin : V_W.Finite := by
    let mpQ : Polynomial ℚ := minpoly ℚ a
    let mpQb : Polynomial Qbar := mpQ.map (algebraMap ℚ Qbar)
    have hmp_sep : mpQ.Separable := (minpoly.irreducible hint_a).separable
    have hmp_sep_b : mpQb.Separable := hmp_sep.map
    have hmp_splits : mpQb.Splits := IsAlgClosed.splits mpQb
    have hcard_roots : mpQb.roots.toFinset.card = e := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hmp_sep_b),
        Polynomial.splits_iff_card_roots.mp hmp_splits,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective]
    let e_roots : Fin e ≃ mpQb.roots.toFinset :=
      (Fintype.equivFinOfCardEq (by simp [hcard_roots])).symm
    let α : Fin e → Qbar := fun k => (e_roots k).1
    have hα_inj : Function.Injective α := fun k1 k2 h => e_roots.injective (Subtype.ext h)
    have hα_root : ∀ k : Fin e, Polynomial.aeval (α k) mpQ = 0 := by
      intro k
      have hmem : α k ∈ mpQb.roots := Multiset.mem_toFinset.mp (e_roots k).2
      have h0 := (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint_a))).mp hmem
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at h0
    -- Build embeddings σ_k : K →ₐ[ℚ] Qbar sending a ↦ α k
    let adjA := IntermediateField.adjoin ℚ ({a} : Set K)
    let pbAdj : PowerBasis ℚ adjA := IntermediateField.adjoin.powerBasis hint_a
    have hadj_top : adjA = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin ℚ ({a} : Set K) := by rw [hv.2]; trivial
      exact Algebra.adjoin_le_iff.mpr (fun y hy => IntermediateField.subset_adjoin ℚ ({a} : Set K) hy) hx
    let eqK : K ≃ₐ[ℚ] adjA :=
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hadj_top.symm))
    have heqK_a : eqK a = pbAdj.gen := by
      apply Subtype.ext
      change a = (pbAdj.gen : K)
      rw [IntermediateField.adjoin.powerBasis_gen]
      rfl
    have hpb_mp : minpoly ℚ pbAdj.gen = mpQ := by
      have hgen : (pbAdj.gen : K) = a := by
        rw [IntermediateField.adjoin.powerBasis_gen]; rfl
      have hinj : Function.Injective (IntermediateField.val adjA) := Subtype.val_injective
      simpa [hgen] using (minpoly.algHom_eq (IntermediateField.val adjA) hinj pbAdj.gen).symm
    let σ : Fin e → (K →ₐ[ℚ] Qbar) := fun k =>
      (pbAdj.lift (α k) (by rw [hpb_mp]; exact hα_root k)).comp eqK.toAlgHom
    have hσ_a : ∀ k : Fin e, σ k a = α k := by
      intro k
      dsimp only [σ]
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, heqK_a, PowerBasis.lift_gen]
    let V_σ : Fin e → Set (Fin n → Qbar) := fun k =>
      { z | ∀ g ∈ J', MvPolynomial.eval₂ (σ k).toRingHom z g = 0 }
    have hVσ_fin : ∀ k : Fin e, (V_σ k).Finite :=
      fun k => finite_zeros_of_all_primes_maximal n J' hall_max (σ k).toRingHom
    let Φ : (Fin (n * e) → Qbar) → (Fin e → Fin n → Qbar) := fun y k i =>
      ∑ t : Fin e, y ⟨i.1 * e + t.1, by
        have h1 : (i.1 + 1) * e ≤ n * e := Nat.mul_le_mul_right e i.2
        linarith [t.2]⟩ * (α k) ^ t.1
    have hΦ_maps : Set.MapsTo Φ V_W (Set.pi Set.univ V_σ) := by
      intro y hy k _
      intro g hg
      -- Every g ∈ J' vanishes at Φ y k: suffices to check generators F ∈ sAll
      have hgen : ∀ F ∈ sAll, MvPolynomial.eval₂ (σ k).toRingHom (Φ y k) (evalKN a n (toMvPoly F)) = 0 := by
        intro F hF
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hF
        have hchk := hwc_chk ⟨idx, hidx⟩
        unfold checkWeilRem at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, spEq_iff,
          toMvPoly_add, toMvPoly_mul] at hchk
        rcases hchk with ⟨⟨hglen, hno0⟩, hweq⟩
        let yExt : ℕ → Qbar := fun j => if h : j < n * e then y ⟨j, h⟩ else 0
        have hev := congrArg (MvPolynomial.aeval (weilVal (α k) yExt)) hweq
        rw [aeval_toMvPoly_spSubstWeil, map_add, map_mul, aeval_toMvPoly_spSumT,
          aeval_toMvPoly_spOfAF, show weilVal (α k) yExt 0 = α k from rfl, polF_convA, ← hv.1,
          hα_root k, mul_zero, add_zero, hglen] at hev
        have hrhs0 : ∑ r ∈ Finset.range e,
            MvPolynomial.aeval (weilVal (α k) yExt) (toMvPoly ((wc_fn ⟨idx, hidx⟩).1.getD r [])) *
              (α k) ^ r = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_lt : r < e := Finset.mem_range.mp hr
          rw [hwc_ren ⟨idx, hidx⟩ ⟨r, hr_lt⟩, MvPolynomial.aeval_rename]
          have hmem_g : Gs_fin ⟨idx, hidx⟩ ⟨r, hr_lt⟩ ∈ gFinList := by
            unfold gFinList
            rw [List.mem_flatten]
            refine ⟨(List.range e).map (fun r' =>
              if hr' : r' < e then Gs_fin ⟨idx, hidx⟩ ⟨r', hr'⟩ else 0), ?_, ?_⟩
            · refine List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, ?_⟩
              simp [hidx]
            · refine List.mem_map.mpr ⟨r, List.mem_range.mpr hr_lt, ?_⟩
              simp [hr_lt]
          have hy0 := hy _ hmem_g
          have hcomp : (weilVal (α k) yExt ∘ fun j : Fin (n * e) => j.1 + 1) = y := by
            ext j
            simp [weilVal, yExt, j.2]
          rw [hcomp, MvPolynomial.aeval_def]
          change MvPolynomial.eval₂ (algebraMap ℚ Qbar) y (Gs_fin ⟨idx, hidx⟩ ⟨r, hr_lt⟩) * _ = 0
          rw [hy0, zero_mul]
        rw [hrhs0] at hev
        have hgetS : sAll.getD idx [] = sAll[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
        rw [hgetS] at hev
        -- Show LHS = eval₂ (σ k) (Φ y k) (evalKN a n (toMvPoly sAll[idx]))
        have heq_eval : ∀ P : MvPolynomial ℕ ℚ, varsBound n P →
            MvPolynomial.eval₂ (σ k).toRingHom (Φ y k) (evalKN a n P) =
              MvPolynomial.aeval (liftWeil e (α k) yExt) P := by
          intro P hP
          rw [← MvPolynomial.coe_eval₂Hom, P.as_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_finsuppProd, map_finsuppProd,
            map_finsuppProd]
          have hC : MvPolynomial.eval₂Hom (σ k).toRingHom (Φ y k) (evalKN a n (MvPolynomial.C (P.coeff μ))) =
              MvPolynomial.aeval (liftWeil e (α k) yExt) (MvPolynomial.C (P.coeff μ)) := by
            simp [evalKN]
          rw [hC]
          congr 1
          refine Finsupp.prod_congr fun m hm => ?_
          rw [map_pow, map_pow, map_pow]
          congr 1
          have hm_le : m ≤ n := by
            by_contra hgt; exact (Finsupp.mem_support_iff.mp hm) (hP μ hμ m (by omega))
          by_cases hm0 : m = 0
          · subst hm0
            simp [evalKN, liftWeil, hσ_a k]
          · have hlt : m - 1 < n := by omega
            simp only [evalKN, MvPolynomial.eval₂Hom_X', hm0, ↓reduceIte, hlt, ↓reduceDIte,
              MvPolynomial.aeval_X, liftWeil, Φ]
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hlt_ne : (m - 1) * e + t.1 < n * e := by
              have h1 : (m - 1 + 1) * e ≤ n * e := Nat.mul_le_mul_right e hlt
              linarith [t.2]
            simp [yExt, hlt_ne]
        have hvars_F : varsBound n (toMvPoly sAll[idx]) := by
          unfold toMvPoly
          apply varsBound_list_sum
          intro P hP
          rw [List.mem_map] at hP
          rcases hP with ⟨t, ht, rfl⟩
          exact varsBound_monomial t.2 (fracVal t.1) (hsAll_tb sAll[idx] (List.getElem_mem hidx) t ht)
        rw [heq_eval _ hvars_F]
        exact hev
      -- Extend from generators of J' to all of J'
      let I0 : Ideal (MvPolynomial (Fin n) K) :=
        RingHom.ker (MvPolynomial.eval₂Hom (σ k).toRingHom (Φ y k))
      have hle : J' ≤ I0 := by
        rw [Ideal.span_le]
        rintro _ ⟨F, hF, rfl⟩
        rw [Finset.mem_coe, List.mem_toFinset] at hF
        exact hgen F hF
      exact hle hg
    have hΦ_inj : Function.Injective Φ := by
      intro y1 y2 hΦeq
      ext j
      let i : Fin n := ⟨j.1 / e, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩
      let t : Fin e := ⟨j.1 % e, Nat.mod_lt j.1 he_pos⟩
      have hij : (⟨i.1 * e + t.1, by
          have h1 : (i.1 + 1) * e ≤ n * e := Nat.mul_le_mul_right e i.2
          linarith [t.2]⟩ : Fin (n * e)) = j := by
        ext
        dsimp [i, t]
        rw [mul_comm, Nat.div_add_mod]
      let v1 : Fin e → Qbar := fun s => y1 ⟨i.1 * e + s.1, by
        have h1 : (i.1 + 1) * e ≤ n * e := Nat.mul_le_mul_right e i.2; linarith [s.2]⟩
      let v2 : Fin e → Qbar := fun s => y2 ⟨i.1 * e + s.1, by
        have h1 : (i.1 + 1) * e ≤ n * e := Nat.mul_le_mul_right e i.2; linarith [s.2]⟩
      have hmv : Matrix.mulVec (Matrix.vandermonde α) v1 = Matrix.mulVec (Matrix.vandermonde α) v2 := by
        ext k
        have hk := congrFun (congrFun hΦeq k) i
        simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Φ, v1, v2] at hk ⊢
        calc ∑ s : Fin e, α k ^ s.1 * v1 s
            = ∑ s : Fin e, v1 s * α k ^ s.1 := Finset.sum_congr rfl fun s _ => mul_comm _ _
          _ = ∑ s : Fin e, v2 s * α k ^ s.1 := hk
          _ = ∑ s : Fin e, α k ^ s.1 * v2 s := Finset.sum_congr rfl fun s _ => mul_comm _ _
      have hdet : (Matrix.vandermonde α).det ≠ 0 := by
        rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
        intro r _
        rw [Finset.prod_ne_zero_iff]
        intro s hs
        rw [Finset.mem_Ioi] at hs
        exact sub_ne_zero.mpr (fun heq => ne_of_gt hs (hα_inj heq))
      have hinv : Matrix.vandermonde α * (Matrix.vandermonde α)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
      have hv_eq : v1 = v2 := by
        have h1 := congrArg (Matrix.mulVec (Matrix.vandermonde α)⁻¹) hmv
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec,
          Matrix.one_mulVec] at h1
        exact h1
      have hvt := congrFun hv_eq t
      simpa [v1, v2, hij] using hvt
    have hsub : Φ '' V_W ⊆ Set.pi Set.univ V_σ := by
      rintro _ ⟨y, hy, rfl⟩; exact hΦ_maps hy
    exact ((Set.Finite.pi hVσ_fin).subset hsub).of_finite_image hΦ_inj.injOn
  -- 5. Build BoundCert for each idx < n * e via Rabinowitsch + comap_ideal_map_field
  have hex_bc : ∀ idx : Fin (n * e), ∃ bc : BoundCert, checkBound gAll idx.1 bc = true := by
    intro idx
    have himg_fin : ((fun y : Fin (n * e) → Qbar => y idx) '' V_W).Finite := hVW_fin.image _
    let S_idx : Finset Qbar := himg_fin.toFinset
    let P_Q : Polynomial ℚ := ∏ β ∈ S_idx, minpoly ℚ β
    have hPQ_ne : P_Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun β _ =>
      minpoly.ne_zero (Algebra.IsIntegral.isIntegral β)
    let H_Q : MvPolynomial (Fin (n * e)) ℚ := Polynomial.aeval (MvPolynomial.X idx) P_Q
    let H_L : MvPolynomial (Fin (n * e)) Qbar := MvPolynomial.map (algebraMap ℚ Qbar) H_Q
    have hvan : ∀ y : Fin (n * e) → Qbar,
        (∀ g ∈ MvPolynomial.map (algebraMap ℚ Qbar) '' (↑gFinList.toFinset : Set (MvPolynomial (Fin (n * e)) ℚ)),
          MvPolynomial.eval y g = 0) → MvPolynomial.eval y H_L = 0 := by
      intro y hy
      have hyVW : y ∈ V_W := by
        intro g hg
        have h1 := hy (MvPolynomial.map (algebraMap ℚ Qbar) g)
          ⟨g, Finset.mem_coe.mpr (List.mem_toFinset.mpr hg), rfl⟩
        simpa [MvPolynomial.eval_map] using h1
      have hmem : y idx ∈ S_idx := himg_fin.mem_toFinset.mpr ⟨y, hyVW, rfl⟩
      have hev : MvPolynomial.eval y H_L = Polynomial.aeval (y idx) P_Q := by
        dsimp only [H_L, H_Q]
        rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Polynomial.aeval_def,
          Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : (MvPolynomial.eval₂Hom (algebraMap ℚ Qbar) y).comp
            (algebraMap ℚ (MvPolynomial (Fin (n * e)) ℚ)) = algebraMap ℚ Qbar := by
          ext r; simp [MvPolynomial.algebraMap_eq]
        rw [hcomp, MvPolynomial.eval₂Hom_X']
      rw [hev, map_prod]
      exact Finset.prod_eq_zero hmem (minpoly.aeval ℚ (y idx))
    obtain ⟨N, hN_L⟩ := rabinowitsch_pow_mem (n * e)
      (MvPolynomial.map (algebraMap ℚ Qbar) '' (↑gFinList.toFinset : Set _)) H_L hvan
    have hN_Q : H_Q ^ N ∈ Ideal.span (↑gFinList.toFinset : Set (MvPolynomial (Fin (n * e)) ℚ)) := by
      have hcom : H_Q ^ N ∈ Ideal.comap (MvPolynomial.map (algebraMap ℚ Qbar))
          (Ideal.span (MvPolynomial.map (algebraMap ℚ Qbar) ''
            (↑gFinList.toFinset : Set (MvPolynomial (Fin (n * e)) ℚ)))) := by
        rw [Ideal.mem_comap, map_pow]; exact hN_L
      rwa [comap_ideal_map_field] at hcom
    obtain ⟨d_int, R_Z, hd_pos, hRZ_ne, hRZ_map⟩ := exists_int_clear_poly (P_Q ^ N) (pow_ne_zero N hPQ_ne)
    obtain ⟨k_sh, Q_int, hQ_len, hQ0, hQd, hQ_eq⟩ := exists_upShift_of_ne_zero R_Z hRZ_ne
    have hmem_RZ : Polynomial.aeval (MvPolynomial.X idx : MvPolynomial (Fin (n * e)) ℚ)
        (Polynomial.map (Int.castRingHom ℚ) R_Z) ∈
        Ideal.span (↑gFinList.toFinset : Set (MvPolynomial (Fin (n * e)) ℚ)) := by
      rw [hRZ_map, map_mul, Polynomial.aeval_C, map_pow]
      exact Ideal.mul_mem_left _ _ hN_Q
    have hspan_id : (↑gFinList.toFinset : Set (MvPolynomial (Fin (n * e)) ℚ)) =
        id '' (@List.toFinset _ (fun a b => Classical.propDecidable (a = b)) gFinList :
          Set (MvPolynomial (Fin (n * e)) ℚ)) := by
      ext x; simp
    rw [hspan_id] at hmem_RZ
    obtain ⟨As_fin, hAs_len, hAs_eq⟩ := mem_ideal_span_list id gFinList _ hmem_RZ
    let As_SP : List SPoly := As_fin.map (fun p =>
      spOfMvPoly (MvPolynomial.rename (fun j : Fin (n * e) => j.1 + 1) p))
    refine ⟨((k_sh, Q_int), As_SP), ?_⟩
    unfold checkBound
    simp only [Bool.and_eq_true, decide_eq_true_eq, spEq_iff, toMvPoly_dot]
    refine ⟨⟨⟨⟨hQ_len, hQ0⟩, hQd⟩, by simp [As_SP, hAs_len, hgFin_len]⟩, ?_⟩
    have hdot_eq : ((List.range As_SP.length).map (fun j =>
        toMvPoly (As_SP.getD j []) * toMvPoly (gAll.getD j []))).sum =
        MvPolynomial.rename (fun i : Fin (n * e) => i.1 + 1)
          (Polynomial.aeval (MvPolynomial.X idx) (Polynomial.map (Int.castRingHom ℚ) R_Z)) := by
      rw [hAs_eq, map_list_sum, List.map_map]
      have hlen_eq : As_SP.length = gFinList.length := by simp [As_SP, hAs_len]
      rw [hlen_eq]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      have hj_A : j < As_fin.length := by omega
      have hj_g : j < gAll.length := by omega
      simp only [Function.comp_def, As_SP, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj_A, Option.map_some, Option.getD_some, toMvPoly_spOfMvPoly,
        map_mul]
      rw [← List.getD_eq_getElem?_getD, hgFin_ren j hj_g]
      simp [List.getD_eq_getElem?_getD, hj]
    rw [hdot_eq, ← hQ_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.aeval_X, map_mul, map_pow, MvPolynomial.rename_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]
    -- Compare with toMvPoly (spOfIntShift (1 + idx.1) k_sh Q_int)
    unfold spOfIntShift
    rw [toMvPoly_flatten]
    unfold upPoly
    rw [← Polynomial.coe_mapRingHom, map_list_sum, map_list_sum]
    have hmul_sum : ∀ (c : MvPolynomial ℕ ℚ) (L : List (MvPolynomial ℕ ℚ)),
        c * L.sum = (L.map (c * ·)).sum := by
      intro c L; induction L with | nil => simp | cons hd tl ih => simp [mul_add, ih]
    rw [hmul_sum]
    simp only [List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [toMvPoly_scale, toMvPoly_pow, toMvPoly_var, fracVal,
      Nat.zero_add, Nat.cast_one, div_one, Polynomial.coe_mapRingHom,
      Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_X, eq_intCast, pow_add,
      show 1 + idx.1 = idx.1 + 1 by omega]
    rw [← Polynomial.coe_mapRingHom, map_intCast, map_intCast, map_intCast]
    ring
  choose bc_fn hbc_chk using hex_bc
  let bcs : List BoundCert := (List.range (n * e)).map (fun idx =>
    if h : idx < n * e then bc_fn ⟨idx, h⟩ else ((0, []), []))
  -- 6. Assemble Cert and verify checkCert = true
  refine ⟨((e, ccs), (wcs, bcs)), ?_⟩
  unfold checkCert
  dsimp only [convInp]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨hdeg_chk, fun cc hcc => hccs_chk cc hcc⟩, by simp [wcs, sAll]⟩, fun idx hidx => ?_⟩,
    by simp [bcs]⟩, fun idx hidx => ?_⟩
  · change idx < sAll.length at hidx
    have hgetW : wcs.getD idx ([], []) = wc_fn ⟨idx, hidx⟩ := by
      simp [wcs, List.getD_eq_getElem?_getD, hidx]
    rw [hgetW]
    exact hwc_chk ⟨idx, hidx⟩
  · have hgetB : bcs.getD idx ((0, []), []) = bc_fn ⟨idx, hidx⟩ := by
      simp [bcs, List.getD_eq_getElem?_getD, hidx]
    rw [hgetB]
    exact hbc_chk ⟨idx, hidx⟩

end FieldCurveAtlasComplete
