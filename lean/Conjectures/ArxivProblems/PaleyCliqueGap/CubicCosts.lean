import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.SignedCurve
import Conjectures.ArxivProblems.PaleyCliqueGap.Pencil
import Conjectures.ArxivProblems.PaleyCliqueGap.Kernels

noncomputable section

namespace PaleyCurve.Cubic

open Polynomial Polynomial.Bivariate Finset Module

variable {K ι : Type*} [Field K] [CharP K 5]


private def pulled (w : Fin 3 → K[X]) : K[X][Y] :=
  ∑ j : Fin 3, C ((w j)^5) * Y^j.val

private lemma pull_nondiv {F : K[X][Y]} {w : Fin 3 → K[X]}
    (hF : Irreducible F) (hFx : xdeg F = 2) (hFy : F.natDegree = 2)
    (hsep : (swap F).derivative ≠ 0) (hw : ∃ j, w j ≠ 0) : ¬ F ∣ pulled w := by
  intro h
  obtain ⟨j,hj⟩ := hw
  have he := Fibre.extract hF (by omega) hsep Fin.val Fin.val_injective
    (fun k : Fin 3 => show k.val < 5 by omega) univ (fun k => C ((w k)^5))
    (fun k => by
      rw [map_pow C, map_pow (swap (R := K)), derivative_pow, CharP.cast_eq_zero K[X] 5]
      simp)
    (fun _ => derivative_C) h j (mem_univ _)
  have hle := natDegree_le_of_dvd he (C_ne_zero.mpr (pow_ne_zero 5 hj))
  rw [natDegree_C, hFy] at hle
  omega

omit [CharP K 5] in
private lemma pulled_deg {w : Fin 3 → K[X]} {a : ℕ} (hw : ∀ j, (w j).natDegree ≤ a) :
    xdeg (pulled w) ≤ 5*a ∧ (pulled w).natDegree ≤ 2 := by
  constructor
  · rw [xdeg, pulled, map_sum]
    apply natDegree_sum_le_of_forall_le
    intro j _
    rw [map_mul, swap_C, map_pow, swap_Y, ← map_pow]
    apply natDegree_mul_le.trans
    rw [natDegree_C, add_zero]
    exact natDegree_map_le.trans (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hw j)))
  · apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_X_pow, zero_add]
    omega

private lemma pulled_eval (w : Fin 3 → K[X]) (a : K) :
    (pulled w).evalEval a (a^125) = (∑ j : Fin 3, (w j).eval a * (a^25)^j.val)^5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [pulled, evalEval_finsetSum, sum_pow_char]
  apply sum_congr rfl
  intro j _
  rw [evalEval_mul, evalEval_C, eval_pow, evalEval_pow, evalEval_X, mul_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  congr 2
  ring

omit [CharP K 5] in
private lemma remove_common {x : ι → K} (hx : Function.Injective x)
    (D : Finset ι) {w : Fin 3 → K[X]} {a : ℕ} (hw : ∃ j, w j ≠ 0)
    (hdeg : ∀ j, (w j).natDegree ≤ a)
    (hz : ∀ i ∈ D, ∀ j, (w j).eval (x i) = 0) :
    D.card ≤ a ∧ ∃ z : Fin 3 → K[X], (∃ j, z j ≠ 0) ∧
      (∀ j, (z j).natDegree ≤ a-D.card) ∧
      ∀ i ∉ D, (∑ j : Fin 3, (w j).eval (x i) * (x i^25)^j.val) = 0 →
        (∑ j : Fin 3, (z j).eval (x i) * (x i^25)^j.val) = 0 := by
  let P := ∏ i ∈ D, (X - C (x i))
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hpd : P.natDegree = D.card := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
    simp
  have hdvd (j : Fin 3) : P ∣ w j := by
    apply Finset.prod_dvd_of_coprime (fun _ _ _ _ hij => pairwise_coprime_X_sub_C hx hij)
    exact fun i hi => dvd_iff_isRoot.mpr (hz i hi j)
  obtain ⟨j,hj⟩ := hw
  have hcard := (natDegree_le_of_dvd (hdvd j) hj).trans (hdeg j)
  rw [hpd] at hcard
  choose z hz' using hdvd
  refine ⟨hcard, z, ⟨j, fun he => hj (by rw [hz', he, mul_zero])⟩, ?_, ?_⟩
  · intro k
    by_cases hk : z k = 0
    · simp [hk]
    have h := hdeg k
    rw [hz', natDegree_mul hP hk, hpd] at h
    omega
  · intro i hi h
    have hne : P.eval (x i) ≠ 0 := by
      unfold P
      rw [eval_prod]
      refine prod_ne_zero_iff.mpr fun k hk => ?_
      rw [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (hx.ne (fun e => hi (e.symm ▸ hk)))
    apply (mul_eq_zero.mp _).resolve_left hne
    rw [Finset.mul_sum]
    convert h using 1
    apply sum_congr rfl
    intro k _
    rw [hz', eval_mul, mul_assoc]

omit [CharP K 5] in
private lemma avoid_vertical {F : K[X][Y]} (hF : Irreducible F)
    (hFy : F.natDegree = 2) (P : K[X]) (a : K) (ha : P.eval a ≠ 0) :
    ¬ C (X-C a) ∣ F * C P := by
  intro hd
  have hp : Prime (C (X-C a)) := prime_C_iff.mpr (prime_X_sub_C a)
  rcases hp.dvd_or_dvd hd with h | h
  · have h' := (hp.irreducible.dvd_irreducible_iff_associated hF).mp h
    have he := natDegree_le_of_dvd h'.symm.dvd hp.ne_zero
    rw [natDegree_C,hFy] at he
    omega
  · have he := evalEval_dvd a 0 h
    rw [evalEval_C, evalEval_C, eval_sub, eval_X, eval_C, sub_self, zero_dvd_iff] at he
    exact ha he

variable [Fintype ι] [DecidableEq K]

/-- In the exceptional (2,2) case the primitive vector supplies a second
equation. Cancel its common zeros outside the pencil component before
intersecting. This also covers pencils with drops of rank at isolated marks. -/
theorem exclude_exception {x : ι → K} (hN : Fintype.card ι = 65)
    (hx : Function.Injective x) {F G : K[X][Y]}
    (hF : Irreducible F) (hFx : xdeg F = 2) (hFy : F.natDegree = 2)
    (h48 : (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ 48)
    (hG : G ≠ 0) (hGx : xdeg G ≤ 23) (hGy : G.natDegree ≤ 2) (hd : F ∣ G)
    (w : Fin 3 → K[X]) (hw : ∃ j, w j ≠ 0)
    (hwdeg : ∀ j, (w j).natDegree ≤ 23-xdeg G)
    (hout : ∀ i, G.evalEval (x i) ((x i)^125) ≠ 0 → ∀ j, (w j).eval (x i) = 0)
    (hrel : ∀ i, ¬ C (X-C (x i)) ∣ G → ∑ j : Fin 3, (w j).eval (x i) * (x i ^ 25)^j.val = 0) :
    False := by
  classical
  obtain ⟨R,hGR⟩ := hd
  have hR : R ≠ 0 := right_ne_zero_of_mul (hGR ▸ hG)
  have hdR : R.natDegree = 0 := by
    rw [hGR, natDegree_mul hF.ne_zero hR] at hGy
    omega
  obtain ⟨P,rfl⟩ := natDegree_eq_zero.mp hdR
  have hP : P ≠ 0 := fun he => hR (by rw [he, map_zero])
  have hdeg : xdeg G = 2 + P.natDegree := by
    rw [hGR, xdeg, map_mul, natDegree_mul (by simpa using hF.ne_zero) (by simpa using hR),
      swap_C, natDegree_map_eq_of_injective C_injective]
    exact congrArg (· + P.natDegree) hFx
  let D := univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)
  let E := univ.filter (fun i => P.eval (x i) = 0)
  let S := univ \ (D ∪ E)
  have he : E.card ≤ P.natDegree := by
    by_contra! ho
    apply hP
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (hx.injOn (s := ↑E)).injective
      (fun i => (mem_filter.mp i.property).2) (by simpa using ho)
  have hS : 65 ≤ S.card + D.card + P.natDegree := by
    have hde := card_union_le D E
    have hcard := card_le_univ (D ∪ E)
    rw [show S = univ \ (D ∪ E) by rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have hgood (i : ι) (hi : i ∈ S) :
      i ∉ D ∧ P.eval (x i) ≠ 0 ∧ F.evalEval (x i) ((x i)^125) = 0 := by
    have hiD : i ∉ D := fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)
    have hiP : P.eval (x i) ≠ 0 := fun h =>
      (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hiG : G.evalEval (x i) ((x i)^125) = 0 := by
      by_contra hn
      exact hiD (mem_filter.mpr ⟨mem_univ _,hn⟩)
    rw [hGR, evalEval_mul, evalEval_C] at hiG
    exact ⟨hiD, hiP, (mul_eq_zero.mp hiG).resolve_right hiP⟩
  have hSc : S.card ≤ 48 :=
    (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, (hgood i hi).2.2⟩).trans h48
  obtain ⟨hD,z,hz,hzdeg,hzrel⟩ := remove_common hx D hw hwdeg
    (fun i hi => hout i (mem_filter.mp hi).2)
  have hsep : (swap F).derivative ≠ 0 := by
    have hf : (swap F).natDegree = 2 := hFx
    apply derivative_ne_of_small (p := 5) (by simpa using hF.ne_zero) <;> omega
  apply pull_nondiv hF hFx hFy hsep hz
  apply divides_of_many hF (by omega) (s := S) hx.injOn
    (y := fun i => (x i)^125) (fun i hi => (hgood i hi).2.2)
  · intro i hi
    obtain ⟨hiD,hiP,_⟩ := hgood i hi
    have hiV : ¬ C (X-C (x i)) ∣ G := hGR.symm ▸ avoid_vertical hF hFy P _ hiP
    rw [pulled_eval, hzrel i hiD (hrel i hiV), zero_pow (by decide : 5 ≠ 0)]
  obtain ⟨h₁,h₂⟩ := pulled_deg hzdeg
  rw [hFx,hFy]
  omega

end PaleyCurve.Cubic

end

noncomputable section

namespace PaleyCurve.Cubic

open Polynomial Polynomial.Bivariate Finset Module

variable {K ι : Type*} [Field K] [IsAlgClosed K] [CharP K 5] [Fintype ι] [DecidableEq K]
  {x ε : ι → K}


local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev marked (x : ι → K) (G : K[X][Y]) :=
  univ.filter (fun i => G.evalEval (x i) ((x i)^125) = 0)

omit [IsAlgClosed K] [Fintype ι] [DecidableEq K] in
private lemma pow_injective (hx : Function.Injective x) (m : ℕ) :
    Function.Injective (fun i => (x i)^(5^m)) :=
  fun _ _ h => hx ((iterateFrobenius K 5 m).injective h)

omit [IsAlgClosed K] [CharP K 5] in
private lemma mark_eq (x : ι → K) (G : K[X][Y]) :
    PaleyRows.rowZeros univ x (fun i => (x i)^125) G = marked x G := by
  ext
  rw [PaleyRows.mem_rowZeros, marked, mem_filter]

omit [IsAlgClosed K] in
private lemma count_factors (hx : Function.Injective x)
    {G : K[X][Y]} (hG : G ≠ 0) {b : ℕ} (hb : 0 < b)
    (hmix : ∀ F : K[X][Y], Irreducible F → F ∣ G → 0 < xdeg F → 0 < F.natDegree →
      (marked x F).card ≤ xdeg F + b * F.natDegree) :
    (marked x G).card ≤ xdeg G + b * G.natDegree := by
  rw [← mark_eq, ← one_mul (xdeg G)]
  apply PaleyRows.card_rowZeros hG
  intro F hF hd
  rw [one_mul]
  by_cases hv : F.natDegree = 0
  · exact (PaleyRows.card_rowZeros_x hx.injOn hF.ne_zero hv).trans (Nat.le_add_right _ _)
  by_cases hu : xdeg F = 0
  · have hy : Function.Injective (fun i => (x i)^125) := pow_injective hx 3
    exact (PaleyRows.card_rowZeros_y hy.injOn hF.ne_zero hu).trans
      ((Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_left _ _))
  rw [mark_eq]
  exact hmix F hF hd (by omega) (by omega)

omit [IsAlgClosed K] in
private lemma unequal_budget (hx : Function.Injective x)
    (hperiod : ∀ i, x i ^ (5^(3+3)) = x i)
    {F : K[X][Y]} (hF : Irreducible F) (hv : 0 < F.natDegree)
    {B : ℕ} (hB : xdeg F ^ 2 + F.natDegree ^ 2 ≤ B)
    (he : xdeg F = F.natDegree → (marked x F).card ≤ B) :
    (marked x F).card ≤ B := by
  by_contra! ho
  have h := Signed.equal_degree (p := 5) (m := 3) (s := marked x F)
    hF rfl rfl hv hx hperiod (fun i hi => (mem_filter.mp hi).2) (hB.trans_lt ho)
  exact ho.not_ge (he h)

omit [DecidableEq K] in
private lemma fibre_cost (hN : Fintype.card ι = 65) (hx : Function.Injective x)
    {δ H : ℕ} (hδ : δ ≤ 1)
    {F : K[X][Y]} (hF : Irreducible F) (hu : 0 < xdeg F) (hv : 0 < F.natDegree)
    (hs : (swap F).derivative ≠ 0) {h : Fin 3 → K[X][Y]} (hnz : ∃ j, ¬ F ∣ h j)
    (hH : ∀ j, xdeg (h j) ≤ H) (ha : ∀ j, (h j).natDegree ≤ 2)
    (hp : ∀ i z, δ = 0 ∨ z ≠ x i → F.evalEval z ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0) :
    xdeg F * 65 ≤ δ*65 + 5*H*F.natDegree + (3*F.natDegree + 12)*xdeg F := by
  have hy : Function.Injective (fun i => (x i)^25) := pow_injective hx 2
  have hpoint : ∀ i z, δ = 0 ∨ z ≠ x i → F.evalEval z ((x i^25)^5) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i^25)^5) = 0 := by
    simp only [← pow_mul]
    exact hp
  have he := Fibre.kernelEstimateCount K ι 5 hδ (by decide) (by decide)
    hx hy hF hu hv hs hnz hH ha hpoint
  rw [hN] at he
  exact he

theorem invariant_two (hx : Function.Injective x)
    (hperiod : ∀ i, x i ^ (5^(3+3)) = x i)
    (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i-x j)^63 = ε i * ε j * (x i^125 - x j^125)^63)
    {F : K[X][Y]} (hF : Irreducible F) (hFx : xdeg F = 2) (hFy : F.natDegree = 2) :
    (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ 48 := by
  refine Signed.component_bound (p := 5) (m := 3) (c := 23) (d := 63)
    hF hFx hFy (by decide) (by decide) (by decide) hx hperiod (by decide) hε hxy
    (fun _ hi => (mem_filter.mp hi).2) (by decide) (by omega) ?_
  intro M _ _ hM
  refine ⟨5,1,by omega,?_⟩
  have hc : Signed.contact 2 1 5 = 116 := by decide
  rw [hc]
  norm_num [Signed.len]
  omega

/-- The square pencil at q=125. At a simple separable mixed factor the
pointed pairing holds even at the mark in its own fiber, which rules out
equal projection degrees by the stronger resultant estimate. -/
theorem finish₀ (hN : Fintype.card ι = 65) (hx : Function.Injective x)
    (hperiod : ∀ i, x i ^ (5^(3+3)) = x i)
    (hline : ∀ F : K[X][Y], Irreducible F → xdeg F = 1 → F.natDegree = 1 →
      (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ 20)
    (hins : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ 3 → (swap F).derivative = 0 →
      (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ xdeg F + 13*F.natDegree)
    {G : K[X][Y]} (hG : G ≠ 0) (hGx : xdeg G ≤ 9) (hGy : G.natDegree ≤ 3)
    (hmarks : ∀ i, G.evalEval (x i) ((x i)^125) = 0)
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F ∣ G → ¬ F^2 ∣ G → F.natDegree ≤ 3 → (swap F).derivative ≠ 0 →
      ∃ h : Fin 3 → K[X][Y], (∃ j, ¬ F ∣ h j) ∧
        (∀ j, xdeg (h j) ≤ 8) ∧ (∀ j, (h j).natDegree ≤ 2) ∧
        ∀ i z, F.evalEval z ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0) :
    False := by
  have cost (F : K[X][Y]) (hF : Irreducible F) (hd : F ∣ G)
      (hu : 0 < xdeg F) (hv : 0 < F.natDegree) :
      (marked x F).card ≤ xdeg F + 19*F.natDegree ∧
        (¬ F^2 ∣ G → (marked x F).card ≤ xdeg F + 13*F.natDegree) := by
    have hv' := (natDegree_le_of_dvd hd hG).trans hGy
    by_cases hr : F^2 ∣ G
    · have h₁ := (natDegree_le_of_dvd hr hG).trans hGy
      have h₂ := (natDegree_le_of_dvd (map_dvd (swap (R := K)) hr)
        (by simpa using hG)).trans hGx
      rw [natDegree_pow] at h₁
      rw [map_pow, natDegree_pow] at h₂
      change 2 * xdeg F ≤ 9 at h₂
      have hv₁ : F.natDegree = 1 := by omega
      have hu₄ : xdeg F ≤ 4 := by omega
      refine ⟨unequal_budget hx hperiod hF hv ?_ ?_, fun h => (h hr).elim⟩
      · rw [hv₁]
        nlinarith
      · intro he
        exact (hline F hF (by omega) hv₁).trans (by omega)
    have hsmall : (marked x F).card ≤ xdeg F + 13*F.natDegree := by
      by_cases hs : (swap F).derivative = 0
      · exact hins F hF hu hv hv' hs
      obtain ⟨h,hnz,hH,ha,hp⟩ := hfactor F hF hu hv hd hr hv' hs
      have hc := fibre_cost hN hx (δ := 0) (by decide) hF hu hv hs hnz hH ha
        (fun i z _ => hp i z)
      have hlt : xdeg F < F.natDegree := by
        nlinarith only [hc, Nat.mul_le_mul_right (xdeg F) hv',hu]
      apply unequal_budget hx hperiod hF hv
      · nlinarith only [Nat.pow_le_pow_left hlt.le 2, Nat.mul_le_mul_left F.natDegree hv',hu,hv]
      · exact fun he => (hlt.ne he).elim
    exact ⟨hsmall.trans (by omega), fun _ => hsmall⟩
  have full {H : K[X][Y]} (h : ∀ i, H.evalEval (x i) ((x i)^125) = 0) :
      (marked x H).card = 65 := by
    rw [show marked x H = univ from eq_univ_of_forall
      (fun i => mem_filter.mpr ⟨mem_univ _, h i⟩), card_univ, hN]
  have no_repeat (F : K[X][Y]) (hF : Irreducible F) (hv : 0 < F.natDegree) :
      ¬ F^2 ∣ G := by
    rintro ⟨R,hR⟩
    let H := F * R
    have hh : G = F * H := by rw [hR, pow_two, mul_assoc]
    have hH : H ≠ 0 := right_ne_zero_of_mul (hh ▸ hG)
    have hdiv : H ∣ G := hh.symm ▸ dvd_mul_left H F
    have hhy := hGy
    rw [hh, natDegree_mul hF.ne_zero hH] at hhy
    have hhx : xdeg H ≤ 9 :=
      (natDegree_le_of_dvd (map_dvd (swap (R := K)) hdiv) (by simpa using hG)).trans hGx
    have hvan (i : ι) : H.evalEval (x i) ((x i)^125) = 0 := by
      have hi := hmarks i
      rw [hh, evalEval_mul] at hi
      rcases mul_eq_zero.mp hi with hi | hi
      · rw [show H = F * R by rfl, evalEval_mul, hi, zero_mul]
      · exact hi
    have hc := count_factors hx hH (b := 19) (by decide)
      (fun J hJ hd hu hv => (cost J hJ (hd.trans hdiv) hu hv).1)
    rw [full hvan] at hc
    omega
  have hc := count_factors hx hG (b := 13) (by decide)
    (fun F hF hd hu hv => (cost F hF hd hu hv).2 (no_repeat F hF hv))
  rw [full hmarks] at hc
  omega

/-- The one-excess-row pencil. A degree-one primitive vector supplies
the extra relation needed in the only exceptional case. -/
theorem finish₁ (hN : Fintype.card ι = 65) (hx : Function.Injective x)
    (hperiod : ∀ i, x i ^ (5^(3+3)) = x i)
    (hline : ∀ F : K[X][Y], Irreducible F → xdeg F = 1 → F.natDegree = 1 →
      (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ 20)
    (hins : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ 3 → (swap F).derivative = 0 →
      (univ.filter (fun i => F.evalEval (x i) ((x i)^125) = 0)).card ≤ xdeg F + 13*F.natDegree)
    (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i-x j)^63 = ε i * ε j * (x i^125 - x j^125)^63)
    {G : K[X][Y]} {d : ℕ} (hG : G ≠ 0) (hd : d = 1 ∨ d = 2)
    (hGx : xdeg G ≤ 23) (hGy : G.natDegree + d ≤ 3)
    (hout : (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card ≤ d * (23-xdeg G))
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F ∣ G → F.natDegree ≤ 2 → (swap F).derivative ≠ 0 →
      ∃ h : Fin 3 → K[X][Y], (∃ j, ¬ F ∣ h j) ∧
        (∀ j, xdeg (h j) ≤ 23) ∧ (∀ j, (h j).natDegree ≤ 2) ∧
        ∀ i z, z ≠ x i → F.evalEval z ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0)
    (hw : d = 1 → ∃ w : Fin 3 → K[X], (∃ j, w j ≠ 0) ∧
        (∀ j, (w j).natDegree ≤ 23-xdeg G) ∧
        (∀ i, G.evalEval (x i) ((x i)^125) ≠ 0 → ∀ j, (w j).eval (x i) = 0) ∧
        ∀ i, ¬ C (X-C (x i)) ∣ G → ∑ j : Fin 3, (w j).eval (x i) * (x i ^ 25)^j.val = 0) :
    False := by
  have hin := count_factors hx hG (b := 19) (by decide)
  have hbound : (marked x G).card ≤ xdeg G + 19 * G.natDegree := by
    apply hin
    intro F hF hdiv hu hv
    have hle := natDegree_le_of_dvd hdiv hG
    have hv' : F.natDegree ≤ 2 := by omega
    by_cases hs : (swap F).derivative = 0
    · exact (hins F hF hu hv (by omega) hs).trans (by omega)
    obtain ⟨h,hnz,hH,ha,hp⟩ := hfactor F hF hu hv hdiv hv' hs
    have hc := fibre_cost hN hx (δ := 1) le_rfl hF hu hv hs hnz hH ha
      (fun i z hz => hp i z (hz.resolve_left one_ne_zero))
    rcases show F.natDegree = 1 ∨ F.natDegree = 2 by omega with he|he
    · rw [he] at hc
      have hu' : xdeg F ≤ 3 := by omega
      apply unequal_budget hx hperiod hF hv
      · rw [he]
        nlinarith
      · intro hu₁
        exact (hline F hF (by omega) he).trans (by omega)
    · rw [he] at hc
      have hu' : xdeg F ≤ 6 := by omega
      apply unequal_budget hx hperiod hF hv
      · rw [he]
        nlinarith
      · intro hu₂
        have he' := hu₂.trans he
        have h48 := invariant_two hx hperiod hε hxy hF he' he
        obtain ⟨w,hw₀,hwdeg,hwout,hwrel⟩ := hw (by omega)
        exact (exclude_exception hN hx hF he' he h48 hG hGx (by omega) hdiv w hw₀ hwdeg
          hwout hwrel).elim
  have hcard : (marked x G).card +
      (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card = 65 := by
    rw [marked, ← hN, ← card_univ]
    exact card_filter_add_card_filter_not (fun i => G.evalEval (x i) ((x i)^125) = 0)
  rcases hd with rfl|rfl
  · omega
  · have he : xdeg G = 0 := by omega
    have hy : Function.Injective (fun i => (x i)^125) := pow_injective hx 3
    have hc := PaleyRows.card_rowZeros_y (S := univ) (x := x) hy.injOn hG he
    rw [mark_eq] at hc
    omega

end PaleyCurve.Cubic

end

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyClass.Pencil

variable {K : Type*} [Field K]

/-- At a simple component of the determinant some cofactor survives. -/
lemma simple_adjugate {R : Type*} [CommRing R] [IsDomain R]
    {M : Matrix (Fin 3) (Fin 3) R} {F : R}
    (hf : Prime F) (hd : F ∣ M.det) (hns : ¬ F^2 ∣ M.det) :
    ∃ i j, ¬ F ∣ M.adjugate j i := by
  by_contra! hz
  choose L hL using hz
  let N := Matrix.of fun i j => L j i
  have hN : M.adjugate = F • N := by
    ext i j
    exact hL j i
  have hh := Matrix.det_adjugate M
  rw [hN, Matrix.det_smul, Fintype.card_fin] at hh
  obtain ⟨g, hg⟩ := hd
  change F ^ 3 * N.det = M.det ^ 2 at hh
  rw [hg, mul_pow, pow_succ F 2, mul_assoc] at hh
  have he := mul_left_cancel₀ (pow_ne_zero 2 hf.ne_zero) hh
  have hv : F ∣ g := hf.dvd_of_dvd_pow (show F ∣ g^2 from ⟨N.det, he.symm⟩)
  exact hns (by rw [hg, pow_two]; exact mul_dvd_mul_left _ hv)

lemma quadratic_row (u : K) :
    ∑ j : Fin 3, ((X - C u)^2).coeff j.val * u ^ j.val = 0 := by
  have h := eval_eq_sum_range' (show ((X-C u)^2).natDegree < 3 by simp) u
  rw [Finset.sum_range] at h
  rw [← h]
  simp

lemma pairing_at (M : Matrix (Fin 3) (Fin 3) K) (u : K)
    (h : ∀ i, ∑ j, M i j * u^j.val = 0) (i : Fin 3) :
    ∑ j : Fin 3, ((X - C u)^2).coeff j.val * M.adjugate j i = 0 := by
  let w (j : Fin 3) := ((X - C u)^2).coeff j.val
  let N := M.updateRow i w
  have hz : N.det = 0 := by
    apply det_zero_of_kernel (w := fun j => u ^ j.val)
    · intro ho
      have hn := congrFun ho 0
      simp at hn
    intro r
    by_cases hr : r = i
    · subst r
      simpa only [N, Matrix.updateRow_apply, ite_true, w] using quadratic_row u
    · simpa only [N, Matrix.updateRow_apply, ite_eq_right hr] using h r
  rw [← hz, Matrix.det_succ_row N i]
  apply sum_congr rfl
  intro j _
  have he : N.submatrix i.succAbove j.succAbove = M.submatrix i.succAbove j.succAbove := by
    ext a b
    simp [N, Matrix.updateRow_apply, Fin.succAbove_ne]
  rw [he, Matrix.adjugate_fin_succ_eq_det_submatrix]
  change w j * _ = (-1 : K) ^ _ * N i j * _
  rw [show N i j = w j by simp [N]]
  ring

variable {A B : Fin 3 → Fin 3 → K[X]} {e : Fin 3 → ℕ}

lemma adjugate_x (he : ∀ i, 0 < e i) (hsum : ∑ i, e i ≤ 9)
    (hA : ∀ i j, (A i j).natDegree ≤ e i) (hB : ∀ i j, (B i j).natDegree ≤ e i)
    (i j : Fin 3) : xdeg ((pencil A B).adjugate j i) ≤ 8 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, xdeg, map_mul, map_pow, map_neg, map_one]
  have h := det_xdeg ((pencil A B).submatrix i.succAbove j.succAbove)
    (fun r => e (i.succAbove r)) (fun r c => pencil_x hA hB _ _)
  rw [Fin.sum_univ_succAbove e i] at hsum
  have hh := he i
  have hs : ((-1 : K[X][Y]) ^ (i.val+j.val)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_pow_le.trans (by simp))
  apply natDegree_mul_le.trans
  rw [hs, zero_add]
  exact h.trans (by omega)

lemma adjugate_y (i j : Fin 3) : ((pencil A B).adjugate j i).natDegree ≤ 2 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  apply natDegree_mul_le.trans
  have hs : ((-1 : K[X][Y]) ^ (i.val+j.val)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_pow_le.trans (by simp))
  rw [hs, zero_add]
  exact minor_y A B _ _

lemma adjugate_kernel {F : K[X][Y]} (hd : F ∣ (pencil A B).det) (i r : Fin 3) :
    F ∣ ∑ j, (C (B r j) - Y*C (A r j)) * (pencil A B).adjugate j i := by
  change F ∣ ∑ j, pencil A B r j * (pencil A B).adjugate j i
  rw [← Matrix.mul_apply, Matrix.mul_adjugate, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_left hd _

lemma adjugate_center (a b u : K) (h : ∀ i, ∑ j,
      ((B i j).eval a - b * (A i j).eval a) * u ^ j.val = 0) (i : Fin 3) :
    ∑ j : Fin 3, ((X-C u)^2).coeff j.val *
      ((pencil A B).adjugate j i).evalEval a b = 0 := by
  let φ := evalEvalRingHom a b
  have hM (r : Fin 3) : ∑ j, φ.mapMatrix (pencil A B) r j * u ^ j.val = 0 := by
    change ∑ j, (C (B r j) - Y*C (A r j)).evalEval a b * u ^ j.val = 0
    simp only [evalEval_sub, evalEval_mul, evalEval_X, evalEval_C]
    exact h r
  have hh := pairing_at _ u hM i
  rw [← RingHom.map_adjugate] at hh
  exact hh


end PaleyClass.Cubic

end

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyClass.Pencil

variable {K : Type*} [Field K]

variable {ι : Type*} {x : ι → K}

def marked (x : ι → K) {r : ℕ} (A B : Fin r → Fin 3 → K[X]) : Prop :=
  ∀ i a, ∑ j : Fin 3, ((B a j).eval (x i) -
    (x i)^125 * (A a j).eval (x i)) * ((x i)^25)^j.val = 0

def NoShort (x : ι → K) (m : ℕ) : Prop :=
  ∀ P : K[X][Y], xdeg P ≤ m → P.natDegree ≤ 2 →
    (∀ i, P.evalEval (x i) ((x i)^25) = 0) → P = 0

def vertical (a : K) : K[X][Y] →+* K[X] := mapRingHom (evalRingHom a)

lemma vertical_ker (a : K) (P : K[X][Y]) : vertical a P = 0 ↔ C (X - C a) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  change P.map (evalRingHom a) = 0 ↔ _
  simp only [dvd_iff_isRoot, IsRoot.def]
  constructor
  · intro h i
    simpa only [coeff_map, coeff_zero, coe_evalRingHom] using congrArg (·.coeff i) h
  · intro h
    ext i
    rw [coeff_map, coeff_zero, coe_evalRingHom, h]

variable {A B : Fin 4 → Fin 3 → K[X]} {q : Fin 4 → K[X][Y]} {G : K[X][Y]}

private lemma sum_projection (a u : K) (A : Fin 4 → Fin 3 → K[X])
    (q : Fin 4 → K[X][Y]) :
    ∑ j, vertical a (projection A q j) * C (u^j.val) =
      ∑ i, C (∑ j, (A i j).eval a * u^j.val) * vertical a (q i) := by
  simp only [projection, map_sum, map_mul, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show vertical a (C (A i j)) = C ((A i j).eval a) from map_C (evalRingHom a)]
  ring

lemma relation_at (hm : marked x A B) (hk : isKernel (pencil A B) q) (z : ι) :
    ∑ j, vertical (x z) (projection A q j) * C (((x z)^25)^j.val) = 0 := by
  let a := x z
  let b := a ^ 125
  let u := a ^ 25
  let S := ∑ j, vertical a (projection A q j) * C (u^j.val)
  have hB : ∑ j, vertical a (projection B q j) * C (u^j.val) = X * S := by
    simp only [(kernel_iff _ _ _).mp hk, map_mul, S, Finset.mul_sum, mul_assoc]
    rw [show vertical a Y = X from map_X (evalRingHom a)]
  have hAB (i) : ∑ j, (B i j).eval a * u^j.val =
      b * ∑ j, (A i j).eval a * u^j.val := by
    have h := hm z i
    rw [← sub_eq_zero, Finset.mul_sum, ← sum_sub_distrib]
    simpa only [sub_mul, mul_assoc] using h
  have h : X * S = C b * S := by
    rw [← hB, sum_projection]
    unfold S
    rw [sum_projection, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hAB, map_mul, mul_assoc]
  exact (mul_eq_zero.mp (show (X-C b) * S = 0 by rw [sub_mul, h, sub_self])).resolve_left
    (X_sub_C_ne_zero _)

lemma projection_coefficient (hm : marked x A B) (hk : isKernel (pencil A B) q)
    (n : ℕ) (i : ι) :
    ∑ j, ((projection A q j).coeff n).eval (x i) * ((x i)^25)^j.val = 0 := by
  have hh := congrArg (fun P : K[X] => P.coeff n) (relation_at hm hk i)
  simp only [finsetSum_coeff, coeff_mul_C, coeff_zero] at hh
  have hv (P : K[X][Y]) : (vertical (x i) P).coeff n = (P.coeff n).eval (x i) :=
    coeff_map (evalRingHom (x i)) n
  simp only [hv] at hh
  exact hh

lemma one_relation {H : ℕ} {e : Fin 4 → ℕ}
    (hsum : ∑ i, e i ≤ H)
    (hA : ∀ i j, (A i j).natDegree ≤ e i)
    (hB : ∀ i j, (B i j).natDegree ≤ e i)
    (hm : marked x A B)
    (hG : G ≠ 0)
    (hco : ∀ i, cofactor (pencil A B) i = G * q i)
    (hk : isKernel (pencil A B) q)
    (hmin : ∀ w, isKernel (pencil A B) w → ∀ i, q i ∣ w i)
    {l : Fin 4} (hn : q l ≠ 0) (hd : (q l).natDegree = 1)
    (hdeg : ∀ i, (q i).natDegree ≤ 1) :
    ∃ w : Fin 3 → K[X], (∃ j, w j ≠ 0) ∧
        (∀ j, (w j).natDegree ≤ H-xdeg G) ∧
        (∀ i, G.evalEval (x i) ((x i)^125) ≠ 0 → ∀ j, (w j).eval (x i) = 0) ∧
        ∀ i, ¬ C (X-C (x i)) ∣ G → ∑ j, (w j).eval (x i) * (x i ^ 25)^j.val = 0 := by
  let w (j : Fin 3) := (projection A q j).coeff 0
  have hw (j : Fin 3) : projection A q j = C (w j) :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      (projection_degree hk hdeg (by decide) j)))
  refine ⟨w, ?_, fun j => (coeff_bound _ _).trans (projection_bound hsum hA hB hG hco _),
    ?_, fun i _ => projection_coefficient hm hk 0 i⟩
  · by_contra! h
    exact (independent_coefficients hk hmin hn hd).ne_zero 0 (funext h)
  · intro i hi j
    have hmark := minor_mark (a := x i) (b := x i ^ 125) (A := A) (B := B)
      ⟨fun j => ((x i)^25)^j.val, by
        intro hz
        have hh := congrFun hz 0
        simp at hh, fun r => hm i r⟩
    have hh := projection_mark hco hi hmark j
    rwa [hw, evalEval_C] at hh

private lemma replacement_degree {M : Matrix (Fin 3) (Fin 3) K[X]}
    {H m : ℕ} (hh : ∀ i j, (M i j).natDegree ≤ H)
    {w : Fin 3 → K[X]} (hw : ∀ i, (w i).natDegree ≤ m)
    (j : Fin 3) :
    (M.updateCol j w).det.natDegree ≤ m + 2 * H := by
  rw [← Matrix.det_transpose]
  have h := det_degree (M.updateCol j w).transpose (fun i => if i = j then m else H) (by
    intro i k
    rw [Matrix.transpose_apply, Matrix.updateCol_apply]
    split
    · exact hw k
    · exact hh _ _)
  rw [Fin.sum_univ_succAbove _ j] at h
  simpa [Fin.succAbove_ne] using h

private lemma independent_limit [Fintype ι] {H m : ℕ}
    (hx : Function.Injective x) (hN : m + 2 * H < Fintype.card ι)
    (P : Fin 3 → Fin 3 → K[X]) (hdeg : ∀ i j, (P i j).natDegree ≤ H)
    (hli : LinearIndependent K[X] (fun j i => P i j))
    (hv : ∀ j z, ∑ i, (P i j).eval (x z) * ((x z)^25)^i.val = 0) :
    NoShort x m := by
  obtain ⟨u,hu⟩ := indep_minor (e := fun _ => H) hdeg hli
  let M := Matrix.of P
  have hm : M.det ≠ 0 := by
    intro h
    have hh := permRows M u
    rw [h, zero_dvd_iff] at hh
    exact hu hh
  intro Q hQx hQy hQ
  let w (j : Fin 3) := Q.coeff j.val
  have hw (j : Fin 3) : (w j).natDegree ≤ m := (coeff_bound _ _).trans hQx
  have hc : M.cramer w = 0 := by
    funext j
    rw [Matrix.cramer_apply, Pi.zero_apply]
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx _ ((replacement_degree hdeg hw j).trans_lt hN)
    intro z
    change evalRingHom (x z) (M.updateCol j w).det = 0
    rw [RingHom.map_det, ← Matrix.det_transpose]
    apply det_zero_of_kernel (w := fun i => ((x z)^25)^i.val)
    · intro hz
      have hh := congrFun hz 0
      simp at hh
    intro l
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.updateCol_apply]
    by_cases hl : l = j
    · simp only [hl, ↓reduceIte]
      exact (projected_eval Q (show Q.natDegree < 3 by omega) _ _).trans (hQ z)
    · simp only [ite_eq_right hl]
      exact hv l z
  have hv' := M.mulVec_cramer w
  rw [hc, Matrix.mulVec_zero] at hv'
  ext j : 2
  rw [coeff_zero]
  by_cases hj : j < 3
  · have h := congrFun hv'.symm ⟨j,hj⟩
    exact (mul_eq_zero.mp h).resolve_left hm
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem three_relations [Fintype ι] {H m : ℕ} {e : Fin 4 → ℕ}
    (hx : Function.Injective x) (hN : m + 2 * H < Fintype.card ι)
    (hsum : ∑ i, e i ≤ H)
    (hA : ∀ i j, (A i j).natDegree ≤ e i)
    (hB : ∀ i j, (B i j).natDegree ≤ e i)
    (hm : marked x A B)
    (hG : G ≠ 0)
    (hco : ∀ i, cofactor (pencil A B) i = G * q i)
    (hk : isKernel (pencil A B) q)
    (hmin : ∀ w, isKernel (pencil A B) w → ∀ i, q i ∣ w i)
    {l : Fin 4} (hn : q l ≠ 0) (hd : (q l).natDegree = 3) :
    NoShort x m := by
  apply independent_limit hx hN (fun i j => (projection A q i).coeff j.val)
  · intro i j
    exact (coeff_bound _ _).trans
      ((projection_bound hsum hA hB hG hco i).trans (Nat.sub_le _ _))
  · exact independent_coefficients hk hmin hn hd
  · intro j z
    exact projection_coefficient hm hk j.val z


end PaleyClass.Cubic

end

noncomputable section

namespace PaleyClass.Cubic

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyClass.Pencil

variable {K : Type*} [Field K]

variable {ι : Type*} {x : ι → K}

def OffCenter {r : ℕ} (x : ι → K) (A B : Fin r → Fin 3 → K[X]) : Prop :=
  ∀ (F : K[X][Y]) (h : Fin 3 → K[X][Y]),
    (∀ i, F ∣ ∑ j, (C (B i j) - Y*C (A i j)) * h j) →
      ∀ i z, z ≠ x i → F.evalEval z ((x i)^125) = 0 →
        ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0

lemma mark_exists {r : ℕ} {A B : Fin r → Fin 3 → K[X]} (hm : marked x A B) (i : ι) :
    ∃ w : Fin 3 → K, w ≠ 0 ∧ ∀ a, ∑ j,
      ((B a j).eval (x i) - x i ^ 125 * (A a j).eval (x i)) * w j = 0 := by
  refine ⟨fun j => ((x i)^25)^j.val, ?_, hm i⟩
  intro he
  have hh := congrFun he 0
  simp at hh

/-- The adjugate column supplies the kernel. Its value at the marked
abscissa obeys the same pairing as at every other point of the fiber. -/
lemma square_data {A B : Fin 3 → Fin 3 → K[X]} {e : Fin 3 → ℕ}
    (he : ∀ i, 0 < e i) (hsum : ∑ i, e i ≤ 9)
    (hA : ∀ i j, (A i j).natDegree ≤ e i) (hB : ∀ i j, (B i j).natDegree ≤ e i)
    (hi : LinearIndependent K[X] (fun j i => A i j))
    (hm : marked x A B) (hoff : OffCenter x A B) :
    ∃ G : K[X][Y], G ≠ 0 ∧ xdeg G ≤ 9 ∧ G.natDegree ≤ 3 ∧
      (∀ i, G.evalEval (x i) ((x i)^125) = 0) ∧
      ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
        F ∣ G → ¬ F^2 ∣ G → F.natDegree ≤ 3 → (swap F).derivative ≠ 0 →
        ∃ h : Fin 3 → K[X][Y], (∃ j, ¬ F ∣ h j) ∧
          (∀ j, xdeg (h j) ≤ 8) ∧ (∀ j, (h j).natDegree ≤ 2) ∧
          ∀ i z, F.evalEval z ((x i)^125) = 0 →
            ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0 := by
  obtain ⟨u, hu⟩ := pencil_minor hA hB hi
  have hn : (pencil A B).det ≠ 0 := by
    intro h
    have h' := permRows (pencil A B) u
    rw [h, zero_dvd_iff] at h'
    exact hu h'
  refine ⟨(pencil A B).det, hn, (det_xdeg _ e (pencil_x hA hB)).trans hsum,
    minor_y A B id id, fun i => minor_mark (mark_exists hm i) id, ?_⟩
  intro F hf _ _ hd hns _ _
  obtain ⟨r, j, hj⟩ := simple_adjugate hf.prime hd hns
  refine ⟨fun j => (pencil A B).adjugate j r, ⟨j, hj⟩,
    adjugate_x he hsum hA hB r, adjugate_y r, ?_⟩
  intro i z hz
  by_cases ha : z = x i
  · subst z
    exact adjugate_center _ _ _ (hm i) r
  · exact hoff F _ (adjugate_kernel hd r) i z ha hz

private lemma xdeg_div {K : Type*} [Field K] {P Q : K[X][Y]}
    (hd : P ∣ Q) (hn : Q ≠ 0) : xdeg P ≤ xdeg Q := by
  obtain ⟨T, rfl⟩ := hd
  obtain ⟨hp, ht⟩ := mul_ne_zero_iff.mp hn
  have hh : xdeg (P * T) = xdeg P + xdeg T := PaleyRows.xdeg_mul hp ht
  rw [hh]
  exact Nat.le_add_right _ _

private lemma primitive_square {K : Type*} [Field K] {t : ℕ}
    {A B : Fin (t+1) → Fin t → K[X]}
    (hm : ∃ u : Fin t → Fin (t+1), ((pencil A B).submatrix u id).det ≠ 0) :
    ∃ (G : K[X][Y]) (q : Fin (t+1) → K[X][Y]), G ≠ 0 ∧ (∃ i, q i ≠ 0) ∧
      isKernel (pencil A B) q ∧ (∀ i, cofactor (pencil A B) i = G * q i) ∧
      (∀ u : Fin t → Fin (t+1), G ∣ ((pencil A B).submatrix u id).det) ∧
      ∀ w, isKernel (pencil A B) w → ∀ i, q i ∣ w i := by
  classical
  exact primitive_cofactor hm

/-- The remaining one-row excess produces the data for the cubic factor count. -/
lemma excess_data [Fintype ι] [DecidableEq K]
    (hx : Function.Injective x) (hN : Fintype.card ι = 65)
    {A B : Fin 4 → Fin 3 → K[X]} {e : Fin 4 → ℕ} {H : ℕ}
    (hH : H ≤ 23) (hsmall : 22 ≤ H → ¬ NoShort x (64 - 2 * H))
    (hsum : ∑ i, e i ≤ H)
    (hAdeg : ∀ i j, (A i j).natDegree ≤ e i) (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    (hA : LinearIndependent K[X] (fun j i => A i j))
    (hAB : LinearIndependent K[X] (fun i => (A i, B i)))
    (hm : marked x A B) (hoff : OffCenter x A B) :
    ∃ (G : K[X][Y]) (d : ℕ), G ≠ 0 ∧ (d = 1 ∨ d = 2) ∧
      xdeg G ≤ 23 ∧ G.natDegree + d ≤ 3 ∧
      (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)).card ≤ d * (23-xdeg G) ∧
      (∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F ∣ G → F.natDegree ≤ 2 → (swap F).derivative ≠ 0 →
      ∃ h : Fin 3 → K[X][Y], (∃ j, ¬ F ∣ h j) ∧
        (∀ j, xdeg (h j) ≤ 23) ∧ (∀ j, (h j).natDegree ≤ 2) ∧
        ∀ i z, z ≠ x i → F.evalEval z ((x i)^125) = 0 →
          ∑ j : Fin 3, ((X-C ((x i)^25))^2).coeff j.val * (h j).evalEval z ((x i)^125) = 0) ∧
      (d = 1 → ∃ w : Fin 3 → K[X], (∃ j, w j ≠ 0) ∧
        (∀ j, (w j).natDegree ≤ 23-xdeg G) ∧
        (∀ i, G.evalEval (x i) ((x i)^125) ≠ 0 → ∀ j, (w j).eval (x i) = 0) ∧
        ∀ i, ¬ C (X-C (x i)) ∣ G → ∑ j : Fin 3, (w j).eval (x i) * (x i ^ 25)^j.val = 0) := by
  classical
  have hminor := pencil_minor hAdeg hBdeg hA
  obtain ⟨G, q, hG, hq, hk, hco, hall, hmin⟩ := primitive_square hminor
  obtain ⟨j, hj⟩ := hq
  let s := univ.filter fun i => q i ≠ 0
  obtain ⟨l, hl, hmax⟩ := exists_max_image s (fun i => (q i).natDegree)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hn : q l ≠ 0 := (mem_filter.mp hl).2
  let d := (q l).natDegree
  have hdeg (i) : (q i).natDegree ≤ d := by
    by_cases h : q i = 0
    · simp [h]
    exact hmax i (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hd : 0 < d := positive_degree hAB hk hdeg ⟨j, hj⟩
  have hgy : G.natDegree + d ≤ 3 := by
    rw [show d = (q l).natDegree from rfl, ← natDegree_mul hG hn, ← hco, cofactor]
    have hs : ((-1 : K[X][Y]) ^ l.val).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_pow_le.trans (by simp))
    apply natDegree_mul_le.trans
    rw [hs, zero_add]
    exact minor_y A B _ _
  have hgx : xdeg G ≤ H := by
    obtain ⟨u, hu⟩ := hminor
    apply le_trans _ (minor_x hsum hAdeg hBdeg (minor_row hu) id)
    exact xdeg_div (hall u) hu
  let y := fun z => x z ^ 125
  let Z := PaleyRows.rowZeros univ x y G
  have hout : (univ \ Z).card ≤ d * (H - xdeg G) := by
    apply coefficient_bound (y := y) hx hd (projection A q)
      (projection_bound hsum hAdeg hBdeg hG hco)
      (projection_degree hk hdeg hd) (independent_coefficients hk hmin hn rfl)
    intro i hi
    have hh : G.evalEval (x i) (y i) ≠ 0 := fun hz =>
      (mem_sdiff.mp hi).2 (PaleyRows.mem_rowZeros.mpr ⟨mem_univ _, hz⟩)
    exact projection_mark hco hh (minor_mark (mark_exists hm i))
  have hl' : d = 1 ∨ d = 2 := by
    by_contra hbad
    have h3 : d = 3 := by omega
    have hu : G.natDegree = 0 := by omega
    have hin : Z.card ≤ xdeg G := PaleyRows.card_rowZeros_x hx.injOn hG hu
    have hcount := card_sdiff_add_card_eq_card (subset_univ Z)
    rw [card_univ, hN] at hcount
    rw [h3] at hout
    exact hsmall (by omega) (three_relations hx (by omega) hsum hAdeg hBdeg hm hG hco hk hmin hn h3)
  refine ⟨G, d, hG, hl', hgx.trans hH, hgy, ?_, ?_, ?_⟩
  · have he : (univ.filter (fun i => G.evalEval (x i) ((x i)^125) ≠ 0)) = univ \ Z := by
      ext z
      simp only [mem_sdiff, Z, PaleyRows.mem_rowZeros, mem_univ, true_and, mem_filter, y, ne_eq]
    rw [he]
    exact hout.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hH _))
  · intro F hF _ _ hv _ _
    obtain ⟨h,hr,hx',hy',hh⟩ := shortKernel_of_minors (hsum.trans hH) hAdeg hBdeg
      (mt isUnit_iff_dvd_one.mpr hF.not_isUnit) (fun u => dvd_trans hv (hall u))
    exact ⟨h, hr, hx', fun j => Nat.le_of_lt_succ (hy' j), hoff F h hh⟩
  · intro h1
    exact one_relation (hsum.trans hH) hAdeg hBdeg hm hG hco hk hmin hn h1
      (fun i => (hdeg i).trans h1.le)


end PaleyClass.Cubic

end
