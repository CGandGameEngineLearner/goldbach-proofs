import Mathlib
import Conjectures.CenterManuscripts.MazurTwoKernelSize
import Conjectures.CenterManuscripts.MazurThreeSquare
import Conjectures.CenterManuscripts.MazurFourSquare
import Conjectures.CenterManuscripts.MazurDivisionRoot
import Conjectures.CenterManuscripts.MazurDivisionSplitting
import Conjectures.CenterManuscripts.MazurDivisionDiscriminantFive
import Conjectures.CenterManuscripts.MazurDivisionDiscriminantSeven

open Polynomial

private noncomputable def rootProd (L : List ℚ) : ℚ[X] :=
  (L.map fun r => X - C r).prod

private lemma rootProd_cons (a : ℚ) (L : List ℚ) :
    rootProd (a :: L) = (X - C a) * rootProd L := by
  simp [rootProd]

private lemma eval_rootProd (L : List ℚ) (x : ℚ) :
    (rootProd L).eval x = (L.map fun r => x - r).prod := by
  induction L with
  | nil => simp [rootProd]
  | cons a L ih =>
    rw [rootProd_cons, eval_mul, eval_sub, eval_X, eval_C, ih]
    simp

private lemma tri_succ (k : ℕ) : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  cases k with
  | zero => rfl
  | succ m =>
    have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]

private lemma prod_eval_deriv_rootProd (L : List ℚ) :
    ∃ c : ℚ, (L.map (rootProd L).derivative.eval).prod =
      (-1 : ℚ) ^ (L.length * (L.length - 1) / 2) * c ^ 2 := by
  induction L with
  | nil =>
    refine ⟨1, ?_⟩
    simp
  | cons a L ih =>
    obtain ⟨c, hc⟩ := ih
    let d : ℚ := (L.map fun r => a - r).prod
    refine ⟨d * c, ?_⟩
    have hder : (rootProd (a :: L)).derivative =
        rootProd L + (X - C a) * (rootProd L).derivative := by
      rw [rootProd_cons, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    have ha : (rootProd (a :: L)).derivative.eval a = d := by
      rw [hder, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
        eval_rootProd]
    have hL : (L.map (rootProd (a :: L)).derivative.eval).prod =
        (-1 : ℚ) ^ L.length * d * (L.map (rootProd L).derivative.eval).prod := by
      have hmap : L.map (rootProd (a :: L)).derivative.eval =
          L.map (fun r => (-1 : ℚ) * (a - r) * (rootProd L).derivative.eval r) := by
        refine List.map_congr_left fun r hr => ?_
        rw [hder, eval_add, eval_mul, eval_sub, eval_X, eval_C]
        have hr0 : (rootProd L).eval r = 0 := by
          rw [eval_rootProd]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, sub_self r⟩)
        rw [hr0, zero_add]
        ring
      rw [hmap]
      have hprod_mul : ∀ (M : List ℚ) (f g : ℚ → ℚ),
          (M.map fun r => f r * g r).prod = (M.map f).prod * (M.map g).prod := by
        intro M f g
        induction M with
        | nil => simp
        | cons x xs ihM => simp [ihM]; ring
      rw [hprod_mul L (fun r => (-1 : ℚ) * (a - r)) (rootProd L).derivative.eval]
      rw [hprod_mul L (fun _ => (-1 : ℚ)) (fun r => a - r)]
      simp [d]
    rw [List.map_cons, List.prod_cons, ha, hL, hc]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [← tri_succ L.length, pow_add]
    ring

private lemma discr_isSquare_of_splits {f : ℚ[X]} (hf0 : f ≠ 0) (hd : 0 < f.natDegree)
    (hsp : f.Splits) : ∃ q : ℚ, f.discr = q ^ 2 := by
  have hdeg_pos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp hd
  have hres1 := Polynomial.resultant_deriv hdeg_pos
  have hres2 := Polynomial.resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
    (natDegree_derivative_le f) hsp
  obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
  have hL_coe : (L : Multiset ℚ) = f.roots := hL
  have hL_len : L.length = f.natDegree := by
    rw [← Multiset.coe_card, hL_coe, hsp.natDegree_eq_card_roots]
  have hf_eq : f = C f.leadingCoeff * rootProd L := by
    have h1 := hsp.eq_prod_roots
    rw [← hL_coe] at h1
    simpa [rootProd] using h1
  have hder_eq : f.derivative = C f.leadingCoeff * (rootProd L).derivative := by
    conv_lhs => rw [hf_eq]
    rw [derivative_mul, derivative_C, zero_mul, zero_add]
  have hroots_prod : (f.roots.map f.derivative.eval).prod =
      f.leadingCoeff ^ f.natDegree * (L.map (rootProd L).derivative.eval).prod := by
    rw [← hL_coe, Multiset.map_coe, Multiset.prod_coe]
    have hmap : L.map f.derivative.eval =
        L.map (fun r => f.leadingCoeff * (rootProd L).derivative.eval r) := by
      refine List.map_congr_left fun r _ => ?_
      rw [hder_eq, eval_mul, eval_C]
    rw [hmap]
    have hmul : ∀ (M : List ℚ) (a : ℚ) (g : ℚ → ℚ),
        (M.map fun r => a * g r).prod = a ^ M.length * (M.map g).prod := by
      intro M a g
      induction M with
      | nil => simp
      | cons x xs ihM => simp [ihM, pow_succ]; ring
    rw [hmul, hL_len]
  obtain ⟨c, hc⟩ := prod_eval_deriv_rootProd L
  rw [hL_len] at hc
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hsign_ne : (-1 : ℚ) ^ (f.natDegree * (f.natDegree - 1) / 2) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hpow : f.leadingCoeff ^ (f.natDegree - 1) * f.leadingCoeff ^ f.natDegree =
      f.leadingCoeff * (f.leadingCoeff ^ (f.natDegree - 1)) ^ 2 := by
    cases hdeg : f.natDegree with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hcomb : (-1 : ℚ) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr =
      (-1 : ℚ) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff *
        (f.leadingCoeff ^ (f.natDegree - 1) * c) ^ 2 := by
    rw [← hres1, hres2, hroots_prod, hc]
    linear_combination (-1 : ℚ) ^ (f.natDegree * (f.natDegree - 1) / 2) * c ^ 2 * hpow
  have hdiscr : f.discr = (f.leadingCoeff ^ (f.natDegree - 1) * c) ^ 2 :=
    mul_left_cancel₀ (mul_ne_zero hsign_ne hlc_ne) hcomb
  exact ⟨f.leadingCoeff ^ (f.natDegree - 1) * c, hdiscr⟩

private lemma not_sq_five (r : ℚ) : r ^ 2 ≠ 5 := by
  intro h
  have hnum : (r.num : ℚ) = r * (r.den : ℚ) := by
    exact_mod_cast (Rat.mul_den_eq_num r).symm
  have hsq : (r.num : ℚ) ^ 2 = 5 * (r.den : ℚ) ^ 2 := by
    rw [hnum]; linear_combination (r.den : ℚ) ^ 2 * h
  have hZ : r.num ^ 2 = 5 * (r.den : ℤ) ^ 2 := by exact_mod_cast hsq
  have hN : r.num.natAbs ^ 2 = 5 * r.den ^ 2 := by
    have : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((5 * r.den ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact hZ
    exact Int.ofNat.inj this
  have hp5 : Nat.Prime 5 := by decide
  have h5num : 5 ∣ r.num.natAbs := hp5.dvd_of_dvd_pow ⟨r.den ^ 2, hN⟩
  rcases h5num with ⟨k, hk⟩
  have hden2 : 5 * k ^ 2 = r.den ^ 2 := by
    have : 25 * k ^ 2 = 5 * r.den ^ 2 := by rw [← hN, hk]; ring
    omega
  have h5den : 5 ∣ r.den := hp5.dvd_of_dvd_pow ⟨k ^ 2, hden2.symm⟩
  have h51 : 5 ∣ 1 := r.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ h5den
  omega

theorem Conjectures.CenterManuscripts.MazurIndependentTorsion : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let G := E.toAffine.Point; (∀ f : (ZMod 2 × ZMod 2 × ZMod 2) →+ G, ¬ Function.Injective f) ∧ (∀ n ∈ ([3,4,5,7] : List ℕ), (∀ f : (ZMod n × ZMod n) →+ G, ¬ Function.Injective f))) := by
  classical
  intro E _
  constructor
  · intro f hf
    obtain ⟨hfin, hcard⟩ := Conjectures.CenterManuscripts.MazurTwoKernelSize E
    have hmem : ∀ u : ZMod 2 × ZMod 2 × ZMod 2, f u ∈ {P : E.toAffine.Point | 2 • P = 0} := by
      intro u
      change (2 : ℕ) • f u = 0
      rw [← map_nsmul]
      have hu : (2 : ℕ) • u = 0 := by revert u; decide
      rw [hu, map_zero]
    have hle : Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) ≤ ({P : E.toAffine.Point | 2 • P = 0}).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      have hcard_univ : (Finset.univ : Finset (ZMod 2 × ZMod 2 × ZMod 2)).card =
          Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) := Finset.card_univ
      rw [← hcard_univ]
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro u _
        exact (Set.Finite.mem_toFinset hfin).mpr (hmem u)
      · intro u _ v _ huv
        exact hf huv
    have h8 : Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 := by decide
    omega
  · intro n hn f hf
    have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact Conjectures.CenterManuscripts.MazurThreeSquare E f hf
    · exact Conjectures.CenterManuscripts.MazurFourSquare E f hf
    · have hsp : (E.preΨ' 5).Splits :=
        Conjectures.CenterManuscripts.MazurDivisionSplitting
          Conjectures.CenterManuscripts.MazurDivisionRoot E 5 (by decide) f hf
      have hp0 : E.preΨ' 5 ≠ 0 := E.preΨ'_ne_zero (by norm_num)
      have hd : 0 < (E.preΨ' 5).natDegree := E.natDegree_preΨ'_pos (by decide) (by norm_num)
      obtain ⟨q, hq⟩ := discr_isSquare_of_splits hp0 hd hsp
      have hdisc := Conjectures.CenterManuscripts.MazurDivisionDiscriminantFive E
      rw [hq] at hdisc
      have hden_ne : (5 : ℚ) ^ 5 * E.Δ ^ 11 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 11 hΔ)
      have hsq5 : (q / ((5 : ℚ) ^ 5 * E.Δ ^ 11)) ^ 2 = 5 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)]
        linear_combination hdisc
      exact not_sq_five _ hsq5
    · have hsp : (E.preΨ' 7).Splits :=
        Conjectures.CenterManuscripts.MazurDivisionSplitting
          Conjectures.CenterManuscripts.MazurDivisionRoot E 7 (by decide) f hf
      have hp0 : E.preΨ' 7 ≠ 0 := E.preΨ'_ne_zero (by norm_num)
      have hd : 0 < (E.preΨ' 7).natDegree := E.natDegree_preΨ'_pos (by decide) (by norm_num)
      obtain ⟨q, hq⟩ := discr_isSquare_of_splits hp0 hd hsp
      have hdisc := Conjectures.CenterManuscripts.MazurDivisionDiscriminantSeven E
      rw [hq] at hdisc
      have hΔ92_pos : (0 : ℚ) < E.Δ ^ 92 := by
        have : E.Δ ^ 92 = (E.Δ ^ 46) ^ 2 := by ring
        rw [this]
        exact sq_pos_of_ne_zero (pow_ne_zero 46 hΔ)
      have hpos : (0 : ℚ) < (7 : ℚ) ^ 23 * E.Δ ^ 92 := by positivity
      have hnn : 0 ≤ q ^ 2 := sq_nonneg q
      linarith
