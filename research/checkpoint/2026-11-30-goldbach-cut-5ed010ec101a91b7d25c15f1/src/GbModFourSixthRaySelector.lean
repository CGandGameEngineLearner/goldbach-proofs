import GbActualShiftedSixthMoebius

namespace GoldbachModFourSixthRaySelector

open OAI OAI.EisensteinEPrimaryPhase OAI.QuadraticAllOddCRT
open OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.ConcreteTraceCRT
open OAI.ActualEisensteinCoordinates hiding O omega
open OAI.CanonicalQuadraticSieve (Supported supported_mul_iff)
open scoped BigOperators

def cubicIndex (r : Coord) : Fin 3 :=
  if r.1.val % 2 = 0 then 1 else if r.2.val % 2 = 0 then 0 else 2

def normParity (r : Coord) : ℤ :=
  if r.1 ^ 2 - r.1 * r.2 + r.2 ^ 2 = 1 then 1 else -1

theorem ray_labels_separate (r s : Coord) (hr : odd r) (hs : odd s)
    (hc : cubicIndex r = cubicIndex s) (hn : normParity r = normParity s)
    (hLam : lambdaQuadraticTable r = lambdaQuadraticTable s) : r = s := by
  exact (show ∀ r s : Coord, odd r → odd s → cubicIndex r = cubicIndex s →
    normParity r = normParity s → lambdaQuadraticTable r = lambdaQuadraticTable s → r = s by decide)
    r s hr hs hc hn hLam

private theorem normParity_sq (r : Coord) : (normParity r : ℂ) ^ 2 = 1 := by
  simp only [normParity]
  split_ifs <;> norm_num

private theorem lambdaTable_sq (r : Coord) (hr : odd r) : (lambdaQuadraticTable r : ℂ) ^ 2 = 1 := by
  rw [lambdaQuadraticTable, ite_eq_right (not_not.mpr hr)]
  split_ifs <;> norm_num

private theorem sign_projector {x y : ℂ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    1 + x * y = if x = y then 2 else 0 := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl <;> rcases sq_eq_one_iff.mp hy with rfl | rfl <;> norm_num

private theorem cubic_projector (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) (i j : Fin 3) :
    (∑ k : Fin 3, (ζ ^ i.val * (ζ ^ j.val)⁻¹) ^ k.val) = if i = j then 3 else 0 := by
  let x := ζ ^ i.val * (ζ ^ j.val)⁻¹
  have hζ0 := hζ.ne_zero (by decide)
  have hx3 : x ^ 3 = 1 := by
    rw [show x ^ 3 = (ζ ^ 3) ^ i.val * ((ζ ^ 3) ^ j.val)⁻¹ by
      dsimp only [x]
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i.val, Nat.mul_comm j.val, pow_mul, pow_mul],
      hζ.pow_eq_one]
    simp
  have hx1 : x = 1 ↔ i = j := by
    rw [show x = ζ ^ i.val / ζ ^ j.val by rfl, div_eq_one_iff_eq (pow_ne_zero _ hζ0)]
    exact ⟨fun h => Fin.ext (hζ.pow_inj i.isLt j.isLt h), fun h => h ▸ rfl⟩
  change (∑ k : Fin 3, x ^ k.val) = _
  rw [Fin.sum_univ_three]
  have h0 : (0 : Fin 3).val = 0 := rfl
  have h1 : (1 : Fin 3).val = 1 := rfl
  have h2 : (2 : Fin 3).val = 2 := rfl
  simp only [h0, h1, h2, pow_zero, pow_one]
  by_cases he : i = j
  · rw [hx1.mpr he, ite_eq_left he]
    norm_num
  · rw [ite_eq_right he]
    have hn : x - 1 ≠ 0 := sub_ne_zero.mpr (fun h => he (hx1.mp h))
    apply (mul_eq_zero.mp ?_).resolve_right hn
    calc
      (1 + x + x ^ 2) * (x - 1) = x ^ 3 - 1 := by ring
      _ = 0 := by rw [hx3, sub_self]

/-- The 12 supported residue selectors each expand into the same three
cube-root terms and two pairs of signs. -/
theorem residue_indicator (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) (r s : Coord)
    (hr : odd r) (hs : odd s) :
    (if r = s then (1 : ℂ) else 0) =
      (∑ k : Fin 3, (ζ ^ (cubicIndex r).val * (ζ ^ (cubicIndex s).val)⁻¹) ^ k.val) *
        (1 + (normParity r : ℂ) * (normParity s : ℂ)) *
        (1 + (lambdaQuadraticTable r : ℂ) * (lambdaQuadraticTable s : ℂ)) / 12 := by
  classical
  rw [cubic_projector ζ hζ, sign_projector (normParity_sq r) (normParity_sq s),
    sign_projector (lambdaTable_sq r hr) (lambdaTable_sq s hs)]
  by_cases h : r = s
  · subst s
    norm_num
  · rw [ite_eq_right h]
    by_cases hc : cubicIndex r = cubicIndex s
    · rw [ite_eq_left hc]
      by_cases hn : (normParity r : ℂ) = (normParity s : ℂ)
      · rw [ite_eq_left hn]
        have hLam : (lambdaQuadraticTable r : ℂ) ≠ (lambdaQuadraticTable s : ℂ) := by
          intro hLam
          apply h (ray_labels_separate r s hr hs hc (by exact_mod_cast hn) (by exact_mod_cast hLam))
        rw [ite_eq_right hLam]
        norm_num
      · rw [ite_eq_right hn]
        norm_num
    · rw [ite_eq_right hc]
      norm_num

private theorem cubic_index_lift (r : Coord) (hr : odd r) :
    Ideal.Quotient.mk cubicTwoIdeal (lift r) =
      (Ideal.Quotient.mk cubicTwoIdeal omega) ^ (cubicIndex r).val := by
  let x := r.1.val
  let y := r.2.val
  let m := Ideal.Quotient.mk cubicTwoIdeal
  have hOmega : ActualEisensteinCoordinates.omega = omega := rfl
  have h2 : m (2 : O) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [cubicTwoIdeal, Ideal.span_singleton_neg]
    exact Ideal.subset_span (by simp)
  have hrep : m (lift r) = m (eval ((x % 2 : ℕ) : ℤ) ((y % 2 : ℕ) : ℤ)) := by
    have hx : (x : ℤ) = ((x % 2 : ℕ) : ℤ) + 2 * (x / 2 : ℕ) := by omega
    have hy : (y : ℤ) = ((y % 2 : ℕ) : ℤ) + 2 * (y / 2 : ℕ) := by omega
    change m (eval (x : ℤ) (y : ℤ)) = _
    rw [hx, hy]
    simp only [eval, Int.cast_add, Int.cast_mul, Int.cast_ofNat, map_add, map_mul, h2, zero_mul, add_zero]
  rw [hrep]
  have hω : m (eval 1 1) = m omega ^ 2 := by
    have he : eval 1 1 = -(omega ^ 2) := by
      have hw1 : omega ≠ 1 := by
        intro h
        have hn := omega_primitive.pow_inj (by decide : 0 < 3) (by decide : 1 < 3)
          (show omega ^ 0 = omega ^ 1 by rw [h]; simp)
        omega
      have hf : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
        linear_combination omega_primitive.pow_eq_one
      have hrel := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hw1)
      simp only [eval, Int.cast_one, one_mul, hOmega]
      linear_combination hrel
    rw [he, map_neg, map_pow]
    have h₂ : (2 : O ⧸ cubicTwoIdeal) = 0 := by simpa only [map_ofNat] using h2
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h₂, zero_mul])
  change x % 2 = 1 ∨ y % 2 = 1 at hr
  change m (eval ((x % 2 : ℕ) : ℤ) ((y % 2 : ℕ) : ℤ)) =
    m omega ^ (if x % 2 = 0 then (1 : Fin 3) else if y % 2 = 0 then 0 else 2).val
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 1 := hr.resolve_left (by omega)
    simp [hx, hy, eval, m, hOmega]
  · have hx' : x % 2 = 1 := by omega
    by_cases hy : y % 2 = 0
    · simp [hx', hy, eval, m]
    · have hy' : y % 2 = 1 := by omega
      have hv : (2 : Fin 3).val = 2 := rfl
      simpa only [hx', hy', Nat.cast_one, Nat.one_ne_zero, ite_false, hv] using hω

theorem actual_cubic_label (p : O) (hp : lambda ^ 2 ∣ p - 1)
    (hSp : Supported (Ideal.span {p})) :
    idealRowHom (4 : O) (Ideal.span {p}) = (eisEmbedding omega) ^ (cubicIndex (residue p)).val := by
  have hp0 : p ≠ 0 := fun h => hSp.1 (by simp [h])
  have ho := supported_residue_odd p hSp
  have h : idealRowHom (4 : O) (Ideal.span {p}) =
      eisEmbedding (cubicChar cubicTwoIdeal cubicTwoIdeal_good (Ideal.Quotient.mk cubicTwoIdeal p)) := by
    obtain ⟨s, hs, hprime⟩ := exists_primary_prime_factorization p hp0 hp
    rw [← hs] at hSp ⊢
    clear hs hp hp0 ho p
    induction s using Multiset.induction_on with
    | empty => simp only [Multiset.prod_zero, Ideal.span_singleton_one, ← Ideal.one_eq_top, map_one]
    | @cons z s ih =>
      obtain ⟨hz, hprimary⟩ := hprime z (Multiset.mem_cons_self _ _)
      have htail : ∀ w ∈ s, Prime w ∧ lambda ^ 2 ∣ w - 1 :=
        fun w hw => hprime w (Multiset.mem_cons_of_mem hw)
      have hsplit : Supported (Ideal.span {z}) ∧ Supported (Ideal.span {s.prod}) := by
        simpa only [Multiset.prod_cons, ← Ideal.span_singleton_mul_span_singleton, supported_mul_iff] using hSp
      let : (Ideal.span {z}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hz.irreducible
      have hg := (supported_prime_data z hz hsplit.1).1
      rw [Multiset.prod_cons, ← Ideal.span_singleton_mul_span_singleton, map_mul,
        idealRowHom_prime _ _ hg, ih hsplit.2 htail]
      simp only [map_mul]
      congr 1
      exact canonicalSextic_four_eq_fixed_two (Ideal.span {z}) hg z rfl hprimary
  rw [h, OAI.QuadraticGaussRay.fixed_two_mk_eq_residue_lift, cubic_index_lift _ ho, map_pow,
    CubicRamified.cubicValue_omega_two, map_pow]

theorem actual_lambda_label (p : O) (hp : lambda ^ 2 ∣ p - 1)
    (hSp : Supported (Ideal.span {p})) :
    idealRowHom (lambda ^ 3) (Ideal.span {p}) = (lambdaQuadraticTable (residue p) : ℂ) := by
  rw [show (lambda : O) ^ 3 = lambda * (lambda * lambda) by ring,
    idealRowHom_argument_mul, idealRowHom_argument_mul]
  rw [show idealRowHom lambda (Ideal.span {p}) *
      (idealRowHom lambda (Ideal.span {p}) * idealRowHom lambda (Ideal.span {p})) =
      idealRowHom lambda (Ideal.span {p}) ^ 3 by ring, idealRowHom_lambda_cube p hp hSp]
  rfl

private noncomputable def normFour : O →* ℂ :=
  OAI.InitialMeanSquare.normCharacter (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))

private theorem actual_norm_label_prime (p : O) (hp : Prime p)
    (hSp : Supported (Ideal.span {p})) : idealRowHom (-1) (Ideal.span {p}) = normFour p := by
  classical
  let P : Ideal O := Ideal.span {p}
  let : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  obtain ⟨hg, hc⟩ := supported_prime_data p hp hSp
  have hs : idealRowHom (-1) P ^ 2 = 1 := by
    rw [pow_two, ← idealRowHom_argument_mul, neg_mul_neg, one_mul, idealRowHom_one_supported P hSp]
  change idealRowHom (-1) P = normFour p
  calc
    _ = idealRowHom (-1) P ^ 3 := by rw [pow_succ, hs, one_mul]
    _ = _ := by
      rw [idealRowHom_prime _ _ hg, ← MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0),
        actualSextic_cube_quadratic, map_neg, map_one]
      change ((quadraticChar (O ⧸ P) (-1) : ℤ) : ℂ) = ((ZMod.χ₄ (Ideal.absNorm P) : ℤ) : ℂ)
      rw [quadraticChar_neg_one hc]
      have hCard : Ideal.absNorm P = Fintype.card (O ⧸ P) := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [hCard]

theorem actual_norm_label (p : O) (hp : lambda ^ 2 ∣ p - 1)
    (hSp : Supported (Ideal.span {p})) :
    idealRowHom (-1) (Ideal.span {p}) = (normParity (residue p) : ℂ) := by
  have hp0 : p ≠ 0 := fun h => hSp.1 (by simp [h])
  have ho := supported_residue_odd p hSp
  have h : idealRowHom (-1) (Ideal.span {p}) = normFour p := by
    obtain ⟨s, hs, hprime⟩ := exists_primary_prime_factorization p hp0 hp
    rw [← hs] at hSp ⊢
    clear hs hp hp0 ho p
    induction s using Multiset.induction_on with
    | empty => simp only [Multiset.prod_zero, Ideal.span_singleton_one, ← Ideal.one_eq_top, map_one]
    | @cons z s ih =>
      have hz := (hprime z (Multiset.mem_cons_self _ _)).1
      have htail : ∀ w ∈ s, Prime w ∧ lambda ^ 2 ∣ w - 1 :=
        fun w hw => hprime w (Multiset.mem_cons_of_mem hw)
      have hsplit : Supported (Ideal.span {z}) ∧ Supported (Ideal.span {s.prod}) := by
        simpa only [Multiset.prod_cons, ← Ideal.span_singleton_mul_span_singleton, supported_mul_iff] using hSp
      rw [Multiset.prod_cons, ← Ideal.span_singleton_mul_span_singleton, map_mul,
        actual_norm_label_prime z hz hsplit.1, ih hsplit.2 htail, map_mul]
  rw [h]
  change ((ZMod.χ₄ (Ideal.absNorm (Ideal.span {p})) : ℤ) : ℂ) = _
  have hNorm : ((Ideal.absNorm (Ideal.span {p}) : ℕ) : ZMod 4) =
      (residue p).1 ^ 2 - (residue p).1 * (residue p).2 + (residue p).2 ^ 2 := by
    rw [← qNat_eq_absNorm_span, ← Int.cast_natCast]
    change (((ShortDraftLatticeCount.q (coords p)).toNat : ℤ) : ZMod 4) = _
    rw [Int.toNat_of_nonneg (ShortDraftLatticeCount.qO_nonneg p)]
    simp only [ShortDraftLatticeCount.q, residue, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
  rw [hNorm]
  have hParity : ∀ r : Coord, odd r → ZMod.χ₄ (r.1 ^ 2 - r.1 * r.2 + r.2 ^ 2) = normParity r := by decide
  exact_mod_cast hParity (residue p) ho

noncomputable def rayShift (j : Fin 3) (e f : Fin 2) : O :=
  (4 : O) ^ j.val * (-1 : O) ^ e.val * (lambda ^ 3) ^ f.val

noncomputable def raySelectorCoeff (r : Coord) (j : Fin 3) (e f : Fin 2) : ℂ :=
  (((eisEmbedding omega) ^ (cubicIndex r).val)⁻¹) ^ j.val *
    (normParity r : ℂ) ^ e.val * (lambdaQuadraticTable r : ℂ) ^ f.val

theorem actual_rowHom_residue_selector (p : O) (hp : lambda ^ 2 ∣ p - 1)
    (hSp : Supported (Ideal.span {p})) (c : O) (r : Coord) (hr : odd r) :
    (if residue p = r then (1 : ℂ) else 0) * idealRowHom c (Ideal.span {p}) =
      (∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2,
        raySelectorCoeff r j e f * idealRowHom (c * rayShift j e f) (Ideal.span {p})) / 12 := by
  classical
  let φ : O →* ℂ :=
    { toFun := fun c' => idealRowHom c' (Ideal.span {p})
      map_one' := idealRowHom_one_supported _ hSp
      map_mul' := fun x y => idealRowHom_argument_mul x y _ }
  let ζ := eisEmbedding omega
  have hζ : IsPrimitiveRoot ζ 3 := omega_primitive.map_of_injective eisEmbedding_injective
  have hA : φ (4 : O) = ζ ^ (cubicIndex (residue p)).val := actual_cubic_label p hp hSp
  have hB : φ (-1 : O) = (normParity (residue p) : ℂ) := actual_norm_label p hp hSp
  have hC : φ (lambda ^ 3) = (lambdaQuadraticTable (residue p) : ℂ) := actual_lambda_label p hp hSp
  let A (j : Fin 3) := (φ (4 : O) * (ζ ^ (cubicIndex r).val)⁻¹) ^ j.val
  let B (e : Fin 2) := (φ (-1 : O) * (normParity r : ℂ)) ^ e.val
  let C (f : Fin 2) := (φ (lambda ^ 3) * (lambdaQuadraticTable r : ℂ)) ^ f.val
  have hSign (x : ℂ) : (∑ n : Fin 2, x ^ n.val) = 1 + x := by
    rw [Fin.sum_univ_two]
    have h0 : (0 : Fin 2).val = 0 := rfl
    have h1 : (1 : Fin 2).val = 1 := rfl
    simp only [h0, h1, pow_zero, pow_one]
  have hSelect : (if residue p = r then (1 : ℂ) else 0) =
      (∑ j, A j) * (∑ e, B e) * (∑ f, C f) / 12 := by
    have h := residue_indicator ζ hζ (residue p) r (supported_residue_odd p hSp) hr
    dsimp only [A, B, C]
    rw [hA, hB, hC, hSign, hSign]
    exact h
  change _ * φ c = (∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2,
    raySelectorCoeff r j e f * φ (c * rayShift j e f)) / 12
  rw [hSelect, div_mul_eq_mul_div]
  congr 1
  calc
    _ = φ c * ((∑ j, A j) * (∑ e, B e) * (∑ f, C f)) := mul_comm ..
    _ = ∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, φ c * (A j * B e * C f) := by
      simp only [Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => ?_)))
      dsimp only [A, B, C, rayShift, raySelectorCoeff, ζ]
      simp only [map_mul φ, map_pow φ, mul_pow]
      ring

theorem rayShift_ne_zero (j : Fin 3) (e f : Fin 2) : rayShift j e f ≠ 0 := by
  have hLam : lambda ≠ 0 := sub_ne_zero.mpr (omega_primitive.ne_one (by decide))
  unfold rayShift
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ (pow_ne_zero _ hLam))

theorem norm_raySelectorCoeff (r : Coord) (hr : odd r) (j : Fin 3) (e f : Fin 2) :
    ‖raySelectorCoeff r j e f‖ = 1 := by
  have hζ := omega_primitive.map_of_injective eisEmbedding_injective
  have hzn := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by decide : (3 : ℕ) ≠ 0)
  have hBn := Complex.norm_eq_one_of_pow_eq_one (normParity_sq r) (by decide : (2 : ℕ) ≠ 0)
  have hCn := Complex.norm_eq_one_of_pow_eq_one (lambdaTable_sq r hr) (by decide : (2 : ℕ) ≠ 0)
  simp only [raySelectorCoeff, norm_mul, norm_pow, norm_inv, hzn, hBn, hCn, one_pow, inv_one, mul_one]

#print axioms ray_labels_separate
#print axioms residue_indicator
#print axioms actual_cubic_label
#print axioms actual_lambda_label
#print axioms actual_norm_label
#print axioms actual_rowHom_residue_selector
#print axioms rayShift_ne_zero
#print axioms norm_raySelectorCoeff

end GoldbachModFourSixthRaySelector
