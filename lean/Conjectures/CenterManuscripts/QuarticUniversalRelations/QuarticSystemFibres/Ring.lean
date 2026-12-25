import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Lam

/-! The subring A' of Bl and the ring hom pi : A' -> Q. -/

open Polynomial

namespace QSF
noncomputable section

variable (m : ℕ) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))

/-- the defining conditions of A' -/
def good (b : Bl m) : Prop :=
  ∃ γ : ℚ, ∃ a e : ℚ[X], a.natDegree < dd m ∧ e.natDegree < dd m ∧
    rho m b = mk4 m (C γ + JJ ℚ m ^ 2 * a + JJ ℚ m ^ 3 * e) ∧
    (∀ h ∈ H, lam m h a = 0) ∧ 8 * e.coeff 0 + 4 * a.coeff 0 = 73 * a.coeff 1

variable {m}

lemma natDeg_add_lt {a b : ℚ[X]} (ha : a.natDegree < dd m) (hb : b.natDegree < dd m) :
    (a + b).natDegree < dd m :=
  lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ha hb)

lemma natDeg_C_mul_lt {a : ℚ[X]} (c : ℚ) (ha : a.natDegree < dd m) :
    (C c * a).natDegree < dd m :=
  (natDegree_C_mul_le _ _).trans_lt ha

lemma good_add {b b' : Bl m} (h1 : good m H b) (h2 : good m H b') : good m H (b + b') := by
  obtain ⟨γ, a, e, ha, he, hr, hl, hc⟩ := h1
  obtain ⟨γ', a', e', ha', he', hr', hl', hc'⟩ := h2
  refine ⟨γ + γ', a + a', e + e', natDeg_add_lt ha ha', natDeg_add_lt he he', ?_, ?_, ?_⟩
  · rw [map_add, hr, hr', ← map_add, C_add]
    congr 1
    ring
  · intro h hh
    rw [lam_add, hl h hh, hl' h hh, add_zero]
  · simp only [coeff_add]
    linear_combination hc + hc'

lemma good_mul {b b' : Bl m} (h1 : good m H b) (h2 : good m H b') : good m H (b * b') := by
  obtain ⟨γ, a, e, ha, he, hr, hl, hc⟩ := h1
  obtain ⟨γ', a', e', ha', he', hr', hl', hc'⟩ := h2
  refine ⟨γ * γ', C γ * a' + C γ' * a, C γ * e' + C γ' * e,
    natDeg_add_lt (natDeg_C_mul_lt _ ha') (natDeg_C_mul_lt _ ha),
    natDeg_add_lt (natDeg_C_mul_lt _ he') (natDeg_C_mul_lt _ he), ?_, ?_, ?_⟩
  · rw [map_mul, hr, hr', ← map_mul, mk4_eq_iff, C_mul]
    exact ⟨a * a' + JJ ℚ m * (a * e' + e * a') + JJ ℚ m ^ 2 * (e * e'), by ring⟩
  · intro h hh
    rw [lam_add, lam_C_mul, lam_C_mul, hl h hh, hl' h hh]
    ring
  · simp only [coeff_add, coeff_C_mul]
    linear_combination γ * hc' + γ' * hc

lemma good_neg {b : Bl m} (h1 : good m H b) : good m H (-b) := by
  obtain ⟨γ, a, e, ha, he, hr, hl, hc⟩ := h1
  refine ⟨-γ, -a, -e, by rwa [natDegree_neg], by rwa [natDegree_neg], ?_, ?_, ?_⟩
  · rw [map_neg, hr, ← map_neg, C_neg]
    congr 1
    ring
  · intro h hh
    rw [lam_neg, hl h hh, neg_zero]
  · simp only [coeff_neg]
    linear_combination -hc

lemma good_const (γ : ℚ) {b : Bl m} (hr : rho m b = mk4 m (C γ)) : good m H b := by
  refine ⟨γ, 0, 0, by simp [dd_pos], by simp [dd_pos], ?_, fun h _ => lam_zero m h, by simp⟩
  rw [hr]
  simp

lemma good_one : good m H 1 := good_const H 1 (by rw [map_one, C_1, map_one])

lemma good_zero : good m H 0 := good_const H 0 (by rw [map_zero, C_0, map_zero])

variable (m)

/-- the subring A' -/
def Ap : Subring (Bl m) :=
  { carrier := {b | good m H b}, mul_mem' := good_mul H, one_mem' := good_one H,
    zero_mem' := good_zero H, neg_mem' := good_neg H, add_mem' := good_add H }

lemma mem_Ap (b : Bl m) : b ∈ Ap m H ↔ good m H b := Iff.rfl

/-- the constant digit -/
def piQ (b : Bl m) : ℚ :=
  ((Classical.choose (Ideal.Quotient.mk_surjective (rho m b))) %ₘ JJ ℚ m).coeff 0

variable {m}

lemma piQ_eq (b : Bl m) (γ : ℚ) (p : ℚ[X]) (h : rho m b = mk4 m p) (hd : JJ ℚ m ∣ p - C γ) :
    piQ m b = γ := by
  have hs := Classical.choose_spec (Ideal.Quotient.mk_surjective (rho m b))
  set p0 := Classical.choose (Ideal.Quotient.mk_surjective (rho m b)) with hp0
  have h4 : JJ ℚ m ^ 4 ∣ p0 - p := (mk4_eq_iff m _ _).mp (hs.trans h)
  obtain ⟨r, hr⟩ := h4
  obtain ⟨q, hq⟩ := hd
  have hp : C γ + JJ ℚ m * (q + JJ ℚ m ^ 3 * r) = p0 := by linear_combination -hr - hq
  have hdeg : (C γ).degree < (JJ ℚ m).degree := by
    rw [degree_eq_natDegree (JJ_monic ℚ m).ne_zero, JJ_natDegree]
    exact degree_C_le.trans_lt (by exact_mod_cast dd_pos m)
  have := (div_modByMonic_unique _ _ (JJ_monic ℚ m) ⟨hp, hdeg⟩).2
  unfold piQ
  rw [← hp0, this, coeff_C_zero]

lemma piQ_good {b : Bl m} {γ : ℚ} {a e : ℚ[X]}
    (h : rho m b = mk4 m (C γ + JJ ℚ m ^ 2 * a + JJ ℚ m ^ 3 * e)) : piQ m b = γ :=
  piQ_eq b γ _ h ⟨JJ ℚ m * a + JJ ℚ m ^ 2 * e, by ring⟩

lemma piQ_mul {b b' : Bl m} (h1 : good m H b) (h2 : good m H b') :
    piQ m (b * b') = piQ m b * piQ m b' := by
  obtain ⟨γ, a, e, -, -, hr, -, -⟩ := h1
  obtain ⟨γ', a', e', -, -, hr', -, -⟩ := h2
  rw [piQ_good hr, piQ_good hr']
  refine piQ_eq _ _ _ (by rw [map_mul, hr, hr', ← map_mul]) ⟨?_, ?_⟩
  · exact C γ * (JJ ℚ m * a' + JJ ℚ m ^ 2 * e') +
      (JJ ℚ m * a + JJ ℚ m ^ 2 * e) * (C γ' + JJ ℚ m ^ 2 * a' + JJ ℚ m ^ 3 * e')
  · rw [C_mul]; ring

lemma piQ_add {b b' : Bl m} (h1 : good m H b) (h2 : good m H b') :
    piQ m (b + b') = piQ m b + piQ m b' := by
  obtain ⟨γ, a, e, -, -, hr, -, -⟩ := h1
  obtain ⟨γ', a', e', -, -, hr', -, -⟩ := h2
  rw [piQ_good hr, piQ_good hr']
  refine piQ_eq _ _ _ (by rw [map_add, hr, hr', ← map_add]) ⟨?_, ?_⟩
  · exact JJ ℚ m * (a + a') + JJ ℚ m ^ 2 * (e + e')
  · rw [C_add]; ring

variable (m)

/-- the ring hom pi on A' -/
def piHom : Ap m H →+* ℚ where
  toFun b := piQ m (b : Bl m)
  map_one' := piQ_eq _ 1 (C 1) (by simp) (by simp)
  map_mul' b b' := piQ_mul H b.2 b'.2
  map_zero' := piQ_eq _ 0 (C 0) (by simp) (by simp)
  map_add' b b' := piQ_add H b.2 b'.2

lemma piHom_apply (b : Ap m H) : piHom m H b = piQ m (b : Bl m) := rfl

end
end QSF
