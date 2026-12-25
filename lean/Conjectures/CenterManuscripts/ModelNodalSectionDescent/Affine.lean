import Mathlib
import Conjectures.CenterManuscripts.ModelNodalSectionDescent.Numerator
import Conjectures.Erdos.MerelAllDimensions.M030

/- Minimal denominator descent. At a putative pole of the numerator
coefficients, the entire fibre forces more roots, counted with
multiplicity, than the degree in the second variable permits. -/

open MvPolynomial IntermediateField Curve WithZero

noncomputable section
namespace Nodal

variable {L M : Type} [Field L] [Field M] [Algebra L M]
variable {y z h : M} {a b : L} {n : ℕ}

lemma eval_pair_fibre {P : Place L M}
    (py : P ∈ fibre L y a) (pz : P ∈ fibre L z b) (p : MvPolynomial (Fin 2) L) :
    P ∈ fibre L (aeval ![y,z] p) (aeval ![a,b] p) := by
  rw [aeval_eq_eval]
  exact Place.aeval_mem_fibre (Fin.forall_fin_two.mpr ⟨py,pz⟩) _

lemma vert_fibre {P : Place L M} (pz : P ∈ fibre L z b) (q : Polynomial L) :
    P ∈ fibre L (Polynomial.aeval z q) (q.eval b) := by
  have hq := eval_pair_fibre pz pz (plane (vert q))
  rwa [vert_eval,vert_eval,Polynomial.coe_aeval_eq_eval] at hq

lemma val_le {P : Place L M} (py : P ∈ fibre L y a) (pz : P ∈ fibre L z b)
    (ph : P.1 h ≤ 1) (p : Polynomial (Polynomial L)) (d : Polynomial L)
    (ha : d.eval a = 0) (he : aeval ![y,z] (plane p) = Polynomial.aeval y d * h) :
    P.1 (Polynomial.aeval z (onLine p a)) ≤ P.1 (y - algebraMap L M a) := by
  obtain ⟨r,hr⟩ := line_factor p a
  obtain ⟨d',hd'⟩ := Polynomial.dvd_iff_isRoot.mpr (show d.IsRoot a from ha)
  have eq := congrArg (fun f => aeval ![y,z] (plane f)) hr
  rw [plane,plane,map_sub,map_mul,map_sub,map_mul,vert_eval,he,hd',
    Polynomial.aeval_mul,Conjectures.CenterManuscripts.ModelProjectionEquation.bv_aeval
      (Polynomial.C _),Polynomial.map_C,Polynomial.aeval_C,Algebra.algebraMap_self,
      RingHom.id_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
      Polynomial.aeval_sub,Polynomial.aeval_X,Polynomial.aeval_C] at eq
  have hv : Polynomial.aeval z (onLine p a) =
      (y - algebraMap L M a) *
      (Polynomial.aeval y d' * h - aeval ![y,z] (plane r)) := by
    rw [mul_sub,← mul_assoc]
    linear_combination -eq
  rw [hv,map_mul]
  apply mul_le_of_le_one_right zero_le
  refine P.1.map_sub_le ?_ (fibre.valuation_le_one (eval_pair_fibre py pz _))
  rw [map_mul]
  exact mul_le_one' (P.valuation_aeval_le_one (fibre.valuation_le_one py) d') ph

lemma root_bound {P : Place L M} (py : P ∈ fibre L y a) (pz : P ∈ fibre L z b)
    (q : Polynomial L) (hq : q ≠ 0)
    (le : P.1 (Polynomial.aeval z q) ≤ P.1 (y - algebraMap L M a))
    (imm : P.ord (y - algebraMap L M a) ≠ 1 → P.ord (z - algebraMap L M b) = 1) :
    q.IsRoot b ∧ P.ord (y - algebraMap L M a) ≤ (q.rootMultiplicity b : ℤ) := by
  have root : q.IsRoot b :=
    (P.valuation_lt_one_iff_of_mem_fibre (vert_fibre pz q)).mp (le.trans_lt py)
  refine ⟨root,?_⟩
  by_cases h1 : P.ord (y - algebraMap L M a) = 1
  · rw [h1]
    exact_mod_cast (Polynomial.rootMultiplicity_pos hq).mpr root
  obtain ⟨u,hu,hu'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq b
  have unit := fibre.valuation_eq_one (vert_fibre pz u)
    (fun eq => hu' (Polynomial.dvd_iff_isRoot.mpr eq))
  have hle : exp (-(q.rootMultiplicity b : ℤ)) ≤ P.1 (y - algebraMap L M a) := by
    calc
      _ = P.1 (Polynomial.aeval z ((Polynomial.X - Polynomial.C b) ^ q.rootMultiplicity b * u)) := by
        rw [Polynomial.aeval_mul,map_pow,Polynomial.aeval_sub,Polynomial.aeval_X,
          Polynomial.aeval_C,map_mul,map_pow,unit,mul_one,
          P.valuation_eq_exp_neg_one_of_ord_eq_one (imm h1),← exp_nsmul]
        simp
      _ = P.1 (Polynomial.aeval z q) := by rw [← hu]
      _ ≤ _ := le
  have hne : y - algebraMap L M a ≠ 0 :=
    P.1.ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le exp_pos hle))
  rwa [P.valuation_eq_exp_neg_ord hne,exp_le_exp,neg_le_neg_iff] at hle

lemma count_on_line {I : Type} (s : Finset I) (v : I → L) (r : I → ℤ)
    (q : Polynomial L) (hq : q ≠ 0)
    (bound : ∀ i ∈ s, q.IsRoot (v i) ∧ r i ≤ (q.rootMultiplicity (v i) : ℤ))
    (dbl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i = v j → r i = 1 ∧ q.derivative.IsRoot (v i))
    (two : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → v i = v j → v i = v k → k = i ∨ k = j) :
    ∑ i ∈ s, r i ≤ (q.natDegree : ℤ) := by
  classical
  have maps (i) (hi : i ∈ s) : v i ∈ q.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr (bound i hi).1)
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ b ∈ q.roots.toFinset, (q.rootMultiplicity b : ℤ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      let t := s.filter (fun i => v i = b)
      change ∑ i ∈ t, r i ≤ _
      by_cases h : t.Nonempty
      · obtain ⟨i,hi⟩ := h
        obtain ⟨hsi,ei⟩ := Finset.mem_filter.mp hi
        by_cases hj : ∃ j ∈ t, i ≠ j
        · obtain ⟨j,hj,hn⟩ := hj
          obtain ⟨hsj,ej⟩ := Finset.mem_filter.mp hj
          have eq : t = {i,j} := by
            ext k
            simp only [Finset.mem_insert,Finset.mem_singleton]
            constructor
            · intro hk
              obtain ⟨hsk,ek⟩ := Finset.mem_filter.mp hk
              exact two i hsi j hsj k hsk hn (ei.trans ej.symm) (ei.trans ek.symm)
            · rintro (rfl | rfl)
              · exact hi
              · exact hj
          obtain ⟨ri,der⟩ := dbl i hsi j hsj hn (ei.trans ej.symm)
          have rj := (dbl j hsj i hsi hn.symm (ej.trans ei.symm)).1
          have hm := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hq).mpr
            ⟨(bound i hsi).1,der⟩
          rw [eq,Finset.sum_pair hn,ri,rj,← ei]
          omega
        · have eq : t = {i} := by
            ext j
            rw [Finset.mem_singleton]
            exact ⟨fun hj' => (not_ne_iff.mp (fun neq => hj ⟨j,hj',neq⟩)).symm,
              fun e => e.symm ▸ hi⟩
          rw [eq,Finset.sum_singleton,← ei]
          exact (bound i hsi).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
        exact Int.natCast_nonneg _
    _ ≤ _ := by
      simp_rw [← Polynomial.count_roots]
      rw [← Nat.cast_sum,Multiset.toFinset_sum_count_eq]
      exact_mod_cast Polynomial.card_roots' q

variable [IsAlgClosed L] [IsFunctionField L M]

set_option maxHeartbeats 1000000 in
theorem affine (hy : Transcendental L y) (hn : Module.finrank L⟮y⟯ M = n)
    (top : L⟮y,z⟯ = ⊤)
    (reg : ∀ P : Place L M, P.1 y ≤ 1 → P.1 z ≤ 1 ∧ P.1 h ≤ 1)
    (imm : ∀ a b : L, ∀ P ∈ fibre L y a, P ∈ fibre L z b →
      P.ord (y - algebraMap L M a) ≠ 1 → P.ord (z - algebraMap L M b) = 1)
    (nodes : ∀ a b : L, ∀ P Q : Place L M, P ≠ Q →
      P ∈ fibre L y a → P ∈ fibre L z b → Q ∈ fibre L y a → Q ∈ fibre L z b →
      ∀ (p : MvPolynomial (Fin 2) L) (d : Polynomial L), d.eval a = 0 →
      aeval ![y,z] p = Polynomial.aeval y d * h →
      P.ord (y - algebraMap L M a) = 1 ∧ aeval ![a,b] (pderiv 1 p) = 0)
    (two : ∀ a b : L, ∀ P Q R : Place L M, P ≠ Q →
      P ∈ fibre L y a → P ∈ fibre L z b → Q ∈ fibre L y a → Q ∈ fibre L z b →
      R ∈ fibre L y a → R ∈ fibre L z b → R = P ∨ R = Q) :
    ∃ p : MvPolynomial (Fin 2) L, p.degreeOf 1 < n ∧ aeval ![y,z] p = h := by
  classical
  have := Curve.finiteDimensional_adjoin hy
  apply clear_roots hy hn top
  intro p d a hp ha he
  by_contra hq
  let D := (Curve.div L (y - algebraMap L M a))⁺
  have pos (P : Place L M) (hP : P ∈ D.support) :
      0 < P.ord (y - algebraMap L M a) := by
    have hne := Finsupp.mem_support_iff.mp hP
    simp only [D,posPart_def,Finsupp.sup_apply,Finsupp.zero_apply,Curve.div_apply] at hne
    omega
  have order (P : Place L M) (hP : P ∈ D.support) :
      D P = P.ord (y - algebraMap L M a) := by
    simp only [D,posPart_def,Finsupp.sup_apply,Finsupp.zero_apply,Curve.div_apply,
      sup_eq_left.mpr (pos P hP).le]
  have fy (P : Place L M) (hP : P ∈ D.support) : P ∈ fibre L y a :=
    P.valuation_lt_one_of_ord_pos (pos P hP)
  have fz (P : Place L M) (hP : P ∈ D.support) : P ∈ fibre L z (P.value z) :=
    P.mem_fibre_value P.deg_eq_one (reg P (fibre.valuation_le_one (fy P hP))).1
  have total : ∑ P ∈ D.support, D P = (n : ℤ) := by
    have hdeg : D.deg = (n : ℤ) := by
      dsimp only [D]; rw [deg_posPart_div_sub_algebraMap,hn]
    simpa only [Divisor.deg_eq_sum,Place.deg_eq_one,Nat.cast_one,mul_one] using hdeg
  have low : ∑ P ∈ D.support, D P ≤ ((onLine p a).natDegree : ℤ) := by
    refine count_on_line D.support (fun P => P.value z) D (onLine p a) hq ?_ ?_ ?_
    · intro P hP
      rw [order P hP]
      exact root_bound (fy P hP) (fz P hP) _ hq
        (val_le (fy P hP) (fz P hP) (reg P (fibre.valuation_le_one (fy P hP))).2 p d ha he)
        (imm _ _ _ (fy P hP) (fz P hP))
    · intro P hP Q hQ hn eq
      have hz : Q ∈ fibre L z (P.value z) := eq.symm ▸ fz Q hQ
      obtain ⟨ord,der⟩ := nodes a (P.value z) P Q hn (fy P hP) (fz P hP) (fy Q hQ)
        hz (plane p) d ha he
      exact ⟨(order P hP).trans ord, (line_deriv p a (P.value z)).symm.trans der⟩
    · intro P hP Q hQ R hR hne eQ eR
      exact two a (P.value z) P Q R hne (fy P hP) (fz P hP) (fy Q hQ)
        (eQ.symm ▸ fz Q hQ) (fy R hR) (eR.symm ▸ fz R hR)
  have upper : (onLine p a).natDegree < n := lt_of_le_of_lt Polynomial.natDegree_map_le hp
  omega

end Nodal
