import Mathlib
import Conjectures.CenterManuscripts.NodeIncidenceAlgebra.GenericPolyDescent

theorem Conjectures.CenterManuscripts.NodeIncidenceAlgebra : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let S := fun w => {u : K × K | ev w u = 0 ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly w)) = 0}; let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; let target := fun l B n (e : Bool) w => absq w ∧ (poly w).totalDegree = n ∧ ∃ p q, iso l w p q ∧ (e = true → (∀ u, ¬ bad w u) → balanced l w p q B); ∀ l (B : List (ℚ × ℚ)) (e : Bool), one l → B.Nodup → (∀ u ∈ B, u ∈ Z l) → (e = false → B = []) → (e = true → ∀ u, ¬ bad l u) → let n := (poly l).totalDegree + B.length; let N := n*(n-3)/2; let G := target l B n e; (N = 0 ∧ ∃ w, G w ∧ S w = ∅) ∨ (2 ≤ N ∧ ∃ m : ℕ, let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∃ (b : R) (T : Finset (MvPolynomial (Fin 2) R)), let J := Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set (MvPolynomial (Fin 2) R))); let D := MvPolynomial (Fin 2) F ⧸ J; let K := AlgebraicClosure ℚ; let V := fun x : Fin m → ℚ => {u : K × K | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (MvPolynomial.eval x) f) = 0}; b ≠ 0 ∧ IsDomain D ∧ FiniteDimensional F D ∧ Module.finrank F D = N ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 → ∃ w, G w ∧ S w = V x)) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso S X balanced target
    l B e hl hB_nd hB_mem he0 he1 n N G
  have hd3 : 3 ≤ (poly l).totalDegree :=
    Conjectures.CenterManuscripts.NodeAlg.three_le_totalDegree_of_one hl
  by_cases hn3 : n = 3
  · left
    have hN0 : N = 0 := by change n * (n - 3) / 2 = 0; rw [hn3]
    have hBl : B.length = 0 := by change (poly l).totalDegree + B.length = 3 at hn3; omega
    have hB_nil : B = [] := List.eq_nil_of_length_eq_zero hBl
    have hd_eq : (poly l).totalDegree = 3 := by
      change (poly l).totalDegree + B.length = 3 at hn3; omega
    refine ⟨hN0, l, ⟨hl.1, by rw [hd_eq, hn3], ?_⟩, ?_⟩
    · let p : M := ([(1, 0, 0)], [(1, 1, 0)], [(1, 0, 1)])
      have hpoly1 : poly [(1, 0, 0)] = 1 := by simp [poly]
      have hpolyX0 : poly [(1, 1, 0)] = MvPolynomial.X 0 := by simp [poly]
      have hpolyX1 : poly [(1, 0, 1)] = MvPolynomial.X 1 := by simp [poly]
      have hev1 : ∀ u : K × K, ev [(1, 0, 0)] u = 1 := fun u => by simp [ev, hpoly1]
      have hact_id : ∀ u : K × K, act p u = u := fun u => by
        simp [act, p, ev, hpoly1, hpolyX0, hpolyX1]
      have hU_ne : (U l p).Nonempty := by
        have hK_deg : 1 ≤ (MvPolynomial.map (Int.castRingHom K) (poly l)).degreeOf 1 := by
          have hdQ := Conjectures.CenterManuscripts.NodeAlg.degreeOf_one_ne_zero_of_one hl
          change 1 ≤ (Conjectures.CenterManuscripts.NodeAlg.polyK l).degreeOf 1
          rw [Conjectures.CenterManuscripts.NodeAlg.polyK_eq_map_polyQ,
            Conjectures.CenterManuscripts.NodeAlg.degreeOf_map_eq_of_injective (algebraMap ℚ K).injective]
          omega
        obtain ⟨u0, hu0⟩ : ∃ x : K,
            ∃ qx : Polynomial K, qx = (MvPolynomial.map (Int.castRingHom K) (poly l)).eval₂Hom
              Polynomial.C ![Polynomial.C x, Polynomial.X] ∧ 0 < qx.natDegree := by
          let f := MvPolynomial.map (Int.castRingHom K) (poly l)
          let k := f.degreeOf 1
          have hk_pos : 1 ≤ k := hK_deg
          obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup f.support
            (MvPolynomial.support_nonempty.mpr hl.1.ne_zero) (fun t => t 1)
          have hmk : m 1 = k := hm_eq.symm.trans (MvPolynomial.degreeOf_eq_sup 1 f).symm
          let c_poly : Polynomial K :=
            ∑ t ∈ f.support.filter (fun t => t 1 = k), Polynomial.C (f.coeff t) * Polynomial.X ^ t 0
          have hc_ne : c_poly ≠ 0 := fun h0 => by
            have hcm := congrArg (fun r : Polynomial K => r.coeff (m 0)) h0
            dsimp only [c_poly] at hcm
            rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcm
            simp only [Polynomial.lcoeff_apply] at hcm
            rw [Finset.sum_eq_single m (fun t ht hne => by
              have ht1 := (Finset.mem_filter.mp ht).2
              have ht0 : t 0 ≠ m 0 := fun h => hne (Finsupp.ext fun i => by fin_cases i <;> dsimp <;> omega)
              simp [Polynomial.coeff_C_mul_X_pow, ht0.symm])
              (fun hn => (hn (Finset.mem_filter.mpr ⟨hm, hmk⟩)).elim)] at hcm
            simp [Polynomial.coeff_C_mul_X_pow] at hcm
            exact (MvPolynomial.mem_support_iff.mp hm) hcm
          obtain ⟨x, hx⟩ : ∃ x : K, Polynomial.eval x c_poly ≠ 0 := by
            by_contra hall; push Not at hall
            have hsub : (Set.univ : Set K) ⊆ (c_poly.roots.toFinset : Set K) := fun x _ =>
              Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc_ne).mpr (hall x))
            exact Set.infinite_univ ((c_poly.roots.toFinset.finite_toSet).subset hsub)
          refine ⟨x, _, rfl, ?_⟩
          refine lt_of_lt_of_le (by omega : 0 < k) (Polynomial.le_natDegree_of_ne_zero ?_)
          change ((MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X]) f).coeff k ≠ 0
          rw [MvPolynomial.as_sum f, map_sum, ← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply]
          have heq_c : (∑ t ∈ f.support, (MvPolynomial.eval₂Hom Polynomial.C
              ![Polynomial.C x, Polynomial.X] (MvPolynomial.monomial t (f.coeff t))).coeff k) =
              Polynomial.eval x c_poly := by
            dsimp only [c_poly]; rw [← Polynomial.coe_evalRingHom x, map_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_pow, ← map_mul,
              Polynomial.coeff_C_mul_X_pow]
            by_cases ht1 : t 1 = k
            · simp [ht1, ← map_pow, Polynomial.coeff_C_mul_X_pow]
            · rw [if_neg ht1, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm ht1)]
          rw [heq_c]; exact hx
        obtain ⟨qx, hqx_eq, hqx_pos⟩ := hu0
        obtain ⟨y, hy⟩ := IsAlgClosed.exists_root qx (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hqx_pos))
        refine ⟨(u0, y), ?_, by rw [show p.1 = [(1, 0, 0)] from rfl, hev1]; exact one_ne_zero⟩
        change MvPolynomial.aeval ![u0, y] (poly l) = 0
        have hev_eq : MvPolynomial.aeval ![u0, y] (poly l) = Polynomial.eval y qx := by
          rw [hqx_eq, show MvPolynomial.aeval ![u0, y] (poly l) =
            MvPolynomial.aeval ![u0, y] (MvPolynomial.map (Int.castRingHom K) (poly l)) by
              rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
              congr 1]
          rw [MvPolynomial.as_sum (MvPolynomial.map (Int.castRingHom K) (poly l)), map_sum, map_sum,
            ← Polynomial.coe_evalRingHom y, map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp [MvPolynomial.eval₂Hom_monomial, MvPolynomial.aeval_monomial,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        rw [hev_eq]; exact hy
      refine ⟨p, p, ⟨hU_ne, hU_ne, fun u hu => ⟨by rwa [hact_id], by rw [hact_id, hact_id]⟩,
        fun u hu => ⟨by rwa [hact_id], by rw [hact_id, hact_id]⟩⟩, fun _ _ => ?_⟩
      subst hB_nil
      refine ⟨(fun _ h => by cases h), ?_⟩
      have heq_set : {u : ℚ × ℚ | u ∈ X l p ∧ u ∉ ([] : List (ℚ × ℚ))} = X l p := by ext u; simp
      rw [heq_set]
    · ext u; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu0, hud⟩
      exact hl.2.2 (Conjectures.CenterManuscripts.NodeAlg.cubic_sing_imp_par hl.1 hd_eq ⟨u, hu0, hud⟩)
  · right
    have hn4 : 4 ≤ n := by omega
    have hN2 : 2 ≤ N := by
      change 2 ≤ n * (n - 3) / 2
      have : 4 ≤ n * (n - 3) := by
        calc 4 = 4 * 1 := by norm_num
          _ ≤ n * (n - 3) := Nat.mul_le_mul hn4 (by omega)
      omega
    obtain ⟨m, b, g, hb, _, hdom, hfd, hfin, _, _, _, hsp⟩ :=
      Conjectures.CenterManuscripts.NodeAlg.node_projection_main hl hB_nd hB_mem he0 he1 hn4
    let R := MvPolynomial (Fin m) ℚ
    let T : Finset (MvPolynomial (Fin 2) R) :=
      insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g))
    refine ⟨hN2, m, b, T, hb, hdom, hfd, hfin, fun x hx => ?_⟩
    obtain ⟨w, hw, c, hc_ne, hgw⟩ := hsp x hx
    refine ⟨w, hw, ?_⟩
    ext u
    have hev_eq : ∀ f : MvPolynomial (Fin 2) R,
        MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (MvPolynomial.eval x) f) =
          MvPolynomial.aeval ![u.1, u.2]
            (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) f)) := fun f => by
      simp [MvPolynomial.aeval_map_algebraMap]
    have hev_Z : ∀ f : MvPolynomial (Fin 2) ℤ,
        MvPolynomial.aeval ![u.1, u.2] f =
          MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom K) f) := fun f => by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1
    have hpd_map (i : Fin 2) :
        MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) (MvPolynomial.pderiv i g)) =
          MvPolynomial.C c * MvPolynomial.pderiv i (MvPolynomial.map (Int.castRingHom K) (poly w)) := by
      rw [← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, hgw, Derivation.leibniz,
        MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]; rfl
    simp only [S, ev, Set.mem_setOf_eq, T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, hd⟩ f (hf | ⟨i, hf⟩)
      · rw [hf, hev_eq g, hgw, map_mul, MvPolynomial.aeval_C]
        change (algebraMap K K) c * MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom K) (poly w)) = 0
        rw [← hev_Z (poly w), h0, mul_zero]
      · rw [← hf, hev_eq (MvPolynomial.pderiv i g), hpd_map i, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.pderiv_map, ← hev_Z (MvPolynomial.pderiv i (poly w)), hd i, mul_zero]
    · intro hall
      refine ⟨?_, fun i => ?_⟩
      · have h0 := hall g (Or.inl rfl)
        rw [hev_eq g, hgw, map_mul, MvPolynomial.aeval_C] at h0
        have h0' := (mul_eq_zero.mp h0).resolve_left hc_ne
        rw [hev_Z (poly w)]; exact h0'
      · have hi := hall (MvPolynomial.pderiv i g) (Or.inr ⟨i, rfl⟩)
        rw [hev_eq (MvPolynomial.pderiv i g), hpd_map i, map_mul, MvPolynomial.aeval_C] at hi
        have hi' := (mul_eq_zero.mp hi).resolve_left hc_ne
        rw [hev_Z (MvPolynomial.pderiv i (poly w)), ← MvPolynomial.pderiv_map]; exact hi'
