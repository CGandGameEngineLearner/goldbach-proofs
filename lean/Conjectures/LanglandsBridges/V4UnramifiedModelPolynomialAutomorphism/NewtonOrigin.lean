import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.OriginSliceTools
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.NewtonAndSmooth

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Given `f_O : Fin c → O[Fin c ⊕ Fin d]` over a complete DVR `O` with uniformizer `π`,
`f_O(0) = 0`, and `det (jac_{inl} f_O (0)) = u₀ * π^{s₀}` (`u₀ ∈ Oˣ`), for every `α ≥ 2 * s₀ + 2`
and every `u : Fin d → O`, there exists `y : Fin c → O` with `π ^ (α - s₀ - 1) ∣ y j` for all `j`
and `eval (Sum.elim y (fun l => π ^ α * u l)) (f_O i) = 0` for all `i`! -/
theorem newton_solution_near_origin
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {π : O} (hπ : Irreducible π)
    {c d : ℕ} (f_O : Fin c → MvPolynomial (Fin c ⊕ Fin d) O)
    (hf0 : ∀ i, eval (0 : Fin c ⊕ Fin d → O) (f_O i) = 0)
    (J₀ : Matrix (Fin c) (Fin c) O)
    (hJ₀ : ∀ i j, J₀ i j = eval (0 : Fin c ⊕ Fin d → O) (pderiv (Sum.inl j) (f_O i)))
    {s₀ : ℕ} {u₀ : Oˣ} (hdet : J₀.det = u₀.val * π ^ s₀) :
    ∀ (α : ℕ), 2 * s₀ + 2 ≤ α → ∀ (u : Fin d → O),
      ∃ y : Fin c → O,
        (∀ j, π ^ (α - s₀ - 1) ∣ y j) ∧
        (∀ i, eval (Sum.elim y (fun l => π ^ α * u l)) (f_O i) = 0) := by
  classical
  intro α hα u
  let N : ℕ := α - s₀ - 1
  have hN_ge : s₀ + 1 ≤ N := by omega
  have hα_eq : α = N + s₀ + 1 := by omega
  have h2N : N + s₀ + 1 ≤ 2 * N := by omega
  -- Evaluate `f_O i (π^N * w, π^α * u)` as a polynomial in `w : Fin c → O`.
  let sub : MvPolynomial (Fin c ⊕ Fin d) O →ₐ[O] MvPolynomial (Fin c) O :=
    MvPolynomial.aeval (Sum.elim (fun j => C (π ^ N) * X j) (fun l => C (π ^ α * u l)))
  have hsub_ev : ∀ (w : Fin c → O) (p : MvPolynomial (Fin c ⊕ Fin d) O),
      eval w (sub p) = eval (Sum.elim (fun j => π ^ N * w j) (fun l => π ^ α * u l)) p := by
    intro w p
    induction p using MvPolynomial.induction_on with
    | C r => simp [sub]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a z ha =>
      rw [map_mul, map_mul, map_mul, ha]; congr 1
      cases z with
      | inl j => simp [sub]
      | inr l => simp [sub]
  -- Extract linear part + `O(π^{2N})` remainder for each `f_O i`.
  have hdiv_all : ∀ i : Fin c, ∃ rem : MvPolynomial (Fin c) O,
      sub (f_O i) = C (π ^ N) * (∑ j : Fin c, C (J₀ i j) * X j) + C (π ^ (N + s₀ + 1)) * rem := by
    intro i
    let lin : MvPolynomial (Fin c) O := C (π ^ N) * ∑ j : Fin c, C (J₀ i j) * X j
    let q : MvPolynomial (Fin c) O := sub (f_O i) - lin
    have hdvd_q : ∀ μ : Fin c →₀ ℕ, π ^ (N + s₀ + 1) ∣ q.coeff μ := by
      intro μ
      by_cases hdeg0 : μ = 0
      · subst hdeg0
        have hq0 : q.coeff 0 = eval (0 : Fin c → O) (sub (f_O i)) := by
          rw [show q = sub (f_O i) - lin from rfl, coeff_sub]
          have hl0 : lin.coeff 0 = 0 := by
            dsimp only [lin]; rw [coeff_C_mul, coeff_sum]
            exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => by
              rw [coeff_C_mul, coeff_X']; simp [Finsupp.single_ne_zero.symm])
          rw [hl0, sub_zero, show (sub (f_O i)).coeff 0 = constantCoeff (sub (f_O i)) from rfl,
            ← MvPolynomial.eval_zero]
        rw [hq0, hsub_ev]
        have h1 := mv_eval_sub_dvd (f_O i) (0 : Fin c ⊕ Fin d → O)
          (Sum.elim (fun _ => π ^ N * 0) (fun l => π ^ α * u l)) (π ^ α) fun z => by
            cases z with
            | inl j => simp
            | inr l => simp
        rw [hf0 i, sub_zero] at h1
        exact hα_eq ▸ h1
      · by_cases hdeg1 : μ.sum (fun _ e => e) = 1
        · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin c, μ = Finsupp.single j₀ 1 := by
            have hne : μ.support.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]; intro hemp
              exact hdeg0 (Finsupp.support_eq_empty.mp hemp)
            obtain ⟨j₀, hj₀⟩ := hne
            have hpos : 1 ≤ μ j₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)
            have hle : μ j₀ ≤ μ.sum (fun _ e => e) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀
            have h1 : μ j₀ = 1 := by omega
            refine ⟨j₀, Finsupp.ext fun j => ?_⟩
            by_cases hj : j = j₀
            · subst hj; simpa using h1
            · rw [Finsupp.single_eq_of_ne hj]
              by_contra hne0
              have hj_mem : j ∈ μ.support := Finsupp.mem_support_iff.mpr hne0
              have hsum2 : μ j₀ + μ j ≤ μ.sum (fun _ e => e) := by
                have hpair : ({j₀, j} : Finset (Fin c)) ⊆ μ.support := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact hj₀
                  · rw [Finset.mem_singleton.mp hx]; exact hj_mem
                have := Finset.sum_le_sum_of_subset (f := fun x => μ x) hpair
                rw [Finset.sum_pair (Ne.symm hj)] at this; exact this
              have : 1 ≤ μ j := Nat.pos_of_ne_zero hne0
              omega
          subst hj₀
          -- Coefficient of `X j₀` in `sub (f_O i)` is `π^N * pderiv (inl j₀) (f_O i)(0, π^α u)`!
          have hcoeff_sub : (sub (f_O i)).coeff (Finsupp.single j₀ 1) =
              eval (0 : Fin c → O) (pderiv j₀ (sub (f_O i))) := by
            have hlin : ∀ p : MvPolynomial (Fin c) O,
                p.coeff (Finsupp.single j₀ 1) = eval (0 : Fin c → O) (pderiv j₀ p) := fun p => by
              induction p using MvPolynomial.induction_on' with
              | add a b ha hb =>
                have hadd : (a + b).coeff (Finsupp.single j₀ 1) =
                    a.coeff (Finsupp.single j₀ 1) + b.coeff (Finsupp.single j₀ 1) :=
                  AddMonoidAlgebra.coeff_add a b ▸ rfl
                rw [hadd, map_add, map_add, ha, hb]
              | monomial ν r =>
                rw [coeff_monomial, pderiv_monomial, eval_monomial]
                by_cases hν : ν = Finsupp.single j₀ 1
                · subst hν; simp
                · rw [ite_eq_right hν]
                  by_cases h0 : ν j₀ = 0
                  · simp [h0]
                  · let ν' : Fin c →₀ ℕ := ν - Finsupp.single j₀ 1
                    have hne0 : ν' ≠ 0 := fun hsub => by
                      apply hν; ext j
                      have hj := congrArg (fun f : Fin c →₀ ℕ => f j) hsub
                      change ν j - (Finsupp.single j₀ 1 : Fin c →₀ ℕ) j = 0 at hj
                      by_cases hjj : j = j₀
                      · subst hjj; rw [Finsupp.single_eq_same] at hj ⊢; omega
                      · rw [Finsupp.single_eq_of_ne hjj] at hj ⊢; omega
                    have hj_ex : ∃ j₁ : Fin c, 0 < ν' j₁ := by
                      by_contra hall; push Not at hall
                      exact hne0 (Finsupp.ext fun j => Nat.eq_zero_of_le_zero (hall j))
                    obtain ⟨j₁, hj₁⟩ := hj_ex
                    have hp0 : (ν'.prod fun n e => (0 : Fin c → O) n ^ e) = 0 := by
                      rw [Finsupp.prod]
                      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hj₁))
                        (zero_pow (Nat.ne_of_gt hj₁))
                    change 0 = r * (ν j₀ : O) * (ν'.prod fun n e => (0 : Fin c → O) n ^ e)
                    rw [hp0, mul_zero]
            exact hlin (sub (f_O i))
          have hcoeff_lin : lin.coeff (Finsupp.single j₀ 1) = π ^ N * J₀ i j₀ := by
            dsimp only [lin]; rw [coeff_C_mul, coeff_sum, Finset.sum_eq_single j₀]
            · simp [coeff_C_mul, coeff_X]
            · intro j _ hne; rw [coeff_C_mul, coeff_X]
              have : Finsupp.single j 1 ≠ Finsupp.single j₀ 1 := fun h => by
                have := congrArg (fun f : Fin c →₀ ℕ => f j) h
                rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
                exact one_ne_zero this
              simp [this]
            · intro h; exact (h (Finset.mem_univ j₀)).elim
          have hder_sub : eval (0 : Fin c → O) (pderiv j₀ (sub (f_O i))) =
              π ^ N * eval (Sum.elim (0 : Fin c → O) (fun l => π ^ α * u l)) (pderiv (Sum.inl j₀) (f_O i)) := by
            have haux : ∀ p : MvPolynomial (Fin c ⊕ Fin d) O,
                eval (0 : Fin c → O) (pderiv j₀ (sub p)) =
                  π ^ N * eval (Sum.elim (0 : Fin c → O) (fun l => π ^ α * u l)) (pderiv (Sum.inl j₀) p) := by
              intro p; induction p using MvPolynomial.induction_on with
              | C r => simp [sub]
              | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, mul_add]
              | mul_X a z ha =>
                have h0s : eval (0 : Fin c → O) (sub a) =
                    eval (Sum.elim (0 : Fin c → O) (fun l => π ^ α * u l)) a := by
                  rw [hsub_ev]; exact congrArg (fun f => eval f a) (funext fun y => by cases y <;> simp)
                rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, map_add,
                  smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_mul,
                  ha, h0s]
                cases z with
                | inl j =>
                  rw [show sub (X (Sum.inl j)) = C (π ^ N) * X j from aeval_X _ _,
                    pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X, pderiv_X]
                  by_cases hj : j = j₀
                  · subst hj; simp; ring
                  · simp [hj, Ne.symm hj]
                | inr l =>
                  rw [show sub (X (Sum.inr l)) = C (π ^ α * u l) from aeval_X _ _,
                    pderiv_C, pderiv_X]; simp; ring
            exact haux (f_O i)
          rw [show q = sub (f_O i) - lin from rfl, coeff_sub, hcoeff_sub, hder_sub, hcoeff_lin,
            ← mul_sub, hJ₀ i j₀]
          have hpd := mv_pderiv_sub_dvd (f_O i) (Sum.inl j₀) (0 : Fin c ⊕ Fin d → O)
            (Sum.elim (0 : Fin c → O) (fun l => π ^ α * u l)) (π ^ α) fun z => by
              cases z <;> simp
          exact dvd_trans (pow_dvd_pow π (by omega : N + s₀ + 1 ≤ α))
            (dvd_mul_of_dvd_right hpd (π ^ N))
        · -- Total degree `≥ 2`! Every term of `sub (f_O i)` has factor `π ^ (N * deg)` with `N * deg ≥ 2 * N ≥ N + s₀ + 1`!
          have hdeg2 : 2 ≤ μ.sum (fun _ e => e) := by
            by_contra hlt; push Not at hlt
            have hs0 : μ.sum (fun _ e => e) = 0 := by omega
            have hs0' : ∑ x ∈ μ.support, μ x = 0 := hs0
            have h0 : μ = 0 := by
              ext j; by_contra hne
              have hj : j ∈ μ.support := Finsupp.mem_support_iff.mpr hne
              have := Finset.single_le_sum (f := fun x => μ x) (fun _ _ => Nat.zero_le _) hj
              have : 1 ≤ μ j := Nat.pos_of_ne_zero hne
              omega
            exact hdeg0 h0
          have hl0 : lin.coeff μ = 0 := by
            dsimp only [lin]; rw [coeff_C_mul, coeff_sum]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
            rw [coeff_C_mul, coeff_X']
            have hne : Finsupp.single j 1 ≠ μ := fun h => by
              have : μ.sum (fun _ e => e) = 1 := by rw [← h, Finsupp.sum_single_index (by rfl)]
              omega
            simp [hne]
          rw [show q = sub (f_O i) - lin from rfl, coeff_sub, hl0, sub_zero]
          have hdeg_dvd : ∀ (p : MvPolynomial (Fin c ⊕ Fin d) O) (ν : Fin c →₀ ℕ),
              π ^ (N * ν.sum (fun _ e => e)) ∣ (sub p).coeff ν := by
            intro p; induction p using MvPolynomial.induction_on with
            | C r =>
              intro ν; by_cases hν : ν = 0
              · subst hν; simp
              · simp [sub, coeff_C, Ne.symm hν]
            | add a b ha hb =>
              intro ν; rw [map_add, MvPolynomial.coeff_add]; exact dvd_add (ha ν) (hb ν)
            | mul_X a z ha =>
              intro ν; rw [map_mul]
              cases z with
              | inl j =>
                rw [show sub (X (Sum.inl j)) = C (π ^ N) * X j from aeval_X _ _,
                  show sub a * (C (π ^ N) * X j) = C (π ^ N) * (sub a * X j) by ring, coeff_C_mul]
                by_cases hj : 1 ≤ ν j
                · let ν' : Fin c →₀ ℕ := ν - Finsupp.single j 1
                  have hν_eq : ν = ν' + Finsupp.single j 1 := by
                    ext l; by_cases hl : l = j
                    · subst hl; simp [ν']; omega
                    · simp [ν', hl]
                  have hmul : (sub a * X j).coeff ν = (sub a).coeff ν' := by
                    rw [hν_eq, MvPolynomial.coeff_mul_X']
                    simp [add_tsub_cancel_right]
                  rw [hmul]
                  have hsum_eq : ν.sum (fun _ e => e) = ν'.sum (fun _ e => e) + 1 := by
                    rw [hν_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                      Finsupp.sum_single_index rfl]
                  rw [hsum_eq, mul_add, mul_one, pow_add, mul_comm (π ^ _)]
                  exact mul_dvd_mul_left (π ^ N) (ha ν')
                · have hj0 : ν j = 0 := by omega
                  have hmul0 : (sub a * X j).coeff ν = 0 := by
                    rw [MvPolynomial.coeff_mul_X']
                    simp [hj0]
                  rw [hmul0, mul_zero]; exact dvd_zero _
              | inr l =>
                rw [show sub (X (Sum.inr l)) = C (π ^ α * u l) from aeval_X _ _,
                  mul_comm (sub a), coeff_C_mul]
                exact dvd_mul_of_dvd_right (ha ν) _
          exact dvd_trans (pow_dvd_pow π (by nlinarith : N + s₀ + 1 ≤ N * μ.sum (fun _ e => e)))
            (hdeg_dvd (f_O i) μ)
    choose cμ hcμ using fun μ => hdvd_q μ
    let rem : MvPolynomial (Fin c) O := ∑ μ ∈ q.support, monomial μ (cμ μ)
    refine ⟨rem, ?_⟩
    have hq_eq : q = C (π ^ (N + s₀ + 1)) * rem := by
      ext μ; rw [coeff_C_mul]; dsimp only [rem]; rw [coeff_sum]
      by_cases hμ : μ ∈ q.support
      · rw [Finset.sum_eq_single μ]
        · simp [coeff_monomial, hcμ μ]
        · intro ν _ hne; simp [coeff_monomial, hne]
        · intro h; exact (h hμ).elim
      · rw [notMem_support_iff.mp hμ, Finset.sum_eq_zero fun ν hν => by
          simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)], mul_zero]
    rw [show q = sub (f_O i) - lin from rfl] at hq_eq
    rw [eq_add_of_sub_eq' hq_eq]
  choose rem hrem using hdiv_all
  -- Multiply by `adjugate J₀`: `π^{-(N+s₀)} * adj(J₀) * sub(f_O) = u₀ * X + π * adj(J₀) * rem`!
  let G : Fin c → MvPolynomial (Fin c) O := fun i =>
    C u₀.val * X i + C π * ∑ k : Fin c, C (J₀.adjugate i k) * rem k
  have hG_rel : ∀ i : Fin c,
      C (π ^ (N + s₀)) * G i = ∑ k : Fin c, C (J₀.adjugate i k) * sub (f_O k) := fun i => by
    symm
    calc ∑ k : Fin c, C (J₀.adjugate i k) * sub (f_O k)
        = ∑ k : Fin c, C (J₀.adjugate i k) *
            (C (π ^ N) * ∑ j : Fin c, C (J₀ k j) * X j + C (π ^ (N + s₀ + 1)) * rem k) :=
            Finset.sum_congr rfl fun k _ => by rw [hrem k]
      _ = C (π ^ N) * ∑ j : Fin c, C ((J₀.adjugate * J₀) i j) * X j +
            C (π ^ (N + s₀ + 1)) * ∑ k : Fin c, C (J₀.adjugate i k) * rem k := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · calc ∑ k, C (J₀.adjugate i k) * (C (π ^ N) * ∑ j, C (J₀ k j) * X j)
                  = C (π ^ N) * ∑ k, ∑ j, C (J₀.adjugate i k * J₀ k j) * X j := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
                _ = C (π ^ N) * ∑ j, C (∑ k, J₀.adjugate i k * J₀ k j) * X j := by
                      congr 1; rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun j _ => by rw [map_sum, Finset.sum_mul]
            · rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
      _ = C (π ^ (N + s₀)) * G i := by
            rw [Matrix.adjugate_mul J₀, hdet, Finset.sum_eq_single i]
            · dsimp only [G]
              simp only [Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one,
                mul_add, ← mul_assoc, ← map_mul, pow_add, pow_succ]
              ring
            · intro j _ hne; simp [Matrix.smul_apply, Matrix.one_apply, hne.symm]
            · intro h; exact (h (Finset.mem_univ i)).elim
  have hG_res : ∀ i, π ∣ eval (0 : Fin c → O) (G i) := fun i => by
    dsimp only [G]; simp [map_add, map_mul, eval_C, eval_X]
  have hG_jac : IsUnit (jacMat G 0).det := by
    refine (isUnit_iff_res_ne _).mpr fun h0 => ?_
    have hmat : (residue O).mapMatrix (jacMat G 0) = residue O u₀.val • (1 : Matrix (Fin c) (Fin c) _) := by
      ext i j
      change residue O (eval (0 : Fin c → O) (pderiv j (G i))) = _
      dsimp only [G]
      rw [map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X,
        pderiv_mul, pderiv_C, zero_mul, zero_add, map_add, map_mul, eval_C, map_mul, eval_C]
      have hπ0 : residue O π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl)
      rw [map_add, map_mul, map_mul, hπ0, zero_mul, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [RingHom.map_det, hmat, Matrix.det_smul, Matrix.det_one, mul_one] at h0
    have hup : IsUnit (residue O u₀.val ^ Fintype.card (Fin c)) := (u₀.isUnit.map (residue O)).pow _
    exact hup.ne_zero h0
  obtain ⟨w, hw_eq, _, _⟩ := mv_newton_lift hπ G 0 hG_res hG_jac
  refine ⟨fun j => π ^ N * w j, fun j => dvd_mul_right _ _, fun i => ?_⟩
  have hsum_0 : ∀ k : Fin c, ∑ l : Fin c, J₀.adjugate k l * eval w (sub (f_O l)) = 0 := fun k => by
    have h := congrArg (eval w) (hG_rel k)
    rw [map_mul, eval_C, hw_eq k, mul_zero, map_sum] at h
    exact (Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C]).symm.trans h.symm
  -- Multiply by `J₀` on the left: `det J₀ * eval w (sub (f_O i)) = 0`, cancel `det J₀ ≠ 0`!
  have hdet_mul : J₀.det * eval w (sub (f_O i)) = 0 := by
    calc J₀.det * eval w (sub (f_O i))
        = ∑ l : Fin c, (J₀ * J₀.adjugate) i l * eval w (sub (f_O l)) := by
            rw [Matrix.mul_adjugate, Finset.sum_eq_single i]
            · simp [Matrix.smul_apply, Matrix.one_apply]
            · intro l _ hne; simp [Matrix.smul_apply, Matrix.one_apply, hne.symm]
            · intro h; exact (h (Finset.mem_univ i)).elim
      _ = ∑ k : Fin c, J₀ i k * ∑ l : Fin c, J₀.adjugate k l * eval w (sub (f_O l)) := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hsum_0 k, mul_zero]
  have hdet_ne : J₀.det ≠ 0 := by
    rw [hdet]; exact mul_ne_zero u₀.ne_zero (pow_ne_zero s₀ hπ.ne_zero)
  rw [← hsub_ev w (f_O i)]
  exact (mul_eq_zero.mp hdet_mul).resolve_left hdet_ne

private lemma val_sum_lt_of_lt' {E Γ₀ ι : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (s : Finset ι) (f : ι → E) {b : Γ₀} (hb : 0 < b)
    (h : ∀ i ∈ s, v (f i) < b) : v (∑ i ∈ s, f i) < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hb]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Valuation.map_add v _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Analytic-to-formal slice lemma: if `q ∈ E[Fin c ⊕ Fin d]` vanishes on every small
solution `(y, πE^α * u)` of `f_E = 0` where `s ≠ 0` (with `s(0) ≠ 0`), then `s' * q ∈ span (range f_E)`
for some `s'` with `s'(0) ≠ 0`! -/
theorem slice_ideal_of_newton_solutions
    {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀)
    {O : Set E} (hO_sub : ∀ x ∈ O, v x ≤ 1) (hO_inf : O.Infinite)
    {πE : E} (hπ0 : πE ≠ 0) (hπ_lt : v πE < 1)
    (hcof : ∀ γ : Γ₀, 0 < γ → ∃ m : ℕ, v πE ^ m < γ)
    {c d s₀ : ℕ}
    (f_E : Fin c → MvPolynomial (Fin c ⊕ Fin d) E)
    (hf0 : ∀ i, eval (0 : Fin c ⊕ Fin d → E) (f_E i) = 0)
    (J₀ : Matrix (Fin c) (Fin c) E)
    (hJ₀ : ∀ i j, J₀ i j = eval (0 : Fin c ⊕ Fin d → E) (pderiv (Sum.inl j) (f_E i)))
    (hdet : IsUnit J₀.det)
    (s q : MvPolynomial (Fin c ⊕ Fin d) E) (hs0 : eval (0 : Fin c ⊕ Fin d → E) s ≠ 0)
    (α_min : ℕ)
    (hsol : ∀ α : ℕ, α_min ≤ α → ∀ u : Fin d → E, (∀ l, u l ∈ O) →
      ∃ y : Fin c → E,
        (∀ j, v (y j) ≤ v πE ^ (α - s₀ - 1)) ∧
        (∀ i, eval (Sum.elim y (fun l => πE ^ α * u l)) (f_E i) = 0) ∧
        (eval (Sum.elim y (fun l => πE ^ α * u l)) s ≠ 0 →
          eval (Sum.elim y (fun l => πE ^ α * u l)) q = 0)) :
    ∃ s' : MvPolynomial (Fin c ⊕ Fin d) E,
      eval (0 : Fin c ⊕ Fin d → E) s' ≠ 0 ∧ s' * q ∈ Ideal.span (Set.range f_E) := by
  classical
  refine (mem_span_loc_iff_slice f_E hf0 J₀ hJ₀ hdet q).mpr ?_
  intro K hK P hP0 hPf
  let r : MvPolynomial (Fin d) E := substSlice P q
  by_cases hc0 : c = 0
  · subst hc0
    obtain ⟨C_s, hC_s_pos, hC_s⟩ := poly_eval_sub_val_le v s
    have hs0_pos : 0 < v (eval 0 s) := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hs0)
    obtain ⟨m₂, hm₂⟩ := hcof (v (eval 0 s) * C_s⁻¹) (mul_pos hs0_pos (inv_pos.mpr hC_s_pos))
    refine mem_originIdeal_pow_of_val_bound v hO_sub hO_inf hπ0 hπ_lt hcof r
      ⟨1, max α_min m₂, fun α hα u hu => ?_⟩
    obtain ⟨y, _, _, hy_sq⟩ := hsol α (le_trans (le_max_left _ _) hα) u hu
    let t : Fin d → E := fun l => πE ^ α * u l
    let pt_y : Fin 0 ⊕ Fin d → E := Sum.elim y t
    have hpt_le1 : ∀ z, v (pt_y z) ≤ 1 := fun z => by
      cases z with
      | inl j => exact Fin.elim0 j
      | inr l =>
        change v (πE ^ α * u l) ≤ 1
        rw [map_mul, map_pow]
        exact mul_le_one' (pow_le_one' hπ_lt.le α) (hO_sub (u l) (hu l))
    have hs_ne : eval pt_y s ≠ 0 := by
      have hdiff := hC_s (v πE ^ α) (pow_le_one' hπ_lt.le α) pt_y 0 hpt_le1 (fun _ => by simp) fun z => by
        cases z with
        | inl j => exact Fin.elim0 j
        | inr l =>
          change v (πE ^ α * u l - 0) ≤ v πE ^ α
          rw [sub_zero, map_mul, map_pow]; exact mul_le_of_le_one_right zero_le (hO_sub (u l) (hu l))
      have hlt : v (eval pt_y s - eval 0 s) < v (eval 0 s) := by
        have h1 : v πE ^ α ≤ v πE ^ m₂ := pow_le_pow_right_of_le_one' hπ_lt.le (le_trans (le_max_right _ _) hα)
        calc v (eval pt_y s - eval 0 s)
            ≤ C_s * v πE ^ α := hdiff
          _ ≤ C_s * v πE ^ m₂ := mul_le_mul_of_nonneg_left h1 zero_le
          _ < C_s * (v (eval 0 s) * C_s⁻¹) := mul_lt_mul_of_pos_left hm₂ hC_s_pos
          _ = v (eval 0 s) := by rw [mul_comm (v _), ← mul_assoc, mul_inv_cancel₀ hC_s_pos.ne', one_mul]
      intro h0; rw [h0, zero_sub, Valuation.map_neg] at hlt; exact lt_irrefl _ hlt
    have hr0 : eval t r = eval pt_y q := by
      have hev : ∀ p : MvPolynomial (Fin 0 ⊕ Fin d) E, eval t (substSlice P p) = eval pt_y p := fun p => by
        dsimp only [substSlice]
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a z ha =>
          rw [map_mul, map_mul, map_mul, ha]; congr 1
          cases z with | inl j => exact Fin.elim0 j | inr l => simp [pt_y]
      exact hev q
    rw [hr0, hy_sq hs_ne, map_zero]; exact zero_le
  -- Uniform constants bounding `J₀⁻¹`, Lipschitz/Taylor of `f_E`, `pderiv f_E`, `s`, `q`, `P`.
  let C_Jinv : Γ₀ := max 1 (Finset.univ.sup fun p : Fin c × Fin c => v (J₀⁻¹ p.1 p.2))
  have hCJ_pos : 0 < C_Jinv := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCJ_le : ∀ i k, v (J₀⁻¹ i k) ≤ C_Jinv := fun i k =>
    le_trans (Finset.le_sup (f := fun p : Fin c × Fin c => v (J₀⁻¹ p.1 p.2)) (Finset.mem_univ (i, k)))
      (le_max_right _ _)
  choose C_ft hC_ft_pos hC_ft using fun i : Fin c => poly_taylor_val_le v (f_E i)
  choose C_P hC_P_pos hC_P using fun j : Fin c => poly_eval_sub_val_le v (P j)
  obtain ⟨C_s, hC_s_pos, hC_s⟩ := poly_eval_sub_val_le v s
  obtain ⟨C_q, hC_q_pos, hC_q⟩ := poly_eval_sub_val_le v q
  choose C_df hC_df_pos hC_df using fun p : Fin c × Fin c =>
    poly_eval_sub_val_le v (pderiv (Sum.inl p.2) (f_E p.1))
  -- Also bound `substSlice P (f_E i) ∈ m_t^K` by `C_rem * v πE ^ (K * α)`!
  have hrem_bd : ∃ C_rem : Γ₀, 0 < C_rem ∧ ∀ (i : Fin c) (α : ℕ) (u : Fin d → E),
      (∀ l, u l ∈ O) →
      v (eval (fun l => πE ^ α * u l) (substSlice P (f_E i))) ≤ C_rem * v πE ^ (K * α) := by
    let C_rem : Γ₀ := max 1 (Finset.univ.sup fun i : Fin c =>
      (substSlice P (f_E i)).support.sup fun μ => v ((substSlice P (f_E i)).coeff μ))
    refine ⟨C_rem, lt_of_lt_of_le one_pos (le_max_left _ _), fun i α u hu => ?_⟩
    rw [(substSlice P (f_E i)).as_sum, map_sum]
    refine Finset.sum_induction _ (fun x => v x ≤ C_rem * v πE ^ (K * α))
      (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun μ hμ => ?_
    rw [eval_monomial, map_mul]
    have hc_le : v ((substSlice P (f_E i)).coeff μ) ≤ C_rem :=
      le_trans (Finset.le_sup (f := fun ν => v ((substSlice P (f_E i)).coeff ν)) hμ)
        (le_trans (Finset.le_sup (f := fun k : Fin c =>
          (substSlice P (f_E k)).support.sup fun ν => v ((substSlice P (f_E k)).coeff ν)) (Finset.mem_univ i))
          (le_max_right _ _))
    have hdeg : K ≤ μ.sum (fun _ e => e) := mem_originIdeal_pow_iff.mp (hPf i) μ hμ
    have hprod : v (μ.prod fun l e => (πE ^ α * u l) ^ e) ≤ v πE ^ (K * α) := by
      rw [Finsupp.prod, map_prod]
      have h1 : ∏ l ∈ μ.support, v ((πE ^ α * u l) ^ μ l) ≤ ∏ l ∈ μ.support, v πE ^ (α * μ l) := by
        induction μ.support using Finset.induction_on with
        | empty => simp
        | @insert l s hl ih =>
          rw [Finset.prod_insert hl, Finset.prod_insert hl]
          refine mul_le_mul' ?_ ih
          rw [map_pow, map_mul, map_pow, mul_pow, pow_mul]
          exact mul_le_of_le_one_right zero_le (pow_le_one' (hO_sub (u l) (hu l)) (μ l))
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] at h1
      have hdeg' : K ≤ ∑ i ∈ μ.support, μ i := hdeg
      exact h1.trans (pow_le_pow_right_of_le_one' hπ_lt.le (by nlinarith))
    exact mul_le_mul' hc_le hprod
  obtain ⟨C_rem, hC_rem_pos, hrem⟩ := hrem_bd
  let C_big : Γ₀ := max 1 (max (max C_Jinv C_q)
    (max (max C_s C_rem) (max (Finset.univ.sup C_ft)
      (max (Finset.univ.sup C_P) (Finset.univ.sup C_df)))))
  have hCb_ge1 : 1 ≤ C_big := le_max_left _ _
  have hCb_pos : 0 < C_big := lt_of_lt_of_le one_pos hCb_ge1
  have hCJ_b : C_Jinv ≤ C_big := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCs_b : C_s ≤ C_big := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hCrem_b : C_rem ≤ C_big := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hCft_b : ∀ i, C_ft i ≤ C_big := fun i =>
    le_trans (Finset.le_sup (f := C_ft) (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hCP_b : ∀ j, C_P j ≤ C_big := fun j =>
    le_trans (Finset.le_sup (f := C_P) (Finset.mem_univ j))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hCdf_b : ∀ i j, C_df (i, j) ≤ C_big := fun i j =>
    le_trans (Finset.le_sup (f := C_df) (Finset.mem_univ (i, j)))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  -- Choose `α₀` large enough so `v πE ^ (α - s₀ - 1)` beats `C_big ^ 3` AND `s(y) ≠ 0`!
  have hs0_pos : 0 < v (eval 0 s) := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hs0)
  obtain ⟨m₁, hm₁⟩ := hcof (C_big ^ 3)⁻¹ (inv_pos.mpr (pow_pos hCb_pos 3))
  obtain ⟨m₂, hm₂⟩ := hcof (v (eval 0 s) * C_big⁻¹) (mul_pos hs0_pos (inv_pos.mpr hCb_pos))
  let α₀ : ℕ := max α_min (s₀ + 1 + max m₁ m₂)
  refine mem_originIdeal_pow_of_val_bound v hO_sub hO_inf hπ0 hπ_lt hcof r
    ⟨C_q * (C_big * C_big), α₀, fun α hα u hu => ?_⟩
  have hN_ge : max m₁ m₂ ≤ α - s₀ - 1 := by omega
  let N : ℕ := α - s₀ - 1
  have hN_le_α : N ≤ α := by omega
  have hπN_le1 : v πE ^ N ≤ 1 := pow_le_one' hπ_lt.le N
  have hπN_m1 : C_big ^ 3 * v πE ^ N < 1 := by
    have h1 : v πE ^ N ≤ v πE ^ m₁ := pow_le_pow_right_of_le_one' hπ_lt.le (le_trans (le_max_left _ _) hN_ge)
    calc C_big ^ 3 * v πE ^ N
        ≤ C_big ^ 3 * v πE ^ m₁ := mul_le_mul_of_nonneg_left h1 zero_le
      _ < C_big ^ 3 * (C_big ^ 3)⁻¹ := mul_lt_mul_of_pos_left hm₁ (pow_pos hCb_pos 3)
      _ = 1 := mul_inv_cancel₀ (pow_pos hCb_pos 3).ne'
  have hπN_m2 : C_big * v πE ^ N < v (eval 0 s) := by
    have h1 : v πE ^ N ≤ v πE ^ m₂ := pow_le_pow_right_of_le_one' hπ_lt.le
      (le_trans (le_max_right _ _) hN_ge)
    calc C_big * v πE ^ N
        ≤ C_big * v πE ^ m₂ := mul_le_mul_of_nonneg_left h1 zero_le
      _ < C_big * (v (eval 0 s) * C_big⁻¹) := mul_lt_mul_of_pos_left hm₂ hCb_pos
      _ = v (eval 0 s) := by rw [mul_comm (v _), ← mul_assoc, mul_inv_cancel₀ hCb_pos.ne', one_mul]
  have hCπN_le1 : C_big * v πE ^ N ≤ 1 := by
    have hle : C_big ≤ C_big ^ 3 := by
      calc C_big = C_big * 1 := (mul_one _).symm
        _ ≤ C_big * (C_big * C_big) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hCb_ge1 hCb_ge1) zero_le
        _ = C_big ^ 3 := by rw [pow_succ', pow_two]
    exact (mul_le_mul_of_nonneg_right hle zero_le).trans hπN_m1.le
  obtain ⟨y, hy_bd, hy_f, hy_sq⟩ := hsol α (le_trans (le_max_left _ _) hα) u hu
  let t : Fin d → E := fun l => πE ^ α * u l
  let pt_y : Fin c ⊕ Fin d → E := Sum.elim y t
  let pt_P : Fin c ⊕ Fin d → E := Sum.elim (fun j => eval t (P j)) t
  have ht_bd : ∀ l, v (t l) ≤ v πE ^ α := fun l => by
    change v (πE ^ α * u l) ≤ v πE ^ α
    rw [map_mul, map_pow]; exact mul_le_of_le_one_right zero_le (hO_sub (u l) (hu l))
  have ht_le1 : ∀ l, v (t l) ≤ 1 := fun l => (ht_bd l).trans (pow_le_one' hπ_lt.le α)
  have hpt_y_le1 : ∀ z, v (pt_y z) ≤ 1 := fun z => by
    cases z with
    | inl j => exact (hy_bd j).trans hπN_le1
    | inr l => exact ht_le1 l
  -- Show `s (pt_y) ≠ 0`, so `q (pt_y) = 0`!
  have hs_ne : eval pt_y s ≠ 0 := by
    have hdiff := hC_s (v πE ^ N) hπN_le1 pt_y 0 hpt_y_le1 (fun _ => by simp) fun z => by
      cases z with
      | inl j => simpa [pt_y] using hy_bd j
      | inr l => simpa [pt_y] using (ht_bd l).trans (pow_le_pow_right_of_le_one' hπ_lt.le hN_le_α)
    have hlt : v (eval pt_y s - eval 0 s) < v (eval 0 s) :=
      lt_of_le_of_lt (hdiff.trans (mul_le_mul_of_nonneg_right hCs_b zero_le)) hπN_m2
    intro h0; rw [h0, zero_sub, Valuation.map_neg] at hlt; exact lt_irrefl _ hlt
  have hq_y0 : eval pt_y q = 0 := hy_sq hs_ne
  -- Bound `v (P j (t)) ≤ C_big * v πE ^ α`.
  have hP_bd : ∀ j : Fin c, v (eval t (P j)) ≤ C_big * v πE ^ α := fun j => by
    have h1 := hC_P j (v πE ^ α) (pow_le_one' hπ_lt.le α) t 0 ht_le1 (fun _ => by simp)
      (fun l => by simpa using ht_bd l)
    rw [hP0 j, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hCP_b j) zero_le)
  have hP_le1 : ∀ j : Fin c, v (eval t (P j)) ≤ 1 := fun j =>
    (hP_bd j).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' hπ_lt.le hN_le_α) zero_le).trans hCπN_le1)
  have hpt_P_le1 : ∀ z, v (pt_P z) ≤ 1 := fun z => by
    cases z with | inl j => exact hP_le1 j | inr l => exact ht_le1 l
  -- Ultrametric strong triangle inequality on `δ := y - P(t)`!
  let δ : Fin c → E := fun j => y j - eval t (P j)
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j => v (δ j))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hc0⟩⟩)
  let δ_max : Γ₀ := v (δ j₀)
  have hδ_le_πN : δ_max ≤ C_big * v πE ^ N := by
    change v (y j₀ - eval t (P j₀)) ≤ C_big * v πE ^ N
    exact (Valuation.map_sub v _ _).trans (max_le
      ((hy_bd j₀).trans (by simpa using mul_le_mul_of_nonneg_right hCb_ge1 zero_le))
      ((hP_bd j₀).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' hπ_lt.le hN_le_α) zero_le)))
  have hδ_bd : δ_max ≤ C_big * C_big * v πE ^ (K * α) := by
    by_cases h0 : δ_max = 0
    · rw [h0]; exact zero_le
    have hδ_pos : 0 < δ_max := pos_iff_ne_zero.mpr h0
    have hδ_eq : δ j₀ = ∑ i : Fin c, J₀⁻¹ j₀ i * ∑ k : Fin c, J₀ i k * δ k := by
      have hm : J₀⁻¹.mulVec (J₀.mulVec δ) = δ := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J₀ hdet, Matrix.one_mulVec]
      exact (congrFun hm j₀).symm
    have hlin_bd : ∀ i : Fin c, v (∑ k : Fin c, J₀ i k * δ k) ≤ C_big * v πE ^ (K * α) ∨
        v (∑ k : Fin c, J₀ i k * δ k) < (C_big)⁻¹ * δ_max := by
      intro i
      let d_vec : Fin c ⊕ Fin d → E := Sum.elim δ 0
      have hadd : pt_P + d_vec = pt_y := by
        funext z; cases z with | inl j => simp [pt_P, d_vec, δ, pt_y] | inr l => simp [pt_P, d_vec, pt_y]
      have htay := hC_ft i δ_max (hδ_le_πN.trans hCπN_le1) pt_P d_vec hpt_P_le1
        (fun z => by cases z with | inl j => exact hj₀_max j (Finset.mem_univ _) | inr l => simp [d_vec])
      rw [hadd, hy_f i, zero_sub] at htay
      have hsum_d : ∑ z : Fin c ⊕ Fin d, eval pt_P (pderiv z (f_E i)) * d_vec z =
          ∑ k : Fin c, eval pt_P (pderiv (Sum.inl k) (f_E i)) * δ k := by
        rw [Fintype.sum_sum_type]; simp [d_vec]
      rw [hsum_d] at htay
      have hdiff_jac : v ((∑ k : Fin c, J₀ i k * δ k) -
          ∑ k : Fin c, eval pt_P (pderiv (Sum.inl k) (f_E i)) * δ k) ≤ C_big * C_big * v πE ^ N * δ_max := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_induction _ (fun x => v x ≤ C_big * C_big * v πE ^ N * δ_max)
          (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun k _ => ?_
        rw [← sub_mul, map_mul, hJ₀ i k]
        have hd := hC_df (i, k) (C_big * v πE ^ N) hCπN_le1 0 pt_P (fun _ => by simp) hpt_P_le1 fun z => by
          cases z with
          | inl j =>
            simp only [Pi.zero_apply, zero_sub, Valuation.map_neg]
            exact (hP_bd j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' hπ_lt.le hN_le_α) zero_le)
          | inr l =>
            simp only [Pi.zero_apply, zero_sub, Valuation.map_neg]
            exact ((ht_bd l).trans (pow_le_pow_right_of_le_one' hπ_lt.le hN_le_α)).trans
              (by simpa using mul_le_mul_of_nonneg_right hCb_ge1 zero_le)
        exact mul_le_mul' (hd.trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hCdf_b i k) zero_le))
          (hj₀_max k (Finset.mem_univ _))
      have hquad : v (-eval pt_P (f_E i) - ∑ k : Fin c, eval pt_P (pderiv (Sum.inl k) (f_E i)) * δ k) ≤
          C_big * C_big * v πE ^ N * δ_max :=
        htay.trans (by
          rw [sq]
          calc C_ft i * (δ_max * δ_max)
              ≤ C_big * ((C_big * v πE ^ N) * δ_max) :=
                mul_le_mul' (hCft_b i) (mul_le_mul_of_nonneg_right hδ_le_πN zero_le)
            _ = C_big * C_big * v πE ^ N * δ_max := by simp only [mul_assoc])
      have hfP_bd : v (eval pt_P (f_E i)) ≤ C_big * v πE ^ (K * α) := by
        have heq : ∀ p : MvPolynomial (Fin c ⊕ Fin d) E, eval pt_P p = eval t (substSlice P p) := fun p => by
          dsimp only [substSlice]
          induction p using MvPolynomial.induction_on with
          | C r => simp
          | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
          | mul_X a z ha =>
            rw [map_mul, map_mul, map_mul, ha]; congr 1
            cases z with | inl j => simp [pt_P] | inr l => simp [pt_P]
        rw [heq (f_E i)]; exact (hrem i α u hu).trans (mul_le_mul_of_nonneg_right hCrem_b zero_le)
      -- Split `∑ J₀ * δ = (∑ J₀ * δ - ∑ jac * δ) + (∑ jac * δ + f_E(P)) - f_E(P)`!
      have hsmall : C_big * C_big * v πE ^ N * δ_max < C_big⁻¹ * δ_max := by
        have hlt1 : C_big * C_big * v πE ^ N < C_big⁻¹ := by
          have := mul_lt_mul_of_pos_left hπN_m1 (inv_pos.mpr hCb_pos)
          have hpow3 : C_big⁻¹ * (C_big ^ 3 * v πE ^ N) = C_big * C_big * v πE ^ N := by
            rw [show C_big ^ 3 = C_big * (C_big * C_big) by rw [pow_succ', pow_two], ← mul_assoc, ← mul_assoc,
              inv_mul_cancel₀ hCb_pos.ne', one_mul]
          rwa [mul_one, hpow3] at this
        exact mul_lt_mul_of_pos_right hlt1 hδ_pos
      have hsum_eq : ∑ k : Fin c, J₀ i k * δ k =
          ((∑ k : Fin c, J₀ i k * δ k) - ∑ k : Fin c, eval pt_P (pderiv (Sum.inl k) (f_E i)) * δ k) -
          (-eval pt_P (f_E i) - ∑ k : Fin c, eval pt_P (pderiv (Sum.inl k) (f_E i)) * δ k) -
          eval pt_P (f_E i) := by ring
      have htri : v (∑ k : Fin c, J₀ i k * δ k) ≤
          max (C_big * C_big * v πE ^ N * δ_max) (C_big * v πE ^ (K * α)) := by
        rw [hsum_eq]
        exact (Valuation.map_sub v _ _).trans (max_le
          ((Valuation.map_sub v _ _).trans (max_le
            (hdiff_jac.trans (le_max_left _ _)) (hquad.trans (le_max_left _ _))))
          (hfP_bd.trans (le_max_right _ _)))
      rcases le_total (C_big * C_big * v πE ^ N * δ_max) (C_big * v πE ^ (K * α)) with hle | hge
      · exact Or.inl (htri.trans (max_eq_right hle).le)
      · exact Or.inr (lt_of_le_of_lt (htri.trans (max_eq_left hge).le) hsmall)
    by_cases hlt_all : ∀ i : Fin c, v (∑ k : Fin c, J₀ i k * δ k) < C_big⁻¹ * δ_max
    · exfalso
      have hbad : δ_max < δ_max := by
        change v (δ j₀) < δ_max; rw [hδ_eq]
        refine val_sum_lt_of_lt' v _ _ hδ_pos fun i _ => ?_
        rw [map_mul]
        calc v (J₀⁻¹ j₀ i) * v (∑ k : Fin c, J₀ i k * δ k)
            ≤ C_big * v (∑ k : Fin c, J₀ i k * δ k) := mul_le_mul_of_nonneg_right ((hCJ_le j₀ i).trans hCJ_b) zero_le
          _ < C_big * (C_big⁻¹ * δ_max) := mul_lt_mul_of_pos_left (hlt_all i) hCb_pos
          _ = δ_max := by rw [← mul_assoc, mul_inv_cancel₀ hCb_pos.ne', one_mul]
      exact lt_irrefl _ hbad
    · change v (δ j₀) ≤ _; rw [hδ_eq]
      refine Finset.sum_induction _ (fun x => v x ≤ C_big * C_big * v πE ^ (K * α))
        (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun i _ => ?_
      rw [map_mul]
      rcases hlin_bd i with h1 | h2
      · exact (mul_le_mul' ((hCJ_le j₀ i).trans hCJ_b) h1).trans (by rw [mul_assoc])
      · -- Since `¬ ∀ i, ...`, `δ_max ≤ C_big * C_big * v πE ^ (K * α)`, so `h2` is also bounded!
        push Not at hlt_all
        obtain ⟨i₁, hi₁⟩ := hlt_all
        have h1_i1 : v (∑ k, J₀ i₁ k * δ k) ≤ C_big * v πE ^ (K * α) :=
          (hlin_bd i₁).resolve_right (not_lt.mpr hi₁)
        have hδ_le' : δ_max ≤ C_big * C_big * v πE ^ (K * α) := by
          have := mul_le_mul_of_nonneg_left (hi₁.trans h1_i1) hCb_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hCb_pos.ne', one_mul, ← mul_assoc] at this
        have := (mul_le_mul_of_nonneg_right ((hCJ_le j₀ i).trans hCJ_b) zero_le).trans
          (mul_le_mul_of_nonneg_left h2.le hCb_pos.le)
        rw [← mul_assoc, mul_inv_cancel₀ hCb_pos.ne', one_mul] at this
        exact this.trans hδ_le'
  -- Finish: `v (r t) = v (q pt_P - q pt_y) ≤ C_q * δ_max ≤ C_q * (C_big * C_big) * v πE ^ (K * α)`!
  have hr_eq : eval t r = eval pt_P q - eval pt_y q := by
    rw [hq_y0, sub_zero]
    have hev : ∀ p : MvPolynomial (Fin c ⊕ Fin d) E, eval t (substSlice P p) = eval pt_P p := fun p => by
      dsimp only [substSlice]
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a z ha =>
        rw [map_mul, map_mul, map_mul, ha]; congr 1
        cases z with | inl j => simp [pt_P] | inr l => simp [pt_P]
    exact hev q
  rw [hr_eq]
  have hdiff_q := hC_q δ_max (hδ_le_πN.trans hCπN_le1) pt_P pt_y hpt_P_le1 hpt_y_le1 fun z => by
    cases z with
    | inl j =>
      change v (eval t (P j) - y j) ≤ δ_max
      rw [show eval t (P j) - y j = -δ j by dsimp only [δ]; ring, Valuation.map_neg]
      exact hj₀_max j (Finset.mem_univ _)
    | inr l => simp [pt_P, pt_y]
  exact hdiff_q.trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ_bd zero_le)

end
end V4UMPA
