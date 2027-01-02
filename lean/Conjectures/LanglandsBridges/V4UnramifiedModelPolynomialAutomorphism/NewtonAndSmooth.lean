import Mathlib

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

section Taylor

variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]

/-- First-order Taylor expansion of a multivariate polynomial over any commutative ring. -/
lemma mv_taylor_one [Fintype σ] (p : MvPolynomial σ R) (a h : σ → R) (t : R) :
    ∃ r : R, eval (a + t • h) p =
      eval a p + t * (∑ j : σ, h j * eval a (pderiv j p)) + t ^ 2 * r := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨r₁, h₁⟩ := hp
    obtain ⟨r₂, h₂⟩ := hq
    refine ⟨r₁ + r₂, ?_⟩
    simp only [map_add, h₁, h₂, Finset.sum_add_distrib, mul_add]
    ring
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp
    refine ⟨r * (a i + t * h i) + (∑ j : σ, h j * eval a (pderiv j p)) * h i, ?_⟩
    simp only [map_mul, map_add, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr, pderiv_mul]
    have hsum :
        (∑ j : σ, h j * (eval a (pderiv j p) * a i + eval a p * eval a (pderiv j (X i)))) =
        (∑ j : σ, h j * eval a (pderiv j p)) * a i + eval a p * h i := by
      have hpx : ∀ j : σ, eval a (pderiv j (X i : MvPolynomial σ R)) = if j = i then 1 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp [pderiv_X_of_ne (Ne.symm hji), hji]
      simp_rw [hpx, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      have h1 : (∑ j : σ, h j * (eval a (pderiv j p) * a i)) =
          (∑ j : σ, h j * eval a (pderiv j p)) * a i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      ring
    rw [hsum]
    ring

/-- Evaluation difference of a multivariate polynomial modulo an element. -/
lemma mv_eval_sub_dvd (p : MvPolynomial σ R) (a b : σ → R) (t : R)
    (h : ∀ j, t ∣ b j - a j) : t ∣ eval b p - eval a p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simpa [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p i hp =>
    have heq : eval b p * b i - eval a p * a i =
        (eval b p - eval a p) * b i + eval a p * (b i - a i) := by ring
    simp only [map_mul, eval_X]
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

/-- Derivative difference modulo an element. -/
lemma mv_pderiv_sub_dvd (p : MvPolynomial σ R) (j : σ) (a b : σ → R) (t : R)
    (h : ∀ i, t ∣ b i - a i) : t ∣ eval b (pderiv j p) - eval a (pderiv j p) :=
  mv_eval_sub_dvd (pderiv j p) a b t h

end Taylor

section Newton

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N : ℕ}

/-- Jacobian matrix of a polynomial system `F : Fin N → MvPolynomial (Fin N) O` at `x`. -/
def jacMat (F : Fin N → MvPolynomial (Fin N) O) (x : Fin N → O) :
    Matrix (Fin N) (Fin N) O :=
  Matrix.of fun i j => eval x (pderiv j (F i))

/-- Helper: extract `π`-adic limit from a Cauchy sequence in an `IsAdicComplete` DVR. -/
lemma dvr_cauchy_limit [IsAdicComplete (maximalIdeal O) O]
    {π : O} (hπ : Irreducible π) (f : ℕ → O)
    (hdiff : ∀ l, π ^ (l + 1) ∣ f (l + 1) - f l) :
    ∃ a : O, ∀ l, π ^ (l + 1) ∣ a - f l := by
  have hmax : maximalIdeal O = Ideal.span {π} := hπ.maximalIdeal_eq
  have hmod : ∀ l m, l ≤ m → π ^ (l + 1) ∣ f m - f l := by
    intro l m hlm
    induction hlm with
    | refl => simp
    | @step m hlm ih =>
      have hd : π ^ (l + 1) ∣ f (m + 1) - f m :=
        dvd_trans (pow_dvd_pow π (Nat.add_le_add_right hlm 1)) (hdiff m)
      simpa [sub_add_sub_cancel] using dvd_add hd ih
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      f m ≡ f n [SMOD (maximalIdeal O ^ m • (⊤ : Submodule O O))] := by
    intro m n hmn
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
    change f m - f n ∈ Ideal.map (RingHom.id O) (maximalIdeal O ^ m)
    rw [Ideal.map_id, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have h1 := dvd_trans (pow_dvd_pow π (Nat.le_succ m)) (hmod m n hmn)
    simpa [neg_sub] using dvd_neg.mpr h1
  obtain ⟨a, ha⟩ := IsAdicComplete.toIsPrecomplete.prec hcauchy
  refine ⟨a, fun l => ?_⟩
  have h1 := ha (l + 1)
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at h1
  change f (l + 1) - a ∈ Ideal.map (RingHom.id O) (maximalIdeal O ^ (l + 1)) at h1
  rw [Ideal.map_id, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  have h1' : π ^ (l + 1) ∣ a - f (l + 1) := by simpa [neg_sub] using dvd_neg.mpr h1
  simpa [sub_add_sub_cancel] using dvd_add h1' (hmod l (l + 1) (Nat.le_succ l))

/-- Helper: Hausdorff property in a DVR with uniformizer `π`. -/
lemma dvr_eq_zero_of_forall_pow_dvd [IsAdicComplete (maximalIdeal O) O]
    {π : O} (hπ : Irreducible π) {a : O} (h : ∀ l, π ^ l ∣ a) : a = 0 := by
  have hmax : maximalIdeal O = Ideal.span {π} := hπ.maximalIdeal_eq
  refine IsHausdorff.haus' (I := maximalIdeal O) a fun l => ?_
  rw [SModEq.zero, Ideal.smul_top_eq_map]
  change a ∈ Ideal.map (RingHom.id O) (maximalIdeal O ^ l)
  rw [Ideal.map_id, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h l

/-- Multivariate Newton lifting over a `π`-adically complete DVR. -/
theorem mv_newton_lift [IsAdicComplete (maximalIdeal O) O]
    {π : O} (hπ : Irreducible π)
    (F : Fin N → MvPolynomial (Fin N) O)
    (x₀ : Fin N → O)
    (hres : ∀ i, π ∣ eval x₀ (F i))
    (hjac : IsUnit (jacMat F x₀).det) :
    ∃ x : Fin N → O,
      (∀ i, eval x (F i) = 0) ∧
      (∀ j, π ∣ x j - x₀ j) ∧
      ∀ y : Fin N → O, (∀ i, eval y (F i) = 0) → (∀ j, π ∣ y j - x₀ j) → y = x := by
  classical
  have hπ0 : π ≠ 0 := hπ.ne_zero
  let M : Matrix (Fin N) (Fin N) O := (jacMat F x₀)⁻¹
  have hMJ : jacMat F x₀ * M = 1 := Matrix.mul_nonsing_inv _ hjac
  have hJM : M * jacMat F x₀ = 1 := Matrix.nonsing_inv_mul _ hjac
  have hstep : ∀ (l : ℕ) (hl : 1 ≤ l) (x : Fin N → O),
      (∀ i, π ^ l ∣ eval x (F i)) → (∀ j, π ∣ x j - x₀ j) →
      ∃ x' : Fin N → O,
        (∀ i, π ^ (l + 1) ∣ eval x' (F i)) ∧
        (∀ j, π ^ l ∣ x' j - x j) ∧
        (∀ j, π ∣ x' j - x₀ j) := by
    intro l hl x hx hdx
    choose u hu using hx
    let h : Fin N → O := fun j => -(M.mulVec u j)
    let x' : Fin N → O := x + (π ^ l) • h
    refine ⟨x', ?_, ?_, ?_⟩
    · intro i
      obtain ⟨r, hr⟩ := mv_taylor_one (F i) x h (π ^ l)
      have hsum_eq : ∑ j : Fin N, h j * eval x (pderiv j (F i)) =
          -(∑ j : Fin N, eval x (pderiv j (F i)) * M.mulVec u j) := by
        simp only [h, neg_mul, Finset.sum_neg_distrib, mul_comm]
      have hdvd_jac : ∀ j, π ∣ eval x (pderiv j (F i)) - jacMat F x₀ i j :=
        fun j => mv_pderiv_sub_dvd (F i) j x₀ x π hdx
      choose e he using hdvd_jac
      have hmain : (∑ j : Fin N, eval x (pderiv j (F i)) * M.mulVec u j) =
          u i + π * ∑ j : Fin N, e j * M.mulVec u j := by
        have h1 : ∀ j, eval x (pderiv j (F i)) = jacMat F x₀ i j + π * e j :=
          fun j => by rw [← he j]; ring
        simp_rw [h1, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        congr 1
        have hmv : (jacMat F x₀).mulVec (M.mulVec u) i = u i := by
          rw [Matrix.mulVec_mulVec, hMJ, Matrix.one_mulVec]
        exact hmv
      have hval : eval x' (F i) =
          π ^ (l + 1) * (-(∑ j : Fin N, e j * M.mulVec u j) + π ^ (l - 1) * r) := by
        have h2l : (π ^ l) ^ 2 = π ^ (l + 1) * π ^ (l - 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hr, hu i, hsum_eq, hmain, h2l]
        ring
      exact ⟨_, hval⟩
    · intro j
      exact ⟨h j, by simp [x', mul_comm]⟩
    · intro j
      have h1 : π ∣ π ^ l := dvd_pow_self π (by omega)
      have h2 : π ∣ x' j - x j := dvd_trans h1 ⟨h j, by simp [x', mul_comm]⟩
      simpa [sub_add_sub_cancel] using dvd_add h2 (hdx j)
  let seq : ∀ l : ℕ, {x : Fin N → O //
      (∀ i, π ^ (l + 1) ∣ eval x (F i)) ∧ (∀ j, π ∣ x j - x₀ j)} :=
    Nat.rec ⟨x₀, by simpa using hres, fun j => by simp⟩ fun l prev =>
      let ex := hstep (l + 1) (Nat.succ_pos l) prev.1 prev.2.1 prev.2.2
      ⟨Classical.choose ex, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2.2⟩
  have hseq_diff : ∀ l j, π ^ (l + 1) ∣ (seq (l + 1)).1 j - (seq l).1 j :=
    fun l j => (Classical.choose_spec (hstep (l + 1) (Nat.succ_pos l)
      (seq l).1 (seq l).2.1 (seq l).2.2)).2.1 j
  have hex_lim : ∀ j, ∃ a : O, ∀ l, π ^ (l + 1) ∣ a - (seq l).1 j :=
    fun j => dvr_cauchy_limit hπ (fun l => (seq l).1 j) (fun l => hseq_diff l j)
  choose x hx using hex_lim
  have hFx : ∀ i, eval x (F i) = 0 := fun i =>
    dvr_eq_zero_of_forall_pow_dvd hπ fun n => by
      have hd1 := mv_eval_sub_dvd (F i) (seq n).1 x (π ^ (n + 1)) (fun j => hx j n)
      have hd2 := (seq n).2.1 i
      exact dvd_trans (pow_dvd_pow π (Nat.le_succ n)) (by simpa [sub_add_cancel] using dvd_add hd1 hd2)
  have hdx : ∀ j, π ∣ x j - x₀ j := fun j => by
    have h0 : (seq 0).1 j = x₀ j := rfl
    simpa [h0] using hx j 0
  refine ⟨x, hFx, hdx, ?_⟩
  intro y hy hdy
  funext j
  apply sub_eq_zero.mp
  refine dvr_eq_zero_of_forall_pow_dvd hπ fun n => ?_
  suffices hall : ∀ l : ℕ, 1 ≤ l → ∀ k, π ^ l ∣ y k - x k by
    exact dvd_trans (pow_dvd_pow π (Nat.le_succ n)) (hall (n + 1) (Nat.succ_pos n) j)
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro k
    have hx' : π ∣ x₀ k - x k := by simpa [neg_sub] using dvd_neg.mpr (hdx k)
    simpa [sub_add_sub_cancel] using dvd_add (hdy k) hx'
  | succ l hl ih =>
    choose d hd using ih
    have hvec : ∀ i, π ∣ (jacMat F x₀).mulVec d i := by
      intro i
      obtain ⟨r, hr⟩ := mv_taylor_one (F i) x d (π ^ l)
      have hxeq : x + (π ^ l) • d = y := by
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hd k]
        ring
      rw [hxeq, hy i, hFx i, zero_add] at hr
      choose e he using fun k => mv_pderiv_sub_dvd (F i) k x₀ x π hdx
      have hsum : (∑ k, d k * eval x (pderiv k (F i))) =
          (jacMat F x₀).mulVec d i + π * ∑ k, e k * d k := by
        have h1 : ∀ k, eval x (pderiv k (F i)) = jacMat F x₀ i k + π * e k :=
          fun k => by dsimp only [jacMat, Matrix.of_apply]; rw [← he k]; ring
        simp_rw [h1, mul_add, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      have h2l : (π ^ l) ^ 2 = π ^ (l + 1) * π ^ (l - 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hsum, h2l] at hr
      have h0 : π ^ l * (jacMat F x₀).mulVec d i =
          π ^ l * (-(π * ((∑ k, e k * d k) + π ^ (l - 1) * r))) := by
        have hsucc : π ^ (l + 1) = π ^ l * π := pow_succ π l
        rw [hsucc] at hr
        linear_combination -hr
      have hdiv := mul_left_cancel₀ (pow_ne_zero l hπ0) h0
      exact ⟨-((∑ k, e k * d k) + π ^ (l - 1) * r), by rw [hdiv]; ring⟩
    intro k
    choose w hw using hvec
    have hmd : d k = M.mulVec ((jacMat F x₀).mulVec d) k := by
      have h1 := congrFun (Matrix.mulVec_mulVec d M (jacMat F x₀)) k
      rw [hJM, Matrix.one_mulVec] at h1
      exact h1.symm
    have hdk : d k = π * M.mulVec w k := by
      rw [hmd]
      change (∑ i, M k i * (jacMat F x₀).mulVec d i) = π * ∑ i, M k i * w i
      simp_rw [hw, mul_left_comm _ π, ← Finset.mul_sum]
    rw [hd k, hdk]
    exact ⟨M.mulVec w k, by ring⟩

end Newton

section GroupRigidity

/-- Elementary valuation rigidity: `M ^ m = 1` and `M ≡ 1 mod 𝔪_W` with `m` a unit in `W`
implies `M = 1` in `M_n(W)`. -/
lemma mat_eq_one_of_pow_eq_one {n m : ℕ}
    {R : Type} [Field R] {W : ValuationSubring R}
    (hWm : IsUnit (m : W))
    (M : Matrix (Fin n) (Fin n) W) (hpow : M ^ m = 1)
    (hmod : ∀ i j, M i j - (1 : Matrix (Fin n) (Fin n) W) i j ∈ IsLocalRing.maximalIdeal W) :
    M = 1 := by
  classical
  by_contra hne
  let A : Matrix (Fin n) (Fin n) W := M - 1
  have hA : A ≠ 0 := sub_ne_zero.mpr hne
  have hpow' : (1 + A) ^ m = 1 := by simpa [A] using hpow
  have hmax_ex : ∃ (i₀ j₀ : Fin n), A i₀ j₀ ≠ 0 ∧ ∀ i j, A i₀ j₀ ∣ A i j := by
    have hne_ex : ∃ p : Fin n × Fin n, A p.1 p.2 ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hA (Matrix.ext fun i j => hall (i, j))
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => A p.1 p.2 ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨p, hp⟩ := hne_ex; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hpick : ∀ T : Finset (Fin n × Fin n), T.Nonempty →
        ∃ p ∈ T, ∀ q ∈ T, A p.1 p.2 ∣ A q.1 q.2 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | @insert a s _ ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨b, hb, hbd⟩ := ih hs
          rcases ValuationRing.dvd_total (A a.1 a.2) (A b.1 b.2) with h | h
          · refine ⟨a, Finset.mem_insert_self _ _, fun q hq => ?_⟩
            rcases Finset.mem_insert.mp hq with rfl | hqs
            · exact dvd_refl _
            · exact dvd_trans h (hbd q hqs)
          · refine ⟨b, Finset.mem_insert_of_mem hb, fun q hq => ?_⟩
            rcases Finset.mem_insert.mp hq with rfl | hqs
            · exact h
            · exact hbd q hqs
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          exact ⟨a, Finset.mem_insert_self _ _, fun q hq => by rw [Finset.mem_singleton.mp hq]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hpick S hSne
    exact ⟨p₀.1, p₀.2, (Finset.mem_filter.mp hp₀).2, fun i j => by
      by_cases h0 : A i j = 0
      · rw [h0]; exact dvd_zero _
      · exact hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)⟩
  obtain ⟨i₀, j₀, ha0, hdiv⟩ := hmax_ex
  let a : W := A i₀ j₀
  have hamem : a ∈ IsLocalRing.maximalIdeal W := hmod i₀ j₀
  choose B hB using hdiv
  let Bm : Matrix (Fin n) (Fin n) W := Matrix.of B
  have hAB : A = a • Bm := Matrix.ext fun i j => hB i j
  have hB0 : Bm i₀ j₀ = 1 := by
    apply mul_left_cancel₀ ha0
    simpa [a, Bm] using (hB i₀ j₀).symm
  have hm1 : 1 ≤ m := by
    by_contra h0; push_neg at h0
    have : m = 0 := by omega
    subst this; simp at hWm
  have hexp : (1 + A) ^ m = 1 + (m : W) • A +
      ∑ k ∈ Finset.Icc 2 m, (Nat.choose m k : W) • A ^ k := by
    rw [add_comm 1 A, Commute.add_pow (Commute.one_right A)]
    have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      pow_one, Nat.choose_one_right, add_assoc]
    have hnat_mul : ∀ (c₀ : ℕ) (X : Matrix (Fin n) (Fin n) W),
        X * (c₀ : Matrix (Fin n) (Fin n) W) = (c₀ : W) • X := fun c₀ X =>
      Matrix.ext fun i j => by simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]
    rw [hnat_mul m A]
    refine congrArg (1 + ·) (congrArg ((m : W) • A + ·)
      (Finset.sum_congr rfl fun k _ => hnat_mul (m.choose k) (A ^ k)))
  rw [hpow'] at hexp
  have hzero : (m : W) • A + ∑ k ∈ Finset.Icc 2 m, (Nat.choose m k : W) • A ^ k = 0 := by
    have := congrArg (fun X => X - 1) hexp.symm
    simpa [add_assoc] using this
  have hfac : a • ((m : W) • Bm + a • ∑ k ∈ Finset.Icc 2 m,
      (Nat.choose m k : W) • (a ^ (k - 2) • Bm ^ k)) = 0 := by
    rw [smul_add, smul_comm a (m : W), ← hAB, smul_smul, Finset.smul_sum]
    convert hzero using 2
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [hAB, smul_pow]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hpow_a : a * a * a ^ (k - 2) = a ^ k := by
      rw [← sq, ← pow_add]; congr 1; omega
    calc a * a * ((Nat.choose m k : W) * (a ^ (k - 2) * (Bm ^ k) i j))
        = (Nat.choose m k : W) * ((a * a * a ^ (k - 2)) * (Bm ^ k) i j) := by ring
      _ = (Nat.choose m k : W) * (a ^ k * (Bm ^ k) i j) := by rw [hpow_a]
  have hinner : (m : W) • Bm + a • ∑ k ∈ Finset.Icc 2 m,
      (Nat.choose m k : W) • (a ^ (k - 2) • Bm ^ k) = 0 := by
    ext i j
    have h0 := (mul_eq_zero.mp (congrFun (congrFun hfac i) j)).resolve_left ha0
    exact congrArg Subtype.val h0
  have hent := congrFun (congrFun hinner i₀) j₀
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hB0, mul_one] at hent
  have hm_mem : (m : W) ∈ IsLocalRing.maximalIdeal W := by
    have heq : (m : W) = -(a * (∑ k ∈ Finset.Icc 2 m,
        (Nat.choose m k : W) • (a ^ (k - 2) • Bm ^ k)) i₀ j₀) := by linear_combination hent
    rw [heq]
    exact neg_mem (Ideal.mul_mem_right _ _ hamem)
  exact (IsLocalRing.notMem_maximalIdeal.mpr hWm) hm_mem

/-- Diagonal unit matrix from a family of units. -/
def diagUnit {R : Type} [CommRing R] {m : ℕ} (d : Fin m → Rˣ) :
    (Matrix (Fin m) (Fin m) R)ˣ where
  val := Matrix.diagonal fun i => (d i : R)
  inv := Matrix.diagonal fun i => (((d i)⁻¹ : Rˣ) : R)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [Matrix.diagonal_one]

/-- Helper: `IsUnit x ↔ residue O x ≠ 0` in a local ring. -/
lemma isUnit_iff_res_ne {O : Type} [CommRing O] [IsLocalRing O] (x : O) :
    IsUnit x ↔ residue O x ≠ 0 := by
  rw [ne_eq]
  change IsUnit x ↔ ¬ Ideal.Quotient.mk (maximalIdeal O) x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, notMem_maximalIdeal]

/-- Helper: character sum of a root of unity mod `𝔪_O`. -/
lemma char_sum_zmod {O : Type} [CommRing O] [IsLocalRing O]
    {N : ℕ} [NeZero N] (hN : 0 < N) (ζ : Oˣ) (hζpow : ζ ^ N = 1)
    (hζ : ∀ k : ℕ, residue O ((ζ : O) ^ k) = 1 ↔ N ∣ k) (e : ℤ) :
    (∑ g : ZMod N, residue O (((ζ ^ (e * (g.val : ℤ)) : Oˣ) : O))) =
      if (N : ℤ) ∣ e then (N : ResidueField O) else 0 := by
  classical
  have hunit_pow : ∀ k : ℤ, ((ζ ^ k : Oˣ) : O) = ((ζ ^ (Int.emod k (N : ℤ)).toNat : Oˣ) : O) := by
    intro k
    have hN0 : (N : ℤ) ≠ 0 := by omega
    have hdiv : k = (N : ℤ) * (k / (N : ℤ)) + Int.emod k (N : ℤ) := (Int.mul_ediv_add_emod k N).symm
    have hnn : 0 ≤ Int.emod k (N : ℤ) := Int.emod_nonneg k hN0
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hζpow, one_zpow, one_mul]
    congr 1
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  by_cases hdiv : (N : ℤ) ∣ e
  · rw [if_pos hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    have hterm : ∀ g : ZMod N, residue O (((ζ ^ ((N : ℤ) * q * (g.val : ℤ)) : Oˣ) : O)) = 1 := by
      intro g
      rw [show (N : ℤ) * q * (g.val : ℤ) = (N : ℤ) * (q * (g.val : ℤ)) by ring,
        zpow_mul, zpow_natCast, hζpow, one_zpow, Units.val_one, map_one]
    simp_rw [hterm]
    simp [ZMod.card]
  · rw [if_neg hdiv]
    let c : ResidueField O := residue O (((ζ ^ e : Oˣ) : O))
    have hpow_c : c ^ N = 1 := by
      dsimp only [c]
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
        mul_comm, zpow_mul, zpow_natCast, hζpow, one_zpow, Units.val_one, map_one]
    have hc_ne : c ≠ 1 := by
      intro hc1
      have hN0 : (N : ℤ) ≠ 0 := by omega
      have hnn : 0 ≤ Int.emod e (N : ℤ) := Int.emod_nonneg e hN0
      have hlt : Int.emod e (N : ℤ) < N := Int.emod_lt_of_pos e (by omega)
      have heq : residue O ((ζ : O) ^ (Int.emod e (N : ℤ)).toNat) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← hunit_pow e]
        exact hc1
      have hdvdN : N ∣ (Int.emod e (N : ℤ)).toNat := (hζ _).mp heq
      have hzero : (Int.emod e (N : ℤ)).toNat = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN (by omega)
      have he0 : Int.emod e (N : ℤ) = 0 := by
        have := Int.toNat_of_nonneg hnn; rw [hzero] at this; exact this.symm
      exact hdiv (Int.dvd_of_emod_eq_zero he0)
    have hsum_eq : (∑ g : ZMod N, residue O (((ζ ^ (e * (g.val : ℤ)) : Oˣ) : O))) =
        ∑ k ∈ Finset.range N, c ^ k := by
      refine Finset.sum_bij (fun g _ => g.val)
        (fun g _ => Finset.mem_range.mpr (ZMod.val_lt g))
        (fun g₁ _ g₂ _ h => ZMod.val_injective N h)
        (fun k hk => ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun g _ => ?_)
      dsimp only [c]
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    rw [hsum_eq]
    have hgeom : (c - 1) * ∑ k ∈ Finset.range N, c ^ k = c ^ N - 1 := mul_geom_sum c N
    rw [hpow_c, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hc_ne)

/-- Diagonalize a commuting representation of `Multiplicative (Fin r → ZMod N)` over a local ring
`O` containing a primitive `N`-th root of unity `ζ`, using orthogonal idempotents. -/
lemma diag_of_comm_zmod {O : Type} [CommRing O] [IsLocalRing O]
    {m r N : ℕ} (hN : 0 < N) (hNu : IsUnit (N : O))
    (ζ : Oˣ) (hζpow : ζ ^ N = 1)
    (hζ : ∀ k : ℕ, residue O ((ζ : O) ^ k) = 1 ↔ N ∣ k)
    (w : Fin m → Fin r → ℤ)
    (hw_sep : ∀ i j, (∀ a : Fin r, (N : ℤ) ∣ w i a - w j a) → w i = w j)
    (ρ : Multiplicative (Fin r → ZMod N) →* (Matrix (Fin m) (Fin m) O)ˣ)
    (hmod : ∀ (g : Fin r → ZMod N) i j,
      residue O ((ρ (Multiplicative.ofAdd g)).val i j) =
        if i = j then residue O (((∏ a : Fin r, ζ ^ (w i a * (g a).val) : Oˣ) : O)) else 0) :
    ∃ u : (Matrix (Fin m) (Fin m) O)ˣ,
      (∀ i j, residue O (u.val i j) = if i = j then 1 else 0) ∧
      ∀ g : Fin r → ZMod N, u⁻¹ * ρ (Multiplicative.ofAdd g) * u =
        diagUnit fun i => ∏ a : Fin r, ζ ^ (w i a * (g a).val) := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  let χ : (Fin r → ℤ) → (Fin r → ZMod N) → Oˣ :=
    fun v g => ∏ a : Fin r, ζ ^ (v a * (g a).val)
  have hχ_add : ∀ v g h, χ v (g + h) = χ v g * χ v h := by
    intro v g h
    simp only [χ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← zpow_add]
    have hmod_val : ((g a + h a).val : ℤ) ≡ (g a).val + (h a).val [ZMOD (N : ℤ)] := by
      change (((g a + h a).val : ℕ) : ℤ) ≡ (((g a).val + (h a).val : ℕ) : ℤ) [ZMOD (N : ℤ)]
      rw [ZMod.val_add, Int.natCast_mod]
      exact Int.mod_modEq _ _
    obtain ⟨q, hq⟩ := hmod_val.symm.dvd
    change ζ ^ (v a * ((g a + h a).val : ℤ)) = _
    rw [show ((g a + h a).val : ℤ) = (g a).val + (h a).val + (N : ℤ) * q by
      have : ((g a + h a).val : ℤ) - ((g a).val + (h a).val) = (N : ℤ) * q := by
        simpa [sub_eq_iff_eq_add] using hq
      linarith]
    rw [show v a * (((g a).val : ℤ) + ((h a).val : ℤ) + (N : ℤ) * q) =
      (v a * ((g a).val : ℤ) + v a * ((h a).val : ℤ)) + (N : ℤ) * (v a * q) by ring]
    rw [zpow_add, zpow_mul, show ζ ^ (N : ℤ) = 1 by rw [zpow_natCast, hζpow],
      one_zpow, mul_one]
  let invN : O := ↑((hNu.unit⁻¹) ^ r)
  have hinvN : invN * (N : O) ^ r = 1 := by
    dsimp only [invN]
    have h1 : (↑(hNu.unit⁻¹) : O) * (N : O) = 1 := by
      simpa only [IsUnit.unit_spec] using Units.inv_mul hNu.unit
    rw [Units.val_pow_eq_pow_val, ← mul_pow, h1, one_pow]
  let e : (Fin r → ℤ) → Matrix (Fin m) (Fin m) O :=
    fun v => invN • ∑ g : Fin r → ZMod N, (((χ v g)⁻¹ : Oˣ) : O) •
      (ρ (Multiplicative.ofAdd g)).val
  have heig : ∀ (h : Fin r → ZMod N) v,
      (ρ (Multiplicative.ofAdd h)).val * e v = ((χ v h : Oˣ) : O) • e v := by
    intro h v
    dsimp only [e]
    rw [Matrix.mul_smul, smul_comm (((χ v h : Oˣ) : O)) invN, Matrix.mul_sum]
    rw [show (((χ v h : Oˣ) : O)) • ∑ g : Fin r → ZMod N, (((χ v g)⁻¹ : Oˣ) : O) •
        (ρ (Multiplicative.ofAdd g)).val =
        ∑ g : Fin r → ZMod N, (((χ v h : Oˣ) : O)) • ((((χ v g)⁻¹ : Oˣ) : O) •
          (ρ (Multiplicative.ofAdd g)).val) from Finset.smul_sum]
    apply congrArg (invN • ·)
    refine Finset.sum_bij (fun g _ => h + g) (fun _ _ => Finset.mem_univ _)
      (fun g₁ _ g₂ _ he => add_left_cancel he)
      (fun g _ => ⟨g - h, Finset.mem_univ _, by abel⟩)
      (fun g _ => ?_)
    rw [Matrix.mul_smul, smul_smul]
    have hmul : (ρ (Multiplicative.ofAdd h)).val * (ρ (Multiplicative.ofAdd g)).val =
        (ρ (Multiplicative.ofAdd (h + g))).val := by
      rw [← Units.val_mul, ← map_mul]
      rfl
    rw [hmul]
    congr 1
    have hch : (χ v g)⁻¹ = χ v h * (χ v (h + g))⁻¹ := by
      rw [hχ_add, mul_inv_rev, mul_comm (χ v g)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← Units.val_mul, ← hch]
  have he_mod : ∀ (k : Fin m) (i j : Fin m), residue O (e (w k) i j) =
      if i = j ∧ w i = w k then 1 else 0 := by
    intro k i j
    have hsum : residue O (e (w k) i j) =
        residue O invN * ∑ g : Fin r → ZMod N,
          residue O (((χ (w k) g)⁻¹ : Oˣ) : O) *
            residue O ((ρ (Multiplicative.ofAdd g)).val i j) := by
      dsimp only [e]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_sum]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp only [hmod, ↓reduceIte, true_and]
      have hprod_sum : (∑ g : Fin r → ZMod N,
          residue O (((χ (w k) g)⁻¹ : Oˣ) : O) * residue O (((χ (w i) g : Oˣ) : O))) =
          ∏ a : Fin r, ∑ x : ZMod N,
            residue O (((ζ ^ ((w i a - w k a) * (x.val : ℤ)) : Oˣ) : O)) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← map_mul, ← Units.val_mul]
        have hch_eq : (χ (w k) g)⁻¹ * χ (w i) g =
            ∏ a : Fin r, ζ ^ ((w i a - w k a) * (g a).val) := by
          simp only [χ, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [← zpow_neg, ← zpow_add]; congr 1; ring
        rw [hch_eq, Units.coe_prod, map_prod]
      rw [hprod_sum]
      simp_rw [char_sum_zmod hN ζ hζpow hζ]
      by_cases hwv : ∀ a : Fin r, (N : ℤ) ∣ w i a - w k a
      · have hsimp : (∏ a : Fin r, if (N : ℤ) ∣ w i a - w k a then (N : ResidueField O) else 0) =
            (N : ResidueField O) ^ r := by simp [hwv]
        rw [hsimp]
        have h1 : residue O invN * (N : ResidueField O) ^ r = 1 := by
          rw [show (N : ResidueField O) = residue O (N : O) from (map_natCast _ _).symm,
            ← map_pow, ← map_mul, hinvN, map_one]
        rw [h1, if_pos (hw_sep i k hwv)]
      · push_neg at hwv
        obtain ⟨a₀, ha₀⟩ := hwv
        have hprod0 : (∏ a : Fin r, if (N : ℤ) ∣ w i a - w k a then (N : ResidueField O) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a₀) (if_neg ha₀)
        have hne : w i ≠ w k := fun he => ha₀ (by rw [he, sub_self]; exact dvd_zero _)
        rw [hprod0, mul_zero, if_neg hne]
    · simp only [hmod, hij, ↓reduceIte, mul_zero, Finset.sum_const_zero, false_and]
  let umat : Matrix (Fin m) (Fin m) O := Matrix.of fun i j => e (w j) i j
  have humat_mod : ∀ i j, residue O (umat i j) = if i = j then 1 else 0 := by
    intro i j
    change residue O (e (w j) i j) = _
    rw [he_mod j i j]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hdet_unit : IsUnit umat.det := by
    rw [isUnit_iff_res_ne]
    have hm : (residue O).mapMatrix umat = 1 := by
      ext i j; simpa [Matrix.one_apply] using humat_mod i j
    rw [RingHom.map_det, hm, Matrix.det_one]
    exact one_ne_zero
  let u : (Matrix (Fin m) (Fin m) O)ˣ :=
    { val := umat
      inv := umat⁻¹
      val_inv := Matrix.mul_nonsing_inv umat hdet_unit
      inv_val := Matrix.nonsing_inv_mul umat hdet_unit }
  refine ⟨u, humat_mod, fun g => ?_⟩
  apply Units.ext
  change umat⁻¹ * (ρ (Multiplicative.ofAdd g)).val * umat =
    Matrix.diagonal fun i => ((χ (w i) g : Oˣ) : O)
  rw [mul_assoc, eq_comm]
  have hcomm : (ρ (Multiplicative.ofAdd g)).val * umat =
      umat * Matrix.diagonal fun i => ((χ (w i) g : Oˣ) : O) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have := congrFun (congrFun (heig g (w j)) i) j
    simpa [umat, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using this
  rw [hcomm, ← mul_assoc, Matrix.nonsing_inv_mul umat hdet_unit, one_mul]

/-- Construct a unit `1 + t • A` in `M_m(O)` whenever `t ∈ 𝔪_O`. -/
def unitOneAdd {O : Type} [CommRing O] [IsLocalRing O] {m : ℕ}
    {t : O} (ht : t ∈ maximalIdeal O) (A : Matrix (Fin m) (Fin m) O) :
    (Matrix (Fin m) (Fin m) O)ˣ :=
  let M : Matrix (Fin m) (Fin m) O := 1 + t • A
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_res_ne]
    have hm : (residue O).mapMatrix M = 1 := by
      ext i j
      have htz : residue O t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
      simp [M, Matrix.one_apply, htz]
    rw [RingHom.map_det, hm, Matrix.det_one]
    exact one_ne_zero
  { val := M
    inv := M⁻¹
    val_inv := Matrix.mul_nonsing_inv M hdet
    inv_val := Matrix.nonsing_inv_mul M hdet }

/-- Helper: `(unitOneAdd ht A).inv ≡ 1 - t • A mod t^2`. -/
lemma unitOneAdd_inv_dvd {O : Type} [CommRing O] [IsLocalRing O] {m : ℕ}
    {t : O} (ht : t ∈ maximalIdeal O) (A : Matrix (Fin m) (Fin m) O) (i j : Fin m) :
    t ^ 2 ∣ ((unitOneAdd ht A)⁻¹).val i j - ((1 : Matrix (Fin m) (Fin m) O) - t • A) i j := by
  let U := unitOneAdd ht A
  have h1 : (1 - t • A) * U.val = 1 - t ^ 2 • (A * A) := by
    change (1 - t • A) * (1 + t • A) = 1 - t ^ 2 • (A * A)
    simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← sq]; abel
  have h2 : (U⁻¹).val - (1 - t • A) = t ^ 2 • ((A * A) * (U⁻¹).val) := by
    have hstep := congrArg (fun X => X * (U⁻¹).val) h1
    rw [mul_assoc, show U.val * (U⁻¹).val = 1 from U.val_inv, mul_one,
      sub_mul, one_mul, Matrix.smul_mul] at hstep
    calc (U⁻¹).val - (1 - t • A)
        = (U⁻¹).val - ((U⁻¹).val - t ^ 2 • ((A * A) * (U⁻¹).val)) := by rw [← hstep]
      _ = t ^ 2 • ((A * A) * (U⁻¹).val) := by abel
  have hent := congrFun (congrFun h2 i) j
  rw [Matrix.sub_apply] at hent
  rw [hent, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- Coordinatewise `π^l` congruence on matrices. -/
def MatCong {O : Type} [CommRing O] {m : ℕ} (t : O) (A B : Matrix (Fin m) (Fin m) O) : Prop :=
  ∀ i j, t ∣ A i j - B i j

lemma MatCong.refl {O : Type} [CommRing O] {m : ℕ} (t : O) (A : Matrix (Fin m) (Fin m) O) :
    MatCong t A A := fun i j => by simp

lemma MatCong.symm {O : Type} [CommRing O] {m : ℕ} {t : O} {A B : Matrix (Fin m) (Fin m) O}
    (h : MatCong t A B) : MatCong t B A := fun i j => by
  simpa [neg_sub] using dvd_neg.mpr (h i j)

lemma MatCong.trans {O : Type} [CommRing O] {m : ℕ} {t : O} {A B C : Matrix (Fin m) (Fin m) O}
    (h1 : MatCong t A B) (h2 : MatCong t B C) : MatCong t A C := fun i j => by
  simpa [sub_add_sub_cancel] using dvd_add (h1 i j) (h2 i j)

lemma MatCong.of_dvd {O : Type} [CommRing O] {m : ℕ} {t₁ t₂ : O} {A B : Matrix (Fin m) (Fin m) O}
    (ht : t₁ ∣ t₂) (h : MatCong t₂ A B) : MatCong t₁ A B := fun i j => dvd_trans ht (h i j)

lemma MatCong.add {O : Type} [CommRing O] {m : ℕ} {t : O} {A B C D : Matrix (Fin m) (Fin m) O}
    (h1 : MatCong t A B) (h2 : MatCong t C D) : MatCong t (A + C) (B + D) := fun i j => by
  simpa [Matrix.add_apply, add_sub_add_comm] using dvd_add (h1 i j) (h2 i j)

lemma MatCong.sub {O : Type} [CommRing O] {m : ℕ} {t : O} {A B C D : Matrix (Fin m) (Fin m) O}
    (h1 : MatCong t A B) (h2 : MatCong t C D) : MatCong t (A - C) (B - D) := fun i j => by
  simpa [Matrix.sub_apply, sub_sub_sub_comm] using dvd_sub (h1 i j) (h2 i j)

lemma MatCong.mul {O : Type} [CommRing O] {m : ℕ} {t : O} {A B C D : Matrix (Fin m) (Fin m) O}
    (h1 : MatCong t A B) (h2 : MatCong t C D) : MatCong t (A * C) (B * D) := fun i j => by
  have heq : (A * C) i j - (B * D) i j =
      ∑ k : Fin m, ((A i k - B i k) * C k j + B i k * (C k j - D k j)) := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  exact Finset.dvd_sum fun k _ => dvd_add (dvd_mul_of_dvd_left (h1 i k) _)
    (dvd_mul_of_dvd_right (h2 k j) _)

lemma MatCong.smul {O : Type} [CommRing O] {m : ℕ} {t : O} (c : O) {A B : Matrix (Fin m) (Fin m) O}
    (h : MatCong t A B) : MatCong t (c • A) (c • B) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub]
  exact dvd_mul_of_dvd_right (h i j) _

lemma MatCong.inv_unit {O : Type} [CommRing O] {m : ℕ} {t : O}
    {x y : (Matrix (Fin m) (Fin m) O)ˣ} (h : MatCong t x.val y.val) :
    MatCong t (x⁻¹).val (y⁻¹).val := by
  have heq : (x⁻¹).val - (y⁻¹).val = (y⁻¹).val * (y.val - x.val) * (x⁻¹).val := by
    have h1 : (y⁻¹).val * y.val = 1 := y.inv_val
    have h2 : x.val * (x⁻¹).val = 1 := x.val_inv
    simp only [mul_sub, sub_mul, h1, one_mul, mul_assoc, h2, mul_one]
  intro i j
  have h1 : MatCong t (y.val - x.val) 0 := fun a b => by
    simpa [Matrix.sub_apply] using h.symm a b
  have h2 : MatCong t ((y⁻¹).val * (y.val - x.val) * (x⁻¹).val) 0 := by
    simpa using ((MatCong.refl t (y⁻¹).val).mul h1).mul (MatCong.refl t (x⁻¹).val)
  have h3 := h2 i j
  rw [← heq, Matrix.sub_apply, Matrix.zero_apply, sub_zero] at h3
  exact h3

/-- Extract matrix `C` such that `A = 1 + π^l • C` when `A ≡ 1 mod π^l`. -/
lemma mat_extract_quot {O : Type} [CommRing O] {m l : ℕ} {π : O}
    {A : Matrix (Fin m) (Fin m) O} (h : MatCong (π ^ l) A 1) :
    ∃ C : Matrix (Fin m) (Fin m) O, A = 1 + π ^ l • C := by
  choose f hf using h
  refine ⟨Matrix.of f, Matrix.ext fun i j => ?_⟩
  have := hf i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  linear_combination this

/-- Uniqueness mod `π` of `C` in `1 + π^l • C ≡ 1 + π^l • D mod π^(l+1)`. -/
lemma mat_cancel_pow {O : Type} [CommRing O] [IsDomain O] {m l : ℕ} {π : O} (hπ : π ≠ 0)
    {C D : Matrix (Fin m) (Fin m) O}
    (h : MatCong (π ^ (l + 1)) (1 + π ^ l • C) (1 + π ^ l • D)) :
    MatCong π C D := by
  intro i j
  obtain ⟨r, hr⟩ := h i j
  have heq : π ^ l * (C i j - D i j) = π ^ l * (π * r) := by
    have h1 : (1 + π ^ l • C) i j - (1 + π ^ l • D) i j = π ^ l * (C i j - D i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [← h1, hr, pow_succ]; ring
  exact ⟨r, mul_left_cancel₀ (pow_ne_zero l hπ) heq⟩

end GroupRigidity

end
end V4UMPA
