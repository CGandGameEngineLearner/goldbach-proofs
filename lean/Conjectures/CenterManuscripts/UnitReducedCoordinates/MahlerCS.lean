import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiTools
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiCapelli
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiMain
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerLowerBound

namespace UnitReducedCoordinates

open LehmerDobrowolski

/-! ### Tight Cantor–Straus Matrix Inequality (exact primes + exact `r`-factorial bound) -/

lemma choose_le_exp_div_pow_r (N r j : ℕ) (hj : j < N) :
    (Nat.choose j r : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (max 1 r : ℝ)) ^ r := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hmax : (max 1 r : ℝ) = (r : ℝ) := max_eq_right (by exact_mod_cast hr_pos)
    have hch_le : (Nat.choose j r : ℝ) ≤ (Nat.choose N r : ℝ) := by
      exact_mod_cast Nat.choose_le_choose r (le_of_lt hj)
    have hr_R_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hch_fac : (Nat.choose N r : ℝ) * (r.factorial : ℝ) ≤ (N : ℝ) ^ r := by
      exact_mod_cast (show Nat.choose N r * r.factorial ≤ N ^ r by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_mul_le_self _ _).trans (Nat.descFactorial_le_pow N r))
    have hexp_term : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (r : ℝ) (by positivity) r
      exact h
    rw [hmax]
    calc (Nat.choose j r : ℝ) ≤ (Nat.choose N r : ℝ) := hch_le
      _ ≤ (N : ℝ) ^ r / (r.factorial : ℝ) := (le_div_iff₀ hfact_pos).mpr hch_fac
      _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((N : ℝ) / (r : ℝ)) ^ r := by
            rw [div_pow]; field_simp [hr_R_pos.ne', hfact_pos.ne']
      _ ≤ Real.exp (r : ℝ) * ((N : ℝ) / (r : ℝ)) ^ r :=
            mul_le_mul_of_nonneg_right hexp_term (by positivity)
      _ = (Real.exp 1 * (N : ℝ) / (r : ℝ)) ^ r := by
            rw [show (r : ℝ) = (r : ℝ) * 1 by ring, Real.exp_nat_mul, ← mul_pow]; congr 1; ring

/-- Exact factorial binomial bound: `choose j r ≤ N^r / r!` for `j < N`. -/
lemma choose_le_pow_div_factorial (N r j : ℕ) (hj : j < N) :
    (Nat.choose j r : ℝ) ≤ (N : ℝ) ^ r / (r.factorial : ℝ) := by
  have hch_le : (Nat.choose j r : ℝ) ≤ (Nat.choose N r : ℝ) := by
    exact_mod_cast Nat.choose_le_choose r (le_of_lt hj)
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hch_fac : (Nat.choose N r : ℝ) * (r.factorial : ℝ) ≤ (N : ℝ) ^ r := by
    exact_mod_cast (show Nat.choose N r * r.factorial ≤ N ^ r by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_mul_le_self _ _).trans (Nat.descFactorial_le_pow N r))
  exact hch_le.trans ((le_div_iff₀ hfact_pos).mpr hch_fac)

private lemma prod_le_prod_nonneg {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (hle : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hf0 := h0 x (Finset.mem_insert_self x s)
    have hfx := hle x (Finset.mem_insert_self x s)
    have hsf0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfx (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))) hsf0 (hf0.trans hfx)

/-- Tight Cantor–Straus determinant inequality using exact `∏ primes t`, `∑ primes t`,
and exact `r!` binomial bounds. -/
lemma cantor_straus_tight_log_fact (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hM : 1 < mahler Q) (k s : ℕ) (hd_pos : 0 < Q.natDegree) (hk_pos : 1 ≤ k)
    (primes : Fin s → ℕ) (hprimes_inj : Function.Injective primes)
    (hprimes_prime : ∀ t : Fin s, (primes t).Prime)
    (hnodup_t : ∀ t : Fin s, ((powRootsPoly Q (primes t)).map (Int.castRingHom ℂ)).roots.Nodup) :
    let N : ℕ := Q.natDegree * (k + s)
    2 * (k : ℝ) * (∑ t : Fin s, Real.log (primes t : ℝ)) ≤
      ((k + s : ℕ) : ℝ) * Real.log (N : ℝ) +
      2 * (∑ r : Fin k, ((r.1 : ℝ) * Real.log (N : ℝ) - Real.log (r.1.factorial : ℝ))) +
      2 * ((k + s : ℕ) : ℝ) * ((k + ∑ t : Fin s, primes t : ℕ) : ℝ) * Real.log (mahler Q) := by
  set d := Q.natDegree
  set N := d * (k + s)
  let primesNat : ℕ → ℕ := fun m => if h : m < s then primes ⟨m, h⟩ else 2
  obtain ⟨α, hα_roots, hα_prod⟩ := monic_exists_root_enum Q hQmon
  have hα_nodup : (Q.map (Int.castRingHom ℂ)).roots.Nodup := monic_irreducible_roots_nodup Q hQmon hQirr
  have hα_inj : Function.Injective α := by
    rw [hα_roots] at hα_nodup; intro a b hab; by_contra hne
    have hsplit : Finset.univ.val = b ::ₘ Finset.univ.val.erase b :=
      (Multiset.cons_erase (Finset.mem_univ b)).symm
    rw [hsplit, Multiset.map_cons, Multiset.nodup_cons] at hα_nodup
    exact hα_nodup.1 (hab ▸ Multiset.mem_map_of_mem α (by rw [Multiset.mem_erase_of_ne hne]; exact Finset.mem_univ a))
  have hα_mem : ∀ a : Fin d, α a ∈ (Q.map (Int.castRingHom ℂ)).roots := fun a => by
    rw [hα_roots]; exact Multiset.mem_map_of_mem α (Finset.mem_univ a)
  have hpow_inj : ∀ t : Fin s, Function.Injective (fun a : Fin d => (α a) ^ (primes t)) := by
    intro t; have hnod := hnodup_t t
    rw [powRootsPoly_roots Q hQmon (primes t) (hprimes_prime t).pos, hα_roots, Multiset.map_map] at hnod
    intro a b hab; by_contra hne
    have hsplit : Finset.univ.val = b ::ₘ Finset.univ.val.erase b :=
      (Multiset.cons_erase (Finset.mem_univ b)).symm
    rw [hsplit, Multiset.map_cons, Multiset.nodup_cons] at hnod
    have hmem : (α a) ^ primes t ∈ Multiset.map ((fun z : ℂ => z ^ primes t) ∘ α) (Finset.univ.val.erase b) :=
      Multiset.mem_map_of_mem ((fun z : ℂ => z ^ primes t) ∘ α)
        (by rw [Multiset.mem_erase_of_ne hne]; exact Finset.mem_univ a)
    dsimp at hab
    rw [hab] at hmem
    exact hnod.1 hmem
  have hdisj_Q : ∀ (t : Fin s) (a b : Fin d), (α a) ^ (primes t) ≠ α b := fun t a b =>
    no_root_eq_prime_pow Q hQmon hQirr hM (primes t) (hprimes_prime t).two_le (α a) (α b) (hα_mem a) (hα_mem b)
  have hdisj_PQ : ∀ (t u : Fin s), t ≠ u → ∀ a b : Fin d, (α a) ^ (primes t) ≠ (α b) ^ (primes u) :=
    fun t u htu a b => no_prime_pow_eq_other_prime_pow Q hQmon hQirr hM (primes t) (primes u)
      (hprimes_prime t).pos (hprimes_prime u).pos (fun h => htu (hprimes_inj h)) (α a) (α b) (hα_mem a) (hα_mem b)
  let eN : Fin d × Fin (k + s) ≃ Fin N := finProdFinEquiv
  let pts : Fin N → ℂ := fun i => let p := eN.symm i; if p.2.1 < k then α p.1 else (α p.1) ^ (primesNat (p.2.1 - k))
  let ord : Fin N → ℕ := fun i => let p := eN.symm i; if p.2.1 < k then p.2.1 else 0
  have hpts_ord_inj : Function.Injective (fun i => (pts i, ord i)) := by
    intro i₁ i₂ heq
    have hpt := congrArg Prod.fst heq; have hord := congrArg Prod.snd heq
    refine eN.symm.injective ?_
    rcases h1 : eN.symm i₁ with ⟨a₁, r₁⟩; rcases h2 : eN.symm i₂ with ⟨a₂, r₂⟩
    dsimp only [pts, ord] at hpt hord; rw [h1, h2] at hpt hord
    by_cases hr1 : r₁.1 < k <;> by_cases hr2 : r₂.1 < k
    · simp only [hr1, hr2, ↓reduceIte] at hpt hord; exact Prod.ext (hα_inj hpt) (Fin.ext hord)
    · simp only [hr1, hr2, ↓reduceIte] at hpt
      have hlt2 : r₂.1 - k < s := by omega
      simp only [primesNat, hlt2, ↓reduceDIte] at hpt
      exact absurd hpt.symm (hdisj_Q ⟨r₂.1 - k, hlt2⟩ a₂ a₁)
    · simp only [hr1, hr2, ↓reduceIte] at hpt
      have hlt1 : r₁.1 - k < s := by omega
      simp only [primesNat, hlt1, ↓reduceDIte] at hpt
      exact absurd hpt (hdisj_Q ⟨r₁.1 - k, hlt1⟩ a₁ a₂)
    · simp only [hr1, hr2, ↓reduceIte] at hpt
      have hlt1 : r₁.1 - k < s := by omega
      have hlt2 : r₂.1 - k < s := by omega
      simp only [primesNat, hlt1, hlt2, ↓reduceDIte] at hpt
      by_cases ht : (⟨r₁.1 - k, hlt1⟩ : Fin s) = ⟨r₂.1 - k, hlt2⟩
      · have hreq : r₁.1 = r₂.1 := by have := congrArg Fin.val ht; dsimp at this; omega
        rw [ht] at hpt; exact Prod.ext (hpow_inj ⟨r₂.1 - k, hlt2⟩ hpt) (Fin.ext hreq)
      · exact absurd hpt (hdisj_PQ ⟨r₁.1 - k, hlt1⟩ ⟨r₂.1 - k, hlt2⟩ ht a₁ a₂)
  have hdown : ∀ i r, r < ord i → ∃ j, pts j = pts i ∧ ord j = r := by
    intro i r hr
    rcases h1 : eN.symm i with ⟨a, r'⟩
    dsimp only [ord] at hr
    rw [h1] at hr
    by_cases hlt : r'.1 < k
    · simp only [hlt, ↓reduceIte] at hr
      let j := eN (a, ⟨r, by omega⟩)
      refine ⟨j, ?_, ?_⟩
      · dsimp only [pts, j]
        rw [Equiv.symm_apply_apply, h1]
        have hrk : r < k := by omega
        simp [hrk, hlt]
      · dsimp only [ord, j]
        rw [Equiv.symm_apply_apply]
        have hrk : r < k := by omega
        simp [hrk]
    · simp only [hlt, ↓reduceIte] at hr
      omega
  let W : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j => (Nat.choose j.1 (ord i) : ℂ) * (pts i) ^ (j.1 - ord i)
  have hvand := confluent_vandermonde_norm_det_sq N pts ord hpts_ord_inj hdown
  -- Use the exact same `hblock_ge1` factorization as `DobrowolskiMain.lean`!
  have hblock_ge1 : (∏ t : Fin s, (primes t : ℝ)) ^ (2 * k * d) ≤ ‖W.det‖ ^ 2 := by
    have hdet_eq : ‖W.det‖ ^ 2 =
        ∏ i : Fin N, ∏ j : Fin N, if pts i ≠ pts j then ‖pts i - pts j‖ else 1 := by
      rw [hvand]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_filter]
    rw [hdet_eq]
    have hsplit : (∏ i : Fin N, ∏ j : Fin N, if pts i ≠ pts j then ‖pts i - pts j‖ else 1) =
        ((∏ _r₁ : Fin k, ∏ _r₂ : Fin k, ∏ a : Fin d, ∏ b : Fin d,
            if α a ≠ α b then ‖α a - α b‖ else 1) *
         (∏ _r : Fin k, ∏ t : Fin s, ∏ a : Fin d, ∏ b : Fin d,
            ‖α a - (α b) ^ (primes t)‖)) *
        ((∏ t : Fin s, ∏ _r : Fin k, ∏ a : Fin d, ∏ b : Fin d,
            ‖(α a) ^ (primes t) - α b‖) *
         (∏ t : Fin s, ∏ u : Fin s, ∏ a : Fin d, ∏ b : Fin d,
            if (α a) ^ (primes t) ≠ (α b) ^ (primes u) then ‖(α a) ^ (primes t) - (α b) ^ (primes u)‖ else 1)) := by
      have houter : ∀ f : Fin N → ℝ, (∏ i : Fin N, f i) =
          (∏ r : Fin k, ∏ a : Fin d, f (eN (a, Fin.castAdd s r))) *
          (∏ t : Fin s, ∏ a : Fin d, f (eN (a, Fin.natAdd k t))) := fun f => by
        rw [← Equiv.prod_comp eN, Fintype.prod_prod_type, Finset.prod_comm, Fin.prod_univ_add]
      rw [houter]; simp_rw [houter]
      congr 1
      · simp_rw [Finset.prod_mul_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun r₁ _ => ?_
          rw [Finset.prod_comm (s := Finset.univ (α := Fin d))]
          refine Finset.prod_congr rfl fun r₂ _ => Finset.prod_congr rfl fun a _ =>
            Finset.prod_congr rfl fun b _ => ?_
          simp [pts, r₁.2, r₂.2]
        · refine Finset.prod_congr rfl fun r _ => ?_
          rw [Finset.prod_comm (s := Finset.univ (α := Fin d))]
          refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun a _ =>
            Finset.prod_congr rfl fun b _ => ?_
          have hn : ¬ k + t.1 < k := by omega
          have hsub : k + t.1 - k = t.1 := Nat.add_sub_cancel_left k t.1
          simp [pts, r.2, hn, hsub, primesNat, t.2, (hdisj_Q t b a).symm]
      · simp_rw [Finset.prod_mul_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          rw [Finset.prod_comm (s := Finset.univ (α := Fin d))]
          refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun a _ =>
            Finset.prod_congr rfl fun b _ => ?_
          have hn : ¬ k + t.1 < k := by omega
          have hsub : k + t.1 - k = t.1 := Nat.add_sub_cancel_left k t.1
          simp [pts, r.2, hn, hsub, primesNat, t.2, hdisj_Q t a b]
        · refine Finset.prod_congr rfl fun t _ => ?_
          rw [Finset.prod_comm (s := Finset.univ (α := Fin d))]
          refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun a _ =>
            Finset.prod_congr rfl fun b _ => ?_
          have hn1 : ¬ k + t.1 < k := by omega
          have hsub1 : k + t.1 - k = t.1 := Nat.add_sub_cancel_left k t.1
          have hn2 : ¬ k + u.1 < k := by omega
          have hsub2 : k + u.1 - k = u.1 := Nat.add_sub_cancel_left k u.1
          simp [pts, hn1, hn2, hsub1, hsub2, primesNat, t.2, u.2]
    have hF1 : (1 : ℝ) ≤ ∏ _r₁ : Fin k, ∏ _r₂ : Fin k, ∏ a : Fin d, ∏ b : Fin d,
        if α a ≠ α b then ‖α a - α b‖ else 1 := by
      have hdisc := discriminant_norm_ge_one Q hQmon α hα_inj hα_roots hα_prod
      have hinner : (1 : ℝ) ≤ ∏ a : Fin d, ∏ b : Fin d, if α a ≠ α b then ‖α a - α b‖ else 1 := by
        refine hdisc.trans_eq (Finset.prod_congr rfl fun a _ => ?_)
        rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun b _ => ?_
        by_cases hba : b ≠ a
        · simp [hba, show α a ≠ α b from fun h => hba (hα_inj h).symm]
        · push Not at hba; subst hba; simp
      have h1 : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → 1 ≤ ∏ _i : Fin n, x := fun n x hx => by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact one_le_pow₀ hx
      exact h1 k _ (h1 k _ hinner)
    have hF3 : (∏ t : Fin s, (primes t : ℝ)) ^ (k * d) ≤
        ∏ t : Fin s, ∏ _r : Fin k, ∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖ := by
      have hres : ∀ t : Fin s, (primes t : ℝ) ^ d ≤
          ∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖ := fun t =>
        fermat_resultant_norm_ge_pow Q hQmon α hα_roots hα_prod (primes t) (hprimes_prime t) (hdisj_Q t)
      calc (∏ t : Fin s, (primes t : ℝ)) ^ (k * d)
          = (∏ t : Fin s, ((primes t : ℝ) ^ d)) ^ k := by
              rw [Finset.prod_pow, ← pow_mul, mul_comm d k]
        _ = ∏ t : Fin s, ((primes t : ℝ) ^ d) ^ k := (Finset.prod_pow _ _ _).symm
        _ ≤ ∏ t : Fin s, (∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖) ^ k :=
              prod_le_prod_nonneg Finset.univ _ _
                (fun t _ => pow_nonneg (pow_nonneg (Nat.cast_nonneg (primes t)) d) k)
                (fun t _ => pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg (primes t)) d) (hres t) k)
        _ = _ := Finset.prod_congr rfl fun t _ => by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hF2 : (∏ t : Fin s, (primes t : ℝ)) ^ (k * d) ≤
        ∏ _r : Fin k, ∏ t : Fin s, ∏ a : Fin d, ∏ b : Fin d, ‖α a - (α b) ^ (primes t)‖ := by
      rw [Finset.prod_comm]
      have hswap : ∀ t : Fin s,
          (∏ a : Fin d, ∏ b : Fin d, ‖α a - (α b) ^ (primes t)‖) =
          (∏ a : Fin d, ∏ b : Fin d, ‖(α a) ^ (primes t) - α b‖) := fun t => by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => norm_sub_rev _ _
      simpa [hswap] using hF3
    have hF4 : (1 : ℝ) ≤ ∏ t : Fin s, ∏ u : Fin s, ∏ a : Fin d, ∏ b : Fin d,
        if (α a) ^ (primes t) ≠ (α b) ^ (primes u) then ‖(α a) ^ (primes t) - (α b) ^ (primes u)‖ else 1 := by
      refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => by nlinarith) le_rfl fun t _ =>
        Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => by nlinarith) le_rfl fun u _ => ?_
      set Pt := powRootsPoly Q (primes t)
      have hPt_mon := powRootsPoly_monic Q hQmon (primes t) (hprimes_prime t).pos
      have hPt_deg := powRootsPoly_natDegree Q hQmon (primes t) (hprimes_prime t).pos
      let et : Fin Pt.natDegree ≃ Fin d := finCongr hPt_deg
      let βt : Fin Pt.natDegree → ℂ := fun a => (α (et a)) ^ (primes t)
      have hPt_roots : (Pt.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map βt := by
        rw [powRootsPoly_roots Q hQmon (primes t) (hprimes_prime t).pos, hα_roots, Multiset.map_map]
        have hcast : Finset.univ.val.map et = Finset.univ.val := by
          rw [← Finset.image_val_of_injOn et.injective.injOn]; congr 1; ext x; simp
        rw [← hcast, Multiset.map_map]; rfl
      have hPt_prod : Pt.map (Int.castRingHom ℂ) = ∏ a : Fin Pt.natDegree, (Polynomial.X - Polynomial.C (βt a)) := by
        rw [monic_map_complex_eq_prod_roots Pt hPt_mon, hPt_roots, Multiset.map_map]; rfl
      by_cases htu : t = u
      · subst htu
        have hβt_inj : Function.Injective βt := fun a b h => et.injective (hpow_inj t h)
        refine (discriminant_norm_ge_one Pt hPt_mon βt hβt_inj hPt_roots hPt_prod).trans_eq ?_
        rw [← Equiv.prod_comp et]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Equiv.prod_comp et, Finset.prod_filter]
        refine Finset.prod_congr rfl fun b _ => ?_
        by_cases hba : b ≠ a
        · have hne : βt a ≠ βt b := fun h => hba (hβt_inj h).symm
          rw [if_pos hba, if_pos hne]
        · push Not at hba; subst hba; simp
      · set Pu := powRootsPoly Q (primes u)
        have hPu_mon := powRootsPoly_monic Q hQmon (primes u) (hprimes_prime u).pos
        have hPu_deg := powRootsPoly_natDegree Q hQmon (primes u) (hprimes_prime u).pos
        let eu : Fin Pu.natDegree ≃ Fin d := finCongr hPu_deg
        let βu : Fin Pu.natDegree → ℂ := fun b => (α (eu b)) ^ (primes u)
        have hPu_roots : (Pu.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map βu := by
          rw [powRootsPoly_roots Q hQmon (primes u) (hprimes_prime u).pos, hα_roots, Multiset.map_map]
          have hcast : Finset.univ.val.map eu = Finset.univ.val := by
            rw [← Finset.image_val_of_injOn eu.injective.injOn]; congr 1; ext x; simp
          rw [← hcast, Multiset.map_map]; rfl
        have hPu_prod : Pu.map (Int.castRingHom ℂ) = ∏ b : Fin Pu.natDegree, (Polynomial.X - Polynomial.C (βu b)) := by
          rw [monic_map_complex_eq_prod_roots Pu hPu_mon, hPu_roots, Multiset.map_map]; rfl
        refine (cross_resultant_norm_ge_one Pt Pu hPt_mon hPu_mon βt βu hPt_roots hPu_prod
          (fun a b => hdisj_PQ t u htu (et a) (eu b))).trans_eq ?_
        rw [← Equiv.prod_comp et]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Equiv.prod_comp eu]
        exact Finset.prod_congr rfl fun b _ => by
          change ‖βt a - βu b‖ = _
          rw [if_pos (hdisj_PQ t u htu (et a) (eu b))]
    rw [hsplit]
    have hpow2 : (∏ t : Fin s, (primes t : ℝ)) ^ (2 * k * d) =
        (1 * (∏ t : Fin s, (primes t : ℝ)) ^ (k * d)) * ((∏ t : Fin s, (primes t : ℝ)) ^ (k * d) * 1) := by
      rw [one_mul, mul_one, ← pow_add]; congr 1; ring
    rw [hpow2]
    exact mul_le_mul (mul_le_mul hF1 hF2 (by positivity) (by linarith))
      (mul_le_mul hF3 hF4 (by norm_num) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _))
      (by positivity) (by positivity)
  have hhad := hadamard_det_bound N W
  have hM_prod : (∏ a : Fin d, max (1 : ℝ) ‖α a‖) = LehmerDobrowolski.mahler Q := by
    unfold LehmerDobrowolski.mahler; rw [hQmon.leadingCoeff, Int.cast_one, norm_one, one_mul, hα_roots, Multiset.map_map]; rfl
  have hrow_lt : ∀ (a : Fin d) (r : Fin k),
      ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2 ≤
        (N : ℝ) * ((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2 * (max (1 : ℝ) ‖α a‖) ^ (2 * N) := by
    intro a r
    calc ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2
        ≤ ∑ _j : Fin N, (((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2 * (max (1 : ℝ) ‖α a‖) ^ (2 * N)) :=
          Finset.sum_le_sum fun j _ => by
            have hW_eq : ‖W (eN (a, Fin.castAdd s r)) j‖ = (Nat.choose j.1 r.1 : ℝ) * ‖α a‖ ^ (j.1 - r.1) := by
              dsimp only [W, Matrix.of_apply, pts, ord]; rw [Equiv.symm_apply_apply]; simp [r.2]
            rw [hW_eq, mul_pow]
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (choose_le_pow_div_factorial N r.1 j.1 j.2) 2
            · calc (‖α a‖ ^ (j.1 - r.1)) ^ 2 ≤ ((max (1 : ℝ) ‖α a‖) ^ (j.1 - r.1)) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) 2
                _ = (max (1 : ℝ) ‖α a‖) ^ (2 * (j.1 - r.1)) := by rw [← pow_mul, mul_comm]
                _ ≤ (max (1 : ℝ) ‖α a‖) ^ (2 * N) := pow_le_pow_right₀ (le_max_left 1 _) (by omega)
      _ = _ := by simp [mul_assoc]
  have hrow_ge : ∀ (a : Fin d) (t : Fin s),
      ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2 ≤
        (N : ℝ) * (max (1 : ℝ) ‖α a‖) ^ (2 * primes t * N) := by
    intro a t
    calc ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2
        ≤ ∑ _j : Fin N, (max (1 : ℝ) ‖α a‖) ^ (2 * primes t * N) :=
          Finset.sum_le_sum fun j _ => by
            have hW_eq : ‖W (eN (a, Fin.natAdd k t)) j‖ = ‖α a‖ ^ (primes t * j.1) := by
              dsimp only [W, Matrix.of_apply, pts, ord]; rw [Equiv.symm_apply_apply]
              have hnot : ¬ k + t.1 < k := by omega
              simp [Fin.val_natAdd, hnot, Nat.add_sub_cancel_left, primesNat, t.2, norm_pow, ← pow_mul]
            rw [hW_eq, ← pow_mul]
            exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
              (pow_le_pow_right₀ (le_max_left 1 _) (by nlinarith [j.2]))
      _ = _ := by simp
  have hupper : ‖W.det‖ ^ 2 ≤
      (N : ℝ) ^ N * (∏ r : Fin k, ((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2) ^ d *
      (mahler Q) ^ (2 * N * (k + ∑ t : Fin s, primes t)) := by
    have h1 : (∏ i : Fin N, ∑ j : Fin N, ‖W i j‖ ^ 2) =
        (∏ r : Fin k, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2) *
        (∏ t : Fin s, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2) := by
      rw [← Equiv.prod_comp eN, Fintype.prod_prod_type, Finset.prod_comm, Fin.prod_univ_add]
    have hp1 : (∏ r : Fin k, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2) ≤
        (N : ℝ) ^ (k * d) * (∏ r : Fin k, ((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2) ^ d *
        (mahler Q) ^ (2 * N * k) := by
      calc _ ≤ ∏ r : Fin k, ∏ a : Fin d,
              ((N : ℝ) * ((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2 * (max (1 : ℝ) ‖α a‖) ^ (2 * N)) :=
            prod_le_prod_nonneg Finset.univ
              (fun r => ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2)
              (fun r => ∏ a : Fin d, ((N : ℝ) * ((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2 * (max (1 : ℝ) ‖α a‖) ^ (2 * N)))
              (fun r _ => Finset.prod_nonneg fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
              (fun r _ => prod_le_prod_nonneg Finset.univ
                (fun a => ∑ j : Fin N, ‖W (eN (a, Fin.castAdd s r)) j‖ ^ 2)
                (fun a => (N : ℝ) * ((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2 * (max (1 : ℝ) ‖α a‖) ^ (2 * N))
                (fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
                (fun a _ => hrow_lt a r))
        _ = _ := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hMp : (∏ a : Fin d, max (1 : ℝ) ‖α a‖ ^ (2 * N)) = LehmerDobrowolski.mahler Q ^ (2 * N) := by
              rw [Finset.prod_pow, hM_prod]
            rw [hMp, ← pow_mul, ← pow_mul, Finset.prod_pow]
            ring
    have hp2 : (∏ t : Fin s, ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2) ≤
        (N : ℝ) ^ (s * d) * (mahler Q) ^ (2 * N * ∑ t : Fin s, primes t) := by
      calc _ ≤ ∏ t : Fin s, ∏ a : Fin d, ((N : ℝ) * (max (1 : ℝ) ‖α a‖) ^ (2 * primes t * N)) :=
            prod_le_prod_nonneg Finset.univ
              (fun t => ∏ a : Fin d, ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2)
              (fun t => ∏ a : Fin d, ((N : ℝ) * (max (1 : ℝ) ‖α a‖) ^ (2 * primes t * N)))
              (fun t _ => Finset.prod_nonneg fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
              (fun t _ => prod_le_prod_nonneg Finset.univ
                (fun a => ∑ j : Fin N, ‖W (eN (a, Fin.natAdd k t)) j‖ ^ 2)
                (fun a => (N : ℝ) * (max (1 : ℝ) ‖α a‖) ^ (2 * primes t * N))
                (fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
                (fun a _ => hrow_ge a t))
        _ = _ := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [← pow_mul]
            have hMp : (∏ t : Fin s, ∏ a : Fin d, (max (1 : ℝ) ‖α a‖) ^ (2 * primes t * N)) =
                (mahler Q) ^ (2 * N * ∑ t : Fin s, primes t) := by
              simp_rw [Finset.prod_pow, hM_prod, Finset.prod_pow_eq_pow_sum]
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
            rw [hMp, mul_comm s d]
    refine hhad.trans ?_
    rw [h1]
    refine (mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
    calc ((N : ℝ) ^ (k * d) * (∏ r : Fin k, ((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2) ^ d *
            (mahler Q) ^ (2 * N * k)) *
          ((N : ℝ) ^ (s * d) * (mahler Q) ^ (2 * N * ∑ t : Fin s, primes t))
        = ((N : ℝ) ^ (k * d) * (N : ℝ) ^ (s * d)) *
          (∏ r : Fin k, ((N : ℝ) ^ r.1 / (r.1.factorial : ℝ)) ^ 2) ^ d *
          ((mahler Q) ^ (2 * N * k) * (mahler Q) ^ (2 * N * ∑ t : Fin s, primes t)) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, show k * d + s * d = N by dsimp [N]; ring,
          show 2 * N * k + 2 * N * ∑ t : Fin s, primes t = 2 * N * (k + ∑ t : Fin s, primes t) by ring]
  have hineq := hblock_ge1.trans hupper
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by dsimp [N]; nlinarith)
  have hpp_pos : ∀ t : Fin s, (0 : ℝ) < (primes t : ℝ) := fun t => Nat.cast_pos.mpr (hprimes_prime t).pos
  have hfac_pos : ∀ r : Fin k, (0 : ℝ) < (r.1.factorial : ℝ) := fun r => Nat.cast_pos.mpr (Nat.factorial_pos r.1)
  have hlog := Real.log_le_log (pow_pos (Finset.prod_pos fun t _ => hpp_pos t) _) hineq
  rw [Real.log_pow, Real.log_prod (fun t _ => (hpp_pos t).ne'),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_prod (fun r _ => by have := hfac_pos r; positivity)] at hlog
  simp_rw [Real.log_pow, Real.log_div (pow_pos hN_pos _).ne' (hfac_pos _).ne', Real.log_pow] at hlog
  have hdiv : (d : ℝ) * (2 * (k : ℝ) * ∑ t : Fin s, Real.log (primes t : ℝ)) ≤
      (d : ℝ) * (((k + s : ℕ) : ℝ) * Real.log (N : ℝ) +
        2 * (∑ r : Fin k, ((r.1 : ℝ) * Real.log (N : ℝ) - Real.log (r.1.factorial : ℝ))) +
        2 * ((k + s : ℕ) : ℝ) * ((k + ∑ t : Fin s, primes t : ℕ) : ℝ) * Real.log (mahler Q)) := by
    have hL : (d : ℝ) * (2 * (k : ℝ) * ∑ t : Fin s, Real.log (primes t : ℝ)) =
        ((2 * k * d : ℕ) : ℝ) * ∑ t : Fin s, Real.log (primes t : ℝ) := by push_cast; ring
    have hR : (d : ℝ) * (((k + s : ℕ) : ℝ) * Real.log (N : ℝ) +
          2 * (∑ r : Fin k, ((r.1 : ℝ) * Real.log (N : ℝ) - Real.log (r.1.factorial : ℝ))) +
          2 * ((k + s : ℕ) : ℝ) * ((k + ∑ t : Fin s, primes t : ℕ) : ℝ) * Real.log (mahler Q)) =
        (N : ℝ) * Real.log (N : ℝ) +
        (d : ℝ) * ∑ r : Fin k, ((2 : ℕ) : ℝ) * ((r.1 : ℝ) * Real.log (N : ℝ) - Real.log (r.1.factorial : ℝ)) +
        ((2 * N * (k + ∑ t : Fin s, primes t) : ℕ) : ℝ) * Real.log (mahler Q) := by
      dsimp only [N]; push_cast
      rw [← Finset.mul_sum]; ring
    linarith
  exact le_of_mul_le_mul_left hdiv (Nat.cast_pos.mpr hd_pos)

end UnitReducedCoordinates
