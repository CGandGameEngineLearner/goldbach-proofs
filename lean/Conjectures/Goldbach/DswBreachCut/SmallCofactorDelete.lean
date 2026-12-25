import Mathlib
import Conjectures.Goldbach.DswBreachCut.CompleteCount
import Conjectures.Goldbach.DswBreachCut.SmallCofactorBound

section

open Polynomial Finset
open scoped Classical

namespace DswBreach.SmallCofactor

noncomputable section

open BreachPort
open BreachPort.Conjectures.Goldbach.DswProp26Bridge

def cofactorSliceSum (K : Type) [Field K] [Fintype K]
    (n y : ℕ) (V_sub U_sub : Finset ℕ) (h : K[X]) (φ : Multiset ℕ → ℝ) : ℂ :=
  ∑ v' ∈ V_sub, ∑ u' ∈ U_sub,
    ∑ A₀ : OddTwin.M K (n - v'),
      ∑ J : OddTwin.M K u',
        ∑ B : OddTwin.M K (n - u'),
          if A₀.val ∣ J.val * B.val - h ∧
              dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
            (OddTwin.moebius K A₀.val : ℂ) *
              (φ ((UniqueFactorizationMonoid.normalizedFactors B.val).map Polynomial.natDegree) : ℂ)
          else 0

def realCofactorSliceSum (K : Type) [Field K] [Fintype K]
    (n y : ℕ) (V_sub U_sub : Finset ℕ) (h : K[X]) (φ : Multiset ℕ → ℝ) : ℝ :=
  ∑ v' ∈ V_sub, ∑ u' ∈ U_sub,
    ∑ A₀ : OddTwin.M K (n - v'),
      ∑ J : OddTwin.M K u',
        ∑ B : OddTwin.M K (n - u'),
          if A₀.val ∣ J.val * B.val - h ∧
              dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
            ((OddTwin.moebius K A₀.val : ℤ) : ℝ) *
              φ ((UniqueFactorizationMonoid.normalizedFactors B.val).map Polynomial.natDegree)
          else 0

theorem cofactorSliceSum_eq_ofReal (K : Type) [Field K] [Fintype K]
    (n y : ℕ) (V_sub U_sub : Finset ℕ) (h : K[X]) (φ : Multiset ℕ → ℝ) :
    cofactorSliceSum K n y V_sub U_sub h φ =
      (realCofactorSliceSum K n y V_sub U_sub h φ : ℂ) := by
  unfold cofactorSliceSum realCofactorSliceSum
  push_cast
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split_ifs <;> push_cast <;> rfl

theorem multiset_powerset_sum_eq_finset {α : Type*} (S : Finset α)
    (deg : α → ℕ) (ψ : Multiset ℕ → ℝ) :
    (((S.val.map deg).powerset).map ψ).sum =
      ∑ T ∈ S.powerset, ψ (T.val.map deg) := by
  induction S using Finset.induction_on generalizing ψ with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.insert_val_of_notMem has, Multiset.map_cons, Multiset.powerset_cons,
      Multiset.map_add, Multiset.sum_add, Multiset.map_map, ih ψ,
      ih (ψ ∘ Multiset.cons (deg a))]
    have hpow : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) := by
      ext T
      simp only [mem_powerset, mem_union, mem_image]
      constructor
      · intro hT
        by_cases ha : a ∈ T
        · refine Or.inr ⟨T.erase a, ?_, insert_erase ha⟩
          intro x hx
          exact (mem_insert.mp (hT (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
        · exact Or.inl fun x hx => (mem_insert.mp (hT hx)).resolve_left (fun he => ha (he ▸ hx))
      · rintro (hT | ⟨T₀, hT₀, rfl⟩)
        · exact Subset.trans hT (subset_insert a s)
        · exact insert_subset_insert a hT₀
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨T₀, _, heq⟩ := mem_image.mp hT2
      exact has (mem_powerset.mp hT1 (heq ▸ mem_insert_self a T₀))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro T₁ h₁ T₂ h₂ heq
      have ha1 : a ∉ T₁ := fun h => has (mem_powerset.mp h₁ h)
      have ha2 : a ∉ T₂ := fun h => has (mem_powerset.mp h₂ h)
      rw [← erase_insert ha1, ← erase_insert ha2, heq]
    rw [hpow, sum_union hdisj, sum_image hinj]
    congr 1
    refine sum_congr rfl fun T hT => ?_
    have haT : a ∉ T := fun h => has (mem_powerset.mp hT h)
    simp only [Function.comp_apply, Finset.insert_val_of_notMem haT, Multiset.map_cons]

theorem normalizedFactors_finset_prod {K : Type} [Field K] (T : Finset K[X])
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    (T.val.prod).Monic ∧
      UniqueFactorizationMonoid.normalizedFactors (T.val.prod) = T.val ∧
      (T.val.map Polynomial.natDegree).sum = (T.val.prod).natDegree := by
  induction T using Finset.induction_on with
  | empty =>
    simp
  | @insert P S hPS ih =>
    have hPi := hT P (mem_insert_self P S)
    have hSi : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q := fun Q hQ => hT Q (mem_insert_of_mem hQ)
    obtain ⟨hSm, hSnf, hSdeg⟩ := ih hSi
    rw [Finset.insert_val_of_notMem hPS, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hPi.1.mul hSm, ?_, ?_⟩
    · rw [UniqueFactorizationMonoid.normalizedFactors_mul hPi.1.ne_zero hSm.ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hPi.2,
        hPi.1.normalize_eq_self, hSnf, Multiset.singleton_add]
    · rw [hSdeg, hPi.1.natDegree_mul hSm]

section WithOddCarrier

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet DswLeastPrime
open UniqueFactorizationMonoid (normalizedFactors squarefree_iff_nodup_normalizedFactors)

theorem dswV_eq_odd (d : ℕ) :
    dswV 𝓚 d = OddGoldbach.vectors d := by
  rw [← DswCartierPellet.dswV_eq_vectors]
  rfl

theorem dswM_eq_odd (d : ℕ) :
    dswM 𝓚 d = OddGoldbach.monics d := by
  rw [← DswCartierPellet.dswM_eq_monics]
  rfl

theorem dswUpto_eq_odd (d : ℕ) :
    dswUpto 𝓚 d = DswCartierPellet.dswUpto d := by
  ext f
  simp only [BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswUpto,
    DswCartierPellet.dswUpto, Finset.mem_biUnion]
  rfl

theorem dswRough_iff_odd (y : ℕ) (f : Poly) :
    BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswRough 𝓚 y f ↔
      DswCartierPellet.dswRough y f := by
  simp only [BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswRough,
    DswCartierPellet.dswRough, dswUpto_eq_odd]

theorem dswDensity_eq_odd (y : ℕ) (h : Poly) :
    BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity 𝓚 y h =
      OddGoldbach.avoid y h := by
  rw [← DswCartierPellet.dswDensity_eq_avoid]
  unfold BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity DswCartierPellet.dswDensity
  have hfilt : (BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswUpto 𝓚 y).filter Irreducible =
      (DswCartierPellet.dswUpto y).filter Irreducible := by
    rw [dswUpto_eq_odd]
  refine Finset.prod_congr hfilt fun _ _ => rfl

theorem avoid_C_mul_eq (y : ℕ) {c : 𝓚} (hc : c ≠ 0) (h : Poly) :
    OddGoldbach.avoid y (C c * h) = OddGoldbach.avoid y h := by
  rw [← dswDensity_eq_odd, ← dswDensity_eq_odd]
  unfold BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity
  refine Finset.prod_congr rfl fun P _ => ?_
  have hdvd : P ∣ C c * h ↔ P ∣ h := by
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨C c⁻¹ * q, ?_⟩
      have h1 : C c⁻¹ * (C c * h) = h := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      calc
        h = C c⁻¹ * (C c * h) := h1.symm
        _ = C c⁻¹ * (P * q) := by rw [hq]
        _ = P * (C c⁻¹ * q) := by ring
    · exact fun hd => dvd_mul_of_dvd_right hd (C c)
  simp only [hdvd]

theorem swapped_vectors_mem {n : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (hh_top : h - C (1 - a) * X ^ n ∈ OddGoldbach.vectors n) :
    (- C a⁻¹ * h) - C (1 - a⁻¹) * X ^ n ∈ OddGoldbach.vectors n := by
  have heq : (- C a⁻¹ * h) - C (1 - a⁻¹) * X ^ n =
      C (- a⁻¹) * (h - C (1 - a) * X ^ n) := by
    have hinv : C (- a⁻¹) * C (1 - a) = C (1 - a⁻¹) := by
      rw [← C_mul]
      congr 1
      have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
      linear_combination h1
    rw [mul_sub, ← mul_assoc, hinv, C_neg, neg_mul]
  rw [heq]
  exact DswCartierPellet.scale_mem_vectors (- a⁻¹) hh_top

theorem shareW_powerset_bound (d : ℝ) (n : ℕ) {C_φ : ℝ} (hCφ : 0 ≤ C_φ)
    {ψ : Multiset ℕ → ℝ} (hψ : ∀ s, |ψ s| ≤ C_φ) (v : ℕ) (X : Poly) :
    (¬ Squarefree X → shareW d n (fun t => ((t.powerset).map ψ).sum) v X = 0) ∧
      |shareW d n (fun t => ((t.powerset).map ψ).sum) v X| ≤
        (2 * C_φ) * (2 : ℝ) ^ (OddGoldbach.factors X).card := by
  refine ⟨fun hnsq => by unfold shareW; rw [ite_eq_right hnsq], ?_⟩
  unfold shareW
  split
  · rename_i hsq
    have hX0 : X ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsq)
    have hnodup : (normalizedFactors X).Nodup :=
      (squarefree_iff_nodup_normalizedFactors hX0).mp hsq
    have hcard_deg : (degType X).card = (OddGoldbach.factors X).card := by
      unfold degType OddGoldbach.factors
      rw [Multiset.card_map, Finset.card_def, Multiset.toFinset_val, hnodup.dedup]
    have hnum := DswBreach.Types.weighted_sum ((v ::ₘ degType X).powerset) ψ C_φ
      (fun s _ => hψ s)
    rw [Multiset.card_powerset, Multiset.card_cons, hcard_deg, Nat.cast_pow, Nat.cast_ofNat] at hnum
    set c : ℕ := ((OddGoldbach.factors X).filter fun P => (P.natDegree : ℝ) < d * (n : ℝ)).card
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (c : ℝ) + 1)]
    refine (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) c])).trans ?_
    refine hnum.trans_eq ?_
    rw [pow_succ]
    ring
  · rw [abs_zero]
    positivity

theorem marks_sum_eq_A0_sum {y n v' : ℕ} {a : 𝓚} (ha : a ≠ 0) {h G : Poly}
    (hv' : v' ≤ n)
    (hF : dswG a⁻¹ (- C a⁻¹ * h) G ∈ OddGoldbach.monics n)
    (hsqF : Squarefree (dswG a⁻¹ (- C a⁻¹ * h) G))
    (hrF : OddGoldbach.rough y (dswG a⁻¹ (- C a⁻¹ * h) G))
    (hcopF : IsCoprime (dswG a⁻¹ (- C a⁻¹ * h) G) (- C a⁻¹ * h)) :
    (∑ D ∈ (Slice.marks y v' (- C a⁻¹ * h)).filter (· ∣ dswG a⁻¹ (- C a⁻¹ * h) G),
      OddGoldbach.μ (dswG a⁻¹ (- C a⁻¹ * h) G /ₘ D)) =
    ∑ A₀ : OddTwin.M 𝓚 (n - v'),
      if A₀.val ∣ G - h then ((OddTwin.moebius 𝓚 A₀.val : ℤ) : ℝ) else 0 := by
  set h' : Poly := - C a⁻¹ * h
  set F : Poly := dswG a⁻¹ h' G
  have hFm : monicAt n F := mem_monics.mp hF
  have hGF : G - h = C a * F := by
    dsimp only [F, h', dswG]
    have h1 : C a * C a⁻¹ = (1 : Poly) := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
    calc
      G - h = (C a * C a⁻¹) * G - (C a * C a⁻¹) * h := by rw [h1, one_mul, one_mul]
      _ = C a * (C a⁻¹ * G + (- C a⁻¹ * h)) := by ring
  have hAdvd_iff : ∀ P : Poly, P ∣ G - h ↔ P ∣ F := by
    intro P
    rw [hGF]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨C a⁻¹ * q, ?_⟩
      have h1 : C a⁻¹ * (C a * F) = F := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
      calc
        F = C a⁻¹ * (C a * F) := h1.symm
        _ = C a⁻¹ * (P * q) := by rw [hq]
        _ = P * (C a⁻¹ * q) := by ring
    · exact fun hd => dvd_mul_of_dvd_right hd (C a)
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun D hD =>
      ⟨F /ₘ D, by
        obtain ⟨hDm, ⟨Y, hFY⟩⟩ := mem_filter.mp hD
        have hDmon := Slice.marks_monic hDm
        have hdiv : F /ₘ D = Y := by rw [hFY, mul_divByMonic_cancel_left Y hDmon.1]
        rw [hdiv]
        have hYm : Y.Monic := hDmon.1.of_mul_monic_left (hFY ▸ hFm.1)
        have hdeg := hFm.2
        rw [hFY, natDegree_mul hDmon.1.ne_zero hYm.ne_zero, hDmon.2] at hdeg
        exact ⟨hYm, by omega⟩⟩)
    (fun A₀ _ => F /ₘ A₀.val)
    ?_ ?_ ?_ ?_ ?_
  · intro D hD
    obtain ⟨hDm, ⟨Y, hFY⟩⟩ := mem_filter.mp hD
    have hDmon := Slice.marks_monic hDm
    have hdiv : F /ₘ D = Y := by rw [hFY, mul_divByMonic_cancel_left Y hDmon.1]
    refine mem_filter.mpr ⟨mem_univ _, (hAdvd_iff _).mpr ?_⟩
    dsimp only
    rw [hdiv]
    exact ⟨D, by rw [mul_comm, ← hFY]⟩
  · intro A₀ hA₀
    have hAF : A₀.val ∣ F := (hAdvd_iff A₀.val).mp (mem_filter.mp hA₀).2
    obtain ⟨D, hFD⟩ := hAF
    have hdiv : F /ₘ A₀.val = D := by rw [hFD, mul_divByMonic_cancel_left D A₀.2.1]
    rw [hdiv]
    have hDm : D.Monic := A₀.2.1.of_mul_monic_left (hFD ▸ hFm.1)
    have hdeg := hFm.2
    rw [hFD, natDegree_mul A₀.2.1.ne_zero hDm.ne_zero, A₀.2.2] at hdeg
    have hDdvd : D ∣ F := ⟨A₀.val, by rw [mul_comm, ← hFD]⟩
    have hDsq : Squarefree D := Squarefree.squarefree_of_dvd hDdvd hsqF
    have hDr : OddGoldbach.rough y D := fun P hP hPD => hrF P hP (hPD.trans hDdvd)
    have hDcop : IsCoprime D h' := hcopF.of_isCoprime_of_dvd_left hDdvd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Pattern.Degree.mem_modelSet.mpr
      ⟨hDm, by omega, hDr, (squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp hDsq⟩, hDcop⟩,
      hDdvd⟩
  · intro D hD
    obtain ⟨hDm, ⟨Y, hFY⟩⟩ := mem_filter.mp hD
    have hDmon := Slice.marks_monic hDm
    have hYm : Y.Monic := hDmon.1.of_mul_monic_left (hFY ▸ hFm.1)
    dsimp only
    rw [hFY, mul_divByMonic_cancel_left Y hDmon.1, mul_comm D Y,
      mul_divByMonic_cancel_left D hYm]
  · intro A₀ hA₀
    obtain ⟨D, hFD⟩ := (hAdvd_iff A₀.val).mp (mem_filter.mp hA₀).2
    have hDm : D.Monic := A₀.2.1.of_mul_monic_left (hFD ▸ hFm.1)
    apply Subtype.ext
    dsimp only
    rw [hFD, mul_divByMonic_cancel_left D A₀.2.1, mul_comm A₀.val D,
      mul_divByMonic_cancel_left A₀.val hDm]
  · intro D hD
    obtain ⟨hDm, ⟨Y, hFY⟩⟩ := mem_filter.mp hD
    have hDmon := Slice.marks_monic hDm
    have hdiv : F /ₘ D = Y := by rw [hFY, mul_divByMonic_cancel_left Y hDmon.1]
    dsimp only
    rw [hdiv]
    have hYm : Y.Monic := hDmon.1.of_mul_monic_left (hFY ▸ hFm.1)
    have hsqY : Squarefree Y := Squarefree.squarefree_of_dvd ⟨D, by rw [mul_comm, ← hFY]⟩ hsqF
    have hnodupY : (normalizedFactors Y).Nodup :=
      (squarefree_iff_nodup_normalizedFactors hYm.ne_zero).mp hsqY
    unfold OddGoldbach.μ OddTwin.moebius
    rw [ite_eq_left hnodupY, hsqY.moebius_eq]
    have hcard : (normalizedFactors Y).card = (UniqueFactorizationMonoid.factors Y).card := by
      unfold UniqueFactorizationMonoid.normalizedFactors
      rw [Multiset.card_map]
    rw [hcard]
    push_cast
    rfl

theorem powerset_degType_eq_JB_sum {y n : ℕ} {U_sub : Finset ℕ}
    (hU : U_sub ⊆ Finset.range (n + 1)) {G : Poly}
    (hG : G ∈ OddGoldbach.monics n) (hsqG : Squarefree G) (hrG : OddGoldbach.rough y G)
    (φ : Multiset ℕ → ℝ) :
    let φ_U : Multiset ℕ → ℝ := fun s => if s.sum ≤ n ∧ (n - s.sum) ∈ U_sub then φ s else 0
    (((degType G).powerset).map φ_U).sum =
      ∑ u' ∈ U_sub, ∑ J : OddTwin.M 𝓚 u', ∑ B : OddTwin.M 𝓚 (n - u'),
        if J.val * B.val = G then φ (degType B.val) else 0 := by
  intro φ_U
  obtain ⟨hGm, hGd⟩ := mem_monics.mp hG
  have hnodupG : (normalizedFactors G).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hGm.ne_zero).mp hsqG
  have hGmod : G ∈ Pattern.Degree.modelSet y n :=
    Pattern.Degree.mem_modelSet.mpr ⟨hGm, hGd, hrG, hnodupG⟩
  have hdegG : degType G = (OddGoldbach.factors G).val.map Polynomial.natDegree := by
    unfold degType OddGoldbach.factors
    rw [Multiset.toFinset_val, hnodupG.dedup]
  rw [hdegG, multiset_powerset_sum_eq_finset (OddGoldbach.factors G) Polynomial.natDegree φ_U]
  have hfac_info : ∀ P ∈ OddGoldbach.factors G, P.Monic ∧ Irreducible P := by
    intro P hP
    obtain ⟨hm, hi, _⟩ := (mem_factors hGm.ne_zero).mp hP
    exact ⟨hm, hi⟩
  -- Collapse the RHS `(u', J, B)` sum into `(OddGoldbach.factors G).powerset`!
  have hJ_collapse : ∀ u' ∈ U_sub, ∀ B : OddTwin.M 𝓚 (n - u'),
      (∑ J : OddTwin.M 𝓚 u', if J.val * B.val = G then φ (degType B.val) else 0) =
        if B.val ∣ G then φ (degType B.val) else 0 := by
    intro u' hu' B
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU hu'))
    by_cases hBG : B.val ∣ G
    · rw [ite_eq_left hBG]
      obtain ⟨J₀, hGJ₀⟩ := hBG
      have hJ₀m : J₀.Monic := B.2.1.of_mul_monic_left (hGJ₀ ▸ hGm)
      have hdeg := hGd
      rw [hGJ₀, natDegree_mul B.2.1.ne_zero hJ₀m.ne_zero, B.2.2] at hdeg
      let J_pt : OddTwin.M 𝓚 u' := ⟨J₀, hJ₀m, by omega⟩
      rw [Finset.sum_eq_single J_pt]
      · dsimp only [J_pt]
        rw [ite_eq_left (by rw [mul_comm, ← hGJ₀])]
      · intro J _ hne
        refine ite_eq_right fun heq => hne (Subtype.ext ?_)
        dsimp only [J_pt]
        exact mul_right_cancel₀ B.2.1.ne_zero (by rw [heq, hGJ₀, mul_comm])
      · intro h; exact absurd (mem_univ J_pt) h
    · rw [ite_eq_right hBG]
      exact Finset.sum_eq_zero fun J _ => ite_eq_right fun heq => hBG ⟨J.val, by rw [← heq, mul_comm]⟩
  rw [sum_congr rfl fun u' hu' =>
    Finset.sum_comm.trans (sum_congr rfl fun B _ => hJ_collapse u' hu' B)]
  -- Filter `(OddGoldbach.factors G).powerset` to `n - (T.val.map natDegree).sum ∈ U_sub`!
  have hT_bound : ∀ T ∈ (OddGoldbach.factors G).powerset,
      (T.val.map Polynomial.natDegree).sum ≤ n := by
    intro T hT
    have hTs := mem_powerset.mp hT
    obtain ⟨hTm, _, hTsum⟩ := normalizedFactors_finset_prod T (fun P hP => hfac_info P (hTs hP))
    have hprod := Pattern.Degree.choice_product hGmod hTs
    have hdvd : T.val.prod ∣ G := ⟨(OddGoldbach.factors G \ T).val.prod, hprod.symm⟩
    rw [hTsum, ← hGd]
    exact natDegree_le_of_dvd hdvd hGm.ne_zero
  have hLHS_fib :
      (∑ T ∈ (OddGoldbach.factors G).powerset, φ_U (T.val.map Polynomial.natDegree)) =
      ∑ u' ∈ U_sub,
        ∑ T ∈ ((OddGoldbach.factors G).powerset).filter
            (fun T => n - (T.val.map Polynomial.natDegree).sum = u'),
          φ (T.val.map Polynomial.natDegree) := by
    have hrew : (∑ T ∈ (OddGoldbach.factors G).powerset, φ_U (T.val.map Polynomial.natDegree)) =
        ∑ T ∈ ((OddGoldbach.factors G).powerset).filter
            (fun T => (n - (T.val.map Polynomial.natDegree).sum) ∈ U_sub),
          φ (T.val.map Polynomial.natDegree) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T hT => ?_
      dsimp only [φ_U]
      have hle := hT_bound T hT
      by_cases hmem : (n - (T.val.map Polynomial.natDegree).sum) ∈ U_sub
      · rw [ite_eq_left ⟨hle, hmem⟩, ite_eq_left hmem]
      · rw [ite_eq_right (fun hc => hmem hc.2), ite_eq_right hmem]
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to
      (g := fun T : Finset Poly => n - (T.val.map Polynomial.natDegree).sum)
      (fun T hT => (mem_filter.mp hT).2)]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have hf_eq : (((OddGoldbach.factors G).powerset).filter
        (fun T => (n - (T.val.map Polynomial.natDegree).sum) ∈ U_sub)).filter
          (fun T => n - (T.val.map Polynomial.natDegree).sum = u') =
        ((OddGoldbach.factors G).powerset).filter
          (fun T => n - (T.val.map Polynomial.natDegree).sum = u') := by
      ext T
      simp only [mem_filter]
      constructor
      · exact fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩
      · intro ⟨h1, h3⟩
        exact ⟨⟨h1, h3.symm ▸ ‹u' ∈ U_sub›⟩, h3⟩
    rw [hf_eq]
  rw [hLHS_fib]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun T hT =>
      ⟨T.val.prod, by
        obtain ⟨hTp, hTeq⟩ := mem_filter.mp hT
        have hTs := mem_powerset.mp hTp
        obtain ⟨hTm, _, hTsum⟩ := normalizedFactors_finset_prod T (fun P hP => hfac_info P (hTs hP))
        have hle := hT_bound T hTp
        exact ⟨hTm, by omega⟩⟩)
    (fun B _ => OddGoldbach.factors B.val)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hTs := mem_powerset.mp (mem_filter.mp hT).1
    have hprod := Pattern.Degree.choice_product hGmod hTs
    exact mem_filter.mpr ⟨mem_univ _, ⟨(OddGoldbach.factors G \ T).val.prod, hprod.symm⟩⟩
  · intro B hB
    obtain ⟨J₀, hGJ₀⟩ := (mem_filter.mp hB).2
    have hJ₀m : J₀.Monic := B.2.1.of_mul_monic_left (hGJ₀ ▸ hGm)
    have hsub : OddGoldbach.factors B.val ⊆ OddGoldbach.factors G := by
      rw [hGJ₀, Pattern.Degree.factors_mul B.2.1 hJ₀m]
      exact subset_union_left
    obtain ⟨_, _, hBsum⟩ := normalizedFactors_finset_prod (OddGoldbach.factors B.val)
      (fun P hP => hfac_info P (hsub hP))
    have hsqB : Squarefree B.val := Squarefree.squarefree_of_dvd (mem_filter.mp hB).2 hsqG
    have hnodupB : (normalizedFactors B.val).Nodup :=
      (squarefree_iff_nodup_normalizedFactors B.2.1.ne_zero).mp hsqB
    rw [Pattern.Degree.factors_prod B.2.1 hnodupB, B.2.2] at hBsum
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU hu'))
    exact mem_filter.mpr ⟨mem_powerset.mpr hsub, by omega⟩
  · intro T hT
    exact Pattern.Degree.factors_choice (mem_powerset.mp (mem_filter.mp hT).1)
  · intro B hB
    have hsqB : Squarefree B.val := Squarefree.squarefree_of_dvd (mem_filter.mp hB).2 hsqG
    have hnodupB : (normalizedFactors B.val).Nodup :=
      (squarefree_iff_nodup_normalizedFactors B.2.1.ne_zero).mp hsqB
    exact Subtype.ext (Pattern.Degree.factors_prod B.2.1 hnodupB)
  · intro T hT
    have hTs := mem_powerset.mp (mem_filter.mp hT).1
    obtain ⟨_, hTnf, _⟩ := normalizedFactors_finset_prod T (fun P hP => hfac_info P (hTs hP))
    dsimp only [degType]
    rw [hTnf]

theorem realCofactorSliceSum_eq_exactWeightedSum {d v_lo v_hi : ℝ} {y n : ℕ}
    {V_sub U_sub : Finset ℕ} {a : 𝓚} {h : Poly}
    (_hn : 0 < n) (hd0 : 0 < d) (hd1 : d < 1)
    (hV : V_sub ⊆ DswBreach.Types.interval n v_lo v_hi)
    (hU : U_sub ⊆ Finset.range (n + 1))
    (ha : a ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ OddGoldbach.vectors n)
    (φ : Multiset ℕ → ℝ)
    (hφ_supp : ∀ u' ∈ U_sub, ∀ s : Multiset ℕ, s.sum = n - u' → φ s ≠ 0 →
      ∃ m ∈ s, (m : ℝ) < d * (n : ℝ)) :
    let φ_U : Multiset ℕ → ℝ := fun s => if s.sum ≤ n ∧ (n - s.sum) ∈ U_sub then φ s else 0
    let f_φ : Multiset ℕ → ℝ := fun t => ((t.powerset).map φ_U).sum
    realCofactorSliceSum 𝓚 n y V_sub U_sub h φ =
      exactWeightedSum d V_sub y n a⁻¹ (- C a⁻¹ * h) (shareW d n f_φ) := by
  intro φ_U f_φ
  set a' : 𝓚 := a⁻¹
  set h' : Poly := - C a⁻¹ * h
  have ha' : a' ≠ 0 := inv_ne_zero ha
  have hh'_top : h' - C (1 - a') * X ^ n ∈ OddGoldbach.vectors n := swapped_vectors_mem ha hh_top
  -- First evaluate `exactWeightedSum` fiberwise over `G ∈ OddGoldbach.monics n`!
  have hRHS :
      exactWeightedSum d V_sub y n a' h' (shareW d n f_φ) =
      ∑ G ∈ OddGoldbach.monics n,
        if dswRough 𝓚 y ((G - h) * G) then
          (∑ u' ∈ U_sub, ∑ J : OddTwin.M 𝓚 u', ∑ B : OddTwin.M 𝓚 (n - u'),
            if J.val * B.val = G then φ (degType B.val) else 0) *
          (∑ v' ∈ V_sub, ∑ A₀ : OddTwin.M 𝓚 (n - v'),
            if A₀.val ∣ G - h then ((OddTwin.moebius 𝓚 A₀.val : ℤ) : ℝ) else 0)
        else 0 := by
    unfold exactWeightedSum
    refine Finset.sum_congr rfl fun G hG => ?_
    have hGF : G - h = C a * (dswG a' h' G) := by
      dsimp only [a', h', dswG]
      have h1 : C a * C a⁻¹ = (1 : Poly) := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
      calc
        G - h = (C a * C a⁻¹) * G - (C a * C a⁻¹) * h := by rw [h1, one_mul, one_mul]
        _ = C a * (C a⁻¹ * G + (- C a⁻¹ * h)) := by ring
    have hr_iff : DswCartierPellet.dswRough y (G * dswG a' h' G) ↔
        dswRough 𝓚 y ((G - h) * G) := by
      rw [← dswRough_iff_odd, hGF,
        show (C a * dswG a' h' G) * G = C a * (G * dswG a' h' G) by ring,
        dswRough_C_mul_iff ha]
    by_cases hr : DswCartierPellet.dswRough y (G * dswG a' h' G)
    · rw [ite_eq_left hr, ite_eq_left (hr_iff.mp hr)]
      obtain ⟨hsqGF, hroughGF⟩ := (DswCartierPellet.dswRough_iff y (G * dswG a' h' G)).mp hr
      obtain ⟨hcopGh', hcopFh', _, hsqG, hsqF⟩ := coprime_of_squarefree_mul_affine ha' hsqGF
      have hroughG : OddGoldbach.rough y G := (rough_mul.mp hroughGF).1
      have hroughF : OddGoldbach.rough y (dswG a' h' G) := (rough_mul.mp hroughGF).2
      have hF : dswG a' h' G ∈ OddGoldbach.monics n := G_mem_monics hh'_top hG
      congr 1
      · rw [pluck_sum_eq hd0 hd1 hG hsqG hroughG f_φ]
        have hvan : ¬ (∃ j ∈ degType G, (j : ℝ) < d * (n : ℝ)) → f_φ (degType G) = 0 := by
          intro hno
          dsimp only [f_φ]
          refine Multiset.sum_eq_zero fun x hx => ?_
          obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
          have hsle := Multiset.mem_powerset.mp hs
          by_contra hnz
          dsimp only [φ_U] at hnz
          by_cases hc : s.sum ≤ n ∧ (n - s.sum) ∈ U_sub
          · rw [ite_eq_left hc] at hnz
            obtain ⟨m, hm, hmlt⟩ := hφ_supp (n - s.sum) hc.2 s (by omega) hnz
            exact hno ⟨m, Multiset.mem_of_le hsle hm, hmlt⟩
          · exact hnz (ite_eq_right hc)
        have hpluck : (if (∃ j ∈ degType G, (j : ℝ) < d * (n : ℝ)) then f_φ (degType G) else 0) =
            f_φ (degType G) := by
          by_cases hex : ∃ j ∈ degType G, (j : ℝ) < d * (n : ℝ)
          · rw [ite_eq_left hex]
          · rw [ite_eq_right hex, hvan hex]
        rw [hpluck]
        exact powerset_degType_eq_JB_sum hU hG hsqG hroughG φ
      · refine Finset.sum_congr rfl fun v' hv' => ?_
        have hv'n : v' ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hV hv')).1)
        exact marks_sum_eq_A0_sum ha hv'n hF hsqF hroughF hcopFh'
    · rw [ite_eq_right hr, ite_eq_right (mt hr_iff.mpr hr)]
  rw [hRHS]
  -- Swap sums in `realCofactorSliceSum` to group by `G := J.val * B.val ∈ OddGoldbach.monics n`!
  unfold realCofactorSliceSum
  have hslice : ∀ v' ∈ V_sub, ∀ u' ∈ U_sub,
      (∑ A₀ : OddTwin.M 𝓚 (n - v'), ∑ J : OddTwin.M 𝓚 u', ∑ B : OddTwin.M 𝓚 (n - u'),
          if A₀.val ∣ J.val * B.val - h ∧ dswRough 𝓚 y ((J.val * B.val - h) * (J.val * B.val)) then
            ((OddTwin.moebius 𝓚 A₀.val : ℤ) : ℝ) * φ (degType B.val)
          else 0) =
      ∑ G ∈ OddGoldbach.monics n,
        if dswRough 𝓚 y ((G - h) * G) then
          (∑ J : OddTwin.M 𝓚 u', ∑ B : OddTwin.M 𝓚 (n - u'),
            if J.val * B.val = G then φ (degType B.val) else 0) *
          (∑ A₀ : OddTwin.M 𝓚 (n - v'),
            if A₀.val ∣ G - h then ((OddTwin.moebius 𝓚 A₀.val : ℤ) : ℝ) else 0)
        else 0 := by
    intro v' _ u' hu'
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (hU hu'))
    have hJB_mem : ∀ (J : OddTwin.M 𝓚 u') (B : OddTwin.M 𝓚 (n - u')),
        J.val * B.val ∈ OddGoldbach.monics n := fun J B =>
      mem_monics.mpr ⟨J.2.1.mul B.2.1, by rw [J.2.1.natDegree_mul B.2.1, J.2.2, B.2.2]; omega⟩
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    -- Partition `(J, B)` fiberwise by `G = J.val * B.val ∈ OddGoldbach.monics n`:
    have hprod_sum :
        (∑ J : OddTwin.M 𝓚 u', ∑ B : OddTwin.M 𝓚 (n - u'),
          ∑ A₀ : OddTwin.M 𝓚 (n - v'),
            if A₀.val ∣ J.val * B.val - h ∧ dswRough 𝓚 y ((J.val * B.val - h) * (J.val * B.val)) then
              ((OddTwin.moebius 𝓚 A₀.val : ℤ) : ℝ) * φ (degType B.val)
            else 0) =
        ∑ p : OddTwin.M 𝓚 u' × OddTwin.M 𝓚 (n - u'),
          if dswRough 𝓚 y ((p.1.val * p.2.val - h) * (p.1.val * p.2.val)) then
            φ (degType p.2.val) *
              ∑ A₀ : OddTwin.M 𝓚 (n - v'),
                if A₀.val ∣ p.1.val * p.2.val - h then ((OddTwin.moebius 𝓚 A₀.val : ℤ) : ℝ) else 0
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun B _ => ?_
      by_cases hr : dswRough 𝓚 y ((J.val * B.val - h) * (J.val * B.val))
      · rw [ite_eq_left hr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A₀ _ => ?_
        by_cases hA : A₀.val ∣ J.val * B.val - h
        · rw [ite_eq_left ⟨hA, hr⟩, ite_eq_left hA, mul_comm]
        · rw [ite_eq_right (fun hc => hA hc.1), ite_eq_right hA, mul_zero]
      · rw [ite_eq_right hr]
        exact Finset.sum_eq_zero fun A₀ _ => ite_eq_right (fun hc => hr hc.2)
    rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to
      (g := fun p : OddTwin.M 𝓚 u' × OddTwin.M 𝓚 (n - u') => p.1.val * p.2.val)
      (fun p _ => hJB_mem p.1 p.2)]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hr : dswRough 𝓚 y ((G - h) * G)
    · rw [ite_eq_left hr, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases heq : J.val * B.val = G
      · rw [ite_eq_left heq, heq, ite_eq_left hr, ite_eq_left rfl]
      · rw [ite_eq_right heq, ite_eq_right heq, zero_mul]
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [(mem_filter.mp hp).2, ite_eq_right hr]
  change (∑ v' ∈ V_sub, ∑ u' ∈ U_sub,
    ∑ A₀ : OddTwin.M 𝓚 (n - v'), ∑ J : OddTwin.M 𝓚 u', ∑ B : OddTwin.M 𝓚 (n - u'),
      if A₀.val ∣ J.val * B.val - h ∧ dswRough 𝓚 y ((J.val * B.val - h) * (J.val * B.val)) then
        ((OddTwin.moebius 𝓚 A₀.val : ℤ) : ℝ) * φ (degType B.val)
      else 0) = _
  rw [Finset.sum_congr rfl fun v' hv' => Finset.sum_congr rfl fun u' hu' => hslice v' hv' u' hu']
  simp_rw [Finset.sum_comm (s := U_sub) (t := OddGoldbach.monics n)]
  rw [Finset.sum_comm (s := V_sub) (t := OddGoldbach.monics n)]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases hr : dswRough 𝓚 y ((G - h) * G)
  · rw [ite_eq_left hr, Finset.sum_comm (s := V_sub) (t := U_sub), Finset.sum_mul]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [ite_eq_left hr]
  · rw [ite_eq_right hr]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right hr

set_option maxHeartbeats 1500000 in
theorem small_cofactor_slice_bound_aux
    (d v_lo v_hi C_φ ε : ℝ)
    (hd0 : 0 < d) (hdv : d < v_lo) (hv0 : 0 ≤ v_lo) (hvhi : v_lo < v_hi) (hhi : v_hi < 1 / 2)
    (hd2 : d + 2 * v_hi < 1) (hCφ : 0 ≤ C_φ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ V_sub U_sub : Finset ℕ,
      V_sub ⊆ DswBreach.Types.interval n v_lo v_hi →
      U_sub ⊆ Finset.range (n + 1) →
      ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
      h - C (1 - a) * X ^ n ∈ dswV 𝓚 n →
      ∀ φ : Multiset ℕ → ℝ,
        (∀ s, |φ s| ≤ C_φ) →
        (∀ u' ∈ U_sub, ∀ s : Multiset ℕ, s.sum = n - u' → φ s ≠ 0 →
          ∃ m ∈ s, (m : ℝ) < d * (n : ℝ)) →
        ‖cofactorSliceSum 𝓚 n y V_sub U_sub h φ‖ ≤
          DswBreach.Types.targetScale n y h ε := by
  have hd1 : d < 1 := by linarith
  obtain ⟨k, hk, hbd⟩ := exact_weighted_double_row_bound
    d v_lo v_hi (2 * C_φ) ε hd0 hdv hv0 hvhi hhi hd2 (by positivity) hε
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  obtain ⟨N, hN⟩ := hbd κ hκ0 hκk
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  intro y V_sub U_sub hV hU a ha h hh0 hh_top φ hφ_bd hφ_supp
  rw [cofactorSliceSum_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hh_odd : h - C (1 - a) * X ^ n ∈ OddGoldbach.vectors n := by
    rwa [← dswV_eq_odd]
  rw [realCofactorSliceSum_eq_exactWeightedSum hn1 hd0 hd1 hV hU ha hh_odd φ hφ_supp]
  let φ_U : Multiset ℕ → ℝ := fun s => if s.sum ≤ n ∧ (n - s.sum) ∈ U_sub then φ s else 0
  let f_φ : Multiset ℕ → ℝ := fun t => ((t.powerset).map φ_U).sum
  have hφ_U_bd : ∀ s, |φ_U s| ≤ C_φ := by
    intro s
    dsimp only [φ_U]
    split_ifs
    · exact hφ_bd s
    · rw [abs_zero]; exact hCφ
  have hV_deg : V_sub ⊆ DswLeastPrime.degRange v_lo v_hi n := hV
  have ha' : (a⁻¹ : 𝓚) ≠ 0 := inv_ne_zero ha
  have hh'0 : (- C a⁻¹ * h : Poly) ≠ 0 := by
    rw [neg_mul]
    exact neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr ha') hh0)
  have hh'_top : (- C a⁻¹ * h) - C (1 - a⁻¹) * X ^ n ∈ OddGoldbach.vectors n :=
    swapped_vectors_mem ha hh_odd
  have hmain := hN n hnN V_sub hV_deg a⁻¹ ha' (- C a⁻¹ * h) hh'0 hh'_top
    (DswLeastPrime.shareW d n f_φ)
    (fun v X => (shareW_powerset_bound d n hCφ hφ_U_bd v X).1)
    (fun v X => (shareW_powerset_bound d n hCφ hφ_U_bd v X).2)
  refine hmain.trans_eq ?_
  have hav : OddGoldbach.avoid y (- C a⁻¹ * h) = dswDensity 𝓚 y h := by
    have h1 : (- C a⁻¹ * h : Poly) = C (- a⁻¹) * h := by rw [C_neg, neg_mul]
    rw [h1, avoid_C_mul_eq y (neg_ne_zero.mpr ha') h, ← dswDensity_eq_odd]
  rw [hav]
  unfold DswBreach.Types.targetScale
  dsimp only [y, OddCarrier.𝓺]
  ring

end WithOddCarrier

theorem small_cofactor_slice_bound
    (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (d v_lo v_hi C_φ ε : ℝ)
    (hd0 : 0 < d) (hdv : d < v_lo) (hv0 : 0 ≤ v_lo) (hvhi : v_lo < v_hi) (hhi : v_hi < 1 / 2)
    (hd2 : d + 2 * v_hi < 1) (hCφ : 0 ≤ C_φ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ V_sub U_sub : Finset ℕ,
      V_sub ⊆ DswBreach.Types.interval n v_lo v_hi →
      U_sub ⊆ Finset.range (n + 1) →
      ∀ (a : K), a ≠ 0 → ∀ h : K[X], h ≠ 0 →
      h - C (1 - a) * X ^ n ∈ dswV K n →
      ∀ φ : Multiset ℕ → ℝ,
        (∀ s, |φ s| ≤ C_φ) →
        (∀ u' ∈ U_sub, ∀ s : Multiset ℕ, s.sum = n - u' → φ s ≠ 0 →
          ∃ m ∈ s, (m : ℝ) < d * (n : ℝ)) →
        ‖cofactorSliceSum K n y V_sub U_sub h φ‖ ≤
          DswBreach.Types.targetScale n y h ε :=
  @small_cofactor_slice_bound_aux p (DswLeastPrime.mkOddData3 K p hp)
    d v_lo v_hi C_φ ε hd0 hdv hv0 hvhi hhi hd2 hCφ hε

end

end DswBreach.SmallCofactor

end
