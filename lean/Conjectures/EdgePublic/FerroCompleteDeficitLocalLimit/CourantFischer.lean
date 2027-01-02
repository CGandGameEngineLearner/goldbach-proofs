import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.SpinSpace
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.FreeBoson
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.TorFourier

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open scoped BigOperators RealInnerProductSpace
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-! ### Part 1: Finite sorting and Courant-Fischer trace comparison -/

lemma exists_monotone_equiv.{u} {α : Type u} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Monotone (f ∘ e) := by
  suffices h : ∀ (n : ℕ) (β : Type u) [Fintype β] [DecidableEq β] (g : β → ℝ),
      Fintype.card β = n → ∃ e : Fin n ≃ β, Monotone (g ∘ e) from
    h (Fintype.card α) α f rfl
  intro n
  induction n with
  | zero =>
    intro β _ _ g hc
    have hE : IsEmpty β := Fintype.card_eq_zero_iff.mp hc
    refine ⟨Equiv.equivOfIsEmpty (Fin 0) β, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro β _ _ g hc
    have hne : (Finset.univ : Finset β).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hc]; omega)
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ g hne
    let β' := {b : β // b ≠ a₀}
    have hc' : Fintype.card β' = m := by
      have hcard : Fintype.card β' = (Finset.univ.erase a₀).card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun (x : β') _ => x.1)
          (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc]
      omega
    obtain ⟨e', he'⟩ := ih β' (fun x => g x.1) hc'
    let e : Fin (m + 1) ≃ β :=
      { toFun := Fin.cases a₀ (fun i => (e' i).1)
        invFun := fun b => if hb : b = a₀ then 0 else (e'.symm ⟨b, hb⟩).succ
        left_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            have hne' : (e' j).1 ≠ a₀ := (e' j).2
            simp [hne']
        right_inv := fun b => by
          by_cases hb : b = a₀
          · simp [hb]
          · simp [hb] }
    refine ⟨e, fun i j hij => ?_⟩
    refine Fin.cases (motive := fun i => i ≤ j → g (e i) ≤ g (e j)) ?_ ?_ i hij
    · intro _
      exact ha₀ (e j) (Finset.mem_univ _)
    · intro i' hij'
      refine Fin.cases (motive := fun j => i'.succ ≤ j → g (e i'.succ) ≤ g (e j)) ?_ ?_ j hij'
      · intro h0; exact (Nat.not_succ_le_zero _ h0).elim
      · intro j' hle
        exact he' (Nat.le_of_succ_le_succ hle)

/-- Courant-Fischer heat-trace comparison under a near-isometric linear map `T` on the
    low-energy spectral subspace `S`. -/
theorem courant_fischer_trace_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E₁) (lam : ι₁ → ℝ)
    (b₂ : OrthonormalBasis ι₂ ℝ E₂) (mu : ι₂ → ℝ)
    (S : Finset ι₁) (T : E₁ →ₗ[ℝ] E₂)
    {L δ η u : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hu : 0 ≤ u)
    (hmu_nn : ∀ j : ι₂, 0 ≤ mu j)
    (hSL : ∀ i ∈ S, 0 ≤ lam i ∧ lam i ≤ L)
    (hnorm : ∀ v ∈ Submodule.span ℝ ((fun i => b₁ i) '' (S : Set ι₁)),
      (1 - δ) * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2)
    (henergy : ∀ v ∈ Submodule.span ℝ ((fun i => b₁ i) '' (S : Set ι₁)),
      (∑ j : ι₂, mu j * ⟪b₂ j, T v⟫ ^ 2) ≤ (∑ i : ι₁, lam i * ⟪b₁ i, v⟫ ^ 2) + η * ‖v‖ ^ 2) :
    (∑ i ∈ S, Real.exp (-u * lam i)) ≤
      Real.exp (u * ((η + δ * L) / (1 - δ))) * ∑ j : ι₂, Real.exp (-u * mu j) := by
  let V_S : Submodule ℝ E₁ := Submodule.span ℝ ((fun i => b₁ i) '' (S : Set ι₁))
  set m : ℕ := Fintype.card S
  set n : ℕ := Fintype.card ι₂
  obtain ⟨e₁, he₁⟩ := exists_monotone_equiv (fun x : S => lam x.1)
  obtain ⟨e₂, he₂⟩ := exists_monotone_equiv mu
  have hm_eq : m = S.card := Fintype.card_coe S
  have : Module.Finite ℝ E₁ := Module.Finite.of_basis b₁.toBasis
  have : Module.Finite ℝ E₂ := Module.Finite.of_basis b₂.toBasis
  -- First show `m ≤ n` via injectivity of `T` on `V_S`.
  have hT_inj : Function.Injective (T.domRestrict V_S) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hTv : T v.1 = 0 := LinearMap.mem_ker.mp hv
    have hn := hnorm v.1 v.2
    rw [hTv, norm_zero, zero_pow two_ne_zero] at hn
    have hnorm0 : ‖v.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1‖]
    have hv0 : v.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact Subtype.ext hv0
  have hli_S : LinearIndependent ℝ (fun x : S => b₁ x.1) :=
    b₁.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have hfin_VS : Module.finrank ℝ V_S = m := by
    have hrange : Set.range (fun x : S => b₁ x.1) = (fun i => b₁ i) '' (S : Set ι₁) := by
      ext v; simp
    have hspan_eq : V_S = Submodule.span ℝ (Set.range fun x : S => b₁ x.1) := by
      dsimp [V_S]; rw [hrange]
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hspan_eq)).trans (finrank_span_eq_card hli_S)
  have hfin_E2 : Module.finrank ℝ E₂ = n := b₂.repr.finrank_eq.trans (by simp [n])
  have hmn : m ≤ n := by
    have h1 : Module.finrank ℝ V_S ≤ Module.finrank ℝ E₂ :=
      LinearMap.finrank_le_finrank_of_injective hT_inj
    omega
  -- Key min-max eigenvalue inequality for each `k : Fin m`.
  have hmin_max : ∀ k : Fin m,
      mu (e₂ ⟨k.1, lt_of_lt_of_le k.2 hmn⟩) ≤ lam (e₁ k).1 + (η + δ * L) / (1 - δ) := by
    intro k
    let prefixIdx := Fin (k.1 + 1)
    let U_k : Submodule ℝ E₁ :=
      Submodule.span ℝ (Set.range fun r : prefixIdx => b₁ (e₁ ⟨r.1, by omega⟩).1)
    have hUk_le : U_k ≤ V_S := by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨r, rfl⟩
      exact Submodule.subset_span (Set.mem_image_of_mem _ (e₁ ⟨r.1, by omega⟩).2)
    have hli_k : LinearIndependent ℝ (fun r : prefixIdx => b₁ (e₁ ⟨r.1, by omega⟩).1) := by
      refine b₁.orthonormal.linearIndependent.comp
        (fun r : prefixIdx => (e₁ ⟨r.1, by omega⟩).1) ?_
      intro r₁ r₂ hEq
      have h1 : (⟨r₁.1, by omega⟩ : Fin m) = ⟨r₂.1, by omega⟩ :=
        e₁.injective (Subtype.ext hEq)
      exact Fin.ext (show r₁.1 = r₂.1 from congr_arg (Fin.val : Fin m → ℕ) h1)
    have hfin_Uk : Module.finrank ℝ U_k = k.1 + 1 := by
      rw [finrank_span_eq_card hli_k, Fintype.card_fin]
    let Φ : U_k →ₗ[ℝ] (Fin k.1 → ℝ) :=
      { toFun := fun v s => ⟪b₂ (e₂ ⟨s.1, by omega⟩), T v.1⟫
        map_add' := fun v w => by funext s; simp [map_add, inner_add_right]
        map_smul' := fun c v => by funext s; simp [map_smul, inner_smul_right] }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ
      have hr_le : Module.finrank ℝ (LinearMap.range Φ) ≤ k.1 := by
        calc Module.finrank ℝ (LinearMap.range Φ)
            ≤ Module.finrank ℝ (Fin k.1 → ℝ) := Submodule.finrank_le _
          _ = k.1 := by simp
      omega
    have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hv0 : v.1 ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hv_norm_pos : 0 < ‖v.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have horth_T : ∀ s : Fin n, s.1 < k.1 → ⟪b₂ (e₂ s), T v.1⟫ = 0 := by
      intro s hs
      have hΦ := congr_fun (LinearMap.mem_ker.mp hv_ker) ⟨s.1, hs⟩
      simpa [Φ] using hΦ
    -- Lower bound `∑ j, mu j * ⟪b₂ j, T v⟫² ≥ mu (e₂ k) * ‖T v‖²`.
    set k2 : Fin n := ⟨k.1, lt_of_lt_of_le k.2 hmn⟩
    have hTv_norm : ‖T v.1‖ ^ 2 = ∑ s : Fin n, ⟪b₂ (e₂ s), T v.1⟫ ^ 2 := by
      have hp := b₂.sum_sq_norm_inner_right (T v.1)
      rw [← hp]
      simpa [Real.norm_eq_abs, sq_abs] using
        (Fintype.sum_equiv e₂ (fun s => ⟪b₂ (e₂ s), T v.1⟫ ^ 2)
          (fun j => ⟪b₂ j, T v.1⟫ ^ 2) (fun _ => rfl)).symm
    have hLHS_ge : mu (e₂ k2) * ‖T v.1‖ ^ 2 ≤ ∑ j : ι₂, mu j * ⟪b₂ j, T v.1⟫ ^ 2 := by
      rw [← Fintype.sum_equiv e₂ (fun s => mu (e₂ s) * ⟪b₂ (e₂ s), T v.1⟫ ^ 2)
        (fun j => mu j * ⟪b₂ j, T v.1⟫ ^ 2) (fun _ => rfl), hTv_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hs : s.1 < k.1
      · rw [horth_T s hs]; simp
      · have hle : k2 ≤ s := by dsimp [k2]; exact Nat.le_of_not_lt hs
        exact mul_le_mul_of_nonneg_right (he₂ hle) (sq_nonneg _)
    -- Upper bound `∑ i, lam i * ⟪b₁ i, v⟫² ≤ lam (e₁ k) * ‖v‖²`.
    have hv_orth : ∀ i : ι₁, (∀ r : prefixIdx, i ≠ (e₁ ⟨r.1, by omega⟩).1) → ⟪b₁ i, v.1⟫ = 0 := by
      intro i hi
      have hmem : v.1 ∈ U_k := v.2
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [inner_add_right, hx, hy])
        (fun a x _ hx => by simp [inner_smul_right, hx]) hmem
      rintro _ ⟨r, rfl⟩
      exact b₁.orthonormal.2 (hi r)
    have hv_norm : ‖v.1‖ ^ 2 = ∑ i : ι₁, ⟪b₁ i, v.1⟫ ^ 2 := by
      have hp := b₁.sum_sq_norm_inner_right v.1
      simpa [Real.norm_eq_abs, sq_abs] using hp.symm
    have hRHS_le : (∑ i : ι₁, lam i * ⟪b₁ i, v.1⟫ ^ 2) ≤ lam (e₁ k).1 * ‖v.1‖ ^ 2 := by
      rw [hv_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hEx : ∃ r : prefixIdx, i = (e₁ ⟨r.1, by omega⟩).1
      · rcases hEx with ⟨r, rfl⟩
        have hle : (⟨r.1, by omega⟩ : Fin m) ≤ k := Nat.le_of_lt_succ r.2
        exact mul_le_mul_of_nonneg_right (he₁ hle) (sq_nonneg _)
      · push Not at hEx
        rw [hv_orth i hEx]; simp
    have hE := henergy v.1 (hUk_le v.2)
    have hN := hnorm v.1 (hUk_le v.2)
    have hcomb : mu (e₂ k2) * ((1 - δ) * ‖v.1‖ ^ 2) ≤ (lam (e₁ k).1 + η) * ‖v.1‖ ^ 2 := by
      calc mu (e₂ k2) * ((1 - δ) * ‖v.1‖ ^ 2)
          ≤ mu (e₂ k2) * ‖T v.1‖ ^ 2 := mul_le_mul_of_nonneg_left hN (hmu_nn (e₂ k2))
        _ ≤ ∑ j : ι₂, mu j * ⟪b₂ j, T v.1⟫ ^ 2 := hLHS_ge
        _ ≤ (∑ i : ι₁, lam i * ⟪b₁ i, v.1⟫ ^ 2) + η * ‖v.1‖ ^ 2 := hE
        _ ≤ lam (e₁ k).1 * ‖v.1‖ ^ 2 + η * ‖v.1‖ ^ 2 := by linarith
        _ = (lam (e₁ k).1 + η) * ‖v.1‖ ^ 2 := by ring
    have hdiv1 : mu (e₂ k2) * (1 - δ) ≤ lam (e₁ k).1 + η := by
      have : (mu (e₂ k2) * (1 - δ)) * ‖v.1‖ ^ 2 ≤ (lam (e₁ k).1 + η) * ‖v.1‖ ^ 2 := by
        linarith
      exact le_of_mul_le_mul_right this hv_norm_pos
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hlamL : lam (e₁ k).1 ≤ L := (hSL _ (e₁ k).2).2
    rw [← sub_nonneg] at hlamL ⊢
    have hdiff : lam (e₁ k).1 + (η + δ * L) / (1 - δ) - mu (e₂ k2) =
        ((lam (e₁ k).1 + η - mu (e₂ k2) * (1 - δ)) + δ * (L - lam (e₁ k).1)) / (1 - δ) := by
      field_simp [h1δ.ne']; ring
    rw [hdiff]
    exact div_nonneg (by nlinarith) h1δ.le
  -- Sum the exponential comparison over `k : Fin m` and inject into `Fin n`.
  have hsumS : (∑ i ∈ S, Real.exp (-u * lam i)) = ∑ k : Fin m, Real.exp (-u * lam (e₁ k).1) := by
    rw [← Finset.sum_coe_sort S (fun i => Real.exp (-u * lam i))]
    exact (Fintype.sum_equiv e₁ (fun k => Real.exp (-u * lam (e₁ k).1))
      (fun x : S => Real.exp (-u * lam x.1)) (fun _ => rfl)).symm
  have hsum2 : (∑ j : ι₂, Real.exp (-u * mu j)) = ∑ s : Fin n, Real.exp (-u * mu (e₂ s)) :=
    (Fintype.sum_equiv e₂ (fun s => Real.exp (-u * mu (e₂ s)))
      (fun j => Real.exp (-u * mu j)) (fun _ => rfl)).symm
  rw [hsumS, hsum2, Finset.mul_sum]
  have hstep1 : (∑ k : Fin m, Real.exp (-u * lam (e₁ k).1)) ≤
      ∑ k : Fin m, Real.exp (u * ((η + δ * L) / (1 - δ))) *
        Real.exp (-u * mu (e₂ ⟨k.1, lt_of_lt_of_le k.2 hmn⟩)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmk := hmin_max k
    have := mul_le_mul_of_nonneg_left hmk hu
    linarith
  refine hstep1.trans ?_
  let embFin : Fin m ↪ Fin n := ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hmn⟩,
    fun a b h => Fin.ext (show a.1 = b.1 from congr_arg (Fin.val : Fin n → ℕ) h)⟩
  have hmap : (∑ k : Fin m, Real.exp (u * ((η + δ * L) / (1 - δ))) *
      Real.exp (-u * mu (e₂ (embFin k)))) =
      ∑ s ∈ Finset.univ.map embFin, Real.exp (u * ((η + δ * L) / (1 - δ))) *
        Real.exp (-u * mu (e₂ s)) := by
    rw [Finset.sum_map]
  exact hmap.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-! ### Part 2: Real `p`-particle Fourier basis, symmetrized zero-mode-free space `F0Euc` -/

abbrev VecP (l p : ℕ) := EuclideanSpace ℝ (Tuple l p)

def toEucP (l p : ℕ) : (Tuple l p → ℝ) ≃ₗ[ℝ] VecP l p :=
  (WithLp.linearEquiv 2 ℝ (Tuple l p → ℝ)).symm

@[simp] lemma toEucP_ofLp {l p : ℕ} (φ : Tuple l p → ℝ) : (toEucP l p φ).ofLp = φ := rfl
@[simp] lemma toEucP_symm_apply {l p : ℕ} (v : VecP l p) : (toEucP l p).symm v = v.ofLp := rfl

lemma eucP_inner_eq_dot {l p : ℕ} (u v : VecP l p) :
    ⟪u, v⟫ = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simpa [star_trivial] using dotProduct_comm v.ofLp u.ofLp

lemma eucP_norm_sq_eq_dot {l p : ℕ} (v : VecP l p) :
    ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

def fModeP (l p : ℕ) (k x : Tuple l p) : ℝ := ∏ j : Fin p, fMode l (k j) (x j)

def fHatP (l p : ℕ) (φ : Tuple l p → ℝ) (k : Tuple l p) : ℝ :=
  ∑ x : Tuple l p, fModeP l p k x * φ x

lemma fModeP_orthonormal (l p : ℕ) (k j : Tuple l p) :
    ∑ x : Tuple l p, fModeP l p k x * fModeP l p j x = if k = j then 1 else 0 := by
  simp_rw [fModeP, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (r : Fin p) (a : TorX l) => fMode l (k r) a * fMode l (j r) a)]
  simp_rw [fMode_orthonormal]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp only [hkj, ↓reduceIte]
    have hex : ∃ r : Fin p, k r ≠ j r := by
      by_contra hall; push Not at hall; exact hkj (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

lemma fModeP_dual_orthonormal (l p : ℕ) (x y : Tuple l p) :
    ∑ k : Tuple l p, fModeP l p k x * fModeP l p k y = if x = y then 1 else 0 := by
  simp_rw [fModeP, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (r : Fin p) (a : TorX l) => fMode l a (x r) * fMode l a (y r))]
  simp_rw [fMode_dual_orthonormal]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ r : Fin p, x r ≠ y r := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

lemma fModeP_expand (l p : ℕ) (φ : Tuple l p → ℝ) (x : Tuple l p) :
    ∑ k : Tuple l p, fHatP l p φ k * fModeP l p k x = φ x := by
  simp_rw [fHatP, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Tuple l p,
      ∑ k : Tuple l p, fModeP l p k y * φ y * fModeP l p k x =
      φ y * ∑ k : Tuple l p, fModeP l p k y * fModeP l p k x := fun y => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hinner, fModeP_dual_orthonormal]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma fModeP_parseval (l p : ℕ) (φ : Tuple l p → ℝ) :
    ∑ k : Tuple l p, (fHatP l p φ k) ^ 2 = ∑ x : Tuple l p, (φ x) ^ 2 := by
  have h1 : ∑ x : Tuple l p, (φ x) ^ 2 =
      ∑ x : Tuple l p, (∑ k : Tuple l p, fHatP l p φ k * fModeP l p k x) *
        (∑ j : Tuple l p, fHatP l p φ j * fModeP l p j x) := by
    refine Finset.sum_congr rfl fun x _ => by rw [fModeP_expand, sq]
  rw [h1]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun k _ => ?_).symm
  rw [Finset.sum_comm]
  have hinner : ∀ j : Tuple l p,
      ∑ x : Tuple l p, fHatP l p φ k * fModeP l p k x * (fHatP l p φ j * fModeP l p j x) =
      (fHatP l p φ k * fHatP l p φ j) * ∑ x : Tuple l p, fModeP l p k x * fModeP l p j x := fun j => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hinner, fModeP_orthonormal]
  rw [Finset.sum_eq_single k]
  · simp [sq]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Free `p`-particle Dirichlet form on `Tuple l p → ℝ`. -/
def H0_quad (l p : ℕ) (φ : Tuple l p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin p, ∑ r : Fin 3, ∑ x : Tuple l p,
    (φ (Function.update x j (shiftCoord l r (x j))) - φ x) ^ 2

lemma H0_quad_eq_spectral (l p : ℕ) (φ : Tuple l p → ℝ) :
    H0_quad l p φ = ∑ k : Tuple l p, enP l p k * (fHatP l p φ k) ^ 2 := by
  unfold H0_quad enP
  simp_rw [Finset.sum_mul]
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Slice `Tuple l p` into coordinate `j` and the remaining `p - 1` coordinates `Rest`.
  let Rest := {i : Fin p // i ≠ j}
  let merge : TorX l × (Rest → TorX l) ≃ Tuple l p :=
    { toFun := fun ⟨a, y⟩ i => if h : i = j then a else y ⟨i, h⟩
      invFun := fun x => (x j, fun i => x i.1)
      left_inv := fun ⟨a, y⟩ => by
        refine Prod.ext (by simp) ?_
        funext i; simp [i.2]
      right_inv := fun x => by
        funext i; by_cases h : i = j <;> simp [h] }
  have hupd : ∀ (a : TorX l) (y : Rest → TorX l) (b : TorX l),
      Function.update (merge (a, y)) j b = merge (b, y) := by
    intro a y b; funext i; by_cases h : i = j <;> simp [merge, h]
  have hLHS : (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ x : Tuple l p,
        (φ (Function.update x j (shiftCoord l r (x j))) - φ x) ^ 2 =
      ∑ y : Rest → TorX l, ∑ a : TorX l, en l a * (fHat l (fun z => φ (merge (z, y))) a) ^ 2 := by
    have hswap : ∑ r : Fin 3, ∑ x : Tuple l p,
          (φ (Function.update x j (shiftCoord l r (x j))) - φ x) ^ 2 =
        ∑ y : Rest → TorX l, ∑ r : Fin 3, ∑ z : TorX l,
          (φ (merge (shiftCoord l r z, y)) - φ (merge (z, y))) ^ 2 := by
      have h1 : ∀ r : Fin 3, ∑ x : Tuple l p,
            (φ (Function.update x j (shiftCoord l r (x j))) - φ x) ^ 2 =
          ∑ y : Rest → TorX l, ∑ z : TorX l,
            (φ (merge (shiftCoord l r z, y)) - φ (merge (z, y))) ^ 2 := by
        intro r
        rw [← Fintype.sum_equiv merge
          (fun q : TorX l × (Rest → TorX l) =>
            (φ (Function.update (merge q) j (shiftCoord l r (merge q j))) - φ (merge q)) ^ 2)
          _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        have hmj : merge (z, y) j = z := by simp [merge]
        rw [hmj, hupd]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => fMode_dirichlet l (fun z => φ (merge (z, y)))
  -- Now apply Parseval on the remaining `Rest` coordinates for each fixed `a = k j`!
  have hRHS : (∑ k : Tuple l p, en l (k j) * (fHatP l p φ k) ^ 2) =
      ∑ a : TorX l, en l a * ∑ ky : Rest → TorX l, (fHatP l p φ (merge (a, ky))) ^ 2 := by
    rw [← Fintype.sum_equiv merge
      (fun q : TorX l × (Rest → TorX l) => en l (merge q j) * (fHatP l p φ (merge q)) ^ 2)
      _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ky _ => by simp [merge]
  rw [hLHS, Finset.sum_comm, hRHS]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (en l a * ·) ?_
  -- Show `∑ y, (fHat l (fun z => φ (merge (z, y))) a)² = ∑ ky, (fHatP l p φ (merge (a, ky)))²`
  -- via orthonormal basis `gMode ky y = ∏ r : Rest, fMode l (ky r) (y r)` on `Rest → TorX l`.
  let gMode : (Rest → TorX l) → (Rest → TorX l) → ℝ :=
    fun ky y => ∏ r : Rest, fMode l (ky r) (y r)
  have hg_orth : ∀ ky₁ ky₂ : Rest → TorX l,
      ∑ y : Rest → TorX l, gMode ky₁ y * gMode ky₂ y = if ky₁ = ky₂ then 1 else 0 := by
    intro ky₁ ky₂
    simp_rw [gMode, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (r : Rest) (b : TorX l) => fMode l (ky₁ r) b * fMode l (ky₂ r) b)]
    simp_rw [fMode_orthonormal]
    by_cases hEq : ky₁ = ky₂
    · subst hEq; simp
    · simp only [hEq, ↓reduceIte]
      have hex : ∃ r : Rest, ky₁ r ≠ ky₂ r := by
        by_contra hall; push Not at hall; exact hEq (funext hall)
      rcases hex with ⟨r, hr⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  have hg_dual : ∀ y₁ y₂ : Rest → TorX l,
      ∑ ky : Rest → TorX l, gMode ky y₁ * gMode ky y₂ = if y₁ = y₂ then 1 else 0 := by
    intro y₁ y₂
    simp_rw [gMode, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (r : Rest) (b : TorX l) => fMode l b (y₁ r) * fMode l b (y₂ r))]
    simp_rw [fMode_dual_orthonormal]
    by_cases hEq : y₁ = y₂
    · subst hEq; simp
    · simp only [hEq, ↓reduceIte]
      have hex : ∃ r : Rest, y₁ r ≠ y₂ r := by
        by_contra hall; push Not at hall; exact hEq (funext hall)
      rcases hex with ⟨r, hr⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  have hfHat_eq : ∀ ky : Rest → TorX l,
      fHatP l p φ (merge (a, ky)) =
        ∑ y : Rest → TorX l, gMode ky y * fHat l (fun z => φ (merge (z, y))) a := by
    intro ky
    unfold fHatP fHat
    rw [← Fintype.sum_equiv merge
      (fun q : TorX l × (Rest → TorX l) => fModeP l p (merge (a, ky)) (merge q) * φ (merge q))
      _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfp : fModeP l p (merge (a, ky)) (merge (z, y)) = fMode l a z * gMode ky y := by
      unfold fModeP gMode
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp [merge]
      · refine Finset.prod_bij (fun (i : Fin p) (hi : i ∈ Finset.univ.erase j) =>
            (⟨i, (Finset.mem_erase.mp hi).1⟩ : Rest))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by have hne := (Finset.mem_erase.mp hi).1; simp [merge, hne])
    rw [hfp]; ring
  simp_rw [hfHat_eq, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun y₁ _ => ?_).symm
  rw [Finset.sum_comm]
  have hinner : ∀ y₂ : Rest → TorX l,
      ∑ ky : Rest → TorX l, gMode ky y₁ * fHat l (fun z => φ (merge (z, y₁))) a *
        (gMode ky y₂ * fHat l (fun z => φ (merge (z, y₂))) a) =
      (fHat l (fun z => φ (merge (z, y₁))) a * fHat l (fun z => φ (merge (z, y₂))) a) *
        ∑ ky : Rest → TorX l, gMode ky y₁ * gMode ky y₂ := fun y₂ => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ky _ => by ring
  simp_rw [hinner, hg_dual]
  rw [Finset.sum_eq_single y₁]
  · simp
  · intro y₂ _ hy₂; simp [Ne.symm hy₂]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Zero-mode annihilation operator `ann0 l q φ y = ∑ z, φ (Fin.cons z y)`. -/
def ann0 (l q : ℕ) : (Tuple l (q + 1) → ℝ) →ₗ[ℝ] (Tuple l q → ℝ) where
  toFun φ y := ∑ z : TorX l, φ (Fin.cons z y)
  map_add' _ _ := by funext y; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by funext y; simp [Finset.mul_sum]

lemma norm_sq_ann0_le (l q : ℕ) (g : Tuple l (q + 1) → ℝ) :
    dotProduct (ann0 l q g) (ann0 l q g) ≤ (V (torus l) : ℝ) * dotProduct g g := by
  unfold dotProduct ann0
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hcs : ∀ y : Tuple l q,
      (∑ z : TorX l, g (Fin.cons z y)) * (∑ z : TorX l, g (Fin.cons z y)) ≤
        (V (torus l) : ℝ) * ∑ z : TorX l, g (Fin.cons z y) * g (Fin.cons z y) := by
    intro y
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (TorX l)))
      (f := fun z => g (Fin.cons z y))
    have hcard : ((Finset.univ : Finset (TorX l)).card : ℝ) = (V (torus l) : ℝ) := by
      rw [Finset.card_univ]
      change (Fintype.card (X (torus l)) : ℝ) = (V (torus l) : ℝ)
      rw [card_X]
    rw [hcard] at h
    simpa [sq] using h
  calc ∑ y : Tuple l q, (∑ z : TorX l, g (Fin.cons z y)) * (∑ z : TorX l, g (Fin.cons z y))
      ≤ ∑ y : Tuple l q, (V (torus l) : ℝ) * ∑ z : TorX l, g (Fin.cons z y) * g (Fin.cons z y) :=
        Finset.sum_le_sum fun y _ => hcs y
    _ = (V (torus l) : ℝ) * ∑ y : Tuple l q, ∑ z : TorX l, g (Fin.cons z y) * g (Fin.cons z y) := by
        rw [Finset.mul_sum]
    _ = (V (torus l) : ℝ) * ∑ x : Tuple l (q + 1), g x * g x := by
        refine congrArg ((V (torus l) : ℝ) * ·) ?_
        let eCons : TorX l × Tuple l q ≃ Tuple l (q + 1) :=
          { toFun := fun ⟨z, y⟩ => Fin.cons z y
            invFun := fun x => (x 0, fun i => x i.succ)
            left_inv := fun ⟨z, y⟩ => by ext <;> simp
            right_inv := fun x => by
              funext i; refine Fin.cases (by simp) (fun j => by simp) i }
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun q : TorX l × Tuple l q => g (Fin.cons q.1 q.2) * g (Fin.cons q.1 q.2))]
        exact Fintype.sum_equiv eCons _ _ (fun _ => rfl)

/-- Occupation orbit in `Tuple l p` for an occupation vector `n : Occ l p`. -/
def occOrbit (l p : ℕ) (n : Occ l p) : Finset (Tuple l p) :=
  Finset.univ.filter fun k : Tuple l p =>
    (∀ j : Fin p, k j ≠ 0) ∧
    (∀ x : NonzeroX l, (Finset.univ.filter fun j : Fin p => k j = x.1).card = (n.1 x).val)

lemma occOrbit_nonempty (l p : ℕ) (n : Occ l p) : (occOrbit l p n).Nonempty := by
  let S := Σ x : NonzeroX l, Fin (n.1 x).val
  have hcard : Fintype.card S = p := by
    simp only [S, Fintype.card_sigma, Fintype.card_fin]
    exact n.2
  let e : Fin p ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let k₀ : Tuple l p := fun j => (e j).1.1
  refine ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (e j).1.2, fun x => ?_⟩⟩
  have hbij : (Finset.univ.filter fun j : Fin p => k₀ j = x.1).card = (Finset.univ : Finset (Fin (n.1 x).val)).card := by
    refine Finset.card_bij
      (fun (j : Fin p) (hj : j ∈ Finset.univ.filter fun j : Fin p => k₀ j = x.1) =>
        cast (congr_arg (fun y : NonzeroX l => Fin (n.1 y).val) (Subtype.ext (Finset.mem_filter.mp hj).2)) (e j).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 : (e j₁).1 = x := Subtype.ext (Finset.mem_filter.mp hj₁).2
      have h2 : (e j₂).1 = x := Subtype.ext (Finset.mem_filter.mp hj₂).2
      have hsigma : e j₁ = e j₂ := by
        refine Sigma.ext (h1.trans h2.symm) ?_
        have hcast : ∀ (y₁ y₂ : NonzeroX l) (hy₁ : y₁ = x) (hy₂ : y₂ = x)
            (r₁ : Fin (n.1 y₁).val) (r₂ : Fin (n.1 y₂).val),
            cast (congr_arg (fun y : NonzeroX l => Fin (n.1 y).val) hy₁) r₁ =
            cast (congr_arg (fun y : NonzeroX l => Fin (n.1 y).val) hy₂) r₂ → HEq r₁ r₂ := by
          rintro _ _ rfl rfl r₁ r₂ h; simp at h; subst h; rfl
        exact hcast _ _ h1 h2 (e j₁).2 (e j₂).2 hEq
      exact e.injective hsigma
    · intro r _
      refine ⟨e.symm ⟨x, r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [k₀]⟩, ?_⟩
      have heq : e (e.symm ⟨x, r⟩) = ⟨x, r⟩ := e.apply_symm_apply _
      have hcast : ∀ (s : S) (hs : s.1 = x), s = ⟨x, r⟩ →
          cast (congr_arg (fun y : NonzeroX l => Fin (n.1 y).val) hs) s.2 = r := by
        rintro _ _ rfl; rfl
      exact hcast _ (congr_arg Sigma.fst heq) heq
  simpa using hbij

lemma occOrbit_disjoint {l p : ℕ} {n₁ n₂ : Occ l p} (hne : n₁ ≠ n₂) :
    Disjoint (occOrbit l p n₁) (occOrbit l p n₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  apply hne
  apply Subtype.ext; funext x
  apply Fin.ext
  have h1 := (Finset.mem_filter.mp hk₁).2.2 x
  have h2 := (Finset.mem_filter.mp hk₂).2.2 x
  omega

def occEn (l p : ℕ) (n : Occ l p) : ℝ :=
  ∑ x : NonzeroX l, ((n.1 x).val : ℝ) * en l x.1

lemma occEn_nonneg (l p : ℕ) (n : Occ l p) : 0 ≤ occEn l p n :=
  Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (en_nonneg l x.1)

lemma enP_of_mem_occOrbit {l p : ℕ} {n : Occ l p} {k : Tuple l p} (hk : k ∈ occOrbit l p n) :
    enP l p k = occEn l p n := by
  have hk_nz := (Finset.mem_filter.mp hk).2.1
  have hk_cnt := (Finset.mem_filter.mp hk).2.2
  unfold enP occEn
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun j : Fin p => (⟨k j, hk_nz j⟩ : NonzeroX l)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hval : ∀ j ∈ Finset.univ.filter (fun j : Fin p => (⟨k j, hk_nz j⟩ : NonzeroX l) = x),
      en l (k j) = en l x.1 := fun j hj => by
    have hkj : k j = x.1 := congr_arg Subtype.val (Finset.mem_filter.mp hj).2
    rw [hkj]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun j : Fin p => (⟨k j, hk_nz j⟩ : NonzeroX l) = x).card =
      (Finset.univ.filter fun j : Fin p => k j = x.1).card := by
    congr 1; ext j; simp [Subtype.ext_iff]
  rw [hcard, hk_cnt x]

lemma sum_exp_occEn_eq_W0 (l p : ℕ) (t : ℝ) :
    ∑ n : Occ l p, Real.exp (-t * occEn l p n) = W0 l t p := by
  unfold W0 occEn
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [modeQ, ← Real.exp_nat_mul]
  congr 1; ring

lemma mem_occOrbit_perm {l p : ℕ} {n : Occ l p} {k : Tuple l p} (hk : k ∈ occOrbit l p n)
    (σ : Equiv.Perm (Fin p)) : (fun j => k (σ j)) ∈ occOrbit l p n := by
  have hk_nz := (Finset.mem_filter.mp hk).2.1
  have hk_cnt := (Finset.mem_filter.mp hk).2.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hk_nz (σ j), fun x => ?_⟩
  rw [← hk_cnt x]
  refine Finset.card_bij (fun j _ => σ j)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h => σ.injective h)
    (fun j hj => ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)

lemma exists_unique_occ_of_nonzero {l p : ℕ} (k : Tuple l p) (hk : ∀ j : Fin p, k j ≠ 0) :
    ∃ n : Occ l p, k ∈ occOrbit l p n := by
  let cnt : NonzeroX l → ℕ := fun x => (Finset.univ.filter fun j : Fin p => k j = x.1).card
  have hle : ∀ x : NonzeroX l, cnt x < p + 1 := fun x => by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin p)) (fun j => k j = x.1)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    dsimp only [cnt]; omega
  have hsum : ∑ x : NonzeroX l, cnt x = p := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin p => (⟨k j, hk j⟩ : NonzeroX l))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    apply congr_arg Finset.card; ext j; simp [Subtype.ext_iff]
  exact ⟨⟨fun x => ⟨cnt x, hle x⟩, hsum⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, fun _ => rfl⟩⟩

/-- Symmetrized zero-mode-free orthonormal eigenfunction `symMode l p n`. -/
def symMode (l p : ℕ) (n : Occ l p) (x : Tuple l p) : ℝ :=
  (Real.sqrt ((occOrbit l p n).card : ℝ))⁻¹ * ∑ k ∈ occOrbit l p n, fModeP l p k x

lemma fHatP_symMode (l p : ℕ) (n : Occ l p) (k : Tuple l p) :
    fHatP l p (symMode l p n) k =
      if k ∈ occOrbit l p n then (Real.sqrt ((occOrbit l p n).card : ℝ))⁻¹ else 0 := by
  unfold fHatP symMode
  have h1 : ∀ x : Tuple l p,
      fModeP l p k x * ((Real.sqrt ((occOrbit l p n).card : ℝ))⁻¹ * ∑ k' ∈ occOrbit l p n, fModeP l p k' x) =
      (Real.sqrt ((occOrbit l p n).card : ℝ))⁻¹ * ∑ k' ∈ occOrbit l p n, fModeP l p k x * fModeP l p k' x := fun x => by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => by ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [fModeP_orthonormal]
  by_cases hk : k ∈ occOrbit l p n
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Ne.symm hk']
    · intro h; exact (h hk).elim
  · simp only [hk, ↓reduceIte]
    have h0 : ∑ k' ∈ occOrbit l p n, (if k = k' then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k' hk' => by simp [show k ≠ k' from fun h => hk (h ▸ hk')]
    rw [h0, mul_zero]

lemma symMode_orthonormal (l p : ℕ) (n₁ n₂ : Occ l p) :
    dotProduct (symMode l p n₁) (symMode l p n₂) = if n₁ = n₂ then 1 else 0 := by
  unfold dotProduct symMode
  have h1 : ∑ x : Tuple l p,
      ((Real.sqrt ((occOrbit l p n₁).card : ℝ))⁻¹ * ∑ k₁ ∈ occOrbit l p n₁, fModeP l p k₁ x) *
      ((Real.sqrt ((occOrbit l p n₂).card : ℝ))⁻¹ * ∑ k₂ ∈ occOrbit l p n₂, fModeP l p k₂ x) =
      ((Real.sqrt ((occOrbit l p n₁).card : ℝ))⁻¹ * (Real.sqrt ((occOrbit l p n₂).card : ℝ))⁻¹) *
        ∑ k₁ ∈ occOrbit l p n₁, ∑ k₂ ∈ occOrbit l p n₂, ∑ x : Tuple l p, fModeP l p k₁ x * fModeP l p k₂ x := by
    have hpull : ∀ x : Tuple l p,
        ((Real.sqrt ((occOrbit l p n₁).card : ℝ))⁻¹ * ∑ k₁ ∈ occOrbit l p n₁, fModeP l p k₁ x) *
        ((Real.sqrt ((occOrbit l p n₂).card : ℝ))⁻¹ * ∑ k₂ ∈ occOrbit l p n₂, fModeP l p k₂ x) =
        ((Real.sqrt ((occOrbit l p n₁).card : ℝ))⁻¹ * (Real.sqrt ((occOrbit l p n₂).card : ℝ))⁻¹) *
          ∑ k₁ ∈ occOrbit l p n₁, ∑ k₂ ∈ occOrbit l p n₂, fModeP l p k₁ x * fModeP l p k₂ x := by
      intro x
      have hmul : (∑ k₁ ∈ occOrbit l p n₁, fModeP l p k₁ x) * (∑ k₂ ∈ occOrbit l p n₂, fModeP l p k₂ x) =
          ∑ k₁ ∈ occOrbit l p n₁, ∑ k₂ ∈ occOrbit l p n₂, fModeP l p k₁ x * fModeP l p k₂ x := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
      rw [← hmul]; ring
    simp_rw [hpull]
    rw [← Finset.mul_sum]
    refine congrArg (((Real.sqrt ((occOrbit l p n₁).card : ℝ))⁻¹ * (Real.sqrt ((occOrbit l p n₂).card : ℝ))⁻¹) * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
  rw [h1]
  simp_rw [fModeP_orthonormal]
  by_cases hEq : n₁ = n₂
  · subst hEq
    simp only [↓reduceIte]
    have hsum : ∑ k₁ ∈ occOrbit l p n₁, ∑ k₂ ∈ occOrbit l p n₁, (if k₁ = k₂ then (1 : ℝ) else 0) =
        ((occOrbit l p n₁).card : ℝ) := by
      have hi : ∀ k₁ ∈ occOrbit l p n₁, ∑ k₂ ∈ occOrbit l p n₁, (if k₁ = k₂ then (1 : ℝ) else 0) = 1 :=
        fun k₁ hk₁ => by
          rw [Finset.sum_eq_single k₁]
          · simp
          · intro k₂ _ hk₂; simp [Ne.symm hk₂]
          · intro h; exact (h hk₁).elim
      rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hpos : (0 : ℝ) < ((occOrbit l p n₁).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (occOrbit_nonempty l p n₁))
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp only [hEq, ↓reduceIte]
    have hdisj := occOrbit_disjoint hEq
    have h0 : ∑ k₁ ∈ occOrbit l p n₁, ∑ k₂ ∈ occOrbit l p n₂, (if k₁ = k₂ then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k₁ hk₁ => Finset.sum_eq_zero fun k₂ hk₂ => ?_
      have hne : k₁ ≠ k₂ := fun h => Finset.disjoint_left.mp hdisj hk₁ (h ▸ hk₂)
      simp [hne]
    rw [h0, mul_zero]

lemma symMode_perm_invariant (l p : ℕ) (n : Occ l p) (σ : Equiv.Perm (Fin p)) (x : Tuple l p) :
    symMode l p n (fun j => x (σ j)) = symMode l p n x := by
  unfold symMode
  refine congrArg ((Real.sqrt ((occOrbit l p n).card : ℝ))⁻¹ * ·) ?_
  have hf : ∀ k : Tuple l p, fModeP l p k (fun j => x (σ j)) = fModeP l p (fun j => k (σ.symm j)) x := by
    intro k
    unfold fModeP
    exact Fintype.prod_equiv σ (fun j => fMode l (k j) (x (σ j)))
      (fun j => fMode l (k (σ.symm j)) (x j)) (fun j => by simp)
  simp_rw [hf]
  refine Finset.sum_bij (fun k _ => fun j => k (σ.symm j))
    (fun k hk => mem_occOrbit_perm hk σ.symm)
    (fun k₁ _ k₂ _ hEq => funext fun j => by
      have := congr_fun hEq (σ j); simpa using this)
    (fun k hk => ⟨fun j => k (σ j), mem_occOrbit_perm hk σ, funext fun j => by simp⟩)
    (fun _ _ => rfl)

lemma symMode_ann0 (l q : ℕ) (n : Occ l (q + 1)) : ann0 l q (symMode l (q + 1) n) = 0 := by
  funext y
  simp only [ann0, LinearMap.coe_mk, AddHom.coe_mk, symMode, Pi.zero_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h0 : ∑ k ∈ occOrbit l (q + 1) n, ∑ z : TorX l, fModeP l (q + 1) k (Fin.cons z y) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk0 : k 0 ≠ 0 := (Finset.mem_filter.mp hk).2.1 0
    have hfac : ∀ z : TorX l,
        fModeP l (q + 1) k (Fin.cons z y) =
        fMode l (k 0) z * ∏ r : Fin q, fMode l (k r.succ) (y r) := fun z => by
      unfold fModeP; rw [Fin.prod_univ_succ]; simp
    simp_rw [hfac, ← Finset.sum_mul]
    rw [fMode_sum_eq_zero hk0, zero_mul]
  rw [h0, mul_zero]

/-- Symmetrized zero-mode-free Euclidean subspace `F0Euc l p` and its orthonormal basis `symBasis`. -/
def F0Euc (l p : ℕ) : Submodule ℝ (VecP l p) :=
  Submodule.span ℝ (Set.range fun n : Occ l p => toEucP l p (symMode l p n))

def symVec (l p : ℕ) (n : Occ l p) : F0Euc l p :=
  ⟨toEucP l p (symMode l p n), Submodule.subset_span ⟨n, rfl⟩⟩

lemma symVec_orthonormal (l p : ℕ) : Orthonormal ℝ (symVec l p) := by
  rw [orthonormal_iff_ite]
  intro n₁ n₂
  change ⟪toEucP l p (symMode l p n₁), toEucP l p (symMode l p n₂)⟫ = if n₁ = n₂ then 1 else 0
  rw [eucP_inner_eq_dot, toEucP_ofLp, toEucP_ofLp, symMode_orthonormal]

def symBasis (l p : ℕ) : OrthonormalBasis (Occ l p) ℝ (F0Euc l p) :=
  OrthonormalBasis.mk (symVec_orthonormal l p) (by
    rw [top_le_iff, eq_top_iff]
    rintro ⟨v, hv⟩ _
    have hspan : v ∈ Submodule.span ℝ (Set.range fun n : Occ l p => toEucP l p (symMode l p n)) := hv
    have hmap : Submodule.map (F0Euc l p).subtype
        (Submodule.span ℝ (Set.range (symVec l p))) = F0Euc l p := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hmem : (⟨v, hv⟩ : F0Euc l p).1 ∈ Submodule.map (F0Euc l p).subtype
        (Submodule.span ℝ (Set.range (symVec l p))) := by
      rw [hmap]; exact hv
    rcases hmem with ⟨w, hw, hwEq⟩
    have : (⟨v, hv⟩ : F0Euc l p) = w := Subtype.ext hwEq.symm
    rwa [this])

@[simp] lemma symBasis_apply (l p : ℕ) (n : Occ l p) : symBasis l p n = symVec l p n := by
  simp [symBasis]

lemma F0Euc_perm_ann0 (l p : ℕ) (v : F0Euc l p) :
    (∀ (σ : Equiv.Perm (Fin p)) (x : Tuple l p), v.1.ofLp (fun j => x (σ j)) = v.1.ofLp x) ∧
    (∀ (q : ℕ) (hq : p = q + 1), ann0 l q (hq ▸ v.1.ofLp) = 0) := by
  have hv : v.1 ∈ F0Euc l p := v.2
  have h1 : ∀ (σ : Equiv.Perm (Fin p)) (x : Tuple l p),
      v.1.ofLp (fun j => x (σ j)) = v.1.ofLp x := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb σ x => by
        change a.ofLp _ + b.ofLp _ = a.ofLp _ + b.ofLp _; rw [ha, hb])
      (fun c a _ ha σ x => by
        change c * a.ofLp _ = c * a.ofLp _; rw [ha]) hv
    rintro _ ⟨n, rfl⟩ σ x
    exact symMode_perm_invariant l p n σ x
  refine ⟨h1, ?_⟩
  intro q hq; subst hq
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by
      change ann0 l q (a.ofLp + b.ofLp) = 0; rw [map_add, ha, hb, add_zero])
    (fun c a _ ha => by
      change ann0 l q (c • a.ofLp) = 0; rw [map_smul, ha, smul_zero]) hv
  rintro _ ⟨n, rfl⟩
  exact symMode_ann0 l q n

/-- Every permutation-symmetric, zero-mode-free `φ` lies in `F0Euc l p`, and its `H0_quad`
    is exact in `symBasis`. -/
lemma mem_F0Euc_of_sym_ann0 {l p : ℕ} (φ : Tuple l p → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (x : Tuple l p), φ (fun j => x (σ j)) = φ x)
    (hann : ∀ (q : ℕ) (hq : p = q + 1), ann0 l q (hq ▸ φ) = 0) :
    toEucP l p φ ∈ F0Euc l p := by
  -- Step 1: `fHatP l p φ` is permutation-invariant.
  have hHat_perm : ∀ (σ : Equiv.Perm (Fin p)) (k : Tuple l p),
      fHatP l p φ (fun j => k (σ j)) = fHatP l p φ k := by
    intro σ k
    unfold fHatP
    have hf : ∀ x : Tuple l p, fModeP l p (fun j => k (σ j)) x * φ x =
        fModeP l p k (fun j => x (σ.symm j)) * φ (fun j => x (σ.symm j)) := fun x => by
      rw [hsym σ.symm x]
      congr 1
      unfold fModeP
      exact Fintype.prod_equiv σ (fun j => fMode l (k (σ j)) (x j))
        (fun j => fMode l (k j) (x (σ.symm j))) (fun j => by simp)
    simp_rw [hf]
    let eT : Tuple l p ≃ Tuple l p :=
      { toFun := fun x j => x (σ.symm j)
        invFun := fun x j => x (σ j)
        left_inv := fun x => funext fun j => by simp
        right_inv := fun x => funext fun j => by simp }
    exact Fintype.sum_equiv eT _ _ (fun _ => rfl)
  -- Step 2: `fHatP l p φ k = 0` whenever some `k j₀ = 0`.
  have hHat_zero : ∀ (k : Tuple l p), (∃ j₀ : Fin p, k j₀ = 0) → fHatP l p φ k = 0 := by
    intro k ⟨j₀, hj₀⟩
    cases p with
    | zero => exact Fin.elim0 j₀
    | succ q =>
      have hann_q := hann q rfl
      let σ : Equiv.Perm (Fin (q + 1)) := Equiv.swap 0 j₀
      rw [← hHat_perm σ k]
      set k' : Tuple l (q + 1) := fun j => k (σ j)
      have hk'0 : k' 0 = 0 := by simp [k', σ, hj₀]
      unfold fHatP
      let eCons : TorX l × Tuple l q ≃ Tuple l (q + 1) :=
        { toFun := fun ⟨z, y⟩ => Fin.cons z y
          invFun := fun x => (x 0, fun i => x i.succ)
          left_inv := fun ⟨z, y⟩ => by ext <;> simp
          right_inv := fun x => by funext i; refine Fin.cases (by simp) (fun j => by simp) i }
      rw [← Fintype.sum_equiv eCons _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      have heCons : ∀ (z : TorX l) (y' : Tuple l q), eCons (z, y') = Fin.cons z y' := fun _ _ => rfl
      have hfac : ∀ z : TorX l,
          fModeP l (q + 1) k' (Fin.cons z y) * φ (Fin.cons z y) =
          ((Real.sqrt (V (torus l) : ℝ))⁻¹ * ∏ r : Fin q, fMode l (k' r.succ) (y r)) *
            φ (Fin.cons z y) := fun z => by
        unfold fModeP; rw [Fin.prod_univ_succ]; simp [hk'0, fMode_zero]
      simp_rw [heCons, hfac]
      rw [← Finset.mul_sum]
      have h0 : ∑ z : TorX l, φ (Fin.cons z y) = 0 := congr_fun hann_q y
      rw [h0, mul_zero]
  -- Step 3: `fHatP l p φ` is constant on each `occOrbit l p n`.
  have hHat_const : ∀ (n : Occ l p) (k₁ k₂ : Tuple l p),
      k₁ ∈ occOrbit l p n → k₂ ∈ occOrbit l p n → fHatP l p φ k₁ = fHatP l p φ k₂ := by
    intro n k₁ k₂ hk₁ hk₂
    -- Build `σ : Equiv.Perm (Fin p)` with `k₁ ∘ σ = k₂` fiberwise over `NonzeroX l`.
    have hcnt₁ := (Finset.mem_filter.mp hk₁).2.2
    have hcnt₂ := (Finset.mem_filter.mp hk₂).2.2
    have hnz₁ := (Finset.mem_filter.mp hk₁).2.1
    have hnz₂ := (Finset.mem_filter.mp hk₂).2.1
    have hfib : ∀ x : NonzeroX l,
        {j : Fin p // k₁ j = x.1} ≃ {j : Fin p // k₂ j = x.1} := fun x =>
      Fintype.equivOfCardEq (by
        have hc : ∀ (k : Tuple l p),
            Fintype.card {j : Fin p // k j = x.1} = (Finset.univ.filter fun j : Fin p => k j = x.1).card := fun k => by
          rw [← Finset.card_univ]
          exact Finset.card_bij (fun a _ => a.1)
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        rw [hc k₁, hc k₂, hcnt₁ x, hcnt₂ x])
    let σ : Equiv.Perm (Fin p) :=
      { toFun := fun j => ((hfib ⟨k₂ j, hnz₂ j⟩).symm ⟨j, rfl⟩).1
        invFun := fun j => (hfib ⟨k₁ j, hnz₁ j⟩ ⟨j, rfl⟩).1
        left_inv := fun j => by
          dsimp only
          set x : NonzeroX l := ⟨k₂ j, hnz₂ j⟩
          have hk1 : k₁ ((hfib x).symm ⟨j, rfl⟩).1 = x.1 := ((hfib x).symm ⟨j, rfl⟩).2
          have hsub : (⟨k₁ ((hfib x).symm ⟨j, rfl⟩).1, hnz₁ _⟩ : NonzeroX l) = x := Subtype.ext hk1
          have hcast : ∀ (y : NonzeroX l) (hy : y = x) (a : {i : Fin p // k₁ i = y.1}),
              (hfib y a).1 = (hfib x ⟨a.1, hy ▸ a.2⟩).1 := by rintro _ rfl _; rfl
          rw [hcast _ hsub]
          have : (⟨((hfib x).symm ⟨j, rfl⟩).1, _⟩ : {i : Fin p // k₁ i = x.1}) = (hfib x).symm ⟨j, rfl⟩ := rfl
          rw [this, Equiv.apply_symm_apply]
        right_inv := fun j => by
          dsimp only
          set x : NonzeroX l := ⟨k₁ j, hnz₁ j⟩
          have hk2 : k₂ (hfib x ⟨j, rfl⟩).1 = x.1 := (hfib x ⟨j, rfl⟩).2
          have hsub : (⟨k₂ (hfib x ⟨j, rfl⟩).1, hnz₂ _⟩ : NonzeroX l) = x := Subtype.ext hk2
          have hcast : ∀ (y : NonzeroX l) (hy : y = x) (a : {i : Fin p // k₂ i = y.1}),
              ((hfib y).symm a).1 = ((hfib x).symm ⟨a.1, hy ▸ a.2⟩).1 := by rintro _ rfl _; rfl
          rw [hcast _ hsub]
          have : (⟨(hfib x ⟨j, rfl⟩).1, _⟩ : {i : Fin p // k₂ i = x.1}) = hfib x ⟨j, rfl⟩ := rfl
          rw [this, Equiv.symm_apply_apply] }
    have hcomp : (fun j => k₁ (σ j)) = k₂ := funext fun j => ((hfib ⟨k₂ j, hnz₂ j⟩).symm ⟨j, rfl⟩).2
    rw [← hHat_perm σ k₁, hcomp]
  -- Step 4: Expand `φ = ∑ n, c n • symMode l p n ∈ F0Euc l p`!
  have hexp : toEucP l p φ = ∑ n : Occ l p,
      ((Real.sqrt ((occOrbit l p n).card : ℝ)) * fHatP l p φ (occOrbit_nonempty l p n).choose) •
        toEucP l p (symMode l p n) := by
    apply (toEucP l p).symm.injective
    rw [map_sum]
    ext x
    simp only [toEucP_symm_apply, toEucP_ofLp, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← fModeP_expand l p φ x]
    have hpart : (∑ k : Tuple l p, fHatP l p φ k * fModeP l p k x) =
        ∑ n : Occ l p, ∑ k ∈ occOrbit l p n, fHatP l p φ k * fModeP l p k x := by
      rw [← Finset.sum_biUnion (fun n₁ _ n₂ _ hne => occOrbit_disjoint hne)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
      have hzero : ∃ j₀ : Fin p, k j₀ = 0 := by
        by_contra hall; push Not at hall
        obtain ⟨n, hn⟩ := exists_unique_occ_of_nonzero k hall
        exact hnot (Finset.mem_biUnion.mpr ⟨n, Finset.mem_univ _, hn⟩)
      rw [hHat_zero k hzero, zero_mul]
    rw [hpart]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold symMode
    have hpos : Real.sqrt ((occOrbit l p n).card : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos (occOrbit_nonempty l p n)))).ne'
    have hconst : ∑ k ∈ occOrbit l p n, fHatP l p φ k * fModeP l p k x =
        fHatP l p φ (occOrbit_nonempty l p n).choose * ∑ k ∈ occOrbit l p n, fModeP l p k x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hHat_const n k _ hk (occOrbit_nonempty l p n).choose_spec]
    rw [hconst]
    field_simp [hpos]
  rw [hexp]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

lemma H0_quad_F0Euc (l p : ℕ) (v : F0Euc l p) :
    H0_quad l p v.1.ofLp = ∑ n : Occ l p, occEn l p n * ⟪symBasis l p n, v⟫ ^ 2 := by
  have hv_exp : v.1.ofLp = ∑ n : Occ l p, ⟪symBasis l p n, v⟫ • symMode l p n := by
    have h := (symBasis l p).sum_repr' v
    have h1 := congr_arg (fun w : F0Euc l p => w.1.ofLp) h
    have h2 : (∑ n : Occ l p, ⟪symBasis l p n, v⟫ • symBasis l p n).1 =
        ∑ n : Occ l p, ⟪symBasis l p n, v⟫ • (symBasis l p n).1 := by
      change (F0Euc l p).subtype (∑ n : Occ l p, ⟪symBasis l p n, v⟫ • symBasis l p n) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => map_smul (F0Euc l p).subtype _ _
    rw [← h1, h2, WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [WithLp.ofLp_smul, symBasis_apply]; rfl
  have hHat : ∀ k : Tuple l p, fHatP l p v.1.ofLp k =
      ∑ n : Occ l p, ⟪symBasis l p n, v⟫ * fHatP l p (symMode l p n) k := by
    intro k
    rw [hv_exp]
    unfold fHatP
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [H0_quad_eq_spectral]
  have hpart : (∑ k : Tuple l p, enP l p k * (fHatP l p v.1.ofLp k) ^ 2) =
      ∑ n : Occ l p, ∑ k ∈ occOrbit l p n, enP l p k * (fHatP l p v.1.ofLp k) ^ 2 := by
    rw [← Finset.sum_biUnion (fun n₁ _ n₂ _ hne => occOrbit_disjoint hne)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
    rw [Finset.mem_biUnion] at hnot
    push Not at hnot
    have h0 : fHatP l p v.1.ofLp k = 0 := by
      rw [hHat]
      refine Finset.sum_eq_zero fun n _ => ?_
      have hnm : k ∉ occOrbit l p n := hnot n (Finset.mem_univ n)
      rw [fHatP_symMode]
      simp only [hnm, ↓reduceIte, mul_zero]
    rw [h0]; simp
  rw [hpart]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hterm : ∀ k ∈ occOrbit l p n,
      enP l p k * (fHatP l p v.1.ofLp k) ^ 2 =
      occEn l p n * (((occOrbit l p n).card : ℝ)⁻¹ * ⟪symBasis l p n, v⟫ ^ 2) := by
    intro k hk
    rw [enP_of_mem_occOrbit hk, hHat k]
    rw [Finset.sum_eq_single n]
    · rw [fHatP_symMode]; simp only [hk, ↓reduceIte, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    · intro n' _ hn'
      have hnm : k ∉ occOrbit l p n' := fun hk' => Finset.disjoint_left.mp (occOrbit_disjoint hn') hk' hk
      rw [fHatP_symMode]; simp only [hnm, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hpos : ((occOrbit l p n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos (occOrbit_nonempty l p n)).ne'
  field_simp [hpos]

/-- Compatibility between real `fModeP` and complex `cModeP`: `cHatP (fModeP k) k' = 0` unless
    `enP k' = enP k`. Hence `span {symMode n : R² occEn n ≤ L}` satisfies the spectral
    hypothesis of `TorFourier.free_collision_bound`! -/
lemma rMode_cChar1_orth (l : ℕ) (k k' : ZMod (l + 3)) (h1 : k' ≠ k) (h2 : k' ≠ -k) :
    ∑ x : ZMod (l + 3), star (cChar1 l k' x) * (rMode l k x : ℂ) = 0 := by
  have hsum_c : ∀ a : ZMod (l + 3), a ≠ k' →
      ∑ x : ZMod (l + 3), star (cChar1 l k' x) * cChar1 l a x = 0 := by
    intro a ha
    have hst : ∀ x, star (cChar1 l k' x) * cChar1 l a x = cChar1 l (a - k') x := fun x => by
      rw [← cChar1_neg_left, ← cChar1_add_left]; congr 1; ring
    simp_rw [hst, cChar1_sum]
    simp [sub_ne_zero.mpr ha]
  simp_rw [rMode_ofReal]
  split_ifs with h0 h2k hlt
  · have hk0 : k = 0 := (ZMod.val_eq_zero k).mp h0
    subst hk0
    have : ∑ x : ZMod (l + 3), star (cChar1 l k' x) * ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l 0 x) =
        (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * ∑ x : ZMod (l + 3), star (cChar1 l k' x) * cChar1 l 0 x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, hsum_c 0 h1.symm, mul_zero]
  · have : ∑ x : ZMod (l + 3), star (cChar1 l k' x) * ((((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * cChar1 l k x) =
        (((Real.sqrt (R l))⁻¹ : ℝ) : ℂ) * ∑ x : ZMod (l + 3), star (cChar1 l k' x) * cChar1 l k x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, hsum_c k h1.symm, mul_zero]
  · have : ∑ x : ZMod (l + 3), star (cChar1 l k' x) *
        (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * (cChar1 l k x + cChar1 l (-k) x)) =
        (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ)) *
          ((∑ x : ZMod (l + 3), star (cChar1 l k' x) * cChar1 l k x) +
           (∑ x : ZMod (l + 3), star (cChar1 l k' x) * cChar1 l (-k) x)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, hsum_c k h1.symm, hsum_c (-k) h2.symm, add_zero, mul_zero]
  · have : ∑ x : ZMod (l + 3), star (cChar1 l k' x) *
        (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) * ((cChar1 l (-k) x - cChar1 l k x) / Complex.I)) =
        (((Real.sqrt (2 / R l) / 2 : ℝ) : ℂ) / Complex.I) *
          ((∑ x : ZMod (l + 3), star (cChar1 l k' x) * cChar1 l (-k) x) -
           (∑ x : ZMod (l + 3), star (cChar1 l k' x) * cChar1 l k x)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, hsum_c (-k) h2.symm, hsum_c k h1.symm, sub_self, mul_zero]

lemma cHatP_fModeP_eq_zero_of_enP_ne (l p : ℕ) (k k' : Tuple l p) (hne : enP l p k' ≠ enP l p k) :
    cHatP l p (fun x => (fModeP l p k x : ℂ)) k' = 0 := by
  have hex : ∃ (j : Fin p) (i : Fin 3), k' j i ≠ k j i ∧ k' j i ≠ -(k j i) := by
    by_contra hall
    push Not at hall
    apply hne
    unfold enP en
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : k' j i = k j i
    · rw [h]
    · rw [hall j i h, cos_neg_zmod]
  rcases hex with ⟨j₀, i₀, h1, h2⟩
  unfold cHatP
  have hprod : ∑ x : Tuple l p, star (cModeP l p k' x) * (fModeP l p k x : ℂ) =
      ∏ j : Fin p, ∑ a : TorX l, star (cMode l (k' j) a) * (fMode l (k j) a : ℂ) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold cModeP fModeP
    rw [Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
  rw [hprod]
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  have h3d : ∑ a : TorX l, star (cMode l (k' j₀) a) * (fMode l (k j₀) a : ℂ) =
      (((Real.sqrt (V (torus l) : ℝ))⁻¹ : ℝ) : ℂ) *
        ∏ i : Fin 3, ∑ b : ZMod (l + 3), star (cChar1 l (k' j₀ i) b) * (rMode l (k j₀ i) b : ℂ) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold cMode fMode
    rw [Complex.ofReal_prod, star_mul', star_prod, Complex.star_def, Complex.conj_ofReal,
      mul_assoc, ← Finset.prod_mul_distrib]
  rw [h3d, Finset.prod_eq_zero (Finset.mem_univ i₀) (rMode_cChar1_orth l _ _ h1 h2), mul_zero]

lemma cHatP_eq_zero_of_mem_low_span (l p : ℕ) (L : ℝ) (v : F0Euc l p)
    (hv : v ∈ Submodule.span ℝ ((fun n => symBasis l p n) ''
      ((Finset.univ.filter fun n : Occ l p => R l ^ 2 * occEn l p n ≤ L) : Set (Occ l p))))
    (k' : Tuple l p) (hk' : L < R l ^ 2 * enP l p k') :
    cHatP l p (fun x => (v.1.ofLp x : ℂ)) k' = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨n, hn, rfl⟩
    have hnle : R l ^ 2 * occEn l p n ≤ L := (Finset.mem_filter.mp hn).2
    simp only [symBasis_apply, symVec, toEucP_ofLp]
    unfold cHatP symMode
    have h1 : ∀ x : Tuple l p,
        star (cModeP l p k' x) *
          ((((Real.sqrt ((occOrbit l p n).card : ℝ))⁻¹ : ℝ) : ℂ) * ∑ k ∈ occOrbit l p n, (fModeP l p k x : ℂ)) =
        (((Real.sqrt ((occOrbit l p n).card : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ k ∈ occOrbit l p n, star (cModeP l p k' x) * (fModeP l p k x : ℂ) := fun x => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h0 : ∑ k ∈ occOrbit l p n, ∑ x : Tuple l p, star (cModeP l p k' x) * (fModeP l p k x : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : enP l p k' ≠ enP l p k := by
        rw [enP_of_mem_occOrbit hk]
        intro hEq; rw [hEq] at hk'; linarith
      exact cHatP_fModeP_eq_zero_of_enP_ne l p k k' hne
    rw [h0, mul_zero]
  · simp [cHatP]
  · intro x y _ _ hx hy
    change cHatP l p (fun a => ((x.1.ofLp a + y.1.ofLp a : ℝ) : ℂ)) k' = 0
    unfold cHatP at hx hy ⊢
    simp_rw [Complex.ofReal_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  · intro c x _ hx
    change cHatP l p (fun a => ((c * x.1.ofLp a : ℝ) : ℂ)) k' = 0
    unfold cHatP at hx ⊢
    simp_rw [Complex.ofReal_mul, mul_left_comm (star (cModeP l p k' _)) (c : ℂ), ← Finset.mul_sum, hx, mul_zero]

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
