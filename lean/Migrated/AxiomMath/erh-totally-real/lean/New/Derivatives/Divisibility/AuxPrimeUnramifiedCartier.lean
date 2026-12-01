import New.Derivatives.Divisibility.AuxPrimeObjects
import New.Derivatives.Divisibility.PatternCount

/-!
# Unramified-Block Cartier Normal Form at `P.d = Norm(P.δ)`

Eliminates the exponential normal form `(W_unram, Ξ_unram)` and the modulo-`P.d` Cartier recurrence
and model on the unramified block of `ERH.AuxPrimeMarked.BlockFactors` /
`ERH.VacuumDescent.CubicalFibreModel.SignedCharts.HasCanonicalAuxBasis` for every totally real
number field `k` and every stage `s : ℕ`:

1. `ERH.AuxPrimeUnramified.unramExpScale`: canonical element of `valRingCp p` with
   `-(unramExpScale p : ℂ_[p]) / p = (auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p`
   and exact norm `p ^ (-(1 / (p - 1)))`.
2. `ERH.AuxPrimeUnramified.exists_unramified_block_of_chartInputs`: for ANY `W : NativeCMWord Emb`,
   ANY equivalence `e : W.Mark ≃ Row`, and ANY `N : NativeChartInputs p W u` (where
   `u = rename (Equiv.prodPUnit _).symm (rename e.symm θ)` and `‖(N.s : ℂ_[p])‖ = p ^ (-1 / (p - 1))`),
   constructs `(W_unram, Ξ_unram)` and `(Y, terms, src, exp, ca, ca')` satisfying BOTH:
   - `θ.rescale (fun r ↦ (N.t (e.symm r) : ℂ_[p])) = seriesToCp W_unram * expSubst (((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) • seriesToCp Ξ_unram)`,
   - the modulo-`p` Cartier recurrence and finite model congruence required by
     `UnramifiedRowChart.ofCanonicalWord` / `SignedCharts.HasCanonicalAuxBasis`.
3. `ERH.AuxPrimeUnramified.exists_unramified_block_of_formalParamInputs`: formal-parameter wrapper
   eliminating the chart `Y` and its Frobenius congruence completely via `New.Raynaud.exists_chart`,
   `norm_coeff_le_one_of_functionalEquation`, `rescale_eq_smul_of_functionalEquation`, and
   `dvd_sub_of_functionalEquation` (preserving `F.t` definitionally!).

## Next consumer
* `ERH.VacuumDescent.CubicalFibreModel.SignedCharts.hasCanonicalAuxBasis_of_formalGroup_and_cube`
  (`New/Derivatives/Divisibility/AuxPrimeCanonicalBlocks.lean` → `EndpointInputs.lean`
  `rankOneForm_at_d`).
-/

noncomputable section

open Finset MvPowerSeries New New.Raynaud NumberField WithPiTopology
open scoped Classical

namespace ERH.AuxPrimeUnramified

section UnramifiedNormalForm

variable {p : ℕ} [hp : Fact p.Prime]

/-- Canonical element `s_u ∈ valRingCp p` realizing the unramified auxiliary-prime exponential
constant `-(s_u : ℂ_[p]) / p = (auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p`. -/
def unramExpScale (p : ℕ) [hp : Fact p.Prime] : valRingCp p :=
  ⟨-((p : ℂ_[p]) * ((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p)), by
    change ‖-((p : ℂ_[p]) * ((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p))‖ ≤ 1
    rw [norm_neg, mul_comm (p : ℂ_[p])]
    have hmul : ‖((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) * (p : ℂ_[p])‖ =
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
      simpa [auxPrimeLocalMod] using norm_auxPrimeClassScale_mul_kappa_mul_localMod p false
    rw [hmul]
    exact Real.rpow_le_one_of_one_le_of_nonpos (mod_cast hp.out.one_le)
      (neg_nonpos.2 (div_nonneg zero_le_one (sub_nonneg.2 (mod_cast hp.out.one_le))))⟩

theorem norm_unramExpScale (p : ℕ) [hp : Fact p.Prime] :
    ‖(unramExpScale p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  change ‖-((p : ℂ_[p]) * ((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p))‖ = _
  rw [norm_neg, mul_comm (p : ℂ_[p])]
  simpa [auxPrimeLocalMod] using norm_auxPrimeClassScale_mul_kappa_mul_localMod p false

theorem neg_unramExpScale_div_p (p : ℕ) [hp : Fact p.Prime] :
    -((unramExpScale p : ℂ_[p]) / (p : ℂ_[p])) =
      (auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p := by
  have hpC : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  change -(-((p : ℂ_[p]) * ((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p)) / (p : ℂ_[p])) = _
  field_simp [hpC]

/-- **General unramified-block normal form from `NativeChartInputs`:**
discharges `(W_unram, Ξ_unram)` and the modulo-`p` Cartier recurrence/model directly at the exact
unramified auxiliary-prime exponential scale `(auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p`,
for ANY `N : NativeChartInputs p W u` with `‖(N.s : ℂ_[p])‖ ≤ p ^ (-(1 / (p - 1)))` (automatically
implied by `N.hs : (p : valRingCp p) ∣ N.s ^ (p - 1)`!). -/
theorem exists_unramified_block_of_chartInputs
    {Emb Row : Type} [Fintype Emb] [Fintype Row]
    (W : NativeCMWord Emb) (e : W.Mark ≃ Row)
    {θ : MvPowerSeries Row ℂ_[p]}
    (N : NativeChartInputs p W (rename (Equiv.prodPUnit W.Mark).symm (rename e.symm θ))) :
    ∃ (W_unram Ξ_unram : MvPowerSeries Row (valRingCp p)),
      constantCoeff Ξ_unram = 0 ∧
      θ.rescale (fun r ↦ (N.t (e.symm r) : ℂ_[p])) =
        seriesToCp W_unram *
          expSubst (((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) •
            seriesToCp Ξ_unram) ∧
      (∃ (Y : Emb → MvPowerSeries W.Mark (valRingCp p)),
        (∀ y, (p : valRingCp p) ∣ constantCoeff (Y y)) ∧
        (∀ y, C (p : valRingCp p) ∣ Y (W.g y) -
          ((if h : W.mark (W.g y) then X (⟨W.g y, h⟩ : W.Mark) else 0) + (Y y) ^ p)) ∧
        ∃ (terms : ℕ) (src : Fin terms → Emb) (exp : Fin terms → ℕ)
          (ca ca' : Fin terms → valRingCp p),
          C (p : valRingCp p) ∣ rename e.symm Ξ_unram - ∑ j,
            let A := Y (src j) ^ p ^ exp j * Y (W.c (W.g^[exp j] (src j)))
            C (ca j) * A + C (ca' j) * A ^ p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hpC : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set mon : N.I → (W.Mark →₀ ℕ) :=
    fun i ↦ Finsupp.single (N.src i) (p ^ N.exp i) + Finsupp.single (N.dst i) 1 with hmon
  obtain ⟨Wf, Ξ, a, -, hΞ0, hΘfac, hlow, hhigh⟩ :=
    exists_eq_mul_expSubst_of_chart N.hΘ1 (fun i : W.Mark ↦ N.Y i) (fun i ↦ N.hY0 i)
      N.w N.ν N.hcard N.hν N.hYeq N.U N.D N.H N.hu N.hpow N.s N.hs₀ N.hs N.t
      N.hmul N.hsim N.hquad (N.T.image mon) N.hradius
  -- Step 1: Extract the integral ratio `c_sc = N.s / unramExpScale p ∈ valRingCp p`.
  have hsu_ne : (unramExpScale p : ℂ_[p]) ≠ 0 :=
    norm_pos_iff.1 ((norm_unramExpScale p).symm ▸ Real.rpow_pos_of_pos hp_pos _)
  have hs_le : ‖(N.s : ℂ_[p])‖ ≤ ‖(unramExpScale p : ℂ_[p])‖ := by
    rw [norm_unramExpScale p]
    exact norm_le_of_dvd_pow N.hs
  let c_sc : valRingCp p := ⟨(N.s : ℂ_[p]) / (unramExpScale p : ℂ_[p]), by
    change ‖(N.s : ℂ_[p]) / (unramExpScale p : ℂ_[p])‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 hsu_ne)]
    exact hs_le⟩
  have hscale_eq :
      (-(N.s : ℂ_[p]) / (p : ℂ_[p])) • seriesToCp Ξ =
        ((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) •
          seriesToCp (c_sc • Ξ) := by
    ext d
    rw [coeff_smul, coeff_smul, show coeff d (seriesToCp (c_sc • Ξ)) =
      (c_sc : ℂ_[p]) * coeff d (seriesToCp Ξ) by
        change ((coeff d (c_sc • Ξ) : valRingCp p) : ℂ_[p]) = _
        rw [coeff_smul, Subring.coe_mul]; rfl,
      ← mul_assoc]
    congr 1
    rw [← neg_unramExpScale_div_p p]
    change -(N.s : ℂ_[p]) / (p : ℂ_[p]) =
      -((unramExpScale p : ℂ_[p]) / (p : ℂ_[p])) * ((N.s : ℂ_[p]) / (unramExpScale p : ℂ_[p]))
    field_simp [hpC, hsu_ne]
  -- Step 2: Build the modulo-`p` model congruence for `Ξ` (identical to `NativeChartInputs.hasPatternForm`).
  have hYs : HasSubst (fun i : W.Mark ↦ N.Y i) := hasSubst_of_constantCoeff_zero fun i ↦ N.hY0 i
  let A : N.I → MvPowerSeries W.Mark (valRingCp p) :=
    fun i ↦ N.Y (N.src i) ^ p ^ N.exp i * N.Y (N.dst i)
  have hsingle (r : W.Mark) (n : ℕ) :
      (Finsupp.single r n).prod (fun x k ↦ N.Y (x : Emb) ^ k) = N.Y r ^ n :=
    Finsupp.prod_single_index (pow_zero _)
  have hprod (i : N.I) : (mon i).prod (fun r n ↦ N.Y r ^ n) = A i := by
    have h := Finsupp.prod_add_index' (f := Finsupp.single (N.src i) (p ^ N.exp i))
      (g := Finsupp.single (N.dst i) 1) (h := fun (r : W.Mark) n ↦ N.Y (r : Emb) ^ n)
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    rw [hsingle, hsingle, pow_one] at h
    exact h
  have hprod_p (i : N.I) : (p • mon i).prod (fun r n ↦ N.Y r ^ n) = A i ^ p := by
    have h := Finsupp.prod_add_index' (f := Finsupp.single (N.src i) (p * p ^ N.exp i))
      (g := Finsupp.single (N.dst i) p) (h := fun (r : W.Mark) n ↦ N.Y (r : Emb) ^ n)
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    rw [hsingle, hsingle] at h
    have h_smul : p • mon i =
        Finsupp.single (N.src i) (p * p ^ N.exp i) + Finsupp.single (N.dst i) p := by
      simp only [hmon, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h_smul, h, mul_pow, ← pow_mul, mul_comm p]
  have hprim (i : N.I) (hi : i ∈ N.T) : ¬ p ∣ mon i (N.dst i) := by
    have h1 : mon i (N.dst i) = (if N.src i = N.dst i then p ^ N.exp i else 0) + 1 := by
      simp [hmon, Finsupp.single_apply]
    rw [h1]
    split_ifs
    · exact fun h ↦ hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right
        (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 (N.hexp i hi)))).1 h))
    · simpa using hp.out.one_lt.ne'
  have hdisj : Disjoint (N.T.image mon) ((N.T.image mon).image fun m ↦ p • m) := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨m', -, h_eq⟩ := Finset.mem_image.1 hm'
    exact hprim i hi (by rw [← h_eq]; exact ⟨m' (N.dst i), by simp⟩)
  have hsmul_inj : Function.Injective fun m : W.Mark →₀ ℕ ↦ p • m := fun m m' h ↦ by
    ext r
    have := DFunLike.congr_fun h r
    simpa [hp.out.ne_zero] using this
  have hS : (∑ m ∈ N.T.image mon ∪ (N.T.image mon).image (fun m ↦ p • m), monomial m (a m)).subst
      (fun i : W.Mark ↦ N.Y i) =
        ∑ i ∈ N.T, (C (a (mon i)) * A i + C (a (p • mon i)) * A i ^ p) := by
    rw [sum_union hdisj, sum_image fun _ _ _ _ h ↦ hsmul_inj h, sum_image N.hinj, sum_image N.hinj,
      ← sum_add_distrib, ← coe_substAlgHom hYs, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_add, coe_substAlgHom hYs, subst_monomial hYs, subst_monomial hYs, hprod, hprod_p]
    rfl
  have hord (i : N.I) (hi : i ∈ N.T) : (3 : ℕ∞) ≤ (A i).order := by
    have h2 : 2 ≤ p ^ N.exp i :=
      hp.out.two_le.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 (N.hexp i hi)) p)
    calc (3 : ℕ∞) ≤ ((p ^ N.exp i : ℕ) : ℕ∞) + 1 := by exact_mod_cast Nat.succ_le_succ h2
      _ ≤ (N.Y (N.src i) ^ p ^ N.exp i).order + (N.Y (N.dst i)).order :=
        add_le_add (le_order_pow_of_constantCoeff_eq_zero _ (N.hY0 _))
          (one_le_order_iff_constCoeff_eq_zero.2 (N.hY0 _))
      _ ≤ (A i).order := le_order_mul
  have hmodel_Ξ : C (p : valRingCp p) ∣ Ξ - ∑ i ∈ N.T,
      (let B := N.Y (N.src i : Emb) ^ p ^ N.exp i * N.Y (W.c (W.g^[N.exp i] (N.src i : Emb)))
      C (a (mon i)) * B + C (a (p • mon i)) * B ^ p) := by
    have h_eq : ∑ i ∈ N.T,
        (let B := N.Y (N.src i : Emb) ^ p ^ N.exp i * N.Y (W.c (W.g^[N.exp i] (N.src i : Emb)))
        C (a (mon i)) * B + C (a (p • mon i)) * B ^ p) =
        ∑ i ∈ N.T, (C (a (mon i)) * A i + C (a (p • mon i)) * A i ^ p) :=
      sum_congr rfl fun i hi ↦ by simp only [A, N.hdst i hi]
    rw [h_eq, ← hS, C_dvd_iff_forall_dvd_coeff]
    intro d
    by_cases hd : 3 ≤ d.degree
    · exact hhigh d hd
    · rw [hS, map_sub, map_sum]
      have h_zero : ∑ i ∈ N.T, coeff d (C (a (mon i)) * A i + C (a (p • mon i)) * A i ^ p) = 0 := by
        refine sum_eq_zero fun i hi ↦ ?_
        have hlt : ((d.degree : ℕ) : ℕ∞) < (A i).order :=
          lt_of_lt_of_le (by exact_mod_cast not_le.1 hd) (hord i hi)
        have hlt' : ((d.degree : ℕ) : ℕ∞) < (A i ^ p).order :=
          lt_of_lt_of_le hlt ((le_self_nsmul zero_le hp.out.ne_zero).trans (le_order_pow p))
        rw [map_add, coeff_C_mul, coeff_C_mul, coeff_of_lt_order hlt, coeff_of_lt_order hlt',
          mul_zero, mul_zero, add_zero]
      rw [h_zero, sub_zero]
      exact hlow d (not_le.1 hd)
  -- Step 3: Transport `(Wf, c_sc • Ξ)` along `e : W.Mark ≃ Row` and reindex `N.T` by `Fin N.T.card`.
  let W_unram : MvPowerSeries Row (valRingCp p) := rename e Wf
  let Ξ_unram : MvPowerSeries Row (valRingCp p) := rename e (c_sc • Ξ)
  have hΞ_unram0 : constantCoeff Ξ_unram = 0 := by
    simp [Ξ_unram, constantCoeff_rename, hΞ0]
  have hren_ser (G : MvPowerSeries W.Mark (valRingCp p)) :
      rename e (seriesToCp G) = seriesToCp (rename e G) :=
    MvPowerSeries.rename_map e (valRingCp p).subtype G
  have hθ_eq_mark : (rename e.symm θ).rescale (fun y : W.Mark ↦ (N.t y : ℂ_[p])) = N.Θ := by
    have h1 := congrArg (rename (Equiv.prodPUnit W.Mark)) N.hΘ_eq
    have hren_res : ∀ (G : MvPowerSeries W.Mark ℂ_[p]) (a : W.Mark → ℂ_[p]),
        rename (Equiv.prodPUnit W.Mark)
          ((rename (Equiv.prodPUnit W.Mark).symm G).rescale (fun x : W.Mark × Unit ↦ a x.1)) =
          G.rescale a := fun G a ↦ by
      rw [rename_eq_subst, rescale_eq_subst, rename_eq_subst, rescale_eq_subst,
        subst_comp_subst_apply (.X_comp _) (.smul_X _)]
      have hhs : HasSubst (fun s : W.Mark ↦
          subst ((fun x : W.Mark × Unit ↦ a x.1) • (MvPowerSeries.X (R := ℂ_[p])))
            ((MvPowerSeries.X (R := ℂ_[p]) ∘ (Equiv.prodPUnit W.Mark).symm) s)) :=
        hasSubst_of_constantCoeff_zero fun y ↦ by simp [subst_X (.smul_X _)]
      rw [subst_comp_subst_apply hhs (.X_comp _)]
      congr 1; funext y
      simp [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _),
        MvPowerSeries.subst_X (.X_comp _)]
    have hrhs : rename (Equiv.prodPUnit W.Mark) (rename (Equiv.prodPUnit W.Mark).symm N.Θ) = N.Θ := by
      rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply (.X_comp _) (.X_comp _)]
      have hcomp : (fun s : W.Mark ↦
          subst (MvPowerSeries.X (R := ℂ_[p]) ∘ (Equiv.prodPUnit W.Mark))
            ((MvPowerSeries.X (R := ℂ_[p]) ∘ (Equiv.prodPUnit W.Mark).symm) s)) =
          MvPowerSeries.X (R := ℂ_[p]) := by
        funext y; simp [subst_X (.X_comp _)]
      rw [hcomp, subst_self]; rfl
    change rename (Equiv.prodPUnit W.Mark)
      ((rename (Equiv.prodPUnit W.Mark).symm (rename e.symm θ)).rescale (fun x : W.Mark × Unit ↦ (N.t x.1 : ℂ_[p]))) =
      rename (Equiv.prodPUnit W.Mark) (rename (Equiv.prodPUnit W.Mark).symm N.Θ) at h1
    rw [hren_res (rename e.symm θ) (fun y ↦ (N.t y : ℂ_[p])), hrhs] at h1
    exact h1
  have hθ_fac :
      θ.rescale (fun r ↦ (N.t (e.symm r) : ℂ_[p])) =
        seriesToCp W_unram *
          expSubst (((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) •
            seriesToCp Ξ_unram) := by
    have h1 := congrArg (rename e) (hθ_eq_mark.trans hΘfac)
    have hlhs : ∀ (G : MvPowerSeries Row ℂ_[p]) (a : W.Mark → ℂ_[p]),
        rename e ((rename e.symm G).rescale a) = G.rescale (fun r ↦ a (e.symm r)) := fun G a ↦ by
      rw [rename_eq_subst, rescale_eq_subst, rename_eq_subst, rescale_eq_subst,
        subst_comp_subst_apply (.X_comp _) (.smul_X _)]
      have hhs : HasSubst (fun s : Row ↦
          subst (a • (MvPowerSeries.X (R := ℂ_[p])))
            ((MvPowerSeries.X (R := ℂ_[p]) ∘ e.symm) s)) :=
        hasSubst_of_constantCoeff_zero fun r ↦ by simp [subst_X (.smul_X _)]
      rw [subst_comp_subst_apply hhs (.X_comp _)]
      congr 1; funext r
      simp [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _),
        MvPowerSeries.subst_X (.X_comp _)]
    rw [hlhs, hscale_eq, map_mul, hren_ser] at h1
    have h0' : constantCoeff (((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) •
        seriesToCp (c_sc • Ξ)) = 0 := by
      rw [constantCoeff_smul, show constantCoeff (seriesToCp (c_sc • Ξ)) = 0 from by
        change ((constantCoeff (c_sc • Ξ) : valRingCp p) : ℂ_[p]) = 0; simp [hΞ0], smul_zero]
    have hren_exp :
        rename e (expSubst (((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) •
          seriesToCp (c_sc • Ξ))) =
          expSubst (((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) •
            seriesToCp Ξ_unram) := by
      rw [expSubst, expSubst, PowerSeries.subst_def, PowerSeries.subst_def,
        rename_eq_subst, subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero h0').const (.X_comp _)]
      congr 1; funext _
      rw [← rename_eq_subst, map_smul, hren_ser]
    rwa [hren_exp] at h1
  -- Step 4: Multiply `hmodel_Ξ` by `c_sc` and reindex `N.T` via `Fin N.T.card ≃ N.T`.
  let eT : Fin N.T.card ≃ ↥N.T := (Fintype.equivFinOfCardEq (Fintype.card_coe N.T)).symm
  refine ⟨W_unram, Ξ_unram, hΞ_unram0, hθ_fac, N.Y,
    fun y ↦ by rw [N.hY0 y]; exact dvd_zero _, N.recY,
    N.T.card, fun j ↦ (N.src (eT j).1 : Emb), fun j ↦ N.exp (eT j).1,
    fun j ↦ c_sc * a (mon (eT j).1), fun j ↦ c_sc * a (p • mon (eT j).1), ?_⟩
  have hren_back : rename e.symm Ξ_unram = c_sc • Ξ := by
    dsimp only [Ξ_unram]
    rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply (.X_comp _) (.X_comp _)]
    have hcomp : (fun s : W.Mark ↦
        subst (MvPowerSeries.X (R := valRingCp p) ∘ e.symm)
          ((MvPowerSeries.X (R := valRingCp p) ∘ e) s)) =
        MvPowerSeries.X (R := valRingCp p) := by
      funext y; simp [subst_X (.X_comp _)]
    rw [hcomp, subst_self]; rfl
  rw [hren_back]
  have hsum_eq :
      ∑ j : Fin N.T.card,
        (let A_j := N.Y (N.src (eT j).1 : Emb) ^ p ^ N.exp (eT j).1 *
            N.Y (W.c (W.g^[N.exp (eT j).1] (N.src (eT j).1 : Emb)))
         C (c_sc * a (mon (eT j).1)) * A_j + C (c_sc * a (p • mon (eT j).1)) * A_j ^ p) =
      c_sc • ∑ i ∈ N.T,
        (let B := N.Y (N.src i : Emb) ^ p ^ N.exp i * N.Y (W.c (W.g^[N.exp i] (N.src i : Emb)))
         C (a (mon i)) * B + C (a (p • mon i)) * B ^ p) := by
    rw [Finset.smul_sum, ← Finset.sum_coe_sort N.T]
    refine Fintype.sum_equiv eT _ _ fun j ↦ ?_
    simp only [map_mul, smul_add, MvPowerSeries.smul_eq_C_mul]
    ring
  rw [hsum_eq, ← smul_sub, MvPowerSeries.smul_eq_C_mul]
  exact dvd_mul_of_dvd_right hmodel_Ξ _

private noncomputable def unramExtChart {Emb : Type} {A : Type*} [CommRing A] (W : NativeCMWord Emb) (p : ℕ)
    (Ym : W.Mark → MvPowerSeries W.Mark A) (r : Emb) : MvPowerSeries W.Mark A :=
  if h : ∃ k, W.mark (W.g.symm^[k] r) then Ym ⟨W.g.symm^[Nat.find h] r, Nat.find_spec h⟩ ^ p ^ Nat.find h
  else 0

private theorem unramExtChart_eq {Emb : Type} {A : Type*} [CommRing A] (W : NativeCMWord Emb) {p : ℕ}
    (Ym : W.Mark → MvPowerSeries W.Mark A) {r : Emb} {k : ℕ}
    (hk : W.mark (W.g.symm^[k] r)) (hmin : ∀ k' < k, ¬ W.mark (W.g.symm^[k'] r)) :
    unramExtChart W p Ym r = Ym ⟨W.g.symm^[k] r, hk⟩ ^ p ^ k := by
  have h : ∃ k, W.mark (W.g.symm^[k] r) := ⟨k, hk⟩
  have hf : Nat.find h = k := (Nat.find_eq_iff h).2 ⟨hk, hmin⟩
  have key : ∀ (n : ℕ) (hn : W.mark (W.g.symm^[n] r)), n = k →
      Ym ⟨W.g.symm^[n] r, hn⟩ ^ p ^ n = Ym ⟨W.g.symm^[k] r, hk⟩ ^ p ^ k := by
    rintro n hn rfl; rfl
  rw [unramExtChart, dite_eq_left_of_eq_true (eq_true h)]
  exact key _ _ hf

private theorem unramExtChart_of_mark {Emb : Type} {A : Type*} [CommRing A] (W : NativeCMWord Emb) {p : ℕ}
    (Ym : W.Mark → MvPowerSeries W.Mark A) (i : W.Mark) :
    unramExtChart W p Ym i.1 = Ym i := by
  have h := unramExtChart_eq W (p := p) Ym (r := i.1) (k := 0) i.2 (fun _ hk' ↦ absurd hk' (by omega))
  rw [h, pow_zero, pow_one]; rfl

private theorem unramExtChart_of_not_mark {Emb : Type} {A : Type*} [CommRing A] (W : NativeCMWord Emb)
    {p : ℕ} (hp : p ≠ 0) (Ym : W.Mark → MvPowerSeries W.Mark A) {r : Emb} (hr : ¬ W.mark (W.g r)) :
    unramExtChart W p Ym (W.g r) = unramExtChart W p Ym r ^ p := by
  have hstep : ∀ k, W.g.symm^[k + 1] (W.g r) = W.g.symm^[k] r := fun k ↦ by
    rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
  by_cases h : ∃ k, W.mark (W.g.symm^[k] r)
  · have hk := Nat.find_spec h
    have hmin : ∀ k' < Nat.find h, ¬ W.mark (W.g.symm^[k'] r) := fun k' hk' ↦ Nat.find_min h hk'
    have hk1 : W.mark (W.g.symm^[Nat.find h + 1] (W.g r)) := by rw [hstep]; exact hk
    have hmin1 : ∀ k' < Nat.find h + 1, ¬ W.mark (W.g.symm^[k'] (W.g r)) := by
      intro k' hk'
      rcases Nat.eq_zero_or_pos k' with h0 | h0
      · rw [h0]; exact hr
      · obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
        rw [hstep]; exact hmin k'' (by omega)
    have key : ∀ (x y : Emb) (hx : W.mark x) (hy : W.mark y), x = y → Ym ⟨x, hx⟩ = Ym ⟨y, hy⟩ := by
      rintro x y hx hy rfl; rfl
    rw [unramExtChart_eq W Ym hk1 hmin1, unramExtChart_eq W Ym hk hmin, key _ _ hk1 hk (hstep _),
      ← pow_mul, pow_succ]
  · have h' : ¬ ∃ k, W.mark (W.g.symm^[k] (W.g r)) := by
      rintro ⟨k, hk⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hk; exact hr hk
      · obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 1 := ⟨k - 1, by omega⟩
        rw [hstep] at hk; exact h ⟨k'', hk⟩
    rw [unramExtChart, unramExtChart, dite_eq_right_of_eq_false (eq_false h'),
      dite_eq_right_of_eq_false (eq_false h), zero_pow hp]

private theorem constantCoeff_unramExtChart {Emb : Type} {A : Type*} [CommRing A] (W : NativeCMWord Emb)
    {p : ℕ} (hp : p ≠ 0) (Ym : W.Mark → MvPowerSeries W.Mark A)
    (hY0 : ∀ i, constantCoeff (Ym i) = 0) (r : Emb) :
    constantCoeff (unramExtChart W p Ym r) = 0 := by
  rw [unramExtChart]
  split_ifs with h
  · rw [map_pow, hY0, zero_pow (pow_ne_zero _ hp)]
  · exact map_zero _

private theorem unramExtChart_recurrence {Emb : Type} {A : Type*} [Fintype Emb] [CommRing A]
    (W : NativeCMWord Emb) {p : ℕ} (hp : p ≠ 0) (c : A)
    (Ym : W.Mark → MvPowerSeries W.Mark A)
    (hmarked : ∀ j : W.Mark, C c ∣ Ym j - (X j + Ym (W.predMark j) ^ p ^ W.predExp j)) (r : Emb) :
    C c ∣ unramExtChart W p Ym (W.g r) -
      ((if h : W.mark (W.g r) then X (⟨W.g r, h⟩ : W.Mark) else 0) +
        unramExtChart W p Ym r ^ p) := by
  by_cases h : W.mark (W.g r)
  · rw [dite_eq_left_of_eq_true (eq_true h), unramExtChart_of_mark W Ym ⟨W.g r, h⟩]
    have hback : ∃ k, W.mark (W.g.symm^[k] r) := by
      have hpos : 0 < orderOf W.g.symm := orderOf_pos W.g.symm
      refine ⟨orderOf W.g.symm - 1, ?_⟩
      have hiter : W.g.symm^[orderOf W.g.symm - 1] r = W.g r := by
        have h1 : W.g.symm (W.g.symm^[orderOf W.g.symm - 1] r) = r := by
          have hpow : W.g.symm (W.g.symm^[orderOf W.g.symm - 1] r) =
              W.g.symm^[orderOf W.g.symm] r := by
            conv_rhs => rw [show orderOf W.g.symm = (orderOf W.g.symm - 1) + 1 by omega]
            exact (Function.iterate_succ_apply' W.g.symm _ r).symm
          rw [hpow]
          change (W.g.symm ^ orderOf W.g.symm) r = r
          rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
        exact (Equiv.symm_apply_eq W.g).1 h1
      rwa [hiter]
    have hsymm : unramExtChart W p Ym r ^ p =
        Ym (W.predMark ⟨W.g r, h⟩) ^ p ^ W.predExp ⟨W.g r, h⟩ := by
      have h1 := unramExtChart_eq W (p := p) Ym (Nat.find_spec hback) (fun k' hk' ↦ Nat.find_min hback hk')
      have heq_r : W.g.symm (W.g r) = r := Equiv.symm_apply_apply W.g r
      rw [h1, ← pow_mul]
      have hpe : W.predExp ⟨W.g r, h⟩ = Nat.find hback + 1 := by
        rw [NativeCMWord.predExp_eq_iff]
        refine ⟨?_, ?_⟩
        · change W.mark (W.g.symm^[Nat.find hback] (W.g.symm (W.g r)))
          rw [heq_r]; exact Nat.find_spec hback
        · intro m hm
          change ¬W.mark (W.g.symm^[m] (W.g.symm (W.g r)))
          rw [heq_r]; exact Nat.find_min hback hm
      have hpm : (W.predMark ⟨W.g r, h⟩).1 = W.g.symm^[Nat.find hback] r := by
        change W.g.symm^[W.predExp ⟨W.g r, h⟩ - 1] (W.g.symm (W.g r)) = _
        rw [hpe, Nat.add_sub_cancel, heq_r]
      have hkey : ∀ (n m : ℕ) (x y : Emb) (hx : W.mark x) (hy : W.mark y),
          m = n + 1 → y = x → Ym ⟨x, hx⟩ ^ (p ^ n * p) = Ym ⟨y, hy⟩ ^ p ^ m := by
        rintro n _ x _ hx hy rfl rfl; rw [pow_succ]
      exact hkey _ _ _ _ _ _ hpe hpm
    rw [hsymm]
    exact hmarked ⟨W.g r, h⟩
  · rw [dite_eq_right_of_eq_false (eq_false h), zero_add, unramExtChart_of_not_mark W hp Ym h, sub_self]
    exact dvd_zero _

/-- **Formal-parameter wrapper for the unramified block:**
eliminates the chart `Y` and its modulo-`p` Frobenius recurrence completely via
`New.Raynaud.exists_chart`, `norm_coeff_le_one_of_functionalEquation`,
`rescale_eq_smul_of_functionalEquation`, and `dvd_sub_of_functionalEquation` (preserving `F.t`!). -/
theorem exists_unramified_block_of_formalParamInputs
    {Emb Row : Type} [Fintype Emb] [Fintype Row]
    (W : NativeCMWord Emb) (e : W.Mark ≃ Row)
    {θ : MvPowerSeries Row ℂ_[p]}
    (F : NativeFormalParamInputs p W (rename (Equiv.prodPUnit W.Mark).symm (rename e.symm θ))) :
    ∃ (W_unram Ξ_unram : MvPowerSeries Row (valRingCp p)),
      constantCoeff Ξ_unram = 0 ∧
      θ.rescale (fun r ↦ (F.t (e.symm r) : ℂ_[p])) =
        seriesToCp W_unram *
          expSubst (((auxPrimeClassScale p false : ℂ_[p]) * auxPrimeCommonKappa p) •
            seriesToCp Ξ_unram) ∧
      (∃ (Y : Emb → MvPowerSeries W.Mark (valRingCp p)),
        (∀ y, (p : valRingCp p) ∣ constantCoeff (Y y)) ∧
        (∀ y, C (p : valRingCp p) ∣ Y (W.g y) -
          ((if h : W.mark (W.g y) then X (⟨W.g y, h⟩ : W.Mark) else 0) + (Y y) ^ p)) ∧
        ∃ (terms : ℕ) (src : Fin terms → Emb) (exp : Fin terms → ℕ)
          (ca ca' : Fin terms → valRingCp p),
          C (p : valRingCp p) ∣ rename e.symm Ξ_unram - ∑ j,
            let A := Y (src j) ^ p ^ exp j * Y (W.c (W.g^[exp j] (src j)))
            C (ca j) * A + C (ca' j) * A ^ p) := by
  have hNl : ∀ j (d : W.Mark →₀ ℕ), d.degree < 2 → coeff d (F.Nl j) = 0 := by
    intro j d hd
    have hq : 2 ≤ p ^ W.predExp j :=
      hp.out.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) p)
    rw [F.hNN', map_add, map_neg, coeff_X_pow, coeff_smul, F.hN' j d hd, ite_eq_right, neg_zero,
      mul_zero, add_zero]
    rintro rfl
    rw [Finsupp.degree_single] at hd
    omega
  have hNlc : ∀ j (d : W.Mark →₀ ℕ), d.degree < 2 → coeff d (seriesToCp (F.Nl j)) = 0 :=
    fun j d hd ↦ by
      change ((coeff d (F.Nl j) : valRingCp p) : ℂ_[p]) = 0
      rw [hNl j d hd]; rfl
  let hch := exists_chart (fun j ↦ seriesToCp (F.Nl j)) hNlc
  let Yc := Classical.choose hch
  have hYc_spec := Classical.choose_spec hch
  have hYc0 : ∀ j, constantCoeff (Yc j) = 0 := hYc_spec.1
  have hlin : ∀ j (d : W.Mark →₀ ℕ), d.degree ≤ 1 →
      coeff d (Yc j) = coeff d (X j : MvPowerSeries W.Mark ℂ_[p]) := hYc_spec.2.1
  have hfe : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Yc j) =
      (p : ℂ_[p]) • (Yc j + (seriesToCp (F.Nl j)).subst Yc) := hYc_spec.2.2
  have hYs : HasSubst Yc := hasSubst_of_constantCoeff_zero hYc0
  have hY1 : ∀ j (d : W.Mark →₀ ℕ), d.degree ≤ 1 → ‖coeff d (Yc j)‖ ≤ 1 := fun j d hd ↦ by
    rw [hlin j d hd, coeff_X]
    split_ifs
    · exact norm_one.le
    · rw [norm_zero]; exact zero_le_one
  have hYint := norm_coeff_le_one_of_functionalEquation F.Nl hNl Yc hYc0 hY1 hfe
  let Ym : W.Mark → MvPowerSeries W.Mark (valRingCp p) := fun j d ↦ ⟨Yc j d, hYint j d⟩
  have hYm : ∀ j, seriesToCp (Ym j) = Yc j := fun j ↦ by ext d; rfl
  have hYm_fun : (fun i ↦ seriesToCp (Ym i)) = Yc := funext hYm
  have hYm0 : ∀ j, constantCoeff (Ym j) = 0 := fun j ↦ Subtype.ext (hYc0 j)
  have hYm_lin : ∀ j (d : W.Mark →₀ ℕ), d.degree ≤ 1 →
      coeff d (Ym j) = coeff d (X j : MvPowerSeries W.Mark (valRingCp p)) := fun j d hd ↦ by
    apply Subtype.ext
    change coeff d (Yc j) = ((coeff d (X j : MvPowerSeries W.Mark (valRingCp p)) : valRingCp p) : ℂ_[p])
    rw [hlin j d hd, coeff_X, coeff_X]
    split_ifs <;> rfl
  have hYeqc : ∀ γ i, rescale (fun j : W.Mark ↦ (F.w j γ : ℂ_[p])) (Yc i) =
      (F.w i γ : ℂ_[p]) • Yc i := fun γ i ↦
    rescale_eq_smul_of_functionalEquation (fun j ↦ seriesToCp (F.Nl j)) hNlc Yc hYc0 hlin hfe
      (fun j ↦ (F.w j γ : ℂ_[p])) (fun j ↦ Units.ne_zero _) (F.hNeq γ) i
  have hYeq : ∀ γ (i : W.Mark),
      rescale (fun j : W.Mark ↦ (F.w j γ : ℂ_[p])) (seriesToCp (unramExtChart W p Ym i)) =
        (F.w i γ : ℂ_[p]) • seriesToCp (unramExtChart W p Ym i) := fun γ i ↦ by
    rw [unramExtChart_of_mark W Ym i, hYm i]
    exact hYeqc γ i
  have hmarked : ∀ j : W.Mark,
      C (p : valRingCp p) ∣ Ym j - (X j + Ym (W.predMark j) ^ p ^ W.predExp j) := fun j ↦
    dvd_sub_of_functionalEquation F.Nl F.N' W.predMark (fun i ↦ p ^ W.predExp i)
      (fun i ↦ hp.out.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) p))
      F.hNN' Ym hYm0 hYm_lin (fun i ↦ by rw [hYm_fun, hYm i]; exact hfe i) j
  let N : NativeChartInputs p W (rename (Equiv.prodPUnit W.Mark).symm (rename e.symm θ)) :=
    { Γ := F.Γ
      instGroupΓ := F.instGroupΓ
      instFintypeΓ := F.instFintypeΓ
      hcard := F.hcard
      w := F.w
      ν := F.ν
      hν := F.hν
      s := F.s
      hs₀ := F.hs₀
      hs := F.hs
      t := F.t
      ht_norm := F.ht_norm
      Θ := F.Fc.subst Yc
      hΘ_eq := F.hu_eq Yc hYc0 hlin hfe
      hΘ1 := constantCoeff_subst_of_one F.hFc1 hYc0
      Y := unramExtChart W p Ym
      hY0 := constantCoeff_unramExtChart W hp.out.ne_zero Ym hYm0
      recY := unramExtChart_recurrence W hp.out.ne_zero (p : valRingCp p) Ym hmarked
      hYeq := hYeq
      U := F.U
      D := F.D
      H := F.H₀
      hu := F.hu
      hpow := F.hpow
      hmul := by
        have hYext_fun : (fun i : W.Mark ↦ seriesToCp (unramExtChart W p Ym i)) = Yc := by
          funext i; rw [unramExtChart_of_mark W Ym i, hYm i]
        rw [hYext_fun, rescale_subst_chart F.Fc F.Nl
          (fun j ↦ by rw [← coeff_zero_eq_constantCoeff_apply]; exact hNl j 0 (by simp))
          _ F.hFmul Yc hYc0 hfe, ← coe_substAlgHom hYs, map_mul, map_pow]
      hsim := fun γ ↦ by
        obtain ⟨V, hV1, hV⟩ := F.hFsim γ
        have h1 := exists_mvLogOf_subst_chart F.Fc F.hFc1 Ym hYm0 _
          (fun i ↦ by rw [hYm i]; exact hYeqc γ i) _ V hV1 hV
        rwa [hYm_fun] at h1
      hquad := F.hquad Yc hYc0
      I := F.I
      T := F.T
      src := F.src
      dst := F.dst
      exp := F.exp
      hexp := F.hexp
      hdst := F.hdst
      hinj := F.hinj
      hradius := F.hradius }
  exact exists_unramified_block_of_chartInputs W e N

end UnramifiedNormalForm

section NativeEquivTransport

private lemma rename_symm_rename {σ τ A : Type*} [CommRing A]
    (e : σ ≃ τ) (f : MvPowerSeries σ A) :
    rename e.symm (rename e f) = f := by
  rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply (.X_comp _) (.X_comp _)]
  have hcomp : (fun s : σ ↦
      subst (MvPowerSeries.X (R := A) ∘ e.symm) ((MvPowerSeries.X (R := A) ∘ e) s)) =
      MvPowerSeries.X (R := A) := by
    funext x; simp [subst_X (.X_comp _)]
  rw [hcomp, subst_self]; rfl

private lemma coeff_rename_equiv {σ τ : Type} {A : Type*} [CommRing A]
    (e : σ ≃ τ) (f : MvPowerSeries σ A) (d : τ →₀ ℕ) :
    coeff d (rename e f) = coeff (d.equivMapDomain e.symm) f := by
  have h : (d.equivMapDomain e.symm).embDomain e.toEmbedding = d := by
    ext y
    rw [← e.apply_symm_apply y]
    change (d.equivMapDomain e.symm).embDomain e.toEmbedding (e.toEmbedding (e.symm y)) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.equivMapDomain_apply]
    simp
  conv_lhs => rw [← h]
  exact coeff_embDomain_rename e.toEmbedding f (d.equivMapDomain e.symm)

private lemma degree_equivMapDomain {σ τ : Type} (e : σ ≃ τ) (d : σ →₀ ℕ) :
    (d.equivMapDomain e).degree = d.degree := by
  change (d.equivMapDomain e).sum (fun _ n ↦ n) = d.sum (fun _ n ↦ n)
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma equivMapDomain_add {σ τ : Type} (e : σ ≃ τ) (d₁ d₂ : σ →₀ ℕ) :
    (d₁ + d₂).equivMapDomain e = d₁.equivMapDomain e + d₂.equivMapDomain e := by
  simp only [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_add]

private lemma equivMapDomain_symm_apply {σ τ : Type} (e : σ ≃ τ) (d : σ →₀ ℕ) :
    (d.equivMapDomain e).equivMapDomain e.symm = d := by
  ext x; simp [Finsupp.equivMapDomain_apply]

private lemma rescale_rename_equiv {σ τ : Type} {A : Type*} [CommRing A]
    (e : σ ≃ τ) (a : σ → A) (f : MvPowerSeries σ A) :
    (rename e f).rescale (fun y ↦ a (e.symm y)) = rename e (f.rescale a) := by
  ext d
  rw [coeff_rescale, coeff_rename_equiv, coeff_rename_equiv, coeff_rescale]
  congr 1
  exact (Finsupp.prod_equivMapDomain e.symm d (fun x k ↦ a x ^ k)).symm

private lemma subst_rename_equiv {σ τ : Type} [Finite σ] [Finite τ] {A : Type*} [CommRing A]
    (e : σ ≃ τ) (f : MvPowerSeries σ A) (Y : τ → MvPowerSeries τ A)
    (hY : ∀ y, constantCoeff (Y y) = 0) :
    (rename e f).subst Y = rename e (f.subst (fun x ↦ rename e.symm (Y (e x)))) := by
  have hY' : HasSubst (fun x ↦ rename e.symm (Y (e x))) :=
    hasSubst_of_constantCoeff_zero fun x ↦ by rw [constantCoeff_rename, hY]
  have hY_hs : HasSubst Y := hasSubst_of_constantCoeff_zero hY
  rw [rename_eq_subst, subst_comp_subst_apply (.X_comp e) hY_hs,
    rename_eq_subst, subst_comp_subst_apply hY' (.X_comp e)]
  congr 1; funext x
  change MvPowerSeries.subst Y (MvPowerSeries.X (e x)) = MvPowerSeries.subst (MvPowerSeries.X ∘ e) (rename e.symm (Y (e x)))
  rw [subst_X hY_hs, ← rename_eq_subst]
  exact (rename_symm_rename e.symm (Y (e x))).symm

private lemma mvLogOf_rename_equiv {p : ℕ} [Fact p.Prime] {σ τ : Type}
    (e : σ ≃ τ) (f : MvPowerSeries σ ℂ_[p]) (hf1 : constantCoeff f = 1) :
    mvLogOf (rename e f) = rename e (mvLogOf f) := by
  have hsub0 : constantCoeff (f - 1) = 0 := by simp [hf1]
  unfold mvLogOf
  rw [PowerSeries.subst_def, PowerSeries.subst_def]
  conv_rhs => rw [rename_eq_subst]
  rw [subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hsub0).const (.X_comp e)]
  congr 1; funext _
  rw [← rename_eq_subst, map_sub, map_one]

private lemma monomialCharacter_equivMapDomain {σ τ Γ L : Type*} [Group Γ] [Field L]
    (e : σ ≃ τ) (w : σ → Γ →* Lˣ) (d : τ →₀ ℕ) :
    monomialCharacter (fun y ↦ w (e.symm y)) d = monomialCharacter w (d.equivMapDomain e.symm) := by
  unfold monomialCharacter
  exact (Finsupp.prod_equivMapDomain e.symm d (fun x k ↦ w x ^ k)).symm

/-- **Equivariant transport of `ERH.NativeFormalParamInputs` across isomorphic `NativeCMWord`s:**
given any equivariant bijection `e : R₁ ≃ R₂` between `W₁ : NativeCMWord R₁` and `W₂ : NativeCMWord R₂`
intertwining `g`, `c`, and `mark`, transports any `F : NativeFormalParamInputs p W₁ u₁` to
`NativeFormalParamInputs p W₂ (rename (Equiv.prodCongr eM (Equiv.refl Unit)) u₁)` with
`t y = F.t (eM.symm y)` definitionally (where `eM = W₁.markEquivOfEquiv W₂ e hmark`). -/
def NativeFormalParamInputs.transportEquiv {p : ℕ} [hp : Fact p.Prime]
    {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂]
    {W₁ : NativeCMWord R₁} {W₂ : NativeCMWord R₂}
    (e : R₁ ≃ R₂)
    (hg : ∀ r, e (W₁.g r) = W₂.g (e r))
    (hc : ∀ r, e (W₁.c r) = W₂.c (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r)
    {u₁ : MvPowerSeries (W₁.Mark × Unit) ℂ_[p]}
    (F : NativeFormalParamInputs p W₁ u₁) :
    NativeFormalParamInputs p W₂
      (rename (Equiv.prodCongr (W₁.markEquivOfEquiv W₂ e hmark) (Equiv.refl Unit)) u₁) := by
  let eM : W₁.Mark ≃ W₂.Mark := W₁.markEquivOfEquiv W₂ e hmark
  let eU : W₁.Mark × Unit ≃ W₂.Mark × Unit := Equiv.prodCongr eM (Equiv.refl Unit)
  have hpredM (y : W₂.Mark) : eM (W₁.predMark (eM.symm y)) = W₂.predMark y := by
    have h := W₁.predMark_of_equiv W₂ e hg hmark (eM.symm y)
    simpa only [eM, Equiv.apply_symm_apply] using h.symm
  have hpredE (y : W₂.Mark) : W₁.predExp (eM.symm y) = W₂.predExp y := by
    have h := W₁.predExp_of_equiv W₂ e hg hmark (eM.symm y)
    simpa only [eM, Equiv.apply_symm_apply] using h.symm
  have hrad (y : W₂.Mark) : W₁.radius p (eM.symm y) = W₂.radius p y := by
    have h := W₁.radius_of_equiv (p := p) W₂ e hg hmark (eM.symm y)
    simpa only [eM, Equiv.apply_symm_apply] using h.symm
  let renCp : MvPowerSeries W₁.Mark (valRingCp p) →+* MvPowerSeries W₂.Mark (valRingCp p) := (rename eM).toRingHom
  have hser_ren (G : MvPowerSeries W₁.Mark (valRingCp p)) :
      seriesToCp (rename eM G) = rename eM (seriesToCp G) :=
    (MvPowerSeries.rename_map eM (valRingCp p).subtype G).symm
  refine
    { Γ := F.Γ
      instGroupΓ := F.instGroupΓ
      instFintypeΓ := F.instFintypeΓ
      hcard := F.hcard
      w := fun y ↦ F.w (eM.symm y)
      ν := F.ν
      hν := F.hν
      s := F.s
      hs₀ := F.hs₀
      hs := F.hs
      t := fun y ↦ F.t (eM.symm y)
      ht_norm := fun y ↦ by rw [F.ht_norm (eM.symm y), hrad y]
      Fc := rename eM F.Fc
      hFc1 := by rw [constantCoeff_rename, F.hFc1]
      Nl := fun y ↦ rename eM (F.Nl (eM.symm y))
      N' := fun y ↦ rename eM (F.N' (eM.symm y))
      hN' := fun y d hd ↦ by
        rw [coeff_rename_equiv]
        exact F.hN' (eM.symm y) (d.equivMapDomain eM.symm) (by simpa [degree_equivMapDomain] using hd)
      hNN' := fun y ↦ by
        rw [F.hNN' (eM.symm y), map_add, map_neg, map_pow, rename_X, hpredM y, hpredE y,
          MvPowerSeries.smul_eq_C_mul, map_mul, rename_C, MvPowerSeries.smul_eq_C_mul]
      hNeq := fun γ y ↦ by
        rw [hser_ren, rescale_rename_equiv eM (fun i ↦ (F.w i γ : ℂ_[p])), F.hNeq γ (eM.symm y), map_smul]
      hu_eq := fun Yc hYc0 hYc_lin hYc_fe ↦ ?_
      U := Units.map renCp.toMonoidHom F.U
      D := rename eM F.D
      H₀ := rename eM F.H₀
      hu := by change constantCoeff (rename eM (F.U : MvPowerSeries W₁.Mark (valRingCp p))) = 1
               rw [constantCoeff_rename, F.hu]
      hpow := by
        change rename eM (F.U : MvPowerSeries W₁.Mark (valRingCp p)) = _
        rw [F.hpow, map_add, map_pow, MvPowerSeries.smul_eq_C_mul, map_mul, rename_C,
          MvPowerSeries.smul_eq_C_mul]
      hFmul := ?_
      hFsim := fun γ ↦ ?_
      hquad := fun Yc hYc0 d hd hmon ↦ ?_
      I := F.I
      T := F.T
      src := fun i ↦ eM (F.src i)
      dst := fun i ↦ eM (F.dst i)
      exp := F.exp
      hexp := F.hexp
      hdst := fun i hi ↦ ?_
      hinj := ?_
      hradius := fun m hmon hex ↦ ?_ }
  · -- `hu_eq`
    let Yc₁ : W₁.Mark → MvPowerSeries W₁.Mark ℂ_[p] := fun x ↦ rename eM.symm (Yc (eM x))
    have hYc₁0 : ∀ x, constantCoeff (Yc₁ x) = 0 := fun x ↦ by
      dsimp only [Yc₁]; rw [constantCoeff_rename, hYc0]
    have hYc₁_lin : ∀ x (d : W₁.Mark →₀ ℕ), d.degree ≤ 1 →
        coeff d (Yc₁ x) = coeff d (X x : MvPowerSeries W₁.Mark ℂ_[p]) := fun x d hd ↦ by
      dsimp only [Yc₁]
      rw [coeff_rename_equiv]
      have hd' : (d.equivMapDomain eM).degree ≤ 1 := by simpa [degree_equivMapDomain] using hd
      have h1 := hYc_lin (eM x) (d.equivMapDomain eM) hd'
      change coeff (d.equivMapDomain eM) (Yc (eM x)) = _
      rw [h1, coeff_X, coeff_X]
      have hiff : d.equivMapDomain eM = Finsupp.single (eM x) 1 ↔ d = Finsupp.single x 1 := by
        constructor
        · intro h
          have h' := congrArg (Finsupp.equivMapDomain eM.symm) h
          simpa [equivMapDomain_symm_apply, Finsupp.equivMapDomain_single] using h'
        · rintro rfl; simp [Finsupp.equivMapDomain_single]
      simp only [hiff]
    have hYc₁_fe : ∀ x, rescale (fun _ ↦ (p : ℂ_[p])) (Yc₁ x) =
        (p : ℂ_[p]) • (Yc₁ x + (seriesToCp (F.Nl x)).subst Yc₁) := fun x ↦ by
      have h1 := congrArg (rename eM.symm) (hYc_fe (eM x))
      rw [← rescale_rename_equiv eM.symm (fun _ ↦ (p : ℂ_[p])), map_smul, map_add] at h1
      have hsub : rename eM.symm ((seriesToCp (rename eM (F.Nl (eM.symm (eM x))))).subst Yc) =
          (seriesToCp (F.Nl x)).subst Yc₁ := by
        rw [Equiv.symm_apply_apply, hser_ren, subst_rename_equiv eM _ Yc hYc0, rename_symm_rename]
      rw [hsub] at h1
      exact h1
    have hbase := congrArg (rename eU) (F.hu_eq Yc₁ hYc₁0 hYc₁_lin hYc₁_fe)
    have hlhs : rename eU (u₁.rescale (fun x : W₁.Mark × Unit ↦ (F.t x.1 : ℂ_[p]))) =
        (rename eU u₁).rescale (fun x : W₂.Mark × Unit ↦ (F.t (eM.symm x.1) : ℂ_[p])) :=
      (rescale_rename_equiv eU (fun x : W₁.Mark × Unit ↦ (F.t x.1 : ℂ_[p])) u₁).symm
    have hrhs : rename eU (rename (Equiv.prodPUnit W₁.Mark).symm (F.Fc.subst Yc₁)) =
        rename (Equiv.prodPUnit W₂.Mark).symm ((rename eM F.Fc).subst Yc) := by
      rw [subst_rename_equiv eM F.Fc Yc hYc0, rename_rename, rename_rename]
      rfl
    rw [hlhs] at hbase
    exact hbase.trans hrhs
  · -- `hFmul`
    have h1 := congrArg (rename eM) F.hFmul
    have hlhs : rename eM ((rescale (fun _ ↦ (p : ℂ_[p])) F.Fc).subst
        (fun j ↦ seriesToCp (X j + F.Nl j))) =
        (rescale (fun _ ↦ (p : ℂ_[p])) (rename eM F.Fc)).subst
          (fun y ↦ seriesToCp (X y + rename eM (F.Nl (eM.symm y)))) := by
      have h0 (y : W₂.Mark) : constantCoeff (seriesToCp (X y + rename eM (F.Nl (eM.symm y)))) = 0 := by
        have hNl0 : constantCoeff (F.Nl (eM.symm y)) = 0 := by
          have hq : 2 ≤ p ^ W₁.predExp (eM.symm y) :=
            hp.out.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) p)
          rw [F.hNN', map_add, map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero,
            zero_add, ← coeff_zero_eq_constantCoeff_apply, coeff_smul, F.hN' _ 0 (by simp), mul_zero]
        change ((constantCoeff (X y + rename eM (F.Nl (eM.symm y))) : valRingCp p) : ℂ_[p]) = 0
        simp [constantCoeff_rename, hNl0]
      rw [rescale_rename_equiv eM (fun _ ↦ (p : ℂ_[p])) F.Fc,
        subst_rename_equiv eM _ _ h0]
      congr 2; funext x
      rw [Equiv.symm_apply_apply]
      have hX : (X (eM x) : MvPowerSeries W₂.Mark (valRingCp p)) = rename eM (X x) := (rename_X eM x).symm
      rw [hX, ← map_add, hser_ren, rename_symm_rename]
    have hrhs : rename eM (F.Fc ^ p ^ 2 *
        rescale (fun i : W₁.Mark ↦ (F.t i : ℂ_[p])) (seriesToCp (F.U : MvPowerSeries W₁.Mark (valRingCp p)))) =
        (rename eM F.Fc) ^ p ^ 2 *
          rescale (fun y : W₂.Mark ↦ (F.t (eM.symm y) : ℂ_[p]))
            (seriesToCp (rename eM (F.U : MvPowerSeries W₁.Mark (valRingCp p)))) := by
      rw [map_mul, map_pow, hser_ren, ← rescale_rename_equiv eM (fun i ↦ (F.t i : ℂ_[p]))]
    exact hlhs.symm.trans (h1.trans hrhs)
  · -- `hFsim`
    obtain ⟨V, hV1, hV⟩ := F.hFsim γ
    refine ⟨rename eM V, by rw [constantCoeff_rename, hV1], ?_⟩
    have hV1_cp : constantCoeff (seriesToCp V) = 1 := by
      change ((constantCoeff V : valRingCp p) : ℂ_[p]) = 1; rw [hV1]; rfl
    rw [mvLogOf_rename_equiv eM F.Fc F.hFc1, rescale_rename_equiv eM (fun i ↦ (F.w i γ : ℂ_[p])),
      hV, map_add, map_smul, hser_ren, mvLogOf_rename_equiv eM (seriesToCp V) hV1_cp]
  · -- `hquad`
    let Yc₁ : W₁.Mark → MvPowerSeries W₁.Mark ℂ_[p] := fun x ↦ rename eM.symm (Yc (eM x))
    have hYc₁0 : ∀ x, constantCoeff (Yc₁ x) = 0 := fun x ↦ by
      dsimp only [Yc₁]; rw [constantCoeff_rename, hYc0]
    rw [subst_rename_equiv eM F.Fc Yc hYc0,
      mvLogOf_rename_equiv eM (F.Fc.subst Yc₁) (constantCoeff_subst_of_one F.hFc1 hYc₁0),
      coeff_rename_equiv]
    exact F.hquad Yc₁ hYc₁0 (d.equivMapDomain eM.symm)
      (by simpa [degree_equivMapDomain] using hd)
      ((monomialCharacter_equivMapDomain eM F.w d).symm.trans hmon)
  · -- `hdst`
    change e (F.dst i : R₁) = W₂.c (W₂.g^[F.exp i] (e (F.src i : R₁)))
    rw [F.hdst i hi, hc, W₁.iterate_g_of_equiv W₂ e hg]
  · -- `hinj`
    intro i hi j hj hij
    apply F.hinj hi hj
    have h1 := congrArg (Finsupp.equivMapDomain eM.symm) hij
    simpa [equivMapDomain_add, Finsupp.equivMapDomain_single] using h1
  · -- `hradius`
    let m₁ : W₁.Mark →₀ ℕ := m.equivMapDomain eM.symm
    have hmon₁ : monomialCharacter F.w m₁ = F.ν :=
      (monomialCharacter_equivMapDomain eM F.w m).symm.trans hmon
    have hex₁ : ∃ x : W₁.Mark, ¬ p ∣ m₁ x := by
      obtain ⟨y, hy⟩ := hex
      refine ⟨eM.symm y, ?_⟩
      simpa [m₁, Finsupp.equivMapDomain_apply] using hy
    obtain ⟨b, hb_eq, hb_dvd⟩ := F.hradius m₁ hmon₁ hex₁
    refine ⟨b, ?_, fun hnot ↦ hb_dvd fun hmem ↦ hnot ?_⟩
    · have hprod : m.prod (fun y k ↦ F.t (eM.symm y) ^ k) = m₁.prod (fun x k ↦ F.t x ^ k) := by
        dsimp only [m₁]; rw [Finsupp.prod_equivMapDomain]
      exact hprod.trans hb_eq
    · obtain ⟨i, hiT, hi_eq⟩ := Finset.mem_image.1 hmem
      refine Finset.mem_image.2 ⟨i, hiT, ?_⟩
      have h1 := congrArg (Finsupp.equivMapDomain eM) hi_eq
      have h2 : (m.equivMapDomain eM.symm).equivMapDomain eM = m := by
        ext y; simp [Finsupp.equivMapDomain_apply]
      simpa only [m₁, equivMapDomain_add, Finsupp.equivMapDomain_single, h2] using h1

theorem NativeFormalParamInputs.transportEquiv_t {p : ℕ} [Fact p.Prime]
    {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂]
    {W₁ : NativeCMWord R₁} {W₂ : NativeCMWord R₂}
    (e : R₁ ≃ R₂)
    (hg : ∀ r, e (W₁.g r) = W₂.g (e r))
    (hc : ∀ r, e (W₁.c r) = W₂.c (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r)
    {u₁ : MvPowerSeries (W₁.Mark × Unit) ℂ_[p]}
    (F : NativeFormalParamInputs p W₁ u₁) (y : W₂.Mark) :
    (NativeFormalParamInputs.transportEquiv e hg hc hmark F).t y =
      F.t ((W₁.markEquivOfEquiv W₂ e hmark).symm y) := rfl

/-- **Direct `TorusCMWord` → isomorphic `NativeCMWord` constructor for `NativeFormalParamInputs`:**
composes `NativeTorusFormalParamInputs.toFormalParamInputs` with `NativeFormalParamInputs.transportEquiv`
so any `NativeTorusFormalParamInputs` on a `TorusCMWord ι κ` equivalent to `W₂ : NativeCMWord Emb₂`
directly produces the `NativeFormalParamInputs p W₂ (rename (Equiv.prodPUnit W₂.Mark).symm (rename eRow.symm θ))`
required by `exists_unramified_block_of_formalParamInputs` and `PhysicalAuxiliaryBasisAssembly`! -/
def exists_nativeFormalParamInputs_of_torusInputs {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {ι κ Emb₂ Row : Type} [Fintype ι] [Fintype κ] [Fintype Emb₂] [Fintype Row]
    (W : TorusCMWord ι κ) (W₂ : NativeCMWord Emb₂)
    (e : TorusPos W.m W.h ≃ Emb₂)
    (hg : ∀ r, e (W.toNativeCMWord.g r) = W₂.g (e r))
    (hc : ∀ r, e (W.toNativeCMWord.c r) = W₂.c (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W.toNativeCMWord.mark r)
    (eRow : W₂.Mark ≃ Row)
    {θ : MvPowerSeries Row ℂ_[p]}
    (T_in : NativeTorusFormalParamInputs p hp3 W
      (rename (Equiv.prodPUnit W.toNativeCMWord.Mark).symm
        (rename ((W.toNativeCMWord.markEquivOfEquiv W₂ e hmark).trans eRow).symm θ))) :
    NativeFormalParamInputs p W₂
      (rename (Equiv.prodPUnit W₂.Mark).symm (rename eRow.symm θ)) := by
  let eM := W.toNativeCMWord.markEquivOfEquiv W₂ e hmark
  let F₁ := T_in.toFormalParamInputs
  let F₂ := NativeFormalParamInputs.transportEquiv e hg hc hmark F₁
  have hu : rename (Equiv.prodCongr eM (Equiv.refl Unit))
      (rename (Equiv.prodPUnit W.toNativeCMWord.Mark).symm (rename (eM.trans eRow).symm θ)) =
      rename (Equiv.prodPUnit W₂.Mark).symm (rename eRow.symm θ) := by
    ext d
    simp only [coeff_rename_equiv]
    refine congrArg (fun x ↦ coeff x θ) ?_
    ext r
    simp [Finsupp.equivMapDomain_apply]
  exact hu ▸ F₂

end NativeEquivTransport

end ERH.AuxPrimeUnramified
