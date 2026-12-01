import DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation.Principal
import Lib.Analytic.HeckeHalfPlane
import Lib.ClassField.Global.Chebotarev
import Lib.General.NumberTheory.CMFields

/-!
# Abelian Dedekind zeta factorisation, CM `s = 0 ↔ 1` reflection, and unramified smoothing ratios

This file provides the analytic and global class field theory prerequisite layer for **Brumer–Stark
Node H5** (`New.BrumerStark.AnalyticClassNumberMinus`, `New.BrumerStark.ClassGroupMinusPart`,
`New.BrumerStark.DyadicCounting`, Dasgupta–Kakde *Ann. of Math.* 197 (2023) §5 & Lemma 2.1
(22)–(23), Dasgupta–Kakde–Silliman–Wang `arXiv:2310.16399` §2.5 & Lemma 2.12), feeding
`ERH.IntegralBrumerStarkInput` (`New.OddPart.StrongBrumerStarkStatement`,
`New.OddPart.LocalizedAnnihilationStatement`, `ERH.target2_oddClasses_of_brumerStark`):

1. **Completed Dedekind zeta functional equation and CM `s = 0 ↔ 1` reflection:**
   * `New.exists_completedDedekindZeta_fe`: self-dual functional equation `Λ_K(1 - s) = Λ_K(s)` for
     every number field `K` (from `DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair`).
   * `New.gammaR_mul_gammaR_add_one`: Legendre duplication `Γ_ℝ(s) · Γ_ℝ(s + 1) = Γ_ℂ(s)`.
   * `New.cm_entireQuotient_zero_eq` & `New.cm_entireQuotient_one_eq`: for EVERY CM field `H`
     (with `H⁺ = maximalRealSubfield H`) and EVERY entire function `L_minus : ℂ → ℂ` satisfying
     `ζ_H(s) = ζ_{H⁺}(s) · L_minus s` on `1 < s.re`,
     `L_minus 0 = (√(|discr H| / |discr H⁺|) / π ^ [H⁺ : ℚ]) * (Res ζ_H / Res ζ_{H⁺})`
     (exact sign `+1`, nonzero, positive real — with zero Conductor–Discriminant input).
     Next consumer: `New.BrumerStark.odd_L_zero_prod_eq_relativeClassNumber` and
     `New.BrumerStark.pow_factorization_eq_card_classGroupMinusPPart`.
2. **Finite abelian group character sums, Euler/smoothing products, and involution split/inert cases:**
   * `New.qzToComplex : Multiplicative QZ →* ℂˣ`, `New.card_hom_mulQZ`,
     `New.sum_log_sub_qzToComplex_of_subgroup`, `New.prod_sub_qzToComplex_of_subgroup`,
     `New.prod_odd_sub_qzToComplex_mul_even`.
   * Exact involution factorisations (`c * c = 1`, `c ≠ 1`):
     `New.prod_odd_sub_qzToComplex_of_not_mem_zpowers` (`(1 - z ^ f⁺) ^ g⁺` when split),
     `New.prod_odd_sub_qzToComplex_of_mem_zpowers` (`(1 + z ^ f⁺) ^ g⁺` when inert), and
     `New.prod_odd_one_sub_qzToComplex_of_mem_zpowers` (`2 ^ g⁺` at `z = 1`).
     Next consumer: `New.BrumerStark.smoothed_odd_L_zero_prod_eq` and `New.BrumerStark.DyadicCounting`.
3. **Global CFT Artin–Hecke `L`-functions and `IsDirichletValue` analytic-continuation bridge:**
   * `New.QZChar.exists_rayClassChar`, `New.QZChar.artinHeckeChar`, `New.QZChar.artinHeckeL`,
     `New.QZChar.hasSum_artinHeckeL`, `New.QZChar.artinHeckeL_eq_of_hasSum`.
     Next consumer: `New.OddPart.StickelbergerDepletion` / `New.BrumerStark.ClassGroupMinusPart`.
4. **Abelian Dedekind zeta factorisation, CM odd `L(0, ψ)` product, and unramified smoothing:**
   * `New.dedekindZeta_eq_mul_prod_artinHeckeL`, `New.dedekindZeta_cm_eq_mul_prod_odd_artinHeckeL`,
     `New.prod_odd_artinHeckeL_zero_eq`, `New.prod_odd_artinHeckeL_one_eq`,
     `New.prod_odd_artinHeckeL_zero_re_eq_and_im_eq`, `New.prod_odd_smoothing_mul_even_of_unramified`,
     `New.prod_odd_depletion_eq_two_pow_of_unramified_inert`.
     Next consumer: `New.BrumerStark.ClassGroupMinusPart` (`H5` completion).
-/

noncomputable section

open Complex Filter Finset NumberField Real Set Topology
open scoped Classical Pointwise

namespace New

/-! ### 1. Completed Dedekind zeta functional equation and CM `s = 0 ↔ 1` reflection -/

/-- Completed Dedekind zeta function with self-dual functional equation `Λ s = Λ (1 - s)` for every
number field `K`, directly from `DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair`. -/
theorem exists_completedDedekindZeta_fe (K : Type) [Field K] [NumberField K] :
    ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ {s | s ≠ 0 ∧ s ≠ 1} ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)) ∧
      ∀ s : ℂ, 1 < s.re →
        Λ s = ((|(discr K : ℤ)| : ℤ) : ℂ) ^ (s / 2) *
          Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
          Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K *
          NumberField.dedekindZeta K s := by
  set P := DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K
  have hk : P.k = 1 := rfl
  refine ⟨P.Λ, DedekindZetaZeroFree.Hecke.weakFEPair_differentiableOn_weightOne P hk,
    fun s hs0 hs1 ↦ DedekindZetaZeroFree.Hecke.weakFEPair_selfDual_reflection P hk
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K) s hs0 hs1,
    fun s hs ↦ ?_⟩
  have hM := P.hasMellin (s := s) (by simpa [hk] using hs)
  have hZ := DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair K hs
  have hΛ : P.Λ s = DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s *
      NumberField.dedekindZeta K s := hM.2.symm.trans hZ.2
  rw [hΛ]
  simp [DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor, mul_assoc]

/-- Legendre duplication in `Gammaℝ` / `Gammaℂ` form: `Gammaℝ s * Gammaℝ (s + 1) = Gammaℂ s`. -/
theorem gammaR_mul_gammaR_add_one (s : ℂ) :
    Complex.Gammaℝ s * Complex.Gammaℝ (s + 1) = Complex.Gammaℂ s := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, Complex.Gammaℂ_def]
  have h_dup := Complex.Gamma_mul_Gamma_add_half (s / 2)
  have h2s : 2 * (s / 2) = s := by ring
  have hs1 : (s + 1) / 2 = s / 2 + 1 / 2 := by ring
  rw [h2s] at h_dup
  rw [hs1]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have h_pi_pow : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) *
      (Real.pi : ℂ) ^ ((1 : ℂ) / 2) = (Real.pi : ℂ) ^ (-s) := by
    rw [← Complex.cpow_add _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne]
    congr 1; ring
  have h_sqrt_pi : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    simp
  have h_two_pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + -s by ring, Complex.cpow_add _ _ h2_ne, Complex.cpow_one]
  have h_2pi : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    rw [← Complex.ofReal_ofNat, Complex.mul_cpow_ofReal_nonneg (by positivity) Real.pi_pos.le]
  calc (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
        ((Real.pi : ℂ) ^ (-(s + 1) / 2) * Complex.Gamma (s / 2 + 1 / 2))
      = (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) *
          (Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) := by ring
    _ = (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) *
          (Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt Real.pi : ℝ)) := by rw [h_dup]
    _ = ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) *
          (Real.pi : ℂ) ^ ((1 : ℂ) / 2)) * (2 * (2 : ℂ) ^ (-s)) * Complex.Gamma s := by
            rw [h_sqrt_pi, h_two_pow]; ring
    _ = 2 * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma s := by rw [h_pi_pow]; ring
    _ = 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s := by rw [← h_2pi]

private lemma isOpen_and_isPreconnected_re_gt_diff_zero_one :
    IsOpen {s : ℂ | -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1} ∧
      IsPreconnected {s : ℂ | -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1} := by
  set U : Set ℂ := {s : ℂ | -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1}
  have hU_eq_inter : U = {s : ℂ | (-1 : ℝ) < s.re} ∩ ({(0 : ℂ)}ᶜ ∩ {(1 : ℂ)}ᶜ) := by
    ext s; simp [U]
  have hU_open : IsOpen U := by
    rw [hU_eq_inter]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
  refine ⟨hU_open, ?_⟩
  set Upos : Set ℂ := {s : ℂ | (-1 : ℝ) < s.re ∧ (0 : ℝ) < s.im}
  set Uneg : Set ℂ := {s : ℂ | (-1 : ℝ) < s.re ∧ s.im < (0 : ℝ)}
  set Uright : Set ℂ := {s : ℂ | (1 : ℝ) < s.re}
  have hUpos_sub : Upos ⊆ U := fun s hs ↦
    ⟨hs.1, fun h0 ↦ by have := hs.2; rw [h0] at this; simp at this,
      fun h1 ↦ by have := hs.2; rw [h1] at this; simp at this⟩
  have hUneg_sub : Uneg ⊆ U := fun s hs ↦
    ⟨hs.1, fun h0 ↦ by have := hs.2; rw [h0] at this; simp at this,
      fun h1 ↦ by have := hs.2; rw [h1] at this; simp at this⟩
  have hUright_sub : Uright ⊆ U := fun s hs ↦ by
    have hs' : (1 : ℝ) < s.re := hs
    refine ⟨by linarith, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [h0, Complex.zero_re] at hs'; linarith
    · rw [h1, Complex.one_re] at hs'; linarith
  have hUpos_conv : Convex ℝ Upos :=
    (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_gt 0)
  have hUneg_conv : Convex ℝ Uneg :=
    (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_lt 0)
  have hUright_conv : Convex ℝ Uright := convex_halfSpace_re_gt 1
  have hUpr_conn : IsPreconnected (Upos ∪ Uright) :=
    hUpos_conv.isPreconnected.union'
      ⟨2 + I, ⟨by simp; norm_num, by simp⟩, by simp [Uright]⟩
      hUright_conv.isPreconnected
  have hV_conn : IsPreconnected ((Upos ∪ Uright) ∪ Uneg) :=
    hUpr_conn.union'
      ⟨2 - I, Or.inr (by simp [Uright]), ⟨by simp; norm_num, by simp⟩⟩
      hUneg_conv.isPreconnected
  set V : Set ℂ := (Upos ∪ Uright) ∪ Uneg
  have h2I_mem : (2 + I : ℂ) ∈ V := Or.inl (Or.inl ⟨by simp; norm_num, by simp⟩)
  have h_join : ∀ z ∈ U, ∃ S : Set ℂ, S ⊆ U ∧ IsPreconnected S ∧ z ∈ S ∧ (S ∩ V).Nonempty := by
    intro z hz
    by_cases hzm : z ∈ V
    · exact ⟨V, Set.union_subset (Set.union_subset hUpos_sub hUright_sub) hUneg_sub,
        hV_conn, hzm, ⟨z, hzm, hzm⟩⟩
    · have him : z.im = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hzm (Or.inr ⟨hz.1, hlt⟩)
        · exact hzm (Or.inl (Or.inl ⟨hz.1, hgt⟩))
      have hre0 : z.re ≠ 0 := fun h ↦ hz.2.1 (Complex.ext h him)
      have hre1 : z.re ≠ 1 := fun h ↦ hz.2.2 (Complex.ext h him)
      let S : Set ℂ := {w : ℂ | w.re = z.re ∧ 0 ≤ w.im}
      have hS_sub : S ⊆ U := by
        intro w hw
        refine ⟨hw.1.symm ▸ hz.1, fun h0 ↦ hre0 (by simpa [h0] using hw.1.symm),
          fun h1 ↦ hre1 (by simpa [h1] using hw.1.symm)⟩
      have hS_conv : Convex ℝ S := by
        intro a ha b hb x y hx hy hxy
        refine ⟨?_, ?_⟩
        · simp [Complex.add_re, Complex.real_smul, ha.1, hb.1, ← add_mul, hxy]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          nlinarith [ha.2, hb.2]
      refine ⟨S, hS_sub, hS_conv.isPreconnected, ⟨rfl, le_of_eq him.symm⟩,
        ⟨z + I, ⟨by simp, by simp [him]⟩, Or.inl (Or.inl ⟨by simp [hz.1], by simp [him]⟩)⟩⟩
  have hU_eq : U = V ∪ ⋃ z : U, (h_join z.1 z.2).choose := by
    ext w
    constructor
    · intro hw
      exact Or.inr (Set.mem_iUnion.2 ⟨⟨w, hw⟩, (h_join w hw).choose_spec.2.2.1⟩)
    · rintro (hw | hw)
      · exact Set.union_subset (Set.union_subset hUpos_sub hUright_sub) hUneg_sub hw
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hw
        exact (h_join z.1 z.2).choose_spec.1 hz
  rw [hU_eq]
  have h_all : ∀ z : U, IsPreconnected (V ∪ (h_join z.1 z.2).choose) := fun z ↦ by
    obtain ⟨w, hwS, hwV⟩ := (h_join z.1 z.2).choose_spec.2.2.2
    exact hV_conn.union' ⟨w, hwV, hwS⟩ (h_join z.1 z.2).choose_spec.2.1
  have h_cov : V ∪ ⋃ z : U, (h_join z.1 z.2).choose = ⋃ z : U, (V ∪ (h_join z.1 z.2).choose) := by
    ext w
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hw | ⟨z, hz⟩)
      · exact ⟨⟨2 + I, hUpos_sub ⟨by simp; norm_num, by simp⟩⟩, Or.inl hw⟩
      · exact ⟨z, Or.inr hz⟩
    · rintro ⟨z, hw | hw⟩
      · exact Or.inl hw
      · exact Or.inr ⟨z, hw⟩
  rw [h_cov, ← Set.sUnion_range]
  exact isPreconnected_sUnion (2 + I) _
    (by rintro _ ⟨z, rfl⟩; exact Or.inl h2I_mem)
    (by rintro _ ⟨z, rfl⟩; exact h_all z)

private lemma dedekindZeta_real_ne_zero (K : Type) [Field K] [NumberField K] {x : ℝ} (hx : 1 < x) :
    NumberField.dedekindZeta K (x : ℂ) ≠ 0 := by
  have h_sum_r := New.hasSum_eulerProd (K := K) (s := x) 1 (fun _ ↦ by simp) hx
  have h1 := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K (s := (x : ℂ))
    (by simpa using hx)
  have h2 : HasSum (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℂ) ^ (-(x : ℂ)))
      (New.eulerProd (K := K) (fun _ ↦ 1) x) := by
    simpa using h_sum_r
  have h_zeta : NumberField.dedekindZeta K (x : ℂ) = New.eulerProd (K := K) (fun _ ↦ 1) x := by
    refine (h1.congr_fun fun I ↦ ?_).unique h2
    by_cases hI : I = ⊥
    · subst hI
      have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (by linarith))
      simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, Ideal.absNorm_bot,
        Complex.zero_cpow hx0]
    · simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, hI]
  rw [h_zeta, (New.eulerProd_eq_exp (fun _ ↦ by simp) hx).1]
  exact Complex.exp_ne_zero _

/-- **CM Dedekind-zeta quotient value at `s = 1`:** for any CM field `H` (with `H⁺ = maximalRealSubfield H`)
and any function `L_minus : ℂ → ℂ` continuous at `1` that satisfies `ζ_H(s) = ζ_{H⁺}(s) · L_minus s`
for `1 < s.re`, `L_minus 1 = dedekindZeta_residue H / dedekindZeta_residue H⁺`. -/
theorem cm_entireQuotient_one_eq (H : Type) [Field H] [NumberField H] [IsCMField H]
    {L_minus : ℂ → ℂ} (hL_cont : ContinuousAt L_minus 1)
    (hL_eq : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta H s =
        NumberField.dedekindZeta (maximalRealSubfield H) s * L_minus s) :
    L_minus 1 =
      ((NumberField.dedekindZeta_residue H /
          NumberField.dedekindZeta_residue (maximalRealSubfield H) : ℝ) : ℂ) := by
  let Hplus := maximalRealSubfield H
  have hres_ne : (NumberField.dedekindZeta_residue Hplus : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (NumberField.dedekindZeta_residue_ne_zero Hplus)
  have ht_H := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT H
  have ht_Hp := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT Hplus
  have ht_div : Tendsto (fun x : ℝ ↦
      (((x : ℂ) - 1) * NumberField.dedekindZeta H x) /
        (((x : ℂ) - 1) * NumberField.dedekindZeta Hplus x))
      (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue H : ℂ) /
        (NumberField.dedekindZeta_residue Hplus : ℂ))) :=
    ht_H.div ht_Hp hres_ne
  have ht_L : Tendsto (fun x : ℝ ↦ L_minus (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (L_minus 1)) := by
    have hc : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    exact hL_cont.tendsto.comp hc
  have hev : (fun x : ℝ ↦ L_minus (x : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
      fun x : ℝ ↦ (((x : ℂ) - 1) * NumberField.dedekindZeta H x) /
        (((x : ℂ) - 1) * NumberField.dedekindZeta Hplus x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (ne_of_gt hx))
    have hζ_ne : NumberField.dedekindZeta Hplus (x : ℂ) ≠ 0 := dedekindZeta_real_ne_zero Hplus hx
    rw [hL_eq (x : ℂ) (by simpa using hx)]
    dsimp only [Hplus] at hζ_ne ⊢
    field_simp [hx1, hζ_ne]
  have h_eq := tendsto_nhds_unique (ht_L.congr' hev) ht_div
  simpa [Hplus, Complex.ofReal_div] using h_eq

/-- **Exact CM Dedekind-zeta `s = 0 ↔ 1` reflection (ZERO Conductor–Discriminant input):**
for every CM field `H` (with `H⁺ = maximalRealSubfield H`) and every function `L_minus : ℂ → ℂ`
differentiable on `{s : ℂ | -1 < s.re}` satisfying `ζ_H(s) = ζ_{H⁺}(s) · L_minus s` on `1 < s.re`,
`L_minus 0 = (√(|discr H| / |discr H⁺|) / π ^ [H⁺ : ℚ]) * (dedekindZeta_residue H / dedekindZeta_residue H⁺)`.
Next consumer: `New.BrumerStark.odd_L_zero_prod_eq_relativeClassNumber` and
`New.BrumerStark.pow_factorization_eq_card_classGroupMinusPPart` (Brumer–Stark node `H5`). -/
theorem cm_entireQuotient_zero_eq (H : Type) [Field H] [NumberField H] [IsCMField H]
    {L_minus : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L_minus {s : ℂ | -1 < s.re})
    (hL_eq : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta H s =
        NumberField.dedekindZeta (maximalRealSubfield H) s * L_minus s) :
    L_minus 0 =
      ((Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
            ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ)) /
          Real.pi ^ Module.finrank ℚ (maximalRealSubfield H) *
        (NumberField.dedekindZeta_residue H /
          NumberField.dedekindZeta_residue (maximalRealSubfield H)) : ℝ) : ℂ) := by
  set Hplus := maximalRealSubfield H
  set d : ℕ := Module.finrank ℚ Hplus
  have hH_real : InfinitePlace.nrRealPlaces H = 0 := Fintype.card_eq_zero
  have hHp_cx : InfinitePlace.nrComplexPlaces Hplus = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (maximalRealSubfield H)
  have hHp_real : InfinitePlace.nrRealPlaces Hplus = d := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank Hplus
    change InfinitePlace.nrRealPlaces Hplus + 2 * InfinitePlace.nrComplexPlaces Hplus = d at h
    rw [hHp_cx, mul_zero, add_zero] at h
    exact h
  have hH_cx : InfinitePlace.nrComplexPlaces H = d := by
    have hsum := InfinitePlace.card_add_two_mul_card_eq_rank H
    change InfinitePlace.nrRealPlaces H + 2 * InfinitePlace.nrComplexPlaces H =
      Module.finrank ℚ H at hsum
    rw [hH_real, zero_add] at hsum
    have hdeg : Module.finrank ℚ H = 2 * d := by
      have hmul := Module.finrank_mul_finrank ℚ Hplus H
      have h2 : Module.finrank Hplus H = 2 := Algebra.IsQuadraticExtension.finrank_eq_two Hplus H
      rw [h2] at hmul
      linarith
    omega
  obtain ⟨ΛH, hΛH_diff, hΛH_fe, hΛH_right⟩ := exists_completedDedekindZeta_fe H
  obtain ⟨ΛHp, hΛHp_diff, hΛHp_fe, hΛHp_right⟩ := exists_completedDedekindZeta_fe Hplus
  have hDH_pos : (0 : ℝ) < (|(discr H : ℤ)| : ℝ) := by
    exact_mod_cast abs_pos.2 (discr_ne_zero H)
  have hDHp_pos : (0 : ℝ) < (|(discr Hplus : ℤ)| : ℝ) := by
    exact_mod_cast abs_pos.2 (discr_ne_zero Hplus)
  set rD : ℝ := (|(discr H : ℤ)| : ℝ) / (|(discr Hplus : ℤ)| : ℝ)
  have hrD_pos : 0 < rD := div_pos hDH_pos hDHp_pos
  have hrD_ne : (rD : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrD_pos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  let g (s : ℂ) : ℂ := (rD : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ d * L_minus s
  set U : Set ℂ := {s : ℂ | -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1}
  obtain ⟨hU_open, hU_conn⟩ := isOpen_and_isPreconnected_re_gt_diff_zero_one
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | -1 < s.re} := by
    have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ (rD : ℂ) ^ (s / 2)) {s : ℂ | -1 < s.re} :=
      ((differentiable_id.div_const 2).const_cpow (Or.inl hrD_ne)).differentiableOn
    have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 1) ^ d) {s : ℂ | -1 < s.re} := by
      refine DifferentiableOn.pow (fun s hs ↦ DifferentiableAt.differentiableWithinAt ?_) d
      have hs' : -1 < s.re := hs
      rw [show (fun z : ℂ ↦ Complex.Gammaℝ (z + 1)) =
          fun z ↦ (Real.pi : ℂ) ^ (-(z + 1) / 2) * Complex.Gamma ((z + 1) / 2) from
        funext fun z ↦ Complex.Gammaℝ_def (z + 1)]
      have hre_pos : 0 < ((s + 1) / 2).re := by
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
        linarith
      have hnot_neg : ∀ n : ℕ, (s + 1) / 2 ≠ -(n : ℂ) := fun n hn ↦ by
        have := congrArg Complex.re hn
        simp only [Complex.neg_re, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ((((differentiableAt_id.add_const 1).neg).div_const 2).const_cpow (Or.inl hpi_ne)).mul
        ((Complex.differentiableAt_Gamma _ hnot_neg).comp s ((differentiableAt_id.add_const 1).div_const 2))
    exact (h1.mul h2).mul hL_diff
  have hprod_eq_right (s : ℂ) (hs : 1 < s.re) : g s * ΛHp s = ΛH s := by
    rw [hΛH_right s hs, hΛHp_right s hs, hL_eq s hs, hH_real, hH_cx, hHp_real, hHp_cx]
    simp only [pow_zero, mul_one]
    have hdisc : ((|(discr H : ℤ)| : ℤ) : ℂ) ^ (s / 2) =
        (rD : ℂ) ^ (s / 2) * ((|(discr Hplus : ℤ)| : ℤ) : ℂ) ^ (s / 2) := by
      have h1 : ((|(discr H : ℤ)| : ℤ) : ℂ) = ((|(discr H : ℤ)| : ℝ) : ℂ) := by norm_cast
      have h2 : ((|(discr Hplus : ℤ)| : ℤ) : ℂ) = ((|(discr Hplus : ℤ)| : ℝ) : ℂ) := by norm_cast
      rw [h1, h2, ← Complex.mul_cpow_ofReal_nonneg hrD_pos.le hDHp_pos.le]
      congr 1
      dsimp only [rD]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hDHp_pos.ne']
    dsimp only [g]
    rw [hdisc, ← gammaR_mul_gammaR_add_one s, mul_pow]
    ring
  -- Analytic continuation on `U = {Re s > -1} \ {0, 1}` from `{Re s > 1}` around `2`.
  have hprod_eq_U : ∀ s ∈ U, g s * ΛHp s = ΛH s := by
    have h_ev : (fun s ↦ g s * ΛHp s) =ᶠ[𝓝 (2 : ℂ)] ΛH := by
      have hopen1 : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen1.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} by norm_num)]
        with s hs
      exact hprod_eq_right s hs
    have h_an1 : AnalyticOnNhd ℂ (fun s ↦ g s * ΛHp s) U :=
      ((hg_diff.mono fun s (hs : s ∈ U) ↦ hs.1).mul
        (hΛHp_diff.mono fun s (hs : s ∈ U) ↦ hs.2)).analyticOnNhd hU_open
    have h_an2 : AnalyticOnNhd ℂ ΛH U :=
      (hΛH_diff.mono fun s (hs : s ∈ U) ↦ hs.2).analyticOnNhd hU_open
    exact h_an1.eqOn_of_preconnected_of_eventuallyEq h_an2 hU_conn
      ⟨by norm_num, by norm_num, by norm_num⟩ h_ev
  -- For every real `x ∈ (1, 2)`, both `x` and `1 - x` lie in `U`, giving `g (1 - x) = g x`.
  have hg_symm (x : ℝ) (hx1 : 1 < x) (hx2 : x < 2) : g (1 - (x : ℂ)) = g (x : ℂ) := by
    have hxU : (x : ℂ) ∈ U :=
      ⟨by simpa using (by linarith : (-1 : ℝ) < x),
        by exact_mod_cast (by linarith : x ≠ 0), by exact_mod_cast (ne_of_gt hx1)⟩
    have h1xU : (1 - (x : ℂ)) ∈ U := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith
      · rw [sub_ne_zero]; exact (by exact_mod_cast (ne_of_lt hx1) : (1 : ℂ) ≠ (x : ℂ))
      · intro h
        have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
        linarith
    have hΛHp_ne : ΛHp (x : ℂ) ≠ 0 := by
      rw [hΛHp_right (x : ℂ) (by simpa using hx1), hHp_real, hHp_cx]
      simp only [pow_zero, mul_one]
      have hdisc_ne : ((|(discr Hplus : ℤ)| : ℤ) : ℂ) ^ ((x : ℂ) / 2) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨h0, -⟩
        have : (|(discr Hplus : ℤ)| : ℝ) = 0 := by exact_mod_cast h0
        linarith
      have hgam_ne : Complex.Gammaℝ (x : ℂ) ≠ 0 := by
        rw [Complex.Gammaℝ_def]
        refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
        rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨h0, -⟩
        exact hpi_ne h0
      exact mul_ne_zero (mul_ne_zero hdisc_ne (pow_ne_zero d hgam_ne))
        (dedekindZeta_real_ne_zero Hplus hx1)
    have hmul : g (1 - (x : ℂ)) * ΛHp (x : ℂ) = g (x : ℂ) * ΛHp (x : ℂ) := by
      calc g (1 - (x : ℂ)) * ΛHp (x : ℂ)
          = g (1 - (x : ℂ)) * ΛHp (1 - (x : ℂ)) := by rw [hΛHp_fe (x : ℂ) hxU.2.1 hxU.2.2]
        _ = ΛH (1 - (x : ℂ)) := hprod_eq_U _ h1xU
        _ = ΛH (x : ℂ) := (hΛH_fe (x : ℂ) hxU.2.1 hxU.2.2).symm
        _ = g (x : ℂ) * ΛHp (x : ℂ) := (hprod_eq_U _ hxU).symm
    exact mul_right_cancel₀ hΛHp_ne hmul
  -- Take limits as `x → 1⁺`.
  have h_open_gt : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg_cont0 : ContinuousAt g 0 :=
    (hg_diff.differentiableAt (h_open_gt.mem_nhds (by norm_num : (-1 : ℝ) < (0 : ℂ).re))).continuousAt
  have hg_cont1 : ContinuousAt g 1 :=
    (hg_diff.differentiableAt (h_open_gt.mem_nhds (by norm_num : (-1 : ℝ) < (1 : ℂ).re))).continuousAt
  have hL_cont1 : ContinuousAt L_minus 1 :=
    (hL_diff.differentiableAt (h_open_gt.mem_nhds (by norm_num : (-1 : ℝ) < (1 : ℂ).re))).continuousAt
  have ht_lhs : Tendsto (fun x : ℝ ↦ g (1 - (x : ℂ))) (𝓝[>] (1 : ℝ)) (𝓝 (g 0)) := by
    have h1x : Tendsto (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub
        (Complex.continuous_ofReal.tendsto 1)).mono_left nhdsWithin_le_nhds
    exact hg_cont0.tendsto.comp h1x
  have ht_rhs : Tendsto (fun x : ℝ ↦ g (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (g 1)) :=
    hg_cont1.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
  have hev_symm : (fun x : ℝ ↦ g (1 - (x : ℂ))) =ᶠ[𝓝[>] (1 : ℝ)] fun x : ℝ ↦ g (x : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
    exact hg_symm x hx.1 hx.2
  have hg01 : g 0 = g 1 := tendsto_nhds_unique (ht_lhs.congr' hev_symm) ht_rhs
  have hg0 : g 0 = L_minus 0 := by
    dsimp only [g]
    rw [zero_div, Complex.cpow_zero, zero_add, Complex.Gammaℝ_one, one_pow, one_mul, one_mul]
  have hg1 : g 1 =
      ((Real.sqrt rD / Real.pi ^ d *
        (NumberField.dedekindZeta_residue H / NumberField.dedekindZeta_residue Hplus) : ℝ) : ℂ) := by
    dsimp only [g]
    rw [cm_entireQuotient_one_eq H hL_cont1 hL_eq]
    have hsqrt : (rD : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt rD : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hrD_pos.le]
      simp
    have hgam2 : Complex.Gammaℝ ((1 : ℂ) + 1) = (Real.pi : ℂ)⁻¹ := by
      rw [show (1 : ℂ) + 1 = 2 by norm_num, Complex.Gammaℝ_def]
      rw [show -(2 : ℂ) / 2 = -1 by norm_num, show (2 : ℂ) / 2 = 1 by norm_num,
        Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
    rw [hsqrt, hgam2, inv_pow]
    push_cast
    ring
  have hrD_natAbs : rD = ((NumberField.discr H).natAbs : ℝ) /
      ((NumberField.discr Hplus).natAbs : ℝ) := by
    dsimp only [rD]
    have h1 : (|(NumberField.discr H : ℤ)| : ℝ) = ((NumberField.discr H).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have h2 : (|(NumberField.discr Hplus : ℤ)| : ℝ) = ((NumberField.discr Hplus).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [h1, h2]
  rw [← hg0, hg01, hg1, hrD_natAbs]

/-- Under the hypotheses of `cm_entireQuotient_zero_eq`, `L_minus 0` is a strictly positive real
number, hence nonzero. Next consumer: `New.BrumerStark.ClassGroupMinusPart` (`H5`). -/
theorem cm_entireQuotient_zero_re_pos (H : Type) [Field H] [NumberField H] [IsCMField H]
    {L_minus : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L_minus {s : ℂ | -1 < s.re})
    (hL_eq : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta H s =
        NumberField.dedekindZeta (maximalRealSubfield H) s * L_minus s) :
    0 < (L_minus 0).re ∧ (L_minus 0).im = 0 := by
  rw [cm_entireQuotient_zero_eq H hL_diff hL_eq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  have hDH_pos : (0 : ℝ) < ((discr H).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (discr_ne_zero H))
  have hDHp_pos : (0 : ℝ) < ((discr (maximalRealSubfield H)).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (discr_ne_zero (maximalRealSubfield H)))
  have hresH : 0 < NumberField.dedekindZeta_residue H := NumberField.dedekindZeta_residue_pos H
  have hresHp : 0 < NumberField.dedekindZeta_residue (maximalRealSubfield H) :=
    NumberField.dedekindZeta_residue_pos (maximalRealSubfield H)
  exact mul_pos (div_pos (Real.sqrt_pos.2 (div_pos hDH_pos hDHp_pos)) (pow_pos Real.pi_pos _))
    (div_pos hresH hresHp)

theorem cm_entireQuotient_zero_ne_zero (H : Type) [Field H] [NumberField H] [IsCMField H]
    {L_minus : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L_minus {s : ℂ | -1 < s.re})
    (hL_eq : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta H s =
        NumberField.dedekindZeta (maximalRealSubfield H) s * L_minus s) :
    L_minus 0 ≠ 0 := by
  have h := (cm_entireQuotient_zero_re_pos H hL_diff hL_eq).1
  intro h0
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl 0 h

/-! ### 2. Finite abelian group characters `G →* Multiplicative QZ`, Euler logs, and smoothing products -/

private lemma qz_mk_eq_zero_iff (q : ℚ) :
    QZ.mk q = 0 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ) :=
  QuotientAddGroup.eq_zero_iff q

private def qToAddUnits : ℚ →+ Additive ℂˣ where
  toFun q := Additive.ofMul
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) (Complex.exp_ne_zero _))
  map_zero' := Additive.toMul.injective (Units.ext (by
    change Complex.exp (2 * Real.pi * Complex.I * ((0 : ℚ) : ℂ)) = 1
    simp))
  map_add' a b := Additive.toMul.injective (Units.ext (by
    change Complex.exp (2 * Real.pi * Complex.I * ((a + b : ℚ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))
    rw [Rat.cast_add, mul_add, Complex.exp_add]))

/-- Canonical injective character `Multiplicative QZ →* ℂˣ` sending `ofAdd (QZ.mk q) ↦ exp(2πi q)`. -/
def qzToComplex : Multiplicative QZ →* ℂˣ :=
  AddMonoidHom.toMultiplicative <|
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) qToAddUnits <| by
      intro q hq
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hq
      apply Additive.toMul.injective
      apply Units.ext
      change Complex.exp (2 * Real.pi * Complex.I * (((n • (1 : ℚ)) : ℚ) : ℂ)) = 1
      have h : (2 * (Real.pi : ℂ) * Complex.I * (((n • (1 : ℚ)) : ℚ) : ℂ)) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        simp [zsmul_eq_mul]; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma qzToComplex_ofAdd_mk (q : ℚ) :
    (qzToComplex (Multiplicative.ofAdd (QZ.mk q)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) := rfl

lemma norm_qzToComplex (x : Multiplicative QZ) : ‖(qzToComplex x : ℂ)‖ = 1 := by
  induction x using Multiplicative.rec with
  | ofAdd a =>
    induction a using QuotientAddGroup.induction_on with
    | H q =>
      change ‖(qzToComplex (Multiplicative.ofAdd (QZ.mk q)) : ℂ)‖ = 1
      rw [qzToComplex_ofAdd_mk]
      have h : 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) = ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]

lemma qzToComplex_injective : Function.Injective qzToComplex := by
  refine (injective_iff_map_eq_one qzToComplex).2 fun x hx ↦ ?_
  induction x using Multiplicative.rec with
  | ofAdd a =>
    induction a using QuotientAddGroup.induction_on with
    | H q =>
      have hval : Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) = 1 := by
        have h1 : (qzToComplex (Multiplicative.ofAdd (QZ.mk q)) : ℂ) = 1 := congrArg Units.val hx
        simpa only [qzToComplex_ofAdd_mk] using h1
      rw [Complex.exp_eq_one_iff] at hval
      obtain ⟨n, hn⟩ := hval
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero
      have hqn : (q : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        simpa [mul_comm, mul_left_comm, mul_assoc] using hn
      have hq_rat : q = (n : ℚ) := by exact_mod_cast hqn
      apply Multiplicative.ofAdd.injective
      change QZ.mk q = 0
      rw [hq_rat, qz_mk_eq_zero_iff]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩

/-- Every `x : QZ` with `n • x = 0` (`n ≠ 0`) is `QZ.mk (k / n)` for a unique `k : Fin n`. -/
private lemma qz_nsmul_eq_zero_iff {n : ℕ} (hn : n ≠ 0) (x : QZ) :
    n • x = 0 ↔ ∃ k : Fin n, x = QZ.mk ((k.1 : ℚ) / n) := by
  constructor
  · intro hx
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      change n • QZ.mk q = 0 at hx
      rw [← map_nsmul, qz_mk_eq_zero_iff] at hx
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      have hnq : (n : ℚ) * q = m := by simpa [zsmul_eq_mul, nsmul_eq_mul] using hm.symm
      have hq : q = (m : ℚ) / n := by
        rw [eq_div_iff (Nat.cast_ne_zero.2 hn), mul_comm]; exact hnq
      have hn_pos : 0 < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      let r : ℕ := (m % (n : ℤ)).toNat
      have hr_lt : r < n := by
        have h1 := Int.emod_lt_of_pos m hn_pos
        have h2 := Int.emod_nonneg m (ne_of_gt hn_pos)
        omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      change QZ.mk q = QZ.mk ((r : ℚ) / n)
      rw [← sub_eq_zero, ← map_sub, qz_mk_eq_zero_iff]
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨m / (n : ℤ), ?_⟩
      have hdiv : (m : ℤ) = (n : ℤ) * (m / (n : ℤ)) + (r : ℤ) := by
        have h2 := Int.emod_nonneg m (ne_of_gt hn_pos)
        have : (r : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg h2
        rw [this, Int.mul_ediv_add_emod]
      have hdiv_q : (m : ℚ) = (n : ℚ) * ((m / (n : ℤ) : ℤ) : ℚ) + (r : ℚ) := by
        exact_mod_cast hdiv
      rw [hq, zsmul_eq_mul, mul_one]
      have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
      field_simp [hn_q]
      linarith
  · rintro ⟨k, rfl⟩
    rw [← map_nsmul, qz_mk_eq_zero_iff, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨(k.1 : ℤ), by simp⟩

/-- Every finite group `G` has only finitely many homomorphisms `G →* Multiplicative QZ`. -/
instance finite_hom_mulQZ (G : Type*) [Group G] [Finite G] :
    Finite (G →* Multiplicative QZ) := by
  let _ : Fintype G := Fintype.ofFinite G
  let N : ℕ := Fintype.card G
  have hN : N ≠ 0 := Fintype.card_ne_zero
  have hfin_targ : Finite {x : Multiplicative QZ // x ^ N = 1} := by
    refine Finite.of_surjective (fun k : Fin N ↦
        (⟨Multiplicative.ofAdd (QZ.mk ((k.1 : ℚ) / N)), by
          rw [← ofAdd_nsmul, ofAdd_eq_one]
          exact (qz_nsmul_eq_zero_iff hN _).2 ⟨k, rfl⟩⟩ : {x : Multiplicative QZ // x ^ N = 1})) ?_
    rintro ⟨x, hx⟩
    have hx' : N • x.toAdd = 0 := by
      rw [← ofAdd_eq_one, ofAdd_nsmul, ofAdd_toAdd]; exact hx
    obtain ⟨k, hk⟩ := (qz_nsmul_eq_zero_iff hN x.toAdd).1 hx'
    exact ⟨k, Subtype.ext (Multiplicative.toAdd.injective hk.symm)⟩
  refine Finite.of_injective (fun f : G →* Multiplicative QZ ↦
      fun g : G ↦ (⟨f g, by rw [← map_pow, pow_card_eq_one, map_one]⟩ :
        {x : Multiplicative QZ // x ^ N = 1})) ?_
  intro f₁ f₂ h
  ext g
  exact congrArg Subtype.val (congrFun h g)

/-- Every character `f : Subgroup.zpowers a →* Multiplicative QZ` sends `a` to a unique
`k / orderOf a ∈ ℚ/ℤ`. -/
private lemma zpowersHom_existsUnique {G : Type*} [Group G] [Finite G] (a : G)
    (f : Subgroup.zpowers a →* Multiplicative QZ) :
    ∃! k : Fin (orderOf a),
      f ⟨a, Subgroup.mem_zpowers a⟩ = Multiplicative.ofAdd (QZ.mk ((k.1 : ℚ) / orderOf a)) := by
  have hord : orderOf a ≠ 0 := (orderOf_pos a).ne'
  have hpow : f ⟨a, Subgroup.mem_zpowers a⟩ ^ orderOf a = 1 := by
    rw [← map_pow]
    have : (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) ^ orderOf a = 1 := by
      ext; simp [pow_orderOf_eq_one]
    rw [this, map_one]
  have hnsmul : orderOf a • (f ⟨a, Subgroup.mem_zpowers a⟩).toAdd = 0 := by
    rw [← ofAdd_eq_one, ofAdd_nsmul, ofAdd_toAdd]; exact hpow
  obtain ⟨k, hk⟩ := (qz_nsmul_eq_zero_iff hord _).1 hnsmul
  refine ⟨k, Multiplicative.toAdd.injective hk, fun k' hk' ↦ ?_⟩
  have hq : QZ.mk ((k'.1 : ℚ) / orderOf a) = QZ.mk ((k.1 : ℚ) / orderOf a) := by
    exact Multiplicative.ofAdd.injective (hk'.symm.trans (Multiplicative.toAdd.injective hk))
  rw [← sub_eq_zero, ← map_sub, qz_mk_eq_zero_iff] at hq
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hq
  have hm_eq : (((k'.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℚ) = (m : ℚ) * (orderOf a : ℚ) := by
    have h1 : (m : ℚ) = ((k'.1 : ℚ) - (k.1 : ℚ)) / (orderOf a : ℚ) := by
      simpa [zsmul_eq_mul, sub_div] using hm
    rw [h1, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hord)]
    push_cast; rfl
  have hm_int : (k'.1 : ℤ) - (k.1 : ℤ) = m * (orderOf a : ℤ) := by exact_mod_cast hm_eq
  have hm0 : m = 0 := by
    have hk_lt : k.1 < orderOf a := k.2
    have hk'_lt : k'.1 < orderOf a := k'.2
    have hlt : -(orderOf a : ℤ) < (k'.1 : ℤ) - (k.1 : ℤ) := by omega
    have hgt : (k'.1 : ℤ) - (k.1 : ℤ) < (orderOf a : ℤ) := by omega
    rw [hm_int] at hlt hgt
    have hpos : (0 : ℤ) < (orderOf a : ℤ) := by exact_mod_cast orderOf_pos a
    nlinarith
  rw [hm0, zero_mul] at hm_int
  ext; omega

private lemma zpowersHom_exists {G : Type*} [Group G] [Finite G] (a : G) (k : Fin (orderOf a)) :
    ∃ f : Subgroup.zpowers a →* Multiplicative QZ,
      f ⟨a, Subgroup.mem_zpowers a⟩ = Multiplicative.ofAdd (QZ.mk ((k.1 : ℚ) / orderOf a)) := by
  have hord : orderOf a ≠ 0 := (orderOf_pos a).ne'
  let gZ : Multiplicative ℤ →* Subgroup.zpowers a :=
    { toFun := fun n ↦ ⟨a ^ n.toAdd, Subgroup.mem_zpowers_iff.2 ⟨n.toAdd, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp [zpow_add] }
  have hgZ_surj : Function.Surjective gZ := by
    rintro ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    exact ⟨Multiplicative.ofAdd n, by ext; simp [gZ]⟩
  let hZ : Multiplicative ℤ →* Multiplicative QZ :=
    { toFun := fun n ↦ Multiplicative.ofAdd (QZ.mk ((n.toAdd : ℚ) * (k.1 : ℚ) / orderOf a))
      map_one' := by simp
      map_mul' := fun m n ↦ by
        apply Multiplicative.ofAdd.injective
        change QZ.mk ((((m * n).toAdd : ℤ) : ℚ) * (k.1 : ℚ) / (orderOf a : ℚ)) =
          QZ.mk (((m.toAdd : ℚ) * (k.1 : ℚ)) / (orderOf a : ℚ)) +
            QZ.mk (((n.toAdd : ℚ) * (k.1 : ℚ)) / (orderOf a : ℚ))
        rw [← map_add]
        congr 1
        rw [toAdd_mul, Int.cast_add, add_mul, add_div] }
  have hker : gZ.ker ≤ hZ.ker := by
    intro n hn
    rw [MonoidHom.mem_ker] at hn ⊢
    have ha_pow : a ^ n.toAdd = 1 := congrArg Subtype.val hn
    have hdvd : (orderOf a : ℤ) ∣ n.toAdd := orderOf_dvd_iff_zpow_eq_one.2 ha_pow
    obtain ⟨t, ht⟩ := hdvd
    apply Multiplicative.ofAdd.injective
    change QZ.mk ((n.toAdd : ℚ) * (k.1 : ℚ) / orderOf a) = 0
    rw [ht, qz_mk_eq_zero_iff]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨t * (k.1 : ℤ), ?_⟩
    rw [zsmul_eq_mul, mul_one]
    have hq : (orderOf a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hord
    push_cast; field_simp [hq]
  let f : Subgroup.zpowers a →* Multiplicative QZ :=
    (QuotientGroup.lift gZ.ker hZ hker).comp
      (QuotientGroup.quotientKerEquivOfSurjective gZ hgZ_surj).symm.toMonoidHom
  refine ⟨f, ?_⟩
  have h1 : gZ (Multiplicative.ofAdd 1) = ⟨a, Subgroup.mem_zpowers a⟩ := by ext; simp [gZ]
  rw [← h1]
  have h2 : (QuotientGroup.quotientKerEquivOfSurjective gZ hgZ_surj).symm (gZ (Multiplicative.ofAdd 1)) =
      QuotientGroup.mk (Multiplicative.ofAdd 1) := by
    apply (QuotientGroup.quotientKerEquivOfSurjective gZ hgZ_surj).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  change QuotientGroup.lift gZ.ker hZ hker
      ((QuotientGroup.quotientKerEquivOfSurjective gZ hgZ_surj).symm (gZ (Multiplicative.ofAdd 1))) = _
  rw [h2, QuotientGroup.lift_mk]
  change Multiplicative.ofAdd (QZ.mk (((1 : ℤ) : ℚ) * (k.1 : ℚ) / (orderOf a : ℚ))) = _
  simp

/-- Characters of a cyclic subgroup `zpowers a` into `Multiplicative QZ` are in bijection with
`Fin (orderOf a)` via `k ↦ (a ↦ exp(2πi k / orderOf a))`. -/
private def zpowersHomEquivFin {G : Type*} [Group G] [Finite G] (a : G) :
    (Subgroup.zpowers a →* Multiplicative QZ) ≃ Fin (orderOf a) where
  toFun := fun f ↦ (zpowersHom_existsUnique a f).choose
  invFun := fun k ↦ (zpowersHom_exists a k).choose
  left_inv := fun f ↦ MonoidHom.ext fun ⟨x, hx⟩ ↦ by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    let aSub : Subgroup.zpowers a := ⟨a, Subgroup.mem_zpowers a⟩
    have hgen : (zpowersHom_exists a (zpowersHom_existsUnique a f).choose).choose aSub = f aSub :=
      (zpowersHom_exists a _).choose_spec.trans (zpowersHom_existsUnique a f).choose_spec.1.symm
    have hpow : (⟨a ^ n, Subgroup.mem_zpowers_iff.2 ⟨n, rfl⟩⟩ : Subgroup.zpowers a) = aSub ^ n := by
      ext; simp [aSub]
    rw [hpow, map_zpow, map_zpow, hgen]
  right_inv := fun k ↦ ((zpowersHom_existsUnique a (zpowersHom_exists a k).choose).unique
    (zpowersHom_existsUnique a (zpowersHom_exists a k).choose).choose_spec.1
    (zpowersHom_exists a k).choose_spec)

private lemma zpowersHomEquivFin_spec {G : Type*} [Group G] [Finite G] (a : G)
    (f : Subgroup.zpowers a →* Multiplicative QZ) :
    f ⟨a, Subgroup.mem_zpowers a⟩ =
      Multiplicative.ofAdd (QZ.mk (((zpowersHomEquivFin a f).1 : ℚ) / orderOf a)) :=
  (zpowersHom_existsUnique a f).choose_spec.1

/-- **Restriction of characters from a finite abelian group `G` to a subgroup `H` is surjective**
(by divisibility of `ℚ/ℤ` via `exists_monoidHom_extend`). -/
lemma restrict_hom_mulQZ_surjective {G : Type*} [CommGroup G] (H : Subgroup G) :
    Function.Surjective (fun f : G →* Multiplicative QZ ↦ f.comp H.subtype) := by
  intro ψ
  obtain ⟨θ, -, hθ⟩ := exists_monoidHom_extend (C := Multiplicative QZ)
    (d := instDivisibleByQZInt) H.subtype ψ ⊥ (fun x hx ↦ by
      have hx1 : (x : G) = 1 := hx
      have : x = 1 := Subtype.ext hx1
      rw [this, map_one])
  exact ⟨θ, MonoidHom.ext hθ⟩

/-- **Exact cardinality of the character group of any finite abelian group:**
`Fintype.card (G →* Multiplicative QZ) = Fintype.card G`. -/
theorem card_hom_mulQZ.{u} (G : Type u) [CommGroup G] [Fintype G] :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    Fintype.card (G →* Multiplicative QZ) = Fintype.card G := by
  classical
  suffices h : ∀ n : ℕ, ∀ (G : Type u) [CommGroup G] [Fintype G],
      Fintype.card G = n →
      @Fintype.card (G →* Multiplicative QZ) (Fintype.ofFinite _) = n from
    h (Fintype.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard
    by_cases htriv : Subsingleton G
    · have : Unique G := uniqueOfSubsingleton 1
      have hn1 : n = 1 := by rw [← hcard]; exact Fintype.card_unique
      subst hn1
      have : Unique (G →* Multiplicative QZ) :=
        { default := 1
          uniq := fun f ↦ MonoidHom.ext fun g ↦ by rw [Subsingleton.elim g 1, map_one, MonoidHom.one_apply] }
      exact @Fintype.card_unique _ _ (Fintype.ofFinite _)
    · rw [not_subsingleton_iff_nontrivial] at htriv
      obtain ⟨a, ha⟩ := exists_ne (1 : G)
      let D : Subgroup G := Subgroup.zpowers a
      have hD_ord : 1 < Fintype.card D := by
        rw [Fintype.card_zpowers]
        exact Nat.one_lt_iff_ne_zero_and_ne_one.2
          ⟨(orderOf_pos a).ne', fun h1 ↦ ha (orderOf_eq_one_iff.1 h1)⟩
      let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
      let _ : Fintype (D →* Multiplicative QZ) := Fintype.ofFinite _
      let _ : Fintype ((G ⧸ D) →* Multiplicative QZ) := Fintype.ofFinite _
      let res : (G →* Multiplicative QZ) →* (D →* Multiplicative QZ) :=
        { toFun := fun f ↦ f.comp D.subtype
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hres_surj : Function.Surjective res := restrict_hom_mulQZ_surjective D
      let kerEquiv : res.ker ≃ ((G ⧸ D) →* Multiplicative QZ) :=
        { toFun := fun f ↦ QuotientGroup.lift D f.1 (fun x hx ↦ by
            have := DFunLike.congr_fun f.2 ⟨x, hx⟩
            simpa [res] using this)
          invFun := fun g ↦ ⟨g.comp (QuotientGroup.mk' D), MonoidHom.ext fun ⟨x, hx⟩ ↦ by
            change g (QuotientGroup.mk x) = 1
            rw [(QuotientGroup.eq_one_iff x).2 hx, map_one]⟩
          left_inv := fun f ↦ Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
          right_inv := fun g ↦ MonoidHom.ext fun x ↦ by
            induction x using QuotientGroup.induction_on with
            | H a => rfl }
      have hquot_lt : Fintype.card (G ⧸ D) < n := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup D
        simp only [Nat.card_eq_fintype_card, hcard] at hlag
        nlinarith [Fintype.card_pos (α := G ⧸ D)]
      have hker_card : Fintype.card res.ker = Fintype.card (G ⧸ D) := by
        rw [Fintype.card_congr kerEquiv]
        exact ih (Fintype.card (G ⧸ D)) hquot_lt (G ⧸ D) rfl
      have hD_dual : Fintype.card (D →* Multiplicative QZ) = Fintype.card D := by
        rw [Fintype.card_congr (zpowersHomEquivFin a), Fintype.card_fin, Fintype.card_zpowers]
      have hcard_mul : Fintype.card (G →* Multiplicative QZ) =
          Fintype.card (D →* Multiplicative QZ) * Fintype.card res.ker := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup res.ker
        simp only [Nat.card_eq_fintype_card] at h1
        rw [Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).toEquiv] at h1
        exact h1
      have hlagG := Subgroup.card_eq_card_quotient_mul_card_subgroup D
      simp only [Nat.card_eq_fintype_card] at hlagG
      rw [hcard_mul, hD_dual, hker_card, mul_comm, ← hlagG, hcard]

/-- Cyclic `Complex.log` sum for `‖z‖ < 1` (zero branch-cut ambiguity via power series):
`∑ k : Fin f, Complex.log (1 + -(exp(2πi k / f) * z)) = Complex.log (1 + -(z ^ f))`. -/
lemma sum_log_one_add_neg_exp_mul (f : ℕ) (hf : 0 < f) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑ k : Fin f, Complex.log (1 + -(Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ)) * z)) =
      Complex.log (1 + -(z ^ f)) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / f)
  have hζ : IsPrimitiveRoot ζ f := Complex.isPrimitiveRoot_exp f hf.ne'
  have hpow (k : Fin f) :
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ)) = ζ ^ k.1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hnorm_ζ (k : Fin f) : ‖ζ ^ k.1‖ = 1 := by
    rw [← hpow k]
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((k.1 : ℚ) / f : ℂ) =
        ((2 * Real.pi * ((k.1 : ℝ) / f) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hlog_eq (w : ℂ) (hw : ‖w‖ < 1) :
      HasSum (fun n : ℕ ↦ -(w ^ (n + 1) / ((n + 1 : ℕ) : ℂ))) (Complex.log (1 + -w)) := by
    have h1 := (Complex.hasSum_taylorSeries_neg_log hw).neg
    have h2 : -(-Complex.log (1 - w)) = Complex.log (1 + -w) := by rw [neg_neg, sub_eq_add_neg]
    rw [h2] at h1
    have hshift := (hasSum_nat_add_iff' 1).2 h1
    simpa [Nat.cast_add, Nat.cast_one] using hshift
  have hsum_k (k : Fin f) :
      HasSum (fun n : ℕ ↦ -(((ζ ^ k.1 * z) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)))
        (Complex.log (1 + -(ζ ^ k.1 * z))) :=
    hlog_eq (ζ ^ k.1 * z) (by rw [norm_mul, hnorm_ζ k, one_mul]; exact hz)
  have hsum_total :
      HasSum (fun n : ℕ ↦ ∑ k : Fin f, -(((ζ ^ k.1 * z) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)))
        (∑ k : Fin f, Complex.log (1 + -(ζ ^ k.1 * z))) :=
    hasSum_sum fun k _ ↦ hsum_k k
  have hgeom (m : ℕ) :
      (∑ k : Fin f, (ζ ^ k.1) ^ m) = if f ∣ m then (f : ℂ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ζ ^ k) ^ m) f]
    have hswap : (∑ k ∈ Finset.range f, (ζ ^ k) ^ m) = ∑ k ∈ Finset.range f, (ζ ^ m) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
    rw [hswap]
    by_cases hd : f ∣ m
    · rw [ite_eq_left hd]
      have hzm : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).2 hd
      simp [hzm]
    · rw [ite_eq_right hd]
      have hzm : ζ ^ m ≠ 1 := fun h1 ↦ hd ((hζ.pow_eq_one_iff_dvd m).1 h1)
      rw [geom_sum_eq hzm]
      have hpow_f : (ζ ^ m) ^ f = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [hpow_f, sub_self, zero_div]
  have hinner (n : ℕ) :
      (∑ k : Fin f, -(((ζ ^ k.1 * z) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ))) =
        if f ∣ n + 1 then -((f : ℂ) * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) else 0 := by
    have h1 : (∑ k : Fin f, -(((ζ ^ k.1 * z) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ))) =
        -((∑ k : Fin f, (ζ ^ k.1) ^ (n + 1)) * (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ))) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, mul_div_assoc]
    rw [h1, hgeom (n + 1)]
    split_ifs <;> ring
  have hsum_zf : HasSum (fun r : ℕ ↦ -(((z ^ f) ^ (r + 1)) / ((r + 1 : ℕ) : ℂ)))
      (Complex.log (1 + -(z ^ f))) :=
    hlog_eq (z ^ f) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz hf.ne')
  have hsum_reindex :
      HasSum (fun n : ℕ ↦ if f ∣ n + 1 then -((f : ℂ) * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) else 0)
        (Complex.log (1 + -(z ^ f))) := by
    let emb : ℕ ↪ ℕ :=
      ⟨fun r ↦ f * (r + 1) - 1, fun r₁ r₂ h ↦ by
        have h' : f * (r₁ + 1) - 1 = f * (r₂ + 1) - 1 := h
        have h1 : 1 ≤ f * (r₁ + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hf.ne' (Nat.succ_ne_zero r₁))
        have h2 : 1 ≤ f * (r₂ + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hf.ne' (Nat.succ_ne_zero r₂))
        have h3 : f * (r₁ + 1) = f * (r₂ + 1) := by omega
        exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hf h3)⟩
    have h_eq_emb : ∀ r : ℕ,
        (if f ∣ emb r + 1 then -((f : ℂ) * z ^ (emb r + 1) / ((emb r + 1 : ℕ) : ℂ)) else 0) =
          -(((z ^ f) ^ (r + 1)) / ((r + 1 : ℕ) : ℂ)) := by
      intro r
      have h1 : emb r + 1 = f * (r + 1) := by
        change f * (r + 1) - 1 + 1 = f * (r + 1)
        have : 1 ≤ f * (r + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hf.ne' (Nat.succ_ne_zero r))
        omega
      rw [h1, ite_eq_left (dvd_mul_right f (r + 1)), pow_mul]
      have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hf.ne'
      push_cast
      field_simp [hf_ne]
    have h_out : ∀ n ∉ Set.range emb,
        (if f ∣ n + 1 then -((f : ℂ) * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) else 0) = 0 := by
      intro n hn
      rw [ite_eq_right]
      rintro ⟨k, hk⟩
      have hk_pos : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hne
        · simp at hk
        · exact Nat.pos_of_ne_zero hne
      apply hn
      refine ⟨k - 1, ?_⟩
      change f * (k - 1 + 1) - 1 = n
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, ← hk]
      omega
    rw [← Function.Injective.hasSum_iff emb.injective h_out]
    exact hsum_zf.congr_fun h_eq_emb
  have hsum_total' :
      HasSum (fun n : ℕ ↦ if f ∣ n + 1 then -((f : ℂ) * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) else 0)
        (∑ k : Fin f, Complex.log (1 + -(ζ ^ k.1 * z))) :=
    hsum_total.congr_fun fun n ↦ (hinner n).symm
  have h_fin := hsum_total'.unique hsum_reindex
  simpa only [hpow] using h_fin

private lemma polynomial_eval_eq_of_eq_on_unitBall (P Q : Polynomial ℂ)
    (hball : ∀ u : ℂ, ‖u‖ < 1 → P.eval u = Q.eval u) (z : ℂ) :
    P.eval z = Q.eval z := by
  have hdiff : P - Q = 0 := by
    by_contra hne
    have hinf : ({u : ℂ | ‖u‖ < 1} : Set ℂ).Infinite := by
      refine Set.Infinite.mono ?_
        ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image Complex.ofReal_injective.injOn)
      rintro w ⟨t, ht, rfl⟩
      simp [abs_of_pos ht.1, ht.2]
    have hsub : {u : ℂ | ‖u‖ < 1} ⊆ ((P - Q).roots.toFinset : Set ℂ) := fun u hu ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hball u hu, sub_self]
    exact hinf ((Finset.finite_toSet _).subset hsub)
  have := congrArg (Polynomial.eval z) hdiff
  simpa [sub_eq_zero] using this

/-- Cyclic polynomial factorisation: for `f ≥ 1` and any `z : ℂ`,
`∏ k : Fin f, (1 - exp(2πi k / f) * z) = 1 - z ^ f`. -/
lemma prod_one_sub_exp_mul (f : ℕ) (hf : 0 < f) (z : ℂ) :
    ∏ k : Fin f, (1 - Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ)) * z) =
      1 - z ^ f := by
  let P : Polynomial ℂ :=
    ∏ k : Fin f, (1 - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ))) * Polynomial.X)
  let Q : Polynomial ℂ := 1 - Polynomial.X ^ f
  have hev := polynomial_eval_eq_of_eq_on_unitBall P Q (fun u hu ↦ by
    have hlog := congrArg Complex.exp (sum_log_one_add_neg_exp_mul f hf hu)
    rw [Complex.exp_sum] at hlog
    have hne_zf : 1 + -(u ^ f) ≠ 0 := by
      intro h0
      have h1 : u ^ f = 1 := by linear_combination -h0
      have h2 := congrArg norm h1
      rw [norm_pow, norm_one] at h2
      exact (pow_lt_one₀ (norm_nonneg u) hu hf.ne').ne h2
    have hne_k (k : Fin f) :
        1 + -(Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ)) * u) ≠ 0 := by
      intro h0
      have h1 : Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ)) * u = 1 := by
        linear_combination -h0
      have h2 := congrArg norm h1
      have hnorm_e : ‖Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ))‖ = 1 := by
        have h : 2 * (Real.pi : ℂ) * Complex.I * ((k.1 : ℚ) / f : ℂ) =
            ((2 * Real.pi * ((k.1 : ℝ) / f) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm_e, one_mul, norm_one] at h2
      linarith
    rw [Complex.exp_log hne_zf] at hlog
    have hprod : (∏ k : Fin f, Complex.exp (Complex.log (1 +
        -(Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ)) * u)))) =
        ∏ k : Fin f, (1 - Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / f : ℂ)) * u) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [Complex.exp_log (hne_k k), sub_eq_add_neg]
    rw [hprod, ← sub_eq_add_neg] at hlog
    simpa [P, Q, Polynomial.eval_prod] using hlog) z
  simpa [P, Q, Polynomial.eval_prod] using hev

/-- Shared character-fiber reduction for `I ≤ D ≤ G` with `D ⧸ I = ⟨φ̄⟩`: maps every `χ` vanishing on
`I` to its value `(k : Fin f)` at `φ`, with every fiber having exact cardinality `g = [G : D]`. -/
private lemma exists_hom_mulQZ_subgroup_eval {G : Type*} [CommGroup G] [Fintype G]
    (I D : Subgroup G) (hID : I ≤ D) {φ : G} (hφD : φ ∈ D)
    (hgen : Subgroup.zpowers (QuotientGroup.mk (s := I.subgroupOf D) ⟨φ, hφD⟩) = ⊤) :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    let f : ℕ := Fintype.card (D ⧸ I.subgroupOf D)
    let g : ℕ := Fintype.card (G ⧸ D)
    ∃ evalFin : {χ : G →* Multiplicative QZ // I ≤ χ.ker} → Fin f,
      (∀ χ : {χ : G →* Multiplicative QZ // I ≤ χ.ker},
        (qzToComplex (χ.1 φ) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (((evalFin χ).1 : ℚ) / f : ℂ))) ∧
      (∀ k : Fin f, (Finset.univ.filter (fun χ ↦ evalFin χ = k)).card = g) := by
  classical
  let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
  let _ : Fintype ((G ⧸ I) →* Multiplicative QZ) := Fintype.ofFinite _
  let _ : Fintype ((D ⧸ I.subgroupOf D) →* Multiplicative QZ) := Fintype.ofFinite _
  let f : ℕ := Fintype.card (D ⧸ I.subgroupOf D)
  let g : ℕ := Fintype.card (G ⧸ D)
  let φbar : D ⧸ I.subgroupOf D := QuotientGroup.mk ⟨φ, hφD⟩
  have hord : orderOf φbar = f := by
    rw [← Fintype.card_zpowers]
    exact Fintype.card_congr ((MulEquiv.subgroupCongr hgen).trans Subgroup.topEquiv).toEquiv
  let liftEquiv : {χ : G →* Multiplicative QZ // I ≤ χ.ker} ≃ ((G ⧸ I) →* Multiplicative QZ) :=
    { toFun := fun χ ↦ QuotientGroup.lift I χ.1 χ.2
      invFun := fun ψ ↦ ⟨ψ.comp (QuotientGroup.mk' I), fun x hx ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff x).2 hx, map_one]⟩
      left_inv := fun χ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
      right_inv := fun ψ ↦ MonoidHom.ext fun x ↦ by
        induction x using QuotientGroup.induction_on with
        | H a => rfl }
  let ι : (D ⧸ I.subgroupOf D) →* (G ⧸ I) :=
    QuotientGroup.lift (I.subgroupOf D) ((QuotientGroup.mk' I).comp D.subtype)
      (fun x hx ↦ by
        change QuotientGroup.mk (s := I) (x : G) = 1
        exact (QuotientGroup.eq_one_iff (x : G)).2 hx)
  have hι_inj : Function.Injective ι := by
    refine (injective_iff_map_eq_one ι).2 fun x hx ↦ ?_
    induction x using QuotientGroup.induction_on with
    | H d =>
      change QuotientGroup.mk (s := I) (d : G) = 1 at hx
      exact (QuotientGroup.eq_one_iff d).2 ((QuotientGroup.eq_one_iff (d : G)).1 hx)
  let res : ((G ⧸ I) →* Multiplicative QZ) →* ((D ⧸ I.subgroupOf D) →* Multiplicative QZ) :=
    { toFun := fun ψ ↦ ψ.comp ι
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hres_surj : Function.Surjective res := by
    intro η
    let eRange : (D ⧸ I.subgroupOf D) ≃* ι.range := MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b h ↦ hι_inj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
    obtain ⟨ψ, hψ⟩ := restrict_hom_mulQZ_surjective ι.range (η.comp eRange.symm.toMonoidHom)
    refine ⟨ψ, MonoidHom.ext fun x ↦ ?_⟩
    have h1 := DFunLike.congr_fun hψ (eRange x)
    change ψ (ι.range.subtype (eRange x)) = η (eRange.symm (eRange x)) at h1
    rw [eRange.symm_apply_apply] at h1
    exact h1
  have hker_card : Fintype.card res.ker = g := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup res.ker
    simp only [Nat.card_eq_fintype_card] at hmul
    rw [Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).toEquiv,
      card_hom_mulQZ (G ⧸ I), card_hom_mulQZ (D ⧸ I.subgroupOf D)] at hmul
    have htower : Fintype.card (G ⧸ I) = Fintype.card (D ⧸ I.subgroupOf D) * g := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup I
      have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (I.subgroupOf D)
      have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
      simp only [Nat.card_eq_fintype_card] at h1 h2 h3
      have hI_eq : Fintype.card (I.subgroupOf D) = Fintype.card I :=
        Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, hID x.2⟩, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hI_eq] at h2
      have h4 : Fintype.card (G ⧸ I) * Fintype.card I =
          (Fintype.card (D ⧸ I.subgroupOf D) * g) * Fintype.card I := by
        calc Fintype.card (G ⧸ I) * Fintype.card I
            = Fintype.card G := h1.symm
          _ = g * Fintype.card D := h3
          _ = g * (Fintype.card (D ⧸ I.subgroupOf D) * Fintype.card I) := by rw [h2]
          _ = (Fintype.card (D ⧸ I.subgroupOf D) * g) * Fintype.card I := by ring
      exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h4
    rw [htower] at hmul
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hmul.symm
  let eTop : (D ⧸ I.subgroupOf D) ≃* Subgroup.zpowers φbar :=
    Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hgen.symm)
  let eDual : ((D ⧸ I.subgroupOf D) →* Multiplicative QZ) ≃ Fin f :=
    { toFun := fun η ↦ (zpowersHomEquivFin φbar (η.comp eTop.symm.toMonoidHom)).cast hord
      invFun := fun k ↦ ((zpowersHomEquivFin φbar).symm (k.cast hord.symm)).comp eTop.toMonoidHom
      left_inv := fun η ↦ MonoidHom.ext fun x ↦ by
        change ((zpowersHomEquivFin φbar).symm
          (zpowersHomEquivFin φbar (η.comp eTop.symm.toMonoidHom))) (eTop x) = η x
        rw [(zpowersHomEquivFin φbar).symm_apply_apply]
        change η (eTop.symm (eTop x)) = η x
        rw [eTop.symm_apply_apply]
      right_inv := fun k ↦ by
        ext
        have hcomp : (((zpowersHomEquivFin φbar).symm (k.cast hord.symm)).comp eTop.toMonoidHom).comp
            eTop.symm.toMonoidHom = (zpowersHomEquivFin φbar).symm (k.cast hord.symm) :=
          MonoidHom.ext fun y ↦ by
            change ((zpowersHomEquivFin φbar).symm (k.cast hord.symm)) (eTop (eTop.symm y)) = _
            rw [eTop.apply_symm_apply]
        change ((zpowersHomEquivFin φbar
          ((((zpowersHomEquivFin φbar).symm (k.cast hord.symm)).comp eTop.toMonoidHom).comp
            eTop.symm.toMonoidHom)).1) = k.1
        rw [hcomp, (zpowersHomEquivFin φbar).apply_symm_apply]
        rfl }
  refine ⟨fun χ ↦ eDual (res (liftEquiv χ)), fun χ ↦ ?_, fun k ↦ ?_⟩
  · set η := res (liftEquiv χ)
    have hη_eq := zpowersHomEquivFin_spec φbar (η.comp eTop.symm.toMonoidHom)
    have h_etop : eTop.symm ⟨φbar, Subgroup.mem_zpowers φbar⟩ = φbar := rfl
    change η (eTop.symm ⟨φbar, Subgroup.mem_zpowers φbar⟩) = _ at hη_eq
    rw [h_etop] at hη_eq
    have hval : χ.1 φ = η φbar := rfl
    rw [hval, hη_eq, qzToComplex_ofAdd_mk]
    congr 1
    simp only [eDual, Equiv.coe_fn_mk, Fin.val_cast, hord, Rat.cast_div, Rat.cast_natCast]
    rfl
  · set η := eDual.symm k
    obtain ⟨ψ₀, hψ₀⟩ := hres_surj η
    have hfib : (Finset.univ.filter (fun χ : {χ : G →* Multiplicative QZ // I ≤ χ.ker} ↦
        eDual (res (liftEquiv χ)) = k)).card = Fintype.card res.ker := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun χ ↦ ⟨liftEquiv χ.1 * ψ₀⁻¹, by
            have hk' : res (liftEquiv χ.1) = η := by
              have h1 := (Finset.mem_filter.1 χ.2).2
              exact eDual.injective (h1.trans (eDual.apply_symm_apply k).symm)
            rw [MonoidHom.mem_ker, map_mul, map_inv, hk', hψ₀, mul_inv_cancel]⟩
          invFun := fun u ↦ ⟨liftEquiv.symm (u.1 * ψ₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            rw [liftEquiv.apply_symm_apply, map_mul, MonoidHom.mem_ker.1 u.2, one_mul, hψ₀,
              eDual.apply_symm_apply]⟩⟩
          left_inv := fun χ ↦ by ext x; simp
          right_inv := fun u ↦ by ext x; simp }
    rw [hfib, hker_card]

/-- **Finite abelian subgroup character product (exact polynomial/smoothing identity for ALL `z : ℂ`):**
Let `G` be a finite abelian group, `I ≤ D ≤ G` subgroups such that `D ⧸ I` is generated by the class
of `φ ∈ D` of order `f = Fintype.card (D ⧸ I.subgroupOf D)`, and `g = Fintype.card (G ⧸ D)`. Then
for EVERY `z : ℂ`:
`∏ χ : G →* Multiplicative QZ, (if I ≤ χ.ker then 1 - qzToComplex (χ φ) * z else 1) = (1 - z ^ f) ^ g`. -/
theorem prod_sub_qzToComplex_of_subgroup {G : Type*} [CommGroup G] [Fintype G]
    (I D : Subgroup G) (hID : I ≤ D) {φ : G} (hφD : φ ∈ D)
    (hgen : Subgroup.zpowers (QuotientGroup.mk (s := I.subgroupOf D) ⟨φ, hφD⟩) = ⊤) (z : ℂ) :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    let f : ℕ := Fintype.card (D ⧸ I.subgroupOf D)
    let g : ℕ := Fintype.card (G ⧸ D)
    ∏ χ : G →* Multiplicative QZ,
      (if I ≤ χ.ker then (1 - (qzToComplex (χ φ) : ℂ) * z) else 1) =
        (1 - z ^ f) ^ g := by
  classical
  intro _ f g
  obtain ⟨evalFin, hπ_val, hπ_fib⟩ := exists_hom_mulQZ_subgroup_eval I D hID hφD hgen
  rw [← Finset.prod_filter (p := fun χ : G →* Multiplicative QZ ↦ I ≤ χ.ker)]
  have hsub : (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ I ≤ χ.ker),
      (1 - (qzToComplex (χ φ) : ℂ) * z)) =
      ∏ χ : {χ : G →* Multiplicative QZ // I ≤ χ.ker}, (1 - (qzToComplex (χ.1 φ) : ℂ) * z) := by
    refine Finset.prod_bij (fun χ hχ ↦ ⟨χ, (Finset.mem_filter.1 hχ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun χ _ ↦ ⟨χ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, χ.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]
  rw [← Finset.prod_fiberwise_of_maps_to (g := evalFin) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have h1 : (∏ k : Fin (Fintype.card (D ⧸ I.subgroupOf D)),
      ∏ χ ∈ Finset.univ.filter (fun χ ↦ evalFin χ = k), (1 - (qzToComplex (χ.1 φ) : ℂ) * z)) =
      ∏ k : Fin (Fintype.card (D ⧸ I.subgroupOf D)),
        (1 - Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / Fintype.card (D ⧸ I.subgroupOf D) : ℂ)) * z) ^
          Fintype.card (G ⧸ D) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hc : ∀ χ ∈ Finset.univ.filter (fun χ ↦ evalFin χ = k),
        (1 - (qzToComplex (χ.1 φ) : ℂ) * z) =
          1 - Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℚ) / Fintype.card (D ⧸ I.subgroupOf D) : ℂ)) * z := by
      intro χ hχ
      rw [hπ_val χ, (Finset.mem_filter.1 hχ).2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, hπ_fib k]
  rw [h1, Finset.prod_pow, prod_one_sub_exp_mul _ Fintype.card_pos z]

/-- **Finite abelian subgroup `Complex.log` sum for `‖z‖ < 1` (zero branch-cut ambiguity):**
Let `G` be a finite abelian group, `I ≤ D ≤ G` subgroups with `D ⧸ I` generated by `φ ∈ D` of order
`f = Fintype.card (D ⧸ I.subgroupOf D)`, and `g = Fintype.card (G ⧸ D)`. Then for every `‖z‖ < 1`:
`∑ χ : G →* Multiplicative QZ, (if I ≤ χ.ker then log (1 + -(qzToComplex (χ φ) * z)) else 0) = g * log (1 + -(z ^ f))`. -/
theorem sum_log_sub_qzToComplex_of_subgroup {G : Type*} [CommGroup G] [Fintype G]
    (I D : Subgroup G) (hID : I ≤ D) {φ : G} (hφD : φ ∈ D)
    (hgen : Subgroup.zpowers (QuotientGroup.mk (s := I.subgroupOf D) ⟨φ, hφD⟩) = ⊤)
    {z : ℂ} (hz : ‖z‖ < 1) :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    let f : ℕ := Fintype.card (D ⧸ I.subgroupOf D)
    let g : ℕ := Fintype.card (G ⧸ D)
    ∑ χ : G →* Multiplicative QZ,
      (if I ≤ χ.ker then Complex.log (1 + -((qzToComplex (χ φ) : ℂ) * z)) else 0) =
        (g : ℂ) * Complex.log (1 + -(z ^ f)) := by
  classical
  intro _ f g
  obtain ⟨evalFin, hπ_val, hπ_fib⟩ := exists_hom_mulQZ_subgroup_eval I D hID hφD hgen
  rw [← Finset.sum_filter (p := fun χ : G →* Multiplicative QZ ↦ I ≤ χ.ker)]
  have hsub : (∑ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ I ≤ χ.ker),
      Complex.log (1 + -((qzToComplex (χ φ) : ℂ) * z))) =
      ∑ χ : {χ : G →* Multiplicative QZ // I ≤ χ.ker},
        Complex.log (1 + -((qzToComplex (χ.1 φ) : ℂ) * z)) := by
    refine Finset.sum_bij (fun χ hχ ↦ ⟨χ, (Finset.mem_filter.1 hχ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun χ _ ↦ ⟨χ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, χ.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]
  rw [← Finset.sum_fiberwise_of_maps_to (g := evalFin) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have h1 : (∑ k : Fin (Fintype.card (D ⧸ I.subgroupOf D)),
      ∑ χ ∈ Finset.univ.filter (fun χ ↦ evalFin χ = k),
        Complex.log (1 + -((qzToComplex (χ.1 φ) : ℂ) * z))) =
      ∑ k : Fin (Fintype.card (D ⧸ I.subgroupOf D)),
        (Fintype.card (G ⧸ D) : ℂ) *
          Complex.log (1 + -(Complex.exp (2 * Real.pi * Complex.I *
            ((k.1 : ℚ) / Fintype.card (D ⧸ I.subgroupOf D) : ℂ)) * z)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : ∀ χ ∈ Finset.univ.filter (fun χ ↦ evalFin χ = k),
        Complex.log (1 + -((qzToComplex (χ.1 φ) : ℂ) * z)) =
          Complex.log (1 + -(Complex.exp (2 * Real.pi * Complex.I *
            ((k.1 : ℚ) / Fintype.card (D ⧸ I.subgroupOf D) : ℂ)) * z)) := by
      intro χ hχ
      rw [hπ_val χ, (Finset.mem_filter.1 hχ).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hπ_fib k]
  rw [h1, ← Finset.mul_sum, sum_log_one_add_neg_exp_mul _ Fintype.card_pos hz]

/-- **Unramified odd-character smoothing product identity (for H5.4 / DK Lemma 2.1 (22)–(23)):**
for any finite abelian group `G`, involution `c ∈ G`, element `φ ∈ G` (an unramified Frobenius) of
order `f` in `G` and order `f⁺` in `G ⧸ ⟨c⟩`, with `g = [G : ⟨φ⟩]` and
`g⁺ = [G ⧸ ⟨c⟩ : ⟨φ̄⟩]`:
`(∏ χ with χ c ≠ 1, (1 - qzToComplex (χ φ) * z)) * (1 - z ^ f⁺) ^ g⁺ = (1 - z ^ f) ^ g`. -/
theorem prod_odd_sub_qzToComplex_mul_even {G : Type*} [CommGroup G] [Fintype G]
    (c φ : G) (z : ℂ) :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    let C : Subgroup G := Subgroup.zpowers c
    let φbar : G ⧸ C := QuotientGroup.mk φ
    let f : ℕ := orderOf φ
    let g : ℕ := Fintype.card (G ⧸ Subgroup.zpowers φ)
    let fPlus : ℕ := orderOf φbar
    let gPlus : ℕ := Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar)
    (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1),
        (1 - (qzToComplex (χ φ) : ℂ) * z)) * (1 - z ^ fPlus) ^ gPlus =
      (1 - z ^ f) ^ g := by
  classical
  intro _ C φbar f g fPlus gPlus
  let _ : Fintype ((G ⧸ C) →* Multiplicative QZ) := Fintype.ofFinite _
  have hfull := prod_sub_qzToComplex_of_subgroup (G := G) ⊥ (Subgroup.zpowers φ) bot_le
    (Subgroup.mem_zpowers φ) (by
      ext x
      simp only [Subgroup.mem_top, iff_true]
      induction x using QuotientGroup.induction_on with
      | H d =>
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 d.2
        refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
        change (QuotientGroup.mk' ((⊥ : Subgroup G).subgroupOf (Subgroup.zpowers φ))
          ⟨φ, Subgroup.mem_zpowers φ⟩) ^ n = _
        rw [← map_zpow]
        exact congrArg (QuotientGroup.mk' _) (Subtype.ext (by simpa using hn))) z
  have hcard_f : Fintype.card (Subgroup.zpowers φ ⧸ (⊥ : Subgroup G).subgroupOf (Subgroup.zpowers φ)) =
      orderOf φ := by
    have hbot : (⊥ : Subgroup G).subgroupOf (Subgroup.zpowers φ) = ⊥ := by
      ext x; simp
    rw [Fintype.card_congr ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).toEquiv,
      Fintype.card_zpowers]
  rw [hcard_f] at hfull
  have hfull' : (∏ χ : G →* Multiplicative QZ, (1 - (qzToComplex (χ φ) : ℂ) * z)) =
      (1 - z ^ f) ^ g := by
    simpa only [bot_le, ite_true] using hfull
  have heven := prod_sub_qzToComplex_of_subgroup (G := G ⧸ C) ⊥ (Subgroup.zpowers φbar) bot_le
    (Subgroup.mem_zpowers φbar) (by
      ext x
      simp only [Subgroup.mem_top, iff_true]
      induction x using QuotientGroup.induction_on with
      | H d =>
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 d.2
        refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
        change (QuotientGroup.mk' ((⊥ : Subgroup (G ⧸ C)).subgroupOf (Subgroup.zpowers φbar))
          ⟨φbar, Subgroup.mem_zpowers φbar⟩) ^ n = _
        rw [← map_zpow]
        exact congrArg (QuotientGroup.mk' _) (Subtype.ext (by simpa using hn))) z
  have hcard_fPlus :
      Fintype.card (Subgroup.zpowers φbar ⧸ (⊥ : Subgroup (G ⧸ C)).subgroupOf (Subgroup.zpowers φbar)) =
        orderOf φbar := by
    have hbot : (⊥ : Subgroup (G ⧸ C)).subgroupOf (Subgroup.zpowers φbar) = ⊥ := by
      ext x; simp
    rw [Fintype.card_congr ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).toEquiv,
      Fintype.card_zpowers]
  rw [hcard_fPlus] at heven
  have heven' : (∏ ψ : (G ⧸ C) →* Multiplicative QZ, (1 - (qzToComplex (ψ φbar) : ℂ) * z)) =
      (1 - z ^ fPlus) ^ gPlus := by
    simpa only [bot_le, ite_true] using heven
  have hfilter_even :
      (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c = 1),
          (1 - (qzToComplex (χ φ) : ℂ) * z)) =
        ∏ ψ : (G ⧸ C) →* Multiplicative QZ, (1 - (qzToComplex (ψ φbar) : ℂ) * z) := by
    refine Finset.prod_bij
      (fun χ hχ ↦ QuotientGroup.lift C χ (fun x hx ↦ by
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        rw [MonoidHom.mem_ker, map_zpow, (Finset.mem_filter.1 hχ).2, one_zpow]))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun χ₁ _ χ₂ _ h ↦ MonoidHom.ext fun x ↦ DFunLike.congr_fun h (QuotientGroup.mk x))
      (fun ψ _ ↦ ⟨ψ.comp (QuotientGroup.mk' C),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff c).2 (Subgroup.mem_zpowers c), map_one]⟩,
        MonoidHom.ext fun x ↦ by
          induction x using QuotientGroup.induction_on with
          | H a => rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hfull', ← heven', ← hfilter_even]
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset (G →* Multiplicative QZ)))
    (p := fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1)
    (f := fun χ ↦ 1 - (qzToComplex (χ φ) : ℂ) * z)
  have hnot : Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ ¬ (χ c ≠ 1)) =
      Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c = 1) := by
    ext χ; simp
  rw [hnot] at hsplit
  exact hsplit

private lemma involution_order_index_cases {G : Type*} [CommGroup G] [Fintype G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (φ : G) :
    let C : Subgroup G := Subgroup.zpowers c
    let φbar : G ⧸ C := QuotientGroup.mk φ
    (c ∉ Subgroup.zpowers φ →
      orderOf φ = orderOf φbar ∧
      Fintype.card (G ⧸ Subgroup.zpowers φ) =
        2 * Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar)) ∧
    (c ∈ Subgroup.zpowers φ →
      orderOf φ = 2 * orderOf φbar ∧
      Fintype.card (G ⧸ Subgroup.zpowers φ) =
        Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar)) := by
  intro C φbar
  have hord_c : orderOf c = 2 := by
    have hdvd : orderOf c ∣ 2 := orderOf_dvd_iff_pow_eq_one.2 (by simpa [sq] using hc2)
    have hne1 : orderOf c ≠ 1 := fun h1 ↦ hc1 (orderOf_eq_one_iff.1 h1)
    have hpos : 0 < orderOf c := orderOf_pos c
    have hle : orderOf c ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hcard_C : Fintype.card C = 2 := by rw [Fintype.card_zpowers, hord_c]
  have hC_elems : ∀ x ∈ C, x = 1 ∨ x = c := by
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have hpow : c ^ (2 : ℤ) = 1 := by simpa [sq] using hc2
    have hrem : c ^ n = c ^ (n % 2) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod n 2]
      rw [zpow_add, zpow_mul, hpow, one_zpow, one_mul]
    rw [hrem]
    have h0 : 0 ≤ n % 2 := Int.emod_nonneg n (by norm_num)
    have h2 : n % 2 < 2 := Int.emod_lt_of_pos n (by norm_num)
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  let pMap : Subgroup.zpowers φ →* Subgroup.zpowers φbar :=
    ((QuotientGroup.mk' C).comp (Subgroup.zpowers φ).subtype).codRestrict (Subgroup.zpowers φbar)
      (fun x ↦ by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 x.2
        refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
        change QuotientGroup.mk φ ^ n = QuotientGroup.mk x.1
        rw [← QuotientGroup.mk_zpow, hn])
  have hpMap_surj : Function.Surjective pMap := by
    rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    refine ⟨⟨φ ^ n, Subgroup.mem_zpowers_iff.2 ⟨n, rfl⟩⟩, Subtype.ext ?_⟩
    change QuotientGroup.mk' C (φ ^ n) = (QuotientGroup.mk' C φ) ^ n
    exact map_zpow (QuotientGroup.mk' C) φ n
  have hcard_pMap : Fintype.card (Subgroup.zpowers φ) =
      Fintype.card (Subgroup.zpowers φbar) * Fintype.card pMap.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup pMap.ker
    simp only [Nat.card_eq_fintype_card] at h1
    rw [Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective pMap hpMap_surj).toEquiv] at h1
    exact h1
  have hlag_all : orderOf φ * Fintype.card (G ⧸ Subgroup.zpowers φ) =
      2 * (orderOf φbar * Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar)) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers φ)
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers φbar)
    simp only [Nat.card_eq_fintype_card, Fintype.card_zpowers, hcard_C] at h1 h2 h3
    nlinarith
  constructor
  · intro hnot
    have hker_triv : pMap.ker = ⊥ := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_bot, Subtype.ext_iff, OneMemClass.coe_one]
      constructor
      · intro h1
        have hxC : x ∈ C := (QuotientGroup.eq_one_iff x).1 h1
        rcases hC_elems x hxC with rfl | rfl
        · rfl
        · exact absurd hx hnot
      · rintro rfl
        exact congrArg Subtype.val (map_one pMap)
    have hker_card : Fintype.card pMap.ker = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨1, pMap.ker.one_mem⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (Subgroup.mem_bot.1 (hker_triv ▸ hy))⟩
    rw [hker_card, mul_one, Fintype.card_zpowers, Fintype.card_zpowers] at hcard_pMap
    refine ⟨hcard_pMap, ?_⟩
    rw [hcard_pMap] at hlag_all
    have hpos : 0 < orderOf φbar := orderOf_pos φbar
    nlinarith
  · intro hmem
    have hker_card : Fintype.card pMap.ker = 2 := by
      rw [← hcard_C]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).1 (congrArg Subtype.val x.2)⟩
          invFun := fun y ↦ ⟨⟨y.1, by
              rcases hC_elems y.1 y.2 with hy | hy
              · rw [hy]; exact (Subgroup.zpowers φ).one_mem
              · rw [hy]; exact hmem⟩,
            Subtype.ext ((QuotientGroup.eq_one_iff y.1).2 y.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hker_card, Fintype.card_zpowers, Fintype.card_zpowers, mul_comm] at hcard_pMap
    refine ⟨hcard_pMap, ?_⟩
    rw [hcard_pMap] at hlag_all
    have hpos : 0 < orderOf φbar := orderOf_pos φbar
    nlinarith

/-- **Split involution odd-character smoothing product (exact for ALL `z : ℂ`):**
if `c ∈ G` is an involution (`c * c = 1`, `c ≠ 1`) and `c ∉ ⟨φ⟩` (the unramified prime splits in
`H / H⁺`), then `∏_{ψ odd} (1 - qzToComplex (ψ φ) * z) = (1 - z ^ f⁺) ^ g⁺`.
Next consumer: `New.BrumerStark.smoothed_odd_L_zero_prod_eq` (Brumer–Stark node `H5.4`). -/
theorem prod_odd_sub_qzToComplex_of_not_mem_zpowers {G : Type*} [CommGroup G] [Fintype G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) {φ : G} (hnot : c ∉ Subgroup.zpowers φ) (z : ℂ) :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    let C : Subgroup G := Subgroup.zpowers c
    let φbar : G ⧸ C := QuotientGroup.mk φ
    let fPlus : ℕ := orderOf φbar
    let gPlus : ℕ := Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar)
    (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1),
        (1 - (qzToComplex (χ φ) : ℂ) * z)) =
      (1 - z ^ fPlus) ^ gPlus := by
  intro _ C φbar fPlus gPlus
  obtain ⟨hf_eq, hg_eq⟩ := (involution_order_index_cases hc2 hc1 φ).1 hnot
  let P : Polynomial ℂ :=
    ∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1),
      (1 - Polynomial.C (qzToComplex (χ φ) : ℂ) * Polynomial.X)
  let Q : Polynomial ℂ := (1 - Polynomial.X ^ fPlus) ^ gPlus
  have hev := polynomial_eval_eq_of_eq_on_unitBall P Q (fun u hu ↦ by
    have hmul := prod_odd_sub_qzToComplex_mul_even c φ u
    dsimp only at hmul
    rw [hf_eq, hg_eq, two_mul, pow_add] at hmul
    have hne : (1 - u ^ fPlus) ^ gPlus ≠ 0 := by
      refine pow_ne_zero _ fun h0 ↦ ?_
      have h1 : u ^ fPlus = 1 := by linear_combination -h0
      have h2 := congrArg norm h1
      rw [norm_pow, norm_one] at h2
      exact (pow_lt_one₀ (norm_nonneg u) hu (orderOf_pos φbar).ne').ne h2
    have hcan := mul_right_cancel₀ hne hmul
    simpa [P, Q, Polynomial.eval_prod] using hcan) z
  simpa [P, Q, Polynomial.eval_prod] using hev

/-- **Inert/non-split involution odd-character smoothing product (exact for ALL `z : ℂ`):**
if `c ∈ G` is an involution (`c * c = 1`, `c ≠ 1`) and `c ∈ ⟨φ⟩` (the unramified prime does not
split in `H / H⁺`, i.e. `v ∈ Σ_c`), then
`∏_{ψ odd} (1 - qzToComplex (ψ φ) * z) = (1 + z ^ f⁺) ^ g⁺`.
Next consumer: `New.BrumerStark.smoothed_odd_L_zero_prod_eq` and `New.BrumerStark.DyadicCounting`
(Brumer–Stark node `H5.4` & DKSW Lemma 2.12). -/
theorem prod_odd_sub_qzToComplex_of_mem_zpowers {G : Type*} [CommGroup G] [Fintype G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) {φ : G} (hmem : c ∈ Subgroup.zpowers φ) (z : ℂ) :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    let C : Subgroup G := Subgroup.zpowers c
    let φbar : G ⧸ C := QuotientGroup.mk φ
    let fPlus : ℕ := orderOf φbar
    let gPlus : ℕ := Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar)
    (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1),
        (1 - (qzToComplex (χ φ) : ℂ) * z)) =
      (1 + z ^ fPlus) ^ gPlus := by
  intro _ C φbar fPlus gPlus
  obtain ⟨hf_eq, hg_eq⟩ := (involution_order_index_cases hc2 hc1 φ).2 hmem
  let P : Polynomial ℂ :=
    ∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1),
      (1 - Polynomial.C (qzToComplex (χ φ) : ℂ) * Polynomial.X)
  let Q : Polynomial ℂ := (1 + Polynomial.X ^ fPlus) ^ gPlus
  have hev := polynomial_eval_eq_of_eq_on_unitBall P Q (fun u hu ↦ by
    have hmul := prod_odd_sub_qzToComplex_mul_even c φ u
    dsimp only at hmul
    rw [hf_eq, hg_eq] at hmul
    have hfac : (1 - u ^ (2 * fPlus)) ^ gPlus = (1 + u ^ fPlus) ^ gPlus * (1 - u ^ fPlus) ^ gPlus := by
      rw [← mul_pow]
      congr 1
      rw [mul_comm 2 fPlus, pow_mul]
      ring
    rw [hfac] at hmul
    have hne : (1 - u ^ fPlus) ^ gPlus ≠ 0 := by
      refine pow_ne_zero _ fun h0 ↦ ?_
      have h1 : u ^ fPlus = 1 := by linear_combination -h0
      have h2 := congrArg norm h1
      rw [norm_pow, norm_one] at h2
      exact (pow_lt_one₀ (norm_nonneg u) hu (orderOf_pos φbar).ne').ne h2
    have hcan := mul_right_cancel₀ hne hmul
    simpa [P, Q, Polynomial.eval_prod] using hcan) z
  simpa [P, Q, Polynomial.eval_prod] using hev

/-- **Inert/non-split Euler-factor depletion at `z = 1` (`Σ_c` power of `2` for DKSW Lemma 2.12):**
if `c ∈ G` is an involution (`c * c = 1`, `c ≠ 1`) and `c ∈ ⟨φ⟩`, then
`∏_{ψ odd} (1 - qzToComplex (ψ φ)) = (2 : ℂ) ^ g⁺`.
Next consumer: `New.BrumerStark.DyadicCounting` / dyadic `H5`. -/
theorem prod_odd_one_sub_qzToComplex_of_mem_zpowers {G : Type*} [CommGroup G] [Fintype G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) {φ : G} (hmem : c ∈ Subgroup.zpowers φ) :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    let C : Subgroup G := Subgroup.zpowers c
    let φbar : G ⧸ C := QuotientGroup.mk φ
    let gPlus : ℕ := Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar)
    (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1),
        (1 - (qzToComplex (χ φ) : ℂ))) =
      (2 : ℂ) ^ gPlus := by
  intro _ C φbar gPlus
  have h := prod_odd_sub_qzToComplex_of_mem_zpowers hc2 hc1 hmem 1
  simpa [one_add_one_eq_two] using h

/-- **Split involution nonvanishing Euler-factor depletion at `z = 1` (DK §5.2):**
if `c ∈ G` is an involution (`c * c = 1`, `c ≠ 1`) and `c ∉ ⟨φ⟩`, then excluding the trivial-zero
odd characters `χ φ = 1` leaves
`∏_{χ odd, χ φ ≠ 1} (1 - qzToComplex (χ φ)) = (orderOf φ : ℂ) ^ g⁺`.
Next consumer: `New.prod_odd_nonvanishing_depletion_eq_of_notMem_decomp` (Brumer–Stark node `H5`). -/
theorem prod_odd_one_sub_qzToComplex_of_not_mem_zpowers {G : Type*} [CommGroup G] [Fintype G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) {φ : G} (hnot : c ∉ Subgroup.zpowers φ) :
    let _ : Fintype (G →* Multiplicative QZ) := Fintype.ofFinite _
    let C : Subgroup G := Subgroup.zpowers c
    let φbar : G ⧸ C := QuotientGroup.mk φ
    let gPlus : ℕ := Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar)
    (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1 ∧ χ φ ≠ 1),
        (1 - (qzToComplex (χ φ) : ℂ))) =
      ((orderOf φ : ℕ) : ℂ) ^ gPlus := by
  intro _ C φbar gPlus
  obtain ⟨hf_eq, hg_eq⟩ := (involution_order_index_cases hc2 hc1 φ).1 hnot
  -- Count `{χ odd | χ φ = 1} = gPlus`.
  let D : Subgroup G := Subgroup.zpowers φ
  let : Fintype (G ⧸ D) := Fintype.ofFinite _
  let : Fintype ((G ⧸ D) →* Multiplicative QZ) := Fintype.ofFinite _
  let cD : G ⧸ D := QuotientGroup.mk c
  have hcard_eq_one : (Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1 ∧ χ φ = 1)).card =
      gPlus := by
    have hbij_D : (Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1 ∧ χ φ = 1)).card =
        (Finset.univ.filter (fun χbar : (G ⧸ D) →* Multiplicative QZ ↦ χbar cD ≠ 1)).card := by
      refine (Finset.card_bij (fun χbar _ ↦ χbar.comp (QuotientGroup.mk' D)) ?_ ?_ ?_).symm
      · intro χbar hχbar
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hχbar).2, ?_⟩
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff φ).2 (Subgroup.mem_zpowers φ), map_one]
      · intro χ₁ _ χ₂ _ heq
        refine MonoidHom.ext fun x ↦ ?_
        induction x using QuotientGroup.induction_on with
        | H g => exact DFunLike.congr_fun heq g
      · intro χ hχ
        obtain ⟨hχc, hχφ⟩ := (Finset.mem_filter.1 hχ).2
        have hD_ker : D ≤ χ.ker := Subgroup.zpowers_le.2 hχφ
        refine ⟨QuotientGroup.lift D χ hD_ker, Finset.mem_filter.2 ⟨Finset.mem_univ _, hχc⟩, ?_⟩
        ext g; rfl
    have hbij_even : (Finset.univ.filter (fun χbar : (G ⧸ D) →* Multiplicative QZ ↦ χbar cD = 1)).card =
        gPlus := by
      let : Fintype ((G ⧸ D) ⧸ Subgroup.zpowers cD) := Fintype.ofFinite _
      let : Fintype (((G ⧸ D) ⧸ Subgroup.zpowers cD) →* Multiplicative QZ) := Fintype.ofFinite _
      have hcard_hom : (Finset.univ.filter (fun χbar : (G ⧸ D) →* Multiplicative QZ ↦ χbar cD = 1)).card =
          Fintype.card (((G ⧸ D) ⧸ Subgroup.zpowers cD) →* Multiplicative QZ) := by
        rw [← Finset.card_univ]
        refine (Finset.card_bij (fun ψ _ ↦ ψ.comp (QuotientGroup.mk' (Subgroup.zpowers cD))) ?_ ?_ ?_).symm
        · intro ψ _
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff cD).2 (Subgroup.mem_zpowers cD), map_one]
        · intro ψ₁ _ ψ₂ _ heq
          refine MonoidHom.ext fun x ↦ ?_
          induction x using QuotientGroup.induction_on with
          | H y => exact DFunLike.congr_fun heq y
        · intro χbar hχbar
          have hle : Subgroup.zpowers cD ≤ χbar.ker :=
            Subgroup.zpowers_le.2 (Finset.mem_filter.1 hχbar).2
          exact ⟨QuotientGroup.lift _ χbar hle, Finset.mem_univ _, by ext y; rfl⟩
      rw [hcard_hom, card_hom_mulQZ]
      -- Both quotients equal `G ⧸ (D ⊔ C)`.
      let p1 : G →* (G ⧸ D) ⧸ Subgroup.zpowers cD :=
        (QuotientGroup.mk' (Subgroup.zpowers cD)).comp (QuotientGroup.mk' D)
      have hp1_surj : Function.Surjective p1 :=
        (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective D)
      have hp1_ker : p1.ker = D ⊔ C := by
        ext g
        change QuotientGroup.mk (s := Subgroup.zpowers cD) (QuotientGroup.mk g) = 1 ↔ g ∈ D ⊔ C
        rw [QuotientGroup.eq_one_iff]
        constructor
        · intro hg
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hg
          have h1 : (c ^ n)⁻¹ * g ∈ D := by
            rw [← QuotientGroup.mk_zpow] at hn
            exact (QuotientGroup.eq).1 hn
          have h2 : g = c ^ n * ((c ^ n)⁻¹ * g) := by group
          rw [h2]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers c n))
            (Subgroup.mem_sup_left h1)
        · intro hg
          rw [Subgroup.mem_sup] at hg
          obtain ⟨d, hd, x, hx, rfl⟩ := hg
          obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
          have hmk : QuotientGroup.mk (s := D) (d * c ^ n) = cD ^ n := by
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff d).2 hd, one_mul, QuotientGroup.mk_zpow]
          rw [hmk]
          exact Subgroup.zpow_mem_zpowers cD n
      let p2 : G →* (G ⧸ C) ⧸ Subgroup.zpowers φbar :=
        (QuotientGroup.mk' (Subgroup.zpowers φbar)).comp (QuotientGroup.mk' C)
      have hp2_surj : Function.Surjective p2 :=
        (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective C)
      have hp2_ker : p2.ker = D ⊔ C := by
        ext g
        change QuotientGroup.mk (s := Subgroup.zpowers φbar) (QuotientGroup.mk g) = 1 ↔ g ∈ D ⊔ C
        rw [QuotientGroup.eq_one_iff]
        constructor
        · intro hg
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hg
          have h1 : (φ ^ n)⁻¹ * g ∈ C := by
            rw [← QuotientGroup.mk_zpow] at hn
            exact (QuotientGroup.eq).1 hn
          have h2 : g = φ ^ n * ((φ ^ n)⁻¹ * g) := by group
          rw [h2]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers φ n))
            (Subgroup.mem_sup_right h1)
        · intro hg
          rw [Subgroup.mem_sup] at hg
          obtain ⟨x, hx, y, hy, rfl⟩ := hg
          obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
          have hmk : QuotientGroup.mk (s := C) (φ ^ n * y) = φbar ^ n := by
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y).2 hy, mul_one, QuotientGroup.mk_zpow]
          rw [hmk]
          exact Subgroup.zpow_mem_zpowers φbar n
      have he1 : Fintype.card ((G ⧸ D) ⧸ Subgroup.zpowers cD) = Fintype.card (G ⧸ (D ⊔ C)) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hp1_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective p1 hp1_surj)).toEquiv).symm
      have he2 : Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar) = Fintype.card (G ⧸ (D ⊔ C)) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hp2_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective p2 hp2_surj)).toEquiv).symm
      exact he1.trans he2.symm
    have hsum : (Finset.univ.filter (fun χbar : (G ⧸ D) →* Multiplicative QZ ↦ χbar cD = 1)).card +
        (Finset.univ.filter (fun χbar : (G ⧸ D) →* Multiplicative QZ ↦ χbar cD ≠ 1)).card =
        (Finset.univ : Finset ((G ⧸ D) →* Multiplicative QZ)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1)]
      congr 1
      ext χbar; simp [em]
    rw [hbij_even, Finset.card_univ, card_hom_mulQZ] at hsum
    have hcard_GD : Fintype.card (G ⧸ D) = 2 * gPlus := by convert hg_eq
    rw [hbij_D]
    omega
  -- Compare polynomials on `‖u‖ < 1` and evaluate at `u = 1`.
  let P : Polynomial ℂ :=
    ∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1 ∧ χ φ ≠ 1),
      (1 - Polynomial.C (qzToComplex (χ φ) : ℂ) * Polynomial.X)
  let Q : Polynomial ℂ := (∑ k ∈ Finset.range (orderOf φ), Polynomial.X ^ k) ^ gPlus
  have hev := polynomial_eval_eq_of_eq_on_unitBall P Q (fun u hu ↦ by
    have hsplit : (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1),
        (1 - (qzToComplex (χ φ) : ℂ) * u)) =
        (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1 ∧ χ φ = 1),
          (1 - (qzToComplex (χ φ) : ℂ) * u)) *
        (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1 ∧ χ φ ≠ 1),
          (1 - (qzToComplex (χ φ) : ℂ) * u)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not
        (s := Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1))
        (p := fun χ ↦ χ φ = 1), Finset.filter_filter, Finset.filter_filter]
    have htriv : (∏ χ ∈ Finset.univ.filter (fun χ : G →* Multiplicative QZ ↦ χ c ≠ 1 ∧ χ φ = 1),
        (1 - (qzToComplex (χ φ) : ℂ) * u)) = (1 - u) ^ gPlus := by
      rw [Finset.prod_congr rfl (fun χ hχ ↦ by
        rw [(Finset.mem_filter.1 hχ).2.2, map_one, Units.val_one, one_mul]),
        Finset.prod_const, hcard_eq_one]
    have hfull := prod_odd_sub_qzToComplex_of_not_mem_zpowers hc2 hc1 hnot u
    dsimp only at hfull
    rw [← hf_eq] at hfull
    have hgeom : (1 - u ^ orderOf φ) = (1 - u) * ∑ k ∈ Finset.range (orderOf φ), u ^ k := by
      rw [mul_comm]
      exact (geom_sum_mul_neg u (orderOf φ)).symm
    have hfac : (1 - u ^ orderOf φ) ^ gPlus =
        (1 - u) ^ gPlus * (∑ k ∈ Finset.range (orderOf φ), u ^ k) ^ gPlus := by
      rw [hgeom, mul_pow]
    rw [hsplit, htriv, hfac] at hfull
    have hne : (1 - u) ^ gPlus ≠ 0 := by
      refine pow_ne_zero _ fun h0 ↦ ?_
      have h1 : u = 1 := by linear_combination -h0
      rw [h1, norm_one] at hu
      exact lt_irrefl 1 hu
    have hcan := mul_left_cancel₀ hne hfull
    have hQev : Q.eval u = (∑ k ∈ Finset.range (orderOf φ), u ^ k) ^ gPlus := by
      change (Polynomial.evalRingHom u) Q = _
      simp [Q, map_pow, map_sum]
    rw [hQev]
    simpa [P, Polynomial.eval_prod] using hcan) 1
  have hQ1 : Q.eval 1 = ((orderOf φ : ℕ) : ℂ) ^ gPlus := by
    change (Polynomial.evalRingHom 1) Q = _
    simp [Q, map_pow, map_sum]
  rw [hQ1] at hev
  simpa [P, Polynomial.eval_prod] using hev

/-- **Finite inclusion–exclusion product identity (in any commutative monoid `M`, ZERO nonvanishing
hypotheses!):**
for any finite ambient set `Ω : Finset α`, any finite index set `S : Finset β`, any family
`Z : β → Finset α`, and any function `f : α → M`, writing
`inter I := Ω.filter (fun a ↦ ∀ b ∈ I, a ∈ Z b)`, we have
`(∏ a ∈ Ω \ S.biUnion Z, f a) * (∏ I ∈ S.powerset.filter (Odd ·.card), ∏ a ∈ inter I, f a) = ∏ I ∈ S.powerset.filter (Even ·.card), ∏ a ∈ inter I, f a`.
Next consumer: `New.BrumerStark.prod_odd_nonvanishing_smoothed_artinHeckeL_zero_mul_eq` (DK §5.2). -/
theorem prod_sdiff_biUnion_mul_prod_odd_eq_prod_even {α β M : Type*} [DecidableEq α]
    [DecidableEq β] [CommMonoid M] (Ω : Finset α) (S : Finset β) (Z : β → Finset α) (f : α → M) :
    (∏ a ∈ Ω \ S.biUnion Z, f a) *
      (∏ I ∈ S.powerset.filter (fun I ↦ Odd I.card),
        ∏ a ∈ Ω.filter (fun a ↦ ∀ b ∈ I, a ∈ Z b), f a) =
    ∏ I ∈ S.powerset.filter (fun I ↦ Even I.card),
      ∏ a ∈ Ω.filter (fun a ↦ ∀ b ∈ I, a ∈ Z b), f a := by
  have hcard_parity (B : Finset β) (hB : B.Nonempty) :
      (B.powerset.filter (fun I ↦ Even I.card)).card =
        (B.powerset.filter (fun I ↦ Odd I.card)).card := by
    obtain ⟨b₀, hb₀⟩ := hB
    let τ : Finset β → Finset β := fun I ↦ if b₀ ∈ I then I.erase b₀ else insert b₀ I
    refine Finset.card_bij (fun I _ ↦ τ I) ?_ ?_ ?_
    · intro I hI
      obtain ⟨hI_sub, hI_even⟩ := Finset.mem_filter.1 hI
      have hI_le : I ⊆ B := Finset.mem_powerset.1 hI_sub
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩
      · by_cases h : b₀ ∈ I
        · simp only [τ, h, ↓reduceIte]; exact (Finset.erase_subset b₀ I).trans hI_le
        · simp only [τ, h, ↓reduceIte]; exact Finset.insert_subset hb₀ hI_le
      · by_cases h : b₀ ∈ I
        · simp only [τ, h, ↓reduceIte]
          have hpos : 0 < I.card := Finset.card_pos.2 ⟨b₀, h⟩
          rw [Finset.card_erase_of_mem h]
          obtain ⟨k, hk⟩ := hI_even
          refine ⟨k - 1, ?_⟩; omega
        · simp only [τ, h, ↓reduceIte, Finset.card_insert_of_notMem h]
          obtain ⟨k, hk⟩ := hI_even
          refine ⟨k, ?_⟩; omega
    · intro I₁ _ I₂ _ heq
      have hinv (I : Finset β) : τ (τ I) = I := by
        by_cases h : b₀ ∈ I
        · simp [τ, h, Finset.insert_erase h]
        · simp [τ, h, Finset.erase_insert h]
      calc I₁ = τ (τ I₁) := (hinv I₁).symm
        _ = τ (τ I₂) := congrArg τ heq
        _ = I₂ := hinv I₂
    · intro J hJ
      obtain ⟨hJ_sub, hJ_odd⟩ := Finset.mem_filter.1 hJ
      have hJ_le : J ⊆ B := Finset.mem_powerset.1 hJ_sub
      refine ⟨τ J, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩, ?_⟩
      · by_cases h : b₀ ∈ J
        · simp only [τ, h, ↓reduceIte]; exact (Finset.erase_subset b₀ J).trans hJ_le
        · simp only [τ, h, ↓reduceIte]; exact Finset.insert_subset hb₀ hJ_le
      · by_cases h : b₀ ∈ J
        · simp only [τ, h, ↓reduceIte, Finset.card_erase_of_mem h]
          obtain ⟨k, hk⟩ := hJ_odd
          refine ⟨k, ?_⟩; omega
        · simp only [τ, h, ↓reduceIte, Finset.card_insert_of_notMem h]
          obtain ⟨k, hk⟩ := hJ_odd
          refine ⟨k + 1, ?_⟩; omega
      · by_cases h : b₀ ∈ J
        · simp [τ, h, Finset.insert_erase h]
        · simp [τ, h, Finset.erase_insert h]
  have hswap (P : Finset β → Prop) [DecidablePred P] :
      (∏ I ∈ S.powerset.filter P, ∏ a ∈ Ω.filter (fun a ↦ ∀ b ∈ I, a ∈ Z b), f a) =
      ∏ a ∈ Ω, f a ^ ((S.filter (fun b ↦ a ∈ Z b)).powerset.filter P).card := by
    calc (∏ I ∈ S.powerset.filter P, ∏ a ∈ Ω.filter (fun a ↦ ∀ b ∈ I, a ∈ Z b), f a)
        = ∏ I ∈ S.powerset.filter P, ∏ a ∈ Ω, if ∀ b ∈ I, a ∈ Z b then f a else 1 := by
            refine Finset.prod_congr rfl fun I _ ↦ ?_
            rw [Finset.prod_filter]
      _ = ∏ a ∈ Ω, ∏ I ∈ S.powerset.filter P, if ∀ b ∈ I, a ∈ Z b then f a else 1 :=
            Finset.prod_comm
      _ = ∏ a ∈ Ω, f a ^ ((S.filter (fun b ↦ a ∈ Z b)).powerset.filter P).card := by
            refine Finset.prod_congr rfl fun a _ ↦ ?_
            rw [← Finset.prod_filter, Finset.prod_const]
            congr 2
            ext I
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
            constructor
            · rintro ⟨⟨hIS, hPI⟩, hIZ⟩
              exact ⟨fun b hb ↦ ⟨hIS hb, hIZ b hb⟩, hPI⟩
            · rintro ⟨hsub, hPI⟩
              exact ⟨⟨fun b hb ↦ (hsub hb).1, hPI⟩, fun b hb ↦ (hsub hb).2⟩
  rw [hswap (fun I ↦ Odd I.card), hswap (fun I ↦ Even I.card)]
  have hsdiff_eq : (∏ a ∈ Ω \ S.biUnion Z, f a) =
      ∏ a ∈ Ω, if a ∈ S.biUnion Z then (1 : M) else f a := by
    have h1 : Ω \ S.biUnion Z = Ω.filter (fun a ↦ a ∉ S.biUnion Z) := by
      ext a; simp [Finset.mem_sdiff]
    rw [h1, Finset.prod_filter]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    by_cases h : a ∈ S.biUnion Z <;> simp [h]
  rw [hsdiff_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S.biUnion Z
  · simp only [ha, ↓reduceIte, one_mul]
    have hB_nonempty : (S.filter (fun b ↦ a ∈ Z b)).Nonempty := by
      obtain ⟨b, hbS, hba⟩ := Finset.mem_biUnion.1 ha
      exact ⟨b, Finset.mem_filter.2 ⟨hbS, hba⟩⟩
    rw [hcard_parity _ hB_nonempty]
  · simp only [ha, ↓reduceIte]
    have hB_empty : S.filter (fun b ↦ a ∈ Z b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hbS hba
      exact ha (Finset.mem_biUnion.2 ⟨b, hbS, hba⟩)
    rw [hB_empty, Finset.powerset_empty]
    have hodd0 : ({∅} : Finset (Finset β)).filter (fun I ↦ Odd I.card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro I hI; rw [Finset.mem_singleton.1 hI]; simp
    have heven0 : ({∅} : Finset (Finset β)).filter (fun I ↦ Even I.card) = {∅} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; simp
    rw [hodd0, heven0, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, mul_one]

/-! ### 3. Global CFT: `QZChar Gal(Ω/F)` to `RayClassCharacter F m` and Artin–Hecke `L`-functions -/

section ArtinHeckeL

open IsDedekindDomain HeightOneSpectrum Ideal

variable {F : Type} [Field F] [EmbeddedNumberField F]

/-- If `χ : QZChar Gal(Ω/F)` is unramified at `placeOver v`, then `χ` takes the same value on every
Frobenius element at `placeOver v`. -/
private lemma qzChar_toHom_eq_of_isFrob {χ : QZChar Gal(Ω/F)} {v : FinPlace F}
    (hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ)
    {φ₁ φ₂ : Gal(Ω/F)} (hφ₁ : IsFrob (placeOver v) v.q φ₁) (hφ₂ : IsFrob (placeOver v) v.q φ₂) :
    QZChar.toHom χ φ₁ = QZChar.toHom χ φ₂ := by
  have hmem : φ₂⁻¹ * φ₁ ∈ inertiaGroup Gal(Ω/F) (placeOver v) :=
    hφ₂.inv_mul_mem_inertiaGroup hφ₁
  have hker : QZChar.toHom χ (φ₂⁻¹ * φ₁) = 1 := by
    rw [QZChar.toHom_apply, ofAdd_eq_one]
    exact (QZChar.mem_ker_iff χ).1 (hunr hmem)
  rw [map_mul, map_inv, inv_mul_eq_one] at hker
  exact hker.symm

/-- For a finite-order continuous character `χ : QZChar Gal(Ω/F)` and a finite place `v` of `F`,
there exists `e ≥ 1` such that `abelianLift χ (artinAt Gal(Ω/F) v (ideleAt v (principalIdele α))) = 1`
for every nonzero `α : 𝓞 F` with `α - 1 ∈ v.asIdeal ^ e`. -/
private lemma exists_local_conductor_exp (χ : QZChar Gal(Ω/F)) (v : FinPlace F) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ (α : 𝓞 F) (hα : α ≠ 0), α - 1 ∈ v.asIdeal ^ e →
      QZChar.abelianLift χ (artinAt Gal(Ω/F) v
        (ideleAt v (principalIdele (Units.mk0 (α : F) (RingOfIntegers.coe_ne_zero_iff.2 hα))))) = 1 := by
  let f : (LocField v)ˣ →* Multiplicative QZ := (QZChar.abelianLift χ).comp (artinAt Gal(Ω/F) v)
  have hf_open : f.ker.IsOpen :=
    QZChar.continuous_iff_forall_isOpen_ker_comp.mp (continuous_hom_locField_units _) χ
  have h1_mem : (f.ker : Set (LocField v)ˣ) ∈ 𝓝 (1 : (LocField v)ˣ) :=
    hf_open.mem_nhds f.ker.one_mem
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at h1_mem
  obtain ⟨W, hW_nhds, hW_sub⟩ := h1_mem
  let emb : LocField v → LocField v × (LocField v)ᵐᵒᵖ := fun x ↦ (x, MulOpposite.op x⁻¹)
  have hcont_emb : ContinuousAt emb 1 :=
    continuousAt_id.prodMk
      (MulOpposite.continuous_op.continuousAt.comp (continuousAt_inv₀ (one_ne_zero : (1 : LocField v) ≠ 0)))
  have hW_pre : emb ⁻¹' W ∈ 𝓝 (1 : LocField v) :=
    hcont_emb.preimage_mem_nhds (by simpa [emb, Units.embedProduct] using hW_nhds)
  have h0_nhds : (fun z : LocField v ↦ z + 1) ⁻¹' (emb ⁻¹' W) ∈ 𝓝 (0 : LocField v) := by
    have hcont_add : ContinuousAt (fun z : LocField v ↦ z + 1) (0 : LocField v) :=
      continuousAt_id.add continuousAt_const
    exact hcont_add.preimage_mem_nhds (by simpa using hW_pre)
  rw [(Valued.hasBasis_nhds_zero (LocField v) (WithZero (Multiplicative ℤ))).mem_iff] at h0_nhds
  obtain ⟨γ, -, hγ_sub⟩ := h0_nhds
  let γ0 : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hγ_ne : γ0 ≠ 0 := fun h0 ↦
    γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by simp [γ0, h0]))
  let nγ : ℤ := (WithZero.unzero hγ_ne).toAdd
  let e : ℕ := max 1 (1 - nγ).toNat
  have he1 : 1 ≤ e := le_max_left _ _
  have hγ_eq : γ0 = WithZero.exp nγ := by
    change γ0 = WithZero.coe (Multiplicative.ofAdd nγ)
    rw [ofAdd_toAdd, WithZero.coe_unzero]
  have hexp_lt : WithZero.exp (-(e : ℤ)) < γ0 := by
    rw [hγ_eq]
    have hlt : -(e : ℤ) < nγ := by
      have hle : (1 - nγ).toNat ≤ e := le_max_right _ _
      omega
    exact WithZero.exp_lt_exp.2 hlt
  refine ⟨e, he1, fun α hα hα_mod ↦ ?_⟩
  let αU : Fˣ := Units.mk0 (α : F) (RingOfIntegers.coe_ne_zero_iff.2 hα)
  let u : (LocField v)ˣ := ideleAt v (principalIdele αU)
  have hu_val : u.val = algebraMap F (LocField v) (α : F) := rfl
  have hdiff_val : Valued.v (u.val - 1) < γ0 := by
    have hsub : u.val - 1 = algebraMap F (LocField v) ((α - 1 : 𝓞 F) : F) := by
      simp [hu_val]
    rw [hsub, v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
    exact ((v.intValuation_le_pow_iff_mem (α - 1) e).2 hα_mod).trans_lt hexp_lt
  have hmem_ball : Valued.v.restrict (u.val - 1) < γ.val := by
    rw [Valued.v.restrict_lt_iff_lt_embedding]
    exact hdiff_val
  have hu_memW : Units.embedProduct (LocField v) u ∈ W := by
    have h1 := hγ_sub hmem_ball
    simp only [Set.mem_preimage, sub_add_cancel, emb] at h1
    have hinv : (u.val)⁻¹ = u⁻¹.val :=
      inv_eq_of_mul_eq_one_right (Units.mul_inv u)
    change (u.val, MulOpposite.op u⁻¹.val) ∈ W
    rwa [← hinv]
  have hu_ker : u ∈ f.ker := hW_sub hu_memW
  exact MonoidHom.mem_ker.1 hu_ker

/-- **Global-CFT construction of a narrow ray-class character from `χ : QZChar Gal(Ω/F)`:**
produces a nonzero modulus `m : Ideal (𝓞 F)` supported on the EXACT finite set of ramified primes
of `χ`, and `χ_ray : DedekindZetaZeroFree.RayClassCharacter F m` such that:
1. `v.asIdeal ⊔ m = ⊤ ↔ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ`,
2. at every unramified prime `v`, `χ_ray v.asIdeal = qzToComplex (toHom χ φ)` for any Frobenius `φ`,
3. `χ_ray.IsPrincipal ↔ χ = 0`. -/
theorem QZChar.exists_rayClassChar (χ : QZChar Gal(Ω/F)) :
    ∃ (m : Ideal (𝓞 F)) (_ : m ≠ ⊥) (χ_ray : DedekindZetaZeroFree.RayClassCharacter F m),
      (∀ v : FinPlace F, v.asIdeal ⊔ m = ⊤ ↔ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ) ∧
      (∀ (v : FinPlace F), inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ →
        ∀ φ : Gal(Ω/F), IsFrob (placeOver v) v.q φ →
          χ_ray v.asIdeal = (qzToComplex (QZChar.toHom χ φ) : ℂ)) ∧
      (χ_ray.IsPrincipal ↔ χ = 0) := by
  let R : Set (FinPlace F) := {v : FinPlace F | ¬ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ}
  have hR_fin : R.Finite := by
    refine (finite_ramified (Ω := Ω) (QZChar.isOpen_ker χ)).subset fun v hv h_all ↦ ?_
    exact hv (h_all (placeOver v) (FinPlace.isPlaceOver_placeOver v))
  choose e he1 he_artin using fun v : FinPlace F ↦ exists_local_conductor_exp χ v
  let m : Ideal (𝓞 F) := ∏ v ∈ hR_fin.toFinset, v.asIdeal ^ e v
  have hm_ne : m ≠ ⊥ := by
    have hprod_ne : ∀ s : Finset (FinPlace F), (∏ v ∈ s, v.asIdeal ^ e v) ≠ ⊥ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact mul_ne_zero (pow_ne_zero _ a.ne_bot) ih
    exact hprod_ne hR_fin.toFinset
  have hcop_iff (v : FinPlace F) :
      v.asIdeal ⊔ m = ⊤ ↔ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := by
    rw [← not_iff_not]
    constructor
    · intro hnot
      have hm_le : m ≤ v.asIdeal := by
        have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
        have hsup : v.asIdeal = v.asIdeal ⊔ m := hmax.eq_of_le hnot le_sup_left
        exact le_sup_right.trans hsup.symm.le
      obtain ⟨w, hw_mem, hw_le⟩ := (v.isPrime.prod_le).1 hm_le
      have hw_le' : w.asIdeal ≤ v.asIdeal := v.isPrime.le_of_pow_le hw_le
      have hweq : w = v := by
        have hmax_w : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
        exact HeightOneSpectrum.ext (hmax_w.eq_of_le v.isPrime.ne_top hw_le')
      rw [← hweq]
      exact hR_fin.mem_toFinset.1 hw_mem
    · intro hvR
      have hm_le : m ≤ v.asIdeal := by
        have hmem : v ∈ hR_fin.toFinset := hR_fin.mem_toFinset.2 hvR
        calc m = v.asIdeal ^ e v * ∏ w ∈ hR_fin.toFinset.erase v, w.asIdeal ^ e w :=
              (Finset.mul_prod_erase _ _ hmem).symm
          _ ≤ v.asIdeal ^ e v := Ideal.mul_le_left
          _ ≤ v.asIdeal ^ 1 := Ideal.pow_le_pow_right (he1 v)
          _ = v.asIdeal := pow_one _
      intro htop
      exact v.isPrime.ne_top (top_unique (htop ▸ sup_le le_rfl hm_le))
  -- Define prime values and extend multiplicatively via `UniqueFactorizationMonoid.normalizedFactors`.
  set primeVal : FinPlace F → ℂ := fun v ↦
    if inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ then
      (qzToComplex (QZChar.toHom χ ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose) : ℂ)
    else 0
  set fFun : Ideal (𝓞 F) → ℂ := fun I ↦
    if I = ⊥ then 0
    else ((UniqueFactorizationMonoid.normalizedFactors I).map
      (HeightOneSpectrum.asIdeal.extend primeVal 0)).prod
  have hfFun_top : fFun ⊤ = 1 := by
    dsimp only [fFun]
    rw [ite_eq_right top_ne_bot, ← Ideal.one_eq_top,
      UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  have hfFun_prime (v : FinPlace F) : fFun v.asIdeal = primeVal v := by
    have hprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    dsimp only [fFun]
    rw [ite_eq_right v.ne_bot]
    have hnf : UniqueFactorizationMonoid.normalizedFactors v.asIdeal = {v.asIdeal} := by
      have h1 := UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible
      have hnorm : normalize v.asIdeal = v.asIdeal := associated_iff_eq.1 (normalize_associated v.asIdeal)
      rwa [hnorm] at h1
    rw [hnf, Multiset.map_singleton, Multiset.prod_singleton,
      HeightOneSpectrum.asIdeal_injective.extend_apply]
  have hfFun_mul (I J : Ideal (𝓞 F)) : fFun (I * J) = fFun I * fFun J := by
    by_cases hI : I = ⊥
    · subst hI; simp [fFun]
    · by_cases hJ : J = ⊥
      · subst hJ; simp [fFun]
      · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
        dsimp only [fFun]
        rw [ite_eq_right hIJ, ite_eq_right hI, ite_eq_right hJ,
          UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]
  have hfFun_eq_zero_iff (I : Ideal (𝓞 F)) : fFun I = 0 ↔ I = ⊥ ∨ I ⊔ m ≠ ⊤ := by
    by_cases hI : I = ⊥
    · subst hI; simp [fFun]
    · simp only [hI, false_or, ne_eq]
      dsimp only [fFun]
      rw [ite_eq_right hI, Multiset.prod_eq_zero_iff]
      constructor
      · intro h0
        obtain ⟨P, hP_mem, hP0⟩ := Multiset.mem_map.1 h0
        have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
        let v : FinPlace F := ⟨P, Ideal.isPrime_of_prime hP_prime, hP_prime.ne_zero⟩
        have hv0 : primeVal v = 0 := by
          rw [← HeightOneSpectrum.asIdeal_injective.extend_apply primeVal 0 v]
          exact hP0
        have hv_ram : ¬ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := by
          intro hunr
          dsimp only [primeVal] at hv0
          rw [ite_eq_left hunr] at hv0
          exact Units.ne_zero _ hv0
        have hvm : v.asIdeal ⊔ m ≠ ⊤ := (hcop_iff v).not.2 hv_ram
        have hI_le : I ≤ v.asIdeal := ((Ideal.mem_normalizedFactors_iff hI).1 hP_mem).2
        intro htop
        exact hvm (top_unique (htop ▸ sup_le_sup_right hI_le m))
      · intro hnot
        obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (I ⊔ m) hnot
        have hI_le : I ≤ P := le_sup_left.trans hle
        have hm_le : m ≤ P := le_sup_right.trans hle
        have hP_ne : P ≠ ⊥ := fun hbot ↦ hI (le_bot_iff.1 (hbot ▸ hI_le))
        let v : FinPlace F := ⟨P, hP_max.isPrime, hP_ne⟩
        have hP_mem : P ∈ UniqueFactorizationMonoid.normalizedFactors I :=
          (Ideal.mem_normalizedFactors_iff hI).2 ⟨hP_max.isPrime, hI_le⟩
        have hvm : v.asIdeal ⊔ m ≠ ⊤ := fun htop ↦
          hP_max.ne_top (top_unique (htop ▸ sup_le le_rfl hm_le))
        have hv_ram : ¬ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ :=
          (hcop_iff v).not.1 hvm
        refine Multiset.mem_map.2 ⟨P, hP_mem, ?_⟩
        rw [show P = v.asIdeal from rfl, HeightOneSpectrum.asIdeal_injective.extend_apply]
        dsimp only [primeVal]
        rw [ite_eq_right hv_ram]
  have hfFun_span (α : 𝓞 F) (hα : α ≠ 0) (hα_mod : α - 1 ∈ m)
      (hα_pos : ∀ φ : F →+* ℝ, 0 < φ (α : F)) : fFun (Ideal.span {α}) = 1 := by
    let αU : Fˣ := Units.mk0 (α : F) (RingOfIntegers.coe_ne_zero_iff.2 hα)
    have hα_tp : IsTotallyPositive αU.val := hα_pos
    have hrec : QZChar.abelianLift χ (artinMap Gal(Ω/F) (principalIdele αU)) = 1 := by
      rw [artinMap_principalIdele_eq_one_of_isTotallyPositive hα_tp, map_one]
    rw [abelianLift_artinMap_eq_finprod] at hrec
    have hloc_ram (v : FinPlace F) (hvR : v ∈ R) :
        QZChar.abelianLift χ (artinAt Gal(Ω/F) v (ideleAt v (principalIdele αU))) = 1 := by
      have hm_le : m ≤ v.asIdeal ^ e v := by
        have hmem : v ∈ hR_fin.toFinset := hR_fin.mem_toFinset.2 hvR
        calc m = v.asIdeal ^ e v * ∏ w ∈ hR_fin.toFinset.erase v, w.asIdeal ^ e w :=
              (Finset.mul_prod_erase _ _ hmem).symm
          _ ≤ v.asIdeal ^ e v := Ideal.mul_le_left
      exact he_artin v α hα (hm_le hα_mod)
    have hloc_unr (v : FinPlace F) (hv : v ∉ R) :
        QZChar.abelianLift χ (artinAt Gal(Ω/F) v (ideleAt v (principalIdele αU))) =
          (QZChar.toHom χ ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose) ^
            (-(multiplicity v.asIdeal (Ideal.span {α}) : ℤ)) := by
      have hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := not_not.1 hv
      rw [(FinPlace.isPlaceOver_placeOver v).abelianLift_artinAt_of_inertiaGroup_le_ker χ hunr
        ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose_spec αU]
      have hval : (v.valuation F αU.val).log = -(multiplicity v.asIdeal (Ideal.span {α}) : ℤ) := by
        change (v.valuation F (algebraMap (𝓞 F) F α)).log = _
        rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hα, WithZero.log_exp]
      rw [hval, QZChar.toHom_apply, ofAdd_zsmul]
    have hspan_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
    let nf : Finset (Ideal (𝓞 F)) := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).toFinset
    let S : Finset (FinPlace F) :=
      nf.attach.image fun P : {P : Ideal (𝓞 F) // P ∈ nf} ↦
        let hP : Prime P.1 := UniqueFactorizationMonoid.prime_of_normalized_factor P.1
          (Multiset.mem_toFinset.1 P.2)
        ⟨P.1, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
    have hS_supp : Function.mulSupport (fun v : FinPlace F ↦
        QZChar.abelianLift χ (artinAt Gal(Ω/F) v (ideleAt v (principalIdele αU)))) ⊆ (S : Set (FinPlace F)) := by
      intro v hv
      rw [Function.mem_mulSupport] at hv
      by_cases hvR : v ∈ R
      · exact absurd (hloc_ram v hvR) hv
      · rw [hloc_unr v hvR] at hv
        have hmult_ne : multiplicity v.asIdeal (Ideal.span {α}) ≠ 0 := by
          intro h0; simp [h0] at hv
        have hdvd : v.asIdeal ∣ Ideal.span {α} := by
          have h1 : v.asIdeal ^ 1 ∣ Ideal.span {α} :=
            (pow_dvd_pow v.asIdeal (Nat.one_le_iff_ne_zero.2 hmult_ne)).trans
              (pow_multiplicity_dvd v.asIdeal (Ideal.span {α}))
          simpa using h1
        have hmem_nf : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α}) :=
          (Ideal.mem_normalizedFactors_iff hspan_ne).2 ⟨v.isPrime, Ideal.le_of_dvd hdvd⟩
        rw [Finset.mem_coe]
        exact Finset.mem_image.2 ⟨⟨v.asIdeal, Multiset.mem_toFinset.2 hmem_nf⟩,
          Finset.mem_attach _ _, rfl⟩
    rw [finprod_eq_prod_of_mulSupport_subset _ hS_supp] at hrec
    have hS_unr (v : FinPlace F) (hvS : v ∈ S) : v ∉ R := by
      intro hvR
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hvS
      have hP_le : Ideal.span {α} ≤ P.1 :=
        ((Ideal.mem_normalizedFactors_iff hspan_ne).1 (Multiset.mem_toFinset.1 P.2)).2
      have hα_P : α ∈ P.1 := (Ideal.span_singleton_le_iff_mem P.1).1 hP_le
      have hm_le : m ≤ P.1 := by
        have hmem : (⟨P.1, _, _⟩ : FinPlace F) ∈ hR_fin.toFinset := hR_fin.mem_toFinset.2 hvR
        calc m = P.1 ^ e ⟨P.1, _, _⟩ * ∏ w ∈ hR_fin.toFinset.erase ⟨P.1, _, _⟩, w.asIdeal ^ e w :=
              (Finset.mul_prod_erase _ _ hmem).symm
          _ ≤ P.1 ^ e ⟨P.1, _, _⟩ := Ideal.mul_le_left
          _ ≤ P.1 ^ 1 := Ideal.pow_le_pow_right (he1 _)
          _ = P.1 := pow_one _
      have h1_P : (1 : 𝓞 F) ∈ P.1 := by
        have hsub := hm_le hα_mod
        simpa using P.1.sub_mem hα_P hsub
      exact (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P.1
        (Multiset.mem_toFinset.1 P.2))).ne_top (Ideal.eq_top_of_isUnit_mem P.1 h1_P isUnit_one)
    have hprod_qz : (∏ v ∈ S,
        (QZChar.toHom χ ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose) ^
          multiplicity v.asIdeal (Ideal.span {α})) = 1 := by
      have h1 : (∏ v ∈ S,
          ((QZChar.toHom χ ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose) ^
            multiplicity v.asIdeal (Ideal.span {α}))⁻¹) = 1 := by
        refine (Finset.prod_congr rfl fun v hv ↦ ?_).symm.trans hrec
        rw [hloc_unr v (hS_unr v hv), zpow_neg, zpow_natCast]
      rw [Finset.prod_inv_distrib, inv_eq_one] at h1
      exact h1
    have hprod_C : (∏ v ∈ S, (primeVal v) ^ multiplicity v.asIdeal (Ideal.span {α})) = 1 := by
      have h1 := congrArg (fun u ↦ (qzToComplex u : ℂ)) hprod_qz
      rw [map_one, Units.val_one, map_prod, Units.coe_prod] at h1
      refine (Finset.prod_congr rfl fun v hv ↦ ?_).trans h1
      have hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := not_not.1 (hS_unr v hv)
      dsimp only [primeVal]
      rw [ite_eq_left hunr, map_pow, Units.val_pow_eq_pow_val]
    have hnf_prod :
        fFun (Ideal.span {α}) = ∏ v ∈ S, (primeVal v) ^ multiplicity v.asIdeal (Ideal.span {α}) := by
      dsimp only [fFun]
      rw [ite_eq_right hspan_ne]
      have hmult_prod : ∀ (s : Multiset (Ideal (𝓞 F))) (g : Ideal (𝓞 F) → ℂ),
          (s.map g).prod = ∏ P ∈ s.toFinset, g P ^ Multiset.count P s := by
        intro s g
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, ih]
          by_cases ha : a ∈ s.toFinset
          · have htf : (a ::ₘ s).toFinset = s.toFinset := by
              ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
              exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ Multiset.mem_toFinset.1 ha) id, Or.inr⟩
            rw [htf, ← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ ha]
            rw [Multiset.count_cons_self, pow_succ', mul_assoc]
            congr 2
            refine Finset.prod_congr rfl fun x hx ↦ ?_
            rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
          · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := Multiset.toFinset_cons a s
            rw [htf, Finset.prod_insert ha, Multiset.count_cons_self,
              Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 ha), zero_add, pow_one]
            congr 1
            refine Finset.prod_congr rfl fun x hx ↦ ?_
            have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
            rw [Multiset.count_cons_of_ne hne]
      rw [hmult_prod]
      have hmult_eq (P : Ideal (𝓞 F)) (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})) :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})) =
            multiplicity P (Ideal.span {α}) := by
        have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
        have hnorm : normalize P = P := associated_iff_eq.1 (normalize_associated P)
        have h1 := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hP_prime.irreducible hspan_ne
        rw [hnorm] at h1
        have hfin : FiniteMultiplicity P (Ideal.span {α}) :=
          FiniteMultiplicity.of_prime_left hP_prime hspan_ne
        rw [hfin.emultiplicity_eq_multiplicity] at h1
        exact (Nat.cast_injective (R := ℕ∞) h1).symm
      rw [← Finset.prod_attach]
      refine Finset.prod_bij (fun P _ ↦
          let hP : Prime P.1 := UniqueFactorizationMonoid.prime_of_normalized_factor P.1
            (Multiset.mem_toFinset.1 P.2)
          ⟨P.1, Ideal.isPrime_of_prime hP, hP.ne_zero⟩)
        (fun P hP ↦ Finset.mem_image.2 ⟨P, hP, rfl⟩)
        (fun P₁ _ P₂ _ h ↦ Subtype.ext (congrArg HeightOneSpectrum.asIdeal h))
        (fun v hv ↦ by
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv
          exact ⟨P, hP, rfl⟩)
        (fun P _ ↦ ?_)
      have hP_mem := Multiset.mem_toFinset.1 P.2
      have hP_prime : Prime P.1 := UniqueFactorizationMonoid.prime_of_normalized_factor P.1 hP_mem
      let v : FinPlace F := ⟨P.1, Ideal.isPrime_of_prime hP_prime, hP_prime.ne_zero⟩
      change Function.extend HeightOneSpectrum.asIdeal primeVal 0 v.asIdeal ^
          Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})) =
        primeVal v ^ multiplicity v.asIdeal (Ideal.span {α})
      rw [HeightOneSpectrum.asIdeal_injective.extend_apply, hmult_eq v.asIdeal hP_mem]
    rw [hnf_prod, hprod_C]
  let χ_ray : DedekindZetaZeroFree.RayClassCharacter F m :=
    { toFun := fFun
      map_mul' := hfFun_mul
      map_top' := hfFun_top
      eq_zero_iff' := hfFun_eq_zero_iff
      map_span' := hfFun_span }
  refine ⟨m, hm_ne, χ_ray, hcop_iff, fun v hunr φ hφ ↦ ?_, ?_⟩
  · change fFun v.asIdeal = _
    rw [hfFun_prime]
    dsimp only [primeVal]
    rw [ite_eq_left hunr, qzChar_toHom_eq_of_isFrob hunr
      ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose_spec hφ]
  · constructor
    · intro hprin
      by_contra hχ_ne
      obtain ⟨g, hg⟩ : ∃ g : Gal(Ω/F), χ.val g ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hχ_ne
        exact Subtype.ext (funext hall)
      let W : Set Gal(Ω/F) := {x : Gal(Ω/F) | χ.val x ≠ 0}
      have hW_open : IsOpen W := by
        have hcont : Continuous (QZChar.toHom χ) :=
          Continuous.of_isOpen_ker (QZChar.toHom χ) (QZChar.isOpen_ker χ)
        have hcont_val : Continuous (fun x : Gal(Ω/F) ↦ χ.val x) := hcont
        exact (isOpen_ne (x := (0 : QZ))).preimage hcont_val
      obtain ⟨v, hv_notR, -, A, hAv, σ, hσW, hσ_frob, -⟩ :=
        New.chebotarev hW_open ⟨g, hg⟩ hR_fin
      have hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := not_not.1 hv_notR
      obtain ⟨γ, hγ⟩ := hAv.exists_smul Gal(Ω/F) (FinPlace.isPlaceOver_placeOver v)
      have hφ : IsFrob (placeOver v) v.q (γ * σ * γ⁻¹) := by
        rw [← hγ]; exact hσ_frob.conj γ
      have hval_ne : QZChar.toHom χ (γ * σ * γ⁻¹) ≠ 1 := by
        rw [map_mul, map_mul, map_inv, mul_comm (QZChar.toHom χ γ), mul_assoc, mul_inv_cancel, mul_one]
        intro h1
        exact hσW (ofAdd_eq_one.1 h1)
      have hray_v : χ_ray v.asIdeal = (qzToComplex (QZChar.toHom χ (γ * σ * γ⁻¹)) : ℂ) := by
        change fFun v.asIdeal = _
        rw [hfFun_prime]
        dsimp only [primeVal]
        rw [ite_eq_left hunr, qzChar_toHom_eq_of_isFrob hunr
          ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose_spec hφ]
      have hray_one : χ_ray v.asIdeal = 1 :=
        hprin v.asIdeal v.ne_bot ((hcop_iff v).2 hunr)
      have h1 : qzToComplex (QZChar.toHom χ (γ * σ * γ⁻¹)) = 1 := Units.ext (by rw [← hray_v, hray_one]; rfl)
      exact hval_ne (qzToComplex_injective (h1.trans (map_one qzToComplex).symm))
    · rintro rfl I hI hcop
      change fFun I = 1
      dsimp only [fFun]
      rw [ite_eq_right hI]
      refine Multiset.prod_eq_one fun z hz ↦ ?_
      obtain ⟨P, hP_mem, rfl⟩ := Multiset.mem_map.1 hz
      have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
      let v : FinPlace F := ⟨P, Ideal.isPrime_of_prime hP_prime, hP_prime.ne_zero⟩
      have hI_le : I ≤ v.asIdeal := ((Ideal.mem_normalizedFactors_iff hI).1 hP_mem).2
      have hvm : v.asIdeal ⊔ m = ⊤ := top_unique (hcop ▸ sup_le_sup_right hI_le m)
      have hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (0 : QZChar Gal(Ω/F)) :=
        (hcop_iff v).1 hvm
      rw [show P = v.asIdeal from rfl, HeightOneSpectrum.asIdeal_injective.extend_apply]
      dsimp only [primeVal]
      rw [ite_eq_left hunr]
      simp [QZChar.toHom]

/-- The canonical completely multiplicative ideal character `Ideal (𝓞 F) →* ℂ` attached by global
CFT to `χ : QZChar Gal(Ω/F)` (vanishing at `⊥` and ramified primes, and taking value
`qzToComplex (toHom χ φ)` at every unramified prime `v` and Frobenius `φ`).
Next consumer: `New.BrumerStark.ClassGroupMinusPart` & `New.OddPart.StickelbergerDepletion`. -/
def QZChar.artinHeckeChar (χ : QZChar Gal(Ω/F)) : Ideal (𝓞 F) →* ℂ where
  toFun := (QZChar.exists_rayClassChar χ).choose_spec.2.choose
  map_one' := by
    rw [Ideal.one_eq_top]
    exact (QZChar.exists_rayClassChar χ).choose_spec.2.choose.map_top'
  map_mul' := (QZChar.exists_rayClassChar χ).choose_spec.2.choose.map_mul'

lemma QZChar.artinHeckeChar_bot (χ : QZChar Gal(Ω/F)) :
    QZChar.artinHeckeChar χ ⊥ = 0 :=
  ((QZChar.exists_rayClassChar χ).choose_spec.2.choose.eq_zero_iff' ⊥).2 (Or.inl rfl)

lemma QZChar.norm_artinHeckeChar_le_one (χ : QZChar Gal(Ω/F)) (I : Ideal (𝓞 F)) :
    ‖QZChar.artinHeckeChar χ I‖ ≤ 1 :=
  New.norm_rayClassChar_le_one F (QZChar.exists_rayClassChar χ).choose_spec.1
    (QZChar.exists_rayClassChar χ).choose_spec.2.choose I

lemma QZChar.artinHeckeChar_prime_of_unramified (χ : QZChar Gal(Ω/F)) {v : FinPlace F}
    (hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ)
    {φ : Gal(Ω/F)} (hφ : IsFrob (placeOver v) v.q φ) :
    QZChar.artinHeckeChar χ v.asIdeal = (qzToComplex (QZChar.toHom χ φ) : ℂ) :=
  (QZChar.exists_rayClassChar χ).choose_spec.2.choose_spec.2.1 v hunr φ hφ

lemma QZChar.artinHeckeChar_prime_of_ramified (χ : QZChar Gal(Ω/F)) {v : FinPlace F}
    (hram : ¬ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ) :
    QZChar.artinHeckeChar χ v.asIdeal = 0 := by
  have hspec := (QZChar.exists_rayClassChar χ).choose_spec.2.choose_spec
  exact ((QZChar.exists_rayClassChar χ).choose_spec.2.choose.eq_zero_iff' v.asIdeal).2
    (Or.inr ((hspec.1 v).not.2 hram))

/-- The entire Artin–Hecke `L`-function `L(s, χ)` attached to `χ : QZChar Gal(Ω/F)` (multiplied by
`s - 1` when `χ = 0`), defined via `New.entireRayHeckeL` on its CFT ray-class character.
Next consumer: `New.BrumerStark.ClassGroupMinusPart` & `New.BrumerStark.AnalyticClassNumberMinus`. -/
def QZChar.artinHeckeL (χ : QZChar Gal(Ω/F)) : ℂ → ℂ :=
  New.entireRayHeckeL F (QZChar.exists_rayClassChar χ).choose_spec.2.choose

/-- `QZChar.artinHeckeL χ` is entire on `ℂ`. -/
theorem QZChar.differentiable_artinHeckeL (χ : QZChar Gal(Ω/F)) :
    Differentiable ℂ (QZChar.artinHeckeL χ) := by
  have hm := (QZChar.exists_rayClassChar χ).choose_spec.1
  let χ_ray := (QZChar.exists_rayClassChar χ).choose_spec.2.choose
  obtain ⟨L, hL_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt F hm χ_ray
  rw [QZChar.artinHeckeL, New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]
  exact hL_ent.1

/-- `QZChar.artinHeckeL χ` is nonzero on `Re s > 31 / 32` (including at `s = 1`). -/
theorem QZChar.artinHeckeL_ne_zero_of_re_gt (χ : QZChar Gal(Ω/F)) {s : ℂ} (hs : 31 / 32 < s.re) :
    QZChar.artinHeckeL χ s ≠ 0 :=
  New.entireRayHeckeL_ne_zero_of_re_gt F (QZChar.exists_rayClassChar χ).choose_spec.1
    (QZChar.exists_rayClassChar χ).choose_spec.2.choose hs

/-- For every nontrivial `χ : QZChar Gal(Ω/F)` and every `s : ℂ` with `1 < s.re`, the ideal
Dirichlet series `∑ I, QZChar.artinHeckeChar χ I * N(I) ^ (-s)` converges to `QZChar.artinHeckeL χ s`.
Next consumer: `New.IsDirichletValue` bridge in `New.OddPart` / `New.BrumerStark.ClassGroupMinusPart`. -/
theorem QZChar.hasSum_artinHeckeL {χ : QZChar Gal(Ω/F)} (hχ : χ ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 F) ↦ QZChar.artinHeckeChar χ I * (I.absNorm : ℂ) ^ (-s))
      (QZChar.artinHeckeL χ s) := by
  have hm := (QZChar.exists_rayClassChar χ).choose_spec.1
  let χ_ray := (QZChar.exists_rayClassChar χ).choose_spec.2.choose
  have hspec := (QZChar.exists_rayClassChar χ).choose_spec.2.choose_spec
  have hnp : ¬ χ_ray.IsPrincipal := mt hspec.2.2.1 hχ
  obtain ⟨L, hL_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt F hm χ_ray
  have hL_eq : QZChar.artinHeckeL χ s = ∑' I : Ideal (𝓞 F), χ_ray I * (I.absNorm : ℂ) ^ (-s) := by
    rw [QZChar.artinHeckeL, New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]
    have h := hL_ent.2 s hs
    rw [ite_eq_right hnp, one_mul] at h
    exact h
  have hsumm : Summable (fun I : Ideal (𝓞 F) ↦ QZChar.artinHeckeChar χ I * (I.absNorm : ℂ) ^ (-s)) := by
    have hζ := (DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower F (s := (s.re : ℂ))
      (by simpa using hs)).summable
    refine Summable.of_norm_bounded (g := fun I : Ideal (𝓞 F) ↦
      ‖DedekindZetaZeroFree.Odlyzko.idealInverseNormPower F (s.re : ℂ) I‖) hζ.norm fun I ↦ ?_
    by_cases hI : I = ⊥
    · subst hI
      simp [QZChar.artinHeckeChar_bot]
    · have hN_pos : 0 < I.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI)
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN_pos,
        DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, ite_eq_right (show I ≠ 0 from hI),
        Complex.norm_natCast_cpow_of_pos hN_pos]
      simp only [Complex.neg_re, Complex.ofReal_re]
      calc ‖QZChar.artinHeckeChar χ I‖ * (I.absNorm : ℝ) ^ (-s.re)
          ≤ 1 * (I.absNorm : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (QZChar.norm_artinHeckeChar_le_one χ I) (by positivity)
        _ = (I.absNorm : ℝ) ^ (-s.re) := one_mul _
  rw [hL_eq]
  exact hsumm.hasSum

/-- **Analytic-continuation uniqueness bridge (direct interface to `New.IsDirichletValue`):**
for every nontrivial `χ : QZChar Gal(Ω/F)`, if `f : ℂ → ℂ` is differentiable on `{1}ᶜ` and has
Dirichlet series `∑ I, QZChar.artinHeckeChar χ I * N(I) ^ (-s)` on `1 < s.re`, then
`f k = QZChar.artinHeckeL χ k` for every `k ≠ 1` (in particular at `k = 0`).
Next consumer: `New.OddPart.StickelbergerDepletion` & `New.BrumerStark.ClassGroupMinusPart`. -/
theorem QZChar.artinHeckeL_eq_of_hasSum {χ : QZChar Gal(Ω/F)} (hχ : χ ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {1}ᶜ)
    (hsum : ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : Ideal (𝓞 F) ↦ QZChar.artinHeckeChar χ I * (I.absNorm : ℂ) ^ (-s)) (f s))
    {k : ℂ} (hk : k ≠ 1) :
    f k = QZChar.artinHeckeL χ k := by
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) 1).isPreconnected
  have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : f =ᶠ[𝓝 (2 : ℂ)] QZChar.artinHeckeL χ := by
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} by norm_num)] with s hs
    exact (hsum s hs).unique (QZChar.hasSum_artinHeckeL hχ hs)
  exact (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    ((QZChar.differentiable_artinHeckeL χ).differentiableOn.analyticOnNhd isOpen_compl_singleton)
    hconn (by simp) hev (by simpa using hk)

/-- On real `x > 1`, for every nontrivial `χ : QZChar Gal(Ω/F)`, `QZChar.artinHeckeL χ x` equals
the primitive Artin–Hecke Euler product over all finite places `v` of `F`. -/
theorem QZChar.artinHeckeL_eq_eulerProd {χ : QZChar Gal(Ω/F)} (hχ : χ ≠ 0) {x : ℝ} (hx : 1 < x) :
    QZChar.artinHeckeL χ (x : ℂ) =
      New.eulerProd (K := F) (fun v ↦
        if inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ then
          (qzToComplex (QZChar.toHom χ ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose) : ℂ)
        else 0) x := by
  have hm := (QZChar.exists_rayClassChar χ).choose_spec.1
  let χ_ray := (QZChar.exists_rayClassChar χ).choose_spec.2.choose
  have hspec := (QZChar.exists_rayClassChar χ).choose_spec.2.choose_spec
  have hnp : ¬ χ_ray.IsPrincipal := mt hspec.2.2.1 hχ
  obtain ⟨L, hL_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt F hm χ_ray
  have hL_eq : QZChar.artinHeckeL χ (x : ℂ) = ∑' I : Ideal (𝓞 F), χ_ray I * (I.absNorm : ℂ) ^ (-(x : ℂ)) := by
    rw [QZChar.artinHeckeL, New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]
    have h := hL_ent.2 (x : ℂ) (by simpa using hx)
    rw [ite_eq_right hnp, one_mul] at h
    exact h
  let χ_hom : Ideal (𝓞 F) →* ℂ :=
    { toFun := χ_ray
      map_one' := by rw [Ideal.one_eq_top]; exact χ_ray.map_top'
      map_mul' := χ_ray.map_mul' }
  have hnorm : ∀ I : Ideal (𝓞 F), ‖χ_hom I‖ ≤ 1 := New.norm_rayClassChar_le_one F hm χ_ray
  have hsum := New.hasSum_eulerProd (K := F) χ_hom hnorm hx
  have hprime_eq : (fun v : FinPlace F ↦ χ_hom v.asIdeal) =
      fun v ↦ if inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ then
        (qzToComplex (QZChar.toHom χ ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose) : ℂ)
      else 0 := by
    funext v
    by_cases hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ
    · rw [ite_eq_left hunr]
      exact hspec.2.1 v hunr _ ((FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/F)).choose_spec
    · rw [ite_eq_right hunr]
      exact (χ_ray.eq_zero_iff' v.asIdeal).2 (Or.inr ((hspec.1 v).not.2 hunr))
  rw [hprime_eq] at hsum
  exact hL_eq.trans hsum.tsum_eq

end ArtinHeckeL

/-! ### 4. Abelian Dedekind zeta factorisation, CM minus-part `s = 0` product, and smoothing ratios -/

section AbelianFactorisation

open IsDedekindDomain HeightOneSpectrum Ideal

/-- Pull back a character `ψ : (Gal(Ω/F) ⧸ U) →* Multiplicative QZ` of a finite quotient by an
open normal subgroup `U` to a continuous character `QZChar Gal(Ω/F)`. -/
def pullbackQZChar {F : Type} [Field F] [EmbeddedNumberField F]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    (ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) : QZChar Gal(Ω/F) :=
  ⟨fun g ↦ (ψ (QuotientGroup.mk g)).toAdd,
    by
      have hopen : IsOpen ((ψ.comp (QuotientGroup.mk' U.toSubgroup)).ker : Set Gal(Ω/F)) :=
        Subgroup.isOpen_mono (fun g hg ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff g).2 hg, map_one]) U.isOpen'
      exact Continuous.of_isOpen_ker (ψ.comp (QuotientGroup.mk' U.toSubgroup)) hopen,
    fun g₁ g₂ ↦ by simp [map_mul]⟩

lemma pullbackQZChar_apply {F : Type} [Field F] [EmbeddedNumberField F]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    (ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) (g : Gal(Ω/F)) :
    QZChar.toHom (pullbackQZChar U ψ) g = ψ (QuotientGroup.mk g) := by
  simp [QZChar.toHom_apply, pullbackQZChar]

lemma pullbackQZChar_eq_zero_iff {F : Type} [Field F] [EmbeddedNumberField F]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    (ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) :
    pullbackQZChar U ψ = 0 ↔ ψ = 1 := by
  constructor
  · intro h
    refine MonoidHom.ext fun x ↦ ?_
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hg : (pullbackQZChar U ψ).val g = 0 := congrFun (congrArg Subtype.val h) g
      exact Multiplicative.toAdd.injective hg
  · rintro rfl
    exact Subtype.ext (funext fun _ ↦ rfl)

/-- The inertia subgroup image is normal inside the decomposition subgroup image in any finite
quotient `Gal(Ω/F) ⧸ U`. -/
private lemma normal_inertia_subgroupOf_decomp {F : Type} [Field F] [EmbeddedNumberField F]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] (v : FinPlace F) :
    let A := placeOver v
    let I_v := (inertiaGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
    let D_v := (decompGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
    (I_v.subgroupOf D_v).Normal := by
  intro A I_v D_v
  constructor
  intro n hn g
  obtain ⟨g₁, hg₁D, hg₁eq⟩ := g.2
  obtain ⟨g₂, hg₂I, hg₂eq⟩ := hn
  change (g.1 * n.1 * g.1⁻¹ : Gal(Ω/F) ⧸ U.toSubgroup) ∈ I_v
  have hn_eq : (n.1 : Gal(Ω/F) ⧸ U.toSubgroup) = QuotientGroup.mk' U.toSubgroup g₂ := hg₂eq.symm
  have hval : (g.1 * n.1 * g.1⁻¹ : Gal(Ω/F) ⧸ U.toSubgroup) =
      QuotientGroup.mk' U.toSubgroup (g₁ * g₂ * g₁⁻¹) := by
    rw [← hg₁eq, hn_eq, map_mul, map_mul, map_inv]
  rw [hval]
  refine ⟨g₁ * g₂ * g₁⁻¹, ?_, rfl⟩
  have h1 : IsFrob (g₁ • A) 1 (g₁ * g₂ * g₁⁻¹) := IsFrob.conj hg₂I g₁
  rwa [MulAction.mem_stabilizer_iff.mp hg₁D] at h1

/-- For a finite Galois extension `H / F` cut out by an open normal subgroup `U ≤ Gal(Ω/F)`, and
any finite place `v` of `F` with `A = placeOver v` lying over `w₀ : FinPlace H`:
the image of `decompGroup` modulo `inertiaGroup` in `G = Gal(Ω/F) ⧸ U` is cyclic of order
`w₀.asIdeal.inertiaDeg (𝓞 F)` generated by Frobenius `φ`, and the index `[G : D_v]` equals the
number of places of `H` over `v`. -/
private lemma local_galois_subgroup_orders {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    (v : FinPlace F) :
    let G := Gal(Ω/F) ⧸ U.toSubgroup
    let A := placeOver v
    let I_v : Subgroup G := (inertiaGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
    let D_v : Subgroup G := (decompGroup Gal(Ω/F) A).map (QuotientGroup.mk' U.toSubgroup)
    let _ : (I_v.subgroupOf D_v).Normal := normal_inertia_subgroupOf_decomp U v
    let φ : Gal(Ω/F) := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose
    let φ_G : G := QuotientGroup.mk φ
    ∃ (w₀ : FinPlace H), IsPlaceOver A w₀ ∧ w₀.below F = v ∧
      I_v ≤ D_v ∧
      φ_G ∈ D_v ∧
      Subgroup.zpowers (QuotientGroup.mk (s := I_v.subgroupOf D_v) ⟨φ_G, by
        exact ⟨φ, (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose_spec.1, rfl⟩⟩) = ⊤ ∧
      Nat.card (D_v ⧸ I_v.subgroupOf D_v) = w₀.asIdeal.inertiaDeg (𝓞 F) ∧
      Nat.card (G ⧸ D_v) = {u : FinPlace H | u.below F = v}.ncard := by
  classical
  intro G A I_v D_v _ φ φ_G
  obtain ⟨w₀, hw₀, hw₀_below⟩ := v.isPlaceOver_placeOver.exists_above (L := H)
  have hφ : IsFrob A v.q φ := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose_spec
  have hID : I_v ≤ D_v := Subgroup.map_mono (fun g hg ↦ hg.1)
  have hφD : φ_G ∈ D_v := ⟨φ, hφ.1, rfl⟩
  -- `D_v ⧸ I_v` is generated by `φ_G` because `U ⊔ inertiaGroup ⊔ ⟨φ⟩` is open and contains `decompGroup`.
  have hgen : Subgroup.zpowers (QuotientGroup.mk (s := I_v.subgroupOf D_v) ⟨φ_G, hφD⟩) = ⊤ := by
    let V : Subgroup Gal(Ω/F) := (U.toSubgroup ⊔ inertiaGroup Gal(Ω/F) A) ⊔ Subgroup.zpowers φ
    have hV_open : V.IsOpen := Subgroup.isOpen_mono (le_sup_left.trans le_sup_left) U.isOpen'
    have hD_le_V : decompGroup Gal(Ω/F) A ≤ V :=
      v.isPlaceOver_placeOver.decompGroup_le hφ hV_open (le_sup_right.trans le_sup_left)
        ((le_sup_right : Subgroup.zpowers φ ≤ V) (Subgroup.mem_zpowers φ))
    ext x
    simp only [Subgroup.mem_top, iff_true]
    induction x using QuotientGroup.induction_on with
    | H d =>
      obtain ⟨g, hgD, hgd⟩ := d.2
      have hgV : g ∈ V := hD_le_V hgD
      have h_in_sup : d.1 ∈ I_v ⊔ Subgroup.zpowers φ_G := by
        have hmap : V.map (QuotientGroup.mk' U.toSubgroup) = I_v ⊔ Subgroup.zpowers φ_G := by
          rw [Subgroup.map_sup, Subgroup.map_sup]
          have hUbot : U.toSubgroup.map (QuotientGroup.mk' U.toSubgroup) = ⊥ := by
            ext y; simp only [Subgroup.mem_map, Subgroup.mem_bot]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact (QuotientGroup.eq_one_iff u).2 hu
            · rintro rfl; exact ⟨1, U.toSubgroup.one_mem, map_one _⟩
          have hφmap : (Subgroup.zpowers φ).map (QuotientGroup.mk' U.toSubgroup) = Subgroup.zpowers φ_G := by
            ext y; simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
            constructor
            · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (map_zpow (QuotientGroup.mk' U.toSubgroup) φ n).symm⟩
            · rintro ⟨n, rfl⟩; exact ⟨φ ^ n, ⟨n, rfl⟩, map_zpow (QuotientGroup.mk' U.toSubgroup) φ n⟩
          rw [hUbot, bot_sup_eq, hφmap]
        rw [← hmap]
        exact ⟨g, hgV, hgd⟩
      have h_norm_I : ∀ (s : D_v) (i : G), i ∈ I_v → s.1 * i * s.1⁻¹ ∈ I_v := by
        rintro ⟨_, g₁, hg₁D, rfl⟩ _ ⟨g₂, hg₂I, rfl⟩
        refine ⟨g₁ * g₂ * g₁⁻¹, ?_, by simp [map_mul, map_inv]⟩
        have hg₂_frob : IsFrob A 1 g₂ := hg₂I
        have h1 : IsFrob (g₁ • A) 1 (g₁ * g₂ * g₁⁻¹) := hg₂_frob.conj g₁
        rwa [MulAction.mem_stabilizer_iff.mp hg₁D] at h1
      have h_decomp_d : ∃ i ∈ I_v, ∃ n : ℤ, d.1 = i * φ_G ^ n := by
        let Ssub : Subgroup G :=
          { carrier := {x : G | ∃ i ∈ I_v, ∃ n : ℤ, x = i * φ_G ^ n}
            one_mem' := ⟨1, I_v.one_mem, 0, by simp⟩
            mul_mem' := by
              rintro _ _ ⟨i₁, hi₁, n₁, rfl⟩ ⟨i₂, hi₂, n₂, rfl⟩
              have hconj : φ_G ^ n₁ * i₂ * (φ_G ^ n₁)⁻¹ ∈ I_v :=
                h_norm_I ⟨φ_G ^ n₁, D_v.zpow_mem hφD n₁⟩ i₂ hi₂
              refine ⟨i₁ * (φ_G ^ n₁ * i₂ * (φ_G ^ n₁)⁻¹), I_v.mul_mem hi₁ hconj, n₁ + n₂, ?_⟩
              rw [zpow_add]; group
            inv_mem' := by
              rintro _ ⟨i, hi, n, rfl⟩
              have hconj : (φ_G ^ n)⁻¹ * i⁻¹ * φ_G ^ n ∈ I_v := by
                simpa using h_norm_I ⟨(φ_G ^ n)⁻¹, D_v.inv_mem (D_v.zpow_mem hφD n)⟩ i⁻¹ (I_v.inv_mem hi)
              refine ⟨(φ_G ^ n)⁻¹ * i⁻¹ * φ_G ^ n, hconj, -n, ?_⟩
              rw [zpow_neg]; group }
        have hle : I_v ⊔ Subgroup.zpowers φ_G ≤ Ssub := sup_le
          (fun i hi ↦ ⟨i, hi, 0, by simp⟩)
          (fun y hy ↦ by obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy; exact ⟨1, I_v.one_mem, n, by simp⟩)
        exact hle h_in_sup
      obtain ⟨i, hi, n, heq⟩ := h_decomp_d
      refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq]
      change (((⟨φ_G, hφD⟩ : D_v) ^ n)⁻¹ * d : D_v).1 ∈ I_v
      have hcalc : (((⟨φ_G, hφD⟩ : D_v) ^ n)⁻¹ * d : D_v).1 = (φ_G ^ n)⁻¹ * (i * φ_G ^ n) := by
        simp [← heq]
      rw [hcalc]
      simpa [mul_assoc] using h_norm_I ⟨(φ_G ^ n)⁻¹, D_v.inv_mem (D_v.zpow_mem hφD n)⟩ i hi
  -- Compute `Nat.card (D_v ⧸ I_v.subgroupOf D_v) = w₀.asIdeal.inertiaDeg (𝓞 F)`.
  set f : ℕ := w₀.asIdeal.inertiaDeg (𝓞 F)
  have hf_pos : 0 < f := w₀.asIdeal.inertiaDeg_pos (𝓞 F)
  have hw₀_q : w₀.q = v.q ^ f := by
    have : w₀.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw₀_below.symm⟩
    exact (absNorm_pow_inertiaDeg v.asIdeal w₀.asIdeal).symm
  let φbar : D_v ⧸ I_v.subgroupOf D_v := QuotientGroup.mk ⟨φ_G, hφD⟩
  have hcard_eq_ord : Nat.card (D_v ⧸ I_v.subgroupOf D_v) = orderOf φbar := by
    rw [← Nat.card_zpowers, hgen, Nat.card_congr Subgroup.topEquiv.toEquiv]
  -- Upper bound: `φbar ^ f = 1` using `τ ∈ U` with `IsFrob A w₀.q τ`.
  have hord_dvd_f : orderOf φbar ∣ f := by
    rw [orderOf_dvd_iff_pow_eq_one]
    obtain ⟨τ, hτ⟩ := hw₀.exists_isFrob U.toSubgroup
    have hτ_frob : IsFrob A w₀.q (τ : Gal(Ω/F)) := hτ
    have hφf_frob : IsFrob A w₀.q (φ ^ f) := hw₀_q ▸ hφ.pow f
    have hine : (τ : Gal(Ω/F))⁻¹ * φ ^ f ∈ inertiaGroup Gal(Ω/F) A :=
      hτ_frob.inv_mul_mem_inertiaGroup hφf_frob
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    change (⟨φ_G, hφD⟩ ^ f : D_v).1 ∈ I_v
    refine ⟨(τ : Gal(Ω/F))⁻¹ * φ ^ f, hine, ?_⟩
    have hτU : QuotientGroup.mk' U.toSubgroup (τ : Gal(Ω/F)) = 1 :=
      (QuotientGroup.eq_one_iff (τ : Gal(Ω/F))).2 τ.2
    simp only [φ_G, map_mul, map_inv, hτU, inv_one, one_mul, map_pow]
    rfl
  -- Lower bound: `f ≤ orderOf φbar` by counting roots of `X ^ (v.q ^ k) - X` in `𝓞 H ⧸ w₀.asIdeal`.
  have hf_le_ord : f ≤ orderOf φbar := by
    set k : ℕ := orderOf φbar
    have hk_pos : 0 < k := by
      have hfin : Finite G := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      exact orderOf_pos φbar
    have hφk_mem : (⟨φ_G, hφD⟩ ^ k : D_v).1 ∈ I_v := by
      have h1 : φbar ^ k = 1 := pow_orderOf_eq_one φbar
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
      exact h1
    obtain ⟨i, hi_ine, hi_eq⟩ := hφk_mem
    have hu_mem : φ ^ k * i⁻¹ ∈ U.toSubgroup := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_pow]
      change φ_G ^ k * (QuotientGroup.mk' U.toSubgroup i)⁻¹ = 1
      rw [hi_eq]
      change φ_G ^ k * (φ_G ^ k)⁻¹ = 1
      exact mul_inv_cancel _
    let u : U.toSubgroup := ⟨φ ^ k * i⁻¹, hu_mem⟩
    -- For every `x : 𝓞 H`, `u • (x : Ω) = (x : Ω)` (since `u ∈ U` fixes `H`) AND
    -- `A.valuation (u • x - x ^ (v.q ^ k)) < 1` (since `i⁻¹` is in inertia and `φ ^ k` is `v.q ^ k`-Frob).
    have hroot (x : 𝓞 H) : x ^ (v.q ^ k) - x ∈ w₀.asIdeal := by
      rw [← hw₀ (x ^ (v.q ^ k) - x)]
      have hfix : (φ ^ k * i⁻¹) • algebraMap H Ω (x : H) = algebraMap H Ω (x : H) :=
        smul_algebraMap u (x : H)
      have hx_le : A.valuation (algebraMap H Ω (x : H)) ≤ 1 := by
        have hmem : algebraMap H Ω (x : H) ∈ A := New.Cohomology.algebraMap_ringOfIntegers_mem A x
        exact (A.valuation_le_one_iff _).2 hmem
      have hi_inv : i⁻¹ ∈ inertiaGroup Gal(Ω/F) A := (inertiaGroup Gal(Ω/F) A).inv_mem hi_ine
      have h1 : A.valuation ((φ ^ k * i⁻¹) • algebraMap H Ω (x : H) -
          (algebraMap H Ω (x : H)) ^ (v.q ^ k)) < 1 := by
        have hφk : IsFrob A (v.q ^ k) (φ ^ k) := hφ.pow k
        have hcomp : IsFrob A (v.q ^ k) (φ ^ k * i⁻¹) := by
          have := (hφk.mul_iff (q' := 1) (τ := i⁻¹)).2 hi_inv
          simpa using this
        exact hcomp.valuation_sub_pow_lt_one hx_le
      have h2 : algebraMap H Ω ((x ^ (v.q ^ k) - x : 𝓞 H) : H) =
          -((φ ^ k * i⁻¹) • algebraMap H Ω (x : H) - (algebraMap H Ω (x : H)) ^ (v.q ^ k)) := by
        change algebraMap H Ω ((x : H) ^ (v.q ^ k) - (x : H)) = _
        rw [map_sub, map_pow, hfix]
        ring
      rw [h2, Valuation.map_neg]
      exact h1
    -- Every element of the finite field `𝓞 H ⧸ w₀.asIdeal` (cardinality `w₀.q = v.q ^ f`) is a root of `X ^ (v.q ^ k) - X`.
    have : w₀.asIdeal.IsMaximal := w₀.isPrime.isMaximal w₀.ne_bot
    let : Field (𝓞 H ⧸ w₀.asIdeal) := Ideal.Quotient.field w₀.asIdeal
    let P : Polynomial (𝓞 H ⧸ w₀.asIdeal) := Polynomial.X ^ (v.q ^ k) - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have hgt : 1 < v.q ^ k := one_lt_pow₀ v.one_lt_q hk_pos.ne'
      have h1 : P.natDegree = v.q ^ k := by
        dsimp only [P]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow (v.q ^ k)
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hgt
      rw [h1, Polynomial.natDegree_zero] at hdeg
      omega
    have hcard_le : Fintype.card (𝓞 H ⧸ w₀.asIdeal) ≤ v.q ^ k := by
      have hsub : (Finset.univ : Finset (𝓞 H ⧸ w₀.asIdeal)) ⊆ P.roots.toFinset := by
        intro y _
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hroot x
      calc Fintype.card (𝓞 H ⧸ w₀.asIdeal)
          = (Finset.univ : Finset (𝓞 H ⧸ w₀.asIdeal)).card := rfl
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ v.q ^ k := by
          dsimp only [P]
          have hgt : 1 < v.q ^ k := one_lt_pow₀ v.one_lt_q hk_pos.ne'
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hgt),
            Polynomial.natDegree_X_pow]
    have hq_card : Fintype.card (𝓞 H ⧸ w₀.asIdeal) = v.q ^ f := by
      rw [← hw₀_q, ← Nat.card_eq_fintype_card]
      exact (Ideal.absNorm_apply w₀.asIdeal).symm
    rw [hq_card] at hcard_le
    exact (Nat.pow_le_pow_iff_right v.one_lt_q).1 hcard_le
  have hord_eq_f : orderOf φbar = f :=
    le_antisymm (Nat.le_of_dvd hf_pos hord_dvd_f) hf_le_ord
  have hcard_DI : Nat.card (D_v ⧸ I_v.subgroupOf D_v) = f := by rw [hcard_eq_ord, hord_eq_f]
  -- Finally compute `Nat.card (G ⧸ D_v) = {u : FinPlace H | u.below F = v}.ncard`.
  have hcard_D : Nat.card D_v = w₀.asIdeal.ramificationIdx (𝓞 F) * f := by
    have h1 := v.isPlaceOver_placeOver.relIndex_decompGroup_eq U.toSubgroup hw₀
    -- `U.relIndex (decompGroup A) = Nat.card ((decompGroup A).map (mk' U))`.
    have h2 : Nat.card D_v = U.toSubgroup.relIndex (decompGroup Gal(Ω/F) A) := by
      have heq := Subgroup.card_eq_card_quotient_mul_card_subgroup
        (U.toSubgroup.subgroupOf (decompGroup Gal(Ω/F) A))
      let resD : decompGroup Gal(Ω/F) A →* D_v :=
        ((QuotientGroup.mk' U.toSubgroup).comp (decompGroup Gal(Ω/F) A).subtype).codRestrict D_v
          (fun x ↦ ⟨x.1, x.2, rfl⟩)
      have hsurj : Function.Surjective resD := by
        rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
      have hker : resD.ker = U.toSubgroup.subgroupOf (decompGroup Gal(Ω/F) A) := by
        ext ⟨g, hg⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, resD,
          OneMemClass.coe_one]
        exact QuotientGroup.eq_one_iff g
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective resD hsurj).toEquiv,
        Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker).toEquiv]
      rfl
    rw [h2, h1]
  have hcard_G : Nat.card G = Module.finrank F H := by
    change U.toSubgroup.index = Module.finrank F H
    have hfix := eq_fixingSubgroup_of_isProGalois (Γ := Gal(Ω/F)) (K := F) (L := H) (V := U.toSubgroup)
    have hfin := index_range_eq_finrank_of_smul_eq_smul (Γ := Gal(Ω/F)) (Γ' := U.toSubgroup)
      (K := F) (L := H) (φ := U.toSubgroup.subtype) (fun _ _ ↦ rfl)
    simpa [Subgroup.range_subtype] using hfin
  have hcard_GD : Nat.card (G ⧸ D_v) = {u : FinPlace H | u.below F = v}.ncard := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup D_v
    have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) (L := H) (w := w₀)
    rw [hw₀_below] at hefg
    rw [hcard_G, hcard_D] at hlag
    have hef_pos : 0 < w₀.asIdeal.ramificationIdx (𝓞 F) * f :=
      mul_pos (w₀.asIdeal.ramificationIdx_pos (𝓞 F)) hf_pos
    exact Nat.eq_of_mul_eq_mul_right hef_pos (hlag.symm.trans hefg.symm)
  exact ⟨w₀, hw₀, hw₀_below, hID, hφD, hgen, hcard_DI, hcard_GD⟩

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmul : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Abelian Dedekind zeta factorisation (arbitrary finite abelian extension `H / F`):**
for every finite abelian extension `H / F` embedded in `Ω` (cut out by an open normal subgroup
`U ≤ Gal(Ω/F)` with `Gal(Ω/F) ⧸ U` commutative) and every `s : ℂ` with `1 < s.re`:
`dedekindZeta H s = dedekindZeta F s * ∏ ψ ≠ 1, QZChar.artinHeckeL (pullbackQZChar U ψ) s`. -/
theorem dedekindZeta_eq_mul_prod_artinHeckeL {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)] :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta H s =
        NumberField.dedekindZeta F s *
          ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ ≠ 1),
            QZChar.artinHeckeL (pullbackQZChar U ψ) s := by
  intro hFinG hFintypeHom
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  -- Step 1: Prove the identity on the real half-line `(1, ∞)` via `New.eulerProd` and `sum_log_sub_qzToComplex_of_subgroup`.
  have hreal (x : ℝ) (hx : 1 < x) :
      NumberField.dedekindZeta H (x : ℂ) =
        NumberField.dedekindZeta F (x : ℂ) *
          ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1),
            QZChar.artinHeckeL (pullbackQZChar U ψ) (x : ℂ) := by
    have hzeta (K : Type) [Field K] [NumberField K] :
        NumberField.dedekindZeta K (x : ℂ) = New.eulerProd (K := K) (fun _ ↦ 1) x := by
      have h1 := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K (s := (x : ℂ))
        (by simpa using hx)
      have h2 : HasSum (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℂ) ^ (-(x : ℂ)))
          (New.eulerProd (K := K) (fun _ ↦ 1) x) := by
        simpa using New.hasSum_eulerProd (K := K) (s := x) 1 (fun _ ↦ by simp) hx
      refine (h1.congr_fun fun I ↦ ?_).unique h2
      by_cases hI : I = ⊥
      · subst hI
        have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (by linarith))
        simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, Ideal.absNorm_bot,
          Complex.zero_cpow hx0]
      · simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, hI]
    -- Define the local Euler coefficient `a ψ v` for every `ψ : G →* Multiplicative QZ`.
    let a (ψ : G →* Multiplicative QZ) (v : FinPlace F) : ℂ :=
      if inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) then
        (qzToComplex (QZChar.toHom (pullbackQZChar U ψ)
          (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose) : ℂ)
      else 0
    have ha_norm (ψ : G →* Multiplicative QZ) (v : FinPlace F) : ‖a ψ v‖ ≤ 1 := by
      dsimp only [a]
      split_ifs
      · exact le_of_eq (norm_qzToComplex _)
      · simp
    have ha_one : a 1 = fun _ : FinPlace F ↦ 1 := by
      funext v
      have hker : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U 1) := by
        intro g _
        rw [QZChar.mem_ker_iff, (pullbackQZChar_eq_zero_iff U 1).2 rfl]
        rfl
      dsimp only [a]
      rw [ite_eq_left hker, pullbackQZChar_apply, MonoidHom.one_apply, map_one, Units.val_one]
    -- Express the RHS as `∏ ψ : G →* Multiplicative QZ, New.eulerProd (a ψ) x`.
    have hrhs : NumberField.dedekindZeta F (x : ℂ) *
        ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1),
          QZChar.artinHeckeL (pullbackQZChar U ψ) (x : ℂ) =
        ∏ ψ : G →* Multiplicative QZ, New.eulerProd (K := F) (a ψ) x := by
      have hprod_ne : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1),
          QZChar.artinHeckeL (pullbackQZChar U ψ) (x : ℂ)) =
          ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1),
            New.eulerProd (K := F) (a ψ) x := by
        refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
        have hψ_ne : pullbackQZChar U ψ ≠ 0 :=
          mt (pullbackQZChar_eq_zero_iff U ψ).1 (Finset.mem_filter.1 hψ).2
        exact QZChar.artinHeckeL_eq_eulerProd hψ_ne hx
      rw [hzeta F, ← ha_one, hprod_ne]
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (G →* Multiplicative QZ))
        (fun ψ ↦ New.eulerProd (K := F) (a ψ) x) (Finset.mem_univ (1 : G →* Multiplicative QZ))
      have herase : Finset.univ.erase (1 : G →* Multiplicative QZ) =
          Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1) := by
        ext ψ; simp
      rw [herase] at hsplit
      exact hsplit
    rw [hrhs, hzeta H]
    -- Expand both sides as `Complex.exp (- ∑' ...)` and match the inner sums at each `v : FinPlace F`.
    have hexp_H := New.eulerProd_eq_exp (K := H) (a := fun _ ↦ 1) (fun _ ↦ by simp) hx
    have hexp_ψ (ψ : G →* Multiplicative QZ) := New.eulerProd_eq_exp (K := F) (a := a ψ) (ha_norm ψ) hx
    rw [hexp_H.1]
    have hprod_exp : (∏ ψ : G →* Multiplicative QZ, New.eulerProd (K := F) (a ψ) x) =
        Complex.exp (- ∑' v : FinPlace F,
          ∑ ψ : G →* Multiplicative QZ, Complex.log (1 + -(a ψ v * (v.q : ℂ) ^ (-(x : ℂ))))) := by
      have h1 : (∏ ψ : G →* Multiplicative QZ, New.eulerProd (K := F) (a ψ) x) =
          Complex.exp (- ∑ ψ : G →* Multiplicative QZ,
            ∑' v : FinPlace F, Complex.log (1 + -(a ψ v * (v.q : ℂ) ^ (-(x : ℂ))))) := by
        rw [← Finset.sum_neg_distrib, Complex.exp_sum]
        exact Finset.prod_congr rfl fun ψ _ ↦ (hexp_ψ ψ).1
      rw [h1]
      congr 2
      exact (Summable.tsum_finsetSum fun ψ _ ↦ (hexp_ψ ψ).2.1).symm
    rw [hprod_exp]
    congr 2
    -- Group `∑' w : FinPlace H, log (1 + -(w.q ^ (-x)))` by fibers `w.below F = v`.
    have hfiber (v : FinPlace F) :
        (∑ ψ : G →* Multiplicative QZ, Complex.log (1 + -(a ψ v * (v.q : ℂ) ^ (-(x : ℂ))))) =
          ∑' w : {u : FinPlace H // u.below F = v},
            Complex.log (1 + -((w.1.q : ℂ) ^ (-(x : ℂ)))) := by
      obtain ⟨w₀, hw₀, hw₀_below, hID, hφD, hgen, hcard_DI, hcard_GD⟩ :=
        local_galois_subgroup_orders U v
      let I_v : Subgroup G := (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
      let D_v : Subgroup G := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
      let φ : Gal(Ω/F) := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose
      let φ_G : G := QuotientGroup.mk φ
      have hnorm_z : ‖((v.q : ℂ) ^ (-(x : ℂ)))‖ < 1 := by
        have hq_pos : (0 : ℝ) < (v.q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero v.q_ne_zero)
        have hq1 : (1 : ℝ) < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero v.q_ne_zero)]
        simp only [Complex.neg_re, Complex.ofReal_re]
        rw [Real.rpow_neg hq_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq1 (by linarith))
      have hsum_char := sum_log_sub_qzToComplex_of_subgroup I_v D_v hID hφD hgen hnorm_z
      have hsum_match : (∑ ψ : G →* Multiplicative QZ,
          Complex.log (1 + -(a ψ v * (v.q : ℂ) ^ (-(x : ℂ))))) =
          ∑ ψ : G →* Multiplicative QZ,
            if I_v ≤ ψ.ker then Complex.log (1 + -((qzToComplex (ψ φ_G) : ℂ) * (v.q : ℂ) ^ (-(x : ℂ)))) else 0 := by
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        have hiff : I_v ≤ ψ.ker ↔ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) := by
          constructor
          · intro hle g hg
            rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply]
            exact MonoidHom.mem_ker.1 (hle ⟨g, hg, rfl⟩)
          · rintro hle _ ⟨g, hg, rfl⟩
            rw [MonoidHom.mem_ker]
            have := hle hg
            rwa [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply] at this
        by_cases hI : I_v ≤ ψ.ker
        · dsimp only [a]
          rw [ite_eq_left hI, ite_eq_left (hiff.1 hI), pullbackQZChar_apply]
        · dsimp only [a]
          rw [ite_eq_right hI, ite_eq_right (mt hiff.2 hI), zero_mul, neg_zero, add_zero, Complex.log_one]
      rw [hsum_match, hsum_char]
      simp only [← Nat.card_eq_fintype_card]
      rw [hcard_DI, hcard_GD]
      -- Now evaluate the fiber `∑' w : {u : FinPlace H // u.below F = v}, log (1 + -(w.1.q ^ (-x)))`.
      have hfin_fib : ({u : FinPlace H | u.below F = v} : Set (FinPlace H)).Finite := by
        have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) (L := H) (w := w₀)
        rw [hw₀_below] at hefg
        refine Set.finite_of_ncard_ne_zero fun h0 ↦ ?_
        rw [h0, zero_mul] at hefg
        exact Module.finrank_pos.ne hefg
      let : Fintype {u : FinPlace H // u.below F = v} := hfin_fib.fintype
      rw [tsum_fintype]
      have hconst (w : {u : FinPlace H // u.below F = v}) :
          (w.1.q : ℂ) ^ (-(x : ℂ)) = ((v.q : ℂ) ^ (-(x : ℂ))) ^ w₀.asIdeal.inertiaDeg (𝓞 F) := by
        have hw_lies : w.1.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal w.2.symm⟩
        have hw₀_lies : w₀.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw₀_below.symm⟩
        have hf_eq : w.1.asIdeal.inertiaDeg (𝓞 F) = w₀.asIdeal.inertiaDeg (𝓞 F) := by
          rw [← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.1.asIdeal Gal(H/F),
            ← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w₀.asIdeal Gal(H/F)]
        have hq_eq : w.1.q = v.q ^ w₀.asIdeal.inertiaDeg (𝓞 F) := by
          rw [← hf_eq]
          exact (absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal).symm
        rw [hq_eq, Nat.cast_pow]
        have hq_nn : (0 : ℝ) ≤ (v.q : ℝ) := Nat.cast_nonneg _
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (pow_nonneg hq_nn _), ← Complex.ofReal_cpow hq_nn,
          ← Complex.ofReal_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn, ← Real.rpow_natCast, ← Real.rpow_mul hq_nn,
          mul_comm]
      have hsum_const : (∑ w : {u : FinPlace H // u.below F = v},
          Complex.log (1 + -((w.1.q : ℂ) ^ (-(x : ℂ))))) =
          (Fintype.card {u : FinPlace H // u.below F = v} : ℂ) *
            Complex.log (1 + -(((v.q : ℂ) ^ (-(x : ℂ))) ^ w₀.asIdeal.inertiaDeg (𝓞 F))) := by
        rw [Finset.sum_congr rfl (fun w _ ↦ by rw [hconst w]), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      rw [hsum_const, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
      rfl
    -- Sum `hfiber` over all `v : FinPlace F` using `tsum_fiberwise`.
    have hsum_H : Summable (fun w : FinPlace H ↦ Complex.log (1 + -((w.q : ℂ) ^ (-(x : ℂ))))) := by
      simpa using hexp_H.2.1
    simp only [one_mul]
    rw [← (hsum_H.hasSum.tsum_fiberwise (fun w : FinPlace H ↦ w.below F)).tsum_eq]
    exact tsum_congr fun v ↦ (hfiber v).symm
  -- Step 2: Extend from `(1, ∞)` to the connected open half-plane `{s : ℂ | 1 < s.re}` by identity theorem.
  intro s hs
  let RHS (z : ℂ) : ℂ :=
    NumberField.dedekindZeta F z *
      ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1),
        QZChar.artinHeckeL (pullbackQZChar U ψ) z
  have hopen1 : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconn1 : IsPreconnected {z : ℂ | (1 : ℝ) < z.re} :=
    (convex_halfSpace_re_gt 1).isPreconnected
  -- Both `dedekindZeta H` and `RHS` are differentiable on `{z | 1 < z.re}` (via `exists_entire_rayHeckeL_ne_zero_of_re_gt` at `⊤`!).
  have hdiff_zeta (K : Type) [Field K] [NumberField K] :
      DifferentiableOn ℂ (NumberField.dedekindZeta K) {z : ℂ | (1 : ℝ) < z.re} := by
    let χ₀ : DedekindZetaZeroFree.RayClassCharacter K ⊤ :=
      { toFun := fun I ↦ if I = ⊥ then 0 else 1
        map_mul' := fun I J ↦ by
          by_cases hI : I = ⊥ <;> by_cases hJ : J = ⊥ <;> simp [hI, hJ]
        map_top' := by simp [top_ne_bot]
        eq_zero_iff' := fun I ↦ by by_cases hI : I = ⊥ <;> simp [hI]
        map_span' := fun α hα _ _ ↦ by simp [Ideal.span_singleton_eq_bot.not.2 hα] }
    have hprin : χ₀.IsPrincipal := fun I hI _ ↦ by simp [χ₀, hI]
    obtain ⟨L, hL_ent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt K top_ne_bot χ₀
    have heq_on : Set.EqOn (NumberField.dedekindZeta K) (fun z ↦ L z / (z - 1)) {z : ℂ | (1 : ℝ) < z.re} := by
      intro z hz
      have hz' : (1 : ℝ) < z.re := hz
      have hz1 : z - 1 ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have h1 := hL_ent.2 z hz'
      rw [ite_eq_left hprin] at h1
      have htsum : (∑' I : Ideal (𝓞 K), χ₀ I * (I.absNorm : ℂ) ^ (-z)) = NumberField.dedekindZeta K z := by
        have hsum := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K hz'
        rw [← hsum.tsum_eq]
        refine tsum_congr fun I ↦ ?_
        by_cases hI : I = ⊥
        · subst hI
          simp [χ₀, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
        · simp [χ₀, hI, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
      rw [htsum] at h1
      dsimp only
      rw [h1, mul_div_cancel_left₀ _ hz1]
    have hdiff_div : DifferentiableOn ℂ (fun z ↦ L z / (z - 1)) {z : ℂ | (1 : ℝ) < z.re} :=
      hL_ent.1.differentiableOn.div (differentiable_id.sub_const 1).differentiableOn fun z hz h0 ↦ by
        have hz' : (1 : ℝ) < z.re := hz
        have := congrArg Complex.re h0; simp at this; linarith
    exact hdiff_div.congr heq_on
  have hdiff_RHS : DifferentiableOn ℂ RHS {z : ℂ | (1 : ℝ) < z.re} := by
    refine (hdiff_zeta F).mul (Differentiable.differentiableOn ?_)
    exact differentiable_finset_prod _ _ fun ψ _ ↦ QZChar.differentiable_artinHeckeL _
  -- Real half-line `(1, ∞)` accumulates at `2`, so identity theorem (`eqOn_of_preconnected_of_frequently_eq`) applies.
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), NumberField.dedekindZeta H z = RHS z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let r : ℝ := 2 + min (ε / 2) (1 / 2)
    have hr_gt2 : 2 < r := by dsimp [r]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
    refine ⟨(r : ℂ), ?_, hreal r (by linarith), Set.mem_compl_singleton_iff.2 (by exact_mod_cast (ne_of_gt hr_gt2))⟩
    rw [Metric.mem_ball, Complex.dist_eq, show (r : ℂ) - 2 = ((r - 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have : r - 2 ≤ ε / 2 := by dsimp [r]; linarith [min_le_left (ε / 2) (1 / 2)]
    linarith
  have h_an1 := (hdiff_zeta H).analyticOnNhd hopen1
  have h_an2 := hdiff_RHS.analyticOnNhd hopen1
  exact h_an1.eqOn_of_preconnected_of_frequently_eq h_an2 hconn1
    (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num) hfreq hs

/-- **Abelian CM Dedekind zeta minus-part factorisation:**
if `H` is a CM field abelian over a subfield `F` (`U ≤ Gal(Ω/F)` open normal cutting out `H`),
and `c ∈ Gal(Ω/F) ⧸ U` cuts out `H⁺ = maximalRealSubfield H` (via `U_plus` = preimage of `⟨c⟩`),
then for every `s : ℂ` with `1 < s.re`:
`dedekindZeta H s = dedekindZeta H⁺ s * ∏ ψ with ψ c ≠ 1, (pullbackQZChar U ψ).artinHeckeL s`. -/
theorem dedekindZeta_cm_eq_mul_prod_odd_artinHeckeL {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta H s =
        NumberField.dedekindZeta (maximalRealSubfield H) s *
          ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
            QZChar.artinHeckeL (pullbackQZChar U ψ) s := by
  intro hFinG hFintypeHom
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  let Gplus := Gal(Ω/F) ⧸ U_plus.toSubgroup
  have hU_le : U.toSubgroup ≤ U_plus.toSubgroup := by
    rw [hU_plus]
    intro g hg
    change QuotientGroup.mk g ∈ Subgroup.zpowers c
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact Subgroup.one_mem _
  let qMap : G →* Gplus := QuotientGroup.map U.toSubgroup U_plus.toSubgroup (MonoidHom.id _) hU_le
  have hqMap_surj : Function.Surjective qMap := by
    intro y
    induction y using QuotientGroup.induction_on with
    | H g => exact ⟨QuotientGroup.mk g, rfl⟩
  have : IsMulCommutative Gplus := ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := hqMap_surj x
    obtain ⟨b, rfl⟩ := hqMap_surj y
    rw [← map_mul, mul_comm, map_mul]⟩⟩
  let : Finite Gplus := U_plus.toSubgroup.quotient_finite_of_isOpen U_plus.isOpen'
  let : Fintype (Gplus →* Multiplicative QZ) := Fintype.ofFinite _
  have hqMap_ker : qMap.ker = Subgroup.zpowers c := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (s := U_plus.toSubgroup) g = 1 ↔ _
      rw [QuotientGroup.eq_one_iff g, hU_plus]
      rfl
  intro s hs
  have hH_s := dedekindZeta_eq_mul_prod_artinHeckeL (F := F) (H := H) U s hs
  have hHp_s := dedekindZeta_eq_mul_prod_artinHeckeL (F := F) (H := maximalRealSubfield H) U_plus s hs
  -- The exact same algebraic split works directly at ANY `s` with `1 < s.re`!
  have heven_eq_s :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1 ∧ ψ c = 1),
          QZChar.artinHeckeL (pullbackQZChar U ψ) s) =
        ∏ η ∈ Finset.univ.filter (fun η : Gplus →* Multiplicative QZ ↦ η ≠ 1),
          QZChar.artinHeckeL (pullbackQZChar U_plus η) s := by
    refine Finset.prod_bij
      (fun ψ hψ ↦ (QuotientGroup.lift qMap.ker ψ (fun y hy ↦ by
          rw [hqMap_ker] at hy
          obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
          rw [MonoidHom.mem_ker, map_zpow, (Finset.mem_filter.1 hψ).2.2, one_zpow])).comp
        (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).symm.toMonoidHom)
      (fun ψ hψ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h1 ↦ (Finset.mem_filter.1 hψ).2.1 <| by
        refine MonoidHom.ext fun g ↦ ?_
        have h2 := DFunLike.congr_fun h1 (qMap g)
        have h3 : (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).symm (qMap g) =
            QuotientGroup.mk g := by
          apply (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).injective
          rw [MulEquiv.apply_symm_apply]; rfl
        simpa [h3] using h2⟩)
      (fun ψ₁ _ ψ₂ _ heq ↦ MonoidHom.ext fun g ↦ by
        have h2 := DFunLike.congr_fun heq (qMap g)
        have h3 : (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).symm (qMap g) =
            QuotientGroup.mk g := by
          apply (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).injective
          rw [MulEquiv.apply_symm_apply]; rfl
        simpa [h3] using h2)
      (fun η hη ↦ ⟨η.comp qMap,
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          fun h1 ↦ (Finset.mem_filter.1 hη).2 (MonoidHom.ext fun y ↦ by
            obtain ⟨g, rfl⟩ := hqMap_surj y
            exact DFunLike.congr_fun h1 g),
          by
            have hc : qMap c = 1 := MonoidHom.mem_ker.1 (hqMap_ker.symm ▸ Subgroup.mem_zpowers c)
            rw [MonoidHom.comp_apply, hc, map_one]⟩,
        MonoidHom.ext fun y ↦ by
          obtain ⟨g, rfl⟩ := hqMap_surj y
          have h3 : (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).symm (qMap g) =
              QuotientGroup.mk g := by
            apply (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).injective
            rw [MulEquiv.apply_symm_apply]; rfl
          simp [h3]⟩)
      (fun ψ _ ↦ by
        congr 1
        apply Subtype.ext
        funext g
        have h3 : (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).symm (qMap (QuotientGroup.mk g)) =
            QuotientGroup.mk (QuotientGroup.mk g) := by
          apply (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).injective
          rw [MulEquiv.apply_symm_apply]; rfl
        dsimp only [pullbackQZChar]
        rw [show (QuotientGroup.mk (s := U_plus.toSubgroup) g) = qMap (QuotientGroup.mk g) from rfl]
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h3, QuotientGroup.lift_mk])
  have hsplit_odd_s :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1),
          QZChar.artinHeckeL (pullbackQZChar U ψ) s) =
        (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1 ∧ ψ c = 1),
            QZChar.artinHeckeL (pullbackQZChar U ψ) s) *
          (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1),
            QZChar.artinHeckeL (pullbackQZChar U ψ) s) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not
      (s := Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1))
      (p := fun ψ : G →* Multiplicative QZ ↦ ψ c = 1)
      (f := fun ψ ↦ QZChar.artinHeckeL (pullbackQZChar U ψ) s)
    have ha : (Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1)).filter (fun ψ ↦ ψ c = 1) =
        Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1 ∧ ψ c = 1) := by
      ext ψ; simp
    have hb : (Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ ≠ 1)).filter (fun ψ ↦ ¬ ψ c = 1) =
        Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1) := by
      ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hne h1; exact hne (by simp [h1])
    rw [ha, hb] at h1
    exact h1.symm
  rw [hH_s, hsplit_odd_s, heven_eq_s, ← mul_assoc, ← hHp_s]

/-- **Unconditional H5.3 odd-character `L(0, ψ)` product identity (discharging BOTH `h_res` and
`h_fe` of `New.BrumerStark.odd_L_zero_prod_eq_relativeClassNumber` with ZERO Conductor–Discriminant):**
for every CM field `H` abelian over `F` (`U ≤ Gal(Ω/F)` open normal cutting out `H`, `c` cutting out
`H⁺ = maximalRealSubfield H`),
`∏_{ψ odd} L_F(0, ψ) = (√(|discr H| / |discr H⁺|) / π ^ [H⁺ : ℚ]) * (Res ζ_H / Res ζ_{H⁺})`.
Next consumer: `New.BrumerStark.odd_L_zero_prod_eq_relativeClassNumber` and
`New.BrumerStark.pow_factorization_eq_card_classGroupMinusPPart` (`ClassGroupMinusPart.lean`). -/
theorem prod_odd_artinHeckeL_zero_eq {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
        QZChar.artinHeckeL (pullbackQZChar U ψ) 0) =
      ((Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
            ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ)) /
          Real.pi ^ Module.finrank ℚ (maximalRealSubfield H) *
        (NumberField.dedekindZeta_residue H /
          NumberField.dedekindZeta_residue (maximalRealSubfield H)) : ℝ) : ℂ) := by
  intro _ _
  have hdiff : Differentiable ℂ (fun s : ℂ ↦
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
        QZChar.artinHeckeL (pullbackQZChar U ψ) s) :=
    differentiable_finset_prod _ _ fun ψ _ ↦ QZChar.differentiable_artinHeckeL _
  exact cm_entireQuotient_zero_eq H hdiff.differentiableOn
    (dedekindZeta_cm_eq_mul_prod_odd_artinHeckeL U c U_plus hU_plus)

/-- Companion `s = 1` evaluation: `∏_{ψ odd} L_F(1, ψ) = Res ζ_H / Res ζ_{H⁺}`.
Next consumer: `New.BrumerStark.odd_L_zero_prod_eq_relativeClassNumber` (`AnalyticClassNumberMinus.lean`). -/
theorem prod_odd_artinHeckeL_one_eq {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
        QZChar.artinHeckeL (pullbackQZChar U ψ) 1) =
      ((NumberField.dedekindZeta_residue H /
          NumberField.dedekindZeta_residue (maximalRealSubfield H) : ℝ) : ℂ) := by
  intro _ _
  have hdiff : Differentiable ℂ (fun s : ℂ ↦
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
        QZChar.artinHeckeL (pullbackQZChar U ψ) s) :=
    differentiable_finset_prod _ _ fun ψ _ ↦ QZChar.differentiable_artinHeckeL _
  exact cm_entireQuotient_one_eq H hdiff.continuous.continuousAt
    (dedekindZeta_cm_eq_mul_prod_odd_artinHeckeL U c U_plus hU_plus)

/-- Direct real-valued `H5` reflection bundle for `New.BrumerStark.odd_L_zero_prod_eq_relativeClassNumber`
and `New.BrumerStark.pow_factorization_eq_card_classGroupMinusPPart`: packages `L1`, `L0`, positivity,
zero imaginary part, `h_res`, and `h_fe` with `.natAbs` matching `AnalyticClassNumberMinus.lean`
and `ClassGroupMinusPart.lean` verbatim. -/
theorem prod_odd_artinHeckeL_zero_and_one_real {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    let P0 : ℂ := ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
      QZChar.artinHeckeL (pullbackQZChar U ψ) 0
    let P1 : ℂ := ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
      QZChar.artinHeckeL (pullbackQZChar U ψ) 1
    P0.im = 0 ∧ P1.im = 0 ∧ 0 < P0.re ∧
      P1.re = NumberField.dedekindZeta_residue H /
        NumberField.dedekindZeta_residue (maximalRealSubfield H) ∧
      P0.re = Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
          ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ)) /
        Real.pi ^ Module.finrank ℚ (maximalRealSubfield H) * P1.re := by
  intro _ _ P0 P1
  have h0 := prod_odd_artinHeckeL_zero_eq U c U_plus hU_plus
  have h1 := prod_odd_artinHeckeL_one_eq U c U_plus hU_plus
  have hP0_im : P0.im = 0 := by
    dsimp only [P0]; rw [h0, Complex.ofReal_im]
  have hP1_im : P1.im = 0 := by
    dsimp only [P1]; rw [h1, Complex.ofReal_im]
  have hP1_re : P1.re = NumberField.dedekindZeta_residue H /
      NumberField.dedekindZeta_residue (maximalRealSubfield H) := by
    dsimp only [P1]; rw [h1, Complex.ofReal_re]
  have hP0_re : P0.re = Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
      ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ)) /
      Real.pi ^ Module.finrank ℚ (maximalRealSubfield H) * P1.re := by
    dsimp only [P0]; rw [h0, Complex.ofReal_re, hP1_re]
  have hP0_pos : 0 < P0.re := by
    have hdiff : Differentiable ℂ (fun s : ℂ ↦
        ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
          QZChar.artinHeckeL (pullbackQZChar U ψ) s) :=
      differentiable_finset_prod _ _ fun ψ _ ↦ QZChar.differentiable_artinHeckeL _
    exact (cm_entireQuotient_zero_re_pos H hdiff.differentiableOn
      (dedekindZeta_cm_eq_mul_prod_odd_artinHeckeL U c U_plus hU_plus)).1
  exact ⟨hP0_im, hP1_im, hP0_pos, hP1_re, hP0_re⟩

/-- **Global unramified odd-character smoothing product identity (for `H5.4`, DK Lemma 2.1 (22)–(23)):**
for any CM field `H` abelian over `F` (`U`, `c`, `U_plus`), any finite place `v : FinPlace F`
unramified in `H / F` (`inertiaGroup Gal(Ω/F) (placeOver v) ≤ U.toSubgroup`), and ANY `z : ℂ`
(in particular `z = (v.q : ℂ)` for `𝔮`-smoothing):
`(∏_{ψ odd} (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal * z)) * (1 - z ^ f⁺) ^ g⁺ = (1 - z ^ f) ^ g`,
where `f, g` (resp. `f⁺, g⁺`) are the inertia degree and splitting count above `v` in `H` (resp. `H⁺`).
Next consumer: `New.BrumerStark.smoothed_odd_L_zero_prod_eq` & `New.BrumerStark.ClassGroupMinusPart`. -/
theorem prod_odd_smoothing_mul_even_of_unramified {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : FinPlace F} (hv_unr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ U.toSubgroup) (z : ℂ) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∃ (w₀ : FinPlace H) (w₀p : FinPlace (maximalRealSubfield H)),
      w₀.below F = v ∧ w₀p.below F = v ∧
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
          (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal * z)) *
        (1 - z ^ w₀p.asIdeal.inertiaDeg (𝓞 F)) ^
          {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard =
        (1 - z ^ w₀.asIdeal.inertiaDeg (𝓞 F)) ^ {u : FinPlace H | u.below F = v}.ncard := by
  intro hFinG hFintypeHom
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  let C : Subgroup G := Subgroup.zpowers c
  let φ : Gal(Ω/F) := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose
  have hφ : IsFrob (placeOver v) v.q φ := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose_spec
  let φ_G : G := QuotientGroup.mk φ
  let φbar : G ⧸ C := QuotientGroup.mk φ_G
  obtain ⟨w₀, -, hw₀_below, -, hφD, hgen, hcard_DI, hcard_GD⟩ := local_galois_subgroup_orders U v
  obtain ⟨w₀p, -, hw₀p_below, -, hφDp, hgenp, hcard_DIp, hcard_GDp⟩ := local_galois_subgroup_orders U_plus v
  -- Unramifiedness kills `I_v` in both `G` and `Gplus`.
  have hI_bot : (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup) = ⊥ := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_bot]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (QuotientGroup.eq_one_iff g).2 (hv_unr hg)
    · rintro rfl
      exact ⟨1, (inertiaGroup Gal(Ω/F) (placeOver v)).one_mem, map_one _⟩
  have hU_le : U.toSubgroup ≤ U_plus.toSubgroup := by
    rw [hU_plus]
    intro g hg
    change QuotientGroup.mk g ∈ C
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact C.one_mem
  have hIp_bot : (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup) = ⊥ := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_bot]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (QuotientGroup.eq_one_iff g).2 (hU_le (hv_unr hg))
    · rintro rfl
      exact ⟨1, (inertiaGroup Gal(Ω/F) (placeOver v)).one_mem, map_one _⟩
  -- Hence `D_v = Subgroup.zpowers φ_G` in `G` and `D_v^+ = Subgroup.zpowers φ_{G^+}` in `G^+`.
  have hD_eq : (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup) =
      Subgroup.zpowers φ_G := by
    let D_v := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
    apply le_antisymm
    · intro x hx
      have hmem : QuotientGroup.mk (s := ((inertiaGroup Gal(Ω/F) (placeOver v)).map
          (QuotientGroup.mk' U.toSubgroup)).subgroupOf D_v) (⟨x, hx⟩ : D_v) ∈
          Subgroup.zpowers (QuotientGroup.mk (s := ((inertiaGroup Gal(Ω/F) (placeOver v)).map
            (QuotientGroup.mk' U.toSubgroup)).subgroupOf D_v) ⟨φ_G, hφD⟩) := by
        rw [hgen]; trivial
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hmem
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
      have h1 : (((⟨φ_G, hφD⟩ : D_v) ^ n)⁻¹ * ⟨x, hx⟩ : D_v).1 ∈ (⊥ : Subgroup G) := by
        rw [← hI_bot]; exact hn
      have h2 : (φ_G ^ n)⁻¹ * x = 1 := Subgroup.mem_bot.1 h1
      have h3 : x = φ_G ^ n := eq_of_inv_mul_eq_one h2 |>.symm
      exact Subgroup.mem_zpowers_iff.2 ⟨n, h3.symm⟩
    · exact Subgroup.zpowers_le.2 hφD
  have hf_eq : orderOf φ_G = w₀.asIdeal.inertiaDeg (𝓞 F) := by
    let I_v := (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
    let D_v := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
    have hcard_I : Nat.card (I_v.subgroupOf D_v) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (Subtype.ext (by
        have h1 : x.1 ∈ (⊥ : Subgroup G) := hI_bot ▸ hx
        have h2 : y.1 ∈ (⊥ : Subgroup G) := hI_bot ▸ hy
        rw [Subgroup.mem_bot.1 h1, Subgroup.mem_bot.1 h2]))⟩, ⟨⟨1, OneMemClass.one_mem _⟩⟩⟩
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (I_v.subgroupOf D_v)
    rw [hcard_I, mul_one] at hlag
    calc orderOf φ_G
        = Nat.card (Subgroup.zpowers φ_G) := (Nat.card_zpowers φ_G).symm
      _ = Nat.card D_v := by rw [← hD_eq]
      _ = Nat.card (D_v ⧸ I_v.subgroupOf D_v) := hlag
      _ = w₀.asIdeal.inertiaDeg (𝓞 F) := hcard_DI
  have hg_eq : Fintype.card (G ⧸ Subgroup.zpowers φ_G) = {u : FinPlace H | u.below F = v}.ncard := by
    rw [← Nat.card_eq_fintype_card, ← hD_eq, hcard_GD]
  -- Identify `G ⧸ C ≃* Gplus` sending `φbar ↦ QuotientGroup.mk φ`.
  let Gplus := Gal(Ω/F) ⧸ U_plus.toSubgroup
  let qMap : G →* Gplus := QuotientGroup.map U.toSubgroup U_plus.toSubgroup (MonoidHom.id _) hU_le
  have hqMap_surj : Function.Surjective qMap := by
    intro y; induction y using QuotientGroup.induction_on with | H g => exact ⟨QuotientGroup.mk g, rfl⟩
  have hqMap_ker : qMap.ker = C := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (s := U_plus.toSubgroup) g = 1 ↔ _
      rw [QuotientGroup.eq_one_iff g, hU_plus]
      rfl
  let ePlus : (G ⧸ C) ≃* Gplus :=
    (QuotientGroup.quotientMulEquivOfEq hqMap_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj)
  have hePlus_φ : ePlus φbar = QuotientGroup.mk (s := U_plus.toSubgroup) φ := rfl
  have hDp_eq : (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup) =
      Subgroup.zpowers (QuotientGroup.mk (s := U_plus.toSubgroup) φ) := by
    let Dp := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)
    have : ((inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)).subgroupOf Dp |>.Normal :=
      normal_inertia_subgroupOf_decomp U_plus v
    let φp : Gplus := QuotientGroup.mk (s := U_plus.toSubgroup) φ
    apply le_antisymm
    · intro x hx
      have hmem : QuotientGroup.mk (s := ((inertiaGroup Gal(Ω/F) (placeOver v)).map
          (QuotientGroup.mk' U_plus.toSubgroup)).subgroupOf Dp) (⟨x, hx⟩ : Dp) ∈
          Subgroup.zpowers (QuotientGroup.mk (s := ((inertiaGroup Gal(Ω/F) (placeOver v)).map
            (QuotientGroup.mk' U_plus.toSubgroup)).subgroupOf Dp) ⟨φp, hφDp⟩) := by
        rw [hgenp]; trivial
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hmem
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
      have h1 : (((⟨φp, hφDp⟩ : Dp) ^ n)⁻¹ * ⟨x, hx⟩ : Dp).1 ∈ (⊥ : Subgroup Gplus) := by
        rw [← hIp_bot]; exact hn
      have h2 : (φp ^ n)⁻¹ * x = 1 := Subgroup.mem_bot.1 h1
      have h3 : x = φp ^ n := eq_of_inv_mul_eq_one h2 |>.symm
      exact Subgroup.mem_zpowers_iff.2 ⟨n, h3.symm⟩
    · exact Subgroup.zpowers_le.2 hφDp
  have hfp_eq : orderOf φbar = w₀p.asIdeal.inertiaDeg (𝓞 F) := by
    let Ip := (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)
    let Dp := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)
    have hcard_Ip : Nat.card (Ip.subgroupOf Dp) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (Subtype.ext (by
        have h1 : x.1 ∈ (⊥ : Subgroup Gplus) := hIp_bot ▸ hx
        have h2 : y.1 ∈ (⊥ : Subgroup Gplus) := hIp_bot ▸ hy
        rw [Subgroup.mem_bot.1 h1, Subgroup.mem_bot.1 h2]))⟩, ⟨⟨1, OneMemClass.one_mem _⟩⟩⟩
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ip.subgroupOf Dp)
    rw [hcard_Ip, mul_one] at hlag
    have h1 : orderOf φbar = orderOf (QuotientGroup.mk (s := U_plus.toSubgroup) φ) := by
      rw [← hePlus_φ]; exact (MulEquiv.orderOf_eq ePlus φbar).symm
    calc orderOf φbar
        = orderOf (QuotientGroup.mk (s := U_plus.toSubgroup) φ) := h1
      _ = Nat.card (Subgroup.zpowers (QuotientGroup.mk (s := U_plus.toSubgroup) φ)) :=
          (Nat.card_zpowers _).symm
      _ = Nat.card Dp := by rw [← hDp_eq]
      _ = Nat.card (Dp ⧸ Ip.subgroupOf Dp) := hlag
      _ = w₀p.asIdeal.inertiaDeg (𝓞 F) := hcard_DIp
  have hgp_eq : Fintype.card ((G ⧸ C) ⧸ Subgroup.zpowers φbar) =
      {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard := by
    rw [← Nat.card_eq_fintype_card, ← hcard_GDp]
    let Dp := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)
    have hlag1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers φbar)
    have hlag2 := Subgroup.card_eq_card_quotient_mul_card_subgroup Dp
    have hcard_Geq : Nat.card (G ⧸ C) = Nat.card Gplus := Nat.card_congr ePlus.toEquiv
    have hcard_Deq : Nat.card (Subgroup.zpowers φbar) = Nat.card Dp := by
      dsimp only [Dp]
      rw [Nat.card_zpowers, hDp_eq, Nat.card_zpowers, ← hePlus_φ]
      exact (MulEquiv.orderOf_eq ePlus φbar).symm
    have hpos : 0 < Nat.card Dp := by
      rw [← hcard_Deq, Nat.card_zpowers]
      exact orderOf_pos φbar
    rw [hcard_Geq, hcard_Deq] at hlag1
    exact Nat.eq_of_mul_eq_mul_right hpos (hlag1.symm.trans hlag2)
  -- Finally match `QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal = qzToComplex (ψ φ_G)` and apply `prod_odd_sub_qzToComplex_mul_even`.
  have hmatch : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1),
      (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal * z)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1),
        (1 - (qzToComplex (ψ φ_G) : ℂ) * z) := by
    refine Finset.prod_congr rfl fun ψ _ ↦ ?_
    have hunr_ψ : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) := by
      intro g hg
      rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply,
        (QuotientGroup.eq_one_iff g).2 (hv_unr hg), map_one]
    rw [QZChar.artinHeckeChar_prime_of_unramified _ hunr_ψ hφ, pullbackQZChar_apply]
  refine ⟨w₀, w₀p, hw₀_below, hw₀p_below, ?_⟩
  rw [hmatch, ← hf_eq, ← hg_eq, ← hfp_eq, ← hgp_eq]
  exact prod_odd_sub_qzToComplex_mul_even c φ_G z

/-- **Global unramified inert (`v ∈ Σ_c`) Euler-factor depletion at `z = 1`:**
if `c * c = 1`, `c ≠ 1`, `v` is unramified in `H / F`, and `c` lies in the decomposition group of `v`
(so `v` does not split from the fixed field of `c` to `H`), then
`∏_{ψ odd} (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal) = (2 : ℂ) ^ #{w | v}`.
Next consumer: `New.BrumerStark.DyadicCounting` & dyadic `H5` (DKSW Lemma 2.12). -/
theorem prod_odd_depletion_eq_two_pow_of_unramified_inert {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    {v : FinPlace F} (hv_unr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ U.toSubgroup)
    (hinert : c ∈ (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
      (2 : ℂ) ^ {u : FinPlace H | u.below F = v}.ncard := by
  intro hFinG hFintypeHom
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  let φ : Gal(Ω/F) := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose
  have hφ : IsFrob (placeOver v) v.q φ := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose_spec
  let φ_G : G := QuotientGroup.mk φ
  obtain ⟨-, -, -, -, hφD, hgen, -, hcard_GD⟩ := local_galois_subgroup_orders U v
  have hI_bot : (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup) = ⊥ := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_bot]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact (QuotientGroup.eq_one_iff g).2 (hv_unr hg)
    · rintro rfl; exact ⟨1, (inertiaGroup Gal(Ω/F) (placeOver v)).one_mem, map_one _⟩
  have hD_eq : (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup) =
      Subgroup.zpowers φ_G := by
    let D_v := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
    apply le_antisymm
    · intro x hx
      have hmem : QuotientGroup.mk (s := ((inertiaGroup Gal(Ω/F) (placeOver v)).map
          (QuotientGroup.mk' U.toSubgroup)).subgroupOf D_v) (⟨x, hx⟩ : D_v) ∈
          Subgroup.zpowers (QuotientGroup.mk (s := ((inertiaGroup Gal(Ω/F) (placeOver v)).map
            (QuotientGroup.mk' U.toSubgroup)).subgroupOf D_v) ⟨φ_G, hφD⟩) := by
        rw [hgen]; trivial
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hmem
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
      have h1 : (((⟨φ_G, hφD⟩ : D_v) ^ n)⁻¹ * ⟨x, hx⟩ : D_v).1 ∈ (⊥ : Subgroup G) := by
        rw [← hI_bot]; exact hn
      have h2 : (φ_G ^ n)⁻¹ * x = 1 := Subgroup.mem_bot.1 h1
      exact Subgroup.mem_zpowers_iff.2 ⟨n, (eq_of_inv_mul_eq_one h2)⟩
    · exact Subgroup.zpowers_le.2 hφD
  have hc_mem : c ∈ Subgroup.zpowers φ_G := hD_eq ▸ hinert
  have hg_eq : Fintype.card (G ⧸ Subgroup.zpowers φ_G) = {u : FinPlace H | u.below F = v}.ncard := by
    rw [← Nat.card_eq_fintype_card, ← hD_eq, hcard_GD]
  have hg_eq_plus := (involution_order_index_cases hc2 hc1 φ_G).2 hc_mem |>.2
  have hmatch : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1),
      (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1),
        (1 - (qzToComplex (ψ φ_G) : ℂ)) := by
    refine Finset.prod_congr rfl fun ψ _ ↦ ?_
    have hunr_ψ : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) := by
      intro g hg
      rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply,
        (QuotientGroup.eq_one_iff g).2 (hv_unr hg), map_one]
    rw [QZChar.artinHeckeChar_prime_of_unramified _ hunr_ψ hφ, pullbackQZChar_apply]
  rw [hmatch, ← hg_eq, hg_eq_plus]
  exact prod_odd_one_sub_qzToComplex_of_mem_zpowers hc2 hc1 hc_mem

/-- **Ramified odd-character depletion at `z = 1`:**
if `c` lies in the inertia image `I_v` of `v : FinPlace F` in `Gal(Ω/F) ⧸ U`, then every odd
character `ψ` is ramified at `v`, so `∏_{ψ odd} (1 - artinHeckeChar ψ v) = 1`.
Next consumer: `New.BrumerStark.DyadicAnalyticClassNumber` (DKSW Lemmas 2.12–2.13 at ramified `v ∣ 2`). -/
theorem prod_odd_depletion_eq_one_of_mem_inertia {F : Type} [Field F] [EmbeddedNumberField F]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} {v : FinPlace F}
    (hram : c ∈ (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) = 1 := by
  intro hFinG hFintypeHom
  obtain ⟨g₀, hg₀I, hg₀c⟩ := hram
  refine Finset.prod_eq_one fun ψ hψ ↦ ?_
  have hnot_le : ¬ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) := by
    intro hle
    have hg₀_ker : g₀ ∈ QZChar.ker (pullbackQZChar U ψ) := hle hg₀I
    have h1 : ψ c = 1 := by
      rw [← hg₀c]
      change QZChar.toHom (pullbackQZChar U ψ) g₀ = 1
      rw [QZChar.toHom_apply, ofAdd_eq_one]
      exact (QZChar.mem_ker_iff _).1 hg₀_ker
    exact (Finset.mem_filter.1 hψ).2 h1
  rw [QZChar.artinHeckeChar_prime_of_ramified _ hnot_le, sub_zero]

/-- **General (possibly ramified in `H / F`!) inert-over-`H⁺` odd-character depletion at `z = 1`:**
if `c * c = 1`, `c ∈ D_v`, and `c ∉ I_v` (so `v` is inert in `H / H⁺` even when `v` is ramified
in `H⁺ / F`, e.g. `v ∣ 2` in `layerField 2 E b`), then
`∏_{ψ odd} (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal) = (2 : ℂ) ^ #{w | v}`.
Next consumer: `New.BrumerStark.DyadicAnalyticClassNumber` (DKSW Lemmas 2.12–2.13). -/
theorem prod_odd_depletion_eq_two_pow_of_mem_decomp_notMem_inertia {F H : Type} [Field F]
    [EmbeddedNumberField F] [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω]
    [IsGalois F H] (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) {v : FinPlace F}
    (hD : c ∈ (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup))
    (hI : c ∉ (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
      (2 : ℂ) ^ {u : FinPlace H | u.below F = v}.ncard := by
  intro hFinG hFintypeHom
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  let I_v : Subgroup G := (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
  let D_v : Subgroup G := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
  let φ : Gal(Ω/F) := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose
  have hφ : IsFrob (placeOver v) v.q φ := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose_spec
  let φ_G : G := QuotientGroup.mk φ
  obtain ⟨-, -, -, hID, hφD, hgen, -, hcard_GD⟩ := local_galois_subgroup_orders U v
  let Gbar := G ⧸ I_v
  let : CommGroup Gbar := QuotientGroup.Quotient.commGroup I_v
  let : Fintype Gbar := Fintype.ofFinite Gbar
  let : Fintype (Gbar →* Multiplicative QZ) := Fintype.ofFinite _
  let cbar : Gbar := QuotientGroup.mk c
  let φbar : Gbar := QuotientGroup.mk φ_G
  have hcbar2 : cbar * cbar = 1 := by
    change QuotientGroup.mk (c * c) = 1; rw [hc2, QuotientGroup.mk_one]
  have hcbar1 : cbar ≠ 1 := fun h1 ↦ hI ((QuotientGroup.eq_one_iff c).1 h1)
  -- `D_v.map (mk' I_v) = zpowers φbar` and `cbar ∈ zpowers φbar`.
  have hDbar_eq : D_v.map (QuotientGroup.mk' I_v) = Subgroup.zpowers φbar := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hmem : QuotientGroup.mk (s := I_v.subgroupOf D_v) (⟨x, hx⟩ : D_v) ∈
          Subgroup.zpowers (QuotientGroup.mk (s := I_v.subgroupOf D_v) ⟨φ_G, hφD⟩) := by
        rw [hgen]; trivial
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hmem
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
      have h1 : (φ_G ^ n)⁻¹ * x ∈ I_v := hn
      refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
      change QuotientGroup.mk (φ_G ^ n) = QuotientGroup.mk x
      exact (QuotientGroup.eq).2 h1
    · exact Subgroup.zpowers_le.2 ⟨φ_G, hφD, rfl⟩
  have hcbar_mem : cbar ∈ Subgroup.zpowers φbar := hDbar_eq ▸ ⟨c, hD, rfl⟩
  -- `[Gbar : zpowers φbar] = [G : D_v] = #{w | v}`.
  have hg_eq : Fintype.card (Gbar ⧸ Subgroup.zpowers φbar) = {u : FinPlace H | u.below F = v}.ncard := by
    rw [← Nat.card_eq_fintype_card, ← hcard_GD, ← hDbar_eq]
    have hker : (QuotientGroup.mk' I_v).ker ≤ D_v := by
      rw [QuotientGroup.ker_mk']; exact hID
    have hcomap : (D_v.map (QuotientGroup.mk' I_v)).comap (QuotientGroup.mk' I_v) = D_v := by
      rw [Subgroup.comap_map_eq_self hker]
    let proj : G →* Gbar ⧸ D_v.map (QuotientGroup.mk' I_v) :=
      (QuotientGroup.mk' _).comp (QuotientGroup.mk' I_v)
    have hproj_surj : Function.Surjective proj :=
      (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective I_v)
    have hproj_ker : proj.ker = D_v := by
      ext g
      change QuotientGroup.mk (s := D_v.map (QuotientGroup.mk' I_v)) (QuotientGroup.mk g) = 1 ↔ g ∈ D_v
      rw [QuotientGroup.eq_one_iff]
      change g ∈ (D_v.map (QuotientGroup.mk' I_v)).comap (QuotientGroup.mk' I_v) ↔ g ∈ D_v
      rw [hcomap]
    exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hproj_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj)).toEquiv).symm
  have hg_eq_plus := (involution_order_index_cases hcbar2 hcbar1 φbar).2 hcbar_mem |>.2
  -- Restrict the product to odd characters unramified at `v` (ramified ones have `artinHeckeChar = 0`, factor `1`).
  have hker_iff (ψ : G →* Multiplicative QZ) :
      inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) ↔ I_v ≤ ψ.ker := by
    constructor
    · rintro hle _ ⟨g, hgI, rfl⟩
      rw [MonoidHom.mem_ker]
      change QZChar.toHom (pullbackQZChar U ψ) g = 1
      rw [QZChar.toHom_apply, ofAdd_eq_one]
      exact (QZChar.mem_ker_iff _).1 (hle hgI)
    · intro hle g hgI
      rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply]
      exact hle ⟨g, hgI, rfl⟩
  have hsplit : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1),
      (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1 ∧ I_v ≤ ψ.ker),
        (1 - (qzToComplex (ψ φ_G) : ℂ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1))
      (p := fun ψ ↦ I_v ≤ ψ.ker)]
    have hram_one : (∏ ψ ∈ (Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1)).filter
        (fun ψ ↦ ¬ I_v ≤ ψ.ker),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) = 1 :=
      Finset.prod_eq_one fun ψ hψ ↦ by
        have hnot : ¬ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) :=
          mt (hker_iff ψ).1 (Finset.mem_filter.1 hψ).2
        rw [QZChar.artinHeckeChar_prime_of_ramified _ hnot, sub_zero]
    rw [hram_one, mul_one, Finset.filter_filter]
    refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
    have hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) :=
      (hker_iff ψ).2 (Finset.mem_filter.1 hψ).2.2
    rw [QZChar.artinHeckeChar_prime_of_unramified _ hunr hφ, pullbackQZChar_apply]
  rw [hsplit]
  -- Reindex unramified odd characters of `G` by odd characters of `Gbar = G ⧸ I_v`.
  have hbij : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦ ψ c ≠ 1 ∧ I_v ≤ ψ.ker),
      (1 - (qzToComplex (ψ φ_G) : ℂ))) =
      ∏ ψbar ∈ Finset.univ.filter (fun ψbar : Gbar →* Multiplicative QZ ↦ ψbar cbar ≠ 1),
        (1 - (qzToComplex (ψbar φbar) : ℂ)) := by
    refine (Finset.prod_bij (fun ψbar _ ↦ ψbar.comp (QuotientGroup.mk' I_v)) ?_ ?_ ?_ ?_).symm
    · intro ψbar hψbar
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hψbar).2, ?_⟩
      intro x hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff x).2 hx, map_one]
    · intro ψ₁ _ ψ₂ _ heq
      refine MonoidHom.ext fun x ↦ ?_
      induction x using QuotientGroup.induction_on with
      | H g => exact DFunLike.congr_fun heq g
    · intro ψ hψ
      obtain ⟨hψc, hψI⟩ := (Finset.mem_filter.1 hψ).2
      refine ⟨QuotientGroup.lift I_v ψ hψI, Finset.mem_filter.2 ⟨Finset.mem_univ _, hψc⟩, ?_⟩
      ext g; rfl
    · intro ψbar _; rfl
  rw [hbij, ← hg_eq, hg_eq_plus]
  exact prod_odd_one_sub_qzToComplex_of_mem_zpowers hcbar2 hcbar1 hcbar_mem

/-- **Unified ramified-or-inert CM-fixed Euler depletion (`H5` / DKSW Lemma 2.12–2.13):**
for any abelian CM extension `H / F` (`U`, `c`, `U_plus`) and any finite place `v : FinPlace F`
whose places above in `H` are all fixed by complex conjugation (`star w = w`, equivalently `c ∈ D_v`),
every place `w` of `H` over `v` satisfies:
`∏_{ψ odd} (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal) = (w.asIdeal.inertiaDeg (𝓞 H⁺) : ℂ) ^ #{u | u.below F = v}`.
Covers BOTH ramified (`f = 1`, product `= 1`) AND inert (`f = 2`, product `= 2 ^ #{w | v}`) places,
including `v ∣ 2` ramified in `H_b = layerField 2 E b / E⁺`. -/
theorem prod_odd_depletion_eq_inertiaDeg_pow_of_cmFixed {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup) (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : FinPlace F} (hfix : ∀ w : FinPlace H, w.below F = v → star w = w) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∀ w : FinPlace H, w.below F = v →
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
          (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
        (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℂ) ^
          {u : FinPlace H | u.below F = v}.ncard) := by
  intro hFinG hFintypeHom w hw
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  let C : Subgroup G := Subgroup.zpowers c
  let I_v : Subgroup G := (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
  let D_v : Subgroup G := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
  obtain ⟨w₀, -, hw₀_below, hID, -, -, hcard_DI, hcard_GD⟩ := local_galois_subgroup_orders U v
  obtain ⟨w₀p, -, hw₀p_below, -, -, -, hcard_DIp, hcard_GDp⟩ := local_galois_subgroup_orders U_plus v
  -- Helper: `H / F` and `H⁺ / F` are Galois so all places above `v` have equal inertia degree.
  have hbelow_trans (u : FinPlace H) : (u.below (maximalRealSubfield H)).below F = u.below F :=
    IsDedekindDomain.HeightOneSpectrum.ext (by
      ext x
      change NumberField.RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x ∈
        (u.below (maximalRealSubfield H)).asIdeal ↔ _
      change NumberField.RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H)
        (NumberField.RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x) ∈ u.asIdeal ↔
        NumberField.RingOfIntegers.mapRingHom (algebraMap F H) x ∈ u.asIdeal
      have hx : NumberField.RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H)
          (NumberField.RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x) =
          NumberField.RingOfIntegers.mapRingHom (algebraMap F H) x :=
        Subtype.ext (IsScalarTower.algebraMap_apply F (maximalRealSubfield H) H x.1).symm
      rw [hx])
  have hf_eq_of_below {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois K L] {u₁ u₂ : FinPlace L} (h : u₁.below K = u₂.below K) :
      u₁.asIdeal.inertiaDeg (𝓞 K) = u₂.asIdeal.inertiaDeg (𝓞 K) := by
    have hq : u₁.q = u₂.q := by
      obtain ⟨σ, hσ⟩ := FinPlace.exists_gal_comap_eq h
      let f : 𝓞 L ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv σ
      have hmap : Ideal.map f.toRingHom (u₁.comap σ.toRingHom).asIdeal = u₁.asIdeal :=
        Ideal.map_comap_of_surjective f.toRingHom f.surjective u₁.asIdeal
      let e := Ideal.quotientEquiv (u₁.comap σ.toRingHom).asIdeal u₁.asIdeal f hmap.symm
      have h1 : (u₁.comap σ.toRingHom).q = u₁.q := by
        change Ideal.absNorm (u₁.comap σ.toRingHom).asIdeal = Ideal.absNorm u₁.asIdeal
        rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
        exact Nat.card_congr e.toEquiv
      have h2 : (u₁.comap σ.toRingHom).q = u₂.q := congrArg FinPlace.q hσ
      exact h1.symm.trans h2
    have h1 := (u₁.below K).asIdeal.absNorm_pow_inertiaDeg u₁.asIdeal
    have h2 := (u₂.below K).asIdeal.absNorm_pow_inertiaDeg u₂.asIdeal
    rw [h] at h1
    exact Nat.pow_right_injective (u₂.below K).one_lt_q (h1.trans (hq.trans h2.symm))
  -- Step 1: `FinPlace.below H⁺` gives a bijection `{u : FinPlace H // u.below F = v} ≃ {u : FinPlace H⁺ // u.below F = v}`.
  have hncard_eq : {u : FinPlace H | u.below F = v}.ncard =
      {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard := by
    let f : {u : FinPlace H // u.below F = v} →
        {u : FinPlace (maximalRealSubfield H) // u.below F = v} :=
      fun u ↦ ⟨u.1.below (maximalRealSubfield H), (hbelow_trans u.1).trans u.2⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h12
        have hbel : u₁.below (maximalRealSubfield H) = u₂.below (maximalRealSubfield H) :=
          congrArg Subtype.val h12
        obtain ⟨σ, hσ⟩ := FinPlace.exists_gal_comap_eq hbel
        have hσ_cases : σ = 1 ∨ σ = IsCMField.complexConj H := by
          have hcard2 : Fintype.card Gal(H / maximalRealSubfield H) = 2 := by
            rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (maximalRealSubfield H) H,
              Algebra.IsQuadraticExtension.finrank_eq_two]
          have hne : IsCMField.complexConj H ≠ 1 := by
            intro h1
            have hall : ∀ x : H, star x = x := fun x ↦ by
              change IsCMField.complexConj H x = x; rw [h1]; rfl
            obtain ⟨φ⟩ := (inferInstance : Nonempty (H →+* ℂ))
            have hreal : ∀ x : H, (φ x).im = 0 := fun x ↦ by
              have h2 := congrArg φ (hall x)
              rw [map_star_complex] at h2
              exact Complex.conj_eq_iff_im.1 h2
            exact (NumberField.InfinitePlace.not_isReal_iff_isComplex.2
              (NumberField.IsTotallyComplex.isComplex (NumberField.InfinitePlace.mk φ)))
              (NumberField.InfinitePlace.isReal_mk_iff.2 (RingHom.ext fun x ↦ by
                have hx := hreal x
                change starRingEnd ℂ (φ x) = φ x
                exact Complex.conj_eq_iff_im.2 hx))
          have hpair : ({1, IsCMField.complexConj H} : Finset Gal(H / maximalRealSubfield H)) = Finset.univ := by
            refine Finset.eq_univ_of_card _ ?_
            rw [Finset.card_pair hne.symm, hcard2]
          have hmem : σ ∈ ({1, IsCMField.complexConj H} : Finset Gal(H / maximalRealSubfield H)) := by
            rw [hpair]; exact Finset.mem_univ σ
          simpa using hmem
        apply Subtype.ext
        change u₁ = u₂
        rcases hσ_cases with rfl | rfl
        · exact (IsDedekindDomain.HeightOneSpectrum.ext (by ext x; rfl)).trans hσ
        · have hstar : u₁.comap (IsCMField.complexConj H).toRingHom = star u₁ :=
            IsDedekindDomain.HeightOneSpectrum.ext (by
              ext x
              change NumberField.RingOfIntegers.mapRingHom (IsCMField.complexConj H).toRingHom x ∈ u₁.asIdeal ↔
                star x ∈ u₁.asIdeal
              have hx : NumberField.RingOfIntegers.mapRingHom (IsCMField.complexConj H).toRingHom x = star x :=
                Subtype.ext (coe_star_ringOfIntegers x).symm
              rw [hx])
          rw [← hσ]
          exact (hfix u₁ hu₁).symm.trans hstar.symm
      · rintro ⟨u, hu⟩
        obtain ⟨w', hw'⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield H) H) u
        have hw'_bel : w'.below (maximalRealSubfield H) = u := hw'
        exact ⟨⟨w', (hbelow_trans w').symm.trans (hw'_bel.symm ▸ hu)⟩, Subtype.ext hw'_bel⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective f hf_bij)
  -- Step 2: deduce `c ∈ D_v` from `[G : D_v] = [Gplus : D_v⁺] = [G : D_v ⊔ C]`.
  let Gplus := Gal(Ω/F) ⧸ U_plus.toSubgroup
  have hU_le : U.toSubgroup ≤ U_plus.toSubgroup := by
    rw [hU_plus]
    intro g hg
    change QuotientGroup.mk g ∈ C
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact C.one_mem
  let : CommGroup Gplus := by
    let : IsMulCommutative Gplus :=
      ⟨⟨fun a b ↦ by
        induction a using QuotientGroup.induction_on with
        | H g₁ =>
          induction b using QuotientGroup.induction_on with
          | H g₂ =>
            have hcomm : (QuotientGroup.mk (s := U.toSubgroup) g₁) *
                (QuotientGroup.mk (s := U.toSubgroup) g₂) =
                (QuotientGroup.mk (s := U.toSubgroup) g₂) *
                (QuotientGroup.mk (s := U.toSubgroup) g₁) :=
              IsMulCommutative.is_comm.comm _ _
            rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at hcomm
            exact (QuotientGroup.eq).2 (hU_le ((QuotientGroup.eq).1 hcomm))⟩⟩
    exact { (inferInstance : Group Gplus) with mul_comm := IsMulCommutative.is_comm.comm }
  let qMap : G →* Gplus := QuotientGroup.map U.toSubgroup U_plus.toSubgroup (MonoidHom.id _) hU_le
  have hqMap_surj : Function.Surjective qMap := fun y ↦ by
    induction y using QuotientGroup.induction_on with | H g => exact ⟨QuotientGroup.mk g, rfl⟩
  have hqMap_ker : qMap.ker = C := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (s := U_plus.toSubgroup) g = 1 ↔ _
      rw [QuotientGroup.eq_one_iff g, hU_plus]
      rfl
  let Dp : Subgroup Gplus := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)
  let Ip : Subgroup Gplus := (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)
  have hDp_eq : Dp = D_v.map qMap := by
    ext y
    simp only [Dp, D_v, Subgroup.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨QuotientGroup.mk g, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
  have hIp_eq : Ip = I_v.map qMap := by
    ext y
    simp only [Ip, I_v, Subgroup.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨QuotientGroup.mk g, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
  have hcard_GDC : Nat.card (G ⧸ (D_v ⊔ C)) = Nat.card (Gplus ⧸ Dp) := by
    let proj : G →* Gplus ⧸ Dp := (QuotientGroup.mk' Dp).comp qMap
    have hproj_surj : Function.Surjective proj := (QuotientGroup.mk'_surjective Dp).comp hqMap_surj
    have hproj_ker : proj.ker = D_v ⊔ C := by
      ext g
      change QuotientGroup.mk (s := Dp) (qMap g) = 1 ↔ g ∈ D_v ⊔ C
      rw [QuotientGroup.eq_one_iff, hDp_eq]
      change g ∈ (D_v.map qMap).comap qMap ↔ g ∈ D_v ⊔ C
      rw [Subgroup.comap_map_eq, hqMap_ker, sup_comm]
    exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hproj_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj)).toEquiv
  have hcD : c ∈ D_v := by
    have hcard_eq : Nat.card (G ⧸ D_v) = Nat.card (G ⧸ (D_v ⊔ C)) := by
      rw [hcard_GD, hncard_eq, ← hcard_GDp, hcard_GDC]
    have hlag1 := Subgroup.card_eq_card_quotient_mul_card_subgroup D_v
    have hlag2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (D_v ⊔ C)
    rw [hcard_eq] at hlag1
    have hpos : 0 < Nat.card (G ⧸ (D_v ⊔ C)) := Nat.card_pos
    have hcard_D : Nat.card D_v = Nat.card (D_v ⊔ C : Subgroup G) :=
      Nat.eq_of_mul_eq_mul_left hpos (hlag1.symm.trans hlag2)
    have hsub_eq : D_v = D_v ⊔ C := by
      have hfin : ((D_v ⊔ C : Subgroup G) : Set G).Finite := Set.toFinite _
      have hsub : (D_v : Set G) ⊆ ((D_v ⊔ C : Subgroup G) : Set G) :=
        SetLike.coe_subset_coe.2 le_sup_left
      exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub (by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hcard_D.ge) hfin)
    have hCle : C ≤ D_v := hsub_eq.symm ▸ le_sup_right
    exact hCle (Subgroup.mem_zpowers c)
  -- Step 3: relate `w.asIdeal.inertiaDeg (𝓞 H⁺)` to `Nat.card rI.ker`.
  have hcard_C : Nat.card C = 2 := by
    rw [Nat.card_zpowers]
    have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, hc2])
    have hne1 : orderOf c ≠ 1 := fun h1 ↦ hc1 (orderOf_eq_one_iff.1 h1)
    have hpos : 0 < orderOf c := orderOf_pos c
    have hle : orderOf c ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hcard_D_Dp : Nat.card D_v = 2 * Nat.card Dp := by
    let rD : D_v →* Dp := (qMap.comp D_v.subtype).codRestrict Dp fun x ↦ hDp_eq ▸ ⟨x.1, x.2, rfl⟩
    have hrD_surj : Function.Surjective rD := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hxD, rfl⟩ := hDp_eq ▸ hy
      exact ⟨⟨x, hxD⟩, Subtype.ext rfl⟩
    have hrD_ker : Nat.card rD.ker = 2 := by
      rw [← hcard_C]
      refine Nat.card_congr
        { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hqMap_ker ▸ (congrArg Subtype.val hx : qMap x = 1)⟩
          invFun := fun ⟨x, hx⟩ ↦
            ⟨⟨x, (Subgroup.zpowers_le.2 hcD) hx⟩, by
              rw [MonoidHom.mem_ker]
              apply Subtype.ext
              exact MonoidHom.mem_ker.1 (show x ∈ qMap.ker from hqMap_ker.symm ▸ hx)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup rD.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective rD hrD_surj).toEquiv, hrD_ker,
      mul_comm] at hlag
    exact hlag
  let rI : I_v →* Ip := (qMap.comp I_v.subtype).codRestrict Ip fun x ↦ hIp_eq ▸ ⟨x.1, x.2, rfl⟩
  have hrI_surj : Function.Surjective rI := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hxI, rfl⟩ := hIp_eq ▸ hy
    exact ⟨⟨x, hxI⟩, Subtype.ext rfl⟩
  have hcard_I_Ip : Nat.card I_v = Nat.card rI.ker * Nat.card Ip := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup rI.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective rI hrI_surj).toEquiv, mul_comm] at hlag
    exact hlag
  have hlag_DI : Nat.card D_v = w₀.asIdeal.inertiaDeg (𝓞 F) * Nat.card I_v := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (I_v.subgroupOf D_v)
    rw [hcard_DI] at h1
    have heqI : Nat.card (I_v.subgroupOf D_v) = Nat.card I_v :=
      Nat.card_congr
        { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hID hx⟩, hx⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rwa [heqI] at h1
  have hlag_DIp : Nat.card Dp = w₀p.asIdeal.inertiaDeg (𝓞 F) * Nat.card Ip := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ip.subgroupOf Dp)
    rw [hcard_DIp] at h1
    have hIDp : Ip ≤ Dp := Subgroup.map_mono (fun g hg ↦ hg.1)
    have heqIp : Nat.card (Ip.subgroupOf Dp) = Nat.card Ip :=
      Nat.card_congr
        { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hIDp hx⟩, hx⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rwa [heqIp] at h1
  have hrel_f : w₀.asIdeal.inertiaDeg (𝓞 F) * Nat.card rI.ker = 2 * w₀p.asIdeal.inertiaDeg (𝓞 F) := by
    have hpos_Ip : 0 < Nat.card Ip := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hpos_Ip
    calc w₀.asIdeal.inertiaDeg (𝓞 F) * Nat.card rI.ker * Nat.card Ip
        = w₀.asIdeal.inertiaDeg (𝓞 F) * (Nat.card rI.ker * Nat.card Ip) := by ring
      _ = w₀.asIdeal.inertiaDeg (𝓞 F) * Nat.card I_v := by rw [← hcard_I_Ip]
      _ = Nat.card D_v := hlag_DI.symm
      _ = 2 * Nat.card Dp := hcard_D_Dp
      _ = 2 * w₀p.asIdeal.inertiaDeg (𝓞 F) * Nat.card Ip := by rw [hlag_DIp]; ring
  have hf_tower : w₀.asIdeal.inertiaDeg (𝓞 F) =
      w₀p.asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) := by
    have hw_f : w.asIdeal.inertiaDeg (𝓞 F) = w₀.asIdeal.inertiaDeg (𝓞 F) :=
      hf_eq_of_below (hw.trans hw₀_below.symm)
    have hwp_below : (w.below (maximalRealSubfield H)).below F = v := (hbelow_trans w).trans hw
    have hwp_f : (w.below (maximalRealSubfield H)).asIdeal.inertiaDeg (𝓞 F) = w₀p.asIdeal.inertiaDeg (𝓞 F) :=
      hf_eq_of_below (hwp_below.trans hw₀p_below.symm)
    have h1 : v.q ^ w.asIdeal.inertiaDeg (𝓞 F) = w.q := by
      rw [← hw]; exact (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
    have h2 : v.q ^ (w.below (maximalRealSubfield H)).asIdeal.inertiaDeg (𝓞 F) =
        (w.below (maximalRealSubfield H)).q := by
      rw [← hwp_below]
      exact ((w.below (maximalRealSubfield H)).below F).asIdeal.absNorm_pow_inertiaDeg
        (w.below (maximalRealSubfield H)).asIdeal
    have h3 : (w.below (maximalRealSubfield H)).q ^ w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = w.q :=
      (w.below (maximalRealSubfield H)).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
    have h4 : v.q ^ w.asIdeal.inertiaDeg (𝓞 F) =
        v.q ^ ((w.below (maximalRealSubfield H)).asIdeal.inertiaDeg (𝓞 F) *
          w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H))) := by
      rw [pow_mul, h1, h2, h3]
    rw [← hw_f, ← hwp_f]
    exact Nat.pow_right_injective v.one_lt_q h4
  have hmul2 : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) * Nat.card rI.ker = 2 := by
    have hpos_fp : 0 < w₀p.asIdeal.inertiaDeg (𝓞 F) :=
      w₀p.asIdeal.inertiaDeg_pos (𝓞 F)
    apply Nat.eq_of_mul_eq_mul_left hpos_fp
    calc w₀p.asIdeal.inertiaDeg (𝓞 F) *
          (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) * Nat.card rI.ker)
        = (w₀p.asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H))) *
            Nat.card rI.ker := by ring
      _ = w₀.asIdeal.inertiaDeg (𝓞 F) * Nat.card rI.ker := by rw [← hf_tower]
      _ = 2 * w₀p.asIdeal.inertiaDeg (𝓞 F) := hrel_f
      _ = w₀p.asIdeal.inertiaDeg (𝓞 F) * 2 := by ring
  -- Step 4: split on `c ∈ I_v` vs `c ∉ I_v`.
  by_cases hcI : c ∈ I_v
  · have hker2 : Nat.card rI.ker = 2 := by
      rw [← hcard_C]
      refine Nat.card_congr
        { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hqMap_ker ▸ (congrArg Subtype.val hx : qMap x = 1)⟩
          invFun := fun ⟨x, hx⟩ ↦
            ⟨⟨x, (Subgroup.zpowers_le.2 hcI) hx⟩, by
              rw [MonoidHom.mem_ker]
              apply Subtype.ext
              exact MonoidHom.mem_ker.1 (show x ∈ qMap.ker from hqMap_ker.symm ▸ hx)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [hker2] at hmul2
    have hf1 : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = 1 := by omega
    rw [hf1, Nat.cast_one, one_pow]
    exact prod_odd_depletion_eq_one_of_mem_inertia U hcI
  · have hker1 : Nat.card rI.ker = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun ⟨⟨x, hxI⟩, hx⟩ ⟨⟨y, hyI⟩, hy⟩ ↦ Subtype.ext (Subtype.ext ?_)⟩, ⟨1⟩⟩
      change x = y
      have hxC : x ∈ C := hqMap_ker ▸ (congrArg Subtype.val hx : qMap x = 1)
      have hyC : y ∈ C := hqMap_ker ▸ (congrArg Subtype.val hy : qMap y = 1)
      have hC_eq : ∀ z ∈ C, z = 1 ∨ z = c := fun z hz ↦ by
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; rw [← two_mul, zpow_mul, zpow_two, hc2, one_zpow]
        · right; rw [zpow_add, zpow_mul, zpow_two, hc2, one_zpow, one_mul, zpow_one]
      have hx1 : x = 1 := (hC_eq x hxC).resolve_right (fun hxc ↦ hcI (hxc ▸ hxI))
      have hy1 : y = 1 := (hC_eq y hyC).resolve_right (fun hyc ↦ hcI (hyc ▸ hyI))
      rw [hx1, hy1]
    rw [hker1] at hmul2
    have hf2 : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = 2 := by omega
    rw [hf2, Nat.cast_ofNat]
    exact prod_odd_depletion_eq_two_pow_of_mem_decomp_notMem_inertia U hc2 hcD hcI

/-- **Norm of the unramified odd-character smoothing product at `z = v.q` (`H5` / DKSW Lemma 2.12):**
`‖∏_{ψ odd} (1 - artinHeckeChar ψ v * v.q)‖ * ∏_{u | v in H⁺} (u.q - 1) = ∏_{w | v in H} (w.q - 1)`. -/
theorem norm_prod_odd_smoothing_mul_even_of_unramified {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : FinPlace F} (hv_unr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ U.toSubgroup) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∃ (w₀ : FinPlace H) (w₀p : FinPlace (maximalRealSubfield H)),
      w₀.below F = v ∧ w₀p.below F = v ∧
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1),
          (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))‖ *
        ((w₀p.q - 1 : ℕ) : ℝ) ^ {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard =
      ((w₀.q - 1 : ℕ) : ℝ) ^ {u : FinPlace H | u.below F = v}.ncard := by
  intro hFinG hFintypeHom
  obtain ⟨w₀, w₀p, hw₀, hw₀p, hsm⟩ :=
    prod_odd_smoothing_mul_even_of_unramified U c U_plus hU_plus hv_unr (v.q : ℂ)
  refine ⟨w₀, w₀p, hw₀, hw₀p, ?_⟩
  have hnorm_sub {q : ℕ} (hq : 1 < q) : ‖(1 : ℂ) - (q : ℂ)‖ = ((q - 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℂ) - (q : ℂ) = (((1 : ℝ) - (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
      linarith), neg_sub, Nat.cast_sub hq.le, Nat.cast_one]
  have hqH : v.q ^ w₀.asIdeal.inertiaDeg (𝓞 F) = w₀.q := by
    rw [← hw₀]; exact (w₀.below F).asIdeal.absNorm_pow_inertiaDeg w₀.asIdeal
  have hqHp : v.q ^ w₀p.asIdeal.inertiaDeg (𝓞 F) = w₀p.q := by
    rw [← hw₀p]; exact (w₀p.below F).asIdeal.absNorm_pow_inertiaDeg w₀p.asIdeal
  have hpowH : (v.q : ℂ) ^ w₀.asIdeal.inertiaDeg (𝓞 F) = (w₀.q : ℂ) := by exact_mod_cast hqH
  have hpowHp : (v.q : ℂ) ^ w₀p.asIdeal.inertiaDeg (𝓞 F) = (w₀p.q : ℂ) := by exact_mod_cast hqHp
  have h := congrArg norm hsm
  rw [norm_mul, norm_pow, norm_pow, hpowH, hpowHp, hnorm_sub w₀.one_lt_q, hnorm_sub w₀p.one_lt_q] at h
  exact h

/-- **Exact trivial-zero characterization for Euler factors at `s = 0` (`H5` / DK §5.2):**
for any continuous finite-order character `χ : QZChar Gal(Ω/F)` and any finite place `v` of `F`,
`1 - QZChar.artinHeckeChar χ v.asIdeal = 0 ↔ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ`.
Next consumer: `New.BrumerStark.prod_odd_nonvanishing_smoothed_artinHeckeL_zero_mul_eq`. -/
theorem QZChar.one_sub_artinHeckeChar_eq_zero_iff {F : Type} [Field F] [EmbeddedNumberField F]
    (χ : QZChar Gal(Ω/F)) (v : FinPlace F) :
    1 - QZChar.artinHeckeChar χ v.asIdeal = 0 ↔
      decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := by
  rw [sub_eq_zero]
  constructor
  · intro h
    have hi : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := by
      by_contra hr
      exact one_ne_zero (h.trans (QZChar.artinHeckeChar_prime_of_ramified χ hr))
    obtain ⟨φ, hφ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
    apply v.isPlaceOver_placeOver.decompGroup_le hφ (QZChar.isOpen_ker χ) hi
    rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply]
    apply qzToComplex_injective
    apply Units.ext
    simpa only [map_one, Units.val_one, ← QZChar.artinHeckeChar_prime_of_unramified χ hi hφ] using h.symm
  · intro hD
    have hi : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ :=
      fun g hg ↦ hD hg.1
    obtain ⟨φ, hφ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
    rw [QZChar.artinHeckeChar_prime_of_unramified χ hi hφ]
    have hφ_ker : φ ∈ QZChar.ker χ := hD hφ.mem_decompGroup
    have h1 : QZChar.toHom χ φ = 1 := by
      rw [QZChar.toHom_apply, ofAdd_eq_one]
      exact (QZChar.mem_ker_iff χ).1 hφ_ker
    rw [h1, map_one, Units.val_one]

/-- Every smoothing factor `1 - QZChar.artinHeckeChar χ v.asIdeal * v.q` is nonzero.
Next consumer: `New.BrumerStark.prod_odd_nonvanishing_depleted_smoothed_ne_zero`. -/
theorem QZChar.one_sub_artinHeckeChar_mul_q_ne_zero {F : Type} [Field F] [EmbeddedNumberField F]
    (χ : QZChar Gal(Ω/F)) (v : FinPlace F) :
    1 - QZChar.artinHeckeChar χ v.asIdeal * (v.q : ℂ) ≠ 0 := by
  by_cases hi : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ
  · obtain ⟨φ, hφ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
    rw [QZChar.artinHeckeChar_prime_of_unramified χ hi hφ]
    intro h0
    have h1 : (qzToComplex (QZChar.toHom χ φ) : ℂ) * (v.q : ℂ) = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, norm_qzToComplex, one_mul, Complex.norm_natCast, norm_one] at h2
    have hlt : (1 : ℝ) < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
    linarith
  · rw [QZChar.artinHeckeChar_prime_of_ramified χ hi, zero_mul, sub_zero]
    exact one_ne_zero

/-- **Nonvanishing of every odd Artin–Hecke `L`-function at `s = 0` for any abelian CM extension
`H / F`:** for every odd character `ψ` (`ψ c ≠ 1`), `QZChar.artinHeckeL (pullbackQZChar U ψ) 0 ≠ 0`.
Next consumer: `New.BrumerStark.prod_odd_nonvanishing_depleted_smoothed_ne_zero`. -/
theorem artinHeckeL_zero_ne_zero_of_odd {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hψ : ψ c ≠ 1) :
    QZChar.artinHeckeL (pullbackQZChar U ψ) 0 ≠ 0 := by
  let : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
  have hdiff : Differentiable ℂ (fun s : ℂ ↦
      ∏ χ ∈ Finset.univ.filter (fun χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ χ c ≠ 1),
        QZChar.artinHeckeL (pullbackQZChar U χ) s) :=
    differentiable_finset_prod _ _ fun _ _ ↦ QZChar.differentiable_artinHeckeL _
  have hprod_ne : (∏ χ ∈ Finset.univ.filter (fun χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ χ c ≠ 1),
      QZChar.artinHeckeL (pullbackQZChar U χ) 0) ≠ 0 :=
    cm_entireQuotient_zero_ne_zero H hdiff.differentiableOn
      (dedekindZeta_cm_eq_mul_prod_odd_artinHeckeL U c U_plus hU_plus)
  exact Finset.prod_ne_zero_iff.1 hprod_ne ψ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ⟩)

/-- **Split-over-`H⁺` nonvanishing odd-character depletion at `z = 1` (ramified OR unramified in
`H / F`, DK §5.2):**
if `H / F` is an abelian CM extension (`U, c, U_plus`) and `v : FinPlace F` splits in `H / H⁺`
(`c ∉ D_v`), then excluding the trivial-zero odd characters (`D_v ≤ ker ψ`) yields for every
place `w : FinPlace H` over `v`:
`∏_{ψ odd, ¬ D_v ≤ ker ψ} (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal) = (w.asIdeal.inertiaDeg (𝓞 F) : ℂ) ^ {u : FinPlace H⁺ | u.below F = v}.ncard`.
Next consumer: `New.BrumerStark.prod_odd_nonvanishing_euler_factor_split_mul_eq` (DK §5.2). -/
theorem prod_odd_nonvanishing_depletion_eq_of_notMem_decomp {F H : Type} [Field F]
    [EmbeddedNumberField F] [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [IsGalois F H] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : FinPlace F}
    (hnotD : c ∉ (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∀ w : FinPlace H, w.below F = v →
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
            ψ c ≠ 1 ∧ ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ)),
          (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
        (w.asIdeal.inertiaDeg (𝓞 F) : ℂ) ^
          {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard := by
  intro hFinG hFintypeHom w hw
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  let C : Subgroup G := Subgroup.zpowers c
  let I_v : Subgroup G := (inertiaGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
  let D_v : Subgroup G := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
  let φ : Gal(Ω/F) := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose
  have hφ : IsFrob (placeOver v) v.q φ := (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)).choose_spec
  let φ_G : G := QuotientGroup.mk φ
  obtain ⟨w₀, -, hw₀_below, hID, hφD, hgen, hcard_DI, hcard_GD⟩ := local_galois_subgroup_orders U v
  obtain ⟨-, -, -, -, -, -, -, hcard_GDp⟩ := local_galois_subgroup_orders U_plus v
  -- All places above `v` in `H` have the same inertia degree over `F`.
  have hf_eq : w.asIdeal.inertiaDeg (𝓞 F) = w₀.asIdeal.inertiaDeg (𝓞 F) := by
    have hq : w.q = w₀.q := by
      obtain ⟨σ, hσ⟩ := FinPlace.exists_gal_comap_eq (hw.trans hw₀_below.symm)
      let f : 𝓞 H ≃+* 𝓞 H := NumberField.RingOfIntegers.mapRingEquiv σ
      have hmap : Ideal.map f.toRingHom (w.comap σ.toRingHom).asIdeal = w.asIdeal :=
        Ideal.map_comap_of_surjective f.toRingHom f.surjective w.asIdeal
      let e := Ideal.quotientEquiv (w.comap σ.toRingHom).asIdeal w.asIdeal f hmap.symm
      have h1 : (w.comap σ.toRingHom).q = w.q := by
        change Ideal.absNorm (w.comap σ.toRingHom).asIdeal = Ideal.absNorm w.asIdeal
        rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
        exact Nat.card_congr e.toEquiv
      exact h1.symm.trans (congrArg FinPlace.q hσ)
    have h1 := (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
    have h2 := (w₀.below F).asIdeal.absNorm_pow_inertiaDeg w₀.asIdeal
    rw [hw] at h1
    rw [hw₀_below] at h2
    exact Nat.pow_right_injective v.one_lt_q (h1.trans (hq.trans h2.symm))
  -- Quotient `Gbar = G ⧸ I_v` with `Dbar = zpowers φbar` of order `w₀.inertiaDeg (𝓞 F)` and `cbar ∉ Dbar`.
  let Gbar := G ⧸ I_v
  let : CommGroup Gbar := QuotientGroup.Quotient.commGroup I_v
  let : Fintype Gbar := Fintype.ofFinite Gbar
  let : Fintype (Gbar →* Multiplicative QZ) := Fintype.ofFinite _
  let cbar : Gbar := QuotientGroup.mk c
  let φbar : Gbar := QuotientGroup.mk φ_G
  have hcbar2 : cbar * cbar = 1 := by
    change QuotientGroup.mk (c * c) = 1; rw [hc2, QuotientGroup.mk_one]
  have hcI : c ∉ I_v := fun h ↦ hnotD (hID h)
  have hcbar1 : cbar ≠ 1 := fun h1 ↦ hcI ((QuotientGroup.eq_one_iff c).1 h1)
  have hDbar_eq : D_v.map (QuotientGroup.mk' I_v) = Subgroup.zpowers φbar := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hmem : QuotientGroup.mk (s := I_v.subgroupOf D_v) (⟨x, hx⟩ : D_v) ∈
          Subgroup.zpowers (QuotientGroup.mk (s := I_v.subgroupOf D_v) ⟨φ_G, hφD⟩) := by
        rw [hgen]; trivial
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hmem
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
      refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
      change QuotientGroup.mk (φ_G ^ n) = QuotientGroup.mk x
      exact (QuotientGroup.eq).2 hn
    · exact Subgroup.zpowers_le.2 ⟨φ_G, hφD, rfl⟩
  have hcbar_notMem : cbar ∉ Subgroup.zpowers φbar := by
    rw [← hDbar_eq]
    rintro ⟨x, hxD, hxc⟩
    have h1 : x⁻¹ * c ∈ I_v := (QuotientGroup.eq).1 hxc
    have h2 : c = x * (x⁻¹ * c) := by group
    exact hnotD (h2 ▸ D_v.mul_mem hxD (hID h1))
  -- `orderOf φbar = w₀.asIdeal.inertiaDeg (𝓞 F)`.
  have hord_φbar : orderOf φbar = w₀.asIdeal.inertiaDeg (𝓞 F) := by
    rw [← Nat.card_zpowers, ← hDbar_eq, ← hcard_DI]
    let rD : D_v →* D_v.map (QuotientGroup.mk' I_v) :=
      ((QuotientGroup.mk' I_v).comp D_v.subtype).codRestrict _ (fun x ↦ ⟨x.1, x.2, rfl⟩)
    have hrD_surj : Function.Surjective rD := by
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
    have hrD_ker : rD.ker = I_v.subgroupOf D_v := by
      ext ⟨x, hx⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x
    exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hrD_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective rD hrD_surj)).toEquiv).symm
  -- `Fintype.card ((Gbar ⧸ zpowers cbar) ⧸ zpowers (mk φbar)) = #{u : FinPlace H⁺ | u.below F = v}`.
  have hgPlus_eq : Fintype.card ((Gbar ⧸ Subgroup.zpowers cbar) ⧸
        Subgroup.zpowers (QuotientGroup.mk (s := Subgroup.zpowers cbar) φbar)) =
      {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard := by
    have h2g := (involution_order_index_cases hcbar2 hcbar1 φbar).1 hcbar_notMem |>.2
    have hcard_Gbar_Dbar : Fintype.card (Gbar ⧸ Subgroup.zpowers φbar) =
        {u : FinPlace H | u.below F = v}.ncard := by
      rw [← Nat.card_eq_fintype_card, ← hcard_GD, ← hDbar_eq]
      have hker : (QuotientGroup.mk' I_v).ker ≤ D_v := by
        rw [QuotientGroup.ker_mk']; exact hID
      let proj : G →* Gbar ⧸ D_v.map (QuotientGroup.mk' I_v) :=
        (QuotientGroup.mk' _).comp (QuotientGroup.mk' I_v)
      have hproj_surj : Function.Surjective proj :=
        (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective I_v)
      have hproj_ker : proj.ker = D_v := by
        ext g
        change QuotientGroup.mk (s := D_v.map (QuotientGroup.mk' I_v)) (QuotientGroup.mk g) = 1 ↔ g ∈ D_v
        rw [QuotientGroup.eq_one_iff]
        change g ∈ (D_v.map (QuotientGroup.mk' I_v)).comap (QuotientGroup.mk' I_v) ↔ g ∈ D_v
        rw [Subgroup.comap_map_eq_self hker]
      exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hproj_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj)).toEquiv).symm
    -- Also `[G : D_v] = 2 * [G : D_v ⊔ C] = 2 * [Gplus : Dp] = 2 * #{u : FinPlace H⁺ | u.below F = v}`.
    let Gplus := Gal(Ω/F) ⧸ U_plus.toSubgroup
    have hU_le : U.toSubgroup ≤ U_plus.toSubgroup := by
      rw [hU_plus]; intro g hg
      change QuotientGroup.mk g ∈ C
      rw [(QuotientGroup.eq_one_iff g).2 hg]; exact C.one_mem
    let : CommGroup Gplus := by
      let : IsMulCommutative Gplus :=
        ⟨⟨fun a b ↦ by
          induction a using QuotientGroup.induction_on with
          | H g₁ =>
            induction b using QuotientGroup.induction_on with
            | H g₂ =>
              have hcomm : (QuotientGroup.mk (s := U.toSubgroup) g₁) *
                  (QuotientGroup.mk (s := U.toSubgroup) g₂) =
                  (QuotientGroup.mk (s := U.toSubgroup) g₂) *
                  (QuotientGroup.mk (s := U.toSubgroup) g₁) :=
                IsMulCommutative.is_comm.comm _ _
              rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at hcomm
              exact (QuotientGroup.eq).2 (hU_le ((QuotientGroup.eq).1 hcomm))⟩⟩
      exact { (inferInstance : Group Gplus) with mul_comm := IsMulCommutative.is_comm.comm }
    let qMap : G →* Gplus := QuotientGroup.map U.toSubgroup U_plus.toSubgroup (MonoidHom.id _) hU_le
    have hqMap_surj : Function.Surjective qMap := fun y ↦ by
      induction y using QuotientGroup.induction_on with | H g => exact ⟨QuotientGroup.mk g, rfl⟩
    have hqMap_ker : qMap.ker = C := by
      ext x
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [MonoidHom.mem_ker]
        change QuotientGroup.mk (s := U_plus.toSubgroup) g = 1 ↔ _
        rw [QuotientGroup.eq_one_iff g, hU_plus]; rfl
    let Dp : Subgroup Gplus := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)
    have hDp_eq : Dp = D_v.map qMap := by
      ext y; simp only [Dp, D_v, Subgroup.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact ⟨QuotientGroup.mk g, ⟨g, hg, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
    have hcard_GDC : Nat.card (G ⧸ (D_v ⊔ C)) = Nat.card (Gplus ⧸ Dp) := by
      let proj : G →* Gplus ⧸ Dp := (QuotientGroup.mk' Dp).comp qMap
      have hproj_surj : Function.Surjective proj := (QuotientGroup.mk'_surjective Dp).comp hqMap_surj
      have hproj_ker : proj.ker = D_v ⊔ C := by
        ext g
        change QuotientGroup.mk (s := Dp) (qMap g) = 1 ↔ g ∈ D_v ⊔ C
        rw [QuotientGroup.eq_one_iff, hDp_eq]
        change g ∈ (D_v.map qMap).comap qMap ↔ g ∈ D_v ⊔ C
        rw [Subgroup.comap_map_eq, hqMap_ker, sup_comm]
      exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hproj_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj)).toEquiv
    have hcard_DC : Nat.card (D_v ⊔ C : Subgroup G) = 2 * Nat.card D_v := by
      have hinf : (D_v ⊓ C : Subgroup G) = ⊥ := by
        ext x
        simp only [Subgroup.mem_inf, Subgroup.mem_bot]
        constructor
        · rintro ⟨hxD, hxC⟩
          obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hxC
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [← two_mul, zpow_mul, zpow_two, hc2, one_zpow]
          · exfalso
            have h1 : c ^ (2 * k + 1) = c := by
              rw [zpow_add, zpow_mul, zpow_two, hc2, one_zpow, one_mul, zpow_one]
            exact hnotD (h1 ▸ hxD)
        · rintro rfl; exact ⟨D_v.one_mem, C.one_mem⟩
      have hcard_C : Nat.card C = 2 := by
        rw [Nat.card_zpowers]
        have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, hc2])
        have hne1 : orderOf c ≠ 1 := fun h1 ↦ hc1 (orderOf_eq_one_iff.1 h1)
        have hpos : 0 < orderOf c := orderOf_pos c
        have hle : orderOf c ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        omega
      let mulMap : ↥D_v × ↥C → ↥(D_v ⊔ C : Subgroup G) :=
        fun p ↦ ⟨p.1.1 * p.2.1, Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2)
          (Subgroup.mem_sup_right p.2.2)⟩
      have hmul_bij : Function.Bijective mulMap := by
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨d₁, hd₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨d₂, hd₂⟩, ⟨x₂, hx₂⟩⟩ heq
          have h1 : d₁ * x₁ = d₂ * x₂ := congrArg Subtype.val heq
          have h2 : d₂⁻¹ * d₁ = x₂ * x₁⁻¹ := by
            have := congrArg (fun z ↦ d₂⁻¹ * z * x₁⁻¹) h1
            simpa [mul_assoc] using this
          have hmem : d₂⁻¹ * d₁ ∈ (D_v ⊓ C : Subgroup G) :=
            ⟨D_v.mul_mem (D_v.inv_mem hd₂) hd₁, h2 ▸ C.mul_mem hx₂ (C.inv_mem hx₁)⟩
          rw [hinf, Subgroup.mem_bot] at hmem
          have hd_eq : d₁ = d₂ := eq_of_inv_mul_eq_one hmem |>.symm
          have hx_eq : x₁ = x₂ := by rw [hd_eq] at h1; exact mul_left_cancel h1
          exact Prod.ext (Subtype.ext hd_eq) (Subtype.ext hx_eq)
        · rintro ⟨z, hz⟩
          rw [Subgroup.mem_sup] at hz
          obtain ⟨d, hd, x, hx, rfl⟩ := hz
          exact ⟨(⟨d, hd⟩, ⟨x, hx⟩), rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective mulMap hmul_bij), Nat.card_prod, hcard_C, mul_comm]
    have h2_ncard : {u : FinPlace H | u.below F = v}.ncard =
        2 * {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard := by
      rw [← hcard_GD, ← hcard_GDp, ← hcard_GDC]
      have hlag1 := Subgroup.card_eq_card_quotient_mul_card_subgroup D_v
      have hlag2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (D_v ⊔ C)
      rw [hcard_DC] at hlag2
      have hpos : 0 < Nat.card D_v := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc Nat.card (G ⧸ D_v) * Nat.card D_v
          = Nat.card G := hlag1.symm
        _ = Nat.card (G ⧸ (D_v ⊔ C)) * (2 * Nat.card D_v) := hlag2
        _ = 2 * Nat.card (G ⧸ (D_v ⊔ C)) * Nat.card D_v := by ring
    omega
  -- Restrict to unramified characters (ramified characters have `artinHeckeChar = 0`, factor `1`,
  -- and automatically satisfy `¬ D_v ≤ ker`).
  have hker_I_iff (ψ : G →* Multiplicative QZ) :
      inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) ↔ I_v ≤ ψ.ker := by
    constructor
    · rintro hle _ ⟨g, hgI, rfl⟩
      rw [MonoidHom.mem_ker]
      change QZChar.toHom (pullbackQZChar U ψ) g = 1
      rw [QZChar.toHom_apply, ofAdd_eq_one]
      exact (QZChar.mem_ker_iff _).1 (hle hgI)
    · intro hle g hgI
      rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply]
      exact hle ⟨g, hgI, rfl⟩
  have hker_D_iff (ψ : G →* Multiplicative QZ) :
      decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) ↔ D_v ≤ ψ.ker := by
    constructor
    · rintro hle _ ⟨g, hgD, rfl⟩
      rw [MonoidHom.mem_ker]
      change QZChar.toHom (pullbackQZChar U ψ) g = 1
      rw [QZChar.toHom_apply, ofAdd_eq_one]
      exact (QZChar.mem_ker_iff _).1 (hle hgD)
    · intro hle g hgD
      rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply]
      exact hle ⟨g, hgD, rfl⟩
  have hsplit : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦
        ψ c ≠ 1 ∧ ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ)),
      (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦
        ψ c ≠ 1 ∧ I_v ≤ ψ.ker ∧ ψ φ_G ≠ 1),
        (1 - (qzToComplex (ψ φ_G) : ℂ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      (s := Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦
        ψ c ≠ 1 ∧ ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ)))
      (p := fun ψ ↦ I_v ≤ ψ.ker)]
    have hram_one : (∏ ψ ∈ (Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦
        ψ c ≠ 1 ∧ ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ))).filter
        (fun ψ ↦ ¬ I_v ≤ ψ.ker),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) = 1 :=
      Finset.prod_eq_one fun ψ hψ ↦ by
        have hnot : ¬ inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) :=
          mt (hker_I_iff ψ).1 (Finset.mem_filter.1 hψ).2
        rw [QZChar.artinHeckeChar_prime_of_ramified _ hnot, sub_zero]
    rw [hram_one, mul_one, Finset.filter_filter]
    refine Finset.prod_congr ?_ fun ψ hψ ↦ ?_
    · ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hker_D_iff]
      constructor
      · rintro ⟨⟨hψc, hnotDψ⟩, hIψ⟩
        refine ⟨hψc, hIψ, fun hφ1 ↦ hnotDψ ?_⟩
        intro x hxD
        have hxbar : QuotientGroup.mk (s := I_v) x ∈ Subgroup.zpowers φbar :=
          hDbar_eq ▸ ⟨x, hxD, rfl⟩
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hxbar
        have h1 : (φ_G ^ n)⁻¹ * x ∈ I_v := by
          rw [← QuotientGroup.mk_zpow] at hn
          exact (QuotientGroup.eq).1 hn
        have h2 : x = φ_G ^ n * ((φ_G ^ n)⁻¹ * x) := by group
        rw [MonoidHom.mem_ker, h2, map_mul, map_zpow, hφ1, one_zpow, one_mul]
        exact hIψ h1
      · rintro ⟨hψc, hIψ, hφne⟩
        exact ⟨⟨hψc, fun hDψ ↦ hφne (hDψ hφD)⟩, hIψ⟩
    · have hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) :=
        (hker_I_iff ψ).2 (Finset.mem_filter.1 hψ).2.2.1
      rw [QZChar.artinHeckeChar_prime_of_unramified _ hunr hφ, pullbackQZChar_apply]
  rw [hsplit]
  -- Reindex by odd characters of `Gbar = G ⧸ I_v` with `ψbar φbar ≠ 1`.
  have hbij : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative QZ ↦
        ψ c ≠ 1 ∧ I_v ≤ ψ.ker ∧ ψ φ_G ≠ 1),
      (1 - (qzToComplex (ψ φ_G) : ℂ))) =
      ∏ ψbar ∈ Finset.univ.filter (fun ψbar : Gbar →* Multiplicative QZ ↦
        ψbar cbar ≠ 1 ∧ ψbar φbar ≠ 1),
        (1 - (qzToComplex (ψbar φbar) : ℂ)) := by
    refine (Finset.prod_bij (fun ψbar _ ↦ ψbar.comp (QuotientGroup.mk' I_v)) ?_ ?_ ?_ ?_).symm
    · intro ψbar hψbar
      obtain ⟨hψc, hψφ⟩ := (Finset.mem_filter.1 hψbar).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hψc, ?_, hψφ⟩
      intro x hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff x).2 hx, map_one]
    · intro ψ₁ _ ψ₂ _ heq
      refine MonoidHom.ext fun x ↦ ?_
      induction x using QuotientGroup.induction_on with
      | H g => exact DFunLike.congr_fun heq g
    · intro ψ hψ
      obtain ⟨hψc, hψI, hψφ⟩ := (Finset.mem_filter.1 hψ).2
      refine ⟨QuotientGroup.lift I_v ψ hψI, Finset.mem_filter.2 ⟨Finset.mem_univ _, hψc, hψφ⟩, ?_⟩
      ext g; rfl
    · intro ψbar _; rfl
  rw [hbij, hf_eq, ← hord_φbar, ← hgPlus_eq]
  exact prod_odd_one_sub_qzToComplex_of_not_mem_zpowers hcbar2 hcbar1 hcbar_notMem

end AbelianFactorisation

/-! ## 5. Abelian CM subfields and nonvanishing odd-character inclusion–exclusion (`H5` / DK §5.1–5.2) -/

section AbelianCMSubfield

variable {F : Type} [Field F] [EmbeddedNumberField F]

/-- Open subgroup of `Gal(Ω/F)` corresponding to a subgroup `K ≤ Gal(Ω/F) ⧸ U`. -/
def abelianSubgroup (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) : OpenSubgroup Gal(Ω/F) where
  toSubgroup := K.comap (QuotientGroup.mk' U.toSubgroup)
  isOpen' := Subgroup.isOpen_mono (fun g hg ↦ by
    change QuotientGroup.mk g ∈ K
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact K.one_mem) U.isOpen'

lemma le_abelianSubgroup (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    U.toSubgroup ≤ (abelianSubgroup U K).toSubgroup := fun g hg ↦ by
  change QuotientGroup.mk g ∈ K
  rw [(QuotientGroup.eq_one_iff g).2 hg]
  exact K.one_mem

instance normal_abelianSubgroup (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    (abelianSubgroup U K).toSubgroup.Normal := by
  have : K.Normal := ⟨fun n hn g ↦ by
    rw [IsMulCommutative.is_comm.comm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  exact Subgroup.normal_comap _

/-- Quotient map `Gal(Ω/F) ⧸ U →* Gal(Ω/F) ⧸ abelianSubgroup U K`. -/
def abelianSubgroupQuotMap (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    (Gal(Ω/F) ⧸ U.toSubgroup) →* (Gal(Ω/F) ⧸ (abelianSubgroup U K).toSubgroup) :=
  QuotientGroup.map U.toSubgroup (abelianSubgroup U K).toSubgroup (MonoidHom.id _)
    (le_abelianSubgroup U K)

lemma abelianSubgroupQuotMap_surjective (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    Function.Surjective (abelianSubgroupQuotMap U K) := by
  intro y
  induction y using QuotientGroup.induction_on with
  | H g => exact ⟨QuotientGroup.mk g, rfl⟩

lemma abelianSubgroupQuotMap_ker (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    (abelianSubgroupQuotMap U K).ker = K := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk (s := (abelianSubgroup U K).toSubgroup) g = 1 ↔ _
    rw [QuotientGroup.eq_one_iff g]
    rfl

instance isMulCommutative_abelianSubgroup_quotient (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    IsMulCommutative (Gal(Ω/F) ⧸ (abelianSubgroup U K).toSubgroup) := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := abelianSubgroupQuotMap_surjective U K a
  obtain ⟨y, rfl⟩ := abelianSubgroupQuotMap_surjective U K b
  rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm x y]

/-- Image of `c` in `Gal(Ω/F) ⧸ abelianSubgroup U K`. -/
def abelianSubgroupConj (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup) (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    Gal(Ω/F) ⧸ (abelianSubgroup U K).toSubgroup :=
  abelianSubgroupQuotMap U K c

lemma abelianSubgroupConj_mul_self (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    abelianSubgroupConj U c K * abelianSubgroupConj U c K = 1 := by
  change abelianSubgroupQuotMap U K c * abelianSubgroupQuotMap U K c = 1
  rw [← map_mul, hc2, map_one]

lemma abelianSubgroupConj_ne_one (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} {K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)} (hcK : c ∉ K) :
    abelianSubgroupConj U c K ≠ 1 := by
  intro h
  have hmem : c ∈ (abelianSubgroupQuotMap U K).ker := h
  rw [abelianSubgroupQuotMap_ker] at hmem
  exact hcK hmem

/-- Open normal subgroup cutting out the maximal real subfield of `abelianQuotSubfield U K`. -/
def abelianSubgroupPlus (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup) (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    OpenSubgroup Gal(Ω/F) where
  toSubgroup := (Subgroup.zpowers (abelianSubgroupConj U c K)).comap
    (QuotientGroup.mk' (abelianSubgroup U K).toSubgroup)
  isOpen' := Subgroup.isOpen_mono (fun g hg ↦ by
    change QuotientGroup.mk g ∈ Subgroup.zpowers (abelianSubgroupConj U c K)
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact Subgroup.one_mem _) (abelianSubgroup U K).isOpen'

instance normal_abelianSubgroupPlus (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup) (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    (abelianSubgroupPlus U c K).toSubgroup.Normal := by
  have : (Subgroup.zpowers (abelianSubgroupConj U c K)).Normal :=
    ⟨fun n hn g ↦ by
      rw [IsMulCommutative.is_comm.comm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  exact Subgroup.normal_comap _

/-- **Exact character-bijection transfer to the quotient `Gal(Ω/F) ⧸ abelianSubgroup U K`:**
for any subgroup `K ≤ Gal(Ω/F) ⧸ U` and any function `g : QZChar Gal(Ω/F) → M` into a commutative
monoid, the product over odd characters of `Gal(Ω/F) ⧸ U` killing `K` equals the product over all
odd characters of `Gal(Ω/F) ⧸ abelianSubgroup U K`.
Next consumer: `prod_nonvanishing_smoothed_artinHeckeL_zero_mul_odd_eq_even`. -/
theorem prod_odd_ker_ge_eq_prod_odd_subfield {M : Type*} [CommMonoid M]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup) (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup))
    (g : QZChar Gal(Ω/F) → M) :
    let U_K := abelianSubgroup U K
    let c_K := abelianSubgroupConj U c K
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Finite (Gal(Ω/F) ⧸ U_K.toSubgroup) := U_K.toSubgroup.quotient_finite_of_isOpen U_K.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    let _ : Fintype ((Gal(Ω/F) ⧸ U_K.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
          ψ c ≠ 1 ∧ K ≤ ψ.ker), g (pullbackQZChar U ψ)) =
      ∏ ψK ∈ Finset.univ.filter (fun ψK : (Gal(Ω/F) ⧸ U_K.toSubgroup) →* Multiplicative QZ ↦
          ψK c_K ≠ 1), g (pullbackQZChar U_K ψK) := by
  intro U_K c_K _ _ _ _
  let qMap := abelianSubgroupQuotMap U K
  refine (Finset.prod_bij (fun ψK _ ↦ ψK.comp qMap) ?_ ?_ ?_ ?_).symm
  · intro ψK hψK
    have hodd : ψK c_K ≠ 1 := (Finset.mem_filter.1 hψK).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hodd, ?_⟩
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    have hx0 : qMap x = 1 := by rwa [← MonoidHom.mem_ker, abelianSubgroupQuotMap_ker]
    rw [hx0, map_one]
  · intro ψ₁ _ ψ₂ _ heq
    refine MonoidHom.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := abelianSubgroupQuotMap_surjective U K y
    exact DFunLike.congr_fun heq x
  · intro ψ hψ
    obtain ⟨hodd, hK⟩ := (Finset.mem_filter.1 hψ).2
    let e : ((Gal(Ω/F) ⧸ U.toSubgroup) ⧸ K) ≃* (Gal(Ω/F) ⧸ U_K.toSubgroup) :=
      (QuotientGroup.quotientMulEquivOfEq (abelianSubgroupQuotMap_ker U K).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective qMap (abelianSubgroupQuotMap_surjective U K))
    let ψK : (Gal(Ω/F) ⧸ U_K.toSubgroup) →* Multiplicative QZ :=
      (QuotientGroup.lift K ψ hK).comp e.symm.toMonoidHom
    have hcomp : ψK.comp qMap = ψ := by
      ext x
      change QuotientGroup.lift K ψ hK (e.symm (qMap x)) = ψ x
      have heq : e (QuotientGroup.mk x) = qMap x := rfl
      rw [← heq, e.symm_apply_apply]
      rfl
    refine ⟨ψK, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hcomp⟩
    change ψK (qMap c) ≠ 1
    rw [← MonoidHom.comp_apply, hcomp]
    exact hodd
  · intro ψK _
    rfl

/-- Fixed subfield `H_K = Ω^{abelianSubgroup U K}` inside `Ω`. -/
abbrev abelianQuotSubfield (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) : IntermediateField F Ω :=
  fixedFieldOf (abelianSubgroup U K).toSubgroup

instance isProGalois_abelianQuotSubfield (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    IsProGalois (abelianSubgroup U K).toSubgroup (abelianQuotSubfield U K) Ω := by
  have : IsClosed ((abelianSubgroup U K).toSubgroup : Set Gal(Ω/F)) :=
    (abelianSubgroup U K).toSubgroup.isClosed_of_isOpen (abelianSubgroup U K).isOpen'
  infer_instance

instance isGalois_abelianQuotSubfield (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    IsGalois F (abelianQuotSubfield U K) := by
  have : IsClosed ((abelianSubgroup U K).toSubgroup : Set Gal(Ω/F)) :=
    (abelianSubgroup U K).toSubgroup.isClosed_of_isOpen (abelianSubgroup U K).isOpen'
  infer_instance

section AbelianSubfieldEmbedding

variable {H : Type} [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω]
  (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
  (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup))

/-- Canonical `F`-algebra embedding of `abelianQuotSubfield U K` into `H` (since `U ≤ abelianSubgroup U K`). -/
def abelianQuotSubfieldToH : abelianQuotSubfield U K →ₐ[F] H := by
  have hex (x : abelianQuotSubfield U K) : ∃ y : H, algebraMap H Ω y = x.1 :=
    (inferInstance : IsProGalois U.toSubgroup H Ω).isInvariant.isInvariant x.1 fun σ ↦
      x.2 ⟨σ.1, le_abelianSubgroup U K σ.2⟩
  refine
    { toFun := fun x ↦ (hex x).choose
      map_one' := (algebraMap H Ω).injective (by rw [(hex 1).choose_spec, map_one]; rfl)
      map_mul' := fun x y ↦ (algebraMap H Ω).injective (by
        rw [map_mul, (hex (x * y)).choose_spec, (hex x).choose_spec, (hex y).choose_spec]; rfl)
      map_zero' := (algebraMap H Ω).injective (by rw [(hex 0).choose_spec, map_zero]; rfl)
      map_add' := fun x y ↦ (algebraMap H Ω).injective (by
        rw [map_add, (hex (x + y)).choose_spec, (hex x).choose_spec, (hex y).choose_spec]; rfl)
      commutes' := fun r ↦ (algebraMap H Ω).injective (by
        rw [(hex (algebraMap F _ r)).choose_spec, ← IsScalarTower.algebraMap_apply F H Ω]; rfl) }

lemma algebraMap_abelianQuotSubfieldToH (x : abelianQuotSubfield U K) :
    algebraMap H Ω (abelianQuotSubfieldToH (H := H) U K x) = x.1 :=
  ((inferInstance : IsProGalois U.toSubgroup H Ω).isInvariant.isInvariant x.1 fun σ ↦
    x.2 ⟨σ.1, le_abelianSubgroup U K σ.2⟩).choose_spec

include H in
lemma numberField_abelianQuotSubfield : NumberField (abelianQuotSubfield U K) := by
  have hfin : Module.Finite ℚ (abelianQuotSubfield U K) := by
    let f : abelianQuotSubfield U K →ₗ[ℚ] H :=
      { toFun := abelianQuotSubfieldToH (H := H) U K
        map_add' := map_add _
        map_smul' := fun q x ↦ by
          change abelianQuotSubfieldToH (H := H) U K (q • x) = q • abelianQuotSubfieldToH (H := H) U K x
          simp only [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast] }
    have hinj : Function.Injective f := (abelianQuotSubfieldToH (H := H) U K).injective
    exact Module.Finite.of_injective f hinj
  exact { to_finiteDimensional := hfin }

include H in
@[instance_reducible]
def embeddedNumberField_abelianQuotSubfield : EmbeddedNumberField (abelianQuotSubfield U K) :=
  let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
  {}

include H in
/-- Complex conjugation on `abelianQuotSubfield U K` coincides with `star` on `H` under `abelianQuotSubfieldToH`. -/
lemma abelianQuotSubfieldToH_star [IsCMField H]
    [NumberField (abelianQuotSubfield U K)] [IsCMField (abelianQuotSubfield U K)]
    (x : abelianQuotSubfield U K) :
    abelianQuotSubfieldToH (H := H) U K (star x) = star (abelianQuotSubfieldToH (H := H) U K x) := by
  let _ : Algebra (abelianQuotSubfield U K) H := (abelianQuotSubfieldToH (H := H) U K).toRingHom.toAlgebra
  let Φ : H →+* ℂ := ComplexEmbedding.lift H (algebraMap ℚ ℂ)
  apply Φ.injective
  have h1 : Φ (abelianQuotSubfieldToH (H := H) U K (star x)) =
      (Φ.comp (abelianQuotSubfieldToH (H := H) U K).toRingHom) (star x) := rfl
  rw [h1, map_star_complex, map_star_complex]
  rfl

include H in
/-- `maximalRealSubfield (abelianQuotSubfield U K)` as an `F`-algebra (since `F ⊆ maximalRealSubfield H`). -/
@[instance_reducible]
def algebra_F_maxReal_abelianQuotSubfield [IsCMField H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [NumberField (abelianQuotSubfield U K)] [IsCMField (abelianQuotSubfield U K)] :
    Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
  ((algebraMap F (abelianQuotSubfield U K)).codRestrict (maximalRealSubfield (abelianQuotSubfield U K))
    fun r ↦ by
      rw [mem_maximalRealSubfield_iff_star_eq]
      apply (abelianQuotSubfieldToH (H := H) U K).injective
      change abelianQuotSubfieldToH (H := H) U K (star (algebraMap F (abelianQuotSubfield U K) r)) =
        abelianQuotSubfieldToH (H := H) U K (algebraMap F (abelianQuotSubfield U K) r)
      rw [abelianQuotSubfieldToH_star (H := H) U K, AlgHom.commutes]
      have hr : algebraMap F H r ∈ maximalRealSubfield H := by
        rw [IsScalarTower.algebraMap_apply F (maximalRealSubfield H) H]
        exact (algebraMap F (maximalRealSubfield H) r).2
      exact mem_maximalRealSubfield_iff_star_eq.1 hr).toAlgebra

include H in
lemma isScalarTower_F_maxReal_abelianQuotSubfield [IsCMField H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [NumberField (abelianQuotSubfield U K)] [IsCMField (abelianQuotSubfield U K)] :
    let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      algebra_F_maxReal_abelianQuotSubfield (H := H) U K
    IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K)) (abelianQuotSubfield U K) := by
  let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
    algebra_F_maxReal_abelianQuotSubfield (H := H) U K
  exact ⟨fun a x y ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    change (algebraMap F (abelianQuotSubfield U K) a * x.1) * y =
      algebraMap F (abelianQuotSubfield U K) a * (x.1 * y)
    rw [mul_assoc]⟩

include H in
lemma isScalarTower_F_maxReal_abelianQuotSubfield_Ω [IsCMField H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [NumberField (abelianQuotSubfield U K)] [IsCMField (abelianQuotSubfield U K)] :
    let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      algebra_F_maxReal_abelianQuotSubfield (H := H) U K
    IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K)) Ω := by
  let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
    algebra_F_maxReal_abelianQuotSubfield (H := H) U K
  exact ⟨fun a x z ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    change ((algebraMap F (abelianQuotSubfield U K) a * x.1 : abelianQuotSubfield U K) : Ω) * z =
      algebraMap F Ω a * (x.1.1 * z)
    rw [Subalgebra.coe_mul, mul_assoc]
    rfl⟩

end AbelianSubfieldEmbedding

section AbelianCMSubfieldInstances

variable {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
  [IsScalarTower F H Ω]
  [Algebra F (maximalRealSubfield H)]
  [IsScalarTower F (maximalRealSubfield H) Ω]
  (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
  [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
  (c : Gal(Ω/F) ⧸ U.toSubgroup)
  (U_plus : OpenSubgroup Gal(Ω/F))
  [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
  (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
  (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup))

omit [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)] in
include H U_plus hU_plus in
/-- Any lift `γ ∈ Gal(Ω/F)` of `c` acts as complex conjugation `star` on `H ⊆ Ω`. -/
private lemma lift_conj_smul_algebraMap {hc1 : c ≠ 1} {γ : Gal(Ω/F)}
    (hγ : QuotientGroup.mk (s := U.toSubgroup) γ = c) (y : H) :
    γ • algebraMap H Ω y = algebraMap H Ω (star y) := by
  have hU_fix := (eq_fixingSubgroup_of_isProGalois (Γ := Gal(Ω/F)) (K := F) (L := H)
    (V := U.toSubgroup)).1
  have hUp_fix := (eq_fixingSubgroup_of_isProGalois (Γ := Gal(Ω/F)) (K := F)
    (L := maximalRealSubfield H) (V := U_plus.toSubgroup)).1
  have hγ_Up : γ ∈ U_plus.toSubgroup := by
    rw [hU_plus, Subgroup.mem_comap, QuotientGroup.mk'_apply, hγ]
    exact Subgroup.mem_zpowers c
  have hγ_notU : γ ∉ U.toSubgroup := fun hU ↦
    hc1 (hγ.symm.trans ((QuotientGroup.eq_one_iff γ).2 hU))
  have hγ_fixHp (z : maximalRealSubfield H) :
      γ (algebraMap (maximalRealSubfield H) Ω z) = algebraMap (maximalRealSubfield H) Ω z := by
    rw [hUp_fix] at hγ_Up
    exact hγ_Up ⟨algebraMap (maximalRealSubfield H) Ω z, z, rfl⟩
  let γHp : Gal(Ω / maximalRealSubfield H) := { γ.toRingEquiv with commutes' := hγ_fixHp }
  have hτ_eq : γHp.restrictNormal H = IsCMField.complexConj H := by
    let τ := γHp.restrictNormal H
    have hτ_ne1 : τ ≠ 1 := by
      intro h1
      apply hγ_notU
      rw [hU_fix]
      rintro ⟨_, z, rfl⟩
      have hcomm := γHp.restrictNormal_commutes H z
      change algebraMap H Ω (τ z) = γ (algebraMap H Ω z) at hcomm
      rw [h1, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    have hcard : Fintype.card (H ≃ₐ[maximalRealSubfield H] H) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (maximalRealSubfield H) H,
        Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield H) H]
    have hconj_ne1 : IsCMField.complexConj H ≠ 1 := by
      intro h1
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace H))
      have hnotReal : ¬ ComplexEmbedding.IsReal w.embedding :=
        (InfinitePlace.isComplex_iff.1 (IsTotallyComplex.isComplex w))
      apply hnotReal
      rw [ComplexEmbedding.isReal_iff]
      ext x
      have hx : star x = x := AlgEquiv.congr_fun h1 x
      change star (w.embedding x) = w.embedding x
      rw [← map_star_complex, hx]
    have huniv : ({1, IsCMField.complexConj H} : Finset (H ≃ₐ[maximalRealSubfield H] H)) =
        Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcard, Finset.card_pair hconj_ne1.symm]
    have hmem : τ ∈ ({1, IsCMField.complexConj H} : Finset (H ≃ₐ[maximalRealSubfield H] H)) := by
      rw [huniv]; exact Finset.mem_univ τ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hτ_ne1
  have hcomm := γHp.restrictNormal_commutes H y
  rw [hτ_eq] at hcomm
  exact hcomm.symm

include H U_plus hU_plus in
lemma isCMField_abelianQuotSubfield (hc1 : c ≠ 1) (hcK : c ∉ K) :
    let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
    IsCMField (abelianQuotSubfield U K) := by
  let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective c
  -- `γ` preserves `abelianQuotSubfield U K` since `abelianSubgroup U K` is normal.
  have hγ_mem (x : abelianQuotSubfield U K) : γ • x.1 ∈ abelianQuotSubfield U K := by
    rintro ⟨σ, hσ⟩
    have hconj : γ⁻¹ * σ * γ ∈ (abelianSubgroup U K).toSubgroup := by
      have hn := (normal_abelianSubgroup U K).conj_mem σ hσ γ⁻¹
      simpa [mul_assoc] using hn
    have hfix := x.2 ⟨γ⁻¹ * σ * γ, hconj⟩
    change (γ⁻¹ * σ * γ) • x.1 = x.1 at hfix
    calc σ • (γ • x.1) = γ • ((γ⁻¹ * σ * γ) • x.1) := by
          rw [mul_smul, mul_smul, smul_inv_smul]
      _ = γ • x.1 := by rw [hfix]
  let conjK : abelianQuotSubfield U K → abelianQuotSubfield U K := fun x ↦ ⟨γ • x.1, hγ_mem x⟩
  have hconjK_toH (x : abelianQuotSubfield U K) :
      abelianQuotSubfieldToH (H := H) U K (conjK x) = star (abelianQuotSubfieldToH (H := H) U K x) := by
    apply (algebraMap H Ω).injective
    rw [algebraMap_abelianQuotSubfieldToH, ← lift_conj_smul_algebraMap (H := H) U c U_plus hU_plus (hc1 := hc1) hγ,
      algebraMap_abelianQuotSubfieldToH]
  have hconjK_emb (x : abelianQuotSubfield U K) (φ : abelianQuotSubfield U K →+* ℂ) :
      φ (conjK x) = star (φ x) := by
    let _ : Algebra (abelianQuotSubfield U K) H := (abelianQuotSubfieldToH (H := H) U K).toRingHom.toAlgebra
    let Φ : H →+* ℂ := ComplexEmbedding.lift H φ
    have hΦ : Φ.comp (abelianQuotSubfieldToH (H := H) U K).toRingHom = φ :=
      ComplexEmbedding.lift_comp_algebraMap H φ
    have h1 : φ (conjK x) = Φ (abelianQuotSubfieldToH (H := H) U K (conjK x)) := by
      rw [← hΦ]; rfl
    have h2 : φ x = Φ (abelianQuotSubfieldToH (H := H) U K x) := by
      rw [← hΦ]; rfl
    rw [h1, hconjK_toH, map_star_complex, h2]
  have htotC : IsTotallyComplex (abelianQuotSubfield U K) := by
    refine ⟨fun w ↦ ?_⟩
    rw [InfinitePlace.isComplex_iff]
    intro hreal
    have hfix_all : ∀ x : abelianQuotSubfield U K, conjK x = x := fun x ↦ by
      apply w.embedding.injective
      rw [hconjK_emb x w.embedding]
      exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) x
    have hγ_in : γ ∈ (abelianSubgroup U K).toSubgroup := by
      have hfix_eq := (eq_fixingSubgroup_of_isProGalois (Γ := Gal(Ω/F)) (K := F)
        (L := abelianQuotSubfield U K) (V := (abelianSubgroup U K).toSubgroup)).1
      rw [hfix_eq]
      rintro ⟨_, x, rfl⟩
      exact congrArg Subtype.val (hfix_all x)
    exact hcK (hγ ▸ hγ_in)
  exact isCMField_of_forall_exists_conj (abelianQuotSubfield U K) fun x ↦
    ⟨conjK x, fun φ ↦ hconjK_emb x φ⟩

include H U_plus hU_plus in
private lemma mem_maxReal_abelianQuotSubfield_iff_fixed (hc2 : c * c = 1) (hc1 : c ≠ 1)
    [NumberField (abelianQuotSubfield U K)] [IsCMField (abelianQuotSubfield U K)] (x : Ω) :
    x ∈ Set.range (algebraMap (maximalRealSubfield (abelianQuotSubfield U K)) Ω) ↔
      ∀ σ ∈ (abelianSubgroupPlus U c K).toSubgroup, σ • x = x := by
  let U_K := abelianSubgroup U K
  let c_K := abelianSubgroupConj U c K
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (s := U.toSubgroup) c
  have hγK : QuotientGroup.mk (s := U_K.toSubgroup) γ = c_K := by
    change abelianSubgroupQuotMap U K (QuotientGroup.mk γ) = abelianSubgroupQuotMap U K c
    rw [hγ]
  have hcK2 : c_K * c_K = 1 := abelianSubgroupConj_mul_self U hc2 K
  constructor
  · rintro ⟨⟨⟨y, hy⟩, hy_real⟩, rfl⟩ σ hσ
    change QuotientGroup.mk (s := U_K.toSubgroup) σ ∈ Subgroup.zpowers c_K at hσ
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hσ
    have hpow : c_K ^ (2 : ℤ) = 1 := by simpa [sq] using hcK2
    have hrem : c_K ^ n = c_K ^ (n % 2) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod n 2]
      rw [zpow_add, zpow_mul, hpow, one_zpow, one_mul]
    rw [hrem] at hn
    have h0 : 0 ≤ n % 2 := Int.emod_nonneg n (by norm_num)
    have h2 : n % 2 < 2 := Int.emod_lt_of_pos n (by norm_num)
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have hfix_UK : ∀ τ ∈ U_K.toSubgroup, τ • y = y := fun τ hτ ↦ hy ⟨τ, hτ⟩
    have hfix_γ : γ • y = y := by
      have hst : star (⟨y, hy⟩ : abelianQuotSubfield U K) = ⟨y, hy⟩ :=
        mem_maximalRealSubfield_iff_star_eq.1 hy_real
      have htoH := congrArg (abelianQuotSubfieldToH (H := H) U K) hst
      rw [abelianQuotSubfieldToH_star (H := H) U K] at htoH
      have hΩ := congrArg (algebraMap H Ω) htoH
      rw [← lift_conj_smul_algebraMap (H := H) U c U_plus hU_plus (hc1 := hc1) hγ,
        algebraMap_abelianQuotSubfieldToH] at hΩ
      exact hΩ
    rcases hcases with hmod | hmod
    · rw [hmod, zpow_zero] at hn
      exact hfix_UK σ ((QuotientGroup.eq_one_iff σ).1 hn.symm)
    · rw [hmod, zpow_one] at hn
      have hmem : γ⁻¹ * σ ∈ U_K.toSubgroup := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hγK, ← hn,
          inv_mul_cancel]
      have h1 : σ = γ * (γ⁻¹ * σ) := by group
      change σ • y = y
      rw [h1, mul_smul, hfix_UK _ hmem, hfix_γ]
  · intro hfix
    have hy : x ∈ abelianQuotSubfield U K := fun ⟨σ, hσ⟩ ↦ hfix σ (by
      change QuotientGroup.mk (s := U_K.toSubgroup) σ ∈ Subgroup.zpowers c_K
      rw [(QuotientGroup.eq_one_iff σ).2 hσ]
      exact Subgroup.one_mem _)
    have hγ_mem : γ ∈ (abelianSubgroupPlus U c K).toSubgroup := by
      change QuotientGroup.mk (s := U_K.toSubgroup) γ ∈ Subgroup.zpowers c_K
      rw [hγK]
      exact Subgroup.mem_zpowers c_K
    have hγx : γ • x = x := hfix γ hγ_mem
    have hy_real : (⟨x, hy⟩ : abelianQuotSubfield U K) ∈ maximalRealSubfield (abelianQuotSubfield U K) := by
      rw [mem_maximalRealSubfield_iff_star_eq]
      apply (abelianQuotSubfieldToH (H := H) U K).injective
      change abelianQuotSubfieldToH (H := H) U K (star ⟨x, hy⟩) = abelianQuotSubfieldToH (H := H) U K ⟨x, hy⟩
      rw [abelianQuotSubfieldToH_star (H := H) U K]
      apply (algebraMap H Ω).injective
      rw [← lift_conj_smul_algebraMap (H := H) U c U_plus hU_plus (hc1 := hc1) hγ,
        algebraMap_abelianQuotSubfieldToH]
      exact hγx
    exact ⟨⟨⟨x, hy⟩, hy_real⟩, rfl⟩

include H U_plus hU_plus in
lemma isProGalois_abelianSubgroupPlus (hc2 : c * c = 1) (hc1 : c ≠ 1)
    [NumberField (abelianQuotSubfield U K)] [IsCMField (abelianQuotSubfield U K)] :
    IsProGalois (abelianSubgroupPlus U c K).toSubgroup
      (maximalRealSubfield (abelianQuotSubfield U K)) Ω := by
  let Up := (abelianSubgroupPlus U c K).toSubgroup
  have : IsClosed (Up : Set Gal(Ω/F)) :=
    Up.isClosed_of_isOpen (abelianSubgroupPlus U c K).isOpen'
  have hbase : IsProGalois Up (fixedFieldOf Up) Ω := inferInstance
  have hgal : IsGaloisGroup Up (maximalRealSubfield (abelianQuotSubfield U K)) Ω :=
    { faithful := hbase.faithful
      commutes := ⟨fun σ x z ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
        congr 1
        exact (mem_maxReal_abelianQuotSubfield_iff_fixed (H := H) U c U_plus hU_plus K hc2 hc1 _).1
          ⟨x, rfl⟩ σ.1 σ.2⟩
      isInvariant := ⟨fun x hx ↦
        (mem_maxReal_abelianQuotSubfield_iff_fixed (H := H) U c U_plus hU_plus K hc2 hc1 x).2
          fun σ hσ ↦ hx ⟨σ, hσ⟩⟩ }
  exact { toIsGaloisGroup := hgal
          isOpen_stabilizer := fun x ↦ hbase.isOpen_stabilizer x }

include H U_plus hU_plus in
lemma isGalois_maxReal_abelianQuotSubfield [IsScalarTower F (maximalRealSubfield H) H]
    (hc2 : c * c = 1) (hc1 : c ≠ 1)
    [NumberField (abelianQuotSubfield U K)] [IsCMField (abelianQuotSubfield U K)] :
    let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      algebra_F_maxReal_abelianQuotSubfield (H := H) U K
    IsGalois F (maximalRealSubfield (abelianQuotSubfield U K)) := by
  let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
    algebra_F_maxReal_abelianQuotSubfield (H := H) U K
  let _ : IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K)) Ω :=
    isScalarTower_F_maxReal_abelianQuotSubfield_Ω (H := H) U K
  let Up := (abelianSubgroupPlus U c K).toSubgroup
  have : IsClosed (Up : Set Gal(Ω/F)) :=
    Up.isClosed_of_isOpen (abelianSubgroupPlus U c K).isOpen'
  have hiff := mem_maxReal_abelianQuotSubfield_iff_fixed (H := H) U c U_plus hU_plus K hc2 hc1
  have hex (x : fixedFieldOf Up) :
      ∃ y : maximalRealSubfield (abelianQuotSubfield U K), algebraMap _ Ω y = x.1 :=
    (hiff x.1).2 fun σ hσ ↦ x.2 ⟨σ, hσ⟩
  let e : fixedFieldOf Up ≃ₐ[F] maximalRealSubfield (abelianQuotSubfield U K) :=
    AlgEquiv.ofBijective
      ({ toFun := fun x ↦ (hex x).choose
         map_one' := (algebraMap _ Ω).injective (by rw [(hex 1).choose_spec, map_one]; rfl)
         map_mul' := fun x y ↦ (algebraMap _ Ω).injective (by
           rw [map_mul, (hex (x * y)).choose_spec, (hex x).choose_spec, (hex y).choose_spec]; rfl)
         map_zero' := (algebraMap _ Ω).injective (by rw [(hex 0).choose_spec, map_zero]; rfl)
         map_add' := fun x y ↦ (algebraMap _ Ω).injective (by
           rw [map_add, (hex (x + y)).choose_spec, (hex x).choose_spec, (hex y).choose_spec]; rfl)
         commutes' := fun r ↦ (algebraMap _ Ω).injective (by
           rw [(hex (algebraMap F _ r)).choose_spec,
             ← IsScalarTower.algebraMap_apply F (maximalRealSubfield (abelianQuotSubfield U K)) Ω]
           rfl) } : fixedFieldOf Up →ₐ[F] maximalRealSubfield (abelianQuotSubfield U K))
      ⟨fun x y hxy ↦ Subtype.ext (by
          have := congrArg (algebraMap (maximalRealSubfield (abelianQuotSubfield U K)) Ω) hxy
          change algebraMap (maximalRealSubfield (abelianQuotSubfield U K)) Ω (hex x).choose =
            algebraMap (maximalRealSubfield (abelianQuotSubfield U K)) Ω (hex y).choose at this
          rwa [(hex x).choose_spec, (hex y).choose_spec] at this),
        fun y ↦ ⟨⟨algebraMap _ Ω y, fun ⟨σ, hσ⟩ ↦ (hiff _).1 ⟨y, rfl⟩ σ hσ⟩,
          (algebraMap _ Ω).injective (hex _).choose_spec⟩⟩
  have : Normal F (maximalRealSubfield (abelianQuotSubfield U K)) := Normal.of_algEquiv e
  exact ⟨⟩

end AbelianCMSubfieldInstances

end AbelianCMSubfield

/-! ## 6. Unified nonvanishing odd-character depletion and inclusion–exclusion (`H5` / DK §5.1–5.2) -/

section NonvanishingOddProducts

variable {F : Type} [Field F] [EmbeddedNumberField F]

/-- Subgroup of `Gal(Ω/F) ⧸ U` generated by the decomposition groups of all places `v ∈ I`. -/
def decompSubgroupFinset (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] (I : Finset (FinPlace F)) :
    Subgroup (Gal(Ω/F) ⧸ U.toSubgroup) :=
  ⨆ v ∈ I, (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)

lemma decompSubgroupFinset_le_ker_iff (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    (I : Finset (FinPlace F)) (ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) :
    decompSubgroupFinset U I ≤ ψ.ker ↔
      ∀ v ∈ I, decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) := by
  simp only [decompSubgroupFinset, iSup_le_iff, Subgroup.map_le_iff_le_comap]
  refine forall₂_congr fun v _ ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply]
    exact h hg
  · have hg' := h hg
    rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply] at hg'
    exact hg'

/-- **Exact nonvanishing characterization for smoothed depleted Artin–Hecke `L`-values at `s = 0`
(`H5` / DK §5.2):** for an odd character `ψ` of any abelian CM extension `H / F`,
`((∏ v ∈ T, (1 - χ_ψ(v) * N v)) * (∏ v ∈ S, (1 - χ_ψ(v))) * L_F(0, ψ)) ≠ 0` if and only if
`∀ v ∈ S, ¬ decompGroup (placeOver v) ≤ ker χ_ψ`.
Next consumer: `New.BrumerStark.prod_nonvanishing_sum_theta_mul_eq`. -/
theorem smoothed_depleted_artinHeckeL_zero_ne_zero_iff
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [IsGalois F H] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (S T : Finset (FinPlace F))
    {ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hψ : ψ c ≠ 1) :
    ((∏ v ∈ T, (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
     (∏ v ∈ S, (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) *
      QZChar.artinHeckeL (pullbackQZChar U ψ) 0) ≠ 0 ↔
    ∀ v ∈ S, ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) := by
  have hT_ne : (∏ v ∈ T, (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ QZChar.one_sub_artinHeckeChar_mul_q_ne_zero _ v
  have hL_ne : QZChar.artinHeckeL (pullbackQZChar U ψ) 0 ≠ 0 :=
    artinHeckeL_zero_ne_zero_of_odd (H := H) U c U_plus hU_plus hψ
  rw [mul_ne_zero_iff, mul_ne_zero_iff, and_iff_left hL_ne, and_iff_right hT_ne,
    Finset.prod_ne_zero_iff]
  refine forall₂_congr fun v _ ↦ not_congr (QZChar.one_sub_artinHeckeChar_eq_zero_iff (pullbackQZChar U ψ) v)

/-- **Unified single-prime nonvanishing odd-character Euler depletion at `s = 0` (`H5` / DK §5.2):**
for ANY abelian CM extension `H / F` (`U, c, U_plus`) and ANY finite place `v : FinPlace F`
(split, inert, OR ramified in `H / F`; CM-fixed OR split in `H / H⁺`), there is a positive integer
`e_v` — namely `f(w / H⁺)^{#{w ∣ v}}` when `c ∈ D_v`, and `f(w / F)^{#{u⁺ ∣ v}}` when `c ∉ D_v` —
such that
`∏_{ψ odd, D_v ≰ ker ψ} (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal) = (e_v : ℂ)`.
Next consumer: `prod_nonvanishing_depletion_mul_odd_eq_even`. -/
theorem prod_odd_nonvanishing_depletion_eq_nat
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [IsGalois F H] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (v : FinPlace F) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∃ e : ℕ, 0 < e ∧
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
            ψ c ≠ 1 ∧ ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ)),
          (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) = (e : ℂ) ∧
      (∀ w : FinPlace H, w.below F = v →
        e = if c ∈ (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup) then
              w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) ^ {u : FinPlace H | u.below F = v}.ncard
            else
              w.asIdeal.inertiaDeg (𝓞 F) ^
                {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard) := by
  intro hFinG hFintypeHom
  obtain ⟨w₀, hw₀⟩ := FinPlace.comap_surjective (algebraMap F H) v
  by_cases hD : c ∈ (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
  · -- Case 1: `c ∈ D_v`, so no odd character kills `D_v`, and `w.below F = v → star w = w`.
    have hfilter_eq : Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
          ψ c ≠ 1 ∧ ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ)) =
        Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1) := by
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hψc hle
      obtain ⟨γ, hγD, hγc⟩ := hD
      have hker : γ ∈ QZChar.ker (pullbackQZChar U ψ) := hle hγD
      rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply] at hker
      exact hψc (hγc ▸ hker)
    have hfix : ∀ w : FinPlace H, w.below F = v → star w = w := by
      intro w hw
      obtain ⟨γ, hγD, hγc⟩ := hD
      let A := placeOver w
      have hAw : IsPlaceOver A w := w.isPlaceOver_placeOver
      have hAv : IsPlaceOver A v := hw ▸ hAw.isPlaceOver_below
      obtain ⟨τ, hτ⟩ := (v.isPlaceOver_placeOver).exists_smul Gal(Ω/F) hAv
      have hγ'D : τ * γ * τ⁻¹ ∈ decompGroup Gal(Ω/F) A := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hτ]
        have hγA : γ • placeOver v = placeOver v := MulAction.mem_stabilizer_iff.1 hγD
        have hinv : τ⁻¹ • (τ • placeOver v) = placeOver v := inv_smul_smul τ _
        rw [hinv, hγA]
      have hγ'c : QuotientGroup.mk (s := U.toSubgroup) (τ * γ * τ⁻¹) = c := by
        change QuotientGroup.mk (s := U.toSubgroup) γ = c at hγc
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hγc,
          IsMulCommutative.is_comm.comm _ c, mul_assoc, mul_inv_cancel, mul_one]
      apply IsDedekindDomain.HeightOneSpectrum.ext
      ext y
      rw [mem_star_place, ← hAw (star y), ← hAw y, coe_star_ringOfIntegers]
      rw [← lift_conj_smul_algebraMap (H := H) U c U_plus hU_plus (hc1 := hc1) hγ'c (y : H)]
      have hstab : (τ * γ * τ⁻¹) • A = A := MulAction.mem_stabilizer_iff.1 hγ'D
      have hval := smul_apply_smul_lt_one_iff (A := A) (τ * γ * τ⁻¹) (x := algebraMap H Ω (y : H))
      rw [hstab] at hval
      exact hval
    have hdep := prod_odd_depletion_eq_inertiaDeg_pow_of_cmFixed U c hc2 hc1 U_plus hU_plus hfix
    refine ⟨w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) ^ {u : FinPlace H | u.below F = v}.ncard,
      ?_, ?_, ?_⟩
    · exact pow_pos (w₀.asIdeal.inertiaDeg_pos (𝓞 (maximalRealSubfield H))) _
    · rw [hfilter_eq, hdep w₀ hw₀, Nat.cast_pow]
    · intro w hw
      rw [ite_eq_left hD]
      have heq : ((w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) ^
            {u : FinPlace H | u.below F = v}.ncard : ℕ) : ℂ) =
          ((w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) ^
            {u : FinPlace H | u.below F = v}.ncard : ℕ) : ℂ) := by
        push_cast
        exact (hdep w hw).symm.trans (hdep w₀ hw₀)
      exact_mod_cast heq.symm
  · -- Case 2: `c ∉ D_v`.
    have hdep := prod_odd_nonvanishing_depletion_eq_of_notMem_decomp U hc2 hc1 U_plus hU_plus hD
    refine ⟨w₀.asIdeal.inertiaDeg (𝓞 F) ^
        {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard, ?_, ?_, ?_⟩
    · exact pow_pos (w₀.asIdeal.inertiaDeg_pos (𝓞 F)) _
    · rw [hdep w₀ hw₀, Nat.cast_pow]
    · intro w hw
      rw [ite_eq_right hD]
      have heq : ((w.asIdeal.inertiaDeg (𝓞 F) ^
            {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard : ℕ) : ℂ) =
          ((w₀.asIdeal.inertiaDeg (𝓞 F) ^
            {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard : ℕ) : ℂ) := by
        push_cast
        exact (hdep w hw).symm.trans (hdep w₀ hw₀)
      exact_mod_cast heq.symm

/-- **Inclusion–exclusion product formula for nonvanishing odd characters (`H5` / DK §5.2):**
for ANY finite abelian CM extension `H / F`, ANY finite depleted set `S`, and ANY function
`f : QZChar Gal(Ω/F) → M` into a commutative monoid, let `Ω_S` be the odd characters with
`∀ v ∈ S, ¬ D_v ≤ ker χ_ψ`. Then
`(∏_{ψ ∈ Ω_S} f(χ_ψ)) * ∏_{I ⊆ S, Odd |I|, c ∉ D_I} (∏_{ψ odd of H_I} f(χ_ψ)) =`
`  ∏_{I ⊆ S, Even |I|, c ∉ D_I} (∏_{ψ odd of H_I} f(χ_ψ))`.
Next consumer: `New.BrumerStark.norm_prod_nonvanishing_smoothed_depleted_artinHeckeL_zero_mul_eq`
and `New.BrumerStark.pow_factorization_nonvanishing_smoothed_L_zero_mul_odd_eq_even`. -/
theorem prod_nonvanishing_odd_mul_odd_subfields_eq_even_subfields {M : Type*} [CommMonoid M]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (c : Gal(Ω/F) ⧸ U.toSubgroup) (S : Finset (FinPlace F))
    (f : QZChar Gal(Ω/F) → M) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
          ψ c ≠ 1 ∧ ∀ v ∈ S, ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ)),
        f (pullbackQZChar U ψ)) *
      (∏ I ∈ S.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ decompSubgroupFinset U I),
        let U_I := abelianSubgroup U (decompSubgroupFinset U I)
        let _ : Finite (Gal(Ω/F) ⧸ U_I.toSubgroup) := U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
        let _ : Fintype ((Gal(Ω/F) ⧸ U_I.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
        ∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(Ω/F) ⧸ U_I.toSubgroup) →* Multiplicative QZ ↦
            ψI (abelianSubgroupConj U c (decompSubgroupFinset U I)) ≠ 1),
          f (pullbackQZChar U_I ψI)) =
    ∏ I ∈ S.powerset.filter (fun I ↦ Even I.card ∧ c ∉ decompSubgroupFinset U I),
      let U_I := abelianSubgroup U (decompSubgroupFinset U I)
      let _ : Finite (Gal(Ω/F) ⧸ U_I.toSubgroup) := U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
      let _ : Fintype ((Gal(Ω/F) ⧸ U_I.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
      ∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(Ω/F) ⧸ U_I.toSubgroup) →* Multiplicative QZ ↦
          ψI (abelianSubgroupConj U c (decompSubgroupFinset U I)) ≠ 1),
        f (pullbackQZChar U_I ψI) := by
  intro hFinG hFintypeHom
  let Ω_odd : Finset ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) :=
    Finset.univ.filter (fun ψ ↦ ψ c ≠ 1)
  let Z : FinPlace F → Finset ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) :=
    fun v ↦ Finset.univ.filter (fun ψ ↦ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ))
  have hie := prod_sdiff_biUnion_mul_prod_odd_eq_prod_even Ω_odd S Z (fun ψ ↦ f (pullbackQZChar U ψ))
  have hsdiff : Ω_odd \ S.biUnion Z = Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
      ψ c ≠ 1 ∧ ∀ v ∈ S, ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ)) := by
    ext ψ
    simp [Ω_odd, Z]
  have hfilter_I (I : Finset (FinPlace F)) :
      Ω_odd.filter (fun ψ ↦ ∀ v ∈ I, ψ ∈ Z v) =
        Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
          ψ c ≠ 1 ∧ decompSubgroupFinset U I ≤ ψ.ker) := by
    ext ψ
    simp only [Ω_odd, Z, Finset.mem_filter, Finset.mem_univ, true_and, decompSubgroupFinset_le_ker_iff]
  have hdrop_c (P : Finset (FinPlace F) → Prop) [DecidablePred P] :
      (∏ I ∈ S.powerset.filter P,
          ∏ ψ ∈ Ω_odd.filter (fun ψ ↦ ∀ v ∈ I, ψ ∈ Z v), f (pullbackQZChar U ψ)) =
      ∏ I ∈ S.powerset.filter (fun I ↦ P I ∧ c ∉ decompSubgroupFinset U I),
        let U_I := abelianSubgroup U (decompSubgroupFinset U I)
        let _ : Finite (Gal(Ω/F) ⧸ U_I.toSubgroup) := U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
        let _ : Fintype ((Gal(Ω/F) ⧸ U_I.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
        ∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(Ω/F) ⧸ U_I.toSubgroup) →* Multiplicative QZ ↦
            ψI (abelianSubgroupConj U c (decompSubgroupFinset U I)) ≠ 1),
          f (pullbackQZChar U_I ψI) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (s := S.powerset.filter P) (p := fun I ↦ c ∉ decompSubgroupFinset U I)
      (f := fun I ↦ ∏ ψ ∈ Ω_odd.filter (fun ψ ↦ ∀ v ∈ I, ψ ∈ Z v), f (pullbackQZChar U ψ))
    rw [← hsplit]
    have hone : (∏ I ∈ (S.powerset.filter P).filter (fun I ↦ ¬ c ∉ decompSubgroupFinset U I),
        ∏ ψ ∈ Ω_odd.filter (fun ψ ↦ ∀ v ∈ I, ψ ∈ Z v), f (pullbackQZChar U ψ)) = 1 := by
      refine Finset.prod_eq_one fun I hI ↦ ?_
      have hcI : c ∈ decompSubgroupFinset U I := not_not.1 (Finset.mem_filter.1 hI).2
      have hemp : Ω_odd.filter (fun ψ ↦ ∀ v ∈ I, ψ ∈ Z v) = ∅ := by
        rw [hfilter_I, Finset.filter_eq_empty_iff]
        rintro ψ _ ⟨hψc, hle⟩
        exact hψc (hle hcI)
      rw [hemp, Finset.prod_empty]
    rw [hone, mul_one, Finset.filter_filter]
    refine Finset.prod_congr rfl fun I _ ↦ ?_
    rw [hfilter_I I]
    exact prod_odd_ker_ge_eq_prod_odd_subfield U c (decompSubgroupFinset U I) f
  rw [hsdiff, hdrop_c (fun I ↦ Odd I.card), hdrop_c (fun I ↦ Even I.card)] at hie
  exact hie

/-- Exact positive integer nonvanishing Euler depletion factor `E(H_K, v)` for the abelian CM
subfield `H_K = abelianQuotSubfield U K` at a finite place `v : FinPlace F`:
* `1` if `c ∈ K`;
* `f(w / H_K⁺) ^ #{u : FinPlace H_K | u.below F = v}` (always a power of `2`!) if `c ∉ K` and
  `c_K ∈ D_v(H_K)`;
* `f(w / F) ^ #{u : FinPlace H_K⁺ | u.below F = v}` if `c ∉ K` and `c_K ∉ D_v(H_K)`.
Next consumer: `prod_nonvanishing_depletion_mul_odd_eq_even` and `New.BrumerStark.NonvanishingRayClassIndex`. -/
def abelianQuotDepletionFactor
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) (v : FinPlace F) : ℕ :=
  if hcK : c ∉ K then
    let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
    let _ : EmbeddedNumberField (abelianQuotSubfield U K) :=
      embeddedNumberField_abelianQuotSubfield (H := H) U K
    let _ : IsCMField (abelianQuotSubfield U K) :=
      isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc1 hcK
    let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      algebra_F_maxReal_abelianQuotSubfield (H := H) U K
    let _ : IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K))
        (abelianQuotSubfield U K) :=
      isScalarTower_F_maxReal_abelianQuotSubfield (H := H) U K
    let _ : IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K)) Ω :=
      isScalarTower_F_maxReal_abelianQuotSubfield_Ω (H := H) U K
    let _ : IsProGalois (abelianSubgroupPlus U c K).toSubgroup
        (maximalRealSubfield (abelianQuotSubfield U K)) Ω :=
      isProGalois_abelianSubgroupPlus (H := H) U c U_plus hU_plus K hc2 hc1
    let _ : IsGalois F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      isGalois_maxReal_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc2 hc1
    (prod_odd_nonvanishing_depletion_eq_nat (H := abelianQuotSubfield U K)
      (abelianSubgroup U K) (abelianSubgroupConj_mul_self U hc2 K)
      (abelianSubgroupConj_ne_one U hcK) (abelianSubgroupPlus U c K) rfl v).choose
  else 1

lemma abelianQuotDepletionFactor_pos
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) (v : FinPlace F) :
    0 < abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus K v := by
  by_cases hcK : c ∉ K
  · let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
    let _ : EmbeddedNumberField (abelianQuotSubfield U K) :=
      embeddedNumberField_abelianQuotSubfield (H := H) U K
    let _ : IsCMField (abelianQuotSubfield U K) :=
      isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc1 hcK
    let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      algebra_F_maxReal_abelianQuotSubfield (H := H) U K
    let _ : IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K))
        (abelianQuotSubfield U K) :=
      isScalarTower_F_maxReal_abelianQuotSubfield (H := H) U K
    let _ : IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K)) Ω :=
      isScalarTower_F_maxReal_abelianQuotSubfield_Ω (H := H) U K
    let _ : IsProGalois (abelianSubgroupPlus U c K).toSubgroup
        (maximalRealSubfield (abelianQuotSubfield U K)) Ω :=
      isProGalois_abelianSubgroupPlus (H := H) U c U_plus hU_plus K hc2 hc1
    let _ : IsGalois F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      isGalois_maxReal_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc2 hc1
    simp only [abelianQuotDepletionFactor, dite_eq_left hcK]
    exact (prod_odd_nonvanishing_depletion_eq_nat (H := abelianQuotSubfield U K)
      (abelianSubgroup U K) (abelianSubgroupConj_mul_self U hc2 K)
      (abelianSubgroupConj_ne_one U hcK) (abelianSubgroupPlus U c K) rfl v).choose_spec.1
  · simp only [abelianQuotDepletionFactor, dite_eq_right hcK]
    exact Nat.one_pos

lemma abelianQuotDepletionFactor_spec
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)} (hcK : c ∉ K) (v : FinPlace F) :
    let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
    let _ : IsCMField (abelianQuotSubfield U K) :=
      isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc1 hcK
    let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      algebra_F_maxReal_abelianQuotSubfield (H := H) U K
    let U_K := abelianSubgroup U K
    let _ : Finite (Gal(Ω/F) ⧸ U_K.toSubgroup) := U_K.toSubgroup.quotient_finite_of_isOpen U_K.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U_K.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψK ∈ Finset.univ.filter (fun ψK : (Gal(Ω/F) ⧸ U_K.toSubgroup) →* Multiplicative QZ ↦
          ψK (abelianSubgroupConj U c K) ≠ 1 ∧
          ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U_K ψK)),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U_K ψK) v.asIdeal)) =
      (abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus K v : ℂ) ∧
    (∀ w : FinPlace (abelianQuotSubfield U K), w.below F = v →
      abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus K v =
        if abelianSubgroupConj U c K ∈
            (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_K.toSubgroup) then
          w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield (abelianQuotSubfield U K))) ^
            {u : FinPlace (abelianQuotSubfield U K) | u.below F = v}.ncard
        else
          w.asIdeal.inertiaDeg (𝓞 F) ^
            {u : FinPlace (maximalRealSubfield (abelianQuotSubfield U K)) | u.below F = v}.ncard) := by
  intro _ _ _ U_K _ _
  let _ : EmbeddedNumberField (abelianQuotSubfield U K) :=
    embeddedNumberField_abelianQuotSubfield (H := H) U K
  let _ : IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K))
      (abelianQuotSubfield U K) :=
    isScalarTower_F_maxReal_abelianQuotSubfield (H := H) U K
  let _ : IsScalarTower F (maximalRealSubfield (abelianQuotSubfield U K)) Ω :=
    isScalarTower_F_maxReal_abelianQuotSubfield_Ω (H := H) U K
  let _ : IsProGalois (abelianSubgroupPlus U c K).toSubgroup
      (maximalRealSubfield (abelianQuotSubfield U K)) Ω :=
    isProGalois_abelianSubgroupPlus (H := H) U c U_plus hU_plus K hc2 hc1
  let _ : IsGalois F (maximalRealSubfield (abelianQuotSubfield U K)) :=
    isGalois_maxReal_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc2 hc1
  simp only [abelianQuotDepletionFactor, dite_eq_left hcK]
  exact (prod_odd_nonvanishing_depletion_eq_nat (H := abelianQuotSubfield U K)
    U_K (abelianSubgroupConj_mul_self U hc2 K) (abelianSubgroupConj_ne_one U hcK)
    (abelianSubgroupPlus U c K) rfl v).choose_spec.2

/-- When `c ∈ D_v` (or `c ∈ K`), `abelianQuotDepletionFactor U hc2 hc1 U_plus hU_plus K v` is a
power of `2` (hence its odd-prime `ℓ`-valuation is `0`!). -/
lemma abelianQuotDepletionFactor_factorization_eq_zero_of_mem_decomp
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) {v : FinPlace F}
    (hcD : c ∈ (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup))
    {ℓ : ℕ} (hℓ : ℓ ≠ 2) :
    (abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus K v).factorization ℓ = 0 := by
  by_cases hcK : c ∉ K
  · let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
    let _ : IsCMField (abelianQuotSubfield U K) :=
      isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc1 hcK
    let _ : Algebra F (maximalRealSubfield (abelianQuotSubfield U K)) :=
      algebra_F_maxReal_abelianQuotSubfield (H := H) U K
    let HK := abelianQuotSubfield U K
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap F HK) v
    have hcDK : abelianSubgroupConj U c K ∈
        (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' (abelianSubgroup U K).toSubgroup) := by
      obtain ⟨γ, hγD, hγc⟩ := hcD
      refine ⟨γ, hγD, ?_⟩
      change abelianSubgroupQuotMap U K (QuotientGroup.mk γ) = abelianSubgroupQuotMap U K c
      exact congrArg (abelianSubgroupQuotMap U K) hγc
    have heq := (abelianQuotDepletionFactor_spec (H := H) U hc2 hc1 U_plus hU_plus hcK v).2 w hw
    rw [ite_eq_left hcDK] at heq
    have hfdvd : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield HK)) ∣ 2 := by
      have hsum := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := maximalRealSubfield HK)
      rw [Algebra.IsQuadraticExtension.finrank_eq_two] at hsum
      exact ⟨{u : FinPlace HK | u.below (maximalRealSubfield HK) =
          w.below (maximalRealSubfield HK)}.ncard *
        w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield HK)), by rw [← hsum]; ring⟩
    have hf_fac : (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield HK))).factorization ℓ = 0 := by
      rcases Nat.dvd_prime Nat.prime_two |>.1 hfdvd with h1 | h2
      · simp [h1]
      · rw [h2, Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, ite_eq_right hℓ.symm]
    rw [heq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hf_fac, mul_zero]
  · simp [abelianQuotDepletionFactor, dite_eq_right hcK]

/-- **Explicit inclusion–exclusion integer ratio for each nonvanishing odd-character Euler depletion
factor (`H5` / DK §5.2):** for ANY abelian CM extension `H / F`, ANY finite `S`, and ANY `v ∈ S`:
`(∏_{ψ ∈ Ω_S} (1 - χ_ψ(v))) * (∏_{I ⊆ S \ {v}, Odd |I|, c ∉ D_I} E(H_I, v)) =`
`  ∏_{I ⊆ S \ {v}, Even |I|, c ∉ D_I} E(H_I, v)`
where `E(H_I, v) = abelianQuotDepletionFactor U hc2 hc1 U_plus hU_plus (decompSubgroupFinset U I) v`.
Next consumer: `New.BrumerStark.norm_prod_nonvanishing_smoothed_depleted_artinHeckeL_zero_mul_eq`. -/
theorem prod_nonvanishing_depletion_mul_odd_eq_even
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (S : Finset (FinPlace F)) {v : FinPlace F} (hv : v ∈ S) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
          ψ c ≠ 1 ∧ ∀ u ∈ S, ¬ decompGroup Gal(Ω/F) (placeOver u) ≤ QZChar.ker (pullbackQZChar U ψ)),
        (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) *
      ((∏ I ∈ (S.erase v).powerset.filter (fun I ↦ Odd I.card ∧ c ∉ decompSubgroupFinset U I),
          abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus
            (decompSubgroupFinset U I) v : ℕ) : ℂ) =
    ((∏ I ∈ (S.erase v).powerset.filter (fun I ↦ Even I.card ∧ c ∉ decompSubgroupFinset U I),
        abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus
          (decompSubgroupFinset U I) v : ℕ) : ℂ) := by
  intro hFinG hFintypeHom
  let Ω_v : Finset ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) :=
    Finset.univ.filter (fun ψ ↦ ψ c ≠ 1 ∧
      ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ))
  let Z : FinPlace F → Finset ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) :=
    fun u ↦ Finset.univ.filter (fun ψ ↦ decompGroup Gal(Ω/F) (placeOver u) ≤ QZChar.ker (pullbackQZChar U ψ))
  let S' : Finset (FinPlace F) := S.erase v
  have hie := prod_sdiff_biUnion_mul_prod_odd_eq_prod_even Ω_v S' Z
    (fun ψ ↦ (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal))
  have hsdiff : Ω_v \ S'.biUnion Z =
      Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
        ψ c ≠ 1 ∧ ∀ u ∈ S, ¬ decompGroup Gal(Ω/F) (placeOver u) ≤ QZChar.ker (pullbackQZChar U ψ)) := by
    ext ψ
    simp only [Ω_v, S', Z, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_erase, not_exists, not_and]
    constructor
    · rintro ⟨⟨hψc, hnotv⟩, hrest⟩
      refine ⟨hψc, fun u hu ↦ ?_⟩
      by_cases huv : u = v
      · exact huv ▸ hnotv
      · exact hrest u ⟨huv, hu⟩
    · rintro ⟨hψc, hall⟩
      exact ⟨⟨hψc, hall v hv⟩, fun u hu ↦ hall u hu.2⟩
  have hI_eq (I : Finset (FinPlace F)) :
      (∏ ψ ∈ Ω_v.filter (fun ψ ↦ ∀ u ∈ I, ψ ∈ Z u),
          (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
      (abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus
        (decompSubgroupFinset U I) v : ℂ) := by
    let K := decompSubgroupFinset U I
    by_cases hcK : c ∈ K
    · have hemp : Ω_v.filter (fun ψ ↦ ∀ u ∈ I, ψ ∈ Z u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ψ hψ hall
        have hle : K ≤ ψ.ker := (decompSubgroupFinset_le_ker_iff U I ψ).2 fun u hu ↦
          (Finset.mem_filter.1 (hall u hu)).2
        exact (Finset.mem_filter.1 hψ).2.1 (hle hcK)
      rw [hemp, Finset.prod_empty]
      change (1 : ℂ) = (abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus K v : ℂ)
      rw [abelianQuotDepletionFactor, dite_eq_right (not_not.2 hcK), Nat.cast_one]
    · let U_K := abelianSubgroup U K
      let c_K := abelianSubgroupConj U c K
      let _ : Finite (Gal(Ω/F) ⧸ U_K.toSubgroup) := U_K.toSubgroup.quotient_finite_of_isOpen U_K.isOpen'
      let _ : Fintype ((Gal(Ω/F) ⧸ U_K.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
      have htrans := prod_odd_ker_ge_eq_prod_odd_subfield U c K
        (fun χ ↦ if ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ
                 then (1 - QZChar.artinHeckeChar χ v.asIdeal) else 1)
      have hL_eq : (∏ ψ ∈ Ω_v.filter (fun ψ ↦ ∀ u ∈ I, ψ ∈ Z u),
            (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
          ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦
              ψ c ≠ 1 ∧ K ≤ ψ.ker),
            (if ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ)
             then (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal) else 1) := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext ψ
        simp only [Ω_v, Z, Finset.mem_filter, Finset.mem_univ, true_and, K,
          decompSubgroupFinset_le_ker_iff]
        tauto
      have hR_eq : (∏ ψK ∈ Finset.univ.filter (fun ψK : (Gal(Ω/F) ⧸ U_K.toSubgroup) →* Multiplicative QZ ↦
              ψK c_K ≠ 1),
            (if ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U_K ψK)
             then (1 - QZChar.artinHeckeChar (pullbackQZChar U_K ψK) v.asIdeal) else 1)) =
          ∏ ψK ∈ Finset.univ.filter (fun ψK : (Gal(Ω/F) ⧸ U_K.toSubgroup) →* Multiplicative QZ ↦
              ψK c_K ≠ 1 ∧ ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U_K ψK)),
            (1 - QZChar.artinHeckeChar (pullbackQZChar U_K ψK) v.asIdeal) := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext ψK; simp
      rw [hL_eq, htrans, hR_eq]
      exact (abelianQuotDepletionFactor_spec (H := H) U hc2 hc1 U_plus hU_plus hcK v).1
  have hdrop_c (P : Finset (FinPlace F) → Prop) [DecidablePred P] :
      (∏ I ∈ S'.powerset.filter P,
          ∏ ψ ∈ Ω_v.filter (fun ψ ↦ ∀ u ∈ I, ψ ∈ Z u),
            (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) =
      ((∏ I ∈ S'.powerset.filter (fun I ↦ P I ∧ c ∉ decompSubgroupFinset U I),
          abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus
            (decompSubgroupFinset U I) v : ℕ) : ℂ) := by
    rw [Finset.prod_congr rfl (fun I _ ↦ hI_eq I), ← Nat.cast_prod]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (s := S'.powerset.filter P)
      (p := fun I ↦ c ∉ decompSubgroupFinset U I)]
    have hone : (∏ I ∈ (S'.powerset.filter P).filter (fun I ↦ ¬ c ∉ decompSubgroupFinset U I),
        abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus
          (decompSubgroupFinset U I) v) = 1 :=
      Finset.prod_eq_one fun I hI ↦ by
        simp [abelianQuotDepletionFactor, dite_eq_right (Finset.mem_filter.1 hI).2]
    rw [hone, mul_one, Finset.filter_filter]
  rw [hsdiff, hdrop_c (fun I ↦ Odd I.card), hdrop_c (fun I ↦ Even I.card)] at hie
  exact hie

end NonvanishingOddProducts

/-! ## Section 5: Cyclic `2`-Power Character Subfield `H_χ = abelianQuotSubfield U χ.ker` (`L1-C` / Dyadic H5)

For any abelian CM extension `H / F` whose Galois group `Q = Gal(Ω/F) ⧸ U` is a finite `2`-group
(in particular every dyadic cyclotomic layer `H_b = layerField 2 E b / E⁺`) and any odd character
`χ : Q →* Multiplicative QZ` (`χ c ≠ 1`):
1. The character quotient `Q_χ = Gal(Ω/F) ⧸ abelianSubgroup U χ.ker` is a finite **cyclic `2`-group**
   in which `c_χ = abelianSubgroupConj U c χ.ker` is the **unique element of order `2`**.
2. Every nontrivial subgroup `D ≤ Q_χ` contains `c_χ`; consequently, for every finite place `v` of `F`
   with `¬ D_v ≤ ker χ` (equivalently `1 - χ(v) ≠ 0`), EVERY place `w` of `H_χ = abelianQuotSubfield U χ.ker`
   above `v` is fixed by complex conjugation (`star w = w`, so `Σ(H_χ) = Σ_c(H_χ)` automatically!).
3. Every odd character `ψ` of `Q_χ` is faithful (`ψ.ker = ⊥`), so the odd characters of `H_χ` are
   precisely the characters of `Q` with `ψ.ker = χ.ker` (the single `Gal(ℚ_2(χ)/ℚ_2)`-orbit of `χ`),
   every factor in `∏_{ψ odd on H_χ} L_{S, T}(0, ψ)` is nonzero, and the `S`-depletion matches
   `DyadicConeIndex.cm_cone_card_eq_smoothed_depleted_L_zero` on `H_χ` with zero inclusion–exclusion!
-/

section CyclicTwoPowerSubfield

/-- Every finite group admitting an injective homomorphism into `Multiplicative QZ` is cyclic
(since `qzToComplex` embeds it into `rootsOfUnity (Nat.card G) ℂ`). -/
theorem isCyclic_of_injective_mulQZ {G : Type*} [Group G] [Finite G]
    (φ : G →* Multiplicative QZ) (hφ : Function.Injective φ) : IsCyclic G := by
  let _ : Fintype G := Fintype.ofFinite G
  let n : ℕ+ := ⟨Fintype.card G, Fintype.card_pos⟩
  let toRoots : G →* rootsOfUnity n ℂ :=
    { toFun := fun g ↦ ⟨qzToComplex (φ g), by
        show (qzToComplex (φ g)) ^ (n : ℕ) = 1
        rw [← map_pow, ← map_pow, show (n : ℕ) = Fintype.card G from rfl, pow_card_eq_one, map_one, map_one]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by simp) }
  have htoRoots_inj : Function.Injective toRoots := fun g₁ g₂ h ↦
    hφ (qzToComplex_injective (congrArg Subtype.val h))
  exact isCyclic_of_injective toRoots htoRoots_inj

/-- In any finite cyclic group `G`, there is at most one element of order `2`:
if `x * x = 1`, `x ≠ 1`, `c * c = 1`, `c ≠ 1`, then `x = c`. -/
theorem eq_of_sq_eq_one_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {c x : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (hx2 : x * x = 1) (hx1 : x ≠ 1) : x = c := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord_g : orderOf g = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv hg)
  have hord_c : orderOf c = 2 := by
    have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, hc2])
    have hne1 : orderOf c ≠ 1 := fun h1 ↦ hc1 (orderOf_eq_one_iff.1 h1)
    exact (Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left hne1
  have hord_x : orderOf x = 2 := by
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, hx2])
    have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx1 (orderOf_eq_one_iff.1 h1)
    exact (Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left hne1
  have hmem_pow {y : G} (hy : orderOf y = 2) : y = g ^ (Fintype.card G / 2) := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg y)
    let m : ℕ := (k % (Fintype.card G : ℤ)).toNat
    have hm_lt : m < Fintype.card G := by
      have hpos : (0 : ℤ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
      have hlt : k % (Fintype.card G : ℤ) < Fintype.card G := Int.emod_lt_of_pos k hpos
      have hnn : 0 ≤ k % (Fintype.card G : ℤ) := Int.emod_nonneg k hpos.ne'
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm ▸ hlt
    have hy_eq : g ^ m = y := by
      have hnn : 0 ≤ k % (Fintype.card G : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg hnn]
      apply zpow_eq_zpow_iff_modEq.2
      rw [hord_g]
      exact (Int.modEq_iff_dvd.2 ⟨k / (Fintype.card G : ℤ), by
        linarith [Int.mul_ediv_add_emod k (Fintype.card G : ℤ)]⟩)
    have h2m_dvd : Fintype.card G ∣ 2 * m := by
      rw [← hord_g]
      exact orderOf_dvd_iff_pow_eq_one.2 (by
        rw [mul_comm, pow_mul, hy_eq, ← hy, pow_orderOf_eq_one])
    have hm_ne0 : m ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hy_eq
      exact (show (1 : G) ≠ y from fun h1 ↦ by rw [← h1, orderOf_one] at hy; norm_num at hy) hy_eq
    have h2_dvd : 2 ∣ Fintype.card G := hord_c ▸ orderOf_dvd_card
    obtain ⟨q, hq⟩ := h2m_dvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq; exact absurd hq hm_ne0
      · exact hpos
    have hq_lt2 : q < 2 := by
      by_contra hge
      have h1 : 2 * Fintype.card G ≤ Fintype.card G * q := by nlinarith
      linarith
    have hq1 : q = 1 := by omega
    have hm_eq : m = Fintype.card G / 2 := by rw [hq1, mul_one] at hq; omega
    rw [← hy_eq, hm_eq]
  exact (hmem_pow hord_x).trans (hmem_pow hord_c).symm

/-- In any finite cyclic `2`-group `G` with an involution `c` (`c * c = 1`, `c ≠ 1`), EVERY nontrivial
subgroup `D ≤ G` contains `c`! -/
theorem mem_of_ne_bot_of_isCyclic_isPGroup_two {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (h2 : IsPGroup 2 G) {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    {D : Subgroup G} (hD : D ≠ ⊥) : c ∈ D := by
  have hex : ∃ x ∈ D, x ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hD (eq_bot_iff.2 fun x hx ↦ Subgroup.mem_bot.2 (hall x hx))
  obtain ⟨x, hxD, hx1⟩ := hex
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 h2 x
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [pow_zero] at hk; exact absurd (orderOf_eq_one_iff.1 hk) hx1
    · exact hpos
  let y : G := x ^ (2 ^ (k - 1))
  have hyD : y ∈ D := D.pow_mem hxD _
  have hy2 : y * y = 1 := by
    change x ^ (2 ^ (k - 1)) * x ^ (2 ^ (k - 1)) = 1
    rw [← pow_add, ← two_mul, ← pow_succ', Nat.sub_add_cancel hk_pos, ← hk, pow_orderOf_eq_one]
  have hy1 : y ≠ 1 := by
    intro h1
    have hdvd : orderOf x ∣ 2 ^ (k - 1) := orderOf_dvd_of_pow_eq_one h1
    rw [hk] at hdvd
    have hle : 2 ^ k ≤ 2 ^ (k - 1) := Nat.le_of_dvd (by positivity) hdvd
    have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (Nat.sub_lt hk_pos Nat.zero_lt_one)
    exact not_le_of_gt hlt hle
  rw [← eq_of_sq_eq_one_of_isCyclic hc2 hc1 hy2 hy1]
  exact hyD

variable {F : Type} [Field F] [EmbeddedNumberField F]

/-- For any finite abelian quotient `Gal(Ω/F) ⧸ U` and any character `χ : (Gal(Ω/F) ⧸ U) →* Multiplicative QZ`,
the quotient `Gal(Ω/F) ⧸ abelianSubgroup U χ.ker` is **cyclic**. -/
theorem isCyclic_abelianSubgroup_quotient_ker
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) :
    IsCyclic (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) := by
  let _ : Finite (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) :=
    (abelianSubgroup U χ.ker).toSubgroup.quotient_finite_of_isOpen (abelianSubgroup U χ.ker).isOpen'
  let qMap := abelianSubgroupQuotMap U χ.ker
  let e : ((Gal(Ω/F) ⧸ U.toSubgroup) ⧸ χ.ker) ≃* (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) :=
    (QuotientGroup.quotientMulEquivOfEq (abelianSubgroupQuotMap_ker U χ.ker).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective qMap (abelianSubgroupQuotMap_surjective U χ.ker))
  let φ : (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) →* Multiplicative QZ :=
    (QuotientGroup.kerLift χ).comp e.symm.toMonoidHom
  exact isCyclic_of_injective_mulQZ φ ((QuotientGroup.kerLift_injective χ).comp e.symm.injective)

/-- Any quotient `Gal(Ω/F) ⧸ abelianSubgroup U K` of a `p`-group quotient `Gal(Ω/F) ⧸ U` is a `p`-group. -/
theorem isPGroup_abelianSubgroup_quotient {p : ℕ}
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (hp : IsPGroup p (Gal(Ω/F) ⧸ U.toSubgroup))
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    IsPGroup p (Gal(Ω/F) ⧸ (abelianSubgroup U K).toSubgroup) :=
  hp.of_surjective (abelianSubgroupQuotMap U K) (abelianSubgroupQuotMap_surjective U K)

/-- For a `2`-group abelian quotient `Gal(Ω/F) ⧸ U` and any odd character `χ` (`χ c ≠ 1`, `c * c = 1`),
every nontrivial subgroup `D ≤ Gal(Ω/F) ⧸ abelianSubgroup U χ.ker` contains `abelianSubgroupConj U c χ.ker`! -/
theorem abelianSubgroupConj_mem_of_ne_bot_of_isPGroup_two
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (h2 : IsPGroup 2 (Gal(Ω/F) ⧸ U.toSubgroup))
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1)
    {χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hχc : χ c ≠ 1)
    {D : Subgroup (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup)} (hD : D ≠ ⊥) :
    abelianSubgroupConj U c χ.ker ∈ D := by
  let _ : Finite (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) :=
    (abelianSubgroup U χ.ker).toSubgroup.quotient_finite_of_isOpen (abelianSubgroup U χ.ker).isOpen'
  let _ : IsCyclic (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) :=
    isCyclic_abelianSubgroup_quotient_ker U χ
  have h2_χ : IsPGroup 2 (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) :=
    isPGroup_abelianSubgroup_quotient U h2 χ.ker
  exact mem_of_ne_bot_of_isCyclic_isPGroup_two h2_χ
    (abelianSubgroupConj_mul_self U hc2 χ.ker)
    (abelianSubgroupConj_ne_one U (by simpa [MonoidHom.mem_ker] using hχc)) hD

/-- **General abelian CM converse:** for ANY finite abelian CM extension `H / F` (`U, c, U_plus`),
if `c` lies in the decomposition group of `v` in `Gal(Ω/F) ⧸ U`, then EVERY place `w` of `H`
above `v` is fixed by complex conjugation (`star w = w`). -/
theorem cmFixed_of_mem_decomp
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup}
    (U_plus : OpenSubgroup Gal(Ω/F)) [U_plus.toSubgroup.Normal]
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : FinPlace F}
    (hcD : c ∈ (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    ∀ w : FinPlace H, w.below F = v → star w = w := by
  let G := Gal(Ω/F) ⧸ U.toSubgroup
  let Gplus := Gal(Ω/F) ⧸ U_plus.toSubgroup
  let _ : Finite G := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let _ : Finite Gplus := U_plus.toSubgroup.quotient_finite_of_isOpen U_plus.isOpen'
  let C : Subgroup G := Subgroup.zpowers c
  let D_v : Subgroup G := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
  let Dp : Subgroup Gplus := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' U_plus.toSubgroup)
  obtain ⟨-, -, -, -, -, -, -, hcard_GD⟩ := local_galois_subgroup_orders U v
  obtain ⟨-, -, -, -, -, -, -, hcard_GDp⟩ := local_galois_subgroup_orders U_plus v
  have hU_le : U.toSubgroup ≤ U_plus.toSubgroup := by
    rw [hU_plus]
    intro g hg
    change QuotientGroup.mk g ∈ C
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact C.one_mem
  let qMap : G →* Gplus := QuotientGroup.map U.toSubgroup U_plus.toSubgroup (MonoidHom.id _) hU_le
  have hqMap_surj : Function.Surjective qMap := fun y ↦ by
    induction y using QuotientGroup.induction_on with | H g => exact ⟨QuotientGroup.mk g, rfl⟩
  have hqMap_ker : qMap.ker = C := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (s := U_plus.toSubgroup) g = 1 ↔ _
      rw [QuotientGroup.eq_one_iff g, hU_plus]; rfl
  have hDp_eq : Dp = D_v.map qMap := by
    ext y
    simp only [Dp, D_v, Subgroup.mem_map]
    exact ⟨fun ⟨g, hg, h⟩ ↦ ⟨QuotientGroup.mk g, ⟨g, hg, rfl⟩, h⟩,
      fun ⟨_, ⟨g, hg, rfl⟩, h⟩ ↦ ⟨g, hg, h⟩⟩
  have hCle : C ≤ D_v := Subgroup.zpowers_le.2 hcD
  have hDC_eq : D_v ⊔ C = D_v := sup_eq_left.2 hCle
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let _ : CommGroup Gplus :=
    { (inferInstance : Group Gplus) with
      mul_comm := fun a b ↦ by
        obtain ⟨x, rfl⟩ := hqMap_surj a
        obtain ⟨y, rfl⟩ := hqMap_surj b
        rw [← map_mul, ← map_mul, mul_comm] }
  have hproj_ker : ((QuotientGroup.mk' Dp).comp qMap).ker = D_v := by
    ext g
    change QuotientGroup.mk (s := Dp) (qMap g) = 1 ↔ g ∈ D_v
    rw [QuotientGroup.eq_one_iff, hDp_eq]
    change g ∈ (D_v.map qMap).comap qMap ↔ g ∈ D_v
    rw [Subgroup.comap_map_eq, hqMap_ker, hDC_eq]
  have hcard_eq : {u : FinPlace H | u.below F = v}.ncard =
      {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard := by
    rw [← hcard_GD, ← hcard_GDp]
    let proj : G →* Gplus ⧸ Dp := (QuotientGroup.mk' Dp).comp qMap
    have hproj_surj : Function.Surjective proj := (QuotientGroup.mk'_surjective Dp).comp hqMap_surj
    exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hproj_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj)).toEquiv
  have hbelow_trans (u : FinPlace H) : (u.below (maximalRealSubfield H)).below F = u.below F :=
    IsDedekindDomain.HeightOneSpectrum.ext (by
      ext x
      change NumberField.RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H)
        (NumberField.RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x) ∈ u.asIdeal ↔
        NumberField.RingOfIntegers.mapRingHom (algebraMap F H) x ∈ u.asIdeal
      have hx : NumberField.RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H)
          (NumberField.RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x) =
          NumberField.RingOfIntegers.mapRingHom (algebraMap F H) x :=
        Subtype.ext (IsScalarTower.algebraMap_apply F (maximalRealSubfield H) H x.1).symm
      rw [hx])
  have hfin_H : ({u : FinPlace H | u.below F = v} : Set (FinPlace H)).Finite := by
    have heq : ({u : FinPlace H | u.below F = v} : Set (FinPlace H)) =
        FinPlace.comap (algebraMap F H) ⁻¹' {v} := by ext u; simp [FinPlace.below]
    rw [heq]
    simpa [Set.preimage_compl] using tendsto_place_comap_cofinite (algebraMap F H)
      ({v} : Set _).toFinite.compl_mem_cofinite
  have hfin_Hp : ({u : FinPlace (maximalRealSubfield H) | u.below F = v} : Set _).Finite := by
    have heq : ({u : FinPlace (maximalRealSubfield H) | u.below F = v} : Set _) =
        FinPlace.comap (algebraMap F (maximalRealSubfield H)) ⁻¹' {v} := by ext u; simp [FinPlace.below]
    rw [heq]
    simpa [Set.preimage_compl] using tendsto_place_comap_cofinite (algebraMap F (maximalRealSubfield H))
      ({v} : Set _).toFinite.compl_mem_cofinite
  let _ : Finite {u : FinPlace H // u.below F = v} := hfin_H.to_subtype
  let _ : Finite {u : FinPlace (maximalRealSubfield H) // u.below F = v} := hfin_Hp.to_subtype
  let _ : Fintype {u : FinPlace H // u.below F = v} := Fintype.ofFinite _
  let _ : Fintype {u : FinPlace (maximalRealSubfield H) // u.below F = v} := Fintype.ofFinite _
  let f : {u : FinPlace H // u.below F = v} →
      {u : FinPlace (maximalRealSubfield H) // u.below F = v} :=
    fun u ↦ ⟨u.1.below (maximalRealSubfield H), (hbelow_trans u.1).trans u.2⟩
  have hf_surj : Function.Surjective f := fun ⟨u, hu⟩ ↦ by
    obtain ⟨w', hw'⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield H) H) u
    have hw'_bel : w'.below (maximalRealSubfield H) = u := hw'
    exact ⟨⟨w', (hbelow_trans w').symm.trans (hw'_bel.symm ▸ hu)⟩, Subtype.ext hw'_bel⟩
  have hf_card : Fintype.card {u : FinPlace H // u.below F = v} =
      Fintype.card {u : FinPlace (maximalRealSubfield H) // u.below F = v} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card ({u : FinPlace H | u.below F = v} : Set (FinPlace H)) =
      Nat.card ({u : FinPlace (maximalRealSubfield H) | u.below F = v} : Set _)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard_eq]
  have hf_inj : Function.Injective f := (Fintype.bijective_iff_surjective_and_card f).2 ⟨hf_surj, hf_card⟩ |>.1
  intro w hw
  have hstar_below : (star w).below (maximalRealSubfield H) = w.below (maximalRealSubfield H) :=
    IsDedekindDomain.HeightOneSpectrum.ext (by
      ext x
      change NumberField.RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H) x ∈ (star w).asIdeal ↔
        NumberField.RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H) x ∈ w.asIdeal
      rw [mem_star_place]
      have hst : star (NumberField.RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H) x) =
          NumberField.RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H) x := by
        apply Subtype.ext
        change star (algebraMap (maximalRealSubfield H) H x.1) = algebraMap (maximalRealSubfield H) H x.1
        exact mem_maximalRealSubfield_iff_star_eq.1 x.1.2
      rw [hst])
  have hstar_F : (star w).below F = v := (hbelow_trans (star w)).symm.trans (hstar_below.symm ▸ (hbelow_trans w).trans hw)
  exact congrArg Subtype.val (hf_inj (a₁ := ⟨star w, hstar_F⟩) (a₂ := ⟨w, hw⟩) (Subtype.ext hstar_below))

/-- **Cyclic `2`-power CM subfield `H_χ = abelianQuotSubfield U χ.ker`: `Σ(H_χ) = Σ_c(H_χ)`!**
Whenever `Gal(Ω/F) ⧸ U` is a finite `2`-group and `χ` is an odd character (`χ c ≠ 1`, `c * c = 1`),
for EVERY finite place `v` of `F` with `¬ decompGroup v ≤ ker (pullbackQZChar U χ)` (equivalently
`1 - artinHeckeChar (pullbackQZChar U χ) v.asIdeal ≠ 0`), EVERY place `w` of `H_χ` above `v` is fixed by
complex conjugation (`star w = w`)! Directly supplies `cmFixedPlaces F B = B` for `DyadicConeIndex` on `H_χ`. -/
theorem cmFixed_abelianQuotSubfield_ker_of_not_decomp_le_ker_of_isPGroup_two
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (h2 : IsPGroup 2 (Gal(Ω/F) ⧸ U.toSubgroup))
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hχc : χ c ≠ 1)
    {v : FinPlace F} (hv : ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U χ)) :
    let H_χ := abelianQuotSubfield U χ.ker
    letI : NumberField H_χ := numberField_abelianQuotSubfield (H := H) U χ.ker
    letI : IsCMField H_χ := isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus χ.ker hc1
      (by simpa [MonoidHom.mem_ker] using hχc)
    abelianSubgroupConj U c χ.ker ∈
        (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' (abelianSubgroup U χ.ker).toSubgroup) ∧
      ∀ w : FinPlace H_χ, w.below F = v → star w = w := by
  dsimp only
  let H_χ := abelianQuotSubfield U χ.ker
  let _ : NumberField H_χ := numberField_abelianQuotSubfield (H := H) U χ.ker
  let _ : EmbeddedNumberField H_χ := embeddedNumberField_abelianQuotSubfield (H := H) U χ.ker
  have hcK : c ∉ χ.ker := by simpa [MonoidHom.mem_ker] using hχc
  let _ : IsCMField H_χ := isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus χ.ker hc1 hcK
  let _ : Algebra F (maximalRealSubfield H_χ) := algebra_F_maxReal_abelianQuotSubfield (H := H) U χ.ker
  let _ : IsScalarTower F (maximalRealSubfield H_χ) H_χ :=
    isScalarTower_F_maxReal_abelianQuotSubfield (H := H) U χ.ker
  let _ : IsScalarTower F (maximalRealSubfield H_χ) Ω :=
    isScalarTower_F_maxReal_abelianQuotSubfield_Ω (H := H) U χ.ker
  let _ : IsProGalois (abelianSubgroupPlus U c χ.ker).toSubgroup (maximalRealSubfield H_χ) Ω :=
    isProGalois_abelianSubgroupPlus (H := H) U c U_plus hU_plus χ.ker hc2 hc1
  let _ : IsGalois F (maximalRealSubfield H_χ) :=
    isGalois_maxReal_abelianQuotSubfield (H := H) U c U_plus hU_plus χ.ker hc2 hc1
  let D_v := (decompGroup Gal(Ω/F) (placeOver v)).map (QuotientGroup.mk' (abelianSubgroup U χ.ker).toSubgroup)
  have hD_ne : D_v ≠ ⊥ := by
    intro hbot
    apply hv
    intro g hg
    have hmem : QuotientGroup.mk (s := (abelianSubgroup U χ.ker).toSubgroup) g ∈ D_v := ⟨g, hg, rfl⟩
    rw [hbot, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hmem
    exact hmem
  have hcD : abelianSubgroupConj U c χ.ker ∈ D_v :=
    abelianSubgroupConj_mem_of_ne_bot_of_isPGroup_two U h2 hc2 hχc hD_ne
  exact ⟨hcD, cmFixed_of_mem_decomp (H := H_χ) (abelianSubgroup U χ.ker) (abelianSubgroupPlus U c χ.ker) rfl hcD⟩

/-- Every odd character `ψK` of a cyclic `2`-group `Gal(Ω/F) ⧸ abelianSubgroup U χ.ker` is **faithful**
(`ψK.ker = ⊥`, i.e. injective)! -/
theorem ker_eq_bot_of_odd_cyclicTwo_char
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (h2 : IsPGroup 2 (Gal(Ω/F) ⧸ U.toSubgroup))
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1)
    {χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hχc : χ c ≠ 1)
    {ψK : (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) →* Multiplicative QZ}
    (hψK : ψK (abelianSubgroupConj U c χ.ker) ≠ 1) : ψK.ker = ⊥ := by
  by_contra hne
  exact hψK (abelianSubgroupConj_mem_of_ne_bot_of_isPGroup_two U h2 hc2 hχc hne)

/-- **Exact single-orbit identification for a cyclic `2`-power character `χ`:**
when `Gal(Ω/F) ⧸ U` is a finite `2`-group and `χ` is odd (`χ c ≠ 1`), a character `ψ` of `Gal(Ω/F) ⧸ U`
is an odd character factoring through `H_χ = abelianQuotSubfield U χ.ker` (`ψ c ≠ 1 ∧ χ.ker ≤ ψ.ker`)
**if and only if** `ψ.ker = χ.ker`! -/
theorem odd_ker_ge_iff_ker_eq_of_isPGroup_two
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (h2 : IsPGroup 2 (Gal(Ω/F) ⧸ U.toSubgroup))
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1)
    {χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hχc : χ c ≠ 1)
    (ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) :
    (ψ c ≠ 1 ∧ χ.ker ≤ ψ.ker) ↔ ψ.ker = χ.ker := by
  constructor
  · rintro ⟨hψc, hle⟩
    let qMap := abelianSubgroupQuotMap U χ.ker
    let e : ((Gal(Ω/F) ⧸ U.toSubgroup) ⧸ χ.ker) ≃* (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) :=
      (QuotientGroup.quotientMulEquivOfEq (abelianSubgroupQuotMap_ker U χ.ker).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective qMap (abelianSubgroupQuotMap_surjective U χ.ker))
    let ψK : (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) →* Multiplicative QZ :=
      (QuotientGroup.lift χ.ker ψ hle).comp e.symm.toMonoidHom
    have hcomp : ∀ x, ψK (qMap x) = ψ x := fun x ↦ by
      change QuotientGroup.lift χ.ker ψ hle (e.symm (qMap x)) = ψ x
      have he : e (QuotientGroup.mk x) = qMap x := rfl
      rw [← he, e.symm_apply_apply]; rfl
    have hψKc : ψK (abelianSubgroupConj U c χ.ker) ≠ 1 := by
      change ψK (qMap c) ≠ 1; rwa [hcomp]
    have hbot : ψK.ker = ⊥ := ker_eq_bot_of_odd_cyclicTwo_char U h2 hc2 hχc hψKc
    apply le_antisymm _ hle
    intro x hx
    have h1 : qMap x ∈ ψK.ker := by rw [MonoidHom.mem_ker, hcomp]; exact hx
    rw [hbot, Subgroup.mem_bot] at h1
    have h2' : x ∈ qMap.ker := h1
    rwa [abelianSubgroupQuotMap_ker] at h2'
  · intro heq
    refine ⟨?_, heq.ge⟩
    intro h1
    have hc_mem : c ∈ χ.ker := heq ▸ h1
    exact hχc hc_mem

/-- **Complete cyclic `2`-power subfield `H_χ` odd-character depletion & nonvanishing theorem (`L1-C`):**
for any finite abelian CM `2`-group extension `H / F` (`U, c, U_plus`), any odd character `χ` (`χ c ≠ 1`),
any finite `S` on which `χ` is nontrivial on every decomposition group `D_v`, and any `U`-unramified `T_F`:
1. The odd-character smoothed `S`-depleted `L`-product on `H_χ = abelianQuotSubfield U χ.ker` equals the
   product over the exact kernel-class `{ψ | ψ.ker = χ.ker}` on `H`, and is **NONZERO** (zero trivial zeros);
2. For each `v ∈ S` and any place `w` of `H_χ` above `v`, the `v`-depletion product over odd characters of
   `H_χ` equals `(w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H_χ)) : ℂ) ^ #{u : FinPlace H_χ | u.below F = v}`. -/
theorem prod_odd_cyclicTwo_smoothed_depleted_ne_zero_and_depletion
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (h2 : IsPGroup 2 (Gal(Ω/F) ⧸ U.toSubgroup))
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hχc : χ c ≠ 1)
    (S T_F : Finset (FinPlace F))
    (hS : ∀ v ∈ S, ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U χ)) :
    let U_χ := abelianSubgroup U χ.ker
    let c_χ := abelianSubgroupConj U c χ.ker
    let H_χ := abelianQuotSubfield U χ.ker
    letI : NumberField H_χ := numberField_abelianQuotSubfield (H := H) U χ.ker
    letI : IsCMField H_χ := isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus χ.ker hc1
      (by simpa [MonoidHom.mem_ker] using hχc)
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Finite (Gal(Ω/F) ⧸ U_χ.toSubgroup) := U_χ.toSubgroup.quotient_finite_of_isOpen U_χ.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    let _ : Fintype ((Gal(Ω/F) ⧸ U_χ.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ((∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ.ker = χ.ker),
        ((∏ v ∈ T_F, (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
          (∏ v ∈ S, (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) *
          QZChar.artinHeckeL (pullbackQZChar U ψ) 0)) =
      ∏ ψK ∈ Finset.univ.filter (fun ψK : (Gal(Ω/F) ⧸ U_χ.toSubgroup) →* Multiplicative QZ ↦ ψK c_χ ≠ 1),
        ((∏ v ∈ T_F, (1 - QZChar.artinHeckeChar (pullbackQZChar U_χ ψK) v.asIdeal * (v.q : ℂ))) *
          (∏ v ∈ S, (1 - QZChar.artinHeckeChar (pullbackQZChar U_χ ψK) v.asIdeal)) *
          QZChar.artinHeckeL (pullbackQZChar U_χ ψK) 0)) ∧
    ((∏ ψK ∈ Finset.univ.filter (fun ψK : (Gal(Ω/F) ⧸ U_χ.toSubgroup) →* Multiplicative QZ ↦ ψK c_χ ≠ 1),
        ((∏ v ∈ T_F, (1 - QZChar.artinHeckeChar (pullbackQZChar U_χ ψK) v.asIdeal * (v.q : ℂ))) *
          (∏ v ∈ S, (1 - QZChar.artinHeckeChar (pullbackQZChar U_χ ψK) v.asIdeal)) *
          QZChar.artinHeckeL (pullbackQZChar U_χ ψK) 0)) ≠ 0) ∧
    (∀ v ∈ S, ∀ w : FinPlace H_χ, w.below F = v →
      (∏ ψK ∈ Finset.univ.filter (fun ψK : (Gal(Ω/F) ⧸ U_χ.toSubgroup) →* Multiplicative QZ ↦ ψK c_χ ≠ 1),
          (1 - QZChar.artinHeckeChar (pullbackQZChar U_χ ψK) v.asIdeal)) =
        (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H_χ)) : ℂ) ^
          {u : FinPlace H_χ | u.below F = v}.ncard) := by
  let U_χ := abelianSubgroup U χ.ker
  let c_χ := abelianSubgroupConj U c χ.ker
  let H_χ := abelianQuotSubfield U χ.ker
  let _ : NumberField H_χ := numberField_abelianQuotSubfield (H := H) U χ.ker
  let _ : EmbeddedNumberField H_χ := embeddedNumberField_abelianQuotSubfield (H := H) U χ.ker
  have hcK : c ∉ χ.ker := by simpa [MonoidHom.mem_ker] using hχc
  let _ : IsCMField H_χ := isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus χ.ker hc1 hcK
  let _ : Algebra F (maximalRealSubfield H_χ) := algebra_F_maxReal_abelianQuotSubfield (H := H) U χ.ker
  let _ : IsScalarTower F (maximalRealSubfield H_χ) H_χ :=
    isScalarTower_F_maxReal_abelianQuotSubfield (H := H) U χ.ker
  let _ : IsScalarTower F (maximalRealSubfield H_χ) Ω :=
    isScalarTower_F_maxReal_abelianQuotSubfield_Ω (H := H) U χ.ker
  let _ : IsProGalois (abelianSubgroupPlus U c χ.ker).toSubgroup (maximalRealSubfield H_χ) Ω :=
    isProGalois_abelianSubgroupPlus (H := H) U c U_plus hU_plus χ.ker hc2 hc1
  let _ : IsGalois F (maximalRealSubfield H_χ) :=
    isGalois_maxReal_abelianQuotSubfield (H := H) U c U_plus hU_plus χ.ker hc2 hc1
  let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let _ : Finite (Gal(Ω/F) ⧸ U_χ.toSubgroup) := U_χ.toSubgroup.quotient_finite_of_isOpen U_χ.isOpen'
  let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
  let _ : Fintype ((Gal(Ω/F) ⧸ U_χ.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
  dsimp only
  have hprod_eq := prod_odd_ker_ge_eq_prod_odd_subfield U c χ.ker
    (fun η ↦ (∏ v ∈ T_F, (1 - QZChar.artinHeckeChar η v.asIdeal * (v.q : ℂ))) *
      (∏ v ∈ S, (1 - QZChar.artinHeckeChar η v.asIdeal)) * QZChar.artinHeckeL η 0)
  have hfilt : Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ.ker = χ.ker) =
      Finset.univ.filter (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ c ≠ 1 ∧ χ.ker ≤ ψ.ker) := by
    ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (odd_ker_ge_iff_ker_eq_of_isPGroup_two U h2 hc2 hχc ψ).symm
  refine ⟨by rw [hfilt]; exact hprod_eq, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun ψK hψK ↦ ?_
    have hψKc : ψK c_χ ≠ 1 := (Finset.mem_filter.1 hψK).2
    have hbot : ψK.ker = ⊥ := ker_eq_bot_of_odd_cyclicTwo_char U h2 hc2 hχc hψKc
    have hSψK : ∀ v ∈ S, ¬ decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U_χ ψK) := by
      intro v hv hle
      apply hS v hv
      intro g hg
      have hmem : QuotientGroup.mk (s := U_χ.toSubgroup) g ∈ ψK.ker := hle hg
      rw [hbot, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hmem
      exact hmem
    exact (smoothed_depleted_artinHeckeL_zero_ne_zero_iff (H := H_χ) U_χ c_χ
      (abelianSubgroupPlus U c χ.ker) rfl S T_F hψKc).2 hSψK
  · intro v hv w hw
    have hfix : ∀ u : FinPlace H_χ, u.below F = v → star u = u :=
      (cmFixed_abelianQuotSubfield_ker_of_not_decomp_le_ker_of_isPGroup_two (H := H) U h2 hc2 hc1 U_plus hU_plus
        hχc (hS v hv)).2
    exact prod_odd_depletion_eq_inertiaDeg_pow_of_cmFixed (H := H_χ) U_χ c_χ
      (abelianSubgroupConj_mul_self U hc2 χ.ker)
      (abelianSubgroupConj_ne_one U hcK)
      (abelianSubgroupPlus U c χ.ker) rfl hfix w hw

/-- Canonical Galois isomorphism `(Gal(Ω/F) ⧸ U.toSubgroup) ≃* (H ≃ₐ[F] H)` for any pro-Galois
subextension `H` fixed by a normal open subgroup `U ≤ Gal(Ω/F)`. -/
def proGaloisGalEquiv
    {H : Type} [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω] :
    (Gal(Ω/F) ⧸ U.toSubgroup) ≃* (H ≃ₐ[F] H) := by
  let res : Gal(Ω/F) →* (H ≃ₐ[F] H) := AlgEquiv.restrictNormalHom H
  have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective Ω
  have hker : res.ker = U.toSubgroup := by
    have hfix := (eq_fixingSubgroup_of_isProGalois (Γ := Gal(Ω/F)) (K := F) (L := H)
      (V := U.toSubgroup)).1
    rw [hfix]
    ext σ
    rw [MonoidHom.mem_ker]
    constructor
    · intro h1
      rintro ⟨_, x, rfl⟩
      have hx := congrArg (fun f : H ≃ₐ[F] H ↦ algebraMap H Ω (f x)) h1
      exact (σ.restrictNormal_commutes H x).symm.trans hx
    · intro hσ
      apply AlgEquiv.ext
      intro x
      apply (algebraMap H Ω).injective
      exact (σ.restrictNormal_commutes H x).trans (hσ ⟨algebraMap H Ω x, x, rfl⟩)
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective res hsurj)

lemma proGaloisGalEquiv_mk
    {H : Type} [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    (σ : Gal(Ω/F)) :
    proGaloisGalEquiv (H := H) U (QuotientGroup.mk σ) = AlgEquiv.restrictNormalHom H σ := rfl

/-- Canonical Galois isomorphism
`(Gal(Ω/F) ⧸ (abelianSubgroup U K).toSubgroup) ≃* (abelianQuotSubfield U K ≃ₐ[F] abelianQuotSubfield U K)`
induced by restriction from `Gal(Ω/F)` to `abelianQuotSubfield U K`. -/
def abelianQuotSubfieldGalEquiv
    {H : Type} [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    (Gal(Ω/F) ⧸ (abelianSubgroup U K).toSubgroup) ≃*
      (abelianQuotSubfield U K ≃ₐ[F] abelianQuotSubfield U K) :=
  let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
  let _ : EmbeddedNumberField (abelianQuotSubfield U K) :=
    embeddedNumberField_abelianQuotSubfield (H := H) U K
  proGaloisGalEquiv (H := abelianQuotSubfield U K) (abelianSubgroup U K)

lemma abelianQuotSubfieldGalEquiv_mk
    {H : Type} [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup))
    (σ : Gal(Ω/F)) (x : abelianQuotSubfield U K) :
    ((abelianQuotSubfieldGalEquiv (H := H) U K (QuotientGroup.mk σ) x : abelianQuotSubfield U K) : Ω) =
      σ • x.1 :=
  σ.restrictNormal_commutes (abelianQuotSubfield U K) x

/-- Under `abelianQuotSubfieldGalEquiv`, `abelianSubgroupConj U c K` acts on
`abelianQuotSubfield U K` as CM complex conjugation `star`. -/
theorem abelianQuotSubfieldGalEquiv_conj
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) (hcK : c ∉ K) :
    let _ : NumberField (abelianQuotSubfield U K) := numberField_abelianQuotSubfield (H := H) U K
    let _ : IsCMField (abelianQuotSubfield U K) :=
      isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc1 hcK
    ∀ x : abelianQuotSubfield U K,
      abelianQuotSubfieldGalEquiv (H := H) U K (abelianSubgroupConj U c K) x = star x := by
  intro _ _ x
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (s := U.toSubgroup) c
  have hγK : QuotientGroup.mk (s := (abelianSubgroup U K).toSubgroup) γ =
      abelianSubgroupConj U c K := by
    change abelianSubgroupQuotMap U K (QuotientGroup.mk γ) = abelianSubgroupQuotMap U K c
    rw [hγ]
  apply Subtype.ext
  rw [← hγK, abelianQuotSubfieldGalEquiv_mk]
  rw [← algebraMap_abelianQuotSubfieldToH (H := H) U K x,
    lift_conj_smul_algebraMap (H := H) U c U_plus hU_plus (hc1 := hc1) hγ,
    ← abelianQuotSubfieldToH_star (H := H) U K x,
    algebraMap_abelianQuotSubfieldToH (H := H) U K (star x)]

/-- Canonical surjective Galois restriction `(H ≃ₐ[F] H) →* (abelianQuotSubfield U K ≃ₐ[F] abelianQuotSubfield U K)`
commuting with `abelianQuotSubfieldToH`. -/
def abelianQuotSubfieldGalRes
    {H : Type} [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    (H ≃ₐ[F] H) →* (abelianQuotSubfield U K ≃ₐ[F] abelianQuotSubfield U K) :=
  (abelianQuotSubfieldGalEquiv (H := H) U K).toMonoidHom.comp
    ((abelianSubgroupQuotMap U K).comp (proGaloisGalEquiv (H := H) U).symm.toMonoidHom)

theorem abelianQuotSubfieldGalRes_surjective
    {H : Type} [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup)) :
    Function.Surjective (abelianQuotSubfieldGalRes (H := H) U K) :=
  (abelianQuotSubfieldGalEquiv (H := H) U K).surjective.comp
    ((abelianSubgroupQuotMap_surjective U K).comp (proGaloisGalEquiv (H := H) U).symm.surjective)

theorem abelianQuotSubfieldGalRes_commutes
    {H : Type} [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (K : Subgroup (Gal(Ω/F) ⧸ U.toSubgroup))
    (g : H ≃ₐ[F] H) (x : abelianQuotSubfield U K) :
    abelianQuotSubfieldToH (H := H) U K (abelianQuotSubfieldGalRes (H := H) U K g x) =
      g (abelianQuotSubfieldToH (H := H) U K x) := by
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := H) Ω g
  apply (algebraMap H Ω).injective
  rw [algebraMap_abelianQuotSubfieldToH]
  have hres : abelianQuotSubfieldGalRes (H := H) U K (AlgEquiv.restrictNormalHom H σ) =
      abelianQuotSubfieldGalEquiv (H := H) U K (QuotientGroup.mk σ) := by
    unfold abelianQuotSubfieldGalRes
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← proGaloisGalEquiv_mk (H := H) U σ, MulEquiv.symm_apply_apply]
    rfl
  rw [hres, abelianQuotSubfieldGalEquiv_mk]
  change σ • x.1 = algebraMap H Ω (AlgEquiv.restrictNormalHom H σ (abelianQuotSubfieldToH (H := H) U K x))
  rw [← algebraMap_abelianQuotSubfieldToH (H := H) U K x]
  exact (σ.restrictNormal_commutes H (abelianQuotSubfieldToH (H := H) U K x)).symm

/-- **Cyclic `2`-power generator & unique involution for `Gal(H_χ / F)` (`L1-C` / `CyclicComponent`):**
for any finite abelian CM `2`-group extension `H / F` and any odd character `χ`, there exist
`g : H_χ ≃ₐ[F] H_χ` and `k : ℕ` such that:
1. `∀ x : H_χ ≃ₐ[F] H_χ, x ∈ Subgroup.zpowers g`;
2. `orderOf g = 2 * 2 ^ k`;
3. `∀ y : H_χ, (g ^ (2 ^ k)) y = star y` (so `g ^ (2 ^ k)` is literally `cmConjugation F H_χ`).
Matches `erh-27`'s `CyclicComponent.mem_fitt_minusGroupRing_cyclic_of_card_le` and `erh-28`'s
`PadicInt.isDiscreteValuationRing_adjoinRoot_X_pow_add_one k` binder for binder! -/
theorem exists_generator_cyclicTwoPower_abelianQuotSubfield
    {H : Type} [Field H] [EmbeddedNumberField H] [IsCMField H] [Algebra F H]
    [IsScalarTower F H Ω] [Algebra F (maximalRealSubfield H)]
    [IsScalarTower F (maximalRealSubfield H) H] [IsScalarTower F (maximalRealSubfield H) Ω]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (h2 : IsPGroup 2 (Gal(Ω/F) ⧸ U.toSubgroup))
    {c : Gal(Ω/F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(Ω/F))
    [IsProGalois U_plus.toSubgroup (maximalRealSubfield H) Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {χ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hχc : χ c ≠ 1) :
    let H_χ := abelianQuotSubfield U χ.ker
    letI : NumberField H_χ := numberField_abelianQuotSubfield (H := H) U χ.ker
    letI : IsCMField H_χ := isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus χ.ker hc1
      (by simpa [MonoidHom.mem_ker] using hχc)
    ∃ (g : H_χ ≃ₐ[F] H_χ) (k : ℕ),
      (∀ x : H_χ ≃ₐ[F] H_χ, x ∈ Subgroup.zpowers g) ∧
      orderOf g = 2 * 2 ^ k ∧
      (∀ y : H_χ, (g ^ (2 ^ k)) y = star y) := by
  let H_χ := abelianQuotSubfield U χ.ker
  let _ : NumberField H_χ := numberField_abelianQuotSubfield (H := H) U χ.ker
  have hcK : c ∉ χ.ker := by simpa [MonoidHom.mem_ker] using hχc
  let _ : IsCMField H_χ := isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus χ.ker hc1 hcK
  let e : (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) ≃* (H_χ ≃ₐ[F] H_χ) :=
    abelianQuotSubfieldGalEquiv (H := H) U χ.ker
  let _ : Finite (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) :=
    (abelianSubgroup U χ.ker).toSubgroup.quotient_finite_of_isOpen (abelianSubgroup U χ.ker).isOpen'
  let _ : Finite (H_χ ≃ₐ[F] H_χ) := Finite.of_equiv _ e.toEquiv
  let _ : IsCyclic (Gal(Ω/F) ⧸ (abelianSubgroup U χ.ker).toSubgroup) :=
    isCyclic_abelianSubgroup_quotient_ker U χ
  let _ : IsCyclic (H_χ ≃ₐ[F] H_χ) := isCyclic_of_surjective e.toMonoidHom e.surjective
  have h2_G : IsPGroup 2 (H_χ ≃ₐ[F] H_χ) :=
    (isPGroup_abelianSubgroup_quotient U h2 χ.ker).of_surjective e.toMonoidHom e.surjective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H_χ ≃ₐ[F] H_χ)
  have hord_g : orderOf g = Nat.card (H_χ ≃ₐ[F] H_χ) := by
    rw [← Nat.card_zpowers]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv hg)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 h2_G
  let cG : H_χ ≃ₐ[F] H_χ := e (abelianSubgroupConj U c χ.ker)
  have hcG2 : cG * cG = 1 := by
    rw [← map_mul, abelianSubgroupConj_mul_self U hc2 χ.ker, map_one]
  have hcG1 : cG ≠ 1 := fun h1 ↦
    abelianSubgroupConj_ne_one U hcK (e.injective (h1.trans (map_one e).symm))
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [pow_zero] at hm
      have : Subsingleton (H_χ ≃ₐ[F] H_χ) :=
        Finite.card_le_one_iff_subsingleton.1 (hm ▸ le_rfl)
      exact absurd (Subsingleton.elim cG 1) hcG1
    · exact hpos
  let k : ℕ := m - 1
  have h2k : 2 * 2 ^ k = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  have hord : orderOf g = 2 * 2 ^ k := by rw [hord_g, hm, h2k]
  have hgk2 : g ^ (2 ^ k) * g ^ (2 ^ k) = 1 := by
    rw [← pow_add, ← two_mul, ← hord, pow_orderOf_eq_one]
  have hgk1 : g ^ (2 ^ k) ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hle : 2 * 2 ^ k ≤ 2 ^ k := Nat.le_of_dvd (by positivity) hdvd
    have hpos : 0 < 2 ^ k := by positivity
    omega
  have hgk_eq : g ^ (2 ^ k) = cG := eq_of_sq_eq_one_of_isCyclic hcG2 hcG1 hgk2 hgk1
  refine ⟨g, k, hg, hord, fun y ↦ ?_⟩
  rw [hgk_eq]
  exact abelianQuotSubfieldGalEquiv_conj (H := H) U hc1 U_plus hU_plus χ.ker hcK y

end CyclicTwoPowerSubfield

end New
