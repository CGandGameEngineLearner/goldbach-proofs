import New.Derivatives.Divisibility.AuxPrimeDieudonne
import New.Derivatives.Divisibility.CMCartierFormalGroup
import New.Derivatives.Divisibility.CMCartierMarkedStage

/-!
# General-`k` Auxiliary-Prime Cartier Charts and Block Discharges at `p = P.d` (`C-DIV-AUX` / `D3`)

Starting from the place-decomposed `auxFullTorus`-equivariant formal group `(T_dec, Z_dec, Mp, M_π)`
and unit Frobenius predecessor coefficients proved in `AuxPrimeDieudonne.lean`:

1. **§1 (`exists_aux_cartier_charts_of_unit_predCoeff`):** solves the cyclic scaling systems on
   BOTH `RamRow P s` (`e_w = 2`) and `UnramRow P s` (`e_w = 1`) via `CMDieudonne.exists_cyclic_scaleUnits`,
   producing the unified `p`-adic radius vector `t : P.Φ s → ℂ_[P.d]` (`‖t τ‖ = P.d^(-numer/denom)`),
   the integral `auxFullTorus`-equivariant ramified chart `Y_ram` (`C π_ram ∣ Y_ram r - (X r + Y_ram (g⁻¹ r)^P.d)`),
   and the integral `auxFullTorus`-equivariant unramified chart `Y_unram` (`C P.d ∣ Y_unram - (X + Y_prev^{P.d^predExp})`),
   with exact scaling `(T_dec τ).rescale t = t τ • Y_τ`.
2. **§2 (`auxSimilitudeTorus` + Unramified Block Discharge):** proves unified `p`-adic CM similitude
   approximation (`exists_auxSimilitude_approx`) and `p`-adic Néron–Severi comparison
   (`auxSimilitude_quotient_subst_mem`) on `Z_dec`, and discharges the entire unramified block
   (`IsEmpty` or `NativeChartInputs` on `unramWord P s`) via `TorusCMWord PEmpty _` +
   `NativeTorusFormalParamInputs.toFormalParamInputs`.
3. **§3 (Ramified Block Discharge):** constructs `U_π` from `hcube` + `hsym` + `hros (rEInt P s)` +
   `ramQ_mem_closure_nat`, proves `auxSimilitudeTorus` off-character integrality, low-degree bound
   `1 ≤ d.degree < P.d`, and cubical additivity at degree `P.d + 1`, discharging `(W_ram, Ξ_ram, c_ram, d_ram)`
   directly via `AuxPrimeRamified.exists_ramified_block_of_similitude_and_cubical`.
-/

noncomputable section

open New New.Raynaud NumberField MvPowerSeries Filter Topology Finset IsDedekindDomain
  ERH.CMDieudonne ERH.CMCartierParameters ERH.AuxPrimeMarked ERH.AuxPrimeRamified ERH.AuxPrimeDieudonne
open scoped Classical MvPowerSeries.WithPiTopology

namespace ERH.AuxPrimeCartierBlocks

/-! ## §1. Equivariant Cartier Charts `(t, Y_ram, Y_unram)` on Both Blocks -/

section CartierCharts

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- Restrict a place-decomposed series vector `F : P.Φ s → MvPowerSeries (P.Φ s) R` to a block
`b : Bool` via `killCompl (ramBlockEmb P s b)`. -/
def restrictBlock {R : Type*} [CommRing R] (b : Bool)
    (F : P.Φ s → MvPowerSeries (P.Φ s) R) (r : Row (ramBlock P s) b) :
    MvPowerSeries (Row (ramBlock P s) b) R :=
  MvPowerSeries.killCompl (ramBlockEmb P s b) (F r.val)

lemma coeff_restrictBlock {R : Type*} [CommRing R] (b : Bool)
    (F : P.Φ s → MvPowerSeries (P.Φ s) R) (r : Row (ramBlock P s) b)
    (d : Row (ramBlock P s) b →₀ ℕ) :
    coeff d (restrictBlock P s b F r) = coeff (d.embDomain (ramBlockEmb P s b)) (F r.val) :=
  MvPowerSeries.coeff_killCompl (F r.val) d

lemma constantCoeff_restrictBlock {R : Type*} [CommRing R] (b : Bool)
    (F : P.Φ s → MvPowerSeries (P.Φ s) R) (r : Row (ramBlock P s) b) :
    constantCoeff (restrictBlock P s b F r) = constantCoeff (F r.val) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_restrictBlock, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

lemma ramBlock_eq_of_placeOfEmb_eq {τ₁ τ₂ : P.Φ s}
    (hpl : placeOfEmb (ιₚ.comp (Φ τ₁)) = placeOfEmb (ιₚ.comp (Φ τ₂))) :
    ramBlock P s τ₁ = ramBlock P s τ₂ := by
  have hiff : ‖ιₚ (Φ τ₁ (P.rE s))‖ < 1 ↔ ‖ιₚ (Φ τ₂ (P.rE s))‖ < 1 := by
    rw [← rEInt_mem_placeOfEmb_iff, ← rEInt_mem_placeOfEmb_iff, hpl]
  simp [ramBlock, hiff]

/-- If `F` and `G` are supported on `ramBlock = b` (e.g., place-decomposed), `restrictBlock`
commutes with substitution. -/
lemma restrictBlock_subst {R : Type*} [CommRing R] (b : Bool)
    (F : MvPowerSeries (P.Φ s) R) (G : P.Φ s → MvPowerSeries (P.Φ s) R)
    (hG₀ : ∀ τ, constantCoeff (G τ) = 0)
    (hF_supp : ∀ d : P.Φ s →₀ ℕ, coeff d F ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b)
    (hG_supp : ∀ (r : Row (ramBlock P s) b) (d : P.Φ s →₀ ℕ),
      coeff d (G r.val) ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b) :
    MvPowerSeries.killCompl (ramBlockEmb P s b) (F.subst G) =
      (MvPowerSeries.killCompl (ramBlockEmb P s b) F).subst (restrictBlock P s b G) := by
  have hGs : HasSubst G := hasSubst_of_constantCoeff_zero hG₀
  have hGrs : HasSubst (restrictBlock P s b G) :=
    hasSubst_of_constantCoeff_zero fun r ↦ by rw [constantCoeff_restrictBlock, hG₀ r.val]
  -- Helper: `killCompl` of a product of `b`-supported series equals the product of their `killCompl`s!
  have hkc_mul (A B : MvPowerSeries (P.Φ s) R)
      (hA : ∀ d, coeff d A ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b)
      (hB : ∀ d, coeff d B ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b) :
      MvPowerSeries.killCompl (ramBlockEmb P s b) (A * B) =
        MvPowerSeries.killCompl (ramBlockEmb P s b) A * MvPowerSeries.killCompl (ramBlockEmb P s b) B := by
    ext d
    rw [MvPowerSeries.coeff_killCompl, coeff_mul, coeff_mul]
    have hbij :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (d.embDomain (ramBlockEmb P s b)),
          coeff x.1 A * coeff x.2 B =
        ∑ y ∈ Finset.HasAntidiagonal.antidiagonal d,
          coeff (y.1.embDomain (ramBlockEmb P s b)) A * coeff (y.2.embDomain (ramBlockEmb P s b)) B := by
      refine (Finset.sum_bij_ne_zero
        (fun y _ _ ↦ (y.1.embDomain (ramBlockEmb P s b), y.2.embDomain (ramBlockEmb P s b)))
        (fun y hy _ ↦ by
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
          rw [← Finsupp.embDomain_add, hy])
        (fun y₁ _ _ y₂ _ _ heq ↦ Prod.ext
          (Finsupp.embDomain_injective _ (congrArg Prod.fst heq))
          (Finsupp.embDomain_injective _ (congrArg Prod.snd heq)))
        (fun x hx hne ↦ by
          have hx_add : x.1 + x.2 = d.embDomain (ramBlockEmb P s b) :=
            Finset.HasAntidiagonal.mem_antidiagonal.1 hx
          have h1 : coeff x.1 A ≠ 0 := left_ne_zero_of_mul hne
          have h2 : coeff x.2 B ≠ 0 := right_ne_zero_of_mul hne
          let y1 : Row (ramBlock P s) b →₀ ℕ :=
            Finsupp.onFinset Finset.univ (fun r ↦ x.1 r.val) (fun _ _ ↦ Finset.mem_univ _)
          let y2 : Row (ramBlock P s) b →₀ ℕ :=
            Finsupp.onFinset Finset.univ (fun r ↦ x.2 r.val) (fun _ _ ↦ Finset.mem_univ _)
          have hy1 : y1.embDomain (ramBlockEmb P s b) = x.1 := by
            ext τ; by_cases hτ : τ ∈ Set.range (ramBlockEmb P s b)
            · obtain ⟨r, rfl⟩ := hτ; rw [Finsupp.embDomain_apply_self]; simp [y1, ramBlockEmb]
            · rw [Finsupp.embDomain_of_notMem_range _ _ _ hτ]
              by_contra hne0; exact hτ ⟨⟨τ, hA x.1 h1 τ (Finsupp.mem_support_iff.2 (Ne.symm hne0))⟩, rfl⟩
          have hy2 : y2.embDomain (ramBlockEmb P s b) = x.2 := by
            ext τ; by_cases hτ : τ ∈ Set.range (ramBlockEmb P s b)
            · obtain ⟨r, rfl⟩ := hτ; rw [Finsupp.embDomain_apply_self]; simp [y2, ramBlockEmb]
            · rw [Finsupp.embDomain_of_notMem_range _ _ _ hτ]
              by_contra hne0; exact hτ ⟨⟨τ, hB x.2 h2 τ (Finsupp.mem_support_iff.2 (Ne.symm hne0))⟩, rfl⟩
          refine ⟨(y1, y2), ?_, by rw [hy1, hy2]; exact hne, Prod.ext hy1 hy2⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          exact Finsupp.embDomain_injective (ramBlockEmb P s b) (by rw [Finsupp.embDomain_add, hy1, hy2, hx_add]))
        (fun _ _ _ ↦ rfl)).symm
    rw [hbij]
    refine Finset.sum_congr rfl fun y _ ↦ by rw [MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_killCompl]
  have hmul_supp (A B : MvPowerSeries (P.Φ s) R)
      (hA : ∀ d, coeff d A ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b)
      (hB : ∀ d, coeff d B ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b) :
      ∀ d, coeff d (A * B) ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b := by
    intro d hd σ hσ
    rw [coeff_mul] at hd
    obtain ⟨xy, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hxy
    have hσ' : xy.1 σ ≠ 0 ∨ xy.2 σ ≠ 0 := by
      have h1 : xy.1 σ + xy.2 σ = d σ := by simpa using DFunLike.congr_fun hadd σ
      have h2 := Finsupp.mem_support_iff.1 hσ
      omega
    rcases hσ' with h1 | h2
    · exact hA xy.1 (left_ne_zero_of_mul hne) σ (Finsupp.mem_support_iff.2 h1)
    · exact hB xy.2 (right_ne_zero_of_mul hne) σ (Finsupp.mem_support_iff.2 h2)
  have hpow_kc (r : Row (ramBlock P s) b) (n : ℕ) :
      (∀ d, coeff d (G r.val ^ n) ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b) ∧
      MvPowerSeries.killCompl (ramBlockEmb P s b) (G r.val ^ n) = (restrictBlock P s b G r) ^ n := by
    induction n with
    | zero =>
      refine ⟨fun d hd σ hσ ↦ ?_, by ext d; rw [pow_zero, pow_zero, MvPowerSeries.coeff_killCompl, coeff_one, coeff_one]; by_cases hd0 : d = 0 <;> simp [hd0, Finsupp.embDomain_eq_zero]⟩
      rw [pow_zero, coeff_one] at hd
      have hd0 : d = 0 := by by_contra hne; exact hd (ite_eq_right hne)
      subst hd0; simp at hσ
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact hmul_supp _ _ ih.1 (hG_supp r), ?_⟩
      rw [pow_succ, pow_succ, hkc_mul _ _ ih.1 (hG_supp r), ih.2]; rfl
  have hprod_kc (e : Row (ramBlock P s) b →₀ ℕ) :
      (∀ d, coeff d ((e.embDomain (ramBlockEmb P s b)).prod fun σ n ↦ G σ ^ n) ≠ 0 →
        ∀ σ ∈ d.support, ramBlock P s σ = b) ∧
      MvPowerSeries.killCompl (ramBlockEmb P s b) ((e.embDomain (ramBlockEmb P s b)).prod fun σ n ↦ G σ ^ n) =
        e.prod fun r n ↦ (restrictBlock P s b G r) ^ n := by
    induction e using Finsupp.induction with
    | zero =>
      refine ⟨fun d hd σ hσ ↦ ?_, by ext d; simp [coeff_one]⟩
      rw [Finsupp.embDomain_zero, Finsupp.prod_zero_index, coeff_one] at hd
      have hd0 : d = 0 := by by_contra hne; exact hd (ite_eq_right hne)
      subst hd0; simp at hσ
    | single_add r n e' hr hn ih =>
      rw [Finsupp.embDomain_add, Finsupp.embDomain_single,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun σ m ↦ G σ ^ m) (pow_zero _),
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun q m ↦ restrictBlock P s b G q ^ m) (pow_zero _)]
      rw [show G (ramBlockEmb P s b r) = G r.val from rfl]
      refine ⟨hmul_supp _ _ (hpow_kc r n).1 ih.1, ?_⟩
      rw [hkc_mul _ _ (hpow_kc r n).1 ih.1, (hpow_kc r n).2, ih.2]
  ext d
  rw [MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_subst hGs, MvPowerSeries.coeff_subst hGrs]
  have hsupp_emb : ∀ e : P.Φ s →₀ ℕ,
      coeff e F • coeff (d.embDomain (ramBlockEmb P s b)) (e.prod fun σ n ↦ G σ ^ n) ≠ 0 →
      ∃ e' : Row (ramBlock P s) b →₀ ℕ, e'.embDomain (ramBlockEmb P s b) = e := by
    intro e he
    have hF0 : coeff e F ≠ 0 := fun h0 ↦ he (by rw [h0, zero_smul])
    let e' : Row (ramBlock P s) b →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun r ↦ e r.val) (fun _ _ ↦ Finset.mem_univ _)
    refine ⟨e', ?_⟩
    ext τ; by_cases hτ : τ ∈ Set.range (ramBlockEmb P s b)
    · obtain ⟨r, rfl⟩ := hτ; rw [Finsupp.embDomain_apply_self]; simp [e', ramBlockEmb]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hτ]
      by_contra hne0; exact hτ ⟨⟨τ, hF_supp e hF0 τ (Finsupp.mem_support_iff.2 (Ne.symm hne0))⟩, rfl⟩
  let g_term (e : P.Φ s →₀ ℕ) : R :=
    coeff e F • coeff (d.embDomain (ramBlockEmb P s b)) (e.prod fun σ n ↦ G σ ^ n)
  let f_emb : (Row (ramBlock P s) b →₀ ℕ) → (P.Φ s →₀ ℕ) :=
    Finsupp.embDomain (ramBlockEmb P s b)
  have hf_inj : Function.Injective f_emb := Finsupp.embDomain_injective _
  have hfinsum_eq : (∑ᶠ e : P.Φ s →₀ ℕ, g_term e) = ∑ᶠ e' : Row (ramBlock P s) b →₀ ℕ, g_term (f_emb e') := by
    by_cases hfin : (Function.support g_term).Finite
    · have hfin' : (Function.support (g_term ∘ f_emb)).Finite := hfin.preimage hf_inj.injOn
      rw [finsum_eq_sum g_term hfin]
      change ∑ y ∈ hfin.toFinset, g_term y = ∑ᶠ x, (g_term ∘ f_emb) x
      rw [finsum_eq_sum (g_term ∘ f_emb) hfin']
      refine (Finset.sum_bij (fun x _ ↦ f_emb x)
        (fun x hx ↦ hfin.mem_toFinset.2 (hfin'.mem_toFinset.1 hx))
        (fun x₁ _ x₂ _ h ↦ hf_inj h)
        (fun y hy ↦ by
          obtain ⟨x, rfl⟩ := hsupp_emb y (hfin.mem_toFinset.1 hy)
          exact ⟨x, hfin'.mem_toFinset.2 (hfin.mem_toFinset.1 hy), rfl⟩)
        (fun _ _ ↦ rfl)).symm
    · have hfin' : ¬(Function.support (g_term ∘ f_emb)).Finite := by
        intro h
        apply hfin
        refine (h.image f_emb).subset fun y hy ↦ ?_
        obtain ⟨x, rfl⟩ := hsupp_emb y hy
        exact ⟨x, hy, rfl⟩
      rw [finsum_of_infinite_support hfin]
      change 0 = ∑ᶠ x, (g_term ∘ f_emb) x
      rw [finsum_of_infinite_support hfin']
  change (∑ᶠ e : P.Φ s →₀ ℕ, g_term e) = _
  rw [hfinsum_eq]
  refine finsum_congr fun e' ↦ ?_
  dsimp only [g_term, f_emb]
  rw [MvPowerSeries.coeff_killCompl]
  congr 1
  have h1 := congrArg (coeff d) (hprod_kc e').2
  rwa [MvPowerSeries.coeff_killCompl] at h1

/-- If `F` is supported on `ramBlock = b`, then `rename (ramBlockEmb P s b) (killCompl (ramBlockEmb P s b) F) = F`. -/
lemma rename_killCompl_of_supp {R : Type*} [CommRing R] (b : Bool)
    (F : MvPowerSeries (P.Φ s) R)
    (hF_supp : ∀ d : P.Φ s →₀ ℕ, coeff d F ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b) :
    MvPowerSeries.rename (ramBlockEmb P s b) (MvPowerSeries.killCompl (ramBlockEmb P s b) F) = F := by
  ext d
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.coeff_subst (.X_comp _)]
  have hXprod (c : Row (ramBlock P s) b →₀ ℕ) :
      c.prod (fun x n ↦ ((MvPowerSeries.X ∘ (ramBlockEmb P s b : _ → P.Φ s)) x : MvPowerSeries (P.Φ s) R) ^ n) =
        MvPowerSeries.monomial (c.embDomain (ramBlockEmb P s b)) 1 := by
    induction c using Finsupp.induction with
    | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
    | single_add a m c ha hm ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x n ↦
          ((MvPowerSeries.X ∘ (ramBlockEmb P s b : _ → P.Φ s)) x : MvPowerSeries (P.Φ s) R) ^ n) (pow_zero _),
        ih, Finsupp.embDomain_add, Finsupp.embDomain_single]
      change (monomial (Finsupp.single (ramBlockEmb P s b a) 1) (1 : R)) ^ m *
        monomial (c.embDomain (ramBlockEmb P s b)) 1 = _
      rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
        show m • Finsupp.single (ramBlockEmb P s b a) 1 = Finsupp.single (ramBlockEmb P s b a) m by
          ext τ; simp [Finsupp.single_apply]]
  by_cases hsupp : ∀ σ ∈ d.support, ramBlock P s σ = b
  · let d₀ : Row (ramBlock P s) b →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun r ↦ d r.val) (fun _ _ ↦ Finset.mem_univ _)
    have hd₀ : d₀.embDomain (ramBlockEmb P s b) = d := by
      ext τ; by_cases hτ : τ ∈ Set.range (ramBlockEmb P s b)
      · obtain ⟨r, rfl⟩ := hτ; rw [Finsupp.embDomain_apply_self]; simp [d₀, ramBlockEmb]
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hτ]
        by_contra hne; exact hτ ⟨⟨τ, hsupp τ (Finsupp.mem_support_iff.2 (Ne.symm hne))⟩, rfl⟩
    rw [finsum_eq_single _ d₀]
    · rw [hXprod d₀, hd₀, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one,
        MvPowerSeries.coeff_killCompl, hd₀]
    · intro c hc
      have hne : d ≠ c.embDomain (ramBlockEmb P s b) := fun h ↦ hc (Finsupp.embDomain_injective _ (hd₀.trans h)).symm
      rw [hXprod c, coeff_monomial, ite_eq_right hne, smul_zero]
  · have hFd0 : coeff d F = 0 := by
      by_contra hne; exact hsupp (hF_supp d hne)
    rw [hFd0]
    refine finsum_eq_zero_of_forall_eq_zero fun c ↦ ?_
    rw [hXprod c, coeff_monomial, ite_eq_right, smul_zero]
    intro h; apply hsupp; intro σ hσ; rw [h] at hσ
    have hmem := Finsupp.mem_support_iff.1 hσ
    by_contra hne
    have hnot : σ ∉ Set.range (ramBlockEmb P s b) := by rintro ⟨r, rfl⟩; exact hne r.property
    exact hmem (Finsupp.embDomain_of_notMem_range _ _ _ hnot)

/-- **Master Equivariant Cartier Charts on Both Blocks at `p = P.d`:**
given `(T_dec, Z_dec, Mp, M_π)` and the unit Frobenius predecessor coefficients on both `RamRow`
and `UnramRow` (proved by `exists_aux_unit_predCoeff_of_formalGroup_finrank`), solves both cyclic
scaling systems via `exists_cyclic_scaleUnits` and constructs:
1. Unified `p`-adic radius vector `t : P.Φ s → ℂ_[P.d]` with `‖t τ‖ = P.d ^ (-numer / denom)`,
2. Integral `auxFullTorus`-equivariant ramified chart `Y_ram` (`C π_ram ∣ Y_ram r - (X r + Y_ram (g⁻¹ r)^P.d)`)
   with `(T_ram r).rescale t_ram = t_ram r • Y_ram r`, plus exact low-degree vanishing and degree-`P.d` formula for `T_ram`,
3. Integral `auxFullTorus`-equivariant unramified chart `Y_unram` + `[P.d]`-nonlinear part `(Nl_unram, N'_unram)`
   (`s_unram, ϖ_u`) with `(T_unram y).rescale t_unram = t_unram y • Y_unram y`,
4. Integral rescaling `(T_dec τ).rescale t ∈ seriesToCp.range` for EVERY `τ : P.Φ s`! -/
theorem exists_aux_cartier_charts_of_unit_predCoeff
    (T_dec : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (Mp M_π : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
    (hT₀ : ∀ τ, constantCoeff (T_dec τ) = 0)
    (hT₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d]))
    (hT_place : ∀ τ (d : P.Φ s →₀ ℕ), coeff d (T_dec τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hT_equiv : ∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_dec τ) =
        (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • T_dec τ)
    (hMp_subst : ∀ τ, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_dec τ) = (seriesToCp (Mp τ)).subst T_dec)
    (hMp₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (Mp τ) = (P.d : valRingCp P.d) * coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d)))
    (hMp_place : ∀ τ (d : P.Φ s →₀ ℕ), coeff d (Mp τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hMp_equiv : ∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (Mp τ) =
        (auxFullTorusWeightVal P s τ η : valRingCp P.d) • Mp τ)
    (hMπ_subst : ∀ τ, rescale (fun σ ↦ ιₚ (Φ σ (P.rE s))) (T_dec τ) = (seriesToCp (M_π τ)).subst T_dec)
    (hMπ₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (M_π τ) = ⟨ιₚ (Φ τ (P.rE s)), norm_phi_rE_le_one P s (Φ τ)⟩ *
        coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d)))
    (hMπ_place : ∀ τ (d : P.Φ s →₀ ℕ), coeff d (M_π τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hMπ_equiv : ∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (M_π τ) =
        (auxFullTorusWeightVal P s τ η : valRingCp P.d) • M_π τ)
    (hunit_ram : ∀ r : Row (ramBlock P s) true,
      ‖((coeff (P.d • Finsupp.single ((ramBlockPermG P s).symm r).val 1) (M_π r.val) : valRingCp P.d) : ℂ_[P.d])‖ = 1)
    (hunit_unram : ∀ y : (unramWord P s).Mark,
      ‖((coeff (P.d ^ (unramWord P s).predExp y •
          Finsupp.single (unramWordMarkEquiv P s ((unramWord P s).predMark y)).val 1)
        (Mp (unramWordMarkEquiv P s y).val) : valRingCp P.d) : ℂ_[P.d])‖ = 1) :
    let eU := unramWordMarkEquiv P s
    let T_ram := restrictBlock P s true T_dec
    let T_unram (y : (unramWord P s).Mark) : MvPowerSeries (unramWord P s).Mark ℂ_[P.d] :=
      rename eU.symm (restrictBlock P s false T_dec (eU y))
    ∃ (t : P.Φ s → ℂ_[P.d])
      (Y_ram : Row (ramBlock P s) true → MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d))
      (ϖ_u : valRingCp P.d)
      (cc_u : (unramWord P s).Mark → valRingCp P.d)
      (Nl_u N'_u : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
      (Y_unram : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d)),
      (∀ τ, ‖t τ‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) ∧
      (∀ τ, (T_dec τ).rescale t ∈ seriesToCp.range) ∧
      -- Ramified chart properties:
      (∀ r, constantCoeff (Y_ram r) = 0) ∧
      (∀ r (d : Row (ramBlock P s) true →₀ ℕ), d.degree ≤ 1 →
        coeff d (Y_ram r) = coeff d (MvPowerSeries.X r : MvPowerSeries _ (valRingCp P.d))) ∧
      (∀ r, (T_ram r).rescale (fun q ↦ t q.val) = t r.val • seriesToCp (Y_ram r)) ∧
      (∀ r, C (auxPrimePiRam P.d) ∣ Y_ram r - (MvPowerSeries.X r + Y_ram ((ramBlockPermG P s).symm r) ^ P.d)) ∧
      (∀ (η : auxFullTorus P s) r,
        rescale (fun q ↦ (embAuxTorusWeight P s (Φ q.val) η : ℂ_[P.d])) (seriesToCp (Y_ram r)) =
          (embAuxTorusWeight P s (Φ r.val) η : ℂ_[P.d]) • seriesToCp (Y_ram r)) ∧
      -- Unramified chart properties:
      (‖(ϖ_u : ℂ_[P.d])‖ ^ AuxPrimeMarked.denom P s = (P.d : ℝ)⁻¹) ∧
      (∀ y, ‖(cc_u y : ℂ_[P.d])‖ = 1) ∧
      (∀ y, t (eU y).val = ((cc_u y * ϖ_u ^ AuxPrimeMarked.numer P s (eU y).val : valRingCp P.d) : ℂ_[P.d])) ∧
      (∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree < 2 → coeff d (N'_u y) = 0) ∧
      (∀ y, Nl_u y = -MvPowerSeries.X ((unramWord P s).predMark y) ^ P.d ^ (unramWord P s).predExp y +
        (P.d : valRingCp P.d) • N'_u y) ∧
      (∀ (η : auxFullTorus P s) y,
        rescale (fun j : (unramWord P s).Mark ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
            (seriesToCp (Nl_u y)) =
          (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) • seriesToCp (Nl_u y)) ∧
      (∀ y, constantCoeff (Y_unram y) = 0) ∧
      (∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
        coeff d (Y_unram y) = coeff d (MvPowerSeries.X y : MvPowerSeries _ (valRingCp P.d))) ∧
      (∀ y, (T_unram y).rescale (fun j ↦ t (eU j).val) = t (eU y).val • seriesToCp (Y_unram y)) ∧
      (∀ y, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (seriesToCp (Y_unram y)) =
        (P.d : ℂ_[P.d]) • (seriesToCp (Y_unram y) + (seriesToCp (Nl_u y)).subst (fun j ↦ seriesToCp (Y_unram j)))) := by
  intro eU T_ram T_unram
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hP1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hPm1_pos : (0 : ℝ) < (P.d : ℝ) - 1 := sub_pos.2 hP1
  have hPm1_nat : 0 < P.d - 1 := by have := three_le_d P; omega
  have hT_supp (b : Bool) (r : Row (ramBlock P s) b) (d : P.Φ s →₀ ℕ) (hd : coeff d (T_dec r.val) ≠ 0) :
      ∀ σ ∈ d.support, ramBlock P s σ = b := fun σ hσ ↦
    (ramBlock_eq_of_placeOfEmb_eq P s (hT_place r.val d hd σ hσ)).trans r.property
  have hMp_supp (b : Bool) (r : Row (ramBlock P s) b) (d : P.Φ s →₀ ℕ) (hd : coeff d (Mp r.val) ≠ 0) :
      ∀ σ ∈ d.support, ramBlock P s σ = b := fun σ hσ ↦
    (ramBlock_eq_of_placeOfEmb_eq P s (hMp_place r.val d hd σ hσ)).trans r.property
  have hMπ_supp (b : Bool) (r : Row (ramBlock P s) b) (d : P.Φ s →₀ ℕ) (hd : coeff d (M_π r.val) ≠ 0) :
      ∀ σ ∈ d.support, ramBlock P s σ = b := fun σ hσ ↦
    (ramBlock_eq_of_placeOfEmb_eq P s (hMπ_place r.val d hd σ hσ)).trans r.property
  -- ====== PART 1: RAMIFIED BLOCK ======
  let m_unit (r : Row (ramBlock P s) true) : (valRingCp P.d)ˣ :=
    (isUnit_integer_iff_norm_eq_one.2 (hunit_ram r)).unit
  have hm_coe (r : Row (ramBlock P s) true) : ((m_unit r : valRingCp P.d) : ℂ_[P.d]) =
      ((coeff (P.d • Finsupp.single ((ramBlockPermG P s).symm r).val 1) (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) :=
    congrArg Subtype.val (IsUnit.unit_spec _)
  obtain ⟨s_ram, hs_ram⟩ := exists_cyclic_scaleUnits (p := P.d)
    (fun r : Row (ramBlock P s) true ↦ (ramBlockPermG P s).symm r)
    (ramBlockPermG P s).symm.bijective (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun r ↦ -(m_unit r)⁻¹)
  obtain ⟨t_ram0, ht_ram0_pow⟩ := IsAlgClosed.exists_pow_nat_eq (ramPi P s) hPm1_nat
  have ht_ram0_norm : ‖t_ram0‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))) := by
    have h1 : ‖t_ram0‖ ^ (P.d - 1) = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← norm_pow, ht_ram0_pow, norm_ramPi]
    have h2 : ((P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1))))) ^ (P.d - 1) = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hP_pos.le, Nat.cast_sub P.d_prime.pos, Nat.cast_one]
      congr 1; field_simp [hPm1_pos.ne']
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hP_pos.le _) hPm1_nat.ne').1 (h1.trans h2.symm)
  let t_ram (r : Row (ramBlock P s) true) : ℂ_[P.d] := ((s_ram r : valRingCp P.d) : ℂ_[P.d]) * t_ram0
  have ht_ram_norm (r : Row (ramBlock P s) true) :
      ‖t_ram r‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))) := by
    dsimp only [t_ram]
    rw [norm_mul, isUnit_integer_iff_norm_eq_one.1 (s_ram r).isUnit, one_mul, ht_ram0_norm]
  have ht_ram_ne (r : Row (ramBlock P s) true) : t_ram r ≠ 0 :=
    norm_ne_zero_iff.1 ((ht_ram_norm r).symm ▸ Real.rpow_pos_of_pos hP_pos _).ne'
  have hramPi_ne : ramPi P s ≠ 0 := norm_pos_iff.1 ((norm_ramPi P s).symm ▸ Real.rpow_pos_of_pos hP_pos _)
  -- Rescaled ramified `[ramPi]`-nonlinear part `N_ram`!
  let M_π_ram := restrictBlock P s true M_π
  let nval_ram (r : Row (ramBlock P s) true) (d : Row (ramBlock P s) true →₀ ℕ) : ℂ_[P.d] :=
    if d.degree < 2 then 0
    else (ramPi P s)⁻¹ * (t_ram r)⁻¹ * (d.prod fun q m ↦ t_ram q ^ m) *
      ((coeff d (M_π_ram r) : valRingCp P.d) : ℂ_[P.d])
  have hnval_ram_pred (r : Row (ramBlock P s) true) :
      nval_ram r (P.d • Finsupp.single ((ramBlockPermG P s).symm r) 1) = -1 := by
    have hdeg_ge2 : ¬(P.d • Finsupp.single ((ramBlockPermG P s).symm r) 1).degree < 2 := by
      simp only [map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one]; have := three_le_d P; omega
    dsimp only [nval_ram]; rw [ite_eq_right hdeg_ge2]
    have hsing : P.d • Finsupp.single ((ramBlockPermG P s).symm r) 1 =
        Finsupp.single ((ramBlockPermG P s).symm r) P.d := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsing, Finsupp.prod_single_index (h := fun q m ↦ t_ram q ^ m) (pow_zero _)]
    have hcoeff_eq : ((coeff (Finsupp.single ((ramBlockPermG P s).symm r) P.d) (M_π_ram r) : valRingCp P.d) : ℂ_[P.d]) =
        ((m_unit r : valRingCp P.d) : ℂ_[P.d]) := by
      rw [hm_coe r, coeff_restrictBlock, Finsupp.embDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
    rw [hcoeff_eq]
    have hs_eq := congrArg (fun x : (valRingCp P.d)ˣ ↦ ((x : valRingCp P.d) : ℂ_[P.d])) (hs_ram r)
    simp only [pow_one, Units.val_pow_eq_pow_val, Subring.coe_pow, Units.val_mul, Subring.coe_mul,
      Units.val_neg, Subring.coe_neg] at hs_eq
    have hm_ne : ((m_unit r : valRingCp P.d) : ℂ_[P.d]) ≠ 0 :=
      norm_ne_zero_iff.1 (by rw [isUnit_integer_iff_norm_eq_one.1 (m_unit r).isUnit]; norm_num)
    have hinv_m : (((m_unit r)⁻¹ : (valRingCp P.d)ˣ) : ℂ_[P.d]) = ((m_unit r : valRingCp P.d) : ℂ_[P.d])⁻¹ := by
      apply mul_left_cancel₀ hm_ne
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one, mul_inv_cancel₀ hm_ne]
    have hpow_t : t_ram ((ramBlockPermG P s).symm r) ^ P.d =
        ramPi P s * t_ram r * (-((m_unit r : valRingCp P.d) : ℂ_[P.d])⁻¹) := by
      dsimp only [t_ram]
      rw [mul_pow, hs_eq, hinv_m, show t_ram0 ^ P.d = t_ram0 ^ (P.d - 1) * t_ram0 by
        rw [← pow_succ, Nat.sub_add_cancel P.d_prime.pos], ht_ram0_pow]; ring
    rw [hpow_t]; field_simp [hramPi_ne, ht_ram_ne r, hm_ne]
  have hnval_ram_other (r : Row (ramBlock P s) true) (d : Row (ramBlock P s) true →₀ ℕ)
      (hd2 : 2 ≤ d.degree) (hne : d ≠ P.d • Finsupp.single ((ramBlockPermG P s).symm r) 1) :
      ‖nval_ram r d‖ ≤ ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ := by
    dsimp only [nval_ram]; rw [ite_eq_right (by omega : ¬d.degree < 2)]
    by_cases hc0 : coeff d (M_π_ram r) = 0
    · rw [hc0, ZeroMemClass.coe_zero, mul_zero, norm_zero]; exact norm_nonneg _
    · let dΦ : P.Φ s →₀ ℕ := d.embDomain (ramBlockEmb P s true)
      have hcΦ : coeff dΦ (M_π r.val) ≠ 0 := by rwa [coeff_restrictBlock] at hc0
      have hdΦ_deg : dΦ.degree = d.degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply]
        change (d.embDomain (ramBlockEmb P s true)).sum (fun _ n ↦ n) = d.sum (fun _ n ↦ n)
        exact Finsupp.sum_embDomain
      have hchar (η : auxFullTorus P s) :
          (∏ σ ∈ dΦ.support, embAuxTorusWeight P s (Φ σ) η ^ dΦ σ) = embAuxTorusWeight P s (Φ r.val) η := by
        have heq := congrArg (fun f ↦ (valRingCp P.d).subtype (coeff dΦ f)) (hMπ_equiv η r.val)
        simp only [coeff_rescale, coeff_smul, map_mul, Finsupp.prod, map_prod, map_pow] at heq
        have hc_cp : ((coeff dΦ (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) ≠ 0 := fun h ↦ hcΦ (Subtype.ext h)
        have hmul : (∏ x ∈ dΦ.support, (embAuxTorusWeight P s (Φ x) η : ℂ_[P.d]) ^ dΦ x) *
            ((coeff dΦ (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) =
            (embAuxTorusWeight P s (Φ r.val) η : ℂ_[P.d]) * ((coeff dΦ (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) := by
          simpa only [Subring.coe_subtype, auxFullTorusWeightVal_coe] using heq
        have hmul' := mul_right_cancel₀ hc_cp hmul
        apply Units.ext; rw [← Units.coeHom_apply, map_prod]; simpa only [map_pow, Units.coeHom_apply] using hmul'
      have hneΦ : dΦ ≠ P.d • Finsupp.single ((ramBlockPermG P s).symm r).val 1 := fun heq ↦ hne (by
        apply Finsupp.embDomain_injective (ramBlockEmb P s true)
        change dΦ = _
        rw [heq, Finsupp.smul_single, Finsupp.smul_single, Finsupp.embDomain_single]; rfl)
      have hge := (auxFullTorus_ram_orbit_dichotomy P s r dΦ (hdΦ_deg.symm ▸ hd2)
        (hMπ_place r.val dΦ hcΦ) hchar).resolve_left hneΦ
      rw [hdΦ_deg] at hge
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_ramPi, ht_ram_norm r, norm_auxPrimePiRam]
      have hprod_norm : ‖d.prod fun q m ↦ t_ram q ^ m‖ =
          (P.d : ℝ) ^ (-(d.degree : ℝ) / (2 * ((P.d : ℝ) - 1))) := by
        rw [Finsupp.prod, norm_prod]
        simp_rw [norm_pow, ht_ram_norm, ← Real.rpow_mul_natCast hP_pos.le]
        rw [← Real.rpow_sum_of_pos hP_pos, Finsupp.degree_apply, ← Finset.mul_sum]
        congr 1; push_cast; ring
      rw [hprod_norm]
      refine (mul_le_of_le_one_right (by positivity) (coeff d (M_π_ram r)).property).trans ?_
      rw [← Real.rpow_neg hP_pos.le, neg_neg, ← Real.rpow_neg hP_pos.le, neg_neg,
        ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
      refine Real.rpow_le_rpow_of_exponent_le hP1.le ?_
      have hdegR : (2 * (P.d : ℝ) - 1) ≤ (d.degree : ℝ) := by
        have h1 : ((2 * P.d - 1 : ℕ) : ℝ) ≤ (d.degree : ℝ) := mod_cast hge
        rwa [Nat.cast_sub (by have := three_le_d P; omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
      have hdiv : -(d.degree : ℝ) / (2 * ((P.d : ℝ) - 1)) ≤ -(2 * (P.d : ℝ) - 1) / (2 * ((P.d : ℝ) - 1)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have heq_exp : 1 / 2 + 1 / (2 * ((P.d : ℝ) - 1)) + -(2 * (P.d : ℝ) - 1) / (2 * ((P.d : ℝ) - 1)) = -(1 / 2 : ℝ) := by
        field_simp [hPm1_pos.ne']; ring
      linarith
  have hnval_ram_le1 (r : Row (ramBlock P s) true) (d : Row (ramBlock P s) true →₀ ℕ) :
      ‖nval_ram r d‖ ≤ 1 := by
    by_cases hd2 : d.degree < 2
    · dsimp only [nval_ram]; rw [ite_eq_left hd2, norm_zero]; exact zero_le_one
    · push Not at hd2
      by_cases hpred : d = P.d • Finsupp.single ((ramBlockPermG P s).symm r) 1
      · rw [hpred, hnval_ram_pred r, norm_neg, norm_one]
      · exact (hnval_ram_other r d hd2 hpred).trans (auxPrimePiRam P.d).property
  let N_ram (r : Row (ramBlock P s) true) : MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d) :=
    fun d ↦ ⟨nval_ram r d, hnval_ram_le1 r d⟩
  have hN_ram_low (r : Row (ramBlock P s) true) (d : Row (ramBlock P s) true →₀ ℕ) (hd : d.degree < 2) :
      coeff d (N_ram r) = 0 := Subtype.ext (ite_eq_left hd)
  have hN_ram_mod (r : Row (ramBlock P s) true) :
      C (auxPrimePiRam P.d) ∣ N_ram r + MvPowerSeries.X ((ramBlockPermG P s).symm r) ^ P.d := by
    rw [C_dvd_iff_forall_dvd_coeff]; intro d
    rw [valRingCp.dvd_iff_norm_le, map_add, coeff_X_pow]
    by_cases hpred : d = Finsupp.single ((ramBlockPermG P s).symm r) P.d
    · subst hpred
      rw [ite_eq_left rfl, show Finsupp.single ((ramBlockPermG P s).symm r) P.d =
        P.d • Finsupp.single ((ramBlockPermG P s).symm r) 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      change ‖nval_ram r _ + 1‖ ≤ _
      rw [hnval_ram_pred r, neg_add_cancel, norm_zero]; exact norm_nonneg _
    · rw [ite_eq_right hpred, add_zero]
      by_cases hd2 : d.degree < 2
      · change ‖nval_ram r d‖ ≤ _; dsimp only [nval_ram]; rw [ite_eq_left hd2, norm_zero]; exact norm_nonneg _
      · push Not at hd2
        exact hnval_ram_other r d hd2 fun h ↦ hpred (by rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h)
  -- `T̃_ram r := (t_ram r)⁻¹ • (T_ram r).rescale t_ram` solves `Y_ram`'s exact functional equation!
  let T_ram_sc (r : Row (ramBlock P s) true) : MvPowerSeries (Row (ramBlock P s) true) ℂ_[P.d] :=
    (t_ram r)⁻¹ • (T_ram r).rescale t_ram
  have hT_ram_sc_fe (r : Row (ramBlock P s) true) :
      rescale (fun _ ↦ ramPi P s) (T_ram_sc r) =
        ramPi P s • (T_ram_sc r + (seriesToCp (N_ram r)).subst T_ram_sc) := by
    have hMπ_ram_subst : rescale (fun _ ↦ ramPi P s) (T_ram r) = (seriesToCp (M_π_ram r)).subst T_ram := by
      have h1 : rescale (fun σ ↦ ιₚ (Φ σ (P.rE s))) (T_dec r.val) = (seriesToCp (M_π r.val)).subst T_dec :=
        hMπ_subst r.val
      have h2 := congrArg (MvPowerSeries.killCompl (ramBlockEmb P s true)) h1
      have hlhs : MvPowerSeries.killCompl (ramBlockEmb P s true) (rescale (fun σ ↦ ιₚ (Φ σ (P.rE s))) (T_dec r.val)) =
          rescale (fun _ ↦ ramPi P s) (T_ram r) := by
        ext d; rw [MvPowerSeries.coeff_killCompl, coeff_rescale, coeff_rescale, coeff_restrictBlock]
        congr 1; rw [Finsupp.prod_embDomain]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [ramPi_eq P s ⟨q.val, by simpa [ramBlock] using q.property⟩]; rfl
      have hrhs : MvPowerSeries.killCompl (ramBlockEmb P s true) ((seriesToCp (M_π r.val)).subst T_dec) =
          (seriesToCp (M_π_ram r)).subst T_ram := by
        have h := restrictBlock_subst P s true (seriesToCp (M_π r.val)) T_dec hT₀
          (fun d hd ↦ hMπ_supp true r d (fun h0 ↦ hd (by change ((coeff d (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) = 0; rw [h0]; rfl)))
          (fun q d hd ↦ hT_supp true q d hd)
        rw [h]; congr 1
      rw [hlhs, hrhs] at h2; exact h2
    have hMπ_lin (d : Row (ramBlock P s) true →₀ ℕ) (hd : d.degree < 2) :
        coeff d (seriesToCp (M_π_ram r)) = ramPi P s * coeff d (MvPowerSeries.X r : MvPowerSeries _ ℂ_[P.d]) := by
      change ((coeff d (M_π_ram r) : valRingCp P.d) : ℂ_[P.d]) = _
      rw [coeff_restrictBlock]
      have hdΦ : (d.embDomain (ramBlockEmb P s true)).degree ≤ 1 := by
        have heq : (d.embDomain (ramBlockEmb P s true)).degree = d.degree := by
          rw [Finsupp.degree_apply, Finsupp.degree_apply]
          change (d.embDomain (ramBlockEmb P s true)).sum (fun _ n ↦ n) = d.sum (fun _ n ↦ n)
          exact Finsupp.sum_embDomain
        omega
      rw [hMπ₁ r.val _ hdΦ, Subring.coe_mul]
      change ιₚ (Φ r.val (P.rE s)) * _ = _
      rw [← ramPi_eq P s ⟨r.val, by simpa [ramBlock] using r.property⟩]
      congr 1
      by_cases hdx : d = Finsupp.single r 1
      · subst hdx; rw [Finsupp.embDomain_single, coeff_X, coeff_X]
        change ((if (Finsupp.single r.val 1 : P.Φ s →₀ ℕ) = Finsupp.single r.val 1 then (1 : valRingCp P.d) else 0 : valRingCp P.d) : ℂ_[P.d]) = _
        simp only [↓reduceIte, OneMemClass.coe_one]
      · rw [coeff_X, coeff_X, ite_eq_right hdx, ite_eq_right (fun h ↦ hdx (Finsupp.embDomain_injective _ (by
          rw [h, Finsupp.embDomain_single]; rfl)))]; rfl
    have hMπ_split : (seriesToCp (M_π_ram r)).rescale t_ram =
        (ramPi P s * t_ram r) • (MvPowerSeries.X r + seriesToCp (N_ram r)) := by
      ext d; rw [coeff_rescale, coeff_smul, map_add, show coeff d (seriesToCp (N_ram r)) = nval_ram r d from rfl]
      by_cases hd2 : d.degree < 2
      · rw [hMπ_lin d hd2, show nval_ram r d = 0 from ite_eq_left hd2, add_zero]
        by_cases hdx : d = Finsupp.single r 1
        · subst hdx; rw [coeff_X, ite_eq_left rfl, mul_one, mul_one,
            Finsupp.prod_single_index (h := fun q m ↦ t_ram q ^ m) (pow_zero _), pow_one]; ring
        · rw [coeff_X, ite_eq_right hdx, mul_zero, mul_zero, mul_zero]
      · have hX0 : coeff d (MvPowerSeries.X r : MvPowerSeries _ ℂ_[P.d]) = 0 := by
          rw [coeff_X, ite_eq_right]; intro h; subst h; simp at hd2
        rw [hX0, zero_add]; dsimp only [nval_ram]; rw [ite_eq_right hd2]
        change (d.prod fun q m ↦ t_ram q ^ m) * ((coeff d (M_π_ram r) : valRingCp P.d) : ℂ_[P.d]) = _
        field_simp [hramPi_ne, ht_ram_ne r]
    have hT_ram₀ (q : Row (ramBlock P s) true) : constantCoeff (T_ram q) = 0 := by
      rw [constantCoeff_restrictBlock, hT₀ q.val]
    have hT_ram_sc₀ (q : Row (ramBlock P s) true) : constantCoeff (T_ram_sc q) = 0 := by
      dsimp only [T_ram_sc]; rw [smul_eq_C_mul, map_mul, constantCoeff_rescale_mv, hT_ram₀ q, mul_zero]
    have hT_sc_sub : HasSubst T_ram_sc := hasSubst_of_constantCoeff_zero hT_ram_sc₀
    have hresc_smul (a : Row (ramBlock P s) true → ℂ_[P.d]) (c : ℂ_[P.d])
        (f : MvPowerSeries (Row (ramBlock P s) true) ℂ_[P.d]) :
        rescale a (c • f) = c • rescale a f := by ext d; simp [coeff_rescale, mul_left_comm]
    dsimp only [T_ram_sc]
    rw [hresc_smul, rescale_rescale, mul_comm t_ram (fun _ ↦ ramPi P s), ← rescale_rescale, hMπ_ram_subst,
      rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT_ram₀) (HasSubst.smul_X t_ram)]
    have hsub_t : (fun q ↦ MvPowerSeries.subst (t_ram • MvPowerSeries.X) (T_ram q)) =
        fun q ↦ t_ram q • T_ram_sc q := funext fun q ↦ by
      rw [← rescale_eq_subst]; dsimp only [T_ram_sc]; rw [smul_smul, mul_inv_cancel₀ (ht_ram_ne q), one_smul]
    rw [hsub_t, show (seriesToCp (M_π_ram r)).subst (fun q ↦ t_ram q • T_ram_sc q) =
        ((seriesToCp (M_π_ram r)).rescale t_ram).subst T_ram_sc by
      rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X t_ram) hT_sc_sub]
      congr 1; funext q
      change t_ram q • T_ram_sc q = MvPowerSeries.subst T_ram_sc (t_ram q • (MvPowerSeries.X q : MvPowerSeries _ ℂ_[P.d]))
      rw [subst_smul hT_sc_sub, subst_X hT_sc_sub],
      hMπ_split, subst_smul hT_sc_sub, ← coe_substAlgHom hT_sc_sub, map_add, coe_substAlgHom hT_sc_sub,
      subst_X hT_sc_sub, smul_smul]
    have hcancel : (t_ram r)⁻¹ * (ramPi P s * t_ram r) = ramPi P s := by field_simp [ht_ram_ne r]
    rw [hcancel]
  -- Extract integral `Y_ram` by `exists_ramified_chart_of_functionalEquation` and identify with `T_ram_sc`!
  have hN_ram_eq (η : auxFullTorus P s) (r : Row (ramBlock P s) true) :
      rescale (fun q ↦ (embAuxTorusWeight P s (Φ q.val) η : ℂ_[P.d])) (seriesToCp (N_ram r)) =
        (embAuxTorusWeight P s (Φ r.val) η : ℂ_[P.d]) • seriesToCp (N_ram r) := by
    ext d; rw [coeff_rescale, coeff_smul]
    change (d.prod fun q m ↦ (embAuxTorusWeight P s (Φ q.val) η : ℂ_[P.d]) ^ m) * nval_ram r d =
      (embAuxTorusWeight P s (Φ r.val) η : ℂ_[P.d]) * nval_ram r d
    by_cases hd2 : d.degree < 2
    · dsimp only [nval_ram]; rw [ite_eq_left hd2, mul_zero, mul_zero]
    · dsimp only [nval_ram]; rw [ite_eq_right hd2]
      have heq := congrArg (fun f ↦ (valRingCp P.d).subtype (coeff (d.embDomain (ramBlockEmb P s true)) f))
        (hMπ_equiv η r.val)
      simp only [coeff_rescale, coeff_smul, Finsupp.prod_embDomain] at heq
      simp only [map_mul, Finsupp.prod, map_prod, map_pow, Subring.coe_subtype, auxFullTorusWeightVal_coe] at heq
      have hprod_emb : (∏ x ∈ d.support, (embAuxTorusWeight P s (Φ (ramBlockEmb P s true x)) η : ℂ_[P.d]) ^ d x) =
          ∏ x ∈ d.support, (embAuxTorusWeight P s (Φ x.val) η : ℂ_[P.d]) ^ d x := rfl
      rw [hprod_emb] at heq
      rw [show coeff d (M_π_ram r) = coeff (d.embDomain (ramBlockEmb P s true)) (M_π r.val) from
        coeff_restrictBlock P s true M_π r d]
      change (∏ x ∈ d.support, (embAuxTorusWeight P s (Φ x.val) η : ℂ_[P.d]) ^ d x) *
          ((ramPi P s)⁻¹ * (t_ram r)⁻¹ * (d.prod fun q m ↦ t_ram q ^ m) *
            ((coeff (d.embDomain (ramBlockEmb P s true)) (M_π r.val) : valRingCp P.d) : ℂ_[P.d])) = _
      have hcomm : (∏ x ∈ d.support, (embAuxTorusWeight P s (Φ x.val) η : ℂ_[P.d]) ^ d x) *
          ((ramPi P s)⁻¹ * (t_ram r)⁻¹ * (d.prod fun q m ↦ t_ram q ^ m) *
            ((coeff (d.embDomain (ramBlockEmb P s true)) (M_π r.val) : valRingCp P.d) : ℂ_[P.d])) =
          (ramPi P s)⁻¹ * (t_ram r)⁻¹ * (d.prod fun q m ↦ t_ram q ^ m) *
            ((∏ x ∈ d.support, (embAuxTorusWeight P s (Φ x.val) η : ℂ_[P.d]) ^ d x) *
              ((coeff (d.embDomain (ramBlockEmb P s true)) (M_π r.val) : valRingCp P.d) : ℂ_[P.d])) := by ring
      rw [hcomm, heq]; ring
  have hdiag_torus (a : (ZMod P.d)ˣ) : ∃ η : auxFullTorus P s, ∀ σ : P.E s →+* ℂ,
      embAuxTorusWeight P s σ η = teichmullerZMod P.d a := by
    let η : auxFullTorus P s := fun w ↦
      haveI : CharP (𝓞 (P.E s) ⧸ w.1.asIdeal) P.d :=
        (CharP.charP_iff_prime_eq_zero P.d_prime).2 (by
          rw [← map_natCast (Ideal.Quotient.mk w.1.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
          exact (mem_finPlacesAbove_iff P.d_prime).1 w.2)
      Units.map (ZMod.castHom dvd_rfl (𝓞 (P.E s) ⧸ w.1.asIdeal)).toMonoidHom a
    refine ⟨η, fun σ ↦ ?_⟩
    let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ), (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
    let m : ℕ := P.d ^ w.1.asIdeal.inertiaDeg ℤ - 1
    have hf_pos : 0 < w.1.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos w.1.asIdeal ℤ
    have hm_pos : 0 < m := Nat.sub_pos_of_lt (one_lt_pow₀ P.d_prime.one_lt hf_pos.ne')
    have hcop_m : P.d.Coprime m := by
      have h1 : m + 1 = P.d ^ w.1.asIdeal.inertiaDeg ℤ := Nat.sub_add_cancel (one_lt_pow₀ P.d_prime.one_lt hf_pos.ne').le
      rw [Nat.Prime.coprime_iff_not_dvd P.d_prime]; intro hdvd
      have hdvd_pow : P.d ∣ P.d ^ w.1.asIdeal.inertiaDeg ℤ := dvd_pow_self P.d hf_pos.ne'
      have hdvd1 : P.d ∣ 1 := (Nat.dvd_add_right hdvd).1 (h1 ▸ hdvd_pow)
      exact P.d_prime.not_dvd_one hdvd1
    have hpow_emb : embAuxTorusWeight P s σ η ^ m = 1 := embAuxTorusWeight_pow_eq_one P s σ η
    have hpow_teich : teichmullerZMod P.d a ^ m = 1 := by
      have hdvd : P.d - 1 ∣ m := by simpa [m] using Nat.sub_dvd_pow_sub_pow P.d 1 (w.1.asIdeal.inertiaDeg ℤ)
      obtain ⟨k_d, hk_d⟩ := hdvd
      have hpow1 : (teichmullerZMod P.d a) ^ (P.d - 1) = 1 := by
        rw [← map_pow]
        have hc : Fintype.card (ZMod P.d)ˣ = P.d - 1 := by rw [Fintype.card_units, ZMod.card]
        rw [← hc, pow_card_eq_one, map_one]
      rw [hk_d, pow_mul, hpow1, one_pow]
    have hspec_emb : ‖(embAuxTorusWeight P s σ η : ℂ_[P.d]) - (a.val.val : ℂ_[P.d])‖ < 1 := by
      have hmk : Ideal.Quotient.mk w.1.asIdeal (a.val.val : 𝓞 (P.E s)) = (η w).val := by
        dsimp only [η]
        have : CharP (𝓞 (P.E s) ⧸ w.1.asIdeal) P.d :=
          (CharP.charP_iff_prime_eq_zero P.d_prime).2 (by
            rw [← map_natCast (Ideal.Quotient.mk w.1.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
            exact (mem_finPlacesAbove_iff P.d_prime).1 w.2)
        change Ideal.Quotient.mk w.1.asIdeal (a.val.val : 𝓞 (P.E s)) =
          ZMod.castHom dvd_rfl (𝓞 (P.E s) ⧸ w.1.asIdeal) a.val
        rw [map_natCast]
        conv_rhs => rw [← ZMod.natCast_zmod_val a.val, map_natCast]
      have h := embAuxTorusWeight_spec P s σ η (a.val.val : 𝓞 (P.E s)) hmk
      simpa only [Subring.coe_natCast, map_natCast] using h
    have hlt_t : ‖(teichmullerZMod P.d a : ℂ_[P.d]) - (a.val.val : ℂ_[P.d])‖ < 1 := by
      let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp P.d))
      let v : valRingCp P.d := ⟨(teichmullerZMod P.d a : ℂ_[P.d]), teichmullerLift_mem φ a⟩
      let x : valRingCp P.d := v - (a.val.val : valRingCp P.d)
      have hx_res : IsLocalRing.residue (valRingCp P.d) x = 0 := by
        dsimp only [x]; rw [map_sub, show IsLocalRing.residue (valRingCp P.d) v = φ a.val from
          teichmullerLift_residue φ a, map_natCast]
        conv_lhs => arg 1; rw [← ZMod.natCast_zmod_val a.val, map_natCast]
        exact sub_self _
      have hx_not_unit : ¬IsUnit x := fun hu ↦
        (hu.map (IsLocalRing.residue (valRingCp P.d))).ne_zero hx_res
      have hx_ne : ‖(x : ℂ_[P.d])‖ ≠ 1 := fun h1 ↦ hx_not_unit (isUnit_integer_iff_norm_eq_one.2 h1)
      have hx_lt : ‖(x : ℂ_[P.d])‖ < 1 := lt_of_le_of_ne x.property hx_ne
      simpa only [x, v, AddSubgroupClass.coe_sub, Subring.coe_natCast] using hx_lt
    let u : ℂ_[P.d]ˣ := embAuxTorusWeight P s σ η * (teichmullerZMod P.d a)⁻¹
    have hu_pow : (u : ℂ_[P.d]) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val]; dsimp only [u]
      rw [mul_pow, inv_pow, hpow_emb, hpow_teich, inv_one, mul_one, Units.val_one]
    have hu_sub_lt : ‖(u : ℂ_[P.d]) - 1‖ < 1 := by
      have hteich_norm : ‖(teichmullerZMod P.d a : ℂ_[P.d])‖ = 1 :=
        (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm_pos, congrArg Units.val hpow_teich⟩).norm_eq_one
      have hsub_lt : ‖(embAuxTorusWeight P s σ η : ℂ_[P.d]) - (teichmullerZMod P.d a : ℂ_[P.d])‖ < 1 := by
        have hsp : (embAuxTorusWeight P s σ η : ℂ_[P.d]) - (teichmullerZMod P.d a : ℂ_[P.d]) =
            ((embAuxTorusWeight P s σ η : ℂ_[P.d]) - (a.val.val : ℂ_[P.d])) -
              ((teichmullerZMod P.d a : ℂ_[P.d]) - (a.val.val : ℂ_[P.d])) := by ring
        rw [hsp, sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hspec_emb (by rwa [norm_neg]))
      have hu_eq : (u : ℂ_[P.d]) - 1 =
          ((embAuxTorusWeight P s σ η : ℂ_[P.d]) - (teichmullerZMod P.d a : ℂ_[P.d])) *
            ((teichmullerZMod P.d a)⁻¹ : ℂ_[P.d]ˣ) := by
        dsimp only [u]; rw [Units.val_mul, sub_mul, Units.mul_inv]
      rw [hu_eq, norm_mul, show ‖(((teichmullerZMod P.d a)⁻¹ : ℂ_[P.d]ˣ) : ℂ_[P.d])‖ = 1 by
        have h := congrArg norm (Units.mul_inv (teichmullerZMod P.d a))
        rw [norm_mul, hteich_norm, one_mul, norm_one] at h; exact h, mul_one]
      exact hsub_lt
    have hu_eq1 : (u : ℂ_[P.d]) = 1 := by
      by_contra hne
      have hfac : ((u : ℂ_[P.d]) - 1) * ∑ j ∈ Finset.range m, (u : ℂ_[P.d]) ^ j = 0 := by
        rw [mul_comm, geom_sum_mul, hu_pow, sub_self]
      have hsum0 : ∑ j ∈ Finset.range m, (u : ℂ_[P.d]) ^ j = 0 :=
        (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hne)
      have hsum_sub : ‖(∑ j ∈ Finset.range m, (u : ℂ_[P.d]) ^ j) - (m : ℂ_[P.d])‖ < 1 := by
        have hrew : (∑ j ∈ Finset.range m, (u : ℂ_[P.d]) ^ j) - (m : ℂ_[P.d]) =
            ∑ j ∈ Finset.range m, ((u : ℂ_[P.d]) ^ j - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hrew]
        have hu_le : ‖(u : ℂ_[P.d])‖ ≤ 1 :=
          (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm_pos, hu_pow⟩).norm_eq_one.le
        have hpow_le (j : ℕ) : ‖(u : ℂ_[P.d]) ^ j - 1‖ ≤ ‖(u : ℂ_[P.d]) - 1‖ := by
          induction j with
          | zero => simp
          | succ j ih =>
            have hsp : (u : ℂ_[P.d]) ^ (j + 1) - 1 = (u : ℂ_[P.d]) ^ j * ((u : ℂ_[P.d]) - 1) + ((u : ℂ_[P.d]) ^ j - 1) := by ring
            rw [hsp]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
              (by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu_le)) ih)
        exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ ↦ hpow_le j).trans_lt hu_sub_lt
      rw [hsum0, zero_sub, norm_neg, hcop_m.norm_natCast_eq_one ℂ_[P.d]] at hsum_sub
      exact lt_irrefl 1 hsum_sub
    exact mul_inv_eq_one.1 (Units.ext hu_eq1)
  have hN_ram_eq_zmod (a : (ZMod P.d)ˣ) (r : Row (ramBlock P s) true) :
      rescale (fun _ ↦ (teichmullerZMod P.d a : ℂ_[P.d])) (seriesToCp (N_ram r)) =
        (teichmullerZMod P.d a : ℂ_[P.d]) • seriesToCp (N_ram r) := by
    obtain ⟨η, hη⟩ := hdiag_torus a
    simpa only [hη] using hN_ram_eq η r
  obtain ⟨Y_ram, hY_ram0, hY_ram1, hY_ram_fe, hY_ram_frob, -⟩ :=
    exists_ramified_chart_of_functionalEquation P s (ramBlockPermG P s) N_ram hN_ram_low hN_ram_mod hN_ram_eq_zmod
  -- Uniqueness of the `[ramPi]` functional equation identifies `seriesToCp (Y_ram r) = T_ram_sc r`!
  have hY_ram_eq_T : ∀ r, seriesToCp (Y_ram r) = T_ram_sc r := by
    have hT_sc1 (r : Row (ramBlock P s) true) (d : Row (ramBlock P s) true →₀ ℕ) (hd : d.degree ≤ 1) :
        coeff d (T_ram_sc r) = coeff d (MvPowerSeries.X r : MvPowerSeries _ ℂ_[P.d]) := by
      dsimp only [T_ram_sc]; rw [coeff_smul, coeff_rescale, coeff_restrictBlock]
      have hdΦ : (d.embDomain (ramBlockEmb P s true)).degree ≤ 1 := by
        have heq : (d.embDomain (ramBlockEmb P s true)).degree = d.degree := by
          rw [Finsupp.degree_apply, Finsupp.degree_apply]
          change (d.embDomain (ramBlockEmb P s true)).sum (fun _ n ↦ n) = d.sum (fun _ n ↦ n)
          exact Finsupp.sum_embDomain
        omega
      rw [hT₁ r.val _ hdΦ]
      by_cases hdx : d = Finsupp.single r 1
      · subst hdx; rw [Finsupp.embDomain_single, coeff_X, coeff_X]
        change (t_ram r)⁻¹ * (((Finsupp.single r 1).prod fun s m ↦ t_ram s ^ m) *
          if (Finsupp.single r.val 1 : P.Φ s →₀ ℕ) = Finsupp.single r.val 1 then (1 : ℂ_[P.d]) else 0) =
          if (Finsupp.single r 1 : Row (ramBlock P s) true →₀ ℕ) = Finsupp.single r 1 then 1 else 0
        rw [Finsupp.prod_single_index (h := fun q m ↦ t_ram q ^ m) (pow_zero _), pow_one]
        simp only [↓reduceIte, mul_one, inv_mul_cancel₀ (ht_ram_ne r)]
      · rw [coeff_X, coeff_X, ite_eq_right hdx, ite_eq_right (fun h ↦ hdx (Finsupp.embDomain_injective _ (by
          rw [h, Finsupp.embDomain_single]; rfl))), mul_zero, mul_zero]
    have hdeg_eq : ∀ n : ℕ, ∀ r (d : Row (ramBlock P s) true →₀ ℕ), d.degree = n →
        coeff d (seriesToCp (Y_ram r)) = coeff d (T_ram_sc r) := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro r d hd
        by_cases hd1 : d.degree ≤ 1
        · rw [hT_sc1 r d hd1]
          change ((coeff d (Y_ram r) : valRingCp P.d) : ℂ_[P.d]) = _
          rw [hY_ram1 r d hd1]; by_cases hdx : d = Finsupp.single r 1 <;> simp [coeff_X, hdx]
        · have hN_lowC (e : Row (ramBlock P s) true →₀ ℕ) (he : e.degree < 2) :
              coeff e (seriesToCp (N_ram r)) = 0 := by
            change ((coeff e (N_ram r) : valRingCp P.d) : ℂ_[P.d]) = 0; rw [hN_ram_low r e he]; rfl
          have hY0C (q : Row (ramBlock P s) true) : constantCoeff (seriesToCp (Y_ram q)) = 0 :=
            congrArg Subtype.val (hY_ram0 q)
          have hT0C (q : Row (ramBlock P s) true) : constantCoeff (T_ram_sc q) = 0 := by
            rw [← coeff_zero_eq_constantCoeff_apply, hT_sc1 q 0 (by simp), coeff_zero_X]
          have hsub_eq : coeff d ((seriesToCp (N_ram r)).subst (fun q ↦ seriesToCp (Y_ram q))) =
              coeff d ((seriesToCp (N_ram r)).subst T_ram_sc) := by
            have hYs := hasSubst_of_constantCoeff_zero hY0C
            have hTs := hasSubst_of_constantCoeff_zero hT0C
            rw [MvPowerSeries.coeff_subst hYs, MvPowerSeries.coeff_subst hTs]
            refine finsum_congr fun e ↦ ?_
            by_cases he2 : e.degree < 2
            · rw [hN_lowC e he2, zero_smul, zero_smul]
            · push Not at he2; congr 1
              -- Each factor in `e.prod` is only read at degrees `< d.degree` since `e.degree ≥ 2` and `constantCoeff = 0`!
              have hprod_lt : ∀ (f : Row (ramBlock P s) true →₀ ℕ) (k : Row (ramBlock P s) true →₀ ℕ),
                  f.degree ≥ 1 → (∀ q (a : Row (ramBlock P s) true →₀ ℕ), a.degree + f.degree - 1 ≤ k.degree →
                    a.degree < d.degree → coeff a (seriesToCp (Y_ram q)) = coeff a (T_ram_sc q)) →
                  k.degree ≤ d.degree →
                  (f.degree ≥ 2 ∨ k.degree < d.degree) →
                  coeff k (f.prod fun q m ↦ seriesToCp (Y_ram q) ^ m) = coeff k (f.prod fun q m ↦ T_ram_sc q ^ m) := by
                intro f
                induction f using Finsupp.induction with
                | zero => intro _ h0; simp at h0
                | single_add q m f' hq hm ih_f =>
                  intro k _ hagree hk_le hcond
                  have hpow_eq : ∀ (j : ℕ) (a : Row (ramBlock P s) true →₀ ℕ),
                      a.degree < d.degree →
                      coeff a (seriesToCp (Y_ram q) ^ j) = coeff a (T_ram_sc q ^ j) := by
                    intro j; induction j with
                    | zero => intro a _; simp
                    | succ j ih_j =>
                      intro a ha; rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
                      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
                      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hxy
                      have h1 : xy.1.degree ≤ a.degree := Finsupp.degree_mono (le_of_add_le_left hadd.le)
                      have h2 : xy.2.degree ≤ a.degree := Finsupp.degree_mono (le_of_add_le_right hadd.le)
                      rw [ih_j xy.1 (lt_of_le_of_lt h1 ha), ih xy.2.degree (hd ▸ lt_of_le_of_lt h2 ha) q xy.2 rfl]
                  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
                    Finsupp.prod_single_index (h := fun q m ↦ seriesToCp (Y_ram q) ^ m) (pow_zero _),
                    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
                    Finsupp.prod_single_index (h := fun q m ↦ T_ram_sc q ^ m) (pow_zero _), coeff_mul, coeff_mul]
                  refine Finset.sum_congr rfl fun xy hxy ↦ ?_
                  rcases xy with ⟨x1, x2⟩
                  have hadd : x1 + x2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hxy
                  have hsum_deg : x1.degree + x2.degree = k.degree := by rw [← map_add, hadd]
                  by_cases hf'0 : f' = 0
                  · subst hf'0; simp only [Finsupp.prod_zero_index, coeff_one]
                    by_cases hxy2 : x2 = 0
                    · subst hxy2; simp only [↓reduceIte, mul_one, add_zero] at hadd ⊢
                      subst hadd
                      have hm2 : 2 ≤ m ∨ x1.degree < d.degree := by
                        rcases hcond with h2 | hlt
                        · left; simp at h2; omega
                        · right; exact hlt
                      rcases hm2 with hm2 | hlt
                      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                        rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
                        refine Finset.sum_congr rfl fun uv huv ↦ ?_
                        rcases uv with ⟨u1, u2⟩
                        have huv_add : u1 + u2 = x1 := Finset.HasAntidiagonal.mem_antidiagonal.1 huv
                        have huv_deg : u1.degree + u2.degree = x1.degree := by rw [← map_add, huv_add]
                        by_cases hu1 : u1 = 0
                        · subst hu1
                          have hm'pos : m' ≠ 0 := by omega
                          simp [coeff_zero_eq_constantCoeff_apply, hY0C q, hT0C q, zero_pow hm'pos]
                        · by_cases hu2 : u2 = 0
                          · subst hu2
                            rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
                              hY0C q, hT0C q, mul_zero, mul_zero]
                          · have hpos1 : 1 ≤ u1.degree := Nat.pos_of_ne_zero fun h ↦ hu1 ((Finsupp.degree_eq_zero_iff _).1 h)
                            have hpos2 : 1 ≤ u2.degree := Nat.pos_of_ne_zero fun h ↦ hu2 ((Finsupp.degree_eq_zero_iff _).1 h)
                            rw [hpow_eq m' u1 (by omega), ih u2.degree (by omega) q u2 rfl]
                      · exact hpow_eq m x1 hlt
                    · simp [hxy2]
                  · have hf'_pos : 1 ≤ f'.degree := Nat.pos_of_ne_zero fun h ↦ hf'0 ((Finsupp.degree_eq_zero_iff _).1 h)
                    by_cases hxy1 : x1 = 0
                    · subst hxy1; simp [coeff_zero_eq_constantCoeff_apply, hY0C q, hT0C q, zero_pow hm]
                    · by_cases hxy2 : x2 = 0
                      · subst hxy2
                        have hcc_zero (G : Row (ramBlock P s) true → MvPowerSeries (Row (ramBlock P s) true) ℂ_[P.d])
                            (hG0 : ∀ u, constantCoeff (G u) = 0) :
                            coeff 0 (f'.prod fun u l ↦ G u ^ l) = 0 := by
                          obtain ⟨u, hu⟩ : ∃ u, f' u ≠ 0 := by by_contra! h; exact hf'0 (Finsupp.ext h)
                          rw [coeff_zero_eq_constantCoeff_apply, Finsupp.prod, map_prod]
                          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hu) (by rw [map_pow, hG0 u, zero_pow hu])
                        rw [hcc_zero _ hY0C, hcc_zero _ hT0C, mul_zero, mul_zero]
                      · have hp1 : 1 ≤ x1.degree := Nat.pos_of_ne_zero fun h ↦ hxy1 ((Finsupp.degree_eq_zero_iff _).1 h)
                        have hp2 : 1 ≤ x2.degree := Nat.pos_of_ne_zero fun h ↦ hxy2 ((Finsupp.degree_eq_zero_iff _).1 h)
                        rw [hpow_eq m x1 (by omega), ih_f x2 hf'_pos (fun u a _ ha ↦ ih a.degree (hd ▸ ha) u a rfl)
                          (by omega) (Or.inr (by omega))]
              exact hprod_lt e d (by omega) (fun q a _ ha ↦ ih a.degree (hd ▸ ha) q a rfl) le_rfl (Or.inl he2)
          have hY_c := congrArg (coeff d) (hY_ram_fe r)
          have hT_c := congrArg (coeff d) (hT_ram_sc_fe r)
          simp only [coeff_rescale, coeff_smul, map_add, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
            ← Finsupp.degree_apply] at hY_c hT_c
          rw [hsub_eq] at hY_c
          have hfac_ne : ramPi P s ^ d.degree - ramPi P s ≠ 0 := by
            have hpow : ramPi P s ^ d.degree - ramPi P s = ramPi P s * (ramPi P s ^ (d.degree - 1) - 1) := by
              rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
            rw [hpow]; refine mul_ne_zero hramPi_ne ?_
            intro h0
            have hlt : ‖ramPi P s ^ (d.degree - 1)‖ < 1 := by
              rw [norm_pow, norm_ramPi]
              exact pow_lt_one₀ (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg hP1 (by norm_num)) (by omega)
            rw [sub_eq_zero.1 h0, norm_one] at hlt; exact lt_irrefl 1 hlt
          have hdiff0 : (ramPi P s ^ d.degree - ramPi P s) *
              (coeff d (seriesToCp (Y_ram r)) - coeff d (T_ram_sc r)) = 0 := by linear_combination hY_c - hT_c
          exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff0).resolve_left hfac_ne)
    intro r; exact MvPowerSeries.ext fun d ↦ hdeg_eq d.degree r d rfl
  have hT_ram_rescale (r : Row (ramBlock P s) true) :
      (T_ram r).rescale t_ram = t_ram r • seriesToCp (Y_ram r) := by
    rw [hY_ram_eq_T r]; dsimp only [T_ram_sc]; rw [smul_smul, mul_inv_cancel₀ (ht_ram_ne r), one_smul]
  have hY_ram_equiv (η : auxFullTorus P s) (r : Row (ramBlock P s) true) :
      rescale (fun q ↦ (embAuxTorusWeight P s (Φ q.val) η : ℂ_[P.d])) (seriesToCp (Y_ram r)) =
        (embAuxTorusWeight P s (Φ r.val) η : ℂ_[P.d]) • seriesToCp (Y_ram r) := by
    rw [hY_ram_eq_T r]; dsimp only [T_ram_sc]
    ext d; rw [coeff_rescale, coeff_smul, coeff_smul, coeff_rescale, coeff_smul, coeff_rescale, coeff_restrictBlock]
    have heq := congrArg (coeff (d.embDomain (ramBlockEmb P s true))) (hT_equiv η r.val)
    simp only [coeff_rescale, coeff_smul, Finsupp.prod_embDomain] at heq
    have hprod_emb : (d.prod fun a b ↦ (embAuxTorusWeight P s (Φ (ramBlockEmb P s true a)) η : ℂ_[P.d]) ^ b) =
        d.prod fun q m ↦ (embAuxTorusWeight P s (Φ q.val) η : ℂ_[P.d]) ^ m := rfl
    rw [hprod_emb] at heq
    have hcomm : (d.prod fun q m ↦ (embAuxTorusWeight P s (Φ q.val) η : ℂ_[P.d]) ^ m) *
        ((t_ram r)⁻¹ * ((d.prod fun q m ↦ t_ram q ^ m) * coeff (d.embDomain (ramBlockEmb P s true)) (T_dec r.val))) =
        (t_ram r)⁻¹ * (d.prod fun q m ↦ t_ram q ^ m) *
          ((d.prod fun q m ↦ (embAuxTorusWeight P s (Φ q.val) η : ℂ_[P.d]) ^ m) *
            coeff (d.embDomain (ramBlockEmb P s true)) (T_dec r.val)) := by ring
    rw [hcomm, heq]; ring
  -- ====== PART 2: UNRAMIFIED BLOCK ======
  let u_unit (y : (unramWord P s).Mark) : (valRingCp P.d)ˣ :=
    (isUnit_integer_iff_norm_eq_one.2 (hunit_unram y)).unit
  have hu_coe (y : (unramWord P s).Mark) : ((u_unit y : valRingCp P.d) : ℂ_[P.d]) =
      ((coeff (P.d ^ (unramWord P s).predExp y •
          Finsupp.single (eU ((unramWord P s).predMark y)).val 1) (Mp (eU y).val) : valRingCp P.d) : ℂ_[P.d]) :=
    congrArg Subtype.val (IsUnit.unit_spec _)
  have hpred_bij : Function.Bijective (unramWord P s).predMark := by
    refine (Finite.injective_iff_bijective).1 fun y₁ y₂ h ↦ ?_
    let k₁ := (unramWord P s).predExp y₁
    let k₂ := (unramWord P s).predExp y₂
    have hs₁ := nativeCMWord_pred_step (unramWord P s) y₁
    have hs₂ := nativeCMWord_pred_step (unramWord P s) y₂
    have hk1 : 1 ≤ k₁ := by rw [show k₁ = (unramWord P s).predExp y₁ from rfl, NativeCMWord.predExp]; omega
    have hk2 : 1 ≤ k₂ := by rw [show k₂ = (unramWord P s).predExp y₂ from rfl, NativeCMWord.predExp]; omega
    have hkeq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · exfalso; exact hs₂.2 k₁ hk1 hlt (h ▸ hs₁.1 ▸ y₁.2)
      · exact heq
      · exfalso; exact hs₁.2 k₂ hk2 hgt (h.symm ▸ hs₂.1 ▸ y₂.2)
    apply Subtype.ext
    have h1 : (unramWord P s).g^[k₁] ((unramWord P s).predMark y₁).val = y₁.val := hs₁.1
    have h2 : (unramWord P s).g^[k₂] ((unramWord P s).predMark y₂).val = y₂.val := hs₂.1
    rw [← h1, ← h2, h, hkeq]
  obtain ⟨s_unram, hs_unram⟩ := exists_cyclic_scaleUnits (p := P.d)
    (unramWord P s).predMark hpred_bij (unramWord P s).predExp
    (fun y ↦ by rw [NativeCMWord.predExp]; omega) (fun y ↦ -(u_unit y)⁻¹)
  obtain ⟨ϖ_u_cp, hϖ_u_pow⟩ := IsAlgClosed.exists_pow_nat_eq (P.d : ℂ_[P.d]) (AuxPrimeMarked.denom_pos P s)
  have hϖ_u_norm : ‖ϖ_u_cp‖ ^ AuxPrimeMarked.denom P s = (P.d : ℝ)⁻¹ := by
    rw [← norm_pow, hϖ_u_pow, norm_p_eq_inv]
  have hϖ_u_le1 : ‖ϖ_u_cp‖ ≤ 1 := by
    have hlt : ‖ϖ_u_cp‖ ^ AuxPrimeMarked.denom P s ≤ 1 ^ AuxPrimeMarked.denom P s := by
      rw [hϖ_u_norm, one_pow]; exact (inv_lt_one_of_one_lt₀ hP1).le
    exact le_of_pow_le_pow_left₀ (AuxPrimeMarked.denom_pos P s).ne' zero_le_one hlt
  let ϖ_u : valRingCp P.d := ⟨ϖ_u_cp, hϖ_u_le1⟩
  let cc_u (y : (unramWord P s).Mark) : valRingCp P.d := (s_unram y : valRingCp P.d)
  have hcc_u_unit (y : (unramWord P s).Mark) : ‖(cc_u y : ℂ_[P.d])‖ = 1 :=
    isUnit_integer_iff_norm_eq_one.1 (s_unram y).isUnit
  let t_unram (y : (unramWord P s).Mark) : ℂ_[P.d] :=
    ((cc_u y * ϖ_u ^ AuxPrimeMarked.numer P s (eU y).val : valRingCp P.d) : ℂ_[P.d])
  have hϖ_u_rpow : ‖ϖ_u_cp‖ = (P.d : ℝ) ^ (-(1 / (AuxPrimeMarked.denom P s : ℝ))) := by
    have hD_pos : (0 : ℝ) < AuxPrimeMarked.denom P s := Nat.cast_pos.2 (AuxPrimeMarked.denom_pos P s)
    have h2 : ((P.d : ℝ) ^ (-(1 / (AuxPrimeMarked.denom P s : ℝ)))) ^ AuxPrimeMarked.denom P s = (P.d : ℝ)⁻¹ := by
      rw [← Real.rpow_mul_natCast hP_pos.le, neg_mul, one_div_mul_cancel hD_pos.ne', Real.rpow_neg_one]
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hP_pos.le _) (AuxPrimeMarked.denom_pos P s).ne').1
      (hϖ_u_norm.trans h2.symm)
  have ht_unram_norm (y : (unramWord P s).Mark) :
      ‖t_unram y‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s (eU y).val : ℝ) / AuxPrimeMarked.denom P s)) := by
    change ‖(cc_u y : ℂ_[P.d]) * ϖ_u_cp ^ AuxPrimeMarked.numer P s (eU y).val‖ = _
    rw [norm_mul, hcc_u_unit y, one_mul, norm_pow, hϖ_u_rpow, ← Real.rpow_mul_natCast hP_pos.le]
    congr 1; ring
  have ht_unram_ne (y : (unramWord P s).Mark) : t_unram y ≠ 0 :=
    norm_ne_zero_iff.1 ((ht_unram_norm y).symm ▸ Real.rpow_pos_of_pos hP_pos _).ne'
  have hPd_ne : (P.d : ℂ_[P.d]) ≠ 0 := Nat.cast_ne_zero.2 P.d_prime.ne_zero
  -- Rescaled unramified `[P.d]`-nonlinear part `Nl_u = -X_pred^{p^k} + p • N'_u`!
  let Mp_u (y : (unramWord P s).Mark) : MvPowerSeries (unramWord P s).Mark (valRingCp P.d) :=
    rename eU.symm (restrictBlock P s false Mp (eU y))
  have hcoeff_Mp_u (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) :
      coeff d (Mp_u y) = coeff ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)) (Mp (eU y).val) := by
    dsimp only [Mp_u]
    have hren : coeff d (rename eU.symm (restrictBlock P s false Mp (eU y))) =
        coeff (d.equivMapDomain eU) (restrictBlock P s false Mp (eU y)) := by
      rw [rename_eq_subst, coeff_subst (.X_comp _)]
      have hXprod (c : Row (ramBlock P s) false →₀ ℕ) :
          c.prod (fun x n ↦ ((MvPowerSeries.X ∘ eU.symm) x : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) ^ n) =
            MvPowerSeries.monomial (c.equivMapDomain eU.symm) 1 := by
        induction c using Finsupp.induction with
        | zero => simp [monomial_zero_eq_C]
        | single_add a m c ha hm ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun x n ↦ ((MvPowerSeries.X ∘ eU.symm) x :
              MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) ^ n) (pow_zero _),
            ih, show (Finsupp.single a m + c).equivMapDomain eU.symm =
              Finsupp.single (eU.symm a) m + c.equivMapDomain eU.symm by
              ext j; by_cases hj : j = eU.symm a
              · subst hj; simp [Finsupp.equivMapDomain_apply]
              · have hj' : eU j ≠ a := fun h ↦ hj (by rw [← h, eU.symm_apply_apply])
                simp [Finsupp.equivMapDomain_apply, hj, hj']]
          change (monomial (Finsupp.single (eU.symm a) 1) (1 : valRingCp P.d)) ^ m *
            monomial (c.equivMapDomain eU.symm) 1 = _
          rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
            show m • Finsupp.single (eU.symm a) 1 = Finsupp.single (eU.symm a) m by ext j; simp [Finsupp.single_apply]]
      rw [finsum_eq_single _ (d.equivMapDomain eU)]
      · rw [hXprod, show (d.equivMapDomain eU).equivMapDomain eU.symm = d by
            ext j; simp [Finsupp.equivMapDomain_apply],
          coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro c hc
        have hne : d ≠ c.equivMapDomain eU.symm := fun h ↦ hc (by
          rw [h]; ext j; simp [Finsupp.equivMapDomain_apply])
        rw [hXprod c, coeff_monomial, ite_eq_right hne, smul_zero]
    rw [hren, coeff_restrictBlock]
  let nval_u (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) : ℂ_[P.d] :=
    if d.degree < 2 then 0
    else (P.d : ℂ_[P.d])⁻¹ * (t_unram y)⁻¹ * (d.prod fun j m ↦ t_unram j ^ m) *
      ((coeff d (Mp_u y) : valRingCp P.d) : ℂ_[P.d])
  let d_pred_u (y : (unramWord P s).Mark) : (unramWord P s).Mark →₀ ℕ :=
    P.d ^ (unramWord P s).predExp y • Finsupp.single ((unramWord P s).predMark y) 1
  have hnval_u_pred (y : (unramWord P s).Mark) : nval_u y (d_pred_u y) = -1 := by
    have hk1 : 1 ≤ (unramWord P s).predExp y := by rw [NativeCMWord.predExp]; omega
    have hdeg_ge2 : ¬(d_pred_u y).degree < 2 := by
      dsimp only [d_pred_u]; simp only [map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one]
      have := P.d_prime.two_le.trans (Nat.le_self_pow (Nat.ne_of_gt hk1) P.d); omega
    dsimp only [nval_u]; rw [ite_eq_right hdeg_ge2]
    have hsing : d_pred_u y = Finsupp.single ((unramWord P s).predMark y) (P.d ^ (unramWord P s).predExp y) := by
      dsimp only [d_pred_u]; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsing, Finsupp.prod_single_index (h := fun j m ↦ t_unram j ^ m) (pow_zero _)]
    have hcoeff_eq : ((coeff (Finsupp.single ((unramWord P s).predMark y) (P.d ^ (unramWord P s).predExp y))
          (Mp_u y) : valRingCp P.d) : ℂ_[P.d]) = ((u_unit y : valRingCp P.d) : ℂ_[P.d]) := by
      rw [hu_coe y, hcoeff_Mp_u, Finsupp.equivMapDomain_single, Finsupp.embDomain_single,
        Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
    rw [hcoeff_eq]
    have hs_eq := congrArg (fun x : (valRingCp P.d)ˣ ↦ ((x : valRingCp P.d) : ℂ_[P.d])) (hs_unram y)
    simp only [Units.val_pow_eq_pow_val, Subring.coe_pow, Units.val_mul, Subring.coe_mul,
      Units.val_neg, Subring.coe_neg] at hs_eq
    have hu_ne : ((u_unit y : valRingCp P.d) : ℂ_[P.d]) ≠ 0 :=
      norm_ne_zero_iff.1 (by rw [isUnit_integer_iff_norm_eq_one.1 (u_unit y).isUnit]; norm_num)
    have hinv_u : (((u_unit y)⁻¹ : (valRingCp P.d)ˣ) : ℂ_[P.d]) = ((u_unit y : valRingCp P.d) : ℂ_[P.d])⁻¹ := by
      apply mul_left_cancel₀ hu_ne
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one, mul_inv_cancel₀ hu_ne]
    have hpow_t : t_unram ((unramWord P s).predMark y) ^ P.d ^ (unramWord P s).predExp y =
        (P.d : ℂ_[P.d]) * t_unram y * (-((u_unit y : valRingCp P.d) : ℂ_[P.d])⁻¹) := by
      change ((cc_u ((unramWord P s).predMark y) : ℂ_[P.d]) *
          ϖ_u_cp ^ AuxPrimeMarked.numer P s (eU ((unramWord P s).predMark y)).val) ^
            P.d ^ (unramWord P s).predExp y =
        (P.d : ℂ_[P.d]) * ((cc_u y : ℂ_[P.d]) * ϖ_u_cp ^ AuxPrimeMarked.numer P s (eU y).val) *
          (-((u_unit y : valRingCp P.d) : ℂ_[P.d])⁻¹)
      rw [mul_pow, ← pow_mul, mul_comm (AuxPrimeMarked.numer P s _), aux_unram_numer_pred_balance P s y,
        pow_add, hϖ_u_pow]
      change ((s_unram ((unramWord P s).predMark y) : valRingCp P.d) : ℂ_[P.d]) ^ P.d ^ (unramWord P s).predExp y * _ = _
      rw [hs_eq, hinv_u]; ring
    rw [hpow_t]; field_simp [hPd_ne, ht_unram_ne y, hu_ne]
  have hnval_u_other (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ)
      (hd2 : 2 ≤ d.degree) (hne : d ≠ d_pred_u y) :
      ‖nval_u y d‖ ≤ (P.d : ℝ)⁻¹ := by
    dsimp only [nval_u]; rw [ite_eq_right (by omega : ¬d.degree < 2)]
    by_cases hc0 : coeff d (Mp_u y) = 0
    · rw [hc0, ZeroMemClass.coe_zero, mul_zero, norm_zero]; positivity
    · let dΦ : P.Φ s →₀ ℕ := (d.equivMapDomain eU).embDomain (ramBlockEmb P s false)
      have hcΦ : coeff dΦ (Mp (eU y).val) ≠ 0 := by rwa [hcoeff_Mp_u] at hc0
      have hdΦ_deg : dΦ.degree = d.degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply]
        have h1 : (d.equivMapDomain eU).degree = d.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          exact Equiv.sum_comp eU.symm (fun r ↦ d r)
        have h2 : dΦ.degree = (d.equivMapDomain eU).degree := by
          rw [Finsupp.degree_apply, Finsupp.degree_apply]
          change ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)).sum (fun _ n ↦ n) =
            (d.equivMapDomain eU).sum (fun _ n ↦ n)
          exact Finsupp.sum_embDomain
        exact (Finsupp.degree_apply dΦ).symm.trans (h2.trans (h1.trans (Finsupp.degree_apply d)))
      have hchar (η : auxFullTorus P s) :
          (∏ σ ∈ dΦ.support, embAuxTorusWeight P s (Φ σ) η ^ dΦ σ) = embAuxTorusWeight P s (Φ (eU y).val) η := by
        have heq := congrArg (fun f ↦ (valRingCp P.d).subtype (coeff dΦ f)) (hMp_equiv η (eU y).val)
        simp only [coeff_rescale, coeff_smul, map_mul, Finsupp.prod, map_prod, map_pow] at heq
        have hc_cp : ((coeff dΦ (Mp (eU y).val) : valRingCp P.d) : ℂ_[P.d]) ≠ 0 := fun h ↦ hcΦ (Subtype.ext h)
        have hmul : (∏ x ∈ dΦ.support, (embAuxTorusWeight P s (Φ x) η : ℂ_[P.d]) ^ dΦ x) *
            ((coeff dΦ (Mp (eU y).val) : valRingCp P.d) : ℂ_[P.d]) =
            (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) * ((coeff dΦ (Mp (eU y).val) : valRingCp P.d) : ℂ_[P.d]) := by
          simpa only [Subring.coe_subtype, auxFullTorusWeightVal_coe] using heq
        have hmul' := mul_right_cancel₀ hc_cp hmul
        apply Units.ext; rw [← Units.coeHom_apply, map_prod]; simpa only [map_pow, Units.coeHom_apply] using hmul'
      have hneΦ : dΦ ≠ P.d ^ (unramWord P s).predExp y • Finsupp.single (eU ((unramWord P s).predMark y)).val 1 :=
        fun heq ↦ hne (by
          have h1 : d.equivMapDomain eU = (d_pred_u y).equivMapDomain eU := by
            apply Finsupp.embDomain_injective (ramBlockEmb P s false)
            change dΦ = _
            rw [heq]; dsimp only [d_pred_u]
            rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.equivMapDomain_single, Finsupp.embDomain_single]; rfl
          ext j
          have h2 := congrArg (fun f ↦ f (eU j)) h1
          simpa [Finsupp.equivMapDomain_apply] using h2)
      have hge := (auxFullTorus_unram_orbit_dichotomy P s y dΦ (hdΦ_deg.symm ▸ hd2)
        (hMp_place (eU y).val dΦ hcΦ) hchar).resolve_left hneΦ
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_p_eq_inv, inv_inv, ht_unram_norm y]
      have hprod_norm : ‖d.prod fun j m ↦ t_unram j ^ m‖ =
          (P.d : ℝ) ^ (-((∑ σ : P.Φ s, dΦ σ * AuxPrimeMarked.numer P s σ : ℕ) : ℝ) / AuxPrimeMarked.denom P s) := by
        rw [Finsupp.prod, norm_prod]
        simp_rw [norm_pow, ht_unram_norm, ← Real.rpow_mul_natCast hP_pos.le]
        rw [← Real.rpow_sum_of_pos hP_pos]
        congr 1
        have hsum_eq : ∑ j ∈ d.support, (-((AuxPrimeMarked.numer P s (eU j).val : ℝ) / AuxPrimeMarked.denom P s)) * (d j : ℝ) =
            -((∑ j ∈ d.support, d j * AuxPrimeMarked.numer P s (eU j).val : ℕ) : ℝ) / AuxPrimeMarked.denom P s := by
          push_cast; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_eq]; congr 2; congr 1
        have hsum_dΦ : ∑ σ : P.Φ s, dΦ σ * AuxPrimeMarked.numer P s σ =
            ∑ j ∈ d.support, d j * AuxPrimeMarked.numer P s (eU j).val := by
          rw [← Finset.sum_subset (Finset.subset_univ dΦ.support) (fun σ _ hnot ↦ by simp [Finsupp.notMem_support_iff.1 hnot])]
          dsimp only [dΦ]
          have h1 : dΦ.sum (fun σ m ↦ m * AuxPrimeMarked.numer P s σ) =
              (d.equivMapDomain eU).sum (fun r m ↦ m * AuxPrimeMarked.numer P s r.val) :=
            Finsupp.sum_embDomain
          have h2 : (d.equivMapDomain eU).sum (fun r m ↦ m * AuxPrimeMarked.numer P s r.val) =
              d.sum (fun j m ↦ m * AuxPrimeMarked.numer P s (eU j).val) :=
            Finsupp.sum_equivMapDomain eU d (fun r m ↦ m * AuxPrimeMarked.numer P s r.val)
          exact h1.trans h2
        rw [hsum_dΦ]
      rw [hprod_norm]
      refine (mul_le_of_le_one_right (by positivity) (coeff d (Mp_u y)).property).trans ?_
      have hD_pos : (0 : ℝ) < AuxPrimeMarked.denom P s := Nat.cast_pos.2 (AuxPrimeMarked.denom_pos P s)
      have hlhs_rpow : (P.d : ℝ) * ((P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s (eU y).val : ℝ) / AuxPrimeMarked.denom P s)))⁻¹ *
            (P.d : ℝ) ^ (-((∑ σ : P.Φ s, dΦ σ * AuxPrimeMarked.numer P s σ : ℕ) : ℝ) / AuxPrimeMarked.denom P s) =
          (P.d : ℝ) ^ (1 + (AuxPrimeMarked.numer P s (eU y).val : ℝ) / AuxPrimeMarked.denom P s +
            -((∑ σ : P.Φ s, dΦ σ * AuxPrimeMarked.numer P s σ : ℕ) : ℝ) / AuxPrimeMarked.denom P s) := by
        rw [← Real.rpow_neg hP_pos.le, neg_neg, Real.rpow_add hP_pos, Real.rpow_add hP_pos, Real.rpow_one]
      rw [hlhs_rpow, ← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le hP1.le ?_
      have hgeR : (AuxPrimeMarked.numer P s (eU y).val : ℝ) + 2 * AuxPrimeMarked.denom P s ≤
          (∑ σ : P.Φ s, dΦ σ * AuxPrimeMarked.numer P s σ : ℕ) := by exact_mod_cast hge
      have hdiv := div_le_div_of_nonneg_right (neg_le_neg hgeR) hD_pos.le
      have hsimp : -((AuxPrimeMarked.numer P s (eU y).val : ℝ) + 2 * AuxPrimeMarked.denom P s) /
          AuxPrimeMarked.denom P s = -((AuxPrimeMarked.numer P s (eU y).val : ℝ) / AuxPrimeMarked.denom P s) - 2 := by
        field_simp [hD_pos.ne']; ring
      linarith
  let N'_u (y : (unramWord P s).Mark) : MvPowerSeries (unramWord P s).Mark (valRingCp P.d) :=
    fun d ↦ if hd : d.degree < 2 ∨ d = d_pred_u y then 0
      else ⟨(P.d : ℂ_[P.d])⁻¹ * nval_u y d, by
        have hnot2 : 2 ≤ d.degree := by omega
        have hne : d ≠ d_pred_u y := fun h ↦ hd (.inr h)
        change ‖(P.d : ℂ_[P.d])⁻¹ * nval_u y d‖ ≤ 1
        rw [norm_mul, norm_inv, norm_p_eq_inv, inv_inv]
        calc (P.d : ℝ) * ‖nval_u y d‖ ≤ (P.d : ℝ) * (P.d : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (hnval_u_other y d hnot2 hne) hP_pos.le
          _ = 1 := mul_inv_cancel₀ hP_pos.ne'⟩
  have hN'_u_low (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) (hd : d.degree < 2) :
      coeff d (N'_u y) = 0 := by
    rw [coeff_apply]; dsimp only [N'_u]; rw [dite_eq_left (Or.inl hd)]
  let Nl_u (y : (unramWord P s).Mark) : MvPowerSeries (unramWord P s).Mark (valRingCp P.d) :=
    -MvPowerSeries.X ((unramWord P s).predMark y) ^ P.d ^ (unramWord P s).predExp y + (P.d : valRingCp P.d) • N'_u y
  have hNl_u_coe (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) :
      ((coeff d (Nl_u y) : valRingCp P.d) : ℂ_[P.d]) = nval_u y d := by
    dsimp only [Nl_u]; rw [map_add, map_neg, coeff_X_pow, coeff_smul, Subring.coe_add, Subring.coe_neg,
      Subring.coe_mul, Subring.coe_natCast]
    have hsing : Finsupp.single ((unramWord P s).predMark y) (P.d ^ (unramWord P s).predExp y) = d_pred_u y := by
      dsimp only [d_pred_u]; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsing]
    by_cases hpred : d = d_pred_u y
    · subst hpred
      have hN'0 : coeff (d_pred_u y) (N'_u y) = 0 := by
        rw [coeff_apply]; dsimp only [N'_u]; rw [dite_eq_left (Or.inr rfl)]
      rw [ite_eq_left rfl, hN'0, ZeroMemClass.coe_zero, mul_zero, add_zero, OneMemClass.coe_one, hnval_u_pred y]
    · rw [ite_eq_right hpred, ZeroMemClass.coe_zero, neg_zero, zero_add]
      by_cases hd2 : d.degree < 2
      · rw [hN'_u_low y d hd2, ZeroMemClass.coe_zero, mul_zero]; dsimp only [nval_u]; rw [ite_eq_left hd2]
      · have hnot : ¬(d.degree < 2 ∨ d = d_pred_u y) := fun h ↦ h.elim hd2 hpred
        have hN'val : ((coeff d (N'_u y) : valRingCp P.d) : ℂ_[P.d]) = (P.d : ℂ_[P.d])⁻¹ * nval_u y d := by
          rw [coeff_apply]; dsimp only [N'_u]; rw [dite_eq_right hnot]
        rw [hN'val, mul_inv_cancel_left₀ hPd_ne]
  have hNl_u_low (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) (hd : d.degree < 2) :
      coeff d (Nl_u y) = 0 := Subtype.ext ((hNl_u_coe y d).trans (ite_eq_left hd))
  have hNl_u_eq (η : auxFullTorus P s) (y : (unramWord P s).Mark) :
      rescale (fun j : (unramWord P s).Mark ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
          (seriesToCp (Nl_u y)) =
        (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) • seriesToCp (Nl_u y) := by
    ext d; rw [coeff_rescale, coeff_smul]
    change (d.prod fun j m ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]) ^ m) *
        ((coeff d (Nl_u y) : valRingCp P.d) : ℂ_[P.d]) =
      (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) * ((coeff d (Nl_u y) : valRingCp P.d) : ℂ_[P.d])
    rw [hNl_u_coe]
    by_cases hd2 : d.degree < 2
    · dsimp only [nval_u]; rw [ite_eq_left hd2, mul_zero, mul_zero]
    · dsimp only [nval_u]; rw [ite_eq_right hd2, hcoeff_Mp_u]
      let dΦ : P.Φ s →₀ ℕ := (d.equivMapDomain eU).embDomain (ramBlockEmb P s false)
      have heq := congrArg (fun f ↦ (valRingCp P.d).subtype (coeff dΦ f)) (hMp_equiv η (eU y).val)
      simp only [coeff_rescale, coeff_smul, map_mul, Finsupp.prod, map_prod, map_pow,
        Subring.coe_subtype, auxFullTorusWeightVal_coe] at heq
      have hprod_dΦ : (∏ x ∈ dΦ.support, (embAuxTorusWeight P s (Φ x) η : ℂ_[P.d]) ^ dΦ x) =
          d.prod (fun j m ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]) ^ m) := by
        change dΦ.prod (fun σ m ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d]) ^ m) = _
        dsimp only [dΦ]; rw [Finsupp.prod_embDomain]
        exact Finsupp.prod_equivMapDomain eU d (fun r m ↦ (embAuxTorusWeight P s (Φ r.val) η : ℂ_[P.d]) ^ m)
      rw [hprod_dΦ] at heq
      have hcomm : (d.prod fun j m ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]) ^ m) *
          ((P.d : ℂ_[P.d])⁻¹ * (t_unram y)⁻¹ * (d.prod fun j m ↦ t_unram j ^ m) *
            ((coeff dΦ (Mp (eU y).val) : valRingCp P.d) : ℂ_[P.d])) =
          (P.d : ℂ_[P.d])⁻¹ * (t_unram y)⁻¹ * (d.prod fun j m ↦ t_unram j ^ m) *
            ((d.prod fun j m ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]) ^ m) *
              ((coeff dΦ (Mp (eU y).val) : valRingCp P.d) : ℂ_[P.d])) := by ring
      rw [hcomm, heq]; ring
  -- `T_unram_sc y := (t_unram y)⁻¹ • (T_unram y).rescale t_unram` solves `New.Raynaud.exists_chart`'s equation!
  let T_unram_sc (y : (unramWord P s).Mark) : MvPowerSeries (unramWord P s).Mark ℂ_[P.d] :=
    (t_unram y)⁻¹ • (T_unram y).rescale t_unram
  have hT_unram_coeff (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) :
      coeff d (T_unram y) = coeff ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)) (T_dec (eU y).val) := by
    dsimp only [T_unram]
    have hren : coeff d (rename eU.symm (restrictBlock P s false T_dec (eU y))) =
        coeff (d.equivMapDomain eU) (restrictBlock P s false T_dec (eU y)) := by
      rw [rename_eq_subst, coeff_subst (.X_comp _)]
      have hXprod (c : Row (ramBlock P s) false →₀ ℕ) :
          c.prod (fun x n ↦ ((MvPowerSeries.X ∘ eU.symm) x : MvPowerSeries (unramWord P s).Mark ℂ_[P.d]) ^ n) =
            MvPowerSeries.monomial (c.equivMapDomain eU.symm) 1 := by
        induction c using Finsupp.induction with
        | zero => simp [monomial_zero_eq_C]
        | single_add a m c ha hm ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun x n ↦ ((MvPowerSeries.X ∘ eU.symm) x :
              MvPowerSeries (unramWord P s).Mark ℂ_[P.d]) ^ n) (pow_zero _),
            ih, show (Finsupp.single a m + c).equivMapDomain eU.symm =
              Finsupp.single (eU.symm a) m + c.equivMapDomain eU.symm by
              ext j; by_cases hj : j = eU.symm a
              · subst hj; simp [Finsupp.equivMapDomain_apply]
              · have hj' : eU j ≠ a := fun h ↦ hj (by rw [← h, eU.symm_apply_apply])
                simp [Finsupp.equivMapDomain_apply, hj, hj']]
          change (monomial (Finsupp.single (eU.symm a) 1) (1 : ℂ_[P.d])) ^ m *
            monomial (c.equivMapDomain eU.symm) 1 = _
          rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
            show m • Finsupp.single (eU.symm a) 1 = Finsupp.single (eU.symm a) m by ext j; simp [Finsupp.single_apply]]
      rw [finsum_eq_single _ (d.equivMapDomain eU)]
      · rw [hXprod, show (d.equivMapDomain eU).equivMapDomain eU.symm = d by
            ext j; simp [Finsupp.equivMapDomain_apply],
          coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro c hc
        have hne : d ≠ c.equivMapDomain eU.symm := fun h ↦ hc (by
          rw [h]; ext j; simp [Finsupp.equivMapDomain_apply])
        rw [hXprod c, coeff_monomial, ite_eq_right hne, smul_zero]
    rw [hren, coeff_restrictBlock]
  have hT_unram_sc₀ (y : (unramWord P s).Mark) : constantCoeff (T_unram_sc y) = 0 := by
    dsimp only [T_unram_sc]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_rescale, hT_unram_coeff,
      Finsupp.equivMapDomain_zero, Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, hT₀, mul_zero, mul_zero]
  have hT_unram_sc₁ (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (T_unram_sc y) = coeff d (MvPowerSeries.X y : MvPowerSeries _ ℂ_[P.d]) := by
    dsimp only [T_unram_sc]; rw [coeff_smul, coeff_rescale, hT_unram_coeff]
    have hdΦ : ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)).degree ≤ 1 := by
      have h1 : (d.equivMapDomain eU).degree = d.degree := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]; exact Equiv.sum_comp eU.symm (fun r ↦ d r)
      have h2 : ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)).degree = (d.equivMapDomain eU).degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply]
        change ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)).sum (fun _ n ↦ n) =
          (d.equivMapDomain eU).sum (fun _ n ↦ n)
        exact Finsupp.sum_embDomain
      omega
    rw [hT₁ (eU y).val _ hdΦ]
    by_cases hdx : d = Finsupp.single y 1
    · subst hdx; rw [Finsupp.equivMapDomain_single, Finsupp.embDomain_single, coeff_X, coeff_X]
      change (t_unram y)⁻¹ * (((Finsupp.single y 1).prod fun s m ↦ t_unram s ^ m) *
        if (Finsupp.single (eU y).val 1 : P.Φ s →₀ ℕ) = Finsupp.single (eU y).val 1 then (1 : ℂ_[P.d]) else 0) =
        if (Finsupp.single y 1 : (unramWord P s).Mark →₀ ℕ) = Finsupp.single y 1 then 1 else 0
      rw [Finsupp.prod_single_index (h := fun j m ↦ t_unram j ^ m) (pow_zero _), pow_one]
      simp only [↓reduceIte, mul_one, inv_mul_cancel₀ (ht_unram_ne y)]
    · rw [coeff_X, coeff_X, ite_eq_right hdx, ite_eq_right (fun h ↦ hdx (by
        have h1 : d.equivMapDomain eU = (Finsupp.single y 1).equivMapDomain eU :=
          Finsupp.embDomain_injective (ramBlockEmb P s false) (by
            rw [h, Finsupp.equivMapDomain_single, Finsupp.embDomain_single]; rfl)
        ext j; have h2 := congrArg (fun f ↦ f (eU j)) h1
        simpa [Finsupp.equivMapDomain_apply, Finsupp.single_apply, eU.apply_eq_iff_eq] using h2)),
        mul_zero, mul_zero]
  have hT_unram_sc_fe (y : (unramWord P s).Mark) :
      rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_unram_sc y) =
        (P.d : ℂ_[P.d]) • (T_unram_sc y + (seriesToCp (Nl_u y)).subst T_unram_sc) := by
    have hMp_unram_subst : rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_unram y) = (seriesToCp (Mp_u y)).subst T_unram := by
      have h1 := congrArg (MvPowerSeries.rename eU.symm ∘ MvPowerSeries.killCompl (ramBlockEmb P s false))
        (hMp_subst (eU y).val)
      have hkc := restrictBlock_subst P s false (seriesToCp (Mp (eU y).val)) T_dec hT₀
        (fun d hd ↦ hMp_supp false (eU y) d (fun h0 ↦ hd (by change ((coeff d (Mp (eU y).val) : valRingCp P.d) : ℂ_[P.d]) = 0; rw [h0]; rfl)))
        (fun q d hd ↦ hT_supp false q d hd)
      have hT_sub_false : HasSubst (restrictBlock P s false T_dec) :=
        hasSubst_of_constantCoeff_zero fun q ↦ by rw [constantCoeff_restrictBlock, hT₀ q.val]
      have hlhs : rename eU.symm (MvPowerSeries.killCompl (ramBlockEmb P s false)
          (rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_dec (eU y).val))) =
          rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_unram y) := by
        ext d
        have h1' : coeff d (rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_unram y)) =
            (P.d : ℂ_[P.d]) ^ d.degree * coeff d (T_unram y) := by
          rw [coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
        rw [h1', hT_unram_coeff]
        -- Compute LHS via `rename_eq_subst`? Even easier: `rename eU.symm (rescale (fun _ ↦ c) F) = rescale (fun _ ↦ c) (rename eU.symm F)`!
        have hren_res (F : MvPowerSeries (Row (ramBlock P s) false) ℂ_[P.d]) :
            rename eU.symm (rescale (fun _ ↦ (P.d : ℂ_[P.d])) F) = rescale (fun _ ↦ (P.d : ℂ_[P.d])) (rename eU.symm F) := by
          have hs1 : HasSubst ((fun _ : Row (ramBlock P s) false ↦ (P.d : ℂ_[P.d])) • MvPowerSeries.X) :=
            HasSubst.smul_X _
          have hs2 : HasSubst ((fun _ : (unramWord P s).Mark ↦ (P.d : ℂ_[P.d])) • MvPowerSeries.X) :=
            HasSubst.smul_X _
          have hx : HasSubst (MvPowerSeries.X (R := ℂ_[P.d]) ∘ eU.symm) := HasSubst.X_comp _
          simp only [rename_eq_subst, rescale_eq_subst]
          rw [subst_comp_subst_apply hs1 hx, subst_comp_subst_apply hx hs2]
          congr 1; funext r
          change MvPowerSeries.subst (MvPowerSeries.X (R := ℂ_[P.d]) ∘ eU.symm)
              ((P.d : ℂ_[P.d]) • MvPowerSeries.X (R := ℂ_[P.d]) r) =
            MvPowerSeries.subst ((fun _ : (unramWord P s).Mark ↦ (P.d : ℂ_[P.d])) • MvPowerSeries.X)
              (MvPowerSeries.X (R := ℂ_[P.d]) (eU.symm r))
          rw [subst_smul hx, subst_X hx, subst_X hs2]; rfl
        have hkc_res : MvPowerSeries.killCompl (ramBlockEmb P s false) (rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_dec (eU y).val)) =
            rescale (fun _ ↦ (P.d : ℂ_[P.d])) (restrictBlock P s false T_dec (eU y)) := by
          ext c; rw [MvPowerSeries.coeff_killCompl, coeff_rescale, coeff_rescale, coeff_restrictBlock,
            Finsupp.prod_embDomain]
        rw [hkc_res, hren_res, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply,
          ← hT_unram_coeff]
      have hrhs : rename eU.symm (MvPowerSeries.killCompl (ramBlockEmb P s false)
          ((seriesToCp (Mp (eU y).val)).subst T_dec)) = (seriesToCp (Mp_u y)).subst T_unram := by
        rw [hkc]
        have hmap_ren : seriesToCp (Mp_u y) = rename eU.symm (MvPowerSeries.killCompl (ramBlockEmb P s false)
            (seriesToCp (Mp (eU y).val))) := by
          dsimp only [Mp_u, seriesToCp]; rw [← rename_map]; congr 1
        have hT_u_sub : HasSubst T_unram := hasSubst_of_constantCoeff_zero fun j ↦ by
          rw [← coeff_zero_eq_constantCoeff_apply, hT_unram_coeff, Finsupp.equivMapDomain_zero,
            Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, hT₀]
        have hx : HasSubst (MvPowerSeries.X (R := ℂ_[P.d]) ∘ eU.symm) := HasSubst.X_comp _
        rw [hmap_ren, rename_eq_subst, rename_eq_subst,
          subst_comp_subst_apply hT_sub_false hx, subst_comp_subst_apply hx hT_u_sub]
        congr 1; funext r
        rw [Function.comp_apply, subst_X hT_u_sub, ← rename_eq_subst]
        change rename eU.symm (restrictBlock P s false T_dec r) = T_unram (eU.symm r)
        dsimp only [T_unram]; rw [eU.apply_symm_apply]
      exact hlhs.symm.trans (h1.trans hrhs)
    have hMp_u_split : (seriesToCp (Mp_u y)).rescale t_unram =
        ((P.d : ℂ_[P.d]) * t_unram y) • (MvPowerSeries.X y + seriesToCp (Nl_u y)) := by
      ext d; rw [coeff_rescale, coeff_smul, map_add, show coeff d (seriesToCp (Nl_u y)) = nval_u y d from hNl_u_coe y d]
      by_cases hd2 : d.degree < 2
      · rw [show nval_u y d = 0 from ite_eq_left hd2, add_zero]
        have hdΦ : ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)).degree ≤ 1 := by
          have h1 : (d.equivMapDomain eU).degree = d.degree := by
            rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]; exact Equiv.sum_comp eU.symm (fun r ↦ d r)
          have h2 : ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)).degree = (d.equivMapDomain eU).degree := by
            rw [Finsupp.degree_apply, Finsupp.degree_apply]
            change ((d.equivMapDomain eU).embDomain (ramBlockEmb P s false)).sum (fun _ n ↦ n) =
              (d.equivMapDomain eU).sum (fun _ n ↦ n)
            exact Finsupp.sum_embDomain
          omega
        change (d.prod fun j m ↦ t_unram j ^ m) * ((coeff d (Mp_u y) : valRingCp P.d) : ℂ_[P.d]) = _
        rw [hcoeff_Mp_u, hMp₁ (eU y).val _ hdΦ, Subring.coe_mul, Subring.coe_natCast]
        by_cases hdx : d = Finsupp.single y 1
        · subst hdx; rw [Finsupp.equivMapDomain_single, Finsupp.embDomain_single, coeff_X, coeff_X]
          change ((Finsupp.single y 1).prod fun j m ↦ t_unram j ^ m) *
            ((P.d : ℂ_[P.d]) * ((if (Finsupp.single (eU y).val 1 : P.Φ s →₀ ℕ) = Finsupp.single (eU y).val 1 then (1 : valRingCp P.d) else 0 : valRingCp P.d) : ℂ_[P.d])) =
            (P.d : ℂ_[P.d]) * t_unram y * (if (Finsupp.single y 1 : (unramWord P s).Mark →₀ ℕ) = Finsupp.single y 1 then 1 else 0)
          rw [Finsupp.prod_single_index (h := fun j m ↦ t_unram j ^ m) (pow_zero _), pow_one]
          simp only [↓reduceIte, OneMemClass.coe_one, mul_one]; ring
        · rw [coeff_X, coeff_X, ite_eq_right hdx, ite_eq_right (fun h ↦ hdx (by
            have h1 : d.equivMapDomain eU = (Finsupp.single y 1).equivMapDomain eU :=
              Finsupp.embDomain_injective (ramBlockEmb P s false) (by
                rw [h, Finsupp.equivMapDomain_single, Finsupp.embDomain_single]; rfl)
            ext j; have h2 := congrArg (fun f ↦ f (eU j)) h1
            simpa [Finsupp.equivMapDomain_apply, Finsupp.single_apply, eU.apply_eq_iff_eq] using h2)),
            ZeroMemClass.coe_zero, mul_zero, mul_zero, mul_zero]
      · have hX0 : coeff d (MvPowerSeries.X y : MvPowerSeries _ ℂ_[P.d]) = 0 := by
          rw [coeff_X, ite_eq_right]; intro h; subst h; simp at hd2
        rw [hX0, zero_add]; dsimp only [nval_u]; rw [ite_eq_right hd2]
        change (d.prod fun j m ↦ t_unram j ^ m) * ((coeff d (Mp_u y) : valRingCp P.d) : ℂ_[P.d]) = _
        field_simp [hPd_ne, ht_unram_ne y]
    have hT_u₀ (j : (unramWord P s).Mark) : constantCoeff (T_unram j) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hT_unram_coeff, Finsupp.equivMapDomain_zero, Finsupp.embDomain_zero,
        coeff_zero_eq_constantCoeff_apply, hT₀]
    have hT_u_sc_sub : HasSubst T_unram_sc := hasSubst_of_constantCoeff_zero hT_unram_sc₀
    have hresc_smul (a : (unramWord P s).Mark → ℂ_[P.d]) (c : ℂ_[P.d])
        (f : MvPowerSeries (unramWord P s).Mark ℂ_[P.d]) :
        rescale a (c • f) = c • rescale a f := by ext d; simp [coeff_rescale, mul_left_comm]
    dsimp only [T_unram_sc]
    rw [hresc_smul, rescale_rescale, mul_comm t_unram (fun _ ↦ (P.d : ℂ_[P.d])), ← rescale_rescale,
      hMp_unram_subst, rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT_u₀) (HasSubst.smul_X t_unram)]
    have hsub_t : (fun j ↦ MvPowerSeries.subst (t_unram • MvPowerSeries.X) (T_unram j)) =
        fun j ↦ t_unram j • T_unram_sc j := funext fun j ↦ by
      rw [← rescale_eq_subst]; dsimp only [T_unram_sc]; rw [smul_smul, mul_inv_cancel₀ (ht_unram_ne j), one_smul]
    rw [hsub_t, show (seriesToCp (Mp_u y)).subst (fun j ↦ t_unram j • T_unram_sc j) =
        ((seriesToCp (Mp_u y)).rescale t_unram).subst T_unram_sc by
      rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X t_unram) hT_u_sc_sub]
      congr 1; funext j
      change t_unram j • T_unram_sc j = MvPowerSeries.subst T_unram_sc (t_unram j • (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d]))
      rw [subst_smul hT_u_sc_sub, subst_X hT_u_sc_sub],
      hMp_u_split, subst_smul hT_u_sc_sub, ← coe_substAlgHom hT_u_sc_sub, map_add, coe_substAlgHom hT_u_sc_sub,
      subst_X hT_u_sc_sub, smul_smul]
    have hcancel : (t_unram y)⁻¹ * ((P.d : ℂ_[P.d]) * t_unram y) = (P.d : ℂ_[P.d]) := by field_simp [ht_unram_ne y]
    rw [hcancel]
  have hT_unram_int := norm_coeff_le_one_of_functionalEquation Nl_u hNl_u_low T_unram_sc hT_unram_sc₀
    (fun y d hd ↦ by
      rw [hT_unram_sc₁ y d hd, coeff_X]; split_ifs
      · exact norm_one.le
      · rw [norm_zero]; exact zero_le_one) hT_unram_sc_fe
  let Y_unram (y : (unramWord P s).Mark) : MvPowerSeries (unramWord P s).Mark (valRingCp P.d) :=
    fun d ↦ ⟨coeff d (T_unram_sc y), hT_unram_int y d⟩
  have hY_unram_coe (y : (unramWord P s).Mark) : seriesToCp (Y_unram y) = T_unram_sc y := by ext d; rfl
  -- ====== PART 3: COMBINE INTO UNIFIED `t : P.Φ s → ℂ_[P.d]` ======
  let t (τ : P.Φ s) : ℂ_[P.d] :=
    if h : ramBlock P s τ = true then t_ram ⟨τ, h⟩
    else t_unram (eU.symm ⟨τ, Bool.eq_false_iff.2 h⟩)
  have ht_ram_eq (r : Row (ramBlock P s) true) : t r.val = t_ram r := by
    dsimp only [t]; rw [dite_eq_left r.property]
  have ht_unram_eq (y : (unramWord P s).Mark) : t (eU y).val = t_unram y := by
    have hfalse : ¬ramBlock P s (eU y).val = true := by rw [(eU y).property]; decide
    dsimp only [t]; rw [dite_eq_right hfalse]
    congr 1; apply eU.injective; rw [eU.apply_symm_apply]
  have ht_norm_all (τ : P.Φ s) :
      ‖t τ‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)) := by
    by_cases h : ramBlock P s τ = true
    · rw [ht_ram_eq ⟨τ, h⟩, ht_ram_norm]
      have hram : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by simpa [ramBlock] using h
      rw [AuxPrimeRamified.radius_eq_of_ram P s hram]
    · have hfalse : ramBlock P s τ = false := Bool.eq_false_iff.2 h
      let y := eU.symm ⟨τ, hfalse⟩
      have hy_val : (eU y).val = τ := congrArg Subtype.val (eU.apply_symm_apply _)
      rw [← hy_val, ht_unram_eq y, ht_unram_norm y]
  have hT_dec_int (τ : P.Φ s) : (T_dec τ).rescale t ∈ seriesToCp.range := by
    rw [mem_range_seriesToCp_iff]; intro d; rw [coeff_rescale]
    by_cases hd0 : coeff d (T_dec τ) = 0
    · rw [hd0, mul_zero, norm_zero]; exact zero_le_one
    · by_cases h : ramBlock P s τ = true
      · let r : Row (ramBlock P s) true := ⟨τ, h⟩
        let dR : Row (ramBlock P s) true →₀ ℕ :=
          Finsupp.onFinset Finset.univ (fun q ↦ d q.val) (fun _ _ ↦ Finset.mem_univ _)
        have hdR : dR.embDomain (ramBlockEmb P s true) = d := by
          ext σ; by_cases hσ : σ ∈ Set.range (ramBlockEmb P s true)
          · obtain ⟨q, rfl⟩ := hσ; rw [Finsupp.embDomain_apply_self]; simp [dR, ramBlockEmb]
          · rw [Finsupp.embDomain_of_notMem_range _ _ _ hσ]
            by_contra hne; exact hσ ⟨⟨σ, hT_supp true r d hd0 σ (Finsupp.mem_support_iff.2 (Ne.symm hne))⟩, rfl⟩
        have hEq := congrArg (coeff dR) (hT_ram_rescale r)
        rw [coeff_rescale, coeff_smul, coeff_restrictBlock, hdR] at hEq
        have hprod : d.prod (fun σ m ↦ t σ ^ m) = dR.prod (fun q m ↦ t_ram q ^ m) := by
          rw [← hdR, Finsupp.prod_embDomain]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          change t q.val ^ dR q = t_ram q ^ dR q; rw [ht_ram_eq q]
        rw [hprod, hEq, norm_mul]
        have htr_le1 : ‖t_ram r‖ ≤ 1 := by
          rw [ht_ram_norm r]
          exact Real.rpow_le_one_of_one_le_of_nonpos hP1.le (neg_nonpos.2 (by positivity))
        exact (mul_le_of_le_one_left (norm_nonneg _) htr_le1).trans (coeff dR (Y_ram r)).property
      · have hfalse : ramBlock P s τ = false := Bool.eq_false_iff.2 h
        let r : Row (ramBlock P s) false := ⟨τ, hfalse⟩
        let y := eU.symm r
        have hy_val : (eU y).val = τ := congrArg Subtype.val (eU.apply_symm_apply _)
        let dU : (unramWord P s).Mark →₀ ℕ :=
          Finsupp.onFinset Finset.univ (fun j ↦ d (eU j).val) (fun _ _ ↦ Finset.mem_univ _)
        have hdU : (dU.equivMapDomain eU).embDomain (ramBlockEmb P s false) = d := by
          ext σ; by_cases hσ : σ ∈ Set.range (ramBlockEmb P s false)
          · obtain ⟨q, rfl⟩ := hσ
            rw [Finsupp.embDomain_apply_self, Finsupp.equivMapDomain_apply]
            simp [dU, ramBlockEmb, eU.apply_symm_apply]
          · rw [Finsupp.embDomain_of_notMem_range _ _ _ hσ]
            by_contra hne; exact hσ ⟨⟨σ, hT_supp false r d hd0 σ (Finsupp.mem_support_iff.2 (Ne.symm hne))⟩, rfl⟩
        have hT_u_res : (T_unram y).rescale t_unram = t_unram y • seriesToCp (Y_unram y) := by
          rw [hY_unram_coe y]; dsimp only [T_unram_sc]; rw [smul_smul, mul_inv_cancel₀ (ht_unram_ne y), one_smul]
        have hEq := congrArg (coeff dU) hT_u_res
        rw [coeff_rescale, coeff_smul, hT_unram_coeff, hdU, hy_val] at hEq
        have hprod : d.prod (fun σ m ↦ t σ ^ m) = dU.prod (fun j m ↦ t_unram j ^ m) := by
          rw [← hdU, Finsupp.prod_embDomain]
          change (dU.equivMapDomain eU).prod (fun q m ↦ t q.val ^ m) = _
          have h1 := Finsupp.prod_equivMapDomain eU dU (fun q m ↦ t q.val ^ m)
          rw [h1]; refine Finset.prod_congr rfl fun j _ ↦ ?_
          change t (eU j).val ^ dU j = t_unram j ^ dU j; rw [ht_unram_eq j]
        rw [hprod, hEq, norm_mul]
        have htu_le1 : ‖t_unram y‖ ≤ 1 := by
          rw [ht_unram_norm y]
          exact Real.rpow_le_one_of_one_le_of_nonpos hP1.le (neg_nonpos.2 (by positivity))
        exact (mul_le_of_le_one_left (norm_nonneg _) htu_le1).trans (coeff dU (Y_unram y)).property
  refine ⟨t, Y_ram, ϖ_u, cc_u, Nl_u, N'_u, Y_unram, ht_norm_all, hT_dec_int,
    hY_ram0, hY_ram1, fun r ↦ ?_, hY_ram_frob, hY_ram_equiv,
    hϖ_u_norm, hcc_u_unit, ht_unram_eq, hN'_u_low, fun _ ↦ rfl, hNl_u_eq,
    fun y ↦ Subtype.ext (hT_unram_sc₀ y), fun y d hd ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · simpa only [ht_ram_eq] using hT_ram_rescale r
  · apply Subtype.ext
    change coeff d (T_unram_sc y) = ((coeff d (MvPowerSeries.X y : MvPowerSeries _ (valRingCp P.d)) : valRingCp P.d) : ℂ_[P.d])
    rw [hT_unram_sc₁ y d hd]; by_cases hdx : d = Finsupp.single y 1 <;> simp [coeff_X, hdx]
  · simp_rw [ht_unram_eq, hY_unram_coe]
    dsimp only [T_unram_sc]; rw [smul_smul, mul_inv_cancel₀ (ht_unram_ne y), one_smul]
  · simp_rw [hY_unram_coe]; exact hT_unram_sc_fe y

end CartierCharts

end ERH.AuxPrimeCartierBlocks
