import Conjectures.EdgePublic.FerroLabelledMixingWindow.GridFourier

namespace FerroPermCmp

open Finset BigOperators

section LowSpectralMultiplicity

noncomputable def LowSpectralSubspace (l k : ℕ) (lam : ℝ) : Submodule ℝ (ESpace (OmegaK l k)) :=
  let hB := BkSpace_torusGen_inv l k
  let TB : BkSpace l k →ₗ[ℝ] BkSpace l k := (torusGen l (omegaAct l k)).restrict fun x hx => hB x hx
  have hTB : TB.IsSymmetric := fun x y => torusGen_isSymmetric l (omegaAct l k) x.1 y.1
  Submodule.span ℝ { v : ESpace (OmegaK l k) |
    ∃ i : Fin (Module.finrank ℝ (BkSpace l k)),
      hTB.eigenvalues rfl i ≤ lam ∧ v = (hTB.eigenvectorBasis rfl i : BkSpace l k).1 }

lemma lowSpectralSubspace_mem_BkSpace (l k : ℕ) (lam : ℝ) {f : ESpace (OmegaK l k)}
    (hf : f ∈ LowSpectralSubspace l k lam) : f ∈ BkSpace l k := by
  unfold LowSpectralSubspace at hf
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
    (fun c _ _ hx => Submodule.smul_mem _ c hx) hf
  rintro v ⟨i, _, rfl⟩
  exact ((_ : OrthonormalBasis _ ℝ (BkSpace l k)) i).2

lemma lowSpectralSubspace_energy_le (l k : ℕ) (lam : ℝ) {f : ESpace (OmegaK l k)}
    (hf : f ∈ LowSpectralSubspace l k lam) :
    inner ℝ f (torusGen l (omegaAct l k) f) ≤ lam * ‖f‖ ^ 2 := by
  have hB := BkSpace_torusGen_inv l k
  let TB : BkSpace l k →ₗ[ℝ] BkSpace l k := (torusGen l (omegaAct l k)).restrict fun x hx => hB x hx
  have hTB : TB.IsSymmetric := fun x y => torusGen_isSymmetric l (omegaAct l k) x.1 y.1
  let bB := hTB.eigenvectorBasis rfl
  let μB := hTB.eigenvalues rfl
  have hfB : f ∈ BkSpace l k := lowSpectralSubspace_mem_BkSpace l k lam hf
  let fB : BkSpace l k := ⟨f, hfB⟩
  have hcoef0 : ∀ i, lam < μB i → inner ℝ (bB i) fB = 0 := by
    intro i hi
    change inner ℝ ((bB i : BkSpace l k) : ESpace (OmegaK l k)) f = 0
    unfold LowSpectralSubspace at hf
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) hf
    rintro v ⟨j, hj_le, rfl⟩
    have hne : i ≠ j := fun h => by subst h; linarith
    change inner ℝ (bB i) (bB j) = 0
    exact bB.orthonormal.2 hne
  have hnorm : ‖f‖ ^ 2 = ∑ i, (inner ℝ (bB i) fB) ^ 2 := by
    change ‖fB‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    have h1 : inner ℝ fB fB = inner ℝ (∑ i, inner ℝ (bB i) fB • bB i) fB := by rw [bB.sum_repr' fB]
    rw [h1, sum_inner]
    apply Finset.sum_congr rfl; intro i _
    have hL := real_inner_smul_left (bB i) fB (inner ℝ (bB i) fB)
    rw [hL]; ring
  have hener : inner ℝ f (torusGen l (omegaAct l k) f) = ∑ i, μB i * (inner ℝ (bB i) fB) ^ 2 := by
    change inner ℝ fB (TB fB) = _
    have hTf : TB fB = ∑ i, (μB i * inner ℝ (bB i) fB) • bB i := by
      conv_lhs => rw [← bB.sum_repr' fB]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul]
      have hbi : TB (bB i) = μB i • bB i := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using hTB.apply_eigenvectorBasis rfl i
      rw [hbi, smul_smul, mul_comm]
    rw [hTf, inner_sum]
    apply Finset.sum_congr rfl; intro i _
    have hR := real_inner_smul_right fB (bB i) (μB i * inner ℝ (bB i) fB)
    rw [hR, real_inner_comm fB (bB i)]; ring
  rw [hener, hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  by_cases hi : μB i ≤ lam
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · push Not at hi
    rw [hcoef0 i hi, zero_pow (by norm_num), mul_zero, mul_zero]

noncomputable def realMode1 (l : ℕ) (a : Fin 6) (u : Torus l) : ℝ :=
  if h : a.1 < 3 then Real.cos (2 * Real.pi * ((u ⟨a.1, h⟩).val : ℝ) / ((l : ℝ) + 3))
  else Real.sin (2 * Real.pi * ((u ⟨a.1 - 3, by omega⟩).val : ℝ) / ((l : ℝ) + 3))

noncomputable def prodRealMode (l k : ℕ) (b : Fin k → Fin 6) (z : Grid l k) : ℝ :=
  ∏ j : Fin k, realMode1 l (b j) (z j)

private lemma sixMode_gridHat_zero (l k : ℕ) {g : Grid l k → ℝ}
    (h0 : ∀ b : Fin k → Fin 6, ∑ z : Grid l k, g z * prodRealMode l k b z = 0)
    {m : Grid l k} (hm : ∀ j : Fin k, torusDist l (m j) 0 = 1) :
    gridHat l k g m = 0 := by
  have hcoord : ∀ j : Fin k, ∃ (d : Fin 3) (s : ℝ),
      (s = 1 ∨ s = -1) ∧
      ∀ u : Torus l,
        starRingEnd ℂ (∏ i : Fin 3, zmodChar (l + 3) (m j i) (u i)) =
          ((realMode1 l ⟨d.1, by omega⟩ u : ℂ) + (s : ℂ) * Complex.I * (realMode1 l ⟨d.1 + 3, by omega⟩ u : ℂ)) := by
    intro j
    have hm1 : ∑ i : Fin 3, zmodDist (l + 3) (m j i) 0 = 1 := hm j
    have hex : ∃ d : Fin 3, zmodDist (l + 3) (m j d) 0 = 1 ∧
        ∀ i : Fin 3, i ≠ d → m j i = 0 := by
      have hne0 : ∃ d : Fin 3, zmodDist (l + 3) (m j d) 0 ≠ 0 := by
        by_contra h; push Not at h
        have hsum0 : ∑ i : Fin 3, zmodDist (l + 3) (m j i) 0 = 0 := Finset.sum_eq_zero fun i _ => h i
        omega
      obtain ⟨d, hd⟩ := hne0
      have hle : zmodDist (l + 3) (m j d) 0 ≤ 1 := by
        rw [← hm1]
        exact Finset.single_le_sum (f := fun i : Fin 3 => zmodDist (l + 3) (m j i) 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
      have hd1 : zmodDist (l + 3) (m j d) 0 = 1 := by omega
      refine ⟨d, hd1, fun i hi => ?_⟩
      have hsum_er : ∑ i' ∈ Finset.univ.erase d, zmodDist (l + 3) (m j i') 0 = 0 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i' : Fin 3 => zmodDist (l + 3) (m j i') 0) (Finset.mem_univ d)
        rw [hm1, hd1] at h1; omega
      have hi0 : zmodDist (l + 3) (m j i) 0 = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum_er) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
      exact (zmodDist_eq_zero_iff (l + 3) (m j i) 0).mp hi0
    obtain ⟨d, hd1, hrest⟩ := hex
    have hcase : m j d = 1 ∨ m j d = -1 := by
      unfold zmodDist at hd1; simp only [zero_sub, sub_zero] at hd1
      rcases min_cases (-(m j d)).val (m j d).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · right
        have h1 : (-(m j d)).val = 1 := by omega
        have hcast : ((-(m j d)).val : ZMod (l + 3)) = -(m j d) := ZMod.natCast_zmod_val _
        rw [h1, Nat.cast_one] at hcast
        exact neg_eq_iff_eq_neg.mp hcast.symm
      · left
        have h1 : (m j d).val = 1 := by omega
        have hcast : ((m j d).val : ZMod (l + 3)) = m j d := ZMod.natCast_zmod_val _
        rw [h1, Nat.cast_one] at hcast
        exact hcast.symm
    rcases hcase with h1 | h1
    · refine ⟨d, -1, Or.inr rfl, fun u => ?_⟩
      rw [Finset.prod_eq_single d]
      · rw [h1]
        unfold zmodChar
        rw [← Complex.exp_conj]
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        have hv1 : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one'' (by omega)
        rw [hv1]
        set θ : ℝ := 2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3)
        have harg : 2 * ↑Real.pi * (-Complex.I) * ((((1 : ℕ) : ℝ) : ℂ) * (((u d).val : ℝ) : ℂ)) / (((l + 3 : ℕ) : ℝ) : ℂ) =
            ((-θ : ℝ) : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg, realMode1, d.2, ↓reduceDIte,
          show ¬ d.1 + 3 < 3 by omega, show d.1 + 3 - 3 = d.1 by omega, Fin.eta]
        dsimp only [θ]; push_cast; ring
      · intro i _ hi; rw [hrest i hi, zmodChar_zero_left]
      · intro h; exact absurd (Finset.mem_univ d) h
    · refine ⟨d, 1, Or.inl rfl, fun u => ?_⟩
      rw [Finset.prod_eq_single d]
      · rw [h1, zmodChar_conj_eq_neg, neg_neg]
        unfold zmodChar
        have hv1 : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one'' (by omega)
        rw [hv1]
        set θ : ℝ := 2 * Real.pi * ((u d).val : ℝ) / ((l : ℝ) + 3)
        have harg : 2 * ↑Real.pi * Complex.I * ((((1 : ℕ) : ℝ) : ℂ) * (((u d).val : ℝ) : ℂ)) / (((l + 3 : ℕ) : ℝ) : ℂ) =
            (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [realMode1, d.2, ↓reduceDIte, show ¬ d.1 + 3 < 3 by omega,
          show d.1 + 3 - 3 = d.1 by omega, Fin.eta]
        dsimp only [θ]; push_cast; ring
      · intro i _ hi; rw [hrest i hi, zmodChar_zero_left]
      · intro h; exact absurd (Finset.mem_univ d) h
  choose d s _ hrep using hcoord
  have hprod_exp : ∀ z : Grid l k,
      starRingEnd ℂ (gridChar l k m z) =
        ∑ mask : Fin k → Bool,
          (∏ j : Fin k, if mask j then (s j : ℂ) * Complex.I else (1 : ℂ)) *
            (prodRealMode l k (fun j => if mask j then ⟨(d j).1 + 3, by omega⟩ else ⟨(d j).1, by omega⟩) z : ℂ) := by
    intro z
    unfold gridChar
    rw [map_prod]
    simp_rw [hrep]
    have hbin : ∀ j : Fin k,
        (realMode1 l ⟨(d j).1, by omega⟩ (z j) : ℂ) + (s j : ℂ) * Complex.I * (realMode1 l ⟨(d j).1 + 3, by omega⟩ (z j) : ℂ) =
        ∑ b : Bool, (if b then (s j : ℂ) * Complex.I else 1) *
          (realMode1 l (if b then ⟨(d j).1 + 3, by omega⟩ else ⟨(d j).1, by omega⟩) (z j) : ℂ) := by
      intro j; rw [Fintype.sum_bool]; simp; ring
    simp_rw [hbin]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro mask _
    unfold prodRealMode
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  unfold gridHat
  simp_rw [hprod_exp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro mask _
  have hpull : ∑ z : Grid l k, (g z : ℂ) *
      ((∏ j : Fin k, if mask j then (s j : ℂ) * Complex.I else 1) *
        (prodRealMode l k (fun j => if mask j then ⟨(d j).1 + 3, by omega⟩ else ⟨(d j).1, by omega⟩) z : ℂ)) =
      (∏ j : Fin k, if mask j then (s j : ℂ) * Complex.I else 1) *
        ((∑ z : Grid l k, g z *
          prodRealMode l k (fun j => if mask j then ⟨(d j).1 + 3, by omega⟩ else ⟨(d j).1, by omega⟩) z : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; push_cast; ring
  rw [hpull, h0 _, Complex.ofReal_zero, mul_zero]

private lemma zeroMode_gridHat_bound (l k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ l + 3)
    {f : ESpace (OmegaK l k)} (hf : f ∈ BkSpace l k) (hf_norm : ‖f‖ = 1)
    {m : Grid l k} (hm0 : ∃ j : Fin k, m j = 0) :
    ‖gridHat l k (extStar l k hk f) m‖ ^ 2 ≤
      ((k ^ 2 * 27 * ((l + 3) ^ 3) ^ (k - 1) : ℕ) : ℝ) * ((k : ℝ) ^ k) := by
  obtain ⟨j0, hj0⟩ := hm0
  let N : ℕ := (l + 3) ^ 3
  let S_inj : Finset (Grid l k) := Finset.univ.filter fun z : Grid l k => Function.Injective z
  have hchar_indep : ∀ z₁ z₂ : Grid l k, (∀ i : Fin k, i ≠ j0 → z₁ i = z₂ i) →
      gridChar l k m z₁ = gridChar l k m z₂ := by
    intro z₁ z₂ hagree
    unfold gridChar
    apply Finset.prod_congr rfl; intro i _
    by_cases hi : i = j0
    · subst hi; simp [hj0, zmodChar_zero_left]
    · rw [hagree i hi]
  have hinj_zero : ∑ z ∈ S_inj, (extStar l k hk f z : ℂ) * starRingEnd ℂ (gridChar l k m z) = 0 := by
    let ψ_re : ESpace (OmegaK l k) := toE fun ω => (starRingEnd ℂ (gridChar l k m ω.1)).re
    let ψ_im : ESpace (OmegaK l k) := toE fun ω => (starRingEnd ℂ (gridChar l k m ω.1)).im
    have hre_mem : ψ_re ∈ MissingCoord l k := by
      apply Submodule.subset_span
      refine ⟨j0, fun y₁ y₂ hagree => ?_⟩
      dsimp only [ψ_re, toE, WithLp.ofLp_toLp]
      rw [hchar_indep y₁.1 y₂.1 hagree]
    have him_mem : ψ_im ∈ MissingCoord l k := by
      apply Submodule.subset_span
      refine ⟨j0, fun y₁ y₂ hagree => ?_⟩
      dsimp only [ψ_im, toE, WithLp.ofLp_toLp]
      rw [hchar_indep y₁.1 y₂.1 hagree]
    have hre0 : inner ℝ ψ_re f = 0 := Submodule.inner_right_of_mem_orthogonal hre_mem hf
    have him0 : inner ℝ ψ_im f = 0 := Submodule.inner_right_of_mem_orthogonal him_mem hf
    have hbij : ∑ z ∈ S_inj, (extStar l k hk f z : ℂ) * starRingEnd ℂ (gridChar l k m z) =
        ∑ ω : OmegaK l k, (f.ofLp ω : ℂ) * starRingEnd ℂ (gridChar l k m ω.1) := by
      symm
      refine Finset.sum_bij (fun ω _ => ω.1) (fun ω _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2⟩)
        (fun ω₁ _ ω₂ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
        (fun ω _ => by
          unfold extStar
          have hres : resolveGrid l k hk ω.1 = ω := Subtype.ext (resolveGrid_of_injective l k hk ω.2)
          rw [hres])
    rw [hbij]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re]
      rw [inner_eq_sum] at hre0
      rw [← hre0]
      apply Finset.sum_congr rfl; intro ω _
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ψ_re, toE, WithLp.ofLp_toLp]
      ring
    · rw [Complex.im_sum, Complex.zero_im]
      rw [inner_eq_sum] at him0
      rw [← him0]
      apply Finset.sum_congr rfl; intro ω _
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        ψ_im, toE, WithLp.ofLp_toLp]
      ring
  have hsplit : gridHat l k (extStar l k hk f) m =
      ∑ z ∈ Finset.univ \ S_inj, (extStar l k hk f z : ℂ) * starRingEnd ℂ (gridChar l k m z) := by
    unfold gridHat
    have hdisj : Disjoint S_inj (Finset.univ \ S_inj) := Finset.disjoint_sdiff
    have hunion : S_inj ∪ (Finset.univ \ S_inj) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, hinj_zero, zero_add]
  rw [hsplit]
  have hnorm_le : ‖∑ z ∈ Finset.univ \ S_inj, (extStar l k hk f z : ℂ) * starRingEnd ℂ (gridChar l k m z)‖ ≤
      ∑ z ∈ Finset.univ \ S_inj, |extStar l k hk f z| := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro z _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, gridChar_norm, mul_one]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ \ S_inj)
    (f := fun z : Grid l k => |extStar l k hk f z|)
  have hsub_sep : Finset.univ \ S_inj ⊆ Finset.univ \ SepGrid l k := by
    intro z hz
    rw [Finset.mem_sdiff] at hz ⊢
    refine ⟨Finset.mem_univ _, fun hsep => hz.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩)⟩
    by_contra hne
    have h2 := (Finset.mem_filter.mp hsep).2 i j hne
    rw [hij, torusDist_self] at h2; omega
  have hcard_le : ((Finset.univ \ S_inj).card : ℝ) ≤ ((k ^ 2 * 27 * N ^ (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_sep).trans (card_compl_SepGrid_le l k hk1)
  have hsum_sq_le : ∑ z ∈ Finset.univ \ S_inj, |extStar l k hk f z| ^ 2 ≤ ((k : ℝ) ^ k) := by
    have h1 : ∑ z ∈ Finset.univ \ S_inj, |extStar l k hk f z| ^ 2 ≤ ∑ z : Grid l k, (extStar l k hk f z) ^ 2 := by
      simp_rw [sq_abs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h2 := extStar_norm_sq_le l k hk f
    rw [hf_norm, one_pow, mul_one] at h2
    exact h1.trans h2
  calc ‖∑ z ∈ Finset.univ \ S_inj, (extStar l k hk f z : ℂ) * starRingEnd ℂ (gridChar l k m z)‖ ^ 2
      ≤ (∑ z ∈ Finset.univ \ S_inj, |extStar l k hk f z|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ ((Finset.univ \ S_inj).card : ℝ) * ∑ z ∈ Finset.univ \ S_inj, |extStar l k hk f z| ^ 2 := hcs
    _ ≤ ((k ^ 2 * 27 * N ^ (k - 1) : ℕ) : ℝ) * ((k : ℝ) ^ k) :=
        mul_le_mul hcard_le hsum_sq_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private noncomputable def lowBoxSet (l k M : ℕ) : Finset (Grid l k) :=
  Finset.univ.filter fun m : Grid l k => ∀ j : Fin k, torusDist l (m j) 0 ≤ M

private noncomputable def goodLowSet (l k M : ℕ) : Finset (Grid l k) :=
  (lowBoxSet l k M).filter fun m : Grid l k => ∀ j : Fin k, m j ≠ 0

private noncomputable def truncGood (l k M : ℕ) (fStar : Grid l k → ℝ) (z : Grid l k) : ℝ :=
  ((1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) *
    ∑ m ∈ goodLowSet l k M, gridHat l k fStar m * gridChar l k m z).re

private lemma goodLowSet_sym (l k M : ℕ) (m : Grid l k) :
    m ∈ goodLowSet l k M ↔ (fun j d => -(m j d)) ∈ goodLowSet l k M := by
  have hneg_dist : ∀ u : Torus l, torusDist l (fun d => -(u d)) 0 = torusDist l u 0 := by
    intro u; unfold torusDist zmodDist
    apply Finset.sum_congr rfl; intro d _
    simp only [Pi.zero_apply, zero_sub, sub_zero, neg_neg, min_comm]
  have hneg_ne : ∀ u : Torus l, (fun d => -(u d)) ≠ 0 ↔ u ≠ 0 := fun u => by
    constructor
    · intro h hu; apply h; funext d; simp [hu]
    · intro h hu; apply h; funext d; have := congr_fun hu d; simpa using this
  simp only [goodLowSet, lowBoxSet, Finset.mem_filter, Finset.mem_univ, true_and, hneg_dist, hneg_ne]

private lemma truncGood_complex (l k M : ℕ) (fStar : Grid l k → ℝ) (z : Grid l k) :
    (truncGood l k M fStar z : ℂ) =
      (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) *
        ∑ m ∈ goodLowSet l k M, gridHat l k fStar m * gridChar l k m z := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · simp only [Complex.ofReal_im]
    symm
    have hconj : starRingEnd ℂ ((1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) *
          ∑ m ∈ goodLowSet l k M, gridHat l k fStar m * gridChar l k m z) =
        (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) *
          ∑ m ∈ goodLowSet l k M, gridHat l k fStar m * gridChar l k m z := by
      simp only [map_mul, map_div₀, map_one, map_pow, map_natCast, map_sum]
      congr 1
      refine Finset.sum_bij (fun m _ => fun j d => -(m j d))
        (fun m hm => (goodLowSet_sym l k M m).mp hm)
        (fun m₁ _ m₂ _ h => by funext j d; have := congr_fun (congr_fun h j) d; simpa using this)
        (fun m hm => ⟨fun j d => -(m j d), (goodLowSet_sym l k M m).mp hm, by funext j d; simp⟩)
        (fun m _ => by rw [← gridHat_neg, gridChar_conj_eq_neg])
    have him := congr_arg Complex.im hconj
    simp only [Complex.conj_im] at him
    linarith only [him]

private lemma truncGood_hat (l k M : ℕ) (fStar : Grid l k → ℝ) (m : Grid l k) :
    gridHat l k (truncGood l k M fStar) m =
      if m ∈ goodLowSet l k M then gridHat l k fStar m else 0 := by
  unfold gridHat
  simp_rw [truncGood_complex, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hN_ne : ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k) ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (by positivity))
  have hstep : ∀ m' ∈ goodLowSet l k M,
      ∑ z : Grid l k, (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) * (gridHat l k fStar m' * gridChar l k m' z) *
        starRingEnd ℂ (gridChar l k m z) =
      if m' = m then gridHat l k fStar m' else 0 := by
    intro m' _
    have hpull : ∑ z : Grid l k, (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) * (gridHat l k fStar m' * gridChar l k m' z) *
          starRingEnd ℂ (gridChar l k m z) =
        (1 / ((((l + 3) ^ 3 : ℕ) : ℂ) ^ k)) * gridHat l k fStar m' *
          ∑ z : Grid l k, gridChar l k m' z * starRingEnd ℂ (gridChar l k m z) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    rw [hpull, gridChar_orth]
    split_ifs with heq
    · field_simp [hN_ne]
    · simp
  rw [Finset.sum_congr rfl hstep]
  by_cases hm : m ∈ goodLowSet l k M
  · rw [ite_eq_left_iff.mpr fun h => absurd hm h, Finset.sum_eq_single m]
    · simp only [ite_true]; rfl
    · intro m' _ hne; simp [hne]
    · intro h; exact absurd hm h
  · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
    apply Finset.sum_eq_zero; intro m' hm'
    have hne : m' ≠ m := fun h => hm (h ▸ hm')
    simp [hne]

private lemma low_spectral_mass_bounds {l k M : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ l + 3)
    (hM_sq : 300 * extConst k * ((k : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ 2)
    (hN_zero : 20 * ((k : ℝ) + 1) * (((((2 * M + 1) ^ 3) ^ k : ℕ) : ℝ) * ((k ^ 2 * 27 : ℕ) : ℝ) * ((k : ℝ) ^ k)) < (((l + 3) ^ 3 : ℕ) : ℝ))
    {f : ESpace (OmegaK l k)} (hfB : f ∈ BkSpace l k) (hf_norm : ‖f‖ = 1)
    (hf_ener : inner ℝ f (torusGen l (omegaAct l k) f) ≤ ((k : ℝ) + 1 / 2) * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))) :
    let N : ℕ := (l + 3) ^ 3
    let fStar : Grid l k → ℝ := extStar l k hk_le f
    let BoxCard : ℝ := (((2 * M + 1) ^ 3) ^ k : ℕ)
    ((lowBoxSet l k M).card : ℝ) ≤ BoxCard ∧
    (1 / ((N : ℝ) ^ k)) * ∑ m ∈ Finset.univ \ lowBoxSet l k M, ‖gridHat l k fStar m‖ ^ 2 ≤ 1 / (20 * ((k : ℝ) + 1)) ∧
    (1 / ((N : ℝ) ^ k)) * ∑ m ∈ lowBoxSet l k M \ goodLowSet l k M, ‖gridHat l k fStar m‖ ^ 2 ≤ 1 / (20 * ((k : ℝ) + 1)) := by
  intro N fStar BoxCard
  let R : ℝ := (l : ℝ) + 3
  let gap : ℝ := 1 - Real.cos (2 * Real.pi / R)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    by_contra h0; push Not at h0
    have hM0 : (M : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg M)
    rw [hM0, zero_pow (by norm_num)] at hM_sq
    have := extConst_pos k
    have : (0 : ℝ) < 300 * extConst k * ((k : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    have h1 : 0 < 2 * Real.pi / R := div_pos Real.two_pi_pos hR_pos
    have h2 : 2 * Real.pi / R ≤ Real.pi := by
      rw [div_le_iff₀ hR_pos]
      have hR3 : (3 : ℝ) ≤ R := by dsimp [R]; linarith
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2⟩ h1
    rw [Real.cos_zero] at hcos; linarith
  have hgap_le : gap ≤ 20 / R ^ 2 := by
    have h1 := one_sub_cos_le_half_sq (2 * Real.pi / R)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h2 : (2 * Real.pi / R) ^ 2 / 2 = 2 * Real.pi ^ 2 / R ^ 2 := by field_simp
    have h3 : 2 * Real.pi ^ 2 ≤ 20 := by nlinarith [Real.pi_pos]
    have h4 : 2 * Real.pi ^ 2 / R ^ 2 ≤ 20 / R ^ 2 := div_le_div_of_nonneg_right h3 (sq_nonneg R)
    dsimp only [gap]; linarith
  have hfStar_free_le : freeEnergy l k fStar ≤ extConst k * ((k : ℝ) + 1) * gap := by
    have h1 := extStar_freeEnergy_le l k hk_le f
    have h2 : inner ℝ f (torusGen l (omegaAct l k) f) ≤ ((k : ℝ) + 1) * gap := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (extConst_pos k).le
    linarith
  let LowBox : Finset (Grid l k) := lowBoxSet l k M
  let GoodLow : Finset (Grid l k) := goodLowSet l k M
  have hLowBox_card : (LowBox.card : ℝ) ≤ BoxCard := by
    have hsub : LowBox ⊆ Fintype.piFinset fun _ : Fin k =>
        Finset.univ.filter fun u : Torus l => torusDist l u 0 ≤ M := fun m hm =>
      Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2 j⟩
    have hnat : LowBox.card ≤ ((2 * M + 1) ^ 3) ^ k := by
      calc LowBox.card
          ≤ (Fintype.piFinset fun _ : Fin k => Finset.univ.filter fun u : Torus l => torusDist l u 0 ≤ M).card :=
            Finset.card_le_card hsub
        _ = ∏ _j : Fin k, (Finset.univ.filter fun u : Torus l => torusDist l u 0 ≤ M).card := by
            rw [Fintype.card_piFinset]
        _ ≤ ∏ _j : Fin k, (2 * M + 1) ^ 3 :=
            Finset.prod_le_prod fun _ _ => card_torusBall_le l M 0
        _ = ((2 * M + 1) ^ 3) ^ k := by simp
    dsimp only [BoxCard]
    exact_mod_cast hnat
  have hhigh_mass : (1 / ((N : ℝ) ^ k)) * ∑ m ∈ Finset.univ \ LowBox, ‖gridHat l k fStar m‖ ^ 2 ≤
      1 / (20 * ((k : ℝ) + 1)) := by
    have hterm : ∀ m ∈ Finset.univ \ LowBox,
        8 / (3 * R ^ 2) * (M : ℝ) ^ 2 * ‖gridHat l k fStar m‖ ^ 2 ≤
          freeEig l k m * ‖gridHat l k fStar m‖ ^ 2 := by
      intro m hm
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hnot : ¬ ∀ j : Fin k, torusDist l (m j) 0 ≤ M := by
        have := (Finset.mem_sdiff.mp hm).2; simpa [LowBox, lowBoxSet] using this
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      have hsingle : ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / R)) ≤ freeEig l k m :=
        Finset.single_le_sum (f := fun r : Fin k => ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((m r d).val : ℝ) / R)))
          (fun r _ => Finset.sum_nonneg fun d _ => by linarith [Real.cos_le_one (2 * Real.pi * ((m r d).val : ℝ) / R)])
          (Finset.mem_univ j)
      have hdist := freeEig_coord_ge_dist_sq l (m j)
      have hMle : (M : ℝ) ^ 2 ≤ (torusDist l (m j) 0 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hj.le) 2
      have h1 : 8 / (3 * R ^ 2) * (M : ℝ) ^ 2 ≤ 8 / (3 * R ^ 2) * (torusDist l (m j) 0 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hMle (by positivity)
      exact h1.trans (hdist.trans hsingle)
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hsum2 : ∑ m ∈ Finset.univ \ LowBox, freeEig l k m * ‖gridHat l k fStar m‖ ^ 2 ≤
        ∑ m : Grid l k, freeEig l k m * ‖gridHat l k fStar m‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ =>
        mul_nonneg (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun d _ => by
          linarith [Real.cos_le_one (2 * Real.pi * ((m r d).val : ℝ) / ((l : ℝ) + 3))]) (sq_nonneg _)
    have hE := grid_freeEnergy_fourier l k fStar
    have hmul : 8 / (3 * R ^ 2) * (M : ℝ) ^ 2 *
        ((1 / ((N : ℝ) ^ k)) * ∑ m ∈ Finset.univ \ LowBox, ‖gridHat l k fStar m‖ ^ 2) ≤
        freeEnergy l k fStar := by
      rw [hE]
      have h1 := mul_le_mul_of_nonneg_left (hsum1.trans hsum2) (show (0 : ℝ) ≤ 1 / ((N : ℝ) ^ k) by positivity)
      linarith
    have hE_ub : freeEnergy l k fStar ≤ extConst k * ((k : ℝ) + 1) * (20 / R ^ 2) :=
      hfStar_free_le.trans (mul_le_mul_of_nonneg_left hgap_le (by have := extConst_pos k; positivity))
    have hcombined := hmul.trans hE_ub
    have hcoef_pos : 0 < 8 / (3 * R ^ 2) * (M : ℝ) ^ 2 := by positivity
    rw [← le_div_iff₀' hcoef_pos] at hcombined
    refine hcombined.trans ?_
    have hrew : extConst k * ((k : ℝ) + 1) * (20 / R ^ 2) / (8 / (3 * R ^ 2) * (M : ℝ) ^ 2) =
        15 * extConst k * ((k : ℝ) + 1) / (2 * (M : ℝ) ^ 2) := by field_simp; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [extConst_pos k]
  have hzero_mass : (1 / ((N : ℝ) ^ k)) * ∑ m ∈ LowBox \ GoodLow, ‖gridHat l k fStar m‖ ^ 2 ≤
      1 / (20 * ((k : ℝ) + 1)) := by
    have hterm : ∀ m ∈ LowBox \ GoodLow,
        ‖gridHat l k fStar m‖ ^ 2 ≤ ((k ^ 2 * 27 * N ^ (k - 1) : ℕ) : ℝ) * ((k : ℝ) ^ k) := by
      intro m hm
      have hnot : ¬ ∀ j : Fin k, m j ≠ 0 := by
        have h1 := (Finset.mem_sdiff.mp hm).1
        have h2 := (Finset.mem_sdiff.mp hm).2
        intro hall; exact h2 (Finset.mem_filter.mpr ⟨h1, hall⟩)
      push Not at hnot
      exact zeroMode_gridHat_bound l k hk1 hk_le hfB hf_norm hnot
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_le : ((LowBox \ GoodLow).card : ℝ) ≤ BoxCard :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hLowBox_card
    have hNk : ((N : ℝ) ^ k) = (N : ℝ) * ((N : ℝ) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have h1 : (1 / ((N : ℝ) ^ k)) * ∑ m ∈ LowBox \ GoodLow, ‖gridHat l k fStar m‖ ^ 2 ≤
        BoxCard * ((k ^ 2 * 27 : ℕ) : ℝ) * ((k : ℝ) ^ k) / (N : ℝ) := by
      have hprod := mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity)))
        (show (0 : ℝ) ≤ 1 / ((N : ℝ) ^ k) by positivity)
      refine hprod.trans (le_of_eq ?_)
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hN1_ne : (N : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hN_ne
      rw [hNk]; push_cast; field_simp
    refine h1.trans ?_
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    dsimp only [BoxCard, N] at *
    linarith
  exact ⟨hLowBox_card, hhigh_mass, hzero_mass⟩

private lemma low_spectral_fourier_trunc {l k M : ℕ} (hk1 : 1 ≤ k) (hl3 : 3 ≤ l) (hk_le : k ≤ l + 3)
    (hM_sq : 300 * extConst k * ((k : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ 2)
    (hN_zero : 20 * ((k : ℝ) + 1) * (((((2 * M + 1) ^ 3) ^ k : ℕ) : ℝ) * ((k ^ 2 * 27 : ℕ) : ℝ) * ((k : ℝ) ^ k)) < (((l + 3) ^ 3 : ℕ) : ℝ))
    {f : ESpace (OmegaK l k)} (hfB : f ∈ BkSpace l k) (hf_norm : ‖f‖ = 1)
    (hf_ener : inner ℝ f (torusGen l (omegaAct l k) f) ≤ ((k : ℝ) + 1 / 2) * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))
    (hfStar_hat6 : ∀ m : Grid l k, (∀ j : Fin k, torusDist l (m j) 0 = 1) → gridHat l k (extStar l k hk_le f) m = 0) :
    let R : ℝ := (l : ℝ) + 3
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / R)
    let fStar : Grid l k → ℝ := extStar l k hk_le f
    let BoxCard : ℝ := (((2 * M + 1) ^ 3) ^ k : ℕ)
    ∃ g : Grid l k → ℝ,
      ((k : ℝ) + 9 / 10) * gap ≤ freeEnergy l k g ∧
      freeEnergyInner l k g fStar = freeEnergy l k g ∧
      ∀ (z : Grid l k) (j : Fin k) (d : Fin 3),
        (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2 ≤
          BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / R ^ 2) / ((N : ℝ) ^ k) := by
  intro R N gap fStar BoxCard
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    have h1 : 0 < 2 * Real.pi / R := div_pos Real.two_pi_pos hR_pos
    have h2 : 2 * Real.pi / R ≤ Real.pi := by
      rw [div_le_iff₀ hR_pos]
      have hR3 : (3 : ℝ) ≤ R := by dsimp [R]; linarith
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2⟩ h1
    rw [Real.cos_zero] at hcos; linarith
  have hfStar_l2_ge : 1 ≤ ∑ z : Grid l k, (fStar z) ^ 2 := by
    have h1 : ∑ ω : OmegaK l k, (f.ofLp ω) ^ 2 ≤ ∑ z : Grid l k, (fStar z) ^ 2 := by
      let S_inj := Finset.univ.filter fun z : Grid l k => Function.Injective z
      have hbij : ∑ ω : OmegaK l k, (f.ofLp ω) ^ 2 = ∑ z ∈ S_inj, (fStar z) ^ 2 := by
        refine Finset.sum_bij (fun ω _ => ω.1) (fun ω _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2⟩)
          (fun ω₁ _ ω₂ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
          (fun ω _ => by
            dsimp only [fStar, extStar]
            have hres : resolveGrid l k hk_le ω.1 = ω := Subtype.ext (resolveGrid_of_injective l k hk_le ω.2)
            rw [hres])
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    rw [← norm_sq_eq_sum, hf_norm, one_pow] at h1
    exact h1
  have hfStar_l2_le : ∑ z : Grid l k, (fStar z) ^ 2 ≤ (k : ℝ) ^ k := by
    have h := extStar_norm_sq_le l k hk_le f
    rwa [hf_norm, one_pow, mul_one] at h
  obtain ⟨hLowBox_card, hhigh_mass, hzero_mass⟩ :=
    low_spectral_mass_bounds hk1 hk_le hM_sq hN_zero hfB hf_norm hf_ener
  let LowBox : Finset (Grid l k) := lowBoxSet l k M
  let GoodLow : Finset (Grid l k) := goodLowSet l k M
  let g : Grid l k → ℝ := truncGood l k M fStar
  have hg_complex : ∀ z : Grid l k,
      (g z : ℂ) = (1 / ((N : ℂ) ^ k)) * ∑ m ∈ GoodLow, gridHat l k fStar m * gridChar l k m z :=
    fun z => truncGood_complex l k M fStar z
  have hg_hat : ∀ m : Grid l k, gridHat l k g m = if m ∈ GoodLow then gridHat l k fStar m else 0 :=
    fun m => truncGood_hat l k M fStar m
  refine ⟨g, ?_, ?_, ?_⟩
  · have hg_l2_ge : 1 - 1 / (10 * ((k : ℝ) + 1)) ≤ ∑ z : Grid l k, (g z) ^ 2 := by
      have hpart : ∑ m : Grid l k, ‖gridHat l k fStar m‖ ^ 2 =
          (∑ m ∈ GoodLow, ‖gridHat l k fStar m‖ ^ 2) +
          (∑ m ∈ LowBox \ GoodLow, ‖gridHat l k fStar m‖ ^ 2) +
          (∑ m ∈ Finset.univ \ LowBox, ‖gridHat l k fStar m‖ ^ 2) := by
        have h1 : GoodLow ⊆ LowBox := Finset.filter_subset _ _
        have hu1 : GoodLow ∪ (LowBox \ GoodLow) = LowBox := Finset.union_sdiff_of_subset h1
        have hd1 : Disjoint GoodLow (LowBox \ GoodLow) := Finset.disjoint_sdiff
        have hu2 : LowBox ∪ (Finset.univ \ LowBox) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have hd2 : Disjoint LowBox (Finset.univ \ LowBox) := Finset.disjoint_sdiff
        rw [← Finset.sum_union hd1, hu1, ← Finset.sum_union hd2, hu2]
      have hg_l2 : ∑ z : Grid l k, (g z) ^ 2 =
          (1 / ((N : ℝ) ^ k)) * ∑ m ∈ GoodLow, ‖gridHat l k fStar m‖ ^ 2 := by
        rw [grid_parseval]
        apply congr_arg ((1 / ((N : ℝ) ^ k)) * ·)
        have hsub : ∑ m ∈ GoodLow, ‖gridHat l k g m‖ ^ 2 = ∑ m : Grid l k, ‖gridHat l k g m‖ ^ 2 :=
          Finset.sum_subset (Finset.subset_univ GoodLow) fun m _ hm => by
            rw [hg_hat, ite_eq_right_iff.mpr fun h => absurd h hm, norm_zero, zero_pow (by norm_num)]
        rw [← hsub]
        exact Finset.sum_congr rfl fun m hm => by rw [hg_hat, ite_eq_left_iff.mpr fun h => absurd hm h]
      have hf_l2 := grid_parseval l k fStar
      rw [hpart, mul_add, mul_add] at hf_l2
      dsimp only [N, LowBox, GoodLow, fStar] at hf_l2 hg_l2 hzero_mass hhigh_mass
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h10 : 1 / (20 * ((k : ℝ) + 1)) + 1 / (20 * ((k : ℝ) + 1)) = 1 / (10 * ((k : ℝ) + 1)) := by
        field_simp; ring
      linarith only [hfStar_l2_ge, hf_l2, hg_l2, hzero_mass, hhigh_mass, h10]
    have hE_g := grid_freeEnergy_fourier l k g
    have hlb : ((k : ℝ) + 1) * gap * (∑ z : Grid l k, (g z) ^ 2) ≤ freeEnergy l k g := by
      rw [hE_g, grid_parseval, mul_left_comm, Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro m _
      rw [hg_hat]
      by_cases hm : m ∈ GoodLow
      · rw [ite_eq_left_iff.mpr fun h => absurd hm h]
        by_cases h6 : ∀ j : Fin k, torusDist l (m j) 0 = 1
        · rw [hfStar_hat6 m h6, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
        · have hnz : ∀ j : Fin k, m j ≠ 0 := (Finset.mem_filter.mp hm).2
          exact mul_le_mul_of_nonneg_right (freeEig_ge_k_plus_one_gap l k hl3 hnz h6) (sq_nonneg _)
      · rw [ite_eq_right_iff.mpr fun h => absurd h hm, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    have h1 := mul_le_mul_of_nonneg_left hg_l2_ge (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * gap)
    have h2 : ((k : ℝ) + 1) * gap * (1 - 1 / (10 * ((k : ℝ) + 1))) = ((k : ℝ) + 9 / 10) * gap := by
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    linarith only [h1, h2, hlb]
  · rw [grid_freeEnergyInner_fourier, grid_freeEnergy_fourier]
    apply congr_arg ((1 / ((N : ℝ) ^ k)) * ·)
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [hg_hat]
    by_cases hm : m ∈ GoodLow
    · rw [ite_eq_left_iff.mpr fun h => absurd hm h, mul_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
      simp
  · intro z j d
    have hdiffC : ((g (Function.update z j (edgeTip (z j) d)) - g z : ℝ) : ℂ) =
        (1 / ((N : ℂ) ^ k)) * ∑ m ∈ GoodLow,
          gridHat l k fStar m *
            (Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) - 1) *
            gridChar l k m z := by
      rw [Complex.ofReal_sub, hg_complex, hg_complex, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro m _
      rw [gridChar_update_edgeTip]; ring
    have hnorm_step : ∀ m ∈ GoodLow,
        ‖Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) - 1‖ ≤
          2 * Real.pi * (M : ℝ) / R := by
      intro m hm
      have hsq : ‖Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) - 1‖ ^ 2 =
          2 * (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / R)) := by
        set θ : ℝ := 2 * Real.pi * ((m j d).val : ℝ) / R
        have harg : 2 * ↑Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ) = (θ : ℂ) * Complex.I := by
          dsimp [θ, R]; push_cast; ring
        rw [harg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
        simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
          mul_one, sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
          Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have hcos_ub : 2 * (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / R)) ≤
          (2 * Real.pi * (M : ℝ) / R) ^ 2 := by
        rw [one_sub_cos_zmod_eq_dist]
        have h1 := one_sub_cos_le_half_sq (2 * Real.pi * (zmodDist (l + 3) (m j d) 0 : ℝ) / R)
        have hdm : zmodDist (l + 3) (m j d) 0 ≤ M := by
          have hbox := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2 j
          have hle : zmodDist (l + 3) (m j d) 0 ≤ torusDist l (m j) 0 :=
            Finset.single_le_sum (f := fun i : Fin 3 => zmodDist (l + 3) (m j i) 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
          omega
        have hdmR : (zmodDist (l + 3) (m j d) 0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdm
        have hsq2 : (2 * Real.pi * (zmodDist (l + 3) (m j d) 0 : ℝ) / R) ^ 2 ≤ (2 * Real.pi * (M : ℝ) / R) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdmR Real.two_pi_pos.le) hR_pos.le) 2
        linarith
      nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) - 1),
        show (0 : ℝ) ≤ 2 * Real.pi * (M : ℝ) / R by positivity]
    have habs : |g (Function.update z j (edgeTip (z j) d)) - g z| ≤
        (1 / ((N : ℝ) ^ k)) * (2 * Real.pi * (M : ℝ) / R) * ∑ m ∈ GoodLow, ‖gridHat l k fStar m‖ := by
      have h1 := congr_arg (fun w : ℂ => ‖w‖) hdiffC
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one, norm_pow,
        Complex.norm_natCast] at h1
      rw [h1]
      have hsum_le : ‖∑ m ∈ GoodLow, gridHat l k fStar m *
            (Complex.exp (2 * Real.pi * Complex.I * ((m j d).val : ℝ) / ((l + 3 : ℕ) : ℝ)) - 1) *
            gridChar l k m z‖ ≤
          (2 * Real.pi * (M : ℝ) / R) * ∑ m ∈ GoodLow, ‖gridHat l k fStar m‖ := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [norm_mul, norm_mul, gridChar_norm, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (hnorm_step m hm) (norm_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / ((N : ℝ) ^ k) by positivity)
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := GoodLow) (f := fun m : Grid l k => ‖gridHat l k fStar m‖)
    have hGood_card : (GoodLow.card : ℝ) ≤ BoxCard :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hLowBox_card
    have hhat_sum : ∑ m ∈ GoodLow, ‖gridHat l k fStar m‖ ^ 2 ≤ ((N : ℝ) ^ k) * ((k : ℝ) ^ k) := by
      have h1 : ∑ m ∈ GoodLow, ‖gridHat l k fStar m‖ ^ 2 ≤ ∑ m : Grid l k, ‖gridHat l k fStar m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      have h2 := grid_parseval l k fStar
      have h3 : ∑ m : Grid l k, ‖gridHat l k fStar m‖ ^ 2 = ((N : ℝ) ^ k) * ∑ z : Grid l k, (fStar z) ^ 2 := by
        rw [h2]; dsimp only [N]; field_simp
      rw [h3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hfStar_l2_le (by positivity))
    calc (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2
        = |g (Function.update z j (edgeTip (z j) d)) - g z| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 / ((N : ℝ) ^ k)) * (2 * Real.pi * (M : ℝ) / R) * ∑ m ∈ GoodLow, ‖gridHat l k fStar m‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (1 / ((N : ℝ) ^ k)) ^ 2 * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / R ^ 2) *
            (∑ m ∈ GoodLow, ‖gridHat l k fStar m‖) ^ 2 := by field_simp; ring
      _ ≤ (1 / ((N : ℝ) ^ k)) ^ 2 * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / R ^ 2) *
            (BoxCard * (((N : ℝ) ^ k) * ((k : ℝ) ^ k))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hcs.trans (mul_le_mul hGood_card hhat_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / R ^ 2) / ((N : ℝ) ^ k) := by
          have hN_ne : ((N : ℝ) ^ k) ≠ 0 := by positivity
          field_simp

theorem low_spectral_finrank_le_six_pow (k : ℕ) (hk1 : 1 ≤ k) :
    ∀ᶠ l : ℕ in Filter.atTop,
      Module.finrank ℝ ↥(LowSpectralSubspace l k
        (((k : ℝ) + 1 / 2) * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) ≤ 6 ^ k := by
  let M : ℕ := Nat.ceil (Real.sqrt (300 * extConst k * ((k : ℝ) + 1) ^ 2)) + 1
  have hM_sq : 300 * extConst k * ((k : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have h1 : Real.sqrt (300 * extConst k * ((k : ℝ) + 1) ^ 2) ≤ (M : ℝ) := by
      dsimp only [M]; push_cast
      linarith [Nat.le_ceil (Real.sqrt (300 * extConst k * ((k : ℝ) + 1) ^ 2))]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by have := extConst_pos k; positivity)] at h2
  let BoxCard : ℝ := (((2 * M + 1) ^ 3) ^ k : ℕ)
  let C_zero : ℝ := BoxCard * ((k ^ 2 * 27 : ℕ) : ℝ) * ((k : ℝ) ^ k)
  let C_bad : ℝ :=
    Real.sqrt ((((k ^ 2 * 27 * 3 * k : ℕ) : ℝ) * BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2)) *
      (extConst k * ((k : ℝ) + 1)))
  have hN_tend : Filter.Tendsto (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun l => show (l : ℝ) ≤ (((l + 3) ^ 3 : ℕ) : ℝ) by
      have : l ≤ (l + 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 3))
      exact_mod_cast this) tendsto_natCast_atTop_atTop
  have hev_l : ∀ᶠ l : ℕ in Filter.atTop,
      3 ≤ l ∧ k ≤ l + 3 ∧
      20 * ((k : ℝ) + 1) * C_zero < (((l + 3) ^ 3 : ℕ) : ℝ) ∧
      (40 * ((k : ℝ) + 1) * C_bad) ^ 2 < (((l + 3) ^ 3 : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3,
      (Filter.eventually_ge_atTop k).mono fun l hl => (by omega : k ≤ l + 3),
      hN_tend.eventually_gt_atTop (20 * ((k : ℝ) + 1) * C_zero),
      hN_tend.eventually_gt_atTop ((40 * ((k : ℝ) + 1) * C_bad) ^ 2)] with l h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [hev_l] with l ⟨hl3, hk_le, hN_zero, hN_bad⟩
  let R : ℝ := (l : ℝ) + 3
  let N : ℕ := (l + 3) ^ 3
  let gap : ℝ := 1 - Real.cos (2 * Real.pi / R)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    have h1 : 0 < 2 * Real.pi / R := div_pos Real.two_pi_pos hR_pos
    have h2 : 2 * Real.pi / R ≤ Real.pi := by
      rw [div_le_iff₀ hR_pos]
      have hR3 : (3 : ℝ) ≤ R := by dsimp [R]; linarith
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2⟩ h1
    rw [Real.cos_zero] at hcos; linarith
  have hgap_ge : 8 / R ^ 2 ≤ gap := by
    have h1 := one_sub_cos_zmod_ge_sq l (1 : ZMod (l + 3))
    have hv1 : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one'' (by omega)
    have h1ne : (1 : ZMod (l + 3)) ≠ 0 := fun h => by
      have := congr_arg ZMod.val h; rw [hv1, ZMod.val_zero] at this; omega
    have hd1 : zmodDist (l + 3) (1 : ZMod (l + 3)) 0 = 1 := by
      unfold zmodDist; simp only [zero_sub, sub_zero]
      have hvm : (-1 : ZMod (l + 3)).val = l + 2 := by rw [zmod_val_neg h1ne, hv1]; omega
      rw [hv1, hvm]; omega
    rw [hv1, hd1] at h1
    simpa [gap, R] using h1
  by_contra hgt
  push Not at hgt
  let W := LowSpectralSubspace l k (((k : ℝ) + 1 / 2) * gap)
  let evalModes : ↥W →ₗ[ℝ] (Fin k → Fin 6) → ℝ :=
    { toFun := fun v b => ∑ z : Grid l k, extStar l k hk_le v.1 z * prodRealMode l k b z
      map_add' := fun u v => by
        funext b
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro z _
        unfold extStar; simp only [Submodule.coe_add, WithLp.ofLp_add, Pi.add_apply]; ring
      map_smul' := fun c v => by
        funext b
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _
        unfold extStar; simp only [SetLike.val_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring }
  have hker_ne : LinearMap.ker evalModes ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective evalModes := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hcod : Module.finrank ℝ ((Fin k → Fin 6) → ℝ) = 6 ^ k := by
      rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hgt' : 6 ^ k < Module.finrank ℝ ↥W := hgt
    omega
  obtain ⟨vW, hvW_ker, hvW_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_ne : vW.1 ≠ 0 := fun h => hvW_ne (Subtype.ext h)
  have hv_norm_pos : 0 < ‖vW.1‖ := norm_pos_iff.mpr hv_ne
  let f : ESpace (OmegaK l k) := (1 / ‖vW.1‖) • vW.1
  have hfW : f ∈ W := Submodule.smul_mem W _ vW.2
  have hfB : f ∈ BkSpace l k := lowSpectralSubspace_mem_BkSpace l k _ hfW
  have hf_norm : ‖f‖ = 1 := by
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hv_norm_pos.ne']
  have hf_ener : inner ℝ f (torusGen l (omegaAct l k) f) ≤ ((k : ℝ) + 1 / 2) * gap := by
    have h1 := lowSpectralSubspace_energy_le l k (((k : ℝ) + 1 / 2) * gap) hfW
    rwa [hf_norm, one_pow, mul_one] at h1
  have hf_modes : ∀ b : Fin k → Fin 6, ∑ z : Grid l k, extStar l k hk_le f z * prodRealMode l k b z = 0 := by
    intro b
    have h1 : evalModes ((1 / ‖vW.1‖) • vW) b = 0 := by
      rw [map_smul, LinearMap.mem_ker.mp hvW_ker, smul_zero]; rfl
    exact h1
  let fStar : Grid l k → ℝ := extStar l k hk_le f
  have hfStar_hat6 : ∀ m : Grid l k, (∀ j : Fin k, torusDist l (m j) 0 = 1) →
      gridHat l k fStar m = 0 := fun m hm => sixMode_gridHat_zero l k hf_modes hm
  have hfStar_free_le : freeEnergy l k fStar ≤ extConst k * ((k : ℝ) + 1) * gap := by
    have h1 := extStar_freeEnergy_le l k hk_le f
    have h2 : inner ℝ f (torusGen l (omegaAct l k) f) ≤ ((k : ℝ) + 1) * gap := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (extConst_pos k).le
    linarith
  obtain ⟨g, hg_free_ge, hg_inner_eq, hgrad_g_bound⟩ :=
    low_spectral_fourier_trunc hk1 hl3 hk_le hM_sq hN_zero hfB hf_norm hf_ener hfStar_hat6
  let E_sep_g : ℝ := (1 / 2 : ℝ) * ∑ z ∈ SepGrid l k, ∑ j : Fin k, ∑ d : Fin 3,
    (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2
  let E_bad_g : ℝ := (1 / 2 : ℝ) * ∑ z ∈ Finset.univ \ SepGrid l k, ∑ j : Fin k, ∑ d : Fin 3,
    (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2
  let E_sep_f : ℝ := (1 / 2 : ℝ) * ∑ z ∈ SepGrid l k, ∑ j : Fin k, ∑ d : Fin 3,
    (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) ^ 2
  let E_bad_f : ℝ := (1 / 2 : ℝ) * ∑ z ∈ Finset.univ \ SepGrid l k, ∑ j : Fin k, ∑ d : Fin 3,
    (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) ^ 2
  have hE_sep_g_le : E_sep_g ≤ freeEnergy l k g := by
    unfold freeEnergy; dsimp only [E_sep_g]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_bad_f_le : E_bad_f ≤ freeEnergy l k fStar := by
    unfold freeEnergy; dsimp only [E_bad_f]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_sep_f_le : E_sep_f ≤ inner ℝ f (torusGen l (omegaAct l k) f) :=
    sepFreeEnergy_le_torusGen l k hk_le f
  have hE_bad_g_le : E_bad_g ≤
      (((k ^ 2 * 27 * 3 * k : ℕ) : ℝ) * BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2)) *
        gap / (N : ℝ) := by
    dsimp only [E_bad_g]
    have hsum1 : ∑ z ∈ Finset.univ \ SepGrid l k, ∑ j : Fin k, ∑ d : Fin 3,
          (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2 ≤
        ((Finset.univ \ SepGrid l k).card : ℝ) * (k : ℝ) * 3 *
          (BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / R ^ 2) / ((N : ℝ) ^ k)) := by
      have h1 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ \ SepGrid l k) =>
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
          Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hgrad_g_bound z j d
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    have hcard_bad : ((Finset.univ \ SepGrid l k).card : ℝ) ≤
        ((k ^ 2 * 27 * N ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast card_compl_SepGrid_le l k hk1
    have hNk : ((N : ℝ) ^ k) = (N : ℝ) * ((N : ℝ) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have h1R2 : 1 / R ^ 2 ≤ gap / 8 := by
      have hdiv : 1 / R ^ 2 = (8 / R ^ 2) / 8 := by ring
      linarith only [hdiv, hgap_ge]
    have h2 : (1 / 2 : ℝ) * (((Finset.univ \ SepGrid l k).card : ℝ) * (k : ℝ) * 3 *
          (BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / R ^ 2) / ((N : ℝ) ^ k))) ≤
        (((k ^ 2 * 27 * 3 * k : ℕ) : ℝ) * BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2)) *
          gap / (N : ℝ) := by
      have hstep : (1 / 2 : ℝ) * (((Finset.univ \ SepGrid l k).card : ℝ) * (k : ℝ) * 3 *
            (BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 / R ^ 2) / ((N : ℝ) ^ k))) ≤
          (1 / 2 : ℝ) * (((k ^ 2 * 27 * N ^ (k - 1) : ℕ) : ℝ) * (k : ℝ) * 3 *
            (BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (gap / 8)) / ((N : ℝ) ^ k))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_bad (Nat.cast_nonneg _)) (by norm_num)) ?_ (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h1R2 (by positivity)
      refine hstep.trans ?_
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hN1_ne : (N : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hN_ne
      have hrew : (1 / 2 : ℝ) * (((k ^ 2 * 27 * N ^ (k - 1) : ℕ) : ℝ) * (k : ℝ) * 3 *
            (BoxCard * ((k : ℝ) ^ k) * (4 * Real.pi ^ 2 * (M : ℝ) ^ 2 * (gap / 8)) / ((N : ℝ) ^ k))) =
          (1 / 16 : ℝ) * ((((k ^ 2 * 27 * 3 * k : ℕ) : ℝ) * BoxCard * ((k : ℝ) ^ k) *
            (4 * Real.pi ^ 2 * (M : ℝ) ^ 2)) * gap / (N : ℝ)) := by
        rw [hNk]; push_cast; field_simp; ring
      rw [hrew]
      have hnn : 0 ≤ (((k ^ 2 * 27 * 3 * k : ℕ) : ℝ) * BoxCard * ((k : ℝ) ^ k) *
          (4 * Real.pi ^ 2 * (M : ℝ) ^ 2)) * gap / (N : ℝ) := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hsum1 (by norm_num)).trans h2
  have hcs_half : ∀ (S : Finset (Grid l k)),
      (1 / 2 : ℝ) * ∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
        (g (Function.update z j (edgeTip (z j) d)) - g z) *
          (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) ≤
      Real.sqrt ((1 / 2 : ℝ) * ∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
        (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2) *
      Real.sqrt ((1 / 2 : ℝ) * ∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
        (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) ^ 2) := by
    intro S
    let P := (S ×ˢ (Finset.univ : Finset (Fin k))) ×ˢ (Finset.univ : Finset (Fin 3))
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt P
      (fun q => g (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) - g q.1.1)
      (fun q => fStar (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) - fStar q.1.1)
    have hL : ∑ q ∈ P, (g (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) - g q.1.1) *
          (fStar (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) - fStar q.1.1) =
        ∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (g (Function.update z j (edgeTip (z j) d)) - g z) *
            (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) := by
      simp only [P, Finset.sum_product]
    have hRg : ∑ q ∈ P, (g (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) - g q.1.1) ^ 2 =
        ∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2 := by
      simp only [P, Finset.sum_product]
    have hRf : ∑ q ∈ P, (fStar (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) - fStar q.1.1) ^ 2 =
        ∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) ^ 2 := by
      simp only [P, Finset.sum_product]
    rw [hL, hRg, hRf] at h1
    have hhalf := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    refine hhalf.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    have hsq2 : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    calc (1 / 2 : ℝ) * (Real.sqrt (∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2) *
        Real.sqrt (∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) ^ 2))
        = (Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * (Real.sqrt (∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2) *
        Real.sqrt (∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) ^ 2)) := by rw [hsq2]
      _ = (Real.sqrt (1 / 2 : ℝ) * Real.sqrt (∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2)) *
        (Real.sqrt (1 / 2 : ℝ) * Real.sqrt (∑ z ∈ S, ∑ j : Fin k, ∑ d : Fin 3,
          (fStar (Function.update z j (edgeTip (z j) d)) - fStar z) ^ 2)) := by ring
  have hsplit_inner : freeEnergy l k g ≤
      Real.sqrt E_sep_g * Real.sqrt E_sep_f + Real.sqrt E_bad_g * Real.sqrt E_bad_f := by
    rw [← hg_inner_eq]
    unfold freeEnergyInner
    have hd : Disjoint (SepGrid l k) (Finset.univ \ SepGrid l k) := Finset.disjoint_sdiff
    have hu : SepGrid l k ∪ (Finset.univ \ SepGrid l k) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← hu, Finset.sum_union hd, mul_add]
    exact add_le_add (hcs_half (SepGrid l k)) (hcs_half (Finset.univ \ SepGrid l k))
  have hterm1 : Real.sqrt E_sep_g * Real.sqrt E_sep_f ≤
      Real.sqrt (freeEnergy l k g) * Real.sqrt (inner ℝ f (torusGen l (omegaAct l k) f)) :=
    mul_le_mul (Real.sqrt_le_sqrt hE_sep_g_le) (Real.sqrt_le_sqrt hE_sep_f_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hterm2 : Real.sqrt E_bad_g * Real.sqrt E_bad_f ≤ C_bad * gap / Real.sqrt (N : ℝ) := by
    have h1 := mul_le_mul (Real.sqrt_le_sqrt hE_bad_g_le)
      (Real.sqrt_le_sqrt (hE_bad_f_le.trans hfStar_free_le)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine h1.trans (le_of_eq ?_)
    rw [← Real.sqrt_mul (by positivity)]
    have hrew : ((((k ^ 2 * 27 * 3 * k : ℕ) : ℝ) * BoxCard * ((k : ℝ) ^ k) *
          (4 * Real.pi ^ 2 * (M : ℝ) ^ 2)) * gap / (N : ℝ)) * (extConst k * ((k : ℝ) + 1) * gap) =
        ((((k ^ 2 * 27 * 3 * k : ℕ) : ℝ) * BoxCard * ((k : ℝ) ^ k) *
          (4 * Real.pi ^ 2 * (M : ℝ) ^ 2)) * (extConst k * ((k : ℝ) + 1))) * (gap ^ 2 / (N : ℝ)) := by ring
    rw [hrew, Real.sqrt_mul (by have := extConst_pos k; positivity), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hgap_pos.le]
    dsimp only [C_bad]; ring
  have hbad_small : C_bad * gap / Real.sqrt (N : ℝ) ≤ (1 / (40 * ((k : ℝ) + 1))) * gap := by
    have hsq_lt : 40 * ((k : ℝ) + 1) * C_bad < Real.sqrt (N : ℝ) := by
      have hC_nn : 0 ≤ 40 * ((k : ℝ) + 1) * C_bad := by dsimp [C_bad]; positivity
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hN_bad
      rwa [Real.sqrt_sq hC_nn] at h1
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)]
    have h1 : C_bad ≤ (1 / (40 * ((k : ℝ) + 1))) * Real.sqrt (N : ℝ) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hgap_pos.le
    linarith
  have hmain_ineq : freeEnergy l k g - (1 / (40 * ((k : ℝ) + 1))) * gap ≤
      Real.sqrt (freeEnergy l k g) * Real.sqrt (inner ℝ f (torusGen l (omegaAct l k) f)) := by
    linarith [hsplit_inner, hterm1, hterm2, hbad_small]
  have hfree_pos : 0 < freeEnergy l k g := lt_of_lt_of_le (by positivity) hg_free_ge
  have hLHS_ge : (1 - 1 / (40 * ((k : ℝ) + 1))) * freeEnergy l k g ≤
      Real.sqrt (freeEnergy l k g) * Real.sqrt (inner ℝ f (torusGen l (omegaAct l k) f)) := by
    have hgap_le_free : gap ≤ freeEnergy l k g := by
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have : gap ≤ ((k : ℝ) + 9 / 10) * gap := by nlinarith
      exact this.trans hg_free_ge
    have hsub : (1 / (40 * ((k : ℝ) + 1))) * gap ≤ (1 / (40 * ((k : ℝ) + 1))) * freeEnergy l k g :=
      mul_le_mul_of_nonneg_left hgap_le_free (by positivity)
    linarith
  have hsq_ineq := pow_le_pow_left₀
    (mul_nonneg (by
      have : (1 : ℝ) ≤ 40 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / (40 * ((k : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ this (by positivity)
      linarith) hfree_pos.le)
    hLHS_ge 2
  have hener_nn : 0 ≤ inner ℝ f (torusGen l (omegaAct l k) f) := by
    rw [torusGen_inner_eq_sum_hForm]
    exact Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _
  rw [mul_pow, mul_pow, Real.sq_sqrt hfree_pos.le, Real.sq_sqrt hener_nn] at hsq_ineq
  have hcancel : (1 - 1 / (40 * ((k : ℝ) + 1))) ^ 2 * freeEnergy l k g ≤
      inner ℝ f (torusGen l (omegaAct l k) f) := by
    have h1 : (1 - 1 / (40 * ((k : ℝ) + 1))) ^ 2 * freeEnergy l k g * freeEnergy l k g ≤
        inner ℝ f (torusGen l (omegaAct l k) f) * freeEnergy l k g := by linarith
    exact le_of_mul_le_mul_right h1 hfree_pos
  have hfinal_lb : ((k : ℝ) + 7 / 10) * gap ≤ inner ℝ f (torusGen l (omegaAct l k) f) := by
    have hsq1 : 1 - 1 / (20 * ((k : ℝ) + 1)) ≤ (1 - 1 / (40 * ((k : ℝ) + 1))) ^ 2 := by
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hexp : (1 - 1 / (40 * ((k : ℝ) + 1))) ^ 2 =
          1 - 1 / (20 * ((k : ℝ) + 1)) + (1 / (40 * ((k : ℝ) + 1))) ^ 2 := by field_simp; ring
      linarith only [hexp, sq_nonneg (1 / (40 * ((k : ℝ) + 1)))]
    have hprod : (1 - 1 / (20 * ((k : ℝ) + 1))) * (((k : ℝ) + 9 / 10) * gap) ≤
        (1 - 1 / (40 * ((k : ℝ) + 1))) ^ 2 * freeEnergy l k g :=
      mul_le_mul hsq1 hg_free_ge (by positivity) (sq_nonneg _)
    have hsimp : ((k : ℝ) + 7 / 10) * gap ≤ (1 - 1 / (20 * ((k : ℝ) + 1))) * (((k : ℝ) + 9 / 10) * gap) := by
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hdiff : (1 - 1 / (20 * ((k : ℝ) + 1))) * ((k : ℝ) + 9 / 10) - ((k : ℝ) + 7 / 10) =
          (3 * ((k : ℝ) + 1) + 1 / 10) / (20 * ((k : ℝ) + 1)) := by field_simp; ring
      have hpos : 0 ≤ (1 - 1 / (20 * ((k : ℝ) + 1))) * ((k : ℝ) + 9 / 10) - ((k : ℝ) + 7 / 10) := by
        rw [hdiff]; positivity
      have hmul := mul_le_mul_of_nonneg_right hpos hgap_pos.le
      linarith only [hmul]
    exact hsimp.trans (hprod.trans hcancel)
  have hcontra : ((k : ℝ) + 7 / 10) * gap ≤ ((k : ℝ) + 1 / 2) * gap := hfinal_lb.trans hf_ener
  have hsub : (1 / 5 : ℝ) * gap ≤ 0 := by linarith only [hcontra]
  linarith only [hsub, hgap_pos]

end LowSpectralMultiplicity

section PermDsqLimsup

private lemma subTrace_BkSpace_eventually_le (k : ℕ) (hk1 : 1 ≤ k) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in Filter.atTop,
      let N : ℕ := (l + 3) ^ 3
      let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
      let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
      let z : ℝ := Real.exp (-a)
      ((N.choose k : ℕ) : ℝ) * subTrace l (omegaAct l k) (2 * t) (BkSpace l k) ≤
        (6 * z ^ 2) ^ k / (k.factorial : ℝ) + δ := by
  let z : ℝ := Real.exp (-a)
  have hz_pos : 0 < z := Real.exp_pos (-a)
  have hR_lim : Filter.Tendsto (fun l : ℕ => (l : ℝ) + 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  have hN_lim : Filter.Tendsto (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun l => show (l : ℝ) ≤ (((l + 3) ^ 3 : ℕ) : ℝ) by
      have : l ≤ (l + 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 3))
      exact_mod_cast this) tendsto_natCast_atTop_atTop
  have hlog_R_lim : Filter.Tendsto (fun l : ℕ => Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hN_lim
  have heps_log_zero : Filter.Tendsto
      (fun l : ℕ =>
        ((30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) + ((k : ℝ) - 1) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
          (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun l : ℕ => (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun l : ℕ => Real.log ((l : ℝ) + 3) / ((l : ℝ) + 3) ^ ((4 : ℝ) / 13))
          Filter.atTop (nhds 0) := by
        have hdom : Filter.Tendsto (fun l : ℕ => (13 : ℝ) * ((l : ℝ) + 3) ^ (-(3 : ℝ) / 13))
            Filter.atTop (nhds 0) := by
          have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < (3 : ℝ) / 13 by norm_num)).comp hR_lim
          simpa [Function.comp_apply, show -((3 : ℝ) / 13) = -(3 : ℝ) / 13 by ring] using h.const_mul (13 : ℝ)
        refine squeeze_zero (fun l => div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
          (fun l => ?_) hdom
        have hR1 : (0 : ℝ) < (l : ℝ) + 3 := by positivity
        have hlogp : (1 / 13 : ℝ) * Real.log ((l : ℝ) + 3) ≤ ((l : ℝ) + 3) ^ ((1 : ℝ) / 13) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR1 ((1 : ℝ) / 13))
          rw [Real.log_rpow hR1] at h; linarith
        have hlog_le : Real.log ((l : ℝ) + 3) ≤ 13 * ((l : ℝ) + 3) ^ ((1 : ℝ) / 13) := by linarith
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hR1 _)]
        calc Real.log ((l : ℝ) + 3) ≤ 13 * ((l : ℝ) + 3) ^ ((1 : ℝ) / 13) := hlog_le
          _ = 13 * ((l : ℝ) + 3) ^ (-(3 : ℝ) / 13) * ((l : ℝ) + 3) ^ ((4 : ℝ) / 13) := by
              rw [mul_assoc, ← Real.rpow_add hR1]; congr 2; ring
      have hmul := h0.const_mul (90000 : ℝ)
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with l _
      have hN : (((l + 3) ^ 3 : ℕ) : ℝ) = ((l : ℝ) + 3) ^ (3 : ℕ) := by push_cast; rfl
      rw [hN, Real.log_pow, show -(4 : ℝ) / 13 = -((4 : ℝ) / 13) by ring, Real.rpow_neg (by positivity)]
      push_cast; ring
    have h2 : Filter.Tendsto
        (fun l : ℕ => (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) * (2 * |a|))
        Filter.atTop (nhds 0) := by
      have h0 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 13 by norm_num)).comp hR_lim
      have hmul := (h0.const_mul (30000 : ℝ)).mul_const (2 * |a|)
      simpa [Function.comp_apply, show -((4 : ℝ) / 13) = -(4 : ℝ) / 13 by ring] using hmul
    have h3 : Filter.Tendsto
        (fun l : ℕ => ((k : ℝ) - 1) / (((l + 3) ^ 3 : ℕ) : ℝ) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun l : ℕ => Real.log (((l + 3) ^ 3 : ℕ) : ℝ) / (((l + 3) ^ 3 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        have hdom : Filter.Tendsto (fun l : ℕ => (2 : ℝ) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)))
            Filter.atTop (nhds 0) := by
          have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < (1 / 2 : ℝ) by norm_num)).comp hN_lim
          simpa [Function.comp_apply] using h.const_mul (2 : ℝ)
        refine squeeze_zero (fun l => div_nonneg (Real.log_nonneg (by
            have : 1 ≤ (l + 3) ^ 3 := Nat.one_le_pow 3 (l + 3) (by omega)
            exact_mod_cast this)) (by positivity)) (fun l => ?_) hdom
        have hNp : (0 : ℝ) < (((l + 3) ^ 3 : ℕ) : ℝ) := by positivity
        have hlogp : (1 / 2 : ℝ) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ) ≤ ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ ((1 / 2 : ℝ)) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNp ((1 / 2 : ℝ)))
          rw [Real.log_rpow hNp] at h; linarith
        have hmul : ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) * (((l + 3) ^ 3 : ℕ) : ℝ) =
            ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ ((1 / 2 : ℝ)) := by
          nth_rw 2 [← Real.rpow_one ((((l + 3) ^ 3 : ℕ) : ℝ))]
          rw [← Real.rpow_add hNp]; congr 1; norm_num
        rw [div_le_iff₀ hNp, mul_assoc, hmul]
        linarith only [hlogp]
      have hmul := h0.const_mul ((k : ℝ) - 1)
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with l _; ring
    have h4 : Filter.Tendsto
        (fun l : ℕ => ((k : ℝ) - 1) / (((l + 3) ^ 3 : ℕ) : ℝ) * (2 * |a|))
        Filter.atTop (nhds 0) := by
      have h0 := tendsto_inv_atTop_zero.comp hN_lim
      have hmul := (h0.const_mul ((k : ℝ) - 1)).mul_const (2 * |a|)
      simpa [Function.comp_apply, div_eq_mul_inv] using hmul
    have hsum := ((h1.add h2).add (h3.add h4))
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with l _; ring
  have hhigh_zero : Filter.Tendsto
      (fun l : ℕ => (3000 : ℝ) ^ k * Real.exp (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) /
        Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_lim)
    have hmul := h0.const_mul ((3000 : ℝ) ^ k * Real.exp (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|))
    simpa [Function.comp_apply, div_eq_mul_inv] using hmul
  have hlow_err : Filter.Tendsto
      (fun l : ℕ => ((6 * z ^ 2) ^ k / (k.factorial : ℝ)) *
        (Real.exp ((k : ℝ) * (((30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) +
          ((k : ℝ) - 1) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
          (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|))) - 1))
      Filter.atTop (nhds 0) := by
    have hk_zero := heps_log_zero.const_mul (k : ℝ)
    rw [mul_zero] at hk_zero
    have h1 := ((Real.continuous_exp.tendsto 0).comp hk_zero).sub_const 1
    simp only [Real.exp_zero, sub_self] at h1
    have h2 := h1.const_mul ((6 * z ^ 2) ^ k / (k.factorial : ℝ))
    simpa [Function.comp_apply] using h2
  have hev_dim := low_spectral_finrank_le_six_pow k hk1
  have hev_kN : ∀ᶠ l : ℕ in Filter.atTop, k < (l + 3) ^ 3 :=
    (Filter.eventually_ge_atTop k).mono fun l hl => by
      have : l + 3 ≤ (l + 3) ^ 3 := Nat.le_self_pow (by norm_num) (l + 3)
      omega
  have hev_log : ∀ᶠ l : ℕ in Filter.atTop, 40 + 2 * |a| < Real.log (((l + 3) ^ 3 : ℕ) : ℝ) :=
    hlog_R_lim.eventually_gt_atTop _
  have hev_low : ∀ᶠ l : ℕ in Filter.atTop,
      ((6 * z ^ 2) ^ k / (k.factorial : ℝ)) *
        (Real.exp ((k : ℝ) * (((30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) +
          ((k : ℝ) - 1) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
          (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|))) - 1) < δ / 2 :=
    hlow_err.eventually (gt_mem_nhds (half_pos hδ))
  have hev_high : ∀ᶠ l : ℕ in Filter.atTop,
      (3000 : ℝ) ^ k * Real.exp (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) /
        Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) < δ / 2 :=
    hhigh_zero.eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [hev_dim, hev_kN, hev_log, hev_low, hev_high] with l hdim hkN hlg hlow_d hhigh_d
  intro N gap t z'
  have hz_eq : z' = z := rfl
  rw [hz_eq]
  let R : ℝ := (l : ℝ) + 3
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    have h1 : 0 < 2 * Real.pi / R := div_pos Real.two_pi_pos hR_pos
    have h2 : 2 * Real.pi / R ≤ Real.pi := by
      rw [div_le_iff₀ hR_pos]
      have hR3 : (3 : ℝ) ≤ R := by dsimp [R]; linarith
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2⟩ h1
    rw [Real.cos_zero] at hcos; linarith
  have hR2_gap : R ^ 2 * gap ≤ 20 := by
    have h1 := one_sub_cos_le_half_sq (2 * Real.pi / R)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h2 : R ^ 2 * ((2 * Real.pi / R) ^ 2 / 2) = 2 * Real.pi ^ 2 := by field_simp
    have h3 : R ^ 2 * gap ≤ 2 * Real.pi ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
      dsimp only [gap]; linarith
    nlinarith [Real.pi_pos]
  have h2t_gap : 2 * t * gap = Real.log (N : ℝ) + 2 * a := by
    dsimp only [t]; field_simp
  have h2t_ge_R2 : R ^ 2 ≤ 2 * t := by
    have h1 : R ^ 2 * gap ≤ 2 * t * gap := by rw [h2t_gap]; linarith [neg_abs_le a]
    exact le_of_mul_le_mul_right h1 hgap_pos
  have hch_le : ((N.choose k : ℕ) : ℝ) ≤ ((N : ℝ) ^ k) / (k.factorial : ℝ) := by
    have hnat : N.choose k * k.factorial ≤ N ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N k
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact (le_div_iff₀ hkf).mpr (by exact_mod_cast hnat)
  have hB_inv := BkSpace_torusGen_inv l k
  let TB : BkSpace l k →ₗ[ℝ] BkSpace l k := (torusGen l (omegaAct l k)).restrict fun x hx => hB_inv x hx
  have hTB : TB.IsSymmetric := fun x y => torusGen_isSymmetric l (omegaAct l k) x.1 y.1
  let bB := hTB.eigenvectorBasis rfl
  let μB := hTB.eigenvalues rfl
  rw [subTrace_eq_sum_eig l (omegaAct l k) (2 * t) hB_inv]
  let I_low := Finset.univ.filter fun i => μB i ≤ ((k : ℝ) + 1 / 2) * gap
  let I_high := Finset.univ.filter fun i => ((k : ℝ) + 1 / 2) * gap < μB i
  have hsplit_I : ∑ i, Real.exp (-(2 * t) * μB i) =
      (∑ i ∈ I_low, Real.exp (-(2 * t) * μB i)) + ∑ i ∈ I_high, Real.exp (-(2 * t) * μB i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => μB i ≤ ((k : ℝ) + 1 / 2) * gap)]
    congr 1; apply Finset.sum_congr _ fun _ _ => rfl; ext i; simp [I_high, not_le]
  rw [hsplit_I, mul_add]
  have hlow_card : I_low.card ≤ 6 ^ k := by
    let f_emb : I_low → ↥(LowSpectralSubspace l k (((k : ℝ) + 1 / 2) * gap)) := fun i =>
      ⟨(bB i.1 : BkSpace l k).1, Submodule.subset_span ⟨i.1, (Finset.mem_filter.mp i.2).2, rfl⟩⟩
    have horth : Orthonormal ℝ f_emb := by
      constructor
      · intro i; change ‖(bB i.1 : BkSpace l k)‖ = 1; exact bB.orthonormal.1 i.1
      · intro i j hne; change inner ℝ (bB i.1) (bB j.1) = 0
        exact bB.orthonormal.2 fun h => hne (Subtype.ext h)
    have h1 := horth.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_coe] at h1
    exact h1.trans hdim
  have hlow_part : ((N.choose k : ℕ) : ℝ) * ∑ i ∈ I_low, Real.exp (-(2 * t) * μB i) ≤
      (6 * z ^ 2) ^ k / (k.factorial : ℝ) + δ / 2 := by
    let eps : ℝ := (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) + ((k : ℝ) - 1) / (N : ℝ)
    have heig_lb : ∀ i, (1 - eps) * gap * (k : ℝ) ≤ μB i := by
      intro i
      have hgapB := BkSpace_spectral_gap l k hk1 hkN (bB i).2
      dsimp only at hgapB
      have hbi_eig : torusGen l (omegaAct l k) (bB i : BkSpace l k).1 = μB i • (bB i : BkSpace l k).1 :=
        congr_arg Subtype.val (hTB.apply_eigenvectorBasis rfl i)
      have hbi_norm : ‖(bB i : BkSpace l k).1‖ = 1 := bB.orthonormal.1 i
      rw [hbi_eig, inner_smul_right, real_inner_self_eq_norm_sq, hbi_norm, one_pow, mul_one, mul_one] at hgapB
      refine le_trans ?_ hgapB
      have hprod : 1 - eps ≤ (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * (1 - ((k : ℝ) - 1) / (N : ℝ)) := by
        dsimp only [eps]
        have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hk1R : 0 ≤ (k : ℝ) - 1 := by linarith
        have hnn : 0 ≤ (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) * (((k : ℝ) - 1) / (N : ℝ)) := by positivity
        linarith
      have h1 := mul_le_mul_of_nonneg_right hprod (mul_nonneg hgap_pos.le (Nat.cast_nonneg k))
      dsimp only [R, N, gap] at h1 ⊢
      linarith
    have h2t_nn : 0 ≤ 2 * t := le_trans (sq_nonneg R) h2t_ge_R2
    have hterm_le : ∀ i ∈ I_low,
        Real.exp (-(2 * t) * μB i) ≤
          (z ^ 2) ^ k / ((N : ℝ) ^ k) *
            Real.exp ((k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|))) := by
      intro i _
      have h1 : -(2 * t) * μB i ≤ -(2 * t) * ((1 - eps) * gap * (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (heig_lb i) h2t_nn; linarith only [this]
      have h2 : -(2 * t) * ((1 - eps) * gap * (k : ℝ)) =
          -(k : ℝ) * (Real.log (N : ℝ) + 2 * a) + (k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * a)) := by
        have hrew : -(2 * t) * ((1 - eps) * gap * (k : ℝ)) =
            -(2 * t * gap) * (1 - eps) * (k : ℝ) := by ring
        rw [hrew, h2t_gap]; ring
      have heps_nn : 0 ≤ eps := by
        dsimp only [eps]
        have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hk1R : 0 ≤ (k : ℝ) - 1 := by linarith only [h1k]
        positivity
      have h3 : (k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * a)) ≤
          (k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ heps_nn
        linarith only [le_abs_self a]
      have h4 : Real.exp (-(k : ℝ) * (Real.log (N : ℝ) + 2 * a)) = (z ^ 2) ^ k / ((N : ℝ) ^ k) := by
        have hz2 : Real.exp (2 * (-a)) = z ^ 2 := by
          dsimp only [z]
          rw [show (2 : ℝ) * (-a) = ((2 : ℕ) : ℝ) * (-a) by norm_num, Real.exp_nat_mul]
        rw [show -(k : ℝ) * (Real.log (N : ℝ) + 2 * a) = (k : ℝ) * (2 * (-a)) - (k : ℝ) * Real.log (N : ℝ) by ring,
          Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hN_pos, hz2]
      calc Real.exp (-(2 * t) * μB i)
          ≤ Real.exp (-(k : ℝ) * (Real.log (N : ℝ) + 2 * a) + (k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|))) :=
            Real.exp_le_exp.mpr (by linarith only [h1, h2, h3])
        _ = (z ^ 2) ^ k / ((N : ℝ) ^ k) * Real.exp ((k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|))) := by
            rw [Real.exp_add, h4]
    have hsum1 := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcardR : (I_low.card : ℝ) ≤ (6 : ℝ) ^ k := by exact_mod_cast hlow_card
    have hsum2 : ∑ i ∈ I_low, Real.exp (-(2 * t) * μB i) ≤
        ((6 * z ^ 2) ^ k / ((N : ℝ) ^ k)) *
          Real.exp ((k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|))) := by
      refine hsum1.trans ?_
      have h1 := mul_le_mul_of_nonneg_right hcardR (by positivity : (0 : ℝ) ≤ (z ^ 2) ^ k / ((N : ℝ) ^ k) *
        Real.exp ((k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|))))
      refine h1.trans (le_of_eq ?_)
      rw [mul_pow]; ring
    have hprod := mul_le_mul hch_le hsum2 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    have hcancel : (((N : ℝ) ^ k) / (k.factorial : ℝ)) *
        (((6 * z ^ 2) ^ k / ((N : ℝ) ^ k)) * Real.exp ((k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|)))) =
        (6 * z ^ 2) ^ k / (k.factorial : ℝ) * Real.exp ((k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|))) := by
      have hN_ne : ((N : ℝ) ^ k) ≠ 0 := by positivity
      field_simp
    rw [hcancel] at hprod
    have hlow_d' : (6 * z ^ 2) ^ k / (k.factorial : ℝ) *
        (Real.exp ((k : ℝ) * (eps * (Real.log (N : ℝ) + 2 * |a|))) - 1) < δ / 2 := hlow_d
    linarith
  have hhigh_part : ((N.choose k : ℕ) : ℝ) * ∑ i ∈ I_high, Real.exp (-(2 * t) * μB i) ≤ δ / 2 := by
    have hterm : ∀ i ∈ I_high,
        Real.exp (-(2 * t) * μB i) ≤
          Real.exp (-(2 * t - R ^ 2) * (((k : ℝ) + 1 / 2) * gap)) * Real.exp (-(R ^ 2) * μB i) := by
      intro i hi
      have hgt : ((k : ℝ) + 1 / 2) * gap < μB i := (Finset.mem_filter.mp hi).2
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hgt.le (show 0 ≤ 2 * t - R ^ 2 by linarith)
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hRsq_le : ∑ i ∈ I_high, Real.exp (-(R ^ 2) * μB i) ≤ (k.factorial : ℝ) * (3000 : ℝ) ^ k := by
      have h1 : ∑ i ∈ I_high, Real.exp (-(R ^ 2) * μB i) ≤ ∑ i, Real.exp (-(R ^ 2) * μB i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      have h2 : ∑ i, Real.exp (-(R ^ 2) * μB i) = subTrace l (omegaAct l k) (R ^ 2) (BkSpace l k) :=
        (subTrace_eq_sum_eig l (omegaAct l k) (R ^ 2) hB_inv).symm
      have h3 : subTrace l (omegaAct l k) (R ^ 2) (BkSpace l k) ≤ subTrace l (omegaAct l k) (R ^ 2) ⊤ :=
        subTrace_le_of_le l (omegaAct l k) (R ^ 2) le_top
      rw [subTrace_top] at h3
      exact h1.trans (h2.le.trans (h3.trans (labeled_k_trace_Rsq_le l k)))
    have hexp_bd : Real.exp (-(2 * t - R ^ 2) * (((k : ℝ) + 1 / 2) * gap)) ≤
        Real.exp (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) /
          (((N : ℝ) ^ k) * Real.sqrt (N : ℝ)) := by
      have harg : -(2 * t - R ^ 2) * (((k : ℝ) + 1 / 2) * gap) ≤
          (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) -
            ((k : ℝ) * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log (N : ℝ)) := by
        have h1 : -(2 * t - R ^ 2) * (((k : ℝ) + 1 / 2) * gap) =
            -(2 * t * gap) * ((k : ℝ) + 1 / 2) + (R ^ 2 * gap) * ((k : ℝ) + 1 / 2) := by ring
        rw [h1, h2t_gap]
        have h2 : (R ^ 2 * gap) * ((k : ℝ) + 1 / 2) ≤ 20 * ((k : ℝ) + 1) := by
          have : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
          have : 0 ≤ R ^ 2 * gap := by positivity
          nlinarith
        have h3 : -2 * a * ((k : ℝ) + 1 / 2) ≤ (2 * (k : ℝ) + 1) * |a| := by
          have := neg_abs_le a
          have : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
          nlinarith
        linarith
      have hden : Real.exp ((k : ℝ) * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log (N : ℝ)) =
          ((N : ℝ) ^ k) * Real.sqrt (N : ℝ) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hN_pos, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos hN_pos, mul_comm (1 / 2 : ℝ) (Real.log (N : ℝ))]
      calc Real.exp (-(2 * t - R ^ 2) * (((k : ℝ) + 1 / 2) * gap))
          ≤ Real.exp ((20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) -
              ((k : ℝ) * Real.log (N : ℝ) + (1 / 2 : ℝ) * Real.log (N : ℝ))) := Real.exp_le_exp.mpr harg
        _ = Real.exp (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) /
              (((N : ℝ) ^ k) * Real.sqrt (N : ℝ)) := by rw [Real.exp_sub, hden]
    have hprod : ((N.choose k : ℕ) : ℝ) * ∑ i ∈ I_high, Real.exp (-(2 * t) * μB i) ≤
        (((N : ℝ) ^ k) / (k.factorial : ℝ)) *
          ((Real.exp (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) / (((N : ℝ) ^ k) * Real.sqrt (N : ℝ))) *
            ((k.factorial : ℝ) * (3000 : ℝ) ^ k)) := by
      refine mul_le_mul hch_le ?_ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
      exact hsum1.trans (mul_le_mul hexp_bd hRsq_le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity))
    have hcancel : (((N : ℝ) ^ k) / (k.factorial : ℝ)) *
        ((Real.exp (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) / (((N : ℝ) ^ k) * Real.sqrt (N : ℝ))) *
          ((k.factorial : ℝ) * (3000 : ℝ) ^ k)) =
        (3000 : ℝ) ^ k * Real.exp (20 * ((k : ℝ) + 1) + (2 * (k : ℝ) + 1) * |a|) / Real.sqrt (N : ℝ) := by
      have hN_ne : ((N : ℝ) ^ k) ≠ 0 := by positivity
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      field_simp
    rw [hcancel] at hprod
    exact hprod.trans hhigh_d.le
  linarith

theorem perm_D_sq_avg_limsup_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in Filter.atTop,
      let N : ℕ := (l + 3) ^ 3
      let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
      let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
      let z : ℝ := Real.exp (-a)
      (∑ σ : Equiv.Perm (Torus l),
        (((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2)) /
          (N.factorial : ℝ) ≤ Real.exp (6 * z ^ 2) + ε := by
  obtain ⟨k0, htail⟩ := large_p_tail_eventually_lt a (half_pos hε)
  have hfin : ∀ᶠ l : ℕ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 k0,
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        let z : ℝ := Real.exp (-a)
        ((N.choose k : ℕ) : ℝ) * subTrace l (omegaAct l k) (2 * t) (BkSpace l k) ≤
          (6 * z ^ 2) ^ k / (k.factorial : ℝ) + ε / (2 * ((k0 : ℝ) + 1)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact subTrace_BkSpace_eventually_le k hk1 a (by positivity)
  filter_upwards [htail, hfin] with l htl hfk
  intro N gap t z
  have htr : (∑ σ : Equiv.Perm (Torus l),
        (((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2)) /
          (N.factorial : ℝ) = subTrace l (permAct l) (2 * t) ⊤ := by
    rw [perm_D_sq_avg_eq_trace l t, subTrace_top]
  rw [htr, subTrace_add_orth l (permAct l) (2 * t) (VPermTorus l k0),
    subTrace_VPermTorus_telescope l k0 (2 * t)]
  have hsum_W : ∑ k ∈ Finset.Icc 1 k0, subTrace l (permAct l) (2 * t) (WPermTorus l k) ≤
      ∑ k ∈ Finset.Icc 1 k0, ((6 * z ^ 2) ^ k / (k.factorial : ℝ) + ε / (2 * ((k0 : ℝ) + 1))) :=
    Finset.sum_le_sum fun k hk => (subTrace_WPermTorus_le_BkSpace l k (2 * t)).trans (hfk k hk)
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_W
  have herr_le : (((k0 + 1 - 1 : ℕ) : ℝ)) * (ε / (2 * ((k0 : ℝ) + 1))) ≤ ε / 2 := by
    have hk0_le : (k0 : ℝ) ≤ (k0 : ℝ) + 1 := by linarith
    have hsub : k0 + 1 - 1 = k0 := by omega
    rw [hsub]
    calc (k0 : ℝ) * (ε / (2 * ((k0 : ℝ) + 1)))
        ≤ ((k0 : ℝ) + 1) * (ε / (2 * ((k0 : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hk0_le (by positivity)
      _ = ε / 2 := by
          have : (k0 : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hexp_ge : 1 + ∑ k ∈ Finset.Icc 1 k0, (6 * z ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (6 * z ^ 2) := by
    have hrange : 1 + ∑ k ∈ Finset.Icc 1 k0, (6 * z ^ 2) ^ k / (k.factorial : ℝ) =
        ∑ k ∈ Finset.range (k0 + 1), (6 * z ^ 2) ^ k / (k.factorial : ℝ) := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k0)]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hset : Finset.Icc 1 k0 = Finset.Ico 1 k0.succ := by ext k; simp
      rw [hset]
    rw [hrange]
    exact Real.sum_le_exp_of_nonneg (by positivity) (k0 + 1)
  dsimp only at htl
  linarith

end PermDsqLimsup

end FerroPermCmp
