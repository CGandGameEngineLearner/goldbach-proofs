import Conjectures.EdgePublic.FerroLabelledMixingWindow.FixedKTrace

namespace FerroPermCmp

open Finset BigOperators

section HeatOpBasics

lemma torusGen_const {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (c : ℝ) :
    torusGen l A (toE fun _ : α => c) = 0 := by
  ext ω
  rw [torusGen_apply]
  simp [toE]

lemma heatOp_const {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t c : ℝ) :
    heatOp l A t (toE fun _ : α => c) = toE fun _ : α => c := by
  have heig : torusGen l A (toE fun _ : α => c) = (0 : ℝ) • toE fun _ : α => c := by
    rw [zero_smul, torusGen_const]
  rw [heatOp_eigenvalue l A t 0 heig, mul_zero, Real.exp_zero, one_smul]

lemma heatOp_sum_const {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (v : ESpace α) :
    ∑ ω : α, (heatOp l A t v).ofLp ω = ∑ ω : α, v.ofLp ω := by
  let ones : ESpace α := toE fun _ => (1 : ℝ)
  have h1 : inner ℝ ones (heatOp l A t v) = inner ℝ (heatOp l A t ones) v :=
    (heatOp_isSymmetric l A t ones v).symm
  rw [heatOp_const] at h1
  rw [inner_eq_sum, inner_eq_sum] at h1
  simpa [ones, toE] using h1

lemma heatOp_add {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (s t : ℝ) (v : ESpace α) :
    heatOp l A (s + t) v = heatOp l A s (heatOp l A t v) := by
  let hS := torusGen_isSymmetric l A
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  have h2 : heatOp l A t v = ∑ i, (Real.exp (-t * μ i) * inner ℝ (b i) v) • b i :=
    heatOp_apply_eig l A t v
  rw [h2, map_sum, heatOp_apply_eig]
  apply Finset.sum_congr rfl; intro i _
  rw [map_smul]
  have heig : torusGen l A (b i) = μ i • b i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hS.apply_eigenvectorBasis rfl i
  rw [heatOp_eigenvalue l A s (μ i) heig, smul_smul]
  dsimp only [b, μ]
  congr 1
  rw [mul_right_comm, ← Real.exp_add]
  congr 1; congr 1; ring

lemma heatOp_norm_sq_hasDerivAt {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (v : ESpace α) (t : ℝ) :
    HasDerivAt (fun s => ‖heatOp l A s v‖ ^ 2)
      (-2 * inner ℝ (heatOp l A t v) (torusGen l A (heatOp l A t v))) t := by
  have hfn : (fun s => ‖heatOp l A s v‖ ^ 2) = fun s => ∑ ω : α, ((heatOp l A s v).ofLp ω) ^ 2 :=
    funext fun s => norm_sq_eq_sum _
  rw [hfn]
  have hd : HasDerivAt (fun s => ∑ ω : α, ((heatOp l A s v).ofLp ω) ^ 2)
      (∑ ω : α, 2 * (heatOp l A t v).ofLp ω * (-(torusGen l A (heatOp l A t v)).ofLp ω)) t := by
    refine HasDerivAt.fun_sum fun ω _ => ?_
    have h1 := (heatOp_hasDerivAt_coord l A v ω t).mul (heatOp_hasDerivAt_coord l A v ω t)
    convert h1 using 1
    · funext s; simp only [Pi.mul_apply]; ring
    · ring
  convert hd using 1
  rw [inner_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ω _; ring

lemma heatOp_norm_sq_antitone {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (v : ESpace α) :
    Antitone fun s => ‖heatOp l A s v‖ ^ 2 := by
  apply antitone_of_deriv_nonpos
  · exact fun s => (heatOp_norm_sq_hasDerivAt l A v s).differentiableAt
  · intro s
    rw [(heatOp_norm_sq_hasDerivAt l A v s).deriv]
    have hnn : 0 ≤ inner ℝ (heatOp l A s v) (torusGen l A (heatOp l A s v)) := by
      rw [torusGen_inner_eq_sum_hForm]
      exact Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _
    linarith

lemma pullX_heatOp_intertwines (l k : ℕ) (x : OmegaK l k) (t : ℝ) (f : ESpace (OmegaK l k)) :
    heatOp l (permAct l) t (pullX l k x f) = pullX l k x (heatOp l (omegaAct l k) t f) := by
  let hS := torusGen_isSymmetric l (omegaAct l k)
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  have hf_eq : f = ∑ i, inner ℝ (b i) f • b i := (b.sum_repr' f).symm
  conv_lhs => rw [hf_eq, map_sum, map_sum]
  conv_rhs => rw [hf_eq, map_sum, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  have heig : torusGen l (omegaAct l k) (b i) = μ i • b i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hS.apply_eigenvectorBasis rfl i
  have heigP : torusGen l (permAct l) (pullX l k x (b i)) = μ i • pullX l k x (b i) := by
    rw [pullX_intertwines, heig, map_smul]
  rw [heatOp_eigenvalue l (permAct l) t (μ i) heigP,
    heatOp_eigenvalue l (omegaAct l k) t (μ i) heig, map_smul]

end HeatOpBasics

section NashAndMixing

lemma omegaK_nash_ineq (l k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ l + 3)
    {f : ESpace (OmegaK l k)} (hnn : ∀ y, 0 ≤ f.ofLp y) (hsum1 : ∑ y : OmegaK l k, f.ofLp y = 1)
    (M : ℕ) (hM : 1 ≤ M) :
    let R : ℝ := (l : ℝ) + 3
    let N : ℕ := (l + 3) ^ 3
    ‖f‖ ^ 2 ≤
      ((((2 * M + 1) ^ 3) ^ k : ℕ) : ℝ) * ((k : ℝ) ^ (2 * k)) / ((N : ℝ) ^ k) +
      (3 * R ^ 2 / (8 * (M : ℝ) ^ 2)) * extConst k * inner ℝ f (torusGen l (omegaAct l k) f) := by
  intro R N
  let fStar : Grid l k → ℝ := extStar l k hk f
  have hf_le_star : ‖f‖ ^ 2 ≤ ∑ z : Grid l k, (fStar z) ^ 2 := by
    rw [norm_sq_eq_sum]
    let S_inj := Finset.univ.filter fun z : Grid l k => Function.Injective z
    have hbij : ∑ y : OmegaK l k, (f.ofLp y) ^ 2 = ∑ z ∈ S_inj, (fStar z) ^ 2 := by
      refine Finset.sum_bij (fun y _ => y.1) (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
        (fun y₁ _ y₂ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
        (fun y _ => by
          dsimp only [fStar, extStar]
          have hres : resolveGrid l k hk y.1 = y := Subtype.ext (resolveGrid_of_injective l k hk y.2)
          rw [hres])
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hl1_star : ∑ z : Grid l k, |fStar z| ≤ (k : ℝ) ^ k := by
    have habs : ∀ z : Grid l k, |fStar z| = f.ofLp (resolveGrid l k hk z) := fun z =>
      abs_of_nonneg (hnn _)
    simp_rw [habs]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := resolveGrid l k hk)]
    have hfib : ∀ y : OmegaK l k,
        ∑ z ∈ Finset.univ.filter (fun z => resolveGrid l k hk z = y),
          f.ofLp (resolveGrid l k hk z) ≤ ((k : ℝ) ^ k) * f.ofLp y := by
      intro y
      have hconst : ∀ z ∈ Finset.univ.filter (fun z => resolveGrid l k hk z = y),
          f.ofLp (resolveGrid l k hk z) = f.ofLp y := fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hnn y)
      let pre : (Fin k → Fin k) → Grid l k := fun a i d =>
        if d = 0 then y.1 i 0 - ((a i).1 : ZMod (l + 3)) else y.1 i d
      have hsub : (Finset.univ.filter fun z : Grid l k => resolveGrid l k hk z = y) ⊆
          Finset.univ.image pre := by
        intro z hz
        have hres : resolveGrid l k hk z = y := (Finset.mem_filter.mp hz).2
        refine Finset.mem_image.mpr ⟨fun i => Classical.choose (resolveGrid_shift l k hk z i),
          Finset.mem_univ _, ?_⟩
        funext i d
        have ha' : y.1 i = shiftE0 l (Classical.choose (resolveGrid_shift l k hk z i)).1 (z i) := by
          rw [← hres]; exact Classical.choose_spec (resolveGrid_shift l k hk z i)
        have hd := congr_fun ha' d
        dsimp only [pre, shiftE0] at hd ⊢
        split_ifs at hd ⊢ with h0
        · subst h0; rw [hd]; ring
        · exact hd
      have hcard : (Finset.univ.filter fun z : Grid l k => resolveGrid l k hk z = y).card ≤ k ^ k :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast hcard
    calc ∑ y : OmegaK l k, ∑ z ∈ Finset.univ.filter (fun z => resolveGrid l k hk z = y),
            f.ofLp (resolveGrid l k hk z)
        ≤ ∑ y : OmegaK l k, ((k : ℝ) ^ k) * f.ofLp y := Finset.sum_le_sum fun y _ => hfib y
      _ = ((k : ℝ) ^ k) * ∑ y : OmegaK l k, f.ofLp y := (Finset.mul_sum _ _ _).symm
      _ = (k : ℝ) ^ k := by rw [hsum1, mul_one]
  let LowBox : Finset (Grid l k) :=
    Finset.univ.filter fun m : Grid l k => ∀ j : Fin k, torusDist l (m j) 0 ≤ M
  have hLowBox_card : LowBox.card ≤ ((2 * M + 1) ^ 3) ^ k := by
    have hsub : LowBox ⊆ Fintype.piFinset fun _ : Fin k =>
        Finset.univ.filter fun u : Torus l => torusDist l u 0 ≤ M := fun m hm =>
      Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2 j⟩
    calc LowBox.card
        ≤ (Fintype.piFinset fun _ : Fin k => Finset.univ.filter fun u : Torus l => torusDist l u 0 ≤ M).card :=
          Finset.card_le_card hsub
      _ = ∏ _j : Fin k, (Finset.univ.filter fun u : Torus l => torusDist l u 0 ≤ M).card := by
          rw [Fintype.card_piFinset]
      _ ≤ ∏ _j : Fin k, (2 * M + 1) ^ 3 :=
          Finset.prod_le_prod fun _ _ => card_torusBall_le l M 0
      _ = ((2 * M + 1) ^ 3) ^ k := by simp
  have hhat_bd : ∀ m : Grid l k, ‖gridHat l k fStar m‖ ^ 2 ≤ (k : ℝ) ^ (2 * k) := by
    intro m
    have h1 : ‖gridHat l k fStar m‖ ≤ (k : ℝ) ^ k := by
      unfold gridHat
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ z : Grid l k, ‖(fStar z : ℂ) * starRingEnd ℂ (gridChar l k m z)‖ = |fStar z| := fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, gridChar_norm, mul_one]
      simp_rw [hterm]
      exact hl1_star
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [← pow_mul, mul_comm k 2] at h2
  have hlow_sum : (1 / ((N : ℝ) ^ k)) * ∑ m ∈ LowBox, ‖gridHat l k fStar m‖ ^ 2 ≤
      ((((2 * M + 1) ^ 3) ^ k : ℕ) : ℝ) * ((k : ℝ) ^ (2 * k)) / ((N : ℝ) ^ k) := by
    have h1 : ∑ m ∈ LowBox, ‖gridHat l k fStar m‖ ^ 2 ≤ (LowBox.card : ℝ) * (k : ℝ) ^ (2 * k) := by
      have := Finset.sum_le_sum fun m (_ : m ∈ LowBox) => hhat_bd m
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have h2 : (LowBox.card : ℝ) ≤ ((((2 * M + 1) ^ 3) ^ k : ℕ) : ℝ) := by exact_mod_cast hLowBox_card
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
      (show (0 : ℝ) ≤ 1 / ((N : ℝ) ^ k) by positivity)
    refine h3.trans (le_of_eq (by ring))
  have hhigh_sum : (1 / ((N : ℝ) ^ k)) * ∑ m ∈ Finset.univ \ LowBox, ‖gridHat l k fStar m‖ ^ 2 ≤
      (3 * R ^ 2 / (8 * (M : ℝ) ^ 2)) * extConst k * inner ℝ f (torusGen l (omegaAct l k) f) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hterm : ∀ m ∈ Finset.univ \ LowBox,
        8 / (3 * R ^ 2) * (M : ℝ) ^ 2 * ‖gridHat l k fStar m‖ ^ 2 ≤
          freeEig l k m * ‖gridHat l k fStar m‖ ^ 2 := by
      intro m hm
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hnot : ¬ ∀ j : Fin k, torusDist l (m j) 0 ≤ M := by
        have := (Finset.mem_sdiff.mp hm).2; simpa [LowBox] using this
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      have hsingle : ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((m j d).val : ℝ) / R)) ≤ freeEig l k m :=
        Finset.single_le_sum (f := fun r : Fin k => ∑ d : Fin 3, (1 - Real.cos (2 * Real.pi * ((m r d).val : ℝ) / R)))
          (fun r _ => Finset.sum_nonneg fun d _ => by linarith [Real.cos_le_one (2 * Real.pi * ((m r d).val : ℝ) / R)])
          (Finset.mem_univ j)
      have hdist := freeEig_coord_ge_dist_sq l (m j)
      have hMle : (M : ℝ) ^ 2 ≤ (torusDist l (m j) 0 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hj.le) 2
      exact (mul_le_mul_of_nonneg_left hMle (by positivity)).trans (hdist.trans hsingle)
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hsum2 : ∑ m ∈ Finset.univ \ LowBox, freeEig l k m * ‖gridHat l k fStar m‖ ^ 2 ≤
        ∑ m : Grid l k, freeEig l k m * ‖gridHat l k fStar m‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ =>
        mul_nonneg (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun d _ => by
          linarith [Real.cos_le_one (2 * Real.pi * ((m r d).val : ℝ) / ((l : ℝ) + 3))]) (sq_nonneg _)
    have hE := grid_freeEnergy_fourier l k fStar
    have h1 : 8 / (3 * R ^ 2) * (M : ℝ) ^ 2 *
        ((1 / ((N : ℝ) ^ k)) * ∑ m ∈ Finset.univ \ LowBox, ‖gridHat l k fStar m‖ ^ 2) ≤
        freeEnergy l k fStar := by
      rw [hE]
      have := mul_le_mul_of_nonneg_left (hsum1.trans hsum2) (show (0 : ℝ) ≤ 1 / ((N : ℝ) ^ k) by positivity)
      linarith
    have h2 := h1.trans (extStar_freeEnergy_le l k hk f)
    have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 * R ^ 2 / (8 * (M : ℝ) ^ 2) by positivity)
    have hcancel : 3 * R ^ 2 / (8 * (M : ℝ) ^ 2) * (8 / (3 * R ^ 2) * (M : ℝ) ^ 2 *
        ((1 / ((N : ℝ) ^ k)) * ∑ m ∈ Finset.univ \ LowBox, ‖gridHat l k fStar m‖ ^ 2)) =
        (1 / ((N : ℝ) ^ k)) * ∑ m ∈ Finset.univ \ LowBox, ‖gridHat l k fStar m‖ ^ 2 := by
      field_simp
    rw [hcancel] at hmul
    linarith
  have hsplit : ∑ z : Grid l k, (fStar z) ^ 2 =
      (1 / ((N : ℝ) ^ k)) * ∑ m ∈ LowBox, ‖gridHat l k fStar m‖ ^ 2 +
      (1 / ((N : ℝ) ^ k)) * ∑ m ∈ Finset.univ \ LowBox, ‖gridHat l k fStar m‖ ^ 2 := by
    rw [grid_parseval, ← mul_add]
    congr 1
    have hd : Disjoint LowBox (Finset.univ \ LowBox) := Finset.disjoint_sdiff
    have hu : LowBox ∪ (Finset.univ \ LowBox) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← Finset.sum_union hd, hu]
  linarith

noncomputable def nashConst (k : ℕ) : ℝ :=
  let C0 : ℝ := 2 * (3 : ℝ) ^ (3 * k) * (k : ℝ) ^ (2 * k)
  let c1 : ℝ := (2 : ℝ) / (3 * (k : ℝ)) * (8 / (3 * extConst k)) *
    ((1 / (2 * (3 : ℝ) ^ (3 * k) * (k : ℝ) ^ (2 * k))) ^ ((2 : ℝ) / (3 * (k : ℝ)))) / 16
  max C0 (c1 ^ (-(3 * (k : ℝ) / 2))) + 1

lemma nashConst_pos (k : ℕ) : 0 < nashConst k := by
  unfold nashConst
  have : 0 ≤ max (2 * (3 : ℝ) ^ (3 * k) * (k : ℝ) ^ (2 * k))
      (((2 : ℝ) / (3 * (k : ℝ)) * (8 / (3 * extConst k)) *
        ((1 / (2 * (3 : ℝ) ^ (3 * k) * (k : ℝ) ^ (2 * k))) ^ ((2 : ℝ) / (3 * (k : ℝ)))) / 16) ^
        (-(3 * (k : ℝ) / 2))) :=
    le_trans (by positivity) (le_max_left _ _)
  linarith

theorem omegaK_l2_at_Rsq (l k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ l + 3) (x : OmegaK l k) :
    ‖heatOp l (omegaAct l k) (((l : ℝ) + 3) ^ 2) (deltaVec x)‖ ^ 2 ≤
      nashConst k / ((((l + 3) ^ 3 : ℕ) : ℝ) ^ k) := by
  let R : ℝ := (l : ℝ) + 3
  let N : ℕ := (l + 3) ^ 3
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let u : ℝ → ℝ := fun s => ‖heatOp l (omegaAct l k) s (deltaVec x)‖ ^ 2
  let C0 : ℝ := 2 * (3 : ℝ) ^ (3 * k) * (k : ℝ) ^ (2 * k)
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  by_cases hsmall : u (R ^ 2) ≤ C0 / ((N : ℝ) ^ k)
  · refine hsmall.trans ?_
    apply div_le_div_of_nonneg_right _ hNk_pos.le
    unfold nashConst
    have hle : C0 ≤ max C0
        (((2 : ℝ) / (3 * (k : ℝ)) * (8 / (3 * extConst k)) *
          ((1 / (2 * (3 : ℝ) ^ (3 * k) * (k : ℝ) ^ (2 * k))) ^ ((2 : ℝ) / (3 * (k : ℝ)))) / 16) ^
          (-(3 * (k : ℝ) / 2))) := le_max_left _ _
    dsimp only [C0] at hle
    linarith
  · push Not at hsmall
    have hu_gt : ∀ s ∈ Set.Icc (0 : ℝ) (R ^ 2), C0 / ((N : ℝ) ^ k) < u s := fun s hs =>
      lt_of_lt_of_le hsmall (heatOp_norm_sq_antitone l (omegaAct l k) (deltaVec x) hs.2)
    have hu_pos : ∀ s ∈ Set.Icc (0 : ℝ) (R ^ 2), 0 < u s := fun s hs =>
      lt_trans (by positivity) (hu_gt s hs)
    let p : ℝ := (2 : ℝ) / (3 * (k : ℝ))
    have hp_pos : 0 < p := by dsimp [p]; positivity
    let c1 : ℝ := p * (8 / (3 * extConst k)) * ((1 / C0) ^ p) / 16
    have hc1_pos : 0 < c1 := by dsimp [c1]; have := extConst_pos k; positivity
    let h : ℝ → ℝ := fun s => (u s) ^ (-p)
    have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (R ^ 2),
        ∃ d : ℝ, HasDerivAt h d s ∧ c1 * (((N : ℝ) ^ k) ^ p) / R ^ 2 ≤ d := by
      intro s hs
      have hu_s_pos : 0 < u s := hu_pos s hs
      have hu_s_gt : C0 / ((N : ℝ) ^ k) < u s := hu_gt s hs
      let fs := heatOp l (omegaAct l k) s (deltaVec x)
      have hfs_nn : ∀ y : OmegaK l k, 0 ≤ fs.ofLp y := fun y =>
        heatOp_nonneg l (omegaAct l k) hs.1 (fun z => by
          simp only [deltaVec_apply]; split_ifs <;> norm_num) y
      have hfs_sum : ∑ y : OmegaK l k, fs.ofLp y = 1 := by
        rw [heatOp_sum_const]
        rw [Finset.sum_eq_single x]
        · simp [deltaVec_apply]
        · intro y _ hne; simp [deltaVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      let ratio : ℝ := (((N : ℝ) ^ k) * u s / C0) ^ ((1 : ℝ) / (3 * (k : ℝ)))
      have hratio_gt1 : 1 < ratio := by
        dsimp only [ratio]
        have harg : 1 < ((N : ℝ) ^ k) * u s / C0 := by
          rw [one_lt_div hC0_pos]
          have := (div_lt_iff₀ hNk_pos).mp hu_s_gt
          linarith
        exact Real.one_lt_rpow harg (by positivity)
      let M : ℕ := Nat.floor ratio
      have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.lt_floor_add_one ratio
        dsimp only [M] at h0
        rw [h0] at this; norm_num at this; linarith)
      have hM_le : (M : ℝ) ≤ ratio := Nat.floor_le (by linarith)
      have hM_ge : ratio / 2 ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one ratio
        have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        linarith
      have hnash := omegaK_nash_ineq l k hk1 hk hfs_nn hfs_sum M hM1
      dsimp only at hnash
      have h2M1 : (2 * (M : ℝ) + 1) ≤ 3 * ratio := by
        have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        linarith
      have hlow_le : ((((2 * M + 1) ^ 3) ^ k : ℕ) : ℝ) * ((k : ℝ) ^ (2 * k)) / ((N : ℝ) ^ k) ≤ u s / 2 := by
        have hpow_nat : ((((2 * M + 1) ^ 3) ^ k : ℕ) : ℝ) = (2 * (M : ℝ) + 1) ^ (3 * k) := by
          push_cast; rw [← pow_mul]
        rw [hpow_nat]
        have hpow_le : (2 * (M : ℝ) + 1) ^ (3 * k) ≤ (3 * ratio) ^ (3 * k) :=
          pow_le_pow_left₀ (by positivity) h2M1 (3 * k)
        have hratio_pow : ratio ^ (3 * k) = ((N : ℝ) ^ k) * u s / C0 := by
          dsimp only [ratio]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have h3k : (1 : ℝ) / (3 * (k : ℝ)) * ((3 * k : ℕ) : ℝ) = 1 := by
            push_cast; field_simp
          rw [h3k, Real.rpow_one]
        calc (2 * (M : ℝ) + 1) ^ (3 * k) * ((k : ℝ) ^ (2 * k)) / ((N : ℝ) ^ k)
            ≤ (3 * ratio) ^ (3 * k) * ((k : ℝ) ^ (2 * k)) / ((N : ℝ) ^ k) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (by positivity)) hNk_pos.le
          _ = (3 : ℝ) ^ (3 * k) * ratio ^ (3 * k) * ((k : ℝ) ^ (2 * k)) / ((N : ℝ) ^ k) := by
              rw [mul_pow]
          _ = (3 : ℝ) ^ (3 * k) * (((N : ℝ) ^ k) * u s / C0) * ((k : ℝ) ^ (2 * k)) / ((N : ℝ) ^ k) := by
              rw [hratio_pow]
          _ = u s / 2 := by
              dsimp only [C0]
              have hN_ne : (N : ℝ) ^ k ≠ 0 := hNk_pos.ne'
              have h3_ne : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
              have hk_ne : (k : ℝ) ^ (2 * k) ≠ 0 := by positivity
              field_simp
      have hener_ge : u s / 2 ≤ (3 * R ^ 2 / (8 * (M : ℝ) ^ 2)) * extConst k * inner ℝ fs (torusGen l (omegaAct l k) fs) := by
        dsimp only [u, fs, R, N] at hnash hlow_le ⊢
        linarith
      have hM_sq_ge : ratio ^ 2 / 4 ≤ (M : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hM_ge 2
        linarith [show (ratio / 2) ^ 2 = ratio ^ 2 / 4 by ring]
      have hratio_sq : ratio ^ 2 = (((N : ℝ) ^ k) * u s / C0) ^ p := by
        dsimp only [ratio, p]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have hratio_split : (((N : ℝ) ^ k) * u s / C0) ^ p =
          (((N : ℝ) ^ k) ^ p) * ((u s) ^ p) * ((1 / C0) ^ p) := by
        rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
      have hE_ge_raw : (8 * (M : ℝ) ^ 2 / (3 * R ^ 2 * extConst k)) * (u s / 2) ≤
          inner ℝ fs (torusGen l (omegaAct l k) fs) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
        have hmul := mul_le_mul_of_nonneg_left hener_ge (show (0 : ℝ) ≤ 8 * (M : ℝ) ^ 2 / (3 * R ^ 2 * extConst k) by
          have := extConst_pos k; positivity)
        have hcancel : 8 * (M : ℝ) ^ 2 / (3 * R ^ 2 * extConst k) *
            ((3 * R ^ 2 / (8 * (M : ℝ) ^ 2)) * extConst k * inner ℝ fs (torusGen l (omegaAct l k) fs)) =
            inner ℝ fs (torusGen l (omegaAct l k) fs) := by
          have := (extConst_pos k).ne'; field_simp
        linarith
      have hdu := heatOp_norm_sq_hasDerivAt l (omegaAct l k) (deltaVec x) s
      have hdh : HasDerivAt h ((-p) * (u s) ^ (-p - 1) * (-2 * inner ℝ fs (torusGen l (omegaAct l k) fs))) s :=
        (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hu_s_pos.ne')).comp s hdu
      refine ⟨(-p) * (u s) ^ (-p - 1) * (-2 * inner ℝ fs (torusGen l (omegaAct l k) fs)), hdh, ?_⟩
      have hd_eq : (-p) * (u s) ^ (-p - 1) * (-2 * inner ℝ fs (torusGen l (omegaAct l k) fs)) =
          2 * p * (u s) ^ (-p - 1) * inner ℝ fs (torusGen l (omegaAct l k) fs) := by ring
      rw [hd_eq]
      have hstep1 : 2 * p * (u s) ^ (-p - 1) * ((8 * (M : ℝ) ^ 2 / (3 * R ^ 2 * extConst k)) * (u s / 2)) ≤
          2 * p * (u s) ^ (-p - 1) * inner ℝ fs (torusGen l (omegaAct l k) fs) :=
        mul_le_mul_of_nonneg_left hE_ge_raw (by positivity)
      refine le_trans ?_ hstep1
      have hstep2 : 2 * p * (u s) ^ (-p - 1) * ((8 * (ratio ^ 2 / 4) / (3 * R ^ 2 * extConst k)) * (u s / 2)) ≤
          2 * p * (u s) ^ (-p - 1) * ((8 * (M : ℝ) ^ 2 / (3 * R ^ 2 * extConst k)) * (u s / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by have := extConst_pos k; positivity)
        linarith
      refine le_trans ?_ hstep2
      rw [hratio_sq, hratio_split]
      have hu_cancel : (u s) ^ (-p - 1) * (u s) ^ p * u s = 1 := by
        have h1 : (u s) ^ (-p - 1) * (u s) ^ p = (u s) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hu_s_pos]; congr 1; ring
        rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ hu_s_pos.ne']
      have hrew : 2 * p * (u s) ^ (-p - 1) *
          ((8 * ((((N : ℝ) ^ k) ^ p * (u s) ^ p * (1 / C0) ^ p) / 4) / (3 * R ^ 2 * extConst k)) * (u s / 2)) =
          p * (8 / (3 * extConst k)) * ((1 / C0) ^ p) / 4 * (((N : ℝ) ^ k) ^ p) / R ^ 2 *
            ((u s) ^ (-p - 1) * (u s) ^ p * u s) := by
        have hE_ne : extConst k ≠ 0 := (extConst_pos k).ne'
        have hR_ne : R ≠ 0 := hR_pos.ne'
        field_simp
      rw [hrew, hu_cancel, mul_one]
      have hdiv : c1 * (((N : ℝ) ^ k) ^ p) / R ^ 2 =
          (1 / 4 : ℝ) * (p * (8 / (3 * extConst k)) * ((1 / C0) ^ p) / 4 * (((N : ℝ) ^ k) ^ p) / R ^ 2) := by
        dsimp only [c1]; ring
      have hpos_val : 0 ≤ p * (8 / (3 * extConst k)) * ((1 / C0) ^ p) / 4 * (((N : ℝ) ^ k) ^ p) / R ^ 2 := by
        have := extConst_pos k; positivity
      linarith
    have hcont : ContinuousOn h (Set.Icc 0 (R ^ 2)) := fun s hs =>
      let ⟨_, hd, _⟩ := hh_deriv s hs
      hd.continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) (R ^ 2), HasDerivAt h (deriv h s) s := fun s hs => by
      obtain ⟨d, hd, _⟩ := hh_deriv s ⟨hs.1.le, hs.2.le⟩
      rwa [hd.deriv]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) (by positivity : (0 : ℝ) < R ^ 2) hcont hdiff
    obtain ⟨d, hd, hd_ge⟩ := hh_deriv c ⟨hc.1.le, hc.2.le⟩
    rw [hd.deriv] at hslope
    have hdiff_ge : c1 * (((N : ℝ) ^ k) ^ p) ≤ h (R ^ 2) - h 0 := by
      have h1 : (h (R ^ 2) - h 0) / (R ^ 2) = d := by simpa [sub_zero] using hslope.symm
      have h2 := mul_le_mul_of_nonneg_right (h1 ▸ hd_ge) (sq_nonneg R)
      have hR2_ne : R ^ 2 ≠ 0 := (sq_pos_of_pos hR_pos).ne'
      rw [div_mul_cancel₀ _ hR2_ne, div_mul_cancel₀ _ hR2_ne] at h2
      exact h2
    have hh0_nn : 0 ≤ h 0 := Real.rpow_nonneg (sq_nonneg _) (-p)
    have hhR2_ge : c1 * (((N : ℝ) ^ k) ^ p) ≤ (u (R ^ 2)) ^ (-p) := by
      dsimp only [h] at hdiff_ge hh0_nn; linarith
    have hinv_exp : (-p) * (-(3 * (k : ℝ) / 2)) = 1 := by dsimp [p]; field_simp
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hhR2_ge (show -(3 * (k : ℝ) / 2) ≤ 0 by linarith)
    rw [← Real.rpow_mul (hu_pos (R ^ 2) ⟨by positivity, le_rfl⟩).le, hinv_exp, Real.rpow_one,
      Real.mul_rpow hc1_pos.le (by positivity), ← Real.rpow_mul hNk_pos.le] at hpow
    have hp_mul : p * (-(3 * (k : ℝ) / 2)) = -1 := by dsimp [p]; field_simp
    rw [hp_mul, Real.rpow_neg_one, ← div_eq_mul_inv] at hpow
    refine hpow.trans ?_
    apply div_le_div_of_nonneg_right _ hNk_pos.le
    unfold nashConst
    have hle : c1 ^ (-(3 * (k : ℝ) / 2)) ≤ max C0 (c1 ^ (-(3 * (k : ℝ) / 2))) := le_max_right _ _
    linarith

theorem omegaK_uniform_mixing (l k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ l + 3)
    (heps : (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) ≤ 1 / 2)
    {v : ℝ} (hv : ((l : ℝ) + 3) ^ 2 ≤ v) (x : OmegaK l k) :
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    ∑ y : OmegaK l k,
      |(heatOp l (omegaAct l k) v (deltaVec x)).ofLp y -
        1 / (Fintype.card (OmegaK l k) : ℝ)| ≤
      Real.sqrt (nashConst k) * Real.exp (-(1 / 4 : ℝ) * gap * (v - ((l : ℝ) + 3) ^ 2)) := by
  intro gap
  let R : ℝ := (l : ℝ) + 3
  let N : ℕ := (l + 3) ^ 3
  have hN_ge : k ≤ N := hk.trans (Nat.le_self_pow (by norm_num) (l + 3))
  have hcard_pos : (0 : ℝ) < (Fintype.card (OmegaK l k) : ℝ) := by
    have hex : Nonempty (OmegaK l k) := by
      have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
      let eN : Fin N ≃ Torus l := (Fintype.equivFinOfCardEq hT).symm
      exact ⟨⟨fun i => eN ⟨i.1, lt_of_lt_of_le i.2 hN_ge⟩,
        fun i j h => Fin.ext (congr_arg (Fin.val : Fin N → ℕ) (eN.injective h))⟩⟩
    exact_mod_cast Fintype.card_pos
  have hcard_le : (Fintype.card (OmegaK l k) : ℝ) ≤ (N : ℝ) ^ k := by
    have hnat : Fintype.card (OmegaK l k) ≤ Fintype.card (Grid l k) :=
      Fintype.card_le_of_injective (fun y : OmegaK l k => y.1) fun _ _ h => Subtype.ext h
    have hgrid : Fintype.card (Grid l k) = N ^ k := by simp [Grid, Torus, N]
    rw [hgrid] at hnat
    exact_mod_cast hnat
  let unif : ESpace (OmegaK l k) := toE fun _ => 1 / (Fintype.card (OmegaK l k) : ℝ)
  let g0 : ESpace (OmegaK l k) := heatOp l (omegaAct l k) (R ^ 2) (deltaVec x) - unif
  have hgv : heatOp l (omegaAct l k) v (deltaVec x) - unif =
      heatOp l (omegaAct l k) (v - R ^ 2) g0 := by
    dsimp only [g0]
    rw [map_sub, heatOp_const, ← heatOp_add, sub_add_cancel]
  have hmean : ∀ s : ℝ, ∑ y : OmegaK l k, (heatOp l (omegaAct l k) s g0).ofLp y = 0 := by
    intro s
    rw [heatOp_sum_const]
    dsimp only [g0]
    have hsub : ∑ y : OmegaK l k, (heatOp l (omegaAct l k) (R ^ 2) (deltaVec x) - unif).ofLp y =
        (∑ y : OmegaK l k, (heatOp l (omegaAct l k) (R ^ 2) (deltaVec x)).ofLp y) -
        ∑ y : OmegaK l k, unif.ofLp y := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [hsub, heatOp_sum_const]
    have hdx : ∑ y : OmegaK l k, (deltaVec x).ofLp y = 1 := by
      rw [Finset.sum_eq_single x]
      · simp [deltaVec_apply]
      · intro y _ hne; simp [deltaVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hun : ∑ y : OmegaK l k, unif.ofLp y = 1 := by
      simp only [unif, toE, WithLp.ofLp_toLp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [hdx, hun, sub_self]
  let φ : ℝ → ℝ := fun s => Real.exp ((1 / 2 : ℝ) * gap * s) * ‖heatOp l (omegaAct l k) s g0‖ ^ 2
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
      (Real.exp ((1 / 2 : ℝ) * gap * s) * ((1 / 2 : ℝ) * gap * 1) * ‖heatOp l (omegaAct l k) s g0‖ ^ 2 +
        Real.exp ((1 / 2 : ℝ) * gap * s) *
          (-2 * inner ℝ (heatOp l (omegaAct l k) s g0) (torusGen l (omegaAct l k) (heatOp l (omegaAct l k) s g0)))) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => Real.exp ((1 / 2 : ℝ) * gap * r))
        (Real.exp ((1 / 2 : ℝ) * gap * s) * ((1 / 2 : ℝ) * gap * 1)) s :=
      (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul ((1 / 2 : ℝ) * gap))
    exact h1.mul (heatOp_norm_sq_hasDerivAt l (omegaAct l k) g0 s)
  have hφ_anti : Antitone φ := by
    apply antitone_of_deriv_nonpos
    · exact fun s => (hφ_deriv s).differentiableAt
    · intro s
      rw [(hφ_deriv s).deriv]
      have hgap_bd := omegaK_spectral_gap_meanZero l k hN_ge (hmean s)
      have hgap_nn : 0 ≤ gap := by dsimp [gap]; linarith [Real.cos_le_one (2 * Real.pi / R)]
      have hquarter : (1 / 4 : ℝ) * gap * ‖heatOp l (omegaAct l k) s g0‖ ^ 2 ≤
          inner ℝ (heatOp l (omegaAct l k) s g0) (torusGen l (omegaAct l k) (heatOp l (omegaAct l k) s g0)) := by
        refine le_trans ?_ hgap_bd
        have h1 : (1 / 4 : ℝ) ≤ (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * (1 / 2 : ℝ) := by linarith
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hgap_nn)
          (sq_nonneg ‖heatOp l (omegaAct l k) s g0‖)
        dsimp only [R, gap] at h2 ⊢; linarith
      have hexp_pos : 0 < Real.exp ((1 / 2 : ℝ) * gap * s) := Real.exp_pos _
      have hsimp : Real.exp ((1 / 2 : ℝ) * gap * s) * ((1 / 2 : ℝ) * gap * 1) * ‖heatOp l (omegaAct l k) s g0‖ ^ 2 +
          Real.exp ((1 / 2 : ℝ) * gap * s) *
            (-2 * inner ℝ (heatOp l (omegaAct l k) s g0) (torusGen l (omegaAct l k) (heatOp l (omegaAct l k) s g0))) =
          Real.exp ((1 / 2 : ℝ) * gap * s) *
            ((1 / 2 : ℝ) * gap * ‖heatOp l (omegaAct l k) s g0‖ ^ 2 -
              2 * inner ℝ (heatOp l (omegaAct l k) s g0) (torusGen l (omegaAct l k) (heatOp l (omegaAct l k) s g0))) := by ring
      rw [hsimp]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by linarith)
  have hφ_le : φ (v - R ^ 2) ≤ φ 0 := hφ_anti (by linarith)
  dsimp only [φ] at hφ_le
  rw [mul_zero, Real.exp_zero, one_mul, heatOp_zero] at hφ_le
  have hg0_norm : ‖g0‖ ^ 2 ≤ nashConst k / ((N : ℝ) ^ k) := by
    have hpyth : ‖g0‖ ^ 2 = ‖heatOp l (omegaAct l k) (R ^ 2) (deltaVec x)‖ ^ 2 -
        1 / (Fintype.card (OmegaK l k) : ℝ) := by
      dsimp only [g0]
      rw [norm_sq_eq_sum, norm_sq_eq_sum]
      have hexp : ∀ y : OmegaK l k,
          ((heatOp l (omegaAct l k) (R ^ 2) (deltaVec x) - unif).ofLp y) ^ 2 =
          ((heatOp l (omegaAct l k) (R ^ 2) (deltaVec x)).ofLp y) ^ 2 -
          2 / (Fintype.card (OmegaK l k) : ℝ) * (heatOp l (omegaAct l k) (R ^ 2) (deltaVec x)).ofLp y +
          (1 / (Fintype.card (OmegaK l k) : ℝ)) ^ 2 := fun y => by
        change ((heatOp l (omegaAct l k) (R ^ 2) (deltaVec x)).ofLp y - 1 / (Fintype.card (OmegaK l k) : ℝ)) ^ 2 = _
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, heatOp_sum_const]
      have hdx : ∑ y : OmegaK l k, (deltaVec x).ofLp y = 1 := by
        rw [Finset.sum_eq_single x]
        · simp [deltaVec_apply]
        · intro y _ hne; simp [deltaVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hdx]; field_simp; ring
    have hl2 := omegaK_l2_at_Rsq l k hk1 hk x
    linarith [show (0 : ℝ) ≤ 1 / (Fintype.card (OmegaK l k) : ℝ) by positivity]
  have hnorm_v : ‖heatOp l (omegaAct l k) (v - R ^ 2) g0‖ ^ 2 ≤
      nashConst k / ((N : ℝ) ^ k) * Real.exp (-(1 / 2 : ℝ) * gap * (v - R ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_right (hφ_le.trans hg0_norm)
      (Real.exp_pos (-(1 / 2 : ℝ) * gap * (v - R ^ 2))).le
    have hcancel : Real.exp ((1 / 2 : ℝ) * gap * (v - R ^ 2)) *
        ‖heatOp l (omegaAct l k) (v - R ^ 2) g0‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * gap * (v - R ^ 2)) =
        ‖heatOp l (omegaAct l k) (v - R ^ 2) g0‖ ^ 2 := by
      rw [mul_right_comm, ← Real.exp_add]
      have h0 : (1 / 2 : ℝ) * gap * (v - R ^ 2) + -(1 / 2 : ℝ) * gap * (v - R ^ 2) = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (OmegaK l k)))
    (f := fun y : OmegaK l k => |(heatOp l (omegaAct l k) v (deltaVec x)).ofLp y -
      1 / (Fintype.card (OmegaK l k) : ℝ)|)
  rw [Finset.card_univ] at hcs
  have hsum_sq : ∑ y : OmegaK l k,
      |(heatOp l (omegaAct l k) v (deltaVec x)).ofLp y - 1 / (Fintype.card (OmegaK l k) : ℝ)| ^ 2 =
      ‖heatOp l (omegaAct l k) (v - R ^ 2) g0‖ ^ 2 := by
    rw [← hgv, norm_sq_eq_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [sq_abs]; rfl
  rw [hsum_sq] at hcs
  have hsq_le : (∑ y : OmegaK l k,
        |(heatOp l (omegaAct l k) v (deltaVec x)).ofLp y - 1 / (Fintype.card (OmegaK l k) : ℝ)|) ^ 2 ≤
      nashConst k * Real.exp (-(1 / 2 : ℝ) * gap * (v - R ^ 2)) := by
    calc (∑ y : OmegaK l k,
            |(heatOp l (omegaAct l k) v (deltaVec x)).ofLp y - 1 / (Fintype.card (OmegaK l k) : ℝ)|) ^ 2
        ≤ (Fintype.card (OmegaK l k) : ℝ) * ‖heatOp l (omegaAct l k) (v - R ^ 2) g0‖ ^ 2 := hcs
      _ ≤ ((N : ℝ) ^ k) * (nashConst k / ((N : ℝ) ^ k) * Real.exp (-(1 / 2 : ℝ) * gap * (v - R ^ 2))) :=
          mul_le_mul hcard_le hnorm_v (sq_nonneg _) (by positivity)
      _ = nashConst k * Real.exp (-(1 / 2 : ℝ) * gap * (v - R ^ 2)) := by
          have hN_ne : ((N : ℝ) ^ k) ≠ 0 := by positivity
          field_simp
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    Real.sqrt_mul (nashConst_pos k).le] at hsqrt
  refine hsqrt.trans (le_of_eq ?_)
  congr 1
  rw [← Real.exp_half]
  congr 1; ring

theorem perm_k_point_mixing (l k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ l + 3)
    (heps : (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) ≤ 1 / 2)
    {v : ℝ} (hv : ((l : ℝ) + 3) ^ 2 ≤ v)
    (x : OmegaK l k) (h : OmegaK l k → ℝ) {M_h : ℝ} (hbd : ∀ y, |h y| ≤ M_h) :
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    |∑ σ : Equiv.Perm (Torus l),
        (heatOp l (permAct l) v (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
          h ⟨fun i => σ (x.1 i), σ.injective.comp x.2⟩ -
      (1 / (Fintype.card (OmegaK l k) : ℝ)) * ∑ y : OmegaK l k, h y| ≤
      M_h * Real.sqrt (nashConst k) * Real.exp (-(1 / 4 : ℝ) * gap * (v - ((l : ℝ) + 3) ^ 2)) := by
  intro gap
  have hM_nn : 0 ≤ M_h := by
    have hN_ge : k ≤ (l + 3) ^ 3 := hk.trans (Nat.le_self_pow (by norm_num) (l + 3))
    exact (abs_nonneg (h x)).trans (hbd x)
  have hexp_eq : ∑ σ : Equiv.Perm (Torus l),
        (heatOp l (permAct l) v (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
          h ⟨fun i => σ (x.1 i), σ.injective.comp x.2⟩ =
      ∑ y : OmegaK l k, (heatOp l (omegaAct l k) v (deltaVec x)).ofLp y * h y := by
    have h1 : ∑ σ : Equiv.Perm (Torus l),
          (heatOp l (permAct l) v (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
            h ⟨fun i => σ (x.1 i), σ.injective.comp x.2⟩ =
        inner ℝ (heatOp l (permAct l) v (deltaVec (1 : Equiv.Perm (Torus l)))) (pullX l k x (toE h)) := by
      rw [inner_eq_sum]; rfl
    rw [h1, heatOp_isSymmetric l (permAct l) v, pullX_heatOp_intertwines, inner_eq_sum,
      Finset.sum_eq_single (1 : Equiv.Perm (Torus l))]
    · simp only [deltaVec_apply, ite_true, one_mul, pullX_apply]
      have hx1 : (⟨fun i => (1 : Equiv.Perm (Torus l)) (x.1 i), (1 : Equiv.Perm (Torus l)).injective.comp x.2⟩ :
          OmegaK l k) = x := by apply Subtype.ext; funext i; rfl
      rw [hx1]
      have h2 : (heatOp l (omegaAct l k) v (toE h)).ofLp x =
          inner ℝ (deltaVec x) (heatOp l (omegaAct l k) v (toE h)) := by
        rw [inner_eq_sum, Finset.sum_eq_single x]
        · simp [deltaVec_apply]
        · intro y _ hne; simp [deltaVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [h2, ← heatOp_isSymmetric l (omegaAct l k) v, inner_eq_sum]
      rfl
    · intro σ _ hne; simp [deltaVec_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hexp_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrew : ∀ y : OmegaK l k,
      (heatOp l (omegaAct l k) v (deltaVec x)).ofLp y * h y -
        1 / (Fintype.card (OmegaK l k) : ℝ) * h y =
      ((heatOp l (omegaAct l k) v (deltaVec x)).ofLp y - 1 / (Fintype.card (OmegaK l k) : ℝ)) * h y :=
    fun y => by ring
  simp_rw [hrew]
  have htri := Finset.abs_sum_le_sum_abs
    (fun y : OmegaK l k => ((heatOp l (omegaAct l k) v (deltaVec x)).ofLp y -
      1 / (Fintype.card (OmegaK l k) : ℝ)) * h y) Finset.univ
  have hterm : ∑ y : OmegaK l k, |((heatOp l (omegaAct l k) v (deltaVec x)).ofLp y -
        1 / (Fintype.card (OmegaK l k) : ℝ)) * h y| ≤
      M_h * ∑ y : OmegaK l k, |(heatOp l (omegaAct l k) v (deltaVec x)).ofLp y -
        1 / (Fintype.card (OmegaK l k) : ℝ)| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro y _
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd y) (abs_nonneg _)
  have hmix := omegaK_uniform_mixing l k hk1 hk heps hv x
  calc |∑ y : OmegaK l k, ((heatOp l (omegaAct l k) v (deltaVec x)).ofLp y -
          1 / (Fintype.card (OmegaK l k) : ℝ)) * h y|
      ≤ M_h * ∑ y : OmegaK l k, |(heatOp l (omegaAct l k) v (deltaVec x)).ofLp y -
          1 / (Fintype.card (OmegaK l k) : ℝ)| := htri.trans hterm
    _ ≤ M_h * (Real.sqrt (nashConst k) * Real.exp (-(1 / 4 : ℝ) * gap * (v - ((l : ℝ) + 3) ^ 2))) :=
        mul_le_mul_of_nonneg_left hmix hM_nn
    _ = M_h * Real.sqrt (nashConst k) * Real.exp (-(1 / 4 : ℝ) * gap * (v - ((l : ℝ) + 3) ^ 2)) := by ring

end NashAndMixing

end FerroPermCmp
