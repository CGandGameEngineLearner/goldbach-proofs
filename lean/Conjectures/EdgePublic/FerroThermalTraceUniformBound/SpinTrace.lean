import Mathlib

namespace Conjectures.EdgePublic.FerroThermalTraceUniformBound

open scoped Classical

abbrev ferroX (l : ℕ) := Fin 3 → ZMod (l + 3)
abbrev ferroE (l : ℕ) := ferroX l × Fin 3
def ferroV (l : ℕ) : ℕ := (l + 3) ^ 3

def ferroTip {l : ℕ} (e : ferroE l) : ferroX l :=
  fun i : Fin 3 => e.1 i + if i = e.2 then 1 else 0

def ferroNet {l n : ℕ} (e : Fin n → ferroE l) : Equiv.Perm (ferroX l) :=
  (List.finRange n).foldl (fun (a : Equiv.Perm (ferroX l)) i => a.trans (Equiv.swap (e i).1 (ferroTip (e i)))) 1

noncomputable def ferroLen {l : ℕ} (σ : Equiv.Perm (ferroX l)) (x : ferroX l) : ℕ :=
  ((List.range (ferroV l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0

noncomputable def ferroWt {l : ℕ} (h : ℝ) (σ : Equiv.Perm (ferroX l)) : ℝ :=
  ∏ x, (2 * Real.cosh (h * (ferroLen σ x : ℝ) / 2)) ^ ((1 : ℝ) / ferroLen σ x)

noncomputable def ferroTot (l : ℕ) (β : ℝ) (f : Equiv.Perm (ferroX l) → ℝ) : ℝ :=
  ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → ferroE l, f (ferroNet e))

noncomputable def ferroBg (l : ℕ) (t : ℝ) (f : Equiv.Perm (ferroX l) → ℝ) : ℝ :=
  Real.exp (-3 * (ferroV l : ℝ) * t / 2) * ferroTot l t f

noncomputable def ferroZ (l : ℕ) (t : ℝ) : ℝ := ferroBg l t (ferroWt 0)

lemma card_ferroX (l : ℕ) : Fintype.card (ferroX l) = ferroV l := by
  simp only [ferroX, ferroV, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma card_ferroE (l : ℕ) : Fintype.card (ferroE l) = 3 * ferroV l := by
  simp only [ferroE, Fintype.card_prod, card_ferroX, Fintype.card_fin, mul_comm]

/-- Permutation matrix on spin configurations `ferroX l → Bool`:
`(permMat σ) η ζ = 1` iff `η = ζ ∘ σ`. -/
noncomputable def permMat {l : ℕ} (σ : Equiv.Perm (ferroX l)) :
    Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ :=
  fun η ζ => if η = ζ ∘ σ then 1 else 0

lemma permMat_one (l : ℕ) : permMat (1 : Equiv.Perm (ferroX l)) = 1 := by
  ext η ζ
  simp only [permMat, Equiv.Perm.coe_one, Function.comp_id, Matrix.one_apply]
  rfl

lemma permMat_mul {l : ℕ} (σ τ : Equiv.Perm (ferroX l)) :
    permMat σ * permMat τ = permMat (σ.trans τ) := by
  ext η ζ
  simp only [Matrix.mul_apply, permMat]
  rw [Finset.sum_eq_single (ζ ∘ τ)]
  · simp only [↓reduceIte, mul_one]
    have hcomp : (ζ ∘ τ) ∘ σ = ζ ∘ (σ.trans τ) := by ext x; rfl
    rw [hcomp]
  · intro θ _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_swap_symm {l : ℕ} (x y : ferroX l) :
    (permMat (Equiv.swap x y)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext η ζ
  simp only [Matrix.transpose_apply, permMat]
  have hiff : ζ = η ∘ Equiv.swap x y ↔ η = ζ ∘ Equiv.swap x y := by
    constructor <;> intro h <;> ext z
    · rw [h]; simp [Function.comp]
    · rw [h]; simp [Function.comp]
  simp [hiff]

/-- Orbit of `x` under `σ` as a `Finset`. -/
private noncomputable def permOrbit {l : ℕ} (σ : Equiv.Perm (ferroX l)) (x : ferroX l) : Finset (ferroX l) :=
  (Finset.range (ferroV l)).image fun j => (σ ^ j) x

private lemma exists_pos_pow_fix {l : ℕ} (σ : Equiv.Perm (ferroX l)) (x : ferroX l) :
    ∃ j : ℕ, 0 < j ∧ j ≤ ferroV l ∧ (σ ^ j) x = x := by
  have hcard : Fintype.card (ferroX l) < Fintype.card (Fin (ferroV l + 1)) := by
    rw [card_ferroX, Fintype.card_fin]; omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (ferroV l + 1) => (σ ^ k.val) x) hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  refine ⟨j.val - i.val, by omega, by omega, ?_⟩
  have h1 : (σ ^ i.val) ((σ ^ (j.val - i.val)) x) = (σ ^ i.val) x := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij.le, heq]
  exact (σ ^ i.val).injective h1

private lemma ferroLen_spec {l : ℕ} (σ : Equiv.Perm (ferroX l)) (x : ferroX l) :
    0 < ferroLen σ x ∧ ferroLen σ x ≤ ferroV l ∧ (σ ^ ferroLen σ x) x = x ∧
    ∀ k : ℕ, 0 < k → k < ferroLen σ x → (σ ^ k) x ≠ x := by
  obtain ⟨j0, hj0_pos, hj0_le, hj0_fix⟩ := exists_pos_pow_fix σ x
  set L := (List.range (ferroV l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))
  have hmem0 : j0 ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hj0_pos, hj0_fix⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hmem0
  cases hL : L with
  | nil => exact absurd hL hne
  | cons a tl =>
    have hhead : ferroLen σ x = a := by
      unfold ferroLen; change L.headD 0 = a; rw [hL]; rfl
    rw [hhead]
    have ha_mem : a ∈ L := by rw [hL]; simp
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha_mem
    refine ⟨ha_mem.2.1, by omega, ha_mem.2.2, fun k hk_pos hk_lt hk_fix => ?_⟩
    have hk_mem : k ∈ L := by
      simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hk_pos, hk_fix⟩
    have hsorted : L.Pairwise (· < ·) :=
      (List.pairwise_lt_range).filter _
    rw [hL, List.pairwise_cons] at hsorted
    rw [hL, List.mem_cons] at hk_mem
    rcases hk_mem with rfl | hk_tl
    · omega
    · have := hsorted.1 k hk_tl; omega

private lemma pow_eq_pow_mod_ferroLen {l : ℕ} (σ : Equiv.Perm (ferroX l)) (x : ferroX l) (k : ℕ) :
    (σ ^ k) x = (σ ^ (k % ferroLen σ x)) x := by
  have hspec := ferroLen_spec σ x
  have hq : ∀ q : ℕ, (σ ^ (ferroLen σ x * q)) x = x := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hspec.2.2.1, ih]
  conv_lhs => rw [← Nat.div_add_mod k (ferroLen σ x)]
  rw [pow_add, Equiv.Perm.mul_apply, show (σ ^ (k % ferroLen σ x)) x = (σ ^ (k % ferroLen σ x)) x from rfl]
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hq]

private lemma permOrbit_eq_range_len {l : ℕ} (σ : Equiv.Perm (ferroX l)) (x : ferroX l) :
    permOrbit σ x = (Finset.range (ferroLen σ x)).image (fun j => (σ ^ j) x) := by
  have hspec := ferroLen_spec σ x
  ext y
  simp only [permOrbit, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨j % ferroLen σ x, Nat.mod_lt j hspec.1, (pow_eq_pow_mod_ferroLen σ x j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, rfl⟩

private lemma card_permOrbit {l : ℕ} (σ : Equiv.Perm (ferroX l)) (x : ferroX l) :
    (permOrbit σ x).card = ferroLen σ x := by
  have hspec := ferroLen_spec σ x
  rw [permOrbit_eq_range_len, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  dsimp only at heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have h1 : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ i) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij.le, heq.symm]
    exact hspec.2.2.2 (j - i) (by omega) (by omega) ((σ ^ i).injective h1)
  · have h1 : (σ ^ j) ((σ ^ (i - j)) x) = (σ ^ j) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hji.le, heq]
    exact hspec.2.2.2 (i - j) (by omega) (by omega) ((σ ^ j).injective h1)

private lemma mem_permOrbit_self {l : ℕ} (σ : Equiv.Perm (ferroX l)) (x : ferroX l) :
    x ∈ permOrbit σ x := by
  rw [permOrbit_eq_range_len, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (ferroLen_spec σ x).1, by simp⟩

private lemma permOrbit_eq_of_mem {l : ℕ} (σ : Equiv.Perm (ferroX l)) {x y : ferroX l}
    (hy : y ∈ permOrbit σ x) : permOrbit σ y = permOrbit σ x := by
  rw [permOrbit_eq_range_len, Finset.mem_image] at hy
  rcases hy with ⟨a, ha, rfl⟩
  have hspec := ferroLen_spec σ x
  ext z
  simp only [permOrbit_eq_range_len, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩
    refine ⟨(j + a) % ferroLen σ x, Nat.mod_lt _ hspec.1, ?_⟩
    rw [← pow_eq_pow_mod_ferroLen, pow_add, Equiv.Perm.mul_apply]
  · rintro ⟨j, _, rfl⟩
    have hspec2 := ferroLen_spec σ ((σ ^ a) x)
    have ha_le : a < ferroLen σ x := Finset.mem_range.mp ha
    set d := j + ferroLen σ x - a
    refine ⟨d % ferroLen σ ((σ ^ a) x), Nat.mod_lt _ hspec2.1, ?_⟩
    rw [← pow_eq_pow_mod_ferroLen, ← Equiv.Perm.mul_apply, ← pow_add]
    have hda : d + a = j + ferroLen σ x := by omega
    rw [hda, pow_add, Equiv.Perm.mul_apply, hspec.2.2.1]

/-- Key identity: `ferroWt 0 σ = Matrix.trace (permMat σ)`. -/
lemma ferroWt_zero_eq_trace_permMat {l : ℕ} (σ : Equiv.Perm (ferroX l)) :
    ferroWt 0 σ = Matrix.trace (permMat σ) := by
  set Ω : Finset (Finset (ferroX l)) := Finset.univ.image (permOrbit σ)
  have hpart : (Finset.univ : Finset (ferroX l)) = Ω.biUnion id := by
    ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact ⟨permOrbit σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_permOrbit_self σ x⟩
  have hdisj : Set.PairwiseDisjoint (Ω : Set (Finset (ferroX l))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    change Disjoint O₁ O₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Ω, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hO₁ hO₂
    rcases hO₁ with ⟨x₁, rfl⟩
    rcases hO₂ with ⟨x₂, rfl⟩
    exact hne ((permOrbit_eq_of_mem σ hz₁).symm.trans (permOrbit_eq_of_mem σ hz₂))
  have hsum_inv : ∑ x : ferroX l, (1 : ℝ) / (ferroLen σ x : ℝ) = (Ω.card : ℝ) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    have hO : ∀ O ∈ Ω, ∑ x ∈ O, (1 : ℝ) / (ferroLen σ x : ℝ) = 1 := by
      intro O hO
      simp only [Ω, Finset.mem_image, Finset.mem_univ, true_and] at hO
      rcases hO with ⟨x0, rfl⟩
      have hcard_pos : (0 : ℝ) < ((permOrbit σ x0).card : ℝ) := by
        rw [card_permOrbit]; exact Nat.cast_pos.mpr (ferroLen_spec σ x0).1
      have hcongr : ∑ x ∈ permOrbit σ x0, (1 : ℝ) / (ferroLen σ x : ℝ) =
          ∑ _x ∈ permOrbit σ x0, (1 : ℝ) / ((permOrbit σ x0).card : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← card_permOrbit σ x, permOrbit_eq_of_mem σ hx]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hcard_pos.ne']
    simp only [id_eq]
    rw [Finset.sum_congr rfl hO, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hwt : ferroWt 0 σ = (2 : ℝ) ^ Ω.card := by
    unfold ferroWt
    simp only [zero_mul, zero_div, Real.cosh_zero, mul_one]
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), hsum_inv, Real.rpow_natCast]
  have htr : Matrix.trace (permMat σ) = (2 : ℝ) ^ Ω.card := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, permMat]
    rw [Finset.sum_boole]
    have hcard_eq : (Finset.univ.filter (fun η : ferroX l → Bool => η = η ∘ σ)).card = 2 ^ Ω.card := by
      have hbij : (Finset.univ.filter (fun η : ferroX l → Bool => η = η ∘ σ)).card =
          Fintype.card (Ω → Bool) := by
        refine Finset.card_bij (fun η _ O => η (Classical.choose (Finset.mem_image.mp O.2))) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro η₁ h₁ η₂ h₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have hpow : ∀ (η : ferroX l → Bool), η = η ∘ σ → ∀ k x, η ((σ ^ k) x) = η x := by
            intro η hη k x; induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              have hstep : η (σ ((σ ^ k) x)) = η ((σ ^ k) x) := (congr_fun hη ((σ ^ k) x)).symm
              rw [hstep, ih]
          ext x
          let O : Ω := ⟨permOrbit σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
          have hO_eq := congr_fun heq O
          set y := Classical.choose (Finset.mem_image.mp O.2)
          have hy_orb : permOrbit σ y = permOrbit σ x := (Classical.choose_spec (Finset.mem_image.mp O.2)).2
          have hx_in : x ∈ permOrbit σ y := by rw [hy_orb]; exact mem_permOrbit_self σ x
          rw [permOrbit_eq_range_len, Finset.mem_image] at hx_in
          rcases hx_in with ⟨k, _, hk⟩
          rw [← hk, hpow η₁ h₁ k y, hpow η₂ h₂ k y]
          exact hO_eq
        · intro g _
          let η : ferroX l → Bool := fun x => g ⟨permOrbit σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
          have hσ_orb : ∀ x, permOrbit σ (σ x) = permOrbit σ x := by
            intro x
            refine permOrbit_eq_of_mem σ ?_
            rw [permOrbit_eq_range_len, Finset.mem_image]
            have hspec := ferroLen_spec σ x
            by_cases h1 : ferroLen σ x = 1
            · refine ⟨0, by simp [h1], ?_⟩
              have := hspec.2.2.1; rw [h1, pow_one] at this; simp [this]
            · exact ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
          refine ⟨η, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext x; simp only [η, Function.comp, hσ_orb x]
          · ext ⟨O, hO⟩
            simp only [η]
            have hspec := (Classical.choose_spec (Finset.mem_image.mp hO)).2
            congr 1; exact Subtype.ext hspec
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact_mod_cast hcard_eq
  rw [hwt, htr]

/-- Adjacency swap operator `A = ∑ e, P_{swap e}` and ground-shifted Hamiltonian `H = ∑ e, (1/2)(1 - P_{swap e})`. -/
noncomputable def adjA (l : ℕ) : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ :=
  ∑ e : ferroE l, permMat (Equiv.swap e.1 (ferroTip e))

noncomputable def edgeH {l : ℕ} (x y : ferroX l) : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ :=
  (1 / 2 : ℝ) • (1 - permMat (Equiv.swap x y))

noncomputable def hamH (l : ℕ) : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ :=
  ∑ e : ferroE l, edgeH e.1 (ferroTip e)

lemma edgeH_isHermitian {l : ℕ} (x y : ferroX l) : (edgeH x y).IsHermitian := by
  unfold edgeH
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_one]
  have h := permMat_swap_symm x y
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [h]

lemma hamH_isHermitian (l : ℕ) : (hamH l).IsHermitian := by
  unfold hamH
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := edgeH_isHermitian e.1 (ferroTip e)
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma adjA_eq_hamH (l : ℕ) :
    adjA l = (3 * (ferroV l : ℝ)) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ) - (2 : ℝ) • hamH l := by
  unfold hamH edgeH adjA
  rw [Finset.smul_sum]
  have hterm : ∀ e : ferroE l,
      (2 : ℝ) • ((1 / 2 : ℝ) • ((1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ) - permMat (Equiv.swap e.1 (ferroTip e)))) =
      1 - permMat (Equiv.swap e.1 (ferroTip e)) := by
    intro e; rw [smul_smul]; norm_num
  rw [Finset.sum_congr rfl (fun e _ => hterm e), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, card_ferroE]
  have hsm : (3 * ferroV l) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ) =
      (3 * (ferroV l : ℝ)) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; push_cast; rfl
  rw [hsm]; abel

private lemma list_finRange_succ_last (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_finRange]
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_finRange]
    ext; rfl
  · have hieq : i = n := by simp at hi1; omega
    subst hieq
    rw [List.getElem_append_right (by simp)]
    simp [Fin.last]

lemma sum_permMat_ferroNet (l n : ℕ) :
    ∑ e : Fin n → ferroE l, permMat (ferroNet e) = (adjA l) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.univ_unique, Finset.sum_singleton]
    simp [ferroNet, permMat_one]
  | succ n ih =>
    rw [pow_succ, ← ih]
    have hsplit : ∀ e : Fin (n + 1) → ferroE l,
        permMat (ferroNet e) =
          permMat (ferroNet (fun i : Fin n => e i.castSucc)) *
          permMat (Equiv.swap (e (Fin.last n)).1 (ferroTip (e (Fin.last n)))) := by
      intro e
      unfold ferroNet
      rw [list_finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      exact (permMat_mul _ _).symm
    simp_rw [hsplit]
    let φ : (Fin (n + 1) → ferroE l) ≃ ((Fin n → ferroE l) × ferroE l) :=
      { toFun := fun e => (fun i => e i.castSucc, e (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun e => by
          funext i
          exact Fin.lastCases (by simp [Fin.snoc]) (fun j => by simp [Fin.snoc]) i
        right_inv := fun ⟨f, x⟩ => by
          ext i <;> simp [Fin.snoc] }
    rw [Fintype.sum_equiv φ
      (fun e => permMat (ferroNet (fun i : Fin n => e i.castSucc)) *
        permMat (Equiv.swap (e (Fin.last n)).1 (ferroTip (e (Fin.last n)))))
      (fun p => permMat (ferroNet p.1) * permMat (Equiv.swap p.2.1 (ferroTip p.2)))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only; rw [← Finset.mul_sum]; rfl

/-- Exact spectral formula for `ferroZ l t`: `ferroZ l t = ∑ i, exp (-t * λ_i(H))`. -/
theorem ferroZ_eq_sum_exp_eigenvalues (l : ℕ) (t : ℝ) :
    ferroZ l t = ∑ i : ferroX l → Bool, Real.exp (-t * (hamH_isHermitian l).eigenvalues i) := by
  have hH := hamH_isHermitian l
  set ev : (ferroX l → Bool) → ℝ := hH.eigenvalues
  set U : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ := hH.eigenvectorUnitary.1
  set Uinv : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ := (star hH.eigenvectorUnitary).1
  have hUU : Uinv * U = 1 := by
    simp [U, Uinv]
  have hUU' : U * Uinv = 1 := by
    simp [U, Uinv]
  have hspec : hamH l = U * Matrix.diagonal ev * Uinv := by
    have h := hH.spectral_theorem
    simpa [U, Uinv, ev, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using h
  have hA_diag : adjA l = U * Matrix.diagonal (fun i => 3 * (ferroV l : ℝ) - 2 * ev i) * Uinv := by
    rw [adjA_eq_hamH]
    conv_lhs => rw [hspec]
    have h1 : (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ) = U * 1 * Uinv := by
      rw [Matrix.mul_one, hUU']
    have hsm1 : (3 * (ferroV l : ℝ)) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ) =
        U * Matrix.diagonal (fun _ => 3 * (ferroV l : ℝ)) * Uinv := by
      conv_lhs => rw [h1]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; simp [Matrix.diagonal, Matrix.one_apply]
    have hsm2 : (2 : ℝ) • (U * Matrix.diagonal ev * Uinv) =
        U * Matrix.diagonal (fun i => 2 * ev i) * Uinv := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; simp [Matrix.diagonal]
    rw [hsm1, hsm2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hA_pow : ∀ n : ℕ, (adjA l) ^ n = U * Matrix.diagonal (fun i => (3 * (ferroV l : ℝ) - 2 * ev i) ^ n) * Uinv := by
    intro n; induction n with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
      exact hUU'.symm
    | succ n ih =>
      rw [pow_succ, ih, hA_diag]
      calc U * Matrix.diagonal (fun i => (3 * (ferroV l : ℝ) - 2 * ev i) ^ n) * Uinv *
            (U * Matrix.diagonal (fun i => 3 * (ferroV l : ℝ) - 2 * ev i) * Uinv)
          = U * Matrix.diagonal (fun i => (3 * (ferroV l : ℝ) - 2 * ev i) ^ n) * (Uinv * U) *
            Matrix.diagonal (fun i => 3 * (ferroV l : ℝ) - 2 * ev i) * Uinv := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (3 * (ferroV l : ℝ) - 2 * ev i) ^ n) *
            Matrix.diagonal (fun i => 3 * (ferroV l : ℝ) - 2 * ev i)) * Uinv := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (3 * (ferroV l : ℝ) - 2 * ev i) ^ (n + 1)) * Uinv := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [pow_succ]
  have htr_pow : ∀ n : ℕ, Matrix.trace ((adjA l) ^ n) = ∑ i, (3 * (ferroV l : ℝ) - 2 * ev i) ^ n := by
    intro n
    rw [hA_pow n, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have htot : ferroTot l t (ferroWt 0) =
      ∑ i : ferroX l → Bool, Real.exp ((t / 2) * (3 * (ferroV l : ℝ) - 2 * ev i)) := by
    unfold ferroTot
    have hterm : ∀ n : ℕ,
        (t / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → ferroE l, ferroWt 0 (ferroNet e)) =
        ∑ i : ferroX l → Bool, ((t / 2) * (3 * (ferroV l : ℝ) - 2 * ev i)) ^ n / (n.factorial : ℝ) := by
      intro n
      have h1 : ∑ e : Fin n → ferroE l, ferroWt 0 (ferroNet e) = Matrix.trace ((adjA l) ^ n) := by
        rw [← sum_permMat_ferroNet, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun e _ => ferroWt_zero_eq_trace_permMat (ferroNet e)
      rw [h1, htr_pow n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow]; ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun i _ => Real.summable_pow_div_factorial _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  unfold ferroZ ferroBg
  rw [htot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1; ring

/-- Weyl min-max exponential trace comparison: if a symmetric matrix `H` dominates a diagonalized
quadratic form `∑ α, λ α * ⟨b α, v⟩^2` in an orthonormal basis `b`, then for all `t ≥ 0`,
`∑ i, exp (-t * eigenvalues(H) i) ≤ ∑ α, exp (-t * λ α)`. -/
theorem weyl_exp_trace_le {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ n)) (lam : ι → ℝ)
    (hle : ∀ v : EuclideanSpace ℝ n,
      ∑ α : ι, lam α * (inner ℝ (b α) v) ^ 2 ≤ dotProduct v.ofLp (H.mulVec v.ofLp))
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : n, Real.exp (-t * hH.eigenvalues i) ≤ ∑ α : ι, Real.exp (-t * lam α) := by
  set N := Fintype.card n
  have hcard_eq : Fintype.card ι = N := by
    have h1 := Module.finrank_eq_card_basis b.toBasis
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ n) = N := by simp [N]
    omega
  let φn : Fin N ≃ n := (Fintype.equivFin n).symm
  let φι : Fin N ≃ ι := (Fintype.equivFinOfCardEq hcard_eq).symm
  let μ0 : Fin N → ℝ := hH.eigenvalues ∘ φn
  let ν0 : Fin N → ℝ := lam ∘ φι
  let pH : Equiv.Perm (Fin N) := Tuple.sort μ0
  let pB : Equiv.Perm (Fin N) := Tuple.sort ν0
  let μ : Fin N → ℝ := μ0 ∘ pH
  let ν : Fin N → ℝ := ν0 ∘ pB
  have hμ_mono : Monotone μ := Tuple.monotone_sort μ0
  have hν_mono : Monotone ν := Tuple.monotone_sort ν0
  have hpt : ∀ k : Fin N, ν k ≤ μ k := by
    intro k
    let uVec : Fin (k.val + 1) → EuclideanSpace ℝ n :=
      fun j => hH.eigenvectorBasis (φn (pH ⟨j.val, by omega⟩))
    let wVec : Fin (N - k.val) → EuclideanSpace ℝ n :=
      fun j => b (φι (pB ⟨k.val + j.val, by omega⟩))
    set U : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (Set.range uVec)
    set W : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (Set.range wVec)
    have hu_li : LinearIndependent ℝ uVec := by
      refine hH.eigenvectorBasis.orthonormal.linearIndependent.comp (fun j : Fin (k.val + 1) => φn (pH ⟨j.val, by omega⟩)) ?_
      intro j₁ j₂ h
      have h1 := pH.injective (φn.injective h)
      exact Fin.ext (by simpa using congr_arg Fin.val h1)
    have hw_li : LinearIndependent ℝ wVec := by
      refine b.orthonormal.linearIndependent.comp (fun j : Fin (N - k.val) => φι (pB ⟨k.val + j.val, by omega⟩)) ?_
      intro j₁ j₂ h
      have h1 := pB.injective (φι.injective h)
      have h2 : k.val + j₁.val = k.val + j₂.val := congr_arg Fin.val h1
      exact Fin.ext (by omega)
    have hdimU : Module.finrank ℝ U = k.val + 1 := by
      rw [finrank_span_eq_card hu_li, Fintype.card_fin]
    have hdimW : Module.finrank ℝ W = N - k.val := by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]
    have hdim_inf : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ n)) := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
      have hsup : Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ n)) ≤ N := by
        calc Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ n))
            ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := Submodule.finrank_le _
          _ = N := by simp [N]
      omega
    have hbot : (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ n)) ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hdim_inf; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    rcases hv_mem with ⟨hvU, hvW⟩
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    -- Upper bound `dotProduct v (H *ᵥ v) ≤ μ k * ‖v‖ ^ 2`
    have hH_le : dotProduct v.ofLp (H.mulVec v.ofLp) ≤ μ k * ‖v‖ ^ 2 := by
      have hv_exp : v = ∑ j : Fin N, inner ℝ (hH.eigenvectorBasis (φn (pH j))) v • hH.eigenvectorBasis (φn (pH j)) := by
        have h1 := (hH.eigenvectorBasis.sum_repr' v).symm
        rw [← Fintype.sum_equiv (pH.trans φn) _ _ (fun _ => rfl)] at h1
        exact h1
      have hcoeff0 : ∀ j : Fin N, k < j → inner ℝ (hH.eigenvectorBasis (φn (pH j))) v = 0 := by
        intro j hkj
        refine Submodule.span_induction (p := fun x _ => inner ℝ (hH.eigenvectorBasis (φn (pH j))) x = 0) ?_ ?_ ?_ ?_ hvU
        · rintro _ ⟨r, rfl⟩
          dsimp only [uVec]
          refine hH.eigenvectorBasis.orthonormal.2 ?_
          intro heq
          have := pH.injective (φn.injective heq)
          have hval : j.val = r.val := congr_arg Fin.val this
          omega
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      have hHv : H.mulVec v.ofLp =
          ∑ j : Fin N, (μ j * inner ℝ (hH.eigenvectorBasis (φn (pH j))) v) • (hH.eigenvectorBasis (φn (pH j))).ofLp := by
        conv_lhs => rw [hv_exp]
        simp only [WithLp.ofLp_sum, Matrix.mulVec_sum, WithLp.ofLp_smul, Matrix.mulVec_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hH.mulVec_eigenvectorBasis, smul_smul, mul_comm]; rfl
      have hdot : dotProduct v.ofLp (H.mulVec v.ofLp) =
          ∑ j : Fin N, μ j * (inner ℝ (hH.eigenvectorBasis (φn (pH j))) v) ^ 2 := by
        rw [hHv, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        have hinner : dotProduct v.ofLp (hH.eigenvectorBasis (φn (pH j))).ofLp =
            inner ℝ (hH.eigenvectorBasis (φn (pH j))) v := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
        rw [hinner]; ring
      have hnorm : ‖v‖ ^ 2 = ∑ j : Fin N, (inner ℝ (hH.eigenvectorBasis (φn (pH j))) v) ^ 2 := by
        have h1 := hH.eigenvectorBasis.sum_sq_norm_inner_right v
        rw [← Fintype.sum_equiv (pH.trans φn) _ _ (fun _ => rfl)] at h1
        simpa only [Real.norm_eq_abs, sq_abs, Equiv.trans_apply] using h1.symm
      rw [hdot, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjk : j ≤ k
      · exact mul_le_mul_of_nonneg_right (hμ_mono hjk) (sq_nonneg _)
      · rw [hcoeff0 j (lt_of_not_ge hjk)]; simp
    -- Lower bound `ν k * ‖v‖ ^ 2 ≤ ∑ α, lam α * (inner (b α) v) ^ 2`
    have hB_ge : ν k * ‖v‖ ^ 2 ≤ ∑ α : ι, lam α * (inner ℝ (b α) v) ^ 2 := by
      have hcoeff0 : ∀ j : Fin N, j < k → inner ℝ (b (φι (pB j))) v = 0 := by
        intro j hjk
        refine Submodule.span_induction (p := fun x _ => inner ℝ (b (φι (pB j))) x = 0) ?_ ?_ ?_ ?_ hvW
        · rintro _ ⟨r, rfl⟩
          dsimp only [wVec]
          refine b.orthonormal.2 ?_
          intro heq
          have := pB.injective (φι.injective heq)
          have hval : j.val = k.val + r.val := congr_arg Fin.val this
          omega
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      have hnorm : ‖v‖ ^ 2 = ∑ j : Fin N, (inner ℝ (b (φι (pB j))) v) ^ 2 := by
        have h1 := b.sum_sq_norm_inner_right v
        rw [← Fintype.sum_equiv (pB.trans φι) _ _ (fun _ => rfl)] at h1
        simpa only [Real.norm_eq_abs, sq_abs, Equiv.trans_apply] using h1.symm
      rw [← Fintype.sum_equiv (pB.trans φι) _ _ (fun _ => rfl), hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Equiv.trans_apply]
      by_cases hkj : k ≤ j
      · exact mul_le_mul_of_nonneg_right (hν_mono hkj) (sq_nonneg _)
      · rw [hcoeff0 j (lt_of_not_ge hkj)]; simp
    have hmul : ν k * ‖v‖ ^ 2 ≤ μ k * ‖v‖ ^ 2 := hB_ge.trans ((hle v).trans hH_le)
    exact le_of_mul_le_mul_right hmul hv_norm_pos
  rw [← Fintype.sum_equiv (pH.trans φn) _ _ (fun _ => rfl),
      ← Fintype.sum_equiv (pB.trans φι) _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : lam ((pB.trans φι) k) ≤ hH.eigenvalues ((pH.trans φn) k) := hpt k
  exact Real.exp_le_exp.mpr (by nlinarith [hk, ht])

/-- Generic lower bound: if a symmetric matrix `H` vanishes on a `K`-dimensional subspace `W`,
then `K ≤ ∑ i, exp (-t * hH.eigenvalues i)` for all `t ≥ 0`. -/
private lemma exp_trace_ge_dim_ker {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hker : ∀ v ∈ W, H.mulVec v.ofLp = 0) {t : ℝ} (ht : 0 ≤ t) :
    (Module.finrank ℝ W : ℝ) ≤ ∑ i : n, Real.exp (-t * hH.eigenvalues i) := by
  set N := Fintype.card n
  set K := Module.finrank ℝ W
  have hK_le : K ≤ N := by
    calc K ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := Submodule.finrank_le _
      _ = N := by simp [N]
  let φn : Fin N ≃ n := (Fintype.equivFin n).symm
  let μ0 : Fin N → ℝ := hH.eigenvalues ∘ φn
  let pH : Equiv.Perm (Fin N) := Tuple.sort μ0
  let μ : Fin N → ℝ := μ0 ∘ pH
  have hμ_mono : Monotone μ := Tuple.monotone_sort μ0
  have hμ_nonpos : ∀ k : Fin K, μ ⟨k.val, by omega⟩ ≤ 0 := by
    intro k
    let uVec : Fin (N - k.val) → EuclideanSpace ℝ n :=
      fun j => hH.eigenvectorBasis (φn (pH ⟨k.val + j.val, by omega⟩))
    let U : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (Set.range uVec)
    have hu_li : LinearIndependent ℝ uVec := by
      refine hH.eigenvectorBasis.orthonormal.linearIndependent.comp (fun j : Fin (N - k.val) => φn (pH ⟨k.val + j.val, by omega⟩)) ?_
      intro j₁ j₂ h
      have h1 := pH.injective (φn.injective h)
      have h2 : k.val + j₁.val = k.val + j₂.val := congr_arg Fin.val h1
      exact Fin.ext (by omega)
    have hdim_inf : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ n)) := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
      have hdimU : Module.finrank ℝ U = N - k.val := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
      have hsup : Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ n)) ≤ N := by
        calc Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ n))
            ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := Submodule.finrank_le _
          _ = N := by simp [N]
      omega
    have hbot : (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ n)) ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hdim_inf; omega
    obtain ⟨v, ⟨hvU, hvW⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hdot0 : dotProduct v.ofLp (H.mulVec v.ofLp) = 0 := by rw [hker v hvW, dotProduct_zero]
    have hcoeff0 : ∀ j : Fin N, j.val < k.val → inner ℝ (hH.eigenvectorBasis (φn (pH j))) v = 0 := by
      intro j hjk
      refine Submodule.span_induction (p := fun x _ => inner ℝ (hH.eigenvectorBasis (φn (pH j))) x = 0) ?_ ?_ ?_ ?_ hvU
      · rintro _ ⟨r, rfl⟩
        dsimp only [uVec]
        refine hH.eigenvectorBasis.orthonormal.2 ?_
        intro heq
        have := pH.injective (φn.injective heq)
        have hval : j.val = k.val + r.val := congr_arg Fin.val this
        omega
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hv_exp : v = ∑ j : Fin N, inner ℝ (hH.eigenvectorBasis (φn (pH j))) v • hH.eigenvectorBasis (φn (pH j)) := by
      have h1 := (hH.eigenvectorBasis.sum_repr' v).symm
      rw [← Fintype.sum_equiv (pH.trans φn) _ _ (fun _ => rfl)] at h1
      exact h1
    have hHv : H.mulVec v.ofLp =
        ∑ j : Fin N, (μ j * inner ℝ (hH.eigenvectorBasis (φn (pH j))) v) • (hH.eigenvectorBasis (φn (pH j))).ofLp := by
      conv_lhs => rw [hv_exp]
      simp only [WithLp.ofLp_sum, Matrix.mulVec_sum, WithLp.ofLp_smul, Matrix.mulVec_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hH.mulVec_eigenvectorBasis, smul_smul, mul_comm]; rfl
    have hdot : dotProduct v.ofLp (H.mulVec v.ofLp) =
        ∑ j : Fin N, μ j * (inner ℝ (hH.eigenvectorBasis (φn (pH j))) v) ^ 2 := by
      rw [hHv, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      have hinner : dotProduct v.ofLp (hH.eigenvectorBasis (φn (pH j))).ofLp =
          inner ℝ (hH.eigenvectorBasis (φn (pH j))) v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
      rw [hinner]; ring
    have hnorm : ‖v‖ ^ 2 = ∑ j : Fin N, (inner ℝ (hH.eigenvectorBasis (φn (pH j))) v) ^ 2 := by
      have h1 := hH.eigenvectorBasis.sum_sq_norm_inner_right v
      rw [← Fintype.sum_equiv (pH.trans φn) _ _ (fun _ => rfl)] at h1
      simpa only [Real.norm_eq_abs, sq_abs, Equiv.trans_apply] using h1.symm
    have hge : μ ⟨k.val, by omega⟩ * ‖v‖ ^ 2 ≤ dotProduct v.ofLp (H.mulVec v.ofLp) := by
      rw [hdot, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hkj : k.val ≤ j.val
      · exact mul_le_mul_of_nonneg_right (hμ_mono (show (⟨k.val, by omega⟩ : Fin N) ≤ j from hkj)) (sq_nonneg _)
      · rw [hcoeff0 j (by omega)]; simp
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    nlinarith
  rw [← Fintype.sum_equiv (pH.trans φn) _ _ (fun _ => rfl)]
  let S : Finset (Fin N) := Finset.univ.filter fun j => j.val < K
  have hcardS : S.card = K := by
    have hbij : S.card = (Finset.univ : Finset (Fin K)).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro k _; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  calc (K : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by rw [Finset.sum_const, hcardS, nsmul_eq_mul, mul_one]
    _ ≤ ∑ j ∈ S, Real.exp (-t * μ j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hlt : j.val < K := (Finset.mem_filter.mp hj).2
        exact Real.one_le_exp (by nlinarith [hμ_nonpos ⟨j.val, hlt⟩, ht])
    _ ≤ ∑ j : Fin N, Real.exp (-t * μ j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => (Real.exp_pos _).le

/-- Ground-state multiplicity lower bound: `(ferroV l : ℝ) + 1 ≤ ferroZ l t` for all `t ≥ 0`. -/
theorem ferroZ_ge_ground_mult (l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (ferroV l : ℝ) + 1 ≤ ferroZ l t := by
  rw [ferroZ_eq_sum_exp_eigenvalues]
  let sVec : Fin (ferroV l + 1) → EuclideanSpace ℝ (ferroX l → Bool) := fun k =>
    WithLp.toLp 2 (fun η : ferroX l → Bool => if (Finset.univ.filter (fun x => η x = true)).card = k.val then (1 : ℝ) else 0)
  have hs_ne : ∀ k : Fin (ferroV l + 1), sVec k ≠ 0 := by
    intro k
    have hk_le : k.val ≤ (Finset.univ : Finset (ferroX l)).card := by
      rw [Finset.card_univ, card_ferroX]; omega
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hk_le
    let η0 : ferroX l → Bool := fun x => decide (x ∈ S)
    intro h0
    have hval := congr_fun (congr_arg WithLp.ofLp h0) η0
    have hfilt : (Finset.univ.filter (fun x => η0 x = true)) = S := by
      ext x; simp [η0]
    simp only [sVec, hfilt, hScard, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] at hval
    norm_num at hval
  have hs_orth : ∀ i j : Fin (ferroV l + 1), i ≠ j → inner ℝ (sVec i) (sVec j) = 0 := by
    intro i j hij
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_eq_zero fun η _ => ?_
    simp only [sVec, star_trivial]
    split_ifs with h1 h2
    · exfalso; exact hij (Fin.ext (by omega))
    · simp
    · simp
    · simp
  have hs_li : LinearIndependent ℝ sVec := by
    refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
    have h0 := congr_arg (inner ℝ (sVec i)) hc
    rw [inner_zero_right, inner_sum] at h0
    have hterm : ∑ j ∈ s, inner ℝ (sVec i) (c j • sVec j) = c i * inner ℝ (sVec i) (sVec i) := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right]
      · intro j _ hji; rw [inner_smul_right, hs_orth i j hji.symm, mul_zero]
      · intro hni; exact absurd hi hni
    rw [hterm] at h0
    have hpos : inner ℝ (sVec i) (sVec i) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos (norm_pos_iff.mpr (hs_ne i))).ne'
    exact (mul_eq_zero.mp h0).resolve_right hpos
  have hs_ker : ∀ k : Fin (ferroV l + 1), (hamH l).mulVec (sVec k).ofLp = 0 := by
    intro k
    have hperm : ∀ σ : Equiv.Perm (ferroX l), (permMat σ).mulVec (sVec k).ofLp = (sVec k).ofLp := by
      intro σ; ext η
      simp only [Matrix.mulVec, dotProduct, permMat]
      rw [Finset.sum_eq_single (η ∘ σ.symm)]
      · have hcomp : (η ∘ σ.symm) ∘ σ = η := by ext x; simp
        simp only [hcomp, ↓reduceIte, one_mul, sVec]
        have hcard_eq : (Finset.univ.filter (fun x => (η ∘ σ.symm) x = true)).card =
            (Finset.univ.filter (fun x => η x = true)).card := by
          refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hx ⊢; exact hx
          · intro x₁ _ x₂ _ h; exact σ.symm.injective h
          · intro y hy; refine ⟨σ y, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hy ⊢; simpa using hy
        rw [hcard_eq]
      · intro ζ _ hne
        have hneq : η ≠ ζ ∘ σ := by
          intro h; apply hne; ext x; rw [h]; simp
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold hamH edgeH
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hperm, sub_self, smul_zero]
  let W : Submodule ℝ (EuclideanSpace ℝ (ferroX l → Bool)) := Submodule.span ℝ (Set.range sVec)
  have hdimW : Module.finrank ℝ W = ferroV l + 1 := by
    rw [finrank_span_eq_card hs_li, Fintype.card_fin]
  have hkerW : ∀ v ∈ W, (hamH l).mulVec v.ofLp = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun x _ => (hamH l).mulVec x.ofLp = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, rfl⟩; exact hs_ker r
    · simp
    · intro x y _ _ hx hy; rw [WithLp.ofLp_add, Matrix.mulVec_add, hx, hy, add_zero]
    · intro c x _ hx; rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hx, smul_zero]
  have hge := exp_trace_ge_dim_ker (hamH_isHermitian l) W hkerW ht
  rw [hdimW] at hge
  push_cast at hge
  exact hge

end Conjectures.EdgePublic.FerroThermalTraceUniformBound
