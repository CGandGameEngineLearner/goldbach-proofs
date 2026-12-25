import Mathlib

private lemma psd_cut_cauchy_schwarz
    (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (F G : Fin n → ℝ)
    (hSymm : M.IsSymm)
    (hPsd : ∀ H : Fin n → ℝ, 0 ≤ ∑ x : Fin n, ∑ y : Fin n, H x * M x y * H y) :
    (∑ x : Fin n, ∑ y : Fin n, F x * M x y * G y) ^ 2 ≤
      (∑ x : Fin n, ∑ y : Fin n, F x * M x y * F y) *
        (∑ x : Fin n, ∑ y : Fin n, G x * M x y * G y) := by
  set a : ℝ := ∑ x : Fin n, ∑ y : Fin n, F x * M x y * F y
  set b : ℝ := ∑ x : Fin n, ∑ y : Fin n, F x * M x y * G y
  set c : ℝ := ∑ x : Fin n, ∑ y : Fin n, G x * M x y * G y
  have ha : 0 ≤ a := hPsd F
  have hc : 0 ≤ c := hPsd G
  have hcross : ∑ x : Fin n, ∑ y : Fin n, G x * M x y * F y = b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hxy : M x y = M y x := by
      have h := congrFun (congrFun hSymm y) x
      simpa [Matrix.transpose_apply] using h
    rw [hxy]
    ring
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have h0 := hPsd (fun x => t * F x + G x)
    have hexp :
        (∑ x : Fin n, ∑ y : Fin n, (t * F x + G x) * M x y * (t * F y + G y)) =
          a * t ^ 2 + 2 * b * t + c := by
      have hterm : ∀ x y : Fin n,
          (t * F x + G x) * M x y * (t * F y + G y) =
            t ^ 2 * (F x * M x y * F y) + t * (F x * M x y * G y) +
              t * (G x * M x y * F y) + G x * M x y * G y := fun x y => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hcross]
      ring
    linarith
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hb
      have h := hquad ((-c - 1) / (2 * b))
      rw [ha0] at h
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
      have hcalc : 0 * ((-c - 1) / (2 * b)) ^ 2 + 2 * b * ((-c - 1) / (2 * b)) + c = -1 := by
        field_simp [h2b]
        ring
      linarith
    rw [ha0, hb0]
    norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b / a)
    have hmul : 0 ≤ a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) :=
      mul_nonneg ha h
    have hcalc : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) = a * c - b ^ 2 := by
      field_simp [ha0]
      ring
    linarith

private lemma kronecker_psd_closure
    (m n : ℕ) (M₁ : Matrix (Fin m) (Fin m) ℝ) (M₂ : Matrix (Fin n) (Fin n) ℝ)
    (hSymm₁ : M₁.IsSymm) (hSymm₂ : M₂.IsSymm)
    (hPsd₁ : ∀ u : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, u i * M₁ i j * u j)
    (hPsd₂ : ∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * M₂ i j * v j) :
    (∀ p q : Fin m × Fin n, M₁ p.1 q.1 * M₂ p.2 q.2 = M₁ q.1 p.1 * M₂ q.2 p.2) ∧
    ∀ w : Fin m × Fin n → ℝ,
      0 ≤ ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, w p * (M₁ p.1 q.1 * M₂ p.2 q.2) * w q := by
  constructor
  · intro p q
    have h1 : M₁ p.1 q.1 = M₁ q.1 p.1 := by
      have h := congrFun (congrFun hSymm₁ q.1) p.1
      simpa [Matrix.transpose_apply] using h
    have h2 : M₂ p.2 q.2 = M₂ q.2 p.2 := by
      have h := congrFun (congrFun hSymm₂ q.2) p.2
      simpa [Matrix.transpose_apply] using h
    rw [h1, h2]
  · intro w
    have hH : M₁.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hSymm₁.eq
    have hM₁_psd : M₁.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun x => ?_⟩
      have hx := hPsd₁ x
      have heq : star x ⬝ᵥ M₁.mulVec x = ∑ i : Fin m, ∑ j : Fin m, x i * M₁ i j * x j := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [heq]
      exact hx
    let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
    let S : Fin m → Fin m → ℝ := fun k i => Real.sqrt (hH.eigenvalues k) * U i k
    have hM₁_eq : ∀ i₁ i₂ : Fin m, M₁ i₁ i₂ = ∑ k : Fin m, S k i₁ * S k i₂ := by
      intro i₁ i₂
      have hspec := hH.spectral_theorem
      have hval := congrFun (congrFun hspec i₁) i₂
      rw [hval]
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        star_trivial]
      have hnn : 0 ≤ hH.eigenvalues k := hM₁_psd.eigenvalues_nonneg k
      have hsq : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) = hH.eigenvalues k :=
        Real.mul_self_sqrt hnn
      dsimp only [S, U]
      calc
        ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i₁ k * hH.eigenvalues k) *
            (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i₂ k
          = (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) *
              ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i₁ k *
                (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i₂ k) := by
              rw [hsq]; ring
        _ = (Real.sqrt (hH.eigenvalues k) *
              (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i₁ k) *
            (Real.sqrt (hH.eigenvalues k) *
              (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i₂ k) := by
              ring
    have hrewrite :
        (∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, w p * (M₁ p.1 q.1 * M₂ p.2 q.2) * w q) =
          ∑ k : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (∑ i₁ : Fin m, S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ *
              (∑ i₂ : Fin m, S k i₂ * w (i₂, j₂)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hM₁_eq]
      have h1 :
          (∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ i₂ : Fin m, ∑ j₂ : Fin n,
            w (i₁, j₁) * ((∑ k : Fin m, S k i₁ * S k i₂) * M₂ j₁ j₂) * w (i₂, j₂)) =
          ∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ i₂ : Fin m, ∑ j₂ : Fin n, ∑ k : Fin m,
            (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := by
        refine Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h1]
      have h2 :
          (∑ k : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (∑ i₁ : Fin m, S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ *
              (∑ i₂ : Fin m, S k i₂ * w (i₂, j₂))) =
          ∑ k : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₁ : Fin m, ∑ i₂ : Fin m,
            (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := by
        refine Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
      rw [h2]
      calc
        (∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ i₂ : Fin m, ∑ j₂ : Fin n, ∑ k : Fin m,
          (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)))
          = ∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ i₂ : Fin m, ∑ k : Fin m, ∑ j₂ : Fin n,
              (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := by
            refine Finset.sum_congr rfl fun i₁ _ =>
              Finset.sum_congr rfl fun j₁ _ =>
              Finset.sum_congr rfl fun i₂ _ => Finset.sum_comm
        _ = ∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ k : Fin m, ∑ i₂ : Fin m, ∑ j₂ : Fin n,
              (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := by
            refine Finset.sum_congr rfl fun i₁ _ =>
              Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
        _ = ∑ i₁ : Fin m, ∑ k : Fin m, ∑ j₁ : Fin n, ∑ i₂ : Fin m, ∑ j₂ : Fin n,
              (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := by
            refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ i₂ : Fin m, ∑ j₂ : Fin n,
              (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := Finset.sum_comm
        _ = ∑ k : Fin m, ∑ j₁ : Fin n, ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₂ : Fin n,
              (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ j₁ : Fin n, ∑ i₁ : Fin m, ∑ j₂ : Fin n, ∑ i₂ : Fin m,
              (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := by
            refine Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun j₁ _ =>
              Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₁ : Fin m, ∑ i₂ : Fin m,
              (S k i₁ * w (i₁, j₁)) * M₂ j₁ j₂ * (S k i₂ * w (i₂, j₂)) := by
            refine Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hrewrite]
    exact Finset.sum_nonneg fun k _ => hPsd₂ (fun j => ∑ i : Fin m, S k i * w (i, j))

private def freeze {α : Type} {k : ℕ} (m : ℕ) (u : Fin m → Bool)
    (a : (Fin k → Bool) → α) : (Fin k → Bool) → α :=
  fun v => a (fun j => if h : j.val < m then u ⟨j.val, h⟩ else v j)

private lemma freeze_snoc {α : Type} {k m : ℕ} (hm : m < k) (b : Bool)
    (u : Fin m → Bool) (a : (Fin k → Bool) → α) :
    (fun v => freeze m u a (Function.update v ⟨m, hm⟩ b)) =
      freeze (m + 1) (Fin.snoc u b) a := by
  funext v
  simp only [freeze]
  congr 1
  funext j
  by_cases hj : j.val < m
  · have hj1 : j.val < m + 1 := Nat.lt_succ_of_lt hj
    simp only [hj, hj1, ↓reduceDIte]
    have hidx : (⟨j.val, hj1⟩ : Fin (m + 1)) = (⟨j.val, hj⟩ : Fin m).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]
  · simp only [hj, ↓reduceDIte]
    by_cases hjm : j.val = m
    · have hj1 : j.val < m + 1 := by omega
      simp only [hj1, ↓reduceDIte]
      have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
      have hupd : Function.update v ⟨m, hm⟩ b j = b := by
        rw [hjeq, Function.update_self]
      have hidx : (⟨j.val, hj1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjm
      rw [hupd, hidx, Fin.snoc_last]
    · have hj1 : ¬ j.val < m + 1 := by omega
      simp only [hj1, ↓reduceDIte]
      have hjne : j ≠ ⟨m, hm⟩ := fun h => hjm (congrArg Fin.val h)
      rw [Function.update_of_ne hjne]

private lemma prod_fin_succ_bool {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    (∏ w : Fin (m + 1) → Bool, f w) =
      ∏ u : Fin m → Bool, (f (Fin.snoc u false) * f (Fin.snoc u true)) := by
  let e : ((Fin m → Bool) × Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last m))
      left_inv := fun ⟨u, b⟩ => by
        ext i
        · simp [Fin.init_snoc]
        · simp [Fin.snoc_last]
      right_inv := fun w => by
        simp }
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp [e, mul_comm]

private lemma hypercube_reflection_holder_fold
    (α : Type) (k : ℕ) (Λ : ((Fin k → Bool) → α) → ℝ)
    (hk : 1 ≤ k)
    (hfold : ∀ (i : Fin k) (a : (Fin k → Bool) → α),
      0 ≤ Λ (fun v => a (Function.update v i false)) ∧
      0 ≤ Λ (fun v => a (Function.update v i true)) ∧
      (Λ a) ^ 2 ≤
        Λ (fun v => a (Function.update v i false)) *
        Λ (fun v => a (Function.update v i true)))
    (a : (Fin k → Bool) → α) :
    |Λ a| ^ (2 ^ k) ≤ ∏ v : Fin k → Bool, Λ (fun _ => a v) := by
  have hind : ∀ m : ℕ, m ≤ k →
      (1 ≤ m → ∀ u : Fin m → Bool, 0 ≤ Λ (freeze m u a)) ∧
      |Λ a| ^ (2 ^ m) ≤ ∏ u : Fin m → Bool, |Λ (freeze m u a)| := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun h => by omega, ?_⟩
      have hf0 : ∀ u : Fin 0 → Bool, freeze 0 u a = a := fun u => by
        funext v
        simp [freeze]
      simp [hf0]
    | succ m ih =>
      intro hmk
      have hm : m < k := Nat.lt_of_succ_le hmk
      have hprev := ih (Nat.le_of_lt hm)
      have hnonneg : ∀ w : Fin (m + 1) → Bool, 0 ≤ Λ (freeze (m + 1) w a) := by
        intro w
        have hw : w = Fin.snoc (Fin.init w) (w (Fin.last m)) := (Fin.snoc_init_self w).symm
        rw [hw]
        have hf := hfold ⟨m, hm⟩ (freeze m (Fin.init w) a)
        cases hlast : w (Fin.last m)
        · rw [← freeze_snoc hm false]
          exact hf.1
        · rw [← freeze_snoc hm true]
          exact hf.2.1
      refine ⟨fun _ => hnonneg, ?_⟩
      calc
        |Λ a| ^ (2 ^ (m + 1))
          = (|Λ a| ^ (2 ^ m)) ^ 2 := by
              rw [pow_succ, pow_mul]
        _ ≤ (∏ u : Fin m → Bool, |Λ (freeze m u a)|) ^ 2 := by
              exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) hprev.2 2
        _ = ∏ u : Fin m → Bool, (Λ (freeze m u a)) ^ 2 := by
              rw [← Finset.prod_pow]
              refine Finset.prod_congr rfl fun u _ => sq_abs _
        _ ≤ ∏ u : Fin m → Bool,
              (|Λ (freeze (m + 1) (Fin.snoc u false) a)| *
                |Λ (freeze (m + 1) (Fin.snoc u true) a)|) := by
              refine Finset.prod_le_prod₀ (fun u _ => sq_nonneg _) fun u _ => ?_
              have hf := hfold ⟨m, hm⟩ (freeze m u a)
              rw [freeze_snoc hm false, freeze_snoc hm true] at hf
              rw [abs_of_nonneg hf.1, abs_of_nonneg hf.2.1]
              exact hf.2.2
        _ = ∏ w : Fin (m + 1) → Bool, |Λ (freeze (m + 1) w a)| := by
              exact (prod_fin_succ_bool (fun w => |Λ (freeze (m + 1) w a)|)).symm
  have hfinal := hind k le_rfl
  have hnn := hfinal.1 hk
  have hineq := hfinal.2
  have hprod :
      (∏ v : Fin k → Bool, |Λ (freeze k v a)|) =
        ∏ v : Fin k → Bool, Λ (fun _ => a v) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [abs_of_nonneg (hnn v)]
    congr 1
    funext _
    simp only [freeze]
    congr 1
    funext j
    simp [j.isLt]
  rw [← hprod]
  exact hineq

private lemma weighted_ld_mean_bound
    (m d : ℕ) (c Z : Fin m → ℝ) (C M : ℝ)
    (hd : 1 ≤ d) (hc : ∀ j : Fin m, 0 ≤ c j) (hZ : ∀ j : Fin m, 0 ≤ Z j)
    (hsum : (∑ j : Fin m, c j) = C) (hM : 0 ≤ M) (hZM : ∀ j : Fin m, Z j ≤ M) :
    (∑ j : Fin m, c j * (Z j) ^ ((1 : ℝ) / (d : ℝ))) ^ d ≤ C ^ d * M := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hexp_nn : 0 ≤ (1 : ℝ) / (d : ℝ) := div_nonneg zero_le_one (le_of_lt hd_pos)
  have hsum_nn : 0 ≤ ∑ j : Fin m, c j * (Z j) ^ ((1 : ℝ) / (d : ℝ)) := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (Real.rpow_nonneg (hZ j) _)
  have hsum_le :
      (∑ j : Fin m, c j * (Z j) ^ ((1 : ℝ) / (d : ℝ))) ≤ C * M ^ ((1 : ℝ) / (d : ℝ)) := by
    calc
      (∑ j : Fin m, c j * (Z j) ^ ((1 : ℝ) / (d : ℝ)))
        ≤ ∑ j : Fin m, c j * M ^ ((1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hZ j) (hZM j) hexp_nn) (hc j)
      _ = (∑ j : Fin m, c j) * M ^ ((1 : ℝ) / (d : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = C * M ^ ((1 : ℝ) / (d : ℝ)) := by rw [hsum]
  have hpow := pow_le_pow_left₀ hsum_nn hsum_le d
  rw [mul_pow] at hpow
  have hMpow : (M ^ ((1 : ℝ) / (d : ℝ))) ^ d = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    rw [one_div_mul_cancel hd_ne, Real.rpow_one]
  rw [hMpow] at hpow
  exact hpow

theorem Conjectures.Goldbach.RoughSignedHolderFoldAndReflectionPsd : (by
  classical
  exact
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (F G : Fin n → ℝ),
      M.IsSymm → (∀ H : Fin n → ℝ, 0 ≤ ∑ x : Fin n, ∑ y : Fin n, H x * M x y * H y) →
      (∑ x : Fin n, ∑ y : Fin n, F x * M x y * G y) ^ 2 ≤
        (∑ x : Fin n, ∑ y : Fin n, F x * M x y * F y) *
          (∑ x : Fin n, ∑ y : Fin n, G x * M x y * G y)) ∧
    (∀ (m n : ℕ) (M₁ : Matrix (Fin m) (Fin m) ℝ) (M₂ : Matrix (Fin n) (Fin n) ℝ),
      M₁.IsSymm → M₂.IsSymm →
      (∀ u : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, u i * M₁ i j * u j) →
      (∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * M₂ i j * v j) →
      (∀ p q : Fin m × Fin n, M₁ p.1 q.1 * M₂ p.2 q.2 = M₁ q.1 p.1 * M₂ q.2 p.2) ∧
      ∀ w : Fin m × Fin n → ℝ,
        0 ≤ ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n, w p * (M₁ p.1 q.1 * M₂ p.2 q.2) * w q) ∧
    (∀ (α : Type) (k : ℕ) (Λ : ((Fin k → Bool) → α) → ℝ),
      1 ≤ k →
      let fold0 : Fin k → ((Fin k → Bool) → α) → ((Fin k → Bool) → α) :=
        fun i a v => a (Function.update v i false)
      let fold1 : Fin k → ((Fin k → Bool) → α) → ((Fin k → Bool) → α) :=
        fun i a v => a (Function.update v i true)
      (∀ (i : Fin k) (a : (Fin k → Bool) → α),
        0 ≤ Λ (fold0 i a) ∧ 0 ≤ Λ (fold1 i a) ∧ (Λ a) ^ 2 ≤ Λ (fold0 i a) * Λ (fold1 i a)) →
      ∀ a : (Fin k → Bool) → α,
        |Λ a| ^ (2 ^ k) ≤ ∏ v : Fin k → Bool, Λ (fun _ => a v)) ∧
    (∀ (m d : ℕ) (c Z : Fin m → ℝ) (C M : ℝ),
      1 ≤ d → (∀ j : Fin m, 0 ≤ c j) → (∀ j : Fin m, 0 ≤ Z j) →
      (∑ j : Fin m, c j) = C → 0 ≤ M → (∀ j : Fin m, Z j ≤ M) →
      (∑ j : Fin m, c j * (Z j) ^ ((1 : ℝ) / (d : ℝ))) ^ d ≤ C ^ d * M)) := by
  exact ⟨psd_cut_cauchy_schwarz, kronecker_psd_closure,
    fun α k Λ hk hfold a => hypercube_reflection_holder_fold α k Λ hk hfold a,
    weighted_ld_mean_bound⟩
