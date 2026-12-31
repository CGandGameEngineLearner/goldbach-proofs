import Mathlib
import Conjectures.EdgePublic.FerroPermutationComparison

open scoped BigOperators Real ComplexConjugate Matrix

namespace FerroSpinGap

abbrev X (l : ℕ) := Fin 3 → ZMod (l + 3)
abbrev E (l : ℕ) := X l × Fin 3
abbrev V (l : ℕ) := (l + 3) ^ 3

def tip {l : ℕ} (e : E l) : X l := fun i => e.1 i + if i = e.2 then 1 else 0

def net {l n : ℕ} (e : Fin n → E l) : Equiv.Perm (X l) :=
  (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1

def R (l : ℕ) : ℝ := (l : ℝ) + 3
noncomputable def gap (l : ℕ) : ℝ := 1 - Real.cos (2 * Real.pi / R l)

def fix {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) : ℝ :=
  (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card : ℝ)

noncomputable def tot (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → E l, f (net e))

noncomputable def bg (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  Real.exp (-3 * (V l : ℝ) * t / 2) * tot l t f

noncomputable def W (l : ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  bg l t (fix p) - (if p = 0 then 0 else bg l t (fix (p - 1)))

lemma card_X (l : ℕ) : Fintype.card (X l) = V l := by
  simp [X, V, ZMod.card]

lemma tip_ne {l : ℕ} (e : E l) : tip e ≠ e.1 := by
  intro h
  have := congr_fun h e.2
  simp [tip] at this
  have h1 : (1 : ZMod (l + 3)) ≠ 0 := by
    have : Fact (1 < l + 3) := ⟨by omega⟩
    exact one_ne_zero
  exact h1 this

lemma card_E (l : ℕ) : Fintype.card (E l) = 3 * V l := by
  simp [E, mul_comm]

lemma R_ge_three (l : ℕ) : 3 ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
lemma R_pos (l : ℕ) : 0 < R l := by linarith [R_ge_three l]
lemma V_pos (l : ℕ) : 0 < V l := by unfold V; positivity
lemma V_real_pos (l : ℕ) : (0 : ℝ) < V l := Nat.cast_pos.mpr (V_pos l)
lemma V_eq_R_pow (l : ℕ) : (V l : ℝ) = R l ^ 3 := by unfold V R; push_cast; ring
lemma V_ge_27 (l : ℕ) : 27 ≤ V l := by
  unfold V
  exact Nat.pow_le_pow_left (by omega : 3 ≤ l + 3) 3

lemma gap_pos (l : ℕ) : 0 < gap l := by
  unfold gap
  have hR := R_ge_three l
  have hθ0 : 0 < 2 * Real.pi / R l := by positivity
  have hθ1 : 2 * Real.pi / R l < Real.pi := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi / R l) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθ1.le⟩ hθ0
  linarith

/-! ### Sector spaces and Heisenberg Hamiltonian -/

abbrev HSec (l p : ℕ) := {A : Finset (X l) // A.card = p}
abbrev Vec (l p : ℕ) := EuclideanSpace ℝ (HSec l p)

lemma card_HSec (l p : ℕ) : Fintype.card (HSec l p) = Nat.choose (V l) p := by
  rw [show Fintype.card (HSec l p) = (Finset.univ.powersetCard p).card by
    refine Fintype.card_of_subtype (Finset.univ.powersetCard p) ?_
    intro A; simp [Finset.mem_powersetCard]]
  rw [Finset.card_powersetCard, Finset.card_univ, card_X]

lemma card_HSec_pos {l p : ℕ} (hp : p ≤ V l) : 0 < Fintype.card (HSec l p) := by
  rw [card_HSec]; exact Nat.choose_pos hp

lemma card_HSec_lt_succ {l p : ℕ} (hp : 2 * (p + 1) ≤ V l) :
    Fintype.card (HSec l p) < Fintype.card (HSec l (p + 1)) := by
  rw [card_HSec, card_HSec]
  have h1 : Nat.choose (V l) (p + 1) * (p + 1) = Nat.choose (V l) p * (V l - p) :=
    Nat.choose_succ_right_eq (V l) p
  have hpos : 0 < Nat.choose (V l) p := Nat.choose_pos (by omega)
  have hlt : p + 1 < V l - p := by omega
  nlinarith

def permAction {l p : ℕ} (σ : Equiv.Perm (X l)) : HSec l p ≃ HSec l p where
  toFun A := ⟨A.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, A.2]⟩
  invFun A := ⟨A.1.image σ.symm, by rw [Finset.card_image_of_injective _ σ.symm.injective, A.2]⟩
  left_inv A := by ext x; simp [Finset.mem_image]
  right_inv A := by ext x; simp [Finset.mem_image]

@[simp] lemma permAction_val {l p : ℕ} (σ : Equiv.Perm (X l)) (A : HSec l p) :
    (permAction σ A).1 = A.1.image σ := rfl

lemma permAction_one {l p : ℕ} : permAction (l := l) (p := p) 1 = Equiv.refl _ := by
  ext A x; simp [permAction]

lemma permAction_trans {l p : ℕ} (σ τ : Equiv.Perm (X l)) (A : HSec l p) :
    permAction (σ.trans τ) A = permAction τ (permAction σ A) := by
  ext x; simp [permAction, Finset.mem_image]

lemma permAction_swap_invol {l p : ℕ} (x y : X l) (A : HSec l p) :
    permAction (Equiv.swap x y) (permAction (Equiv.swap x y) A) = A := by
  ext z; simp [permAction, Finset.mem_image]

noncomputable def permMat {l p : ℕ} (σ : Equiv.Perm (X l)) : Matrix (HSec l p) (HSec l p) ℝ :=
  fun A B => if permAction σ B = A then 1 else 0

lemma permMat_one {l p : ℕ} : permMat (l := l) (p := p) 1 = 1 := by
  ext A B; simp [permMat, permAction_one, Matrix.one_apply, eq_comm]

lemma permMat_mul {l p : ℕ} (σ τ : Equiv.Perm (X l)) :
    permMat (l := l) (p := p) τ * permMat σ = permMat (σ.trans τ) := by
  ext A B
  simp only [Matrix.mul_apply, permMat, permAction_trans]
  rw [Finset.sum_eq_single (permAction σ B)]
  · simp
  · intro C _ hC; simp [Ne.symm hC]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permMat_mulVec {l p : ℕ} (σ : Equiv.Perm (X l)) (ψ : HSec l p → ℝ) (A : HSec l p) :
    (permMat σ *ᵥ ψ) A = ψ (permAction σ.symm A) := by
  simp only [Matrix.mulVec, dotProduct, permMat]
  rw [Finset.sum_eq_single (permAction σ.symm A)]
  · have h : permAction σ (permAction σ.symm A) = A := by
      ext z; simp [permAction, Finset.mem_image]
    simp [h]
  · intro B _ hB
    have : permAction σ B ≠ A := by
      intro h; apply hB; rw [← h]; ext z; simp [permAction, Finset.mem_image]
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permMat_swap_mulVec {l p : ℕ} (x y : X l) (ψ : HSec l p → ℝ) (A : HSec l p) :
    (permMat (Equiv.swap x y) *ᵥ ψ) A = ψ (permAction (Equiv.swap x y) A) := by
  rw [permMat_mulVec, Equiv.symm_swap]

lemma permMat_swap_isHermitian {l p : ℕ} (x y : X l) :
    (permMat (l := l) (p := p) (Equiv.swap x y)).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, star_trivial, permMat]
  have hiff : permAction (Equiv.swap x y) A = B ↔ permAction (Equiv.swap x y) B = A := by
    constructor <;> intro h <;> rw [← h, permAction_swap_invol]
  by_cases h : permAction (Equiv.swap x y) B = A
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

lemma trace_permMat {l p : ℕ} (σ : Equiv.Perm (X l)) :
    Matrix.trace (permMat (l := l) (p := p) σ) = fix p σ := by
  simp only [Matrix.trace, Matrix.diag, permMat, fix]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨A.2, congr_arg Subtype.val hA⟩
  · intro A₁ _ A₂ _ h; exact Subtype.ext h
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    exact ⟨⟨A, hA.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Subtype.ext hA.2, rfl⟩

noncomputable def sumP (l p : ℕ) : Matrix (HSec l p) (HSec l p) ℝ :=
  ∑ e : E l, permMat (Equiv.swap e.1 (tip e))

noncomputable def HMat (l p : ℕ) : Matrix (HSec l p) (HSec l p) ℝ :=
  (1 / 2 : ℝ) • ((3 * (V l : ℝ)) • (1 : Matrix (HSec l p) (HSec l p) ℝ) - sumP l p)

lemma HMat_eq_sum (l p : ℕ) :
    HMat l p = (1 / 2 : ℝ) • ∑ e : E l, ((1 : Matrix (HSec l p) (HSec l p) ℝ) - permMat (Equiv.swap e.1 (tip e))) := by
  unfold HMat sumP
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_E]
  ext A B
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

lemma HMat_isHermitian (l p : ℕ) : (HMat l p).IsHermitian := by
  rw [HMat_eq_sum, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (permMat_swap_isHermitian e.1 (tip e)).eq]

lemma sumP_pow (l p n : ℕ) :
    (sumP l p) ^ n = ∑ e : Fin n → E l, permMat (net e) := by
  induction n with
  | zero =>
    simp only [pow_zero, Fintype.sum_unique]
    unfold net
    simp [List.finRange_zero, permMat_one]
  | succ n ih =>
    rw [pow_succ', ih, sumP, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let eSnoc : (E l × (Fin n → E l)) ≃ (Fin (n + 1) → E l) :=
      { toFun := fun p => @Fin.snoc n (fun _ => E l) p.2 p.1
        invFun := fun g => (g (Fin.last n), Fin.init g)
        left_inv := fun ⟨a, f⟩ => by
          apply Prod.ext
          · exact Fin.snoc_last (α := fun _ => E l) a f
          · funext i; exact Fin.snoc_castSucc (α := fun _ => E l) a f i
        right_inv := fun g => by funext i; exact congr_fun (Fin.snoc_init_self g) i }
    refine Fintype.sum_equiv eSnoc _ _ ?_
    rintro ⟨a, f⟩
    dsimp only [eSnoc, Equiv.coe_fn_mk]
    rw [permMat_mul]
    congr 1
    unfold net
    rw [List.finRange_succ_last, List.foldl_concat]
    have hinit : List.foldl (fun (acc : Equiv.Perm (X l)) i =>
        acc.trans (Equiv.swap ((@Fin.snoc n (fun _ => E l) f a i).1) (tip (@Fin.snoc n (fun _ => E l) f a i)))) 1
        (List.map Fin.castSucc (List.finRange n)) =
        List.foldl (fun (acc : Equiv.Perm (X l)) i =>
        acc.trans (Equiv.swap (f i).1 (tip (f i)))) 1 (List.finRange n) := by
      rw [List.foldl_map]
      congr 1; funext acc i
      rw [Fin.snoc_castSucc (α := fun _ => E l) a f i]
    rw [hinit, Fin.snoc_last (α := fun _ => E l) a f]

lemma bg_fix_eq_sum_exp_of_eigenbasis {l p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (HSec l p → ℝ)) (lam : ι → ℝ) (t : ℝ)
    (heig : ∀ i : ι, HMat l p *ᵥ b i = lam i • b i) :
    bg l t (fix p) = ∑ i : ι, Real.exp (-t * lam i) := by
  have hsumP_eig : ∀ i : ι, sumP l p *ᵥ b i = (3 * (V l : ℝ) - 2 * lam i) • b i := by
    intro i
    have hH := heig i
    unfold HMat at hH
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hH
    ext A
    have := congr_fun hH A
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
    linarith
  have hpow_eig : ∀ n : ℕ, ∀ i : ι, (sumP l p) ^ n *ᵥ b i = (3 * (V l : ℝ) - 2 * lam i) ^ n • b i := by
    intro n i; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hsumP_eig, smul_smul, pow_succ', mul_comm]
  have htr_pow : ∀ n : ℕ, ∑ e : Fin n → E l, fix p (net e) =
      ∑ i : ι, (3 * (V l : ℝ) - 2 * lam i) ^ n := by
    intro n
    have h1 : ∑ e : Fin n → E l, fix p (net e) = Matrix.trace ((sumP l p) ^ n) := by
      rw [sumP_pow, Matrix.trace_sum]; apply Finset.sum_congr rfl; intro e _; exact (trace_permMat (net e)).symm
    rw [h1]
    let L : Module.End ℝ (HSec l p → ℝ) := Matrix.toLin' ((sumP l p) ^ n)
    have htr : Matrix.trace ((sumP l p) ^ n) = LinearMap.trace ℝ (HSec l p → ℝ) L := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (HSec l p)) L]
      congr 1; ext A B
      simp only [L, LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
        Matrix.mulVec_single, Pi.basisFun_repr, MulOpposite.op_one, one_smul, Matrix.col_apply]
    rw [htr, LinearMap.trace_eq_matrix_trace ℝ b L]
    simp only [Matrix.trace, Matrix.diag]
    apply Finset.sum_congr rfl; intro i _
    simp only [LinearMap.toMatrix_apply, L, Matrix.toLin'_apply, hpow_eig n i, map_smul,
      b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  unfold bg tot
  simp_rw [htr_pow, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun i _ => by
    have h := Real.summable_pow_div_factorial ((t / 2) * (3 * (V l : ℝ) - 2 * lam i))
    refine h.congr fun n => ?_
    rw [mul_pow]; ring)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have htsum : ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) * (3 * (V l : ℝ) - 2 * lam i) ^ n =
      Real.exp ((t / 2) * (3 * (V l : ℝ) - 2 * lam i)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    congr 1; funext n; rw [mul_pow]; ring
  rw [htsum, ← Real.exp_add]; congr 1; ring

lemma quad_HMat {l p : ℕ} (ψ : HSec l p → ℝ) :
    dotProduct ψ (HMat l p *ᵥ ψ) =
      (1 / 4 : ℝ) * ∑ e : E l, ∑ A : HSec l p, (ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A) ^ 2 := by
  rw [HMat_eq_sum]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have h1 : ∀ e : E l,
      dotProduct ψ (((1 : Matrix (HSec l p) (HSec l p) ℝ) - permMat (Equiv.swap e.1 (tip e))) *ᵥ ψ) =
        (1 / 2 : ℝ) * ∑ A : HSec l p, (ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A) ^ 2 := by
    intro e
    set σ := Equiv.swap e.1 (tip e)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hpm : dotProduct ψ (permMat σ *ᵥ ψ) = ∑ A : HSec l p, ψ A * ψ (permAction σ A) := by
      unfold dotProduct; apply Finset.sum_congr rfl; intro A _
      rw [permMat_swap_mulVec]
    rw [hpm]
    change (∑ A, ψ A * ψ A) - (∑ A, ψ A * ψ (permAction σ A)) = _
    have hsq : ∑ A : HSec l p, ψ (permAction σ A) ^ 2 = ∑ A : HSec l p, ψ A ^ 2 :=
      Fintype.sum_equiv (permAction σ) _ _ (fun _ => rfl)
    have hcross : ∑ A : HSec l p, ψ A * ψ (permAction σ A) = ∑ A : HSec l p, ψ (permAction σ A) * ψ A :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hexp : ∑ A : HSec l p, (ψ (permAction σ A) - ψ A) ^ 2 =
        (∑ A, ψ (permAction σ A) ^ 2) - 2 * (∑ A, ψ (permAction σ A) * ψ A) + ∑ A, ψ A ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hss : ∑ A : HSec l p, ψ A * ψ A = ∑ A : HSec l p, ψ A ^ 2 :=
      Finset.sum_congr rfl fun _ _ => (sq _).symm
    rw [hexp, hsq, hcross, hss]; ring
  simp_rw [h1, ← Finset.mul_sum]; ring

lemma quad_HMat_nonneg {l p : ℕ} (ψ : HSec l p → ℝ) :
    0 ≤ dotProduct ψ (HMat l p *ᵥ ψ) := by
  rw [quad_HMat]
  positivity

/-! ### Raising and lowering operators `Sp`, `Sm` -/

noncomputable def Sp (l p : ℕ) : (HSec l (p + 1) → ℝ) →ₗ[ℝ] (HSec l p → ℝ) where
  toFun ψ B := ∑ x : {x : X l // x ∉ B.1}, ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩
  map_add' _ _ := by ext B; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext B; simp [Finset.mul_sum]

noncomputable def Sm (l p : ℕ) : (HSec l p → ℝ) →ₗ[ℝ] (HSec l (p + 1) → ℝ) where
  toFun φ A := ∑ x : {x : X l // x ∈ A.1}, φ ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; rfl⟩
  map_add' _ _ := by ext A; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext A; simp [Finset.mul_sum]

lemma Sp_Sm_adjoint (l p : ℕ) (ψ : HSec l (p + 1) → ℝ) (φ : HSec l p → ℝ) :
    dotProduct (Sp l p ψ) φ = dotProduct ψ (Sm l p φ) := by
  simp only [dotProduct, Sp, Sm, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  refine Fintype.sum_equiv
    { toFun := fun ⟨B, x⟩ => ⟨⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩,
        ⟨x.1, Finset.mem_insert_self x.1 B.1⟩⟩
      invFun := fun ⟨A, y⟩ => ⟨⟨A.1.erase y.1, by rw [Finset.card_erase_of_mem y.2, A.2]; rfl⟩,
        ⟨y.1, Finset.notMem_erase y.1 A.1⟩⟩
      left_inv := fun ⟨B, x⟩ => by
        have hB : (⟨(insert x.1 B.1).erase x.1, by rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _), Finset.card_insert_of_notMem x.2, B.2]; rfl⟩ : HSec l p) = B :=
          Subtype.ext (Finset.erase_insert x.2)
        refine Sigma.ext hB ?_
        have h1 : ∀ (B₁ B₂ : HSec l p) (_ : B₁ = B₂) (z : X l) (h1 : z ∉ B₁.1) (h2 : z ∉ B₂.1),
            HEq (⟨z, h1⟩ : {w : X l // w ∉ B₁.1}) (⟨z, h2⟩ : {w : X l // w ∉ B₂.1}) := by
          rintro B₁ _ rfl z h1 h2; rfl
        exact h1 _ _ hB x.1 _ x.2
      right_inv := fun ⟨A, y⟩ => by
        have hA : (⟨insert y.1 (A.1.erase y.1), by rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), Finset.card_erase_of_mem y.2, A.2]; rfl⟩ : HSec l (p + 1)) = A :=
          Subtype.ext (Finset.insert_erase y.2)
        refine Sigma.ext hA ?_
        have h1 : ∀ (A₁ A₂ : HSec l (p + 1)) (_ : A₁ = A₂) (z : X l) (h1 : z ∈ A₁.1) (h2 : z ∈ A₂.1),
            HEq (⟨z, h1⟩ : {w : X l // w ∈ A₁.1}) (⟨z, h2⟩ : {w : X l // w ∈ A₂.1}) := by
          rintro A₁ _ rfl z h1 h2; rfl
        exact h1 _ _ hA y.1 _ y.2 }
    _ _ ?_
  rintro ⟨B, x⟩
  dsimp only
  congr 2
  ext z
  simp [Finset.erase_insert x.2]

lemma Sm_permMat (l p : ℕ) (σ : Equiv.Perm (X l)) (φ : HSec l p → ℝ) :
    permMat σ *ᵥ (Sm l p φ) = Sm l p (permMat σ *ᵥ φ) := by
  ext A
  simp only [permMat_mulVec, Sm, LinearMap.coe_mk, AddHom.coe_mk]
  let e : {x : X l // x ∈ (permAction σ.symm A).1} ≃ {y : X l // y ∈ A.1} :=
    { toFun := fun x => ⟨σ x.1, by
        rcases Finset.mem_image.mp x.2 with ⟨w, hw, hwx⟩
        rw [← hwx]; simpa using hw⟩
      invFun := fun y => ⟨σ.symm y.1, Finset.mem_image_of_mem σ.symm y.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  congr 1; apply Subtype.ext; ext z
  change z ∈ (permAction σ.symm A).1.erase x.1 ↔ z ∈ (A.1.erase (σ x.1)).image σ.symm
  simp only [Finset.mem_erase, Finset.mem_image, permAction_val]
  constructor
  · rintro ⟨hz, w, hw, rfl⟩
    exact ⟨w, ⟨fun h => hz (by rw [h]; exact σ.symm_apply_apply x.1), hw⟩, rfl⟩
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨fun h => hw1 (by rw [← h]; exact (σ.apply_symm_apply w).symm), w, hw2, rfl⟩

lemma Sp_permMat (l p : ℕ) (σ : Equiv.Perm (X l)) (ψ : HSec l (p + 1) → ℝ) :
    permMat σ *ᵥ (Sp l p ψ) = Sp l p (permMat σ *ᵥ ψ) := by
  ext B
  simp only [permMat_mulVec, Sp, LinearMap.coe_mk, AddHom.coe_mk]
  let e : {x : X l // x ∉ (permAction σ.symm B).1} ≃ {y : X l // y ∉ B.1} :=
    { toFun := fun x => ⟨σ x.1, fun h => x.2 (by
        have h' : σ.symm (σ x.1) ∈ (permAction σ.symm B).1 :=
          Finset.mem_image.mpr ⟨σ x.1, h, rfl⟩
        simpa [σ.symm_apply_apply] using h')⟩
      invFun := fun y => ⟨σ.symm y.1, fun h => by
        rw [permAction_val] at h
        rcases Finset.mem_image.mp h with ⟨w, hw, hwx⟩
        exact y.2 (by rw [← σ.symm.injective hwx]; exact hw)⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  congr 1; apply Subtype.ext; ext z
  have h1 : (insert x.1 (permAction σ.symm B).1).image σ = insert (σ x.1) B.1 := by
    simp only [Finset.image_insert, permAction_val, Finset.image_image]
    congr 1; simp
  change z ∈ insert x.1 (permAction σ.symm B).1 ↔ z ∈ (insert (σ x.1) B.1).image σ.symm
  rw [← h1, Finset.image_image]; simp

lemma Sm_HMat (l p : ℕ) (φ : HSec l p → ℝ) :
    HMat l (p + 1) *ᵥ (Sm l p φ) = Sm l p (HMat l p *ᵥ φ) := by
  unfold HMat sumP
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, map_smul,
    map_sub, map_sum, Sm_permMat]

lemma Sp_HMat (l p : ℕ) (ψ : HSec l (p + 1) → ℝ) :
    HMat l p *ᵥ (Sp l p ψ) = Sp l p (HMat l (p + 1) *ᵥ ψ) := by
  unfold HMat sumP
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, map_smul,
    map_sub, map_sum, Sp_permMat]

lemma Sp_Sm_comm_zero (l : ℕ) (φ : HSec l 0 → ℝ) :
    Sp l 0 (Sm l 0 φ) = (V l : ℝ) • φ := by
  ext B
  simp only [Sp, Sm, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  have hB : B.1 = ∅ := Finset.card_eq_zero.mp B.2
  have hterm : ∀ x : {x : X l // x ∉ B.1},
      (∑ y : {y : X l // y ∈ insert x.1 B.1},
        φ ⟨(insert x.1 B.1).erase y.1, by rw [Finset.card_erase_of_mem y.2, Finset.card_insert_of_notMem x.2, B.2]⟩) =
        φ B := by
    intro x
    have hcard : ({y : X l // y ∈ insert x.1 B.1} : Type _) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨x.1, Finset.mem_insert_self _ _⟩
        left_inv := fun ⟨y, hy⟩ => by
          ext; rcases Finset.mem_insert.mp hy with rfl | hmem
          · rfl
          · exfalso; exact (hB ▸ hmem |> Finset.notMem_empty _)
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv hcard _ (fun _ => φ B) ?_]
    · simp
    · intro ⟨y, hy⟩
      congr 1; ext z
      rcases Finset.mem_insert.mp hy with rfl | hmem
      · simp [hB]
      · exfalso; exact (hB ▸ hmem |> Finset.notMem_empty _)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  have : Fintype.card {x : X l // x ∉ B.1} = Fintype.card (X l) := by
    rw [hB]; refine Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => Finset.notMem_empty x)
  rw [this, card_X]

lemma Sp_Sm_comm_succ (l q : ℕ) (φ : HSec l (q + 1) → ℝ) :
    Sp l (q + 1) (Sm l (q + 1) φ) = Sm l q (Sp l q φ) + ((V l : ℝ) - 2 * (q + 1)) • φ := by
  ext A
  simp only [Sp, Sm, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- Split LHS sum over y ∉ A and x ∈ insert y A into (x = y) and (x ∈ A)
  have hLHS :
      ∑ y : {y : X l // y ∉ A.1}, ∑ x : {x : X l // x ∈ insert y.1 A.1},
        φ ⟨(insert y.1 A.1).erase x.1, by rw [Finset.card_erase_of_mem x.2, Finset.card_insert_of_notMem y.2, A.2]; rfl⟩ =
      ((V l - (q + 1) : ℕ) : ℝ) * φ A +
      ∑ y : {y : X l // y ∉ A.1}, ∑ x : {x : X l // x ∈ A.1},
        φ ⟨insert y.1 (A.1.erase x.1), by
          rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem x.2, A.2]; rfl⟩ := by
    have hsplit : ∀ y : {y : X l // y ∉ A.1},
        ∑ x : {x : X l // x ∈ insert y.1 A.1},
          φ ⟨(insert y.1 A.1).erase x.1, by rw [Finset.card_erase_of_mem x.2, Finset.card_insert_of_notMem y.2, A.2]; rfl⟩ =
        φ A + ∑ x : {x : X l // x ∈ A.1},
          φ ⟨insert y.1 (A.1.erase x.1), by
            rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem x.2, A.2]; rfl⟩ := by
      intro y
      let eOpt : Option {x : X l // x ∈ A.1} ≃ {z : X l // z ∈ insert y.1 A.1} :=
        { toFun := fun o => match o with
            | none => ⟨y.1, Finset.mem_insert_self _ _⟩
            | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
          invFun := fun z =>
            if h : z.1 = y.1 then none else some ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left h⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some x =>
              have hxy : x.1 ≠ y.1 := fun h => y.2 (h ▸ x.2)
              simp [hxy]
          right_inv := fun z => by
            by_cases h : z.1 = y.1
            · simp only [dite_eq_left h]; exact Subtype.ext h.symm
            · simp [h] }
      rw [← Fintype.sum_equiv eOpt
        (f := fun o => φ ⟨(insert y.1 A.1).erase (eOpt o).1, by rw [Finset.card_erase_of_mem (eOpt o).2, Finset.card_insert_of_notMem y.2, A.2]; rfl⟩)
        (g := fun x => φ ⟨(insert y.1 A.1).erase x.1, by rw [Finset.card_erase_of_mem x.2, Finset.card_insert_of_notMem y.2, A.2]; rfl⟩)
        (fun _ => rfl)]
      rw [Fintype.sum_option]
      congr 1
      · congr 1; apply Subtype.ext; exact Finset.erase_insert y.2
      · apply Finset.sum_congr rfl; intro x _
        have hxy : x.1 ≠ y.1 := fun h => y.2 (h ▸ x.2)
        congr 1; apply Subtype.ext; ext z
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hzx, rfl | hzA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzx, hzA⟩
        · rintro (rfl | ⟨hzx, hzA⟩)
          · exact ⟨hxy.symm, Or.inl rfl⟩
          · exact ⟨hzx, Or.inr hzA⟩
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 2
    have hc : Fintype.card {y : X l // y ∉ A.1} = Fintype.card (X l) - A.1.card := by
      rw [show Fintype.card {y : X l // y ∉ A.1} = (Finset.univ \ A.1).card by
        refine Fintype.card_of_subtype (Finset.univ \ A.1) (fun y => by simp)]
      simp [Finset.card_sdiff]
    rw [hc, card_X, A.2]
  have hRHS :
      ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1.erase x.1},
        φ ⟨insert y.1 (A.1.erase x.1), by rw [Finset.card_insert_of_notMem y.2, Finset.card_erase_of_mem x.2, A.2]; rfl⟩ =
      ((q + 1 : ℕ) : ℝ) * φ A +
      ∑ y : {y : X l // y ∉ A.1}, ∑ x : {x : X l // x ∈ A.1},
        φ ⟨insert y.1 (A.1.erase x.1), by
          rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem x.2, A.2]; rfl⟩ := by
    have hsplit : ∀ x : {x : X l // x ∈ A.1},
        ∑ y : {y : X l // y ∉ A.1.erase x.1},
          φ ⟨insert y.1 (A.1.erase x.1), by rw [Finset.card_insert_of_notMem y.2, Finset.card_erase_of_mem x.2, A.2]; rfl⟩ =
        φ A + ∑ y : {y : X l // y ∉ A.1},
          φ ⟨insert y.1 (A.1.erase x.1), by
            rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem x.2, A.2]; rfl⟩ := by
      intro x
      let eOpt2 : Option {y : X l // y ∉ A.1} ≃ {z : X l // z ∉ A.1.erase x.1} :=
        { toFun := fun o => match o with
            | none => ⟨x.1, Finset.notMem_erase _ _⟩
            | some y => ⟨y.1, fun h => y.2 (Finset.mem_of_mem_erase h)⟩
          invFun := fun z =>
            if h : z.1 = x.1 then none else some ⟨z.1, fun hz => z.2 (Finset.mem_erase.mpr ⟨h, hz⟩)⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some y =>
              have hxy : y.1 ≠ x.1 := fun h => y.2 (h ▸ x.2)
              simp [hxy]
          right_inv := fun z => by
            by_cases h : z.1 = x.1
            · simp only [dite_eq_left h]; exact Subtype.ext h.symm
            · simp [h] }
      rw [← Fintype.sum_equiv eOpt2 (g := fun z => φ ⟨insert z.1 (A.1.erase x.1), by rw [Finset.card_insert_of_notMem z.2, Finset.card_erase_of_mem x.2, A.2]; rfl⟩)
        (f := fun o => φ ⟨insert (eOpt2 o).1 (A.1.erase x.1), by rw [Finset.card_insert_of_notMem (eOpt2 o).2, Finset.card_erase_of_mem x.2, A.2]; rfl⟩) (fun _ => rfl)]
      rw [Fintype.sum_option]
      congr 1
      · dsimp only [eOpt2]; congr 1; apply Subtype.ext; exact Finset.insert_erase x.2
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_comm]
    congr 2
    have hc : Fintype.card {x : X l // x ∈ A.1} = A.1.card := Fintype.card_coe A.1
    rw [hc, A.2]
  rw [hLHS, hRHS]
  have hle : q + 1 ≤ V l := by
    have := A.2 ▸ Finset.card_le_univ A.1
    rwa [card_X] at this
  rw [Nat.cast_sub hle]
  push_cast
  ring

noncomputable def SmSp (l p : ℕ) (φ : HSec l p → ℝ) : HSec l p → ℝ :=
  match p with
  | 0 => 0
  | q + 1 => Sm l q (Sp l q φ)

lemma Sp_Sm_comm (l p : ℕ) (φ : HSec l p → ℝ) :
    Sp l p (Sm l p φ) = SmSp l p φ + ((V l : ℝ) - 2 * p) • φ := by
  cases p with
  | zero => simpa [SmSp] using Sp_Sm_comm_zero l φ
  | succ q => simpa [SmSp, Nat.cast_add] using Sp_Sm_comm_succ l q φ

lemma Sm_norm_sq_ge {l p : ℕ} (hp : 2 * (p + 1) ≤ V l) (φ : HSec l p → ℝ) :
    ((V l : ℝ) - 2 * p) * dotProduct φ φ ≤ dotProduct (Sm l p φ) (Sm l p φ) := by
  rw [← Sp_Sm_adjoint, Sp_Sm_comm]
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hnn : 0 ≤ dotProduct (SmSp l p φ) φ := by
    cases p with
    | zero => simp [SmSp]
    | succ q =>
      change 0 ≤ dotProduct (Sm l q (Sp l q φ)) φ
      rw [dotProduct_comm, ← Sp_Sm_adjoint]
      exact Finset.sum_nonneg fun B _ => mul_self_nonneg _
  linarith

lemma Sm_injective {l p : ℕ} (hp : 2 * (p + 1) ≤ V l) : Function.Injective (Sm l p) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have hge := Sm_norm_sq_ge hp φ
  rw [hφ, dotProduct_zero] at hge
  have hpos : (0 : ℝ) < (V l : ℝ) - 2 * p := by
    have : 2 * p < V l := by omega
    have : (2 * p : ℝ) < V l := by exact_mod_cast this
    linarith
  have h0 : dotProduct φ φ ≤ 0 := nonpos_of_mul_nonpos_right hge hpos
  ext A
  have hle : φ A * φ A ≤ 0 :=
    le_trans (Finset.single_le_sum (fun B _ => mul_self_nonneg (φ B)) (Finset.mem_univ A)) h0
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))

lemma norm_sq_proj_perp_le {l q : ℕ} (hq : 2 * (q + 1) ≤ V l) (ψ ψ_perp : HSec l (q + 1) → ℝ)
    (hperp : ψ_perp ∈ LinearMap.range (Sm l q))
    (hker : Sp l q (ψ - ψ_perp) = 0) :
    ((V l : ℝ) - 2 * q) * dotProduct ψ_perp ψ_perp ≤ dotProduct (Sp l q ψ) (Sp l q ψ) := by
  rcases hperp with ⟨φ, rfl⟩
  have hSp_eq : Sp l q ψ = Sp l q (Sm l q φ) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact hker)
  rw [hSp_eq]
  set A := Sp l q ∘ₗ Sm l q
  set c : ℝ := (V l : ℝ) - 2 * q
  have hc : 0 < c := by
    have : (2 * q : ℝ) < V l := by exact_mod_cast (by omega : 2 * q < V l)
    linarith
  -- A φ = B φ + c φ where B is PSD symmetric, so ⟨A φ, A φ⟩ ≥ c ⟨φ, A φ⟩
  have hA_eq : A φ = SmSp l q φ + c • φ := Sp_Sm_comm l q φ
  have hB_psd : ∀ u : HSec l q → ℝ, 0 ≤ dotProduct u (SmSp l q u) := by
    intro u; cases q with
    | zero => simp [SmSp]
    | succ r =>
      change 0 ≤ dotProduct u (Sm l r (Sp l r u))
      rw [← Sp_Sm_adjoint]
      exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hA_ge : c * dotProduct φ (A φ) ≤ dotProduct (A φ) (A φ) := by
    have hdiff : A φ - c • φ = SmSp l q φ := by rw [hA_eq, add_sub_cancel_right]
    have h1 : dotProduct (A φ) (A φ) - c * dotProduct φ (A φ) =
        dotProduct (A φ - c • φ) (A φ) := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have h2 : 0 ≤ dotProduct (A φ - c • φ) (A φ) := by
      rw [hdiff, hA_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]
      · have hsq : 0 ≤ dotProduct (SmSp l q φ) (SmSp l q φ) :=
          Finset.sum_nonneg fun x _ => mul_self_nonneg _
        have hb := mul_nonneg hc.le (hB_psd φ)
        have hcomm : dotProduct (SmSp l q φ) (c • φ) = c * dotProduct φ (SmSp l q φ) := by
          rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
        rw [dotProduct_comm (SmSp l q φ) φ]; linarith
    linarith
  rw [show dotProduct (Sm l q φ) (Sm l q φ) = dotProduct φ (A φ) by
    dsimp [A]; rw [dotProduct_comm, ← Sp_Sm_adjoint, dotProduct_comm]]
  exact hA_ge

/-! ### Exact kernel subspace `KSub`, trace subtraction `W`, and ground energy `E₀` -/

noncomputable def KSub (l p : ℕ) : Submodule ℝ (HSec l p → ℝ) :=
  match p with
  | 0 => ⊤
  | q + 1 => LinearMap.ker (Sp l q)

lemma KSub_HMat_invariant (l p : ℕ) (ψ : HSec l p → ℝ) (hψ : ψ ∈ KSub l p) :
    HMat l p *ᵥ ψ ∈ KSub l p := by
  cases p with
  | zero => exact Submodule.mem_top
  | succ q =>
    simp only [KSub, LinearMap.mem_ker] at hψ ⊢
    rw [← Sp_HMat, hψ, Matrix.mulVec_zero]

noncomputable def HLin (l p : ℕ) : Module.End ℝ (HSec l p → ℝ) :=
  Matrix.toLin' (HMat l p)

noncomputable def toEuc (l p : ℕ) : (HSec l p → ℝ) ≃ₗ[ℝ] Vec l p :=
  (WithLp.linearEquiv 2 ℝ (HSec l p → ℝ)).symm

@[simp] lemma toEuc_ofLp {l p : ℕ} (ψ : HSec l p → ℝ) : (toEuc l p ψ).ofLp = ψ := rfl
@[simp] lemma toEuc_symm_apply {l p : ℕ} (v : Vec l p) : (toEuc l p).symm v = v.ofLp := rfl

lemma euc_norm_sq_eq_dot {l p : ℕ} (v : Vec l p) : ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

noncomputable def KEuc (l p : ℕ) : Submodule ℝ (Vec l p) :=
  (KSub l p).map (toEuc l p).toLinearMap

noncomputable def HEuc (l p : ℕ) : Module.End ℝ (Vec l p) :=
  (toEuc l p).toLinearMap ∘ₗ HLin l p ∘ₗ (toEuc l p).symm.toLinearMap

lemma HEuc_isSymmetric (l p : ℕ) : (HEuc l p).IsSymmetric := by
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, HEuc, HLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Matrix.toLin'_apply]
  have h := HMat_isHermitian l p
  have ht : (HMat l p)ᵀ = HMat l p := by
    ext A B; simpa [Matrix.conjTranspose_apply, star_trivial] using congr_fun (congr_fun h.eq A) B
  change dotProduct v.ofLp (HMat l p *ᵥ u.ofLp) = dotProduct (HMat l p *ᵥ v.ofLp) u.ofLp
  calc dotProduct v.ofLp (HMat l p *ᵥ u.ofLp)
      = dotProduct (HMat l p *ᵥ u.ofLp) v.ofLp := dotProduct_comm _ _
    _ = dotProduct u.ofLp ((HMat l p)ᵀ *ᵥ v.ofLp) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = dotProduct u.ofLp (HMat l p *ᵥ v.ofLp) := by rw [ht]
    _ = dotProduct (HMat l p *ᵥ v.ofLp) u.ofLp := dotProduct_comm _ _

lemma HEuc_mem_KEuc (l p : ℕ) {v : Vec l p} (hv : v ∈ KEuc l p) :
    HEuc l p v ∈ KEuc l p := by
  rcases hv with ⟨ψ, hψ, rfl⟩
  exact ⟨HMat l p *ᵥ ψ, KSub_HMat_invariant l p ψ hψ, rfl⟩

noncomputable def HK (l p : ℕ) : Module.End ℝ (KEuc l p) :=
  (HEuc l p).restrict (fun _ hv => HEuc_mem_KEuc l p hv)

lemma HK_isSymmetric (l p : ℕ) : (HK l p).IsSymmetric := by
  intro u v
  exact HEuc_isSymmetric l p u.1 v.1

noncomputable def kDim (l p : ℕ) : ℕ := Module.finrank ℝ (KEuc l p)

lemma kDim_eq_choose {l p : ℕ} (hp : 2 * p ≤ V l) :
    kDim l p = match p with
      | 0 => 1
      | q + 1 => Nat.choose (V l) (q + 1) - Nat.choose (V l) q := by
  unfold kDim
  rw [show Module.finrank ℝ (KEuc l p) = Module.finrank ℝ (KSub l p) from
    (Submodule.equivMapOfInjective (toEuc l p).toLinearMap (toEuc l p).injective (KSub l p)).symm.finrank_eq]
  cases p with
  | zero =>
    change Module.finrank ℝ (⊤ : Submodule ℝ (HSec l 0 → ℝ)) = 1
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, card_HSec]; simp
  | succ q =>
    have hrn := LinearMap.finrank_range_add_finrank_ker (Sp l q)
    have hsurj : Function.Surjective (Sp l q) := by
      have horth : ∀ φ : HSec l q → ℝ, (∀ ψ, dotProduct (Sp l q ψ) φ = 0) → φ = 0 := by
        intro φ hφ
        have hSm0 : Sm l q φ = 0 := by
          ext A
          have := hφ (Pi.single A 1)
          rw [Sp_Sm_adjoint] at this
          simpa [dotProduct, Pi.single_apply] using this
        exact Sm_injective hp (by rw [hSm0, map_zero])
      rw [← LinearMap.range_eq_top]
      by_contra hne
      let rE : Submodule ℝ (Vec l q) := (LinearMap.range (Sp l q)).map (toEuc l q).toLinearMap
      have hne' : rE ≠ ⊤ := by
        intro ht
        have h1 : Module.finrank ℝ (LinearMap.range (Sp l q)) = Module.finrank ℝ rE :=
          (Submodule.equivMapOfInjective (toEuc l q).toLinearMap (toEuc l q).injective
            (LinearMap.range (Sp l q))).finrank_eq
        rw [ht, finrank_top] at h1
        have htop : Module.finrank ℝ (Vec l q) = Module.finrank ℝ (HSec l q → ℝ) :=
          (toEuc l q).symm.finrank_eq
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
        rw [finrank_top] at hlt
        omega
      have horth_nt : rEᗮ ≠ ⊥ := by
        intro hbot
        exact hne' (by rw [← Submodule.orthogonal_orthogonal rE, hbot, Submodule.bot_orthogonal_eq_top])
      rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_nt with ⟨w, hw, hw0⟩
      have hφ0 : w.ofLp = 0 := horth w.ofLp fun ψ => by
        have := (Submodule.mem_orthogonal' rE w).mp hw (toEuc l q (Sp l q ψ)) ⟨Sp l q ψ, ⟨ψ, rfl⟩, rfl⟩
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this
      exact hw0 (by ext A; exact congr_fun hφ0 A)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    have hd1 : Module.finrank ℝ (HSec l (q + 1) → ℝ) = Nat.choose (V l) (q + 1) := by
      rw [Module.finrank_fintype_fun_eq_card, card_HSec]
    have hd0 : Module.finrank ℝ (HSec l q → ℝ) = Nat.choose (V l) q := by
      rw [Module.finrank_fintype_fun_eq_card, card_HSec]
    have hKeq : Module.finrank ℝ (KSub l (q + 1)) = Module.finrank ℝ (LinearMap.ker (Sp l q)) := rfl
    rw [hKeq]
    have hsub : Module.finrank ℝ (HSec l q → ℝ) + Module.finrank ℝ (LinearMap.ker (Sp l q)) =
        Module.finrank ℝ (HSec l (q + 1) → ℝ) := hrn
    rw [hd0, hd1] at hsub
    exact Nat.eq_sub_of_add_eq' hsub

lemma kDim_pos {l p : ℕ} (hp : 2 * p ≤ V l) : 0 < kDim l p := by
  cases p with
  | zero => rw [kDim_eq_choose hp]; norm_num
  | succ q =>
    rw [kDim_eq_choose hp]
    have := card_HSec_lt_succ hp
    rw [card_HSec, card_HSec] at this
    exact Nat.sub_pos_of_lt this

noncomputable def kBasis (l p : ℕ) : OrthonormalBasis (Fin (kDim l p)) ℝ (KEuc l p) :=
  (HK_isSymmetric l p).eigenvectorBasis rfl

noncomputable def kEval (l p : ℕ) (i : Fin (kDim l p)) : ℝ :=
  (HK_isSymmetric l p).eigenvalues rfl i

lemma HK_kBasis (l p : ℕ) (i : Fin (kDim l p)) :
    HMat l p *ᵥ (kBasis l p i).1.ofLp = kEval l p i • (kBasis l p i).1.ofLp := by
  have h := (HK_isSymmetric l p).apply_eigenvectorBasis rfl i
  have hval := congr_arg (fun w : KEuc l p => w.1.ofLp) h
  exact hval

lemma kEval_nonneg (l p : ℕ) (i : Fin (kDim l p)) : 0 ≤ kEval l p i := by
  have h := quad_HMat_nonneg (kBasis l p i).1.ofLp
  rw [HK_kBasis, dotProduct_smul, smul_eq_mul] at h
  have hnorm : dotProduct (kBasis l p i).1.ofLp (kBasis l p i).1.ofLp = 1 := by
    have hn := (kBasis l p).orthonormal.1 i
    rw [← euc_norm_sq_eq_dot, show ‖(kBasis l p i).1‖ = ‖kBasis l p i‖ from rfl, hn]; norm_num
  rw [hnorm, mul_one] at h; exact h

noncomputable def E₀ (l p : ℕ) : ℝ :=
  if h : 0 < kDim l p then
    (Finset.univ : Finset (Fin (kDim l p))).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (kEval l p)
  else 0

lemma E₀_le_kEval {l p : ℕ} (h : 0 < kDim l p) (i : Fin (kDim l p)) :
    E₀ l p ≤ kEval l p i := by
  simp only [E₀, dif_pos h]
  exact Finset.inf'_le (kEval l p) (Finset.mem_univ i)

lemma exists_kEval_eq_E₀ {l p : ℕ} (h : 0 < kDim l p) :
    ∃ i : Fin (kDim l p), kEval l p i = E₀ l p := by
  simp only [E₀, dif_pos h]
  rcases Finset.exists_mem_eq_inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (kEval l p) with ⟨i, _, hi⟩
  exact ⟨i, hi.symm⟩

lemma E₀_le_rayleigh {l p : ℕ} (hp : 2 * p ≤ V l) (ψ : HSec l p → ℝ)
    (hψ : ψ ∈ KSub l p) (hne : ψ ≠ 0) :
    E₀ l p * dotProduct ψ ψ ≤ dotProduct ψ (HMat l p *ᵥ ψ) := by
  have hpos := kDim_pos hp
  let v : KEuc l p := ⟨toEuc l p ψ, ⟨ψ, hψ, rfl⟩⟩
  have hv_exp : v = ∑ i : Fin (kDim l p), inner ℝ (kBasis l p i) v • kBasis l p i :=
    ((kBasis l p).sum_repr' v).symm
  have hnorm : dotProduct ψ ψ = ∑ i : Fin (kDim l p), (inner ℝ (kBasis l p i) v) ^ 2 := by
    have := (kBasis l p).sum_sq_inner_right v
    have hvnorm : ‖v‖ ^ 2 = dotProduct ψ ψ := euc_norm_sq_eq_dot (toEuc l p ψ)
    rw [hvnorm] at this
    exact this.symm
  have hquad : dotProduct ψ (HMat l p *ᵥ ψ) =
      ∑ i : Fin (kDim l p), kEval l p i * (inner ℝ (kBasis l p i) v) ^ 2 := by
    have h1 : dotProduct ψ (HMat l p *ᵥ ψ) = inner ℝ v (HK l p v) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, HK, HEuc, HLin, v, dotProduct_comm]
    have hlin : ∀ (a b : ℝ) (u w : KEuc l p), inner ℝ (a • u) (b • w) = a * b * inner ℝ u w := by
      intro a b u w
      change inner ℝ (a • u.1) (b • w.1) = a * b * inner ℝ u.1 w.1
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    have heig_all : ∀ k : Fin (kDim l p), HK l p (kBasis l p k) = kEval l p k • kBasis l p k :=
      fun k => Subtype.ext (by ext A; exact congr_fun (HK_kBasis l p k) A)
    have horth_all : ∀ i j : Fin (kDim l p), inner ℝ (kBasis l p i) (kBasis l p j) = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, (kBasis l p).orthonormal.1 i, one_pow]
      · rw [if_neg hij]; exact (kBasis l p).orthonormal.2 hij
    rw [h1]
    conv_lhs => rw [hv_exp]
    rw [map_sum, sum_inner]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_sum, Finset.sum_eq_single i]
    · calc inner ℝ (inner ℝ (kBasis l p i) v • kBasis l p i) (HK l p (inner ℝ (kBasis l p i) v • kBasis l p i))
          = inner ℝ (inner ℝ (kBasis l p i) v • kBasis l p i) ((inner ℝ (kBasis l p i) v * kEval l p i) • kBasis l p i) := by
              rw [map_smul, heig_all i, smul_smul]
        _ = inner ℝ (kBasis l p i) v * (inner ℝ (kBasis l p i) v * kEval l p i) * inner ℝ (kBasis l p i) (kBasis l p i) :=
              hlin _ _ _ _
        _ = kEval l p i * inner ℝ (kBasis l p i) v ^ 2 := by rw [horth_all i i, if_pos rfl]; ring
    · intro j _ hji
      calc inner ℝ (inner ℝ (kBasis l p i) v • kBasis l p i) (HK l p (inner ℝ (kBasis l p j) v • kBasis l p j))
          = inner ℝ (inner ℝ (kBasis l p i) v • kBasis l p i) ((inner ℝ (kBasis l p j) v * kEval l p j) • kBasis l p j) := by
              rw [map_smul, heig_all j, smul_smul]
        _ = inner ℝ (kBasis l p i) v * (inner ℝ (kBasis l p j) v * kEval l p j) * inner ℝ (kBasis l p i) (kBasis l p j) :=
              hlin _ _ _ _
        _ = 0 := by rw [horth_all i j, if_neg hji.symm]; ring
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (E₀_le_kEval hpos i) (sq_nonneg _)

lemma le_E₀_of_quad {l p : ℕ} (hp : 2 * p ≤ V l) (c : ℝ)
    (h : ∀ ψ : HSec l p → ℝ, ψ ∈ KSub l p → c * dotProduct ψ ψ ≤ dotProduct ψ (HMat l p *ᵥ ψ)) :
    c ≤ E₀ l p := by
  have hpos := kDim_pos hp
  rcases exists_kEval_eq_E₀ hpos with ⟨i, hi⟩
  have hmem : (kBasis l p i).1.ofLp ∈ KSub l p := by
    rcases (kBasis l p i).2 with ⟨ψ, hψ, hEq⟩
    have : (kBasis l p i).1.ofLp = ψ := congr_arg WithLp.ofLp hEq.symm
    rw [this]; exact hψ
  have hci := h (kBasis l p i).1.ofLp hmem
  rw [HK_kBasis, dotProduct_smul, smul_eq_mul, hi] at hci
  have hnorm : dotProduct (kBasis l p i).1.ofLp (kBasis l p i).1.ofLp = 1 := by
    have hn := (kBasis l p).orthonormal.1 i
    rw [← euc_norm_sq_eq_dot, show ‖(kBasis l p i).1‖ = ‖kBasis l p i‖ from rfl, hn]; norm_num
  rw [hnorm, mul_one, mul_one] at hci; exact hci

lemma bg_fix_eq_sum_kEval (l p : ℕ) (hp : 2 * p ≤ V l) (t : ℝ) :
    bg l t (fix p) = ∑ i : Fin (kDim l p), Real.exp (-t * kEval l p i) +
      (match p with | 0 => 0 | q + 1 => bg l t (fix q)) := by
  induction p with
  | zero =>
    simp only [add_zero]
    let b : Module.Basis (Fin (kDim l 0)) ℝ (HSec l 0 → ℝ) :=
      (kBasis l 0).toBasis.map
        { toFun := fun w => w.1.ofLp
          invFun := fun ψ => ⟨toEuc l 0 ψ, ⟨ψ, Submodule.mem_top, rfl⟩⟩
          left_inv := fun w => by ext A; rfl
          right_inv := fun ψ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    exact bg_fix_eq_sum_exp_of_eigenbasis b (kEval l 0) t fun i => HK_kBasis l 0 i
  | succ q _ =>
    let hSymQ : (HEuc l q).IsSymmetric := HEuc_isSymmetric l q
    let nQ := Fintype.card (HSec l q)
    let bQ : OrthonormalBasis (Fin nQ) ℝ (Vec l q) :=
      hSymQ.eigenvectorBasis (by simp [nQ, finrank_euclideanSpace])
    let μQ : Fin nQ → ℝ := hSymQ.eigenvalues (by simp [nQ, finrank_euclideanSpace])
    have hbQ_eig : ∀ j : Fin nQ, HMat l q *ᵥ (bQ j).ofLp = μQ j • (bQ j).ofLp := by
      intro j
      have := hSymQ.apply_eigenvectorBasis (by simp [nQ, finrank_euclideanSpace]) j
      exact congr_arg WithLp.ofLp this
    have hbgQ : bg l t (fix q) = ∑ j : Fin nQ, Real.exp (-t * μQ j) := by
      let bQ' : Module.Basis (Fin nQ) ℝ (HSec l q → ℝ) := bQ.toBasis.map (toEuc l q).symm
      exact bg_fix_eq_sum_exp_of_eigenbasis bQ' μQ t fun j => by
        simpa [bQ'] using hbQ_eig j
    let vFun : Fin (kDim l (q + 1)) ⊕ Fin nQ → (HSec l (q + 1) → ℝ) :=
      Sum.elim (fun i => (kBasis l (q + 1) i).1.ofLp) (fun j => Sm l q (bQ j).ofLp)
    let lamFun : Fin (kDim l (q + 1)) ⊕ Fin nQ → ℝ :=
      Sum.elim (kEval l (q + 1)) μQ
    have hv_li : LinearIndependent ℝ vFun := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_sum_type] at hc
      set uK : HSec l (q + 1) → ℝ := ∑ i, c (Sum.inl i) • (kBasis l (q + 1) i).1.ofLp
      set uI : HSec l q → ℝ := ∑ j, c (Sum.inr j) • (bQ j).ofLp
      have hu_eq : uK + Sm l q uI = 0 := by
        simpa [uK, uI, vFun, map_sum, map_smul] using hc
      have huK_ker : Sp l q uK = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero; intro i _
        rw [map_smul]
        have hmem : (kBasis l (q + 1) i).1.ofLp ∈ KSub l (q + 1) := by
          rcases (kBasis l (q + 1) i).2 with ⟨ψ, hψ, hEq⟩
          have : (kBasis l (q + 1) i).1.ofLp = ψ := congr_arg WithLp.ofLp hEq.symm
          rw [this]; exact hψ
        simp only [KSub, LinearMap.mem_ker] at hmem
        rw [hmem, smul_zero]
      have horth : dotProduct uK (Sm l q uI) = 0 := by
        rw [← Sp_Sm_adjoint, huK_ker, zero_dotProduct]
      have hSm0 : Sm l q uI = 0 := by
        have hsq : dotProduct (Sm l q uI) (Sm l q uI) = 0 := by
          have : Sm l q uI = -uK := eq_neg_of_add_eq_zero_right hu_eq
          calc dotProduct (Sm l q uI) (Sm l q uI)
              = dotProduct (-uK) (Sm l q uI) := by rw [← this]
            _ = -dotProduct uK (Sm l q uI) := neg_dotProduct _ _
            _ = 0 := by rw [horth, neg_zero]
        ext A
        have hle : (Sm l q uI A) * (Sm l q uI A) ≤ 0 :=
          le_trans (Finset.single_le_sum (fun B _ => mul_self_nonneg _) (Finset.mem_univ A)) hsq.le
        exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
      have huI0 : uI = 0 := Sm_injective hp (by rw [hSm0, map_zero])
      have huK0 : uK = 0 := by rw [hSm0, add_zero] at hu_eq; exact hu_eq
      rintro (i | j)
      · have : ∑ i', c (Sum.inl i') • kBasis l (q + 1) i' = 0 := by
          apply Subtype.ext; ext A
          have := congr_fun huK0 A
          simpa [uK, Finset.sum_apply, Pi.smul_apply] using this
        exact Fintype.linearIndependent_iff.mp (kBasis l (q + 1)).toBasis.linearIndependent _ this i
      · have : ∑ j', c (Sum.inr j') • bQ j' = 0 := by
          ext A
          have := congr_fun huI0 A
          simpa [uI, Finset.sum_apply, Pi.smul_apply] using this
        exact Fintype.linearIndependent_iff.mp bQ.toBasis.linearIndependent _ this j
    have hv_card : Fintype.card (Fin (kDim l (q + 1)) ⊕ Fin nQ) = Module.finrank ℝ (HSec l (q + 1) → ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_fin, nQ, Module.finrank_fintype_fun_eq_card, card_HSec]
      rw [kDim_eq_choose hp]
      have hle : Nat.choose (V l) q ≤ Nat.choose (V l) (q + 1) := by
        have := card_HSec_lt_succ hp; rw [card_HSec, card_HSec] at this; omega
      exact Nat.sub_add_cancel hle
    have : Nonempty (Fin nQ) := ⟨⟨0, card_HSec_pos (by omega)⟩⟩
    let bComb : Module.Basis (Fin (kDim l (q + 1)) ⊕ Fin nQ) ℝ (HSec l (q + 1) → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hv_li hv_card
    have htr := bg_fix_eq_sum_exp_of_eigenbasis bComb lamFun t (by
      rintro (i | j)
      · simp only [bComb, coe_basisOfLinearIndependentOfCardEqFinrank, vFun, lamFun, Sum.elim_inl]
        exact HK_kBasis l (q + 1) i
      · simp only [bComb, coe_basisOfLinearIndependentOfCardEqFinrank, vFun, lamFun, Sum.elim_inr]
        rw [Sm_HMat, hbQ_eig, map_smul])
    rw [htr, Fintype.sum_sum_type]
    dsimp only [lamFun, Sum.elim_inl, Sum.elim_inr]
    rw [← hbgQ]

lemma W_eq_sum_kEval (l p : ℕ) (hp : 2 * p ≤ V l) (t : ℝ) :
    W l t p = ∑ i : Fin (kDim l p), Real.exp (-t * kEval l p i) := by
  unfold W
  rw [bg_fix_eq_sum_kEval l p hp t]
  cases p with
  | zero => simp
  | succ q => simp

lemma E₀_tendsto (l p : ℕ) (hp : 2 * p ≤ V l) :
    Filter.Tendsto (fun t : ℝ => -Real.log (W l t p) / t) Filter.atTop (nhds (E₀ l p)) := by
  have hpos := kDim_pos hp
  rcases exists_kEval_eq_E₀ hpos with ⟨i₀, hi₀⟩
  have hlow : ∀ t : ℝ, 0 < t → Real.exp (-t * E₀ l p) ≤ W l t p := by
    intro t ht
    rw [W_eq_sum_kEval l p hp t, ← hi₀]
    exact Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hhigh : ∀ t : ℝ, 0 < t → W l t p ≤ (kDim l p : ℝ) * Real.exp (-t * E₀ l p) := by
    intro t ht
    rw [W_eq_sum_kEval l p hp t]
    calc ∑ i : Fin (kDim l p), Real.exp (-t * kEval l p i)
        ≤ ∑ _i : Fin (kDim l p), Real.exp (-t * E₀ l p) :=
          Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (E₀_le_kEval hpos i) (by linarith))
      _ = (kDim l p : ℝ) * Real.exp (-t * E₀ l p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlim_lo : Filter.Tendsto (fun t : ℝ => E₀ l p - Real.log (kDim l p : ℝ) / t)
      Filter.atTop (nhds (E₀ l p)) := by
    have hdiv : Filter.Tendsto (fun t : ℝ => Real.log (kDim l p : ℝ) / t) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x := E₀ l p)).sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hWpos : 0 < W l t p := lt_of_lt_of_le (Real.exp_pos _) (hlow t ht)
    have hlog := Real.log_le_log hWpos (hhigh t ht)
    rw [Real.log_mul (Nat.cast_ne_zero.mpr hpos.ne') (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [le_div_iff₀ ht]
    have : E₀ l p * t - Real.log (kDim l p : ℝ) = (E₀ l p - Real.log (kDim l p : ℝ) / t) * t := by
      field_simp
    linarith
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hlog := Real.log_le_log (Real.exp_pos _) (hlow t ht)
    rw [Real.log_exp] at hlog
    rw [div_le_iff₀ ht]
    linarith

/-! ### Uniform lower bound via `FerroPermutationComparison` -/

lemma sum_swap_complete_eq {l p : ℕ} (ψ : HSec l (p + 1) → ℝ) :
    ∑ x : X l, ∑ y : X l, ∑ A : HSec l (p + 1), (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 =
      4 * (((p + 1 : ℕ) : ℝ) * ((V l : ℝ) - (p + 1) + 1) * dotProduct ψ ψ -
        dotProduct (Sp l p ψ) (Sp l p ψ)) := by
  have hterm : ∀ x y : X l, ∀ A : HSec l (p + 1),
      (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 =
        if (x ∈ A.1 ∧ y ∉ A.1) ∨ (x ∉ A.1 ∧ y ∈ A.1) then
          (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 else 0 := by
    intro x y A
    split_ifs with h
    · rfl
    · have hfix : permAction (Equiv.swap x y) A = A := by
        apply Subtype.ext; ext z; rw [permAction_val, Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          by_cases hwx : w = x
          · subst hwx; simp only [Equiv.swap_apply_left]
            by_contra hyA; exact h (Or.inl ⟨hw, hyA⟩)
          · by_cases hwy : w = y
            · subst hwy; simp only [Equiv.swap_apply_right]
              by_contra hxA; exact h (Or.inr ⟨hxA, hw⟩)
            · rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
        · intro hz
          refine ⟨Equiv.swap x y z, ?_, by simp⟩
          by_cases hzx : z = x
          · subst hzx; simp only [Equiv.swap_apply_left]
            by_contra hyA; exact h (Or.inl ⟨hz, hyA⟩)
          · by_cases hzy : z = y
            · subst hzy; simp only [Equiv.swap_apply_right]
              by_contra hxA; exact h (Or.inr ⟨hxA, hz⟩)
            · rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      rw [hfix, sub_self, zero_pow two_ne_zero]
  have hsym : ∑ x : X l, ∑ y : X l, ∑ A : HSec l (p + 1), (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 =
      2 * ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1},
        (ψ ⟨insert y.1 (A.1.erase x.1), by
          rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem x.2, A.2]; rfl⟩ - ψ A) ^ 2 := by
    have hre : ∑ x : X l, ∑ y : X l, ∑ A : HSec l (p + 1), (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 =
        ∑ A : HSec l (p + 1), ∑ x : X l, ∑ y : X l,
          ((if x ∈ A.1 ∧ y ∉ A.1 then (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 else 0) +
           (if x ∉ A.1 ∧ y ∈ A.1 then (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 else 0)) := by
      calc ∑ x, ∑ y, ∑ A, (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2
          = ∑ x, ∑ A, ∑ y, (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 := by
              apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
        _ = ∑ A, ∑ x, ∑ y, (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 := Finset.sum_comm
        _ = _ := by
              apply Finset.sum_congr rfl; intro A _
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              rw [hterm x y A]
              by_cases h1 : x ∈ A.1 ∧ y ∉ A.1
              · have h2 : ¬ (x ∉ A.1 ∧ y ∈ A.1) := fun h => h.1 h1.1
                simp [h1, h2]
              · by_cases h2 : x ∉ A.1 ∧ y ∈ A.1 <;> simp [h1, h2]
    rw [hre, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro A _
    simp_rw [Finset.sum_add_distrib]
    have hswap : ∑ x : X l, ∑ y : X l,
        (if x ∉ A.1 ∧ y ∈ A.1 then (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 else 0) =
        ∑ x : X l, ∑ y : X l,
        (if x ∈ A.1 ∧ y ∉ A.1 then (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [Equiv.swap_comm y x]
      by_cases h : x ∈ A.1 ∧ y ∉ A.1
      · simp [h]
      · simp [h, and_comm]
    rw [hswap, ← two_mul]
    apply congr_arg (fun t : ℝ => 2 * t)
    have heq_set : ∀ (x y : X l) (hx : x ∈ A.1) (hy : y ∉ A.1),
        permAction (Equiv.swap x y) A = ⟨insert y (A.1.erase x), by
          rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hx, A.2]; rfl⟩ := by
      intro x y hx hy; apply Subtype.ext; ext z
      rw [permAction_val, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases hwx : w = x
        · exact Or.inl (by rw [hwx, Equiv.swap_apply_left])
        · have hwy : w ≠ y := fun h => hy (h ▸ hw)
          exact Or.inr ⟨by rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]; exact hwx,
            by rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]; exact hw⟩
      · rintro (hz | ⟨hzx, hzA⟩)
        · exact ⟨x, hx, by rw [hz, Equiv.swap_apply_left]⟩
        · have hzy : z ≠ y := fun h => hy (h ▸ hzA)
          exact ⟨z, hzA, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩
    have hinner : ∀ x : X l,
        ∑ y : X l, (if x ∈ A.1 ∧ y ∉ A.1 then (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 else 0) =
        if hx : x ∈ A.1 then
          ∑ y : {y : X l // y ∉ A.1}, (ψ ⟨insert y.1 (A.1.erase x), by
            rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hx, A.2]; rfl⟩ - ψ A) ^ 2
        else 0 := by
      intro x
      by_cases hx : x ∈ A.1
      · simp only [hx, true_and, dite_eq_left]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
          (fun y hy => by
            dsimp only
            rw [heq_set x y hx (Finset.mem_filter.mp hy).2])
      · simp [hx]
    simp_rw [hinner, Finset.sum_dite]
    simp only [Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (congrArg (fun t : {x : X l // x ∈ A.1} => t.1) h))
      (fun x _ => ⟨⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hSp_sq : dotProduct (Sp l p ψ) (Sp l p ψ) =
      ((p + 1 : ℕ) : ℝ) * dotProduct ψ ψ +
      ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1},
        ψ A * ψ ⟨insert y.1 (A.1.erase x.1), by
          rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem x.2, A.2]; rfl⟩ := by
    simp only [dotProduct, Sp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
    have hsplit : ∀ B : HSec l p,
        ∑ x : {x : X l // x ∉ B.1}, ∑ y : {y : X l // y ∉ B.1},
          ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
          ψ ⟨insert y.1 B.1, by rw [Finset.card_insert_of_notMem y.2, B.2]⟩ =
        ∑ x : {x : X l // x ∉ B.1},
          (ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
           ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ +
           ∑ y : {y : X l // y ∉ insert x.1 B.1},
             ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
             ψ ⟨insert y.1 B.1, by rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_insert_of_mem h)), B.2]⟩) := by
      intro B; apply Finset.sum_congr rfl; intro x _
      let eY : Option {y : X l // y ∉ insert x.1 B.1} ≃ {y : X l // y ∉ B.1} :=
        { toFun := fun o => match o with
            | none => x
            | some y => ⟨y.1, fun h => y.2 (Finset.mem_insert_of_mem h)⟩
          invFun := fun z =>
            if h : z.1 = x.1 then none else some ⟨z.1, fun hz => (Finset.mem_insert.mp hz).elim h z.2⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some y =>
              have hyx : y.1 ≠ x.1 := fun h => y.2 (by rw [h]; exact Finset.mem_insert_self _ _)
              simp [hyx]
          right_inv := fun z => by
            by_cases h : z.1 = x.1
            · simp only [dite_eq_left h]; exact Subtype.ext h.symm
            · simp [h] }
      rw [← Fintype.sum_equiv eY
        (f := fun o => ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
          ψ ⟨insert (eY o).1 B.1, by rw [Finset.card_insert_of_notMem (eY o).2, B.2]⟩)
        (g := fun y => ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
          ψ ⟨insert y.1 B.1, by rw [Finset.card_insert_of_notMem y.2, B.2]⟩)
        (fun _ => rfl)]
      rw [Fintype.sum_option]
      rfl
    have hsplit_sum : ∑ B : HSec l p, ∑ x : {x : X l // x ∉ B.1}, ∑ y : {y : X l // y ∉ B.1},
        ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
        ψ ⟨insert y.1 B.1, by rw [Finset.card_insert_of_notMem y.2, B.2]⟩ =
        ∑ B : HSec l p, ∑ x : {x : X l // x ∉ B.1},
          (ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
           ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ +
           ∑ y : {y : X l // y ∉ insert x.1 B.1},
             ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
             ψ ⟨insert y.1 B.1, by rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_insert_of_mem h)), B.2]⟩) :=
      Finset.sum_congr rfl fun B _ => hsplit B
    have hswap_lhs : ∑ B : HSec l p, ∑ x : {x : X l // x ∉ B.1}, ∑ y : {y : X l // y ∉ B.1},
        ψ ⟨insert y.1 B.1, by rw [Finset.card_insert_of_notMem y.2, B.2]⟩ *
        ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ =
        ∑ B : HSec l p, ∑ x : {x : X l // x ∉ B.1}, ∑ y : {y : X l // y ∉ B.1},
        ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩ *
        ψ ⟨insert y.1 B.1, by rw [Finset.card_insert_of_notMem y.2, B.2]⟩ :=
      Finset.sum_congr rfl fun B _ => Finset.sum_comm
    rw [hswap_lhs, hsplit_sum]
    simp_rw [Finset.sum_add_distrib]
    rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
    let eBA : (Σ B : HSec l p, {x : X l // x ∉ B.1}) ≃ (Σ A : HSec l (p + 1), {x : X l // x ∈ A.1}) :=
      { toFun := fun ⟨B, x⟩ => ⟨⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩,
          ⟨x.1, Finset.mem_insert_self _ _⟩⟩
        invFun := fun ⟨A, x⟩ => ⟨⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; rfl⟩,
          ⟨x.1, Finset.notMem_erase _ _⟩⟩
        left_inv := fun ⟨⟨Bs, Bc⟩, ⟨x, hx⟩⟩ => by
          have hB : (insert x Bs).erase x = Bs := Finset.erase_insert hx
          have hmem : ∀ (S T : Finset (X l)) (hST : S = T) (hS : x ∉ S) (hT : x ∉ T),
              (⟨x, hS⟩ : {z // z ∉ S}) ≍ (⟨x, hT⟩ : {z // z ∉ T}) := by
            rintro S _ rfl _ _; exact HEq.rfl
          exact Sigma.ext (Subtype.ext hB) (hmem _ _ hB _ _)
        right_inv := fun ⟨⟨As, Ac⟩, ⟨x, hx⟩⟩ => by
          have hA : insert x (As.erase x) = As := Finset.insert_erase hx
          have hmem : ∀ (S T : Finset (X l)) (hST : S = T) (hS : x ∈ S) (hT : x ∈ T),
              (⟨x, hS⟩ : {z // z ∈ S}) ≍ (⟨x, hT⟩ : {z // z ∈ T}) := by
            rintro S _ rfl _ _; exact HEq.rfl
          exact Sigma.ext (Subtype.ext hA) (hmem _ _ hA _ _) }
    apply congrArg₂ (· + ·)
    · rw [Fintype.sum_equiv eBA
        (fun s => ψ ⟨insert s.2.1 s.1.1, by rw [Finset.card_insert_of_notMem s.2.2, s.1.2]⟩ *
          ψ ⟨insert s.2.1 s.1.1, by rw [Finset.card_insert_of_notMem s.2.2, s.1.2]⟩)
        (fun s => ψ s.1 * ψ s.1) (fun _ => rfl)]
      rw [show ∑ s : (Σ A : HSec l (p + 1), {x : X l // x ∈ A.1}), ψ s.1 * ψ s.1 =
          ∑ A : HSec l (p + 1), ∑ _x : {x : X l // x ∈ A.1}, ψ A * ψ A from Fintype.sum_sigma _]
      apply Finset.sum_congr rfl; intro A _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe A.1, A.2]
    · rw [Fintype.sum_equiv eBA
        (fun s => ∑ y : {y : X l // y ∉ insert s.2.1 s.1.1},
          ψ ⟨insert s.2.1 s.1.1, by rw [Finset.card_insert_of_notMem s.2.2, s.1.2]⟩ *
          ψ ⟨insert y.1 s.1.1, by rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_insert_of_mem h)), s.1.2]⟩)
        (fun s => ∑ y : {y : X l // y ∉ s.1.1},
          ψ s.1 * ψ ⟨insert y.1 (s.1.1.erase s.2.1), by
            rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem s.2.2, s.1.2]; rfl⟩) ?_]
      · exact Fintype.sum_sigma _
      · rintro ⟨B, x⟩; dsimp only [eBA]
        apply Finset.sum_congr rfl; intro y _
        congr 2; ext z; simp [Finset.erase_insert x.2]
  have hdiag : ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1},
      ψ ⟨insert y.1 (A.1.erase x.1), by
        rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem x.2, A.2]; rfl⟩ ^ 2 =
      ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1}, ψ A ^ 2 := by
    let T := {t : HSec l (p + 1) × X l × X l // t.2.1 ∈ t.1.1 ∧ t.2.2 ∉ t.1.1}
    let fT : T → T := fun ⟨⟨A, x, y⟩, hx, hy⟩ =>
      ⟨⟨⟨insert y (A.1.erase x), by
          rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hx, A.2]; rfl⟩, y, x⟩,
       Finset.mem_insert_self _ _,
       fun h => (Finset.mem_insert.mp h).elim (fun he => hy (he ▸ hx)) (Finset.notMem_erase _ _)⟩
    have hfT_inv : ∀ t : T, fT (fT t) = t := by
      rintro ⟨⟨A, x, y⟩, hx, hy⟩
      apply Subtype.ext
      refine Prod.ext (Subtype.ext ?_) rfl
      dsimp only [fT]
      rw [Finset.erase_insert (fun h => hy (Finset.mem_of_mem_erase h)), Finset.insert_erase hx]
    let eT : T ≃ T :=
      { toFun := fT, invFun := fT, left_inv := hfT_inv, right_inv := hfT_inv }
    have hsum_to_T : ∀ g : T → ℝ,
        ∑ t : T, g t = ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1},
          g ⟨⟨A, x.1, y.1⟩, x.2, y.2⟩ := by
      intro g
      let eS : (Σ A : HSec l (p + 1), {x : X l // x ∈ A.1} × {y : X l // y ∉ A.1}) ≃ T :=
        { toFun := fun ⟨A, x, y⟩ => ⟨⟨A, x.1, y.1⟩, x.2, y.2⟩
          invFun := fun ⟨⟨A, x, y⟩, hx, hy⟩ => ⟨A, ⟨x, hx⟩, ⟨y, hy⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv eS (fun s => g (eS s)) g (fun _ => rfl)]
      rw [show ∑ s : (Σ A : HSec l (p + 1), {x : X l // x ∈ A.1} × {y : X l // y ∉ A.1}), g (eS s) =
          ∑ A : HSec l (p + 1), ∑ xy : {x : X l // x ∈ A.1} × {y : X l // y ∉ A.1}, g (eS ⟨A, xy⟩) from
        Fintype.sum_sigma _]
      apply Finset.sum_congr rfl; intro A _
      rw [Fintype.sum_prod_type]
      rfl
    have h1 : ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1},
        ψ ⟨insert y.1 (A.1.erase x.1), by
          rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem x.2, A.2]; rfl⟩ ^ 2 =
        ∑ t : T, ψ (eT t).1.1 ^ 2 := by
      rw [hsum_to_T (fun t => ψ (eT t).1.1 ^ 2)]
      rfl
    have h2 : ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1}, ψ A ^ 2 =
        ∑ t : T, ψ t.1.1 ^ 2 := (hsum_to_T (fun t => ψ t.1.1 ^ 2)).symm
    rw [h1, h2]
    exact Fintype.sum_equiv eT (fun t => ψ (eT t).1.1 ^ 2) (fun t => ψ t.1.1 ^ 2) (fun _ => rfl)
  have hconst : ∑ A : HSec l (p + 1), ∑ _x : {x : X l // x ∈ A.1}, ∑ _y : {y : X l // y ∉ A.1}, ψ A ^ 2 =
      ((p + 1 : ℕ) : ℝ) * ((V l : ℝ) - (p + 1)) * dotProduct ψ ψ := by
    by_cases hle : p + 1 ≤ V l
    · have hi : ∀ A : HSec l (p + 1),
          ∑ _x : {x : X l // x ∈ A.1}, ∑ _y : {y : X l // y ∉ A.1}, ψ A ^ 2 =
            ((p + 1 : ℕ) : ℝ) * ((V l : ℝ) - (p + 1)) * (ψ A * ψ A) := by
        intro A
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
        have hx : Fintype.card {x : X l // x ∈ A.1} = p + 1 := by rw [Fintype.card_coe, A.2]
        have hy : Fintype.card {y : X l // y ∉ A.1} = V l - (p + 1) := by
          rw [show Fintype.card {y : X l // y ∉ A.1} = (Finset.univ \ A.1).card from
            Fintype.card_of_subtype (Finset.univ \ A.1) (fun y => by simp),
            Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A.1),
            Finset.card_univ, card_X, A.2]
        rw [hx, hy, Nat.cast_sub hle]; push_cast; ring
      simp_rw [hi, ← Finset.mul_sum]; rfl
    · haveI : IsEmpty (HSec l (p + 1)) := ⟨fun A => hle (by
        have := A.2 ▸ Finset.card_le_univ A.1; rwa [card_X] at this)⟩
      simp [dotProduct]
  rw [hsym]
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1},
      2 * ψ ⟨insert y.1 (A.1.erase x.1), by
        rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem x.2, A.2]; rfl⟩ * ψ A =
      2 * ∑ A : HSec l (p + 1), ∑ x : {x : X l // x ∈ A.1}, ∑ y : {y : X l // y ∉ A.1},
        ψ A * ψ ⟨insert y.1 (A.1.erase x.1), by
          rw [Finset.card_insert_of_notMem (fun h => y.2 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem x.2, A.2]; rfl⟩ := by
    simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro A _
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
  rw [hdiag, h2, hconst]
  linarith

lemma exists_lower_bound_const :
    ∃ C : ℝ, 0 < C ∧ ∀ l p : ℕ, 1 ≤ p → 2 * p ≤ V l →
      (1 - C * R l ^ (-(4 : ℝ) / 13)) * gap l * (p : ℝ) * (1 - (p : ℝ) / V l) ≤ E₀ l p := by
  obtain ⟨C, hCpos, hcmp⟩ := Conjectures.EdgePublic.FerroPermutationComparison
  refine ⟨C, hCpos, fun l p hp1 hp2 => ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨q, rfl⟩
  refine le_E₀_of_quad hp2 _ fun ψ hψ => ?_
  have hne : Nonempty (HSec l (q + 1)) := Fintype.card_pos_iff.mp (card_HSec_pos (by omega))
  let A₀ : HSec l (q + 1) := Classical.arbitrary _
  let f : Equiv.Perm (X l) → ℝ := fun σ => ψ (permAction σ A₀)
  have hD_eq : ∀ x y : X l,
      (∑ σ : Equiv.Perm (X l), (f (σ.trans (Equiv.swap x y)) - f σ) ^ 2) =
        ((q + 1).factorial * (V l - (q + 1)).factorial : ℕ) *
          ∑ A : HSec l (q + 1), (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 := by
    intro x y
    have hfib : ∀ A : HSec l (q + 1),
        ((Finset.univ.filter (fun σ : Equiv.Perm (X l) => permAction σ A₀ = A)).card) =
          (q + 1).factorial * (V l - (q + 1)).factorial := by
      intro A
      -- Transitivity of S_V on HSec l (q+1): pick τ with permAction τ A₀ = A
      have hcard_eq : A₀.1.card = A.1.card := by rw [A₀.2, A.2]
      have hcard_c : (A₀.1ᶜ).card = (A.1ᶜ).card := by
        simp [Finset.card_compl, hcard_eq]
      let e1 : A₀.1 ≃ A.1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_eq])
      let e2 : (A₀.1ᶜ : Finset (X l)) ≃ (A.1ᶜ : Finset (X l)) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_c])
      let τ : Equiv.Perm (X l) :=
        { toFun := fun z => if h : z ∈ A₀.1 then (e1 ⟨z, h⟩).1 else (e2 ⟨z, Finset.mem_compl.mpr h⟩).1
          invFun := fun z => if h : z ∈ A.1 then (e1.symm ⟨z, h⟩).1 else (e2.symm ⟨z, Finset.mem_compl.mpr h⟩).1
          left_inv := fun z => by
            by_cases h : z ∈ A₀.1
            · simp only [dif_pos h, dif_pos (e1 ⟨z, h⟩).2]; simp
            · have h2 : (e2 ⟨z, Finset.mem_compl.mpr h⟩).1 ∉ A.1 := Finset.mem_compl.mp (e2 ⟨z, Finset.mem_compl.mpr h⟩).2
              simp only [dif_neg h, dif_neg h2]; simp
          right_inv := fun z => by
            by_cases h : z ∈ A.1
            · simp only [dif_pos h, dif_pos (e1.symm ⟨z, h⟩).2]; simp
            · have h2 : (e2.symm ⟨z, Finset.mem_compl.mpr h⟩).1 ∉ A₀.1 := Finset.mem_compl.mp (e2.symm ⟨z, Finset.mem_compl.mpr h⟩).2
              simp only [dif_neg h, dif_neg h2]; simp }
      have hτ : permAction τ A₀ = A := by
        apply Subtype.ext; ext z; simp only [permAction_val, Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩; simp [τ, hw]
        · intro hz; refine ⟨(e1.symm ⟨z, hz⟩).1, (e1.symm ⟨z, hz⟩).2, ?_⟩
          simp [τ, (e1.symm ⟨z, hz⟩).2]
      have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (X l) => permAction σ A₀ = A)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (X l) => permAction σ A₀ = A₀)).card := by
        refine Finset.card_bij (fun σ _ => σ.trans τ.symm) ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rw [permAction_trans, hσ, ← hτ]; apply Subtype.ext; ext z; simp [permAction_val, Finset.mem_image]
        · intro σ₁ _ σ₂ _ h; apply Equiv.ext; intro z; exact τ.symm.injective (congr_fun (congr_arg DFunLike.coe h) z)
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          refine ⟨σ.trans τ, by simp [permAction_trans, hσ, hτ], by ext z; simp⟩
      rw [hbij]
      let eStab : {σ : Equiv.Perm (X l) // permAction σ A₀ = A₀} ≃
          Equiv.Perm A₀.1 × Equiv.Perm (A₀.1ᶜ : Finset (X l)) :=
        { toFun := fun ⟨σ, hσ⟩ =>
            have hmem : ∀ z, σ z ∈ A₀.1 ↔ z ∈ A₀.1 := by
              have heq : A₀.1.image σ = A₀.1 := congr_arg Subtype.val hσ
              intro z; constructor
              · intro h; rw [← heq] at h; rcases Finset.mem_image.mp h with ⟨w, hw, hwz⟩
                exact σ.injective hwz ▸ hw
              · intro h; rw [← heq]; exact Finset.mem_image_of_mem σ h
            ({ toFun := fun z => ⟨σ z.1, (hmem z.1).mpr z.2⟩
               invFun := fun z => ⟨σ.symm z.1, (hmem _).mp (by simpa using z.2)⟩
               left_inv := fun z => Subtype.ext (σ.symm_apply_apply z.1)
               right_inv := fun z => Subtype.ext (σ.apply_symm_apply z.1) },
             { toFun := fun z => ⟨σ z.1, Finset.mem_compl.mpr (mt (hmem z.1).mp (Finset.mem_compl.mp z.2))⟩
               invFun := fun z => ⟨σ.symm z.1, Finset.mem_compl.mpr (mt (hmem _).mpr (by simpa using Finset.mem_compl.mp z.2))⟩
               left_inv := fun z => Subtype.ext (σ.symm_apply_apply z.1)
               right_inv := fun z => Subtype.ext (σ.apply_symm_apply z.1) })
          invFun := fun ⟨π₁, π₂⟩ =>
            ⟨{ toFun := fun z => if h : z ∈ A₀.1 then (π₁ ⟨z, h⟩).1 else (π₂ ⟨z, Finset.mem_compl.mpr h⟩).1
               invFun := fun z => if h : z ∈ A₀.1 then (π₁.symm ⟨z, h⟩).1 else (π₂.symm ⟨z, Finset.mem_compl.mpr h⟩).1
               left_inv := fun z => by
                 by_cases h : z ∈ A₀.1
                 · simp only [dite_eq_left h, dite_eq_left (π₁ ⟨z, h⟩).2]; simp
                 · have h2 : (π₂ ⟨z, Finset.mem_compl.mpr h⟩).1 ∉ A₀.1 := Finset.mem_compl.mp (π₂ ⟨z, Finset.mem_compl.mpr h⟩).2
                   simp only [dite_eq_right h, dite_eq_right h2]; simp
               right_inv := fun z => by
                 by_cases h : z ∈ A₀.1
                 · simp only [dite_eq_left h, dite_eq_left (π₁.symm ⟨z, h⟩).2]; simp
                 · have h2 : (π₂.symm ⟨z, Finset.mem_compl.mpr h⟩).1 ∉ A₀.1 := Finset.mem_compl.mp (π₂.symm ⟨z, Finset.mem_compl.mpr h⟩).2
                   simp only [dite_eq_right h, dite_eq_right h2]; simp },
             by
               apply Subtype.ext; ext z; simp only [permAction_val, Finset.mem_image]
               constructor
               · rintro ⟨w, hw, rfl⟩; simp [hw]
               · intro hz; exact ⟨(π₁.symm ⟨z, hz⟩).1, (π₁.symm ⟨z, hz⟩).2, by simp [(π₁.symm ⟨z, hz⟩).2]⟩⟩
          left_inv := fun ⟨σ, _⟩ => by
            apply Subtype.ext; ext z; by_cases h : z ∈ A₀.1 <;> simp [h]
          right_inv := fun ⟨π₁, π₂⟩ => by
            apply Prod.ext
            · apply Equiv.ext; intro z; apply Subtype.ext; simp [z.2]
            · apply Equiv.ext; intro z; apply Subtype.ext; simp [Finset.mem_compl.mp z.2] }
      have hstab : (Finset.univ.filter (fun σ : Equiv.Perm (X l) => permAction σ A₀ = A₀)).card =
          Fintype.card (Equiv.Perm A₀.1 × Equiv.Perm (A₀.1ᶜ : Finset (X l))) := by
        rw [← Fintype.card_congr eStab]
        exact (Fintype.card_of_subtype (Finset.univ.filter (fun σ : Equiv.Perm (X l) => permAction σ A₀ = A₀))
          (fun σ => by simp)).symm
      rw [hstab, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe,
        Fintype.card_coe, Finset.card_compl, card_X, A₀.2]
    rw [show ∑ σ : Equiv.Perm (X l), (f (σ.trans (Equiv.swap x y)) - f σ) ^ 2 =
        ∑ A : HSec l (q + 1), ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (X l) => permAction σ A₀ = A),
          (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (X l) => permAction σ A₀)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro A _
      apply Finset.sum_congr rfl; intro σ hσ
      have hA := (Finset.mem_filter.mp hσ).2
      simp only [f, permAction_trans, hA]]
    simp_rw [Finset.sum_const, nsmul_eq_mul, hfib, ← Finset.mul_sum]
  have hfc := hcmp l f
  dsimp only at hfc
  simp_rw [hD_eq, ← Finset.mul_sum] at hfc
  have hMpos : (0 : ℝ) < (((q + 1).factorial * (V l - (q + 1)).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hred : (1 - C * R l ^ (-(4 : ℝ) / 13)) * gap l / (V l : ℝ) *
      ∑ x : X l, ∑ y : X l, ∑ A : HSec l (q + 1), (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2 ≤
      ∑ e : E l, ∑ A : HSec l (q + 1), (ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A) ^ 2 := by
    have hmul : (((q + 1).factorial * (V l - (q + 1)).factorial : ℕ) : ℝ) *
        ((1 - C * R l ^ (-(4 : ℝ) / 13)) * gap l / (V l : ℝ) *
          ∑ x : X l, ∑ y : X l, ∑ A : HSec l (q + 1), (ψ (permAction (Equiv.swap x y) A) - ψ A) ^ 2) ≤
        (((q + 1).factorial * (V l - (q + 1)).factorial : ℕ) : ℝ) *
        ∑ e : E l, ∑ A : HSec l (q + 1), (ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A) ^ 2 := by
      rw [← mul_assoc, mul_comm (((q + 1).factorial * (V l - (q + 1)).factorial : ℕ) : ℝ), mul_assoc]
      exact hfc
    exact le_of_mul_le_mul_left hmul hMpos
  rw [sum_swap_complete_eq] at hred
  have hker : Sp l q ψ = 0 := hψ
  rw [hker, dotProduct_zero, sub_zero] at hred
  have hgap := gap_pos l
  have hV := V_real_pos l
  have hnorm_nn : 0 ≤ dotProduct ψ ψ := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hstep1 : (1 - C * R l ^ (-(4 : ℝ) / 13)) * gap l / (V l : ℝ) *
      (((q + 1 : ℕ) : ℝ) * ((V l : ℝ) - (q + 1) + 1) * dotProduct ψ ψ) ≤
      dotProduct ψ (HMat l (q + 1) *ᵥ ψ) := by
    rw [quad_HMat]; linarith [mul_le_mul_of_nonneg_left hred (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  by_cases hf : 0 ≤ 1 - C * R l ^ (-(4 : ℝ) / 13)
  · have hcomp : ((q + 1 : ℕ) : ℝ) * (1 - ((q + 1 : ℕ) : ℝ) / V l) ≤
        ((q + 1 : ℕ) : ℝ) * ((V l : ℝ) - (q + 1) + 1) / V l := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [show 1 - ((q + 1 : ℕ) : ℝ) / V l = ((V l : ℝ) - ((q + 1 : ℕ) : ℝ)) / V l by field_simp]
      apply div_le_div_of_nonneg_right _ hV.le
      push_cast; linarith
    calc (1 - C * R l ^ (-(4 : ℝ) / 13)) * gap l * ((q + 1 : ℕ) : ℝ) * (1 - ((q + 1 : ℕ) : ℝ) / V l) * dotProduct ψ ψ
        = (1 - C * R l ^ (-(4 : ℝ) / 13)) * gap l *
            (((q + 1 : ℕ) : ℝ) * (1 - ((q + 1 : ℕ) : ℝ) / V l)) * dotProduct ψ ψ := by ring
      _ ≤ (1 - C * R l ^ (-(4 : ℝ) / 13)) * gap l *
            (((q + 1 : ℕ) : ℝ) * ((V l : ℝ) - (q + 1) + 1) / V l) * dotProduct ψ ψ := by
            apply mul_le_mul_of_nonneg_right _ hnorm_nn
            exact mul_le_mul_of_nonneg_left hcomp (mul_nonneg hf hgap.le)
      _ = (1 - C * R l ^ (-(4 : ℝ) / 13)) * gap l / (V l : ℝ) *
            (((q + 1 : ℕ) : ℝ) * ((V l : ℝ) - (q + 1) + 1) * dotProduct ψ ψ) := by ring
      _ ≤ dotProduct ψ (HMat l (q + 1) *ᵥ ψ) := hstep1
  · push_neg at hf
    have hnn := quad_HMat_nonneg ψ
    have hpos_r : 0 ≤ gap l * ((q + 1 : ℕ) : ℝ) * (1 - ((q + 1 : ℕ) : ℝ) / V l) * dotProduct ψ ψ := by
      have h1 : 0 ≤ 1 - ((q + 1 : ℕ) : ℝ) / V l := by
        have : ((q + 1 : ℕ) : ℝ) ≤ V l := by exact_mod_cast (by omega : q + 1 ≤ V l)
        have : ((q + 1 : ℕ) : ℝ) / V l ≤ 1 := (div_le_one hV).mpr this
        linarith
      positivity
    have hneg : (1 - C * R l ^ (-(4 : ℝ) / 13)) *
        (gap l * ((q + 1 : ℕ) : ℝ) * (1 - ((q + 1 : ℕ) : ℝ) / V l) * dotProduct ψ ψ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hf.le hpos_r
    linarith

/-! ### Complex trial state helper -/

lemma E₀_le_complex_rayleigh {l p : ℕ} (hp : 2 * p ≤ V l) (v : HSec l p → ℂ)
    (hv_ne : v ≠ 0)
    (hker : ∀ (q : ℕ) (hq : p = q + 1) (B : HSec l q),
      ∑ x : {x : X l // x ∉ B.1}, v ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2, hq]⟩ = 0) :
    E₀ l p * (∑ A : HSec l p, ‖v A‖ ^ 2) ≤
      (1 / 4 : ℝ) * ∑ e : E l, ∑ A : HSec l p, ‖v (permAction (Equiv.swap e.1 (tip e)) A) - v A‖ ^ 2 := by
  let vr : HSec l p → ℝ := fun A => (v A).re
  let vi : HSec l p → ℝ := fun A => (v A).im
  have hmem : ∀ w : HSec l p → ℝ,
      (∀ (q : ℕ) (hq : p = q + 1) (B : HSec l q),
        ∑ x : {x : X l // x ∉ B.1}, w ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2, hq]⟩ = 0) →
      w ∈ KSub l p := by
    intro w hw; cases p with
    | zero => exact Submodule.mem_top
    | succ q =>
      simp only [KSub, LinearMap.mem_ker]; ext B
      exact hw q rfl B
  have hvr : vr ∈ KSub l p := hmem vr fun q hq B => by
    have := congr_arg Complex.re (hker q hq B); simpa [vr] using this
  have hvi : vi ∈ KSub l p := hmem vi fun q hq B => by
    have := congr_arg Complex.im (hker q hq B); simpa [vi] using this
  have hle_r : E₀ l p * dotProduct vr vr ≤ dotProduct vr (HMat l p *ᵥ vr) := by
    by_cases h0 : vr = 0
    · rw [h0]; simp
    · exact E₀_le_rayleigh hp vr hvr h0
  have hle_i : E₀ l p * dotProduct vi vi ≤ dotProduct vi (HMat l p *ᵥ vi) := by
    by_cases h0 : vi = 0
    · rw [h0]; simp
    · exact E₀_le_rayleigh hp vi hvi h0
  have hnorm : ∑ A : HSec l p, ‖v A‖ ^ 2 = dotProduct vr vr + dotProduct vi vi := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro A _
    have := Complex.normSq_eq_norm_sq (v A)
    rw [Complex.normSq_apply] at this
    simp [vr, vi]; linarith
  have hE : (1 / 4 : ℝ) * ∑ e : E l, ∑ A : HSec l p, ‖v (permAction (Equiv.swap e.1 (tip e)) A) - v A‖ ^ 2 =
      dotProduct vr (HMat l p *ᵥ vr) + dotProduct vi (HMat l p *ᵥ vi) := by
    rw [quad_HMat vr, quad_HMat vi, ← mul_add]; congr 1
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro A _
    have := Complex.normSq_eq_norm_sq (v (permAction (Equiv.swap e.1 (tip e)) A) - v A)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    dsimp only [vr, vi]; nlinarith
  rw [hnorm, hE, mul_add]
  linarith

/-! ### Case 1 upper bound: `1 ≤ p` and `p ^ 4 ≤ (l + 3) ^ 11` -/

noncomputable def zPhase (l : ℕ) (x : X l) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x 0).val : ℝ) / R l)

lemma norm_zPhase (l : ℕ) (x : X l) : ‖zPhase l x‖ = 1 := by
  unfold zPhase
  rw [show (2 * Real.pi * Complex.I * ((x 0).val : ℝ) / R l : ℂ) =
      (((2 * Real.pi * ((x 0).val : ℝ) / R l) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma sum_zPhase_eq_zero (l : ℕ) : ∑ x : X l, zPhase l x = 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / R l)
  have hω_ne : ω ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hR := R_pos l
    have h1 : (1 : ℝ) / R l = (n : ℝ) := by
      rw [show (2 * Real.pi * Complex.I / R l : ℂ) = ((2 * Real.pi / R l : ℝ) : ℂ) * Complex.I by push_cast; ring] at hn
      have him := congr_arg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_im, Complex.intCast_re,
        Complex.mul_re] at him
      have h2π : 0 < 2 * Real.pi := by positivity
      have h2r : (2 : ℂ).re = 2 := rfl
      have h2i : (2 : ℂ).im = 0 := rfl
      have : 2 * Real.pi / R l = (n : ℝ) * (2 * Real.pi) := by simp [h2r, h2i] at him; linarith
      field_simp at this ⊢; linarith
    have hlt : 0 < 1 / R l ∧ 1 / R l < 1 := ⟨by positivity, (div_lt_one hR).mpr (by linarith [R_ge_three l])⟩
    have hn0 : (0 : ℤ) < n := by
      have : (0 : ℝ) < (n : ℝ) := h1 ▸ hlt.1
      exact_mod_cast this
    have hn1 : n < (1 : ℤ) := by
      have : (n : ℝ) < (1 : ℝ) := h1 ▸ hlt.2
      exact_mod_cast this
    omega
  have hpow : ω ^ (l + 3) = 1 := by
    rw [← Complex.exp_nat_mul]
    rw [show ((l + 3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / R l) = 2 * Real.pi * Complex.I by
      unfold R; push_cast; have hne : (l : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + 2)
      field_simp]
    exact Complex.exp_two_pi_mul_I
  have hsum_zmod : ∑ a : ZMod (l + 3), Complex.exp (2 * Real.pi * Complex.I * (a.val : ℝ) / R l) = 0 := by
    have heq : ∑ a : ZMod (l + 3), Complex.exp (2 * Real.pi * Complex.I * (a.val : ℝ) / R l) =
        ∑ k ∈ Finset.range (l + 3), ω ^ k := by
      refine Finset.sum_bij (fun a _ => a.val)
        (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
        (fun a₁ _ a₂ _ h => ZMod.val_injective (l + 3) h)
        (fun k hk => ⟨(k : ZMod (l + 3)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun a _ => by dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring)
    rw [heq, geom_sum_eq hω_ne, hpow, sub_self, zero_div]
  let e : X l ≃ ZMod (l + 3) × (ZMod (l + 3) × ZMod (l + 3)) :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun ⟨a, b, c⟩ => ![a, b, c]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c⟩ => rfl }
  unfold zPhase
  rw [Fintype.sum_equiv e (fun x => Complex.exp (2 * Real.pi * Complex.I * ((x 0).val : ℝ) / R l))
    (fun t => Complex.exp (2 * Real.pi * Complex.I * (t.1.val : ℝ) / R l)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, hsum_zmod, mul_zero]

lemma norm_zPhase_tip_sub (l : ℕ) (e : E l) :
    ‖zPhase l (tip e) - zPhase l e.1‖ ^ 2 = if e.2 = 0 then 2 * gap l else 0 := by
  split_ifs with h
  · have htip : zPhase l (tip e) = zPhase l e.1 * Complex.exp (2 * Real.pi * Complex.I / R l) := by
      unfold zPhase tip
      rw [← Complex.exp_add]
      have h0 : ((e.1 0 + if (0 : Fin 3) = e.2 then 1 else 0).val : ℝ) = ((e.1 0).val : ℝ) + 1 ∨
          ((e.1 0 + if (0 : Fin 3) = e.2 then 1 else 0).val : ℝ) = ((e.1 0).val : ℝ) + 1 - R l := by
        simp only [h, ↓reduceIte]
        by_cases hlt : (e.1 0).val + 1 < l + 3
        · left
          have : (e.1 0 + 1).val = (e.1 0).val + 1 := by
            haveI : Fact (1 < l + 3) := ⟨by omega⟩
            rw [ZMod.val_add, ZMod.val_one (l + 3), Nat.mod_eq_of_lt hlt]
          exact_mod_cast this
        · right
          have heq : (e.1 0).val + 1 = l + 3 := by have := ZMod.val_lt (e.1 0); omega
          have : (e.1 0 + 1).val = 0 := by
            haveI : Fact (1 < l + 3) := ⟨by omega⟩
            rw [ZMod.val_add, ZMod.val_one (l + 3), heq, Nat.mod_self]
          rw [this]; unfold R; push_cast
          have : ((e.1 0).val : ℝ) + 1 = (l : ℝ) + 3 := by exact_mod_cast heq
          linarith
      rcases h0 with hadd | hwrap
      · congr 1; rw [hadd]; push_cast; ring
      · rw [hwrap]
        have hR : (R l : ℂ) ≠ 0 := by exact_mod_cast (R_pos l).ne'
        rw [show (2 * Real.pi * Complex.I * (((((e.1 0).val : ℝ) + 1 - R l) : ℝ) : ℂ) / R l) =
            (2 * Real.pi * Complex.I * ((e.1 0).val : ℝ) / R l + 2 * Real.pi * Complex.I / R l) - 2 * Real.pi * Complex.I by
          push_cast; field_simp]
        rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [htip, show zPhase l e.1 * Complex.exp (2 * Real.pi * Complex.I / R l) - zPhase l e.1 =
        zPhase l e.1 * (Complex.exp (2 * Real.pi * Complex.I / R l) - 1) by ring,
      norm_mul, norm_zPhase, one_mul]
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I / R l) =
        ((Real.cos (2 * Real.pi / R l) : ℝ) : ℂ) + ((Real.sin (2 * Real.pi / R l) : ℝ) : ℂ) * Complex.I := by
      rw [show (2 * Real.pi * Complex.I / R l : ℂ) = ((2 * Real.pi / R l : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [← Complex.normSq_eq_norm_sq, hexp_eq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
    unfold gap
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi / R l)]
  · have : (tip e) 0 = e.1 0 := by simp [tip, Ne.symm h]
    simp [zPhase, this]

noncomputable def trialPsi (l p : ℕ) (A : HSec l p) : ℂ :=
  ∏ x ∈ A.1, zPhase l x

lemma norm_trialPsi (l p : ℕ) (A : HSec l p) : ‖trialPsi l p A‖ = 1 := by
  unfold trialPsi
  rw [norm_prod]
  exact Finset.prod_eq_one fun x _ => norm_zPhase l x

lemma sum_norm_sq_trialPsi (l p : ℕ) :
    ∑ A : HSec l p, ‖trialPsi l p A‖ ^ 2 = (Nat.choose (V l) p : ℝ) := by
  simp_rw [norm_trialPsi, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_HSec]

lemma card_HSec_containing_pair {l p : ℕ} (x y : X l) (hxy : x ≠ y) (hp : 1 ≤ p) :
    ((Finset.univ.filter (fun A : HSec l p => x ∈ A.1 ∧ y ∉ A.1)).card) =
      Nat.choose (V l - 2) (p - 1) := by
  let S := (Finset.univ.erase x).erase y
  have hScard : S.card = V l - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, card_X]; omega
  rw [← hScard, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ => A.1.erase x) ?_ ?_ ?_
  · intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨hx, hy⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun z hz => ?_, by rw [Finset.card_erase_of_mem hx, A.2]⟩
    have ⟨hzx, hzA⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_erase.mpr ⟨fun hzy => hy (hzy ▸ hzA), Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
  · intro A₁ h₁ A₂ h₂ heq
    have hx1 := (Finset.mem_filter.mp h₁).2.1
    have hx2 := (Finset.mem_filter.mp h₂).2.1
    ext z
    have := congr_arg (fun s : Finset (X l) => z ∈ insert x s) heq
    simpa [Finset.insert_erase hx1, Finset.insert_erase hx2] using this
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hxB : x ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hB.1 h)).2).1 rfl
    have hyB : y ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
    refine ⟨⟨insert x B, by rw [Finset.card_insert_of_notMem hxB, hB.2]; omega⟩, ?_, Finset.erase_insert hxB⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or, true_and]
    rintro (rfl | hy')
    · exact hxy rfl
    · exact hyB hy'

private noncomputable def trialSpC (l q : ℕ) (B : HSec l q) : ℂ :=
  ∑ x : {x : X l // x ∉ B.1}, trialPsi l (q + 1) ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩

private lemma trialPsi_Sp_norm_sq {l q : ℕ} (hp2 : 2 * (q + 1) ≤ V l) :
    ∑ B : HSec l q, ‖trialSpC l q B‖ ^ 2 =
      ((q + 1 : ℕ) : ℝ) * (q : ℝ) / ((V l : ℝ) - 1) * (Nat.choose (V l) (q + 1) : ℝ) := by
  have hV_ge : 27 ≤ V l := V_ge_27 l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVm1 : (0 : ℝ) < (V l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast (by omega : 2 ≤ V l)
    linarith
  let SpC := trialSpC l q
  let ψ := trialPsi l (q + 1)
  have hSp_eq : ∀ B : HSec l q, ‖SpC B‖ ^ 2 = ‖∑ b ∈ B.1, zPhase l b‖ ^ 2 := by
    intro B
    have hfac : SpC B = (∏ b ∈ B.1, zPhase l b) * (∑ x ∈ B.1ᶜ, zPhase l x) := by
      unfold SpC; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_compl.mpr x.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, Finset.mem_compl.mp hx⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => by unfold trialPsi; rw [Finset.prod_insert x.2, mul_comm])
    have hcomp : ∑ x ∈ B.1ᶜ, zPhase l x = -∑ b ∈ B.1, zPhase l b := by
      have := Finset.sum_add_sum_compl B.1 (zPhase l)
      rw [sum_zPhase_eq_zero l] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [hfac, hcomp, norm_mul, norm_neg, norm_prod, Finset.prod_eq_one (fun b _ => norm_zPhase l b), one_mul]
  have hSp_eq_sum : ∑ B : HSec l q, ‖trialSpC l q B‖ ^ 2 = ∑ B : HSec l q, ‖∑ b ∈ B.1, zPhase l b‖ ^ 2 :=
    Finset.sum_congr rfl fun B _ => hSp_eq B
  rw [hSp_eq_sum]
  have hexpand : ∀ B : HSec l q,
      ‖∑ b ∈ B.1, zPhase l b‖ ^ 2 =
        (q : ℝ) + (∑ x : X l, ∑ y : X l, if x ≠ y ∧ x ∈ B.1 ∧ y ∈ B.1 then
          (zPhase l x * star (zPhase l y)).re else 0) := by
    intro B
    have h1 : (∑ x ∈ B.1, ∑ y ∈ B.1, conj (zPhase l x) * zPhase l y).re =
        ∑ x ∈ B.1, ∑ y ∈ B.1, (zPhase l x * star (zPhase l y)).re := by
      rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro y _
      have : conj (zPhase l x) * zPhase l y = star (zPhase l x * star (zPhase l y)) := by
        rw [star_mul, star_star, mul_comm]; rfl
      rw [this, Complex.star_def, Complex.conj_re]
    have h0 : ‖∑ b ∈ B.1, zPhase l b‖ ^ 2 =
        ∑ x ∈ B.1, ∑ y ∈ B.1, (zPhase l x * star (zPhase l y)).re := by
      rw [← Complex.normSq_eq_norm_sq]
      have hns : ((Complex.normSq (∑ b ∈ B.1, zPhase l b) : ℝ) : ℂ) =
          ∑ x ∈ B.1, ∑ y ∈ B.1, conj (zPhase l x) * zPhase l y := by
        rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hns_re := congr_arg Complex.re hns
      rw [Complex.ofReal_re, h1] at hns_re
      exact hns_re
    rw [h0]
    have hsplit : ∀ x ∈ B.1, ∑ y ∈ B.1, (zPhase l x * star (zPhase l y)).re =
        1 + ∑ y ∈ B.1, if x ≠ y then (zPhase l x * star (zPhase l y)).re else 0 := by
      intro x hx
      rw [← Finset.add_sum_erase B.1 _ hx]
      apply congrArg₂ (· + ·)
      · have h1x : zPhase l x * star (zPhase l x) = ((‖zPhase l x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_norm_sq]
          exact (Complex.normSq_eq_conj_mul_self (z := zPhase l x)).symm
        rw [h1x, norm_zPhase, one_pow, Complex.ofReal_one, Complex.one_re]
      · rw [← Finset.sum_erase_add B.1 _ hx]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [if_pos (Finset.ne_of_mem_erase hy).symm]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, B.2, nsmul_eq_mul, mul_one]
    apply congrArg ((q : ℝ) + ·)
    have hmem_sum : ∀ (f : X l → ℝ), ∑ y ∈ B.1, f y = ∑ y : X l, if y ∈ B.1 then f y else 0 := fun f => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc ∑ x ∈ B.1, ∑ y ∈ B.1, (if x ≠ y then (zPhase l x * star (zPhase l y)).re else 0)
        = ∑ x ∈ B.1, ∑ y : X l, (if y ∈ B.1 then if x ≠ y then (zPhase l x * star (zPhase l y)).re else 0 else 0) :=
            Finset.sum_congr rfl fun x _ => hmem_sum _
      _ = ∑ x : X l, (if x ∈ B.1 then ∑ y : X l, (if y ∈ B.1 then if x ≠ y then (zPhase l x * star (zPhase l y)).re else 0 else 0) else 0) :=
            hmem_sum _
      _ = ∑ x : X l, ∑ y : X l, (if x ≠ y ∧ x ∈ B.1 ∧ y ∈ B.1 then (zPhase l x * star (zPhase l y)).re else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ B.1
            · rw [if_pos hx]; refine Finset.sum_congr rfl fun y _ => by
                by_cases hy : y ∈ B.1 <;> by_cases hxy : x ≠ y <;> simp [hx, hy, hxy]
            · rw [if_neg hx]; exact (Finset.sum_eq_zero fun y _ => by simp [hx]).symm
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_HSec]
  cases q with
  | zero =>
    have hzero0 : ∀ B : HSec l 0, ∑ x : X l, ∑ y : X l,
        (if x ≠ y ∧ x ∈ B.1 ∧ y ∈ B.1 then (zPhase l x * star (zPhase l y)).re else 0) = 0 := by
      intro B; simp [Finset.card_eq_zero.mp B.2]
    simp_rw [hzero0]; simp
  | succ r =>
    cases r with
    | zero =>
      have hzero : ∀ B : HSec l 1,
          ∑ x : X l, ∑ y : X l, (if x ≠ y ∧ x ∈ B.1 ∧ y ∈ B.1 then (zPhase l x * star (zPhase l y)).re else 0) = 0 := by
        intro B
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        split_ifs with h
        · exfalso
          have hsub : ({x, y} : Finset (X l)) ⊆ B.1 := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzy
            · exact h.2.1
            · exact (Finset.mem_singleton.mp hzy) ▸ h.2.2
          have := Finset.card_le_card hsub
          rw [Finset.card_pair h.1, B.2] at this; omega
        · rfl
      simp_rw [hzero, Finset.sum_const_zero, add_zero]
      have hc2 : (Nat.choose (V l) 2 : ℝ) * 2 = (V l : ℝ) * ((V l : ℝ) - 1) := by
        have := Nat.choose_two_right (V l)
        have h1 : Nat.choose (V l) 2 * 2 = V l * (V l - 1) := by
          rw [this]
          exact Nat.div_mul_cancel (Nat.even_mul_pred_self (V l)).two_dvd
        have h1r := congr_arg (Nat.cast (R := ℝ)) h1
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ V l)] at h1r
        simpa using h1r
      have hc1 : (Nat.choose (V l) 1 : ℝ) = (V l : ℝ) := by simp
      rw [hc1]; field_simp
      change (V l : ℝ) * ((V l : ℝ) - 1) = 2 * (Nat.choose (V l) 2 : ℝ)
      linarith
    | succ s =>
      have hcard_in : ∀ x y : X l, x ≠ y →
          (Finset.univ.filter (fun B : HSec l (s + 2) => x ∈ B.1 ∧ y ∈ B.1)).card =
            Nat.choose (V l - 2) s := by
        intro x y hxy
        let S := (Finset.univ.erase x).erase y
        have hScard : S.card = V l - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
              Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, card_X]; omega
        rw [← hScard, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun B _ => (B.1.erase x).erase y) ?_ ?_ ?_
        · intro B hB
          rcases (Finset.mem_filter.mp hB).2 with ⟨hx, hy⟩
          rw [Finset.mem_powersetCard]
          refine ⟨fun z hz => ?_, by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
                Finset.card_erase_of_mem hx, B.2]; omega⟩
          have ⟨hzy, hz1⟩ := Finset.mem_erase.mp hz
          have ⟨hzx, _⟩ := Finset.mem_erase.mp hz1
          exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
        · intro B₁ h₁ B₂ h₂ heq
          rcases (Finset.mem_filter.mp h₁).2 with ⟨hx1, hy1⟩
          rcases (Finset.mem_filter.mp h₂).2 with ⟨hx2, hy2⟩
          ext z
          have := congr_arg (fun t : Finset (X l) => z ∈ insert x (insert y t)) heq
          simpa [Finset.insert_erase (Finset.mem_erase.mpr ⟨hxy.symm, hy1⟩),
            Finset.insert_erase hx1,
            Finset.insert_erase (Finset.mem_erase.mpr ⟨hxy.symm, hy2⟩),
            Finset.insert_erase hx2] using this
        · intro C hC
          rw [Finset.mem_powersetCard] at hC
          have hxC : x ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hC.1 h)).2).1 rfl
          have hyC : y ∉ C := fun h => (Finset.mem_erase.mp (hC.1 h)).1 rfl
          refine ⟨⟨insert x (insert y C), by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hxC]),
                Finset.card_insert_of_notMem hyC, hC.2]⟩, ?_, ?_⟩
          · simp [Finset.mem_insert]
          · rw [Finset.erase_insert (by simp [hxy, hxC]), Finset.erase_insert hyC]
      have hcross : ∑ B : HSec l (s + 2), ∑ x : X l, ∑ y : X l,
          (if x ≠ y ∧ x ∈ B.1 ∧ y ∈ B.1 then (zPhase l x * star (zPhase l y)).re else 0) =
          -(V l : ℝ) * (Nat.choose (V l - 2) s : ℝ) := by
        calc ∑ B : HSec l (s + 2), ∑ x : X l, ∑ y : X l,
              (if x ≠ y ∧ x ∈ B.1 ∧ y ∈ B.1 then (zPhase l x * star (zPhase l y)).re else 0)
            = ∑ x : X l, ∑ y : X l, ∑ B : HSec l (s + 2),
              (if x ≠ y ∧ x ∈ B.1 ∧ y ∈ B.1 then (zPhase l x * star (zPhase l y)).re else 0) := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
          _ = ∑ x : X l, ∑ y : X l, (if x ≠ y then (Nat.choose (V l - 2) s : ℝ) * (zPhase l x * star (zPhase l y)).re else 0) := by
                apply Finset.sum_congr rfl; intro x _
                apply Finset.sum_congr rfl; intro y _
                by_cases hxy : x ≠ y
                · rw [if_pos hxy]
                  calc ∑ B : HSec l (s + 2), (if x ≠ y ∧ x ∈ B.1 ∧ y ∈ B.1 then (zPhase l x * star (zPhase l y)).re else 0)
                      = ∑ B : HSec l (s + 2), (if x ∈ B.1 ∧ y ∈ B.1 then (zPhase l x * star (zPhase l y)).re else 0) :=
                          Finset.sum_congr rfl fun B _ => by
                            by_cases hB : x ∈ B.1 ∧ y ∈ B.1
                            · rw [if_pos ⟨hxy, hB⟩, if_pos hB]
                            · rw [if_neg (fun h => hB h.2), if_neg hB]
                    _ = (Nat.choose (V l - 2) s : ℝ) * (zPhase l x * star (zPhase l y)).re := by
                          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_in x y hxy]
                · rw [if_neg hxy]; exact Finset.sum_eq_zero fun B _ => by simp [hxy]
          _ = (Nat.choose (V l - 2) s : ℝ) * ∑ x : X l, ∑ y : X l, (if x ≠ y then (zPhase l x * star (zPhase l y)).re else 0) := by
                simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
                apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
          _ = (Nat.choose (V l - 2) s : ℝ) * (-(V l : ℝ)) := by
                congr 1
                have htot0 : ∑ x : X l, ∑ y : X l, (zPhase l x * star (zPhase l y)).re = 0 := by
                  have : ∑ x : X l, ∑ y : X l, zPhase l x * star (zPhase l y) = 0 := by
                    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sum_zPhase_eq_zero l, zero_mul]
                  have := congr_arg Complex.re this
                  simpa [Complex.re_sum] using this
                have hdiagV : ∑ x : X l, ∑ y : X l, (if x = y then (zPhase l x * star (zPhase l y)).re else 0) = (V l : ℝ) := by
                  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
                  have : ∀ x : X l, (zPhase l x * star (zPhase l x)).re = 1 := fun x => by
                    have h1 : zPhase l x * star (zPhase l x) = ((‖zPhase l x‖ ^ 2 : ℝ) : ℂ) := by
                      rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_norm_sq]
                      exact (Complex.normSq_eq_conj_mul_self (z := zPhase l x)).symm
                    rw [h1, norm_zPhase, one_pow, Complex.ofReal_one, Complex.one_re]
                  simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_X]
                have hadd : (∑ x : X l, ∑ y : X l, (if x ≠ y then (zPhase l x * star (zPhase l y)).re else 0)) +
                    (∑ x : X l, ∑ y : X l, (if x = y then (zPhase l x * star (zPhase l y)).re else 0)) =
                    ∑ x : X l, ∑ y : X l, (zPhase l x * star (zPhase l y)).re := by
                  simp_rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro x _
                  apply Finset.sum_congr rfl; intro y _
                  by_cases h : x = y <;> simp [h]
                linarith
          _ = -(V l : ℝ) * (Nat.choose (V l - 2) s : ℝ) := by ring
      rw [hcross]
      have hchA : (Nat.choose (V l - 2) s : ℝ) * (V l : ℝ) * ((V l : ℝ) - 1) =
          (Nat.choose (V l) (s + 2) : ℝ) * ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
        have h1 : Nat.choose (V l) (s + 2) * (s + 2) = V l * Nat.choose (V l - 1) (s + 1) := by
          have := Nat.add_one_mul_choose_eq (V l - 1) (s + 1)
          rw [show V l - 1 + 1 = V l by omega] at this; linarith
        have h2 : Nat.choose (V l - 1) (s + 1) * (s + 1) = (V l - 1) * Nat.choose (V l - 2) s := by
          have := Nat.add_one_mul_choose_eq (V l - 2) s
          rw [show V l - 2 + 1 = V l - 1 by omega] at this; linarith
        have hn : Nat.choose (V l - 2) s * V l * (V l - 1) =
            Nat.choose (V l) (s + 2) * (s + 2) * (s + 1) := by nlinarith
        have hr := congr_arg (Nat.cast (R := ℝ)) hn
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ V l)] at hr
        simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hr ⊢; linarith
      have hchB : (Nat.choose (V l) (s + 2) : ℝ) * ((V l : ℝ) - (s + 2 : ℕ)) =
          (Nat.choose (V l) (s + 3) : ℝ) * ((s + 3 : ℕ) : ℝ) := by
        have h1 := Nat.choose_succ_right_eq (V l) (s + 2)
        have hr := congr_arg (Nat.cast (R := ℝ)) h1
        rw [show s + 2 + 1 = s + 3 by omega] at hr
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : s + 2 ≤ V l)] at hr
        simp only [Nat.cast_add, Nat.cast_ofNat] at hr ⊢; linarith
      field_simp
      have hgoal : ((Nat.choose (V l) (s + 2) : ℝ) * ((s + 2 : ℕ) : ℝ) + -(V l : ℝ) * (Nat.choose (V l - 2) s : ℝ)) * ((V l : ℝ) - 1) =
          ((s + 3 : ℕ) : ℝ) * ((s + 2 : ℕ) : ℝ) * (Nat.choose (V l) (s + 3) : ℝ) := by
        calc _ = (Nat.choose (V l) (s + 2) : ℝ) * ((s + 2 : ℕ) : ℝ) * ((V l : ℝ) - 1) -
                (Nat.choose (V l - 2) s : ℝ) * (V l : ℝ) * ((V l : ℝ) - 1) := by ring
          _ = (Nat.choose (V l) (s + 2) : ℝ) * ((s + 2 : ℕ) : ℝ) * ((V l : ℝ) - 1) -
                (Nat.choose (V l) (s + 2) : ℝ) * ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by rw [hchA]
          _ = ((s + 2 : ℕ) : ℝ) * ((Nat.choose (V l) (s + 2) : ℝ) * ((V l : ℝ) - (s + 2 : ℕ))) := by push_cast; ring
          _ = ((s + 2 : ℕ) : ℝ) * ((Nat.choose (V l) (s + 3) : ℝ) * ((s + 3 : ℕ) : ℝ)) := by rw [hchB]
          _ = ((s + 3 : ℕ) : ℝ) * ((s + 2 : ℕ) : ℝ) * (Nat.choose (V l) (s + 3) : ℝ) := by ring
      push_cast at hgoal ⊢; linarith

private lemma kBasis_inner_eq (l p : ℕ) (i j : Fin (kDim l p)) :
    inner ℝ (kBasis l p i).1 (kBasis l p j).1 = if i = j then 1 else 0 := by
  change inner ℝ (kBasis l p i) (kBasis l p j) = if i = j then 1 else 0
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, (kBasis l p).orthonormal.1 i, one_pow]
  · rw [if_neg hij]; exact (kBasis l p).orthonormal.2 hij

private lemma rayleigh_proj_lower {l q : ℕ} (hp2 : 2 * (q + 1) ≤ V l) (w : HSec l (q + 1) → ℝ) :
    E₀ l (q + 1) * (dotProduct w w - dotProduct (Sp l q w) (Sp l q w) / ((V l : ℝ) - 2 * q)) ≤
      dotProduct w (HMat l (q + 1) *ᵥ w) := by
  set wE : Vec l (q + 1) := toEuc l (q + 1) w
  set wK_sub : KEuc l (q + 1) := ∑ i : Fin (kDim l (q + 1)), inner ℝ (kBasis l (q + 1) i).1 wE • kBasis l (q + 1) i
  set wK : Vec l (q + 1) := wK_sub.1
  set wP : Vec l (q + 1) := wE - wK
  have hwK_mem : wK.ofLp ∈ KSub l (q + 1) := by
    rcases wK_sub.2 with ⟨u, hu, heq⟩
    have hu_eq : wK.ofLp = u := congr_arg WithLp.ofLp heq.symm
    rwa [hu_eq]
  have horth_basis : ∀ j : Fin (kDim l (q + 1)), inner ℝ (kBasis l (q + 1) j).1 wP = 0 := by
    intro j
    have hinner_wK : inner ℝ (kBasis l (q + 1) j).1 wK = inner ℝ (kBasis l (q + 1) j).1 wE := by
      have hwK_eq : wK = ∑ i : Fin (kDim l (q + 1)), inner ℝ (kBasis l (q + 1) i).1 wE • (kBasis l (q + 1) i).1 := by
        have hcoe := Submodule.coe_sum (KEuc l (q + 1)) (fun i : Fin (kDim l (q + 1)) =>
          inner ℝ (kBasis l (q + 1) i).1 wE • kBasis l (q + 1) i) Finset.univ
        simpa only [Submodule.coe_smul] using hcoe
      rw [hwK_eq, inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_right, kBasis_inner_eq, if_pos rfl, mul_one]
      · intro i _ hij
        rw [real_inner_smul_right, kBasis_inner_eq, if_neg hij.symm, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [show wP = wE - wK from rfl, inner_sub_right, hinner_wK, sub_self]
  have hwP_orth : wP ∈ (KEuc l (q + 1))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu_exp : (⟨u, hu⟩ : KEuc l (q + 1)) =
        ∑ j : Fin (kDim l (q + 1)), inner ℝ (kBasis l (q + 1) j) ⟨u, hu⟩ • kBasis l (q + 1) j :=
      ((kBasis l (q + 1)).sum_repr' ⟨u, hu⟩).symm
    have hu_val : u = ∑ j : Fin (kDim l (q + 1)), inner ℝ (kBasis l (q + 1) j) ⟨u, hu⟩ • (kBasis l (q + 1) j).1 := by
      have := congr_arg Subtype.val hu_exp
      simpa using this
    rw [hu_val, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left, horth_basis j, mul_zero]
  have hrange_eq : (KEuc l (q + 1))ᗮ = (LinearMap.range (Sm l q)).map (toEuc l (q + 1)).toLinearMap := by
    have hsub : (LinearMap.range (Sm l q)).map (toEuc l (q + 1)).toLinearMap ≤ (KEuc l (q + 1))ᗮ := by
      rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨u, hu, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change dotProduct (Sm l q φ) u = 0
      rw [dotProduct_comm, ← Sp_Sm_adjoint, show Sp l q u = 0 from hu, zero_dotProduct]
    refine (Submodule.eq_of_le_of_finrank_eq hsub ?_).symm
    have hd1 : Module.finrank ℝ ((LinearMap.range (Sm l q)).map (toEuc l (q + 1)).toLinearMap) =
        Nat.choose (V l) q := by
      rw [(Submodule.equivMapOfInjective (toEuc l (q + 1)).toLinearMap (toEuc l (q + 1)).injective _).symm.finrank_eq,
        LinearMap.finrank_range_of_inj (Sm_injective hp2), Module.finrank_fintype_fun_eq_card, card_HSec]
    have hd2 := Submodule.finrank_add_finrank_orthogonal (KEuc l (q + 1))
    have hd3 : Module.finrank ℝ (KEuc l (q + 1)) = Nat.choose (V l) (q + 1) - Nat.choose (V l) q :=
      kDim_eq_choose hp2
    have hd4 : Module.finrank ℝ (Vec l (q + 1)) = Nat.choose (V l) (q + 1) := by
      rw [finrank_euclideanSpace, card_HSec]
    have hle : Nat.choose (V l) q ≤ Nat.choose (V l) (q + 1) := by
      have := card_HSec_lt_succ hp2; rw [card_HSec, card_HSec] at this; omega
    omega
  have hwP_range : wP.ofLp ∈ LinearMap.range (Sm l q) := by
    rw [hrange_eq] at hwP_orth
    rcases hwP_orth with ⟨u, hu, heq⟩
    have hu_eq : wP.ofLp = u := congr_arg WithLp.ofLp heq.symm
    rwa [hu_eq]
  have hw_decomp : w = wK.ofLp + wP.ofLp := by
    ext A; simp [wP, wE]
  have hSp_diff : Sp l q (w - wP.ofLp) = 0 := by
    have : w - wP.ofLp = wK.ofLp := by rw [hw_decomp, add_sub_cancel_right]
    rw [this]; exact hwK_mem
  have hP_le : ((V l : ℝ) - 2 * q) * dotProduct wP.ofLp wP.ofLp ≤ dotProduct (Sp l q w) (Sp l q w) :=
    norm_sq_proj_perp_le hp2 w wP.ofLp hwP_range hSp_diff
  have hcpos : (0 : ℝ) < (V l : ℝ) - 2 * q := by
    have : (2 * q : ℝ) < V l := by exact_mod_cast (by omega : 2 * q < V l)
    linarith
  have hpyth : dotProduct w w = dotProduct wK.ofLp wK.ofLp + dotProduct wP.ofLp wP.ofLp := by
    rw [hw_decomp, add_dotProduct, dotProduct_add, dotProduct_add]
    have ho : dotProduct wK.ofLp wP.ofLp = 0 := by
      have h0 := (Submodule.mem_orthogonal (KEuc l (q + 1)) wP).mp hwP_orth wK wK_sub.2
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      exact (dotProduct_comm wK.ofLp wP.ofLp).trans h0
    rw [ho, dotProduct_comm wP.ofLp wK.ofLp, ho]; ring
  have hH_pyth : dotProduct w (HMat l (q + 1) *ᵥ w) =
      dotProduct wK.ofLp (HMat l (q + 1) *ᵥ wK.ofLp) + dotProduct wP.ofLp (HMat l (q + 1) *ᵥ wP.ofLp) := by
    rw [hw_decomp, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have hHK : HMat l (q + 1) *ᵥ wK.ofLp ∈ KSub l (q + 1) := KSub_HMat_invariant l (q + 1) wK.ofLp hwK_mem
    have ho1 : dotProduct (HMat l (q + 1) *ᵥ wK.ofLp) wP.ofLp = 0 := by
      have h0 := (Submodule.mem_orthogonal (KEuc l (q + 1)) wP).mp hwP_orth (toEuc l (q + 1) (HMat l (q + 1) *ᵥ wK.ofLp)) ⟨_, hHK, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      exact (dotProduct_comm _ wP.ofLp).trans h0
    have ho2 : dotProduct wK.ofLp (HMat l (q + 1) *ᵥ wP.ofLp) = 0 := by
      have hsym := HEuc_isSymmetric l (q + 1) wK wP
      have h1 : dotProduct wK.ofLp (HMat l (q + 1) *ᵥ wP.ofLp) = dotProduct (HMat l (q + 1) *ᵥ wK.ofLp) wP.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hsym
        rw [dotProduct_comm wK.ofLp _, dotProduct_comm (HMat l (q + 1) *ᵥ wK.ofLp) _]
        exact hsym.symm
      rw [h1, ho1]
    rw [dotProduct_comm wP.ofLp _, ho1, ho2]; ring
  have hE0_K : E₀ l (q + 1) * dotProduct wK.ofLp wK.ofLp ≤ dotProduct wK.ofLp (HMat l (q + 1) *ᵥ wK.ofLp) := by
    by_cases h0 : wK.ofLp = 0
    · rw [h0]; simp
    · exact E₀_le_rayleigh hp2 wK.ofLp hwK_mem h0
  have hE0_nn : 0 ≤ E₀ l (q + 1) := by
    rcases exists_kEval_eq_E₀ (kDim_pos hp2) with ⟨i, hi⟩
    rw [← hi]; exact kEval_nonneg l (q + 1) i
  have hP_div : dotProduct wP.ofLp wP.ofLp ≤ dotProduct (Sp l q w) (Sp l q w) / ((V l : ℝ) - 2 * q) := by
    rw [le_div_iff₀ hcpos]; linarith
  calc E₀ l (q + 1) * (dotProduct w w - dotProduct (Sp l q w) (Sp l q w) / ((V l : ℝ) - 2 * q))
      ≤ E₀ l (q + 1) * dotProduct wK.ofLp wK.ofLp := by
          apply mul_le_mul_of_nonneg_left _ hE0_nn; linarith
    _ ≤ dotProduct wK.ofLp (HMat l (q + 1) *ᵥ wK.ofLp) := hE0_K
    _ ≤ dotProduct w (HMat l (q + 1) *ᵥ w) := by
          rw [hH_pyth]; linarith [quad_HMat_nonneg wP.ofLp]

private lemma binom_identity_small (n q : ℕ) (hV : 2 ≤ n) (hq : q + 1 ≤ n) :
    (Nat.choose (n - 2) q : ℝ) * (n : ℝ) * ((n : ℝ) - 1) =
      (Nat.choose n (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) * ((n : ℝ) - (q + 1)) := by
  have h1 : Nat.choose n (q + 1) * (q + 1) = n * Nat.choose (n - 1) q := by
    have h := Nat.add_one_mul_choose_eq (n - 1) q
    rw [show n - 1 + 1 = n by omega] at h
    exact h.symm
  have h2 : Nat.choose (n - 1) q * (n - 1 - q) = Nat.choose (n - 2) q * (n - 1) := by
    have hch1 : Nat.choose (n - 1) (q + 1) * (q + 1) = Nat.choose (n - 1) q * (n - 1 - q) :=
      Nat.choose_succ_right_eq (n - 1) q
    have hch2 := Nat.add_one_mul_choose_eq (n - 2) q
    rw [show n - 2 + 1 = n - 1 by omega] at hch2
    exact hch1.symm.trans (hch2.symm.trans (mul_comm _ _))
  have h1r : (Nat.choose n (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) = (n : ℝ) * (Nat.choose (n - 1) q : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, h1]
  have h2r : (Nat.choose (n - 1) q : ℝ) * ((n : ℝ) - (q + 1)) =
      (Nat.choose (n - 2) q : ℝ) * ((n : ℝ) - 1) := by
    have hsub1 : ((n - 1 - q : ℕ) : ℝ) = (n : ℝ) - (q + 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hr := congr_arg (Nat.cast (R := ℝ)) h2
    rw [Nat.cast_mul, Nat.cast_mul, hsub1, hsub2] at hr
    exact hr
  calc (Nat.choose (n - 2) q : ℝ) * (n : ℝ) * ((n : ℝ) - 1)
      = (n : ℝ) * ((Nat.choose (n - 2) q : ℝ) * ((n : ℝ) - 1)) := by ring
    _ = (n : ℝ) * ((Nat.choose (n - 1) q : ℝ) * ((n : ℝ) - (q + 1))) := by rw [h2r]
    _ = ((n : ℝ) * (Nat.choose (n - 1) q : ℝ)) * ((n : ℝ) - (q + 1)) := by ring
    _ = (Nat.choose n (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) * ((n : ℝ) - (q + 1)) := by rw [h1r]

private lemma trialPsi_energy_eq (l q : ℕ) :
    (1 / 4 : ℝ) * ∑ e : E l, ∑ A : HSec l (q + 1),
      ‖trialPsi l (q + 1) (permAction (Equiv.swap e.1 (tip e)) A) - trialPsi l (q + 1) A‖ ^ 2 =
      gap l * (V l : ℝ) * (Nat.choose (V l - 2) q : ℝ) := by
  let ψ := trialPsi l (q + 1)
  have hdiff : ∀ e : E l, ∀ A : HSec l (q + 1),
      ‖ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A‖ ^ 2 =
        if (e.1 ∈ A.1 ∧ tip e ∉ A.1) ∨ (e.1 ∉ A.1 ∧ tip e ∈ A.1) then
          ‖zPhase l (tip e) - zPhase l e.1‖ ^ 2 else 0 := by
    intro e A
    set x := e.1; set y := tip e
    by_cases h1 : x ∈ A.1 ∧ y ∉ A.1
    · rw [if_pos (Or.inl h1)]
      have hswap : (permAction (Equiv.swap x y) A).1 = insert y (A.1.erase x) := by
        ext z; rw [permAction_val]; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨w, hw, rfl⟩
          by_cases hwx : w = x
          · subst hwx; exact Or.inl (Equiv.swap_apply_left x y)
          · have hwy : w ≠ y := fun h => h1.2 (h ▸ hw)
            exact Or.inr ⟨by rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]; exact hwx,
              by rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]; exact hw⟩
        · rintro (rfl | ⟨hzx, hzA⟩)
          · exact ⟨x, h1.1, Equiv.swap_apply_left x y⟩
          · exact ⟨z, hzA, Equiv.swap_apply_of_ne_of_ne hzx (fun h => h1.2 (h ▸ hzA))⟩
      have hprod1 : ψ (permAction (Equiv.swap x y) A) = zPhase l y * ∏ z ∈ A.1.erase x, zPhase l z := by
        unfold ψ trialPsi; rw [hswap, Finset.prod_insert (fun h => h1.2 (Finset.mem_of_mem_erase h))]
      have hprod2 : ψ A = zPhase l x * ∏ z ∈ A.1.erase x, zPhase l z := by
        unfold ψ trialPsi; exact (Finset.mul_prod_erase A.1 (zPhase l) h1.1).symm
      rw [hprod1, hprod2, ← sub_mul, norm_mul, norm_prod,
        Finset.prod_eq_one (fun z _ => norm_zPhase l z), mul_one]
    · by_cases h2 : x ∉ A.1 ∧ y ∈ A.1
      · rw [if_pos (Or.inr h2)]
        have hswap : (permAction (Equiv.swap x y) A).1 = insert x (A.1.erase y) := by
          ext z; rw [permAction_val]; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨w, hw, rfl⟩
            by_cases hwy : w = y
            · subst hwy; exact Or.inl (Equiv.swap_apply_right x y)
            · have hwx : w ≠ x := fun h => h2.1 (h ▸ hw)
              exact Or.inr ⟨by rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]; exact hwy,
                by rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]; exact hw⟩
          · rintro (rfl | ⟨hzy, hzA⟩)
            · exact ⟨y, h2.2, Equiv.swap_apply_right x y⟩
            · exact ⟨z, hzA, Equiv.swap_apply_of_ne_of_ne (fun h => h2.1 (h ▸ hzA)) hzy⟩
        have hprod1 : ψ (permAction (Equiv.swap x y) A) = zPhase l x * ∏ z ∈ A.1.erase y, zPhase l z := by
          unfold ψ trialPsi; rw [hswap, Finset.prod_insert (fun h => h2.1 (Finset.mem_of_mem_erase h))]
        have hprod2 : ψ A = zPhase l y * ∏ z ∈ A.1.erase y, zPhase l z := by
          unfold ψ trialPsi; exact (Finset.mul_prod_erase A.1 (zPhase l) h2.2).symm
        rw [hprod1, hprod2, ← sub_mul, norm_mul, norm_prod,
          Finset.prod_eq_one (fun z _ => norm_zPhase l z), mul_one, norm_sub_rev]
      · have hno : ¬((x ∈ A.1 ∧ y ∉ A.1) ∨ (x ∉ A.1 ∧ y ∈ A.1)) := by tauto
        simp only [hno, ↓reduceIte]
        have hfix : permAction (Equiv.swap x y) A = A := by
          apply Subtype.ext; ext z; rw [permAction_val]; simp only [Finset.mem_image]
          constructor
          · rintro ⟨w, hw, rfl⟩
            by_cases hwx : w = x
            · subst hwx; simp only [Equiv.swap_apply_left]; tauto
            · by_cases hwy : w = y
              · subst hwy; simp only [Equiv.swap_apply_right]; tauto
              · rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
          · intro hz; refine ⟨Equiv.swap x y z, ?_, by simp⟩
            by_cases hzx : z = x
            · subst hzx; simp only [Equiv.swap_apply_left]; tauto
            · by_cases hzy : z = y
              · subst hzy; simp only [Equiv.swap_apply_right]; tauto
              · rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy]
        rw [hfix, sub_self, norm_zero, zero_pow two_ne_zero]
  have hinner : ∀ e : E l,
      ∑ A : HSec l (q + 1), ‖ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A‖ ^ 2 =
        2 * (Nat.choose (V l - 2) q : ℝ) * ‖zPhase l (tip e) - zPhase l e.1‖ ^ 2 := by
    intro e
    simp_rw [hdiff e]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hdisj : Disjoint
        (Finset.univ.filter (fun A : HSec l (q + 1) => e.1 ∈ A.1 ∧ tip e ∉ A.1))
        (Finset.univ.filter (fun A : HSec l (q + 1) => e.1 ∉ A.1 ∧ tip e ∈ A.1)) := by
      rw [Finset.disjoint_filter]; intro A _ h1 h2; exact h2.1 h1.1
    have hunion : Finset.univ.filter (fun A : HSec l (q + 1) => (e.1 ∈ A.1 ∧ tip e ∉ A.1) ∨ (e.1 ∉ A.1 ∧ tip e ∈ A.1)) =
        Finset.univ.filter (fun A : HSec l (q + 1) => e.1 ∈ A.1 ∧ tip e ∉ A.1) ∪
        Finset.univ.filter (fun A : HSec l (q + 1) => e.1 ∉ A.1 ∧ tip e ∈ A.1) := by
      ext A; simp
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      card_HSec_containing_pair e.1 (tip e) (tip_ne e).symm (Nat.succ_pos q)]
    have hswap_card : (Finset.univ.filter (fun A : HSec l (q + 1) => e.1 ∉ A.1 ∧ tip e ∈ A.1)).card =
        (Finset.univ.filter (fun A : HSec l (q + 1) => tip e ∈ A.1 ∧ e.1 ∉ A.1)).card :=
      Finset.card_bij (fun A _ => A)
        (fun A hA => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢; exact hA.symm)
        (fun _ _ _ _ h => h)
        (fun A hA => ⟨A, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢; exact hA.symm, rfl⟩)
    rw [hswap_card, card_HSec_containing_pair (tip e) e.1 (tip_ne e) (Nat.succ_pos q)]
    push_cast; ring
  have hsum_eq : ∑ e : E l, ∑ A : HSec l (q + 1), ‖ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A‖ ^ 2 =
      ∑ e : E l, 2 * (Nat.choose (V l - 2) q : ℝ) * (if e.2 = 0 then 2 * gap l else 0) :=
    Finset.sum_congr rfl fun e _ => by rw [hinner e, norm_zPhase_tip_sub]
  rw [hsum_eq]
  have hsumE : ∑ e : E l, (if e.2 = 0 then 2 * gap l else 0) = (V l : ℝ) * (2 * gap l) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_X]
  calc (1 / 4 : ℝ) * ∑ e : E l, 2 * (Nat.choose (V l - 2) q : ℝ) * (if e.2 = 0 then 2 * gap l else 0)
      = (1 / 4 : ℝ) * (2 * (Nat.choose (V l - 2) q : ℝ) * ∑ e : E l, (if e.2 = 0 then 2 * gap l else 0)) := by
          rw [← Finset.mul_sum]
    _ = gap l * (V l : ℝ) * (Nat.choose (V l - 2) q : ℝ) := by rw [hsumE]; ring
-- Compute ‖Sp ψ‖^2 = q * (V - q) * C(V, q) / (V - 1) = (q+1)*q / (V-1) * C(V, q+1)

private lemma E₀_upper_small_alg (e g C v q : ℝ) (hv : 0 < v) (hvm1 : 0 < v - 1)
    (hC : 0 < C) (hq : 2 * (q + 1) ≤ v) (hcomb : e * (C - (q + 1) * q / (v - 1) * C / (v - 2 * q)) ≤
      g * (q + 1) * (1 - (q + 1) / v) * (v / (v - 1)) * C) :
    e * (1 - ((q + 1) * ((q + 1) - 1)) / ((v - 1) * (v - 2 * (q + 1) + 2))) ≤
      g * (q + 1) * (1 - (q + 1) / v) * (v / (v - 1)) := by
  have hd1 : v - 1 ≠ 0 := hvm1.ne'
  have hd2 : v - 2 * q ≠ 0 := by linarith
  have hLHS : e * (C - (q + 1) * q / (v - 1) * C / (v - 2 * q)) =
      e * (1 - ((q + 1) * ((q + 1) - 1)) / ((v - 1) * (v - 2 * (q + 1) + 2))) * C := by
    have : v - 2 * (q + 1) + 2 = v - 2 * q := by ring
    rw [this]; field_simp [hd1, hd2]; ring
  rw [hLHS] at hcomb
  exact le_of_mul_le_mul_right hcomb hC

lemma E₀_upper_small {l p : ℕ} (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l) :
    E₀ l p * (1 - ((p : ℝ) * (p - 1)) / (((V l : ℝ) - 1) * ((V l : ℝ) - 2 * p + 2))) ≤
      gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((V l : ℝ) / ((V l : ℝ) - 1)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨q, rfl⟩
  let ψ : HSec l (q + 1) → ℂ := trialPsi l (q + 1)
  have hnorm : ∑ A : HSec l (q + 1), ‖ψ A‖ ^ 2 = (Nat.choose (V l) (q + 1) : ℝ) :=
    sum_norm_sq_trialPsi l (q + 1)
  have hV_ge : 27 ≤ V l := V_ge_27 l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVm1 : (0 : ℝ) < (V l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (V l : ℝ) := by exact_mod_cast (by omega : 2 ≤ V l)
    linarith
  have hch_pos : (0 : ℝ) < (Nat.choose (V l) (q + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hE : (1 / 4 : ℝ) * ∑ e : E l, ∑ A : HSec l (q + 1),
      ‖ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A‖ ^ 2 =
      gap l * (V l : ℝ) * (Nat.choose (V l - 2) q : ℝ) :=
    trialPsi_energy_eq l q
  let SpC := trialSpC l q
  have hSp_norm : ∑ B : HSec l q, ‖SpC B‖ ^ 2 =
      ((q + 1 : ℕ) : ℝ) * (q : ℝ) / ((V l : ℝ) - 1) * (Nat.choose (V l) (q + 1) : ℝ) :=
    trialPsi_Sp_norm_sq hp2
  let vr : HSec l (q + 1) → ℝ := fun A => (ψ A).re
  let vi : HSec l (q + 1) → ℝ := fun A => (ψ A).im
  have hr := rayleigh_proj_lower hp2 vr
  have hi := rayleigh_proj_lower hp2 vi
  have hnorm_sum : dotProduct vr vr + dotProduct vi vi = (Nat.choose (V l) (q + 1) : ℝ) := by
    rw [← hnorm]; simp only [dotProduct, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro A _
    have hns := Complex.normSq_eq_norm_sq (ψ A)
    rw [Complex.normSq_apply] at hns
    dsimp only [vr, vi]; rw [← hns]
  have hSp_sum : dotProduct (Sp l q vr) (Sp l q vr) + dotProduct (Sp l q vi) (Sp l q vi) =
      ∑ B : HSec l q, ‖SpC B‖ ^ 2 := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro B _
    have hns := Complex.normSq_eq_norm_sq (SpC B)
    rw [Complex.normSq_apply] at hns
    have hre : Sp l q vr B = (SpC B).re := by
      change ∑ x : {x : X l // x ∉ B.1}, (ψ _).re = (∑ x : {x : X l // x ∉ B.1}, ψ _).re
      exact (Complex.re_sum _ _).symm
    have him : Sp l q vi B = (SpC B).im := by
      change ∑ x : {x : X l // x ∉ B.1}, (ψ _).im = (∑ x : {x : X l // x ∉ B.1}, ψ _).im
      exact (Complex.im_sum _ _).symm
    rw [hre, him, ← hns]
  have hE_sum : dotProduct vr (HMat l (q + 1) *ᵥ vr) + dotProduct vi (HMat l (q + 1) *ᵥ vi) =
      gap l * (V l : ℝ) * (Nat.choose (V l - 2) q : ℝ) := by
    rw [← hE, quad_HMat vr, quad_HMat vi, ← mul_add, ← Finset.sum_add_distrib]
    apply congrArg ((1 / 4 : ℝ) * ·); apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro A _
    have hns := Complex.normSq_eq_norm_sq (ψ (permAction (Equiv.swap e.1 (tip e)) A) - ψ A)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hns
    dsimp only [vr, vi]; rw [← hns, sq, sq]
  have hcomb : E₀ l (q + 1) * ((Nat.choose (V l) (q + 1) : ℝ) -
      (∑ B : HSec l q, ‖SpC B‖ ^ 2) / ((V l : ℝ) - 2 * q)) ≤
      gap l * (V l : ℝ) * (Nat.choose (V l - 2) q : ℝ) := by
    have hfac : E₀ l (q + 1) * (dotProduct vr vr + dotProduct vi vi -
        (dotProduct (Sp l q vr) (Sp l q vr) + dotProduct (Sp l q vi) (Sp l q vi)) / ((V l : ℝ) - 2 * q)) =
        E₀ l (q + 1) * (dotProduct vr vr - dotProduct (Sp l q vr) (Sp l q vr) / ((V l : ℝ) - 2 * q)) +
        E₀ l (q + 1) * (dotProduct vi vi - dotProduct (Sp l q vi) (Sp l q vi) / ((V l : ℝ) - 2 * q)) := by ring
    rw [← hnorm_sum, ← hSp_sum, ← hE_sum, hfac]
    exact by linarith only [hr, hi]
  rw [hSp_norm] at hcomb
  have hbinom := binom_identity_small (V l) q (by omega) (by omega)
  have hRHS_eq : gap l * (V l : ℝ) * (Nat.choose (V l - 2) q : ℝ) =
      gap l * ((q + 1 : ℕ) : ℝ) * (1 - ((q + 1 : ℕ) : ℝ) / V l) * ((V l : ℝ) / ((V l : ℝ) - 1)) *
        (Nat.choose (V l) (q + 1) : ℝ) := by
    have hVne : (V l : ℝ) ≠ 0 := hVpos.ne'
    have hVm1ne : (V l : ℝ) - 1 ≠ 0 := hVm1.ne'
    field_simp [hVne, hVm1ne]
    simp only [Nat.cast_add, Nat.cast_one] at hbinom ⊢
    linear_combination gap l * hbinom
  rw [hRHS_eq] at hcomb
  simp only [Nat.cast_add, Nat.cast_one] at hcomb ⊢
  convert E₀_upper_small_alg (E₀ l (q + 1)) (gap l) (Nat.choose (V l) (q + 1) : ℝ) (V l : ℝ) (q : ℝ)
    hVpos hVm1 hch_pos (by exact_mod_cast hp2) hcomb using 2
  · simp [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  · simp [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]

end FerroSpinGap
