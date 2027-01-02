import Mathlib


/- The sector framework here is adapted from the local FerroSpinGapUniformSectors.Core proof. -/
open scoped BigOperators Real ComplexConjugate Matrix

namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-- A graph with three outgoing bonds at each site. An unused bond is a loop. -/
structure Board where
  site : Type
  finite : Fintype site
  dec : DecidableEq site
  size : ℕ
  count : @Fintype.card site finite = size
  neighbor : site × Fin 3 → site

instance (G : Board) : Fintype G.site := G.finite
instance (G : Board) : DecidableEq G.site := G.dec

abbrev X (l : Board) := l.site
abbrev E (l : Board) := X l × Fin 3
abbrev V (l : Board) := l.size
def tip {l : Board} (e : E l) : X l := l.neighbor e

def torus (l : ℕ) : Board where
  site := Fin 3 → ZMod (l + 3)
  finite := inferInstance
  dec := inferInstance
  size := (l + 3) ^ 3
  count := by simp [ZMod.card]
  neighbor e i := e.1 i + if i = e.2 then 1 else 0

def R (l : ℕ) : ℝ := (l : ℝ) + 3
lemma R_ge_three (l : ℕ) : 3 ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
lemma R_pos (l : ℕ) : 0 < R l := by linarith [R_ge_three l]

lemma V_eq_R_pow (l : ℕ) : (V (torus l) : ℝ) = R l ^ 3 := by
  change (((l + 3) ^ 3 : ℕ) : ℝ) = _
  push_cast
  rfl

lemma card_X (l : Board) : Fintype.card (X l) = V l := l.count
lemma card_E (l : Board) : Fintype.card (E l) = 3 * V l := by
  rw [Fintype.card_prod, card_X, Fintype.card_fin, mul_comm]

def net {l : Board} {n : ℕ} (e : Fin n → E l) : Equiv.Perm (X l) :=
  (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1

def fix {l : Board} (p : ℕ) (σ : Equiv.Perm (X l)) : ℝ :=
  (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card : ℝ)

noncomputable def tot (l : Board) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → E l, f (net e))

noncomputable def bg (l : Board) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  Real.exp (-3 * (V l : ℝ) * t / 2) * tot l t f

noncomputable def W (l : Board) (t : ℝ) (p : ℕ) : ℝ :=
  bg l t (fix p) - (if p = 0 then 0 else bg l t (fix (p - 1)))

/-! ### Sector spaces and Heisenberg Hamiltonian -/

abbrev HSec (l : Board) (p : ℕ) := {A : Finset (X l) // A.card = p}
abbrev Vec (l : Board) (p : ℕ) := EuclideanSpace ℝ (HSec l p)

lemma card_HSec (l : Board) (p : ℕ) : Fintype.card (HSec l p) = Nat.choose (V l) p := by
  rw [show Fintype.card (HSec l p) = (Finset.univ.powersetCard p).card by
    refine Fintype.card_of_subtype (Finset.univ.powersetCard p) ?_
    intro A; simp [Finset.mem_powersetCard]]
  rw [Finset.card_powersetCard, Finset.card_univ, card_X]

lemma card_HSec_pos {l : Board} {p : ℕ} (hp : p ≤ V l) : 0 < Fintype.card (HSec l p) := by
  rw [card_HSec]; exact Nat.choose_pos hp

lemma card_HSec_lt_succ {l : Board} {p : ℕ} (hp : 2 * (p + 1) ≤ V l) :
    Fintype.card (HSec l p) < Fintype.card (HSec l (p + 1)) := by
  rw [card_HSec, card_HSec]
  have h1 : Nat.choose (V l) (p + 1) * (p + 1) = Nat.choose (V l) p * (V l - p) :=
    Nat.choose_succ_right_eq (V l) p
  have hpos : 0 < Nat.choose (V l) p := Nat.choose_pos (by omega)
  have hlt : p + 1 < V l - p := by omega
  nlinarith

def permAction {l : Board} {p : ℕ} (σ : Equiv.Perm (X l)) : HSec l p ≃ HSec l p where
  toFun A := ⟨A.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, A.2]⟩
  invFun A := ⟨A.1.image σ.symm, by rw [Finset.card_image_of_injective _ σ.symm.injective, A.2]⟩
  left_inv A := by ext x; simp [Finset.mem_image]
  right_inv A := by ext x; simp [Finset.mem_image]

@[simp] lemma permAction_val {l : Board} {p : ℕ} (σ : Equiv.Perm (X l)) (A : HSec l p) :
    (permAction σ A).1 = A.1.image σ := rfl

lemma permAction_one {l : Board} {p : ℕ} : permAction (l := l) (p := p) 1 = Equiv.refl _ := by
  ext A x; simp [permAction]

lemma permAction_trans {l : Board} {p : ℕ} (σ τ : Equiv.Perm (X l)) (A : HSec l p) :
    permAction (σ.trans τ) A = permAction τ (permAction σ A) := by
  ext x; simp [permAction, Finset.mem_image]

lemma permAction_swap_invol {l : Board} {p : ℕ} (x y : X l) (A : HSec l p) :
    permAction (Equiv.swap x y) (permAction (Equiv.swap x y) A) = A := by
  ext z; simp [permAction, Finset.mem_image]

noncomputable def permMat {l : Board} {p : ℕ} (σ : Equiv.Perm (X l)) : Matrix (HSec l p) (HSec l p) ℝ :=
  fun A B => if permAction σ B = A then 1 else 0

lemma permMat_one {l : Board} {p : ℕ} : permMat (l := l) (p := p) 1 = 1 := by
  ext A B; simp [permMat, permAction_one, Matrix.one_apply, eq_comm]

lemma permMat_mul {l : Board} {p : ℕ} (σ τ : Equiv.Perm (X l)) :
    permMat (l := l) (p := p) τ * permMat σ = permMat (σ.trans τ) := by
  ext A B
  simp only [Matrix.mul_apply, permMat, permAction_trans]
  rw [Finset.sum_eq_single (permAction σ B)]
  · simp
  · intro C _ hC; simp [Ne.symm hC]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permMat_mulVec {l : Board} {p : ℕ} (σ : Equiv.Perm (X l)) (ψ : HSec l p → ℝ) (A : HSec l p) :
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

lemma permMat_swap_mulVec {l : Board} {p : ℕ} (x y : X l) (ψ : HSec l p → ℝ) (A : HSec l p) :
    (permMat (Equiv.swap x y) *ᵥ ψ) A = ψ (permAction (Equiv.swap x y) A) := by
  rw [permMat_mulVec, Equiv.symm_swap]

lemma permMat_swap_isHermitian {l : Board} {p : ℕ} (x y : X l) :
    (permMat (l := l) (p := p) (Equiv.swap x y)).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, star_trivial, permMat]
  have hiff : permAction (Equiv.swap x y) A = B ↔ permAction (Equiv.swap x y) B = A := by
    constructor <;> intro h <;> rw [← h, permAction_swap_invol]
  by_cases h : permAction (Equiv.swap x y) B = A
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

lemma trace_permMat {l : Board} {p : ℕ} (σ : Equiv.Perm (X l)) :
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

noncomputable def sumP (l : Board) (p : ℕ) : Matrix (HSec l p) (HSec l p) ℝ :=
  ∑ e : E l, permMat (Equiv.swap e.1 (tip e))

noncomputable def HMat (l : Board) (p : ℕ) : Matrix (HSec l p) (HSec l p) ℝ :=
  (1 / 2 : ℝ) • ((3 * (V l : ℝ)) • (1 : Matrix (HSec l p) (HSec l p) ℝ) - sumP l p)

lemma HMat_eq_sum (l : Board) (p : ℕ) :
    HMat l p = (1 / 2 : ℝ) • ∑ e : E l, ((1 : Matrix (HSec l p) (HSec l p) ℝ) - permMat (Equiv.swap e.1 (tip e))) := by
  unfold HMat sumP
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_E]
  ext A B
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

lemma HMat_isHermitian (l : Board) (p : ℕ) : (HMat l p).IsHermitian := by
  rw [HMat_eq_sum, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (permMat_swap_isHermitian e.1 (tip e)).eq]

lemma sumP_pow (l : Board) (p n : ℕ) :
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

lemma bg_fix_eq_sum_exp_of_eigenbasis {l : Board} {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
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

lemma quad_HMat {l : Board} {p : ℕ} (ψ : HSec l p → ℝ) :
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

lemma quad_HMat_nonneg {l : Board} {p : ℕ} (ψ : HSec l p → ℝ) :
    0 ≤ dotProduct ψ (HMat l p *ᵥ ψ) := by
  rw [quad_HMat]
  positivity

/-! ### Raising and lowering operators `Sp`, `Sm` -/

noncomputable def Sp (l : Board) (p : ℕ) : (HSec l (p + 1) → ℝ) →ₗ[ℝ] (HSec l p → ℝ) where
  toFun ψ B := ∑ x : {x : X l // x ∉ B.1}, ψ ⟨insert x.1 B.1, by rw [Finset.card_insert_of_notMem x.2, B.2]⟩
  map_add' _ _ := by ext B; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext B; simp [Finset.mul_sum]

noncomputable def Sm (l : Board) (p : ℕ) : (HSec l p → ℝ) →ₗ[ℝ] (HSec l (p + 1) → ℝ) where
  toFun φ A := ∑ x : {x : X l // x ∈ A.1}, φ ⟨A.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, A.2]; rfl⟩
  map_add' _ _ := by ext A; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext A; simp [Finset.mul_sum]

lemma Sp_Sm_adjoint (l : Board) (p : ℕ) (ψ : HSec l (p + 1) → ℝ) (φ : HSec l p → ℝ) :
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

lemma Sm_permMat (l : Board) (p : ℕ) (σ : Equiv.Perm (X l)) (φ : HSec l p → ℝ) :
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

lemma Sp_permMat (l : Board) (p : ℕ) (σ : Equiv.Perm (X l)) (ψ : HSec l (p + 1) → ℝ) :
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

lemma Sm_HMat (l : Board) (p : ℕ) (φ : HSec l p → ℝ) :
    HMat l (p + 1) *ᵥ (Sm l p φ) = Sm l p (HMat l p *ᵥ φ) := by
  unfold HMat sumP
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, map_smul,
    map_sub, map_sum, Sm_permMat]

lemma Sp_HMat (l : Board) (p : ℕ) (ψ : HSec l (p + 1) → ℝ) :
    HMat l p *ᵥ (Sp l p ψ) = Sp l p (HMat l (p + 1) *ᵥ ψ) := by
  unfold HMat sumP
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, map_smul,
    map_sub, map_sum, Sp_permMat]

lemma Sp_Sm_comm_zero (l : Board) (φ : HSec l 0 → ℝ) :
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

lemma Sp_Sm_comm_succ (l : Board) (q : ℕ) (φ : HSec l (q + 1) → ℝ) :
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

noncomputable def SmSp (l : Board) (p : ℕ) (φ : HSec l p → ℝ) : HSec l p → ℝ :=
  match p with
  | 0 => 0
  | q + 1 => Sm l q (Sp l q φ)

lemma Sp_Sm_comm (l : Board) (p : ℕ) (φ : HSec l p → ℝ) :
    Sp l p (Sm l p φ) = SmSp l p φ + ((V l : ℝ) - 2 * p) • φ := by
  cases p with
  | zero => simpa [SmSp] using Sp_Sm_comm_zero l φ
  | succ q => simpa [SmSp, Nat.cast_add] using Sp_Sm_comm_succ l q φ

lemma Sm_norm_sq_ge {l : Board} {p : ℕ} (hp : 2 * (p + 1) ≤ V l) (φ : HSec l p → ℝ) :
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

lemma Sm_injective {l : Board} {p : ℕ} (hp : 2 * (p + 1) ≤ V l) : Function.Injective (Sm l p) := by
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

lemma norm_sq_proj_perp_le {l : Board} {q : ℕ} (hq : 2 * (q + 1) ≤ V l) (ψ ψ_perp : HSec l (q + 1) → ℝ)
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

noncomputable def KSub (l : Board) (p : ℕ) : Submodule ℝ (HSec l p → ℝ) :=
  match p with
  | 0 => ⊤
  | q + 1 => LinearMap.ker (Sp l q)

lemma KSub_HMat_invariant (l : Board) (p : ℕ) (ψ : HSec l p → ℝ) (hψ : ψ ∈ KSub l p) :
    HMat l p *ᵥ ψ ∈ KSub l p := by
  cases p with
  | zero => exact Submodule.mem_top
  | succ q =>
    simp only [KSub, LinearMap.mem_ker] at hψ ⊢
    rw [← Sp_HMat, hψ, Matrix.mulVec_zero]

noncomputable def HLin (l : Board) (p : ℕ) : Module.End ℝ (HSec l p → ℝ) :=
  Matrix.toLin' (HMat l p)

noncomputable def toEuc (l : Board) (p : ℕ) : (HSec l p → ℝ) ≃ₗ[ℝ] Vec l p :=
  (WithLp.linearEquiv 2 ℝ (HSec l p → ℝ)).symm

@[simp] lemma toEuc_ofLp {l : Board} {p : ℕ} (ψ : HSec l p → ℝ) : (toEuc l p ψ).ofLp = ψ := rfl
@[simp] lemma toEuc_symm_apply {l : Board} {p : ℕ} (v : Vec l p) : (toEuc l p).symm v = v.ofLp := rfl

lemma euc_norm_sq_eq_dot {l : Board} {p : ℕ} (v : Vec l p) : ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

noncomputable def KEuc (l : Board) (p : ℕ) : Submodule ℝ (Vec l p) :=
  (KSub l p).map (toEuc l p).toLinearMap

noncomputable def HEuc (l : Board) (p : ℕ) : Module.End ℝ (Vec l p) :=
  (toEuc l p).toLinearMap ∘ₗ HLin l p ∘ₗ (toEuc l p).symm.toLinearMap

lemma HEuc_isSymmetric (l : Board) (p : ℕ) : (HEuc l p).IsSymmetric := by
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

lemma HEuc_mem_KEuc (l : Board) (p : ℕ) {v : Vec l p} (hv : v ∈ KEuc l p) :
    HEuc l p v ∈ KEuc l p := by
  rcases hv with ⟨ψ, hψ, rfl⟩
  exact ⟨HMat l p *ᵥ ψ, KSub_HMat_invariant l p ψ hψ, rfl⟩

noncomputable def HK (l : Board) (p : ℕ) : Module.End ℝ (KEuc l p) :=
  (HEuc l p).restrict (fun _ hv => HEuc_mem_KEuc l p hv)

lemma HK_isSymmetric (l : Board) (p : ℕ) : (HK l p).IsSymmetric := by
  intro u v
  exact HEuc_isSymmetric l p u.1 v.1

noncomputable def kDim (l : Board) (p : ℕ) : ℕ := Module.finrank ℝ (KEuc l p)

lemma kDim_eq_choose {l : Board} {p : ℕ} (hp : 2 * p ≤ V l) :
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

lemma kDim_pos {l : Board} {p : ℕ} (hp : 2 * p ≤ V l) : 0 < kDim l p := by
  cases p with
  | zero => rw [kDim_eq_choose hp]; norm_num
  | succ q =>
    rw [kDim_eq_choose hp]
    have := card_HSec_lt_succ hp
    rw [card_HSec, card_HSec] at this
    exact Nat.sub_pos_of_lt this

noncomputable def kBasis (l : Board) (p : ℕ) : OrthonormalBasis (Fin (kDim l p)) ℝ (KEuc l p) :=
  (HK_isSymmetric l p).eigenvectorBasis rfl

noncomputable def kEval (l : Board) (p : ℕ) (i : Fin (kDim l p)) : ℝ :=
  (HK_isSymmetric l p).eigenvalues rfl i

lemma HK_kBasis (l : Board) (p : ℕ) (i : Fin (kDim l p)) :
    HMat l p *ᵥ (kBasis l p i).1.ofLp = kEval l p i • (kBasis l p i).1.ofLp := by
  have h := (HK_isSymmetric l p).apply_eigenvectorBasis rfl i
  have hval := congr_arg (fun w : KEuc l p => w.1.ofLp) h
  exact hval

lemma kEval_nonneg (l : Board) (p : ℕ) (i : Fin (kDim l p)) : 0 ≤ kEval l p i := by
  have h := quad_HMat_nonneg (kBasis l p i).1.ofLp
  rw [HK_kBasis, dotProduct_smul, smul_eq_mul] at h
  have hnorm : dotProduct (kBasis l p i).1.ofLp (kBasis l p i).1.ofLp = 1 := by
    have hn := (kBasis l p).orthonormal.1 i
    rw [← euc_norm_sq_eq_dot, show ‖(kBasis l p i).1‖ = ‖kBasis l p i‖ from rfl, hn]; norm_num
  rw [hnorm, mul_one] at h; exact h

lemma bg_fix_eq_sum_kEval (l : Board) (p : ℕ) (hp : 2 * p ≤ V l) (t : ℝ) :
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

lemma W_eq_sum_kEval (l : Board) (p : ℕ) (hp : 2 * p ≤ V l) (t : ℝ) :
    W l t p = ∑ i : Fin (kDim l p), Real.exp (-t * kEval l p i) := by
  unfold W
  rw [bg_fix_eq_sum_kEval l p hp t]
  cases p with
  | zero => simp
  | succ q => simp

lemma sum_swap_complete_eq {l : Board} {p : ℕ} (ψ : HSec l (p + 1) → ℝ) :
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
              · simp [h1]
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
    · have : IsEmpty (HSec l (p + 1)) := ⟨fun A => hle (by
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


/- The cycle expansion is adapted from the local FerroThermalTraceUniformBound.SpinTrace proof. -/
open scoped Classical

noncomputable def len {l : Board} (σ : Equiv.Perm (X l)) (x : X l) : ℕ :=
  ((List.range (V l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0

noncomputable def wt {l : Board} (h : ℝ) (σ : Equiv.Perm (X l)) : ℝ :=
  ∏ x, (2 * Real.cosh (h * (len σ x : ℝ) / 2)) ^ ((1 : ℝ) / len σ x)

noncomputable def Z (l : Board) (t : ℝ) : ℝ := bg l t (wt 0)

/-- Permutation matrix on spin configurations `X l → Bool`:
`(colorMat σ) η ζ = 1` iff `η = ζ ∘ σ`. -/
noncomputable def colorMat {l : Board} (σ : Equiv.Perm (X l)) :
    Matrix (X l → Bool) (X l → Bool) ℝ :=
  fun η ζ => if η = ζ ∘ σ then 1 else 0

/-- Orbit of `x` under `σ` as a `Finset`. -/
private noncomputable def permOrbit {l : Board} (σ : Equiv.Perm (X l)) (x : X l) : Finset (X l) :=
  (Finset.range (V l)).image fun j => (σ ^ j) x

private lemma exists_pos_pow_fix {l : Board} (σ : Equiv.Perm (X l)) (x : X l) :
    ∃ j : ℕ, 0 < j ∧ j ≤ V l ∧ (σ ^ j) x = x := by
  have hcard : Fintype.card (X l) < Fintype.card (Fin (V l + 1)) := by
    rw [card_X, Fintype.card_fin]; omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (V l + 1) => (σ ^ k.val) x) hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  refine ⟨j.val - i.val, by omega, by omega, ?_⟩
  have h1 : (σ ^ i.val) ((σ ^ (j.val - i.val)) x) = (σ ^ i.val) x := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij.le, heq]
  exact (σ ^ i.val).injective h1

private lemma len_spec {l : Board} (σ : Equiv.Perm (X l)) (x : X l) :
    0 < len σ x ∧ len σ x ≤ V l ∧ (σ ^ len σ x) x = x ∧
    ∀ k : ℕ, 0 < k → k < len σ x → (σ ^ k) x ≠ x := by
  obtain ⟨j0, hj0_pos, hj0_le, hj0_fix⟩ := exists_pos_pow_fix σ x
  set L := (List.range (V l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))
  have hmem0 : j0 ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hj0_pos, hj0_fix⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hmem0
  cases hL : L with
  | nil => exact absurd hL hne
  | cons a tl =>
    have hhead : len σ x = a := by
      unfold len; change L.headD 0 = a; rw [hL]; rfl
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

private lemma pow_eq_pow_mod_len {l : Board} (σ : Equiv.Perm (X l)) (x : X l) (k : ℕ) :
    (σ ^ k) x = (σ ^ (k % len σ x)) x := by
  have hspec := len_spec σ x
  have hq : ∀ q : ℕ, (σ ^ (len σ x * q)) x = x := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hspec.2.2.1, ih]
  conv_lhs => rw [← Nat.div_add_mod k (len σ x)]
  rw [pow_add, Equiv.Perm.mul_apply, show (σ ^ (k % len σ x)) x = (σ ^ (k % len σ x)) x from rfl]
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hq]

private lemma permOrbit_eq_range_len {l : Board} (σ : Equiv.Perm (X l)) (x : X l) :
    permOrbit σ x = (Finset.range (len σ x)).image (fun j => (σ ^ j) x) := by
  have hspec := len_spec σ x
  ext y
  simp only [permOrbit, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨j % len σ x, Nat.mod_lt j hspec.1, (pow_eq_pow_mod_len σ x j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, rfl⟩

private lemma card_permOrbit {l : Board} (σ : Equiv.Perm (X l)) (x : X l) :
    (permOrbit σ x).card = len σ x := by
  have hspec := len_spec σ x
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

private lemma mem_permOrbit_self {l : Board} (σ : Equiv.Perm (X l)) (x : X l) :
    x ∈ permOrbit σ x := by
  rw [permOrbit_eq_range_len, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (len_spec σ x).1, by simp⟩

private lemma permOrbit_eq_of_mem {l : Board} (σ : Equiv.Perm (X l)) {x y : X l}
    (hy : y ∈ permOrbit σ x) : permOrbit σ y = permOrbit σ x := by
  rw [permOrbit_eq_range_len, Finset.mem_image] at hy
  rcases hy with ⟨a, ha, rfl⟩
  have hspec := len_spec σ x
  ext z
  simp only [permOrbit_eq_range_len, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩
    refine ⟨(j + a) % len σ x, Nat.mod_lt _ hspec.1, ?_⟩
    rw [← pow_eq_pow_mod_len, pow_add, Equiv.Perm.mul_apply]
  · rintro ⟨j, _, rfl⟩
    have hspec2 := len_spec σ ((σ ^ a) x)
    have ha_le : a < len σ x := Finset.mem_range.mp ha
    set d := j + len σ x - a
    refine ⟨d % len σ ((σ ^ a) x), Nat.mod_lt _ hspec2.1, ?_⟩
    rw [← pow_eq_pow_mod_len, ← Equiv.Perm.mul_apply, ← pow_add]
    have hda : d + a = j + len σ x := by omega
    rw [hda, pow_add, Equiv.Perm.mul_apply, hspec.2.2.1]

/-- Key identity: `wt 0 σ = Matrix.trace (colorMat σ)`. -/
lemma wt_zero_eq_trace_colorMat {l : Board} (σ : Equiv.Perm (X l)) :
    wt 0 σ = Matrix.trace (colorMat σ) := by
  set Ω : Finset (Finset (X l)) := Finset.univ.image (permOrbit σ)
  have hpart : (Finset.univ : Finset (X l)) = Ω.biUnion id := by
    ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact ⟨permOrbit σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_permOrbit_self σ x⟩
  have hdisj : Set.PairwiseDisjoint (Ω : Set (Finset (X l))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    change Disjoint O₁ O₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Ω, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hO₁ hO₂
    rcases hO₁ with ⟨x₁, rfl⟩
    rcases hO₂ with ⟨x₂, rfl⟩
    exact hne ((permOrbit_eq_of_mem σ hz₁).symm.trans (permOrbit_eq_of_mem σ hz₂))
  have hsum_inv : ∑ x : X l, (1 : ℝ) / (len σ x : ℝ) = (Ω.card : ℝ) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    have hO : ∀ O ∈ Ω, ∑ x ∈ O, (1 : ℝ) / (len σ x : ℝ) = 1 := by
      intro O hO
      simp only [Ω, Finset.mem_image, Finset.mem_univ, true_and] at hO
      rcases hO with ⟨x0, rfl⟩
      have hcard_pos : (0 : ℝ) < ((permOrbit σ x0).card : ℝ) := by
        rw [card_permOrbit]; exact Nat.cast_pos.mpr (len_spec σ x0).1
      have hcongr : ∑ x ∈ permOrbit σ x0, (1 : ℝ) / (len σ x : ℝ) =
          ∑ _x ∈ permOrbit σ x0, (1 : ℝ) / ((permOrbit σ x0).card : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← card_permOrbit σ x, permOrbit_eq_of_mem σ hx]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hcard_pos.ne']
    simp only [id_eq]
    rw [Finset.sum_congr rfl hO, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hwt : wt 0 σ = (2 : ℝ) ^ Ω.card := by
    unfold wt
    simp only [zero_mul, zero_div, Real.cosh_zero, mul_one]
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), hsum_inv, Real.rpow_natCast]
  have htr : Matrix.trace (colorMat σ) = (2 : ℝ) ^ Ω.card := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, colorMat]
    rw [Finset.sum_boole]
    have hcard_eq : (Finset.univ.filter (fun η : X l → Bool => η = η ∘ σ)).card = 2 ^ Ω.card := by
      have hbij : (Finset.univ.filter (fun η : X l → Bool => η = η ∘ σ)).card =
          Fintype.card (Ω → Bool) := by
        refine Finset.card_bij (fun η _ O => η (Classical.choose (Finset.mem_image.mp O.2))) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro η₁ h₁ η₂ h₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have hpow : ∀ (η : X l → Bool), η = η ∘ σ → ∀ k x, η ((σ ^ k) x) = η x := by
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
          let η : X l → Bool := fun x => g ⟨permOrbit σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
          have hσ_orb : ∀ x, permOrbit σ (σ x) = permOrbit σ x := by
            intro x
            refine permOrbit_eq_of_mem σ ?_
            rw [permOrbit_eq_range_len, Finset.mem_image]
            have hspec := len_spec σ x
            by_cases h1 : len σ x = 1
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

lemma W_pos {l : Board} {p : ℕ} (hp : 2 * p ≤ V l) (t : ℝ) : 0 < W l t p := by
  rw [W_eq_sum_kEval l p hp t]
  have : Nonempty (Fin (kDim l p)) := ⟨⟨0, kDim_pos hp⟩⟩
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

noncomputable section

private def subsets {α : Type} [Fintype α] [DecidableEq α] :
    (α → Bool) ≃ Finset α where
  toFun u := Finset.univ.filter (fun x => u x)
  invFun A x := decide (x ∈ A)
  left_inv u := by ext x; simp
  right_inv A := by ext x; simp

private lemma inv_iff {l : Board} (σ : Equiv.Perm (X l)) (A : Finset (X l)) :
    A.image σ = A ↔ ∀ x, x ∈ A ↔ σ x ∈ A := by
  constructor
  · intro h x
    have hh : σ x ∈ A.image σ ↔ σ x ∈ A := by rw [h]
    simpa using hh
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := σ.surjective y
    simpa using h x

theorem fix_compl {l : Board} (σ : Equiv.Perm (X l)) {p : ℕ} (hp : p ≤ V l) :
    fix (V l - p) σ = fix p σ := by
  unfold fix
  congr 1
  apply Finset.card_bij (fun A _ => Aᶜ)
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, inv_iff] at hA ⊢
    rw [Finset.card_compl, card_X, hA.1, Nat.sub_sub_self hp]
    exact ⟨rfl, fun x => by simpa using not_congr (hA.2 x)⟩
  · intro A _ B _ h
    simpa using congrArg (fun t : Finset (X l) => tᶜ) h
  · intro A hA
    refine ⟨Aᶜ, ?_, compl_compl _⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, inv_iff] at hA ⊢
    rw [Finset.card_compl, card_X, hA.1]
    exact ⟨rfl, fun x => by simpa using not_congr (hA.2 x)⟩

theorem wt_eq_sum_fix {l : Board} (σ : Equiv.Perm (X l)) :
    wt 0 σ = ∑ p ∈ Finset.range (V l + 1), fix p σ := by
  rw [wt_zero_eq_trace_colorMat]
  have hfix (p : ℕ) : fix p σ =
      ∑ A : Finset (X l), if A.card = p ∧ A.image σ = A then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    unfold fix
    congr 2
    ext A
    simp
  simp_rw [hfix]
  rw [Finset.sum_comm, Matrix.trace]
  refine Fintype.sum_equiv subsets _ _ fun η => ?_
  rw [Finset.sum_eq_single (subsets η).card]
  · have he : (subsets η).image σ = subsets η ↔ η = η ∘ σ := by
      rw [inv_iff, funext_iff]
      simp [subsets, Function.comp]
    simp [Matrix.diag_apply, colorMat, he]
  · intro p _ hn
    simp [Ne.symm hn]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range, Nat.lt_succ_iff, ← card_X]
    exact Finset.card_le_univ _

private lemma fix_summable (l : Board) (p : ℕ) (t : ℝ) :
    Summable (fun n : ℕ => (t / 2)^n / (n.factorial : ℝ) *
      (∑ e : Fin n → E l, fix p (net e))) := by
  let C : ℝ := Fintype.card (Finset (X l))
  apply Summable.of_norm_bounded
    (g := fun n : ℕ => (|t / 2| * (Fintype.card (E l) : ℝ)) ^ n / (n.factorial : ℝ) * C)
    ((Real.summable_pow_div_factorial _).mul_right _)
  intro n
  have hh : ‖∑ e : Fin n → E l, fix p (net e)‖ ≤
      (Fintype.card (E l) : ℝ) ^ n * C := by
    calc
      _ ≤ ∑ _ : Fin n → E l, C := by
        apply (norm_sum_le _ _).trans
        refine Finset.sum_le_sum fun e _ => ?_
        unfold C fix
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact_mod_cast Finset.card_le_univ _
      _ = _ := by simp
  rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast, mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ |t / 2| ^ n / (n.factorial : ℝ))).trans_eq (by ring)

theorem Z_sum (l : Board) (t : ℝ) :
    Z l t = ∑ p ∈ Finset.range (V l + 1), bg l t (fix p) := by
  unfold Z bg tot
  simp_rw [wt_eq_sum_fix]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun p _ => fix_summable l p t)]
  congr 1
  refine tsum_congr fun n => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]

theorem sector_sum (l : Board) (m : ℕ) (t : ℝ) :
    bg l t (fix m) = ∑ p ∈ Finset.range (m + 1), W l t p := by
  induction m with
  | zero => simp [W]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [W]

theorem sector_sym (l : Board) (t : ℝ) {m : ℕ} (hm : m ≤ V l) :
    bg l t (fix m) =
      ∑ p ∈ Finset.range (V l / 2 + 1),
        if p ≤ m ∧ p ≤ V l - m then W l t p else 0 := by
  have h : bg l t (fix m) = bg l t (fix (min m (V l - m))) := by
    rcases le_total m (V l - m) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      exact congrArg (bg l t) (funext fun σ => (fix_compl σ hm).symm)
  rw [h, sector_sum, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

theorem Z_multiplicity (l : Board) (t : ℝ) :
    Z l t = ∑ p ∈ Finset.range (V l / 2 + 1),
      ((V l : ℝ) - 2 * p + 1) * W l t p := by
  rw [Z_sum]
  refine (Finset.sum_congr rfl (fun m hm => sector_sym l t
    (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  rw [← Finset.sum_filter, show (Finset.range (V l + 1)).filter
    (fun m => p ≤ m ∧ p ≤ V l - m) = Finset.Icc p (V l - p) by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
    Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sub (by omega),
    Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  ring

end
end Conjectures.EdgePublic.FerroSingleDeficitEntropy
