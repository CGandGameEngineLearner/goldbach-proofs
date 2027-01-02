import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MatrixTools
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.QuantumEntropy
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.HighBeta

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section SpinOps

abbrev Cfg (l : ℕ) := X l → Bool
abbrev Mat (l : ℕ) := Matrix (Cfg l) (Cfg l) ℂ

instance cfgNonempty (l : ℕ) : Nonempty (Cfg l) := ⟨fun _ => true⟩

abbrev Mat2 := Bool → Bool → ℂ

def mat2One : Mat2 := fun b1 b2 => if b1 = b2 then 1 else 0

def mat2Mul (f g : Mat2) : Mat2 :=
  fun b1 b2 => f b1 true * g true b2 + f b1 false * g false b2

def mat2Dag (f : Mat2) : Mat2 :=
  fun b1 b2 => star (f b2 b1)

def mat2Add (f g : Mat2) : Mat2 :=
  fun b1 b2 => f b1 b2 + g b1 b2

def mat2Smul (c : ℂ) (f : Mat2) : Mat2 :=
  fun b1 b2 => c * f b1 b2

def mat2Trace (f : Mat2) : ℂ :=
  f true true + f false false

lemma mat2Mul_one_left (f : Mat2) : mat2Mul mat2One f = f := by
  funext b1 b2; cases b1 <;> cases b2 <;> simp [mat2Mul, mat2One]

lemma mat2Mul_one_right (f : Mat2) : mat2Mul f mat2One = f := by
  funext b1 b2; cases b1 <;> cases b2 <;> simp [mat2Mul, mat2One]

lemma mat2Mul_assoc (f g h : Mat2) : mat2Mul (mat2Mul f g) h = mat2Mul f (mat2Mul g h) := by
  funext b1 b2; simp only [mat2Mul]; ring

lemma mat2Dag_dag (f : Mat2) : mat2Dag (mat2Dag f) = f := by
  funext b1 b2; simp [mat2Dag]

lemma mat2Dag_mul (f g : Mat2) : mat2Dag (mat2Mul f g) = mat2Mul (mat2Dag g) (mat2Dag f) := by
  funext b1 b2; simp only [mat2Dag, mat2Mul, star_add, star_mul]

def siteOp (l : ℕ) (x : X l) (f : Mat2) : Mat l :=
  fun η ζ => if ∀ y, y ≠ x → η y = ζ y then f (η x) (ζ x) else 0

def siteProd (l : ℕ) (f : X l → Mat2) : Mat l :=
  fun η ζ => ∏ x : X l, f x (η x) (ζ x)

lemma siteOp_eq_siteProd (l : ℕ) (x : X l) (f : Mat2) :
    siteOp l x f = siteProd l (fun y => if y = x then f else mat2One) := by
  ext η ζ
  unfold siteOp siteProd
  by_cases h : ∀ y, y ≠ x → η y = ζ y
  · rw [if_pos h]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    have hrest : ∏ y ∈ Finset.univ.erase x, (if y = x then f else mat2One) (η y) (ζ y) = 1 := by
      refine Finset.prod_eq_one fun y hy => ?_
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      simp [hne, mat2One, h y hne]
    simp [hrest]
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨y, hyx, hne⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
    simp [hyx, mat2One, hne]

lemma siteProd_one (l : ℕ) : siteProd l (fun _ => mat2One) = 1 := by
  ext η ζ
  unfold siteProd
  by_cases h : η = ζ
  · subst h
    simp [mat2One, Matrix.one_apply]
  · have hex : ∃ x, η x ≠ ζ x := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨x, hx⟩
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [mat2One, hx])

lemma siteProd_conjTranspose (l : ℕ) (f : X l → Mat2) :
    (siteProd l f)ᴴ = siteProd l (fun x => mat2Dag (f x)) := by
  ext η ζ
  simp only [Matrix.conjTranspose_apply, siteProd, mat2Dag, star_prod]

lemma siteProd_mul (l : ℕ) (f g : X l → Mat2) :
    siteProd l f * siteProd l g = siteProd l (fun x => mat2Mul (f x) (g x)) := by
  ext η ζ
  simp only [Matrix.mul_apply, siteProd, mat2Mul]
  have h1 : (∏ x : X l, ∑ b : Bool, f x (η x) b * g x b (ζ x)) =
      ∑ θ : X l → Bool, ∏ x : X l, (f x (η x) (θ x) * g x (θ x) (ζ x)) :=
    Fintype.prod_sum (fun x b => f x (η x) b * g x b (ζ x))
  have h2 : (∑ θ : Cfg l, (∏ x : X l, f x (η x) (θ x)) * ∏ x : X l, g x (θ x) (ζ x)) =
      ∑ θ : X l → Bool, ∏ x : X l, (f x (η x) (θ x) * g x (θ x) (ζ x)) :=
    Finset.sum_congr rfl fun θ _ => Finset.prod_mul_distrib.symm
  rw [h2, ← h1]
  exact Finset.prod_congr rfl fun x _ => by simp [Fintype.sum_bool]

lemma siteProd_unitary {l : ℕ} {u : X l → Mat2}
    (hu : ∀ x, mat2Mul (mat2Dag (u x)) (u x) = mat2One) :
    (siteProd l u)ᴴ * siteProd l u = 1 := by
  rw [siteProd_conjTranspose, siteProd_mul]
  have h1 : (fun x => mat2Mul (mat2Dag (u x)) (u x)) = fun _ => mat2One := funext hu
  rw [h1, siteProd_one]

lemma siteProd_unitary_right {l : ℕ} {u : X l → Mat2}
    (hu : ∀ x, mat2Mul (u x) (mat2Dag (u x)) = mat2One) :
    siteProd l u * (siteProd l u)ᴴ = 1 := by
  rw [siteProd_conjTranspose, siteProd_mul]
  have h1 : (fun x => mat2Mul (u x) (mat2Dag (u x))) = fun _ => mat2One := funext hu
  rw [h1, siteProd_one]

lemma siteOp_one (l : ℕ) (x : X l) : siteOp l x mat2One = 1 := by
  rw [siteOp_eq_siteProd]
  have h : (fun y : X l => if y = x then mat2One else mat2One) = fun _ => mat2One := by
    funext y; split_ifs <;> rfl
  rw [h, siteProd_one]

lemma siteOp_conjTranspose (l : ℕ) (x : X l) (f : Mat2) :
    (siteOp l x f)ᴴ = siteOp l x (mat2Dag f) := by
  ext η ζ
  simp only [Matrix.conjTranspose_apply, siteOp, mat2Dag]
  have hiff : (∀ y, y ≠ x → ζ y = η y) ↔ (∀ y, y ≠ x → η y = ζ y) :=
    ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩
  by_cases h : ∀ y, y ≠ x → η y = ζ y
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, star_zero]

lemma siteOp_add (l : ℕ) (x : X l) (f g : Mat2) :
    siteOp l x (mat2Add f g) = siteOp l x f + siteOp l x g := by
  ext η ζ
  simp only [Matrix.add_apply, siteOp, mat2Add]
  split_ifs <;> simp

lemma siteOp_smul (l : ℕ) (x : X l) (c : ℂ) (f : Mat2) :
    siteOp l x (mat2Smul c f) = c • siteOp l x f := by
  ext η ζ
  simp only [Matrix.smul_apply, smul_eq_mul, siteOp, mat2Smul]
  split_ifs <;> simp

lemma siteOp_mul_same (l : ℕ) (x : X l) (f g : Mat2) :
    siteOp l x f * siteOp l x g = siteOp l x (mat2Mul f g) := by
  rw [siteOp_eq_siteProd, siteOp_eq_siteProd, siteOp_eq_siteProd, siteProd_mul]
  congr 1
  funext y
  by_cases hy : y = x
  · simp [hy]
  · simp [hy, mat2Mul_one_left]

lemma siteOp_comm_ne (l : ℕ) {x y : X l} (hxy : x ≠ y) (f g : Mat2) :
    siteOp l x f * siteOp l y g = siteOp l y g * siteOp l x f := by
  rw [siteOp_eq_siteProd, siteOp_eq_siteProd, siteProd_mul, siteProd_mul]
  congr 1
  funext z
  by_cases hzx : z = x
  · subst hzx; simp [hxy, mat2Mul_one_right, mat2Mul_one_left]
  · by_cases hzy : z = y
    · subst hzy; simp [hzx, mat2Mul_one_right, mat2Mul_one_left]
    · simp [hzx, hzy]

lemma siteProd_conj_siteOp {l : ℕ} (u : X l → Mat2)
    (hu : ∀ y, mat2Mul (u y) (mat2Dag (u y)) = mat2One) (x : X l) (a : Mat2) :
    siteProd l u * siteOp l x a * (siteProd l u)ᴴ =
      siteOp l x (mat2Mul (mat2Mul (u x) a) (mat2Dag (u x))) := by
  rw [siteOp_eq_siteProd, siteOp_eq_siteProd, siteProd_conjTranspose, siteProd_mul, siteProd_mul]
  congr 1
  funext y
  by_cases hy : y = x
  · simp [hy]
  · simp [hy, mat2Mul_one_right, hu y]

def pauli2 (a : Fin 3) : Mat2 :=
  fun b1 b2 =>
    if a = 0 then (if b1 = b2 then 0 else 1)
    else if a = 1 then (if b1 = true ∧ b2 = false then -Complex.I else if b1 = false ∧ b2 = true then Complex.I else 0)
    else (if b1 = true ∧ b2 = true then 1 else if b1 = false ∧ b2 = false then -1 else 0)

def leviCivita (a b c : Fin 3) : ℝ :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -1
  else 0

lemma leviCivita_swap12 (a b c : Fin 3) : leviCivita b a c = -leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]

lemma leviCivita_cyclic (a b c : Fin 3) : leviCivita b c a = leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]

lemma leviCivita_swap23 (a b c : Fin 3) : leviCivita a c b = -leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]

lemma leviCivita_contract (a b c d : Fin 3) :
    ∑ k : Fin 3, leviCivita a b k * leviCivita c d k =
      (if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0) -
      (if a = d then 1 else 0) * (if b = c then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_three, leviCivita]

lemma pauli2_dag (a : Fin 3) : mat2Dag (pauli2 a) = pauli2 a := by
  funext b1 b2
  fin_cases a <;> cases b1 <;> cases b2 <;> simp [mat2Dag, pauli2]

lemma pauli2_mul (a b : Fin 3) (b1 b2 : Bool) :
    mat2Mul (pauli2 a) (pauli2 b) b1 b2 =
      (if a = b then mat2One b1 b2 else 0) +
      Complex.I * ∑ c : Fin 3, (leviCivita a b c : ℂ) * pauli2 c b1 b2 := by
  fin_cases a <;> fin_cases b <;> cases b1 <;> cases b2 <;>
    simp [mat2Mul, pauli2, mat2One, Fin.sum_univ_three, leviCivita]

def sigma (l : ℕ) (x : X l) (a : Fin 3) : Mat l := siteOp l x (pauli2 a)

noncomputable def spinOp (l : ℕ) (x : X l) (a : Fin 3) : Mat l := ((1 / 2 : ℝ) : ℂ) • sigma l x a

def matComm {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A * B - B * A

lemma sigma_herm (l : ℕ) (x : X l) (a : Fin 3) : (sigma l x a).IsHermitian := by
  unfold Matrix.IsHermitian sigma
  rw [siteOp_conjTranspose, pauli2_dag]

lemma spinOp_herm (l : ℕ) (x : X l) (a : Fin 3) : (spinOp l x a).IsHermitian := by
  unfold Matrix.IsHermitian spinOp
  rw [Matrix.conjTranspose_smul, (sigma_herm l x a).eq]; simp

lemma sigma_comm_ne (l : ℕ) {x y : X l} (hxy : x ≠ y) (a b : Fin 3) :
    sigma l x a * sigma l y b = sigma l y b * sigma l x a :=
  siteOp_comm_ne l hxy (pauli2 a) (pauli2 b)

lemma spinOp_comm_ne (l : ℕ) {x y : X l} (hxy : x ≠ y) (a b : Fin 3) :
    spinOp l x a * spinOp l y b = spinOp l y b * spinOp l x a := by
  unfold spinOp
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, sigma_comm_ne l hxy]

lemma sigma_mul_same (l : ℕ) (x : X l) (a b : Fin 3) :
    sigma l x a * sigma l x b =
      (if a = b then (1 : Mat l) else 0) +
      Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • sigma l x c := by
  unfold sigma
  rw [siteOp_mul_same]
  ext η ζ
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, siteOp]
  by_cases h : ∀ y, y ≠ x → η y = ζ y
  · rw [if_pos h]
    have h1 : (if a = b then (1 : Mat l) else 0) η ζ = if a = b then mat2One (η x) (ζ x) else 0 := by
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, Matrix.one_apply, mat2One]
        by_cases hx : η x = ζ x
        · have heq : η = ζ := funext fun y => if hy : y = x then hy ▸ hx else h y hy
          simp [heq, hx]
        · have hne : η ≠ ζ := fun heq => hx (congr_fun heq x)
          simp [hne, hx]
      · simp [hab]
    rw [h1]
    simp only [if_pos h]
    exact pauli2_mul a b (η x) (ζ x)
  · rw [if_neg h]
    have hne : η ≠ ζ := fun heq => h (fun y _ => congr_fun heq y)
    have h1 : (if a = b then (1 : Mat l) else 0) η ζ = 0 := by
      split_ifs <;> simp [Matrix.one_apply, hne]
    simp [h1, if_neg h]

lemma sigma_sq (l : ℕ) (x : X l) (a : Fin 3) : sigma l x a * sigma l x a = 1 := by
  rw [sigma_mul_same]
  have hlc : ∀ c : Fin 3, leviCivita a a c = 0 := fun c => by
    fin_cases a <;> fin_cases c <;> simp [leviCivita]
  simp [hlc]

lemma sigma_comm_same (l : ℕ) (x : X l) (a b : Fin 3) :
    matComm (sigma l x a) (sigma l x b) =
      (2 * Complex.I) • ∑ c : Fin 3, (leviCivita a b c : ℂ) • sigma l x c := by
  unfold matComm
  rw [sigma_mul_same, sigma_mul_same]
  have hif : (if b = a then (1 : Mat l) else 0) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [h, eq_comm]
  rw [hif]
  have hneg : (∑ c : Fin 3, (leviCivita b a c : ℂ) • sigma l x c) =
      -(∑ c : Fin 3, (leviCivita a b c : ℂ) • sigma l x c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [leviCivita_swap12, Complex.ofReal_neg, neg_smul]
  rw [hneg, smul_neg, sub_eq_add_neg, neg_add, neg_neg]
  ext η ζ; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma spinOp_comm_same (l : ℕ) (x : X l) (a b : Fin 3) :
    matComm (spinOp l x a) (spinOp l x b) =
      Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • spinOp l x c := by
  unfold matComm spinOp
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    ← smul_sub]
  change (((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • matComm (sigma l x a) (sigma l x b) = _
  rw [sigma_comm_same, smul_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1; push_cast; ring

lemma spinOp_sq (l : ℕ) (x : X l) (a : Fin 3) :
    spinOp l x a * spinOp l x a = ((1 / 4 : ℝ) : ℂ) • 1 := by
  unfold spinOp
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sigma_sq]
  congr 1; push_cast; ring

lemma sigma_opNorm_le (l : ℕ) (x : X l) (a : Fin 3) : opNorm (sigma l x a) ≤ 1 := by
  refine opNorm_le_of_mulVec zero_le_one fun v => ?_
  have h1 : ‖toEucCLM (sigma l x a) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hinn : inner ℂ (toEucCLM (sigma l x a) v) (toEucCLM (sigma l x a) v) = inner ℂ v v := by
      have hsub := inner_toEucCLM_adjoint (sigma l x a) v (toEucCLM (sigma l x a) v)
      rw [(sigma_herm l x a).eq] at hsub
      rw [hsub, ← ContinuousLinearMap.comp_apply, ← toEucCLM_mul,
        sigma_sq, toEucCLM_one, ContinuousLinearMap.id_apply]
    have hr := congr_arg Complex.re hinn
    have hre : ∀ w : EuclideanSpace ℂ (Cfg l), (inner ℂ w w).re = ‖w‖ ^ 2 := fun w => by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, hre] at hr
    exact hr
  rw [one_mul]
  nlinarith [norm_nonneg (toEucCLM (sigma l x a) v), norm_nonneg v]

lemma spinOp_opNorm_le (l : ℕ) (x : X l) (a : Fin 3) : opNorm (spinOp l x a) ≤ 1 / 2 := by
  unfold spinOp
  rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [sigma_opNorm_le l x a]

def sigmaDot (l : ℕ) (x : X l) (v : Fin 3 → ℝ) : Mat l :=
  ∑ a : Fin 3, (v a : ℂ) • sigma l x a

lemma sigmaDot_herm (l : ℕ) (x : X l) (v : Fin 3 → ℝ) : (sigmaDot l x v).IsHermitian := by
  unfold Matrix.IsHermitian sigmaDot
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, (sigma_herm l x a).eq]; simp

lemma sigmaDot_add (l : ℕ) (x : X l) (v w : Fin 3 → ℝ) :
    sigmaDot l x (fun a => v a + w a) = sigmaDot l x v + sigmaDot l x w := by
  unfold sigmaDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_add, add_smul]

lemma sigmaDot_smul (l : ℕ) (x : X l) (c : ℝ) (v : Fin 3 → ℝ) :
    sigmaDot l x (fun a => c * v a) = (c : ℂ) • sigmaDot l x v := by
  unfold sigmaDot
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul, smul_smul]

lemma sigmaDot_eq_siteOp (l : ℕ) (x : X l) (v : Fin 3 → ℝ) :
    sigmaDot l x v = siteOp l x (fun b1 b2 => ∑ a : Fin 3, (v a : ℂ) * pauli2 a b1 b2) := by
  ext η ζ
  simp only [sigmaDot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sigma, siteOp]
  split_ifs <;> simp

lemma sigmaDot_mul (l : ℕ) (x : X l) (v w : Fin 3 → ℝ) :
    sigmaDot l x v * sigmaDot l x w =
      ((∑ a : Fin 3, v a * w a : ℝ) : ℂ) • (1 : Mat l) +
      Complex.I • sigmaDot l x (fun c => ∑ a : Fin 3, ∑ b : Fin 3, leviCivita a b c * v a * w b) := by
  rw [sigmaDot_eq_siteOp, sigmaDot_eq_siteOp, sigmaDot_eq_siteOp, siteOp_mul_same]
  ext η ζ
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, siteOp]
  by_cases h : ∀ y, y ≠ x → η y = ζ y
  · rw [if_pos h, if_pos h]
    have h1 : (if η = ζ then (1 : ℂ) else 0) = if η x = ζ x then 1 else 0 := by
      by_cases hx : η x = ζ x
      · have heq : η = ζ := funext fun y => if hy : y = x then hy ▸ hx else h y hy
        simp [heq, hx]
      · have hne : η ≠ ζ := fun heq => hx (congr_fun heq x)
        simp [hne, hx]
    rw [h1]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    cases η x <;> cases ζ x
    · simp [mat2Mul, Fin.sum_univ_three, pauli2, leviCivita]; linear_combination -(v 1 : ℂ) * (w 1 : ℂ) * hI
    · simp [mat2Mul, Fin.sum_univ_three, pauli2, leviCivita]; linear_combination ((v 0 : ℂ) * (w 2 : ℂ) - (v 2 : ℂ) * (w 0 : ℂ)) * hI
    · simp [mat2Mul, Fin.sum_univ_three, pauli2, leviCivita]; linear_combination ((v 2 : ℂ) * (w 0 : ℂ) - (v 0 : ℂ) * (w 2 : ℂ)) * hI
    · simp [mat2Mul, Fin.sum_univ_three, pauli2, leviCivita]; linear_combination -(v 1 : ℂ) * (w 1 : ℂ) * hI
  · rw [if_neg h, if_neg h]
    have hne : η ≠ ζ := fun heq => h (fun y _ => congr_fun heq y)
    simp [hne]

lemma sigmaDot_sq (l : ℕ) (x : X l) (v : Fin 3 → ℝ) :
    sigmaDot l x v * sigmaDot l x v = ((∑ a : Fin 3, v a ^ 2 : ℝ) : ℂ) • 1 := by
  rw [sigmaDot_mul]
  have hcross : (fun c : Fin 3 => ∑ a : Fin 3, ∑ b : Fin 3, leviCivita a b c * v a * v b) = 0 := by
    funext c
    fin_cases c <;> simp [Fin.sum_univ_three, leviCivita] <;> ring
  have hzero : sigmaDot l x 0 = 0 := by unfold sigmaDot; simp
  rw [hcross, hzero, smul_zero, add_zero]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

lemma sigmaDot_opNorm_le (l : ℕ) (x : X l) (v : Fin 3 → ℝ) :
    opNorm (sigmaDot l x v) ≤ Real.sqrt (∑ a : Fin 3, v a ^ 2) := by
  have hnn : 0 ≤ ∑ a : Fin 3, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (v a)
  refine opNorm_le_of_mulVec (Real.sqrt_nonneg _) fun u => ?_
  have h1 : ‖toEucCLM (sigmaDot l x v) u‖ ^ 2 = (∑ a : Fin 3, v a ^ 2) * ‖u‖ ^ 2 := by
    have hinn : inner ℂ (toEucCLM (sigmaDot l x v) u) (toEucCLM (sigmaDot l x v) u) =
        ((∑ a : Fin 3, v a ^ 2 : ℝ) : ℂ) * inner ℂ u u := by
      have hsub := inner_toEucCLM_adjoint (sigmaDot l x v) u (toEucCLM (sigmaDot l x v) u)
      rw [(sigmaDot_herm l x v).eq] at hsub
      rw [hsub, ← ContinuousLinearMap.comp_apply, ← toEucCLM_mul,
        sigmaDot_sq, toEucCLM_smul, toEucCLM_one,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    have hr := congr_arg Complex.re hinn
    have hre : ∀ w : EuclideanSpace ℂ (Cfg l), (inner ℂ w w).re = ‖w‖ ^ 2 := fun w => by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.re_ofReal_mul, hre, hre] at hr
    exact hr
  have hsq : ‖toEucCLM (sigmaDot l x v) u‖ ^ 2 = (Real.sqrt (∑ a : Fin 3, v a ^ 2) * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn, h1]
  nlinarith [norm_nonneg (toEucCLM (sigmaDot l x v) u),
    mul_nonneg (Real.sqrt_nonneg (∑ a : Fin 3, v a ^ 2)) (norm_nonneg u)]

lemma one_sub_sigmaDot_psd (l : ℕ) (x : X l) {v : Fin 3 → ℝ} (hv : ∑ a : Fin 3, v a ^ 2 = 1) :
    (1 - sigmaDot l x v).PosSemidef := by
  have heq : 1 - sigmaDot l x v =
      ((1 / 2 : ℝ) : ℂ) • ((1 - sigmaDot l x v)ᴴ * (1 - sigmaDot l x v)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (sigmaDot_herm l x v).eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hv, Complex.ofReal_one, one_smul]
    ext η ζ
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  rw [heq]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (ofReal_nonneg_complex (by positivity))

def P_perm {l : ℕ} (σ : Equiv.Perm (X l)) : Mat l :=
  fun η ζ => if η = ζ ∘ σ then 1 else 0

def P_swap (l : ℕ) (x y : X l) : Mat l := P_perm (Equiv.swap x y)

lemma P_perm_eq_map {l : ℕ} (σ : Equiv.Perm (X l)) :
    P_perm σ = (FerroThermalTraceUniformBound.permMat σ).map Complex.ofReal := by
  ext η ζ
  simp only [P_perm, Matrix.map_apply, FerroThermalTraceUniformBound.permMat]
  split_ifs <;> simp

lemma P_perm_one (l : ℕ) : P_perm (1 : Equiv.Perm (X l)) = 1 := by
  ext η ζ
  simp only [P_perm, Equiv.Perm.coe_one, Function.comp_id, Matrix.one_apply]
  rfl

lemma P_perm_mul {l : ℕ} (σ τ : Equiv.Perm (X l)) :
    P_perm σ * P_perm τ = P_perm (σ.trans τ) := by
  ext η ζ
  simp only [Matrix.mul_apply, P_perm]
  rw [Finset.sum_eq_single (ζ ∘ τ)]
  · simp only [↓reduceIte, mul_one]
    have hcomp : (ζ ∘ τ) ∘ σ = ζ ∘ (σ.trans τ) := by ext x; rfl
    rw [hcomp]
  · intro θ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma P_perm_conjTranspose {l : ℕ} (σ : Equiv.Perm (X l)) :
    (P_perm σ)ᴴ = P_perm σ.symm := by
  ext η ζ
  simp only [Matrix.conjTranspose_apply, P_perm]
  have hiff : ζ = η ∘ σ ↔ η = ζ ∘ σ.symm := by
    constructor <;> intro h <;> ext x
    · rw [h]; simp [Function.comp]
    · rw [h]; simp [Function.comp]
  by_cases h : η = ζ ∘ σ.symm
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, star_zero]

lemma P_perm_unitary {l : ℕ} (σ : Equiv.Perm (X l)) :
    (P_perm σ)ᴴ * P_perm σ = 1 := by
  rw [P_perm_conjTranspose, P_perm_mul, Equiv.symm_trans_self]
  exact P_perm_one l

lemma P_swap_herm (l : ℕ) (x y : X l) : (P_swap l x y).IsHermitian := by
  unfold Matrix.IsHermitian P_swap
  rw [P_perm_conjTranspose, Equiv.symm_swap]

lemma P_swap_sq (l : ℕ) (x y : X l) : P_swap l x y * P_swap l x y = 1 := by
  unfold P_swap
  rw [P_perm_mul]
  have hsw : (Equiv.swap x y).trans (Equiv.swap x y) = (1 : Equiv.Perm (X l)) := by
    ext z; simp
  rw [hsw, P_perm_one]

lemma P_swap_self (l : ℕ) (x : X l) : P_swap l x x = 1 := by
  unfold P_swap
  rw [Equiv.swap_self]
  exact P_perm_one l

lemma P_swap_symm (l : ℕ) (x y : X l) : P_swap l x y = P_swap l y x := by
  unfold P_swap
  rw [Equiv.swap_comm]

lemma P_perm_mul_siteOp {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) (f : Mat2) :
    P_perm σ * siteOp l x f = siteOp l (σ.symm x) f * P_perm σ := by
  ext η ζ
  simp only [Matrix.mul_apply, P_perm]
  rw [Finset.sum_eq_single (η ∘ σ.symm)]
  · have h1 : η = (η ∘ σ.symm) ∘ σ := by ext z; simp [Function.comp]
    rw [if_pos h1, one_mul]
    rw [Finset.sum_eq_single (ζ ∘ σ)]
    · rw [if_pos rfl, mul_one]
      unfold siteOp
      have hiff : (∀ y, y ≠ x → (η ∘ σ.symm) y = ζ y) ↔
          (∀ z, z ≠ σ.symm x → η z = (ζ ∘ σ) z) := by
        constructor
        · intro h z hz
          have hσ : σ z ≠ x := fun heq => hz (by rw [← heq, Equiv.symm_apply_apply])
          have := h (σ z) hσ
          simpa [Function.comp] using this
        · intro h y hy
          have hσ : σ.symm y ≠ σ.symm x := fun heq => hy (σ.symm.injective heq)
          have := h (σ.symm y) hσ
          simpa [Function.comp] using this
      by_cases h : ∀ z, z ≠ σ.symm x → η z = (ζ ∘ σ) z
      · rw [if_pos (hiff.mpr h), if_pos h]
        simp [Function.comp]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · intro θ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro θ _ hne
    have hneq : η ≠ θ ∘ σ := fun h => hne (by ext z; rw [h]; simp [Function.comp])
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma P_swap_mul_sigma_left (l : ℕ) (x y : X l) (a : Fin 3) :
    P_swap l x y * sigma l x a = sigma l y a * P_swap l x y := by
  unfold P_swap sigma
  rw [P_perm_mul_siteOp, Equiv.symm_swap, Equiv.swap_apply_left]

lemma P_swap_mul_sigma_right (l : ℕ) (x y : X l) (a : Fin 3) :
    P_swap l x y * sigma l y a = sigma l x a * P_swap l x y := by
  unfold P_swap sigma
  rw [P_perm_mul_siteOp, Equiv.symm_swap, Equiv.swap_apply_right]

lemma P_swap_mul_spinOp_left (l : ℕ) (x y : X l) (a : Fin 3) :
    P_swap l x y * spinOp l x a = spinOp l y a * P_swap l x y := by
  unfold spinOp
  rw [Matrix.mul_smul, Matrix.smul_mul, P_swap_mul_sigma_left]

lemma P_swap_mul_spinOp_right (l : ℕ) (x y : X l) (a : Fin 3) :
    P_swap l x y * spinOp l y a = spinOp l x a * P_swap l x y := by
  unfold spinOp
  rw [Matrix.mul_smul, Matrix.smul_mul, P_swap_mul_sigma_right]

lemma P_perm_mul_siteProd {l : ℕ} (σ : Equiv.Perm (X l)) (f : X l → Mat2) :
    P_perm σ * siteProd l f = siteProd l (fun z => f (σ z)) * P_perm σ := by
  ext η ζ
  simp only [Matrix.mul_apply, P_perm]
  rw [Finset.sum_eq_single (η ∘ σ.symm)]
  · have h1 : η = (η ∘ σ.symm) ∘ σ := by ext z; simp [Function.comp]
    rw [if_pos h1, one_mul]
    rw [Finset.sum_eq_single (ζ ∘ σ)]
    · rw [if_pos rfl, mul_one]
      unfold siteProd
      refine Fintype.prod_equiv σ.symm _ _ fun y => ?_
      simp [Function.comp]
    · intro θ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro θ _ hne
    have hneq : η ≠ θ ∘ σ := fun h => hne (by ext z; rw [h]; simp [Function.comp])
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma siteOp_mul_siteOp_ne_apply (l : ℕ) {x y : X l} (hxy : x ≠ y) (f g : Mat2) (η ζ : Cfg l) :
    (siteOp l x f * siteOp l y g) η ζ =
      if ∀ z, z ≠ x → z ≠ y → η z = ζ z then f (η x) (ζ x) * g (η y) (ζ y) else 0 := by
  rw [siteOp_eq_siteProd, siteOp_eq_siteProd, siteProd_mul]
  unfold siteProd
  by_cases h : ∀ z, z ≠ x → z ≠ y → η z = ζ z
  · rw [if_pos h]
    have hx_mem : x ∈ (Finset.univ : Finset (X l)) := Finset.mem_univ x
    have hy_mem : y ∈ (Finset.univ : Finset (X l)).erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hx_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase x) _ hy_mem]
    have hrest : ∏ z ∈ (Finset.univ.erase x).erase y,
        mat2Mul (if z = x then f else mat2One) (if z = y then g else mat2One) (η z) (ζ z) = 1 := by
      refine Finset.prod_eq_one fun z hz => ?_
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [hzx, hzy, mat2Mul_one_left, mat2One, h z hzx hzy]
    simp [hxy, hxy.symm, mat2Mul_one_right, mat2Mul_one_left, hrest]
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨z, hzx, hzy, hne⟩
    exact Finset.prod_eq_zero (Finset.mem_univ z) (by simp [hzx, hzy, mat2Mul_one_left, mat2One, hne])

lemma P_swap_eq_heisenberg (l : ℕ) {x y : X l} (hxy : x ≠ y) :
    P_swap l x y = ((1 / 2 : ℝ) : ℂ) • (1 + ∑ a : Fin 3, sigma l x a * sigma l y a) := by
  ext η ζ
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul, sigma,
    siteOp_mul_siteOp_ne_apply l hxy]
  by_cases h : ∀ z, z ≠ x → z ≠ y → η z = ζ z
  · simp only [if_pos h, P_swap, P_perm, Matrix.one_apply]
    have hsw : (η = ζ ∘ Equiv.swap x y) ↔ (η x = ζ y ∧ η y = ζ x) := by
      constructor
      · intro heq; exact ⟨by rw [heq]; simp, by rw [heq]; simp⟩
      · rintro ⟨h1, h2⟩; ext z
        by_cases hzx : z = x
        · subst hzx; simpa using h1
        · by_cases hzy : z = y
          · subst hzy; simpa using h2
          · simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hzx hzy, h z hzx hzy]
    have heq_iff : (η = ζ) ↔ (η x = ζ x ∧ η y = ζ y) := by
      constructor
      · intro heq; exact ⟨congr_fun heq x, congr_fun heq y⟩
      · rintro ⟨h1, h2⟩; ext z
        by_cases hzx : z = x
        · subst hzx; exact h1
        · by_cases hzy : z = y
          · subst hzy; exact h2
          · exact h z hzx hzy
    simp only [hsw, heq_iff, Fin.sum_univ_three]
    cases hηx : η x <;> cases hηy : η y <;> cases hζx : ζ x <;> cases hζy : ζ y <;>
      simp [pauli2] <;> ring
  · simp only [if_neg h, Finset.sum_const_zero, add_zero, P_swap, P_perm, Matrix.one_apply]
    push Not at h
    rcases h with ⟨z, hzx, hzy, hne⟩
    have h1 : η ≠ ζ ∘ Equiv.swap x y := fun heq => hne (by
      have := congr_fun heq z
      simpa [Function.comp, Equiv.swap_apply_of_ne_of_ne hzx hzy] using this)
    have h2 : η ≠ ζ := fun heq => hne (congr_fun heq z)
    simp [h1, h2]

noncomputable def h_bond (l : ℕ) (x y : X l) : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 - P_swap l x y)

lemma h_bond_eq_map (l : ℕ) (x y : X l) :
    h_bond l x y = (FerroThermalTraceUniformBound.edgeH x y).map Complex.ofReal := by
  ext η ζ
  unfold h_bond FerroThermalTraceUniformBound.edgeH
  rw [P_swap, P_perm_eq_map]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_sub]
  split_ifs <;> simp

lemma h_bond_herm (l : ℕ) (x y : X l) : (h_bond l x y).IsHermitian := by
  unfold Matrix.IsHermitian h_bond
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (P_swap_herm l x y).eq]; simp

lemma h_bond_sq (l : ℕ) (x y : X l) : h_bond l x y * h_bond l x y = h_bond l x y := by
  unfold h_bond
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, P_swap_sq]
  ext η ζ
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; ring

lemma h_bond_psd (l : ℕ) (x y : X l) : (h_bond l x y).PosSemidef := by
  have heq : h_bond l x y = (h_bond l x y)ᴴ * h_bond l x y := by
    rw [(h_bond_herm l x y).eq, h_bond_sq]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma h_bond_opNorm_le (l : ℕ) (x y : X l) : opNorm (h_bond l x y) ≤ 1 := by
  have h1 : (1 - h_bond l x y).PosSemidef := by
    have heq : 1 - h_bond l x y = (1 - h_bond l x y)ᴴ * (1 - h_bond l x y) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (h_bond_herm l x y).eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.one_mul, Matrix.mul_one, h_bond_sq]
      ext η ζ
      simp only [Matrix.sub_apply, Matrix.one_apply]
      ring
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact opNorm_posSemidef_le_of_le_one (h_bond_psd l x y) h1

lemma h_bond_eq_sigma (l : ℕ) {x y : X l} (hxy : x ≠ y) :
    h_bond l x y = ((1 / 4 : ℝ) : ℂ) • (1 - ∑ a : Fin 3, sigma l x a * sigma l y a) := by
  unfold h_bond
  rw [P_swap_eq_heisenberg l hxy]
  ext η ζ
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; ring

lemma h_bond_eq_spin (l : ℕ) {x y : X l} (hxy : x ≠ y) :
    h_bond l x y = ((1 / 4 : ℝ) : ℂ) • 1 - ∑ a : Fin 3, spinOp l x a * spinOp l y a := by
  rw [h_bond_eq_sigma l hxy]
  unfold spinOp
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum]
  rw [smul_sub]
  congr 1; congr 1; push_cast; ring

lemma site_ne_tip {l : ℕ} (e : E l) : e.1 ≠ tip e := by
  intro h
  have hcoord := congr_fun h e.2
  simp only [tip, ↓reduceIte] at hcoord
  have h01 : (0 : ZMod (l + 3)) = 1 := by
    have := congr_arg (fun z : ZMod (l + 3) => z - e.1 e.2) hcoord
    simpa using this
  have hv := congr_arg ZMod.val h01
  haveI : NeZero (l + 3) := ⟨by omega⟩
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
  omega

noncomputable def H_R (l : ℕ) : Mat l := ∑ e : E l, h_bond l e.1 (tip e)

lemma H_R_eq_map (l : ℕ) :
    H_R l = (FerroThermalTraceUniformBound.hamH l).map Complex.ofReal := by
  ext η ζ
  unfold H_R FerroThermalTraceUniformBound.hamH
  simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tip_eq_trace, h_bond_eq_map]; rfl

lemma H_R_herm (l : ℕ) : (H_R l).IsHermitian := by
  unfold Matrix.IsHermitian H_R
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ => (h_bond_herm l e.1 (tip e)).eq

lemma H_R_psd (l : ℕ) : (H_R l).PosSemidef := by
  unfold H_R
  exact Finset.sum_induction (fun e : E l => h_bond l e.1 (tip e))
    (fun M : Mat l => M.PosSemidef) (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
    fun e _ => h_bond_psd l e.1 (tip e)

noncomputable def L_op (l : ℕ) (a : Fin 3) : Mat l := ∑ x : X l, spinOp l x a

noncomputable def L_sq (l : ℕ) : Mat l := ∑ a : Fin 3, L_op l a * L_op l a

lemma L_op_herm (l : ℕ) (a : Fin 3) : (L_op l a).IsHermitian := by
  unfold Matrix.IsHermitian L_op
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => (spinOp_herm l x a).eq

lemma L_sq_herm (l : ℕ) : (L_sq l).IsHermitian := by
  unfold Matrix.IsHermitian L_sq
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, (L_op_herm l a).eq]

lemma L_sq_psd (l : ℕ) : (L_sq l).PosSemidef := by
  unfold L_sq
  refine Finset.sum_induction (fun a : Fin 3 => L_op l a * L_op l a)
    (fun M : Mat l => M.PosSemidef) (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun a _ => ?_
  have heq : L_op l a * L_op l a = (L_op l a)ᴴ * L_op l a := by rw [(L_op_herm l a).eq]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma L_op_comm_sigma (l : ℕ) (x : X l) (a b : Fin 3) :
    matComm (L_op l a) (sigma l x b) =
      Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • sigma l x c := by
  unfold matComm L_op
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single x]
  · unfold spinOp
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    change ((1 / 2 : ℝ) : ℂ) • matComm (sigma l x a) (sigma l x b) = _
    rw [sigma_comm_same, smul_smul]
    congr 1; push_cast; ring
  · intro y _ hyx
    unfold spinOp
    rw [Matrix.smul_mul, Matrix.mul_smul, sigma_comm_ne l hyx, sub_self]
  · intro h; exact absurd (Finset.mem_univ x) h

lemma L_op_comm_spinOp (l : ℕ) (x : X l) (a b : Fin 3) :
    matComm (L_op l a) (spinOp l x b) =
      Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • spinOp l x c := by
  unfold matComm spinOp
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  change ((1 / 2 : ℝ) : ℂ) • matComm (L_op l a) (sigma l x b) = _
  rw [L_op_comm_sigma, smul_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1; ring

lemma L_op_comm_L_op (l : ℕ) (a b : Fin 3) :
    matComm (L_op l a) (L_op l b) =
      Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • L_op l c := by
  unfold matComm
  have h1 : L_op l a * L_op l b - L_op l b * L_op l a =
      ∑ x : X l, (L_op l a * spinOp l x b - spinOp l x b * L_op l a) := by
    have hL : L_op l b = ∑ x : X l, spinOp l x b := rfl
    conv_lhs => rw [hL]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h1]
  calc ∑ x : X l, (L_op l a * spinOp l x b - spinOp l x b * L_op l a)
      = ∑ x : X l, Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • spinOp l x c :=
          Finset.sum_congr rfl fun x _ => L_op_comm_spinOp l x a b
    _ = Complex.I • ∑ c : Fin 3, (leviCivita a b c : ℂ) • ∑ x : X l, spinOp l x c := by
          rw [← Finset.smul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun c _ => (Finset.smul_sum).symm
    _ = _ := rfl

lemma P_perm_comm_L_op {l : ℕ} (σ : Equiv.Perm (X l)) (a : Fin 3) :
    P_perm σ * L_op l a = L_op l a * P_perm σ := by
  unfold L_op spinOp sigma
  rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ x : X l, P_perm σ * (((1 / 2 : ℝ) : ℂ) • siteOp l x (pauli2 a))
      = ∑ x : X l, (((1 / 2 : ℝ) : ℂ) • siteOp l (σ.symm x) (pauli2 a)) * P_perm σ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mul_smul, P_perm_mul_siteOp, Matrix.smul_mul]
    _ = ∑ y : X l, (((1 / 2 : ℝ) : ℂ) • siteOp l y (pauli2 a)) * P_perm σ :=
          Fintype.sum_equiv σ.symm _ _ fun _ => rfl

lemma h_bond_comm_L_op (l : ℕ) (x y : X l) (a : Fin 3) :
    h_bond l x y * L_op l a = L_op l a * h_bond l x y := by
  unfold h_bond P_swap
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, P_perm_comm_L_op]

lemma H_R_comm_L_op (l : ℕ) (a : Fin 3) :
    H_R l * L_op l a = L_op l a * H_R l := by
  unfold H_R
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => h_bond_comm_L_op l e.1 (tip e) a

lemma H_R_comm_L_sq (l : ℕ) : H_R l * L_sq l = L_sq l * H_R l := by
  unfold L_sq
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, H_R_comm_L_op, Matrix.mul_assoc, H_R_comm_L_op, ← Matrix.mul_assoc]

lemma L_op_comm_L_sq (l : ℕ) (a : Fin 3) :
    L_op l a * L_sq l = L_sq l * L_op l a := by
  have hcomm : matComm (L_op l a) (L_sq l) = 0 := by
    unfold matComm L_sq
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hterm : ∀ b : Fin 3, L_op l a * (L_op l b * L_op l b) - L_op l b * L_op l b * L_op l a =
        matComm (L_op l a) (L_op l b) * L_op l b + L_op l b * matComm (L_op l a) (L_op l b) := fun b => by
      unfold matComm; noncomm_ring
    simp_rw [hterm, L_op_comm_L_op, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← Finset.smul_sum]
    rw [Finset.sum_add_distrib]
    have hzero : (∑ b : Fin 3, ∑ c : Fin 3, (leviCivita a b c : ℂ) • (L_op l c * L_op l b)) +
        ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita a b c : ℂ) • (L_op l b * L_op l c) = 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun b c => (leviCivita a b c : ℂ) • (L_op l c * L_op l b))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [leviCivita_swap23 a c b, Complex.ofReal_neg, neg_smul, add_neg_cancel]
    rw [hzero, smul_zero]
  exact sub_eq_zero.mp hcomm

lemma casimir_sum_eq_L_sq (l : ℕ) :
    ((1 / 4 : ℝ) : ℂ) • ∑ x : X l, ∑ y : X l, (1 - P_swap l x y) =
      ((1 / 2 : ℝ) : ℂ) •
        (((((V l : ℝ) / 2 * ((V l : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : Mat l)) - L_sq l) := by
  have hterm : ∀ x y : X l, 1 - P_swap l x y =
      if x = y then 0
      else ((1 / 2 : ℝ) : ℂ) • (1 : Mat l) - (2 : ℂ) • ∑ a : Fin 3, spinOp l x a * spinOp l y a := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [P_swap_self]
    · rw [if_neg hxy]
      have hb := h_bond_eq_spin l hxy
      unfold h_bond at hb
      have h2 := congr_arg ((2 : ℂ) • ·) hb
      rw [smul_smul, show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, one_smul,
        smul_sub, smul_smul, show (2 : ℂ) * ((1 / 4 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring] at h2
      exact h2
  have hdiag : ∀ x : X l, ∑ a : Fin 3, spinOp l x a * spinOp l x a = ((3 / 4 : ℝ) : ℂ) • (1 : Mat l) := by
    intro x
    simp_rw [spinOp_sq, Fin.sum_univ_three, ← add_smul]
    congr 1; push_cast; ring
  have hsum_spin : ∑ x : X l, ∑ y : X l, ∑ a : Fin 3, spinOp l x a * spinOp l y a = L_sq l := by
    calc ∑ x : X l, ∑ y : X l, ∑ a : Fin 3, spinOp l x a * spinOp l y a
        = ∑ x : X l, ∑ a : Fin 3, ∑ y : X l, spinOp l x a * spinOp l y a :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ x : X l, ∑ y : X l, spinOp l x a * spinOp l y a := Finset.sum_comm
      _ = ∑ a : Fin 3, (∑ x : X l, spinOp l x a) * (∑ y : X l, spinOp l y a) :=
            Finset.sum_congr rfl fun a _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = L_sq l := rfl
  have hcardX : (Finset.univ : Finset (X l)).card = V l := by
    rw [Finset.card_univ]
    simp [X, V, ZMod.card]
  have htotal : ∑ x : X l, ∑ y : X l, (1 - P_swap l x y) =
      ∑ x : X l, ∑ y : X l,
        (((1 / 2 : ℝ) : ℂ) • (1 : Mat l) - (2 : ℂ) • ∑ a : Fin 3, spinOp l x a * spinOp l y a) +
      ∑ x : X l, (1 : Mat l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsplit : ∑ y : X l, (1 - P_swap l x y) =
        ∑ y : X l, ((((1 / 2 : ℝ) : ℂ) • (1 : Mat l) - (2 : ℂ) • ∑ a : Fin 3, spinOp l x a * spinOp l y a) +
          if x = y then (1 : Mat l) else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hterm x y]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl, if_pos rfl, hdiag x, smul_smul,
          show (2 : ℂ) * ((3 / 4 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring]
        ext η ζ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.zero_apply, smul_eq_mul]
        push_cast; ring
      · rw [if_neg hxy, if_neg hxy, add_zero]
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [htotal]
  have h1 : ∀ η ζ : Cfg l,
      (∑ x : X l, ∑ y : X l, (((1 / 2 : ℝ) : ℂ) • (1 : Mat l))) η ζ =
      (((V l : ℝ) * (V l : ℝ) / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ := fun η ζ => by
    rw [Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Finset.sum_const, hcardX, nsmul_eq_mul]
    push_cast; ring
  have h2 : ∀ η ζ : Cfg l,
      (∑ x : X l, (1 : Mat l)) η ζ = (V l : ℂ) * (1 : Mat l) η ζ := fun η ζ => by
    rw [Matrix.sum_apply]
    simp only [Finset.sum_const, hcardX, nsmul_eq_mul]
  ext η ζ
  have hsum_apply : (∑ x : X l, ∑ y : X l,
      (((1 / 2 : ℝ) : ℂ) • (1 : Mat l) - (2 : ℂ) • ∑ a : Fin 3, spinOp l x a * spinOp l y a)) η ζ =
      (((V l : ℝ) * (V l : ℝ) / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ - (2 : ℂ) * (L_sq l) η ζ := by
    have hLηζ : (L_sq l) η ζ = ∑ x : X l, ∑ y : X l, (∑ a : Fin 3, spinOp l x a * spinOp l y a) η ζ := by
      rw [← hsum_spin, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun x _ => Matrix.sum_apply _ _ _ _
    have hstep_sum : (∑ x : X l, ∑ y : X l,
        (((1 / 2 : ℝ) : ℂ) • (1 : Mat l) - (2 : ℂ) • ∑ a : Fin 3, spinOp l x a * spinOp l y a)) η ζ =
        ∑ x : X l, ∑ y : X l, (((1 / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ -
          (2 : ℂ) * (∑ a : Fin 3, spinOp l x a * spinOp l y a) η ζ) := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun y _ => by
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1' : ∑ x : X l, ∑ y : X l, ((1 / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ =
        (((V l : ℝ) * (V l : ℝ) / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ := by
      have h10 := h1 η ζ
      rw [Matrix.sum_apply] at h10
      have h11 : (∑ x : X l, (∑ y : X l, ((1 / 2 : ℝ) : ℂ) • (1 : Mat l)) η ζ) =
          ∑ x : X l, ∑ y : X l, ((1 / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.sum_apply]
        exact Finset.sum_congr rfl fun y _ => by rw [Matrix.smul_apply, smul_eq_mul]
      exact h11.symm.trans h10
    rw [hstep_sum]
    calc ∑ x : X l, ∑ y : X l, (((1 / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ -
            (2 : ℂ) * (∑ a : Fin 3, spinOp l x a * spinOp l y a) η ζ)
        = (∑ x : X l, ∑ y : X l, ((1 / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ) -
          ∑ x : X l, ∑ y : X l, (2 : ℂ) * (∑ a : Fin 3, spinOp l x a * spinOp l y a) η ζ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_sub_distrib _ _
      _ = (((V l : ℝ) * (V l : ℝ) / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ -
          (2 : ℂ) * ∑ x : X l, ∑ y : X l, (∑ a : Fin 3, spinOp l x a * spinOp l y a) η ζ := by
            rw [h1']
            refine congrArg ((((V l : ℝ) * (V l : ℝ) / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ - ·) ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
      _ = _ := by rw [← hLηζ]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  rw [hsum_apply, h2 η ζ]
  push_cast; ring

noncomputable def J_bond (l : ℕ) (x y : X l) (a : Fin 3) : Mat l :=
  ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita a b c : ℂ) • (spinOp l x b * spinOp l y c)

lemma J_bond_herm (l : ℕ) {x y : X l} (hxy : x ≠ y) (a : Fin 3) :
    (J_bond l x y a).IsHermitian := by
  unfold Matrix.IsHermitian J_bond
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (spinOp_herm l x b).eq, (spinOp_herm l y c).eq, spinOp_comm_ne l hxy.symm]
  simp

lemma J_bond_antisymm (l : ℕ) {x y : X l} (hxy : x ≠ y) (a : Fin 3) :
    J_bond l y x a = -J_bond l x y a := by
  unfold J_bond
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [leviCivita_swap23 a b c, Complex.ofReal_neg, neg_smul, spinOp_comm_ne l hxy.symm]

lemma h_bond_comm_spinOp_left (l : ℕ) {x y : X l} (hxy : x ≠ y) (a : Fin 3) :
    matComm (h_bond l x y) (spinOp l x a) = -(Complex.I • J_bond l x y a) := by
  unfold matComm
  rw [h_bond_eq_spin l hxy]
  have h1 : (((1 / 4 : ℝ) : ℂ) • (1 : Mat l) - ∑ c : Fin 3, spinOp l x c * spinOp l y c) * spinOp l x a -
      spinOp l x a * (((1 / 4 : ℝ) : ℂ) • (1 : Mat l) - ∑ c : Fin 3, spinOp l x c * spinOp l y c) =
      - ∑ c : Fin 3, matComm (spinOp l x c) (spinOp l x a) * spinOp l y c := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Finset.sum_mul, Finset.mul_sum]
    have hcomm : ∑ c : Fin 3, spinOp l x c * spinOp l y c * spinOp l x a -
        ∑ c : Fin 3, spinOp l x a * (spinOp l x c * spinOp l y c) =
        ∑ c : Fin 3, matComm (spinOp l x c) (spinOp l x a) * spinOp l y c := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold matComm
      rw [Matrix.mul_assoc, spinOp_comm_ne l hxy.symm c a, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.sub_mul]
    ext η ζ
    have hce := congr_fun (congr_fun hcomm η) ζ
    simp only [Matrix.sub_apply, Matrix.neg_apply] at hce ⊢
    linear_combination -hce
  rw [h1]
  have h2 : ∑ c : Fin 3, matComm (spinOp l x c) (spinOp l x a) * spinOp l y c =
      Complex.I • J_bond l x y a := by
    have hstep : ∀ c : Fin 3, matComm (spinOp l x c) (spinOp l x a) * spinOp l y c =
        Complex.I • ∑ b : Fin 3, (leviCivita c a b : ℂ) • (spinOp l x b * spinOp l y c) := fun c => by
      rw [spinOp_comm_same, Matrix.smul_mul, Finset.sum_mul]
      refine congrArg (Complex.I • ·) ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul]
    ext η ζ
    unfold J_bond
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    have hL : ∑ c : Fin 3, (matComm (spinOp l x c) (spinOp l x a) * spinOp l y c) η ζ =
        ∑ c : Fin 3, Complex.I * ∑ b : Fin 3, (leviCivita c a b : ℂ) * (spinOp l x b * spinOp l y c) η ζ := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hstep c, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
      refine congrArg (Complex.I * ·) ?_
      exact Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_apply, smul_eq_mul]
    have hR : ∑ b : Fin 3, (∑ c : Fin 3, (leviCivita a b c : ℂ) • (spinOp l x b * spinOp l y c)) η ζ =
        ∑ b : Fin 3, ∑ c : Fin 3, (leviCivita a b c : ℂ) * (spinOp l x b * spinOp l y c) η ζ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.smul_apply, smul_eq_mul]
    rw [hL, hR, ← Finset.mul_sum]
    refine congrArg (Complex.I * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← leviCivita_cyclic a b c, ← leviCivita_cyclic b c a]
  rw [h2]

lemma h_bond_comm_spinOp_right (l : ℕ) {x y : X l} (hxy : x ≠ y) (a : Fin 3) :
    matComm (h_bond l x y) (spinOp l y a) = Complex.I • J_bond l x y a := by
  have hsym : h_bond l x y = h_bond l y x := by unfold h_bond; rw [P_swap_symm]
  rw [hsym, h_bond_comm_spinOp_left l hxy.symm a, J_bond_antisymm l hxy a, smul_neg, neg_neg]

lemma J_bond_eq_swap (l : ℕ) {x y : X l} (hxy : x ≠ y) (a : Fin 3) :
    J_bond l x y a = (Complex.I / 2) • ((spinOp l x a - spinOp l y a) * P_swap l x y) := by
  have hcomm := h_bond_comm_spinOp_left l hxy a
  have h1 : matComm (h_bond l x y) (spinOp l x a) =
      ((1 / 2 : ℝ) : ℂ) • ((spinOp l x a - spinOp l y a) * P_swap l x y) := by
    unfold matComm h_bond
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, P_swap_mul_spinOp_left, Matrix.sub_mul]
    ext η ζ
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1] at hcomm
  ext η ζ
  have hc := congr_fun (congr_fun hcomm η) ζ
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hc ⊢
  push_cast at hc ⊢
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have hm := congr_arg (Complex.I * ·) hc
  linear_combination -hm + (J_bond l x y a η ζ) * hI2

lemma J_bond_opNorm_le (l : ℕ) {x y : X l} (hxy : x ≠ y) (a : Fin 3) :
    opNorm (J_bond l x y a) ≤ 1 / 2 := by
  rw [J_bond_eq_swap l hxy a, opNorm_smul]
  have hP : (P_swap l x y) * (P_swap l x y)ᴴ = 1 := by
    rw [(P_swap_herm l x y).eq, P_swap_sq]
  rw [opNorm_unitary_mul_right _ _ hP]
  have hnorm_c : ‖Complex.I / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I]; norm_num
  have hsub : opNorm (spinOp l x a - spinOp l y a) ≤ 1 := by
    have h1 := opNorm_sub_le (spinOp l x a) (spinOp l y a)
    linarith [spinOp_opNorm_le l x a, spinOp_opNorm_le l y a]
  rw [hnorm_c]; linarith

lemma H_R_comm_spinOp (l : ℕ) (x : X l) (a : Fin 3) :
    matComm (H_R l) (spinOp l x a) =
      Complex.I • ∑ e ∈ Finset.univ.filter (fun e : E l => tip e = x), J_bond l e.1 (tip e) a -
      Complex.I • ∑ e ∈ Finset.univ.filter (fun e : E l => e.1 = x), J_bond l e.1 (tip e) a := by
  unfold matComm H_R
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ e : E l,
      h_bond l e.1 (tip e) * spinOp l x a - spinOp l x a * h_bond l e.1 (tip e) =
      (if tip e = x then Complex.I • J_bond l e.1 (tip e) a else 0) -
      (if e.1 = x then Complex.I • J_bond l e.1 (tip e) a else 0) := fun e => by
    have hne : e.1 ≠ tip e := site_ne_tip e
    by_cases h1 : e.1 = x
    · have h2 : tip e ≠ x := fun ht => hne (h1.trans ht.symm)
      rw [if_neg h2, if_pos h1, zero_sub, ← h1]
      exact h_bond_comm_spinOp_left l hne a
    · by_cases h2 : tip e = x
      · rw [if_pos h2, if_neg h1, sub_zero, ← h2]
        exact h_bond_comm_spinOp_right l hne a
      · rw [if_neg h2, if_neg h1, sub_self]
        have hPcomm : P_swap l e.1 (tip e) * spinOp l x a = spinOp l x a * P_swap l e.1 (tip e) := by
          unfold P_swap spinOp sigma
          rw [Matrix.mul_smul, Matrix.smul_mul, P_perm_mul_siteOp, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
        unfold h_bond
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hPcomm, sub_self]
  ext η ζ
  rw [Matrix.sum_apply]
  have hsub : ∑ e : E l, (h_bond l e.1 (tip e) * spinOp l x a - spinOp l x a * h_bond l e.1 (tip e)) η ζ =
      (∑ e : E l, if tip e = x then Complex.I * J_bond l e.1 (tip e) a η ζ else 0) -
      (∑ e : E l, if e.1 = x then Complex.I * J_bond l e.1 (tip e) a η ζ else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hterm e, Matrix.sub_apply]
    congr 1
    · split_ifs <;> simp [Matrix.smul_apply, smul_eq_mul]
    · split_ifs <;> simp [Matrix.smul_apply, smul_eq_mul]
  rw [hsub, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum, Finset.mul_sum]

noncomputable def rot2 (v : Fin 3 → ℝ) : Mat2 :=
  let r := Real.sqrt (∑ a : Fin 3, v a ^ 2)
  if r = 0 then mat2One
  else fun b1 b2 =>
    (Real.cos (r / 2) : ℂ) * mat2One b1 b2 +
    Complex.I * ((Real.sin (r / 2) / r : ℝ) : ℂ) * ∑ a : Fin 3, (v a : ℂ) * pauli2 a b1 b2

noncomputable def rotU (l : ℕ) (x : X l) (v : Fin 3 → ℝ) : Mat l :=
  siteOp l x (rot2 v)

noncomputable def rodrigues (v w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r := Real.sqrt (∑ a : Fin 3, v a ^ 2)
  if r = 0 then w
  else
    let vw := ∑ a : Fin 3, v a * w a
    fun c =>
      Real.cos r * w c +
      ((1 - Real.cos r) / r ^ 2 * vw) * v c -
      (Real.sin r / r) * ∑ a : Fin 3, ∑ b : Fin 3, leviCivita a b c * v a * w b

lemma rot2_dag (v : Fin 3 → ℝ) : mat2Dag (rot2 v) = rot2 (fun a => -v a) := by
  have hr : Real.sqrt (∑ a : Fin 3, (-v a) ^ 2) = Real.sqrt (∑ a : Fin 3, v a ^ 2) := by
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  unfold rot2 mat2Dag
  dsimp only
  rw [hr]
  split_ifs with h0
  · funext b1 b2; cases b1 <;> cases b2 <;> simp [mat2One]
  · funext b1 b2
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_sum, map_mul, Complex.ofReal_neg]
    have h1 : starRingEnd ℂ (mat2One b2 b1) = mat2One b1 b2 := by
      cases b1 <;> cases b2 <;> simp [mat2One]
    have hp : ∀ a : Fin 3, starRingEnd ℂ (pauli2 a b2 b1) = pauli2 a b1 b2 := fun a => by
      have := congr_fun (congr_fun (pauli2_dag a) b1) b2
      simpa [mat2Dag, Complex.star_def] using this
    rw [h1]
    simp_rw [hp, neg_mul, Finset.sum_neg_distrib]
    ring

lemma pauliDot2_sq (v : Fin 3 → ℝ) (b1 b2 : Bool) :
    mat2Mul (fun a1 a2 => ∑ a : Fin 3, (v a : ℂ) * pauli2 a a1 a2)
            (fun a1 a2 => ∑ a : Fin 3, (v a : ℂ) * pauli2 a a1 a2) b1 b2 =
      ((∑ a : Fin 3, v a ^ 2 : ℝ) : ℂ) * mat2One b1 b2 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  cases b1 <;> cases b2
  · simp [mat2Mul, mat2One, Fin.sum_univ_three, pauli2]; linear_combination -(v 1 : ℂ) ^ 2 * hI
  · simp [mat2Mul, mat2One, Fin.sum_univ_three, pauli2]; ring
  · simp [mat2Mul, mat2One, Fin.sum_univ_three, pauli2]; ring
  · simp [mat2Mul, mat2One, Fin.sum_univ_three, pauli2]; linear_combination -(v 1 : ℂ) ^ 2 * hI

lemma rot2_unitary (v : Fin 3 → ℝ) : mat2Mul (mat2Dag (rot2 v)) (rot2 v) = mat2One := by
  rw [rot2_dag]
  have hr : Real.sqrt (∑ a : Fin 3, (-v a) ^ 2) = Real.sqrt (∑ a : Fin 3, v a ^ 2) := by
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  set r := Real.sqrt (∑ a : Fin 3, v a ^ 2) with hr_def
  have hnn : 0 ≤ ∑ a : Fin 3, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (v a)
  have hrsq : r ^ 2 = ∑ a : Fin 3, v a ^ 2 := Real.sq_sqrt hnn
  unfold rot2
  dsimp only
  rw [hr, ← hr_def]
  by_cases h0 : r = 0
  · rw [if_pos h0, if_pos h0, mat2Mul_one_left]
  · rw [if_neg h0, if_neg h0]
    set c : ℂ := (Real.cos (r / 2) : ℂ)
    set s : ℂ := ((Real.sin (r / 2) / r : ℝ) : ℂ)
    set P : Mat2 := fun b1 b2 => ∑ a : Fin 3, (v a : ℂ) * pauli2 a b1 b2
    have hPneg : ∀ a1 a2, ∑ a : Fin 3, ((-v a : ℝ) : ℂ) * pauli2 a a1 a2 = -P a1 a2 := fun a1 a2 => by
      dsimp only [P]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_neg, neg_mul]
    have hP2 : ∀ b1 b2, mat2Mul P P b1 b2 = ((r ^ 2 : ℝ) : ℂ) * mat2One b1 b2 := fun b1 b2 => by
      rw [hrsq]; exact pauliDot2_sq v b1 b2
    have hcs : c ^ 2 + s ^ 2 * ((r ^ 2 : ℝ) : ℂ) = 1 := by
      dsimp only [c, s]
      have h1 : Real.cos (r / 2) ^ 2 + (Real.sin (r / 2) / r) ^ 2 * r ^ 2 = 1 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
        exact Real.cos_sq_add_sin_sq (r / 2)
      exact_mod_cast h1
    funext b1 b2
    have hmul : mat2Mul
        (fun a1 a2 => c * mat2One a1 a2 + Complex.I * s * ∑ a : Fin 3, ((-v a : ℝ) : ℂ) * pauli2 a a1 a2)
        (fun a1 a2 => c * mat2One a1 a2 + Complex.I * s * P a1 a2) b1 b2 =
        (c ^ 2 - (Complex.I * s) ^ 2 * ((r ^ 2 : ℝ) : ℂ)) * mat2One b1 b2 := by
      have hP2' := hP2 b1 b2
      unfold mat2Mul at hP2' ⊢
      dsimp only
      rw [hPneg b1 true, hPneg b1 false]
      have h1t : mat2One b1 true * mat2One true b2 + mat2One b1 false * mat2One false b2 = mat2One b1 b2 :=
        congr_fun (congr_fun (mat2Mul_one_left mat2One) b1) b2
      have hPt : mat2One b1 true * P true b2 + mat2One b1 false * P false b2 = P b1 b2 :=
        congr_fun (congr_fun (mat2Mul_one_left P) b1) b2
      have htP : P b1 true * mat2One true b2 + P b1 false * mat2One false b2 = P b1 b2 :=
        congr_fun (congr_fun (mat2Mul_one_right P) b1) b2
      linear_combination (c ^ 2) * h1t + (Complex.I * c * s) * hPt - (Complex.I * c * s) * htP -
        ((Complex.I * s) ^ 2) * hP2'
    rw [hmul]
    have hcoef : c ^ 2 - (Complex.I * s) ^ 2 * ((r ^ 2 : ℝ) : ℂ) = 1 := by
      rw [mul_pow, Complex.I_sq]
      linear_combination hcs
    rw [hcoef, one_mul]

lemma rot2_unitary_right (v : Fin 3 → ℝ) : mat2Mul (rot2 v) (mat2Dag (rot2 v)) = mat2One := by
  have h := rot2_unitary (fun a => -v a)
  rw [rot2_dag] at h
  have hneg : (fun a => - -v a) = v := funext fun a => neg_neg (v a)
  rw [hneg, ← rot2_dag] at h
  exact h

lemma rotU_eq_lin (l : ℕ) (x : X l) (v : Fin 3 → ℝ) :
    rotU l x v =
      let r := Real.sqrt (∑ a : Fin 3, v a ^ 2)
      if r = 0 then 1
      else (Real.cos (r / 2) : ℂ) • 1 +
        (Complex.I * ((Real.sin (r / 2) / r : ℝ) : ℂ)) • sigmaDot l x v := by
  unfold rotU rot2
  dsimp only
  split_ifs with h0
  · exact siteOp_one l x
  · ext η ζ
    simp only [siteOp, Matrix.add_apply, Matrix.smul_apply, sigmaDot, Matrix.sum_apply, sigma,
      smul_eq_mul, Matrix.one_apply]
    by_cases h : ∀ y, y ≠ x → η y = ζ y
    · rw [if_pos h]
      simp only [if_pos h]
      have h1 : (if η = ζ then (1 : ℂ) else 0) = mat2One (η x) (ζ x) := by
        unfold mat2One
        by_cases hx : η x = ζ x
        · have heq : η = ζ := funext fun y => if hy : y = x then hy ▸ hx else h y hy
          simp [heq, hx]
        · have hne : η ≠ ζ := fun heq => hx (congr_fun heq x)
          simp [hne, hx]
      rw [h1]
    · rw [if_neg h]
      have hne : η ≠ ζ := fun heq => h (fun y _ => congr_fun heq y)
      simp [hne, if_neg h]

lemma rotU_dag (l : ℕ) (x : X l) (v : Fin 3 → ℝ) :
    (rotU l x v)ᴴ = rotU l x (fun a => -v a) := by
  unfold rotU
  rw [siteOp_conjTranspose, rot2_dag]

lemma rotU_unitary (l : ℕ) (x : X l) (v : Fin 3 → ℝ) :
    (rotU l x v)ᴴ * rotU l x v = 1 := by
  unfold rotU
  rw [siteOp_conjTranspose, siteOp_mul_same, rot2_unitary, siteOp_one]

lemma rotU_unitary_right (l : ℕ) (x : X l) (v : Fin 3 → ℝ) :
    rotU l x v * (rotU l x v)ᴴ = 1 := by
  unfold rotU
  rw [siteOp_conjTranspose, siteOp_mul_same, rot2_unitary_right, siteOp_one]

lemma rotU_conj_sigmaDot (l : ℕ) (x : X l) (v w : Fin 3 → ℝ) :
    rotU l x v * sigmaDot l x w * (rotU l x v)ᴴ = sigmaDot l x (rodrigues v w) := by
  set r := Real.sqrt (∑ a : Fin 3, v a ^ 2)
  have hnn : 0 ≤ ∑ a : Fin 3, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (v a)
  have hrsq : r ^ 2 = ∑ a : Fin 3, v a ^ 2 := Real.sq_sqrt hnn
  unfold rodrigues
  dsimp only
  by_cases h0 : r = 0
  · rw [if_pos h0, rotU_dag, rotU_eq_lin, rotU_eq_lin]
    have hneg : Real.sqrt (∑ a : Fin 3, (-v a) ^ 2) = r := by
      congr 1; exact Finset.sum_congr rfl fun a _ => by ring
    dsimp only
    rw [hneg, if_pos h0, if_pos h0, Matrix.one_mul, Matrix.mul_one]
  · rw [if_neg h0, rotU_dag, rotU_eq_lin, rotU_eq_lin]
    have hneg : Real.sqrt (∑ a : Fin 3, (-v a) ^ 2) = r := by
      congr 1; exact Finset.sum_congr rfl fun a _ => by ring
    dsimp only
    rw [hneg, if_neg h0, if_neg h0]
    have hneg_dot : sigmaDot l x (fun a => -v a) = -sigmaDot l x v := by
      unfold sigmaDot
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_neg, neg_smul]
    rw [hneg_dot, smul_neg]
    set c : ℂ := (Real.cos (r / 2) : ℂ)
    set s : ℂ := ((Real.sin (r / 2) / r : ℝ) : ℂ)
    set Vm : Mat l := sigmaDot l x v
    set Wm : Mat l := sigmaDot l x w
    set vw : ℝ := ∑ a : Fin 3, v a * w a
    set cr : Fin 3 → ℝ := fun k => ∑ a : Fin 3, ∑ b : Fin 3, leviCivita a b k * v a * w b
    have hVW : Vm * Wm = (vw : ℂ) • (1 : Mat l) + Complex.I • sigmaDot l x cr :=
      sigmaDot_mul l x v w
    have hWV : Wm * Vm = (vw : ℂ) • (1 : Mat l) - Complex.I • sigmaDot l x cr := by
      rw [sigmaDot_mul l x w v]
      have hdot : ∑ a : Fin 3, w a * v a = vw := Finset.sum_congr rfl fun a _ => mul_comm _ _
      have hcr : (fun k => ∑ a : Fin 3, ∑ b : Fin 3, leviCivita a b k * w a * v b) = fun k => -cr k := by
        funext k
        dsimp only [cr]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [leviCivita_swap12 a b k]; ring
      have hneg_cr : sigmaDot l x (fun k => -cr k) = -sigmaDot l x cr := by
        unfold sigmaDot
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [Complex.ofReal_neg, neg_smul]
      rw [hdot, hcr, hneg_cr, smul_neg, sub_eq_add_neg]
    have hV2 : Vm * Vm = ((r ^ 2 : ℝ) : ℂ) • (1 : Mat l) := by
      rw [sigmaDot_sq, ← hrsq]
    have hVWV : Vm * Wm * Vm = (2 * (vw : ℂ)) • Vm - ((r ^ 2 : ℝ) : ℂ) • Wm := by
      have hsum : Vm * Wm + Wm * Vm = (2 * (vw : ℂ)) • (1 : Mat l) := by
        rw [hVW, hWV]
        ext η ζ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      calc Vm * Wm * Vm
          = (Vm * Wm + Wm * Vm) * Vm - Wm * (Vm * Vm) := by
              rw [Matrix.add_mul, Matrix.mul_assoc Wm Vm Vm]
              ext η ζ
              simp only [Matrix.add_apply, Matrix.sub_apply]
              ring
        _ = ((2 * (vw : ℂ)) • (1 : Mat l)) * Vm - Wm * (((r ^ 2 : ℝ) : ℂ) • (1 : Mat l)) := by
              rw [hsum, hV2]
        _ = (2 * (vw : ℂ)) • Vm - ((r ^ 2 : ℝ) : ℂ) • Wm := by
              rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    have hexpand : (c • (1 : Mat l) + (Complex.I * s) • Vm) * Wm *
        (c • (1 : Mat l) + -((Complex.I * s) • Vm)) =
        (c ^ 2 - s ^ 2 * ((r ^ 2 : ℝ) : ℂ)) • Wm +
        (2 * s ^ 2 * (vw : ℂ)) • Vm -
        (2 * c * s) • sigmaDot l x cr := by
      have hsub1 : Vm * Wm - Wm * Vm = (2 * Complex.I) • sigmaDot l x cr := by
        rw [hVW, hWV]
        ext η ζ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hstep1 : (c • (1 : Mat l) + (Complex.I * s) • Vm) * Wm *
          (c • (1 : Mat l) + -((Complex.I * s) • Vm)) =
          (c ^ 2) • Wm + (Complex.I * c * s) • (Vm * Wm - Wm * Vm) -
          ((Complex.I * s) ^ 2) • (Vm * Wm * Vm) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.mul_assoc]
        ext η ζ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      rw [hstep1, hsub1, hVWV]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ext η ζ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hII : Complex.I * Complex.I = -1 := by rw [← sq, hI2]
      linear_combination
        (2 * c * s * (sigmaDot l x cr) η ζ -
          s ^ 2 * (2 * (vw : ℂ) * Vm η ζ - ((r ^ 2 : ℝ) : ℂ) * Wm η ζ)) * hII
    rw [hexpand]
    have hcos_eq : c ^ 2 - s ^ 2 * ((r ^ 2 : ℝ) : ℂ) = (Real.cos r : ℂ) := by
      dsimp only [c, s]
      have h1 : Real.cos (r / 2) ^ 2 - (Real.sin (r / 2) / r) ^ 2 * r ^ 2 = Real.cos r := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
        have h2 := Real.cos_two_mul' (r / 2)
        rw [show 2 * (r / 2) = r by ring] at h2
        linarith
      exact_mod_cast h1
    have h1mc_eq : 2 * s ^ 2 * (vw : ℂ) = (((1 - Real.cos r) / r ^ 2 * vw : ℝ) : ℂ) := by
      dsimp only [s]
      have h1 : 2 * (Real.sin (r / 2) / r) ^ 2 * vw = (1 - Real.cos r) / r ^ 2 * vw := by
        have h2 := Real.cos_two_mul' (r / 2)
        have h3 := Real.cos_sq_add_sin_sq (r / 2)
        rw [show 2 * (r / 2) = r by ring] at h2
        have hsin : 2 * Real.sin (r / 2) ^ 2 = 1 - Real.cos r := by linarith
        rw [div_pow, show 2 * (Real.sin (r / 2) ^ 2 / r ^ 2) * vw =
          (2 * Real.sin (r / 2) ^ 2) / r ^ 2 * vw by ring, hsin]
      exact_mod_cast h1
    have hsin_eq : 2 * c * s = ((Real.sin r / r : ℝ) : ℂ) := by
      dsimp only [c, s]
      have h1 : 2 * Real.cos (r / 2) * (Real.sin (r / 2) / r) = Real.sin r / r := by
        have h2 := Real.sin_two_mul (r / 2)
        rw [show 2 * (r / 2) = r by ring] at h2
        rw [show 2 * Real.cos (r / 2) * (Real.sin (r / 2) / r) =
          (2 * Real.sin (r / 2) * Real.cos (r / 2)) / r by ring, ← h2]
      exact_mod_cast h1
    rw [hcos_eq, h1mc_eq, hsin_eq]
    ext η ζ
    dsimp only [Wm, Vm, cr]
    unfold sigmaDot
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply,
      Matrix.sum_apply]
    have hms1 : (Real.cos r : ℂ) * ∑ k : Fin 3, ((w k : ℂ) • sigma l x k) η ζ =
        ∑ k : Fin 3, (Real.cos r : ℂ) * ((w k : ℂ) • sigma l x k) η ζ := Finset.mul_sum _ _ _
    have hms2 : (((1 - Real.cos r) / r ^ 2 * vw : ℝ) : ℂ) * ∑ k : Fin 3, ((v k : ℂ) • sigma l x k) η ζ =
        ∑ k : Fin 3, (((1 - Real.cos r) / r ^ 2 * vw : ℝ) : ℂ) * ((v k : ℂ) • sigma l x k) η ζ :=
      Finset.mul_sum _ _ _
    have hms3 : ((Real.sin r / r : ℝ) : ℂ) * ∑ k : Fin 3,
        (((∑ a : Fin 3, ∑ b : Fin 3, leviCivita a b k * v a * w b : ℝ) : ℂ) • sigma l x k) η ζ =
        ∑ k : Fin 3, ((Real.sin r / r : ℝ) : ℂ) *
          (((∑ a : Fin 3, ∑ b : Fin 3, leviCivita a b k * v a * w b : ℝ) : ℂ) • sigma l x k) η ζ :=
      Finset.mul_sum _ _ _
    rw [hms1, hms2, hms3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    push_cast; ring

end SpinOps

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
