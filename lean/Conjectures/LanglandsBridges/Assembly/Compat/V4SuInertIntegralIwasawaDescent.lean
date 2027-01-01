/- Adapted from Conjectures.LanglandsBridges.V4SuInertIntegralIwasawaDescent by lucifer-st, goldbach-proofs 205edc870ce7 (Apache-2.0).
   Renamed declarations for simultaneous SL and SU imports. -/
import Mathlib
/- Adapted from goldbach-proofs, Apache-2.0.
   V3SplitGlValuationFlagIwasawa, evelynshiao, d625d8c2b2.
   V4SlTwistedSphericalWhittakerDetection Defs and Iwa, bangbangcow, e1033b80ae.
   The new argument corrects the triangular factor using trace-one iteration. -/
namespace V4SuCompatTW
abbrev G (F : Type) [Field F] (n : ℕ) := (Matrix (Fin n) (Fin n) F)ˣ
variable {F : Type} [Field F] {n : ℕ}
def K (O : ValuationSubring F) (k : G F n) : Prop :=
  ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
def N (u : G F n) : Prop := (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
noncomputable def θ (ψ : F → ℂˣ) (u : G F n) : ℂˣ := ψ (∑ i : Fin n, ∑ j : Fin n,
  if i.val + 1 = j.val then u.val i j else 0)
noncomputable def D (ϖ : Fˣ) (a : Fin n → ℤ) : G F n :=
  ⟨Matrix.diagonal (fun i => (↑(ϖ ^ a i) : F)), Matrix.diagonal (fun i => (↑((ϖ ^ a i)⁻¹) : F)),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact (ϖ ^ a i).val_inv,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact (ϖ ^ a i).inv_val⟩
def tail (a : Fin n → ℤ) (r : ℕ) : ℤ :=
  ∑ i : Fin n, if n ≤ i.val + r then a i else 0
end V4SuCompatTW
namespace V4SuCompatInert
open V4SuCompatTW
open Matrix hiding zpow_neg zpow_add zpow_sub mul_inv_rev
variable {E : Type} [Field E] {n : ℕ}

def J (E : Type) [Field E] (n : ℕ) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => if i.val+j.val+1=n then (-1:E)^i.val else 0

def U (σ : E ≃+* E) (g : G E n) : Prop :=
  (g.val.map σ).transpose * J E n * g.val = J E n

def symm (a : Fin n → ℤ) := ∀ i, a i.rev = -a i

lemma U_mul {σ : E ≃+* E} {g h : G E n} (hg : U σ g) (hh : U σ h) : U σ (g*h) := by
  unfold U at *
  rw [Units.val_mul,Matrix.map_mul,transpose_mul,mul_assoc,mul_assoc,
    ← mul_assoc (g.val.map σ).transpose,← mul_assoc _ g.val,hg,← mul_assoc]
  exact hh

lemma U_one (σ : E ≃+* E) : U σ (1 : G E n) := by
  unfold U
  rw [Units.val_one,Matrix.map_one σ (map_zero _) (map_one _),transpose_one,one_mul,mul_one]

lemma fixed_power {σ : E ≃+* E} {ϖ : Eˣ} (hp : σ ϖ.val = ϖ.val) (z : ℤ) :
    σ ((ϖ ^ z : Eˣ).val) = (ϖ ^ z : Eˣ).val := by
  rw [Units.val_zpow_eq_zpow_val,map_zpow₀,hp]

lemma U_diag {σ : E ≃+* E} {ϖ : Eˣ} (hp : σ ϖ.val = ϖ.val)
    {a : Fin n → ℤ} (ha : symm a) : U σ (D ϖ a) := by
  unfold U
  have h : ((D ϖ a).val.map σ).transpose = (D ϖ a).val := by
    ext i j
    simp only [D,transpose_apply,map_apply,diagonal_apply]
    by_cases hij : i = j
    · subst j; simp only [ite_true,fixed_power hp]
    simp [hij,Ne.symm hij]
  rw [h]
  ext i j
  simp only [D,Matrix.mul_diagonal,Matrix.diagonal_mul,J,of_apply]
  split
  · next eq =>
      have hji : j = i.rev := by ext; simp [Fin.val_rev]; omega
      rw [hji,ha i,zpow_neg]
      have : (ϖ ^ a i).val * ((ϖ ^ a i)⁻¹).val = 1 := (ϖ ^ a i).val_inv
      rw [mul_right_comm,this,one_mul]
  simp

abbrev M (E : Type) (n : ℕ) := Matrix (Fin n) (Fin n) E
variable (σ : E ≃+* E)

def dag (X : M E n) : M E n := of fun i j =>
  ((-1:E)^i.rev.val * (-1:E)^j.rev.val) * σ (X j.rev i.rev)

lemma leftJ (X : M E n) (i j : Fin n) :
    (J E n * X) i j = (-1:E)^i.val * X i.rev j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i.rev]
  · simp only [J,of_apply,if_pos (show i.val+i.rev.val+1=n by simp [Fin.val_rev]; omega)]
  · intro k _ h
    simp [J,show i.val+k.val+1 ≠ n by intro e; apply h; ext; simp [Fin.val_rev]; omega]
  simp

lemma Jinj (X Y : M E n) (h : J E n * X = J E n * Y) : X = Y := by
  ext i j
  have v := congrArg (fun Z : M E n => Z i.rev j) h
  simp only [leftJ,Fin.rev_rev] at v
  exact mul_left_cancel₀ (by simp) v

lemma dag_rule (X : M E n) : J E n * dag σ X = (X.map σ).transpose * J E n := by
  ext i j
  rw [leftJ,Matrix.mul_apply,Finset.sum_eq_single j.rev]
  · have hh : (-1:E)^i.val * (-1:E)^i.val = 1 := by rw [← mul_pow]; simp
    simp only [J,dag,of_apply,Fin.rev_rev,transpose_apply,map_apply,
      if_pos (show j.rev.val+j.val+1=n by simp [Fin.val_rev]; omega)]
    rw [← mul_assoc,← mul_assoc,hh,one_mul,mul_comm]
  · intro k _ h
    simp [J,show k.val+j.val+1 ≠ n by intro e; apply h; ext; simp [Fin.val_rev]; omega]
  simp

lemma dag_mul (X Y : M E n) : dag σ (X * Y) = dag σ Y * dag σ X := by
  apply Jinj
  rw [dag_rule,Matrix.map_mul,transpose_mul,← mul_assoc (J E n),dag_rule,
    mul_assoc _ (J E n),dag_rule,mul_assoc]

lemma dag_one : dag σ (1 : M E n) = 1 := by
  apply Jinj
  rw [dag_rule,Matrix.map_one σ (map_zero _) (map_one _),transpose_one,one_mul,mul_one]

lemma dag_sub (X Y : M E n) : dag σ (X - Y) = dag σ X - dag σ Y := by
  ext i j
  simp [dag,mul_sub]

lemma dag_smul (c : E) (X : M E n) : dag σ (c • X) = σ c • dag σ X := by
  ext i j
  simp [dag,mul_left_comm]

lemma dag_twice (hs : ∀ x, σ (σ x) = x) (X : M E n) : dag σ (dag σ X) = X := by
  ext i j
  have hh : i.rev.val+j.rev.val+(j.val+i.val) = n-1+(n-1) := by simp [Fin.val_rev];omega
  simp only [dag,of_apply,Fin.rev_rev,map_mul,map_pow,map_neg,map_one,hs]
  rw [← mul_assoc,← pow_add,← pow_add,← pow_add,hh,pow_add,← mul_pow]
  simp



def high (d : ℕ) (X : M E n) := ∀ i j, j.val < i.val+d → X i j = 0
variable {σ}
lemma high.sub {X Y : M E n} {d : ℕ} (hx : high d X) (hy : high d Y) :
    high d (X-Y) := by
  intro i j h
  rw [Matrix.sub_apply,hx i j h,hy i j h,sub_zero]

lemma high.add {X Y : M E n} {d : ℕ} (hx : high d X) (hy : high d Y) :
    high d (X+Y) := by
  intro i j h
  rw [Matrix.add_apply,hx i j h,hy i j h,add_zero]

lemma high.mul {X Y : M E n} {d e : ℕ} (hx : high d X) (hy : high e Y) :
    high (d+e) (X*Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases t : k.val < i.val + d
  · rw [hx i k t,zero_mul]
  rw [hy k j (by omega),mul_zero]

lemma high.flip {X : M E n} {d : ℕ} (hx : high d X) (σ : E ≃+* E) :
    high d (dag σ X) := by
  intro i j h
  simp only [dag,of_apply,hx j.rev i.rev (by simp [Fin.val_rev]; omega),map_zero,mul_zero]

lemma high.scale {X : M E n} {d : ℕ} (hx : high d X) (c : E) :
    high d (c • X) := by
  intro i j h
  rw [Matrix.smul_apply,hx i j h,smul_zero]

lemma high.weaken {X : M E n} {d e : ℕ} (hx : high d X) (h : e ≤ d) :
    high e X := fun i j t => hx i j (by omega)

def step (σ : E ≃+* E) (c : E) (Z X : M E n) := c • (Z - dag σ X * X)

lemma contract (σ : E ≃+* E) (c : E) (Z : M E n) {X Y : M E n}
    (hx : high 1 X) (hy : high 1 Y) {d : ℕ} (h : high d (X - Y)) :
    high (d+1) (step σ c Z X - step σ c Z Y) := by
  unfold step
  rw [← smul_sub,show (Z - dag σ X * X) - (Z - dag σ Y * Y) =
    0 - (dag σ (X-Y)*X + dag σ Y*(X-Y)) by rw [dag_sub,sub_mul,mul_sub]; abel]
  have h₂ := (hy.flip σ).mul h
  rw [Nat.add_comm 1 d] at h₂
  exact (high.sub (fun _ _ _ => rfl) (((h.flip σ).mul hx).add h₂)).scale c

def approx (σ : E ≃+* E) (c : E) (Z : M E n) : ℕ → M E n
| 0 => 0
| k+1 => step σ c Z (approx σ c Z k)

lemma approx_high (σ : E ≃+* E) (c : E) {Z : M E n} (hz : high 1 Z) (k : ℕ) :
    high 1 (approx σ c Z k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih => exact (hz.sub (((ih.flip σ).mul ih).weaken (by decide))).scale c

lemma fixed_point (σ : E ≃+* E) (c : E) {Z : M E n} (hz : high 1 Z) :
    approx σ c Z n = step σ c Z (approx σ c Z n) := by
  have h (k : ℕ) : high (k+1) (approx σ c Z k - approx σ c Z (k+1)) := by
    induction k with
    | zero => exact (approx_high σ c hz 0).sub (approx_high σ c hz 1)
    | succ k ih => exact contract σ c Z (approx_high σ c hz k) (approx_high σ c hz (k+1)) ih
  apply sub_eq_zero.mp
  ext i j
  exact h n i j (by omega)

variable {O : ValuationSubring E}

def ints (O : ValuationSubring E) (X : M E n) := ∀ i j, X i j ∈ O

lemma ints.one : ints O (1 : M E n) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

lemma ints.mul {X Y : M E n} (hx : ints O X) (hy : ints O Y) : ints O (X*Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact O.sum_mem fun k _ => O.toSubring.mul_mem (hx i k) (hy k j)

lemma ints.add {X Y : M E n} (hx : ints O X) (hy : ints O Y) : ints O (X+Y) :=
  fun i j => O.toSubring.add_mem (hx i j) (hy i j)

lemma ints.sub {X Y : M E n} (hx : ints O X) (hy : ints O Y) : ints O (X-Y) :=
  fun i j => O.sub_mem (hx i j) (hy i j)

lemma ints.scale {X : M E n} (hx : ints O X) {c : E} (hc : c ∈ O) :
    ints O (c • X) := fun i j => O.toSubring.mul_mem hc (hx i j)

lemma ints.flip {X : M E n} (hx : ints O X) (ho : ∀ x ∈ O, σ x ∈ O) :
    ints O (dag σ X) := by
  intro i j
  have h : (-1 : E) ∈ O := O.toSubring.neg_mem O.one_mem
  exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem h _) (O.pow_mem h _)) (ho _ (hx _ _))

lemma solve_norm (hs : ∀ x, σ (σ x) = x) (ho : ∀ x ∈ O, σ x ∈ O)
    {c : E} (hc : c ∈ O) (ht : c + σ c = 1) {H : M E n}
    (hh : dag σ H = H) (hi : ints O H) (hu : high 1 (H - 1)) :
    ∃ R : M E n, high 1 (R-1) ∧ ints O R ∧ dag σ R * R = H := by
  let Z := H - 1
  let X := approx σ c Z n
  have xi (k : ℕ) : ints O (approx σ c Z k) := by
    induction k with
    | zero => exact fun _ _ => O.zero_mem
    | succ k ih => exact ((hi.sub ints.one).sub ((ih.flip ho).mul ih)).scale hc
  refine ⟨1+X,by rw [add_sub_cancel_left];exact approx_high σ c hu n,ints.one.add (xi n),?_⟩
  let Y := Z - dag σ X * X
  have hxy : X = c • Y := fixed_point σ c hu
  have hyy : dag σ Y = Y := by
    unfold Y Z
    rw [dag_sub,dag_sub,hh,dag_one,dag_mul,dag_twice σ hs]
  have hdx : dag σ X = σ c • Y := by rw [hxy,dag_smul,hyy]
  have sum : X + dag σ X = Y := by rw [hdx,hxy,← add_smul,ht,one_smul]
  have hd : dag σ (1 + X) = 1 + dag σ X := by
    have hdadd (A B : M E n) : dag σ (A+B) = dag σ A + dag σ B := by
      ext i j
      simp [dag,mul_add]
    rw [hdadd,dag_one]
  rw [hd,add_mul,mul_add,mul_add,mul_one,mul_one,one_mul,
    ← add_assoc,add_assoc 1 X,sum]
  unfold Y Z
  abel



lemma high.diag {X Y : M E n} (hx : high 0 X) (hy : high 0 Y) (i : Fin n) :
    (X*Y) i i = X i i * Y i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ h
    rcases lt_or_gt_of_ne h with h|h
    · rw [hx i j (by omega),zero_mul]
    rw [hy j i (by omega),mul_zero]
  simp

lemma high.inverse {X Y : M E n} (hx : high 0 X) (h : Y * X = 1) : high 0 Y := by
  letI : Invertible X := ⟨Y,h,mul_eq_one_comm.mp h⟩
  have ht : X.BlockTriangular id := by
    intro i j hij
    exact hx i j hij
  rw [← Matrix.inv_eq_left_inv h]
  intro i j hij
  exact Matrix.blockTriangular_inv_of_blockTriangular ht hij

lemma unit_high {X : M E n} (hx : high 1 (X-1)) :
    high 0 X ∧ ∀ i, X i i = 1 := by
  constructor
  · intro i j h
    have t := hx i j (by omega)
    rw [Matrix.sub_apply,Matrix.one_apply_ne (show i ≠ j by omega),sub_zero] at t
    exact t
  intro i
  have t := hx i i (by omega)
  rw [Matrix.sub_apply,Matrix.one_apply_eq,sub_eq_zero] at t
  exact t

lemma high_unit {X : M E n} (hx : high 0 X) (h : ∀ i, X i i = 1) :
    high 1 (X-1) := by
  intro i j t
  rw [Matrix.sub_apply,Matrix.one_apply]
  split
  · next e => subst j; rw [h,sub_self]
  rw [hx i j (by omega),sub_zero]

lemma gram {B k : V4SuCompatTW.G E n} (hk : V4SuCompatTW.K O k) (hu : U σ (B*k)) (ho : ∀ x ∈ O, σ x ∈ O) :
    let H := dag σ B.val * B.val
    let L := k.val * dag σ k.val
    ints O H ∧ ints O L ∧ L * H = 1 := by
  dsimp only
  have e : dag σ (B.val * k.val) * (B.val * k.val) = 1 := by
    apply Jinj
    rw [← mul_assoc,dag_rule,mul_one]
    exact hu
  rw [dag_mul,← mul_assoc,mul_assoc (dag σ k.val) _ B.val] at e
  have t : dag σ B.val * B.val = dag σ (k⁻¹).val * (k⁻¹).val := by
    have v := congrArg (fun X : M E n => dag σ (k⁻¹).val * X * (k⁻¹).val) e
    simp only [mul_assoc,mul_one,k.mul_inv,← dag_mul,dag_one,one_mul] at v
    rw [← mul_assoc,← dag_mul,k.mul_inv,dag_one,one_mul] at v
    exact v
  have hi : ints O (k⁻¹).val := fun i j => (hk i j).2
  have hj : ints O k.val := fun i j => (hk i j).1
  rw [t]
  refine ⟨(hi.flip ho).mul hi,hj.mul (hj.flip ho),?_⟩
  rw [mul_assoc,← mul_assoc (dag σ k.val),← dag_mul,k.inv_mul,dag_one,one_mul,k.mul_inv]


lemma correction {B k : V4SuCompatTW.G E n} (hk : V4SuCompatTW.K O k) (hu : U σ (B*k))
    (hs : ∀ x, σ (σ x) = x) (ho : ∀ x ∈ O, σ x ∈ O)
    {c : E} (hc : c ∈ O) (ht : c + σ c = 1)
    {ϖ : Eˣ} (hp : σ ϖ.val = ϖ.val) (hv : ∀ a : ℤ, (ϖ ^ a).val ∈ O ↔ 0 ≤ a)
    {a : Fin n → ℤ} (hb : high 0 B.val) (hd : ∀ i, B.val i i = (ϖ ^ a i).val) :
    symm a ∧ ∃ R : V4SuCompatTW.G E n, V4SuCompatTW.K O R ∧ V4SuCompatTW.N R⁻¹ ∧ U σ (R*k) := by
  let H := dag σ B.val * B.val
  let L := k.val * dag σ k.val
  obtain ⟨hi,hj,hl⟩ := gram hk hu ho
  have hupp : high 0 H := (hb.flip σ).mul hb
  have hdiag (i : Fin n) : H i i = (ϖ ^ (a i.rev + a i)).val := by
    unfold H
    rw [(hb.flip σ).diag hb]
    simp only [dag,of_apply,hd,fixed_power hp,← mul_pow,neg_mul_neg,one_mul,one_pow,
      zpow_add,Units.val_mul]
  have anti : symm a := by
    intro i
    let l := a i.rev + a i
    have e := (hupp.inverse hl).diag hupp i
    rw [hl,Matrix.one_apply_eq,hdiag] at e
    have t : L i i = (ϖ ^ (-l)).val := by
      rw [zpow_neg]
      exact mul_right_cancel₀ (ϖ ^ l).ne_zero (e.symm.trans (ϖ ^ l).inv_mul.symm)
    have p := (hv l).mp ((hdiag i) ▸ hi i i)
    have q := (hv (-l)).mp (t ▸ hj i i)
    unfold l at p q
    omega
  have hunit : high 1 (H-1) := high_unit hupp fun i => by
    rw [hdiag,anti,neg_add_cancel,zpow_zero,Units.val_one]
  have hh : dag σ H = H := by unfold H;rw [dag_mul,dag_twice σ hs]
  obtain ⟨R,hr,hrint,hrh⟩ := solve_norm hs ho hc ht hh hi hunit
  let T := L * dag σ R
  have htr : T * R = 1 := by unfold T;rw [mul_assoc,hrh];exact hl
  let r : V4SuCompatTW.G E n := ⟨R,T,mul_eq_one_comm.mp htr,htr⟩
  obtain ⟨hr0,hr1⟩ := unit_high hr
  have ht0 := hr0.inverse htr
  refine ⟨anti,r,fun i j => ⟨hrint i j,(ints.mul hj (hrint.flip ho)) i j⟩,⟨ht0,?_⟩,?_⟩
  · intro i
    have e := ht0.diag hr0 i
    rw [htr,Matrix.one_apply_eq,hr1,mul_one] at e
    exact e.symm
  unfold U at *
  rw [Units.val_mul,← dag_rule,mul_assoc,dag_mul,← mul_assoc (dag σ k.val * dag σ r.val),mul_assoc (dag σ k.val) _ r.val]
  change J E n * (dag σ k.val * (dag σ R * R) * k.val) = J E n
  rw [hrh]
  unfold H
  rw [← mul_assoc (dag σ k.val),mul_assoc _ B.val,← dag_mul,← mul_assoc,dag_rule]
  exact hu


lemma U_inv {g : V4SuCompatTW.G E n} (h : U σ g) : U σ g⁻¹ := by
  unfold U at *
  conv_lhs => arg 1; arg 2; rw [← h]
  rw [← mul_assoc,← mul_assoc,← transpose_mul,← Matrix.map_mul,g.mul_inv,
    Matrix.map_one σ (map_zero _) (map_one _),transpose_one,one_mul,mul_assoc,g.mul_inv,mul_one]

lemma refine_gl {u k : V4SuCompatTW.G E n} {ϖ : Eˣ} {a : Fin n → ℤ}
    (hun : V4SuCompatTW.N u) (hk : V4SuCompatTW.K O k) (hu : U σ (u * V4SuCompatTW.D ϖ a * k))
    (hs : ∀ x, σ (σ x) = x) (ho : ∀ x ∈ O, σ x ∈ O)
    {c : E} (hc : c ∈ O) (ht : c + σ c = 1)
    (hp : σ ϖ.val = ϖ.val) (hv : ∀ a : ℤ, (ϖ ^ a).val ∈ O ↔ 0 ≤ a) :
    symm a ∧ ∃ r l : V4SuCompatTW.G E n, U σ r ∧ V4SuCompatTW.N r ∧ U σ l ∧ V4SuCompatTW.K O l ∧
      u * V4SuCompatTW.D ϖ a * k = r * V4SuCompatTW.D ϖ a * l := by
  let B := u * V4SuCompatTW.D ϖ a
  have hb : high 0 B.val := by
    intro i j h
    unfold B
    rw [Units.val_mul]
    simp only [V4SuCompatTW.D,Matrix.mul_diagonal,hun.1 i j h,zero_mul]
  have hd (i : Fin n) : B.val i i = (ϖ ^ a i).val := by
    unfold B
    rw [Units.val_mul]
    simp only [V4SuCompatTW.D,Matrix.mul_diagonal,hun.2,one_mul]
  obtain ⟨sym,r,hr,hrn,ur⟩ := correction hk hu hs ho hc ht hp hv hb hd
  have ub : U σ (B * r⁻¹) := by
    have h := U_mul hu (U_inv ur)
    rwa [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at h
  have hr0 : high 0 (r⁻¹).val := hrn.1
  refine ⟨sym,B*r⁻¹*(V4SuCompatTW.D ϖ a)⁻¹,r*k,U_mul ub (U_inv (U_diag hp sym)),⟨?_,?_⟩,ur,?_,?_⟩
  · intro i j h
    rw [Units.val_mul,Units.val_mul]
    change (B.val*(r⁻¹).val * Matrix.diagonal (fun i => ((ϖ ^ a i)⁻¹).val)) i j = 0
    rw [Matrix.mul_diagonal,(hb.mul hr0) i j h,zero_mul]
  · intro i
    rw [Units.val_mul,Units.val_mul]
    change (B.val*(r⁻¹).val * Matrix.diagonal (fun i => ((ϖ ^ a i)⁻¹).val)) i i = 1
    rw [Matrix.mul_diagonal,hb.diag hr0,hd,hrn.2,mul_one,Units.mul_inv]
  · intro i j
    rw [Units.val_mul,mul_inv_rev,Units.val_mul]
    exact ⟨ints.mul (O:=O) (X:=r.val) (Y:=k.val) (fun x y => (hr x y).1)
      (fun x y => (hk x y).1) i j,ints.mul (O:=O) (X:=(k⁻¹).val) (Y:=(r⁻¹).val)
      (fun x y => (hk x y).2) (fun x y => (hr x y).2) i j⟩
  rw [inv_mul_cancel_right,← mul_assoc,inv_mul_cancel_right]



end V4SuCompatInert


namespace V4SuCompatFlagElim
variable {F : Type} [Field F] (O : ValuationSubring F) {n : ℕ}
private abbrev M (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F
private abbrev U (F : Type) [Field F] (n : ℕ) := (M F n)ˣ
private def good (k : U F n) := ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
private theorem ident (i j : Fin n) : (1 : M F n) i j ∈ O := by
  rw [Matrix.one_apply]; split <;> simp
private theorem mulGood {a b : U F n} (ha : good O a) (hb : good O b) : good O (a*b) := by
  intro i j
  rw [mul_inv_rev]
  constructor
  · rw [Units.val_mul, Matrix.mul_apply]
    exact O.sum_mem fun t _ => mul_mem (ha i t).1 (hb t j).1
  · rw [Units.val_mul, Matrix.mul_apply]
    exact O.sum_mem fun t _ => mul_mem (hb i t).2 (ha t j).2
private theorem invGood {a : U F n} (ha : good O a) : good O a⁻¹ := by
  intro i j
  rw [inv_inv]; exact (ha i j).symm

private theorem shear (i j : Fin n) (hne : j ≠ i) (c : F) (hc : c ∈ O) :
    ∃ k : U F n, good O k ∧ ∀ (a : M F n) x y,
      (a*k.val) x y = a x y - if y = j then a x i * c else 0 := by
  let e : M F n := Matrix.of fun x y => if x = i then (if y = j then c else 0) else 0
  have act (a : M F n) (x y : Fin n) : (a*e) x y = if y = j then a x i * c else 0 := by
    simp [Matrix.mul_apply, e, mul_ite]
  have sq : e * e = 0 := by
    ext x y
    rw [act]; simp [e, Ne.symm hne]
  have mem (x y : Fin n) : e x y ∈ O := by
    simp only [e, Matrix.of_apply]; split_ifs <;> simp [hc]
  let k : U F n := ⟨1-e, 1+e, by rw [sub_mul, one_mul, mul_add, mul_one, sq]; abel,
    by rw [add_mul, one_mul, mul_sub, mul_one, sq]; abel⟩
  refine ⟨k, ?_, ?_⟩
  · intro x y
    exact ⟨O.sub_mem (ident O x y) (mem x y), add_mem (ident O x y) (mem x y)⟩
  · intro a x y
    change (a*(1-e)) x y = _
    rw [mul_sub, mul_one, Matrix.sub_apply, act]

private theorem swapCols (i j : Fin n) :
    ∃ k : U F n, good O k ∧ ∀ (a : M F n) x y,
      (a*k.val) x y = a x (Equiv.swap i j y) := by
  let s := Equiv.swap i j
  let p : M F n := Matrix.of fun x y => (1 : M F n) x (s y)
  have act (a : M F n) (x y : Fin n) : (a*p) x y = a x (s y) := by
    simp [Matrix.mul_apply, p, Matrix.one_apply]
  have sq : p*p = 1 := by
    ext x y
    rw [act]
    change (1 : M F n) x (s (s y)) = (1 : M F n) x y
    have hs : s (s y) = y := by
      by_cases hy : y = i
      · subst y; simp [s]
      by_cases hj : y = j
      · subst y; simp [s]
      simp [s, Equiv.swap_apply_of_ne_of_ne hy hj]
    rw [hs]
  exact ⟨⟨p,p,sq,sq⟩, fun x y => ⟨ident O x (s y), ident O x (s y)⟩, act⟩

private theorem pairStep (a : U F n) (i j : Fin n) (hne : j ≠ i) :
    ∃ k : U F n, good O k ∧ (a*k).val i j = 0 ∧
      (∀ x y, y ≠ i → y ≠ j → (a*k).val x y = a.val x y) ∧
      (∀ x, a.val x i = 0 → a.val x j = 0 → (a*k).val x i = 0 ∧ (a*k).val x j = 0) := by
  by_cases h : a.val i j = 0
  · refine ⟨1, fun x y => ⟨ident O x y, ident O x y⟩, ?_⟩
    rw [mul_one]; exact ⟨h, fun _ _ _ _ => rfl, fun _ hx hy => ⟨hx,hy⟩⟩
  by_cases d : a.val i i ≠ 0 ∧ a.val i j / a.val i i ∈ O
  · obtain ⟨k,hk,act⟩ := shear O i j hne _ d.2
    refine ⟨k,hk,?_,?_,?_⟩
    · rw [Units.val_mul, act, if_pos rfl, mul_div_cancel₀ _ d.1, sub_self]
    · intro x y _ hy; simp [Units.val_mul, act, hy]
    · intro x hx hy; simp [Units.val_mul, act, hx, hy]
  have hc : a.val i i / a.val i j ∈ O := by
    by_cases hi : a.val i i = 0
    · simp [hi]
    rcases O.mem_or_inv_mem (a.val i j / a.val i i) with ht|ht
    · exact (d ⟨hi,ht⟩).elim
    · simpa using ht
  obtain ⟨p,hp,sw⟩ := swapCols (F := F) O i j
  obtain ⟨k,hk,act⟩ := shear O i j hne _ hc
  refine ⟨p*k,mulGood O hp hk,?_,?_,?_⟩
  · rw [← mul_assoc, Units.val_mul, act, if_pos rfl, Units.val_mul, sw, sw,
        Equiv.swap_apply_right, Equiv.swap_apply_left, mul_div_cancel₀ _ h, sub_self]
  · intro x y hi hj
    rw [← mul_assoc, Units.val_mul, act, if_neg hj, sub_zero, Units.val_mul, sw,
      Equiv.swap_apply_of_ne_of_ne hi hj]
  · intro x hx hy
    simp only [← mul_assoc, Units.val_mul, act, sw, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hx, hy, zero_mul, ite_self, sub_zero, and_self]

private theorem rowStep (a : U F n) (i : Fin n)
    (ha : ∀ x y, i < x → y < x → a.val x y = 0)
    (s : Finset (Fin n)) (hs : ∀ j ∈ s, j < i) :
    ∃ k : U F n, good O k ∧ (∀ j ∈ s, (a*k).val i j = 0) ∧
      ∀ x y, i < x → y < x → (a*k).val x y = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun x y => ⟨ident O x y, ident O x y⟩, ?_⟩
    simpa using ha
  | @insert j s hj ih =>
    have ji := hs j (Finset.mem_insert_self _ _)
    obtain ⟨k,hk,hz,ht⟩ := ih (fun l hl => hs l (Finset.mem_insert_of_mem hl))
    obtain ⟨p,hp,hj0,keep,both⟩ := pairStep O (a*k) i j ji.ne
    refine ⟨k*p,mulGood O hk hp,?_⟩
    rw [← mul_assoc]
    constructor
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact hj0
      rw [keep i l (hs l (Finset.mem_insert_of_mem hl)).ne (by rintro rfl; contradiction)]
      exact hz l hl
    · intro x y hx hy
      have hh := both x (ht x i hx hx) (ht x j hx (ji.trans hx))
      by_cases h : y = i
      · subst y; exact hh.1
      by_cases e : y = j
      · subst y; exact hh.2
      rw [keep x y h e]; exact ht x y hx hy

private theorem reduceFlag (a : U F n) (t : ℕ) :
    ∃ k : U F n, good O k ∧ ∀ x y : Fin n, n ≤ x.val + t → y < x → (a*k).val x y = 0 := by
  induction t with
  | zero =>
    refine ⟨1, fun x y => ⟨ident O x y, ident O x y⟩, ?_⟩
    intro x y h; omega
  | succ t ih =>
    obtain ⟨k,hk,ht⟩ := ih
    by_cases h : t < n
    · let i : Fin n := ⟨n-1-t, by omega⟩
      have hi : i.val = n-1-t := rfl
      obtain ⟨p,hp,hz,hu⟩ := rowStep O (a*k) i (fun x y hx => ht x y (by omega))
        (Finset.Iio i) (fun _ hm => Finset.mem_Iio.mp hm)
      refine ⟨k*p,mulGood O hk hp,?_⟩
      rw [← mul_assoc]
      intro x y hx hy
      by_cases e : x = i
      · subst x; exact hz y (Finset.mem_Iio.mpr hy)
      exact hu x y (by omega) hy
    exact ⟨k,hk,fun x y _ => ht x y (by omega)⟩

private theorem invPar {r : ℕ} (b : Fin n → Fin r) (a : U F n)
    (h : ∀ i j, b j < b i → a.val i j = 0) :
    ∀ i j, b j < b i → (a⁻¹).val i j = 0 := by
  have ht : a.val.BlockTriangular b := fun {_ _} hij => h _ _ hij
  have hi : (a.val⁻¹).BlockTriangular b := Matrix.blockTriangular_inv_of_blockTriangular ht
  have e : a.val⁻¹ = (a⁻¹).val := Matrix.inv_eq_right_inv a.val_inv
  rw [e] at hi
  exact fun i j hij => hi hij

private theorem prodDiag (a b : U F n) (ha : ∀ i j, j < i → a.val i j = 0)
    (hb : ∀ i j, j < i → b.val i j = 0) (i : Fin n) :
    (a*b).val i i = a.val i i * b.val i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hl|hl
    · rw [ha i j hl, zero_mul]
    · rw [hb j i hl, mul_zero]
  · simp
end V4SuCompatFlagElim
open V4SuCompatFlagElim

theorem V4SuCompatsplitFlagGL : (by
  classical
  exact
    ∀ (F : Type) [Field F] (O : ValuationSubring F) (n : ℕ),
    let G := (Matrix (Fin n) (Fin n) F)ˣ
    let integral := fun k : G => ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let upper := fun b : G => ∀ i j, j < i → b.val i j = 0
    let diag := fun b : G => fun i => b.val i i
    let eqUnit := fun x y : F => x ≠ 0 ∧ y ≠ 0 ∧ x / y ∈ O ∧ y / x ∈ O
    (∀ g : G, ∃ b k : G, g = b * k ∧ upper b ∧ upper b⁻¹ ∧ integral k ∧
      ∀ g' b' k' : G, g' = b' * k' → upper b' → integral k' → integral (g⁻¹ * g') →
        ∀ i, eqUnit (diag b i) (diag b' i)) ∧
    ∀ (r : ℕ) (block : Fin n → Fin r), Monotone block →
      let par := fun p : G => ∀ i j, block j < block i → p.val i j = 0
      let cut := fun p : G => Matrix.of (fun i j => if block i = block j then p.val i j else 0)
      let levi := fun p : G => ∀ i j, block i ≠ block j → p.val i j = 0
      (∀ g : G, ∃ p k : G, g = p * k ∧ par p ∧ par p⁻¹ ∧ integral k) ∧
      (∀ p q : G, par p → par q → cut (p*q) = cut p * cut q) ∧
      (∀ p : G, par p → par p⁻¹ → integral p →
        ∃ m : G, m.val = cut p ∧ (m⁻¹).val = cut p⁻¹ ∧ levi m ∧ integral m) ∧
      ∀ m : G, levi m → integral m → ∃ p : G, par p ∧ par p⁻¹ ∧ integral p ∧ cut p = m.val) := by
  classical
  intro F inst O n G integral upper diag eqUnit
  have ui (a : G) (h : upper a) : upper a⁻¹ := invPar id a h
  have dec (g : G) : ∃ b k : G, g = b*k ∧ upper b ∧ upper b⁻¹ ∧ integral k := by
    obtain ⟨p,hp,h⟩ := reduceFlag O g n
    have u : upper (g*p) := fun x y => h x y (by omega)
    exact ⟨g*p,p⁻¹,by simp,u,ui _ u,invGood O hp⟩
  constructor
  · intro g
    obtain ⟨b,k,hg,hb,hi,hk⟩ := dec g
    refine ⟨b,k,hg,hb,hi,hk,?_⟩
    intro g' b' k' hg' hb' hk' hh i
    have he : k * (g⁻¹*g') * k'⁻¹ = b⁻¹*b' := by
      rw [hg,hg',mul_inv_rev]; simp [mul_assoc]
    have hu : good O (b⁻¹*b') := by
      rw [← he]
      exact mulGood O (mulGood O hk hh) (invGood O hk')
    have nz (a : G) (ha : upper a) : diag a i ≠ 0 ∧ diag a⁻¹ i = (diag a i)⁻¹ := by
      have hm := prodDiag a a⁻¹ ha (ui a ha) i
      rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at hm
      exact ⟨left_ne_zero_of_mul_eq_one hm.symm, (inv_eq_of_mul_eq_one_right hm.symm).symm⟩
    have ratio (a c : G) (ha : upper a) (hc : upper c) (ht : good O (a⁻¹*c)) :
        diag c i / diag a i ∈ O := by
      have ht' := (ht i i).1
      rw [prodDiag _ _ (ui _ ha) hc] at ht'
      change diag a⁻¹ i * diag c i ∈ O at ht'
      rwa [div_eq_mul_inv, mul_comm, ← (nz a ha).2]
    refine ⟨(nz b hb).1,(nz b' hb').1,ratio b' b hb' hb ?_,ratio b b' hb hb' hu⟩
    simpa only [mul_inv_rev, inv_inv] using invGood O hu
  intro r block mono par cut levi
  have cm (p q : G) (hp : par p) (hq : par q) : cut (p*q) = cut p * cut q := by
    ext i j
    simp only [cut, Matrix.of_apply, Units.val_mul, Matrix.mul_apply]
    by_cases e : block i = block j
    · rw [if_pos e]
      change (p.val * q.val) i j = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      rcases lt_trichotomy (block t) (block i) with h|h|h
      · simp [hp i t h, h.ne']
      · simp [h, e]
      · simp [hq t j (by rw [← e]; exact h), h.ne]
    · rw [if_neg e]
      symm; apply Finset.sum_eq_zero
      intro t _
      by_cases h : block i = block t
      · simp [show block t ≠ block j from fun ht => e (h.trans ht)]
      · simp [h]
  refine ⟨?_,cm,?_,?_⟩
  · intro g
    obtain ⟨p,k,h,hp,hi,hk⟩ := dec g
    exact ⟨p,k,h,fun i j hij => hp i j (lt_of_not_ge fun h => hij.not_ge (mono h)),
      fun i j hij => hi i j (lt_of_not_ge fun h => hij.not_ge (mono h)),hk⟩
  · intro p hp hi hk
    have one : cut 1 = 1 := by
      ext i j
      by_cases h : i = j
      · subst j; simp [cut]
      · simp [cut, Matrix.one_apply, h]
    let m : G := ⟨cut p, cut p⁻¹, by rw [← cm p p⁻¹ hp hi, mul_inv_cancel, one],
      by rw [← cm p⁻¹ p hi hp, inv_mul_cancel, one]⟩
    refine ⟨m,rfl,rfl,?_,?_⟩
    · intro i j h
      change cut p i j = 0
      simp [cut,h]
    · intro i j
      change cut p i j ∈ O ∧ cut p⁻¹ i j ∈ O
      by_cases h : block i = block j
      · simpa [cut,h] using hk i j
      · simp [cut,h]
  · intro m hm hk
    have hp : par m := fun i j h => hm i j h.ne'
    refine ⟨m,hp,invPar block m hp,hk,?_⟩
    ext i j
    by_cases h : block i = block j
    · simp [cut,h]
    · simp [cut,h,hm i j h]

namespace V4SuCompatTW
theorem iwa {F : Type} [Field F] {n : ℕ} (O : ValuationSubring F) (ϖ : Fˣ)
    (hun : ∀ x : Fˣ, ∃ a : ℤ, ((x * ϖ ^ (-a) : Fˣ) : F) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Fˣ) : F) ∈ O) (g : G F n) :
    ∃ (a : Fin n → ℤ) (u k : G F n), N u ∧ K O k ∧ g = u * D ϖ a * k := by
  classical
  obtain ⟨b,k,hg,hb,_,hk,cmp⟩ :=
    (V4SuCompatsplitFlagGL F O n).1 g
  have h1 : ∀ i j, (g⁻¹*g).val i j ∈ O ∧ ((g⁻¹*g)⁻¹).val i j ∈ O := by
    intro i j
    simp only [inv_mul_cancel,inv_one,Units.val_one,Matrix.one_apply]
    split <;> simp
  let x (i : Fin n) : Fˣ := Units.mk0 (b.val i i) (cmp g b k hg hb hk h1 i).1
  choose a ha using fun i => hun (x i)
  let δ (v : Fin n → Fˣ) : G F n :=
    ⟨Matrix.diagonal (fun i => (v i : F)),Matrix.diagonal (fun i => (↑((v i)⁻¹) : F)),
      by rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]; congr 1; funext i; exact (v i).val_inv,
      by rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]; congr 1; funext i; exact (v i).inv_val⟩
  let y (i : Fin n) := x i * ϖ ^ (-a i)
  have hD : D ϖ a * δ y = δ x := by
    apply Units.ext
    rw [Units.val_mul]
    change Matrix.diagonal (fun i => (↑(ϖ ^ a i) : F)) * Matrix.diagonal (fun i => (y i : F)) =
      Matrix.diagonal (fun i => (x i : F))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change ((ϖ ^ a i * y i : Fˣ) : F) = _
    rw [show ϖ ^ a i * y i = x i by unfold y; rw [zpow_neg,mul_left_comm,mul_inv_cancel,mul_one]]
  refine ⟨a,b*(δ x)⁻¹,δ y*k,⟨?_,?_⟩,?_,?_⟩
  · intro i j hij
    rw [Units.val_mul]
    change (b.val * Matrix.diagonal (fun i => (↑((x i)⁻¹) : F))) i j = 0
    rw [Matrix.mul_diagonal,hb i j hij,zero_mul]
  · intro i
    rw [Units.val_mul]
    change (b.val * Matrix.diagonal (fun i => (↑((x i)⁻¹) : F))) i i = 1
    rw [Matrix.mul_diagonal]
    exact (x i).val_inv
  · intro i j
    rw [mul_inv_rev,Units.val_mul,Units.val_mul]
    change (Matrix.diagonal (fun i => (y i : F)) * k.val) i j ∈ O ∧
      ((k⁻¹).val * Matrix.diagonal (fun i => (↑((y i)⁻¹) : F))) i j ∈ O
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    exact ⟨mul_mem (ha i).1 (hk i j).1,mul_mem (hk i j).2 (ha j).2⟩
  · rw [← mul_assoc,mul_assoc (b * (δ x)⁻¹),hD,inv_mul_cancel_right,hg]
end V4SuCompatTW
namespace V4SuCompatInert
variable {E : Type} [Field E] {n : ℕ} {O : ValuationSubring E} {σ : E ≃+* E} {ϖ : Eˣ}

theorem iwasawa (hs : ∀ x, σ (σ x) = x) (ho : ∀ x ∈ O, σ x ∈ O)
    {c : E} (hc : c ∈ O) (ht : c + σ c = 1)
    (hp : σ ϖ.val = ϖ.val) (hv : ∀ a : ℤ, (ϖ ^ a).val ∈ O ↔ 0 ≤ a)
    (hun : ∀ x : Eˣ, ∃ a : ℤ, ((x * ϖ ^ (-a) : Eˣ) : E) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Eˣ) : E) ∈ O)
    (g : V4SuCompatTW.G E n) (hg : U σ g) :
    ∃ (a : Fin n → ℤ) (r l : V4SuCompatTW.G E n), symm a ∧ U σ r ∧ V4SuCompatTW.N r ∧
      U σ l ∧ V4SuCompatTW.K O l ∧ g = r * V4SuCompatTW.D ϖ a * l := by
  obtain ⟨a,u,k,hu,hk,hgk⟩ := V4SuCompatTW.iwa O ϖ hun g
  rw [hgk] at hg
  obtain ⟨sym,r,l,h⟩ := refine_gl hu hk hg hs ho hc ht hp hv
  rw [hgk]
  exact ⟨a,r,l,sym,h⟩
end V4SuCompatInert


namespace V4SuCompatInert
variable {E : Type} [Field E] {n : ℕ} {O : ValuationSubring E} {σ : E ≃+* E}

lemma twist_rule (σ : E ≃+* E) (X : M E n) :
    (J E n)⁻¹ * (X.map σ).transpose * J E n = dag σ X := by
  let B : M E n := Matrix.of fun i j => if i = j.rev then (-1:E)^j.val else 0
  have h : J E n * B = 1 := by
    ext i j
    rw [leftJ,Matrix.one_apply]
    by_cases e : i = j
    · subst j; simp [B,← mul_pow]
    have hne : i.rev ≠ j.rev := fun eq => e (by simpa using congrArg Fin.rev eq)
    simp [B,hne,e]
  rw [Matrix.inv_eq_right_inv h,mul_assoc,← dag_rule,← mul_assoc,mul_eq_one_comm.mp h,one_mul]

lemma descent (hs : ∀ x, σ (σ x) = x) (ho : ∀ x ∈ O, σ x ∈ O)
    {c : E} (hc : c ∈ O) (ht : c + σ c = 1)
    (h : V4SuCompatTW.G E n) (hn : V4SuCompatTW.N h) (hk : V4SuCompatTW.K O h) (he : h.val * dag σ (h⁻¹).val = 1) :
    ∃ r : V4SuCompatTW.G E n, V4SuCompatTW.N r ∧ V4SuCompatTW.K O r ∧ h.val * dag σ (r⁻¹).val = r.val := by
  have hh : dag σ h.val = h.val := by
    have e := congrArg (fun X : M E n => X * dag σ h.val) he

    rw [mul_assoc,← dag_mul,h.mul_inv,dag_one,mul_one,one_mul] at e
    exact e.symm
  have hi : ints O h.val := fun i j => (hk i j).1
  have hj : ints O (h⁻¹).val := fun i j => (hk i j).2
  obtain ⟨R,hr,hrint,hrh⟩ := solve_norm hs ho hc ht hh hi (high_unit hn.1 hn.2)
  let T := R * (h⁻¹).val
  have ir : dag σ R * T = 1 := by unfold T;rw [← mul_assoc,hrh,h.mul_inv]
  let r : V4SuCompatTW.G E n := ⟨dag σ R,T,ir,mul_eq_one_comm.mp ir⟩
  have d := hr.flip σ
  rw [dag_sub,dag_one] at d
  obtain ⟨h1,h2⟩ := unit_high d
  refine ⟨r,⟨h1,h2⟩,fun i j => ⟨hrint.flip ho i j,hrint.mul hj i j⟩,?_⟩
  change h.val * dag σ T = dag σ R
  have v := congrArg (dag σ) ir
  rw [dag_mul,dag_twice σ hs,dag_one] at v
  rw [← hrh,mul_assoc,mul_eq_one_comm.mp v,mul_one]
end V4SuCompatInert


namespace V4SuCompatSUEnd
variable {E : Type} [Field E] {n : ℕ}
abbrev G (E : Type) [Field E] (n : ℕ) := (Matrix (Fin n) (Fin n) E)ˣ
theorem det_all (ϖ : Eˣ) (g u d k : G E n) (a : Fin n → ℤ)
    (hdetG : g.val.det = 1) (hsym : ∀ i, a i.rev = -a i)
    (hd : d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E)))
    (hupperU : ∀ i j, j < i → u.val i j = 0) (hdiagU : ∀ i, u.val i i = 1)
    (hmul : g = u*d*k) : d.val.det=1 ∧ u.val.det=1 ∧ k.val.det=1 := by
  have he : (∑ i, a i) = 0 := by
    have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) a
    change (∑ i : Fin n, a i.rev) = _ at h
    simp_rw [hsym,Finset.sum_neg_distrib] at h
    omega
  have hx : d.val.det=1 := by
    rw [hd,Matrix.det_diagonal]
    have hz₀ (s : Finset (Fin n)) : (∏ i ∈ s, ϖ ^ a i) = ϖ ^ (∑ i ∈ s, a i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
    have hz : (∏ i, ϖ ^ a i) = 1 := by rw [hz₀,he,zpow_zero]
    simpa using congrArg (fun x : Eˣ => (x:E)) hz
  have hy : u.val.det=1 := by
    rw [Matrix.det_of_upperTriangular (show u.val.BlockTriangular id from fun {_ _} h => hupperU _ _ h)]
    simp [Matrix.diag_apply,hdiagU]
  rw [hmul,Units.val_mul,Units.val_mul,Matrix.det_mul,Matrix.det_mul,hx,hy,one_mul,one_mul] at hdetG
  exact ⟨hx,hy,hdetG⟩

/- Adapted helper names from V3SplitGlValuationFlagIwasawa, evelynshiao, d625d8c2b2, Apache-2.0. -/
private theorem invPar {r : ℕ} (b : Fin n → Fin r) (a : G E n)
    (h : ∀ i j, b j < b i → a.val i j = 0) :
    ∀ i j, b j < b i → (a⁻¹).val i j = 0 := by
  have ht : a.val.BlockTriangular b := fun {_ _} hij => h _ _ hij
  have hi : (a.val⁻¹).BlockTriangular b := Matrix.blockTriangular_inv_of_blockTriangular ht
  have e : a.val⁻¹ = (a⁻¹).val := Matrix.inv_eq_right_inv a.val_inv
  rw [e] at hi
  exact fun i j hij => hi hij

private theorem prodDiag (a b : G E n) (ha : ∀ i j, j < i → a.val i j = 0)
    (hb : ∀ i j, j < i → b.val i j = 0) (i : Fin n) :
    (a*b).val i i = a.val i i * b.val i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hl|hl
    · rw [ha i j hl, zero_mul]
    · rw [hb j i hl, mul_zero]
  · simp
theorem diag_unique (O : ValuationSubring E) (ϖ : Eˣ)
    (hpow : ∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a)
    (u d v e : G E n) (a b : Fin n → ℤ)
    (hupperU : ∀ i j, j < i → u.val i j=0) (hdiagU : ∀ i, u.val i i=1)
    (hupperV : ∀ i j, j < i → v.val i j=0) (hdiagV : ∀ i, v.val i i=1)
    (hd : d.val=Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E)))
    (he : e.val=Matrix.diagonal (fun i => ((ϖ ^ b i : Eˣ) : E)))
    (hint : ∀ i j, ((u*d)⁻¹*(v*e)).val i j ∈ O ∧
      (((u*d)⁻¹*(v*e))⁻¹).val i j ∈ O) : a=b := by
  have up (x y : G E n) (α : Fin n → ℤ)
      (hx : ∀ i j, j < i → x.val i j=0)
      (hy : y.val=Matrix.diagonal (fun i => ((ϖ ^ α i : Eˣ) : E))) :
      ∀ i j, j < i → (x*y).val i j=0 := by
    intro i j h
    rw [Units.val_mul,hy,Matrix.mul_diagonal,hx _ _ h,zero_mul]
  have hl := up u d a hupperU hd
  have hr := up v e b hupperV he
  funext i
  have l : (u*d).val i i = (ϖ ^ a i : Eˣ).val := by
    rw [Units.val_mul,hd,Matrix.mul_diagonal,hdiagU,one_mul]
  have r : (v*e).val i i = (ϖ ^ b i : Eˣ).val := by
    rw [Units.val_mul,he,Matrix.mul_diagonal,hdiagV,one_mul]
  have cmp (x y : G E n) (α β : ℤ)
      (hx : ∀ i j, j < i → x.val i j=0) (hy : ∀ i j, j < i → y.val i j=0)
      (ha : x.val i i = (ϖ ^ α : Eˣ).val) (hb : y.val i i = (ϖ ^ β : Eˣ).val)
      (h : (x⁻¹*y).val i i ∈ O) : α ≤ β := by
    have hv := prodDiag x x⁻¹ hx (invPar id x hx) i
    rw [mul_inv_cancel,Units.val_one,Matrix.one_apply_eq,ha] at hv
    have hi : (x⁻¹).val i i = ((ϖ ^ α)⁻¹ : Eˣ).val := by
      apply mul_left_cancel₀ (Units.ne_zero (ϖ^α))
      rw [← hv,Units.mul_inv]
    rw [prodDiag _ _ (invPar id _ hx) hy,hi,hb,← Units.val_mul,← zpow_neg,← zpow_add] at h
    have := (hpow _).mp h
    omega
  exact le_antisymm (cmp _ _ _ _ hl hr l r (hint i i).1)
    (cmp _ _ _ _ hr hl r l (by simpa only [mul_inv_rev,inv_inv] using (hint i i).2))
end V4SuCompatSUEnd





theorem Conjectures.LanglandsBridges.Assembly.Compat.V4SuInertIntegralIwasawaDescent : (by
  classical
  exact
    ∀ (E : Type) [Field E] (O : ValuationSubring E) (σ : E ≃+* E)
      (ϖ : Eˣ) (n : ℕ),
    let G := (Matrix (Fin n) (Fin n) E)ˣ
    let J := Matrix.of fun i j : Fin n =>
      if i.val + j.val + 1 = n then (-1 : E) ^ i.val else 0
    let U := fun g : G => (g.val.map σ).transpose * J * g.val = J
    let K := fun k : G => U k ∧ ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let N := fun u : G => U u ∧ (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
    let diag := fun (a : Fin n → ℤ) (d : G) =>
      (∀ i, a i.rev = -a i) ∧ d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E))
    let upperInt := fun h : G => (∀ i j, j < i → h.val i j = 0) ∧
      (∀ i, h.val i i = 1) ∧ ∀ i j, h.val i j ∈ O ∧ (h⁻¹).val i j ∈ O
    let twist := fun h : G => J⁻¹ * ((h⁻¹).val.map σ).transpose * J
    3 ≤ n → Function.Involutive σ → (∀ x ∈ O, σ x ∈ O) → σ ϖ.val = ϖ.val →
    (∃ c ∈ O, c + σ c = 1) →
    (∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a) →
    (∀ x : Eˣ, ∃ a : ℤ, ((x * ϖ ^ (-a) : Eˣ) : E) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Eˣ) : E) ∈ O) →
    (∀ h : G, upperInt h → h.val * twist h = 1 →
      ∃ c : G, upperInt c ∧ h.val * twist c = c.val) ∧
    (∀ g : G, U g → ∃ (a : Fin n → ℤ) (d u k : G),
      diag a d ∧ N u ∧ K k ∧ g = u * d * k) ∧
    (∀ (a b : Fin n → ℤ) (d e u v : G),
      diag a d → diag b e → N u → N v → K ((u * d)⁻¹ * (v * e)) → a = b) ∧
    (∀ g : G, U g → g.val.det = 1 → ∃ (a : Fin n → ℤ) (d u k : G),
      diag a d ∧ N u ∧ K k ∧ g = u * d * k ∧ d.val.det = 1 ∧ u.val.det = 1 ∧ k.val.det = 1)) := by
  classical
  intro E _ O σ ϖ n G J U K N diag upperInt twist _ hs ho hp hc hv hun
  obtain ⟨c,hc,ht⟩ := hc
  have decomp (g : G) (hg : U g) := V4SuCompatInert.iwasawa (σ:=σ) (O:=O) (ϖ:=ϖ) hs ho hc ht hp hv hun g hg
  refine ⟨?_,?_,?_,?_⟩
  · intro h hi he
    unfold twist at he
    change h.val * ((V4SuCompatInert.J E n)⁻¹ * ((h⁻¹).val.map σ).transpose * V4SuCompatInert.J E n) = 1 at he
    rw [V4SuCompatInert.twist_rule] at he
    obtain ⟨r,hr,hk,hrh⟩ := V4SuCompatInert.descent (σ:=σ) (O:=O) hs ho hc ht h ⟨hi.1,hi.2.1⟩ hi.2.2 he
    refine ⟨r,⟨hr.1,hr.2,hk⟩,?_⟩
    change h.val * ((V4SuCompatInert.J E n)⁻¹ * ((r⁻¹).val.map σ).transpose * V4SuCompatInert.J E n) = r.val
    rwa [V4SuCompatInert.twist_rule]
  · intro g hg
    obtain ⟨a,r,l,ha,hr,hn,hl,hk,e⟩ := decomp g hg
    exact ⟨a,V4SuCompatTW.D ϖ a,r,l,⟨ha,rfl⟩,⟨hr,hn⟩,⟨hl,hk⟩,e⟩
  · intro a b d e u v hd he hu hv' hk
    exact V4SuCompatSUEnd.diag_unique O ϖ hv u d v e a b hu.2.1 hu.2.2 hv'.2.1 hv'.2.2 hd.2 he.2 hk.2
  intro g hg hdet
  obtain ⟨a,r,l,ha,hr,hn,hl,hk,e⟩ := decomp g hg
  exact ⟨a,V4SuCompatTW.D ϖ a,r,l,⟨ha,rfl⟩,⟨hr,hn⟩,⟨hl,hk⟩,e,
    V4SuCompatSUEnd.det_all ϖ g r (V4SuCompatTW.D ϖ a) l a hdet ha rfl hn.1 hn.2 e⟩
