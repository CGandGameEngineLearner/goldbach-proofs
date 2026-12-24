import Mathlib

noncomputable section

namespace Conjectures.Cuts.Refutea63b9703b11a217a31427206

open scoped BigOperators
open Classical

/-!
Core graded H-module model over F2[x]/(x^2) with strict associative tensor
product and strict real-tagged apartness.
-/

/-- Basis key indexed by finitely many real coordinates carrying lists of Nat labels. -/
structure Key where
  val : ℝ → List ℕ
  supp : Finset ℝ
  mem_supp : ∀ r, r ∈ supp ↔ val r ≠ []

namespace Key

theorem ext {a b : Key} (h : ∀ r, a.val r = b.val r) : a = b := by
  cases a with
  | mk va sa ha =>
    cases b with
    | mk vb sb hb =>
      have hv : va = vb := funext h
      subst hv
      have hs : sa = sb := Finset.ext fun r => (ha r).trans (hb r).symm
      subst hs
      rfl

def one : Key where
  val _ := []
  supp := ∅
  mem_supp r := by simp

def mul (a b : Key) : Key where
  val r := a.val r ++ b.val r
  supp := a.supp ∪ b.supp
  mem_supp r := by
    simp only [Finset.mem_union, a.mem_supp, b.mem_supp, ne_eq, List.append_eq_nil_iff, not_and_or]

instance : Monoid Key where
  one := one
  mul := mul
  mul_assoc a b c := by apply Key.ext; intro r; exact List.append_assoc _ _ _
  one_mul a := by apply Key.ext; intro r; exact List.nil_append _
  mul_one a := by apply Key.ext; intro r; exact List.append_nil _

@[simp] theorem one_val (r : ℝ) : (1 : Key).val r = [] := rfl
@[simp] theorem mul_val (a b : Key) (r : ℝ) : (a * b).val r = a.val r ++ b.val r := rfl

def single (r : ℝ) (n : ℕ) : Key where
  val t := if t = r then [n] else []
  supp := {r}
  mem_supp t := by
    simp only [Finset.mem_singleton]
    by_cases h : t = r <;> simp [h]

@[simp] theorem single_val (r : ℝ) (n : ℕ) (t : ℝ) :
    (single r n).val t = if t = r then [n] else [] := rfl

theorem single_injective (r : ℝ) : Function.Injective (single r) := by
  intro m n h
  have h1 : (single r m).val r = (single r n).val r := congrArg (fun k => k.val r) h
  simpa using h1

theorem single_mul_comm {r s : ℝ} (hrs : r ≠ s) (m n : ℕ) :
    single r m * single s n = single s n * single r m := by
  apply Key.ext; intro t
  by_cases hr : t = r
  · subst hr
    simp [hrs]
  · by_cases hs : t = s
    · subst hs
      simp [hrs.symm]
    · simp [hr, hs]

def leftSplit (s : ℝ →₀ ℕ) (k : Key) : Key where
  val r := (k.val r).take (s r)
  supp := k.supp.filter (fun r => (k.val r).take (s r) ≠ [])
  mem_supp r := by
    simp only [Finset.mem_filter, k.mem_supp, and_iff_right_iff_imp]
    intro h hnil
    rw [hnil] at h
    exact h List.take_nil

def rightSplit (s : ℝ →₀ ℕ) (k : Key) : Key where
  val r := (k.val r).drop (s r)
  supp := k.supp.filter (fun r => (k.val r).drop (s r) ≠ [])
  mem_supp r := by
    simp only [Finset.mem_filter, k.mem_supp, and_iff_right_iff_imp]
    intro h hnil
    rw [hnil] at h
    exact h List.drop_nil

@[simp] theorem leftSplit_val (s : ℝ →₀ ℕ) (k : Key) (r : ℝ) :
    (leftSplit s k).val r = (k.val r).take (s r) := rfl

@[simp] theorem rightSplit_val (s : ℝ →₀ ℕ) (k : Key) (r : ℝ) :
    (rightSplit s k).val r = (k.val r).drop (s r) := rfl

theorem leftSplit_mul (s : ℝ →₀ ℕ) (a b : Key) (ha : ∀ r, (a.val r).length = s r) :
    leftSplit s (a * b) = a := by
  apply Key.ext; intro r
  simp only [leftSplit_val, mul_val, ← ha r, List.take_left']

theorem rightSplit_mul (s : ℝ →₀ ℕ) (a b : Key) (ha : ∀ r, (a.val r).length = s r) :
    rightSplit s (a * b) = b := by
  apply Key.ext; intro r
  simp only [rightSplit_val, mul_val, ← ha r, List.drop_left']

theorem leftSplit_mul_rightSplit (s : ℝ →₀ ℕ) (k : Key) :
    leftSplit s k * rightSplit s k = k := by
  apply Key.ext; intro r
  simp only [mul_val, leftSplit_val, rightSplit_val, List.take_append_drop]

end Key

/-- A nonzero finite-dimensional Z-graded F2[x]/(x^2)-module with normalized basis keys. -/
structure NZ where
  shape : ℝ →₀ ℕ
  basis : Finset Key
  basis_nonempty : basis.Nonempty
  basis_shape : ∀ k ∈ basis, ∀ r, (k.val r).length = shape r
  deg : Key → ℤ
  deg_outside : ∀ k, k ∉ basis → deg k = 0
  act : Key → Key → ZMod 2
  act_outside : ∀ j i, i ∉ basis ∨ j ∉ basis → act j i = 0
  act_deg : ∀ j i, act j i ≠ 0 → deg j = deg i - 1
  act_sq : ∀ k i, ∑ j ∈ basis, act k j * act j i = 0

namespace NZ

theorem ext {A B : NZ}
    (hshape : A.shape = B.shape)
    (hbasis : A.basis = B.basis)
    (hdeg : A.deg = B.deg)
    (hact : A.act = B.act) : A = B := by
  cases A; cases B
  simp only [mk.injEq]
  exact ⟨hshape, hbasis, hdeg, hact⟩

def one : NZ where
  shape := 0
  basis := {1}
  basis_nonempty := Finset.singleton_nonempty 1
  basis_shape k hk r := by
    rw [Finset.mem_singleton.mp hk]
    simp
  deg _ := 0
  deg_outside _ _ := rfl
  act _ _ := 0
  act_outside _ _ _ := rfl
  act_deg _ _ h := False.elim (h rfl)
  act_sq _ _ := by simp

theorem mul_mem_basis_iff (A B : NZ) (k : Key) :
    k ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ↔
      Key.leftSplit A.shape k ∈ A.basis ∧ Key.rightSplit A.shape k ∈ B.basis := by
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Key.leftSplit_mul A.shape a b (A.basis_shape a ha),
        Key.rightSplit_mul A.shape a b (A.basis_shape a ha)]
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    refine Finset.mem_image.mpr ⟨(Key.leftSplit A.shape k, Key.rightSplit A.shape k),
      Finset.mem_product.mpr ⟨ha, hb⟩, Key.leftSplit_mul_rightSplit A.shape k⟩

def mul (A B : NZ) : NZ where
  shape := A.shape + B.shape
  basis := (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2)
  basis_nonempty := by
    obtain ⟨a, ha⟩ := A.basis_nonempty
    obtain ⟨b, hb⟩ := B.basis_nonempty
    exact ⟨a * b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
  basis_shape k hk r := by
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    simp [A.basis_shape a ha r, B.basis_shape b hb r]
  deg k :=
    if k ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) then
      A.deg (Key.leftSplit A.shape k) + B.deg (Key.rightSplit A.shape k)
    else 0
  deg_outside k hk := by simp [hk]
  act j i :=
    if i ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ∧
       j ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) then
      let i1 := Key.leftSplit A.shape i
      let i2 := Key.rightSplit A.shape i
      let j1 := Key.leftSplit A.shape j
      let j2 := Key.rightSplit A.shape j
      (if j2 = i2 then A.act j1 i1 else 0) + (if j1 = i1 then B.act j2 i2 else 0)
    else 0
  act_outside j i hij := by
    have hnot : ¬ (i ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ∧
        j ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2)) := by
      rintro ⟨hi, hj⟩
      rcases hij with hi' | hj'
      · exact hi' hi
      · exact hj' hj
    dsimp only
    rw [if_neg hnot]
  act_deg j i hne := by
    have hmem : i ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ∧
        j ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) := by
      by_contra h
      dsimp only at hne
      rw [if_neg h] at hne
      exact hne rfl
    dsimp only at hne ⊢
    rw [if_pos hmem] at hne
    rw [if_pos hmem.1, if_pos hmem.2]
    by_cases h1 : (if Key.rightSplit A.shape j = Key.rightSplit A.shape i then
        A.act (Key.leftSplit A.shape j) (Key.leftSplit A.shape i) else 0) ≠ 0
    · by_cases heq : Key.rightSplit A.shape j = Key.rightSplit A.shape i
      · rw [if_pos heq] at h1
        have hd := A.act_deg _ _ h1
        rw [heq, hd]
        omega
      · rw [if_neg heq] at h1
        exact False.elim (h1 rfl)
    · have h1' : (if Key.rightSplit A.shape j = Key.rightSplit A.shape i then
          A.act (Key.leftSplit A.shape j) (Key.leftSplit A.shape i) else 0) = 0 :=
        not_not.mp h1
      rw [h1', zero_add] at hne
      by_cases heq : Key.leftSplit A.shape j = Key.leftSplit A.shape i
      · rw [if_pos heq] at hne
        have hd := B.act_deg _ _ hne
        rw [heq, hd]
        omega
      · rw [if_neg heq] at hne
        exact False.elim (hne rfl)
  act_sq k i := by
    by_cases hki : i ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ∧
        k ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2)
    · rcases hki with ⟨hi, hk⟩
      rcases (mul_mem_basis_iff A B i).mp hi with ⟨hi1, hi2⟩
      rcases (mul_mem_basis_iff A B k).mp hk with ⟨hk1, hk2⟩
      set i1 := Key.leftSplit A.shape i
      set i2 := Key.rightSplit A.shape i
      set k1 := Key.leftSplit A.shape k
      set k2 := Key.rightSplit A.shape k
      have hinj : ∀ p ∈ A.basis ×ˢ B.basis, ∀ q ∈ A.basis ×ˢ B.basis,
          p.1 * p.2 = q.1 * q.2 → p = q := by
        rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
        rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
        have hl := congrArg (Key.leftSplit A.shape) heq
        have hr := congrArg (Key.rightSplit A.shape) heq
        rw [Key.leftSplit_mul A.shape a1 b1 (A.basis_shape a1 ha1),
            Key.leftSplit_mul A.shape a2 b2 (A.basis_shape a2 ha2)] at hl
        rw [Key.rightSplit_mul A.shape a1 b1 (A.basis_shape a1 ha1),
            Key.rightSplit_mul A.shape a2 b2 (A.basis_shape a2 ha2)] at hr
        exact Prod.ext hl hr
      rw [Finset.sum_image hinj]
      rw [Finset.sum_product]
      have hterm : ∀ j1 ∈ A.basis, ∀ j2 ∈ B.basis,
          (if j1 * j2 ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ∧
              k ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) then
            (if k2 = Key.rightSplit A.shape (j1 * j2) then A.act k1 (Key.leftSplit A.shape (j1 * j2)) else 0) +
            (if k1 = Key.leftSplit A.shape (j1 * j2) then B.act k2 (Key.rightSplit A.shape (j1 * j2)) else 0)
          else 0) *
          (if i ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ∧
              j1 * j2 ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) then
            (if Key.rightSplit A.shape (j1 * j2) = i2 then A.act (Key.leftSplit A.shape (j1 * j2)) i1 else 0) +
            (if Key.leftSplit A.shape (j1 * j2) = i1 then B.act (Key.rightSplit A.shape (j1 * j2)) i2 else 0)
          else 0) =
          ((if k2 = j2 then A.act k1 j1 else 0) * (if j2 = i2 then A.act j1 i1 else 0)) +
          ((if k2 = j2 then A.act k1 j1 else 0) * (if j1 = i1 then B.act j2 i2 else 0)) +
          ((if k1 = j1 then B.act k2 j2 else 0) * (if j2 = i2 then A.act j1 i1 else 0)) +
          ((if k1 = j1 then B.act k2 j2 else 0) * (if j1 = i1 then B.act j2 i2 else 0)) := by
        intro j1 hj1 j2 hj2
        have hjm : j1 * j2 ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) :=
          Finset.mem_image.mpr ⟨(j1, j2), Finset.mem_product.mpr ⟨hj1, hj2⟩, rfl⟩
        rw [Key.leftSplit_mul A.shape j1 j2 (A.basis_shape j1 hj1),
            Key.rightSplit_mul A.shape j1 j2 (A.basis_shape j1 hj1)]
        simp only [hjm, hk, hi, and_self, ↓reduceIte]
        ring
      have hsum : (∑ x ∈ A.basis, ∑ y ∈ B.basis,
          (if x * y ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ∧
              k ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) then
            (if Key.rightSplit A.shape k = Key.rightSplit A.shape (x * y) then
              A.act (Key.leftSplit A.shape k) (Key.leftSplit A.shape (x * y)) else 0) +
            (if Key.leftSplit A.shape k = Key.leftSplit A.shape (x * y) then
              B.act (Key.rightSplit A.shape k) (Key.rightSplit A.shape (x * y)) else 0)
          else 0) *
          (if i ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) ∧
              x * y ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) then
            (if Key.rightSplit A.shape (x * y) = Key.rightSplit A.shape i then
              A.act (Key.leftSplit A.shape (x * y)) (Key.leftSplit A.shape i) else 0) +
            (if Key.leftSplit A.shape (x * y) = Key.leftSplit A.shape i then
              B.act (Key.rightSplit A.shape (x * y)) (Key.rightSplit A.shape i) else 0)
          else 0)) =
          (∑ x ∈ A.basis, ∑ y ∈ B.basis, (if k2 = y then A.act k1 x else 0) * (if y = i2 then A.act x i1 else 0)) +
          (∑ x ∈ A.basis, ∑ y ∈ B.basis, (if k2 = y then A.act k1 x else 0) * (if x = i1 then B.act y i2 else 0)) +
          (∑ x ∈ A.basis, ∑ y ∈ B.basis, (if k1 = x then B.act k2 y else 0) * (if y = i2 then A.act x i1 else 0)) +
          (∑ x ∈ A.basis, ∑ y ∈ B.basis, (if k1 = x then B.act k2 y else 0) * (if x = i1 then B.act y i2 else 0)) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun j2 hj2 => hterm j1 hj1 j2 hj2
      rw [hsum]
      have s1 : (∑ x ∈ A.basis, ∑ y ∈ B.basis, (if k2 = y then A.act k1 x else 0) * (if y = i2 then A.act x i1 else 0)) = 0 := by
        rw [Finset.sum_comm]
        have : ∀ y ∈ B.basis, (∑ x ∈ A.basis, (if k2 = y then A.act k1 x else 0) * (if y = i2 then A.act x i1 else 0)) = 0 := by
          intro y _
          by_cases hy1 : k2 = y
          · by_cases hy2 : y = i2
            · simp [hy1, hy2, A.act_sq]
            · simp [hy2]
          · simp [hy1]
        exact Finset.sum_eq_zero this
      have s4 : (∑ x ∈ A.basis, ∑ y ∈ B.basis, (if k1 = x then B.act k2 y else 0) * (if x = i1 then B.act y i2 else 0)) = 0 := by
        have : ∀ x ∈ A.basis, (∑ y ∈ B.basis, (if k1 = x then B.act k2 y else 0) * (if x = i1 then B.act y i2 else 0)) = 0 := by
          intro x _
          by_cases hx1 : k1 = x
          · by_cases hx2 : x = i1
            · simp [hx1, hx2, B.act_sq]
            · simp [hx2]
          · simp [hx1]
        exact Finset.sum_eq_zero this
      have s2 : (∑ x ∈ A.basis, ∑ y ∈ B.basis, (if k2 = y then A.act k1 x else 0) * (if x = i1 then B.act y i2 else 0)) =
          A.act k1 i1 * B.act k2 i2 := by
        rw [Finset.sum_eq_single i1]
        · rw [Finset.sum_eq_single k2]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro hk2'; exact False.elim (hk2' hk2)
        · intro x _ hx; simp [hx]
        · intro hi1'; exact False.elim (hi1' hi1)
      have s3 : (∑ x ∈ A.basis, ∑ y ∈ B.basis, (if k1 = x then B.act k2 y else 0) * (if y = i2 then A.act x i1 else 0)) =
          B.act k2 i2 * A.act k1 i1 := by
        rw [Finset.sum_eq_single k1]
        · rw [Finset.sum_eq_single i2]
          · simp
          · intro y _ hy; simp [hy]
          · intro hi2'; exact False.elim (hi2' hi2)
        · intro x _ hx; simp [hx.symm]
        · intro hk1'; exact False.elim (hk1' hk1)
      rw [s1, s2, s3, s4, zero_add, add_zero, mul_comm (B.act k2 i2)]
      exact CharTwo.add_self_eq_zero (A.act k1 i1 * B.act k2 i2)
    · apply Finset.sum_eq_zero
      intro j _
      by_cases hi : i ∈ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2)
      · have hk : k ∉ (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) := fun hk => hki ⟨hi, hk⟩
        simp [hk]
      · simp [hi]

instance : One NZ := ⟨one⟩
instance : Mul NZ := ⟨mul⟩

@[simp] theorem one_shape : (1 : NZ).shape = 0 := rfl
@[simp] theorem one_basis : (1 : NZ).basis = {1} := rfl
@[simp] theorem one_deg (k : Key) : (1 : NZ).deg k = 0 := rfl
@[simp] theorem one_act (j i : Key) : (1 : NZ).act j i = 0 := rfl

@[simp] theorem mul_shape (A B : NZ) : (A * B).shape = A.shape + B.shape := rfl
@[simp] theorem mul_basis (A B : NZ) :
    (A * B).basis = (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) := rfl

theorem mul_mem_basis {A B : NZ} {a b : Key} (ha : a ∈ A.basis) (hb : b ∈ B.basis) :
    a * b ∈ (A * B).basis :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

theorem mul_deg_apply {A B : NZ} {a b : Key} (ha : a ∈ A.basis) (hb : b ∈ B.basis) :
    (A * B).deg (a * b) = A.deg a + B.deg b := by
  have hm := mul_mem_basis ha hb
  change (if a * b ∈ (A * B).basis then _ else _) = _
  rw [if_pos hm, Key.leftSplit_mul A.shape a b (A.basis_shape a ha),
      Key.rightSplit_mul A.shape a b (A.basis_shape a ha)]

theorem mul_act_apply {A B : NZ} {a1 a2 b1 b2 : Key}
    (ha1 : a1 ∈ A.basis) (ha2 : a2 ∈ A.basis) (hb1 : b1 ∈ B.basis) (hb2 : b2 ∈ B.basis) :
    (A * B).act (a2 * b2) (a1 * b1) =
      (if b2 = b1 then A.act a2 a1 else 0) + (if a2 = a1 then B.act b2 b1 else 0) := by
  have hm1 := mul_mem_basis ha1 hb1
  have hm2 := mul_mem_basis ha2 hb2
  change (if a1 * b1 ∈ (A * B).basis ∧ a2 * b2 ∈ (A * B).basis then _ else _) = _
  rw [if_pos ⟨hm1, hm2⟩,
      Key.leftSplit_mul A.shape a1 b1 (A.basis_shape a1 ha1),
      Key.rightSplit_mul A.shape a1 b1 (A.basis_shape a1 ha1),
      Key.leftSplit_mul A.shape a2 b2 (A.basis_shape a2 ha2),
      Key.rightSplit_mul A.shape a2 b2 (A.basis_shape a2 ha2)]

instance : Monoid NZ where
  one := 1
  mul := (· * ·)
  one_mul A := by
    apply ext
    · simp
    · ext k
      simp
    · ext k
      by_cases hk : k ∈ A.basis
      · have h1 : (1 : Key) ∈ (1 : NZ).basis := Finset.mem_singleton_self 1
        simpa using mul_deg_apply h1 hk
      · have hk' : k ∉ (1 * A).basis := by simpa using hk
        rw [(1 * A).deg_outside k hk', A.deg_outside k hk]
    · ext j i
      by_cases hij : i ∈ A.basis ∧ j ∈ A.basis
      · have h1 : (1 : Key) ∈ (1 : NZ).basis := Finset.mem_singleton_self 1
        have h := mul_act_apply h1 h1 hij.1 hij.2
        simpa using h
      · have hij' : i ∉ A.basis ∨ j ∉ A.basis := not_and_or.mp hij
        have hij'' : i ∉ (1 * A).basis ∨ j ∉ (1 * A).basis := by
          simpa using hij'
        rw [(1 * A).act_outside j i hij'', A.act_outside j i hij']
  mul_one A := by
    apply ext
    · simp
    · ext k
      simp
    · ext k
      by_cases hk : k ∈ A.basis
      · have h1 : (1 : Key) ∈ (1 : NZ).basis := Finset.mem_singleton_self 1
        simpa using mul_deg_apply hk h1
      · have hk' : k ∉ (A * 1).basis := by simpa using hk
        rw [(A * 1).deg_outside k hk', A.deg_outside k hk]
    · ext j i
      by_cases hij : i ∈ A.basis ∧ j ∈ A.basis
      · have h1 : (1 : Key) ∈ (1 : NZ).basis := Finset.mem_singleton_self 1
        have h := mul_act_apply hij.1 hij.2 h1 h1
        simpa using h
      · have hij' : i ∉ A.basis ∨ j ∉ A.basis := not_and_or.mp hij
        have hij'' : i ∉ (A * 1).basis ∨ j ∉ (A * 1).basis := by
          simpa using hij'
        rw [(A * 1).act_outside j i hij'', A.act_outside j i hij']
  mul_assoc A B C := by
    have hbasis : ((A * B) * C).basis = (A * (B * C)).basis := by
      ext k
      simp only [mul_basis, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨_, c, ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, hc⟩, rfl⟩
        exact ⟨a, b * c, ⟨ha, b, c, ⟨hb, hc⟩, rfl⟩, (mul_assoc a b c).symm⟩
      · rintro ⟨a, _, ⟨ha, b, c, ⟨hb, hc⟩, rfl⟩, rfl⟩
        exact ⟨a * b, c, ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, hc⟩, mul_assoc a b c⟩
    apply ext
    · exact add_assoc A.shape B.shape C.shape
    · exact hbasis
    · ext k
      by_cases hk : k ∈ ((A * B) * C).basis
      · simp only [mul_basis, Finset.mem_image, Finset.mem_product, Prod.exists] at hk
        rcases hk with ⟨_, c, ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, hc⟩, rfl⟩
        rw [mul_deg_apply (mul_mem_basis ha hb) hc, mul_deg_apply ha hb,
            mul_assoc a b c, mul_deg_apply ha (mul_mem_basis hb hc), mul_deg_apply hb hc, add_assoc]
      · have hk' : k ∉ (A * (B * C)).basis := by rwa [← hbasis]
        rw [((A * B) * C).deg_outside k hk, (A * (B * C)).deg_outside k hk']
    · ext j i
      by_cases hij : i ∈ ((A * B) * C).basis ∧ j ∈ ((A * B) * C).basis
      · rcases hij with ⟨hi, hj⟩
        simp only [mul_basis, Finset.mem_image, Finset.mem_product, Prod.exists] at hi hj
        rcases hi with ⟨_, c1, ⟨⟨a1, b1, ⟨ha1, hb1⟩, rfl⟩, hc1⟩, rfl⟩
        rcases hj with ⟨_, c2, ⟨⟨a2, b2, ⟨ha2, hb2⟩, rfl⟩, hc2⟩, rfl⟩
        have hab1 := mul_mem_basis ha1 hb1
        have hab2 := mul_mem_basis ha2 hb2
        have hbc1 := mul_mem_basis hb1 hc1
        have hbc2 := mul_mem_basis hb2 hc2
        have hmul_ab : a2 * b2 = a1 * b1 ↔ a2 = a1 ∧ b2 = b1 := by
          constructor
          · intro h
            have hl := congrArg (Key.leftSplit A.shape) h
            have hr := congrArg (Key.rightSplit A.shape) h
            rw [Key.leftSplit_mul A.shape a2 b2 (A.basis_shape a2 ha2),
                Key.leftSplit_mul A.shape a1 b1 (A.basis_shape a1 ha1)] at hl
            rw [Key.rightSplit_mul A.shape a2 b2 (A.basis_shape a2 ha2),
                Key.rightSplit_mul A.shape a1 b1 (A.basis_shape a1 ha1)] at hr
            exact ⟨hl, hr⟩
          · rintro ⟨rfl, rfl⟩; rfl
        have hmul_bc : b2 * c2 = b1 * c1 ↔ b2 = b1 ∧ c2 = c1 := by
          constructor
          · intro h
            have hl := congrArg (Key.leftSplit B.shape) h
            have hr := congrArg (Key.rightSplit B.shape) h
            rw [Key.leftSplit_mul B.shape b2 c2 (B.basis_shape b2 hb2),
                Key.leftSplit_mul B.shape b1 c1 (B.basis_shape b1 hb1)] at hl
            rw [Key.rightSplit_mul B.shape b2 c2 (B.basis_shape b2 hb2),
                Key.rightSplit_mul B.shape b1 c1 (B.basis_shape b1 hb1)] at hr
            exact ⟨hl, hr⟩
          · rintro ⟨rfl, rfl⟩; rfl
        rw [mul_act_apply hab1 hab2 hc1 hc2, mul_act_apply ha1 ha2 hb1 hb2,
            mul_assoc a2 b2 c2, mul_assoc a1 b1 c1,
            mul_act_apply ha1 ha2 hbc1 hbc2, mul_act_apply hb1 hb2 hc1 hc2,
            hmul_ab, hmul_bc]
        by_cases ha : a2 = a1 <;> by_cases hb : b2 = b1 <;> by_cases hc : c2 = c1 <;>
          simp [ha, hb, hc, add_assoc]
      · have hij' : i ∉ ((A * B) * C).basis ∨ j ∉ ((A * B) * C).basis := not_and_or.mp hij
        have hij'' : i ∉ (A * (B * C)).basis ∨ j ∉ (A * (B * C)).basis := by
          rwa [← hbasis]
        rw [((A * B) * C).act_outside j i hij', (A * (B * C)).act_outside j i hij'']

/-- Universal builder of a nonzero graded H-module supported at a single real tag coordinate. -/
def ofFin (r : ℝ) (d : ℕ) (hd : 0 < d) (dg : Fin d → ℤ) (M : Fin d → Fin d → ZMod 2)
    (hdeg : ∀ j i, M j i ≠ 0 → dg j = dg i - 1)
    (hsq : ∀ k i, ∑ j : Fin d, M k j * M j i = 0) : NZ where
  shape := Finsupp.single r 1
  basis := Finset.univ.image (fun i : Fin d => Key.single r i.val)
  basis_nonempty := ⟨Key.single r 0,
    Finset.mem_image.mpr ⟨⟨0, hd⟩, Finset.mem_univ _, rfl⟩⟩
  basis_shape k hk t := by
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    by_cases ht : t = r <;> simp [ht]
  deg k :=
    if h : ∃ i : Fin d, k = Key.single r i.val then dg h.choose else 0
  deg_outside k hk := by
    have hnot : ¬ ∃ i : Fin d, k = Key.single r i.val := by
      rintro ⟨i, rfl⟩
      exact hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp [hnot]
  act j i :=
    if hj : ∃ a : Fin d, j = Key.single r a.val then
      if hi : ∃ b : Fin d, i = Key.single r b.val then
        M hj.choose hi.choose
      else 0
    else 0
  act_outside j i hij := by
    rcases hij with hi | hj
    · have hnot : ¬ ∃ b : Fin d, i = Key.single r b.val := by
        rintro ⟨b, rfl⟩
        exact hi (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
      simp [hnot]
    · have hnot : ¬ ∃ a : Fin d, j = Key.single r a.val := by
        rintro ⟨a, rfl⟩
        exact hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      simp [hnot]
  act_deg j i hne := by
    have hj : ∃ a : Fin d, j = Key.single r a.val := by
      by_contra h; exact hne (by simp [h])
    have hi : ∃ b : Fin d, i = Key.single r b.val := by
      by_contra h; exact hne (by simp [hj, h])
    simp only [hj, hi, ↓reduceDIte] at hne ⊢
    exact hdeg hj.choose hi.choose hne
  act_sq k i := by
    by_cases hk : ∃ a : Fin d, k = Key.single r a.val
    · by_cases hi : ∃ b : Fin d, i = Key.single r b.val
      · rw [Finset.sum_image (by
          intro x _ y _ h
          exact Fin.ext (Key.single_injective r h))]
        have hterm : ∀ x : Fin d,
            (if hj : ∃ a : Fin d, k = Key.single r a.val then
              if hx : ∃ b : Fin d, Key.single r x.val = Key.single r b.val then
                M hj.choose hx.choose
              else 0
            else 0) *
            (if hx : ∃ a : Fin d, Key.single r x.val = Key.single r a.val then
              if hi' : ∃ b : Fin d, i = Key.single r b.val then
                M hx.choose hi'.choose
              else 0
            else 0) = M hk.choose x * M x hi.choose := by
          intro x
          have hx : ∃ b : Fin d, Key.single r x.val = Key.single r b.val := ⟨x, rfl⟩
          have hch : hx.choose = x := Fin.ext (Key.single_injective r hx.choose_spec.symm)
          simp only [hk, hi, hx, ↓reduceDIte, hch]
        simp_rw [hterm]
        exact hsq hk.choose hi.choose
      · apply Finset.sum_eq_zero
        intro j _
        simp [hi]
    · apply Finset.sum_eq_zero
      intro j _
      simp [hk]

theorem ofFin_mem_basis (r : ℝ) (d : ℕ) (hd : 0 < d) (dg : Fin d → ℤ)
    (M : Fin d → Fin d → ZMod 2) hdeg hsq (i : Fin d) :
    Key.single r i.val ∈ (ofFin r d hd dg M hdeg hsq).basis :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem ofFin_deg (r : ℝ) (d : ℕ) (hd : 0 < d) (dg : Fin d → ℤ)
    (M : Fin d → Fin d → ZMod 2) hdeg hsq (i : Fin d) :
    (ofFin r d hd dg M hdeg hsq).deg (Key.single r i.val) = dg i := by
  have hi : ∃ a : Fin d, Key.single r i.val = Key.single r a.val := ⟨i, rfl⟩
  have hch : hi.choose = i := Fin.ext (Key.single_injective r hi.choose_spec.symm)
  change (if h : ∃ a : Fin d, Key.single r i.val = Key.single r a.val then dg h.choose else 0) = dg i
  rw [dif_pos hi, hch]

theorem ofFin_act (r : ℝ) (d : ℕ) (hd : 0 < d) (dg : Fin d → ℤ)
    (M : Fin d → Fin d → ZMod 2) hdeg hsq (j i : Fin d) :
    (ofFin r d hd dg M hdeg hsq).act (Key.single r j.val) (Key.single r i.val) = M j i := by
  have hj : ∃ a : Fin d, Key.single r j.val = Key.single r a.val := ⟨j, rfl⟩
  have hi : ∃ b : Fin d, Key.single r i.val = Key.single r b.val := ⟨i, rfl⟩
  have hcj : hj.choose = j := Fin.ext (Key.single_injective r hj.choose_spec.symm)
  have hci : hi.choose = i := Fin.ext (Key.single_injective r hi.choose_spec.symm)
  change (if h1 : ∃ a : Fin d, Key.single r j.val = Key.single r a.val then
    if h2 : ∃ b : Fin d, Key.single r i.val = Key.single r b.val then M h1.choose h2.choose else 0 else 0) = M j i
  rw [dif_pos hj, dif_pos hi, hcj, hci]

/-- Retag a nonzero object to sit strictly at real coordinate r. -/
def retag (A : NZ) (r : ℝ) : NZ :=
  let e : Fin A.basis.card ≃ A.basis := A.basis.equivFin.symm
  ofFin r A.basis.card A.basis_nonempty.card_pos
    (fun i => A.deg (e i).val)
    (fun j i => A.act (e j).val (e i).val)
    (fun j i h => A.act_deg (e j).val (e i).val h)
    (fun k i => by
      have h := A.act_sq (e k).val (e i).val
      rw [← Finset.sum_attach A.basis] at h
      simpa using (Equiv.sum_comp e (fun x : A.basis => A.act (e k).val x.val * A.act x.val (e i).val)).trans h)

theorem retag_mul_comm (A B : NZ) {r s : ℝ} (hrs : r ≠ s) :
    A.retag r * B.retag s = B.retag s * A.retag r := by
  set X := A.retag r
  set Y := B.retag s
  have hX : ∀ k ∈ X.basis, ∃ m : ℕ, k = Key.single r m := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    exact ⟨i.val, rfl⟩
  have hY : ∀ k ∈ Y.basis, ∃ n : ℕ, k = Key.single s n := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    exact ⟨i.val, rfl⟩
  have hcomm : ∀ a ∈ X.basis, ∀ b ∈ Y.basis, a * b = b * a := by
    intro a ha b hb
    obtain ⟨m, rfl⟩ := hX a ha
    obtain ⟨n, rfl⟩ := hY b hb
    exact Key.single_mul_comm hrs m n
  have hbasis : (X * Y).basis = (Y * X).basis := by
    ext k
    simp only [mul_basis, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨b, a, ⟨hb, ha⟩, (hcomm a ha b hb).symm⟩
    · rintro ⟨b, a, ⟨hb, ha⟩, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, hcomm a ha b hb⟩
  apply ext
  · exact add_comm X.shape Y.shape
  · exact hbasis
  · ext k
    by_cases hk : k ∈ (X * Y).basis
    · simp only [mul_basis, Finset.mem_image, Finset.mem_product, Prod.exists] at hk
      rcases hk with ⟨a, b, ⟨ha, hb⟩, rfl⟩
      rw [mul_deg_apply ha hb, hcomm a ha b hb, mul_deg_apply hb ha, add_comm]
    · have hk' : k ∉ (Y * X).basis := by rwa [← hbasis]
      rw [(X * Y).deg_outside k hk, (Y * X).deg_outside k hk']
  · ext j i
    by_cases hij : i ∈ (X * Y).basis ∧ j ∈ (X * Y).basis
    · rcases hij with ⟨hi, hj⟩
      simp only [mul_basis, Finset.mem_image, Finset.mem_product, Prod.exists] at hi hj
      rcases hi with ⟨a1, b1, ⟨ha1, hb1⟩, rfl⟩
      rcases hj with ⟨a2, b2, ⟨ha2, hb2⟩, rfl⟩
      rw [mul_act_apply ha1 ha2 hb1 hb2, hcomm a1 ha1 b1 hb1, hcomm a2 ha2 b2 hb2,
          mul_act_apply hb1 hb2 ha1 ha2, add_comm]
    · have hij' : i ∉ (X * Y).basis ∨ j ∉ (X * Y).basis := not_and_or.mp hij
      have hij'' : i ∉ (Y * X).basis ∨ j ∉ (Y * X).basis := by rwa [← hbasis]
      rw [(X * Y).act_outside j i hij', (Y * X).act_outside j i hij'']

end NZ

/-- Object type in Type 1: zero (none) or a nonzero graded H-module (some m). -/
abbrev Obj : Type 1 := ULift.{1, 0} (Option NZ)

namespace Obj

abbrev zero : Obj := ULift.up none
abbrev ofNZ (m : NZ) : Obj := ULift.up (some m)
abbrev one : Obj := ofNZ 1

instance : Zero Obj := ⟨zero⟩

def mul (A B : Obj) : Obj :=
  match A.down, B.down with
  | some m, some n => ofNZ (m * n)
  | _, _ => zero

instance : One Obj := ⟨one⟩
instance : Mul Obj := ⟨mul⟩

instance : Monoid Obj where
  one := 1
  mul := (· * ·)
  mul_assoc A B C := by
    rcases A with ⟨_ | a⟩ <;> rcases B with ⟨_ | b⟩ <;> rcases C with ⟨_ | c⟩
    all_goals first | rfl | exact congrArg ofNZ (mul_assoc a b c)
  one_mul A := by
    rcases A with ⟨_ | a⟩
    · rfl
    · exact congrArg ofNZ (one_mul a)
  mul_one A := by
    rcases A with ⟨_ | a⟩
    · rfl
    · exact congrArg ofNZ (mul_one a)

def shape (A : Obj) : ℝ →₀ ℕ :=
  match A.down with
  | some m => m.shape
  | none => 0

def basis (A : Obj) : Finset Key :=
  match A.down with
  | some m => m.basis
  | none => ∅

def deg (A : Obj) (k : Key) : ℤ :=
  match A.down with
  | some m => m.deg k
  | none => 0

def act (A : Obj) (j i : Key) : ZMod 2 :=
  match A.down with
  | some m => m.act j i
  | none => 0

@[simp] theorem zero_basis : (0 : Obj).basis = ∅ := rfl
@[simp] theorem one_basis : (1 : Obj).basis = {1} := rfl
@[simp] theorem zero_shape : (0 : Obj).shape = 0 := rfl
@[simp] theorem one_shape : (1 : Obj).shape = 0 := rfl

theorem mul_zero (A : Obj) : A * 0 = 0 := by
  rcases A with ⟨_ | a⟩ <;> rfl

theorem zero_mul (A : Obj) : 0 * A = 0 := by
  rcases A with ⟨_ | a⟩ <;> rfl

theorem basis_shape (A : Obj) {k : Key} (hk : k ∈ A.basis) (r : ℝ) :
    (k.val r).length = A.shape r := by
  rcases A with ⟨_ | m⟩
  · cases hk
  · exact m.basis_shape k hk r

theorem mul_basis (A B : Obj) :
    (A * B).basis = (A.basis ×ˢ B.basis).image (fun p => p.1 * p.2) := by
  rcases A with ⟨_ | a⟩ <;> rcases B with ⟨_ | b⟩
  · simp [HMul.hMul, Mul.mul, mul, basis, zero]
  · simp [HMul.hMul, Mul.mul, mul, basis, zero]
  · simp [HMul.hMul, Mul.mul, mul, basis, zero]
  · exact NZ.mul_basis a b

theorem mul_mem_basis {A B : Obj} {a b : Key} (ha : a ∈ A.basis) (hb : b ∈ B.basis) :
    a * b ∈ (A * B).basis := by
  rw [mul_basis]
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

theorem mul_deg_apply {A B : Obj} {a b : Key} (ha : a ∈ A.basis) (hb : b ∈ B.basis) :
    (A * B).deg (a * b) = A.deg a + B.deg b := by
  rcases A with ⟨_ | m⟩
  · cases ha
  · rcases B with ⟨_ | n⟩
    · cases hb
    · exact NZ.mul_deg_apply ha hb

theorem mul_act_apply {A B : Obj} {a1 a2 b1 b2 : Key}
    (ha1 : a1 ∈ A.basis) (ha2 : a2 ∈ A.basis) (hb1 : b1 ∈ B.basis) (hb2 : b2 ∈ B.basis) :
    (A * B).act (a2 * b2) (a1 * b1) =
      (if b2 = b1 then A.act a2 a1 else 0) + (if a2 = a1 then B.act b2 b1 else 0) := by
  rcases A with ⟨_ | m⟩
  · cases ha1
  · rcases B with ⟨_ | n⟩
    · cases hb1
    · exact NZ.mul_act_apply ha1 ha2 hb1 hb2

theorem act_outside (A : Obj) (j i : Key) (h : i ∉ A.basis ∨ j ∉ A.basis) :
    A.act j i = 0 := by
  rcases A with ⟨_ | m⟩
  · rfl
  · exact m.act_outside j i h

theorem act_deg (A : Obj) (j i : Key) (h : A.act j i ≠ 0) :
    A.deg j = A.deg i - 1 := by
  rcases A with ⟨_ | m⟩
  · exact False.elim (h rfl)
  · exact m.act_deg j i h

theorem act_sq (A : Obj) (k i : Key) :
    ∑ j ∈ A.basis, A.act k j * A.act j i = 0 := by
  rcases A with ⟨_ | m⟩
  · simp [basis]
  · exact m.act_sq k i

theorem basis_eq_empty_iff (A : Obj) : A.basis = ∅ ↔ A = 0 := by
  rcases A with ⟨_ | m⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => False.elim (m.basis_nonempty.ne_empty h), fun h => by cases h⟩

def tag (A : Obj) (r : ℝ) : Obj :=
  match A.down with
  | some m => ofNZ (m.retag r)
  | none => 0

theorem tag_mul_comm (A B : Obj) {r s : ℝ} (hrs : r ≠ s) :
    A.tag r * B.tag s = B.tag s * A.tag r := by
  rcases A with ⟨_ | a⟩ <;> rcases B with ⟨_ | b⟩
  · rfl
  · simp [tag, zero_mul, mul_zero]
  · simp [tag, zero_mul, mul_zero]
  · change ofNZ (a.retag r * b.retag s) = ofNZ (b.retag s * a.retag r)
    rw [NZ.retag_mul_comm a b hrs]

/-- Direct sum of two objects. -/
def plus (A B : Obj) : Obj :=
  let d := A.basis.card + B.basis.card
  if hd : 0 < d then
    let eA : Fin A.basis.card ≃ A.basis := A.basis.equivFin.symm
    let eB : Fin B.basis.card ≃ B.basis := B.basis.equivFin.symm
    let e : Fin d ≃ A.basis ⊕ B.basis := finSumFinEquiv.symm.trans (Equiv.sumCongr eA eB)
    let dg : Fin d → ℤ := fun i =>
      match e i with
      | Sum.inl x => A.deg x.val
      | Sum.inr y => B.deg y.val
    let M : Fin d → Fin d → ZMod 2 := fun j i =>
      match e j, e i with
      | Sum.inl y, Sum.inl x => A.act y.val x.val
      | Sum.inr y, Sum.inr x => B.act y.val x.val
      | _, _ => 0
    ofNZ (NZ.ofFin 0 d hd dg M
      (fun j i h => by
        dsimp only [dg, M] at h ⊢
        cases h1 : e j <;> cases h2 : e i <;> simp [h1, h2] at h ⊢
        · exact A.act_deg _ _ h
        · exact B.act_deg _ _ h)
      (fun k i => by
        have heq : (∑ j : Fin d, M k j * M j i) =
            ∑ s : A.basis ⊕ B.basis,
              (match e k, s with
                | Sum.inl y, Sum.inl x => A.act y.val x.val
                | Sum.inr y, Sum.inr x => B.act y.val x.val
                | _, _ => 0) *
              (match s, e i with
                | Sum.inl y, Sum.inl x => A.act y.val x.val
                | Sum.inr y, Sum.inr x => B.act y.val x.val
                | _, _ => 0) :=
          Equiv.sum_comp e (fun s =>
            (match e k, s with
              | Sum.inl y, Sum.inl x => A.act y.val x.val
              | Sum.inr y, Sum.inr x => B.act y.val x.val
              | _, _ => 0) *
            (match s, e i with
              | Sum.inl y, Sum.inl x => A.act y.val x.val
              | Sum.inr y, Sum.inr x => B.act y.val x.val
              | _, _ => 0))
        rw [heq, Fintype.sum_sum_type]
        cases hk : e k <;> cases hi : e i
        · simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
          simpa using (Finset.sum_attach A.basis (fun j => A.act _ j * A.act j _)).trans (A.act_sq _ _)
        · simp
        · simp
        · simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
          simpa using (Finset.sum_attach B.basis (fun j => B.act _ j * B.act j _)).trans (B.act_sq _ _)))
  else 0

end Obj

/-- Ambient element ring: MonoidAlgebra over ZMod 2 of the monoid Obj x Key. -/
abbrev El : Type 1 := MonoidAlgebra (ZMod 2) (Obj × Key)

namespace El

def basisVec (A : Obj) (k : Key) : El := MonoidAlgebra.single (A, k) (1 : ZMod 2)

@[simp] theorem basisVec_mul (A B : Obj) (a b : Key) :
    basisVec A a * basisVec B b = basisVec (A * B) (a * b) := by
  simp [basisVec, MonoidAlgebra.single_mul_single]

@[simp] theorem one_eq_basisVec : (1 : El) = basisVec 1 1 := rfl

theorem basisVec_apply (A : Obj) (k : Key) (p : Obj × Key) :
    (basisVec A k).coeff p = if (A, k) = p then 1 else 0 :=
  MonoidAlgebra.coeff_single_apply

theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → El) (p : Obj × Key) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

/-- Convert any AddSubgroup of El into a ZMod 2-submodule with identical carrier. -/
def toSubmodule (U : AddSubgroup El) : Submodule (ZMod 2) El :=
  { carrier := U, add_mem' := U.add_mem', zero_mem' := U.zero_mem',
    smul_mem' := fun c {x} hx => by
      fin_cases c
      · change (0 : ZMod 2) • x ∈ U
        rw [zero_smul]
        exact U.zero_mem
      · change (1 : ZMod 2) • x ∈ U
        rw [one_smul]
        exact hx }

/-- Convert any AddMonoidHom on El into a ZMod 2-linear map. -/
def toLinearMap (f : El →+ El) : El →ₗ[ZMod 2] El where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    fin_cases c
    · change f ((0 : ZMod 2) • x) = (0 : ZMod 2) • f x
      simp
    · change f ((1 : ZMod 2) • x) = (1 : ZMod 2) • f x
      simp

/-- Fiber of object A: elements supported on {A} x A.basis. -/
def fiber (A : Obj) : AddSubgroup El :=
  { carrier := { x : El | ∀ p : Obj × Key, x.coeff p ≠ 0 → p.1 = A ∧ p.2 ∈ A.basis },
    zero_mem' := fun p hp => False.elim (hp rfl), add_mem' := fun {x y} hx hy p hp => by
      by_cases hxp : x.coeff p ≠ 0
      · exact hx p hxp
      · have hx0 : x.coeff p = 0 := not_not.mp hxp
        have hyp : y.coeff p ≠ 0 := by
          intro hy0
          apply hp
          change x.coeff p + y.coeff p = 0
          rw [hx0, hy0, add_zero]
        exact hy p hyp,
    neg_mem' := fun {x} hx p hp => by
      apply hx p
      intro h0
      apply hp
      change -(x.coeff p) = 0
      rw [h0, neg_zero] }

theorem mem_fiber_iff (A : Obj) (x : El) :
    x ∈ fiber A ↔ ∀ p : Obj × Key, x.coeff p ≠ 0 → p.1 = A ∧ p.2 ∈ A.basis := Iff.rfl

theorem basisVec_mem_fiber {A : Obj} {k : Key} (hk : k ∈ A.basis) :
    basisVec A k ∈ fiber A := by
  intro p hp
  rw [basisVec_apply] at hp
  by_cases h : (A, k) = p
  · subst h; exact ⟨rfl, hk⟩
  · rw [if_neg h] at hp; exact False.elim (hp rfl)

theorem eq_sum_basisVec {A : Obj} {x : El} (hx : x ∈ fiber A) :
    x = ∑ k ∈ A.basis, x.coeff (A, k) • basisVec A k := by
  apply MonoidAlgebra.coeff_injective
  ext ⟨B, j⟩
  change x.coeff (B, j) = (∑ k ∈ A.basis, x.coeff (A, k) • basisVec A k).coeff (B, j)
  rw [coeff_finset_sum]
  by_cases h : B = A ∧ j ∈ A.basis
  · rcases h with ⟨rfl, hj⟩
    rw [Finset.sum_eq_single j]
    · simp [basisVec]
    · intro k _ hkj
      simp [MonoidAlgebra.coeff_smul_apply, basisVec_apply, hkj]
    · intro hj'; exact False.elim (hj' hj)
  · have hzero : x.coeff (B, j) = 0 := by
      by_contra hne
      exact h (hx (B, j) hne)
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hne : (A, k) ≠ (B, j) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact h ⟨rfl, hk⟩
    simp [MonoidAlgebra.coeff_smul_apply, basisVec_apply, hne]

/-- Projection onto fiber A. -/
def pr (A : Obj) : El →+ El where
  toFun x := ∑ k ∈ A.basis, x.coeff (A, k) • basisVec A k
  map_zero' := by simp
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

theorem pr_apply (A : Obj) (x : El) :
    pr A x = ∑ k ∈ A.basis, x.coeff (A, k) • basisVec A k := rfl

theorem pr_mem (A : Obj) (x : El) : pr A x ∈ fiber A :=
  (fiber A).sum_mem fun k hk =>
    (toSubmodule (fiber A)).smul_mem (x.coeff (A, k)) (basisVec_mem_fiber hk)

theorem pr_self (A : Obj) {x : El} (hx : x ∈ fiber A) : pr A x = x :=
  (eq_sum_basisVec hx).symm

theorem pr_ne {A B : Obj} (hAB : A ≠ B) {x : El} (hx : x ∈ fiber B) : pr A x = 0 := by
  rw [pr_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hzero : x.coeff (A, k) = 0 := by
    by_contra hne
    exact hAB (hx (A, k) hne).1
  simp [hzero]

theorem pr_basisVec_self (A : Obj) {k : Key} (hk : k ∈ A.basis) :
    pr A (basisVec A k) = basisVec A k :=
  pr_self A (basisVec_mem_fiber hk)

theorem pr_basisVec_ne {A B : Obj} (hAB : A ≠ B) {k : Key} (hk : k ∈ B.basis) :
    pr A (basisVec B k) = 0 :=
  pr_ne hAB (basisVec_mem_fiber hk)

theorem pr_comp_pr_self (A : Obj) (x : El) : pr A (pr A x) = pr A x :=
  pr_self A (pr_mem A x)

theorem fiber_zero : fiber 0 = ⊥ := by
  ext x
  simp only [AddSubgroup.mem_bot, mem_fiber_iff, Obj.zero_basis, Finset.notMem_empty, and_false]
  constructor
  · intro h
    apply MonoidAlgebra.coeff_injective
    ext p
    by_contra hne
    exact h p hne
  · rintro rfl p hp
    exact hp rfl

theorem fiber_eq_bot_iff (A : Obj) : fiber A = ⊥ ↔ A = 0 := by
  constructor
  · intro h
    rw [← Obj.basis_eq_empty_iff]
    by_contra hne
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hmem : basisVec A k ∈ fiber A := basisVec_mem_fiber hk
    rw [h, AddSubgroup.mem_bot] at hmem
    have h1 : (basisVec A k).coeff (A, k) = 0 := by rw [hmem]; rfl
    rw [basisVec_apply, if_pos rfl] at h1
    exact one_ne_zero h1
  · rintro rfl
    exact fiber_zero

theorem fiber_mul_mem {A B : Obj} {x y : El} (hx : x ∈ fiber A) (hy : y ∈ fiber B) :
    x * y ∈ fiber (A * B) := by
  rw [eq_sum_basisVec hx, eq_sum_basisVec hy, Finset.sum_mul]
  refine (fiber (A * B)).sum_mem fun a ha => ?_
  rw [Finset.mul_sum]
  refine (fiber (A * B)).sum_mem fun b hb => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, basisVec_mul]
  exact (toSubmodule (fiber (A * B))).smul_mem _ (basisVec_mem_fiber (Obj.mul_mem_basis ha hb))

/-- Degree-n homogeneous projection on fiber A. -/
def projDeg (A : Obj) (n : ℤ) : El →+ El where
  toFun x := ∑ k ∈ A.basis.filter (fun k => A.deg k = n), x.coeff (A, k) • basisVec A k
  map_zero' := by simp
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

theorem projDeg_mem_fiber (A : Obj) (n : ℤ) (x : El) : projDeg A n x ∈ fiber A :=
  (fiber A).sum_mem fun k hk =>
    (toSubmodule (fiber A)).smul_mem _ (basisVec_mem_fiber (Finset.mem_filter.mp hk).1)

theorem projDeg_basisVec (A : Obj) (n : ℤ) {k : Key} (hk : k ∈ A.basis) :
    projDeg A n (basisVec A k) = if A.deg k = n then basisVec A k else 0 := by
  change ∑ j ∈ A.basis.filter (fun j => A.deg j = n), (basisVec A k).coeff (A, j) • basisVec A j = _
  by_cases hd : A.deg k = n
  · rw [if_pos hd, Finset.sum_eq_single k]
    · simp [basisVec_apply]
    · intro j _ hjk; simp [basisVec_apply, hjk.symm]
    · intro hk'; exact False.elim (hk' (Finset.mem_filter.mpr ⟨hk, hd⟩))
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : k ≠ j := by
      rintro rfl
      exact hd (Finset.mem_filter.mp hj).2
    simp [basisVec_apply, hjk]

theorem projDeg_projDeg_self (A : Obj) (n : ℤ) (x : El) :
    projDeg A n (projDeg A n x) = projDeg A n x := by
  change projDeg A n (∑ k ∈ A.basis.filter (fun k => A.deg k = n), x.coeff (A, k) • basisVec A k) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : (toLinearMap (projDeg A n)) (x.coeff (A, k) • basisVec A k) =
      x.coeff (A, k) • projDeg A n (basisVec A k) := map_smul _ _ _
  change (toLinearMap (projDeg A n)) (x.coeff (A, k) • basisVec A k) = _
  rw [h1, projDeg_basisVec A n (Finset.mem_filter.mp hk).1, if_pos (Finset.mem_filter.mp hk).2]

theorem projDeg_projDeg_ne (A : Obj) {m n : ℤ} (hmn : m ≠ n) (x : El) :
    projDeg A m (projDeg A n x) = 0 := by
  change projDeg A m (∑ k ∈ A.basis.filter (fun k => A.deg k = n), x.coeff (A, k) • basisVec A k) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have h1 : (toLinearMap (projDeg A m)) (x.coeff (A, k) • basisVec A k) =
      x.coeff (A, k) • projDeg A m (basisVec A k) := map_smul _ _ _
  change (toLinearMap (projDeg A m)) (x.coeff (A, k) • basisVec A k) = 0
  rw [h1, projDeg_basisVec A m (Finset.mem_filter.mp hk).1,
      if_neg (by rw [(Finset.mem_filter.mp hk).2]; exact hmn.symm), smul_zero]

theorem sum_projDeg_eq_pr (A : Obj) (x : El) :
    ∑ n ∈ A.basis.image A.deg, projDeg A n x = pr A x := by
  change ∑ n ∈ A.basis.image A.deg,
    ∑ k ∈ A.basis.filter (fun k => A.deg k = n), x.coeff (A, k) • basisVec A k =
    ∑ k ∈ A.basis, x.coeff (A, k) • basisVec A k
  exact Finset.sum_fiberwise_of_maps_to (f := fun k => x.coeff (A, k) • basisVec A k)
    (g := A.deg) (t := A.basis.image A.deg)
    (fun k hk => Finset.mem_image_of_mem A.deg hk)

/-- The square-zero degree -1 operator x on fiber A. -/
def opT (A : Obj) : El →+ El where
  toFun x := ∑ i ∈ A.basis, x.coeff (A, i) • ∑ j ∈ A.basis, A.act j i • basisVec A j
  map_zero' := by simp
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

theorem opT_mem_fiber (A : Obj) (x : El) : opT A x ∈ fiber A :=
  (fiber A).sum_mem fun _ _ =>
    (toSubmodule (fiber A)).smul_mem _ <|
      (fiber A).sum_mem fun j hj =>
        (toSubmodule (fiber A)).smul_mem _ (basisVec_mem_fiber hj)

theorem opT_basisVec (A : Obj) {i : Key} (hi : i ∈ A.basis) :
    opT A (basisVec A i) = ∑ j ∈ A.basis, A.act j i • basisVec A j := by
  change ∑ k ∈ A.basis, (basisVec A i).coeff (A, k) • _ = _
  rw [Finset.sum_eq_single i]
  · simp [basisVec_apply]
  · intro k _ hki; simp [basisVec_apply, hki.symm]
  · intro hi'; exact False.elim (hi' hi)

theorem opT_pr (A : Obj) (x : El) : opT A (pr A x) = opT A x := by
  change opT A (∑ k ∈ A.basis, x.coeff (A, k) • basisVec A k) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : (toLinearMap (opT A)) (x.coeff (A, k) • basisVec A k) =
      x.coeff (A, k) • opT A (basisVec A k) := map_smul _ _ _
  change (toLinearMap (opT A)) (x.coeff (A, k) • basisVec A k) = _
  rw [h1, opT_basisVec A hk]

theorem opT_mul (A B : Obj) {x y : El} (hx : x ∈ fiber A) (hy : y ∈ fiber B) :
    opT (A * B) (x * y) = opT A x * y + x * opT B y := by
  rw [eq_sum_basisVec hx, eq_sum_basisVec hy]
  simp only [map_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, basisVec_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hsmul : ∀ (c : ZMod 2) (u : El), opT (A * B) (c • u) = c • opT (A * B) u :=
    fun c u => (toLinearMap (opT (A * B))).map_smul c u
  have hsmulA : ∀ (c : ZMod 2) (u : El), opT A (c • u) = c • opT A u :=
    fun c u => (toLinearMap (opT A)).map_smul c u
  have hsmulB : ∀ (c : ZMod 2) (u : El), opT B (c • u) = c • opT B u :=
    fun c u => (toLinearMap (opT B)).map_smul c u
  rw [hsmul, hsmulA, hsmulB]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [mul_comm (x.coeff (A, a)), ← smul_add]
  congr 1
  rw [opT_basisVec (A * B) (Obj.mul_mem_basis ha hb), opT_basisVec A ha, opT_basisVec B hb]
  rw [Obj.mul_basis A B]
  have hinj : ∀ p ∈ A.basis ×ˢ B.basis, ∀ q ∈ A.basis ×ˢ B.basis,
      p.1 * p.2 = q.1 * q.2 → p = q := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
    rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
    have hl := congrArg (Key.leftSplit A.shape) heq
    have hr := congrArg (Key.rightSplit A.shape) heq
    rw [Key.leftSplit_mul A.shape a1 b1 (A.basis_shape ha1),
        Key.leftSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hl
    rw [Key.rightSplit_mul A.shape a1 b1 (A.basis_shape ha1),
        Key.rightSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hr
    exact Prod.ext hl hr
  rw [Finset.sum_image hinj, Finset.sum_product]
  have hterm : ∀ a' ∈ A.basis, ∀ b' ∈ B.basis,
      (A * B).act (a' * b') (a * b) • basisVec (A * B) (a' * b') =
        (if b' = b then A.act a' a • basisVec (A * B) (a' * b') else 0) +
        (if a' = a then B.act b' b • basisVec (A * B) (a' * b') else 0) := by
    intro a' ha' b' hb'
    rw [Obj.mul_act_apply ha ha' hb hb', add_smul]
    split_ifs <;> simp
  have hsplit : (∑ a' ∈ A.basis, ∑ b' ∈ B.basis,
      (A * B).act (a' * b') (a * b) • basisVec (A * B) (a' * b')) =
      (∑ a' ∈ A.basis, ∑ b' ∈ B.basis, if b' = b then A.act a' a • basisVec (A * B) (a' * b') else 0) +
      (∑ a' ∈ A.basis, ∑ b' ∈ B.basis, if a' = a then B.act b' b • basisVec (A * B) (a' * b') else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a' ha' => Finset.sum_congr rfl fun b' hb' => hterm a' ha' b' hb'
  rw [hsplit]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [Algebra.smul_mul_assoc]
    · intro b' _ hb'; simp [hb']
    · intro hb'; exact False.elim (hb' hb)
  · rw [Finset.mul_sum, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b' _ => ?_
      simp [Algebra.mul_smul_comm]
    · intro a' _ ha'; simp [ha']
    · intro ha'; exact False.elim (ha' ha)

theorem projDeg_mul (A B : Obj) (n : ℤ) {x y : El} (hx : x ∈ fiber A) (hy : y ∈ fiber B) :
    projDeg (A * B) n (x * y) =
      ∑ p ∈ A.basis.image A.deg, projDeg A p x * projDeg B (n - p) y := by
  rw [eq_sum_basisVec hx, eq_sum_basisVec hy]
  simp only [map_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, basisVec_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hsmul : ∀ (c : ZMod 2) (u : El), projDeg (A * B) n (c • u) = c • projDeg (A * B) n u :=
    fun c u => (toLinearMap (projDeg (A * B) n)).map_smul c u
  have hsmulA : ∀ (p : ℤ) (c : ZMod 2) (u : El), projDeg A p (c • u) = c • projDeg A p u :=
    fun p c u => (toLinearMap (projDeg A p)).map_smul c u
  have hsmulB : ∀ (q : ℤ) (c : ZMod 2) (u : El), projDeg B q (c • u) = c • projDeg B q u :=
    fun q c u => (toLinearMap (projDeg B q)).map_smul c u
  rw [hsmul, projDeg_basisVec (A * B) n (Obj.mul_mem_basis ha hb), Obj.mul_deg_apply ha hb]
  rw [Finset.sum_eq_single (A.deg a)]
  · rw [hsmulA, hsmulB, projDeg_basisVec A (A.deg a) ha, if_pos rfl,
        projDeg_basisVec B (n - A.deg a) hb]
    have hiff : B.deg b = n - A.deg a ↔ A.deg a + B.deg b = n := by omega
    by_cases h : A.deg a + B.deg b = n
    · rw [if_pos h, if_pos (hiff.mpr h), Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_smul, basisVec_mul, mul_comm (y.coeff (B, b))]
    · rw [if_neg h, if_neg (mt hiff.mp h)]
      simp
  · intro p _ hp
    rw [hsmulA, projDeg_basisVec A p ha, if_neg hp.symm, smul_zero, zero_mul]
  · intro ha'; exact False.elim (ha' (Finset.mem_image_of_mem A.deg ha))

/-- Good graded H-submodule inside fiber A. -/
structure IsGood (A : Obj) (U : AddSubgroup El) : Prop where
  le_fiber : U ≤ fiber A
  graded : ∀ n : ℤ, ∀ x ∈ U, projDeg A n x ∈ U
  t_inv : ∀ x ∈ U, opT A x ∈ U

/-- Admissible global Cut subgroup in El. -/
structure IsAdm (U : AddSubgroup El) : Prop where
  closed : ∀ A : Obj, ∀ x ∈ U, pr A x ∈ U
  good_piece : ∀ A : Obj, IsGood A (U ⊓ fiber A)
  finite : ∃ s : Finset Obj, ∀ x ∈ U, ∑ A ∈ s, pr A x = x

/-- Graded H-module homomorphism from A to B (zero outside fiber A, landing in fiber B). -/
structure IsHom (A B : Obj) (f : El →+ El) : Prop where
  src_eq : ∀ x, f (pr A x) = f x
  tgt_mem : ∀ x, f x ∈ fiber B
  graded : ∀ n : ℤ, ∀ x, projDeg B n (f x) = f (projDeg A n x)
  t_comm : ∀ x, opT B (f x) = f (opT A x)

theorem isGood_bot (A : Obj) : IsGood A ⊥ where
  le_fiber := bot_le
  graded n x hx := by rw [AddSubgroup.mem_bot.mp hx, map_zero]; exact AddSubgroup.zero_mem _
  t_inv x hx := by rw [AddSubgroup.mem_bot.mp hx, map_zero]; exact AddSubgroup.zero_mem _

theorem isGood_fiber (A : Obj) : IsGood A (fiber A) where
  le_fiber := le_rfl
  graded n x _ := projDeg_mem_fiber A n x
  t_inv x _ := opT_mem_fiber A x

theorem isGood_inf {A : Obj} {U V : AddSubgroup El} (hu : IsGood A U) (hv : IsGood A V) :
    IsGood A (U ⊓ V) where
  le_fiber := inf_le_left.trans hu.le_fiber
  graded n x hx := ⟨hu.graded n x hx.1, hv.graded n x hx.2⟩
  t_inv x hx := ⟨hu.t_inv x hx.1, hv.t_inv x hx.2⟩

theorem isGood_sup {A : Obj} {U V : AddSubgroup El} (hu : IsGood A U) (hv : IsGood A V) :
    IsGood A (U ⊔ V) where
  le_fiber := sup_le hu.le_fiber hv.le_fiber
  graded n x hx := by
    rcases AddSubgroup.mem_sup.mp hx with ⟨u, hmu, v, hmv, rfl⟩
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_, hu.graded n u hmu, _, hv.graded n v hmv, rfl⟩
  t_inv x hx := by
    rcases AddSubgroup.mem_sup.mp hx with ⟨u, hmu, v, hmv, rfl⟩
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_, hu.t_inv u hmu, _, hv.t_inv v hmv, rfl⟩

theorem isHom_zero (A B : Obj) : IsHom A B 0 where
  src_eq _ := rfl
  tgt_mem _ := AddSubgroup.zero_mem _
  graded _ _ := by simp
  t_comm _ := by simp

theorem isHom_add {A B : Obj} {f g : El →+ El} (hf : IsHom A B f) (hg : IsHom A B g) :
    IsHom A B (f + g) where
  src_eq x := by simp [hf.src_eq x, hg.src_eq x]
  tgt_mem x := (fiber B).add_mem (hf.tgt_mem x) (hg.tgt_mem x)
  graded n x := by simp [map_add, hf.graded n x, hg.graded n x]
  t_comm x := by simp [map_add, hf.t_comm x, hg.t_comm x]

theorem isHom_neg {A B : Obj} {f : El →+ El} (hf : IsHom A B f) :
    IsHom A B (-f) where
  src_eq x := by simp [hf.src_eq x]
  tgt_mem x := (fiber B).neg_mem (hf.tgt_mem x)
  graded n x := by simp [map_neg, hf.graded n x]
  t_comm x := by simp [map_neg, hf.t_comm x]

theorem isHom_id (A : Obj) : IsHom A A (pr A) where
  src_eq x := pr_comp_pr_self A x
  tgt_mem x := pr_mem A x
  graded n x := by
    rw [pr_self A (projDeg_mem_fiber A n x)]
    change projDeg A n (∑ k ∈ A.basis, x.coeff (A, k) • basisVec A k) = _
    rw [map_sum]
    have h : ∀ k ∈ A.basis, projDeg A n (x.coeff (A, k) • basisVec A k) =
        if A.deg k = n then x.coeff (A, k) • basisVec A k else 0 := by
      intro k hk
      have h1 : projDeg A n (x.coeff (A, k) • basisVec A k) = x.coeff (A, k) • projDeg A n (basisVec A k) :=
        (toLinearMap (projDeg A n)).map_smul _ _
      rw [h1, projDeg_basisVec A n hk]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
    rfl
  t_comm x := by
    rw [pr_self A (opT_mem_fiber A x), opT_pr A x]

theorem isHom_comp {A B C : Obj} {f g : El →+ El} (hf : IsHom A B f) (hg : IsHom B C g) :
    IsHom A C (g.comp f) where
  src_eq x := by simp [hf.src_eq x]
  tgt_mem x := hg.tgt_mem (f x)
  graded n x := by simp [hg.graded n, hf.graded n]
  t_comm x := by simp [hg.t_comm, hf.t_comm]

theorem isHom_ext {A B : Obj} {f g : El →+ El} (hf : IsHom A B f) (hg : IsHom A B g)
    (h : ∀ k ∈ A.basis, f (basisVec A k) = g (basisVec A k)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  rw [← hf.src_eq x, ← hg.src_eq x, pr_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : f (x.coeff (A, k) • basisVec A k) = x.coeff (A, k) • f (basisVec A k) :=
    (toLinearMap f).map_smul _ _
  have h2 : g (x.coeff (A, k) • basisVec A k) = x.coeff (A, k) • g (basisVec A k) :=
    (toLinearMap g).map_smul _ _
  rw [h1, h2, h k hk]

def arrows (A B : Obj) : AddSubgroup (El →+ El) :=
  { carrier := { f | IsHom A B f }, zero_mem' := isHom_zero A B,
    neg_mem' := fun hf => isHom_neg hf, add_mem' := fun hf hg => isHom_add hf hg }

theorem isAdm_bot : IsAdm ⊥ where
  closed A x hx := by rw [AddSubgroup.mem_bot.mp hx, map_zero]; exact AddSubgroup.zero_mem _
  good_piece A := by simpa using isGood_bot A
  finite := ⟨∅, fun x hx => by simp [AddSubgroup.mem_bot.mp hx]⟩

theorem isAdm_fiber (A : Obj) : IsAdm (fiber A) where
  closed B x hx := by
    by_cases h : B = A
    · subst h; rwa [pr_self B hx]
    · rw [pr_ne h hx]; exact AddSubgroup.zero_mem _
  good_piece B := by
    by_cases h : B = A
    · subst h; simpa using isGood_fiber B
    · have heq : fiber A ⊓ fiber B = ⊥ := by
        ext x
        simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
        constructor
        · rintro ⟨hxA, hxB⟩
          have h1 := pr_self B hxB
          rw [pr_ne h hxA] at h1
          exact h1.symm
        · rintro rfl; exact ⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩
      rw [heq]; exact isGood_bot B
  finite := ⟨{A}, fun x hx => by simp [pr_self A hx]⟩

theorem isAdm_inf {U V : AddSubgroup El} (hu : IsAdm U) (hv : IsAdm V) : IsAdm (U ⊓ V) where
  closed A x hx := ⟨hu.closed A x hx.1, hv.closed A x hx.2⟩
  good_piece A := by
    have heq : (U ⊓ V) ⊓ fiber A = (U ⊓ fiber A) ⊓ (V ⊓ fiber A) := by
      ext x; simp [and_assoc, and_left_comm]
    rw [heq]
    exact isGood_inf (hu.good_piece A) (hv.good_piece A)
  finite := by
    obtain ⟨s, hs⟩ := hu.finite
    exact ⟨s, fun x hx => hs x hx.1⟩

theorem isAdm_sup {U V : AddSubgroup El} (hu : IsAdm U) (hv : IsAdm V) : IsAdm (U ⊔ V) where
  closed A x hx := by
    rcases AddSubgroup.mem_sup.mp hx with ⟨u, hmu, v, hmv, rfl⟩
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_, hu.closed A u hmu, _, hv.closed A v hmv, rfl⟩
  good_piece A := by
    have heq : (U ⊔ V) ⊓ fiber A = (U ⊓ fiber A) ⊔ (V ⊓ fiber A) := by
      ext x
      constructor
      · rintro ⟨hx, hxf⟩
        rcases AddSubgroup.mem_sup.mp hx with ⟨u, hmu, v, hmv, rfl⟩
        have hpr : pr A u + pr A v = u + v := by rw [← map_add, pr_self A hxf]
        exact AddSubgroup.mem_sup.mpr
          ⟨pr A u, ⟨hu.closed A u hmu, pr_mem A u⟩, pr A v, ⟨hv.closed A v hmv, pr_mem A v⟩, hpr⟩
      · intro hx
        rcases AddSubgroup.mem_sup.mp hx with ⟨u, ⟨hmu, huf⟩, v, ⟨hmv, hvf⟩, rfl⟩
        exact ⟨AddSubgroup.mem_sup.mpr ⟨u, hmu, v, hmv, rfl⟩, (fiber A).add_mem huf hvf⟩
    rw [heq]
    exact isGood_sup (hu.good_piece A) (hv.good_piece A)
  finite := by
    classical
    obtain ⟨s, hs⟩ := hu.finite
    obtain ⟨t, ht⟩ := hv.finite
    refine ⟨s ∪ t, fun x hx => ?_⟩
    rcases AddSubgroup.mem_sup.mp hx with ⟨u, hmu, v, hmv, rfl⟩
    have hu' : ∑ A ∈ s ∪ t, pr A u = u := by
      conv_rhs => rw [← hs u hmu]
      symm
      apply Finset.sum_subset Finset.subset_union_left
      intro A _ hAs
      have hsum : pr A (∑ B ∈ s, pr B u) = pr A u := by rw [hs u hmu]
      rw [map_sum] at hsum
      have hzero : ∑ B ∈ s, pr A (pr B u) = 0 :=
        Finset.sum_eq_zero fun B hBs => pr_ne (fun h => hAs (by rw [h]; exact hBs)) (pr_mem B u)
      rw [hzero] at hsum
      exact hsum.symm
    have hv' : ∑ A ∈ s ∪ t, pr A v = v := by
      conv_rhs => rw [← ht v hmv]
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro A _ hAt
      have hsum : pr A (∑ B ∈ t, pr B v) = pr A v := by rw [ht v hmv]
      rw [map_sum] at hsum
      have hzero : ∑ B ∈ t, pr A (pr B v) = 0 :=
        Finset.sum_eq_zero fun B hBt => pr_ne (fun h => hAt (by rw [h]; exact hBt)) (pr_mem B v)
      rw [hzero] at hsum
      exact hsum.symm
    simp only [map_add, Finset.sum_add_distrib, hu', hv']

theorem isAdm_map {A B : Obj} {f : El →+ El} {U : AddSubgroup El}
    (hf : IsHom A B f) (hu : IsAdm U) : IsAdm (U.map f) where
  closed C y hy := by
    rcases hy with ⟨x, hx, rfl⟩
    by_cases h : C = B
    · subst h; rw [pr_self C (hf.tgt_mem x)]; exact ⟨x, hx, rfl⟩
    · rw [pr_ne h (hf.tgt_mem x)]; exact AddSubgroup.zero_mem _
  good_piece C := by
    by_cases h : C = B
    · subst h
      have heq : U.map f ⊓ fiber C = U.map f := inf_eq_left.mpr (by
        rintro _ ⟨x, _, rfl⟩; exact hf.tgt_mem x)
      rw [heq]
      refine ⟨by rintro _ ⟨x, _, rfl⟩; exact hf.tgt_mem x, ?_, ?_⟩
      · rintro n _ ⟨x, hx, rfl⟩
        rw [← hf.src_eq x, hf.graded n]
        exact ⟨projDeg A n (pr A x),
          ((hu.good_piece A).graded n (pr A x) ⟨hu.closed A x hx, pr_mem A x⟩).1, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [← hf.src_eq x, hf.t_comm]
        exact ⟨opT A (pr A x),
          ((hu.good_piece A).t_inv (pr A x) ⟨hu.closed A x hx, pr_mem A x⟩).1, rfl⟩
    · have heq : U.map f ⊓ fiber C = ⊥ := by
        ext y
        simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
        constructor
        · rintro ⟨⟨x, _, rfl⟩, hyC⟩
          have h1 := pr_self C hyC
          rw [pr_ne h (hf.tgt_mem x)] at h1
          exact h1.symm
        · rintro rfl; exact ⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩
      rw [heq]; exact isGood_bot C
  finite := ⟨{B}, fun y hy => by
    rcases hy with ⟨x, _, rfl⟩
    simp [pr_self B (hf.tgt_mem x)]⟩

theorem isAdm_comap {A B : Obj} {f : El →+ El} {V : AddSubgroup El}
    (hf : IsHom A B f) (hv : IsAdm V) : IsAdm (fiber A ⊓ V.comap f) where
  closed C x hx := by
    by_cases h : C = A
    · subst h; rwa [pr_self C hx.1]
    · rw [pr_ne h hx.1]; exact AddSubgroup.zero_mem _
  good_piece C := by
    by_cases h : C = A
    · subst h
      have heq : (fiber C ⊓ V.comap f) ⊓ fiber C = fiber C ⊓ V.comap f := by
        ext x; simp [and_assoc]
      rw [heq]
      refine ⟨inf_le_left, ?_, ?_⟩
      · intro n x hx
        refine ⟨projDeg_mem_fiber C n x, ?_⟩
        change f (projDeg C n x) ∈ V
        rw [← hf.graded n x]
        exact ((hv.good_piece B).graded n (f x) ⟨hx.2, hf.tgt_mem x⟩).1
      · intro x hx
        refine ⟨opT_mem_fiber C x, ?_⟩
        change f (opT C x) ∈ V
        rw [← hf.t_comm x]
        exact ((hv.good_piece B).t_inv (f x) ⟨hx.2, hf.tgt_mem x⟩).1
    · have heq : (fiber A ⊓ V.comap f) ⊓ fiber C = ⊥ := by
        ext x
        simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
        constructor
        · rintro ⟨⟨hxA, _⟩, hxC⟩
          have h1 := pr_self C hxC
          rw [pr_ne h hxA] at h1
          exact h1.symm
        · rintro rfl; exact ⟨⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩, AddSubgroup.zero_mem _⟩
      rw [heq]; exact isGood_bot C
  finite := ⟨{A}, fun x hx => by simp [pr_self A hx.1]⟩

/-- Construct a linear map from fiber A to fiber B given its action on basis vectors of A. -/
def mkMap (A : Obj) (g : Key → El) : El →+ El where
  toFun x := ∑ k ∈ A.basis, x.coeff (A, k) • g k
  map_zero' := by simp
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

theorem mkMap_basisVec (A : Obj) (g : Key → El) {k : Key} (hk : k ∈ A.basis) :
    mkMap A g (basisVec A k) = g k := by
  change ∑ j ∈ A.basis, (basisVec A k).coeff (A, j) • g j = g k
  rw [Finset.sum_eq_single k]
  · simp [basisVec_apply]
  · intro j _ hjk; simp [basisVec_apply, hjk.symm]
  · intro hk'; exact False.elim (hk' hk)

theorem mkMap_src (A : Obj) (g : Key → El) (x : El) :
    mkMap A g (pr A x) = mkMap A g x := by
  change mkMap A g (∑ k ∈ A.basis, x.coeff (A, k) • basisVec A k) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : mkMap A g (x.coeff (A, k) • basisVec A k) = x.coeff (A, k) • mkMap A g (basisVec A k) :=
    (toLinearMap (mkMap A g)).map_smul _ _
  rw [h1, mkMap_basisVec A g hk]

theorem mkMap_isHom {A B : Obj} {g : Key → El}
    (htgt : ∀ k ∈ A.basis, g k ∈ fiber B)
    (hdeg : ∀ k ∈ A.basis, ∀ n : ℤ, projDeg B n (g k) = if A.deg k = n then g k else 0)
    (ht : ∀ k ∈ A.basis, opT B (g k) = ∑ j ∈ A.basis, A.act j k • g j) :
    IsHom A B (mkMap A g) where
  src_eq := mkMap_src A g
  tgt_mem x := (fiber B).sum_mem fun k hk =>
    (toSubmodule (fiber B)).smul_mem _ (htgt k hk)
  graded n x := by
    have hsmul : ∀ (c : ZMod 2) (u : El), projDeg B n (c • u) = c • projDeg B n u :=
      fun c u => (toLinearMap (projDeg B n)).map_smul c u
    have hsmul' : ∀ (c : ZMod 2) (u : El), mkMap A g (c • u) = c • mkMap A g u :=
      fun c u => (toLinearMap (mkMap A g)).map_smul c u
    change projDeg B n (∑ k ∈ A.basis, x.coeff (A, k) • g k) =
      mkMap A g (∑ k ∈ A.basis.filter (fun k => A.deg k = n), x.coeff (A, k) • basisVec A k)
    rw [map_sum, map_sum]
    have hL : ∀ k ∈ A.basis, projDeg B n (x.coeff (A, k) • g k) =
        if A.deg k = n then x.coeff (A, k) • g k else 0 := by
      intro k hk
      rw [hsmul, hdeg k hk n]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hL, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hsmul', mkMap_basisVec A g (Finset.mem_filter.mp hk).1]
  t_comm x := by
    have hsmulT : ∀ (c : ZMod 2) (u : El), opT B (c • u) = c • opT B u :=
      fun c u => (toLinearMap (opT B)).map_smul c u
    have hsmulM : ∀ (c : ZMod 2) (u : El), mkMap A g (c • u) = c • mkMap A g u :=
      fun c u => (toLinearMap (mkMap A g)).map_smul c u
    change opT B (∑ k ∈ A.basis, x.coeff (A, k) • g k) =
      mkMap A g (∑ k ∈ A.basis, x.coeff (A, k) • ∑ j ∈ A.basis, A.act j k • basisVec A j)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hsmulT, ht k hk, hsmulM, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hsmulM, mkMap_basisVec A g hj]

/-! ### Direct sum structural morphisms (inl, inr, fst, snd) and graph rule -/

def plusEquiv (A B : Obj) :
    Fin (A.basis.card + B.basis.card) ≃ A.basis ⊕ B.basis :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr A.basis.equivFin.symm B.basis.equivFin.symm)

def inl (A B : Obj) : El →+ El :=
  mkMap A fun k =>
    if hk : k ∈ A.basis then
      let i : Fin (A.basis.card + B.basis.card) := (plusEquiv A B).symm (Sum.inl ⟨k, hk⟩)
      basisVec (A.plus B) (Key.single 0 i.val)
    else 0

def inr (A B : Obj) : El →+ El :=
  mkMap B fun k =>
    if hk : k ∈ B.basis then
      let i : Fin (A.basis.card + B.basis.card) := (plusEquiv A B).symm (Sum.inr ⟨k, hk⟩)
      basisVec (A.plus B) (Key.single 0 i.val)
    else 0

def fst (A B : Obj) : El →+ El :=
  mkMap (A.plus B) fun k =>
    if h : ∃ i : Fin (A.basis.card + B.basis.card), k = Key.single 0 i.val then
      match plusEquiv A B h.choose with
      | Sum.inl x => basisVec A x.val
      | Sum.inr _ => 0
    else 0

def snd (A B : Obj) : El →+ El :=
  mkMap (A.plus B) fun k =>
    if h : ∃ i : Fin (A.basis.card + B.basis.card), k = Key.single 0 i.val then
      match plusEquiv A B h.choose with
      | Sum.inl _ => 0
      | Sum.inr y => basisVec B y.val
    else 0

theorem plus_mem_basis_of_fin {A B : Obj} (i : Fin (A.basis.card + B.basis.card)) :
    Key.single 0 i.val ∈ (A.plus B).basis := by
  have hd : 0 < A.basis.card + B.basis.card := Nat.pos_of_ne_zero (Fin.pos i).ne'
  unfold Obj.plus
  rw [dif_pos hd]
  exact NZ.ofFin_mem_basis 0 _ hd _ _ _ _ i

theorem plus_deg_of_fin {A B : Obj} (i : Fin (A.basis.card + B.basis.card)) :
    (A.plus B).deg (Key.single 0 i.val) =
      match plusEquiv A B i with
      | Sum.inl x => A.deg x.val
      | Sum.inr y => B.deg y.val := by
  have hd : 0 < A.basis.card + B.basis.card := Nat.pos_of_ne_zero (Fin.pos i).ne'
  unfold Obj.plus
  rw [dif_pos hd]
  exact NZ.ofFin_deg 0 _ hd _ _ _ _ i

theorem plus_act_of_fin {A B : Obj} (j i : Fin (A.basis.card + B.basis.card)) :
    (A.plus B).act (Key.single 0 j.val) (Key.single 0 i.val) =
      match plusEquiv A B j, plusEquiv A B i with
      | Sum.inl y, Sum.inl x => A.act y.val x.val
      | Sum.inr y, Sum.inr x => B.act y.val x.val
      | _, _ => 0 := by
  have hd : 0 < A.basis.card + B.basis.card := Nat.pos_of_ne_zero (Fin.pos i).ne'
  unfold Obj.plus
  rw [dif_pos hd]
  exact NZ.ofFin_act 0 _ hd _ _ _ _ j i

theorem plus_basis_eq_image (A B : Obj) :
    (A.plus B).basis = Finset.univ.image (fun i : Fin (A.basis.card + B.basis.card) => Key.single 0 i.val) := by
  by_cases hd : 0 < A.basis.card + B.basis.card
  · unfold Obj.plus
    rw [dif_pos hd]
    rfl
  · have hzero : A.basis.card + B.basis.card = 0 := Nat.eq_zero_of_not_pos hd
    unfold Obj.plus
    rw [dif_neg hd]
    ext k
    simp only [Obj.zero_basis, Finset.notMem_empty, Finset.mem_image, Finset.mem_univ, true_and,
      false_iff, not_exists]
    intro i
    exact Fin.elim0 (hzero ▸ i)

theorem inl_isHom (A B : Obj) : IsHom A (A.plus B) (inl A B) := by
  refine mkMap_isHom ?_ ?_ ?_
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact basisVec_mem_fiber (plus_mem_basis_of_fin _)
  · intro k hk n
    simp only [hk, ↓reduceDIte]
    rw [projDeg_basisVec (A.plus B) n (plus_mem_basis_of_fin _), plus_deg_of_fin,
        Equiv.apply_symm_apply]
  · intro k hk
    simp only [hk, ↓reduceDIte]
    rw [opT_basisVec (A.plus B) (plus_mem_basis_of_fin _), plus_basis_eq_image,
        Finset.sum_image (fun x _ y _ h => Fin.ext (Key.single_injective 0 h))]
    rw [← Equiv.sum_comp (plusEquiv A B).symm]
    rw [Fintype.sum_sum_type]
    have h2 : ∑ y : B.basis,
        (A.plus B).act (Key.single 0 ((plusEquiv A B).symm (Sum.inr y)).val)
          (Key.single 0 ((plusEquiv A B).symm (Sum.inl ⟨k, hk⟩)).val) •
        basisVec (A.plus B) (Key.single 0 ((plusEquiv A B).symm (Sum.inr y)).val) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      rw [plus_act_of_fin, Equiv.apply_symm_apply, Equiv.apply_symm_apply, zero_smul]
    rw [h2, add_zero, ← Finset.sum_attach A.basis]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [plus_act_of_fin, Equiv.apply_symm_apply, Equiv.apply_symm_apply, dif_pos x.2]

theorem inr_isHom (A B : Obj) : IsHom B (A.plus B) (inr A B) := by
  refine mkMap_isHom ?_ ?_ ?_
  · intro k hk
    simp only [hk, ↓reduceDIte]
    exact basisVec_mem_fiber (plus_mem_basis_of_fin _)
  · intro k hk n
    simp only [hk, ↓reduceDIte]
    rw [projDeg_basisVec (A.plus B) n (plus_mem_basis_of_fin _), plus_deg_of_fin,
        Equiv.apply_symm_apply]
  · intro k hk
    simp only [hk, ↓reduceDIte]
    rw [opT_basisVec (A.plus B) (plus_mem_basis_of_fin _), plus_basis_eq_image,
        Finset.sum_image (fun x _ y _ h => Fin.ext (Key.single_injective 0 h))]
    rw [← Equiv.sum_comp (plusEquiv A B).symm]
    rw [Fintype.sum_sum_type]
    have h1 : ∑ x : A.basis,
        (A.plus B).act (Key.single 0 ((plusEquiv A B).symm (Sum.inl x)).val)
          (Key.single 0 ((plusEquiv A B).symm (Sum.inr ⟨k, hk⟩)).val) •
        basisVec (A.plus B) (Key.single 0 ((plusEquiv A B).symm (Sum.inl x)).val) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [plus_act_of_fin, Equiv.apply_symm_apply, Equiv.apply_symm_apply, zero_smul]
    rw [h1, zero_add, ← Finset.sum_attach B.basis]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [plus_act_of_fin, Equiv.apply_symm_apply, Equiv.apply_symm_apply, dif_pos y.2]

theorem fst_isHom (A B : Obj) : IsHom (A.plus B) A (fst A B) := by
  refine mkMap_isHom ?_ ?_ ?_
  · intro k hk
    rw [plus_basis_eq_image] at hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    have hi : ∃ a : Fin (A.basis.card + B.basis.card), Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
    have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci]
    cases plusEquiv A B i with
    | inl x => exact basisVec_mem_fiber x.2
    | inr _ => exact AddSubgroup.zero_mem _
  · intro k hk n
    rw [plus_basis_eq_image] at hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    have hi : ∃ a : Fin (A.basis.card + B.basis.card), Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
    have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci, plus_deg_of_fin]
    cases plusEquiv A B i with
    | inl x => exact projDeg_basisVec A n x.2
    | inr _ => simp
  · intro k hk
    rw [plus_basis_eq_image] at hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    have hi : ∃ a : Fin (A.basis.card + B.basis.card), Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
    have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci, plus_basis_eq_image,
        Finset.sum_image (fun x _ y _ h => Fin.ext (Key.single_injective 0 h))]
    rw [← Equiv.sum_comp (plusEquiv A B).symm, Fintype.sum_sum_type]
    have h2 : ∑ y : B.basis,
        (A.plus B).act (Key.single 0 ((plusEquiv A B).symm (Sum.inr y)).val) (Key.single 0 i.val) •
        (if h : ∃ a : Fin (A.basis.card + B.basis.card),
            Key.single 0 ((plusEquiv A B).symm (Sum.inr y)).val = Key.single 0 a.val then
          match plusEquiv A B h.choose with | Sum.inl x => basisVec A x.val | Sum.inr _ => 0
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      have hy : ∃ a : Fin (A.basis.card + B.basis.card),
          Key.single 0 ((plusEquiv A B).symm (Sum.inr y)).val = Key.single 0 a.val := ⟨_, rfl⟩
      have hcy : hy.choose = (plusEquiv A B).symm (Sum.inr y) :=
        Fin.ext (Key.single_injective 0 hy.choose_spec.symm)
      rw [dif_pos hy, hcy, Equiv.apply_symm_apply, smul_zero]
    rw [h2, add_zero]
    cases he : plusEquiv A B i with
    | inl x =>
      rw [opT_basisVec A x.2, ← Finset.sum_attach A.basis]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : ∃ a : Fin (A.basis.card + B.basis.card),
          Key.single 0 ((plusEquiv A B).symm (Sum.inl y)).val = Key.single 0 a.val := ⟨_, rfl⟩
      have hcy : hy.choose = (plusEquiv A B).symm (Sum.inl y) :=
        Fin.ext (Key.single_injective 0 hy.choose_spec.symm)
      rw [dif_pos hy, hcy, plus_act_of_fin, Equiv.apply_symm_apply, he]
    | inr y =>
      rw [map_zero]
      symm
      apply Finset.sum_eq_zero
      intro x _
      rw [plus_act_of_fin, Equiv.apply_symm_apply, he, zero_smul]

theorem snd_isHom (A B : Obj) : IsHom (A.plus B) B (snd A B) := by
  refine mkMap_isHom ?_ ?_ ?_
  · intro k hk
    rw [plus_basis_eq_image] at hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    have hi : ∃ a : Fin (A.basis.card + B.basis.card), Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
    have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci]
    cases plusEquiv A B i with
    | inl _ => exact AddSubgroup.zero_mem _
    | inr y => exact basisVec_mem_fiber y.2
  · intro k hk n
    rw [plus_basis_eq_image] at hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    have hi : ∃ a : Fin (A.basis.card + B.basis.card), Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
    have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci, plus_deg_of_fin]
    cases plusEquiv A B i with
    | inl _ => simp
    | inr y => exact projDeg_basisVec B n y.2
  · intro k hk
    rw [plus_basis_eq_image] at hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    have hi : ∃ a : Fin (A.basis.card + B.basis.card), Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
    have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci, plus_basis_eq_image,
        Finset.sum_image (fun x _ y _ h => Fin.ext (Key.single_injective 0 h))]
    rw [← Equiv.sum_comp (plusEquiv A B).symm, Fintype.sum_sum_type]
    have h1 : ∑ x : A.basis,
        (A.plus B).act (Key.single 0 ((plusEquiv A B).symm (Sum.inl x)).val) (Key.single 0 i.val) •
        (if h : ∃ a : Fin (A.basis.card + B.basis.card),
            Key.single 0 ((plusEquiv A B).symm (Sum.inl x)).val = Key.single 0 a.val then
          match plusEquiv A B h.choose with | Sum.inl _ => 0 | Sum.inr y => basisVec B y.val
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hx : ∃ a : Fin (A.basis.card + B.basis.card),
          Key.single 0 ((plusEquiv A B).symm (Sum.inl x)).val = Key.single 0 a.val := ⟨_, rfl⟩
      have hcx : hx.choose = (plusEquiv A B).symm (Sum.inl x) :=
        Fin.ext (Key.single_injective 0 hx.choose_spec.symm)
      rw [dif_pos hx, hcx, Equiv.apply_symm_apply, smul_zero]
    rw [h1, zero_add]
    cases he : plusEquiv A B i with
    | inl x =>
      rw [map_zero]
      symm
      apply Finset.sum_eq_zero
      intro y _
      rw [plus_act_of_fin, Equiv.apply_symm_apply, he, zero_smul]
    | inr y =>
      rw [opT_basisVec B y.2, ← Finset.sum_attach B.basis]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : ∃ a : Fin (A.basis.card + B.basis.card),
          Key.single 0 ((plusEquiv A B).symm (Sum.inr z)).val = Key.single 0 a.val := ⟨_, rfl⟩
      have hcz : hz.choose = (plusEquiv A B).symm (Sum.inr z) :=
        Fin.ext (Key.single_injective 0 hz.choose_spec.symm)
      rw [dif_pos hz, hcz, plus_act_of_fin, Equiv.apply_symm_apply, he]

theorem fst_inl (A B : Obj) (x : El) : fst A B (inl A B x) = pr A x := by
  have h := isHom_ext (isHom_comp (inl_isHom A B) (fst_isHom A B)) (isHom_id A) (fun k hk => by
    change fst A B (inl A B (basisVec A k)) = pr A (basisVec A k)
    rw [inl, mkMap_basisVec A _ hk, dif_pos hk, fst, mkMap_basisVec (A.plus B) _ (plus_mem_basis_of_fin _)]
    have hi : ∃ a : Fin (A.basis.card + B.basis.card),
        Key.single 0 ((plusEquiv A B).symm (Sum.inl ⟨k, hk⟩)).val = Key.single 0 a.val := ⟨_, rfl⟩
    have hci : hi.choose = (plusEquiv A B).symm (Sum.inl ⟨k, hk⟩) :=
      Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci, Equiv.apply_symm_apply, pr_basisVec_self A hk])
  exact congrFun (congrArg DFunLike.coe h) x

theorem fst_inr (A B : Obj) (y : El) : fst A B (inr A B y) = 0 := by
  have h := isHom_ext (isHom_comp (inr_isHom A B) (fst_isHom A B)) (isHom_zero B A) (fun k hk => by
    change fst A B (inr A B (basisVec B k)) = 0
    rw [inr, mkMap_basisVec B _ hk, dif_pos hk, fst, mkMap_basisVec (A.plus B) _ (plus_mem_basis_of_fin _)]
    have hi : ∃ a : Fin (A.basis.card + B.basis.card),
        Key.single 0 ((plusEquiv A B).symm (Sum.inr ⟨k, hk⟩)).val = Key.single 0 a.val := ⟨_, rfl⟩
    have hci : hi.choose = (plusEquiv A B).symm (Sum.inr ⟨k, hk⟩) :=
      Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci, Equiv.apply_symm_apply])
  exact congrFun (congrArg DFunLike.coe h) y

theorem snd_inl (A B : Obj) (x : El) : snd A B (inl A B x) = 0 := by
  have h := isHom_ext (isHom_comp (inl_isHom A B) (snd_isHom A B)) (isHom_zero A B) (fun k hk => by
    change snd A B (inl A B (basisVec A k)) = 0
    rw [inl, mkMap_basisVec A _ hk, dif_pos hk, snd, mkMap_basisVec (A.plus B) _ (plus_mem_basis_of_fin _)]
    have hi : ∃ a : Fin (A.basis.card + B.basis.card),
        Key.single 0 ((plusEquiv A B).symm (Sum.inl ⟨k, hk⟩)).val = Key.single 0 a.val := ⟨_, rfl⟩
    have hci : hi.choose = (plusEquiv A B).symm (Sum.inl ⟨k, hk⟩) :=
      Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci, Equiv.apply_symm_apply])
  exact congrFun (congrArg DFunLike.coe h) x

theorem snd_inr (A B : Obj) (y : El) : snd A B (inr A B y) = pr B y := by
  have h := isHom_ext (isHom_comp (inr_isHom A B) (snd_isHom A B)) (isHom_id B) (fun k hk => by
    change snd A B (inr A B (basisVec B k)) = pr B (basisVec B k)
    rw [inr, mkMap_basisVec B _ hk, dif_pos hk, snd, mkMap_basisVec (A.plus B) _ (plus_mem_basis_of_fin _)]
    have hi : ∃ a : Fin (A.basis.card + B.basis.card),
        Key.single 0 ((plusEquiv A B).symm (Sum.inr ⟨k, hk⟩)).val = Key.single 0 a.val := ⟨_, rfl⟩
    have hci : hi.choose = (plusEquiv A B).symm (Sum.inr ⟨k, hk⟩) :=
      Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
    rw [dif_pos hi, hci, Equiv.apply_symm_apply, pr_basisVec_self B hk])
  exact congrFun (congrArg DFunLike.coe h) y

theorem fst_pair (A B : Obj) (x y : El) : fst A B (inl A B x + inr A B y) = pr A x := by
  rw [map_add, fst_inl, fst_inr, add_zero]

theorem snd_pair (A B : Obj) (x y : El) : snd A B (inl A B x + inr A B y) = pr B y := by
  rw [map_add, snd_inl, snd_inr, zero_add]

theorem pair_fst_snd (A B : Obj) (z : El) :
    inl A B (fst A B z) + inr A B (snd A B z) = pr (A.plus B) z := by
  have h := isHom_ext
    (isHom_add (isHom_comp (fst_isHom A B) (inl_isHom A B))
      (isHom_comp (snd_isHom A B) (inr_isHom A B)))
    (isHom_id (A.plus B)) (fun k hk => by
      change inl A B (fst A B (basisVec (A.plus B) k)) +
        inr A B (snd A B (basisVec (A.plus B) k)) = pr (A.plus B) (basisVec (A.plus B) k)
      rw [pr_basisVec_self (A.plus B) hk]
      rw [plus_basis_eq_image] at hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      have hi : ∃ a : Fin (A.basis.card + B.basis.card), Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
      have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
      rw [fst, snd, mkMap_basisVec (A.plus B) _ (plus_mem_basis_of_fin i),
          mkMap_basisVec (A.plus B) _ (plus_mem_basis_of_fin i)]
      simp only [dif_pos hi, hci]
      cases he : plusEquiv A B i with
      | inl x =>
        rw [map_zero, add_zero, inl, mkMap_basisVec A _ x.2, dif_pos x.2]
        have heq : (plusEquiv A B).symm (Sum.inl x) = i := by
          rw [← he, Equiv.symm_apply_apply]
        rw [heq]
      | inr y =>
        rw [map_zero, zero_add, inr, mkMap_basisVec B _ y.2, dif_pos y.2]
        have heq : (plusEquiv A B).symm (Sum.inr y) = i := by
          rw [← he, Equiv.symm_apply_apply]
        rw [heq])
  exact congrFun (congrArg DFunLike.coe h) z

theorem graph_rule (A B : Obj) (f : El →+ El)
    (hsrc : ∀ x, f (pr A x) = f x)
    (htgt : ∀ x, f x ∈ fiber B)
    (hadm : IsAdm ((fiber A).map (inl A B + (inr A B).comp f))) :
    IsHom A B f := by
  have hle : (fiber A).map (inl A B + (inr A B).comp f) ≤ fiber (A.plus B) := by
    rintro _ ⟨x, _, rfl⟩
    exact (fiber (A.plus B)).add_mem ((inl_isHom A B).tgt_mem x) ((inr_isHom A B).tgt_mem (f x))
  have hgood := hadm.good_piece (A.plus B)
  rw [inf_eq_left.mpr hle] at hgood
  refine ⟨hsrc, htgt, ?_, ?_⟩
  · intro n x
    have hmem : inl A B (pr A x) + inr A B (f (pr A x)) ∈
        (fiber A).map (inl A B + (inr A B).comp f) :=
      ⟨pr A x, pr_mem A x, rfl⟩
    have hg := hgood.graded n _ hmem
    rcases hg with ⟨u, hu, heq⟩
    have heq' : inl A B u + inr A B (f u) =
        projDeg (A.plus B) n (inl A B (pr A x) + inr A B (f (pr A x))) := heq
    have hfst := congrArg (fst A B) heq'
    have hsnd := congrArg (snd A B) heq'
    rw [fst_pair, pr_self A hu] at hfst
    rw [snd_pair, pr_self B (htgt u)] at hsnd
    have h1 : fst A B (projDeg (A.plus B) n (inl A B (pr A x) + inr A B (f (pr A x)))) =
        projDeg A n x := by
      rw [map_add, (inl_isHom A B).graded, (inr_isHom A B).graded, fst_pair,
          pr_self A (projDeg_mem_fiber A n (pr A x)), (isHom_id A).graded n x,
          pr_self A (projDeg_mem_fiber A n x)]
    have h2 : snd A B (projDeg (A.plus B) n (inl A B (pr A x) + inr A B (f (pr A x)))) =
        projDeg B n (f x) := by
      rw [hsrc x, map_add, (inl_isHom A B).graded, (inr_isHom A B).graded, snd_pair,
          pr_self B (projDeg_mem_fiber B n (f x))]
    rw [hfst, h1] at hsnd
    exact h2.symm.trans hsnd.symm
  · intro x
    have hmem : inl A B (pr A x) + inr A B (f (pr A x)) ∈
        (fiber A).map (inl A B + (inr A B).comp f) :=
      ⟨pr A x, pr_mem A x, rfl⟩
    have ht := hgood.t_inv _ hmem
    rcases ht with ⟨u, hu, heq⟩
    have heq' : inl A B u + inr A B (f u) =
        opT (A.plus B) (inl A B (pr A x) + inr A B (f (pr A x))) := heq
    have hfst := congrArg (fst A B) heq'
    have hsnd := congrArg (snd A B) heq'
    rw [fst_pair, pr_self A hu] at hfst
    rw [snd_pair, pr_self B (htgt u)] at hsnd
    have h1 : fst A B (opT (A.plus B) (inl A B (pr A x) + inr A B (f (pr A x)))) =
        opT A x := by
      rw [map_add, (inl_isHom A B).t_comm, (inr_isHom A B).t_comm, fst_pair,
          pr_self A (opT_mem_fiber A (pr A x)), opT_pr A x]
    have h2 : snd A B (opT (A.plus B) (inl A B (pr A x) + inr A B (f (pr A x)))) =
        opT B (f x) := by
      rw [hsrc x, map_add, (inl_isHom A B).t_comm, (inr_isHom A B).t_comm, snd_pair,
          pr_self B (opT_mem_fiber B (f x))]
    rw [hfst, h1] at hsnd
    exact h2.symm.trans hsnd.symm

/-! ### Tensor product of homs, braiding, and tagging isomorphisms -/

def mulHom (A B : Obj) (f g : El →+ El) : El →+ El :=
  mkMap (A * B) fun k =>
    f (basisVec A (Key.leftSplit A.shape k)) * g (basisVec B (Key.rightSplit A.shape k))

theorem mulHom_apply_mul {A A' B B' : Obj} {f g : El →+ El}
    (hf : IsHom A A' f) (hg : IsHom B B' g) {x y : El} (hx : x ∈ fiber A) (hy : y ∈ fiber B) :
    mulHom A B f g (x * y) = f x * g y := by
  rw [eq_sum_basisVec hx, eq_sum_basisVec hy]
  simp only [map_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, basisVec_mul]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 : mulHom A B f g ((x.coeff (A, a) * y.coeff (B, b)) • basisVec (A * B) (a * b)) =
      (x.coeff (A, a) * y.coeff (B, b)) • mulHom A B f g (basisVec (A * B) (a * b)) :=
    (toLinearMap (mulHom A B f g)).map_smul _ _
  have h2 : f (x.coeff (A, a) • basisVec A a) = x.coeff (A, a) • f (basisVec A a) :=
    (toLinearMap f).map_smul _ _
  have h3 : g (y.coeff (B, b) • basisVec B b) = y.coeff (B, b) • g (basisVec B b) :=
    (toLinearMap g).map_smul _ _
  rw [mul_comm (y.coeff (B, b)), h1, h2, h3, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mulHom, mkMap_basisVec (A * B) _ (Obj.mul_mem_basis ha hb),
      Key.leftSplit_mul A.shape a b (A.basis_shape ha),
      Key.rightSplit_mul A.shape a b (A.basis_shape ha)]

theorem mulHom_isHom {A A' B B' : Obj} {f g : El →+ El}
    (hf : IsHom A A' f) (hg : IsHom B B' g) :
    IsHom (A * B) (A' * B') (mulHom A B f g) := by
  refine mkMap_isHom ?_ ?_ ?_
  · intro k hk
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Key.leftSplit_mul A.shape a b (A.basis_shape ha),
        Key.rightSplit_mul A.shape a b (A.basis_shape ha)]
    exact fiber_mul_mem (hf.tgt_mem _) (hg.tgt_mem _)
  · intro k hk n
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Key.leftSplit_mul A.shape a b (A.basis_shape ha),
        Key.rightSplit_mul A.shape a b (A.basis_shape ha),
        Obj.mul_deg_apply ha hb,
        projDeg_mul A' B' n (hf.tgt_mem _) (hg.tgt_mem _)]
    have hterm : ∀ p ∈ A'.basis.image A'.deg,
        projDeg A' p (f (basisVec A a)) * projDeg B' (n - p) (g (basisVec B b)) =
          if p = A.deg a ∧ A.deg a + B.deg b = n then f (basisVec A a) * g (basisVec B b) else 0 := by
      intro p _
      rw [hf.graded p, hg.graded (n - p), projDeg_basisVec A p ha, projDeg_basisVec B (n - p) hb]
      by_cases hp : A.deg a = p
      · by_cases hsum : A.deg a + B.deg b = n
        · have hq : B.deg b = n - p := by omega
          rw [if_pos hp, if_pos hq, if_pos ⟨hp.symm, hsum⟩]
        · have hq : B.deg b ≠ n - p := by omega
          rw [if_pos hp, if_neg hq, map_zero, mul_zero, if_neg (fun h => hsum h.2)]
      · rw [if_neg hp, map_zero, zero_mul, if_neg (fun h => hp h.1.symm)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hsum : A.deg a + B.deg b = n
    · rw [if_pos hsum]
      by_cases hmem : A.deg a ∈ A'.basis.image A'.deg
      · rw [Finset.sum_eq_single (A.deg a)]
        · simp [hsum]
        · intro p _ hp; simp [hp]
        · intro h'; exact False.elim (h' hmem)
      · have hfz : f (basisVec A a) = 0 := by
          rw [← pr_self A' (hf.tgt_mem _), ← sum_projDeg_eq_pr A']
          apply Finset.sum_eq_zero
          intro p hp
          have hne : A.deg a ≠ p := by intro heq; rw [← heq] at hp; exact hmem hp
          rw [hf.graded p, projDeg_basisVec A p ha, if_neg hne, map_zero]
        rw [hfz, zero_mul]
        apply Finset.sum_eq_zero
        intro p hp
        have hne : p ≠ A.deg a := fun heq => hmem (heq ▸ hp)
        simp [hne]
    · rw [if_neg hsum]
      apply Finset.sum_eq_zero
      intro p _
      simp [hsum]
  · intro k hk
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Key.leftSplit_mul A.shape a b (A.basis_shape ha),
        Key.rightSplit_mul A.shape a b (A.basis_shape ha),
        opT_mul A' B' (hf.tgt_mem _) (hg.tgt_mem _),
        hf.t_comm, hg.t_comm, opT_basisVec A ha, opT_basisVec B hb]
    have hsmulF : ∀ (c : ZMod 2) (u : El), f (c • u) = c • f u := fun c u => (toLinearMap f).map_smul c u
    have hsmulG : ∀ (c : ZMod 2) (u : El), g (c • u) = c • g u := fun c u => (toLinearMap g).map_smul c u
    simp only [map_sum, hsmulF, hsmulG, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [Obj.mul_basis A B]
    have hinj : ∀ p ∈ A.basis ×ˢ B.basis, ∀ q ∈ A.basis ×ˢ B.basis,
        p.1 * p.2 = q.1 * q.2 → p = q := by
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
      rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
      have hl := congrArg (Key.leftSplit A.shape) heq
      have hr := congrArg (Key.rightSplit A.shape) heq
      rw [Key.leftSplit_mul A.shape a1 b1 (A.basis_shape ha1),
          Key.leftSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hl
      rw [Key.rightSplit_mul A.shape a1 b1 (A.basis_shape ha1),
          Key.rightSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hr
      exact Prod.ext hl hr
    rw [Finset.sum_image hinj, Finset.sum_product]
    have hterm : ∀ a' ∈ A.basis, ∀ b' ∈ B.basis,
        (A * B).act (a' * b') (a * b) •
          (f (basisVec A (Key.leftSplit A.shape (a' * b'))) *
           g (basisVec B (Key.rightSplit A.shape (a' * b')))) =
        (if b' = b then A.act a' a • (f (basisVec A a') * g (basisVec B b')) else 0) +
        (if a' = a then B.act b' b • (f (basisVec A a') * g (basisVec B b')) else 0) := by
      intro a' ha' b' hb'
      rw [Key.leftSplit_mul A.shape a' b' (A.basis_shape ha'),
          Key.rightSplit_mul A.shape a' b' (A.basis_shape ha'),
          Obj.mul_act_apply ha ha' hb hb', add_smul]
      split_ifs <;> simp
    have hsplit : (∑ a' ∈ A.basis, ∑ b' ∈ B.basis,
        (A * B).act (a' * b') (a * b) •
          (f (basisVec A (Key.leftSplit A.shape (a' * b'))) *
           g (basisVec B (Key.rightSplit A.shape (a' * b'))))) =
        (∑ a' ∈ A.basis, ∑ b' ∈ B.basis,
          if b' = b then A.act a' a • (f (basisVec A a') * g (basisVec B b')) else 0) +
        (∑ a' ∈ A.basis, ∑ b' ∈ B.basis,
          if a' = a then B.act b' b • (f (basisVec A a') * g (basisVec B b')) else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a' ha' => Finset.sum_congr rfl fun b' hb' => hterm a' ha' b' hb'
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun a' _ => ?_
      symm
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro hb'; exact False.elim (hb' hb)
    · symm
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b' _ => ?_
        simp
      · intro a' _ ha'; simp [ha']
      · intro ha'; exact False.elim (ha' ha)

def braidHom (A B : Obj) : El →+ El :=
  mkMap (A * B) fun k =>
    basisVec B (Key.rightSplit A.shape k) * basisVec A (Key.leftSplit A.shape k)

theorem braidHom_apply_mul (A B : Obj) {x y : El} (hx : x ∈ fiber A) (hy : y ∈ fiber B) :
    braidHom A B (x * y) = y * x := by
  rw [eq_sum_basisVec hx, eq_sum_basisVec hy]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, basisVec_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
  have h1 : braidHom A B ((x.coeff (A, a) * y.coeff (B, b)) • basisVec (A * B) (a * b)) =
      (x.coeff (A, a) * y.coeff (B, b)) • braidHom A B (basisVec (A * B) (a * b)) :=
    (toLinearMap (braidHom A B)).map_smul _ _
  rw [mul_comm (y.coeff (B, b)), h1, braidHom, mkMap_basisVec (A * B) _ (Obj.mul_mem_basis ha hb),
      Key.leftSplit_mul A.shape a b (A.basis_shape ha),
      Key.rightSplit_mul A.shape a b (A.basis_shape ha), basisVec_mul, mul_comm (x.coeff (A, a))]

theorem braidHom_isHom (A B : Obj) : IsHom (A * B) (B * A) (braidHom A B) := by
  refine mkMap_isHom ?_ ?_ ?_
  · intro k hk
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Key.leftSplit_mul A.shape a b (A.basis_shape ha),
        Key.rightSplit_mul A.shape a b (A.basis_shape ha), basisVec_mul]
    exact basisVec_mem_fiber (Obj.mul_mem_basis hb ha)
  · intro k hk n
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Key.leftSplit_mul A.shape a b (A.basis_shape ha),
        Key.rightSplit_mul A.shape a b (A.basis_shape ha), basisVec_mul,
        projDeg_basisVec (B * A) n (Obj.mul_mem_basis hb ha),
        Obj.mul_deg_apply ha hb, Obj.mul_deg_apply hb ha, add_comm]
  · intro k hk
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Key.leftSplit_mul A.shape a b (A.basis_shape ha),
        Key.rightSplit_mul A.shape a b (A.basis_shape ha),
        opT_mul B A (basisVec_mem_fiber hb) (basisVec_mem_fiber ha),
        opT_basisVec B hb, opT_basisVec A ha, Finset.sum_mul, Finset.mul_sum]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, basisVec_mul]
    rw [Obj.mul_basis A B]
    have hinj : ∀ p ∈ A.basis ×ˢ B.basis, ∀ q ∈ A.basis ×ˢ B.basis,
        p.1 * p.2 = q.1 * q.2 → p = q := by
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
      rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
      have hl := congrArg (Key.leftSplit A.shape) heq
      have hr := congrArg (Key.rightSplit A.shape) heq
      rw [Key.leftSplit_mul A.shape a1 b1 (A.basis_shape ha1),
          Key.leftSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hl
      rw [Key.rightSplit_mul A.shape a1 b1 (A.basis_shape ha1),
          Key.rightSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hr
      exact Prod.ext hl hr
    rw [Finset.sum_image hinj, Finset.sum_product]
    dsimp only
    have hterm : ∀ a' ∈ A.basis, ∀ b' ∈ B.basis,
        (A * B).act (a' * b') (a * b) •
          basisVec (B * A) (Key.rightSplit A.shape (a' * b') * Key.leftSplit A.shape (a' * b')) =
        (if b' = b then A.act a' a • basisVec (B * A) (b' * a') else 0) +
        (if a' = a then B.act b' b • basisVec (B * A) (b' * a') else 0) := by
      intro a' ha' b' hb'
      rw [Key.leftSplit_mul A.shape a' b' (A.basis_shape ha'),
          Key.rightSplit_mul A.shape a' b' (A.basis_shape ha'),
          Obj.mul_act_apply ha ha' hb hb', add_smul]
      split_ifs <;> simp
    have hsplit : (∑ a' ∈ A.basis, ∑ b' ∈ B.basis,
        (A * B).act (a' * b') (a * b) •
          basisVec (B * A) (Key.rightSplit A.shape (a' * b') * Key.leftSplit A.shape (a' * b'))) =
        (∑ a' ∈ A.basis, ∑ b' ∈ B.basis,
          if b' = b then A.act a' a • basisVec (B * A) (b' * a') else 0) +
        (∑ a' ∈ A.basis, ∑ b' ∈ B.basis,
          if a' = a then B.act b' b • basisVec (B * A) (b' * a') else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a' ha' => Finset.sum_congr rfl fun b' hb' => hterm a' ha' b' hb'
    rw [hsplit]
    conv_rhs => rw [add_comm]
    congr 1
    · symm
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b' _ => ?_
        simp
      · intro a' _ ha'; simp [ha']
      · intro ha'; exact False.elim (ha' ha)
    · refine Finset.sum_congr rfl fun a' _ => ?_
      symm
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro hb'; exact False.elim (hb' hb)

theorem braidHom_tag_eq_id (A B : Obj) {r s : ℝ} (hrs : r ≠ s) :
    braidHom (A.tag r) (B.tag s) = pr (A.tag r * B.tag s) := by
  have hcomm := Obj.tag_mul_comm A B hrs
  refine isHom_ext (hcomm ▸ braidHom_isHom (A.tag r) (B.tag s)) (isHom_id _) (fun k hk => ?_)
  rw [Obj.mul_basis] at hk
  rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  rw [pr_basisVec_self _ (Obj.mul_mem_basis ha hb)]
  conv_lhs => rw [← basisVec_mul]
  rw [braidHom_apply_mul (A.tag r) (B.tag s) (basisVec_mem_fiber ha) (basisVec_mem_fiber hb),
      basisVec_mul, hcomm]
  rcases A with ⟨_ | m⟩
  · cases ha
  · rcases B with ⟨_ | n⟩
    · cases hb
    · rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      rw [Key.single_mul_comm hrs.symm j.val i.val]

def enterHom (A : Obj) (r : ℝ) : El →+ El :=
  match A.down with
  | some m =>
    let e : Fin m.basis.card ≃ m.basis := m.basis.equivFin.symm
    mkMap A fun k =>
      if hk : k ∈ m.basis then
        basisVec (A.tag r) (Key.single r (e.symm ⟨k, hk⟩).val)
      else 0
  | none => 0

def exitHom (A : Obj) (r : ℝ) : El →+ El :=
  match A.down with
  | some m =>
    let e : Fin m.basis.card ≃ m.basis := m.basis.equivFin.symm
    mkMap (A.tag r) fun k =>
      if h : ∃ i : Fin m.basis.card, k = Key.single r i.val then
        basisVec A (e h.choose).val
      else 0
  | none => 0

theorem enterHom_isHom (A : Obj) (r : ℝ) : IsHom A (A.tag r) (enterHom A r) := by
  rcases A with ⟨_ | m⟩
  · exact isHom_zero 0 0
  · change IsHom (Obj.ofNZ m) ((Obj.ofNZ m).tag r) _
    refine mkMap_isHom ?_ ?_ ?_
    · intro k hk
      have hk' : k ∈ m.basis := hk
      rw [dif_pos hk']
      exact basisVec_mem_fiber (NZ.ofFin_mem_basis r _ _ _ _ _ _ _)
    · intro k hk n
      have hk' : k ∈ m.basis := hk
      rw [dif_pos hk', projDeg_basisVec ((Obj.ofNZ m).tag r) n (NZ.ofFin_mem_basis r _ _ _ _ _ _ _)]
      change (if (m.retag r).deg _ = n then _ else _) = _
      rw [NZ.retag, NZ.ofFin_deg]
      simp only [Equiv.symm_symm, Equiv.symm_apply_apply]
      rfl
    · intro k hk
      have hk' : k ∈ m.basis := hk
      rw [dif_pos hk', opT_basisVec ((Obj.ofNZ m).tag r) (NZ.ofFin_mem_basis r _ _ _ _ _ _ _)]
      change ∑ j ∈ (m.retag r).basis, (m.retag r).act j _ • _ =
        ∑ j ∈ m.basis, m.act j k • _
      rw [NZ.retag, NZ.ofFin, Finset.sum_image (fun x _ y _ h => Fin.ext (Key.single_injective r h))]
      rw [← Finset.sum_attach m.basis (fun j => m.act j k •
        if hk0 : j ∈ m.basis then
          basisVec ((Obj.ofNZ m).tag r) (Key.single r (m.basis.equivFin.symm.symm ⟨j, hk0⟩).val)
        else 0)]
      change ∑ i : Fin m.basis.card, _ = ∑ x : m.basis, _
      rw [← Equiv.sum_comp m.basis.equivFin]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (m.retag r).act (Key.single r (m.basis.equivFin x).val)
          (Key.single r (m.basis.equivFin ⟨k, hk'⟩).val) • _ = _
      rw [NZ.retag, NZ.ofFin_act, dif_pos x.2]
      simp only [Equiv.symm_symm, Equiv.symm_apply_apply]

theorem exitHom_isHom (A : Obj) (r : ℝ) : IsHom (A.tag r) A (exitHom A r) := by
  rcases A with ⟨_ | m⟩
  · exact isHom_zero 0 0
  · change IsHom ((Obj.ofNZ m).tag r) (Obj.ofNZ m) _
    refine mkMap_isHom ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      have hi : ∃ a : Fin m.basis.card, Key.single r i.val = Key.single r a.val := ⟨i, rfl⟩
      have hci : hi.choose = i := Fin.ext (Key.single_injective r hi.choose_spec.symm)
      rw [dif_pos hi, hci]
      exact basisVec_mem_fiber (m.basis.equivFin.symm i).2
    · intro k hk n
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      have hi : ∃ a : Fin m.basis.card, Key.single r i.val = Key.single r a.val := ⟨i, rfl⟩
      have hci : hi.choose = i := Fin.ext (Key.single_injective r hi.choose_spec.symm)
      rw [dif_pos hi, hci, projDeg_basisVec (Obj.ofNZ m) n (m.basis.equivFin.symm i).2]
      change (if m.deg _ = n then _ else _) = (if (m.retag r).deg _ = n then _ else _)
      rw [NZ.retag, NZ.ofFin_deg]
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      have hi : ∃ a : Fin m.basis.card, Key.single r i.val = Key.single r a.val := ⟨i, rfl⟩
      have hci : hi.choose = i := Fin.ext (Key.single_injective r hi.choose_spec.symm)
      rw [dif_pos hi, hci, opT_basisVec (Obj.ofNZ m) (m.basis.equivFin.symm i).2]
      change ∑ j ∈ m.basis, m.act j (m.basis.equivFin.symm i).val • basisVec (Obj.ofNZ m) j =
        ∑ j ∈ (m.retag r).basis, _
      rw [NZ.retag, NZ.ofFin, Finset.sum_image (fun x _ y _ h => Fin.ext (Key.single_injective r h))]
      rw [← Finset.sum_attach m.basis (fun j => m.act j (m.basis.equivFin.symm i).val • basisVec (Obj.ofNZ m) j)]
      change ∑ x : m.basis, _ = ∑ j : Fin m.basis.card, _
      rw [← Equiv.sum_comp m.basis.equivFin.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ∃ a : Fin m.basis.card, Key.single r j.val = Key.single r a.val := ⟨j, rfl⟩
      have hcj : hj.choose = j := Fin.ext (Key.single_injective r hj.choose_spec.symm)
      rw [dif_pos hj, hcj]
      change m.act _ _ • _ = (m.retag r).act (Key.single r j.val) (Key.single r i.val) • _
      rw [NZ.retag, NZ.ofFin_act]

theorem exit_enter (A : Obj) (r : ℝ) : (exitHom A r).comp (enterHom A r) = pr A := by
  rcases A with ⟨_ | m⟩
  · apply AddMonoidHom.ext; intro x
    change (0 : El) = pr 0 x
    rw [pr_apply, Obj.zero_basis, Finset.sum_empty]
  · refine isHom_ext (isHom_comp (enterHom_isHom (Obj.ofNZ m) r) (exitHom_isHom (Obj.ofNZ m) r))
      (isHom_id _) (fun k hk => ?_)
    have hk' : k ∈ m.basis := hk
    change exitHom (Obj.ofNZ m) r (enterHom (Obj.ofNZ m) r (basisVec (Obj.ofNZ m) k)) =
      pr (Obj.ofNZ m) (basisVec (Obj.ofNZ m) k)
    rw [pr_basisVec_self _ hk]
    have h1 : enterHom (Obj.ofNZ m) r (basisVec (Obj.ofNZ m) k) =
        basisVec ((Obj.ofNZ m).tag r) (Key.single r (m.basis.equivFin ⟨k, hk'⟩).val) := by
      unfold enterHom
      dsimp only [Obj.ofNZ]
      rw [mkMap_basisVec (Obj.ofNZ m) _ hk, dif_pos hk']
      rfl
    rw [h1]
    unfold exitHom
    dsimp only [Obj.ofNZ]
    rw [mkMap_basisVec ((Obj.ofNZ m).tag r) _ (NZ.ofFin_mem_basis r _ _ _ _ _ _ _)]
    have hi : ∃ a : Fin m.basis.card,
        Key.single r (m.basis.equivFin ⟨k, hk⟩).val = Key.single r a.val := ⟨_, rfl⟩
    have hci : hi.choose = m.basis.equivFin ⟨k, hk⟩ :=
      Fin.ext (Key.single_injective r hi.choose_spec.symm)
    rw [dif_pos hi, hci]
    simp

theorem enter_exit (A : Obj) (r : ℝ) : (enterHom A r).comp (exitHom A r) = pr (A.tag r) := by
  rcases A with ⟨_ | m⟩
  · apply AddMonoidHom.ext; intro x
    change (0 : El) = pr 0 x
    rw [pr_apply, Obj.zero_basis, Finset.sum_empty]
  · refine isHom_ext (isHom_comp (exitHom_isHom (Obj.ofNZ m) r) (enterHom_isHom (Obj.ofNZ m) r))
      (isHom_id _) (fun k hk => ?_)
    change enterHom (Obj.ofNZ m) r (exitHom (Obj.ofNZ m) r (basisVec ((Obj.ofNZ m).tag r) k)) =
      pr ((Obj.ofNZ m).tag r) (basisVec ((Obj.ofNZ m).tag r) k)
    rw [pr_basisVec_self _ hk]
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    have h1 : exitHom (Obj.ofNZ m) r (basisVec ((Obj.ofNZ m).tag r) (Key.single r i.val)) =
        basisVec (Obj.ofNZ m) (m.basis.equivFin.symm i).val := by
      unfold exitHom
      dsimp only [Obj.ofNZ]
      rw [mkMap_basisVec ((Obj.ofNZ m).tag r) _ (NZ.ofFin_mem_basis r _ _ _ _ _ _ i)]
      have hi : ∃ a : Fin m.basis.card, Key.single r i.val = Key.single r a.val := ⟨i, rfl⟩
      have hci : hi.choose = i := Fin.ext (Key.single_injective r hi.choose_spec.symm)
      rw [dif_pos hi, hci]
    rw [h1]
    unfold enterHom
    dsimp only [Obj.ofNZ]
    rw [mkMap_basisVec (Obj.ofNZ m) _ (m.basis.equivFin.symm i).2,
        dif_pos (m.basis.equivFin.symm i).2]
    simp

/-! ### Slicing of tensor products (biexactness and product dimension) -/

def slice (A B : Obj) (b : Key) : El →+ El where
  toFun z := ∑ a ∈ A.basis, z.coeff (A * B, a * b) • basisVec A a
  map_zero' := by simp
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

theorem slice_mem_fiber (A B : Obj) (b : Key) (z : El) : slice A B b z ∈ fiber A :=
  (fiber A).sum_mem fun a ha => (toSubmodule (fiber A)).smul_mem _ (basisVec_mem_fiber ha)

theorem sum_slice_mul (A B : Obj) {z : El} (hz : z ∈ fiber (A * B)) :
    ∑ b ∈ B.basis, slice A B b z * basisVec B b = z := by
  conv_rhs => rw [eq_sum_basisVec hz, Obj.mul_basis A B]
  have hinj : ∀ p ∈ A.basis ×ˢ B.basis, ∀ q ∈ A.basis ×ˢ B.basis,
      p.1 * p.2 = q.1 * q.2 → p = q := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
    rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
    have hl := congrArg (Key.leftSplit A.shape) heq
    have hr := congrArg (Key.rightSplit A.shape) heq
    rw [Key.leftSplit_mul A.shape a1 b1 (A.basis_shape ha1),
        Key.leftSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hl
    rw [Key.rightSplit_mul A.shape a1 b1 (A.basis_shape ha1),
        Key.rightSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hr
    exact Prod.ext hl hr
  conv_rhs => rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ a ∈ A.basis, z.coeff (A * B, a * b) • basisVec A a) * basisVec B b = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_mul_assoc, basisVec_mul]

theorem slice_mul_basisVec (A B : Obj) {x : El} (hx : x ∈ fiber A) {b1 b2 : Key}
    (hb1 : b1 ∈ B.basis) (hb2 : b2 ∈ B.basis) :
    slice A B b2 (x * basisVec B b1) = if b1 = b2 then x else 0 := by
  rw [eq_sum_basisVec hx, Finset.sum_mul, map_sum]
  by_cases heq : b1 = b2
  · subst heq
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Algebra.smul_mul_assoc, basisVec_mul]
    have hsmul : slice A B b1 (x.coeff (A, a) • basisVec (A * B) (a * b1)) =
        x.coeff (A, a) • slice A B b1 (basisVec (A * B) (a * b1)) :=
      (toLinearMap (slice A B b1)).map_smul _ _
    rw [hsmul]
    congr 1
    change ∑ a' ∈ A.basis, (basisVec (A * B) (a * b1)).coeff (A * B, a' * b1) • basisVec A a' = basisVec A a
    rw [Finset.sum_eq_single a]
    · simp [basisVec_apply]
    · intro a' ha' hne
      have hk : a * b1 ≠ a' * b1 := by
        intro h
        have hl := congrArg (Key.leftSplit A.shape) h
        rw [Key.leftSplit_mul A.shape a b1 (A.basis_shape ha),
            Key.leftSplit_mul A.shape a' b1 (A.basis_shape ha')] at hl
        exact hne hl.symm
      simp [basisVec_apply, hk]
    · intro ha'; exact False.elim (ha' ha)
  · rw [if_neg heq]
    apply Finset.sum_eq_zero
    intro a ha
    rw [Algebra.smul_mul_assoc, basisVec_mul]
    have hsmul : slice A B b2 (x.coeff (A, a) • basisVec (A * B) (a * b1)) =
        x.coeff (A, a) • slice A B b2 (basisVec (A * B) (a * b1)) :=
      (toLinearMap (slice A B b2)).map_smul _ _
    rw [hsmul]
    suffices slice A B b2 (basisVec (A * B) (a * b1)) = 0 by rw [this, smul_zero]
    change ∑ a' ∈ A.basis, (basisVec (A * B) (a * b1)).coeff (A * B, a' * b2) • basisVec A a' = 0
    apply Finset.sum_eq_zero
    intro a' ha'
    have hk : a * b1 ≠ a' * b2 := by
      intro h
      have hr := congrArg (Key.rightSplit A.shape) h
      rw [Key.rightSplit_mul A.shape a b1 (A.basis_shape ha),
          Key.rightSplit_mul A.shape a' b2 (A.basis_shape ha')] at hr
      exact heq hr
    simp [basisVec_apply, hk]

theorem slice_mulHom_id {A A' B : Obj} {f : El →+ El} (hf : IsHom A A' f)
    {b : Key} (hb : b ∈ B.basis) {z : El} (hz : z ∈ fiber (A * B)) :
    slice A' B b (mulHom A B f (pr B) z) = f (slice A B b z) := by
  conv_lhs => rw [← sum_slice_mul A B hz]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single b]
  · rw [mulHom_apply_mul hf (isHom_id B) (slice_mem_fiber A B b z) (basisVec_mem_fiber hb),
        pr_basisVec_self B hb,
        slice_mul_basisVec A' B (hf.tgt_mem _) hb hb, if_pos rfl]
  · intro b' hb' hne
    rw [mulHom_apply_mul hf (isHom_id B) (slice_mem_fiber A B b' z) (basisVec_mem_fiber hb'),
        pr_basisVec_self B hb',
        slice_mul_basisVec A' B (hf.tgt_mem _) hb' hb, if_neg hne]
  · intro hb'; exact False.elim (hb' hb)

end El
end Conjectures.Cuts.Refutea63b9703b11a217a31427206
