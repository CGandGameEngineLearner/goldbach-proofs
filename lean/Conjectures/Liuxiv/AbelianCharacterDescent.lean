import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Module

/-!
# Character extension and descent along an abelian quotient

Adjoining one element amounts to choosing a compatible root. Iterating this
construction by subgroup index permits an infinite ambient group. Over a
finite quotient, separation and orthogonality turn vanishing on the kernel
into a relation among twists. A linear map selecting the original label
then detects the original function.

The arithmetic inputs specifying the quotient and the labels are separate
from these algebraic arguments.
-/

namespace Liuxiv.AbelianCharacterDescent

variable {A : Type*} {D : Type*} {B : Type*} {k : Type*} {V : Type*} [CommGroup A] [CommGroup D]
  [Group B] [Field k] [AddCommGroup V] [Module k V]

/-- The first positive return time is the order in the quotient. -/
theorem zpow_mem_iff_dvd_of_minimal (H : Subgroup A) (a : A) {m : ℕ} (hm : 0 < m)
    (ham : a ^ m ∈ H) (hmin : ∀ k : ℕ, 0 < k → k < m → a ^ k ∉ H) (n : ℤ) :
    a ^ n ∈ H ↔ (m : ℤ) ∣ n := by
  let q := QuotientGroup.mk' H
  have mem (x : A) : q x = 1 ↔ x ∈ H := QuotientGroup.eq_one_iff x
  have he : q a ^ m = 1 := by rw [← map_pow, mem]; exact ham
  have ho : orderOf (q a) = m := by
    apply le_antisymm (orderOf_le_of_pow_eq_one hm he)
    apply le_of_not_gt
    intro hlt
    have hp := (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, he⟩).orderOf_pos
    apply hmin _ hp hlt
    rw [← mem, map_pow, pow_orderOf_eq_one]
  rw [← mem, map_zpow, ← orderOf_dvd_iff_zpow_eq_one, ho]

/-- A character extends uniquely after specifying the value at a generator.
The relation on powers is imposed only at its first positive return. -/
theorem extend_char_adjoin (H : Subgroup A) (a : A) {m : ℕ} (hm : 0 < m)
    (ham : a ^ m ∈ H) (hmin : ∀ k : ℕ, 0 < k → k < m → a ^ k ∉ H)
    (χ : H →* D) (r : D) (hr : r ^ m = χ ⟨a ^ m, ham⟩) :
    ∃! χ' : ↥(H ⊔ Subgroup.zpowers a) →* D,
      (∀ h : H, χ' ⟨h.1, Subgroup.mem_sup_left h.2⟩ = χ h) ∧
      χ' ⟨a, Subgroup.mem_sup_right (Subgroup.mem_zpowers a)⟩ = r := by
  classical
  let J := H ⊔ Subgroup.zpowers a
  have compatible (b : H) (z : ℤ) (eq : b.val = a ^ z) : χ b = r ^ z := by
    have hz : a ^ z ∈ H := eq ▸ b.property
    obtain ⟨w, rfl⟩ := (zpow_mem_iff_dvd_of_minimal H a hm ham hmin z).mp hz
    have hb : b = (⟨a ^ m, ham⟩ : H) ^ w := by
      apply Subtype.ext
      rw [eq, zpow_mul, zpow_natCast, Subgroup.coe_zpow]
    rw [hb, map_zpow, ← hr, zpow_mul, zpow_natCast]
  have hd (x : J) : ∃ b : H, ∃ z : ℤ, x.val = b.val * a ^ z := by
    obtain ⟨b, hb, c, hc, he⟩ := Subgroup.mem_sup.mp x.property
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    exact ⟨⟨b, hb⟩, z, he.symm⟩
  choose b z h using hd
  let f (x : J) := χ (b x) * r ^ z x
  have spec (x : J) (c : H) (n : ℤ) (eq : x.val = c.val * a ^ n) :
      f x = χ c * r ^ n := by
    have hrel : (↑(b x / c) : A) = a ^ (n - z x) := by
      rw [Subgroup.coe_div, zpow_sub, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul, ← h, eq, mul_comm]
    have he := compatible _ _ hrel
    rw [map_div, zpow_sub, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul, mul_comm _ (χ c)] at he
    exact he
  let F : J →* D :=
    { toFun := f
      map_one' := by simpa using spec 1 1 0 (by simp)
      map_mul' := by
        intro x y
        rw [spec (x*y) (b x * b y) (z x + z y) (by
          rw [Subgroup.coe_mul, h x, h y, Subgroup.coe_mul, zpow_add, mul_mul_mul_comm]),
          map_mul, zpow_add, mul_mul_mul_comm] }
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro c
    simpa [F] using spec ⟨c.val, Subgroup.mem_sup_left c.property⟩ c 0 (by simp)
  · simpa [F] using spec ⟨a, Subgroup.mem_sup_right (Subgroup.mem_zpowers a)⟩ 1 1 (by simp)
  · rintro ψ ⟨he, ha⟩
    apply MonoidHom.ext
    intro x
    change ψ x = f x
    have hx : x = (⟨(b x).val, Subgroup.mem_sup_left (b x).property⟩ : J) *
        (⟨a, Subgroup.mem_sup_right (Subgroup.mem_zpowers a)⟩ : J) ^ z x := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_zpow]
      exact h x
    calc
      ψ x = _ := congrArg ψ hx
      _ = f x := by rw [map_mul, map_zpow, he, ha]

/-- Extend a character of a finite-index subgroup to the whole group by
strong induction on the index. Only the quotient has to be finite. -/
theorem exists_char_extension_of_finiteIndex
    (hdiv : ∀ (d : D) (n : ℕ), 0 < n → ∃ r : D, r ^ n = d)
    (H : Subgroup A) [H.FiniteIndex] (χ : H →* D) :
    ∃ χ' : A →* D, ∀ h : H, χ' h.1 = χ h := by
  classical
  induction hn : H.index using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    by_cases ht : H = ⊤
    · subst H
      let i : A →* (⊤ : Subgroup A) :=
        { toFun := fun a => ⟨a, trivial⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact ⟨χ.comp i, fun h => rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
      by_contra! hall
      exact ht (top_unique fun x _ => hall x)
    have hreturn : ∃ m : ℕ, 0 < m ∧ a ^ m ∈ H :=
      ⟨H.index, H.index_pos, H.pow_index_mem a⟩
    let m := Nat.find hreturn
    have hm : 0 < m ∧ a ^ m ∈ H := Nat.find_spec hreturn
    have hmin (j : ℕ) (hj : 0 < j) (hlt : j < m) : a ^ j ∉ H :=
      fun hj' => (Nat.find_min hreturn hlt) ⟨hj, hj'⟩
    obtain ⟨r, hr⟩ := hdiv (χ ⟨_, hm.2⟩) m hm.1
    obtain ⟨ψ, ⟨he, -⟩, -⟩ := extend_char_adjoin H a hm.1 hm.2 hmin χ r hr
    let J := H ⊔ Subgroup.zpowers a
    have htJ : H < J :=
      lt_of_le_not_ge le_sup_left (fun h => ha (h (Subgroup.mem_sup_right (Subgroup.mem_zpowers a))))
    let _ : J.FiniteIndex := Subgroup.finiteIndex_of_le htJ.le
    have hlt : J.index < n := hn ▸ Subgroup.index_strictAnti htJ
    obtain ⟨θ, hθ⟩ := ih J.index hlt J ψ rfl
    exact ⟨θ, fun h => (hθ ⟨h.val, htJ.le h.property⟩).trans (he h)⟩

/-- All character values lie in a single finite group of roots of unity. -/
theorem finite_hom_units_of_finite [Finite A] : Finite (A →* kˣ) := by
  let n := Nat.card A
  let _ : NeZero n := ⟨Nat.card_pos.ne'⟩
  let f : (A →* kˣ) → A → rootsOfUnity n k :=
    fun χ a => ⟨χ a, by
      change χ a ^ n = 1
      rw [← map_pow, pow_card_eq_one', map_one]⟩
  exact Finite.of_injective f (fun _ _ h =>
    MonoidHom.ext fun a => congrArg Subtype.val (congrFun h a))

/-- A prescribed nontrivial root gives a character separating a nonidentity
element from the identity, first on its cyclic subgroup and then on A. -/
theorem exists_char_ne_one [Finite A]
    (hdiv : ∀ (d : kˣ) (n : ℕ), 0 < n → ∃ r : kˣ, r ^ n = d)
    (hroot : ∀ n : ℕ, 1 < n → ∃ ζ : kˣ, ζ ^ n = 1 ∧ ζ ≠ 1)
    {a : A} (ha : a ≠ 1) : ∃ χ : A →* kˣ, χ a ≠ 1 := by
  have hm : 1 < orderOf a := lt_of_le_of_ne (orderOf_pos a) (Ne.symm (mt orderOf_eq_one_iff.mp ha))
  obtain ⟨ζ, hz, hne⟩ := hroot _ hm
  have ha' : a ^ orderOf a ∈ (⊥ : Subgroup A) := Subgroup.mem_bot.mpr (pow_orderOf_eq_one a)
  have hmin (j : ℕ) (hj : 0 < j) (hlt : j < orderOf a) : a ^ j ∉ (⊥ : Subgroup A) :=
    fun h => hlt.not_ge (orderOf_le_of_pow_eq_one hj (Subgroup.mem_bot.mp h))
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ :=
    extend_char_adjoin ⊥ a (orderOf_pos a) ha' hmin (1 : (⊥ : Subgroup A) →* kˣ) ζ hz
  obtain ⟨χ, hχ⟩ := exists_char_extension_of_finiteIndex hdiv _ ψ
  refine ⟨χ, ?_⟩
  have he := hχ ⟨a, Subgroup.mem_sup_right (Subgroup.mem_zpowers a)⟩
  exact fun eq => hne (hψ.symm.trans (he.symm.trans eq))

/-- Translate the sum over the character group by a separating character. -/
theorem sum_char_eq_zero_of_ne_one [Finite A] [Fintype (A →* kˣ)]
    (hdiv : ∀ (d : kˣ) (n : ℕ), 0 < n → ∃ r : kˣ, r ^ n = d)
    (hroot : ∀ n : ℕ, 1 < n → ∃ ζ : kˣ, ζ ^ n = 1 ∧ ζ ≠ 1)
    {a : A} (ha : a ≠ 1) : ∑ χ : A →* kˣ, (χ a : k) = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_char_ne_one hdiv hroot ha
  let S := ∑ χ : A →* kˣ, (χ a : k)
  have he : (ψ a : k) * S = S := by
    unfold S
    rw [Finset.mul_sum]
    exact Equiv.sum_comp (Equiv.mulLeft ψ) (fun χ => (χ a : k))
  have hf : ((ψ a : k) - 1) * S = 0 := by rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr fun e => hψ (Units.ext e))

/-- Taking roots in the field preserves nonvanishing. -/
theorem units_divisible_of_isAlgClosed [IsAlgClosed k] (d : kˣ) {n : ℕ} (hn : 0 < n) :
    ∃ r : kˣ, r ^ n = d := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (d : k) hn
  have h : x ≠ 0 := by
    rintro rfl
    exact d.ne_zero (hx.symm.trans (zero_pow hn.ne'))
  refine ⟨Units.mk0 x h, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact hx

/-- In characteristic zero a primitive root of order greater than one suffices. -/
theorem exists_nontrivial_root_of_unity [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 1 < n) :
    ∃ ζ : kˣ, ζ ^ n = 1 ∧ ζ ≠ 1 := by
  let _ : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  have h := hx.isUnit (NeZero.ne n)
  have hu : IsPrimitiveRoot h.unit n := IsPrimitiveRoot.coe_units_iff.mp hx
  exact ⟨h.unit, hu.pow_eq_one, hu.ne_one hn⟩

/-- Vanishing on the kernel removes the only points where orthogonality
does not itself force the twisted sum to vanish. -/
theorem sum_twisted_eq_zero_of_ker_vanishing [Finite A] [Fintype (A →* kˣ)]
    (hdiv : ∀ (d : kˣ) (n : ℕ), 0 < n → ∃ r : kˣ, r ^ n = d)
    (hroot : ∀ n : ℕ, 1 < n → ∃ ζ : kˣ, ζ ^ n = 1 ∧ ζ ≠ 1)
    (u : B →* A) (w : B → V) (hker : ∀ g : B, u g = 1 → w g = 0) :
    (∑ χ : A →* kˣ, (fun g : B => (χ (u g) : k) • w g)) = 0 := by
  funext g
  rw [Finset.sum_apply, Pi.zero_apply, ← Finset.sum_smul]
  by_cases h : u g = 1
  · rw [hker g h, smul_zero]
  · rw [sum_char_eq_zero_of_ne_one hdiv hroot h, zero_smul]

/-- Applying the label map to the relation among twists gives a positive
multiple of the original function. Idempotence is unnecessary. -/
theorem eq_zero_of_ker_vanishing_and_label_proj [CharZero k] [Finite A] [Fintype (A →* kˣ)]
    (hdiv : ∀ (d : kˣ) (n : ℕ), 0 < n → ∃ r : kˣ, r ^ n = d)
    (hroot : ∀ n : ℕ, 1 < n → ∃ ζ : kˣ, ζ ^ n = 1 ∧ ζ ≠ 1)
    (u : B →* A) (w : B → V) (hker : ∀ g : B, u g = 1 → w g = 0)
    (P : (B → V) →ₗ[k] (B → V)) (S : Set (A →* kˣ))
    (h1S : (1 : A →* kˣ) ∈ S)
    (hSin : ∀ χ ∈ S, P (fun g : B => (χ (u g) : k) • w g) = w)
    (hSout : ∀ χ ∉ S, P (fun g : B => (χ (u g) : k) • w g) = 0) : w = 0 := by
  classical
  let T := Finset.univ.filter (fun χ : A →* kˣ => χ ∈ S)
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1S⟩⟩
  have h : (T.card : k) • w = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    unfold T
    rw [Finset.sum_filter]
    convert congrArg P (sum_twisted_eq_zero_of_ker_vanishing hdiv hroot u w hker) using 1
    · rw [map_sum]
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hχ : χ ∈ S
      · simp [hχ, hSin χ hχ]
      · simp [hχ, hSout χ hχ]
    · rw [map_zero]
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr ht.ne')

/-- Characteristic-zero specialization with roots supplied by algebraic closure. -/
theorem eq_zero_of_ker_vanishing_isAlgClosed [IsAlgClosed k] [CharZero k] [Finite A]
    [Fintype (A →* kˣ)] (u : B →* A) (w : B → V)
    (hker : ∀ g : B, u g = 1 → w g = 0)
    (P : (B → V) →ₗ[k] (B → V)) (S : Set (A →* kˣ))
    (h1S : (1 : A →* kˣ) ∈ S)
    (hSin : ∀ χ ∈ S, P (fun g : B => (χ (u g) : k) • w g) = w)
    (hSout : ∀ χ ∉ S, P (fun g : B => (χ (u g) : k) • w g) = 0) : w = 0 :=
  eq_zero_of_ker_vanishing_and_label_proj (fun d _ hn => units_divisible_of_isAlgClosed d hn)
    (fun _ hn => exists_nontrivial_root_of_unity hn) u w hker P S h1S hSin hSout

end Liuxiv.AbelianCharacterDescent
