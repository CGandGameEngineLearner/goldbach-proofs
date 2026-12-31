import Mathlib

/-!
# The principal Whittaker character for the standard pinning of GL

Liu, 2612.0205v1, pp. 62–63, proof of Theorem 4.11 (Type A).
We work over an arbitrary commutative ring. The sum of the first
superdiagonal entries is additive on the upper unitriangular subgroup.
The diagonal of twice the half-sum of positive coroots lies in SL.
-/

noncomputable section
namespace Liuxiv.UnitriangularWhittakerCharacter
open Matrix hiding zpow_sub inv_zpow zpow_neg

variable {n : ℕ} {R : Type*} [CommRing R]

theorem diagonal_product (A B : Matrix (Fin n) (Fin n) R) (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [hA h,zero_mul]
    · rw [hB h,mul_zero]
  · simp

def upper (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | g.val.IsUpperTriangular ∧ ∀ i, g.val i i = 1}
  one_mem' := ⟨Matrix.blockTriangular_one, fun i => Matrix.one_apply_eq i⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨hg.1.mul hh.1, fun i => ?_⟩
    exact (diagonal_product g.val h.val hg.1 hh.1 i).trans (by rw [hg.2, hh.2, one_mul])
  inv_mem' := by
    intro g hg
    have hinv : (g⁻¹).val.IsUpperTriangular := by
      let := g.invertible
      rw [GeneralLinearGroup.coe_inv]
      exact blockTriangular_inv_of_blockTriangular hg.1
    refine ⟨hinv, fun i => ?_⟩
    have h := diagonal_product g.val (g⁻¹).val hg.1 hinv i
    rw [hg.2, one_mul, ← Units.val_mul, mul_inv_cancel] at h
    exact h.symm.trans (Matrix.one_apply_eq i)

theorem mem_upper (g : GL (Fin n) R) :
    g ∈ upper n R ↔ g.val.IsUpperTriangular ∧ ∀ i, g.val i i = 1 := Iff.rfl

theorem det_one (g : upper n R) : g.val.val.det = 1 := by
  rw [det_of_isUpperTriangular g.property.1]
  simp [g.property.2]

theorem adjacent_product (x y : upper n R) (i j : Fin n) (hij : i.val + 1 = j.val) :
    (x * y).val.val i j = x.val.val i j + y.val.val i j := by
  change (x.val.val * y.val.val) i j = _
  have hne : i ≠ j := by omega
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {i, j})]
  · simp [hne, x.property.2, y.property.2, add_comm]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h : k < i ∨ j < k := by omega
    rcases h with h|h
    · rw [x.property.1 h, zero_mul]
    · rw [y.property.1 h, mul_zero]

def simple (x : upper n R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then x.val.val i j else 0

theorem simple_mul (x y : upper n R) : simple (x*y) = simple x + simple y := by
  unfold simple
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact adjacent_product x y i j h
  · rw [add_zero]

def simpleHom : upper n R →* Multiplicative R :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (simple x)) fun x y =>
    congrArg Multiplicative.ofAdd (simple_mul x y)

def principal (n : ℕ) (ψ : Multiplicative R →* ℂˣ) : upper n R →* ℂˣ :=
  ψ.comp simpleHom
def weight (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * i.val

theorem weight_adjacent {i j : Fin n} (h : i.val + 1 = j.val) :
    weight j - weight i = -2 := by
  unfold weight
  omega

theorem weight_sum (n : ℕ) : ∑ i : Fin n, weight i = 0 := by
  have h : ∑ i : Fin n, weight i = ∑ i : Fin n, -weight i := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    change weight i = -weight i.rev
    unfold weight
    rw [Fin.val_rev]
    omega
  rw [Finset.sum_neg_distrib] at h
  omega

theorem weight_product (n : ℕ) (b : Rˣ) : ∏ i : Fin n, (b ^ weight i : Rˣ) = 1 := by
  have h := map_prod (zpowersHom Rˣ b)
    (fun i : Fin n => Multiplicative.ofAdd (weight i)) Finset.univ
  rw [← ofAdd_sum, weight_sum, show Multiplicative.ofAdd (0 : ℤ) = 1 from rfl, map_one] at h
  exact h.symm

def torus (n : ℕ) (b : Rˣ) : SpecialLinearGroup (Fin n) R :=
  ⟨diagonal (fun i : Fin n => ((b ^ weight i : Rˣ) : R)), by
    rw [det_diagonal]
    have h := map_prod (Units.coeHom R) (fun i : Fin n => b ^ weight i) Finset.univ
    rw [weight_product, map_one] at h
    exact h.symm⟩

theorem torus_matrix (n : ℕ) (b : Rˣ) :
    (torus n b).val = diagonal (fun i : Fin n => ((b ^ weight i : Rˣ) : R)) := rfl

theorem torus_one (n : ℕ) :
    torus n (1 : Rˣ) = 1 := by
  apply Subtype.ext
  change diagonal _ = (1 : Matrix (Fin n) (Fin n) R)
  simp [diagonal_one]

theorem torus_mul (n : ℕ) (b c : Rˣ) :
    torus n (b*c) = torus n b * torus n c := by
  apply Subtype.ext
  change diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  simp [mul_zpow]

def cocharacter (n : ℕ) : Rˣ →* SpecialLinearGroup (Fin n) R :=
  ⟨⟨torus n, torus_one n⟩, torus_mul n⟩
def diagGL (n : ℕ) : Rˣ →* GL (Fin n) R :=
  SpecialLinearGroup.toGL.comp (cocharacter n)

theorem conjugate_entry (b : Rˣ) (g : GL (Fin n) R) (i j : Fin n) :
    ((diagGL n b)⁻¹ * g * diagGL n b).val i j =
      ((b ^ (weight j - weight i) : Rˣ) : R) * g.val i j := by
  rw [← map_inv, Units.val_mul, Units.val_mul]
  change (diagonal (fun k : Fin n => ((b⁻¹ ^ weight k : Rˣ) : R)) * g.val *
    diagonal (fun k : Fin n => ((b ^ weight k : Rˣ) : R))) i j = _
  rw [mul_diagonal, diagonal_mul, zpow_sub, Units.val_mul, inv_zpow]
  ring

theorem normalizes (b : Rˣ) (x : upper n R) :
    (diagGL n b)⁻¹ * x.val * diagGL n b ∈ upper n R := by
  constructor
  · intro i j h
    rw [conjugate_entry, x.property.1 h, mul_zero]
  · intro i
    rw [conjugate_entry, sub_self, zpow_zero, Units.val_one, one_mul, x.property.2]

def rescale (b : Rˣ) : upper n R →* upper n R :=
  MonoidHom.mk' (fun x => ⟨_,normalizes b x⟩) (by
    intro x y
    apply Subtype.ext
    change (diagGL n b)⁻¹ * (x.val * y.val) * diagGL n b =
      ((diagGL n b)⁻¹ * x.val * diagGL n b) * ((diagGL n b)⁻¹ * y.val * diagGL n b)
    simp only [mul_assoc, mul_inv_cancel_left])

theorem rescale_val (b : Rˣ) (x : upper n R) :
    (rescale b x).val = (diagGL n b)⁻¹ * x.val * diagGL n b := rfl

theorem adjacent_rescale (b : Rˣ) (x : upper n R) {i j : Fin n}
    (h : i.val + 1 = j.val) :
    (rescale b x).val.val i j = (↑((b^2)⁻¹) : R) * x.val.val i j := by
  rw [rescale_val, conjugate_entry, weight_adjacent h, zpow_neg, zpow_ofNat]

theorem simple_rescale (b : Rˣ) (x : upper n R) :
    simple (rescale b x) = (↑((b^2)⁻¹) : R) * simple x := by
  unfold simple
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact adjacent_rescale _ _ h
  · rw [mul_zero]

theorem principal_rescale (b : Rˣ) (ψ ψ₀ : Multiplicative R →* ℂˣ)
    (hψ : ∀ t : R, ψ (Multiplicative.ofAdd t) =
      ψ₀ (Multiplicative.ofAdd ((↑(b^2) : R) * t))) (x : upper n R) :
    principal n ψ (rescale b x) = principal n ψ₀ x := by
  change ψ (Multiplicative.ofAdd (simple (rescale b x))) =
    ψ₀ (Multiplicative.ofAdd (simple x))
  rw [hψ, simple_rescale, ← mul_assoc, Units.mul_inv, one_mul]

theorem rescale_inv (b : Rˣ) (x : upper n R) : rescale b⁻¹ (rescale b x) = x := by
  apply Subtype.ext
  rw [rescale_val, rescale_val, map_inv, inv_inv, mul_assoc, ← mul_assoc (diagGL n b)]
  group

def rescaleEquiv (b : Rˣ) : upper n R ≃* upper n R :=
  MulEquiv.ofBijective (rescale b) ⟨Function.LeftInverse.injective (rescale_inv b),
    fun x => ⟨rescale b⁻¹ x, by simpa using rescale_inv b⁻¹ x⟩⟩

variable {S : Type*} [CommRing S]

theorem torus_map (n : ℕ) (f : R →+* S) (b : Rˣ) :
    SpecialLinearGroup.map f (torus n b) = torus n (Units.map f.toMonoidHom b) := by
  apply Subtype.ext
  ext i j
  change f (diagonal (fun k : Fin n => ((b ^ weight k : Rˣ) : R)) i j) =
    diagonal (fun k : Fin n => (((Units.map f.toMonoidHom b) ^ weight k : Sˣ) : S)) i j
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq, ← map_zpow]
    rfl
  · simp [diagonal_apply_ne _ h]
theorem integral_torus (n : ℕ) (A : Subring R) (b : Aˣ) :
    torus n (Units.map A.subtype.toMonoidHom b) ∈
      (SpecialLinearGroup.map (n := Fin n) A.subtype).range :=
  ⟨torus n b, torus_map n _ b⟩

theorem integral_simple (A : Subring R) (x : upper n R)
    (hx : x.val ∈ (GeneralLinearGroup.map A.subtype).range) : simple x ∈ A := by
  obtain ⟨g,hg⟩ := hx
  unfold simple
  refine A.sum_mem fun i _ => A.sum_mem fun j _ => ?_
  split_ifs
  · rw [← hg, GeneralLinearGroup.map_apply]
    exact (g.val i j).property
  · exact A.zero_mem

def root (i j : Fin n) (hij : i < j) (t : R) : upper n R :=
  ⟨⟨transvection i j t, transvection i j (-t), by
      rw [transvection_mul_transvection_same _ _ hij.ne, add_neg_cancel, transvection_zero], by
      rw [transvection_mul_transvection_same _ _ hij.ne, neg_add_cancel, transvection_zero]⟩,
    blockTriangular_transvection (b := id) hij.le t, by
      intro k
      change transvection i j t k k = 1
      have hn : ¬(i = k ∧ j = k) := by omega
      simp [transvection, hn]⟩

theorem simple_root (i j : Fin n) (hij : i < j) (t : R) :
    simple (root i j hij t) = if i.val + 1 = j.val then t else 0 := by
  have e (a b : Fin n) :
      (if a.val + 1 = b.val then (root i j hij t).val.val a b else 0) =
      if i = a ∧ j = b then (if i.val + 1 = j.val then t else 0) else 0 := by
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl,rfl⟩
      simp [root,transvection, hij.ne]
    · by_cases he : a.val + 1 = b.val
      · have hne : a ≠ b := by omega
        simp [root,transvection,h,hne]
      · simp [he,h]
  simp only [simple,e]
  simp [ite_and]

theorem simple_surjective (hn : 2 ≤ n) :
    Function.Surjective (simple : upper n R → R) := by
  intro t
  refine ⟨root ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp) t, ?_⟩
  rw [simple_root, ite_eq_left rfl]

theorem principal_ne_one (hn : 2 ≤ n) {ψ : Multiplicative R →* ℂˣ} (hψ : ψ ≠ 1) :
    principal n ψ ≠ 1 := by
  intro h
  apply hψ
  apply MonoidHom.ext
  intro x
  obtain ⟨u,hu⟩ := simple_surjective hn x.toAdd
  have hp := DFunLike.congr_fun h u
  change ψ (Multiplicative.ofAdd (simple u)) = 1 at hp
  rw [hu] at hp
  exact hp

theorem simple_continuous [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (simple : upper n R → R) := by
  unfold simple
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs <;> fun_prop

theorem principal_locally [TopologicalSpace R] [IsTopologicalRing R]
    (ψ : Multiplicative R →* ℂˣ) (h : IsLocallyConstant ψ) :
    IsLocallyConstant (principal n ψ) :=
  h.comp_continuous (show Continuous (simpleHom : upper n R →* Multiplicative R) from
    simple_continuous (R := R) (n := n))

end Liuxiv.UnitriangularWhittakerCharacter
