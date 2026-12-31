
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.Block
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.TensorSwan

/-! On the length-m special representation inertia acts on each copy of V.
Its monodromy correction is the codimension of the fixed kernel in the
invariants of the whole chain. -/


noncomputable section
namespace LFInfra.HerbrandWD
namespace WD

open Module

variable {K I V : Type*} [Field K] [Group I] [AddCommGroup V] [Module K V]
  (ρ : Representation K I V) {m : ℕ}

def special (m : ℕ) : Representation K I (Fin m → V) where
  toFun g :=
    { toFun := fun x i => ρ g (x i)
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro c x; funext i; simp }
  map_one' := by apply LinearMap.ext; intro x; funext i; simp
  map_mul' g h := by apply LinearMap.ext; intro x; funext i; simp [mul_apply_eq_comp]

theorem special_action (m : ℕ) (g : I) (x : Fin m → V) (i : Fin m) :
    special ρ m g x i = ρ g (x i) := rfl

theorem inertia_commutes (g : I) (x : Fin m → V) :
    lower K V m (special ρ m g x) = special ρ m g (lower K V m x) := by
  funext i
  change pad _ _ = ρ g (pad x (i.val + 1))
  unfold pad
  split
  · rfl
  · exact (map_zero _).symm

theorem mem_special_iff (x : Fin m → V) :
    x ∈ (special ρ m).invariants ↔ ∀ i, x i ∈ ρ.invariants := by
  constructor
  · exact fun h i g => congrFun (h g) i
  · exact fun h g => funext fun i => h i g

def specialFixedEquiv (m : ℕ) :
    (special ρ m).invariants ≃ₗ[K] (Fin m → ρ.invariants) where
  toFun x i := ⟨x.val i, (mem_special_iff ρ _).mp x.property i⟩
  invFun x := ⟨fun i => (x i).val, (mem_special_iff ρ _).mpr fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fixedKernel (m : ℕ) : Submodule K (Fin m → V) :=
  LinearMap.ker (lower K V m) ⊓ (special ρ m).invariants

def bottomVector (m : ℕ) (v : V) : Fin m → V := fun i => if i.val = 0 then v else 0

theorem bottom_mem (m : ℕ) (v : ρ.invariants) : bottomVector m v.val ∈ fixedKernel ρ m := by
  constructor
  · apply LinearMap.mem_ker.mpr
    funext i
    change pad (bottomVector m v.val) (i.val + 1) = 0
    simp [pad, bottomVector]
  · apply (mem_special_iff ρ _).mpr
    intro i
    unfold bottomVector
    split
    · exact v.property
    · exact Submodule.zero_mem _

theorem ker_tail (x : Fin m → V) (hx : x ∈ LinearMap.ker (lower K V m))
    (i : Fin m) (hi : i.val ≠ 0) : x i = 0 := by
  let j : Fin m := ⟨i.val - 1, by omega⟩
  have e : pad x (j.val + 1) = 0 := congrFun (LinearMap.mem_ker.mp hx) j
  rwa [show j.val + 1 = i.val by dsimp [j]; omega, pad_at] at e

/-- Evaluation on the bottom of the chain, with inverse supported at 0. -/
def fixedKernelEquiv (hm : 0 < m) : fixedKernel ρ m ≃ₗ[K] ρ.invariants where
  toFun x := ⟨x.val ⟨0, hm⟩, (mem_special_iff ρ _).mp x.property.2 _⟩
  invFun v := ⟨bottomVector m v.val, bottom_mem ρ m v⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if i.val = 0 then x.val ⟨0, hm⟩ else 0) = x.val i
    split
    · next hi => rw [show i = ⟨0, hm⟩ from Fin.ext hi]
    · next hi => exact (ker_tail _ x.property.1 i hi).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem single_kernel_dim (K : Type*) [Field K] (hm : 0 < m) :
    finrank K (LinearMap.ker (lower K K m)) = 1 := by
  let ρ : Representation K Unit K := 1
  have ht : ρ.invariants = ⊤ := by
    apply top_unique
    intro v _ g
    rfl
  have hs : (special ρ m).invariants = ⊤ := by
    apply top_unique
    intro x _ g
    rfl
  have h := (fixedKernelEquiv ρ hm).finrank_eq
  rw [fixedKernel, hs, inf_top_eq, ht, finrank_top, finrank_self] at h
  exact h

variable [FiniteDimensional K V]

theorem specialFixed_dim (m : ℕ) :
    finrank K (special ρ m).invariants = m * finrank K ρ.invariants := by
  rw [(specialFixedEquiv ρ m).finrank_eq, finrank_pi_fintype]
  simp

def increment (m : ℕ) : ℕ :=
  finrank K (special ρ m).invariants - finrank K (fixedKernel ρ m)

theorem increment_formula (hm : 0 < m) :
    increment ρ m = (m - 1) * finrank K ρ.invariants := by
  rw [increment, specialFixed_dim, (fixedKernelEquiv ρ hm).finrank_eq, Nat.sub_mul, one_mul]

theorem special_sw (S : Swan.Steps I) (m : ℕ) :
    Swan.sw (special ρ m) S = (m : ℚ) * Swan.sw ρ S := by
  unfold Swan.sw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : finrank K (Swan.fixed (special ρ m) (S.level i)) =
      m * finrank K (Swan.fixed ρ (S.level i)) :=
    specialFixed_dim (ρ.comp (S.level i).subtype) m
  rw [e, finrank_pi_fintype]
  simp
  ring

def artin (S : Swan.Steps I) : ℚ :=
  (finrank K V : ℚ) - finrank K ρ.invariants + Swan.sw ρ S

def total (S : Swan.Steps I) (m : ℕ) : ℚ :=
  artin (special ρ m) S + increment ρ m

theorem total_formula (S : Swan.Steps I) (hm : 0 < m) :
    total ρ S m = (m : ℚ) * artin ρ S + ((m - 1 : ℕ) : ℚ) * finrank K ρ.invariants := by
  rw [total, increment_formula ρ hm, artin, artin, special_sw, specialFixed_dim, finrank_pi_fintype]
  simp
  ring

end WD
end LFInfra.HerbrandWD
