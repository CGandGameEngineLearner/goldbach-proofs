
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Opposition
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic

/-! The geometric lemma at the level of classes. Maps are indexed by
all pairs for easy summation. Only nested pairs are used for induction
and restriction, and transport is used only along matched Levis. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

open Finset
open scoped Classical

variable {S W : Type*} [Group W]

def Weyl.reps [Fintype W] (A : Weyl S W) (J I : Finset S) : Finset W :=
  univ.filter (A.Rep J I)

structure ParabolicMaps (W : Type*) (K : Finset S → Type*) [∀ I, AddCommGroup (K I)] where
  ind : ∀ I J, K I →ₗ[ℤ] K J
  res : ∀ I J, K J →ₗ[ℤ] K I
  tr : W → ∀ I J, K I →ₗ[ℤ] K J

variable [Fintype S] [Fintype W]

/-- The unsigned geometric lemma is the input, with no splitting of a filtration. -/
structure DualitySystem (A : Weyl S W) (K : Finset S → Type*) [∀ I, AddCommGroup (K I)]
    extends ParabolicMaps W K where
  ind_id : ∀ I v, ind I I v = v
  res_id : ∀ I v, res I I v = v
  ind_trans : ∀ {I J L}, I ⊆ J → J ⊆ L → ∀ v, ind J L (ind I J v) = ind I L v
  res_trans : ∀ {I J L}, I ⊆ J → J ⊆ L → ∀ v, res I J (res J L v) = res I L v
  tr_id : ∀ I v, tr 1 I I v = v
  tr_mul : ∀ {x y I J L}, A.Sends y I J → A.Sends x J L → ∀ v,
    tr x J L (tr y I J v) = tr (x*y) I L v
  tr_ind : ∀ {x H I L}, A.Sends x I L → H ⊆ I → ∀ v,
    tr x I L (ind H I v) = ind (A.cut x L H) L (tr x H (A.cut x L H) v)
  geometric : ∀ J I v, res J univ (ind I univ v) =
    ∑ x ∈ A.reps J I, ind (A.cut x J I) J
      (tr x (A.cut x⁻¹ I J) (A.cut x J I) (res (A.cut x⁻¹ I J) I v))

variable {A : Weyl S W} {K : Finset S → Type*} [∀ I, AddCommGroup (K I)]

namespace DualitySystem
variable (P : DualitySystem A K)

/-- Weyl invariance of induced classes. Kept separate from the twisted theorem. -/
def Invariant : Prop :=
  ∀ {x I J}, A.Sends x I J → ∀ v, P.ind J univ (P.tr x I J v) = P.ind I univ v

def D (J : Finset S) : K J →ₗ[ℤ] K J :=
  ∑ I ∈ J.powerset, (-1 : ℤ)^I.card • ((P.ind I J).comp (P.res I J))

lemma D_apply (J : Finset S) (v : K J) :
    P.D J v = ∑ I ∈ J.powerset, (-1 : ℤ)^I.card • P.ind I J (P.res I J v) := by
  simp only [D, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

def steinberg (one : ∀ I, K I) : K univ :=
  ∑ I : Finset S, (-1 : ℤ)^((univ : Finset S).card - I.card) • P.ind I univ (one I)

end DualitySystem

lemma sign_twice {V : Type*} [AddCommGroup V] (n : ℕ) (v : V) :
    (-1 : ℤ)^n • (-1 : ℤ)^n • v = v := by
  rw [smul_smul, ← mul_pow]
  simp

omit [Fintype S] in
lemma toggle {V : Type*} [AddCommGroup V] {L : Finset S} {j : S} (hj : j ∈ L)
    (f : Finset S → V) (h : ∀ J, f (insert j J) = f J) :
    ∑ J ∈ L.powerset, (-1 : ℤ)^J.card • f J = 0 := by
  rw [← insert_erase hj, sum_powerset_insert (notMem_erase j L), ← sum_add_distrib]
  refine sum_eq_zero fun J hJ => ?_
  have hn : j ∉ J := fun he => notMem_erase j L ((mem_powerset.mp hJ) he)
  rw [h, card_insert_of_notMem hn, pow_succ]
  simp

lemma mobius {V : Type*} [AddCommGroup V] (g : Finset S → V) :
    (∑ I : Finset S, (-1 : ℤ)^I.card • ∑ H ∈ I.powerset, (-1 : ℤ)^H.card • g H) =
      g univ := by
  have expand (I : Finset S) :
      (∑ H ∈ I.powerset, (-1 : ℤ)^H.card • g H) =
        ∑ H : Finset S, (-1 : ℤ)^H.card • (if H ⊆ I then g H else 0) := by
    have e : I.powerset = univ.filter (fun H => H ⊆ I) := by ext; simp
    rw [e,sum_filter]
    exact sum_congr rfl fun H _ => by split <;> simp
  simp_rw [expand, smul_sum]
  rw [sum_comm, sum_eq_single (univ : Finset S)]
  · rw [sum_eq_single (univ : Finset S)]
    · simp [sign_twice]
    · intro I _ ne
      simp [ne]
    · simp
  · intro H _ ne
    obtain ⟨j,hj⟩ : ∃ j, j ∉ H := by
      by_contra! h
      exact ne (by ext; simp [h])
    rw [← powerset_univ]
    apply toggle (mem_univ j)
    intro I
    have e : H ⊆ insert j I ↔ H ⊆ I := by
      refine ⟨fun h i hi => (mem_insert.mp (h hi)).resolve_left ?_,fun h => Subset.trans h
        (subset_insert _ _)⟩
      exact fun h' => hj (h' ▸ hi)
    simp only [e]
  · simp

end LFInfra.AubertZelevinsky
