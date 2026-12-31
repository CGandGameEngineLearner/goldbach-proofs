import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Fintype.Card

namespace Liuxiv.SymplecticLeviRigidity
variable {α ι : Type*} [Fintype ι]
variable (t : α) (dual : α → α) (V R : Multiset α) (B : ι → Multiset α)

def pairedBlocks : Multiset α := ∑ i, (B i + (B i).map dual)

theorem block_le (h : pairedBlocks dual B + R = V + {t} + {t}) (i : ι) :
    B i + (B i).map dual ≤ V + {t} + {t} := by
  rw [← h]
  apply le_trans _ (Multiset.le_add_right _ _)
  exact Finset.single_le_sum (f := fun j => B j + (B j).map dual)
    (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)

variable [DecidableEq α]

theorem constituent_trivial (hV : V.Nodup) (hs : ∀ a ∈ V, dual a = a)
    (h : pairedBlocks dual B + R = V + {t} + {t}) (i : ι) (a : α) (ha : a ∈ B i) :
    a = t := by
  by_contra hn
  have hle := Multiset.count_le_of_le a (block_le t dual V R B h i)
  simp only [Multiset.count_add, Multiset.count_eq_zero.mpr
    (show a ∉ ({t} : Multiset α) from by simpa using hn), add_zero] at hle
  have h₁ := Multiset.count_pos.mpr ha
  have hmem : a ∈ V := Multiset.count_pos.mp (by omega)
  have h₂ := Multiset.mem_map_of_mem dual ha
  rw [hs a hmem] at h₂
  have hpos := Multiset.count_pos.mpr h₂
  have hnd := Multiset.nodup_iff_count_le_one.mp hV a
  omega

theorem blocks_nonempty (h : pairedBlocks dual B + R = V + {t} + {t})
    (htop : IsEmpty ι → R.count t ≤ 1) : Nonempty ι := by
  by_contra! hem
  have hle := htop hem
  have h' : R = V + {t} + {t} := by simpa [pairedBlocks] using h
  rw [h', Multiset.count_add, Multiset.count_add, Multiset.count_singleton_self] at hle
  omega

theorem block_eq_singleton (hV : V.Nodup) (hs : ∀ a ∈ V, dual a = a)
    (ht : t ∉ V) (hd : dual t = t) (hp : ∀ i, B i ≠ 0)
    (h : pairedBlocks dual B + R = V + {t} + {t}) (i : ι) : B i = {t} := by
  have he := Multiset.eq_replicate_of_mem (constituent_trivial t dual V R B hV hs h i)
  have hle := Multiset.count_le_of_le t (block_le t dual V R B h i)
  rw [Multiset.count_add, he, Multiset.map_replicate, hd] at hle
  simp [Multiset.count_eq_zero.mpr ht] at hle
  have hpos := Multiset.card_pos.mpr (hp i)
  have hcard : (B i).card = 1 := by omega
  rw [he, hcard, Multiset.replicate_one]

theorem levi_rigidity (hV : V.Nodup) (hs : ∀ a ∈ V, dual a = a)
    (ht : t ∉ V) (hd : dual t = t) (hp : ∀ i, B i ≠ 0)
    (h : pairedBlocks dual B + R = V + {t} + {t}) (htop : IsEmpty ι → R.count t ≤ 1) :
    Fintype.card ι = 1 ∧ (∀ i, B i = {t}) ∧ R = V := by
  have hB := block_eq_singleton t dual V R B hV hs ht hd hp h
  have hpos := Fintype.card_pos_iff.mpr (blocks_nonempty t dual V R B h htop)
  have he : pairedBlocks dual B = Fintype.card ι • ({t} + {t} : Multiset α) := by
    simp [pairedBlocks, hB, hd]
  rw [he] at h
  have hn := congrArg (Multiset.count t) h
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
    Multiset.count_eq_zero.mpr ht] at hn
  have hi : Fintype.card ι = 1 := by omega
  rw [hi, one_nsmul, add_comm _ R, ← add_assoc] at h
  exact ⟨hi, hB, add_right_cancel (add_right_cancel h)⟩

theorem rank_recovery (hV : V.Nodup) (hs : ∀ a ∈ V, dual a = a)
    (ht : t ∉ V) (hd : dual t = t) (hp : ∀ i, B i ≠ 0)
    (h : pairedBlocks dual B + R = V + {t} + {t}) (htop : IsEmpty ι → R.count t ≤ 1)
    (n n' : ℕ) (dim : α → ℕ) (hdim : dim t = 1)
    (hrank : (∑ i, ((B i).map dim).sum) + n' = n + 1) :
    Fintype.card ι = 1 ∧ (∀ i, ((B i).map dim).sum = 1) ∧ n' = n ∧ R = V := by
  obtain ⟨hi, hb, hr⟩ := levi_rigidity t dual V R B hV hs ht hd hp h htop
  have he : ∀ i, ((B i).map dim).sum = 1 := fun i => by rw [hb i, Multiset.map_singleton, Multiset.sum_singleton, hdim]
  simp [he, hi] at hrank
  exact ⟨hi, he, by omega, hr⟩

section Restriction
variable {Z G k Place X : Type*} [CommGroup Z] [Group G]

def slice (f : Z × G → k) (z : Z) (g : G) : k := f ((1,g) * (z,1))

theorem slice_apply (f : Z × G → k) (z : Z) (g : G) : slice f z g = f (z,g) := by
  simp [slice]

variable [CommRing k]

theorem slice_nonzero (f : Z × G → k) (hf : f ≠ 0) : ∃ z, slice f z ≠ 0 := by
  by_contra! h
  apply hf
  funext x
  obtain ⟨z, g⟩ := x
  rw [← slice_apply f z g, h]
  rfl

theorem slice_eigen (f : Z × G → k) (z : Z) (S : Finset G) (c : G → k) (val₀ : k)
    (h : ∀ x : Z × G, ∑ u ∈ S, c u * f (x * (1,u)) = val₀ * f x) :
    ∀ g, ∑ u ∈ S, c u * slice f z (g * u) = val₀ * slice f z g := by
  intro g
  simpa [slice_apply, Prod.mk_mul_mk] using h (z, g)

theorem simultaneous_restriction (f : Z × G → k) (hf : f ≠ 0)
    (L : Subgroup G) (U : Set Place) (K : Place → Subgroup G)
    (S : Place → X → Finset G) (c : Place → X → G → k) (ev : Place → X → k)
    (hL : ∀ γ ∈ L, ∀ x, f ((1,γ) * x) = f x)
    (hK : ∀ v ∈ U, ∀ u ∈ K v, ∀ x, f (x * (1,u)) = f x)
    (hev : ∀ v ∈ U, ∀ a x, ∑ u ∈ S v a, c v a u * f (x * (1,u)) = ev v a * f x) :
    ∃ z : Z, slice f z ≠ 0 ∧
      (∀ γ ∈ L, ∀ g, slice f z (γ * g) = slice f z g) ∧
      (∀ v ∈ U, ∀ u ∈ K v, ∀ g, slice f z (g * u) = slice f z g) ∧
      ∀ v ∈ U, ∀ a g, ∑ u ∈ S v a, c v a u * slice f z (g * u) = ev v a * slice f z g := by
  obtain ⟨z, hz⟩ := slice_nonzero f hf
  refine ⟨z, hz, ?_, ?_, fun v hv a => slice_eigen f z _ _ _ (hev v hv a)⟩
  · intro γ hγ g
    simpa [slice_apply, Prod.mk_mul_mk] using hL γ hγ (z, g)
  · intro v hv u hu g
    simpa [slice_apply, Prod.mk_mul_mk] using hK v hv u hu (z, g)

end Restriction

theorem example_rank (n' : ℕ) (σ₀ : Multiset ℕ)
    (h : pairedBlocks id (fun _ : Fin 1 => ({0} : Multiset ℕ)) + σ₀ =
      {1,2,3,4,5} + {0} + {0}) (hr : 1 + n' = 2 + 1) :
    n' = 2 ∧ σ₀ = {1,2,3,4,5} := by
  have h₀ := rank_recovery 0 id {1,2,3,4,5} σ₀ (fun _ : Fin 1 => {0})
    (by decide) (fun _ _ => rfl) (by decide) rfl (by intro _; decide)
    h (fun he => (he.false 0).elim) 2 n' (fun _ => 1) rfl (by simpa using hr)
  exact h₀.2.2

theorem example_failure_without_selfdual :
    ∃ (dual : ℕ → ℕ) (V R : Multiset ℕ) (B : Fin 1 → Multiset ℕ),
      Function.Involutive dual ∧ dual 0 = 0 ∧ V.Nodup ∧ 0 ∉ V ∧
      (∀ i, (B i).card = 1) ∧ pairedBlocks dual B + R = V + {0} + {0} ∧ R ≠ V := by
  let dual := fun i : ℕ => if i = 1 then 2 else if i = 2 then 1 else i
  refine ⟨dual, {1,2,3,4,5}, {3,4,5,0,0}, fun _ => {1}, ?_, rfl, by decide, by decide,
    fun _ => rfl, ?_, by decide⟩
  · intro i
    dsimp [dual]
    split_ifs <;> omega
  · simp only [pairedBlocks, Finset.univ_unique, Finset.sum_singleton]
    decide +revert

#print axioms levi_rigidity
#print axioms rank_recovery
#print axioms simultaneous_restriction
#print axioms example_rank
#print axioms example_failure_without_selfdual

end Liuxiv.SymplecticLeviRigidity
