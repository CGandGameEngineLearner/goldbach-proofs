import Conjectures.LanglandsBridges.Assembly.SeedCount
import Conjectures.LanglandsBridges.Assembly.RegularSlope
import Conjectures.LanglandsBridges.Assembly.MinorCosets

namespace LiuEisenstein.RowBudget
open Matrix
open scoped Classical
variable {G K k S I : Type} [Group G] [Field K] [Field k] [Fintype k]
  {F : S → Type} [∀ v, Field (F v)] {m : ℕ}

/-- Use a genuine inverse translate supported at one place. The added scalar
in the shifted matrix is principal up to the same one-place divisor for all rows. -/
theorem translatedSeedCount (div : K → S →₀ ℤ) (v₀ : S) (d : ℕ) (ι : K →+* HahnSeries ℤ k)
    (emb : ∀ v, K →+* F v) (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (π : F v₀) (w : I → Fin m → K) (seed : I) (o : Fin m) (E : S →₀ ℕ)
    (R : ∀ v, G →* Matrix (Fin m) (Fin m) (F v)) (g τ : G) (δ : I → G)
    (row : I → Fin m → K) (pivot : I → Fin m) (wt : Fin m → ℤ)
    (hd : 0 < d) (prod : ∀ x, total (div x) = 0) (hz : div 0 = 0) (ho : div 1 = 0)
    (hord : ∀ x, div x v₀ = (d : ℤ) * (ι x).order)
    (sub : ∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat)
    (hemb : ∀ v x, ν v (emb v x) = div x v) (hπ : π ≠ 0) (hv : ν v₀ π = (d : ℤ))
    (inj : Function.Injective w) (hs : ∀ j, w seed j = if j = o then 1 else 0)
    (raw : ∀ i v j, R v (δ i) o j = emb v (row i j))
    (nz : ∀ i, row i (pivot i) ≠ 0) (norm : ∀ i j, w i j = row i j / row i (pivot i))
    (diag : R v₀ τ = diagonal (fun j => π ^ wt j)) (away : ∀ v, v ≠ v₀ → R v τ = 1)
    (low : ∀ j, j ≠ o → wt o < wt j)
    (bd : ∀ v j l, -(E v : ℤ) ≤ ν v (R v g j l) ∧ -(E v : ℤ) ≤ ν v (R v (g⁻¹) j l))
    (t κ : ℕ) (deep : 2 * cost E + 4 * κ < t * d) :
    ∃ D : I → S →₀ ℤ, (∀ i v, MinAt (ν v) (R v (δ i * (τ⁻¹ ^ t * g)) o) (D i v)) ∧
      (∀ i, i ≠ seed → 4 * (κ : ℤ) < total (D seed) - total (D i)) ∧
      (let h := fun i => (total (D seed) - total (D i)).toNat
       (∀ i, h i = 0 ↔ i = seed) ∧ ∀ n, Set.Finite {i | h i = n} ∧
       Set.ncard {i | h i = n} ≤ Fintype.card k ^ (m * (3*(2*cost E) + 1)) *
         (Fintype.card k ^ (3*m)) ^ n) := by
  obtain ⟨a,z,_,high,atPlace⟩ := inverseTranslatedRow (R v₀) o τ π hπ wt diag low (emb v₀)
  let u : ∀ v, F v := fun v => if e : v = v₀ then (e.symm ▸ π : F v) ^ ((t : ℤ) * z) else 1
  have unz (v) : u v ≠ 0 := by
    by_cases e : v = v₀
    · subst v; simp [u,zpow_ne_zero _ hπ]
    · simp [u,e]
  let T : S →₀ ℤ := Finsupp.single v₀ (ν v₀ (u v₀))
  have hu (v) : ν v (u v) = T v := by
    by_cases e : v = v₀
    · subst v; simp [T]
    · have he := hemb v 1
      rw [map_one,ho] at he
      simp [u,e,T,he]
  let b := fun i => row i (pivot i)
  let c := fun i v => u v / emb v (b i)
  have bn (i v) : emb v (b i) ≠ 0 := (map_ne_zero _).mpr (nz i)
  have cn (i v) : c i v ≠ 0 := div_ne_zero (unz v) (bn i v)
  have ord (i v) : ν v (c i v) = T v - div (b i) v := by
    have h := (laws v).mul _ _ (cn i v) (bn i v)
    rw [show c i v * emb v (b i) = u v from div_mul_cancel₀ _ (bn i v),hu,hemb] at h
    exact eq_sub_of_add_eq h.symm
  refine seedCount div v₀ d ι emb ν laws π w seed o a E (fun v => R v g) (fun v => R v (g⁻¹))
    hd prod hz ho hord sub hemb hπ hv inj (fun i => ⟨pivot i,by rw [norm,div_self (nz i)]⟩) hs high
    (fun v => by rw [← map_mul,mul_inv_cancel,map_one]) bd t κ deep
    (fun i v => R v (δ i * (τ⁻¹ ^ t * g)) o) c cn b T ord ?_
  intro i v l
  by_cases e : v = v₀
  · subst v
    simpa [norm,c,u,b,mul_assoc] using
      (atPlace t (δ i) g (row i) (raw i v₀) (pivot i) (nz i)).2 l
  · have hτ : R v τ⁻¹ = 1 := by
      have he := map_mul (R v) τ⁻¹ τ
      rw [inv_mul_cancel,map_one,away v e,mul_one] at he
      exact he.symm
    simp only [dite_eq_right e,mul_one,map_mul,map_pow,hτ,one_pow,one_mul,Matrix.mul_apply,raw,norm,map_div₀,c,u,b]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

#print axioms translatedSeedCount
end LiuEisenstein.RowBudget
