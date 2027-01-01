import Conjectures.LanglandsBridges.Assembly.MatrixSeparationReuse
import Conjectures.LanglandsBridges.Assembly.MultiSeedChart

namespace LiuEisenstein.RowBudget
open Conjectures.LanglandsBridges.Assembly Matrix
open scoped Classical
variable {G K k S I : Type} [Group G] [Field K] [Field k] [Fintype k]
  {F : S → Type} [∀ v, Field (F v)] {m : ℕ}

/-- A change of row by a principal factor plus a common shift preserves the
height difference, and hence also each individual shell, exactly. -/
theorem unscaleHeight (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (x y : I → ∀ v, Fin m → F v) (c : I → ∀ v, F v) (hc : ∀ i v, c i v ≠ 0)
    (eq : ∀ i v j, y i v j = c i v * x i v j)
    (P : I → S →₀ ℤ) (T : S →₀ ℤ) (ord : ∀ i v, ν v (c i v) = T v - P i v)
    (princ : ∀ i, total (P i) = 0) (L : I → S →₀ ℤ)
    (mins : ∀ i v, MinAt (ν v) (y i v) (L i v)) :
    ∃ D : I → S →₀ ℤ, (∀ i v, MinAt (ν v) (x i v) (D i v)) ∧
      ∀ i j, total (D i) - total (D j) = total (L i) - total (L j) := by
  let D := fun i => L i + P i - T
  refine ⟨D,?_,?_⟩
  · intro i v
    have nz (j) : y i v j ≠ 0 ↔ x i v j ≠ 0 := by rw [eq]; simp [hc i v]
    have weight (j) (hj : x i v j ≠ 0) : ν v (y i v j) = T v - P i v + ν v (x i v j) := by
      rw [eq,(laws v).mul _ _ (hc i v) hj, ord]
    obtain ⟨⟨j,hj,hmin⟩,lo⟩ := mins i v
    refine ⟨⟨j,(nz j).mp hj,?_⟩,?_⟩
    · rw [weight j ((nz j).mp hj)] at hmin
      simp only [D,Finsupp.sub_apply,Finsupp.add_apply]; omega
    · intro l hl
      have h := lo l ((nz l).mpr hl)
      rw [weight l hl] at h
      simp only [D,Finsupp.sub_apply,Finsupp.add_apply]; omega
  · have add (a b : S →₀ ℤ) : total (a+b) = total a + total b :=
      Finsupp.sum_add_index' (h := fun _ z => z) (fun _ => rfl) (fun _ _ _ => rfl)
    have deg (i) : total (D i) + total T = total (L i) := by
      rw [← add]; unfold D; rw [sub_add_cancel,add,princ,add_zero]
    intro i j
    linarith [deg i,deg j]

/-- Use the community matrix separation theorem only at the seed. The finiteness
and counts apply to a height on the *unscaled* rows. -/
theorem seedCount (div : K → S →₀ ℤ) (v₀ : S) (d : ℕ) (ι : K →+* HahnSeries ℤ k)
    (emb : ∀ v, K →+* F v) (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (π : F v₀) (w : I → Fin m → K) (seed : I) (o : Fin m) (a : Fin m → ℕ) (E : S →₀ ℕ)
    (M N : ∀ v, Matrix (Fin m) (Fin m) (F v))
    (hd : 0 < d) (prod : ∀ x, total (div x) = 0) (hz : div 0 = 0) (ho : div 1 = 0)
    (hord : ∀ x, div x v₀ = (d : ℤ) * (ι x).order)
    (sub : ∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat)
    (hemb : ∀ v x, ν v (emb v x) = div x v) (hπ : π ≠ 0) (hv : ν v₀ π = (d : ℤ))
    (inj : Function.Injective w) (piv : ∀ i, ∃ j, w i j = 1)
    (hs : ∀ j, w seed j = if j = o then 1 else 0) (high : ∀ j, j ≠ o → a j < a o)
    (inv : ∀ v, M v * N v = 1)
    (bd : ∀ v j l, -(E v : ℤ) ≤ ν v (M v j l) ∧ -(E v : ℤ) ≤ ν v (N v j l))
    (t κ : ℕ) (deep : 2 * cost E + 4 * κ < t * d)
    (x : I → ∀ v, Fin m → F v) (c : I → ∀ v, F v) (hc : ∀ i v, c i v ≠ 0)
    (pivot : I → K) (T : S →₀ ℤ) (ord : ∀ i v, ν v (c i v) = T v - div (pivot i) v)
    (eq : ∀ i v b, (∑ j, (emb v (w i j) *
      (if h : v = v₀ then (h.symm ▸ π : F v) ^ (t * a j) else 1)) * M v j b) = c i v * x i v b) :
    ∃ D : I → S →₀ ℤ, (∀ i v, MinAt (ν v) (x i v) (D i v)) ∧
      (∀ i, i ≠ seed → 4 * (κ : ℤ) < total (D seed) - total (D i)) ∧
      (let h := fun i => (total (D seed) - total (D i)).toNat
       (∀ i, h i = 0 ↔ i = seed) ∧ ∀ n, Set.Finite {i | h i = n} ∧
       Set.ncard {i | h i = n} ≤ Fintype.card k ^ (m * (3*(2*cost E) + 1)) *
         (Fintype.card k ^ (3*m)) ^ n) := by
  classical
  have hdeep : 2 * cost E < t * d := by omega
  obtain ⟨L,hmin,gap,unique,_,cnt⟩ := MatrixSeparationReuse K k S I div v₀ d ι F emb ν π m w seed o a E M N
    hd prod hz ho hord sub hemb (fun v => (laws v).zero) (fun v => (laws v).mul)
    (fun v => (laws v).add) hπ hv inj piv hs high inv bd t hdeep
  obtain ⟨D,hD,hdeg⟩ := unscaleHeight ν laws x _ c hc eq (fun i => div (pivot i)) T ord
    (fun i => prod _) L hmin
  refine ⟨D,hD,?_,?_⟩
  · intro i hi
    rw [hdeg]
    have g : ((t*d : ℕ) : ℤ) - 2 * (cost E : ℤ) ≤ total (L seed) - total (L i) := gap i hi
    omega
  · simp only [hdeg]
    exact ⟨unique,cnt⟩

#print axioms unscaleHeight
#print axioms seedCount
end LiuEisenstein.RowBudget
