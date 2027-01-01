import Conjectures.LanglandsBridges.BridgeV1FunctionFieldChamberConvergence
-- Local integration of Conjectures.LanglandsBridges.BridgeV3ShiftedFlagHeightGapCount; original SHA-256 52bc6edae6a948833a2f41c2cb6b5b06eef283e34a4c9bbf1afbfbd9b9b4a2e3.
-- Reuse Field1328.count from the original community module instead of redeclaring it.


set_option maxHeartbeats 1000000 in
lemma countThird (K k S I : Type) [Field K] [Field k] [Fintype k]
    (div : K → S →₀ ℤ) (v₀ : S) (d : ℕ) (ι : K →+* HahnSeries ℤ k)
    (m : ℕ) (w : I → Fin m → K) (h : I → ℕ) (b : ℕ)
    (hd : 0 < d) (htot : ∀ x, (div x).sum (fun _ z => z) = 0)
    (hord : ∀ x, div x v₀ = (d : ℤ) * (ι x).order)
    (hneg : ∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat)
    (hw : Function.Injective w) (hp : ∀ i j, (div (w i j)).sum (fun _ z => (-z).toNat) ≤ b + h i) :
    ∀ n : ℕ, Set.Finite {i | h i = n} ∧
      Set.ncard {i | h i = n} ≤
        Fintype.card k ^ (m * (3*b + 1)) * (Fintype.card k ^ (3*m)) ^ n := by
  classical
  intro n
  let H := fun i => Finset.univ.sup (fun j => (div (w i j)).sum (fun _ z => (-z).toNat))
  obtain ⟨a,c⟩ := Field1328.count div v₀ d ι hd htot hord hneg w hw (b+n)
  have sub : {i | h i = n} ⊆ {i | H i ≤ b+n} := by
    intro i hi
    change h i = n at hi
    change H i ≤ b+n
    exact Finset.sup_le fun j _ => (hp i j).trans (by rw [hi])
  refine ⟨a.subset sub, (Set.ncard_le_ncard sub a).trans (c.trans_eq ?_)⟩
  rw [← pow_mul, ← pow_add]
  congr 1
  ring


set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.Assembly.ShiftedFlagReuse : (by
  classical
  exact
    ∀ (K k S I : Type) [Field K] [Field k] [Fintype k]
      (div : K → S →₀ ℤ) (v₀ : S) (d : ℕ) (ι : K →+* HahnSeries ℤ k)
      (m : ℕ) (w : I → Fin m → K) (seed : I) (j₀ : Fin m)
      (L : I → S →₀ ℤ) (shift : Fin m → S →₀ ℤ) (E : S →₀ ℤ),
    let total := fun D : S →₀ ℤ => D.sum (fun _ z => z)
    let pole := fun x : K => (div x).sum (fun _ z => (-z).toNat)
    let h := fun i => (total (L seed) - total (L i)).toNat
    let b := (total E - total (L seed)).toNat
    0 < d → (∀ x, total (div x) = 0) →
    (∀ x, div x v₀ = (d : ℤ) * (ι x).order) →
    (∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat) →
    div 0 = 0 → div 1 = 0 → Function.Injective w →
    (∀ i, ∃ j, w i j = 1) → (∀ j, w seed j = if j = j₀ then 1 else 0) →
    (∀ i j, w i j ≠ 0 → ∀ v, L i v ≤ div (w i j) v + shift j v) →
    (∀ j v, shift j v ≤ E v) →
    (∀ j, j ≠ j₀ → total (shift j) < total (L seed)) →
    (∀ i, 0 ≤ total (L seed) - total (L i) ∧ (h i = 0 ↔ i = seed)) ∧
    (∀ i j, pole (w i j) ≤ b + h i) ∧
    ∀ n : ℕ, Set.Finite {i | h i = n} ∧
      Set.ncard {i | h i = n} ≤
        Fintype.card k ^ (m * (3*b + 1)) * (Fintype.card k ^ (3*m)) ^ n) := by
  classical
  intro K k S I _ _ _ div v₀ d ι m w seed j₀ L shift E total pole h b
    hd htot hord hneg hzero hone hw hn hs hL hE hgap
  have tmono (A B : S →₀ ℤ) (hab : ∀ v, A v ≤ B v) : total A ≤ total B :=
    Finsupp.sum_le_sum_index (f₁ := A) (f₂ := B) (h := fun _ z => z)
      hab (fun _ _ _ _ hxy => hxy) (fun _ _ => rfl)
  have tadd (A B : S →₀ ℤ) : total (A+B) = total A + total B :=
    Finsupp.sum_add_index' (h := fun _ z => z) (fun _ => rfl) (fun _ _ _ => rfl)
  have hfirst : ∀ i, 0 ≤ total (L seed) - total (L i) ∧ (h i = 0 ↔ i = seed) := by
    intro i
    by_cases hi : i = seed
    · subst i
      simp [h]
    obtain ⟨j,hj,hij⟩ : ∃ j, j ≠ j₀ ∧ w i j ≠ 0 := by
      by_contra! hno
      obtain ⟨j,hj⟩ := hn i
      have hj0 : j = j₀ := by
        by_contra hj0
        exact one_ne_zero (α := K) (hj.symm.trans (hno j hj0))
      apply hi
      apply hw
      funext a
      rw [hs]
      split
      · next ha => rw [ha, ← hj0, hj]
      · next ha => exact hno a ha
    have hlt := tmono (L i) (div (w i j) + shift j) (hL i j hij)
    rw [tadd, htot, zero_add] at hlt
    have hpos := hlt.trans_lt (hgap j hj)
    refine ⟨sub_nonneg.mpr hpos.le, ?_⟩
    exact iff_of_false (by dsimp only [h]; omega) hi
  have hpole : ∀ i j, pole (w i j) ≤ b + h i := by
    intro i j
    by_cases hij : w i j = 0
    · simp [pole, hij, hzero]
    obtain ⟨k,hk⟩ := hn i
    have hle (v : S) : L i v ≤ E v := by
      have h1 := hL i k (by rw [hk]; exact one_ne_zero) v
      rw [hk, hone, Finsupp.zero_apply, zero_add] at h1
      exact h1.trans (hE k v)
    let T := (div (w i j)).support ∪ E.support ∪ (L i).support
    have ha : (div (w i j)).support ⊆ T := by
      exact Finset.subset_union_left.trans Finset.subset_union_left
    have hb : E.support ⊆ T := by
      exact Finset.subset_union_right.trans Finset.subset_union_left
    have hc : (L i).support ⊆ T := Finset.subset_union_right
    have hsum : (pole (w i j) : ℤ) ≤ total E - total (L i) := by
      dsimp only [pole,total]
      rw [Finsupp.sum_of_support_subset _ ha _ (fun _ _ => rfl),
          Finsupp.sum_of_support_subset _ hb _ (fun _ _ => rfl),
          Finsupp.sum_of_support_subset _ hc _ (fun _ _ => rfl),
          Nat.cast_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro v _
      have := hle v
      have := hL i j hij v
      have := hE j v
      omega
    dsimp only [h,b]
    omega
  exact ⟨hfirst, hpole, countThird K k S I div v₀ d ι m w h b hd htot hord hneg hw hpole⟩
