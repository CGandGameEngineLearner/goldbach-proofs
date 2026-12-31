import Mathlib
namespace Field1328

variable {K k S : Type} [Field K] [Field k]

set_option maxHeartbeats 1000000 in
theorem count [Fintype k] (div : K → S →₀ ℤ) (v₀ : S) (deg : ℕ) (ι : K →+* HahnSeries ℤ k)
    (hdeg : 0 < deg)
    (hsum : ∀ x, (div x).sum (fun _ z => z) = 0)
    (hord : ∀ x, div x v₀ = (deg : ℤ) * (ι x).order)
    (hsub : ∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat)
    {D : Type} {m : ℕ} (coord : D → Fin m → K) (inj : Function.Injective coord) :
    let pole := fun x : K => (div x).sum (fun _ z => (-z).toNat)
    let H := fun i => Finset.univ.sup (fun j => pole (coord i j))
    ∀ n : ℕ, Set.Finite {i | H i ≤ n} ∧
        Set.ncard {i | H i ≤ n} ≤ Fintype.card k ^ (m * (3*n + 1)) := by
  classical
  intro pole H n
  have bound (x : K) : -(pole x : ℤ) ≤ (ι x).order ∧ (ι x).order ≤ (pole x : ℤ) := by
    let A := insert v₀ (div x).support
    have hv : v₀ ∈ A := Finset.mem_insert_self _ _
    have hh : (div x).support ⊆ A := Finset.subset_insert _ _
    have hp : (pole x : ℤ) = ∑ v ∈ A, ((-(div x v)).toNat : ℤ) := by
      unfold pole
      rw [Finsupp.sum_of_support_subset _ hh _ (by simp)]
      push_cast
      rfl
    have hz := hsum x
    rw [Finsupp.sum_of_support_subset _ hh _ (by simp)] at hz
    have lo : ((-(div x v₀)).toNat : ℤ) ≤ (pole x : ℤ) := by
      rw [hp]
      exact Finset.single_le_sum (f := fun v => ((-(div x v)).toNat : ℤ)) (by intros; omega) hv
    have hi : div x v₀ + ((-(div x v₀)).toNat : ℤ) ≤ (pole x : ℤ) := by
      have h := Finset.single_le_sum (f := fun v => div x v + ((-(div x v)).toNat : ℤ))
        (fun v _ => by omega) hv
      rwa [Finset.sum_add_distrib,hz,zero_add,← hp] at h
    have hd : (1 : ℤ) ≤ deg := by omega
    rw [hord x] at lo hi
    constructor
    · by_contra! h
      nlinarith [show -((deg : ℤ) * (ι x).order) ≤ pole x by omega]
    · by_contra! h
      nlinarith [show (deg : ℤ) * (ι x).order ≤ pole x by omega]
  have sub (x y : K) : pole (x-y) ≤ pole x + pole y := by
    let A := (div (x-y)).support ∪ ((div x).support ∪ (div y).support)
    have hd : (div (x-y)).support ⊆ A := Finset.subset_union_left
    have hx : (div x).support ⊆ A := Finset.subset_union_left.trans Finset.subset_union_right
    have hy : (div y).support ⊆ A := Finset.subset_union_right.trans Finset.subset_union_right
    unfold pole
    rw [Finsupp.sum_of_support_subset _ hd _ (by simp),Finsupp.sum_of_support_subset _ hx _ (by simp),
      Finsupp.sum_of_support_subset _ hy _ (by simp),← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun v _ => hsub x y v)
  let R := {i | H i ≤ n}
  let code (i : R) (j : Fin m) (u : Fin (3*n+1)) := (ι (coord i.val j)).coeff ((u.val : ℤ) - n)
  have hc : Function.Injective code := by
    intro i j hij
    apply Subtype.ext
    apply inj
    funext l
    let x := coord i.val l
    let y := coord j.val l
    have hx : pole x ≤ n := (Finset.le_sup (f := fun a => pole (coord i.val a))
      (Finset.mem_univ l)).trans i.property
    have hy : pole y ≤ n := (Finset.le_sup (f := fun a => pole (coord j.val a))
      (Finset.mem_univ l)).trans j.property
    have hxy : (ι (x-y)).order ≤ 2 * (n : ℤ) := by
      have := (bound (x-y)).2
      have := sub x y
      omega
    apply sub_eq_zero.mp
    change x-y = 0
    apply ι.injective
    rw [map_zero,← HahnSeries.coeff_order_eq_zero]
    let z := (ι (x-y)).order
    change (ι (x-y)).coeff z = 0
    rw [map_sub,HahnSeries.coeff_sub,sub_eq_zero]
    by_cases h : z < -(n : ℤ)
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := ι x)
          (lt_of_lt_of_le (by omega) (bound x).1),
          HahnSeries.coeff_eq_zero_of_lt_order (x := ι y)
          (lt_of_lt_of_le (by omega) (bound y).1)]
    · let u : Fin (3*n+1) := ⟨(z+n).toNat, by dsimp [z]; omega⟩
      have hu : (u.val : ℤ) - n = z := by dsimp [u]; omega
      rw [← hu]
      exact congrFun (congrFun hij l) u
  let : Fintype R := Fintype.ofInjective code hc
  refine ⟨Set.toFinite R,?_⟩
  rw [← Set.fintypeCard_eq_ncard R]
  have h := Fintype.card_le_of_injective code hc
  simpa only [Fintype.card_fun,Fintype.card_fin,← pow_mul, Nat.mul_comm (3*n+1) m] using h

end Field1328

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
theorem Conjectures.LanglandsBridges.BridgeV3ShiftedFlagHeightGapCount : (by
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
