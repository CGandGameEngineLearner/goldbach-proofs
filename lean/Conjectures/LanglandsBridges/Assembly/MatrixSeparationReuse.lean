-- Integrated from V3EisensteinAdelicMatrixHeightSeparation, 0b8b9f4dcfffa063696e956a9d30bdf12dbd069e4a0a110bbb2129846492a603.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.ShiftedFlagReuse

namespace AdelicHeightSeparation

variable {R : Type} [Field R] {m : ℕ}

private lemma rowBound (ν : R → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y)
    (ha : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y))
    (x : Fin m → R) (M : Matrix (Fin m) (Fin m) R) (a b : ℤ)
    (hx : ∀ j, x j ≠ 0 → a ≤ ν (x j)) (hM : ∀ j k, b ≤ ν (M j k))
    (k : Fin m) (hn : Matrix.vecMul x M k ≠ 0) :
    a + b ≤ ν (Matrix.vecMul x M k) := by
  let f := fun j => x j * M j k
  have aux (s : Finset (Fin m)) (h : ∑ j ∈ s, f j ≠ 0) : a + b ≤ ν (∑ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simp at h
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj] at h ⊢
      by_cases hz : f j = 0
      · rw [hz, zero_add] at h ⊢
        exact ih h
      have hp : a + b ≤ ν (f j) := by
        obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hz
        unfold f
        rw [hm _ _ h₁ h₂]
        exact add_le_add (hx _ h₁) (hM _ _)
      by_cases hs : ∑ i ∈ s, f i = 0
      · rwa [hs, add_zero]
      exact (le_min hp (ih hs)).trans (ha _ _ hz hs h)
  exact aux Finset.univ hn

private lemma rowMin (ν : R → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y)
    (ha : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y))
    (x : Fin m → R) (M N : Matrix (Fin m) (Fin m) R) (e : ℤ)
    (hx : ∃ j, x j ≠ 0) (hi : M * N = 1)
    (hb : ∀ j k, -e ≤ ν (M j k) ∧ -e ≤ ν (N j k)) :
    let y := Matrix.vecMul x M
    ∃ l : ℤ, ((∃ k, y k ≠ 0 ∧ ν (y k) = l) ∧ ∀ k, y k ≠ 0 → l ≤ ν (y k)) ∧
      (∀ j, x j ≠ 0 → l ≤ ν (x j) + e) ∧
      ∀ a, (∀ j, x j ≠ 0 → a ≤ ν (x j)) → a - e ≤ l := by
  classical
  intro y
  have inv : Matrix.vecMul y N = x := by
    rw [show y = Matrix.vecMul x M from rfl, Matrix.vecMul_vecMul, hi, Matrix.vecMul_one]
  have ne : (Finset.univ.filter (fun k => y k ≠ 0)).Nonempty := by
    obtain ⟨j,hj⟩ := hx
    by_contra hs
    have hz : y = 0 := by
      ext k
      by_contra hk
      exact hs ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
    rw [hz, Matrix.zero_vecMul] at inv
    exact hj (congrFun inv.symm j)
  obtain ⟨k,hk,hl⟩ := Finset.exists_min_image _ (fun k => ν (y k)) ne
  have nz := (Finset.mem_filter.mp hk).2
  have mn (j) (hj : y j ≠ 0) : ν (y k) ≤ ν (y j) :=
    hl j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  refine ⟨ν (y k), ⟨⟨k, nz, rfl⟩, mn⟩, ?_, ?_⟩
  · intro j hj
    have h := rowBound ν hm ha y N (ν (y k)) (-e) mn (fun i b => (hb i b).2) j
    rw [inv] at h
    have := h hj
    omega
  · intro a h
    exact rowBound ν hm ha x M a (-e) h (fun i b => (hb i b).1) k nz

private lemma powValue (ν : R → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y)
    (π : R) (hπ : π ≠ 0) (n : ℕ) : ν (π ^ n) = (n : ℤ) * ν π := by
  induction n with
  | zero =>
    have h := hm 1 1 one_ne_zero one_ne_zero
    simp at h
    simp [h]
  | succ n ih =>
    rw [pow_succ, hm _ _ (pow_ne_zero _ hπ) hπ, ih]
    push_cast
    ring

end AdelicHeightSeparation

open AdelicHeightSeparation

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.Assembly.MatrixSeparationReuse : (by
  classical
  exact
    ∀ (K k S I : Type) [Field K] [Field k] [Fintype k]
      (div : K → S →₀ ℤ) (v₀ : S) (d : ℕ) (ι : K →+* HahnSeries ℤ k)
      (F : S → Type) [∀ v, Field (F v)] (emb : ∀ v, K →+* F v)
      (ν : ∀ v, F v → ℤ) (π : F v₀) (m : ℕ) (w : I → Fin m → K)
      (seed : I) (j₀ : Fin m) (a : Fin m → ℕ) (E : S →₀ ℕ)
      (M N : ∀ v, Matrix (Fin m) (Fin m) (F v)),
    let total := fun D : S →₀ ℤ => D.sum (fun _ z => z)
    let e := E.sum (fun _ z => z)
    let pole := fun x : K => (div x).sum (fun _ z => (-z).toNat)
    0 < d → (∀ x, total (div x) = 0) → div 0 = 0 → div 1 = 0 →
    (∀ x, div x v₀ = (d : ℤ) * (ι x).order) →
    (∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat) →
    (∀ v x, ν v (emb v x) = div x v) → (∀ v, ν v 0 = 0) →
    (∀ v x y, x ≠ 0 → y ≠ 0 → ν v (x*y) = ν v x + ν v y) →
    (∀ v x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν v x) (ν v y) ≤ ν v (x+y)) →
    π ≠ 0 → ν v₀ π = (d : ℤ) →
    Function.Injective w → (∀ i, ∃ j, w i j = 1) →
    (∀ j, w seed j = if j = j₀ then 1 else 0) → (∀ j, j ≠ j₀ → a j < a j₀) →
    (∀ v, M v * N v = 1) →
    (∀ v j k, -(E v : ℤ) ≤ ν v (M v j k) ∧ -(E v : ℤ) ≤ ν v (N v j k)) →
    ∀ t : ℕ, 2 * e < t * d →
      let scale := fun (v : S) (j : Fin m) =>
        if hv : v = v₀ then (hv.symm ▸ π : F v) ^ (t * a j) else 1
      let y := fun i v b => ∑ j, (emb v (w i j) * scale v j) * M v j b
      ∃ L : I → S →₀ ℤ,
        (∀ i v, (∃ b, y i v b ≠ 0 ∧ ν v (y i v b) = L i v) ∧
          ∀ b, y i v b ≠ 0 → L i v ≤ ν v (y i v b)) ∧
        (let h := fun i => (total (L seed) - total (L i)).toNat
         (∀ i, i ≠ seed → ((t*d : ℕ) : ℤ) - 2 * e ≤ total (L seed) - total (L i)) ∧
         (∀ i, h i = 0 ↔ i = seed) ∧
         (∀ i j, pole (w i j) ≤ 2 * e + h i) ∧
         ∀ n : ℕ, Set.Finite {i | h i = n} ∧
           Set.ncard {i | h i = n} ≤
             Fintype.card k ^ (m * (3*(2*e) + 1)) * (Fintype.card k ^ (3*m)) ^ n)) := by
  classical
  intro K k S I _ _ _ div v₀ d ι F _ emb ν π m w seed j₀ a E M N total e pole
    hd htot hz ho hord hsub hemb _ hmul hadd hπ hπv hw hn hs ha hinv hb t ht scale y
  let er : S →₀ ℤ := E.mapRange (fun n : ℕ => (n : ℤ)) (by simp)
  let ram (j : Fin m) : S →₀ ℤ := Finsupp.single v₀ (↑(t*d) * (a j : ℤ))
  let sh (j : Fin m) := ram j + er
  have ter : total er = (e : ℤ) := by
    unfold total er e
    rw [Finsupp.sum_mapRange_index (by intros; rfl)]
    simp [Finsupp.sum]
  have tadd (A B : S →₀ ℤ) : total (A+B) = total A + total B :=
    Finsupp.sum_add_index' (h := fun _ z => z) (fun _ => rfl) (fun _ _ _ => rfl)
  have tmono (A B : S →₀ ℤ) (hab : ∀ v, A v ≤ B v) : total A ≤ total B :=
    Finsupp.sum_le_sum_index (f₁ := A) (f₂ := B) (h := fun _ z => z)
      hab (fun _ _ _ _ hxy => hxy) (fun _ _ => rfl)
  have tram (j) : total (ram j) = (↑(t*d) * (a j : ℤ)) :=
    Finsupp.sum_single_index rfl
  have ts (j) : total (sh j) = ↑(t*d) * (a j : ℤ) + e := by
    rw [show sh j = ram j + er from rfl, tadd, tram, ter]
  have sc (v j) : scale v j ≠ 0 ∧ ν v (scale v j) = ram j v := by
    by_cases h : v = v₀
    · subst v
      simp only [scale, dite_eq_left, ram, Finsupp.single_eq_same]
      refine ⟨pow_ne_zero _ hπ, ?_⟩
      rw [powValue _ (hmul _) _ hπ, hπv]
      push_cast
      ring
    · have h1 := hmul v 1 1 one_ne_zero one_ne_zero
      simp at h1
      simp [scale, h, ram, h1]
  let x (i : I) (v : S) (j : Fin m) := emb v (w i j) * scale v j
  have nx (i v j) : x i v j ≠ 0 ↔ w i j ≠ 0 := by
    simp [x, (sc v j).1]
  have vx (i v j) (hj : w i j ≠ 0) : ν v (x i v j) = div (w i j) v + ram j v := by
    unfold x
    rw [hmul v _ _ (by simpa using hj) (sc v j).1, hemb, (sc v j).2]
  have xn (i v) : ∃ j, x i v j ≠ 0 := by
    obtain ⟨j,hj⟩ := hn i
    exact ⟨j,(nx i v j).mpr (by simp [hj])⟩
  choose l ml upper lower using fun (i : I) (v : S) =>
    rowMin (ν v) (hmul v) (hadd v) (x i v) (M v) (N v) (E v) (xn i v) (hinv v) (hb v)
  have hi (i j) (hj : w i j ≠ 0) (v) : l i v ≤ div (w i j) v + sh j v := by
    have h := upper i v j ((nx i v j).mpr hj)
    rw [vx i v j hj] at h
    simpa only [sh, Finsupp.add_apply, er, Finsupp.mapRange_apply, add_assoc] using h
  have finite (i) : (Function.support (l i)).Finite := by
    let B := insert v₀ (E.support ∪ Finset.univ.biUnion fun j => (div (w i j)).support)
    apply (Finset.finite_toSet B).subset
    intro v hv
    by_contra h
    simp only [B, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finsupp.mem_support_iff] at h
    push Not at h
    obtain ⟨hv₀, he, hwv⟩ := h
    have r0 (j) : ram j v = 0 := by simp [ram, Ne.symm hv₀]
    obtain ⟨j,hj⟩ := hn i
    have h₁ := hi i j (by simp [hj]) v
    simp only [hwv, sh, Finsupp.add_apply, r0, er, Finsupp.mapRange_apply, he,
      Nat.cast_zero, add_zero] at h₁
    have h₂ := lower i v 0 (fun b hne => by
      rw [vx i v b ((nx i v b).mp hne), hwv, r0]; simp)
    rw [he] at h₂
    exact hv (show l i v = 0 by omega)
  let L := fun i => Finsupp.ofSupportFinite (l i) (finite i)
  have ev (i v) : L i v = l i v := by simp [L]
  refine ⟨L, fun i v => ?_, ?_⟩
  · rw [ev]
    exact ml i v
  intro h
  have hL (i j) (hj : w i j ≠ 0) (v) : L i v ≤ div (w i j) v + sh j v := by
    rw [ev]; exact hi i j hj v
  have seedle : ↑(t*d) * (a j₀ : ℤ) ≤ total (L seed) + e := by
    rw [← ter, ← tadd, ← tram]
    apply tmono
    intro v
    have h₀ := lower seed v (ram j₀ v) (fun j hj => by
      have hj' := (nx seed v j).mp hj
      rw [vx seed v j hj']
      have hje : j = j₀ := by by_contra he; simp [hs, he] at hj'
      subst j
      simp [hs,ho])
    rw [Finsupp.add_apply, ev]
    exact sub_le_iff_le_add.mp h₀
  have gap (j) (hj : j ≠ j₀) :
      ↑(t*d) - (2:ℤ) * e ≤ total (L seed) - total (sh j) := by
    have hj' : (a j : ℤ) + 1 ≤ a j₀ := by exact_mod_cast ha j hj
    have hp := mul_le_mul_of_nonneg_left hj' (show (0:ℤ) ≤ ↑(t*d) by positivity)
    rw [ts]
    rw [mul_add, mul_one] at hp
    omega
  have strict (j) (hj : j ≠ j₀) : total (sh j) < total (L seed) := by
    have := gap j hj
    omega
  have bound (j v) : sh j v ≤ sh j₀ v := by
    by_cases hj : j = j₀
    · subst j; exact le_rfl
    simp only [sh, Finsupp.add_apply, add_le_add_iff_right, ram, Finsupp.single_apply]
    split
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (ha j hj).le) (by positivity)
    · exact le_rfl
  obtain ⟨hfirst,hpole,hcount⟩ :=
    Conjectures.LanglandsBridges.Assembly.ShiftedFlagReuse K k S I div v₀ d ι
      m w seed j₀ L sh (sh j₀) hd htot hord hsub hz ho hw hn hs hL bound strict
  have b : (total (sh j₀) - total (L seed)).toNat ≤ 2 * e := by
    rw [ts]; omega
  refine ⟨?_, fun i => (hfirst i).2, fun i j => (hpole i j).trans (Nat.add_le_add_right b _), ?_⟩
  · intro i hne
    obtain ⟨j,hj,nj⟩ : ∃ j, j ≠ j₀ ∧ w i j ≠ 0 := by
      by_contra! hno
      obtain ⟨j,hj⟩ := hn i
      have je : j = j₀ := by by_contra h; simp [hno j h] at hj
      subst j
      apply hne
      apply hw
      funext k
      rw [hs]
      split
      · subst k; exact hj
      · exact hno _ (by assumption)
    have h₁ := tmono (L i) (div (w i j) + sh j) (fun v => by
      rw [Finsupp.add_apply]; exact hL i j nj v)
    rw [tadd, htot, zero_add] at h₁
    have := gap j hj
    omega
  · intro n
    refine ⟨(hcount n).1, (hcount n).2.trans (Nat.mul_le_mul_right _ ?_)⟩
    apply Nat.pow_le_pow_right (Fintype.card_pos)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _)
