import Erdos963RealAffine

/-! The dyadic propagation of the fourteen-point affine extraction bound.
The bound and argument are recorded in `affine_fourteen.md` at
plasma-ai/erdos, commit 5c555a89c6305fa110d3280c5e3561bfaff946da. -/

namespace Erdos963.OrderedAffine

/-- An affine extraction theorem established in the presence of both parities
holds for every set of the required size. Pure parity halves the diameter. -/
private theorem mixed_to_all {k L : ℕ} (hL : 1 ≤ L)
    (mixed : ∀ S : Finset ℤ, L < S.card →
      (∃ x ∈ S, x % 2 = 0) → (∃ x ∈ S, x % 2 = 1) → HasAffineTuple k S)
    (S : Finset ℤ) (hcard : L < S.card) : HasAffineTuple k S := by
  have bounded (w : ℕ) : ∀ (T : Finset ℤ) (a : ℤ), a ∈ T → L < T.card →
      (∀ x ∈ T, a ≤ x ∧ x ≤ a + w) → HasAffineTuple k T := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro T a ha ht bound
      by_cases hm : (∃ x ∈ T, x % 2 = 0) ∧ ∃ x ∈ T, x % 2 = 1
      · exact mixed T ht hm.1 hm.2
      have even_diff (x : ℤ) (hx : x ∈ T) : (x-a) % 2 = 0 := by
        by_contra h
        have cases : (x%2=0 ∧ a%2=1) ∨ (a%2=0 ∧ x%2=1) := by omega
        rcases cases with ⟨he,ho⟩ | ⟨he,ho⟩
        · exact hm ⟨⟨x,hx,he⟩,a,ha,ho⟩
        · exact hm ⟨⟨a,ha,he⟩,x,hx,ho⟩
      have hw : 0 < w := by
        by_contra! hn
        have sub : T ⊆ {a} := by
          intro x hx
          have hh := bound x hx
          simp only [Finset.mem_singleton]
          omega
        have hh := Finset.card_le_card sub
        simp only [Finset.card_singleton] at hh
        omega
      let half (x : ℤ) := (x-a)/2
      have recover (x : ℤ) (hx : x ∈ T) : a + 2*half x = x := by
        have hh := even_diff x hx
        dsimp [half]
        omega
      have hinj : Set.InjOn half (↑T : Set ℤ) := by
        intro x hx y hy heq
        have h₁ := recover x hx
        have h₂ := recover y hy
        omega
      have h0 : (0:ℤ) ∈ T.image half := Finset.mem_image.mpr ⟨a,ha,by simp [half]⟩
      have hsize : L < (T.image half).card := by rwa [Finset.card_image_of_injOn hinj]
      have hbound (t : ℤ) (ht : t ∈ T.image half) : 0 ≤ t ∧ t ≤ 0 + (w/2 : ℕ) := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        have hh := bound x hx
        dsimp [half]
        omega
      obtain ⟨v, hv, hdis⟩ := ih (w/2) (by omega) (T.image half) 0 h0 hsize hbound
      refine ⟨fun i => a + 2*v i, ?_, affine_rescale hdis a 2 (by decide)⟩
      intro i
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hv i)
      change a + 2*v i ∈ T
      rwa [← heq, recover x hx]
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne
  let b := S.max' hne
  apply bounded (b-a).toNat S a (S.min'_mem hne) hcard
  intro x hx
  have hl : a ≤ x := S.min'_le x hx
  have hu : x ≤ b := S.le_max' x hx
  exact ⟨hl, by omega⟩

/-- Doubling a valid size bound gains one affinely dissociated element. -/
theorem affine_double_threshold {k L : ℕ} (hL : 1 ≤ L)
    (prev : ∀ S : Finset ℤ, L < S.card → HasAffineTuple k S)
    (S : Finset ℤ) (hS : 2*L < S.card) : HasAffineTuple (k+1) S := by
  apply mixed_to_all (L := 2*L) (by omega) _ S hS
  intro T ht he ho
  obtain ⟨z₀, hz₀, h₀⟩ := he
  obtain ⟨z₁, hz₁, h₁⟩ := ho
  let E := T.filter (fun x => x%2=0)
  let O := T.filter (fun x => ¬ x%2=0)
  have card_eq : E.card + O.card = T.card := T.card_filter_add_card_filter_not _
  have grow (U : Finset ℤ) (sub : U ⊆ T) (large : L < U.card)
      (a z : ℤ) (hz : z ∈ T) (par : ∀ y ∈ U, (y-a)%2=0) (hop : (z-a)%2=1) :
      HasAffineTuple (k+1) T := by
    obtain ⟨v, hv, hdis⟩ := prev U large
    refine ⟨appendPoint v z, ?_, append_opposite_parity hdis a z (fun i => par _ (hv i)) hop⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.lastCases z v (Fin.last k) ∈ T
      rwa [Fin.lastCases_last]
    · simpa [appendPoint] using sub (hv j)
  by_cases big : L < E.card
  · apply grow E (Finset.filter_subset _ _) big 0 z₁ hz₁ _ (by omega)
    intro y hy
    simpa only [sub_zero] using (Finset.mem_filter.mp hy).2
  · apply grow O (Finset.filter_subset _ _) (by omega) 1 z₀ hz₀ _ (by omega)
    intro y hy
    have hh : ¬ y%2=0 := (Finset.mem_filter.mp hy).2
    omega

/-- Over the integers, `13 * 2^t + 1` elements force an affine `(6+t)`-tuple. -/
theorem integer_affine_growth (t : ℕ) : ∀ S : Finset ℤ,
    13 * 2^t < S.card → HasAffineTuple (6+t) S := by
  induction t with
  | zero =>
    intro S hs
    have hsize : 13 < S.card := by simpa using hs
    obtain ⟨B, hB, hb⟩ := Finset.exists_subset_card_eq (show 14 ≤ S.card by omega)
    obtain ⟨v, hmem, hdis⟩ := fourteen_integers_extract_six B hb
    exact ⟨v, fun i => hB (hmem i), hdis⟩
  | succ t ih =>
    intro S hs
    have nonzero : 0 < 13 * 2^t := by positivity
    apply affine_double_threshold (L := 13 * 2^t) (by omega) ih S
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hs

/-- Every real set above the dyadic threshold contains an actual affinely
dissociated subset of the claimed size. -/
theorem real_affine_growth (t : ℕ) (A : Finset ℝ) (hA : 13 * 2^t < A.card) :
    ∃ D ⊆ A, D.card = 6+t ∧ RealAffineSet D := by
  apply real_affine_extraction_of_integer (n := A.card) _ A rfl
  intro S hs
  exact actual_set_of_tuple (integer_affine_growth t S (by rwa [hs]))

theorem real_card_le_of_affine_dimension {d : ℕ} (hd : 5 ≤ d) (A : Finset ℝ)
    (hA : ∀ D ⊆ A, RealAffineSet D → D.card ≤ d) : A.card ≤ 13 * 2^(d-5) := by
  by_contra! h
  obtain ⟨D, hD, hcard, hdis⟩ := real_affine_growth (d-5) A h
  have hb := hA D hD hdis
  omega

#print axioms real_affine_growth
#print axioms real_card_le_of_affine_dimension

end Erdos963.OrderedAffine
