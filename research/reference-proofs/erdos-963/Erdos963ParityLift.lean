import Erdos963SixtyFour

/-! Transfer positive odd and lower-dimensional positive bounds to arbitrary real sets. -/

open scoped Classical BigOperators
open Erdos.Problem963 Erdos963SixtyFour

namespace Erdos963ParityLift

private theorem scaled {c : ℤ} (hc : c ≠ 0) (A : Finset ℤ) (k : ℕ) :
    HasSubset (A.image (c * ·)) k ↔ HasSubset A k := by
  have hi : Function.Injective (fun x : ℤ => c*x) := fun _ _ h => mul_left_cancel₀ hc h
  have hs (S T : Finset ℤ) :
      (∑ x ∈ S, c*x) = ∑ x ∈ T, c*x ↔ (∑ x ∈ S, id x) = ∑ x ∈ T, id x := by
    simpa only [Finset.mul_sum, id_eq] using
      (hi.eq_iff : c * (∑ x ∈ S, x) = c * (∑ x ∈ T, x) ↔ _)
  constructor
  · rintro ⟨B,hBA,hB,hd⟩
    obtain ⟨T,hTA,hT⟩ := Finset.subset_image_iff.mp hBA
    refine ⟨T,hTA,by simpa only [← hT,Finset.card_image_of_injective T hi] using hB,?_⟩
    simpa using addDissociated_image_of_subset_sum_reflection (c * ·) id hi
      Function.injective_id hs T (by simpa only [hT] using hd)
  · rintro ⟨B,hBA,hB,hd⟩
    refine ⟨B.image (c * ·),Finset.image_subset_image hBA,?_,?_⟩
    · simpa only [Finset.card_image_of_injective B hi] using hB
    · exact addDissociated_image_of_subset_sum_reflection id (c * ·) Function.injective_id
        hi (fun X Y => (hs X Y).symm) B (by simpa using hd)

/-- Adjoining any odd integer to dissociated even integers preserves dissociation. -/
theorem insert_odd {D : Finset ℤ} {y : ℤ} (hD : AddDissociated (D : Set ℤ))
    (he : ∀ x ∈ D, (2 : ℤ) ∣ x) (hy : ¬ (2 : ℤ) ∣ y) :
    AddDissociated (↑(insert y D) : Set ℤ) := by
  by_contra bad
  obtain ⟨T,U,hT,hU,hdis,hne,hsum⟩ := not_addDissociated_iff_exists_disjoint.mp bad
  have sub {V : Finset ℤ} (hv : (V : Set ℤ) ⊆ ↑(insert y D)) (h : y ∉ V) : V ⊆ D :=
    (Finset.subset_insert_iff_of_notMem h).mp hv
  have ev {V : Finset ℤ} (h : V ⊆ D) : (2 : ℤ) ∣ ∑ x ∈ V, x :=
    Finset.dvd_sum (fun x hx => he x (h hx))
  have excl {P Q : Finset ℤ} (hp : (P : Set ℤ) ⊆ ↑(insert y D)) (hq : Q ⊆ D)
      (hyP : y ∈ P) (hs : ∑ x ∈ P, x = ∑ x ∈ Q, x) : False := by
    have hpe : P.erase y ⊆ D := (Finset.subset_insert_iff_of_notMem (Finset.notMem_erase y P)).mp
      ((Finset.erase_subset y P).trans hp)
    have hsum' := Finset.sum_erase_add P id hyP
    obtain ⟨a,ha⟩ := ev hpe
    obtain ⟨b,hb⟩ := ev hq
    simp only [id_eq] at hsum'
    exact hy ⟨b-a,by omega⟩
  by_cases hyT : y ∈ T
  · exact excl hT (sub hU (Finset.disjoint_left.mp hdis hyT)) hyT hsum
  by_cases hyU : y ∈ U
  · exact excl hU (sub hT hyT) hyU hsum.symm
  exact hne (hD (sub hT hyT) (sub hU hyU) hsum)

private theorem mono {A B : Finset ℤ} {k : ℕ} (hAB : A ⊆ B) (h : HasSubset A k) :
    HasSubset B k := by
  obtain ⟨D,hd,hk,hD⟩ := h
  exact ⟨D,hd.trans hAB,hk,hD⟩

/-- A bound for positive sets at dimension k−1 and an odd bound at dimension k
give a bound on all positive integers. Division by two handles sets of only even integers. -/
theorem positive_bound {u v k : ℕ}
    (prev : ∀ A : Finset ℤ, (∀ x ∈ A, 0 < x) → u < A.card → HasSubset A k)
    (odd : ∀ A : Finset ℤ, (∀ x ∈ A, 0 < x ∧ ¬ (2 : ℤ) ∣ x) → v < A.card → HasSubset A (k+1))
    (A : Finset ℤ) (pos : ∀ x ∈ A, 0 < x) (big : u+v < A.card) : HasSubset A (k+1) := by
  suffices aux : ∀ m : ℕ, ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x ∧ x ≤ (m : ℤ)) →
      u+v < S.card → HasSubset S (k+1) by
    apply aux (A.sup Int.natAbs) A _ big
    intro x hx
    have hle := Finset.le_sup (f := Int.natAbs) hx
    exact ⟨pos x hx,by omega⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hS hn
    by_cases has : ∃ y ∈ S, ¬ (2 : ℤ) ∣ y
    · obtain ⟨y,hy,ho⟩ := has
      let E := S.filter (fun x => (2 : ℤ) ∣ x)
      let O := S.filter (fun x => ¬ (2 : ℤ) ∣ x)
      have cards : E.card+O.card = S.card := S.card_filter_add_card_filter_not _
      by_cases many : u < E.card
      · obtain ⟨D,hDE,hk,hd⟩ := prev E (fun x hx => (hS x (Finset.mem_filter.mp hx).1).1) many
        have evenD (x) (hx : x ∈ D) := (Finset.mem_filter.mp (hDE hx)).2
        have hnot : y ∉ D := fun hyD => ho (evenD y hyD)
        exact ⟨insert y D,Finset.insert_subset hy (hDE.trans (Finset.filter_subset _ _)),
          by simp [hnot,hk],insert_odd hd evenD ho⟩
      · apply mono (A := O) (Finset.filter_subset _ _)
        exact odd O (fun x hx => ⟨(hS x (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩)
          (by omega)
    · push Not at has
      let T := S.image (fun x => x/2)
      have heq : T.image (fun x : ℤ => 2*x) = S := by
        ext z
        constructor
        · intro hz
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
          simpa only [Int.mul_ediv_cancel' (has w hw)] using hw
        · intro hz
          exact Finset.mem_image.mpr ⟨z/2,Finset.mem_image.mpr ⟨z,hz,rfl⟩,
            Int.mul_ediv_cancel' (has z hz)⟩
      have card : T.card = S.card := by
        calc
          T.card = (T.image (fun x : ℤ => 2*x)).card :=
            (Finset.card_image_of_injective T
              (show Function.Injective (fun x : ℤ => 2*x) from mul_right_injective₀ (by decide))).symm
          _ = S.card := congrArg Finset.card heq
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      have hz' := hS z hz
      have hT := ih (m/2) (by omega) T (by
        intro x hx
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
        have h1 := hS w hw
        have h2 := has w hw
        omega) (by omega)
      rw [← heq]
      exact (scaled (by decide : (2 : ℤ) ≠ 0) T _).mpr hT

/-- Positive integer bounds double, with room for zero, on arbitrary real sets. -/
theorem real_of_positive {w k : ℕ}
    (pos : ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) → w < P.card → HasSubset P k)
    (A : Finset ℝ) (big : 2*w+1 < A.card) : HasSubset A k := by
  apply transfer_from_integer (n := A.card) ?_ A rfl
  intro S hS
  let T := S.erase 0
  let P := T.filter (0 < ·)
  let N := T.filter (fun x => ¬ 0 < x)
  have cards : P.card + N.card = T.card := T.card_filter_add_card_filter_not _
  have bound : S.card ≤ T.card+1 := by
    by_cases hz : (0 : ℤ) ∈ S
    · have h := Finset.card_erase_of_mem hz
      dsimp [T]
      omega
    · simp [T,Finset.erase_eq_of_notMem hz]
  by_cases enough : w < P.card
  · exact mono ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
      (pos P (fun _ hx => (Finset.mem_filter.mp hx).2) enough)
  · have hi : Function.Injective (fun x : ℤ => (-1)*x) := fun _ _ h => mul_left_cancel₀ (by decide : (-1 : ℤ) ≠ 0) h
    have ph := pos (N.image (fun x : ℤ => (-1)*x)) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hxT,hle⟩ := Finset.mem_filter.mp hx
      have hne := (Finset.mem_erase.mp hxT).1
      omega) (by rw [Finset.card_image_of_injective _ hi]; omega)
    exact mono ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
      ((scaled (by decide : (-1 : ℤ) ≠ 0) N k).mp ph)

/-- Combine a lower-dimensional positive bound and a bound on odd positive integers. -/
theorem real_bound {u v k : ℕ}
    (prev : ∀ A : Finset ℤ, (∀ x ∈ A, 0 < x) → u < A.card → HasSubset A k)
    (odd : ∀ A : Finset ℤ, (∀ x ∈ A, 0 < x ∧ ¬ (2 : ℤ) ∣ x) → v < A.card → HasSubset A (k+1))
    (A : Finset ℝ) (h : 2*(u+v)+1 < A.card) : HasSubset A (k+1) :=
  real_of_positive (positive_bound prev odd) A h

/-- The concrete six-element layer uses the fourteen-point positive bound and
the sixteen-point positive odd bound. -/
theorem six_of_seventeen
    (five : ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) → 14 < P.card → HasSubset P 5)
    (six : ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ ¬ (2 : ℤ) ∣ x) → 16 < O.card → HasSubset O 6)
    (A : Finset ℝ) (h : 62 ≤ A.card) : HasSubset A 6 :=
  real_bound five six A (by omega)

/-- A dimension-six odd-set bound joins the same two inputs without redoing
the positive and real-set reductions. -/
theorem seven_of_odd {v : ℕ}
    (five : ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) → 14 < P.card → HasSubset P 5)
    (six : ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ ¬ (2 : ℤ) ∣ x) → 16 < O.card → HasSubset O 6)
    (seven : ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ ¬ (2 : ℤ) ∣ x) → v < O.card → HasSubset O 7)
    (A : Finset ℝ) (h : 62+2*v ≤ A.card) : HasSubset A 7 :=
  real_bound (positive_bound five six) seven A (by omega)

#print axioms insert_odd
#print axioms positive_bound
#print axioms real_of_positive
#print axioms real_bound
#print axioms six_of_seventeen
#print axioms seven_of_odd

end Erdos963ParityLift
