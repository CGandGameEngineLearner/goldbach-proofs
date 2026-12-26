import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.HallTable

/-! Control indices. See Deng and Yu, arXiv:2612.08507, Section 4, Step 3.
We leave one auxiliary row free, translate both permutations to vanish
there, and then take integer representatives on the remaining rows.
-/

namespace WAM

variable {Y : Type} [Fintype Y] [DecidableEq Y]

lemma Hall.val_bijOn (v : Y → ZMod (Fintype.card Y + 1))
    (hi : Function.Injective v) (hn : ∀ y, v y ≠ 0) :
    Set.BijOn (fun y => (v y).val) Set.univ (Set.Icc 1 (Fintype.card Y)) := by
  have hI := (ZMod.val_injective (Fintype.card Y + 1)).comp hi
  have hR (y : Y) : (v y).val ∈ Finset.Icc 1 (Fintype.card Y) := by
    have hpos : (v y).val ≠ 0 := fun h => hn y ((ZMod.val_eq_zero _).mp h)
    have hlt := ZMod.val_lt (v y)
    rw [Finset.mem_Icc]
    omega
  have he : Finset.univ.image (ZMod.val ∘ v) = Finset.Icc 1 (Fintype.card Y) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn
      exact hR y
    · simp [Finset.card_image_of_injective _ hI, Nat.card_Icc]
  refine ⟨fun y _ => Finset.mem_Icc.mp (hR y), Set.injOn_univ.mpr hI, ?_⟩
  intro n hn
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (he.symm ▸ Finset.mem_Icc.mpr hn :
    n ∈ Finset.univ.image (ZMod.val ∘ v))
  exact ⟨y, Set.mem_univ _, rfl⟩

theorem Hall.match_residues (a : Y → ℤ) :
    ∃ i j : Y → ℕ, Set.BijOn i Set.univ (Set.Icc 1 (Fintype.card Y)) ∧
      Set.BijOn j Set.univ (Set.Icc 1 (Fintype.card Y)) ∧
      ∃ η : ZMod (Fintype.card Y + 1), ∀ y, (a y : ZMod (Fintype.card Y + 1)) +
        (i y : ZMod (Fintype.card Y + 1)) + (j y : ZMod (Fintype.card Y + 1)) - 1 = η := by
  let n := Fintype.card Y + 1
  letI : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let d : Option Y → ZMod n := fun y => y.elim 0 (fun i => -(a i : ZMod n))
  let E : Option Y ≃ ZMod n := Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_option])
  obtain ⟨A, C, h⟩ := Hall.all_but_one d E none
  let u := fun y : Y => C (some y) - C none
  let v := fun y : Y => A none - A (some y)
  have hu : Function.Injective u := fun _ _ he => Option.some.inj
    (C.injective (sub_left_inj.mp he))
  have hv : Function.Injective v := fun _ _ he => Option.some.inj
    (A.injective (sub_right_inj.mp he))
  have hnu (y : Y) : u y ≠ 0 := fun he => Option.some_ne_none y
    (C.injective (sub_eq_zero.mp he))
  have hnv (y : Y) : v y ≠ 0 := fun he => Option.some_ne_none y
    (A.injective (sub_eq_zero.mp he)).symm
  refine ⟨fun y => (u y).val, fun y => (v y).val, Hall.val_bijOn u hu hnu,
    Hall.val_bijOn v hv hnv, A none - C none - 1, fun y => ?_⟩
  have hy : A (some y) + -(a y : ZMod n) = C (some y) := h (some y) (by simp)
  change (a y : ZMod n) + ((u y).val : ZMod n) + ((v y).val : ZMod n) - 1 = _
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  unfold u v
  rw [← hy]
  abel

theorem match_indices (a : Y → ℤ) :
    ∃ i j : Y → ℕ, Set.BijOn i Set.univ (Set.Icc 1 (Fintype.card Y)) ∧
      Set.BijOn j Set.univ (Set.Icc 1 (Fintype.card Y)) ∧
      ∀ k : Y → ℕ, Set.BijOn k Set.univ (Set.Icc 1 (Fintype.card Y)) →
        Function.Injective (fun y => a y + (i y : ℤ) + (j y : ℤ) - 1 + (k y : ℤ)) := by
  obtain ⟨i, j, hi, hj, η, hη⟩ := Hall.match_residues a
  refine ⟨i, j, hi, hj, fun k hk y z he => ?_⟩
  have h := congrArg (fun t : ℤ => (t : ZMod (Fintype.card Y + 1))) he
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_sub, Int.cast_one, hη] at h
  have heq := congrArg ZMod.val (add_left_cancel h)
  have hlt (x : Y) : k x < Fintype.card Y + 1 := Nat.lt_succ_of_le (hk.1 (Set.mem_univ x)).2
  rw [ZMod.val_natCast_of_lt (hlt y), ZMod.val_natCast_of_lt (hlt z)] at heq
  exact hk.2.1 (Set.mem_univ y) (Set.mem_univ z) heq

end WAM
