import Mathlib

-- Abstract packing argument from verified RidgePacking (PR 14490), generalized to drop an unused positivity assumption.

namespace FiniteIterationAux

private def it {α : Type} (F : α → α) (n : ℕ) (x : α) : α :=
  Nat.rec (motive := fun _ => α) x (fun _ y => F y) n

private theorem periodicInjective {α : Type} (F : α → α) (t : ℕ)
    (x y : α) (hx : ∃ a : ℕ, 0 < a ∧ it F a x = x)
    (hy : ∃ b : ℕ, 0 < b ∧ it F b y = y)
    (he : it F t x = it F t y) : x = y := by
  have hadd (a b : ℕ) (z : α) : it F (a+b) z = it F b (it F a z) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      change F (it F (a+b) z) = F (it F b (it F a z))
      rw [ih]
  have multiples (z : α) (a : ℕ) (h : it F a z = z) (k : ℕ) :
      it F (k*a) z = z := by
    induction k with
    | zero => simp [it]
    | succ k ih => rw [Nat.succ_mul, hadd, ih, h]
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  let m := (t+1)*a*b
  have hm₁ : t+1 ≤ (t+1)*a := Nat.le_mul_of_pos_right _ ha
  have hm₂ : (t+1)*a ≤ m := Nat.le_mul_of_pos_right _ hb
  have htm : t ≤ m := by omega
  have hrx : it F m x = x := by
    rw [show m = ((t+1)*b)*a by dsimp [m]; ring]
    exact multiples x a hxa _
  have hry : it F m y = y := multiples y b hyb _
  have h := congrArg (it F (m-t)) he
  rw [← hadd, ← hadd, Nat.add_sub_of_le htm, hrx, hry] at h
  exact h

private theorem finitePacking (F : ℕ → ℕ) (L : ℕ → ℕ → ℕ)
    (threshold : ℕ → ℝ) (q : ℝ)
    (H : ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → threshold Y ≤ (t:ℝ) →
      (((Finset.Ico u (u+Y)).image (fun z => (it F t z,L t z))).card : ℝ) ≤ U*(Y:ℝ)^q) :
    ∃ V : ℝ, 0 < V ∧ ∀ u Y : ℕ, 0 < Y → ∀ S : Finset ℕ,
      (∀ z ∈ S, u ≤ z ∧ z < u+Y ∧ ∃ A : ℕ, 0 < A ∧ it F A z = z) →
      (S.card:ℝ) ≤ V*(Y:ℝ)^q := by
  classical
  obtain ⟨U,hU,hH⟩ := H
  refine ⟨max U 1, by positivity, ?_⟩
  intro u Y hY S hS
  have hsub : S ⊆ Finset.Ico u (u+Y) := by
    intro z hz
    exact Finset.mem_Ico.mpr ⟨(hS z hz).1,(hS z hz).2.1⟩
  by_cases h1 : Y = 1
  · have hc : S.card ≤ 1 := by
      have h := Finset.card_le_card hsub
      rwa [Nat.card_Ico, Nat.add_sub_cancel_left, h1] at h
    have hc' : (S.card:ℝ) ≤ 1 := by exact_mod_cast hc
    simpa [h1] using hc'.trans (le_max_right U (1:ℝ))
  · let t := ⌈threshold Y⌉₊
    have ht : threshold Y ≤ (t:ℝ) := Nat.le_ceil _
    have he : (S.image (fun z => (it F t z,L t z))).card = S.card := by
      apply Finset.card_image_iff.mpr
      intro z hz z' hz' h
      exact periodicInjective F t z z' (hS z hz).2.2 (hS z' hz').2.2
        (congrArg Prod.fst h)
    have hc := Finset.card_le_card (Finset.image_subset_image (f := fun z => (it F t z,L t z)) hsub)
    rw [he] at hc
    calc
      (S.card:ℝ) ≤ _ := by exact_mod_cast hc
      _ ≤ U*(Y:ℝ)^q := hH u Y t (by omega) ht
      _ ≤ max U 1*(Y:ℝ)^q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

private theorem coverBound (F : ℕ → ℕ) (K : ℕ → ℕ → ℕ)
    (threshold : ℕ → ℝ) (q : ℝ)
    (H : ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → threshold Y ≤ (t:ℝ) →
      (((Finset.Ico u (u+Y)).image (fun z => (it F t z,K t z))).card : ℝ) ≤ U*(Y:ℝ)^q) :
    ∀ b : ℝ, b < 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x A : ℕ,
      (0 < x ∧ 0 < A ∧ it F A x = x ∧ ∀ j : ℕ, 0 < j → j < A → it F j x ≠ x) →
      N < K A x → ∀ I : Finset (ℕ × ℕ),
      (∑ z ∈ I, (z.2:ℝ)^q) ≤ (K A x:ℝ)^b →
      (((Finset.range A).filter (fun i => ∃ z ∈ I, z.1 ≤ it F i x ∧ it F i x < z.1+z.2)).card:ℝ)
        ≤ ε*(K A x:ℝ) := by
  classical
  obtain ⟨V,hV,hpack⟩ := finitePacking F K threshold q H
  have hadd (a c x : ℕ) : it F (a+c) x = it F c (it F a x) := by
    induction c with
    | zero => rfl
    | succ c ih =>
      change F (it F (a+c) x) = F (it F c (it F a x))
      rw [ih]
  intro b hb ε hε
  let M := (V/ε)^(1/(1-b))
  obtain ⟨N,hN⟩ := exists_nat_ge M
  refine ⟨N, ?_⟩
  intro x A hC hK I hI
  obtain ⟨hx,hA,hret,hminimal⟩ := hC
  have hKpos : 0 < (K A x:ℝ) := by exact_mod_cast (show 0 < K A x by omega)
  have hMK : M ≤ (K A x:ℝ) := hN.trans (by exact_mod_cast hK.le)
  have hVε : 0 < V/ε := div_pos hV hε
  have hbpos : 0 < 1-b := sub_pos.mpr hb
  have hsmall : V/ε ≤ (K A x:ℝ)^(1-b) := by
    calc
      V/ε = M^(1-b) := by
        dsimp [M]
        rw [← Real.rpow_mul hVε.le, div_mul_cancel₀ _ hbpos.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hVε.le _) hMK hbpos.le
  have hscale : V*(K A x:ℝ)^b ≤ ε*(K A x:ℝ) := by
    have h := (div_le_iff₀ hε).1 hsmall
    calc
      V*(K A x:ℝ)^b ≤ ((K A x:ℝ)^(1-b)*ε)*(K A x:ℝ)^b :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hKpos.le _)
      _ = ε*((K A x:ℝ)^(1-b)*(K A x:ℝ)^b) := by ring
      _ = _ := by rw [← Real.rpow_add hKpos, show 1-b+b=1 by ring, Real.rpow_one]
  have hperiod (i : ℕ) : it F A (it F i x) = it F i x := by
    rw [← hadd, Nat.add_comm i A, hadd, hret]
  have hno (i j : ℕ) (hi : i < j) (hj : j < A) (he : it F i x = it F j x) : False := by
    have hh := congrArg (it F (A-j)) he
    rw [← hadd, ← hadd, Nat.add_sub_of_le hj.le, hret] at hh
    exact hminimal (i+(A-j)) (by omega) (by omega) hh
  have hinj : Set.InjOn (fun i : ℕ => it F i x) (Finset.range A : Set ℕ) := by
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact hno i j h hj he
    · exact hno j i h hi he.symm
  let S (z : ℕ × ℕ) := (Finset.range A).filter (fun i => z.1 ≤ it F i x ∧ it F i x < z.1+z.2)
  have hbnd (z : ℕ × ℕ) : ((S z).card:ℝ) ≤ V*(z.2:ℝ)^q := by
    by_cases hz : 0 < z.2
    · let J := (S z).image (fun i => it F i x)
      have heq : J.card = (S z).card := by
        apply Finset.card_image_iff.mpr
        intro i hi j hj he
        exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1) he
      have hJ : ∀ a ∈ J, z.1 ≤ a ∧ a < z.1+z.2 ∧ ∃ n : ℕ, 0 < n ∧ it F n a = a := by
        intro a ha
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hir,hiL,hiR⟩ := Finset.mem_filter.mp hi
        exact ⟨hiL,hiR,A,hA,hperiod i⟩
      have h := hpack z.1 z.2 hz J hJ
      rwa [heq] at h
    · have hzero : z.2 = 0 := by omega
      have hsempty : S z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        omega
      rw [hsempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hV.le (Real.rpow_nonneg (by positivity) _)
  let P := (Finset.range A).filter (fun i => ∃ z ∈ I, z.1 ≤ it F i x ∧ it F i x < z.1+z.2)
  have hsub : P ⊆ I.biUnion S := by
    intro i hi
    obtain ⟨hir,z,hz,hzL,hzR⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨hir,hzL,hzR⟩⟩
  have hcard : P.card ≤ ∑ z ∈ I, (S z).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  change (P.card:ℝ) ≤ _
  calc
    _ ≤ ∑ z ∈ I, ((S z).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ z ∈ I, V*(z.2:ℝ)^q := Finset.sum_le_sum (fun z _ => hbnd z)
    _ = V*(∑ z ∈ I, (z.2:ℝ)^q) := by rw [Finset.mul_sum]
    _ ≤ V*(K A x:ℝ)^b := mul_le_mul_of_nonneg_left hI hV.le
    _ ≤ ε*(K A x:ℝ) := hscale

end FiniteIterationAux

theorem Conjectures.Collatz.RidgeCover : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let q : ℝ := 46583 / 50000; let H : Prop := ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → (241 / 20 : ℝ) * (Real.log (2 * (Y : ℝ)) / Real.log 2) ≤ (t : ℝ) → (((Finset.Ico u (u + Y)).image (fun z => (X t z, W t z))).card : ℝ) ≤ U * (Y : ℝ) ^ q; H → ∀ b : ℝ, b < 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x A : ℕ, C x A → N < W A x → ∀ I : Finset (ℕ × ℕ), (∑ z ∈ I, (z.2 : ℝ) ^ q) ≤ (W A x : ℝ) ^ b → (((Finset.range A).filter (fun i => ∃ z ∈ I, z.1 ≤ X i x ∧ X i x < z.1 + z.2)).card : ℝ) ≤ ε * (W A x : ℝ))) := by
  classical
  intro T X O W C q H hH
  exact FiniteIterationAux.coverBound T W (fun Y => (241/20 : ℝ)*(Real.log (2*(Y:ℝ))/Real.log 2)) q hH
