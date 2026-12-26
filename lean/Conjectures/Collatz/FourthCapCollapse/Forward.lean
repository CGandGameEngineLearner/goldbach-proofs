import Conjectures.Collatz.FourthCapCollapse.Base

open Finset
open scoped Classical
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch

namespace CapCollapse

/-- The two coefficients giving the value after n steps as an affine
function of the high bits, with the low bits held fixed. -/
private def mark (n x : ℕ) : ℕ × ℕ := (K n x, U n (x % 2^n))

private lemma mark_range {M : ℕ}
    (hb : ∀ x p : ℕ, 0 < x → 0 < p → U p x = x → x ≤ M)
    {n r x : ℕ} (hx : x ∈ sel r n) :
    mark n x ∈ range (Nat.log 3 (4*M) + 1) ×ˢ range (3^(Nat.log 3 (4*M))) := by
  have hh : H r ≤ M := by
    apply Finset.sup_le
    intro b h
    obtain ⟨hbpos, p, hp, _, he⟩ := pb.mp (mem_filter.mp h).2
    exact hb b p hbpos hp he
  have hk : K n x ≤ Nat.log 3 (4*M) := by
    have hsub : words n x ⊆ words (2*n) x :=
      filter_subset_filter _ (range_mono (by omega : n ≤ 2*n))
    exact (card_le_card hsub).trans ((wordLimits hx).2.trans
      (Nat.log_mono_right (Nat.mul_le_mul_left 4 hh)))
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk), mem_range.mpr ?_⟩
  change U n (x % 2^n) < 3 ^ Nat.log 3 (4*M)
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 3) hk)
  have hf : x % 2^n ∈ FourthLift.front n (K n x) (U n (x % 2^n)) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
      (FourthLift.divide_shift n x).1.symm, rfl⟩
  obtain ⟨hi, he, hu⟩ := FourthLift.prefix_shift hf
  change (words n (x % 2^n + 2^n)).card = K n x at he
  change U n (x % 2^n + 2^n) = U n (x % 2^n) + 3 ^ K n x at hu
  rcases wordBand (show x % 2^n + 2^n ∈ I n from hi) with ⟨_,h⟩ | ⟨_,_,h,_⟩
  · have : 0 < 3 ^ K n x := by positivity
    omega
  · rw [he, hu] at h
    omega

private lemma block_iff (n x : ℕ) : x ∈ I (2*n) ↔ x / 2^n ∈ I n := by
  have hp : 0 < 2^n := by positivity
  simp only [I, mem_Ico, Nat.le_div_iff_mul_le hp, Nat.div_lt_iff_lt_mul hp, ← pow_add]
  rw [show 2*n = n+n by omega, show n+n+1 = n+1+n by omega]

/-- Replace the low bits of y by those of x. Equal marks preserve U n y,
so the second half of the trajectory and the terminal test are unchanged. -/
private lemma splice {n x y r : ℕ} (hy : y ∈ sel r n) (hxy : mark n x = mark n y) :
    ∃ z ∈ sel r n, Mix n x y z := by
  let z := x % 2^n + 2^n * (y / 2^n)
  have hp : 0 < 2^n := by positivity
  have hdiv : z / 2^n = y / 2^n := by
    dsimp only [z]
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp),
      zero_add]
  obtain ⟨hk,hu⟩ := Prod.mk.inj hxy
  have hz : U n z = U n y := by
    have h0 : U n z = U n (x % 2^n) + 3 ^ K n (x % 2^n) * (y / 2^n) :=
      (FourthLift.shift n (x % 2^n) (y / 2^n)).2
    have hxk : K n x = K n (x % 2^n) := (FourthLift.divide_shift n x).1
    have hyk : K n y = K n (y % 2^n) := (FourthLift.divide_shift n y).1
    rw [h0, ← hxk, hk, hyk, hu]
    exact (FourthLift.divide_shift n y).2.symm
  obtain ⟨hI, hY⟩ := mem_filter.mp hy
  refine ⟨z, mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [block_iff, hdiv]
    exact (block_iff n y).mp hI
  · rw [two_mul, U_add, hz, ← U_add, ← two_mul]
    exact hY
  · have shift (u v : ℕ) : words n (u + 2^n*v) = words n u :=
      (Conjectures.Collatz.ReturnShift n u v).1
    have hw : words n z = words n x := by
      have he := shift (x % 2^n) (x / 2^n)
      rw [Nat.mod_add_div] at he
      exact (shift _ _).trans he.symm
    intro j hj
    have h : j ∈ words n z ↔ j ∈ words n x := by rw [hw]
    simp only [words, mem_filter, mem_range, hj, true_and] at h
    omega
  · intro j _
    rw [U_add, U_add n j y, hz]

private lemma dense_pairs (n r : ℕ) (T : Finset (ℕ × ℕ)) (ht : T.Nonempty)
    (hmap : ∀ x ∈ sel r n, mark n x ∈ T) :
    ((T.card : ℝ)⁻¹)^2 * ((sel r n).card : ℝ)^2 ≤ (E n (sel r n) : ℝ) := by
  have hpos : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ht
  have hdiv : T.card • (((sel r n).card : ℝ) / T.card) ≤ ((sel r n).card : ℝ) := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  obtain ⟨u, _, hu⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap ht hdiv
  let F := (sel r n).filter fun x => mark n x = u
  have hcard : F.card * F.card ≤ E n (sel r n) := by
    rw [← card_product]
    apply card_le_card
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨hxs, hxu⟩ := mem_filter.mp hx
    obtain ⟨hys, hyu⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hxs, hys⟩, splice hys (hxu.trans hyu.symm),
      splice hxs (hyu.trans hxu.symm)⟩
  rw [← mul_pow, ← div_eq_inv_mul]
  refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
  rw [pow_two]
  exact_mod_cast hcard

theorem forward (hb : Bounded) :
    ∃ c : ℝ, 0 < c ∧ ∀ r N : ℕ, 1 ≤ r → ∃ n : ℕ, N ≤ n ∧
      c * ((sel r n).card : ℝ)^2 ≤ (E n (sel r n) : ℝ) := by
  obtain ⟨M,hM⟩ := hb
  let T := range (Nat.log 3 (4*M) + 1) ×ˢ range (3^(Nat.log 3 (4*M)))
  have ht : T.Nonempty :=
    ⟨(0,0), mem_product.mpr ⟨mem_range.mpr (Nat.succ_pos _), mem_range.mpr (by positivity)⟩⟩
  have hpos : 0 < T.card := card_pos.mpr ht
  refine ⟨((T.card : ℝ)⁻¹)^2, by positivity, ?_⟩
  intro r N _
  exact ⟨N, le_rfl, dense_pairs N r T ht fun _ hx => mark_range hM hx⟩

end CapCollapse
