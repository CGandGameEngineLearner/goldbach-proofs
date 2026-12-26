import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreBF

/-! Affine transport and normalization by a common divisor of all differences. -/

namespace SevenOdd

open Finset

variable {S R : ZS} {a m x p k : ℤ}

theorem affine_injective (a : ℤ) (hm : m ≠ 0) :
    Function.Injective (fun z : ℤ => a + m*z) :=
  fun _ _ h => mul_left_cancel₀ hm (add_left_cancel h)

theorem card_affine (hm : m ≠ 0) : (affine a m S).card = S.card :=
  card_image_of_injective _ (affine_injective a hm)

theorem sum_affine (hm : m ≠ 0) :
    (affine a m S).sum id = (S.card : ℤ)*a + m*S.sum id := by
  rw [affine, sum_image (affine_injective a hm).injOn]
  simp only [id_eq, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]

theorem affine_mono (h : R ⊆ S) : affine a m R ⊆ affine a m S :=
  image_mono _ h

theorem subset_affine_iff :
    R ⊆ affine a m S ↔ ∃ P ⊆ S, affine a m P = R :=
  subset_image_iff

theorem mem_affine_iff (hm : m ≠ 0) : a + m*x ∈ affine a m S ↔ x ∈ S := by
  refine ⟨?_, mem_affine_of_mem a m⟩
  intro hx
  obtain ⟨z, hz, he⟩ := mem_affine.mp hx
  exact affine_injective a hm he ▸ hz

theorem affine_residue (a m : ℤ) (S : ZS) : residue (affine a m S) a m := by
  intro y hy
  obtain ⟨z, _, rfl⟩ := mem_affine.mp hy
  simp

theorem residue.exists_affine (h : residue S a m) :
    ∃ R : ZS, S = affine a m R := by
  refine ⟨S.image (fun x => (x-a)/m), ?_⟩
  rw [affine, image_image]
  refine image_id.symm.trans (image_congr ?_)
  intro z hz
  simp only [id_eq, Function.comp_apply, Int.mul_ediv_cancel' (h _ hz)]
  ring

theorem OneClass.residue_of_mem (h : OneClass S m) (ha : a ∈ S) : residue S a m :=
  fun z hz => h z hz a ha

theorem residue.affine (h : residue S p k) (a m : ℤ) :
    residue (SevenOdd.affine a m S) (a+m*p) (k*m) := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_affine.mp hy
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_comm m]
  exact mul_dvd_mul (h _ hz) (dvd_refl _)

theorem OneClass.affine (h : OneClass S k) (a m : ℤ) :
    OneClass (SevenOdd.affine a m S) (k*m) := by
  intro y hy z hz
  obtain ⟨u, hu, rfl⟩ := mem_affine.mp hy
  obtain ⟨v, hv, rfl⟩ := mem_affine.mp hz
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_comm m]
  exact mul_dvd_mul (h _ hu _ hv) (dvd_refl _)

/-- Balanced relations survive translations as well as nonzero scalings. -/
theorem affine_BF (hm : m ≠ 0) : BF (affine a m S) ↔ BF S := by
  constructor
  · intro h A ha B hb hc he
    have hAB : affine a m A = affine a m B := by
      apply h _ (affine_mono ha) _ (affine_mono hb)
      · rw [card_affine hm, card_affine hm, hc]
      · rw [sum_affine hm, sum_affine hm, hc, he]
    exact (image_eq_image_iff_of_injOn (affine_injective a hm).injOn ha hb).mp hAB
  · intro h A ha B hb hc he
    obtain ⟨P, hp, rfl⟩ := subset_affine_iff.mp ha
    obtain ⟨Q, hq, rfl⟩ := subset_affine_iff.mp hb
    rw [card_affine hm, card_affine hm] at hc
    rw [sum_affine hm, sum_affine hm, hc] at he
    exact congrArg (affine a m) (h P hp Q hq hc (mul_left_cancel₀ hm (add_left_cancel he)))

theorem affine_sums (hm : m ≠ 0) (n : ℕ) :
    sums n (affine a m S) = affine ((n : ℤ)*a) m (sums n S) := by
  ext y
  rw [mem_sums, mem_affine]
  constructor
  · rintro ⟨P, hp, hc, he⟩
    obtain ⟨Q, hq, rfl⟩ := subset_affine_iff.mp hp
    rw [card_affine hm] at hc
    rw [sum_affine hm, hc] at he
    exact ⟨_, mem_sums.mpr ⟨Q, hq, hc, rfl⟩, he⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨Q, hq, hc, rfl⟩ := mem_sums.mp hz
    exact ⟨_, affine_mono hq, (card_affine hm).trans hc, by rw [sum_affine hm, hc]⟩

theorem affine_minusTwice (hm : m ≠ 0) (n : ℕ) :
    minusTwice n (affine a m S) =
      affine (((n : ℤ)-2)*a) m (minusTwice n S) := by
  ext y
  rw [mem_minusTwice, mem_affine]
  constructor
  · rintro ⟨P, hp, hc, z, hz, rfl⟩
    obtain ⟨Q, hq, rfl⟩ := subset_affine_iff.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_affine.mp hz
    rw [card_affine hm] at hc
    refine ⟨_, mem_minusTwice.mpr ⟨Q, hq, hc, x, hx, rfl⟩, ?_⟩
    rw [sum_affine hm, hc]
    ring
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨Q, hq, hc, x, hx, rfl⟩ := mem_minusTwice.mp hz
    refine ⟨_, affine_mono hq, (card_affine hm).trans hc,
      _, mem_affine_of_mem a m hx, ?_⟩
    rw [sum_affine hm, hc]
    ring

theorem affine_W (hm : m ≠ 0) : W (affine a m S) = affine (2*a) m (W S) := by
  rw [W, W, affine_sums hm, affine_minusTwice hm]
  norm_num [affine, image_union]

theorem affine_T (hm : m ≠ 0) : T (affine a m S) = affine (3*a) m (T S) := by
  rw [T, T, affine_sums hm, affine_minusTwice hm]
  norm_num [affine, image_union]

theorem affine_V (hm : m ≠ 0) : V (affine a m S) = affine (4*a) m (V S) := by
  simpa only [V, Nat.cast_ofNat] using (affine_sums (a := a) (S := S) hm 4)

/-- Split a set already known to contain both parities. -/
theorem parity_partition (S : ZS) (h : ¬ OneClass S 2) :
    ∃ U E : ZS, ∃ p : ℤ, S = U ∪ E ∧ E.card ≤ U.card ∧ 0 < E.card ∧
      residue U p 2 ∧ residue E (p+1) 2 := by
  let A := S.filter (fun x => 2 ∣ x)
  let B := S.filter (fun x => ¬ 2 ∣ x)
  have hu : S = A ∪ B := by
    ext y
    simp only [A, B, mem_union, mem_filter]
    tauto
  have ha : residue A 0 2 := by
    intro x hx
    simpa only [sub_zero] using (mem_filter.mp hx).2
  have hb : residue B 1 2 := by
    intro x hx
    have := (mem_filter.mp hx).2
    omega
  have hA : A.Nonempty := by
    by_contra! he
    have heq : S = B := by rw [hu, he, empty_union]
    exact h (heq.symm ▸ hb.oneClass)
  have hB : B.Nonempty := by
    by_contra! he
    have heq : S = A := by rw [hu, he, union_empty]
    exact h (heq.symm ▸ ha.oneClass)
  rcases le_total B.card A.card with hab | hba
  · exact ⟨A, B, 0, hu, hab, card_pos.mpr hB, ha, hb⟩
  · refine ⟨B, A, 1, hu.trans (union_comm _ _), hba, card_pos.mpr hA, hb, ?_⟩
    intro x hx
    have := ha x hx
    omega

/-- A split with a specified modulus, when that modulus cannot be doubled. -/
theorem split_of_oneClass (hm : 0 < m) (hc : OneClass S m)
    (hn : ¬ OneClass S (2*m)) : ∃ s : Split S, s.m = m := by
  obtain ⟨x, hx⟩ : S.Nonempty := by
    by_contra! he
    simp [he, OneClass] at hn
  obtain ⟨R, hr⟩ := (hc.residue_of_mem hx).exists_affine
  have h : ¬ OneClass R 2 := by
    intro h'
    exact hn (hr.symm ▸ h'.affine x m)
  obtain ⟨U, E, p, hu, hle, hpos, hl, hr'⟩ := parity_partition R h
  exact ⟨⟨x, m, U, E, p, hm, hr.trans (congrArg (affine x m) hu), hle, hpos, hl, hr'⟩, rfl⟩

/-- The gcd of centered differences is positive and admits no further doubling. -/
theorem split_exists (S : ZS) (h : 2 ≤ S.card) :
    ∃ s : Split S, ∀ k : ℤ, OneClass S k → k ∣ s.m := by
  obtain ⟨b, hb, a, ha, hne⟩ := one_lt_card.mp h
  let m := S.gcd (fun x => x-a)
  have hne' : m ≠ 0 := gcd_ne_zero_iff.mpr ⟨b, hb, sub_ne_zero.mpr hne⟩
  have hm : 0 < m := lt_of_le_of_ne
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) hne'.symm
  have hr : residue S a m := fun _ hx => gcd_dvd (f := fun x => x-a) hx
  have hmax (k : ℤ) (hk : OneClass S k) : k ∣ m :=
    dvd_gcd (fun x hx => hk x hx a ha)
  have hn : ¬ OneClass S (2*m) := by
    intro hd
    have := Int.le_of_dvd hm (hmax _ hd)
    omega
  obtain ⟨s, hs⟩ := split_of_oneClass hm hr.oneClass hn
  exact ⟨s, fun k hk => hs.symm ▸ hmax k hk⟩

namespace Split

variable (s : Split S)

theorem disjoint : Disjoint s.U s.E :=
  s.left.disjoint s.right (by omega)

theorem card : S.card = s.U.card + s.E.card := by
  calc
    S.card = (affine s.a s.m (s.U ∪ s.E)).card := congrArg Finset.card s.eq
    _ = (s.U ∪ s.E).card := card_affine s.pos.ne'
    _ = s.U.card + s.E.card := card_union_of_disjoint s.disjoint

theorem U_nonempty : s.U.Nonempty :=
  card_pos.mp (s.small.trans_le s.large)

theorem E_nonempty : s.E.Nonempty :=
  card_pos.mp s.small

theorem U_subset : affine s.a s.m s.U ⊆ S :=
  (affine_mono subset_union_left).trans s.eq.symm.subset

theorem E_subset : affine s.a s.m s.E ⊆ S :=
  (affine_mono subset_union_right).trans s.eq.symm.subset

theorem residue : SevenOdd.residue S s.a s.m := by
  have h := affine_residue s.a s.m (s.U ∪ s.E)
  exact h.mono s.eq.subset

theorem oneClass : OneClass S s.m := s.residue.oneClass

theorem not_oneClass : ¬ OneClass S (2*s.m) := by
  intro h
  obtain ⟨u, hu⟩ := s.U_nonempty
  obtain ⟨v, hv⟩ := s.E_nonempty
  have hd := h _ (s.U_subset (mem_affine_of_mem _ _ hu))
    _ (s.E_subset (mem_affine_of_mem _ _ hv))
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_comm s.m,
    mul_dvd_mul_iff_right s.pos.ne'] at hd
  have hl := s.left _ hu
  have hr := s.right _ hv
  omega

end Split

end SevenOdd
