import Mathlib

/-!
# Partitions, collision cancellation, and Bonferroni truncation

Original formalization for the supplied Poisson–Dirichlet statements
(openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2).
Split at the block containing a fixed element. For a nontrivial fiber,
the full block cancels the sum of all blocks missing one other element.
Inactive elements receive their own distinct labels.
-/

namespace KTwo

open Finset

theorem splitSum {α : Type} [DecidableEq α] [Fintype α] (s : Finset α) (b : α)
    (hb : b ∈ s) (w : Finset α → ℤ) :
    (∑ P : Finpartition s, ∏ C ∈ P.parts, w C) =
      ∑ C ∈ s.powerset.filter (fun C => b ∈ C), w C *
        ∑ P : Finpartition (s \ C), ∏ D ∈ P.parts, w D := by
  have maps : ∀ P ∈ (univ : Finset (Finpartition s)),
      P.part b ∈ s.powerset.filter (fun C => b ∈ C) :=
    fun P _ => mem_filter.mpr ⟨mem_powerset.mpr (P.part_subset b), P.mem_part_self.mpr hb⟩
  rw [← sum_fiberwise_of_maps_to (g := fun P : Finpartition s => P.part b) maps]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨hCs, hbC⟩ := mem_filter.mp hC
  have hc : C ≠ ⊥ := (show C.Nonempty from ⟨b, hbC⟩).ne_empty
  have hu : (s \ C) ⊔ C = s := sdiff_union_of_subset (mem_powerset.mp hCs)
  let ins (Q : Finpartition (s \ C)) : Finpartition s := Q.extend hc sdiff_disjoint hu
  have hin (Q : Finpartition (s \ C)) : C ∉ Q.parts := by
    intro h
    exact (mem_sdiff.mp (Q.subset h hbC)).2 hbC
  rw [mul_sum]
  symm
  refine sum_bij (fun Q _ => ins Q) ?_ ?_ ?_ ?_
  · intro Q _
    exact mem_filter.mpr ⟨mem_univ _, (ins Q).part_eq_of_mem
      (show C ∈ insert C Q.parts from mem_insert_self ..) hbC⟩
  · intro Q _ R _ h
    have he : insert C Q.parts = insert C R.parts := congrArg Finpartition.parts h
    apply Finpartition.ext
    simpa only [erase_insert (hin Q), erase_insert (hin R)] using
      congrArg (fun z : Finset (Finset α) => z.erase C) he
  · intro P hP
    have ht : C ∈ P.parts := (mem_filter.mp hP).2 ▸ P.part_mem.mpr hb
    have hs : (P.parts.erase C).sup id = s \ C := by
      ext x
      simp only [mem_sup, mem_erase, id_eq, mem_sdiff]
      constructor
      · rintro ⟨D, ⟨hne, hD⟩, hx⟩
        exact ⟨P.subset hD hx, fun hc' => hne (P.eq_of_mem_parts hD ht hx hc')⟩
      · rintro ⟨hx, hn⟩
        obtain ⟨D, hD, hd⟩ := P.exists_mem hx
        exact ⟨D, ⟨fun e => hn (e ▸ hd), hD⟩, hd⟩
    refine ⟨P.ofSubset (erase_subset _ _) hs, mem_univ _, Finpartition.ext ?_⟩
    exact insert_erase ht
  · intro Q _
    exact (prod_insert (hin Q)).symm

end KTwo

namespace KTwo
open Finset
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β]

private def fac (m : ℕ) : ℤ := (-1 : ℤ) ^ (m - 1) * (Nat.factorial (m - 1) : ℤ)
private def wt (g : α → β) (C : Finset α) : ℤ :=
  if ∀ a ∈ C, ∀ b ∈ C, g a = g b then fac C.card else 0

open Classical in
private theorem foldPart (g : α → β) (s : Finset α) :
    (∑ P : Finpartition s, ∏ C ∈ P.parts, wt g C) = if Set.InjOn g ↑s then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · let _ : Unique (Finpartition (∅ : Finset α)) :=
        inferInstanceAs (Unique (Finpartition (⊥ : Finset α)))
      rw [Fintype.sum_unique, Finpartition.parts_eq_empty_iff.mpr (show (∅ : Finset α) = ⊥ from rfl)]
      simp
    let R := s.filter fun i => g i = g a
    have ar : a ∈ R := mem_filter.mpr ⟨ha,rfl⟩
    have rs : R ⊆ s := filter_subset _ _
    have same (x : α) (hx : x ∈ R) : g x = g a := (mem_filter.mp hx).2
    let F (C : Finset α) := wt g C * (if Set.InjOn g ↑(s \ C) then 1 else 0)
    let U := s.powerset.filter (a ∈ ·)
    rw [splitSum s a ha]
    trans ∑ C ∈ U, F C
    · refine sum_congr rfl fun C hC => ?_
      have hcs : s \ C ⊂ s := ⟨sdiff_subset,fun q =>
        (mem_sdiff.mp (q ha)).2 (mem_filter.mp hC).2⟩
      rw [ih _ hcs]
    let V := insert R ((R.erase a).image R.erase)
    have vu : V ⊆ U := by
      intro C hC
      rcases mem_insert.mp hC with rfl | hc
      · exact mem_filter.mpr ⟨mem_powerset.mpr rs,ar⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans rs),
        mem_erase.mpr ⟨(mem_erase.mp hx).1.symm,ar⟩⟩
    have z : ∑ C ∈ V, F C = ∑ C ∈ U, F C := by
      refine sum_subset vu fun C hC hV => ?_
      obtain ⟨hc,haC⟩ := mem_filter.mp hC
      by_cases eqc : ∀ x ∈ C, ∀ y ∈ C, g x = g y
      · have cr : C ⊆ R := fun x hx =>
          mem_filter.mpr ⟨mem_powerset.mp hc hx,eqc x hx a haC⟩
        by_cases hj : Set.InjOn g ↑(s \ C)
        · exfalso
          apply hV
          rcases (R \ C).eq_empty_or_nonempty with he|⟨x,hx⟩
          · exact mem_insert.mpr (.inl (Subset.antisymm cr (sdiff_eq_empty_iff_subset.mp he)))
          obtain ⟨hxr,hxc⟩ := mem_sdiff.mp hx
          refine mem_insert.mpr (.inr (mem_image.mpr ⟨x, mem_erase.mpr
            ⟨fun h => hxc (h.symm ▸ haC),hxr⟩, ?_⟩))
          ext y
          rw [mem_erase]
          exact ⟨fun ⟨yne,hr⟩ => by
            by_contra hy
            exact yne (hj (mem_sdiff.mpr ⟨rs hr,hy⟩) (mem_sdiff.mpr ⟨rs hxr,hxc⟩)
              ((same y hr).trans (same x hxr).symm)),
            fun hy => ⟨fun h => hxc (h ▸ hy), cr hy⟩⟩
        · simp only [F,ite_eq_right hj,mul_zero]
      · simp [F,wt,eqc]
    have sub (C : Finset α) (hc : C ⊆ R) : wt g C = fac C.card := by
      exact ite_eq_left (fun x hx y hy => (same x (hc hx)).trans (same y (hc hy)).symm)
    have hxj (x : α) (hx : x ∈ R) :
        Set.InjOn g ↑(s \ R.erase x) ↔ Set.InjOn g ↑(s \ R) := by
      constructor
      · exact fun h => h.mono (by intro y hy; exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_erase.mp h).2⟩)
      · intro h y hy t ht e
        obtain ⟨hys,hn⟩ := mem_sdiff.mp hy
        obtain ⟨hts,hm⟩ := mem_sdiff.mp ht
        by_cases ey : g y = g a
        · have yt : y = x := by
            by_contra hz
            exact hn (mem_erase.mpr ⟨hz, mem_filter.mpr ⟨hys,ey⟩⟩)
          have tx : t = x := by
            by_contra hz
            exact hm (mem_erase.mpr ⟨hz,mem_filter.mpr ⟨hts,e.symm.trans ey⟩⟩)
          exact yt.trans tx.symm
        · exact h (mem_sdiff.mpr ⟨hys,fun hy => ey (same _ hy)⟩)
            (mem_sdiff.mpr ⟨hts,fun ht => ey (e.trans (same _ ht))⟩) e
    have nm : R ∉ (R.erase a).image R.erase := by
      intro h
      obtain ⟨x,hx,ex⟩ := mem_image.mp h
      exact notMem_erase x R (ex.symm ▸ (mem_erase.mp hx).2)
    rw [← z, sum_insert nm, sum_image (R.erase_injOn.mono (erase_subset a R))]
    have sum_eq : (∑ x ∈ R.erase a, F (R.erase x)) =
        ∑ _x ∈ R.erase a, fac (R.card-1) * (if Set.InjOn g ↑(s \ R) then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := (mem_erase.mp hx).2
      simp only [F,sub _ (erase_subset _ _),card_erase_of_mem hx',hxj x hx']
    rw [sum_eq, sum_const, card_erase_of_mem ar, nsmul_eq_mul]
    unfold F
    rw [sub _ (Subset.refl _)]
    by_cases h : R.card ≤ 1
    · have e : R.card = 1 := le_antisymm h (card_pos.mpr ⟨_,ar⟩)
      have hj : Set.InjOn g ↑(s \ R) ↔ Set.InjOn g ↑s := by
        refine ⟨?_,fun hi => hi.mono sdiff_subset⟩
        intro hj x hx y hy eq
        by_cases he : g x = g a
        · exact card_le_one.mp h x (mem_filter.mpr ⟨hx,he⟩) y (mem_filter.mpr ⟨hy,eq.symm.trans he⟩)
        · exact hj (mem_sdiff.mpr ⟨hx,fun k => he (same _ k)⟩)
            (mem_sdiff.mpr ⟨hy,fun k => he (eq.trans (same _ k))⟩) eq
      simp only [hj]
      simp [e,fac]
    · have hi : ¬ Set.InjOn g ↑s := fun hi => h (card_le_one.mpr fun x hx y hy =>
        hi (rs hx) (rs hy) ((same _ hx).trans (same _ hy).symm))
      have e : R.card - 1 = (R.card-1-1)+1 := by omega
      have ff : fac R.card = - (↑(R.card - 1) : ℤ) * fac (R.card - 1) := by
        unfold fac
        conv => lhs; rw [e,Nat.factorial_succ,pow_succ,Nat.cast_mul]
        rw [← e]
        ring
      rw [ff, ite_eq_right hi]
      ring
end KTwo

namespace KTwo
open Finset
open Classical in
theorem distinct :
    (∀ (n : ℕ) (performed : Fin n → Bool) (f : Fin n → ℕ),
      (if (∀ a b : Fin n, performed a = true → performed b = true → f a = f b → a = b)
        then (1 : ℤ) else 0) =
        ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          (∏ C ∈ P.parts.filter (fun C => 2 ≤ C.card),
            (-1 : ℤ) ^ (C.card - 1) * (Nat.factorial (C.card - 1) : ℤ)) *
          (if (∀ C ∈ P.parts.filter (fun C => 2 ≤ C.card),
              ∀ a ∈ C, ∀ b ∈ C, performed a = true ∧ f a = f b)
            then (1 : ℤ) else 0)) := by
  intro n p f
  let g (a : Fin n) : ℕ ⊕ Fin n := if p a = true then .inl (f a) else .inr a
  have inj : (∀ a b, p a = true → p b = true → f a = f b → a = b) ↔
      Set.InjOn g ↑(univ : Finset (Fin n)) := by
    constructor
    · intro h a _ b _ e
      by_cases ha : p a = true <;> by_cases hb : p b = true <;> simp [g,ha,hb] at e
      · exact h a b ha hb e
      · exact e
    · exact fun hi a b ha hb eq => hi (mem_univ _) (mem_univ _) (by simp [g,ha,hb,eq])
  rw [if_congr inj rfl rfl, ← foldPart]
  refine sum_congr rfl fun P _ => ?_
  rw [← prod_subset (filter_subset (fun C => 2 ≤ C.card) P.parts)
    (f := wt g) (by
      intro C hc hn
      have h1 : C.card ≤ 1 := by
        simp only [mem_filter,hc,true_and] at hn
        omega
      have h : (∀ a ∈ C, ∀ b ∈ C, g a = g b) :=
        fun a ha b hb => congrArg _ (card_le_one.mp h1 _ ha _ hb)
      rw [wt, ite_eq_left h]
      simp [fac,Nat.sub_eq_zero_of_le h1])]
  unfold wt
  have equiv : (∀ C ∈ P.parts.filter (fun C => 2 ≤ C.card),
      ∀ a ∈ C, ∀ b ∈ C, g a = g b) ↔
      (∀ C ∈ P.parts.filter (fun C => 2 ≤ C.card),
      ∀ a ∈ C, ∀ b ∈ C, p a = true ∧ f a = f b) := by
    constructor
    · intro h C hc
      have active (a) (ha : a ∈ C) : p a = true := by
        by_contra hn
        have eq (b) (hb : b ∈ C) : a = b := by
          have k := h C hc a ha b hb
          by_cases hp : p b = true <;> simp [g,hn,hp] at k
          exact k
        have hl : C.card ≤ 1 := card_le_one.mpr fun x hx y hy => (eq x hx).symm.trans (eq y hy)
        have hr := (mem_filter.mp hc).2
        omega
      intro a ha b hb
      exact ⟨active a ha, by simpa [g,active a ha,active b hb] using h C hc a ha b hb⟩
    · intro h C hc a ha b hb
      obtain ⟨pa,e⟩ := h C hc a ha b hb
      simp [g,pa,(h C hc b hb a ha).1,e]
  by_cases valid : (∀ C ∈ P.parts.filter (fun C => 2 ≤ C.card),
      ∀ a ∈ C, ∀ b ∈ C, g a = g b)
  · rw [ite_eq_left (equiv.mp valid),mul_one]
    exact prod_congr rfl fun C hc => ite_eq_left (valid C hc)
  · rw [ite_eq_right (mt equiv.mpr valid),mul_zero]
    obtain ⟨C,hh⟩ := not_forall.mp valid
    obtain ⟨hc,hn⟩ := not_imp.mp hh
    exact prod_eq_zero hc (ite_eq_right hn)
end KTwo

namespace KTwo

theorem comb :
    ((∀ k a : ℕ,
        ((Nat.choose (k + a) a : ℚ) / (Nat.factorial (k + a) : ℚ) =
          1 / ((Nat.factorial k : ℚ) * (Nat.factorial a : ℚ))) ∧
        (((Nat.choose (k + a) a * Nat.factorial a : ℕ) : ℚ) / (Nat.factorial (k + a) : ℚ) =
          1 / (Nat.factorial k : ℚ))) ∧
      (∀ (n M : ℕ) (w : Fin (n + 1) → ℝ), (∀ k, 0 ≤ w k) →
        (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => M ≤ k.val), w k) ≤
          (2 : ℝ) ^ (-(M : ℤ)) * (∑ k : Fin (n + 1), (2 : ℝ) ^ (k.val : ℕ) * w k))) := by
  constructor
  · intro k a
    have hk : (0 : ℚ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
    have ha : (0 : ℚ) < Nat.factorial a := by exact_mod_cast Nat.factorial_pos a
    have hka : (0 : ℚ) < Nat.factorial (k + a) := by
      exact_mod_cast Nat.factorial_pos (k + a)
    have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ k + a by omega)
    rw [Nat.add_sub_cancel] at h
    constructor
    · rw [div_eq_div_iff hka.ne' (mul_pos hk ha).ne', one_mul,
        mul_comm (Nat.factorial k : ℚ), ← mul_assoc]
      exact_mod_cast h
    · rw [div_eq_div_iff hka.ne' hk.ne', one_mul]
      exact_mod_cast h
  · intro n M w hw
    rw [zpow_neg, zpow_natCast, le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2 ^ M),
      Finset.mul_sum]
    refine le_trans (b := ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => M ≤ k.val),
      (2 : ℝ) ^ k.val * w k) ?_ ?_
    · exact Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_filter.mp hk).2)
          (hw k)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k _ _ => mul_nonneg (by positivity) (hw k))

theorem tail :
    (∀ (P : Finset ℕ) (r : ℕ), (∀ p ∈ P, 1 ≤ p) →
      (∑ S ∈ P.powerset.filter (fun S => S.card ≤ r), (1 : ℝ) / (∏ p ∈ S, (p : ℝ))) ≤
        ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ))) := by
  intro P r _
  rw [Finset.prod_one_add]
  simp only [Finset.prod_div_distrib, Finset.prod_const_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun S _ _ => by positivity)

end KTwo

namespace KTwo
open Finset

private lemma mulDvd {P S : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hS : S ⊆ P)
    (m : ℕ) : (∏ p ∈ S, p) ∣ m ↔ ∀ p ∈ S, p ∣ m := by
  refine ⟨fun h p hp => (dvd_prod_of_mem _ hp).trans h, ?_⟩
  intro h
  by_cases hm : m = 0
  · rw [hm]
    exact dvd_zero _
  have hs : S ⊆ m.primeFactors :=
    fun p hp => Nat.mem_primeFactors.mpr ⟨hP p (hS hp), h p hp, hm⟩
  exact (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd m)

private lemma trunc (B : Finset ℕ) (r : ℕ) :
    |(if B = ∅ then (1:ℝ) else 0) -
        ∑ S ∈ B.powerset.filter (fun S => S.card ≤ r), (-1:ℝ)^S.card| ≤
      (B.card.choose (r+1) : ℝ) := by
  induction B using Finset.induction_on with
  | empty => simp [sum_filter]
  | @insert x s hx _ =>
    rw [ite_eq_right (insert_ne_empty _ _), zero_sub, abs_neg, sum_filter,
      sum_powerset_insert hx, ← sum_add_distrib]
    have e : (∑ S ∈ s.powerset,
        ((if S.card ≤ r then (-1:ℝ)^S.card else 0) +
        (if (insert x S).card ≤ r then (-1:ℝ)^(insert x S).card else 0))) =
        ∑ S ∈ s.powersetCard r, (-1:ℝ)^r := by
      rw [powersetCard_eq_filter, sum_filter]
      refine sum_congr rfl fun S hS => ?_
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hS) hx), pow_succ]
      rcases lt_trichotomy S.card r with h|h|h
      · rw [ite_eq_left h.le, ite_eq_left (show S.card+1 ≤ r by omega), ite_eq_right h.ne]
        ring
      · simp [h]
      · rw [ite_eq_right (not_le.mpr h), ite_eq_right (by omega), ite_eq_right h.ne']
        ring
    rw [e, sum_const, nsmul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, Nat.abs_cast, card_powersetCard, card_insert_of_notMem hx,
      Nat.choose_succ_succ]
    exact_mod_cast Nat.le_add_right _ _

private lemma tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    y^(k+1) + (k+1 : ℝ) * x * y^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ (x+y) (k+1)]
    push_cast
    have hh : 0 ≤ ((k:ℝ)+1)*x^2*y^k := by positivity
    rw [pow_succ y (k+1), pow_succ y k] at *
    linarith only [h,hh]

private lemma elem (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    (∑ S ∈ P.powersetCard k, ∏ p ∈ S, w p) ≤ (∑ p ∈ P, w p)^k / k.factorial := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [powersetCard_eq_filter, sum_filter]
  | @insert x P hx ih =>
    cases k with
    | zero => simp
    | succ k =>
      have eq : (∑ S ∈ (insert x P).powersetCard (k+1), ∏ p ∈ S, w p) =
          (∑ S ∈ P.powersetCard (k+1), ∏ p ∈ S, w p) +
          w x * (∑ S ∈ P.powersetCard k, ∏ p ∈ S, w p) := by
        rw [powersetCard_eq_filter, powersetCard_eq_filter, powersetCard_eq_filter,
          sum_filter, sum_filter, sum_filter, sum_powerset_insert hx, mul_sum]
        congr 1
        refine sum_congr rfl fun S hS => ?_
        have h := notMem_mono (mem_powerset.mp hS) hx
        simp only [card_insert_of_notMem h, prod_insert h, Nat.succ_inj, mul_ite, mul_zero]
      rw [eq, sum_insert hx]
      refine (add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left (ih k) (hw x))).trans ?_
      have h := tangent (w x) (∑ p ∈ P, w p) (hw x) (sum_nonneg fun i _ => hw i) k
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hp : 0 < (k.factorial:ℝ) := by positivity
      field_simp
      linarith only [h]

private lemma count (a b d : ℕ) (hd : 0 < d) :
    (((Icc a b).filter (fun m => d ∣ m)).card : ℝ) ≤ ((Icc a b).card : ℝ) / d + 1 := by
  let A := (Icc a b).filter (fun m => d ∣ m)
  let f := fun m : ℕ => (m-a)/d
  have gap {m n : ℕ} (hm : m ∈ A) (hn : n ∈ A) (he : f m = f n) : m ≤ n := by
    by_contra! h
    obtain ⟨hm1,hm2⟩ := mem_filter.mp hm
    obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hm2 hn2)
    have h1 := Nat.mod_add_div (m-a) d
    have h2 := Nat.mod_add_div (n-a) d
    have h3 := Nat.mod_lt (m-a) hd
    have h4 := (mem_Icc.mp hn1).1
    unfold f at he
    rw [he] at h1
    omega
  have hc : A.card ≤ (range ((Icc a b).card/d+1)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro m hm
      have := mem_Icc.mp (mem_filter.mp hm).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by rw [Nat.card_Icc]; omega)))
    · intro m hm n hn he
      exact le_antisymm (gap hm hn he) (gap hn hm he.symm)
  rw [card_range] at hc
  refine le_trans (by exact_mod_cast hc : (A.card : ℝ) ≤ (((Icc a b).card/d:ℕ):ℝ)+1) ?_
  exact add_le_add_left ((le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    (by exact_mod_cast Nat.div_mul_le_self (Icc a b).card d)) _

theorem err :
    (∀ (P : Finset ℕ) (a b r : ℕ), (∀ p ∈ P, Nat.Prime p) →
      let T : ℕ → ℝ := fun m =>
        ∑ S ∈ P.powerset.filter (fun S => S.card ≤ r ∧ (∏ p ∈ S, p) ∣ m), (-1 : ℝ) ^ S.card
      let SP : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      (∑ m ∈ Finset.Icc a b,
        |(if (∀ p ∈ P, ¬ p ∣ m) then (1 : ℝ) else 0) - T m|) ≤
        ((Finset.Icc a b).card : ℝ) * SP ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) +
          (Nat.choose P.card (r + 1) : ℝ))
    := by
  intro P a b r hp T SP
  let A := Icc a b
  let Q := P.powersetCard (r+1)
  let d := fun S : Finset ℕ => ∏ p ∈ S, p
  let hit := fun (m : ℕ) (S : Finset ℕ) => if d S ∣ m then (1 : ℝ) else 0
  have point (m : ℕ) :
      |(if (∀ p ∈ P, ¬ p ∣ m) then (1:ℝ) else 0) - T m| ≤ ∑ S ∈ Q, hit m S := by
    let B := P.filter fun p => p ∣ m
    have hB : (∀ p ∈ P, ¬ p ∣ m) ↔ B = ∅ := by
      simp [B, Finset.ext_iff]
    have hs (S : Finset ℕ) : S ⊆ B ↔ S ⊆ P ∧ d S ∣ m := by
      constructor
      · intro h
        have e : S ⊆ P := h.trans (filter_subset _ _)
        exact ⟨e, (mulDvd hp e m).mpr fun p h' => (mem_filter.mp (h h')).2⟩
      · rintro ⟨h,h'⟩ p e
        exact mem_filter.mpr ⟨h e, (mulDvd hp h m).mp h' p e⟩
    have hT : T m = ∑ S ∈ B.powerset.filter (fun S => S.card ≤ r), (-1:ℝ)^S.card := by
      unfold T
      refine sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_filter, mem_powerset, hs, d]
      tauto
    have hQ : (Q.filter fun S => d S ∣ m) = B.powersetCard (r+1) := by
      ext S
      simp only [Q,mem_filter,mem_powersetCard,hs]
      tauto
    simp only [hB, hT, hit, ← sum_filter, hQ, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
    exact trunc B r
  calc
    _ ≤ ∑ m ∈ A, ∑ S ∈ Q, hit m S := sum_le_sum fun m _ => point m
    _ ≤ ∑ S ∈ Q, ((A.card : ℝ) * (∏ p ∈ S, (1:ℝ) / p) + 1) := by
      rw [sum_comm]
      refine sum_le_sum fun S hS => ?_
      have hd : 0 < d S :=
        prod_pos fun p h => (hp p ((mem_powersetCard.mp hS).1 h)).pos
      simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, prod_div_distrib, prod_const_one]
      rw [mul_one_div, ← Nat.cast_prod]
      exact count a b (d S) hd
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, mul_div_assoc]
      unfold Q
      rw [card_powersetCard]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (elem P (fun p => (1:ℝ) / p) (fun _ => by positivity) (r+1)) (by positivity)) _

end KTwo

theorem Conjectures.Goldbach.RoughPartitionDistinctnessAndBonferroniRoughCount : (by
  classical
  exact
    (∀ (n : ℕ) (performed : Fin n → Bool) (f : Fin n → ℕ),
      (if (∀ a b : Fin n, performed a = true → performed b = true → f a = f b → a = b)
        then (1 : ℤ) else 0) =
        ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          (∏ C ∈ P.parts.filter (fun C => 2 ≤ C.card),
            (-1 : ℤ) ^ (C.card - 1) * (Nat.factorial (C.card - 1) : ℤ)) *
          (if (∀ C ∈ P.parts.filter (fun C => 2 ≤ C.card),
              ∀ a ∈ C, ∀ b ∈ C, performed a = true ∧ f a = f b)
            then (1 : ℤ) else 0)) ∧
    ((∀ k a : ℕ,
        ((Nat.choose (k + a) a : ℚ) / (Nat.factorial (k + a) : ℚ) =
          1 / ((Nat.factorial k : ℚ) * (Nat.factorial a : ℚ))) ∧
        (((Nat.choose (k + a) a * Nat.factorial a : ℕ) : ℚ) / (Nat.factorial (k + a) : ℚ) =
          1 / (Nat.factorial k : ℚ))) ∧
      (∀ (n M : ℕ) (w : Fin (n + 1) → ℝ), (∀ k, 0 ≤ w k) →
        (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => M ≤ k.val), w k) ≤
          (2 : ℝ) ^ (-(M : ℤ)) * (∑ k : Fin (n + 1), (2 : ℝ) ^ (k.val : ℕ) * w k))) ∧
    (∀ (P : Finset ℕ) (a b r : ℕ), (∀ p ∈ P, Nat.Prime p) →
      let T : ℕ → ℝ := fun m =>
        ∑ S ∈ P.powerset.filter (fun S => S.card ≤ r ∧ (∏ p ∈ S, p) ∣ m), (-1 : ℝ) ^ S.card
      let SP : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      (∑ m ∈ Finset.Icc a b,
        |(if (∀ p ∈ P, ¬ p ∣ m) then (1 : ℝ) else 0) - T m|) ≤
        ((Finset.Icc a b).card : ℝ) * SP ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) +
          (Nat.choose P.card (r + 1) : ℝ)) ∧
    (∀ (P : Finset ℕ) (r : ℕ), (∀ p ∈ P, 1 ≤ p) →
      (∑ S ∈ P.powerset.filter (fun S => S.card ≤ r), (1 : ℝ) / (∏ p ∈ S, (p : ℝ))) ≤
        ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)))) := by
  exact ⟨KTwo.distinct,KTwo.comb,KTwo.err,KTwo.tail⟩
