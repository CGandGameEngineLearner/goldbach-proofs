import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CorePure
import Conjectures.Erdos.DissociatedSevenOdds.ChooseLarge

/-! The last mixed case. Use one modulus for three classes. Varying the
outsider through five distinct entries forces a common total on weak fours
which miss a given W-target. -/

namespace SevenOdd

open Finset
open scoped Pointwise

variable {A C D R U E Q : ZS} {p x z a c d m w h g : ℤ}

namespace Last

/-- If a W-target is missed, every outsider is accounted for by one of
four triple sums and one total. Saturation fixes the total of the four. -/
private theorem forced_total
    (hp : residue U p 2) (he : residue E (p+1) 2) (hn : 5 ≤ E.card)
    (hw : 2 ∣ w) (hh : ¬ 2 ∣ h)
    (hcnd : ∀ P ⊆ U ∪ E, P.card = 5 → BF P → w ∈ W P ∨ h ∈ V P ∨ g = P.sum id)
    (hq : Q ⊆ U) (hc : Q.card = 4) (hb : BF Q) (hmiss : w ∉ W Q) :
    E.sum id = 4*h + g - 4*Q.sum id := by
  let J := Q.image (fun q => h-Q.sum id+q)
  have cj : J.card = 4 := by
    unfold J
    rw [card_image_of_injective _ (add_right_injective _), hc]
  have sub : E ⊆ insert (g-Q.sum id) J := by
    intro y hy
    have hy' := he y hy
    have hr := hp.mono hq
    have hny : y ∉ Q := hr.notMem (by omega)
    have hs : insert y Q ⊆ U ∪ E := insert_subset (mem_union_right _ hy)
      (hq.trans subset_union_left)
    have hi := hcnd _ hs (by rw [card_insert_of_notMem hny, hc]) (BF_insert hb hr hy')
    rw [mem_W_insert_even hr hy' hw, mem_V_insert_odd hr hy' hh,
      sum_insert hny, id_eq] at hi
    rcases hi.resolve_left hmiss with hv | hg
    · rw [sums_pred (k := 3) hc] at hv
      obtain ⟨q, hq', heq⟩ := mem_image.mp hv
      exact mem_insert_of_mem (mem_image.mpr ⟨q, hq', by omega⟩)
    · exact mem_insert.mpr (Or.inl (eq_sub_of_add_eq hg.symm))
  have hnew : g-Q.sum id ∉ J := by
    intro hmem
    have hle := card_le_card sub
    rw [card_insert_of_mem hmem, cj] at hle
    omega
  have eq := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem hnew, cj]; exact hn)
  rw [eq, sum_insert hnew, id_eq]
  have hJ : J.sum id = 4*(h-Q.sum id) + Q.sum id := by
    unfold J
    rw [sum_image (add_right_injective _).injOn]
    change (∑ q ∈ Q, ((h-Q.sum id) + id q)) = _
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hc]
    rfl
  rw [hJ]
  ring

/-- A normalized even W-target makes the associated four-sum target odd.
An unattainable four-sum can be replaced by the odd target 1. -/
private theorem odd_preimage (hm : m ≠ 0) (hx : ¬ m ∣ x-a)
    (hw : -z-x = 2*a+m*w) (he : 2 ∣ w) :
    ∃ h : ℤ, ¬2 ∣ h ∧ ∀ P : ZS, x-z ∈ V (affine a m P) → h ∈ V P := by
  by_cases hd : m ∣ x-z-4*a
  · obtain ⟨h, hh⟩ := hd
    refine ⟨h, ?_, ?_⟩
    · intro h2
      obtain ⟨k, hk⟩ := dvd_sub h2 he
      apply hx
      refine ⟨k, mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_⟩
      calc
        2*(x-a) = (x-z-4*a) - ((-z-x)-2*a) := by ring
        _ = m*h - m*w := by rw [hh, hw, add_sub_cancel_left]
        _ = 2*(m*k) := by rw [← mul_sub, hk]; ring
    · intro P hv
      have h' : x-z = 4*a+m*h := by omega
      rwa [affine_V hm, h', mem_affine_iff hm] at hv
  · refine ⟨1, by decide, ?_⟩
    intro P hv
    rw [affine_V hm] at hv
    exact (hd (affine_residue _ _ _ _ hv)).elim

theorem force_bad (s : Split R) (hn : 5 ≤ s.E.card)
    (hx : ¬ s.m ∣ x-s.a) (hw : -z-x = 2*s.a+s.m*w) (he : 2 ∣ w)
    (hcnd : ∀ P ⊆ R, P.card = 5 → BF P → -z-x ∈ W P ∨ x-z ∈ V P ∨ z = P.sum id) :
    ∃ b : ℤ, Bad s.U w b := by
  obtain ⟨h, hh, hpre⟩ := odd_preimage s.pos.ne' hx hw he
  let g := (z-5*s.a)/s.m
  have hnorm : ∀ P ⊆ s.U ∪ s.E, P.card = 5 → BF P →
      w ∈ W P ∨ h ∈ V P ∨ g = P.sum id := by
    intro P hp hc hb
    have hi := hcnd _ ((affine_mono hp).trans s.eq.symm.subset)
      ((card_affine s.pos.ne').trans hc) ((affine_BF s.pos.ne').mpr hb)
    rcases hi with hv | hv | hv
    · left
      rwa [hw, affine_W s.pos.ne', mem_affine_iff s.pos.ne'] at hv
    · exact Or.inr (Or.inl (hpre _ hv))
    · rw [sum_affine s.pos.ne', hc] at hv
      exact Or.inr (Or.inr (affine_div_eq s.pos.ne' hv.symm).symm)
  apply exists_bad_iff.mpr
  intro P hp hc hb hmiss Q hq hc' hb' hmiss'
  have hP := forced_total s.left s.right hn he hh hnorm hp hc hb hmiss
  have hQ := forced_total s.left s.right hn he hh hnorm hq hc' hb' hmiss'
  omega

/-- At least one of the W-expressions must occur, since a fixed five and
a fixed C-entry give at most six exceptional D-entries. -/
private theorem target_mod (hr : residue R a m) (hc : residue C c m) (hd : residue D d m)
    (hR : 8 ≤ R.card) (hC : C.Nonempty) (hD : 7 ≤ D.card)
    (hcnd : ∀ P ⊆ R, P.card = 5 → BF P → ∀ x ∈ C, ∀ z ∈ D,
      -z-x ∈ W P ∨ x-z ∈ V P ∨ z = P.sum id) :
    m ∣ -d-c-2*a := by
  obtain ⟨P, hp, hP, hb, _⟩ := selectB R hR 0
  obtain ⟨x, hx⟩ := hC
  by_contra hno
  have hsub : D ⊆ insert (P.sum id) ((V P).image fun t => x-t) := by
    intro z hz
    rcases hcnd _ hp hP hb x hx z hz with hw | hv | hg
    · have hw' := (hr.mono hp).W _ hw
      exfalso
      apply hno
      convert dvd_add (dvd_add hw' (hc x hx)) (hd z hz) using 1
      ring
    · exact mem_insert_of_mem (mem_image.mpr ⟨_, hv, sub_sub_cancel _ _⟩)
    · exact mem_insert.mpr (Or.inl hg)
  have hu := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ sub_right_injective, card_V_five hP] at hu
  omega

/-- A sum restricted to one parity still has a large image. Match the two
possible pairings of the parity classes and take the larger lower bound. -/
private theorem many_even (s : Split D) (C : ZS) (k : ℤ) :
    ∃ L : ZS, (C.card ≤ L.card ∨ C.card + D.card ≤ 2*(L.card+1)) ∧
      ∀ w ∈ L, 2 ∣ w ∧ ∃ u ∈ C, ∃ v ∈ s.U ∪ s.E, w = k-u-v := by
  obtain ⟨A, ha, B, hb, _, hcard, hpa, hpb⟩ := partition_targets C (k-s.p)
  let Z := (A+s.U) ∪ (B+s.E)
  have hleft (hn : 0 < A.card) : A.card + s.U.card ≤ Z.card+1 :=
    (card_add_lower (card_pos.mp hn) s.U_nonempty).trans
      (Nat.add_le_add_right (card_le_card subset_union_left) 1)
  have hright (hn : 0 < B.card) : B.card + s.E.card ≤ Z.card+1 :=
    (card_add_lower (card_pos.mp hn) s.E_nonempty).trans
      (Nat.add_le_add_right (card_le_card subset_union_right) 1)
  refine ⟨Z.image (fun z => k-z), ?_, ?_⟩
  · rw [card_image_of_injective _ sub_right_injective]
    have hsum := s.card
    have hpos := s.small
    have hbig := s.large
    by_cases hA : 0 < A.card
    · have := hleft hA
      by_cases hB : 0 < B.card
      · have := hright hB
        omega
      · omega
    · by_cases hB : 0 < B.card
      · have := hright hB
        omega
      · omega
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
      have h₁ := hpa _ hu
      have h₂ := s.left _ hv
      exact ⟨by omega, u, ha hu, v, mem_union_left _ hv, by ring⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
      have h₁ := hpb _ hu
      have h₂ := s.right _ hv
      exact ⟨by omega, u, hb hu, v, mem_union_right _ hv, by ring⟩

end Last

/-- The remaining case has at least twelve points in A, no points in B,
at most eight in C and at most fourteen in D. The three congruence
hypotheses are the forward rules for A to D and D to C and the reverse
rule for A to D, respectively. -/
theorem last_mixed_impossible
    (hH : ∀ {U L : ZS}, 6 ≤ U.card → (∀ w ∈ L, ∃ b : ℤ, Bad U w b) →
      L.card ≤ if U.card = 6 then 6 else 3)
    (ha : 12 ≤ A.card) (ha' : A.card ≤ 14) (hc : C.card ≤ 8) (hd : D.card ≤ 14)
    (hn : A.card + C.card + D.card = 33)
    (h16 : OneClass D 16) (hAC : ∀ y ∈ A, ∀ x ∈ C, ¬ 16 ∣ x-y)
    (hAD : ∀ R ⊆ A, ∀ m : ℤ, 0 < m → 8 ≤ R.card → OneClass R m → OneClass D m)
    (hDC : ∀ m : ℤ, 0 < m → OneClass D m → OneClass C m)
    (hDA : ∀ m : ℤ, 0 < m → OneClass D m →
      ∃ R ⊆ A, A.card ≤ R.card + (if D.card = 11 then 2 else 0) ∧ OneClass R m)
    (hcnd : ∀ P ⊆ A, P.card = 5 → BF P → ∀ x ∈ C, ∀ z ∈ D,
      -z-x ∈ W P ∨ x-z ∈ V P ∨ z = P.sum id) : False := by
  obtain ⟨s, hmax⟩ := split_exists D (by omega)
  have hdvd := hmax 16 h16
  obtain ⟨R, hrA, hcard, hclass⟩ := hDA _ s.pos s.oneClass
  have hR : 12 ≤ R.card := by split_ifs at hcard <;> omega
  have hnot : ¬ OneClass R (2*s.m) :=
    fun h => s.not_oneClass (hAD R hrA _ (mul_pos (by decide) s.pos) (by omega) h)
  obtain ⟨r, hr⟩ := split_of_oneClass s.pos hclass hnot
  have hu7 : r.U.card ≤ 7 := by
    by_contra! h8
    have hsub := r.U_subset.trans hrA
    have h8' : 8 ≤ (affine r.a r.m r.U).card := by rw [card_affine r.pos.ne']; exact h8
    apply s.not_oneClass
    exact hAD _ hsub _ (mul_pos (by decide) s.pos) h8' (by
      rw [← hr]
      exact r.left.oneClass.affine r.a r.m)
  have hsum := r.card
  have hle := r.large
  have hu6 : 6 ≤ r.U.card := by omega
  have he5 : 5 ≤ r.E.card := by omega
  have hdiff (x : ℤ) (hx : x ∈ C) : ¬ r.m ∣ x-r.a := by
    intro hh
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < R.card by omega)
    apply hAC y (hrA hy) x hx
    apply dvd_trans hdvd
    rw [← hr]
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hh (r.residue _ hy)
  obtain ⟨c, hcC⟩ := card_pos.mp (show 0 < C.card by omega)
  have hcr := (hDC _ s.pos s.oneClass).residue_of_mem hcC
  have hrr : residue R r.a s.m := by rw [← hr]; exact r.residue
  obtain ⟨k, hk⟩ := Last.target_mod hrr hcr s.residue (by omega) ⟨c, hcC⟩ (by omega)
    (fun P hp => hcnd P (hp.trans hrA))
  obtain ⟨X, hX⟩ := hcr.exists_affine
  have hXcard : C.card = X.card := hX ▸ card_affine s.pos.ne'
  obtain ⟨L, hbound, hL⟩ := Last.many_even s X k
  have hbad : ∀ w ∈ L, ∃ b : ℤ, Bad r.U w b := by
    intro w hw
    obtain ⟨hev, u, hu, v, hv, rfl⟩ := hL w hw
    let x := c+s.m*u
    let z := s.a+s.m*v
    have hx : x ∈ C := hX.symm.subset (mem_affine_of_mem c s.m hu)
    have hz : z ∈ D := s.eq.symm.subset (mem_affine_of_mem s.a s.m hv)
    have heq : -z-x = 2*r.a+r.m*(k-u-v) := by
      dsimp only [x, z]
      rw [hr]
      calc
        _ = (-s.a-c-2*r.a) + 2*r.a - s.m*u - s.m*v := by ring
        _ = _ := by rw [hk]; ring
    exact Last.force_bad r he5 (hdiff x hx) heq hev
      (fun P hp hP hb => hcnd P (hp.trans hrA) hP hb x hx z hz)
  have hsmall := hH hu6 hbad
  split_ifs at hcard hsmall <;> omega

end SevenOdd
