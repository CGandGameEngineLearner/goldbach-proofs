import Conjectures.TriangleLogSaving.Gi03.MoveRows

noncomputable section
open Finset Filter FB11
open scoped Classical
namespace GIB.Move

private lemma select_root {P : ℕ → Prop} {h : ℕ}
    (hb : ∀ q, P q → h ≤ q)
    (hu : ∀ q r, P q → P r → q < r → False) :
    ∃ t, h ≤ t ∧ ∀ q, P q → q = t := by
  by_cases he : ∃ t, P t
  · obtain ⟨t,ht⟩ := he
    refine ⟨t,hb _ ht,fun q hq => ?_⟩
    exact le_antisymm (le_of_not_gt (hu _ _ ht hq)) (le_of_not_gt (hu _ _ hq ht))
  · exact ⟨h,le_rfl,fun q hq => (he ⟨q,hq⟩).elim⟩

private lemma big_root {a h q : ℕ} (hh : h^4 ≤ a) (hq : a < q^4) : h ≤ q := by
  by_contra! e
  exact hq.not_ge ((Nat.pow_le_pow_left e.le 4).trans hh)

private lemma cube_root {a h q : ℕ} (hh : h^4 ≤ a) (hq : a < q^3) : h ≤ q := by
  have hq' : 0 < q := Nat.pos_of_ne_zero (by intro e; simp [e] at hq)
  exact big_root hh (hq.trans_le (Nat.pow_le_pow_right hq' (by decide : 3 ≤ 4)))

private lemma cut3 {a b h : ℕ} (hh : h^4 ≤ a) (hb : b ≤ a+h) :
    ∃ t, h ≤ t ∧ ∀ q : ℕ, a < q^3 ∧ q^3 ≤ b → q = t := by
  refine select_root (fun _ hq => cube_root hh hq.1) ?_
  intro q r hq hr hqr
  have h := cube_root hh hq.1
  have hm := Nat.pow_le_pow_left (show q+1 ≤ r from hqr) 3
  have hu : q^3 + q ≤ (q+1)^3 := by nlinarith
  omega

private lemma cut4 {a b h : ℕ} (hh : h^4 ≤ a) (hb : b ≤ a+h) :
    ∃ t, h ≤ t ∧ ∀ q : ℕ, a < q^4 ∧ q^4 ≤ b → q = t := by
  refine select_root (fun _ hq => big_root hh hq.1) ?_
  intro q r hq hr hqr
  have h := big_root hh hq.1
  have hm := Nat.pow_le_pow_left (show q+1 ≤ r from hqr) 4
  have hu : q^4 + q ≤ (q+1)^4 := by
    calc
      _ ≤ q^4 + q + (4*q^3 + 6*q^2 + 3*q + 1) := Nat.le_add_right _ _
      _ = _ := by ring
  omega

private lemma fifth {a q : ℕ} (h : a^2 < q^5) : a < q^3 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
  have hu : q^5 ≤ (q^3)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq (by decide)
  by_contra! e
  exact h.not_ge (hu.trans (Nat.pow_le_pow_left e 2))

private lemma cut5 {a b h : ℕ} (hh : h^4 ≤ a) (hha : h ≤ a) (hb : b ≤ a+h) :
    ∃ t, h ≤ t ∧ ∀ q : ℕ, a^2 < q^5 ∧ q^5 ≤ b^2 → q = t := by
  refine select_root (fun _ hq => cube_root hh (fifth hq.1)) ?_
  intro q r hq hr hqr
  have ht := fifth hq.1
  have hroot := cube_root hh ht
  have hm := Nat.pow_le_pow_left (show q+1 ≤ r from hqr) 5
  have hx : a*h ≤ q^4 := by
    rw [pow_succ q 3]
    exact Nat.mul_le_mul ht.le hroot
  have he : b^2 ≤ a^2 + 3*(a*h) := by
    nlinarith only [Nat.pow_le_pow_left hb 2, Nat.mul_le_mul_right h hha]
  have hu : q^5 + 3*q^4 ≤ (q+1)^5 := by
    calc
      _ ≤ q^5 + 3*q^4 + (2*q^4 + 10*q^3 + 10*q^2 + 5*q + 1) := Nat.le_add_right _ _
      _ = _ := by ring
  omega

private def multiples (X h q : ℕ) := (Icc 1 (X/h)).image (fun t => q*t)

private lemma mem_multiples {X h q v : ℕ} (hh : 1 ≤ h) (hq : h ≤ q)
    (hv : 0 < v) (hvX : v < X) (hd : q ∣ v) : v ∈ multiples X h q := by
  obtain ⟨t,et⟩ := hd
  refine mem_image.mpr ⟨t,mem_Icc.mpr ⟨?_,?_⟩,et.symm⟩
  · by_contra! e
    have : t = 0 := by omega
    simp [this] at et
    omega
  · apply (Nat.le_div_iff_mul_le hh).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right t hq).trans (et.symm.le.trans hvX.le)

private lemma card_multiples (X h q : ℕ) : (multiples X h q).card ≤ X/h := by
  apply card_image_le.trans
  simp

private def ends (a b k : ℕ) := (Ico a b).image (fun i => i / k)

private lemma mem_ends {a b k v : ℕ} (hk : 0 < k) (hv : a ≤ k*v ∧ k*v < b) :
    v ∈ ends a b k := by
  exact mem_image.mpr ⟨_,mem_Ico.mpr hv,Nat.mul_div_cancel_left v hk⟩

private lemma card_ends {a b h : ℕ} (hb : b ≤ a+h) (k : ℕ) :
    (ends a b k).card ≤ h := by
  apply card_image_le.trans
  rw [Nat.card_Ico]
  omega

private lemma row_member {X a b : ℕ} {u : ℕ × ℕ}
    (hXa : X ≤ a) (hab : a ≤ b) (hbX : b ≤ 2*X)
    (hu : u ∈ rows a ∨ u ∈ rows b) : 0 < u.1*u.2 ∧ u.1*u.2 < X ∧
      u.1 ∈ Icc 2 a ∧ u.2 ∈ Icc 2 a ∧ u.1 ∈ Icc 2 b ∧ u.2 ∈ Icc 2 b := by
  have h : ∃ n, n ≤ b ∧ u ∈ rows n := by
    rcases hu with h|h
    · exact ⟨a,hab,h⟩
    · exact ⟨b,le_rfl,h⟩
  obtain ⟨n,hn,hm⟩ := h
  obtain ⟨hp,_,ht,_,hv⟩ := row_info hm
  have hp' := hp.two_le
  have hx := Nat.le_mul_of_pos_left u.2 hp.pos
  have hy := Nat.le_mul_of_pos_right u.1 (show 0 < u.2 by omega)
  refine ⟨row_pos hm, ?_⟩
  simp only [mem_Icc]
  omega

lemma family_sub {s : ℕ → Rows} (hs : family s) (n : ℕ) : s n ⊆ rows n := by
  rcases hs with rfl|rfl|rfl
  · exact filter_subset ..
  · exact filter_subset ..
  · exact (filter_subset ..).trans (filter_subset ..)

private lemma fixed {s : ℕ → Rows} (hs : family s) {a b : ℕ} (hab : a ≤ b)
    {u : ℕ × ℕ} (ha : u.1 ∈ Icc 2 a) (ha' : u.2 ∈ Icc 2 a)
    (hb : u.1 ∈ Icc 2 b) (hb' : u.2 ∈ Icc 2 b)
    (hm₂ : ¬(a ≤ 2*(u.1*u.2) ∧ 2*(u.1*u.2) < b))
    (hm₄ : ¬(a ≤ 4*(u.1*u.2) ∧ 4*(u.1*u.2) < b))
    (h₃ : ¬(a < u.1^3 ∧ u.1^3 ≤ b))
    (h₄ : ¬(a < u.2.minFac^4 ∧ u.2.minFac^4 ≤ b))
    (h₅ : ¬(a^2 < u.1^5 ∧ u.1^5 ≤ b^2)) :
    u ∈ s a ↔ u ∈ s b := by
  have e₂ : 2*(u.1*u.2) < a ↔ 2*(u.1*u.2) < b := by omega
  have e₄ : a ≤ 4*(u.1*u.2) ↔ b ≤ 4*(u.1*u.2) := by omega
  have e₃ : a < u.1^3 ↔ b < u.1^3 := by omega
  have eₘ : a < u.2.minFac^4 ↔ b < u.2.minFac^4 := by omega
  have e₅ : a^2 < u.1^5 ↔ b^2 < u.1^5 := by
    have := Nat.pow_le_pow_left hab 2
    omega
  have e₅' : u.1^5 ≤ a^2 ↔ u.1^5 ≤ b^2 := by omega
  have er : u ∈ rows a ↔ u ∈ rows b := by
    simp only [rows,mem_filter,mem_product,ha,ha',hb,hb',e₂,e₄,e₃,eₘ]
  rcases hs with rfl|rfl|rfl
  · simp only [early,mem_filter,er,e₅']
  · simp only [late,mem_filter,er,e₅]
  · simp only [comp,early,mem_filter,er,e₅']

theorem change_cover {X a b h : ℕ} (hXa : X ≤ a) (hab : a ≤ b) (hbX : b ≤ 2*X)
    (hb : b ≤ a+h) (hh : 1 ≤ h) (hhX : h^4 ≤ X) {s : ℕ → Rows} (hs : family s) :
    ∃ V : Finset ℕ, V.card ≤ 2*h + 3*(X/h) ∧
      ∀ u, ¬(u ∈ s a ↔ u ∈ s b) → u.1*u.2 ∈ V := by
  have hha : h ≤ a := by
    simpa using (Nat.pow_le_pow_right hh (show 1 ≤ 4 by decide)).trans (hhX.trans hXa)
  obtain ⟨p,hp,e3⟩ := cut3 (hhX.trans hXa) hb
  obtain ⟨q,hq,e4⟩ := cut4 (hhX.trans hXa) hb
  obtain ⟨r,hr,e5⟩ := cut5 (hhX.trans hXa) hha hb
  refine ⟨(ends a b 2 ∪ ends a b 4) ∪
    (multiples X h p ∪ multiples X h q ∪ multiples X h r),?_,?_⟩
  · have h₁ := (card_union_le _ _).trans (Nat.add_le_add (card_ends hb 2) (card_ends hb 4))
    have h₂ := (card_union_le _ _).trans
      (Nat.add_le_add (card_multiples X h p) (card_multiples X h q))
    have h₃ := (card_union_le _ _).trans (Nat.add_le_add h₂ (card_multiples X h r))
    apply (card_union_le _ _).trans
    omega
  intro u hne
  have hu : u ∈ rows a ∨ u ∈ rows b := by
    by_cases ha : u ∈ s a
    · exact Or.inl (family_sub hs a ha)
    · exact Or.inr (family_sub hs b (by tauto))
  obtain ⟨hv,hx,ha,ha',hb',hb''⟩ := row_member hXa hab hbX hu
  by_contra hbad
  simp only [mem_union,not_or] at hbad
  refine hne (fixed hs hab ha ha' hb' hb'' (fun h => hbad.1.1 (mem_ends (by decide) h))
    (fun h => hbad.1.2 (mem_ends (by decide) h)) ?_ ?_ ?_)
  · intro h
    apply hbad.2.1.1
    apply mem_multiples hh hp hv hx
    rw [← e3 _ h]
    exact dvd_mul_right _ _
  · intro h
    apply hbad.2.1.2
    apply mem_multiples hh hq hv hx
    rw [← e4 _ h]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
  · intro h
    apply hbad.2.2
    apply mem_multiples hh hr hv hx
    rw [← e5 _ h]
    exact dvd_mul_right _ _

end GIB.Move
end
